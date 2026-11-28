//! Differential test: RustCrypto's `rsa` crate (an independent RFC 8017
//! implementation) against the production circuit.
//!
//! Two directions:
//! * every case of the vendored CAVP-style vector file is checked against the
//!   `rsa` crate, so the file's `Result` values do not rest on our own code;
//! * freshly generated keys and messages are signed by the `rsa` crate and then
//!   verified both by it and by the circuit, with the same verdict on valid
//!   signatures and on mutations (a flipped signature byte, the wrong message).

mod common;

use rsa::pkcs1v15::{Signature, SigningKey, VerifyingKey};
use rsa::sha2::Sha256 as RsaSha256;
use rsa::signature::{SignatureEncoding, Signer, Verifier};
use rsa::traits::PublicKeyParts;
use rsa::{BigUint, Pkcs1v15Sign, RsaPrivateKey, RsaPublicKey};
use sha2::{Digest, Sha256};
use xark_ir::solver;

#[test]
fn rustcrypto_agrees_with_the_vector_file() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/vectors/cavp_pkcs1v15_sha256_2048.rsp");
    let cases = common::parse_rsp(&path);
    assert!(cases.len() >= 13);
    for (i, c) in cases.iter().enumerate() {
        let pk = RsaPublicKey::new(
            BigUint::from_bytes_be(&c.n.to_bytes_be()),
            BigUint::from_bytes_be(&c.e.to_bytes_be()),
        )
        .expect("the vector modulus and exponent form a public key");
        let hashed = Sha256::digest(&c.msg);
        let accepted = pk
            .verify(Pkcs1v15Sign::new::<RsaSha256>(), &hashed, &c.s)
            .is_ok();
        assert_eq!(
            accepted, c.pass,
            "vector {i}: RustCrypto disagrees with the file"
        );
    }
}

#[test]
fn generated_keys_agree_with_the_circuit() {
    let p = common::byte_program();
    let pt = common::typed_program();
    let mut rng = rand::thread_rng();
    for key_index in 0..2 {
        let key = RsaPrivateKey::new(&mut rng, 2048).expect("RSA-2048 key generation");
        let public = key.to_public_key();
        let signing = SigningKey::<RsaSha256>::new(key);
        let verifying = VerifyingKey::<RsaSha256>::new(public.clone());
        let n = common::pad_256(&public.n().to_bytes_be());
        for msg in [b"xark differential message".as_slice(), b"", b"a"] {
            let sig = signing.sign(msg);
            let sig_bytes = common::pad_256(&sig.to_vec());
            let digest: [u8; 32] = Sha256::digest(msg).into();
            // Both implementations accept the honest signature.
            assert!(
                verifying.verify(msg, &sig).is_ok(),
                "key {key_index}: RustCrypto rejects its own signature"
            );
            assert!(
                solver::solve_and_check(&p, &common::byte_inputs(&p, n, sig_bytes, digest)).is_ok(),
                "key {key_index}: the circuit rejects a valid signature"
            );
            // `rsa` re-exports `num-bigint-dig`'s `BigUint`; the circuit inputs are
            // plain `num_bigint` integers, so convert through bytes.
            let sig_int = num_bigint::BigUint::from_bytes_be(&sig_bytes);
            let n_int = num_bigint::BigUint::from_bytes_be(&n);
            assert!(
                solver::solve_and_check(&pt, &common::typed_inputs(&pt, &n_int, &sig_int, digest))
                    .is_ok(),
                "key {key_index}: the whole-number circuit rejects a valid signature"
            );
            // A flipped signature byte: both reject.
            let mut bad = sig_bytes;
            bad[255] ^= 1;
            let bad_sig = Signature::try_from(bad.as_slice()).expect("256-byte signature");
            assert!(
                verifying.verify(msg, &bad_sig).is_err(),
                "key {key_index}: RustCrypto accepts a corrupted signature"
            );
            assert!(
                solver::solve_and_check(&p, &common::byte_inputs(&p, n, bad, digest)).is_err(),
                "key {key_index}: the circuit accepts a corrupted signature"
            );
            assert!(
                solver::solve_and_check(
                    &pt,
                    &common::typed_inputs(
                        &pt,
                        &n_int,
                        &num_bigint::BigUint::from_bytes_be(&bad),
                        digest
                    )
                )
                .is_err(),
                "key {key_index}: the whole-number circuit accepts a corrupted signature"
            );
            // The signature belongs to a different message: both reject.
            let other = b"a different message";
            assert!(
                verifying.verify(other, &sig).is_err(),
                "key {key_index}: RustCrypto accepts the signature for another message"
            );
            let other_digest: [u8; 32] = Sha256::digest(other).into();
            assert!(
                solver::solve_and_check(&p, &common::byte_inputs(&p, n, sig_bytes, other_digest))
                    .is_err(),
                "key {key_index}: the circuit accepts the signature for another message"
            );
            assert!(
                solver::solve_and_check(
                    &pt,
                    &common::typed_inputs(&pt, &n_int, &sig_int, other_digest)
                )
                .is_err(),
                "key {key_index}: the whole-number circuit accepts the signature for another message"
            );
        }
    }
}
