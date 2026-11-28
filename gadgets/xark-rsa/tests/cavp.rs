//! CAVP-style conformance: a CAVP `.rsp` file of PKCS#1 v1.5 / SHA-256 vectors,
//! each with the verifier's expected verdict, run through the production circuit.
//!
//! The vector file is generated (see its header for provenance): NIST's
//! `SigVer15_186-3.rsp` uses random public exponents, and this gadget fixes
//! `e = 65537`, so it cannot be consumed directly. `differential.rs` re-checks
//! every case against RustCrypto's `rsa` crate.

mod common;

use sha2::{Digest, Sha256};
use xark_ir::solver;

#[test]
fn cavp_pkcs1v15_sha256_2048_vectors() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/vectors/cavp_pkcs1v15_sha256_2048.rsp");
    let cases = common::parse_rsp(&path);
    assert!(
        cases.len() >= 13,
        "expected the full vector file, got {}",
        cases.len()
    );
    let p = common::byte_program();
    let pt = common::typed_program();
    for (i, c) in cases.iter().enumerate() {
        assert_eq!(
            c.e,
            num_bigint::BigUint::from(65537u32),
            "vector {i}: exponent"
        );
        assert_eq!(c.n.bits(), 2048, "vector {i}: modulus bits");
        assert_eq!(c.s.len(), 256, "vector {i}: signature length");
        let digest: [u8; 32] = Sha256::digest(&c.msg).into();
        let mut sig = [0u8; 256];
        sig.copy_from_slice(&c.s);
        let inputs = common::byte_inputs(&p, common::bytes_256(&c.n), sig, digest);
        let accepted = solver::solve_and_check(&p, &inputs).is_ok();
        assert_eq!(
            accepted,
            c.pass,
            "vector {i}: byte circuit {} but the vector says {}",
            if accepted { "accepted" } else { "rejected" },
            if c.pass { "P" } else { "F" }
        );
        // The whole-number entry point must give the same verdict on the same
        // number (the fixture's typed `U2048` limbs are `c.n` and `S`).
        let sig_int = num_bigint::BigUint::from_bytes_be(&c.s);
        let typed = common::typed_inputs(&pt, &c.n, &sig_int, digest);
        let accepted_typed = solver::solve_and_check(&pt, &typed).is_ok();
        assert_eq!(
            accepted_typed,
            c.pass,
            "vector {i}: typed circuit {} but the vector says {}",
            if accepted_typed {
                "accepted"
            } else {
                "rejected"
            },
            if c.pass { "P" } else { "F" }
        );
        assert_eq!(
            accepted_typed, accepted,
            "vector {i}: the byte and whole-number entry points disagree"
        );
    }
}
