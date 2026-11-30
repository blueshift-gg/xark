//! Shared helpers for the RSA conformance tests (`cavp.rs`, `differential.rs`).
#![allow(dead_code)]

use std::collections::BTreeMap;

use num_bigint::BigUint;
use xark_ir::primitive;

/// The byte-path fixture (`examples/rsa2048`'s circuit), compiled once per test.
pub fn byte_program() -> primitive::PrimitiveProgram {
    let src =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/rsa2048_bytes.rs");
    let c = xark_test_harness::compile_file(&src, "rsa2048_bytes", "bn254");
    assert!(
        c.status_success,
        "compiling rsa2048_bytes fixture failed: {}",
        c.stderr
    );
    c.program()
}

/// The whole-number (17×121) path (`examples/rsa2048_pkcs1_sha256_words`'s circuit).
pub fn typed_program() -> primitive::PrimitiveProgram {
    let src =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/rsa2048_typed.rs");
    let c = xark_test_harness::compile_file(&src, "rsa2048_typed", "bn254");
    assert!(
        c.status_success,
        "compiling rsa2048_typed fixture failed: {}",
        c.stderr
    );
    c.program()
}

/// `x` as 17 little-endian 121-bit limb strings (the typed `U2048` layout).
pub fn limbs_121(x: &BigUint) -> Vec<String> {
    let mask = (BigUint::from(1u8) << 121u32) - 1u8;
    (0..17)
        .map(|i| ((x >> (121u32 * i)) & &mask).to_string())
        .collect()
}

/// The whole-number path's inputs: `n`'s and `sig`'s 17×121 limbs, then the
/// 32 digest bytes (the fixture's input order).
pub fn typed_inputs(
    p: &primitive::PrimitiveProgram,
    n: &BigUint,
    sig: &BigUint,
    digest: [u8; 32],
) -> BTreeMap<u32, String> {
    let ids: Vec<u32> = p.vars.iter().take(66).map(|v| v.id).collect();
    assert_eq!(
        ids.len(),
        66,
        "typed fixture input order: n[17], sig[17], digest[32]"
    );
    let mut out = BTreeMap::new();
    for (i, l) in limbs_121(n).into_iter().enumerate() {
        out.insert(ids[i], l);
    }
    for (i, l) in limbs_121(sig).into_iter().enumerate() {
        out.insert(ids[17 + i], l);
    }
    for (i, b) in digest.iter().enumerate() {
        out.insert(ids[34 + i], b.to_string());
    }
    out
}

/// The byte path's inputs: 256-byte big-endian `n`, 256-byte `sig`, 32-byte digest.
pub fn byte_inputs(
    p: &primitive::PrimitiveProgram,
    n: [u8; 256],
    sig: [u8; 256],
    digest: [u8; 32],
) -> BTreeMap<u32, String> {
    let id = |name: &str| {
        p.vars
            .iter()
            .find(|v| v.name == name)
            .unwrap_or_else(|| panic!("missing `{name}`"))
            .id
    };
    let mut out = BTreeMap::new();
    for (i, b) in n.iter().enumerate() {
        out.insert(id(&format!("n[{i}]")), b.to_string());
    }
    for (i, b) in sig.iter().enumerate() {
        out.insert(id(&format!("sig[{i}]")), b.to_string());
    }
    for (i, b) in digest.iter().enumerate() {
        out.insert(id(&format!("digest[{i}]")), b.to_string());
    }
    out
}

/// `v` left-padded to exactly 256 big-endian bytes.
pub fn pad_256(v: &[u8]) -> [u8; 256] {
    assert!(v.len() <= 256, "value does not fit in 256 bytes");
    let mut out = [0u8; 256];
    out[256 - v.len()..].copy_from_slice(v);
    out
}

/// `x` as exactly 256 big-endian bytes.
pub fn bytes_256(x: &BigUint) -> [u8; 256] {
    pad_256(&x.to_bytes_be())
}

/// One CAVP-format case: the verifier's inputs and the expected verdict.
pub struct RspCase {
    pub n: BigUint,
    pub e: BigUint,
    pub msg: Vec<u8>,
    pub s: Vec<u8>,
    pub pass: bool,
}

/// Parse the CAVP `.rsp` format: `n` and `e` introduce a group, then
/// `Msg` / `S` / `Result` triples. `#` comments, `[mod = …]`, `SHAAlg` and `d`
/// lines are ignored.
pub fn parse_rsp(path: &std::path::Path) -> Vec<RspCase> {
    let text =
        std::fs::read_to_string(path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()));
    let mut n: Option<BigUint> = None;
    let mut e: Option<BigUint> = None;
    let mut msg: Option<Vec<u8>> = None;
    let mut s: Option<Vec<u8>> = None;
    let mut cases = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with('[') {
            continue;
        }
        let (key, value) = line
            .split_once('=')
            .unwrap_or_else(|| panic!("bad line: {line}"));
        let (key, value) = (key.trim(), value.trim());
        match key {
            "n" => {
                n = Some(BigUint::parse_bytes(value.as_bytes(), 16).expect("hex modulus"));
                e = None;
            }
            "e" => e = Some(BigUint::parse_bytes(value.as_bytes(), 16).expect("hex exponent")),
            "Msg" => msg = Some(hex::decode(value).expect("hex message")),
            "S" => s = Some(hex::decode(value).expect("hex signature")),
            "Result" => {
                let pass = match value {
                    "P" => true,
                    "F" => false,
                    other => panic!("bad Result {other}"),
                };
                cases.push(RspCase {
                    n: n.clone().expect("n before Result"),
                    e: e.clone().expect("e before Result"),
                    msg: msg.clone().expect("Msg before Result"),
                    s: s.clone().expect("S before Result"),
                    pass,
                });
            }
            _ => {}
        }
    }
    cases
}
