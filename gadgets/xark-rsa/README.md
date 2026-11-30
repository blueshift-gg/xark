# xark-rsa

RSASSA-PKCS1-v1_5 signature verification with SHA-256 for xark circuits. This is
the 2048-bit instance, public exponent 65537.

The primary public input follows the zkGolf RSA interface: the big-endian octet
strings **256-byte modulus, 256-byte signature, 32-byte digest**. The circuit
packs each octet with `to_bits::<8>` and builds the 25 x 82-bit internal limbs
in-circuit; the `n` top bit, `sig < n`, and the PKCS#1 v1.5 encoded-message
comparison are all on those limbs. A 17 x 121 whole-number API
(`verify_sha256`) remains for hosts that have already decoded the certificate
integers; both paths share the same 25 x 82 arithmetic.

The crate is for *verification* only. It has no signing code and no private key
material.

## Use

The zkGolf-style byte input, which is what `examples/rsa2048_pkcs1_sha256` uses:

```rust
use xark::prelude::*;

#[circuit]
pub fn rsa2048_pkcs1_sha256(n: Public<[u8; 256]>, sig: Private<[u8; 256]>, digest: Public<[u8; 32]>) {
    xark_rsa::verify_sha256_bytes(n, sig, digest);
}
```

The 17 x 121 whole-number input, for a host that has decoded `n` and `sig`:

```rust
use xark::prelude::*;
use xark_rsa::prelude::*;

#[circuit]
pub fn rsa2048_pkcs1_sha256(n: Public<U2048>, sig: Private<U2048>, digest: Public<[u8; 32]>) {
    xark_rsa::verify_sha256(n, sig, digest);
}
```

On the host, `U2048` is one whole number (`"0x…"` or decimal). The `Bignum`
input reader splits it into 17 limbs and range-checks every limb.

To verify a digest the circuit computed itself, pass the eight 32-bit words
`xark_sha256` returns:

```rust
let digest = xark_sha256::sha256::<144>(body);
xark_rsa::verify_sha256_words(n, sig, digest);
```

## API

| Item | What it does |
|---|---|
| `verify_sha256_bytes(n, sig, digest)` | Verify from 256-byte big-endian `n` and `sig` and a 32-byte digest; packs the octets to the 25 x 82 internal limbs. This is the zkGolf-compatible public input. |
| `verify_sha256(n, sig, digest)` | Verify from typed 17 x 121 `U2048` inputs; the entry point range-checks the limbs (the reader’s bits are reused). |
| `verify_sha256_words(n, sig, words)` | The same, from the eight `[[Field; 32]; 8]` SHA-256 output words; each word is boolean-checked and the limbs are range-checked. |
| `verify_sha256_limbs(n, sig, digest)` | The same from raw `[Field; 17]` arrays; it range-checks them first. |
| `sha256_em(digest)` | The expected EMSA-PKCS1-v1_5 encoded message as 17 limbs. |
| `sha256_em_bits(bits)` | The same from 256 digest bits. |
| `digest_bits(digest)` | The 256 bits of a 32-byte big-endian digest. |
| `mod_exp_65537(base, m, m_minus_1)` | Standalone 17×121 `base^65537 mod m` helper; the verifier uses the 25×82 chain, not this path. |
| `U2048` | `Bignum<17, 121>`, the whole-number input view. |

All paths enforce that `n` is exactly 2048 bits (`2^2047 <= n < 2^2048`), that
`sig < n`, and that the recovered value equals the PKCS#1 v1.5 encoding of the
digest. They do not validate the RSA key structure (oddness/semiprimality); the
caller's key allowlist is the trust boundary. A caller that builds limbs itself
should use `Bignum::new_checked` (or `verify_sha256_limbs`, which range-checks
the raw arrays); `Bignum::new` is the unchecked constructor.

## Host-side decoding

The host decodes the certificate or message, extracts the modulus, signature,
and SHA-256 digest, and passes those three values. The circuit needs only:

* the 2048-bit modulus,
* the 2048-bit signature,
* the SHA-256 digest (or the message, if the circuit hashes it).

With `verify_sha256_bytes` the host passes the raw big-endian
modulus and signature octets (and the digest bytes), so the byte-to-integer
packing is inside the proof. With `verify_sha256` it passes whole numbers and
the typed input reader does the limb split. The signature can be private; the
digest can be private too.

## Cost

* The byte-input example (`examples/rsa2048_pkcs1_sha256`, the zkGolf-style public input)
  verifies in **125,856 constraints** (`CircuitHash`'s row count for its
  `Formal/Circuits` export); the harness counts **127,089 primitive constraints**
  and **124,995 multiplication gates**. The baseline before the golf was
  157,451 / 155,153 (a 20.6% reduction); the witnessed carry below costs 816.
* The raw-limb `verify_sha256_limbs` is **137,051 primitive constraints** (the
  byte path's +816 is the same carry change); the typed `verify_sha256` adds its
  own limb range checks, so a `Bignum::new` caller is safe.
* The internal chain is 25 x 82-bit limbs with lazy reduction (an intermediate
  is proved `< 2^2048`, not `< n`; the final fused step pins the canonical
  target), paired-column carries as *witnessed* `num / 2^164` (two pinning rows
  plus the 89-bit range check; a witness rather than an affine `num * 2^-164` so
  the next step reads a variable and the circuit exports to Lean), and a terminal
  multiply whose remainder is the encoded message. The octet public input is
  packed to those limbs with `to_bits::<8>`.
* With the generic KAT inputs, `xark prove --verify` solves in 0.04 s and proves
  in 0.70 s (release binary, `PROVE_TIME=1`, one machine), with 288 public
  inputs; the proof verifies.
* The zkGolf public input is bytes, not a limb vector. A 25 x 82 *public* input
  would not match that contract; the byte path is the zkGolf-compatible one.

## Guarantees and assumptions

**The statement.** Every satisfying assignment of either entry point gives, by the
Lean composition in `Formal/Circuits/Rsa2048Pkcs1Sha256/*`:

* `2^2047 <= n < 2^2048` — the modulus is exactly 2048 bits;
* `0 <= sig < n` — the signature representative is in range;
* `sig^65537 mod n = EM(n, digest)`, where `EM` is RFC 8017's EMSA-PKCS1-v1_5
  encoding of the 32-byte digest: `0x00 0x01`, 202 `0xff`, `0x00`, the 19-octet
  SHA-256 `DigestInfo` prefix, then the digest.

`Formal/Circuits/Rsa2048Pkcs1Sha256/Rfc8017.lean` states RFC 8017's verifier and proves the
above entails `verifySignature ... = true` for the `2048 / SHA-256 / e = 65537`
instance. The proof is about the exported circuit, not a model: `CircuitHash.lean`
re-hashes every segment against the compiler's rows in CI, `AxiomCheck.lean` rejects
any proof outside Lean's standard axioms, and the coverage gate checks that every
gadget call in these circuits emits its proven template's rows.

**Assumptions — all outside the circuit:**

* **the digest is the SHA-256 of the message you mean.** Hashing is the caller's job,
  exactly as in RFC 8017 and the zkGolf interface. To have the binding checked inside
  the proof, hash in-circuit instead (`xark_sha256` + `verify_sha256_words`, as
  `examples/rsa2048_pkcs1_sha256_hashed` does): that example's composition *is* proved end to end —
  `x_digest_bit` identifies its 256 digest-bit variables with the bits of
  `Sha256Spec.sha256` of the private message bytes (`Rsa2048Pkcs1Sha256HashedProof/Digest.lean`) —
  but it is a per-circuit theorem for that one 53-byte message, not a reusable
  `sha256` gadget contract;
* `n`'s key structure (oddness, semiprimality) is not validated: the key allowlist or
  certificate chain is the trust boundary;
* the Groth16 trusted setup and the prover/verifier implementation are not covered by
  the Lean proof.

**Rejection.** A failed check leaves the circuit unsatisfiable: the prover cannot
produce a proof. It is not a `false` return. The failure modes are pinned by tests:
`sig == n`, `sig > n`, a 2047-bit `n`, a flipped signature byte, and a tampered
digest.

## Tests

* `tests/known_answer.rs` verifies a generated RSA-2048 key and a PKCS#1 v1.5
  SHA-256 signature over a test message, through both the byte and whole-number
  paths. It also checks on the host that the digest is SHA-256 of the test
  message; the circuit receives only `n`, `sig`, and `digest`.
* `tests/vectors/cavp_pkcs1v15_sha256_2048.rsp` is a CAVP-style vector file: 13
  cases (4 accept, 9 reject — a SHA-384 signature, a signature for another message,
  corrupted signature bytes, and out-of-range representatives). It is *generated*
  with OpenSSL (see the file header): NIST's CAVP `SigVer15_186-3.rsp` uses random
  public exponents and this crate fixes `e = 65537`, so the NIST file does not apply;
  if the exponent ever becomes an input it can be added beside this one.
* `tests/cavp.rs` runs every vector through **both production entry points** — the byte
  circuit and the whole-number 17×121 circuit — and requires the same verdict from
  each; `tests/differential.rs` re-checks each vector against RustCrypto's `rsa` crate
  and, for freshly generated keys, signs with `rsa` and requires both implementations
  *and* both circuits to agree on valid signatures and on mutations (a flipped
  signature byte, the wrong message).
* `tests/optimized.rs` covers generated keys, edge signatures, 2047-bit `n`,
  the RFC 8017 EM, the host `pow` differential, and the underconstrained check.
* The example test rejects a tampered digest and repeats the test-message hash
  check.
* Lean-proven pieces of the chain: `range_check_q`/`range_check_r` (25
  `range_derived` blocks each, `Formal/RangeCheckQ.lean`/`RangeCheckR.lean`,
  `Formal/RangeDerived.lean`), `grouped_column_step` (the 89-bit carry
  certificate, `Formal/GroupedColumnStep.lean`), the 25×82 `require_lt`
  (`require_lt__25x82`), the 17×121 `range_check_limbs`
  (`range_check_limbs__17x121`), and the base `to_bits` (8-bit) template used by
  the byte packing. Each carries a `#[gadget]` marker, so the coverage check sees
  its production calls; the carry telescope is proven separately as the
  row-independent model `Xark.Rsa.GroupedColumns.soundness`
  (`Formal/GroupedColumns.lean`), the step's rows give its `CarrySpec` row
  (`GroupedCarry.carry_of_sat`), and the chain's top level is `RsaChain.chain`
  (`em ≡ sig^65537`). The production circuit is exported and hash-gated
  (`Formal/Circuits/Rsa2048Pkcs1Sha256.lean`, 125,856 rows in 597 segments). The two chain
  gadgets' templates are modelled and proved row by row
  (`Formal/GroupedColumnsGadget.lean`, `Formal/GroupedColumnsSquareGadget.lean`),
  so each call gives `val a · val b = val q · val m + val rhs` from the limb
  bounds. The 17-call assembly (the chain's limb vectors and the q/r bounds),
  `minus_one`/`sig < n`, and the top-level statement are Lean theorems too:
  `Formal/Circuits/Rsa2048Pkcs1Sha256/VerifyWide.lean`'s `verify_wide_spec` (`n` has 2048
  bits, `sig < n`, `EM < n`, `EM ≡ sig^65537 (mod n)`) and `rsa_verify_equation`
  (`sig^65537 mod n = EM`); the words and in-circuit-hash examples' statements are
  in `docs/security.md` §2.18.
  `cargo xtask lean-export --check` passes all 72 templates, `--coverage` passes
  for `examples/rsa2048_pkcs1_sha256` (16 + 1 chain calls, 17/17 `range_check_q`, 16/16
  `range_check_r` calls), and `cargo xtask digests` passes; the optimized digest
  is pinned in `tests/stable-digests.txt`.

Part of [xark](https://github.com/blueshift-gg/xark): zero-knowledge circuits in plain Rust, verified on Solana.
