# Security Review Checklist

The release-gating soundness walk-through for xark's Groth16 backend.

Two audiences: (1) a release engineer ticking [§5](#5-release-gating-checklist)
before shipping; (2) an external auditor reading
[§2](#2-per-gadget-soundness-sketches) for load-bearing claims to attack. Every
claim points into the codebase; when the implementation drifts, *update this
document*. Design notes: [`architecture.md`](architecture.md),
[`serialization.md`](serialization.md), [`trusted-setup.md`](trusted-setup.md).

## 1. Threat model

### What the prover can do

The prover is fully adversarial and may:

* construct any assignment to private witnesses;
* lie about hint/advice outputs (inverses, bit decompositions, quotients/remainders)
  supplied via `hint_*` primitives;
* craft public inputs that don't match the circuit's intended semantics;
* attempt a proof for a statement the verifier rejects.

We do **not** model: the prover obtaining the trusted-setup trapdoor
(τ, α, β, γ, δ) — anyone with these can forge proofs for any statement (standard
Groth16 assumption); nor the prover compromising the verifier's view of
`(VK, public_inputs)` (transport integrity is out of scope).

### What the verifier consumes

Only `(verifying_key, proof, public_inputs)`. Claims below are conditional on those
three being the ones xark produced from a fixed, audited artifact.

### Groth16 as a soundness oracle

We treat the pairing equation `e(A, B) = e(α, β) * e(vk_x, γ) * e(C, δ)` as a sound
NIZK argument of knowledge for satisfaction of the R1CS we emitted, modulo
discrete-log assumptions on BN254 and the trusted-setup assumption. **What we
constrain into the R1CS is enforced; what we leave outside is unconstrained and the
prover chooses freely.** So the soundness argument reduces to: *for every gadget, the
emitted R1CS constraints imply the claimed input/output relation.*

### Proofs are not unique (replay)

A Groth16 proof attests to a statement (the public inputs), not to one byte
string: anyone holding a valid proof can re-randomize it into a different valid
proof of the same public inputs, without any secret. The verifier's `*_strict`
entry points reject non-canonical *encodings* of the proof's points; they can't
reject a re-randomized proof, which is canonical. So an application must never
use proof bytes (or their hash) as a replay or "already used" key. Replay
protection belongs in the public inputs: a nullifier or nonce the circuit
derives from a secret, or the signer or context the proof is for, recorded by
the application. The generated verifier crate's README says the same.

### Trusted setup

We assume τ (Powers-of-Tau toxic waste) and the circuit-specific γ, δ were and remain
unknown to the prover. α, β, γ, δ are public in the VK. See [§3](#3-trusted-setup).

### Out of scope

We are explicitly *not* defending against:

* **A circuit/gadget that leaves a hint output unconstrained.** Our hint model
  assumes every `hint_*` output witness is pinned by surrounding R1CS constraints
  (see [§2.16](#216-hint-outputs-advice)); constraining every hint value is the
  author's/gadget's responsibility.
* **A future arkworks BN254 regression.** We pin `ark-bn254` / `ark-ff` / `ark-ec`
  via Cargo.lock; bumping them requires re-running the differential tests against
  `ark-groth16` (`crates/groth16/tests/prover.rs`) and the serialization round
  trip (`gadgets/tests/tests/it/serialization.rs`).
* **Side-channel leakage in the prover.** No constant-time guarantees; do not run the
  prover on untrusted hardware.
* **Side-channel leakage in trusted-setup randomness.** `OsRng` is a primitive; if
  host entropy is compromised, so is the setup.
* **Curve-level attacks on BN254.** ~100 bits against Special TNFS; consumers needing
  more should not use BN254 Groth16.

## 2. Per-gadget soundness sketches

Each gadget lives in its own `xark-*` crate. Each states the relation enforced, the
R1CS rows emitted, and why the rows imply the relation over `Fr = BN254 scalar field`.

### 2.1 Booleanity (`Field::require_bool`)

`crates/lang/src/lang.rs`. **Relation:** any satisfying assignment has
`x ∈ {0, 1}`. **Constraint:** `x * x = x`. **Argument:** `Fr` is a prime field
(integral domain); `X·(X−1)` has roots exactly `{0,1}`, so the row holds iff
`x ∈ {0,1}`. **Cost:** 1. **Lean:** `boolean_sound` in `formal/Formal/Gadgets.lean`.

### 2.2 `Field::to_bits` (range gadget)

`crates/lang/src/lang.rs`, lowered by `decompose_bits_gated` in
`crates/frontend/src/builder.rs`. Width cap `N ≤ 253`, a compile-time assertion.

**Relation.** For `x` and width `n ≤ 253`, outputs booleans `b_0..b_{n-1}` with
`Σ 2^i·b_i = x`, so `x < 2^n`.

**Constraints.** Bits `1..n−1` are hinted and pinned by `w·w = w`; bit 0 is the linear
form they leave, `b_0 = x − Σ_{i≥1} 2^i·b_i`, pinned by `b_0·(b_0 − 1) = 0`. The
recomposition is built into `b_0`, so no separate recompose row.

**Argument.** Each `b_i ∈ {0,1}` by §2.1, and `b_0`'s definition makes `x` the
little-endian integer of those bits. Uniqueness needs `[0, 2^n−1]` to inject into
`Fr`. BN254 scalar field order `r ≈ 2.188×10^77 < 2^254`, so `n ≤ 253` keeps
`2^n ≤ 2^253 < r` and the bit pattern is unique.

**Boundary (load-bearing).** With `n ≥ 254` a prover could find two distinct patterns
in `[0, 2^n−1]` with `Σ 2^i·b_i ≡ x (mod r)` (both `x` and `x + r` decomposable),
breaking every consumer (XOR, AND, range checks). The 253-bit cap is load-bearing;
**do not raise it.** (`Field::to_bits_canonical` covers all 254 bits by also requiring
the bits to spell a number `≤ r − 1`.)

**Cost.** `n` rows and `n − 1` new variables. **Lean:** `model_sound` in
`formal/Formal/ToBits.lean`, over the exported rows.

### 2.3 XOR (`Field::xor`, `xark_bits::xor32`)

`crates/lang/src/lang.rs` (`Field::xor`, emitted by `emit_xor` in
`crates/frontend/src/builder.rs`); `gadgets/xark-bits/src/lib.rs` (word layer).
**Relation:** `out_i = a_i XOR b_i`, inputs boolean by prior decomposition. **Per
bit:** one row `(2·a_i)·b_i = a_i + b_i − out_i`, with `out_i` a fresh variable.
**Argument:** rearranged, `out_i = a_i + b_i − 2·a_i·b_i` for any field inputs (no
prover freedom in `out_i`), which tabulates to the XOR table for boolean inputs:

| `a_i` | `b_i` | `a_i+b_i−2a_i b_i` |
|---|---|---|
| 0 | 0 | 0 |
| 0 | 1 | 1 |
| 1 | 0 | 1 |
| 1 | 1 | 0 |

Booleanity of the inputs is **not** checked here: on non-boolean inputs the output is
determined but isn't XOR, so callers pass `to_bits` outputs or earlier bit gadgets'
results. With a constant operand the row folds to a linear form. The three-input
`xor3`, `maj3`, `ch` and `chi` are one row each, on the same input assumption.
**Cost:** 32/word. **Lean:** `formal/Formal/BoolOps.lean` (`xor`/`or`),
`formal/Formal/HashOps.lean` (the three-input rows).

### 2.4 AND (`Field::and`, `xark_bits::and32`)

`crates/lang/src/lang.rs`, `gadgets/xark-bits/src/lib.rs`. **Relation:**
`out_i = a_i AND b_i`. **Per bit:** `a_i * b_i = out_i` (product of booleans is
boolean, so no extra boolean check). **Cost:** 32/word.

### 2.5 ADD mod 2^32 (`add32`, `reduce::<N>`)

`gadgets/xark-bits/src/lib.rs`. **`add32`:** the two words' field sum (`< 2^33`) is
decomposed into 33 hinted bits, each pinned boolean, plus one recomposition equality;
the low 32 bits are the result. **`reduce::<N>`** (and `add3`, `reduce::<34>` over
three words): the low 32 bits of a sum `< 2^N`, `33 ≤ N ≤ 253`; bits `0..N−1` are
hinted and pinned boolean and the top carry `t` they leave is pinned by
`t·(t − 2^(N−1)) = 0`. **Argument:** bits boolean by §2.1; the sum is below `2^N ≤
2^253 < r`, so the decomposition is unique (§2.2) and `result` is the low 32 bits of
the integer sum. **Cost:** `add32` 34; `reduce::<N>` `N`. **Lean:**
`formal/Formal/Add32.lean`, `formal/Formal/Reduce.lean` (sound with no input
assumption).

### 2.6 SHA-256 compression

`gadgets/xark-sha256/src/lib.rs`. `K256[0..64]` and schedule mirror NIST FIPS 180-4
§6.2. **Relation:** 16-word block + 8-word state → post-compression state.
**Constraints:** `Σ`/`σ` are one `xor3` row per bit, `Maj` one `maj3` row, `Ch` one `ch`
row; modular sums are `reduce::<N>` (§2.5); `rotr`, `shr` are pure index permutations
emitting *zero* constraints. **Argument:** the composition is FIPS 180-4
character-for-character (`σ0/σ1` message schedule; `Σ0/Σ1`, `Ch`, `Maj` working-state
updates; final `state[i]+working[i] mod 2^32`); every primitive is sound by §2.1–§2.5
and permutation ops can't introduce unsoundness, so the unique satisfying assignment
is FIPS 180-4 compression. **KAT:** `sha256_matches_sha2` in
`gadgets/xark-bits/tests/hashes.rs` (vs the `sha2` crate, with an exhaustive witness
search for uniqueness).

### 2.7 Keccak-f[1600]

`gadgets/xark-keccak/src/lib.rs`. 24 rounds over a 5×5 array of 64-bit lanes;
θ/ρ/π/χ/ι. **Argument:** θ reduces to three-input XOR rows (`xor3`) and χ to one `chi`
row per bit; ρ (fixed rotation), π (fixed lane permutation) emit no constraints; ι XORs
a constant into lane (0,0). Round constants are `RC[0..24]` from FIPS 202. **KAT:**
`keccak256_matches_sha3` in `gadgets/xark-bits/tests/hashes.rs` (vs the `sha3` crate).

### 2.8 Blake2s

`gadgets/xark-blake2s/src/lib.rs`. Blake2s compression (10 rounds, 32-bit lanes, G
mixing) + streaming wrapper (variable input → 32 bytes). **Argument:** same recipe as
SHA-256 — G reduces to `xor32`, `add32`/`add3`, fixed right-rotations (16, 12, 8, 7);
padding per the Blake2 spec. **KAT:** `blake2s_matches_blake2` in
`gadgets/xark-bits/tests/hashes.rs` (vs the `blake2` crate).

### 2.9 Blake3

`gadgets/xark-blake3/src/lib.rs`. Single chunk only: the message is at most 1024
bytes, a compile-time assertion (multi-chunk tree hashing is not implemented).
**Argument:** compression nearly identical to Blake2s with different mixing constants
and message permutation, per the BLAKE3 spec. **KAT:** `blake3_matches_blake3` in
`gadgets/xark-bits/tests/hashes.rs` (vs the `blake3` crate).

### 2.10 Poseidon2 permutation

`gadgets/xark-poseidon2/src/lib.rs`. Constants are the Horizen Labs reference
Poseidon2-BN254 parameter set (`poseidon2_instance_bn256.rs`), **vendored verbatim, not
re-derived.** **Relation:** `T = 3`, `R_F = 8` full rounds, `R_P = 56` partial rounds,
S-box `x^5`, external matrix `M_E = circ(2,1,1)`, internal matrix `M_I` (diagonal
`[1,1,2]` − 1, i.e. `[[2,1,1],[1,2,1],[1,1,3]]`). **Argument:** each `x^5` is three
R1CS muls (`t=x*x`, `u=t*t`, `out=u*x`), each pinning its output; round constants and
both linear layers are linear and emit no rows (240 rows in all). Field-native (no bit
decomposition), so the only soundness-relevant arithmetic is R1CS-native mul/add.
**Load-bearing:** the parameter set — if the upstream reference table has a soundness
bug, we inherit it. **KAT:** `poseidon2_perm_matches_reference_vector`,
`poseidon2_perm_zero_input`, `native_perm_matches_reference_vectors`,
`native_matches_the_circuit` (`gadgets/xark-poseidon2/tests/vec.rs`).

**Commitments and nullifiers.** `commit` and `nullifier` are `hash`'s sponge (rate 2,
capacity 1, inputs added into the rate lanes) with the capacity lane seeded with
`2^64 · domain + N`, domain 1 and 2. `hash2` seeds it with `0`, `hash` with `N < 2^64`,
and Schnorr's challenge (§2.12) with its 16-byte ASCII tag in the domain place, so no
two of them start the permutation from the same state: a sponge whose capacity starts
from distinct values computes independent functions (Bertoni et al., "On the
indifferentiability of the sponge construction", Eurocrypt 2008), and a commitment
equals a nullifier or a Merkle node only by a Poseidon2 collision. The length is in the
seed, so inputs of different lengths don't collide either. Their rows are the
permutation's and linear combinations; nothing new is proven. `commit` hides its inputs
only if one of them is a random secret; the circuit can't check that. Domain 3 is kept
for authenticated encryption. **Challenges.** `challenge::<N, BITS>` is the low `BITS`
bits of `hash(transcript)`, with no domain of its own: it is that hash, by design, and a
protocol with more than one kind of challenge puts a label in the transcript. The bits
come from `to_bits_canonical` (§2.2), so a prover can't choose another representative
and with it another challenge. **KAT:** `native_modes_match_the_reference` (against
`poseidon2_ref.py`, which writes them from their definitions), `domains_are_separate`,
`commit_and_nullifier_in_a_circuit` (swapped outputs refused, also by exhaustive
witness search) and `challenge_in_a_circuit` (`gadgets/xark-poseidon2/tests/modes.rs`).

### 2.11 AES-128/256 encryption

`gadgets/xark-aes/src/lib.rs`. AES-128 and AES-256 blocks, CTR mode and GCM; all are
forward-only (no inverse cipher). **Relation:** per-block 10-round AES-128 or 14-round
AES-256 over GF(2^8); GCM adds a GF(2^128) multiply (`gf128_mul`) for GHASH.
**Argument (S-box):** a select over the constant 256-byte FIPS-197 table (`sbox`, 34
rows): the one-hot of the low nibble (11 rows), a binary mux over the high nibble (15
rows), and `to_bits::<8>` of the selected byte (8 rows). The input bits must be
boolean (every caller passes `to_bits` or XOR outputs); the outputs are then exactly
`SBOX[x]`'s bits. `formal/Formal/AesSbox.lean` proves the select sound over its rows
and the table equal to `affine(x⁻¹)` in GF(2^8).

ShiftRows is a pure permutation (0 constraints); MixColumns/AddRoundKey are byte-wise
XOR with `xtime`; key expansion reuses the S-box and `Rcon`. **KAT:**
`aes128_matches_fips_kat`, `aes256_matches_fips_kat`, `sbox_matches_fips_table`
(all 256 inputs), `key_schedule_matches_fips`, `gf128_mul_matches_ghash`
(`gadgets/xark-aes/tests/vec.rs`).

### 2.12 Grumpkin curve (point add + MSM)

`gadgets/xark-grumpkin/src/lib.rs`. Affine `(x, y)` on Grumpkin `y² = x³ − 17` (base
field BN254 `Fr`); there is no point at infinity. `ec_add` / `ec_double` are
**incomplete** affine formulas: the slope is hinted and pinned by a guard
`denom · inv = 1`, unsatisfiable at `x1 = x2`, so an exceptional case can't be forged,
only refused. `scalar_mul`, `wide_scalar_mul` and `multi_scalar_mul` use an **offset**
accumulator with one fused double-and-add per bit over signed digits `±P` (the MSM adds
`±(P₀ ± P₁)` from a shared table), then add a compile-time correction `corr = −2^N·O`;
the fused step's second slope needs no guard because Grumpkin has no point with
`y = 0` (`formal/Formal/DoubleAdd.lean`). Points are pinned on the curve
(`enforce_on_curve`) and `scalar_mul` pins its bits boolean. An honest prover fails
when the result is the identity, on `P₀ = ±P₁` for the MSM, and otherwise only on
inputs that need `O`'s discrete log. Each is proven sound over its exported rows
(`formal/Formal/{ScalarMul,WideScalarMul,MultiScalarMul}.lean`). **KAT:**
`scalar_mul_matches_ark_grumpkin`, `wide_scalar_mul_matches_ark_grumpkin`,
`msm_matches_reference_vectors`, and the negatives
`scalar_mul_rejects_zero_off_curve_and_offset`, `scalar_mul_rejects_a_non_boolean_bit`,
`msm_rejects_degenerate_inputs` (`gadgets/xark-grumpkin/tests/vec.rs`).

**Schnorr** (`gadgets/xark-grumpkin/src/schnorr.rs`) checks `s·G = R + e·P` with two
`wide_scalar_mul`s and one `ec_add`, so the edges above refuse rather than accept. The
challenge `e` is a Poseidon2 sponge over `R`, `P` and the message, its capacity seeded
with a tag and the length. `R` is pinned on the curve (and `P` inside
`wide_scalar_mul`); Grumpkin has cofactor 1, so no subgroup check is needed. `G`
enters `wide_scalar_mul` as two witnesses pinned to its coordinates, so both calls
are the proven template on plain plugs (`lean-export --coverage`: covered). Two
integer comparisons, glue outside any proven template, make the scalars unique: `s ≤ n − 1`
(else `s + n` verifies too), and the hinted limbs of `e` recompose to the digest and
are `≤ r − 1` (else `e + r`, a different scalar, would also recompose to it mod `r`).
Each walks the bits `wide_scalar_mul` already made, MSB first, as `to_bits_canonical`
does. **KAT:** `host_signer_matches_the_known_answer` (against `schnorr_ref.py`,
plain-integer Grumpkin), `circuit_accepts_host_signatures`, and the negatives
`circuit_rejects_tampering` (wrong key or message, tampered `R` or `s`, off-curve `R`
or `P`, `s = 0`, `s = n`) and `circuit_rejects_non_canonical_s`
(`gadgets/xark-grumpkin/tests/schnorr.rs`).

### 2.13 Merkle membership (Poseidon)

`gadgets/xark-merkle/src/lib.rs`. Folds a Poseidon 2-to-1 compression
(`xark-poseidon`) up an authentication path. **Relation:** `node₀ = leaf`,
`nodeᵢ₊₁ = hash2(cond_swap(bᵢ, nodeᵢ, sᵢ))`, `merkle_verify` asserts
`node_DEPTH == root`, with `DEPTH` a const generic. **Argument:** `cond_swap` (halo2's
one-product swap) constrains `bᵢ·bᵢ == bᵢ` itself and outputs `a' = a + b·(s − a)`,
`s' = s − b·(s − a)`; a boolean bit makes this a genuine conditional swap (no third
value reachable), so the only prover freedom is the position bit — the intended
membership freedom. Compression determinacy is Poseidon's (field-native). **FV:**
`formal/Formal/CondSwap.lean`, over `cond_swap`'s exported rows: `soundness` (no input
assumption), `completeness` (a bit selector), and `root_binds` (the levels compute
`merkleRoot H leaf path`, assuming, not proving over `hash2`'s rows, that they compute a
function `H`, and that each level emits the template's rows); bridge `merkle_matches_lean_model`. **KAT:**
`xark-merkle`'s `tests/vec.rs` (honest path accepted; wrong root, tampered sibling,
non-boolean bit, and each tampered witness value rejected).

**Poseidon2 trees** (`gadgets/xark-merkle/src/poseidon2.rs`) are the same fold over
`xark_poseidon2::hash2`, with no `#[gadget]` of their own. `merkle_append` folds two
leaves up one path: `leaf` through `cond_swap`, `empty_leaf` through the swap written
out (`a + b·(s − a)`, one product), whose bit `cond_swap`'s row already made boolean;
it asserts the second fold equals `old_root` and returns the first. So the new tree is
the old one with one slot, then empty, written; which slot is the caller's to bind.
The indexed tree (Aztec's): a leaf is `hash([value, next_index, next_value])`,
`indexed_non_membership` asserts the low leaf is in the tree and `value < x` and
(`next_value = 0` or `x < next_value`), with `Field::lt::<BITS>`, which range-checks
both operands below `2^BITS`, `BITS ≤ 252`, so the comparison is on integers and can't
wrap. That proves `x` absent from a tree that is a sorted list; `indexed_insert` keeps
it one (the low leaf rewritten in place to point at `x`, the new leaf appended in an
empty slot) from the head `(0, 0, 0)`. **KAT:** `tests/poseidon2.rs` (roots from
`merkle_ref.py`, the Python Poseidon2; round trips; a wrong sibling, flipped and
non-boolean bits, a written slot, present values and low leaves whose range misses
`x` rejected; each tampered witness value rejected; at depth 2 an exhaustive witness
search finds one witness for each honest input and none for each forgery).

### 2.14 xark-IR arithmetic → R1CS lowering

**Files.** `crates/ir/` (arithmetic ops) and `crates/prover/` (R1CS synthesis).
**Relation.** Each assertion asserts
`q_c + Σ coef_k·w_k + Σ q_M_i·a_i·b_i = 0`; `require_eq(x, y)` lowers to the `x−y=0`
form. **Constraints (by mul-term count):**

* **0 mul terms:** `0 * 0 = -(linear + q_c)`, forcing `linear + q_c = 0`.
* **1 mul term `q_M·a·b`:** `a * (q_M·b) = -(linear + q_c)`.
* **`m > 1` mul terms:** allocate `t_i`, emit `a_i·b_i = t_i` each, then one linear row
  `Σ q_M_i·t_i + linear + q_c = 0`.

**Argument.** All three are equivalent to `expression = 0`; the `t_i = a_i·b_i` rows
uniquely determine each `t_i` from the witness, so the final row evaluates to the
original expression as a field-element identity.

### 2.15 Public input ordering

**Files.** `crates/prover/` (synthesis) and `crates/ir/` (variable table, each
`Public` var recorded in declaration order). **Relation:** the verifier consumes public
inputs in the *exact same order* the prover provided; a mismatch would silently accept a
proof for a different statement. **Argument:** the prover allocates public-input
variables in signature order **before any arithmetic constraint is lowered**, so the
R1CS matches the verifier's expected order. The circuit digest folds every row's
variable indices, so a reorder that moves a public input changes the digest. **Tests:**
the `reorder_pi` example (public inputs interleaved with a private one) proves and
verifies on chain (`gadgets/tests/tests/sbpf.rs`); `reordering_variables_breaks_the_proof`
(`crates/groth16/tests/prover.rs`) checks a key doesn't fit a renumbered circuit.

### 2.16 Hint outputs (advice)

**Where.** `hint_*` primitives (`Field::hint_inverse`, `Field::hint_bit`, …) in `crates/lang/`
(the `lang` module) and their witness-solver counterparts in `crates/ir/src/solver.rs`.
**Relation.** A hint allocates a fresh witness the prover fills, with **no constraint at
the hint itself**. **Argument.** Soundness relies on a gadget-authoring invariant: every
hint output must also be referenced by ≥1 surrounding R1CS constraint that pins its value
(canonically "supply `w = x⁻¹` as advice, then require `x·w = 1`"). **If a gadget emits a
hint output that is not subsequently constrained, that witness is free and the proof is
unsound** — an explicit out-of-scope assumption per [§1](#1-threat-model): constraining
every hint value is the author's/gadget's responsibility.

### 2.17 Witness branches and witness-only regions

**Where.** `crates/frontend/src/{interp,host,builder}.rs`; semantics in
`crates/frontend/README.md` and [subset.md](subset.md#branches-on-witness-values).
**Branches.** Both arms of a witness `if` run; an arm's requirements are emitted as
`g · (a − b) = 0` and its hints pinned to 0 where it isn't taken (Lean: `gated_sat`,
`guard_mul`, `pin_dead`, `select_taken`). A requirement inside an arm is therefore
**vacuous when the arm isn't taken** — review that every check a circuit relies on
unconditionally sits outside any witness branch. **Witness-only regions**
(`witness_begin()`/`witness_end()`) emit no constraints at all: a value computed inside is
free until pinned afterwards, and a requirement inside is not enforced. The frontend's
memo tables — the bit-decomposition cache, select and product reuse, proven booleans,
proven bounds — are **only fed by emitted rows**, so recomputing a value after the region
constrains it afresh (`witness_regions_leave_no_proven_facts` in
`crates/lang/tests/snapshot.rs`). Native integer and `bool` ops, and `Field` comparisons
(their result is a `bool` later code trusts), keep their rows inside a region
(`witness_regions_keep_field_comparisons`). Each arm of a witness branch starts in the
region state the branch was reached in: an arm that diverges inside a region is dropped with
it, and a region that would straddle a branch is refused
(`witness_regions_end_with_a_diverging_arm`, `witness_regions_dont_straddle_branches`).
Review each region's outputs for a pin.

### 2.18 `xark-rsa` RSA-2048 PKCS#1 v1.5 SHA-256

The relation is `sig < n`, `2^2047 <= n < 2^2048`, and
`sig^65537 ≡ EM(n, digest) (mod n)`, with `n` and the digest public and the
signature private. The byte entry point takes the zkGolf big-endian octet
strings (256-byte modulus/signature, 32-byte digest) and packs them to 25×82
limbs with `to_bits::<8>`; the whole-number entry point converts 17×121 limbs;
the typed `verify_sha256`/`verify_sha256_words` range-check their limbs.

The 25×82 chain's range checks and per-step carries are Lean templates.
`range_check_q`/`range_check_r` are 25 `range_derived` blocks
(`Formal/RangeDerived.lean`; `Formal/RangeCheckQ.lean`, `RangeCheckR.lean`), and
`grouped_column_step` is a `#[gadget]` whose 89-bit carry check is proven
(`Formal/GroupedColumnStep.lean`). A group's carry is a witnessed
`num / 2^164`, pinned by `num = 2^164·k` and by the hint's remainder being
zero; its 89-bit range check is what proves the division exact over the integers
(a non-divisible numerator's quotient is at least `Fr/2^164 > 2^89`). The carry is
a witness rather than an affine `num·2^-164` at a cost of two rows per step
(`rsa2048_pkcs1_sha256`: 125,856 rows, 816 more): the next call then reads a variable, which is
what makes the whole circuit exportable. `Formal/GroupedColumns.lean` proves the
telescope: 24 carry rows plus the top row `d 48 + k 23 − BI = 0` imply the column
identity `Σ_{c<49} d c · 2^(82c) = 0`, over the integers, with no dependence on
the Rust row order, and reads the columns out of the limbs (`val a · val b =
val q · val m + val r`, `mul_eq`; `square_eq`/`fused_final` are its square and
encoded-message cases). `Formal/GroupedCarry.lean` closes the field→integer step:
row 0 pins `num = 2^164·k` in the field (`pin_eval`, `decide +kernel` against
the export), and when the numerator is canonical (`0 ≤ num < r`) and the carry
below `2^89`, `num = 2^164 · k` holds over the integers, not only mod `r`
(`carry_row`; both sides are then below `2^253 < r`), straight from the rows
(`carry_of_sat`). `Formal/Shadow.lean`'s integer shadow discharges the field half of
that: `carry_of_sat_shadow` needs only `0 ≤ shadow σ numZ < r` — an arithmetic
bound on the numerator written over the call's plugs (`shadow_numZ`) — because a
field value that is the cast of an integer, with both in `[0, r)`, *is* that
integer (`shadow_eq_of_eval`).
That is the whole no-wrap argument, given the column bounds. `Formal/Norm.lean`
reproduces the frontend's term normalization (sorted by variable, merged, zeros
dropped) so a model built with `LC.bind` can be compared with the exported rows, and
`Formal/GroupedColumnsGadget.lean` / `GroupedColumnsSquareGadget.lean` model the two
chain templates (`a·b` and the CSE'd `a·a`) row by row, `rows_eq` by `decide +kernel`,
and prove their contracts: under the limb bounds the product rows, the 24 step
instances and the top row give `val a · val b = val q · val m + val rhs` (with `b = a`
for the square). The template is the gadget's, so its rows are the production call's. `Formal/RsaChain.lean`
then states the chain's top level: `n_bits` (the modulus is 2048 bits from the
`n_top` pin), `squarings` (16 squarings keep `acc ≡ sig^(2^k)`), and `chain`
(16 squarings plus the terminal `acc·sig = q·n + em` give
`em ≡ sig^65537 (mod n)`). `Formal/RsaConvert.lean` does the same for
`convert_wide`: the 25 carry rows (with the top quotient zero) telescope to
`Σ y_j·2^(82 j) = Σ x_i·2^(121 i)`, so the 17×121 and 25×82 paths denote one
number. `Formal/RsaBytes.lean` gives `bytes_to_wide`'s two packing identities, so
the octet input and the 25×82 limbs also denote one number, and
`Formal/RsaEm.lean` proves `sha256_em_bits_82`'s constant is the RFC 8017 prefix
(`decide +kernel` against the limb literals) and that the digest's bits add the
digest's integer. Each step's identity is a model theorem, and the two chain
gadgets' templates instantiate them. The EM vector is a proven gadget too:
`sha256_em_bits_82` emits no rows, its template pins the encoded message's 25 82-bit
limb linear combinations, and `Sha256EmBits82.soundness` proves each output limb is
`emOut` of the digest bits (coverage: its `rsa2048_pkcs1_sha256` call is covered with no
assumptions). The byte packing's rows still have no separate template model; their
identities are proved from the exported rows instead (`chainN_eq_bytes`,
`chainSig_eq_bytes`, and `chainEm_bytes_32`, which turns the EM's 256 digest bits
into the 32 public digest bytes), so the byte statements do not rest on those rows
being modelled.

The composition is a theorem over the exported circuit. `Sat circuit σ` is the
production rows (125,856 in 597 segments, `fnv1a64:860142cc226105b8`); the composition
reaches the 17 chain calls by segment index, applies the two gadget contracts under the
adjacent `range_check_q`/`range_check_r` bounds, matches the chain's limb vectors by
linear-combination equality, and composes `RsaChain.chain` with `RsaEm.em`
(`chain_congruence_em`). The byte layer then proves the chain's modulus is the 256-byte
big-endian `n` (`chainN_eq_bytes`), the first accumulator is the 256-byte `sig`
(`chainSig_eq_bytes`), the modulus has 2048 bits (`n_bits`, from the `n_top` glue row),
and `chain_congruence_public` states
`EM_PREFIX + Σ_{k<32} digest_k·256^(31−k) ≡ sig^65537 (mod n)` over the public bytes.

`minus_one` and `sig < n` are the same treatment. `Formal/Circuits/Rsa2048Pkcs1Sha256/SigLt.lean`
through `SigLt5.lean` read s544's `is_zero` bits and borrow rows, prove every borrow is
0 or 1 (`bBit`, `borrowBit`), give the per-limb value formula
`out_i = n_i − borrow_i + 2^82·borrow_{i+1}` by cases on the borrow bits (no subtraction
crosses a cast), telescope it to `val (minus_one n) = chainN − 1`, and apply
`require_lt::<25,82>`'s `Spec` at s545 for `sig ≤ chainN − 1`, hence `sig < n`.
`VerifyWide.lean` names the three byte operands and bundles the facts as
`verify_wide_spec`: `n`'s 2048 bits, `sig < n`, `EM < n` (the prefix's leading `0x00`
keeps `EM < 2^2040`, and `n ≥ 2^2047`), and `EM ≡ sig^65537 (mod n)`. With both range
facts the congruence is the canonical-residue equality `sig^65537 mod n = EM`
(`rsa_verify_equation`), the check a PKCS#1 verifier runs. The digest is a public
input: the theorem is about the RSA relation for that digest, not that the digest is
any message's SHA-256.

`Rfc8017.lean` states the conformance target independently: it writes RFC 8017's
`OS2IP`/`I2OSP`, the SHA-256 EMSA-PKCS1-v1_5 encoding and
`RSASSA-PKCS1-v1_5-VERIFY`, and proves `verify_wide_spec` entails the verifier
returning `true` for the 2048-bit / SHA-256 / `e = 65537` instance
(`verifySignature_true`), plus zk.golf's interface assumptions
(`rfc8017_assumptions`: the three octet strings and `HasBitSize n 2048`). That is the
statement zk.golf's `RSASSAPKCS1v15` challenge takes as its `Spec`; the file is a
transcription of RFC 8017, not of zk.golf's unlicensed source.

The 17×121 (whole-number) example gets the same treatment in
`Formal/Circuits/Rsa2048Pkcs1Sha256/Words*.lean`, over the exported `Rsa2048Pkcs1Sha256Words` circuit
(139,868 rows in 89 segments, `fnv1a64:1758a6b6ad3aeb24`): the input-reader bounds,
`convert_wide`'s value identity and the 2048-bit modulus, `minus_one(n) = n − 1`,
`sig < n`, the 16 square identities, the chain congruence
`EM ≡ sig^65537 (mod n)`, and the terminal call's EM array bound. That bound is
`Formal/Circuits/Rsa2048Pkcs1Sha256/WordsEm.lean`'s `w_hEm`: the final `grouped_columns` call's
`r` array is the `sha256_em_bits_82` output, a `2^t`-weighted sum of the 32 `to_bits`
calls' digest bits, and each of those bits is 0 or 1 by the gadget's contract over the
same rows, so `weighted_ltW` puts every limb below `2^82` — the words analogue of the
byte path's `EmBits`/`PackBound`. `w_verify_wide` bundles the facts as
`2^2047 ≤ n < 2^2048 ∧ sig < n ∧ EM ≡ sig^65537 (mod n)`, with no hypothesis left. A
failed check leaves the circuit unsatisfiable — the prover cannot produce a proof — so
rejection is not a `false` return; the crate's tests pin `sig == n`, `sig > n`, a
2047-bit `n`, a flipped signature byte and a tampered digest, on both entry points.

`examples/rsa2048_pkcs1_sha256_hashed` closes the remaining gap in the *circuit*: the message is
private, `xark_sha256::sha256` hashes it in-circuit (53 bytes, one padded block), and
its eight 32-bit words feed `verify_sha256_words`, so the relation the example proves is
RFC 8017's with `digest = H(M)`, sharing `rsa2048_pkcs1_sha256`'s key (157,438 rows in the export;
`xark inspect` reports 156,460 constraints; `cfc0560f…`/`a3f6f8c9…` in
`tests/stable-digests.txt`). Its Lean side is now complete, in
`Formal/Circuits/Rsa2048Pkcs1Sha256HashedProof/` over the exported circuit
(`fnv1a64:6cd9149823d46029`, 11,254 segments):

* `Em.lean` bounds the encoded-message array from the 256 `require_bool` rows that pin
  the digest bits; `EmEq.lean`'s `xchainEm_eq` reads the terminal call's 25 `r` plugs as
  `emOut` of those bits through the zero-row `sha256_em_bits_82` contract, so the
  encoded message is `EM_PREFIX + Σ_{j<256} digestBit_j·2^j`.
* The RSA half: `Transport.lean` proves the circuit's 17×121 tail is the *words*
  circuit's tail (139,868 rows, proved end to end) under one piecewise
  variable→linear-combination substitution `rhoF` (`+53`, `+32296`, `+32552`, with the
  words digest byte and its seven `to_bits` witnesses fabricated from the new digest
  bits), so all 89 segments transport (`sat_words`). `wbit_eval` is what makes the
  fabrication sound: the words bit combination telescopes to the new digest bit. The
  25-row EM glue is not a special case — it is `Transport.row_87`, the same `rhoF`
  pullback as every other segment, a 25-row equality after the frontend's term
  normalization (`canonRow`). `Tau.lean` is now only that bind/canonicalization layer
  (`sat_bind_iff`, `canonRow`, `sat_bind_canon`) and holds no EM-specific proof.
  `XVerify.lean`'s `x_verify_wide` gives
  `2^2047 ≤ n < 2^2048 ∧ sig < n ∧ EM ≡ sig^65537 (mod n)`; `x_verify_wide_full` adds
  `EM < n`, and `x_end_to_end_canonical` states the check a PKCS#1 verifier runs,
  `sig^65537 mod n = EM` (the analogue of `Rsa2048Pkcs1Sha256/VerifyWide.lean`'s
  `rsa_verify_equation`).
  `x_chain_congruence_em` is the same relation in the RFC 8017 form.
* `XConvert.lean` connects the chain's converted 25×82 limbs to the public input:
  `xChainN_eq_public` and `xSig_eq_public` write them as
  `Σ_{i<17} pn (xcallAt 0) σ i · 2^(121i)` (the signature's reader is `xcallAt 1`), so
  an assignment that only fixes the public plugs still determines the chain's `n` and
  `sig`.
* The SHA-256 half: `Schedule.lean` models the 46 extension steps the circuit emits
  (including the 32/52/64-call folding cases and the padded block bytes) and proves
  `step_sem`; `SchedVal.lean` proves the spec recurrence `schedVal_step` (which the
  reversed-accumulator definition of `schedule` had left implicit) and that the
  circuit's word equals `schedVal` of `blockVals (padBlock msg)`; `Rounds.lean` proves a
  parameterised `round_sem` (`e' = (d+h+Σ1+Ch+K+W) % 2^32`,
  `a' = (e'+2^32−d+Σ0+Maj) % 2^32`) for rounds 2..61 and `RoundsChecks{0..5}.lean`
  checks every emitted round block against the model by `decide +kernel`; `Special.lean`
  and `Special2.lean` do the same for rounds 0, 1, 62 (the `reduce::<36>` round) and 63
  (the unfused feed-forward sums); `Chain.lean`/`Chain2.lean` compose them:
  `xstate64_eq_rounds_uncond` says the circuit's 64 rounds are
  `Xark.Sha256Spec.rounds (schedule (blockVals (padBlock (bytesBits msg)))) (initState H0)`.
* `Digest.lean`: `xdigestWord_eq` identifies the eight feed-forward lanes with
  `compressVal`'s, `x_digest_bit` says each of the 256 digest-bit variables is the
  corresponding bit of `Xark.Sha256Spec.sha256` of the message bits, `x_end_to_end`
  assembles `sig^65537 ≡ EM_PREFIX + Σ_j H(M)_j·2^j (mod n)`, and `x_kat` pins the
  eight words to `0x715976a6 … 0x41c96baa` at the example's message.

The digest is the spec's `Xark.Sha256Spec.sha256`, a transcription of FIPS 180-4
(`Sha256Spec.lean`); `Sha256Spec.sha256_kat` pins that spec **at the example's message**
(the eight words are the digest the RSA test vector's host-side hash produces for the
53-byte message), not across messages or lengths. The scope, precisely: a per-circuit
composition for the one message length here — 53 bytes, 424 bits, one padded block.
There is no second length, no NIST vector set, and no reusable `sha256` gadget contract:
the digest binding is this circuit's own composition, so another circuit's in-circuit
hashing, or another message length, needs its own composition (the segment bases are
tabulated in the bridge skill note).

The `require_lt::<25,82>` and `range_check_limbs::<17,121>` rows have Lean
templates; the byte packing uses the base `to_bits` (8-bit) template. `n`'s
oddness/semiprimality is deliberately not proven: the verifier's key allowlist or
certificate chain is the trust anchor.

## 3. Trusted setup

### Assumption restated

The VK contains group elements derived from the trapdoor `(τ, α, β, γ, δ)`.
**Soundness assumes the prover does not know any of these.** Knowing `τ` (phase-1)
breaks every circuit sharing the Powers-of-Tau ceremony; knowing `(γ, δ)` (phase-2,
circuit-specific) breaks only that circuit.

### Current state

| Setup mode | Randomness | `production_safe` | metadata `setup_mode` |
|---|---|---|---|
| `xark setup` (no `.ptau`) | `OsRng`, or `ChaCha20Rng(seed)` with `--deterministic-rng <seed>` | `false` | `"single-party"` (`"insecure-dev-mode"` before 0.3) |
| `xark setup --ptau-file` | snarkjs Powers-of-Tau (phase-1) + one phase-2 contribution | `true` | `"phase2-from-ptau"` |
| `xark ceremony …` | snarkjs Powers-of-Tau (phase-1) + multi-contributor phase-2 MPC | `true` | `"phase2-from-ptau+mpc[N contributors]"` |

`KeyMetadata` (`crates/backend/src/keys.rs`) includes: `setup_mode: String`;
`production_safe: bool` (`false` for a key made without a `.ptau`); `deterministic_rng_seed:
Option<u64>` (present only when the operator chose reproducibility); `ptau_source:
Option<String>`; `phase2_seed_hash: Option<String>` — SHA-256 of the seed used to derive
`(γ, δ)`; **the seed itself must be discarded immediately after setup.**

### Single-party trapdoor lifecycle

Without a `.ptau`, the trapdoor exists transiently in process memory during
`xark-groth16`'s `dev_setup`. The only durable artifacts are the proving key
(trapdoor *exponentiated into group elements*, not the scalar) and VK; recovering the
trapdoor requires solving discrete log on BN254. So an `OsRng` key is a sound single-party
setup: it rests on trusting the operator, with no public transcript to show for it. A seeded key
(`--deterministic-rng`) is different: anyone with the seed recovers the trapdoor. `xark export`
accepts any key and records which it is in the verifier crate's `SETUP`: `single-party`,
`seeded` (with a warning), `ceremony` (two or more contributors; a ceremony of one is
`single-party`), or `unknown` when there is no `metadata.json`.

### Production setup

Requires a Powers-of-Tau transcript plus a phase-2 contribution. Both **implemented**:
`ptau.rs` parses snarkjs `.ptau` (with admissibility checks), `xark-groth16`'s
`phase2_setup` derives the phase-2 keys, `ceremony.rs` drives a multi-contributor MPC (Schnorr PoKs +
δ-consistency), via `xark ceremony {init,contribute,verify,finalize}`. A key made without a
`.ptau` gets `production_safe: false`, and `xark prove` takes `--deterministic-rng` only for
such a key. See
[`docs/trusted-setup.md`](trusted-setup.md).

## 4. Known unaudited paths
- `xark-rsa`: the whole 25×82 composition is a Lean theorem, not hand-proved. The
  per-gadget templates are exported and proven (`range_check_q`/`range_check_r`,
  `grouped_column_step`, `require_lt`, `range_check_limbs`, `to_bits`),
  `Formal/GroupedColumns.lean` proves the carry telescope as a model, the two chain
  templates are modelled row by row (`GroupedColumnsGadget.rows_eq`,
  `GroupedColumnsSquareGadget.rows_eq`), and the composition itself — `square_lazy`,
  `fused_final`, `convert_wide`, `bytes_to_wide`, `minus_one`, the `n_top`/EM pin,
  `verify_wide` — is stated end to end: the byte path
  (`Rsa2048Pkcs1Sha256/VerifyWide.lean`'s `verify_wide_spec`), the words path (`w_verify_wide`) and
  the in-circuit-hash path (`x_verify_wide_full`), all in §2.18. What remains unaudited is
  outside those proofs: key validity (oddness/semiprimality) is a caller/allowlist
  precondition, and the host wiring (input assembly, key allowlisting, proof and
  verifier plumbing) and the Groth16 trusted setup have no Lean statement.

* **`xark build`/`test` execute the circuit crate's code.** Compiling runs `build.rs`,
  proc-macros, and (for `xark test`) the test harness with the host toolchain — arbitrary
  code execution, like plain `cargo build`. Treat a circuit crate as trusted source; do
  not run `xark build`/`test` on an untrusted crate.
* **Lowering pipeline not formally verified end to end.** Gadget *relations* are
  mechanised in Lean (`formal/` — non-native field arithmetic, curve laws, ECDSA/EdDSA
  soundness, on-curve membership), and a proptest harness
  (`gadgets/tests/tests/it/fuzz.rs`) covers the verifier's byte inputs and the
  `circuit.xbc` decoder. But the
  Rust→xark-IR→R1CS *pipeline itself* is not proof-assistant-verified (its
  constraint-reducing rewrites and branch guards are, in `formal/Formal/Rewrites.lean`);
  it rests on unit tests, KAT cross-checks (`sha2`, `keccak`, `blake2`, `blake3`,
  `aes`, arkworks Grumpkin), adversarial forged-witness tests, a native-semantics
  fuzzer whose every verdict is an exhaustive witness search
  (`crates/lang/tests/semantics_fuzz.rs`, `xark_ir::witness_search`), and the same
  search over every example's own test inputs and mutations of them
  (`cargo xtask difftest`, on every pull request in `slow.yml`). That includes the
  AES-CTR/GCM circuits and the whole **EdDSA** circuit (about 400k rows, scalar
  multiplication included: every valid signature has exactly one witness, every
  mutated input none), since none of them needs a non-native inverse. The
  **ECDSA** circuits do (their incomplete-affine point operations hint `λ` modulo a
  256-bit prime), which search can't decide, so they are checked in pieces: every
  building block at full size against native references
  (`signature_blocks_are_sound`, `aes_blocks_are_sound` in `snapshot.rs`), and the
  inverse-based point operations over small fields for both curve shapes
  (`small_field_curve_gadgets_are_sound`) and in Lean. What no search covers is how
  the ECDSA blocks are chained in the scalar-multiplication loop (see
  [§6](#6-recommended-audit-scope)); the known-answer and tamper tests cover it.
* **Solana on-chain verifier.** `crates/verifier/` is tested in Mollusk on the real
  `alt_bn128` syscalls (`gadgets/tests/tests/sbpf.rs` — positive across every committed
  circuit plus on-chain negatives) and fuzzed (`fuzz.rs`). **Never deployed to mainnet**;
  not externally audited.
* **Poseidon2 parameters.** Vendored verbatim from the standard reference
  Poseidon2-BN254 set into `gadgets/xark-poseidon2`. **Not independently re-derived.**
* **AES S-box.** A select over the constant FIPS-197 table (§2.11), proven sound over
  its rows in Lean (`formal/Formal/AesSbox.lean`) and checked on all 256 inputs
  (`sbox_matches_fips_table`), but **not independently audited**.
* **Grumpkin embedded-curve arithmetic.** `scalar_mul`, `wide_scalar_mul` and
  `multi_scalar_mul` (`gadgets/xark-grumpkin`) use an **offset** accumulator with one
  fused incomplete double-and-add per bit (signed digits; the MSM adds `±(P₀ ± P₁)` from a
  shared table), sidestepping exceptional cases with x-guards rather than a complete-add
  selector. Each is proven sound in Lean over its exact exported rows
  (`formal/Formal/{ScalarMul,WideScalarMul,MultiScalarMul}.lean`), including the offset
  corrections and, for `scalar_mul`, the booleanity of its bits.
* **Trusted-setup ceremony.** Implemented end-to-end (ptau ingest, phase-2 derivation,
  MPC driver), but **not externally audited**; a real
  deployment's security still rests on off-chain conduct (honest participants, transcript
  integrity).
* **ECDSA-secp256k1 / -secp256r1 and EdDSA-Ed25519.** Implemented
  (`gadgets/xark-secp256k1`, `xark-secp256r1`, `xark-ed25519`) by fake GLV over
  non-native 8×32-bit limbs; each gadget is proven sound over its rows, but the
  scalar-multiplication loop as a whole is not (see [§6](#6-recommended-audit-scope)).
  **Not externally audited.**
* **Side-channel safety of the prover.** Out of scope per [§1](#1-threat-model).

## 5. Release-gating checklist

Walk through before tagging a production release of a circuit deployed via xark:

* [ ] **Keys match the circuit.** The digest `xark build` prints for the deployed
  circuit is the one the keys were made from. It doesn't depend on the rustc
  version (see the toolchain policy in [toolchain.md](toolchain.md#toolchain-policy));
  `Cargo.lock` is committed so the xark version can't drift.
* [ ] **All gadgets used have a KAT test.** Enumerate the gadget crates and
  cross-reference [§2](#2-per-gadget-soundness-sketches).
* [ ] **`circuit_hash` recorded in deployed metadata** and matches what the verifier
  (host `verify` + on-chain programs) expects.
* [ ] **The setup is one the verifier's users can trust.** The exported crate's `SETUP` is
  `ceremony`, or `single-party` where trusting whoever ran setup is acceptable; never `seeded`
  or `unknown`.
* [ ] **`deterministic_rng_seed` is `null` in production metadata.** Non-null means the
  operator chose reproducibility — dev/test only.
* [ ] **Public input order matches the verifier's.** Run end-to-end verify against the
  deployed verifier with the `instruction_data.bin` `xark export` writes (the proof
  followed by the public inputs, in the circuit's order).
* [ ] **Constraint count benchmarked vs a recorded baseline.** Sudden change without a
  source change indicates a backend or artifact regression.
* [ ] **Tampered-input tests cover every public input.** For each `p_i`, a test flips it
  and asserts verify returns false.
* [ ] **Solana verifier program ID matches the deployed `.so`.** Re-build with
  `cargo build-sbf` and confirm the on-chain hash matches.
* [ ] **Operator has read [§4](#4-known-unaudited-paths)** and acknowledged each item
  touching the deployed circuit.

## 6. Recommended audit scope

External auditors should focus first on:

1. **The lowering layer** — `crates/frontend/`, `crates/ir/` and `crates/prover/` (wasm → xark-IR → R1CS)
   plus every gadget crate. A bug here is a soundness break in every downstream circuit.
   Load-bearing sub-claims: [§2.2](#22-fieldto_bits-range-gadget) (253-bit
   boundary), [§2.11](#211-aes-128256-encryption) (table-select S-box),
   [§2.12](#212-grumpkin-curve-point-add--msm) (offset accumulator and guards),
   [§2.10](#210-poseidon2-permutation) (parameter-set inheritance).
2. **The serialization layer** — `crates/backend/src/serialization.rs` and
   `crates/groth16/src/solana.rs` (re-exported by `crates/backend/src/solana.rs`).
   Byte-layout drift would silently make the on-chain verifier read a different proof.
   The little-endian G2 `(c0, c1)` component order and the 32-byte LE limb encoding
   (`encode_g2_le` / `assemble_*_bytes_le`) are the easiest to get wrong; round-trip
   tests in `solana::tests` pin them.
3. **ECDSA scalar multiplication** — the secp256k1 and secp256r1 fake-GLV verify loops
   (`ecdsa_verify_packed` in `xark-secp256k1`, `ecdsa_verify` in `xark-secp256r1`:
   fused `ec_double_add_k1`/`_r1` steps and a fixed-base comb). Each block is searched
   or proven, but not the loop as a whole: review that the offset accumulator and
   correction constants keep every incomplete addition away from its exceptional
   cases (`x₁ = x₂`) for every scalar, and the fake-GLV scalars' bounds
   (`fake_glv_check_k1`/`_r1`).
4. **The on-chain verifier** — `crates/verifier/src/verifier.rs`. The instruction-data
   split (`verify_proof_only`), pairing input assembly, and the pre-negated `A`
   convention should be reviewed against a concrete proof byte-for-byte.
