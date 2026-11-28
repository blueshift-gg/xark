/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Sha256
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- The style linters this project disables elsewhere: `style.header` hard-codes the
-- Apache license string (this is an MIT project).
set_option linter.style.header false
-- The 64-element constant tables and the bit-list literals below nest deeply, and the
-- known-answer test's `decide` reduces a whole compression; both need the headroom.
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# FIPS 180-4 SHA-256: the per-block definitions and the single-block hash

`Formal/Sha256.lean` gives the *structural* layer of the SHA-256 gadget: the bit-level
specs of the primitives (`rotr`, `shr`, `not32`, `and32`, `xor32`, `Ch`, `Maj`, `Σ₀`,
`Σ₁`, `σ₀`, `σ₁`), the recurring *shape* of the message schedule, and the way the
circuit's `reduce::<N>` gadgets compose. It deliberately stops short of an executable
hash: there is no schedule recurrence that computes, no compression function, no
padding, and no end-to-end statement.

This file supplies that missing half: a complete, executable set of FIPS 180-4 §6.2
*per-block* definitions on the same `Word32 := Fin 32 → Bool` — the message schedule
(`schedule`/`schedVal`, with the recurrence proved symbolically as `schedVal_step`), the
compression function (`round`/`rounds`/`compressVal`), the padding (`padBits`,
`padBlock`) and the constants — bridged to `ℕ`-valued words so that the additions (which
the circuit does with `reduce::<N>` over a field sum) are the ordinary wrapping additions
of the standard. The end-to-end `sha256` at the bottom is the *single-424-bit-block*
instance the RSA example uses: `padBlock` carries the message-length proof
`hlen : msg.length = 424`, so the message pads to exactly one 512-bit block. Multi-block
hashing (a fold of `compressVal` over the padded block list) is not defined here. This is
the specification a bit-blasted circuit proof is connected *to*: the circuit's input bits
are the bits of `padBits`'s block, its per-bit gadgets `ch`, `maj3`, `xor3` and
`reduce::<N>` are the ones whose proven semantics are restated here in arithmetic form,
and its 8 output word-bit vectors are the bits of `sha256`'s 8 output values.

The trust anchor is the known-answer test at the end (`sha256_kat`): the 53-byte message
of `gadgets/xark-rsa/tests/known_answer.rs` hashes, by kernel reduction (`decide`), to the
digest that `sha2::Sha256` and that test agree on. Everything between the message bits
and the digest is therefore *the* SHA-256, not one that happens to look like it. What the
KAT pins is the definition *on one message* — 424 bits, one block, one length. It
exercises the schedule, the 64 rounds, the constants, the padding and the block layout,
but a single point is not a proof of agreement on other messages or other lengths; a
second length or a NIST vector set would be the next rung.

Vocabulary used throughout: a **word value** is the natural number `Σᵢ 2ⁱ·bitᵢ` a
`Word32` names; all the arithmetic below (`+`, `% 2^32`) is on word values, because that
is what a `reduce::<N>` gadget computes — the low 32 bits of an integer sum.
-/

namespace Xark.Sha256Spec

open Finset

/-! ## 1. The bit-level bridge between `Word32` and `ℕ`

The circuit hands the prover 32 boolean wires per word and constrains them to be bits;
`reduce::<N>` then pins the result to the low 32 bits of an integer sum. The Lean side
of that story needs both directions of a `Word32 ↔ ℕ` dictionary: `wordNat` reads a word
as the integer its bits name (LSB first, the same convention as `Word32` and the Rust
`[Field; 32]` layout), and `natWord` reads the low 32 bits of an integer back as a word.

`wordNat` is the `toNat` of `Formal/Sha256.lean` — the sigma/`Ch`/`Maj` soundness lemmas
there already talk about it — so we reuse it rather than restating the sum, and prove the
round-trip lemmas it needs. The proofs all go through two facts about binary expansions
that we prove once, for a general `v : ℕ → ℕ` of `0/1` coefficients:

* a sum of distinct powers `Σᵢ<ₙ vᵢ·2ⁱ` is below `2ⁿ` (`sum_range_word_lt`), and
* its `i`-th bit is `vᵢ` (`testBit_sum_range_word`), and conversely
* a number below `2ⁿ` is the sum of its own bits (`sum_range_testBit_word`).

Those three are the whole content of "the bits of a word value are the word". -/

/-- The integer a word names: `Σᵢ (if w i then 1 else 0)·2ⁱ`, LSB first. This is
`Xark.toNat` (kept as an `abbrev` so `toNat`'s lemmas apply verbatim) — the value the
`reduce::<N>` gadget of `gadgets/xark-bits` produces as `(Σᵢ 2ⁱ·wᵢ) mod 2³²`. -/
abbrev wordNat (w : Word32) : ℕ := toNat w

/-- A tree of `0/1` coefficients of `Σᵢ vᵢ·2ⁱ` stays below `2ⁿ`: the worst case is all
coefficients `1`, i.e. `2ⁿ − 1`, one power short of `2ⁿ`. -/
theorem sum_range_word_lt (v : ℕ → ℕ) (n : ℕ) (hv : ∀ i < n, v i ≤ 1) :
    (∑ i ∈ Finset.range n, v i * 2 ^ i) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h₁ := ih fun i hi => hv i (by omega)
    have h₂ : v n ≤ 1 := hv n (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h₂ with h | h <;> rw [h] <;> omega

/-- The bit of a `0/1` sum of distinct powers: position `i` holds exactly `vᵢ`. There is
no carrying to worry about because no two summands share a power, so the sum's `i`-th bit
is the `i`-th coefficient. Proved by peeling off `v 0 · 2⁰` and halving, which is how
`Nat.testBit` itself is defined (`Nat.testBit_succ`). -/
theorem testBit_sum_range_word (v : ℕ → ℕ) (n : ℕ) (hv : ∀ i < n, v i ≤ 1) (i : ℕ)
    (hi : i < n) : (∑ j ∈ Finset.range n, v j * 2 ^ j).testBit i = true ↔ v i = 1 := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ j ∈ Finset.range n, v (j + 1) * 2 ^ (j + 1) =
        2 * ∑ j ∈ Finset.range n, v (j + 1) * 2 ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [e]
    have h0 : v 0 ≤ 1 := hv 0 (by omega)
    cases i with
    | zero =>
      rw [Nat.testBit_zero, decide_eq_true_iff]
      omega
    | succ i =>
      rw [Nat.testBit_succ,
        show (2 * ∑ j ∈ Finset.range n, v (j + 1) * 2 ^ j + v 0 * 2 ^ 0) / 2
            = ∑ j ∈ Finset.range n, v (j + 1) * 2 ^ j by omega]
      exact ih (fun j => v (j + 1)) (fun j hj => hv (j + 1) (by omega)) i (by omega)

/-- A number below `2ⁿ` is the sum of its own bits — the converse of
`testBit_sum_range_word`, and the fact that lets `natWord` followed by `wordNat` lose
nothing. Proved by peeling the low bit (`Nat.testBit_zero`) and halving, with the
hypothesis that the number fits in `n` bits. -/
theorem sum_range_testBit_word (m n : ℕ) (h : m < 2 ^ n) :
    (∑ i ∈ Finset.range n, (if m.testBit i then 1 else 0) * 2 ^ i) = m := by
  induction n generalizing m with
  | zero => simp at h ⊢; omega
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range n, (if m.testBit (i + 1) then 1 else 0) * 2 ^ (i + 1) =
        2 * ∑ i ∈ Finset.range n, (if (m / 2).testBit i then 1 else 0) * 2 ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ, pow_succ]
      ring
    have hm : m / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    have hmod := Nat.div_add_mod m 2
    rw [e, ih (m / 2) hm, Nat.testBit_zero]
    by_cases hb : m % 2 = 1 <;> simp [hb] <;> omega

/-- The `0/1` value of bit `i` of a word, for a `ℕ` index: `0` outside `0..31` so that the
range sums below are total. This is the per-bit form the circuit's boolean wires take,
and the coefficient `reduce::<N>` adds up with weight `2ⁱ`. -/
def bitVal (w : Word32) (i : ℕ) : ℕ := if h : i < 32 then (if w ⟨i, h⟩ then 1 else 0) else 0

/-- A bit's `0/1` value is at most `1` — the range-check the `reduce` soundness proof
obliges each wire to satisfy. -/
theorem bitVal_lt_two (w : Word32) (i : ℕ) : bitVal w i ≤ 1 := by
  by_cases hi : i < 32
  · simp only [bitVal, hi, dite_true]
    split <;> omega
  · simp [bitVal, hi]

/-- In-range, `bitVal` is literally the bit's truth value as a natural. -/
theorem bitVal_of_lt (w : Word32) (i : ℕ) (h : i < 32) :
    bitVal w i = if w ⟨i, h⟩ then 1 else 0 := by
  simp [bitVal, h]

/-- `wordNat` as the range sum of its bits' `0/1` values: the bridge from the `Fin 32`
sum of `toNat` to the `Finset.range 32` sums the bit lemmas above are stated for. -/
theorem wordNat_eq_sum_range (w : Word32) :
    wordNat w = ∑ i ∈ Finset.range 32, bitVal w i * 2 ^ i := by
  have h : wordNat w = ∑ i : Fin 32, (if w i then 1 else 0) * 2 ^ i.val := rfl
  rw [h, ← Fin.sum_univ_eq_sum_range (fun i => bitVal w i * 2 ^ i) 32]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bitVal_of_lt w i.val i.isLt]

/-- Every word value fits in 32 bits — `toNat_lt` under the `wordNat` name, the fact that
makes `natWord` a section of `wordNat` on `[0, 2³²)`. -/
theorem wordNat_lt (w : Word32) : wordNat w < 2 ^ 32 := toNat_lt w

/-- Read the low 32 bits of a natural number as a word (LSB first). This is the word a
`reduce::<N>` gadget returns: `out[i] = (sum / 2ⁱ) % 2`-as-a-boolean, which is exactly
`Nat.testBit` (`Nat.testBit_eq_decide_div_mod_eq`). -/
def natWord (n : ℕ) : Word32 := fun i => n.testBit i

/-- Bit `i` of `natWord n` is bit `i` of `n`, definitionally. -/
theorem natWord_testBit (n : ℕ) (i : Fin 32) : (natWord n) i = n.testBit i := rfl

/-- `natWord` then `wordNat` recovers the word: a word is the sum of its own bits, and
`testBit_sum_range_word` says those are exactly the bits `wordNat` summed. -/
theorem natWord_wordNat (w : Word32) : natWord (wordNat w) = w := by
  have hiff : ∀ i : Fin 32, (wordNat w).testBit i.val = true ↔ w i = true := by
    intro i
    rw [wordNat_eq_sum_range,
      testBit_sum_range_word (bitVal w) 32 (fun j _ => bitVal_lt_two w j) i.val i.isLt,
      bitVal_of_lt w i.val i.isLt]
    cases w i <;> simp
  funext i
  simp only [natWord]
  cases hb : (wordNat w).testBit i.val <;> cases hw : w i <;> simp_all

/-- `wordNat` then `natWord` recovers the number, provided it fits in 32 bits: the
`reduce::<N>` gadget loses nothing precisely when its input sum is below `2³²`. -/
theorem wordNat_natWord (n : ℕ) (h : n < 2 ^ 32) : wordNat (natWord n) = n := by
  rw [wordNat_eq_sum_range]
  have e : ∑ i ∈ Finset.range 32, bitVal (natWord n) i * 2 ^ i =
      ∑ i ∈ Finset.range 32, (if n.testBit i then 1 else 0) * 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [bitVal_of_lt _ _ (Finset.mem_range.mp hi)]
    simp only [natWord]
    by_cases hb : n.testBit i = true <;> simp [hb]
  rw [e, sum_range_testBit_word n 32 h]

/-- `wordNat` is injective: two words with the same value are the same 32 bits. (A
`reduce::<N>` gadget whose output word differs from the specified one therefore has a
different value, which is what an inequality claim about the circuit needs.) -/
theorem wordNat_inj {a b : Word32} (h : wordNat a = wordNat b) : a = b := by
  rw [← natWord_wordNat a, ← natWord_wordNat b, h]

/-! ## 2. The bitwise operations, in the per-bit form the circuit gadgets give

The circuit does not implement `Ch`/`Maj`/three-way XOR as the *composition* of `and32`
and `xor32` that `Formal/Sha256.lean` uses for the structural proof; it emits one row per
output bit (`ch`, `maj3`, `xor3` in `gadgets/xark-bits`, templates in `Formal/Templates/`).
The specification should therefore also state these as per-bit functions, plus the
arithmetic facts the proven templates deliver:

* `xor3` is "sum mod 2": its template's row is satisfied by `x + y + z − 2·out = 0`
  (`Formal/HashOps.lean`), i.e. the output is the parity of the three input bits;
* `maj3` is the majority, `xy + xz + yz − 2xyz`;
* `ch` is `z + x·(y − z)`, i.e. `if x then y else z`.

We state each as a `Word32` (`chWord`, `majWord`, `xor3Word`), prove the per-bit
unfolding, prove it agrees with the `Ch`/`Maj` of `Formal/Sha256.lean`, and then restate
the arithmetic form over `ℕ` — which is the form the templates' field equations carry
once each wire's `0/1` value is substituted. -/

/-- Three-way XOR, per bit: the "sum mod 2" the `xark_bits::xor3` row pins. -/
def xor3Word (a b c : Word32) : Word32 := fun i => xor (xor (a i) (b i)) (c i)

/-- `xor3Word` bitwise, definitionally. -/
theorem xor3Word_bit (a b c : Word32) (i : Fin 32) :
    (xor3Word a b c) i = xor (xor (a i) (b i)) (c i) := rfl

/-- `xor3Word` is the nested `xor32` of `Formal/Sha256.lean` — the shape `σ₀`/`σ₁`/`Σ₀`/
`Σ₁` are built from. -/
theorem xor3Word_eq_xor32 (a b c : Word32) :
    xor3Word a b c = xor32 (xor32 a b) c := rfl

/-- The arithmetic form of the three-way XOR: over `0/1` values, the parity of the three
input bits is `(x + y + z) % 2`. This is the `xor3` template's row `x + y + z − 2·out = 0`
solved for `out` in `ℕ`. -/
theorem xor3_nat (a b c : Word32) (i : Fin 32) :
    ((if a i then 1 else 0) + (if b i then 1 else 0) + (if c i then 1 else 0)) % 2 =
      (if xor3Word a b c i then 1 else 0) := by
  rw [xor3Word_bit]
  cases a i <;> cases b i <;> cases c i <;> rfl

/-- Three-way XOR, also as a congruence mod 2 — the form in which the `xor3` row's
`x + y + z − 2·out = 0` is most directly read. -/
theorem xor3_nat_modEq (a b c : Word32) (i : Fin 32) :
    ((if a i then 1 else 0) + (if b i then 1 else 0) + (if c i then 1 else 0)) ≡
      (if xor3Word a b c i then 1 else 0) [MOD 2] := by
  have h := xor3_nat a b c i
  rw [Nat.ModEq]
  rw [h]
  split <;> rfl

/-- FIPS 180-4 §4.1.2 `Ch`, per bit: `if x then y else z`. This is the `xark_bits::ch`
row `out = z + x·(y − z)` evaluated on `0/1` bits. -/
def chWord (a b c : Word32) : Word32 := fun i => if a i then b i else c i

/-- `chWord` bitwise, definitionally. -/
theorem chWord_bit (a b c : Word32) (i : Fin 32) :
    (chWord a b c) i = if a i then b i else c i := rfl

/-- `chWord` is `Ch` of `Formal/Sha256.lean`: the per-bit `if` and the `xor32`/`and32`
composition agree on every input. -/
theorem chWord_eq_Ch (a b c : Word32) : chWord a b c = Ch a b c := by
  funext i
  unfold chWord Ch xor32 and32 not32
  cases a i <;> cases b i <;> cases c i <;> rfl

/-- `Ch`'s `0/1` value as a natural: selecting `y` or `z` by `x` is the same selection on
values, so the `ch` row's `z + x·(y − z)` (with `x` a bit) is this expression. -/
theorem chWord_nat (a b c : Word32) (i : Fin 32) :
    (if chWord a b c i then 1 else 0) =
      if a i then (if b i then 1 else 0) else (if c i then 1 else 0) := by
  rw [chWord_bit]
  cases a i <;> rfl

/-- `Ch`'s value in the affine form the `ch` template's hint uses, `z + x·(y − z)`: with
`x` a bit this is the selected value, and no subtraction leaves `ℕ` because `y − z` is
only ever added to `z`. -/
theorem chWord_nat_affine (a b c : Word32) (i : Fin 32) :
    ((if chWord a b c i then 1 else 0 : ℕ) : ℤ) =
      ((if c i then 1 else 0 : ℕ) : ℤ) +
        ((if a i then 1 else 0 : ℕ) : ℤ) *
          (((if b i then 1 else 0 : ℕ) : ℤ) - ((if c i then 1 else 0 : ℕ) : ℤ)) := by
  rw [chWord_bit]
  cases a i <;> cases b i <;> cases c i <;> norm_num

/-- FIPS 180-4 §4.1.2 `Maj`, per bit: the majority of the three bits. This is the value
of the `xark_bits::maj3` row `xy + xz + yz − 2xyz`. -/
def majWord (a b c : Word32) : Word32 :=
  fun i => ((a i && b i) || (a i && c i) || (b i && c i))

/-- `majWord` bitwise, definitionally. -/
theorem majWord_bit (a b c : Word32) (i : Fin 32) :
    (majWord a b c) i = ((a i && b i) || (a i && c i) || (b i && c i)) := rfl

/-- `majWord` is `Maj` of `Formal/Sha256.lean`, for every input. -/
theorem majWord_eq_Maj (a b c : Word32) : majWord a b c = Maj a b c := by
  funext i
  unfold majWord Maj xor32 and32
  cases a i <;> cases b i <;> cases c i <;> rfl

/-- `Maj`'s `0/1` value: the majority of three bits is `1` exactly when at least two are,
which is `⌊(x + y + z)/2⌋` on `0/1` values. This is the arithmetic reading of the `maj3`
template's `xy + xz + yz − 2xyz` (the two agree on bits: see `majWord_nat_mod_two`). -/
theorem majWord_nat (a b c : Word32) (i : Fin 32) :
    (if majWord a b c i then 1 else 0) =
      (((if a i then 1 else 0) + (if b i then 1 else 0) + (if c i then 1 else 0)) / 2) := by
  rw [majWord_bit]
  cases a i <;> cases b i <;> cases c i <;> rfl

/-- `Maj`'s `0/1` value as the `maj3` template's polynomial `xy + xz + yz` taken mod 2.
On bits the polynomial counts the number of agreeing pairs, whose parity is the majority;
this is the form the proven `maj3` row (`xy + xz + yz − 2xyz = out` over the field) reduces
to once each wire is known to be `0` or `1`. -/
theorem majWord_nat_mod_two (a b c : Word32) (i : Fin 32) :
    ((if a i then 1 else 0) * (if b i then 1 else 0) +
      (if a i then 1 else 0) * (if c i then 1 else 0) +
      (if b i then 1 else 0) * (if c i then 1 else 0)) % 2 =
        (if majWord a b c i then 1 else 0) := by
  rw [majWord_bit]
  cases a i <;> cases b i <;> cases c i <;> rfl

/-! ## 3. Wrapping addition on word values

`add32n` is the wrapping add: the low 32 bits of an integer sum, `(x + y) % 2³²`. Both
sides of the circuit connection care about it: the FIPS rounds add words this way, and
`reduce::<N>` returns precisely the low 32 bits of a sum (of up to four words, so the sum
is `< 2³⁴` and the modulus still sees everything).

The main lemma, `natWord_add32n_testBit`, says the bits of the reduced sum are the bits of
the unreduced sum in positions `0..31` — `reduce::<N>`'s "low 32 bits" contract, stated
on the words rather than on the integers, so a circuit proof can rewrite a `natWord` of a
`reduce` output into an integer's `testBit`. -/

/-- Wrapping 32-bit addition on word values: the low 32 bits of `x + y`, which is what
FIPS 180-4's `+` on words means and what a `reduce::<32>` computes. -/
def add32n (x y : ℕ) : ℕ := (x + y) % 2 ^ 32

/-- A wrapped sum still fits in 32 bits. -/
theorem add32n_lt (x y : ℕ) : add32n x y < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

/-- The bits of `add32n x y` are the low 32 bits of `x + y`: `Nat.testBit_mod_two_pow`
says reducing mod `2³²` leaves the bits below `32` untouched, which is `reduce::<32>`'s
contract on the word the gadget produces. -/
theorem natWord_add32n_testBit (x y : ℕ) (i : Fin 32) :
    (natWord (add32n x y)) i = (x + y).testBit i := by
  unfold natWord add32n
  rw [Nat.testBit_mod_two_pow]
  simp [i.isLt]

/-- A wrapped sum is the word of its bits — `wordNat_natWord` specialised to `add32n`, so
that a computed wrapping add can be fed back into a `Word32`-level operation (`σ`, `Ch`,
`Maj`) without losing information. -/
theorem wordNat_natWord_add32n (x y : ℕ) :
    wordNat (natWord (add32n x y)) = add32n x y :=
  wordNat_natWord _ (add32n_lt x y)

/-! ## 4. The message schedule at the value level

FIPS 180-4 §6.2.2 step 1 extends the sixteen block words to sixty-four:

`W[t] = σ₁(W[t−2]) + W[t−7] + σ₀(W[t−15]) + W[t−16]  (mod 2³²)`  for `16 ≤ t < 64`.

The circuit unrolls these forty-eight steps over bit-wires; here they are forty-eight
steps on word *values*. The recurrence is proved *symbolically* below, as
`schedVal_step` (a sixteen-word block) and `schedVal_step_of_length` (any block length,
with the computed range starting at that length): each of its four reads is a `getD`
whose index depends on the step count, and the reindexing — `getD` through a `reverse`
composed with the `t − 16` steps of the fold — is what the reversal lemmas in "The
recurrence, symbolically" below carry. The known-answer test `sha256_kat` then pins the
same recurrence *numerically* on a concrete message, so a fold that did not implement
FIPS 180-4 §6.2.2 could not produce the recorded digest.

The value-level primitives `sigma0Val`, `sigma1Val`, `bigSigma0Val`, `bigSigma1Val`,
`chVal`, `majVal` are the word-level ones read out as integers. Each reads its argument
with `natWord`, which is the honest reading: the circuit's bit gadgets only see the low 32
bits, so a value at or above `2³²` must behave as its low 32 bits.

Two choices keep this section cheap enough to *evaluate in the kernel* (the known-answer
test needs that, and well-founded recursion would defeat it):

* the extension is a fold over a list, not a `Nat.strongRecOn`, so `W[t]` is a computable
  term;
* the fold builds the schedule **reversed** — one `List.cons` per step — because then the
  four words the recurrence reads sit at the constant indices `1, 6, 14, 15` of the list so
  far, and every list fact below is definitional or a one-line induction. (A forward list
  needs `getD`-of-append lemmas with index arithmetic in every proof; that version of this
  section was an order of magnitude slower to check.)

`schedule` exposes the schedule in FIPS order for consumers; `schedVal ws t` is `W[t]`. -/

/-- `σ₀` on word values: FIPS 180-4 §4.1.2's `ROTR⁷ ⊕ ROTR¹⁸ ⊕ SHR³`, read as a value. -/
def sigma0Val (x : ℕ) : ℕ := wordNat (smallSigma0 (natWord x))

/-- `σ₁` on word values: `ROTR¹⁷ ⊕ ROTR¹⁹ ⊕ SHR¹⁰`, read as a value. -/
def sigma1Val (x : ℕ) : ℕ := wordNat (smallSigma1 (natWord x))

/-- `Σ₀` on word values: `ROTR² ⊕ ROTR¹³ ⊕ ROTR²²`, read as a value. -/
def bigSigma0Val (x : ℕ) : ℕ := wordNat (bigSigma0 (natWord x))

/-- `Σ₁` on word values: `ROTR⁶ ⊕ ROTR¹¹ ⊕ ROTR²⁵`, read as a value. -/
def bigSigma1Val (x : ℕ) : ℕ := wordNat (bigSigma1 (natWord x))

/-- `Ch` on word values: the per-bit select of `chWord`, read as a value. One `xark_bits::ch`
call per bit adds up to exactly this. -/
def chVal (x y z : ℕ) : ℕ := wordNat (chWord (natWord x) (natWord y) (natWord z))

/-- `Maj` on word values: the per-bit majority of `majWord`, read as a value. One
`xark_bits::maj3` call per bit adds up to exactly this. -/
def majVal (x y z : ℕ) : ℕ := wordNat (majWord (natWord x) (natWord y) (natWord z))

/-- One extension step, read on the *reversed* schedule: `rev` holds `W[t−1], W[t−2], …`, so
the four words the recurrence reads are at the constant indices `1` (`W[t−2]`), `6`
(`W[t−7]`), `14` (`W[t−15]`) and `15` (`W[t−16]`). -/
def schedStepRev (rev : List ℕ) : ℕ :=
  (sigma1Val (rev.getD 1 0) + rev.getD 6 0 + sigma0Val (rev.getD 14 0) +
      rev.getD 15 0) % 2 ^ 32

/-- `n` extension steps: each computes the next word from the words so far and prepends it,
so the list after `n` steps is `[W[15+n], …, W[0]]`. -/
def schedRevAux : ℕ → List ℕ → List ℕ
  | 0, rev => rev
  | n + 1, rev => schedRevAux n (schedStepRev rev :: rev)

/-- The sixteen block words (`ws`, low index first) extended to sixty-four, in reverse:
`[W[63], …, W[0]]`. -/
def scheduleRev (ws : List ℕ) : List ℕ := schedRevAux 48 ws.reverse

/-- The message schedule in FIPS order: the sixteen block words followed by the
forty-eight extensions, `W[0], …, W[63]` (`schedule_length`). -/
def schedule (ws : List ℕ) : List ℕ := (scheduleRev ws).reverse

/-- `W[t]`, the `t`-th schedule word (`0` for `t ≥ 64`, which no round reads). -/
def schedVal (ws : List ℕ) (t : ℕ) : ℕ := (schedule ws).getD t 0

/-! ### List facts the schedule lemmas need -/

/-- `getD` through a `reverse`: reading the reversed list at `i` is reading the list at
`length − 1 − i`. This lets `schedVal` be stated on the FIPS-order list while the proofs
work on the reversed one. -/
theorem getD_reverse {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse h]

/-- The reversed schedule after `n` steps has `n` more words than it started with. -/
theorem schedRevAux_length (n : ℕ) (rev : List ℕ) :
    (schedRevAux n rev).length = rev.length + n := by
  induction n generalizing rev with
  | zero => simp [schedRevAux]
  | succ n ih =>
    have hstep : schedRevAux (n + 1) rev = schedRevAux n (schedStepRev rev :: rev) := rfl
    rw [hstep, ih]
    simp
    omega

/-- The full reversed schedule has sixty-four words (sixteen block words plus
forty-eight extensions), which is what the 64 rounds index into. -/
theorem scheduleRev_length (ws : List ℕ) : (scheduleRev ws).length = ws.length + 48 := by
  rw [scheduleRev, schedRevAux_length, List.length_reverse]

/-- `schedule` has sixty-four words: the sixteen block words and the forty-eight
extensions, in FIPS order. -/
theorem schedule_length (ws : List ℕ) : (schedule ws).length = ws.length + 48 := by
  rw [schedule, List.length_reverse, scheduleRev_length]

/-- Steps compose: doing `m` then `n` more is doing `m + n`. (`schedStepRev` only looks at
the list it is handed, so the grouping of the steps cannot matter.) -/
theorem schedRevAux_add (m n : ℕ) (rev : List ℕ) :
    schedRevAux (m + n) rev = schedRevAux n (schedRevAux m rev) := by
  induction m generalizing rev with
  | zero => simp [schedRevAux]
  | succ m ih =>
    have hstep : schedRevAux (m + 1 + n) rev = schedRevAux (m + n) (schedStepRev rev :: rev) := by
      rw [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]
      rfl
    rw [hstep, ih]
    congr 1

/-! ### The recurrence, symbolically

`schedStepRev` computes one extension word from the head of the reversed schedule, but
`schedVal` reads through `getD` at `t`-dependent indices. Two `getD`-of-`append` lemmas
and the fact that `n` steps only prepend turn one into the other: after `t` steps the
reversed list is the first `t` words, so the step's four operands sit at the constant
indices `1, 6, 14, 15` and `schedVal_step` is the FIPS 180-4 §6.2.2 recurrence.

The two `getD` lemmas are proved here rather than taken from `Mathlib.Data.List.GetD`:
those are `grind` proofs, and this project's `maxRecDepth 100000` makes the kernel check
of their (large) proof terms take minutes on the symbolic lists below. The inductions are
trivial, so we pay for them once and cheaply. -/

/-- `getD` into the left summand: an append does not move the indices below it. -/
theorem getD_append_left_nat (a b : List ℕ) (d n : ℕ) (h : n < a.length) :
    (a ++ b).getD n d = a.getD n d := by
  induction a generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using ih n (by simpa using h)

/-- `getD` into the right summand: past the left summand the index shifts by its length. -/
theorem getD_append_right_nat (a b : List ℕ) (d n : ℕ) (h : a.length ≤ n) :
    (a ++ b).getD n d = b.getD (n - a.length) d := by
  induction a generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : xs.length ≤ n := by simpa using h
      have hsub : n + 1 - (xs.length + 1) = n - xs.length := by omega
      rw [List.cons_append, List.getD_cons_succ, ih n h', List.length_cons, hsub]

/-- `n` extension steps only prepend: `schedRevAux n rev` is `n` new words followed by
`rev` (the `∃` form keeps the prefix's length and its last element together). -/
theorem schedRevAux_eq_prefix (n : ℕ) (rev : List ℕ) :
    ∃ q : List ℕ, q.length = n ∧ schedRevAux n rev = q ++ rev ∧
      (1 ≤ n → q.getD (n - 1) 0 = schedStepRev rev) := by
  induction n generalizing rev with
  | zero => exact ⟨[], rfl, rfl, fun h => by omega⟩
  | succ n ih =>
    obtain ⟨q, hq, hqa, hql⟩ := ih (schedStepRev rev :: rev)
    refine ⟨q ++ [schedStepRev rev], by simp [hq], ?_, ?_⟩
    · rw [show schedRevAux (n + 1) rev = schedRevAux n (schedStepRev rev :: rev) from rfl,
        hqa, List.append_assoc]
      simp
    · intro _
      have hle : q.length ≤ n := le_of_eq hq
      have hzero : n - q.length = 0 := by omega
      rw [show n + 1 - 1 = n from rfl,
        getD_append_right_nat q [schedStepRev rev] (0 : ℕ) n hle, hzero]
      simp only [List.getD_cons_zero]

/-- Reading the words `rev` carries out of `schedRevAux n rev`: after `n` prepends the
old list starts at index `n`. -/
theorem schedRevAux_getD_add (n j : ℕ) (rev : List ℕ) :
    (schedRevAux n rev).getD (n + j) 0 = rev.getD j 0 := by
  obtain ⟨q, hq, hqa, _⟩ := schedRevAux_eq_prefix n rev
  have hle : q.length ≤ n + j := by omega
  have hsub : n + j - q.length = j := by omega
  rw [hqa, getD_append_right_nat q rev (0 : ℕ) (n + j) hle, hsub]

/-- The `n`th word of the reversed schedule is the word the first step computes:
`schedRevAux n rev` is `[W[n−1], …, W[0]]` when `rev` is `[W[−1], …, W[−m]]`. -/
theorem schedRevAux_getD_prefix_last (n : ℕ) (rev : List ℕ) (hn : 1 ≤ n) :
    (schedRevAux n rev).getD (n - 1) 0 = schedStepRev rev := by
  obtain ⟨q, hq, hqa, hql⟩ := schedRevAux_eq_prefix n rev
  have hlt : n - 1 < q.length := by omega
  rw [hqa, getD_append_left_nat q rev (0 : ℕ) (n - 1) hlt]
  exact hql hn

/-- **FIPS 180-4 §6.2.2 step 1, symbolically**: for any block-word list, each of the
`48` extension words is the recurrence on the four earlier words. The index range is the
one the fold computes: `t` at least the block length (the fold starts there) and at most
`48` words beyond it.

The block list's length is not required to be `16` here — only `schedVal_step` below
specialises it, because the recurrence is *false* below `ws.length` (those entries are
`ws`'s own words, not computed ones). -/
theorem schedVal_step_of_length (ws : List ℕ) {t : ℕ} (h16 : 16 ≤ t)
    (hL : ws.length ≤ t) (h64 : t < ws.length + 48) :
    schedVal ws t =
      (sigma1Val (schedVal ws (t - 2)) + schedVal ws (t - 7) +
       sigma0Val (schedVal ws (t - 15)) + schedVal ws (t - 16)) % 2 ^ 32 := by
  set k := ws.length + 48 - t with hk
  set R : List ℕ := schedRevAux (t - ws.length) ws.reverse with hR
  have hk1 : 1 ≤ k := by omega
  have hRlen : R.length = t := by
    rw [hR, schedRevAux_length, List.length_reverse]
    omega
  -- the full reversed schedule is `k` more steps on `R`, the list of the first `t` words
  have hsplit : schedRevAux 48 ws.reverse = schedRevAux k R := by
    have h := schedRevAux_add (t - ws.length) k ws.reverse
    rw [show t - ws.length + k = 48 from by omega, ← hR] at h
    exact h
  -- the new word is the step on `R`
  have ht : schedVal ws t = schedStepRev R := by
    rw [schedVal, schedule, scheduleRev, hsplit,
      getD_reverse (schedRevAux k R) t 0 (by rw [schedRevAux_length, hRlen]; omega),
      schedRevAux_length, hRlen, show t + k - 1 - t = k - 1 from by omega,
      schedRevAux_getD_prefix_last k R hk1]
  -- and the four operands are `R`'s words `1, 6, 14, 15`
  have hop : ∀ j, 1 ≤ j → j ≤ t → schedVal ws (t - j) = R.getD (j - 1) 0 := by
    intro j hj1 hjt
    rw [schedVal, schedule, scheduleRev, hsplit,
      getD_reverse (schedRevAux k R) (t - j) 0
        (by rw [schedRevAux_length, hRlen]; omega),
      schedRevAux_length, hRlen,
      show t + k - 1 - (t - j) = k + (j - 1) from by omega,
      schedRevAux_getD_add k (j - 1) R]
  rw [ht, schedStepRev, hop 2 (by norm_num) (by omega), hop 7 (by norm_num) (by omega),
    hop 15 (by norm_num) (by omega), hop 16 (by norm_num) (by omega)]

/-- **The spec recurrence.** `schedVal` of a sixteen-word block satisfies FIPS 180-4
§6.2.2's extension recurrence for `16 ≤ t < 64` — the symbolic form of the recurrence
that `sha256_kat` pins numerically on one message.

The `ws.length = 16` hypothesis is not decoration: for a list of any other length the
schedule's first `ws.length` entries are `ws`'s own words, and the recurrence fails at
those indices (e.g. `schedVal [a] 1` is the first computed word while the recurrence
reads the block word `a`). With `ws.length = 16` the computed range is exactly
`[16, 64)`. -/
theorem schedVal_step (ws : List ℕ) {t : ℕ} (h16 : 16 ≤ t) (h64 : t < 64)
    (hws : ws.length = 16) :
    schedVal ws t =
      (sigma1Val (schedVal ws (t - 2)) + schedVal ws (t - 7) +
       sigma0Val (schedVal ws (t - 15)) + schedVal ws (t - 16)) % 2 ^ 32 :=
  schedVal_step_of_length ws h16 (by omega) (by omega)

/-! ## 5. The compression function

FIPS 180-4 §6.2.2 steps 2–3: initialise `a..h` from the incoming hash value, run 64 rounds

`T1 = h + Σ₁(e) + Ch(e,f,g) + K[t] + W[t]`,  `T2 = Σ₀(a) + Maj(a,b,c)`,
`h,g,f,e,d,c,b,a ← g,f,e,(d + T1),c,b,a,(T1 + T2)`  (all mod 2³²),

then add each working variable back into the incoming hash value (`H_i + a..h`). The
rounds are a `List.range 64` fold over an 8-field state record, so the whole compression is
a computable term: that is what makes the known-answer test at the end possible.

The round constants are FIPS 180-4 §4.2.2's `K[0..64]`; they are the same decimal `u32`s
`gadgets/xark-sha256/src/lib.rs` carries (`K[t] = ⌊2³² · frac(cbrt(prime_t))⌋`). -/

/-- The 64 round constants `K[0..64]` of FIPS 180-4 §4.2.2, in decimal as in
`gadgets/xark-sha256/src/lib.rs`. -/
def KList : List ℕ :=
  [1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748,
   2870763221, 3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206,
   2614888103, 3248222580, 3835390401, 4022224774, 264347078, 604807628, 770255983,
   1249150122, 1555081692, 1996064986, 2554220882, 2821834349, 2952996808, 3210313671,
   3336571891, 3584528711, 113926993, 338241895, 666307205, 773529912, 1294757372,
   1396182291, 1695183700, 1986661051, 2177026350, 2456956037, 2730485921, 2820302411,
   3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344, 430227734,
   506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779,
   1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479,
   3329325298]

/-- The round constant `K[t]` (`0` beyond 63, an index no round reads). -/
def K (t : ℕ) : ℕ := KList.getD t 0

/-- The round constants are 64 in number. -/
theorem KList_length : KList.length = 64 := rfl

/-- The initial hash value `H0` of FIPS 180-4 §5.3.3, as the eight word values
(`0x6a09e667, 0xbb67ae85, …`), the same constants as `xark_sha256::h0`. -/
def H0 : List ℕ :=
  [1779033703, 3144134277, 1013904242, 2773480762, 1359893119, 2600822924, 528734635,
   1541459225]

/-- The eight working variables `a..h` of a compression, as word values. -/
structure State where
  /-- Working variable `a`. -/
  a : ℕ
  /-- Working variable `b`. -/
  b : ℕ
  /-- Working variable `c`. -/
  c : ℕ
  /-- Working variable `d`. -/
  d : ℕ
  /-- Working variable `e`. -/
  e : ℕ
  /-- Working variable `f`. -/
  f : ℕ
  /-- Working variable `g`. -/
  g : ℕ
  /-- Working variable `h`. -/
  h : ℕ

/-- The working variables of a compression start as the incoming hash words `h₀..h₇`. -/
def initState (hv : List ℕ) : State :=
  { a := hv.getD 0 0, b := hv.getD 1 0, c := hv.getD 2 0, d := hv.getD 3 0,
    e := hv.getD 4 0, f := hv.getD 5 0, g := hv.getD 6 0, h := hv.getD 7 0 }

/-- One compression round (FIPS 180-4 §6.2.2 step 3) on word values: `t1` and `t2` are the
two round sums, reduced mod `2³²` because that is what the gadget's `reduce::<N>` returns;
`e' = d + t1` and `a' = t1 + t2` are the two words the round freshly computes. -/
def round (st : State) (k w : ℕ) : State :=
  let t1 := (st.h + bigSigma1Val st.e + chVal st.e st.f st.g + k + w) % 2 ^ 32
  let t2 := (bigSigma0Val st.a + majVal st.a st.b st.c) % 2 ^ 32
  { a := (t1 + t2) % 2 ^ 32, b := st.a, c := st.b, d := st.c,
    e := (st.d + t1) % 2 ^ 32, f := st.e, g := st.f, h := st.g }

/-- The 64 rounds, as a fold of `round` over `t = 0..63` with `K[t]` and `W[t]` read from
the constant table and the schedule. -/
def rounds (W : List ℕ) (st : State) : State :=
  (List.range 64).foldl (fun st t => round st (K t) (W.getD t 0)) st

/-- The compression function (FIPS 180-4 §6.2.2) on values: eight incoming hash words `hv`
and sixteen block words `ws` give the eight outgoing hash words `H_i + a..h mod 2³²`. -/
def compressVal (hv ws : List ℕ) : List ℕ :=
  let st := rounds (schedule ws) (initState hv)
  [add32n (hv.getD 0 0) st.a, add32n (hv.getD 1 0) st.b, add32n (hv.getD 2 0) st.c,
   add32n (hv.getD 3 0) st.d, add32n (hv.getD 4 0) st.e, add32n (hv.getD 5 0) st.f,
   add32n (hv.getD 6 0) st.g, add32n (hv.getD 7 0) st.h]

/-- A compression returns eight words, the eight lanes of the hash value. -/
theorem compressVal_length (hv ws : List ℕ) : (compressVal hv ws).length = 8 := rfl

/-! ## 6. Padding and the message block

FIPS 180-4 §5.1.1 pads a message of `ℓ` bits to `ℓ + 1 + k + 64` bits with `k` the least
non-negative solution of `ℓ + 1 + k ≡ 448 (mod 512)`, the trailing 64 bits being `ℓ` in
big-endian. The test vector is 53 bytes = 424 bits, so one block suffices: 424 message
bits, one `1` bit, 23 zeros, and the 64-bit length.

A block of 512 bits is sixteen 32-bit words, big-endian within each word: the first bit of
the block is the *most* significant bit of `W[0]`. `blockBits`/`blockWords` give those
groups in block order (most significant bit first), `blockWord` gives the same data in the
`Word32` layout (LSB first), and `blockVals` reads the sixteen words as the values the
schedule starts from. -/

/-- The zero padding of FIPS 180-4 §5.1.1: how many zeros follow the single `1` bit so that
`ℓ` bits become `ℓ + 1 + k ≡ 448 (mod 512)`. -/
def padZeros (n : ℕ) : ℕ := (448 + 512 - n % 512) % 512

/-- The big-endian `len`-bit representation of `n`: bit `len − 1` first. -/
def bitsBE (n len : ℕ) : List Bool := (List.range len).map fun i => n.testBit (len - 1 - i)

/-- FIPS 180-4 §5.1.1 padding: the message bits, one `true` bit, `k` zeros and the 64-bit
big-endian message *bit* length. -/
def padBits (msg : List Bool) : List Bool :=
  msg ++ [true] ++ List.replicate (padZeros (msg.length + 1)) false ++ bitsBE msg.length 64

/-- The padded single block of a 424-bit message: FIPS 180-4 §5.1.1 padding, which for
424 bits is exactly one 512-bit block (`padBlock_length`). -/
def padBlock (msg : List Bool) (_hlen : msg.length = 424) : List Bool := padBits msg

/-- A 424-bit message pads to exactly one 512-bit block: 424 message bits, the `1` bit, 23
zeros, and 64 bits of length. This is the block the circuit's message wires hold. -/
theorem padBlock_length (msg : List Bool) (hlen : msg.length = 424) :
    (padBlock msg hlen).length = 512 := by
  simp [padBlock, padBits, padZeros, bitsBE, hlen]

/-- The padding of any message of at most 440 bits has a length that is a multiple of 512,
i.e. a whole number of blocks: `ℓ + 1 + k ≡ 448 (mod 512)` and the trailing length field
supplies the remaining 64 bits. -/
theorem padBits_length_mod (msg : List Bool) : (padBits msg).length % 512 = 0 := by
  have hlen : (padBits msg).length =
      msg.length + 1 + padZeros (msg.length + 1) + 64 := by
    simp [padBits, bitsBE]
    omega
  rw [hlen]
  have key : (msg.length + 1 + padZeros (msg.length + 1)) % 512 = 448 := by
    unfold padZeros
    omega
  omega

/-- The `j`-th block word in the `Word32` layout (LSB first): its bit `i` is block bit
`32j + 31 − i`, so the first bit of the block is the most significant bit of `W[0]` —
FIPS 180-4 §5.2.1's big-endian reading. -/
def blockWord (bs : List Bool) (j : ℕ) : Word32 := fun i => bs.getD (32 * j + 31 - i.val) false

/-- The 32 bits of the `j`-th block word, in block order (most significant bit first). -/
def blockBits (bs : List Bool) (j : ℕ) : List Bool :=
  List.ofFn fun i : Fin 32 => (blockWord bs j) ⟨31 - i.val, by omega⟩

/-- The sixteen 32-bit words of a 512-bit block, in block order. -/
def blockWords (bs : List Bool) : List (List Bool) := (List.range 16).map (blockBits bs)

/-- The sixteen block word *values* the message schedule starts from. -/
def blockVals (bs : List Bool) : List ℕ := (List.range 16).map fun j => wordNat (blockWord bs j)

/-- A block has sixteen words. -/
theorem blockWords_length (bs : List Bool) : (blockWords bs).length = 16 := by
  simp [blockWords]

/-- Each block word is 32 bits. -/
theorem blockBits_length (bs : List Bool) (j : ℕ) : (blockBits bs j).length = 32 := by
  simp [blockBits]

/-- The block word value is the sum of the block's 32 bits with the most significant bit
first, i.e. the big-endian reading: position `k` of the block contributes `2^(31 − k)`. -/
theorem wordNat_blockWord (bs : List Bool) (j : ℕ) :
    wordNat (blockWord bs j) =
      ∑ i ∈ Finset.range 32, (if bs.getD (32 * j + 31 - i) false then 1 else 0) * 2 ^ i := by
  rw [wordNat_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by
    rw [bitVal_of_lt _ _ (Finset.mem_range.mp hi)]
    simp [blockWord]

/-- The sixteen block values are sixteen words. -/
theorem blockVals_length (bs : List Bool) : (blockVals bs).length = 16 := by
  simp [blockVals]

/-! ## 7. SHA-256 of a single 424-bit message

With padding and the block layout fixed, the hash is one compression from `H0`. The
signature carries the length proof so that the padding geometry is the caller's
obligation: `sha256 msg h` is only ever applied to a 424-bit message. -/

/-- SHA-256 (FIPS 180-4 §6.2) of a 424-bit message: FIPS padding to one 512-bit block, the
sixteen block word values, one compression from the initial hash value `H0`, and the eight
output word values (the 256-bit digest, `H0'[0]` most significant). -/
def sha256 (msg : List Bool) (hlen : msg.length = 424) : List ℕ :=
  compressVal H0 (blockVals (padBlock msg hlen))

/-- SHA-256 of a message returns eight words. -/
theorem sha256_length (msg : List Bool) (hlen : msg.length = 424) :
    (sha256 msg hlen).length = 8 := rfl

/-! ## 8. The known-answer test

The trust anchor. The message is the 53 ASCII bytes of
`gadgets/xark-rsa/tests/known_answer.rs`'s RSA-2048 PKCS#1 v1.5 test vector,
`xark RSA-2048 PKCS#1 v1.5 SHA-256 generic test vector`, whose digest that test records as
`715976a685083f4be3a60e926f9e31a5b671a4a389b4cf709afb4c0c41c96baa`. Stated as the eight
big-endian words `0x715976a6, 0x85083f4b, 0xe3a60e92, 0x6f9e31a5, 0xb671a4a3, 0x89b4cf70,
0x9afb4c0c, 0x41c96baa` and proved by kernel reduction (`decide`), it pins every definition
above to the real standard: the schedule recurrence, the round function, the constants, the
padding and the block layout are all exercised, and any error in any of them would change
the digest. -/

/-- The 53 ASCII bytes of the RSA-2048 PKCS#1 v1.5 test message. -/
def katBytes : List ℕ :=
  [120, 97, 114, 107, 32, 82, 83, 65, 45, 50, 48, 52, 56, 32, 80, 75, 67, 83, 35, 49, 32,
   118, 49, 46, 53, 32, 83, 72, 65, 45, 50, 53, 54, 32, 103, 101, 110, 101, 114, 105, 99,
   32, 116, 101, 115, 116, 32, 118, 101, 99, 116, 111, 114]

/-- The bits of a byte list, each byte most significant bit first (the order the bytes enter
the padded block). -/
def bytesBits (bs : List ℕ) : List Bool :=
  bs.flatMap fun b => (List.range 8).map fun i => b.testBit (7 - i)

/-- The test message, as the 424 message bits. -/
def katMsg : List Bool := bytesBits katBytes

/-- The test message is 424 bits, so it pads to one block. -/
theorem katMsg_length : katMsg.length = 424 := by decide

/-- **The known-answer test**: SHA-256 of the RSA-2048 test message is
`715976a685083f4be3a60e926f9e31a5b671a4a389b4cf709afb4c0c41c96baa`, as the eight word
values `0x715976a6, 0x85083f4b, 0xe3a60e92, 0x6f9e31a5, 0xb671a4a3, 0x89b4cf70, 0x9afb4c0c,
0x41c96baa`. Proved by `decide`: the kernel evaluates the schedule, the 64 rounds, the
padding and the feed-forward on the concrete message. -/
theorem sha256_kat : sha256 katMsg katMsg_length =
    [1901688486, 2231910219, 3819310738, 1872638373, 3060901027, 2310328176, 2600160268,
     1103719338] := by
  decide

end Xark.Sha256Spec
