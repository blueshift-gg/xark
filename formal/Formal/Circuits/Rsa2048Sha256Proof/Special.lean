/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Sha256Proof.WordInfra
import Formal.Circuits.Rsa2048Sha256Proof.Schedule
import Formal.Circuits.Rsa2048Sha256Proof.Em
import Formal.HashOps
import Formal.Reduce

set_option linter.style.header false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-!
# The SHA-256 half's special rounds: 0, 1, 62, 63 and the feed-forward

`Formal/Circuits/Rsa2048Sha256.lean` inlines the SHA-256 gadget over a 53-byte message.
`Schedule.lean` models the sixteen block words and the 46 extension steps; `Rounds.lean`
models a regular round (2..61). This file owns the rounds the regular model cannot cover:

* **Round 0** (`s3033..s3034`) — every bit gadget is constant-folded, so the round is just
  two reductions: `e'₀ = reduce::<35>(K[0] + Σ₁(IV e) + Ch(IV e, IV f, IV g) + IV h +
  IV d + W[0])` and `a'₀ = reduce::<34>(e'₀ + 2³² − IV d + Σ₀(IV a) + Maj(IV a, IV b,
  IV c))`, whose plugs are all constants plus `W[0]`'s four padded bytes.
* **Round 1** (`s3035..s3132`) — 32 `Σ₁` and 32 `Σ₀` `xor3` calls, 32 `maj3` calls (two of
  `Maj(a'₀, IV a, IV b)`'s three plugs are constants), and the two reductions. There are
  **no `ch` calls**: `Ch(e, IV e, IV f)`'s `f` and `g` are both constant, so the product
  folds per bit into the `e`-bit coefficient `2ⁱ·(fᵢ − gᵢ)` and the constant `Σ 2ⁱ·gᵢ`.
* **The raw schedule words** `W[62]`, `W[63]` (`s2905..s3032`): the schedule keeps them as
  unreduced four-word field sums, so their `σ₁`/`σ₀` runs emit `xor3` calls but no
  `reduce`. The two runs are modelled here (`wrawSegs`) because rounds 62 and 63 read
  them.
* **Round 62** (`s10933..s11062`) — a regular round except that `W[62]` enters as that raw
  sum (128 terms) and `e'` is a `reduce::<36>` (the sum reaches `9·2³²`).
* **Round 63** (`s11063..s11190`) — 128 segments and **no reductions**: `T1` and `T2`
  stay raw field sums, and `e64 = d + T1`, `a64 = T1 + T2` are consumed directly by the
  feed-forward.
* **The feed-forward** (`s11191..s11198`) — `o_w = reduce(H0[w] + state word w)`, with
  the Davies–Meyer fusion putting `T1 + T2` in lane 0's and `d + T1` in lane 4's sum
  (`reduce::<36>`); the other six lanes are a single state word (`reduce::<33>`).

The model (`round0Segs` … `finSegs`) is checked against the export by `decide +kernel`
(`round0_eq`, `round1_eq`, `wraw_eq`, `round62_eq`, `round63_eq`, `fin_eq`), and the
semantics is proved from the `Xor3`/`Ch`/`Maj3`/`Reduce*` contracts: `round0_sem`,
`round1_sem`, `w62Raw_sem`/`w63Raw_sem`, `round62_sem`, `round63_sem`, `digest_sem`.

## Bases

`WordInfra`'s affine bases (`vbase`, `eBaseOf`, `aBaseOf`) hold for rounds 0, 1 and
2..61. Round 62's `Σ₁` run starts at `39696` (so its `e'` reduce is at `39920` and its
`a'` reduce at `39991` — `eBaseOf 62` is right, `aBaseOf 62` is not: a `reduce::<36>`
allocates 71 variables, two more than a `reduce::<35>`), and round 63's runs start at
`40058`, shifted by two for the same reason. Those three numbers (`spR62Vb`, `spR63Vb`,
`spA62Base`) and the raw runs' bases are measured from the export and pinned by the model
checks.
-/

namespace Xark.Circuits.Rsa2048Sha256Proof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Circuits.Rsa2048 (leNat)
open Xark.Templates.Add32 (IsBit)

/-! ## Bit wiring and term lists -/

/-- The value `Σᵢ<32 2ⁱ · var (base + stride·i)` as an integer term list. -/
def spBitTerms (base stride : ℕ) : List (ℤ × ℕ) :=
  (List.range 32).map fun i => (((2 ^ i : ℕ) : ℤ), base + stride * i)

/-- A variable word's bits: bit `i` is the variable `base + i`. -/
def spVarBits (base : ℕ) : ℕ → ZLC := fun i => ⟨0, [((1 : ℤ), base + i)]⟩

/-- A constant word's bits: bit `i` is the constant `w.testBit i`. -/
def spKonstBits (w : ℕ) : ℕ → ZLC :=
  fun i => ⟨((if w.testBit i then 1 else 0 : ℕ) : ℤ), []⟩

/-! ## The gadget runs

A run is `List.range 32` gadgets over a word given as a bit function `w : ℕ → ZLC`,
starting at `start`. All 32 calls are emitted in the rounds and raw schedule runs below
(at least one operand is a variable in every one of them), so the run has no folding. -/

/-- `Σ₁`'s 32 `xor3` calls (`ROTR⁶ ⊕ ROTR¹¹ ⊕ ROTR²⁵`), two variables each. -/
def spSigma1Segs (start : ℕ) (w : ℕ → ZLC) : List Seg :=
  (List.range 32).map fun i =>
    .call ⟨Xark.Templates.Xor3.template,
      [w ((i + 6) % 32), w ((i + 11) % 32), w ((i + 25) % 32)], start + 2 * i⟩

/-- `Σ₀`'s 32 `xor3` calls (`ROTR² ⊕ ROTR¹³ ⊕ ROTR²²`), two variables each. -/
def spSigma0Segs (start : ℕ) (w : ℕ → ZLC) : List Seg :=
  (List.range 32).map fun i =>
    .call ⟨Xark.Templates.Xor3.template,
      [w ((i + 2) % 32), w ((i + 13) % 32), w ((i + 22) % 32)], start + 2 * i⟩

/-- `Ch`'s 32 `ch` calls, one variable each; the output is the affine combination
`g + w`. -/
def spChSegs (start : ℕ) (we wf wg : ℕ → ZLC) : List Seg :=
  (List.range 32).map fun i =>
    .call ⟨Xark.Templates.Ch.template, [we i, wf i, wg i], start + i⟩

/-- `Maj`'s 32 `maj3` calls, two variables each. -/
def spMajSegs (start : ℕ) (wa wb wc : ℕ → ZLC) : List Seg :=
  (List.range 32).map fun i =>
    .call ⟨Xark.Templates.Maj3.template, [wa i, wb i, wc i], start + 2 * i⟩

/-- The schedule's `σ₁` (`ROTR¹⁷ ⊕ ROTR¹⁹ ⊕ SHR¹⁰`): the shifted third input is the
constant `0` past bit 21, so no call is emitted for it there — `SHR` fills zeros. -/
def spSmallSigma1Segs (start : ℕ) (w : ℕ → ZLC) : List Seg :=
  (List.range 32).map fun i =>
    .call ⟨Xark.Templates.Xor3.template,
      [w ((i + 17) % 32), w ((i + 19) % 32),
        if i + 10 < 32 then w (i + 10) else ⟨0, []⟩], start + 2 * i⟩

/-- The schedule's `σ₀` (`ROTR⁷ ⊕ ROTR¹⁸ ⊕ SHR³`). -/
def spSmallSigma0Segs (start : ℕ) (w : ℕ → ZLC) : List Seg :=
  (List.range 32).map fun i =>
    .call ⟨Xark.Templates.Xor3.template,
      [w ((i + 7) % 32), w ((i + 18) % 32),
        if i + 3 < 32 then w (i + 3) else ⟨0, []⟩], start + 2 * i⟩

/-! ## Round 0: everything is constant except `W[0]`'s bytes -/

/-- Round 0's `e'` plug constant: `K[0] + Σ₁(IV e) + Ch(IV e, IV f, IV g) + IV h +
IV d`, all as integers. -/
def spR0EConst : ℕ :=
  Xark.Sha256Spec.K 0 + Xark.Sha256Spec.bigSigma1Val (ivWord 4)
    + Xark.Sha256Spec.chVal (ivWord 4) (ivWord 5) (ivWord 6) + ivWord 7 + ivWord 3

/-- Round 0's `a'` plug constant: `2³² − IV d + Σ₀(IV a) + Maj(IV a, IV b, IV c)`. -/
def spR0AConst : ℕ :=
  2 ^ 32 - ivWord 3 + Xark.Sha256Spec.bigSigma0Val (ivWord 0)
    + Xark.Sha256Spec.majVal (ivWord 0) (ivWord 1) (ivWord 2)

/-- **Round 0's two segments**: the `reduce::<35>` producing `e'₀` (its plug `W[0]`'s
four padded bytes) and the `reduce::<34>` producing `a'₀` (its plug `e'₀`'s bits). -/
def round0Segs : List Seg :=
  [.call ⟨Xark.Templates.Reduce35.template,
      [⟨(spR0EConst : ℤ), (wPlugLC 0).terms⟩], eBaseOf 0⟩,
   .call ⟨Xark.Templates.Reduce34.template,
      [⟨(spR0AConst : ℤ), spBitTerms (eBaseOf 0) 1⟩], aBaseOf 0⟩]

/-! ## Round 1: no `ch` calls, the fold in the `e'` plug -/

/-- `e'₀`'s base, round 1's `e` word. -/
def spE0Base : ℕ := eBaseOf 0
/-- `a'₀`'s base, round 1's `a` word. -/
def spA0Base : ℕ := aBaseOf 0

/-- The folded `Ch(IV e, IV f, IV g)` coefficient of `e'₀`'s bit `i`, where round 1's `e`
is the variable `e'₀`: `2ⁱ·(fᵢ − gᵢ)` with `f = IV e`, `g = IV f`. -/
def spR1ChCoeff (i : ℕ) : ℤ :=
  ((2 ^ i : ℕ) : ℤ) *
    (((if (ivWord 4).testBit i then 1 else 0 : ℕ) : ℤ)
      - ((if (ivWord 5).testBit i then 1 else 0 : ℕ) : ℤ))

/-- Round 1's `e'` plug constant: `K[1] + IV c + IV g + Σ 2ⁱ·IV fᵢ` (round 1's `d`, `h`
and the folded `Ch`'s constant part). -/
def spR1EConst : ℕ := Xark.Sha256Spec.K 1 + ivWord 2 + ivWord 6 + ivWord 5

/-- Round 1's `e'` plug terms: `W[1]`'s four bytes, the folded `Ch` (the `e'₀` bits at
`2ⁱ·(fᵢ − gᵢ)`) and the `Σ₁` run's outputs. -/
def spR1ETerms : List (ℤ × ℕ) :=
  (wPlugLC 1).terms ++ (List.range 32).map (fun i => (spR1ChCoeff i, spE0Base + i))
    ++ spBitTerms 17768 2

/-- Round 1's `a'` plug constant: `2³² − IV c` (round 1's `d`). -/
def spR1AConst : ℕ := 2 ^ 32 - ivWord 2

/-- Round 1's `a'` plug terms: the `Σ₀` run's outputs, the `Maj` run's outputs and
`e'₁`'s bits. -/
def spR1ATerms : List (ℤ × ℕ) :=
  spBitTerms 17832 2 ++ spBitTerms 17896 2 ++ spBitTerms (eBaseOf 1) 1

/-- **Round 1's 98 segments**: the `Σ₁` run, the `Σ₀` run, the `Maj` run and the two
reductions. (No `ch` calls: the folded `Ch` is part of the `e'` plug.) -/
def round1Segs : List Seg :=
  spSigma1Segs 17768 (spVarBits spE0Base) ++
  spSigma0Segs 17832 (spVarBits spA0Base) ++
  spMajSegs 17896 (spVarBits spA0Base) (spKonstBits (ivWord 0)) (spKonstBits (ivWord 1)) ++
  [.call ⟨Xark.Templates.Reduce35.template,
      [⟨(spR1EConst : ℤ), normTerms leNat spR1ETerms⟩], eBaseOf 1⟩,
   .call ⟨Xark.Templates.Reduce34.template,
      [⟨(spR1AConst : ℤ), normTerms leNat spR1ATerms⟩], aBaseOf 1⟩]

/-! ## The raw schedule words `W[62]` and `W[63]` -/

/-- `W[62]`'s unreduced value: `σ₁(W[60]) + W[55] + σ₀(W[47]) + W[46]`, the `σ` runs'
outputs at `17376` and `17440` and the four words' bits. -/
def spW62RawTerms : List (ℤ × ℕ) :=
  spBitTerms 14384 1 ++ spBitTerms 16139 1 ++ spBitTerms 17376 2 ++ spBitTerms 17440 2

/-- `W[63]`'s unreduced value: `σ₁(W[61]) + W[56] + σ₀(W[48]) + W[47]`. -/
def spW63RawTerms : List (ℤ × ℕ) :=
  spBitTerms 14579 1 ++ spBitTerms 16334 1 ++ spBitTerms 17504 2 ++ spBitTerms 17568 2

/-- **The two raw schedule runs** (`s2905..s3032`): 64 `xor3` calls each, no `reduce`. -/
def wrawSegs : List Seg :=
  spSmallSigma1Segs 17376 (xwbit 60) ++ spSmallSigma0Segs 17440 (xwbit 47) ++
  spSmallSigma1Segs 17504 (xwbit 61) ++ spSmallSigma0Segs 17568 (xwbit 48)

/-! ## Round 62 -/

/-- Round 62's first variable: its `Σ₁` run's base. -/
def spR62Vb : ℕ := 39696

/-- `e'₆₂`'s base (round 62's `e'` `reduce::<36>`). -/
def spE62Base : ℕ := eBaseOf 62

/-- `a'₆₂`'s base: `e'₆₂`'s plus 71, the variables a `reduce::<36>` allocates (not
`aBaseOf 62`, whose `+293` assumes a `reduce::<35>`). -/
def spA62Base : ℕ := 39991

/-- Round 62's `e'` plug: `d + h + Σ₁(e) + Ch(e,f,g) + K[62] + W[62]raw`, where the
`Ch` output is `g`'s bits plus the `ch` witnesses. -/
def spR62EPlug : ZLC :=
  ⟨((Xark.Sha256Spec.K 62 : ℕ) : ℤ),
    normTerms leNat
      (spBitTerms (eBaseOf 58) 1 ++ spBitTerms (aBaseOf 58) 1 ++ spBitTerms (eBaseOf 59) 1
        ++ spBitTerms spR62Vb 2 ++ spBitTerms (spR62Vb + 64) 1 ++ spW62RawTerms)⟩

/-- Round 62's `a'` plug: `e'₆₂ + 2³² − d + Σ₀(a) + Maj(a,b,c)`. -/
def spR62APlug : ZLC :=
  ⟨((2 ^ 32 : ℕ) : ℤ),
    normTerms leNat
      ((spBitTerms (aBaseOf 58) 1).map (fun t => (-t.1, t.2))
        ++ spBitTerms (spR62Vb + 96) 2 ++ spBitTerms (spR62Vb + 160) 2
        ++ spBitTerms spE62Base 1)⟩

/-- **Round 62's 130 segments**: the four gadget runs and the two reductions (the `e'`
one a `reduce::<36>`). -/
def round62Segs : List Seg :=
  spSigma1Segs spR62Vb (spVarBits (eBaseOf 61)) ++
  spChSegs (spR62Vb + 64) (spVarBits (eBaseOf 61)) (spVarBits (eBaseOf 60))
    (spVarBits (eBaseOf 59)) ++
  spSigma0Segs (spR62Vb + 96) (spVarBits (aBaseOf 61)) ++
  spMajSegs (spR62Vb + 160) (spVarBits (aBaseOf 61)) (spVarBits (aBaseOf 60))
    (spVarBits (aBaseOf 59)) ++
  [.call ⟨Xark.Templates.Reduce36.template, [spR62EPlug], spE62Base⟩,
   .call ⟨Xark.Templates.Reduce34.template, [spR62APlug], spA62Base⟩]

/-! ## Round 63: no reductions -/

/-- Round 63's first variable: its `Σ₁` run's base (two above `vbase 63`, because round
62's `reduce::<36>` allocated two variables more than a `reduce::<35>`). -/
def spR63Vb : ℕ := 40058

/-- **Round 63's 128 segments**: the four gadget runs, no reductions (`T1`/`T2` stay raw
field sums and the feed-forward reads them). -/
def round63Segs : List Seg :=
  spSigma1Segs spR63Vb (spVarBits spE62Base) ++
  spChSegs (spR63Vb + 64) (spVarBits spE62Base) (spVarBits (eBaseOf 61))
    (spVarBits (eBaseOf 60)) ++
  spSigma0Segs (spR63Vb + 96) (spVarBits spA62Base) ++
  spMajSegs (spR63Vb + 160) (spVarBits spA62Base) (spVarBits (aBaseOf 61))
    (spVarBits (aBaseOf 60))

/-! ## The feed-forward's eight adds -/

/-- `T1`'s terms in round 63: `h + Σ₁(e) + Ch(e,f,g) + W[63]raw`, the `Ch` output being
`g`'s bits plus the `ch` witnesses (the `K[63]` part is in the plugs' constants, and
`d`'s terms are in lane 4's plug alone). -/
def spT1Terms : List (ℤ × ℕ) :=
  spBitTerms (eBaseOf 59) 1 ++ spBitTerms (eBaseOf 60) 1 ++ spBitTerms (spR63Vb + 0) 2
    ++ spBitTerms (spR63Vb + 64) 1 ++ spW63RawTerms

/-- `T2`'s terms in round 63: `Σ₀(a) + Maj(a,b,c)`. -/
def spT2Terms : List (ℤ × ℕ) :=
  spBitTerms (spR63Vb + 96) 2 ++ spBitTerms (spR63Vb + 160) 2

/-- Feed-forward lane `w`'s constant: `H0[w]`, plus `K[63]` in the fused lanes 0 and 4
(whose sums carry round 63's raw `T1`). -/
def spFinConst (w : ℕ) : ℕ :=
  ivWord w + (if w = 0 ∨ w = 4 then Xark.Sha256Spec.K 63 else 0)

/-- Feed-forward lane `w`'s plug terms: the state word (or, for lanes 0 and 4, round 63's
raw `T1`/`T2` sums). -/
def spFinTerms (w : ℕ) : List (ℤ × ℕ) :=
  if w = 0 then spT1Terms ++ spT2Terms
  else if w = 4 then spBitTerms (aBaseOf 59) 1 ++ spT1Terms
  else if w = 1 then spBitTerms spA62Base 1
  else if w = 2 then spBitTerms (aBaseOf 61) 1
  else if w = 3 then spBitTerms (aBaseOf 60) 1
  else if w = 5 then spBitTerms spE62Base 1
  else if w = 6 then spBitTerms (eBaseOf 61) 1
  else spBitTerms (eBaseOf 60) 1

/-- Feed-forward lane `w`'s plug (its constant plus the state word's terms). -/
def spFinPlug (w : ℕ) : ZLC :=
  ⟨((spFinConst w : ℕ) : ℤ), normTerms leNat (spFinTerms w)⟩

/-- Feed-forward lane `w`'s reduce call. -/
def spFinCall (w : ℕ) : Call :=
  ⟨(if w = 0 ∨ w = 4 then Xark.Templates.Reduce36.template
      else Xark.Templates.Reduce33.template), [spFinPlug w], xDigestBase w⟩

/-- Feed-forward lane `w`'s segment. -/
def spFinSeg (w : ℕ) : Seg := .call (spFinCall w)

/-- **The eight feed-forward adds** (`s11191..s11198`), one per digest word. -/
def finSegs : List Seg := (List.range 8).map spFinSeg


/-! ## Reading a term list and a word's bits -/

/-- The value of an integer term list: `Σ cᵢ · σ(xᵢ)`. -/
def spTermsVal (l : List (ℤ × ℕ)) (σ : ℕ → F) : F :=
  (l.map fun t => ((t.1 : F)) * σ t.2).sum

theorem spTermsVal_append (l l' : List (ℤ × ℕ)) (σ : ℕ → F) :
    spTermsVal (l ++ l') σ = spTermsVal l σ + spTermsVal l' σ := by
  simp [spTermsVal, List.map_append, List.sum_append]

/-- Normalizing the exporter's term list (sort by variable, merge, drop zeros) preserves
its value. -/
theorem spTermsVal_normTerms (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    spTermsVal (normTerms leNat l) σ = spTermsVal l σ :=
  eval_normTerms_int leNat l σ

/-- A bit run's term list evaluates to the weighted sum of the variables it names. -/
theorem spTermsVal_bitTerms (base stride : ℕ) (σ : ℕ → F) :
    spTermsVal (spBitTerms base stride) σ
      = ∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (base + stride * i) := by
  rw [spBitTerms, spTermsVal, List.map_map, Xark.Templates.Add32.sum_map_range]
  rfl

/-- Negating a term list's coefficients negates its value. -/
theorem spTermsVal_neg (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    spTermsVal (l.map fun t => (-t.1, t.2)) σ = - spTermsVal l σ := by
  simp only [spTermsVal, List.map_map, Function.comp_def]
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.cast_neg]
    ring

/-- A variable word's value is the weighted sum of its bit variables. -/
theorem spSrc_val_var (b : ℕ) (σ : ℕ → F) :
    Src.val (.var b) σ = ∑ i ∈ Finset.range 32, 2 ^ i * (σ (b + i)).val := by
  simp only [Src.val, Src.bit]
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

/-- `1`'s canonical value (the field is `ZMod r`, `r` the BN254 scalar prime). -/
theorem spOne_val : (1 : F).val = 1 := by
  rw [ZMod.val_one_eq_one_mod]
  exact Nat.mod_eq_of_lt (by
    have := Xark.Templates.ToBits.two_pow_lt_r' (n := 1) (by norm_num)
    norm_num at this
    omega)

/-- A constant word's value is the word itself (its low 32 bits). -/
theorem spSrc_val_konst (w : ℕ) (σ : ℕ → F) : Src.val (.konst w) σ = w % 2 ^ 32 := by
  have hbit : ∀ i,
      ((if w.testBit i then 1 else 0 : ℕ) : F).val = (if w.testBit i then 1 else 0) := by
    intro i
    split
    · simpa using spOne_val
    · simp
  simp only [Src.val, Src.bit]
  rw [Finset.sum_congr rfl (fun i _ => by rw [hbit i])]
  have h1 : ∑ i ∈ Finset.range 32, (if w.testBit i then 1 else 0) * 2 ^ i
      = ∑ i ∈ Finset.range 32, (if (w % 2 ^ 32).testBit i then 1 else 0) * 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.testBit_mod_two_pow]
    simp [Finset.mem_range.mp hi]
  have h3 : ∑ i ∈ Finset.range 32, (if (w % 2 ^ 32).testBit i then 1 else 0) * 2 ^ i
      = w % 2 ^ 32 :=
    Xark.Sha256Spec.sum_range_testBit_word (w % 2 ^ 32) 32 (Nat.mod_lt _ (by norm_num))
  exact h1.trans h3

/-- A word source's value is below `2³²`. -/
theorem spSrc_val_lt (s : Src) (σ : ℕ → F) (h : ∀ i < 32, IsBit (s.bit σ i)) :
    Src.val s σ < 2 ^ 32 := by
  rw [Src.val]
  exact Xark.Sha256Spec.sum_range_word_lt (fun i => (s.bit σ i).val) 32
    (fun i hi => Xark.Templates.Add32.isBit_val (h i hi))

/-- **A word source's bit is the tested bit of the word's value.** -/
theorem spSrc_bit_eq (s : Src) (σ : ℕ → F) (h : ∀ i < 32, IsBit (s.bit σ i)) {i : ℕ}
    (hi : i < 32) : s.bit σ i = (if (Src.val s σ).testBit i then 1 else 0) := by
  have hv : ∀ j < 32, (s.bit σ j).val ≤ 1 := fun j hj => Xark.Templates.Add32.isBit_val (h j hj)
  have hiff := Xark.Sha256Spec.testBit_sum_range_word (fun j => (s.bit σ j).val) 32 hv i hi
  show s.bit σ i = if (∑ j ∈ Finset.range 32, (s.bit σ j).val * 2 ^ j).testBit i then 1 else 0
  exact Xark.Templates.Add32.bit_eq_testBit (h i hi) hiff

/-- `natBit r`'s canonical value is `r`, for `r < 2`. -/
theorem spNatBit_val {r : ℕ} (h : r < 2) : (Xark.HashOps.natBit r).val = r := by
  have h0 : r = 0 ∨ r = 1 := by omega
  rcases h0 with h0 | h0 <;> subst h0 <;> simp [Xark.HashOps.natBit, ZMod.val_one]

/-! ## The single-row gadgets on a call's inputs -/

theorem spXor3_ins (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F) :
    Xark.Templates.Xor3.template.ins
        ((⟨Xark.Templates.Xor3.template, [p0, p1, p2], base⟩ : Call).lift σ)
      = [(ZLC.toF p0).eval σ, (ZLC.toF p1).eval σ, (ZLC.toF p2).eval σ] := by
  rw [Xark.Templates.Xor3.ins_eq]
  simp [Call.lift, Call.env]

theorem spXor3_outs (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F) :
    Xark.Templates.Xor3.template.outs
        ((⟨Xark.Templates.Xor3.template, [p0, p1, p2], base⟩ : Call).lift σ)
      = [σ base] := by
  rw [Xark.Templates.Xor3.outs_eq]
  simp [Call.lift, Call.env, LC.eval, LC.var]

/-- A satisfied `xor3` call's output is the parity of its three inputs' values. -/
theorem spXor3_spec (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F)
    (h0 : IsBit ((ZLC.toF p0).eval σ)) (h1 : IsBit ((ZLC.toF p1).eval σ))
    (h2 : IsBit ((ZLC.toF p2).eval σ))
    (hsat : Xark.Templates.Xor3.template.Sat
      ((⟨Xark.Templates.Xor3.template, [p0, p1, p2], base⟩ : Call).lift σ)) :
    (σ base).val = (((ZLC.toF p0).eval σ).val + ((ZLC.toF p1).eval σ).val
      + ((ZLC.toF p2).eval σ).val) % 2 := by
  have hass : Xark.Templates.Xor3.Assumptions
      (Xark.Templates.Xor3.template.ins
        ((⟨Xark.Templates.Xor3.template, [p0, p1, p2], base⟩ : Call).lift σ)) := by
    rw [spXor3_ins]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have h := Xark.Templates.Xor3.soundness _ hass hsat
  rw [Xark.Templates.Xor3.Spec, spXor3_outs, spXor3_ins] at h
  simp only [List.cons.injEq, and_true] at h
  rw [h]
  exact spNatBit_val (Nat.mod_lt _ (by norm_num))

theorem spMaj3_ins (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F) :
    Xark.Templates.Maj3.template.ins
        ((⟨Xark.Templates.Maj3.template, [p0, p1, p2], base⟩ : Call).lift σ)
      = [(ZLC.toF p0).eval σ, (ZLC.toF p1).eval σ, (ZLC.toF p2).eval σ] := by
  rw [Xark.Templates.Maj3.ins_eq]
  simp [Call.lift, Call.env]

theorem spMaj3_outs (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F) :
    Xark.Templates.Maj3.template.outs
        ((⟨Xark.Templates.Maj3.template, [p0, p1, p2], base⟩ : Call).lift σ)
      = [σ base] := by
  rw [Xark.Templates.Maj3.outs_eq]
  simp [Call.lift, Call.env, LC.eval, LC.var]

/-- A satisfied `maj3` call's output is the majority of its three inputs' values. -/
theorem spMaj3_spec (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F)
    (h0 : IsBit ((ZLC.toF p0).eval σ)) (h1 : IsBit ((ZLC.toF p1).eval σ))
    (h2 : IsBit ((ZLC.toF p2).eval σ))
    (hsat : Xark.Templates.Maj3.template.Sat
      ((⟨Xark.Templates.Maj3.template, [p0, p1, p2], base⟩ : Call).lift σ)) :
    (σ base).val = ((((ZLC.toF p0).eval σ).val + ((ZLC.toF p1).eval σ).val
      + ((ZLC.toF p2).eval σ).val) / 2) := by
  have hass : Xark.Templates.Maj3.Assumptions
      (Xark.Templates.Maj3.template.ins
        ((⟨Xark.Templates.Maj3.template, [p0, p1, p2], base⟩ : Call).lift σ)) := by
    rw [spMaj3_ins]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have h := Xark.Templates.Maj3.soundness _ hass hsat
  rw [Xark.Templates.Maj3.Spec, spMaj3_outs, spMaj3_ins] at h
  simp only [List.cons.injEq, and_true] at h
  rw [h]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hb0 := Xark.Templates.Add32.isBit_val h0
  have hb1 := Xark.Templates.Add32.isBit_val h1
  have hb2 := Xark.Templates.Add32.isBit_val h2
  exact spNatBit_val (by omega)

theorem spCh_ins (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F) :
    Xark.Templates.Ch.template.ins
        ((⟨Xark.Templates.Ch.template, [p0, p1, p2], base⟩ : Call).lift σ)
      = [(ZLC.toF p0).eval σ, (ZLC.toF p1).eval σ, (ZLC.toF p2).eval σ] := by
  rw [Xark.Templates.Ch.ins_eq]
  simp [Call.lift, Call.env]

theorem spCh_outs (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F) :
    Xark.Templates.Ch.template.outs
        ((⟨Xark.Templates.Ch.template, [p0, p1, p2], base⟩ : Call).lift σ)
      = [(ZLC.toF p2).eval σ + σ base] := by
  change (⟨Xark.Templates.Ch.template, [p0, p1, p2], base⟩ : Call).t.outs
      ((⟨Xark.Templates.Ch.template, [p0, p1, p2], base⟩ : Call).lift σ)
    = [(ZLC.toF p2).eval σ + σ base]
  rw [Call.outs]
  change List.map (fun l => (LC.bind l _).eval σ) Xark.Templates.Ch.template.outputs = _
  rw [Xark.Templates.Ch.outputs_eq]
  simp only [List.map_cons, List.map_nil]
  rw [Xark.R1cs.LC.eval_bind]
  simp [Call.lift, Call.env, ZLC.toF, LC.eval, LC.var]

/-- A satisfied `ch` call's output line `g + w` is `f` where `e = 1` and `g` otherwise. -/
theorem spCh_spec (p0 p1 p2 : ZLC) (base : ℕ) (σ : ℕ → F)
    (h0 : IsBit ((ZLC.toF p0).eval σ)) (h1 : IsBit ((ZLC.toF p1).eval σ))
    (h2 : IsBit ((ZLC.toF p2).eval σ))
    (hsat : Xark.Templates.Ch.template.Sat
      ((⟨Xark.Templates.Ch.template, [p0, p1, p2], base⟩ : Call).lift σ)) :
    (ZLC.toF p2).eval σ + σ base
      = if (ZLC.toF p0).eval σ = 1 then (ZLC.toF p1).eval σ else (ZLC.toF p2).eval σ := by
  have hass : Xark.Templates.Ch.Assumptions
      (Xark.Templates.Ch.template.ins
        ((⟨Xark.Templates.Ch.template, [p0, p1, p2], base⟩ : Call).lift σ)) := by
    rw [spCh_ins]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have h := Xark.Templates.Ch.soundness _ hass hsat
  rw [Xark.Templates.Ch.Spec, spCh_ins] at h
  rw [spCh_outs] at h
  simp only [List.cons.injEq, and_true] at h
  rw [h]
  simp only [List.getD_cons_zero, List.getD_cons_succ]

/-! ## Reading a reduction's output word -/

/-- **A `reduce::<N>` call's outputs are the low 32 bits of its plug.** -/
theorem spReduce_out {T : Template} (pl : ZLC) (b N : ℕ) (σ : ℕ → F)
    (hins : T.inputs = [LC.var (.plug 0)]) (houts : T.outputs = Xark.Reduce.modelOutputs)
    (hspec : Xark.Reduce.SpecAt N (T.ins ((⟨T, [pl], b⟩ : Call).lift σ))
      (T.outs ((⟨T, [pl], b⟩ : Call).lift σ))) :
    (∑ i ∈ Finset.range 32, 2 ^ i * (σ (b + i)).val)
      = ((ZLC.toF pl).eval σ).val % 2 ^ 32 := by
  obtain ⟨-, hout⟩ := hspec
  have hin : (⟨T, [pl], b⟩ : Call).t.ins ((⟨T, [pl], b⟩ : Call).lift σ)
      = [(ZLC.toF pl).eval σ] := by
    rw [Call.ins, hins]
    simp only [List.map_cons, List.map_nil]
    congr 1
    rw [Xark.R1cs.LC.eval_bind]
    simp [Call.env, LC.eval, LC.var, ZLC.toF]
  have houts' : (⟨T, [pl], b⟩ : Call).t.outs ((⟨T, [pl], b⟩ : Call).lift σ)
      = (List.range 32).map (fun i => σ (b + i)) := by
    rw [Call.outs, houts, Xark.Reduce.modelOutputs, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    rw [Xark.R1cs.LC.eval_bind]
    simp [Call.env, LC.eval, LC.var]
  rw [hin, houts'] at hout
  have hpoint : ∀ i < 32, σ (b + i) = Xark.Template.bitOf ((ZLC.toF pl).eval σ) i := by
    intro i hi
    have h2 : (List.range 32)[i]? = some i := by
      rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_range]
    have h := congrArg (fun l => l.getD i (0 : F)) hout
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_map, h2] at h
    simpa using h
  rw [Finset.sum_congr rfl fun i hi => by
    rw [hpoint i (Finset.mem_range.mp hi)]]
  exact sum_bitOf_val ((ZLC.toF pl).eval σ)

theorem spReduce33_out (pl : ZLC) (b : ℕ) (σ : ℕ → F)
    (hsat : Xark.Templates.Reduce33.template.Sat
      ((⟨Xark.Templates.Reduce33.template, [pl], b⟩ : Call).lift σ)) :
    (∑ i ∈ Finset.range 32, 2 ^ i * (σ (b + i)).val)
      = ((ZLC.toF pl).eval σ).val % 2 ^ 32 :=
  spReduce_out pl b 33 σ Xark.Templates.Reduce33.inputs_eq Xark.Templates.Reduce33.outputs_eq
    (Xark.Templates.Reduce33.soundness _ hsat)

theorem spReduce34_out (pl : ZLC) (b : ℕ) (σ : ℕ → F)
    (hsat : Xark.Templates.Reduce34.template.Sat
      ((⟨Xark.Templates.Reduce34.template, [pl], b⟩ : Call).lift σ)) :
    (∑ i ∈ Finset.range 32, 2 ^ i * (σ (b + i)).val)
      = ((ZLC.toF pl).eval σ).val % 2 ^ 32 :=
  spReduce_out pl b 34 σ Xark.Templates.Reduce34.inputs_eq Xark.Templates.Reduce34.outputs_eq
    (Xark.Templates.Reduce34.soundness _ hsat)

theorem spReduce35_out (pl : ZLC) (b : ℕ) (σ : ℕ → F)
    (hsat : Xark.Templates.Reduce35.template.Sat
      ((⟨Xark.Templates.Reduce35.template, [pl], b⟩ : Call).lift σ)) :
    (∑ i ∈ Finset.range 32, 2 ^ i * (σ (b + i)).val)
      = ((ZLC.toF pl).eval σ).val % 2 ^ 32 :=
  spReduce_out pl b 35 σ Xark.Templates.Reduce35.inputs_eq Xark.Templates.Reduce35.outputs_eq
    (Xark.Templates.Reduce35.soundness _ hsat)

theorem spReduce36_out (pl : ZLC) (b : ℕ) (σ : ℕ → F)
    (hsat : Xark.Templates.Reduce36.template.Sat
      ((⟨Xark.Templates.Reduce36.template, [pl], b⟩ : Call).lift σ)) :
    (∑ i ∈ Finset.range 32, 2 ^ i * (σ (b + i)).val)
      = ((ZLC.toF pl).eval σ).val % 2 ^ 32 :=
  spReduce_out pl b 36 σ Xark.Templates.Reduce36.inputs_eq Xark.Templates.Reduce36.outputs_eq
    (Xark.Templates.Reduce36.soundness _ hsat)

/-- The plug's value: its constant plus its term list. -/
theorem spPlug_eval (c : ℕ) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    (ZLC.toF (⟨(c : ℤ), l⟩ : ZLC)).eval σ = ((c : ℕ) : F) + spTermsVal l σ := by
  rw [zlc_eval_eq]
  rfl

/-! ## Splitting a satisfied run -/

/-- A satisfied `List.range`-indexed run's `i`-th segment. -/
theorem spSat_range_map {n : ℕ} {f : ℕ → Seg} {σ : ℕ → F}
    (h : Sat ((List.range n).map f) σ) {i : ℕ} (hi : i < n) : Sat (f i).rows σ := by
  intro r hr
  exact h r (List.mem_flatMap.mpr ⟨f i, List.mem_map_of_mem (List.mem_range.mpr hi), hr⟩)

/-- The `i`-th call of a satisfied `List.range` run satisfies its template. -/
theorem spCall_sat {n : ℕ} {f : ℕ → Call} {σ : ℕ → F}
    (h : Sat ((List.range n).map fun i => .call (f i)) σ) {i : ℕ} (hi : i < n) :
    (f i).t.Sat ((f i).lift σ) :=
  Call.sat_rows (spSat_range_map h hi)


/-! ## What a gadget run computes

Each run's calls are satisfied, so each output bit is the gadget's spec on its inputs; the
input bits are the operand word's bits, so the weighted sum of the outputs is the word
function of the operand's value (`Xor3`/`Maj3`/`Ch`'s contracts in `Formal/HashOps.lean`
and `Xark.Sha256Spec`'s per-bit value lemmas). -/

/-- The parity form of `Σ₁` output bit `i`, over the word bits given by `hval`. -/
theorem spSigma1_sum (start : ℕ) (w : ℕ → ZLC) (W : ℕ) (σ : ℕ → F)
    (hins : ∀ i < 32, IsBit ((w i).toF.eval σ))
    (hval : ∀ i < 32, ((w i).toF.eval σ).val = if W.testBit i then 1 else 0)
    (hsat : Sat (spSigma1Segs start w) σ) :
    (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (start + 2 * i))
      = ((Xark.Sha256Spec.bigSigma1Val W : ℕ) : F) := by
  have hout : ∀ i (hi : i < 32), (σ (start + 2 * i)).val
      = Xark.Sha256Spec.bitVal (Xark.Sha256Spec.xor3Word
          (Xark.rotr (Xark.Sha256Spec.natWord W) 6)
          (Xark.rotr (Xark.Sha256Spec.natWord W) 11)
          (Xark.rotr (Xark.Sha256Spec.natWord W) 25)) i := by
    intro i hi
    have hcall : Xark.Templates.Xor3.template.Sat
        ((⟨Xark.Templates.Xor3.template,
          [w ((i + 6) % 32), w ((i + 11) % 32), w ((i + 25) % 32)],
          start + 2 * i⟩ : Call).lift σ) :=
      spCall_sat (f := fun i => ⟨Xark.Templates.Xor3.template,
        [w ((i + 6) % 32), w ((i + 11) % 32), w ((i + 25) % 32)], start + 2 * i⟩) hsat hi
    have hspec := spXor3_spec _ _ _ _ σ (hins _ (by omega)) (hins _ (by omega))
      (hins _ (by omega)) hcall
    have e0 : ((w ((i + 6) % 32)).toF.eval σ).val
        = (if (Xark.rotr (Xark.Sha256Spec.natWord W) 6) ⟨i, hi⟩ then 1 else 0) := by
      rw [hval _ (by omega)]
      rfl
    have e1 : ((w ((i + 11) % 32)).toF.eval σ).val
        = (if (Xark.rotr (Xark.Sha256Spec.natWord W) 11) ⟨i, hi⟩ then 1 else 0) := by
      rw [hval _ (by omega)]
      rfl
    have e2 : ((w ((i + 25) % 32)).toF.eval σ).val
        = (if (Xark.rotr (Xark.Sha256Spec.natWord W) 25) ⟨i, hi⟩ then 1 else 0) := by
      rw [hval _ (by omega)]
      rfl
    rw [hspec, e0, e1, e2, Xark.Sha256Spec.bitVal_of_lt _ _ hi]
    exact Xark.Sha256Spec.xor3_nat _ _ _ ⟨i, hi⟩
  rw [Xark.Templates.Add32.cast_sum (fun i => 2 ^ i) (fun i => σ (start + 2 * i))
    (Finset.range 32)]
  have hnat : (∑ i ∈ Finset.range 32, 2 ^ i * (σ (start + 2 * i)).val)
      = Xark.Sha256Spec.bigSigma1Val W := by
    rw [show Xark.Sha256Spec.bigSigma1Val W = Xark.Sha256Spec.wordNat
        (Xark.Sha256Spec.xor3Word
          (Xark.rotr (Xark.Sha256Spec.natWord W) 6)
          (Xark.rotr (Xark.Sha256Spec.natWord W) 11)
          (Xark.rotr (Xark.Sha256Spec.natWord W) 25)) from rfl,
      Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hout i (Finset.mem_range.mp hi), Nat.mul_comm]
  rw [hnat]

theorem spSigma0_sum (start : ℕ) (w : ℕ → ZLC) (W : ℕ) (σ : ℕ → F)
    (hins : ∀ i < 32, IsBit ((w i).toF.eval σ))
    (hval : ∀ i < 32, ((w i).toF.eval σ).val = if W.testBit i then 1 else 0)
    (hsat : Sat (spSigma0Segs start w) σ) :
    (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (start + 2 * i))
      = ((Xark.Sha256Spec.bigSigma0Val W : ℕ) : F) := by
  have hout : ∀ i (hi : i < 32), (σ (start + 2 * i)).val
      = Xark.Sha256Spec.bitVal (Xark.Sha256Spec.xor3Word
          (Xark.rotr (Xark.Sha256Spec.natWord W) 2)
          (Xark.rotr (Xark.Sha256Spec.natWord W) 13)
          (Xark.rotr (Xark.Sha256Spec.natWord W) 22)) i := by
    intro i hi
    have hcall : Xark.Templates.Xor3.template.Sat
        ((⟨Xark.Templates.Xor3.template,
          [w ((i + 2) % 32), w ((i + 13) % 32), w ((i + 22) % 32)],
          start + 2 * i⟩ : Call).lift σ) :=
      spCall_sat (f := fun i => ⟨Xark.Templates.Xor3.template,
        [w ((i + 2) % 32), w ((i + 13) % 32), w ((i + 22) % 32)], start + 2 * i⟩) hsat hi
    have hspec := spXor3_spec _ _ _ _ σ (hins _ (by omega)) (hins _ (by omega))
      (hins _ (by omega)) hcall
    have e0 : ((w ((i + 2) % 32)).toF.eval σ).val
        = (if (Xark.rotr (Xark.Sha256Spec.natWord W) 2) ⟨i, hi⟩ then 1 else 0) := by
      rw [hval _ (by omega)]
      rfl
    have e1 : ((w ((i + 13) % 32)).toF.eval σ).val
        = (if (Xark.rotr (Xark.Sha256Spec.natWord W) 13) ⟨i, hi⟩ then 1 else 0) := by
      rw [hval _ (by omega)]
      rfl
    have e2 : ((w ((i + 22) % 32)).toF.eval σ).val
        = (if (Xark.rotr (Xark.Sha256Spec.natWord W) 22) ⟨i, hi⟩ then 1 else 0) := by
      rw [hval _ (by omega)]
      rfl
    rw [hspec, e0, e1, e2, Xark.Sha256Spec.bitVal_of_lt _ _ hi]
    exact Xark.Sha256Spec.xor3_nat _ _ _ ⟨i, hi⟩
  rw [Xark.Templates.Add32.cast_sum (fun i => 2 ^ i) (fun i => σ (start + 2 * i))
    (Finset.range 32)]
  have hnat : (∑ i ∈ Finset.range 32, 2 ^ i * (σ (start + 2 * i)).val)
      = Xark.Sha256Spec.bigSigma0Val W := by
    rw [show Xark.Sha256Spec.bigSigma0Val W = Xark.Sha256Spec.wordNat
        (Xark.Sha256Spec.xor3Word
          (Xark.rotr (Xark.Sha256Spec.natWord W) 2)
          (Xark.rotr (Xark.Sha256Spec.natWord W) 13)
          (Xark.rotr (Xark.Sha256Spec.natWord W) 22)) from rfl,
      Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hout i (Finset.mem_range.mp hi), Nat.mul_comm]
  rw [hnat]


theorem spMaj_sum (start : ℕ) (wa wb wc : ℕ → ZLC) (Wa Wb Wc : ℕ) (σ : ℕ → F)
    (hinsa : ∀ i < 32, IsBit ((wa i).toF.eval σ))
    (hinsb : ∀ i < 32, IsBit ((wb i).toF.eval σ))
    (hinsc : ∀ i < 32, IsBit ((wc i).toF.eval σ))
    (hvala : ∀ i < 32, ((wa i).toF.eval σ).val = if Wa.testBit i then 1 else 0)
    (hvalb : ∀ i < 32, ((wb i).toF.eval σ).val = if Wb.testBit i then 1 else 0)
    (hvalc : ∀ i < 32, ((wc i).toF.eval σ).val = if Wc.testBit i then 1 else 0)
    (hsat : Sat (spMajSegs start wa wb wc) σ) :
    (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (start + 2 * i))
      = ((Xark.Sha256Spec.majVal Wa Wb Wc : ℕ) : F) := by
  have hout : ∀ i (hi : i < 32), (σ (start + 2 * i)).val
      = Xark.Sha256Spec.bitVal (Xark.Sha256Spec.majWord
          (Xark.Sha256Spec.natWord Wa) (Xark.Sha256Spec.natWord Wb)
          (Xark.Sha256Spec.natWord Wc)) i := by
    intro i hi
    have hcall : Xark.Templates.Maj3.template.Sat
        ((⟨Xark.Templates.Maj3.template, [wa i, wb i, wc i], start + 2 * i⟩ : Call).lift σ) :=
      spCall_sat (f := fun i => ⟨Xark.Templates.Maj3.template, [wa i, wb i, wc i],
        start + 2 * i⟩) hsat hi
    have hspec := spMaj3_spec _ _ _ _ σ (hinsa i hi) (hinsb i hi) (hinsc i hi) hcall
    have e0 : ((wa i).toF.eval σ).val = (if (Xark.Sha256Spec.natWord Wa) ⟨i, hi⟩ then 1 else 0) := by
      rw [hvala i hi]; rfl
    have e1 : ((wb i).toF.eval σ).val = (if (Xark.Sha256Spec.natWord Wb) ⟨i, hi⟩ then 1 else 0) := by
      rw [hvalb i hi]; rfl
    have e2 : ((wc i).toF.eval σ).val = (if (Xark.Sha256Spec.natWord Wc) ⟨i, hi⟩ then 1 else 0) := by
      rw [hvalc i hi]; rfl
    rw [hspec, e0, e1, e2, Xark.Sha256Spec.bitVal_of_lt _ _ hi,
      Xark.Sha256Spec.majWord_nat]
  rw [Xark.Templates.Add32.cast_sum (fun i => 2 ^ i) (fun i => σ (start + 2 * i))
    (Finset.range 32)]
  have hnat : (∑ i ∈ Finset.range 32, 2 ^ i * (σ (start + 2 * i)).val)
      = Xark.Sha256Spec.majVal Wa Wb Wc := by
    rw [show Xark.Sha256Spec.majVal Wa Wb Wc = Xark.Sha256Spec.wordNat
        (Xark.Sha256Spec.majWord (Xark.Sha256Spec.natWord Wa) (Xark.Sha256Spec.natWord Wb)
          (Xark.Sha256Spec.natWord Wc)) from rfl,
      Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hout i (Finset.mem_range.mp hi), Nat.mul_comm]
  rw [hnat]


/-- A field bit whose canonical value is `if b then 1 else 0` is that `0/1` element. -/
theorem spBit_eq_ite {x : F} (hx : IsBit x) {b : Bool} (h : x.val = (if b then 1 else 0)) :
    x = (if b then 1 else 0) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [h]
  cases b
  · rfl
  · rfl

/-- The function `Ch`'s word value bit `i` as the `f`/`g` selection on the words' bits. -/
theorem spChBit (We Wf Wg i : ℕ) (hi : i < 32) :
    Xark.Sha256Spec.bitVal (Xark.Sha256Spec.chWord
        (Xark.Sha256Spec.natWord We) (Xark.Sha256Spec.natWord Wf)
        (Xark.Sha256Spec.natWord Wg)) i
      = (if We.testBit i then (if Wf.testBit i then 1 else 0)
          else (if Wg.testBit i then 1 else 0)) := by
  rw [Xark.Sha256Spec.bitVal_of_lt _ _ hi, Xark.Sha256Spec.chWord_bit]
  cases h1 : We.testBit i <;> cases h2 : Wf.testBit i <;> cases h3 : Wg.testBit i <;>
    simp [Xark.Sha256Spec.natWord, h1, h2, h3]

/-- The `ch` run's contribution to a reduction's sum: the `g` bits plus the `ch`
witnesses are `Ch`'s word value. -/
theorem spCh_sum (start gbase : ℕ) (we wf : ℕ → ZLC) (We Wf Wg : ℕ) (σ : ℕ → F)
    (hinsE : ∀ i < 32, IsBit ((we i).toF.eval σ))
    (hinsF : ∀ i < 32, IsBit ((wf i).toF.eval σ))
    (hinsG : ∀ i < 32, IsBit (σ (gbase + i)))
    (hvalE : ∀ i < 32, ((we i).toF.eval σ).val = if We.testBit i then 1 else 0)
    (hvalF : ∀ i < 32, ((wf i).toF.eval σ).val = if Wf.testBit i then 1 else 0)
    (hvalG : ∀ i < 32, (σ (gbase + i)).val = if Wg.testBit i then 1 else 0)
    (hsat : Sat (spChSegs start we wf (spVarBits gbase)) σ) :
    (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (gbase + i))
        + (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (start + i))
      = ((Xark.Sha256Spec.chVal We Wf Wg : ℕ) : F) := by
  have hg : ∀ i, (ZLC.toF (spVarBits gbase i)).eval σ = σ (gbase + i) := by
    intro i
    simp [spVarBits, ZLC.toF, LC.eval]
  have hbit : ∀ i (hi : i < 32), (σ (gbase + i) + σ (start + i)).val
      = Xark.Sha256Spec.bitVal (Xark.Sha256Spec.chWord
          (Xark.Sha256Spec.natWord We) (Xark.Sha256Spec.natWord Wf)
          (Xark.Sha256Spec.natWord Wg)) i := by
    intro i hi
    have hcall : Xark.Templates.Ch.template.Sat
        ((⟨Xark.Templates.Ch.template, [we i, wf i, spVarBits gbase i],
          start + i⟩ : Call).lift σ) :=
      spCall_sat (f := fun i => ⟨Xark.Templates.Ch.template,
        [we i, wf i, spVarBits gbase i], start + i⟩) hsat hi
    have hspec := spCh_spec (we i) (wf i) (spVarBits gbase i) (start + i) σ
      (hinsE i hi) (hinsF i hi) (hg i ▸ hinsG i hi) hcall
    rw [hg i] at hspec
    rw [hspec, spChBit We Wf Wg i hi]
    have heE : (we i).toF.eval σ = (if We.testBit i then 1 else 0) :=
      spBit_eq_ite (hinsE i hi) (hvalE i hi)
    have heF : (wf i).toF.eval σ = (if Wf.testBit i then 1 else 0) :=
      spBit_eq_ite (hinsF i hi) (hvalF i hi)
    have heG : σ (gbase + i) = (if Wg.testBit i then 1 else 0) :=
      spBit_eq_ite (hinsG i hi) (hvalG i hi)
    rw [heE, heF, heG]
    cases h1 : We.testBit i <;> cases h2 : Wf.testBit i <;> cases h3 : Wg.testBit i <;>
      decide
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add]
  rw [Xark.Templates.Add32.cast_sum (fun i => 2 ^ i)
    (fun i => σ (gbase + i) + σ (start + i)) (Finset.range 32)]
  have hnat : (∑ i ∈ Finset.range 32, 2 ^ i * (σ (gbase + i) + σ (start + i)).val)
      = Xark.Sha256Spec.chVal We Wf Wg := by
    rw [show Xark.Sha256Spec.chVal We Wf Wg = Xark.Sha256Spec.wordNat
        (Xark.Sha256Spec.chWord (Xark.Sha256Spec.natWord We) (Xark.Sha256Spec.natWord Wf)
          (Xark.Sha256Spec.natWord Wg)) from rfl,
      Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hbit i (Finset.mem_range.mp hi), Nat.mul_comm]
  rw [hnat]


/-! ## Word and gadget values as casts -/

/-- A variable word's bit terms evaluate to the word's value. -/
theorem spVar_terms_cast (b : ℕ) (σ : ℕ → F) :
    spTermsVal (spBitTerms b 1) σ = ((Src.val (.var b) σ : ℕ) : F) := by
  rw [spTermsVal_bitTerms]
  simp only [Nat.one_mul]
  rw [Xark.Templates.Add32.cast_sum, spSrc_val_var]

/-- A `Σ₁` run's output terms evaluate to `Σ₁` of the operand. -/
theorem spSigma1_terms_cast (start : ℕ) (w : ℕ → ZLC) (W : ℕ) (σ : ℕ → F)
    (hins : ∀ i < 32, IsBit ((w i).toF.eval σ))
    (hval : ∀ i < 32, ((w i).toF.eval σ).val = if W.testBit i then 1 else 0)
    (hsat : Sat (spSigma1Segs start w) σ) :
    spTermsVal (spBitTerms start 2) σ = ((Xark.Sha256Spec.bigSigma1Val W : ℕ) : F) := by
  rw [spTermsVal_bitTerms]
  exact spSigma1_sum start w W σ hins hval hsat

/-- A `Σ₀` run's output terms evaluate to `Σ₀` of the operand. -/
theorem spSigma0_terms_cast (start : ℕ) (w : ℕ → ZLC) (W : ℕ) (σ : ℕ → F)
    (hins : ∀ i < 32, IsBit ((w i).toF.eval σ))
    (hval : ∀ i < 32, ((w i).toF.eval σ).val = if W.testBit i then 1 else 0)
    (hsat : Sat (spSigma0Segs start w) σ) :
    spTermsVal (spBitTerms start 2) σ = ((Xark.Sha256Spec.bigSigma0Val W : ℕ) : F) := by
  rw [spTermsVal_bitTerms]
  exact spSigma0_sum start w W σ hins hval hsat

/-- A `Maj` run's output terms evaluate to `Maj` of the operands. -/
theorem spMaj_terms_cast (start : ℕ) (wa wb wc : ℕ → ZLC) (Wa Wb Wc : ℕ) (σ : ℕ → F)
    (hinsa : ∀ i < 32, IsBit ((wa i).toF.eval σ))
    (hinsb : ∀ i < 32, IsBit ((wb i).toF.eval σ))
    (hinsc : ∀ i < 32, IsBit ((wc i).toF.eval σ))
    (hvala : ∀ i < 32, ((wa i).toF.eval σ).val = if Wa.testBit i then 1 else 0)
    (hvalb : ∀ i < 32, ((wb i).toF.eval σ).val = if Wb.testBit i then 1 else 0)
    (hvalc : ∀ i < 32, ((wc i).toF.eval σ).val = if Wc.testBit i then 1 else 0)
    (hsat : Sat (spMajSegs start wa wb wc) σ) :
    spTermsVal (spBitTerms start 2) σ = ((Xark.Sha256Spec.majVal Wa Wb Wc : ℕ) : F) := by
  rw [spTermsVal_bitTerms]
  exact spMaj_sum start wa wb wc Wa Wb Wc σ hinsa hinsb hinsc hvala hvalb hvalc hsat

/-- The `ch` run's witness terms plus `g`'s bit terms evaluate to `Ch` of the operands. -/
theorem spCh_terms_cast (start gbase : ℕ) (we wf : ℕ → ZLC) (We Wf Wg : ℕ) (σ : ℕ → F)
    (hinsE : ∀ i < 32, IsBit ((we i).toF.eval σ))
    (hinsF : ∀ i < 32, IsBit ((wf i).toF.eval σ))
    (hinsG : ∀ i < 32, IsBit (σ (gbase + i)))
    (hvalE : ∀ i < 32, ((we i).toF.eval σ).val = if We.testBit i then 1 else 0)
    (hvalF : ∀ i < 32, ((wf i).toF.eval σ).val = if Wf.testBit i then 1 else 0)
    (hvalG : ∀ i < 32, (σ (gbase + i)).val = if Wg.testBit i then 1 else 0)
    (hsat : Sat (spChSegs start we wf (spVarBits gbase)) σ) :
    spTermsVal (spBitTerms gbase 1) σ + spTermsVal (spBitTerms start 1) σ
      = ((Xark.Sha256Spec.chVal We Wf Wg : ℕ) : F) := by
  rw [spTermsVal_bitTerms, spTermsVal_bitTerms]
  simp only [Nat.one_mul]
  exact spCh_sum start gbase we wf We Wf Wg σ hinsE hinsF hinsG hvalE hvalF hvalG hsat

/-- A constant's cast. -/
theorem spCast (c : ℕ) : ((c : ℤ) : F) = ((c : ℕ) : F) := by norm_cast

/-! ## Plug values -/

/-- **A plug's value**: its constant plus its terms, below `r`. -/
theorem spPlug_val (c : ℕ) (l : List (ℤ × ℕ)) (σ : ℕ → F)
    (h : c + (spTermsVal l σ).val < Xark.r) :
    ((ZLC.toF (⟨(c : ℤ), l⟩ : ZLC)).eval σ).val = c + (spTermsVal l σ).val := by
  have h1 : (ZLC.toF (⟨(c : ℤ), l⟩ : ZLC)).eval σ
      = (((c : ℕ) : F) + ((spTermsVal l σ).val : F)) := by
    rw [spPlug_eval]
    congr 1
    exact (ZMod.natCast_zmod_val (spTermsVal l σ)).symm
  have h2 : (((c : ℕ) : F) + ((spTermsVal l σ).val : F))
      = (((c + (spTermsVal l σ).val : ℕ)) : F) := by
    rw [Nat.cast_add (R := F) c (spTermsVal l σ).val]
  rw [h1, h2, ZMod.val_natCast Xark.r, Nat.mod_eq_of_lt h]

/-- The `e'` plug's value in round 0: the constant plus `W[0]`'s four padded bytes. -/
theorem spR0E_plug (σ : ℕ → F) :
    (ZLC.toF (⟨(spR0EConst : ℤ), (wPlugLC 0).terms⟩ : ZLC)).eval σ
      = ((spR0EConst : ℕ) : F) + ((xW σ 0 : ℕ) : F) := by
  have hc : (wPlugLC 0).const = 0 := by decide
  have hx : ((xW σ 0 : ℕ) : F) = (ZLC.toF (wPlugLC 0)).eval σ :=
    ZMod.natCast_zmod_val _
  rw [spPlug_eval, hx, zlc_eval_eq, hc]
  simp only [Int.cast_zero, zero_add, spTermsVal]

/-- The `a'` plug's value in round 0: the constant plus `e'₀`'s bits. -/
theorem spR0A_plug (σ : ℕ → F) :
    (ZLC.toF (⟨(spR0AConst : ℤ), spBitTerms (eBaseOf 0) 1⟩ : ZLC)).eval σ
      = ((spR0AConst : ℕ) : F) + ((Src.val (.var (eBaseOf 0)) σ : ℕ) : F) := by
  rw [spPlug_eval, spVar_terms_cast]

/-! ## The reduce calls' output bits -/

/-- **A satisfied `reduce::<N>` call's output bits are bits.** -/
theorem spReduce_bits {T : Template} (pl : ZLC) (b N : ℕ) (σ : ℕ → F)
    (hins : T.inputs = [LC.var (.plug 0)]) (houts : T.outputs = Xark.Reduce.modelOutputs)
    (hspec : Xark.Reduce.SpecAt N (T.ins ((⟨T, [pl], b⟩ : Call).lift σ))
      (T.outs ((⟨T, [pl], b⟩ : Call).lift σ))) :
    ∀ i < 32, IsBit (σ (b + i)) := by
  have hbits := Xark.Reduce.spec_isBit hspec
  have hout : (⟨T, [pl], b⟩ : Call).t.outs ((⟨T, [pl], b⟩ : Call).lift σ)
      = (List.range 32).map (fun i => σ (b + i)) := by
    rw [Call.outs, houts, Xark.Reduce.modelOutputs, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    rw [Xark.R1cs.LC.eval_bind]
    simp [Call.env, LC.eval, LC.var]
  rw [hout] at hbits
  intro i hi
  exact hbits _ (List.mem_map_of_mem (List.mem_range.mpr hi))


/-! ## The special rounds' semantics -/

/-- Round 0's `e'` plug constant. -/
theorem spR0EConst_eq : spR0EConst = 6858203810 := by decide

/-- Round 0's `a'` plug constant. -/
theorem spR0AConst_eq : spR0AConst = 5960148395 := by decide

/-- `H0`'s `d`-lane word, which round 0's `a'` sum subtracts. -/
theorem spIvWord3 : ivWord 3 = 2773480762 := by decide

/-- `Σ₀` of the IV's `a` lane. -/
theorem spR0Sig0 : Xark.Sha256Spec.bigSigma0Val (ivWord 0) = 3458249854 := by decide

/-- `Maj` of the IV's `a`, `b`, `c` lanes. -/
theorem spR0Maj : Xark.Sha256Spec.majVal (ivWord 0) (ivWord 1) (ivWord 2) = 980412007 := by decide

/-- **Round 0.** Both reductions' sums are constants plus `W[0]`'s bytes, so the two new
words are given by `% 2³²` integer formulas, and their bits are bits. -/
theorem round0_sem (σ : ℕ → F) (h : Sat round0Segs σ) (hW : xW σ 0 < 2 ^ 32) :
    (Src.val (.var (eBaseOf 0)) σ
        = (Xark.Sha256Spec.K 0 + Xark.Sha256Spec.bigSigma1Val (ivWord 4)
            + Xark.Sha256Spec.chVal (ivWord 4) (ivWord 5) (ivWord 6) + ivWord 7 + ivWord 3
            + xW σ 0) % 2 ^ 32) ∧
    (Src.val (.var (aBaseOf 0)) σ
        = (Src.val (.var (eBaseOf 0)) σ + 2 ^ 32 - ivWord 3
            + Xark.Sha256Spec.bigSigma0Val (ivWord 0)
            + Xark.Sha256Spec.majVal (ivWord 0) (ivWord 1) (ivWord 2)) % 2 ^ 32) ∧
    (∀ i < 32, IsBit (σ (eBaseOf 0 + i))) ∧
    (∀ i < 32, IsBit (σ (aBaseOf 0 + i))) := by
  have hc1 : (Seg.call ⟨Xark.Templates.Reduce35.template,
      [⟨(spR0EConst : ℤ), (wPlugLC 0).terms⟩], eBaseOf 0⟩) ∈ round0Segs := by
    simp [round0Segs]
  have hc2 : (Seg.call ⟨Xark.Templates.Reduce34.template,
      [⟨(spR0AConst : ℤ), spBitTerms (eBaseOf 0) 1⟩], aBaseOf 0⟩) ∈ round0Segs := by
    simp [round0Segs]
  have hs1 : Xark.Templates.Reduce35.template.Sat
      ((⟨Xark.Templates.Reduce35.template, [⟨(spR0EConst : ℤ), (wPlugLC 0).terms⟩],
        eBaseOf 0⟩ : Call).lift σ) :=
    Call.sat_rows (sat_seg hc1 h)
  have hs2 : Xark.Templates.Reduce34.template.Sat
      ((⟨Xark.Templates.Reduce34.template, [⟨(spR0AConst : ℤ), spBitTerms (eBaseOf 0) 1⟩],
        aBaseOf 0⟩ : Call).lift σ) :=
    Call.sat_rows (sat_seg hc2 h)
  have hE := spReduce35_out _ _ σ hs1
  have hA := spReduce34_out _ _ σ hs2
  have hbitsE : ∀ i < 32, IsBit (σ (eBaseOf 0 + i)) :=
    spReduce_bits _ _ _ σ Xark.Templates.Reduce35.inputs_eq
      Xark.Templates.Reduce35.outputs_eq (Xark.Templates.Reduce35.soundness _ hs1)
  have hbitsA : ∀ i < 32, IsBit (σ (aBaseOf 0 + i)) :=
    spReduce_bits _ _ _ σ Xark.Templates.Reduce34.inputs_eq
      Xark.Templates.Reduce34.outputs_eq (Xark.Templates.Reduce34.soundness _ hs2)
  have hElt : Src.val (.var (eBaseOf 0)) σ < 2 ^ 32 :=
    spSrc_val_lt _ σ hbitsE
  have hEterms : (spTermsVal (wPlugLC 0).terms σ).val = xW σ 0 := by
    have hc0 : (wPlugLC 0).const = 0 := by decide
    show (spTermsVal (wPlugLC 0).terms σ).val = ((ZLC.toF (wPlugLC 0)).eval σ).val
    rw [zlc_eval_eq, hc0]
    simp only [Int.cast_zero, zero_add, spTermsVal]
  have hEval : ((ZLC.toF (⟨(spR0EConst : ℤ), (wPlugLC 0).terms⟩ : ZLC)).eval σ).val
      = spR0EConst + xW σ 0 := by
    rw [spPlug_val spR0EConst _ σ (by
      rw [spR0EConst_eq]
      have hr : (2 : ℕ) ^ 34 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
      omega), hEterms]
  have hEword : Src.val (.var (eBaseOf 0)) σ
      = (Xark.Sha256Spec.K 0 + Xark.Sha256Spec.bigSigma1Val (ivWord 4)
          + Xark.Sha256Spec.chVal (ivWord 4) (ivWord 5) (ivWord 6) + ivWord 7 + ivWord 3
          + xW σ 0) % 2 ^ 32 := by
    rw [spSrc_val_var, hE, hEval, spR0EConst_eq]
    rw [show Xark.Sha256Spec.K 0 = 1116352408 from by decide,
      show Xark.Sha256Spec.bigSigma1Val (ivWord 4) = 898049835 from by decide,
      show Xark.Sha256Spec.chVal (ivWord 4) (ivWord 5) (ivWord 6) = 528861580 from by decide,
      show ivWord 7 = 1541459225 from by decide, spIvWord3]
  have hAterms : (spTermsVal (spBitTerms (eBaseOf 0) 1) σ).val
      = Src.val (.var (eBaseOf 0)) σ := by
    rw [spVar_terms_cast, ZMod.val_natCast Xark.r, Nat.mod_eq_of_lt]
    have hr : (2 : ℕ) ^ 32 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
    omega
  have hAval : ((ZLC.toF (⟨(spR0AConst : ℤ), spBitTerms (eBaseOf 0) 1⟩ : ZLC)).eval σ).val
      = spR0AConst + Src.val (.var (eBaseOf 0)) σ := by
    rw [spPlug_val spR0AConst _ σ (by
      rw [spR0AConst_eq]
      have hr : (2 : ℕ) ^ 34 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
      omega), hAterms]
  have hAword : Src.val (.var (aBaseOf 0)) σ
      = (Src.val (.var (eBaseOf 0)) σ + 2 ^ 32 - ivWord 3
          + Xark.Sha256Spec.bigSigma0Val (ivWord 0)
          + Xark.Sha256Spec.majVal (ivWord 0) (ivWord 1) (ivWord 2)) % 2 ^ 32 := by
    rw [spSrc_val_var]
    rw [hA]
    rw [hAval]
    rw [spR0AConst_eq, spIvWord3, spR0Sig0, spR0Maj]
    omega
  exact ⟨hEword, hAword, hbitsE, hbitsA⟩



/-! ## The digest's words -/

/-- **The feed-forward's digest words.** Lane `w`'s `reduce` outputs `H0[w] + v` mod `2³²`,
where `v` is the state word its plug carries: `T1 + T2` (lane 0), `a'₆₂`, `a'₆₁`,
`a'₆₀` (lanes 1–3), `d + T1` with `d = a'₅₉` (lane 4), `e'₆₂`, `e'₆₁`, `e'₆₀` (lanes
5–7) — the eight working variables `Xark.Sha256Spec.rounds` ends with. The plug-value
hypothesis is what the round slices discharge. -/
theorem digest_sem (w : ℕ) (hw : w < 8) (σ : ℕ → F) (v : ℕ) (h : Sat finSegs σ)
    (hplug : (ZLC.toF (spFinPlug w)).eval σ = ((ivWord w + v : ℕ) : F))
    (hv : ivWord w + v < Xark.r) :
    Src.val (.var (xDigestBase w)) σ = Xark.Sha256Spec.add32n (ivWord w) v := by
  have hsat : (spFinCall w).t.Sat ((spFinCall w).lift σ) :=
    spCall_sat (f := spFinCall) h hw
  have hval : ((ZLC.toF (spFinPlug w)).eval σ).val = ivWord w + v := by
    rw [hplug, ZMod.val_natCast Xark.r, Nat.mod_eq_of_lt hv]
  rw [spSrc_val_var]
  by_cases hc : w = 0 ∨ w = 4
  · have htpl : (spFinCall w).t = Xark.Templates.Reduce36.template := by
      simp [spFinCall, hc]
    rw [htpl] at hsat
    rw [spReduce36_out (spFinPlug w) (xDigestBase w) σ hsat, hval]
    rfl
  · have htpl : (spFinCall w).t = Xark.Templates.Reduce33.template := by
      simp [spFinCall, hc]
    rw [htpl] at hsat
    rw [spReduce33_out (spFinPlug w) (xDigestBase w) σ hsat, hval]
    rfl


/-! ## The models against the export

The checks are `decide +kernel` over windows of the 11,254-segment export: each forces the
6.6 MB circuit literal, so they live in `SpecialChecks.lean` to keep this file's
elaboration cheap (the split is the one `ScheduleChecks.lean` made for the 46 schedule
steps). -/

end Xark.Circuits.Rsa2048Sha256Proof
