/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Sha256Proof.Special

set_option linter.style.header false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-!
# The special rounds' semantics: rounds 1, 62, 63 and the raw schedule words

`Special.lean` models rounds 0, 1, 62, 63, the raw schedule words `W[62]`/`W[63]` and the
feed-forward, and proves `round0_sem` and `digest_sem`. This file proves the remaining
semantics from the models and the `sp*` toolkit:

* `w62Raw_sem`/`w63Raw_sem`: the raw `W[62]`/`W[63]` sums are the schedule recurrence's
  `σ₁(W[t−2]) + W[t−7] + σ₀(W[t−15]) + W[t−16]` (`t = 62, 63`), unreduced;
* `round62_sem`: round 62's two reductions produce SHA-256's `e'` and `a'` (the `e'` one a
  `reduce::<36>`, whose plug also carries the raw `W[62]`);
* `round63_sem`: round 63's raw `T1`/`T2` sums, the shapes `Xark.Sha256Spec.round` reads;
* `round1_sem`: round 1's two reductions, with the constant-folded `Ch` (`f`, `g` are IV
  words, so `Ch(e, f, g)` is linear in `e`'s bits).
-/

namespace Xark.Circuits.Rsa2048Sha256Proof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Circuits.Rsa2048 (leNat)
open Xark.Templates.Add32 (IsBit)

/-! ## The `σ` runs as a parameterized gadget list

`Special.spSmallSigma1Segs`/`spSmallSigma0Segs` are the raw schedule runs' models; both are
the same `xor3` run with rotations `r1, r2` and shift `sh`, so the semantics is proved once.
-/

/-- A `σ`-style run: 32 `xor3` calls whose three inputs are the operand word's bits at
`i + r1`, `i + r2` and `i + sh` (the shifted one is the constant `0` past bit `31`). -/
def spSigmaSegs (start : ℕ) (w : ℕ → ZLC) (r1 r2 sh : ℕ) : List Seg :=
  (List.range 32).map fun i =>
    .call ⟨Xark.Templates.Xor3.template,
      [w ((i + r1) % 32), w ((i + r2) % 32),
        if i + sh < 32 then w (i + sh) else ⟨0, []⟩], start + 2 * i⟩

theorem spSmallSigma1Segs_eq (start : ℕ) (w : ℕ → ZLC) :
    spSmallSigma1Segs start w = spSigmaSegs start w 17 19 10 := rfl

theorem spSmallSigma0Segs_eq (start : ℕ) (w : ℕ → ZLC) :
    spSmallSigma0Segs start w = spSigmaSegs start w 7 18 3 := rfl

/-- A satisfied `σ` run's `i`-th output bit is the parity of its three inputs, i.e.
`xsigmaBit`. -/
theorem spSigmaRun_bit (start : ℕ) (w : ℕ → ZLC) (r1 r2 sh : ℕ) (σ : ℕ → F)
    (hins : ∀ i < 32, IsBit ((w i).toF.eval σ))
    (hsat : Sat (spSigmaSegs start w r1 r2 sh) σ) {i : ℕ} (hi : i < 32) :
    (σ (start + 2 * i)).val = xsigmaBit w r1 r2 sh σ i := by
  have hcall : Xark.Templates.Xor3.template.Sat
      ((⟨Xark.Templates.Xor3.template,
        [w ((i + r1) % 32), w ((i + r2) % 32),
          if i + sh < 32 then w (i + sh) else (⟨0, []⟩ : ZLC)],
        start + 2 * i⟩ : Call).lift σ) :=
    spCall_sat (f := fun j => ⟨Xark.Templates.Xor3.template,
      [w ((j + r1) % 32), w ((j + r2) % 32),
        if j + sh < 32 then w (j + sh) else (⟨0, []⟩ : ZLC)], start + 2 * j⟩) hsat hi
  have hins3 : IsBit (((if i + sh < 32 then w (i + sh) else (⟨0, []⟩ : ZLC)).toF).eval σ) := by
    by_cases hs : i + sh < 32
    · rw [if_pos hs]
      exact hins _ (by omega)
    · rw [if_neg hs]
      have hz : (ZLC.toF (⟨0, []⟩ : ZLC)).eval σ = 0 := by simp [ZLC.toF, LC.eval]
      rw [hz]
      exact Or.inl rfl
  have hspec := spXor3_spec _ _ _ _ σ (hins _ (by omega)) (hins _ (by omega)) hins3 hcall
  rw [hspec]
  simp only [xsigmaBit, xsigmaIns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  congr 1
  omega

/-- A `σ` output bit is below `r` (it is a parity). -/
theorem spXsigmaBit_lt (w : ℕ → ZLC) (r1 r2 sh : ℕ) (σ : ℕ → F) (i : ℕ) :
    xsigmaBit w r1 r2 sh σ i < Xark.r := by
  have h2 : xsigmaBit w r1 r2 sh σ i < 2 := Nat.mod_lt _ (by norm_num)
  have hr : (2 : ℕ) < Xark.r := by
    have h := Xark.Templates.ToBits.two_pow_lt_r' (n := 2) (by norm_num)
    norm_num at h
    omega
  omega

/-- **A `σ₁` run's output terms evaluate to `σ₁` of the operand** (the raw schedule runs'
form: `xsigmaVal_spec` plus `xsigma1Val_run`). -/
theorem spSmallSigma1_terms_cast (start s : ℕ) (hs : 16 ≤ s) (σ : ℕ → F)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ))
    (hsat : Sat (spSmallSigma1Segs start (xwbit s)) σ) :
    spTermsVal (spBitTerms start 2) σ
      = ((Xark.Sha256Spec.sigma1Val (xW σ s) : ℕ) : F) := by
  rw [spTermsVal_bitTerms]
  have hout : ∀ i < 32, (σ (start + 2 * i)).val = xsigmaBit (xwbit s) 17 19 10 σ i := by
    intro i hi
    exact spSigmaRun_bit start (xwbit s) 17 19 10 σ hbit hsat hi
  rw [Finset.sum_congr rfl (fun i hi => by
    have h : σ (start + 2 * i) = ((xsigmaBit (xwbit s) 17 19 10 σ i : ℕ) : F) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (σ (start + 2 * i))]
      rw [hout i (Finset.mem_range.mp hi)]
    rw [h])]
  rw [Xark.Templates.Add32.cast_sum]
  rw [Finset.sum_congr rfl (fun i _ => by
    rw [ZMod.val_natCast_of_lt (spXsigmaBit_lt (xwbit s) 17 19 10 σ i)])]
  rw [xsigma1Val_run s σ (xW_eq_xWbits_of_sched s σ hs hbit) hbit]

/-- **A `σ₀` run's output terms evaluate to `σ₀` of the operand.** -/
theorem spSmallSigma0_terms_cast (start s : ℕ) (hs : 16 ≤ s) (σ : ℕ → F)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ))
    (hsat : Sat (spSmallSigma0Segs start (xwbit s)) σ) :
    spTermsVal (spBitTerms start 2) σ
      = ((Xark.Sha256Spec.sigma0Val (xW σ s) : ℕ) : F) := by
  rw [spTermsVal_bitTerms]
  have hout : ∀ i < 32, (σ (start + 2 * i)).val = xsigmaBit (xwbit s) 7 18 3 σ i := by
    intro i hi
    exact spSigmaRun_bit start (xwbit s) 7 18 3 σ hbit hsat hi
  rw [Finset.sum_congr rfl (fun i hi => by
    have h : σ (start + 2 * i) = ((xsigmaBit (xwbit s) 7 18 3 σ i : ℕ) : F) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (σ (start + 2 * i))]
      rw [hout i (Finset.mem_range.mp hi)]
    rw [h])]
  rw [Xark.Templates.Add32.cast_sum]
  rw [Finset.sum_congr rfl (fun i _ => by
    rw [ZMod.val_natCast_of_lt (spXsigmaBit_lt (xwbit s) 7 18 3 σ i)])]
  rw [xsigma0Val_run s σ (xW_eq_xWbits_of_sched s σ hs hbit) hbit]

/-- A later schedule word's bit terms evaluate to its value (`schedBase` at `s ≥ 16`). -/
theorem spSched_terms_cast (s : ℕ) (hs : 16 ≤ s) (σ : ℕ → F)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ)) :
    spTermsVal (spBitTerms (schedBase s) 1) σ = ((xW σ s : ℕ) : F) := by
  rw [spTermsVal_bitTerms]
  simp only [Nat.one_mul]
  rw [Xark.Templates.Add32.cast_sum]
  rw [← xW_of_sched s σ hs hbit]

/-! ## The raw schedule words `W[62]` and `W[63]`

The schedule keeps the last two words unreduced: `σ₁(W[t−2]) + W[t−7] + σ₀(W[t−15]) +
W[t−16]` enters round 62's `e'` plug and round 63's `T1` as it stands. The values below are
`Chain.xW62raw`/`xW63raw`'s formulas, restated here so this file needs only `Special`. -/

/-- `W[62]`'s unreduced value: `σ₁(W[60]) + W[55] + σ₀(W[47]) + W[46]`. Its body is
`Chain.xW62raw`'s, so the two are definitionally equal. -/
def spW62Val (σ : ℕ → F) : ℕ :=
  Xark.Sha256Spec.sigma1Val (xW σ 60) + xW σ 55
    + Xark.Sha256Spec.sigma0Val (xW σ 47) + xW σ 46

/-- `W[63]`'s unreduced value: `σ₁(W[61]) + W[56] + σ₀(W[48]) + W[47]`. Its body is
`Chain.xW63raw`'s, so the two are definitionally equal. -/
def spW63Val (σ : ℕ → F) : ℕ :=
  Xark.Sha256Spec.sigma1Val (xW σ 61) + xW σ 56
    + Xark.Sha256Spec.sigma0Val (xW σ 48) + xW σ 47

/-- The schedule bases the raw words' term lists use, as `schedBase`. -/
theorem spSchedBase_eq : schedBase 46 = 14384 ∧ schedBase 55 = 16139 ∧
    schedBase 47 = 14579 ∧ schedBase 56 = 16334 := by decide

/-- **The raw `W[62]` sum.** The two `σ` runs are `spSmallSigma1Segs`/`spSmallSigma0Segs`
at `17376`/`17440`, the two addends are the schedule words at `14384`/`16139`, and the
term list's value is the schedule recurrence's `W[62]`, unreduced. -/
theorem w62Raw_sem (σ : ℕ → F) (h : Sat wrawSegs σ)
    (hbit60 : ∀ i < 32, IsBit ((xwbit 60 i).toF.eval σ))
    (hbit47 : ∀ i < 32, IsBit ((xwbit 47 i).toF.eval σ))
    (hbit55 : ∀ i < 32, IsBit ((xwbit 55 i).toF.eval σ))
    (hbit46 : ∀ i < 32, IsBit ((xwbit 46 i).toF.eval σ)) :
    spTermsVal spW62RawTerms σ = ((spW62Val σ : ℕ) : F) := by
  have h1 : Sat (spSmallSigma1Segs 17376 (xwbit 60)) σ :=
    sat_append_left (sat_append_left (sat_append_left h))
  have h2 : Sat (spSmallSigma0Segs 17440 (xwbit 47)) σ :=
    sat_append_right (sat_append_left (sat_append_left h))
  have hv60 := spSmallSigma1_terms_cast 17376 60 (by norm_num) σ hbit60 h1
  have hv47 := spSmallSigma0_terms_cast 17440 47 (by norm_num) σ hbit47 h2
  have hv55 := spSched_terms_cast 55 (by norm_num) σ hbit55
  have hv46 := spSched_terms_cast 46 (by norm_num) σ hbit46
  obtain ⟨hb46, hb55, -, -⟩ := spSchedBase_eq
  rw [spW62RawTerms, ← hb46, ← hb55]
  simp only [spTermsVal_append]
  rw [hv46, hv55, hv60, hv47, spW62Val]
  push_cast
  ring

/-- **The raw `W[63]` sum**, the same shape one step later. -/
theorem w63Raw_sem (σ : ℕ → F) (h : Sat wrawSegs σ)
    (hbit61 : ∀ i < 32, IsBit ((xwbit 61 i).toF.eval σ))
    (hbit48 : ∀ i < 32, IsBit ((xwbit 48 i).toF.eval σ))
    (hbit56 : ∀ i < 32, IsBit ((xwbit 56 i).toF.eval σ))
    (hbit47 : ∀ i < 32, IsBit ((xwbit 47 i).toF.eval σ)) :
    spTermsVal spW63RawTerms σ = ((spW63Val σ : ℕ) : F) := by
  have h3 : Sat (spSmallSigma1Segs 17504 (xwbit 61)) σ :=
    sat_append_right (sat_append_left h)
  have h4 : Sat (spSmallSigma0Segs 17568 (xwbit 48)) σ :=
    sat_append_right h
  have hv61 := spSmallSigma1_terms_cast 17504 61 (by norm_num) σ hbit61 h3
  have hv48 := spSmallSigma0_terms_cast 17568 48 (by norm_num) σ hbit48 h4
  have hv56 := spSched_terms_cast 56 (by norm_num) σ hbit56
  have hv47 := spSched_terms_cast 47 (by norm_num) σ hbit47
  obtain ⟨-, -, hb47, hb56⟩ := spSchedBase_eq
  rw [spW63RawTerms, ← hb47, ← hb56]
  simp only [spTermsVal_append]
  rw [hv47, hv56, hv61, hv48, spW63Val]
  push_cast
  ring

/-! ## Round 62

Round 62 is a regular round except that `W[62]` is the raw schedule sum: its `e'` reduce is
a `reduce::<36>` whose plug carries the raw word. -/

/-- The round constant is below `2³²`. -/
theorem spKList_lt : ∀ x ∈ Xark.Sha256Spec.KList, x < 2 ^ 32 := by decide

theorem spK_lt (t : ℕ) : Xark.Sha256Spec.K t < 2 ^ 32 := by
  rw [Xark.Sha256Spec.K, List.getD_eq_getElem?_getD]
  cases h : Xark.Sha256Spec.KList[t]? with
  | none => simp
  | some x =>
    have hx : x < 2 ^ 32 := spKList_lt x (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    exact hx

/-- A word source's bits as `spVarBits` inputs (`IsBit`). -/
theorem spVarBits_isBit (b : ℕ) (σ : ℕ → F)
    (h : ∀ i < 32, IsBit (σ (b + i))) :
    ∀ i < 32, IsBit ((spVarBits b i).toF.eval σ) := by
  intro i hi
  simpa [spVarBits, ZLC.toF, LC.eval] using h i hi

/-- A word source's bit, read in `ℕ` (`0/1`). -/
theorem spSrc_bit_val_eq (s : Src) (σ : ℕ → F)
    (h : ∀ i < 32, IsBit (s.bit σ i)) {i : ℕ} (hi : i < 32) :
    (s.bit σ i).val = if (Src.val s σ).testBit i then 1 else 0 := by
  have hF := spSrc_bit_eq s σ h hi
  have hv := congrArg ZMod.val hF
  rw [show ZMod.val (if (Src.val s σ).testBit i then (1 : F) else 0)
      = if (Src.val s σ).testBit i then 1 else 0 by
    split <;> simp [spOne_val]] at hv
  exact hv

/-- A word source's bits as `spVarBits` values. -/
theorem spVarBits_val (b : ℕ) (σ : ℕ → F)
    (h : ∀ i < 32, IsBit (σ (b + i))) (i : ℕ) (hi : i < 32) :
    ((spVarBits b i).toF.eval σ).val
      = if (Src.val (.var b) σ).testBit i then 1 else 0 := by
  have h1 : (ZLC.toF (spVarBits b i)).eval σ = σ (b + i) := by
    simp [spVarBits, ZLC.toF, LC.eval]
  rw [h1]
  exact spSrc_bit_val_eq (.var b) σ h hi

/-- A variable word's bits, as the `spVarBits` value hypothesis. -/
theorem spVarBits_eq (b : ℕ) (σ : ℕ → F) (h : ∀ i < 32, IsBit (σ (b + i)))
    (i : ℕ) (hi : i < 32) :
    σ (b + i) = if (Src.val (.var b) σ).testBit i then 1 else 0 :=
  spSrc_bit_eq (.var b) σ h hi

set_option maxHeartbeats 400000 in
/-- **Round 62.** From the round's segments and the eight working words' bits, the two
reductions give SHA-256's `e'` and `a'`: the `e'` sum is `d + h + Σ₁(e) + Ch(e,f,g) +
K[62] + W[62]raw` reduced by `reduce::<36>`, the `a'` sum is `e' + 2³² − d + Σ₀(a) +
Maj(a,b,c)`. -/
theorem round62_sem (W : ℕ) (σ : ℕ → F) (h : Sat round62Segs σ)
    (hE61 : ∀ i < 32, IsBit (σ (eBaseOf 61 + i)))
    (hE60 : ∀ i < 32, IsBit (σ (eBaseOf 60 + i)))
    (hE59 : ∀ i < 32, IsBit (σ (eBaseOf 59 + i)))
    (hE58 : ∀ i < 32, IsBit (σ (eBaseOf 58 + i)))
    (hA61 : ∀ i < 32, IsBit (σ (aBaseOf 61 + i)))
    (hA60 : ∀ i < 32, IsBit (σ (aBaseOf 60 + i)))
    (hA59 : ∀ i < 32, IsBit (σ (aBaseOf 59 + i)))
    (hA58 : ∀ i < 32, IsBit (σ (aBaseOf 58 + i)))
    (hW : spTermsVal spW62RawTerms σ = ((W : ℕ) : F)) (hWlt : W < 2 ^ 34) :
    (Src.val (.var spE62Base) σ
        = (Src.val (.var (aBaseOf 58)) σ + Src.val (.var (eBaseOf 58)) σ
            + Xark.Sha256Spec.bigSigma1Val (Src.val (.var (eBaseOf 61)) σ)
            + Xark.Sha256Spec.chVal (Src.val (.var (eBaseOf 61)) σ)
                (Src.val (.var (eBaseOf 60)) σ) (Src.val (.var (eBaseOf 59)) σ)
            + Xark.Sha256Spec.K 62 + W) % 2 ^ 32) ∧
      (Src.val (.var spA62Base) σ
        = (Src.val (.var spE62Base) σ + 2 ^ 32 - Src.val (.var (aBaseOf 58)) σ
            + Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 61)) σ)
            + Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 61)) σ)
                (Src.val (.var (aBaseOf 60)) σ) (Src.val (.var (aBaseOf 59)) σ)) % 2 ^ 32) ∧
      (∀ i < 32, IsBit (σ (spE62Base + i))) ∧
      (∀ i < 32, IsBit (σ (spA62Base + i))) := by
  -- abbreviate the eight working words so no tactic unfolds a 32-term sum
  set Dd : ℕ := Src.val (.var (aBaseOf 58)) σ with hDd
  set Dh : ℕ := Src.val (.var (eBaseOf 58)) σ with hDh
  set Dg : ℕ := Src.val (.var (eBaseOf 59)) σ with hDg
  set Se : ℕ := Src.val (.var (eBaseOf 61)) σ with hSe
  set Sf : ℕ := Src.val (.var (eBaseOf 60)) σ with hSf
  set Sa : ℕ := Src.val (.var (aBaseOf 61)) σ with hSa
  set Sb : ℕ := Src.val (.var (aBaseOf 60)) σ with hSb
  set Sc : ℕ := Src.val (.var (aBaseOf 59)) σ with hSc
  set De : ℕ := Src.val (.var spE62Base) σ with hDe
  set Da : ℕ := Src.val (.var spA62Base) σ with hDa
  have hDdle : Dd ≤ 2 ^ 32 := by
    rw [hDd]; exact le_of_lt (spSrc_val_lt _ σ hA58)
  -- split the gadget runs
  have hsat1 : Sat (spSigma1Segs spR62Vb (spVarBits (eBaseOf 61))) σ :=
    sat_append_left (sat_append_left (sat_append_left (sat_append_left h)))
  have hsat2 : Sat (spChSegs (spR62Vb + 64) (spVarBits (eBaseOf 61))
      (spVarBits (eBaseOf 60)) (spVarBits (eBaseOf 59))) σ :=
    sat_append_right (sat_append_left (sat_append_left (sat_append_left h)))
  have hsat3 : Sat (spSigma0Segs (spR62Vb + 96) (spVarBits (aBaseOf 61))) σ :=
    sat_append_right (sat_append_left (sat_append_left h))
  have hsat4 : Sat (spMajSegs (spR62Vb + 160) (spVarBits (aBaseOf 61))
      (spVarBits (aBaseOf 60)) (spVarBits (aBaseOf 59))) σ :=
    sat_append_right (sat_append_left h)
  -- the gadget runs' values, in abbreviated form
  have hinsE61 := spVarBits_isBit (eBaseOf 61) σ hE61
  have hinsE60 := spVarBits_isBit (eBaseOf 60) σ hE60
  have hinsA61 := spVarBits_isBit (aBaseOf 61) σ hA61
  have hinsA60 := spVarBits_isBit (aBaseOf 60) σ hA60
  have hinsA59 := spVarBits_isBit (aBaseOf 59) σ hA59
  have hvalE61 : ∀ i < 32, ((spVarBits (eBaseOf 61) i).toF.eval σ).val
      = if Se.testBit i then 1 else 0 := by
    intro i hi
    rw [spVarBits_val (eBaseOf 61) σ hE61 i hi, hSe]
  have hvalE60 : ∀ i < 32, ((spVarBits (eBaseOf 60) i).toF.eval σ).val
      = if Sf.testBit i then 1 else 0 := by
    intro i hi
    rw [spVarBits_val (eBaseOf 60) σ hE60 i hi, hSf]
  have hvalA61 : ∀ i < 32, ((spVarBits (aBaseOf 61) i).toF.eval σ).val
      = if Sa.testBit i then 1 else 0 := by
    intro i hi
    rw [spVarBits_val (aBaseOf 61) σ hA61 i hi, hSa]
  have hvalA60 : ∀ i < 32, ((spVarBits (aBaseOf 60) i).toF.eval σ).val
      = if Sb.testBit i then 1 else 0 := by
    intro i hi
    rw [spVarBits_val (aBaseOf 60) σ hA60 i hi, hSb]
  have hvalA59 : ∀ i < 32, ((spVarBits (aBaseOf 59) i).toF.eval σ).val
      = if Sc.testBit i then 1 else 0 := by
    intro i hi
    rw [spVarBits_val (aBaseOf 59) σ hA59 i hi, hSc]
  have hvalG : ∀ i < 32, (σ (eBaseOf 59 + i)).val = if Dg.testBit i then 1 else 0 := by
    intro i hi
    rw [show (σ (eBaseOf 59 + i)).val
        = if (Src.val (.var (eBaseOf 59)) σ).testBit i then 1 else 0 from
      spSrc_bit_val_eq (.var (eBaseOf 59)) σ hE59 hi, hDg]
  have hS1 : spTermsVal (spBitTerms spR62Vb 2) σ
      = ((Xark.Sha256Spec.bigSigma1Val Se : ℕ) : F) :=
    spSigma1_terms_cast spR62Vb (spVarBits (eBaseOf 61)) Se σ hinsE61 hvalE61 hsat1
  have hCh : spTermsVal (spBitTerms (eBaseOf 59) 1) σ
        + spTermsVal (spBitTerms (spR62Vb + 64) 1) σ
      = ((Xark.Sha256Spec.chVal Se Sf Dg : ℕ) : F) :=
    spCh_terms_cast (spR62Vb + 64) (eBaseOf 59) (spVarBits (eBaseOf 61))
      (spVarBits (eBaseOf 60)) Se Sf Dg σ hinsE61 hinsE60 hE59 hvalE61 hvalE60
      hvalG hsat2
  have hS0 : spTermsVal (spBitTerms (spR62Vb + 96) 2) σ
      = ((Xark.Sha256Spec.bigSigma0Val Sa : ℕ) : F) :=
    spSigma0_terms_cast (spR62Vb + 96) (spVarBits (aBaseOf 61)) Sa σ hinsA61 hvalA61 hsat3
  have hM : spTermsVal (spBitTerms (spR62Vb + 160) 2) σ
      = ((Xark.Sha256Spec.majVal Sa Sb Sc : ℕ) : F) :=
    spMaj_terms_cast (spR62Vb + 160) (spVarBits (aBaseOf 61)) (spVarBits (aBaseOf 60))
      (spVarBits (aBaseOf 59)) Sa Sb Sc σ hinsA61 hinsA60 hinsA59 hvalA61 hvalA60
      hvalA59 hsat4
  -- the working words' own term lists
  have hh : spTermsVal (spBitTerms (eBaseOf 58) 1) σ = ((Dh : ℕ) : F) := by
    rw [hDh]; exact spVar_terms_cast _ σ
  have hd : spTermsVal (spBitTerms (aBaseOf 58) 1) σ = ((Dd : ℕ) : F) := by
    rw [hDd]; exact spVar_terms_cast _ σ
  have he62 : spTermsVal (spBitTerms spE62Base 1) σ = ((De : ℕ) : F) := by
    rw [hDe]; exact spVar_terms_cast _ σ
  -- the two reductions' calls
  have hsE : Xark.Templates.Reduce36.template.Sat
      ((⟨Xark.Templates.Reduce36.template, [spR62EPlug], spE62Base⟩ : Call).lift σ) :=
    sat_call (C := round62Segs) (c := ⟨Xark.Templates.Reduce36.template, [spR62EPlug],
      spE62Base⟩) (by simp [round62Segs]) h
  have hsA : Xark.Templates.Reduce34.template.Sat
      ((⟨Xark.Templates.Reduce34.template, [spR62APlug], spA62Base⟩ : Call).lift σ) :=
    sat_call (C := round62Segs) (c := ⟨Xark.Templates.Reduce34.template, [spR62APlug],
      spA62Base⟩) (by simp [round62Segs]) h
  -- the `e'` plug's value
  have hplugE : (ZLC.toF spR62EPlug).eval σ
      = (((Xark.Sha256Spec.K 62 + Dd + Dh + Xark.Sha256Spec.bigSigma1Val Se
            + Xark.Sha256Spec.chVal Se Sf Dg + W : ℕ)) : F) := by
    rw [spR62EPlug, spPlug_eval, spTermsVal_normTerms]
    simp only [spTermsVal_append]
    rw [hh, hd, hS1, hW]
    push_cast
    linear_combination hCh
  have hNElt : Xark.Sha256Spec.K 62 + Dd + Dh + Xark.Sha256Spec.bigSigma1Val Se
      + Xark.Sha256Spec.chVal Se Sf Dg + W < Xark.r := by
    have h1 : Dd < 2 ^ 32 := by rw [hDd]; exact spSrc_val_lt _ σ hA58
    have h2 : Dh < 2 ^ 32 := by rw [hDh]; exact spSrc_val_lt _ σ hE58
    have h3 : Xark.Sha256Spec.bigSigma1Val Se < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
    have h4 : Xark.Sha256Spec.chVal Se Sf Dg < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
    have h5 := spK_lt 62
    have hr : (2 : ℕ) ^ 36 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
    omega
  have hE := spReduce36_out spR62EPlug spE62Base σ hsE
  have hEval : ((ZLC.toF spR62EPlug).eval σ).val
      = Xark.Sha256Spec.K 62 + Dd + Dh + Xark.Sha256Spec.bigSigma1Val Se
        + Xark.Sha256Spec.chVal Se Sf Dg + W := by
    rw [hplugE, ZMod.val_natCast_of_lt hNElt]
  -- the `a'` plug's value
  have hplugA : (ZLC.toF spR62APlug).eval σ
      = ((((2 ^ 32 - Dd) + De + Xark.Sha256Spec.bigSigma0Val Sa
            + Xark.Sha256Spec.majVal Sa Sb Sc : ℕ)) : F) := by
    rw [spR62APlug, spPlug_eval, spTermsVal_normTerms]
    simp only [spTermsVal_append, spTermsVal_neg]
    rw [hd, hS0, hM, he62]
    rw [show ((((2 ^ 32 - Dd) + De + Xark.Sha256Spec.bigSigma0Val Sa
            + Xark.Sha256Spec.majVal Sa Sb Sc) : ℕ) : F)
        = (4294967296 : F) - (Dd : F) + (Xark.Sha256Spec.bigSigma0Val Sa : F)
          + (Xark.Sha256Spec.majVal Sa Sb Sc : F) + (De : F) from by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub hDdle]
      push_cast
      ring]
    ring
  have hNAelt : (2 ^ 32 - Dd) + De + Xark.Sha256Spec.bigSigma0Val Sa
      + Xark.Sha256Spec.majVal Sa Sb Sc < Xark.r := by
    have h1 : De < 2 ^ 32 := by
      rw [hDe]
      exact spSrc_val_lt _ σ
        (spReduce_bits spR62EPlug spE62Base 36 σ Xark.Templates.Reduce36.inputs_eq
          Xark.Templates.Reduce36.outputs_eq (Xark.Templates.Reduce36.soundness _ hsE))
    have h2 : Xark.Sha256Spec.bigSigma0Val Sa < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
    have h3 : Xark.Sha256Spec.majVal Sa Sb Sc < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
    have hr : (2 : ℕ) ^ 34 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
    omega
  have hA := spReduce34_out spR62APlug spA62Base σ hsA
  have hAval : ((ZLC.toF spR62APlug).eval σ).val
      = (2 ^ 32 - Dd) + De + Xark.Sha256Spec.bigSigma0Val Sa
        + Xark.Sha256Spec.majVal Sa Sb Sc := by
    rw [hplugA, ZMod.val_natCast_of_lt hNAelt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hDe]
    conv_lhs => rw [spSrc_val_var]
    rw [hE, hEval]
    rw [show Xark.Sha256Spec.K 62 + Dd + Dh + Xark.Sha256Spec.bigSigma1Val Se
          + Xark.Sha256Spec.chVal Se Sf Dg + W
        = Dd + Dh + Xark.Sha256Spec.bigSigma1Val Se
          + Xark.Sha256Spec.chVal Se Sf Dg + Xark.Sha256Spec.K 62 + W from by omega]
  · rw [hDa]
    conv_lhs => rw [spSrc_val_var]
    rw [hA, hAval]
    rw [show (2 ^ 32 - Dd) + De + Xark.Sha256Spec.bigSigma0Val Sa
          + Xark.Sha256Spec.majVal Sa Sb Sc
        = De + 2 ^ 32 - Dd + Xark.Sha256Spec.bigSigma0Val Sa
          + Xark.Sha256Spec.majVal Sa Sb Sc from by omega]
  · intro i hi
    exact spReduce_bits spR62EPlug spE62Base 36 σ Xark.Templates.Reduce36.inputs_eq
      Xark.Templates.Reduce36.outputs_eq (Xark.Templates.Reduce36.soundness _ hsE) i hi
  · intro i hi
    exact spReduce_bits spR62APlug spA62Base 34 σ Xark.Templates.Reduce34.inputs_eq
      Xark.Templates.Reduce34.outputs_eq (Xark.Templates.Reduce34.soundness _ hsA) i hi


/-! ## Round 63

Round 63 has no reductions: its `T1` and `T2` stay raw sums, and the feed-forward's lane 0
reads `T1 + T2` and lane 4 reads `d + T1` (`Special.spFinPlug`). -/

/-- `W[62]`'s raw value is below `2³⁴`: four `2³²`-bounded addends. -/
theorem spW62Val_lt (σ : ℕ → F) (h55 : xW σ 55 < 2 ^ 32) (h46 : xW σ 46 < 2 ^ 32) :
    spW62Val σ < 2 ^ 34 := by
  unfold spW62Val
  have h1 : Xark.Sha256Spec.sigma1Val (xW σ 60) < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
  have h2 : Xark.Sha256Spec.sigma0Val (xW σ 47) < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
  omega

/-- `W[63]`'s raw value is below `2³⁴`. -/
theorem spW63Val_lt (σ : ℕ → F) (h56 : xW σ 56 < 2 ^ 32) (h47 : xW σ 47 < 2 ^ 32) :
    spW63Val σ < 2 ^ 34 := by
  unfold spW63Val
  have h1 : Xark.Sha256Spec.sigma1Val (xW σ 61) < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
  have h2 : Xark.Sha256Spec.sigma0Val (xW σ 48) < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
  omega

/-- Round 63's `T1` without its constant: `h + Σ₁(e) + Ch(e,f,g) + W[63]raw`, the value
`spT1Terms` carries. -/
def spT1Raw (σ : ℕ → F) : ℕ :=
  Src.val (.var (eBaseOf 59)) σ
    + Xark.Sha256Spec.bigSigma1Val (Src.val (.var spE62Base) σ)
    + Xark.Sha256Spec.chVal (Src.val (.var spE62Base) σ) (Src.val (.var (eBaseOf 61)) σ)
        (Src.val (.var (eBaseOf 60)) σ)
    + spW63Val σ

/-- Round 63's `T1`: `h + Σ₁(e) + Ch(e,f,g) + K[63] + W[63]raw`. Up to the order of
the last two addends this is `Chain.xT1`. -/
def spT1Val (σ : ℕ → F) : ℕ := spT1Raw σ + Xark.Sha256Spec.K 63

/-- Round 63's `T2`: `Σ₀(a) + Maj(a,b,c)`, `Chain.xT2`'s body. -/
def spT2Val (σ : ℕ → F) : ℕ :=
  Xark.Sha256Spec.bigSigma0Val (Src.val (.var spA62Base) σ)
    + Xark.Sha256Spec.majVal (Src.val (.var spA62Base) σ)
        (Src.val (.var (aBaseOf 61)) σ) (Src.val (.var (aBaseOf 60)) σ)

set_option maxHeartbeats 400000 in
/-- **Round 63.** The four gadget runs' outputs are the round's raw `T1` (its `K[63]` part
kept separate) and `T2`; the feed-forward's lane 0 therefore carries `T1 + T2` and lane 4
`d + T1`, and both sums are below `2³⁷`, i.e. the shapes `Xark.Sha256Spec.round` reads (no
reduction). -/
theorem round63_sem (σ : ℕ → F) (h : Sat round63Segs σ)
    (hE62 : ∀ i < 32, IsBit (σ (spE62Base + i)))
    (hE61 : ∀ i < 32, IsBit (σ (eBaseOf 61 + i)))
    (hE60 : ∀ i < 32, IsBit (σ (eBaseOf 60 + i)))
    (hE59 : ∀ i < 32, IsBit (σ (eBaseOf 59 + i)))
    (hA62 : ∀ i < 32, IsBit (σ (spA62Base + i)))
    (hA61 : ∀ i < 32, IsBit (σ (aBaseOf 61 + i)))
    (hA60 : ∀ i < 32, IsBit (σ (aBaseOf 60 + i)))
    (hA59 : ∀ i < 32, IsBit (σ (aBaseOf 59 + i)))
    (hW : spTermsVal spW63RawTerms σ = ((spW63Val σ : ℕ) : F))
    (hWlt : spW63Val σ < 2 ^ 34) :
    (spTermsVal spT1Terms σ + ((Xark.Sha256Spec.K 63 : ℕ) : F)
        = ((spT1Val σ : ℕ) : F)) ∧
      (spTermsVal spT2Terms σ = ((spT2Val σ : ℕ) : F)) ∧
      ((ZLC.toF (spFinPlug 0)).eval σ
        = ((ivWord 0 + (spT1Val σ + spT2Val σ) : ℕ) : F)) ∧
      ((ZLC.toF (spFinPlug 4)).eval σ
        = ((ivWord 4 + (Src.val (.var (aBaseOf 59)) σ + spT1Val σ) : ℕ) : F)) ∧
      spT1Val σ < 2 ^ 37 ∧ spT2Val σ < 2 ^ 37 ∧
      ivWord 0 + (spT1Val σ + spT2Val σ) < Xark.r ∧
      ivWord 4 + (Src.val (.var (aBaseOf 59)) σ + spT1Val σ) < Xark.r := by
  -- split the four gadget runs
  have hsat1 : Sat (spSigma1Segs spR63Vb (spVarBits spE62Base)) σ :=
    sat_append_left (sat_append_left (sat_append_left h))
  have hsat2 : Sat (spChSegs (spR63Vb + 64) (spVarBits spE62Base)
      (spVarBits (eBaseOf 61)) (spVarBits (eBaseOf 60))) σ :=
    sat_append_right (sat_append_left (sat_append_left h))
  have hsat3 : Sat (spSigma0Segs (spR63Vb + 96) (spVarBits spA62Base)) σ :=
    sat_append_right (sat_append_left h)
  have hsat4 : Sat (spMajSegs (spR63Vb + 160) (spVarBits spA62Base)
      (spVarBits (aBaseOf 61)) (spVarBits (aBaseOf 60))) σ :=
    sat_append_right h
  -- the gadget runs' values
  have hS1 : spTermsVal (spBitTerms spR63Vb 2) σ
      = ((Xark.Sha256Spec.bigSigma1Val (Src.val (.var spE62Base) σ) : ℕ) : F) :=
    spSigma1_terms_cast spR63Vb (spVarBits spE62Base) _ σ
      (spVarBits_isBit _ _ hE62) (spVarBits_val _ _ hE62) hsat1
  have hCh : spTermsVal (spBitTerms (eBaseOf 60) 1) σ
        + spTermsVal (spBitTerms (spR63Vb + 64) 1) σ
      = ((Xark.Sha256Spec.chVal (Src.val (.var spE62Base) σ) (Src.val (.var (eBaseOf 61)) σ)
          (Src.val (.var (eBaseOf 60)) σ) : ℕ) : F) :=
    spCh_terms_cast (spR63Vb + 64) (eBaseOf 60) (spVarBits spE62Base)
      (spVarBits (eBaseOf 61)) _ _ _ σ (spVarBits_isBit _ _ hE62)
      (spVarBits_isBit _ _ hE61) hE60 (spVarBits_val _ _ hE62) (spVarBits_val _ _ hE61)
      (fun i hi => by
        simpa [spVarBits, ZLC.toF, LC.eval] using spVarBits_val (eBaseOf 60) σ hE60 i hi)
      hsat2
  have hS0 : spTermsVal (spBitTerms (spR63Vb + 96) 2) σ
      = ((Xark.Sha256Spec.bigSigma0Val (Src.val (.var spA62Base) σ) : ℕ) : F) :=
    spSigma0_terms_cast (spR63Vb + 96) (spVarBits spA62Base) _ σ
      (spVarBits_isBit _ _ hA62) (spVarBits_val _ _ hA62) hsat3
  have hM : spTermsVal (spBitTerms (spR63Vb + 160) 2) σ
      = ((Xark.Sha256Spec.majVal (Src.val (.var spA62Base) σ)
          (Src.val (.var (aBaseOf 61)) σ) (Src.val (.var (aBaseOf 60)) σ) : ℕ) : F) :=
    spMaj_terms_cast (spR63Vb + 160) (spVarBits spA62Base) (spVarBits (aBaseOf 61))
      (spVarBits (aBaseOf 60)) _ _ _ σ (spVarBits_isBit _ _ hA62)
      (spVarBits_isBit _ _ hA61) (spVarBits_isBit _ _ hA60) (spVarBits_val _ _ hA62)
      (spVarBits_val _ _ hA61) (spVarBits_val _ _ hA60) hsat4
  -- `T1` and `T2` as the term lists carry them
  have hT1raw : spTermsVal spT1Terms σ = ((spT1Raw σ : ℕ) : F) := by
    rw [spT1Raw, spT1Terms]
    simp only [spTermsVal_append]
    rw [spVar_terms_cast (eBaseOf 59) σ,
      show spTermsVal (spBitTerms (spR63Vb + 0) 2) σ
          = ((Xark.Sha256Spec.bigSigma1Val (Src.val (.var spE62Base) σ) : ℕ) : F) from by
        rw [Nat.add_zero]; exact hS1, hW]
    push_cast
    linear_combination hCh
  have hT1 : spTermsVal spT1Terms σ + ((Xark.Sha256Spec.K 63 : ℕ) : F)
      = ((spT1Val σ : ℕ) : F) := by
    rw [spT1Val, Nat.cast_add, ← hT1raw]
  have hT2 : spTermsVal spT2Terms σ = ((spT2Val σ : ℕ) : F) := by
    rw [spT2Val, spT2Terms]
    simp only [spTermsVal_append]
    rw [hS0, hM]
    push_cast
    ring
  -- the feed-forward's two fused lanes
  have hfin0 : (ZLC.toF (spFinPlug 0)).eval σ
      = ((ivWord 0 + (spT1Val σ + spT2Val σ) : ℕ) : F) := by
    have hf : spFinTerms 0 = spT1Terms ++ spT2Terms := rfl
    have hc : spFinConst 0 = ivWord 0 + Xark.Sha256Spec.K 63 := by decide
    rw [spFinPlug, spPlug_eval, spTermsVal_normTerms, hf, hc]
    simp only [spTermsVal_append]
    rw [hT1raw, hT2, spT1Val]
    push_cast
    ring
  have hfin4 : (ZLC.toF (spFinPlug 4)).eval σ
      = ((ivWord 4 + (Src.val (.var (aBaseOf 59)) σ + spT1Val σ) : ℕ) : F) := by
    have hf : spFinTerms 4 = spBitTerms (aBaseOf 59) 1 ++ spT1Terms := rfl
    have hc : spFinConst 4 = ivWord 4 + Xark.Sha256Spec.K 63 := by decide
    rw [spFinPlug, spPlug_eval, spTermsVal_normTerms, hf, hc]
    simp only [spTermsVal_append]
    rw [spVar_terms_cast (aBaseOf 59) σ, hT1raw, spT1Val]
    push_cast
    ring
  -- the bounds
  have hT1lt : spT1Val σ < 2 ^ 37 := by
    rw [spT1Val, spT1Raw]
    have h1 := spSrc_val_lt (.var (eBaseOf 59)) σ hE59
    have h2 : Xark.Sha256Spec.bigSigma1Val (Src.val (.var spE62Base) σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    have h3 : Xark.Sha256Spec.chVal (Src.val (.var spE62Base) σ)
        (Src.val (.var (eBaseOf 61)) σ) (Src.val (.var (eBaseOf 60)) σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    have h4 := spK_lt 63
    omega
  have hT2lt : spT2Val σ < 2 ^ 37 := by
    rw [spT2Val]
    have h1 : Xark.Sha256Spec.bigSigma0Val (Src.val (.var spA62Base) σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    have h2 : Xark.Sha256Spec.majVal (Src.val (.var spA62Base) σ)
        (Src.val (.var (aBaseOf 61)) σ) (Src.val (.var (aBaseOf 60)) σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    omega
  have hDdlt : Src.val (.var (aBaseOf 59)) σ < 2 ^ 32 := spSrc_val_lt _ σ hA59
  have hiv0 : ivWord 0 < 2 ^ 32 := by decide
  have hiv4 : ivWord 4 < 2 ^ 32 := by decide
  refine ⟨hT1, hT2, hfin0, hfin4, hT1lt, hT2lt, ?_, ?_⟩
  · have hr : (2 : ℕ) ^ 39 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
    omega
  · have hr : (2 : ℕ) ^ 38 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
    omega


/-! ## Round 1

Round 1 emits no `ch` calls: `f` and `g` are the IV words `ivWord 4`/`ivWord 5`, so
`Ch(e, f, g)` folds, per bit, into the linear form `gᵢ + eᵢ·(fᵢ − gᵢ)` whose value is the
weighted sum `Σ 2ⁱ·gᵢ + Σ 2ⁱ·(fᵢ − gᵢ)·eᵢ`. The second sum is what the `e'` plug's
`spR1ChCoeff` terms carry (integer coefficients, possibly negative). -/

set_option maxHeartbeats 400000 in
/-- **The folded `Ch`'s value.** With `f = IV e` (`ivWord 4`) and `g = IV f` (`ivWord 5`)
constant, the `e'` plug's folded `Ch` terms plus `g`'s constant are `Ch(e, f, g)`. -/
theorem spChFold (e : ℕ) (σ : ℕ → F) (he : ∀ i < 32, IsBit (σ (e + i))) :
    ((ivWord 5 : ℕ) : F)
        + spTermsVal ((List.range 32).map (fun i => (spR1ChCoeff i, e + i))) σ
      = ((Xark.Sha256Spec.chVal (Src.val (.var e) σ) (ivWord 4) (ivWord 5) : ℕ) : F) := by
  -- the per-bit values
  let xi : ℕ → ℕ := fun i => if (Src.val (.var e) σ).testBit i then 1 else 0
  let fi : ℕ → ℕ := fun i => if (ivWord 4).testBit i then 1 else 0
  let gi : ℕ → ℕ := fun i => if (ivWord 5).testBit i then 1 else 0
  let ci : ℕ → ℕ := fun i => if (Src.val (.var e) σ).testBit i then fi i else gi i
  -- the term list as a weighted sum
  have hterms : spTermsVal ((List.range 32).map (fun i => (spR1ChCoeff i, e + i))) σ
      = ∑ i ∈ Finset.range 32, ((spR1ChCoeff i : F)) * σ (e + i) := by
    rw [spTermsVal, List.map_map]
    exact sum_range_map (fun i => ((spR1ChCoeff i : F)) * σ (e + i)) 32
  -- each bit's field value
  have hx : ∀ i < 32, σ (e + i) = ((xi i : ℕ) : F) := by
    intro i hi
    have h : σ (e + i) = if (Src.val (.var e) σ).testBit i then (1 : F) else 0 :=
      spSrc_bit_eq (.var e) σ he hi
    dsimp only [xi]
    rw [h]
    split <;> simp
  -- the coefficient's value
  have hcoef : ∀ i, ((spR1ChCoeff i : F))
      = ((2 ^ i : ℕ) : F) * (((fi i : ℕ) : F) - ((gi i : ℕ) : F)) := by
    intro i
    rw [spR1ChCoeff]
    dsimp only [fi, gi]
    push_cast
    ring
  -- the per-bit identity, over `ℤ`
  have hbit : ∀ i, ((2 ^ i : ℕ) : ℤ) * ((ci i : ℕ) : ℤ)
      = ((2 ^ i : ℕ) : ℤ) * ((gi i : ℕ) : ℤ)
        + ((2 ^ i : ℕ) : ℤ) * (((fi i : ℕ) : ℤ) - ((gi i : ℕ) : ℤ)) * ((xi i : ℕ) : ℤ) := by
    intro i
    dsimp only [ci, fi, gi, xi]
    cases hx' : (Src.val (.var e) σ).testBit i <;>
      cases hf : (ivWord 4).testBit i <;> cases hg : (ivWord 5).testBit i <;>
      simp
  -- the sum identity
  have hsum : (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : ℤ) * ((ci i : ℕ) : ℤ))
      = (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : ℤ) * ((gi i : ℕ) : ℤ))
        + ∑ i ∈ Finset.range 32,
            ((2 ^ i : ℕ) : ℤ) * (((fi i : ℕ) : ℤ) - ((gi i : ℕ) : ℤ)) * ((xi i : ℕ) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hbit i
  -- `Ch`'s value as the weighted selection
  have hch : Xark.Sha256Spec.chVal (Src.val (.var e) σ) (ivWord 4) (ivWord 5)
      = ∑ i ∈ Finset.range 32, ci i * 2 ^ i := by
    rw [Xark.Sha256Spec.chVal, Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [spChBit (Src.val (.var e) σ) (ivWord 4) (ivWord 5) i (Finset.mem_range.mp hi)]
  -- `g`'s value as its weighted bits
  have hgi : ivWord 5 = ∑ i ∈ Finset.range 32, gi i * 2 ^ i := by
    dsimp only [gi]
    exact (Xark.Sha256Spec.sum_range_testBit_word (ivWord 5) 32 (by decide)).symm
  -- the two values over `ℤ`
  have hchZ : ((Xark.Sha256Spec.chVal (Src.val (.var e) σ) (ivWord 4) (ivWord 5) : ℕ) : ℤ)
      = ∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : ℤ) * ((ci i : ℕ) : ℤ) := by
    rw [hch]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hgiZ : ((ivWord 5 : ℕ) : ℤ)
      = ∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : ℤ) * ((gi i : ℕ) : ℤ) := by
    rw [hgi]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have htotal : ((ivWord 5 : ℕ) : ℤ)
        + ∑ i ∈ Finset.range 32,
            ((2 ^ i : ℕ) : ℤ) * (((fi i : ℕ) : ℤ) - ((gi i : ℕ) : ℤ)) * ((xi i : ℕ) : ℤ)
      = ((Xark.Sha256Spec.chVal (Src.val (.var e) σ) (ivWord 4) (ivWord 5) : ℕ) : ℤ) := by
    rw [hgiZ, hchZ]
    exact hsum.symm
  -- the term list's field value is the cast of that `ℤ` sum, and the calculation
  have htermsEq : spTermsVal ((List.range 32).map (fun i => (spR1ChCoeff i, e + i))) σ
      = ((∑ i ∈ Finset.range 32,
            ((2 ^ i : ℕ) : ℤ) * (((fi i : ℕ) : ℤ) - ((gi i : ℕ) : ℤ))
              * ((xi i : ℕ) : ℤ) : ℤ) : F) := by
    rw [hterms]
    rw [show (∑ i ∈ Finset.range 32, ((spR1ChCoeff i : F)) * σ (e + i))
        = ∑ i ∈ Finset.range 32,
            ((((2 ^ i : ℕ) : ℤ) * (((fi i : ℕ) : ℤ) - ((gi i : ℕ) : ℤ))
              * ((xi i : ℕ) : ℤ) : ℤ) : F) from by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hcoef i, hx i (Finset.mem_range.mp hi)]
      push_cast
      ring]
    rw [← Int.cast_sum]
  rw [htermsEq]
  have hcast : ((ivWord 5 : ℕ) : F)
        + (((∑ i ∈ Finset.range 32,
            ((2 ^ i : ℕ) : ℤ) * (((fi i : ℕ) : ℤ) - ((gi i : ℕ) : ℤ))
              * ((xi i : ℕ) : ℤ) : ℤ)) : F)
      = ((Xark.Sha256Spec.chVal (Src.val (.var e) σ) (ivWord 4) (ivWord 5) : ℕ) : F) := by
    have h := congrArg (fun z : ℤ => (z : F)) htotal
    rwa [Int.cast_add, Int.cast_natCast, Int.cast_natCast] at h
  exact hcast


-- (round 1's constant-bit helpers and semantics)
/-- A constant word's bit combination is a bit. -/
theorem spKonstBits_isBit (w : ℕ) (σ : ℕ → F) :
    ∀ i < 32, IsBit ((spKonstBits w i).toF.eval σ) := by
  intro i hi
  simp only [spKonstBits, ZLC.toF, LC.eval, List.map_nil, List.sum_nil, add_zero]
  split <;> simp [Xark.Templates.Add32.IsBit]

/-- A constant word's bit combination has the tested bit as its value. -/
theorem spKonstBits_val (w : ℕ) (σ : ℕ → F) :
    ∀ i < 32, ((spKonstBits w i).toF.eval σ).val = if w.testBit i then 1 else 0 := by
  intro i hi
  simp only [spKonstBits, ZLC.toF, LC.eval, List.map_nil, List.sum_nil, add_zero]
  split <;> simp [spOne_val]

set_option maxHeartbeats 400000 in
/-- **Round 1.** From the round's segments, the two working words' bits and `W[1]`'s bound,
the two reductions give SHA-256's `e'` and `a'`. The `e'` plug's `Ch(e, IV e, IV f)` is the
folded linear form (`spChFold`), and the `Maj` run's second and third operands are IV
constants. -/
theorem round1_sem (σ : ℕ → F) (h : Sat round1Segs σ)
    (hE0 : ∀ i < 32, IsBit (σ (eBaseOf 0 + i)))
    (hA0 : ∀ i < 32, IsBit (σ (aBaseOf 0 + i)))
    (hW : xW σ 1 < 2 ^ 32) :
    (Src.val (.var (eBaseOf 1)) σ
        = (Xark.Sha256Spec.K 1 + ivWord 2
            + Xark.Sha256Spec.bigSigma1Val (Src.val (.var (eBaseOf 0)) σ)
            + Xark.Sha256Spec.chVal (Src.val (.var (eBaseOf 0)) σ) (ivWord 4) (ivWord 5)
            + ivWord 6 + xW σ 1) % 2 ^ 32) ∧
      (Src.val (.var (aBaseOf 1)) σ
        = (Src.val (.var (eBaseOf 1)) σ + 2 ^ 32 - ivWord 2
            + Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 0)) σ)
            + Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1))
          % 2 ^ 32) ∧
      (∀ i < 32, IsBit (σ (eBaseOf 1 + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf 1 + i))) := by
  -- split the three gadget runs
  have hsat1 : Sat (spSigma1Segs 17768 (spVarBits spE0Base)) σ :=
    sat_append_left (sat_append_left (sat_append_left h))
  have hsat2 : Sat (spSigma0Segs 17832 (spVarBits spA0Base)) σ :=
    sat_append_right (sat_append_left (sat_append_left h))
  have hsat3 : Sat (spMajSegs 17896 (spVarBits spA0Base) (spKonstBits (ivWord 0))
      (spKonstBits (ivWord 1))) σ :=
    sat_append_right (sat_append_left h)
  -- the runs' values
  have hvalE0 : ∀ i < 32, ((spVarBits spE0Base i).toF.eval σ).val
      = if (Src.val (.var (eBaseOf 0)) σ).testBit i then 1 else 0 := by
    intro i hi
    have h1 : (ZLC.toF (spVarBits spE0Base i)).eval σ = σ (eBaseOf 0 + i) := by
      simp [spVarBits, spE0Base, ZLC.toF, LC.eval]
    rw [h1]
    exact spSrc_bit_val_eq (.var (eBaseOf 0)) σ hE0 hi
  have hvalA0 : ∀ i < 32, ((spVarBits spA0Base i).toF.eval σ).val
      = if (Src.val (.var (aBaseOf 0)) σ).testBit i then 1 else 0 := by
    intro i hi
    have h1 : (ZLC.toF (spVarBits spA0Base i)).eval σ = σ (aBaseOf 0 + i) := by
      simp [spVarBits, spA0Base, ZLC.toF, LC.eval]
    rw [h1]
    exact spSrc_bit_val_eq (.var (aBaseOf 0)) σ hA0 hi
  have hS1 : spTermsVal (spBitTerms 17768 2) σ
      = ((Xark.Sha256Spec.bigSigma1Val (Src.val (.var (eBaseOf 0)) σ) : ℕ) : F) :=
    spSigma1_terms_cast 17768 (spVarBits spE0Base) (Src.val (.var (eBaseOf 0)) σ) σ
      (spVarBits_isBit spE0Base σ hE0) hvalE0 hsat1
  have hS0 : spTermsVal (spBitTerms 17832 2) σ
      = ((Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 0)) σ) : ℕ) : F) :=
    spSigma0_terms_cast 17832 (spVarBits spA0Base) (Src.val (.var (aBaseOf 0)) σ) σ
      (spVarBits_isBit spA0Base σ hA0) hvalA0 hsat2
  have hM : spTermsVal (spBitTerms 17896 2) σ
      = ((Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1) : ℕ) : F) :=
    spMaj_terms_cast 17896 (spVarBits spA0Base) (spKonstBits (ivWord 0))
      (spKonstBits (ivWord 1)) (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1) σ
      (spVarBits_isBit spA0Base σ hA0) (spKonstBits_isBit (ivWord 0) σ)
      (spKonstBits_isBit (ivWord 1) σ) hvalA0 (spKonstBits_val (ivWord 0) σ)
      (spKonstBits_val (ivWord 1) σ) hsat3
  -- the folded `Ch`
  have hChFold := spChFold (eBaseOf 0) σ hE0
  -- `W[1]`'s plug
  have hc0 : (wPlugLC 1).const = 0 := by decide
  have hW1 : spTermsVal (wPlugLC 1).terms σ = ((xW σ 1 : ℕ) : F) := by
    have hx : ((xW σ 1 : ℕ) : F) = (ZLC.toF (wPlugLC 1)).eval σ := ZMod.natCast_zmod_val _
    rw [hx, zlc_eval_eq, hc0]
    simp only [Int.cast_zero, zero_add, spTermsVal]
  -- the two reductions' calls
  have hsE : Xark.Templates.Reduce35.template.Sat
      ((⟨Xark.Templates.Reduce35.template,
        [⟨(spR1EConst : ℤ), normTerms leNat spR1ETerms⟩], eBaseOf 1⟩ : Call).lift σ) :=
    sat_call (C := round1Segs) (c := ⟨Xark.Templates.Reduce35.template,
      [⟨(spR1EConst : ℤ), normTerms leNat spR1ETerms⟩], eBaseOf 1⟩) (by simp [round1Segs]) h
  have hsA : Xark.Templates.Reduce34.template.Sat
      ((⟨Xark.Templates.Reduce34.template,
        [⟨(spR1AConst : ℤ), normTerms leNat spR1ATerms⟩], aBaseOf 1⟩ : Call).lift σ) :=
    sat_call (C := round1Segs) (c := ⟨Xark.Templates.Reduce34.template,
      [⟨(spR1AConst : ℤ), normTerms leNat spR1ATerms⟩], aBaseOf 1⟩) (by simp [round1Segs]) h
  -- the `e'` plug's value
  have hplugE : (ZLC.toF (⟨(spR1EConst : ℤ), normTerms leNat spR1ETerms⟩ : ZLC)).eval σ
      = (((Xark.Sha256Spec.K 1 + ivWord 2
            + Xark.Sha256Spec.bigSigma1Val (Src.val (.var (eBaseOf 0)) σ)
            + Xark.Sha256Spec.chVal (Src.val (.var (eBaseOf 0)) σ) (ivWord 4) (ivWord 5)
            + ivWord 6 + xW σ 1 : ℕ)) : F) := by
    rw [spPlug_eval, spTermsVal_normTerms, spR1ETerms, spE0Base]
    simp only [spTermsVal_append]
    rw [hW1, hS1, spR1EConst]
    push_cast
    linear_combination hChFold
  have hNElt : Xark.Sha256Spec.K 1 + ivWord 2
      + Xark.Sha256Spec.bigSigma1Val (Src.val (.var (eBaseOf 0)) σ)
      + Xark.Sha256Spec.chVal (Src.val (.var (eBaseOf 0)) σ) (ivWord 4) (ivWord 5)
      + ivWord 6 + xW σ 1 < Xark.r := by
    have h1 := spK_lt 1
    have h2 : ivWord 2 < 2 ^ 32 := by decide
    have h3 : Xark.Sha256Spec.bigSigma1Val (Src.val (.var (eBaseOf 0)) σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    have h4 : Xark.Sha256Spec.chVal (Src.val (.var (eBaseOf 0)) σ) (ivWord 4) (ivWord 5)
        < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
    have h5 : ivWord 6 < 2 ^ 32 := by decide
    have hr : (2 : ℕ) ^ 36 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
    omega
  have hE := spReduce35_out ⟨(spR1EConst : ℤ), normTerms leNat spR1ETerms⟩ (eBaseOf 1) σ hsE
  have hEval : ((ZLC.toF (⟨(spR1EConst : ℤ), normTerms leNat spR1ETerms⟩ : ZLC)).eval σ).val
      = Xark.Sha256Spec.K 1 + ivWord 2
        + Xark.Sha256Spec.bigSigma1Val (Src.val (.var (eBaseOf 0)) σ)
        + Xark.Sha256Spec.chVal (Src.val (.var (eBaseOf 0)) σ) (ivWord 4) (ivWord 5)
        + ivWord 6 + xW σ 1 := by
    rw [hplugE, ZMod.val_natCast_of_lt hNElt]
  -- the `a'` plug's value
  have hE1terms : spTermsVal (spBitTerms (eBaseOf 1) 1) σ
      = ((Src.val (.var (eBaseOf 1)) σ : ℕ) : F) := spVar_terms_cast _ σ
  have hiv2le : ivWord 2 ≤ 2 ^ 32 := le_of_lt (by decide : ivWord 2 < 2 ^ 32)
  have hplugA : (ZLC.toF (⟨(spR1AConst : ℤ), normTerms leNat spR1ATerms⟩ : ZLC)).eval σ
      = ((((2 ^ 32 - ivWord 2) + (Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 0)) σ)
            + (Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1)
            + Src.val (.var (eBaseOf 1)) σ)) : ℕ)) : F) := by
    rw [spPlug_eval, spTermsVal_normTerms, spR1ATerms]
    simp only [spTermsVal_append]
    rw [hS0, hM, hE1terms, spR1AConst]
    push_cast [Nat.cast_sub hiv2le]
    ring
  have hNAelt : (2 ^ 32 - ivWord 2) + (Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 0)) σ)
      + (Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1)
      + Src.val (.var (eBaseOf 1)) σ)) < Xark.r := by
    have h1 : Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 0)) σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    have h2 : Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1)
        < 2 ^ 32 := Xark.Sha256Spec.wordNat_lt _
    have h3 : Src.val (.var (eBaseOf 1)) σ < 2 ^ 32 :=
      spSrc_val_lt _ σ
        (spReduce_bits ⟨(spR1EConst : ℤ), normTerms leNat spR1ETerms⟩ (eBaseOf 1) 35 σ
          Xark.Templates.Reduce35.inputs_eq Xark.Templates.Reduce35.outputs_eq
          (Xark.Templates.Reduce35.soundness _ hsE))
    have hr : (2 : ℕ) ^ 34 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
    omega
  have hA := spReduce34_out ⟨(spR1AConst : ℤ), normTerms leNat spR1ATerms⟩ (aBaseOf 1) σ hsA
  have hAval : ((ZLC.toF (⟨(spR1AConst : ℤ), normTerms leNat spR1ATerms⟩ : ZLC)).eval σ).val
      = (2 ^ 32 - ivWord 2) + (Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 0)) σ)
        + (Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1)
        + Src.val (.var (eBaseOf 1)) σ)) := by
    rw [hplugA, ZMod.val_natCast_of_lt hNAelt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [spSrc_val_var]
    rw [hE, hEval]
  · conv_lhs => rw [spSrc_val_var]
    rw [hA, hAval]
    rw [show (2 ^ 32 - ivWord 2) + (Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 0)) σ)
          + (Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1)
          + Src.val (.var (eBaseOf 1)) σ))
        = Src.val (.var (eBaseOf 1)) σ + 2 ^ 32 - ivWord 2
          + Xark.Sha256Spec.bigSigma0Val (Src.val (.var (aBaseOf 0)) σ)
          + Xark.Sha256Spec.majVal (Src.val (.var (aBaseOf 0)) σ) (ivWord 0) (ivWord 1) from by
      have hiv : ivWord 2 ≤ 2 ^ 32 := le_of_lt (by decide : ivWord 2 < 2 ^ 32)
      omega]
  · intro i hi
    exact spReduce_bits ⟨(spR1EConst : ℤ), normTerms leNat spR1ETerms⟩ (eBaseOf 1) 35 σ
      Xark.Templates.Reduce35.inputs_eq Xark.Templates.Reduce35.outputs_eq
      (Xark.Templates.Reduce35.soundness _ hsE) i hi
  · intro i hi
    exact spReduce_bits ⟨(spR1AConst : ℤ), normTerms leNat spR1ATerms⟩ (aBaseOf 1) 34 σ
      Xark.Templates.Reduce34.inputs_eq Xark.Templates.Reduce34.outputs_eq
      (Xark.Templates.Reduce34.soundness _ hsA) i hi

end Xark.Circuits.Rsa2048Sha256Proof
