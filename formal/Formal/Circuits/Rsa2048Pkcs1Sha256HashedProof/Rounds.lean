/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.WordInfra
import Formal.HashOps
import Formal.Reduce

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The SHA-256 round relation (rounds 2..61)

`Formal/Circuits/Rsa2048Pkcs1Sha256Hashed.lean` is the exported circuit with the hash inlined. Its
regular rounds are `130`-segment runs starting at `segStart r = 3133 + 130 (r - 2)`; this
file models one such run (`xround r`) in `WordInfra`'s vocabulary and proves its
semantics (`round_sem`): the two words the round reduces are SHA-256's `e'` and `a'`.

The model is written once, parameterised by the round's eight working words (`Src`s), the
`W[r]` plug (`wT`/`wC`) and the constant `K[r]`, as `roundBlock`. `xround r` is
`roundBlock` at round `r`'s bases, and the semantics is one application of
`roundBlock_sem` — no case analysis on `r` (the constant working words of rounds 2 and 3
are `Src.konst`s, which `roundBlock_sem` handles uniformly).
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Circuits.Rsa2048Pkcs1Sha256 (leNat)

-- `Seg` has no `DecidableEq` in `Formal/Circuit.lean`; add it locally so `decide` can
-- compare exported segments with the model (the spike, `formal/spike_sha256.lean`, does
-- the same in its own namespace).

/-! ## The round's term lists -/

/-- The value `Σᵢ<32 2ⁱ · var (base + stride·i)` as a term list. -/
def bitTermsOf (base stride : ℕ) : List (ℤ × ℕ) :=
  (List.range 32).map fun i => (((2 ^ i : ℕ) : ℤ), base + stride * i)

/-- The term list of a word source's value: the 32 bit variables of a variable word,
nothing for a constant word (whose value is the plug's constant). -/
def srcTerms : Src → List (ℤ × ℕ)
  | .var b => bitTermsOf b 1
  | .konst _ => []

/-- The constant part of a word source's value: `0` for a variable word, the word's
value (its low 32 bits) for a constant one. -/
def srcConst : Src → ℤ
  | .var _ => 0
  | .konst w => ((w % 2 ^ 32 : ℕ) : ℤ)

/-! ## The round's segments -/

/-- `Σ₁`'s `xor3` call for bit `i`: `e` rotated by 6, 11 and 25. -/
def sigma1Call (vb : ℕ) (e : Src) (i : ℕ) : Call :=
  ⟨Xark.Templates.Xor3.template,
    [e.lc ((i + 6) % 32), e.lc ((i + 11) % 32), e.lc ((i + 25) % 32)], vb + 2 * i⟩

/-- `Ch`'s call for bit `i`: its output is the affine combination `g + w`. -/
def chCall (vb : ℕ) (e f g : Src) (i : ℕ) : Call :=
  ⟨Xark.Templates.Ch.template, [e.lc i, f.lc i, g.lc i], vb + 64 + i⟩

/-- `Σ₀`'s `xor3` call for bit `i`: `a` rotated by 2, 13 and 22. -/
def sigma0Call (vb : ℕ) (a : Src) (i : ℕ) : Call :=
  ⟨Xark.Templates.Xor3.template,
    [a.lc ((i + 2) % 32), a.lc ((i + 13) % 32), a.lc ((i + 22) % 32)], vb + 96 + 2 * i⟩

/-- `Maj`'s call for bit `i`. -/
def majCall (vb : ℕ) (a b c : Src) (i : ℕ) : Call :=
  ⟨Xark.Templates.Maj3.template, [a.lc i, b.lc i, c.lc i], vb + 160 + 2 * i⟩

/-- The `reduce::<35>` call that computes `e'`. -/
def eReduceCall (pl : ZLC) (eOut : ℕ) : Call :=
  ⟨Xark.Templates.Reduce35.template, [pl], eOut⟩

/-- The `reduce::<34>` call that computes `a'`. -/
def aReduceCall (pl : ZLC) (aOut : ℕ) : Call :=
  ⟨Xark.Templates.Reduce34.template, [pl], aOut⟩

/-- `e'`'s `reduce::<35>` plug: `d + h + Σ₁(e) + Ch(e,f,g) + K[r] + W[r]`, sorted by
variable. `Ch`'s output bit `i` is `g`'s bit plus the `ch` witness, so `g`'s terms and
the witnesses both appear; a constant `g`/`h`/`d` contributes its value to the
constant instead. -/
def ePlug (g h d : Src) (wT : List (ℤ × ℕ)) (wC : ℤ) (k : ℕ) (vb : ℕ) : ZLC :=
  ⟨(k : ℤ) + wC + srcConst g + srcConst h + srcConst d,
    Xark.R1cs.normTerms leNat
      (wT ++ srcTerms h ++ srcTerms d ++ srcTerms g ++ bitTermsOf (vb + 64) 1 ++
        bitTermsOf vb 2)⟩

/-- `a'`'s `reduce::<34>` plug: `e' + 2³² − d + Σ₀(a) + Maj(a,b,c)`. -/
def aPlug (d : Src) (vb eOut : ℕ) : ZLC :=
  ⟨(2 ^ 32 : ℤ) - srcConst d,
    Xark.R1cs.normTerms leNat
      ((srcTerms d).map (fun t => (-t.1, t.2)) ++ bitTermsOf (vb + 96) 2 ++
        bitTermsOf (vb + 160) 2 ++ bitTermsOf eOut 1)⟩

/-- **One regular round**: the 32 `xor3` calls of `Σ₁`, the 32 `ch` calls, the 32 `xor3`
calls of `Σ₀`, the 32 `maj3` calls, and the two reductions `e'` and `a'`. -/
def roundBlock (vb : ℕ) (e f g h a b c d : Src) (wT : List (ℤ × ℕ)) (wC : ℤ) (k : ℕ)
    (eOut aOut : ℕ) : List Seg :=
  (List.range 32).map (fun i => .call (sigma1Call vb e i)) ++
  ((List.range 32).map (fun i => .call (chCall vb e f g i)) ++
  ((List.range 32).map (fun i => .call (sigma0Call vb a i)) ++
  ((List.range 32).map (fun i => .call (majCall vb a b c i)) ++
  [.call (eReduceCall (ePlug g h d wT wC k vb) eOut),
   .call (aReduceCall (aPlug d vb eOut) aOut)])))

/-- **Round `r`'s 130 segments** (`2 ≤ r ≤ 61`): the working words come from the `e` and
`a` chains at `r-1 … r-4`, `W[r]` from `wPlugLC`, the constant from `K`. -/
def xround (r : ℕ) : List Seg :=
  roundBlock (vbase r) (eSrc ((r : ℤ) - 1)) (eSrc ((r : ℤ) - 2)) (eSrc ((r : ℤ) - 3))
    (eSrc ((r : ℤ) - 4)) (aSrc ((r : ℤ) - 1)) (aSrc ((r : ℤ) - 2)) (aSrc ((r : ℤ) - 3))
    (aSrc ((r : ℤ) - 4)) (wPlugLC r).terms (wPlugLC r).const (Xark.Sha256Spec.K r)
    (vbase r + 224) (vbase r + 293)

/-! ## The value of a term list

The plug of a reduction is a normalized integer term list (`Xark.R1cs.normTerms`), which
is what the export carries. `termsVal` reads such a list as a field element; the lemmas
below say the normalization preserves that value, so the semantics can reason about the
raw `Σ cᵢ·xᵢ` before sorting and merging. -/

/-- The value of an integer term list: `Σ cᵢ · σ(xᵢ)`. -/
def termsVal (l : List (ℤ × ℕ)) (σ : ℕ → F) : F :=
  (l.map fun t => ((t.1 : F) * σ t.2)).sum

theorem termsVal_append (l₁ l₂ : List (ℤ × ℕ)) (σ : ℕ → F) :
    termsVal (l₁ ++ l₂) σ = termsVal l₁ σ + termsVal l₂ σ := by
  simp [termsVal, List.map_append, List.sum_append]

theorem termsVal_cons (t : ℤ × ℕ) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    termsVal (t :: l) σ = (t.1 : F) * σ t.2 + termsVal l σ := rfl

theorem termsVal_nil (σ : ℕ → F) : termsVal [] σ = 0 := rfl

theorem termsVal_insertTerm (le : ℕ → ℕ → Bool) (t : ℤ × ℕ) (l : List (ℤ × ℕ))
    (σ : ℕ → F) :
    termsVal (Xark.R1cs.insertTerm le t l) σ = termsVal l σ + (t.1 : F) * σ t.2 := by
  induction l with
  | nil => simp [Xark.R1cs.insertTerm, termsVal_cons, termsVal_nil]
  | cons u us ih =>
    rw [Xark.R1cs.insertTerm]
    by_cases h : le t.2 u.2 = true
    · rw [if_pos h, termsVal_cons, termsVal_cons]
      ring
    · rw [if_neg h, termsVal_cons, termsVal_cons, ih]
      ring

theorem termsVal_sortTerms (le : ℕ → ℕ → Bool) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    termsVal (Xark.R1cs.sortTerms le l) σ = termsVal l σ := by
  induction l with
  | nil => simp [Xark.R1cs.sortTerms, termsVal_nil]
  | cons t ts ih =>
    rw [Xark.R1cs.sortTerms, termsVal_insertTerm, ih, termsVal_cons]
    ring

theorem termsVal_addTerm (t : ℤ × ℕ) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    termsVal (Xark.R1cs.addTerm t l) σ = termsVal l σ + (t.1 : F) * σ t.2 := by
  induction l with
  | nil => simp [Xark.R1cs.addTerm, termsVal_cons, termsVal_nil]
  | cons u us ih =>
    rw [Xark.R1cs.addTerm]
    by_cases h : t.2 = u.2
    · rw [if_pos h, termsVal_cons, termsVal_cons, ← h]
      push_cast
      ring
    · rw [if_neg h, termsVal_cons, termsVal_cons, ih]
      ring

theorem termsVal_foldl_addTerm (acc l : List (ℤ × ℕ)) (σ : ℕ → F) :
    termsVal (l.foldl (fun acc t => Xark.R1cs.addTerm t acc) acc) σ
      = termsVal acc σ + termsVal l σ := by
  induction l generalizing acc with
  | nil => simp [termsVal_nil]
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [ih, termsVal_addTerm, termsVal_cons]
    ring

theorem termsVal_filter_zero (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    termsVal (l.filter fun t => t.1 ≠ 0) σ = termsVal l σ := by
  induction l with
  | nil => simp [termsVal_nil]
  | cons t ts ih =>
    rw [List.filter_cons]
    split
    · rw [termsVal_cons t (ts.filter fun t => decide (t.1 ≠ 0)), termsVal_cons t ts, ih]
    · have h0 : t.1 = 0 := by
        simpa [decide_eq_true_eq] using ‹¬decide (t.1 ≠ 0) = true›
      rw [termsVal_cons t ts, ih, h0]
      simp

/-- **The exporter's normalization preserves the value.** -/
theorem termsVal_normTerms (le : ℕ → ℕ → Bool) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    termsVal (Xark.R1cs.normTerms le l) σ = termsVal l σ := by
  simp only [Xark.R1cs.normTerms, termsVal_filter_zero, termsVal_foldl_addTerm,
    termsVal_sortTerms, termsVal_nil, zero_add]

/-- The value of a bit-run term list, as a `Finset` sum of its variables. -/
theorem termsVal_bitTermsOf (base stride : ℕ) (σ : ℕ → F) :
    termsVal (bitTermsOf base stride) σ
      = ∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (base + stride * i) := by
  simp only [bitTermsOf, termsVal, List.map_map, Function.comp_def, Int.cast_natCast]
  rw [Xark.Templates.Add32.sum_map_range]

/-! ## The value of a word source -/

/-- `1`'s canonical value (the field is `ZMod r` with `r` the BN254 scalar prime). -/
theorem one_val : (1 : F).val = 1 := by
  rw [ZMod.val_one_eq_one_mod]
  exact Nat.mod_eq_of_lt (by
    have := Xark.Templates.ToBits.two_pow_lt_r' (n := 1) (by norm_num)
    norm_num at this
    omega)

/-- A constant word's value is its low 32 bits. -/
theorem src_val_konst (w : ℕ) (σ : ℕ → F) : Src.val (.konst w) σ = w % 2 ^ 32 := by
  have hbit : ∀ i,
      ((if w.testBit i then 1 else 0 : ℕ) : F).val = (if w.testBit i then 1 else 0) := by
    intro i
    split
    · simpa using one_val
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
theorem src_val_lt (s : Src) (σ : ℕ → F)
    (h : ∀ i < 32, Xark.Templates.Add32.IsBit (s.bit σ i)) : Src.val s σ < 2 ^ 32 := by
  rw [Src.val]
  exact Xark.Sha256Spec.sum_range_word_lt (fun i => (s.bit σ i).val) 32
    (fun i hi => Xark.Templates.Add32.isBit_val (h i hi))

/-- Bit `i` of a word source, read against the source's value: it is bit `i` of that
value (the sum of distinct powers has no carries). -/
theorem src_bit_val_testBit (s : Src) (σ : ℕ → F)
    (h : ∀ i < 32, Xark.Templates.Add32.IsBit (s.bit σ i)) (i : ℕ) (hi : i < 32) :
    (s.bit σ i).val = if (Src.val s σ).testBit i then 1 else 0 := by
  have hv : ∀ j < 32, (s.bit σ j).val ≤ 1 :=
    fun j hj => Xark.Templates.Add32.isBit_val (h j hj)
  have hiff := Xark.Sha256Spec.testBit_sum_range_word (fun j => (s.bit σ j).val) 32 hv i hi
  rw [Src.val]
  by_cases hb : (∑ j ∈ Finset.range 32, (s.bit σ j).val * 2 ^ j).testBit i
  · rw [if_pos hb]; exact hiff.mp hb
  · rw [if_neg hb]
    have hne : (s.bit σ i).val ≠ 1 := fun he => hb (hiff.mpr he)
    have hle := hv i hi
    omega

/-- The field value `Σ 2ⁱ·bitᵢ` of a word source is the cast of its word value. -/
theorem src_field_val (s : Src) (σ : ℕ → F) :
    (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * s.bit σ i) = ((Src.val s σ : ℕ) : F) := by
  have hcast := Xark.Templates.Add32.cast_sum (fun i => 2 ^ i) (fun i => s.bit σ i)
    (Finset.range 32)
  rw [hcast]
  rw [show (∑ i ∈ Finset.range 32, 2 ^ i * (s.bit σ i).val)
      = ∑ i ∈ Finset.range 32, (s.bit σ i).val * 2 ^ i from
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _]
  rfl

/-- **A word source's value is its constant plus its term list's value.** -/
theorem src_sum (s : Src) (σ : ℕ → F) :
    ((srcConst s : F) + termsVal (srcTerms s) σ) = ((Src.val s σ : ℕ) : F) := by
  cases s with
  | var b =>
    have hb : termsVal (srcTerms (.var b)) σ
        = ∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (b + i) := by
      rw [srcTerms]
      simp only [bitTermsOf, termsVal, List.map_map, Function.comp_def, Int.cast_natCast]
      rw [Xark.Templates.Add32.sum_map_range]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.one_mul]
    simp only [srcConst, Int.cast_zero, zero_add, hb]
    simpa only [Src.bit] using src_field_val (.var b) σ
  | konst w =>
    simp only [srcConst, srcTerms, termsVal, List.map_nil, List.sum_nil, add_zero,
      Int.cast_natCast]
    rw [src_val_konst]


/-! ## The calls' specifications

Each of the two reductions in a round is read through its template's `soundness`; the
bit gadgets give per-bit equations, which the sums below turn back into the word
functional. -/

/-- The value of an integer combination under `σ`. -/
def plugVal (l : ZLC) (σ : ℕ → F) : F := (ZLC.toF l).eval σ

theorem plugVal_eq (c : ℤ) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    plugVal ⟨c, l⟩ σ = (c : F) + termsVal l σ := by
  simp only [plugVal, ZLC.toF, Xark.R1cs.LC.eval, termsVal, List.map_map, Function.comp_def]

theorem toF_lc_eval (s : Src) (i : ℕ) (σ : ℕ → F) :
    (ZLC.toF (s.lc i)).eval σ = s.bit σ i := by
  cases s with
  | var b => simp [Src.lc, Src.bit, ZLC.toF, Xark.R1cs.LC.eval]
  | konst w =>
    simp [Src.lc, Src.bit, ZLC.toF, Xark.R1cs.LC.eval]

/-- A word source's bit is `0` or `1` literally (not just in value). -/
theorem src_bit_eq (s : Src) (σ : ℕ → F)
    (h : ∀ i < 32, Xark.Templates.Add32.IsBit (s.bit σ i)) (i : ℕ) (hi : i < 32) :
    s.bit σ i = if (Src.val s σ).testBit i then 1 else 0 := by
  have hv : ∀ j < 32, (s.bit σ j).val ≤ 1 :=
    fun j hj => Xark.Templates.Add32.isBit_val (h j hj)
  have hiff := Xark.Sha256Spec.testBit_sum_range_word (fun j => (s.bit σ j).val) 32 hv i hi
  change s.bit σ i = if (∑ j ∈ Finset.range 32, (s.bit σ j).val * 2 ^ j).testBit i then 1 else 0
  exact Xark.Templates.Add32.bit_eq_testBit (h i hi) hiff

theorem sigma1Call_ins (vb : ℕ) (e : Src) (i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Xor3.template.ins ((sigma1Call vb e i).lift σ)
      = [e.bit σ ((i + 6) % 32), e.bit σ ((i + 11) % 32), e.bit σ ((i + 25) % 32)] := by
  rw [Xark.Templates.Xor3.ins_eq]
  simp [sigma1Call, Call.lift, Call.env, toF_lc_eval]

theorem sigma1Call_outs (vb : ℕ) (e : Src) (i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Xor3.template.outs ((sigma1Call vb e i).lift σ) = [σ (vb + 2 * i)] := by
  rw [Xark.Templates.Xor3.outs_eq]
  simp [sigma1Call, Call.lift, Call.env]

/-- The `xor3` call of `Σ₁` computes the parity of the three rotated bits. -/
theorem sigma1Call_spec (vb : ℕ) (e : Src) (i : ℕ) (σ : ℕ → F)
    (he : ∀ j < 32, Xark.Templates.Add32.IsBit (e.bit σ j))
    (hsat : Xark.Templates.Xor3.template.Sat ((sigma1Call vb e i).lift σ)) :
    σ (vb + 2 * i) = Xark.HashOps.natBit
      (((e.bit σ ((i + 6) % 32)).val + (e.bit σ ((i + 11) % 32)).val +
        (e.bit σ ((i + 25) % 32)).val) % 2) := by
  have hass : Xark.Templates.Xor3.Assumptions
      (Xark.Templates.Xor3.template.ins ((sigma1Call vb e i).lift σ)) := by
    rw [sigma1Call_ins]
    intro v hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact he _ (Nat.mod_lt _ (by norm_num))
  have h := Xark.Templates.Xor3.soundness _ hass hsat
  rw [Xark.Templates.Xor3.Spec, sigma1Call_outs, sigma1Call_ins] at h
  simpa using h

theorem sigma0Call_ins (vb : ℕ) (a : Src) (i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Xor3.template.ins ((sigma0Call vb a i).lift σ)
      = [a.bit σ ((i + 2) % 32), a.bit σ ((i + 13) % 32), a.bit σ ((i + 22) % 32)] := by
  rw [Xark.Templates.Xor3.ins_eq]
  simp [sigma0Call, Call.lift, Call.env, toF_lc_eval]

theorem sigma0Call_outs (vb : ℕ) (a : Src) (i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Xor3.template.outs ((sigma0Call vb a i).lift σ) = [σ (vb + 96 + 2 * i)] := by
  rw [Xark.Templates.Xor3.outs_eq]
  simp [sigma0Call, Call.lift, Call.env]

/-- The `xor3` call of `Σ₀` computes the parity of the three rotated bits. -/
theorem sigma0Call_spec (vb : ℕ) (a : Src) (i : ℕ) (σ : ℕ → F)
    (ha : ∀ j < 32, Xark.Templates.Add32.IsBit (a.bit σ j))
    (hsat : Xark.Templates.Xor3.template.Sat ((sigma0Call vb a i).lift σ)) :
    σ (vb + 96 + 2 * i) = Xark.HashOps.natBit
      (((a.bit σ ((i + 2) % 32)).val + (a.bit σ ((i + 13) % 32)).val +
        (a.bit σ ((i + 22) % 32)).val) % 2) := by
  have hass : Xark.Templates.Xor3.Assumptions
      (Xark.Templates.Xor3.template.ins ((sigma0Call vb a i).lift σ)) := by
    rw [sigma0Call_ins]
    intro v hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ha _ (Nat.mod_lt _ (by norm_num))
  have h := Xark.Templates.Xor3.soundness _ hass hsat
  rw [Xark.Templates.Xor3.Spec, sigma0Call_outs, sigma0Call_ins] at h
  simpa using h

theorem chCall_ins (vb : ℕ) (e f g : Src) (i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Ch.template.ins ((chCall vb e f g i).lift σ)
      = [e.bit σ i, f.bit σ i, g.bit σ i] := by
  rw [Xark.Templates.Ch.ins_eq]
  simp [chCall, Call.lift, Call.env, toF_lc_eval]

/-- The value of `Ch`'s output combination `g + w` on any assignment. -/
theorem ch_out_lc_eval (τ : TVar → F) :
    (({ const := 0, terms := [(1, TVar.plug 2), (1, TVar.wit 0)] } : LC).eval τ)
      = τ (.plug 2) + τ (.wit 0) := by
  simp [Xark.R1cs.LC.eval]

/-- `Ch`'s output is the affine combination `g + e·(f − g)`, i.e. `g`'s bit plus the
`ch` witness. -/
theorem chCall_outs (vb : ℕ) (e f g : Src) (i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Ch.template.outs ((chCall vb e f g i).lift σ)
      = [g.bit σ i + σ (vb + 64 + i)] := by
  change (chCall vb e f g i).t.outs ((chCall vb e f g i).lift σ)
      = [g.bit σ i + σ (vb + 64 + i)]
  rw [Call.outs]
  change List.map (fun l => (LC.bind l (chCall vb e f g i).env).eval σ)
      Xark.Templates.Ch.template.outputs = [g.bit σ i + σ (vb + 64 + i)]
  rw [Xark.Templates.Ch.outputs_eq]
  simp only [List.map_cons, List.map_nil]
  rw [Xark.R1cs.LC.eval_bind, ch_out_lc_eval]
  simp only [chCall, List.getD_cons_zero, List.getD_cons_succ, Call.env, toF_lc_eval,
    Xark.R1cs.LC.eval_var, Nat.add_zero]

theorem chCall_spec (vb : ℕ) (e f g : Src) (i : ℕ) (σ : ℕ → F) (hi : i < 32)
    (he : ∀ j < 32, Xark.Templates.Add32.IsBit (e.bit σ j))
    (hf : ∀ j < 32, Xark.Templates.Add32.IsBit (f.bit σ j))
    (hg : ∀ j < 32, Xark.Templates.Add32.IsBit (g.bit σ j))
    (hsat : Xark.Templates.Ch.template.Sat ((chCall vb e f g i).lift σ)) :
    g.bit σ i + σ (vb + 64 + i) = if e.bit σ i = 1 then f.bit σ i else g.bit σ i := by
  have hass : Xark.Templates.Ch.Assumptions
      (Xark.Templates.Ch.template.ins ((chCall vb e f g i).lift σ)) := by
    rw [chCall_ins]
    intro v hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact he i hi
    · exact hf i hi
    · exact hg i hi
  have h := Xark.Templates.Ch.soundness _ hass hsat
  rw [Xark.Templates.Ch.Spec, chCall_outs, chCall_ins] at h
  simpa using h

theorem majCall_ins (vb : ℕ) (a b c : Src) (i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Maj3.template.ins ((majCall vb a b c i).lift σ)
      = [a.bit σ i, b.bit σ i, c.bit σ i] := by
  rw [Xark.Templates.Maj3.ins_eq]
  simp [majCall, Call.lift, Call.env, toF_lc_eval]

theorem majCall_outs (vb : ℕ) (a b c : Src) (i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Maj3.template.outs ((majCall vb a b c i).lift σ) = [σ (vb + 160 + 2 * i)] := by
  rw [Xark.Templates.Maj3.outs_eq]
  simp [majCall, Call.lift, Call.env]

/-- The `maj3` call computes the majority of the three bits. -/
theorem majCall_spec (vb : ℕ) (a b c : Src) (i : ℕ) (σ : ℕ → F) (hi : i < 32)
    (ha : ∀ j < 32, Xark.Templates.Add32.IsBit (a.bit σ j))
    (hb : ∀ j < 32, Xark.Templates.Add32.IsBit (b.bit σ j))
    (hc : ∀ j < 32, Xark.Templates.Add32.IsBit (c.bit σ j))
    (hsat : Xark.Templates.Maj3.template.Sat ((majCall vb a b c i).lift σ)) :
    σ (vb + 160 + 2 * i) = Xark.HashOps.natBit
      (((a.bit σ i).val + (b.bit σ i).val + (c.bit σ i).val) / 2) := by
  have hass : Xark.Templates.Maj3.Assumptions
      (Xark.Templates.Maj3.template.ins ((majCall vb a b c i).lift σ)) := by
    rw [majCall_ins]
    intro v hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ha i hi
    · exact hb i hi
    · exact hc i hi
  have h := Xark.Templates.Maj3.soundness _ hass hsat
  rw [Xark.Templates.Maj3.Spec, majCall_outs, majCall_ins] at h
  simpa using h

/-- The `reduce::<35>` call's input is its plug. -/
theorem eReduceCall_ins (eOut : ℕ) (pl : ZLC) (σ : ℕ → F) :
    Xark.Templates.Reduce35.template.ins ((eReduceCall pl eOut).lift σ) = [plugVal pl σ] := by
  simp [Template.ins, Xark.Templates.Reduce35.inputs_eq, eReduceCall, Call.lift, Call.env,
    plugVal]

/-- The `reduce::<35>` call's 32 outputs are the `e'` bits. -/
theorem eReduceCall_outs (eOut : ℕ) (pl : ZLC) (σ : ℕ → F) :
    Xark.Templates.Reduce35.template.outs ((eReduceCall pl eOut).lift σ)
      = (List.range 32).map (fun i => σ (eOut + i)) := by
  simp [Template.outs, Xark.Templates.Reduce35.outputs_eq, Xark.Reduce.modelOutputs,
    eReduceCall, Call.lift, Call.env]

/-- The `reduce::<34>` call's input is its plug. -/
theorem aReduceCall_ins (aOut : ℕ) (pl : ZLC) (σ : ℕ → F) :
    Xark.Templates.Reduce34.template.ins ((aReduceCall pl aOut).lift σ) = [plugVal pl σ] := by
  simp [Template.ins, Xark.Templates.Reduce34.inputs_eq, aReduceCall, Call.lift, Call.env,
    plugVal]

/-- The `reduce::<34>` call's 32 outputs are the `a'` bits. -/
theorem aReduceCall_outs (aOut : ℕ) (pl : ZLC) (σ : ℕ → F) :
    Xark.Templates.Reduce34.template.outs ((aReduceCall pl aOut).lift σ)
      = (List.range 32).map (fun i => σ (aOut + i)) := by
  simp [Template.outs, Xark.Templates.Reduce34.outputs_eq, Xark.Reduce.modelOutputs,
    aReduceCall, Call.lift, Call.env]


/-! ## The per-bit gadgets as word functionals -/

/-- `natBit r`'s canonical value is `r` for `r < 2`. -/
theorem natBit_val {r : ℕ} (h : r < 2) : (Xark.HashOps.natBit r).val = r := by
  have h0 : r = 0 ∨ r = 1 := by omega
  rcases h0 with h0 | h0 <;> subst h0 <;> simp [Xark.HashOps.natBit, one_val]

/-- The `xor3` outputs of `Σ₁` sum (with weights `2ⁱ`) to `Σ₁`'s word value. -/
theorem sigma1_field_sum (vb : ℕ) (e : Src) (σ : ℕ → F)
    (he : ∀ j < 32, Xark.Templates.Add32.IsBit (e.bit σ j))
    (hσ : ∀ i < 32, σ (vb + 2 * i) = Xark.HashOps.natBit
      (((e.bit σ ((i + 6) % 32)).val + (e.bit σ ((i + 11) % 32)).val +
        (e.bit σ ((i + 25) % 32)).val) % 2)) :
    (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (vb + 2 * i))
      = ((Xark.Sha256Spec.bigSigma1Val (Src.val e σ) : ℕ) : F) := by
  rw [Xark.Templates.Add32.cast_sum (fun i => 2 ^ i) (fun i => σ (vb + 2 * i))
    (Finset.range 32)]
  have hN : (∑ i ∈ Finset.range 32, 2 ^ i * (σ (vb + 2 * i)).val)
      = Xark.Sha256Spec.bigSigma1Val (Src.val e σ) := by
    rw [Xark.Sha256Spec.bigSigma1Val, Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hvi : (σ (vb + 2 * i)).val
        = ((e.bit σ ((i + 6) % 32)).val + (e.bit σ ((i + 11) % 32)).val +
            (e.bit σ ((i + 25) % 32)).val) % 2 := by
      rw [hσ i hi']
      exact natBit_val (Nat.mod_lt _ (by norm_num))
    rw [hvi, Xark.Sha256Spec.bitVal_of_lt _ _ hi']
    have hpar : ((e.bit σ ((i + 6) % 32)).val + (e.bit σ ((i + 11) % 32)).val +
          (e.bit σ ((i + 25) % 32)).val) % 2
        = (if Xark.bigSigma1 (Xark.Sha256Spec.natWord (Src.val e σ)) ⟨i, hi'⟩
            then 1 else 0) := by
      have hbs : Xark.bigSigma1 (Xark.Sha256Spec.natWord (Src.val e σ))
          = Xark.Sha256Spec.xor3Word
              (Xark.rotr (Xark.Sha256Spec.natWord (Src.val e σ)) 6)
              (Xark.rotr (Xark.Sha256Spec.natWord (Src.val e σ)) 11)
              (Xark.rotr (Xark.Sha256Spec.natWord (Src.val e σ)) 25) := rfl
      rw [hbs, ← Xark.Sha256Spec.xor3_nat
        (Xark.rotr (Xark.Sha256Spec.natWord (Src.val e σ)) 6)
        (Xark.rotr (Xark.Sha256Spec.natWord (Src.val e σ)) 11)
        (Xark.rotr (Xark.Sha256Spec.natWord (Src.val e σ)) 25) ⟨i, hi'⟩]
      rw [src_bit_val_testBit e σ he ((i + 6) % 32) (Nat.mod_lt _ (by norm_num)),
        src_bit_val_testBit e σ he ((i + 11) % 32) (Nat.mod_lt _ (by norm_num)),
        src_bit_val_testBit e σ he ((i + 25) % 32) (Nat.mod_lt _ (by norm_num))]
      simp only [Xark.rotr, Xark.Sha256Spec.natWord]
      rfl
    rw [hpar, Nat.mul_comm]
  rw [hN]

/-- The `xor3` outputs of `Σ₀` sum (with weights `2ⁱ`) to `Σ₀`'s word value. -/
theorem sigma0_field_sum (vb : ℕ) (a : Src) (σ : ℕ → F)
    (ha : ∀ j < 32, Xark.Templates.Add32.IsBit (a.bit σ j))
    (hσ : ∀ i < 32, σ (vb + 96 + 2 * i) = Xark.HashOps.natBit
      (((a.bit σ ((i + 2) % 32)).val + (a.bit σ ((i + 13) % 32)).val +
        (a.bit σ ((i + 22) % 32)).val) % 2)) :
    (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (vb + 96 + 2 * i))
      = ((Xark.Sha256Spec.bigSigma0Val (Src.val a σ) : ℕ) : F) := by
  rw [Xark.Templates.Add32.cast_sum (fun i => 2 ^ i) (fun i => σ (vb + 96 + 2 * i))
    (Finset.range 32)]
  have hN : (∑ i ∈ Finset.range 32, 2 ^ i * (σ (vb + 96 + 2 * i)).val)
      = Xark.Sha256Spec.bigSigma0Val (Src.val a σ) := by
    rw [Xark.Sha256Spec.bigSigma0Val, Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hvi : (σ (vb + 96 + 2 * i)).val
        = ((a.bit σ ((i + 2) % 32)).val + (a.bit σ ((i + 13) % 32)).val +
            (a.bit σ ((i + 22) % 32)).val) % 2 := by
      rw [hσ i hi']
      exact natBit_val (Nat.mod_lt _ (by norm_num))
    rw [hvi, Xark.Sha256Spec.bitVal_of_lt _ _ hi']
    have hpar : ((a.bit σ ((i + 2) % 32)).val + (a.bit σ ((i + 13) % 32)).val +
          (a.bit σ ((i + 22) % 32)).val) % 2
        = (if Xark.bigSigma0 (Xark.Sha256Spec.natWord (Src.val a σ)) ⟨i, hi'⟩
            then 1 else 0) := by
      have hbs : Xark.bigSigma0 (Xark.Sha256Spec.natWord (Src.val a σ))
          = Xark.Sha256Spec.xor3Word
              (Xark.rotr (Xark.Sha256Spec.natWord (Src.val a σ)) 2)
              (Xark.rotr (Xark.Sha256Spec.natWord (Src.val a σ)) 13)
              (Xark.rotr (Xark.Sha256Spec.natWord (Src.val a σ)) 22) := rfl
      rw [hbs, ← Xark.Sha256Spec.xor3_nat
        (Xark.rotr (Xark.Sha256Spec.natWord (Src.val a σ)) 2)
        (Xark.rotr (Xark.Sha256Spec.natWord (Src.val a σ)) 13)
        (Xark.rotr (Xark.Sha256Spec.natWord (Src.val a σ)) 22) ⟨i, hi'⟩]
      rw [src_bit_val_testBit a σ ha ((i + 2) % 32) (Nat.mod_lt _ (by norm_num)),
        src_bit_val_testBit a σ ha ((i + 13) % 32) (Nat.mod_lt _ (by norm_num)),
        src_bit_val_testBit a σ ha ((i + 22) % 32) (Nat.mod_lt _ (by norm_num))]
      simp only [Xark.rotr, Xark.Sha256Spec.natWord]
      rfl
    rw [hpar, Nat.mul_comm]
  rw [hN]

/-- The `maj3` outputs sum (with weights `2ⁱ`) to `Maj`'s word value. -/
theorem maj_field_sum (vb : ℕ) (a b c : Src) (σ : ℕ → F)
    (ha : ∀ j < 32, Xark.Templates.Add32.IsBit (a.bit σ j))
    (hb : ∀ j < 32, Xark.Templates.Add32.IsBit (b.bit σ j))
    (hc : ∀ j < 32, Xark.Templates.Add32.IsBit (c.bit σ j))
    (hσ : ∀ i < 32, σ (vb + 160 + 2 * i) = Xark.HashOps.natBit
      (((a.bit σ i).val + (b.bit σ i).val + (c.bit σ i).val) / 2)) :
    (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (vb + 160 + 2 * i))
      = ((Xark.Sha256Spec.majVal (Src.val a σ) (Src.val b σ) (Src.val c σ) : ℕ) : F) := by
  rw [Xark.Templates.Add32.cast_sum (fun i => 2 ^ i) (fun i => σ (vb + 160 + 2 * i))
    (Finset.range 32)]
  have hN : (∑ i ∈ Finset.range 32, 2 ^ i * (σ (vb + 160 + 2 * i)).val)
      = Xark.Sha256Spec.majVal (Src.val a σ) (Src.val b σ) (Src.val c σ) := by
    rw [Xark.Sha256Spec.majVal, Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hvi : (σ (vb + 160 + 2 * i)).val
        = ((a.bit σ i).val + (b.bit σ i).val + (c.bit σ i).val) / 2 := by
      have h1 := Xark.Templates.Add32.isBit_val (ha i hi')
      have h2 := Xark.Templates.Add32.isBit_val (hb i hi')
      have h3 := Xark.Templates.Add32.isBit_val (hc i hi')
      rw [hσ i hi']
      exact natBit_val (by omega)
    rw [hvi, Xark.Sha256Spec.bitVal_of_lt _ _ hi']
    have hpar : ((a.bit σ i).val + (b.bit σ i).val + (c.bit σ i).val) / 2
        = (if Xark.Sha256Spec.majWord (Xark.Sha256Spec.natWord (Src.val a σ))
              (Xark.Sha256Spec.natWord (Src.val b σ))
              (Xark.Sha256Spec.natWord (Src.val c σ)) ⟨i, hi'⟩ then 1 else 0) := by
      rw [src_bit_val_testBit a σ ha i hi', src_bit_val_testBit b σ hb i hi',
        src_bit_val_testBit c σ hc i hi']
      rw [Xark.Sha256Spec.majWord_nat (Xark.Sha256Spec.natWord (Src.val a σ))
        (Xark.Sha256Spec.natWord (Src.val b σ))
        (Xark.Sha256Spec.natWord (Src.val c σ)) ⟨i, hi'⟩]
      simp only [Xark.Sha256Spec.natWord]
      rfl
    rw [hpar, Nat.mul_comm]
  rw [hN]

/-- The `ch` outputs (`g`'s bit plus the `ch` witness) sum to `Ch`'s word value. -/
theorem ch_contribution (vb : ℕ) (e f g : Src) (σ : ℕ → F)
    (he : ∀ j < 32, Xark.Templates.Add32.IsBit (e.bit σ j))
    (hf : ∀ j < 32, Xark.Templates.Add32.IsBit (f.bit σ j))
    (hg : ∀ j < 32, Xark.Templates.Add32.IsBit (g.bit σ j))
    (hσ : ∀ i < 32, g.bit σ i + σ (vb + 64 + i)
      = if e.bit σ i = 1 then f.bit σ i else g.bit σ i) :
    (srcConst g : F) + termsVal (srcTerms g) σ + termsVal (bitTermsOf (vb + 64) 1) σ
      = ((Xark.Sha256Spec.chVal (Src.val e σ) (Src.val f σ) (Src.val g σ) : ℕ) : F) := by
  have hN : (∑ i ∈ Finset.range 32,
        2 ^ i * (if e.bit σ i = 1 then f.bit σ i else g.bit σ i).val)
      = Xark.Sha256Spec.chVal (Src.val e σ) (Src.val f σ) (Src.val g σ) := by
    rw [Xark.Sha256Spec.chVal, Xark.Sha256Spec.wordNat_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hval : (if e.bit σ i = 1 then f.bit σ i else g.bit σ i).val
        = (if (Src.val e σ).testBit i then
             (if (Src.val f σ).testBit i then 1 else 0)
           else (if (Src.val g σ).testBit i then 1 else 0)) := by
      have hc : (e.bit σ i = 1) ↔ ((Src.val e σ).testBit i = true) := by
        rw [src_bit_eq e σ he i hi']
        by_cases hb : (Src.val e σ).testBit i <;> simp [hb]
      by_cases h : e.bit σ i = 1
      · have ht : (Src.val e σ).testBit i = true := hc.mp h
        rw [if_pos h, if_pos ht]
        exact src_bit_val_testBit f σ hf i hi'
      · have ht : ¬ ((Src.val e σ).testBit i = true) := fun hh => h (hc.mpr hh)
        rw [if_neg h, if_neg ht]
        exact src_bit_val_testBit g σ hg i hi'
    rw [hval, Xark.Sha256Spec.bitVal_of_lt _ _ hi']
    have hcw : (if (Xark.Sha256Spec.chWord (Xark.Sha256Spec.natWord (Src.val e σ))
          (Xark.Sha256Spec.natWord (Src.val f σ))
          (Xark.Sha256Spec.natWord (Src.val g σ))) ⟨i, hi'⟩ then 1 else 0)
        = (if (Src.val e σ).testBit i then
             (if (Src.val f σ).testBit i then 1 else 0)
           else (if (Src.val g σ).testBit i then 1 else 0)) := by
      by_cases h1 : (Src.val e σ).testBit i <;>
        by_cases h2 : (Src.val f σ).testBit i <;>
        by_cases h3 : (Src.val g σ).testBit i <;>
        simp [Xark.Sha256Spec.chWord_bit, Xark.Sha256Spec.natWord, h1, h2, h3]
    rw [hcw, Nat.mul_comm]
  have hcomb : (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * g.bit σ i)
      + (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (vb + 64 + i))
      = ((Xark.Sha256Spec.chVal (Src.val e σ) (Src.val f σ) (Src.val g σ) : ℕ) : F) := by
    have h1 : (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * g.bit σ i)
        + (∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (vb + 64 + i))
        = ∑ i ∈ Finset.range 32,
            (((2 ^ i : ℕ) : F) * g.bit σ i + ((2 ^ i : ℕ) : F) * σ (vb + 64 + i)) :=
      Finset.sum_add_distrib.symm
    have h2 : (∑ i ∈ Finset.range 32,
          (((2 ^ i : ℕ) : F) * g.bit σ i + ((2 ^ i : ℕ) : F) * σ (vb + 64 + i)))
        = ∑ i ∈ Finset.range 32,
            ((2 ^ i : ℕ) : F) * (if e.bit σ i = 1 then f.bit σ i else g.bit σ i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [← mul_add, hσ i (Finset.mem_range.mp hi)]
    have h3 : (∑ i ∈ Finset.range 32,
          ((2 ^ i : ℕ) : F) * (if e.bit σ i = 1 then f.bit σ i else g.bit σ i))
        = ((Xark.Sha256Spec.chVal (Src.val e σ) (Src.val f σ) (Src.val g σ) : ℕ) : F) := by
      rw [Xark.Templates.Add32.cast_sum (fun i => 2 ^ i)
        (fun i => if e.bit σ i = 1 then f.bit σ i else g.bit σ i) (Finset.range 32)]
      rw [hN]
    exact h1.trans (h2.trans h3)
  have hW : termsVal (bitTermsOf (vb + 64) 1) σ
      = ∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (vb + 64 + i) := by
    rw [termsVal_bitTermsOf]
    simp only [Nat.one_mul]
  rw [src_sum g σ, hW, ← src_field_val g σ]
  exact hcomb


/-! ## The reductions and the plugs -/

/-- A reduced word's value: the low 32 bits of its plug's value. -/
theorem reduce_out_value (base : ℕ) (p : F) (σ : ℕ → F)
    (hout : ∀ i < 32, σ (base + i) = Xark.Template.bitOf p i) :
    Src.val (.var base) σ = p.val % 2 ^ 32 := by
  have hbit : ∀ i < 32, (σ (base + i)).val = (if p.val.testBit i then 1 else 0) := by
    intro i hi
    rw [hout i hi]
    simp only [Xark.Template.bitOf]
    split
    · simpa using one_val
    · simp
  simp only [Src.val, Src.bit]
  rw [Finset.sum_congr rfl (fun i hi => by rw [hbit i (Finset.mem_range.mp hi)])]
  have h1 : ∑ i ∈ Finset.range 32, (if p.val.testBit i then 1 else 0) * 2 ^ i
      = ∑ i ∈ Finset.range 32, (if (p.val % 2 ^ 32).testBit i then 1 else 0) * 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.testBit_mod_two_pow]
    simp [Finset.mem_range.mp hi]
  have h3 : ∑ i ∈ Finset.range 32, (if (p.val % 2 ^ 32).testBit i then 1 else 0) * 2 ^ i
      = p.val % 2 ^ 32 :=
    Xark.Sha256Spec.sum_range_testBit_word (p.val % 2 ^ 32) 32 (Nat.mod_lt _ (by norm_num))
  exact h1.trans h3

/-- A reduced word's bits are bits. -/
theorem reduce_out_isBit (base : ℕ) (p : F) (σ : ℕ → F)
    (hout : ∀ i < 32, σ (base + i) = Xark.Template.bitOf p i) :
    ∀ i < 32, Xark.Templates.Add32.IsBit (σ (base + i)) := by
  intro i hi
  rw [hout i hi]
  simp only [Xark.Template.bitOf]
  split
  · exact Or.inr (by simp)
  · exact Or.inl (by simp)

/-- The value of the `e'` plug: `K + W + h + d + (Ch's g part + witnesses) + Σ₁`. -/
theorem ePlug_val (vb k : ℕ) (wC : ℤ) (wT : List (ℤ × ℕ)) (g h d : Src) (σ : ℕ → F) :
    plugVal (ePlug g h d wT wC k vb) σ
      = (k : F) + ((wC : F) + termsVal wT σ)
        + ((srcConst h : F) + termsVal (srcTerms h) σ)
        + ((srcConst d : F) + termsVal (srcTerms d) σ)
        + ((srcConst g : F) + termsVal (srcTerms g) σ)
        + termsVal (bitTermsOf (vb + 64) 1) σ
        + termsVal (bitTermsOf vb 2) σ := by
  rw [ePlug, plugVal_eq, termsVal_normTerms]
  simp only [termsVal_append]
  push_cast
  ring

/-- Negating every coefficient negates the value. -/
theorem termsVal_neg (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    termsVal (l.map (fun t => (-t.1, t.2))) σ = - termsVal l σ := by
  induction l with
  | nil => simp [termsVal_nil]
  | cons t ts ih =>
    rw [List.map_cons, termsVal_cons, termsVal_cons, ih]
    push_cast
    ring

/-- The value of the `a'` plug: `2³² − d + Σ₀ + Maj + e'`. -/
theorem aPlug_val (vb eOut : ℕ) (d : Src) (σ : ℕ → F) :
    plugVal (aPlug d vb eOut) σ
      = ((2 ^ 32 : ℤ) : F) - (srcConst d : F) - termsVal (srcTerms d) σ
        + termsVal (bitTermsOf (vb + 96) 2) σ
        + termsVal (bitTermsOf (vb + 160) 2) σ
        + termsVal (bitTermsOf eOut 1) σ := by
  rw [aPlug, plugVal_eq, termsVal_normTerms]
  simp only [termsVal_append, termsVal_neg]
  push_cast
  ring

/-- The reduced word's bits, as a weighted sum of its variables. -/
theorem eOut_field_val (eOut : ℕ) (σ : ℕ → F) :
    termsVal (bitTermsOf eOut 1) σ = ((Src.val (.var eOut) σ : ℕ) : F) := by
  rw [termsVal_bitTermsOf]
  simp only [Nat.one_mul]
  simpa only [Src.bit] using src_field_val (.var eOut) σ

/-- **The round relation.** From the round's 130 segments being satisfied, and the
working words (and `W[r]`, `K[r]`) being bits/bounded, the two reduced words `e'` and
`a'` are SHA-256's round sums, and all their bits are bits. -/
theorem roundBlock_sem (vb : ℕ) (e f g h a b c d : Src) (wT : List (ℤ × ℕ)) (wC : ℤ)
    (k : ℕ) (eOut aOut : ℕ) (W : ℕ) (σ : ℕ → F)
    (hsat : Xark.Circuit.Sat (roundBlock vb e f g h a b c d wT wC k eOut aOut) σ)
    (he : ∀ i < 32, Xark.Templates.Add32.IsBit (e.bit σ i))
    (hf : ∀ i < 32, Xark.Templates.Add32.IsBit (f.bit σ i))
    (hg : ∀ i < 32, Xark.Templates.Add32.IsBit (g.bit σ i))
    (hh : ∀ i < 32, Xark.Templates.Add32.IsBit (h.bit σ i))
    (ha : ∀ i < 32, Xark.Templates.Add32.IsBit (a.bit σ i))
    (hb : ∀ i < 32, Xark.Templates.Add32.IsBit (b.bit σ i))
    (hc : ∀ i < 32, Xark.Templates.Add32.IsBit (c.bit σ i))
    (hd : ∀ i < 32, Xark.Templates.Add32.IsBit (d.bit σ i))
    (hkl : k < 2 ^ 32)
    (hW : ((wC : F) + termsVal wT σ) = ((W : ℕ) : F)) (hWlt : W < 2 ^ 32) :
    Src.val (.var eOut) σ
        = (Src.val d σ + Src.val h σ + Xark.Sha256Spec.bigSigma1Val (Src.val e σ)
            + Xark.Sha256Spec.chVal (Src.val e σ) (Src.val f σ) (Src.val g σ)
            + k + W) % 2 ^ 32 ∧
      Src.val (.var aOut) σ
        = (Src.val (.var eOut) σ + 2 ^ 32 - Src.val d σ
            + Xark.Sha256Spec.bigSigma0Val (Src.val a σ)
            + Xark.Sha256Spec.majVal (Src.val a σ) (Src.val b σ) (Src.val c σ)) % 2 ^ 32 ∧
      (∀ i < 32, Xark.Templates.Add32.IsBit (σ (eOut + i)) ∧
        Xark.Templates.Add32.IsBit (σ (aOut + i))) := by
  -- membership of the round's calls
  have hmem1 : ∀ i < 32, Seg.call (sigma1Call vb e i) ∈
      roundBlock vb e f g h a b c d wT wC k eOut aOut := fun i hi =>
    List.mem_append_left _ (List.mem_map_of_mem (f := fun j => Seg.call (sigma1Call vb e j))
      (List.mem_range.mpr hi))
  have hmemCh : ∀ i < 32, Seg.call (chCall vb e f g i) ∈
      roundBlock vb e f g h a b c d wT wC k eOut aOut := fun i hi =>
    List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun j => Seg.call (chCall vb e f g j))
        (List.mem_range.mpr hi)))
  have hmem0 : ∀ i < 32, Seg.call (sigma0Call vb a i) ∈
      roundBlock vb e f g h a b c d wT wC k eOut aOut := fun i hi =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun j => Seg.call (sigma0Call vb a j))
        (List.mem_range.mpr hi))))
  have hmemM : ∀ i < 32, Seg.call (majCall vb a b c i) ∈
      roundBlock vb e f g h a b c d wT wC k eOut aOut := fun i hi =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _
        (List.mem_map_of_mem (f := fun j => Seg.call (majCall vb a b c j))
          (List.mem_range.mpr hi)))))
  have hmemE : Seg.call (eReduceCall (ePlug g h d wT wC k vb) eOut) ∈
      roundBlock vb e f g h a b c d wT wC k eOut aOut :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ List.mem_cons_self)))
  have hmemA : Seg.call (aReduceCall (aPlug d vb eOut) aOut) ∈
      roundBlock vb e f g h a b c d wT wC k eOut aOut :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  -- the bit gadgets
  have hs1 : ∀ i < 32, σ (vb + 2 * i) = Xark.HashOps.natBit
      (((e.bit σ ((i + 6) % 32)).val + (e.bit σ ((i + 11) % 32)).val +
        (e.bit σ ((i + 25) % 32)).val) % 2) := fun i hi =>
    sigma1Call_spec vb e i σ he (Xark.Circuit.sat_call (hmem1 i hi) hsat)
  have hs0 : ∀ i < 32, σ (vb + 96 + 2 * i) = Xark.HashOps.natBit
      (((a.bit σ ((i + 2) % 32)).val + (a.bit σ ((i + 13) % 32)).val +
        (a.bit σ ((i + 22) % 32)).val) % 2) := fun i hi =>
    sigma0Call_spec vb a i σ ha (Xark.Circuit.sat_call (hmem0 i hi) hsat)
  have hch : ∀ i < 32, g.bit σ i + σ (vb + 64 + i)
      = if e.bit σ i = 1 then f.bit σ i else g.bit σ i := fun i hi =>
    chCall_spec vb e f g i σ hi he hf hg (Xark.Circuit.sat_call (hmemCh i hi) hsat)
  have hmj : ∀ i < 32, σ (vb + 160 + 2 * i) = Xark.HashOps.natBit
      (((a.bit σ i).val + (b.bit σ i).val + (c.bit σ i).val) / 2) := fun i hi =>
    majCall_spec vb a b c i σ hi ha hb hc (Xark.Circuit.sat_call (hmemM i hi) hsat)
  -- the two reductions
  have hspecE := Xark.Templates.Reduce35.soundness _
    (Xark.Circuit.sat_call hmemE hsat)
  simp only [Xark.Templates.Reduce35.Spec, Xark.Reduce.SpecAt, eReduceCall_ins,
    eReduceCall_outs] at hspecE
  obtain ⟨-, hEouts⟩ := hspecE
  have hEout : ∀ i < 32,
      σ (eOut + i) = Xark.Template.bitOf (plugVal (ePlug g h d wT wC k vb) σ) i := by
    intro i hi
    have hget := congrArg (fun l : List F => l.getD i 0) hEouts
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hi,
      Option.map_some, Option.getD_some] at hget
    exact hget
  have hspecA := Xark.Templates.Reduce34.soundness _
    (Xark.Circuit.sat_call hmemA hsat)
  simp only [Xark.Templates.Reduce34.Spec, Xark.Reduce.SpecAt, aReduceCall_ins,
    aReduceCall_outs] at hspecA
  obtain ⟨-, hAouts⟩ := hspecA
  have hAout : ∀ i < 32,
      σ (aOut + i) = Xark.Template.bitOf (plugVal (aPlug d vb eOut) σ) i := by
    intro i hi
    have hget := congrArg (fun l : List F => l.getD i 0) hAouts
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hi,
      Option.map_some, Option.getD_some] at hget
    exact hget
  -- the plug values
  have hdN : Src.val d σ < 2 ^ 32 := src_val_lt d σ hd
  have hdNle : Src.val d σ ≤ 2 ^ 32 := le_of_lt hdN
  let T : ℕ := Src.val d σ + Src.val h σ + Xark.Sha256Spec.bigSigma1Val (Src.val e σ)
    + Xark.Sha256Spec.chVal (Src.val e σ) (Src.val f σ) (Src.val g σ) + k + W
  have hTlt : T < 2 ^ 35 := by
    have h1 : Src.val d σ < 2 ^ 32 := hdN
    have h2 : Src.val h σ < 2 ^ 32 := src_val_lt h σ hh
    have h3 : Xark.Sha256Spec.bigSigma1Val (Src.val e σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    have h4 : Xark.Sha256Spec.chVal (Src.val e σ) (Src.val f σ) (Src.val g σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    dsimp only [T]
    omega
  have hpE : plugVal (ePlug g h d wT wC k vb) σ = ((T : ℕ) : F) := by
    have hchV := ch_contribution vb e f g σ he hf hg hch
    have hs1V : termsVal (bitTermsOf vb 2) σ
        = ((Xark.Sha256Spec.bigSigma1Val (Src.val e σ) : ℕ) : F) := by
      rw [termsVal_bitTermsOf]
      exact sigma1_field_sum vb e σ he hs1
    rw [ePlug_val, hW, hs1V]
    dsimp only [T]
    push_cast
    linear_combination hchV + src_sum h σ + src_sum d σ
  let X : ℕ := 2 ^ 32 - Src.val d σ + Src.val (.var eOut) σ
    + Xark.Sha256Spec.bigSigma0Val (Src.val a σ)
    + Xark.Sha256Spec.majVal (Src.val a σ) (Src.val b σ) (Src.val c σ)
  have hXlt : X < 2 ^ 34 := by
    have h0 : Src.val (.var eOut) σ < 2 ^ 32 :=
      src_val_lt (.var eOut) σ (fun i hi => reduce_out_isBit eOut _ σ hEout i hi)
    have h1 : Xark.Sha256Spec.bigSigma0Val (Src.val a σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    have h2 : Xark.Sha256Spec.majVal (Src.val a σ) (Src.val b σ) (Src.val c σ) < 2 ^ 32 :=
      Xark.Sha256Spec.wordNat_lt _
    dsimp only [X]
    omega
  have hpA : plugVal (aPlug d vb eOut) σ = ((X : ℕ) : F) := by
    have hs0V := sigma0_field_sum vb a σ ha hs0
    have hmjV := maj_field_sum vb a b c σ ha hb hc hmj
    rw [aPlug_val]
    have hdsub : ((2 ^ 32 : ℤ) : F) - (srcConst d : F) - termsVal (srcTerms d) σ
        = ((2 ^ 32 - Src.val d σ : ℕ) : F) := by
      have hs := src_sum d σ
      rw [show ((2 ^ 32 : ℤ) : F) - (srcConst d : F) - termsVal (srcTerms d) σ
          = ((2 ^ 32 : ℤ) : F) - ((srcConst d : F) + termsVal (srcTerms d) σ) by ring]
      rw [hs, Nat.cast_sub hdNle]
      push_cast
      ring
    rw [hdsub, eOut_field_val eOut σ, termsVal_bitTermsOf (vb + 96) 2,
      termsVal_bitTermsOf (vb + 160) 2]
    rw [hs0V, hmjV]
    dsimp only [X]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [reduce_out_value eOut _ σ hEout]
    have hpv : (plugVal (ePlug g h d wT wC k vb) σ).val = T := by
      rw [hpE, ZMod.val_natCast_of_lt (lt_of_lt_of_le hTlt
        (le_of_lt (Xark.Templates.ToBits.two_pow_lt_r' (n := 35) (by norm_num))))]
    rw [hpv]
  · rw [reduce_out_value aOut _ σ hAout]
    have hpv : (plugVal (aPlug d vb eOut) σ).val = X := by
      rw [hpA, ZMod.val_natCast_of_lt (lt_of_lt_of_le hXlt
        (le_of_lt (Xark.Templates.ToBits.two_pow_lt_r' (n := 34) (by norm_num))))]
    rw [hpv]
    have hcomm : 2 ^ 32 - Src.val d σ + Src.val (.var eOut) σ
        = Src.val (.var eOut) σ + 2 ^ 32 - Src.val d σ := by omega
    dsimp only [X]
    rw [hcomm]
  · intro i hi
    exact ⟨reduce_out_isBit eOut _ σ hEout i hi, reduce_out_isBit aOut _ σ hAout i hi⟩

/-- Every entry of the round-constant table is below `2³²`. -/
theorem KList_lt : ∀ x ∈ Xark.Sha256Spec.KList, x < 2 ^ 32 := by
  decide

/-- The round constant is below `2³²`. -/
theorem K_lt (t : ℕ) : Xark.Sha256Spec.K t < 2 ^ 32 := by
  rw [Xark.Sha256Spec.K, List.getD_eq_getElem?_getD]
  cases h : Xark.Sha256Spec.KList[t]? with
  | none => simp
  | some x =>
    have hx : x ∈ Xark.Sha256Spec.KList := List.mem_of_getElem? h
    simp only [Option.getD_some]
    exact KList_lt x hx

/-- **The round relation for round `r`** (`2 ≤ r ≤ 61`). `W` is the value of the schedule
word `W[r]`, with `hW` saying the `wPlugLC r` plug evaluates to it and `hWlt` its bound.
From the 130 segments being satisfied and the eight working words being bits, `e'` and
`a'` are SHA-256's round sums, and all their bits are bits. -/
theorem round_sem (r : ℕ) (_hr : 2 ≤ r) (_hr' : r ≤ 61) (σ : ℕ → F) (W : ℕ)
    (hsat : Xark.Circuit.Sat (xround r) σ)
    (hbits : ∀ s ∈ [eSrc ((r : ℤ) - 1), eSrc ((r : ℤ) - 2), eSrc ((r : ℤ) - 3),
        eSrc ((r : ℤ) - 4), aSrc ((r : ℤ) - 1), aSrc ((r : ℤ) - 2), aSrc ((r : ℤ) - 3),
        aSrc ((r : ℤ) - 4)], ∀ i < 32, Xark.Templates.Add32.IsBit (s.bit σ i))
    (hW : (((wPlugLC r).const : F) + termsVal (wPlugLC r).terms σ) = ((W : ℕ) : F))
    (hWlt : W < 2 ^ 32) :
    Src.val (.var (vbase r + 224)) σ
        = (Src.val (aSrc ((r : ℤ) - 4)) σ + Src.val (eSrc ((r : ℤ) - 4)) σ
            + Xark.Sha256Spec.bigSigma1Val (Src.val (eSrc ((r : ℤ) - 1)) σ)
            + Xark.Sha256Spec.chVal (Src.val (eSrc ((r : ℤ) - 1)) σ)
                (Src.val (eSrc ((r : ℤ) - 2)) σ) (Src.val (eSrc ((r : ℤ) - 3)) σ)
            + Xark.Sha256Spec.K r + W) % 2 ^ 32 ∧
      Src.val (.var (vbase r + 293)) σ
        = (Src.val (.var (vbase r + 224)) σ + 2 ^ 32 - Src.val (aSrc ((r : ℤ) - 4)) σ
            + Xark.Sha256Spec.bigSigma0Val (Src.val (aSrc ((r : ℤ) - 1)) σ)
            + Xark.Sha256Spec.majVal (Src.val (aSrc ((r : ℤ) - 1)) σ)
                (Src.val (aSrc ((r : ℤ) - 2)) σ) (Src.val (aSrc ((r : ℤ) - 3)) σ)) % 2 ^ 32 ∧
      (∀ i < 32, Xark.Templates.Add32.IsBit (σ (vbase r + 224 + i)) ∧
        Xark.Templates.Add32.IsBit (σ (vbase r + 293 + i))) :=
  roundBlock_sem (vbase r) (eSrc ((r : ℤ) - 1)) (eSrc ((r : ℤ) - 2)) (eSrc ((r : ℤ) - 3))
    (eSrc ((r : ℤ) - 4)) (aSrc ((r : ℤ) - 1)) (aSrc ((r : ℤ) - 2)) (aSrc ((r : ℤ) - 3))
    (aSrc ((r : ℤ) - 4)) (wPlugLC r).terms (wPlugLC r).const (Xark.Sha256Spec.K r)
    (vbase r + 224) (vbase r + 293) W σ hsat
    (hbits _ (by simp)) (hbits _ (by simp)) (hbits _ (by simp)) (hbits _ (by simp))
    (hbits _ (by simp)) (hbits _ (by simp)) (hbits _ (by simp)) (hbits _ (by simp))
    (K_lt r) hW hWlt

/-! ## The model checks -/

/-- **The model check for round 20**: its exported segments are `xround 20`. -/
theorem xround_eq_20 :
    ((List.range 130).map fun j => xseg (segStart 20 + j)) = xround 20 := by
  decide +kernel

/-- **The model check for round 7** (`W[7]` is a message word, not a schedule word). -/
theorem xround_eq_7 :
    ((List.range 130).map fun j => xseg (segStart 7 + j)) = xround 7 := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
