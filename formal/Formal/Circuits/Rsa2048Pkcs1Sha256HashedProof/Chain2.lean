/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Chain
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Special
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Special2
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.SpecialChecks
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks0
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks1
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks2
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks3
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks4
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks5

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# Discharging the SHA-256 chain's remaining hypotheses

`Chain.xstate64_eq_rounds` leaves three round steps and the bit-ness of every working word
as hypotheses: rounds 0, 1 and 62 are not regular rounds (`Special.round0_sem`,
`Special2.round1_sem`, `Special2.round62_sem` model them), and the words the chain reads
must be known to be bits for the reductions' soundness. This file supplies both.

* `xstate0_step`, `xstate1_step`, `xstate62_step` are the three missing round steps, in
  the shape `Chain.xstate_step` takes them: the model's `e'`/`a'` sums regrouped so that
  `Xark.Sha256Spec.round`'s `t1 = (d + T1) % 2³²` and `a' = (t1 + t2) % 2³²` come out.
  The `Sat` of each model is a window of the export (`SpecialChecks.round0_eq`,
  `round1_eq`, `round62_eq`); round 62 additionally needs the raw `W[62]` sum
  (`Special2.w62Raw_sem`), because its `e'` plug carries the unreduced schedule word while
  `round` reads the reduced one — one `Chain.add_mod_mod_right` bridges that.
* `xbits_all` is the strong induction through the rounds: round 0's two reductions give the
  IV's successors, rounds `1..61` give every later word (`round1_sem`, `round_sem`), and
  each model's output bits are the induction's next step.
* `xstate64_eq_rounds_uncond` feeds the three steps and `xbits_all` to
  `Chain.xstate64_eq_rounds`, leaving no hypothesis but the circuit's satisfaction.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Templates.Add32 (IsBit)

-- `Src.val` is a 32-term `Finset` sum; keep it opaque to unification, as in `Chain.lean`.
attribute [local irreducible] Src.val

/-! ## Word sources at the IV lanes and at the first rounds -/

/-- The `a`-chain word `0` is the round's first variable word. -/
theorem aSrc_zero : aSrc (0 : ℤ) = Src.var (aBaseOf 0) := by
  simp only [aSrc, if_pos (le_refl (0 : ℤ))]

/-- The `e`-chain word `0` is the round's first variable word. -/
theorem eSrc_zero : eSrc (0 : ℤ) = Src.var (eBaseOf 0) := by
  simp only [eSrc, if_pos (le_refl (0 : ℤ))]

/-- The `a`-chain word `1` is round 1's variable word. -/
theorem aSrc_one : aSrc (1 : ℤ) = Src.var (aBaseOf 1) := by
  simp only [aSrc, if_pos (by norm_num : (0 : ℤ) ≤ 1)]

/-- The `e`-chain word `1` is round 1's variable word. -/
theorem eSrc_one : eSrc (1 : ℤ) = Src.var (eBaseOf 1) := by
  simp only [eSrc, if_pos (by norm_num : (0 : ℤ) ≤ 1)]

/-- `aSrc` at a nonnegative index is the round's variable word. -/
theorem aSrc_of_nonneg {k : ℤ} (hk : 0 ≤ k) : aSrc k = Src.var (aBaseOf k) := by
  rw [aSrc, if_pos hk]

/-- `eSrc` at a nonnegative index is the round's variable word. -/
theorem eSrc_of_nonneg {k : ℤ} (hk : 0 ≤ k) : eSrc k = Src.var (eBaseOf k) := by
  rw [eSrc, if_pos hk]

/-- Round 62's `a'` word (the `reduce::<36>` shifted its base to `spA62Base`). -/
theorem aSrc_62 : aSrc (62 : ℤ) = Src.var spA62Base := by
  rw [aSrc, if_pos (by norm_num : (0 : ℤ) ≤ 62)]
  rfl

/-- Round 62's `e'` word. -/
theorem eSrc_62 : eSrc (62 : ℤ) = Src.var spE62Base := by
  rw [eSrc, if_pos (by norm_num : (0 : ℤ) ≤ 62)]
  rfl

/-- The IV's `a`-lane words, as `aSrc` reads them at negative indices. -/
theorem aSrc_neg1 : aSrc (-1) = Src.konst (ivWord 0) := by
  rw [aSrc, if_neg (by norm_num)]
  rfl

theorem aSrc_neg2 : aSrc (-2) = Src.konst (ivWord 1) := by
  rw [aSrc, if_neg (by norm_num)]
  rfl

theorem aSrc_neg3 : aSrc (-3) = Src.konst (ivWord 2) := by
  rw [aSrc, if_neg (by norm_num)]
  rfl

/-- The IV's `e`-lane words, as `eSrc` reads them at negative indices. -/
theorem eSrc_neg1 : eSrc (-1) = Src.konst (ivWord 4) := by
  rw [eSrc, if_neg (by norm_num)]
  rfl

theorem eSrc_neg2 : eSrc (-2) = Src.konst (ivWord 5) := by
  rw [eSrc, if_neg (by norm_num)]
  rfl

theorem eSrc_neg3 : eSrc (-3) = Src.konst (ivWord 6) := by
  rw [eSrc, if_neg (by norm_num)]
  rfl

/-! ## The working words of a regular round, from the induction -/

/-- `eSrc` at an index below the induction variable is a bit word. -/
theorem eSrc_isBit_lt (σ : ℕ → F) (n : ℕ)
    (hb : ∀ m : ℕ, m < n →
      (∀ i < 32, IsBit (σ (eBaseOf ((m : ℕ) : ℤ) + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf ((m : ℕ) : ℤ) + i)))) :
    ∀ (k : ℤ), k < (n : ℤ) → ∀ i < 32, IsBit ((eSrc k).bit σ i) := by
  intro k hkn i hi
  by_cases hk0 : 0 ≤ k
  · rw [eSrc, if_pos hk0]
    have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    have hlt : k.toNat < n := by omega
    simpa only [Src.bit, hcast] using (hb k.toNat hlt).1 i hi
  · rw [eSrc, if_neg hk0]
    exact Src.isBit_bit_konst _ i σ

/-- `aSrc` at an index below the induction variable is a bit word. -/
theorem aSrc_isBit_lt (σ : ℕ → F) (n : ℕ)
    (hb : ∀ m : ℕ, m < n →
      (∀ i < 32, IsBit (σ (eBaseOf ((m : ℕ) : ℤ) + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf ((m : ℕ) : ℤ) + i)))) :
    ∀ (k : ℤ), k < (n : ℤ) → ∀ i < 32, IsBit ((aSrc k).bit σ i) := by
  intro k hkn i hi
  by_cases hk0 : 0 ≤ k
  · rw [aSrc, if_pos hk0]
    have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    have hlt : k.toNat < n := by omega
    simpa only [Src.bit, hcast] using (hb k.toNat hlt).2 i hi
  · rw [aSrc, if_neg hk0]
    exact Src.isBit_bit_konst _ i σ

/-! ## Round 0 -/

/-- **Round 0 of the chain.** Everything in its `e'` plug is a constant except `W[0]`, so
`Special.round0_sem` gives both new words; `round_e_of`/`round_a_of` put them in the form
`Xark.Sha256Spec.round` names. -/
theorem xstate0_step (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xstate σ 1 = Xark.Sha256Spec.round (xstate σ 0) (Xark.Sha256Spec.K 0) (xWround σ 0) := by
  have hsat : Sat round0Segs σ := sat_of_window round0_eq h
  obtain ⟨hE, hA, -, -⟩ := round0_sem σ hsat (xW_lt 0 (by norm_num) σ h)
  rw [xstate_of_pos σ (by norm_num) (by norm_num), xstate_zero, initState_H0,
    xWround_of_lt σ (by norm_num)]
  rw [show ((1 : ℕ) : ℤ) - 1 = (0 : ℤ) from by norm_num,
      show ((1 : ℕ) : ℤ) - 2 = (-1 : ℤ) from by norm_num,
      show ((1 : ℕ) : ℤ) - 3 = (-2 : ℤ) from by norm_num,
      show ((1 : ℕ) : ℤ) - 4 = (-3 : ℤ) from by norm_num]
  rw [aSrc_zero, eSrc_zero, aSrc_neg1, aSrc_neg2, aSrc_neg3, eSrc_neg1, eSrc_neg2, eSrc_neg3,
    src_val_konst_iv 0 (by norm_num) σ, src_val_konst_iv 1 (by norm_num) σ,
    src_val_konst_iv 2 (by norm_num) σ, src_val_konst_iv 4 (by norm_num) σ,
    src_val_konst_iv 5 (by norm_num) σ, src_val_konst_iv 6 (by norm_num) σ]
  simp only [Xark.Sha256Spec.round]
  set E : ℕ := Src.val (Src.var (eBaseOf 0)) σ
  set S1 : ℕ := Xark.Sha256Spec.bigSigma1Val (ivWord 4)
  set C : ℕ := Xark.Sha256Spec.chVal (ivWord 4) (ivWord 5) (ivWord 6)
  set S0 : ℕ := Xark.Sha256Spec.bigSigma0Val (ivWord 0)
  set Mj : ℕ := Xark.Sha256Spec.majVal (ivWord 0) (ivWord 1) (ivWord 2)
  set W : ℕ := xW σ 0
  have hE' : E = (ivWord 3 + (ivWord 7 + S1 + C + Xark.Sha256Spec.K 0 + W)) % 2 ^ 32 := by
    rw [hE]; congr 1; ring
  have hD : ivWord 3 < 2 ^ 32 := ivWord_lt 3 (by norm_num)
  rw [hA, hE', Xark.Sha256Spec.State.mk.injEq]
  exact ⟨round_a_of (ivWord 3) (ivWord 7 + S1 + C + Xark.Sha256Spec.K 0 + W) S0 Mj hD,
    rfl, rfl, rfl,
    (round_e_of (ivWord 3) (ivWord 7 + S1 + C + Xark.Sha256Spec.K 0 + W)).symm,
    rfl, rfl, rfl⟩

/-- `eBaseOf` at a regular round, as `round_sem`'s base. -/
theorem eBaseOf_nat (r : ℕ) (h2 : 2 ≤ r) : eBaseOf ((r : ℕ) : ℤ) = vbase r + 224 := by
  rw [eBaseOf, if_pos (by exact_mod_cast h2), Int.toNat_natCast]

/-- `aBaseOf` at a regular round, as `round_sem`'s base. -/
theorem aBaseOf_nat (r : ℕ) (h2 : 2 ≤ r) (h62 : r ≠ 62) :
    aBaseOf ((r : ℕ) : ℤ) = vbase r + 293 := by
  rw [aBaseOf, if_neg (by exact_mod_cast h62), if_pos (by exact_mod_cast h2),
    Int.toNat_natCast]

/-! ## Every working word is a bit word -/

/-- **The chain's words are bit words.** Strong induction over the rounds: round 0's two
reductions (`round0_sem`) give `e'₀`, `a'₀`; round 1's (`round1_sem`) give `e'₁`, `a'₁`;
rounds `n ≥ 2` are regular (`round_sem`), whose output bits are the next step. Each model's
`Sat` is its window of the export (`SpecialChecks`). -/
theorem xbits_all (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    ∀ j : ℤ, 0 ≤ j → j < 62 →
      (∀ i < 32, IsBit (σ (eBaseOf j + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf j + i))) := by
  intro j hj0 hj62
  have key : ∀ n : ℕ, n < 62 →
      (∀ i < 32, IsBit (σ (eBaseOf ((n : ℕ) : ℤ) + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf ((n : ℕ) : ℤ) + i))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h0 : n = 0
      · subst h0
        have hsat : Sat round0Segs σ := sat_of_window round0_eq h
        obtain ⟨-, -, hE, hA⟩ := round0_sem σ hsat (xW_lt 0 (by norm_num) σ h)
        simpa using ⟨hE, hA⟩
      · by_cases h1 : n = 1
        · subst h1
          have hb0 := ih 0 (by norm_num) (by norm_num)
          have hsat : Sat round1Segs σ := sat_of_window round1_eq h
          obtain ⟨-, -, hE, hA⟩ :=
            round1_sem σ hsat hb0.1 hb0.2 (xW_lt 1 (by norm_num) σ h)
          simpa using ⟨hE, hA⟩
        · have h2 : 2 ≤ n := by omega
          have hn61 : n ≤ 61 := by omega
          have hb : ∀ m : ℕ, m < n →
              (∀ i < 32, IsBit (σ (eBaseOf ((m : ℕ) : ℤ) + i))) ∧
              (∀ i < 32, IsBit (σ (aBaseOf ((m : ℕ) : ℤ) + i))) :=
            fun m hm => ih m hm (by omega)
          have hsat : Sat (xround n) σ := xround_sat n h2 hn61 σ h
          have hbits : ∀ s ∈ [eSrc ((n : ℤ) - 1), eSrc ((n : ℤ) - 2),
              eSrc ((n : ℤ) - 3), eSrc ((n : ℤ) - 4), aSrc ((n : ℤ) - 1),
              aSrc ((n : ℤ) - 2), aSrc ((n : ℤ) - 3), aSrc ((n : ℤ) - 4)],
              ∀ i < 32, IsBit (s.bit σ i) := by
            intro s hs i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
            rcases hs with h' | h' | h' | h' | h' | h' | h' | h'
            · rw [h']; exact eSrc_isBit_lt σ n hb ((n : ℤ) - 1) (by omega) i hi
            · rw [h']; exact eSrc_isBit_lt σ n hb ((n : ℤ) - 2) (by omega) i hi
            · rw [h']; exact eSrc_isBit_lt σ n hb ((n : ℤ) - 3) (by omega) i hi
            · rw [h']; exact eSrc_isBit_lt σ n hb ((n : ℤ) - 4) (by omega) i hi
            · rw [h']; exact aSrc_isBit_lt σ n hb ((n : ℤ) - 1) (by omega) i hi
            · rw [h']; exact aSrc_isBit_lt σ n hb ((n : ℤ) - 2) (by omega) i hi
            · rw [h']; exact aSrc_isBit_lt σ n hb ((n : ℤ) - 3) (by omega) i hi
            · rw [h']; exact aSrc_isBit_lt σ n hb ((n : ℤ) - 4) (by omega) i hi
          obtain ⟨-, -, hout⟩ :=
            round_sem n h2 hn61 σ (xW σ n) hsat hbits (wPlugLC_field n σ) (xW_lt n hn σ h)
          rw [eBaseOf_nat n h2, aBaseOf_nat n h2 (by omega)]
          exact ⟨fun i hi => (hout i hi).1, fun i hi => (hout i hi).2⟩
  have hcast : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
  have hlt : j.toNat < 62 := by
    have h1 : ((j.toNat : ℕ) : ℤ) < 62 := by rw [hcast]; exact hj62
    exact_mod_cast h1
  simpa only [hcast] using key j.toNat hlt

/-! ## Round 1 -/

/-- **Round 1 of the chain.** `Special2.round1_sem` gives both new words; the constants are
the IV's `e`/`f` and `a`/`b` lanes, and the same two regroups as round 0 finish it. -/
theorem xstate1_step (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xstate σ 2 = Xark.Sha256Spec.round (xstate σ 1) (Xark.Sha256Spec.K 1) (xWround σ 1) := by
  have hb := xbits_all σ h
  have hb0 := hb 0 (by norm_num) (by norm_num)
  obtain ⟨hE, hA, -, -⟩ :=
    round1_sem σ (sat_of_window round1_eq h) hb0.1 hb0.2 (xW_lt 1 (by norm_num) σ h)
  rw [xstate_of_pos σ (by norm_num) (by norm_num),
    xstate_of_pos σ (by norm_num) (by norm_num), xWround_of_lt σ (by norm_num)]
  rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℤ) from by norm_num,
      show ((2 : ℕ) : ℤ) - 2 = (0 : ℤ) from by norm_num,
      show ((2 : ℕ) : ℤ) - 3 = (-1 : ℤ) from by norm_num,
      show ((2 : ℕ) : ℤ) - 4 = (-2 : ℤ) from by norm_num,
      show ((1 : ℕ) : ℤ) - 1 = (0 : ℤ) from by norm_num,
      show ((1 : ℕ) : ℤ) - 2 = (-1 : ℤ) from by norm_num,
      show ((1 : ℕ) : ℤ) - 3 = (-2 : ℤ) from by norm_num,
      show ((1 : ℕ) : ℤ) - 4 = (-3 : ℤ) from by norm_num]
  rw [aSrc_one, eSrc_one, aSrc_zero, eSrc_zero, aSrc_neg1, aSrc_neg2, aSrc_neg3,
    eSrc_neg1, eSrc_neg2, eSrc_neg3,
    src_val_konst_iv 0 (by norm_num) σ, src_val_konst_iv 1 (by norm_num) σ,
    src_val_konst_iv 2 (by norm_num) σ, src_val_konst_iv 4 (by norm_num) σ,
    src_val_konst_iv 5 (by norm_num) σ, src_val_konst_iv 6 (by norm_num) σ]
  simp only [Xark.Sha256Spec.round]
  set A0 : ℕ := Src.val (Src.var (aBaseOf 0)) σ
  set E0 : ℕ := Src.val (Src.var (eBaseOf 0)) σ
  set S1 : ℕ := Xark.Sha256Spec.bigSigma1Val E0
  set C : ℕ := Xark.Sha256Spec.chVal E0 (ivWord 4) (ivWord 5)
  set S0 : ℕ := Xark.Sha256Spec.bigSigma0Val A0
  set Mj : ℕ := Xark.Sha256Spec.majVal A0 (ivWord 0) (ivWord 1)
  set W : ℕ := xW σ 1
  have hE' : Src.val (Src.var (eBaseOf 1)) σ
      = (ivWord 2 + (ivWord 6 + S1 + C + Xark.Sha256Spec.K 1 + W)) % 2 ^ 32 := by
    have hsum : Xark.Sha256Spec.K 1 + ivWord 2 + S1 + C + ivWord 6 + W
        = ivWord 2 + (ivWord 6 + S1 + C + Xark.Sha256Spec.K 1 + W) := by ring
    rw [hE, hsum]
  have hD : ivWord 2 < 2 ^ 32 := ivWord_lt 2 (by norm_num)
  rw [hA, hE', Xark.Sha256Spec.State.mk.injEq]
  exact ⟨round_a_of (ivWord 2) (ivWord 6 + S1 + C + Xark.Sha256Spec.K 1 + W) S0 Mj hD,
    rfl, rfl, rfl,
    (round_e_of (ivWord 2) (ivWord 6 + S1 + C + Xark.Sha256Spec.K 1 + W)).symm,
    rfl, rfl, rfl⟩

/-! ## Round 62 -/

/-- **Round 62 of the chain.** `Special2.round62_sem` gives both new words, with the raw
`W[62]` sum in the `e'` plug. `Xark.Sha256Spec.round` reads that word reduced, so the only
bridge is `Chain.add_mod_mod_right`: the two sums have the same residue, which is all
`round`'s `t1` looks at. -/
theorem xstate62_step (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xstate σ 63 = Xark.Sha256Spec.round (xstate σ 62) (Xark.Sha256Spec.K 62) (xWround σ 62) := by
  have hb := xbits_all σ h
  have hb58 := hb 58 (by norm_num) (by norm_num)
  have hb59 := hb 59 (by norm_num) (by norm_num)
  have hb60 := hb 60 (by norm_num) (by norm_num)
  have hb61 := hb 61 (by norm_num) (by norm_num)
  have hW : spTermsVal spW62RawTerms σ = ((xW62raw σ : ℕ) : F) := by
    simpa only [spW62Val, xW62raw] using
      w62Raw_sem σ (sat_of_window wraw_eq h)
        (xwbit_isBit 60 (by norm_num) σ h) (xwbit_isBit 47 (by norm_num) σ h)
        (xwbit_isBit 55 (by norm_num) σ h) (xwbit_isBit 46 (by norm_num) σ h)
  have hWlt : xW62raw σ < 2 ^ 34 := by
    simpa only [spW62Val, xW62raw] using
      spW62Val_lt σ (xW_lt 55 (by norm_num) σ h) (xW_lt 46 (by norm_num) σ h)
  obtain ⟨hE, hA, -, -⟩ :=
    round62_sem (xW62raw σ) σ (sat_of_window round62_eq h)
      hb61.1 hb60.1 hb59.1 hb58.1 hb61.2 hb60.2 hb59.2 hb58.2 hW hWlt
  rw [xstate_of_pos σ (by norm_num) (by norm_num),
    xstate_of_pos σ (by norm_num) (by norm_num), xWround_62]
  rw [show ((63 : ℕ) : ℤ) - 1 = (62 : ℤ) from by norm_num,
      show ((63 : ℕ) : ℤ) - 2 = (61 : ℤ) from by norm_num,
      show ((63 : ℕ) : ℤ) - 3 = (60 : ℤ) from by norm_num,
      show ((63 : ℕ) : ℤ) - 4 = (59 : ℤ) from by norm_num,
      show ((62 : ℕ) : ℤ) - 1 = (61 : ℤ) from by norm_num,
      show ((62 : ℕ) : ℤ) - 2 = (60 : ℤ) from by norm_num,
      show ((62 : ℕ) : ℤ) - 3 = (59 : ℤ) from by norm_num,
      show ((62 : ℕ) : ℤ) - 4 = (58 : ℤ) from by norm_num]
  rw [aSrc_62, eSrc_62,
    aSrc_of_nonneg (k := (61 : ℤ)) (by norm_num),
    aSrc_of_nonneg (k := (60 : ℤ)) (by norm_num),
    aSrc_of_nonneg (k := (59 : ℤ)) (by norm_num),
    aSrc_of_nonneg (k := (58 : ℤ)) (by norm_num),
    eSrc_of_nonneg (k := (61 : ℤ)) (by norm_num),
    eSrc_of_nonneg (k := (60 : ℤ)) (by norm_num),
    eSrc_of_nonneg (k := (59 : ℤ)) (by norm_num),
    eSrc_of_nonneg (k := (58 : ℤ)) (by norm_num)]
  simp only [Xark.Sha256Spec.round]
  set Da : ℕ := Src.val (Src.var spA62Base) σ
  set De : ℕ := Src.val (Src.var spE62Base) σ
  set A61 : ℕ := Src.val (Src.var (aBaseOf 61)) σ
  set A60 : ℕ := Src.val (Src.var (aBaseOf 60)) σ
  set A59 : ℕ := Src.val (Src.var (aBaseOf 59)) σ
  set A58 : ℕ := Src.val (Src.var (aBaseOf 58)) σ
  set E61 : ℕ := Src.val (Src.var (eBaseOf 61)) σ
  set E60 : ℕ := Src.val (Src.var (eBaseOf 60)) σ
  set E59 : ℕ := Src.val (Src.var (eBaseOf 59)) σ
  set E58 : ℕ := Src.val (Src.var (eBaseOf 58)) σ
  set S1 : ℕ := Xark.Sha256Spec.bigSigma1Val E61
  set C : ℕ := Xark.Sha256Spec.chVal E61 E60 E59
  set S0 : ℕ := Xark.Sha256Spec.bigSigma0Val A61
  set Mj : ℕ := Xark.Sha256Spec.majVal A61 A60 A59
  set Wr : ℕ := xW62raw σ
  have hE' : De = (A58 + (E58 + S1 + C + Xark.Sha256Spec.K 62 + Wr)) % 2 ^ 32 := by
    have hsum : A58 + E58 + S1 + C + Xark.Sha256Spec.K 62 + Wr
        = A58 + (E58 + S1 + C + Xark.Sha256Spec.K 62 + Wr) := by ring
    rw [hE, hsum]
  have hsame : (E58 + S1 + C + Xark.Sha256Spec.K 62 + Wr) % 2 ^ 32
      = (E58 + S1 + C + Xark.Sha256Spec.K 62 + Wr % 2 ^ 32) % 2 ^ 32 :=
    add_mod_mod_right (E58 + S1 + C + Xark.Sha256Spec.K 62) Wr
  have hD : A58 < 2 ^ 32 :=
    src_val_lt _ σ (by simpa only [Src.bit] using hb58.2)
  rw [hA, hE', Xark.Sha256Spec.State.mk.injEq]
  rw [← hsame]
  exact ⟨round_a_of A58 (E58 + S1 + C + Xark.Sha256Spec.K 62 + Wr) S0 Mj hD,
    rfl, rfl, rfl,
    (round_e_of A58 (E58 + S1 + C + Xark.Sha256Spec.K 62 + Wr)).symm,
    rfl, rfl, rfl⟩

/-! ## The unconditional chain -/

/-- **The circuit's 64 rounds are the spec's `rounds`, with no side conditions.** The three
special steps and the bit hypotheses of `Chain.xstate64_eq_rounds` are the lemmas above. -/
theorem xstate64_eq_rounds_uncond (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xstate σ 64 = Xark.Sha256Spec.rounds
      (Xark.Sha256Spec.schedule (Xark.Sha256Spec.blockVals
        (Xark.Sha256Spec.padBlock (Xark.Sha256Spec.bytesBits (xmsg σ))
          (xmsg_bits_length σ))))
      (Xark.Sha256Spec.initState Xark.Sha256Spec.H0) :=
  xstate64_eq_rounds σ h (xbits_all σ h) (xstate0_step σ h) (xstate1_step σ h)
    (xstate62_step σ h)

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
