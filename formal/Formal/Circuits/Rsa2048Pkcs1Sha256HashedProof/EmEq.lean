/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Em
import Formal.Sha256EmBits82
import Formal.RsaEm

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The `Rsa2048Pkcs1Sha256Hashed` circuit's EM identity

`Em.lean` bounds the terminal call's `r` array (`x_hEm`); this file identifies it. The
terminal `grouped_columns` call at s11253 carries the `sha256_em_bits_82` gadget's 25
output limbs in plugs 100..124, and the gadget's contract (`Templates.Sha256EmBits82`,
a zero-row template) says limb `q` is `emOut` of the 256 digest bits. The digest bits
here are single variables (`xDigestBit`), so the contract's input list is exactly
`xDigestBits`: `xemOut_eq` is that identity limb by limb, `xval_em_limb` is the 25-term
weighted sum, and `xchainEm_eq` is `RsaEm.em`: the chain's encoded message is the
RFC 8017 prefix plus the digest's integer.

The casts are pushed through the template rather than by hand: the contract produces
the limb as an integer cast to the field, and `ZMod.val_intCast` plus the
`emOut` bound (`xemOut_bounds`) reads it back.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Circuits.Rsa2048Pkcs1Sha256 (pn pv limb pv_eq_pn)
open Xark.Rsa.GroupedColumns (val W)

/-- Digest bit `j` of the circuit, as an integer: `0` or `1`. -/
def xDigestBits (σ : ℕ → F) (j : ℕ) : ℤ := ((σ (xDigestBit j)).val : ℤ)

/-! ## The zero-row template's contract at the digest bits -/

/-- The digest bits as the template's plugs. -/
def xemBitsEnv (σ : ℕ → F) : TVar → F
  | .plug j => σ (xDigestBit j)
  | .wit _ => 0


/-- The template has no rows, so every assignment satisfies it. -/
theorem xemBits_sat (σ : ℕ → F) :
    Xark.Templates.Sha256EmBits82.template.Sat (xemBitsEnv σ) := by
  rw [Template.Sat]
  rw [show Xark.Templates.Sha256EmBits82.template.rows = [] from rfl]
  intro r hr
  simp at hr

/-- The template's `j`-th input, below 256, is digest bit `j`. -/
theorem xemBits_ins_getD (σ : ℕ → F) {j : ℕ} (hj : j < 256) :
    (Xark.Templates.Sha256EmBits82.template.ins (xemBitsEnv σ)).getD j 0
      = σ (xDigestBit j) := by
  rw [Xark.Templates.Sha256EmBits82.ins_getD (xemBitsEnv σ) hj]
  rfl

/-- `limbOf` reads only the bits below `N`, so agreeing there suffices. -/
theorem limbOf_congr (f g : ℕ → ℤ) (q : ℕ) (h : ∀ j < 256, f j = g j) :
    Xark.Rsa.Bytes.limbOf f 82 256 q = Xark.Rsa.Bytes.limbOf g 82 256 q := by
  simp only [Xark.Rsa.Bytes.limbOf]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases hc : 82 * q + t < 256
  · rw [if_pos hc, if_pos hc, h (82 * q + t) hc]
  · rw [if_neg hc, if_neg hc]

/-- The same congruence for `emOut`. -/
theorem emOut_congr (f g : ℕ → ℤ) (q : ℕ) (h : ∀ j < 256, f j = g j) :
    Xark.Rsa.Em.emOut f q = Xark.Rsa.Em.emOut g q := by
  unfold Xark.Rsa.Em.emOut
  rw [limbOf_congr f g q h]

/-- The template's guarded `2^t`-sum over 82 slots is the model's `w q`-term sum: the
three limbs differ in how many digits they carry. -/
theorem xem_sum_eq (q : ℕ) (hq : q < 25) (f : ℕ → F) :
    (∑ t ∈ Finset.range 82,
        if 82 * q + t < 256 then ((2 ^ t : ℕ) : F) * f t else 0)
      = ∑ t ∈ Finset.range (Xark.Templates.Sha256EmBits82.w q), ((2 : F) ^ t) * f t := by
  rcases lt_or_ge q 3 with h2 | h3
  · have hw : Xark.Templates.Sha256EmBits82.w q = 82 := by
      unfold Xark.Templates.Sha256EmBits82.w
      omega
    rw [hw]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht82 := Finset.mem_range.mp ht
    rw [if_pos (by omega)]
    norm_num
  · obtain rfl | h4 := eq_or_lt_of_le h3
    · have hw : Xark.Templates.Sha256EmBits82.w 3 = 10 := by
        unfold Xark.Templates.Sha256EmBits82.w
        norm_num
      rw [hw]
      rw [Xark.Circuits.Rsa2048Pkcs1Sha256.sum_guard_shrink
        (fun t => ((2 ^ t : ℕ) : F) * f t) 3 10 (by norm_num)
        (fun x hx => by omega) (fun x hx => by omega)]
      refine Finset.sum_congr rfl fun t ht => ?_
      norm_num
    · have hw : Xark.Templates.Sha256EmBits82.w q = 0 := by
        unfold Xark.Templates.Sha256EmBits82.w
        omega
      rw [hw]
      have hz : (∑ t ∈ Finset.range 82,
          if 82 * q + t < 256 then ((2 ^ t : ℕ) : F) * f t else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht82 := Finset.mem_range.mp ht
        rw [if_neg (by omega)]
      rw [hz]
      simp

/-- **The canonical plug is the template's model at the digest bits.** -/
theorem xem_template_eval (q : ℕ) (hq : q < 25) (σ : ℕ → F) :
    (xemCanon q).eval σ
      = (Xark.Templates.Sha256EmBits82.model q).eval (xemBitsEnv σ) := by
  have hsum := xem_sum_eq q hq (fun t => σ (xDigestBit (82 * q + t)))
  rw [xem_eval, Xark.Templates.Sha256EmBits82.eval_model, hsum]
  rfl

/-! ## Reading the limb back as an integer -/

/-- A limb of the digest's bits is non-negative and below `2^82`. -/
theorem xlimbOf_bounds (bits : ℕ → ℤ) (h0 : ∀ j < 256, 0 ≤ bits j)
    (h1 : ∀ j < 256, bits j ≤ 1) (q : ℕ) :
    0 ≤ Xark.Rsa.Bytes.limbOf bits 82 256 q
      ∧ Xark.Rsa.Bytes.limbOf bits 82 256 q < 2 ^ 82 := by
  constructor
  · simp only [Xark.Rsa.Bytes.limbOf]
    refine Finset.sum_nonneg fun t ht => ?_
    by_cases hc : 82 * q + t < 256
    · rw [if_pos hc]
      exact mul_nonneg (h0 _ hc) (by positivity)
    · rw [if_neg hc]
  · simp only [Xark.Rsa.Bytes.limbOf]
    have hterm : ∀ t ∈ Finset.range 82,
        (if 82 * q + t < 256 then bits (82 * q + t) * 2 ^ t else 0) ≤ (2 : ℤ) ^ t := by
      intro t ht
      by_cases hc : 82 * q + t < 256
      · rw [if_pos hc]
        calc bits (82 * q + t) * 2 ^ t ≤ 1 * 2 ^ t :=
              mul_le_mul_of_nonneg_right (h1 _ hc) (by positivity)
          _ = (2 : ℤ) ^ t := one_mul _
      · rw [if_neg hc]
        exact le_of_lt (by positivity)
    have hsum := Finset.sum_le_sum hterm
    have hgeo : (∑ t ∈ Finset.range 82, ((2 : ℤ) ^ t)) = 2 ^ 82 - 1 := by
      have h := Xark.Rsa.Chain.geom_sum 2 82
      simpa using h
    rw [hgeo] at hsum
    omega

/-- `EM82_CONST`'s non-negative limbs, all below `2^82`. -/
theorem xem82_bounds (q : ℕ) (hq : q < 25) :
    0 ≤ Xark.Rsa.Em.em82 q ∧ Xark.Rsa.Em.em82 q < 2 ^ 82 := by
  interval_cases q <;> decide

/-- The encoded message's limb `q` is in `[0, r)`: the cast read-back's side condition. -/
theorem xemOut_bounds (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ)
    (q : ℕ) (hq : q < 25) :
    0 ≤ Xark.Rsa.Em.emOut (xDigestBits σ) q
      ∧ Xark.Rsa.Em.emOut (xDigestBits σ) q < (r : ℤ) := by
  have h0 : ∀ j < 256, 0 ≤ xDigestBits σ j := fun j _ => Int.natCast_nonneg _
  have h1 : ∀ j < 256, xDigestBits σ j ≤ 1 := by
    intro j hj
    have hb := Xark.Templates.Add32.isBit_val (xDigestBit_isBit σ h hj)
    change ((σ (xDigestBit j)).val : ℤ) ≤ 1
    exact_mod_cast hb
  obtain ⟨hl0, hl1⟩ := xlimbOf_bounds (xDigestBits σ) h0 h1 q
  obtain ⟨he0, he1⟩ := xem82_bounds q hq
  have hr : (2 : ℤ) ^ 83 < (r : ℤ) := by
    have hlt := Xark.Templates.ToBits.two_pow_lt_r' (n := 83) (by norm_num)
    rw [show (2 : ℤ) ^ 83 = ((2 ^ 83 : ℕ) : ℤ) by norm_num]
    exact_mod_cast hlt
  have hem : Xark.Rsa.Em.emOut (xDigestBits σ) q
      = Xark.Rsa.Em.em82 q + Xark.Rsa.Bytes.limbOf (xDigestBits σ) 82 256 q := rfl
  constructor
  · rw [hem]; linarith
  · rw [hem]; linarith

/-! ## The deliverables -/

/-- **Limb `q` of the terminal call is `emOut` of the digest bits.** -/
theorem xemOut_eq (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ)
    {q : ℕ} (hq : q < 25) :
    (pn (xcallAt 11253) σ (100 + q) : ℤ) = Xark.Rsa.Em.emOut (xDigestBits σ) q := by
  have hfield : (xemCanon q).eval σ = ((Xark.Rsa.Em.emOut (xDigestBits σ) q : ℤ) : F) := by
    rw [xem_template_eval q hq σ]
    have hspec := Xark.Templates.Sha256EmBits82.soundness (xemBitsEnv σ) (xemBits_sat σ)
    rw [Xark.Templates.Sha256EmBits82.Spec] at hspec
    have hq' := hspec q hq
    rw [Xark.Templates.Sha256EmBits82.outs_getD,
      Xark.Templates.Sha256EmBits82.outputs_eq q hq] at hq'
    have hbits : ∀ j < 256,
        (((Xark.Templates.Sha256EmBits82.template.ins (xemBitsEnv σ)).getD j 0).val : ℤ)
          = xDigestBits σ j := by
      intro j hj
      rw [xemBits_ins_getD σ hj]
      rfl
    rw [emOut_congr _ _ q hbits] at hq'
    exact hq'
  have hval : (pn (xcallAt 11253) σ (100 + q) : ℤ) = (((xemCanon q).eval σ).val : ℤ) := by
    simp only [pn, Call.lift, Call.env]
    rw [xem_plug q hq]
  rw [hval, hfield, ZMod.val_intCast]
  obtain ⟨h0, hlt⟩ := xemOut_bounds σ h q hq
  rw [Int.emod_eq_of_lt h0 hlt]

/-- **The terminal call's `r` array is the encoded message's limbs.** -/
theorem xval_em_limb (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    val (limb (xcallAt 11253) σ 100) = val (Xark.Rsa.Em.emOut (xDigestBits σ)) := by
  rw [val, val]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq25 := Finset.mem_range.mp hq
  change pv (xcallAt 11253) σ (100 + q) * W ^ q
    = Xark.Rsa.Em.emOut (xDigestBits σ) q * W ^ q
  rw [pv_eq_pn, xemOut_eq σ h hq25]

/-- **`chainEm` is the RFC 8017 encoded message of the digest bits.** -/
theorem xchainEm_eq (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    val (limb (xcallAt 11253) σ 100) = Xark.Rsa.Em.EM_PREFIX
      + ∑ j ∈ Finset.range 256, xDigestBits σ j * 2 ^ j := by
  rw [xval_em_limb σ h]
  exact Xark.Rsa.Em.em (xDigestBits σ)

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
