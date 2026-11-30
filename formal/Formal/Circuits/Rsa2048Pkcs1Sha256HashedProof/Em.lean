/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256Hashed
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Tail
import Formal.Circuits.Rsa2048Pkcs1Sha256.WordsEm
import Formal.Circuits.Rsa2048Pkcs1Sha256.Packing

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The `Rsa2048Pkcs1Sha256Hashed` circuit's EM bound

`Formal/Circuits/Rsa2048Pkcs1Sha256Hashed.lean` is the exported whole-number circuit with the
SHA-256 gadget inlined (11,254 segments). Its terminal `grouped_columns` call at
s11253 carries the `sha256_em_bits_82` output in plugs 100..124: `EM82_CONST`'s limb
plus the 256 digest bits at weights `2^0 … 2^255`, 82 bits to limbs 0–2 and 10 to
limb 3.

Unlike the words circuit (`Formal/Circuits/Rsa2048Pkcs1Sha256/WordsEm.lean`), where each digest
bit is `bitOf` of a byte read by a `to_bits` call, here the digest bits are single
circuit variables: the glue segment s11201 opens with 256 `require_bool` rows, one
per bit, each `v · v = v`. So "the digest bits are bits" is one `isBit_of_mul_self`
per bit rather than a `ToBits.soundness` per byte.

The segment plumbing (`xseg`, `xcallAt`, `xcall_sat_of`, the two input readers) is
`Tail.lean`'s; this file starts from the digest bits. `xdigest_rows` pins those 256 rows
to `xbitRow` (`decide +kernel` on the window, so
the variable model is checked against the exported rows, not trusted); `xDigestBit_isBit`
turns each row into `0`/`1`. `xemTerms`/`xemCanon` name the terminal call's limbs,
`xem_plug` matches the exported plugs against them, and `weighted_ltW`/`val_weightedW`
bound the weighted sum: every `r` limb is below `2^82` (`x_hEm`). That is the
"digest bits are bits" half of the `hEm` obligation for this circuit.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template

/-! ## The digest bits -/

/-- The first variable of digest word `w`, counting from the least significant word. -/
def xDigestBase (w : ℕ) : ℕ :=
  [40282, 40353, 40418, 40483, 40548, 40619, 40684, 40749].getD w 0

/-- Digest bit `j`'s variable: word `7 - j / 32`'s bit `j % 32`, word 7 least significant. -/
def xDigestBit (j : ℕ) : ℕ := xDigestBase (7 - j / 32) + j % 32

/-- The glue row that pins digest bit `j`: `v · v = v`. -/
def xbitRow (j : ℕ) : GRow :=
  ⟨⟨0, [(1, xDigestBit j)]⟩, ⟨0, [(1, xDigestBit j)]⟩, ⟨0, [(1, xDigestBit j)]⟩⟩

/-- **The first 256 glue rows of s11201 are the digest bits' `require_bool` rows.** -/
theorem xdigest_rows :
    ((xseg 11201).rows.drop 0).take 256 = (List.range 256).map xbitRow := by
  decide +kernel

/-- `Sat` transfers to a slice of a satisfied list. -/
theorem sat_slice {σ : ℕ → F} {l : List GRow} (h : Sat l σ) {a b : ℕ} {m : List GRow}
    (hm : m = (l.drop a).take b) : Sat m σ := by
  subst hm
  intro r hr
  exact h r (List.mem_of_mem_drop (List.mem_of_mem_take hr))

/-- The `require_bool` row of digest bit `j` holds. -/
theorem xbitRow_sat (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ) {j : ℕ}
    (hj : j < 256) : (xbitRow j).Sat σ := by
  have hs : Sat (xseg 11201).rows σ := xsegSat h (by decide)
  have hslice : Sat ((List.range 256).map xbitRow) σ := sat_slice hs xdigest_rows.symm
  exact hslice _ (List.mem_map_of_mem (List.mem_range.mpr hj))

/-- **Every digest bit the terminal call reads is 0 or 1.** The glue rows say
`v · v = v`, so `v` is one of the two roots of `x² - x`. -/
theorem xDigestBit_isBit (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ) {j : ℕ}
    (hj : j < 256) : Xark.Templates.Add32.IsBit (σ (xDigestBit j)) := by
  have hrow := xbitRow_sat σ h hj
  simp only [xbitRow, Row.Sat, LC.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zero_add, add_zero, one_mul] at hrow
  exact Xark.Templates.Add32.isBit_of_mul_self hrow

/-! ## The encoded message's limbs -/

/-- The encoded message's limb `q`: `EM82_CONST`'s limb plus the digest's bits at `2^t`. -/
def xemTerms (q : ℕ) : List (F × ℕ) :=
  (List.range 82).flatMap fun t =>
    if 82 * q + t < 256 then [(((2 ^ t : ℕ) : F), xDigestBit (82 * q + t))] else []

/-- The limb in canonical form, so the exported plug is compared by `decide` rather than
by normalizing the huge plug term inside a rewrite. -/
def xemCanon (q : ℕ) : GLC :=
  ⟨((Xark.Rsa.Em.em82 q : ℤ) : F),
    Xark.R1cs.normTerms Xark.Circuits.Rsa2048Pkcs1Sha256.leNat (xemTerms q)⟩

/-- **The exported plug is the model.** -/
theorem xem_plug (q : ℕ) (hq : q < 25) :
    (ZLC.toF ((xcallAt 11253).plugs.getD (100 + q) (LC.cst 0))) = xemCanon q := by
  interval_cases q <;> decide +kernel

/-- The canonical limb's value: the constant frame plus the terms. -/
theorem xemCanon_eval (q : ℕ) (σ : ℕ → F) :
    (xemCanon q).eval σ
      = ((Xark.Rsa.Em.em82 q : ℤ) : F) + ((⟨0, xemTerms q⟩ : GLC).eval σ) := by
  simp only [xemCanon, LC.eval, zero_add]
  congr 1
  exact Xark.R1cs.eval_normTerms Xark.Circuits.Rsa2048Pkcs1Sha256.leNat (xemTerms q) σ

/-- The terms' value: a `2^t`-weighted sum of the digest bits. -/
theorem eval_xemTerms (q : ℕ) (σ : ℕ → F) :
    ((⟨0, xemTerms q⟩ : GLC).eval σ)
      = ∑ t ∈ Finset.range 82,
          if 82 * q + t < 256 then
            ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * q + t))
          else 0 := by
  simp only [xemTerms, LC.eval, zero_add]
  rw [Xark.Circuits.Rsa2048Pkcs1Sha256.sum_flatMapF, Xark.Circuits.Rsa2048Pkcs1Sha256.sum_rangeF]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hj : 82 * q + t < 256
  · simp only [hj, if_pos, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  · simp only [hj, if_false, List.map_nil, List.sum_nil]

/-- **The limb as a weighted sum of the digest bits.** -/
theorem xem_eval (q : ℕ) (σ : ℕ → F) :
    (xemCanon q).eval σ
      = ((Xark.Rsa.Em.em82 q : ℤ) : F) + ∑ t ∈ Finset.range 82,
          if 82 * q + t < 256 then
            ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * q + t))
          else 0 := by
  rw [xemCanon_eval, eval_xemTerms]

/-! ## The bits are bits, so a limb is below `2^82` -/

/-- A weighted sum of `w` bits plus a constant `k` below `2^82` is below `2^82`. -/
theorem xem_bound_of (w k : ℕ) (f : ℕ → F) (q : ℕ) (σ : ℕ → F)
    (hw : w ≤ 82) (hf : ∀ t < w, (f t).val ≤ 1)
    (heval : (xemCanon q).eval σ
      = ((Xark.Rsa.Em.em82 q : ℤ) : F) + ∑ t ∈ Finset.range w, ((2 ^ t : ℕ) : F) * f t)
    (hcval : ((Xark.Rsa.Em.em82 q : ℤ) : F).val = k) (hk : k + 2 ^ w ≤ 2 ^ 82) :
    ((xemCanon q).eval σ).val < 2 ^ 82 := by
  rw [heval]
  have hSval := Xark.Circuits.Rsa2048Pkcs1Sha256.val_weightedW w hw f hf
  have hSlt := Xark.Circuits.Rsa2048Pkcs1Sha256.weighted_ltW w f hf
  have h2w : (2 : ℕ) ^ w ≤ 2 ^ 82 := Nat.pow_le_pow_right (by norm_num) hw
  have hr : (2 : ℕ) ^ 82 < r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
  have hlt : k + (∑ t ∈ Finset.range w, 2 ^ t * (f t).val) < r := by omega
  rw [ZMod.val_add, hcval, hSval, Nat.mod_eq_of_lt hlt]
  omega

/-- Limbs 0..2: no constant frame, 82 bits. -/
theorem xem_bound_small (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ) (q : ℕ)
    (hq : q < 3) : ((xemCanon q).eval σ).val < 2 ^ 82 := by
  have hf : ∀ t < 82, (σ (xDigestBit (82 * q + t))).val ≤ 1 := by
    intro t ht
    exact Xark.Templates.Add32.isBit_val (xDigestBit_isBit σ h (by omega))
  have hper : ∀ q' < 3, ((Xark.Rsa.Em.em82 q' : ℤ) : F).val = 0 := by
    intro q' hq'
    interval_cases q' <;> decide
  refine xem_bound_of 82 0 (fun t => σ (xDigestBit (82 * q + t))) q σ le_rfl hf ?_
    (hper q hq) (by decide)
  rw [xem_eval]
  have hsum : (∑ t ∈ Finset.range 82,
        if 82 * q + t < 256 then ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * q + t))
        else 0)
      = ∑ t ∈ Finset.range 82,
          ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * q + t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht82 := Finset.mem_range.mp ht
    rw [if_pos (by omega)]
  rw [hsum]

/-- Limb 3: the frame's `1908058575186009548423168` plus the digest's top ten bits. -/
theorem xem_bound3 (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    ((xemCanon 3).eval σ).val < 2 ^ 82 := by
  have hf : ∀ t < 10, (σ (xDigestBit (82 * 3 + t))).val ≤ 1 := by
    intro t ht
    exact Xark.Templates.Add32.isBit_val (xDigestBit_isBit σ h (by omega))
  refine xem_bound_of 10 1908058575186009548423168
    (fun t => σ (xDigestBit (82 * 3 + t))) 3 σ (by norm_num) hf ?_ (by decide) (by decide)
  rw [xem_eval]
  have hsum : (∑ t ∈ Finset.range 82,
        if 82 * 3 + t < 256 then ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * 3 + t))
        else 0)
      = ∑ t ∈ Finset.range 10,
          ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * 3 + t)) := by
    rw [Xark.Circuits.Rsa2048Pkcs1Sha256.sum_guard_shrink
      (fun t => ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * 3 + t)))
      3 10 (by norm_num) (fun x hx => by omega) (fun x hx => by omega)]
  rw [hsum]

/-- Limbs 4..24: the digest is below them, so only the frame's constant remains. -/
theorem xem_bound_const (σ : ℕ → F) (q : ℕ) (hq : 4 ≤ q) (hq' : q < 25) :
    ((xemCanon q).eval σ).val < 2 ^ 82 := by
  rw [xem_eval]
  have hz : (∑ t ∈ Finset.range 82,
      if 82 * q + t < 256 then ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * q + t))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg (by omega)]
  rw [hz, add_zero]
  interval_cases q <;> decide

/-- **The terminal `grouped_columns` call's `r` array is below `2^82`.** -/
theorem x_hEm (σ : ℕ → F) (h : Sat Xark.Circuits.Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    ∀ i < 25, Xark.Circuits.Rsa2048Pkcs1Sha256.pn (xcallAt 11253) σ (100 + i) < 2 ^ 82 := by
  intro i hi
  have hpn : Xark.Circuits.Rsa2048Pkcs1Sha256.pn (xcallAt 11253) σ (100 + i)
      = ((xemCanon i).eval σ).val := by
    simp only [Xark.Circuits.Rsa2048Pkcs1Sha256.pn, Call.lift, Call.env]
    rw [xem_plug i hi]
  rw [hpn]
  by_cases h3 : i < 3
  · exact xem_bound_small σ h i h3
  · rcases lt_or_ge i 4 with h4 | h4
    · have : i = 3 := by omega
      subst this
      exact xem_bound3 σ h
    · exact xem_bound_const σ i h4 hi

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
