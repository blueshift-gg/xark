/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256.EmBytes

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# `sig < n`

`require_lt::<25, 82>(sig, m₋₁)` takes `m₋₁ = minus_one(n)` as its second limb vector.
s544's glue rows define that vector: per limb `i` the `is_zero` bit `b_i = 1 − z_i`,
and the product rows `borrow_{i+1}·b_{i+1} = borrow_{i+2}` with `borrow_0 = 1`,
`borrow_25 = 0`. The m plugs are `out_i = n_i − borrow_i + W·borrow_{i+1}`, so summing
gives `Σ out_i·W^i = n − 1`; the range check's `Spec` then gives `sig ≤ n − 1`.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Rsa.GroupedColumns (val W)

/-- The `is_zero` variable for limb `j` (the third row of its s544 block). -/
def zvar (j : ℕ) : ℕ := if j = 0 then 4353 else 4357 + 5 * (j - 1)

/-- `borrow_{i+2}`'s variable (the product row's `c`). -/
def nxt (i : ℕ) : ℕ := 4360 + 5 * i

/-- `1 − z_j`, the `is_zero` bit of limb `j`. -/
def bLC (j : ℕ) : ZLC := ⟨1, [(-1, zvar j)]⟩

/-- The borrow vector: `borrow_0 = 1`, `borrow_1 = b_0`, then the product hints. -/
def borrow : ℕ → ZLC
  | 0 => ⟨1, []⟩
  | 1 => bLC 0
  | (i + 2) => ⟨0, [(1, nxt i)]⟩

def addLC (l m : ZLC) : ZLC := ⟨l.const + m.const, l.terms ++ m.terms⟩
def negLC (l : ZLC) : ZLC := ⟨-l.const, l.terms.map fun t => (-t.1, t.2)⟩
def smulLC (c : ℤ) (l : ZLC) : ZLC := ⟨c * l.const, l.terms.map fun t => (c * t.1, t.2)⟩

/-- The integer rows of s544 (`.glue` keeps them as `ZRow`s). -/
def s544rows : List ZRow := match s544 with | .glue rs => rs | _ => []

def rowAt (i : ℕ) : ZRow := s544rows.getD i ⟨⟨0, []⟩, ⟨0, []⟩, ⟨0, []⟩⟩

theorem hout_0 :
    (callAt 545).plugs.getD (25 + 0) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 0) (LC.cst 0)) (negLC (borrow 0)))
          (smulLC W (borrow 1)) := by
  decide +kernel

theorem hout_1 :
    (callAt 545).plugs.getD (25 + 1) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 1) (LC.cst 0)) (negLC (borrow 1)))
          (smulLC W (borrow 2)) := by
  decide +kernel

theorem hout_2 :
    (callAt 545).plugs.getD (25 + 2) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 2) (LC.cst 0)) (negLC (borrow 2)))
          (smulLC W (borrow 3)) := by
  decide +kernel

theorem hout_3 :
    (callAt 545).plugs.getD (25 + 3) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 3) (LC.cst 0)) (negLC (borrow 3)))
          (smulLC W (borrow 4)) := by
  decide +kernel

theorem hout_4 :
    (callAt 545).plugs.getD (25 + 4) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 4) (LC.cst 0)) (negLC (borrow 4)))
          (smulLC W (borrow 5)) := by
  decide +kernel

theorem hout_5 :
    (callAt 545).plugs.getD (25 + 5) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 5) (LC.cst 0)) (negLC (borrow 5)))
          (smulLC W (borrow 6)) := by
  decide +kernel

theorem hout_6 :
    (callAt 545).plugs.getD (25 + 6) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 6) (LC.cst 0)) (negLC (borrow 6)))
          (smulLC W (borrow 7)) := by
  decide +kernel

theorem hout_7 :
    (callAt 545).plugs.getD (25 + 7) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 7) (LC.cst 0)) (negLC (borrow 7)))
          (smulLC W (borrow 8)) := by
  decide +kernel

theorem hout_8 :
    (callAt 545).plugs.getD (25 + 8) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 8) (LC.cst 0)) (negLC (borrow 8)))
          (smulLC W (borrow 9)) := by
  decide +kernel

theorem hout_9 :
    (callAt 545).plugs.getD (25 + 9) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 9) (LC.cst 0)) (negLC (borrow 9)))
          (smulLC W (borrow 10)) := by
  decide +kernel

theorem hout_10 :
    (callAt 545).plugs.getD (25 + 10) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 10) (LC.cst 0)) (negLC (borrow 10)))
          (smulLC W (borrow 11)) := by
  decide +kernel

theorem hout_11 :
    (callAt 545).plugs.getD (25 + 11) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 11) (LC.cst 0)) (negLC (borrow 11)))
          (smulLC W (borrow 12)) := by
  decide +kernel

theorem hout_12 :
    (callAt 545).plugs.getD (25 + 12) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 12) (LC.cst 0)) (negLC (borrow 12)))
          (smulLC W (borrow 13)) := by
  decide +kernel

theorem hout_13 :
    (callAt 545).plugs.getD (25 + 13) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 13) (LC.cst 0)) (negLC (borrow 13)))
          (smulLC W (borrow 14)) := by
  decide +kernel

theorem hout_14 :
    (callAt 545).plugs.getD (25 + 14) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 14) (LC.cst 0)) (negLC (borrow 14)))
          (smulLC W (borrow 15)) := by
  decide +kernel

theorem hout_15 :
    (callAt 545).plugs.getD (25 + 15) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 15) (LC.cst 0)) (negLC (borrow 15)))
          (smulLC W (borrow 16)) := by
  decide +kernel

theorem hout_16 :
    (callAt 545).plugs.getD (25 + 16) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 16) (LC.cst 0)) (negLC (borrow 16)))
          (smulLC W (borrow 17)) := by
  decide +kernel

theorem hout_17 :
    (callAt 545).plugs.getD (25 + 17) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 17) (LC.cst 0)) (negLC (borrow 17)))
          (smulLC W (borrow 18)) := by
  decide +kernel

theorem hout_18 :
    (callAt 545).plugs.getD (25 + 18) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 18) (LC.cst 0)) (negLC (borrow 18)))
          (smulLC W (borrow 19)) := by
  decide +kernel

theorem hout_19 :
    (callAt 545).plugs.getD (25 + 19) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 19) (LC.cst 0)) (negLC (borrow 19)))
          (smulLC W (borrow 20)) := by
  decide +kernel

theorem hout_20 :
    (callAt 545).plugs.getD (25 + 20) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 20) (LC.cst 0)) (negLC (borrow 20)))
          (smulLC W (borrow 21)) := by
  decide +kernel

theorem hout_21 :
    (callAt 545).plugs.getD (25 + 21) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 21) (LC.cst 0)) (negLC (borrow 21)))
          (smulLC W (borrow 22)) := by
  decide +kernel

theorem hout_22 :
    (callAt 545).plugs.getD (25 + 22) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 22) (LC.cst 0)) (negLC (borrow 22)))
          (smulLC W (borrow 23)) := by
  decide +kernel

theorem hout_23 :
    (callAt 545).plugs.getD (25 + 23) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 23) (LC.cst 0)) (negLC (borrow 23)))
          (smulLC W (borrow 24)) := by
  decide +kernel

theorem hout_24 :
    (callAt 545).plugs.getD (25 + 24) (LC.cst 0)
      = addLC (addLC ((callAt 548).plugs.getD (25 + 24) (LC.cst 0)) (negLC (borrow 24)))
          (smulLC W (borrow 25)) := by
  decide +kernel

























theorem htop : (rowAt 100).a = borrow 25 := by
  decide +kernel























































































































































theorem s544_sat (σ : ℕ → F) (h : Sat circuit σ) : Sat s544.rows σ := by
  have hs := segSat (σ := σ) h (n := 544) (by decide)
  rwa [show seg 544 = s544 from rfl] at hs

theorem rowSat (σ : ℕ → F) (h : Sat circuit σ) (i : ℕ) (hi : i < s544.rows.length) :
    (s544.rows[i]).Sat σ := s544_sat σ h _ (List.getElem_mem hi)

/-- The modulus limb `i`'s field value (the same LC the chain calls read). -/
def nF (i : ℕ) (σ : ℕ → F) : F :=
  (ZLC.toF ((callAt 548).plugs.getD (25 + i) (LC.cst 0))).eval σ

def wF (i : ℕ) (σ : ℕ → F) : F := σ (if i = 0 then 4352 else 4357 + 5 * (i - 1) - 1)

def zF (i : ℕ) (σ : ℕ → F) : F := σ (if i = 0 then 4353 else 4357 + 5 * (i - 1))

theorem E1_0 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 0 σ * wF 0 σ = zF 0 σ := by
  have hrow := rowSat σ h 1 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[1]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 0) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[1]).b = ZLC.toF (⟨0, [(1, 4352)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[1]).c = ZLC.toF (⟨0, [(1, 4353)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_0 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 0 σ * (1 - zF 0 σ) = 0 := by
  have hrow := rowSat σ h 2 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[2]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 0) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[2]).b = ZLC.toF (bLC 0) from by decide +kernel,
      show (s544.rows[2]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_1 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 1 σ * wF 1 σ = zF 1 σ := by
  have hrow := rowSat σ h 4 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[4]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 1) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[4]).b = ZLC.toF (⟨0, [(1, 4356)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[4]).c = ZLC.toF (⟨0, [(1, 4357)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_1 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 1 σ * (1 - zF 1 σ) = 0 := by
  have hrow := rowSat σ h 5 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[5]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 1) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[5]).b = ZLC.toF (bLC 1) from by decide +kernel,
      show (s544.rows[5]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_2 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 2 σ * wF 2 σ = zF 2 σ := by
  have hrow := rowSat σ h 8 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[8]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 2) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[8]).b = ZLC.toF (⟨0, [(1, 4361)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[8]).c = ZLC.toF (⟨0, [(1, 4362)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_2 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 2 σ * (1 - zF 2 σ) = 0 := by
  have hrow := rowSat σ h 9 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[9]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 2) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[9]).b = ZLC.toF (bLC 2) from by decide +kernel,
      show (s544.rows[9]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_3 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 3 σ * wF 3 σ = zF 3 σ := by
  have hrow := rowSat σ h 12 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[12]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 3) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[12]).b = ZLC.toF (⟨0, [(1, 4366)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[12]).c = ZLC.toF (⟨0, [(1, 4367)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_3 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 3 σ * (1 - zF 3 σ) = 0 := by
  have hrow := rowSat σ h 13 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[13]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 3) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[13]).b = ZLC.toF (bLC 3) from by decide +kernel,
      show (s544.rows[13]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_4 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 4 σ * wF 4 σ = zF 4 σ := by
  have hrow := rowSat σ h 16 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[16]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 4) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[16]).b = ZLC.toF (⟨0, [(1, 4371)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[16]).c = ZLC.toF (⟨0, [(1, 4372)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_4 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 4 σ * (1 - zF 4 σ) = 0 := by
  have hrow := rowSat σ h 17 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[17]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 4) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[17]).b = ZLC.toF (bLC 4) from by decide +kernel,
      show (s544.rows[17]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_5 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 5 σ * wF 5 σ = zF 5 σ := by
  have hrow := rowSat σ h 20 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[20]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 5) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[20]).b = ZLC.toF (⟨0, [(1, 4376)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[20]).c = ZLC.toF (⟨0, [(1, 4377)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_5 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 5 σ * (1 - zF 5 σ) = 0 := by
  have hrow := rowSat σ h 21 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[21]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 5) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[21]).b = ZLC.toF (bLC 5) from by decide +kernel,
      show (s544.rows[21]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_6 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 6 σ * wF 6 σ = zF 6 σ := by
  have hrow := rowSat σ h 24 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[24]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 6) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[24]).b = ZLC.toF (⟨0, [(1, 4381)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[24]).c = ZLC.toF (⟨0, [(1, 4382)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_6 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 6 σ * (1 - zF 6 σ) = 0 := by
  have hrow := rowSat σ h 25 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[25]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 6) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[25]).b = ZLC.toF (bLC 6) from by decide +kernel,
      show (s544.rows[25]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_7 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 7 σ * wF 7 σ = zF 7 σ := by
  have hrow := rowSat σ h 28 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[28]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 7) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[28]).b = ZLC.toF (⟨0, [(1, 4386)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[28]).c = ZLC.toF (⟨0, [(1, 4387)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_7 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 7 σ * (1 - zF 7 σ) = 0 := by
  have hrow := rowSat σ h 29 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[29]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 7) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[29]).b = ZLC.toF (bLC 7) from by decide +kernel,
      show (s544.rows[29]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_8 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 8 σ * wF 8 σ = zF 8 σ := by
  have hrow := rowSat σ h 32 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[32]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 8) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[32]).b = ZLC.toF (⟨0, [(1, 4391)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[32]).c = ZLC.toF (⟨0, [(1, 4392)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_8 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 8 σ * (1 - zF 8 σ) = 0 := by
  have hrow := rowSat σ h 33 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[33]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 8) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[33]).b = ZLC.toF (bLC 8) from by decide +kernel,
      show (s544.rows[33]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_9 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 9 σ * wF 9 σ = zF 9 σ := by
  have hrow := rowSat σ h 36 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[36]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 9) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[36]).b = ZLC.toF (⟨0, [(1, 4396)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[36]).c = ZLC.toF (⟨0, [(1, 4397)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_9 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 9 σ * (1 - zF 9 σ) = 0 := by
  have hrow := rowSat σ h 37 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[37]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 9) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[37]).b = ZLC.toF (bLC 9) from by decide +kernel,
      show (s544.rows[37]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_10 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 10 σ * wF 10 σ = zF 10 σ := by
  have hrow := rowSat σ h 40 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[40]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 10) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[40]).b = ZLC.toF (⟨0, [(1, 4401)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[40]).c = ZLC.toF (⟨0, [(1, 4402)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_10 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 10 σ * (1 - zF 10 σ) = 0 := by
  have hrow := rowSat σ h 41 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[41]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 10) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[41]).b = ZLC.toF (bLC 10) from by decide +kernel,
      show (s544.rows[41]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_11 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 11 σ * wF 11 σ = zF 11 σ := by
  have hrow := rowSat σ h 44 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[44]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 11) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[44]).b = ZLC.toF (⟨0, [(1, 4406)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[44]).c = ZLC.toF (⟨0, [(1, 4407)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_11 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 11 σ * (1 - zF 11 σ) = 0 := by
  have hrow := rowSat σ h 45 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[45]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 11) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[45]).b = ZLC.toF (bLC 11) from by decide +kernel,
      show (s544.rows[45]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_12 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 12 σ * wF 12 σ = zF 12 σ := by
  have hrow := rowSat σ h 48 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[48]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 12) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[48]).b = ZLC.toF (⟨0, [(1, 4411)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[48]).c = ZLC.toF (⟨0, [(1, 4412)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_12 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 12 σ * (1 - zF 12 σ) = 0 := by
  have hrow := rowSat σ h 49 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[49]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 12) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[49]).b = ZLC.toF (bLC 12) from by decide +kernel,
      show (s544.rows[49]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_13 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 13 σ * wF 13 σ = zF 13 σ := by
  have hrow := rowSat σ h 52 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[52]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 13) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[52]).b = ZLC.toF (⟨0, [(1, 4416)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[52]).c = ZLC.toF (⟨0, [(1, 4417)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_13 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 13 σ * (1 - zF 13 σ) = 0 := by
  have hrow := rowSat σ h 53 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[53]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 13) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[53]).b = ZLC.toF (bLC 13) from by decide +kernel,
      show (s544.rows[53]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_14 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 14 σ * wF 14 σ = zF 14 σ := by
  have hrow := rowSat σ h 56 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[56]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 14) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[56]).b = ZLC.toF (⟨0, [(1, 4421)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[56]).c = ZLC.toF (⟨0, [(1, 4422)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_14 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 14 σ * (1 - zF 14 σ) = 0 := by
  have hrow := rowSat σ h 57 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[57]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 14) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[57]).b = ZLC.toF (bLC 14) from by decide +kernel,
      show (s544.rows[57]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_15 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 15 σ * wF 15 σ = zF 15 σ := by
  have hrow := rowSat σ h 60 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[60]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 15) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[60]).b = ZLC.toF (⟨0, [(1, 4426)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[60]).c = ZLC.toF (⟨0, [(1, 4427)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_15 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 15 σ * (1 - zF 15 σ) = 0 := by
  have hrow := rowSat σ h 61 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[61]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 15) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[61]).b = ZLC.toF (bLC 15) from by decide +kernel,
      show (s544.rows[61]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_16 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 16 σ * wF 16 σ = zF 16 σ := by
  have hrow := rowSat σ h 64 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[64]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 16) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[64]).b = ZLC.toF (⟨0, [(1, 4431)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[64]).c = ZLC.toF (⟨0, [(1, 4432)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_16 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 16 σ * (1 - zF 16 σ) = 0 := by
  have hrow := rowSat σ h 65 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[65]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 16) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[65]).b = ZLC.toF (bLC 16) from by decide +kernel,
      show (s544.rows[65]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_17 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 17 σ * wF 17 σ = zF 17 σ := by
  have hrow := rowSat σ h 68 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[68]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 17) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[68]).b = ZLC.toF (⟨0, [(1, 4436)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[68]).c = ZLC.toF (⟨0, [(1, 4437)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_17 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 17 σ * (1 - zF 17 σ) = 0 := by
  have hrow := rowSat σ h 69 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[69]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 17) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[69]).b = ZLC.toF (bLC 17) from by decide +kernel,
      show (s544.rows[69]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_18 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 18 σ * wF 18 σ = zF 18 σ := by
  have hrow := rowSat σ h 72 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[72]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 18) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[72]).b = ZLC.toF (⟨0, [(1, 4441)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[72]).c = ZLC.toF (⟨0, [(1, 4442)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_18 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 18 σ * (1 - zF 18 σ) = 0 := by
  have hrow := rowSat σ h 73 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[73]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 18) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[73]).b = ZLC.toF (bLC 18) from by decide +kernel,
      show (s544.rows[73]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_19 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 19 σ * wF 19 σ = zF 19 σ := by
  have hrow := rowSat σ h 76 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[76]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 19) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[76]).b = ZLC.toF (⟨0, [(1, 4446)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[76]).c = ZLC.toF (⟨0, [(1, 4447)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_19 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 19 σ * (1 - zF 19 σ) = 0 := by
  have hrow := rowSat σ h 77 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[77]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 19) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[77]).b = ZLC.toF (bLC 19) from by decide +kernel,
      show (s544.rows[77]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_20 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 20 σ * wF 20 σ = zF 20 σ := by
  have hrow := rowSat σ h 80 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[80]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 20) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[80]).b = ZLC.toF (⟨0, [(1, 4451)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[80]).c = ZLC.toF (⟨0, [(1, 4452)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_20 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 20 σ * (1 - zF 20 σ) = 0 := by
  have hrow := rowSat σ h 81 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[81]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 20) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[81]).b = ZLC.toF (bLC 20) from by decide +kernel,
      show (s544.rows[81]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_21 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 21 σ * wF 21 σ = zF 21 σ := by
  have hrow := rowSat σ h 84 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[84]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 21) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[84]).b = ZLC.toF (⟨0, [(1, 4456)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[84]).c = ZLC.toF (⟨0, [(1, 4457)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_21 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 21 σ * (1 - zF 21 σ) = 0 := by
  have hrow := rowSat σ h 85 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[85]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 21) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[85]).b = ZLC.toF (bLC 21) from by decide +kernel,
      show (s544.rows[85]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_22 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 22 σ * wF 22 σ = zF 22 σ := by
  have hrow := rowSat σ h 88 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[88]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 22) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[88]).b = ZLC.toF (⟨0, [(1, 4461)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[88]).c = ZLC.toF (⟨0, [(1, 4462)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_22 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 22 σ * (1 - zF 22 σ) = 0 := by
  have hrow := rowSat σ h 89 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[89]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 22) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[89]).b = ZLC.toF (bLC 22) from by decide +kernel,
      show (s544.rows[89]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_23 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 23 σ * wF 23 σ = zF 23 σ := by
  have hrow := rowSat σ h 92 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[92]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 23) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[92]).b = ZLC.toF (⟨0, [(1, 4466)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[92]).c = ZLC.toF (⟨0, [(1, 4467)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_23 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 23 σ * (1 - zF 23 σ) = 0 := by
  have hrow := rowSat σ h 93 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[93]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 23) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[93]).b = ZLC.toF (bLC 23) from by decide +kernel,
      show (s544.rows[93]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem E1_24 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 24 σ * wF 24 σ = zF 24 σ := by
  have hrow := rowSat σ h 96 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[96]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 24) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[96]).b = ZLC.toF (⟨0, [(1, 4471)]⟩ : ZLC) from by decide +kernel,
      show (s544.rows[96]).c = ZLC.toF (⟨0, [(1, 4472)]⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, wF, zF, zvar] using hrow

theorem E2_24 (σ : ℕ → F) (h : Sat circuit σ) :
    nF 24 σ * (1 - zF 24 σ) = 0 := by
  have hrow := rowSat σ h 97 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[97]).a = ZLC.toF ((callAt 548).plugs.getD (25 + 24) (LC.cst 0)) from by decide +kernel,
      show (s544.rows[97]).b = ZLC.toF (bLC 24) from by decide +kernel,
      show (s544.rows[97]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, nF, zF, bLC, zvar, sub_eq_add_neg] using hrow


theorem P_0 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 1)).eval σ * (1 - zF 1 σ) = (ZLC.toF (borrow 2)).eval σ := by
  have hrow := rowSat σ h 7 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[7]).a = ZLC.toF (borrow 1) from by decide +kernel,
      show (s544.rows[7]).b = ZLC.toF (bLC 1) from by decide +kernel,
      show (s544.rows[7]).c = ZLC.toF (borrow 2) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_1 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 2)).eval σ * (1 - zF 2 σ) = (ZLC.toF (borrow 3)).eval σ := by
  have hrow := rowSat σ h 11 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[11]).a = ZLC.toF (borrow 2) from by decide +kernel,
      show (s544.rows[11]).b = ZLC.toF (bLC 2) from by decide +kernel,
      show (s544.rows[11]).c = ZLC.toF (borrow 3) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_2 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 3)).eval σ * (1 - zF 3 σ) = (ZLC.toF (borrow 4)).eval σ := by
  have hrow := rowSat σ h 15 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[15]).a = ZLC.toF (borrow 3) from by decide +kernel,
      show (s544.rows[15]).b = ZLC.toF (bLC 3) from by decide +kernel,
      show (s544.rows[15]).c = ZLC.toF (borrow 4) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_3 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 4)).eval σ * (1 - zF 4 σ) = (ZLC.toF (borrow 5)).eval σ := by
  have hrow := rowSat σ h 19 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[19]).a = ZLC.toF (borrow 4) from by decide +kernel,
      show (s544.rows[19]).b = ZLC.toF (bLC 4) from by decide +kernel,
      show (s544.rows[19]).c = ZLC.toF (borrow 5) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_4 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 5)).eval σ * (1 - zF 5 σ) = (ZLC.toF (borrow 6)).eval σ := by
  have hrow := rowSat σ h 23 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[23]).a = ZLC.toF (borrow 5) from by decide +kernel,
      show (s544.rows[23]).b = ZLC.toF (bLC 5) from by decide +kernel,
      show (s544.rows[23]).c = ZLC.toF (borrow 6) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_5 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 6)).eval σ * (1 - zF 6 σ) = (ZLC.toF (borrow 7)).eval σ := by
  have hrow := rowSat σ h 27 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[27]).a = ZLC.toF (borrow 6) from by decide +kernel,
      show (s544.rows[27]).b = ZLC.toF (bLC 6) from by decide +kernel,
      show (s544.rows[27]).c = ZLC.toF (borrow 7) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_6 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 7)).eval σ * (1 - zF 7 σ) = (ZLC.toF (borrow 8)).eval σ := by
  have hrow := rowSat σ h 31 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[31]).a = ZLC.toF (borrow 7) from by decide +kernel,
      show (s544.rows[31]).b = ZLC.toF (bLC 7) from by decide +kernel,
      show (s544.rows[31]).c = ZLC.toF (borrow 8) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_7 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 8)).eval σ * (1 - zF 8 σ) = (ZLC.toF (borrow 9)).eval σ := by
  have hrow := rowSat σ h 35 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[35]).a = ZLC.toF (borrow 8) from by decide +kernel,
      show (s544.rows[35]).b = ZLC.toF (bLC 8) from by decide +kernel,
      show (s544.rows[35]).c = ZLC.toF (borrow 9) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_8 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 9)).eval σ * (1 - zF 9 σ) = (ZLC.toF (borrow 10)).eval σ := by
  have hrow := rowSat σ h 39 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[39]).a = ZLC.toF (borrow 9) from by decide +kernel,
      show (s544.rows[39]).b = ZLC.toF (bLC 9) from by decide +kernel,
      show (s544.rows[39]).c = ZLC.toF (borrow 10) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_9 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 10)).eval σ * (1 - zF 10 σ) = (ZLC.toF (borrow 11)).eval σ := by
  have hrow := rowSat σ h 43 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[43]).a = ZLC.toF (borrow 10) from by decide +kernel,
      show (s544.rows[43]).b = ZLC.toF (bLC 10) from by decide +kernel,
      show (s544.rows[43]).c = ZLC.toF (borrow 11) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_10 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 11)).eval σ * (1 - zF 11 σ) = (ZLC.toF (borrow 12)).eval σ := by
  have hrow := rowSat σ h 47 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[47]).a = ZLC.toF (borrow 11) from by decide +kernel,
      show (s544.rows[47]).b = ZLC.toF (bLC 11) from by decide +kernel,
      show (s544.rows[47]).c = ZLC.toF (borrow 12) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_11 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 12)).eval σ * (1 - zF 12 σ) = (ZLC.toF (borrow 13)).eval σ := by
  have hrow := rowSat σ h 51 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[51]).a = ZLC.toF (borrow 12) from by decide +kernel,
      show (s544.rows[51]).b = ZLC.toF (bLC 12) from by decide +kernel,
      show (s544.rows[51]).c = ZLC.toF (borrow 13) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_12 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 13)).eval σ * (1 - zF 13 σ) = (ZLC.toF (borrow 14)).eval σ := by
  have hrow := rowSat σ h 55 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[55]).a = ZLC.toF (borrow 13) from by decide +kernel,
      show (s544.rows[55]).b = ZLC.toF (bLC 13) from by decide +kernel,
      show (s544.rows[55]).c = ZLC.toF (borrow 14) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_13 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 14)).eval σ * (1 - zF 14 σ) = (ZLC.toF (borrow 15)).eval σ := by
  have hrow := rowSat σ h 59 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[59]).a = ZLC.toF (borrow 14) from by decide +kernel,
      show (s544.rows[59]).b = ZLC.toF (bLC 14) from by decide +kernel,
      show (s544.rows[59]).c = ZLC.toF (borrow 15) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_14 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 15)).eval σ * (1 - zF 15 σ) = (ZLC.toF (borrow 16)).eval σ := by
  have hrow := rowSat σ h 63 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[63]).a = ZLC.toF (borrow 15) from by decide +kernel,
      show (s544.rows[63]).b = ZLC.toF (bLC 15) from by decide +kernel,
      show (s544.rows[63]).c = ZLC.toF (borrow 16) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_15 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 16)).eval σ * (1 - zF 16 σ) = (ZLC.toF (borrow 17)).eval σ := by
  have hrow := rowSat σ h 67 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[67]).a = ZLC.toF (borrow 16) from by decide +kernel,
      show (s544.rows[67]).b = ZLC.toF (bLC 16) from by decide +kernel,
      show (s544.rows[67]).c = ZLC.toF (borrow 17) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_16 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 17)).eval σ * (1 - zF 17 σ) = (ZLC.toF (borrow 18)).eval σ := by
  have hrow := rowSat σ h 71 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[71]).a = ZLC.toF (borrow 17) from by decide +kernel,
      show (s544.rows[71]).b = ZLC.toF (bLC 17) from by decide +kernel,
      show (s544.rows[71]).c = ZLC.toF (borrow 18) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_17 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 18)).eval σ * (1 - zF 18 σ) = (ZLC.toF (borrow 19)).eval σ := by
  have hrow := rowSat σ h 75 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[75]).a = ZLC.toF (borrow 18) from by decide +kernel,
      show (s544.rows[75]).b = ZLC.toF (bLC 18) from by decide +kernel,
      show (s544.rows[75]).c = ZLC.toF (borrow 19) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_18 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 19)).eval σ * (1 - zF 19 σ) = (ZLC.toF (borrow 20)).eval σ := by
  have hrow := rowSat σ h 79 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[79]).a = ZLC.toF (borrow 19) from by decide +kernel,
      show (s544.rows[79]).b = ZLC.toF (bLC 19) from by decide +kernel,
      show (s544.rows[79]).c = ZLC.toF (borrow 20) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_19 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 20)).eval σ * (1 - zF 20 σ) = (ZLC.toF (borrow 21)).eval σ := by
  have hrow := rowSat σ h 83 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[83]).a = ZLC.toF (borrow 20) from by decide +kernel,
      show (s544.rows[83]).b = ZLC.toF (bLC 20) from by decide +kernel,
      show (s544.rows[83]).c = ZLC.toF (borrow 21) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_20 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 21)).eval σ * (1 - zF 21 σ) = (ZLC.toF (borrow 22)).eval σ := by
  have hrow := rowSat σ h 87 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[87]).a = ZLC.toF (borrow 21) from by decide +kernel,
      show (s544.rows[87]).b = ZLC.toF (bLC 21) from by decide +kernel,
      show (s544.rows[87]).c = ZLC.toF (borrow 22) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_21 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 22)).eval σ * (1 - zF 22 σ) = (ZLC.toF (borrow 23)).eval σ := by
  have hrow := rowSat σ h 91 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[91]).a = ZLC.toF (borrow 22) from by decide +kernel,
      show (s544.rows[91]).b = ZLC.toF (bLC 22) from by decide +kernel,
      show (s544.rows[91]).c = ZLC.toF (borrow 23) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_22 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 23)).eval σ * (1 - zF 23 σ) = (ZLC.toF (borrow 24)).eval σ := by
  have hrow := rowSat σ h 95 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[95]).a = ZLC.toF (borrow 23) from by decide +kernel,
      show (s544.rows[95]).b = ZLC.toF (bLC 23) from by decide +kernel,
      show (s544.rows[95]).c = ZLC.toF (borrow 24) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem P_23 (σ : ℕ → F) (h : Sat circuit σ) :
    (ZLC.toF (borrow 24)).eval σ * (1 - zF 24 σ) = (ZLC.toF (borrow 25)).eval σ := by
  have hrow := rowSat σ h 99 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[99]).a = ZLC.toF (borrow 24) from by decide +kernel,
      show (s544.rows[99]).b = ZLC.toF (bLC 24) from by decide +kernel,
      show (s544.rows[99]).c = ZLC.toF (borrow 25) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval, zF, bLC, zvar, sub_eq_add_neg] using hrow

theorem T (σ : ℕ → F) (h : Sat circuit σ) : (ZLC.toF (borrow 25)).eval σ = 0 := by
  have hrow := rowSat σ h 100 (by decide)
  rw [Xark.R1cs.Row.Sat] at hrow
  rw [show (s544.rows[100]).a = ZLC.toF (borrow 25) from by decide +kernel,
      show (s544.rows[100]).b = ZLC.toF (⟨1, []⟩ : ZLC) from by decide +kernel,
      show (s544.rows[100]).c = ZLC.toF (⟨0, []⟩ : ZLC) from by decide +kernel] at hrow
  simpa [ZLC.toF, Xark.R1cs.LC.eval] using hrow

/-- The `is_zero` bit of limb `i`, as a field value. -/
def bF (i : ℕ) (σ : ℕ → F) : F := 1 - zF i σ

/-- The borrow vector as a field value. -/
def borrowF (i : ℕ) (σ : ℕ → F) : F := (ZLC.toF (borrow i)).eval σ

theorem bBit_0 (σ : ℕ → F) (h : Sat circuit σ) : bF 0 σ = 0 ∨ bF 0 σ = 1 := by
  by_cases hn : nF 0 σ = 0
  · right
    have e1 := E1_0 σ h
    rw [hn] at e1
    have hz : zF 0 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_0 σ h
    have hb : 1 - zF 0 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_1 (σ : ℕ → F) (h : Sat circuit σ) : bF 1 σ = 0 ∨ bF 1 σ = 1 := by
  by_cases hn : nF 1 σ = 0
  · right
    have e1 := E1_1 σ h
    rw [hn] at e1
    have hz : zF 1 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_1 σ h
    have hb : 1 - zF 1 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_2 (σ : ℕ → F) (h : Sat circuit σ) : bF 2 σ = 0 ∨ bF 2 σ = 1 := by
  by_cases hn : nF 2 σ = 0
  · right
    have e1 := E1_2 σ h
    rw [hn] at e1
    have hz : zF 2 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_2 σ h
    have hb : 1 - zF 2 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_3 (σ : ℕ → F) (h : Sat circuit σ) : bF 3 σ = 0 ∨ bF 3 σ = 1 := by
  by_cases hn : nF 3 σ = 0
  · right
    have e1 := E1_3 σ h
    rw [hn] at e1
    have hz : zF 3 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_3 σ h
    have hb : 1 - zF 3 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_4 (σ : ℕ → F) (h : Sat circuit σ) : bF 4 σ = 0 ∨ bF 4 σ = 1 := by
  by_cases hn : nF 4 σ = 0
  · right
    have e1 := E1_4 σ h
    rw [hn] at e1
    have hz : zF 4 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_4 σ h
    have hb : 1 - zF 4 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_5 (σ : ℕ → F) (h : Sat circuit σ) : bF 5 σ = 0 ∨ bF 5 σ = 1 := by
  by_cases hn : nF 5 σ = 0
  · right
    have e1 := E1_5 σ h
    rw [hn] at e1
    have hz : zF 5 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_5 σ h
    have hb : 1 - zF 5 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_6 (σ : ℕ → F) (h : Sat circuit σ) : bF 6 σ = 0 ∨ bF 6 σ = 1 := by
  by_cases hn : nF 6 σ = 0
  · right
    have e1 := E1_6 σ h
    rw [hn] at e1
    have hz : zF 6 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_6 σ h
    have hb : 1 - zF 6 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_7 (σ : ℕ → F) (h : Sat circuit σ) : bF 7 σ = 0 ∨ bF 7 σ = 1 := by
  by_cases hn : nF 7 σ = 0
  · right
    have e1 := E1_7 σ h
    rw [hn] at e1
    have hz : zF 7 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_7 σ h
    have hb : 1 - zF 7 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_8 (σ : ℕ → F) (h : Sat circuit σ) : bF 8 σ = 0 ∨ bF 8 σ = 1 := by
  by_cases hn : nF 8 σ = 0
  · right
    have e1 := E1_8 σ h
    rw [hn] at e1
    have hz : zF 8 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_8 σ h
    have hb : 1 - zF 8 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_9 (σ : ℕ → F) (h : Sat circuit σ) : bF 9 σ = 0 ∨ bF 9 σ = 1 := by
  by_cases hn : nF 9 σ = 0
  · right
    have e1 := E1_9 σ h
    rw [hn] at e1
    have hz : zF 9 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_9 σ h
    have hb : 1 - zF 9 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_10 (σ : ℕ → F) (h : Sat circuit σ) : bF 10 σ = 0 ∨ bF 10 σ = 1 := by
  by_cases hn : nF 10 σ = 0
  · right
    have e1 := E1_10 σ h
    rw [hn] at e1
    have hz : zF 10 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_10 σ h
    have hb : 1 - zF 10 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_11 (σ : ℕ → F) (h : Sat circuit σ) : bF 11 σ = 0 ∨ bF 11 σ = 1 := by
  by_cases hn : nF 11 σ = 0
  · right
    have e1 := E1_11 σ h
    rw [hn] at e1
    have hz : zF 11 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_11 σ h
    have hb : 1 - zF 11 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_12 (σ : ℕ → F) (h : Sat circuit σ) : bF 12 σ = 0 ∨ bF 12 σ = 1 := by
  by_cases hn : nF 12 σ = 0
  · right
    have e1 := E1_12 σ h
    rw [hn] at e1
    have hz : zF 12 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_12 σ h
    have hb : 1 - zF 12 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_13 (σ : ℕ → F) (h : Sat circuit σ) : bF 13 σ = 0 ∨ bF 13 σ = 1 := by
  by_cases hn : nF 13 σ = 0
  · right
    have e1 := E1_13 σ h
    rw [hn] at e1
    have hz : zF 13 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_13 σ h
    have hb : 1 - zF 13 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_14 (σ : ℕ → F) (h : Sat circuit σ) : bF 14 σ = 0 ∨ bF 14 σ = 1 := by
  by_cases hn : nF 14 σ = 0
  · right
    have e1 := E1_14 σ h
    rw [hn] at e1
    have hz : zF 14 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_14 σ h
    have hb : 1 - zF 14 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_15 (σ : ℕ → F) (h : Sat circuit σ) : bF 15 σ = 0 ∨ bF 15 σ = 1 := by
  by_cases hn : nF 15 σ = 0
  · right
    have e1 := E1_15 σ h
    rw [hn] at e1
    have hz : zF 15 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_15 σ h
    have hb : 1 - zF 15 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_16 (σ : ℕ → F) (h : Sat circuit σ) : bF 16 σ = 0 ∨ bF 16 σ = 1 := by
  by_cases hn : nF 16 σ = 0
  · right
    have e1 := E1_16 σ h
    rw [hn] at e1
    have hz : zF 16 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_16 σ h
    have hb : 1 - zF 16 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_17 (σ : ℕ → F) (h : Sat circuit σ) : bF 17 σ = 0 ∨ bF 17 σ = 1 := by
  by_cases hn : nF 17 σ = 0
  · right
    have e1 := E1_17 σ h
    rw [hn] at e1
    have hz : zF 17 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_17 σ h
    have hb : 1 - zF 17 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_18 (σ : ℕ → F) (h : Sat circuit σ) : bF 18 σ = 0 ∨ bF 18 σ = 1 := by
  by_cases hn : nF 18 σ = 0
  · right
    have e1 := E1_18 σ h
    rw [hn] at e1
    have hz : zF 18 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_18 σ h
    have hb : 1 - zF 18 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_19 (σ : ℕ → F) (h : Sat circuit σ) : bF 19 σ = 0 ∨ bF 19 σ = 1 := by
  by_cases hn : nF 19 σ = 0
  · right
    have e1 := E1_19 σ h
    rw [hn] at e1
    have hz : zF 19 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_19 σ h
    have hb : 1 - zF 19 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_20 (σ : ℕ → F) (h : Sat circuit σ) : bF 20 σ = 0 ∨ bF 20 σ = 1 := by
  by_cases hn : nF 20 σ = 0
  · right
    have e1 := E1_20 σ h
    rw [hn] at e1
    have hz : zF 20 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_20 σ h
    have hb : 1 - zF 20 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_21 (σ : ℕ → F) (h : Sat circuit σ) : bF 21 σ = 0 ∨ bF 21 σ = 1 := by
  by_cases hn : nF 21 σ = 0
  · right
    have e1 := E1_21 σ h
    rw [hn] at e1
    have hz : zF 21 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_21 σ h
    have hb : 1 - zF 21 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_22 (σ : ℕ → F) (h : Sat circuit σ) : bF 22 σ = 0 ∨ bF 22 σ = 1 := by
  by_cases hn : nF 22 σ = 0
  · right
    have e1 := E1_22 σ h
    rw [hn] at e1
    have hz : zF 22 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_22 σ h
    have hb : 1 - zF 22 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_23 (σ : ℕ → F) (h : Sat circuit σ) : bF 23 σ = 0 ∨ bF 23 σ = 1 := by
  by_cases hn : nF 23 σ = 0
  · right
    have e1 := E1_23 σ h
    rw [hn] at e1
    have hz : zF 23 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_23 σ h
    have hb : 1 - zF 23 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem bBit_24 (σ : ℕ → F) (h : Sat circuit σ) : bF 24 σ = 0 ∨ bF 24 σ = 1 := by
  by_cases hn : nF 24 σ = 0
  · right
    have e1 := E1_24 σ h
    rw [hn] at e1
    have hz : zF 24 σ = 0 := by simpa using e1.symm
    simp [bF, hz]
  · left
    have e2 := E2_24 σ h
    have hb : 1 - zF 24 σ = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact absurd h' hn
      · exact h'
    simpa [bF] using hb

theorem borrowBit_0 (σ : ℕ → F) : borrowF 0 σ = 0 ∨ borrowF 0 σ = 1 := by
  right
  simp [borrowF, borrow, ZLC.toF, Xark.R1cs.LC.eval]

theorem borrowBit_1 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 1 σ = 0 ∨ borrowF 1 σ = 1 := by
  have hb : borrowF 1 σ = bF 0 σ := by
    simp [borrowF, borrow, bLC, bF, zF, zvar, ZLC.toF, Xark.R1cs.LC.eval, sub_eq_add_neg]
  rw [hb]
  exact bBit_0 σ h

theorem borrowBit_2 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 2 σ = 0 ∨ borrowF 2 σ = 1 := by
  have hp := P_0 σ h
  have hrec : borrowF 2 σ = borrowF 1 σ * bF 1 σ := by
    rw [show borrowF 2 σ = (ZLC.toF (borrow 2)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_1 σ h with h1 | h1 <;> rcases bBit_1 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_3 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 3 σ = 0 ∨ borrowF 3 σ = 1 := by
  have hp := P_1 σ h
  have hrec : borrowF 3 σ = borrowF 2 σ * bF 2 σ := by
    rw [show borrowF 3 σ = (ZLC.toF (borrow 3)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_2 σ h with h1 | h1 <;> rcases bBit_2 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_4 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 4 σ = 0 ∨ borrowF 4 σ = 1 := by
  have hp := P_2 σ h
  have hrec : borrowF 4 σ = borrowF 3 σ * bF 3 σ := by
    rw [show borrowF 4 σ = (ZLC.toF (borrow 4)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_3 σ h with h1 | h1 <;> rcases bBit_3 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_5 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 5 σ = 0 ∨ borrowF 5 σ = 1 := by
  have hp := P_3 σ h
  have hrec : borrowF 5 σ = borrowF 4 σ * bF 4 σ := by
    rw [show borrowF 5 σ = (ZLC.toF (borrow 5)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_4 σ h with h1 | h1 <;> rcases bBit_4 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_6 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 6 σ = 0 ∨ borrowF 6 σ = 1 := by
  have hp := P_4 σ h
  have hrec : borrowF 6 σ = borrowF 5 σ * bF 5 σ := by
    rw [show borrowF 6 σ = (ZLC.toF (borrow 6)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_5 σ h with h1 | h1 <;> rcases bBit_5 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_7 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 7 σ = 0 ∨ borrowF 7 σ = 1 := by
  have hp := P_5 σ h
  have hrec : borrowF 7 σ = borrowF 6 σ * bF 6 σ := by
    rw [show borrowF 7 σ = (ZLC.toF (borrow 7)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_6 σ h with h1 | h1 <;> rcases bBit_6 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_8 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 8 σ = 0 ∨ borrowF 8 σ = 1 := by
  have hp := P_6 σ h
  have hrec : borrowF 8 σ = borrowF 7 σ * bF 7 σ := by
    rw [show borrowF 8 σ = (ZLC.toF (borrow 8)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_7 σ h with h1 | h1 <;> rcases bBit_7 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_9 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 9 σ = 0 ∨ borrowF 9 σ = 1 := by
  have hp := P_7 σ h
  have hrec : borrowF 9 σ = borrowF 8 σ * bF 8 σ := by
    rw [show borrowF 9 σ = (ZLC.toF (borrow 9)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_8 σ h with h1 | h1 <;> rcases bBit_8 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_10 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 10 σ = 0 ∨ borrowF 10 σ = 1 := by
  have hp := P_8 σ h
  have hrec : borrowF 10 σ = borrowF 9 σ * bF 9 σ := by
    rw [show borrowF 10 σ = (ZLC.toF (borrow 10)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_9 σ h with h1 | h1 <;> rcases bBit_9 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_11 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 11 σ = 0 ∨ borrowF 11 σ = 1 := by
  have hp := P_9 σ h
  have hrec : borrowF 11 σ = borrowF 10 σ * bF 10 σ := by
    rw [show borrowF 11 σ = (ZLC.toF (borrow 11)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_10 σ h with h1 | h1 <;> rcases bBit_10 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_12 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 12 σ = 0 ∨ borrowF 12 σ = 1 := by
  have hp := P_10 σ h
  have hrec : borrowF 12 σ = borrowF 11 σ * bF 11 σ := by
    rw [show borrowF 12 σ = (ZLC.toF (borrow 12)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_11 σ h with h1 | h1 <;> rcases bBit_11 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_13 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 13 σ = 0 ∨ borrowF 13 σ = 1 := by
  have hp := P_11 σ h
  have hrec : borrowF 13 σ = borrowF 12 σ * bF 12 σ := by
    rw [show borrowF 13 σ = (ZLC.toF (borrow 13)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_12 σ h with h1 | h1 <;> rcases bBit_12 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_14 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 14 σ = 0 ∨ borrowF 14 σ = 1 := by
  have hp := P_12 σ h
  have hrec : borrowF 14 σ = borrowF 13 σ * bF 13 σ := by
    rw [show borrowF 14 σ = (ZLC.toF (borrow 14)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_13 σ h with h1 | h1 <;> rcases bBit_13 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_15 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 15 σ = 0 ∨ borrowF 15 σ = 1 := by
  have hp := P_13 σ h
  have hrec : borrowF 15 σ = borrowF 14 σ * bF 14 σ := by
    rw [show borrowF 15 σ = (ZLC.toF (borrow 15)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_14 σ h with h1 | h1 <;> rcases bBit_14 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_16 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 16 σ = 0 ∨ borrowF 16 σ = 1 := by
  have hp := P_14 σ h
  have hrec : borrowF 16 σ = borrowF 15 σ * bF 15 σ := by
    rw [show borrowF 16 σ = (ZLC.toF (borrow 16)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_15 σ h with h1 | h1 <;> rcases bBit_15 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_17 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 17 σ = 0 ∨ borrowF 17 σ = 1 := by
  have hp := P_15 σ h
  have hrec : borrowF 17 σ = borrowF 16 σ * bF 16 σ := by
    rw [show borrowF 17 σ = (ZLC.toF (borrow 17)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_16 σ h with h1 | h1 <;> rcases bBit_16 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_18 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 18 σ = 0 ∨ borrowF 18 σ = 1 := by
  have hp := P_16 σ h
  have hrec : borrowF 18 σ = borrowF 17 σ * bF 17 σ := by
    rw [show borrowF 18 σ = (ZLC.toF (borrow 18)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_17 σ h with h1 | h1 <;> rcases bBit_17 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_19 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 19 σ = 0 ∨ borrowF 19 σ = 1 := by
  have hp := P_17 σ h
  have hrec : borrowF 19 σ = borrowF 18 σ * bF 18 σ := by
    rw [show borrowF 19 σ = (ZLC.toF (borrow 19)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_18 σ h with h1 | h1 <;> rcases bBit_18 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_20 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 20 σ = 0 ∨ borrowF 20 σ = 1 := by
  have hp := P_18 σ h
  have hrec : borrowF 20 σ = borrowF 19 σ * bF 19 σ := by
    rw [show borrowF 20 σ = (ZLC.toF (borrow 20)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_19 σ h with h1 | h1 <;> rcases bBit_19 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_21 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 21 σ = 0 ∨ borrowF 21 σ = 1 := by
  have hp := P_19 σ h
  have hrec : borrowF 21 σ = borrowF 20 σ * bF 20 σ := by
    rw [show borrowF 21 σ = (ZLC.toF (borrow 21)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_20 σ h with h1 | h1 <;> rcases bBit_20 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_22 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 22 σ = 0 ∨ borrowF 22 σ = 1 := by
  have hp := P_20 σ h
  have hrec : borrowF 22 σ = borrowF 21 σ * bF 21 σ := by
    rw [show borrowF 22 σ = (ZLC.toF (borrow 22)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_21 σ h with h1 | h1 <;> rcases bBit_21 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_23 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 23 σ = 0 ∨ borrowF 23 σ = 1 := by
  have hp := P_21 σ h
  have hrec : borrowF 23 σ = borrowF 22 σ * bF 22 σ := by
    rw [show borrowF 23 σ = (ZLC.toF (borrow 23)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_22 σ h with h1 | h1 <;> rcases bBit_22 σ h with h2 | h2 <;> simp [h1, h2]

theorem borrowBit_24 (σ : ℕ → F) (h : Sat circuit σ) : borrowF 24 σ = 0 ∨ borrowF 24 σ = 1 := by
  have hp := P_22 σ h
  have hrec : borrowF 24 σ = borrowF 23 σ * bF 23 σ := by
    rw [show borrowF 24 σ = (ZLC.toF (borrow 24)).eval σ from rfl]
    rw [← hp]
    simp [borrowF, bF]
  rw [hrec]
  rcases borrowBit_23 σ h with h1 | h1 <;> rcases bBit_23 σ h with h2 | h2 <;> simp [h1, h2]


end Xark.Circuits.Rsa2048Pkcs1Sha256
