/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.XVerify
import Formal.Circuits.Rsa2048Pkcs1Sha256.ConvertWide

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The `Rsa2048Pkcs1Sha256Hashed` circuit at the public input: `n` and `sig` are the 17×121 limbs

`XVerify.lean` states the chain on `xChainN` and `xSig`, the values of the *converted*
25×82 limb arrays the first square (`xcallAt 11205`) carries. Those arrays are one layer
below the public input: `s11201`'s `convert_wide` blocks re-limb the 17×121 numbers the
`range_check_limbs::<17, 121>` reader at `s11199`/`s11200` reads from the public plugs
`53 … 69` (`n`) and the signature variables (`sig`).

This file ties the two layers together, reusing the words proof rather than re-deriving
the conversion rows:

* `Transport.wChainN_sigmaW` / `wSig_sigmaW` read the chain's two limbs off the words
  circuit's `sigmaW` assignment;
* `WordsCong.wChainN_eq` / `wChainA0_eq` write the words chain's numbers as the converted
  limbs' weighted sums;
* `ConvertWide.n_convert_eq` / `s_convert_eq` — instantiated at `sigmaW σ`, with
  `Transport.sat_words σ h` supplying the words circuit's `Sat` — telescope those to the
  17 input limbs;
* `Transport.sigmaW_small` identifies the words input limbs with the new circuit's input
  reader's plugs (`Tail.xnIn`, `Tail.xsIn`).

`xChainN_eq_public` / `xSig_eq_public` then name the same numbers on the public input
reader (`xcallAt 0` / `xcallAt 1`, whose plugs are `Rsa2048Pkcs1Sha256Hashed.publics`), so a caller
that only knows the public assignment gets the chain's `n` and `sig`.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Circuits.Rsa2048Pkcs1Sha256 (pn pv limb)
open Xark.Rsa.GroupedColumns (val W)

/-! ## The input limbs of the two circuits -/

/-- The modulus reader's limb `i` is the new circuit's variable `i + 53`. -/
theorem xnIn_getD {i : ℕ} (hi : i < 17) : xnIn.getD i 0 = i + 53 := by
  interval_cases i <;> rfl

/-- The signature reader's limb `i` is the new circuit's variable `i + 4184`. -/
theorem xsIn_getD {i : ℕ} (hi : i < 17) : xsIn.getD i 0 = i + 4184 := by
  interval_cases i <;> rfl

/-- The words circuit's modulus limbs are the variable indices `0 … 16`. -/
theorem nIn_getD {i : ℕ} (hi : i < 17) : Xark.Circuits.Rsa2048Pkcs1Sha256.nIn.getD i 0 = i := by
  have h : Xark.Circuits.Rsa2048Pkcs1Sha256.nIn = List.range 17 := by decide +kernel
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_range hi, Option.getD_some]

/-- The words circuit's signature limbs are the variables `4131 … 4147`. -/
theorem sIn_getD {i : ℕ} (hi : i < 17) : Xark.Circuits.Rsa2048Pkcs1Sha256.sIn.getD i 0 = 4131 + i := by
  interval_cases i <;> rfl

/-- **`xN` at a words input limb is the new circuit's input limb.** -/
theorem xN_sigmaW (σ : ℕ → F) {i : ℕ} (hi : i < 17) :
    Xark.Circuits.Rsa2048Pkcs1Sha256.xN (sigmaW σ) i = ((σ (xnIn.getD i 0)).val : ℤ) := by
  rw [Xark.Circuits.Rsa2048Pkcs1Sha256.xN, nIn_getD hi, xnIn_getD hi,
    sigmaW_small (σ := σ) (v := i) (by omega)]

/-- **`xS` at a words input limb is the new circuit's input limb.** -/
theorem xS_sigmaW (σ : ℕ → F) {i : ℕ} (hi : i < 17) :
    Xark.Circuits.Rsa2048Pkcs1Sha256.xS (sigmaW σ) i = ((σ (xsIn.getD i 0)).val : ℤ) := by
  rw [Xark.Circuits.Rsa2048Pkcs1Sha256.xS, sIn_getD hi, xsIn_getD hi,
    sigmaW_small (σ := σ) (v := 4131 + i) (by omega)]
  have hidx : 4131 + i + 53 = i + 4184 := by omega
  rw [hidx]

/-! ## The chain's numbers as 17×121 input limbs -/

/-- **The chain's modulus is the modulus input's 17×121 number.** -/
theorem xChainN_eq_inputs (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xChainN σ = ∑ i ∈ Finset.range 17, ((σ (xnIn.getD i 0)).val : ℤ) * 2 ^ (121 * i) := by
  rw [← wChainN_sigmaW σ, Xark.Circuits.Rsa2048Pkcs1Sha256.wChainN_eq,
    Xark.Circuits.Rsa2048Pkcs1Sha256.n_convert_eq (sigmaW σ) (sat_words σ h)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [xN_sigmaW σ (Finset.mem_range.mp hi)]

/-- **The chain's signature is the signature input's 17×121 number.** -/
theorem xSig_eq_inputs (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xSig σ = ∑ i ∈ Finset.range 17, ((σ (xsIn.getD i 0)).val : ℤ) * 2 ^ (121 * i) := by
  rw [← wSig_sigmaW σ]
  change Xark.Circuits.Rsa2048Pkcs1Sha256.wChainA (sigmaW σ) 0
    = ∑ i ∈ Finset.range 17, ((σ (xsIn.getD i 0)).val : ℤ) * 2 ^ (121 * i)
  rw [Xark.Circuits.Rsa2048Pkcs1Sha256.wChainA0_eq,
    Xark.Circuits.Rsa2048Pkcs1Sha256.s_convert_eq (sigmaW σ) (sat_words σ h)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [xS_sigmaW σ (Finset.mem_range.mp hi)]

/-! ## The public input's limbs -/

/-- The public input reader's plug value is the modulus's input limb. -/
theorem xpn_in_eq0 (σ : ℕ → F) {j : ℕ} (hj : j < 17) :
    pn (xcallAt 0) σ j = (σ (xnIn.getD j 0)).val := by
  have h := Xark.Circuits.Rsa2048Pkcs1Sha256.pn_congr (c := xcallAt 0) (c' := xcallAt 11199) σ
    (i := j) (i' := j) (by rw [xnIn_reader_eq])
  exact h.trans (xpn_in_eq σ hj)

/-- The signature input reader's plug value is the signature's input limb. -/
theorem xps_in_eq0 (σ : ℕ → F) {j : ℕ} (hj : j < 17) :
    pn (xcallAt 1) σ j = (σ (xsIn.getD j 0)).val := by
  have h := Xark.Circuits.Rsa2048Pkcs1Sha256.pn_congr (c := xcallAt 1) (c' := xcallAt 11200) σ
    (i := j) (i' := j) (by rw [xsIn_reader_eq])
  exact h.trans (xps_in_eq σ hj)

/-- **The chain's modulus is the public input's 17×121 number.** -/
theorem xChainN_eq_public (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xChainN σ = ∑ i ∈ Finset.range 17,
      ((pn (xcallAt 0) σ i : ℤ)) * 2 ^ (121 * i) := by
  rw [xChainN_eq_inputs σ h]
  exact Finset.sum_congr rfl fun i hi => by
    rw [xpn_in_eq0 σ (Finset.mem_range.mp hi)]

/-- **The chain's signature is the public input's 17×121 number.** -/
theorem xSig_eq_public (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xSig σ = ∑ i ∈ Finset.range 17,
      ((pn (xcallAt 1) σ i : ℤ)) * 2 ^ (121 * i) := by
  rw [xSig_eq_inputs σ h]
  exact Finset.sum_congr rfl fun i hi => by
    rw [xps_in_eq0 σ (Finset.mem_range.mp hi)]

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
