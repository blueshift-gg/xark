/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Em

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The `LC.bind` / canonicalization layer of the RSA-tail transport

`Transport.lean` carries every row of the words circuit to the new circuit by a piecewise
relabelling `rhoF : ℕ → GLC` that sends a variable to a *linear combination*, not to a
variable: the words digest bytes and `to_bits` witnesses are fabricated from the new
circuit's single digest-bit variables (`Em.xDigestBit`). `LC.eval_bind` says that a row
`r.bind rhoF` evaluated under `σ` is `r` evaluated under the pushed-through assignment
`fun v => (rhoF v).eval σ`, so the transport works in both directions:

* `sat_bind_iff`: `Sat` of the bound rows under `σ` iff `Sat` of the original rows under
  the pushed-through assignment.
* `canonLC` / `canonRow`: the exported rows are the frontend's normal form — each
  variable merged into its first occurrence, zeros dropped (`Xark.R1cs.normTerms`) —
  while `LC.bind` keeps the substituted row's term order, so the row equalities are
  stated after normalizing both sides. `eval_canonLC` / `canonRow_sat` say the value is
  unchanged and `sat_canonRows` lifts that to a row list; `sat_bind_canon` is
  `sat_bind_iff` in that canonical shape.

This file is only that layer. The 25 terminal `grouped_columns` rows are one
`decide +kernel` row equality in `Transport.lean` (`row_87`), under the same `rhoF`
substitution as every other segment.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template

/-! ## Rows transport across a variable → linear-combination substitution -/

/-- The substitution is exact on rows, not only sound: the bound rows hold under `σ` iff
the original rows hold under `σ` pushed through `ρ`. -/
theorem sat_bind_iff {σ : ℕ → F} {ρ : ℕ → GLC} {rows : List GRow} :
    Sat (rows.map fun r => ⟨r.a.bind ρ, r.b.bind ρ, r.c.bind ρ⟩) σ
      ↔ Sat rows (fun v => (ρ v).eval σ) := by
  constructor
  · intro h r hr
    simpa only [Row.Sat, LC.eval_bind] using h _ (List.mem_map_of_mem hr)
  · intro h r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    simpa only [Row.Sat, LC.eval_bind] using h r' hr'

/-! ## A canonical term order

The exported rows hold their terms sorted by variable with duplicates merged and zeros
dropped. `LC.bind` instead keeps the substituted row's term order, so the row equalities
are stated after normalizing both sides with `Xark.R1cs.normTerms` (the frontend's normal
form: sorted, merged, zeros dropped; `Xark.R1cs.eval_normTerms` says the value is
unchanged). -/

/-- The canonical form of a combination: sorted by variable, merged, zeros dropped. -/
def canonLC (l : GLC) : GLC :=
  ⟨l.const, Xark.R1cs.normTerms Xark.Circuits.Rsa2048Pkcs1Sha256.leNat l.terms⟩

/-- The canonical form of each of a row's three combinations. -/
def canonRow (r : GRow) : GRow := ⟨canonLC r.a, canonLC r.b, canonLC r.c⟩

/-- **The canonical form keeps the value.** -/
theorem eval_canonLC (l : GLC) (σ : ℕ → F) : (canonLC l).eval σ = l.eval σ := by
  simp only [canonLC, LC.eval, Xark.R1cs.eval_normTerms]

/-- Rows with the same values are satisfied by the same assignments. -/
theorem canonRow_sat {r : GRow} {σ : ℕ → F} : (canonRow r).Sat σ ↔ r.Sat σ := by
  simp only [Row.Sat, canonRow, eval_canonLC]

/-- `Sat` of a row list is `Sat` of its canonical form. -/
theorem sat_canonRows {rows : List GRow} {σ : ℕ → F} :
    Sat (rows.map canonRow) σ ↔ Sat rows σ := by
  constructor
  · intro h r hr
    exact canonRow_sat.mp (h _ (List.mem_map_of_mem hr))
  · intro h r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact canonRow_sat.mpr (h r' hr')

/-- **`Sat` under an LC substitution, after canonicalizing the substituted rows.** The
row equalities of `Transport.lean` are stated on canonical forms, so this is the shape the
transport uses. -/
theorem sat_bind_canon {σ : ℕ → F} {ρ : ℕ → GLC} {rows : List GRow} :
    Sat (rows.map fun r => canonRow ⟨r.a.bind ρ, r.b.bind ρ, r.c.bind ρ⟩) σ
      ↔ Sat rows (fun v => (ρ v).eval σ) := by
  constructor
  · intro h r hr
    have h' := h _ (List.mem_map_of_mem
      (f := fun r => canonRow ⟨r.a.bind ρ, r.b.bind ρ, r.c.bind ρ⟩) hr)
    simpa only [Row.Sat, LC.eval_bind] using canonRow_sat.mp h'
  · intro h r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact canonRow_sat.mpr (by simpa only [Row.Sat, LC.eval_bind] using h r' hr')

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
