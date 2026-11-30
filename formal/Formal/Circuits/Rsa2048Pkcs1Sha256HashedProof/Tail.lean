/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256Hashed
import Formal.Circuits.Rsa2048Pkcs1Sha256.Verify
import Formal.RangeCheckLimbs17x121

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The `Rsa2048Pkcs1Sha256Hashed` circuit's 17×121 tail: plumbing, readers and converted limbs

`Formal/Circuits/Rsa2048Pkcs1Sha256Hashed.lean` is the exported whole circuit. Its RSA tail is the
`Rsa2048Pkcs1Sha256Words` circuit's tail shifted by 11,165 segments: s0 and s1 are the input readers
for `n` and `sig`, s11199 and s11200 the `range_check_limbs::<17, 121>` readers of the
word path, s11201 the `convert_wide` glue (the digest bits' 256 `require_bool` rows, then
the modulus's and the signature's conversion blocks), s11203..s11250 the sixteen
(`range_check_q`, `range_check_r`, `grouped_columns_square`) triples, and s11253 the
terminal `grouped_columns` call.

This file is the segment plumbing the composition reads: the segment accessors, the
input readers' 17×121 limb lists and conversion arrays, the window facts that pull them
out of the call plugs (`xpn_m_eq`, `xpn_in_eq`, …), and the converted-limb value
functions. `Transport.lean` proves the circuit's whole tail is the words circuit's, and
`XConvert.lean` ties the chain's `n`/`sig` to the public input through these.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Circuits.Rsa2048Pkcs1Sha256 (pn pv getD_of_window)

/-! ### Segments and calls -/

/-- Segment `n` of the `Rsa2048Pkcs1Sha256Hashed` circuit. -/
def xseg (n : ℕ) : Seg := Rsa2048Pkcs1Sha256Hashed.circuit.getD n (.glue [])

/-- Segment `n` as a call (the default is unused: every index read below is a `.call`). -/
def xcallAt (n : ℕ) : Call :=
  match xseg n with
  | .call c => c
  | _ => ⟨Xark.Templates.RangeCheckLimbs17x121.template, [], 0⟩

/-- A satisfying assignment satisfies segment `n`'s rows. -/
theorem xsegSat {σ : ℕ → F} (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) {n : ℕ}
    (hn : n < Rsa2048Pkcs1Sha256Hashed.circuit.length) : Sat (xseg n).rows σ := by
  rw [xseg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  exact sat_seg (List.getElem_mem hn) h

/-- The call at segment `n` satisfies its template. -/
theorem xcall_sat_of {σ : ℕ → F} (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) (n : ℕ) (c : Call)
    (hseg : xseg n = .call c) (hn : n < Rsa2048Pkcs1Sha256Hashed.circuit.length) :
    c.t.Sat (c.lift σ) := by
  have hs : Sat (xseg n).rows σ := xsegSat h hn
  rw [hseg] at hs
  exact Call.sat_rows hs

/-- The range check's 17 inputs are its plugs. -/
theorem xrcl_ins_getD (σ : TVar → F) {j : ℕ} (hj : j < 17) :
    (Xark.Templates.RangeCheckLimbs17x121.template.ins σ).getD j 0 = σ (.plug j) :=
  Xark.Templates.RangeCheckLimbs.getD_ins _
    Xark.Templates.RangeCheckLimbs17x121.inputs_eq σ hj

/-! ### The input readers' bounds -/

/-- **A `range_check_limbs::<17, 121>` call of this circuit bounds each of its 17 plugs.** -/
theorem xrcl_call_bound (σ : ℕ → F) (n : ℕ) (c : Call)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) (hseg : xseg n = .call c)
    (hn : n < Rsa2048Pkcs1Sha256Hashed.circuit.length)
    (ht : c.t = Xark.Templates.RangeCheckLimbs17x121.template) {j : ℕ} (hj : j < 17) :
    pn c σ j < 2 ^ 121 := by
  have hsat := xcall_sat_of h n c hseg hn
  rw [ht] at hsat
  have hs := Xark.Templates.RangeCheckLimbs17x121.soundness (c.lift σ) hsat
  rw [Xark.Templates.RangeCheckLimbs17x121.Spec] at hs
  have hb := hs j hj
  rw [xrcl_ins_getD (c.lift σ) hj] at hb
  exact hb



/-! ### The limb variables, from the export -/

/-- The combination a `convert_wide` column and the square's plugs carry for one variable:
`+1 · v`. -/
def limbLC (l : List ℕ) : List ZLC := l.map fun v => (⟨0, [((1 : ℤ), v)]⟩ : ZLC)

/-- The modulus's 17 input limb variables: the input reader's plugs, which the
`range_check_limbs` reader at `s11199` re-reads. -/
def xnIn : List ℕ :=
  [53, 54, 55, 56, 57,
   58, 59, 60, 61, 62,
   63, 64, 65, 66, 67,
   68, 69]

/-- The signature's 17 input limb variables: the input reader's plugs, which the
`range_check_limbs` reader at `s11200` re-reads. -/
def xsIn : List ℕ :=
  [4184, 4185, 4186, 4187, 4188,
   4189, 4190, 4191, 4192, 4193,
   4194, 4195, 4196, 4197, 4198,
   4199, 4200]

/-- The modulus's 25 converted limb variables, allocated by `s11201`'s `convert_wide`
blocks. -/
def xnLimb : List ℕ :=
  [49299, 49699, 50099, 50499, 50899,
   51299, 51699, 52099, 52499, 52899,
   53299, 53699, 54099, 54499, 54899,
   55299, 55699, 56099, 56499, 56899,
   57299, 57699, 58099, 58499, 58899]

/-- The modulus's 25 `convert_wide` carry variables: each block allocates the carry
immediately before its limb (`s11201`'s row 256 is `in₀ - 2^82·carry₀ = limb₀`). -/
def xnCarry : List ℕ :=
  [49298, 49698, 50098, 50498, 50898,
   51298, 51698, 52098, 52498, 52898,
   53298, 53698, 54098, 54498, 54898,
   55298, 55698, 56098, 56498, 56898,
   57298, 57698, 58098, 58498, 58898]

/-- The signature's 25 converted limb variables, allocated by `s11201`'s `convert_wide`
blocks. -/
def xsLimb : List ℕ :=
  [59060, 59460, 59860, 60260, 60660,
   61060, 61460, 61860, 62260, 62660,
   63060, 63460, 63860, 64260, 64660,
   65060, 65460, 65860, 66260, 66660,
   67060, 67460, 67860, 68260, 68660]

/-- The signature's 25 `convert_wide` carry variables, each its limb's predecessor. -/
def xsCarry : List ℕ :=
  [59059, 59459, 59859, 60259, 60659,
   61059, 61459, 61859, 62259, 62659,
   63059, 63459, 63859, 64259, 64659,
   65059, 65459, 65859, 66259, 66659,
   67059, 67459, 67859, 68259, 68659]

/-- The modulus's input limbs as the combinations the reader's plugs carry. -/
def xnInMapLC : List ZLC := limbLC xnIn
/-- The signature's input limbs as the combinations its reader's plugs carry. -/
def xsInMapLC : List ZLC := limbLC xsIn
/-- The modulus's converted limbs as the combinations the square's `m` plugs carry. -/
def xnLimbMapLC : List ZLC := limbLC xnLimb
/-- The signature's converted limbs as the combinations the square's `a` plugs carry. -/
def xsLimbMapLC : List ZLC := limbLC xsLimb

/-- `limbLC` at an index inside its list is that variable's own combination. -/
theorem limbLC_getD (l : List ℕ) {j : ℕ} (hj : j < l.length) :
    (limbLC l).getD j (LC.cst 0) = ⟨0, [((1 : ℤ), l.getD j 0)]⟩ := by
  simp only [limbLC, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some]

/-- `xnInMapLC` at an index inside the modulus's 17 input limbs. -/
theorem xnInMapLC_getD {j : ℕ} (hj : j < 17) :
    xnInMapLC.getD j (LC.cst 0) = ⟨0, [((1 : ℤ), xnIn.getD j 0)]⟩ :=
  limbLC_getD xnIn hj

/-- `xsInMapLC` at an index inside the signature's 17 input limbs. -/
theorem xsInMapLC_getD {j : ℕ} (hj : j < 17) :
    xsInMapLC.getD j (LC.cst 0) = ⟨0, [((1 : ℤ), xsIn.getD j 0)]⟩ :=
  limbLC_getD xsIn hj

/-- `xnLimbMapLC` at an index inside the modulus's 25 converted limbs. -/
theorem xnLimbMapLC_getD {j : ℕ} (hj : j < 25) :
    xnLimbMapLC.getD j (LC.cst 0) = ⟨0, [((1 : ℤ), xnLimb.getD j 0)]⟩ :=
  limbLC_getD xnLimb hj

/-- `xsLimbMapLC` at an index inside the signature's 25 converted limbs. -/
theorem xsLimbMapLC_getD {j : ℕ} (hj : j < 25) :
    xsLimbMapLC.getD j (LC.cst 0) = ⟨0, [((1 : ℤ), xsLimb.getD j 0)]⟩ :=
  limbLC_getD xsLimb hj

/-! ### Cross-checks against the export -/

/-- The `s11199` reader's plugs are the modulus's input limbs. -/
theorem xnIn_plugs : (xcallAt 11199).plugs = xnInMapLC := by
  decide +kernel

/-- The `s11200` reader's plugs are the signature's input limbs. -/
theorem xsIn_plugs : (xcallAt 11200).plugs = xsInMapLC := by
  decide +kernel

/-- The input reader (`s0`) and the range check at `s11199` pass the same modulus limbs. -/
theorem xnIn_reader_eq : (xcallAt 0).plugs = (xcallAt 11199).plugs := by
  decide +kernel

/-- The input reader (`s1`) and the range check at `s11200` pass the same signature limbs. -/
theorem xsIn_reader_eq : (xcallAt 1).plugs = (xcallAt 11200).plugs := by
  decide +kernel

/-- The first square's `a` quarter is the converted signature. -/
theorem xsLimb_window :
    ((xcallAt 11205).plugs.drop 0).take 25 = (xsLimbMapLC.drop 0).take 25 := by
  decide +kernel

/-- The first square's `m` quarter is the converted modulus (there is no separate second
operand: the square's first two quarters are `a` and `m`, as in the words circuit). -/
theorem xnLimb_window :
    ((xcallAt 11205).plugs.drop 25).take 25 = (xnLimbMapLC.drop 0).take 25 := by
  decide +kernel

/-- The `convert_wide` glue rows of `s11201`: the digest bits' 256 `require_bool` rows,
then the modulus's and the signature's 9,913 conversion rows. -/
def xglue : List ZRow :=
  match xseg 11201 with
  | .glue rows => rows
  | _ => []



/-! ### The first square's plug values -/

/-- The square's `m` plug value is the converted modulus limb. -/
theorem xpn_m_eq (σ : ℕ → F) {j : ℕ} (hj : j < 25) :
    pn (xcallAt 11205) σ (25 + j) = (σ (xnLimb.getD j 0)).val := by
  have hw : ((xcallAt 11205).plugs.drop 25).take 25 = (xnLimbMapLC.drop 0).take 25 :=
    xnLimb_window
  have hp := getD_of_window hj hw (LC.cst 0)
  rw [Nat.zero_add] at hp
  have hgd := xnLimbMapLC_getD hj
  simp only [pn, Call.lift, Call.env, hp, hgd]
  simp [ZLC.toF, Xark.R1cs.LC.eval]

/-- The square's `a` plug value is the converted signature limb. -/
theorem xpn_s_eq (σ : ℕ → F) {j : ℕ} (hj : j < 25) :
    pn (xcallAt 11205) σ j = (σ (xsLimb.getD j 0)).val := by
  have hw : ((xcallAt 11205).plugs.drop 0).take 25 = (xsLimbMapLC.drop 0).take 25 :=
    xsLimb_window
  have hp := getD_of_window hj hw (LC.cst 0)
  rw [Nat.zero_add] at hp
  have hgd := xsLimbMapLC_getD hj
  simp only [pn, Call.lift, Call.env, hp, hgd]
  simp [ZLC.toF, Xark.R1cs.LC.eval]

/-- The modulus reader's plug value is the input limb variable. -/
theorem xpn_in_eq (σ : ℕ → F) {j : ℕ} (hj : j < 17) :
    pn (xcallAt 11199) σ j = (σ (xnIn.getD j 0)).val := by
  have hp : (xcallAt 11199).plugs.getD j (LC.cst 0) = xnInMapLC.getD j (LC.cst 0) := by
    rw [xnIn_plugs]
  have hgd := xnInMapLC_getD hj
  simp only [pn, Call.lift, Call.env, hp, hgd]
  simp [ZLC.toF, Xark.R1cs.LC.eval]

/-- The signature reader's plug value is the input limb variable. -/
theorem xps_in_eq (σ : ℕ → F) {j : ℕ} (hj : j < 17) :
    pn (xcallAt 11200) σ j = (σ (xsIn.getD j 0)).val := by
  have hp : (xcallAt 11200).plugs.getD j (LC.cst 0) = xsInMapLC.getD j (LC.cst 0) := by
    rw [xsIn_plugs]
  have hgd := xsInMapLC_getD hj
  simp only [pn, Call.lift, Call.env, hp, hgd]
  simp [ZLC.toF, Xark.R1cs.LC.eval]

/-- The modulus's converted limb `j`, read as an integer (the words proof's `yN`). -/
def xnLimb_val (σ : ℕ → F) (j : ℕ) : ℤ := ((σ (xnLimb.getD j 0)).val : ℤ)

/-- The signature's converted limb `j`, read as an integer (the words proof's `yS`). -/
def xsLimb_val (σ : ℕ → F) (j : ℕ) : ℤ := ((σ (xsLimb.getD j 0)).val : ℤ)



/-! ### The first square's q/r readers -/



end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
