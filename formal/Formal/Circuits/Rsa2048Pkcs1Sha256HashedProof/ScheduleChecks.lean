/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Schedule

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The message schedule: every step's exported run is the model

One `decide +kernel` per step. `Schedule.lean` validates the model at steps 17 (the
length byte), 20 (a regular step) and 28 (the 52-call step); this file closes the other 43.
The ≈6.7 MB circuit literal is forced once, so the marginal cost of a check is small.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

/-- Step 16's run is the model. -/
theorem xstep_eq_16 :
    ((List.range (xstepSegs 16).length).map fun j => xseg (xstepSegStart 16 + j)) =
      xstepSegs 16 := by
  decide +kernel

/-- Step 18's run is the model. -/
theorem xstep_eq_18 :
    ((List.range (xstepSegs 18).length).map fun j => xseg (xstepSegStart 18 + j)) =
      xstepSegs 18 := by
  decide +kernel

/-- Step 19's run is the model. -/
theorem xstep_eq_19 :
    ((List.range (xstepSegs 19).length).map fun j => xseg (xstepSegStart 19 + j)) =
      xstepSegs 19 := by
  decide +kernel

/-- Step 21's run is the model. -/
theorem xstep_eq_21 :
    ((List.range (xstepSegs 21).length).map fun j => xseg (xstepSegStart 21 + j)) =
      xstepSegs 21 := by
  decide +kernel

/-- Step 22's run is the model. -/
theorem xstep_eq_22 :
    ((List.range (xstepSegs 22).length).map fun j => xseg (xstepSegStart 22 + j)) =
      xstepSegs 22 := by
  decide +kernel

/-- Step 23's run is the model. -/
theorem xstep_eq_23 :
    ((List.range (xstepSegs 23).length).map fun j => xseg (xstepSegStart 23 + j)) =
      xstepSegs 23 := by
  decide +kernel

/-- Step 24's run is the model. -/
theorem xstep_eq_24 :
    ((List.range (xstepSegs 24).length).map fun j => xseg (xstepSegStart 24 + j)) =
      xstepSegs 24 := by
  decide +kernel

/-- Step 25's run is the model. -/
theorem xstep_eq_25 :
    ((List.range (xstepSegs 25).length).map fun j => xseg (xstepSegStart 25 + j)) =
      xstepSegs 25 := by
  decide +kernel

/-- Step 26's run is the model. -/
theorem xstep_eq_26 :
    ((List.range (xstepSegs 26).length).map fun j => xseg (xstepSegStart 26 + j)) =
      xstepSegs 26 := by
  decide +kernel

/-- Step 27's run is the model. -/
theorem xstep_eq_27 :
    ((List.range (xstepSegs 27).length).map fun j => xseg (xstepSegStart 27 + j)) =
      xstepSegs 27 := by
  decide +kernel

/-- Step 29's run is the model. -/
theorem xstep_eq_29 :
    ((List.range (xstepSegs 29).length).map fun j => xseg (xstepSegStart 29 + j)) =
      xstepSegs 29 := by
  decide +kernel

/-- Step 30's run is the model. -/
theorem xstep_eq_30 :
    ((List.range (xstepSegs 30).length).map fun j => xseg (xstepSegStart 30 + j)) =
      xstepSegs 30 := by
  decide +kernel

/-- Step 31's run is the model. -/
theorem xstep_eq_31 :
    ((List.range (xstepSegs 31).length).map fun j => xseg (xstepSegStart 31 + j)) =
      xstepSegs 31 := by
  decide +kernel

/-- Step 32's run is the model. -/
theorem xstep_eq_32 :
    ((List.range (xstepSegs 32).length).map fun j => xseg (xstepSegStart 32 + j)) =
      xstepSegs 32 := by
  decide +kernel

/-- Step 33's run is the model. -/
theorem xstep_eq_33 :
    ((List.range (xstepSegs 33).length).map fun j => xseg (xstepSegStart 33 + j)) =
      xstepSegs 33 := by
  decide +kernel

/-- Step 34's run is the model. -/
theorem xstep_eq_34 :
    ((List.range (xstepSegs 34).length).map fun j => xseg (xstepSegStart 34 + j)) =
      xstepSegs 34 := by
  decide +kernel

/-- Step 35's run is the model. -/
theorem xstep_eq_35 :
    ((List.range (xstepSegs 35).length).map fun j => xseg (xstepSegStart 35 + j)) =
      xstepSegs 35 := by
  decide +kernel

/-- Step 36's run is the model. -/
theorem xstep_eq_36 :
    ((List.range (xstepSegs 36).length).map fun j => xseg (xstepSegStart 36 + j)) =
      xstepSegs 36 := by
  decide +kernel

/-- Step 37's run is the model. -/
theorem xstep_eq_37 :
    ((List.range (xstepSegs 37).length).map fun j => xseg (xstepSegStart 37 + j)) =
      xstepSegs 37 := by
  decide +kernel

/-- Step 38's run is the model. -/
theorem xstep_eq_38 :
    ((List.range (xstepSegs 38).length).map fun j => xseg (xstepSegStart 38 + j)) =
      xstepSegs 38 := by
  decide +kernel

/-- Step 39's run is the model. -/
theorem xstep_eq_39 :
    ((List.range (xstepSegs 39).length).map fun j => xseg (xstepSegStart 39 + j)) =
      xstepSegs 39 := by
  decide +kernel

/-- Step 40's run is the model. -/
theorem xstep_eq_40 :
    ((List.range (xstepSegs 40).length).map fun j => xseg (xstepSegStart 40 + j)) =
      xstepSegs 40 := by
  decide +kernel

/-- Step 41's run is the model. -/
theorem xstep_eq_41 :
    ((List.range (xstepSegs 41).length).map fun j => xseg (xstepSegStart 41 + j)) =
      xstepSegs 41 := by
  decide +kernel

/-- Step 42's run is the model. -/
theorem xstep_eq_42 :
    ((List.range (xstepSegs 42).length).map fun j => xseg (xstepSegStart 42 + j)) =
      xstepSegs 42 := by
  decide +kernel

/-- Step 43's run is the model. -/
theorem xstep_eq_43 :
    ((List.range (xstepSegs 43).length).map fun j => xseg (xstepSegStart 43 + j)) =
      xstepSegs 43 := by
  decide +kernel

/-- Step 44's run is the model. -/
theorem xstep_eq_44 :
    ((List.range (xstepSegs 44).length).map fun j => xseg (xstepSegStart 44 + j)) =
      xstepSegs 44 := by
  decide +kernel

/-- Step 45's run is the model. -/
theorem xstep_eq_45 :
    ((List.range (xstepSegs 45).length).map fun j => xseg (xstepSegStart 45 + j)) =
      xstepSegs 45 := by
  decide +kernel

/-- Step 46's run is the model. -/
theorem xstep_eq_46 :
    ((List.range (xstepSegs 46).length).map fun j => xseg (xstepSegStart 46 + j)) =
      xstepSegs 46 := by
  decide +kernel

/-- Step 47's run is the model. -/
theorem xstep_eq_47 :
    ((List.range (xstepSegs 47).length).map fun j => xseg (xstepSegStart 47 + j)) =
      xstepSegs 47 := by
  decide +kernel

/-- Step 48's run is the model. -/
theorem xstep_eq_48 :
    ((List.range (xstepSegs 48).length).map fun j => xseg (xstepSegStart 48 + j)) =
      xstepSegs 48 := by
  decide +kernel

/-- Step 49's run is the model. -/
theorem xstep_eq_49 :
    ((List.range (xstepSegs 49).length).map fun j => xseg (xstepSegStart 49 + j)) =
      xstepSegs 49 := by
  decide +kernel

/-- Step 50's run is the model. -/
theorem xstep_eq_50 :
    ((List.range (xstepSegs 50).length).map fun j => xseg (xstepSegStart 50 + j)) =
      xstepSegs 50 := by
  decide +kernel

/-- Step 51's run is the model. -/
theorem xstep_eq_51 :
    ((List.range (xstepSegs 51).length).map fun j => xseg (xstepSegStart 51 + j)) =
      xstepSegs 51 := by
  decide +kernel

/-- Step 52's run is the model. -/
theorem xstep_eq_52 :
    ((List.range (xstepSegs 52).length).map fun j => xseg (xstepSegStart 52 + j)) =
      xstepSegs 52 := by
  decide +kernel

/-- Step 53's run is the model. -/
theorem xstep_eq_53 :
    ((List.range (xstepSegs 53).length).map fun j => xseg (xstepSegStart 53 + j)) =
      xstepSegs 53 := by
  decide +kernel

/-- Step 54's run is the model. -/
theorem xstep_eq_54 :
    ((List.range (xstepSegs 54).length).map fun j => xseg (xstepSegStart 54 + j)) =
      xstepSegs 54 := by
  decide +kernel

/-- Step 55's run is the model. -/
theorem xstep_eq_55 :
    ((List.range (xstepSegs 55).length).map fun j => xseg (xstepSegStart 55 + j)) =
      xstepSegs 55 := by
  decide +kernel

/-- Step 56's run is the model. -/
theorem xstep_eq_56 :
    ((List.range (xstepSegs 56).length).map fun j => xseg (xstepSegStart 56 + j)) =
      xstepSegs 56 := by
  decide +kernel

/-- Step 57's run is the model. -/
theorem xstep_eq_57 :
    ((List.range (xstepSegs 57).length).map fun j => xseg (xstepSegStart 57 + j)) =
      xstepSegs 57 := by
  decide +kernel

/-- Step 58's run is the model. -/
theorem xstep_eq_58 :
    ((List.range (xstepSegs 58).length).map fun j => xseg (xstepSegStart 58 + j)) =
      xstepSegs 58 := by
  decide +kernel

/-- Step 59's run is the model. -/
theorem xstep_eq_59 :
    ((List.range (xstepSegs 59).length).map fun j => xseg (xstepSegStart 59 + j)) =
      xstepSegs 59 := by
  decide +kernel

/-- Step 60's run is the model. -/
theorem xstep_eq_60 :
    ((List.range (xstepSegs 60).length).map fun j => xseg (xstepSegStart 60 + j)) =
      xstepSegs 60 := by
  decide +kernel

/-- Step 61's run is the model. -/
theorem xstep_eq_61 :
    ((List.range (xstepSegs 61).length).map fun j => xseg (xstepSegStart 61 + j)) =
      xstepSegs 61 := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
