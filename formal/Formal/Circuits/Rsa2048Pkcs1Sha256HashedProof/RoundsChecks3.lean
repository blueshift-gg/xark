/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Rounds

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# Every regular round's exported block is the model (shard 3 of 6)

One `decide +kernel` per round; the model is validated at rounds 7 and 20 in
`Rounds.lean`. The rounds are sharded across six modules (see `RoundsChecks0` for
the sharding rule and why); this is shard 3 of 6.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

/-- Round 5's exported segments are `xround 5`. -/
theorem xround_eq_5 :
    ((List.range 130).map fun j => xseg (segStart 5 + j)) = xround 5 := by
  decide +kernel

/-- Round 12's exported segments are `xround 12`. -/
theorem xround_eq_12 :
    ((List.range 130).map fun j => xseg (segStart 12 + j)) = xround 12 := by
  decide +kernel

/-- Round 18's exported segments are `xround 18`. -/
theorem xround_eq_18 :
    ((List.range 130).map fun j => xseg (segStart 18 + j)) = xround 18 := by
  decide +kernel

/-- Round 25's exported segments are `xround 25`. -/
theorem xround_eq_25 :
    ((List.range 130).map fun j => xseg (segStart 25 + j)) = xround 25 := by
  decide +kernel

/-- Round 31's exported segments are `xround 31`. -/
theorem xround_eq_31 :
    ((List.range 130).map fun j => xseg (segStart 31 + j)) = xround 31 := by
  decide +kernel

/-- Round 37's exported segments are `xround 37`. -/
theorem xround_eq_37 :
    ((List.range 130).map fun j => xseg (segStart 37 + j)) = xround 37 := by
  decide +kernel

/-- Round 43's exported segments are `xround 43`. -/
theorem xround_eq_43 :
    ((List.range 130).map fun j => xseg (segStart 43 + j)) = xround 43 := by
  decide +kernel

/-- Round 49's exported segments are `xround 49`. -/
theorem xround_eq_49 :
    ((List.range 130).map fun j => xseg (segStart 49 + j)) = xround 49 := by
  decide +kernel

/-- Round 55's exported segments are `xround 55`. -/
theorem xround_eq_55 :
    ((List.range 130).map fun j => xseg (segStart 55 + j)) = xround 55 := by
  decide +kernel

/-- Round 61's exported segments are `xround 61`. -/
theorem xround_eq_61 :
    ((List.range 130).map fun j => xseg (segStart 61 + j)) = xround 61 := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
