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
# Every regular round's exported block is the model (shard 1 of 6)

One `decide +kernel` per round; the model is validated at rounds 7 and 20 in
`Rounds.lean`. The rounds are sharded across six modules (see `RoundsChecks0` for
the sharding rule and why); this is shard 1 of 6.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

/-- Round 3's exported segments are `xround 3`. -/
theorem xround_eq_3 :
    ((List.range 130).map fun j => xseg (segStart 3 + j)) = xround 3 := by
  decide +kernel

/-- Round 10's exported segments are `xround 10`. -/
theorem xround_eq_10 :
    ((List.range 130).map fun j => xseg (segStart 10 + j)) = xround 10 := by
  decide +kernel

/-- Round 16's exported segments are `xround 16`. -/
theorem xround_eq_16 :
    ((List.range 130).map fun j => xseg (segStart 16 + j)) = xround 16 := by
  decide +kernel

/-- Round 23's exported segments are `xround 23`. -/
theorem xround_eq_23 :
    ((List.range 130).map fun j => xseg (segStart 23 + j)) = xround 23 := by
  decide +kernel

/-- Round 29's exported segments are `xround 29`. -/
theorem xround_eq_29 :
    ((List.range 130).map fun j => xseg (segStart 29 + j)) = xround 29 := by
  decide +kernel

/-- Round 35's exported segments are `xround 35`. -/
theorem xround_eq_35 :
    ((List.range 130).map fun j => xseg (segStart 35 + j)) = xround 35 := by
  decide +kernel

/-- Round 41's exported segments are `xround 41`. -/
theorem xround_eq_41 :
    ((List.range 130).map fun j => xseg (segStart 41 + j)) = xround 41 := by
  decide +kernel

/-- Round 47's exported segments are `xround 47`. -/
theorem xround_eq_47 :
    ((List.range 130).map fun j => xseg (segStart 47 + j)) = xround 47 := by
  decide +kernel

/-- Round 53's exported segments are `xround 53`. -/
theorem xround_eq_53 :
    ((List.range 130).map fun j => xseg (segStart 53 + j)) = xround 53 := by
  decide +kernel

/-- Round 59's exported segments are `xround 59`. -/
theorem xround_eq_59 :
    ((List.range 130).map fun j => xseg (segStart 59 + j)) = xround 59 := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
