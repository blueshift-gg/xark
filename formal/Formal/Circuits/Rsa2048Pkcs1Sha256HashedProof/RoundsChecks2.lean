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
# Every regular round's exported block is the model (shard 2 of 6)

One `decide +kernel` per round; the model is validated at rounds 7 and 20 in
`Rounds.lean`. The rounds are sharded across six modules (see `RoundsChecks0` for
the sharding rule and why); this is shard 2 of 6.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

/-- Round 4's exported segments are `xround 4`. -/
theorem xround_eq_4 :
    ((List.range 130).map fun j => xseg (segStart 4 + j)) = xround 4 := by
  decide +kernel

/-- Round 11's exported segments are `xround 11`. -/
theorem xround_eq_11 :
    ((List.range 130).map fun j => xseg (segStart 11 + j)) = xround 11 := by
  decide +kernel

/-- Round 17's exported segments are `xround 17`. -/
theorem xround_eq_17 :
    ((List.range 130).map fun j => xseg (segStart 17 + j)) = xround 17 := by
  decide +kernel

/-- Round 24's exported segments are `xround 24`. -/
theorem xround_eq_24 :
    ((List.range 130).map fun j => xseg (segStart 24 + j)) = xround 24 := by
  decide +kernel

/-- Round 30's exported segments are `xround 30`. -/
theorem xround_eq_30 :
    ((List.range 130).map fun j => xseg (segStart 30 + j)) = xround 30 := by
  decide +kernel

/-- Round 36's exported segments are `xround 36`. -/
theorem xround_eq_36 :
    ((List.range 130).map fun j => xseg (segStart 36 + j)) = xround 36 := by
  decide +kernel

/-- Round 42's exported segments are `xround 42`. -/
theorem xround_eq_42 :
    ((List.range 130).map fun j => xseg (segStart 42 + j)) = xround 42 := by
  decide +kernel

/-- Round 48's exported segments are `xround 48`. -/
theorem xround_eq_48 :
    ((List.range 130).map fun j => xseg (segStart 48 + j)) = xround 48 := by
  decide +kernel

/-- Round 54's exported segments are `xround 54`. -/
theorem xround_eq_54 :
    ((List.range 130).map fun j => xseg (segStart 54 + j)) = xround 54 := by
  decide +kernel

/-- Round 60's exported segments are `xround 60`. -/
theorem xround_eq_60 :
    ((List.range 130).map fun j => xseg (segStart 60 + j)) = xround 60 := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
