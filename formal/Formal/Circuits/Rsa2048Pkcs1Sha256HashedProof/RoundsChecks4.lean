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
# Every regular round's exported block is the model (shard 4 of 6)

One `decide +kernel` per round; the model is validated at rounds 7 and 20 in
`Rounds.lean`. The rounds are sharded across six modules (see `RoundsChecks0` for
the sharding rule and why); this is shard 4 of 6.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

/-- Round 6's exported segments are `xround 6`. -/
theorem xround_eq_6 :
    ((List.range 130).map fun j => xseg (segStart 6 + j)) = xround 6 := by
  decide +kernel

/-- Round 13's exported segments are `xround 13`. -/
theorem xround_eq_13 :
    ((List.range 130).map fun j => xseg (segStart 13 + j)) = xround 13 := by
  decide +kernel

/-- Round 19's exported segments are `xround 19`. -/
theorem xround_eq_19 :
    ((List.range 130).map fun j => xseg (segStart 19 + j)) = xround 19 := by
  decide +kernel

/-- Round 26's exported segments are `xround 26`. -/
theorem xround_eq_26 :
    ((List.range 130).map fun j => xseg (segStart 26 + j)) = xround 26 := by
  decide +kernel

/-- Round 32's exported segments are `xround 32`. -/
theorem xround_eq_32 :
    ((List.range 130).map fun j => xseg (segStart 32 + j)) = xround 32 := by
  decide +kernel

/-- Round 38's exported segments are `xround 38`. -/
theorem xround_eq_38 :
    ((List.range 130).map fun j => xseg (segStart 38 + j)) = xround 38 := by
  decide +kernel

/-- Round 44's exported segments are `xround 44`. -/
theorem xround_eq_44 :
    ((List.range 130).map fun j => xseg (segStart 44 + j)) = xround 44 := by
  decide +kernel

/-- Round 50's exported segments are `xround 50`. -/
theorem xround_eq_50 :
    ((List.range 130).map fun j => xseg (segStart 50 + j)) = xround 50 := by
  decide +kernel

/-- Round 56's exported segments are `xround 56`. -/
theorem xround_eq_56 :
    ((List.range 130).map fun j => xseg (segStart 56 + j)) = xround 56 := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
