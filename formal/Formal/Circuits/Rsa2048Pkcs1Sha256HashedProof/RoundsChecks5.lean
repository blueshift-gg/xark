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
# Every regular round's exported block is the model (shard 5 of 6)

One `decide +kernel` per round; the model is validated at rounds 7 and 20 in
`Rounds.lean`. The rounds are sharded across six modules (see `RoundsChecks0` for
the sharding rule and why); this is shard 5 of 6.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

/-- Round 8's exported segments are `xround 8`. -/
theorem xround_eq_8 :
    ((List.range 130).map fun j => xseg (segStart 8 + j)) = xround 8 := by
  decide +kernel

/-- Round 14's exported segments are `xround 14`. -/
theorem xround_eq_14 :
    ((List.range 130).map fun j => xseg (segStart 14 + j)) = xround 14 := by
  decide +kernel

/-- Round 21's exported segments are `xround 21`. -/
theorem xround_eq_21 :
    ((List.range 130).map fun j => xseg (segStart 21 + j)) = xround 21 := by
  decide +kernel

/-- Round 27's exported segments are `xround 27`. -/
theorem xround_eq_27 :
    ((List.range 130).map fun j => xseg (segStart 27 + j)) = xround 27 := by
  decide +kernel

/-- Round 33's exported segments are `xround 33`. -/
theorem xround_eq_33 :
    ((List.range 130).map fun j => xseg (segStart 33 + j)) = xround 33 := by
  decide +kernel

/-- Round 39's exported segments are `xround 39`. -/
theorem xround_eq_39 :
    ((List.range 130).map fun j => xseg (segStart 39 + j)) = xround 39 := by
  decide +kernel

/-- Round 45's exported segments are `xround 45`. -/
theorem xround_eq_45 :
    ((List.range 130).map fun j => xseg (segStart 45 + j)) = xround 45 := by
  decide +kernel

/-- Round 51's exported segments are `xround 51`. -/
theorem xround_eq_51 :
    ((List.range 130).map fun j => xseg (segStart 51 + j)) = xround 51 := by
  decide +kernel

/-- Round 57's exported segments are `xround 57`. -/
theorem xround_eq_57 :
    ((List.range 130).map fun j => xseg (segStart 57 + j)) = xround 57 := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
