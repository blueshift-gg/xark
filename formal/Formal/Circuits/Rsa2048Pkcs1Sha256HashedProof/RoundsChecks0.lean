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
# Every regular round's exported block is the model (shard 0 of 6)

One `decide +kernel` per round; the model is validated at rounds 7 and 20 in
`Rounds.lean`. The remaining 58 rounds (2..61 without 7 and 20) are strided by six across
the six modules so `lake build` can check them in parallel: each round's check is ~40 s
of kernel evaluation, and one module of 58 would be a 40-minute single-threaded
elaboration. Shard `i` holds the entries at positions `i, i+6, i+12, …` of the filtered
list `2, 3, 4, 5, 6, 8, …`; a round's shard is therefore its position mod 6, not its
number mod 6 — round 17 is the 15th entry, so it lives in shard 2, not here.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

/-- Round 2's exported segments are `xround 2`. -/
theorem xround_eq_2 :
    ((List.range 130).map fun j => xseg (segStart 2 + j)) = xround 2 := by
  decide +kernel

/-- Round 9's exported segments are `xround 9`. -/
theorem xround_eq_9 :
    ((List.range 130).map fun j => xseg (segStart 9 + j)) = xround 9 := by
  decide +kernel

/-- Round 15's exported segments are `xround 15`. -/
theorem xround_eq_15 :
    ((List.range 130).map fun j => xseg (segStart 15 + j)) = xround 15 := by
  decide +kernel

/-- Round 22's exported segments are `xround 22`. -/
theorem xround_eq_22 :
    ((List.range 130).map fun j => xseg (segStart 22 + j)) = xround 22 := by
  decide +kernel

/-- Round 28's exported segments are `xround 28`. -/
theorem xround_eq_28 :
    ((List.range 130).map fun j => xseg (segStart 28 + j)) = xround 28 := by
  decide +kernel

/-- Round 34's exported segments are `xround 34`. -/
theorem xround_eq_34 :
    ((List.range 130).map fun j => xseg (segStart 34 + j)) = xround 34 := by
  decide +kernel

/-- Round 40's exported segments are `xround 40`. -/
theorem xround_eq_40 :
    ((List.range 130).map fun j => xseg (segStart 40 + j)) = xround 40 := by
  decide +kernel

/-- Round 46's exported segments are `xround 46`. -/
theorem xround_eq_46 :
    ((List.range 130).map fun j => xseg (segStart 46 + j)) = xround 46 := by
  decide +kernel

/-- Round 52's exported segments are `xround 52`. -/
theorem xround_eq_52 :
    ((List.range 130).map fun j => xseg (segStart 52 + j)) = xround 52 := by
  decide +kernel

/-- Round 58's exported segments are `xround 58`. -/
theorem xround_eq_58 :
    ((List.range 130).map fun j => xseg (segStart 58 + j)) = xround 58 := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
