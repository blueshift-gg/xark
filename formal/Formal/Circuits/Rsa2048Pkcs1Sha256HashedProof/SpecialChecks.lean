/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Special

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The special rounds' models against the export

Each check compares a window of `Formal/Circuits/Rsa2048Pkcs1Sha256Hashed.lean` with the model in
`Special.lean`, by `decide +kernel` (the split keeps the model file's elaboration cheap).
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

/-- **Round 0's two segments are the model.** -/
theorem round0_eq : ((List.range 2).map fun j => xseg (3033 + j)) = round0Segs := by
  decide +kernel

/-- **Round 1's 98 segments are the model.** -/
theorem round1_eq : ((List.range 98).map fun j => xseg (3035 + j)) = round1Segs := by
  decide +kernel

/-- **The two raw schedule runs are the model** (`W[62]`, `W[63]`). -/
theorem wraw_eq : ((List.range 128).map fun j => xseg (2905 + j)) = wrawSegs := by
  decide +kernel

/-- **Round 62's 130 segments are the model.** -/
theorem round62_eq : ((List.range 130).map fun j => xseg (10933 + j)) = round62Segs := by
  decide +kernel

/-- **Round 63's 128 segments are the model.** -/
theorem round63_eq : ((List.range 128).map fun j => xseg (11063 + j)) = round63Segs := by
  decide +kernel

/-- **The eight feed-forward adds are the model.** -/
theorem fin_eq : ((List.range 8).map fun j => xseg (11191 + j)) = finSegs := by
  decide +kernel

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
