/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256.Verify
import Formal.ToBits
import Formal.RsaEm

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The byte packing behind `rsa2048`'s chain calls

The chain calls' modulus, signature and encoded-message limbs are not free variables:
`bytes_to_wide` builds each limb out of the 544 `to_bits` calls' bits, and
`sha256_em_bits_82` adds the digest's bits to the constant frame. This file models
those linear combinations.

The `to_bits::<8>` gadget returns `[bit 0, bit 1, …, bit 7]` with **bit 0 affine**
(`byte − Σ_{s<7} 2^{s+1}·wit_s`) and bits 1..7 the witnesses `base + s`; byte `b`'s
call is segment `b` with `base = 544 + 7b`. `bytes_to_wide`'s bit `j` is byte
`off + 255 − j/8`, bit `j % 8`, at the limb's weight `2^{j % 82}` (the octet string is
big-endian; `off` is 0 for `n`, 256 for `sig`, 512 for the digest). The `em` limbs
add `EM82_CONST`'s limb.

`normTerms` sorts and merges the exported combination, so each packed limb is
proved equal to its model by `decide +kernel` on the normalized terms.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256

open Xark.Circuit Xark.R1cs Xark.Template

/-- The `to_bits` call for byte `b` starts its witnesses at `544 + 7b`. -/
def bitBase (b : ℕ) : ℕ := 544 + 7 * b

/-- Byte `b`'s bit `tb` as a combination over the circuit's variables: bit 0 is the
affine top output, bits 1..7 are the witnesses. -/
def bitTerms (b tb : ℕ) : List (F × ℕ) :=
  if tb = 0 then
    (1, b) :: (List.range 7).map (fun s => (-(↑(2 ^ (s + 1)) : F), bitBase b + s))
  else [(1, bitBase b + (tb - 1))]

def bitGLC (b tb : ℕ) : GLC := ⟨0, bitTerms b tb⟩


/-- The packing of 25×82 limbs from bytes `off .. off+255`, big-endian. -/
def packTermsAt (off q : ℕ) : List (F × ℕ) :=
  (List.range 82).flatMap fun t =>
    let j := 82 * q + t
    if j < 2048 then
      let b := off + (255 - j / 8)
      let tb := j % 8
      (bitTerms b tb).map fun term => (((↑(2 ^ t)) : F) * term.1, term.2)
    else []

def packGLCAt (off q : ℕ) : GLC := ⟨0, packTermsAt off q⟩

/-- The encoded message's limb `q`: the constant frame plus the digest's bits (only
`j < 256`; the digest integer occupies the low 256 bits). -/
def emTerms (q : ℕ) : List (F × ℕ) :=
  (List.range 82).flatMap fun t =>
    let j := 82 * q + t
    if j < 256 then
      let b := 512 + (31 - j / 8)
      let tb := j % 8
      (bitTerms b tb).map fun term => (((↑(2 ^ t)) : F) * term.1, term.2)
    else []


def leNat : ℕ → ℕ → Bool := fun a b => a ≤ b





































































































end Xark.Circuits.Rsa2048Pkcs1Sha256
