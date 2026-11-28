/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Sha256Proof.Tail
import Formal.Circuits.Rsa2048.Verify
import Formal.Circuits.Rsa2048.Packing
import Formal.Sha256Spec

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The SHA-256 half's shared vocabulary

`Formal/Circuits/Rsa2048Sha256.lean` is the exported circuit with the hash inlined
(11,254 segments). This file fixes the names the composition slices share: a word source
(a run of 32 variable bits, or a constant word), the affine variable bases of a regular
round, the schedule word `W[t]`'s summands, and the message's padded block.

Nothing here is proved: the slices that own the schedule (`Schedule.lean`) and the rounds
(`Rounds.lean`) state and prove their own semantics. The bases are measured from the
export (see `.dsh/skills/xark-lean-bridge/SKILL.md`, "The sha256 circuit's arithmetic")
and are checked against it by `decide +kernel` in the slice that uses them.

Variable bases of a regular round `r ≥ 2`: the round's 130 segments start at
`segStart r = 3133 + 130 * (r - 2)` and its first fresh variable is
`vbase r = 18096 + 360 * (r - 2)`. Within the round the gadgets allocate in order
`Σ1` (32 × xor3, 2 wits each), `Ch` (32 × ch, 1 wit), `Σ0` (32 × xor3), `Maj`
(32 × maj3), `e'` (`reduce::<35>`, 69 wits), `a'` (`reduce::<34>`, 67 wits). So the
round's bit bases are `vbase r + 2i` (Σ1), `+ 64 + i` (Ch), `+ 96 + 2i` (Σ0),
`+ 160 + 2i` (Maj), and its reduced words are at `+ 224` (`e'`) and `+ 293` (`a'`).
-/

namespace Xark.Circuits.Rsa2048Sha256Proof

open Xark.Circuit Xark.R1cs Xark.Template

-- `Formal/Circuit.lean` leaves `Call` and `Seg` without a decidable equality, but every
-- slice here compares exported segments to a model with `decide +kernel`. Declare the
-- instances once, here, so importing two slices does not clash.
deriving instance DecidableEq for Xark.Circuit.Call
deriving instance DecidableEq for Xark.Circuit.Seg

/-! ## Word sources -/

/-- A 32-bit word as the composition sees it: 32 fresh bit variables at `base + i`, or a
constant word (a round constant, the IV, a padding byte run). -/
inductive Src where
  | var (base : ℕ)
  | konst (word : ℕ)
  deriving DecidableEq, Repr

namespace Src

/-- Bit `i`'s wire: the variable's combination, or the constant bit. -/
def lc : Src → ℕ → ZLC
  | .var b, i => ⟨0, [(1, b + i)]⟩
  | .konst w, i => ⟨(if w.testBit i then 1 else 0 : ℕ), []⟩

/-- Bit `i`'s value under `σ`. -/
def bit : Src → (ℕ → F) → ℕ → F
  | .var b, σ, i => σ (b + i)
  | .konst w, _, i => ((if w.testBit i then 1 else 0 : ℕ) : F)

/-- The word's value, `Σ 2ⁱ · bitᵢ`. -/
def val (s : Src) (σ : ℕ → F) : ℕ :=
  ∑ i ∈ Finset.range 32, (s.bit σ i).val * 2 ^ i

/-- A constant word's bits are bits. -/
theorem isBit_bit_konst (w i : ℕ) (σ : ℕ → F) :
    Xark.Templates.Add32.IsBit ((Src.konst w).bit σ i) := by
  simp only [Src.bit]
  split <;> simp [Xark.Templates.Add32.IsBit]

end Src

/-! ## The affine bases of a regular round -/

/-- The first variable a regular round `r ≥ 2` allocates. -/
def vbase (r : ℕ) : ℕ := 18096 + 360 * (r - 2)

/-- The segment a regular round `r ≥ 2` starts at. -/
def segStart (r : ℕ) : ℕ := 3133 + 130 * (r - 2)

/-- The bit base of the `e'` word of round `j` (`j = 0, 1` are the special first two
rounds, whose blocks are 2 and 98 segments long). -/
def eBaseOf (j : ℤ) : ℕ :=
  if 2 ≤ j then vbase j.toNat + 224 else if j = 1 then 17960 else 17632

/-- The bit base of the `a'` word of round `j`. Round 62's `e'` is a `reduce::<36>` (71
wits instead of 69), so its `a'` sits two variables later than `vbase 62 + 293`; round 63
has no reduce at all (its `e64`/`a64` are raw sums) and its runs start at `40058`. -/
def aBaseOf (j : ℤ) : ℕ :=
  if j = 62 then 39991
  else if 2 ≤ j then vbase j.toNat + 293 else if j = 1 then 18029 else 17701

/-- The initial hash value `H0` as a word list. -/
def ivWords : List ℕ := Xark.Sha256Spec.H0

/-- IV word `k` (0 = `a` of round 0). -/
def ivWord (k : ℕ) : ℕ := ivWords.getD k 0

/-- The `e`-chain word of round `k`: `e'ₖ` for `k ≥ 0`, the IV's `e`-lane words for
`k = −1, −2, …` (`e` of round 0 is IV word 4). -/
def eSrc (k : ℤ) : Src :=
  if 0 ≤ k then .var (eBaseOf k) else .konst (ivWord (3 - k).toNat)

/-- The `a`-chain word of round `k`: `a'ₖ` for `k ≥ 0`, the IV's `a`-lane words for
`k = −1, −2, …`. -/
def aSrc (k : ℤ) : Src :=
  if 0 ≤ k then .var (aBaseOf k) else .konst (ivWord (-1 - k).toNat)

/-! ## The schedule word's summands -/

/-- `W[t]`'s bit base for `16 ≤ t ≤ 61` (the `reduce::<34>` that produced it). -/
def schedBase (t : ℕ) : ℕ :=
  [8750, 8881, 9076, 9271, 9466, 9661, 9856, 10051, 10246, 10441, 10636, 10831, 11002,
   11133, 11264, 11459, 11654, 11849, 12044, 12239, 12434, 12629, 12824, 13019, 13214,
   13409, 13604, 13799, 13994, 14189, 14384, 14579, 14774, 14969, 15164, 15359, 15554,
   15749, 15944, 16139, 16334, 16529, 16724, 16919, 17114, 17309].getD (t - 16) 0

/-- The padded byte at position `pos` of the 53-byte example message: the message bytes
`0..52` are inputs, `53` is the `0x80` delimiter, `54..55` are zero, and `56..63` are the
64-bit big-endian bit length (424 = `0x1a8`: byte 62 is `1`, byte 63 is `0xa8`). Returns
`none` for a message byte. -/
def padByte : ℕ → Option ℕ
  | 53 => some 128
  | 54 => some 0
  | 55 => some 0
  | 56 => some 0
  | 57 => some 0
  | 58 => some 0
  | 59 => some 0
  | 60 => some 0
  | 61 => some 0
  | 62 => some 1
  | 63 => some 168
  | _ => none

/-- `W[t]`'s contribution to a field sum, for `t < 16`: the four bytes of the padded
block at positions `4t..4t+3`, big-endian, each a message variable or a constant. -/
def wTerms (t : ℕ) : List (ℤ × ℕ) :=
  (List.range 4).flatMap fun k =>
    let pos := 4 * t + k
    let weight : ℤ := (256 : ℤ) ^ (3 - k)
    match padByte pos with
    | some _ => []
    | none => [(weight, pos)]

/-- `W[t]`'s constant part, for `t < 16` (the padding bytes' contribution). -/
def wConst (t : ℕ) : ℤ :=
  ((List.range 4).map fun k =>
    let pos := 4 * t + k
    let weight : ℤ := (256 : ℤ) ^ (3 - k)
    match padByte pos with
    | some b => weight * (b : ℤ)
    | none => 0).sum

/-- `W[t]`'s bit run, for `16 ≤ t ≤ 61`: the 32 output bits of its `reduce::<34>`. -/
def schedTerms (t : ℕ) : List (ℤ × ℕ) :=
  (List.range 32).map fun i => (((2 ^ i : ℕ) : ℤ), schedBase t + i)

/-! ## The message's padded block bits -/

/-- `W[t]`'s plug terms for every round `t < 62`: the padded block's bytes for `t < 16`,
the schedule word's 32 bits for `16 ≤ t ≤ 61`. -/
def wAllTerms (t : ℕ) : List (ℤ × ℕ) :=
  if t < 16 then wTerms t else schedTerms t

/-- `W[t]`'s constant, for every round `t < 62`. -/
def wAllConst (t : ℕ) : ℤ := if t < 16 then wConst t else 0

/-- `W[t]`'s plug as the terminal calls carry it. -/
def wPlugLC (t : ℕ) : ZLC := ⟨wAllConst t, Xark.R1cs.normTerms Xark.Circuits.Rsa2048.leNat (wAllTerms t)⟩

/-- The message bit at block position `p` (0-based, most significant bit first within
each byte): the message's own bits for `p < 424`, then the FIPS 180-4 padding — the `1`
delimiter at 424, 23 zeros, and the 64-bit big-endian bit length at 448..511. -/
def blockBitF (σ : ℕ → F) (p : ℕ) : F :=
  if p < 424 then
    let byte := σ (p / 8)
    let j := 7 - p % 8
    ((if byte.val.testBit j then 1 else 0 : ℕ) : F)
  else if p = 424 then 1
  else if p < 448 then 0
  else ((if (424 : ℕ).testBit (63 - (p - 448)) then 1 else 0 : ℕ) : F)

end Xark.Circuits.Rsa2048Sha256Proof
