/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.ScheduleChecks
import Formal.Sha256Spec

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The message schedule against FIPS 180-4 §6.2.2

`Formal/Sha256Spec.lean` defines the extension recurrence as a fold — `schedStepRev`
prepends one word computed from the four words at constant indices `1, 6, 14, 15` of a
reversed list — and proves it symbolically there: `Xark.Sha256Spec.schedVal_step` is

`W[t] = σ₁(W[t−2]) + W[t−7] + σ₀(W[t−15]) + W[t−16]  (mod 2³²)`  for `16 ≤ t < 64`,

by splitting `schedRevAux 48 ws.reverse` at `t − 16` steps (`schedRevAux_add`), so that
the `t + 1`-st word is one `schedStepRev` atop the list of the first `t` words, and
reading the four operands back out of the reversed list with `getD_reverse`. That theorem
is pure spec — it mentions no circuit — so it lives next to the definitions it is about;
this file uses it below.

The work here (`xW_eq_schedVal`) ties the circuit's word values to that recurrence:
the sixteen block words are `blockVals` of the padded block (`block_word_sem`), and every
extension step is `step_sem`/`step_sem_sched`. The induction is over `t`, with each
step's rows taken from the export by the per-step `xstep_eq_*` checks (`Schedule.lean`,
`ScheduleChecks.lean`).
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Templates.Add32 (IsBit)
open Xark.Sha256Spec

/-! ## The circuit's word values against the spec's schedule

`Schedule.lean` reads the circuit's word values off the export: `block_word_sem` says the
block words' bits are `Xark.Sha256Spec.blockWord`'s of the padded block, and `step_sem`
says a satisfied extension step is the FIPS recurrence. Here those are chained: the
sixteen block words are the spec's `blockVals`, each of the 46 steps is `step_sem_sched`
(on the actual `xstepSegs` of the export, via the per-step `xstep_eq_*` checks), and the
step recurrence is `schedVal_step`.

The one piece `Schedule.lean` does not provide is the *block* word's value as a number:
`xW` carries it as the frontend's telescoped byte combination (`WordInfra.wPlugLC`), while
the bits the schedule steps read are the `to_bits` outputs. `xW_eq_bytes` puts the two
together (the four bytes at weights `256³ … 256⁰`), and `xWbits_eq_bytes` does the same for
the bit sum, so `xW = xWbits` for `t < 16`.

`xWord` is the circuit's word value at the schedule's granularity: the block bits for
`t < 16`, the step's `reduce` bits for `16 ≤ t ≤ 61`. `xW_eq_schedVal` is stated on `xW`
itself (`xW_eq_xWord` bridges), for `t < 62`. Rounds 62 and 63 are *not* covered: the
export has no `reduce` for `W[62]`/`W[63]` — they enter those rounds as raw unreduced
sums, so `xW` (which reads `schedBase 62 + i = i`, the message bytes) is not the word at
all and no congruence about it is the right statement. -/

/-- The value of the padded block's byte at position `p`: a message byte's input value, or
the FIPS 180-4 padding constant `WordInfra.padByte` puts there. -/
def xbyte (σ : ℕ → F) (p : ℕ) : ℕ := (padByte p).getD (σ p).val

/-- `padByte` is `none` before the padding: positions `0..52` are the message's bytes. -/
theorem padByte_none_lt (p : ℕ) (hp : p ≤ 63) (h : padByte p = none) : p < 53 := by
  interval_cases p <;> simp [padByte] at h ⊢

/-- A padding byte is below `2^8` (`0x80`, zeros, `0x01`, `0xa8`). -/
theorem padByte_some_lt (p : ℕ) (hp : p ≤ 63) (b : ℕ) (h : padByte p = some b) :
    b < 2 ^ 8 := by
  interval_cases p <;> simp [padByte] at h <;> omega

/-- A padded block byte is a byte. -/
theorem xbyte_lt (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) (p : ℕ) (hp : p < 64) :
    xbyte σ p < 2 ^ 8 := by
  rw [xbyte]
  cases hb : padByte p with
  | none => exact (xbyte_spec p (padByte_none_lt p (by omega) hb) σ h).1
  | some b => exact padByte_some_lt p (by omega) b hb

/-! ### The plug's value is the four bytes

`wPlugLC t` for `t < 16` is `wConst t` plus the four byte variables at weights
`2²⁴, 2¹⁶, 2⁸, 2⁰` (a padding byte is a constant, hence in `wConst`). Evaluating and
reading the value is the four bytes' big-endian word; `val_bytes4` is the arithmetic step
(the field sum is below `2^32`, so no wrapping is visible). -/

/-- `wPlugLC` unfolds to the constant and the byte terms for a block word. -/
theorem wPlugLC_of_lt_eq (t : ℕ) (ht : t < 16) :
    wPlugLC t = (⟨wConst t, Xark.R1cs.normTerms Xark.Circuits.Rsa2048Pkcs1Sha256.leNat (wTerms t)⟩ : ZLC) := by
  change (⟨wAllConst t, Xark.R1cs.normTerms Xark.Circuits.Rsa2048Pkcs1Sha256.leNat (wAllTerms t)⟩ : ZLC) = _
  rw [wAllConst, wAllTerms]
  simp only [if_pos ht]

/-- Four bytes at weights `2²⁴ … 2⁰`: the value of the field sum is the sum of the
bytes' values, because the sum is below `2^32 < r`. -/
theorem val_bytes4 (a b c d : F) (ha : a.val < 2 ^ 8) (hb : b.val < 2 ^ 8)
    (hc : c.val < 2 ^ 8) (hd : d.val < 2 ^ 8) :
    (16777216 * a + (65536 * b + (256 * c + d))).val
      = a.val * 16777216 + b.val * 65536 + c.val * 256 + d.val := by
  have hcast : (((a.val * 16777216 + b.val * 65536 + c.val * 256 + d.val : ℕ)) : F)
      = 16777216 * a + (65536 * b + (256 * c + d)) := by
    push_cast
    rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b, ZMod.natCast_zmod_val c,
      ZMod.natCast_zmod_val d]
    ring
  rw [← hcast, ZMod.val_natCast_of_lt]
  have hr : (2 : ℕ) ^ 32 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
  have h1 : a.val * 16777216 ≤ 255 * 16777216 := Nat.mul_le_mul_right _ (by omega)
  have h2 : b.val * 65536 ≤ 255 * 65536 := Nat.mul_le_mul_right _ (by omega)
  have h3 : c.val * 256 ≤ 255 * 256 := Nat.mul_le_mul_right _ (by omega)
  have h4 : d.val ≤ 255 := by omega
  omega

/-- Block word 13's plug shape: one byte at weight `2²⁴` plus the padding bytes' `2²³`. -/
theorem val_byte1 (σ : ℕ → F) (ha : (σ 52).val < 2 ^ 8) :
    (8388608 + 16777216 * σ 52).val = (σ 52).val * 16777216 + 8388608 := by
  have hcast : ((((σ 52).val * 16777216 + 8388608 : ℕ)) : F)
      = 8388608 + 16777216 * σ 52 := by
    push_cast
    rw [ZMod.natCast_zmod_val (σ 52)]
    ring
  rw [← hcast, ZMod.val_natCast_of_lt]
  have hr : (2 : ℕ) ^ 32 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
  have h1 : (σ 52).val * 16777216 ≤ 255 * 16777216 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Block word 15's plug is the padding constant `424 = 0x1a8`. -/
theorem val_424 : ((424 : ℕ) : F).val = 424 := by
  rw [ZMod.val_natCast_of_lt]
  have hr : (2 : ℕ) ^ 32 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
  omega

/-- **The block word's plug value is its four bytes** (big-endian, weights `256³ … 256⁰`). -/
theorem xW_eq_bytes (t : ℕ) (ht : t < 16) (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xW σ t = xbyte σ (4 * t) * 16777216 + xbyte σ (4 * t + 1) * 65536
      + xbyte σ (4 * t + 2) * 256 + xbyte σ (4 * t + 3) := by
  have hW := wPlugLC_of_lt_eq t ht
  rw [xW, hW, zlc_eval_eq, eval_normTerms_int]
  interval_cases t <;>
    simp only [wConst, padByte, mul_zero, zero_add, List.range, List.range.loop, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_zero, wTerms,
      List.flatMap_cons, tsub_zero, Int.reducePow, Nat.add_one_sub_one, Nat.reduceSub, pow_one,
      tsub_self, pow_zero, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      Int.cast_ofNat, Int.cast_one, one_mul, xbyte, Option.getD_none, mul_one, Nat.reduceAdd,
      Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, CharP.cast_eq_zero, Option.getD_some,
      zero_mul, ZMod.val_zero, Nat.cast_one, Int.reduceAdd]
  all_goals
    first
    | (rw [val_bytes4] <;> exact (xbyte_spec _ (by norm_num) σ h).1)
    | (rw [val_byte1 σ]; exact (xbyte_spec 52 (by norm_num) σ h).1)
    | exact val_424

/-! ### The bit sum is the four bytes -/

/-- Splitting a `32`-term sum into four `8`-term blocks: the index `i` is `8k + j`. -/
theorem sum_range_blocks (g : ℕ → ℕ) (n m : ℕ) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range m, g (m * k + j))
      = ∑ i ∈ Finset.range (m * n), g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range m, g (m * k + j))
        = (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range m, g (m * k + j))
          + ∑ j ∈ Finset.range m, g (m * n + j) := by
      rw [Finset.sum_range_succ]
    rw [hs, ih, show m * (n + 1) = m * n + m from by ring, Finset.sum_range_add]

/-- The 32 bits of a big-endian four-byte word reassemble to the bytes at weights
`256³ … 256⁰`. -/
theorem sum_bits_eq_sum_bytes (b : ℕ → ℕ) (hb : ∀ k < 4, b k < 2 ^ 8) :
    (∑ i ∈ Finset.range 32, (if (b (3 - i / 8)).testBit (i % 8) then 1 else 0) * 2 ^ i)
      = ∑ k ∈ Finset.range 4, b k * 256 ^ (3 - k) := by
  have hgrp : (∑ i ∈ Finset.range 32, (if (b (3 - i / 8)).testBit (i % 8) then 1 else 0) * 2 ^ i)
      = ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 8,
          (if (b (3 - (8 * k + j) / 8)).testBit ((8 * k + j) % 8) then 1 else 0)
            * 2 ^ (8 * k + j) := by
    rw [← sum_range_blocks
      (fun i => (if (b (3 - i / 8)).testBit (i % 8) then 1 else 0) * 2 ^ i) 4 8]
  rw [hgrp]
  have hdiv : ∀ k j, j < 8 → (8 * k + j) / 8 = k ∧ (8 * k + j) % 8 = j := by
    intro k j hj
    constructor
    · rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hj, Nat.add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hinner : ∀ k < 4, (∑ j ∈ Finset.range 8,
      (if (b (3 - (8 * k + j) / 8)).testBit ((8 * k + j) % 8) then 1 else 0)
        * 2 ^ (8 * k + j)) = b (3 - k) * 256 ^ k := by
    intro k hk
    have hterm : ∀ j ∈ Finset.range 8,
        (if (b (3 - (8 * k + j) / 8)).testBit ((8 * k + j) % 8) then 1 else 0)
            * 2 ^ (8 * k + j)
          = 256 ^ k * ((if (b (3 - k)).testBit j then 1 else 0) * 2 ^ j) := by
      intro j hj
      rw [(hdiv k j (Finset.mem_range.mp hj)).1, (hdiv k j (Finset.mem_range.mp hj)).2,
        show 2 ^ (8 * k + j) = 256 ^ k * 2 ^ j from by rw [pow_add, pow_mul]; norm_num]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      Xark.Sha256Spec.sum_range_testBit_word (b (3 - k)) 8 (hb (3 - k) (by omega)),
      show 256 ^ k * b (3 - k) = b (3 - k) * 256 ^ k from by ring]
  rw [Finset.sum_congr rfl fun k hk => hinner k (Finset.mem_range.mp hk)]
  have hrefl : (∑ k ∈ Finset.range 4, b (3 - k) * 256 ^ k)
      = ∑ k ∈ Finset.range 4, (fun j => b j * 256 ^ (3 - j)) (4 - 1 - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk4 : k < 4 := Finset.mem_range.mp hk
    have h1 : 4 - 1 - k = 3 - k := by omega
    rw [h1]
    change b (3 - k) * 256 ^ k = b (3 - k) * 256 ^ (3 - (3 - k))
    rw [show 3 - (3 - k) = k from by omega]
  rw [hrefl, Finset.sum_range_reflect (fun j => b j * 256 ^ (3 - j)) 4]

/-- A `0/1` field element is determined by its bit. -/
theorem if_one_inj_f {a b : Bool}
    (h : (if a then (1 : F) else 0) = (if b then (1 : F) else 0)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The `0/1` field element of a `Bool` is its natural value cast. -/
theorem nat_if_one_cast (c : Bool) :
    ((if c then 1 else 0 : ℕ) : F) = (if c then (1 : F) else 0) := by
  split <;> simp

/-- **The block bit the circuit reads is the byte's bit**: word `t`'s bit `i` is block bit
`32t + 31 - i`, i.e. bit `i % 8` of padded byte `4t + 3 - i/8`. -/
theorem blockBit_eq_xbyte (t i : ℕ) (ht : t < 16) (hi : i < 32) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    (Xark.Sha256Spec.padBits (Xark.Sha256Spec.bytesBits (xmsg σ))).getD (32 * t + 31 - i)
        false = (xbyte σ (4 * t + 3 - i / 8)).testBit (i % 8) := by
  have hj8 : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hw := xwbit_eval_block t i ht hi σ h
  simp only [xwbit, if_pos ht] at hw
  cases hb : padByte (4 * t + 3 - i / 8) with
  | none =>
    have hpos53 : 4 * t + 3 - i / 8 < 53 := padByte_none_lt _ (by omega) hb
    simp only [hb] at hw
    rw [xbyte, hb, Option.getD_none]
    have hbit := (xbyte_spec _ hpos53 σ h).2 (i % 8) hj8
    rw [hbit, Xark.Template.bitOf] at hw
    exact (if_one_inj_f hw).symm
  | some b =>
    simp only [hb] at hw
    rw [xbyte, hb, Option.getD_some]
    have hb2 : (ZLC.toF (xpadBitLC b (i % 8))).eval σ
        = ((if b.testBit (i % 8) then 1 else 0 : ℕ) : F) := by
      simp [xpadBitLC, ZLC.toF, LC.eval]
    rw [hb2, nat_if_one_cast] at hw
    exact (if_one_inj_f hw).symm

/-- **The block word's bit sum is its four bytes.** -/
theorem xWbits_eq_bytes (t : ℕ) (ht : t < 16) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xWbits σ t = xbyte σ (4 * t) * 16777216 + xbyte σ (4 * t + 1) * 65536
      + xbyte σ (4 * t + 2) * 256 + xbyte σ (4 * t + 3) := by
  have hb : ∀ k < 4, xbyte σ (4 * t + k) < 2 ^ 8 := fun k hk =>
    xbyte_lt σ h (4 * t + k) (by omega)
  have hstep : ∀ i ∈ Finset.range 32,
      ((xwbit t i).toF.eval σ).val * 2 ^ i
        = (if (xbyte σ (4 * t + 3 - i / 8)).testBit (i % 8) then 1 else 0) * 2 ^ i := by
    intro i hi
    have hi32 : i < 32 := Finset.mem_range.mp hi
    rw [xwbit_eval_block t i ht hi32 σ h, blockBit_eq_xbyte t i ht hi32 σ h]
    split <;> simp [ZMod.val_one]
  rw [xWbits, Finset.sum_congr rfl hstep]
  have harg : (∑ i ∈ Finset.range 32,
        (if (xbyte σ (4 * t + 3 - i / 8)).testBit (i % 8) then 1 else 0) * 2 ^ i)
      = ∑ i ∈ Finset.range 32,
        (if (xbyte σ (4 * t + (3 - i / 8))).testBit (i % 8) then 1 else 0) * 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi31 : i ≤ 31 := by have := Finset.mem_range.mp hi; omega
    have hi8 : i / 8 ≤ 3 := le_trans (Nat.div_le_div_right hi31) (by norm_num)
    rw [Nat.add_sub_assoc hi8]
  rw [harg, sum_bits_eq_sum_bytes (fun k => xbyte σ (4 * t + k)) hb]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- **For a block word the plug's value and the bit sum agree**: both are the padded
block's big-endian word. -/
theorem xW_eq_xWbits_block (t : ℕ) (ht : t < 16) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : xW σ t = xWbits σ t := by
  rw [xW_eq_bytes t ht σ h, xWbits_eq_bytes t ht σ h]

/-! ### The step's rows are the export's -/

/-- Every segment of a `σ` run is a call. -/
theorem xsigmaSegsFrom_calls (w : ℕ → ZLC) (r1 r2 sh n b : ℕ) :
    ∀ s ∈ xsigmaSegsFrom w r1 r2 sh n b, ∃ c, s = .call c := by
  induction n generalizing b with
  | zero => simp [xsigmaSegsFrom]
  | succ n ih =>
    intro s hs
    rw [show xsigmaSegsFrom w r1 r2 sh (n + 1) b
        = (if xemit w r1 r2 sh (32 - (n + 1)) then
            [.call ⟨Xark.Templates.Xor3.template, xsigmaIns w r1 r2 sh (32 - (n + 1)), b⟩]
          else []) ++ xsigmaSegsFrom w r1 r2 sh n
            (b + (if xemit w r1 r2 sh (32 - (n + 1)) then 2 else 0)) from rfl] at hs
    by_cases he : xemit w r1 r2 sh (32 - (n + 1)) = true
    · simp only [he, if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | hs
      · exact ⟨_, rfl⟩
      · exact ih (b + 2) s hs
    · simp only [he, Bool.false_eq_true, if_false, List.nil_append] at hs
      exact ih b s hs

/-- Every segment of a model step is a call. -/
theorem xstepSegs_calls (t : ℕ) :
    ∀ s ∈ xstepSegs t, ∃ c, s = .call c := by
  intro s hs
  rw [xstepSegs, List.mem_append, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · rcases hs with hs | hs
    · exact xsigmaSegsFrom_calls _ _ _ _ 32 _ s hs
    · exact xsigmaSegsFrom_calls _ _ _ _ 32 _ s hs
  · exact ⟨_, rfl⟩

/-- Reading a segment list at an in-range index (the default never shows). -/
theorem getD_glue_eq_getElem {l : List Seg} {j : ℕ} (hj : j < l.length) :
    l.getD j (.glue []) = l[j] :=
  List.getD_eq_getElem l (.glue []) hj

/-- The model step's segment at index `j` is a call. -/
theorem xstepSegs_getD_calls (t j : ℕ) (hj : j < (xstepSegs t).length) :
    ∃ c, (xstepSegs t).getD j (.glue []) = .call c := by
  rw [getD_glue_eq_getElem hj]
  exact xstepSegs_calls t _ (List.getElem_mem hj)

/-- The circuit's segment at index `n` is the default (a glue) past the end; so a call
there is in range. -/
theorem xseg_call_lt {n : ℕ} {c : Call} (h : xseg n = .call c) :
    n < Rsa2048Pkcs1Sha256Hashed.circuit.length := by
  by_contra hn
  have hge : Rsa2048Pkcs1Sha256Hashed.circuit.length ≤ n := by omega
  have hd : xseg n = .glue [] := by
    rw [xseg, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rfl
  rw [hd] at h
  exact nomatch h

/-- The export's run for step `t` is the model (the per-step `xstep_eq_*` checks). -/
theorem xstepSegs_window (t : ℕ) (ht : 16 ≤ t) (ht' : t ≤ 61) :
    ((List.range (xstepSegs t).length).map fun j => xseg (xstepSegStart t + j)) = xstepSegs t := by
  interval_cases t
  · exact xstep_eq_16
  · exact xstep_eq_17
  · exact xstep_eq_18
  · exact xstep_eq_19
  · exact xstep_eq_20
  · exact xstep_eq_21
  · exact xstep_eq_22
  · exact xstep_eq_23
  · exact xstep_eq_24
  · exact xstep_eq_25
  · exact xstep_eq_26
  · exact xstep_eq_27
  · exact xstep_eq_28
  · exact xstep_eq_29
  · exact xstep_eq_30
  · exact xstep_eq_31
  · exact xstep_eq_32
  · exact xstep_eq_33
  · exact xstep_eq_34
  · exact xstep_eq_35
  · exact xstep_eq_36
  · exact xstep_eq_37
  · exact xstep_eq_38
  · exact xstep_eq_39
  · exact xstep_eq_40
  · exact xstep_eq_41
  · exact xstep_eq_42
  · exact xstep_eq_43
  · exact xstep_eq_44
  · exact xstep_eq_45
  · exact xstep_eq_46
  · exact xstep_eq_47
  · exact xstep_eq_48
  · exact xstep_eq_49
  · exact xstep_eq_50
  · exact xstep_eq_51
  · exact xstep_eq_52
  · exact xstep_eq_53
  · exact xstep_eq_54
  · exact xstep_eq_55
  · exact xstep_eq_56
  · exact xstep_eq_57
  · exact xstep_eq_58
  · exact xstep_eq_59
  · exact xstep_eq_60
  · exact xstep_eq_61

/-- `Sat` is row-wise on the segments. -/
theorem sat_iff_forall {C : List Seg} {σ : ℕ → F} :
    Sat C σ ↔ ∀ s ∈ C, Sat s.rows σ := by
  constructor
  · intro h s hs r hr
    exact h r (List.mem_flatMap.mpr ⟨s, hs, hr⟩)
  · intro h r hr
    obtain ⟨s, hs, hrs⟩ := List.mem_flatMap.mp hr
    exact h s hs r hrs

/-- **A satisfied circuit satisfies any model step** (`16 ≤ t ≤ 61`). -/
theorem xstepSegs_sat (t : ℕ) (ht : 16 ≤ t) (ht' : t ≤ 61) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : Sat (xstepSegs t) σ := by
  have hw := xstepSegs_window t ht ht'
  rw [sat_iff_forall]
  intro s hs
  rw [← hw] at hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  have hjlen : j < (xstepSegs t).length := by simpa using hj
  obtain ⟨c, hc⟩ := xstepSegs_getD_calls t j hjlen
  have hjlen' : j < ((List.range (xstepSegs t).length).map
      (fun j => xseg (xstepSegStart t + j))).length := by simpa using hjlen
  have hget : ((List.range (xstepSegs t).length).map
      (fun j => xseg (xstepSegStart t + j))).getD j (.glue []) = xseg (xstepSegStart t + j) := by
    rw [getD_glue_eq_getElem hjlen']
    simp
  have h1 := congrArg (fun l => l.getD j (.glue [])) hw
  rw [hget, hc] at h1
  exact xsegSat h (xseg_call_lt h1)

/-! ### The bits of the schedule words -/

/-- A block word's bits are bits: they are the `to_bits` outputs of the message bytes, or
the padding constants. -/
theorem xwbit_isBit_block (t : ℕ) (ht : t < 16) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : ∀ i < 32, IsBit ((xwbit t i).toF.eval σ) := by
  intro i hi
  have hj8 : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
  simp only [xwbit, if_pos ht]
  cases hb : padByte (4 * t + 3 - i / 8) with
  | none =>
    have hp53 : 4 * t + 3 - i / 8 < 53 := padByte_none_lt _ (by omega) hb
    rw [(xbyte_spec _ hp53 σ h).2 (i % 8) hj8, Xark.Template.bitOf]
    split <;> simp [IsBit]
  | some b =>
    rw [show (ZLC.toF (xpadBitLC b (i % 8))).eval σ
        = ((if b.testBit (i % 8) then 1 else 0 : ℕ) : F) from by
      simp [xpadBitLC, ZLC.toF, LC.eval]]
    split <;> simp [IsBit]

/-- A schedule word's bits are bits: they are the `reduce::<34>` outputs of its step. -/
theorem xwbit_isBit_sched (s : ℕ) (hs : 16 ≤ s) (hs' : s ≤ 61) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ) := by
  have hstep := xstepSegs_sat s hs hs' σ h
  set S : F := (ZLC.toF (xstepSum s)).eval σ with hS
  set c : Call := ⟨Xark.Templates.Reduce34.template, [xstepSum s], schedBase s⟩ with hc
  have hmem : (Seg.call c) ∈ xstepSegs s := by
    simp [xstepSegs, c, List.mem_append]
  have hspec := Xark.Templates.Reduce34.soundness (c.lift σ)
    (Call.sat_rows (Xark.Circuit.sat_seg hmem hstep))
  rw [Xark.Templates.Reduce34.Spec, Xark.Reduce.SpecAt] at hspec
  obtain ⟨hlt, houts⟩ := hspec
  have hin : (c.t.ins (c.lift σ)).getD 0 0 = S := by
    have h1 : c.t.ins (c.lift σ) = [(ZLC.toF (xstepSum s)).eval σ] := by
      rw [Call.ins, Xark.Templates.Reduce34.inputs_eq]
      simp only [List.map_cons, List.map_nil]
      congr 1
      rw [Xark.R1cs.LC.eval_bind]
      simp [c, Call.env, LC.eval, LC.var, ZLC.toF]
    rw [h1]
    simp [hS]
  rw [hin] at hlt houts
  have hout : ∀ i < 32, σ (schedBase s + i) = Xark.Template.bitOf S i := by
    intro i hi
    have h1 : c.t.outs (c.lift σ) = (List.range 32).map (fun i => σ (schedBase s + i)) := by
      rw [Call.outs, Xark.Templates.Reduce34.outputs_eq, Xark.Reduce.modelOutputs]
      rw [List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      rw [Xark.R1cs.LC.eval_bind]
      simp [c, Call.env, LC.eval, LC.var]
    rw [h1] at houts
    have h := congrArg (fun l => l.getD i (0 : F)) houts
    have h2 : (List.range 32)[i]? = some i := by
      rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_map, h2] at h
    simpa using h
  intro i hi
  rw [xwbit, if_neg (by omega)]
  have h2 : (ZLC.toF (⟨0, [((1 : ℤ), schedBase s + i)]⟩ : ZLC)).eval σ
      = σ (schedBase s + i) := by
    simp [ZLC.toF, LC.eval]
  rw [h2, hout i hi, Xark.Template.bitOf]
  split <;> simp [IsBit]

/-- A word index the schedule steps touch (`< 62`) has bit-valued bits. -/
theorem xwbit_isBit (s : ℕ) (hs : s < 62) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ) := by
  by_cases h16 : s < 16
  · exact xwbit_isBit_block s h16 σ h
  · exact xwbit_isBit_sched s (by omega) (by omega) σ h

/-! ### The spec's block words and the circuit's word value -/

/-- The padded block of the circuit's message. -/
def xpb (σ : ℕ → F) : List Bool :=
  Xark.Sha256Spec.padBlock (Xark.Sha256Spec.bytesBits (xmsg σ)) (xmsg_bits_length σ)

/-- The spec schedule's block words: the padded block's sixteen words. -/
def xws (σ : ℕ → F) : List ℕ := Xark.Sha256Spec.blockVals (xpb σ)

/-- The spec schedule starts from sixteen block words. -/
theorem xws_length (σ : ℕ → F) : (xws σ).length = 16 :=
  Xark.Sha256Spec.blockVals_length _

/-- The `t`th block word of the spec schedule. -/
theorem xws_getD (σ : ℕ → F) (t : ℕ) (ht : t < 16) :
    (xws σ).getD t 0 = Xark.Sha256Spec.wordNat (Xark.Sha256Spec.blockWord (xpb σ) t) := by
  rw [xws, Xark.Sha256Spec.blockVals,
    List.getD_eq_getElem (l := (List.range 16).map
      (fun j => Xark.Sha256Spec.wordNat (Xark.Sha256Spec.blockWord (xpb σ) j))) (d := 0)
      (by simpa using ht),
    List.getElem_map, List.getElem_range]

/-- The schedule is the block words followed by the computed ones, so its first
`ws.length` words are `ws`. -/
theorem schedule_eq_append (ws : List ℕ) :
    ∃ p : List ℕ, p.length = 48 ∧ Xark.Sha256Spec.schedule ws = ws ++ p.reverse := by
  obtain ⟨q, hq, hqa, _⟩ := schedRevAux_eq_prefix 48 ws.reverse
  refine ⟨q, hq, ?_⟩
  rw [Xark.Sha256Spec.schedule, Xark.Sha256Spec.scheduleRev, hqa, List.reverse_append,
    List.reverse_reverse]

/-- Below the block length, the spec's schedule word is the block word. -/
theorem schedVal_of_lt (ws : List ℕ) (t : ℕ) (ht : t < ws.length) :
    Xark.Sha256Spec.schedVal ws t = ws.getD t 0 := by
  obtain ⟨p, _, hsp⟩ := schedule_eq_append ws
  rw [Xark.Sha256Spec.schedVal, hsp,
    getD_append_left_nat ws p.reverse 0 t (by simpa using ht)]

/-- The circuit's word value at the schedule's granularity: the block word's bits for
`t < 16`, the extension step's `reduce` output bits for `16 ≤ t ≤ 61`. -/
def xWord (σ : ℕ → F) (t : ℕ) : ℕ := if t < 16 then xWbits σ t else xW σ t

/-- A block word's circuit value is its bit sum. -/
theorem xWord_of_lt (t : ℕ) (ht : t < 16) (σ : ℕ → F) : xWord σ t = xWbits σ t :=
  if_pos ht

/-- A schedule word's circuit value is its `reduce` output. -/
theorem xWord_of_ge (t : ℕ) (ht : 16 ≤ t) (σ : ℕ → F) : xWord σ t = xW σ t :=
  if_neg (by omega)

/-- The plug's value is the circuit's word value. -/
theorem xW_eq_xWord (s : ℕ) (hs : s < 62) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : xW σ s = xWord σ s := by
  by_cases h16 : s < 16
  · rw [xWord_of_lt s h16, xW_eq_xWbits_block s h16 σ h]
  · rw [xWord_of_ge s (by omega)]

/-- A circuit word value fits in 32 bits. -/
theorem xWord_lt (s : ℕ) (hs : s < 62) (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xWord σ s < 2 ^ 32 := by
  by_cases h16 : s < 16
  · rw [xWord_of_lt s h16, block_word_sem s h16 σ h]
    exact Xark.Sha256Spec.wordNat_lt _
  · rw [xWord_of_ge s (by omega)]
    have hb := xwbit_isBit s hs σ h
    have hle : ∀ i < 32, (σ (schedBase s + i)).val ≤ 1 := by
      intro i hi
      have h := hb i hi
      rw [xwbit, if_neg (by omega)] at h
      have h2 : (ZLC.toF (⟨0, [((1 : ℤ), schedBase s + i)]⟩ : ZLC)).eval σ
          = σ (schedBase s + i) := by
        simp [ZLC.toF, LC.eval]
      rw [h2] at h
      exact Xark.Templates.Add32.isBit_val h
    rw [xW_of_sched s σ (by omega) hb]
    have h := Xark.Sha256Spec.sum_range_word_lt (fun i => (σ (schedBase s + i)).val) 32 hle
    calc (∑ i ∈ Finset.range 32, 2 ^ i * (σ (schedBase s + i)).val)
        = ∑ i ∈ Finset.range 32, (σ (schedBase s + i)).val * 2 ^ i := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ < 2 ^ 32 := h

/-- The plug's value is its bit sum, for every word the steps touch. -/
theorem xW_eq_xWbits (s : ℕ) (hs : s < 62) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : xW σ s = xWbits σ s := by
  by_cases h16 : s < 16
  · rw [xW_eq_xWord s hs σ h, xWord_of_lt s h16]
  · rw [xW_eq_xWord s hs σ h, xWord_of_ge s (by omega)]
    exact xW_eq_xWbits_of_sched s σ (by omega) (xwbit_isBit s hs σ h)

/-- A circuit word value fits in 32 bits, on the plug. -/
theorem xW_lt (s : ℕ) (hs : s < 62) (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xW σ s < 2 ^ 32 := by
  rw [xW_eq_xWord s hs σ h]
  exact xWord_lt s hs σ h

/-! ## The bridge -/

/-- **The circuit's word `W[t]` is the spec's schedule word**, for every word the circuit
computes with a `reduce` (`t < 62`): the block words from `block_word_sem`, each extension
step from `step_sem`/`step_sem_sched`, and the spec recurrence `schedVal_step`. -/
theorem xW_eq_schedVal (t : ℕ) (ht : t < 62) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xW σ t = Xark.Sha256Spec.schedVal (xws σ) t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht16 : t < 16
    · rw [xW_eq_xWord t (by omega) σ h, xWord_of_lt t ht16, block_word_sem t ht16 σ h,
        schedVal_of_lt (xws σ) t (by rw [xws_length]; omega), xws_getD σ t ht16]
      rfl
    · have hge : 16 ≤ t := by omega
      have hstep : xW σ t = (Xark.Sha256Spec.sigma1Val (xW σ (t - 2)) + xW σ (t - 7)
          + Xark.Sha256Spec.sigma0Val (xW σ (t - 15)) + xW σ (t - 16)) % 2 ^ 32 := by
        by_cases h32 : 32 ≤ t
        · exact step_sem_sched t h32 (by omega) σ (xstepSegs_sat t (by omega) (by omega) σ h)
            (xwbit_isBit (t - 2) (by omega) σ h) (xwbit_isBit (t - 15) (by omega) σ h)
            (xW_lt (t - 7) (by omega) σ h) (xW_lt (t - 16) (by omega) σ h)
        · exact step_sem t hge (by omega) σ (xstepSegs_sat t hge (by omega) σ h)
            (xwbit_isBit (t - 2) (by omega) σ h) (xwbit_isBit (t - 15) (by omega) σ h)
            (xW_eq_xWbits (t - 2) (by omega) σ h) (xW_eq_xWbits (t - 15) (by omega) σ h)
            (xW_lt (t - 7) (by omega) σ h) (xW_lt (t - 16) (by omega) σ h)
      rw [hstep,
        show xW σ (t - 2) = Xark.Sha256Spec.schedVal (xws σ) (t - 2) from
          ih (t - 2) (by omega) (by omega),
        show xW σ (t - 7) = Xark.Sha256Spec.schedVal (xws σ) (t - 7) from
          ih (t - 7) (by omega) (by omega),
        show xW σ (t - 15) = Xark.Sha256Spec.schedVal (xws σ) (t - 15) from
          ih (t - 15) (by omega) (by omega),
        show xW σ (t - 16) = Xark.Sha256Spec.schedVal (xws σ) (t - 16) from
          ih (t - 16) (by omega) (by omega)]
      exact (schedVal_step (xws σ) hge (by omega) (xws_length σ)).symm

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
