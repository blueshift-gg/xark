/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.WordInfra
import Formal.Circuits.Rsa2048Pkcs1Sha256.Packing
import Formal.Circuits.Rsa2048Pkcs1Sha256.PackBoundW
import Formal.HashOps
import Formal.Reduce

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The message schedule: the sixteen block words and the 46 extension steps

`Formal/Circuits/Rsa2048Pkcs1Sha256Hashed.lean` inlines the SHA-256 gadget; its segments `s55..s3032`
are the message schedule's extension steps. This file models one step the way the
exported circuit emits it and proves what the step computes.

The block words (`t < 16`) are the padded message's sixteen 32-bit words: word `t`'s bit
`i` (LSB first) is bit `i % 8` of padded byte `4t + 3 - i / 8` — a `to_bits` bit of a
message byte, or a constant for a padding byte (`xwbit`). The extension steps
(`16 ≤ t ≤ 61`) are FIPS 180-4 §6.2.2's

`W[t] = σ₁(W[t-2]) + W[t-7] + σ₀(W[t-15]) + W[t-16]  (mod 2^32)`.

`σ`'s rotations and shifts are pure wiring, so each of its 32 output bits is one
`xark_bits::xor3` row — except the bits whose three inputs are all constants, which the
frontend folds to that constant and which emit no segment at all (`xstepSegs`). That
folding is what makes steps 16, 17, 29 and 30 run 32 calls, step 28 run 52, and the rest
run 64. The four words enter the step's `reduce::<34>` as one linear combination
(`xstepSum`): the block words' four bytes (or the schedule words' 32 `reduce` output
bits), plus the `σ` output bits at weights `2ⁱ`.

The model:

* `xwbit t i` — block word `t`'s bit `i` as a combination (a `to_bits` bit or a constant);
  for `16 ≤ t ≤ 61` it reads the schedule word's `reduce::<34>` output bit;
* `xstepSegs t` — step `t`'s emitted segments in order, threading the running variable
  base (`xsigmaSegs`; each `xor3` call allocates two variables);
* `xstepSum t` — the combination the step's `reduce::<34>` carries.

`xstep_eq_20`/`xstep_eq_28` check `xstepSegs` against the export by kernel reduction at a
regular step and at the irregular one, and `xstep_eq_17` at the step whose `σ₁` operand is
the last block word (it pins the message length's byte `0x01`, see below); the 43 other
checks belong in `ScheduleChecks.lean`. The arithmetic: `xsigmaVal_spec` says what a `σ`'s
emitted run computes, `xsigma1Val_run`/`xsigma0Val_run` that the run's weighted bits are
`sigma1Val`/`sigma0Val` of the operand, `xstepSum_val` that the step's combination is the
four words' value, `xW_eq_reduce` that the `reduce::<34>` outputs it, and `step_sem` the
recurrence itself. `step_sem_sched` is the same for steps 32..61, where every input word is
an earlier schedule word.

The block-word half: `xbyte_spec` reads a message byte's `to_bits` rows (`< 2^8` and the
eight bit combinations; `xseg_tobits_window` pins the 53 calls against the export by one
kernel check), `bytesBits_getD` and `padBits_424`/`padBits_getD_*` are the block layout
(`getD` through the eight-bit `flatMap`, and the FIPS 180-4 padding: the `1` delimiter,
23 zeros and the 64-bit big-endian bit length), and `xwbit_eval_block` is the per-bit
identity "word `t`'s bit `i` is block bit `32t + 31 - i`". `block_word_sem` then reads the
sixteen words' bit sums as `Xark.Sha256Spec.blockWord`'s values of
`Xark.Sha256Spec.padBlock` of the message's bits — the bridge from the circuit's 53
`to_bits` calls and `WordInfra.padByte` to the spec.

The model uses the shared `WordInfra.padByte`/`wPlugLC` directly. (They used to differ: the
padding table had byte 62 as zero rather than `0x01`, and the padded-block helper dropped the length
field; `xstep_eq_17`'s constant `σ₁(424) = 14745600` is only reproduced with byte 62 = `1`,
so that check pins the shared table. Both are fixed now.)
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Templates.Add32 (IsBit)

-- The model checks compare exported segments with the model, which needs `DecidableEq`
-- (`Formal/Circuit.lean` deliberately has none: the file that compares them adds it
-- locally). Declared here so the per-step checks that import this file reuse it.

/-! ## The padded block's bytes and bits -/

/-- A padding byte's bit `j` (LSB first) as a constant combination. -/
def xpadBitLC (b j : ℕ) : ZLC := ⟨(if b.testBit j then 1 else 0 : ℕ), []⟩

/-- The combination message byte `p`'s `to_bits` call (`s(2+p)`, base `8315 + 7p`) wires
for bit `j`: bit 0 is the form the seven witnesses leave, `byte − Σₛ 2^{s+1}·wₛ`, and bits
`1..7` are the witnesses. Sorted by variable, as the exporter renders it. -/
def xbyteBitLC (p : ℕ) : ℕ → ZLC
  | 0 => ⟨0, ((1 : ℤ), p) ::
      (List.range 7).map fun s => ((-((2 : ℤ) ^ (s + 1))), 8315 + 7 * p + s)⟩
  | j + 1 => ⟨0, [((1 : ℤ), 8315 + 7 * p + j)]⟩

/-- **Block word `t`'s bit `i`** (`t < 16`, `i < 32`), LSB first: bit `i % 8` of padded
byte `4t + 3 - i / 8` — a `to_bits` bit for a message byte, a constant for a padding one.

For `16 ≤ t ≤ 61` the same function reads the schedule word's `reduce::<34>` output bit
`schedBase t + i`; the definition is meaningless (and unused) beyond `t = 61`. -/
def xwbit (t i : ℕ) : ZLC :=
  if t < 16 then
    let pos := 4 * t + 3 - i / 8
    let j := i % 8
    match padByte pos with
    | some b => xpadBitLC b j
    | none => xbyteBitLC pos j
  else ⟨0, [((1 : ℤ), schedBase t + i)]⟩

/-! ## The block words' values as the plugs carry them

`W[t]`'s value for `t < 16` reaches the schedule steps as four byte variables (or padding
constants) at weights `256³ … 256⁰`, not as 32 bit combinations: the frontend telescopes
`Σᵢ 2ⁱ · (a byte's bit)` back into the byte. That is `WordInfra.wPlugLC`, built from
`WordInfra.wTerms`/`wConst` over the shared padding table `WordInfra.padByte`. -/

/-- **The value of `W[t]` as the circuit's sums carry it.** -/
def xW (σ : ℕ → F) (t : ℕ) : ℕ := ((wPlugLC t).toF.eval σ).val

/-- **The value of `W[t]` as its bits read it** — the sum the `σ` gadgets and the spec see. -/
def xWbits (σ : ℕ → F) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 32, ((xwbit t i).toF.eval σ).val * 2 ^ i

/-! ## Folding: which `xor3` calls the frontend emits -/

/-- A combination the frontend holds as a compile-time constant. -/
def xisConst (l : ZLC) : Bool := l.terms.isEmpty

/-- The three inputs of `σ` output bit `i`, for rotations `r₁`, `r₂` and shift `sh`
(`SHR` fills constant zeros). -/
def xsigmaIns (w : ℕ → ZLC) (r1 r2 sh i : ℕ) : List ZLC :=
  [w ((i + r1) % 32), w ((i + r2) % 32), if i + sh < 32 then w (i + sh) else ⟨0, []⟩]

/-- The frontend emits the `xor3` of a `σ` output bit unless all three of its inputs are
constants; an all-constant call is folded to its value and emits no segment. -/
def xemit (w : ℕ → ZLC) (r1 r2 sh i : ℕ) : Bool :=
  !((xsigmaIns w r1 r2 sh i).all xisConst)

/-- The constant an all-constant `xor3` of bit `i` folds to: the parity of its inputs. -/
def xfolded (w : ℕ → ZLC) (r1 r2 sh i : ℕ) : ℕ :=
  (((xsigmaIns w r1 r2 sh i).map fun l => l.const.toNat).sum) % 2

/-- How many of bits `0..i-1` emit a call: the running base's half-step count. -/
def xemitBefore (w : ℕ → ZLC) (r1 r2 sh : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => xemitBefore w r1 r2 sh i + (if xemit w r1 r2 sh i then 1 else 0)

/-- How many of a `σ`'s 32 output bits are emitted. -/
def xemitCount (w : ℕ → ZLC) (r1 r2 sh : ℕ) : ℕ := xemitBefore w r1 r2 sh 32

/-- A `σ`'s emitted `xor3` calls, threading the running variable base: bit `32 - (n+1)`
first, so the run is in output-bit order and each emitted call allocates two variables. -/
def xsigmaSegsFrom (w : ℕ → ZLC) (r1 r2 sh : ℕ) : ℕ → ℕ → List Seg
  | 0, _ => []
  | n + 1, b =>
      let i := 32 - (n + 1)
      (if xemit w r1 r2 sh i then
        [.call ⟨Xark.Templates.Xor3.template, xsigmaIns w r1 r2 sh i, b⟩] else []) ++
      xsigmaSegsFrom w r1 r2 sh n (b + (if xemit w r1 r2 sh i then 2 else 0))

/-- `σ`'s emitted calls from a starting variable base. -/
def xsigmaSegs (w : ℕ → ZLC) (r1 r2 sh start : ℕ) : List Seg :=
  xsigmaSegsFrom w r1 r2 sh 32 start

/-! ## The step's sum and segments -/

/-- A combination scaled by an integer. -/
def xscale (k : ℤ) (l : ZLC) : ZLC := ⟨k * l.const, l.terms.map fun t => (k * t.1, t.2)⟩

/-- Two combinations added. -/
def xadd (l l' : ZLC) : ZLC := ⟨l.const + l'.const, l.terms ++ l'.terms⟩

/-- A sum of combinations, normalized the way the frontend normalizes it. -/
def xsumParts (l : List ZLC) : ZLC :=
  ⟨(l.map (·.const)).sum, normTerms Xark.Circuits.Rsa2048Pkcs1Sha256.leNat (l.flatMap (·.terms))⟩

/-- A `σ`'s contribution to the step's sum: its output bits at weights `2ⁱ`, as one
combination. -/
def xsigmaSumLC (w : ℕ → ZLC) (r1 r2 sh : ℕ) : ℕ → ℕ → ZLC
  | 0, _ => ⟨0, []⟩
  | n + 1, b =>
      let i := 32 - (n + 1)
      xadd (xscale (((2 : ℤ) ^ i))
          (if xemit w r1 r2 sh i then ⟨0, [((1 : ℤ), b)]⟩ else ⟨xfolded w r1 r2 sh i, []⟩))
        (xsigmaSumLC w r1 r2 sh n (b + (if xemit w r1 r2 sh i then 2 else 0)))

/-- What a `σ`'s emitted run computes: the sum of its output bits at weights `2ⁱ`, read as
the natural number the circuit's rows give (`xsigmaVal_spec`). -/
def xsigmaVal (w : ℕ → ZLC) (r1 r2 sh : ℕ) (σ : ℕ → F) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, b =>
      let i := 32 - (n + 1)
      xsigmaVal w r1 r2 sh σ n (b + (if xemit w r1 r2 sh i then 2 else 0)) +
        (if xemit w r1 r2 sh i then (σ b).val else xfolded w r1 r2 sh i) * 2 ^ i

/-- The first variable of step `t`: its first emitted `σ` call. The step ends with its
`reduce::<34>` at `schedBase t`, every emitted call allocates two variables, so the run
starts `2 · (emitted calls)` below the reduce. -/
def xstepBase (t : ℕ) : ℕ :=
  schedBase t - 2 * (xemitCount (xwbit (t - 2)) 17 19 10 + xemitCount (xwbit (t - 15)) 7 18 3)

/-- **The sum the step's `reduce::<34>` carries**: the four words' values plus the two
`σ`s' weighted output bits, as one combination. -/
def xstepSum (t : ℕ) : ZLC :=
  xsumParts [wPlugLC (t - 16), wPlugLC (t - 7),
    xsigmaSumLC (xwbit (t - 2)) 17 19 10 32 (xstepBase t),
    xsigmaSumLC (xwbit (t - 15)) 7 18 3 32
      (xstepBase t + 2 * xemitCount (xwbit (t - 2)) 17 19 10)]

/-- **Step `t`'s emitted segments** (`16 ≤ t ≤ 61`): the `σ₁` calls, the `σ₀` calls, then
the `reduce::<34>` that produces `W[t]` at `schedBase t`. -/
def xstepSegs (t : ℕ) : List Seg :=
  (xsigmaSegs (xwbit (t - 2)) 17 19 10 (xstepBase t) ++
    xsigmaSegs (xwbit (t - 15)) 7 18 3
      (xstepBase t + 2 * xemitCount (xwbit (t - 2)) 17 19 10)) ++
  [.call ⟨Xark.Templates.Reduce34.template, [xstepSum t], schedBase t⟩]

/-- The circuit segment index where step `t`'s run begins: each earlier step is its
emitted calls plus its `reduce`, and step 16 starts at segment 55. -/
def xstepSegStart (t : ℕ) : ℕ :=
  55 + ((List.range (t - 16)).map fun s =>
    (xemitCount (xwbit (s + 16 - 2)) 17 19 10 +
      xemitCount (xwbit (s + 16 - 15)) 7 18 3 + 1)).sum


/-! ## Evaluating the model

The step's combination is a sum of scaled combinations (`xscale`, `xadd`, `xsumParts`);
these say what each one evaluates to, so `step_sem` never unfolds a term list by hand. -/

theorem xscale_eval (k : ℤ) (l : ZLC) (σ : ℕ → F) :
    (xscale k l).toF.eval σ = (k : F) * l.toF.eval σ := by
  obtain ⟨c, ts⟩ := l
  have hs : (ts.map fun t => ((k * t.1 : ℤ) : F) * σ t.2)
      = ts.map fun t => (k : F) * (((t.1 : ℤ) : F) * σ t.2) := by
    refine List.map_congr_left fun t _ => ?_
    rw [Int.cast_mul]
    ring
  simp only [xscale, ZLC.toF, LC.eval, List.map_map, Function.comp_def]
  rw [hs, List.sum_map_mul_left, Int.cast_mul]
  ring

theorem xadd_eval (l l' : ZLC) (σ : ℕ → F) :
    (xadd l l').toF.eval σ = l.toF.eval σ + l'.toF.eval σ := by
  obtain ⟨c, ts⟩ := l
  obtain ⟨c', ts'⟩ := l'
  simp only [xadd, ZLC.toF, LC.eval, List.map_append, List.sum_append, Int.cast_add]
  ring


/-! ### Normalizing a combination with integer coefficients

`Xark.R1cs.eval_normTerms` normalizes a combination whose coefficients are already field
elements. The model's combinations keep the exporter's integer coefficients (`ZLC`), so the
same argument is needed once with `ℤ → F` casts: the sort only reads variables, the merge
adds coefficients (`Int.cast_add`) and the zero filter only drops coefficients that cast to
zero. -/

theorem eval_insertTerm_int (le : ℕ → ℕ → Bool) (t : ℤ × ℕ) (l : List (ℤ × ℕ))
    (σ : ℕ → F) :
    ((Xark.R1cs.insertTerm le t l).map fun u => ((u.1 : F)) * σ u.2).sum
      = ((l.map fun u => ((u.1 : F)) * σ u.2).sum) + ((t.1 : F)) * σ t.2 := by
  induction l with
  | nil => simp [Xark.R1cs.insertTerm]
  | cons u us ih =>
    rw [Xark.R1cs.insertTerm]
    by_cases h : le t.2 u.2 = true
    · simp only [if_pos h, List.map_cons, List.sum_cons]
      ring
    · have hf : le t.2 u.2 = false := by simpa using h
      simp only [hf, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons]
      rw [ih]
      ring

theorem eval_sortTerms_int (le : ℕ → ℕ → Bool) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    ((Xark.R1cs.sortTerms le l).map fun u => ((u.1 : F)) * σ u.2).sum
      = (l.map fun u => ((u.1 : F)) * σ u.2).sum := by
  induction l with
  | nil => simp [Xark.R1cs.sortTerms]
  | cons t ts ih =>
    rw [Xark.R1cs.sortTerms, eval_insertTerm_int, ih, List.map_cons, List.sum_cons]
    ring

theorem eval_addTerm_int (t : ℤ × ℕ) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    ((Xark.R1cs.addTerm t l).map fun u => ((u.1 : F)) * σ u.2).sum
      = ((l.map fun u => ((u.1 : F)) * σ u.2).sum) + ((t.1 : F)) * σ t.2 := by
  induction l with
  | nil => simp [Xark.R1cs.addTerm]
  | cons u us ih =>
    rw [Xark.R1cs.addTerm]
    by_cases h : t.2 = u.2
    · simp only [if_pos h, List.map_cons, List.sum_cons]
      rw [← h, Int.cast_add]
      ring
    · simp only [if_neg h, List.map_cons, List.sum_cons]
      rw [ih]
      ring

theorem eval_foldl_addTerm_int (acc l : List (ℤ × ℕ)) (σ : ℕ → F) :
    ((l.foldl (fun acc t => Xark.R1cs.addTerm t acc) acc).map
        fun u => ((u.1 : F)) * σ u.2).sum
      = ((acc.map fun u => ((u.1 : F)) * σ u.2).sum)
        + (l.map fun u => ((u.1 : F)) * σ u.2).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [ih, eval_addTerm_int, List.map_cons, List.sum_cons]
    ring

theorem eval_filter_zero_int (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    ((l.filter fun t => t.1 ≠ 0).map fun u => ((u.1 : F)) * σ u.2).sum
      = (l.map fun u => ((u.1 : F)) * σ u.2).sum := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.filter_cons]
    by_cases h : t.1 = 0
    · have hd : decide (t.1 ≠ 0) = false := by simp [h]
      simp only [hd, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons]
      rw [ih, h, Int.cast_zero]
      ring
    · have hd : decide (t.1 ≠ 0) = true := by simp [h]
      simp only [hd, if_true, List.map_cons, List.sum_cons]
      rw [ih]

theorem eval_normTerms_int (le : ℕ → ℕ → Bool) (l : List (ℤ × ℕ)) (σ : ℕ → F) :
    ((Xark.R1cs.normTerms le l).map fun u => ((u.1 : F)) * σ u.2).sum
      = (l.map fun u => ((u.1 : F)) * σ u.2).sum := by
  simp only [Xark.R1cs.normTerms, eval_filter_zero_int, eval_foldl_addTerm_int,
    eval_sortTerms_int, List.map_nil, List.sum_nil, zero_add]

theorem normTerms_nil (le : ℕ → ℕ → Bool) : Xark.R1cs.normTerms le ([] : List (ℤ × ℕ)) = [] := rfl

/-- Reading a casted term list: the exporter's integer coefficients enter the field. -/
theorem map_cast_terms (L : List (ℤ × ℕ)) (σ : ℕ → F) :
    (List.map (fun t => t.1 * σ t.2) (List.map (fun t => ((t.1 : F), t.2)) L)).sum
      = (List.map (fun t => ((t.1 : F)) * σ t.2) L).sum := by
  induction L with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]

theorem zlc_eval_eq (l : ZLC) (σ : ℕ → F) :
    (ZLC.toF l).eval σ
      = ((l.const : F)) + (l.terms.map fun t => ((t.1 : F)) * σ t.2).sum := by
  obtain ⟨c, ts⟩ := l
  simp only [ZLC.toF, LC.eval]
  congr 1
  exact map_cast_terms ts σ

theorem xsumParts_terms (l : List ZLC) (σ : ℕ → F) :
    (ZLC.toF (xsumParts l)).eval σ
      = (((l.map fun p => p.const).sum : ℤ) : F)
        + (((l.flatMap fun p => p.terms).map fun t => ((t.1 : F)) * σ t.2).sum) := by
  simp only [xsumParts, ZLC.toF, LC.eval]
  rw [map_cast_terms, eval_normTerms_int]

theorem xsumParts_eval (l : List ZLC) (σ : ℕ → F) :
    (ZLC.toF (xsumParts l)).eval σ = (l.map fun p => (ZLC.toF p).eval σ).sum := by
  induction l with
  | nil => simp [xsumParts, normTerms_nil, ZLC.toF, LC.eval]
  | cons p ps ih =>
    obtain ⟨c, ts⟩ := p
    rw [xsumParts_terms]
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append]
    rw [zlc_eval_eq, ← ih, xsumParts_terms]
    push_cast
    ring


/-! ## Reading a `σ`'s run

The `σ` gadgets are single-row `xor3`s, so a satisfied run's output bits are the parities of
their inputs' values (`xsigmaVal_spec`). Each input is a bit of the operand word, so the
run's weighted sum is `sigma1Val`/`sigma0Val` of the operand (`xsigma_run`). -/

theorem xbyteBitLC_const (p j : ℕ) : (xbyteBitLC p j).const = 0 := by
  cases j <;> simp [xbyteBitLC]

theorem xwbit_const (t i : ℕ) : (xwbit t i).const = 0 ∨ (xwbit t i).const = 1 := by
  by_cases ht : t < 16
  · rw [xwbit, if_pos ht]
    dsimp only
    cases hb : padByte (4 * t + 3 - i / 8) with
    | some b =>
      simp only [xpadBitLC]
      split <;> simp
    | none =>
      exact Or.inl (xbyteBitLC_const _ _)
  · rw [xwbit, if_neg ht]
    exact Or.inl rfl

/-- The value `σ` output bit `i` takes on its three inputs' values: their parity. -/
def xsigmaBit (w : ℕ → ZLC) (r1 r2 sh : ℕ) (σ : ℕ → F) (i : ℕ) : ℕ :=
  ((xsigmaIns w r1 r2 sh i).map fun l => ((ZLC.toF l).eval σ).val).sum % 2

theorem xsigmaBit_three (w : ℕ → ZLC) (r1 r2 sh : ℕ) (σ : ℕ → F) (i : ℕ) :
    xsigmaBit w r1 r2 sh σ i
      = (((w ((i + r1) % 32)).toF.eval σ).val
          + ((w ((i + r2) % 32)).toF.eval σ).val
          + ((if i + sh < 32 then w (i + sh) else ⟨0, []⟩).toF.eval σ).val) % 2 := by
  rw [xsigmaBit]
  simp only [xsigmaIns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  congr 1
  omega

/-- An all-constant `xor3`'s folded constant is exactly the parity its inputs give: every
input is a constant `0` or `1`, so evaluating it returns that constant. -/
theorem xfolded_eq_bit (w : ℕ → ZLC) (hw : ∀ i, (w i).const = 0 ∨ (w i).const = 1)
    (r1 r2 sh : ℕ) (σ : ℕ → F) (i : ℕ) (he : xemit w r1 r2 sh i = false) :
    xfolded w r1 r2 sh i = xsigmaBit w r1 r2 sh σ i := by
  have hall : ∀ l ∈ xsigmaIns w r1 r2 sh i, l.terms = [] := by
    have h := he
    simpa [xemit, Bool.not_eq_false, List.all_eq_true, xisConst] using h
  have hval : ∀ l ∈ xsigmaIns w r1 r2 sh i, l.const = 0 ∨ l.const = 1 := by
    intro l hl
    simp only [xsigmaIns, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hw _
    · exact hw _
    · split
      · exact hw _
      · exact Or.inl rfl
  have hc : ∀ l ∈ xsigmaIns w r1 r2 sh i, ((ZLC.toF l).eval σ).val = l.const.toNat := by
    intro l hl
    obtain ⟨lc, lt⟩ := l
    have h2 : lt = [] := hall ⟨lc, lt⟩ hl
    have hconst := hval ⟨lc, lt⟩ hl
    rw [h2]
    simp only [ZLC.toF, LC.eval, List.map_nil, List.sum_nil, add_zero]
    have hconst' : lc = 0 ∨ lc = 1 := hconst
    rcases hconst' with h | h <;> rw [h] <;> simp [ZMod.val_one]
  rw [xfolded, xsigmaBit, List.map_congr_left hc]


/-! ### Splitting a satisfied run -/

theorem sat_append_left {a b : List Seg} {σ : ℕ → F} (h : Sat (a ++ b) σ) : Sat a σ := by
  intro r hr
  refine h r ?_
  rw [Xark.Circuit.rows, List.flatMap_append]
  exact List.mem_append.mpr (Or.inl hr)

theorem sat_append_right {a b : List Seg} {σ : ℕ → F} (h : Sat (a ++ b) σ) : Sat b σ := by
  rw [Xark.Circuit.Sat, Xark.Circuit.rows, List.flatMap_append] at h
  intro r hr
  exact h r (List.mem_append.mpr (Or.inr hr))

theorem sat_singleton {s : Seg} {σ : ℕ → F} (h : Sat ([s] : List Seg) σ) : Sat s.rows σ := by
  simpa [Xark.Circuit.Sat, Xark.Circuit.rows] using h

/-- A call's witness `j` is the variable at its base. -/
theorem xcall_lift_wit (c : Call) (σ : ℕ → F) (j : ℕ) : c.lift σ (.wit j) = σ (c.base + j) := by
  simp [Call.lift, Call.env, Xark.R1cs.LC.eval, Xark.R1cs.LC.var]

/-- A call's plug `j` is the combination it carries. -/
theorem xcall_lift_plug (c : Call) (σ : ℕ → F) (j : ℕ) :
    c.lift σ (.plug j) = (ZLC.toF (c.plugs.getD j (LC.cst 0))).eval σ := rfl

/-- **The first emitted call of a `σ` run outputs `xsigmaBit`.** -/
theorem xsigma_seg_head (w : ℕ → ZLC) (r1 r2 sh : ℕ) (σ : ℕ → F) (n b : ℕ)
    (hins : ∀ i, ∀ l ∈ xsigmaIns w r1 r2 sh i, IsBit ((ZLC.toF l).eval σ))
    (h : Sat ([.call ⟨Xark.Templates.Xor3.template, xsigmaIns w r1 r2 sh (32 - (n + 1)), b⟩]
      : List Seg) σ) :
    (σ b).val = xsigmaBit w r1 r2 sh σ (32 - (n + 1)) := by
  set i := 32 - (n + 1) with hi
  set c : Call := ⟨Xark.Templates.Xor3.template, xsigmaIns w r1 r2 sh i, b⟩ with hc
  have hsatc : c.t.Sat (c.lift σ) := Call.sat_rows (sat_singleton h)
  have hassum : Xark.Templates.Xor3.Assumptions
      (Xark.Templates.Xor3.template.ins (c.lift σ)) := by
    rw [Xark.Templates.Xor3.ins_eq]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [xcall_lift_plug]
      have h1 : c.plugs.getD 0 (LC.cst 0) = w ((i + r1) % 32) := by
        simp [c, xsigmaIns]
      rw [h1]
      exact hins i _ (by simp [xsigmaIns])
    · rw [xcall_lift_plug]
      have h1 : c.plugs.getD 1 (LC.cst 0) = w ((i + r2) % 32) := by
        simp [c, xsigmaIns]
      rw [h1]
      exact hins i _ (by simp [xsigmaIns])
    · rw [xcall_lift_plug]
      have h1 : c.plugs.getD 2 (LC.cst 0) = (if i + sh < 32 then w (i + sh) else ⟨0, []⟩) := by
        simp [c, xsigmaIns]
      rw [h1]
      by_cases hs : i + sh < 32
      · rw [if_pos hs]
        exact hins i _ (by simp [xsigmaIns, hs])
      · rw [if_neg hs]
        have hz : (ZLC.toF (⟨0, []⟩ : ZLC)).eval σ = 0 := by
          simp [ZLC.toF, LC.eval]
        rw [hz]
        exact Or.inl rfl
  have hspec := Xark.Templates.Xor3.soundness (c.lift σ) hassum hsatc
  rw [Xark.Templates.Xor3.Spec, Xark.Templates.Xor3.outs_eq,
    xcall_lift_wit, Nat.add_zero] at hspec
  -- `hspec : σ b = natBit m`, `m` the parity of the three input values
  have hm : ((((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 0 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 1 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 2 0).val) % 2 = 0) ∨
      ((((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 0 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 1 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 2 0).val) % 2 = 1) := by
    omega
  have hval : (Xark.HashOps.natBit
      ((((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 0 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 1 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 2 0).val) % 2)).val
      = (((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 0 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 1 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 2 0).val) % 2 := by
    obtain h0 | h0 := hm <;> rw [Xark.HashOps.natBit, h0] <;> simp [ZMod.val_one]
  have h0 : σ b = Xark.HashOps.natBit
      ((((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 0 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 1 0).val
      + ((Xark.Templates.Xor3.template.ins (c.lift σ)).getD 2 0).val) % 2) := by
    simpa using hspec
  rw [h0, hval, xsigmaBit_three]
  congr 1
  rw [Xark.Templates.Xor3.ins_eq]
  simp [c, Call.lift, Call.env, xsigmaIns]


/-- **What a satisfied `σ` run computes.** The run's output bits are the parities of their
inputs (`xsigmaBit`), at the bit positions they occupy. -/
theorem xsigmaVal_spec (w : ℕ → ZLC) (hw : ∀ i, (w i).const = 0 ∨ (w i).const = 1)
    (r1 r2 sh : ℕ) (σ : ℕ → F) (n b : ℕ) (hn : n ≤ 32)
    (hins : ∀ i, ∀ l ∈ xsigmaIns w r1 r2 sh i, IsBit ((ZLC.toF l).eval σ))
    (hsat : Sat (xsigmaSegsFrom w r1 r2 sh n b) σ) :
    xsigmaVal w r1 r2 sh σ n b
      = ∑ j ∈ Finset.range n, 2 ^ (32 - n + j) * xsigmaBit w r1 r2 sh σ (32 - n + j) := by
  induction n generalizing b with
  | zero => simp [xsigmaVal]
  | succ n ih =>
    have hn' : n ≤ 32 := by omega
    simp only [xsigmaSegsFrom] at hsat
    simp only [xsigmaVal]
    by_cases he : xemit w r1 r2 sh (32 - (n + 1)) = true
    · simp only [he, if_true] at hsat ⊢
      have hhead : Sat ([.call ⟨Xark.Templates.Xor3.template,
          xsigmaIns w r1 r2 sh (32 - (n + 1)), b⟩] : List Seg) σ := sat_append_left hsat
      have hrest : Sat (xsigmaSegsFrom w r1 r2 sh n (b + 2)) σ := sat_append_right hsat
      rw [xsigma_seg_head w r1 r2 sh σ n b hins hhead, ih (b + 2) hn' hrest,
        Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show 32 - (n + 1) + (j + 1) = 32 - n + j by omega]
      · rw [Nat.mul_comm]; simp
    · have he' : xemit w r1 r2 sh (32 - (n + 1)) = false := by simpa using he
      simp only [he', Bool.false_eq_true, if_false, Nat.add_zero] at hsat ⊢
      have hrest : Sat (xsigmaSegsFrom w r1 r2 sh n b) σ := sat_append_right hsat
      rw [xfolded_eq_bit w hw r1 r2 sh σ (32 - (n + 1)) he',
        ih b hn' hrest, Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show 32 - (n + 1) + (j + 1) = 32 - n + j by omega]
      · rw [Nat.mul_comm]; simp



/-- The `σ` sum's combination evaluates to the run's value. -/
theorem xsigmaSumLC_eval (w : ℕ → ZLC) (r1 r2 sh : ℕ) (σ : ℕ → F) (n b : ℕ) :
    (ZLC.toF (xsigmaSumLC w r1 r2 sh n b)).eval σ
      = ((xsigmaVal w r1 r2 sh σ n b : ℕ) : F) := by
  induction n generalizing b with
  | zero => simp [xsigmaSumLC, xsigmaVal, ZLC.toF, LC.eval]
  | succ n ih =>
    rw [xsigmaSumLC, xsigmaVal, xadd_eval, xscale_eval, ih]
    by_cases he : xemit w r1 r2 sh (32 - (n + 1)) = true
    · simp only [he, if_true]
      have hsc : LC.eval (ZLC.toF (⟨0, [((1 : ℤ), b)]⟩ : ZLC)) σ = σ b := by
        simp [ZLC.toF, LC.eval]
      rw [hsc]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · have he' : xemit w r1 r2 sh (32 - (n + 1)) = false := by simpa using he
      simp only [he', Bool.false_eq_true, if_false]
      have hsc : LC.eval (ZLC.toF (⟨(xfolded w r1 r2 sh (32 - (n + 1)) : ℤ), []⟩ : ZLC)) σ
          = ((xfolded w r1 r2 sh (32 - (n + 1)) : ℕ) : F) := by
        simp [ZLC.toF, LC.eval]
      rw [hsc]
      push_cast
      ring



/-- A list sum over `List.range`, as a `Finset` sum. -/
theorem sum_range_map (g : ℕ → F) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The schedule word's terms evaluate to its `2ⁱ`-weighted bits. -/
theorem schedTerms_eval (t : ℕ) (σ : ℕ → F) :
    ((List.map (fun u : ℤ × ℕ => ((u.1 : F)) * σ u.2) (schedTerms t)).sum)
      = ∑ i ∈ Finset.range 32, ((2 ^ i : ℕ) : F) * σ (schedBase t + i) := by
  rw [schedTerms, List.map_map, sum_range_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **A schedule word's plug is its 32 `reduce` output bits** (`wPlugLC` at `t ≥ 16`). -/
theorem wPlugLC_of_sched (t : ℕ) (ht : 16 ≤ t) :
    wPlugLC t = ⟨0, Xark.R1cs.normTerms Xark.Circuits.Rsa2048Pkcs1Sha256.leNat (schedTerms t)⟩ := by
  have h : ¬ t < 16 := by omega
  change (⟨wAllConst t, Xark.R1cs.normTerms Xark.Circuits.Rsa2048Pkcs1Sha256.leNat (wAllTerms t)⟩ : ZLC) = _
  rw [wAllConst, wAllTerms, if_neg h, if_neg h]

/-- **A schedule word's value as the circuit carries it**: its 32 output bits. -/
theorem xW_of_sched (s : ℕ) (σ : ℕ → F) (hs : 16 ≤ s)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ)) :
    xW σ s = ∑ i ∈ Finset.range 32, 2 ^ i * (σ (schedBase s + i)).val := by
  have hf : ∀ i < 32, (σ (schedBase s + i)).val ≤ 1 := by
    intro i hi
    have h := hbit i hi
    rw [xwbit, if_neg (by omega)] at h
    simpa [ZLC.toF, LC.eval] using Xark.Templates.Add32.isBit_val h
  rw [xW, wPlugLC_of_sched s hs, zlc_eval_eq]
  simp only [zero_add, Int.cast_zero]
  rw [eval_normTerms_int, schedTerms_eval,
    Xark.Circuits.Rsa2048Pkcs1Sha256.val_weightedW 32 (by norm_num)
      (fun i => σ (schedBase s + i)) hf]

/-- **A schedule word's bit sum**, the same value read bit by bit. -/
theorem xWbits_of_sched (s : ℕ) (σ : ℕ → F) (hs : 16 ≤ s) :
    xWbits σ s = ∑ i ∈ Finset.range 32, 2 ^ i * (σ (schedBase s + i)).val := by
  rw [xWbits]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [xwbit, if_neg (by omega)]
  simp [ZLC.toF, LC.eval, Nat.mul_comm]

/-- A schedule word's plug value and bit sum agree. -/
theorem xW_eq_xWbits_of_sched (s : ℕ) (σ : ℕ → F) (hs : 16 ≤ s)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ)) :
    xW σ s = xWbits σ s := by
  rw [xW_of_sched s σ hs hbit, xWbits_of_sched s σ hs]

/-- A bit combination's value is the word's tested bit, once the bits reassemble the word
(`hval`) and each is a bit. -/
theorem xwbit_val_eq_testBit (s : ℕ) (σ : ℕ → F) (hval : xW σ s = xWbits σ s)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ)) {i : ℕ} (hi : i < 32) :
    ((xwbit s i).toF.eval σ).val = (if (xW σ s).testBit i then 1 else 0) := by
  have hle : ∀ j < 32, ((xwbit s j).toF.eval σ).val ≤ 1 := fun j hj =>
    Xark.Templates.Add32.isBit_val (hbit j hj)
  have htb := Xark.Sha256Spec.testBit_sum_range_word
    (fun j => ((xwbit s j).toF.eval σ).val) 32 hle i hi
  have hb := hle i hi
  rw [hval, xWbits]
  by_cases h : (∑ j ∈ Finset.range 32, ((xwbit s j).toF.eval σ).val * 2 ^ j).testBit i = true
  · rw [if_pos h]
    exact htb.mp h
  · rw [if_neg h]
    have : ((xwbit s i).toF.eval σ).val ≠ 1 := fun hc => h (htb.mpr hc)
    omega

/-- The weighted sum of a word's bits is the word's value. -/
theorem sum_xor3Word (a b c : Xark.Word32) :
    (∑ i ∈ Finset.range 32,
        2 ^ i * Xark.Sha256Spec.bitVal (Xark.Sha256Spec.xor3Word a b c) i)
      = Xark.Sha256Spec.wordNat (Xark.Sha256Spec.xor3Word a b c) := by
  rw [Xark.Sha256Spec.wordNat_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A `σ` output bit is the corresponding bit of `xor3Word` of the rotated operand. -/
theorem xsigmaBit_eq_xor3 (s r1 r2 sh : ℕ) (σ : ℕ → F) (hval : xW σ s = xWbits σ s)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ)) {i : ℕ} (hi : i < 32) :
    xsigmaBit (xwbit s) r1 r2 sh σ i
      = Xark.Sha256Spec.bitVal (Xark.Sha256Spec.xor3Word
            (Xark.rotr (Xark.Sha256Spec.natWord (xW σ s)) r1)
            (Xark.rotr (Xark.Sha256Spec.natWord (xW σ s)) r2)
            (Xark.shr (Xark.Sha256Spec.natWord (xW σ s)) sh)) i := by
  rw [Xark.Sha256Spec.bitVal_of_lt _ _ hi]
  rw [xsigmaBit_three]
  have e1 : ((xwbit s ((i + r1) % 32)).toF.eval σ).val
      = (if (xW σ s).testBit ((i + r1) % 32) then 1 else 0) :=
    xwbit_val_eq_testBit s σ hval hbit (by omega)
  have e2 : ((xwbit s ((i + r2) % 32)).toF.eval σ).val
      = (if (xW σ s).testBit ((i + r2) % 32) then 1 else 0) :=
    xwbit_val_eq_testBit s σ hval hbit (by omega)
  have e3 : ((if i + sh < 32 then xwbit s (i + sh) else ⟨0, []⟩).toF.eval σ).val
      = (if i + sh < 32 then
          (if (xW σ s).testBit (i + sh) then 1 else 0) else 0) := by
    by_cases hs : i + sh < 32
    · rw [if_pos hs, if_pos hs]
      exact xwbit_val_eq_testBit s σ hval hbit (by omega)
    · rw [if_neg hs, if_neg hs]
      simp [ZLC.toF, LC.eval]
  rw [e1, e2, e3]
  have hx := Xark.Sha256Spec.xor3_nat (Xark.rotr (Xark.Sha256Spec.natWord (xW σ s)) r1)
    (Xark.rotr (Xark.Sha256Spec.natWord (xW σ s)) r2)
    (Xark.shr (Xark.Sha256Spec.natWord (xW σ s)) sh) ⟨i, hi⟩
  simp only [Xark.rotr, Xark.shr, Xark.Sha256Spec.natWord_testBit] at hx ⊢
  by_cases hs : i + sh < 32 <;>
    simp only [hs, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, add_zero] at hx ⊢ <;> exact hx

/-- **A `σ₁` run's weighted sum is `sigma1Val` of the operand.** -/
theorem xsigma1Val_run (s : ℕ) (σ : ℕ → F) (hval : xW σ s = xWbits σ s)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ)) :
    (∑ i ∈ Finset.range 32, 2 ^ i * xsigmaBit (xwbit s) 17 19 10 σ i)
      = Xark.Sha256Spec.sigma1Val (xW σ s) := by
  rw [show Xark.Sha256Spec.sigma1Val (xW σ s)
      = Xark.Sha256Spec.wordNat (Xark.Sha256Spec.xor3Word
          (Xark.rotr (Xark.Sha256Spec.natWord (xW σ s)) 17)
          (Xark.rotr (Xark.Sha256Spec.natWord (xW σ s)) 19)
          (Xark.shr (Xark.Sha256Spec.natWord (xW σ s)) 10)) from rfl]
  rw [← sum_xor3Word]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [xsigmaBit_eq_xor3 s 17 19 10 σ hval hbit (Finset.mem_range.mp hi)]

/-- **A `σ₀` run's weighted sum is `sigma0Val` of the operand.** -/
theorem xsigma0Val_run (s : ℕ) (σ : ℕ → F) (hval : xW σ s = xWbits σ s)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ)) :
    (∑ i ∈ Finset.range 32, 2 ^ i * xsigmaBit (xwbit s) 7 18 3 σ i)
      = Xark.Sha256Spec.sigma0Val (xW σ s) := by
  rw [show Xark.Sha256Spec.sigma0Val (xW σ s)
      = Xark.Sha256Spec.wordNat (Xark.Sha256Spec.xor3Word
          (Xark.rotr (Xark.Sha256Spec.natWord (xW σ s)) 7)
          (Xark.rotr (Xark.Sha256Spec.natWord (xW σ s)) 18)
          (Xark.shr (Xark.Sha256Spec.natWord (xW σ s)) 3)) from rfl]
  rw [← sum_xor3Word]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [xsigmaBit_eq_xor3 s 7 18 3 σ hval hbit (Finset.mem_range.mp hi)]

/-- The step's combination evaluates to its four parts. -/
theorem xstepSum_eval (t : ℕ) (σ : ℕ → F) :
    (ZLC.toF (xstepSum t)).eval σ
      = (ZLC.toF (wPlugLC (t - 16))).eval σ
        + (ZLC.toF (wPlugLC (t - 7))).eval σ
        + (ZLC.toF (xsigmaSumLC (xwbit (t - 2)) 17 19 10 32 (xstepBase t))).eval σ
        + (ZLC.toF (xsigmaSumLC (xwbit (t - 15)) 7 18 3 32
            (xstepBase t + 2 * xemitCount (xwbit (t - 2)) 17 19 10))).eval σ := by
  rw [xstepSum, xsumParts_eval]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The low 32 bits of a field element below `2^34`, as a weighted bit sum. -/
theorem sum_bitOf_val (S : F) :
    (∑ i ∈ Finset.range 32, 2 ^ i * ((Xark.Template.bitOf S i).val)) = S.val % 2 ^ 32 := by
  have hbit : ∀ i < 32, (Xark.Template.bitOf S i).val
      = (if S.val.testBit i then 1 else 0) := by
    intro i hi
    rw [Xark.Template.bitOf]
    split <;> simp [ZMod.val_one]
  rw [Finset.sum_congr rfl fun i hi => by
    rw [hbit i (Finset.mem_range.mp hi)]]
  have h1 : ∀ i < 32, (S.val % 2 ^ 32).testBit i = S.val.testBit i := by
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  rw [show (∑ i ∈ Finset.range 32, 2 ^ i * (if S.val.testBit i then 1 else 0))
      = (∑ i ∈ Finset.range 32,
          (if (S.val % 2 ^ 32).testBit i = true then 1 else 0) * 2 ^ i) from by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h1 i (Finset.mem_range.mp hi)]
    by_cases h : S.val.testBit i <;> simp [h]]
  exact Xark.Sha256Spec.sum_range_testBit_word (S.val % 2 ^ 32) 32 (Nat.mod_lt _ (by norm_num))



/-- A `σ`'s inputs are bits when its operand word's bits are. -/
theorem xsigmaIns_isBit (s r1 r2 sh : ℕ) (σ : ℕ → F)
    (hbit : ∀ i < 32, IsBit ((xwbit s i).toF.eval σ)) :
    ∀ i, ∀ l ∈ xsigmaIns (xwbit s) r1 r2 sh i, IsBit ((ZLC.toF l).eval σ) := by
  intro i l hl
  simp only [xsigmaIns, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact hbit _ (by omega)
  · exact hbit _ (by omega)
  · by_cases hs : i + sh < 32
    · rw [if_pos hs]
      exact hbit _ (by omega)
    · rw [if_neg hs]
      have hz : (ZLC.toF (⟨0, []⟩ : ZLC)).eval σ = 0 := by
        simp [ZLC.toF, LC.eval]
      rw [hz]
      exact Or.inl rfl

/-- **The step's sum evaluates to its four words' values.** -/
theorem xstepSum_val (t : ℕ) (σ : ℕ → F) (hstep : Sat (xstepSegs t) σ)
    (hbit2 : ∀ i < 32, IsBit ((xwbit (t - 2) i).toF.eval σ))
    (hbit15 : ∀ i < 32, IsBit ((xwbit (t - 15) i).toF.eval σ))
    (hval2 : xW σ (t - 2) = xWbits σ (t - 2))
    (hval15 : xW σ (t - 15) = xWbits σ (t - 15)) :
    (ZLC.toF (xstepSum t)).eval σ
      = ((xW σ (t - 16) + xW σ (t - 7)
          + Xark.Sha256Spec.sigma1Val (xW σ (t - 2))
          + Xark.Sha256Spec.sigma0Val (xW σ (t - 15)) : ℕ) : F) := by
  have hs0' := hstep
  simp only [xstepSegs] at hs0'
  have hstep1 : Sat (xsigmaSegs (xwbit (t - 2)) 17 19 10 (xstepBase t)) σ :=
    sat_append_left (sat_append_left hs0')
  have hstep0 : Sat (xsigmaSegs (xwbit (t - 15)) 7 18 3
      (xstepBase t + 2 * xemitCount (xwbit (t - 2)) 17 19 10)) σ :=
    sat_append_right (sat_append_left hs0')
  have hins2 := xsigmaIns_isBit (t - 2) 17 19 10 σ hbit2
  have hins15 := xsigmaIns_isBit (t - 15) 7 18 3 σ hbit15
  have hs1 : xsigmaVal (xwbit (t - 2)) 17 19 10 σ 32 (xstepBase t)
      = Xark.Sha256Spec.sigma1Val (xW σ (t - 2)) := by
    rw [xsigmaVal_spec (xwbit (t - 2)) (xwbit_const (t - 2)) 17 19 10 σ 32
      (xstepBase t) (by norm_num) hins2 hstep1]
    simp only [Nat.sub_self, Nat.zero_add]
    exact xsigma1Val_run (t - 2) σ hval2 hbit2
  have hs0 : xsigmaVal (xwbit (t - 15)) 7 18 3 σ 32
      (xstepBase t + 2 * xemitCount (xwbit (t - 2)) 17 19 10)
      = Xark.Sha256Spec.sigma0Val (xW σ (t - 15)) := by
    rw [xsigmaVal_spec (xwbit (t - 15)) (xwbit_const (t - 15)) 7 18 3 σ 32
      (xstepBase t + 2 * xemitCount (xwbit (t - 2)) 17 19 10) (by norm_num) hins15 hstep0]
    simp only [Nat.sub_self, Nat.zero_add]
    exact xsigma0Val_run (t - 15) σ hval15 hbit15
  rw [xstepSum_eval, xsigmaSumLC_eval, xsigmaSumLC_eval, hs1, hs0]
  rw [show (ZLC.toF (wPlugLC (t - 16))).eval σ = ((xW σ (t - 16) : ℕ) : F) from by
    rw [xW]
    exact (ZMod.natCast_zmod_val ((ZLC.toF (wPlugLC (t - 16))).eval σ)).symm]
  rw [show (ZLC.toF (wPlugLC (t - 7))).eval σ = ((xW σ (t - 7) : ℕ) : F) from by
    rw [xW]
    exact (ZMod.natCast_zmod_val ((ZLC.toF (wPlugLC (t - 7))).eval σ)).symm]
  push_cast
  ring

/-- **The step's `reduce::<34>` produces the new word.** -/
theorem xW_eq_reduce (t : ℕ) (ht : 16 ≤ t) (ht' : t ≤ 61) (σ : ℕ → F)
    (hstep : Sat (xstepSegs t) σ) :
    xW σ t = ((ZLC.toF (xstepSum t)).eval σ).val % 2 ^ 32 := by
  set S : F := (ZLC.toF (xstepSum t)).eval σ with hS
  set c : Call := ⟨Xark.Templates.Reduce34.template, [xstepSum t], schedBase t⟩ with hc
  have hmem : (Seg.call c) ∈ xstepSegs t := by
    simp [xstepSegs, c, List.mem_append]
  have hspec := Xark.Templates.Reduce34.soundness (c.lift σ)
    (Call.sat_rows (Xark.Circuit.sat_seg hmem hstep))
  rw [Xark.Templates.Reduce34.Spec, Xark.Reduce.SpecAt] at hspec
  obtain ⟨hlt, houts⟩ := hspec
  have hin : (c.t.ins (c.lift σ)).getD 0 0 = S := by
    have h1 : c.t.ins (c.lift σ) = [(ZLC.toF (xstepSum t)).eval σ] := by
      rw [Call.ins, Xark.Templates.Reduce34.inputs_eq]
      simp only [List.map_cons, List.map_nil]
      congr 1
      rw [Xark.R1cs.LC.eval_bind]
      simp [c, Call.env, LC.eval, LC.var, ZLC.toF]
    rw [h1]
    simp [hS]
  rw [hin] at hlt houts
  -- the reduce's outputs are the schedule word's bits
  have hout : ∀ i < 32, σ (schedBase t + i) = Xark.Template.bitOf S i := by
    intro i hi
    have h1 : c.t.outs (c.lift σ) = (List.range 32).map (fun i => σ (schedBase t + i)) := by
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
  have hbit' : ∀ i < 32, IsBit ((xwbit t i).toF.eval σ) := by
    intro i hi
    rw [xwbit, if_neg (by omega)]
    have h2 : (ZLC.toF (⟨0, [((1 : ℤ), schedBase t + i)]⟩ : ZLC)).eval σ
        = σ (schedBase t + i) := by
      simp [ZLC.toF, LC.eval]
    rw [h2, hout i hi, Xark.Template.bitOf]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [xW_of_sched t σ ht hbit']
  rw [show (∑ i ∈ Finset.range 32, 2 ^ i * (σ (schedBase t + i)).val)
      = (∑ i ∈ Finset.range 32, 2 ^ i * ((Xark.Template.bitOf S i).val)) from by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hout i (Finset.mem_range.mp hi)]]
  exact sum_bitOf_val S



/-! ## The step's semantics -/

/-- **The schedule step.** A satisfied step's `reduce::<34>` produces `W[t]`'s value as
`σ₁(W[t-2]) + W[t-7] + σ₀(W[t-15]) + W[t-16]` mod `2^32` — provided the two `σ` operands'
bits are the bits of their words (`hval2`, `hval15`, from `block_word_sem` for the block
words and from `xW_eq_xWbits_of_sched` for the schedule words) and the two addend words
are 32-bit values (`hb7`, `hb16`: the previous steps' `reduce` outputs are bits). -/
theorem step_sem (t : ℕ) (ht : 16 ≤ t) (ht' : t ≤ 61) (σ : ℕ → F)
    (hstep : Sat (xstepSegs t) σ)
    (hbit2 : ∀ i < 32, IsBit ((xwbit (t - 2) i).toF.eval σ))
    (hbit15 : ∀ i < 32, IsBit ((xwbit (t - 15) i).toF.eval σ))
    (hval2 : xW σ (t - 2) = xWbits σ (t - 2))
    (hval15 : xW σ (t - 15) = xWbits σ (t - 15))
    (hb7 : xW σ (t - 7) < 2 ^ 32) (hb16 : xW σ (t - 16) < 2 ^ 32) :
    xW σ t = (Xark.Sha256Spec.sigma1Val (xW σ (t - 2)) + xW σ (t - 7)
      + Xark.Sha256Spec.sigma0Val (xW σ (t - 15)) + xW σ (t - 16)) % 2 ^ 32 := by
  have hS := xstepSum_val t σ hstep hbit2 hbit15 hval2 hval15
  have hred := xW_eq_reduce t ht ht' σ hstep
  have hs1 : Xark.Sha256Spec.sigma1Val (xW σ (t - 2)) < 2 ^ 32 :=
    Xark.Sha256Spec.wordNat_lt _
  have hs0 : Xark.Sha256Spec.sigma0Val (xW σ (t - 15)) < 2 ^ 32 :=
    Xark.Sha256Spec.wordNat_lt _
  have hlt : xW σ (t - 16) + xW σ (t - 7) + Xark.Sha256Spec.sigma1Val (xW σ (t - 2))
      + Xark.Sha256Spec.sigma0Val (xW σ (t - 15)) < Xark.r := by
    have hr : (2 : ℕ) ^ 34 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
    omega
  rw [hred, hS, ZMod.val_natCast_of_lt hlt]
  have heq : xW σ (t - 16) + xW σ (t - 7) + Xark.Sha256Spec.sigma1Val (xW σ (t - 2))
      + Xark.Sha256Spec.sigma0Val (xW σ (t - 15))
      = Xark.Sha256Spec.sigma1Val (xW σ (t - 2)) + xW σ (t - 7)
        + Xark.Sha256Spec.sigma0Val (xW σ (t - 15)) + xW σ (t - 16) := by omega
  rw [heq]

/-- **The schedule steps 32..61**, where all four input words are earlier schedule words:
the step's rows, the operands' bits and the two addends' bounds suffice. -/
theorem step_sem_sched (t : ℕ) (ht : 32 ≤ t) (ht' : t ≤ 61) (σ : ℕ → F)
    (hstep : Sat (xstepSegs t) σ)
    (hbit2 : ∀ i < 32, IsBit ((xwbit (t - 2) i).toF.eval σ))
    (hbit15 : ∀ i < 32, IsBit ((xwbit (t - 15) i).toF.eval σ))
    (hb7 : xW σ (t - 7) < 2 ^ 32) (hb16 : xW σ (t - 16) < 2 ^ 32) :
    xW σ t = (Xark.Sha256Spec.sigma1Val (xW σ (t - 2)) + xW σ (t - 7)
      + Xark.Sha256Spec.sigma0Val (xW σ (t - 15)) + xW σ (t - 16)) % 2 ^ 32 :=
  step_sem t (by omega) ht' σ hstep hbit2 hbit15
    (xW_eq_xWbits_of_sched (t - 2) σ (by omega) hbit2)
    (xW_eq_xWbits_of_sched (t - 15) σ (by omega) hbit15) hb7 hb16



/-! ## The block words' bits

The sixteen block words are the padded message's bytes: byte `p < 53` is a circuit input
read by the `to_bits` call at segment `2 + p` (`xbyte_spec`), and bytes `53..63` are the
FIPS 180-4 padding constants (`WordInfra.padByte`). `xwbit` reads exactly those bits. -/

/-- **The 53 message bytes' `to_bits` calls**, as one window check against the export. -/
theorem xseg_tobits_window :
    ((List.range 53).map fun p => xseg (2 + p)) =
      ((List.range 53).map fun p =>
        .call ⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩], 8315 + 7 * p⟩) := by
  decide +kernel

/-- **Byte `p`'s `to_bits` call is the expected one.** -/
theorem xseg_tobits (p : ℕ) (hp : p < 53) :
    xseg (2 + p) =
      .call ⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩], 8315 + 7 * p⟩ := by
  have hp' : p < (List.range 53).length := by simpa using hp
  have h4 : (List.range 53)[p]? = some p := by
    rw [List.getElem?_eq_getElem hp', List.getElem_range]
  have h := congrArg (fun l => l.getD p (.glue [])) xseg_tobits_window
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, h4, Option.map_some,
    Option.getD_some] at h
  exact h

/-- **The byte `to_bits` call's bit-0 wiring**: the combination its seven witnesses leave. -/
theorem xbyteBitLC_zero_bind (p : ℕ) :
    ZLC.toF (xbyteBitLC p 0)
      = Xark.R1cs.LC.bind (Xark.Templates.ToBits.lowLC 7)
          (⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩], 8315 + 7 * p⟩ : Call).env := by
  simp [xbyteBitLC, Xark.Templates.ToBits.lowLC, ZLC.toF, Xark.R1cs.LC.bind,
    Xark.R1cs.LC.var, Call.env, List.flatMap, List.map, List.range, List.range.loop]
  norm_num

/-- **A message byte's `to_bits` spec**, read off its segment's rows. -/
theorem xbyte_spec (p : ℕ) (hp : p < 53) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    (σ p).val < 2 ^ 8 ∧ ∀ j < 8,
      (ZLC.toF (xbyteBitLC p j)).eval σ = Xark.Template.bitOf (σ p) j := by
  have hlen' : Rsa2048Pkcs1Sha256Hashed.circuit.length = 11254 := by decide +kernel
  have hlen : 2 + p < Rsa2048Pkcs1Sha256Hashed.circuit.length := by omega
  have hseg := xseg_tobits p hp
  have hsat := xcall_sat_of h (2 + p) _ hseg hlen
  have hspec := Xark.Templates.ToBits.soundness _ hsat
  obtain ⟨hlt, houts⟩ := hspec
  have hin : (⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩], 8315 + 7 * p⟩ : Call).t.ins
      ((⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩], 8315 + 7 * p⟩ : Call).lift σ)
      = [σ p] := by
    rw [Call.ins, Xark.Templates.ToBits.inputs_eq]
    simp only [List.map_cons, List.map_nil]
    congr 1
    rw [Xark.R1cs.LC.eval_bind]
    simp [Call.env, LC.eval, LC.var, ZLC.toF]
  rw [hin] at hlt houts
  refine ⟨by simpa using hlt, ?_⟩
  have h1 : (⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩], 8315 + 7 * p⟩ : Call).t.outs
      ((⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩], 8315 + 7 * p⟩ : Call).lift σ)
      = (ZLC.toF (xbyteBitLC p 0)).eval σ ::
        (List.range 7).map (fun i => σ (8315 + 7 * p + i)) := by
    have hhead : (Xark.R1cs.LC.bind (Xark.Templates.ToBits.lowLC 7)
        (⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩], 8315 + 7 * p⟩ : Call).env).eval σ
        = (ZLC.toF (xbyteBitLC p 0)).eval σ := by
      rw [← xbyteBitLC_zero_bind p]
    have htail : (List.map
        (fun i => (Xark.R1cs.LC.bind (Xark.R1cs.LC.var (.wit i))
          (⟨Xark.Templates.ToBits.template, [⟨0, [((1 : ℤ), p)]⟩],
            8315 + 7 * p⟩ : Call).env).eval σ)
        (List.range 7))
        = (List.range 7).map (fun i => σ (8315 + 7 * p + i)) := by
      refine List.map_congr_left fun i _ => ?_
      rw [Xark.R1cs.LC.eval_bind]
      simp [Call.env, LC.eval, LC.var]
    rw [Call.outs, Xark.Templates.ToBits.outputs_eq, Xark.Templates.ToBits.modelOutputs]
    simp only [List.map_cons, List.map_map]
    rw [List.cons.injEq]
    exact ⟨hhead, htail⟩
  rw [h1] at houts
  have h2 : (ZLC.toF (xbyteBitLC p 0)).eval σ = Xark.Template.bitOf (σ p) 0 := by
    have := congrArg (fun l => l.getD 0 (0 : F)) houts
    simpa using this
  have h3 : ∀ i < 7, σ (8315 + 7 * p + i) = Xark.Template.bitOf (σ p) (i + 1) := by
    intro i hi
    have h := congrArg (fun l => l.getD (i + 1) (0 : F)) houts
    have h4 : (List.range 7)[i]? = some i := by
      rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_range]
    have h5 : (List.range 8)[i + 1]? = some (i + 1) := by
      rw [List.getElem?_eq_getElem (by simpa using Nat.succ_lt_succ hi), List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at h
    simp only [List.getElem?_cons_succ, List.getElem?_map, h4, h5] at h
    simpa using h
  intro j hj
  cases j with
  | zero => simpa using h2
  | succ j =>
    have hj' := h3 j (Nat.lt_of_succ_lt_succ hj)
    simpa [xbyteBitLC, ZLC.toF, LC.eval] using hj' 

/-! ## The model against the export -/

/-- **The regular step 20's run is the model** (64 `xor3` calls and the `reduce`). -/
theorem xstep_eq_20 :
    ((List.range (xstepSegs 20).length).map fun j => xseg (xstepSegStart 20 + j)) =
      xstepSegs 20 := by
  decide +kernel

/-- **The irregular step 28's run is the model**: `σ₀(W[13])`'s operand has 20 variable
bits (byte 52's), so only 52 `xor3` calls are emitted and `σ₀`'s other 12 output bits are
folded constants. -/
theorem xstep_eq_28 :
    ((List.range (xstepSegs 28).length).map fun j => xseg (xstepSegStart 28 + j)) =
      xstepSegs 28 := by
  decide +kernel

/-- **The block-word-boundary step 17's run is the model.** Its `σ₁` operand is `W[15]`,
the only block word whose bytes include the message length's `0x01`, so this check pins
the padding table (`WordInfra.padByte`) as well as the segment list. -/
theorem xstep_eq_17 :
    ((List.range (xstepSegs 17).length).map fun j => xseg (xstepSegStart 17 + j)) =
      xstepSegs 17 := by
  decide +kernel

/-! ## The block words are the padded message's words

The sixteen block words are the padded message's sixteen 32-bit words. This section reads
them off the circuit: each message byte is a `to_bits` call (`xbyte_spec`), the padding is
the FIPS 180-4 table (`padByte`), and `xwbit` is the wiring between them — so the bit sum
`xWbits` is `Xark.Sha256Spec.blockWord`'s value of `Xark.Sha256Spec.padBlock` of the
message's bits. -/

/-- The circuit's message: the 53 input bytes' values. -/
def xmsg (σ : ℕ → F) : List ℕ := (List.range 53).map fun q => (σ q).val

theorem xmsg_length (σ : ℕ → F) : (xmsg σ).length = 53 := by simp [xmsg]

/-- `bytesBits` has eight bits per byte. -/
theorem bytesBits_length (bs : List ℕ) :
    (Xark.Sha256Spec.bytesBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Xark.Sha256Spec.bytesBits, List.flatMap_cons]; omega

/-- The 53-byte message is 424 bits, so it pads to one block. -/
theorem xmsg_bits_length (σ : ℕ → F) :
    (Xark.Sha256Spec.bytesBits (xmsg σ)).length = 424 := by
  rw [bytesBits_length, xmsg_length]

theorem xmsg_getD (σ : ℕ → F) {q : ℕ} (hq : q < 53) : (xmsg σ).getD q 0 = (σ q).val := by
  have hq' : q < (List.range 53).length := by simpa using hq
  have h4 : (List.range 53)[q]? = some q := by
    rw [List.getElem?_eq_getElem hq', List.getElem_range]
  simp only [xmsg, List.getD_eq_getElem?_getD, List.getElem?_map, h4, Option.map_some,
    Option.getD_some]

/-- **The bit at position `8q+r` of `bytesBits`** is bit `7-r` of byte `q` (the bytes'
bits are most significant first, the word's least significant first). -/
theorem bytesBits_getD (bs : List ℕ) (q r : ℕ) (hr : r < 8) (hq : q < bs.length) :
    (Xark.Sha256Spec.bytesBits bs).getD (8 * q + r) false
      = (bs.getD q 0).testBit (7 - r) := by
  induction bs generalizing q with
  | nil => simp at hq
  | cons b bs ih =>
    rw [Xark.Sha256Spec.bytesBits, List.flatMap_cons]
    cases q with
    | zero =>
      rw [show 8 * 0 + r = r from by ring]
      rw [List.getD_append _ _ _ r (by simpa using hr)]
      have hget : ((List.range 8).map fun i => b.testBit (7 - i)).getD r false
          = b.testBit (7 - r) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using hr), List.getElem_range]
        rfl
      rw [hget]
      rfl
    | succ q =>
      have hq' : q < bs.length := by simpa using hq
      have hsplit : 8 * (q + 1) + r
          = ((List.range 8).map fun i => b.testBit (7 - i)).length + (8 * q + r) := by
        simp; ring
      rw [hsplit, List.getD_append_right _ _ _ _ (by simp)]
      simp only [Nat.add_sub_cancel_left]
      exact ih q hq'

/-- The 424-bit message's padding: the `1` delimiter, 23 zeros and the 64-bit length. -/
theorem padZeros_425 : Xark.Sha256Spec.padZeros 425 = 23 := by
  simp [Xark.Sha256Spec.padZeros]

theorem padBits_424 (msg : List Bool) (hlen : msg.length = 424) :
    Xark.Sha256Spec.padBits msg
      = msg ++ ([true] ++ (List.replicate 23 false ++ Xark.Sha256Spec.bitsBE 424 64)) := by
  simp [Xark.Sha256Spec.padBits, hlen, padZeros_425, List.append_assoc]

/-- The padding starts after the message's 424 bits. -/
theorem padBits_getD_msg (msg : List Bool) (hlen : msg.length = 424) (p : ℕ) (hp : p < 424) :
    (Xark.Sha256Spec.padBits msg).getD p false = msg.getD p false := by
  rw [padBits_424 msg hlen]
  exact List.getD_append msg _ false p (by simpa [hlen] using hp)

/-- The bit at position `q` of a big-endian `len`-bit number is bit `len-1-q`. -/
theorem bitsBE_getD (n len q : ℕ) (hq : q < len) :
    (Xark.Sha256Spec.bitsBE n len).getD q false = n.testBit (len - 1 - q) := by
  rw [Xark.Sha256Spec.bitsBE, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hq), List.getElem_range]
  rfl

/-- **The padding bits at block positions 424..511**: the delimiter, the zeros, then the
64-bit big-endian length. -/
theorem padBits_getD_ge (msg : List Bool) (hlen : msg.length = 424) (p : ℕ)
    (hp : 424 ≤ p) (hp' : p < 512) :
    (Xark.Sha256Spec.padBits msg).getD p false
      = (if p = 424 then true else if p < 448 then false
          else (424 : ℕ).testBit (63 - (p - 448))) := by
  rw [padBits_424 msg hlen]
  rw [List.getD_append_right msg _ false p (by simpa [hlen] using hp)]
  simp only [hlen, List.singleton_append]
  by_cases h0 : p = 424
  · subst h0; simp
  · by_cases h1 : p < 448
    · rw [if_neg h0, if_pos h1]
      rw [show p - 424 = (p - 424 - 1) + 1 from by omega]
      rw [List.getD_cons_succ]
      rw [List.getD_append (List.replicate 23 false) _ false (p - 424 - 1) (by
        simp only [List.length_replicate]; omega)]
      exact List.getD_replicate false (by omega)
    · rw [if_neg h0, if_neg h1]
      rw [show p - 424 = (p - 424 - 1) + 1 from by omega]
      rw [List.getD_cons_succ]
      rw [show p - 424 - 1 = 23 + (p - 424 - 1 - 23) from by omega]
      rw [List.getD_append_right (List.replicate 23 false) _ false
        (23 + (p - 424 - 1 - 23)) (by simp)]
      simp only [Nat.add_sub_cancel_left, List.length_replicate]
      rw [show p - 424 - 1 - 23 = p - 448 from by omega]
      exact bitsBE_getD 424 64 (p - 448) (by omega)

/-- `padByte` is `none` on the message's own bytes. -/
theorem padByte_of_lt (p : ℕ) (hp : p < 53) : padByte p = none := by
  interval_cases p <;> rfl

/-- **A block word's bit is the padded block's bit.** Word `t`'s bit `i` is block bit
`32t + 31 - i`: a `to_bits` bit of a message byte, or a padding constant. -/
theorem xwbit_eval_block (t i : ℕ) (ht : t < 16) (hi : i < 32) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    (xwbit t i).toF.eval σ
      = (if (Xark.Sha256Spec.padBits (Xark.Sha256Spec.bytesBits (xmsg σ))).getD
          (32 * t + 31 - i) false then 1 else 0) := by
  have hlen := xmsg_bits_length σ
  have hpidx : 32 * t + 31 - i = 8 * (4 * t + 3 - i / 8) + (7 - i % 8) := by omega
  have hj8 : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [xwbit, if_pos ht]
  dsimp only
  by_cases hpad : 53 ≤ 4 * t + 3 - i / 8
  · have hp424 : 424 ≤ 32 * t + 31 - i := by rw [hpidx]; omega
    have hp512 : 32 * t + 31 - i < 512 := by rw [hpidx]; omega
    have hcases : 4 * t + 3 - i / 8 = 53 ∨ 4 * t + 3 - i / 8 = 54 ∨
        4 * t + 3 - i / 8 = 55 ∨ 4 * t + 3 - i / 8 = 56 ∨ 4 * t + 3 - i / 8 = 57 ∨
        4 * t + 3 - i / 8 = 58 ∨ 4 * t + 3 - i / 8 = 59 ∨ 4 * t + 3 - i / 8 = 60 ∨
        4 * t + 3 - i / 8 = 61 ∨ 4 * t + 3 - i / 8 = 62 ∨ 4 * t + 3 - i / 8 = 63 := by omega
    have jcases : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨
        i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
    rw [padBits_getD_ge _ hlen _ hp424 hp512, hpidx]
    rcases hcases with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at ⊢ <;>
      rcases jcases with h'|h'|h'|h'|h'|h'|h'|h' <;> rw [h'] at ⊢
    all_goals simp only [LC.eval, ZLC.toF, padByte, xpadBitLC, Nat.testBit_zero, Nat.reduceMod,
      zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, CharP.cast_eq_zero, Int.cast_zero,
      List.map_nil, List.sum_nil, add_zero, Nat.reduceMul, tsub_zero, Nat.reduceSub, Nat.reduceAdd,
      Nat.reduceEqDiff, Nat.reduceLT, Nat.add_one_sub_one]
    all_goals decide
  · have hpos_lt : 4 * t + 3 - i / 8 < 53 := by omega
    have hp424 : 32 * t + 31 - i < 424 := by rw [hpidx]; omega
    rw [padByte_of_lt _ hpos_lt, padBits_getD_msg _ hlen _ hp424]
    have hbytes : (Xark.Sha256Spec.bytesBits (xmsg σ)).getD (32 * t + 31 - i) false
        = ((xmsg σ).getD (4 * t + 3 - i / 8) 0).testBit (i % 8) := by
      rw [hpidx]
      rw [bytesBits_getD (xmsg σ) (4 * t + 3 - i / 8) (7 - i % 8) (by omega)
        (by rw [xmsg_length σ]; omega)]
      rw [show 7 - (7 - i % 8) = i % 8 from by omega]
    rw [hbytes]
    rw [xmsg_getD σ hpos_lt]
    rw [(xbyte_spec (4 * t + 3 - i / 8) hpos_lt σ h).2 (i % 8) hj8]
    simp [Xark.Template.bitOf]

/-- **The block words are the padded message's words.** For `t < 16`, the value the sixteen
`to_bits` calls and the padding table give `W[t]` is `Xark.Sha256Spec.blockWord`'s value of
the message's FIPS 180-4 padded block. -/
theorem block_word_sem (t : ℕ) (ht : t < 16) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xWbits σ t
      = Xark.Sha256Spec.wordNat
          (Xark.Sha256Spec.blockWord
            (Xark.Sha256Spec.padBlock (Xark.Sha256Spec.bytesBits (xmsg σ))
              (xmsg_bits_length σ)) t) := by
  rw [Xark.Sha256Spec.wordNat_blockWord]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [xwbit_eval_block t i ht (Finset.mem_range.mp hi) σ h]
  have hpb : Xark.Sha256Spec.padBlock (Xark.Sha256Spec.bytesBits (xmsg σ))
      (xmsg_bits_length σ) = Xark.Sha256Spec.padBits (Xark.Sha256Spec.bytesBits (xmsg σ)) := rfl
  rw [hpb]
  cases hb : (Xark.Sha256Spec.padBits (Xark.Sha256Spec.bytesBits (xmsg σ))).getD
      (32 * t + 31 - i) false
  · simp
  · simp [ZMod.val_one]


end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
