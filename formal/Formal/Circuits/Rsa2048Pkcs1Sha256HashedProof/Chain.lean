/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.SchedVal
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks0
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks1
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks2
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks3
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks4
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.RoundsChecks5

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The SHA-256 circuit's 64-round chain

`Rounds.round_sem` says what rounds `2..61` compute in the two words they reduce, and
round 63 (which has no reduction at all) is pure bookkeeping. This file assembles them
into the *state* the rounds carry: `xstate σ r` is the eight working words before round
`r`, read off the circuit, and `xstate_step` says one round of the circuit is one
`Xark.Sha256Spec.round`.

Rounds 0, 1 and 62 enter as the hypotheses `h0`, `h1`, `h62` of `xstate_step`: one round
each, stated as `xstate σ (r+1) = round (xstate σ r) (K r) (xWround σ r)`. That is the
form their segment models' semantics deliver (`Special.round0_sem`,
`Special2.round1_sem`, `Special2.round62_sem`, regrouped through `round_e_of`/
`round_a_of` below); discharging them is one `xstate_step`-shaped lemma each, needing
`Sat round0Segs σ`/`round1Segs`/`round62Segs` (`SpecialChecks`) in addition to the
circuit's satisfaction.

Round 63 emits no `reduce`: its `T1`/`T2` sums go straight into the feed-forward's
`reduce::<36>` lanes. `xT1`/`xT2` are those sums as `round` names them; `xstate σ 64`
carries them reduced, which is the state `round` returns (`(t1 + t2) % 2³²` and
`(d + t1) % 2³²`). The digest lanes add the raw sums to `H0` and reduce once;
`Xark.feedForward_fused` is the bridge.

`round` reads its `W` argument only through `(… + w) % 2³²`, so the chain feeds round `t`
the word `xWround σ t`: the circuit's `W[t]` for `t < 62` (where a `reduce` exists) and
the raw schedule sums `xW62raw`/`xW63raw`, reduced, for the last two rounds, which the
export never reduces. `xWround` is *the spec's* schedule for every `t`
(`xWround_eq_schedVal`), which is what turns the chain into `Xark.Sha256Spec.rounds`.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Templates.Add32 (IsBit)
open Xark.Sha256Spec (schedVal_step)

-- `Src.val` is a 32-term `Finset` sum; a tactic that unfolds it (any unification
-- attempt on a symbolic word) multiplies the term by its 32 bits. Every proof here
-- works on the *named* words instead, so keep the sum opaque to unification.
attribute [local irreducible] Src.val

/-! ## The last two schedule words, unreduced -/

/-- `W[62]`'s unreduced value: `σ₁(W[60]) + W[55] + σ₀(W[47]) + W[46]` (FIPS 180-4
§6.2.2 step 1 for `t = 62`). The export has no `reduce` for it: the sum enters round 62's
`e'` plug (`Special.spR62EPlug`) as it stands. Its body is `Special2.spW62Val`'s. -/
def xW62raw (σ : ℕ → F) : ℕ :=
  Xark.Sha256Spec.sigma1Val (xW σ 60) + xW σ 55 + Xark.Sha256Spec.sigma0Val (xW σ 47)
    + xW σ 46

/-- `W[63]`'s unreduced value: `σ₁(W[61]) + W[56] + σ₀(W[48]) + W[47]`. Its body is
`Special2.spW63Val`'s. -/
def xW63raw (σ : ℕ → F) : ℕ :=
  Xark.Sha256Spec.sigma1Val (xW σ 61) + xW σ 56 + Xark.Sha256Spec.sigma0Val (xW σ 48)
    + xW σ 47

/-- The word the round chain feeds round `t`: `xW` for `t < 62` (where the circuit
reduces the schedule word), the raw sums above reduced for the last two rounds, and `0`
past the schedule (which no round reads, and which is the spec's schedule there). -/
def xWround (σ : ℕ → F) (t : ℕ) : ℕ :=
  if t < 62 then xW σ t
  else if t = 62 then xW62raw σ % 2 ^ 32
  else if t = 63 then xW63raw σ % 2 ^ 32 else 0

/-- Below the last reduced word, the round's word is `xW`. -/
theorem xWround_of_lt (σ : ℕ → F) {t : ℕ} (h : t < 62) : xWround σ t = xW σ t :=
  if_pos h

/-- Round 62's word. -/
theorem xWround_62 (σ : ℕ → F) : xWround σ 62 = xW62raw σ % 2 ^ 32 := by
  simp [xWround]

/-- Round 63's word. -/
theorem xWround_63 (σ : ℕ → F) : xWround σ 63 = xW63raw σ % 2 ^ 32 := by
  simp [xWround]

/-- Past the schedule, the chain's word is `0`. -/
theorem xWround_of_ge (σ : ℕ → F) {t : ℕ} (h : 64 ≤ t) : xWround σ t = 0 := by
  simp [xWround, show ¬ t < 62 by omega, show t ≠ 62 by omega, show t ≠ 63 by omega]

/-! ## Round 63's sums, as `round` names them -/

/-- Round 63's `T1`, as `Xark.Sha256Spec.round`'s `t1` argument: `h + Σ₁(e) + Ch(e,f,g) +
K[63] + W[63]`, with the round's working words (its `h` is `e'₅₉`; its `e`, `f`, `g` are
`e'₆₂`, `e'₆₁`, `e'₆₀`). `W[63]` is the raw schedule sum, reduced — the export never
reduces it. The feed-forward's lanes 0 and 4 carry the same sum unreduced into a
`reduce::<36>` (`Special.spT1Terms`, `Special2.spT1Val`). -/
def xT1 (σ : ℕ → F) : ℕ :=
  Src.val (eSrc 59) σ + Xark.Sha256Spec.bigSigma1Val (Src.val (eSrc 62) σ)
    + Xark.Sha256Spec.chVal (Src.val (eSrc 62) σ) (Src.val (eSrc 61) σ)
        (Src.val (eSrc 60) σ)
    + Xark.Sha256Spec.K 63 + xW63raw σ % 2 ^ 32

/-- Round 63's `T2`, `round`'s `t2` argument: `Σ₀(a) + Maj(a,b,c)`. Its body is
`Special2.spT2Val`'s. -/
def xT2 (σ : ℕ → F) : ℕ :=
  Xark.Sha256Spec.bigSigma0Val (Src.val (aSrc 62) σ)
    + Xark.Sha256Spec.majVal (Src.val (aSrc 62) σ) (Src.val (aSrc 61) σ)
        (Src.val (aSrc 60) σ)

/-! ## The eight working words -/

/-- **The eight working words before round `r`, as the circuit holds them.**

`r = 0` is the IV. For `1 ≤ r ≤ 63` the `a`-chain words are `a'ᵣ₋₁ … a'ᵣ₋₄` and the
`e`-chain words `e'ᵣ₋₁ … e'ᵣ₋₄` (`aSrc`/`eSrc` supply the IV lanes for negative indices).

After round 63 (`r ≥ 64`) there is nothing left to read: round 63 emits no `reduce`, so its
`a`/`e` lanes are the raw sums `T1 + T2` and `d + T1`, carried *reduced* here because that
is the state `round` names (`xstate64_a`/`xstate64_e` say so, and
`Xark.feedForward_fused` moves between the two forms for the digest). -/
def xstate (σ : ℕ → F) (r : ℕ) : Xark.Sha256Spec.State :=
  if r = 0 then Xark.Sha256Spec.initState Xark.Sha256Spec.H0
  else if r ≤ 63 then
    { a := Src.val (aSrc ((r : ℤ) - 1)) σ, b := Src.val (aSrc ((r : ℤ) - 2)) σ,
      c := Src.val (aSrc ((r : ℤ) - 3)) σ, d := Src.val (aSrc ((r : ℤ) - 4)) σ,
      e := Src.val (eSrc ((r : ℤ) - 1)) σ, f := Src.val (eSrc ((r : ℤ) - 2)) σ,
      g := Src.val (eSrc ((r : ℤ) - 3)) σ, h := Src.val (eSrc ((r : ℤ) - 4)) σ }
  else
    { a := (xT1 σ + xT2 σ) % 2 ^ 32, b := Src.val (aSrc 62) σ, c := Src.val (aSrc 61) σ,
      d := Src.val (aSrc 60) σ, e := (Src.val (aSrc 59) σ + xT1 σ) % 2 ^ 32,
      f := Src.val (eSrc 62) σ, g := Src.val (eSrc 61) σ, h := Src.val (eSrc 60) σ }

/-- The chain starts at the IV. -/
theorem xstate_zero (σ : ℕ → F) :
    xstate σ 0 = Xark.Sha256Spec.initState Xark.Sha256Spec.H0 := by
  simp [xstate]

/-- The IV as a state literal, with the `H0` words named `ivWord`. -/
theorem initState_H0 :
    Xark.Sha256Spec.initState Xark.Sha256Spec.H0 =
      ({ a := ivWord 0, b := ivWord 1, c := ivWord 2, d := ivWord 3, e := ivWord 4,
         f := ivWord 5, g := ivWord 6, h := ivWord 7 } : Xark.Sha256Spec.State) := rfl

/-- The words before round `r` (`1 ≤ r ≤ 63`): `a'ᵣ₋₁ … a'ᵣ₋₄` and `e'ᵣ₋₁ … e'ᵣ₋₄`. -/
theorem xstate_of_pos (σ : ℕ → F) {r : ℕ} (h0 : 1 ≤ r) (h63 : r ≤ 63) :
    xstate σ r =
      ({ a := Src.val (aSrc ((r : ℤ) - 1)) σ, b := Src.val (aSrc ((r : ℤ) - 2)) σ,
         c := Src.val (aSrc ((r : ℤ) - 3)) σ, d := Src.val (aSrc ((r : ℤ) - 4)) σ,
         e := Src.val (eSrc ((r : ℤ) - 1)) σ, f := Src.val (eSrc ((r : ℤ) - 2)) σ,
         g := Src.val (eSrc ((r : ℤ) - 3)) σ, h := Src.val (eSrc ((r : ℤ) - 4)) σ }
        : Xark.Sha256Spec.State) := by
  simp only [xstate]
  rw [if_neg (by omega), if_pos h63]

/-- The words after round 63: the two sums, reduced. -/
theorem xstate_of_ge64 (σ : ℕ → F) {r : ℕ} (h : 64 ≤ r) :
    xstate σ r =
      ({ a := (xT1 σ + xT2 σ) % 2 ^ 32, b := Src.val (aSrc 62) σ,
         c := Src.val (aSrc 61) σ, d := Src.val (aSrc 60) σ,
         e := (Src.val (aSrc 59) σ + xT1 σ) % 2 ^ 32, f := Src.val (eSrc 62) σ,
         g := Src.val (eSrc 61) σ, h := Src.val (eSrc 60) σ }
        : Xark.Sha256Spec.State) := by
  simp only [xstate]
  rw [if_neg (by omega), if_neg (by omega)]

/-- The `a` lane after round 63 is the reduced `T1 + T2`. -/
theorem xstate64_a (σ : ℕ → F) : (xstate σ 64).a = (xT1 σ + xT2 σ) % 2 ^ 32 := by
  rw [xstate_of_ge64 σ (le_refl 64)]

/-- The `e` lane after round 63 is the reduced `d + T1`. -/
theorem xstate64_e (σ : ℕ → F) :
    (xstate σ 64).e = (Src.val (aSrc 59) σ + xT1 σ) % 2 ^ 32 := by
  rw [xstate_of_ge64 σ (le_refl 64)]

/-! ## The arithmetic of a round's two reduced words

`Xark.Sha256Spec.round` names the round sums its own way — `t1` reduced before `e'` is
formed, `t2` reduced before the addition — while the circuit reduces the whole
`d + h + Σ₁ + Ch + K + W` once in `e'` and the whole `e' + 2³² − d + Σ₀ + Maj` once in
`a'`. These lemmas are that regrouping: `newA_of_newE` (`Formal/Sha256.lean`) is the `a'`
step. -/

/-- `d + (T1 % 2³²)` has the same residue as `d + T1`. -/
theorem round_e_of (D T1 : ℕ) : (D + T1 % 2 ^ 32) % 2 ^ 32 = (D + T1) % 2 ^ 32 := by
  conv_lhs => rw [Nat.add_mod]
  rw [Nat.mod_mod, ← Nat.add_mod]

/-- Replacing a sum's last addend by its residue does not move the residue. -/
theorem add_mod_mod_right (A W : ℕ) : (A + W) % 2 ^ 32 = (A + W % 2 ^ 32) % 2 ^ 32 :=
  (round_e_of A W).symm

/-- `a' = (e' + 2³² − d + T2) % 2³²` is `(T1 + T2) % 2³²`, the round's `t1 + t2`. -/
theorem round_a_of (D T1 S0 M : ℕ) (hD : D < 2 ^ 32) :
    (((D + T1) % 2 ^ 32 + 2 ^ 32 - D + S0 + M) % 2 ^ 32)
      = (T1 % 2 ^ 32 + (S0 + M) % 2 ^ 32) % 2 ^ 32 := by
  have hsub : ((D + T1) % 2 ^ 32 + 2 ^ 32 - D + S0 + M)
      = (((D + T1) % 2 ^ 32 + (2 ^ 32 - D)) + (S0 + M)) := by
    rw [Nat.add_sub_assoc (le_of_lt hD)]
    ring
  rw [hsub, Xark.newA_of_newE D T1 (S0 + M) hD, Nat.add_mod]

/-! ## The fold -/

/-- **A chain of rounds is one `foldl`**: if each step is `round`, the state after `n`
rounds is the left fold over `0 … n−1`. (The hypothesis is a `Π` binder introduced after
the induction: an `n`-dependent hypothesis in the context makes `induction` abstract it as
well, which the elaborator handles only very slowly.) -/
theorem xstate_fold (f : ℕ → Xark.Sha256Spec.State) (K W : ℕ → ℕ) :
    ∀ (n : ℕ), (∀ r < n, f (r + 1) = Xark.Sha256Spec.round (f r) (K r) (W r)) →
      f n = (List.range n).foldl (fun st t => Xark.Sha256Spec.round st (K t) (W t)) (f 0) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← ih (fun r hr => h r (Nat.lt_succ_of_lt hr))]
    exact h n (Nat.lt_succ_self n)

/-! ## Satisfying the models

The circuit is a list of `11 254` segments; the model checks (`SpecialChecks`,
`RoundsChecks*`, and `Rounds.lean`'s `xround_eq_7`/`xround_eq_20`) say the exported
windows are the models, so a satisfied circuit satisfies each model. -/

/-- A satisfying assignment satisfies segment `n`'s rows (past the end the segment is a
glue with no rows). -/
theorem xseg_sat_any {σ : ℕ → F} (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) (n : ℕ) :
    Sat (xseg n).rows σ := by
  by_cases hn : n < Rsa2048Pkcs1Sha256Hashed.circuit.length
  · exact xsegSat h hn
  · have hd : xseg n = Seg.glue [] := by
      rw [xseg, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [hd]
    exact fun r hr => absurd hr (by simp [Seg.rows])

/-- **A model whose segments are a window of the export is satisfied.** -/
theorem sat_of_window {M : List Seg} {n start : ℕ} {σ : ℕ → F}
    (hw : (List.range n).map (fun j => xseg (start + j)) = M)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : Sat M σ := by
  rw [sat_iff_forall]
  intro s hs
  rw [← hw] at hs
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
  exact xseg_sat_any h (start + j)

/-- **A satisfied circuit satisfies every regular round's model** (`2 ≤ r ≤ 61`). -/
theorem xround_sat (r : ℕ) (h2 : 2 ≤ r) (h61 : r ≤ 61) (σ : ℕ → F)
    (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) : Sat (xround r) σ := by
  interval_cases r
  · exact sat_of_window xround_eq_2 h
  · exact sat_of_window xround_eq_3 h
  · exact sat_of_window xround_eq_4 h
  · exact sat_of_window xround_eq_5 h
  · exact sat_of_window xround_eq_6 h
  · exact sat_of_window xround_eq_7 h
  · exact sat_of_window xround_eq_8 h
  · exact sat_of_window xround_eq_9 h
  · exact sat_of_window xround_eq_10 h
  · exact sat_of_window xround_eq_11 h
  · exact sat_of_window xround_eq_12 h
  · exact sat_of_window xround_eq_13 h
  · exact sat_of_window xround_eq_14 h
  · exact sat_of_window xround_eq_15 h
  · exact sat_of_window xround_eq_16 h
  · exact sat_of_window xround_eq_17 h
  · exact sat_of_window xround_eq_18 h
  · exact sat_of_window xround_eq_19 h
  · exact sat_of_window xround_eq_20 h
  · exact sat_of_window xround_eq_21 h
  · exact sat_of_window xround_eq_22 h
  · exact sat_of_window xround_eq_23 h
  · exact sat_of_window xround_eq_24 h
  · exact sat_of_window xround_eq_25 h
  · exact sat_of_window xround_eq_26 h
  · exact sat_of_window xround_eq_27 h
  · exact sat_of_window xround_eq_28 h
  · exact sat_of_window xround_eq_29 h
  · exact sat_of_window xround_eq_30 h
  · exact sat_of_window xround_eq_31 h
  · exact sat_of_window xround_eq_32 h
  · exact sat_of_window xround_eq_33 h
  · exact sat_of_window xround_eq_34 h
  · exact sat_of_window xround_eq_35 h
  · exact sat_of_window xround_eq_36 h
  · exact sat_of_window xround_eq_37 h
  · exact sat_of_window xround_eq_38 h
  · exact sat_of_window xround_eq_39 h
  · exact sat_of_window xround_eq_40 h
  · exact sat_of_window xround_eq_41 h
  · exact sat_of_window xround_eq_42 h
  · exact sat_of_window xround_eq_43 h
  · exact sat_of_window xround_eq_44 h
  · exact sat_of_window xround_eq_45 h
  · exact sat_of_window xround_eq_46 h
  · exact sat_of_window xround_eq_47 h
  · exact sat_of_window xround_eq_48 h
  · exact sat_of_window xround_eq_49 h
  · exact sat_of_window xround_eq_50 h
  · exact sat_of_window xround_eq_51 h
  · exact sat_of_window xround_eq_52 h
  · exact sat_of_window xround_eq_53 h
  · exact sat_of_window xround_eq_54 h
  · exact sat_of_window xround_eq_55 h
  · exact sat_of_window xround_eq_56 h
  · exact sat_of_window xround_eq_57 h
  · exact sat_of_window xround_eq_58 h
  · exact sat_of_window xround_eq_59 h
  · exact sat_of_window xround_eq_60 h
  · exact sat_of_window xround_eq_61 h

/-! ## Reading the word sources

`eSrc`/`aSrc` at a nonnegative index are the variable words of an earlier round; at a
negative one, an IV lane. These are the facts the step lemmas need about them, plus the
IV's bounds. -/

/-- The IV word `k` fits in 32 bits. -/
theorem ivWord_lt (k : ℕ) (hk : k < 8) : ivWord k < 2 ^ 32 := by
  interval_cases k <;> decide

/-- A constant IV word's value is the word. -/
theorem src_val_konst_iv (k : ℕ) (hk : k < 8) (σ : ℕ → F) :
    Src.val (.konst (ivWord k)) σ = ivWord k := by
  rw [src_val_konst, Nat.mod_eq_of_lt (ivWord_lt k hk)]

/-- `eSrc` at a regular round's index is the round's variable word. -/
theorem eSrc_nat (k : ℕ) (h2 : 2 ≤ k) : eSrc (k : ℤ) = Src.var (vbase k + 224) := by
  have h0 : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast le_trans (by norm_num) h2
  rw [eSrc, if_pos h0]
  congr 1
  rw [eBaseOf]
  have h2' : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast h2
  simp only [if_pos h2', Int.toNat_natCast]

/-- `aSrc` at a regular round's index is the round's variable word. -/
theorem aSrc_nat (k : ℕ) (h2 : 2 ≤ k) (h62 : k ≠ 62) :
    aSrc (k : ℤ) = Src.var (vbase k + 293) := by
  have h0 : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast le_trans (by norm_num) h2
  rw [aSrc, if_pos h0]
  congr 1
  rw [aBaseOf]
  have h2' : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast h2
  have h62' : (k : ℤ) ≠ 62 := by omega
  simp only [if_neg h62', if_pos h2', Int.toNat_natCast]

/-- Bit hypotheses for an `e`-chain word. -/
theorem eSrc_isBit (σ : ℕ → F)
    (hbits : ∀ j : ℤ, 0 ≤ j → j < 62 →
      (∀ i < 32, IsBit (σ (eBaseOf j + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf j + i)))) (k : ℤ) (hk : k < 62) :
    ∀ i < 32, IsBit ((eSrc k).bit σ i) := by
  intro i hi
  by_cases h0 : 0 ≤ k
  · rw [eSrc, if_pos h0]
    simpa only [Src.bit] using (hbits k h0 hk).1 i hi
  · rw [eSrc, if_neg h0]
    exact Src.isBit_bit_konst _ i σ

/-- Bit hypotheses for an `a`-chain word. -/
theorem aSrc_isBit (σ : ℕ → F)
    (hbits : ∀ j : ℤ, 0 ≤ j → j < 62 →
      (∀ i < 32, IsBit (σ (eBaseOf j + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf j + i)))) (k : ℤ) (hk : k < 62) :
    ∀ i < 32, IsBit ((aSrc k).bit σ i) := by
  intro i hi
  by_cases h0 : 0 ≤ k
  · rw [aSrc, if_pos h0]
    simpa only [Src.bit] using (hbits k h0 hk).2 i hi
  · rw [aSrc, if_neg h0]
    exact Src.isBit_bit_konst _ i σ

/-- The plug's value is the word's value. -/
theorem wPlugLC_field (t : ℕ) (σ : ℕ → F) :
    (((wPlugLC t).const : F) + termsVal (wPlugLC t).terms σ) = ((xW σ t : ℕ) : F) := by
  rw [← plugVal_eq]
  exact (ZMod.natCast_zmod_val ((ZLC.toF (wPlugLC t)).eval σ)).symm

/-- The eight working words of round `r`, as the round's semantics names them. -/
theorem step_bits (r : ℕ) (hr : r ≤ 62) (σ : ℕ → F)
    (hbits : ∀ j : ℤ, 0 ≤ j → j < 62 →
      (∀ i < 32, IsBit (σ (eBaseOf j + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf j + i)))) :
    ∀ s ∈ [eSrc ((r : ℤ) - 1), eSrc ((r : ℤ) - 2), eSrc ((r : ℤ) - 3),
        eSrc ((r : ℤ) - 4), aSrc ((r : ℤ) - 1), aSrc ((r : ℤ) - 2),
        aSrc ((r : ℤ) - 3), aSrc ((r : ℤ) - 4)], ∀ i < 32, IsBit (s.bit σ i) := by
  intro s hs i hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h
  · rw [h]; exact eSrc_isBit σ hbits ((r : ℤ) - 1) (by omega) i hi
  · rw [h]; exact eSrc_isBit σ hbits ((r : ℤ) - 2) (by omega) i hi
  · rw [h]; exact eSrc_isBit σ hbits ((r : ℤ) - 3) (by omega) i hi
  · rw [h]; exact eSrc_isBit σ hbits ((r : ℤ) - 4) (by omega) i hi
  · rw [h]; exact aSrc_isBit σ hbits ((r : ℤ) - 1) (by omega) i hi
  · rw [h]; exact aSrc_isBit σ hbits ((r : ℤ) - 2) (by omega) i hi
  · rw [h]; exact aSrc_isBit σ hbits ((r : ℤ) - 3) (by omega) i hi
  · rw [h]; exact aSrc_isBit σ hbits ((r : ℤ) - 4) (by omega) i hi

/-! ## One round of the circuit is one `round`

Each lemma is one round: both states unfolded to their eight lanes, the two reduced words
from the round's semantics in the form `round`'s `t1 = (d + T1) % 2³²` wants, and the
`a'` regrouped by `round_a_of`. -/

/-- **Rounds 2..61.** -/
theorem xstate_step_regular (r : ℕ) (h2 : 2 ≤ r) (h61 : r ≤ 61) (σ : ℕ → F)
    (hsat : Sat (xround r) σ)
    (hbits : ∀ j : ℤ, 0 ≤ j → j < 62 →
      (∀ i < 32, IsBit (σ (eBaseOf j + i))) ∧
      (∀ i < 32, IsBit (σ (aBaseOf j + i))))
    (hWlt : xW σ r < 2 ^ 32) :
    xstate σ (r + 1) = Xark.Sha256Spec.round (xstate σ r) (Xark.Sha256Spec.K r) (xWround σ r) := by
  obtain ⟨hE, hA, -⟩ := round_sem r h2 h61 σ (xW σ r) hsat (step_bits r (by omega) σ hbits)
    (wPlugLC_field r σ) hWlt
  rw [xstate_of_pos σ (by omega) (by omega), xstate_of_pos σ (by omega) (by omega)]
  rw [show ((↑(r + 1) : ℤ) - 1) = (↑r : ℤ) from by push_cast; ring,
    show ((↑(r + 1) : ℤ) - 2) = ((↑r : ℤ) - 1) from by push_cast; ring,
    show ((↑(r + 1) : ℤ) - 3) = ((↑r : ℤ) - 2) from by push_cast; ring,
    show ((↑(r + 1) : ℤ) - 4) = ((↑r : ℤ) - 3) from by push_cast; ring,
    eSrc_nat r h2, aSrc_nat r h2 (by omega)]
  -- name every word value: no tactic may unfold a 32-term sum
  set E1 : ℕ := Src.val (eSrc ((r : ℤ) - 1)) σ
  set E2 : ℕ := Src.val (eSrc ((r : ℤ) - 2)) σ
  set E3 : ℕ := Src.val (eSrc ((r : ℤ) - 3)) σ
  set E4 : ℕ := Src.val (eSrc ((r : ℤ) - 4)) σ
  set A1 : ℕ := Src.val (aSrc ((r : ℤ) - 1)) σ
  set A2 : ℕ := Src.val (aSrc ((r : ℤ) - 2)) σ
  set A3 : ℕ := Src.val (aSrc ((r : ℤ) - 3)) σ
  set A4 : ℕ := Src.val (aSrc ((r : ℤ) - 4)) σ
  set Em : ℕ := Src.val (Src.var (vbase r + 224)) σ
  set Am : ℕ := Src.val (Src.var (vbase r + 293)) σ
  set S1 : ℕ := Xark.Sha256Spec.bigSigma1Val E1
  set C : ℕ := Xark.Sha256Spec.chVal E1 E2 E3
  set S0 : ℕ := Xark.Sha256Spec.bigSigma0Val A1
  set Mj : ℕ := Xark.Sha256Spec.majVal A1 A2 A3
  set W : ℕ := xW σ r
  rw [xWround_of_lt σ (by omega)]
  simp only [Xark.Sha256Spec.round]
  -- the `e'` value in the form `round`'s `d + t1` needs
  have hE' : Em = (A4 + (E4 + S1 + C + Xark.Sha256Spec.K r + W)) % 2 ^ 32 := by
    rw [hE]; congr 1; ring
  have hAm : Am = (Em + 2 ^ 32 - A4 + S0 + Mj) % 2 ^ 32 := hA
  have hD : A4 < 2 ^ 32 :=
    src_val_lt _ σ (aSrc_isBit σ hbits ((r : ℤ) - 4) (by omega))
  rw [hAm, hE', Xark.Sha256Spec.State.mk.injEq]
  exact ⟨round_a_of A4 (E4 + S1 + C + Xark.Sha256Spec.K r + W) S0 Mj hD, rfl, rfl, rfl,
    (round_e_of A4 (E4 + S1 + C + Xark.Sha256Spec.K r + W)).symm, rfl, rfl, rfl⟩

/-- **Round 63**: no reduction, the raw sums go into the feed-forward. -/
theorem xstate_step_63 (σ : ℕ → F) :
    xstate σ 64 = Xark.Sha256Spec.round (xstate σ 63) (Xark.Sha256Spec.K 63) (xWround σ 63) := by
  have h62 : ((63 : ℕ) : ℤ) - 1 = (62 : ℤ) := by norm_num
  have h61 : ((63 : ℕ) : ℤ) - 2 = (61 : ℤ) := by norm_num
  have h60 : ((63 : ℕ) : ℤ) - 3 = (60 : ℤ) := by norm_num
  have h59 : ((63 : ℕ) : ℤ) - 4 = (59 : ℤ) := by norm_num
  rw [xstate_of_ge64 σ (le_refl 64), xstate_of_pos σ (by norm_num) (by norm_num)]
  rw [h62, h61, h60, h59, xWround_63]
  simp only [xT1, xT2, Xark.Sha256Spec.round]
  rw [Xark.Sha256Spec.State.mk.injEq]
  exact ⟨Nat.add_mod _ _ _, rfl, rfl, rfl, (round_e_of _ _).symm, rfl, rfl, rfl⟩

/-! ## The chain, and the spec's rounds -/

/-- **The chain's word is the spec's schedule word**, for every index: `xW` below the last
`reduce`, the two raw sums above it, and `0` past the sixty-four words (which is what
`schedVal` reads there). -/
theorem xWround_eq_schedVal (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xWround σ = fun t => Xark.Sha256Spec.schedVal (xws σ) t := by
  funext t
  by_cases ht : t < 62
  · rw [xWround_of_lt σ ht]
    exact xW_eq_schedVal t ht σ h
  · have hge : 62 ≤ t := by omega
    by_cases h62 : t = 62
    · subst h62
      rw [xWround_62,
        schedVal_step (xws σ) (t := 62) (by norm_num) (by norm_num) (xws_length σ),
        show xW62raw σ = Xark.Sha256Spec.sigma1Val (xW σ 60) + xW σ 55
            + Xark.Sha256Spec.sigma0Val (xW σ 47) + xW σ 46 from rfl,
        xW_eq_schedVal 60 (by norm_num) σ h, xW_eq_schedVal 55 (by norm_num) σ h,
        xW_eq_schedVal 47 (by norm_num) σ h, xW_eq_schedVal 46 (by norm_num) σ h]
    · by_cases h63 : t = 63
      · subst h63
        rw [xWround_63,
          schedVal_step (xws σ) (t := 63) (by norm_num) (by norm_num) (xws_length σ),
          show xW63raw σ = Xark.Sha256Spec.sigma1Val (xW σ 61) + xW σ 56
              + Xark.Sha256Spec.sigma0Val (xW σ 48) + xW σ 47 from rfl,
          xW_eq_schedVal 61 (by norm_num) σ h, xW_eq_schedVal 56 (by norm_num) σ h,
          xW_eq_schedVal 48 (by norm_num) σ h, xW_eq_schedVal 47 (by norm_num) σ h]
      · have h64 : 64 ≤ t := by omega
        have hzero : Xark.Sha256Spec.schedVal (xws σ) t = 0 := by
          have hlen : (Xark.Sha256Spec.schedule (xws σ)).length = 64 := by
            rw [Xark.Sha256Spec.schedule_length, xws_length]
          rw [Xark.Sha256Spec.schedVal, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega), Option.getD_none]
        rw [xWround_of_ge σ h64, hzero]

/-- **One round of the chain**: `xstate_step` runs a round of the circuit. Rounds `2..61` are
`Rounds.round_sem` and round 63 is the raw-sum bookkeeping; rounds 0, 1 and 62 are taken as
the hypotheses `h0`, `h1`, `h62` (their segment models' semantics: `Special.round0_sem`,
`Special2.round1_sem`, `Special2.round62_sem`, regrouped to `Xark.Sha256Spec.round`). -/
theorem xstate_step (r : ℕ) (hr : r < 64) (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ)
    (hbits : ∀ j : ℤ, 0 ≤ j → j < 62 →
      (∀ i < 32, IsBit (σ (eBaseOf j + i))) ∧ (∀ i < 32, IsBit (σ (aBaseOf j + i))))
    (h0 : xstate σ 1 = Xark.Sha256Spec.round (xstate σ 0) (Xark.Sha256Spec.K 0) (xWround σ 0))
    (h1 : xstate σ 2 = Xark.Sha256Spec.round (xstate σ 1) (Xark.Sha256Spec.K 1) (xWround σ 1))
    (h62 : xstate σ 63
      = Xark.Sha256Spec.round (xstate σ 62) (Xark.Sha256Spec.K 62) (xWround σ 62)) :
    xstate σ (r + 1) = Xark.Sha256Spec.round (xstate σ r) (Xark.Sha256Spec.K r) (xWround σ r) := by
  have hreg (r : ℕ) (h2 : 2 ≤ r) (h61 : r ≤ 61) :
      xstate σ (r + 1) = Xark.Sha256Spec.round (xstate σ r) (Xark.Sha256Spec.K r)
        (xWround σ r) :=
    xstate_step_regular r h2 h61 σ (xround_sat r h2 h61 σ h) hbits
      (xW_lt r (by omega) σ h)
  interval_cases r
  · exact h0
  · exact h1
  · exact hreg 2 (by norm_num) (by norm_num)
  · exact hreg 3 (by norm_num) (by norm_num)
  · exact hreg 4 (by norm_num) (by norm_num)
  · exact hreg 5 (by norm_num) (by norm_num)
  · exact hreg 6 (by norm_num) (by norm_num)
  · exact hreg 7 (by norm_num) (by norm_num)
  · exact hreg 8 (by norm_num) (by norm_num)
  · exact hreg 9 (by norm_num) (by norm_num)
  · exact hreg 10 (by norm_num) (by norm_num)
  · exact hreg 11 (by norm_num) (by norm_num)
  · exact hreg 12 (by norm_num) (by norm_num)
  · exact hreg 13 (by norm_num) (by norm_num)
  · exact hreg 14 (by norm_num) (by norm_num)
  · exact hreg 15 (by norm_num) (by norm_num)
  · exact hreg 16 (by norm_num) (by norm_num)
  · exact hreg 17 (by norm_num) (by norm_num)
  · exact hreg 18 (by norm_num) (by norm_num)
  · exact hreg 19 (by norm_num) (by norm_num)
  · exact hreg 20 (by norm_num) (by norm_num)
  · exact hreg 21 (by norm_num) (by norm_num)
  · exact hreg 22 (by norm_num) (by norm_num)
  · exact hreg 23 (by norm_num) (by norm_num)
  · exact hreg 24 (by norm_num) (by norm_num)
  · exact hreg 25 (by norm_num) (by norm_num)
  · exact hreg 26 (by norm_num) (by norm_num)
  · exact hreg 27 (by norm_num) (by norm_num)
  · exact hreg 28 (by norm_num) (by norm_num)
  · exact hreg 29 (by norm_num) (by norm_num)
  · exact hreg 30 (by norm_num) (by norm_num)
  · exact hreg 31 (by norm_num) (by norm_num)
  · exact hreg 32 (by norm_num) (by norm_num)
  · exact hreg 33 (by norm_num) (by norm_num)
  · exact hreg 34 (by norm_num) (by norm_num)
  · exact hreg 35 (by norm_num) (by norm_num)
  · exact hreg 36 (by norm_num) (by norm_num)
  · exact hreg 37 (by norm_num) (by norm_num)
  · exact hreg 38 (by norm_num) (by norm_num)
  · exact hreg 39 (by norm_num) (by norm_num)
  · exact hreg 40 (by norm_num) (by norm_num)
  · exact hreg 41 (by norm_num) (by norm_num)
  · exact hreg 42 (by norm_num) (by norm_num)
  · exact hreg 43 (by norm_num) (by norm_num)
  · exact hreg 44 (by norm_num) (by norm_num)
  · exact hreg 45 (by norm_num) (by norm_num)
  · exact hreg 46 (by norm_num) (by norm_num)
  · exact hreg 47 (by norm_num) (by norm_num)
  · exact hreg 48 (by norm_num) (by norm_num)
  · exact hreg 49 (by norm_num) (by norm_num)
  · exact hreg 50 (by norm_num) (by norm_num)
  · exact hreg 51 (by norm_num) (by norm_num)
  · exact hreg 52 (by norm_num) (by norm_num)
  · exact hreg 53 (by norm_num) (by norm_num)
  · exact hreg 54 (by norm_num) (by norm_num)
  · exact hreg 55 (by norm_num) (by norm_num)
  · exact hreg 56 (by norm_num) (by norm_num)
  · exact hreg 57 (by norm_num) (by norm_num)
  · exact hreg 58 (by norm_num) (by norm_num)
  · exact hreg 59 (by norm_num) (by norm_num)
  · exact hreg 60 (by norm_num) (by norm_num)
  · exact hreg 61 (by norm_num) (by norm_num)
  · exact h62
  · exact xstate_step_63 σ

/-- **The circuit's 64 rounds are the spec's `rounds`.** -/
theorem xstate64_eq_rounds (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ)
    (hbits : ∀ j : ℤ, 0 ≤ j → j < 62 →
      (∀ i < 32, IsBit (σ (eBaseOf j + i))) ∧ (∀ i < 32, IsBit (σ (aBaseOf j + i))))
    (h0 : xstate σ 1 = Xark.Sha256Spec.round (xstate σ 0) (Xark.Sha256Spec.K 0) (xWround σ 0))
    (h1 : xstate σ 2 = Xark.Sha256Spec.round (xstate σ 1) (Xark.Sha256Spec.K 1) (xWround σ 1))
    (h62 : xstate σ 63
      = Xark.Sha256Spec.round (xstate σ 62) (Xark.Sha256Spec.K 62) (xWround σ 62)) :
    xstate σ 64 = Xark.Sha256Spec.rounds
      (Xark.Sha256Spec.schedule (Xark.Sha256Spec.blockVals
        (Xark.Sha256Spec.padBlock (Xark.Sha256Spec.bytesBits (xmsg σ))
          (xmsg_bits_length σ))))
      (Xark.Sha256Spec.initState Xark.Sha256Spec.H0) := by
  have hstep : ∀ r < 64, xstate σ (r + 1)
      = Xark.Sha256Spec.round (xstate σ r) (Xark.Sha256Spec.K r) (xWround σ r) :=
    fun r hr => xstate_step r hr σ h hbits h0 h1 h62
  rw [xstate_fold (xstate σ) Xark.Sha256Spec.K (xWround σ) 64 hstep, xstate_zero,
    xWround_eq_schedVal σ h]
  rfl

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
