/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Sha256Proof.Chain2
import Formal.Circuits.Rsa2048Sha256Proof.XVerify

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- the lakefile builds with `relaxedAutoImplicit = false`; keep this file's checks as strict
set_option autoImplicit false

/-!
# The digest: the circuit's eight output words are the specification's

`Chain2.xstate64_eq_rounds_uncond` proves the circuit's sixty-four rounds are
`Xark.Sha256Spec.rounds`, and `Special.digest_sem` proves each feed-forward `reduce`
outputs `H0[w] + v mod 2³²` for the state word `v` its plug carries. This file joins the
two: the eight digest words the circuit writes are `compressVal`'s lanes
(`xdigestWord_eq`), so each of the 256 digest bits the terminal `grouped_columns` call
reads is the corresponding bit of `sha256 (bytesBits (xmsg σ))` (`x_digest_bit`).

* `xdigestWord` is the value of digest word `w`, the weighted sum of its 32 variables.
* `xdigestWord_eq` composes `digest_sem` with the round semantics: lane `w`'s `v` is the
  state word `Xark.Sha256Spec.rounds` ends with (`xstate64_a`, `xstate64_e` and the six
  `aSrc`/`eSrc` lanes), and `compressVal`'s lane is `add32n (H0[w]) (that word)`.
* `x_digest_bit` reads bit `j % 32` of word `7 - j/32` with
  `Xark.Sha256Spec.testBit_sum_range_word`; `x_end_to_end` replaces the 256 bit values in
  `XVerify.x_chain_congruence_em` by the specification's digest.
* `x_kat` instantiates the message with the RSA-2048 test vector and `sha256_kat`.

The only side conditions are the circuit's satisfaction and, for the KAT, that the 53
input bytes are the test message's.
-/

namespace Xark.Circuits.Rsa2048Sha256Proof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Templates.Add32 (IsBit)

-- `Src.val` is a 32-term `Finset` sum; keep it opaque to unification, as in `Chain.lean`.
attribute [local irreducible] Src.val

/-! ## Digest word `w`'s value -/

/-- The value of digest word `w`: `Σᵢ 2ⁱ · σ(xDigestBase w + i)`, the sum the
feed-forward's `reduce` writes to its 32 output bits. -/
def xdigestWord (σ : ℕ → F) (w : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 32, (σ (xDigestBase w + i)).val * 2 ^ i

/-- `xdigestWord` is the value of the variable word at `xDigestBase w` (`Src.val`). -/
theorem xdigestWord_src (σ : ℕ → F) (w : ℕ) :
    xdigestWord σ w = Src.val (.var (xDigestBase w)) σ := by
  rw [xdigestWord, spSrc_val_var]
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

/-! ## `compressVal`'s lanes

`Xark.Sha256Spec.compressVal hv ws` is `let st := rounds (schedule ws) (initState hv);
[add32n (hv.getD 0 0) st.a, …]`. The projection `st.a` is not one the kernel reduces
cheaply on symbolic `ws` (the schedule is a fold), so the lanes are stated as a list
`stateLanes` whose head is the state record's field — the equality `compressVal hv ws =
stateLanes hv (rounds …)` is then `rfl` by comparing the two list literals. -/

/-- The state word `w` of a `Xark.Sha256Spec.State`: `a`, `b`, … `h` in that order. -/
def stateWord (st : Xark.Sha256Spec.State) (w : ℕ) : ℕ :=
  [st.a, st.b, st.c, st.d, st.e, st.f, st.g, st.h].getD w 0

/-- The eight feed-forward lanes of `Xark.Sha256Spec.compressVal`. -/
def stateLanes (hv : List ℕ) (st : Xark.Sha256Spec.State) : List ℕ :=
  [Xark.Sha256Spec.add32n (hv.getD 0 0) st.a,
   Xark.Sha256Spec.add32n (hv.getD 1 0) st.b,
   Xark.Sha256Spec.add32n (hv.getD 2 0) st.c,
   Xark.Sha256Spec.add32n (hv.getD 3 0) st.d,
   Xark.Sha256Spec.add32n (hv.getD 4 0) st.e,
   Xark.Sha256Spec.add32n (hv.getD 5 0) st.f,
   Xark.Sha256Spec.add32n (hv.getD 6 0) st.g,
   Xark.Sha256Spec.add32n (hv.getD 7 0) st.h]

/-- `compressVal` is its eight feed-forward lanes. -/
theorem compressVal_eq_lanes (hv ws : List ℕ) :
    Xark.Sha256Spec.compressVal hv ws
      = stateLanes hv (Xark.Sha256Spec.rounds (Xark.Sha256Spec.schedule ws)
          (Xark.Sha256Spec.initState hv)) := rfl

/-- Lane `w` of the eight feed-forward adds is `add32n (hv[w]) (state word w)`. -/
theorem stateLanes_getD (hv : List ℕ) (st : Xark.Sha256Spec.State) (w : ℕ) (hw : w < 8) :
    (stateLanes hv st).getD w 0
      = Xark.Sha256Spec.add32n (hv.getD w 0) (stateWord st w) := by
  interval_cases w <;> rfl

/-- The IV word `w` is `H0`'s entry `w`. -/
theorem ivWord_eq_getD (w : ℕ) : ivWord w = Xark.Sha256Spec.H0.getD w 0 := rfl

/-! ## Round 63's `T1` in the feed-forward's form

`Chain.xT1` is round 63's `T1` as `Xark.Sha256Spec.round` names it (its `W[63]` addend
reduced, `K[63]` inside the sum); `Special2.spT1Val` is the same sum as the feed-forward's
term list carries it (`K[63]` in the plug's constant, `W[63]` unreduced). They differ only
in that last reduction and in the order of the additions, which `xT1_eq_form` and
`spT1Val_eq_form` pin against the common form `T1P + T1W`. -/

/-- Round 63's `T1` without its `W[63]` addend, with `K[63]` included. -/
def T1P (σ : ℕ → F) : ℕ :=
  Src.val (.var (eBaseOf 59)) σ
    + Xark.Sha256Spec.bigSigma1Val (Src.val (.var (eBaseOf 62)) σ)
    + Xark.Sha256Spec.chVal (Src.val (.var (eBaseOf 62)) σ) (Src.val (.var (eBaseOf 61)) σ)
        (Src.val (.var (eBaseOf 60)) σ) + Xark.Sha256Spec.K 63

/-- Round 63's `W[63]`, unreduced: `σ₁(W[61]) + W[56] + σ₀(W[48]) + W[47]`. -/
def T1W (σ : ℕ → F) : ℕ :=
  Xark.Sha256Spec.sigma1Val (xW σ 61) + xW σ 56
    + Xark.Sha256Spec.sigma0Val (xW σ 48) + xW σ 47

/-- The feed-forward's `T1` is `T1P + T1W`. -/
theorem spT1Val_eq_form (σ : ℕ → F) : spT1Val σ = T1P σ + T1W σ := by
  rw [spT1Val, spT1Raw, spW63Val, spE62Base, T1P, T1W]
  ring

/-- `Chain.xT1` is `T1P` plus the *reduced* `W[63]`. -/
theorem xT1_eq_form (σ : ℕ → F) : xT1 σ = T1P σ + T1W σ % 2 ^ 32 := by
  rw [T1P, T1W, xT1, xW63raw,
    eSrc_of_nonneg (k := (59 : ℤ)) (by norm_num),
    eSrc_of_nonneg (k := (62 : ℤ)) (by norm_num),
    eSrc_of_nonneg (k := (61 : ℤ)) (by norm_num),
    eSrc_of_nonneg (k := (60 : ℤ)) (by norm_num)]

/-- `T1`'s two forms agree mod `2³²`: the only difference is reducing `W[63]`. -/
theorem spT1Val_mod (σ : ℕ → F) : spT1Val σ % 2 ^ 32 = xT1 σ % 2 ^ 32 := by
  rw [spT1Val_eq_form, xT1_eq_form]
  exact add_mod_mod_right _ _

/-- Round 63's `T2` in the term list's form is `Chain.xT2`. -/
theorem spT2Val_eq_xT2 (σ : ℕ → F) : spT2Val σ = xT2 σ := by
  rw [spT2Val, xT2, aSrc_62,
    aSrc_of_nonneg (k := (61 : ℤ)) (by norm_num),
    aSrc_of_nonneg (k := (60 : ℤ)) (by norm_num)]

/-! ## The two fused lanes' arithmetic

Lanes 0 and 4 carry round 63's raw `T1`; the state's `a`/`e` lanes carry it reduced. Since
the feed-forward adds `H0[w]` and reduces the whole sum, the two agree. -/

/-- Sums congruent mod `2³²` stay congruent after adding the same wrap-around. -/
theorem mod_congr_add (a b x y : ℕ) (ha : a % 2 ^ 32 = x % 2 ^ 32)
    (hb : b % 2 ^ 32 = y % 2 ^ 32) : (a + b) % 2 ^ 32 = (x + y) % 2 ^ 32 := by
  rw [Nat.add_mod, ha, hb]
  exact (Nat.add_mod x y (2 ^ 32)).symm

/-- `add32n` only sees `2³²`-residues. -/
theorem add32n_congr (a x y : ℕ) (h : x % 2 ^ 32 = y % 2 ^ 32) :
    Xark.Sha256Spec.add32n a x = Xark.Sha256Spec.add32n a y := by
  simp only [Xark.Sha256Spec.add32n]
  rw [Nat.add_mod a x, Nat.add_mod a y, h]

/-- Feed-forward lane 0: `H0[0] + (T1 + T2)` is `H0[0] + a'₆₃`, the state's `a` lane. -/
theorem lane0_alg (σ : ℕ → F) :
    Xark.Sha256Spec.add32n (ivWord 0) (spT1Val σ + spT2Val σ)
      = Xark.Sha256Spec.add32n (Xark.Sha256Spec.H0.getD 0 0) ((xT1 σ + xT2 σ) % 2 ^ 32) := by
  have h : (spT1Val σ + spT2Val σ) % 2 ^ 32 = ((xT1 σ + xT2 σ) % 2 ^ 32) % 2 ^ 32 :=
    (mod_congr_add (spT1Val σ) (spT2Val σ) (xT1 σ) (xT2 σ) (spT1Val_mod σ)
      (by rw [spT2Val_eq_xT2])).trans (by rw [Nat.mod_mod])
  exact add32n_congr (ivWord 0) _ _ h

/-- Feed-forward lane 4: `H0[4] + (d + T1)` is `H0[4] + e'₆₃`, the state's `e` lane. -/
theorem lane4_alg (σ : ℕ → F) (D : ℕ) :
    Xark.Sha256Spec.add32n (ivWord 4) (D + spT1Val σ)
      = Xark.Sha256Spec.add32n (Xark.Sha256Spec.H0.getD 4 0) ((D + xT1 σ) % 2 ^ 32) := by
  have h : (D + spT1Val σ) % 2 ^ 32 = ((D + xT1 σ) % 2 ^ 32) % 2 ^ 32 :=
    (mod_congr_add D (spT1Val σ) D (xT1 σ) rfl (spT1Val_mod σ)).trans (by rw [Nat.mod_mod])
  exact add32n_congr (ivWord 4) _ _ h

/-- Lanes 1, 2, 3, 5, 6, 7: the plug's word is the state's word, so the two sides are the
same `add32n`. -/
theorem lane_word_alg (σ : ℕ → F) (w b : ℕ) :
    Xark.Sha256Spec.add32n (ivWord w) (Src.val (.var b) σ)
      = Xark.Sha256Spec.add32n (Xark.Sha256Spec.H0.getD w 0) (Src.val (.var b) σ) := rfl

/-- A feed-forward plug that carries one state word: lane `w`'s plug value is
`H0[w] + (the word at base b)`. -/
theorem spFinPlug_state_eval (σ : ℕ → F) (w b : ℕ)
    (hterms : spFinTerms w = spBitTerms b 1) (hconst : spFinConst w = ivWord w) :
    (ZLC.toF (spFinPlug w)).eval σ = ((ivWord w + Src.val (.var b) σ : ℕ) : F) := by
  rw [spFinPlug, spPlug_eval, spTermsVal_normTerms, hterms, hconst, spVar_terms_cast,
    Nat.cast_add]

/-! ## The state after round 63 is the eight words the feed-forward reads -/

/-- After round 63 the state is round 63's eight working words (`Chain.xstate_of_ge64`),
so its lane `w` is the word lane `w`'s feed-forward plug carries. -/
theorem state_lane0 (σ : ℕ → F) : stateWord (xstate σ 64) 0 = (xT1 σ + xT2 σ) % 2 ^ 32 := by
  simp only [xstate_of_ge64 σ (le_refl 64), stateWord, List.getD_cons_zero]

theorem state_lane1 (σ : ℕ → F) : stateWord (xstate σ 64) 1 = Src.val (aSrc 62) σ := by
  simp only [xstate_of_ge64 σ (le_refl 64), stateWord, List.getD_cons_zero,
    List.getD_cons_succ]

theorem state_lane2 (σ : ℕ → F) : stateWord (xstate σ 64) 2 = Src.val (aSrc 61) σ := by
  simp only [xstate_of_ge64 σ (le_refl 64), stateWord, List.getD_cons_zero,
    List.getD_cons_succ]

theorem state_lane3 (σ : ℕ → F) : stateWord (xstate σ 64) 3 = Src.val (aSrc 60) σ := by
  simp only [xstate_of_ge64 σ (le_refl 64), stateWord, List.getD_cons_zero,
    List.getD_cons_succ]

theorem state_lane4 (σ : ℕ → F) :
    stateWord (xstate σ 64) 4 = (Src.val (aSrc 59) σ + xT1 σ) % 2 ^ 32 := by
  simp only [xstate_of_ge64 σ (le_refl 64), stateWord, List.getD_cons_zero,
    List.getD_cons_succ]

theorem state_lane5 (σ : ℕ → F) : stateWord (xstate σ 64) 5 = Src.val (eSrc 62) σ := by
  simp only [xstate_of_ge64 σ (le_refl 64), stateWord, List.getD_cons_zero,
    List.getD_cons_succ]

theorem state_lane6 (σ : ℕ → F) : stateWord (xstate σ 64) 6 = Src.val (eSrc 61) σ := by
  simp only [xstate_of_ge64 σ (le_refl 64), stateWord, List.getD_cons_zero,
    List.getD_cons_succ]

theorem state_lane7 (σ : ℕ → F) : stateWord (xstate σ 64) 7 = Src.val (eSrc 60) σ := by
  simp only [xstate_of_ge64 σ (le_refl 64), stateWord, List.getD_cons_zero,
    List.getD_cons_succ]

/-! ## The digest words are `sha256`'s lanes -/

/-- **The circuit's digest word `w` is the specification's digest word `w`.** Each of the
eight feed-forward lanes is `H0[w] + v mod 2³²` (`Special.digest_sem`) for the state word
`v` its plug carries, and `Chain2.xstate64_eq_rounds_uncond` identifies that state with
`Xark.Sha256Spec.rounds`'s, so lane `w` is `compressVal`'s. -/
theorem xdigestWord_eq (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) (w : ℕ) (hw : w < 8) :
    xdigestWord σ w
      = (Xark.Sha256Spec.sha256 (Xark.Sha256Spec.bytesBits (xmsg σ))
          (xmsg_bits_length σ)).getD w 0 := by
  -- the words an earlier round wrote: rounds 58..61 and round 62's two outputs
  have hbits := xbits_all σ h
  have hb61 := hbits (61 : ℤ) (by norm_num) (by norm_num)
  have hb60 := hbits (60 : ℤ) (by norm_num) (by norm_num)
  have hb59 := hbits (59 : ℤ) (by norm_num) (by norm_num)
  have hb58 := hbits (58 : ℤ) (by norm_num) (by norm_num)
  -- round 63's raw `W[63]`
  have hraw : Sat wrawSegs σ := sat_of_window wraw_eq h
  have hW63 : spTermsVal spW63RawTerms σ = ((spW63Val σ : ℕ) : F) :=
    w63Raw_sem σ hraw (xwbit_isBit 61 (by norm_num) σ h) (xwbit_isBit 48 (by norm_num) σ h)
      (xwbit_isBit 56 (by norm_num) σ h) (xwbit_isBit 47 (by norm_num) σ h)
  have hW63lt : spW63Val σ < 2 ^ 34 :=
    spW63Val_lt σ (xW_lt 56 (by norm_num) σ h) (xW_lt 47 (by norm_num) σ h)
  -- round 62's two outputs, `e'₆₂` and `a'₆₂`
  have hW62 : spTermsVal spW62RawTerms σ = ((xW62raw σ : ℕ) : F) := by
    simpa only [spW62Val, xW62raw] using
      w62Raw_sem σ hraw (xwbit_isBit 60 (by norm_num) σ h) (xwbit_isBit 47 (by norm_num) σ h)
        (xwbit_isBit 55 (by norm_num) σ h) (xwbit_isBit 46 (by norm_num) σ h)
  have hW62lt : xW62raw σ < 2 ^ 34 := by
    simpa only [spW62Val, xW62raw] using
      spW62Val_lt σ (xW_lt 55 (by norm_num) σ h) (xW_lt 46 (by norm_num) σ h)
  obtain ⟨-, -, hE62, hA62⟩ :=
    round62_sem (xW62raw σ) σ (sat_of_window round62_eq h)
      hb61.1 hb60.1 hb59.1 hb58.1 hb61.2 hb60.2 hb59.2 hb58.2 hW62 hW62lt
  -- round 63's two fused plug values and their bounds
  obtain ⟨-, -, hfin0, hfin4, -, -, hb0, hb4⟩ :=
    round63_sem σ (sat_of_window round63_eq h) hE62 hb61.1 hb60.1 hb59.1 hA62 hb61.2 hb60.2
      hb59.2 hW63 hW63lt
  have hfin : Sat finSegs σ := sat_of_window fin_eq h
  -- the eight lanes, one `digest_sem` each
  have h0 : Src.val (.var (xDigestBase 0)) σ
      = Xark.Sha256Spec.add32n (ivWord 0) (spT1Val σ + spT2Val σ) :=
    digest_sem 0 (by norm_num) σ (spT1Val σ + spT2Val σ) hfin hfin0 hb0
  have h1 : Src.val (.var (xDigestBase 1)) σ
      = Xark.Sha256Spec.add32n (ivWord 1) (Src.val (.var spA62Base) σ) :=
    digest_sem 1 (by norm_num) σ (Src.val (.var spA62Base) σ) hfin
      (spFinPlug_state_eval σ 1 spA62Base (by decide) (by decide)) (by
        have h1' : Src.val (.var spA62Base) σ < 2 ^ 32 :=
          spSrc_val_lt _ σ (fun i hi => by simpa only [Src.bit] using hA62 i hi)
        have h2' := ivWord_lt 1 (by norm_num)
        have hr : (2 : ℕ) ^ 33 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
        omega)
  have h2 : Src.val (.var (xDigestBase 2)) σ
      = Xark.Sha256Spec.add32n (ivWord 2) (Src.val (.var (aBaseOf 61)) σ) :=
    digest_sem 2 (by norm_num) σ (Src.val (.var (aBaseOf 61)) σ) hfin
      (spFinPlug_state_eval σ 2 (aBaseOf 61) (by decide) (by decide)) (by
        have h1' : Src.val (.var (aBaseOf 61)) σ < 2 ^ 32 :=
          spSrc_val_lt _ σ (fun i hi => by simpa only [Src.bit] using hb61.2 i hi)
        have h2' := ivWord_lt 2 (by norm_num)
        have hr : (2 : ℕ) ^ 33 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
        omega)
  have h3 : Src.val (.var (xDigestBase 3)) σ
      = Xark.Sha256Spec.add32n (ivWord 3) (Src.val (.var (aBaseOf 60)) σ) :=
    digest_sem 3 (by norm_num) σ (Src.val (.var (aBaseOf 60)) σ) hfin
      (spFinPlug_state_eval σ 3 (aBaseOf 60) (by decide) (by decide)) (by
        have h1' : Src.val (.var (aBaseOf 60)) σ < 2 ^ 32 :=
          spSrc_val_lt _ σ (fun i hi => by simpa only [Src.bit] using hb60.2 i hi)
        have h2' := ivWord_lt 3 (by norm_num)
        have hr : (2 : ℕ) ^ 33 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
        omega)
  have h4 : Src.val (.var (xDigestBase 4)) σ
      = Xark.Sha256Spec.add32n (ivWord 4) (Src.val (.var (aBaseOf 59)) σ + spT1Val σ) :=
    digest_sem 4 (by norm_num) σ (Src.val (.var (aBaseOf 59)) σ + spT1Val σ) hfin hfin4 hb4
  have h5 : Src.val (.var (xDigestBase 5)) σ
      = Xark.Sha256Spec.add32n (ivWord 5) (Src.val (.var spE62Base) σ) :=
    digest_sem 5 (by norm_num) σ (Src.val (.var spE62Base) σ) hfin
      (spFinPlug_state_eval σ 5 spE62Base (by decide) (by decide)) (by
        have h1' : Src.val (.var spE62Base) σ < 2 ^ 32 :=
          spSrc_val_lt _ σ (fun i hi => by simpa only [Src.bit] using hE62 i hi)
        have h2' := ivWord_lt 5 (by norm_num)
        have hr : (2 : ℕ) ^ 33 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
        omega)
  have h6 : Src.val (.var (xDigestBase 6)) σ
      = Xark.Sha256Spec.add32n (ivWord 6) (Src.val (.var (eBaseOf 61)) σ) :=
    digest_sem 6 (by norm_num) σ (Src.val (.var (eBaseOf 61)) σ) hfin
      (spFinPlug_state_eval σ 6 (eBaseOf 61) (by decide) (by decide)) (by
        have h1' : Src.val (.var (eBaseOf 61)) σ < 2 ^ 32 :=
          spSrc_val_lt _ σ (fun i hi => by simpa only [Src.bit] using hb61.1 i hi)
        have h2' := ivWord_lt 6 (by norm_num)
        have hr : (2 : ℕ) ^ 33 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
        omega)
  have h7 : Src.val (.var (xDigestBase 7)) σ
      = Xark.Sha256Spec.add32n (ivWord 7) (Src.val (.var (eBaseOf 60)) σ) :=
    digest_sem 7 (by norm_num) σ (Src.val (.var (eBaseOf 60)) σ) hfin
      (spFinPlug_state_eval σ 7 (eBaseOf 60) (by decide) (by decide)) (by
        have h1' : Src.val (.var (eBaseOf 60)) σ < 2 ^ 32 :=
          spSrc_val_lt _ σ (fun i hi => by simpa only [Src.bit] using hb60.1 i hi)
        have h2' := ivWord_lt 7 (by norm_num)
        have hr : (2 : ℕ) ^ 33 < Xark.r := Xark.Templates.ToBits.two_pow_lt_r' (by norm_num)
        omega)
  -- the specification's lane `w` is `compressVal`'s lane `w`
  have hstate := xstate64_eq_rounds_uncond σ h
  have hrhs : ∀ (w : ℕ), w < 8 →
      (Xark.Sha256Spec.sha256 (Xark.Sha256Spec.bytesBits (xmsg σ))
          (xmsg_bits_length σ)).getD w 0
        = Xark.Sha256Spec.add32n (Xark.Sha256Spec.H0.getD w 0)
            (stateWord (xstate σ 64) w) := by
    intro w hw
    rw [Xark.Sha256Spec.sha256, compressVal_eq_lanes, stateLanes_getD _ _ w hw, ← hstate]
  rw [xdigestWord_src, hrhs w hw]
  interval_cases w
  · rw [h0, state_lane0, lane0_alg]
  · rw [h1, state_lane1, aSrc_62, lane_word_alg]
  · rw [h2, state_lane2, aSrc_of_nonneg (k := (61 : ℤ)) (by norm_num), lane_word_alg]
  · rw [h3, state_lane3, aSrc_of_nonneg (k := (60 : ℤ)) (by norm_num), lane_word_alg]
  · rw [h4, state_lane4, aSrc_of_nonneg (k := (59 : ℤ)) (by norm_num), lane4_alg]
  · rw [h5, state_lane5, eSrc_62, lane_word_alg]
  · rw [h6, state_lane6, eSrc_of_nonneg (k := (61 : ℤ)) (by norm_num), lane_word_alg]
  · rw [h7, state_lane7, eSrc_of_nonneg (k := (60 : ℤ)) (by norm_num), lane_word_alg]

/-! ## The digest bits -/

/-- **`xDigestBit` is the bit it names**: `xDigestBit (32(7−w) + i) = xDigestBase w + i` —
the bit index that lands in word `w` (`7 - j/32 = w` means `j = 32(7−w) + j%32`). -/
theorem xDigestBit_eq (w i : ℕ) (hw : w < 8) (hi : i < 32) :
    xDigestBit (32 * (7 - w) + i) = xDigestBase w + i := by
  rw [xDigestBit, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hi, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi, show 7 - (7 - w) = w from by omega]

/-- The 32 variables of digest word `w` are bits. -/
theorem xDigestBase_isBit (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) (w : ℕ) (hw : w < 8) :
    ∀ i < 32, IsBit (σ (xDigestBase w + i)) := by
  intro i hi
  rw [← xDigestBit_eq w i hw hi]
  exact xDigestBit_isBit σ h (by omega)

/-- **Digest bit `j` is bit `j % 32` of the specification's digest word `7 - j/32`.** The
word's value is the `2ⁱ`-weighted sum of its 32 bit variables
(`Xark.Sha256Spec.testBit_sum_range_word`), and each variable is already known to be `0`
or `1` (`Em.xDigestBit_isBit`). -/
theorem x_digest_bit (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) (j : ℕ) (hj : j < 256) :
    (σ (xDigestBit j)).val
      = (if (Xark.Sha256Spec.sha256 (Xark.Sha256Spec.bytesBits (xmsg σ))
              (xmsg_bits_length σ)).getD (7 - j / 32) 0
            |>.testBit (j % 32) then 1 else 0) := by
  have hbit := xDigestBit_isBit σ h hj
  have hw : 7 - j / 32 < 8 := by omega
  have hje : j % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hconf : ∀ i < 32, (σ (xDigestBase (7 - j / 32) + i)).val ≤ 1 := fun i hi =>
    Xark.Templates.Add32.isBit_val (xDigestBase_isBit σ h (7 - j / 32) hw i hi)
  have hiff := Xark.Sha256Spec.testBit_sum_range_word
    (fun i => (σ (xDigestBase (7 - j / 32) + i)).val) 32 hconf (j % 32) hje
  have hword : (∑ i ∈ Finset.range 32, (σ (xDigestBase (7 - j / 32) + i)).val * 2 ^ i)
      = (Xark.Sha256Spec.sha256 (Xark.Sha256Spec.bytesBits (xmsg σ))
          (xmsg_bits_length σ)).getD (7 - j / 32) 0 :=
    xdigestWord_eq σ h (7 - j / 32) hw
  rw [hword] at hiff
  rw [Xark.Templates.Add32.bit_eq_testBit hbit hiff]
  split_ifs <;> simp [spOne_val]

/-! ## The end-to-end statement -/

/-- **The circuit's encoded message is the specification's PKCS#1 v1.5 encoding**:
`EM_PREFIX` plus the 256 bits of `sha256 (bytesBits (xmsg σ))` is `sig^65537 mod n`. This is
`XVerify.x_chain_congruence_em` with each digest bit's value replaced by
`x_digest_bit`. -/
theorem x_end_to_end (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Xark.Rsa.Em.EM_PREFIX
        + ∑ j ∈ Finset.range 256,
            (if (Xark.Sha256Spec.sha256 (Xark.Sha256Spec.bytesBits (xmsg σ))
                   (xmsg_bits_length σ)).getD (7 - j / 32) 0 |>.testBit (j % 32)
              then (1 : ℤ) else 0)
            * 2 ^ j
      ≡ xSig σ ^ (2 ^ 16 + 1) [ZMOD xChainN σ] := by
  have hbase := x_chain_congruence_em σ h
  have hsum : (∑ j ∈ Finset.range 256, ((σ (xDigestBit j)).val : ℤ) * 2 ^ j)
      = ∑ j ∈ Finset.range 256,
          (if (Xark.Sha256Spec.sha256 (Xark.Sha256Spec.bytesBits (xmsg σ))
                 (xmsg_bits_length σ)).getD (7 - j / 32) 0 |>.testBit (j % 32)
            then (1 : ℤ) else 0)
          * 2 ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [x_digest_bit σ h j (Finset.mem_range.mp hj)]
    split_ifs <;> norm_num
  rw [hsum] at hbase
  exact hbase

/-! ## The known-answer test -/

/-- `sha256` only sees the message's bits (the length proof is a proof). -/
theorem sha256_congr (m m' : List Bool) (h : m = m') (hlen : m.length = 424)
    (hlen' : m'.length = 424) :
    Xark.Sha256Spec.sha256 m hlen = Xark.Sha256Spec.sha256 m' hlen' := by
  cases h
  rfl

/-- The message is the test vector's when its 53 input bytes are. -/
theorem xmsg_kat (σ : ℕ → F)
    (hmsg : ∀ q < 53, (σ q).val = Xark.Sha256Spec.katBytes.getD q 0) :
    xmsg σ = Xark.Sha256Spec.katBytes := by
  rw [xmsg]
  have h : (List.range 53).map (fun q => (σ q).val)
      = (List.range 53).map (fun q => Xark.Sha256Spec.katBytes.getD q 0) :=
    List.map_congr_left fun q hq => hmsg q (List.mem_range.mp hq)
  rw [h]
  decide

/-- The digest word values of the RSA-2048 test vector:
`0x715976a6 … 0x41c96baa`, i.e. `sha256_kat`'s list. -/
def xKatDigest : List ℕ :=
  [1901688486, 2231910219, 3819310738, 1872638373, 3060901027, 2310328176, 2600160268,
   1103719338]

/-- **The KAT at the word level.** With the test vector as the message, the circuit's
digest word `w` is `xKatDigest[w]`. -/
theorem x_kat_word (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ)
    (hmsg : ∀ q < 53, (σ q).val = Xark.Sha256Spec.katBytes.getD q 0) :
    ∀ w < 8, xdigestWord σ w = xKatDigest.getD w 0 := by
  intro w hw
  rw [xdigestWord_eq σ h w hw,
    sha256_congr (Xark.Sha256Spec.bytesBits (xmsg σ)) Xark.Sha256Spec.katMsg
      (by rw [xmsg_kat σ hmsg]; rfl) (xmsg_bits_length σ) Xark.Sha256Spec.katMsg_length,
    Xark.Sha256Spec.sha256_kat, xKatDigest]

/-- **The KAT**: with the test vector's 53 bytes as the message, the circuit's eight digest
words are `0x715976a6, 0x85083f4b, 0xe3a60e92, 0x6f9e31a5, 0xb671a4a3, 0x89b4cf70,
0x9afb4c0c, 0x41c96baa` — the digest `sha256_kat` pins. -/
theorem x_kat (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ)
    (hmsg : ∀ q < 53, (σ q).val = Xark.Sha256Spec.katBytes.getD q 0) :
    [xdigestWord σ 0, xdigestWord σ 1, xdigestWord σ 2, xdigestWord σ 3, xdigestWord σ 4,
      xdigestWord σ 5, xdigestWord σ 6, xdigestWord σ 7]
      = [1901688486, 2231910219, 3819310738, 1872638373, 3060901027, 2310328176, 2600160268,
         1103719338] := by
  have hw := x_kat_word σ h hmsg
  rw [hw 0 (by norm_num), hw 1 (by norm_num), hw 2 (by norm_num), hw 3 (by norm_num),
    hw 4 (by norm_num), hw 5 (by norm_num), hw 6 (by norm_num), hw 7 (by norm_num), xKatDigest]
  rfl

end Xark.Circuits.Rsa2048Sha256Proof
