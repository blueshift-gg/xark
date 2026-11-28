/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Sha256Proof.Tau

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The RSA-tail transport: `Rsa2048Words`'s statement for `Rsa2048Sha256`

`Rsa2048Words.circuit` (89 segments) is the whole-number 17×121 RSA verifier whose
end-to-end statement `w_verify_wide` is proved in `WordsEm.lean`. `Rsa2048Sha256.circuit`
(11,254 segments) is the same verifier with the digest computed by SHA-256; its RSA tail
is the words tail under a piecewise variable relabelling. This file proves that any
satisfying assignment of the new circuit induces one of the words circuit, so
`w_verify_wide` instantiates for it.

The relabelling `rho` is the measured one: words variables `v ≤ 8261` are the two input
readers (`+53`); `8518 ≤ v ≤ 16745` are the readers' `range_check_limbs` witnesses
(`+32296`); `v ≥ 16746` are the converted limbs, the q/r witnesses and the chain
(`+32552`). The words digest region — bytes `8262 + b` and their `to_bits` witnesses
`8294 + 7b + s` — has no counterpart in the new circuit, where a digest bit is a single
variable `xDigestBit j` (`Em.lean`), so `rhoF` *fabricates* it: byte `8262 + b` becomes
the weighted sum of digest bits `8(31-b) … 8(31-b)+7`, witness `8294 + 7b + s` the bit
`s+1`. `sigmaW σ = fun v => (rhoF v).eval σ` is then the words assignment, and it satisfies
every words row because the rows are the new rows pulled back along `rhoF`:

* the two readers and the 50 tail calls are variable relabellings (`call_rows_sat`, with
  the per-call facts `decide +kernel` on the small plug lists);
* the 32 `to_bits` calls on the digest bytes are *satisfied* by the fabrication
  (`tobits_seg_at`: the byte is the weighted sum, the witnesses its bits, which are
  `0`/`1` by the new circuit's `require_bool` rows);
* the `convert_wide` glue is a row equality (`decide +kernel`, the 9,913 rows as one goal);
* the 25-row EM glue and the terminal `grouped_columns` call hold by the same pullback:
  `wbit_eval` is the telescoping of the words byte/witness combination through the
  fabricated values, so the words EM limbs are the new circuit's.

`wbit_eval` is the deliverable that closes the gap `Tau.lean` isolated: on `sigmaW σ` the
words bit combination of digest bit `j` denotes the new digest bit `j`, because the byte
is the sum of the bits and the seven `to_bits` witnesses are the high bits.
-/

namespace Xark.Circuits.Rsa2048Sha256Proof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Circuits.Rsa2048 (wbitGLC wbitTerms wbitBase wemCanon wem_eval wseg wcallAt)

/-! ## The piecewise relabelling -/

/-- The relabelling *words → new* on the variables that have a counterpart: `+53` below
the digest region, `+32296` over the `range_check_limbs` witnesses, `+32552` above. The
words digest variables (`8262 … 8517`) have no image (they are fabricated). -/
def rho (v : ℕ) : ℕ :=
  if v ≤ 8261 then v + 53 else if v ≤ 16745 then v + 32296 else v + 32552

/-- Words digest byte `b` = the sum of its eight digest bits, as a combination over the
new circuit's variables. -/
def rhoByte (b : ℕ) : GLC :=
  ⟨0, (List.range 8).map fun tb => (((2 ^ tb : ℕ) : F), xDigestBit (8 * (31 - b) + tb))⟩

/-- Words `to_bits` witness `s` of digest byte `b` = digest bit `s + 1`. -/
def rhoWit (b s : ℕ) : GLC :=
  LC.var (xDigestBit (8 * (31 - b) + s + 1))

/-- **The substitution** `rhoF`: each words variable becomes a combination over the new
circuit's variables. The ordinary variables are `LC.var (rho v)`; the fabricated digest
region becomes the new digest bits. -/
def rhoF (v : ℕ) : GLC :=
  if v ≤ 8261 then LC.var (v + 53)
  else if v ≤ 8293 then rhoByte (v - 8262)
  else if v ≤ 8517 then rhoWit ((v - 8294) / 7) ((v - 8294) % 7)
  else if v ≤ 16745 then LC.var (v + 32296)
  else LC.var (v + 32552)

/-- **The words assignment induced by the new one**: `rho`-pulled-back off the fabricated
digest region, and the fabricated byte/witness values on it. -/
def sigmaW (σ : ℕ → F) : ℕ → F := fun v => (rhoF v).eval σ

/-! ## Reading `sigmaW` off the pieces -/

theorem rhoF_small {v : ℕ} (h : v ≤ 8261) : rhoF v = LC.var (v + 53) := by
  simp only [rhoF, if_pos h]

theorem rhoF_byte {v : ℕ} (h1 : 8262 ≤ v) (h2 : v ≤ 8293) : rhoF v = rhoByte (v - 8262) := by
  rw [rhoF, if_neg (by omega), if_pos h2]

theorem rhoF_wit {v : ℕ} (h1 : 8294 ≤ v) (h2 : v ≤ 8517) :
    rhoF v = rhoWit ((v - 8294) / 7) ((v - 8294) % 7) := by
  rw [rhoF, if_neg (by omega), if_neg (by omega), if_pos h2]

theorem rhoF_mid {v : ℕ} (h1 : 8518 ≤ v) (h2 : v ≤ 16745) : rhoF v = LC.var (v + 32296) := by
  rw [rhoF, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

theorem rhoF_big {v : ℕ} (h : 16746 ≤ v) : rhoF v = LC.var (v + 32552) := by
  rw [rhoF, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem sigmaW_small {σ : ℕ → F} {v : ℕ} (h : v ≤ 8261) : sigmaW σ v = σ (v + 53) := by
  simp only [sigmaW, rhoF_small h, LC.eval_var]

/-- The fabricated digest byte: the sum of its eight new digest-bit variables. -/
theorem sigmaW_byte (σ : ℕ → F) {b : ℕ} (hb : b < 32) :
    sigmaW σ (8262 + b)
      = ∑ tb ∈ Finset.range 8, (2 : F) ^ tb * σ (xDigestBit (8 * (31 - b) + tb)) := by
  have h2 : 8262 + b ≤ 8293 := by omega
  have hidx : ∀ x : ℕ,
      xDigestBit (8 * (31 - (8262 + b - 8262)) + x) = xDigestBit (8 * (31 - b) + x) := by
    intro x
    congr 1
    omega
  rw [sigmaW, rhoF_byte (by omega) h2, rhoByte]
  simp only [LC.eval, List.map_map, Function.comp_def, List.sum_nil, add_zero, zero_add,
    Xark.Templates.Add32.sum_map_range, hidx, Nat.cast_pow, Nat.cast_ofNat]

/-- The fabricated `to_bits` witness: digest bit `s + 1`. -/
theorem sigmaW_wit (σ : ℕ → F) {b s : ℕ} (hb : b < 32) (hs : s < 7) :
    sigmaW σ (8294 + 7 * b + s) = σ (xDigestBit (8 * (31 - b) + s + 1)) := by
  have h1 : 8294 ≤ 8294 + 7 * b + s := by omega
  have h2 : 8294 + 7 * b + s ≤ 8517 := by omega
  rw [sigmaW, rhoF_wit h1 h2]
  have hd : (8294 + 7 * b + s - 8294) / 7 = b := by
    rw [show 8294 + 7 * b + s - 8294 = 7 * b + s by omega, Nat.mul_add_div (by norm_num),
      Nat.div_eq_of_lt hs, Nat.add_zero]
  have hm : (8294 + 7 * b + s - 8294) % 7 = s := by
    rw [show 8294 + 7 * b + s - 8294 = 7 * b + s by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hs]
  rw [hd, hm, rhoWit, LC.eval_var]

/-! ## Linear combinations: constants, variables, and the environment of a call -/

theorem bind_cst (f : ℕ → GLC) : (LC.cst (0 : F)).bind f = LC.cst 0 := by
  simp only [LC.bind, LC.cst, List.map_nil, List.sum_nil, add_zero, List.flatMap_nil]

theorem eval_var_bind_eq {v w : ℕ} (h : rhoF v = LC.var w) (σ : ℕ → F) :
    ((LC.var v).bind rhoF).eval σ = σ w := by
  rw [LC.eval_bind, LC.eval_var, h, LC.eval_var]

/-- A witness variable above the chain's block: the relabelling is `+32552`. -/
theorem wit_ge {b b' : ℕ} (hb : b' = b + 32552) (hb0 : 16746 ≤ b) (σ : ℕ → F) (j : ℕ) :
    ((LC.var (b + j)).bind rhoF).eval σ = ((LC.var (b' + j))).eval σ := by
  rw [eval_var_bind_eq (rhoF_big (by omega)) σ, LC.eval_var, hb]
  congr 1
  omega

/-! ## `LC.bind` on the plug lists -/

theorem toF_cst : ZLC.toF (LC.cst (0 : ℤ)) = LC.cst 0 := by
  simp only [ZLC.toF, LC.cst, Int.cast_zero, List.map_nil]

theorem bind_toF_cst : (ZLC.toF (LC.cst (0 : ℤ))).bind rhoF = LC.cst 0 := by
  rw [toF_cst, bind_cst]

/-- The plug lists' `LC`-level equality gives the pointwise one. -/
theorem plug_bind_getD {lw lx : List ZLC}
    (h : lw.map (fun l => (ZLC.toF l).bind rhoF) = lx.map ZLC.toF) (i : ℕ) :
    (ZLC.toF (lw.getD i (LC.cst 0))).bind rhoF = ZLC.toF (lx.getD i (LC.cst 0)) := by
  induction lw generalizing lx i with
  | nil =>
    have hz : lx = [] := List.map_eq_nil_iff.mp h.symm
    subst hz
    cases i <;> simpa using bind_toF_cst.trans toF_cst.symm
  | cons l ls ih =>
    cases lx with
    | nil => rw [List.map_cons] at h; simp at h
    | cons l' ls' =>
      have h' : (ZLC.toF l).bind rhoF :: ls.map (fun l => (ZLC.toF l).bind rhoF)
          = ZLC.toF l' :: ls'.map ZLC.toF := by simpa only [List.map_cons] using h
      obtain ⟨hhead, htail⟩ := List.cons.inj h'
      cases i with
      | zero => exact hhead
      | succ i => exact ih htail i

theorem plug_val {lw lx : List ZLC}
    (h : lw.map (fun l => (ZLC.toF l).bind rhoF) = lx.map ZLC.toF) (i : ℕ) (σ : ℕ → F) :
    ((ZLC.toF (lw.getD i (LC.cst 0))).bind rhoF).eval σ
      = (ZLC.toF (lx.getD i (LC.cst 0))).eval σ := by
  rw [plug_bind_getD h]

/-! ## The segment lemma for a call whose rows are a relabelling

`Sat` only sees the rows' values, so equality of the substitution's value on each
template variable suffices. -/

theorem call_rows_sat {σ : ℕ → F} {cw cx : Call}
    (ht : cw.t = cx.t)
    (hx : Sat cx.t.rows (cx.lift σ))
    (hplug : ∀ i, ((ZLC.toF (cw.plugs.getD i (LC.cst 0))).bind rhoF).eval σ
      = (ZLC.toF (cx.plugs.getD i (LC.cst 0))).eval σ)
    (hwit : ∀ j, ((LC.var (cw.base + j)).bind rhoF).eval σ = ((LC.var (cx.base + j))).eval σ) :
    Sat cw.rows (sigmaW σ) := by
  have henv : (fun v : TVar => (cw.env v).eval (sigmaW σ)) = cx.lift σ := by
    funext v
    rw [show (cw.env v).eval (sigmaW σ) = ((cw.env v).bind rhoF).eval σ
      from (LC.eval_bind _ _ _).symm]
    cases v with
    | plug i => exact hplug i
    | wit j => exact hwit j
  intro r hr
  rw [Call.rows] at hr
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
  have hrx : r0 ∈ cx.t.rows := by rw [← ht]; exact hr0
  have hrow := hx r0 hrx
  simp only [Row.Sat] at hrow ⊢
  have e : ∀ l : Xark.R1cs.LC F TVar,
      (l.bind cw.env).eval (sigmaW σ) = l.eval (cx.lift σ) := by
    intro l
    calc (l.bind cw.env).eval (sigmaW σ)
        = l.eval (fun v => (cw.env v).eval (sigmaW σ)) := LC.eval_bind l cw.env (sigmaW σ)
      _ = l.eval (cx.lift σ) := by rw [henv]
  rw [e r0.a, e r0.b, e r0.c]
  exact hrow

theorem xcall_sat_rows {σ : ℕ → F} (h : Sat Rsa2048Sha256.circuit σ) (n : ℕ)
    (hn : n < Rsa2048Sha256.circuit.length) (hseg : xseg n = .call (xcallAt n)) :
    Sat (xcallAt n).rows σ := by
  have hs : Sat (xseg n).rows σ := xsegSat h hn
  rwa [hseg] at hs

/-! ## `wbit_eval`: the fabricated bit combination denotes the new digest bit -/

theorem wbit_eval_zero (σ : ℕ → F) {b : ℕ} (hb : b < 32) :
    (wbitGLC b 0).eval (sigmaW σ) = σ (xDigestBit (8 * (31 - b))) := by
  have hw : (wbitGLC b 0).eval (sigmaW σ)
      = sigmaW σ (8262 + b) - ∑ s ∈ Finset.range 7,
          (2 : F) ^ (s + 1) * sigmaW σ (wbitBase b + s) := by
    simp only [wbitGLC, wbitTerms, if_true, LC.eval, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, zero_add, List.map_map, Function.comp_def, Xark.Templates.Add32.sum_map_range,
      neg_mul, Finset.sum_neg_distrib, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hw, sigmaW_byte σ hb]
  have hsum : (∑ s ∈ Finset.range 7, (2 : F) ^ (s + 1) * sigmaW σ (wbitBase b + s))
      = ∑ s ∈ Finset.range 7,
          (2 : F) ^ (s + 1) * σ (xDigestBit (8 * (31 - b) + (s + 1))) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    show (2 : F) ^ (s + 1) * sigmaW σ (8294 + 7 * b + s)
      = (2 : F) ^ (s + 1) * σ (xDigestBit (8 * (31 - b) + (s + 1)))
    rw [sigmaW_wit σ hb (Finset.mem_range.mp hs)]
    have hidx : 8 * (31 - b) + s + 1 = 8 * (31 - b) + (s + 1) := by omega
    rw [hidx]
  rw [hsum, Finset.sum_range_succ']
  simp

theorem wbit_eval_pos (σ : ℕ → F) {b tb : ℕ} (hb : b < 32) (h0 : tb ≠ 0) (htb : tb < 8) :
    (wbitGLC b tb).eval (sigmaW σ) = σ (xDigestBit (8 * (31 - b) + tb)) := by
  have ht : wbitTerms b tb = [(1, wbitBase b + (tb - 1))] := by
    simp only [wbitTerms, if_neg h0]
  rw [wbitGLC, ht]
  simp only [LC.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, one_mul,
    add_zero]
  have hb' : wbitBase b + (tb - 1) = 8294 + 7 * b + (tb - 1) := rfl
  rw [hb', sigmaW_wit σ hb (by omega)]
  have hidx : 8 * (31 - b) + (tb - 1) + 1 = 8 * (31 - b) + tb := by omega
  rw [hidx]

/-- **The words digest bit combination denotes the new digest bit.** The telescoping:
`bit 0` is the byte minus its seven high witnesses, and the byte is the sum of all eight
bits, so the boundary terms cancel. -/
theorem wbit_eval (σ : ℕ → F) {b tb : ℕ} (hb : b < 32) (htb : tb < 8) :
    (wbitGLC b tb).eval (sigmaW σ) = σ (xDigestBit (8 * (31 - b) + tb)) := by
  rcases Nat.eq_zero_or_pos tb with h | h
  · subst h; exact wbit_eval_zero σ hb
  · exact wbit_eval_pos σ hb (by omega) htb

/-- **The terminal call's EM limbs are the same number in both circuits.** -/
theorem wemCanon_sigmaW (σ : ℕ → F) (q : ℕ) :
    (wemCanon q).eval (sigmaW σ) = (xemCanon q).eval σ := by
  rw [wem_eval, xem_eval]
  have hsum : (∑ t ∈ Finset.range 82,
        if 82 * q + t < 256 then
          ((2 ^ t : ℕ) : F) * (wbitGLC (31 - (82 * q + t) / 8) ((82 * q + t) % 8)).eval (sigmaW σ)
        else 0)
      = ∑ t ∈ Finset.range 82,
        if 82 * q + t < 256 then ((2 ^ t : ℕ) : F) * σ (xDigestBit (82 * q + t)) else 0 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    by_cases hj : 82 * q + t < 256
    · rw [if_pos hj, if_pos hj, wbit_eval σ (by omega) (Nat.mod_lt _ (by norm_num))]
      congr 2
      have h1 : 31 - (31 - (82 * q + t) / 8) = (82 * q + t) / 8 := by omega
      rw [h1, Nat.div_add_mod]
    · rw [if_neg hj, if_neg hj]
  rw [hsum]

/-! ## The 32 `to_bits` segments: satisfied by the fabrication -/

theorem tobits_sat (g : ℕ → F) (σ' : TVar → F)
    (hbit : ∀ i < 8, Xark.Templates.Add32.IsBit (g i))
    (hplug : σ' (.plug 0) = ∑ tb ∈ Finset.range 8, ((2 ^ tb : ℕ) : F) * g tb)
    (hwit : ∀ i < 7, σ' (.wit i) = g (i + 1)) :
    Xark.Templates.ToBits.template.Sat σ' := by
  have hsum : (Xark.Templates.ToBits.lowLC 7).eval σ' = g 0 := by
    rw [Xark.Templates.ToBits.eval_lowLC, hplug,
      show (8 : ℕ) = 7 + 1 from rfl, Finset.sum_range_succ']
    rw [show (∑ i ∈ Finset.range 7, ((2 ^ (i + 1) : ℕ) : F) * σ' (.wit i))
        = ∑ x ∈ Finset.range 7, ((2 ^ (x + 1) : ℕ) : F) * g (x + 1) from
      Finset.sum_congr rfl fun i hi => by rw [hwit i (Finset.mem_range.mp hi)]]
    ring
  have hconj : (∀ i < 7, σ' (.wit i) * σ' (.wit i) = σ' (.wit i)) ∧
      (Xark.Templates.ToBits.lowLC 7).eval σ'
        * ((Xark.Templates.ToBits.lowLC 7).eval σ' - 1) = 0 := by
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hwit i hi]
      rcases hbit (i + 1) (by omega) with h | h <;> rw [h] <;> ring
    · rw [hsum]
      rcases hbit 0 (by omega) with h | h <;> rw [h] <;> ring
  show Xark.R1cs.Sat Xark.Templates.ToBits.template.rows σ'
  rw [Xark.Templates.ToBits.rows_eq]
  exact (Xark.Templates.ToBits.sat_iff 7 σ').mpr hconj

theorem tobits_seg_at (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) (n b : ℕ) (hb : b < 32)
    (hseg : wseg n = .call (wcallAt n))
    (hbase : (wcallAt n).base = wbitBase b)
    (hplug : (wcallAt n).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8262 + b)]⟩])
    (ht : (wcallAt n).t = Xark.Templates.ToBits.template) :
    Sat (wseg n).rows (sigmaW σ) := by
  have hgd : (wcallAt n).plugs.getD 0 (LC.cst 0) = (⟨(0 : ℤ), [((1 : ℤ), 8262 + b)]⟩ : ZLC) := by
    rw [hplug]
    rfl
  have hs : (wcallAt n).t.Sat ((wcallAt n).lift (sigmaW σ)) := by
    rw [ht]
    refine tobits_sat (fun tb => σ (xDigestBit (8 * (31 - b) + tb)))
      ((wcallAt n).lift (sigmaW σ)) (fun tb _ => xDigestBit_isBit σ h (by omega)) ?_ ?_
    · have h1 : (wcallAt n).env (.plug 0)
          = (⟨(0 : F), [((1 : F), 8262 + b)]⟩ : GLC) := by
        simp only [Call.env, hgd, ZLC.toF, Int.cast_zero, Int.cast_one, List.map_cons,
          List.map_nil]
      have hp : ((wcallAt n).lift (sigmaW σ)) (.plug 0) = sigmaW σ (8262 + b) := by
        show (Call.env (wcallAt n) (.plug 0)).eval (sigmaW σ) = sigmaW σ (8262 + b)
        rw [h1]
        simp only [LC.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add,
          one_mul, add_zero]
      rw [hp]
      exact sigmaW_byte σ hb
    · intro i hi
      have hw : ((wcallAt n).lift (sigmaW σ)) (.wit i) = sigmaW σ (wbitBase b + i) := by
        simp only [Call.lift, Call.env, LC.eval_var, hbase]
      rw [hw]
      exact sigmaW_wit σ hb hi
  have hrows : (wseg n).rows = (wcallAt n).rows := by rw [hseg]; rfl
  rw [hrows]
  intro r hr
  rw [Call.rows] at hr
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
  have hrow := hs r0 hr0
  simp only [Row.Sat] at hrow ⊢
  rw [LC.eval_bind r0.a (wcallAt n).env (sigmaW σ),
    LC.eval_bind r0.b (wcallAt n).env (sigmaW σ),
    LC.eval_bind r0.c (wcallAt n).env (sigmaW σ)]
  exact hrow

theorem tb_plug_0 : (wcallAt 2).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8262)]⟩] := by
  decide +kernel

theorem tb_base_0 : (wcallAt 2).base = wbitBase 0 := by
  decide +kernel

theorem tb_t_0 : (wcallAt 2).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_2 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 2).rows (sigmaW σ) :=
  tobits_seg_at σ h 2 0 (by norm_num) (by rfl) tb_base_0 tb_plug_0 tb_t_0

theorem tb_plug_1 : (wcallAt 3).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8263)]⟩] := by
  decide +kernel

theorem tb_base_1 : (wcallAt 3).base = wbitBase 1 := by
  decide +kernel

theorem tb_t_1 : (wcallAt 3).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_3 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 3).rows (sigmaW σ) :=
  tobits_seg_at σ h 3 1 (by norm_num) (by rfl) tb_base_1 tb_plug_1 tb_t_1

theorem tb_plug_2 : (wcallAt 4).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8264)]⟩] := by
  decide +kernel

theorem tb_base_2 : (wcallAt 4).base = wbitBase 2 := by
  decide +kernel

theorem tb_t_2 : (wcallAt 4).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_4 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 4).rows (sigmaW σ) :=
  tobits_seg_at σ h 4 2 (by norm_num) (by rfl) tb_base_2 tb_plug_2 tb_t_2

theorem tb_plug_3 : (wcallAt 5).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8265)]⟩] := by
  decide +kernel

theorem tb_base_3 : (wcallAt 5).base = wbitBase 3 := by
  decide +kernel

theorem tb_t_3 : (wcallAt 5).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_5 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 5).rows (sigmaW σ) :=
  tobits_seg_at σ h 5 3 (by norm_num) (by rfl) tb_base_3 tb_plug_3 tb_t_3

theorem tb_plug_4 : (wcallAt 6).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8266)]⟩] := by
  decide +kernel

theorem tb_base_4 : (wcallAt 6).base = wbitBase 4 := by
  decide +kernel

theorem tb_t_4 : (wcallAt 6).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_6 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 6).rows (sigmaW σ) :=
  tobits_seg_at σ h 6 4 (by norm_num) (by rfl) tb_base_4 tb_plug_4 tb_t_4

theorem tb_plug_5 : (wcallAt 7).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8267)]⟩] := by
  decide +kernel

theorem tb_base_5 : (wcallAt 7).base = wbitBase 5 := by
  decide +kernel

theorem tb_t_5 : (wcallAt 7).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_7 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 7).rows (sigmaW σ) :=
  tobits_seg_at σ h 7 5 (by norm_num) (by rfl) tb_base_5 tb_plug_5 tb_t_5

theorem tb_plug_6 : (wcallAt 8).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8268)]⟩] := by
  decide +kernel

theorem tb_base_6 : (wcallAt 8).base = wbitBase 6 := by
  decide +kernel

theorem tb_t_6 : (wcallAt 8).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_8 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 8).rows (sigmaW σ) :=
  tobits_seg_at σ h 8 6 (by norm_num) (by rfl) tb_base_6 tb_plug_6 tb_t_6

theorem tb_plug_7 : (wcallAt 9).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8269)]⟩] := by
  decide +kernel

theorem tb_base_7 : (wcallAt 9).base = wbitBase 7 := by
  decide +kernel

theorem tb_t_7 : (wcallAt 9).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_9 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 9).rows (sigmaW σ) :=
  tobits_seg_at σ h 9 7 (by norm_num) (by rfl) tb_base_7 tb_plug_7 tb_t_7

theorem tb_plug_8 : (wcallAt 10).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8270)]⟩] := by
  decide +kernel

theorem tb_base_8 : (wcallAt 10).base = wbitBase 8 := by
  decide +kernel

theorem tb_t_8 : (wcallAt 10).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_10 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 10).rows (sigmaW σ) :=
  tobits_seg_at σ h 10 8 (by norm_num) (by rfl) tb_base_8 tb_plug_8 tb_t_8

theorem tb_plug_9 : (wcallAt 11).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8271)]⟩] := by
  decide +kernel

theorem tb_base_9 : (wcallAt 11).base = wbitBase 9 := by
  decide +kernel

theorem tb_t_9 : (wcallAt 11).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_11 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 11).rows (sigmaW σ) :=
  tobits_seg_at σ h 11 9 (by norm_num) (by rfl) tb_base_9 tb_plug_9 tb_t_9

theorem tb_plug_10 : (wcallAt 12).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8272)]⟩] := by
  decide +kernel

theorem tb_base_10 : (wcallAt 12).base = wbitBase 10 := by
  decide +kernel

theorem tb_t_10 : (wcallAt 12).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_12 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 12).rows (sigmaW σ) :=
  tobits_seg_at σ h 12 10 (by norm_num) (by rfl) tb_base_10 tb_plug_10 tb_t_10

theorem tb_plug_11 : (wcallAt 13).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8273)]⟩] := by
  decide +kernel

theorem tb_base_11 : (wcallAt 13).base = wbitBase 11 := by
  decide +kernel

theorem tb_t_11 : (wcallAt 13).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_13 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 13).rows (sigmaW σ) :=
  tobits_seg_at σ h 13 11 (by norm_num) (by rfl) tb_base_11 tb_plug_11 tb_t_11

theorem tb_plug_12 : (wcallAt 14).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8274)]⟩] := by
  decide +kernel

theorem tb_base_12 : (wcallAt 14).base = wbitBase 12 := by
  decide +kernel

theorem tb_t_12 : (wcallAt 14).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_14 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 14).rows (sigmaW σ) :=
  tobits_seg_at σ h 14 12 (by norm_num) (by rfl) tb_base_12 tb_plug_12 tb_t_12

theorem tb_plug_13 : (wcallAt 15).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8275)]⟩] := by
  decide +kernel

theorem tb_base_13 : (wcallAt 15).base = wbitBase 13 := by
  decide +kernel

theorem tb_t_13 : (wcallAt 15).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_15 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 15).rows (sigmaW σ) :=
  tobits_seg_at σ h 15 13 (by norm_num) (by rfl) tb_base_13 tb_plug_13 tb_t_13

theorem tb_plug_14 : (wcallAt 16).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8276)]⟩] := by
  decide +kernel

theorem tb_base_14 : (wcallAt 16).base = wbitBase 14 := by
  decide +kernel

theorem tb_t_14 : (wcallAt 16).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_16 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 16).rows (sigmaW σ) :=
  tobits_seg_at σ h 16 14 (by norm_num) (by rfl) tb_base_14 tb_plug_14 tb_t_14

theorem tb_plug_15 : (wcallAt 17).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8277)]⟩] := by
  decide +kernel

theorem tb_base_15 : (wcallAt 17).base = wbitBase 15 := by
  decide +kernel

theorem tb_t_15 : (wcallAt 17).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_17 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 17).rows (sigmaW σ) :=
  tobits_seg_at σ h 17 15 (by norm_num) (by rfl) tb_base_15 tb_plug_15 tb_t_15

theorem tb_plug_16 : (wcallAt 18).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8278)]⟩] := by
  decide +kernel

theorem tb_base_16 : (wcallAt 18).base = wbitBase 16 := by
  decide +kernel

theorem tb_t_16 : (wcallAt 18).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_18 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 18).rows (sigmaW σ) :=
  tobits_seg_at σ h 18 16 (by norm_num) (by rfl) tb_base_16 tb_plug_16 tb_t_16

theorem tb_plug_17 : (wcallAt 19).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8279)]⟩] := by
  decide +kernel

theorem tb_base_17 : (wcallAt 19).base = wbitBase 17 := by
  decide +kernel

theorem tb_t_17 : (wcallAt 19).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_19 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 19).rows (sigmaW σ) :=
  tobits_seg_at σ h 19 17 (by norm_num) (by rfl) tb_base_17 tb_plug_17 tb_t_17

theorem tb_plug_18 : (wcallAt 20).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8280)]⟩] := by
  decide +kernel

theorem tb_base_18 : (wcallAt 20).base = wbitBase 18 := by
  decide +kernel

theorem tb_t_18 : (wcallAt 20).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_20 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 20).rows (sigmaW σ) :=
  tobits_seg_at σ h 20 18 (by norm_num) (by rfl) tb_base_18 tb_plug_18 tb_t_18

theorem tb_plug_19 : (wcallAt 21).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8281)]⟩] := by
  decide +kernel

theorem tb_base_19 : (wcallAt 21).base = wbitBase 19 := by
  decide +kernel

theorem tb_t_19 : (wcallAt 21).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_21 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 21).rows (sigmaW σ) :=
  tobits_seg_at σ h 21 19 (by norm_num) (by rfl) tb_base_19 tb_plug_19 tb_t_19

theorem tb_plug_20 : (wcallAt 22).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8282)]⟩] := by
  decide +kernel

theorem tb_base_20 : (wcallAt 22).base = wbitBase 20 := by
  decide +kernel

theorem tb_t_20 : (wcallAt 22).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_22 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 22).rows (sigmaW σ) :=
  tobits_seg_at σ h 22 20 (by norm_num) (by rfl) tb_base_20 tb_plug_20 tb_t_20

theorem tb_plug_21 : (wcallAt 23).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8283)]⟩] := by
  decide +kernel

theorem tb_base_21 : (wcallAt 23).base = wbitBase 21 := by
  decide +kernel

theorem tb_t_21 : (wcallAt 23).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_23 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 23).rows (sigmaW σ) :=
  tobits_seg_at σ h 23 21 (by norm_num) (by rfl) tb_base_21 tb_plug_21 tb_t_21

theorem tb_plug_22 : (wcallAt 24).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8284)]⟩] := by
  decide +kernel

theorem tb_base_22 : (wcallAt 24).base = wbitBase 22 := by
  decide +kernel

theorem tb_t_22 : (wcallAt 24).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_24 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 24).rows (sigmaW σ) :=
  tobits_seg_at σ h 24 22 (by norm_num) (by rfl) tb_base_22 tb_plug_22 tb_t_22

theorem tb_plug_23 : (wcallAt 25).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8285)]⟩] := by
  decide +kernel

theorem tb_base_23 : (wcallAt 25).base = wbitBase 23 := by
  decide +kernel

theorem tb_t_23 : (wcallAt 25).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_25 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 25).rows (sigmaW σ) :=
  tobits_seg_at σ h 25 23 (by norm_num) (by rfl) tb_base_23 tb_plug_23 tb_t_23

theorem tb_plug_24 : (wcallAt 26).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8286)]⟩] := by
  decide +kernel

theorem tb_base_24 : (wcallAt 26).base = wbitBase 24 := by
  decide +kernel

theorem tb_t_24 : (wcallAt 26).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_26 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 26).rows (sigmaW σ) :=
  tobits_seg_at σ h 26 24 (by norm_num) (by rfl) tb_base_24 tb_plug_24 tb_t_24

theorem tb_plug_25 : (wcallAt 27).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8287)]⟩] := by
  decide +kernel

theorem tb_base_25 : (wcallAt 27).base = wbitBase 25 := by
  decide +kernel

theorem tb_t_25 : (wcallAt 27).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_27 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 27).rows (sigmaW σ) :=
  tobits_seg_at σ h 27 25 (by norm_num) (by rfl) tb_base_25 tb_plug_25 tb_t_25

theorem tb_plug_26 : (wcallAt 28).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8288)]⟩] := by
  decide +kernel

theorem tb_base_26 : (wcallAt 28).base = wbitBase 26 := by
  decide +kernel

theorem tb_t_26 : (wcallAt 28).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_28 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 28).rows (sigmaW σ) :=
  tobits_seg_at σ h 28 26 (by norm_num) (by rfl) tb_base_26 tb_plug_26 tb_t_26

theorem tb_plug_27 : (wcallAt 29).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8289)]⟩] := by
  decide +kernel

theorem tb_base_27 : (wcallAt 29).base = wbitBase 27 := by
  decide +kernel

theorem tb_t_27 : (wcallAt 29).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_29 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 29).rows (sigmaW σ) :=
  tobits_seg_at σ h 29 27 (by norm_num) (by rfl) tb_base_27 tb_plug_27 tb_t_27

theorem tb_plug_28 : (wcallAt 30).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8290)]⟩] := by
  decide +kernel

theorem tb_base_28 : (wcallAt 30).base = wbitBase 28 := by
  decide +kernel

theorem tb_t_28 : (wcallAt 30).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_30 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 30).rows (sigmaW σ) :=
  tobits_seg_at σ h 30 28 (by norm_num) (by rfl) tb_base_28 tb_plug_28 tb_t_28

theorem tb_plug_29 : (wcallAt 31).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8291)]⟩] := by
  decide +kernel

theorem tb_base_29 : (wcallAt 31).base = wbitBase 29 := by
  decide +kernel

theorem tb_t_29 : (wcallAt 31).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_31 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 31).rows (sigmaW σ) :=
  tobits_seg_at σ h 31 29 (by norm_num) (by rfl) tb_base_29 tb_plug_29 tb_t_29

theorem tb_plug_30 : (wcallAt 32).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8292)]⟩] := by
  decide +kernel

theorem tb_base_30 : (wcallAt 32).base = wbitBase 30 := by
  decide +kernel

theorem tb_t_30 : (wcallAt 32).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_32 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 32).rows (sigmaW σ) :=
  tobits_seg_at σ h 32 30 (by norm_num) (by rfl) tb_base_30 tb_plug_30 tb_t_30

theorem tb_plug_31 : (wcallAt 33).plugs = [⟨(0 : ℤ), [((1 : ℤ), 8293)]⟩] := by
  decide +kernel

theorem tb_base_31 : (wcallAt 33).base = wbitBase 31 := by
  decide +kernel

theorem tb_t_31 : (wcallAt 33).t = Xark.Templates.ToBits.template := by
  decide +kernel

theorem seg_33 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 33).rows (sigmaW σ) :=
  tobits_seg_at σ h 33 31 (by norm_num) (by rfl) tb_base_31 tb_plug_31 tb_t_31

/-! ## The tail calls: the words rows are the new rows read through `rhoF`

Fifty of the fifty-three tail segments are calls whose plugs are plain variables and
whose witnesses sit above the chain's block, so the relabelling is `+32552` throughout:
`rfl` matches the template, `decide +kernel` matches the plug list and the base, and
`call_rows_sat` carries `Sat` across. -/
theorem seg_37 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 37).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 37) (cx := xcallAt 11202) rfl
    (Call.sat_rows (xcall_sat_rows h 11202 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 37).base) (b' := (xcallAt 11202).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_38 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 38).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 38) (cx := xcallAt 11203) rfl
    (Call.sat_rows (xcall_sat_rows h 11203 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 38).base) (b' := (xcallAt 11203).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_39 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 39).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 39) (cx := xcallAt 11204) rfl
    (Call.sat_rows (xcall_sat_rows h 11204 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 39).base) (b' := (xcallAt 11204).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_40 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 40).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 40) (cx := xcallAt 11205) rfl
    (Call.sat_rows (xcall_sat_rows h 11205 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 40).base) (b' := (xcallAt 11205).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_41 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 41).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 41) (cx := xcallAt 11206) rfl
    (Call.sat_rows (xcall_sat_rows h 11206 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 41).base) (b' := (xcallAt 11206).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_42 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 42).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 42) (cx := xcallAt 11207) rfl
    (Call.sat_rows (xcall_sat_rows h 11207 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 42).base) (b' := (xcallAt 11207).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_43 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 43).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 43) (cx := xcallAt 11208) rfl
    (Call.sat_rows (xcall_sat_rows h 11208 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 43).base) (b' := (xcallAt 11208).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_44 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 44).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 44) (cx := xcallAt 11209) rfl
    (Call.sat_rows (xcall_sat_rows h 11209 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 44).base) (b' := (xcallAt 11209).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_45 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 45).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 45) (cx := xcallAt 11210) rfl
    (Call.sat_rows (xcall_sat_rows h 11210 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 45).base) (b' := (xcallAt 11210).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_46 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 46).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 46) (cx := xcallAt 11211) rfl
    (Call.sat_rows (xcall_sat_rows h 11211 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 46).base) (b' := (xcallAt 11211).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_47 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 47).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 47) (cx := xcallAt 11212) rfl
    (Call.sat_rows (xcall_sat_rows h 11212 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 47).base) (b' := (xcallAt 11212).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_48 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 48).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 48) (cx := xcallAt 11213) rfl
    (Call.sat_rows (xcall_sat_rows h 11213 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 48).base) (b' := (xcallAt 11213).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_49 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 49).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 49) (cx := xcallAt 11214) rfl
    (Call.sat_rows (xcall_sat_rows h 11214 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 49).base) (b' := (xcallAt 11214).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_50 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 50).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 50) (cx := xcallAt 11215) rfl
    (Call.sat_rows (xcall_sat_rows h 11215 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 50).base) (b' := (xcallAt 11215).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_51 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 51).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 51) (cx := xcallAt 11216) rfl
    (Call.sat_rows (xcall_sat_rows h 11216 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 51).base) (b' := (xcallAt 11216).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_52 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 52).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 52) (cx := xcallAt 11217) rfl
    (Call.sat_rows (xcall_sat_rows h 11217 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 52).base) (b' := (xcallAt 11217).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_53 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 53).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 53) (cx := xcallAt 11218) rfl
    (Call.sat_rows (xcall_sat_rows h 11218 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 53).base) (b' := (xcallAt 11218).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_54 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 54).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 54) (cx := xcallAt 11219) rfl
    (Call.sat_rows (xcall_sat_rows h 11219 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 54).base) (b' := (xcallAt 11219).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_55 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 55).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 55) (cx := xcallAt 11220) rfl
    (Call.sat_rows (xcall_sat_rows h 11220 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 55).base) (b' := (xcallAt 11220).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_56 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 56).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 56) (cx := xcallAt 11221) rfl
    (Call.sat_rows (xcall_sat_rows h 11221 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 56).base) (b' := (xcallAt 11221).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_57 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 57).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 57) (cx := xcallAt 11222) rfl
    (Call.sat_rows (xcall_sat_rows h 11222 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 57).base) (b' := (xcallAt 11222).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_58 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 58).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 58) (cx := xcallAt 11223) rfl
    (Call.sat_rows (xcall_sat_rows h 11223 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 58).base) (b' := (xcallAt 11223).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_59 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 59).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 59) (cx := xcallAt 11224) rfl
    (Call.sat_rows (xcall_sat_rows h 11224 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 59).base) (b' := (xcallAt 11224).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_60 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 60).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 60) (cx := xcallAt 11225) rfl
    (Call.sat_rows (xcall_sat_rows h 11225 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 60).base) (b' := (xcallAt 11225).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_61 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 61).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 61) (cx := xcallAt 11226) rfl
    (Call.sat_rows (xcall_sat_rows h 11226 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 61).base) (b' := (xcallAt 11226).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_62 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 62).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 62) (cx := xcallAt 11227) rfl
    (Call.sat_rows (xcall_sat_rows h 11227 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 62).base) (b' := (xcallAt 11227).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_63 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 63).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 63) (cx := xcallAt 11228) rfl
    (Call.sat_rows (xcall_sat_rows h 11228 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 63).base) (b' := (xcallAt 11228).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_64 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 64).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 64) (cx := xcallAt 11229) rfl
    (Call.sat_rows (xcall_sat_rows h 11229 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 64).base) (b' := (xcallAt 11229).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_65 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 65).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 65) (cx := xcallAt 11230) rfl
    (Call.sat_rows (xcall_sat_rows h 11230 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 65).base) (b' := (xcallAt 11230).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_66 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 66).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 66) (cx := xcallAt 11231) rfl
    (Call.sat_rows (xcall_sat_rows h 11231 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 66).base) (b' := (xcallAt 11231).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_67 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 67).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 67) (cx := xcallAt 11232) rfl
    (Call.sat_rows (xcall_sat_rows h 11232 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 67).base) (b' := (xcallAt 11232).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_68 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 68).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 68) (cx := xcallAt 11233) rfl
    (Call.sat_rows (xcall_sat_rows h 11233 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 68).base) (b' := (xcallAt 11233).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_69 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 69).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 69) (cx := xcallAt 11234) rfl
    (Call.sat_rows (xcall_sat_rows h 11234 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 69).base) (b' := (xcallAt 11234).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_70 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 70).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 70) (cx := xcallAt 11235) rfl
    (Call.sat_rows (xcall_sat_rows h 11235 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 70).base) (b' := (xcallAt 11235).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_71 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 71).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 71) (cx := xcallAt 11236) rfl
    (Call.sat_rows (xcall_sat_rows h 11236 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 71).base) (b' := (xcallAt 11236).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_72 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 72).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 72) (cx := xcallAt 11237) rfl
    (Call.sat_rows (xcall_sat_rows h 11237 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 72).base) (b' := (xcallAt 11237).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_73 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 73).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 73) (cx := xcallAt 11238) rfl
    (Call.sat_rows (xcall_sat_rows h 11238 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 73).base) (b' := (xcallAt 11238).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_74 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 74).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 74) (cx := xcallAt 11239) rfl
    (Call.sat_rows (xcall_sat_rows h 11239 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 74).base) (b' := (xcallAt 11239).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_75 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 75).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 75) (cx := xcallAt 11240) rfl
    (Call.sat_rows (xcall_sat_rows h 11240 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 75).base) (b' := (xcallAt 11240).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_76 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 76).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 76) (cx := xcallAt 11241) rfl
    (Call.sat_rows (xcall_sat_rows h 11241 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 76).base) (b' := (xcallAt 11241).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_77 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 77).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 77) (cx := xcallAt 11242) rfl
    (Call.sat_rows (xcall_sat_rows h 11242 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 77).base) (b' := (xcallAt 11242).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_78 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 78).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 78) (cx := xcallAt 11243) rfl
    (Call.sat_rows (xcall_sat_rows h 11243 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 78).base) (b' := (xcallAt 11243).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_79 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 79).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 79) (cx := xcallAt 11244) rfl
    (Call.sat_rows (xcall_sat_rows h 11244 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 79).base) (b' := (xcallAt 11244).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_80 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 80).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 80) (cx := xcallAt 11245) rfl
    (Call.sat_rows (xcall_sat_rows h 11245 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 80).base) (b' := (xcallAt 11245).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_81 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 81).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 81) (cx := xcallAt 11246) rfl
    (Call.sat_rows (xcall_sat_rows h 11246 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 81).base) (b' := (xcallAt 11246).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_82 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 82).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 82) (cx := xcallAt 11247) rfl
    (Call.sat_rows (xcall_sat_rows h 11247 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 82).base) (b' := (xcallAt 11247).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_83 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 83).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 83) (cx := xcallAt 11248) rfl
    (Call.sat_rows (xcall_sat_rows h 11248 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 83).base) (b' := (xcallAt 11248).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_84 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 84).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 84) (cx := xcallAt 11249) rfl
    (Call.sat_rows (xcall_sat_rows h 11249 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 84).base) (b' := (xcallAt 11249).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_85 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 85).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 85) (cx := xcallAt 11250) rfl
    (Call.sat_rows (xcall_sat_rows h 11250 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 85).base) (b' := (xcallAt 11250).base)
      (by decide +kernel) (by decide) σ j)

theorem seg_86 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 86).rows (sigmaW σ) :=
  call_rows_sat (cw := wcallAt 86) (cx := xcallAt 11251) rfl
    (Call.sat_rows (xcall_sat_rows h 11251 (by decide) (by rfl)))
    (fun i => plug_val (by decide +kernel) i σ)
    (fun j => wit_ge (b := (wcallAt 86).base) (b' := (xcallAt 11251).base)
      (by decide +kernel) (by decide) σ j)

/-! ## The seven segments whose rows are not a plain relabelling

The two input readers (block `+53`) and the two `range_check_limbs` readers (block
`+32296`) have witnesses in an *earlier* relabelling block than the chain, so their row
equality is stated and checked directly; the `convert_wide` glue is 9,913 literal rows
(`decide +kernel`); the 25-row EM glue and the terminal `grouped_columns` call are
equalities after the frontend's term normalization (`canonRow`), because the fabricated
digest byte's terms merge there. -/

/-! ## The seven segments whose rows are not a plain relabelling

The two input readers (block `+53`) and the two `range_check_limbs` readers (block
`+32296`) have witnesses in an *earlier* relabelling block than the chain, so their row
equality is stated and checked directly; the `convert_wide` glue is 9,913 literal rows
(`decide +kernel`); the 25-row EM glue and the terminal `grouped_columns` call are
equalities after the frontend's term normalization (`canonRow`), because the fabricated
digest byte's terms merge there. -/

theorem row_0 : (wseg 0).rows.map (fun r => ⟨r.a.bind rhoF, r.b.bind rhoF, r.c.bind rhoF⟩)
    = (xseg 0).rows := by
  decide +kernel

theorem seg_0 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 0).rows (sigmaW σ) := by
  have hsw : sigmaW σ = fun v => (rhoF v).eval σ := rfl
  rw [hsw, ← sat_bind_iff (ρ := rhoF) (rows := (wseg 0).rows), row_0]
  exact xsegSat h (by decide)

theorem row_1 : (wseg 1).rows.map (fun r => ⟨r.a.bind rhoF, r.b.bind rhoF, r.c.bind rhoF⟩)
    = (xseg 1).rows := by
  decide +kernel

theorem seg_1 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 1).rows (sigmaW σ) := by
  have hsw : sigmaW σ = fun v => (rhoF v).eval σ := rfl
  rw [hsw, ← sat_bind_iff (ρ := rhoF) (rows := (wseg 1).rows), row_1]
  exact xsegSat h (by decide)

theorem row_34 : (wseg 34).rows.map (fun r => ⟨r.a.bind rhoF, r.b.bind rhoF, r.c.bind rhoF⟩)
    = (xseg 11199).rows := by
  decide +kernel

theorem seg_34 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 34).rows (sigmaW σ) := by
  have hsw : sigmaW σ = fun v => (rhoF v).eval σ := rfl
  rw [hsw, ← sat_bind_iff (ρ := rhoF) (rows := (wseg 34).rows), row_34]
  exact xsegSat h (by decide)

theorem row_35 : (wseg 35).rows.map (fun r => ⟨r.a.bind rhoF, r.b.bind rhoF, r.c.bind rhoF⟩)
    = (xseg 11200).rows := by
  decide +kernel

theorem seg_35 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 35).rows (sigmaW σ) := by
  have hsw : sigmaW σ = fun v => (rhoF v).eval σ := rfl
  rw [hsw, ← sat_bind_iff (ρ := rhoF) (rows := (wseg 35).rows), row_35]
  exact xsegSat h (by decide)

theorem row_36 : (wseg 36).rows.map (fun r => ⟨r.a.bind rhoF, r.b.bind rhoF, r.c.bind rhoF⟩)
    = (xseg 11201).rows.drop 256 := by
  decide +kernel

theorem seg_36 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 36).rows (sigmaW σ) := by
  have hsw : sigmaW σ = fun v => (rhoF v).eval σ := rfl
  rw [hsw, ← sat_bind_iff (ρ := rhoF) (rows := (wseg 36).rows), row_36]
  exact sat_slice (l := (xseg 11201).rows) (a := 256) (b := 9913)
    (xsegSat h (by decide)) rfl

theorem row_87 :
    (wseg 87).rows.map (fun r => canonRow ⟨r.a.bind rhoF, r.b.bind rhoF, r.c.bind rhoF⟩)
      = (xseg 11252).rows.map canonRow := by
  decide +kernel

theorem seg_87 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 87).rows (sigmaW σ) := by
  have hsw : sigmaW σ = fun v => (rhoF v).eval σ := rfl
  rw [hsw, ← sat_bind_canon (ρ := rhoF) (rows := (wseg 87).rows), row_87]
  exact sat_canonRows.mpr (xsegSat h (by decide))

theorem row_88 :
    (wseg 88).rows.map (fun r => canonRow ⟨r.a.bind rhoF, r.b.bind rhoF, r.c.bind rhoF⟩)
      = (xseg 11253).rows.map canonRow := by
  decide +kernel

theorem seg_88 (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat (wseg 88).rows (sigmaW σ) := by
  have hsw : sigmaW σ = fun v => (rhoF v).eval σ := rfl
  rw [hsw, ← sat_bind_canon (ρ := rhoF) (rows := (wseg 88).rows), row_88]
  exact sat_canonRows.mpr (xsegSat h (by decide))

/-! ## Assembly: the 89 segments make the words circuit -/

theorem wseg_sat (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    ∀ n < 89, Sat (wseg n).rows (sigmaW σ) := by
  intro n hn
  interval_cases n
  · exact seg_0 σ h
  · exact seg_1 σ h
  · exact seg_2 σ h
  · exact seg_3 σ h
  · exact seg_4 σ h
  · exact seg_5 σ h
  · exact seg_6 σ h
  · exact seg_7 σ h
  · exact seg_8 σ h
  · exact seg_9 σ h
  · exact seg_10 σ h
  · exact seg_11 σ h
  · exact seg_12 σ h
  · exact seg_13 σ h
  · exact seg_14 σ h
  · exact seg_15 σ h
  · exact seg_16 σ h
  · exact seg_17 σ h
  · exact seg_18 σ h
  · exact seg_19 σ h
  · exact seg_20 σ h
  · exact seg_21 σ h
  · exact seg_22 σ h
  · exact seg_23 σ h
  · exact seg_24 σ h
  · exact seg_25 σ h
  · exact seg_26 σ h
  · exact seg_27 σ h
  · exact seg_28 σ h
  · exact seg_29 σ h
  · exact seg_30 σ h
  · exact seg_31 σ h
  · exact seg_32 σ h
  · exact seg_33 σ h
  · exact seg_34 σ h
  · exact seg_35 σ h
  · exact seg_36 σ h
  · exact seg_37 σ h
  · exact seg_38 σ h
  · exact seg_39 σ h
  · exact seg_40 σ h
  · exact seg_41 σ h
  · exact seg_42 σ h
  · exact seg_43 σ h
  · exact seg_44 σ h
  · exact seg_45 σ h
  · exact seg_46 σ h
  · exact seg_47 σ h
  · exact seg_48 σ h
  · exact seg_49 σ h
  · exact seg_50 σ h
  · exact seg_51 σ h
  · exact seg_52 σ h
  · exact seg_53 σ h
  · exact seg_54 σ h
  · exact seg_55 σ h
  · exact seg_56 σ h
  · exact seg_57 σ h
  · exact seg_58 σ h
  · exact seg_59 σ h
  · exact seg_60 σ h
  · exact seg_61 σ h
  · exact seg_62 σ h
  · exact seg_63 σ h
  · exact seg_64 σ h
  · exact seg_65 σ h
  · exact seg_66 σ h
  · exact seg_67 σ h
  · exact seg_68 σ h
  · exact seg_69 σ h
  · exact seg_70 σ h
  · exact seg_71 σ h
  · exact seg_72 σ h
  · exact seg_73 σ h
  · exact seg_74 σ h
  · exact seg_75 σ h
  · exact seg_76 σ h
  · exact seg_77 σ h
  · exact seg_78 σ h
  · exact seg_79 σ h
  · exact seg_80 σ h
  · exact seg_81 σ h
  · exact seg_82 σ h
  · exact seg_83 σ h
  · exact seg_84 σ h
  · exact seg_85 σ h
  · exact seg_86 σ h
  · exact seg_87 σ h
  · exact seg_88 σ h

/-- **Any satisfying assignment of `Rsa2048Sha256` induces one of `Rsa2048Words`.** -/
theorem sat_words (σ : ℕ → F) (h : Sat Rsa2048Sha256.circuit σ) :
    Sat Rsa2048Words.circuit (sigmaW σ) := by
  have hsegs := wseg_sat σ h
  have hcirc : Rsa2048Words.circuit = (List.range 89).map wseg := rfl
  have hrows : Xark.Circuit.rows Rsa2048Words.circuit
      = (List.range 89).flatMap (fun n => (wseg n).rows) := by
    rw [Xark.Circuit.rows, hcirc, List.flatMap_map]
  show Xark.R1cs.Sat (Xark.Circuit.rows Rsa2048Words.circuit) (sigmaW σ)
  rw [hrows]
  intro r hr
  obtain ⟨n, hn, hr⟩ := List.mem_flatMap.mp hr
  exact hsegs n (List.mem_range.mp hn) r hr

theorem getD_take {α : Type*} (l : List α) (d : α) {n i : ℕ} (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  induction l generalizing n i with
  | nil =>
    cases n with
    | zero => omega
    | succ n => cases i <;> rfl
  | cons a as ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih (n := n) (i := i) (by omega)

/-- A plug-level `LC` equality transports the plug's value (the `pn` of a call). -/
theorem pn_transport_at {σ : ℕ → F} {cw cx : Call} (i : ℕ)
    (h : (ZLC.toF (cw.plugs.getD i (LC.cst 0))).bind rhoF
      = ZLC.toF (cx.plugs.getD i (LC.cst 0))) :
    Xark.Circuits.Rsa2048.pn cw (sigmaW σ) i = Xark.Circuits.Rsa2048.pn cx σ i := by
  have h1 : (ZLC.toF (cw.plugs.getD i (LC.cst 0))).eval (sigmaW σ)
      = (ZLC.toF (cx.plugs.getD i (LC.cst 0))).eval σ := by
    have hsw : sigmaW σ = fun v => (rhoF v).eval σ := rfl
    rw [hsw, ← LC.eval_bind, h]
  simpa only [Xark.Circuits.Rsa2048.pn, Call.lift, Call.env] using congrArg ZMod.val h1

theorem pn_transport {σ : ℕ → F} {cw cx : Call}
    (h : ∀ i, (ZLC.toF (cw.plugs.getD i (LC.cst 0))).bind rhoF
      = ZLC.toF (cx.plugs.getD i (LC.cst 0))) (i : ℕ) :
    Xark.Circuits.Rsa2048.pn cw (sigmaW σ) i = Xark.Circuits.Rsa2048.pn cx σ i :=
  pn_transport_at i (h i)

/-- The words readers' plug values are the new readers' (`n`'s and `sig`'s limbs). -/
theorem pn_reader_n {σ : ℕ → F} (i : ℕ) :
    Xark.Circuits.Rsa2048.pn (wcallAt 0) (sigmaW σ) i
      = Xark.Circuits.Rsa2048.pn (xcallAt 0) σ i :=
  pn_transport (cw := wcallAt 0) (cx := xcallAt 0)
    (fun i => plug_bind_getD (by decide +kernel) i) i

theorem pn_reader_s {σ : ℕ → F} (i : ℕ) :
    Xark.Circuits.Rsa2048.pn (wcallAt 1) (sigmaW σ) i
      = Xark.Circuits.Rsa2048.pn (xcallAt 1) σ i :=
  pn_transport (cw := wcallAt 1) (cx := xcallAt 1)
    (fun i => plug_bind_getD (by decide +kernel) i) i

/-- `wcallAt 40` (the first square): all 100 plugs (`a`, `m`, `q`, `r`). -/
theorem pn_square40 {σ : ℕ → F} (i : ℕ) :
    Xark.Circuits.Rsa2048.pn (wcallAt 40) (sigmaW σ) i
      = Xark.Circuits.Rsa2048.pn (xcallAt 11205) σ i :=
  pn_transport (cw := wcallAt 40) (cx := xcallAt 11205)
    (fun i => plug_bind_getD (by decide +kernel) i) i

/-- The terminal call's EM plug `100 + q` is the same number in both circuits. -/
theorem pn_final_em {σ : ℕ → F} {q : ℕ} (hq : q < 25) :
    Xark.Circuits.Rsa2048.pn (wcallAt 88) (sigmaW σ) (100 + q)
      = Xark.Circuits.Rsa2048.pn (xcallAt 11253) σ (100 + q) := by
  simp only [Xark.Circuits.Rsa2048.pn, Call.lift, Call.env]
  rw [Xark.Circuits.Rsa2048.wem_plug q hq, xem_plug q hq]
  exact congrArg ZMod.val (wemCanon_sigmaW σ q)

/-- The terminal call's first hundred plugs (the chain's limbs, q and r arrays). -/
theorem final_take100 :
    ((wcallAt 88).plugs.take 100).map (fun l => (ZLC.toF l).bind rhoF)
      = ((xcallAt 11253).plugs.take 100).map ZLC.toF := by
  decide +kernel

theorem pn_final_lt {σ : ℕ → F} {i : ℕ} (hi : i < 100) :
    Xark.Circuits.Rsa2048.pn (wcallAt 88) (sigmaW σ) i
      = Xark.Circuits.Rsa2048.pn (xcallAt 11253) σ i := by
  have h := plug_bind_getD final_take100 i
  rw [getD_take (wcallAt 88).plugs (LC.cst 0) hi,
    getD_take (xcallAt 11253).plugs (LC.cst 0) hi] at h
  exact pn_transport_at i h

end Xark.Circuits.Rsa2048Sha256Proof
