/-
Copyright (c) 2026 Blueshift Labs Limited. All rights reserved.
Released under the MIT license as described in the repository LICENSE.
Authors: Blueshift Labs Limited
-/
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.Transport
import Formal.Circuits.Rsa2048Pkcs1Sha256HashedProof.EmEq
import Formal.Circuits.Rsa2048Pkcs1Sha256.WordsEm

set_option linter.style.header false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- `xChainEm_lt_xChainN` compares `2^2040`-scale constants, past `norm_num`'s default cap.
set_option exponentiation.threshold 4096

/-!
# The `Rsa2048Pkcs1Sha256Hashed` circuit's 17×121 verification statement

`Transport.lean` proves that every satisfying assignment of the SHA-256 circuit induces
one of the words circuit (`sat_words`), so the words statement `w_verify_wide` applies to
`sigmaW σ`. This file restates it on `σ` itself: the chain's modulus, signature and
encoded message are the *new* circuit's limb values,

* `xChainN σ = val (limb (xcallAt 11205) σ 25)` (the first square's `m` array),
* `xSig σ = val (limb (xcallAt 11205) σ 0)` (its `a` array),
* `xChainEm σ = val (limb (xcallAt 11253) σ 100)` (the terminal call's `r` array),

and the transport of each is one `Finset.sum_congr` over the 25 limbs, using the
plug-value equalities of `Transport.lean` (`pn_square40`, `pn_final_em`). `val`/`limb`
are `Xark.Rsa.GroupedColumns.val` and `Xark.Circuits.Rsa2048Pkcs1Sha256.limb`.

`xchainEm_eq` (`EmEq.lean`) then rewrites the encoded message as the RFC 8017 prefix plus
the digest's integer, giving `x_chain_congruence_em`.

The congruence alone is not the check a verifier runs: it must also know that the encoded
message is the canonical residue, i.e. `EM < n` (otherwise `sig^65537` could agree with
`EM` only after adding a multiple of `n`). `xChainEm_lt_xChainN` supplies that — the
prefix's top byte is `0x00` and the digest adds less than `2^256` — so `x_verify_wide_full`
carries the bound and `x_end_to_end_canonical` states the RFC 8017 equation
`sig^65537 mod n = EM`, mirroring `Rsa2048Pkcs1Sha256.VerifyWide.rsa_verify_equation`.
-/

namespace Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof

open Xark.Circuit Xark.R1cs Xark.Template
open Xark.Circuits.Rsa2048Pkcs1Sha256 (pn pv limb wseg wcallAt)
open Xark.Rsa.GroupedColumns (val W)

/-! ## The three limb numbers the statement reads -/

/-- The chain's modulus: the first square's `m` array. -/
def xChainN (σ : ℕ → F) : ℤ := val (limb (xcallAt 11205) σ 25)

/-- The chain's signature: the first square's `a` array. -/
def xSig (σ : ℕ → F) : ℤ := val (limb (xcallAt 11205) σ 0)

/-- The chain's encoded message: the terminal call's `r` array. -/
def xChainEm (σ : ℕ → F) : ℤ := val (limb (xcallAt 11253) σ 100)

/-! ## The plug-value transport, limb by limb -/

theorem pv_of_pn {cw cx : Call} {σ : ℕ → F} {j : ℕ}
    (h : pn cw (sigmaW σ) j = pn cx σ j) : pv cw (sigmaW σ) j = pv cx σ j := by
  rw [Xark.Circuits.Rsa2048Pkcs1Sha256.pv_eq_pn, Xark.Circuits.Rsa2048Pkcs1Sha256.pv_eq_pn, h]

/-- A 25-limb window's value is unchanged when the plug values agree on it. -/
theorem val_limb_congr {σ : ℕ → F} (cw cx : Call) (off : ℕ)
    (h : ∀ i < 25, pv cw (sigmaW σ) (off + i) = pv cx σ (off + i)) :
    val (limb cw (sigmaW σ) off) = val (limb cx σ off) := by
  simp only [val, Xark.Circuits.Rsa2048Pkcs1Sha256.limb]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem wChainN_sigmaW (σ : ℕ → F) :
    Xark.Circuits.Rsa2048Pkcs1Sha256.wChainN (sigmaW σ) = xChainN σ :=
  val_limb_congr (wcallAt 40) (xcallAt 11205) 25
    (fun i _ => pv_of_pn (pn_square40 (25 + i)))

theorem wSig_sigmaW (σ : ℕ → F) :
    val (limb (wcallAt 40) (sigmaW σ) 0) = xSig σ :=
  val_limb_congr (wcallAt 40) (xcallAt 11205) 0
    (fun i _ => pv_of_pn (pn_square40 (0 + i)))

theorem wChainEm_sigmaW (σ : ℕ → F) :
    Xark.Circuits.Rsa2048Pkcs1Sha256.wChainEm (sigmaW σ) = xChainEm σ :=
  val_limb_congr (wcallAt 88) (xcallAt 11253) 100
    (fun i hi => pv_of_pn (pn_final_em (q := i) hi))

/-! ## The statement -/

/-- **The `Rsa2048Pkcs1Sha256Hashed` circuit's 17×121 verification statement.** `n` is 2048 bits,
`sig < n`, and the encoded message is `sig^65537 mod n` — on the new circuit's own
variables, by transport from the words circuit's `w_verify_wide`. -/
theorem x_verify_wide (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    2 ^ 2047 ≤ xChainN σ ∧ xChainN σ < 2 ^ 2048 ∧
      xSig σ < xChainN σ ∧
      xChainEm σ ≡ xSig σ ^ (2 ^ 16 + 1) [ZMOD xChainN σ] := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    Xark.Circuits.Rsa2048Pkcs1Sha256.w_verify_wide (sigmaW σ) (sat_words σ h)
  rw [wChainN_sigmaW] at h1 h2
  rw [wSig_sigmaW, wChainN_sigmaW] at h3
  rw [wChainEm_sigmaW, wSig_sigmaW, wChainN_sigmaW] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- **The encoded message is the RFC 8017 form of the digest bits**: `EM_PREFIX` plus the
256 digest bits' integer is `sig^65537 mod n`. -/
theorem x_chain_congruence_em (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    Xark.Rsa.Em.EM_PREFIX
        + ∑ j ∈ Finset.range 256, ((σ (xDigestBit j)).val : ℤ) * 2 ^ j
      ≡ xSig σ ^ (2 ^ 16 + 1) [ZMOD xChainN σ] := by
  have h4 := (x_verify_wide σ h).2.2.2
  have h5 : val (limb (xcallAt 11253) σ 100) ≡ xSig σ ^ (2 ^ 16 + 1) [ZMOD xChainN σ] := h4
  rw [xchainEm_eq σ h] at h5
  exact h5

/-! ## The canonical-residue bound: `EM < n` -/

/-- **The digest's integer is below `2^256`**: 256 bits at weights `2^0 … 2^255`. -/
theorem xDigestSum_lt (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    (∑ j ∈ Finset.range 256, xDigestBits σ j * 2 ^ j) < (2 : ℤ) ^ 256 := by
  have hle : (∑ j ∈ Finset.range 256, xDigestBits σ j * 2 ^ j)
      ≤ ∑ j ∈ Finset.range 256, ((2 : ℤ) ^ j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hb : xDigestBits σ j ≤ 1 := by
      have := Xark.Templates.Add32.isBit_val (xDigestBit_isBit σ h (Finset.mem_range.mp hj))
      change ((σ (xDigestBit j)).val : ℤ) ≤ 1
      exact_mod_cast this
    calc xDigestBits σ j * 2 ^ j ≤ 1 * 2 ^ j :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (2 : ℤ) ^ j := one_mul _
  have hgeo : (∑ j ∈ Finset.range 256, ((2 : ℤ) ^ j)) = (2 : ℤ) ^ 256 - 1 := by
    have h := Xark.Rsa.Chain.geom_sum 2 256
    simpa using h
  rw [hgeo] at hle
  have hpos : (0 : ℤ) < (2 : ℤ) ^ 256 := by positivity
  linarith

/-- **The encoded message is below the modulus.** `EM_PREFIX < 2^2040` (its leading byte is
`0x00`), the digest adds less than `2^256`, so `EM < 2^2041`, and the modulus is at least
`2^2047` (`x_verify_wide`'s first conjunct). Hence `EM` is the canonical residue of
`sig^65537`, not a shifted representative. -/
theorem xChainEm_lt_xChainN (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xChainEm σ < xChainN σ := by
  have he : xChainEm σ = Xark.Rsa.Em.EM_PREFIX
      + ∑ j ∈ Finset.range 256, xDigestBits σ j * 2 ^ j := xchainEm_eq σ h
  rw [he]
  have hd := xDigestSum_lt σ h
  have hp : Xark.Rsa.Em.EM_PREFIX < (2 : ℤ) ^ 2040 := by decide +kernel
  have h1 : (2 : ℤ) ^ 256 < (2 : ℤ) ^ 2040 := by norm_num
  have h2 : (2 : ℤ) ^ 2040 + (2 : ℤ) ^ 2040 = (2 : ℤ) ^ 2041 := by
    rw [pow_succ]
    ring
  have h3 : (2 : ℤ) ^ 2041 < (2 : ℤ) ^ 2047 := by norm_num
  have hn := (x_verify_wide σ h).1
  linarith

/-- **The full verification statement.** `n` is 2048 bits, `sig` and the encoded message
are below it, and the encoded message is `sig^65537 mod n` — `x_verify_wide` plus the
`EM < n` bound. -/
theorem x_verify_wide_full (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    2 ^ 2047 ≤ xChainN σ ∧ xChainN σ < 2 ^ 2048 ∧ xSig σ < xChainN σ ∧
      xChainEm σ < xChainN σ ∧ xChainEm σ ≡ xSig σ ^ (2 ^ 16 + 1) [ZMOD xChainN σ] := by
  obtain ⟨h1, h2, h3, h4⟩ := x_verify_wide σ h
  exact ⟨h1, h2, h3, xChainEm_lt_xChainN σ h, h4⟩

/-- **The standard verification equation.** Because `0 ≤ EM < n`, the congruence is an
equality of the canonical residue: `sig^65537 mod n` *is* the RFC 8017 encoded message.
This is the check a PKCS#1 verifier runs, the analogue of
`Rsa2048Pkcs1Sha256.VerifyWide.rsa_verify_equation`. -/
theorem x_end_to_end_canonical (σ : ℕ → F) (h : Sat Rsa2048Pkcs1Sha256Hashed.circuit σ) :
    xSig σ ^ (2 ^ 16 + 1) % xChainN σ = xChainEm σ := by
  have hc : xChainEm σ ≡ xSig σ ^ (2 ^ 16 + 1) [ZMOD xChainN σ] :=
    (x_verify_wide σ h).2.2.2
  have hc' : xChainEm σ % xChainN σ = xSig σ ^ (2 ^ 16 + 1) % xChainN σ := by
    simpa [Int.ModEq] using hc
  have hlt := xChainEm_lt_xChainN σ h
  have he : xChainEm σ = Xark.Rsa.Em.EM_PREFIX
      + ∑ j ∈ Finset.range 256, xDigestBits σ j * 2 ^ j := xchainEm_eq σ h
  have hp : (0 : ℤ) < Xark.Rsa.Em.EM_PREFIX := by decide +kernel
  have hd : 0 ≤ ∑ j ∈ Finset.range 256, xDigestBits σ j * 2 ^ j :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by norm_num) _)
  have h0 : 0 ≤ xChainEm σ := by rw [he]; linarith
  have hmod : xChainEm σ % xChainN σ = xChainEm σ := Int.emod_eq_of_lt h0 hlt
  exact hc'.symm.trans hmod

end Xark.Circuits.Rsa2048Pkcs1Sha256HashedProof
