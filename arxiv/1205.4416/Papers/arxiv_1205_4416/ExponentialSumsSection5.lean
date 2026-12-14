/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Papers.arxiv_1205_4416.ExponentialSums
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Exact Quadratic Sum Evaluation & Pair Exponential Sum Bound (Lemma 5.7)

Formalizes the prime-modulus evaluation `eq:SfEval` (`Apoll19.tex:2566`) of the two-variable
quadratic exponential sum `expSumQuad` and the prime-modulus case of **Lemma 5.7**
(`eq:modBndaNeqAp`, `Apoll19.tex:2642`) for the averaged pair exponential sum
`pairExpSum` ($\mathcal{S}(p, p, f, f', n, m, n', m'; u_0)$) using `kloosterman_prime_bound`
from `ExponentialSums.lean` and `ZMod.quadGaussSum_prime` from `PaperLib`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

private lemma addCharMod_eq_stdAddChar (q : ℕ) [NeZero q] (x : ℤ) :
    addCharMod q x = ZMod.stdAddChar (x : ZMod q) := by
  rw [ZMod.stdAddChar_coe, addCharMod]

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hp_ge := Fact.out (p := p.Prime).two_le
  omega

private lemma sum_stdAddChar_quad_linear {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {c : ZMod p} (hc : c ≠ 0) (d : ZMod p) :
    ∑ x : ZMod p, ZMod.stdAddChar (c * x ^ 2 + d * x) =
      ZMod.stdAddChar (-(d ^ 2 * (4 * c)⁻¹)) * ZMod.quadGaussSum (c.val : ℤ) p := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h2c : 2 * c ≠ 0 := mul_ne_zero h2 hc
  have h4c : 4 * c ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this, mul_assoc]
    exact mul_ne_zero h2 h2c
  let s : ZMod p := d * (2 * c)⁻¹
  have hshift : ∑ x : ZMod p, ZMod.stdAddChar (c * x ^ 2 + d * x) =
      ∑ y : ZMod p, ZMod.stdAddChar (c * (y - s) ^ 2 + d * (y - s)) :=
    (Fintype.sum_equiv (Equiv.subRight s) _ _ (fun _ ↦ rfl)).symm
  rw [hshift]
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have hpoly : ∀ y : ZMod p,
      c * (y - s) ^ 2 + d * (y - s) = -(d ^ 2 * (4 * c)⁻¹) + c * y ^ 2 := by
    intro y
    dsimp [s]
    field_simp [h2, h4, hc, h2c, h4c]
    ring
  simp_rw [hpoly, AddChar.map_add_eq_mul, ← Finset.mul_sum]
  congr 1
  rw [ZMod.quadGaussSum_eq_sum_stdAddChar (c.val : ℤ) p]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma sum_stdAddChar_linear {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∑ x : ZMod p, ZMod.stdAddChar (a * x) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, Finset.sum_const, Finset.card_univ, ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hmul : ∑ x : ZMod p, ZMod.stdAddChar (a * x) = ∑ y : ZMod p, ZMod.stdAddChar y :=
      Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ ↦ rfl)
    rw [hmul]
    have hne : ZMod.stdAddChar (1 : ZMod p) ≠ 1 := by
      intro heq
      have hadd : addCharMod p 1 = 1 := by
        simpa [addCharMod_eq_stdAddChar] using heq
      rw [addCharMod, Complex.exp_eq_one_iff] at hadd
      rcases hadd with ⟨k, hk⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out (p := p.Prime).pos)
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Fact.out (p := p.Prime).two_le
      have hre : 2 * Real.pi / (p : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have hk' : (↑(2 * Real.pi / (p : ℝ)) * Complex.I : ℂ) =
            ↑((k : ℝ) * (2 * Real.pi)) * Complex.I := by
          convert hk using 1 <;> push_cast <;> ring
        have := congrArg Complex.im hk'
        simpa [Complex.mul_I_im] using this
      have hk_eq : (k : ℝ) = 1 / (p : ℝ) := by
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        field_simp [hpi, hp_pos.ne'] at hre ⊢
        linarith
      have h0 : (0 : ℝ) < (k : ℝ) := by rw [hk_eq]; positivity
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by
        rw [hk_eq, Int.cast_one, div_lt_one hp_pos]
        linarith
      have hk0 : (0 : ℤ) < k := Int.cast_pos.mp h0
      have hk1 : k < 1 := Int.cast_lt.mp h1
      omega
    have hshift : ZMod.stdAddChar (1 : ZMod p) * ∑ y : ZMod p, ZMod.stdAddChar y =
        ∑ y : ZMod p, ZMod.stdAddChar y := by
      rw [Finset.mul_sum]
      simp_rw [← AddChar.map_add_eq_mul]
      exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ (fun _ ↦ rfl)
    have hzero : (ZMod.stdAddChar (1 : ZMod p) - 1) * ∑ y : ZMod p, ZMod.stdAddChar y = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Exact evaluation (`eq:SfEval`, `Apoll19.tex:2566`) of `expSumQuad A B C p r n m` for an odd
prime `p` with `p ∤ r` and `p ∤ C` in the non-degenerate case `p ∤ (A * C - B ^ 2)`. -/
theorem expSumQuad_prime_nondeg {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (A B C r n m : ℤ) (hr : (r : ZMod p) ≠ 0) (hC : (C : ZMod p) ≠ 0)
    (hdet : ((A * C - B ^ 2 : ℤ) : ZMod p) ≠ 0) :
    let rZ : ZMod p := (r : ZMod p)
    let CZ : ZMod p := (C : ZMod p)
    let BZ : ZMod p := (B : ZMod p)
    let nZ : ZMod p := (n : ZMod p)
    let mZ : ZMod p := (m : ZMod p)
    let ΔZ : ZMod p := ((A * C - B ^ 2 : ℤ) : ZMod p)
    let c₁ : ZMod p := rZ * CZ
    let c₂ : ZMod p := rZ * ΔZ * CZ⁻¹
    expSumQuad A B C p r n m =
      (1 / (p : ℂ) ^ 2) *
        ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹) -
          (nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂)⁻¹) *
        ZMod.quadGaussSum (c₁.val : ℤ) p * ZMod.quadGaussSum (c₂.val : ℤ) p := by
  intro rZ CZ BZ nZ mZ ΔZ c₁ c₂
  have hc₁ : c₁ ≠ 0 := mul_ne_zero hr hC
  have hc₂ : c₂ ≠ 0 := mul_ne_zero (mul_ne_zero hr hdet) (inv_ne_zero hC)
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have h4c₁ : 4 * c₁ ≠ 0 := mul_ne_zero h4 hc₁
  unfold expSumQuad
  simp_rw [addCharMod_eq_stdAddChar]
  have hfin : ∀ g : ZMod p → ℂ, ∑ k ∈ Finset.range p, g (k : ZMod p) = ∑ k : ZMod p, g k := by
    intro g
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun (i : Fin p) _ ↦ (i : ZMod p)) (by simp)
      (fun a _ b _ h ↦ ?_)
      (fun b _ ↦ ⟨⟨b.val, ZMod.val_lt b⟩, Finset.mem_univ _, by simp⟩)
      (fun a _ ↦ rfl)
    exact Fin.ext (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using congrArg ZMod.val h)
  have hsum_eq :
      ∑ k ∈ Finset.range p, ∑ ℓ ∈ Finset.range p,
        ZMod.stdAddChar
          (((r * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2) +
              n * (k : ℤ) + m * (ℓ : ℤ) : ℤ) : ZMod p)) =
      ∑ k : ZMod p, ∑ ℓ : ZMod p,
        ZMod.stdAddChar (rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * ℓ + CZ * ℓ ^ 2) +
          nZ * k + mZ * ℓ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    rw [hfin (fun k : ZMod p ↦ ∑ ℓ ∈ Finset.range p, ZMod.stdAddChar
      (rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * (ℓ : ZMod p) + CZ * (ℓ : ZMod p) ^ 2) +
        nZ * k + mZ * (ℓ : ZMod p)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact hfin (fun ℓ : ZMod p ↦ ZMod.stdAddChar
      (rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * ℓ + CZ * ℓ ^ 2) + nZ * k + mZ * ℓ))
  rw [hsum_eq]
  have hinner : ∀ k : ZMod p,
      ∑ ℓ : ZMod p,
        ZMod.stdAddChar (rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * ℓ + CZ * ℓ ^ 2) +
          nZ * k + mZ * ℓ) =
      ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹)) * ZMod.quadGaussSum (c₁.val : ℤ) p *
        ZMod.stdAddChar (c₂ * k ^ 2 + (nZ - BZ * CZ⁻¹ * mZ) * k) := by
    intro k
    have hsplit : ∀ ℓ : ZMod p,
        rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * ℓ + CZ * ℓ ^ 2) + nZ * k + mZ * ℓ =
        (rZ * (A : ZMod p) * k ^ 2 + nZ * k) +
          (c₁ * ℓ ^ 2 + (2 * rZ * BZ * k + mZ) * ℓ) := by
      intro ℓ; dsimp [c₁]; ring
    simp_rw [hsplit]
    have hsplit2 : ∑ ℓ : ZMod p,
        ZMod.stdAddChar ((rZ * (A : ZMod p) * k ^ 2 + nZ * k) +
          (c₁ * ℓ ^ 2 + (2 * rZ * BZ * k + mZ) * ℓ)) =
        ZMod.stdAddChar (rZ * (A : ZMod p) * k ^ 2 + nZ * k) *
          ∑ ℓ : ZMod p, ZMod.stdAddChar (c₁ * ℓ ^ 2 + (2 * rZ * BZ * k + mZ) * ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ AddChar.map_add_eq_mul _ _ _
    rw [hsplit2, sum_stdAddChar_quad_linear hp2 hc₁]
    have hquad_d :
        (rZ * (A : ZMod p) * k ^ 2 + nZ * k) +
          -((2 * rZ * BZ * k + mZ) ^ 2 * (4 * c₁)⁻¹) =
        -(mZ ^ 2 * (4 * c₁)⁻¹) + (c₂ * k ^ 2 + (nZ - BZ * CZ⁻¹ * mZ) * k) := by
      have hrZ : rZ ≠ 0 := hr
      have hCZ : CZ ≠ 0 := hC
      dsimp [c₁, c₂, ΔZ, BZ, CZ]
      push_cast
      field_simp [hrZ, hCZ, h2, h4, hc₁, h4c₁]
      ring
    calc ZMod.stdAddChar (rZ * (A : ZMod p) * k ^ 2 + nZ * k) *
          (ZMod.stdAddChar (-((2 * rZ * BZ * k + mZ) ^ 2 * (4 * c₁)⁻¹)) *
            ZMod.quadGaussSum (c₁.val : ℤ) p)
        = ZMod.stdAddChar ((rZ * (A : ZMod p) * k ^ 2 + nZ * k) +
            -((2 * rZ * BZ * k + mZ) ^ 2 * (4 * c₁)⁻¹)) *
            ZMod.quadGaussSum (c₁.val : ℤ) p := by
          rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      _ = ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹) +
            (c₂ * k ^ 2 + (nZ - BZ * CZ⁻¹ * mZ) * k)) *
            ZMod.quadGaussSum (c₁.val : ℤ) p := by rw [hquad_d]
      _ = ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹)) * ZMod.quadGaussSum (c₁.val : ℤ) p *
            ZMod.stdAddChar (c₂ * k ^ 2 + (nZ - BZ * CZ⁻¹ * mZ) * k) := by
          rw [AddChar.map_add_eq_mul]; ring
  simp_rw [hinner, ← Finset.mul_sum, sum_stdAddChar_quad_linear hp2 hc₂]
  have hsub : -(mZ ^ 2 * (4 * c₁)⁻¹) + -((nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂)⁻¹) =
      -(mZ ^ 2 * (4 * c₁)⁻¹) - (nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂)⁻¹ := by ring
  have hchar : ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹)) *
        ZMod.stdAddChar (-((nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂)⁻¹)) =
      ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹) - (nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂)⁻¹) := by
    rw [← AddChar.map_add_eq_mul, hsub]
  calc (1 / (p : ℂ) ^ 2) *
        (ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹)) * ZMod.quadGaussSum (c₁.val : ℤ) p *
          (ZMod.stdAddChar (-((nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂)⁻¹)) *
            ZMod.quadGaussSum (c₂.val : ℤ) p))
      = (1 / (p : ℂ) ^ 2) *
          (ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹)) *
            ZMod.stdAddChar (-((nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂)⁻¹))) *
          ZMod.quadGaussSum (c₁.val : ℤ) p * ZMod.quadGaussSum (c₂.val : ℤ) p := by ring
    _ = (1 / (p : ℂ) ^ 2) *
          ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹) - (nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂)⁻¹) *
          ZMod.quadGaussSum (c₁.val : ℤ) p * ZMod.quadGaussSum (c₂.val : ℤ) p := by
        rw [hchar]

/-- Exact evaluation (`eq:SfEval`, `Apoll19.tex:2566`) of `expSumQuad A B C p r n m` for an odd
prime `p` with `p ∤ r` and `p ∤ C` in the degenerate case `p ∣ (A * C - B ^ 2)`. -/
theorem expSumQuad_prime_deg {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (A B C r n m : ℤ) (hr : (r : ZMod p) ≠ 0) (hC : (C : ZMod p) ≠ 0)
    (hdet : ((A * C - B ^ 2 : ℤ) : ZMod p) = 0) :
    let rZ : ZMod p := (r : ZMod p)
    let CZ : ZMod p := (C : ZMod p)
    let BZ : ZMod p := (B : ZMod p)
    let nZ : ZMod p := (n : ZMod p)
    let mZ : ZMod p := (m : ZMod p)
    let c₁ : ZMod p := rZ * CZ
    expSumQuad A B C p r n m =
      if CZ * nZ = BZ * mZ then
        (1 / (p : ℂ)) * ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹)) *
          ZMod.quadGaussSum (c₁.val : ℤ) p
      else 0 := by
  intro rZ CZ BZ nZ mZ c₁
  have hc₁ : c₁ ≠ 0 := mul_ne_zero hr hC
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have h4c₁ : 4 * c₁ ≠ 0 := mul_ne_zero h4 hc₁
  unfold expSumQuad
  simp_rw [addCharMod_eq_stdAddChar]
  have hfin : ∀ g : ZMod p → ℂ, ∑ k ∈ Finset.range p, g (k : ZMod p) = ∑ k : ZMod p, g k := by
    intro g
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun (i : Fin p) _ ↦ (i : ZMod p)) (by simp)
      (fun a _ b _ h ↦ ?_)
      (fun b _ ↦ ⟨⟨b.val, ZMod.val_lt b⟩, Finset.mem_univ _, by simp⟩)
      (fun a _ ↦ rfl)
    exact Fin.ext (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using congrArg ZMod.val h)
  have hsum_eq :
      ∑ k ∈ Finset.range p, ∑ ℓ ∈ Finset.range p,
        ZMod.stdAddChar
          (((r * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2) +
              n * (k : ℤ) + m * (ℓ : ℤ) : ℤ) : ZMod p)) =
      ∑ k : ZMod p, ∑ ℓ : ZMod p,
        ZMod.stdAddChar (rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * ℓ + CZ * ℓ ^ 2) +
          nZ * k + mZ * ℓ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    rw [hfin (fun k : ZMod p ↦ ∑ ℓ ∈ Finset.range p, ZMod.stdAddChar
      (rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * (ℓ : ZMod p) + CZ * (ℓ : ZMod p) ^ 2) +
        nZ * k + mZ * (ℓ : ZMod p)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact hfin (fun ℓ : ZMod p ↦ ZMod.stdAddChar
      (rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * ℓ + CZ * ℓ ^ 2) + nZ * k + mZ * ℓ))
  rw [hsum_eq]
  have hinner : ∀ k : ZMod p,
      ∑ ℓ : ZMod p,
        ZMod.stdAddChar (rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * ℓ + CZ * ℓ ^ 2) +
          nZ * k + mZ * ℓ) =
      ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹)) * ZMod.quadGaussSum (c₁.val : ℤ) p *
        ZMod.stdAddChar ((nZ - BZ * CZ⁻¹ * mZ) * k) := by
    intro k
    have hsplit : ∀ ℓ : ZMod p,
        rZ * ((A : ZMod p) * k ^ 2 + 2 * BZ * k * ℓ + CZ * ℓ ^ 2) + nZ * k + mZ * ℓ =
        (rZ * (A : ZMod p) * k ^ 2 + nZ * k) +
          (c₁ * ℓ ^ 2 + (2 * rZ * BZ * k + mZ) * ℓ) := by
      intro ℓ; dsimp [c₁]; ring
    simp_rw [hsplit]
    have hsplit2 : ∑ ℓ : ZMod p,
        ZMod.stdAddChar ((rZ * (A : ZMod p) * k ^ 2 + nZ * k) +
          (c₁ * ℓ ^ 2 + (2 * rZ * BZ * k + mZ) * ℓ)) =
        ZMod.stdAddChar (rZ * (A : ZMod p) * k ^ 2 + nZ * k) *
          ∑ ℓ : ZMod p, ZMod.stdAddChar (c₁ * ℓ ^ 2 + (2 * rZ * BZ * k + mZ) * ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ AddChar.map_add_eq_mul _ _ _
    rw [hsplit2, sum_stdAddChar_quad_linear hp2 hc₁]
    have hdetZ : (A : ZMod p) * CZ - BZ ^ 2 = 0 := by
      simpa [BZ, CZ] using hdet
    have hquad_d :
        (rZ * (A : ZMod p) * k ^ 2 + nZ * k) +
          -((2 * rZ * BZ * k + mZ) ^ 2 * (4 * c₁)⁻¹) =
        -(mZ ^ 2 * (4 * c₁)⁻¹) + (nZ - BZ * CZ⁻¹ * mZ) * k := by
      have hrZ : rZ ≠ 0 := hr
      have hCZ : CZ ≠ 0 := hC
      have hAC' : (A : ZMod p) * (C : ZMod p) - (B : ZMod p) ^ 2 = 0 := hdetZ
      have hterm : rZ * (A : ZMod p) * k ^ 2 -
          (2 * rZ * (B : ZMod p) * k) ^ 2 * (4 * (rZ * (C : ZMod p)))⁻¹ = 0 := by
        calc rZ * (A : ZMod p) * k ^ 2 -
              (2 * rZ * (B : ZMod p) * k) ^ 2 * (4 * (rZ * (C : ZMod p)))⁻¹
            = rZ * k ^ 2 * ((A : ZMod p) * (C : ZMod p) - (B : ZMod p) ^ 2) *
                (C : ZMod p)⁻¹ := by
              field_simp [hrZ, hCZ, h2, h4]; ring
          _ = 0 := by rw [hAC', mul_zero, zero_mul]
      calc rZ * (A : ZMod p) * k ^ 2 + nZ * k +
            -((2 * rZ * (B : ZMod p) * k + mZ) ^ 2 * (4 * (rZ * (C : ZMod p)))⁻¹)
          = (rZ * (A : ZMod p) * k ^ 2 -
              (2 * rZ * (B : ZMod p) * k) ^ 2 * (4 * (rZ * (C : ZMod p)))⁻¹) +
            (-(mZ ^ 2 * (4 * (rZ * (C : ZMod p)))⁻¹) +
              (nZ - (B : ZMod p) * (C : ZMod p)⁻¹ * mZ) * k) := by
            field_simp [hrZ, hCZ, h2, h4]; ring
        _ = -(mZ ^ 2 * (4 * (rZ * (C : ZMod p)))⁻¹) +
              (nZ - (B : ZMod p) * (C : ZMod p)⁻¹ * mZ) * k := by
            rw [hterm, zero_add]
    calc ZMod.stdAddChar (rZ * (A : ZMod p) * k ^ 2 + nZ * k) *
          (ZMod.stdAddChar (-((2 * rZ * BZ * k + mZ) ^ 2 * (4 * c₁)⁻¹)) *
            ZMod.quadGaussSum (c₁.val : ℤ) p)
        = ZMod.stdAddChar ((rZ * (A : ZMod p) * k ^ 2 + nZ * k) +
            -((2 * rZ * BZ * k + mZ) ^ 2 * (4 * c₁)⁻¹)) *
            ZMod.quadGaussSum (c₁.val : ℤ) p := by
          rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      _ = ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹) + (nZ - BZ * CZ⁻¹ * mZ) * k) *
            ZMod.quadGaussSum (c₁.val : ℤ) p := by rw [hquad_d]
      _ = ZMod.stdAddChar (-(mZ ^ 2 * (4 * c₁)⁻¹)) * ZMod.quadGaussSum (c₁.val : ℤ) p *
            ZMod.stdAddChar ((nZ - BZ * CZ⁻¹ * mZ) * k) := by
          rw [AddChar.map_add_eq_mul]; ring
  simp_rw [hinner, ← Finset.mul_sum, sum_stdAddChar_linear]
  have hcond : (nZ - BZ * CZ⁻¹ * mZ = 0) ↔ (CZ * nZ = BZ * mZ) := by
    have hCZ : CZ ≠ 0 := hC
    constructor
    · intro h
      have := congrArg (CZ * ·) (sub_eq_zero.mp h)
      field_simp [hCZ] at this
      linear_combination this
    · intro h
      apply sub_eq_zero.mpr
      field_simp [hCZ]
      linear_combination h
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime).ne_zero)
  by_cases hcong : CZ * nZ = BZ * mZ
  · have h0 : nZ - BZ * CZ⁻¹ * mZ = 0 := hcond.mpr hcong
    simp only [h0, hcong, ↓reduceIte]
    field_simp [hpC]
  · have h0 : nZ - BZ * CZ⁻¹ * mZ ≠ 0 := mt hcond.mp hcong
    simp [h0, hcong]

private lemma kloostermanSum_zero_right {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (χ : ZMod p → ℂ)
    (hχ_cases : (∀ x : ZMod p, χ x = 1) ∨
      (∀ x : ZMod p, χ x = (legendreSym p (x.val : ℤ) : ℂ)))
    {a : ZMod p} (ha : a ≠ 0) :
    ‖kloostermanSum p χ a 0‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hp34_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hp12_le_34 : Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  unfold kloostermanSum
  simp only [zero_mul, add_zero]
  have hchar : ∀ x : ZMod p, addCharMod p ((a * x).val : ℤ) = ZMod.stdAddChar (a * x) := by
    intro x
    rw [addCharMod_eq_stdAddChar, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [hchar]
  rcases hχ_cases with htriv | hleg
  · have hsum : ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0),
        χ x * ZMod.stdAddChar (a * x) = -1 := by
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0),
          χ x * ZMod.stdAddChar (a * x) =
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0), ZMod.stdAddChar (a * x) :=
        Finset.sum_congr rfl fun x _ ↦ by simp [htriv x]
      rw [h1]
      have hsplit : ∑ x : ZMod p, ZMod.stdAddChar (a * x) =
          ZMod.stdAddChar (a * 0) +
            ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0), ZMod.stdAddChar (a * x) := by
        rw [← Finset.add_sum_erase Finset.univ (fun x ↦ ZMod.stdAddChar (a * x))
          (Finset.mem_univ (0 : ZMod p))]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp [Finset.mem_erase, Finset.mem_filter]
      have hlin := sum_stdAddChar_linear a
      simp only [ha, ↓reduceIte] at hlin
      rw [hlin, mul_zero, AddChar.map_zero_eq_one] at hsplit
      linear_combination -hsplit
    rw [hsum, norm_neg, norm_one]
    linarith
  · have hsum : ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0),
        χ x * ZMod.stdAddChar (a * x) =
        (legendreSym p (a.val : ℤ) : ℂ) * Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) := by
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0),
          χ x * ZMod.stdAddChar (a * x) =
          ∑ x : ZMod p, (legendreSym p (x.val : ℤ) : ℂ) * ZMod.stdAddChar (a * x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod p ↦ x ≠ 0)
          (fun x : ZMod p ↦ (legendreSym p (x.val : ℤ) : ℂ) * ZMod.stdAddChar (a * x))]
        have hzero : ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ ¬x ≠ 0),
            (legendreSym p (x.val : ℤ) : ℂ) * ZMod.stdAddChar (a * x) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx0 : x = 0 := by simpa using (Finset.mem_filter.mp hx).2
          subst hx0
          simp [legendreSym]
        rw [hzero, add_zero]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hleg x]
      rw [h1]
      have ha_int : ((a.val : ℤ) : ZMod p) ≠ 0 := by
        simpa [ZMod.natCast_zmod_val] using ha
      simpa [ZMod.natCast_zmod_val] using ZMod.sum_legendreSym_mul_stdAddChar_prime_eq hp2 ha_int
    rw [hsum, norm_mul, norm_mul, Complex.norm_pow, Complex.norm_I, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hleg_norm : ‖(legendreSym p (a.val : ℤ) : ℂ)‖ ≤ 1 := by
      have ha_int : ((a.val : ℤ) : ZMod p) ≠ 0 := by
        simpa [ZMod.natCast_zmod_val] using ha
      have hsq : (legendreSym p (a.val : ℤ) : ℂ) ^ 2 = 1 := by
        have h1 : quadraticChar (ZMod p) ((a.val : ℤ) : ZMod p) ^ 2 = 1 :=
          quadraticChar_sq_one ha_int
        have h2 : legendreSym p (a.val : ℤ) ^ 2 = 1 := h1
        exact_mod_cast h2
      have hnorm_sq : ‖(legendreSym p (a.val : ℤ) : ℂ)‖ ^ 2 = 1 := by
        rw [← norm_pow, hsq, norm_one]
      nlinarith [norm_nonneg (legendreSym p (a.val : ℤ) : ℂ)]
    calc ‖(legendreSym p (a.val : ℤ) : ℂ)‖ * Real.sqrt (p : ℝ)
        ≤ 1 * Real.sqrt (p : ℝ) := by gcongr
      _ = Real.sqrt (p : ℝ) := one_mul _
      _ ≤ (p : ℝ) ^ (3 / 4 : ℝ) := hp12_le_34
      _ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by linarith [hp12_le_34, Real.sqrt_nonneg (p : ℝ)]

/-- The averaged pair exponential sum $\mathcal{S}(q, q_0, f, f', n, m, n', m'; u_0)$ from
`(eq:cSdef)` (`Apoll19.tex:2624`). -/
@[expose] noncomputable def pairExpSum (q q₀ : ℕ)
    (A B C a A' B' C' a' n m n' m' u₀ : ℤ) : ℂ :=
  ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
    expSumQuad A B C q₀ ((r : ℤ) * u₀) n m *
      starRingEnd ℂ (expSumQuad A' B' C' q₀ ((r : ℤ) * u₀) n' m') *
      addCharMod q ((r : ℤ) * (a' - a))

private lemma legendreSym_zmod_mul {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    legendreSym p ((x * y).val : ℤ) = legendreSym p (x.val : ℤ) * legendreSym p (y.val : ℤ) := by
  change quadraticChar (ZMod p) (((x * y).val : ℤ) : ZMod p) =
    quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p) *
      quadraticChar (ZMod p) ((y.val : ℤ) : ZMod p)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, map_mul]

private lemma norm_legendreSym_le_one (p : ℕ) [Fact p.Prime] (x : ℤ) :
    ‖(legendreSym p x : ℂ)‖ ≤ 1 := by
  by_cases hx : (x : ZMod p) = 0
  · have h0 : legendreSym p x = 0 := by
      change quadraticChar (ZMod p) (x : ZMod p) = 0
      simp [hx]
    simp [h0]
  · have hsq : (legendreSym p x : ℂ) ^ 2 = 1 := by
      have h1 : quadraticChar (ZMod p) (x : ZMod p) ^ 2 = 1 := quadraticChar_sq_one hx
      have h1' : legendreSym p x ^ 2 = 1 := h1
      exact_mod_cast h1'
    have hnorm_sq : ‖(legendreSym p x : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, norm_one]
    nlinarith [norm_nonneg (legendreSym p x : ℂ)]

private lemma norm_legendreSym_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    ‖(legendreSym p (x.val : ℤ) : ℂ)‖ = 1 := by
  have hx_int : ((x.val : ℤ) : ZMod p) ≠ 0 := by
    simpa [ZMod.natCast_zmod_val] using hx
  have hsq : (legendreSym p (x.val : ℤ) : ℂ) ^ 2 = 1 := by
    have h1 : quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p) ^ 2 = 1 := quadraticChar_sq_one hx_int
    have h1' : legendreSym p (x.val : ℤ) ^ 2 = 1 := h1
    exact_mod_cast h1'
  have hnorm_sq : ‖(legendreSym p (x.val : ℤ) : ℂ)‖ ^ 2 = 1 := by
    rw [← norm_pow, hsq, norm_one]
  nlinarith [norm_nonneg (legendreSym p (x.val : ℤ) : ℂ)]

private lemma legendreSym_sq_one_zmod {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (legendreSym p (x.val : ℤ) : ℂ) * (legendreSym p (x.val : ℤ) : ℂ) = 1 := by
  have hx_int : ((x.val : ℤ) : ZMod p) ≠ 0 := by
    simpa [ZMod.natCast_zmod_val] using hx
  have h1 : quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p) ^ 2 = 1 := quadraticChar_sq_one hx_int
  have h1' : legendreSym p (x.val : ℤ) ^ 2 = 1 := h1
  have h2 : (legendreSym p (x.val : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast h1'
  simpa [sq] using h2

private lemma expSumQuad_prime_kloosterman_form {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (A B C a n m u₀ : ℤ) (hu : (u₀ : ZMod p) ≠ 0) (hC : (C : ZMod p) ≠ 0)
    (hdet_eq : ((a : ZMod p) = 0) ↔ (((A * C - B ^ 2 : ℤ) : ZMod p) = 0)) :
    ∃ (pref : ℂ) (α : ZMod p) (isLeg : Bool),
      ‖pref‖ ≤ (Nat.gcd (a ^ 2).natAbs p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ∧
      ∀ rZ : ZMod p, rZ ≠ 0 →
        expSumQuad A B C p ((rZ.val : ℤ) * u₀) n m =
          pref * (if isLeg then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) *
            ZMod.stdAddChar (α * rZ⁻¹) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  let uZ : ZMod p := (u₀ : ZMod p)
  let CZ : ZMod p := (C : ZMod p)
  let BZ : ZMod p := (B : ZMod p)
  let nZ : ZMod p := (n : ZMod p)
  let mZ : ZMod p := (m : ZMod p)
  let ΔZ : ZMod p := ((A * C - B ^ 2 : ℤ) : ZMod p)
  by_cases ha : (a : ZMod p) = 0
  · have hdet : ΔZ = 0 := hdet_eq.mp ha
    have hgcd : Nat.gcd (a ^ 2).natAbs p = p := by
      have hp_dvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
      have hp_dvd2 : p ∣ (a ^ 2).natAbs := by
        rw [← Int.natCast_dvd]
        simpa [sq] using dvd_mul_of_dvd_left hp_dvd a
      exact Nat.gcd_eq_right hp_dvd2
    by_cases hcong : CZ * nZ = BZ * mZ
    · let c₀ : ZMod p := uZ * CZ
      have hc₀ : c₀ ≠ 0 := mul_ne_zero hu hC
      let pref : ℂ := (1 / (p : ℂ)) * (legendreSym p (c₀.val : ℤ) : ℂ) *
        Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ)
      refine ⟨pref, -(mZ ^ 2 * (4 * c₀)⁻¹), true, ?_, ?_⟩
      · rw [hgcd]
        have hleg : ‖(legendreSym p (c₀.val : ℤ) : ℂ)‖ ≤ 1 :=
          norm_legendreSym_le_one p (c₀.val : ℤ)
        have hnorm : ‖pref‖ ≤ Real.sqrt (p : ℝ) / (p : ℝ) := by
          dsimp [pref]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_div, norm_one,
            Complex.norm_natCast, Complex.norm_pow, Complex.norm_I, one_pow, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc (1 / (p : ℝ)) * ‖(legendreSym p (c₀.val : ℤ) : ℂ)‖ * Real.sqrt (p : ℝ)
              ≤ (1 / (p : ℝ)) * 1 * Real.sqrt (p : ℝ) := by gcongr
            _ = Real.sqrt (p : ℝ) / (p : ℝ) := by ring
        simpa [Real.sqrt_eq_rpow] using hnorm
      · intro rZ hrZ
        have hru : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) ≠ 0 := by
          rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
          exact mul_ne_zero hrZ hu
        rw [expSumQuad_prime_deg hp2 A B C ((rZ.val : ℤ) * u₀) n m hru hC hdet]
        have hcong' : (C : ZMod p) * (n : ZMod p) = (B : ZMod p) * (m : ZMod p) := hcong
        simp only [hcong', ↓reduceIte]
        have hru_eq : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) * CZ = rZ * c₀ := by
          rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
          dsimp [c₀, uZ, CZ]; ring
        have hc_int : (((rZ * c₀).val : ℤ) : ZMod p) ≠ 0 := by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          exact mul_ne_zero hrZ hc₀
        rw [hru_eq, ZMod.quadGaussSum_prime hp2 hc_int]
        have hleg_mul : (legendreSym p ((rZ * c₀).val : ℤ) : ℂ) =
            (legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₀.val : ℤ) : ℂ) := by
          rw [legendreSym_zmod_mul]; push_cast; rfl
        rw [hleg_mul]
        have harg : -(mZ ^ 2 * (4 * (rZ * c₀))⁻¹) = -(mZ ^ 2 * (4 * c₀)⁻¹) * rZ⁻¹ := by
          ring_nf
        rw [harg]
        dsimp [pref]
        ring
    · refine ⟨0, 0, false, by simp only [norm_zero]; positivity, ?_⟩
      intro rZ hrZ
      have hru : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact mul_ne_zero hrZ hu
      rw [expSumQuad_prime_deg hp2 A B C ((rZ.val : ℤ) * u₀) n m hru hC hdet]
      have hcong' : (C : ZMod p) * (n : ZMod p) ≠ (B : ZMod p) * (m : ZMod p) := hcong
      simp [hcong']
  · have hdet : ΔZ ≠ 0 := mt hdet_eq.mpr ha
    let c₁₀ : ZMod p := uZ * CZ
    let c₂₀ : ZMod p := uZ * ΔZ * CZ⁻¹
    have hc₁₀ : c₁₀ ≠ 0 := mul_ne_zero hu hC
    have hc₂₀ : c₂₀ ≠ 0 := mul_ne_zero (mul_ne_zero hu hdet) (inv_ne_zero hC)
    let pref : ℂ := (1 / (p : ℂ) ^ 2) *
      (legendreSym p (c₁₀.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
      (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 * (p : ℂ)
    let α : ZMod p := -(mZ ^ 2 * (4 * c₁₀)⁻¹) - (nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * c₂₀)⁻¹
    refine ⟨pref, α, false, ?_, ?_⟩
    · have hgcd_ge : (1 : ℝ) ≤ (Nat.gcd (a ^ 2).natAbs p : ℝ) ^ (1 / 2 : ℝ) := by
        have hpos : 1 ≤ Nat.gcd (a ^ 2).natAbs p := Nat.gcd_pos_of_pos_right _ hp.out.pos
        exact Real.one_le_rpow (by exact_mod_cast hpos) (by norm_num)
      have hleg1 : ‖(legendreSym p (c₁₀.val : ℤ) : ℂ)‖ ≤ 1 :=
        norm_legendreSym_le_one p (c₁₀.val : ℤ)
      have hleg2 : ‖(legendreSym p (c₂₀.val : ℤ) : ℂ)‖ ≤ 1 :=
        norm_legendreSym_le_one p (c₂₀.val : ℤ)
      have hnorm : ‖pref‖ ≤ 1 / (p : ℝ) := by
        dsimp [pref]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_div, norm_one,
          Complex.norm_pow, Complex.norm_natCast, Complex.norm_pow, Complex.norm_pow,
          Complex.norm_I, one_pow, one_pow, mul_one]
        calc (1 / (p : ℝ) ^ 2) * ‖(legendreSym p (c₁₀.val : ℤ) : ℂ)‖ *
              ‖(legendreSym p (c₂₀.val : ℤ) : ℂ)‖ * (p : ℝ)
            ≤ (1 / (p : ℝ) ^ 2) * 1 * 1 * (p : ℝ) := by gcongr
          _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
      calc ‖pref‖ ≤ 1 / (p : ℝ) := hnorm
        _ ≤ (Nat.gcd (a ^ 2).natAbs p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) := by gcongr
    · intro rZ hrZ
      have hru : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact mul_ne_zero hrZ hu
      rw [expSumQuad_prime_nondeg hp2 A B C ((rZ.val : ℤ) * u₀) n m hru hC hdet]
      have hc1_eq : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) * CZ = rZ * c₁₀ := by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        dsimp [c₁₀, uZ, CZ]; ring
      have hc2_eq : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) * ΔZ * CZ⁻¹ = rZ * c₂₀ := by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        dsimp [c₂₀, uZ, CZ]; ring
      have hc1_int : (((rZ * c₁₀).val : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact mul_ne_zero hrZ hc₁₀
      have hc2_int : (((rZ * c₂₀).val : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact mul_ne_zero hrZ hc₂₀
      rw [hc1_eq, hc2_eq, ZMod.quadGaussSum_prime hp2 hc1_int, ZMod.quadGaussSum_prime hp2 hc2_int]
      have hleg1 : (legendreSym p ((rZ * c₁₀).val : ℤ) : ℂ) =
          (legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₁₀.val : ℤ) : ℂ) := by
        rw [legendreSym_zmod_mul]; push_cast; rfl
      have hleg2 : (legendreSym p ((rZ * c₂₀).val : ℤ) : ℂ) =
          (legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) := by
        rw [legendreSym_zmod_mul]; push_cast; rfl
      have hleg_sq : (legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (rZ.val : ℤ) : ℂ) = 1 :=
        legendreSym_sq_one_zmod hrZ
      have hsqrt_sq : (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le, Complex.ofReal_natCast]
      have harg : -(mZ ^ 2 * (4 * (rZ * c₁₀))⁻¹) -
          (nZ - BZ * CZ⁻¹ * mZ) ^ 2 * (4 * (rZ * c₂₀))⁻¹ = α * rZ⁻¹ := by
        dsimp [α]; ring_nf
      rw [hleg1, hleg2, harg]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      calc (1 / (p : ℂ) ^ 2) * ZMod.stdAddChar (α * rZ⁻¹) *
            ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₁₀.val : ℤ) : ℂ) *
              Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt (p : ℝ) : ℂ)) *
            ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
              Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt (p : ℝ) : ℂ))
          = (1 / (p : ℂ) ^ 2) *
              ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (rZ.val : ℤ) : ℂ)) *
              (legendreSym p (c₁₀.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
              (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 *
              ((Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) *
              ZMod.stdAddChar (α * rZ⁻¹) := by ring
        _ = pref * ZMod.stdAddChar (α * rZ⁻¹) := by
            rw [hleg_sq, hsqrt_sq]; dsimp [pref]; ring

/-- **Lemma 5.7 (Prime Modulus, `eq:modBndaNeqAp`, `Apoll19.tex:2642`)**:
For an odd prime $p$ with $p \nmid u_0$, $p \nmid C$, $p \nmid C'$, $p \nmid (a' - a)$, and
discriminants satisfying $p \mid a \iff p \mid (AC - B^2)$ and
$p \mid a' \iff p \mid (A'C' - (B')^2)$,
$$
|\mathcal{S}(p, p, f, f', n, m, n', m'; u_0)| \le
  2 \cdot \frac{\big((a^2, p) \cdot ((a')^2, p)\big)^{1/2}}{p^{5/4}}.
$$ -/
theorem lemma_5_7_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (A B C a A' B' C' a' n m n' m' u₀ : ℤ)
    (hu : (u₀ : ZMod p) ≠ 0) (hC : (C : ZMod p) ≠ 0) (hC' : (C' : ZMod p) ≠ 0)
    (ha_diff : ((a' - a : ℤ) : ZMod p) ≠ 0)
    (hdet : ((a : ZMod p) = 0) ↔ (((A * C - B ^ 2 : ℤ) : ZMod p) = 0))
    (hdet' : ((a' : ZMod p) = 0) ↔ (((A' * C' - B' ^ 2 : ℤ) : ZMod p) = 0)) :
    ‖pairExpSum p p A B C a A' B' C' a' n m n' m' u₀‖ ≤
      2 * ((Nat.gcd (a ^ 2).natAbs p * Nat.gcd (a' ^ 2).natAbs p : ℝ) ^ (1 / 2 : ℝ)) *
        (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  obtain ⟨pref₁, α₁, isLeg₁, hpref₁, hform₁⟩ :=
    expSumQuad_prime_kloosterman_form hp2 A B C a n m u₀ hu hC hdet
  obtain ⟨pref₂, α₂, isLeg₂, hpref₂, hform₂⟩ :=
    expSumQuad_prime_kloosterman_form hp2 A' B' C' a' n' m' u₀ hu hC' hdet'
  let isLeg : Bool := xor isLeg₁ isLeg₂
  let χ : ZMod p → ℂ := fun x ↦
    if isLeg then (legendreSym p (x.val : ℤ) : ℂ) else 1
  let β : ZMod p := α₁ - α₂
  let diffZ : ZMod p := ((a' - a : ℤ) : ZMod p)
  have hsum_eq : pairExpSum p p A B C a A' B' C' a' n m n' m' u₀ =
      pref₁ * starRingEnd ℂ pref₂ * kloostermanSum p χ diffZ β := by
    unfold pairExpSum kloostermanSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ (r : ZMod p)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h0
      have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
      have hcop := hr.2
      have := Nat.dvd_gcd hdvd (dvd_refl p)
      rw [hcop.gcd_eq_one] at this
      exact hp.out.not_dvd_one this
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have := congrArg ZMod.val h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] using this
    · intro rZ hrZ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrZ
      refine ⟨rZ.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt rZ), ?_⟩, ?_⟩
      · refine Nat.Coprime.symm ((hp.out.coprime_iff_not_dvd).2 ?_)
        intro hdvd
        exact hrZ (by simpa [ZMod.natCast_zmod_val] using
          (ZMod.natCast_eq_zero_iff rZ.val p).mpr hdvd)
      · exact ZMod.natCast_zmod_val rZ
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      let rZ : ZMod p := (r : ZMod p)
      have hrZ : rZ ≠ 0 := by
        intro h0
        have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
        have := Nat.dvd_gcd hdvd (dvd_refl p)
        rw [hr.2.gcd_eq_one] at this
        exact hp.out.not_dvd_one this
      have hr_val : (rZ.val : ℤ) = (r : ℤ) := by
        simp [rZ, ZMod.val_natCast, Nat.mod_eq_of_lt hr.1]
      rw [← hr_val, hform₁ rZ hrZ, hform₂ rZ hrZ]
      have hconj_std : starRingEnd ℂ (ZMod.stdAddChar (α₂ * rZ⁻¹)) =
          ZMod.stdAddChar (-α₂ * rZ⁻¹) := by
        rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
          ZMod.stdAddChar_apply]
        congr 2; ring
      have hconj_if : starRingEnd ℂ (if isLeg₂ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) =
          (if isLeg₂ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) := by
        split_ifs <;> simp
      have hchi_eq : (if isLeg₁ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) *
          (if isLeg₂ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) = χ rZ := by
        have hleg_sq : (legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (rZ.val : ℤ) : ℂ) = 1 :=
          legendreSym_sq_one_zmod hrZ
        dsimp [χ, isLeg]
        cases isLeg₁ <;> cases isLeg₂ <;>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, hleg_sq]
      have hadd_eq : addCharMod p ((rZ.val : ℤ) * (a' - a)) = ZMod.stdAddChar (diffZ * rZ) := by
        rw [addCharMod_eq_stdAddChar]
        congr 1
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        dsimp [diffZ]; ring
      have hkl_char : addCharMod p ((diffZ * rZ + β * rZ⁻¹).val : ℤ) =
          ZMod.stdAddChar (α₁ * rZ⁻¹) * ZMod.stdAddChar (-α₂ * rZ⁻¹) *
            ZMod.stdAddChar (diffZ * rZ) := by
        rw [addCharMod_eq_stdAddChar, Int.cast_natCast, ZMod.natCast_zmod_val,
          ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        dsimp [β]; ring
      -- Cleanly reassemble both sides
      have h1 : starRingEnd ℂ
          (pref₂ * (if isLeg₂ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) *
            ZMod.stdAddChar (α₂ * rZ⁻¹)) =
          starRingEnd ℂ pref₂ *
            (if isLeg₂ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) *
            ZMod.stdAddChar (-α₂ * rZ⁻¹) := by
        rw [map_mul, map_mul, hconj_if, hconj_std]
      rw [h1, hadd_eq, hkl_char]
      calc pref₁ * (if isLeg₁ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) *
              ZMod.stdAddChar (α₁ * rZ⁻¹) *
              (starRingEnd ℂ pref₂ *
                (if isLeg₂ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) *
                ZMod.stdAddChar (-α₂ * rZ⁻¹)) *
              ZMod.stdAddChar (diffZ * rZ)
          = pref₁ * starRingEnd ℂ pref₂ *
              (((if isLeg₁ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1) *
                (if isLeg₂ then (legendreSym p (rZ.val : ℤ) : ℂ) else 1)) *
                (ZMod.stdAddChar (α₁ * rZ⁻¹) * ZMod.stdAddChar (-α₂ * rZ⁻¹) *
                  ZMod.stdAddChar (diffZ * rZ))) := by ring
        _ = pref₁ * starRingEnd ℂ pref₂ *
              (χ rZ * (ZMod.stdAddChar (α₁ * rZ⁻¹) * ZMod.stdAddChar (-α₂ * rZ⁻¹) *
                ZMod.stdAddChar (diffZ * rZ))) := by rw [hchi_eq]
  have hkl_bnd : ‖kloostermanSum p χ diffZ β‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by
    by_cases hβ : β = 0
    · rw [hβ]
      refine kloostermanSum_zero_right hp2 χ ?_ ha_diff
      cases hleg : isLeg
      · left; intro x; simp [χ, hleg]
      · right; intro x; simp [χ, hleg]
    · refine kloosterman_prime_bound χ ?_ ?_ ha_diff hβ
      · intro x y hx hy
        cases hleg : isLeg
        · simp [χ, hleg]
        · simp only [χ, hleg, ↓reduceIte]
          rw [legendreSym_zmod_mul]
          push_cast; rfl
      · intro x hx
        cases hleg : isLeg
        · simp [χ, hleg]
        · simp only [χ, hleg, ↓reduceIte]
          exact norm_legendreSym_eq_one hx
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_conj]
  have hpref_mul : ‖pref₁‖ * ‖pref₂‖ ≤
      ((Nat.gcd (a ^ 2).natAbs p * Nat.gcd (a' ^ 2).natAbs p : ℝ) ^ (1 / 2 : ℝ)) /
        (p : ℝ) ^ 2 := by
    have hmul := mul_le_mul hpref₁ hpref₂ (norm_nonneg _) (by positivity)
    rw [div_mul_div_comm, ← sq, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hmul
    simpa [Nat.cast_mul] using hmul
  have hpow_eq : (p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) ^ 2 = (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub hp_pos]
    congr 1; norm_num
  calc ‖pref₁‖ * ‖pref₂‖ * ‖kloostermanSum p χ diffZ β‖
      ≤ (((Nat.gcd (a ^ 2).natAbs p * Nat.gcd (a' ^ 2).natAbs p : ℝ) ^ (1 / 2 : ℝ)) /
            (p : ℝ) ^ 2) * (2 * (p : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul hpref_mul hkl_bnd (norm_nonneg _) (by positivity)
    _ = 2 * ((Nat.gcd (a ^ 2).natAbs p * Nat.gcd (a' ^ 2).natAbs p : ℝ) ^ (1 / 2 : ℝ)) *
          ((p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) ^ 2) := by ring
    _ = 2 * ((Nat.gcd (a ^ 2).natAbs p * Nat.gcd (a' ^ 2).natAbs p : ℝ) ^ (1 / 2 : ℝ)) *
          (p : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [hpow_eq]

end Papers.arxiv_1205_4416
