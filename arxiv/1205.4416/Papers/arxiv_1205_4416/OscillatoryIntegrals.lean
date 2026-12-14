/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.FourierCircleMethod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillatory Integral Bounds for Sections 5 & 7

Formalizes the Archimedean oscillatory integral estimates used in Sections 5 and 7
(`prop_7_2_hatRfu_bound` / `cJ`):
- `oscillatoryIntegral_trivial_bound`: $L^1$ bound $\le (b - a) M$,
- `oscillatoryIntegral_ibp_bound`: first-derivative Van der Corput / integration-by-parts
  bound $O(1 / |\beta|)$ for $\int_a^b g(y) e(\beta \psi(y)) \, dy$,
- `oscillatoryIntegral_min_bound`: combined $\min((b - a) M, C / |\beta|)$ bound.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex MeasureTheory

/-- Trivial $L^1$ bound for the oscillatory integral $\int_a^b g(y) e(\beta \psi(y)) \, dy$. -/
theorem oscillatoryIntegral_trivial_bound
    {a b β M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    {g : ℝ → ℂ} {ψ : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hψ_cont : ContinuousOn ψ (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M) :
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ))‖ ≤
      (b - a) * M := by
  have hint : IntervalIntegrable
      (fun y ↦ g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    refine hg_cont.mul ?_
    refine ContinuousOn.cexp ?_
    exact (continuous_const.continuousOn).mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq ?_
  · intro y hy
    rw [Set.uIoc_of_le hab] at hy
    have hy_icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2⟩
    have hexp_norm :
        ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ))‖ = 1 := by
      have hre : (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [norm_mul, hexp_norm, mul_one]
    exact hg_bd y hy_icc
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

/-- Integration-by-parts (first-derivative Van der Corput) bound for
$\int_a^b g(y) e(\beta \psi(y)) \, dy$ with $g \in C^1([a, b])$, $\psi \in C^2([a, b])$,
and $|\psi'(y)| \ge \lambda > 0$ on $[a, b]$. -/
theorem oscillatoryIntegral_ibp_bound
    {a b β M M' lam L : ℝ} (hab : a ≤ b) (hβ : β ≠ 0)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hlam : 0 < lam) (hL : 0 ≤ L)
    {g g' : ℝ → ℂ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
    (hψ_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ (ψ' y) y)
    (hψ'_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hψ''_cont : ContinuousOn ψ'' (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc a b, ‖g' y‖ ≤ M')
    (hψ'_lb : ∀ y ∈ Set.Icc a b, lam ≤ |ψ' y|)
    (hψ''_bd : ∀ y ∈ Set.Icc a b, |ψ'' y| ≤ L) :
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ))‖ ≤
      ((2 * M / lam + (b - a) * (M' / lam + M * L / lam ^ 2)) / (2 * Real.pi)) / |β| := by
  let c : ℂ := 2 * Real.pi * Complex.I * (β : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    simp [hpi, Complex.I_ne_zero, hβc]
  have hc_norm : ‖c‖ = 2 * Real.pi * |β| := by
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  let h : ℝ → ℂ := fun y ↦ g y / (ψ' y : ℂ)
  let h' : ℝ → ℂ := fun y ↦
    (g' y * (ψ' y : ℂ) - g y * (ψ'' y : ℂ)) / ((ψ' y : ℂ) ^ 2)
  let e : ℝ → ℂ := fun y ↦ Complex.exp (c * (ψ y : ℂ))
  let F : ℝ → ℂ := fun y ↦ (h y / c) * e y
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun y hy ↦
    (hg_deriv y hy).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) := fun y hy ↦
    (hψ_deriv y hy).continuousAt.continuousWithinAt
  have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) := fun y hy ↦
    (hψ'_deriv y hy).continuousAt.continuousWithinAt
  have hψ'_ne : ∀ y ∈ Set.Icc a b, (ψ' y : ℂ) ≠ 0 := fun y hy ↦ by
    have h1 : 0 < |ψ' y| := lt_of_lt_of_le hlam (hψ'_lb y hy)
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp h1)
  have hh_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt h (h' y) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun t ↦ (ψ' t : ℂ)) (ψ'' y : ℂ) y :=
      (hψ'_deriv y hy).ofReal_comp
    exact (hg_deriv y hy).div h1 (hψ'_ne y hy)
  have he_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt e (c * (ψ' y : ℂ) * e y) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun t ↦ c * (ψ t : ℂ)) (c * (ψ' y : ℂ)) y := by
      simpa using ((hψ_deriv y hy).ofReal_comp).const_mul c
    simpa [e, mul_comm] using h1.cexp
  have hF_deriv : ∀ y ∈ Set.Icc a b,
      HasDerivAt F (g y * e y + (h' y / c) * e y) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun t ↦ h t / c) (h' y / c) y := (hh_deriv y hy).div_const c
    have hprod := h1.mul (he_deriv y hy)
    have hid : (h' y / c) * e y + (h y / c) * (c * (ψ' y : ℂ) * e y) =
        g y * e y + (h' y / c) * e y := by
      have hψ0 := hψ'_ne y hy
      dsimp only [h]
      field_simp [hc_ne, hψ0]
      ring
    exact hprod.congr_deriv hid
  have hint1 : IntervalIntegrable (fun y ↦ g y * e y) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact hg_cont.mul (ContinuousOn.cexp
      (continuous_const.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont)))
  have hint2 : IntervalIntegrable (fun y ↦ (h' y / c) * e y) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    have hh'_cont : ContinuousOn h' (Set.Icc a b) := by
      dsimp only [h']
      refine ((hg'_cont.mul (Complex.continuous_ofReal.comp_continuousOn hψ'_cont)).sub
        (hg_cont.mul (Complex.continuous_ofReal.comp_continuousOn hψ''_cont))).div ?_
        (fun y hy ↦ pow_ne_zero 2 (hψ'_ne y hy))
      exact (Complex.continuous_ofReal.comp_continuousOn hψ'_cont).pow 2
    exact (hh'_cont.div_const c).mul (ContinuousOn.cexp
      (continuous_const.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont)))
  have hftc : ∫ y in a..b, (g y * e y + (h' y / c) * e y) = F b - F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_) (hint1.add hint2)
    rw [Set.uIcc_of_le hab] at hy
    exact hF_deriv y hy
  have hint_eq : ∫ y in a..b, g y * e y =
      F b - F a - ∫ y in a..b, (h' y / c) * e y := by
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    exact eq_sub_of_add_eq hftc
  have he_norm : ∀ y, ‖e y‖ = 1 := fun y ↦ by
    dsimp only [e, c]
    have hre : (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hF_bd : ∀ y ∈ Set.Icc a b, ‖F y‖ ≤ (M / lam) / (2 * Real.pi * |β|) := fun y hy ↦ by
    dsimp only [F, h]
    rw [norm_mul, he_norm y, mul_one, norm_div, norm_div, Complex.norm_real, hc_norm]
    have h1 : ‖g y‖ / |ψ' y| ≤ M / lam := by
      gcongr
      · exact hg_bd y hy
      · exact hψ'_lb y hy
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hh'_bd : ∀ y ∈ Set.Icc a b, ‖h' y‖ ≤ M' / lam + M * L / lam ^ 2 := fun y hy ↦ by
    dsimp only [h']
    have hψ_abs : lam ≤ |ψ' y| := hψ'_lb y hy
    have hψ_pos : 0 < |ψ' y| := lt_of_lt_of_le hlam hψ_abs
    rw [norm_div, norm_pow, Complex.norm_real]
    have hnum : ‖g' y * (ψ' y : ℂ) - g y * (ψ'' y : ℂ)‖ ≤
        M' * |ψ' y| + M * L := by
      calc ‖g' y * (ψ' y : ℂ) - g y * (ψ'' y : ℂ)‖
          ≤ ‖g' y * (ψ' y : ℂ)‖ + ‖g y * (ψ'' y : ℂ)‖ := norm_sub_le _ _
        _ = ‖g' y‖ * |ψ' y| + ‖g y‖ * |ψ'' y| := by
            simp [Complex.norm_real]
        _ ≤ M' * |ψ' y| + M * L := by
            gcongr
            · exact hg'_bd y hy
            · exact hg_bd y hy
            · exact hψ''_bd y hy
    calc ‖g' y * (ψ' y : ℂ) - g y * (ψ'' y : ℂ)‖ / |ψ' y| ^ 2
        ≤ (M' * |ψ' y| + M * L) / |ψ' y| ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = M' / |ψ' y| + M * L / |ψ' y| ^ 2 := by
          field_simp [hψ_pos.ne']
      _ ≤ M' / lam + M * L / lam ^ 2 := by gcongr
  have hint2_bd : ‖∫ y in a..b, (h' y / c) * e y‖ ≤
      (b - a) * ((M' / lam + M * L / lam ^ 2) / (2 * Real.pi * |β|)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (M' / lam + M * L / lam ^ 2) / (2 * Real.pi * |β|)) ?_).trans_eq ?_
    · intro y hy
      rw [Set.uIoc_of_le hab] at hy
      have hy_icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2⟩
      rw [norm_mul, he_norm y, mul_one, norm_div, hc_norm]
      exact div_le_div_of_nonneg_right (hh'_bd y hy_icc) (by positivity)
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      ring
  have ha_icc : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_icc : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hmain : ‖∫ y in a..b, g y * e y‖ ≤
      (2 * M / lam + (b - a) * (M' / lam + M * L / lam ^ 2)) / (2 * Real.pi * |β|) := by
    rw [hint_eq]
    calc ‖F b - F a - ∫ y in a..b, (h' y / c) * e y‖
        ≤ ‖F b - F a‖ + ‖∫ y in a..b, (h' y / c) * e y‖ := norm_sub_le _ _
      _ ≤ (‖F b‖ + ‖F a‖) + ‖∫ y in a..b, (h' y / c) * e y‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ((M / lam) / (2 * Real.pi * |β|) + (M / lam) / (2 * Real.pi * |β|)) +
            (b - a) * ((M' / lam + M * L / lam ^ 2) / (2 * Real.pi * |β|)) := by
          gcongr
          · exact hF_bd b hb_icc
          · exact hF_bd a ha_icc
      _ = (2 * M / lam + (b - a) * (M' / lam + M * L / lam ^ 2)) / (2 * Real.pi * |β|) := by
          ring
  refine hmain.trans_eq ?_
  ring

/-- Combined `min ((b - a) * M) (C / |β|)` bound for oscillatory integrals. -/
theorem oscillatoryIntegral_min_bound
    {a b β M M' lam L : ℝ} (hab : a ≤ b) (hβ : β ≠ 0)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hlam : 0 < lam) (hL : 0 ≤ L)
    {g g' : ℝ → ℂ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
    (hψ_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ (ψ' y) y)
    (hψ'_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hψ''_cont : ContinuousOn ψ'' (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc a b, ‖g' y‖ ≤ M')
    (hψ'_lb : ∀ y ∈ Set.Icc a b, lam ≤ |ψ' y|)
    (hψ''_bd : ∀ y ∈ Set.Icc a b, |ψ'' y| ≤ L) :
    let C := (2 * M / lam + (b - a) * (M' / lam + M * L / lam ^ 2)) / (2 * Real.pi)
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ψ y : ℂ))‖ ≤
      min ((b - a) * M) (C / |β|) := by
  refine le_min ?_ ?_
  · exact oscillatoryIntegral_trivial_bound hab hM
      (fun y hy ↦ (hg_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hψ_deriv y hy).continuousAt.continuousWithinAt) hg_bd
  · exact oscillatoryIntegral_ibp_bound hab hβ hM hM' hlam hL hg_deriv hψ_deriv hψ'_deriv
      hg'_cont hψ''_cont hg_bd hg'_bd hψ'_lb hψ''_bd

/-- Specialization of `oscillatoryIntegral_min_bound` to a quadratic phase
$\psi(y) = A y^2 + B y + C$ on $[a, b]$ with $|2 A y + B| \ge \lambda > 0$. -/
theorem oscillatoryIntegral_quadratic_min_bound
    {a b β A B C M M' lam : ℝ} (hab : a ≤ b) (hβ : β ≠ 0)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hlam : 0 < lam)
    {g g' : ℝ → ℂ}
    (hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_bd : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ M)
    (hg'_bd : ∀ y ∈ Set.Icc a b, ‖g' y‖ ≤ M')
    (hψ'_lb : ∀ y ∈ Set.Icc a b, lam ≤ |2 * A * y + B|) :
    let K := (2 * M / lam + (b - a) * (M' / lam + M * (2 * |A|) / lam ^ 2)) / (2 * Real.pi)
    ‖∫ y in a..b, g y * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        ((A * y ^ 2 + B * y + C : ℝ) : ℂ))‖ ≤
      min ((b - a) * M) (K / |β|) := by
  have hψ_deriv : ∀ y ∈ Set.Icc a b,
      HasDerivAt (fun t ↦ A * t ^ 2 + B * t + C) (2 * A * y + B) y := by
    intro y _
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      have hm : HasDerivAt (fun t : ℝ ↦ t * t) (1 * y + y * 1) y :=
        (hasDerivAt_id y).mul (hasDerivAt_id y)
      simpa [sq] using hm.congr_deriv (by ring)
    have h1 := (hsq.const_mul A).add ((hasDerivAt_id y).const_mul B)
    have h2 := h1.add_const C
    exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp)
  have hψ'_deriv : ∀ y ∈ Set.Icc a b,
      HasDerivAt (fun t ↦ 2 * A * t + B) (2 * A) y := by
    intro y _
    simpa using ((hasDerivAt_id y).const_mul (2 * A)).add_const B
  have hψ''_bd : ∀ y ∈ Set.Icc a b, |2 * A| ≤ 2 * |A| := by
    intro _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact oscillatoryIntegral_min_bound hab hβ hM hM' hlam (by positivity)
    hg_deriv hψ_deriv hψ'_deriv hg'_cont continuousOn_const hg_bd hg'_bd hψ'_lb hψ''_bd

end Papers.arxiv_1205_4416
