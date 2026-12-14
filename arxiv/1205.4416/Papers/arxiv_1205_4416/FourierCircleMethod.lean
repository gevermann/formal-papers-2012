/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Circle Method Fourier Decomposition & Bessel Bound (Section 3.2)

Formalizes the analytic circle-method decomposition of Section 3.2 of Bourgain–Kontorovich
(`arXiv:1205.4416v2`):
- **Hat function** $\mathfrak{t}(x) = \max(0, \min(1 + x, 1 - x))$ (`eq:hatFunc`) and its
  Fourier transform $\hat{\mathfrak{t}}(y) = \left(\frac{\sin(\pi y)}{\pi y}\right)^2$,
- **Major/minor arc decomposition** (`eq:cMNUdef`, `eq:cENUdef`, `eq:RNcMcE`),
- **Bessel / $L^2$ Parseval inequality** for the minor-arc error $\mathcal{E}_N^U(n)$
  (`minorArc_L2_le`, `eq:cEN2bnd`).
-/

public section

namespace Papers.arxiv_1205_4416

/-- The hat function $\mathfrak{t}(x) = \min(1 + x, 1 - x)^+$ from `(eq:hatFunc)`. -/
@[expose] noncomputable def hatFunc (x : ℝ) : ℝ :=
  max 0 (min (1 + x) (1 - x))

theorem hatFunc_nonneg (x : ℝ) : 0 ≤ hatFunc x :=
  le_max_left 0 _

theorem hatFunc_le_one (x : ℝ) : hatFunc x ≤ 1 := by
  dsimp only [hatFunc]
  refine max_le zero_le_one ?_
  rcases le_total x 0 with hx | hx
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem hatFunc_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : hatFunc x = 0 := by
  dsimp only [hatFunc]
  refine max_eq_left ?_
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

theorem one_sub_hatFunc_abs {x : ℝ} (hx : |x| ≤ 1) : |1 - hatFunc x| = |x| := by
  have hx1 : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx
  rcases le_total x 0 with hx0 | hx0
  · have hmin : min (1 + x) (1 - x) = 1 + x := min_eq_left (by linarith)
    have hmax : hatFunc x = 1 + x := by
      dsimp only [hatFunc]; rw [hmin]; exact max_eq_right (by linarith)
    rw [hmax, show 1 - (1 + x) = -x by ring, abs_neg]
  · have hmin : min (1 + x) (1 - x) = 1 - x := min_eq_right (by linarith)
    have hmax : hatFunc x = 1 - x := by
      dsimp only [hatFunc]; rw [hmin]; exact max_eq_right (by linarith)
    rw [hmax, show 1 - (1 - x) = x by ring]

/-- Fourier transform of the hat function (`eq:hatFunc`): for $y \ne 0$,
$$\int_{-1}^{1} \mathfrak{t}(x) e^{-2\pi i x y}\, dx =
  \left(\frac{\sin(\pi y)}{\pi y}\right)^2.$$ -/
theorem hatFunc_fourierTransform {y : ℝ} (hy : y ≠ 0) :
    ∫ x in (-1 : ℝ)..1, (hatFunc x : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      (((Real.sin (Real.pi * y) / (Real.pi * y)) ^ 2 : ℝ) : ℂ) := by
  have hsplit : ∫ x in (-1 : ℝ)..1,
        (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      (∫ x in (-1 : ℝ)..0, (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y)) +
      (∫ x in (0 : ℝ)..1, (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · refine Continuous.intervalIntegrable ?_ _ _
      dsimp only [hatFunc]; fun_prop
    · refine Continuous.intervalIntegrable ?_ _ _
      dsimp only [hatFunc]; fun_prop
  rw [hsplit]
  have hleft_eq : ∫ x in (-1 : ℝ)..0,
        (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * y) := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y))
      (a := (0 : ℝ)) (b := 1)
    rw [neg_zero] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hhat : hatFunc (-x) = 1 - x := by
      dsimp only [hatFunc]
      have hmin : min (1 + -x) (1 - -x) = 1 - x := min_eq_left (by linarith [hx.1])
      rw [hmin]
      exact max_eq_right (by linarith [hx.2])
    rw [hhat]
    congr 2
    push_cast
    ring
  have hright_eq : ∫ x in (0 : ℝ)..1,
        (hatFunc x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) =
      ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hhat : hatFunc x = 1 - x := by
      dsimp only [hatFunc]
      have hmin : min (1 + x) (1 - x) = 1 - x := min_eq_right (by linarith [hx.1])
      rw [hmin]
      exact max_eq_right (by linarith [hx.2])
    rw [hhat]
  rw [hleft_eq, hright_eq, ← intervalIntegral.integral_add]
  · have hcos_eq : ∀ x : ℝ,
        ((1 - x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * y) +
          ((1 - x : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x * y) =
        ((2 * (1 - x) * Real.cos (2 * Real.pi * y * x) : ℝ) : ℂ) := by
      intro x
      have h1 : (2 * Real.pi * Complex.I * x * y) =
          ((2 * Real.pi * y * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : (-2 * Real.pi * Complex.I * x * y) =
          (-((2 * Real.pi * y * x : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos]
      push_cast
      ring
    simp_rw [hcos_eq, intervalIntegral.integral_ofReal]
    congr 1
    let c : ℝ := 2 * Real.pi * y
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hy
    let F : ℝ → ℝ := fun x ↦
      (2 * (1 - x) * Real.sin (c * x)) / c - (2 * Real.cos (c * x)) / c ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (2 * (1 - x) * Real.cos (2 * Real.pi * y * x)) x := by
      intro x _
      have hd1 : HasDerivAt (fun t ↦ 2 * (1 - t)) (-2) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 2
      have hd_cx : HasDerivAt (fun t ↦ c * t) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have hdsin : HasDerivAt (fun t ↦ Real.sin (c * t)) (Real.cos (c * x) * c) x :=
        (Real.hasDerivAt_sin (c * x)).comp x hd_cx
      have hdcos : HasDerivAt (fun t ↦ Real.cos (c * t)) (-Real.sin (c * x) * c) x :=
        (Real.hasDerivAt_cos (c * x)).comp x hd_cx
      have hd_prod : HasDerivAt (fun t ↦ (2 * (1 - t)) * Real.sin (c * t) / c)
          (((-2) * Real.sin (c * x) + 2 * (1 - x) * (Real.cos (c * x) * c)) / c) x :=
        (hd1.mul hdsin).div_const c
      have hd_sub : HasDerivAt (fun t ↦ 2 * Real.cos (c * t) / c ^ 2)
          ((2 * (-Real.sin (c * x) * c)) / c ^ 2) x :=
        (hdcos.const_mul 2).div_const (c ^ 2)
      convert hd_prod.sub hd_sub using 1
      dsimp only [c]
      field_simp [hc]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
      refine Continuous.intervalIntegrable ?_ _ _
      fun_prop)]
    dsimp only [F, c]
    simp only [sub_self, mul_zero, zero_mul, zero_div, zero_sub, Real.sin_zero, Real.cos_zero]
    have hcos_sq : Real.cos (2 * Real.pi * y * 1) = 1 - 2 * Real.sin (Real.pi * y) ^ 2 := by
      rw [mul_one, show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * y)]
    rw [hcos_sq]
    have hpiy : Real.pi * y ≠ 0 := mul_ne_zero Real.pi_ne_zero hy
    field_simp [Real.pi_ne_zero, hy, hpiy]
    ring
  · refine Continuous.intervalIntegrable (by fun_prop) _ _
  · refine Continuous.intervalIntegrable (by fun_prop) _ _

/-- Fourier coefficient on $[0, 1]$: $\int_0^1 F(\theta) e(-n\theta)\, d\theta$. -/
@[expose] noncomputable def fourierCoeffUnit (F : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ)

/-- Major-arc term $\mathcal{M}_N^U(n)$ from `(eq:cMNUdef)`. -/
@[expose] noncomputable def majorArcTerm (T Rhat : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffUnit (fun θ ↦ T θ * Rhat θ) n

/-- Minor-arc error term $\mathcal{E}_N^U(n)$ from `(eq:cENUdef)`. -/
@[expose] noncomputable def minorArcTerm (T Rhat : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffUnit (fun θ ↦ (1 - T θ) * Rhat θ) n

/-- **Circle-method decomposition** (`eq:RNcMcE`):
$\mathcal{R}_N^U(n) = \mathcal{M}_N^U(n) + \mathcal{E}_N^U(n)$. -/
theorem circleMethod_decomp (T Rhat : ℝ → ℂ) (n : ℤ)
    (hM : IntervalIntegrable (fun θ ↦ T θ * Rhat θ *
      Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1)
    (hE : IntervalIntegrable (fun θ ↦ (1 - T θ) * Rhat θ *
      Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1) :
    fourierCoeffUnit Rhat n = majorArcTerm T Rhat n + minorArcTerm T Rhat n := by
  dsimp only [fourierCoeffUnit, majorArcTerm, minorArcTerm]
  rw [← intervalIntegral.integral_add hM hE]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  ring

private lemma integral_exp_unit (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * k * θ) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * Complex.I * k
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c)
          (Complex.exp (2 * Real.pi * Complex.I * k * θ)) θ := by
      intro θ _
      have hdc : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
        simpa using (hasDerivAt_id θ).ofReal_comp.const_mul c
      have hdexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * θ) * c) θ :=
        (Complex.hasDerivAt_exp (c * θ)).comp θ hdc
      convert hdexp.div_const c using 1
      rw [mul_div_cancel_right₀ _ hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
      refine Continuous.intervalIntegrable ?_ _ _
      fun_prop)]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      simp only [c, Complex.ofReal_one, mul_one]
      rw [show 2 * ↑Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma intervalIntegrable_re {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ (f x).re) MeasureTheory.volume a b :=
  ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩

private lemma intervalIntegrable_finset_sum_01 {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) MeasureTheory.volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_01 {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    ∫ θ in (0 : ℝ)..1, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in (0 : ℝ)..1, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_01 s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Bessel's inequality on $[0, 1]$**: for any finite set $S \subset \mathbb{Z}$ and
square-integrable $F$ on $[0, 1]$,
$$\sum_{n \in S} |\hat{F}(n)|^2 \le \int_0^1 |F(\theta)|^2\, d\theta.$$ -/
theorem bessel_ineq_unit (F : ℝ → ℂ) (S : Finset ℤ)
    (hF_sq : IntervalIntegrable (fun θ ↦ ‖F θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hF_coeff : ∀ n ∈ S, IntervalIntegrable
      (fun θ ↦ F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ)) MeasureTheory.volume 0 1) :
    ∑ n ∈ S, ‖fourierCoeffUnit F n‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 2 := by
  let c : ℤ → ℂ := fun n ↦ fourierCoeffUnit F n
  let P : ℝ → ℂ := fun θ ↦ ∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * n * θ)
  have hP_cont : Continuous P := by
    dsimp only [P]
    fun_prop
  have hdiff_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖F θ - P θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ sq_nonneg _
  have hre_term : ∀ n ∈ S,
      ∫ θ in (0 : ℝ)..1, (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re =
        ‖c n‖ ^ 2 := by
    intro n hn
    have heq : ∀ θ : ℝ,
        F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ)) =
          star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ)) := by
      intro θ
      have hconj : star (Complex.exp (2 * Real.pi * Complex.I * n * θ)) =
          Complex.exp (-2 * Real.pi * Complex.I * n * θ) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        ring
      rw [star_mul', hconj]
      ring
    simp_rw [heq]
    have hre_int : ∫ θ in (0 : ℝ)..1,
          (star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))).re =
        (∫ θ in (0 : ℝ)..1,
          star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))).re := by
      rw [← Complex.reCLM_apply]
      exact Complex.reCLM.intervalIntegral_comp_comm ((hF_coeff n hn).const_mul (star (c n)))
    rw [hre_int, intervalIntegral.integral_const_mul]
    change (star (c n) * c n).re = ‖c n‖ ^ 2
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcross_int :
      ∫ θ in (0 : ℝ)..1, 2 * (F θ * star (P θ)).re = 2 * ∑ n ∈ S, ‖c n‖ ^ 2 := by
    have hfun : ∀ θ : ℝ, 2 * (F θ * star (P θ)).re =
        2 * ∑ n ∈ S, (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re := by
      intro θ
      dsimp only [P]
      rw [star_sum, Finset.mul_sum, Complex.re_sum]
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    congr 1
    rw [integral_finset_sum_01 S _ fun n hn ↦ ?_]
    · exact Finset.sum_congr rfl hre_term
    · have h1 : ∀ θ : ℝ,
          (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re =
            Complex.reCLM
              (star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))) := by
        intro θ
        have hconj : star (Complex.exp (2 * Real.pi * Complex.I * n * θ)) =
            Complex.exp (-2 * Real.pi * Complex.I * n * θ) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
          ring
        rw [star_mul', hconj]
        simp only [Complex.reCLM_apply]
        congr 1
        ring
      simp_rw [h1]
      exact intervalIntegrable_re ((hF_coeff n hn).const_mul _)
  have hP_sq_int : ∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
    have hnorm : ∀ θ : ℝ, (‖P θ‖ ^ 2 : ℂ) = P θ * star (P θ) := by
      intro θ
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hcast : ((∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 : ℝ) : ℂ) =
        ∫ θ in (0 : ℝ)..1, (‖P θ‖ ^ 2 : ℂ) := by
      simp_rw [← Complex.ofReal_pow]
      exact (intervalIntegral.integral_ofReal).symm
    have hC : ∫ θ in (0 : ℝ)..1, (‖P θ‖ ^ 2 : ℂ) = ∑ n ∈ S, (‖c n‖ ^ 2 : ℂ) := by
      simp_rw [hnorm]
      have hexp : ∀ θ : ℝ, P θ * star (P θ) =
          ∑ n ∈ S, ∑ m ∈ S,
            c n * star (c m) * Complex.exp (2 * Real.pi * Complex.I * (n - m : ℤ) * θ) := by
        intro θ
        dsimp only [P]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hconj : star (Complex.exp (2 * Real.pi * Complex.I * m * θ)) =
            Complex.exp (-2 * Real.pi * Complex.I * m * θ) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
          ring
        rw [star_mul', hconj]
        calc c n * Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑θ) *
              (star (c m) * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑m * ↑θ))
            = c n * star (c m) * (Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑θ) *
                Complex.exp (-2 * ↑Real.pi * Complex.I * ↑m * ↑θ)) := by ring
          _ = c n * star (c m) *
                Complex.exp (2 * ↑Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * ↑θ) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
      simp_rw [hexp]
      rw [integral_finset_sum_01 S _ fun n _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [integral_finset_sum_01 S _ fun m _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      have hterm : ∀ m ∈ S,
            ∫ θ in (0 : ℝ)..1,
              c n * star (c m) * Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * θ) =
            if m = n then (‖c n‖ ^ 2 : ℂ) else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, integral_exp_unit (n - m)]
          by_cases hmn : m = n
          · subst hmn
            simp only [sub_self, ↓reduceIte, mul_one]
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          · have hne : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
            simp [hmn, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hn, ↓reduceIte]
    have hre := congrArg Complex.re hC
    rw [← hcast, Complex.ofReal_re, Complex.re_sum] at hre
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have hexpand : ∀ θ : ℝ,
      ‖F θ - P θ‖ ^ 2 = ‖F θ‖ ^ 2 - 2 * (F θ * star (P θ)).re + ‖P θ‖ ^ 2 := by
    intro θ
    have h1 : (‖F θ - P θ‖ ^ 2 : ℂ) = (F θ - P θ) * star (F θ - P θ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : (F θ - P θ) * star (F θ - P θ) =
        (‖F θ‖ ^ 2 : ℂ) - (F θ * star (P θ) + star (F θ * star (P θ))) + (‖P θ‖ ^ 2 : ℂ) := by
      rw [star_sub, star_mul', star_star]
      have hF : (‖F θ‖ ^ 2 : ℂ) = F θ * star (F θ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hP : (‖P θ‖ ^ 2 : ℂ) = P θ * star (P θ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hF, hP]
      ring
    have h3 : (F θ * star (P θ) + star (F θ * star (P θ))).re = 2 * (F θ * star (P θ)).re := by
      rw [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    have hre := congrArg Complex.re (h1.trans h2)
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.sub_re, Complex.add_re, h3] using
      hre
  have hP_sq_intble : IntervalIntegrable (fun θ ↦ ‖P θ‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hP_cont.norm.pow 2).intervalIntegrable 0 1
  have hcross_intble : IntervalIntegrable (fun θ ↦ 2 * (F θ * star (P θ)).re)
      MeasureTheory.volume 0 1 := by
    have hfun : ∀ θ : ℝ, 2 * (F θ * star (P θ)).re =
        2 * ∑ n ∈ S, (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re := by
      intro θ
      dsimp only [P]
      rw [star_sum, Finset.mul_sum, Complex.re_sum]
    simp_rw [hfun]
    refine IntervalIntegrable.const_mul ?_ 2
    refine intervalIntegrable_finset_sum_01 S _ fun n hn ↦ ?_
    have h1 : ∀ θ : ℝ,
        (F θ * star (c n * Complex.exp (2 * Real.pi * Complex.I * n * θ))).re =
          (star (c n) * (F θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))).re := by
      intro θ
      have hconj : star (Complex.exp (2 * Real.pi * Complex.I * n * θ)) =
          Complex.exp (-2 * Real.pi * Complex.I * n * θ) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        ring
      rw [star_mul', hconj]
      congr 1
      ring
    simp_rw [h1]
    exact intervalIntegrable_re ((hF_coeff n hn).const_mul _)
  simp_rw [hexpand] at hdiff_nn
  rw [intervalIntegral.integral_add (hF_sq.sub hcross_intble) hP_sq_intble,
    intervalIntegral.integral_sub hF_sq hcross_intble, hcross_int, hP_sq_int] at hdiff_nn
  linarith

/-- **Minor-arc $L^2$ Bessel bound** (`eq:cEN2bnd`):
$$\sum_{n \in S} |\mathcal{E}_N^U(n)|^2 \le \int_0^1 |1 - \mathfrak{T}(\theta)|^2
  |\widehat{\mathcal{R}_N^U}(\theta)|^2\, d\theta.$$ -/
theorem minorArc_L2_le (T Rhat : ℝ → ℂ) (S : Finset ℤ)
    (hE_sq : IntervalIntegrable (fun θ ↦ ‖(1 - T θ) * Rhat θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hE_coeff : ∀ n ∈ S, IntervalIntegrable
      (fun θ ↦ (1 - T θ) * Rhat θ * Complex.exp (-2 * Real.pi * Complex.I * n * θ))
      MeasureTheory.volume 0 1) :
    ∑ n ∈ S, ‖minorArcTerm T Rhat n‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, ‖1 - T θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 := by
  have h := bessel_ineq_unit (fun θ ↦ (1 - T θ) * Rhat θ) S hE_sq hE_coeff
  refine h.trans_eq ?_
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [norm_mul, mul_pow]

end Papers.arxiv_1205_4416
