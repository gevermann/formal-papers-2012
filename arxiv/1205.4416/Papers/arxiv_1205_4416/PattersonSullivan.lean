/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.HyperbolicSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patterson–Sullivan Theory, Busemann Cocycle, and Poincaré Series on $\mathbb{H}^3$

Formalizes the foundational $\mathbb{H}^3$ hyperbolic spectral-theoretic objects:
- Upper half-space Poisson kernel `h3PoissonKernel` and Busemann cocycle `h3Busemann`
  (both at finite boundary points $\xi \in \mathbb{C}$ and at $\infty$),
- Cocycle identity and the sharp Lipschitz bound
  $|\beta_\xi(p_1, p_2)| \le d_{\mathbb{H}^3}(p_1, p_2)$,
- Partial Poincaré series `poincarePartial` and Chebyshev orbital-counting bounds, and
- Bisector / two-sided $\mathbb{H}^3$-ball sandwich bounds for $g_1 \gamma g_2$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-- Upper half-space Poisson kernel $P(p, \xi) = \frac{r}{\|z - \xi\|^2 + r^2}$ at $p = (z, r)$
and $\xi \in \mathbb{C}$. -/
@[expose] noncomputable def h3PoissonKernel (p : H3Point) (ξ : ℂ) : ℝ :=
  p.r / (‖p.z - ξ‖ ^ 2 + p.r ^ 2)

theorem h3PoissonKernel_pos (p : H3Point) (ξ : ℂ) : 0 < h3PoissonKernel p ξ := by
  unfold h3PoissonKernel
  have hr : 0 < p.r := p.hr
  positivity

/-- Busemann cocycle $\beta_\xi(p_1, p_2) = \log \frac{P(p_2, \xi)}{P(p_1, \xi)}$ at
$\xi \in \mathbb{C}$. -/
@[expose] noncomputable def h3Busemann (ξ : ℂ) (p₁ p₂ : H3Point) : ℝ :=
  Real.log (h3PoissonKernel p₂ ξ / h3PoissonKernel p₁ ξ)

theorem h3Busemann_self (ξ : ℂ) (p : H3Point) : h3Busemann ξ p p = 0 := by
  unfold h3Busemann
  rw [div_self (h3PoissonKernel_pos p ξ).ne', Real.log_one]

theorem h3Busemann_antisymm (ξ : ℂ) (p₁ p₂ : H3Point) :
    h3Busemann ξ p₁ p₂ = -h3Busemann ξ p₂ p₁ := by
  unfold h3Busemann
  have h1 := (h3PoissonKernel_pos p₁ ξ).ne'
  have h2 := (h3PoissonKernel_pos p₂ ξ).ne'
  rw [← Real.log_inv, inv_div]

theorem h3Busemann_cocycle (ξ : ℂ) (p₁ p₂ p₃ : H3Point) :
    h3Busemann ξ p₁ p₃ = h3Busemann ξ p₁ p₂ + h3Busemann ξ p₂ p₃ := by
  unfold h3Busemann
  have h1 := h3PoissonKernel_pos p₁ ξ
  have h2 := h3PoissonKernel_pos p₂ ξ
  have h3 := h3PoissonKernel_pos p₃ ξ
  rw [← Real.log_mul (div_pos h2 h1).ne' (div_pos h3 h2).ne']
  congr 1
  field_simp

/-- Busemann cocycle at $\infty$: $\beta_\infty(p_1, p_2) = \log(r_2 / r_1)$. -/
@[expose] noncomputable def h3BusemannInf (p₁ p₂ : H3Point) : ℝ :=
  Real.log (p₂.r / p₁.r)

theorem h3BusemannInf_self (p : H3Point) : h3BusemannInf p p = 0 := by
  unfold h3BusemannInf
  rw [div_self p.hr.ne', Real.log_one]

theorem h3BusemannInf_cocycle (p₁ p₂ p₃ : H3Point) :
    h3BusemannInf p₁ p₃ = h3BusemannInf p₁ p₂ + h3BusemannInf p₂ p₃ := by
  unfold h3BusemannInf
  have h1 := p₁.hr
  have h2 := p₂.hr
  have h3 := p₃.hr
  rw [← Real.log_mul (div_pos h2 h1).ne' (div_pos h3 h2).ne']
  congr 1
  field_simp

private lemma abs_log_le_h3Dist_of_cosh {x : ℝ} (hx : 0 < x) {p₁ p₂ : H3Point}
    (hcosh : (x + x⁻¹) / 2 ≤ h3CoshDist p₁ p₂) :
    |Real.log x| ≤ h3Dist p₁ p₂ := by
  have hcosh_eq : Real.cosh (|Real.log x|) = (x + x⁻¹) / 2 := by
    rw [Real.cosh_abs, Real.cosh_eq, Real.exp_log hx, Real.exp_neg, Real.exp_log hx]
  have hle : Real.cosh (|Real.log x|) ≤ Real.cosh (h3Dist p₁ p₂) := by
    rw [hcosh_eq, h3CoshDist_eq_cosh_h3Dist]
    exact hcosh
  exact (Real.cosh_le_cosh.mp hle) |>.trans_eq (abs_of_nonneg (h3Dist_nonneg p₁ p₂))
    |>.trans' (by rw [abs_of_nonneg (abs_nonneg _)])

theorem abs_h3BusemannInf_le_h3Dist (p₁ p₂ : H3Point) :
    |h3BusemannInf p₁ p₂| ≤ h3Dist p₁ p₂ := by
  unfold h3BusemannInf
  have hr1 : 0 < p₁.r := p₁.hr
  have hr2 : 0 < p₂.r := p₂.hr
  refine abs_log_le_h3Dist_of_cosh (div_pos hr2 hr1) ?_
  unfold h3CoshDist
  rw [Complex.normSq_eq_norm_sq]
  have hz_nn : 0 ≤ ‖p₁.z - p₂.z‖ ^ 2 := sq_nonneg _
  have h1 : (p₂.r / p₁.r + (p₂.r / p₁.r)⁻¹) / 2 =
      1 + (p₁.r - p₂.r) ^ 2 / (2 * p₁.r * p₂.r) := by
    field_simp
    ring
  rw [h1]
  gcongr
  linarith

/-- Sharp Lipschitz bound $|\beta_\xi(p_1, p_2)| \le d_{\mathbb{H}^3}(p_1, p_2)$ for every
boundary point $\xi \in \mathbb{C}$. -/
theorem abs_h3Busemann_le_h3Dist (ξ : ℂ) (p₁ p₂ : H3Point) :
    |h3Busemann ξ p₁ p₂| ≤ h3Dist p₁ p₂ := by
  unfold h3Busemann
  have hP1 := h3PoissonKernel_pos p₁ ξ
  have hP2 := h3PoissonKernel_pos p₂ ξ
  refine abs_log_le_h3Dist_of_cosh (div_pos hP2 hP1) ?_
  let u₁ : ℝ := ‖p₁.z - ξ‖
  let u₂ : ℝ := ‖p₂.z - ξ‖
  let a₁ : ℝ := u₁ ^ 2 + p₁.r ^ 2
  let a₂ : ℝ := u₂ ^ 2 + p₂.r ^ 2
  have hr1 : 0 < p₁.r := p₁.hr
  have hr2 : 0 < p₂.r := p₂.hr
  have ha1 : 0 < a₁ := by dsimp [a₁]; positivity
  have ha2 : 0 < a₂ := by dsimp [a₂]; positivity
  have hlagrange :
      (p₁.r * a₂ - p₂.r * a₁) ^ 2 ≤ a₁ * a₂ * ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) := by
    have hid : a₁ * a₂ * ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) -
        (p₁.r * a₂ - p₂.r * a₁) ^ 2 = (u₁ * a₂ - u₂ * a₁) ^ 2 := by
      dsimp only [a₁, a₂]
      ring
    linarith [sq_nonneg (u₁ * a₂ - u₂ * a₁)]
  have htri : (u₁ - u₂) ^ 2 ≤ ‖p₁.z - p₂.z‖ ^ 2 := by
    have h1 : |u₁ - u₂| ≤ ‖(p₁.z - ξ) - (p₂.z - ξ)‖ := abs_norm_sub_norm_le _ _
    have h2 : (p₁.z - ξ) - (p₂.z - ξ) = p₁.z - p₂.z := by ring
    rw [h2] at h1
    calc (u₁ - u₂) ^ 2 = |u₁ - u₂| ^ 2 := (sq_abs _).symm
      _ ≤ ‖p₁.z - p₂.z‖ ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (u₁ - u₂), norm_nonneg (p₁.z - p₂.z)]) h1
  have hstep1 :
      (h3PoissonKernel p₂ ξ / h3PoissonKernel p₁ ξ +
        (h3PoissonKernel p₂ ξ / h3PoissonKernel p₁ ξ)⁻¹) / 2 - 1 =
      (p₁.r * a₂ - p₂.r * a₁) ^ 2 / (2 * p₁.r * p₂.r * a₁ * a₂) := by
    unfold h3PoissonKernel
    dsimp only [a₁, a₂, u₁, u₂]
    field_simp
    ring
  have hstep2 :
      (p₁.r * a₂ - p₂.r * a₁) ^ 2 / (2 * p₁.r * p₂.r * a₁ * a₂) ≤
      ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) / (2 * p₁.r * p₂.r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (p₁.r * a₂ - p₂.r * a₁) ^ 2 * (2 * p₁.r * p₂.r)
        ≤ (a₁ * a₂ * ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2)) * (2 * p₁.r * p₂.r) :=
          mul_le_mul_of_nonneg_right hlagrange (by positivity)
      _ = ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) * (2 * p₁.r * p₂.r * a₁ * a₂) := by ring
  have hstep3 :
      ((u₁ - u₂) ^ 2 + (p₁.r - p₂.r) ^ 2) / (2 * p₁.r * p₂.r) ≤
      (‖p₁.z - p₂.z‖ ^ 2 + (p₁.r - p₂.r) ^ 2) / (2 * p₁.r * p₂.r) := by
    gcongr
  unfold h3CoshDist
  rw [Complex.normSq_eq_norm_sq]
  linarith

/-- Partial Poincaré series $P_F(s) = \sum_{\gamma \in F} e^{-s \, d(\gamma o, o)}$ for a
finite subset $F \subset \mathrm{SL}_2(\mathbb{C})$. -/
@[expose] noncomputable def poincarePartial
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ)) (s : ℝ) : ℝ :=
  ∑ γ ∈ F, Real.exp (-s * h3Dist (h3Act γ h3Basepoint) h3Basepoint)

theorem poincarePartial_nonneg (F : Finset (SpecialLinearGroup (Fin 2) ℂ)) (s : ℝ) :
    0 ≤ poincarePartial F s :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

theorem poincarePartial_antitone (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    poincarePartial F s₂ ≤ poincarePartial F s₁ := by
  refine Finset.sum_le_sum fun γ _ ↦ Real.exp_le_exp.mpr ?_
  have hd : 0 ≤ h3Dist (h3Act γ h3Basepoint) h3Basepoint := h3Dist_nonneg _ _
  nlinarith

/-- Chebyshev / Markov orbital-counting upper bound: for any $s \ge 0$ and $R \in \mathbb{R}$,
$\#\{\gamma \in F \mid d(\gamma o, o) \le R\} \le e^{s R} P_F(s)$. -/
theorem h3BallCard_le_exp_mul_poincarePartial
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ)) {s : ℝ} (hs : 0 ≤ s) (R : ℝ) :
    ((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R)).card : ℝ) ≤
      Real.exp (s * R) * poincarePartial F s := by
  let B := F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R)
  have h1 : (B.card : ℝ) * Real.exp (-s * R) ≤
      ∑ g ∈ B, Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun g hg ↦ Real.exp_le_exp.mpr ?_
    have hR := (Finset.mem_filter.mp hg).2
    nlinarith
  have h2 : ∑ g ∈ B, Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) ≤
      poincarePartial F s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ (Real.exp_pos _).le)
  have h3 : (B.card : ℝ) * Real.exp (-s * R) ≤ poincarePartial F s := h1.trans h2
  calc (B.card : ℝ)
      = (B.card : ℝ) * Real.exp (-s * R) * Real.exp (s * R) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ poincarePartial F s * Real.exp (s * R) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (s * R) * poincarePartial F s := mul_comm _ _

/-- **Two-sided bisector $\mathbb{H}^3$-ball sandwich**: for any $g_1, g_2, \gamma \in
\mathrm{SL}_2(\mathbb{C})$, $d(g_1 \gamma g_2 o, o)$ differs from $d(\gamma o, o)$ by at most
$d(g_1 o, o) + d(g_2 o, o)$, yielding lower and upper $\mathbb{H}^3$-ball count inclusions. -/
theorem abs_h3Dist_sandwich_sub_le (g₁ γ g₂ : SpecialLinearGroup (Fin 2) ℂ) :
    |h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint -
        h3Dist (h3Act γ h3Basepoint) h3Basepoint| ≤
      h3Dist (h3Act g₁ h3Basepoint) h3Basepoint +
        h3Dist (h3Act g₂ h3Basepoint) h3Basepoint := by
  have h1a : h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤
      h3Dist (h3Act (g₁ * γ) h3Basepoint) h3Basepoint +
        h3Dist (h3Act g₂ h3Basepoint) h3Basepoint := h3Dist_basepoint_mul_le (g₁ * γ) g₂
  have h1b : h3Dist (h3Act (g₁ * γ) h3Basepoint) h3Basepoint ≤
      h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint +
        h3Dist (h3Act g₂ h3Basepoint) h3Basepoint := by
    have hmul := h3Dist_basepoint_mul_le (g₁ * γ * g₂) g₂⁻¹
    rw [mul_assoc, mul_inv_cancel, mul_one, h3Dist_basepoint_inv] at hmul
    exact hmul
  have h2 := abs_le.mp (abs_h3Dist_basepoint_mul_sub_le g₁ γ)
  rw [abs_le]
  constructor <;> linarith

theorem bisector_h3BallCard_bounds
    (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    (g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ) (R : ℝ) :
    let r₁₂ : ℝ := h3Dist (h3Act g₁ h3Basepoint) h3Basepoint +
      h3Dist (h3Act g₂ h3Basepoint) h3Basepoint
    (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R - r₁₂)).card ≤
      (F.filter (fun γ ↦ h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card ∧
    (F.filter (fun γ ↦ h3Dist (h3Act (g₁ * γ * g₂) h3Basepoint) h3Basepoint ≤ R)).card ≤
      (F.filter (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R + r₁₂)).card := by
  intro r₁₂
  constructor
  · refine Finset.card_le_card fun γ hγ ↦ ?_
    obtain ⟨hγF, hle⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨hγF, ?_⟩
    have hdiff := (abs_le.mp (abs_h3Dist_sandwich_sub_le g₁ γ g₂)).2
    linarith
  · refine Finset.card_le_card fun γ hγ ↦ ?_
    obtain ⟨hγF, hle⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨hγF, ?_⟩
    have hdiff := (abs_le.mp (abs_h3Dist_sandwich_sub_le g₁ γ g₂)).1
    linarith

/-- Möbius action of $g \in \mathrm{SL}_2(\mathbb{C})$ on $\xi \in \mathbb{C}$
(away from the pole $c \xi + d = 0$). -/
@[expose] noncomputable def mobiusAct (g : SpecialLinearGroup (Fin 2) ℂ) (ξ : ℂ) : ℂ :=
  (g.1 0 0 * ξ + g.1 0 1) / (g.1 1 0 * ξ + g.1 1 1)

/-- **$\mathrm{SL}_2(\mathbb{C})$-equivariance of the upper half-space Poisson kernel**:
$P(g \cdot p, g \cdot \xi) = |c \xi + d|^2 P(p, \xi)$ whenever $c \xi + d \ne 0$. -/
theorem h3PoissonKernel_h3Act (g : SpecialLinearGroup (Fin 2) ℂ) (p : H3Point) {ξ : ℂ}
    (hξ : g.1 1 0 * ξ + g.1 1 1 ≠ 0) :
    h3PoissonKernel (h3Act g p) (mobiusAct g ξ) =
      Complex.normSq (g.1 1 0 * ξ + g.1 1 1) * h3PoissonKernel p ξ := by
  let a := g.1 0 0
  let b := g.1 0 1
  let c := g.1 1 0
  let d := g.1 1 1
  have hdet : a * d - b * c = 1 := by
    have h := g.prop
    rw [Matrix.det_fin_two] at h
    exact h
  let D := h3Denom g p
  have hD_pos : 0 < D := h3Denom_pos g p
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  let w : ℂ := starRingEnd ℂ (c * p.z + d) * (p.z - ξ) + starRingEnd ℂ c * (p.r ^ 2 : ℂ)
  have hdiff : (h3Act g p).z - mobiusAct g ξ = w / ((D : ℂ) * (c * ξ + d)) := by
    dsimp only [h3Act, mobiusAct, D, w, a, b, c, d]
    rw [div_sub_div _ _ hD_ne hξ]
    congr 1
    have hD_eq : (D : ℂ) =
        (c * p.z + d) * starRingEnd ℂ (c * p.z + d) +
          c * starRingEnd ℂ c * (p.r ^ 2 : ℂ) := by
      dsimp only [D, h3Denom, a, b, c, d]
      push_cast
      rw [Complex.mul_conj, Complex.mul_conj]
    rw [hD_eq]
    have halg :
        ((a * p.z + b) * starRingEnd ℂ (c * p.z + d) +
            a * starRingEnd ℂ c * (p.r : ℂ) ^ 2) * (c * ξ + d) -
          (a * ξ + b) * ((c * p.z + d) * starRingEnd ℂ (c * p.z + d) +
            c * starRingEnd ℂ c * (p.r : ℂ) ^ 2) =
        starRingEnd ℂ (c * p.z + d) * (p.z - ξ) + starRingEnd ℂ c * (p.r : ℂ) ^ 2 := by
      have h1 :
          ((a * p.z + b) * starRingEnd ℂ (c * p.z + d) +
              a * starRingEnd ℂ c * (p.r : ℂ) ^ 2) * (c * ξ + d) -
            (a * ξ + b) * ((c * p.z + d) * starRingEnd ℂ (c * p.z + d) +
              c * starRingEnd ℂ c * (p.r : ℂ) ^ 2) =
          (starRingEnd ℂ (c * p.z + d) * (p.z - ξ) +
            starRingEnd ℂ c * (p.r : ℂ) ^ 2) * (a * d - b * c) := by ring
      rw [h1, hdet, mul_one]
    rw [mul_comm _ (g.1 0 0 * ξ + g.1 0 1)]
    exact halg
  have hnorm_id :
      Complex.normSq w + p.r ^ 2 * Complex.normSq (c * ξ + d) =
        D * (Complex.normSq (p.z - ξ) + p.r ^ 2) := by
    have hc_eq :
        w * starRingEnd ℂ w +
          (p.r ^ 2 : ℂ) * ((c * ξ + d) * starRingEnd ℂ (c * ξ + d)) =
        (D : ℂ) * ((p.z - ξ) * starRingEnd ℂ (p.z - ξ) + (p.r ^ 2 : ℂ)) := by
      have hD_eq : (D : ℂ) = (c * p.z + d) * starRingEnd ℂ (c * p.z + d) +
          c * starRingEnd ℂ c * (p.r ^ 2 : ℂ) := by
        dsimp only [D, h3Denom, a, b, c, d]
        push_cast
        rw [Complex.mul_conj, Complex.mul_conj]
      rw [hD_eq]
      dsimp only [w]
      simp only [map_add, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal, map_pow]
      ring
    have hre := congrArg Complex.re hc_eq
    simpa only [Complex.add_re, Complex.mul_conj, Complex.ofReal_re,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add] using hre
  unfold h3PoissonKernel
  rw [hdiff]
  dsimp only [h3Act]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
  have hcξ_pos : 0 < Complex.normSq (c * ξ + d) := Complex.normSq_pos.mpr hξ
  have hden_pos : 0 < Complex.normSq (p.z - ξ) + p.r ^ 2 := by
    have := p.hr
    have := Complex.normSq_nonneg (p.z - ξ)
    positivity
  calc (p.r / D) / (Complex.normSq w / (D * D * Complex.normSq (c * ξ + d)) + (p.r / D) ^ 2)
      = (p.r * D * Complex.normSq (c * ξ + d)) /
          (Complex.normSq w + p.r ^ 2 * Complex.normSq (c * ξ + d)) := by
        field_simp [hD_pos.ne', hcξ_pos.ne']
    _ = (p.r * D * Complex.normSq (c * ξ + d)) /
          (D * (Complex.normSq (p.z - ξ) + p.r ^ 2)) := by rw [hnorm_id]
    _ = Complex.normSq (c * ξ + d) * (p.r / (Complex.normSq (p.z - ξ) + p.r ^ 2)) := by
        field_simp [hD_pos.ne', hden_pos.ne']

/-- **$\mathrm{SL}_2(\mathbb{C})$-invariance of the Busemann cocycle**:
$\beta_{g \cdot \xi}(g \cdot p_1, g \cdot p_2) = \beta_\xi(p_1, p_2)$ whenever
$c \xi + d \ne 0$. -/
theorem h3Busemann_h3Act (g : SpecialLinearGroup (Fin 2) ℂ) (p₁ p₂ : H3Point) {ξ : ℂ}
    (hξ : g.1 1 0 * ξ + g.1 1 1 ≠ 0) :
    h3Busemann (mobiusAct g ξ) (h3Act g p₁) (h3Act g p₂) = h3Busemann ξ p₁ p₂ := by
  unfold h3Busemann
  rw [h3PoissonKernel_h3Act g p₁ hξ, h3PoissonKernel_h3Act g p₂ hξ]
  have hcs : Complex.normSq (g.1 1 0 * ξ + g.1 1 1) ≠ 0 :=
    (Complex.normSq_pos.mpr hξ).ne'
  rw [mul_div_mul_left _ _ hcs]

/-- **Patterson–Sullivan Harnack inequality** for the Poincaré series at a shifted basepoint
$p \in \mathbb{H}^3$: for any $s \ge 0$,
$$e^{-s \, d(p, o)} P_F(s) \le \sum_{\gamma \in F} e^{-s \, d(p, \gamma o)}
  \le e^{s \, d(p, o)} P_F(s).$$ -/
theorem patterson_harnack (F : Finset (SpecialLinearGroup (Fin 2) ℂ))
    (p : H3Point) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s * h3Dist p h3Basepoint) * poincarePartial F s ≤
      ∑ γ ∈ F, Real.exp (-s * h3Dist p (h3Act γ h3Basepoint)) ∧
    ∑ γ ∈ F, Real.exp (-s * h3Dist p (h3Act γ h3Basepoint)) ≤
      Real.exp (s * h3Dist p h3Basepoint) * poincarePartial F s := by
  unfold poincarePartial
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri := h3Dist_triangle p h3Basepoint (h3Act γ h3Basepoint)
    have hsymm := h3Dist_symm (h3Act γ h3Basepoint) h3Basepoint
    nlinarith
  · refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri := h3Dist_triangle h3Basepoint p (h3Act γ h3Basepoint)
    have hsymm1 := h3Dist_symm h3Basepoint p
    have hsymm2 := h3Dist_symm h3Basepoint (h3Act γ h3Basepoint)
    nlinarith

end Papers.arxiv_1205_4416
