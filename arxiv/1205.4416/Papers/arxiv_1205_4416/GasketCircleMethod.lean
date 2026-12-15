/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.MajorMinorAssembly
public import Papers.arxiv_1205_4416.DescartesAndApollonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gasket Circle-Method Exceptional-Set Assembly

Connects the explicit Farey-spike major-arc lower bound from ball-level coset equidistribution
(`majorArc_lower_with_fareySpike_of_equidist`), the Archimedean curvature-cutoff lower bound
(`archimedean_card_lower_of_h3BallCount`), the three-regime minor-arc $L^2$ bound
(`fareySpike_exceptional_set_bound`), and the Apollonian gasket representation
(`gasketCurvatures`) into an end-to-end exceptional-set bound for `adm.filter (∉ gasketCurvatures)`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-- **Exceptional-Set Bound from Ball-Level Equidistribution & Minor-Arc $L^2$ Energy**:
combines `majorArc_lower_with_fareySpike_of_equidist`, `archimedean_card_lower_of_h3BallCount`,
`fourierCoeffUnit_expSum_eq_card`, and `fareySpike_exceptional_set_bound` to bound the number
of `n ∈ adm` not represented as `n_γ γ = n` (`γ ∈ F`) by `B_E / L_min ^ 2`. -/
theorem fareySpike_exceptional_set_of_equidist
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ) (adm : Finset ℕ)
    (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hphase_mod : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
      n_γ γ - (n : ℤ) ≡ phase q (coset q γ) [ZMOD q])
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (N K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hC_main : 0 < C_main) (hC_mix : 0 ≤ C_mix) (hΔ : 0 ≤ Δ_val)
    (hc_S : 0 < c_S) (hC_val : 0 < C_val)
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (hF_ball : ∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)
    (hval_le : ∀ n ∈ adm, ∀ γ ∈ F, |((n_γ γ - (n : ℤ) : ℤ) : ℝ)| ≤ C_val * sl2NormSq γ)
    (hN_large : 5 * K₀ * C_val ≤ N)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (herr_dom : let R_arch := Real.log (N / (5 * K₀ * C_val))
      2 * C_err * Real.exp (Θ₀ * R_arch) ≤ C_main * Real.exp (δ * R_arch))
    (M : ℕ) (hM : 1 ≤ M) (r : ℕ → ℝ) (val_shell : ℕ → ℝ → ℝ)
    (hr0 : r 0 = 0) (hrM : r M = R) (hrmono : ∀ k < M, r k ≤ r (k + 1))
    (hval_shell : ∀ n ∈ adm, ∀ k < M, ∀ g ∈ F,
      r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
      |((n_γ g - (n : ℤ) : ℤ) : ℝ) - val_shell k (n : ℝ)| ≤ Δ_val)
    (hequidist : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ t : ℝ, 0 ≤ t → t ≤ R →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
        (1 / (idx q : ℝ)) * ((F.filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
        C_mix * (Real.exp R) ^ Θ₁)
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (herr : ∀ n ∈ adm,
      let E_coset : ℝ :=
        2 * (2 * Real.pi * (K₀ / N) * Δ_val) * (F.card : ℝ) +
          2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S *
          archimedeanWeight F (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) N K₀)
    (E_lo E_mid E_hi : ℝ → ℂ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) *
        (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))‖ ≤
        ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hE_ub : 3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E) :
    let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ)
    let L_min : ℝ := (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1)
    ((adm.filter (fun n : ℕ ↦ ¬ ∃ γ ∈ F, n_γ γ = (n : ℤ))).card : ℝ) ≤
      B_E / L_min ^ 2 := by
  intro c_arch L_min
  let Rhat : ℝ → ℂ :=
    fun θ ↦ ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ))
  have hRhat_cont : Continuous Rhat := by
    dsimp only [Rhat]
    fun_prop
  have hRhat_eq : (fun θ : ℝ ↦
      ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * θ * (n_γ γ : ℝ))) = Rhat := by
    ext θ
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [Complex.ofReal_intCast]
  have hL_pos : 0 < L_min := by
    have hc_arch_pos : 0 < c_arch := by
      dsimp only [c_arch]
      positivity
    dsimp only [L_min]
    positivity
  have hM_lb : ∀ n ∈ adm, L_min ≤ (majorArcTerm (fareySpike Q₀ N K₀) Rhat (n : ℤ)).re := by
    intro n hn
    have harch := archimedean_card_lower_of_h3BallCount F
      (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) N K₀ C_val δ Θ₀ C_main C_err
      hN hK₀ hC_val (hval_le n hn) hN_large hcount_1 herr_dom
    have hlow := majorArc_lower_with_fareySpike_of_equidist F n_γ (n : ℤ) Q₀ hQ₀ G₀ coset
      phase idx (hphase_mod n hn) hG₀_card N K₀ R δ Θ₁ C_mix Δ_val c_S c_arch
      hN hK₀ hdisj hC_mix hΔ hc_S.le hidx hF_ball M hM r (fun k ↦ val_shell k (n : ℝ))
      hr0 hrM hrmono (hval_shell n hn) hequidist hS_re harch (herr n hn)
    simpa only [hRhat_eq] using hlow
  have hZ_bd := fareySpike_exceptional_set_bound Q₀ N K₀ L_min B_E hL_pos
    Rhat E_lo E_mid E_hi hRhat_cont adm hInt_lo hInt_mid hInt_hi hdom hM_lb hE_ub
  have hsub : adm.filter (fun n : ℕ ↦ ¬ ∃ γ ∈ F, n_γ γ = (n : ℤ)) ⊆
      adm.filter (fun n : ℕ ↦ (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hfc := fourierCoeffUnit_expSum_eq_card F n_γ (n : ℤ)
    have hcard0 : (F.filter (fun γ ↦ n_γ γ = (n : ℤ))).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun γ hγ ↦ fun heq ↦
        hn.2 ⟨γ, hγ, heq⟩)
    change (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0
    rw [hfc, hcard0]
    simp
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hZ_bd

/-- **Gasket Curvature Exceptional-Set Bound from Ball-Level Equidistribution & Minor-Arc $L^2$**:
if every `γ ∈ F` produces a curvature `n_γ γ ∈ gasketCurvatures v₀`, then the number of
`n ∈ adm` missing from `gasketCurvatures v₀` is at most `B_E / L_min ^ 2`. -/
theorem gasket_exceptional_set_of_equidist
    (v₀ : Fin 4 → ℤ)
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ) (adm : Finset ℕ)
    (hmem : ∀ γ ∈ F, n_γ γ ∈ gasketCurvatures v₀)
    (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hphase_mod : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
      n_γ γ - (n : ℤ) ≡ phase q (coset q γ) [ZMOD q])
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (N K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hC_main : 0 < C_main) (hC_mix : 0 ≤ C_mix) (hΔ : 0 ≤ Δ_val)
    (hc_S : 0 < c_S) (hC_val : 0 < C_val)
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (hF_ball : ∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)
    (hval_le : ∀ n ∈ adm, ∀ γ ∈ F, |((n_γ γ - (n : ℤ) : ℤ) : ℝ)| ≤ C_val * sl2NormSq γ)
    (hN_large : 5 * K₀ * C_val ≤ N)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (herr_dom : let R_arch := Real.log (N / (5 * K₀ * C_val))
      2 * C_err * Real.exp (Θ₀ * R_arch) ≤ C_main * Real.exp (δ * R_arch))
    (M : ℕ) (hM : 1 ≤ M) (r : ℕ → ℝ) (val_shell : ℕ → ℝ → ℝ)
    (hr0 : r 0 = 0) (hrM : r M = R) (hrmono : ∀ k < M, r k ≤ r (k + 1))
    (hval_shell : ∀ n ∈ adm, ∀ k < M, ∀ g ∈ F,
      r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
      |((n_γ g - (n : ℤ) : ℤ) : ℝ) - val_shell k (n : ℝ)| ≤ Δ_val)
    (hequidist : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ t : ℝ, 0 ≤ t → t ≤ R →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
        (1 / (idx q : ℝ)) * ((F.filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
        C_mix * (Real.exp R) ^ Θ₁)
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (herr : ∀ n ∈ adm,
      let E_coset : ℝ :=
        2 * (2 * Real.pi * (K₀ / N) * Δ_val) * (F.card : ℝ) +
          2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S *
          archimedeanWeight F (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) N K₀)
    (E_lo E_mid E_hi : ℝ → ℂ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) *
        (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))‖ ≤
        ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hE_ub : 3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E) :
    let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ)
    let L_min : ℝ := (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1)
    open scoped Classical in
    ((adm.filter (fun n : ℕ ↦ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
      B_E / L_min ^ 2 := by
  intro c_arch L_min
  open scoped Classical in
  have hmain := fareySpike_exceptional_set_of_equidist F n_γ adm Q₀ hQ₀ G₀ coset phase idx
    hphase_mod hG₀_card N K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E
    hN hK₀ hdisj hC_main hC_mix hΔ hc_S hC_val hidx hF_ball hval_le hN_large
    hcount_1 herr_dom M hM r val_shell hr0 hrM hrmono hval_shell hequidist hS_re herr
    E_lo E_mid E_hi hInt_lo hInt_mid hInt_hi hdom hE_ub
  open scoped Classical in
  have hsub : adm.filter (fun n : ℕ ↦ (n : ℤ) ∉ gasketCurvatures v₀) ⊆
      adm.filter (fun n : ℕ ↦ ¬ ∃ γ ∈ F, n_γ γ = (n : ℤ)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun ⟨γ, hγ, heq⟩ ↦ hn.2 ?_⟩
    rw [← heq]
    exact hmem γ hγ
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hmain

end Papers.arxiv_1205_4416
