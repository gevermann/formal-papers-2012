/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSpin
public import Papers.arxiv_1205_4416.PattersonSullivan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Exponent of the Apollonian Spin Group

Establishes the unconditional Poincaré-series critical exponent
`apollonianCriticalExponent = sInf { s | apollonianPoincareBounded s }` of
`apollonianSpinGroup ≤ SL₂(ℤ[i])`:
- `sl2GaussianBall_card_le` & `apollonianSpinBall_card_le`: explicit box upper bound
  `#(apollonianSpinBall R) ≤ 6250000 * exp (4 * R)` for all `R ≥ 0`,
- `apollonianPoincareBounded_of_four_lt`: uniform Poincaré-series convergence for `s > 4`,
- `not_apollonianPoincareBounded_of_lt`: divergence for `s < Real.log 2 / Real.log 18` via
  `apollonianSpinBall_card_ge_two_pow` and `h3BallCard_le_exp_mul_poincarePartial`, and
- `apollonianCriticalExponent_bounds`: `0 < Real.log 2 / Real.log 18 ≤ δ ≤ 4`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-- Explicit cardinality upper bound for the Bianchi hyperbolic lattice ball `sl2GaussianBall R`:
for `R ≥ 0`, `#(sl2GaussianBall R) ≤ (5 ^ 8 * 16) * Real.exp (4 * R)`. -/
theorem sl2GaussianBall_card_le (R : ℝ) (hR : 0 ≤ R) :
    ((sl2GaussianBall R).card : ℝ) ≤ (5 ^ 8 * 16 : ℝ) * Real.exp (4 * R) := by
  let B : ℕ := Nat.ceil (Real.sqrt (2 * Real.exp R))
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let box : Finset (Fin 8 → ℤ) := Fintype.piFinset (fun _ : Fin 8 ↦ I)
  let f : Matrix.SpecialLinearGroup (Fin 2) GaussianInt → Fin 8 → ℤ := fun g k ↦
    match k with
    | ⟨0, _⟩ => (g.1 0 0).re
    | ⟨1, _⟩ => (g.1 0 0).im
    | ⟨2, _⟩ => (g.1 0 1).re
    | ⟨3, _⟩ => (g.1 0 1).im
    | ⟨4, _⟩ => (g.1 1 0).re
    | ⟨5, _⟩ => (g.1 1 0).im
    | ⟨6, _⟩ => (g.1 1 1).re
    | ⟨7, _⟩ => (g.1 1 1).im
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · ext
      · exact congr_fun h ⟨0, by decide⟩
      · exact congr_fun h ⟨1, by decide⟩
    · ext
      · exact congr_fun h ⟨2, by decide⟩
      · exact congr_fun h ⟨3, by decide⟩
    · ext
      · exact congr_fun h ⟨4, by decide⟩
      · exact congr_fun h ⟨5, by decide⟩
    · ext
      · exact congr_fun h ⟨6, by decide⟩
      · exact congr_fun h ⟨7, by decide⟩
  have hsub : (sl2GaussianBall R).image f ⊆ box := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_sl2GaussianBall] at hg
    have hnorm := sl2NormSq_le_of_h3Dist_basepoint_le (sl2GaussianToComplex g) hg
    rw [sl2NormSq_sl2GaussianToComplex] at hnorm
    have hbound : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ 2 * Real.exp R → z ∈ I := by
      intro z hz
      have habs : |(z : ℝ)| ≤ (B : ℝ) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hz).trans (Nat.le_ceil _)
      have hpair := abs_le.mp habs
      simp only [I, Finset.mem_Icc]
      exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
    refine Fintype.mem_piFinset.mpr fun k ↦ ?_
    fin_cases k <;> apply hbound <;>
      nlinarith [sq_nonneg ((g.1 0 0).re : ℝ), sq_nonneg ((g.1 0 0).im : ℝ),
        sq_nonneg ((g.1 0 1).re : ℝ), sq_nonneg ((g.1 0 1).im : ℝ),
        sq_nonneg ((g.1 1 0).re : ℝ), sq_nonneg ((g.1 1 0).im : ℝ),
        sq_nonneg ((g.1 1 1).re : ℝ), sq_nonneg ((g.1 1 1).im : ℝ)]
  have hcard_I : I.card = 2 * B + 1 := by
    simp only [I, Int.card_Icc]
    omega
  have hcard_box : box.card = (2 * B + 1) ^ 8 := by
    simp [box, Fintype.card_piFinset, hcard_I]
  have hcard_le : (sl2GaussianBall R).card ≤ (2 * B + 1) ^ 8 := by
    calc (sl2GaussianBall R).card
        = ((sl2GaussianBall R).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ box.card := Finset.card_le_card hsub
      _ = (2 * B + 1) ^ 8 := hcard_box
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.exp R) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.exp R := by linarith [Real.one_le_exp hR]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * Real.exp R) := Real.sqrt_le_sqrt h1
  have hB_le : (B : ℝ) < Real.sqrt (2 * Real.exp R) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h2B1_le : (2 * (B : ℝ) + 1) ≤ 5 * Real.sqrt (2 * Real.exp R) := by linarith
  have hpow8 : (5 * Real.sqrt (2 * Real.exp R)) ^ 8 = (5 ^ 8 * 16 : ℝ) * Real.exp (4 * R) := by
    have hsq : Real.sqrt (2 * Real.exp R) ^ 2 = 2 * Real.exp R :=
      Real.sq_sqrt (by positivity)
    have h8 : Real.sqrt (2 * Real.exp R) ^ 8 = (2 * Real.exp R) ^ 4 := by
      calc Real.sqrt (2 * Real.exp R) ^ 8
          = (Real.sqrt (2 * Real.exp R) ^ 2) ^ 4 := by ring
        _ = (2 * Real.exp R) ^ 4 := by rw [hsq]
    have hexp4 : (Real.exp R) ^ 4 = Real.exp (4 * R) := by
      rw [← Real.exp_nat_mul]; norm_num
    calc (5 * Real.sqrt (2 * Real.exp R)) ^ 8
        = 5 ^ 8 * Real.sqrt (2 * Real.exp R) ^ 8 := by ring
      _ = 5 ^ 8 * (2 * Real.exp R) ^ 4 := by rw [h8]
      _ = 5 ^ 8 * 16 * (Real.exp R) ^ 4 := by ring
      _ = (5 ^ 8 * 16 : ℝ) * Real.exp (4 * R) := by rw [hexp4]
  have hcast : ((sl2GaussianBall R).card : ℝ) ≤ (2 * (B : ℝ) + 1) ^ 8 := by
    exact_mod_cast hcard_le
  exact hcast.trans ((pow_le_pow_left₀ (by positivity) h2B1_le 8).trans_eq hpow8)

theorem apollonianSpinBall_card_le (R : ℝ) (hR : 0 ≤ R) :
    ((apollonianSpinBall R).card : ℝ) ≤ (5 ^ 8 * 16 : ℝ) * Real.exp (4 * R) := by
  have hsub : apollonianSpinBall R ⊆ sl2GaussianBall R := by
    open scoped Classical in
    exact Finset.filter_subset _ _
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (sl2GaussianBall_card_le R hR)

/-- Uniform convergence predicate for the Poincaré series of `apollonianSpinGroup` at
exponent `s`. -/
@[expose] def apollonianPoincareBounded (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
    poincarePartial ((apollonianSpinBall R).image sl2GaussianToComplex) s ≤ C

/-- Uniform Poincaré-series convergence for `apollonianSpinGroup` at every `s > 4`. -/
theorem apollonianPoincareBounded_of_four_lt {s : ℝ} (hs : 4 < s) :
    apollonianPoincareBounded s := by
  have hs0 : 0 ≤ s := by linarith
  have hratio_lt1 : Real.exp (-(s - 4)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hdenom_pos : 0 < 1 - Real.exp (-(s - 4)) := sub_pos.mpr hratio_lt1
  let C₀ : ℝ := (5 ^ 8 * 16 : ℝ) * Real.exp 4
  refine ⟨C₀ / (1 - Real.exp (-(s - 4))), fun R hR ↦ ?_⟩
  let N : ℕ := Nat.ceil R + 1
  let F := (apollonianSpinBall R).image sl2GaussianToComplex
  let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
    fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
  have hcover : F ⊆ (Finset.range N).biUnion
      (fun k ↦ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)) := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    have hd_le : d (sl2GaussianToComplex g₀) ≤ R := (mem_apollonianSpinBall R g₀).mp hg₀ |>.1
    have hd_nn : 0 ≤ d (sl2GaussianToComplex g₀) := h3Dist_nonneg _ _
    let k : ℕ := Nat.floor (d (sl2GaussianToComplex g₀))
    refine Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hk_le : (k : ℝ) ≤ d (sl2GaussianToComplex g₀) := Nat.floor_le hd_nn
      have hk_le_ceil : (k : ℝ) ≤ (Nat.ceil R : ℝ) := hk_le.trans (hd_le.trans (Nat.le_ceil R))
      have hk_nat : k ≤ Nat.ceil R := by exact_mod_cast hk_le_ceil
      omega
    · simp only [Finset.mem_filter]
      exact ⟨hg, Nat.floor_le hd_nn, Nat.lt_floor_add_one _⟩
  have hpoinc_le : poincarePartial F s ≤
      ∑ k ∈ Finset.range N,
        ∑ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1), Real.exp (-s * d g) := by
    calc poincarePartial F s
        = ∑ g ∈ F, Real.exp (-s * d g) := rfl
      _ ≤ ∑ g ∈ (Finset.range N).biUnion
            (fun k ↦ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)),
            Real.exp (-s * d g) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ (Real.exp_pos _).le)
      _ = ∑ k ∈ Finset.range N,
            ∑ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1), Real.exp (-s * d g) := by
          refine Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦
            Finset.disjoint_filter.mpr fun g _ h1 h2 ↦ ?_
          have hlt1 : k₁ < k₂ + 1 := by exact_mod_cast h1.1.trans_lt h2.2
          have hlt2 : k₂ < k₁ + 1 := by exact_mod_cast h2.1.trans_lt h1.2
          omega
  have hshell : ∀ k ∈ Finset.range N,
      ∑ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1), Real.exp (-s * d g) ≤
        C₀ * (Real.exp (-(s - 4))) ^ k := by
    intro k _
    have hterm : ∀ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1),
        Real.exp (-s * d g) ≤ Real.exp (-s * (k : ℝ)) := by
      intro g hg
      have hkg : (k : ℝ) ≤ d g := (Finset.mem_filter.mp hg).2.1
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hcard_shell : ((F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)).card : ℝ) ≤
        (5 ^ 8 * 16 : ℝ) * Real.exp (4 * ((k : ℝ) + 1)) := by
      have hsub_k : F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1) ⊆
          (apollonianSpinBall ((k : ℝ) + 1)).image sl2GaussianToComplex := by
        intro g hg
        simp only [Finset.mem_filter, F, Finset.mem_image] at hg ⊢
        obtain ⟨⟨g₀, hg₀, rfl⟩, _, hlt⟩ := hg
        refine ⟨g₀, ?_, rfl⟩
        rw [mem_apollonianSpinBall] at hg₀ ⊢
        exact ⟨hlt.le, hg₀.2⟩
      have hc1 : (F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)).card ≤
          (apollonianSpinBall ((k : ℝ) + 1)).card := by
        calc (F.filter _).card
            ≤ ((apollonianSpinBall ((k : ℝ) + 1)).image sl2GaussianToComplex).card :=
              Finset.card_le_card hsub_k
          _ ≤ (apollonianSpinBall ((k : ℝ) + 1)).card := Finset.card_image_le
      exact (Nat.cast_le.mpr hc1).trans (apollonianSpinBall_card_le ((k : ℝ) + 1) (by positivity))
    calc ∑ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1), Real.exp (-s * d g)
        ≤ ∑ _g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1),
            Real.exp (-s * (k : ℝ)) := Finset.sum_le_sum hterm
      _ = ((F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)).card : ℝ) *
            Real.exp (-s * (k : ℝ)) := by simp [Finset.sum_const]
      _ ≤ ((5 ^ 8 * 16 : ℝ) * Real.exp (4 * ((k : ℝ) + 1))) * Real.exp (-s * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_shell (Real.exp_pos _).le
      _ = C₀ * (Real.exp (-(s - 4))) ^ k := by
          dsimp only [C₀]
          rw [← Real.exp_nat_mul]
          have hexp : Real.exp (4 * ((k : ℝ) + 1)) * Real.exp (-s * (k : ℝ)) =
              Real.exp 4 * Real.exp ((k : ℝ) * -(s - 4)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc (5 ^ 8 * 16 : ℝ) * Real.exp (4 * ((k : ℝ) + 1)) * Real.exp (-s * (k : ℝ))
              = (5 ^ 8 * 16 : ℝ) * (Real.exp (4 * ((k : ℝ) + 1)) * Real.exp (-s * (k : ℝ))) := by
                ring
            _ = (5 ^ 8 * 16 : ℝ) * (Real.exp 4 * Real.exp ((k : ℝ) * -(s - 4))) := by rw [hexp]
            _ = (5 ^ 8 * 16 : ℝ) * Real.exp 4 * Real.exp ((k : ℝ) * -(s - 4)) := by ring
  have hgeom : ∑ k ∈ Finset.range N, C₀ * (Real.exp (-(s - 4))) ^ k ≤
      C₀ / (1 - Real.exp (-(s - 4))) := by
    rw [← Finset.mul_sum, geom_sum_eq hratio_lt1.ne]
    have hnum : (Real.exp (-(s - 4)) ^ N - 1) / (Real.exp (-(s - 4)) - 1) =
        (1 - Real.exp (-(s - 4)) ^ N) / (1 - Real.exp (-(s - 4))) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [hnum, mul_div_assoc']
    have hpow_nn : 0 ≤ Real.exp (-(s - 4)) ^ N := pow_nonneg (Real.exp_pos _).le N
    have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    exact div_le_div_of_nonneg_right (by nlinarith) hdenom_pos.le
  exact hpoinc_le.trans ((Finset.sum_le_sum hshell).trans hgeom)

/-- Poincaré-series divergence for `apollonianSpinGroup` at every `s < Real.log 2 / Real.log 18`. -/
theorem not_apollonianPoincareBounded_of_lt {s : ℝ}
    (hs : s < Real.log 2 / Real.log 18) : ¬ apollonianPoincareBounded s := by
  intro ⟨C, hC⟩
  have hlog18_pos : 0 < Real.log 18 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hs0 : s ≤ 0
  · obtain ⟨L, hL⟩ := exists_nat_gt C
    have hcard_ge : (2 ^ L : ℝ) ≤ ((apollonianSpinBall ((L : ℝ) * Real.log 18)).card : ℝ) := by
      exact_mod_cast apollonianSpinBall_card_ge_two_pow L
    have hR_nn : 0 ≤ (L : ℝ) * Real.log 18 := mul_nonneg (Nat.cast_nonneg L) hlog18_pos.le
    have hpoinc := hC ((L : ℝ) * Real.log 18) hR_nn
    have hcard_eq : ((apollonianSpinBall ((L : ℝ) * Real.log 18)).image sl2GaussianToComplex).card =
        (apollonianSpinBall ((L : ℝ) * Real.log 18)).card :=
      Finset.card_image_of_injective _ sl2GaussianToComplex_injective
    have hge_card : ((apollonianSpinBall ((L : ℝ) * Real.log 18)).card : ℝ) ≤
        poincarePartial ((apollonianSpinBall ((L : ℝ) * Real.log 18)).image
          sl2GaussianToComplex) s := by
      rw [← hcard_eq, poincarePartial]
      calc (((apollonianSpinBall ((L : ℝ) * Real.log 18)).image sl2GaussianToComplex).card : ℝ)
          = ∑ _g ∈ (apollonianSpinBall ((L : ℝ) * Real.log 18)).image sl2GaussianToComplex,
              (1 : ℝ) := by simp
        _ ≤ ∑ g ∈ (apollonianSpinBall ((L : ℝ) * Real.log 18)).image sl2GaussianToComplex,
              Real.exp (-s * h3Dist (h3Act g h3Basepoint) h3Basepoint) := by
            refine Finset.sum_le_sum fun g _ ↦ ?_
            exact Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hs0) (h3Dist_nonneg _ _))
    have h2L_ge : (L : ℝ) ≤ (2 ^ L : ℝ) := by
      have : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    linarith
  · push Not at hs0
    have hs_log18 : s * Real.log 18 < Real.log 2 := (lt_div_iff₀ hlog18_pos).mp hs
    have hgap_pos : 0 < Real.log 2 - s * Real.log 18 := sub_pos.mpr hs_log18
    obtain ⟨L, hL_gt⟩ := exists_nat_gt (Real.log (max C 1) / (Real.log 2 - s * Real.log 18))
    have hL : C < Real.exp (Real.log 2 - s * Real.log 18) ^ L := by
      have hmul : Real.log (max C 1) < (L : ℝ) * (Real.log 2 - s * Real.log 18) :=
        (div_lt_iff₀ hgap_pos).mp hL_gt
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C 1)), Real.exp_nat_mul] at hexp
      exact lt_of_le_of_lt (le_max_left C 1) hexp
    have hR_nn : 0 ≤ (L : ℝ) * Real.log 18 := mul_nonneg (Nat.cast_nonneg L) hlog18_pos.le
    have hcard_ge : (2 ^ L : ℝ) ≤ ((apollonianSpinBall ((L : ℝ) * Real.log 18)).card : ℝ) := by
      exact_mod_cast apollonianSpinBall_card_ge_two_pow L
    let F := (apollonianSpinBall ((L : ℝ) * Real.log 18)).image sl2GaussianToComplex
    have hfilt : F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤
        (L : ℝ) * Real.log 18) = F := by
      refine Finset.filter_eq_self.mpr fun g hg ↦ ?_
      obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
      exact (mem_apollonianSpinBall _ g₀).mp hg₀ |>.1
    have hcheb := h3BallCard_le_exp_mul_poincarePartial F hs0.le ((L : ℝ) * Real.log 18)
    rw [hfilt] at hcheb
    have hF_card : (F.card : ℝ) = ((apollonianSpinBall ((L : ℝ) * Real.log 18)).card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injective _ sl2GaussianToComplex_injective
    have hpoinc := hC ((L : ℝ) * Real.log 18) hR_nn
    have h2L_le : (2 ^ L : ℝ) ≤ Real.exp (s * ((L : ℝ) * Real.log 18)) * C := by
      calc (2 ^ L : ℝ) ≤ (F.card : ℝ) := hF_card ▸ hcard_ge
        _ ≤ Real.exp (s * ((L : ℝ) * Real.log 18)) * poincarePartial F s := hcheb
        _ ≤ Real.exp (s * ((L : ℝ) * Real.log 18)) * C :=
            mul_le_mul_of_nonneg_left hpoinc (Real.exp_pos _).le
    have hpow_eq : Real.exp (Real.log 2 - s * Real.log 18) ^ L =
        (2 ^ L : ℝ) / Real.exp (s * ((L : ℝ) * Real.log 18)) := by
      rw [← Real.exp_nat_mul]
      have h2eq : (2 ^ L : ℝ) = Real.exp ((L : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2eq, ← Real.exp_sub]
      congr 1
      ring
    have hdiv_le : (2 ^ L : ℝ) / Real.exp (s * ((L : ℝ) * Real.log 18)) ≤ C :=
      (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    linarith

/-- The Poincaré-series critical exponent $\delta(\tilde\Gamma)$ of the Apollonian spin group. -/
@[expose] noncomputable def apollonianCriticalExponent : ℝ :=
  sInf {s : ℝ | apollonianPoincareBounded s}

/-- **Unconditional Bounds on the Apollonian Critical Exponent**:
$0 < \frac{\log 2}{\log 18} \le \delta(\tilde\Gamma) \le 4$. -/
theorem apollonianCriticalExponent_bounds :
    0 < Real.log 2 / Real.log 18 ∧
      Real.log 2 / Real.log 18 ≤ apollonianCriticalExponent ∧
      apollonianCriticalExponent ≤ 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog18 : 0 < Real.log 18 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.log 2 / Real.log 18 := div_pos hlog2 hlog18
  have hne : {s : ℝ | apollonianPoincareBounded s}.Nonempty :=
    ⟨5, apollonianPoincareBounded_of_four_lt (by norm_num)⟩
  have hlb : ∀ s ∈ {s : ℝ | apollonianPoincareBounded s}, Real.log 2 / Real.log 18 ≤ s := by
    intro s hs
    by_contra hlt
    exact not_apollonianPoincareBounded_of_lt (lt_of_not_ge hlt) hs
  have hge : Real.log 2 / Real.log 18 ≤ apollonianCriticalExponent :=
    le_csInf hne hlb
  have hle : apollonianCriticalExponent ≤ 4 := by
    by_contra hgt
    push Not at hgt
    let s₀ := (4 + apollonianCriticalExponent) / 2
    have hs₀_gt4 : 4 < s₀ := by dsimp only [s₀]; linarith
    have hs₀_lt : s₀ < apollonianCriticalExponent := by dsimp only [s₀]; linarith
    have hs₀_mem : s₀ ∈ {s : ℝ | apollonianPoincareBounded s} :=
      apollonianPoincareBounded_of_four_lt hs₀_gt4
    have hbdd : BddBelow {s : ℝ | apollonianPoincareBounded s} := ⟨Real.log 2 / Real.log 18, hlb⟩
    have hinf_le : apollonianCriticalExponent ≤ s₀ := csInf_le hbdd hs₀_mem
    linarith
  exact ⟨hpos, hge, hle⟩

theorem apollonianPoincareBounded_mono {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂)
    (h1 : apollonianPoincareBounded s₁) : apollonianPoincareBounded s₂ := by
  obtain ⟨C, hC⟩ := h1
  exact ⟨C, fun R hR ↦
    (poincarePartial_antitone ((apollonianSpinBall R).image sl2GaussianToComplex) h12).trans
      (hC R hR)⟩

theorem apollonianPoincareBounded_of_gt {s : ℝ} (hs : apollonianCriticalExponent < s) :
    apollonianPoincareBounded s := by
  have hne : {t : ℝ | apollonianPoincareBounded t}.Nonempty :=
    ⟨5, apollonianPoincareBounded_of_four_lt (by norm_num)⟩
  obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hne hs
  exact apollonianPoincareBounded_mono ht_lt.le ht_mem

theorem not_apollonianPoincareBounded_of_lt_crit {s : ℝ}
    (hs : s < apollonianCriticalExponent) : ¬ apollonianPoincareBounded s := by
  intro hmem
  have hbdd : BddBelow {t : ℝ | apollonianPoincareBounded t} := by
    refine ⟨Real.log 2 / Real.log 18, fun t ht ↦ ?_⟩
    by_contra hlt
    exact not_apollonianPoincareBounded_of_lt (lt_of_not_ge hlt) ht
  have hle : apollonianCriticalExponent ≤ s := csInf_le hbdd hmem
  linarith

/-- For every `s > apollonianCriticalExponent`, there exists `C ≥ 0` such that
`#(apollonianSpinBall R) ≤ C * Real.exp (s * R)` for all `R ≥ 0`. -/
theorem apollonianSpinBall_card_le_of_gt_crit {s : ℝ}
    (hs : apollonianCriticalExponent < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ((apollonianSpinBall R).card : ℝ) ≤ C * Real.exp (s * R) := by
  obtain ⟨C, hC⟩ := apollonianPoincareBounded_of_gt hs
  have hδ_pos : 0 < apollonianCriticalExponent :=
    lt_of_lt_of_le apollonianCriticalExponent_bounds.1 apollonianCriticalExponent_bounds.2.1
  have hs_pos : 0 < s := hδ_pos.trans hs
  have hC_nn : 0 ≤ C :=
    (poincarePartial_nonneg ((apollonianSpinBall 0).image sl2GaussianToComplex) s).trans
      (hC 0 le_rfl)
  refine ⟨C, hC_nn, fun R hR ↦ ?_⟩
  let F := (apollonianSpinBall R).image sl2GaussianToComplex
  have hfilt : F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R) = F := by
    refine Finset.filter_eq_self.mpr fun g hg ↦ ?_
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    exact (mem_apollonianSpinBall R g₀).mp hg₀ |>.1
  have hcheb := h3BallCard_le_exp_mul_poincarePartial F hs_pos.le R
  rw [hfilt] at hcheb
  have hcard : (F.card : ℝ) = ((apollonianSpinBall R).card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injective _ sl2GaussianToComplex_injective
  calc ((apollonianSpinBall R).card : ℝ)
      = (F.card : ℝ) := hcard.symm
    _ ≤ Real.exp (s * R) * poincarePartial F s := hcheb
    _ ≤ Real.exp (s * R) * C := mul_le_mul_of_nonneg_left (hC R hR) (Real.exp_pos _).le
    _ = C * Real.exp (s * R) := mul_comm _ _

/-- **General Poincaré-Series Convergence from Exponential Ball Upper Bound**:
if `#(apollonianSpinBall r) ≤ C_ub * Real.exp (α * r)` for all `r ≥ 0` (`α ≥ 0`, `C_ub ≥ 0`),
then `apollonianPoincareBounded s` holds for every `s > α`. -/
theorem apollonianPoincareBounded_of_card_le {α s C_ub : ℝ}
    (hα0 : 0 ≤ α) (hαs : α < s) (hC_ub : 0 ≤ C_ub)
    (hcard : ∀ r : ℝ, 0 ≤ r → ((apollonianSpinBall r).card : ℝ) ≤ C_ub * Real.exp (α * r)) :
    apollonianPoincareBounded s := by
  have hs0 : 0 ≤ s := hα0.trans hαs.le
  have hratio_lt1 : Real.exp (-(s - α)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdenom_pos : 0 < 1 - Real.exp (-(s - α)) := sub_pos.mpr hratio_lt1
  let C₀ : ℝ := C_ub * Real.exp α
  refine ⟨C₀ / (1 - Real.exp (-(s - α))), fun R hR ↦ ?_⟩
  let N : ℕ := Nat.ceil R + 1
  let F := (apollonianSpinBall R).image sl2GaussianToComplex
  let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
    fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
  have hcover : F ⊆ (Finset.range N).biUnion
      (fun k ↦ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)) := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
    have hd_le : d (sl2GaussianToComplex g₀) ≤ R := (mem_apollonianSpinBall R g₀).mp hg₀ |>.1
    have hd_nn : 0 ≤ d (sl2GaussianToComplex g₀) := h3Dist_nonneg _ _
    let k : ℕ := Nat.floor (d (sl2GaussianToComplex g₀))
    refine Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hk_le : (k : ℝ) ≤ d (sl2GaussianToComplex g₀) := Nat.floor_le hd_nn
      have hk_le_ceil : (k : ℝ) ≤ (Nat.ceil R : ℝ) := hk_le.trans (hd_le.trans (Nat.le_ceil R))
      have hk_nat : k ≤ Nat.ceil R := by exact_mod_cast hk_le_ceil
      omega
    · simp only [Finset.mem_filter]
      exact ⟨hg, Nat.floor_le hd_nn, Nat.lt_floor_add_one _⟩
  have hpoinc_le : poincarePartial F s ≤
      ∑ k ∈ Finset.range N,
        ∑ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1), Real.exp (-s * d g) := by
    calc poincarePartial F s
        = ∑ g ∈ F, Real.exp (-s * d g) := rfl
      _ ≤ ∑ g ∈ (Finset.range N).biUnion
            (fun k ↦ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)),
            Real.exp (-s * d g) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ (Real.exp_pos _).le)
      _ = ∑ k ∈ Finset.range N,
            ∑ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1), Real.exp (-s * d g) := by
          refine Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦
            Finset.disjoint_filter.mpr fun g _ h1 h2 ↦ ?_
          have hlt1 : k₁ < k₂ + 1 := by exact_mod_cast h1.1.trans_lt h2.2
          have hlt2 : k₂ < k₁ + 1 := by exact_mod_cast h2.1.trans_lt h1.2
          omega
  have hshell : ∀ k ∈ Finset.range N,
      ∑ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1), Real.exp (-s * d g) ≤
        C₀ * (Real.exp (-(s - α))) ^ k := by
    intro k _
    have hterm : ∀ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1),
        Real.exp (-s * d g) ≤ Real.exp (-s * (k : ℝ)) := by
      intro g hg
      have hkg : (k : ℝ) ≤ d g := (Finset.mem_filter.mp hg).2.1
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hcard_shell : ((F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)).card : ℝ) ≤
        C_ub * Real.exp (α * ((k : ℝ) + 1)) := by
      have hsub_k : F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1) ⊆
          (apollonianSpinBall ((k : ℝ) + 1)).image sl2GaussianToComplex := by
        intro g hg
        simp only [Finset.mem_filter, F, Finset.mem_image] at hg ⊢
        obtain ⟨⟨g₀, hg₀, rfl⟩, _, hlt⟩ := hg
        refine ⟨g₀, ?_, rfl⟩
        rw [mem_apollonianSpinBall] at hg₀ ⊢
        exact ⟨hlt.le, hg₀.2⟩
      have hc1 : (F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)).card ≤
          (apollonianSpinBall ((k : ℝ) + 1)).card := by
        calc (F.filter _).card
            ≤ ((apollonianSpinBall ((k : ℝ) + 1)).image sl2GaussianToComplex).card :=
              Finset.card_le_card hsub_k
          _ ≤ (apollonianSpinBall ((k : ℝ) + 1)).card := Finset.card_image_le
      exact (Nat.cast_le.mpr hc1).trans (hcard ((k : ℝ) + 1) (by positivity))
    calc ∑ g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1), Real.exp (-s * d g)
        ≤ ∑ _g ∈ F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1),
            Real.exp (-s * (k : ℝ)) := Finset.sum_le_sum hterm
      _ = ((F.filter (fun g ↦ (k : ℝ) ≤ d g ∧ d g < (k : ℝ) + 1)).card : ℝ) *
            Real.exp (-s * (k : ℝ)) := by simp [Finset.sum_const]
      _ ≤ (C_ub * Real.exp (α * ((k : ℝ) + 1))) * Real.exp (-s * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_shell (Real.exp_pos _).le
      _ = C₀ * (Real.exp (-(s - α))) ^ k := by
          dsimp only [C₀]
          rw [← Real.exp_nat_mul]
          have hexp : Real.exp (α * ((k : ℝ) + 1)) * Real.exp (-s * (k : ℝ)) =
              Real.exp α * Real.exp ((k : ℝ) * -(s - α)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc C_ub * Real.exp (α * ((k : ℝ) + 1)) * Real.exp (-s * (k : ℝ))
              = C_ub * (Real.exp (α * ((k : ℝ) + 1)) * Real.exp (-s * (k : ℝ))) := by ring
            _ = C_ub * (Real.exp α * Real.exp ((k : ℝ) * -(s - α))) := by rw [hexp]
            _ = C_ub * Real.exp α * Real.exp ((k : ℝ) * -(s - α)) := by ring
  have hgeom : ∑ k ∈ Finset.range N, C₀ * (Real.exp (-(s - α))) ^ k ≤
      C₀ / (1 - Real.exp (-(s - α))) := by
    rw [← Finset.mul_sum, geom_sum_eq hratio_lt1.ne]
    have hnum : (Real.exp (-(s - α)) ^ N - 1) / (Real.exp (-(s - α)) - 1) =
        (1 - Real.exp (-(s - α)) ^ N) / (1 - Real.exp (-(s - α))) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [hnum, mul_div_assoc']
    have hpow_nn : 0 ≤ Real.exp (-(s - α)) ^ N := pow_nonneg (Real.exp_pos _).le N
    have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    exact div_le_div_of_nonneg_right (by nlinarith) hdenom_pos.le
  exact hpoinc_le.trans ((Finset.sum_le_sum hshell).trans hgeom)

/-- **Identification of `apollonianCriticalExponent` from Effective Ball Counting**:
if the Apollonian spin balls `apollonianSpinBall r` satisfy effective hyperbolic-ball counting
`|#(apollonianSpinBall r) - C_main * exp (δ * r)| ≤ C_err * exp (Θ₀ * r)` for all `r ≥ 0`
with `0 ≤ Θ₀ < δ`, `0 < C_main`, `0 ≤ C_err`, then `δ = apollonianCriticalExponent`. -/
theorem apollonianCriticalExponent_eq_of_hcount
    {δ Θ₀ C_main C_err : ℝ}
    (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ) (hC_main : 0 < C_main) (hC_err : 0 ≤ C_err)
    (hcount : ∀ r : ℝ, 0 ≤ r →
      |((apollonianSpinBall r).card : ℝ) - C_main * Real.exp (δ * r)| ≤
        C_err * Real.exp (Θ₀ * r)) :
    δ = apollonianCriticalExponent := by
  have hδ0 : 0 ≤ δ := hΘ0.trans hΘδ.le
  have hle : apollonianCriticalExponent ≤ δ := by
    by_contra hgt
    push Not at hgt
    let s := (δ + apollonianCriticalExponent) / 2
    have hδs : δ < s := by dsimp only [s]; linarith
    have hs_lt : s < apollonianCriticalExponent := by dsimp only [s]; linarith
    refine not_apollonianPoincareBounded_of_lt_crit hs_lt ?_
    refine apollonianPoincareBounded_of_card_le hδ0 hδs (by positivity : 0 ≤ C_main + C_err) ?_
    intro r hr
    have h1 : ((apollonianSpinBall r).card : ℝ) ≤
        C_main * Real.exp (δ * r) + C_err * Real.exp (Θ₀ * r) := by
      linarith [(abs_sub_le_iff.mp (hcount r hr)).1]
    have h2 : Real.exp (Θ₀ * r) ≤ Real.exp (δ * r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hΘδ.le hr)
    nlinarith
  have hge : δ ≤ apollonianCriticalExponent := by
    by_contra hlt
    push Not at hlt
    let s := (apollonianCriticalExponent + δ) / 2
    have hs_gt : apollonianCriticalExponent < s := by dsimp only [s]; linarith
    have hs_lt : s < δ := by dsimp only [s]; linarith
    obtain ⟨C, hC_nn, hC_bd⟩ := apollonianSpinBall_card_le_of_gt_crit hs_gt
    let α := max s Θ₀
    have hα_lt : α < δ := max_lt hs_lt hΘδ
    have hgap : 0 < δ - α := sub_pos.mpr hα_lt
    let M := (C + C_err + 1) / C_main
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    let r := max 0 ((Real.log M + 1) / (δ - α))
    have hr0 : 0 ≤ r := le_max_left _ _
    have h1 := (abs_sub_le_iff.mp (hcount r hr0)).2
    have h2 := hC_bd r hr0
    have h3 : C_main * Real.exp (δ * r) ≤ C * Real.exp (s * r) + C_err * Real.exp (Θ₀ * r) := by
      linarith
    have hsr : Real.exp (s * r) ≤ Real.exp (α * r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0)
    have hΘr : Real.exp (Θ₀ * r) ≤ Real.exp (α * r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0)
    have h4 : C_main * Real.exp (δ * r) ≤ (C + C_err) * Real.exp (α * r) := by nlinarith
    have hr_ge : (Real.log M + 1) / (δ - α) ≤ r := le_max_right _ _
    have hmul : Real.log M + 1 ≤ (δ - α) * r := by linarith [(div_le_iff₀ hgap).mp hr_ge]
    have hexp_gt : M < Real.exp ((δ - α) * r) := by
      calc M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
        _ < Real.exp (Real.log M + 1) := Real.exp_lt_exp.mpr (by linarith)
        _ ≤ Real.exp ((δ - α) * r) := Real.exp_le_exp.mpr hmul
    have h5 : (C + C_err + 1) * Real.exp (α * r) < C_main * Real.exp (δ * r) := by
      have hM_mul : C + C_err + 1 < C_main * Real.exp ((δ - α) * r) := by
        have := (div_lt_iff₀ hC_main).mp hexp_gt
        linarith
      have hexp_eq : Real.exp ((δ - α) * r) * Real.exp (α * r) = Real.exp (δ * r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (C + C_err + 1) * Real.exp (α * r)
          < (C_main * Real.exp ((δ - α) * r)) * Real.exp (α * r) :=
            mul_lt_mul_of_pos_right hM_mul (Real.exp_pos _)
        _ = C_main * (Real.exp ((δ - α) * r) * Real.exp (α * r)) := by ring
        _ = C_main * Real.exp (δ * r) := by rw [hexp_eq]
    have h6 : (C + C_err) * Real.exp (α * r) < (C + C_err + 1) * Real.exp (α * r) := by
      nlinarith [Real.exp_pos (α * r)]
    linarith
  exact le_antisymm hge hle

/-- **Sharpened Determinant-Elimination Ball Upper Bound (`O(e^{3R})`)**:
using `a * d - b * c = 1` in the integral domain `ℤ[i]`, `(a, b, c)` determines `d` when
`a ≠ 0` and `(b, d)` determines `c` when `a = 0`, yielding
`#(sl2GaussianBall R) ≤ (2 * 5 ^ 6 * 8) * Real.exp (3 * R)` for all `R ≥ 0`. -/
theorem sl2GaussianBall_card_le_exp_three (R : ℝ) (hR : 0 ≤ R) :
    ((sl2GaussianBall R).card : ℝ) ≤ (2 * 5 ^ 6 * 8 : ℝ) * Real.exp (3 * R) := by
  let B : ℕ := Nat.ceil (Real.sqrt (2 * Real.exp R))
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let box6 : Finset (Fin 6 → ℤ) := Fintype.piFinset (fun _ : Fin 6 ↦ I)
  have hcard_I : I.card = 2 * B + 1 := by
    simp only [I, Int.card_Icc]
    omega
  have hcard_box6 : box6.card = (2 * B + 1) ^ 6 := by
    simp [box6, Fintype.card_piFinset, hcard_I]
  have hbound : ∀ g ∈ sl2GaussianBall R, ∀ z : ℤ, (z : ℝ) ^ 2 ≤ 2 * Real.exp R → z ∈ I := by
    intro _ _ z hz
    have habs : |(z : ℝ)| ≤ (B : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hz).trans (Nat.le_ceil _)
    have hpair := abs_le.mp habs
    simp only [I, Finset.mem_Icc]
    exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
  let S_nz := (sl2GaussianBall R).filter (fun g ↦ g.1 0 0 ≠ 0)
  let S_z := (sl2GaussianBall R).filter (fun g ↦ g.1 0 0 = 0)
  let f_nz : Matrix.SpecialLinearGroup (Fin 2) GaussianInt → Fin 6 → ℤ := fun g k ↦
    match k with
    | ⟨0, _⟩ => (g.1 0 0).re
    | ⟨1, _⟩ => (g.1 0 0).im
    | ⟨2, _⟩ => (g.1 0 1).re
    | ⟨3, _⟩ => (g.1 0 1).im
    | ⟨4, _⟩ => (g.1 1 0).re
    | ⟨5, _⟩ => (g.1 1 0).im
  have hf_nz_inj : Set.InjOn f_nz S_nz := by
    intro g₁ hg₁ g₂ hg₂ h
    have ha_nz : g₁.1 0 0 ≠ 0 := (Finset.mem_filter.mp hg₁).2
    have h00 : g₁.1 0 0 = g₂.1 0 0 := by
      ext
      · exact congr_fun h ⟨0, by decide⟩
      · exact congr_fun h ⟨1, by decide⟩
    have h01 : g₁.1 0 1 = g₂.1 0 1 := by
      ext
      · exact congr_fun h ⟨2, by decide⟩
      · exact congr_fun h ⟨3, by decide⟩
    have h10 : g₁.1 1 0 = g₂.1 1 0 := by
      ext
      · exact congr_fun h ⟨4, by decide⟩
      · exact congr_fun h ⟨5, by decide⟩
    have hdet1 : g₁.1 0 0 * g₁.1 1 1 - g₁.1 0 1 * g₁.1 1 0 = 1 := by
      have h1 := g₁.2; rw [Matrix.det_fin_two] at h1; exact h1
    have hdet2 : g₂.1 0 0 * g₂.1 1 1 - g₂.1 0 1 * g₂.1 1 0 = 1 := by
      have h2 := g₂.2; rw [Matrix.det_fin_two] at h2; exact h2
    have h11 : g₁.1 1 1 = g₂.1 1 1 := by
      apply mul_left_cancel₀ ha_nz
      rw [h00, h01, h10] at hdet1
      rw [h00]
      linear_combination hdet1 - hdet2
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hsub_nz : S_nz.image f_nz ⊆ box6 := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    have hgB : g ∈ sl2GaussianBall R := (Finset.mem_filter.mp hg).1
    have hnorm := sl2NormSq_le_of_h3Dist_basepoint_le (sl2GaussianToComplex g)
      ((mem_sl2GaussianBall R g).mp hgB)
    rw [sl2NormSq_sl2GaussianToComplex] at hnorm
    refine Fintype.mem_piFinset.mpr fun k ↦ ?_
    fin_cases k <;> apply hbound g hgB <;>
      nlinarith [sq_nonneg ((g.1 0 0).re : ℝ), sq_nonneg ((g.1 0 0).im : ℝ),
        sq_nonneg ((g.1 0 1).re : ℝ), sq_nonneg ((g.1 0 1).im : ℝ),
        sq_nonneg ((g.1 1 0).re : ℝ), sq_nonneg ((g.1 1 0).im : ℝ),
        sq_nonneg ((g.1 1 1).re : ℝ), sq_nonneg ((g.1 1 1).im : ℝ)]
  let f_z : Matrix.SpecialLinearGroup (Fin 2) GaussianInt → Fin 6 → ℤ := fun g k ↦
    match k with
    | ⟨0, _⟩ => (g.1 0 1).re
    | ⟨1, _⟩ => (g.1 0 1).im
    | ⟨2, _⟩ => (g.1 1 1).re
    | ⟨3, _⟩ => (g.1 1 1).im
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 0
  have hf_z_inj : Set.InjOn f_z S_z := by
    intro g₁ hg₁ g₂ hg₂ h
    have ha1 : g₁.1 0 0 = 0 := (Finset.mem_filter.mp hg₁).2
    have ha2 : g₂.1 0 0 = 0 := (Finset.mem_filter.mp hg₂).2
    have h01 : g₁.1 0 1 = g₂.1 0 1 := by
      ext
      · exact congr_fun h ⟨0, by decide⟩
      · exact congr_fun h ⟨1, by decide⟩
    have h11 : g₁.1 1 1 = g₂.1 1 1 := by
      ext
      · exact congr_fun h ⟨2, by decide⟩
      · exact congr_fun h ⟨3, by decide⟩
    have hdet1 : g₁.1 0 0 * g₁.1 1 1 - g₁.1 0 1 * g₁.1 1 0 = 1 := by
      have h1 := g₁.2; rw [Matrix.det_fin_two] at h1; exact h1
    have hdet2 : g₂.1 0 0 * g₂.1 1 1 - g₂.1 0 1 * g₂.1 1 0 = 1 := by
      have h2 := g₂.2; rw [Matrix.det_fin_two] at h2; exact h2
    rw [ha1, zero_mul, zero_sub] at hdet1
    rw [ha2, zero_mul, zero_sub] at hdet2
    have hb_nz : g₁.1 0 1 ≠ 0 := by
      intro hb0
      rw [hb0, zero_mul, neg_zero] at hdet1
      exact zero_ne_one hdet1
    have h10 : g₁.1 1 0 = g₂.1 1 0 := by
      apply mul_left_cancel₀ hb_nz
      rw [h01] at hdet1
      rw [h01]
      linear_combination hdet2 - hdet1
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [ha1, ha2]
    · exact h01
    · exact h10
    · exact h11
  have hsub_z : S_z.image f_z ⊆ box6 := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    have hgB : g ∈ sl2GaussianBall R := (Finset.mem_filter.mp hg).1
    have hnorm := sl2NormSq_le_of_h3Dist_basepoint_le (sl2GaussianToComplex g)
      ((mem_sl2GaussianBall R g).mp hgB)
    rw [sl2NormSq_sl2GaussianToComplex] at hnorm
    refine Fintype.mem_piFinset.mpr fun k ↦ ?_
    fin_cases k <;> (dsimp only [f_z]; apply hbound g hgB; try simp only [Int.cast_zero]) <;>
      nlinarith [sq_nonneg ((g.1 0 0).re : ℝ), sq_nonneg ((g.1 0 0).im : ℝ),
        sq_nonneg ((g.1 0 1).re : ℝ), sq_nonneg ((g.1 0 1).im : ℝ),
        sq_nonneg ((g.1 1 0).re : ℝ), sq_nonneg ((g.1 1 0).im : ℝ),
        sq_nonneg ((g.1 1 1).re : ℝ), sq_nonneg ((g.1 1 1).im : ℝ), Real.exp_pos R]
  have hcard_nz : S_nz.card ≤ (2 * B + 1) ^ 6 := by
    calc S_nz.card = (S_nz.image f_nz).card := (Finset.card_image_of_injOn hf_nz_inj).symm
      _ ≤ box6.card := Finset.card_le_card hsub_nz
      _ = (2 * B + 1) ^ 6 := hcard_box6
  have hcard_z : S_z.card ≤ (2 * B + 1) ^ 6 := by
    calc S_z.card = (S_z.image f_z).card := (Finset.card_image_of_injOn hf_z_inj).symm
      _ ≤ box6.card := Finset.card_le_card hsub_z
      _ = (2 * B + 1) ^ 6 := hcard_box6
  have hpart : (sl2GaussianBall R).card = S_nz.card + S_z.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := sl2GaussianBall R) (p := fun g ↦ g.1 0 0 = 0)
    have hnz_eq : {g ∈ sl2GaussianBall R | ¬g.1 0 0 = 0} = S_nz := rfl
    rw [hnz_eq] at h
    dsimp only [S_z]
    omega
  have hcard_le : (sl2GaussianBall R).card ≤ 2 * (2 * B + 1) ^ 6 := by omega
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.exp R) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.exp R := by linarith [Real.one_le_exp hR]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * Real.exp R) := Real.sqrt_le_sqrt h1
  have hB_le : (B : ℝ) < Real.sqrt (2 * Real.exp R) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h2B1_le : (2 * (B : ℝ) + 1) ≤ 5 * Real.sqrt (2 * Real.exp R) := by linarith
  have hpow6 : 2 * (5 * Real.sqrt (2 * Real.exp R)) ^ 6 =
      (2 * 5 ^ 6 * 8 : ℝ) * Real.exp (3 * R) := by
    have hsq : Real.sqrt (2 * Real.exp R) ^ 2 = 2 * Real.exp R :=
      Real.sq_sqrt (by positivity)
    have h6 : Real.sqrt (2 * Real.exp R) ^ 6 = (2 * Real.exp R) ^ 3 := by
      calc Real.sqrt (2 * Real.exp R) ^ 6
          = (Real.sqrt (2 * Real.exp R) ^ 2) ^ 3 := by ring
        _ = (2 * Real.exp R) ^ 3 := by rw [hsq]
    have hexp3 : (Real.exp R) ^ 3 = Real.exp (3 * R) := by
      rw [← Real.exp_nat_mul]; norm_num
    calc 2 * (5 * Real.sqrt (2 * Real.exp R)) ^ 6
        = 2 * 5 ^ 6 * Real.sqrt (2 * Real.exp R) ^ 6 := by ring
      _ = 2 * 5 ^ 6 * (2 * Real.exp R) ^ 3 := by rw [h6]
      _ = 2 * 5 ^ 6 * 8 * (Real.exp R) ^ 3 := by ring
      _ = (2 * 5 ^ 6 * 8 : ℝ) * Real.exp (3 * R) := by rw [hexp3]
  have hcast : ((sl2GaussianBall R).card : ℝ) ≤ 2 * (2 * (B : ℝ) + 1) ^ 6 := by
    exact_mod_cast hcard_le
  have hpow_le : (2 * (B : ℝ) + 1) ^ 6 ≤ (5 * Real.sqrt (2 * Real.exp R)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) h2B1_le 6
  linarith

/-- **Sharpened Critical-Exponent Upper Bound**: `apollonianCriticalExponent ≤ 3`. -/
theorem apollonianCriticalExponent_le_three : apollonianCriticalExponent ≤ 3 := by
  by_contra hgt
  push Not at hgt
  let s := (3 + apollonianCriticalExponent) / 2
  have h3s : 3 < s := by dsimp only [s]; linarith
  have hs_lt : s < apollonianCriticalExponent := by dsimp only [s]; linarith
  refine not_apollonianPoincareBounded_of_lt_crit hs_lt ?_
  refine apollonianPoincareBounded_of_card_le (by norm_num : (0 : ℝ) ≤ 3) h3s
    (by positivity : (0 : ℝ) ≤ 2 * 5 ^ 6 * 8) ?_
  intro r hr
  have hsub : apollonianSpinBall r ⊆ sl2GaussianBall r := by
    open scoped Classical in
    exact Finset.filter_subset _ _
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (sl2GaussianBall_card_le_exp_three r hr)

/-- Congruence coset slice of the Apollonian hyperbolic ball `apollonianSpinBall R`. -/
@[expose] noncomputable def apollonianSpinCongBall (q : ℕ) (R : ℝ)
    (γ₀ : Matrix.SpecialLinearGroup (Fin 2) (ZiMod q)) :
    Finset (Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :=
  (apollonianSpinBall R).filter (fun g ↦ sl2GaussianMod q g = γ₀)

/-- Partition of `apollonianSpinBall R` across all congruence cosets in `varjuGammaBar q`. -/
theorem apollonianSpinBall_card_eq_sum_cosets (q : ℕ) [Fintype (varjuGammaBar q)] (R : ℝ) :
    (apollonianSpinBall R).card =
      ∑ γ₀ : varjuGammaBar q, (apollonianSpinCongBall q R γ₀.1).card := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun g ↦ (if hg : g ∈ apollonianSpinGroup then apollonianSpinMod q ⟨g, hg⟩ else 1))
    (s := apollonianSpinBall R) (t := (Finset.univ : Finset (varjuGammaBar q)))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
  congr 1
  ext g
  simp only [apollonianSpinCongBall, Finset.mem_filter]
  constructor
  · rintro ⟨hg, heq⟩
    have hmem : g ∈ apollonianSpinGroup := ((mem_apollonianSpinBall R g).mp hg).2
    simp only [hmem, ↓reduceDIte] at heq
    exact ⟨hg, congr_arg Subtype.val heq⟩
  · rintro ⟨hg, heq⟩
    have hmem : g ∈ apollonianSpinGroup := ((mem_apollonianSpinBall R g).mp hg).2
    refine ⟨hg, ?_⟩
    simp only [hmem, ↓reduceDIte]
    exact Subtype.ext heq

/-- Left-multiplication by `h ∈ apollonianSpinGroup` with `d(h·j, j) ≤ D` embeds
`apollonianSpinCongBall q R γ₀` into
`apollonianSpinCongBall q (R + D) (sl2GaussianMod q h * γ₀)`. -/
theorem apollonianSpinCongBall_mul_card_le (q : ℕ) (R D : ℝ)
    (γ₀ : Matrix.SpecialLinearGroup (Fin 2) (ZiMod q))
    {h : Matrix.SpecialLinearGroup (Fin 2) GaussianInt}
    (hh : h ∈ apollonianSpinGroup)
    (hD : h3Dist (h3Act (sl2GaussianToComplex h) h3Basepoint) h3Basepoint ≤ D) :
    (apollonianSpinCongBall q R γ₀).card ≤
      (apollonianSpinCongBall q (R + D) (sl2GaussianMod q h * γ₀)).card := by
  have hinj : Function.Injective (fun g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt ↦ h * g) :=
    fun _ _ heq ↦ mul_left_cancel heq
  have hsub : (apollonianSpinCongBall q R γ₀).image (fun g ↦ h * g) ⊆
      apollonianSpinCongBall q (R + D) (sl2GaussianMod q h * γ₀) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    simp only [apollonianSpinCongBall, Finset.mem_filter, mem_apollonianSpinBall] at hg ⊢
    refine ⟨⟨?_, apollonianSpinGroup.mul_mem hh hg.1.2⟩, ?_⟩
    · rw [map_mul]
      have htri := h3Dist_basepoint_mul_le (sl2GaussianToComplex h) (sl2GaussianToComplex g)
      linarith [hg.1.1]
    · rw [map_mul, hg.2]
  calc (apollonianSpinCongBall q R γ₀).card
      = ((apollonianSpinCongBall q R γ₀).image (fun g ↦ h * g)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (apollonianSpinCongBall q (R + D) (sl2GaussianMod q h * γ₀)).card :=
        Finset.card_le_card hsub

/-- Uniform convergence predicate for the Poincaré series of the congruence coset
`γ₀ ∈ varjuGammaBar q` inside `apollonianSpinGroup` at exponent `s`. -/
@[expose] def apollonianSpinCongPoincareBounded (q : ℕ)
    (γ₀ : Matrix.SpecialLinearGroup (Fin 2) (ZiMod q)) (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
    poincarePartial ((apollonianSpinCongBall q R γ₀).image sl2GaussianToComplex) s ≤ C

/-- **Coset Poincaré-Series Equivalence**: for every modulus `q` and congruence coset
`γ₀ ∈ varjuGammaBar q`, the Poincaré series of the congruence coset `apollonianSpinCongBall q R γ₀`
converges uniformly at exponent `s` if and only if the full Apollonian Poincaré series converges
at `s`. -/
theorem apollonianSpinCongPoincareBounded_iff_apollonianPoincareBounded (q : ℕ)
    [Finite (varjuGammaBar q)] (γ₀ : varjuGammaBar q) (s : ℝ) :
    apollonianSpinCongPoincareBounded q γ₀.1 s ↔ apollonianPoincareBounded s := by
  have : Fintype (varjuGammaBar q) := Fintype.ofFinite _
  have hmono_cong : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ →
      apollonianSpinCongPoincareBounded q γ₀.1 s₁ →
      apollonianSpinCongPoincareBounded q γ₀.1 s₂ := by
    rintro s₁ s₂ hle ⟨C, hC⟩
    refine ⟨C, fun R hR ↦ ?_⟩
    refine (Finset.sum_le_sum fun g _ ↦ ?_).trans (hC R hR)
    exact Real.exp_le_exp.mpr (by nlinarith [h3Dist_nonneg (h3Act g h3Basepoint) h3Basepoint])
  have hnonneg : ∀ s' : ℝ, 0 ≤ s' →
      (apollonianSpinCongPoincareBounded q γ₀.1 s' ↔ apollonianPoincareBounded s') := by
    intro s' hs'
    constructor
    · rintro ⟨C, hC⟩
      have hC_nn : 0 ≤ C := by
        have h0 := hC 0 le_rfl
        have hsum_nn : 0 ≤ poincarePartial
            ((apollonianSpinCongBall q 0 γ₀.1).image sl2GaussianToComplex) s' :=
          Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        linarith
      have hshift : ∀ γ₁ : varjuGammaBar q, ∃ D : ℝ, 0 ≤ D ∧
          ∀ R : ℝ, 0 ≤ R →
            poincarePartial ((apollonianSpinCongBall q R γ₁.1).image sl2GaussianToComplex) s' ≤
              Real.exp (s' * D) * C := by
        intro γ₁
        obtain ⟨⟨h, hh⟩, hmod⟩ := apollonianSpinMod_surjective q (γ₀ * γ₁⁻¹)
        let D : ℝ := h3Dist (h3Act (sl2GaussianToComplex h) h3Basepoint) h3Basepoint
        have hD_nn : 0 ≤ D := h3Dist_nonneg _ _
        refine ⟨D, hD_nn, fun R hR ↦ ?_⟩
        have hmul_eq : sl2GaussianMod q h * γ₁.1 = γ₀.1 := by
          have hv : (apollonianSpinMod q ⟨h, hh⟩).1 = (γ₀ * γ₁⁻¹).1 := congr_arg Subtype.val hmod
          change sl2GaussianMod q h = γ₀.1 * γ₁.1⁻¹ at hv
          rw [hv, mul_assoc, inv_mul_cancel, mul_one]
        have hsub : (apollonianSpinCongBall q R γ₁.1).image (fun g ↦ h * g) ⊆
            apollonianSpinCongBall q (R + D) γ₀.1 := by
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          simp only [apollonianSpinCongBall, Finset.mem_filter, mem_apollonianSpinBall] at hg ⊢
          refine ⟨⟨?_, apollonianSpinGroup.mul_mem hh hg.1.2⟩, ?_⟩
          · rw [map_mul]
            have htri := h3Dist_basepoint_mul_le (sl2GaussianToComplex h) (sl2GaussianToComplex g)
            linarith [hg.1.1]
          · rw [map_mul, hg.2, hmul_eq]
        have hstep : poincarePartial
            ((apollonianSpinCongBall q R γ₁.1).image sl2GaussianToComplex) s' ≤
            Real.exp (s' * D) * poincarePartial
              ((apollonianSpinCongBall q (R + D) γ₀.1).image sl2GaussianToComplex) s' := by
          simp only [poincarePartial]
          rw [Finset.sum_image (fun _ _ _ _ heq ↦ sl2GaussianToComplex_injective heq),
            Finset.sum_image (fun _ _ _ _ heq ↦ sl2GaussianToComplex_injective heq),
            Finset.mul_sum]
          have hmul_inj : Function.Injective
              (fun g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt ↦ h * g) :=
            fun _ _ heq ↦ mul_left_cancel heq
          calc ∑ g ∈ apollonianSpinCongBall q R γ₁.1,
                Real.exp (-s' * h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint)
              ≤ ∑ g ∈ apollonianSpinCongBall q R γ₁.1,
                  Real.exp (s' * D) *
                    Real.exp (-s' * h3Dist (h3Act (sl2GaussianToComplex (h * g)) h3Basepoint)
                      h3Basepoint) := by
                refine Finset.sum_le_sum fun g _ ↦ ?_
                rw [← Real.exp_add, map_mul]
                apply Real.exp_le_exp.mpr
                have htri := h3Dist_basepoint_mul_le (sl2GaussianToComplex h)
                  (sl2GaussianToComplex g)
                nlinarith
            _ = ∑ x ∈ (apollonianSpinCongBall q R γ₁.1).image (fun g ↦ h * g),
                  Real.exp (s' * D) *
                    Real.exp (-s' * h3Dist (h3Act (sl2GaussianToComplex x) h3Basepoint)
                      h3Basepoint) :=
                (Finset.sum_image
                  (f := fun x ↦ Real.exp (s' * D) *
                    Real.exp (-s' * h3Dist (h3Act (sl2GaussianToComplex x) h3Basepoint)
                      h3Basepoint))
                  (fun _ _ _ _ heq ↦ hmul_inj heq)).symm
            _ ≤ ∑ x ∈ apollonianSpinCongBall q (R + D) γ₀.1,
                  Real.exp (s' * D) *
                    Real.exp (-s' * h3Dist (h3Act (sl2GaussianToComplex x) h3Basepoint)
                      h3Basepoint) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        exact hstep.trans (mul_le_mul_of_nonneg_left (hC (R + D) (by linarith)) (by positivity))
      choose D hD_nn hD_le using hshift
      refine ⟨∑ γ₁ : varjuGammaBar q, Real.exp (s' * D γ₁) * C, fun R hR ↦ ?_⟩
      classical
      have hpart : poincarePartial ((apollonianSpinBall R).image sl2GaussianToComplex) s' =
          ∑ γ₁ : varjuGammaBar q,
            poincarePartial ((apollonianSpinCongBall q R γ₁.1).image sl2GaussianToComplex) s' := by
        simp only [poincarePartial]
        rw [Finset.sum_image (fun _ _ _ _ heq ↦ sl2GaussianToComplex_injective heq)]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (g := fun g ↦ (if hg : g ∈ apollonianSpinGroup then apollonianSpinMod q ⟨g, hg⟩ else 1))
          (s := apollonianSpinBall R) (t := (Finset.univ : Finset (varjuGammaBar q)))
          (f := fun g ↦ Real.exp
            (-s' * h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint))
          (fun _ _ ↦ Finset.mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ heq ↦ sl2GaussianToComplex_injective heq)]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext g
        simp only [apollonianSpinCongBall, Finset.mem_filter]
        constructor
        · rintro ⟨hg, heq⟩
          have hmem : g ∈ apollonianSpinGroup := ((mem_apollonianSpinBall R g).mp hg).2
          simp only [hmem, ↓reduceDIte] at heq
          exact ⟨hg, congr_arg Subtype.val heq⟩
        · rintro ⟨hg, heq⟩
          have hmem : g ∈ apollonianSpinGroup := ((mem_apollonianSpinBall R g).mp hg).2
          refine ⟨hg, ?_⟩
          simp only [hmem, ↓reduceDIte]
          exact Subtype.ext heq
      rw [hpart]
      exact Finset.sum_le_sum fun γ₁ _ ↦ hD_le γ₁ R hR
    · rintro ⟨C, hC⟩
      refine ⟨C, fun R hR ↦ ?_⟩
      have hsub : (apollonianSpinCongBall q R γ₀.1).image sl2GaussianToComplex ⊆
          (apollonianSpinBall R).image sl2GaussianToComplex :=
        Finset.image_subset_image (Finset.filter_subset _ _)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le).trans
        (hC R hR)
  by_cases hs : 0 ≤ s
  · exact hnonneg s hs
  · push Not at hs
    have hcrit_pos : 0 < apollonianCriticalExponent :=
      apollonianCriticalExponent_bounds.1.trans_le apollonianCriticalExponent_bounds.2.1
    have hnot_full : ¬ apollonianPoincareBounded s :=
      not_apollonianPoincareBounded_of_lt_crit (hs.trans hcrit_pos)
    have hnot_cong : ¬ apollonianSpinCongPoincareBounded q γ₀.1 s := by
      intro hcong
      have h0 : apollonianSpinCongPoincareBounded q γ₀.1 0 := hmono_cong hs.le hcong
      exact not_apollonianPoincareBounded_of_lt_crit hcrit_pos ((hnonneg 0 le_rfl).mp h0)
    exact iff_of_false hnot_cong hnot_full

/-- **Uniform Critical Exponent Across Congruence Cosets**: for every modulus `q` and every
coset `γ₀ ∈ varjuGammaBar q`, the Poincaré-series critical exponent of the congruence slice
`apollonianSpinCongBall q R γ₀` equals `apollonianCriticalExponent`. -/
theorem apollonianSpinCongCriticalExponent_eq (q : ℕ) [Finite (varjuGammaBar q)]
    (γ₀ : varjuGammaBar q) :
    sInf { s : ℝ | apollonianSpinCongPoincareBounded q γ₀.1 s } =
      apollonianCriticalExponent := by
  have hset : { s : ℝ | apollonianSpinCongPoincareBounded q γ₀.1 s } =
      { s : ℝ | apollonianPoincareBounded s } := by
    ext s
    exact apollonianSpinCongPoincareBounded_iff_apollonianPoincareBounded q γ₀ s
  rw [hset]
  rfl

end Papers.arxiv_1205_4416
