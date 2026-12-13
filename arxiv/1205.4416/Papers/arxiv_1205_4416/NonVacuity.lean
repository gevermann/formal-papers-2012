/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.CircleMethodReduction
public import Papers.arxiv_1205_4416.LocalAnalysis
public import Papers.arxiv_1205_4416.SpectralTransference

/-!
# Non-Vacuity Witnesses

Unconditional joint-hypothesis witnesses instantiating the main algebraic, local-analytic,
spectral-transference, and circle-method reduction theorems in `Papers.arxiv_1205_4416`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

-- Witness for Descartes form and Figure 1 root quadruple
example : descartesForm rootQuadrupleFig1 = 0 ∧
    Int.gcd (rootQuadrupleFig1 0) (Int.gcd (rootQuadrupleFig1 1)
      (Int.gcd (rootQuadrupleFig1 2) (rootQuadrupleFig1 3))) = 1 :=
  ⟨rootQuadrupleFig1_descartes, rootQuadrupleFig1_primitive⟩

-- Witness for Lemma 2.1 on Figure 1 root quadruple
example : (xiMat 1 0 1 1 *ᵥ rootQuadrupleFig1) 3 =
    4 * quadFormCoeffA rootQuadrupleFig1 * 1 ^ 2 +
      4 * quadFormCoeffB rootQuadrupleFig1 * 1 * 1 +
      quadFormCoeffC rootQuadrupleFig1 * 1 ^ 2 - rootQuadrupleFig1 0 :=
  (lemma_2_1 1 0 1 1 rootQuadrupleFig1_descartes).left.trans
    (lemma_2_1 1 0 1 1 rootQuadrupleFig1_descartes).right

-- Witness for Lemma 5.12 on (A, B, C, d) = (1, 1, 1, 2)
example : ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ 2) = 1 ∧
    ∀ m n : ℤ, (2 : ℤ) ∣ 1 * m ^ 2 + 2 * 1 * m * n + 1 * n ^ 2 →
      (2 : ℤ) ∣ (m * k + n * ℓ) ^ 2 :=
  lemma_5_12 1 1 1 2 (by norm_num) (by decide) (by norm_num)

-- Witness for Theorem 3.2 -> Theorem 3.1 on concrete parameters
example : (({1, 2} : Finset ℕ).filter (fun _n ↦ (1 : ℝ) < (1 / 2 : ℝ) * 1)).card ≤
    (4 * 1 / (1 * 1) ^ 2) * (4 : ℝ) ^ (1 - (1 / 2 : ℝ) + 2 * (1 / 8 : ℝ)) := by
  simpa using thm_3_1_of_thm_3_2 4 (by norm_num) 1 (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 8 : ℝ)
    1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) {1, 2} (fun n hn ↦ by simp at hn; omega)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by
      rw [one_mul, Real.rpow_neg (by norm_num)]
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      exact inv_le_one_of_one_le₀ h1)
    (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        Nat.cast_ofNat, one_mul, Real.one_rpow, mul_one, one_div, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left]
      positivity)

end Papers.arxiv_1205_4416
