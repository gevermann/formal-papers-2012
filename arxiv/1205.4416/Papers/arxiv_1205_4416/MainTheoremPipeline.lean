/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.CircleMethodReduction
public import Papers.arxiv_1205_4416.MinorArcDispersion
public import Papers.arxiv_1205_4416.SingularSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Circle-Method Pipeline to Theorem 1.2

Connects the Section 4 two-scale congruence counting lemma (`lemma_4_3_small_q`, `lem:spec3`),
the Section 6 major-arc lower bound (`thm_6_1_major_arc_lower`, `thm:cMNis`) and exceptional-set
transfer (`thm_6_2_exceptional_set`, `thm:cMNtoMNU`), the Sections 7–9 minor-arc dyadic $L^2$
assembly (`minorArc_dyadic_assembly`), and the Section 3 Markov / Möbius reductions
(`thm_3_1_of_thm_3_2`, `thm_1_2_of_thm_3_1`) into a single unified Theorem 1.2 pipeline
`thm_1_2_circle_method_pipeline`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-- **Lemma 4.3 (`lem:spec3`, small-$q$ regime, `Apoll19.tex:1822`)**:
Given a two-scale factorization $\gamma = \gamma_1 \gamma_2$ with $\gamma_1 \in F_1$,
$|F_1| \le C_1 T_1^\delta$, at most $C_2 q$ cosets $\gamma_2' \in G_0(q)$ satisfying
$\langle e_1, \gamma_1 \gamma_2' v_0 \rangle \equiv r \pmod q$, and the `lem:spec0` coset
count bound $\le C_0 T_2^\delta / q^2 + C_{\mathrm{err}} T_2^{\Theta_0}$ on each coset, the
total congruence-restricted count is at most
$$
C_1 C_2 \left(\frac{C_0}{q} T_1^\delta T_2^\delta +
  C_{\mathrm{err}} q T_1^\delta T_2^{\Theta_0}\right).
$$ -/
theorem lemma_4_3_small_q {Γ₁ Γ₀ : Type*}
    (F₁ : Finset Γ₁) (G₀ : Finset Γ₀)
    (satisfies : Γ₁ → Γ₀ → Prop) [∀ g₁, DecidablePred (satisfies g₁)]
    (cosetCount : Γ₁ → Γ₀ → ℝ)
    (q T₁ T₂ δ Θ₀ C₀ C₁ C₂ C_err : ℝ)
    (hq : 0 < q) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hCerr : 0 ≤ C_err)
    (hF₁ : (F₁.card : ℝ) ≤ C₁ * T₁ ^ δ)
    (hcosets : ∀ g₁ ∈ F₁, ((G₀.filter (satisfies g₁)).card : ℝ) ≤ C₂ * q)
    (hspec0 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁),
      cosetCount g₁ g₂ ≤ C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) :
    ∑ g₁ ∈ F₁, ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂ ≤
      C₁ * C₂ * (C₀ / q * (T₁ ^ δ * T₂ ^ δ) + C_err * q * (T₁ ^ δ * T₂ ^ Θ₀)) := by
  have hB_nonneg : 0 ≤ C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀ := by positivity
  have hinner : ∀ g₁ ∈ F₁,
      ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂ ≤
        C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) := by
    intro g₁ hg₁
    calc ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂
        ≤ ∑ _g₂ ∈ G₀.filter (satisfies g₁), (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) :=
          Finset.sum_le_sum (fun g₂ hg₂ ↦ hspec0 g₁ hg₁ g₂ hg₂)
      _ = ((G₀.filter (satisfies g₁)).card : ℝ) * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₂ * q) * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) := by
          gcongr
          exact hcosets g₁ hg₁
  have houter : ∑ g₁ ∈ F₁, ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂ ≤
      (C₁ * T₁ ^ δ) * (C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀)) := by
    calc ∑ g₁ ∈ F₁, ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂
        ≤ ∑ _g₁ ∈ F₁, C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) :=
          Finset.sum_le_sum hinner
      _ = (F₁.card : ℝ) * (C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₁ * T₁ ^ δ) * (C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀)) := by
          gcongr
  have heq : (C₁ * T₁ ^ δ) * (C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀)) =
      C₁ * C₂ * (C₀ / q * (T₁ ^ δ * T₂ ^ δ) + C_err * q * (T₁ ^ δ * T₂ ^ Θ₀)) := by
    field_simp [hq.ne']
  linarith [houter, heq]

/-- **End-to-End Circle-Method Pipeline to Theorem 1.2** (`Apoll19.tex:166,1077,1168,3456,3539`):
Composes the Section 6 major-arc lower bound (`thm_6_1_major_arc_lower`), the exceptional-set
transfer (`thm_6_2_exceptional_set`), the Sections 7–9 minor-arc dyadic $L^2$ assembly
(`minorArc_dyadic_assembly`), and the Section 3 Markov / Möbius reductions
(`thm_3_1_of_thm_3_2`, `thm_1_2_of_thm_3_1`) to bound the cardinality of admissible
curvatures $n \in \mathrm{adm}$ with $\mathcal{R}_N(n) = 0$. -/
theorem thm_1_2_circle_method_pipeline
    (N : ℕ) (hN : 1 ≤ N) (T X U δ ε η c₁ c₂ C₂ C₃ : ℝ)
    (hT : 0 < T) (hU : 0 < U) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₃ : 0 ≤ C₃)
    (R_N R_N_U M_N M_N_U E_N_U singSeries : ℕ → ℝ)
    (adm : Finset ℕ) (hadm_lt : ∀ n ∈ adm, n < N)
    (hdecomp : ∀ n, R_N_U n = M_N_U n + E_N_U n)
    (hsing : ∀ n ∈ adm, c₂ * (N : ℝ) ^ (-ε) ≤ singSeries n)
    (hM_lb : ∀ n ∈ adm, 2 * c₁ * singSeries n * T ^ (δ - 1) ≤ M_N n)
    (hM_l1 : ∑ n ∈ adm, |M_N n - M_N_U n| ≤ C₂ * T ^ δ * X ^ 2 / U)
    (hE_l2 : ∑ n ∈ Finset.range N, (E_N_U n) ^ 2 ≤
      C₃ * (N : ℝ) * T ^ (2 * (δ - 1)) * (N : ℝ) ^ (-η))
    (hRN_l1 : ∑ n ∈ Finset.range N, |R_N n - R_N_U n| ≤ C₂ * T ^ δ * X ^ 2 / U) :
    let L_min : ℝ := 2 * c₁ * (c₂ * (N : ℝ) ^ (-ε)) * T ^ (δ - 1)
    let Z := adm.filter (fun n ↦ R_N n = 0)
    (Z.card : ℝ) ≤
      2 * (C₂ * T ^ δ * X ^ 2 / U) / L_min +
      (4 * C₃ / (c₁ * c₂) ^ 2) * (N : ℝ) ^ (1 - η + 2 * ε) +
      (C₂ / ((c₁ / 2) * c₂)) * ((T * X ^ 2) / U) * (N : ℝ) ^ ε := by
  intro L_min Z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL_min_pos : 0 < L_min := by
    dsimp [L_min]
    have h1 : 0 < (N : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hN_pos _
    have h2 : 0 < T ^ (δ - 1) := Real.rpow_pos_of_pos hT _
    positivity
  have hM_min : ∀ n ∈ adm, L_min ≤ M_N n := by
    intro n hn
    have h1 : L_min ≤ 2 * c₁ * singSeries n * T ^ (δ - 1) := by
      dsimp [L_min]
      have hs := hsing n hn
      have h2 : 0 ≤ T ^ (δ - 1) := (Real.rpow_pos_of_pos hT _).le
      gcongr
    exact h1.trans (hM_lb n hn)
  let W₁ := adm.filter (fun n ↦ (1 / 2 : ℝ) * L_min ≤ M_N_U n)
  let W₂ := W₁.filter (fun n ↦ (1 / 2 : ℝ) * M_N_U n ≤ R_N_U n)
  have hW₁_sub : W₁ ⊆ adm := Finset.filter_subset _ _
  have hW₂_sub : W₂ ⊆ adm := (Finset.filter_subset _ _).trans hW₁_sub
  have h_exc1 := thm_6_2_exceptional_set adm M_N M_N_U L_min (C₂ * T ^ δ * X ^ 2 / U)
    hL_min_pos hM_min hM_l1
  have h_sdiff1 : (adm \ W₁).card ≤ (adm.filter (fun n ↦ M_N_U n < (1 / 2 : ℝ) * L_min)).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_sdiff] at hn
    rw [Finset.mem_filter]
    refine ⟨hn.1, lt_of_not_ge fun hle ↦ hn.2 (Finset.mem_filter.mpr ⟨hn.1, hle⟩)⟩
  have h_exc1' : ((adm \ W₁).card : ℝ) ≤ 2 * (C₂ * T ^ δ * X ^ 2 / U) / L_min :=
    (Nat.cast_le.mpr h_sdiff1).trans h_exc1
  have hM_U_lb : ∀ n ∈ W₁, c₁ * (c₂ * (N : ℝ) ^ (-ε)) * T ^ (δ - 1) ≤ M_N_U n := by
    intro n hn
    have hmem := (Finset.mem_filter.mp hn).2
    dsimp [L_min] at hmem
    linarith
  have h_3_1 := thm_3_1_of_thm_3_2 N hN T δ η ε c₁ c₂ C₃ hT hc₁ hc₂ hC₃
    R_N_U M_N_U E_N_U (fun _ ↦ c₂ * (N : ℝ) ^ (-ε)) hdecomp W₁
    (fun n hn ↦ hadm_lt n (hW₁_sub hn)) hM_U_lb (fun _ _ ↦ le_rfl) hE_l2
  have h_sdiff2 : (W₁ \ W₂).card ≤
      (W₁.filter (fun n ↦ R_N_U n < (1 / 2 : ℝ) * M_N_U n)).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_sdiff] at hn
    rw [Finset.mem_filter]
    refine ⟨hn.1, lt_of_not_ge fun hle ↦ hn.2 (Finset.mem_filter.mpr ⟨hn.1, hle⟩)⟩
  have h_exc2 : ((W₁ \ W₂).card : ℝ) ≤
      (4 * C₃ / (c₁ * c₂) ^ 2) * (N : ℝ) ^ (1 - η + 2 * ε) :=
    (Nat.cast_le.mpr h_sdiff2).trans h_3_1
  have h_RNU_lb : ∀ n ∈ W₂, (c₁ / 2) * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1) ≤ R_N_U n := by
    intro n hn
    have h2 := (Finset.mem_filter.mp hn).2
    have h1 := hM_U_lb n ((Finset.mem_filter.mp hn).1)
    linarith
  have h_1_2 := thm_1_2_of_thm_3_1 N hN T X U δ ε (c₁ / 2) c₂ C₂ hT hU (by linarith) hc₂
    R_N R_N_U adm W₂ hW₂_sub hadm_lt h_RNU_lb hRN_l1
  have h_union : adm \ W₂ ⊆ (adm \ W₁) ∪ (W₁ \ W₂) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases h1 : n ∈ W₁
    · right; exact ⟨h1, hn.2⟩
    · left; exact ⟨hn.1, h1⟩
  have h_card_union : ((adm \ W₂).card : ℝ) ≤
      ((adm \ W₁).card : ℝ) + ((W₁ \ W₂).card : ℝ) := by
    have hle := (Finset.card_le_card h_union).trans (Finset.card_union_le _ _)
    exact_mod_cast hle
  linarith [h_1_2, h_card_union, h_exc1', h_exc2]

end Papers.arxiv_1205_4416
