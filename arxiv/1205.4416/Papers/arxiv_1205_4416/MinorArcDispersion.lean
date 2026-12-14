/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ExponentialSumsLemma59
public import Papers.arxiv_1205_4416.SingularSeries
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 7–9: Minor-Arc Dispersion, Tail Integral (`thm:IQ0`),
and Dyadic Assembly (`thm:IQX`, `thm:IQM`)

Formalizes the analytic minor-arc $L^2$ bounds from Sections 7–9 of Bourgain–Kontorovich
(`arXiv:1205.4416v2`, `Apoll19.tex:3905-4879`):
- `integral_inv_sq_le`: $\int_a^b \beta^{-2}\,d\beta = a^{-1} - b^{-1} \le a^{-1}$
  for $0 < a \le b$.
- `thm_7_1_IQ0_K0` (**Theorem 7.1**, `thm:IQ0`, `Apoll19.tex:3905`): bound on
  $\mathcal{I}_{Q_0, K_0}$ from the Poisson-summation decay
  $|\widehat{\mathcal{R}_N^U}(r/q + \beta)| \le
  C U^2 T^{\delta - 1} (\sqrt{q}|\beta|)^{-1}$.
- `minorArc_dispersion_expand`: exact algebraic expansion of the dispersion sum
  $\sum_{r \in R} \left|\sum_{f \in \mathcal{F}} c_f(r)\right|^2 =
  \sum_{(f, f') \in \mathcal{F}^2} \sum_{r \in R} c_f(r) \overline{c_{f'}(r)}$ splitting into
  diagonal ($a(f) = a(f')$) and off-diagonal ($a(f) \neq a(f')$) pairs for Sections 8–9.
- `minorArc_dyadic_assembly` (**Theorems 7.1, 8.1, 9.1**, `thm:IQ0` + `thm:IQX` + `thm:IQM`):
  combining $\mathcal{I}_{Q_0, K_0}$, $\mathcal{I}_{Q_0}$, and dyadic ranges $\mathcal{I}_Q$
  ($Q \in [Q_0, M)$) into the global minor-arc $L^2$ power savings needed by `thm_3_1_of_thm_3_2`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset MeasureTheory

/-- Exact evaluation and upper bound for the tail integral $\int_a^b \beta^{-2}\,d\beta$ on
$0 < a \le b$. -/
theorem integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ β in a..b, (β ^ 2)⁻¹ ≤ a⁻¹ := by
  have hderiv : ∀ β ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((β ^ 2)⁻¹) β := by
    intro β hβ
    have hβ_pos : 0 < β := by
      rw [Set.uIcc_of_le hab] at hβ
      exact lt_of_lt_of_le ha hβ.1
    have hd := (hasDerivAt_inv hβ_pos.ne').neg
    simp only [neg_neg] at hd
    convert hd using 1
  have hcont : ContinuousOn (fun β : ℝ ↦ (β ^ 2)⁻¹) (Set.uIcc a b) := by
    intro β hβ
    have hβ_pos : 0 < β := by
      rw [Set.uIcc_of_le hab] at hβ
      exact lt_of_lt_of_le ha hβ.1
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hβ_pos.ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun β : ℝ ↦ (β ^ 2)⁻¹) volume a b :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have h1 : -b⁻¹ - -a⁻¹ = a⁻¹ - b⁻¹ := by ring
  rw [h1]
  linarith [inv_pos.mpr hb_pos]

/-- **Theorem 7.1 (`thm:IQ0` for $\mathcal{I}_{Q_0, K_0}$, `Apoll19.tex:3905`)**:
If $|\widehat{\mathcal{R}_N^U}(r/q + \beta)| \le C U^2 T^{\delta - 1} (\sqrt{q}|\beta|)^{-1}$
for $1 \le q < Q_0$, $(r, q) = 1$, and $K_0 / N \le \beta \le B_q$, then integrating the squared
modulus over $q < Q_0$ and $\beta \in [K_0/N, B_q]$ yields
$$
\sum_{q \in [1, Q_0)} \sum_{(r, q) = 1} \int_{K_0/N}^{B_q}
  \left|\widehat{\mathcal{R}_N^U}\left(\frac{r}{q} + \beta\right)\right|^2 d\beta \le
  C^2 Q_0 U^4 \frac{N}{K_0} T^{2(\delta - 1)}.
$$ -/
theorem thm_7_1_IQ0_K0 (Q₀ : ℕ) (R : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (C U N K₀ Tdelta1 : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q)
    (hR_int : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (K₀ / N) (B q))
    (hR_bnd : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (K₀ / N) (B q),
        ‖R q r β‖ ≤ C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β)) :
    ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2 ≤
      C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  have ha : 0 < K₀ / N := div_pos hK₀ hN
  have hterm : ∀ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2 ≤
      C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hBq := hB q hq
    let M : ℝ := C ^ 2 * U ^ 4 * Tdelta1 ^ 2 / (q : ℝ)
    have hM_nonneg : 0 ≤ M := by positivity
    have hper_r : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2 ≤ M * (N / K₀) := by
      intro r hr
      have hdom : ∀ β ∈ Set.uIcc (K₀ / N) (B q), ‖R q r β‖ ^ 2 ≤ M * (β ^ 2)⁻¹ := by
        intro β hβ
        rw [Set.uIcc_of_le hBq] at hβ
        have hβ_pos : 0 < β := lt_of_lt_of_le ha hβ.1
        have hb := hR_bnd q hq r hr β hβ
        have hsq : ‖R q r β‖ ^ 2 ≤ (C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (R q r β)]) hb
        have hsq_eq : (C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β)) ^ 2 = M * (β ^ 2)⁻¹ := by
          dsimp [M]
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
          ring
        linarith [hsq, hsq_eq]
      have hcont : ContinuousOn (fun β : ℝ ↦ M * (β ^ 2)⁻¹) (Set.uIcc (K₀ / N) (B q)) := by
        intro β hβ
        rw [Set.uIcc_of_le hBq] at hβ
        have hβ_pos : 0 < β := lt_of_lt_of_le ha hβ.1
        exact (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀
          (pow_ne_zero 2 hβ_pos.ne'))).continuousWithinAt
      have hint_rhs : IntervalIntegrable (fun β : ℝ ↦ M * (β ^ 2)⁻¹) volume (K₀ / N) (B q) :=
        hcont.intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on hBq (hR_int q hq r hr) hint_rhs
        (fun β hβ ↦ hdom β (Set.uIcc_of_le hBq ▸ hβ))
      rw [intervalIntegral.integral_const_mul] at hmono
      have hinv := integral_inv_sq_le ha hBq
      have hinv_eq : (K₀ / N)⁻¹ = N / K₀ := by field_simp [hN.ne', hK₀.ne']
      rw [hinv_eq] at hinv
      exact hmono.trans (mul_le_mul_of_nonneg_left hinv hM_nonneg)
    have hcard_le : (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    calc ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2
        ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), M * (N / K₀) :=
          Finset.sum_le_sum hper_r
      _ = (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) * (M * (N / K₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (M * (N / K₀)) := by
          gcongr
      _ = C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀) := by
          dsimp [M]; field_simp [hq_pos.ne']
  have hIco_card : ((Finset.Ico 1 Q₀).card : ℝ) ≤ (Q₀ : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le Q₀ 1
  calc ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2
      ≤ ∑ _q ∈ Finset.Ico 1 Q₀, C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico 1 Q₀).card : ℝ) * (C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q₀ : ℝ) * (C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀)) := by gcongr
    _ = C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by ring

/-- Exact dispersion expansion for Sections 8–9:
$$\sum_{r \in R} \left|\sum_{f \in \mathcal{F}} c_f(r)\right|^2 =
  \sum_{(f, f') : a(f) = a(f')} \sum_{r \in R} c_f(r) \overline{c_{f'}(r)} +
  \sum_{(f, f') : a(f) \neq a(f')} \sum_{r \in R} c_f(r) \overline{c_{f'}(r)}.$$ -/
theorem minorArc_dispersion_expand {ι Ridx : Type*}
    (F : Finset ι) (R : Finset Ridx) (a : ι → ℤ) (c : ι → Ridx → ℂ) :
    (∑ r ∈ R, (‖∑ f ∈ F, c f r‖ ^ 2 : ℂ)) =
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
        ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r) +
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r) := by
  have hnorm_sq : ∀ r : Ridx,
      (‖∑ f ∈ F, c f r‖ ^ 2 : ℂ) =
        ∑ f ∈ F, ∑ f' ∈ F, c f r * starRingEnd ℂ (c f' r) := by
    intro r
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      map_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f' _ ↦ ?_
    ring
  simp_rw [hnorm_sq]
  have hcomm :
      ∑ r ∈ R, ∑ f ∈ F, ∑ f' ∈ F, c f r * starRingEnd ℂ (c f' r) =
        ∑ f ∈ F, ∑ f' ∈ F, ∑ r ∈ R, c f r * starRingEnd ℂ (c f' r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm, ← Finset.sum_product']
  rw [← Finset.sum_filter_add_sum_filter_not (F ×ˢ F) (fun p : ι × ι ↦ a p.1 = a p.2)]

/-- Dyadic minor-arc assembly (`thm:IQ0`, `thm:IQX`, `thm:IQM`, `Apoll19.tex:3905,4432,4868`):
combining the small-$q$ bound $\mathcal{I}_{Q_0, K_0} + \mathcal{I}_{Q_0} \le B_0$ with
dyadic minor-arc bounds $\mathcal{I}_j \le B_j$ for $j \in J$, the total minor-arc $L^2$
contribution is bounded by $B_0 + \sum_{j \in J} B_j$. -/
theorem minorArc_dyadic_assembly {J : Type*} (S : Finset J)
    (I_Q0 : ℝ) (I_dyadic : J → ℝ) (B_Q0 : ℝ) (B_dyadic : J → ℝ)
    (h0 : I_Q0 ≤ B_Q0) (hdy : ∀ j ∈ S, I_dyadic j ≤ B_dyadic j) :
    I_Q0 + ∑ j ∈ S, I_dyadic j ≤ B_Q0 + ∑ j ∈ S, B_dyadic j :=
  add_le_add h0 (Finset.sum_le_sum hdy)

/-- **Sections 8–9 Dispersion Norm Bound (`thm:IQX`, `thm:IQM`, `Apoll19.tex:4432,4868`)**:
Using `minorArc_dispersion_expand`, bounds $\sum_{r \in R} \|\sum_{f \in F} c_f(r)\|^2$
by the sum of diagonal ($a(f) = a(f')$) and off-diagonal ($a(f) \neq a(f')$) pair
exponential sum bounds. -/
theorem minorArc_dispersion_norm_bound {ι Ridx : Type*}
    (F : Finset ι) (R : Finset Ridx) (a : ι → ℤ) (c : ι → Ridx → ℂ)
    (pairBound : ι → ι → ℝ) (D_bound O_bound : ℝ)
    (hpair : ∀ f ∈ F, ∀ f' ∈ F,
      ‖∑ r ∈ R, c f r * starRingEnd ℂ (c f' r)‖ ≤ pairBound f f')
    (hdiag : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2), pairBound p.1 p.2 ≤ D_bound)
    (hoff : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2), pairBound p.1 p.2 ≤ O_bound) :
    ∑ r ∈ R, ‖∑ f ∈ F, c f r‖ ^ 2 ≤ D_bound + O_bound := by
  have hexp := minorArc_dispersion_expand F R a c
  have hreal : ∑ r ∈ R, ‖∑ f ∈ F, c f r‖ ^ 2 =
      ((∑ r ∈ R, (‖∑ f ∈ F, c f r‖ ^ 2 : ℂ))).re := by
    simp_rw [← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hreal, hexp, Complex.add_re]
  have hre_le : ∀ z : ℂ, z.re ≤ ‖z‖ := fun z ↦ Complex.re_le_norm z
  have hdiag_le :
      (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
        ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)).re ≤ D_bound := by
    calc (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
            ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)).re
        ≤ ‖∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
            ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)‖ := hre_le _
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
            ‖∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2), pairBound p.1 p.2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
          exact hpair p.1 hmem.1 p.2 hmem.2
      _ ≤ D_bound := hdiag
  have hoff_le :
      (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)).re ≤ O_bound := by
    calc (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
            ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)).re
        ≤ ‖∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
            ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)‖ := hre_le _
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
            ‖∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2), pairBound p.1 p.2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
          exact hpair p.1 hmem.1 p.2 hmem.2
      _ ≤ O_bound := hoff
  exact add_le_add hdiag_le hoff_le

private lemma norm_addCharMod (q : ℕ) (x : ℤ) : ‖addCharMod q x‖ = 1 := by
  unfold addCharMod
  rw [show 2 * ↑Real.pi * Complex.I * (x : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (x : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Trivial triangle-inequality bound $|\mathcal{S}_f(q_0, r; n, m)| \le 1$ for $q_0 \ge 1$. -/
theorem norm_expSumQuad_le_one (A B C : ℤ) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (r n m : ℤ) :
    ‖expSumQuad A B C q₀ r n m‖ ≤ 1 := by
  unfold expSumQuad
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
      addCharMod q₀ (r * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2) +
        n * (k : ℤ) + m * (ℓ : ℤ))‖ ≤ (q₀ : ℝ) ^ 2 := by
    calc ‖∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, _‖
        ≤ ∑ k ∈ Finset.range q₀, ‖∑ ℓ ∈ Finset.range q₀, _‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
            ‖addCharMod q₀ (r * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
              C * (ℓ : ℤ) ^ 2) + n * (k : ℤ) + m * (ℓ : ℤ))‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ _k ∈ Finset.range q₀, ∑ _ℓ ∈ Finset.range q₀, (1 : ℝ) := by
          simp_rw [norm_addCharMod]
      _ = (q₀ : ℝ) ^ 2 := by simp; ring
  calc (1 / (q₀ : ℝ) ^ 2) * ‖∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, _‖
      ≤ (1 / (q₀ : ℝ) ^ 2) * (q₀ : ℝ) ^ 2 := by gcongr
    _ = 1 := by field_simp [hq₀_pos.ne']

/-- Trivial bound $|\mathcal{S}(q, q_0, f, f', n, m, n', m'; u_0)| \le q$ for $q_0 \ge 1$. -/
theorem norm_pairExpSum_le_card (q : ℕ) {q₀ : ℕ} (hq₀ : 1 ≤ q₀)
    (A B C a A' B' C' a' n m n' m' u₀ : ℤ) :
    ‖pairExpSum q q₀ A B C a A' B' C' a' n m n' m' u₀‖ ≤ (q : ℝ) := by
  unfold pairExpSum
  calc ‖∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          expSumQuad A B C q₀ ((r : ℤ) * u₀) n m *
            starRingEnd ℂ (expSumQuad A' B' C' q₀ ((r : ℤ) * u₀) n' m') *
            addCharMod q ((r : ℤ) * (a' - a))‖
      ≤ ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖expSumQuad A B C q₀ ((r : ℤ) * u₀) n m *
            starRingEnd ℂ (expSumQuad A' B' C' q₀ ((r : ℤ) * u₀) n' m') *
            addCharMod q ((r : ℤ) * (a' - a))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, norm_addCharMod, mul_one]
          have h1 := norm_expSumQuad_le_one A B C hq₀ ((r : ℤ) * u₀) n m
          have h2 := norm_expSumQuad_le_one A' B' C' hq₀ ((r : ℤ) * u₀) n' m'
          calc ‖expSumQuad A B C q₀ ((r : ℤ) * u₀) n m‖ *
                ‖expSumQuad A' B' C' q₀ ((r : ℤ) * u₀) n' m'‖
              ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
    _ = (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- **Sections 8–9 Pair-Sum Dispersion Bound (`thm:IQX`, `thm:IQM`)**:
For any finite family $F$ of quadratic-form tuples $(A_f, B_f, C_f, a_f, n_f, m_f)$ with
weights $w_f \in \mathbb{C}$ and odd squarefree modulus $q \ge 1$, the dispersion sum
$\sum_{(r, q) = 1} \left|\sum_{f \in F} w_f \, \mathcal{S}_f(q, r u_0; n_f, m_f) \,
e_q(-r a_f)\right|^2$
is bounded by the sum of diagonal ($a_f = a_{f'}$) and off-diagonal ($a_f \neq a_{f'}$)
weighted `pairExpSum` bounds. -/
theorem minorArc_pairExpSum_dispersion {ι : Type*} (F : Finset ι)
    (q : ℕ)
    (A B C a n m : ι → ℤ) (w : ι → ℂ) (u₀ : ℤ)
    (pairBound : ι → ι → ℝ) (D_bound O_bound : ℝ)
    (hpair : ∀ f ∈ F, ∀ f' ∈ F,
      ‖pairExpSum q q (A f) (B f) (C f) (a f) (A f') (B f') (C f') (a f')
        (n f) (m f) (n f') (m f') u₀‖ ≤ pairBound f f')
    (hdiag : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
      ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ D_bound)
    (hoff : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
      ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ O_bound) :
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ‖∑ f ∈ F, w f * expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
        addCharMod q (-(r : ℤ) * a f)‖ ^ 2 ≤ D_bound + O_bound := by
  let R := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  let c : ι → ℕ → ℂ := fun f r ↦
    w f * expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
      addCharMod q (-(r : ℤ) * a f)
  refine minorArc_dispersion_norm_bound F R a c
    (fun f f' ↦ ‖w f‖ * ‖w f'‖ * pairBound f f') D_bound O_bound ?_ hdiag hoff
  intro f hf f' hf'
  have hsum_eq :
      ∑ r ∈ R, c f r * starRingEnd ℂ (c f' r) =
        w f * starRingEnd ℂ (w f') *
          pairExpSum q q (A f) (B f) (C f) (a f) (A f') (B f') (C f') (a f')
            (n f) (m f) (n f') (m f') u₀ := by
    unfold pairExpSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [c]
    have hconj_add : starRingEnd ℂ (addCharMod q (-(r : ℤ) * a f')) =
        addCharMod q ((r : ℤ) * a f') := by
      unfold addCharMod
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast, map_ofNat]
      push_cast
      ring
    have hadd_mul : addCharMod q (-(r : ℤ) * a f) * addCharMod q ((r : ℤ) * a f') =
        addCharMod q ((r : ℤ) * (a f' - a f)) := by
      unfold addCharMod
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [map_mul, map_mul, hconj_add]
    calc w f * expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
          addCharMod q (-(r : ℤ) * a f) *
          (starRingEnd ℂ (w f') *
            starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q ((r : ℤ) * u₀) (n f') (m f')) *
            addCharMod q ((r : ℤ) * a f'))
        = w f * starRingEnd ℂ (w f') *
            (expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
              starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q ((r : ℤ) * u₀) (n f') (m f')) *
              (addCharMod q (-(r : ℤ) * a f) * addCharMod q ((r : ℤ) * a f'))) := by ring
      _ = w f * starRingEnd ℂ (w f') *
            (expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
              starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q ((r : ℤ) * u₀) (n f') (m f')) *
              addCharMod q ((r : ℤ) * (a f' - a f))) := by rw [hadd_mul]
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_conj]
  have h1 := hpair f hf f' hf'
  have hw_nn : 0 ≤ ‖w f‖ * ‖w f'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left h1 hw_nn

/-- **Theorem 7.1 (`thm:IQ0` inner major-arc band, `Apoll19.tex:3941-3960`)**:
For $|\beta| \le K_0 / N$, if
$\|R(q, r, \beta)\| \le C (N / K_0) U^2 T^{\delta - 1} / \sqrt{q}$, then integrating over
$\beta \in [-K_0/N, K_0/N]$ and summing over $(r, q) = 1$, $1 \le q < Q_0$ gives
$$
\sum_{q \in [1, Q_0)} \sum_{(r, q) = 1} \int_{-K_0/N}^{K_0/N} \|R(q, r, \beta)\|^2 \, d\beta
  \le 2 C^2 Q_0 U^4 \frac{N}{K_0} T^{2(\delta - 1)}.
$$ -/
theorem thm_7_1_IQ0_inner (Q₀ : ℕ) (R : ℕ → ℕ → ℝ → ℂ)
    (C U N K₀ Tdelta1 : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hR_int : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (-K₀ / N) (K₀ / N))
    (hR_bnd : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-K₀ / N) (K₀ / N),
        ‖R q r β‖ ≤ C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ)) :
    ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2 ≤
      2 * C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  have hle_end : -K₀ / N ≤ K₀ / N := by
    have : 0 < K₀ / N := div_pos hK₀ hN
    rw [neg_div]
    linarith
  have hterm : ∀ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2 ≤
      2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    let M : ℝ := C ^ 2 * (N / K₀) ^ 2 * U ^ 4 * Tdelta1 ^ 2 / (q : ℝ)
    have hper_r : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2 ≤ M * (2 * (K₀ / N)) := by
      intro r hr
      have hdom : ∀ β ∈ Set.Icc (-K₀ / N) (K₀ / N), ‖R q r β‖ ^ 2 ≤ M := by
        intro β hβ
        have hb := hR_bnd q hq r hr β hβ
        have hsq : ‖R q r β‖ ^ 2 ≤
            (C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (R q r β)]) hb
        have hsq_eq : (C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ)) ^ 2 = M := by
          dsimp [M]
          rw [div_pow, Real.sq_sqrt hq_pos.le]
          ring
        linarith
      have hmono := intervalIntegral.integral_mono_on hle_end (hR_int q hq r hr)
        intervalIntegrable_const hdom
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : K₀ / N - -K₀ / N = 2 * (K₀ / N) := by ring
      rw [hlen] at hmono
      linarith
    have hcard_le : (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hM_nn : 0 ≤ M * (2 * (K₀ / N)) := by
      dsimp [M]; positivity
    calc ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2
        ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), M * (2 * (K₀ / N)) :=
          Finset.sum_le_sum hper_r
      _ = (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) *
            (M * (2 * (K₀ / N))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (M * (2 * (K₀ / N))) := by gcongr
      _ = 2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
          dsimp [M]; field_simp [hq_pos.ne', hN.ne', hK₀.ne']
  have hIco_card : ((Finset.Ico 1 Q₀).card : ℝ) ≤ (Q₀ : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le Q₀ 1
  have hterm_nn : 0 ≤ 2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by positivity
  calc ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2
      ≤ ∑ _q ∈ Finset.Ico 1 Q₀, 2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico 1 Q₀).card : ℝ) * (2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q₀ : ℝ) * (2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2) := by gcongr
    _ = 2 * C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by ring

/-- **Theorem 7.1 (`thm:IQ0` full symmetric bound, `Apoll19.tex:3905-3995`)**:
Combining the inner band `[-K₀/N, K₀/N]` (`thm_7_1_IQ0_inner`) with the positive tail
`[K₀/N, B q]` (`thm_7_1_IQ0_K0`) and symmetric negative tail `[-B q, -K₀/N]` (via `β ↦ -β`)
yields the complete small-$q$ minor-arc $L^2$ bound
$$
\mathcal{I}_{Q_0, K_0} + \mathcal{I}_{Q_0} \le
  4 C^2 Q_0 U^4 \frac{N}{K_0} T^{2(\delta - 1)}.
$$ -/
theorem thm_7_1_IQ0_full (Q₀ : ℕ) (R : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (C U N K₀ Tdelta1 : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q)
    (hR_int_in : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (-K₀ / N) (K₀ / N))
    (hR_int_pos : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (K₀ / N) (B q))
    (hR_int_neg : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (-B q) (-K₀ / N))
    (hR_bnd_in : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-K₀ / N) (K₀ / N),
        ‖R q r β‖ ≤ C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ))
    (hR_bnd_pos : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (K₀ / N) (B q),
        ‖R q r β‖ ≤ C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β))
    (hR_bnd_neg : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-B q) (-K₀ / N),
        ‖R q r β‖ ≤ C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * (-β))) :
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) ≤
      4 * C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  have hin := thm_7_1_IQ0_inner Q₀ R C U N K₀ Tdelta1 hN hK₀ hR_int_in hR_bnd_in
  have hpos := thm_7_1_IQ0_K0 Q₀ R B C U N K₀ Tdelta1 hN hK₀ hB hR_int_pos hR_bnd_pos
  let Rneg : ℕ → ℕ → ℝ → ℂ := fun q r β ↦ R q r (-β)
  have hneg_int : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖Rneg q r β‖ ^ 2) volume (K₀ / N) (B q) := by
    intro q hq r hr
    have h1 := IntervalIntegrable.comp_sub_left (hR_int_neg q hq r hr) 0
    simpa [Rneg, zero_sub, neg_div, neg_neg] using h1.symm
  have hneg_bnd : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (K₀ / N) (B q),
        ‖Rneg q r β‖ ≤ C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β) := by
    intro q hq r hr β hβ
    have hβ' : -β ∈ Set.Icc (-B q) (-K₀ / N) := by
      rw [Set.mem_Icc] at hβ ⊢
      rw [neg_div]
      exact ⟨by linarith, by linarith⟩
    simpa [Rneg, neg_neg] using hR_bnd_neg q hq r hr (-β) hβ'
  have hneg := thm_7_1_IQ0_K0 Q₀ Rneg B C U N K₀ Tdelta1 hN hK₀ hB hneg_int hneg_bnd
  have hneg_eq :
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) =
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (K₀ / N)..(B q), ‖Rneg q r β‖ ^ 2) := by
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hc := intervalIntegral.integral_comp_neg (fun β ↦ ‖R q r (-β)‖ ^ 2)
      (a := -B q) (b := -K₀ / N)
    simp only [neg_neg, neg_div] at hc
    rw [neg_div]
    exact hc
  rw [hneg_eq]
  have hnonneg : 0 ≤ C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by positivity
  linarith [hin, hpos, hneg]

/-- **Sections 8–9 Integrated Pair-Sum Dispersion Bound (`thm:IQX`, `thm:IQM`)**:
Integrating `minorArc_pairExpSum_dispersion` over $\beta \in [-B(q), B(q)]$ and summing
over $q \in [Q_1, Q_2)$ bounds the dyadic minor-arc $L^2$ integral by
$\sum_{q \in [Q_1, Q_2)} 2 B(q) (D(q) + O(q))$. -/
theorem minorArc_pairExpSum_integral_bound {ι : Type*} (Q₁ Q₂ : ℕ) (F : Finset ι)
    (B : ℕ → ℝ) (A B_f C_f a n m : ι → ℤ) (w : ℕ → ι → ℝ → ℂ) (u₀ : ℤ)
    (pairBound : ℕ → ι → ι → ℝ) (D_bound O_bound : ℕ → ℝ)
    (hB : ∀ q ∈ Finset.Ico Q₁ Q₂, 0 ≤ B q)
    (hint : ∀ q ∈ Finset.Ico Q₁ Q₂,
      IntervalIntegrable
        (fun β ↦ ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖∑ f ∈ F, w q f β * expSumQuad (A f) (B_f f) (C_f f) q ((r : ℤ) * u₀)
            (n f) (m f) * addCharMod q (-(r : ℤ) * a f)‖ ^ 2)
        volume (-B q) (B q))
    (hpair : ∀ q ∈ Finset.Ico Q₁ Q₂, ∀ f ∈ F, ∀ f' ∈ F,
      ‖pairExpSum q q (A f) (B_f f) (C_f f) (a f)
        (A f') (B_f f') (C_f f') (a f') (n f) (m f) (n f') (m f') u₀‖ ≤ pairBound q f f')
    (hdiag : ∀ q ∈ Finset.Ico Q₁ Q₂, ∀ β ∈ Set.Icc (-B q) (B q),
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
        ‖w q p.1 β‖ * ‖w q p.2 β‖ * pairBound q p.1 p.2 ≤ D_bound q)
    (hoff : ∀ q ∈ Finset.Ico Q₁ Q₂, ∀ β ∈ Set.Icc (-B q) (B q),
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ‖w q p.1 β‖ * ‖w q p.2 β‖ * pairBound q p.1 p.2 ≤ O_bound q) :
    ∑ q ∈ Finset.Ico Q₁ Q₂,
      ∫ β in (-B q)..(B q),
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖∑ f ∈ F, w q f β * expSumQuad (A f) (B_f f) (C_f f) q ((r : ℤ) * u₀)
            (n f) (m f) * addCharMod q (-(r : ℤ) * a f)‖ ^ 2 ≤
      ∑ q ∈ Finset.Ico Q₁ Q₂, 2 * B q * (D_bound q + O_bound q) := by
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hBq : 0 ≤ B q := hB q hq
  have hle_on : ∀ β ∈ Set.Icc (-B q) (B q),
      (∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ‖∑ f ∈ F, w q f β * expSumQuad (A f) (B_f f) (C_f f) q ((r : ℤ) * u₀)
          (n f) (m f) * addCharMod q (-(r : ℤ) * a f)‖ ^ 2) ≤
      D_bound q + O_bound q := by
    intro β hβ
    exact minorArc_pairExpSum_dispersion F q A B_f C_f a n m (fun f ↦ w q f β) u₀
      (pairBound q) (D_bound q) (O_bound q) (hpair q hq) (hdiag q hq β hβ) (hoff q hq β hβ)
  calc ∫ β in (-B q)..(B q),
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ‖∑ f ∈ F, w q f β * expSumQuad (A f) (B_f f) (C_f f) q ((r : ℤ) * u₀)
              (n f) (m f) * addCharMod q (-(r : ℤ) * a f)‖ ^ 2
      ≤ ∫ _β in (-B q)..(B q), (D_bound q + O_bound q) :=
          intervalIntegral.integral_mono_on (by linarith) (hint q hq)
            intervalIntegrable_const hle_on
    _ = (B q - (-B q)) * (D_bound q + O_bound q) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 2 * B q * (D_bound q + O_bound q) := by ring

end Papers.arxiv_1205_4416
