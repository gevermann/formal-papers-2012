/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.FourierCircleMethod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Singular Series Local Factors, Major-Arc Lower Bound (`thm:cMNis`),
and Exceptional Set (`thm:cMNtoMNU`)

Formalizes the Section 6 singular series and major-arc lower bound machinery from
Bourgain–Kontorovich (`arXiv:1205.4416v2`, `Apoll19.tex:3456-3575`):
- `localModularDensity`: coset-averaged Ramanujan sum at modulus $q$.
- `localModularDensity_prime_factor`: exact identity
  $1 + \frac{1}{|G_0(p)|} \sum_{g_0 \in G_0(p)} c_p(\mathrm{phase}(g_0)) =
  p \cdot \frac{\#\{g_0 \in G_0(p) \mid p \mid \mathrm{phase}(g_0)\}}{|G_0(p)|} \ge 0$.
- `localModularDensity_prime_pow_telescope`: telescoping of partial Euler factors
  $1 + \sum_{j=1}^k \frac{1}{|G_0(p^j)|} \sum_{g_0 \in G_0(p^j)} c_{p^j}(\mathrm{phase}(g_0))$
  under regular projection to
  $p^k \cdot \frac{\#\{g_0 \in G_0(p^k) \mid p^k \mid \mathrm{phase}(p^k, g_0)\}}
    {|G_0(p^k)|} \ge 0$.
- `thm_6_1_major_arc_lower` (**Theorem 6.1**, `thm:cMNis`): combining
  `majorArc_singularSeries_approx` and `archimedeanWeight_ge` to obtain
  $\operatorname{Re}(\mathfrak{M}) \ge
  \frac{1}{5} c_{\mathfrak{S}} \frac{K_0}{N} c_{\mathrm{arch}}$.
- `thm_6_2_exceptional_set` (**Theorem 6.2**, `thm:cMNtoMNU`): $\ell^1$ Markov
  exceptional-set transfer from $\mathcal{M}_N$ to $\mathcal{M}_N^U$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-- Coset-averaged Ramanujan sum $\frac{1}{|G_0(q)|} \sum_{g_0 \in G_0(q)} c_q(\mathrm{phase}(g_0))$
at modulus $q$. -/
@[expose] noncomputable def localModularDensity {Γ₀ : Type*}
    (G₀ : ℕ → Finset Γ₀) (phase : ℕ → Γ₀ → ℤ) (q : ℕ) : ℂ :=
  (1 / ((G₀ q).card : ℂ)) * ∑ g₀ ∈ G₀ q, ramanujanSum q (phase q g₀)

/-- At a prime $p$, the local Euler factor $1 + \mathrm{localModularDensity}(p)$ equals
$p \cdot \frac{\#\{g_0 \in G_0(p) \mid p \mid \mathrm{phase}(p, g_0)\}}{|G_0(p)|}$. -/
theorem localModularDensity_prime_factor {Γ₀ : Type*}
    (G₀ : ℕ → Finset Γ₀) (phase : ℕ → Γ₀ → ℤ) {p : ℕ} (hp : Nat.Prime p)
    (hcard : (G₀ p).Nonempty) :
    1 + localModularDensity G₀ phase p =
      (p : ℂ) * (((G₀ p).filter (fun g₀ ↦ (p : ℤ) ∣ phase p g₀)).card : ℂ) /
        ((G₀ p).card : ℂ) := by
  have hcard_ne : ((G₀ p).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hcard).ne'
  unfold localModularDensity
  have hsum : ∑ g₀ ∈ G₀ p, ramanujanSum p (phase p g₀) =
      (p : ℂ) * (((G₀ p).filter (fun g₀ ↦ (p : ℤ) ∣ phase p g₀)).card : ℂ) -
        ((G₀ p).card : ℂ) := by
    simp_rw [ramanujanSum_prime hp]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := G₀ p) (p := fun g₀ ↦ (p : ℤ) ∣ phase p g₀)
    have hpartC : (((G₀ p).filter (fun g₀ ↦ (p : ℤ) ∣ phase p g₀)).card : ℂ) +
        (((G₀ p).filter (fun g₀ ↦ ¬(p : ℤ) ∣ phase p g₀)).card : ℂ) = ((G₀ p).card : ℂ) := by
      exact_mod_cast hpart
    linear_combination -hpartC
  rw [hsum]
  field_simp [hcard_ne]
  ring

/-- Local prime-power Euler factor telescoping: if for each $1 \le j \le k$ the proportion of
cosets satisfying $p^{j-1} \mid \mathrm{phase}(p^j, g_0)$ equals the proportion at level $p^{j-1}$,
then the partial sum $1 + \sum_{j=1}^k \mathrm{localModularDensity}(p^j)$ telescopes to
$p^k \cdot \frac{\#\{g_0 \in G_0(p^k) \mid p^k \mid \mathrm{phase}(p^k, g_0)\}}{|G_0(p^k)|}$. -/
theorem localModularDensity_prime_pow_telescope {Γ₀ : Type*}
    (G₀ : ℕ → Finset Γ₀) (phase : ℕ → Γ₀ → ℤ) {p : ℕ} (hp : Nat.Prime p)
    (hcard : ∀ j : ℕ, (G₀ (p ^ j)).Nonempty)
    (hproj : ∀ j : ℕ, 1 ≤ j →
      (((G₀ (p ^ j)).filter (fun g₀ ↦ ((p ^ (j - 1) : ℕ) : ℤ) ∣ phase (p ^ j) g₀)).card : ℂ) /
          ((G₀ (p ^ j)).card : ℂ) =
        (((G₀ (p ^ (j - 1))).filter (fun g₀ ↦
            ((p ^ (j - 1) : ℕ) : ℤ) ∣ phase (p ^ (j - 1)) g₀)).card : ℂ) /
          ((G₀ (p ^ (j - 1))).card : ℂ))
    (k : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 k, localModularDensity G₀ phase (p ^ j) =
      ((p ^ k : ℕ) : ℂ) *
        (((G₀ (p ^ k)).filter (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ k) g₀)).card : ℂ) /
          ((G₀ (p ^ k)).card : ℂ) := by
  induction k with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := by ext x; simp
    have hcard0 : ((G₀ 1).card : ℂ) ≠ 0 := by
      simpa using Nat.cast_ne_zero (R := ℂ).mpr (Finset.card_pos.mpr (hcard 0)).ne'
    simp only [h0, Finset.sum_empty, add_zero, pow_zero, Nat.cast_one, one_mul,
      one_dvd, Finset.filter_true]
    field_simp [hcard0]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, add_comm (localModularDensity G₀ phase _),
      ← add_assoc, ih]
    have hk1 : 1 ≤ k + 1 := by omega
    have hcard_ne : ((G₀ (p ^ (k + 1))).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hcard (k + 1))).ne'
    have hterm : localModularDensity G₀ phase (p ^ (k + 1)) =
        ((p ^ (k + 1) : ℕ) : ℂ) *
            (((G₀ (p ^ (k + 1))).filter
              (fun g₀ ↦ ((p ^ (k + 1) : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ) /
              ((G₀ (p ^ (k + 1))).card : ℂ) -
          ((p ^ k : ℕ) : ℂ) *
            (((G₀ (p ^ k)).filter
              (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ k) g₀)).card : ℂ) /
              ((G₀ (p ^ k)).card : ℂ) := by
      unfold localModularDensity
      have hsum : ∑ g₀ ∈ G₀ (p ^ (k + 1)), ramanujanSum (p ^ (k + 1)) (phase (p ^ (k + 1)) g₀) =
          ((p ^ (k + 1) : ℕ) : ℂ) *
              (((G₀ (p ^ (k + 1))).filter
                (fun g₀ ↦ ((p ^ (k + 1) : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ) -
            ((p ^ k : ℕ) : ℂ) *
              (((G₀ (p ^ (k + 1))).filter
                (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ) := by
        simp_rw [ramanujanSum_prime_pow hp hk1, Finset.sum_sub_distrib, Finset.sum_ite,
          Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        ring
      rw [hsum, mul_sub]
      have hpj := hproj (k + 1) hk1
      simp only [Nat.add_sub_cancel] at hpj
      let c_next : ℂ := (((G₀ (p ^ (k + 1))).filter
        (fun g₀ ↦ ((p ^ (k + 1) : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ)
      let c_cur : ℂ := (((G₀ (p ^ (k + 1))).filter
        (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ)
      change (1 / ((G₀ (p ^ (k + 1))).card : ℂ)) * (((p ^ (k + 1) : ℕ) : ℂ) * c_next) -
          (1 / ((G₀ (p ^ (k + 1))).card : ℂ)) * (((p ^ k : ℕ) : ℂ) * c_cur) = _
      have h1_term : (1 / ((G₀ (p ^ (k + 1))).card : ℂ)) * (((p ^ (k + 1) : ℕ) : ℂ) * c_next) =
          ((p ^ (k + 1) : ℕ) : ℂ) * c_next / ((G₀ (p ^ (k + 1))).card : ℂ) := by ring
      have h2_term : (1 / ((G₀ (p ^ (k + 1))).card : ℂ)) * (((p ^ k : ℕ) : ℂ) * c_cur) =
          ((p ^ k : ℕ) : ℂ) * (c_cur / ((G₀ (p ^ (k + 1))).card : ℂ)) := by ring
      rw [h1_term, h2_term]
      have hpj' : c_cur / ((G₀ (p ^ (k + 1))).card : ℂ) =
          (((G₀ (p ^ k)).filter (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ k) g₀)).card : ℂ) /
            ((G₀ (p ^ k)).card : ℂ) := hpj
      rw [hpj']
      ring
    rw [hterm]
    ring

/-- **Theorem 6.1 (`thm:cMNis`, `Apoll19.tex:3456`)**:
Combining `majorArc_singularSeries_approx` and `archimedeanWeight_ge` from
`FourierCircleMethod.lean`, if the truncated singular series satisfies
$\operatorname{Re}(\mathfrak{S}_{Q_0}) \ge c_{\mathfrak{S}} > 0$ and the coset approximation
error satisfies $(Q_0)^4 \frac{K_0}{N} E_{\mathrm{coset}} \le \frac{1}{2} c_{\mathfrak{S}} W$,
then the major-arc contribution satisfies
$$
\operatorname{Re}(\mathfrak{M}) \ge
  \frac{1}{5} c_{\mathfrak{S}} \frac{K_0}{N}
  \cdot \#\{\gamma \in F \mid |\mathrm{val}(\gamma)| < \tfrac{N}{2 K_0}\}.
$$ -/
theorem thm_6_1_major_arc_lower {G : Type*} (F : Finset G)
    (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, G → G₀ q) (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (val : G → ℝ) (N K₀ E_coset c_S : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hE : 0 ≤ E_coset) (hc_S : 0 ≤ c_S)
    (hcoset : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      ‖∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
        (1 / (idx q : ℂ)) * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ)‖ ≤ E_coset)
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (herr : (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
      (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀) :
    let eMod : ℕ → ℤ → ℂ := fun q a ↦
      Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) / (q : ℝ))
    let fM : ℂ := ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ ∈ F, eMod q ((r : ℤ) * phase q (coset q γ)) *
        ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * β * val γ)
    (1 / 5 : ℝ) * c_S * (K₀ / N) *
        ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) ≤ fM.re := by
  intro eMod fM
  have happrox := majorArc_singularSeries_approx F Q₀ hQ₀ G₀ coset phase idx hG₀_card
    val N K₀ hN hK₀ E_coset hE hcoset
  have hre_diff :
      (singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re - fM.re ≤
        ‖fM - singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)‖ := by
    have h1 : (singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re -
        fM.re =
        -(fM - singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re := by
      simp [Complex.sub_re]
    rw [h1]
    exact (Complex.re_le_norm (-(fM -
      singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)))).trans
        (by rw [norm_neg])
  have hre_prod :
      (singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re =
        (singularSeriesTrunc Q₀ G₀ phase idx).re * archimedeanWeight F val N K₀ := by
    simp [Complex.mul_re]
  have hW_nonneg : 0 ≤ archimedeanWeight F val N K₀ :=
    archimedeanWeight_nonneg F val hN hK₀
  have hW_ge := archimedeanWeight_ge F val hN hK₀
  have h_half : (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀ ≤ fM.re := by
    have hprod_ge : c_S * archimedeanWeight F val N K₀ ≤
        (singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re := by
      rw [hre_prod]
      exact mul_le_mul_of_nonneg_right hS_re hW_nonneg
    linarith [happrox, hre_diff, herr, hprod_ge]
  have h_arch_scaled : (1 / 5 : ℝ) * c_S * (K₀ / N) *
      ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) ≤
      (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀ := by
    calc (1 / 5 : ℝ) * c_S * (K₀ / N) *
          ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ)
        = (1 / 2 : ℝ) * c_S * ((2 / 5 : ℝ) * (K₀ / N) *
            ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀ := by
          gcongr
  exact h_arch_scaled.trans h_half

/-- **Theorem 6.2 (`thm:cMNtoMNU`, `Apoll19.tex:3539`)**:
Given a finite set $S$ of curvatures on which the major-arc contribution satisfies
$\mathcal{M}_N(n) \ge L > 0$ and the $\ell^1$ discrepancy satisfies
$\sum_{n \in S} |\mathcal{M}_N(n) - \mathcal{M}_N^U(n)| \le E$, the exceptional subset of
$n \in S$ where $\mathcal{M}_N^U(n) < \frac{1}{2} L$ has cardinality at most $2 E / L$. -/
theorem thm_6_2_exceptional_set (S : Finset ℕ) (M MNU : ℕ → ℝ) (L E : ℝ)
    (hL : 0 < L)
    (hM : ∀ n ∈ S, L ≤ M n)
    (hl1 : ∑ n ∈ S, |M n - MNU n| ≤ E) :
    ((S.filter (fun n ↦ MNU n < (1 / 2 : ℝ) * L)).card : ℝ) ≤ 2 * E / L := by
  let Sbad := S.filter (fun n ↦ MNU n < (1 / 2 : ℝ) * L)
  have hbad_ge : ∀ n ∈ Sbad, (1 / 2 : ℝ) * L ≤ |M n - MNU n| := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hMn : L ≤ M n := hM n hmem.1
    have hMNUn : MNU n < (1 / 2 : ℝ) * L := hmem.2
    have hdiff : (1 / 2 : ℝ) * L ≤ M n - MNU n := by linarith
    exact hdiff.trans (le_abs_self _)
  have hsum_bad : (Sbad.card : ℝ) * ((1 / 2 : ℝ) * L) ≤ ∑ n ∈ Sbad, |M n - MNU n| := by
    calc (Sbad.card : ℝ) * ((1 / 2 : ℝ) * L)
        = ∑ _n ∈ Sbad, ((1 / 2 : ℝ) * L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Sbad, |M n - MNU n| := Finset.sum_le_sum hbad_ge
  have hsum_sub : ∑ n ∈ Sbad, |M n - MNU n| ≤ ∑ n ∈ S, |M n - MNU n| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ abs_nonneg _)
  have hmain : (Sbad.card : ℝ) * ((1 / 2 : ℝ) * L) ≤ E :=
    hsum_bad.trans (hsum_sub.trans hl1)
  rw [le_div_iff₀ hL]
  linarith

end Papers.arxiv_1205_4416
