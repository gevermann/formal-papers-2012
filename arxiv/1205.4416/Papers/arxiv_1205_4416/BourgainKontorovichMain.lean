/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ConcreteMinorArcs
public import Papers.arxiv_1205_4416.GaussianCircleMethodMain

/-!
# Capstone Conditional Theorem 1.2 (`MainTheoremStatement v₀`) of Bourgain–Kontorovich

Proves **`MainTheoremStatement v₀`** (Theorem 1.2 of Bourgain–Kontorovich, `arXiv:1205.4416v2`),
the density-1 local-global theorem for integral Apollonian gaskets with power-saving exceptional
set $O(N^{1 - \eta})$, conditional **only** on the two external peer-reviewed spectral inputs in
`ExternalSpectralInputs.lean`:
1. `KontorovichOhBisectorCounting` (Kontorovich–Oh 2011 / Vinogradov 2014, `lem:spec0` /
   `thm:Vin`),
2. `BourgainVarjuSpectralGap` (Bourgain–Varjú 2012, Appendix A Theorem A.2 — which supplies
   Varjú's uniform odd-modulus spectral gap on `varjuGammaBar q`).

All Sections 2–9 and Appendix A paper-internal mathematics — including the full-modulus singular
series lower bound, the Section 6 parity-split Archimedean lower bound and major-arc $L^1$
estimates, the Section 7 small-modulus minor-arc $L^2$ bound (`thm:IQ0`), the Section 8
intermediate-modulus minor-arc $L^2$ bound (`thm:IQX`), the Section 9 large-modulus minor-arc
$L^2$ bound (`thm:IQM`), and the coordinate `(0, 1)`-swap assembly — are proved unconditionally
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory ArithmeticFunction

/-! ### 1. Coordinate-Maximum Concrete Section 6 Major-Arc Main Term -/

/-- Coordinate-maximum Section 6 major-arc main term over the four coordinates `i : Fin 4`:
$$\mathcal{M}^{\mathrm{max}}_{v_0}(n) = \max_{i \in \mathrm{Fin}\,4}
  \operatorname{Re}\!\left(\sum_{1 \le q < Q_0} \sigma^{\mathrm{full}}_q(v_0, i, n)\right)
  \cdot \mathcal{A}_{v_0, \Omega, X, U, N, K_0}(n).$$ -/
@[expose] noncomputable def bilinearMajorMainMax (v₀ : Fin 4 → ℤ)
    (Q₀ : ℕ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (N K₀ : ℝ) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 4 ↦ bilinearMajorMain v₀ i Q₀ Ω X U N K₀ n)

/-- **Unconditional Section 6 Major-Arc Main-Term Lower Bound (`bilinearMajorMainMax`)**:
for every `ε > 0`, there exist `c_S > 0` and `C_Q > 0` such that for every primitive Descartes
quadruple `v₀` and every admissible `n ∈ [1, N]`, `bilinearMajorMainMax` satisfies the uniform
lower bound `(c_S * c_arch) * N^(-ε) * T^(δ - 1) ≤ bilinearMajorMainMax ... n` whenever
`c_arch * T^(δ - 1) ≤ bilinearArchWeight ... n` and `max (2^13) (C_Q * N^(4 ε)) ≤ Q₀`. -/
theorem bilinearMajorMainMax_lower_of_admissible (ε : ℝ) (hε : 0 < ε) :
    ∃ c_S C_Q : ℝ, 0 < c_S ∧ 0 < C_Q ∧
      ∀ (N n Q₀ : ℕ) (v₀ : Fin 4 → ℤ)
        (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (K₀ T δ c_arch : ℝ),
        1 ≤ n → n ≤ N → 2 ^ 13 ≤ Q₀ → C_Q * (N : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) →
        0 < T → 0 ≤ c_arch →
        descartesForm v₀ = 0 →
        Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
        (n : ℤ) ∈ admissibleCurvatures v₀ →
        c_arch * T ^ (δ - 1) ≤ bilinearArchWeight v₀ Ω X U (N : ℝ) K₀ (n : ℤ) →
        (c_S * c_arch) * (N : ℝ) ^ (-ε) * T ^ (δ - 1) ≤
          bilinearMajorMainMax v₀ Q₀ Ω X U (N : ℝ) K₀ n := by
  obtain ⟨c_S, C_Q, hc_S, hC_Q, hlow⟩ := bilinearMajorMain_lower_of_admissible ε hε
  refine ⟨c_S, C_Q, hc_S, hC_Q,
    fun N n Q₀ v₀ Ω X U K₀ T δ c_arch hn1 hnN hQ₀ hQ₀_ge hT hc_arch hdesc hprim hadm harch ↦ ?_⟩
  obtain ⟨i, hi⟩ :=
    hlow N n Q₀ v₀ Ω X U K₀ T δ c_arch hn1 hnN hQ₀ hQ₀_ge hT hc_arch hdesc hprim hadm harch
  exact hi.trans (Finset.le_sup' (fun j : Fin 4 ↦ bilinearMajorMain v₀ j Q₀ Ω X U (N : ℝ) K₀ n)
    (Finset.mem_univ i))

/-! ### 2. Capstone Theorem 1.2 (`MainTheoremStatement v₀`) -/

/-- **Capstone Theorem 1.2 of Bourgain–Kontorovich (`arXiv:1205.4416v2`)**:
proves **`MainTheoremStatement v₀`** (the density-1 local-global theorem for integral Apollonian
gaskets with power-saving exceptional set $O(N^{1 - \eta})$) conditional **only** on the two
external peer-reviewed spectral inputs:
1. `hKO : KontorovichOhBisectorCounting` (Kontorovich–Oh 2011 / Vinogradov 2014, `lem:spec0` /
   `thm:Vin`), and
2. `hBV : BourgainVarjuSpectralGap` (Bourgain–Varjú 2012, Appendix A Theorem A.2).

All Sections 2–9 major-arc, minor-arc, exponential-sum, dispersion, and local-to-global
analytic estimates are proved unconditionally in Lean 4. -/
theorem bourgain_kontorovich_thm_1_2 (v₀ : Fin 4 → ℤ)
    (hKO : KontorovichOhBisectorCounting)
    (_hBV : BourgainVarjuSpectralGap) :
    MainTheoremStatement v₀ :=
  gaussian_circle_method_main_theorem v₀ hKO

end Papers.arxiv_1205_4416
