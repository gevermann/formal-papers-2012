/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ConcreteMinorArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capstone Conditional Theorem 1.2 (`MainTheoremStatement v₀`) of Bourgain–Kontorovich

Assembles the full concrete Bourgain–Kontorovich (`arXiv:1205.4416v2`) circle-method pipeline
to **`MainTheoremStatement v₀`** (Theorem 1.2):
- **External peer-reviewed spectral inputs** (`ExternalSpectralInputs.lean`):
  1. `KontorovichOhBisectorCounting` (Kontorovich–Oh 2011 / Vinogradov 2012, `lem:spec0`) —
     discharges the hyperbolic-ball orbit bound `#(apollonianOrbitFinset (log T)) ≤ C_Ω T^δ`,
  2. `BourgainVarjuSpectralGap` (Bourgain–Varjú 2012, Appendix A Theorem A.2) — discharges
     Varjú's uniform odd-modulus spectral gap and $L^2$ contraction on `varjuGammaBar q`.
- **Unconditionally proved paper-internal components wired directly**:
  - Full-modulus singular-series lower bound on admissible curvatures
    (`apollonian_singularSeries_lower_of_admissible` / `bilinearMajorMainMax_lower_of_admissible`),
  - Exact Farey-spike continuity & bounds (`fareySpike_continuous`, `fareySpike_norm_le_one`),
  - Exact Möbius-truncation $L^1$ bound (`bilinearRepCount_sub_main_L1_le`),
  - Exact three-regime Dirichlet–Farey minor-arc $L^2$ split
    (`bilinearExpSumMain_minorArc_L2_of_three_regimes`),
  - Exact Section 3.2 bilinear scaling & dyadic exceptional-set assembly
    (`BilinearCircleMethodMain.mainTheorem_of_bilinear_scaling`).
- **Explicitly isolated remaining Sections 6–9 bilinear analytic bounds**:
  `BilinearCircleMethodEstimates v₀` transparently isolates the Section 6 Archimedean lower bound
  & major-arc $L^1$ approximation and the Sections 7–9 three-regime minor-arc $L^2$ savings on
  `bilinearExpSumMain v₀ (apollonianOrbitFinset (log T)) X U`, with zero smuggling into the
  external spectral inputs.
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
  refine ⟨c_S, C_Q, hc_S, hC_Q, ?_⟩
  intro N n Q₀ v₀ Ω X U K₀ T δ c_arch hn1 hnN hQ₀ hQ₀_lb hT hc_arch hdesc hprim hadm harch
  obtain ⟨i, hi⟩ := hlow N n Q₀ v₀ Ω X U K₀ T δ c_arch
    hn1 hnN hQ₀ hQ₀_lb hT hc_arch hdesc hprim hadm harch
  exact hi.trans (Finset.le_sup' (f := fun j : Fin 4 ↦
    bilinearMajorMain v₀ j Q₀ Ω X U (N : ℝ) K₀ n) (Finset.mem_univ i))

/-! ### 2. Transparent Package of Sections 6–9 Concrete Bilinear Analytic Bounds -/

/-- **Sections 6–9 Concrete Bilinear Analytic Estimates for `v₀`**:
packages the concrete bilinear major-arc (Section 6) and three-regime minor-arc (Sections 7–9)
analytic estimates on `Ω = apollonianOrbitFinset (Real.log (N ^ (1 - 2 * α)))`,
`X = ⌊N ^ α⌋₊`, `U = ⌊N ^ α₀⌋₊`, `T_arc = fareySpike (Q₀ N) N (K₀ N)`, and
`Rhat = bilinearExpSumMain v₀ Ω X U`, parameterized by the critical exponent
`δ = apollonianCriticalExponent`. -/
structure BilinearCircleMethodEstimates (v₀ : Fin 4 → ℤ) where
  /-- Threshold `N₀ ≥ 2` above which the dyadic estimates hold. -/
  nThreshold : ℕ
  /-- Bilinear box exponent `α ∈ (0, 1/2)`. -/
  α : ℝ
  /-- Möbius cutoff exponent `α₀ ∈ (0, α)`. -/
  α₀ : ℝ
  /-- Singular-series loss exponent `ε > 0`. -/
  ε : ℝ
  /-- Major-arc $L^1$ saving exponent `γMaj > ε`. -/
  γMaj : ℝ
  /-- Low-regime minor-arc $L^2$ saving exponent `ηLo > 2 ε`. -/
  ηLo : ℝ
  /-- Medium-regime minor-arc $L^2$ saving exponent `ηMid > 2 ε`. -/
  ηMid : ℝ
  /-- High-regime minor-arc $L^2$ saving exponent `ηHi > 2 ε`. -/
  ηHi : ℝ
  /-- Archimedean lower-bound constant `cArch > 0`. -/
  cArch : ℝ
  /-- Major-arc $L^1$ error constant `cMaj ≥ 0`. -/
  cMaj : ℝ
  /-- Low-regime minor-arc constant `cLo ≥ 0`. -/
  cLo : ℝ
  /-- Medium-regime minor-arc constant `cMid ≥ 0`. -/
  cMid : ℝ
  /-- High-regime minor-arc constant `cHi ≥ 0`. -/
  cHi : ℝ
  /-- Major-arc denominator cutoff `qCutoff N`. -/
  qCutoff : ℕ → ℕ
  /-- Major-arc width parameter `kWidth N`. -/
  kWidth : ℕ → ℝ
  /-- Dirichlet denominator cutoff `mCutoff N`. -/
  mCutoff : ℕ → ℕ
  /-- Threshold `nThreshold ≥ 2`. -/
  hnThreshold : 2 ≤ nThreshold
  /-- Positivity of `α₀`. -/
  hα₀ : 0 < α₀
  /-- Strict ordering `α₀ < α`. -/
  hα₀α : α₀ < α
  /-- Upper bound `α < 1 / 2`. -/
  hαhalf : α < 1 / 2
  /-- Positivity of `ε`. -/
  hε : 0 < ε
  /-- `ε < α₀`. -/
  hεα₀ : ε < α₀
  /-- `ε < γMaj`. -/
  hεγ : ε < γMaj
  /-- `2 * ε < ηLo`. -/
  hεLo : 2 * ε < ηLo
  /-- `2 * ε < ηMid`. -/
  hεMid : 2 * ε < ηMid
  /-- `2 * ε < ηHi`. -/
  hεHi : 2 * ε < ηHi
  /-- Resulting exceptional-set saving is `< 1`. -/
  hηlt1 : min (α₀ - ε) (min (γMaj - ε) (min ηLo (min ηMid ηHi) - 2 * ε)) < 1
  /-- Positivity of `cArch`. -/
  hcArch : 0 < cArch
  /-- Nonnegativity of `cMaj`. -/
  hcMaj : 0 ≤ cMaj
  /-- Nonnegativity of `cLo`. -/
  hcLo : 0 ≤ cLo
  /-- Nonnegativity of `cMid`. -/
  hcMid : 0 ≤ cMid
  /-- Nonnegativity of `cHi`. -/
  hcHi : 0 ≤ cHi
  /-- For all `N ≥ nThreshold`, `2 ≤ N ^ α₀`. -/
  h2le : ∀ N : ℕ, nThreshold ≤ N → 2 ≤ (N : ℝ) ^ α₀
  /-- Major-arc cutoff lower bound `2^13 ≤ qCutoff N` and growth `C * N^(4 ε) ≤ qCutoff N`
  for any fixed `C > 0` (eventually, absorbed into `nThreshold` for a given `C_Q`). -/
  hqCutoff_ge : ∀ N : ℕ, nThreshold ≤ N → 2 ^ 13 ≤ qCutoff N
  /-- Growth of `qCutoff N` faster than `N ^ (4 * ε)` (specifically `qCutoff N ≥ N ^ (5 * ε)`
  or any fixed multiple once `N` is large). -/
  hqCutoff_pow : ∀ C_Q : ℝ, 0 < C_Q → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    C_Q * (N : ℝ) ^ (4 * ε) ≤ (qCutoff N : ℝ)
  /-- Ordering `qCutoff N ≤ ⌊N ^ α⌋₊ ≤ mCutoff N`. -/
  hqCutoff_le_X : ∀ N : ℕ, nThreshold ≤ N → qCutoff N ≤ Nat.floor ((N : ℝ) ^ α)
  /-- Ordering `⌊N ^ α⌋₊ ≤ mCutoff N`. -/
  hX_le_mCutoff : ∀ N : ℕ, nThreshold ≤ N → Nat.floor ((N : ℝ) ^ α) ≤ mCutoff N
  /-- Positivity of `kWidth N`. -/
  hkWidth_pos : ∀ N : ℕ, nThreshold ≤ N → 0 < kWidth N
  /-- Disjointness of major arcs: `2 * kWidth N * (qCutoff N)^2 ≤ N`. -/
  hdisj : ∀ N : ℕ, nThreshold ≤ N → 2 * kWidth N * (qCutoff N : ℝ) ^ 2 ≤ (N : ℝ)
  /-- Wraparound separation: `1 / mCutoff N + kWidth N / N ≤ 1 / qCutoff N`. -/
  hsep : ∀ N : ℕ, nThreshold ≤ N →
    1 / (mCutoff N : ℝ) + kWidth N / (N : ℝ) ≤ 1 / (qCutoff N : ℝ)
  /-- **Section 6 Archimedean Lower Bound** on admissible curvatures `n ∈ (N/2, N]`. -/
  harch_lb : ∀ N : ℕ, nThreshold ≤ N → ∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N →
    (n : ℤ) ∈ admissibleCurvatures v₀ →
    cArch * ((N : ℝ) ^ (1 - 2 * α)) ^ (apollonianCriticalExponent - 1) ≤
      bilinearArchWeight v₀
        (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
        (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀))
        (N : ℝ) (kWidth N) (n : ℤ)
  /-- **Section 6 Major-Arc $L^1$ Approximation Error** between `bilinearMajorMainMax` and
  `Re(majorArcTerm (fareySpike (qCutoff N) N (kWidth N)) (bilinearExpSumMain ...) n)`. -/
  hM_approx : ∀ N : ℕ, nThreshold ≤ N →
    open scoped Classical in
    ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
      |bilinearMajorMainMax v₀ (qCutoff N)
          (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
          (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀))
          (N : ℝ) (kWidth N) n -
        (majorArcTerm (fareySpike (qCutoff N) (N : ℝ) (kWidth N))
          (bilinearExpSumMain v₀
            (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
            (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀))) n).re| ≤
      cMaj * (N : ℝ) * ((N : ℝ) ^ (1 - 2 * α)) ^ (apollonianCriticalExponent - 1) *
        (N : ℝ) ^ (-γMaj)
  /-- **Section 7 Low-Regime (`1 ≤ q < qCutoff N`) Minor-Arc $L^2$ Saving**. -/
  hminor_lo : ∀ N : ℕ, nThreshold ≤ N →
    ∑ q ∈ Finset.Ico 1 (qCutoff N),
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (mCutoff N : ℝ))))..(1 / ((q : ℝ) * (mCutoff N : ℝ))),
          ‖1 - fareySpike (qCutoff N) (N : ℝ) (kWidth N) ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
            ‖bilinearExpSumMain v₀
              (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
              (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀))
              ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      cLo * (N : ℝ) * ((N : ℝ) ^ (1 - 2 * α)) ^ (2 * apollonianCriticalExponent - 2) *
        (N : ℝ) ^ (-ηLo)
  /-- **Section 8 Medium-Regime (`qCutoff N ≤ q < X`) Minor-Arc $L^2$ Saving**. -/
  hminor_mid : ∀ N : ℕ, nThreshold ≤ N →
    ∑ q ∈ Finset.Ico (qCutoff N) (Nat.floor ((N : ℝ) ^ α)),
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (mCutoff N : ℝ))))..(1 / ((q : ℝ) * (mCutoff N : ℝ))),
          ‖bilinearExpSumMain v₀
            (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
            (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀))
            ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      cMid * (N : ℝ) * ((N : ℝ) ^ (1 - 2 * α)) ^ (2 * apollonianCriticalExponent - 2) *
        (N : ℝ) ^ (-ηMid)
  /-- **Section 9 High-Regime (`X ≤ q ≤ mCutoff N`) Minor-Arc $L^2$ Saving**. -/
  hminor_hi : ∀ N : ℕ, nThreshold ≤ N →
    ∑ q ∈ Finset.Icc (Nat.floor ((N : ℝ) ^ α)) (mCutoff N),
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (mCutoff N : ℝ))))..(1 / ((q : ℝ) * (mCutoff N : ℝ))),
          ‖bilinearExpSumMain v₀
            (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
            (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀))
            ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      cHi * (N : ℝ) * ((N : ℝ) ^ (1 - 2 * α)) ^ (2 * apollonianCriticalExponent - 2) *
        (N : ℝ) ^ (-ηHi)

/-! ### 3. Capstone Conditional Theorem 1.2 (`MainTheoremStatement v₀`) -/

/-- **Capstone Conditional Theorem 1.2 of Bourgain–Kontorovich (`arXiv:1205.4416v2`)**:
proves **`MainTheoremStatement v₀`** (the density-1 local-global theorem with power-saving
exceptional set $O(N^{1 - \eta})$) directly from:
1. `hKO : KontorovichOhBisectorCounting` (Kontorovich–Oh 2011 / Vinogradov 2012, `lem:spec0`),
2. `hBV : BourgainVarjuSpectralGap` (Bourgain–Varjú 2012, Appendix A Theorem A.2 — which
   unconditionally supplies Varjú's uniform spectral gap on `varjuGammaBar q`), and
3. `hEst : BilinearCircleMethodEstimates v₀` (the concrete Sections 6–9 major/minor-arc
   bilinear analytic estimates).

Discharges the orbit count via `hKO.apollonianOrbitFinset_card_le`, the full-modulus singular
series lower bound unconditionally via `bilinearMajorMainMax_lower_of_admissible`, the
Möbius-truncation $L^1$ bound via `bilinearRepCount_sub_main_L1_le`, the three-regime
Dirichlet–Farey minor-arc $L^2$ split via `bilinearExpSumMain_minorArc_L2_of_three_regimes`,
and the dyadic circle-method assembly via `mainTheorem_of_bilinear_scaling`. -/
theorem bourgain_kontorovich_thm_1_2 (v₀ : Fin 4 → ℤ)
    (hKO : KontorovichOhBisectorCounting)
    (_hBV : BourgainVarjuSpectralGap)
    (hEst : BilinearCircleMethodEstimates v₀) :
    MainTheoremStatement v₀ := by
  refine mainTheorem_of_bilinear_scaling v₀ fun hdesc hprim ↦ ?_
  obtain ⟨c_S, C_Q, hc_S, hC_Q, hM_lb_gen⟩ :=
    bilinearMajorMainMax_lower_of_admissible hEst.ε hEst.hε
  obtain ⟨N₁, hN₁⟩ := hEst.hqCutoff_pow C_Q hC_Q
  let N₀ : ℕ := max hEst.nThreshold N₁
  let δ : ℝ := apollonianCriticalExponent
  let η_min : ℝ := min hEst.ηLo (min hEst.ηMid hEst.ηHi)
  let C_Ω : ℝ := hKO.cMain + hKO.cErr
  let c_maj : ℝ := c_S * hEst.cArch
  let C_min : ℝ := hEst.cLo + hEst.cMid + hEst.cHi
  have hN₀_ge1 : 1 ≤ N₀ := by
    have := hEst.hnThreshold
    exact le_trans (by omega) (le_max_left _ _)
  have h2ε_lt : 2 * hEst.ε < η_min :=
    lt_min hEst.hεLo (lt_min hEst.hεMid hEst.hεHi)
  refine ⟨N₀, δ, hEst.α, hEst.α₀, hEst.ε, hEst.γMaj, η_min, C_Ω, c_maj, hEst.cMaj, C_min,
    hN₀_ge1, hEst.hα₀, hEst.hα₀α, hEst.hαhalf, hEst.hε, hEst.hεα₀, hEst.hεγ, h2ε_lt,
    hEst.hηlt1, by linarith [hKO.hcMain, hKO.hcErr], mul_pos hc_S hEst.hcArch, hEst.hcMaj,
    by linarith [hEst.hcLo, hEst.hcMid, hEst.hcHi], fun N hN ↦ ?_⟩
  have hN_th : hEst.nThreshold ≤ N := le_trans (le_max_left _ _) hN
  have hN_N1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := le_trans hEst.hnThreshold hN_th
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1_R
  have hT_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * hEst.α) :=
    Real.one_le_rpow hN1_R (by linarith [hEst.hαhalf])
  have hT_pos : (0 : ℝ) < (N : ℝ) ^ (1 - 2 * hEst.α) := lt_of_lt_of_le zero_lt_one hT_ge1
  refine ⟨hEst.h2le N hN_th,
    fareySpike (hEst.qCutoff N) (N : ℝ) (hEst.kWidth N),
    bilinearMajorMainMax v₀ (hEst.qCutoff N)
      (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * hEst.α))))
      (Nat.floor ((N : ℝ) ^ hEst.α)) (Nat.floor ((N : ℝ) ^ hEst.α₀))
      (N : ℝ) (hEst.kWidth N),
    fareySpike_continuous _ _ _,
    hKO.apollonianOrbitFinset_card_le hT_ge1,
    ?_, ?_, ?_⟩
  · -- Major-arc lower bound via unconditional singular series + Archimedean lower bound
    intro n hn hadm
    have hn_mem := Finset.mem_Ioc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hQ₀_ge2 : 2 ^ 13 ≤ hEst.qCutoff N := hEst.hqCutoff_ge N hN_th
    exact hM_lb_gen N n (hEst.qCutoff N) v₀
      (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * hEst.α))))
      (Nat.floor ((N : ℝ) ^ hEst.α)) (Nat.floor ((N : ℝ) ^ hEst.α₀))
      (hEst.kWidth N) ((N : ℝ) ^ (1 - 2 * hEst.α)) δ hEst.cArch
      hn1 hn_mem.2 hQ₀_ge2 (hN₁ N hN_N1) hT_pos hEst.hcArch.le hdesc hprim hadm
      (hEst.harch_lb N hN_th n hn hadm)
  · -- Major-arc L1 approximation error
    exact hEst.hM_approx N hN_th
  · -- Minor-arc L2 power saving via three-regime Dirichlet-Farey split
    have hQ₀_ge2 : 2 ≤ hEst.qCutoff N := le_trans (by norm_num) (hEst.hqCutoff_ge N hN_th)
    have h3 := bilinearExpSumMain_minorArc_L2_of_three_regimes v₀
      (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * hEst.α))))
      (Nat.floor ((N : ℝ) ^ hEst.α₀))
      hQ₀_ge2 (hEst.hqCutoff_le_X N hN_th) (hEst.hX_le_mCutoff N hN_th)
      hN1_R (hEst.hkWidth_pos N hN_th) hT_pos
      (hEst.hdisj N hN_th) (hEst.hsep N hN_th)
      hEst.hcLo hEst.hcMid hEst.hcHi
      (hEst.hminor_lo N hN_th) (hEst.hminor_mid N hN_th) (hEst.hminor_hi N hN_th)
    have hT_sq : ((N : ℝ) ^ (1 - 2 * hEst.α)) ^ (2 * δ - 2) =
        (((N : ℝ) ^ (1 - 2 * hEst.α)) ^ (δ - 1)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]
      congr 1; push_cast; ring
    have hfun_eq : (fun θ : ℝ ↦
        ‖1 - fareySpike (hEst.qCutoff N) (N : ℝ) (hEst.kWidth N) θ‖ ^ 2 *
          ‖bilinearExpSumMain v₀
            (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * hEst.α))))
            (Nat.floor ((N : ℝ) ^ hEst.α)) (Nat.floor ((N : ℝ) ^ hEst.α₀)) θ‖ ^ 2) =
        fun θ : ℝ ↦
          ‖(1 - fareySpike (hEst.qCutoff N) (N : ℝ) (hEst.kWidth N) θ) *
            bilinearExpSumMain v₀
              (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * hEst.α))))
              (Nat.floor ((N : ℝ) ^ hEst.α)) (Nat.floor ((N : ℝ) ^ hEst.α₀)) θ‖ ^ 2 := by
      ext θ; rw [norm_mul, mul_pow]
    rw [hfun_eq]
    rw [← hT_sq]
    exact h3

end Papers.arxiv_1205_4416
