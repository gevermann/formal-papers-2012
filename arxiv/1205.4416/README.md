# Formalization of Bourgain–Kontorovich (`arXiv:1205.4416v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Paper:** Jean Bourgain and Alex Kontorovich (with an Appendix by Péter P. Varjú), *"On the Local-Global Conjecture for Integral Apollonian Gaskets"*, `arXiv:1205.4416v2` (2012/2013).
- **Source:** <https://arxiv.org/abs/1205.4416v2>
- **License:** Source manuscript distributed under `arXiv-1.0` (<https://arxiv.org/licenses/nonexclusive-distrib/1.0/>); formalization requested publicly by co-author Alex Kontorovich. This Lean 4 formalization is licensed under Apache-2.0.

## Scope

This is a **partial** formalization (`status.scope: partial`) covering the algebraic, congruence, hyperbolic-geometric, local-analytic, exponential-sum, finite-group spectral-transference, local unipotent generation, and Section 3 circle-method counting foundations of `arXiv:1205.4416v2` (Sections 1, 2, 3, Section 4 $\mathbb{H}^3$ isometry action, Lemmas 5.5, 5.10, 5.11, 5.12, 5.13, Proposition 5.14, and Appendix A generator isomorphism, Lemma A.2, Eq. (A.5), and Lemma A.4 $p \ge 5$ Bruhat coverage) under standard Lean axioms, without axiomatizing any of the paper's own theorems. The full infinite-volume spectral theory on $\Gamma \backslash \mathbb{H}^3$ (Patterson–Sullivan–Lax–Phillips, Kontorovich–Oh mixing, Vinogradov effective bisector counting, and Sections 6–9 major/minor arc estimates) and the derivation of `MainTheoremStatement` (Theorem 1.2) from those estimates remain out of scope.

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Conjecture 1.1 (Local-Global Conjecture) | `Papers.arxiv_1205_4416.LocalGlobalConjecture` | [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean) |
| Theorem 1.2 (Density-One Statement) | `Papers.arxiv_1205_4416.MainTheoremStatement` | [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean) |
| Section 2.1 (Descartes Form & Apollonian Group) | `Papers.arxiv_1205_4416.apollonianMonoid_preserves` | [`DescartesAndApollonian.lean`](Papers/arxiv_1205_4416/DescartesAndApollonian.lean) |
| Lemma 2.1 (Sarnak Shifted Binary Quadratic Form & Gasket Membership) | `Papers.arxiv_1205_4416.lemma_2_1`, `Papers.arxiv_1205_4416.lemma_2_1_gasket` | [`DescartesAndApollonian.lean`](Papers/arxiv_1205_4416/DescartesAndApollonian.lean) |
| Section 2.3 (Congruence CRT & Spin Cover $\iota_0$) | `Papers.arxiv_1205_4416.apollonianCong_mul_coprime`, `Papers.arxiv_1205_4416.iota0_preserves_tildeF` | [`CongruenceAndAdmissible.lean`](Papers/arxiv_1205_4416/CongruenceAndAdmissible.lean) |
| Remark 2.4 (Figure 1 Mod-24 Local Obstructions) | `Papers.arxiv_1205_4416.fig1_admissible_mod_24_only`, `Papers.arxiv_1205_4416.fig1_admissible_mod_24_realized` | [`CongruenceAndAdmissible.lean`](Papers/arxiv_1205_4416/CongruenceAndAdmissible.lean) |
| Theorem 3.2 $\implies$ Theorem 3.1 ($L^2$ Markov Reduction) | `Papers.arxiv_1205_4416.thm_3_1_of_thm_3_2` | [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean) |
| Theorem 3.1 $\implies$ Theorem 1.2 ($\ell^1$ Möbius Transfer) | `Papers.arxiv_1205_4416.thm_1_2_of_thm_3_1` | [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean) |
| Section 3.2 (Hat Function Fourier Transform & Minor-Arc $L^2$ Bessel Bound) | `Papers.arxiv_1205_4416.hatFunc_fourierTransform`, `Papers.arxiv_1205_4416.minorArc_L2_le` | [`FourierCircleMethod.lean`](Papers/arxiv_1205_4416/FourierCircleMethod.lean) |
| Section 4 ($\mathrm{SL}_2(\mathbb{C})$ Action & Isometry on $\mathbb{H}^3$) | `Papers.arxiv_1205_4416.h3Act_mul`, `Papers.arxiv_1205_4416.h3Dist_h3Act` | [`HyperbolicSpace.lean`](Papers/arxiv_1205_4416/HyperbolicSpace.lean) |
| Lemma 5.5 (Quadratic Exponential Sum Bound $\mathcal{S}_f$) | `Papers.arxiv_1205_4416.lemma_5_5_odd`, `Papers.arxiv_1205_4416.lemma_5_5_general` | [`ExponentialSums.lean`](Papers/arxiv_1205_4416/ExponentialSums.lean) |
| Lemma 5.10 ($O(1)$ Equivalent Forms in Dyadic Class) | `Papers.arxiv_1205_4416.lemma_5_10` | [`LocalAnalysis.lean`](Papers/arxiv_1205_4416/LocalAnalysis.lean) |
| Lemma 5.11 ($2^{\omega(z_1)} (z_1, k^2)^{1/2}$ Congruence Count) | `Papers.arxiv_1205_4416.lemma_5_11_cong_count` | [`LocalAnalysis.lean`](Papers/arxiv_1205_4416/LocalAnalysis.lean) |
| Lemma 5.12 (Local Square Factorization of Primitive Forms) | `Papers.arxiv_1205_4416.lemma_5_12` | [`LocalAnalysis.lean`](Papers/arxiv_1205_4416/LocalAnalysis.lean) |
| Lemma 5.13 (Lattice Count for $A m^2 + 2 B m n + C n^2 \equiv 0 \pmod d$) | `Papers.arxiv_1205_4416.lemma_5_13` | [`LocalAnalysis.lean`](Papers/arxiv_1205_4416/LocalAnalysis.lean) |
| Proposition 5.14 (Collision Count $f(m,-n) = f'(m',-n')$) | `Papers.arxiv_1205_4416.prop_5_14_divisor_sum`, `Papers.arxiv_1205_4416.prop_5_14` | [`LocalAnalysis.lean`](Papers/arxiv_1205_4416/LocalAnalysis.lean) |
| Lemma A.2 (Varjú Spectral Gap Transference & Eigenvalue Form) | `Papers.arxiv_1205_4416.lemma_A_2_transference`, `Papers.arxiv_1205_4416.lemma_A_2_eigenvalue` | [`SpectralTransference.lean`](Papers/arxiv_1205_4416/SpectralTransference.lean) |
| Appendix A (Generator Isomorphism, Eq. (A.5), & Lemma A.4 Bruhat $A_{36}$ Coverage) | `Papers.arxiv_1205_4416.generators_iso`, `Papers.arxiv_1205_4416.eq_A_5_unip`, `Papers.arxiv_1205_4416.lemma_A_4_unit_c_in_A36` | [`AppendixALocal.lean`](Papers/arxiv_1205_4416/AppendixALocal.lean) |

## Module Structure

- [`DescartesAndApollonian.lean`](Papers/arxiv_1205_4416/DescartesAndApollonian.lean): Descartes quadratic form `descartesForm` (connected to `PaperLib`'s `EuclideanGeometry.descartesQuadForm`), reflections `S1`–`S4`, Apollonian monoid $\mathcal{A}$ and $\Gamma$, spin map `spinHom`, unipotents `C1, C2`, conjugation `JMat`, `xiMat`, Euclidean descent `xiMat_exists_mem_apollonianSO`, and Lemma 2.1 with full gasket membership (`lemma_2_1`, `lemma_2_1_gasket`).
- [`CongruenceAndAdmissible.lean`](Papers/arxiv_1205_4416/CongruenceAndAdmissible.lean): Congruence submonoid `apollonianCong`, CRT intersection (`apollonianCong_mul_coprime`), spin cover `iota0`, admissible curvatures `admissibleCurvatures`, and Figure 1 mod-24 local obstructions and orbit realizations (`fig1_admissible_mod_24_only` and `fig1_admissible_mod_24_realized`).
- [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean): Formal statements of Conjecture 1.1 and Theorem 1.2, together with the Section 3 Markov / $L^2$ and $\ell^1$ Möbius-truncation counting inequalities (`thm_3_1_of_thm_3_2` and `thm_1_2_of_thm_3_1`).
- [`FourierCircleMethod.lean`](Papers/arxiv_1205_4416/FourierCircleMethod.lean): Hat function $\mathfrak{t}$ and its Fourier transform (`hatFunc_fourierTransform`), major/minor arc decomposition (`circleMethod_decomp`), and Bessel's inequality / minor-arc $L^2$ bound (`bessel_ineq_unit`, `minorArc_L2_le`).
- [`HyperbolicSpace.lean`](Papers/arxiv_1205_4416/HyperbolicSpace.lean): Upper half-space $\mathbb{H}^3 = \mathbb{C} \times \mathbb{R}_{>0}$, quaternionic Möbius action of $\mathrm{SL}_2(\mathbb{C})$ (`h3Act_mul`), and $\mathrm{SL}_2(\mathbb{C})$-invariance of the hyperbolic metric (`h3CoshDist_h3Act`, `h3Dist_h3Act`) via Bruhat decomposition.
- [`ExponentialSums.lean`](Papers/arxiv_1205_4416/ExponentialSums.lean): Proofs of Lemma 5.5 (`lemma_5_5_odd` for odd $q_0$, `lemma_5_5_general` for arbitrary $q_0 \ge 1$, and `lemma_5_5_even_counterexample` at $q_0 = 2$) via Weyl differencing and CRT kernel counting.
- [`LocalAnalysis.lean`](Papers/arxiv_1205_4416/LocalAnalysis.lean): Proofs of Lemma 5.10 (`lemma_5_10`, $O(1)$ bound on equivalent forms in a dyadic class), Lemma 5.11 (`lemma_5_11_cong_count`, $2^{\omega(z_1)} (z_1, k^2)^{1/2}$ congruence count), Lemma 5.12 (`lemma_5_12`, local prime-power completion of the square and CRT lifting), Lemma 5.13 (`lemma_5_13`, $M^2/\sqrt{d} + 3M$ lattice count), and Proposition 5.14 (`prop_5_14_divisor_sum`, `prop_5_14`).
- [`SpectralTransference.lean`](Papers/arxiv_1205_4416/SpectralTransference.lean): Proof of Péter Varjú's finite-group Rayleigh-quotient spectral gap transference inequality (`lemma_A_2_transference`) and its Cayley-averaging eigenvalue-gap corollary (`lemma_A_2_eigenvalue`, Lemma A.2).
- [`AppendixALocal.lean`](Papers/arxiv_1205_4416/AppendixALocal.lean): Gaussian integers mod $q$ (`ZiMod q`), Varjú's conjugation isomorphism (`generators_iso`), four-unit-square lifting mod $p^m$ (`sum_four_unit_squares_mod_prime_pow`), lower/upper unipotent generation in $A_{12}(p^m)$ (`eq_A_5_unip`, `lowerUnip_inVarjuAk_12`, `upperUnip_inVarjuAk_12`), and Lemma A.4 Bruhat $A_{36}(p^m)$ coverage for unit-$c'$ matrices (`lemma_A_4_unit_c_in_A36`).
- [`NonVacuity.lean`](Papers/arxiv_1205_4416/NonVacuity.lean): Unconditional joint-hypothesis witnesses instantiating `rootQuadrupleFig1`, `lemma_2_1`, `lemma_5_5_odd`, `lemma_5_10`, `lemma_5_11_cong_count`, `lemma_5_12`, `lemma_5_13`, `h3Dist_h3Act`, `minorArc_L2_le`, `thm_3_1_of_thm_3_2`, `thm_1_2_of_thm_3_1`, `lemma_A_2_transference`, and `eq_A_5_unip`.

## Formalization Notes

1. **Statement Granularity & Bridges:**
   - `LocalGlobalConjecture` and `MainTheoremStatement` quantify over primitive integral Descartes-zero root quadruples (without imposing a bounding-circle negative-orientation predicate), and `MainTheoremStatement` existentially quantifies $\eta > 0$ rather than asserting effective computability.
   - `lemma_2_1` proves the algebraic coordinate identity and `lemma_2_1_gasket` bridges $\gcd(2x, y) = 1$ via Euclidean descent in $\Gamma(2)$ (`xiMat_exists_mem_apollonianSO`) to full membership in `gasketCurvatures v₀`.
   - `fig1_admissible_mod_24_only` and `fig1_admissible_mod_24_realized` establish that admissible curvatures for Figure 1 lie in $\{0, 4, 12, 13, 16, 21\} \pmod{24}$ and that each residue is realized by a concrete orbit element; the all-moduli converse of Remark 2.4 relies on Fuchs's congruence-quotient theorem (`lem:GGq`) and is not yet formalized.
   - `thm_3_1_of_thm_3_2` and `thm_1_2_of_thm_3_1` formalize the finite $L^2$ Markov and $\ell^1$ Möbius-truncation counting steps taking the major-arc, singular-series, and $\ell^1$ error estimates as hypotheses (rather than deriving the paper's full power saving with $T, X, U$ and exceptional set $E_1$).
   - `lemma_A_2_transference` proves the Rayleigh-quotient spectral gap transference inequality for an arbitrary nonempty $S$ and subgroup Rayleigh bounds `gap i`, and `lemma_A_2_eigenvalue` deduces the eigenvalue-gap bound $1 - \lambda_1' \ge \min_i \frac{|S \cap H_i|}{|S|} \frac{1 - \lambda_{\mathrm{sub}}(i)}{2 k^2}$ for any eigenfunction of `cayleyAvg S`.
2. **Spin Map Convention (Eq. 2.9):** The explicit matrix formula (2.9) for $\rho : \mathrm{M}_2(\mathbb{R}) \to \mathrm{M}_4(\mathbb{R})$ in the paper satisfies $\rho(g h) = \rho(h) \rho(g)$ (an anti-homomorphism on $\mathrm{SL}_2(\mathbb{R})$), which is recorded in `spinHom_mul`.
3. **Lemma 5.12 Case 2 (line 3173):** In Lemma 5.12, when $p \mid A$, the conclusion $p \nmid C$ uses both primitivity $\gcd(A, B, C) = 1$ and the hypothesis $p \mid d \mid A C - B^2$ (since $p \mid A$ and $p \mid C$ forces $p \mid B^2$, hence $p \mid B$).
4. **Lemma 5.10 Completing-the-Square Constant:** In the proof of Lemma 5.10 (line 3085), substituting $A = (a^2 + B^2)/C$ from $A C - B^2 = a^2$ gives $A' = C(i + g B/C)^2 + g^2 a^2 / C$ (rather than $g^2 \cdot 4 a^2 / C$ as written in the manuscript); `quadForm_equiv_CA'` and `lemma_5_10` record the exact identity $C A' = (C i + B g)^2 + a^2 g^2$.
5. **Lemma 5.5 2-Adic Sharpness:** In Lemma 5.5 (`eq:cSfbnd1`), the paper restricts to odd $q_0$ for simplicity (`lemma_5_5_odd`: $|\mathcal{S}_f| \le q_0^{-1/2}$). When $q_0 = 2$ and $f(k, \ell) = k^2 + 2 k \ell + \ell^2$, $f(k,\ell) \equiv k + \ell \pmod 2$ is linear mod $2$, so $|\mathcal{S}_f(2, 1; 1, 1)| = 1 > 2^{-1/2}$ (`lemma_5_5_even_counterexample`); for arbitrary $q_0 \ge 1$ with $\gcd(r, q_0) = 1$ and $\gcd(A, B, C, q_0) = 1$, `lemma_5_5_general` proves the sharp general bound $|\mathcal{S}_f| \le 2 q_0^{-1/2}$.
