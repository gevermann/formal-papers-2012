# Formalization of Bourgain–Kontorovich (`arXiv:1205.4416v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Paper:** Jean Bourgain and Alex Kontorovich (with an Appendix by Péter P. Varjú), *"On the Local-Global Conjecture for Integral Apollonian Gaskets"*, `arXiv:1205.4416v2` (2012/2013).
- **Source:** <https://arxiv.org/abs/1205.4416v2>
- **License:** Source manuscript distributed under `arXiv-1.0` (<https://arxiv.org/licenses/nonexclusive-distrib/1.0/>); formalization requested publicly by co-author Alex Kontorovich. This Lean 4 formalization is licensed under Apache-2.0.

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Conjecture 1.1 (Local-Global Conjecture) | `Papers.arxiv_1205_4416.LocalGlobalConjecture` | [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean) |
| Theorem 1.2 (Density-One Statement) | `Papers.arxiv_1205_4416.MainTheoremStatement` | [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean) |
| Section 2.1 (Descartes Form & Apollonian Group) | `Papers.arxiv_1205_4416.apollonianMonoid_preserves` | [`DescartesAndApollonian.lean`](Papers/arxiv_1205_4416/DescartesAndApollonian.lean) |
| Lemma 2.1 (Sarnak Shifted Binary Quadratic Form) | `Papers.arxiv_1205_4416.lemma_2_1` | [`DescartesAndApollonian.lean`](Papers/arxiv_1205_4416/DescartesAndApollonian.lean) |
| Section 2.3 (Congruence CRT & Spin Cover $\iota_0$) | `Papers.arxiv_1205_4416.apollonianCong_mul_coprime`, `Papers.arxiv_1205_4416.iota0_preserves_tildeF` | [`CongruenceAndAdmissible.lean`](Papers/arxiv_1205_4416/CongruenceAndAdmissible.lean) |
| Remark 2.4 (Figure 1 Mod-24 Local Obstructions) | `Papers.arxiv_1205_4416.fig1_admissible_mod_24_only`, `Papers.arxiv_1205_4416.fig1_admissible_mod_24_realized` | [`CongruenceAndAdmissible.lean`](Papers/arxiv_1205_4416/CongruenceAndAdmissible.lean) |
| Theorem 3.2 $\implies$ Theorem 3.1 ($L^2$ Markov Reduction) | `Papers.arxiv_1205_4416.thm_3_1_of_thm_3_2` | [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean) |
| Theorem 3.1 $\implies$ Theorem 1.2 ($\ell^1$ Möbius Transfer) | `Papers.arxiv_1205_4416.thm_1_2_of_thm_3_1` | [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean) |
| Lemma 5.12 (Local Square Factorization of Primitive Forms) | `Papers.arxiv_1205_4416.lemma_5_12` | [`LocalAnalysis.lean`](Papers/arxiv_1205_4416/LocalAnalysis.lean) |
| Lemma A.2 (Varjú Spectral Gap Transference) | `Papers.arxiv_1205_4416.lemma_A_2_transference` | [`SpectralTransference.lean`](Papers/arxiv_1205_4416/SpectralTransference.lean) |

## Module Structure

- [`DescartesAndApollonian.lean`](Papers/arxiv_1205_4416/DescartesAndApollonian.lean): Descartes quadratic form `descartesForm` (connected to `PaperLib`'s `EuclideanGeometry.descartesQuadForm`), reflections `S1`–`S4`, Apollonian monoid $\mathcal{A}$ and $\Gamma$, spin homomorphism `spinHom`, unipotents `C1, C2`, conjugation `JMat`, `xiMat`, and Lemma 2.1 (`lemma_2_1`).
- [`CongruenceAndAdmissible.lean`](Papers/arxiv_1205_4416/CongruenceAndAdmissible.lean): Congruence submonoid `apollonianCong`, CRT intersection (`apollonianCong_mul_coprime`), spin cover `iota0`, admissible curvatures `admissibleCurvatures`, and exact mod-24 characterization for Figure 1 (`fig1_admissible_mod_24_only` and `fig1_admissible_mod_24_realized`).
- [`CircleMethodReduction.lean`](Papers/arxiv_1205_4416/CircleMethodReduction.lean): Formal statements of Conjecture 1.1 and Theorem 1.2, together with complete proofs of the Section 3 reductions (`thm_3_1_of_thm_3_2` and `thm_1_2_of_thm_3_1`).
- [`LocalAnalysis.lean`](Papers/arxiv_1205_4416/LocalAnalysis.lean): Proof of Lemma 5.12 (`lemma_5_12`) by local prime-power completion of the square and CRT lifting.
- [`SpectralTransference.lean`](Papers/arxiv_1205_4416/SpectralTransference.lean): Complete proof of Péter Varjú's finite-group spectral gap transference lemma (`lemma_A_2_transference`, Lemma A.2).
- [`NonVacuity.lean`](Papers/arxiv_1205_4416/NonVacuity.lean): Unconditional joint-hypothesis witnesses instantiating the main theorems.

## Formalization Notes

1. **Scope:** This formalization covers the algebraic, congruence, local-analytic, spectral-transference, and circle-method reduction foundations of `arXiv:1205.4416v2` (Sections 1, 2, 3, Lemma 5.12, and Lemma A.2 of Appendix A) under standard Lean axioms, without axiomatizing any of the paper's own theorems. The full infinite-volume spectral theory on $\Gamma \backslash \mathbb{H}^3$ (Patterson–Sullivan–Lax–Phillips, Kontorovich–Oh mixing, Vinogradov effective bisector counting, and Sections 6–9 major/minor arc estimates) remains open for future extension.
2. **Spin Homomorphism Convention (Eq. 2.9):** The explicit matrix formula (2.9) for $\rho : \mathrm{SL}_2(\mathbb{R}) \to \mathrm{SL}_4(\mathbb{R})$ in the paper satisfies $\rho(g h) = \rho(h) \rho(g)$ (an anti-homomorphism), which is recorded in `spinHom_mul`.
3. **Lemma 5.12 Case 2 (line 3173):** In Lemma 5.12, when $p \mid A$, the conclusion $p \nmid C$ uses both primitivity $\gcd(A, B, C) = 1$ and the hypothesis $p \mid d \mid A C - B^2$ (since $p \mid A$ and $p \mid C$ forces $p \mid B^2$, hence $p \mid B$).
