/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.GaussianCircleMethodMain
public import Papers.arxiv_1205_4416.Section51Equidistribution

/-!
# Capstone Conditional Theorem 1.2 (`MainTheoremStatement v₀`) of Bourgain–Kontorovich

Proves **`MainTheoremStatement v₀`** (Theorem 1.2 of Bourgain–Kontorovich, `arXiv:1205.4416v2`),
the density-1 local-global theorem for integral Apollonian gaskets with power-saving exceptional
set $O(N^{1 - \eta})$, conditional **only** on the four cited external peer-reviewed journal
theorems:
1. `BourgainVarjuSpectralGap`: Selberg (1965) + Brooks (1986/2007), or Bourgain–Varjú (2012,
   Invent. Math. 188) uniform subgroup spectral gaps on $\Gamma_1 / \Gamma_1(q)$ and
   $\Gamma_2 / \Gamma_2(q)$, wired through our proved all-modulus Appendix A
   (`AppendixAAllModuli.th_sg_l2_gap_all`),
2. `BgsGeometricSpectralGap`: Bourgain–Gamburd–Sarnak (2011, Acta Math. 207, Thms 1.2 & 2.1)
   combinatorial-to-geometric spectral gap (`thm:specGap`),
3. `KontorovichOhEffectiveMixing`: Kontorovich–Oh (2011, JAMS 24, Prop. 5.3) + Lax–Phillips (1982,
   JFA 46) smoothed mixing, wired through our proved Section 5.1 $\eta$-optimization
   (`Section51Equidistribution.lem_spec0_spec1_of_mixing`), and
4. `VinogradovBisectorCounting`: Vinogradov (2014, IMRN 2014, Thm. 2.2) level-1 single-ball
   bisector counting (`thm:Vin`), wired through our proved Section 5.1 two-scale fibering
   (`Section51Equidistribution.lem_spec2_of_vinogradov`).

Every paper-internal argument of Sections 2–3, 5–9, and Appendix A (for **all** moduli $q \ge 1$)
is proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_1205_4416

/-- **Capstone Theorem 1.2 of Bourgain–Kontorovich (`arXiv:1205.4416v2`)**:
proves **`MainTheoremStatement v₀`** (the density-1 local-global theorem for integral Apollonian
gaskets with power-saving exceptional set $O(N^{1 - \eta})$) conditional **only** on the four
cited external peer-reviewed journal theorems (`hBV`, `hBGS`, `hKO`, `hVin`).

All paper-internal proofs — Varjú's Appendix A (`th_sg` for all $q \ge 1$), Section 5.1
(`lem:spec0`, `lem:spec1`, `lem:spec2`), the full-modulus singular series, Sections 5.2–5.3
exponential sums and local analysis, and Sections 6–9 major-arc and three-regime minor-arc
circle-method estimates — are proved unconditionally in Lean 4. -/
theorem bourgain_kontorovich_thm_1_2 (v₀ : Fin 4 → ℤ)
    (hBV : BourgainVarjuSpectralGap)
    (hBGS : BgsGeometricSpectralGap)
    (hKO : KontorovichOhEffectiveMixing)
    (hVin : VinogradovBisectorCounting) :
    MainTheoremStatement v₀ :=
  gaussian_circle_method_main_theorem v₀
    (kontorovichOhBisectorCountingOfExternal hBV hBGS hKO hVin)

end Papers.arxiv_1205_4416
