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
set $O(N^{1 - \eta})$, conditional on three mathematically true, genuinely required spectral
interfaces:
1. `BourgainVarjuSpectralGap`: Selberg (1965) + Brooks (1986/2007), or Bourgain–Varjú (2012,
   Invent. Math. 188) uniform subgroup spectral gaps on $\Gamma_1 / \Gamma_1(q)$ and
   $\Gamma_2 / \Gamma_2(q)$, wired through our proved all-modulus Appendix A
   (`AppendixAAllModuli.th_sg_l2_gap_all`) to discharge `HasUniformCombinatorialSpectralGap`,
2. `BgsKontorovichOhMixing`: Bourgain–Gamburd–Sarnak (2011, Acta Math. 207, Thms 1.2 & 2.1) +
   Kontorovich–Oh (2011, JAMS 24, Prop. 5.3) + Lax–Phillips (1982, JFA 46) + the Section 5.1
   smoothing/automorphization bridge (citing `[BKS10, §4]`), wired through our proved Section 5.1
   $\eta$-optimization (`Section51Equidistribution.lem_spec0_spec1_of_mixing`), and
3. `VinogradovBisectorCounting`: Vinogradov (2014, IMRN 2014, Thm. 2.2) level-1 single-ball
   counting and its $\mathrm{SO}_F$-projected uniform non-cusp sector-counting corollary, wired
   through our proved Section 5.1 two-scale fibering
   (`Section51Equidistribution.lem_spec2_of_vinogradov`).

All Sections 2–3, 5.2–9, and Varjú's Appendix A (for **all** moduli $q \ge 1$, odd and even) are
proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_1205_4416

/-- **Capstone Theorem 1.2 of Bourgain–Kontorovich (`arXiv:1205.4416v2`)**:
proves **`MainTheoremStatement v₀`** (the density-1 local-global theorem for integral Apollonian
gaskets with power-saving exceptional set $O(N^{1 - \eta})$) conditional on the three spectral
interfaces `hBV`, `hMix`, and `hVin` — each genuinely required (in particular, `hBV` is fed
through our proved all-modulus Appendix A `th_sg_l2_gap_all` to supply
`HasUniformCombinatorialSpectralGap` to `hMix`). -/
theorem bourgain_kontorovich_thm_1_2 (v₀ : Fin 4 → ℤ)
    (hBV : BourgainVarjuSpectralGap)
    (hMix : BgsKontorovichOhMixing)
    (hVin : VinogradovBisectorCounting) :
    MainTheoremStatement v₀ :=
  gaussian_circle_method_main_theorem v₀
    (kontorovichOhBisectorCountingOfExternal hBV hMix hVin)

end Papers.arxiv_1205_4416
