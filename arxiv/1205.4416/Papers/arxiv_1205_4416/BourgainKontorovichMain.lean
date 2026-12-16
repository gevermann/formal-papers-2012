/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.GaussianCircleMethodMain

/-!
# Capstone Conditional Theorem 1.2 (`MainTheoremStatement v₀`) of Bourgain–Kontorovich

Proves **`MainTheoremStatement v₀`** (Theorem 1.2 of Bourgain–Kontorovich, `arXiv:1205.4416v2`),
the density-1 local-global theorem for integral Apollonian gaskets with power-saving exceptional
set $O(N^{1 - \eta})$, conditional on the Section 4–5 spectral counting and uniform
congruence-coset equidistribution interface `KontorovichOhBisectorCounting` in
`ExternalSpectralInputs.lean`.

In `arXiv:1205.4416v2`, `KontorovichOhBisectorCounting` encapsulates the infinite-volume
hyperbolic counting and uniform congruence equidistribution inputs (`lem:spec0`, `lem:spec1`,
`lem:spec2` / `thm:Vin`), which combine Kontorovich–Oh (2011), Vinogradov (2014),
Lax–Phillips (1982), Bourgain–Gamburd–Sarnak (2011), and Varjú's Appendix A (`th_sg`, formalized
separately for odd moduli in `AppendixASpectralGap.lean` and `ExternalSpectralInputs.lean` from
`BourgainVarjuSpectralGap`).

All Sections 2–3, 5–9 analytic estimates — including the full-modulus singular series lower bound,
the Section 6 parity-split Archimedean lower bound and major-arc $L^1$ estimates, the Section 7
small-modulus minor-arc $L^2$ bound (`thm:IQ0`), the Section 8 intermediate-modulus minor-arc
$L^2$ bound (`thm:IQX`), the Section 9 large-modulus minor-arc $L^2$ bound (`thm:IQM`), and the
coordinate `(0, 1)`-swap assembly — are proved unconditionally in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1205_4416

/-- **Capstone Theorem 1.2 of Bourgain–Kontorovich (`arXiv:1205.4416v2`)**:
proves **`MainTheoremStatement v₀`** (the density-1 local-global theorem for integral Apollonian
gaskets with power-saving exceptional set $O(N^{1 - \eta})$) conditional on
`hKO : KontorovichOhBisectorCounting` (the Section 4–5 hyperbolic-ball counting, uniform
congruence-coset equidistribution, and two-scale sector counting interface corresponding to
`lem:spec0`, `lem:spec1`, and `lem:spec2` / `thm:Vin`).

All Sections 2–3 and 5–9 major-arc, minor-arc, exponential-sum, dispersion, singular-series, and
local-to-global analytic estimates are proved unconditionally in Lean 4. -/
theorem bourgain_kontorovich_thm_1_2 (v₀ : Fin 4 → ℤ)
    (hKO : KontorovichOhBisectorCounting) :
    MainTheoremStatement v₀ :=
  gaussian_circle_method_main_theorem v₀ hKO

end Papers.arxiv_1205_4416
