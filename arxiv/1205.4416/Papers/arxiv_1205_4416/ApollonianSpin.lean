/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1205_4416.DescartesAndApollonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral $\mathrm{SL}_2(\mathbb{Z})$ Spin Embedding, Congruence Cosets & Hyperbolic Lattice Balls

Connects the integer special linear group $\mathrm{SL}_2(\mathbb{Z})$ to:
- its canonical monoid embedding `sl2IntToComplex : SL₂(ℤ) →* SL₂(ℂ)` and injectivity,
- the 4th-row gasket curvature map `sl2Curv v g = xiMatRow3Val (g.1 0 1) (g.1 1 1) v`,
  proving `sl2Curv (γ₀ *ᵥ v₀) g ∈ gasketCurvatures v₀` whenever `2 ∣ g.1 0 1`,
- the explicit `sl2NormSq` curvature bound `|sl2Curv v g| ≤ (10 ∑ |v i|) * sl2NormSq g`,
- the `ZMod q × ZMod q` congruence coset map (`card = q^2`) and modular phase identity
  `sl2Curv v g - n ≡ sl2Phase q v n (sl2Coset q g) [ZMOD q]`, and
- discreteness/finiteness of the hyperbolic lattice ball `sl2IntBall R : Finset SL₂(ℤ)`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-- Canonical group homomorphism `SL₂(ℤ) →* SL₂(ℂ)` induced by `Int.cast : ℤ →+* ℂ`. -/
@[expose] def sl2IntToComplex :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)

theorem sl2IntToComplex_injective : Function.Injective sl2IntToComplex := by
  intro g₁ g₂ h
  ext i j
  have hij : ((g₁.1 i j : ℤ) : ℂ) = ((g₂.1 i j : ℤ) : ℂ) := by
    have := congr_arg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ x.1 i j) h
    simpa [sl2IntToComplex, Matrix.SpecialLinearGroup.map] using this
  exact Int.cast_injective hij

/-- Curvature associated to `g ∈ SL₂(ℤ)` acting on a quadruple `v : Fin 4 → ℤ` via the
4th row of `xiMat`: depends only on the second column `(g.1 0 1, g.1 1 1)`. -/
@[expose] def sl2Curv (v : Fin 4 → ℤ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℤ :=
  xiMatRow3Val (g.1 0 1) (g.1 1 1) v

/-- Congruence coset of `g ∈ SL₂(ℤ)` modulo `q` in `ZMod q × ZMod q` (cardinality `q^2`). -/
@[expose] def sl2Coset (q : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ZMod q × ZMod q :=
  ((g.1 0 1 : ZMod q), (g.1 1 1 : ZMod q))

/-- Modular phase function on `ZMod q × ZMod q` for `sl2Curv v g - n`. -/
@[expose] def sl2Phase (q : ℕ) (v : Fin 4 → ℤ) (n : ℤ) (p : ZMod q × ZMod q) : ℤ :=
  xiMatRow3Val (p.1.val : ℤ) (p.2.val : ℤ) v - n

theorem sl2Coset_card (q : ℕ) [NeZero q] :
    Fintype.card (ZMod q × ZMod q) = q ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

theorem sl2Curv_sub_modEq (q : ℕ) [NeZero q] (v : Fin 4 → ℤ) (n : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2Curv v g - n ≡ sl2Phase q v n (sl2Coset q g) [ZMOD q] := by
  dsimp only [sl2Curv, sl2Phase, sl2Coset]
  have hb : g.1 0 1 ≡ (((g.1 0 1 : ZMod q).val : ℕ) : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have hd : g.1 1 1 ≡ (((g.1 1 1 : ZMod q).val : ℕ) : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  exact (xiMatRow3Val_modEq q hb hd v).sub_right n

theorem sl2_col2_gcd_one (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Int.gcd (g.1 0 1) (g.1 1 1) = 1 := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    exact h
  have hcop : IsCoprime (g.1 0 1) (g.1 1 1) :=
    ⟨-g.1 1 0, g.1 0 0, by linarith⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop

/-- For any `g ∈ SL₂(ℤ)` with even upper-right entry `2 ∣ g.1 0 1` and any
`γ₀ ∈ apollonianMonoid`, `sl2Curv (γ₀ *ᵥ v₀) g` belongs to `gasketCurvatures v₀`. -/
theorem sl2Curv_mem_gasketCurvatures (v₀ : Fin 4 → ℤ)
    {γ₀ : Matrix (Fin 4) (Fin 4) ℤ} (hγ₀ : γ₀ ∈ apollonianMonoid)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (heven : 2 ∣ g.1 0 1) :
    sl2Curv (γ₀ *ᵥ v₀) g ∈ gasketCurvatures v₀ := by
  obtain ⟨x, hx⟩ := heven
  have hcop : Int.gcd (2 * x) (g.1 1 1) = 1 := by
    rw [← hx]
    exact sl2_col2_gcd_one g
  obtain ⟨a, c, _, _, hmem, _⟩ := apollonian_spin_orbit_curvature v₀ hγ₀ x (g.1 1 1) hcop
  have heq : ((xiMat a c x (g.1 1 1) * γ₀) *ᵥ v₀) 3 = sl2Curv (γ₀ *ᵥ v₀) g := by
    dsimp only [sl2Curv]
    rw [← Matrix.mulVec_mulVec, xiMat_mulVec_three_eq, ← hx]
  rwa [← heq]

/-- Curvature upper bound `|sl2Curv v g| ≤ (10 * ∑ i, |v i|) * sl2NormSq (sl2IntToComplex g)`
for any `g ∈ SL₂(ℤ)` with `2 ∣ g.1 0 1`. -/
theorem sl2Curv_abs_le_sl2NormSq (v : Fin 4 → ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (heven : 2 ∣ g.1 0 1) :
    |(sl2Curv v g : ℝ)| ≤ (10 * ∑ i : Fin 4, |(v i : ℝ)|) * sl2NormSq (sl2IntToComplex g) := by
  obtain ⟨x, hx⟩ := heven
  have hdet : g.1 0 0 * g.1 1 1 - 2 * x * g.1 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two, hx] at this
    exact this
  have hcurv := xiMat_curvature_le_sl2NormSq (g.1 0 0) (g.1 1 0) x (g.1 1 1) hdet v
  have heq_val : (xiMat (g.1 0 0) (g.1 1 0) x (g.1 1 1) *ᵥ v) 3 = sl2Curv v g := by
    rw [xiMat_mulVec_three_eq, ← hx]
    rfl
  have heq_g :
      (⟨!![((g.1 0 0 : ℝ) : ℂ), ((2 * x : ℝ) : ℂ);
          ((g.1 1 0 : ℝ) : ℂ), ((g.1 1 1 : ℝ) : ℂ)], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
        exact_mod_cast hdet⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ) = sl2IntToComplex g := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2IntToComplex, Matrix.SpecialLinearGroup.map, hx]
  dsimp only at hcurv
  rwa [heq_val, heq_g] at hcurv

theorem sl2NormSq_sl2IntToComplex (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2NormSq (sl2IntToComplex g) =
      (g.1 0 0 : ℝ) ^ 2 + (g.1 0 1 : ℝ) ^ 2 + (g.1 1 0 : ℝ) ^ 2 + (g.1 1 1 : ℝ) ^ 2 := by
  have hns : ∀ z : ℤ, Complex.normSq ((Int.castRingHom ℂ) z) = (z : ℝ) ^ 2 := by
    intro z
    simp only [eq_intCast]
    rw [← Complex.ofReal_intCast, Complex.normSq_ofReal, sq]
  simp only [sl2NormSq, sl2IntToComplex, Matrix.SpecialLinearGroup.map, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.SpecialLinearGroup.coe_mk, RingHom.mapMatrix_apply, Matrix.map_apply, hns]

/-- **Discreteness of `SL₂(ℤ)` in $\mathbb{H}^3$**:
the set of `g ∈ SL₂(ℤ)` with `h3Dist (h3Act (sl2IntToComplex g) h3Basepoint) h3Basepoint ≤ R`
is finite for every `R : ℝ`. -/
theorem sl2IntBall_finite (R : ℝ) :
    {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
      h3Dist (h3Act (sl2IntToComplex g) h3Basepoint) h3Basepoint ≤ R}.Finite := by
  let B : ℤ := (Nat.ceil (Real.sqrt (2 * Real.exp R)) : ℤ)
  let box : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  have hbox_fin : box.Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine hbox_fin.subset ?_
  rintro M ⟨g, hg, rfl⟩
  intro i _ j _
  have hnorm := sl2NormSq_le_of_h3Dist_basepoint_le (sl2IntToComplex g) hg
  rw [sl2NormSq_sl2IntToComplex] at hnorm
  have hsq : (g.1 i j : ℝ) ^ 2 ≤ 2 * Real.exp R := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (g.1 0 0 : ℝ), sq_nonneg (g.1 0 1 : ℝ),
        sq_nonneg (g.1 1 0 : ℝ), sq_nonneg (g.1 1 1 : ℝ)]
  have habs : |(g.1 i j : ℝ)| ≤ Real.sqrt (2 * Real.exp R) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hB : Real.sqrt (2 * Real.exp R) ≤ (B : ℝ) := by
    exact_mod_cast Nat.le_ceil (Real.sqrt (2 * Real.exp R))
  have hle : |(g.1 i j : ℝ)| ≤ (B : ℝ) := habs.trans hB
  have hpair := abs_le.mp hle
  exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩

/-- Explicit finite set of all `SL₂(ℤ)` lattice points in the hyperbolic ball of radius `R`. -/
@[expose] noncomputable def sl2IntBall (R : ℝ) : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  (sl2IntBall_finite R).toFinset

theorem mem_sl2IntBall (R : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    g ∈ sl2IntBall R ↔ h3Dist (h3Act (sl2IntToComplex g) h3Basepoint) h3Basepoint ≤ R := by
  simp [sl2IntBall]

end Papers.arxiv_1205_4416
