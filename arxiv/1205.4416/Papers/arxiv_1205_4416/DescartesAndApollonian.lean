/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Int.GCD
public import PaperLib.Geometry.Euclidean.DescartesCircle.Basic

/-!
# Preliminaries I: The Descartes Form, Apollonian Group, and Unipotent Subgroups

Formalizes Section 2.1–2.2 of Bourgain–Kontorovich (`arXiv:1205.4416v2`):
- The Descartes quadratic form `descartesForm` (and its connection to
  `EuclideanGeometry.descartesQuadForm`),
- The four Apollonian reflections `S₁, S₂, S₃, S₄`, the Apollonian group `apollonianGroup`,
  and its orientation-preserving index-two subgroup `apollonianSO` (`Γ`),
- Unipotent elements `C₁ = S₄ S₃`, `C₂ = S₂ S₃`, the conjugation matrix `J`,
  and the spin homomorphism `spinHom : SL₂(ℝ) → SL₄(ℝ)`,
- Sarnak's shifted binary quadratic form lemma (`lemma_2_1`).
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-- The Descartes quadratic form $F(a,b,c,d) = 2(a^2+b^2+c^2+d^2) - (a+b+c+d)^2$
over $\mathbb{Z}$. -/
@[expose] def descartesForm (v : Fin 4 → ℤ) : ℤ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

/-- The Descartes quadratic form over $\mathbb{R}$, equal to `2 * descartesQuadForm 2`. -/
@[expose] def descartesFormR (v : Fin 4 → ℝ) : ℝ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

theorem descartesFormR_eq_paperLib (v : Fin 4 → ℝ) :
    descartesFormR v = 2 * EuclideanGeometry.descartesQuadForm 2 v := by
  simp [descartesFormR, EuclideanGeometry.descartesQuadForm, Fin.sum_univ_four]
  ring

/-- First Apollonian reflection $S_1$. -/
@[expose] def S1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 2, 2, 2;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1]

/-- Second Apollonian reflection $S_2$. -/
@[expose] def S2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     2, -1, 2, 2;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Third Apollonian reflection $S_3$. -/
@[expose] def S3 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     2, 2, -1, 2;
     0, 0, 0, 1]

/-- Fourth Apollonian reflection $S_4$. -/
@[expose] def S4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     2, 2, 2, -1]

theorem S1_sq : S1 * S1 = 1 := by decide
theorem S2_sq : S2 * S2 = 1 := by decide
theorem S3_sq : S3 * S3 = 1 := by decide
theorem S4_sq : S4 * S4 = 1 := by decide

theorem S1_det : S1.det = -1 := by decide
theorem S2_det : S2.det = -1 := by decide
theorem S3_det : S3.det = -1 := by decide
theorem S4_det : S4.det = -1 := by decide

private lemma mulVec_S1 (v : Fin 4 → ℤ) :
    (S1 *ᵥ v) 0 = -v 0 + 2 * (v 1 + v 2 + v 3) ∧
    (S1 *ᵥ v) 1 = v 1 ∧ (S1 *ᵥ v) 2 = v 2 ∧ (S1 *ᵥ v) 3 = v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma mulVec_S2 (v : Fin 4 → ℤ) :
    (S2 *ᵥ v) 0 = v 0 ∧
    (S2 *ᵥ v) 1 = -v 1 + 2 * (v 0 + v 2 + v 3) ∧
    (S2 *ᵥ v) 2 = v 2 ∧ (S2 *ᵥ v) 3 = v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma mulVec_S3 (v : Fin 4 → ℤ) :
    (S3 *ᵥ v) 0 = v 0 ∧ (S3 *ᵥ v) 1 = v 1 ∧
    (S3 *ᵥ v) 2 = -v 2 + 2 * (v 0 + v 1 + v 3) ∧
    (S3 *ᵥ v) 3 = v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma mulVec_S4 (v : Fin 4 → ℤ) :
    (S4 *ᵥ v) 0 = v 0 ∧ (S4 *ᵥ v) 1 = v 1 ∧ (S4 *ᵥ v) 2 = v 2 ∧
    (S4 *ᵥ v) 3 = -v 3 + 2 * (v 0 + v 1 + v 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem S1_preserves_descartesForm (v : Fin 4 → ℤ) :
    descartesForm (S1 *ᵥ v) = descartesForm v := by
  rcases mulVec_S1 v with ⟨h0, h1, h2, h3⟩
  simp only [descartesForm, h0, h1, h2, h3]; ring

theorem S2_preserves_descartesForm (v : Fin 4 → ℤ) :
    descartesForm (S2 *ᵥ v) = descartesForm v := by
  rcases mulVec_S2 v with ⟨h0, h1, h2, h3⟩
  simp only [descartesForm, h0, h1, h2, h3]; ring

theorem S3_preserves_descartesForm (v : Fin 4 → ℤ) :
    descartesForm (S3 *ᵥ v) = descartesForm v := by
  rcases mulVec_S3 v with ⟨h0, h1, h2, h3⟩
  simp only [descartesForm, h0, h1, h2, h3]; ring

theorem S4_preserves_descartesForm (v : Fin 4 → ℤ) :
    descartesForm (S4 *ᵥ v) = descartesForm v := by
  rcases mulVec_S4 v with ⟨h0, h1, h2, h3⟩
  simp only [descartesForm, h0, h1, h2, h3]; ring

/-- Predicate that an integer $4\times 4$ matrix belongs to $\mathrm{O}_F(\mathbb{Z})$:
it is invertible over $\mathbb{Z}$ and preserves `descartesForm`. -/
@[expose] def PreservesDescartes (M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  (M.det = 1 ∨ M.det = -1) ∧ ∀ v : Fin 4 → ℤ, descartesForm (M *ᵥ v) = descartesForm v

/-- The $4\times 4$ integer matrices preserving `descartesForm` as a `Submonoid` of
`Matrix (Fin 4) (Fin 4) ℤ`. -/
@[expose] def apollonianMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℤ) :=
  Submonoid.closure {S1, S2, S3, S4}

/-- The orientation-preserving Apollonian subgroup
$\Gamma = \langle S_1 S_2, S_2 S_3, S_3 S_4 \rangle$. -/
@[expose] def apollonianSOMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℤ) :=
  Submonoid.closure {S1 * S2, S2 * S3, S3 * S4, S2 * S1, S3 * S2, S4 * S3}

theorem apollonianSOMonoid_le_apollonianMonoid :
    apollonianSOMonoid ≤ apollonianMonoid := by
  rw [apollonianSOMonoid, Submonoid.closure_le]
  intro M hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))

theorem apollonianMonoid_preserves {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : M ∈ apollonianMonoid) : PreservesDescartes M := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr S1_det, S1_preserves_descartesForm⟩
    · exact ⟨Or.inr S2_det, S2_preserves_descartesForm⟩
    · exact ⟨Or.inr S3_det, S3_preserves_descartesForm⟩
    · exact ⟨Or.inr S4_det, S4_preserves_descartesForm⟩
  | one =>
    exact ⟨Or.inl Matrix.det_one, fun v ↦ by simp⟩
  | mul x y _ _ ihx ihy =>
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.det_mul]
      rcases ihx.left with hx | hx <;> rcases ihy.left with hy | hy <;> simp [hx, hy]
    · rw [← Matrix.mulVec_mulVec, ihx.right, ihy.right]

theorem apollonianSOMonoid_det_one {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : M ∈ apollonianSOMonoid) : M.det = 1 := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Matrix.det_mul, S1_det, S2_det, S3_det, S4_det]
  | one => exact Matrix.det_one
  | mul x y _ _ ihx ihy => rw [Matrix.det_mul, ihx, ihy, mul_one]

/-- The set of curvatures $\mathcal{B}_{\mathcal{G}}$ of a gasket with root quadruple $v_0$. -/
@[expose] def gasketCurvatures (v₀ : Fin 4 → ℤ) : Set ℤ :=
  { b : ℤ | ∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ v₀) i = b }

/-- Unipotent element $C_1 := S_4 S_3 \in \Gamma$. -/
@[expose] def C1 : Matrix (Fin 4) (Fin 4) ℤ := S4 * S3

/-- Unipotent element $C_2 := S_2 S_3 \in \Gamma$. -/
@[expose] def C2 : Matrix (Fin 4) (Fin 4) ℤ := S2 * S3

theorem C1_mem_apollonianSO : C1 ∈ apollonianSOMonoid :=
  Submonoid.subset_closure (by simp [C1])

theorem C2_mem_apollonianSO : C2 ∈ apollonianSOMonoid :=
  Submonoid.subset_closure (by simp [C2])

/-- Conjugation matrix $J$ over $\mathbb{R}$ diagonalizing the unipotent action. -/
@[expose] def JMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 1, 0,  0, 0;
     -1, 1,  0, 0;
     -1, 1, -2, 1;
     -1, 0,  0, 1]

/-- Inverse of `JMat` over $\mathbb{R}$. -/
@[expose] noncomputable def JMatInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![  1,   0,    0,   0;
       1,   1,    0,   0;
     1/2, 1/2, -1/2, 1/2;
       1,   0,    0,   1]

theorem JMat_mul_inv : JMat * JMatInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, JMatInv, Matrix.mul_apply, Fin.sum_univ_four]; norm_num

theorem JMatInv_mul : JMatInv * JMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, JMatInv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The spin homomorphism $\rho : \mathrm{SL}_2(\mathbb{R}) \to \mathrm{SL}_4(\mathbb{R})$
from (2.9) of Bourgain–Kontorovich. -/
@[expose] def spinHom (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, g 0 0 ^ 2, 2 * g 0 0 * g 1 0, g 1 0 ^ 2;
     0, g 0 0 * g 0 1, g 0 0 * g 1 1 + g 0 1 * g 1 0, g 1 0 * g 1 1;
     0, g 0 1 ^ 2, 2 * g 0 1 * g 1 1, g 1 1 ^ 2]

/-- Generator $T_1 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ of $\Gamma(2)$. -/
@[expose] def T1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]

/-- Generator $T_2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$ of $\Gamma(2)$. -/
@[expose] def T2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 2, 1]

theorem spinHom_T1 :
    JMat * spinHom T1 * JMatInv = C1.map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, spinHom, T1, JMatInv, C1, S4, S3, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

theorem spinHom_T2 :
    JMat * spinHom T2 * JMatInv = C2.map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, spinHom, T2, JMatInv, C2, S2, S3, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

theorem spinHom_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) :
    spinHom (g * h) = spinHom h * spinHom g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinHom, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

/-- Explicit integer matrix $\xi_{x,y}$ from (2.11) corresponding to a matrix
$\begin{pmatrix} * & 2x \\ * & y \end{pmatrix} \in \Gamma(2)$ with $\gcd(2x, y) = 1$,
having fourth row $(4x^2+2xy+y^2-1,\; 4x^2+2xy,\; -2xy,\; 2xy+y^2)$. -/
@[expose] def xiMat (a c x y : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     a^2 + a*c + c^2 - 1, a^2 + a*c, -a*c, a*c + c^2;
     a^2 + a*c + c^2 - 4*a*x - a*y - 2*c*x - 2*c*y + 4*x^2 + 2*x*y + y^2 - 1,
       a^2 + a*c - 4*a*x - a*y - 2*c*x + 4*x^2 + 2*x*y,
       -a*c + a*y + 2*c*x - 2*x*y,
       a*c + c^2 - a*y - 2*c*x - 2*c*y + 2*x*y + y^2;
     4*x^2 + 2*x*y + y^2 - 1, 4*x^2 + 2*x*y, -2*x*y, 2*x*y + y^2]

theorem xiMat_eq_conj_spin (a c x y : ℤ) :
    (xiMat a c x y).map (Int.cast : ℤ → ℝ) =
      JMat * spinHom !![(a : ℝ), (2 * x : ℝ); (c : ℝ), (y : ℝ)] * JMatInv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xiMat, JMat, spinHom, JMatInv, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma descartesFormR_JMat_mulVec (w : Fin 4 → ℝ) :
    descartesFormR (JMat *ᵥ w) = 4 * (w 0 ^ 2 + w 2 ^ 2 - w 1 * w 3) := by
  simp [descartesFormR, JMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma spinHom_preserves_cone (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det = 1)
    (w : Fin 4 → ℝ) :
    ((spinHom g *ᵥ w) 0) ^ 2 + ((spinHom g *ᵥ w) 2) ^ 2 -
        (spinHom g *ᵥ w) 1 * (spinHom g *ᵥ w) 3 =
      w 0 ^ 2 + w 2 ^ 2 - w 1 * w 3 := by
  have hg' : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hg
  simp only [spinHom, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.of_apply]
  calc (1 * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3) ^ 2 +
        (0 * w 0 + g 0 0 * g 0 1 * w 1 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * w 2 +
          g 1 0 * g 1 1 * w 3) ^ 2 -
        (0 * w 0 + g 0 0 ^ 2 * w 1 + 2 * g 0 0 * g 1 0 * w 2 + g 1 0 ^ 2 * w 3) *
        (0 * w 0 + g 0 1 ^ 2 * w 1 + 2 * g 0 1 * g 1 1 * w 2 + g 1 1 ^ 2 * w 3)
      = w 0 ^ 2 + (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * (w 2 ^ 2 - w 1 * w 3) := by ring
    _ = w 0 ^ 2 + w 2 ^ 2 - w 1 * w 3 := by rw [hg', one_pow, one_mul]; ring

theorem xiMat_preserves_descartesForm (a c x y : ℤ) (hdet : a * y - 2 * x * c = 1)
    (v : Fin 4 → ℤ) :
    descartesForm (xiMat a c x y *ᵥ v) = descartesForm v := by
  have hreal : descartesFormR (((xiMat a c x y).map (Int.cast : ℤ → ℝ)) *ᵥ
      (fun i ↦ (v i : ℝ))) = descartesFormR (fun i ↦ (v i : ℝ)) := by
    rw [xiMat_eq_conj_spin]
    let g : Matrix (Fin 2) (Fin 2) ℝ := !![(a : ℝ), (2 * x : ℝ); (c : ℝ), (y : ℝ)]
    have hg : g.det = 1 := by
      simp only [g, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact_mod_cast hdet
    have hmul : (JMat * spinHom g * JMatInv) *ᵥ (fun i ↦ (v i : ℝ)) =
        JMat *ᵥ (spinHom g *ᵥ (JMatInv *ᵥ (fun i ↦ (v i : ℝ)))) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hJJ : JMat *ᵥ (JMatInv *ᵥ fun i ↦ (v i : ℝ)) = fun i ↦ (v i : ℝ) := by
      rw [Matrix.mulVec_mulVec, JMat_mul_inv, Matrix.one_mulVec]
    rw [hmul, descartesFormR_JMat_mulVec, spinHom_preserves_cone g hg,
      ← descartesFormR_JMat_mulVec, hJJ]
  have hcast : ((descartesForm (xiMat a c x y *ᵥ v) : ℤ) : ℝ) = ((descartesForm v : ℤ) : ℝ) := by
    simpa [descartesForm, descartesFormR, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hreal
  exact_mod_cast hcast

/-- The vector $w_{x,y} = \xi_{x,y}^t e_4 = (4x^2+2xy+y^2-1,\; 4x^2+2xy,\; -2xy,\; 2xy+y^2)^t$. -/
@[expose] def wVec (x y : ℤ) : Fin 4 → ℤ :=
  ![4 * x ^ 2 + 2 * x * y + y ^ 2 - 1, 4 * x ^ 2 + 2 * x * y, -2 * x * y, 2 * x * y + y ^ 2]

/-- Coefficients $(A_v, B_v, C_v)$ of the binary quadratic form associated to a quadruple
$v = (a, b, c, d)^t$ in Lemma 2.1. -/
@[expose] def quadFormCoeffA (v : Fin 4 → ℤ) : ℤ := v 0 + v 1

/-- Linear coefficient $B_v = (v_0 + v_1 - v_2 + v_3)/2$ of the binary quadratic form
associated to $v$ in Lemma 2.1. -/
@[expose] def quadFormCoeffB (v : Fin 4 → ℤ) : ℤ := (v 0 + v 1 - v 2 + v 3) / 2

/-- Constant-quadrant coefficient $C_v = v_0 + v_3$ of the binary quadratic form
associated to $v$ in Lemma 2.1. -/
@[expose] def quadFormCoeffC (v : Fin 4 → ℤ) : ℤ := v 0 + v 3

/-- Parity integrality: if $F(v) = 0$, then $v_0 + v_1 - v_2 + v_3$ is even, so
`quadFormCoeffB v` is exact (without integer division truncation). -/
theorem two_dvd_of_descartesForm_eq_zero {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    2 ∣ (v 0 + v 1 - v 2 + v 3) := by
  have hsq : (v 0 + v 1 + v 2 + v 3) ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    simp only [descartesForm] at hv; omega
  have hmod := Int.emod_two_eq_zero_or_one (v 0 + v 1 + v 2 + v 3)
  have hdvd : 2 ∣ (v 0 + v 1 + v 2 + v 3) := by
    rcases hmod with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have : ((v 0 + v 1 + v 2 + v 3) ^ 2) % 2 = 1 := by
        rw [sq, Int.mul_emod, h1]; norm_num
      omega
  have heq : v 0 + v 1 - v 2 + v 3 = (v 0 + v 1 + v 2 + v 3) - 2 * v 2 := by ring
  rw [heq]
  exact dvd_sub hdvd ⟨v 2, by ring⟩

/-- **Lemma 2.1 (Sarnak / Bourgain–Kontorovich)**:
For any quadruple $v$ with $F(v) = 0$ and any $a, c, x, y \in \mathbb{Z}$,
the fourth coordinate of $\xi_{x,y} v$ equals $\langle w_{x,y}, v \rangle
= 4 A_v x^2 + 4 B_v x y + C_v y^2 - v_0$. -/
theorem lemma_2_1 (a c x y : ℤ) {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    (xiMat a c x y *ᵥ v) 3 = dotProduct (wVec x y) v ∧
    dotProduct (wVec x y) v =
      4 * quadFormCoeffA v * x ^ 2 + 4 * quadFormCoeffB v * x * y +
        quadFormCoeffC v * y ^ 2 - v 0 := by
  have h2 : 2 * quadFormCoeffB v = v 0 + v 1 - v 2 + v 3 :=
    Int.mul_ediv_cancel' (two_dvd_of_descartesForm_eq_zero hv)
  refine ⟨?_, ?_⟩
  · simp [xiMat, wVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp only [wVec, dotProduct, Fin.sum_univ_four, quadFormCoeffA, quadFormCoeffC]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have h4B : 4 * quadFormCoeffB v = 2 * (v 0 + v 1 - v 2 + v 3) := by linarith
    calc (4 * x ^ 2 + 2 * x * y + y ^ 2 - 1) * v 0 + (4 * x ^ 2 + 2 * x * y) * v 1 +
          -2 * x * y * v 2 + (2 * x * y + y ^ 2) * v 3
        = 4 * (v 0 + v 1) * x ^ 2 + 2 * (v 0 + v 1 - v 2 + v 3) * x * y +
            (v 0 + v 3) * y ^ 2 - v 0 := by ring
      _ = 4 * (v 0 + v 1) * x ^ 2 + 4 * quadFormCoeffB v * x * y +
            (v 0 + v 3) * y ^ 2 - v 0 := by rw [h4B]

/-- Root quadruple $v_0 = (-11, 21, 24, 28)^t$ of the gasket in Figure 1. -/
@[expose] def rootQuadrupleFig1 : Fin 4 → ℤ := ![-11, 21, 24, 28]

theorem rootQuadrupleFig1_descartes : descartesForm rootQuadrupleFig1 = 0 := by decide

theorem rootQuadrupleFig1_primitive :
    Int.gcd (rootQuadrupleFig1 0) (Int.gcd (rootQuadrupleFig1 1)
      (Int.gcd (rootQuadrupleFig1 2) (rootQuadrupleFig1 3))) = 1 := by
  decide

end Papers.arxiv_1205_4416
