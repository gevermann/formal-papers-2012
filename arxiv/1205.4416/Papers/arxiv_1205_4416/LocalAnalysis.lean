/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local Analysis: Binary Quadratic Form Congruences (Section 5.2)

Formalizes **Lemma 5.12** (`lem:kEllD`) of Bourgain–Kontorovich (`arXiv:1205.4416v2`):
given a primitive binary quadratic form $A m^2 + 2 B m n + C n^2$ with $\gcd(A, B, C) = 1$
and $d \mid A C - B^2$, there exist integers $k, \ell$ with $\gcd(k, \ell, d) = 1$ such that
$d \mid A m^2 + 2 B m n + C n^2$ implies $d \mid (m k + n \ell)^2$.
-/

public section

namespace Papers.arxiv_1205_4416

private lemma crt_pair {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (a₁ a₂ : ℤ) :
    ∃ a : ℤ, (q₁ : ℤ) ∣ a - a₁ ∧ (q₂ : ℤ) ∣ a - a₂ := by
  have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ := by
    have h := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop] at h
    exact mod_cast h
  refine ⟨a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂), ?_, ?_⟩
  · refine ⟨(a₂ - a₁) * Nat.gcdA q₁ q₂, ?_⟩
    calc a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) - a₁
        = a₁ * (((q₂ : ℤ) * Nat.gcdB q₁ q₂) - 1) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) := by ring
      _ = a₁ * (-((q₁ : ℤ) * Nat.gcdA q₁ q₂)) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) := by
          rw [show (q₂ : ℤ) * Nat.gcdB q₁ q₂ - 1 = -((q₁ : ℤ) * Nat.gcdA q₁ q₂) by linarith]
      _ = (q₁ : ℤ) * ((a₂ - a₁) * Nat.gcdA q₁ q₂) := by ring
  · refine ⟨(a₁ - a₂) * Nat.gcdB q₁ q₂, ?_⟩
    calc a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) - a₂
        = a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * (((q₁ : ℤ) * Nat.gcdA q₁ q₂) - 1) := by ring
      _ = a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * (-((q₂ : ℤ) * Nat.gcdB q₁ q₂)) := by
          rw [show (q₁ : ℤ) * Nat.gcdA q₁ q₂ - 1 = -((q₂ : ℤ) * Nat.gcdB q₁ q₂) by linarith]
      _ = (q₂ : ℤ) * ((a₁ - a₂) * Nat.gcdB q₁ q₂) := by ring

private lemma lemma_5_12_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (A B C : ℤ) (hprim : Int.gcd A (Int.gcd B C) = 1) (hd : (p ^ e : ℤ) ∣ A * C - B ^ 2) :
    ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ (p ^ e)) = 1 ∧
      ∀ m n : ℤ, (p ^ e : ℤ) ∣ A * m ^ 2 + 2 * B * m * n + C * n ^ 2 →
        (p ^ e : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  have hpZ : (p : ℤ) ∣ (p ^ e : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
  by_cases hpA : (p : ℤ) ∣ A
  · have hpC : ¬ (p : ℤ) ∣ C := by
      intro hpC
      have hpB2 : (p : ℤ) ∣ B ^ 2 := by
        have h1 : (p : ℤ) ∣ A * C - B ^ 2 := dvd_trans hpZ hd
        have h2 : (p : ℤ) ∣ A * C := dvd_mul_of_dvd_left hpA C
        exact (dvd_sub_right h2).mp h1
      have hpB : (p : ℤ) ∣ B := by
        have hpB_nat : p ∣ B.natAbs ^ 2 := by
          rw [← Int.natAbs_pow]
          exact Int.ofNat_dvd_left.mp hpB2
        exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow hpB_nat)
      have hdvd_gcd : p ∣ Int.gcd A (Int.gcd B C) := by
        refine Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpA)
          (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpB) (Int.ofNat_dvd_left.mp hpC))
      rw [hprim] at hdvd_gcd
      exact hp.not_dvd_one hdvd_gcd
    have hcop : Nat.Coprime C.natAbs (p ^ e) := by
      refine Nat.Coprime.pow_right e ?_
      exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hpC (Int.ofNat_dvd_left.mpr h)).symm
    have hinv : ∃ cInv : ℤ, (p ^ e : ℤ) ∣ C * cInv - 1 := by
      have hbez := Nat.gcd_eq_gcd_ab C.natAbs (p ^ e)
      rw [hcop] at hbez
      refine ⟨if 0 ≤ C then Nat.gcdA C.natAbs (p ^ e) else -Nat.gcdA C.natAbs (p ^ e), ?_⟩
      refine ⟨-Nat.gcdB C.natAbs (p ^ e), ?_⟩
      rcases le_or_gt 0 C with hC | hC
      · simp only [hC, ↓reduceIte]
        have hC' : (C.natAbs : ℤ) = C := Int.natAbs_of_nonneg hC
        rw [hC'] at hbez; push_cast at hbez; linarith
      · have hnot : ¬ 0 ≤ C := not_le.mpr hC
        simp only [hnot, ↓reduceIte]
        have hC' : (C.natAbs : ℤ) = -C := Int.ofNat_natAbs_of_nonpos hC.le
        rw [hC'] at hbez; push_cast at hbez; linarith
    rcases hinv with ⟨cInv, hcInv⟩
    refine ⟨cInv * B, 1, by simp, fun m n hdiv ↦ ?_⟩
    have hmul : (p ^ e : ℤ) ∣ cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) :=
      dvd_mul_of_dvd_right hdiv cInv
    have hAC : (p ^ e : ℤ) ∣ C * cInv * A - A := by
      have : C * cInv * A - A = (C * cInv - 1) * A := by ring
      rw [this]; exact dvd_mul_of_dvd_left hcInv A
    have hB2 : (p ^ e : ℤ) ∣ (cInv * B) ^ 2 - cInv * A := by
      have : (cInv * B) ^ 2 - cInv * A =
          cInv ^ 2 * (B ^ 2 - A * C) + cInv * (C * cInv * A - A) := by ring
      rw [this]
      refine dvd_add (dvd_mul_of_dvd_right (by
        have h' : B ^ 2 - A * C = -(A * C - B ^ 2) := by ring
        rw [h']; exact dvd_neg.mpr hd) _) (dvd_mul_of_dvd_right hAC _)
    have hdiff : (p ^ e : ℤ) ∣ (m * (cInv * B) + n * 1) ^ 2 -
        cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) := by
      have : (m * (cInv * B) + n * 1) ^ 2 -
          cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) =
          m ^ 2 * ((cInv * B) ^ 2 - cInv * A) - n ^ 2 * (C * cInv - 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hB2 _) (dvd_mul_of_dvd_right hcInv _)
    exact (dvd_sub_left hmul).mp hdiff
  · have hcop : Nat.Coprime A.natAbs (p ^ e) := by
      refine Nat.Coprime.pow_right e ?_
      exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hpA (Int.ofNat_dvd_left.mpr h)).symm
    have hinv : ∃ aInv : ℤ, (p ^ e : ℤ) ∣ A * aInv - 1 := by
      have hbez := Nat.gcd_eq_gcd_ab A.natAbs (p ^ e)
      rw [hcop] at hbez
      refine ⟨if 0 ≤ A then Nat.gcdA A.natAbs (p ^ e) else -Nat.gcdA A.natAbs (p ^ e), ?_⟩
      refine ⟨-Nat.gcdB A.natAbs (p ^ e), ?_⟩
      rcases le_or_gt 0 A with hA | hA
      · simp only [hA, ↓reduceIte]
        have hA' : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hA
        rw [hA'] at hbez; push_cast at hbez; linarith
      · have hnot : ¬ 0 ≤ A := not_le.mpr hA
        simp only [hnot, ↓reduceIte]
        have hA' : (A.natAbs : ℤ) = -A := Int.ofNat_natAbs_of_nonpos hA.le
        rw [hA'] at hbez; push_cast at hbez; linarith
    rcases hinv with ⟨aInv, haInv⟩
    refine ⟨1, aInv * B, by simp, fun m n hdiv ↦ ?_⟩
    have hmul : (p ^ e : ℤ) ∣ aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) :=
      dvd_mul_of_dvd_right hdiv aInv
    have hAC : (p ^ e : ℤ) ∣ A * aInv * C - C := by
      have : A * aInv * C - C = (A * aInv - 1) * C := by ring
      rw [this]; exact dvd_mul_of_dvd_left haInv C
    have hB2 : (p ^ e : ℤ) ∣ (aInv * B) ^ 2 - aInv * C := by
      have : (aInv * B) ^ 2 - aInv * C =
          aInv ^ 2 * (B ^ 2 - A * C) + aInv * (A * aInv * C - C) := by ring
      rw [this]
      refine dvd_add (dvd_mul_of_dvd_right (by
        have h' : B ^ 2 - A * C = -(A * C - B ^ 2) := by ring
        rw [h']; exact dvd_neg.mpr hd) _) (dvd_mul_of_dvd_right hAC _)
    have hdiff : (p ^ e : ℤ) ∣ (m * 1 + n * (aInv * B)) ^ 2 -
        aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) := by
      have : (m * 1 + n * (aInv * B)) ^ 2 -
          aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) =
          n ^ 2 * ((aInv * B) ^ 2 - aInv * C) - m ^ 2 * (A * aInv - 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hB2 _) (dvd_mul_of_dvd_right haInv _)
    exact (dvd_sub_left hmul).mp hdiff

private lemma coprime_three_mul {a b : ℤ} {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (h1 : Int.gcd a (Int.gcd b q₁) = 1) (h2 : Int.gcd a (Int.gcd b q₂) = 1) :
    Int.gcd a (Int.gcd b (q₁ * q₂)) = 1 := by
  by_contra hne
  let g := Int.gcd a (Int.gcd b (q₁ * q₂))
  have hq_pos : 0 < ((q₁ : ℤ) * (q₂ : ℤ)).natAbs := by
    simp only [Int.natAbs_pos, ne_eq, mul_eq_zero, Int.natCast_eq_zero, not_or]
    exact ⟨by omega, by omega⟩
  have hg_pos : 0 < g :=
    Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hq_pos)
  have hg_gt : 1 < g := Nat.lt_of_le_of_ne hg_pos (Ne.symm hne)
  let p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg_gt.ne'
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpa : (p : ℤ) ∣ a := Int.ofNat_dvd_left.mpr (dvd_trans hpg (Nat.gcd_dvd_left _ _))
  have hpbq : p ∣ Int.gcd b (q₁ * q₂) := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpb : (p : ℤ) ∣ b := Int.ofNat_dvd_left.mpr (dvd_trans hpbq (Nat.gcd_dvd_left _ _))
  have hpq : p ∣ q₁ * q₂ := dvd_trans hpbq (Nat.gcd_dvd_right _ _)
  rcases hp.dvd_mul.mp hpq with hp1 | hp2
  · have hpd : p ∣ Int.gcd a (Int.gcd b q₁) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpa) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpb) hp1)
    rw [h1] at hpd
    exact hp.not_dvd_one hpd
  · have hpd : p ∣ Int.gcd a (Int.gcd b q₂) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpa) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpb) hp2)
    rw [h2] at hpd
    exact hp.not_dvd_one hpd

/-- **Lemma 5.12** (`lem:kEllD` of Bourgain–Kontorovich):
Fix $(A, B, C) = 1$ and $d \ge 1$ with $d \mid A C - B^2$. Then there exist integers
$k, \ell$ with $\gcd(k, \ell, d) = 1$ such that whenever $d \mid A m^2 + 2 B m n + C n^2$,
we have $d \mid (m k + n \ell)^2$. -/
theorem lemma_5_12 (A B C : ℤ) (d : ℕ) (hd_pos : 1 ≤ d)
    (hprim : Int.gcd A (Int.gcd B C) = 1) (hd : (d : ℤ) ∣ A * C - B ^ 2) :
    ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ d) = 1 ∧
      ∀ m n : ℤ, (d : ℤ) ∣ A * m ^ 2 + 2 * B * m * n + C * n ^ 2 →
        (d : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨1, 0, by simp, fun m n _ ↦ one_dvd _⟩
    · have hd_gt : 1 < d := Nat.lt_of_le_of_ne hd_pos (Ne.symm hd1)
      let p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      let e := d.factorization p
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
      let q₁ := p ^ e
      let q₂ := d / q₁
      have hq₁_dvd : q₁ ∣ d := Nat.ordProj_dvd d p
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow _ _ hp.pos
      have hd_eq : q₁ * q₂ = d := Nat.mul_div_cancel' hq₁_dvd
      have hq₂_pos : 1 ≤ q₂ :=
        Nat.one_le_iff_ne_zero.mpr (by intro h0; rw [h0, mul_zero] at hd_eq; omega)
      have hcop : Nat.Coprime q₁ q₂ := by
        refine Nat.Coprime.pow_left e ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
      have hq₂_lt : q₂ < d := by
        have h1 : 1 < q₁ := Nat.one_lt_pow (by omega) hp.one_lt
        calc q₂ = 1 * q₂ := (one_mul _).symm
          _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_right h1 hq₂_pos
          _ = d := hd_eq
      have hd1' : (q₁ : ℤ) ∣ A * C - B ^ 2 :=
        dvd_trans (Int.ofNat_dvd.mpr hq₁_dvd) hd
      have hd2' : (q₂ : ℤ) ∣ A * C - B ^ 2 :=
        dvd_trans (Int.ofNat_dvd.mpr ⟨q₁, by rw [mul_comm, hd_eq]⟩) hd
      rcases lemma_5_12_prime_pow hp he_pos A B C hprim hd1' with ⟨k₁, ℓ₁, hgcd1, hk1⟩
      rcases ih q₂ hq₂_lt hq₂_pos hd2' with ⟨k₂, ℓ₂, hgcd2, hk2⟩
      rcases crt_pair hcop k₁ k₂ with ⟨k, hk_q₁, hk_q₂⟩
      rcases crt_pair hcop ℓ₁ ℓ₂ with ⟨ℓ, hℓ_q₁, hℓ_q₂⟩
      refine ⟨k, ℓ, ?_, fun m n hdiv ↦ ?_⟩
      · have hg1 : Int.gcd k (Int.gcd ℓ q₁) = 1 := by
          by_contra hne
          let g := Int.gcd k (Int.gcd ℓ q₁)
          have hg_pos : 0 < g :=
            Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hq₁_pos)
          let r := g.minFac
          have hr : Nat.Prime r := Nat.minFac_prime (by intro h; exact hne h)
          have hrg : r ∣ g := Nat.minFac_dvd g
          have hrk : (r : ℤ) ∣ k := Int.ofNat_dvd_left.mpr (dvd_trans hrg (Nat.gcd_dvd_left _ _))
          have hrℓq : r ∣ Int.gcd ℓ q₁ := dvd_trans hrg (Nat.gcd_dvd_right _ _)
          have hrℓ : (r : ℤ) ∣ ℓ := Int.ofNat_dvd_left.mpr (dvd_trans hrℓq (Nat.gcd_dvd_left _ _))
          have hrq₁ : r ∣ q₁ := dvd_trans hrℓq (Nat.gcd_dvd_right _ _)
          have hrk₁ : (r : ℤ) ∣ k₁ := by
            have hdvd : (r : ℤ) ∣ k - k₁ := dvd_trans (Int.ofNat_dvd.mpr hrq₁) hk_q₁
            exact (dvd_sub_right hrk).mp hdvd
          have hrℓ₁ : (r : ℤ) ∣ ℓ₁ := by
            have hdvd : (r : ℤ) ∣ ℓ - ℓ₁ := dvd_trans (Int.ofNat_dvd.mpr hrq₁) hℓ_q₁
            exact (dvd_sub_right hrℓ).mp hdvd
          have hrd : r ∣ Int.gcd k₁ (Int.gcd ℓ₁ q₁) :=
            Nat.dvd_gcd (Int.ofNat_dvd_left.mp hrk₁) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hrℓ₁) hrq₁)
          dsimp only [q₁] at hrd
          norm_cast at hgcd1 hrd
          rw [hgcd1] at hrd
          exact hr.not_dvd_one hrd
        have hg2 : Int.gcd k (Int.gcd ℓ q₂) = 1 := by
          by_contra hne
          let g := Int.gcd k (Int.gcd ℓ q₂)
          have hg_pos : 0 < g :=
            Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hq₂_pos)
          let r := g.minFac
          have hr : Nat.Prime r := Nat.minFac_prime (by intro h; exact hne h)
          have hrg : r ∣ g := Nat.minFac_dvd g
          have hrk : (r : ℤ) ∣ k := Int.ofNat_dvd_left.mpr (dvd_trans hrg (Nat.gcd_dvd_left _ _))
          have hrℓq : r ∣ Int.gcd ℓ q₂ := dvd_trans hrg (Nat.gcd_dvd_right _ _)
          have hrℓ : (r : ℤ) ∣ ℓ := Int.ofNat_dvd_left.mpr (dvd_trans hrℓq (Nat.gcd_dvd_left _ _))
          have hrq₂ : r ∣ q₂ := dvd_trans hrℓq (Nat.gcd_dvd_right _ _)
          have hrk₂ : (r : ℤ) ∣ k₂ := by
            have hdvd : (r : ℤ) ∣ k - k₂ := dvd_trans (Int.ofNat_dvd.mpr hrq₂) hk_q₂
            exact (dvd_sub_right hrk).mp hdvd
          have hrℓ₂ : (r : ℤ) ∣ ℓ₂ := by
            have hdvd : (r : ℤ) ∣ ℓ - ℓ₂ := dvd_trans (Int.ofNat_dvd.mpr hrq₂) hℓ_q₂
            exact (dvd_sub_right hrℓ).mp hdvd
          have hrd : r ∣ Int.gcd k₂ (Int.gcd ℓ₂ q₂) :=
            Nat.dvd_gcd (Int.ofNat_dvd_left.mp hrk₂) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hrℓ₂) hrq₂)
          rw [hgcd2] at hrd
          exact hr.not_dvd_one hrd
        rw [← hd_eq]
        exact coprime_three_mul hq₁_pos hq₂_pos hg1 hg2
      · have hdiv1 : (q₁ : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
          have hq₁_div := hk1 m n (dvd_trans (Int.ofNat_dvd.mpr hq₁_dvd) hdiv)
          have hdiff : (q₁ : ℤ) ∣ (m * k + n * ℓ) ^ 2 - (m * k₁ + n * ℓ₁) ^ 2 := by
            have hlin : (q₁ : ℤ) ∣ (m * k + n * ℓ) - (m * k₁ + n * ℓ₁) := by
              have : (m * k + n * ℓ) - (m * k₁ + n * ℓ₁) = m * (k - k₁) + n * (ℓ - ℓ₁) := by ring
              rw [this]
              exact dvd_add (dvd_mul_of_dvd_right hk_q₁ m) (dvd_mul_of_dvd_right hℓ_q₁ n)
            have : (m * k + n * ℓ) ^ 2 - (m * k₁ + n * ℓ₁) ^ 2 =
                ((m * k + n * ℓ) - (m * k₁ + n * ℓ₁)) * ((m * k + n * ℓ) + (m * k₁ + n * ℓ₁)) := by
              ring
            rw [this]
            exact dvd_mul_of_dvd_left hlin _
          exact (dvd_sub_left hq₁_div).mp hdiff
        have hdiv2 : (q₂ : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
          have hq₂_div := hk2 m n (dvd_trans (Int.ofNat_dvd.mpr ⟨q₁, by rw [mul_comm, hd_eq]⟩) hdiv)
          have hdiff : (q₂ : ℤ) ∣ (m * k + n * ℓ) ^ 2 - (m * k₂ + n * ℓ₂) ^ 2 := by
            have hlin : (q₂ : ℤ) ∣ (m * k + n * ℓ) - (m * k₂ + n * ℓ₂) := by
              have : (m * k + n * ℓ) - (m * k₂ + n * ℓ₂) = m * (k - k₂) + n * (ℓ - ℓ₂) := by ring
              rw [this]
              exact dvd_add (dvd_mul_of_dvd_right hk_q₂ m) (dvd_mul_of_dvd_right hℓ_q₂ n)
            have : (m * k + n * ℓ) ^ 2 - (m * k₂ + n * ℓ₂) ^ 2 =
                ((m * k + n * ℓ) - (m * k₂ + n * ℓ₂)) * ((m * k + n * ℓ) + (m * k₂ + n * ℓ₂)) := by
              ring
            rw [this]
            exact dvd_mul_of_dvd_left hlin _
          exact (dvd_sub_left hq₂_div).mp hdiff
        have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ := by
          have h := Nat.gcd_eq_gcd_ab q₁ q₂
          rw [hcop] at h
          exact mod_cast h
        rcases hdiv1 with ⟨u₁, hu₁⟩
        rcases hdiv2 with ⟨u₂, hu₂⟩
        rw [← hd_eq]
        refine ⟨u₂ * Nat.gcdA q₁ q₂ + u₁ * Nat.gcdB q₁ q₂, ?_⟩
        push_cast
        calc (m * k + n * ℓ) ^ 2
            = (m * k + n * ℓ) ^ 2 *
                ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
              rw [← hbez]; simp
          _ = (m * k + n * ℓ) ^ 2 * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) +
              (m * k + n * ℓ) ^ 2 * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) := by ring
          _ = ((q₂ : ℤ) * u₂) * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) +
              ((q₁ : ℤ) * u₁) * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
              nth_rw 1 [hu₂]; rw [hu₁]
          _ = (q₁ : ℤ) * (q₂ : ℤ) * (u₂ * Nat.gcdA q₁ q₂ + u₁ * Nat.gcdB q₁ q₂) := by ring

end Papers.arxiv_1205_4416
