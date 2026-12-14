/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.MinorArcDispersion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 8–9: Combined Diagonal and Off-Diagonal Dispersion Assembly

Combines `minorArc_pairExpSum_dispersion_mod`, `norm_pairExpSum_le_card`, and
`offdiag_pairExpSum_sum_le` to bound the coprime-residue $L^2$ dispersion sum at
$q = q_0 u_0$ ($\gcd(q_0, u_0) = 1$) in terms of the diagonal term $u_0$ and the
Ramanujan-sum divisor-saved off-diagonal term $2 d(u_0) L$.
-/

public section

namespace Papers.arxiv_1205_4416

/-- **Combined Diagonal + Off-Diagonal Pair-Sum Dispersion Bound (`Apoll19.tex`, §§8–9)**:
For $q = q_0 u_0$ with $\gcd(q_0, u_0) = 1$, weights $\|w_f\| \le W_{\max}$, curvature
differences $|a_{f'} - a_f| \le L$, and multiplicity $\le M_a$ per curvature value,
$$
\sum_{(r, q_0 u_0) = 1} \left\|\sum_{f \in F} w_f \, \mathcal{S}_f(q_0, r u_0; n_f, m_f) \,
  e_{q_0 u_0}(-r a_f)\right\|^2 \le
  W_{\max}^2 \, |F| \, M_a \, q_0 \, (u_0 + 2 d(u_0) L).
$$ -/
theorem dispersion_diag_offdiag_bound {ι : Type*} (F : Finset ι)
    {q₀ u₀ : ℕ} (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀) (hcop : Nat.Coprime q₀ u₀)
    (A B C a n m : ι → ℤ) (w : ι → ℂ) (W_max : ℝ) (L M_a : ℕ)
    (hW_nn : 0 ≤ W_max)
    (hW : ∀ f ∈ F, ‖w f‖ ≤ W_max)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a) :
    ∑ r ∈ (Finset.range (q₀ * u₀)).filter (fun r ↦ Nat.Coprime r (q₀ * u₀)),
      ‖∑ f ∈ F, w f * expSumQuad (A f) (B f) (C f) q₀ ((r : ℤ) * (u₀ : ℤ)) (n f) (m f) *
        addCharMod (q₀ * u₀) (-(r : ℤ) * a f)‖ ^ 2 ≤
      W_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) *
        ((u₀ : ℝ) + 2 * (u₀.divisors.card : ℝ) * (L : ℝ)) := by
  classical
  let pairBound : ι → ι → ℝ := fun f f' ↦
    ‖pairExpSum (q₀ * u₀) q₀ (A f) (B f) (C f) (a f)
      (A f') (B f') (C f') (a f') (n f) (m f) (n f') (m f') (u₀ : ℤ)‖
  let D_bound : ℝ := W_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀ : ℝ)
  let O_bound : ℝ :=
    W_max ^ 2 * (2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ))
  have hw_pair : ∀ f ∈ F, ∀ f' ∈ F, ‖w f‖ * ‖w f'‖ ≤ W_max ^ 2 := by
    intro f hf f' hf'
    calc ‖w f‖ * ‖w f'‖ ≤ W_max * W_max :=
          mul_le_mul (hW f hf) (hW f' hf') (norm_nonneg _) hW_nn
      _ = W_max ^ 2 := (sq W_max).symm
  have hdiag :
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
        ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ D_bound := by
    have h1 :
        ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
          ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤
        ∑ _p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
          W_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
      have hpb : pairBound p.1 p.2 ≤ ((q₀ * u₀ : ℕ) : ℝ) :=
        norm_pairExpSum_le_card (q₀ * u₀) hq₀ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact mul_le_mul (hw_pair p.1 hmem.1 p.2 hmem.2) hpb
        (norm_nonneg _) (sq_nonneg W_max)
    have hcard :
        ((F ×ˢ F).filter (fun p ↦ a p.1 = a p.2)).card ≤ F.card * M_a := by
      have hsub : (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2) =
          F.biUnion (fun f ↦ (F.filter (fun f' ↦ a f' = a f)).map
            ⟨fun f' ↦ (f, f'), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
        ext ⟨f, f'⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hf, hf'⟩, heq⟩
          exact ⟨f, hf, f', ⟨hf', heq.symm⟩, rfl⟩
        · rintro ⟨g, hg, x, ⟨hx, heq⟩, hpair⟩
          rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          exact ⟨⟨hg, hx⟩, heq.symm⟩
      rw [hsub]
      calc (F.biUnion (fun f ↦ (F.filter (fun f' ↦ a f' = a f)).map
              ⟨fun f' ↦ (f, f'), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩)).card
          ≤ ∑ f ∈ F, ((F.filter (fun f' ↦ a f' = a f)).map
              ⟨fun f' ↦ (f, f'), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).card :=
            Finset.card_biUnion_le
        _ = ∑ f ∈ F, (F.filter (fun f' ↦ a f' = a f)).card := by
            refine Finset.sum_congr rfl fun f _ ↦ Finset.card_map _
        _ ≤ ∑ _f ∈ F, M_a := Finset.sum_le_sum fun f _ ↦ hmult (a f)
        _ = F.card * M_a := by rw [Finset.sum_const, smul_eq_mul]
    calc ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
          ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2
        ≤ ∑ _p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
            W_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ) := h1
      _ = (((F ×ˢ F).filter (fun p ↦ a p.1 = a p.2)).card : ℝ) *
            (W_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((F.card * M_a : ℕ) : ℝ) * (W_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ)) := by
          gcongr
      _ = D_bound := by dsimp only [D_bound]; push_cast; ring
  have hoff :
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ O_bound := by
    have h1 :
        ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
          ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤
        ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
          W_max ^ 2 * pairBound p.1 p.2 := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
      exact mul_le_mul_of_nonneg_right (hw_pair p.1 hmem.1 p.2 hmem.2) (norm_nonneg _)
    have h2 := offdiag_pairExpSum_sum_le F hq₀ hu₀ hcop A B C a n m L M_a hdiff hmult
    calc ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
          ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2
        ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
            W_max ^ 2 * pairBound p.1 p.2 := h1
      _ = W_max ^ 2 * ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2), pairBound p.1 p.2 := by
          rw [← Finset.mul_sum]
      _ ≤ O_bound := mul_le_mul_of_nonneg_left h2 (sq_nonneg W_max)
  have hdisp := minorArc_pairExpSum_dispersion_mod F (q₀ * u₀) q₀ A B C a n m w (u₀ : ℤ)
    pairBound D_bound O_bound (fun _ _ _ _ ↦ le_rfl) hdiag hoff
  calc ∑ r ∈ (Finset.range (q₀ * u₀)).filter (fun r ↦ Nat.Coprime r (q₀ * u₀)),
          ‖∑ f ∈ F, w f * expSumQuad (A f) (B f) (C f) q₀ ((r : ℤ) * (u₀ : ℤ)) (n f) (m f) *
            addCharMod (q₀ * u₀) (-(r : ℤ) * a f)‖ ^ 2
      ≤ D_bound + O_bound := hdisp
    _ = W_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) *
          ((u₀ : ℝ) + 2 * (u₀.divisors.card : ℝ) * (L : ℝ)) := by
        dsimp only [D_bound, O_bound]; ring

/-- **Sections 8–9 Integrated Dyadic Pair-Sum Dispersion Bound (`thm:IQX`, `thm:IQM`)**:
Integrates `dispersion_diag_offdiag_bound` over $\beta \in [-B(q_0, u_0), B(q_0, u_0)]$ and sums
over coprime modulus factorizations $(q_0, u_0) \in Q_{\mathrm{pairs}}$. -/
theorem dispersion_dyadic_integral_bound {ι : Type*} (Q_pairs : Finset (ℕ × ℕ)) (F : Finset ι)
    (A B_f C_f a n m : ι → ℤ) (w : ℕ → ℕ → ι → ℝ → ℂ)
    (B W_max : ℕ → ℕ → ℝ) (L M_a : ℕ)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hW_nn : ∀ p ∈ Q_pairs, 0 ≤ W_max p.1 p.2)
    (hW : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      ∀ f ∈ F, ‖w p.1 p.2 f β‖ ≤ W_max p.1 p.2)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a)
    (hint : ∀ p ∈ Q_pairs,
      IntervalIntegrable
        (fun β ↦ ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ f ∈ F, w p.1 p.2 f β *
            expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
            addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2)
        MeasureTheory.volume (-B p.1 p.2) (B p.1 p.2)) :
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ f ∈ F, w p.1 p.2 f β *
            expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
            addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases hQ p hp with ⟨hq₀, hu₀, hcop⟩
  have hBp : 0 ≤ B p.1 p.2 := hB p hp
  have hle_on : ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      (∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖∑ f ∈ F, w p.1 p.2 f β *
          expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
          addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2) ≤
      W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
        ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
    intro β hβ
    exact dispersion_diag_offdiag_bound F hq₀ hu₀ hcop A B_f C_f a n m
      (fun f ↦ w p.1 p.2 f β) (W_max p.1 p.2) L M_a (hW_nn p hp) (hW p hp β hβ) hdiff hmult
  calc ∫ β in (-B p.1 p.2)..(B p.1 p.2),
          ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
            ‖∑ f ∈ F, w p.1 p.2 f β *
              expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
              addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2
      ≤ ∫ _β in (-B p.1 p.2)..(B p.1 p.2),
          W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
            ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) :=
          intervalIntegral.integral_mono_on (by linarith) (hint p hp)
            intervalIntegrable_const hle_on
    _ = (B p.1 p.2 - (-B p.1 p.2)) *
          (W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
            ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 2 * B p.1 p.2 * W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by ring

end Papers.arxiv_1205_4416
