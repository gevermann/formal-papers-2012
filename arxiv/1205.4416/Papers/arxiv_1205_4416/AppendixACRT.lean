/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.AppendixALocal
public import Papers.arxiv_1205_4416.AppendixALocalSmallPrimes
public import Papers.arxiv_1205_4416.AppendixALocalP3
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Appendix A: CRT Assembly of Local Generation (`lm_local`)

Assembles the prime-power local generation theorems from `AppendixALocal` ($p \ge 5$),
`AppendixALocalSmallPrimes` ($p = 2, m \ge 8$), and `AppendixALocalP3` ($p = 3, m \ge 1$) via the
Chinese Remainder Theorem (`Apoll19.tex:5217, 5478-5523`):

- **`inVarjuAk_crt`**: CRT product closure for $A_k(q_1 q_2)$ when $\gcd(q_1, q_2) = 1$, using
  unipotency of $\gamma_3$ (`varjuG3_zpow`).
- **`lemma_A_4_coprime_six`**: Full $A_{72}(q)$ generation for every $q \ge 1$
  with $\gcd(q, 6) = 1$.
- **`lemma_A_4_full_ker`** (`lm_local`): for every $q \ge 1$, the kernel
  of $\mathrm{SL}_2(\mathbb{Z}[i]/(q)) \to \mathrm{SL}_2(\mathbb{Z}[i]/(\gcd(q, 768)))$
  lies in $A_{72}(q)$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-- Canonical ring homomorphism $\mathbb{Z}[i]/(q) \to \mathbb{Z}[i]/(d)$ for $d \mid q$. -/
@[expose] def ziModReduce {d q : ℕ} (hd : d ∣ q) : ZiMod q →+* ZiMod d where
  toFun x := ⟨ZMod.castHom hd (ZMod d) x.re, ZMod.castHom hd (ZMod d) x.im⟩
  map_one' := by
    ext
    · exact map_one (ZMod.castHom hd (ZMod d))
    · exact map_zero (ZMod.castHom hd (ZMod d))
  map_mul' x y := by
    ext
    · simp only [ZiMod.mul_re, map_sub, map_mul]
    · simp only [ZiMod.mul_im, map_add, map_mul]
  map_zero' := by
    ext <;> exact map_zero (ZMod.castHom hd (ZMod d))
  map_add' x y := by
    ext <;> simp only [ZiMod.add_re, ZiMod.add_im, map_add]

/-- Canonical group homomorphism $\mathrm{SL}_2(\mathbb{Z}[i]/(q)) \to
$\mathrm{SL}_2(\mathbb{Z}[i]/(d))$ for $d \mid q$. -/
@[expose] def sl2ZiReduce {d q : ℕ} (hd : d ∣ q) :
    SpecialLinearGroup (Fin 2) (ZiMod q) →* SpecialLinearGroup (Fin 2) (ZiMod d) :=
  SpecialLinearGroup.map (ziModReduce hd)

@[simp] lemma ziModReduce_I {d q : ℕ} (hd : d ∣ q) :
    ziModReduce hd (ZiMod.I q) = ZiMod.I d := by
  ext
  · exact map_zero (ZMod.castHom hd (ZMod d))
  · exact map_one (ZMod.castHom hd (ZMod d))

@[simp] lemma ziModReduce_ofZMod {d q : ℕ} (hd : d ∣ q) (a : ZMod q) :
    ziModReduce hd (ZiMod.ofZMod a) = ZiMod.ofZMod (ZMod.castHom hd (ZMod d) a) := by
  ext
  · rfl
  · exact map_zero (ZMod.castHom hd (ZMod d))

@[simp] lemma sl2ZiReduce_varjuG3 {d q : ℕ} (hd : d ∣ q) :
    sl2ZiReduce hd (varjuG3 q) = varjuG3 d := by
  have h00 : ziModReduce hd (1 + 2 * ZiMod.I q) = 1 + 2 * ZiMod.I d := by
    simp only [map_add, map_one, map_mul, map_ofNat, ziModReduce_I]
  have h01 : ziModReduce hd (4 : ZiMod q) = 4 := map_ofNat (ziModReduce hd) 4
  have h10 : ziModReduce hd (1 : ZiMod q) = 1 := map_one (ziModReduce hd)
  have h11 : ziModReduce hd (1 - 2 * ZiMod.I q) = 1 - 2 * ZiMod.I d := by
    simp only [map_sub, map_one, map_mul, map_ofNat, ziModReduce_I]
  ext r c
  · fin_cases r <;> fin_cases c
    · exact congr_arg ZiMod.re h00
    · exact congr_arg ZiMod.re h01
    · exact congr_arg ZiMod.re h10
    · exact congr_arg ZiMod.re h11
  · fin_cases r <;> fin_cases c
    · exact congr_arg ZiMod.im h00
    · exact congr_arg ZiMod.im h01
    · exact congr_arg ZiMod.im h10
    · exact congr_arg ZiMod.im h11

lemma inVarjuAk_mono_pub {q k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod q)} (hg : inVarjuAk q k₁ g) :
    inVarjuAk q k₂ g := by
  induction hk with
  | refl => exact hg
  | step _ ih =>
    refine ⟨1, 0, g, ⟨rfl, rfl, rfl, rfl⟩, ih, by simp⟩

lemma varjuG3_nilp (q : ℕ) :
    ((varjuG3 q).1 - 1) * ((varjuG3 q).1 - 1) = 0 := by
  have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
  have hN : (varjuG3 q).1 - 1 = !![2 * ZiMod.I q, 4; 1, -2 * ZiMod.I q] := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;> simp [varjuG3]
  rw [hN]
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.zero_apply]
  · linear_combination 4 * hi
  · ring
  · ring
  · linear_combination 4 * hi

lemma varjuG3_zpow (q : ℕ) (m : ℤ) :
    ((varjuG3 q ^ m).1) = 1 + (m : ZiMod q) • ((varjuG3 q).1 - 1) := by
  have hnil := varjuG3_nilp q
  have hmul_N : ∀ c d : ZiMod q,
      (1 + c • ((varjuG3 q).1 - 1)) * (1 + d • ((varjuG3 q).1 - 1)) =
        1 + (c + d) • ((varjuG3 q).1 - 1) := by
    intro c d
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hnil,
      smul_zero, add_zero]
    rw [add_assoc, ← add_smul]
  have hnat : ∀ n : ℕ, ((varjuG3 q ^ n).1) = 1 + (n : ZiMod q) • ((varjuG3 q).1 - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
      have h1 : ((varjuG3 q).1) = 1 + (1 : ZiMod q) • ((varjuG3 q).1 - 1) := by simp
      nth_rw 2 [h1]
      rw [hmul_N]
      push_cast
      rfl
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hmul : (varjuG3 q ^ (n + 1)).1 *
        (1 + ((-(n + 1 : ℤ) : ZiMod q)) • ((varjuG3 q).1 - 1)) = 1 := by
      rw [hnat (n + 1), hmul_N]
      have hzero : ((n + 1 : ℕ) : ZiMod q) + (-(n + 1 : ℤ) : ZiMod q) = 0 := by
        push_cast; ring
      rw [hzero, zero_smul, add_zero]
    have hinv : ((varjuG3 q ^ (n + 1))⁻¹).1 * (varjuG3 q ^ (n + 1)).1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    have hcancel := congr_arg (((varjuG3 q ^ (n + 1))⁻¹).1 * ·) hmul
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_one] at hcancel
    simpa [Int.negSucc_eq] using hcancel.symm

lemma varjuG3_zpow_eq_of_mod {q : ℕ} {m₁ m₂ : ℤ}
    (hm : (m₁ : ZMod q) = (m₂ : ZMod q)) :
    varjuG3 q ^ m₁ = varjuG3 q ^ m₂ := by
  refine Subtype.ext ?_
  rw [varjuG3_zpow, varjuG3_zpow]
  have hcast : (m₁ : ZiMod q) = (m₂ : ZiMod q) := by
    ext
    · simpa using hm
    · simp
  rw [hcast]

private lemma sl2ZiReduce_crt_inj {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    {g₁ g₂ : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂))}
    (h1 : sl2ZiReduce (dvd_mul_right q₁ q₂) g₁ = sl2ZiReduce (dvd_mul_right q₁ q₂) g₂)
    (h2 : sl2ZiReduce (dvd_mul_left q₂ q₁) g₁ = sl2ZiReduce (dvd_mul_left q₂ q₁) g₂) :
    g₁ = g₂ := by
  ext r c
  · have hre1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (g₁.1 r c).re =
        ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (g₂.1 r c).re := by
      have := congr_arg (fun x ↦ (x.1 r c).re) h1
      simpa [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe] using this
    have hre2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (g₁.1 r c).re =
        ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (g₂.1 r c).re := by
      have := congr_arg (fun x ↦ (x.1 r c).re) h2
      simpa [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe] using this
    refine (ZMod.chineseRemainder hcop).injective (Prod.ext ?_ ?_)
    · simpa [ZMod.chineseRemainder] using hre1
    · simpa [ZMod.chineseRemainder] using hre2
  · have him1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (g₁.1 r c).im =
        ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (g₂.1 r c).im := by
      have := congr_arg (fun x ↦ (x.1 r c).im) h1
      simpa [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe] using this
    have him2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (g₁.1 r c).im =
        ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (g₂.1 r c).im := by
      have := congr_arg (fun x ↦ (x.1 r c).im) h2
      simpa [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe] using this
    refine (ZMod.chineseRemainder hcop).injective (Prod.ext ?_ ?_)
    · simpa [ZMod.chineseRemainder] using him1
    · simpa [ZMod.chineseRemainder] using him2

/-- CRT product assembly for `inVarjuAk`: if `q₁` and `q₂` are coprime and the reductions of `g`
modulo `q₁` and `q₂` both lie in $A_k$, then `g` lies in $A_k(q_1 q_2)$. -/
theorem inVarjuAk_crt {q₁ q₂ k : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂))}
    (hg₁ : inVarjuAk q₁ k (sl2ZiReduce (dvd_mul_right q₁ q₂) g))
    (hg₂ : inVarjuAk q₂ k (sl2ZiReduce (dvd_mul_left q₂ q₁) g)) :
    inVarjuAk (q₁ * q₂) k g := by
  have : NeZero (q₁ * q₂) := ⟨by positivity⟩
  induction k generalizing g with
  | zero =>
    rw [inVarjuAk] at hg₁ hg₂ ⊢
    exact sl2ZiReduce_crt_inj hcop (by simpa using hg₁) (by simpa using hg₂)
  | succ k ih =>
    rcases hg₁ with ⟨g₁₀, m₁, rest₁, hg₁₀, hrest₁, heq₁⟩
    rcases hg₂ with ⟨g₂₀, m₂, rest₂, hg₂₀, hrest₂, heq₂⟩
    let cr := ZMod.chineseRemainder hcop
    let liftZ : ZMod q₁ → ZMod q₂ → ZMod (q₁ * q₂) := fun a b ↦ cr.symm (a, b)
    have hcr1 : ∀ a b, ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (liftZ a b) = a := by
      intro a b
      rw [show ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (liftZ a b) = (cr (liftZ a b)).1 by
        simp [cr, ZMod.chineseRemainder]]
      exact congr_arg Prod.fst (cr.apply_symm_apply (a, b))
    have hcr2 : ∀ a b, ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (liftZ a b) = b := by
      intro a b
      rw [show ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (liftZ a b) = (cr (liftZ a b)).2 by
        simp [cr, ZMod.chineseRemainder]]
      exact congr_arg Prod.snd (cr.apply_symm_apply (a, b))
    let M₀ : Matrix (Fin 2) (Fin 2) (ZiMod (q₁ * q₂)) :=
      fun r c ↦ ZiMod.ofZMod (liftZ (g₁₀.1 r c).re (g₂₀.1 r c).re)
    have hdet₀ : M₀.det = 1 := by
      have hdet1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) M₀.det.re = 1 := by
        have h100 : (g₁₀.1 0 0).re * (g₁₀.1 1 1).re - (g₁₀.1 0 1).re * (g₁₀.1 1 0).re = 1 := by
          have hd := congr_arg ZiMod.re g₁₀.prop
          rw [Matrix.det_fin_two] at hd
          rw [hg₁₀.1, hg₁₀.2.1, hg₁₀.2.2.1, hg₁₀.2.2.2] at hd
          simpa [ZiMod.sub_re, ZiMod.mul_re] using hd
        rw [Matrix.det_fin_two, ZiMod.sub_re, ZiMod.mul_re, ZiMod.mul_re]
        simp only [M₀, ZiMod.ofZMod_re, ZiMod.ofZMod_im, mul_zero, sub_zero, map_sub, map_mul,
          hcr1]
        exact h100
      have hdet2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) M₀.det.re = 1 := by
        have h200 : (g₂₀.1 0 0).re * (g₂₀.1 1 1).re - (g₂₀.1 0 1).re * (g₂₀.1 1 0).re = 1 := by
          have hd := congr_arg ZiMod.re g₂₀.prop
          rw [Matrix.det_fin_two] at hd
          rw [hg₂₀.1, hg₂₀.2.1, hg₂₀.2.2.1, hg₂₀.2.2.2] at hd
          simpa [ZiMod.sub_re, ZiMod.mul_re] using hd
        rw [Matrix.det_fin_two, ZiMod.sub_re, ZiMod.mul_re, ZiMod.mul_re]
        simp only [M₀, ZiMod.ofZMod_re, ZiMod.ofZMod_im, mul_zero, sub_zero, map_sub, map_mul,
          hcr2]
        exact h200
      have hre_one : M₀.det.re = 1 := by
        apply cr.injective
        refine Prod.ext ?_ ?_
        · simpa [cr, ZMod.chineseRemainder] using hdet1
        · simpa [cr, ZMod.chineseRemainder] using hdet2
      have him_zero : M₀.det.im = 0 := by
        rw [Matrix.det_fin_two, ZiMod.sub_im, ZiMod.mul_im, ZiMod.mul_im]
        simp [M₀]
      ext
      · exact hre_one
      · exact him_zero
    let g₀ : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂)) := ⟨M₀, hdet₀⟩
    have hg₀_gamma1 : isGamma1 g₀ := by
      refine ⟨rfl, rfl, rfl, rfl⟩
    have hg₀_red1 : sl2ZiReduce (dvd_mul_right q₁ q₂) g₀ = g₁₀ := by
      ext r c
      · simp only [sl2ZiReduce, ziModReduce, g₀, M₀]
        exact hcr1 _ _
      · have h0 : ((sl2ZiReduce (dvd_mul_right q₁ q₂) g₀).1 r c).im = 0 := by
          simp only [sl2ZiReduce, ziModReduce, g₀, M₀]
          exact map_zero _
        rw [h0]
        match r, c with
        | 0, 0 => exact (congr_arg ZiMod.im hg₁₀.1).symm
        | 0, 1 => exact (congr_arg ZiMod.im hg₁₀.2.1).symm
        | 1, 0 => exact (congr_arg ZiMod.im hg₁₀.2.2.1).symm
        | 1, 1 => exact (congr_arg ZiMod.im hg₁₀.2.2.2).symm
    have hg₀_red2 : sl2ZiReduce (dvd_mul_left q₂ q₁) g₀ = g₂₀ := by
      ext r c
      · simp only [sl2ZiReduce, ziModReduce, g₀, M₀]
        exact hcr2 _ _
      · have h0 : ((sl2ZiReduce (dvd_mul_left q₂ q₁) g₀).1 r c).im = 0 := by
          simp only [sl2ZiReduce, ziModReduce, g₀, M₀]
          exact map_zero _
        rw [h0]
        match r, c with
        | 0, 0 => exact (congr_arg ZiMod.im hg₂₀.1).symm
        | 0, 1 => exact (congr_arg ZiMod.im hg₂₀.2.1).symm
        | 1, 0 => exact (congr_arg ZiMod.im hg₂₀.2.2.1).symm
        | 1, 1 => exact (congr_arg ZiMod.im hg₂₀.2.2.2).symm
    let mZmod : ZMod (q₁ * q₂) := liftZ (m₁ : ZMod q₁) (m₂ : ZMod q₂)
    let m : ℤ := (ZMod.val mZmod : ℤ)
    have hm1 : (m : ZMod q₁) = (m₁ : ZMod q₁) := by
      have h : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (m : ZMod (q₁ * q₂)) =
          (m₁ : ZMod q₁) := by
        have hmcast : (m : ZMod (q₁ * q₂)) = mZmod := by
          rw [show (m : ZMod (q₁ * q₂)) = (mZmod.val : ZMod (q₁ * q₂)) by simp [m],
            ZMod.natCast_zmod_val]
        rw [hmcast]
        exact hcr1 _ _
      simpa using h
    have hm2 : (m : ZMod q₂) = (m₂ : ZMod q₂) := by
      have h : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (m : ZMod (q₁ * q₂)) =
          (m₂ : ZMod q₂) := by
        have hmcast : (m : ZMod (q₁ * q₂)) = mZmod := by
          rw [show (m : ZMod (q₁ * q₂)) = (mZmod.val : ZMod (q₁ * q₂)) by simp [m],
            ZMod.natCast_zmod_val]
        rw [hmcast]
        exact hcr2 _ _
      simpa using h
    let rest := (g₀ * varjuG3 (q₁ * q₂) ^ m)⁻¹ * g
    have hrest1_eq : sl2ZiReduce (dvd_mul_right q₁ q₂) rest = rest₁ := by
      simp only [rest, map_mul, map_inv, map_zpow, sl2ZiReduce_varjuG3, hg₀_red1,
        varjuG3_zpow_eq_of_mod hm1, heq₁]
      group
    have hrest2_eq : sl2ZiReduce (dvd_mul_left q₂ q₁) rest = rest₂ := by
      simp only [rest, map_mul, map_inv, map_zpow, sl2ZiReduce_varjuG3, hg₀_red2,
        varjuG3_zpow_eq_of_mod hm2, heq₂]
      group
    have hrest_ak := ih (hrest1_eq ▸ hrest₁) (hrest2_eq ▸ hrest₂)
    exact ⟨g₀, m, rest, hg₀_gamma1, hrest_ak, by dsimp only [rest]; group⟩

private lemma inVarjuAk_eq_of_mul {q q₁ q₂ k : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hq : q = q₁ * q₂) (hcop : Nat.Coprime q₁ q₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (h1 : inVarjuAk q₁ k (sl2ZiReduce (hq ▸ dvd_mul_right q₁ q₂) g))
    (h2 : inVarjuAk q₂ k (sl2ZiReduce (hq ▸ dvd_mul_left q₂ q₁) g)) :
    inVarjuAk q k g := by
  subst hq
  exact inVarjuAk_crt hq₁ hq₂ hcop h1 h2

private lemma sl2ZiReduce_comp {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c)
    (g : SpecialLinearGroup (Fin 2) (ZiMod c)) :
    sl2ZiReduce hab (sl2ZiReduce hbc g) = sl2ZiReduce (hab.trans hbc) g := by
  ext r c
  · simp only [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
    exact congr_fun (congr_arg DFunLike.coe (ZMod.castHom_comp hab hbc)) _
  · simp only [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
    exact congr_fun (congr_arg DFunLike.coe (ZMod.castHom_comp hab hbc)) _

/-- Full $A_{72}(q)$ generation for every modulus $q \ge 1$ coprime to $6$. -/
theorem lemma_A_4_coprime_six :
    ∀ q : ℕ, 1 ≤ q → Nat.Coprime q 6 →
    ∀ g : SpecialLinearGroup (Fin 2) (ZiMod q), inVarjuAk q 72 g := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1 hcop6 g
    by_cases hq_one : q = 1
    · subst hq_one
      have hg1 : g = 1 := by ext r c <;> exact Subsingleton.elim _ _
      subst hg1
      exact inVarjuAk_mono_pub (k₁ := 0) (by omega) rfl
    · let p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hq_one
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      have hp5 : 5 ≤ p := by
        have hnot2 : p ≠ 2 := by
          intro h2
          rw [h2] at hp_dvd
          have : 2 ∣ Nat.gcd q 6 := Nat.dvd_gcd hp_dvd (by decide)
          rw [hcop6.gcd_eq_one] at this
          omega
        have hnot3 : p ≠ 3 := by
          intro h3
          rw [h3] at hp_dvd
          have : 3 ∣ Nat.gcd q 6 := Nat.dvd_gcd hp_dvd (by decide)
          rw [hcop6.gcd_eq_one] at this
          omega
        have hnot4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
        have hp2 := hp.two_le
        omega
      let m := q.factorization p
      have hm : 1 ≤ m := hp.factorization_pos_of_dvd (by omega) hp_dvd
      let q₁ := p ^ m
      let q₂ := q / q₁
      have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow m p hp.pos
      have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) hq₁_pos
      have hq₁_gt1 : 1 < q₁ := Nat.one_lt_pow (by omega) hp.one_lt
      have hq₂_lt : q₂ < q := by
        rw [hq_eq]
        exact lt_mul_of_one_lt_left hq₂_pos hq₁_gt1
      have hcop_q : Nat.Coprime q₁ q₂ := by
        refine Nat.Coprime.pow_left m ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
      have hcop6_q₂ : Nat.Coprime q₂ 6 :=
        hcop6.coprime_dvd_left (hq_eq ▸ dvd_mul_left q₂ q₁)
      have h1 : inVarjuAk q₁ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g) :=
        lemma_A_4 hp hp5 m hm _
      have h2 : inVarjuAk q₂ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_left q₂ q₁) g) :=
        ih q₂ hq₂_lt hq₂_pos hcop6_q₂ _
      exact inVarjuAk_eq_of_mul hq₁_pos hq₂_pos hq_eq hcop_q h1 h2

private lemma lemma_A_4_prime_pow_ker (p m : ℕ) (hp : Nat.Prime p) (hm : 1 ≤ m)
    {q : ℕ} (hdvd : p ^ m ∣ q) (g : SpecialLinearGroup (Fin 2) (ZiMod q))
    (hker : sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g = 1) :
    inVarjuAk (p ^ m) 72 (sl2ZiReduce hdvd g) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hm8 : m ≤ 8
    · have h2m_dvd_gcd : 2 ^ m ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd hdvd ((Nat.pow_dvd_pow 2 hm8).trans (dvd_mul_right _ _))
      have hg1 : sl2ZiReduce hdvd g = 1 := by
        have hcomp : sl2ZiReduce hdvd g =
            sl2ZiReduce h2m_dvd_gcd (sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g) := by
          rw [sl2ZiReduce_comp]
        rw [hcomp, hker, map_one]
      rw [hg1]
      exact inVarjuAk_mono_pub (k₁ := 0) (by omega) rfl
    · have hm8' : 8 ≤ m := by omega
      have h28_dvd_gcd : 2 ^ 8 ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd ((Nat.pow_dvd_pow 2 hm8').trans hdvd) (dvd_mul_right _ _)
      have hker8 : SpecialLinearGroup.map (ziCastPow hm8') (sl2ZiReduce hdvd g) = 1 := by
        have hcast : SpecialLinearGroup.map (ziCastPow hm8') (sl2ZiReduce hdvd g) =
            sl2ZiReduce (Nat.pow_dvd_pow 2 hm8') (sl2ZiReduce hdvd g) := by
          ext r c <;> rfl
        rw [hcast, sl2ZiReduce_comp]
        have hcomp : sl2ZiReduce ((Nat.pow_dvd_pow 2 hm8').trans hdvd) g =
            sl2ZiReduce h28_dvd_gcd (sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g) := by
          rw [sl2ZiReduce_comp]
        rw [hcomp, hker, map_one]
      exact inVarjuAk_mono_pub (by omega) (lemma_A_4_p2_ker m hm8' _ hker8)
  · by_cases hp3 : p = 3
    · subst hp3
      have h3_dvd_gcd : 3 ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd ((dvd_pow_self 3 (by omega : m ≠ 0)).trans hdvd) (dvd_mul_left _ _)
      have hker3 : SpecialLinearGroup.map (ziCastPow3 hm) (sl2ZiReduce hdvd g) = 1 := by
        have hcast : SpecialLinearGroup.map (ziCastPow3 hm) (sl2ZiReduce hdvd g) =
            sl2ZiReduce (dvd_pow_self 3 (by omega : m ≠ 0)) (sl2ZiReduce hdvd g) := by
          ext r c <;> rfl
        rw [hcast, sl2ZiReduce_comp]
        have hcomp : sl2ZiReduce ((dvd_pow_self 3 (by omega : m ≠ 0)).trans hdvd) g =
            sl2ZiReduce (by simpa using h3_dvd_gcd)
              (sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g) := by
          rw [sl2ZiReduce_comp]
        rw [hcomp, hker, map_one]
      exact inVarjuAk_mono_pub (by omega) (lemma_A_4_p3_ker m hm _ hker3)
    · have hp4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
      have hp5 : 5 ≤ p := by
        have := hp.two_le
        omega
      exact lemma_A_4 hp hp5 m hm _

/-- Appendix A (`lm_local`, `Apoll19.tex:5217`): for every modulus $q \ge 1$, the congruence kernel
$\ker(\mathrm{SL}_2(\mathbb{Z}[i]/(q)) \to \mathrm{SL}_2(\mathbb{Z}[i]/(\gcd(q, 768))))$
is contained in $A_{72}(q)$. -/
theorem lemma_A_4_full_ker :
    ∀ q : ℕ, 1 ≤ q →
    ∀ g : SpecialLinearGroup (Fin 2) (ZiMod q),
    sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g = 1 →
    inVarjuAk q 72 g := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1 g hker
    by_cases hq_one : q = 1
    · subst hq_one
      have hg1 : g = 1 := by ext r c <;> exact Subsingleton.elim _ _
      subst hg1
      exact inVarjuAk_mono_pub (k₁ := 0) (by omega) rfl
    · let p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hq_one
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let m := q.factorization p
      have hm : 1 ≤ m := hp.factorization_pos_of_dvd (by omega) hp_dvd
      let q₁ := p ^ m
      let q₂ := q / q₁
      have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow m p hp.pos
      have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) hq₁_pos
      have hq₁_gt1 : 1 < q₁ := Nat.one_lt_pow (by omega) hp.one_lt
      have hq₂_lt : q₂ < q := by
        rw [hq_eq]
        exact lt_mul_of_one_lt_left hq₂_pos hq₁_gt1
      have hcop_q : Nat.Coprime q₁ q₂ := by
        refine Nat.Coprime.pow_left m ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
      have hdvd_gcd2 : Nat.gcd q₂ (2 ^ 8 * 3) ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (hq_eq ▸ dvd_mul_left q₂ q₁))
          (Nat.gcd_dvd_right _ _)
      have hker₂ : sl2ZiReduce (Nat.gcd_dvd_left q₂ (2 ^ 8 * 3))
          (sl2ZiReduce (hq_eq ▸ dvd_mul_left q₂ q₁) g) = 1 := by
        rw [sl2ZiReduce_comp]
        rw [← sl2ZiReduce_comp hdvd_gcd2 (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g, hker, map_one]
      have h2 : inVarjuAk q₂ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_left q₂ q₁) g) :=
        ih q₂ hq₂_lt hq₂_pos _ hker₂
      have h1 : inVarjuAk q₁ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g) :=
        lemma_A_4_prime_pow_ker p m hp hm (hq_eq ▸ dvd_mul_right q₁ q₂) g hker
      exact inVarjuAk_eq_of_mul hq₁_pos hq₂_pos hq_eq hcop_q h1 h2

end Papers.arxiv_1205_4416
