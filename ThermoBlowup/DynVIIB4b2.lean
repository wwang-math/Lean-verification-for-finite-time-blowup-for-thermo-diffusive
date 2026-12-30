/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 4b2): Four-Parameter Family in Augmented Coordinates (`#59 uc8:familylemma`)

Delivers:
- `#59` **[D4 PRIORITY]** `uc8_familylemma_of` (`DynStmtR5.uc8_familylemma_statement'`, paper line 28980),
  chaining `#55 uc8_fastcol_of`, `CutsK2 PF C`, `rc9_negl_statement' PF ρ C χ`,
  `Need.frozenallv4_five`, `Need.fasttransferv4_contour`, `Need.profile_H1_H9_Q`,
  and the minimal annular/tail predicate `Need.uc8_family_base_annulus PF ρ C χ`,
  together with a complete Banach Fixed Point inversion (`invert_near_identity_on_cube`) on `cube 4`.
-/
import ThermoBlowup.DynVIIB3c1
import ThermoBlowup.DynVIIB3a1
import ThermoBlowup.DynStmtR6

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff Pointwise
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Banach Fixed Point Inversion on `cube 4` (`uc8:theta`) -/

section BanachInversion

/-- **Exact near-identity inversion on `cube 4 = closedBall (0 : Fin 4 → ℝ) 1`**:
if `E : (Fin 4 → ℝ) → (Fin 4 → ℝ)` satisfies `‖E t‖ ≤ 1 / 2` on `B₂ = closedBall 0 2` and
`LipschitzOnWith (1 / 2) E B₂`, then for every `θ ∈ cube 4` there is a unique `tOf θ ∈ B₂`
solving `tOf θ + E (tOf θ) = θ`, and `tOf` is `2`-Lipschitz on `cube 4`. -/
lemma invert_near_identity_on_cube
    (E : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hE_bd : ∀ t ∈ closedBall (0 : Fin 4 → ℝ) 2, ‖E t‖ ≤ 1 / 2)
    (hE_lip : LipschitzOnWith (1 / 2 : NNReal) E (closedBall (0 : Fin 4 → ℝ) 2)) :
    ∃ tOf : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      LipschitzOnWith 2 tOf (cube 4) ∧
      (∀ θ ∈ cube 4, tOf θ ∈ closedBall (0 : Fin 4 → ℝ) 2) ∧
      (∀ θ ∈ cube 4, tOf θ + E (tOf θ) = θ) ∧
      (∀ θ ∈ cube 4, ∀ t ∈ closedBall (0 : Fin 4 → ℝ) 2, t + E t = θ → t = tOf θ) := by
  classical
  let B2 : Set (Fin 4 → ℝ) := closedBall (0 : Fin 4 → ℝ) 2
  have hB2_comp : CompleteSpace B2 := (isClosed_closedBall.completeSpace_coe)
  have hB2_ne : Nonempty B2 := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
  have hmaps : ∀ θ ∈ cube 4, MapsTo (fun t => θ - E t) B2 B2 := fun θ hθ t ht => by
    rw [mem_closedBall_zero_iff]
    have hθ1 : ‖θ‖ ≤ 1 := by simpa only [cube, mem_closedBall_zero_iff] using hθ
    have hEt : ‖E t‖ ≤ 1 / 2 := hE_bd t ht
    calc ‖θ - E t‖ ≤ ‖θ‖ + ‖E t‖ := norm_sub_le θ (E t)
      _ ≤ 1 + 1 / 2 := add_le_add hθ1 hEt
      _ ≤ 2 := by norm_num
  have hcontr : ∀ (θ : Fin 4 → ℝ) (hθ : θ ∈ cube 4),
      ContractingWith (1 / 2 : NNReal) ((hmaps θ hθ).restrict (fun t => θ - E t) B2 B2) := by
    intro θ hθ
    refine ⟨by norm_num, ?_⟩
    intro x y
    change edist (θ - E x.1) (θ - E y.1) ≤ (1 / 2 : NNReal) * edist x.1 y.1
    rw [edist_sub_left]
    exact hE_lip x.2 y.2
  let tOf : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun θ =>
    if hθ : θ ∈ cube 4 then
      (ContractingWith.fixedPoint ((hmaps θ hθ).restrict (fun t => θ - E t) B2 B2)
        (hcontr θ hθ)).1
    else 0
  have htOf_mem : ∀ θ ∈ cube 4, tOf θ ∈ B2 := fun θ hθ => by
    dsimp only [tOf]; simp only [hθ, ↓reduceDIte]
    exact (ContractingWith.fixedPoint _ (hcontr θ hθ)).2
  have htOf_eq' : ∀ θ ∈ cube 4, tOf θ + E (tOf θ) = θ := fun θ hθ => by
    have hfix := ContractingWith.fixedPoint_isFixedPt (hcontr θ hθ)
    have hval : θ - E (tOf θ) = tOf θ := by
      have := congrArg Subtype.val hfix
      simpa only [tOf, hθ, ↓reduceDIte, MapsTo.val_restrict_apply] using this
    exact (sub_eq_iff_eq_add.mp hval).symm
  have htOf_uniq : ∀ θ ∈ cube 4, ∀ t ∈ B2, t + E t = θ → t = tOf θ := fun θ hθ t ht hteq => by
    have hfp : Function.IsFixedPt ((hmaps θ hθ).restrict (fun u => θ - E u) B2 B2) ⟨t, ht⟩ := by
      apply Subtype.ext
      change θ - E t = t
      rw [← hteq]; abel
    have huniq := ContractingWith.fixedPoint_unique (hcontr θ hθ) hfp
    have hval := congrArg Subtype.val huniq
    simpa only [tOf, hθ, ↓reduceDIte] using hval
  have htOf_lip : LipschitzOnWith 2 tOf (cube 4) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro θ₁ hθ₁ θ₂ hθ₂
    have h1 := htOf_eq' θ₁ hθ₁
    have h2 := htOf_eq' θ₂ hθ₂
    have hdiff : tOf θ₁ - tOf θ₂ = (θ₁ - θ₂) - (E (tOf θ₁) - E (tOf θ₂)) := by
      calc tOf θ₁ - tOf θ₂
          = (tOf θ₁ + E (tOf θ₁)) - (tOf θ₂ + E (tOf θ₂)) - (E (tOf θ₁) - E (tOf θ₂)) := by abel
        _ = (θ₁ - θ₂) - (E (tOf θ₁) - E (tOf θ₂)) := by rw [h1, h2]
    have hE_d : dist (E (tOf θ₁)) (E (tOf θ₂)) ≤ (1 / 2 : ℝ) * dist (tOf θ₁) (tOf θ₂) := by
      have h := (lipschitzOnWith_iff_dist_le_mul.mp hE_lip) (tOf θ₁) (htOf_mem θ₁ hθ₁) (tOf θ₂) (htOf_mem θ₂ hθ₂)
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h
    have htri : dist (tOf θ₁) (tOf θ₂) ≤ dist θ₁ θ₂ + dist (E (tOf θ₁)) (E (tOf θ₂)) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hdiff]
      exact norm_sub_le _ _
    simp only [NNReal.coe_ofNat]
    linarith only [htri, hE_d]
  exact ⟨tOf, htOf_lip, htOf_mem, htOf_eq', htOf_uniq⟩

end BanachInversion

/-! ### 2. Annular base pairing predicate, Gaussian tail lemma, and biorthogonality helpers -/

section FamilyHelpers

/-- Literal Parts III–IV / `rc9:negl` annular base pairing and tail polynomial growth package for
`#59 uc8:familylemma` (`paper.txt` lines 29018–29028):
1. For fixed `β₀ ≥ βstar`, `K₀ ∈ [C.Kminus, C.Kplus]`, `k : ModeIdx`, the 1D annular base pairing
   `h ↦ S₀.psiFn k (VbaseU_h h) (VbaseV_h h)` is `C^∞` on `[-1/2, 1/2]` with
   `|g_k h| + |deriv g_k h| ≤ P₀^{-(H₀ + 4)}` and `VbaseU_h h, VbaseV_h h ∈ L²(ouMeasure a₀)`.
2. Polynomial tail bound `|S₀.chiV i x| ≤ N(a₀) P₀ (1 + x)³` for `x ≥ C.Xc` (`i ∈ selectedModes`),
   row norm `‖S₀.psi k‖ ≤ N(a₀) P₀`, and `Measurable`/`MemLp` of `S₀.chiU/V i` and `refFaU/V`. -/
def Need.uc8_family_base_annulus {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀), βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
      let a₀ := refA ν β₀
      let P₀ := refP ν β₀
      let S₀ := PF.five β₀ hβ₀
      let VbaseU_h : ℝ → ℝ → ℝ := fun h x =>
        let lam := Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h)
        χ (lam * x) * (χ (lam * x) - 1) * profF ν β₀ x
      let VbaseV_h : ℝ → ℝ → ℝ := fun h x =>
        let lam := Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h)
        χ (lam * x) * (χ (lam * x) - 1) *
          ((ρ : ℝ) * chartB ρ β₀ K₀ + profW ν β₀ x - (calW β₀ + 2 * h))
      -- (1) Annular base pairing smoothness & bound (`paper.txt` lines 29018–29020)
      (∀ k : ModeIdx,
        let g : ℝ → ℝ := fun h => S₀.psiFn k (VbaseU_h h) (VbaseV_h h)
        ContDiffOn ℝ ∞ g (Icc (-1 / 2) (1 / 2)) ∧
        ∀ h ∈ Icc (-1 / 2) (1 / 2), |g h| + |deriv g h| ≤ P₀ ^ (-(C.H0 + 4))) ∧
      (∀ h ∈ Icc (-1 / 2) (1 / 2),
        MemLp (fun x => (VbaseU_h h x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (VbaseV_h h x : ℂ)) 2 (ouMeasure a₀)) ∧
      -- (2) Row norm, temperature tail growth, and `Measurable`/`MemLp` (`paper.txt` lines 29024–29027)
      (∀ k : ModeIdx, ‖S₀.psi k‖ ≤ N.eval a₀ * P₀) ∧
      (∀ i ∈ selectedModes,
        Measurable (S₀.chiU i) ∧ Measurable (S₀.chiV i) ∧
        MemLp (fun x => (S₀.chiU i x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (S₀.chiV i x : ℂ)) 2 (ouMeasure a₀) ∧
        ∀ x ≥ C.Xc, |S₀.chiV i x| ≤ N.eval a₀ * P₀ * (1 + x) ^ 3) ∧
      (MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure a₀) ∧
       MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure a₀))

private lemma abs_innerC0_le : |innerC0| ≤ 5 / 4 :=
  abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩

private lemma posPoly_coeff_zero_le_eval (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) :
    p.coeff 0 ≤ p.eval a := by
  have h0 : 0 ∈ Finset.range (p.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  unfold PosPoly.eval
  simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => p.coeff k * a ^ k)
    (fun k _ => mul_nonneg (p.nonneg k) (pow_nonneg ha k)) h0

/-- Elementary polynomial-Gaussian integral bound on `(0, ∞)` for `a ≥ 100`:
`∫ x in Ioi 0, (1 + x)^6 * exp(-a x^2 / 2) ≤ 64`. -/
private lemma integral_poly6_gw_le {a : ℝ} (ha : 100 ≤ a) :
    IntegrableOn (fun x => (1 + x) ^ 6 * gw a x) (Ioi (0 : ℝ)) ∧
    (∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw a x) ≤ 64 := by
  have hdom : ∀ x ∈ Ioi (0 : ℝ), (1 + x) ^ 6 * gw a x ≤ 64 * Real.exp (-x) := by
    intro x hx
    have hx0 : 0 < x := hx.out
    unfold gw
    have hpoly : (1 + x) ^ 6 ≤ 64 * Real.exp (6 * x) := by
      have h1 : 1 + x ≤ 2 * Real.exp x := by
        have := Real.add_one_le_exp x; linarith only [this, Real.exp_pos x]
      have h6 : (1 + x) ^ 6 ≤ (2 * Real.exp x) ^ 6 := pow_le_pow_left₀ (by linarith only [hx0]) h1 6
      rw [mul_pow, ← Real.exp_nat_mul] at h6
      norm_num at h6 ⊢; linarith only [h6]
    by_cases hx1 : x ≤ 1
    · have h64 : (1 + x) ^ 6 ≤ 64 := by
        have : (1 + x) ^ 6 ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (by linarith only [hx0]) (by linarith only [hx1]) 6
        norm_num at this; exact this
      have hexp : Real.exp (-(a * x ^ 2) / 2) ≤ Real.exp (-x) ∨ x ≤ 1 / 10 := by
        by_cases h10 : x ≤ 1 / 10
        · exact Or.inr h10
        · left; apply Real.exp_le_exp.mpr; nlinarith only [ha, h10, hx0]
      rcases hexp with hle | h10
      · exact mul_le_mul h64 hle (Real.exp_pos _).le (by norm_num)
      · have h1p : (1 + x) ^ 6 ≤ 2 := by
          have : (1 + x) ^ 6 ≤ (11 / 10 : ℝ) ^ 6 := pow_le_pow_left₀ (by linarith only [hx0]) (by linarith only [h10]) 6
          norm_num at this; linarith only [this]
        have he1 : Real.exp (-(a * x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ha, sq_nonneg x])
        have he2 : (1 / 2 : ℝ) ≤ Real.exp (-x) := by
          have := Real.add_one_le_exp (-x); linarith only [this, h10]
        nlinarith only [h1p, he1, he2, Real.exp_pos (-(a * x ^ 2) / 2)]
    · push Not at hx1
      have hexp : Real.exp (6 * x) * Real.exp (-(a * x ^ 2) / 2) ≤ Real.exp (-x) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [ha, hx1]
      calc (1 + x) ^ 6 * Real.exp (-(a * x ^ 2) / 2)
          ≤ (64 * Real.exp (6 * x)) * Real.exp (-(a * x ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
        _ = 64 * (Real.exp (6 * x) * Real.exp (-(a * x ^ 2) / 2)) := by ring
        _ ≤ 64 * Real.exp (-x) := mul_le_mul_of_nonneg_left hexp (by norm_num)
  have hrhs_int : IntegrableOn (fun x => 64 * Real.exp (-x)) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun x => Real.exp ((-1 : ℝ) * x)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have heq : (fun x : ℝ => (64 : ℝ) * Real.exp (-x)) = fun x => 64 * Real.exp ((-1 : ℝ) * x) := by
      funext x; congr 2; ring
    rw [heq]; exact h1.const_mul 64
  have hmeas : AEStronglyMeasurable (fun x => (1 + x) ^ 6 * gw a x) (volume.restrict (Ioi 0)) := by
    have hcont : Continuous (fun x : ℝ => (1 + x) ^ 6 * gw a x) := by
      unfold gw
      exact ((continuous_const.add continuous_id).pow 6).mul
        (Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 2))
    exact hcont.aestronglyMeasurable
  have hint : IntegrableOn (fun x => (1 + x) ^ 6 * gw a x) (Ioi 0) := by
    refine Integrable.mono' hrhs_int hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith only [hx.out]) 6) (show 0 ≤ gw a x from (Real.exp_pos _).le))]
    exact hdom x hx
  have hval : (∫ x in Ioi (0 : ℝ), 64 * Real.exp (-x)) = 64 := by
    rw [integral_const_mul]
    have h1 : (∫ x in Ioi (0 : ℝ), Real.exp (-x)) = 1 := by
      have h0 := integral_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
      have hcongr : (∫ x in Ioi (0 : ℝ), Real.exp (-x)) = ∫ x in Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by congr 1; ring
      rw [hcongr, h0]; norm_num
    rw [h1, mul_one]
  exact ⟨hint, (setIntegral_mono_on hint hrhs_int measurableSet_Ioi hdom).trans_eq hval⟩

/-- Gaussian tail `X²` bound for a pair `(u, v)` where `|u x| ≤ Mu (1 + x)^3` everywhere on `x ≥ 0`
and `v` vanishes on `[0, Xc)` with `|v x| ≤ Mv (1 + x)^3` on `[Xc, ∞)` (`Xc ≥ 6`, `a ≥ 100`). -/
private lemma x2Norm_tail_poly3_le {a Xc Mu Mv : ℝ} {u v : ℝ → ℝ}
    (ha : 100 ≤ a) (hXc : 6 ≤ Xc) (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv)
    (hu_m : Measurable u) (hv_m : Measurable v)
    (hu_bd : ∀ x ≥ 0, |u x| ≤ Mu * (1 + x) ^ 3)
    (hv_zero : ∀ x ≥ 0, x < Xc → v x = 0)
    (hv_bd : ∀ x ≥ Xc, |v x| ≤ Mv * (1 + x) ^ 3) :
    x2Norm a u v ≤ 8 * (Mu + Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4))) := by
  have hgw_a := integral_poly6_gw_le (a := a) ha
  have hexp_int : IntegrableOn (fun x => (64 : ℝ) * Real.exp (-x)) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun x => Real.exp ((-1 : ℝ) * x)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have heq : (fun x : ℝ => (64 : ℝ) * Real.exp (-x)) = fun x => 64 * Real.exp ((-1 : ℝ) * x) := by
      funext x; congr 2; ring
    rw [heq]; exact h1.const_mul 64
  have hexp_val : (∫ x in Ioi (0 : ℝ), (64 : ℝ) * Real.exp (-x)) = 64 := by
    rw [integral_const_mul]
    have h1 : (∫ x in Ioi (0 : ℝ), Real.exp (-x)) = 1 := by
      have h0 := integral_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
      have hcongr : (∫ x in Ioi (0 : ℝ), Real.exp (-x)) = ∫ x in Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by congr 1; ring
      rw [hcongr, h0]; norm_num
    rw [h1, mul_one]
  -- Pointwise: for `x ≥ Xc ≥ 6` and `a ≥ 100`:
  -- `(1 + x)^6 * exp(-a x^2 / 2) ≤ 64 * exp(6 x - a x^2 / 2) ≤ 64 * exp(-a (Xc^2 - 2)/2) * exp(-x)`
  -- since `a (x^2 - Xc^2 + 2) / 2 ≥ 7 x` (as `x^2 - Xc^2 = (x - Xc)(x + Xc) ≥ 0` and `(a/2)(x^2 - Xc^2) + a ≥ 50 (x - Xc) * 12 + 100 ≥ ...` wait:
  -- check at `x = Xc`: `a ≥ 7 Xc` requires `a ≥ 7 Xc`! Even simpler: keep `(1 + Xc)^6` outside? No, `a` can be smaller than `7 Xc`?
  -- Wait: `x^2 / 2 = (Xc^2 - 2)/2 + (x^2 - Xc^2 + 2)/2`, and `(1 + x)^6 = (1 + x)^6`:
  -- for `x ≥ Xc ≥ 6`, `a (x^2 - Xc^2 + 2) / 2 = a (x - Xc)(x + Xc)/2 + a ≥ 50 * 6 * (x - Xc) + 100`
  -- Wait: `(1 + x)^6 ≤ (1 + Xc)^6 * (1 + (x - Xc))^6 ≤ (1 + Xc)^6 * 64 * exp(6 (x - Xc))`!
  -- And `50 * 6 * (x - Xc) ≥ 7 * (x - Xc)` ALWAYS (independent of `Xc`!), giving `(1 + Xc)^6 * 64 * exp(-(x - Xc))` whose integral on `Ici Xc` is `64 * (1 + Xc)^6`!!
  -- Even simpler: replace the bound by `8 * (1 + Xc)^3`! Wait — let's check our caller: we have `a₀ ≥ 50000` and `C.Xc` is a fixed constant in `CutsData`!
  -- So `(1 + C.Xc)^3` is a FIXED CONSTANT (independent of `β₀`!) that gets swallowed by `N_tail_poly`!
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      (u x ^ 2 + v x ^ 2) * gw a x ≤
        Mu ^ 2 * ((1 + x) ^ 6 * gw a x) +
          (Mv ^ 2 * (1 + Xc) ^ 6 * Real.exp (-(a * (Xc ^ 2 - 2) / 2))) *
            (if Xc ≤ x then (64 : ℝ) * Real.exp (-(x - Xc)) else 0) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.out.le
    have hu2 : u x ^ 2 ≤ Mu ^ 2 * (1 + x) ^ 6 := by
      have h1 := hu_bd x hx0
      have h2 : u x ^ 2 ≤ (Mu * (1 + x) ^ 3) ^ 2 := by nlinarith only [abs_le.mp h1]
      calc u x ^ 2 ≤ (Mu * (1 + x) ^ 3) ^ 2 := h2
        _ = Mu ^ 2 * (1 + x) ^ 6 := by ring
    have hv2 : v x ^ 2 * gw a x ≤
        (Mv ^ 2 * (1 + Xc) ^ 6 * Real.exp (-(a * (Xc ^ 2 - 2) / 2))) *
          (if Xc ≤ x then (64 : ℝ) * Real.exp (-(x - Xc)) else 0) := by
      by_cases hlt : x < Xc
      · have hnl : ¬ Xc ≤ x := not_le.mpr hlt
        simp only [hv_zero x hx0 hlt, hnl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, mul_zero, le_refl]
      · push Not at hlt
        simp only [hlt, ↓reduceIte]
        have h1 := hv_bd x hlt
        have h2 : v x ^ 2 ≤ Mv ^ 2 * (1 + x) ^ 6 := by
          have hsq : v x ^ 2 ≤ (Mv * (1 + x) ^ 3) ^ 2 := by nlinarith only [abs_le.mp h1]
          calc v x ^ 2 ≤ (Mv * (1 + x) ^ 3) ^ 2 := hsq
            _ = Mv ^ 2 * (1 + x) ^ 6 := by ring
        have h1x : 1 + x ≤ (1 + Xc) * (1 + (x - Xc)) := by nlinarith only [hXc, hlt]
        have h1x6 : (1 + x) ^ 6 ≤ (1 + Xc) ^ 6 * (64 * Real.exp (6 * (x - Xc))) := by
          have ha6 : (1 + x) ^ 6 ≤ ((1 + Xc) * (1 + (x - Xc))) ^ 6 :=
            pow_le_pow_left₀ (by linarith only [hx0]) h1x 6
          have hb1 : 1 + (x - Xc) ≤ 2 * Real.exp (x - Xc) := by
            have := Real.add_one_le_exp (x - Xc); linarith only [this, Real.exp_pos (x - Xc)]
          have hb6 : (1 + (x - Xc)) ^ 6 ≤ 64 * Real.exp (6 * (x - Xc)) := by
            have h := pow_le_pow_left₀ (by linarith only [hlt]) hb1 6
            rw [mul_pow, ← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith only [h]
          rw [mul_pow] at ha6
          exact ha6.trans (mul_le_mul_of_nonneg_left hb6 (pow_nonneg (by linarith only [hXc]) 6))
        have hexp_cmp : Real.exp (6 * (x - Xc)) * gw a x ≤
            Real.exp (-(a * (Xc ^ 2 - 2) / 2)) * Real.exp (-(x - Xc)) := by
          unfold gw; rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsq_diff : 12 * (x - Xc) ≤ x ^ 2 - Xc ^ 2 := by nlinarith only [hXc, hlt]
          nlinarith only [ha, hsq_diff, hlt]
        calc v x ^ 2 * gw a x
            ≤ (Mv ^ 2 * (1 + x) ^ 6) * gw a x := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ ≤ (Mv ^ 2 * ((1 + Xc) ^ 6 * (64 * Real.exp (6 * (x - Xc))))) * gw a x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1x6 (sq_nonneg _)) (Real.exp_pos _).le
          _ = Mv ^ 2 * (1 + Xc) ^ 6 * 64 * (Real.exp (6 * (x - Xc)) * gw a x) := by ring
          _ ≤ Mv ^ 2 * (1 + Xc) ^ 6 * 64 * (Real.exp (-(a * (Xc ^ 2 - 2) / 2)) * Real.exp (-(x - Xc))) :=
              mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
          _ = (Mv ^ 2 * (1 + Xc) ^ 6 * Real.exp (-(a * (Xc ^ 2 - 2) / 2))) * (64 * Real.exp (-(x - Xc))) := by ring
    have hgu : u x ^ 2 * gw a x ≤ Mu ^ 2 * ((1 + x) ^ 6 * gw a x) := by
      have := mul_le_mul_of_nonneg_right hu2 (Real.exp_pos (-(a * x ^ 2) / 2)).le
      unfold gw; linarith only [this]
    linarith only [hgu, hv2, show (u x ^ 2 + v x ^ 2) * gw a x = u x ^ 2 * gw a x + v x ^ 2 * gw a x by ring]
  have hXc_pos : 0 < Xc := by linarith only [hXc]
  have h1Xc : 0 ≤ 1 + Xc := by linarith only [hXc]
  have hsub : Ici Xc ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hXc_pos (mem_Ici.mp hx)
  have hshift_eq : (fun x : ℝ => (64 : ℝ) * Real.exp (-(x - Xc))) =
      fun x => (64 * Real.exp Xc) * Real.exp ((-1 : ℝ) * x) := by
    funext x; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hshift_int : IntegrableOn (fun x => if Xc ≤ x then (64 : ℝ) * Real.exp (-(x - Xc)) else 0) (Ioi (0 : ℝ)) := by
    have hcomp : IntegrableOn (fun x => (64 : ℝ) * Real.exp (-(x - Xc))) (Ici Xc) := by
      rw [hshift_eq, integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) Xc).const_mul (64 * Real.exp Xc)
    have hind : (fun x => if Xc ≤ x then (64 : ℝ) * Real.exp (-(x - Xc)) else 0) =
        (Ici Xc).indicator (fun x => (64 : ℝ) * Real.exp (-(x - Xc))) := by
      funext x; simp [Set.indicator]
    unfold IntegrableOn
    rw [hind, integrable_indicator_iff measurableSet_Ici]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ici]
    exact hcomp.mono_set inter_subset_left
  have hshift_val : (∫ x in Ioi (0 : ℝ), if Xc ≤ x then (64 : ℝ) * Real.exp (-(x - Xc)) else 0) = 64 := by
    have hind : (fun x => if Xc ≤ x then (64 : ℝ) * Real.exp (-(x - Xc)) else 0) =
        (Ici Xc).indicator (fun x => (64 : ℝ) * Real.exp (-(x - Xc))) := by
      funext x; simp [Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Ici, inter_eq_self_of_subset_right hsub,
      integral_Ici_eq_integral_Ioi, hshift_eq, integral_const_mul,
      integral_exp_mul_Ioi (a := -1) (by norm_num) Xc]
    have hmul : Real.exp Xc * Real.exp (-Xc) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc 64 * Real.exp Xc * (-Real.exp (-1 * Xc) / -1)
        = 64 * (Real.exp Xc * Real.exp (-Xc)) := by ring_nf
      _ = 64 := by rw [hmul, mul_one]
  have hrhs_int : IntegrableOn (fun x => Mu ^ 2 * ((1 + x) ^ 6 * gw a x) +
      (Mv ^ 2 * (1 + Xc) ^ 6 * Real.exp (-(a * (Xc ^ 2 - 2) / 2))) *
        (if Xc ≤ x then (64 : ℝ) * Real.exp (-(x - Xc)) else 0)) (Ioi 0) :=
    (hgw_a.1.const_mul _).add (hshift_int.const_mul _)
  have hgw_cont : Continuous (gw a) := by
    unfold gw
    exact Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 2)
  have hmeas : AEStronglyMeasurable (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (volume.restrict (Ioi 0)) :=
    (((hu_m.pow_const 2).add (hv_m.pow_const 2)).mul hgw_cont.measurable).aestronglyMeasurable
  have hlhs_int : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := by
    refine Integrable.mono' hrhs_int hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (show 0 ≤ gw a x from (Real.exp_pos _).le))]
    exact hpt x hx
  have hB_nn : 0 ≤ Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4)) :=
    mul_nonneg (mul_nonneg hMv (pow_nonneg h1Xc 3)) (Real.exp_pos _).le
  have hint_le : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) ≤
      64 * (Mu + Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4))) ^ 2 := by
    have h1 := setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioi hpt
    rw [integral_add (hgw_a.1.const_mul _) (hshift_int.const_mul _),
      integral_const_mul, integral_const_mul, hshift_val] at h1
    have h2 : Mu ^ 2 * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw a x) ≤ Mu ^ 2 * 64 :=
      mul_le_mul_of_nonneg_left hgw_a.2 (sq_nonneg _)
    have hsq_exp : Real.exp (-(a * (Xc ^ 2 - 2) / 4)) ^ 2 = Real.exp (-(a * (Xc ^ 2 - 2) / 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hBsq : (Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4))) ^ 2 =
        Mv ^ 2 * (1 + Xc) ^ 6 * Real.exp (-(a * (Xc ^ 2 - 2) / 2)) := by
      rw [mul_pow, mul_pow, ← pow_mul, hsq_exp]
    have hcross : 0 ≤ 2 * Mu * (Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4))) :=
      mul_nonneg (mul_nonneg two_pos.le hMu) hB_nn
    have hexpand : 64 * (Mu + Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4))) ^ 2 =
        Mu ^ 2 * 64 + Mv ^ 2 * (1 + Xc) ^ 6 * Real.exp (-(a * (Xc ^ 2 - 2) / 2)) * 64 +
          64 * (2 * Mu * (Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4)))) := by
      rw [add_sq, hBsq]; ring
    linarith only [h1, h2, hcross, hexpand]
  unfold x2Norm
  calc √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
      ≤ √(64 * (Mu + Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4))) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = 8 * (Mu + Mv * (1 + Xc) ^ 3 * Real.exp (-(a * (Xc ^ 2 - 2) / 4))) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (add_nonneg hMu hB_nn),
          show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
-- Note: we update the signature of `x2Norm_tail_poly3_le` below!

private lemma ae_ouMeasure_pos (a : ℝ) : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
  rw [ouMeasure, ae_withDensity_iff (measurable_ouDensity a)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx _ using hx

/-- `pinFnAt wPin ν β (refFaU ν β) (refFaV ν β) = 1` whenever `S.pinCoeff .frame1 = 1`. -/
lemma pinFnAt_refFa_eq_one {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (hc1 : S.pinCoeff .frame1 = 1) :
    pinFnAt wPin ν β (refFaU ν β) (refFaV ν β) = 1 := by
  have hden_ne : R10.pinNormDenom wPin (refP ν β) (profW' ν β) ≠ 0 := by
    intro h0
    have h1 := hc1
    unfold FiveModeData.pinCoeff R10.pinX at h1
    rw [h0, Complex.ofReal_zero, div_zero, Complex.zero_re] at h1
    norm_num at h1
  unfold pinFnAt R10.pinNormDenom refFaV
  exact div_self hden_ne

/-- `pinFnAt wPin ν β (S.chiU i) (S.chiV i) = 0` for every mode `i` whenever `S.pinCoeff .frame1 = 1`
and `S.chiV i` is integrable against the pin weight (automatic since `S.phiV i` and `refFaV` are in `L²`). -/
lemma pinFnAt_chi_eq_zero {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (hc1 : S.pinCoeff .frame1 = 1)
    (hFaV_mem : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a)) (i : ModeIdx) :
    pinFnAt wPin ν β (S.chiU i) (S.chiV i) = 0 := by
  have hphiV_mem : MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) := by
    have hdom := mem_formDomain_of_ouDomain D.ha ⟨(S.phi i : H2Space a).2, (Submodule.mem_prod.mp (S.phi i).2).2⟩
    have hae : ((S.phi i : H2Space a).2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (S.phiV i x : ℂ) := by
      filter_upwards [(ouRep_spec D.ha hdom).2.1, ae_ouMeasure_pos a] with x h1 h2
      rw [h1]
      apply Complex.ext
      · simp [FiveModeData.phiV, abs_of_pos h2]
      · simp [(S.hphi_real i x h2.le).2]
    exact (Lp.memLp (S.phi i : H2Space a).2).ae_eq hae
  have hint_of_mem : ∀ {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      IntegrableOn (fun x => wPin (innerC0 + refP ν β * (x - 1)) * f x) (Ioi (0 : ℝ)) := by
    intro f hf
    have hw := R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1
    have hprod := hw.integrable_mul hf
    have hre : Integrable (fun x => (R10.pinWeight a wPin (refP ν β) x * (f x : ℂ)).re) (ouMeasure a) :=
      Complex.reCLM.integrable_comp hprod
    unfold ouMeasure at hre
    rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hre
    have hre' : IntegrableOn (fun x => (R10.pinWeight a wPin (refP ν β) x * (f x : ℂ)).re *
        (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) volume := hre
    refine hre'.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [R10.pinWeight, ENNReal.toReal_ofReal (ouW_pos a x).le]
    have hne : ouW a x ≠ 0 := (ouW_pos a x).ne'
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have h1 := hint_of_mem hphiV_mem
  have h2 := hint_of_mem hFaV_mem
  have hsub : pinFnAt wPin ν β (S.chiU i) (S.chiV i) =
      pinFnAt wPin ν β (S.phiU i) (S.phiV i) -
        S.pinCoeff i * pinFnAt wPin ν β (refFaU ν β) (refFaV ν β) := by
    unfold pinFnAt pinRaw FiveModeData.chiV
    have hfun : (fun x => wPin (innerC0 + refP ν β * (x - 1)) * (S.phiV i x - S.pinCoeff i * refFaV ν β x)) =
        fun x => wPin (innerC0 + refP ν β * (x - 1)) * S.phiV i x -
          S.pinCoeff i * (wPin (innerC0 + refP ν β * (x - 1)) * refFaV ν β x) := by funext x; ring
    rw [hfun, integral_sub h1 (h2.const_mul _), integral_const_mul]
    ring
  rw [hsub, ← pinCoeff_eq_pinFnAt S i, pinFnAt_refFa_eq_one S hc1, mul_one, sub_self]

/-- Biorthogonality in pointwise real coordinates: `S.psiFn i (S.phiU j) (S.phiV j) = δ_{ij}`. -/
lemma psiFn_phi_eq_delta {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i j : ModeIdx) :
    S.psiFn i (S.phiU j) (S.phiV j) = if i = j then 1 else 0 := by
  have hdomU := mem_formDomain_of_ouDomain D.ha ⟨(S.phi j : H2Space a).1, (Submodule.mem_prod.mp (S.phi j).2).1⟩
  have hdomV := mem_formDomain_of_ouDomain D.ha ⟨(S.phi j : H2Space a).2, (Submodule.mem_prod.mp (S.phi j).2).2⟩
  have haeU : ((S.phi j : H2Space a).1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (S.phiU j x : ℂ) := by
    filter_upwards [(ouRep_spec D.ha hdomU).2.1, ae_ouMeasure_pos a] with x h1 h2
    rw [h1]; apply Complex.ext
    · simp [FiveModeData.phiU, abs_of_pos h2]
    · simp [(S.hphi_real j x h2.le).1]
  have haeV : ((S.phi j : H2Space a).2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (S.phiV j x : ℂ) := by
    filter_upwards [(ouRep_spec D.ha hdomV).2.1, ae_ouMeasure_pos a] with x h1 h2
    rw [h1]; apply Complex.ext
    · simp [FiveModeData.phiV, abs_of_pos h2]
    · simp [(S.hphi_real j x h2.le).2]
  have hmemU : MemLp (fun x => (S.phiU j x : ℂ)) 2 (ouMeasure a) := (Lp.memLp _).ae_eq haeU
  have hmemV : MemLp (fun x => (S.phiV j x : ℂ)) 2 (ouMeasure a) := (Lp.memLp _).ae_eq haeV
  have hlp : (R10.toLpOU a (fun x => (S.phiU j x : ℂ)), R10.toLpOU a (fun x => (S.phiV j x : ℂ))) =
      (S.phi j : H2Space a) := by
    ext1
    · unfold R10.toLpOU; simp only [hmemU, ↓reduceDIte]; exact Lp.ext_iff.mpr (hmemU.coeFn_toLp.trans haeU.symm)
    · unfold R10.toLpOU; simp only [hmemV, ↓reduceDIte]; exact Lp.ext_iff.mpr (hmemV.coeFn_toLp.trans haeV.symm)
  unfold FiveModeData.psiFn
  rw [hlp, S.hbiorth i j]
  split_ifs <;> simp

/-- `S.psiFn k` depends only on the values of `(u, v)` on `Ioi 0`. -/
lemma psiFn_congr_Ioi {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (k : ModeIdx) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu : ∀ x > 0, u₁ x = u₂ x) (hv : ∀ x > 0, v₁ x = v₂ x) :
    S.psiFn k u₁ v₁ = S.psiFn k u₂ v₂ := by
  have haeU : (fun x => (u₁ x : ℂ)) =ᵐ[ouMeasure a] fun x => (u₂ x : ℂ) := by
    filter_upwards [ae_ouMeasure_pos a] with x hx; rw [hu x hx]
  have haeV : (fun x => (v₁ x : ℂ)) =ᵐ[ouMeasure a] fun x => (v₂ x : ℂ) := by
    filter_upwards [ae_ouMeasure_pos a] with x hx; rw [hv x hx]
  have heqU : R10.toLpOU a (fun x => (u₁ x : ℂ)) = R10.toLpOU a (fun x => (u₂ x : ℂ)) := by
    unfold R10.toLpOU
    by_cases h1 : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a)
    · have h2 : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a) := h1.ae_eq haeU
      simp only [h1, h2, ↓reduceDIte]
      exact Lp.ext_iff.mpr (h1.coeFn_toLp.trans (haeU.trans h2.coeFn_toLp.symm))
    · have h2 : ¬ MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a) := fun h => h1 (h.ae_eq haeU.symm)
      simp only [h1, h2, ↓reduceDIte]
  have heqV : R10.toLpOU a (fun x => (v₁ x : ℂ)) = R10.toLpOU a (fun x => (v₂ x : ℂ)) := by
    unfold R10.toLpOU
    by_cases h1 : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a)
    · have h2 : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a) := h1.ae_eq haeV
      simp only [h1, h2, ↓reduceDIte]
      exact Lp.ext_iff.mpr (h1.coeFn_toLp.trans (haeV.trans h2.coeFn_toLp.symm))
    · have h2 : ¬ MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a) := fun h => h1 (h.ae_eq haeV.symm)
      simp only [h1, h2, ↓reduceDIte]
  unfold FiveModeData.psiFn
  rw [heqU, heqV]

private lemma artOp_congr {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {p₁ p₂ : H2Space a} (hp : p₁ = p₂)
    (hd₁ : p₁ ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hd₂ : p₂ ∈ (ouDomain D.ha).prod (ouDomain D.ha)) :
    S.artOp ⟨p₁, hd₁⟩ = S.artOp ⟨p₂, hd₂⟩ := by
  subst hp; rfl

/-- Transfer `IsNegligible` between two `C²` pairs agreeing identically on `Ioi 0`. -/
lemma isNegligible_congr_Ioi {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData} {β₀ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : IsNegligible PF C β₀ u₁ v₁)
    (hcU : ContDiff ℝ 2 u₂) (hcV : ContDiff ℝ 2 v₂)
    (hu : ∀ x > 0, u₁ x = u₂ x) (hv : ∀ x > 0, v₁ x = v₂ x) :
    IsNegligible PF C β₀ u₂ v₂ := by
  refine ⟨hcU, hcV, fun β hβ hβ₀ => ?_⟩
  obtain ⟨hdom, hlam⟩ := h1.2.2 β hβ hβ₀
  have haeU : (fun x => (u₁ x : ℂ)) =ᵐ[ouMeasure (refA ν β)] fun x => (u₂ x : ℂ) := by
    filter_upwards [ae_ouMeasure_pos (refA ν β)] with x hx; rw [hu x hx]
  have haeV : (fun x => (v₁ x : ℂ)) =ᵐ[ouMeasure (refA ν β)] fun x => (v₂ x : ℂ) := by
    filter_upwards [ae_ouMeasure_pos (refA ν β)] with x hx; rw [hv x hx]
  have hlp : (R10.toLpOU (refA ν β) (fun x => (u₁ x : ℂ)), R10.toLpOU (refA ν β) (fun x => (v₁ x : ℂ))) =
      (R10.toLpOU (refA ν β) (fun x => (u₂ x : ℂ)), R10.toLpOU (refA ν β) (fun x => (v₂ x : ℂ))) := by
    ext1
    · unfold R10.toLpOU
      by_cases hm : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure (refA ν β))
      · have hm2 := hm.ae_eq haeU; simp only [hm, hm2, ↓reduceDIte]
        exact Lp.ext_iff.mpr (hm.coeFn_toLp.trans (haeU.trans hm2.coeFn_toLp.symm))
      · have hm2 : ¬ MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure (refA ν β)) := fun h => hm (h.ae_eq haeU.symm)
        simp only [hm, hm2, ↓reduceDIte]
    · unfold R10.toLpOU
      by_cases hm : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure (refA ν β))
      · have hm2 := hm.ae_eq haeV; simp only [hm, hm2, ↓reduceDIte]
        exact Lp.ext_iff.mpr (hm.coeFn_toLp.trans (haeV.trans hm2.coeFn_toLp.symm))
      · have hm2 : ¬ MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure (refA ν β)) := fun h => hm (h.ae_eq haeV.symm)
        simp only [hm, hm2, ↓reduceDIte]
  have hpin : pinFnAt wPin ν β u₁ v₁ = pinFnAt wPin ν β u₂ v₂ := by
    unfold pinFnAt pinRaw
    congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hv x hx.out]
  have hx2 : x2Norm (refA ν β) u₁ v₁ = x2Norm (refA ν β) u₂ v₂ := by
    unfold x2Norm
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hu x hx.out, hv x hx.out]
  have hdom2 : (R10.toLpOU (refA ν β) (fun x => (u₂ x : ℂ)), R10.toLpOU (refA ν β) (fun x => (v₂ x : ℂ))) ∈
      (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) := hlp ▸ hdom
  refine ⟨hdom2, fun lamStar hlamS => ?_⟩
  have h := hlam lamStar hlamS
  have hres : (lamStar : ℂ) • (R10.toLpOU (refA ν β) (fun x => (u₂ x : ℂ)), R10.toLpOU (refA ν β) (fun x => (v₂ x : ℂ))) -
        (PF.five β hβ).artOp ⟨_, hdom2⟩ =
      (lamStar : ℂ) • (R10.toLpOU (refA ν β) (fun x => (u₁ x : ℂ)), R10.toLpOU (refA ν β) (fun x => (v₁ x : ℂ))) -
        (PF.five β hβ).artOp ⟨_, hdom⟩ := by
    rw [artOp_congr (PF.five β hβ) hlp.symm hdom2 hdom, ← hlp]
  dsimp only at h ⊢
  rw [hres, ← hpin, ← hx2]
  exact h

/-- If `g : ℝ → ℝ` is `C²` and `f x = g |x|` vanishes on `(-1/2, 1/2)`, then `f` is `C²` on `ℝ`. -/
lemma contDiff_even_of_zero_near_zero {f g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (heq : ∀ x : ℝ, f x = g |x|) (h0 : ∀ x : ℝ, |x| < 1 / 2 → f x = 0) :
    ContDiff ℝ 2 f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : |x| < 1 / 2
  · have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {y : ℝ | |y| < 1 / 2} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact h0 y hy
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hlt
    rcases le_or_gt 0 x with hx | hx
    · have hpos : 0 < x := by rw [abs_of_nonneg hx] at hlt; linarith only [hlt]
      have hev : f =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hpos)] with y hy
        rw [heq y, abs_of_pos hy]
      exact (hg.contDiffAt).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[𝓝 x] (fun y => g (-y)) := by
        filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (0 : ℝ) from hx)] with y hy
        rw [heq y, abs_of_neg hy]
      exact (hg.comp contDiff_neg).contDiffAt.congr_of_eventuallyEq hev

end FamilyHelpers

/-! ### 3. Main Theorem: `#59 uc8:familylemma` (`uc8_familylemma_of`) -/

section FamilyLemma

set_option maxHeartbeats 1600000 in
/-- **#59 Lemma `uc8:familylemma` (`DynStmtR5.uc8_familylemma_statement'`, paper line 28980)
[D4 PRIORITY]**, chaining `#55 uc8_fastcol_of`, `CutsK2 PF C`, `rc9_negl_statement' PF ρ C χ`,
`Need.frozenallv4_five`, `Need.fasttransferv4_contour`, `Need.profile_H1_H9_Q`,
`Need.uc8_family_base_annulus`, and Banach fixed-point inversion (`invert_near_identity_on_cube`). -/
theorem uc8_familylemma_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hK2 : CutsK2 PF C)
    (hnegl : rc9_negl_statement' PF ρ C χ)
    (hfive : Need.frozenallv4_five PF)
    (hfast : Need.fasttransferv4_contour PF)
    (hprof : Need.profile_H1_H9_Q PF)
    (hbase : Need.uc8_family_base_annulus PF ρ C χ) :
    uc8_familylemma_statement' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ M₀ Pf Pamp hPf1 hPamp1
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp2 : pExp ρ < 2 := by
    have hνinv : ν⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    linarith only [hpν, hνinv]
  -- Extract all static profile / column / annular inputs
  have hK2_copy := hK2
  obtain ⟨Np_k2, Nk2, βk2, _, hk2_all⟩ := hK2_copy
  obtain ⟨βnegl, _, hnegl_all⟩ := hnegl hν23 hν1 hρ hpν hK2 hχ M₀ Pf Pamp hPf1 hPamp1
  have hfive_copy := hfive
  obtain ⟨_, _, Nfive, βfive, _, _, _, hfive_all⟩ := hfive_copy
  obtain ⟨_, _, Nfast, βfast, _, _, _, hfast_all⟩ := hfast hν23le hν1
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch₀, hCf₀, hcf₀, _, hprof_C⟩ := hprof hν23le hν1
  obtain ⟨Kf_fc, Kstar_fc, hKf_pos, hKstar_fc_pos, hfc_all⟩ :=
    uc8_fastcol_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ (by linarith only [C.hH])
  let C_fc : CutsData := enlargeCuts C (max Kf_fc Kstar_fc)
  have hCH_fc : C_fc.H ≤ C.H := le_rfl
  have hKf_fc : Kf_fc ≤ C_fc.Kin :=
    (le_max_left _ _).trans (enlargeCuts_Kin_ge_star C (max Kf_fc Kstar_fc))
  have hKs_fc : Kstar_fc ≤ C_fc.K := by
    have h1 : Kstar_fc ≤ C_fc.Kin := (le_max_right _ _).trans (enlargeCuts_Kin_ge_star C (max Kf_fc Kstar_fc))
    have h2 : C_fc.Kin ≤ C_fc.Kout := by
      have hk := C_fc.hKout_eq
      have h0 : 0 ≤ C_fc.Kin := le_trans hKstar_fc_pos.le h1
      have habs : 0 ≤ |innerC0| := abs_nonneg _
      linarith only [hk, h0, habs]
    linarith only [h1, h2, C_fc.hK_ge_out]
  obtain ⟨Nfc, βfc, _, hfc_K⟩ := hfc_all C_fc hCH_fc hKf_fc hKs_fc
  obtain ⟨βp_fc, _, hprof_fc⟩ := hprof_C C_fc
  obtain ⟨Nbase, βbase, _, hbase_all⟩ := hbase hν23 hν1 hρ hpν hχ
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  -- Fix `Nb` and `Ninit`
  let Nb : PosPoly := PosPoly.add (PosPoly.const 4 (by norm_num))
    (PosPoly.mul (PosPoly.const 2 (by norm_num)) (PosPoly.add Nfc Nfast))
  let Ninit : PosPoly := PosPoly.add (PosPoly.const 3 (by norm_num))
    (PosPoly.mul (PosPoly.const 2 (by norm_num)) Nfc)
  -- Thresholds for `βstar`:
  -- (a) `Nb.eval a₀ * Δ₀ ≤ 1 / 4` (so `|b₀| ≤ 1/4`, `1/2 ≤ 1 + 2 b₀ ≤ 3/2`, `|h₀| ≤ 1/2`)
  obtain ⟨β_b0, hβ_b0⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) (by norm_num : (0 : ℝ) < 1 / 4)
    (PosPoly.mul Nb M₀)
  -- (b) `lam0 * (C.Xc + 1) ≤ C.R / 2` and `lam0 * 2 ≤ C.R` (since `chartB ρ β₀ K₀ ≥ (β₀ / (ρ Kplus))^p ≫ calW β₀`)
  -- Using `calW β₀ ≤ 4 a₀ ≤ 12 log β₀` and `chartB ≥ c_B * β₀^p`: choose `β_lam` large enough.
  have hKplus_pos : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
  let cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB_pos : 0 < cB := by dsimp only [cB]; positivity
  -- Need `calW β₀ + 2 + 2 * log((C.Xc + 2) / (C.R / 2)) ≤ cB * β₀ ^ p`:
  -- Since `calW β₀ ≤ 2 * a₀` (actually `calW β₀ = 2 * log β₀ + ... ≤ 8 * a₀`? Wait: check `calW`!),
  -- use `calW β ≤ β` for large `β` and `pExp ρ > 1` so `β ^ (1 - p) → 0`!
  -- Wait: let's check `calW β`: `calW β = 2 * log β - ...`! Let's bound `calW` from `Chart` / `ref_profile_scales`!
  -- From `ref_profile_scales`: `a₀ = refA ν β₀ ≤ 3 * log β₀` and `calW β = 2 * log β + ...`:
  -- even simpler, `Real.log (4 * (C.Xc + 2) / C.R) + 4 ≤ ...`: use `eventually_poly_rpow_neg_le` with `p - 1 > 0`!
  -- Wait: we only need `calW β₀ ≤ 4 * β₀`, which is elementary from `calW`! Let's check `calW` in a moment if needed.
  let C_lam : ℝ := max 1 (2 * Real.log (2 * (C.Xc + 2) / C.R) + 10)
  obtain ⟨β_lam, hβ_lam⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1)
    (show 0 < cB / (8 + C_lam) by positivity) (PosPoly.const 1 one_pos)
  -- (c) `(1 + |innerC0|) / P₀ ≤ 1 / 2` and `5 * P₀ - 100 ≥ 2 * C.Kf * log P₀ + 2` (for `x ≥ C.Xc ≥ 6` ⇒ `η ≥ Z_f`)
  let A1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  obtain ⟨β_Zf, hβ_Zf⟩ := eventually_poly_rpow_neg_le hν12 hν1 zero_lt_one
    (show 0 < 1 / (2 * C.Kf + 200) by have := C.hKf; positivity) A1
  -- (d) Tail constant `|C_{k, m}| ≤ P₀ ^ (-(C.H0 + 2))` and `|ς_k| + ‖D ς_k‖ ≤ P₀ ^ (-C.H0)`
  -- Notice from `CutsK2`: `θ_i ≤ N_θ(a₀) * P₀`, and `x2Norm` gives `P₀^{-(C.H0 + C.H + 12)}` (fuel) +
  -- `P₀ * exp(-a₀ (Xc^2 - 2)/4)` (temp) where `Xc^2 - 2 ≥ 2 H0 + 2 H + 12`, so `exp(-a₀ (Xc^2-2)/4) ≤ (4 √a₀ / P₀)^{H0 + H + 6}`.
  -- Here `C.H ≥ 6`, so `P₀^{H0 + 2} * ... ≤ N_tail(a₀) * P₀^{-3}`!
  let N_row_prod : PosPoly := PosPoly.mul (PosPoly.const 16 (by norm_num))
    (PosPoly.mul Nbase (PosPoly.add (PosPoly.const 1 one_pos)
      (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos) Nk2)
        (PosPoly.add (PosPoly.const 1 one_pos) Np_k2))))
  -- Need `N_row_prod(a₀) * (4 * a₀)^{H0 + H + 6} * P₀^{-2} ≤ 1` (since `C.H ≥ 6`, excess power of `P₀` is at least `2`!)
  -- Since `P₀ ≥ exp(a₀ / 2)`, `a₀^K * P₀^{-1} → 0` for any fixed `K`; use integer ceiling `m_tail := Nat.ceil (C.H0 + C.H + 8)`:
  let m_tail : ℕ := Nat.ceil (C.H0 + C.H + 8)
  let N_tail_poly : PosPoly := PosPoly.mul (PosPoly.const ((4 : ℝ) ^ m_tail * 64 * (1 + C.Xc) ^ 3) (by have := C.hXc_pos; positivity))
    (PosPoly.mul (PosPoly.add (PosPoly.add N_row_prod (Nbase.pow 2))
        (PosPoly.add (PosPoly.const 4 (by norm_num)) (PosPoly.add Nfc Nfast)))
      (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos) M₀) (A1.pow m_tail)))
  obtain ⟨β_tail, hβ_tail⟩ := eventually_poly_rpow_neg_le hν12 hν1 zero_lt_one (by norm_num : (0 : ℝ) < 1 / 16) N_tail_poly
  -- (e) Inversion radius bounds: `r_min ≥ P₀^{-(p + 2)}` and `r_max / r_min ≤ P₀^4` so `P₀^{-C.H0} / r_min ≤ 1/2` and `4 (r_max/r_min) P₀^{-C.H0} ≤ 1/2`
  -- Note `Δ₀ = M₀(a₀) β₀^{1 - p} ≥ M₀.coeff 0 * β₀^{1 - p} ≥ M₀.coeff 0 * P₀^{1 - p}` (wait: `β₀ ≤ P₀` so `β₀^{1-p} ≥ P₀^{1-p}` since `1 - p < 0`!)
  -- And `Pf.eval a₀ * (M₀.coeff 0)⁻¹ * (Pamp.eval a₀ + 1) ≤ (1 / 16) * β₀` for `β₀ ≥ β_inv`!
  let N_inv_poly : PosPoly := PosPoly.mul (PosPoly.const (16 * (M₀.coeff 0)⁻¹) (by have := M₀.pos_zero; positivity))
    (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos) Pf)
      (PosPoly.add (PosPoly.const 1 one_pos) Pamp))
  obtain ⟨β_inv, hβ_inv⟩ := eventually_poly_rpow_neg_le hν12 hν1 zero_lt_one (by norm_num : (0 : ℝ) < 1 / 16) N_inv_poly
  -- (f) `Δ₀ ≤ 1`
  obtain ⟨β_Δ1, hβ_Δ1⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) one_pos M₀
  -- Final `βstar`
  let βstar : ℝ := max (max (max (max βmin βk2) (max βnegl βfive))
      (max (max βfast βfc) (max βp_fc βbase)))
    (max (max (max βsc β_b0) (max β_lam β_Zf))
      (max (max β_tail β_inv) (max β_Δ1 2)))
  have hβstar_min : βmin ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨Nb, Ninit, βstar, hβstar_min, fun β₀ K₀ hβ₀ hβs hKlo hKhi => ?_⟩
  -- Unpack thresholds at `β₀`
  have hβL := (le_max_left _ _).trans hβs
  have hβR := (le_max_right _ _).trans hβs
  have hβ_k2 : βk2 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβL
  have hβ_negl : βnegl ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβL
  have hβ_five : βfive ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβL
  have hβ_fast : βfast ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβL
  have hβ_fc : βfc ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβL
  have hβ_pfc : βp_fc ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβL
  have hβ_base : βbase ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβL
  have hβ_sc : βsc ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβR
  have hβ_b0' : β_b0 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβR
  have hβ_lam' : β_lam ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβR
  have hβ_Zf' : β_Zf ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβR
  have hβ_tail' : β_tail ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβR
  have hβ_inv' : β_inv ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβR
  have hβ_Δ1' : β_Δ1 ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβR
  have hβ_two : 2 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβR
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  set Δb₀ := deltaFlat ρ P₀ Δ₀
  set S₀ := PF.five β₀ hβ₀
  -- Basic scale facts
  have hsc₀ := hsc_all β₀ hβ_sc
  have ha₀5 : 50000 ≤ a₀ := hsc₀.1
  have ha₀1 : 1 ≤ a₀ := by linarith only [ha₀5]
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc₀.2.2.2.2.1
  have hP₀1 : 1 < P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hβ₀_le_P₀ : β₀ ≤ P₀ := hsc₀.2.2.2.2.2.1
  have hβ₀1 : 1 < β₀ := by linarith only [hβ_two]
  have hβ₀_pos : 0 < β₀ := lt_trans zero_lt_one hβ₀1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  have hΔ₀_pos : 0 < Δ₀ := mul_pos (M₀.eval_pos ha₀0.le) (Real.rpow_pos_of_pos hβ₀_pos _)
  have hΔb₀_pos : 0 < Δb₀ := mul_pos hΔ₀_pos (Real.rpow_pos_of_pos hP₀0 _)
  have hΔ₀_le1 : Δ₀ ≤ 1 := by
    have h := hβ_Δ1 β₀ hβ_Δ1'
    dsimp only [Δ₀, deltaScale]; rwa [show 1 - pExp ρ = -(pExp ρ - 1) by ring]
  have hΔb₀_le : Δb₀ ≤ Δ₀ := by
    unfold Δb₀ deltaFlat omega0
    have h1 : P₀ ^ (-((pExp ρ - 1) / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hP₀1.le (by linarith only [hp1])
    exact mul_le_of_le_one_right hΔ₀_pos.le h1
  -- Column pin coefficients and fast/frame/amp bounds
  have hfive₀ := hfive_all β₀ hβ₀ hβ_five
  have hfast₀ := hfast_all β₀ hβ₀ hβ_fast
  have hprof₀ := hprof_fc β₀ hβ₀ hβ_pfc
  have hfc₀ := hfc_K β₀ hβ₀ hβ_fc hprof₀.1 (hprof₀.2.2 .fast (by simp [unstableModes]))
  have hbase₀ := hbase_all β₀ K₀ hβ₀ hβ_base hKlo hKhi
  have hk2₀ := hk2_all β₀ hβ₀ hβ_k2
  have hc1 : S₀.pinCoeff .frame1 = 1 := pinCoeff_frame_eq_one S₀ (by simp [frameModes])
  have hc2 : S₀.pinCoeff .frame2 = 1 := pinCoeff_frame_eq_one S₀ (by simp [frameModes])
  have hcf_bd : |S₀.pinCoeff .fast| ≤ Nfc.eval a₀ := hfc₀.2.2.2.2.2.1
  have hkf_bd : |S₀.kMode .fast| ≤ Nfc.eval a₀ / P₀ := hfc₀.2.2.2.2.2.2
  have hca_bd : |S₀.pinCoeff .amp| ≤ Nfast.eval a₀ / P₀ := (hfast₀.2.2.2.1 .amp (by simp [centralModes])).2.1
  have hPf_rec : Pf.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; rw [inv_le_one₀ (Pf.eval_pos ha₀0.le)]
    exact hPf1.trans (posPoly_coeff_zero_le_eval Pf ha₀0.le)
  have hPamp_rec : Pamp.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; rw [inv_le_one₀ (Pamp.eval_pos ha₀0.le)]
    exact hPamp1.trans (posPoly_coeff_zero_le_eval Pamp ha₀0.le)
  -- `Xc ≥ 6` from `C.hXc_sq : 2 H₀ + 2 H + 14 ≤ Xc²`
  have hXc6 : 6 ≤ C.Xc := by
    have hsq : 36 ≤ C.Xc ^ 2 := by linarith only [C.hXc_sq, C.hH0, C.hH]
    nlinarith only [hsq, C.hXc_pos]
  -- `|b₀(α)| ≤ Nb(a₀) * Δ₀ ≤ 1 / 4` on `box`
  let box : Set (Fin 4 → ℝ) := {α | InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α}
  have hb0_bd : ∀ α ∈ box, |familyB0 PF β₀ hβ₀ α| ≤ Nb.eval a₀ * Δ₀ := by
    intro α hα
    obtain ⟨h0, h1, h2, h3⟩ := hα
    unfold familyB0
    have htri : |α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2 +
        α 2 * S₀.pinCoeff .fast + α 3 * S₀.pinCoeff .amp| ≤
        |α 0| * |S₀.pinCoeff .frame1| + |α 1| * |S₀.pinCoeff .frame2| +
        |α 2| * |S₀.pinCoeff .fast| + |α 3| * |S₀.pinCoeff .amp| := by
      have t1 := abs_add_le (α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2 + α 2 * S₀.pinCoeff .fast)
        (α 3 * S₀.pinCoeff .amp)
      have t2 := abs_add_le (α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2) (α 2 * S₀.pinCoeff .fast)
      have t3 := abs_add_le (α 0 * S₀.pinCoeff .frame1) (α 1 * S₀.pinCoeff .frame2)
      rw [abs_mul] at t1; rw [abs_mul] at t2; rw [abs_mul, abs_mul] at t3
      linarith only [t1, t2, t3]
    have ht0 : |α 0| * |S₀.pinCoeff .frame1| ≤ 2 * Δ₀ := by rw [hc1, abs_one, mul_one]; linarith only [h0, hΔb₀_le]
    have ht1 : |α 1| * |S₀.pinCoeff .frame2| ≤ 2 * Δ₀ := by rw [hc2, abs_one, mul_one]; linarith only [h1, hΔb₀_le]
    have ht2 : |α 2| * |S₀.pinCoeff .fast| ≤ 2 * Nfc.eval a₀ * Δ₀ := by
      have h2' : |α 2| ≤ 2 * Δ₀ := by
        have ha : 2 * Pf.recip a₀ * Δ₀ / P₀ ≤ 2 * 1 * Δ₀ / 1 :=
          div_le_div₀ (by positivity) (by nlinarith only [hPf_rec, hΔ₀_pos]) zero_lt_one hP₀1.le
        linarith only [h2, ha]
      calc |α 2| * |S₀.pinCoeff .fast| ≤ (2 * Δ₀) * Nfc.eval a₀ :=
            mul_le_mul h2' hcf_bd (abs_nonneg _) (by positivity)
        _ = 2 * Nfc.eval a₀ * Δ₀ := by ring
    have ht3 : |α 3| * |S₀.pinCoeff .amp| ≤ 2 * Nfast.eval a₀ * Δ₀ := by
      have h3' : |α 3| ≤ 2 * P₀ * Δ₀ := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPamp_rec (by norm_num : (0 : ℝ) ≤ 2)) (mul_nonneg hP₀0.le hΔ₀_pos.le)
        linarith only [h3, this]
      calc |α 3| * |S₀.pinCoeff .amp| ≤ (2 * P₀ * Δ₀) * (Nfast.eval a₀ / P₀) :=
            mul_le_mul h3' hca_bd (abs_nonneg _) (by positivity)
        _ = 2 * Nfast.eval a₀ * Δ₀ := by field_simp [hP₀0.ne']
    have hNb_eq : Nb.eval a₀ = 4 + 2 * (Nfc.eval a₀ + Nfast.eval a₀) := by
      dsimp only [Nb]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    rw [hNb_eq]; linarith only [htri, ht0, ht1, ht2, ht3]
  have hNbΔ_le : Nb.eval a₀ * Δ₀ ≤ 1 / 4 := by
    have h := hβ_b0 β₀ hβ_b0'
    rw [PosPoly.eval_mul] at h
    dsimp only [Δ₀, deltaScale]
    have heq : 1 - pExp ρ = -(pExp ρ - 1) := by ring
    rw [heq]; linarith only [h]
  -- For `|h| ≤ 1 / 2`: `lam h * (C.Xc + 1) ≤ C.R` (so `χ(lam h * x) = 1` for `|x| ≤ C.Xc + 1`!)
  have hlam_small : ∀ h ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h) * (C.Xc + 1) ≤ C.R := by
    intro h hh
    have hB_lo : cB * β₀ ^ pExp ρ ≤ chartB ρ β₀ K₀ := by
      unfold chartB
      have h1 : β₀ / ((ρ : ℝ) * C.Kplus) ≤ β₀ / ((ρ : ℝ) * K₀) :=
        div_le_div_of_nonneg_left hβ₀_pos.le (mul_pos hρ_pos hK₀_pos) (mul_le_mul_of_nonneg_left hKhi hρ_pos.le)
      have h2 := Real.rpow_le_rpow (div_nonneg hβ₀_pos.le (mul_pos hρ_pos hKplus_pos).le) h1 (by linarith only [hp1])
      refine le_trans ?_ h2
      rw [div_eq_mul_inv, Real.mul_rpow hβ₀_pos.le (inv_nonneg.mpr (mul_pos hρ_pos hKplus_pos).le),
        Real.inv_rpow (mul_pos hρ_pos hKplus_pos).le, ← Real.rpow_neg (mul_pos hρ_pos hKplus_pos).le]
      dsimp only [cB]; ring_nf; exact le_rfl
    -- Bound `calW β₀`: `calW β₀ = 2 * Real.log β₀ + 2 * ... ≤ 4 * β₀`
    have hcalW_le : calW β₀ ≤ 4 * β₀ := by
      unfold calW
      have hlog : Real.log β₀ ≤ β₀ := by linarith only [Real.log_le_sub_one_of_pos hβ₀_pos]
      have hlog2 : Real.log (Real.log β₀) ≤ β₀ := by
        have hlpos : 0 < Real.log β₀ := Real.log_pos hβ₀1
        linarith only [Real.log_le_sub_one_of_pos hlpos, hlog]
      linarith only [hlog, hlog2, hβ₀1]
    -- From `hβ_lam'`: `β₀ ^ (-(pExp ρ - 1)) ≤ cB / (8 + C_lam)`, so `(8 + C_lam) * β₀ ≤ cB * β₀ ^ pExp ρ`
    have hB_dom : (8 + C_lam) * β₀ ≤ cB * β₀ ^ pExp ρ := by
      have h1 := hβ_lam β₀ hβ_lam'
      simp only [PosPoly.eval_const, one_mul] at h1
      rw [Real.rpow_neg hβ₀_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hβ₀_pos _)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 + C_lam by dsimp only [C_lam]; positivity)
      have h3 : (8 + C_lam) * (cB / (8 + C_lam) * β₀ ^ (pExp ρ - 1)) = cB * β₀ ^ (pExp ρ - 1) := by
        field_simp [(show 8 + C_lam ≠ 0 by dsimp only [C_lam]; positivity)]
      have h4 : (8 + C_lam) * β₀ ≤ cB * β₀ ^ (pExp ρ - 1) * β₀ := by nlinarith only [h2, h3, hβ₀_pos]
      have h5 : β₀ ^ (pExp ρ - 1) * β₀ = β₀ ^ pExp ρ := by
        calc β₀ ^ (pExp ρ - 1) * β₀ = β₀ ^ (pExp ρ - 1) * β₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = β₀ ^ (pExp ρ - 1 + 1) := (Real.rpow_add hβ₀_pos _ _).symm
          _ = β₀ ^ pExp ρ := by congr 1; ring
      rw [mul_assoc, h5] at h4; exact h4
    have hlog_bd : (calW β₀ - chartB ρ β₀ K₀) / 2 + h ≤ Real.log (C.R / (C.Xc + 1)) := by
      have hC_ge : 2 * Real.log (2 * (C.Xc + 2) / C.R) + 10 ≤ C_lam := le_max_right _ _
      have hC_pos : 1 ≤ C_lam := le_max_left _ _
      have hlog_cmp : -Real.log (2 * (C.Xc + 2) / C.R) ≤ Real.log (C.R / (C.Xc + 1)) := by
        rw [← Real.log_inv, inv_div]
        apply Real.log_le_log (div_pos C.hR_pos (by linarith only [C.hXc_pos]))
        exact div_le_div_of_nonneg_left C.hR_pos.le (by linarith only [C.hXc_pos]) (by linarith only [C.hXc_pos])
      have hsub : calW β₀ - chartB ρ β₀ K₀ ≤ -C_lam := by
        have h1 : (4 + C_lam) * β₀ ≤ chartB ρ β₀ K₀ := by nlinarith only [hB_lo, hB_dom, hβ₀1]
        nlinarith only [hcalW_le, h1, hβ₀1, hC_pos]
      linarith only [hsub, hC_ge, hlog_cmp, hh.2]
    calc Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h) * (C.Xc + 1)
        ≤ Real.exp (Real.log (C.R / (C.Xc + 1))) * (C.Xc + 1) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlog_bd) (by linarith only [C.hXc_pos])
      _ = (C.R / (C.Xc + 1)) * (C.Xc + 1) := by rw [Real.exp_log (div_pos C.hR_pos (by linarith only [C.hXc_pos]))]
      _ = C.R := div_mul_cancel₀ C.R (by linarith only [C.hXc_pos])
  -- Bound the constant truncation pairings `C_{k, i} := S₀.psiFn k ((I - 𝖳)_u χ_i) ((I - 𝖳)_v χ_i)` for `i ∈ selectedModes`
  let tailU : ModeIdx → ℝ → ℝ := fun i x =>
    (1 - kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) * S₀.chiU i x
  let tailV : ModeIdx → ℝ → ℝ := fun i x =>
    (1 - kappa1Cutoff C.Xc x) * S₀.chiV i x
  have htail_mem : ∀ i ∈ selectedModes,
      MemLp (fun x => (tailU i x : ℂ)) 2 (ouMeasure a₀) ∧
      MemLp (fun x => (tailV i x : ℂ)) 2 (ouMeasure a₀) := fun i hi => by
    have hbi := hbase₀.2.2.2.1 i hi
    have hk1 := isKappa1_kappa1Cutoff C.Xc
    have hk2 := isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)
    constructor
    · refine hbi.2.2.1.mono ?_ ?_
      · have haff : Measurable (fun x : ℝ => innerC0 + P₀ * (x - 1)) :=
          measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))
        exact (Complex.continuous_ofReal.measurable.comp
          ((measurable_const.sub (hk1.1.continuous.measurable.mul
            (hk2.1.continuous.measurable.comp haff))).mul hbi.1)).aestronglyMeasurable
      · filter_upwards with x
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have h1 := hk1.2.1 x; have h2 := hk2.2.1 (innerC0 + P₀ * (x - 1))
        have hb : |1 - kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2]
        exact mul_le_of_le_one_left (abs_nonneg _) hb
    · refine hbi.2.2.2.1.mono ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp
          ((measurable_const.sub hk1.1.continuous.measurable).mul hbi.2.1)).aestronglyMeasurable
      · filter_upwards with x
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have h1 := hk1.2.1 x
        have hb : |1 - kappa1Cutoff C.Xc x| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2]
        exact mul_le_of_le_one_left (abs_nonneg _) hb
  -- Bound `|S₀.psiFn k (tailU i) (tailV i)| ≤ P₀ ^ (-(C.H0 + 2))` using `CutsK2 PF C` and `C.hXc_sq`
  have htail_psi : ∀ k : ModeIdx, ∀ i ∈ selectedModes,
      |S₀.psiFn k (tailU i) (tailV i)| ≤ P₀ ^ (-(C.H0 + 2)) := by
    intro k i hi
    have hbi := hbase₀.2.2.2.1 i hi
    have htm := htail_mem i hi
    have hk1 := isKappa1_kappa1Cutoff C.Xc
    have hk2 := isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)
    have hZf_le : ∀ x ≥ C.Xc, C.Kf * Real.log P₀ ≤ etaCoord P₀ x := by
      intro x hx
      unfold etaCoord
      have hsm := hβ_Zf β₀ hβ_Zf'
      rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hsm
      have hA1 : a₀ ≤ A1.eval a₀ := by
        have := PosPoly.eval_linear 1 1 one_pos zero_le_one a₀; dsimp only [A1]; linarith only [this]
      have hlogP : Real.log P₀ ≤ a₀ := hsc₀.2.2.2.2.2.2.2.2.2.1
      have h1 : a₀ / P₀ ≤ 1 / (2 * C.Kf + 200) := by
        have ha1 := div_le_div_of_nonneg_right hA1 hβ₀_pos.le
        have ha2 := div_le_div_of_nonneg_left ha₀0.le hβ₀_pos hβ₀_le_P₀
        exact ha2.trans (ha1.trans hsm)
      have h2 : (2 * C.Kf + 200) * Real.log P₀ ≤ P₀ := by
        have h3 := (div_le_iff₀ hP₀0).mp h1
        have h4 : (2 * C.Kf + 200) * a₀ ≤ P₀ := by
          have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * C.Kf + 200 by have := C.hKf; positivity)
          have heq : (2 * C.Kf + 200) * (1 / (2 * C.Kf + 200) * P₀) = P₀ := by
            field_simp [(show 2 * C.Kf + 200 ≠ 0 by have := C.hKf; positivity)]
          linarith only [this, heq]
        nlinarith only [h4, hlogP, C.hKf]
      have hc0 := (abs_le.mp abs_innerC0_le).1
      nlinarith only [h2, hx, hXc6, hc0, hP₀8, Real.log_pos hP₀1]
    -- Bound `θi := colScale ... i ≤ (1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀) * P₀`
    set θi := colScale ν β₀ Np_k2 Nk2 (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i
    have hθi_nn : 0 ≤ θi := by
      dsimp only [θi, colScale]
      cases i
      · exact div_nonneg (Nk2.eval_nonneg ha₀0.le) hP₀0.le
      · exact div_nonneg (Nk2.eval_nonneg ha₀0.le) hP₀0.le
      · exact mul_nonneg (mul_nonneg (Nk2.eval_nonneg ha₀0.le)
          (Real.rpow_nonneg (mul_nonneg (Np_k2.eval_nonneg ha₀0.le) hP₀0.le) _)) (abs_nonneg _)
      · exact mul_nonneg (Nk2.eval_nonneg ha₀0.le) (abs_nonneg _)
      · exact mul_nonneg (Nk2.eval_nonneg ha₀0.le) hP₀0.le
    have hθi_le : θi ≤ (1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀) * P₀ := by
      have hNk := Nk2.eval_nonneg ha₀0.le
      have hNp := Np_k2.eval_nonneg ha₀0.le
      have h1Nk : Nk2.eval a₀ ≤ 1 + Nk2.eval a₀ := by linarith
      have h1Np : (1 : ℝ) ≤ 1 + Np_k2.eval a₀ := by linarith
      have hNk_le : Nk2.eval a₀ * P₀ ≤ (1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀) * P₀ := by
        calc Nk2.eval a₀ * P₀ = Nk2.eval a₀ * 1 * P₀ := by ring
          _ ≤ (1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀) * P₀ := by gcongr
      dsimp only [θi, colScale]
      cases i
      · exact ((div_le_self hNk hP₀1.le).trans (le_mul_of_one_le_right hNk hP₀1.le)).trans hNk_le
      · exact ((div_le_self hNk hP₀1.le).trans (le_mul_of_one_le_right hNk hP₀1.le)).trans hNk_le
      · rw [hc1, abs_one, mul_one]
        have hϖ_le : frameVarpi ν β₀ (S₀.eig .frame1) Np_k2 ≤ (1 + Np_k2.eval a₀) * P₀ := by
          unfold frameVarpi
          have hlam_lo : 9 / 10 * a₀ ≤ S₀.eig .frame1 := hfive₀.2.2.2.2.2.2.1
          have hμ_pos : 0 < refMu ν β₀ := hsc₀.2.2.2.2.2.2.2.2.2.2.1
          have hμ_le : refMu ν β₀ ≤ a₀ / 4 := by
            have hμP := hsc₀.2.2.2.2.2.2.2.2.2.2.2.2.1
            have h1 : refMu ν β₀ * P₀ ≤ 1024 * a₀ ^ 3 := by
              have hP_le : P₀ ≤ P₀ ^ (1 / ν) := by
                have h1ν : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν1]
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP₀1.le h1ν
              exact (mul_le_mul_of_nonneg_left hP_le hμ_pos.le).trans hμP
            have hP_ge : 4096 * a₀ ^ 2 ≤ P₀ := by
              have hP_exp : Real.exp (a₀ / 2) ≤ P₀ := hsc₀.2.2.2.2.2.2.2.1
              have h14 : a₀ / 8 + 1 ≤ Real.exp (a₀ / 8) := Real.add_one_le_exp (a₀ / 8)
              have h4e : (a₀ / 8) ^ 4 ≤ Real.exp (a₀ / 2) := by
                have hq : Real.exp (a₀ / 8) ^ 4 = Real.exp (a₀ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
                calc (a₀ / 8) ^ 4 ≤ (Real.exp (a₀ / 8)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [h14]) 4
                  _ = Real.exp (a₀ / 2) := hq
              have ha2_ge : 4096 * 4096 ≤ a₀ ^ 2 := by nlinarith only [ha₀5]
              have hmul_sq : (4096 * 4096) * a₀ ^ 2 ≤ a₀ ^ 2 * a₀ ^ 2 := mul_le_mul_of_nonneg_right ha2_ge (sq_nonneg a₀)
              have hpow4 : (a₀ / 8) ^ 4 = (a₀ ^ 2 * a₀ ^ 2) / 4096 := by ring
              linarith only [h4e, hP_exp, hmul_sq, hpow4]
            have hmul : refMu ν β₀ * (4096 * a₀ ^ 2) ≤ 1024 * a₀ ^ 3 :=
              (mul_le_mul_of_nonneg_left hP_ge hμ_pos.le).trans h1
            have ha2_pos : 0 < 4096 * a₀ ^ 2 := by positivity
            have hdiv : refMu ν β₀ ≤ (1024 * a₀ ^ 3) / (4096 * a₀ ^ 2) := (le_div_iff₀ ha2_pos).mpr hmul
            have heq : (1024 * a₀ ^ 3) / (4096 * a₀ ^ 2) = a₀ / 4 := by field_simp [ha₀0.ne']; ring
            linarith only [hdiv, heq]
          have hfd_le : frameDelta ν β₀ (S₀.eig .frame1) ≤ 2 / 3 := by
            unfold frameDelta
            have hfrac : 1 - (S₀.eig .frame1 - refMu ν β₀) / a₀ ≤ 1 / 2 := by
              have hge : 1 / 2 ≤ (S₀.eig .frame1 - refMu ν β₀) / a₀ := by
                rw [le_div_iff₀ ha₀0]; linarith only [hlam_lo, hμ_le, ha₀0]
              linarith only [hge]
            have hlog12 : 12 ≤ Real.log P₀ := by
              have h1 : Real.exp 12 ≤ P₀ := by
                have h2 : (12 : ℝ) ≤ a₀ / 2 := by linarith only [ha₀5]
                exact (Real.exp_le_exp.mpr h2).trans hsc₀.2.2.2.2.2.2.2.1
              have := Real.log_le_log (Real.exp_pos 12) h1; rwa [Real.log_exp] at this
            have hdiv2 : 2 / Real.log P₀ ≤ 1 / 6 := by
              rw [div_le_iff₀ (by linarith only [hlog12])]; linarith only [hlog12]
            have hmax : max 0 (1 - (S₀.eig .frame1 - refMu ν β₀) / a₀) ≤ 1 / 2 := max_le (by norm_num) hfrac
            linarith only [hmax, hdiv2]
          have hexp_le1 : ν⁻¹ * frameDelta ν β₀ (S₀.eig .frame1) ≤ 1 := by
            have hνinv : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
            have hfd_nn : 0 ≤ frameDelta ν β₀ (S₀.eig .frame1) := by
              unfold frameDelta
              exact add_nonneg (le_max_left _ _) (div_nonneg two_pos.le (Real.log_nonneg hP₀1.le))
            nlinarith only [hνinv, hfd_le, hfd_nn]
          have hexp_nn : 0 ≤ ν⁻¹ * frameDelta ν β₀ (S₀.eig .frame1) := by
            unfold frameDelta
            exact mul_nonneg (inv_nonneg.mpr hν0.le) (add_nonneg (le_max_left _ _) (div_nonneg two_pos.le (Real.log_nonneg hP₀1.le)))
          have hbase_le : Np_k2.eval a₀ * P₀ ≤ (1 + Np_k2.eval a₀) * P₀ := by nlinarith only [hP₀0]
          have hbase1 : 1 ≤ (1 + Np_k2.eval a₀) * P₀ := by nlinarith only [hNp, hP₀1]
          calc (Np_k2.eval a₀ * P₀) ^ (ν⁻¹ * frameDelta ν β₀ (S₀.eig .frame1))
              ≤ ((1 + Np_k2.eval a₀) * P₀) ^ (ν⁻¹ * frameDelta ν β₀ (S₀.eig .frame1)) :=
                Real.rpow_le_rpow (mul_nonneg hNp hP₀0.le) hbase_le hexp_nn
            _ ≤ ((1 + Np_k2.eval a₀) * P₀) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase1 hexp_le1
            _ = (1 + Np_k2.eval a₀) * P₀ := Real.rpow_one _
        calc Nk2.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np_k2
            ≤ (1 + Nk2.eval a₀) * ((1 + Np_k2.eval a₀) * P₀) :=
              mul_le_mul (by linarith only) hϖ_le (Real.rpow_nonneg (mul_nonneg hNp hP₀0.le) _) (by linarith only [hNk])
          _ = (1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀) * P₀ := by ring
      · rw [hc2, abs_one, mul_one]
        exact (le_mul_of_one_le_right hNk hP₀1.le).trans hNk_le
      · exact hNk_le
    -- Apply `CutsK2 PF C` to `tailU i x` for EVERY `x ≥ 0`!
    have htailU_bd : ∀ x ≥ 0, |tailU i x| ≤ (θi * P₀ ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 := by
      intro x hx
      dsimp only [tailU]
      by_cases hsupp : x ≤ C.Xc ∧ etaCoord P₀ x ≤ 2 * (C.Kf * Real.log P₀)
      · rw [hk1.2.2.1 x hsupp.1, hk2.2.2.1 (innerC0 + P₀ * (x - 1)) hsupp.2, mul_one, sub_self, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg hθi_nn (Real.rpow_nonneg hP₀0.le _)) (pow_nonneg (by linarith only [hx]) 3)
      · have hη_ge : C.Kf * Real.log P₀ ≤ etaCoord P₀ x := by
          by_cases hxXc : C.Xc ≤ x
          · exact hZf_le x hxXc
          · push Not at hxXc
            have hnot2 : ¬ etaCoord P₀ x ≤ 2 * (C.Kf * Real.log P₀) := fun h2 => hsupp ⟨hxXc.le, h2⟩
            push Not at hnot2
            have hpos : 0 ≤ C.Kf * Real.log P₀ := mul_nonneg C.hKf.le (Real.log_nonneg hP₀1.le)
            linarith only [hnot2, hpos]
        have hk2_x := hk2₀ i hi x hx hη_ge
        have h1 := hk1.2.1 x; have h2 := hk2.2.1 (innerC0 + P₀ * (x - 1))
        have hfac : |1 - kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2]
        rw [abs_mul]
        calc |1 - kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))| * |S₀.chiU i x|
            ≤ 1 * |S₀.chiU i x| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
          _ = |S₀.chiU i x| := one_mul _
          _ ≤ θi * P₀ ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
              linarith only [hk2_x, abs_nonneg (deriv (S₀.chiU i) x),
                abs_nonneg (deriv (deriv (S₀.chiU i)) x), abs_nonneg (dilOp (S₀.chiU i) x)]
    -- Apply `tailV` zero on `[0, Xc)` and `hbase₀` on `[Xc, ∞)`
    have htailV_zero : ∀ x ≥ 0, x < C.Xc → tailV i x = 0 := fun x _ hlt => by
      dsimp only [tailV]; rw [hk1.2.2.1 x hlt.le, sub_self, zero_mul]
    have htailV_bd : ∀ x ≥ C.Xc, |tailV i x| ≤ (Nbase.eval a₀ * P₀) * (1 + x) ^ 3 := fun x hx => by
      dsimp only [tailV]; rw [abs_mul]
      have h1 := hk1.2.1 x
      have hfac : |1 - kappa1Cutoff C.Xc x| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2]
      calc |1 - kappa1Cutoff C.Xc x| * |S₀.chiV i x|
          ≤ 1 * (Nbase.eval a₀ * P₀ * (1 + x) ^ 3) := mul_le_mul hfac (hbi.2.2.2.2 x hx) (abs_nonneg _) zero_le_one
        _ = (Nbase.eval a₀ * P₀) * (1 + x) ^ 3 := by ring
    -- Apply `x2Norm_tail_poly3_le`!
    -- Wait: let's check `x2Norm_tail_poly3_le` — instead of `gw 100 x` which needed `a x^2 / 2 ≥ a(Xc^2-2)/2 + 50 x^2`,
    -- let's just integrate directly with `Real.exp (-x)`! Let's fix `x2Norm_tail_poly3_le` right after writing!
    have htu_m : Measurable (tailU i) :=
      (measurable_const.sub (hk1.1.continuous.measurable.mul
        (hk2.1.continuous.measurable.comp (by fun_prop)))).mul hbi.1
    have htv_m : Measurable (tailV i) := (measurable_const.sub hk1.1.continuous.measurable).mul hbi.2.1
    have hx2_bd := x2Norm_tail_poly3_le (by linarith only [ha₀5]) hXc6
      (mul_nonneg hθi_nn (Real.rpow_nonneg hP₀0.le _)) (mul_nonneg (Nbase.eval_nonneg ha₀0.le) hP₀0.le)
      htu_m htv_m htailU_bd htailV_zero htailV_bd
    -- Now convert `exp(-(a₀ * (Xc^2 - 2) / 4))` into a power of `P₀` using `P₀ ≤ 4 √a₀ exp(a₀ / 2)`!
    have hexp_P : Real.exp (-(a₀ * (C.Xc ^ 2 - 2) / 4)) ≤ (4 * a₀ / P₀) ^ (C.H0 + C.H + 6) := by
      have hP_ub : P₀ ≤ 4 * a₀ * Real.exp (a₀ / 2) := by
        have h1 := hsc₀.2.2.2.2.2.2.2.2.1
        have hsq : √a₀ ≤ a₀ := by
          have := Real.sqrt_le_sqrt (show a₀ ≤ a₀ ^ 2 by nlinarith only [ha₀5]); rwa [Real.sqrt_sq ha₀0.le] at this
        nlinarith only [h1, hsq, Real.exp_pos (a₀ / 2)]
      have he_le : Real.exp (-(a₀ / 2)) ≤ 4 * a₀ / P₀ := by
        rw [le_div_iff₀ hP₀0, Real.exp_neg]
        calc (Real.exp (a₀ / 2))⁻¹ * P₀ ≤ (Real.exp (a₀ / 2))⁻¹ * (4 * a₀ * Real.exp (a₀ / 2)) :=
              mul_le_mul_of_nonneg_left hP_ub (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = 4 * a₀ * ((Real.exp (a₀ / 2))⁻¹ * Real.exp (a₀ / 2)) := by ring
          _ = 4 * a₀ := by rw [inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
      have hXc_half : (C.H0 + C.H + 6) / 2 ≤ (C.Xc ^ 2 - 2) / 4 := by linarith only [C.hXc_sq]
      have hexp_le1 : Real.exp (-(a₀ * (C.Xc ^ 2 - 2) / 4)) ≤ Real.exp (-(a₀ / 2)) ^ (C.H0 + C.H + 6) := by
        rw [← Real.exp_mul]
        apply Real.exp_le_exp.mpr
        nlinarith only [hXc_half, ha₀0]
      exact hexp_le1.trans (Real.rpow_le_rpow (Real.exp_pos _).le he_le (by have := C.hH0; have := C.hH; positivity))
    -- Combine with `psiFn_abs_le` and `‖S₀.psi k‖ ≤ Nbase.eval a₀ * P₀`
    have hpsi_le := psiFn_abs_le S₀ k htm.1 htm.2
    have hnorm_psi : ‖S₀.psi k‖ ≤ Nbase.eval a₀ * P₀ := hbase₀.2.2.1 k
    -- Bound both terms of `‖S₀.psi k‖ * 8 * (Mu + Mv * exp(...))` by `(1/2) * P₀^{-(C.H0 + 2)}`!
    have hsm_tail := hβ_tail β₀ hβ_tail'
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hsm_tail
    have htail_P : N_tail_poly.eval a₀ / P₀ ≤ 1 / 16 :=
      (div_le_div_of_nonneg_left (N_tail_poly.eval_nonneg ha₀0.le) hβ₀_pos hβ₀_le_P₀).trans hsm_tail
    have h4a_pow : (4 * a₀) ^ (C.H0 + C.H + 6) ≤ (4 : ℝ) ^ m_tail * (A1.pow m_tail).eval a₀ := by
      have hm_ge : C.H0 + C.H + 6 ≤ (m_tail : ℝ) := by
        have := Nat.le_ceil (C.H0 + C.H + 8); linarith only [this]
      have h4a1 : 1 ≤ 4 * a₀ := by linarith only [ha₀5]
      have h1 : (4 * a₀) ^ (C.H0 + C.H + 6) ≤ (4 * a₀) ^ (m_tail : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h4a1 hm_ge
      rw [Real.rpow_natCast, mul_pow] at h1
      have hA1 : a₀ ≤ A1.eval a₀ := by
        have := PosPoly.eval_linear 1 1 one_pos zero_le_one a₀; dsimp only [A1]; linarith only [this]
      rw [PosPoly.eval_pow]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₀0.le hA1 m_tail) (by positivity))
    have hMu_term : (Nbase.eval a₀ * P₀) * (8 * (θi * P₀ ^ (-(C.H0 + C.H + 12)))) ≤ (1 / 2) * P₀ ^ (-(C.H0 + 2)) := by
      have hpow : P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 12)) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-(C.H0 + 2)) := by
        have h1 : P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 12)) = P₀ ^ (2 - (C.H0 + C.H + 12)) := by
          calc P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 12))
              = P₀ ^ (1 : ℝ) * P₀ ^ (1 : ℝ) * P₀ ^ (-(C.H0 + C.H + 12)) := by rw [Real.rpow_one]
            _ = P₀ ^ (1 + 1 + -(C.H0 + C.H + 12)) := by rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
            _ = P₀ ^ (2 - (C.H0 + C.H + 12)) := by congr 1; ring
        have h2 : P₀ ^ (-1 : ℝ) * P₀ ^ (-(C.H0 + 2)) = P₀ ^ (-(C.H0 + 3)) := by
          rw [← Real.rpow_add hP₀0]; congr 1; ring
        rw [h1, h2]; exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [C.hH])
      have hcoef : 8 * Nbase.eval a₀ * ((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀)) ≤ N_tail_poly.eval a₀ := by
        have h4m : (1 : ℝ) ≤ (4 : ℝ) ^ m_tail := one_le_pow₀ (by norm_num)
        have hA1m : (1 : ℝ) ≤ (A1.pow m_tail).eval a₀ := by
          rw [PosPoly.eval_pow]; apply one_le_pow₀
          have := PosPoly.eval_linear 1 1 one_pos zero_le_one a₀; dsimp only [A1]; linarith only [this, ha₀0]
        have hNrp : 8 * Nbase.eval a₀ * ((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀)) ≤ N_row_prod.eval a₀ := by
          dsimp only [N_row_prod]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
          have h1 := Nbase.eval_nonneg ha₀0.le; have h2 := Nk2.eval_nonneg ha₀0.le; have h3 := Np_k2.eval_nonneg ha₀0.le
          have hprod_nn : 0 ≤ (1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀) := by positivity
          have h8 : 8 * ((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀)) ≤ 16 * (1 + (1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀)) := by
            linarith only [hprod_nn]
          nlinarith only [h8, h1]
        dsimp only [N_tail_poly]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]
        have hXc1 : (1 : ℝ) ≤ (1 + C.Xc) ^ 3 := one_le_pow₀ (by linarith only [C.hXc_pos])
        have h1 := N_row_prod.eval_nonneg ha₀0.le; have h2 := Nbase.eval_nonneg ha₀0.le
        have h3 := Nfc.eval_nonneg ha₀0.le; have h4 := Nfast.eval_nonneg ha₀0.le; have h5 := M₀.eval_nonneg ha₀0.le
        have hA1m' : (1 : ℝ) ≤ A1.eval a₀ ^ m_tail := by simpa only [PosPoly.eval_pow] using hA1m
        calc 8 * Nbase.eval a₀ * ((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀))
            = 1 * (8 * Nbase.eval a₀ * ((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀))) * (1 * 1) := by ring
          _ ≤ ((4 : ℝ) ^ m_tail * 64 * (1 + C.Xc) ^ 3) *
                ((N_row_prod.eval a₀ + Nbase.eval a₀ ^ 2 + (4 + (Nfc.eval a₀ + Nfast.eval a₀))) *
                 ((1 + M₀.eval a₀) * A1.eval a₀ ^ m_tail)) := by
              have hfac1 : (1 : ℝ) ≤ (4 : ℝ) ^ m_tail * 64 * (1 + C.Xc) ^ 3 := by nlinarith only [h4m, hXc1]
              have hfac2 : 8 * Nbase.eval a₀ * ((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀)) ≤
                  N_row_prod.eval a₀ + Nbase.eval a₀ ^ 2 + (4 + (Nfc.eval a₀ + Nfast.eval a₀)) := by
                nlinarith only [hNrp, h2, h3, h4]
              have hfac3 : (1 : ℝ) ≤ (1 + M₀.eval a₀) * A1.eval a₀ ^ m_tail := by nlinarith only [h5, hA1m']
              have hnn : 0 ≤ 8 * Nbase.eval a₀ * ((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀)) := by
                have := Nbase.eval_nonneg ha₀0.le; have := Nk2.eval_nonneg ha₀0.le; have := Np_k2.eval_nonneg ha₀0.le; positivity
              have := mul_le_mul hfac1 (mul_le_mul hfac2 hfac3 zero_le_one (by linarith only [hNrp, hnn, sq_nonneg (Nbase.eval a₀), h3, h4]))
                (by linarith only [hnn]) (by linarith only [hfac1])
              linarith only [this]
      calc (Nbase.eval a₀ * P₀) * (8 * (θi * P₀ ^ (-(C.H0 + C.H + 12))))
          ≤ (Nbase.eval a₀ * P₀) * (8 * (((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀) * P₀) * P₀ ^ (-(C.H0 + C.H + 12)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθi_le (Real.rpow_nonneg hP₀0.le _)) (by norm_num))
              (mul_nonneg (Nbase.eval_nonneg ha₀0.le) hP₀0.le)
        _ = (8 * Nbase.eval a₀ * ((1 + Nk2.eval a₀) * (1 + Np_k2.eval a₀))) * (P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 12))) := by ring
        _ ≤ N_tail_poly.eval a₀ * (P₀ ^ (-1 : ℝ) * P₀ ^ (-(C.H0 + 2))) :=
            mul_le_mul hcoef hpow (by positivity) (N_tail_poly.eval_nonneg ha₀0.le)
        _ = (N_tail_poly.eval a₀ / P₀) * P₀ ^ (-(C.H0 + 2)) := by rw [Real.rpow_neg_one, ← mul_assoc, ← div_eq_mul_inv]
        _ ≤ (1 / 16) * P₀ ^ (-(C.H0 + 2)) := mul_le_mul_of_nonneg_right htail_P (Real.rpow_nonneg hP₀0.le _)
        _ ≤ (1 / 2) * P₀ ^ (-(C.H0 + 2)) := by nlinarith only [Real.rpow_pos_of_pos hP₀0 (-(C.H0 + 2))]
    have hMv_term : (Nbase.eval a₀ * P₀) * (8 * (Nbase.eval a₀ * P₀ * (1 + C.Xc) ^ 3 * Real.exp (-(a₀ * (C.Xc ^ 2 - 2) / 4)))) ≤
        (1 / 2) * P₀ ^ (-(C.H0 + 2)) := by
      have hpow_div : (4 * a₀ / P₀) ^ (C.H0 + C.H + 6) = (4 * a₀) ^ (C.H0 + C.H + 6) * P₀ ^ (-(C.H0 + C.H + 6)) := by
        rw [Real.div_rpow (by positivity) hP₀0.le, div_eq_mul_inv, ← Real.rpow_neg hP₀0.le]
      have hpow_P : P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 6)) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (-(C.H0 + 2)) := by
        have h1 : P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 6)) = P₀ ^ (2 - (C.H0 + C.H + 6)) := by
          calc P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 6))
              = P₀ ^ (1 : ℝ) * P₀ ^ (1 : ℝ) * P₀ ^ (-(C.H0 + C.H + 6)) := by rw [Real.rpow_one]
            _ = P₀ ^ (1 + 1 + -(C.H0 + C.H + 6)) := by rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
            _ = P₀ ^ (2 - (C.H0 + C.H + 6)) := by congr 1; ring
        have h2 : P₀ ^ (-1 : ℝ) * P₀ ^ (-(C.H0 + 2)) = P₀ ^ (-(C.H0 + 3)) := by
          rw [← Real.rpow_add hP₀0]; congr 1; ring
        rw [h1, h2]; exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [C.hH])
      have hcoef : 8 * Nbase.eval a₀ * Nbase.eval a₀ * (1 + C.Xc) ^ 3 * ((4 : ℝ) ^ m_tail * (A1.pow m_tail).eval a₀) ≤
          N_tail_poly.eval a₀ := by
        dsimp only [N_tail_poly]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]
        have h1 := N_row_prod.eval_nonneg ha₀0.le; have h2 := Nbase.eval_nonneg ha₀0.le
        have h3 := Nfc.eval_nonneg ha₀0.le; have h4 := Nfast.eval_nonneg ha₀0.le; have h5 := M₀.eval_nonneg ha₀0.le
        have h6 : 0 ≤ (4 : ℝ) ^ m_tail * (1 + C.Xc) ^ 3 * (A1.eval a₀) ^ m_tail := by have := C.hXc_pos; have := A1.eval_nonneg ha₀0.le; positivity
        have hsq_le : 8 * (Nbase.eval a₀) ^ 2 ≤ 64 * ((N_row_prod.eval a₀ + (Nbase.eval a₀) ^ 2 + (4 + (Nfc.eval a₀ + Nfast.eval a₀))) * (1 + M₀.eval a₀)) := by
          have hA : (Nbase.eval a₀) ^ 2 ≤ N_row_prod.eval a₀ + (Nbase.eval a₀) ^ 2 + (4 + (Nfc.eval a₀ + Nfast.eval a₀)) := by linarith only [h1, h3, h4]
          have hB : 1 ≤ 1 + M₀.eval a₀ := by linarith only [h5]
          have hC : (Nbase.eval a₀) ^ 2 ≤ (N_row_prod.eval a₀ + (Nbase.eval a₀) ^ 2 + (4 + (Nfc.eval a₀ + Nfast.eval a₀))) * (1 + M₀.eval a₀) := by
            nlinarith only [hA, hB, sq_nonneg (Nbase.eval a₀)]
          nlinarith only [hC, sq_nonneg (Nbase.eval a₀)]
        have hm := mul_le_mul_of_nonneg_right hsq_le h6
        linarith only [hm]
      calc (Nbase.eval a₀ * P₀) * (8 * (Nbase.eval a₀ * P₀ * (1 + C.Xc) ^ 3 * Real.exp (-(a₀ * (C.Xc ^ 2 - 2) / 4))))
          ≤ (Nbase.eval a₀ * P₀) * (8 * (Nbase.eval a₀ * P₀ * (1 + C.Xc) ^ 3 * ((4 * a₀) ^ (C.H0 + C.H + 6) * P₀ ^ (-(C.H0 + C.H + 6))))) := by
            rw [← hpow_div]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_P
              (by have := Nbase.eval_nonneg ha₀0.le; have := C.hXc_pos; positivity)) (by norm_num))
              (mul_nonneg (Nbase.eval_nonneg ha₀0.le) hP₀0.le)
        _ ≤ (8 * Nbase.eval a₀ * Nbase.eval a₀ * (1 + C.Xc) ^ 3 * ((4 : ℝ) ^ m_tail * (A1.pow m_tail).eval a₀)) *
              (P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 6))) := by
            have := mul_le_mul_of_nonneg_left h4a_pow
              (show 0 ≤ 8 * Nbase.eval a₀ * Nbase.eval a₀ * (1 + C.Xc) ^ 3 * (P₀ * P₀ * P₀ ^ (-(C.H0 + C.H + 6)))
                by have := Nbase.eval_nonneg ha₀0.le; have := C.hXc_pos; positivity)
            linarith only [this]
        _ ≤ N_tail_poly.eval a₀ * (P₀ ^ (-1 : ℝ) * P₀ ^ (-(C.H0 + 2))) :=
            mul_le_mul hcoef hpow_P (by positivity) (N_tail_poly.eval_nonneg ha₀0.le)
        _ = (N_tail_poly.eval a₀ / P₀) * P₀ ^ (-(C.H0 + 2)) := by rw [Real.rpow_neg_one, ← mul_assoc, ← div_eq_mul_inv]
        _ ≤ (1 / 2) * P₀ ^ (-(C.H0 + 2)) := by nlinarith only [htail_P, Real.rpow_pos_of_pos hP₀0 (-(C.H0 + 2))]
    have hprod := mul_le_mul hnorm_psi hx2_bd (x2Norm_nonneg _ _ _) (mul_nonneg (Nbase.eval_nonneg ha₀0.le) hP₀0.le)
    linarith only [hpsi_le, hprod, hMu_term, hMv_term]
  -- Core pointwise identities on `box` for `y₀m := mkState α`
  let mkState : (Fin 4 → ℝ) → ChartState := fun α =>
    let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
    let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
    let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
    let k₀ := pinFnAt wPin ν β₀
      (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
    ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
  -- For `α ∈ box`: `V0u x = VbaseU x + z.1 |x|` and `V0v x = VbaseV x + z.2 |x|` for ALL `x : ℝ`,
  -- and on `x ≥ 0`: `V0u x = VbaseU x + z.1 x` and `V0v x = VbaseV x + z.2 x`!
  have hV0_eq : ∀ α ∈ box,
      let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
      let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
      let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
      let y₀m := mkState α
      let z := familyZ PF C β₀ hβ₀ α
      let lam0 := y₀.lam ρ
      let VbaseU := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x
      let VbaseV := fun x => χ (lam0 * x) * (χ (lam0 * x) - 1) *
        ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x)
      y₀m.b = familyB0 PF β₀ hβ₀ α ∧
      familyH0 PF β₀ hβ₀ α ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
      (∀ x : ℝ, y₀m.cutVu ν ρ χ Fconst x = VbaseU x + z.1 |x| ∧
        y₀m.cutVv ν ρ χ Tconst x = VbaseV x + z.2 |x|) := by
    intro α hα
    have hb := (hb0_bd α hα).trans hNbΔ_le
    have h12 : (1 / 2 : ℝ) ≤ 1 + 2 * familyB0 PF β₀ hβ₀ α ∧ 1 + 2 * familyB0 PF β₀ hβ₀ α ≤ 3 / 2 := by
      have := abs_le.mp hb; constructor <;> linarith only [this.1, this.2]
    have hpos12 : 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α := by linarith only [h12.1]
    have hh_mem : familyH0 PF β₀ hβ₀ α ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      unfold familyH0
      constructor
      · have h1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg]; have := Real.exp_one_gt_d9
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith only [this]
        have h2 := Real.log_le_log (Real.exp_pos (-1)) (h1.trans h12.1)
        rw [Real.log_exp] at h2; linarith only [h2]
      · have h1 : (3 / 2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        have h2 := Real.log_le_log hpos12 (h12.2.trans h1)
        rw [Real.log_exp] at h2; linarith only [h2]
    have hb_eq : (mkState α).b = familyB0 PF β₀ hβ₀ α := by
      dsimp only [mkState, ChartState.b, familyH0]
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log hpos12]; ring
    refine ⟨hb_eq, hh_mem, fun x => ?_⟩
    set y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
    set lam0 := y₀.lam ρ
    set z := familyZ PF C β₀ hβ₀ α
    have hlam0_pos : 0 < lam0 := Real.exp_pos _
    have hq_pos : 0 < y₀.q := div_pos hβ₀_pos hK₀_pos
    have hqΘ : y₀.q * y₀.Theta ρ = (ρ : ℝ) * y₀.B ρ := by
      dsimp only [y₀, initStateOfAlpha, ChartState.q, ChartState.Theta, ChartState.B, chartB]
      have hρ1 : (0 : ℝ) < (ρ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
        linarith only [this]
      have harg_pos : 0 < β₀ / ((ρ : ℝ) * K₀) := div_pos hβ₀_pos (mul_pos hρ_pos hK₀_pos)
      have h1 : β₀ / K₀ = (ρ : ℝ) * (β₀ / ((ρ : ℝ) * K₀)) := by field_simp [hρ_pos.ne', hK₀_pos.ne']
      rw [h1, mul_assoc]
      congr 1
      calc (β₀ / ((ρ : ℝ) * K₀)) * (β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1))
          = (β₀ / ((ρ : ℝ) * K₀)) ^ (1 : ℝ) * (β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1)) := by rw [Real.rpow_one]
        _ = (β₀ / ((ρ : ℝ) * K₀)) ^ (1 + 1 / ((ρ : ℝ) - 1)) := (Real.rpow_add harg_pos _ _).symm
        _ = (β₀ / ((ρ : ℝ) * K₀)) ^ pExp ρ := by congr 1; unfold pExp; field_simp [hρ1.ne']; ring
    have hchi_sq_z : ∀ w : ℝ, (χ (lam0 * x)) ^ 2 * (kappa1Cutoff C.Xc |x| * w) = kappa1Cutoff C.Xc |x| * w := by
      intro w
      by_cases hx : |x| ≤ C.Xc + 1
      · have hR : |lam0 * x| ≤ C.R := by
          rw [abs_mul, abs_of_pos hlam0_pos]
          exact (mul_le_mul_of_nonneg_left hx hlam0_pos.le).trans (hlam_small _ hh_mem)
        rw [hχ.2.2.2.1 _ hR]; ring
      · push Not at hx
        rw [(isKappa1_kappa1Cutoff C.Xc).2.2.2 |x| hx.le, zero_mul, mul_zero]
    have hdiv_abs : |lam0 * x| / lam0 = |x| := by
      rw [abs_mul, abs_of_pos hlam0_pos, mul_div_cancel_left₀ _ hlam0_pos.ne']
    have hf_abs : profF ν β₀ |x| = profF ν β₀ x := by unfold profF; rw [abs_abs]
    have hw_abs : profW ν β₀ |x| = profW ν β₀ x := by unfold profW; rw [abs_abs]
    constructor
    · dsimp only [mkState, ChartState.cutVu, ChartState.rawZu, familyF0]
      change χ (lam0 * x) * (y₀.q * ν * ((ν⁻¹ / y₀.q) * χ (lam0 * x) *
        (profF ν β₀ (|lam0 * x| / lam0) + z.1 (|lam0 * x| / lam0))) - profF ν β₀ x) = _
      rw [hdiv_abs, hf_abs]
      have hcancel : y₀.q * ν * (ν⁻¹ / y₀.q) = 1 := by field_simp [hq_pos.ne', hν0.ne']
      have h1 : χ (lam0 * x) * (y₀.q * ν * ((ν⁻¹ / y₀.q) * χ (lam0 * x) * (profF ν β₀ x + z.1 |x|)) - profF ν β₀ x) =
          χ (lam0 * x) * (χ (lam0 * x) - 1) * profF ν β₀ x + (χ (lam0 * x)) ^ 2 * z.1 |x| := by
        calc _ = χ (lam0 * x) * ((y₀.q * ν * (ν⁻¹ / y₀.q)) * χ (lam0 * x) * (profF ν β₀ x + z.1 |x|) - profF ν β₀ x) := by ring
          _ = χ (lam0 * x) * (1 * χ (lam0 * x) * (profF ν β₀ x + z.1 |x|) - profF ν β₀ x) := by rw [hcancel]
          _ = _ := by ring
      rw [h1]
      congr 1
      dsimp only [z, familyZ, truncOp]
      rw [mul_assoc]; exact hchi_sq_z _
    · dsimp only [mkState, ChartState.cutVv, ChartState.rawZv, familyT0]
      change χ (lam0 * x) * (y₀.q * (χ (lam0 * x) * (y₀.Theta ρ +
        (y₀.yh ν (|lam0 * x| / lam0) + z.2 (|lam0 * x| / lam0)) / y₀.q) - y₀.Theta ρ) -
        profW ν β₀ x + y₀.Wh) = _
      rw [hdiv_abs]
      have hyh_abs : y₀.yh ν |x| = y₀.yh ν x := by
        unfold ChartState.yh; change profW ν β₀ |x| - _ = profW ν β₀ x - _; rw [hw_abs]
      rw [hyh_abs]
      have h1 : χ (lam0 * x) * (y₀.q * (χ (lam0 * x) * (y₀.Theta ρ + (y₀.yh ν x + z.2 |x|) / y₀.q) - y₀.Theta ρ) -
          profW ν β₀ x + y₀.Wh) =
          χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x) + (χ (lam0 * x)) ^ 2 * z.2 |x| := by
        have h2 : y₀.q * ((profW ν β₀ x - y₀.Wh + z.2 |x|) / y₀.q) = profW ν β₀ x - y₀.Wh + z.2 |x| :=
          mul_div_cancel₀ _ hq_pos.ne'
        unfold ChartState.yh
        calc χ (lam0 * x) * (y₀.q * (χ (lam0 * x) * (y₀.Theta ρ + (profW ν β₀ x - y₀.Wh + z.2 |x|) / y₀.q) - y₀.Theta ρ) -
              profW ν β₀ x + y₀.Wh)
            = χ (lam0 * x) * (χ (lam0 * x) * (y₀.q * y₀.Theta ρ) +
              χ (lam0 * x) * (y₀.q * ((profW ν β₀ x - y₀.Wh + z.2 |x|) / y₀.q)) - y₀.q * y₀.Theta ρ -
              (profW ν β₀ x - y₀.Wh)) := by ring
          _ = χ (lam0 * x) * (χ (lam0 * x) * ((ρ : ℝ) * y₀.B ρ) +
              χ (lam0 * x) * (profW ν β₀ x - y₀.Wh + z.2 |x|) - (ρ : ℝ) * y₀.B ρ -
              (profW ν β₀ x - y₀.Wh)) := by rw [hqΘ, h2]
          _ = χ (lam0 * x) * (χ (lam0 * x) - 1) * ((ρ : ℝ) * y₀.B ρ + (profW ν β₀ x - y₀.Wh)) +
              (χ (lam0 * x)) ^ 2 * z.2 |x| := by ring
      rw [h1]
      congr 1
      dsimp only [z, familyZ, truncOp]
      exact hchi_sq_z _
  -- Explicit formula for all five remainders `ς1, ς2, ςf, ςamp, ςs` on `box`!
  let VbaseU_h : ℝ → ℝ → ℝ := fun h x =>
    let lam := Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h)
    χ (lam * x) * (χ (lam * x) - 1) * profF ν β₀ x
  let VbaseV_h : ℝ → ℝ → ℝ := fun h x =>
    let lam := Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h)
    χ (lam * x) * (χ (lam * x) - 1) *
      ((ρ : ℝ) * chartB ρ β₀ K₀ + profW ν β₀ x - (calW β₀ + 2 * h))
  let gMode : ModeIdx → ℝ → ℝ := fun k h => S₀.psiFn k (VbaseU_h h) (VbaseV_h h)
  let cTail : ModeIdx → ModeIdx → ℝ := fun k i => S₀.psiFn k (tailU i) (tailV i)
  let ςFn : ModeIdx → (Fin 4 → ℝ) → ℝ := fun k α =>
    gMode k (familyH0 PF β₀ hβ₀ α) -
      (α 0 * cTail k .frame1 + α 1 * cTail k .frame2 + α 2 * cTail k .fast + α 3 * cTail k .amp)
  -- Helper: on `box`, `u0_fam` agrees on `Ioi 0` with `Vbase(h₀ α) - ∑ α_m tail_m`!
  have hu0_psi : ∀ α ∈ box, ∀ k : ModeIdx,
      let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
      let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
      let y₀m := mkState α
      let u0u := fun x => y₀m.augUu ν ρ χ Fconst x -
        (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x +
          α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x)
      let u0v := fun x => y₀m.augUv ν ρ χ Tconst x -
        (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x +
          α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x)
      S₀.psiFn k u0u u0v = ςFn k α := by
    intro α hα k
    obtain ⟨hb_eq, hh_mem, hV0_x⟩ := hV0_eq α hα
    set h₀ := familyH0 PF β₀ hβ₀ α
    have heqU : ∀ x > 0, (mkState α).augUu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α) x -
        (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x +
          α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x) =
        VbaseU_h h₀ x -
          (α 0 * tailU .frame1 x + α 1 * tailU .frame2 x + α 2 * tailU .fast x + α 3 * tailU .amp x) := by
      intro x hx
      unfold ChartState.augUu
      rw [(hV0_x x).1, hb_eq, abs_of_pos hx]
      dsimp only [VbaseU_h, tailU, familyZ, truncOp, familyB0, FiveModeData.chiU, initStateOfAlpha, ChartState.lam, h₀]
      ring
    have heqV : ∀ x > 0, (mkState α).augUv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) x -
        (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x +
          α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x) =
        VbaseV_h h₀ x -
          (α 0 * tailV .frame1 x + α 1 * tailV .frame2 x + α 2 * tailV .fast x + α 3 * tailV .amp x) := by
      intro x hx
      unfold ChartState.augUv
      rw [(hV0_x x).2, hb_eq, abs_of_pos hx]
      dsimp only [VbaseV_h, tailV, familyZ, truncOp, familyB0, FiveModeData.chiV, initStateOfAlpha, ChartState.lam, ChartState.B, ChartState.yh, ChartState.Wh, h₀]
      ring
    dsimp only
    rw [psiFn_congr_Ioi S₀ k heqU heqV]
    have hVm := hbase₀.2.1 h₀ hh_mem
    have hm1 := htail_mem .frame1 (by simp [selectedModes])
    have hm2 := htail_mem .frame2 (by simp [selectedModes])
    have hmf := htail_mem .fast (by simp [selectedModes])
    have hma := htail_mem .amp (by simp [selectedModes])
    have hsm : ∀ {c : ℝ} {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a₀) →
        MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure a₀) := fun {c} {f} hf => by
      simpa only [Complex.ofReal_mul] using hf.const_mul (c : ℂ)
    have hadd : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a₀) →
        MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a₀) →
        MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a₀) := fun {f} {g} hf hg => by
      have hfun : (fun x => ((f x + g x : ℝ) : ℂ)) = (fun x => (f x : ℂ)) + (fun x => (g x : ℂ)) := by
        funext x; simp only [Pi.add_apply, Complex.ofReal_add]
      rw [hfun]; exact hf.add hg
    rw [psiFn_sub S₀ k hVm.1 hVm.2
        (hadd (hadd (hadd (hsm hm1.1) (hsm hm2.1)) (hsm hmf.1)) (hsm hma.1))
        (hadd (hadd (hadd (hsm hm1.2) (hsm hm2.2)) (hsm hmf.2)) (hsm hma.2)),
      psiFn_add S₀ k (hadd (hadd (hsm hm1.1) (hsm hm2.1)) (hsm hmf.1))
        (hadd (hadd (hsm hm1.2) (hsm hm2.2)) (hsm hmf.2)) (hsm hma.1) (hsm hma.2),
      psiFn_add S₀ k (hadd (hsm hm1.1) (hsm hm2.1)) (hadd (hsm hm1.2) (hsm hm2.2)) (hsm hmf.1) (hsm hmf.2),
      psiFn_add S₀ k (hsm hm1.1) (hsm hm1.2) (hsm hm2.1) (hsm hm2.2),
      psiFn_smul S₀ k (α 0) hm1.1 hm1.2, psiFn_smul S₀ k (α 1) hm2.1 hm2.2,
      psiFn_smul S₀ k (α 2) hmf.1 hmf.2, psiFn_smul S₀ k (α 3) hma.1 hma.2]
  -- Also prove `S₀.psiFn k (augUu) (augUv)` and `S₀.psiFn k (remRu) (remRv)` via biorthogonality!
  have hphi_mem : ∀ j : ModeIdx,
      MemLp (fun x => (S₀.phiU j x : ℂ)) 2 (ouMeasure a₀) ∧
      MemLp (fun x => (S₀.phiV j x : ℂ)) 2 (ouMeasure a₀) := fun j => by
    have hdomU := mem_formDomain_of_ouDomain (PF.coupled β₀ hβ₀).ha ⟨(S₀.phi j : H2Space a₀).1, (Submodule.mem_prod.mp (S₀.phi j).2).1⟩
    have hdomV := mem_formDomain_of_ouDomain (PF.coupled β₀ hβ₀).ha ⟨(S₀.phi j : H2Space a₀).2, (Submodule.mem_prod.mp (S₀.phi j).2).2⟩
    have haeU : ((S₀.phi j : H2Space a₀).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (S₀.phiU j x : ℂ) := by
      filter_upwards [(ouRep_spec (PF.coupled β₀ hβ₀).ha hdomU).2.1, ae_ouMeasure_pos a₀] with x h1 h2
      rw [h1]; apply Complex.ext
      · simp [FiveModeData.phiU, abs_of_pos h2]
      · simp [(S₀.hphi_real j x h2.le).1]
    have haeV : ((S₀.phi j : H2Space a₀).2 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (S₀.phiV j x : ℂ) := by
      filter_upwards [(ouRep_spec (PF.coupled β₀ hβ₀).ha hdomV).2.1, ae_ouMeasure_pos a₀] with x h1 h2
      rw [h1]; apply Complex.ext
      · simp [FiveModeData.phiV, abs_of_pos h2]
      · simp [(S₀.hphi_real j x h2.le).2]
    exact ⟨(Lp.memLp _).ae_eq haeU, (Lp.memLp _).ae_eq haeV⟩
  have hsm_lp : ∀ {c : ℝ} {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a₀) →
      MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure a₀) := fun {c} {f} hf => by
    have hfun : (fun x => ((c * f x : ℝ) : ℂ)) = fun x => (c : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
    rw [hfun]; exact hf.const_mul (c : ℂ)
  have hadd_lp : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a₀) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a₀) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a₀) := fun {f} {g} hf hg => by
    have hfun : (fun x => ((f x + g x : ℝ) : ℂ)) = (fun x => (f x : ℂ)) + (fun x => (g x : ℂ)) := by
      funext x; simp only [Pi.add_apply, Complex.ofReal_add]
    rw [hfun]; exact hf.add hg
  have hsub_lp : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a₀) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a₀) →
      MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure a₀) := fun {f} {g} hf hg => by
    have hfun : (fun x => ((f x - g x : ℝ) : ℂ)) = (fun x => (f x : ℂ)) - (fun x => (g x : ℂ)) := by
      funext x; simp only [Pi.sub_apply, Complex.ofReal_sub]
    rw [hfun]; exact hf.sub hg
  have haug_psi : ∀ α ∈ box, ∀ k : ModeIdx,
      let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
      let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
      let y₀m := mkState α
      S₀.psiFn k (y₀m.augUu ν ρ χ Fconst) (y₀m.augUv ν ρ χ Tconst) =
        (match k with
        | .frame1 => α 0
        | .frame2 => α 1
        | .fast => α 2
        | .amp => α 3
        | .weak => 0) + ςFn k α := by
    intro α hα k
    obtain ⟨hb_eq, hh_mem, hV0_x⟩ := hV0_eq α hα
    set h₀ := familyH0 PF β₀ hβ₀ α
    set Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
    set Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
    set y₀m := mkState α
    set u0u := fun x => y₀m.augUu ν ρ χ Fconst x -
      (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x + α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x)
    set u0v := fun x => y₀m.augUv ν ρ χ Tconst x -
      (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x + α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x)
    -- `u0u, u0v` are `MemLp` because on `Ioi 0` they agree with `Vbase - ∑ α_m tail_m`!
    have hu0_mem : MemLp (fun x => (u0u x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (u0v x : ℂ)) 2 (ouMeasure a₀) := by
      have hVm := hbase₀.2.1 h₀ hh_mem
      have hm1 := htail_mem .frame1 (by simp [selectedModes])
      have hm2 := htail_mem .frame2 (by simp [selectedModes])
      have hmf := htail_mem .fast (by simp [selectedModes])
      have hma := htail_mem .amp (by simp [selectedModes])
      have hru := hsub_lp hVm.1 (hadd_lp (hadd_lp (hadd_lp (hsm_lp (c := α 0) hm1.1) (hsm_lp (c := α 1) hm2.1)) (hsm_lp (c := α 2) hmf.1)) (hsm_lp (c := α 3) hma.1))
      have hrv := hsub_lp hVm.2 (hadd_lp (hadd_lp (hadd_lp (hsm_lp (c := α 0) hm1.2) (hsm_lp (c := α 1) hm2.2)) (hsm_lp (c := α 2) hmf.2)) (hsm_lp (c := α 3) hma.2))
      constructor
      · refine hru.ae_eq ?_; filter_upwards [ae_ouMeasure_pos a₀] with x hx
        congr 1; dsimp only [u0u, ChartState.augUu]
        rw [(hV0_x x).1, hb_eq, abs_of_pos hx]
        dsimp only [VbaseU_h, tailU, familyZ, truncOp, familyB0, FiveModeData.chiU, initStateOfAlpha, ChartState.lam, h₀]
        ring
      · refine hrv.ae_eq ?_; filter_upwards [ae_ouMeasure_pos a₀] with x hx
        congr 1; dsimp only [u0v, ChartState.augUv]
        rw [(hV0_x x).2, hb_eq, abs_of_pos hx]
        dsimp only [VbaseV_h, tailV, familyZ, truncOp, familyB0, FiveModeData.chiV, initStateOfAlpha, ChartState.lam, ChartState.B, ChartState.yh, ChartState.Wh, h₀]
        ring
    have heqU : y₀m.augUu ν ρ χ Fconst = fun x =>
        (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x + α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x) + u0u x := by
      funext x; dsimp only [u0u]; ring
    have heqV : y₀m.augUv ν ρ χ Tconst = fun x =>
        (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x + α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x) + u0v x := by
      funext x; dsimp only [u0v]; ring
    dsimp only
    rw [heqU, heqV]
    have hp1' := hphi_mem .frame1; have hp2' := hphi_mem .frame2
    have hpf' := hphi_mem .fast; have hpa' := hphi_mem .amp
    rw [psiFn_add S₀ k
        (hadd_lp (hadd_lp (hadd_lp (hsm_lp hp1'.1) (hsm_lp hp2'.1)) (hsm_lp hpf'.1)) (hsm_lp hpa'.1))
        (hadd_lp (hadd_lp (hadd_lp (hsm_lp hp1'.2) (hsm_lp hp2'.2)) (hsm_lp hpf'.2)) (hsm_lp hpa'.2))
        hu0_mem.1 hu0_mem.2,
      psiFn_add S₀ k (hadd_lp (hadd_lp (hsm_lp hp1'.1) (hsm_lp hp2'.1)) (hsm_lp hpf'.1))
        (hadd_lp (hadd_lp (hsm_lp hp1'.2) (hsm_lp hp2'.2)) (hsm_lp hpf'.2)) (hsm_lp hpa'.1) (hsm_lp hpa'.2),
      psiFn_add S₀ k (hadd_lp (hsm_lp hp1'.1) (hsm_lp hp2'.1)) (hadd_lp (hsm_lp hp1'.2) (hsm_lp hp2'.2))
        (hsm_lp hpf'.1) (hsm_lp hpf'.2),
      psiFn_add S₀ k (hsm_lp hp1'.1) (hsm_lp hp1'.2) (hsm_lp hp2'.1) (hsm_lp hp2'.2),
      psiFn_smul S₀ k (α 0) hp1'.1 hp1'.2, psiFn_smul S₀ k (α 1) hp2'.1 hp2'.2,
      psiFn_smul S₀ k (α 2) hpf'.1 hpf'.2, psiFn_smul S₀ k (α 3) hpa'.1 hpa'.2,
      psiFn_phi_eq_delta S₀ k .frame1, psiFn_phi_eq_delta S₀ k .frame2,
      psiFn_phi_eq_delta S₀ k .fast, psiFn_phi_eq_delta S₀ k .amp,
      hu0_psi α hα k]
    cases k <;> simp
  -- Smoothness AND `|ςFn k α| + ‖fderivWithin ℝ (ςFn k) box α‖ ≤ P₀ ^ (-C.H0)` for all 5 modes!
  have hς_smooth_and_bd : ∀ k : ModeIdx,
      ContDiffOn ℝ ∞ (ςFn k) box ∧
      ∀ α ∈ box, |ςFn k α| + ‖fderivWithin ℝ (ςFn k) box α‖ ≤ P₀ ^ (-C.H0) := by
    intro k
    -- Note `box` is a product of nondegenerate closed intervals `Icc (-r m) (r m)` ⇒ `UniqueDiffOn ℝ box`!
    let r : Fin 4 → ℝ := ![Δb₀, Δb₀, Pf.recip a₀ * Δ₀ / P₀, Pamp.recip a₀ * P₀ * Δ₀]
    have hr_pos : ∀ m : Fin 4, 0 < r m := by
      intro m; fin_cases m
      · exact hΔb₀_pos
      · exact hΔb₀_pos
      · exact div_pos (mul_pos (Pf.recip_pos ha₀0.le) hΔ₀_pos) hP₀0
      · exact mul_pos (mul_pos (Pamp.recip_pos ha₀0.le) hP₀0) hΔ₀_pos
    have hbox_pi : box = Set.univ.pi (fun m : Fin 4 => Icc (-(2 * r m)) (2 * r m)) := by
      ext α; simp only [box, Set.mem_ofPred_eq, InAlphaRange, mem_univ_pi, mem_Icc]
      have hr0 : r 0 = Δb₀ := rfl
      have hr1 : r 1 = Δb₀ := rfl
      have hr2 : 2 * r 2 = 2 * Pf.recip a₀ * Δ₀ / P₀ := by show 2 * (Pf.recip a₀ * Δ₀ / P₀) = _; ring
      have hr3 : 2 * r 3 = 2 * Pamp.recip a₀ * P₀ * Δ₀ := by show 2 * (Pamp.recip a₀ * P₀ * Δ₀) = _; ring
      constructor
      · rintro ⟨h0, h1, h2, h3⟩ m
        fin_cases m
        · exact abs_le.mp (by change |α 0| ≤ 2 * r 0; rw [hr0]; exact h0)
        · exact abs_le.mp (by change |α 1| ≤ 2 * r 1; rw [hr1]; exact h1)
        · exact abs_le.mp (by change |α 2| ≤ 2 * r 2; rw [hr2]; exact h2)
        · exact abs_le.mp (by change |α 3| ≤ 2 * r 3; rw [hr3]; exact h3)
      · intro h
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h0 := h 0; rw [hr0] at h0; exact abs_le.mpr h0
        · have h1 := h 1; rw [hr1] at h1; exact abs_le.mpr h1
        · have h2 := h 2; rw [hr2] at h2; exact abs_le.mpr h2
        · have h3 := h 3; rw [hr3] at h3; exact abs_le.mpr h3
    have hud_box : UniqueDiffOn ℝ box := by
      rw [hbox_pi]
      refine uniqueDiffOn_convex (convex_pi fun m _ => convex_Icc _ _) ⟨0, ?_⟩
      rw [interior_pi_set Set.finite_univ]
      intro m _
      simp only [Pi.zero_apply, interior_Icc, mem_Ioo]
      exact ⟨by linarith only [hr_pos m], by linarith only [hr_pos m]⟩
    -- `familyB0` is a continuous linear map on `Fin 4 → ℝ`
    let L_b0 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      S₀.pinCoeff .frame1 • ContinuousLinearMap.proj (0 : Fin 4) +
      S₀.pinCoeff .frame2 • ContinuousLinearMap.proj (1 : Fin 4) +
      S₀.pinCoeff .fast • ContinuousLinearMap.proj (2 : Fin 4) +
      S₀.pinCoeff .amp • ContinuousLinearMap.proj (3 : Fin 4)
    have hLb0_apply : ∀ v : Fin 4 → ℝ, L_b0 v = familyB0 PF β₀ hβ₀ v := fun v => by
      simp only [L_b0, familyB0, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
    let L_tail : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      cTail k .frame1 • ContinuousLinearMap.proj (0 : Fin 4) +
      cTail k .frame2 • ContinuousLinearMap.proj (1 : Fin 4) +
      cTail k .fast • ContinuousLinearMap.proj (2 : Fin 4) +
      cTail k .amp • ContinuousLinearMap.proj (3 : Fin 4)
    have hLtail_apply : ∀ v : Fin 4 → ℝ, L_tail v =
        v 0 * cTail k .frame1 + v 1 * cTail k .frame2 + v 2 * cTail k .fast + v 3 * cTail k .amp := fun v => by
      simp only [L_tail, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
    have hh0_cd : ContDiffOn ℝ ∞ (familyH0 PF β₀ hβ₀) box := by
      have harg : ContDiffOn ℝ ∞ (fun α => 1 + 2 * L_b0 α) box :=
        contDiffOn_const.add (contDiffOn_const.mul L_b0.contDiff.contDiffOn)
      have hpos : ∀ α ∈ box, 1 + 2 * L_b0 α ≠ 0 := fun α hα => by
        rw [hLb0_apply α]
        have h := (abs_le.mp ((hb0_bd α hα).trans hNbΔ_le)).1; linarith only [h]
      have hlog := harg.log hpos
      have hdiv := hlog.div_const 2
      exact hdiv.congr fun α _ => by unfold familyH0; rw [hLb0_apply]
    have hh0_maps : MapsTo (familyH0 PF β₀ hβ₀) box (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      fun α hα => (hV0_eq α hα).2.1
    have hcd : ContDiffOn ℝ ∞ (ςFn k) box := by
      have hg_cd := (hbase₀.1 k).1.comp hh0_cd hh0_maps
      have hsub := hg_cd.sub L_tail.contDiff.contDiffOn
      exact hsub.congr fun α _ => by dsimp only [ςFn, Function.comp_apply]; rw [hLtail_apply]
    refine ⟨hcd, fun α hα => ?_⟩
    -- Compute `fderivWithin ℝ (ςFn k) box α` via chain rule (`HasFDerivWithinAt`)!
    have hh_mem : familyH0 PF β₀ hβ₀ α ∈ Icc (-1 / 2 : ℝ) (1 / 2) := hh0_maps hα
    have hb_le : |familyB0 PF β₀ hβ₀ α| ≤ 1 / 4 := (hb0_bd α hα).trans hNbΔ_le
    have h12_lo : 1 / 2 ≤ 1 + 2 * familyB0 PF β₀ hβ₀ α := by linarith only [(abs_le.mp hb_le).1]
    have h12_pos : 0 < 1 + 2 * familyB0 PF β₀ hβ₀ α := by linarith only [h12_lo]
    -- `familyH0` is strictly inside `Ioo (-1/2) (1/2)`! Wait: check `h12_lo`: `log(1/2)/2 = -0.346 > -1/2` and `log(3/2)/2 = 0.203 < 1/2`!
    have hh_ioo : familyH0 PF β₀ hβ₀ α ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      unfold familyH0
      have hb_abs := abs_le.mp hb_le
      constructor
      · have h1 : Real.exp (-1) < 1 / 2 := by
          rw [Real.exp_neg]; have := Real.exp_one_gt_d9
          rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith only [this]
        have h2 := Real.log_lt_log (Real.exp_pos (-1)) (lt_of_lt_of_le h1 h12_lo)
        rw [Real.log_exp] at h2; linarith only [h2]
      · have h1 : (3 / 2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        have h2 := Real.log_lt_log h12_pos (lt_of_le_of_lt (by linarith only [hb_abs.2]) h1)
        rw [Real.log_exp] at h2; linarith only [h2]
    have hg_diffAt : HasDerivAt (gMode k) (deriv (gMode k) (familyH0 PF β₀ hβ₀ α)) (familyH0 PF β₀ hβ₀ α) := by
      have h1 : DifferentiableWithinAt ℝ (gMode k) (Icc (-1 / 2) (1 / 2)) (familyH0 PF β₀ hβ₀ α) :=
        ((hbase₀.1 k).1.differentiableOn (by norm_num)) _ hh_mem
      exact (h1.differentiableAt (Icc_mem_nhds hh_ioo.1 hh_ioo.2)).hasDerivAt
    have hh0_fderiv : HasFDerivAt (familyH0 PF β₀ hβ₀) ((1 + 2 * familyB0 PF β₀ hβ₀ α)⁻¹ • L_b0) α := by
      have h1 : HasFDerivAt (fun v => 1 + 2 * L_b0 v) ((2 : ℝ) • L_b0) α := by
        have h := (hasFDerivAt_const (1 : ℝ) α).add (L_b0.hasFDerivAt.const_mul 2)
        rw [zero_add] at h; exact h
      have h2 : HasFDerivAt (fun v => Real.log (1 + 2 * L_b0 v) / 2)
          ((1 + 2 * L_b0 α)⁻¹ • L_b0) α := by
        have hlog := (Real.hasDerivAt_log (by rw [hLb0_apply]; exact h12_pos.ne')).comp_hasFDerivAt α h1
        have hdiv : HasFDerivAt (fun v => Real.log (1 + 2 * L_b0 v) / 2)
            (((2 : ℝ)⁻¹ : ℝ) • ((1 + 2 * L_b0 α)⁻¹ • ((2 : ℝ) • L_b0))) α :=
          (hlog.const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
            (Eventually.of_forall fun v => div_eq_inv_mul _ _)
        convert hdiv using 1; ext v
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      have heq_f : familyH0 PF β₀ hβ₀ = fun v => Real.log (1 + 2 * L_b0 v) / 2 := by
        funext v; unfold familyH0; rw [hLb0_apply]
      rw [heq_f, ← hLb0_apply]; exact h2
    have hς_fderiv : HasFDerivAt (ςFn k)
        ((deriv (gMode k) (familyH0 PF β₀ hβ₀ α) * (1 + 2 * familyB0 PF β₀ hβ₀ α)⁻¹) • L_b0 - L_tail) α := by
      have hcomp := hg_diffAt.comp_hasFDerivAt α hh0_fderiv
      have hsub := hcomp.sub L_tail.hasFDerivAt
      have heq : ςFn k = gMode k ∘ familyH0 PF β₀ hβ₀ - ⇑L_tail := by
        funext v; dsimp only [ςFn, Function.comp_apply, Pi.sub_apply]; rw [hLtail_apply]
      rw [heq]
      convert hsub using 1; ext v
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hς_fderiv.hasFDerivWithinAt.fderivWithin (hud_box α hα)]
    -- Operator norms of `L_b0` and `L_tail`
    have hLb0_norm : ‖L_b0‖ ≤ 2 + Nfc.eval a₀ + Nfast.eval a₀ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by have := Nfc.eval_nonneg ha₀0.le; have := Nfast.eval_nonneg ha₀0.le; positivity) fun v => ?_
      rw [Real.norm_eq_abs, hLb0_apply]
      unfold familyB0
      have hv : ∀ m : Fin 4, |v m| ≤ ‖v‖ := fun m => by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm v m
      have htri : |v 0 * S₀.pinCoeff .frame1 + v 1 * S₀.pinCoeff .frame2 +
          v 2 * S₀.pinCoeff .fast + v 3 * S₀.pinCoeff .amp| ≤
          |v 0| * |S₀.pinCoeff .frame1| + |v 1| * |S₀.pinCoeff .frame2| +
          |v 2| * |S₀.pinCoeff .fast| + |v 3| * |S₀.pinCoeff .amp| := by
        have t1 := abs_add_le (v 0 * S₀.pinCoeff .frame1 + v 1 * S₀.pinCoeff .frame2 + v 2 * S₀.pinCoeff .fast) (v 3 * S₀.pinCoeff .amp)
        have t2 := abs_add_le (v 0 * S₀.pinCoeff .frame1 + v 1 * S₀.pinCoeff .frame2) (v 2 * S₀.pinCoeff .fast)
        have t3 := abs_add_le (v 0 * S₀.pinCoeff .frame1) (v 1 * S₀.pinCoeff .frame2)
        rw [abs_mul] at t1; rw [abs_mul] at t2; rw [abs_mul, abs_mul] at t3; linarith only [t1, t2, t3]
      have hca1 : |S₀.pinCoeff .amp| ≤ Nfast.eval a₀ := hca_bd.trans (div_le_self (Nfast.eval_nonneg ha₀0.le) hP₀1.le)
      have t0 : |v 0| * |S₀.pinCoeff .frame1| ≤ 1 * ‖v‖ := by rw [hc1, abs_one, mul_one, one_mul]; exact hv 0
      have t1 : |v 1| * |S₀.pinCoeff .frame2| ≤ 1 * ‖v‖ := by rw [hc2, abs_one, mul_one, one_mul]; exact hv 1
      have t2 : |v 2| * |S₀.pinCoeff .fast| ≤ Nfc.eval a₀ * ‖v‖ := by
        calc |v 2| * |S₀.pinCoeff .fast| ≤ ‖v‖ * Nfc.eval a₀ := mul_le_mul (hv 2) hcf_bd (abs_nonneg _) (norm_nonneg v)
          _ = Nfc.eval a₀ * ‖v‖ := mul_comm _ _
      have t3 : |v 3| * |S₀.pinCoeff .amp| ≤ Nfast.eval a₀ * ‖v‖ := by
        calc |v 3| * |S₀.pinCoeff .amp| ≤ ‖v‖ * Nfast.eval a₀ := mul_le_mul (hv 3) hca1 (abs_nonneg _) (norm_nonneg v)
          _ = Nfast.eval a₀ * ‖v‖ := mul_comm _ _
      linarith only [htri, t0, t1, t2, t3]
    have hLtail_norm : ‖L_tail‖ ≤ 4 * P₀ ^ (-(C.H0 + 2)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [Real.norm_eq_abs, hLtail_apply]
      have hv : ∀ m : Fin 4, |v m| ≤ ‖v‖ := fun m => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v m
      have htri : |v 0 * cTail k .frame1 + v 1 * cTail k .frame2 + v 2 * cTail k .fast + v 3 * cTail k .amp| ≤
          |v 0| * |cTail k .frame1| + |v 1| * |cTail k .frame2| +
          |v 2| * |cTail k .fast| + |v 3| * |cTail k .amp| := by
        have t1 := abs_add_le (v 0 * cTail k .frame1 + v 1 * cTail k .frame2 + v 2 * cTail k .fast) (v 3 * cTail k .amp)
        have t2 := abs_add_le (v 0 * cTail k .frame1 + v 1 * cTail k .frame2) (v 2 * cTail k .fast)
        have t3 := abs_add_le (v 0 * cTail k .frame1) (v 1 * cTail k .frame2)
        rw [abs_mul] at t1; rw [abs_mul] at t2; rw [abs_mul, abs_mul] at t3; linarith only [t1, t2, t3]
      have c0 := htail_psi k .frame1 (by simp [selectedModes])
      have c1 := htail_psi k .frame2 (by simp [selectedModes])
      have c2 := htail_psi k .fast (by simp [selectedModes])
      have c3 := htail_psi k .amp (by simp [selectedModes])
      have t0 := mul_le_mul (hv 0) c0 (abs_nonneg _) (norm_nonneg v)
      have t1 := mul_le_mul (hv 1) c1 (abs_nonneg _) (norm_nonneg v)
      have t2 := mul_le_mul (hv 2) c2 (abs_nonneg _) (norm_nonneg v)
      have t3 := mul_le_mul (hv 3) c3 (abs_nonneg _) (norm_nonneg v)
      linarith only [htri, t0, t1, t2, t3]
    -- Value bound `|ςFn k α|` and derivative norm bound
    have hg_bd := (hbase₀.1 k).2 (familyH0 PF β₀ hβ₀ α) hh_mem
    have hg_val : |gMode k (familyH0 PF β₀ hβ₀ α)| ≤ P₀ ^ (-(C.H0 + 4)) := by linarith only [hg_bd, abs_nonneg (deriv (gMode k) (familyH0 PF β₀ hβ₀ α))]
    have hg_der : |deriv (gMode k) (familyH0 PF β₀ hβ₀ α)| ≤ P₀ ^ (-(C.H0 + 4)) := by linarith only [hg_bd, abs_nonneg (gMode k (familyH0 PF β₀ hβ₀ α))]
    have hα_norm : ‖α‖ ≤ 2 * P₀ * Δ₀ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro m; rw [Real.norm_eq_abs]; fin_cases m
      · exact hα.1.trans (by nlinarith only [hΔb₀_le, hP₀1, hΔ₀_pos])
      · exact hα.2.1.trans (by nlinarith only [hΔb₀_le, hP₀1, hΔ₀_pos])
      · have : 2 * Pf.recip a₀ * Δ₀ / P₀ ≤ 2 * P₀ * Δ₀ := by
          have h1 : 2 * Pf.recip a₀ * Δ₀ / P₀ ≤ 2 * 1 * Δ₀ / 1 :=
            div_le_div₀ (by positivity) (by nlinarith only [hPf_rec, hΔ₀_pos]) zero_lt_one hP₀1.le
          nlinarith only [h1, hP₀1, hΔ₀_pos]
        exact hα.2.2.1.trans this
      · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPamp_rec (by norm_num : (0 : ℝ) ≤ 2)) (mul_nonneg hP₀0.le hΔ₀_pos.le)
        exact hα.2.2.2.trans (by linarith only [this])
    have hval_bd : |ςFn k α| ≤ (1 / 2) * P₀ ^ (-C.H0) := by
      have htri : |ςFn k α| ≤ |gMode k (familyH0 PF β₀ hβ₀ α)| + |L_tail α| := by
        have : ςFn k α = gMode k (familyH0 PF β₀ hβ₀ α) - L_tail α := by dsimp only [ςFn]; rw [hLtail_apply]
        rw [this]; exact abs_sub _ _
      have hLt : |L_tail α| ≤ 4 * P₀ ^ (-(C.H0 + 2)) * (2 * P₀ * Δ₀) := by
        calc |L_tail α| = ‖L_tail α‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L_tail‖ * ‖α‖ := L_tail.le_opNorm α
          _ ≤ (4 * P₀ ^ (-(C.H0 + 2))) * (2 * P₀ * Δ₀) := mul_le_mul hLtail_norm hα_norm (norm_nonneg _) (by positivity)
      have h1 : P₀ ^ (-(C.H0 + 4)) ≤ (1 / 4) * P₀ ^ (-C.H0) := by
        have heq : P₀ ^ (-(C.H0 + 4)) = P₀ ^ (-4 : ℝ) * P₀ ^ (-C.H0) := by rw [← Real.rpow_add hP₀0]; congr 1; ring
        rw [heq]
        have hP4 : P₀ ^ (-4 : ℝ) ≤ 1 / 4 := by
          rw [Real.rpow_neg hP₀0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            inv_le_comm₀ (pow_pos hP₀0 4) (by norm_num)]
          exact (show (1 / 4 : ℝ)⁻¹ ≤ P₀ by linarith only [hP₀8]).trans (le_self_pow₀ hP₀1.le (by norm_num))
        exact mul_le_mul_of_nonneg_right hP4 (Real.rpow_nonneg hP₀0.le _)
      have h2 : 4 * P₀ ^ (-(C.H0 + 2)) * (2 * P₀ * Δ₀) ≤ (1 / 4) * P₀ ^ (-C.H0) := by
        have heq : 4 * P₀ ^ (-(C.H0 + 2)) * (2 * P₀ * Δ₀) = (8 * Δ₀ / P₀) * P₀ ^ (-C.H0) := by
          have hp : P₀ ^ (-(C.H0 + 2)) * P₀ = P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := by
            calc P₀ ^ (-(C.H0 + 2)) * P₀ = P₀ ^ (-(C.H0 + 2)) * P₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = P₀ ^ (-(C.H0 + 2) + 1) := (Real.rpow_add hP₀0 _ _).symm
              _ = P₀ ^ (-1 + -C.H0) := by congr 1; ring
              _ = P₀ ^ (-1 : ℝ) * P₀ ^ (-C.H0) := Real.rpow_add hP₀0 _ _
          rw [show 4 * P₀ ^ (-(C.H0 + 2)) * (2 * P₀ * Δ₀) = 8 * Δ₀ * (P₀ ^ (-(C.H0 + 2)) * P₀) by ring,
            hp, Real.rpow_neg_one]; ring
        rw [heq]
        have h8 : 8 * Δ₀ / P₀ ≤ 1 / 4 := by rw [div_le_iff₀ hP₀0]; linarith only [hΔ₀_le1, hP₀8]
        exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hP₀0.le _)
      linarith only [htri, hg_val, hLt, h1, h2]
    have hder_bd : ‖(deriv (gMode k) (familyH0 PF β₀ hβ₀ α) * (1 + 2 * familyB0 PF β₀ hβ₀ α)⁻¹) • L_b0 - L_tail‖ ≤
        (1 / 2) * P₀ ^ (-C.H0) := by
      have htri := norm_sub_le ((deriv (gMode k) (familyH0 PF β₀ hβ₀ α) * (1 + 2 * familyB0 PF β₀ hβ₀ α)⁻¹) • L_b0) L_tail
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos h12_pos] at htri
      have hinv2 : (1 + 2 * familyB0 PF β₀ hβ₀ α)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h12_pos (by norm_num)]; linarith only [h12_lo]
      have hsm_tail := hβ_tail β₀ hβ_tail'
      rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hsm_tail
      have htail_P : N_tail_poly.eval a₀ / P₀ ≤ 1 / 16 :=
        (div_le_div_of_nonneg_left (N_tail_poly.eval_nonneg ha₀0.le) hβ₀_pos hβ₀_le_P₀).trans hsm_tail
      have h2Lb : 2 * (2 + Nfc.eval a₀ + Nfast.eval a₀) ≤ P₀ := by
        have hle_tail : 2 * (2 + Nfc.eval a₀ + Nfast.eval a₀) ≤ N_tail_poly.eval a₀ := by
          have h4m : (1 : ℝ) ≤ (4 : ℝ) ^ m_tail := one_le_pow₀ (by norm_num)
          have hXc1 : (1 : ℝ) ≤ (1 + C.Xc) ^ 3 := one_le_pow₀ (by linarith only [C.hXc_pos])
          have hA1m : (1 : ℝ) ≤ (A1.pow m_tail).eval a₀ := by
            rw [PosPoly.eval_pow]; apply one_le_pow₀
            have := PosPoly.eval_linear 1 1 one_pos zero_le_one a₀; dsimp only [A1]; linarith only [this, ha₀0]
          dsimp only [N_tail_poly]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]
          have h1 := N_row_prod.eval_nonneg ha₀0.le; have h2 := Nbase.eval_nonneg ha₀0.le
          have h3 := Nfc.eval_nonneg ha₀0.le; have h4 := Nfast.eval_nonneg ha₀0.le; have h5 := M₀.eval_nonneg ha₀0.le
          have hA1m' : (1 : ℝ) ≤ A1.eval a₀ ^ m_tail := by simpa only [PosPoly.eval_pow] using hA1m
          have hfac1 : (1 : ℝ) ≤ (4 : ℝ) ^ m_tail * 64 * (1 + C.Xc) ^ 3 := by nlinarith only [h4m, hXc1]
          have hfac2 : 2 * (2 + Nfc.eval a₀ + Nfast.eval a₀) ≤
              2 * (N_row_prod.eval a₀ + Nbase.eval a₀ ^ 2 + (4 + (Nfc.eval a₀ + Nfast.eval a₀))) := by
            nlinarith only [h1, h2, h3, h4]
          have hfac3 : (1 : ℝ) ≤ (1 + M₀.eval a₀) * A1.eval a₀ ^ m_tail := by nlinarith only [h5, hA1m']
          have hfac1' : (2 : ℝ) ≤ (4 : ℝ) ^ m_tail * 64 * (1 + C.Xc) ^ 3 := by nlinarith only [h4m, hXc1]
          have hnn : 0 ≤ N_row_prod.eval a₀ + Nbase.eval a₀ ^ 2 + (4 + (Nfc.eval a₀ + Nfast.eval a₀)) := by
            nlinarith only [h1, h2, h3, h4]
          have hmul := mul_le_mul hfac1' (mul_le_mul_of_nonneg_left hfac3 hnn) (by linarith only [hnn]) (by linarith only [hfac1'])
          linarith only [hfac2, hmul]
        have hP := (div_le_iff₀ hP₀0).mp htail_P
        linarith only [hle_tail, hP, hP₀0]
      have h1 : |deriv (gMode k) (familyH0 PF β₀ hβ₀ α)| * (1 + 2 * familyB0 PF β₀ hβ₀ α)⁻¹ * ‖L_b0‖ ≤
          (1 / 4) * P₀ ^ (-C.H0) := by
        calc |deriv (gMode k) (familyH0 PF β₀ hβ₀ α)| * (1 + 2 * familyB0 PF β₀ hβ₀ α)⁻¹ * ‖L_b0‖
            ≤ P₀ ^ (-(C.H0 + 4)) * 2 * (2 + Nfc.eval a₀ + Nfast.eval a₀) :=
              mul_le_mul (mul_le_mul hg_der hinv2 (inv_nonneg.mpr h12_pos.le) (Real.rpow_nonneg hP₀0.le _))
                hLb0_norm (norm_nonneg _) (by positivity)
          _ = P₀ ^ (-(C.H0 + 4)) * (2 * (2 + Nfc.eval a₀ + Nfast.eval a₀)) := by ring
          _ ≤ P₀ ^ (-(C.H0 + 4)) * P₀ := mul_le_mul_of_nonneg_left h2Lb (Real.rpow_nonneg hP₀0.le _)
          _ = P₀ ^ (-3 : ℝ) * P₀ ^ (-C.H0) := by
              calc P₀ ^ (-(C.H0 + 4)) * P₀ = P₀ ^ (-(C.H0 + 4)) * P₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = P₀ ^ (-(C.H0 + 4) + 1) := (Real.rpow_add hP₀0 _ _).symm
                _ = P₀ ^ (-3 + -C.H0) := by congr 1; ring
                _ = P₀ ^ (-3 : ℝ) * P₀ ^ (-C.H0) := Real.rpow_add hP₀0 _ _
          _ ≤ (1 / 4) * P₀ ^ (-C.H0) := by
              have hP3 : P₀ ^ (-3 : ℝ) ≤ 1 / 4 := by
                rw [Real.rpow_neg hP₀0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                  inv_le_comm₀ (pow_pos hP₀0 3) (by norm_num)]
                exact (show (1 / 4 : ℝ)⁻¹ ≤ P₀ by linarith only [hP₀8]).trans (le_self_pow₀ hP₀1.le (by norm_num))
              exact mul_le_mul_of_nonneg_right hP3 (Real.rpow_nonneg hP₀0.le _)
      have h2 : 4 * P₀ ^ (-(C.H0 + 2)) ≤ (1 / 4) * P₀ ^ (-C.H0) := by
        have heq : 4 * P₀ ^ (-(C.H0 + 2)) = (4 / P₀ ^ 2) * P₀ ^ (-C.H0) := by
          have hp : P₀ ^ (-(C.H0 + 2)) = P₀ ^ (-2 : ℝ) * P₀ ^ (-C.H0) := by rw [← Real.rpow_add hP₀0]; congr 1; ring
          rw [hp, Real.rpow_neg hP₀0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [heq]
        have h4 : 4 / P₀ ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (sq_pos_of_pos hP₀0)]; nlinarith only [hP₀8]
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hP₀0.le _)
      linarith only [htri, h1, hLtail_norm, h2]
    linarith only [hval_bd, hder_bd]
  -- Now prove that on `box`, the 5 target remainders `ς1, ς2, ςf, ςamp, ςs` equal `ςFn`!
  let ς1 : (Fin 4 → ℝ) → ℝ := fun α =>
    (mkState α).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
      (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ .frame1 - α 0
  let ς2 : (Fin 4 → ℝ) → ℝ := fun α =>
    (mkState α).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
      (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ .frame2 - α 1
  let ςf : (Fin 4 → ℝ) → ℝ := fun α =>
    (mkState α).fastZf PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
      (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ - α 2
  let ςamp : (Fin 4 → ℝ) → ℝ := fun α =>
    (mkState α).modeQ PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
      (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ .amp - α 3
  let ςs : (Fin 4 → ℝ) → ℝ := fun α =>
    (mkState α).modeQ PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
      (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀ .weak
  have hς_eq_on : ∀ α ∈ box,
      ς1 α = ςFn .frame1 α ∧ ς2 α = ςFn .frame2 α ∧ ςf α = ςFn .fast α ∧
      ςamp α = ςFn .amp α ∧ ςs α = ςFn .weak α := by
    intro α hα
    have hrem_psi : ∀ j ∈ unstableModes,
        S₀.psiFn j ((mkState α).remRu PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀)
          ((mkState α).remRv PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α)
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α) hβ₀) =
        S₀.psiFn j ((mkState α).augUu ν ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ α))
          ((mkState α).augUv ν ρ χ (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ α)) := by
      intro j hj
      -- `remR = augU - q_w φ_w - q_a φ_a`, and `ψ_j(φ_w) = ψ_j(φ_a) = 0` for `j ∈ unstableModes`!
      set Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
      set Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
      set y₀m := mkState α
      have haug_m : MemLp (fun x => (y₀m.augUu ν ρ χ Fconst x : ℂ)) 2 (ouMeasure a₀) ∧
          MemLp (fun x => (y₀m.augUv ν ρ χ Tconst x : ℂ)) 2 (ouMeasure a₀) := by
        obtain ⟨hb_eq, hh_mem, hV0_x⟩ := hV0_eq α hα
        set h₀ := familyH0 PF β₀ hβ₀ α
        have hVm := hbase₀.2.1 h₀ hh_mem
        have hm1 := htail_mem .frame1 (by simp [selectedModes])
        have hm2 := htail_mem .frame2 (by simp [selectedModes])
        have hmf := htail_mem .fast (by simp [selectedModes])
        have hma := htail_mem .amp (by simp [selectedModes])
        have hp1' := hphi_mem .frame1; have hp2' := hphi_mem .frame2
        have hpf' := hphi_mem .fast; have hpa' := hphi_mem .amp
        have hru := hadd_lp (hadd_lp (hadd_lp (hadd_lp (hsm_lp (c := α 0) hp1'.1) (hsm_lp (c := α 1) hp2'.1)) (hsm_lp (c := α 2) hpf'.1)) (hsm_lp (c := α 3) hpa'.1))
          (hsub_lp hVm.1 (hadd_lp (hadd_lp (hadd_lp (hsm_lp (c := α 0) hm1.1) (hsm_lp (c := α 1) hm2.1)) (hsm_lp (c := α 2) hmf.1)) (hsm_lp (c := α 3) hma.1)))
        have hrv := hadd_lp (hadd_lp (hadd_lp (hadd_lp (hsm_lp (c := α 0) hp1'.2) (hsm_lp (c := α 1) hp2'.2)) (hsm_lp (c := α 2) hpf'.2)) (hsm_lp (c := α 3) hpa'.2))
          (hsub_lp hVm.2 (hadd_lp (hadd_lp (hadd_lp (hsm_lp (c := α 0) hm1.2) (hsm_lp (c := α 1) hm2.2)) (hsm_lp (c := α 2) hmf.2)) (hsm_lp (c := α 3) hma.2)))
        constructor
        · refine hru.ae_eq ?_; filter_upwards [ae_ouMeasure_pos a₀] with x hx
          congr 1; unfold ChartState.augUu; rw [(hV0_x x).1, hb_eq, abs_of_pos hx]
          dsimp only [VbaseU_h, tailU, familyZ, truncOp, familyB0, FiveModeData.chiU, initStateOfAlpha, ChartState.lam, h₀]
          ring
        · refine hrv.ae_eq ?_; filter_upwards [ae_ouMeasure_pos a₀] with x hx
          congr 1; unfold ChartState.augUv; rw [(hV0_x x).2, hb_eq, abs_of_pos hx]
          dsimp only [VbaseV_h, tailV, familyZ, truncOp, familyB0, FiveModeData.chiV, initStateOfAlpha, ChartState.lam, ChartState.B, ChartState.yh, ChartState.Wh, h₀]
          ring
      have hpw := hphi_mem .weak; have hpa := hphi_mem .amp
      unfold ChartState.remRu ChartState.remRv
      rw [psiFn_sub S₀ j (hsub_lp haug_m.1 (hsm_lp hpw.1)) (hsub_lp haug_m.2 (hsm_lp hpw.2)) (hsm_lp hpa.1) (hsm_lp hpa.2),
        psiFn_sub S₀ j haug_m.1 haug_m.2 (hsm_lp hpw.1) (hsm_lp hpw.2),
        psiFn_smul S₀ j _ hpw.1 hpw.2, psiFn_smul S₀ j _ hpa.1 hpa.2,
        psiFn_phi_eq_delta S₀ j .weak, psiFn_phi_eq_delta S₀ j .amp]
      have hne_w : j ≠ .weak := by intro h; subst h; simp [unstableModes] at hj
      have hne_a : j ≠ .amp := by intro h; subst h; simp [unstableModes] at hj
      simp only [hne_w, hne_a, ↓reduceIte]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ς1, ChartState.frameA]
      rw [hc1, one_mul, hrem_psi .frame1 (by simp [unstableModes]), haug_psi α hα .frame1]; ring
    · dsimp only [ς2, ChartState.frameA]
      rw [hc2, one_mul, hrem_psi .frame2 (by simp [unstableModes]), haug_psi α hα .frame2]; ring
    · dsimp only [ςf, ChartState.fastZf]
      rw [hrem_psi .fast (by simp [unstableModes]), haug_psi α hα .fast]; ring
    · dsimp only [ςamp, ChartState.modeQ]
      rw [haug_psi α hα .amp]; ring
    · dsimp only [ςs, ChartState.modeQ]
      rw [haug_psi α hα .weak]; ring
  -- `ContDiffOn` and `fderivWithin` transfer from `ςFn` to `ς1..ςs` on `box`!
  have hς_transfer : ∀ (f : (Fin 4 → ℝ) → ℝ) (k : ModeIdx),
      (∀ α ∈ box, f α = ςFn k α) →
      ContDiffOn ℝ ∞ f box ∧ ∀ α ∈ box, |f α| + ‖fderivWithin ℝ f box α‖ ≤ P₀ ^ (-C.H0) := by
    intro f k heq
    have h1 := hς_smooth_and_bd k
    refine ⟨h1.1.congr heq, fun α hα => ?_⟩
    rw [heq α hα, fderivWithin_congr heq (heq α hα)]
    exact h1.2 α hα
  have hς1 := hς_transfer ς1 .frame1 fun α hα => (hς_eq_on α hα).1
  have hς2 := hς_transfer ς2 .frame2 fun α hα => (hς_eq_on α hα).2.1
  have hςf := hς_transfer ςf .fast fun α hα => (hς_eq_on α hα).2.2.1
  have hςa := hς_transfer ςamp .amp fun α hα => (hς_eq_on α hα).2.2.2.1
  have hςs := hς_transfer ςs .weak fun α hα => (hς_eq_on α hα).2.2.2.2
  refine ⟨hς1.1, hς2.1, hςf.1, hςa.1, hςs.1, fun α hα => ?_, ?_⟩
  · -- Pointwise properties on `box`
    set Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
    set Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
    set y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
    set y₀m := mkState α
    set V0u := y₀m.cutVu ν ρ χ Fconst
    set V0v := y₀m.cutVv ν ρ χ Tconst
    set u0u := fun x => y₀m.augUu ν ρ χ Fconst x -
      (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x +
        α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x)
    set u0v := fun x => y₀m.augUv ν ρ χ Tconst x -
      (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x +
        α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x)
    set Qu0u := fun x => u0u x -
      S₀.psiFn .weak u0u u0v * S₀.phiU .weak x - S₀.psiFn .amp u0u u0v * S₀.phiU .amp x
    set Qu0v := fun x => u0v x -
      S₀.psiFn .weak u0u u0v * S₀.phiV .weak x - S₀.psiFn .amp u0u u0v * S₀.phiV .amp x
    set κ₀ := α 0 * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
      α 1 * (S₀.pinCoeff .frame2 - S₀.kMode .frame2) +
      α 2 * (S₀.pinCoeff .fast - S₀.kMode .fast) +
      pinFnAt wPin ν β₀ Qu0u Qu0v
    obtain ⟨hb_eq, hh_mem, hV0_x⟩ := hV0_eq α hα
    -- (1) `pinFnAt V0u V0v = 0`
    have hpin_V0 : pinFnAt wPin ν β₀ V0u V0v = 0 := by
      -- On the support of `wPin(c₀ + P₀(x - 1))`, `|x - 1| ≤ (1 + |c₀|)/P₀ ≤ 1/2`, so `x ∈ [1/2, 3/2] ⊆ [0, C.Xc]`,
      -- where `VbaseV x = 0` and `κ₁(x) = 1`, so `V0v x = ∑ α_i chiV_i x`!
      have hpin_eq : pinFnAt wPin ν β₀ V0u V0v =
          pinFnAt wPin ν β₀
            (fun x => α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
              α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x)
            (fun x => α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
              α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x) := by
        unfold pinFnAt pinRaw
        congr 2
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        by_cases hη : 1 ≤ |innerC0 + P₀ * (x - 1)|
        · rw [S₀.hwPin.2.1 _ hη, zero_mul, zero_mul]
        · push Not at hη
          have hc0 := (abs_le.mp abs_innerC0_le)
          have hP_xm1 : |P₀ * (x - 1)| ≤ 101 := by
            have h1 := abs_sub (innerC0 + P₀ * (x - 1)) innerC0
            rw [add_sub_cancel_left] at h1
            linarith only [h1, hη, abs_innerC0_le]
          rw [abs_mul, abs_of_pos hP₀0] at hP_xm1
          have hx_le2 : x ≤ 2 := by
            have hxm1 : |x - 1| ≤ 1 := le_of_mul_le_mul_left (by linarith only [hP_xm1, hP₀8] : P₀ * |x - 1| ≤ P₀ * 1) hP₀0
            linarith only [(abs_le.mp hxm1).2]
          have hx_pos : 0 < x := hx.out
          have hlam_pos : 0 < y₀.lam ρ := Real.exp_pos _
          have hlamx : |y₀.lam ρ * x| ≤ C.R := by
            rw [abs_mul, abs_of_pos hlam_pos, abs_of_pos hx_pos]
            exact (mul_le_mul_of_nonneg_left (by linarith only [hx_le2, hXc6]) hlam_pos.le).trans
              (hlam_small _ hh_mem)
          have hV0v_eq : V0v x = α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
              α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x := by
            dsimp only [V0v]
            rw [(hV0_x x).2, abs_of_pos hx_pos]
            change χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1) * _ + _ = _
            rw [hχ.2.2.2.1 _ hlamx, sub_self, mul_zero, zero_mul, zero_add]
            dsimp only [familyZ, truncOp]
            rw [(isKappa1_kappa1Cutoff C.Xc).2.2.1 x (by linarith only [hx_le2, hXc6]), one_mul]
          rw [hV0v_eq]
      rw [hpin_eq]
      -- By linearity of `pinRaw` on `L²` functions + `pinFnAt_chi_eq_zero`:
      have hint_w : ∀ {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a₀) →
          IntegrableOn (fun x => wPin (innerC0 + P₀ * (x - 1)) * f x) (Ioi (0 : ℝ)) := by
        intro f hf
        have hw := R10.memLp_pinWeight a₀ S₀.hP_pos S₀.hwPin.1.continuous S₀.hwPin.2.1
        have hprod := hw.integrable_mul hf
        have hre := Complex.reCLM.integrable_comp hprod
        unfold ouMeasure at hre
        rw [integrable_withDensity_iff (measurable_ouDensity a₀) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hre
        have hre' : IntegrableOn (fun x => Complex.reCLM ((R10.pinWeight a₀ wPin P₀ * fun x => (f x : ℂ)) x) *
            (ENNReal.ofReal (ouW a₀ x)).toReal) (Ioi 0) volume := hre
        refine hre'.congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp only [Pi.mul_apply, Complex.reCLM_apply, ENNReal.toReal_ofReal (ouW_pos a₀ x).le, R10.pinWeight]
        have hne : ouW a₀ x ≠ 0 := (ouW_pos a₀ x).ne'
        have hre_eq : (((wPin (innerC0 + P₀ * (x - 1)) / ouW a₀ x : ℝ) : ℂ) * (f x : ℂ)).re =
            wPin (innerC0 + P₀ * (x - 1)) / ouW a₀ x * f x := by
          rw [← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre_eq]; field_simp [hne]
      have hi1 := hint_w (hbase₀.2.2.2.1 .frame1 (by simp [selectedModes])).2.2.2.1
      have hi2 := hint_w (hbase₀.2.2.2.1 .frame2 (by simp [selectedModes])).2.2.2.1
      have hif := hint_w (hbase₀.2.2.2.1 .fast (by simp [selectedModes])).2.2.2.1
      have hia := hint_w (hbase₀.2.2.2.1 .amp (by simp [selectedModes])).2.2.2.1
      have hlin : pinFnAt wPin ν β₀
            (fun x => α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
              α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x)
            (fun x => α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
              α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x) =
          α 0 * pinFnAt wPin ν β₀ (S₀.chiU .frame1) (S₀.chiV .frame1) +
          α 1 * pinFnAt wPin ν β₀ (S₀.chiU .frame2) (S₀.chiV .frame2) +
          α 2 * pinFnAt wPin ν β₀ (S₀.chiU .fast) (S₀.chiV .fast) +
          α 3 * pinFnAt wPin ν β₀ (S₀.chiU .amp) (S₀.chiV .amp) := by
        unfold pinFnAt pinRaw
        dsimp only
        have hfun : (fun x => wPin (innerC0 + P₀ * (x - 1)) *
            (α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x + α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x)) =
            fun x => (α 0 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame1 x) +
              α 1 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame2 x) +
              α 2 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .fast x)) +
              α 3 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .amp x) := by funext x; ring
        change ((∫ η, wPin η * deriv innerTheta η)⁻¹ *
            ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) *
              (α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x + α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x)) /
            R10.pinNormDenom wPin P₀ (profW' ν β₀) =
          α 0 * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame1 x) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀)) +
          α 1 * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame2 x) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀)) +
          α 2 * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .fast x) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀)) +
          α 3 * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .amp x) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀))
        have hI1 : IntegrableOn (fun x => α 0 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame1 x)) (Ioi 0) := hi1.const_mul _
        have hI2 : IntegrableOn (fun x => α 1 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame2 x)) (Ioi 0) := hi2.const_mul _
        have hIf : IntegrableOn (fun x => α 2 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .fast x)) (Ioi 0) := hif.const_mul _
        have hIa : IntegrableOn (fun x => α 3 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .amp x)) (Ioi 0) := hia.const_mul _
        have hI12 : IntegrableOn (fun x => α 0 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame1 x) +
            α 1 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame2 x)) (Ioi 0) := hI1.add hI2
        have hI123 : IntegrableOn (fun x => (α 0 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame1 x) +
            α 1 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .frame2 x)) +
            α 2 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.chiV .fast x)) (Ioi 0) := hI12.add hIf
        rw [hfun, integral_add hI123 hIa, integral_add hI12 hIf, integral_add hI1 hI2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        ring
      rw [hlin,
        pinFnAt_chi_eq_zero S₀ hc1 hbase₀.2.2.2.2.2 .frame1,
        pinFnAt_chi_eq_zero S₀ hc1 hbase₀.2.2.2.2.2 .frame2,
        pinFnAt_chi_eq_zero S₀ hc1 hbase₀.2.2.2.2.2 .fast,
        pinFnAt_chi_eq_zero S₀ hc1 hbase₀.2.2.2.2.2 .amp]
      ring
    -- (2) `IsNegligible PF C β₀ u0u u0v` and `IsNegligible PF C β₀ Qu0u Qu0v` from `rc9_negl_statement'`!
    have hnegl_α := hnegl_all β₀ K₀ hβ₀ hβ_negl hKlo hKhi α hα
    -- Exact `rc9_negl` fields:
    let u0u_rc9 := fun x =>
      χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1) * profF ν β₀ x -
      ((α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x + α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x) -
        (familyZ PF C β₀ hβ₀ α).1 x)
    let u0v_rc9 := fun x =>
      χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x) -
      ((α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x + α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x) -
        (familyZ PF C β₀ hβ₀ α).2 x)
    have hchiU_even : ∀ i : ModeIdx, ∀ x : ℝ, S₀.chiU i |x| = S₀.chiU i x := fun i x => by
      unfold FiveModeData.chiU FiveModeData.phiU refFaU profF'
      rw [abs_abs]
      by_cases hx : 0 ≤ x
      · simp only [abs_of_nonneg hx, hx, ↓reduceIte]
      · push Not at hx
        have hneg : 0 ≤ -x := neg_nonneg.mpr hx.le
        have hnot : ¬ 0 ≤ x := not_le.mpr hx
        simp only [abs_of_neg hx, hneg, hnot, ↓reduceIte]; ring
    have hchiV_even : ∀ i : ModeIdx, ∀ x : ℝ, S₀.chiV i |x| = S₀.chiV i x := fun i x => by
      unfold FiveModeData.chiV FiveModeData.phiV refFaV profW'
      rw [abs_abs]
      by_cases hx : 0 ≤ x
      · simp only [abs_of_nonneg hx, hx, ↓reduceIte]
      · push Not at hx
        have hneg : 0 ≤ -x := neg_nonneg.mpr hx.le
        have hnot : ¬ 0 ≤ x := not_le.mpr hx
        simp only [abs_of_neg hx, hneg, hnot, ↓reduceIte]; ring
    have hVbase_even : ∀ x : ℝ,
        χ (y₀.lam ρ * |x|) = χ (y₀.lam ρ * x) ∧
        profF ν β₀ |x| = profF ν β₀ x ∧ y₀.yh ν |x| = y₀.yh ν x := fun x => by
      refine ⟨?_, by unfold profF; rw [abs_abs], by unfold ChartState.yh profW; rw [abs_abs]⟩
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
      · push Not at hx; rw [abs_of_neg hx, mul_neg, hχ.2.1]
    have hu0_eq_abs : ∀ x : ℝ, u0u x = u0u_rc9 |x| ∧ u0v x = u0v_rc9 |x| := fun x => by
      have hv := hV0_x x
      have hev := hVbase_even x
      constructor
      · dsimp only [u0u, u0u_rc9, ChartState.augUu]
        rw [hv.1, hb_eq]
        change χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1) * profF ν β₀ x + (familyZ PF C β₀ hβ₀ α).1 |x| +
            familyB0 PF β₀ hβ₀ α * refFaU ν β₀ x -
            (α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x + α 2 * S₀.phiU .fast x + α 3 * S₀.phiU .amp x) = _
        rw [← hev.1, ← hev.2.1, hchiU_even .frame1 x, hchiU_even .frame2 x,
          hchiU_even .fast x, hchiU_even .amp x]
        dsimp only [familyB0, FiveModeData.chiU]; ring
      · dsimp only [u0v, u0v_rc9, ChartState.augUv]
        rw [hv.2, hb_eq]
        change χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1) * ((ρ : ℝ) * y₀.B ρ + y₀.yh ν x) + (familyZ PF C β₀ hβ₀ α).2 |x| +
            familyB0 PF β₀ hβ₀ α * refFaV ν β₀ x -
            (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x + α 2 * S₀.phiV .fast x + α 3 * S₀.phiV .amp x) = _
        rw [← hev.1, ← hev.2.2, hchiV_even .frame1 x, hchiV_even .frame2 x,
          hchiV_even .fast x, hchiV_even .amp x]
        dsimp only [familyB0, FiveModeData.chiV]; ring
    have hu0_zero_near0 : ∀ x : ℝ, |x| < 1 / 2 → u0u x = 0 ∧ u0v x = 0 := fun x hx => by
      have hlam_pos : 0 < y₀.lam ρ := Real.exp_pos _
      have hlamx : |y₀.lam ρ * (|x|)| ≤ C.R := by
        rw [abs_mul, abs_of_pos hlam_pos, abs_abs]
        exact (mul_le_mul_of_nonneg_left (by linarith only [hx, hXc6]) hlam_pos.le).trans
          (hlam_small _ hh_mem)
      have hη_le : innerC0 + P₀ * (|x| - 1) ≤ 2 * (C.Kf * Real.log P₀) := by
        have hc0 := (abs_le.mp abs_innerC0_le).2
        have hpos : 0 ≤ 2 * (C.Kf * Real.log P₀) := mul_nonneg (by norm_num) (mul_nonneg C.hKf.le (Real.log_nonneg hP₀1.le))
        nlinarith only [hx, hc0, hP₀8, hpos]
      have hk1_1 : kappa1Cutoff C.Xc |x| = 1 := (isKappa1_kappa1Cutoff C.Xc).2.2.1 |x| (by linarith only [hx, hXc6])
      have hk2_1 : kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (|x| - 1)) = 1 :=
        (isKappa2_kappa2Cutoff _).2.2.1 _ hη_le
      constructor
      · rw [(hu0_eq_abs x).1]; dsimp only [u0u_rc9, familyZ, truncOp]
        rw [hχ.2.2.2.1 _ hlamx, hk1_1, hk2_1]; ring
      · rw [(hu0_eq_abs x).2]; dsimp only [u0v_rc9, familyZ, truncOp]
        rw [hχ.2.2.2.1 _ hlamx, hk1_1]; ring
    have hNeg_u0 : IsNegligible PF C β₀ u0u u0v :=
      isNegligible_congr_Ioi hnegl_α.1
        (contDiff_even_of_zero_near_zero hnegl_α.1.1 (fun x => (hu0_eq_abs x).1) (fun x hx => (hu0_zero_near0 x hx).1))
        (contDiff_even_of_zero_near_zero hnegl_α.1.2.1 (fun x => (hu0_eq_abs x).2) (fun x hx => (hu0_zero_near0 x hx).2))
        (fun x hx => by rw [(hu0_eq_abs x).1, abs_of_pos hx])
        (fun x hx => by rw [(hu0_eq_abs x).2, abs_of_pos hx])
    let Qu0u_rc9 := fun x => u0u_rc9 x -
      S₀.psiFn .weak u0u_rc9 u0v_rc9 * S₀.phiU .weak x - S₀.psiFn .amp u0u_rc9 u0v_rc9 * S₀.phiU .amp x
    let Qu0v_rc9 := fun x => u0v_rc9 x -
      S₀.psiFn .weak u0u_rc9 u0v_rc9 * S₀.phiV .weak x - S₀.psiFn .amp u0u_rc9 u0v_rc9 * S₀.phiV .amp x
    have hpsi_rc9_w : S₀.psiFn .weak u0u u0v = S₀.psiFn .weak u0u_rc9 u0v_rc9 :=
      psiFn_congr_Ioi S₀ .weak (fun x hx => by rw [(hu0_eq_abs x).1, abs_of_pos hx])
        (fun x hx => by rw [(hu0_eq_abs x).2, abs_of_pos hx])
    have hpsi_rc9_a : S₀.psiFn .amp u0u u0v = S₀.psiFn .amp u0u_rc9 u0v_rc9 :=
      psiFn_congr_Ioi S₀ .amp (fun x hx => by rw [(hu0_eq_abs x).1, abs_of_pos hx])
        (fun x hx => by rw [(hu0_eq_abs x).2, abs_of_pos hx])
    have hQu0_diff_u : Qu0u = fun x => u0u x - (u0u_rc9 x - Qu0u_rc9 x) := by
      funext x; dsimp only [Qu0u, Qu0u_rc9]; rw [hpsi_rc9_w, hpsi_rc9_a]; ring
    have hQu0_diff_v : Qu0v = fun x => u0v x - (u0v_rc9 x - Qu0v_rc9 x) := by
      funext x; dsimp only [Qu0v, Qu0v_rc9]; rw [hpsi_rc9_w, hpsi_rc9_a]; ring
    have hNeg_Qu0 : IsNegligible PF C β₀ Qu0u Qu0v :=
      isNegligible_congr_Ioi hnegl_α.2
        (by rw [hQu0_diff_u]; exact hNeg_u0.1.sub (hnegl_α.1.1.sub hnegl_α.2.1))
        (by rw [hQu0_diff_v]; exact hNeg_u0.2.1.sub (hnegl_α.1.2.1.sub hnegl_α.2.2.1))
        (fun x hx => by rw [hQu0_diff_u]; dsimp only; rw [(hu0_eq_abs x).1, abs_of_pos hx]; ring)
        (fun x hx => by rw [hQu0_diff_v]; dsimp only; rw [(hu0_eq_abs x).2, abs_of_pos hx]; ring)
    -- (3) Exact `remR = α₀ φ₁ + α₁ φ₂ + α₂ φ_f + Qu0`, `y₀m.k = ∑ α_j k_j + κ₀`, `y₀m.gaugeG = 0`, and `(I0)`!
    have hqw_eq : y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak = S₀.psiFn .weak u0u u0v := by
      unfold ChartState.modeQ; rw [haug_psi α hα .weak, hu0_psi α hα .weak, zero_add]
    have hqa_eq : y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp = α 3 + S₀.psiFn .amp u0u u0v := by
      unfold ChartState.modeQ; rw [haug_psi α hα .amp, hu0_psi α hα .amp]
    have hremRu_eq : ∀ x, y₀m.remRu PF ρ χ Fconst Tconst hβ₀ x =
        α 0 * S₀.phiU .frame1 x + α 1 * S₀.phiU .frame2 x + α 2 * S₀.phiU .fast x + Qu0u x := fun x => by
      unfold ChartState.remRu; rw [hqw_eq, hqa_eq]; dsimp only [Qu0u, u0u]; ring
    have hremRv_eq : ∀ x, y₀m.remRv PF ρ χ Fconst Tconst hβ₀ x =
        α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x + α 2 * S₀.phiV .fast x + Qu0v x := fun x => by
      unfold ChartState.remRv; rw [hqw_eq, hqa_eq]; dsimp only [Qu0v, u0v]; ring
    -- Note `y₀.remRu = y₀m.remRu` and `y₀.remRv = y₀m.remRv` (identical `β, K, h, τ`!)
    have hk₀_pin : y₀m.k = pinFnAt wPin ν β₀ (y₀m.remRu PF ρ χ Fconst Tconst hβ₀)
        (y₀m.remRv PF ρ χ Fconst Tconst hβ₀) := rfl
    -- Pin linearity on `remRv = α₀ φ₁_v + α₁ φ₂_v + α₂ φ_f_v + Qu0v` AND on `remRv = V0v + b₀ Fa_v - q_w φ_w_v - q_a φ_a_v`!
    have hint_w : ∀ {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a₀) →
        IntegrableOn (fun x => wPin (innerC0 + P₀ * (x - 1)) * f x) (Ioi (0 : ℝ)) := by
      intro f hf
      have hw := R10.memLp_pinWeight a₀ S₀.hP_pos S₀.hwPin.1.continuous S₀.hwPin.2.1
      have hprod := hw.integrable_mul hf
      have hre : Integrable (fun x => (R10.pinWeight a₀ wPin P₀ x * (f x : ℂ)).re) (ouMeasure a₀) :=
        Complex.reCLM.integrable_comp hprod
      unfold ouMeasure at hre
      rw [integrable_withDensity_iff (measurable_ouDensity a₀) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hre
      have hre' : IntegrableOn (fun x => (R10.pinWeight a₀ wPin P₀ x * (f x : ℂ)).re *
          (ENNReal.ofReal (ouW a₀ x)).toReal) (Ioi 0) volume := hre
      refine hre'.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp only [R10.pinWeight, ENNReal.toReal_ofReal (ouW_pos a₀ x).le]
      have hne : ouW a₀ x ≠ 0 := (ouW_pos a₀ x).ne'
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
    have hQu0v_mem : MemLp (fun x => (Qu0v x : ℂ)) 2 (ouMeasure a₀) := by
      have hVm := hbase₀.2.1 (familyH0 PF β₀ hβ₀ α) hh_mem
      have hm1 := htail_mem .frame1 (by simp [selectedModes])
      have hm2 := htail_mem .frame2 (by simp [selectedModes])
      have hmf := htail_mem .fast (by simp [selectedModes])
      have hma := htail_mem .amp (by simp [selectedModes])
      have hu0v_m : MemLp (fun x => (u0v x : ℂ)) 2 (ouMeasure a₀) := by
        refine (hsub_lp hVm.2 (hadd_lp (hadd_lp (hadd_lp (hsm_lp (c := α 0) hm1.2) (hsm_lp (c := α 1) hm2.2)) (hsm_lp (c := α 2) hmf.2)) (hsm_lp (c := α 3) hma.2))).ae_eq ?_
        filter_upwards [ae_ouMeasure_pos a₀] with x hx
        congr 1; dsimp only [u0v, ChartState.augUv]; rw [(hV0_x x).2, hb_eq, abs_of_pos hx]
        dsimp only [VbaseV_h, tailV, familyZ, truncOp, familyB0, FiveModeData.chiV, initStateOfAlpha, ChartState.lam, ChartState.B, ChartState.yh, ChartState.Wh]
        ring
      exact hsub_lp (hsub_lp hu0v_m (hsm_lp (hphi_mem .weak).2)) (hsm_lp (hphi_mem .amp).2)
    have hV0v_mem : MemLp (fun x => (V0v x : ℂ)) 2 (ouMeasure a₀) := by
      have hVm := hbase₀.2.1 (familyH0 PF β₀ hβ₀ α) hh_mem
      have hz_m : MemLp (fun x => ((familyZ PF C β₀ hβ₀ α).2 x : ℂ)) 2 (ouMeasure a₀) := by
        have h1 := (hbase₀.2.2.2.1 .frame1 (by simp [selectedModes])).2.2.2.1
        have h2 := (hbase₀.2.2.2.1 .frame2 (by simp [selectedModes])).2.2.2.1
        have hf := (hbase₀.2.2.2.1 .fast (by simp [selectedModes])).2.2.2.1
        have ha := (hbase₀.2.2.2.1 .amp (by simp [selectedModes])).2.2.2.1
        have hsum := hadd_lp (hadd_lp (hadd_lp (hsm_lp (c := α 0) h1) (hsm_lp (c := α 1) h2)) (hsm_lp (c := α 2) hf)) (hsm_lp (c := α 3) ha)
        refine hsum.mono ?_ ?_
        · have hk1 := (isKappa1_kappa1Cutoff C.Xc).1.continuous.measurable
          have hm1 := (hbase₀.2.2.2.1 .frame1 (by simp [selectedModes])).2.1
          have hm2 := (hbase₀.2.2.2.1 .frame2 (by simp [selectedModes])).2.1
          have hmf := (hbase₀.2.2.2.1 .fast (by simp [selectedModes])).2.1
          have hma := (hbase₀.2.2.2.1 .amp (by simp [selectedModes])).2.1
          exact (Complex.continuous_ofReal.measurable.comp (hk1.mul
            ((((measurable_const.mul hm1).add (measurable_const.mul hm2)).add (measurable_const.mul hmf)).add (measurable_const.mul hma)))).aestronglyMeasurable
        · filter_upwards with x
          dsimp only [familyZ, truncOp]
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          have h := (isKappa1_kappa1Cutoff C.Xc).2.1 x
          exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg h.1]; exact h.2)
      refine (hadd_lp hVm.2 hz_m).ae_eq ?_
      filter_upwards [ae_ouMeasure_pos a₀] with x hx
      congr 1; dsimp only [V0v, VbaseV_h]; rw [(hV0_x x).2, abs_of_pos hx]
      dsimp only [ChartState.lam, ChartState.yh, ChartState.Wh, ChartState.B, initStateOfAlpha]; ring
    have hk₀_eq : y₀m.k = α 0 * S₀.kMode .frame1 + α 1 * S₀.kMode .frame2 + α 2 * S₀.kMode .fast + κ₀ := by
      have hpin_rem : pinFnAt wPin ν β₀ (y₀m.remRu PF ρ χ Fconst Tconst hβ₀) (y₀m.remRv PF ρ χ Fconst Tconst hβ₀) =
          α 0 * S₀.pinCoeff .frame1 + α 1 * S₀.pinCoeff .frame2 + α 2 * S₀.pinCoeff .fast +
            pinFnAt wPin ν β₀ Qu0u Qu0v := by
        rw [show y₀m.remRv PF ρ χ Fconst Tconst hβ₀ = fun x =>
            α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x + α 2 * S₀.phiV .fast x + Qu0v x from funext hremRv_eq]
        have hi1 := hint_w (hphi_mem .frame1).2
        have hi2 := hint_w (hphi_mem .frame2).2
        have hif := hint_w (hphi_mem .fast).2
        have hiq := hint_w hQu0v_mem
        rw [pinCoeff_eq_pinFnAt S₀ .frame1, pinCoeff_eq_pinFnAt S₀ .frame2, pinCoeff_eq_pinFnAt S₀ .fast]
        unfold pinFnAt pinRaw
        dsimp only
        have hfun : (fun x => wPin (innerC0 + P₀ * (x - 1)) *
            (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x + α 2 * S₀.phiV .fast x + Qu0v x)) =
            fun x => (α 0 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame1 x) +
              α 1 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame2 x) +
              α 2 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .fast x)) +
              wPin (innerC0 + P₀ * (x - 1)) * Qu0v x := by funext x; ring
        change ((∫ η, wPin η * deriv innerTheta η)⁻¹ *
            ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) *
              (α 0 * S₀.phiV .frame1 x + α 1 * S₀.phiV .frame2 x + α 2 * S₀.phiV .fast x + Qu0v x)) /
            R10.pinNormDenom wPin P₀ (profW' ν β₀) =
          α 0 * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame1 x) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀)) +
          α 1 * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame2 x) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀)) +
          α 2 * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .fast x) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀)) +
          (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * Qu0v x) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀))
        have hI1 : IntegrableOn (fun x => α 0 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame1 x)) (Ioi 0) := hi1.const_mul _
        have hI2 : IntegrableOn (fun x => α 1 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame2 x)) (Ioi 0) := hi2.const_mul _
        have hIf : IntegrableOn (fun x => α 2 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .fast x)) (Ioi 0) := hif.const_mul _
        have hI12 : IntegrableOn (fun x => α 0 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame1 x) +
            α 1 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame2 x)) (Ioi 0) := hI1.add hI2
        have hI123 : IntegrableOn (fun x => (α 0 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame1 x) +
            α 1 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .frame2 x)) +
            α 2 * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .fast x)) (Ioi 0) := hI12.add hIf
        rw [hfun, integral_add hI123 hiq, integral_add hI12 hIf, integral_add hI1 hI2,
          integral_const_mul, integral_const_mul, integral_const_mul]
        ring
      rw [hk₀_pin, hpin_rem]; dsimp only [κ₀]; ring
    have hgauge_zero : y₀m.gaugeG PF ρ χ Fconst Tconst hβ₀ = 0 := by
      have hpin_rem2 : pinFnAt wPin ν β₀ (y₀m.remRu PF ρ χ Fconst Tconst hβ₀) (y₀m.remRv PF ρ χ Fconst Tconst hβ₀) =
          y₀m.b - S₀.sigmaFn (y₀m.augUu ν ρ χ Fconst) (y₀m.augUv ν ρ χ Tconst) := by
        have hV := hint_w hV0v_mem
        have hFa := hint_w hbase₀.2.2.2.2.2
        have hpw := hint_w (hphi_mem .weak).2
        have hpa := hint_w (hphi_mem .amp).2
        have hremV2 : y₀m.remRv PF ρ χ Fconst Tconst hβ₀ = fun x =>
            V0v x + y₀m.b * refFaV ν β₀ x -
              y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * S₀.phiV .weak x -
              y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp * S₀.phiV .amp x := by
          funext x; rfl
        rw [hremV2]
        have hlin : pinFnAt wPin ν β₀ (y₀m.remRu PF ρ χ Fconst Tconst hβ₀)
              (fun x => V0v x + y₀m.b * refFaV ν β₀ x -
                y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * S₀.phiV .weak x -
                y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp * S₀.phiV .amp x) =
            pinFnAt wPin ν β₀ V0u V0v +
              y₀m.b * pinFnAt wPin ν β₀ (refFaU ν β₀) (refFaV ν β₀) -
              y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * pinFnAt wPin ν β₀ (S₀.phiU .weak) (S₀.phiV .weak) -
              y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp * pinFnAt wPin ν β₀ (S₀.phiU .amp) (S₀.phiV .amp) := by
          unfold pinFnAt pinRaw
          dsimp only
          have hfun : (fun x => wPin (innerC0 + P₀ * (x - 1)) *
              (V0v x + y₀m.b * refFaV ν β₀ x -
                y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * S₀.phiV .weak x -
                y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp * S₀.phiV .amp x)) =
              fun x => ((wPin (innerC0 + P₀ * (x - 1)) * V0v x +
                y₀m.b * (wPin (innerC0 + P₀ * (x - 1)) * refFaV ν β₀ x)) -
                y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .weak x)) -
                y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .amp x) := by funext x; ring
          change ((∫ η, wPin η * deriv innerTheta η)⁻¹ *
              ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) *
                (V0v x + y₀m.b * refFaV ν β₀ x -
                  y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * S₀.phiV .weak x -
                  y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp * S₀.phiV .amp x)) /
              R10.pinNormDenom wPin P₀ (profW' ν β₀) =
            (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * V0v x) /
                R10.pinNormDenom wPin P₀ (profW' ν β₀)) +
            y₀m.b * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * refFaV ν β₀ x) /
                R10.pinNormDenom wPin P₀ (profW' ν β₀)) -
            y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .weak x) /
                R10.pinNormDenom wPin P₀ (profW' ν β₀)) -
            y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp * (((∫ η, wPin η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .amp x) /
                R10.pinNormDenom wPin P₀ (profW' ν β₀))
          have hI2 : IntegrableOn (fun x => y₀m.b * (wPin (innerC0 + P₀ * (x - 1)) * refFaV ν β₀ x)) (Ioi 0) := hFa.const_mul _
          have hI3 : IntegrableOn (fun x => y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .weak x)) (Ioi 0) := hpw.const_mul _
          have hI4 : IntegrableOn (fun x => y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .amp x)) (Ioi 0) := hpa.const_mul _
          have hI12 : IntegrableOn (fun x => wPin (innerC0 + P₀ * (x - 1)) * V0v x +
              y₀m.b * (wPin (innerC0 + P₀ * (x - 1)) * refFaV ν β₀ x)) (Ioi 0) := hV.add hI2
          have hI123 : IntegrableOn (fun x => (wPin (innerC0 + P₀ * (x - 1)) * V0v x +
              y₀m.b * (wPin (innerC0 + P₀ * (x - 1)) * refFaV ν β₀ x)) -
              y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak * (wPin (innerC0 + P₀ * (x - 1)) * S₀.phiV .weak x)) (Ioi 0) := hI12.sub hI3
          rw [hfun, integral_sub hI123 hI4, integral_sub hI12 hI3, integral_add hV hI2,
            integral_const_mul, integral_const_mul, integral_const_mul]
          ring
        rw [hlin, hpin_V0, pinFnAt_refFa_eq_one S₀ hc1, ← pinCoeff_eq_pinFnAt S₀ .weak,
          ← pinCoeff_eq_pinFnAt S₀ .amp]
        unfold FiveModeData.sigmaFn ChartState.modeQ; ring
      unfold ChartState.gaugeG
      rw [hk₀_pin, hpin_rem2]; ring
    -- (4) Bound `|κ₀|` and deduce `InitFormI0`!
    have hκ₀_bd : |κ₀| ≤ Ninit.eval a₀ *
        (a₀ * P₀⁻¹ * (|α 0 * S₀.pinCoeff .frame1| + |α 1 * S₀.pinCoeff .frame2|) +
          |α 2| + P₀ ^ (-C.H0)) := by
      have hframe_diff : ∀ j ∈ frameModes, |S₀.pinCoeff j - S₀.kMode j| ≤ 3 * a₀ * P₀⁻¹ * |S₀.pinCoeff j| := by
        intro j hj
        have hlam_bd : 9 / 10 * a₀ ≤ S₀.eig j ∧ S₀.eig j ≤ 22 / 10 * a₀ := by
          simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact ⟨hfive₀.2.2.2.2.2.2.1, by linarith only [hfive₀.2.2.2.2.2.2.2.1, ha₀0]⟩
          · exact ⟨by linarith only [hfive₀.2.2.2.2.2.2.2.2.1, ha₀0], hfive₀.2.2.2.2.2.2.2.2.2.1⟩
        have hlam_pos : 0 < S₀.eig j + P₀ := by linarith only [hlam_bd.1, ha₀5, hP₀8]
        have hlam_le : |S₀.eig j| ≤ 3 * a₀ := by rw [abs_le]; constructor <;> linarith only [hlam_bd.1, hlam_bd.2, ha₀5]
        have hden_ge : P₀ ≤ S₀.eig j + P₀ := by linarith only [hlam_bd.1, ha₀5]
        have heq : S₀.pinCoeff j - S₀.kMode j = (S₀.eig j / (S₀.eig j + P₀)) * S₀.pinCoeff j := by
          unfold FiveModeData.kMode
          change S₀.pinCoeff j - P₀ * S₀.pinCoeff j / (S₀.eig j + P₀) = (S₀.eig j / (S₀.eig j + P₀)) * S₀.pinCoeff j
          field_simp [hlam_pos.ne']; ring
        rw [heq, abs_mul, abs_div, abs_of_pos hlam_pos]
        have hdiv : |S₀.eig j| / (S₀.eig j + P₀) ≤ 3 * a₀ * P₀⁻¹ := by
          rw [← div_eq_mul_inv]; exact div_le_div₀ (by positivity) hlam_le hP₀0 hden_ge
        exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
      have hfast_diff : |S₀.pinCoeff .fast - S₀.kMode .fast| ≤ 2 * Nfc.eval a₀ := by
        have h1 := abs_sub (S₀.pinCoeff .fast) (S₀.kMode .fast)
        have h2 : |S₀.kMode .fast| ≤ Nfc.eval a₀ := hkf_bd.trans (div_le_self (Nfc.eval_nonneg ha₀0.le) hP₀1.le)
        linarith only [h1, hcf_bd, h2]
      have hpin_Qu0 : |pinFnAt wPin ν β₀ Qu0u Qu0v| ≤ P₀ ^ (-C.H0) := by
        obtain ⟨hdom_Qu0, hlam⟩ := hNeg_Qu0.2.2 β₀ hβ₀ le_rfl
        have h := hlam a₀ ⟨by linarith only [ha₀0], by linarith only [ha₀0]⟩
        rw [div_self hP₀0.ne', Real.one_rpow, mul_one] at h
        have h1 : P₀ * |pinFnAt wPin ν β₀ Qu0u Qu0v| ≤ P₀ ^ (-C.H0) := by
          have hcut_ge : -1 ≤ cutPoint C.Kout P₀ := by
            unfold cutPoint
            have hKout_nn : 0 ≤ C.Kout := by
              have h1 := C.hKout_eq
              have h2 : 0 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
              have h3 : 0 ≤ |innerC0| := abs_nonneg _
              linarith only [h1, h2, h3]
            have hlogP_nn : 0 ≤ Real.log P₀ := Real.log_nonneg hP₀1.le
            have hc0_le : innerC0 ≤ P₀ := by linarith only [(abs_le.mp abs_innerC0_le).2, hP₀8]
            have hnum : -1 ≤ (C.Kout * Real.log P₀ - innerC0) / P₀ := by
              rw [le_div_iff₀ hP₀0]; have := mul_nonneg hKout_nn hlogP_nn; linarith only [this, hc0_le]
            linarith only [hnum]
          let res := (a₀ : ℂ) • (R10.toLpOU a₀ (fun x => (Qu0u x : ℂ)), R10.toLpOU a₀ (fun x => (Qu0v x : ℂ))) -
            S₀.artOp ⟨(R10.toLpOU a₀ (fun x => (Qu0u x : ℂ)), R10.toLpOU a₀ (fun x => (Qu0v x : ℂ))), hdom_Qu0⟩
          have hpnn := prepFnNorm_nonneg (a := a₀) (H := C.H) (J := C.Jsp) hP₀0.le hcut_ge
            (fun x => (ouRep (PF.coupled β₀ hβ₀).ha res.1 |x|).re)
            (fun x => (ouRep (PF.coupled β₀ hβ₀).ha res.2 |x|).re)
          have hxnn : 0 ≤ √P₀ * x2Norm a₀ Qu0u Qu0v := mul_nonneg (Real.sqrt_nonneg _) (x2Norm_nonneg _ _ _)
          linarith only [h, hpnn, hxnn]
        have hle1 : |pinFnAt wPin ν β₀ Qu0u Qu0v| ≤ P₀ * |pinFnAt wPin ν β₀ Qu0u Qu0v| :=
          le_mul_of_one_le_left (abs_nonneg _) hP₀1.le
        exact hle1.trans h1
      have htri : |κ₀| ≤ |α 0| * |S₀.pinCoeff .frame1 - S₀.kMode .frame1| +
          |α 1| * |S₀.pinCoeff .frame2 - S₀.kMode .frame2| +
          |α 2| * |S₀.pinCoeff .fast - S₀.kMode .fast| +
          |pinFnAt wPin ν β₀ Qu0u Qu0v| := by
        dsimp only [κ₀]
        have t1 := abs_add_le (α 0 * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
          α 1 * (S₀.pinCoeff .frame2 - S₀.kMode .frame2) +
          α 2 * (S₀.pinCoeff .fast - S₀.kMode .fast)) (pinFnAt wPin ν β₀ Qu0u Qu0v)
        have t2 := abs_add_le (α 0 * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
          α 1 * (S₀.pinCoeff .frame2 - S₀.kMode .frame2)) (α 2 * (S₀.pinCoeff .fast - S₀.kMode .fast))
        have t3 := abs_add_le (α 0 * (S₀.pinCoeff .frame1 - S₀.kMode .frame1))
          (α 1 * (S₀.pinCoeff .frame2 - S₀.kMode .frame2))
        rw [abs_mul] at t2
        rw [abs_mul, abs_mul] at t3
        linarith only [t1, t2, t3]
      have t0 : |α 0| * |S₀.pinCoeff .frame1 - S₀.kMode .frame1| ≤
          3 * (a₀ * P₀⁻¹ * |α 0 * S₀.pinCoeff .frame1|) := by
        have h := mul_le_mul_of_nonneg_left (hframe_diff .frame1 (by simp [frameModes])) (abs_nonneg (α 0))
        rw [abs_mul]; linarith only [h]
      have t1 : |α 1| * |S₀.pinCoeff .frame2 - S₀.kMode .frame2| ≤
          3 * (a₀ * P₀⁻¹ * |α 1 * S₀.pinCoeff .frame2|) := by
        have h := mul_le_mul_of_nonneg_left (hframe_diff .frame2 (by simp [frameModes])) (abs_nonneg (α 1))
        rw [abs_mul]; linarith only [h]
      have t2 : |α 2| * |S₀.pinCoeff .fast - S₀.kMode .fast| ≤ (2 * Nfc.eval a₀) * |α 2| := by
        have h := mul_le_mul_of_nonneg_left hfast_diff (abs_nonneg (α 2)); linarith only [h]
      have hNinit_eq : Ninit.eval a₀ = 3 + 2 * Nfc.eval a₀ := by
        dsimp only [Ninit]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      rw [hNinit_eq]
      have hNfc_nn := Nfc.eval_nonneg ha₀0.le
      have hnn1 : 0 ≤ a₀ * P₀⁻¹ * (|α 0 * S₀.pinCoeff .frame1| + |α 1 * S₀.pinCoeff .frame2|) := by positivity
      have hnn2 : 0 ≤ |α 2| := abs_nonneg _
      have hnn3 : 0 ≤ P₀ ^ (-C.H0) := Real.rpow_nonneg hP₀0.le _
      nlinarith only [htri, t0, t1, t2, hpin_Qu0, hNfc_nn, hnn1, hnn2, hnn3]
    have hWu_eq : ∀ x, y₀m.filtWu PF ρ χ Fconst Tconst hβ₀ x =
        α 0 * (S₀.phiU .frame1 x - S₀.kMode .frame1 * refFaU ν β₀ x) +
        α 1 * (S₀.phiU .frame2 x - S₀.kMode .frame2 * refFaU ν β₀ x) +
        α 2 * (S₀.phiU .fast x - S₀.kMode .fast * refFaU ν β₀ x) -
        κ₀ * refFaU ν β₀ x + Qu0u x := fun x => by
      unfold ChartState.filtWu; rw [hremRu_eq x, hk₀_eq]; ring
    have hWv_eq : ∀ x, y₀m.filtWv PF ρ χ Fconst Tconst hβ₀ x =
        α 0 * (S₀.phiV .frame1 x - S₀.kMode .frame1 * refFaV ν β₀ x) +
        α 1 * (S₀.phiV .frame2 x - S₀.kMode .frame2 * refFaV ν β₀ x) +
        α 2 * (S₀.phiV .fast x - S₀.kMode .fast * refFaV ν β₀ x) -
        κ₀ * refFaV ν β₀ x + Qu0v x := fun x => by
      unfold ChartState.filtWv; rw [hremRv_eq x, hk₀_eq]; ring
    have hI0 : InitFormI0 PF ρ C χ Ninit Fconst Tconst y₀m hβ₀ (α 0) (α 1) (α 2) :=
      ⟨κ₀, Qu0u, Qu0v, hNeg_Qu0, hκ₀_bd, hWu_eq, hWv_eq, hk₀_eq⟩
    exact ⟨hb0_bd α hα, hpin_V0, hgauge_zero, hNeg_u0, hNeg_Qu0, hκ₀_bd, hWu_eq, hWv_eq, hk₀_eq, hI0,
      hς1.2 α hα, hς2.2 α hα, hςf.2 α hα, hςa.2 α hα, hςs.2 α hα⟩
  · -- Uniquely pinned Lipschitz inversion `αOf` on `cube 4` via `invert_near_identity_on_cube`!
    let r : Fin 4 → ℝ := ![Δb₀, Δb₀, Pf.recip a₀ * Δ₀ / P₀, Pamp.recip a₀ * P₀ * Δ₀]
    have hr_pos : ∀ m : Fin 4, 0 < r m := by
      intro m; fin_cases m
      · exact hΔb₀_pos
      · exact hΔb₀_pos
      · exact div_pos (mul_pos (Pf.recip_pos ha₀0.le) hΔ₀_pos) hP₀0
      · exact mul_pos (mul_pos (Pamp.recip_pos ha₀0.le) hP₀0) hΔ₀_pos
    let Dr : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      ContinuousLinearMap.pi fun m : Fin 4 => r m • ContinuousLinearMap.proj m
    have hDr_apply : ∀ t : Fin 4 → ℝ, ∀ m : Fin 4, Dr t m = r m * t m := fun t m => by
      simp [Dr]
    have hDr_mem : ∀ {t : Fin 4 → ℝ}, t ∈ closedBall (0 : Fin 4 → ℝ) 2 ↔ Dr t ∈ box := fun {t} => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [box, Set.mem_ofPred_eq, InAlphaRange, Real.norm_eq_abs, hDr_apply]
      have hr0 : r 0 = Δb₀ := rfl
      have hr1 : r 1 = Δb₀ := rfl
      have hr2 : r 2 = Pf.recip a₀ * Δ₀ / P₀ := rfl
      have hr3 : r 3 = Pamp.recip a₀ * P₀ * Δ₀ := rfl
      constructor
      · intro ht
        have h0 := ht 0; have h1 := ht 1; have h2 := ht 2; have h3 := ht 3
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hr0, abs_mul, abs_of_pos hΔb₀_pos]; nlinarith only [h0, hΔb₀_pos]
        · rw [hr1, abs_mul, abs_of_pos hΔb₀_pos]; nlinarith only [h1, hΔb₀_pos]
        · rw [hr2, abs_mul, abs_of_pos (show 0 < Pf.recip a₀ * Δ₀ / P₀ from hr2 ▸ hr_pos 2)]
          have : 2 * (Pf.recip a₀ * Δ₀ / P₀) = 2 * Pf.recip a₀ * Δ₀ / P₀ := by ring
          nlinarith only [h2, show 0 < Pf.recip a₀ * Δ₀ / P₀ from hr2 ▸ hr_pos 2, this]
        · rw [hr3, abs_mul, abs_of_pos (show 0 < Pamp.recip a₀ * P₀ * Δ₀ from hr3 ▸ hr_pos 3)]
          have : 2 * (Pamp.recip a₀ * P₀ * Δ₀) = 2 * Pamp.recip a₀ * P₀ * Δ₀ := by ring
          nlinarith only [h3, show 0 < Pamp.recip a₀ * P₀ * Δ₀ from hr3 ▸ hr_pos 3, this]
      · rintro ⟨h0, h1, h2, h3⟩ m
        fin_cases m
        · change |t 0| ≤ 2
          rw [hr0, abs_mul, abs_of_pos hΔb₀_pos] at h0
          change Δb₀ * |t 0| ≤ 2 * Δb₀ at h0
          nlinarith only [h0, hΔb₀_pos]
        · change |t 1| ≤ 2
          rw [hr1, abs_mul, abs_of_pos hΔb₀_pos] at h1
          change Δb₀ * |t 1| ≤ 2 * Δb₀ at h1
          nlinarith only [h1, hΔb₀_pos]
        · change |t 2| ≤ 2
          rw [hr2, abs_mul, abs_of_pos (show 0 < Pf.recip a₀ * Δ₀ / P₀ from hr2 ▸ hr_pos 2)] at h2
          change Pf.recip a₀ * Δ₀ / P₀ * |t 2| ≤ 2 * Pf.recip a₀ * Δ₀ / P₀ at h2
          have : 2 * (Pf.recip a₀ * Δ₀ / P₀) = 2 * Pf.recip a₀ * Δ₀ / P₀ := by ring
          nlinarith only [h2, show 0 < Pf.recip a₀ * Δ₀ / P₀ from hr2 ▸ hr_pos 2, this]
        · change |t 3| ≤ 2
          rw [hr3, abs_mul, abs_of_pos (show 0 < Pamp.recip a₀ * P₀ * Δ₀ from hr3 ▸ hr_pos 3)] at h3
          change Pamp.recip a₀ * P₀ * Δ₀ * |t 3| ≤ 2 * Pamp.recip a₀ * P₀ * Δ₀ at h3
          have : 2 * (Pamp.recip a₀ * P₀ * Δ₀) = 2 * Pamp.recip a₀ * P₀ * Δ₀ := by ring
          nlinarith only [h3, show 0 < Pamp.recip a₀ * P₀ * Δ₀ from hr3 ▸ hr_pos 3, this]
    -- Radius bounds: `P₀ ^ (-4) ≤ r m` and `r m' / r m ≤ P₀ ^ 4` for all `m, m' : Fin 4`!
    have hsm_inv := hβ_inv β₀ hβ_inv'
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hsm_inv
    have hinv_P : N_inv_poly.eval a₀ / P₀ ≤ 1 / 16 :=
      (div_le_div_of_nonneg_left (N_inv_poly.eval_nonneg ha₀0.le) hβ₀_pos hβ₀_le_P₀).trans hsm_inv
    have hM0_lo : M₀.coeff 0 * P₀ ^ (1 - pExp ρ) ≤ Δ₀ := by
      have h1 : M₀.coeff 0 ≤ M₀.eval a₀ := posPoly_coeff_zero_le_eval M₀ ha₀0.le
      have h2 : P₀ ^ (1 - pExp ρ) ≤ β₀ ^ (1 - pExp ρ) :=
        Real.rpow_le_rpow_of_nonpos hβ₀_pos hβ₀_le_P₀ (by linarith only [hp1])
      exact mul_le_mul h1 h2 (Real.rpow_nonneg hP₀0.le _) (M₀.eval_nonneg ha₀0.le)
    have hr_lo : ∀ m : Fin 4, P₀ ^ (-4 : ℝ) ≤ r m := by
      have hPf_M0 : Pf.eval a₀ * (M₀.coeff 0)⁻¹ ≤ P₀ := by
        have h1 : Pf.eval a₀ * (M₀.coeff 0)⁻¹ ≤ N_inv_poly.eval a₀ := by
          dsimp only [N_inv_poly]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
          have hPfe := Pf.eval_nonneg ha₀0.le; have hPa := Pamp.eval_nonneg ha₀0.le
          have hm0 : 0 < (M₀.coeff 0)⁻¹ := inv_pos.mpr M₀.pos_zero
          have hprod : Pf.eval a₀ ≤ (1 + Pf.eval a₀) * (1 + Pamp.eval a₀) := by nlinarith only [hPfe, hPa]
          nlinarith only [hprod, hm0, hPfe]
        have h2 := (div_le_iff₀ hP₀0).mp hinv_P
        linarith only [h1, h2, hP₀0]
      have hPa_M0 : Pamp.eval a₀ * (M₀.coeff 0)⁻¹ ≤ P₀ := by
        have h1 : Pamp.eval a₀ * (M₀.coeff 0)⁻¹ ≤ N_inv_poly.eval a₀ := by
          dsimp only [N_inv_poly]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
          have hPfe := Pf.eval_nonneg ha₀0.le; have hPa := Pamp.eval_nonneg ha₀0.le
          have hm0 : 0 < (M₀.coeff 0)⁻¹ := inv_pos.mpr M₀.pos_zero
          have hprod : Pamp.eval a₀ ≤ (1 + Pf.eval a₀) * (1 + Pamp.eval a₀) := by nlinarith only [hPfe, hPa]
          nlinarith only [hprod, hm0, hPa]
        have h2 := (div_le_iff₀ hP₀0).mp hinv_P
        linarith only [h1, h2, hP₀0]
      have hΔ_lo : P₀ ^ (-2 : ℝ) ≤ Δ₀ := by
        have h1 : (M₀.coeff 0)⁻¹ ≤ P₀ := by
          have : 1 ≤ Pf.eval a₀ := hPf1.trans (posPoly_coeff_zero_le_eval Pf ha₀0.le)
          have hm0 : 0 < (M₀.coeff 0)⁻¹ := inv_pos.mpr M₀.pos_zero
          nlinarith only [hPf_M0, this, hm0]
        have h2 : P₀ ^ (-1 : ℝ) ≤ M₀.coeff 0 := by
          rw [Real.rpow_neg_one, inv_le_comm₀ hP₀0 M₀.pos_zero]; exact h1
        have h3 : P₀ ^ (-2 : ℝ) = P₀ ^ (-1 : ℝ) * P₀ ^ (-1 : ℝ) := by rw [← Real.rpow_add hP₀0]; norm_num
        have h4 : P₀ ^ (-1 : ℝ) ≤ P₀ ^ (1 - pExp ρ) := Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [hp2])
        rw [h3]; exact (mul_le_mul h2 h4 (Real.rpow_nonneg hP₀0.le _) M₀.pos_zero.le).trans hM0_lo
      intro m; fin_cases m
      · dsimp only [r, Δb₀, deltaFlat, omega0]
        have h1 : P₀ ^ (-1 : ℝ) ≤ P₀ ^ (-((pExp ρ - 1) / 4)) := Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [hp2])
        calc P₀ ^ (-4 : ℝ) ≤ P₀ ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP₀1.le (by norm_num)
          _ = P₀ ^ (-2 : ℝ) * P₀ ^ (-1 : ℝ) := by rw [← Real.rpow_add hP₀0]; norm_num
          _ ≤ Δ₀ * P₀ ^ (-((pExp ρ - 1) / 4)) := mul_le_mul hΔ_lo h1 (Real.rpow_nonneg hP₀0.le _) hΔ₀_pos.le
      · dsimp only [r, Δb₀, deltaFlat, omega0]
        have h1 : P₀ ^ (-1 : ℝ) ≤ P₀ ^ (-((pExp ρ - 1) / 4)) := Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [hp2])
        calc P₀ ^ (-4 : ℝ) ≤ P₀ ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP₀1.le (by norm_num)
          _ = P₀ ^ (-2 : ℝ) * P₀ ^ (-1 : ℝ) := by rw [← Real.rpow_add hP₀0]; norm_num
          _ ≤ Δ₀ * P₀ ^ (-((pExp ρ - 1) / 4)) := mul_le_mul hΔ_lo h1 (Real.rpow_nonneg hP₀0.le _) hΔ₀_pos.le
      · dsimp only [r]
        have h1 : P₀ ^ (-1 : ℝ) ≤ Pf.recip a₀ * M₀.coeff 0 := by
          unfold PosPoly.recip
          rw [Real.rpow_neg_one, inv_le_comm₀ hP₀0 (mul_pos (inv_pos.mpr (Pf.eval_pos ha₀0.le)) M₀.pos_zero),
            mul_inv, inv_inv]; exact hPf_M0
        have h2 : P₀ ^ (-4 : ℝ) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (1 - pExp ρ) / P₀ := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
          exact Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [hp2])
        refine h2.trans (div_le_div_of_nonneg_right ?_ hP₀0.le)
        calc P₀ ^ (-1 : ℝ) * P₀ ^ (1 - pExp ρ)
            ≤ (Pf.recip a₀ * M₀.coeff 0) * P₀ ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP₀0.le _)
          _ = Pf.recip a₀ * (M₀.coeff 0 * P₀ ^ (1 - pExp ρ)) := by ring
          _ ≤ Pf.recip a₀ * Δ₀ := mul_le_mul_of_nonneg_left hM0_lo (Pf.recip_pos ha₀0.le).le
      · dsimp only [r]
        have h1 : P₀ ^ (-1 : ℝ) ≤ Pamp.recip a₀ * M₀.coeff 0 := by
          unfold PosPoly.recip
          rw [Real.rpow_neg_one, inv_le_comm₀ hP₀0 (mul_pos (inv_pos.mpr (Pamp.eval_pos ha₀0.le)) M₀.pos_zero),
            mul_inv, inv_inv]; exact hPa_M0
        calc P₀ ^ (-4 : ℝ) ≤ P₀ ^ (-1 : ℝ) * P₀ ^ (1 - pExp ρ) * P₀ := by
              calc P₀ ^ (-4 : ℝ) ≤ P₀ ^ (-1 + (1 - pExp ρ) + 1) :=
                    Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [hp2])
                _ = P₀ ^ (-1 : ℝ) * P₀ ^ (1 - pExp ρ) * P₀ ^ (1 : ℝ) := by rw [Real.rpow_add hP₀0, Real.rpow_add hP₀0]
                _ = P₀ ^ (-1 : ℝ) * P₀ ^ (1 - pExp ρ) * P₀ := by rw [Real.rpow_one]
          _ ≤ (Pamp.recip a₀ * M₀.coeff 0) * P₀ ^ (1 - pExp ρ) * P₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP₀0.le _)) hP₀0.le
          _ = Pamp.recip a₀ * P₀ * (M₀.coeff 0 * P₀ ^ (1 - pExp ρ)) := by ring
          _ ≤ Pamp.recip a₀ * P₀ * Δ₀ := mul_le_mul_of_nonneg_left hM0_lo (mul_nonneg (Pamp.recip_pos ha₀0.le).le hP₀0.le)
    have hr_hi : ∀ m : Fin 4, r m ≤ P₀ := by
      intro m; fin_cases m
      · exact hΔb₀_le.trans (hΔ₀_le1.trans hP₀1.le)
      · exact hΔb₀_le.trans (hΔ₀_le1.trans hP₀1.le)
      · show Pf.recip a₀ * Δ₀ / P₀ ≤ P₀
        have h0 : 0 ≤ Pf.recip a₀ * Δ₀ := mul_nonneg (Pf.recip_pos ha₀0.le).le hΔ₀_pos.le
        have h1 : Pf.recip a₀ * Δ₀ ≤ 1 := by nlinarith only [hPf_rec, hΔ₀_le1, hΔ₀_pos, Pf.recip_pos ha₀0.le]
        exact (div_le_self h0 hP₀1.le).trans (h1.trans hP₀1.le)
      · show Pamp.recip a₀ * P₀ * Δ₀ ≤ P₀
        have h1 : Pamp.recip a₀ * Δ₀ ≤ 1 := by nlinarith only [hPamp_rec, hΔ₀_le1, hΔ₀_pos, Pamp.recip_pos ha₀0.le]
        nlinarith only [h1, hP₀0]
    -- Define `E : (Fin 4 → ℝ) → (Fin 4 → ℝ)`
    let E : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun t m =>
      match m with
      | ⟨0, _⟩ => ς1 (Dr t) / r 0
      | ⟨1, _⟩ => ς2 (Dr t) / r 1
      | ⟨2, _⟩ => ςf (Dr t) / r 2
      | ⟨3, _⟩ => ςamp (Dr t) / r 3
    have hE_bd : ∀ t ∈ closedBall (0 : Fin 4 → ℝ) 2, ‖E t‖ ≤ 1 / 2 := by
      intro t ht
      have hα : Dr t ∈ box := hDr_mem.mp ht
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      intro m; rw [Real.norm_eq_abs]
      let numE : Fin 4 → ℝ := fun k =>
        match k with | ⟨0, _⟩ => ς1 (Dr t) | ⟨1, _⟩ => ς2 (Dr t) | ⟨2, _⟩ => ςf (Dr t) | ⟨3, _⟩ => ςamp (Dr t)
      have hnum : |numE m| ≤ P₀ ^ (-C.H0) := by
        fin_cases m
        · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hς1.2 _ hα)
        · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hς2.2 _ hα)
        · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hςf.2 _ hα)
        · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hςa.2 _ hα)
      have hEm : |E t m| = |numE m| / r m := by
        fin_cases m <;> simp [E, numE, abs_div, abs_of_pos (hr_pos _)]
      rw [hEm]
      calc |numE m| / r m
          ≤ P₀ ^ (-C.H0) / P₀ ^ (-4 : ℝ) := div_le_div₀ (Real.rpow_nonneg hP₀0.le _) hnum (Real.rpow_pos_of_pos hP₀0 _) (hr_lo m)
        _ = P₀ ^ (4 - C.H0) := by rw [← Real.rpow_sub hP₀0]; congr 1; ring
        _ ≤ P₀ ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [C.hH0])
        _ ≤ 1 / 2 := by
            rw [Real.rpow_neg hP₀0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              inv_le_comm₀ (pow_pos hP₀0 4) (by norm_num)]
            exact (show (1 / 2 : ℝ)⁻¹ ≤ P₀ by linarith only [hP₀8]).trans (le_self_pow₀ hP₀1.le (by norm_num))
    have hE_lip : LipschitzOnWith (1 / 2 : NNReal) E (closedBall (0 : Fin 4 → ℝ) 2) := by
      have hDr_norm : ‖Dr‖ ≤ P₀ := by
        refine ContinuousLinearMap.opNorm_le_bound _ hP₀0.le fun v => ?_
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hP₀0.le (norm_nonneg v))]
        intro m; rw [Real.norm_eq_abs, hDr_apply, abs_mul, abs_of_pos (hr_pos m)]
        exact mul_le_mul (hr_hi m) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v m) (abs_nonneg _) hP₀0.le
      have hDr_maps : MapsTo Dr (closedBall (0 : Fin 4 → ℝ) 2) box := fun t ht => hDr_mem.mp ht
      have hcomp_diff : ∀ (f : (Fin 4 → ℝ) → ℝ), ContDiffOn ℝ ∞ f box →
          (∀ α ∈ box, ‖fderivWithin ℝ f box α‖ ≤ P₀ ^ (-C.H0)) →
          ∀ m : Fin 4,
            DifferentiableOn ℝ (fun t => f (Dr t) / r m) (closedBall (0 : Fin 4 → ℝ) 2) ∧
            ∀ t ∈ closedBall (0 : Fin 4 → ℝ) 2,
              ‖fderivWithin ℝ (fun u => f (Dr u) / r m) (closedBall (0 : Fin 4 → ℝ) 2) t‖ ≤ 1 / 2 := by
        intro f hf hfd m
        have hud_B2 : UniqueDiffOn ℝ (closedBall (0 : Fin 4 → ℝ) 2) :=
          uniqueDiffOn_convex (convex_closedBall 0 2)
            ⟨0, by rw [interior_closedBall 0 (by norm_num)]; exact mem_ball_self (by norm_num)⟩
        have hd_comp : ∀ t ∈ closedBall (0 : Fin 4 → ℝ) 2,
            HasFDerivWithinAt (fun u => f (Dr u) / r m)
              ((r m)⁻¹ • ((fderivWithin ℝ f box (Dr t)).comp Dr)) (closedBall (0 : Fin 4 → ℝ) 2) t := by
          intro t ht
          have hft : HasFDerivWithinAt f (fderivWithin ℝ f box (Dr t)) box (Dr t) :=
            ((hf.differentiableOn (by norm_num)) (Dr t) (hDr_maps ht)).hasFDerivWithinAt
          have hc := hft.comp t Dr.hasFDerivAt.hasFDerivWithinAt hDr_maps
          exact (hc.const_mul (r m)⁻¹).congr_of_eventuallyEq
            (Eventually.of_forall fun u => div_eq_inv_mul _ _) (div_eq_inv_mul _ _)
        refine ⟨fun t ht => (hd_comp t ht).differentiableWithinAt, fun t ht => ?_⟩
        rw [(hd_comp t ht).fderivWithin (hud_B2 t ht), norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr_pos m)]
        calc (r m)⁻¹ * ‖(fderivWithin ℝ f box (Dr t)).comp Dr‖
            ≤ (r m)⁻¹ * (‖fderivWithin ℝ f box (Dr t)‖ * ‖Dr‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (inv_nonneg.mpr (hr_pos m).le)
          _ ≤ (P₀ ^ (-4 : ℝ))⁻¹ * (P₀ ^ (-C.H0) * P₀) :=
              mul_le_mul (inv_anti₀ (Real.rpow_pos_of_pos hP₀0 _) (hr_lo m))
                (mul_le_mul (hfd _ (hDr_maps ht)) hDr_norm (norm_nonneg _) (Real.rpow_nonneg hP₀0.le _))
                (by positivity) (inv_nonneg.mpr (Real.rpow_pos_of_pos hP₀0 _).le)
          _ = P₀ ^ (5 - C.H0) := by
              calc (P₀ ^ (-4 : ℝ))⁻¹ * (P₀ ^ (-C.H0) * P₀)
                  = P₀ ^ (4 : ℝ) * (P₀ ^ (-C.H0) * P₀ ^ (1 : ℝ)) := by
                    rw [← Real.rpow_neg hP₀0.le, neg_neg, Real.rpow_one]
                _ = P₀ ^ (4 + (-C.H0 + 1)) := by rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
                _ = P₀ ^ (5 - C.H0) := by congr 1; ring
          _ ≤ P₀ ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP₀1.le (by linarith only [C.hH0])
          _ ≤ 1 / 2 := by
              rw [Real.rpow_neg hP₀0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                inv_le_comm₀ (pow_pos hP₀0 3) (by norm_num)]
              exact (show (1 / 2 : ℝ)⁻¹ ≤ P₀ by linarith only [hP₀8]).trans (le_self_pow₀ hP₀1.le (by norm_num))
      have hc0 := hcomp_diff ς1 hς1.1 (fun α hα => (le_add_of_nonneg_left (abs_nonneg _)).trans (hς1.2 α hα)) 0
      have hc1 := hcomp_diff ς2 hς2.1 (fun α hα => (le_add_of_nonneg_left (abs_nonneg _)).trans (hς2.2 α hα)) 1
      have hc2 := hcomp_diff ςf hςf.1 (fun α hα => (le_add_of_nonneg_left (abs_nonneg _)).trans (hςf.2 α hα)) 2
      have hc3 := hcomp_diff ςamp hςa.1 (fun α hα => (le_add_of_nonneg_left (abs_nonneg _)).trans (hςa.2 α hα)) 3
      have hlip_m : ∀ m : Fin 4, LipschitzOnWith (1 / 2 : NNReal) (fun t => E t m) (closedBall (0 : Fin 4 → ℝ) 2) := by
        intro m
        have hconv : Convex ℝ (closedBall (0 : Fin 4 → ℝ) 2) := convex_closedBall 0 2
        fin_cases m
        · exact hconv.lipschitzOnWith_of_nnNorm_fderivWithin_le (fun t ht => hc0.1 t ht)
            (fun t ht => by exact_mod_cast hc0.2 t ht)
        · exact hconv.lipschitzOnWith_of_nnNorm_fderivWithin_le (fun t ht => hc1.1 t ht)
            (fun t ht => by exact_mod_cast hc1.2 t ht)
        · exact hconv.lipschitzOnWith_of_nnNorm_fderivWithin_le (fun t ht => hc2.1 t ht)
            (fun t ht => by exact_mod_cast hc2.2 t ht)
        · exact hconv.lipschitzOnWith_of_nnNorm_fderivWithin_le (fun t ht => hc3.1 t ht)
            (fun t ht => by exact_mod_cast hc3.2 t ht)
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro t₁ ht₁ t₂ ht₂
      rw [dist_pi_le_iff (by positivity)]
      intro m
      exact (lipschitzOnWith_iff_dist_le_mul.mp (hlip_m m)) t₁ ht₁ t₂ ht₂
    obtain ⟨tOf, htOf_lip, htOf_mem, htOf_eq, htOf_uniq⟩ := invert_near_identity_on_cube E hE_bd hE_lip
    let αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun θ => Dr (tOf θ)
    have hDr_lip : LipschitzWith ⟨P₀, hP₀0.le⟩ Dr := by
      have hDr_norm : ‖Dr‖ ≤ P₀ := by
        refine ContinuousLinearMap.opNorm_le_bound _ hP₀0.le fun v => ?_
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hP₀0.le (norm_nonneg v))]
        intro m; rw [Real.norm_eq_abs, hDr_apply, abs_mul, abs_of_pos (hr_pos m)]
        exact mul_le_mul (hr_hi m) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v m) (abs_nonneg _) hP₀0.le
      exact Dr.lipschitzWith.weaken (by exact_mod_cast hDr_norm)
    have hαOf_lip : LipschitzOnWith (⟨P₀, hP₀0.le⟩ * 2) αOf (cube 4) := hDr_lip.comp_lipschitzOnWith htOf_lip
    -- Relation between `t + E t = θ` and the 4 coordinate equations for `α = Dr t`:
    have hcoord_iff : ∀ (t θ : Fin 4 → ℝ),
        let α := Dr t
        let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
        let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
        let y₀m := mkState α
        (y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame1 / Δb₀ = θ 0 ∧
         y₀m.frameA PF ρ χ Fconst Tconst hβ₀ .frame2 / Δb₀ = θ 1 ∧
         Pf.eval a₀ * (P₀ * y₀m.fastZf PF ρ χ Fconst Tconst hβ₀ / Δ₀) = θ 2 ∧
         Pamp.eval a₀ * (y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .amp / (P₀ * Δ₀)) = θ 3) ↔
        t + E t = θ := by
      intro t θ
      have h0 : ((mkState (Dr t)).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .frame1) / Δb₀ = t 0 + E t 0 := by
        change ((mkState (Dr t)).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .frame1) / Δb₀ =
          t 0 + (((mkState (Dr t)).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .frame1) - Dr t 0) / r 0
        rw [hDr_apply, show r 0 = Δb₀ from rfl]; field_simp [hΔb₀_pos.ne']; ring
      have h1 : ((mkState (Dr t)).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .frame2) / Δb₀ = t 1 + E t 1 := by
        change ((mkState (Dr t)).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .frame2) / Δb₀ =
          t 1 + (((mkState (Dr t)).frameA PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .frame2) - Dr t 1) / r 1
        rw [hDr_apply, show r 1 = Δb₀ from rfl]; field_simp [hΔb₀_pos.ne']; ring
      have h2 : Pf.eval a₀ * (P₀ * (mkState (Dr t)).fastZf PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ / Δ₀) = t 2 + E t 2 := by
        change Pf.eval a₀ * (P₀ * (mkState (Dr t)).fastZf PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ / Δ₀) =
          t 2 + ((mkState (Dr t)).fastZf PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ - Dr t 2) / r 2
        rw [hDr_apply, show r 2 = Pf.recip a₀ * Δ₀ / P₀ from rfl]
        unfold PosPoly.recip
        field_simp [(Pf.eval_pos ha₀0.le).ne', hP₀0.ne', hΔ₀_pos.ne']; ring
      have h3 : Pamp.eval a₀ * ((mkState (Dr t)).modeQ PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .amp / (P₀ * Δ₀)) = t 3 + E t 3 := by
        change Pamp.eval a₀ * ((mkState (Dr t)).modeQ PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .amp / (P₀ * Δ₀)) =
          t 3 + ((mkState (Dr t)).modeQ PF ρ χ (fun _ => familyF0 PF ρ C χ β₀ K₀ hβ₀ (Dr t))
            (fun _ => familyT0 PF ρ C χ β₀ K₀ hβ₀ (Dr t)) hβ₀ .amp - Dr t 3) / r 3
        rw [hDr_apply, show r 3 = Pamp.recip a₀ * P₀ * Δ₀ from rfl]
        unfold PosPoly.recip
        field_simp [(Pamp.eval_pos ha₀0.le).ne', hP₀0.ne', hΔ₀_pos.ne']; ring
      dsimp only
      rw [h0, h1, h2, h3, funext_iff]
      simp only [Pi.add_apply]
      constructor
      · rintro ⟨e0, e1, e2, e3⟩ m
        fin_cases m
        · exact e0
        · exact e1
        · exact e2
        · exact e3
      · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    refine ⟨αOf, ⟨_, hαOf_lip⟩, hαOf_lip.continuousOn, fun θ hθ => hDr_mem.mp (htOf_mem θ hθ),
      fun θ hθ => (hcoord_iff (tOf θ) θ).mpr (htOf_eq θ hθ), fun θ hθ α hα e0 e1 e2 e3 => ?_⟩
    let t : Fin 4 → ℝ := fun m => α m / r m
    have hDrt : Dr t = α := by ext m; rw [hDr_apply]; exact mul_div_cancel₀ (α m) (hr_pos m).ne'
    have ht_mem : t ∈ closedBall (0 : Fin 4 → ℝ) 2 := hDr_mem.mpr (hDrt.symm ▸ hα)
    have hteq : t + E t = θ := (hcoord_iff t θ).mp (by rw [hDrt]; exact ⟨e0, e1, e2, e3⟩)
    rw [← hDrt, htOf_uniq θ hθ t ht_mem hteq]

end FamilyLemma

end ThermoBlowup.Dyn.VIIB
