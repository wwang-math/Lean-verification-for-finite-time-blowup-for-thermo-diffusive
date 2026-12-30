/-
Copyright (c) 2026. All rights reserved.

# The pocket reduction for the constructed family: scalar facts and assembly

The scalar relations on the pocket annulus (`|z| ≥ a²/P`, the residue and cold conditions of
`red_opnorm_pocket`), and the reduction estimate `pocketv4:operatorerror` for the constructed
family on `𝒜₀ = {N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)}`.
-/
import ThermoBlowup.RedPocketFamily

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section PocketScalars

lemma two_le_sqrt_two_pi : 2 ≤ Real.sqrt (2 * π) := by
  have h : (2 : ℝ) ^ 2 ≤ 2 * π := by nlinarith [Real.pi_gt_three]
  calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (2 * π) := Real.sqrt_le_sqrt h

lemma sqrt_two_pi_le_three : Real.sqrt (2 * π) ≤ 3 := by
  have h : 2 * π ≤ (3 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d2]
  calc Real.sqrt (2 * π) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt h
    _ = 3 := Real.sqrt_sq (by norm_num)

lemma sqrt_two_pi_mul_le {a : ℝ} (ha : 0 ≤ a) : Real.sqrt (2 * π * a) ≤ 3 * Real.sqrt a := by
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right sqrt_two_pi_le_three (Real.sqrt_nonneg _)

lemma hermC_zero_inv_sq_le {a : ℝ} (ha : 1 ≤ a) : (hermC a 0)⁻¹ ^ 2 ≤ Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have h := hermC_sq ha0 0
  simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at h
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have h2π := two_le_sqrt_two_pi
  rw [inv_pow, h, inv_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma le_exp_half_of_ge {a : ℝ} (ha : 64 ≤ a) : a ≤ Real.exp (a / 2) := by
  have h1 := Real.add_one_le_exp (a / 4)
  have h2 : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 0 ≤ a / 4 + 1 := by linarith
  have h4 : (a / 4 + 1) * (a / 4 + 1) ≤ Real.exp (a / 4) * Real.exp (a / 4) :=
    mul_le_mul h1 h1 h3 (Real.exp_pos _).le
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The scalar facts on the pocket annulus**: with `P_*(a) ≤ 2P ≤ 4P_*(a)`, `|b|ℰ_a ≥ N₀ ≥ 4`,
`z = 2ab`, and the window `18a(Z + |c₀|) ≤ P`: `|z| ≥ a²/P`; the residue condition
`h₀⁻²√(2Z/P)e^{-ax_c²/2} ≤ 18|z|`; and the cold condition `e^{-(37a + 13)}/(2(9 + 2a)²) ≤
8|z|/a`. -/
theorem pocket_scalars : ∃ A : ℝ, 64 ≤ A ∧ ∀ a, A ≤ a → ∀ P Z c₀ N₀ : ℝ, ∀ b : ℂ,
    Pstar a ≤ 2 * P → P ≤ 2 * Pstar a → 4 ≤ N₀ → N₀ ≤ ‖b‖ * kumG (a / 2) → 0 ≤ Z →
    18 * a * (Z + |c₀|) ≤ P → 2 * Z ≤ P →
    a ^ 2 / P ≤ ‖2 * (a : ℂ) * b‖ ∧
    (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 2) ≤
      (3 * 8 - 6) * ‖2 * (a : ℂ) * b‖ ∧
    Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤ ‖2 * (a : ℂ) * b‖ * (8 / a) := by
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 2 + (7 * (672 * Real.exp 6 + 12) + 12) / 64 := ⟨_, rfl⟩
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  refine ⟨max 64 (max K₀ 100), le_max_left _ _, fun a ha P Z c₀ N₀ b hP1 hP2 hN₀ hb hZ hw hZP => ?_⟩
  have ha64 : 64 ≤ a := le_trans (le_max_left _ _) ha
  have haK : K₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = Real.sqrt (2 * π * a) * Real.exp (a / 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEd]; positivity
  have hPs' := abs_le.mp (Pstar_asymp ha0)
  rw [← hEd] at hPs'
  -- `E ≥ 8`
  have hE8 : 8 ≤ E := by
    have h1 : 1 ≤ Real.sqrt (2 * π * a) := by
      have : (1 : ℝ) ≤ 2 * π * a := by nlinarith [Real.pi_gt_three]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt this
    have h2 : 8 ≤ Real.exp (a / 2) := by
      have := Real.add_one_le_exp (a / 2); linarith
    rw [hEd]; nlinarith
  have hP3 : 3 ≤ P := by linarith [hPs'.1]
  have hP0 : 0 < P := by linarith
  -- `ℰ_a ≤ 2E/a`
  have hG := kumG_half_asymp (by linarith : (24 : ℝ) ≤ a)
  rw [← hEd, ← hK₀] at hG
  have hG2 : kumG (a / 2) * a / E ≤ 2 := by
    have := (abs_le.mp hG).2
    have h : K₀ / a ≤ 1 := by rw [div_le_one ha0]; exact haK
    linarith
  have hGle : kumG (a / 2) * a ≤ 2 * E := by
    rw [div_le_iff₀ hE0] at hG2; linarith
  have hGP : kumG (a / 2) * a ≤ 8 * P := by linarith [hPs'.1]
  -- `|z| ≥ a²/P`
  have hz : ‖2 * (a : ℂ) * b‖ = 2 * a * ‖b‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
  have hGpos : 0 < kumG (a / 2) := kumG_pos (by linarith)
  have hzlow : a ^ 2 / P ≤ ‖2 * (a : ℂ) * b‖ := by
    rw [hz, div_le_iff₀ hP0]
    -- `4a ≤ N₀a ≤ ‖b‖ℰ_a a ≤ 8P‖b‖`
    have h1 : 4 * a ≤ ‖b‖ * (kumG (a / 2) * a) := by
      have := mul_le_mul_of_nonneg_right (hN₀.trans hb) ha0.le
      linarith
    have h2 : ‖b‖ * (kumG (a / 2) * a) ≤ ‖b‖ * (8 * P) :=
      mul_le_mul_of_nonneg_left hGP (norm_nonneg _)
    nlinarith
  refine ⟨hzlow, ?_, ?_⟩
  · -- the residue condition
    have hh := hermC_zero_inv_sq_le (by linarith : (1 : ℝ) ≤ a)
    have hs2 : Real.sqrt (2 * Z / P) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hP0]; exact hZP
    obtain ⟨xc, hxcd⟩ : ∃ xc, xc = xof P c₀ (-Z) := ⟨_, rfl⟩
    rw [← hxcd]
    obtain ⟨ε, hεd⟩ : ∃ ε, ε = (Z + |c₀|) / P := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := by rw [hεd]; positivity
    have haε : a * ε ≤ 1 / 18 := by
      rw [hεd, mul_div_assoc', div_le_iff₀ hP0]; linarith
    have hε1 : ε ≤ 1 / 2 := by nlinarith
    have hxc1 : 1 - ε ≤ xc := by
      rw [hxcd, hεd]; unfold xof
      have h1 : -(Z + |c₀|) ≤ -Z - c₀ := by linarith [le_abs_self c₀]
      have h2 := div_le_div_of_nonneg_right h1 hP0.le
      rw [neg_div] at h2
      linarith
    have hxc0 : 0 ≤ xc := by linarith
    have hsq : 1 - 2 * ε ≤ xc ^ 2 := by nlinarith
    have hexp : Real.exp (-(a * xc ^ 2) / 2) ≤ 2 * Real.exp (-(a / 2)) := by
      have h1 : -(a * xc ^ 2) / 2 ≤ -(a / 2) + a * ε := by
        have := mul_le_mul_of_nonneg_left hsq ha0.le
        nlinarith
      have h2 : Real.exp (a * ε) ≤ 2 :=
        calc Real.exp (a * ε) ≤ Real.exp (Real.log 2) :=
              Real.exp_le_exp.mpr (by have := Real.log_two_gt_d9; linarith)
          _ = 2 := Real.exp_log (by norm_num)
      calc Real.exp (-(a * xc ^ 2) / 2) ≤ Real.exp (-(a / 2) + a * ε) := Real.exp_le_exp.mpr h1
        _ = Real.exp (-(a / 2)) * Real.exp (a * ε) := Real.exp_add _ _
        _ ≤ Real.exp (-(a / 2)) * 2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 2 * Real.exp (-(a / 2)) := by ring
    -- `e^{-a/2} ≤ 4√(2πa)/P`
    have hea : Real.exp (-(a / 2)) * P ≤ 4 * Real.sqrt (2 * π * a) := by
      have h1 : P ≤ 4 * E := by linarith [hPs'.2]
      have h2 : Real.exp (-(a / 2)) * E = Real.sqrt (2 * π * a) := by
        rw [hEd, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
      calc Real.exp (-(a / 2)) * P ≤ Real.exp (-(a / 2)) * (4 * E) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 4 * Real.sqrt (2 * π * a) := by rw [← h2]; ring
    have hs3 := sqrt_two_pi_mul_le ha0.le
    have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
    have hsa0 := Real.sqrt_nonneg a
    have hX0 : 0 ≤ (hermC a 0)⁻¹ ^ 2 := sq_nonneg _
    have hkey : (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xc ^ 2) / 2) * P ≤
        24 * a := by
      calc (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xc ^ 2) / 2) * P
          ≤ Real.sqrt a * 1 * (2 * Real.exp (-(a / 2))) * P := by
            gcongr
        _ = 2 * Real.sqrt a * (Real.exp (-(a / 2)) * P) := by ring
        _ ≤ 2 * Real.sqrt a * (4 * (3 * Real.sqrt a)) :=
            mul_le_mul_of_nonneg_left (hea.trans (by linarith [hs3])) (by positivity)
        _ = 24 * a := by
            rw [show 2 * Real.sqrt a * (4 * (3 * Real.sqrt a)) = 24 * (Real.sqrt a * Real.sqrt a) by
              ring, hsa]
    have h18 : 24 * a ≤ (3 * 8 - 6) * (a ^ 2 / P) * P := by
      rw [mul_assoc, div_mul_cancel₀ _ hP0.ne']; nlinarith
    have hfin := hkey.trans h18
    have := le_of_mul_le_mul_right hfin hP0
    exact this.trans (mul_le_mul_of_nonneg_left hzlow (by norm_num))
  · -- the cold condition
    have hPe : P ≤ Real.exp (36 * a) := by
      have h1 : P ≤ 4 * E := by linarith [hPs'.2]
      have h2 : Real.sqrt (2 * π * a) ≤ Real.exp (a / 2) := by
        have h3 := sqrt_two_pi_mul_le ha0.le
        have h4 : 3 * Real.sqrt a ≤ a := by
          have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
          have h8 : 8 ≤ Real.sqrt a := by
            calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt a := Real.sqrt_le_sqrt (by linarith)
          nlinarith
        linarith [le_exp_half_of_ge ha64]
      have h5 : 4 ≤ Real.exp (35 * a) := by
        have := Real.add_one_le_exp (35 * a); linarith
      have h6 : 4 * E ≤ Real.exp (36 * a) := by
        rw [hEd]
        calc 4 * (Real.sqrt (2 * π * a) * Real.exp (a / 2)) ≤
              Real.exp (35 * a) * (Real.exp (a / 2) * Real.exp (a / 2)) := by
              gcongr
          _ = Real.exp (36 * a) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      linarith
    have hz8 : 8 * a * Real.exp (-(36 * a)) ≤ ‖2 * (a : ℂ) * b‖ * (8 / a) := by
      have h1 : a ^ 2 / Real.exp (36 * a) ≤ a ^ 2 / P :=
        div_le_div_of_nonneg_left (by positivity) hP0 hPe
      have h2 : a ^ 2 / Real.exp (36 * a) * (8 / a) = 8 * a * Real.exp (-(36 * a)) := by
        rw [Real.exp_neg]; field_simp
      rw [← h2]
      exact mul_le_mul_of_nonneg_right (h1.trans hzlow) (by positivity)
    refine le_trans ?_ hz8
    have h1 : Real.exp (-((4 * 8 + 5) * a + 13)) ≤ Real.exp (-(36 * a)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 ≤ 2 * (1 + 8 + 2 * a) ^ 2 := by nlinarith
    have h3 : Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤
        Real.exp (-((4 * 8 + 5) * a + 13)) := div_le_self (Real.exp_pos _).le h2
    have h4 : Real.exp (-(36 * a)) ≤ 8 * a * Real.exp (-(36 * a)) := by
      have := Real.exp_pos (-(36 * a))
      nlinarith
    exact h3.trans (h1.trans h4)

end PocketScalars

section PocketReductionAt

variable {K K' : ℝ → ℝ → ℝ}

lemma one_sub_xof_le {P c₀ Z : ℝ} (hP : 0 < P) : |xof P c₀ (-Z) - 1| ≤ |Z + c₀| / P := by
  unfold xof
  rw [show 1 + (-Z - c₀) / P - 1 = -((Z + c₀) / P) by ring, abs_neg, abs_div, abs_of_pos hP]

set_option maxHeartbeats 16000000 in
/-- **The pocket reduction estimate at one parameter** (`pocketv4:operatorerror`): the block
hypotheses with `M = 8` are checked from the profile facts, the pocket outer data and the pocket
scalars; the reduction estimate follows from `red_opnorm_pocket` and the error bound. -/
theorem pocket_reduction_at {β ν N₀ a : ℝ} {y : V5} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hN₀ : 4 ≤ N₀) (ha : 0 < a) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y) (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPFb : ∀ x, Pr.F x ≤ 100 * ν * Pstar a ^ 2) (hPstar0 : 0 ≤ Pstar a)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {Cf0 : ℝ} (hCf00 : 0 ≤ Cf0) {ξm KN C : ℝ}
    (hzΦ : ∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / asmP K K' β ν y ξm ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤
          Cf0 * asmP K K' β ν y ξm ^ 4 * ‖g‖)
    (hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / asmP K K' β ν y ξm ≤ ‖z‖ →
      ‖Φ z‖ ≤ asmP K K' β ν y ξm)
    (hout : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) →
      ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ‖b‖ ≤ 1 / 8064 ∧
      (∀ x, |x - 1| ≤ 1 / a ^ 2 →
        serSol ν a 0 (2 * a * b - a - Pr.μ) x ≠ 0 ∧
        serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧
        ‖evenV ν a (2 * a * b - a - Pr.μ) x‖ ≤ 8) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x =
          (2 * a * b - a) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 a (2 * a * b - a) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8) ∧
        (∀ x, |x - 1| ≤ 1 / a ^ 2 →
          evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 ∧
          ‖chatC a ν Pr.μ (2 * a * b) gm gm1 x -
            cOut a ν Pr.μ (2 * a * b)‖ ≤ 2400000 * a * |x - 1|) ∧
        ‖cOut a ν Pr.μ (2 * a * b)‖ ≤ 100)
    (hsc : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) →
      a ^ 2 / asmP K K' β ν y ξm ≤ ‖2 * (a : ℂ) * b‖ ∧
      (hermC a 0)⁻¹ ^ 2 *
          Real.sqrt (2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) / asmP K K' β ν y ξm) *
          Real.exp (-(a * xof (asmP K K' β ν y ξm) innerC0
            (-((KN + 96) * Real.log (asmP K K' β ν y ξm))) ^ 2) / 2) ≤
        (3 * 8 - 6) * ‖2 * (a : ℂ) * b‖ ∧
      Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤
        ‖2 * (a : ℂ) * b‖ * (8 / a))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (Fa : AsmFacts K K' β ν y) (hPs0 : 0 < asmP K K' β ν y ξm) (ha64 : 64 ≤ a)
    (hPstar : Pstar a ≤ 2 * asmP K K' β ν y ξm)
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) →
      |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm ∧
      |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm)
    (hhot : ∀ η ∈ Icc 0 (asmP K K' β ν y ξm),
      1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η)
    (hc0 : innerC0 - asmP K K' β ν y ξm < -(KN * Real.log (asmP K K' β ν y ξm)))
    (htail : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN *
        Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(((20 : ℕ) : ℝ) + 1)))
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν y ξm)) - innerC0) /
        asmP K K' β ν y ξm),
      Real.exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-(12 * 8 + 30 : ℝ)))
    (hKN0 : 0 < KN) (hlog1 : 1 ≤ Real.log (asmP K K' β ν y ξm))
    (hwin : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      4 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      8 * (8 + a) * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      18 * a * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      3 * C * a ^ 6 / asmP K K' β ν y ξm ≤ 1 / 4 ∧
      2 * Real.exp a * (1 / asmP K K' β ν y ξm ^ 13) ≤ 1 ∧
      (KN + 96) * Real.log (asmP K K' β ν y ξm) + 1 ≤ asmP K K' β ν y ξm ∧
      1 ≤ asmP K K' β ν y ξm ∧
      Real.exp (-((12 * 8 + 30) * Real.log (asmP K K' β ν y ξm))) ≤
        1 / asmP K K' β ν y ξm ^ 13 * Real.exp (-((4 * 8 + 5) * a + 13)) /
          (2 * (1 + 8 + 2 * a) ^ 2))
    (hwide : a ^ 2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) ≤
      asmP K K' β ν y ξm)
    (hfin : ∀ Ks Kn Cf : ℝ, 0 ≤ Ks → Ks ≤ 7 * a * asmP K K' β ν y ξm → 0 ≤ Kn →
      Kn ≤ 2 * asmP K K' β ν y ξm → 0 ≤ Cf → Cf ≤ Cf0 * asmP K K' β ν y ξm ^ 4 →
      blockErrG a (asmP K K' β ν y ξm) innerC0
          ((KN + 96) * Real.log (asmP K K' β ν y ξm)) (3 * C * a ^ 6 / asmP K K' β ν y ξm)
          8 (1 / 2) (1 / 9) (1 / asmP K K' β ν y ξm ^ 13)
          (2400000 * a * (((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) /
            asmP K K' β ν y ξm)) 100 +
        2 * tailErrG a Ks Kn (10 * Pstar a)
          (ν * asmP K K' β ν y ξm ^ 2 * (1 / 2)) (asmP K K' β ν y ξm) Cf
          (1 / asmP K K' β ν y ξm ^ 20) ((KN + 96) * Real.log (asmP K K' β ν y ξm) - 1) 100 ≤
        1 / a ^ 3) :
    ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ (2 * a * b))
            (Φ (2 * a * b))) -
        thresholdOp - cOut a ν Pr.μ (2 * a * b) • (innerSL ℂ vL).smulRight uL‖ ≤
        1 / a ^ 3 := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hZ21, hc0Z, h4Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1, hcoldε⟩ := hwin
  set Ps := asmP K K' β ν y ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  -- the window
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := by
    intro η hη
    have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith [hη.1])
        hPs0.le
      linarith
    linarith
  have hε0 : 0 ≤ C * a ^ 6 / Ps := by
    have := hδ14
    by_contra hneg
    push_neg at hneg
    have h0 := (hrel 0 (by rw [abs_zero]; positivity)).1
    linarith [abs_nonneg (momQ K K' β ν y Ps 0 / innerQ 0 - 1)]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C * a ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C * a ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * a ^ 6 / Ps = 3 * (C * a ^ 6 / Ps) := by ring
  have hε1 : C * a ^ 6 / Ps ≤ 1 := by linarith
  have hεδ : 3 * (C * a ^ 6 / Ps) ≤ 3 * C * a ^ 6 / Ps := le_of_eq h3e.symm
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0
    rw [hPF]
    unfold profE asmR
    rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  -- the cut near `x = 1`
  have hcut1 : |xof Ps innerC0 (-Z) - 1| ≤ (Z + |innerC0|) / Ps := by
    refine (one_sub_xof_le hPs0).trans ?_
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by rw [abs_of_nonneg
      (by linarith : (0 : ℝ) ≤ Z)])) hPs0.le
  have hcuta : (Z + |innerC0|) / Ps ≤ 1 / a ^ 2 := by
    rw [div_le_div_iff₀ hPs0 (by positivity)]; linarith
  intro b hb1 hb2
  obtain ⟨hbsmall, hVx, gm, gm1, gm2, hm, hm1, hgode, hgnz, hrec, hgU, hcut, hcb⟩ :=
    hout b hb1 hb2
  obtain ⟨hzlow, hKp, hcoldz⟩ := hsc b hb1
  have hz : ‖2 * (a : ℂ) * b‖ = 2 * a * ‖b‖ := scaled_norm ha.le b
  have hzs : ‖2 * (a : ℂ) * b‖ ≤ a / 2 := by rw [hz]; nlinarith [norm_nonneg b]
  have hzn : ‖2 * (a : ℂ) * b‖ ≤ 8 * a := by linarith
  have hzs16 : ‖2 * (a : ℂ) * b‖ ≤ a / 16 := by rw [hz]; nlinarith [norm_nonneg b]
  have hzre : -(a / 16) ≤ (2 * (a : ℂ) * b).re := by
    have h := Complex.abs_re_le_norm (2 * (a : ℂ) * b)
    have := (abs_le.mp h).1
    linarith
  have hzpos : 0 < ‖2 * (a : ℂ) * b‖ := lt_of_lt_of_le (by positivity) hzlow
  have hz0 : 2 * (a : ℂ) * b ≠ 0 := norm_pos_iff.mp hzpos
  have hzΓ : 2 * (a : ℂ) * b ∈ nonEig (ouGenLin ha) :=
    mem_nonEig_ouGenLin ha (by linarith) hz0
  have hzΓ' : (starRingEnd ℂ) (2 * (a : ℂ) * b) ∈ nonEig (ouGenLin ha) := by
    refine mem_nonEig_ouGenLin ha (by rw [Complex.conj_re]; linarith) fun h => ?_
    have := congrArg norm h
    rw [Complex.norm_conj, norm_zero] at this
    linarith
  have hzΦ' := hzΦ _ hzre hz0
  have B : BlockHyp a ν Pr.μ Ps innerC0 Z (3 * C * a ^ 6 / Ps) 8 (1 / 2) (1 / 9)
      (1 / Ps ^ 13) (2 * (a : ℂ) * b) Pr.E Pr.F := by
    refine ⟨ha64, by norm_num, by linarith, hν1, hν2, hPμ0, hPμ1, hzre, hzn, hP1, hZ21, hc0Z,
      h4Z, hLPw, hτP, by rw [h3e]; linarith, hδ14, hPEc, Pr.hE0, by norm_num, ?_, hPFc, Pr.hF0,
      ?_, ?_,
      by norm_num, ?_, by positivity, hεEa, ?_, ?_⟩
    · intro x; rw [hPE]; exact family_hEb hν0 hmax x
    · rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) (by linarith)
    · exact family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
    · rw [hPE]; exact family_hmass hPs0 (by linarith) (by positivity) hZ1P hhot
    · rw [hPE]; exact family_hcold hPs0 (by linarith) hcold hcoldε
    · intro x hx'
      have hx1 : |x - 1| ≤ 1 / a ^ 2 := by
        rw [abs_of_nonpos (by linarith [hx'.2])]
        have := (abs_le.mp hcut1).1
        linarith [hcuta, hx'.1]
      exact hVx x hx1
  have hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ 10 * Pstar a := fun x _ =>
    family_hρ hν0 hPstar0 hPFb x
  have hEz : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤
      ‖2 * (a : ℂ) * b‖ * (8 / a) * (1 / Ps ^ 13) := by
    intro x hx'
    rw [hPE]
    refine (family_hcold hPs0 (by linarith) hcold hcoldε x hx').trans ?_
    rw [mul_div_assoc]
    calc 1 / Ps ^ 13 * (Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2))
        ≤ 1 / Ps ^ 13 * (‖2 * (a : ℂ) * b‖ * (8 / a)) :=
          mul_le_mul_of_nonneg_left hcoldz (by positivity)
      _ = ‖2 * (a : ℂ) * b‖ * (8 / a) * (1 / Ps ^ 13) := by ring
  -- the cut coefficient
  obtain ⟨hVU, hĉ⟩ := hcut _ (hcut1.trans hcuta)
  have hĉ' : ‖chatC a ν Pr.μ (2 * a * b) gm gm1 (xof Ps innerC0 (-Z)) -
      cOut a ν Pr.μ (2 * a * b)‖ ≤ 2400000 * a * ((Z + |innerC0|) / Ps) :=
    hĉ.trans (mul_le_mul_of_nonneg_left hcut1 (by positivity))
  have hmain := red_opnorm_pocket Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ' B
    (hΦP _ hzΦ' hz0 hzre hzlow) hz0 hzs hKp hEz hm hm1 hgode hgnz hgU hrec hVU hĉ' hcb
    (Z₁ := Z - 1) (by linarith) (by linarith) hρ hTi hT (by positivity)
    (hΦadj _ hzΦ' hz0 hzre hzlow)
  have hhC := hermC_pos ha 0
  refine hmain.trans (hfin _ _ _ (by positivity) ?_ (by positivity) ?_ (by positivity) le_rfl)
  · -- `K_s ≤ 7aP`
    have hh := hermC_zero_inv_sq_le (by linarith : (1 : ℝ) ≤ a)
    have hh1 : (hermC a 0)⁻¹ ≤ a := by
      have h0 : 0 ≤ (hermC a 0)⁻¹ := inv_nonneg.mpr (hermC_pos ha 0).le
      have hsa : Real.sqrt a ≤ a := by
        have := Real.sqrt_le_sqrt (show a ≤ a ^ 2 by nlinarith)
        rwa [Real.sqrt_sq ha.le] at this
      nlinarith
    have hzinv : 1 / ‖2 * (a : ℂ) * b‖ ≤ Ps := by
      rw [div_le_iff₀ hzpos]
      have : a ^ 2 / Ps * Ps = a ^ 2 := div_mul_cancel₀ _ hPs0.ne'
      nlinarith
    have e : 1 / (hermC a 0 * ‖2 * (a : ℂ) * b‖) = (hermC a 0)⁻¹ * (1 / ‖2 * (a : ℂ) * b‖) := by
      field_simp
    rw [e]
    have : (hermC a 0)⁻¹ * (1 / ‖2 * (a : ℂ) * b‖) ≤ a * Ps :=
      mul_le_mul hh1 hzinv (by positivity) ha.le
    nlinarith
  · -- `K_n ≤ 2P`
    rw [div_le_iff₀ hzpos]
    have : a ^ 2 / Ps * Ps = a ^ 2 := div_mul_cancel₀ _ hPs0.ne'
    nlinarith

end PocketReductionAt

end ThermoBlowup
