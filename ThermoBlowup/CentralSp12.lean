/-
Copyright (c) 2026. All rights reserved.

# Quantitative Physical Central Projection Derivatives & Physical Row Derivatives
(`centralgraphv4:projections`, `centralgraphv4:rows`)

Formalizes the complete Theorem `centralgraphv4:projections` (`paper.txt` lines 15789–15864) and
Corollary `centralgraphv4:rows` (`paper.txt` lines 15866–15915) for the constructed family
(`hF : ColdFamily K K'`):

1. **Canonical pin weight & reduced resolvent `R_c(z)` (`centralgraphv4:reduced`)**:
   - `canonPinOmega` satisfies `Continuous`, support in `[-1, 1]`, and `∫ ω ϑ' ≠ 0`, instantiating
     `BurnRows.burnlowv4_theorem_family` alongside `FLResAnnulus.fixedlowv4_resolvent_annulus_family`
     to give on `closedBall 0 ((1 / 64) * a)` (which contains both central eigenvalues `λ_s, λ_amp`):
     `‖R_c(z)‖ ≤ 2 * KR * a ^ DR` and `‖R_c(z) (C_r h)‖ ≤ 2 * C_amb * a^{-1/2} * ‖h‖`.
2. **Exact four-block contour derivative (`proj_deriv_four_blocks_at`)**:
   - From `RieszPerturb.rieszP_pert_hasDerivAt` and `Wave2.leftPertInt_C1`, the fixed-domain
     physical contour Riesz projections `Pi_s_dom, Pi_amp_dom : ℝ → 𝓗₀ →L[ℂ] 𝒟₀` are `ContDiffOn ℝ 1`
     on `ball β₀ δ` and their derivatives at `β₀` equal
     `Pi_i_dot g = (2πi)⁻¹ • ∮_{C_i} R₀(z) (β₀ • 𝓛̇_{β₀} (R₀d(z) g)) dz`.
   - Cauchy's integral formula on `C_i` yields all four exact blocks:
     * `Q_c (Pi_i_dot (Pi_i g)) = ψ_i g • R_c(λ_i) (𝓛̇ φ_i)`,
     * `Pi_j (Pi_i_dot (Pi_i g)) = (λ_i - λ_j)⁻¹ * ψ_j(𝓛̇ φ_i) * ψ_i g • φ_j`,
     * `Pi_i (Pi_i_dot (Q_c g)) = ψ_{i,Ldot}(R_c(λ_i) g) • φ_i`,
     * `Pi_i (Pi_i_dot (Pi_j g)) = (λ_i - λ_j)⁻¹ * ψ_i(𝓛̇ φ_j) * ψ_j g • φ_i`.
   - Combining with `CentralSp7.centralspacev4_dilationnorm_family`, `Wave2.ampparamv4_reaction_family`,
     `CentralSp12a.centralgraphv4_left_family`, `Wave2.ampdiagv4_weaknumerator_family`,
     `Wave2.ampparamv4_lambda_family`, and `CentralGraph.{projection_deriv_bound, offdiag_block_bound}`
     proves **`centralgraphv4:projection-est`**:
     `‖β₀ • deriv Pi_s β₀‖ + ‖β₀ • deriv Pi_amp β₀‖ ≤ C_proj * (a₀ + 1)^k_proj`.
3. **Corollary `centralgraphv4:rows` (`centralgraphv4_rows_family`)**:
   - Equation **`centralgraphv4:offrow`**: for either central mode `i ∈ {s, amp}` and ANY locally
     differentiable row family `ψ_t` with `ψ_t (Pi_i(t) U) = ψ_t U` and `ψ_{β₀} = ψ_i`,
     `‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_i(β₀))‖ ≤ C_row * (a₀ + 1)^k_row`.
   - Equation **`centralgraphv4:rowformula`**: for any locally differentiable dual column `φ_t` with
     `ψ_t (φ_t) = 1` and `φ_{β₀} = φ_i`, putting `γ_i = ψ_i (β₀ • deriv φ_t β₀)`,
     `∀ U, (β₀ • deriv ψ_t β₀) U = ψ_i ((β₀ • deriv Pi_i β₀) U) - γ_i * ψ_i U`.
   - Unconditional core-normalized amplitude row bound: for `ℓ_amp t := (dom0EvalU0 ha₀).comp (Pi_amp_dom t)`,
     `ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ)`, `ℓ_amp β₀ = ψA`,
     `‖γ_amp‖ ≤ C_diag * (a₀ + 1)^k_diag * Pr₀.μ * Pstar a₀`, and
     `‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1)^k_row`.
   - Physical Gaussian density derivative `(p · m)˙ = (ṗ - ½ ȧ x² p) m` (`CentralRows.gaussian_density_deriv`)
     and graph moment control `‖½ ȧ x² p_i‖_{X²} ≤ C_row * (a₀ + 1)^k_row` for both central rows.
-/
import ThermoBlowup.CentralSp12a
import ThermoBlowup.CentralSp9
import ThermoBlowup.CentralRows
import ThermoBlowup.Wave2_W8
import ThermoBlowup.Wave2_W9
import ThermoBlowup.Wave2_W10
import ThermoBlowup.BurnRows2
import ThermoBlowup.FLResAnnulus

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.CentralSp

/-! ### Section 1: Canonical pin weight & half-disc `R_c(z)` norm bound -/

section CanonPin

/-- Canonical continuous compactly supported pin test function `ω(η) = max(0, 1 - |η|)`. -/
private def canonPinOmega (η : ℝ) : ℝ := max 0 (1 - |η|)

private lemma canonPinOmega_continuous : Continuous canonPinOmega :=
  continuous_const.max (continuous_const.sub continuous_abs)

private lemma canonPinOmega_support : ∀ η : ℝ, 1 ≤ |η| → canonPinOmega η = 0 := fun η hη =>
  max_eq_left (by linarith only [hη])

private lemma canonPinOmega_integral_ne_zero :
    ∫ η : ℝ, canonPinOmega η * deriv innerTheta η ≠ 0 := by
  have hderiv : ∀ η : ℝ, deriv innerTheta η = fundY1 η := fun η => (hasDerivAt_innerTheta η).deriv
  have hY_nonpos : ∀ η : ℝ, fundY1 η ≤ 0 := fun η => neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hY_half : ∀ η : ℝ, η ≤ 0 → fundY1 η ≤ -(1 / 2 : ℝ) := fun η hη => by
    have hθ1 : 1 ≤ innerTheta η := by
      have := innerTheta_strictAnti.antitone hη
      rwa [innerTheta_zero] at this
    have hF1 : innerF 1 ≤ innerF (innerTheta η) :=
      innerF_monotoneOn (by norm_num : (0 : ℝ) ≤ 1) (innerTheta_pos η).le hθ1
    have hF_lo : (1 / 4 : ℝ) ≤ innerF 1 := by
      unfold innerF
      have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      have hinv : Real.exp (-1) ≤ 3 / 8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith only [he1]
      linarith only [hinv]
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (innerF (innerTheta η)) := by
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (innerF (innerTheta η)) := Real.sqrt_le_sqrt (by linarith only [hF1, hF_lo])
    unfold fundY1; linarith only [hsq]
  have hθ_cont : Continuous innerTheta :=
    continuous_iff_continuousAt.mpr fun η => (hasDerivAt_innerTheta η).continuousAt
  have hY_cont : Continuous fundY1 :=
    (Real.continuous_sqrt.comp (continuous_innerF.comp hθ_cont)).neg
  have hf_cont : Continuous (fun η => canonPinOmega η * deriv innerTheta η) := by
    have heq : (fun η => canonPinOmega η * deriv innerTheta η) = fun η => canonPinOmega η * fundY1 η :=
      funext fun η => by rw [hderiv η]
    rw [heq]; exact canonPinOmega_continuous.mul hY_cont
  have hsupp : Function.support (fun η => canonPinOmega η * deriv innerTheta η) ⊆ Icc (-1 : ℝ) 1 := by
    intro η hη
    by_contra hnot
    have habs : 1 ≤ |η| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
      · rw [abs_of_pos (by linarith only [h2])]; linarith only [h2]
    exact hη (by dsimp only; rw [canonPinOmega_support η habs, zero_mul])
  have hint : Integrable (fun η => canonPinOmega η * deriv innerTheta η) volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  have hneg_nn : ∀ η : ℝ, 0 ≤ -(canonPinOmega η * deriv innerTheta η) := fun η => by
    rw [hderiv η, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (hY_nonpos η)
  have hset_le : ∫ η in Icc (-(1 / 2 : ℝ)) 0, -(canonPinOmega η * deriv innerTheta η) ≤
      ∫ η : ℝ, -(canonPinOmega η * deriv innerTheta η) :=
    setIntegral_le_integral hint.neg (Eventually.of_forall hneg_nn)
  have hconst_le : ∫ η in Icc (-(1 / 2 : ℝ)) 0, (1 / 4 : ℝ) ≤
      ∫ η in Icc (-(1 / 2 : ℝ)) 0, -(canonPinOmega η * deriv innerTheta η) := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      hint.neg.integrableOn measurableSet_Icc fun η hη => ?_
    rw [hderiv η]
    have hω : 1 / 2 ≤ canonPinOmega η := by
      have habs : |η| ≤ 1 / 2 := abs_le.mpr ⟨hη.1, by linarith only [hη.2]⟩
      exact le_trans (by linarith only [habs]) (le_max_right 0 (1 - |η|))
    have hY : 1 / 2 ≤ -fundY1 η := by linarith only [hY_half η hη.2]
    have hmul : (1 / 4 : ℝ) ≤ canonPinOmega η * (-fundY1 η) := by nlinarith only [hω, hY]
    linarith only [hmul]
  have hval : ∫ _ in Icc (-(1 / 2 : ℝ)) 0, (1 / 4 : ℝ) = 1 / 8 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  intro h0
  have hneg_zero : ∫ η : ℝ, -(canonPinOmega η * deriv innerTheta η) = 0 := by
    rw [integral_neg, h0, neg_zero]
  linarith only [hval, hconst_le, hset_le, hneg_zero]

/-- Operator-norm transfer of `cauchyRes R 0 r z` onto the half-disc `|z| ≤ r / 2`. -/
private lemma cauchyRes_opNorm_le_of_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℂ → E →L[ℂ] E} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (r / 2)) (hR : ∀ w ∈ sphere (0 : ℂ) r, ‖R w‖ ≤ B) :
    ‖cauchyRes R 0 r z‖ ≤ 2 * B :=
  BurnRows.cauchy_halfDisc_norm_le hr hB (mem_closedBall_zero_iff.mp hz) hR

/-- Rank-1 identification `rieszP R c r g = ψ g • φ` from `finrank = 1` and a dual pair `(φ, ψ)`
for an eigenvalue `lam ∈ ball c r`. -/
private lemma rieszP_rank_one_of_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {R : ℂ → E →L[ℂ] E} {c : ℂ} {r lam : ℝ} {φ : D} {ψ : E →L[ℂ] ℂ}
    (HR : IsResolventOn T (nonEig T) R) (hRc : ContinuousOn R (sphere c r))
    (hr : 0 < r) (hS : sphere c r ⊆ nonEig T)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    (hlam : (lam : ℂ) ∈ ball c r)
    (hφ : T φ = (lam : ℂ) • (φ : E))
    (hψ : ∀ w : D, ψ (T w) = (lam : ℂ) * ψ (w : E))
    (hψφ : ψ (φ : E) = 1) :
    ∀ g : E, rieszP R c r g = ψ g • (φ : E) := by
  have hne : ∀ z ∈ sphere c r, z - (lam : ℂ) ≠ 0 := fun z hz h0 => by
    rw [sub_eq_zero] at h0; subst h0
    rw [mem_sphere] at hz; rw [mem_ball] at hlam; linarith only [hz, hlam]
  have hfix : rieszP R c r (φ : E) = (φ : E) := by
    have hpt : EqOn (fun z => R z (φ : E)) (fun z => (z - (lam : ℂ))⁻¹ • (φ : E)) (sphere c r) :=
      fun z hz => (eq_inv_smul_iff₀ (hne z hz)).mpr (HR.apply_eigen (hS hz) φ hφ)
    have hev : (∮ z in C(c, r), R z) (φ : E) = ∮ z in C(c, r), R z (φ : E) :=
      (clm_circleIntegral (ContinuousLinearMap.apply ℂ E (φ : E)) (hRc.circleIntegrable hr.le)).symm
    unfold rieszP cInt; simp only [smul_apply, one_smul]
    rw [hev, circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_smul_const,
      circleIntegral_sub_inv_in (mem_ball.mp hlam), smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  have hrow : ∀ g : E, ψ (rieszP R c r g) = ψ g := fun g => by
    have hpt : EqOn (fun z => ψ (R z g)) (fun z => (z - (lam : ℂ))⁻¹ • ψ g) (sphere c r) := fun z hz => by
      have h1 := congrArg ψ (HR.right z (hS hz) g)
      rw [map_sub, map_smul, smul_eq_mul, hψ ⟨R z g, HR.mem z (hS hz) g⟩] at h1
      have h2 : (z - (lam : ℂ)) * ψ (R z g) = ψ g := by linear_combination h1
      simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hne z hz), one_mul] using
        congrArg ((z - (lam : ℂ))⁻¹ * ·) h2
    have hint_g : CircleIntegrable (fun z => R z g) c r :=
      ((ContinuousLinearMap.apply ℂ E g).continuous.comp_continuousOn hRc).circleIntegrable hr.le
    have hev : (∮ z in C(c, r), R z) g = ∮ z in C(c, r), R z g :=
      (clm_circleIntegral (ContinuousLinearMap.apply ℂ E g) (hRc.circleIntegrable hr.le)).symm
    unfold rieszP cInt; simp only [smul_apply, one_smul]
    rw [map_smul, hev, ← clm_circleIntegral ψ hint_g, circleIntegral.integral_congr hr.le hpt,
      circleIntegral.integral_smul_const, circleIntegral_sub_inv_in (mem_ball.mp hlam),
      smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  have hφ_ne : (φ : E) ≠ 0 := fun h0 => by rw [h0, map_zero] at hψφ; exact zero_ne_one hψφ
  have hsub : Submodule.span ℂ {(φ : E)} ≤ LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) :=
    Submodule.span_le.mpr (by rintro _ rfl; exact ⟨(φ : E), hfix⟩)
  have hfin : FiniteDimensional ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) :=
    Module.finite_of_finrank_pos (by rw [hrank]; norm_num)
  have heq : Submodule.span ℂ {(φ : E)} = LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) :=
    Submodule.eq_of_le_of_finrank_eq hsub (by rw [finrank_span_singleton hφ_ne, hrank])
  intro g
  have hmem : rieszP R c r g ∈ Submodule.span ℂ {(φ : E)} := by rw [heq]; exact ⟨g, rfl⟩
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
  have hα_eq : α = ψ g := by
    have h1 := congrArg ψ hα
    rw [map_smul, hψφ, smul_eq_mul, mul_one, hrow g] at h1
    exact h1
  rw [← hα, hα_eq]

end CanonPin

/-! ### Section 2: Abstract four-block contour projection derivative (`centralgraphv4:projections`) -/

section ProjDerivBlocks

set_option maxHeartbeats 800000 in
/-- Abstract 4-block Cauchy-integral evaluation and norm bound for a contour-differentiated
rank-one central Riesz projection (`centralgraphv4:projections`).
With `Pi_d g = (2πi)⁻¹ • ∮_{C(c_i, r_i)} R₀(z) (Ld (R₀d(z) g)) dz` and
`Pi_d * Pi_i + Pi_i * Pi_d = Pi_d`, evaluates all four blocks
`Q_c Pi_d Pi_i`, `Pi_j Pi_d Pi_i`, `Pi_i Pi_d Q_c`, `Pi_i Pi_d Pi_j` via Cauchy's integral formula,
and proves `‖Pi_d‖ ≤ B₁ + B₂ + B₃ + B₄`. -/
lemma proj_deriv_four_blocks_at {a ν r_0 r_i : ℝ} {c_i z₀ : ℂ} {lam_i lam_j : ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hr_0 : 0 < r_0) (hr_i : 0 < r_i)
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR₀ : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R₀)
    (hU₀ : IsOpen (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    (hz₀ : z₀ ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))))
    (hS0 : sphere (0 : ℂ) r_0 ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))))
    (hSi : sphere c_i r_i ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))))
    (hball_sub : closedBall c_i r_i ⊆ ball (0 : ℂ) r_0)
    (hli_in : (lam_i : ℂ) ∈ ball c_i r_i)
    (hlj_out : (lam_j : ℂ) ∉ closedBall c_i r_i)
    {φ_i φ_j : (ouDomain ha).prod (ouDomain ha)}
    {ψ_i ψ_j : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {Pi_i Pi_j : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (hPic_split : rieszP R₀ 0 r_0 = Pi_i + Pi_j)
    (hPii_rank1 : ∀ g, Pi_i g = ψ_i g • (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hPij_rank1 : ∀ g, Pi_j g = ψ_j g • (φ_j : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφi_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φ_i =
      (lam_i : ℂ) • (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφj_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φ_j =
      (lam_j : ℂ) • (φ_j : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψi_eig : ∀ w : (ouDomain ha).prod (ouDomain ha),
      ψ_i (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) w) =
      (lam_i : ℂ) * ψ_i (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψj_eig : ∀ w : (ouDomain ha).prod (ouDomain ha),
      ψ_j (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) w) =
      (lam_j : ℂ) * ψ_j (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψi_φi : ψ_i (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    {Ld : Wave2.dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {ψi_Ld : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (hψi_Ld : ∀ w : Wave2.dom0Submodule ha, ψ_i (Ld w) = ψi_Ld (Wave2.dom0Incl ha w))
    {Pi_d : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (hPi_idem_d : Pi_d * Pi_i + Pi_i * Pi_d = Pi_d)
    (hPi_d_int : ∀ g, Pi_d g = (2 * π * I : ℂ)⁻¹ •
      ∮ z in C(c_i, r_i), R₀ z (Ld ((Wave2.dom0Lift ha (R₀ z₀) (HR₀.mem z₀ hz₀)).comp
        (1 + (z₀ - z) • R₀ z) g))) :
    let E := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
    let Q_c : E →L[ℂ] E := 1 - rieszP R₀ 0 r_0
    let R_c : ℂ → E →L[ℂ] E := cauchyRes R₀ 0 r_0
    (∀ g, Q_c (Pi_d (Pi_i g)) = ψ_i g • R_c (lam_i : ℂ) (Ld (Wave2.dom0OfDom ha φ_i))) ∧
    (∀ g, Pi_j (Pi_d (Pi_i g)) =
      (((lam_i : ℂ) - (lam_j : ℂ))⁻¹ * ψ_j (Ld (Wave2.dom0OfDom ha φ_i)) * ψ_i g) • (φ_j : E)) ∧
    (∀ g, Pi_i (Pi_d (Q_c g)) = ψi_Ld (R_c (lam_i : ℂ) g) • (φ_i : E)) ∧
    (∀ g, Pi_i (Pi_d (Pi_j g)) =
      (((lam_i : ℂ) - (lam_j : ℂ))⁻¹ * ψ_i (Ld (Wave2.dom0OfDom ha φ_j)) * ψ_j g) • (φ_i : E)) ∧
    ∀ {B₁ B₂ B₃ B₄ : ℝ},
      0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ B₃ → 0 ≤ B₄ →
      ‖ψ_i‖ * ‖R_c (lam_i : ℂ) (Ld (Wave2.dom0OfDom ha φ_i))‖ ≤ B₁ →
      ‖((lam_i : ℂ) - (lam_j : ℂ))⁻¹‖ * ‖ψ_j (Ld (Wave2.dom0OfDom ha φ_i))‖ * ‖ψ_i‖ * ‖(φ_j : E)‖ ≤ B₂ →
      ‖ψi_Ld‖ * ‖R_c (lam_i : ℂ)‖ * ‖(φ_i : E)‖ ≤ B₃ →
      ‖((lam_i : ℂ) - (lam_j : ℂ))⁻¹‖ * ‖ψ_i (Ld (Wave2.dom0OfDom ha φ_j))‖ * ‖ψ_j‖ * ‖(φ_i : E)‖ ≤ B₄ →
      ‖Pi_d‖ ≤ B₁ + B₂ + B₃ + B₄ := by
  intro E Q_c R_c
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let L₀ := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  let R₀_dom := Wave2.dom0Lift ha (R₀ z₀) (HR₀.mem z₀ hz₀)
  let R₀d : ℂ → E →L[ℂ] Wave2.dom0Submodule ha := fun z => R₀_dom.comp (1 + (z₀ - z) • R₀ z)
  have hR₀c0 : ContinuousOn R₀ (sphere (0 : ℂ) r_0) := hR₀d.continuousOn.mono hS0
  have hR₀ci : ContinuousOn R₀ (sphere c_i r_i) := hR₀d.continuousOn.mono hSi
  have hR₀d_incl : ∀ z ∈ nonEig L₀, ∀ g : E, Wave2.dom0Incl ha (R₀d z g) = R₀ z g := fun z hz g => by
    have h1 := congrArg (fun T : E →L[ℂ] E => T g) (Wave2.dom0Incl_comp_dom0Lift ha (R₀ z₀) (HR₀.mem z₀ hz₀))
    change Wave2.dom0Incl ha (R₀_dom ((1 + (z₀ - z) • R₀ z) g)) = R₀ z g
    have h2 : Wave2.dom0Incl ha (R₀_dom ((1 + (z₀ - z) • R₀ z) g)) = R₀ z₀ ((1 + (z₀ - z) • R₀ z) g) :=
      congrArg (fun T : E →L[ℂ] E => T ((1 + (z₀ - z) • R₀ z) g))
        (Wave2.dom0Incl_comp_dom0Lift ha (R₀ z₀) (HR₀.mem z₀ hz₀))
    rw [h2]
    have hfac := congrArg (fun T : E →L[ℂ] E => T g) (HR₀.factor hz₀ hz)
    simpa only [add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp, map_add, map_smul] using hfac.symm
  have hR₀d_cont : ContinuousOn (fun z => Ld.comp (R₀d z)) (sphere c_i r_i) := by
    have hc1 : ContinuousOn (fun z : ℂ => (1 : E →L[ℂ] E) + (z₀ - z) • R₀ z) (sphere c_i r_i) :=
      continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hR₀ci)
    exact (ContinuousLinearMap.compL ℂ E (Wave2.dom0Submodule ha) E Ld).continuous.comp_continuousOn
      ((ContinuousLinearMap.compL ℂ E E (Wave2.dom0Submodule ha) R₀_dom).continuous.comp_continuousOn hc1)
  have hInt_cont : ∀ g : E, CircleIntegrable (fun z => R₀ z (Ld (R₀d z g))) c_i r_i := fun g => by
    have h1 : ContinuousOn (fun z => (R₀ z).comp (Ld.comp (R₀d z))) (sphere c_i r_i) :=
      hR₀ci.mul hR₀d_cont
    exact ((ContinuousLinearMap.apply ℂ E g).continuous.comp_continuousOn h1).circleIntegrable hr_i.le
  -- `Q_c * R₀ z = R_c z` and `R₀ z * Q_c = R_c z` for `z ∈ ball 0 r_0 ∩ nonEig L₀`
  have hPic_comm : ∀ z ∈ nonEig L₀, rieszP R₀ 0 r_0 * R₀ z = R₀ z * rieszP R₀ 0 r_0 :=
    (riesz_package HR₀ hU₀ hR₀d hcpt₀ hr_0 hS0).2.2.1
  have hRc_comm : ∀ z ∈ ball (0 : ℂ) r_0, z ∈ nonEig L₀ → Q_c * R₀ z = R_c z ∧ R₀ z * Q_c = R_c z := by
    intro z hzB hzU
    have h1 : R₀ z * Q_c = R_c z := by
      simp only [Q_c, mul_sub, mul_one]
      exact resolvent_sub_rieszP HR₀ hr_0 hS0 hR₀c0 (mem_ball.mp hzB) hzU
    have h2 : Q_c * R₀ z = R₀ z * Q_c := by
      simp only [Q_c, sub_mul, mul_sub, one_mul, mul_one, hPic_comm z hzU]
    exact ⟨h2.trans h1, h1⟩
  -- Action of `R₀d z` on eigenvectors `φ_i, φ_j`, and action of `ψ_i, ψ_j` on `R₀ z`
  have hR₀d_eig : ∀ {lam : ℝ} {φ : (ouDomain ha).prod (ouDomain ha)},
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ = (lam : ℂ) • (φ : E) →
      ∀ z ∈ nonEig L₀, z ≠ (lam : ℂ) → R₀d z (φ : E) = (z - (lam : ℂ))⁻¹ • Wave2.dom0OfDom ha φ := by
    intro lam φ hφ z hz hne
    apply Wave2.dom0Incl_injective ha
    rw [hR₀d_incl z hz (φ : E), map_smul, Wave2.dom0Incl_dom0OfDom]
    have h1 := HR₀.apply_eigen hz φ hφ
    have hsub : z - (lam : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    exact (eq_inv_smul_iff₀ hsub).mpr h1
  have hψ_R₀ : ∀ {lam : ℝ} {ψ : E →L[ℂ] ℂ},
      (∀ w : (ouDomain ha).prod (ouDomain ha),
        ψ (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w) = (lam : ℂ) * ψ (w : E)) →
      ∀ z ∈ nonEig L₀, z ≠ (lam : ℂ) → ∀ h : E, ψ (R₀ z h) = (z - (lam : ℂ))⁻¹ * ψ h := by
    intro lam ψ hψ z hz hne h
    have h1 := congrArg ψ (HR₀.right z hz h)
    rw [map_sub, map_smul, smul_eq_mul] at h1
    change z * ψ (R₀ z h) - ψ (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) ⟨R₀ z h, HR₀.mem z hz h⟩) = ψ h at h1
    rw [hψ ⟨R₀ z h, HR₀.mem z hz h⟩] at h1
    have h2 : (z - (lam : ℂ)) * ψ (R₀ z h) = ψ h := by linear_combination h1
    have hsub : z - (lam : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    calc ψ (R₀ z h) = (z - (lam : ℂ))⁻¹ * ((z - (lam : ℂ)) * ψ (R₀ z h)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsub, one_mul]
      _ = (z - (lam : ℂ))⁻¹ * ψ h := by rw [h2]
  -- Non-vanishing of `z - lam_i` on `sphere c_i r_i` and `z - lam_j` on `closedBall c_i r_i`
  have hzi_ne : ∀ z ∈ sphere c_i r_i, z ≠ (lam_i : ℂ) := fun z hz h => by
    subst h; rw [mem_sphere] at hz; rw [mem_ball] at hli_in; linarith only [hz, hli_in]
  have hzj_ne : ∀ z ∈ closedBall c_i r_i, z ≠ (lam_j : ℂ) := fun z hz h => by
    subst h; exact hlj_out hz
  have hRc_diff : DifferentiableOn ℂ R_c (ball (0 : ℂ) r_0) := fun z hz => by
    have hns : z ∉ sphere (0 : ℂ) r_0 := fun h => by
      rw [mem_sphere_zero_iff_norm] at h; rw [mem_ball_zero_iff] at hz; linarith only [h, hz]
    exact (differentiableAt_cauchyRes hr_0.le hR₀c0 hns).differentiableWithinAt
  -- Block 1: `Q_c (Pi_d (Pi_i g)) = ψ_i g • R_c (lam_i : ℂ) (Ld (dom0OfDom φ_i))`
  have hB1 : ∀ g : E, Q_c (Pi_d (Pi_i g)) = ψ_i g • R_c (lam_i : ℂ) (Ld (Wave2.dom0OfDom ha φ_i)) := by
    intro g
    rw [hPi_d_int (Pi_i g), map_smul, ← clm_circleIntegral Q_c (hInt_cont (Pi_i g))]
    have hpt : EqOn (fun z => Q_c (R₀ z (Ld (R₀d z (Pi_i g)))))
        (fun z => (z - (lam_i : ℂ))⁻¹ • (ψ_i g • R_c z (Ld (Wave2.dom0OfDom ha φ_i)))) (sphere c_i r_i) := by
      intro z hz
      have hzU : z ∈ nonEig L₀ := hSi hz
      have hzB : z ∈ ball (0 : ℂ) r_0 := hball_sub (sphere_subset_closedBall hz)
      have hQR : Q_c (R₀ z (Ld (R₀d z (Pi_i g)))) = R_c z (Ld (R₀d z (Pi_i g))) :=
        congrArg (fun T : E →L[ℂ] E => T (Ld (R₀d z (Pi_i g)))) (hRc_comm z hzB hzU).1
      dsimp only
      rw [hQR, hPii_rank1 g, map_smul, hR₀d_eig hφi_eig z hzU (hzi_ne z hz),
        map_smul, map_smul, map_smul, map_smul, smul_comm]
    rw [circleIntegral.integral_congr hr_i.le hpt]
    let f₁ : ℂ → E := fun z => ψ_i g • R_c z (Ld (Wave2.dom0OfDom ha φ_i))
    have hf₁_d : DifferentiableOn ℂ f₁ (ball (0 : ℂ) r_0) :=
      ((ContinuousLinearMap.apply ℂ E (Ld (Wave2.dom0OfDom ha φ_i))).differentiable.comp_differentiableOn
        hRc_diff).const_smul (ψ_i g)
    have hci := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := c_i) (R := r_i)
      (w := (lam_i : ℂ)) (f := f₁) countable_empty hli_in
      (hf₁_d.continuousOn.mono hball_sub)
      fun z hz => hf₁_d.differentiableAt (isOpen_ball.mem_nhds (hball_sub (ball_subset_closedBall hz.1)))
    rw [hci, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  -- Block 2: `Pi_j (Pi_d (Pi_i g)) = ((lam_i - lam_j)⁻¹ * ψ_j (Ld φ_i) * ψ_i g) • φ_j`
  have hB2 : ∀ g : E, Pi_j (Pi_d (Pi_i g)) =
      (((lam_i : ℂ) - (lam_j : ℂ))⁻¹ * ψ_j (Ld (Wave2.dom0OfDom ha φ_i)) * ψ_i g) • (φ_j : E) := by
    intro g
    rw [hPi_d_int (Pi_i g), map_smul, ← clm_circleIntegral Pi_j (hInt_cont (Pi_i g))]
    have hpt : EqOn (fun z => Pi_j (R₀ z (Ld (R₀d z (Pi_i g)))))
        (fun z => (z - (lam_i : ℂ))⁻¹ •
          (((z - (lam_j : ℂ))⁻¹ * ψ_j (Ld (Wave2.dom0OfDom ha φ_i)) * ψ_i g) • (φ_j : E)))
        (sphere c_i r_i) := by
      intro z hz
      have hzU : z ∈ nonEig L₀ := hSi hz
      dsimp only
      rw [hPij_rank1, hψ_R₀ hψj_eig z hzU (hzj_ne z (sphere_subset_closedBall hz)),
        hPii_rank1 g, map_smul, hR₀d_eig hφi_eig z hzU (hzi_ne z hz),
        map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_smul]
      congr 1; ring
    rw [circleIntegral.integral_congr hr_i.le hpt]
    let f₂ : ℂ → E := fun z =>
      ((z - (lam_j : ℂ))⁻¹ * ψ_j (Ld (Wave2.dom0OfDom ha φ_i)) * ψ_i g) • (φ_j : E)
    have hf₂_c : ContinuousOn f₂ (closedBall c_i r_i) :=
      ((((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.mpr (hzj_ne z hz)).mul
        continuousOn_const).mul continuousOn_const).smul continuousOn_const
    have hf₂_d : ∀ z ∈ ball c_i r_i \ (∅ : Set ℂ), DifferentiableAt ℂ f₂ z := fun z hz => by
      have hsc : DifferentiableAt ℂ (fun w : ℂ => (w - (lam_j : ℂ))⁻¹ * ψ_j (Ld (Wave2.dom0OfDom ha φ_i)) * ψ_i g) z :=
        (((differentiableAt_id.sub (differentiableAt_const (lam_j : ℂ))).inv
          (sub_ne_zero.mpr (hzj_ne z (ball_subset_closedBall hz.1)))).mul_const _).mul_const _
      exact hsc.smul_const (φ_j : E)
    have hci := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := c_i) (R := r_i)
      (w := (lam_i : ℂ)) (f := f₂) countable_empty hli_in hf₂_c hf₂_d
    rw [hci, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  -- Block 3: `Pi_i (Pi_d (Q_c g)) = ψi_Ld (R_c (lam_i : ℂ) g) • φ_i`
  have hB3 : ∀ g : E, Pi_i (Pi_d (Q_c g)) = ψi_Ld (R_c (lam_i : ℂ) g) • (φ_i : E) := by
    intro g
    rw [hPi_d_int (Q_c g), map_smul, ← clm_circleIntegral Pi_i (hInt_cont (Q_c g))]
    have hpt : EqOn (fun z => Pi_i (R₀ z (Ld (R₀d z (Q_c g)))))
        (fun z => (z - (lam_i : ℂ))⁻¹ • (ψi_Ld (R_c z g) • (φ_i : E))) (sphere c_i r_i) := by
      intro z hz
      have hzU : z ∈ nonEig L₀ := hSi hz
      have hzB : z ∈ ball (0 : ℂ) r_0 := hball_sub (sphere_subset_closedBall hz)
      have hRQ : Wave2.dom0Incl ha (R₀d z (Q_c g)) = R_c z g := by
        rw [hR₀d_incl z hzU (Q_c g)]
        exact congrArg (fun T : E →L[ℂ] E => T g) (hRc_comm z hzB hzU).2
      dsimp only
      rw [hPii_rank1, hψ_R₀ hψi_eig z hzU (hzi_ne z hz), hψi_Ld (R₀d z (Q_c g)), hRQ, smul_smul]
    rw [circleIntegral.integral_congr hr_i.le hpt]
    let f₃ : ℂ → E := fun z => ψi_Ld (R_c z g) • (φ_i : E)
    have hf₃_d : DifferentiableOn ℂ f₃ (ball (0 : ℂ) r_0) :=
      ((ψi_Ld.differentiable.comp_differentiableOn
        ((ContinuousLinearMap.apply ℂ E g).differentiable.comp_differentiableOn hRc_diff))).smul
        (differentiableOn_const _)
    have hci := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := c_i) (R := r_i)
      (w := (lam_i : ℂ)) (f := f₃) countable_empty hli_in
      (hf₃_d.continuousOn.mono hball_sub)
      fun z hz => hf₃_d.differentiableAt (isOpen_ball.mem_nhds (hball_sub (ball_subset_closedBall hz.1)))
    rw [hci, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  -- Block 4: `Pi_i (Pi_d (Pi_j g)) = ((lam_i - lam_j)⁻¹ * ψ_i (Ld φ_j) * ψ_j g) • φ_i`
  have hB4 : ∀ g : E, Pi_i (Pi_d (Pi_j g)) =
      (((lam_i : ℂ) - (lam_j : ℂ))⁻¹ * ψ_i (Ld (Wave2.dom0OfDom ha φ_j)) * ψ_j g) • (φ_i : E) := by
    intro g
    rw [hPi_d_int (Pi_j g), map_smul, ← clm_circleIntegral Pi_i (hInt_cont (Pi_j g))]
    have hpt : EqOn (fun z => Pi_i (R₀ z (Ld (R₀d z (Pi_j g)))))
        (fun z => (z - (lam_i : ℂ))⁻¹ •
          (((z - (lam_j : ℂ))⁻¹ * ψ_i (Ld (Wave2.dom0OfDom ha φ_j)) * ψ_j g) • (φ_i : E)))
        (sphere c_i r_i) := by
      intro z hz
      have hzU : z ∈ nonEig L₀ := hSi hz
      dsimp only
      rw [hPii_rank1, hψ_R₀ hψi_eig z hzU (hzi_ne z hz),
        hPij_rank1 g, map_smul, hR₀d_eig hφj_eig z hzU (hzj_ne z (sphere_subset_closedBall hz)),
        map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_smul]
      congr 1; ring
    rw [circleIntegral.integral_congr hr_i.le hpt]
    let f₄ : ℂ → E := fun z =>
      ((z - (lam_j : ℂ))⁻¹ * ψ_i (Ld (Wave2.dom0OfDom ha φ_j)) * ψ_j g) • (φ_i : E)
    have hf₄_c : ContinuousOn f₄ (closedBall c_i r_i) :=
      ((((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.mpr (hzj_ne z hz)).mul
        continuousOn_const).mul continuousOn_const).smul continuousOn_const
    have hf₄_d : ∀ z ∈ ball c_i r_i \ (∅ : Set ℂ), DifferentiableAt ℂ f₄ z := fun z hz => by
      have hsc : DifferentiableAt ℂ (fun w : ℂ => (w - (lam_j : ℂ))⁻¹ * ψ_i (Ld (Wave2.dom0OfDom ha φ_j)) * ψ_j g) z :=
        (((differentiableAt_id.sub (differentiableAt_const (lam_j : ℂ))).inv
          (sub_ne_zero.mpr (hzj_ne z (ball_subset_closedBall hz.1)))).mul_const _).mul_const _
      exact hsc.smul_const (φ_i : E)
    have hci := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := c_i) (R := r_i)
      (w := (lam_i : ℂ)) (f := f₄) countable_empty hli_in hf₄_c hf₄_d
    rw [hci, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  refine ⟨hB1, hB2, hB3, hB4, ?_⟩
  -- Operator-norm bound via `CentralGraph.projection_deriv_bound`
  intro B₁ B₂ B₃ B₄ hB10 hB20 hB30 hB40 hb1 hb2 hb3 hb4
  have hsum : ∀ x : E, Q_c x + Pi_i x + Pi_j x = x := fun x => by
    simp only [Q_c, sub_apply, one_apply_eq_self, hPic_split, add_apply]; abel
  have hidem : ∀ x : E, Pi_i (Pi_i x) = Pi_i x := fun x => by
    rw [hPii_rank1 x, map_smul, hPii_rank1, hψi_φi, one_smul]
  have hrel : ∀ x : E, Pi_d (Pi_i x) + Pi_i (Pi_d x) = Pi_d x := fun x =>
    congrArg (fun T : E →L[ℂ] E => T x) hPi_idem_d
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hB10, hB20, hB30, hB40]) fun x => ?_
  refine projection_deriv_bound (Pri := (Pi_i.toLinearMap).restrictScalars ℝ)
    (Prj := (Pi_j.toLinearMap).restrictScalars ℝ)
    (Prd := (Pi_d.toLinearMap).restrictScalars ℝ)
    (Q := (Q_c.toLinearMap).restrictScalars ℝ) hidem hrel hsum ?_ ?_ ?_ ?_ x
  · intro g
    change ‖Q_c (Pi_d (Pi_i g))‖ ≤ B₁ * ‖g‖
    rw [hB1 g, norm_smul]
    calc ‖ψ_i g‖ * ‖R_c (lam_i : ℂ) (Ld (Wave2.dom0OfDom ha φ_i))‖
        ≤ (‖ψ_i‖ * ‖g‖) * ‖R_c (lam_i : ℂ) (Ld (Wave2.dom0OfDom ha φ_i))‖ :=
          mul_le_mul_of_nonneg_right (ψ_i.le_opNorm g) (norm_nonneg _)
      _ = (‖ψ_i‖ * ‖R_c (lam_i : ℂ) (Ld (Wave2.dom0OfDom ha φ_i))‖) * ‖g‖ := by ring
      _ ≤ B₁ * ‖g‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg g)
  · intro g
    change ‖Pi_j (Pi_d (Pi_i g))‖ ≤ B₂ * ‖g‖
    rw [hB2 g, norm_smul, norm_mul, norm_mul]
    calc ‖((lam_i : ℂ) - (lam_j : ℂ))⁻¹‖ * ‖ψ_j (Ld (Wave2.dom0OfDom ha φ_i))‖ * ‖ψ_i g‖ * ‖(φ_j : E)‖
        ≤ ‖((lam_i : ℂ) - (lam_j : ℂ))⁻¹‖ * ‖ψ_j (Ld (Wave2.dom0OfDom ha φ_i))‖ * (‖ψ_i‖ * ‖g‖) * ‖(φ_j : E)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ψ_i.le_opNorm g)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      _ = (‖((lam_i : ℂ) - (lam_j : ℂ))⁻¹‖ * ‖ψ_j (Ld (Wave2.dom0OfDom ha φ_i))‖ * ‖ψ_i‖ * ‖(φ_j : E)‖) * ‖g‖ := by ring
      _ ≤ B₂ * ‖g‖ := mul_le_mul_of_nonneg_right hb2 (norm_nonneg g)
  · intro g
    change ‖Pi_i (Pi_d (Q_c g))‖ ≤ B₃ * ‖g‖
    rw [hB3 g, norm_smul]
    calc ‖ψi_Ld (R_c (lam_i : ℂ) g)‖ * ‖(φ_i : E)‖
        ≤ (‖ψi_Ld‖ * ‖R_c (lam_i : ℂ) g‖) * ‖(φ_i : E)‖ :=
          mul_le_mul_of_nonneg_right (ψi_Ld.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖ψi_Ld‖ * (‖R_c (lam_i : ℂ)‖ * ‖g‖)) * ‖(φ_i : E)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((R_c (lam_i : ℂ)).le_opNorm g)
            (norm_nonneg _)) (norm_nonneg _)
      _ = (‖ψi_Ld‖ * ‖R_c (lam_i : ℂ)‖ * ‖(φ_i : E)‖) * ‖g‖ := by ring
      _ ≤ B₃ * ‖g‖ := mul_le_mul_of_nonneg_right hb3 (norm_nonneg g)
  · intro g
    change ‖Pi_i (Pi_d (Pi_j g))‖ ≤ B₄ * ‖g‖
    rw [hB4 g, norm_smul, norm_mul, norm_mul]
    calc ‖((lam_i : ℂ) - (lam_j : ℂ))⁻¹‖ * ‖ψ_i (Ld (Wave2.dom0OfDom ha φ_j))‖ * ‖ψ_j g‖ * ‖(φ_i : E)‖
        ≤ ‖((lam_i : ℂ) - (lam_j : ℂ))⁻¹‖ * ‖ψ_i (Ld (Wave2.dom0OfDom ha φ_j))‖ * (‖ψ_j‖ * ‖g‖) * ‖(φ_i : E)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ψ_j.le_opNorm g)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      _ = (‖((lam_i : ℂ) - (lam_j : ℂ))⁻¹‖ * ‖ψ_i (Ld (Wave2.dom0OfDom ha φ_j))‖ * ‖ψ_j‖ * ‖(φ_i : E)‖) * ‖g‖ := by ring
      _ ≤ B₄ * ‖g‖ := mul_le_mul_of_nonneg_right hb4 (norm_nonneg g)

/-- Helper: connects `Pi_dom t = R₀_dom.comp (leftPertInt (1 + (z₀ - ·) R₀) R₀ (K t) z₀ c r)` to
`rieszP (pertRes R₀ (K t) z₀) c r`, its derivative `(2πi)⁻¹ • ∮ R₀(z) (Ld (R₀d(z) g)) dz`,
and idempotent differentiation `Pi_dot * Π + Π * Pi_dot = Pi_dot`. -/
lemma leftPert_contour_deriv_and_idem {a ν β₀ r : ℝ} {c z₀ : ℂ}
    (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hr : 0 < r)
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR₀ : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R₀)
    (hU₀ : IsOpen (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    (hz₀ : z₀ ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))))
    (hS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))))
    {Tβ : ℝ → ((ouDomain ha).prod (ouDomain ha) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    {K : ℝ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {Kd : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {Ld : Wave2.dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (hK_eq : ∀ t g, K t g = Tβ t ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ -
      coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
        ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩)
    (hK0 : K β₀ = 0)
    (hKd : HasDerivAt K Kd β₀)
    (hKd_eq : ∀ g, Kd g = Ld (Wave2.dom0Lift ha (R₀ z₀) (HR₀.mem z₀ hz₀) g)) :
    let E := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
    let R₀_dom := Wave2.dom0Lift ha (R₀ z₀) (HR₀.mem z₀ hz₀)
    let Pi_dom : ℝ → E →L[ℂ] Wave2.dom0Submodule ha :=
      fun t => R₀_dom.comp (Wave2.leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K t) z₀ c r)
    let Pi : ℝ → E →L[ℂ] E := fun t => (Wave2.dom0Incl ha).comp (Pi_dom t)
    let Pi_deriv : E →L[ℂ] E := (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), R₀ z * relComp R₀ Kd z₀ z
    (∀ᶠ t in 𝓝 β₀, Pi t = rieszP (pertRes R₀ (K t) z₀) c r ∧ Pi t * Pi t = Pi t) ∧
    Pi β₀ = rieszP R₀ c r ∧
    HasDerivAt Pi Pi_deriv β₀ ∧
    (β₀ • Pi_deriv) * rieszP R₀ c r + rieszP R₀ c r * (β₀ • Pi_deriv) = β₀ • Pi_deriv ∧
    ∀ g : E, (β₀ • Pi_deriv) g = (2 * π * I : ℂ)⁻¹ •
      ∮ z in C(c, r), R₀ z ((β₀ • Ld) (R₀_dom.comp (1 + (z₀ - z) • R₀ z) g)) := by
  intro E R₀_dom Pi_dom Pi Pi_deriv
  have hR₀c : ContinuousOn R₀ (sphere c r) := hR₀d.continuousOn.mono hS
  have hGc : ContinuousOn (fun z : ℂ => (1 : E →L[ℂ] E) + (z₀ - z) • R₀ z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hR₀c)
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  have hN1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKc : Tendsto K (𝓝 β₀) (𝓝 0) := by
    have := hKd.continuousAt.tendsto; rwa [hK0] at this
  have hsmall : ∀ᶠ t in 𝓝 β₀, ∀ z ∈ sphere c r, IsUnit (1 - relComp R₀ (K t) z₀ z) := by
    have hev : ∀ᶠ t in 𝓝 β₀, ‖K t‖ < 1 / max N 1 := by
      have h := hKc.norm; rw [norm_zero] at h
      exact h.eventually (gt_mem_nhds (one_div_pos.mpr hN1))
    filter_upwards [hev] with t ht z hz
    refine isUnit_one_sub_of_norm_lt_one ?_
    calc ‖relComp R₀ (K t) z₀ z‖ ≤ ‖K t‖ * ‖1 + (z₀ - z) • R₀ z‖ := norm_mul_le _ _
      _ ≤ ‖K t‖ * max N 1 :=
          mul_le_mul_of_nonneg_left ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _)
      _ < 1 / max N 1 * max N 1 := mul_lt_mul_of_pos_right ht hN1
      _ = 1 := div_mul_cancel₀ _ hN1.ne'
  have hPi_eq : ∀ t, (∀ z ∈ sphere c r, IsUnit (1 - relComp R₀ (K t) z₀ z)) →
      Pi t = rieszP (pertRes R₀ (K t) z₀) c r := fun t hu => by
    have hcomp : Pi t = R₀ z₀ * Wave2.leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K t) z₀ c r := by
      apply ContinuousLinearMap.ext; intro g
      have h1 := congrArg (fun T : E →L[ℂ] E => T (Wave2.leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K t) z₀ c r g))
        (Wave2.dom0Incl_comp_dom0Lift ha (R₀ z₀) (HR₀.mem z₀ hz₀))
      simpa only [Pi, Pi_dom, ContinuousLinearMap.comp_apply, mul_apply_eq_comp] using h1
    rw [hcomp, ← Wave2.rieszP_pert_rebase HR₀ hr hz₀ hS hR₀c hu]
  have hev_eq_idem : ∀ᶠ t in 𝓝 β₀, Pi t = rieszP (pertRes R₀ (K t) z₀) c r ∧ Pi t * Pi t = Pi t := by
    filter_upwards [hsmall] with t ht
    have heq := hPi_eq t ht
    have hsub : sphere c r ⊆ {z | z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
        IsUnit (1 - relComp R₀ (K t) z₀ z)} := fun z hz => ⟨hS hz, ht z hz⟩
    obtain ⟨hVo, hVd, hVc⟩ := pert_open_diff hU₀ hR₀d hcpt₀ z₀ (K t)
    have hidem := (riesz_package (pert_isResolventOn HR₀ hz₀ (hK_eq t)) hVo hVd hVc hr hsub).1
    exact ⟨heq, by rw [heq]; exact hidem⟩
  have hbase_pert : pertRes R₀ (K β₀) z₀ = R₀ := by funext z; simp [pertRes, relComp, hK0]
  have hPi_at_β₀ : Pi β₀ = rieszP R₀ c r := by
    have h := hev_eq_idem.self_of_nhds.1
    rwa [hbase_pert] at h
  have hderiv : HasDerivAt Pi Pi_deriv β₀ :=
    (rieszP_pert_hasDerivAt hr hR₀c z₀ hKd hK0).congr_of_eventuallyEq (hev_eq_idem.mono fun _ h => h.1)
  have hidem_d : Pi_deriv * rieszP R₀ c r + rieszP R₀ c r * Pi_deriv = Pi_deriv := by
    have hmul : HasDerivAt (fun t => Pi t * Pi t) (Pi_deriv * Pi β₀ + Pi β₀ * Pi_deriv) β₀ :=
      hderiv.mul hderiv
    have heq_fn : (fun t => Pi t * Pi t) =ᶠ[𝓝 β₀] Pi := hev_eq_idem.mono fun _ h => h.2
    have h1 := (hmul.congr_of_eventuallyEq heq_fn.symm).unique hderiv
    rwa [hPi_at_β₀] at h1
  have hidem_β : (β₀ • Pi_deriv) * rieszP R₀ c r + rieszP R₀ c r * (β₀ • Pi_deriv) = β₀ • Pi_deriv := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hidem_d]
  refine ⟨hev_eq_idem, hPi_at_β₀, hderiv, hidem_β, ?_⟩
  intro g
  have hci : CircleIntegrable (fun z => R₀ z * relComp R₀ Kd z₀ z) c r :=
    (hR₀c.mul (continuousOn_const.mul hGc)).circleIntegrable hr.le
  have hci_g : CircleIntegrable (fun z => (R₀ z * relComp R₀ Kd z₀ z) g) c r :=
    ((ContinuousLinearMap.apply ℂ E g).continuous.comp_continuousOn
      (hR₀c.mul (continuousOn_const.mul hGc))).circleIntegrable hr.le
  have hev_int : (∮ z in C(c, r), R₀ z * relComp R₀ Kd z₀ z) g =
      ∮ z in C(c, r), (R₀ z * relComp R₀ Kd z₀ z) g :=
    (clm_circleIntegral (ContinuousLinearMap.apply ℂ E g) hci).symm
  rw [smul_apply]
  change β₀ • (((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), R₀ z * relComp R₀ Kd z₀ z) g) = _
  have hcoe : ∀ v : E, β₀ • v = ((β₀ : ℝ) : ℂ) • v := fun v => (Complex.coe_smul β₀ v).symm
  rw [smul_apply, hev_int, hcoe, smul_comm, ← circleIntegral.integral_smul]
  congr 1
  refine circleIntegral.integral_congr hr.le fun z _ => ?_
  change ((β₀ : ℝ) : ℂ) • R₀ z (Kd ((1 + (z₀ - z) • R₀ z) g)) = _
  rw [hKd_eq, ← map_smul, Complex.coe_smul]
  rfl

/-- Helper: general off-diagonal row bound (`centralgraphv4:offrow`) and exact row formula
(`centralgraphv4:rowformula`) for any `ℂ`-linear row family `ψ` differentiable at `β₀` over `ℝ`. -/
lemma row_offdiag_and_formula_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P_op : ℝ → E →L[ℂ] E} {P_d : E →L[ℂ] E}
    {ψ : ℝ → E →L[ℂ] ℂ} {ψ_d : E →L[ℂ] ℂ}
    {φ : E} {β₀ : ℝ}
    (hPi : HasDerivAt P_op P_d β₀) (hψ : HasDerivAt ψ ψ_d β₀)
    (hPiψ : ∀ᶠ t in 𝓝 β₀, ∀ x : E, ψ t (P_op t x) = ψ t x)
    (hPi0 : ∀ x : E, P_op β₀ x = ψ β₀ x • φ) :
    (∀ x : E, (β₀ • ψ_d) (x - P_op β₀ x) = ψ β₀ ((β₀ • P_d) x)) ∧
    ‖(β₀ • ψ_d).comp (1 - P_op β₀)‖ ≤ ‖ψ β₀‖ * ‖β₀ • P_d‖ ∧
    ∀ {φ_t : ℝ → E} {φ_d : E},
      HasDerivAt φ_t φ_d β₀ →
      (∀ᶠ t in 𝓝 β₀, ψ t (φ_t t) = 1) →
      φ_t β₀ = φ →
      ∀ x : E, (β₀ • ψ_d) x = ψ β₀ ((β₀ • P_d) x) - ψ β₀ (β₀ • φ_d) * ψ β₀ x := by
  have hoff : ∀ x : E, ψ_d (x - P_op β₀ x) = ψ β₀ (P_d x) := fun x => by
    have h1 : HasDerivAt (fun t => ψ t (P_op t x)) (ψ_d (P_op β₀ x) + ψ β₀ (P_d x)) β₀ := by
      have hp_x : HasDerivAt (fun t => P_op t x) (P_d x) β₀ := by
        simpa only [map_zero, add_zero] using Wave2.hasDerivAt_clm_apply_clm hPi (hasDerivAt_const β₀ x)
      exact Wave2.hasDerivAt_clm_apply_clm hψ hp_x
    have h2 : HasDerivAt (fun t => ψ t x) (ψ_d x) β₀ := by
      simpa only [map_zero, add_zero] using Wave2.hasDerivAt_clm_apply_clm hψ (hasDerivAt_const β₀ x)
    have hev : (fun t => ψ t (P_op t x)) =ᶠ[𝓝 β₀] fun t => ψ t x := hPiψ.mono fun t ht => ht x
    have huniq := (h1.congr_of_eventuallyEq hev.symm).unique h2
    rw [map_sub]
    linear_combination -huniq
  have hoffβ : ∀ x : E, (β₀ • ψ_d) (x - P_op β₀ x) = ψ β₀ ((β₀ • P_d) x) := fun x => by
    rw [smul_apply, smul_apply, (ψ β₀).map_smul_of_tower, hoff x]
  have hnorm : ‖(β₀ • ψ_d).comp (1 - P_op β₀)‖ ≤ ‖ψ β₀‖ * ‖β₀ • P_d‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
    change ‖(β₀ • ψ_d) (x - P_op β₀ x)‖ ≤ _
    rw [hoffβ x]
    calc ‖ψ β₀ ((β₀ • P_d) x)‖ ≤ ‖ψ β₀‖ * ‖(β₀ • P_d) x‖ := (ψ β₀).le_opNorm _
      _ ≤ ‖ψ β₀‖ * (‖β₀ • P_d‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((β₀ • P_d).le_opNorm x) (norm_nonneg _)
      _ = ‖ψ β₀‖ * ‖β₀ • P_d‖ * ‖x‖ := by ring
  refine ⟨hoffβ, hnorm, ?_⟩
  intro φ_t φ_d hφ_d hpair hφ0 x
  have h1 : HasDerivAt (fun t => ψ t (φ_t t)) (ψ_d (φ_t β₀) + ψ β₀ φ_d) β₀ :=
    Wave2.hasDerivAt_clm_apply_clm hψ hφ_d
  have h2 : HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 β₀ := hasDerivAt_const β₀ 1
  have huniq := (h1.congr_of_eventuallyEq (hpair.mono fun _ h => h.symm)).unique h2
  rw [hφ0] at huniq
  have hγ : (β₀ • ψ_d) φ = -ψ β₀ (β₀ • φ_d) := by
    rw [smul_apply, (ψ β₀).map_smul_of_tower, ← Complex.coe_smul, ← Complex.coe_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (β₀ : ℂ) * huniq
  have hx := hoffβ x
  rw [hPi0 x, map_sub, map_smul, smul_eq_mul, hγ] at hx
  linear_combination hx

/-- Helper: structured right action `β • physOpDomDeriv β (dom0OfDom φ) = g + R10.burnSource ν Pr Bφ`
with `‖g‖ + ‖Bφ‖ ≤ 3 * M_dil + 9 * M_φ + M_B`. -/
lemma struct_right_action_at {K K' : ℝ → ℝ → ℝ} {a ν β₁ β μ M_dil M_φ M_B : ℝ}
    (ha : 0 < a) (hν0 : 0 < ν) (hβ_lt : β₁ < β)
    (_hMdil0 : 0 ≤ M_dil) (_hMφ0 : 0 ≤ M_φ)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hf_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (ha_vel : |β * deriv (ProfileC1.refA K K' ν) β| ≤ 3)
    (hμ_vel : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 * μ)
    (_hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Pr : CoupledProfile} (hPrE_eq : ∀ x > 0, Pr.E x = ProfileC1.refE K K' ν β x)
    (φ : (ouDomain ha).prod (ouDomain ha)) (Bφ : Lp ℂ 2 (ouMeasure a))
    (hdil_bd : ‖Wave2.dom0Dil ha (Wave2.dom0OfDom ha φ)‖ ≤ M_dil)
    (hφ_bd : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_φ)
    (hBφ_ae : (Bφ : ℝ → ℂ) =ᵐ[ouMeasure a]
      Wave2.reactionDerivFactor K K' ν β
        (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
        (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2))
    (hBn : ‖Bφ‖ ≤ M_B) :
    ∃ (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (h : Lp ℂ 2 (ouMeasure a)),
      β • Wave2.physOpDomDeriv K K' ν ha β (Wave2.dom0OfDom ha φ) = g + R10.burnSource ν Pr h ∧
      ‖g‖ + ‖h‖ ≤ 3 * M_dil + 9 * M_φ + M_B := by
  let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  let CrB : H₀ := R10.burnSource ν Pr Bφ
  have hCr1 : (CrB.1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_neg (Pr.SE.op Bφ), Pr.SE.op_ae Bφ,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hn hop hpos
    change ((-(Pr.SE.op Bφ) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _
    rw [hn, Pi.neg_apply, hop]
    change -(((Real.sqrt (Pr.E x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x) = _
    rw [hPrE_eq x hpos, neg_mul]
  have hCr2 : (CrB.2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op Bφ), Pr.SE.op_ae Bφ,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hs hop hpos
    change ((((ν : ℂ)⁻¹ • Pr.SE.op Bφ) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _
    rw [hs, Pi.smul_apply, hop, smul_eq_mul]
    change (ν : ℂ)⁻¹ * (((Real.sqrt (Pr.E x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x) = _
    rw [hPrE_eq x hpos]; push_cast; rw [mul_assoc]
  have hLdot := Wave2.physOpDom_Ldot_eq ha hν0 hβ_lt hE_cd hR_cd hE_val hR_val hf_pos hW_pt
    (Wave2.dom0OfDom ha φ) hBφ_ae hCr1 hCr2
  let g : H₀ := ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-Wave2.dom0Dil ha (Wave2.dom0OfDom ha φ)) +
    ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ((Wave2.dom0Incl ha (Wave2.dom0OfDom ha φ)).1, 0)
  refine ⟨g, Bφ, hLdot, ?_⟩
  have hg1 : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-Wave2.dom0Dil ha (Wave2.dom0OfDom ha φ))‖ ≤ 3 * M_dil := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg]
    exact mul_le_mul ha_vel hdil_bd (norm_nonneg _) (by norm_num)
  have hg2 : ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ((Wave2.dom0Incl ha (Wave2.dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ 9 * M_φ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Wave2.dom0Incl_dom0OfDom]
    have h1 : ‖((φ : H₀).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ ‖(φ : H₀)‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact norm_fst_le (φ : H₀)
    have hμ9 : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 :=
      hμ_vel.trans (by linarith only [hμ1])
    exact mul_le_mul hμ9 (h1.trans hφ_bd) (norm_nonneg _) (by norm_num)
  have hg : ‖g‖ ≤ 3 * M_dil + 9 * M_φ := (norm_add_le _ _).trans (add_le_add hg1 hg2)
  linarith only [hg, hBn]

set_option maxHeartbeats 800000 in
/-- Helper: builds the core-normalized `C¹` amplitude column `φ_amp_dom` and dual row `ℓ_amp`
directly from our contour Riesz projection `Pi_amp_dom`, proves its differentiated eigen-equation
and core condition `dom0EvalU0 (β₀ • deriv φ_amp_dom β₀) = 0`, and proves uniqueness against any
other `φdot'` satisfying the same differentiated eigen-equation and core condition. -/
lemma core_norm_amp_branch_at {a ν β₀ δ r₀ lamS lamA : ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hδ : 0 < δ) (hr₀ : 0 < r₀)
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR₀ : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R₀)
    (hR₀c0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀))
    (hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))))
    {r_a : ℝ} (hra : 0 < r_a)
    (hSa : sphere (0 : ℂ) r_a ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))))
    (hR₀ca : ContinuousOn R₀ (sphere (0 : ℂ) r_a))
    (hlamA_r0 : (lamA : ℂ) ∈ ball (0 : ℂ) r₀)
    (hlamA_ra : (lamA : ℂ) ∈ ball (0 : ℂ) r_a)
    (hlam_ne : lamS ≠ lamA)
    {φS φA : (ouDomain ha).prod (ouDomain ha)}
    {ψS ψA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {Pi_amp_dom : ℝ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] Wave2.dom0Submodule ha}
    (hPa_cd : ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ))
    (hPa_idem : ∀ t ∈ ball β₀ δ, ((Wave2.dom0Incl ha).comp (Pi_amp_dom t)) *
      ((Wave2.dom0Incl ha).comp (Pi_amp_dom t)) = (Wave2.dom0Incl ha).comp (Pi_amp_dom t))
    (hPa_base : ∀ g, Wave2.dom0Incl ha (Pi_amp_dom β₀ g) =
      ψA g • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hRa_rank1 : ∀ g, rieszP R₀ 0 r_a g = ψA g • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hPic_split : ∀ g, rieszP R₀ 0 r₀ g =
      ψS g • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) +
      ψA g • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφS_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φS =
      (lamS : ℂ) • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA =
      (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA0 : ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hψA_φA : ψA (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hψA_eig : ∀ w : (ouDomain ha).prod (ouDomain ha),
      ψA (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) w) =
      (lamA : ℂ) * ψA (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    {LdφA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hPi_a_dot_φA : (β₀ • deriv (fun t => (Wave2.dom0Incl ha).comp (Pi_amp_dom t)) β₀)
        (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      cauchyRes R₀ 0 r₀ (lamA : ℂ) LdφA +
        (((lamA : ℂ) - (lamS : ℂ))⁻¹ * ψS LdφA) •
          (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) :
    let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
    let L₀ := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
    let Pi_a : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha).comp (Pi_amp_dom t)
    let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (Wave2.dom0EvalU0 ha).comp (Pi_amp_dom t)
    ∃ (δ' : ℝ) (φ_amp_dom : ℝ → Wave2.dom0Submodule ha),
      0 < δ' ∧ δ' ≤ δ ∧
      ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ') ∧
      ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ') ∧
      ℓ_amp β₀ = ψA ∧
      φ_amp_dom β₀ = Wave2.dom0OfDom ha φA ∧
      (∀ t ∈ ball β₀ δ', (∀ g, ℓ_amp t (Pi_a t g) = ℓ_amp t g) ∧
        ℓ_amp t (Wave2.dom0Incl ha (φ_amp_dom t)) = 1) ∧
      Wave2.dom0EvalU0 ha (β₀ • deriv φ_amp_dom β₀) = 0 ∧
      LdφA + L₀ (Wave2.dom0ToDom ha (β₀ • deriv φ_amp_dom β₀)) =
        ψA LdφA • (φA : H₀) + (lamA : ℂ) • Wave2.dom0Incl ha (β₀ • deriv φ_amp_dom β₀) ∧
      (∀ (φdot' : Wave2.dom0Submodule ha) (lamAdot' : ℂ),
        Wave2.dom0EvalU0 ha φdot' = 0 →
        LdφA + L₀ (Wave2.dom0ToDom ha φdot') =
          lamAdot' • (φA : H₀) + (lamA : ℂ) • Wave2.dom0Incl ha φdot' →
        β₀ • deriv φ_amp_dom β₀ = φdot') := by
  intro H₀ L₀ Pi_a ℓ_amp
  -- `ℓ_amp` is `C¹` on `ball β₀ δ`
  let compEval : (H₀ →L[ℂ] Wave2.dom0Submodule ha) →L[ℝ] (H₀ →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ H₀ (Wave2.dom0Submodule ha) ℂ (Wave2.dom0EvalU0 ha)).restrictScalars ℝ
  have hℓ_cd0 : ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ) := by
    change ContDiffOn ℝ 1 (⇑compEval ∘ Pi_amp_dom) (ball β₀ δ)
    exact compEval.contDiff.comp_contDiffOn hPa_cd
  have hPa_φA_base : Pi_amp_dom β₀ (φA : H₀) = Wave2.dom0OfDom ha φA := by
    apply Wave2.dom0Incl_injective ha
    rw [hPa_base (φA : H₀), hψA_φA, one_smul, Wave2.dom0Incl_dom0OfDom]
  have heval_φA : Wave2.dom0EvalU0 ha (Wave2.dom0OfDom ha φA) = 1 := by
    change ouRep ha (Wave2.dom0Incl ha (Wave2.dom0OfDom ha φA)).1 0 = 1
    rw [Wave2.dom0Incl_dom0OfDom]; exact hφA0
  have hℓ_base : ℓ_amp β₀ = ψA := by
    apply ContinuousLinearMap.ext; intro g
    have hdom_eq : Pi_amp_dom β₀ g = ψA g • Wave2.dom0OfDom ha φA := by
      apply Wave2.dom0Incl_injective ha
      rw [hPa_base g, map_smul, Wave2.dom0Incl_dom0OfDom]
    change Wave2.dom0EvalU0 ha (Pi_amp_dom β₀ g) = ψA g
    rw [hdom_eq, map_smul, heval_φA, smul_eq_mul, mul_one]
  -- Core-normalized column `φ_amp_dom t := (c t)⁻¹ • Pi_amp_dom t φA`
  let v_raw : ℝ → Wave2.dom0Submodule ha := fun t => Pi_amp_dom t (φA : H₀)
  let c : ℝ → ℂ := fun t => Wave2.dom0EvalU0 ha (v_raw t)
  have hv_cd : ContDiffOn ℝ 1 v_raw (ball β₀ δ) := by
    change ContDiffOn ℝ 1 (⇑((ContinuousLinearMap.apply ℂ (Wave2.dom0Submodule ha) (φA : H₀)).restrictScalars ℝ) ∘ Pi_amp_dom) (ball β₀ δ)
    exact ((ContinuousLinearMap.apply ℂ (Wave2.dom0Submodule ha) (φA : H₀)).restrictScalars ℝ).contDiff.comp_contDiffOn hPa_cd
  have hc_cd : ContDiffOn ℝ 1 c (ball β₀ δ) := by
    change ContDiffOn ℝ 1 (⇑((Wave2.dom0EvalU0 ha).restrictScalars ℝ) ∘ v_raw) (ball β₀ δ)
    exact ((Wave2.dom0EvalU0 ha).restrictScalars ℝ).contDiff.comp_contDiffOn hv_cd
  have hc_β₀ : c β₀ = 1 := by simp only [c, v_raw, hPa_φA_base, heval_φA]
  have hc_cont : ContinuousAt c β₀ := (hc_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).continuousAt
  have hc_ne_ev : ∀ᶠ t in 𝓝 β₀, c t ≠ 0 := by
    have h1 : Tendsto c (𝓝 β₀) (𝓝 (1 : ℂ)) := by rw [← hc_β₀]; exact hc_cont.tendsto
    exact h1.eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hc_ne_ev
  let δ' : ℝ := min δ δ₁
  have hδ'0 : 0 < δ' := lt_min hδ hδ₁
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hsub_δ : ball β₀ δ' ⊆ ball β₀ δ := Metric.ball_subset_ball hδ'_le
  have hc_ne : ∀ t ∈ ball β₀ δ', c t ≠ 0 := fun t ht => hball₁ t (Metric.ball_subset_ball (min_le_right _ _) ht)
  let φ_amp_dom : ℝ → Wave2.dom0Submodule ha := fun t => (c t)⁻¹ • v_raw t
  have hφ_cd : ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ') :=
    ((hc_cd.mono hsub_δ).inv hc_ne).smul (hv_cd.mono hsub_δ)
  have hφ_base : φ_amp_dom β₀ = Wave2.dom0OfDom ha φA := by
    simp only [φ_amp_dom, v_raw, hc_β₀, inv_one, one_smul, hPa_φA_base]
  have hprops : ∀ t ∈ ball β₀ δ', (∀ g, ℓ_amp t (Pi_a t g) = ℓ_amp t g) ∧
      ℓ_amp t (Wave2.dom0Incl ha (φ_amp_dom t)) = 1 := by
    intro t ht
    have hPa_idem_dom : ∀ g, Pi_amp_dom t (Pi_a t g) = Pi_amp_dom t g := fun g => by
      apply Wave2.dom0Incl_injective ha
      have h1 := congrArg (fun T : H₀ →L[ℂ] H₀ => T g) (hPa_idem t (hsub_δ ht))
      simpa only [Pi_a, ContinuousLinearMap.comp_apply, mul_apply_eq_comp] using h1
    refine ⟨fun g => by change Wave2.dom0EvalU0 ha (Pi_amp_dom t (Pi_a t g)) = Wave2.dom0EvalU0 ha (Pi_amp_dom t g); rw [hPa_idem_dom g], ?_⟩
    change Wave2.dom0EvalU0 ha (Pi_amp_dom t (Wave2.dom0Incl ha ((c t)⁻¹ • Pi_amp_dom t (φA : H₀)))) = 1
    rw [map_smul, map_smul, map_smul]
    change (c t)⁻¹ • Wave2.dom0EvalU0 ha (Pi_amp_dom t (Pi_a t (φA : H₀))) = 1
    rw [hPa_idem_dom (φA : H₀)]
    exact inv_mul_cancel₀ (hc_ne t ht)
  -- Differentiate `dom0EvalU0 (φ_amp_dom t) = 1` at `β₀`
  have hnhds' : ball β₀ δ' ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (mem_ball_self hδ'0)
  have hd_φ : HasDerivAt φ_amp_dom (deriv φ_amp_dom β₀) β₀ :=
    ((hφ_cd.contDiffAt hnhds').differentiableAt one_ne_zero).hasDerivAt
  have hd_v : HasDerivAt v_raw (deriv v_raw β₀) β₀ :=
    ((hv_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableAt one_ne_zero).hasDerivAt
  have hd_c : HasDerivAt c (deriv c β₀) β₀ :=
    ((hc_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableAt one_ne_zero).hasDerivAt
  have heval_dot : Wave2.dom0EvalU0 ha (β₀ • deriv φ_amp_dom β₀) = 0 := by
    have h1 : HasDerivAt (fun t => Wave2.dom0EvalU0 ha (φ_amp_dom t))
        (Wave2.dom0EvalU0 ha (deriv φ_amp_dom β₀)) β₀ :=
      ((Wave2.dom0EvalU0 ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ hd_φ
    have hev1 : (fun t => Wave2.dom0EvalU0 ha (φ_amp_dom t)) =ᶠ[𝓝 β₀] fun _ => (1 : ℂ) := by
      filter_upwards [hnhds'] with t ht
      change Wave2.dom0EvalU0 ha ((c t)⁻¹ • v_raw t) = 1
      rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ (hc_ne t ht)
    have h0 := (h1.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_const β₀ (1 : ℂ))
    rw [(Wave2.dom0EvalU0 ha).map_smul_of_tower, h0, smul_zero]
  -- Compute `dom0Incl ha (β₀ • deriv φ_amp_dom β₀)` and apply `L₀`
  have hderiv_φ_eq : deriv φ_amp_dom β₀ = (-deriv c β₀) • Wave2.dom0OfDom ha φA + deriv v_raw β₀ := by
    have hinv : HasDerivAt (fun t => (c t)⁻¹) (-deriv c β₀ / (c β₀) ^ 2) β₀ :=
      hd_c.inv (by rw [hc_β₀]; exact one_ne_zero)
    have hprod : HasDerivAt φ_amp_dom ((c β₀)⁻¹ • deriv v_raw β₀ + (-deriv c β₀ / (c β₀) ^ 2) • v_raw β₀) β₀ :=
      hinv.smul hd_v
    have huniq := hprod.unique hd_φ
    rw [hc_β₀, one_pow, div_one, inv_one, one_smul] at huniq
    change deriv v_raw β₀ + (-deriv c β₀) • Pi_amp_dom β₀ (φA : H₀) = deriv φ_amp_dom β₀ at huniq
    rw [hPa_φA_base, add_comm] at huniq
    exact huniq.symm
  have hderiv_v_incl : Wave2.dom0Incl ha (β₀ • deriv v_raw β₀) = (β₀ • deriv Pi_a β₀) (φA : H₀) := by
    have hPa_d : HasDerivAt Pi_amp_dom (deriv Pi_amp_dom β₀) β₀ :=
      ((hPa_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableAt one_ne_zero).hasDerivAt
    have hPi_d : HasDerivAt Pi_a ((Wave2.dom0Incl ha).comp (deriv Pi_amp_dom β₀)) β₀ :=
      Wave2.hasDerivAt_comp_left_clm (Wave2.dom0Incl ha) hPa_d
    have hv_d' : HasDerivAt v_raw (deriv Pi_amp_dom β₀ (φA : H₀)) β₀ :=
      (Wave2.hasDerivAt_clm_apply_clm hPa_d (hasDerivAt_const β₀ (φA : H₀))).congr_deriv (by
        rw [map_zero, add_zero])
    have hv_eq : deriv v_raw β₀ = deriv Pi_amp_dom β₀ (φA : H₀) := hv_d'.deriv
    rw [(Wave2.dom0Incl ha).map_smul_of_tower, hv_eq, hPi_d.deriv]
    rfl
  have hφdot_incl : Wave2.dom0Incl ha (β₀ • deriv φ_amp_dom β₀) =
      (((β₀ : ℝ) : ℂ) * (-deriv c β₀)) • (φA : H₀) +
      cauchyRes R₀ 0 r₀ (lamA : ℂ) LdφA +
      (((lamA : ℂ) - (lamS : ℂ))⁻¹ * ψS LdφA) • (φS : H₀) := by
    rw [hderiv_φ_eq, smul_add, map_add, hderiv_v_incl, hPi_a_dot_φA, ← add_assoc]
    congr 2
    rw [(Wave2.dom0Incl ha).map_smul_of_tower, map_smul, Wave2.dom0Incl_dom0OfDom,
      ← smul_assoc, Complex.real_smul]
  -- Apply `L₀` via `cauchyRes_T`
  obtain ⟨hRc_mem, hRc_T⟩ := cauchyRes_T HR₀ hr₀ hS0 hR₀c0 (mem_ball.mp hlamA_r0) LdφA
  have hdiff_eig : LdφA + L₀ (Wave2.dom0ToDom ha (β₀ • deriv φ_amp_dom β₀)) =
      ψA LdφA • (φA : H₀) + (lamA : ℂ) • Wave2.dom0Incl ha (β₀ • deriv φ_amp_dom β₀) := by
    let α : ℂ := ((β₀ : ℝ) : ℂ) * (-deriv c β₀)
    let γ : ℂ := ((lamA : ℂ) - (lamS : ℂ))⁻¹ * ψS LdφA
    have hdom_eq : Wave2.dom0ToDom ha (β₀ • deriv φ_amp_dom β₀) =
        α • φA + ⟨cauchyRes R₀ 0 r₀ (lamA : ℂ) LdφA, hRc_mem⟩ + γ • φS := by
      apply Subtype.ext; exact hφdot_incl
    have hL_eval : L₀ (Wave2.dom0ToDom ha (β₀ • deriv φ_amp_dom β₀)) =
        α • ((lamA : ℂ) • (φA : H₀)) +
        ((lamA : ℂ) • cauchyRes R₀ 0 r₀ (lamA : ℂ) LdφA - (LdφA - rieszP R₀ 0 r₀ LdφA)) +
        γ • ((lamS : ℂ) • (φS : H₀)) := by
      rw [hdom_eq, map_add, map_add, map_smul, map_smul]
      have h1 : L₀ φA = (lamA : ℂ) • (φA : H₀) := hφA_eig
      have h2 : L₀ φS = (lamS : ℂ) • (φS : H₀) := hφS_eig
      have h3 : L₀ ⟨cauchyRes R₀ 0 r₀ (lamA : ℂ) LdφA, hRc_mem⟩ =
          (lamA : ℂ) • cauchyRes R₀ 0 r₀ (lamA : ℂ) LdφA - (LdφA - rieszP R₀ 0 r₀ LdφA) := by
        have := congrArg (fun v => (lamA : ℂ) • cauchyRes R₀ 0 r₀ (lamA : ℂ) LdφA - v) hRc_T
        simpa only [sub_sub_cancel] using this
      rw [h1, h2, h3]
    have hne_c : (lamA : ℂ) - (lamS : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm)
    have hγ_cancel : ((lamA : ℂ) - (lamS : ℂ)) * γ = ψS LdφA := by
      simp only [γ, ← mul_assoc, mul_inv_cancel₀ hne_c, one_mul]
    rw [hL_eval, hφdot_incl, hPic_split LdφA]
    -- Show LHS - RHS = 0 componentwise via `smul_add` and `hγ_cancel`
    have hS_part : γ • ((lamS : ℂ) • (φS : H₀)) + ψS LdφA • (φS : H₀) = (lamA : ℂ) • (γ • (φS : H₀)) := by
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1; linear_combination -hγ_cancel
    have hA_part : α • ((lamA : ℂ) • (φA : H₀)) = (lamA : ℂ) • (α • (φA : H₀)) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [smul_add, smul_add, ← hA_part, ← hS_part]
    abel
  -- Uniqueness: any other `φdot'` with `dom0EvalU0 φdot' = 0` and same differentiated eigen-equation equals `β₀ • deriv φ_amp_dom β₀`
  have huniq : ∀ (φdot' : Wave2.dom0Submodule ha) (lamAdot' : ℂ),
      Wave2.dom0EvalU0 ha φdot' = 0 →
      LdφA + L₀ (Wave2.dom0ToDom ha φdot') =
        lamAdot' • (φA : H₀) + (lamA : ℂ) • Wave2.dom0Incl ha φdot' →
      β₀ • deriv φ_amp_dom β₀ = φdot' := by
    intro φdot' lamAdot' heval' hdiff'
    have hlam'_eq : lamAdot' = ψA LdφA := by
      have h1 := congrArg ψA hdiff'
      rw [map_add, map_add, map_smul, map_smul, hψA_φA, smul_eq_mul, smul_eq_mul, mul_one] at h1
      have h2 : ψA (L₀ (Wave2.dom0ToDom ha φdot')) = (lamA : ℂ) * ψA (Wave2.dom0Incl ha φdot') :=
        hψA_eig (Wave2.dom0ToDom ha φdot')
      rw [h2] at h1; linear_combination -h1
    rw [hlam'_eq] at hdiff'
    let Δ : Wave2.dom0Submodule ha := β₀ • deriv φ_amp_dom β₀ - φdot'
    have hΔ_eig : L₀ (Wave2.dom0ToDom ha Δ) = (lamA : ℂ) • Wave2.dom0Incl ha Δ := by
      have hsub := congrArg₂ (· - ·) hdiff_eig hdiff'
      have h1 : (LdφA + L₀ (Wave2.dom0ToDom ha (β₀ • deriv φ_amp_dom β₀))) -
          (LdφA + L₀ (Wave2.dom0ToDom ha φdot')) = L₀ (Wave2.dom0ToDom ha Δ) := by
        change _ = L₀ (Wave2.dom0ToDom ha (β₀ • deriv φ_amp_dom β₀) - Wave2.dom0ToDom ha φdot')
        rw [map_sub]; abel
      have h2 : (ψA LdφA • (φA : H₀) + (lamA : ℂ) • Wave2.dom0Incl ha (β₀ • deriv φ_amp_dom β₀)) -
          (ψA LdφA • (φA : H₀) + (lamA : ℂ) • Wave2.dom0Incl ha φdot') =
          (lamA : ℂ) • Wave2.dom0Incl ha Δ := by
        rw [map_sub, smul_sub]; abel
      rw [h1, h2] at hsub; exact hsub
    have hΔ_fix : rieszP R₀ 0 r_a (Wave2.dom0Incl ha Δ) = Wave2.dom0Incl ha Δ := by
      have hpt : EqOn (fun z => R₀ z (Wave2.dom0Incl ha Δ))
          (fun z => (z - (lamA : ℂ))⁻¹ • Wave2.dom0Incl ha Δ) (sphere 0 r_a) := by
        intro z hz
        have hne : z - (lamA : ℂ) ≠ 0 := by
          intro h0; rw [sub_eq_zero] at h0; subst h0
          rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hlamA_ra
          linarith only [hz, hlamA_ra]
        exact (eq_inv_smul_iff₀ hne).mpr (HR₀.apply_eigen (hSa hz) (Wave2.dom0ToDom ha Δ) hΔ_eig)
      have hev : (∮ z in C(0, r_a), R₀ z) (Wave2.dom0Incl ha Δ) =
          ∮ z in C(0, r_a), R₀ z (Wave2.dom0Incl ha Δ) :=
        (clm_circleIntegral (ContinuousLinearMap.apply ℂ H₀ (Wave2.dom0Incl ha Δ))
          (hR₀ca.circleIntegrable hra.le)).symm
      unfold rieszP cInt; simp only [smul_apply, one_smul]
      rw [hev, circleIntegral.integral_congr hra.le hpt, circleIntegral.integral_smul_const,
        circleIntegral_sub_inv_in (mem_ball.mp hlamA_ra), smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
    have hΔ_sm : Δ = ψA (Wave2.dom0Incl ha Δ) • Wave2.dom0OfDom ha φA := by
      apply Wave2.dom0Incl_injective ha
      calc Wave2.dom0Incl ha Δ = rieszP R₀ 0 r_a (Wave2.dom0Incl ha Δ) := hΔ_fix.symm
        _ = ψA (Wave2.dom0Incl ha Δ) • (φA : H₀) := hRa_rank1 _
        _ = Wave2.dom0Incl ha (ψA (Wave2.dom0Incl ha Δ) • Wave2.dom0OfDom ha φA) := by
            rw [map_smul, Wave2.dom0Incl_dom0OfDom]
    have hψ_0 : ψA (Wave2.dom0Incl ha Δ) = 0 := by
      have h1 : Wave2.dom0EvalU0 ha Δ = 0 := by
        simp only [Δ, map_sub, heval_dot, heval', sub_self]
      rw [hΔ_sm, map_smul, heval_φA, smul_eq_mul, mul_one] at h1; exact h1
    have hΔ0 : Δ = 0 := by rw [hΔ_sm, hψ_0, zero_smul]
    exact sub_eq_zero.mp hΔ0
  exact ⟨δ', φ_amp_dom, hδ'0, hδ'_le, hℓ_cd0.mono hsub_δ, hφ_cd, hℓ_base, hφ_base,
    hprops, heval_dot, hdiff_eig, huniq⟩

end ProjDerivBlocks

/-! ### Section 3: Complete Theorem `centralgraphv4:projections` (`paper.txt` lines 15789–15864) -/

section CentralProjFamily

set_option maxHeartbeats 4000000 in
/-- **Complete Theorem `centralgraphv4:projections` for the constructed family** (`paper.txt`
lines 15789–15864): for every fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exist uniform
polynomial constants `(C_red, C_rhs, C_proj, k_red, k_rhs, k_proj)` and `β_min` such that for
every base parameter `β₀ ≥ β_min`, setting `a₀ = a(β₀)`, `𝓗₀ = L²(ouMeasure a₀)²`,
`𝒟₀ = Wave2.dom0Submodule ha₀`, and `r₀ = (1/32) a₀`:
1. The fixed-domain operator `L_dom`, resolvent `R_dom`, and contour Riesz projections
   `Pi_s_dom, Pi_amp_dom : ℝ → 𝓗₀ →L[ℂ] 𝒟₀` are `ContDiffOn ℝ 1` on `ball β₀ δ`, with exact
   base match `Pi_s = rieszP R₀ c_s r_s = ψ_s ⊗ φ_s`, `Pi_amp = rieszP R₀ c_a r_a = ψ_amp ⊗ φ_amp`,
   `Π_c = Pi_s + Pi_amp = rieszP R₀ 0 r₀`, `Q_c = 1 - Π_c`.
2. **Equation `centralgraphv4:reduced`**: the reduced resolvent `R_c(z) = cauchyRes R₀ 0 r₀ z`
   obeys `‖R_c(z)‖ ≤ C_red * (a₀ + 1)^k_red` and
   `‖R_c(z) (R10.burnSource ν Pr₀ h)‖ ≤ C_red * a₀^{-1/2} * ‖h‖` throughout `closedBall 0 (r₀ / 2)`
   (containing both `lamS` and `lamA`).
3. **Structured right action**: `β₀ • physOpDomDeriv β₀ (dom0OfDom φ_i) = g_i + C_r h_i` with
   `‖g_i‖ + ‖h_i‖ ≤ C_rhs * (a₀ + 1)^k_rhs` for `i ∈ {s, amp}`.
4. **Exact four-block decomposition** of `β₀ • deriv Pi_i β₀` for `i ∈ {s, amp}`.
5. **Equation `centralgraphv4:projection-est`**:
   `‖β₀ • deriv (fun t => (Wave2.dom0Incl ha₀).comp (Pi_s_dom t)) β₀‖ +`
   `‖β₀ • deriv (fun t => (Wave2.dom0Incl ha₀).comp (Pi_amp_dom t)) β₀‖ ≤ C_proj * (a₀ + 1)^k_proj`. -/
theorem centralgraphv4_projections_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_red C_rhs C_proj : ℝ) (k_red k_rhs k_proj : ℕ),
      0 ≤ C_red ∧ 0 ≤ C_rhs ∧ 0 ≤ C_proj ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile)
          (R₀ : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))
          (δ lamS lamA : ℝ)
          (φS φA : (ouDomain ha₀).prod (ouDomain ha₀))
          (ψS ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ)
          (wuS wvS wuA wvA : ouDomain ha₀)
          (Pi_s_dom Pi_amp_dom : ℝ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] Wave2.dom0Submodule ha₀),
          let a₀ := (mZero K K' β₀ ν).2.2.2.1
          let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
          let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
            (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1))
          let r₀ := 1 / 32 * a₀
          let Pi_s : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha₀).comp (Pi_s_dom t)
          let Pi_a : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha₀).comp (Pi_amp_dom t)
          let R_c : ℂ → H₀ →L[ℂ] H₀ := cauchyRes R₀ 0 r₀
          0 < δ ∧
          Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) ∧
          Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 ∧
          (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) ∧
          IsResolventOn L₀ (nonEig L₀) R₀ ∧
          ContinuousOn R₀ (sphere (0 : ℂ) r₀) ∧
          sphere (0 : ℂ) r₀ ⊆ nonEig L₀ ∧
          ContinuousOn R₀ (sphere (0 : ℂ) (2 * a₀ * N₀ / kumG (a₀ / 2))) ∧
          sphere (0 : ℂ) (2 * a₀ * N₀ / kumG (a₀ / 2)) ⊆ nonEig L₀ ∧
          WeakRowData K K' ν N₀ β₀ hν1 hν2 ha₀ Pr₀ lamS φS ψS wuS wvS ∧ lamS < 0 ∧
          AmpRowData K K' ν N₀ β₀ hν1 hν2 ha₀ Pr₀ lamA φA ψA wuA wvA ∧ 0 < lamA ∧
          |lamA| < 2 * a₀ * N₀ / kumG (a₀ / 2) ∧
          (lamS : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) ∧ (lamA : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) ∧
          -- (1) `C¹` local physical contour Riesz projections with exact base formulas & idempotence
          ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) ∧
          (∀ t ∈ ball β₀ δ, Pi_s t * Pi_s t = Pi_s t ∧ Pi_a t * Pi_a t = Pi_a t) ∧
          Pi_s β₀ = rieszP R₀ (pocketZ0 a₀ ν) (1 / 4 * ‖pocketZ0 a₀ ν‖) ∧
          Pi_a β₀ = rieszP R₀ 0 (2 * a₀ * N₀ / kumG (a₀ / 2)) ∧
          rieszP R₀ 0 r₀ = Pi_s β₀ + Pi_a β₀ ∧
          (∀ g, Pi_s β₀ g = ψS g • (φS : H₀)) ∧
          (∀ g, Pi_a β₀ g = ψA g • (φA : H₀)) ∧
          -- (2) Reduced resolvent bounds `centralgraphv4:reduced` on `|z| ≤ r₀ / 2`
          (∀ z ∈ closedBall (0 : ℂ) (r₀ / 2),
            ‖R_c z‖ ≤ C_red * (a₀ + 1) ^ k_red ∧
            ∀ h : Lp ℂ 2 (ouMeasure a₀), ‖R_c z (R10.burnSource ν Pr₀ h)‖ ≤
              C_red * a₀ ^ (-(1 / 2 : ℝ)) * ‖h‖) ∧
          -- (3) Structured right action `𝓛̇ φ_i = g_i + C_r h_i`
          (∃ gS gA : H₀, ∃ hS hA : Lp ℂ 2 (ouMeasure a₀),
            β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φS) =
              gS + R10.burnSource ν Pr₀ hS ∧
            ‖gS‖ + ‖hS‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs ∧
            β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φA) =
              gA + R10.burnSource ν Pr₀ hA ∧
            ‖gA‖ + ‖hA‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs) ∧
          -- (4) Equation `centralgraphv4:projection-est` + exact amplitude action & graph moment bounds
          ‖β₀ • deriv Pi_s β₀‖ + ‖β₀ • deriv Pi_a β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖ψS‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖ψA‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖DstarOp ha₀ wuS‖ + ‖DstarOp ha₀ wvS‖ + ‖ax2Op ha₀ wuS‖ + ‖ax2Op ha₀ wvS‖ ≤
            C_proj * (a₀ + 1) ^ k_proj ∧
          ‖DstarOp ha₀ wuA‖ + ‖DstarOp ha₀ wvA‖ + ‖ax2Op ha₀ wuA‖ + ‖ax2Op ha₀ wvA‖ ≤
            C_proj * (a₀ + 1) ^ k_proj ∧
          (β₀ • deriv Pi_a β₀) (φA : H₀) =
            R_c (lamA : ℂ) (β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φA)) +
            (((lamA : ℂ) - (lamS : ℂ))⁻¹ *
              ψS (β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φA))) • (φS : H₀) ∧
          HasDerivAt (ProfileC1.refA K K' ν) (deriv (ProfileC1.refA K K' ν) β₀) β₀ ∧
          |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 3 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hμ₀ : 0 < (1 - ν) / 400 := div_pos h1mν (by norm_num)
  -- Gather all precompiled upstream family theorems
  obtain ⟨_, C_left, k_left, _, hCleft0, β_left, hleft⟩ :=
    centralgraphv4_left_family hF hν1 hν2 hN₀ (A := 1) one_pos
  obtain ⟨C_wn, k_wn, hCwn0, β_wn, hwn⟩ := Wave2.ampdiagv4_weaknumerator_family hF hν1 hν2 hN₀
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    Wave2.ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨_, _, _, _, _, _, C_h_f, _, N_D_f, _, _, _, _, _, _, _, _, _, _, _, hChf0, _, hNDf0, _, _, _, β_f, hforc⟩ :=
    centralenvv4_forcing_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (K_strip := 0) le_rfl (H := 1) one_pos (C_ld := 0) (k_ld := 0) le_rfl
  obtain ⟨K_h_v, C_h_v, C_tv2, _, C_v1, C_nat, _, _, Cq_var, _, hChv0, hCtv20, _, hCv10, hCnat0, _, _, _,
    β_var, hvar⟩ := centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4)
    (by norm_num) le_rfl (R_end := 2) two_pos (J := 1) zero_le_one (Hexp := 3) (by norm_num)
    (q := 2) (by norm_num)
  obtain ⟨KR, DR, hKR0, _hDR0, β_fl, hfl⟩ :=
    fixedlowv4_resolvent_annulus_family hF hν1 hν2 (ρ := 1 / 32) (B := 3 / 2) (ε := 1 / 4)
      (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨C_amb, _, _, _, _, _, hCamb_pos, _, _, _, _, _, β_br, hbr⟩ :=
    BurnRows.burnlowv4_theorem_family hF (ρ := 1 / 32) (M := 1) (ω := canonPinOmega)
      hν1 hν2 hρ0 le_rfl zero_le_one canonPinOmega_continuous canonPinOmega_support
      canonPinOmega_integral_ne_zero
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨hA_cd, hMu_cd, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ hρ0 le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨β_cen, Kc, _, hcen⟩ := central_count_family_data hF hν1 hν2 hμ₀ le_rfl hρ0 le_rfl
  obtain ⟨KA, KN, Kp, _, _, hKN0, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨Kb, k_b, β_burn, hburn⟩ := amp_burning_family (N₀ := N₀) hF hν1 hν2 KA KN
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨A_geom, _, hA_geom⟩ := pocket_cluster_geometry hν1 hν2 (N₀ := N₀)
    (by linarith only [hN₀, four_le_pocketN0]) (ρ := 1 / 64) (by norm_num)
  obtain ⟨A₀_var, hA₀_var⟩ := variation_scale_thresholds hν1 hν2 (C₁ := 0) (C₂ := 0) (C₃ := 0)
    le_rfl le_rfl le_rfl
  -- Large-`a` threshold for `10^5 a^6 exp(-a/3 * (1/ν - 1)) ≤ 120` and `10^5 a^6 exp(-a/3 * (1/ν)) ≤ 1`
  obtain ⟨A_mu, hA_mu⟩ := eventually_atTop.mp (show ∀ᶠ a : ℝ in atTop,
      10 ^ 5 * a ^ 6 * Real.exp (-(a / 3 * (1 / ν - 1))) ≤ 120 ∧
      10 ^ 5 * a ^ 6 * Real.exp (-(a / 3 * (1 / ν))) ≤ 1 ∧
      72 * a ^ 2 * Real.exp (-(a / 2 * (1 / ν - 1))) < 2 * a * N₀ by
    have hδ : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
    have hN₀_pos0 : 0 < N₀ := by linarith only [hN₀, four_le_pocketN0]
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℝ) ((1 / ν - 1) / 3)
      (div_pos hδ (by norm_num))).eventually (gt_mem_nhds (show (0 : ℝ) < 120 / 10 ^ 5 by norm_num))
    have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℝ) ((1 / ν) / 3)
      (div_pos (div_pos one_pos hν0) (by norm_num))).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 10 ^ 5 by norm_num))
    have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) ((1 / ν - 1) / 2)
      (div_pos hδ two_pos)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 2 * N₀ / 72 by exact div_pos (mul_pos two_pos hN₀_pos0) (by norm_num)))
    filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℝ)] with a ha1 ha2 ha3 ha_ge1
    refine ⟨?_, ?_, ?_⟩
    · have heq : -(a / 3 * (1 / ν - 1)) = -((1 / ν - 1) / 3) * a := by ring
      rw [heq, (Real.rpow_natCast a 6).symm]
      calc 10 ^ 5 * a ^ (6 : ℝ) * Real.exp (-((1 / ν - 1) / 3) * a)
          = 10 ^ 5 * (a ^ (6 : ℝ) * Real.exp (-((1 / ν - 1) / 3) * a)) := by ring
        _ ≤ 10 ^ 5 * (120 / 10 ^ 5) := mul_le_mul_of_nonneg_left ha1.le (by norm_num)
        _ = 120 := by norm_num
    · have heq : -(a / 3 * (1 / ν)) = -((1 / ν) / 3) * a := by ring
      rw [heq, (Real.rpow_natCast a 6).symm]
      calc 10 ^ 5 * a ^ (6 : ℝ) * Real.exp (-((1 / ν) / 3) * a)
          = 10 ^ 5 * (a ^ (6 : ℝ) * Real.exp (-((1 / ν) / 3) * a)) := by ring
        _ ≤ 10 ^ 5 * (1 / 10 ^ 5) := mul_le_mul_of_nonneg_left ha2.le (by norm_num)
        _ = 1 := by norm_num
    · have ha0 : 0 < a := lt_of_lt_of_le one_pos ha_ge1
      have heq : -(a / 2 * (1 / ν - 1)) = -((1 / ν - 1) / 2) * a := by ring
      rw [heq]
      have hlt : 72 * (a * Real.exp (-((1 / ν - 1) / 2) * a)) < 2 * N₀ := by
        have h := ha3; rw [Real.rpow_one] at h; linarith only [h]
      have hmul := mul_lt_mul_of_pos_left hlt ha0
      linarith only [hmul])
  -- Uniform polynomial constants (kept opaque via `obtain` so kernel whnf stays instant)
  obtain ⟨k_red, hkred_eq⟩ : ∃ k : ℕ, k = Nat.ceil DR := ⟨_, rfl⟩
  obtain ⟨C_red, hCred_eq⟩ : ∃ c : ℝ, c = max (2 * KR) (2 * C_amb) := ⟨_, rfl⟩
  have hCred0 : 0 ≤ C_red := by rw [hCred_eq]; exact le_trans (mul_nonneg zero_le_two hKR0) (le_max_left _ _)
  obtain ⟨C_col, hCcol_eq⟩ : ∃ c : ℝ, c = max KN 1 := ⟨_, rfl⟩
  have hCcol1 : 1 ≤ C_col := by rw [hCcol_eq]; exact le_max_right _ _
  have hCcol0 : 0 ≤ C_col := le_trans zero_le_one hCcol1
  obtain ⟨C_dil, hCdil_eq⟩ : ∃ c : ℝ, c = 2 * N_D_f + 2 * C_h_f + 1 := ⟨_, rfl⟩
  have hCdil0 : 0 ≤ C_dil := by rw [hCdil_eq]; linarith only [hNDf0, hChf0]
  obtain ⟨C_rhs, hCrhs_eq⟩ : ∃ c : ℝ, c = 3 * C_dil + 9 * C_col + C_R := ⟨_, rfl⟩
  have hCrhs0 : 0 ≤ C_rhs := by rw [hCrhs_eq]; linarith only [hCdil0, hCcol0, hCR0]
  obtain ⟨k_rhs, hkrhs_eq⟩ : ∃ k : ℕ, k = 26 := ⟨_, rfl⟩
  obtain ⟨C_dr, hCdr_eq⟩ : ∃ c : ℝ, c =
      Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h_v)) +
      Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h_v + 14400 * C_v1) := ⟨_, rfl⟩
  have hCdr0 : 0 ≤ C_dr := by
    rw [hCdr_eq]
    refine add_nonneg (mul_nonneg hKp0 ?_) (mul_nonneg hKp0 ?_)
    · linarith only [hCnat0, hCtv20, hChv0]
    · linarith only [hCtv20, hChv0, hCv10]
  obtain ⟨C_num, hCnum_eq⟩ : ∃ c : ℝ, c =
      (21 / 10) * C_dr + 9 * KN * max KN 1 + Real.sqrt (max Kb 0) * C_R := ⟨_, rfl⟩
  have hCnum0 : 0 ≤ C_num := by
    rw [hCnum_eq]
    refine add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCdr0)
      (mul_nonneg (mul_nonneg (by norm_num) hKN0) (le_trans zero_le_one (le_max_right _ _))))
      (mul_nonneg (Real.sqrt_nonneg _) hCR0)
  obtain ⟨k_num, hknum_eq⟩ : ∃ k : ℕ, k = max 291 ((k_b + 1) / 2 + 26) := ⟨_, rfl⟩
  obtain ⟨C_g, hCg_eq⟩ : ∃ c : ℝ, c = 2 * (1 - ν) * 120 := ⟨_, rfl⟩
  have hCg0 : 0 ≤ C_g := by rw [hCg_eq]; exact mul_nonneg (mul_nonneg zero_le_two h1mν.le) (by norm_num)
  obtain ⟨k_proj, hkproj_eq⟩ : ∃ k : ℕ, k =
      max (max (k_left + k_red + k_rhs) (k_left + k_red + 2))
        (max (k_wn + k_left + 2) (k_num + k_left + 2)) := ⟨_, rfl⟩
  obtain ⟨C_proj, hCproj_eq⟩ : ∃ c : ℝ, c =
      max C_left ((C_left * (C_red * C_rhs) + C_g * C_num * C_left * C_col +
        C_left * C_red * C_col + C_g * C_wn * C_left * C_col) +
      (C_left * (C_red * C_rhs) + C_g * C_wn * C_left * C_col +
        C_left * C_red * C_col + C_g * C_num * C_left * C_col)) := ⟨_, rfl⟩
  have hCproj0 : 0 ≤ C_proj := by rw [hCproj_eq]; exact le_trans hCleft0 (le_max_left _ _)
  let A_thr : ℝ := max (max (Kc + 1) A_geom) (max (max 800 A_mu) A₀_var)
  let β_lo : ℝ := max (max (max β_left β_wn) (max β_re β_f))
    (max (max (max β_var β_fl) (max β_br (β_asm + 1)))
      (max (max β_pk β_cen) (max (max β_amp β_burn) (max β_core (Real.exp A_thr + 2)))))
  refine ⟨C_red, C_rhs, C_proj, k_red, k_rhs, k_proj, hCred0, hCrhs0, hCproj0, β_lo + 1, fun β₀ hβ₀ => ?_⟩
  have hβ_ge : β_lo ≤ β₀ := by linarith only [hβ₀]
  have hβ1 : max (max β_left β_wn) (max β_re β_f) ≤ β₀ := (le_max_left _ _).trans hβ_ge
  have hβ2 : max (max (max β_var β_fl) (max β_br (β_asm + 1)))
      (max (max β_pk β_cen) (max (max β_amp β_burn) (max β_core (Real.exp A_thr + 2)))) ≤ β₀ :=
    (le_max_right _ _).trans hβ_ge
  have hβ2a : max (max β_var β_fl) (max β_br (β_asm + 1)) ≤ β₀ := (le_max_left _ _).trans hβ2
  have hβ2b : max (max β_pk β_cen) (max (max β_amp β_burn) (max β_core (Real.exp A_thr + 2))) ≤ β₀ :=
    (le_max_right _ _).trans hβ2
  have hβ_left : β_left ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_wn : β_wn ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_re : β_re ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_f : β_f ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_var : β_var ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ2a
  have hβ_fl : β_fl ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ2a
  have hβ_br : β_br ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ2a
  have hβ_asm_lt : β_asm < β₀ := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ2a; linarith only [h]
  have hβ_pk : β_pk ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ2b
  have hβ_cen : β_cen ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ2b
  have hβ_amp : β_amp ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2b
  have hβ_burn : β_burn ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2b
  have hβ_core : β_core ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ2b
  have hβ_exp : Real.exp A_thr + 2 ≤ β₀ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ2b
  -- Unpack all upstream family theorems at `β₀`
  obtain ⟨ha₀, Pr₀, _, lamS, lamA, φS, φA, ψS, ψA, wuS, wvS, wuA, wvA, _, _, ψS_Ld, ψA_Ld,
    D_S, hlamS_neg, hlamS_le1, D_A, hlamA_pos, hlamA_3μ, _, _, _, _, hψS_Ld, hψA_Ld, hψSLd_n, hψALd_n,
    hgraphS_n, hgraphA_n, hψSn, hψAn⟩ := hleft β₀ hβ_left
  obtain ⟨_, P_wn, _, lamS_wn, lamA_wn, φS_wn, φA_wn, ψS_wn, _,
    hPE_wn, hPμ_wn, hPF_wn, _, _, hφS_wn_eig, hφS_wn_n, hφS_wn_st,
    hφA_wn_eig, hφA_wn0, _, hψS_wn1, _, hψS_wn_eig, _, hactS_wn, hactA_wn, hwn_S, hwn_A, _, _, _⟩ :=
    hwn β₀ hβ_wn
  obtain ⟨_, P_re, _, _, lamS_re, lamA_re, φS_re, φA_re, _, hmemS_re, hmemA_re,
    hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, hlamA_re_lt,
    hφS_re_eig, hφS_re_n, hφS_re_st, hφA_re_eig, hφA_re0, _, _, _, hBS_n, hBA_n⟩ :=
    hreac β₀ hβ_re
  obtain ⟨_, P_f, _, Ps_f, lamS_f, lamA_f, _, _, _, φS_f, φA_f, _,
    hPE_f, hPμ_f, hPF_f, _, _, _, _, hDir_f, _, _, _, _, _,
    hlamS_f_neg, hlamS_f_le1, hlamS_f_as, hφS_f_eig, hφS_f_n, hφS_f_st,
    _, _, hlamA_f_lt, _, hφA_f_eig, hφA_f_0, _, _, _, _, _, _, _, _, hS_dil_f, hA_dil_f, _, _⟩ :=
    hforc β₀ hβ_f
  obtain ⟨_, P_var, _, Ps_var, lamS_var, lamA_var, φS_var, φA_var, _,
    hPE_var, hPμ_var, hPF_var, _, _, _, _, hDir_var, _,
    hlamS_var_neg, hlamS_var_le1, _, hφS_var_eig, hφS_var_n, hφS_var_st,
    _, hlamA_var_lt, hφA_var_eig, hφA_var_0, _, _, _, hxh1_v, hxh2_v,
    hS_tv2, _, hA_tv2, _, hS_tvv, hA_tvv, hS_nat, hA_nat, hS_hotu', hA_hotu'⟩ :=
    hvar β₀ hβ_var
  obtain ⟨_, P_fl, R_fl, hPE_fl, hPμ_fl, hPF_fl, HR_fl, hfl_pt⟩ := hfl β₀ hβ_fl
  obtain ⟨_, P_br, R_br, _, _, _, _, hPE_br, hPμ_br, hPF_br, HR_br,
    hS0_br, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbr_half, _, _⟩ :=
    hbr β₀ hβ_br
  obtain ⟨_, _, _, _, hf_pos_ref, _, _, _, hvel_ref, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
  obtain ⟨_, P_pk, R_pk, _, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    _, _, _, hSs_pk, hranks_pk, hdistS_pk, honlyS_pk,
    _, habsA_pk, _, hSa_pk, hranka_pk, honlyA_pk, _, _, _, honly_both_pk⟩ := hpk β₀ hβ_pk
  obtain ⟨_, P_cen, _, _, R_cen, _, _, _, hPE_cen, hPμ_cen, hPF_cen, D_cen⟩ := hcen β₀ hβ_cen
  obtain ⟨ha_amp, P_amp, lamA_amp, φA_amp, ψA_amp, wu_amp, wv_amp, _, _, Pd_amp,
    hDA_amp, honlyA_amp, hφA_amp_n, hψA_amp_n, hlamA_amp_b, Hpd_amp,
    _, _, _, _, _, _, _, _, hc_hi_amp, hJu_cold_amp, hwv_cold_amp, hJu_hot_amp, hwv_hot_amp,
    _, _, _, hc_pos_amp, _⟩ := hamp β₀ hβ_amp
  obtain ⟨-, hla₀, -, -, -, -, hμ_pos_core, hμ_up_core, -⟩ := hcore β₀ hβ_core ν hνI
  -- Shorthand & scale inequalities at `β₀`
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let r₀ : ℝ := 1 / 32 * a₀
  let c_s : ℂ := pocketZ0 a₀ ν
  let r_s : ℝ := 1 / 4 * ‖pocketZ0 a₀ ν‖
  let c_a : ℂ := 0
  let r_a : ℝ := 2 * a₀ * N₀ / kumG (a₀ / 2)
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by linarith only [Real.exp_pos A_thr]) hβ_exp
  have ha_ge_thr : A_thr ≤ a₀ :=
    ((Real.le_log_iff_exp_le hβ₀_pos).mpr (by linarith only [hβ_exp])).trans hla₀
  have ha800 : 800 ≤ a₀ :=
    ((le_max_left 800 A_mu).trans ((le_max_left _ A₀_var).trans (le_max_right _ _))).trans ha_ge_thr
  have ha_Kc : Kc < a₀ := by
    have h := ((le_max_left (Kc + 1) A_geom).trans (le_max_left _ _)).trans ha_ge_thr; linarith only [h]
  have ha_geom : A_geom ≤ a₀ := ((le_max_right (Kc + 1) A_geom).trans (le_max_left _ _)).trans ha_ge_thr
  have ha_mu : A_mu ≤ a₀ :=
    ((le_max_right 800 A_mu).trans ((le_max_left _ A₀_var).trans (le_max_right _ _))).trans ha_ge_thr
  have ha_var : A₀_var ≤ a₀ := ((le_max_right _ A₀_var).trans (le_max_right _ _)).trans ha_ge_thr
  have hT1 : (1 : ℝ) ≤ a₀ + 1 := by linarith only [ha800]
  have hT0 : 0 < a₀ + 1 := by linarith only [ha800]
  have ha1 : (1 : ℝ) ≤ a₀ := by linarith only [ha800]
  have hμ0 : 0 < Pr₀.μ := by rw [D_S.hPμ]; exact hμ_pos_core
  -- `Pr₀.μ ≤ 1` and `Pr₀.μ * Ps_f ≤ 120`
  have hPs_f_pos : 0 < Ps_f := lt_of_lt_of_le (Real.exp_pos _) hDir_f.hPa.1
  have hμ_le1 : Pr₀.μ ≤ 1 := by
    have h1 : Pr₀.μ ≤ 10 ^ 5 * a₀ ^ 6 * Ps_f ^ (-(1 / ν)) := by rw [D_S.hPμ, ← hPμ_f]; exact hDir_f.hμ.2
    have h2 : Ps_f ^ (-(1 / ν)) ≤ Real.exp (-(a₀ / 3 * (1 / ν))) := by
      rw [Real.rpow_def_of_pos hPs_f_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlog : a₀ / 3 ≤ Real.log Ps_f := (Real.le_log_iff_exp_le hPs_f_pos).mpr hDir_f.hPa.1
      have hinv0 : 0 < 1 / ν := div_pos one_pos hν0
      nlinarith only [hlog, hinv0]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (pow_nonneg ha₀.le 6))).trans (hA_mu a₀ ha_mu).2.1)
  have hμ_Ps_f : Pr₀.μ * Ps_f ≤ 120 := by
    have h1 : Pr₀.μ ≤ 10 ^ 5 * a₀ ^ 6 * Ps_f ^ (-(1 / ν)) := by rw [D_S.hPμ, ← hPμ_f]; exact hDir_f.hμ.2
    have hmul : Ps_f ^ (-(1 / ν)) * Ps_f = Ps_f ^ (-(1 / ν - 1)) := by
      rw [← Real.rpow_add_one hPs_f_pos.ne']; congr 1; ring
    have h2 : Ps_f ^ (-(1 / ν - 1)) ≤ Real.exp (-(a₀ / 3 * (1 / ν - 1))) := by
      rw [Real.rpow_def_of_pos hPs_f_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlog : a₀ / 3 ≤ Real.log Ps_f := (Real.le_log_iff_exp_le hPs_f_pos).mpr hDir_f.hPa.1
      have hinv1 : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
      nlinarith only [hlog, hinv1]
    calc Pr₀.μ * Ps_f ≤ (10 ^ 5 * a₀ ^ 6 * Ps_f ^ (-(1 / ν))) * Ps_f := mul_le_mul_of_nonneg_right h1 hPs_f_pos.le
      _ = 10 ^ 5 * a₀ ^ 6 * (Ps_f ^ (-(1 / ν)) * Ps_f) := by ring
      _ = 10 ^ 5 * a₀ ^ 6 * Ps_f ^ (-(1 / ν - 1)) := by rw [hmul]
      _ ≤ 10 ^ 5 * a₀ ^ 6 * Real.exp (-(a₀ / 3 * (1 / ν - 1))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (pow_nonneg ha₀.le 6))
      _ ≤ 120 := (hA_mu a₀ ha_mu).1
  -- Canonical base resolvent `R₀` & operator congruences
  obtain ⟨R₀, HR₀, hR₀d, hU₀, hcpt₀⟩ :=
    coupled_resolvent ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  have hL_congr : ∀ {P : CoupledProfile}, P.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      P.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, P.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      coupledLin ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) = L₀ := fun hPE hPμ hPF =>
    LinearMap.ext fun w => coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le
      (hPE.trans D_S.hPE.symm) (fun x => (hPF x).trans (D_S.hPF x).symm) (hPμ.trans D_S.hPμ.symm) w
  have hL_pk := hL_congr hPE_pk hPμ_pk hPF_pk
  have hL_fl := hL_congr hPE_fl hPμ_fl hPF_fl
  have hL_br := hL_congr hPE_br hPμ_br hPF_br
  have hL_cen := hL_congr hPE_cen hPμ_cen hPF_cen
  have hL_wn := hL_congr hPE_wn hPμ_wn hPF_wn
  have hL_re := hL_congr hPE_re hPμ_re hPF_re
  have hL_f := hL_congr hPE_f hPμ_f hPF_f
  have hL_var := hL_congr hPE_var hPμ_var hPF_var
  have hL_amp := hL_congr hDA_amp.hPE hDA_amp.hPμ hDA_amp.hPF
  have HR_pk' : IsResolventOn L₀ (nonEig L₀) R_pk := by rwa [hL_pk] at HR_pk
  have HR_fl' : IsResolventOn L₀ (nonEig L₀) R_fl := by rwa [hL_fl] at HR_fl
  have HR_br' : IsResolventOn L₀ (nonEig L₀) R_br := by rwa [hL_br] at HR_br
  have hSs : sphere c_s r_s ⊆ nonEig L₀ := by rwa [hL_pk] at hSs_pk
  have hSa : sphere c_a r_a ⊆ nonEig L₀ := by rwa [hL_pk] at hSa_pk
  have hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig L₀ := by rwa [hL_br] at hS0_br
  -- Circle geometry from `pocket_cluster_geometry`
  have hr₀ : 0 < r₀ := mul_pos hρ0 ha₀
  have hzs_ne : pocketZ0 a₀ ν ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; unfold pocketZ0 at hre
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    have h1 : 0 < 2 * a₀ / kumG (a₀ / 2) := div_pos (mul_pos two_pos ha₀) (kumG_pos (half_pos ha₀))
    have h2 : 0 < 1 + a₀ ^ 2 / (2 * (1 - ν)) := by
      have : 0 < a₀ ^ 2 / (2 * (1 - ν)) := div_pos (sq_pos_of_pos ha₀) (mul_pos two_pos h1mν)
      linarith only [this]
    nlinarith only [hre, h1, h2]
  have hr_s : 0 < r_s := mul_pos (by norm_num) (norm_pos_iff.mpr hzs_ne)
  have hN₀_pos : 0 < N₀ := by linarith only [hN₀, four_le_pocketN0]
  have hr_a : 0 < r_a := div_pos (mul_pos (mul_pos two_pos ha₀) hN₀_pos) (kumG_pos (half_pos ha₀))
  obtain ⟨hgeom_s0, hgeom_a0, hgeom_disj⟩ := hA_geom a₀ ha_geom
  have hcs_ball_half : closedBall c_s r_s ⊆ ball (0 : ℂ) (r₀ / 2) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
    have htri := norm_le_insert' z c_s
    have hr02 : r₀ / 2 = 1 / 64 * a₀ := by simp only [r₀]; ring
    rw [hr02]; simp only [r_s, c_s] at hz ⊢; linarith only [htri, hz, hgeom_s0]
  have hca_ball_half : closedBall c_a r_a ⊆ ball (0 : ℂ) (r₀ / 2) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]
    have hr02 : r₀ / 2 = 1 / 64 * a₀ := by simp only [r₀]; ring
    rw [hr02]; simp only [r_a] at hz ⊢; linarith only [hz, hgeom_a0]
  have hcs_ball : closedBall c_s r_s ⊆ ball (0 : ℂ) r₀ := fun z hz => by
    have := hcs_ball_half hz; rw [mem_ball_zero_iff] at this ⊢; linarith only [this, hr₀]
  have hca_ball : closedBall c_a r_a ⊆ ball (0 : ℂ) r₀ := fun z hz => by
    have := hca_ball_half hz; rw [mem_ball_zero_iff] at this ⊢; linarith only [this, hr₀]
  -- Align eigenvalues `lamA = lamA_pk`, `lamS = lamS_pk`, and inclusions
  have hlamA_lt_ra : |lamA| < r_a := by
    rw [abs_of_pos hlamA_pos]
    show lamA < 2 * a₀ * N₀ / kumG (a₀ / 2)
    rw [lt_div_iff₀ (kumG_pos (half_pos ha₀))]
    have hμ_up : Pr₀.μ ≤ 12 * a₀ * Real.sqrt a₀ * Real.exp (-(a₀ / (2 * ν))) := by
      rw [D_S.hPμ]; exact hμ_up_core
    have hsq_le : Real.sqrt a₀ ≤ a₀ :=
      le_of_pow_le_pow_left₀ two_ne_zero ha₀.le ((Real.sq_sqrt ha₀.le).trans_le (le_self_pow₀ ha1 two_ne_zero))
    have hkg : kumG (a₀ / 2) ≤ 2 * Real.exp (a₀ / 2) := KummerFrame.kumG_le_two_exp (half_pos ha₀).le
    have hexp_mul : Real.exp (-(a₀ / (2 * ν))) * Real.exp (a₀ / 2) = Real.exp (-(a₀ / 2 * (1 / ν - 1))) := by
      rw [← Real.exp_add]; congr 1; field_simp [hν0.ne']; ring
    calc lamA * kumG (a₀ / 2)
        ≤ (3 * Pr₀.μ) * (2 * Real.exp (a₀ / 2)) :=
          mul_le_mul hlamA_3μ hkg (kumG_pos (half_pos ha₀)).le (mul_nonneg (by norm_num) hμ0.le)
      _ ≤ (3 * (12 * a₀ * a₀ * Real.exp (-(a₀ / (2 * ν))))) * (2 * Real.exp (a₀ / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hμ_up.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (by norm_num) ha₀.le)) (Real.exp_pos _).le))
            (by norm_num)) (mul_nonneg zero_le_two (Real.exp_pos _).le)
      _ = 72 * a₀ ^ 2 * (Real.exp (-(a₀ / (2 * ν))) * Real.exp (a₀ / 2)) := by ring
      _ = 72 * a₀ ^ 2 * Real.exp (-(a₀ / 2 * (1 / ν - 1))) := by rw [hexp_mul]
      _ < 2 * a₀ * N₀ := (hA_mu a₀ ha_mu).2.2
  have hlamA_eq_pk : lamA = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA (lamA : ℂ) (by
      intro h0; have h1 := D_A.hφ0
      have h01 : (φA : H₀).1 = 0 := congrArg Prod.fst h0
      rw [h01, ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1)
      (by change coupledLin ha₀ hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) φA = _; rw [hL_pk]; exact D_A.hφe)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt_ra))
  have hlamS_eq_pk : lamS = lamS_pk := by
    have hor := honly_both_pk φS (lamS : ℂ) (by
      intro h0; have := D_S.hφn; rw [h0, norm_zero] at this; norm_num at this)
      (by change coupledLin ha₀ hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) φS = _; rw [hL_pk]; exact D_S.hφe)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_le1, ha800])
    rcases hor with hs | ha_eq
    · exact Complex.ofReal_injective hs
    · exfalso; have h1 := Complex.ofReal_injective ha_eq; linarith only [h1, hlamS_neg, hlamA_pos, hlamA_eq_pk]
  have hlamS_in_s : (lamS : ℂ) ∈ ball c_s r_s := by rw [hlamS_eq_pk]; exact mem_ball.mpr hdistS_pk
  have hlamA_in_a : (lamA : ℂ) ∈ ball c_a r_a := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, hlamA_eq_pk]; exact habsA_pk
  have hlamS_half : (lamS : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) :=
    ball_subset_closedBall (hcs_ball_half (ball_subset_closedBall hlamS_in_s))
  have hlamA_half : (lamA : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) :=
    ball_subset_closedBall (hca_ball_half (ball_subset_closedBall hlamA_in_a))
  have hlamA_not_cs : (lamA : ℂ) ∉ closedBall c_s r_s := fun h => by
    rw [mem_closedBall, dist_eq_norm] at h
    have h1 := norm_sub_norm_le c_s (lamA : ℂ); rw [norm_sub_rev] at h1
    have h2 : ‖(lamA : ℂ)‖ < r_a := mem_ball_zero_iff.mp hlamA_in_a
    simp only [r_s, r_a, c_s] at h h1 h2 ⊢; linarith only [h, h1, h2, hgeom_disj]
  have hlamS_not_ca : (lamS : ℂ) ∉ closedBall c_a r_a := fun h => by
    rw [mem_closedBall_zero_iff] at h
    have h1 := norm_sub_norm_le c_s (lamS : ℂ); rw [norm_sub_rev] at h1
    have h2 : ‖(lamS : ℂ) - c_s‖ < r_s := by simpa [mem_ball, dist_eq_norm] using hlamS_in_s
    simp only [r_s, r_a, c_s] at h h1 h2 ⊢; linarith only [h, h1, h2, hgeom_disj]
  -- Rank-1 characterization of `rieszP R₀ c_s r_s`, `rieszP R₀ c_a r_a`, and split `rieszP R₀ 0 r₀ = Pi_s + Pi_a`
  have hranks_R0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ c_s r_s : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ HR_pk' hr_s.le hSs]; exact hranks_pk
  have hranka_R0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ c_a r_a : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ HR_pk' hr_a.le hSa]; exact hranka_pk
  have hPis_rank1 : ∀ g : H₀, rieszP R₀ c_s r_s g = ψS g • (φS : H₀) :=
    rieszP_rank_one_of_pair HR₀ (hR₀d.continuousOn.mono hSs) hr_s hSs hranks_R0 hlamS_in_s
      D_S.hφe D_S.hψe D_S.hψ1
  have hPia_rank1 : ∀ g : H₀, rieszP R₀ c_a r_a g = ψA g • (φA : H₀) :=
    rieszP_rank_one_of_pair HR₀ (hR₀d.continuousOn.mono hSa) hr_a hSa hranka_R0 hlamA_in_a
      D_A.hφe D_A.hψe D_A.hψ1
  have hψS_φA : ψS (φA : H₀) = 0 := by
    have h1 := D_S.hψe φA; rw [D_A.hφe, map_smul, smul_eq_mul] at h1
    have hne : (lamA : ℂ) - (lamS : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamS_neg, hlamA_pos]))
    exact (mul_eq_zero.mp (show ((lamA : ℂ) - (lamS : ℂ)) * ψS (φA : H₀) = 0 by linear_combination h1)).resolve_left hne
  have hψA_φS : ψA (φS : H₀) = 0 := by
    have h1 := D_A.hψe φS; rw [D_S.hφe, map_smul, smul_eq_mul] at h1
    have hne : (lamS : ℂ) - (lamA : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamS_neg, hlamA_pos]))
    exact (mul_eq_zero.mp (show ((lamS : ℂ) - (lamA : ℂ)) * ψA (φS : H₀) = 0 by linear_combination h1)).resolve_left hne
  have hPic_split : rieszP R₀ 0 r₀ = rieszP R₀ c_s r_s + rieszP R₀ c_a r_a := by
    have hrank_c : Module.finrank ℂ (LinearMap.range (rieszP R₀ 0 r₀ : H₀ →ₗ[ℂ] H₀)) = 2 := by
      have hHR_cen : IsResolventOn L₀ (nonEig L₀) R_cen := by rw [← hL_cen]; exact D_cen.HR
      rw [rieszP_congr_res HR₀ hHR_cen hr₀.le hS0]; exact central_count_two D_cen ha_Kc
    have hfix_c : ∀ {lam : ℝ} {φ : (ouDomain ha₀).prod (ouDomain ha₀)},
        coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) φ = (lam : ℂ) • (φ : H₀) →
        (lam : ℂ) ∈ ball (0 : ℂ) r₀ → rieszP R₀ 0 r₀ (φ : H₀) = φ := by
      intro lam φ hφ hlam_b
      have hpt : EqOn (fun z => R₀ z (φ : H₀)) (fun z => (z - (lam : ℂ))⁻¹ • (φ : H₀)) (sphere 0 r₀) := by
        intro z hz
        have hne : z - (lam : ℂ) ≠ 0 := by
          intro h0; rw [sub_eq_zero] at h0; subst h0
          rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hlam_b; linarith only [hz, hlam_b]
        exact (eq_inv_smul_iff₀ hne).mpr (HR₀.apply_eigen (hS0 hz) φ hφ)
      have hRc0 := hR₀d.continuousOn.mono hS0
      have hev : (∮ z in C(0, r₀), R₀ z) (φ : H₀) = ∮ z in C(0, r₀), R₀ z (φ : H₀) :=
        (clm_circleIntegral (ContinuousLinearMap.apply ℂ H₀ (φ : H₀)) (hRc0.circleIntegrable hr₀.le)).symm
      unfold rieszP cInt; simp only [smul_apply, one_smul]
      rw [hev, circleIntegral.integral_congr hr₀.le hpt, circleIntegral.integral_smul_const,
        circleIntegral_sub_inv_in (mem_ball.mp hlam_b), smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
    have hrow_c : ∀ {lam : ℝ} {ψ : H₀ →L[ℂ] ℂ},
        (∀ w : (ouDomain ha₀).prod (ouDomain ha₀),
          ψ (coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) w) = (lam : ℂ) * ψ (w : H₀)) →
        (lam : ℂ) ∈ ball (0 : ℂ) r₀ → ∀ g : H₀, ψ (rieszP R₀ 0 r₀ g) = ψ g := by
      intro lam ψ hψ hlam_b g
      have hpt : EqOn (fun z => ψ (R₀ z g)) (fun z => (z - (lam : ℂ))⁻¹ • ψ g) (sphere 0 r₀) := by
        intro z hz
        have hne : z - (lam : ℂ) ≠ 0 := by
          intro h0; rw [sub_eq_zero] at h0; subst h0
          rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hlam_b; linarith only [hz, hlam_b]
        have h1 := congrArg ψ (HR₀.right z (hS0 hz) g)
        rw [map_sub, map_smul, smul_eq_mul] at h1
        change z * ψ (R₀ z g) - ψ (coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) ⟨R₀ z g, HR₀.mem z (hS0 hz) g⟩) = ψ g at h1
        rw [hψ ⟨R₀ z g, HR₀.mem z (hS0 hz) g⟩] at h1
        have h2 : (z - (lam : ℂ)) * ψ (R₀ z g) = ψ g := by linear_combination h1
        simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] using congrArg ((z - (lam : ℂ))⁻¹ * ·) h2
      have hRc0 := hR₀d.continuousOn.mono hS0
      have hint_g : CircleIntegrable (fun z => R₀ z g) 0 r₀ :=
        ((ContinuousLinearMap.apply ℂ H₀ g).continuous.comp_continuousOn hRc0).circleIntegrable hr₀.le
      have hev : (∮ z in C(0, r₀), R₀ z) g = ∮ z in C(0, r₀), R₀ z g :=
        (clm_circleIntegral (ContinuousLinearMap.apply ℂ H₀ g) (hRc0.circleIntegrable hr₀.le)).symm
      unfold rieszP cInt; simp only [smul_apply, one_smul]
      rw [map_smul, hev, ← clm_circleIntegral ψ hint_g, circleIntegral.integral_congr hr₀.le hpt,
        circleIntegral.integral_smul_const, circleIntegral_sub_inv_in (mem_ball.mp hlam_b),
        smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
    have hPic_φS := hfix_c D_S.hφe (hcs_ball (ball_subset_closedBall hlamS_in_s))
    have hPic_φA := hfix_c D_A.hφe (hca_ball (ball_subset_closedBall hlamA_in_a))
    have hψS_Pic := hrow_c D_S.hψe (hcs_ball (ball_subset_closedBall hlamS_in_s))
    have hψA_Pic := hrow_c D_A.hψe (hca_ball (ball_subset_closedBall hlamA_in_a))
    let R2 : Submodule ℂ H₀ := LinearMap.range (rieszP R₀ 0 r₀ : H₀ →ₗ[ℂ] H₀)
    have hfin_R2 : FiniteDimensional ℂ R2 := Module.finite_of_finrank_pos (by rw [hrank_c]; norm_num)
    let T : (ℂ × ℂ) →ₗ[ℂ] R2 :=
      { toFun := fun c => ⟨c.1 • (φS : H₀) + c.2 • (φA : H₀),
          add_mem (Submodule.smul_mem R2 c.1 ⟨φS, hPic_φS⟩)
            (Submodule.smul_mem R2 c.2 ⟨φA, hPic_φA⟩)⟩
        map_add' := fun a b => Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun r a => Subtype.ext (by simp [smul_add, smul_smul]) }
    have hT_inj : Function.Injective T := by
      intro a b hab
      have hval : a.1 • (φS : H₀) + a.2 • (φA : H₀) = b.1 • (φS : H₀) + b.2 • (φA : H₀) :=
        congrArg Subtype.val hab
      have h1 : a.1 = b.1 := by
        have h := congrArg ψS hval
        simpa [map_add, map_smul, D_S.hψ1, hψS_φA] using h
      have h2 : a.2 = b.2 := by
        have h := congrArg ψA hval
        simpa [map_add, map_smul, hψA_φS, D_A.hψ1] using h
      exact Prod.ext h1 h2
    have hdim_eq : Module.finrank ℂ (ℂ × ℂ) = Module.finrank ℂ R2 := by
      rw [Module.finrank_prod, Module.finrank_self, hrank_c]
    have hT_surj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hT_inj
    apply ContinuousLinearMap.ext; intro g
    obtain ⟨c, hc⟩ := hT_surj ⟨rieszP R₀ 0 r₀ g, ⟨g, rfl⟩⟩
    have hval : c.1 • (φS : H₀) + c.2 • (φA : H₀) = rieszP R₀ 0 r₀ g :=
      congrArg Subtype.val hc
    have hc1 : c.1 = ψS g := by
      have h := congrArg ψS hval
      simpa [map_add, map_smul, D_S.hψ1, hψS_φA, hψS_Pic g] using h
    have hc2 : c.2 = ψA g := by
      have h := congrArg ψA hval
      simpa [map_add, map_smul, hψA_φS, D_A.hψ1, hψA_Pic g] using h
    rw [← hval, hc1, hc2, add_apply, hPis_rank1, hPia_rank1]
  -- (2) Reduced resolvent bounds `centralgraphv4:reduced` on `closedBall 0 (r₀ / 2)`
  have hRc_bds : ∀ z ∈ closedBall (0 : ℂ) (r₀ / 2),
      ‖cauchyRes R₀ 0 r₀ z‖ ≤ C_red * (a₀ + 1) ^ k_red ∧
      ∀ h : Lp ℂ 2 (ouMeasure a₀), ‖cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)‖ ≤
        C_red * a₀ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
    intro z hz
    constructor
    · have hRsph : ∀ w ∈ sphere (0 : ℂ) r₀, ‖R₀ w‖ ≤ KR * a₀ ^ DR := fun w hw => by
        rw [HR₀.eq_of_isResolventOn HR_fl' (hS0 hw)]
        have hwn : ‖w‖ = r₀ := mem_sphere_zero_iff_norm.mp hw
        obtain ⟨hwb, hdist⟩ := b_of_z ha₀ w
        let b := w / (2 * (a₀ : ℂ))
        have hb0 : ‖b‖ = 1 / 64 := by
          have := hdist 0; rw [sub_zero, mul_zero, sub_zero, hwn] at this
          rw [this]; simp only [r₀, a₀]; field_simp [ha₀.ne']; norm_num
        have hre : -(1 / 32 : ℝ) < b.re := by
          have := (abs_le.mp (Complex.abs_re_le_norm b)).1; rw [hb0] at this; linarith only [this]
        have hbΩ : b ∈ lowAnnulus (1 / 32) (3 / 2) := ⟨hre, by rw [hb0]; norm_num, by rw [hb0]; norm_num⟩
        have hb12 : (1 / 4 : ℝ) / 2 ≤ ‖b - 1 / 2‖ := by
          have := norm_sub_norm_le (1 / 2 : ℂ) b; rw [norm_sub_rev] at this
          have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [e, hb0] at this; linarith only [this]
        have hb1 : (1 / 4 : ℝ) / 2 ≤ ‖b - 1‖ := by
          have := norm_sub_norm_le (1 : ℂ) b; rw [norm_sub_rev, norm_one, hb0] at this; linarith only [this]
        rw [hwb]; exact (hfl_pt b hbΩ hb12 hb1).2
      have h1 := cauchyRes_opNorm_le_of_sphere hr₀ (mul_nonneg hKR0 (Real.rpow_nonneg ha₀.le _)) hz hRsph
      have hpow : a₀ ^ DR ≤ (a₀ + 1) ^ k_red := by
        rw [hkred_eq]
        calc a₀ ^ DR ≤ a₀ ^ ((Nat.ceil DR : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (Nat.le_ceil DR)
          _ = a₀ ^ Nat.ceil DR := Real.rpow_natCast a₀ _
          _ ≤ (a₀ + 1) ^ Nat.ceil DR := pow_le_pow_left₀ ha₀.le (le_add_of_nonneg_right zero_le_one) _
      calc ‖cauchyRes R₀ 0 r₀ z‖ ≤ 2 * (KR * a₀ ^ DR) := h1
        _ = (2 * KR) * a₀ ^ DR := by ring
        _ ≤ C_red * (a₀ + 1) ^ k_red := by
            rw [hCred_eq]
            exact mul_le_mul (le_max_left _ _) hpow (Real.rpow_nonneg ha₀.le _)
              (le_trans (mul_nonneg zero_le_two hKR0) (le_max_left _ _))
    · intro h
      have hRc_eq : cauchyRes R₀ 0 r₀ z = cauchyRes R_br 0 r₀ z := by
        unfold cauchyRes; congr 1
        refine circleIntegral.integral_congr hr₀.le fun w hw => ?_
        rw [HR₀.eq_of_isResolventOn HR_br' (hS0 hw)]
      have hSE_eq : Pr₀.SE.op h = P_br.SE.op h := by
        apply Lp.ext
        filter_upwards [Pr₀.SE.op_ae h, P_br.SE.op_ae h] with x h1 h2
        rw [h1, h2]; change ((Real.sqrt (Pr₀.E x) : ℝ) : ℂ) * _ = ((Real.sqrt (P_br.E x) : ℝ) : ℂ) * _
        rw [D_S.hPE, hPE_br]
      have hbr_src : R10.burnSource ν Pr₀ h = R10.burnSource ν P_br h := by
        apply Prod.ext <;> simp only [R10.burnSource, ContinuousLinearMap.prod_apply,
          neg_apply, smul_apply, hSE_eq]
      rw [hRc_eq, hbr_src]
      have h1 := (hbr_half z hz h).1
      refine h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha₀.le _)) (norm_nonneg h))
      rw [hCred_eq]; exact le_max_right (2 * KR) (2 * C_amb)
  -- Build local `C¹` contour Riesz projections `Pi_s_dom, Pi_amp_dom` via `leftPertInt_C1`
  let z₀ : ℂ := (r₀ : ℂ)
  have hz₀ : z₀ ∈ nonEig L₀ := hS0 (by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀])
  let R₀_dom := Wave2.dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  let Tβ : ℝ → ((ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ] H₀) :=
    driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
      (ProfileC1.refA K K' ν) (Wave2.physMultPert K K' ν β₀ ha₀)
  obtain ⟨L_dil, hL_dil⟩ := dilProd_comp_bounded ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  let K_op : ℝ → H₀ →L[ℂ] H₀ := fun β =>
    (-(ProfileC1.refA K K' ν β - a₀)) • L_dil + (Wave2.physMultPert K K' ν β₀ ha₀ β) * R₀ z₀
  let Kd_op : ℝ → H₀ →L[ℂ] H₀ := fun β =>
    (-(deriv (ProfileC1.refA K K' ν) β)) • L_dil + (Wave2.physMultPertDeriv K K' ν ha₀ β) * R₀ z₀
  have hK_eq : ∀ β g, K_op β g = Tβ β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ - L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ := fun β g => by
    simp only [K_op, Tβ, driftFamily, add_apply, smul_apply, hL_dil, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe]
    have hsm : (-(ProfileC1.refA K K' ν β - a₀)) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ =
        -(((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩) := by
      rw [neg_smul]; congr 1
    rw [hsm]; change _ + Wave2.physMultPert K K' ν β₀ ha₀ β (R₀ z₀ g) = _; abel
  have hK0 : K_op β₀ = 0 := by
    apply ContinuousLinearMap.ext; intro g
    simp only [K_op, ProfileC1.refA, a₀, sub_self, neg_zero, zero_smul, Wave2.physMultPert_self,
      zero_mul, add_zero, zero_apply]
  have hKd_eq : ∀ β g, Kd_op β g = Wave2.physOpDomDeriv K K' ν ha₀ β (R₀_dom g) := fun β g => by
    have hR0_eq : Wave2.dom0Incl ha₀ (R₀_dom g) = R₀ z₀ g :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T g) (Wave2.dom0Incl_comp_dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀))
    have hto : Wave2.dom0ToDom ha₀ (R₀_dom g) = ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ := Subtype.ext hR0_eq
    simp only [Kd_op, Wave2.physOpDomDeriv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      hL_dil, Wave2.dom0Dil_apply, hto, hR0_eq]; rfl
  obtain ⟨_, hM_d⟩ := Wave2.physMultPert_C1 ha₀ (β₀ := β₀) hMu_cd hE_cd hR_cd
  have hdA_β₀ : HasDerivAt (ProfileC1.refA K K' ν) (deriv (ProfileC1.refA K K' ν) β₀) β₀ :=
    (((hA_cd.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds hβ_asm_lt)).differentiableAt one_ne_zero).hasDerivAt
  have hK_c1 : ∀ᶠ β in 𝓝 β₀, HasDerivAt K_op (Kd_op β) β ∧ ContinuousAt Kd_op β := by
    filter_upwards [isOpen_Ioi.mem_nhds hβ_asm_lt] with β hβ
    have hAO := hA_cd.mono Ioi_subset_Ici_self
    have hdA : HasDerivAt (ProfileC1.refA K K' ν) (deriv (ProfileC1.refA K K' ν) β) β :=
      ((hAO.contDiffAt (isOpen_Ioi.mem_nhds hβ)).differentiableAt one_ne_zero).hasDerivAt
    have hcA' : ContinuousAt (deriv (ProfileC1.refA K K' ν)) β :=
      Wave2.continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hAO hβ
    exact ⟨((hdA.sub_const a₀).neg.smul_const L_dil).add ((hM_d β hβ).1.mul_const (R₀ z₀)),
      (hcA'.neg.smul continuousAt_const).add ((hM_d β hβ).2.mul continuousAt_const)⟩
  let Pi_s_dom : ℝ → H₀ →L[ℂ] Wave2.dom0Submodule ha₀ := fun β =>
    R₀_dom.comp (Wave2.leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op β) z₀ c_s r_s)
  let Pi_amp_dom : ℝ → H₀ →L[ℂ] Wave2.dom0Submodule ha₀ := fun β =>
    R₀_dom.comp (Wave2.leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op β) z₀ c_a r_a)
  have hRc_s : ContinuousOn R₀ (sphere c_s r_s) := hR₀d.continuousOn.mono hSs
  have hRc_a : ContinuousOn R₀ (sphere c_a r_a) := hR₀d.continuousOn.mono hSa
  have hLs_c : ContinuousOn (fun z => (1 : H₀ →L[ℂ] H₀) + (z₀ - z) • R₀ z) (sphere c_s r_s) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc_s)
  have hLa_c : ContinuousOn (fun z => (1 : H₀ →L[ℂ] H₀) + (z₀ - z) • R₀ z) (sphere c_a r_a) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc_a)
  have hc1_s := Wave2.leftPertInt_C1 hr_s hLs_c hRc_s z₀ hK0
    (hK_c1.mono fun _ h => h.1) (hK_c1.mono fun _ h => h.2)
  have hc1_a := Wave2.leftPertInt_C1 hr_a hLa_c hRc_a z₀ hK0
    (hK_c1.mono fun _ h => h.1) (hK_c1.mono fun _ h => h.2)
  obtain ⟨hev_s, hPis_base, hPis_deriv, hPis_idem_d, hPis_int⟩ :=
    leftPert_contour_deriv_and_idem Pr₀ ha₀ hν1 hν2 hr_s HR₀ hU₀ hR₀d hcpt₀ hz₀ hSs
      hK_eq hK0 (hK_c1.self_of_nhds.1) (hKd_eq β₀)
  obtain ⟨hev_a, hPia_base, hPia_deriv, hPia_idem_d, hPia_int⟩ :=
    leftPert_contour_deriv_and_idem Pr₀ ha₀ hν1 hν2 hr_a HR₀ hU₀ hR₀d hcpt₀ hz₀ hSa
      hK_eq hK0 (hK_c1.self_of_nhds.1) (hKd_eq β₀)
  obtain ⟨δ, hδ0, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hc1_s.and (hc1_a.and (hev_s.and hev_a)))
  have hPis_cd : ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) :=
    Wave2.contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun t ht => Wave2.hasDerivAt_comp_left_clm R₀_dom (hδ_ball t ht).1.1)
      (fun t ht => (Wave2.continuousAt_comp_left_clm R₀_dom (hδ_ball t ht).1.2).continuousWithinAt)
  have hPia_cd : ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) :=
    Wave2.contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun t ht => Wave2.hasDerivAt_comp_left_clm R₀_dom (hδ_ball t ht).2.1.1)
      (fun t ht => (Wave2.continuousAt_comp_left_clm R₀_dom (hδ_ball t ht).2.1.2).continuousWithinAt)
  -- Align eigenmodes across `hamp`, `hreac`, `hforc`, `hvar`, `hwn`
  have hφA_uniq : ∀ {φ' : (ouDomain ha₀).prod (ouDomain ha₀)} {lam' : ℝ},
      coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) φ' = (lam' : ℂ) • (φ' : H₀) →
      ouRep ha₀ (φ' : H₀).1 0 = 1 → |lam'| < r_a → (φ' : H₀) = φA := fun hφ' h0' hlt' =>
    Wave2.ampparamv4_ampCol_unique ha₀ hν1 hν2 HR₀ hr_a hSa hranka_R0 hφ' D_A.hφe h0' D_A.hφ0 hlt' hlamA_lt_ra
  have hlamS_eq_of_eig : ∀ {lam' : ℝ} {φ' : (ouDomain ha₀).prod (ouDomain ha₀)},
      coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) φ' = (lam' : ℂ) • (φ' : H₀) →
      ‖(φ' : H₀)‖ = 1 → lam' < 0 → |lam'| ≤ 1 → lam' = lamS := by
    intro lam' φ' hφ' hn' hneg' hle1
    have hmem : (lam' : ℂ) ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      simp only [r₀]; linarith only [ha800, hle1]
    have hfix : rieszP R₀ 0 r₀ (φ' : H₀) = φ' := by
      have hpt : EqOn (fun z => R₀ z (φ' : H₀)) (fun z => (z - (lam' : ℂ))⁻¹ • (φ' : H₀)) (sphere 0 r₀) := by
        intro z hz
        have hne : z - (lam' : ℂ) ≠ 0 := by
          intro h0; rw [sub_eq_zero] at h0; subst h0
          rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hmem; linarith only [hz, hmem]
        exact (eq_inv_smul_iff₀ hne).mpr (HR₀.apply_eigen (hS0 hz) φ' hφ')
      have hRc0 := hR₀d.continuousOn.mono hS0
      have hev : (∮ z in C(0, r₀), R₀ z) (φ' : H₀) = ∮ z in C(0, r₀), R₀ z (φ' : H₀) :=
        (clm_circleIntegral (ContinuousLinearMap.apply ℂ H₀ (φ' : H₀)) (hRc0.circleIntegrable hr₀.le)).symm
      unfold rieszP cInt; simp only [smul_apply, one_smul]
      rw [hev, circleIntegral.integral_congr hr₀.le hpt, circleIntegral.integral_smul_const,
        circleIntegral_sub_inv_in (mem_ball.mp hmem), smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
    have hψA_0 : ψA (φ' : H₀) = 0 := by
      have h1 := D_A.hψe φ'; rw [hφ', map_smul, smul_eq_mul] at h1
      have hne : (lam' : ℂ) - (lamA : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hneg', hlamA_pos]))
      exact (mul_eq_zero.mp (show ((lam' : ℂ) - (lamA : ℂ)) * ψA (φ' : H₀) = 0 by linear_combination h1)).resolve_left hne
    have hψS_ne : ψS (φ' : H₀) ≠ 0 := fun h0 => by
      have h1 : (φ' : H₀) = 0 := by
        rw [← hfix, hPic_split, add_apply, hPis_rank1, hPia_rank1, h0, hψA_0, zero_smul, zero_smul, add_zero]
      rw [h1, norm_zero] at hn'; norm_num at hn'
    have h1 := D_S.hψe φ'; rw [hφ', map_smul, smul_eq_mul] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hψS_ne h1)
  have hφS_sign : ∀ {φ' : (ouDomain ha₀).prod (ouDomain ha₀)} {lam' : ℝ},
      coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) φ' = (lam' : ℂ) • (φ' : H₀) →
      ‖(φ' : H₀)‖ = 1 → star (φ' : H₀) = φ' → lam' = lamS →
      (φ' : H₀) = φS ∨ (φ' : H₀) = -(φS : H₀) := by
    intro φ' lam' hφ' hn' hst' hleq
    have hfix : rieszP R₀ c_s r_s (φ' : H₀) = φ' := by
      have hpt : EqOn (fun z => R₀ z (φ' : H₀)) (fun z => (z - (lamS : ℂ))⁻¹ • (φ' : H₀)) (sphere c_s r_s) := by
        intro z hz
        have hne : z - (lamS : ℂ) ≠ 0 := by
          intro h0; rw [sub_eq_zero] at h0; subst h0
          rw [mem_sphere] at hz; rw [mem_ball] at hlamS_in_s; linarith only [hz, hlamS_in_s]
        exact (eq_inv_smul_iff₀ hne).mpr (HR₀.apply_eigen (hSs hz) φ' (by rwa [hleq] at hφ'))
      have hev : (∮ z in C(c_s, r_s), R₀ z) (φ' : H₀) = ∮ z in C(c_s, r_s), R₀ z (φ' : H₀) :=
        (clm_circleIntegral (ContinuousLinearMap.apply ℂ H₀ (φ' : H₀)) (hRc_s.circleIntegrable hr_s.le)).symm
      unfold rieszP cInt; simp only [smul_apply, one_smul]
      rw [hev, circleIntegral.integral_congr hr_s.le hpt, circleIntegral.integral_smul_const,
        circleIntegral_sub_inv_in (mem_ball.mp hlamS_in_s), smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
    have hsm : (φ' : H₀) = ψS (φ' : H₀) • (φS : H₀) := hfix.symm.trans (hPis_rank1 _)
    have hst_c : conj (ψS (φ' : H₀)) = ψS (φ' : H₀) :=
      (D_S.hreal (φ' : H₀)).symm.trans (congrArg ψS hst')
    have hre : ψS (φ' : H₀) = ((ψS (φ' : H₀)).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp hst_c).symm
    have habs : |(ψS (φ' : H₀)).re| = 1 := by
      have h1 := congrArg norm hsm
      rw [hn', norm_smul, D_S.hφn, mul_one, hre, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.symm
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · left; rw [hsm, hre, hpos, Complex.ofReal_one, one_smul]
    · right; rw [hsm, hre, hneg, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  have hlamA_amp_eq : lamA_amp = lamA :=
    (Complex.ofReal_injective (honlyA_amp φA (lamA : ℂ) (by
      intro h0; have h1 := D_A.hφ0; have h01 : (φA : H₀).1 = 0 := congrArg Prod.fst h0
      rw [h01, ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1)
      (by change coupledLin ha₀ hν1 hν2.le P_amp.Vm P_amp.Bm (P_amp.Cm hν0) (P_amp.Rm hν0) φA = _; rw [hL_amp]; exact D_A.hφe)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt_ra))).symm
  have hφA_amp_eq : (φA_amp : H₀) = φA :=
    hφA_uniq (by change L₀ φA_amp = _; rw [← hL_amp]; exact hDA_amp.hφe) hDA_amp.hφ0 (by rw [hlamA_amp_eq]; exact hlamA_lt_ra)
  have hψA_amp_eq : ψA_amp = ψA := by
    have hrank_amp : ∀ g : H₀, rieszP R₀ c_a r_a g = ψA_amp g • (φA_amp : H₀) :=
      rieszP_rank_one_of_pair HR₀ (hR₀d.continuousOn.mono hSa) hr_a hSa hranka_R0 hlamA_in_a
        (by rw [← hlamA_amp_eq]; change L₀ φA_amp = _; rw [← hL_amp]; exact hDA_amp.hφe)
        (by intro w; rw [← hlamA_amp_eq]; change ψA_amp (L₀ w) = _; rw [← hL_amp]; exact hDA_amp.hψe w)
        hDA_amp.hψ1
    apply ContinuousLinearMap.ext; intro g
    have h1 := congrArg ψA ((hPia_rank1 g).symm.trans (hrank_amp g))
    rw [hφA_amp_eq, map_smul, map_smul, D_A.hψ1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    exact h1.symm
  have hφA_norm : ‖(φA : H₀)‖ ≤ C_col * (a₀ + 1) ^ 2 := by
    rw [← hφA_amp_eq, hCcol_eq]; exact hφA_amp_n.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (sq_nonneg _))
  have hφS_norm_le : ‖(φS : H₀)‖ ≤ C_col * (a₀ + 1) ^ 2 := by
    rw [D_S.hφn]; exact one_le_mul_of_one_le_of_one_le hCcol1 (one_le_pow₀ hT1)
  -- Align `hreac`, `hforc`, `hvar`, `hwn` modes with `φS, φA`
  have hlamS_re_eq := hlamS_eq_of_eig (by change L₀ φS_re = _; rw [← hL_re]; exact hφS_re_eig) hφS_re_n hlamS_re_neg hlamS_re_le1
  have hφS_re_sign := hφS_sign (by change L₀ φS_re = _; rw [← hL_re]; exact hφS_re_eig) hφS_re_n hφS_re_st hlamS_re_eq
  have hφA_re_eq : (φA_re : H₀) = φA := hφA_uniq (by change L₀ φA_re = _; rw [← hL_re]; exact hφA_re_eig) hφA_re0 hlamA_re_lt
  have hlamS_f_eq := hlamS_eq_of_eig (by change L₀ φS_f = _; rw [← hL_f]; exact hφS_f_eig) hφS_f_n hlamS_f_neg hlamS_f_le1
  have hφS_f_sign := hφS_sign (by change L₀ φS_f = _; rw [← hL_f]; exact hφS_f_eig) hφS_f_n hφS_f_st hlamS_f_eq
  have hφA_f_eq : (φA_f : H₀) = φA := hφA_uniq (by change L₀ φA_f = _; rw [← hL_f]; exact hφA_f_eig) hφA_f_0 hlamA_f_lt
  have hlamS_var_eq := hlamS_eq_of_eig (by change L₀ φS_var = _; rw [← hL_var]; exact hφS_var_eig) hφS_var_n hlamS_var_neg hlamS_var_le1
  have hφS_var_sign := hφS_sign (by change L₀ φS_var = _; rw [← hL_var]; exact hφS_var_eig) hφS_var_n hφS_var_st hlamS_var_eq
  have hφA_var_eq : (φA_var : H₀) = φA := hφA_uniq (by change L₀ φA_var = _; rw [← hL_var]; exact hφA_var_eig) hφA_var_0 hlamA_var_lt
  have hlamS_wn_eq : lamS_wn = lamS :=
    hactS_wn.symm.trans (Wave2.actualLamS_eq hν1 hν2.le D_S.hPE D_S.hPμ D_S.hPF
      ⟨φS, by intro h0; have := D_S.hφn; rw [h0, norm_zero] at this; norm_num at this, D_S.hφe⟩
      (mem_ball.mp hlamS_in_s) (fun w μ hw heig hlt => (honlyS_pk w μ hw
        (by change coupledLin ha₀ hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) w = _; rw [hL_pk]; exact heig) hlt).trans
        (congrArg Complex.ofReal hlamS_eq_pk.symm)))
  have hlamA_wn_eq : lamA_wn = lamA :=
    hactA_wn.symm.trans (Wave2.actualLamA_eq hν1 hν2.le D_A.hPE D_A.hPμ D_A.hPF
      ⟨φA, by intro h0; have h1 := D_A.hφ0; have h01 : (φA : H₀).1 = 0 := congrArg Prod.fst h0; rw [h01, ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1, D_A.hφe⟩
      hlamA_lt_ra (fun w μ hw heig hlt => (honlyA_pk w μ hw
        (by change coupledLin ha₀ hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) w = _; rw [hL_pk]; exact heig) hlt).trans
        (congrArg Complex.ofReal hlamA_eq_pk.symm)))
  have hφS_wn_sign := hφS_sign (by change L₀ φS_wn = _; rw [← hL_wn]; exact hφS_wn_eig) hφS_wn_n hφS_wn_st hlamS_wn_eq
  have hφA_wn_eq : (φA_wn : H₀) = φA := hφA_uniq (by change L₀ φA_wn = _; rw [← hL_wn]; exact hφA_wn_eig) hφA_wn0 (by rw [hlamA_wn_eq]; exact hlamA_lt_ra)
  have hψS_wn_sign : ψS_wn = ψS ∨ ψS_wn = -ψS := by
    have hrank_wn : ∀ g : H₀, rieszP R₀ c_s r_s g = ψS_wn g • (φS_wn : H₀) :=
      rieszP_rank_one_of_pair HR₀ (hR₀d.continuousOn.mono hSs) hr_s hSs hranks_R0 hlamS_in_s
        (by rw [← hlamS_wn_eq]; change L₀ φS_wn = _; rw [← hL_wn]; exact hφS_wn_eig)
        (by intro w; rw [← hlamS_wn_eq]; change ψS_wn (L₀ w) = _; rw [← hL_wn]; exact hψS_wn_eig w)
        hψS_wn1
    rcases hφS_wn_sign with hpos | hneg
    · left; apply ContinuousLinearMap.ext; intro g
      have h1 := congrArg ψS ((hPis_rank1 g).symm.trans (hrank_wn g))
      rw [hpos, map_smul, map_smul, D_S.hψ1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1; exact h1.symm
    · right; apply ContinuousLinearMap.ext; intro g
      have h1 := congrArg ψS ((hPis_rank1 g).symm.trans (hrank_wn g))
      rw [hneg, map_smul, map_smul, map_neg, D_S.hψ1, smul_eq_mul, smul_eq_mul, mul_one, mul_neg, mul_one] at h1
      simp only [neg_apply]; linear_combination h1
  -- Dilation norms `‖dom0Dil (dom0OfDom φS)‖`, `‖dom0Dil (dom0OfDom φA)‖ ≤ C_dil * (a₀ + 1)^24`
  have hdil_S : ‖Wave2.dom0Dil ha₀ (Wave2.dom0OfDom ha₀ φS)‖ ≤ C_dil * (a₀ + 1) ^ 24 := by
    have h1 : ‖Wave2.dom0Dil ha₀ (Wave2.dom0OfDom ha₀ φS_f)‖ ≤ C_dil * (a₀ + 1) ^ 24 := by
      rw [hCdil_eq]; exact max_le hS_dil_f.1 hS_dil_f.2
    rcases hφS_f_sign with hpos | hneg
    · have hsub : φS_f = φS := Subtype.ext hpos; rwa [hsub] at h1
    · have hsub : Wave2.dom0OfDom ha₀ φS_f = -Wave2.dom0OfDom ha₀ φS := by
        apply Wave2.dom0Incl_injective ha₀; simp only [Wave2.dom0Incl_dom0OfDom, map_neg, hneg]
      rwa [hsub, map_neg, norm_neg] at h1
  have hdil_A : ‖Wave2.dom0Dil ha₀ (Wave2.dom0OfDom ha₀ φA)‖ ≤ C_dil * (a₀ + 1) ^ 24 := by
    have hsub : φA_f = φA := Subtype.ext hφA_f_eq
    rw [← hsub, hCdil_eq]; exact max_le hA_dil_f.1 hA_dil_f.2
  -- Reaction factor `BφS, BφA` aligned with `φS, φA`
  have hB_S_ex : ∃ BφS : Lp ℂ 2 (ouMeasure a₀),
      (BφS : ℝ → ℂ) =ᵐ[ouMeasure a₀] Wave2.reactionDerivFactor K K' ν β₀
        (ouRep ha₀ (φS : H₀).1) (ouRep ha₀ (φS : H₀).2) ∧ ‖BφS‖ ≤ C_R * (a₀ + 1) ^ 26 := by
    rcases hφS_re_sign with hpos | hneg
    · refine ⟨hmemS_re.toLp _, ?_, hBS_n⟩
      have hsub : φS_re = φS := Subtype.ext hpos
      rw [← hsub]; exact hmemS_re.coeFn_toLp
    · refine ⟨-(hmemS_re.toLp _), ?_, by rw [norm_neg]; exact hBS_n⟩
      have hfm1 : (φS : H₀).1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩
      have hfm2 : (φS : H₀).2 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩
      have hfm1' : (φS_re : H₀).1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨(φS_re : H₀).1, (Submodule.mem_prod.mp φS_re.2).1⟩
      have hfm2' : (φS_re : H₀).2 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨(φS_re : H₀).2, (Submodule.mem_prod.mp φS_re.2).2⟩
      filter_upwards [Lp.coeFn_neg (hmemS_re.toLp _), hmemS_re.coeFn_toLp,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hn hlp hxpos
      rw [hn, Pi.neg_apply, hlp]
      have h1 : ouRep ha₀ (φS_re : H₀).1 x = -ouRep ha₀ (φS : H₀).1 x := by
        have e1 : (φS_re : H₀).1 = (-1 : ℂ) • (φS : H₀).1 := by
          have := congrArg Prod.fst hneg; rw [Prod.fst_neg] at this; rw [this, neg_one_smul]
        have hsm := ouRep_smul_of_mem ha₀ (-1 : ℂ) hfm1 (e1 ▸ hfm1') hxpos.le
        simpa [e1] using hsm
      have h2 : ouRep ha₀ (φS_re : H₀).2 x = -ouRep ha₀ (φS : H₀).2 x := by
        have e2 : (φS_re : H₀).2 = (-1 : ℂ) • (φS : H₀).2 := by
          have := congrArg Prod.snd hneg; rw [Prod.snd_neg] at this; rw [this, neg_one_smul]
        have hsm := ouRep_smul_of_mem ha₀ (-1 : ℂ) hfm2 (e2 ▸ hfm2') hxpos.le
        simpa [e2] using hsm
      simp only [Wave2.reactionDerivFactor, h1, h2]; ring
  obtain ⟨BφS, hBφS_ae, hBφS_n⟩ := hB_S_ex
  have hBφA_ae : (hmemA_re.toLp _ : ℝ → ℂ) =ᵐ[ouMeasure a₀] Wave2.reactionDerivFactor K K' ν β₀
      (ouRep ha₀ (φA : H₀).1) (ouRep ha₀ (φA : H₀).2) := by
    have hsub : φA_re = φA := Subtype.ext hφA_re_eq
    rw [← hsub]; exact hmemA_re.coeFn_toLp
  -- (3) Structured right action `𝓛̇ φ_i = g_i + C_r h_i`
  have hE_val : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ :=
    fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1
  have hR_val : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ :=
    fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2
  have hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β₀ :=
    fun ξ hξ => ((hFW_pt ξ hξ).2.contDiffAt
      (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero
  have ha_vel21 : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 21 / 10 :=
    abs_le.mpr ⟨by linarith only [hvel_ref.1], hvel_ref.2.1⟩
  have ha_vel3 : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 3 := ha_vel21.trans (by norm_num)
  have hμ_vel : |β₀ * deriv (ProfileC1.refMu K K' ν) β₀| ≤ 9 * Pr₀.μ := by
    rw [D_S.hPμ]; exact hvel_ref.2.2.1
  have hPr0E_eq : ∀ x > 0, Pr₀.E x = ProfileC1.refE K K' ν β₀ x := fun x hx => by
    rw [D_S.hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
  have hp24_26 : (a₀ + 1) ^ 24 ≤ (a₀ + 1) ^ 26 := pow_le_pow_right₀ hT1 (by norm_num)
  have hp2_26 : (a₀ + 1) ^ 2 ≤ (a₀ + 1) ^ 26 := pow_le_pow_right₀ hT1 (by norm_num)
  obtain ⟨gS, hS, hS_act, hS_gh⟩ := struct_right_action_at ha₀ hν0 hβ_asm_lt
    (mul_nonneg hCdil0 (pow_nonneg hT0.le 26)) (mul_nonneg hCcol0 (pow_nonneg hT0.le 26))
    hE_cd hR_cd hE_val hR_val hf_pos_ref hW_pt ha_vel3 hμ_vel hμ0.le hμ_le1 hPr0E_eq φS BφS
    (hdil_S.trans (mul_le_mul_of_nonneg_left hp24_26 hCdil0))
    (hφS_norm_le.trans (mul_le_mul_of_nonneg_left hp2_26 hCcol0)) hBφS_ae hBφS_n
  obtain ⟨gA, hA, hA_act, hA_gh⟩ := struct_right_action_at ha₀ hν0 hβ_asm_lt
    (mul_nonneg hCdil0 (pow_nonneg hT0.le 26)) (mul_nonneg hCcol0 (pow_nonneg hT0.le 26))
    hE_cd hR_cd hE_val hR_val hf_pos_ref hW_pt ha_vel3 hμ_vel hμ0.le hμ_le1 hPr0E_eq φA (hmemA_re.toLp _)
    (hdil_A.trans (mul_le_mul_of_nonneg_left hp24_26 hCdil0))
    (hφA_norm.trans (mul_le_mul_of_nonneg_left hp2_26 hCcol0)) hBφA_ae hBA_n
  have hS_gh_rhs : ‖gS‖ + ‖hS‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs :=
    hS_gh.trans_eq (by rw [hCrhs_eq, hkrhs_eq]; ring)
  have hA_gh_rhs : ‖gA‖ + ‖hA‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs :=
    hA_gh.trans_eq (by rw [hCrhs_eq, hkrhs_eq]; ring)
  -- Off-diagonal numerators: `‖ψS (Ld φ_j)‖ ≤ C_wn (a₀+1)^k_wn / Pstar a₀` and `‖ψA (Ld φ_j)‖ ≤ C_num (a₀+1)^k_num Pr₀.μ`
  have hwn_S_our : ‖ψS (β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φS))‖ ≤
      C_wn * (a₀ + 1) ^ k_wn / Pstar a₀ := by
    have h1 : ‖ψS_wn (β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φS_wn))‖ ≤
        C_wn * (a₀ + 1) ^ k_wn / Pstar a₀ := hwn_S
    have hψ_n : ∀ v, ‖ψS v‖ = ‖ψS_wn v‖ := fun v => by
      rcases hψS_wn_sign with rfl | rfl; rfl; simp only [neg_apply, norm_neg]
    rw [hψ_n]
    rcases hφS_wn_sign with hpos | hneg
    · have hsub : φS_wn = φS := Subtype.ext hpos; rwa [hsub] at h1
    · have hsub : Wave2.dom0OfDom ha₀ φS_wn = -Wave2.dom0OfDom ha₀ φS := by
        apply Wave2.dom0Incl_injective ha₀; simp only [Wave2.dom0Incl_dom0OfDom, map_neg, hneg]
      rwa [hsub, map_neg, smul_neg, map_neg, norm_neg] at h1
  have hwn_A_our : ‖ψS (β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φA))‖ ≤
      C_wn * (a₀ + 1) ^ k_wn / Pstar a₀ := by
    have hψ_n : ∀ v, ‖ψS v‖ = ‖ψS_wn v‖ := fun v => by
      rcases hψS_wn_sign with rfl | rfl; rfl; simp only [neg_apply, norm_neg]
    have hsub : φA_wn = φA := Subtype.ext hφA_wn_eq
    rw [hψ_n, ← hsub]; exact hwn_A
  -- Amplitude numerators via `amp_drift_pairing_at` + `amp_drift_poly_collapse` + `ampparamv4_lambda_num_at`
  have hnum_both : ‖ψA (β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φS))‖ ≤
        C_num * (a₀ + 1) ^ k_num * Pr₀.μ ∧
      ‖ψA (β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φA))‖ ≤
        C_num * (a₀ + 1) ^ k_num * Pr₀.μ := by
    have hPμ_v : P_var.μ = Pr₀.μ := hPμ_var.trans D_S.hPμ.symm
    have hPs_var_big : 160801 ≤ Ps_var := P_large hDir_var.ha hDir_var.hPa.1
    obtain ⟨hPs_xc_a', _, _, _, hPs_mu_raw⟩ := hA₀_var a₀ ha_var Ps_var hDir_var.hPa.1 hDir_var.hPa.2
    have hPs_xc_a : a₀ * (200 * Real.log Ps_var + 4) ≤ Ps_var :=
      hPs_xc_a'.trans (by nlinarith only [hν2, hPs_var_big])
    have hPs_mu : Ps_var ^ (-(3 : ℝ)) ≤ 10 ^ 5 * Pr₀.μ := by
      have h1 : Ps_var ^ (-(3 : ℝ)) ≤ Ps_var ^ (-(1 / ν)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs_var_big]) (by
          have : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
          linarith only [this])
      have h2 := hDir_var.hμ.1; rw [hPμ_v] at h2
      have h3 : Ps_var ^ (-(1 / ν)) ≤ 10 ^ 5 * Pr₀.μ := by linarith only [h2]
      exact h1.trans h3
    obtain ⟨hPd_xc_a', _, _, _, _⟩ := hA₀_var a₀ ha_var Pd_amp Hpd_amp.hPa.1 Hpd_amp.hPa.2
    have hPd_big : 160801 ≤ Pd_amp := P_large Hpd_amp.ha Hpd_amp.hPa.1
    have hPd_xc_a : a₀ * (200 * Real.log Pd_amp + 4) ≤ Pd_amp :=
      hPd_xc_a'.trans (by nlinarith only [hν2, hPd_big])
    have hrep_ψA : ∀ g : H₀, ψA g = inner ℂ (wu_amp : Lp ℂ 2 (ouMeasure a₀)) g.1 +
        inner ℂ (wv_amp : Lp ℂ 2 (ouMeasure a₀)) g.2 := fun g => by rw [← hψA_amp_eq]; exact hDA_amp.hrep g
    have hp130 : (a₀ + 1) ^ 130 ≤ (a₀ + 1) ^ 260 := pow_le_pow_right₀ hT1 (by norm_num)
    have hJu_cold' : ∀ x ∈ Icc 0 (stripX Pd_amp (-(100 * Real.log Pd_amp))),
        gw a₀ x * |(ouRep ha₀ (wu_amp : Lp ℂ 2 (ouMeasure a₀)) x).re -
          (ouRep ha₀ (wu_amp : Lp ℂ 2 (ouMeasure a₀)) 0).re *
            (asmF K K' β₀ ν (mZero K K' β₀ ν) x / asmF K K' β₀ ν (mZero K K' β₀ ν) 0) /
            hRat a₀ ν x| ≤ Kp * (a₀ + 1) ^ 260 * Pr₀.μ := fun x hx => by
      rw [D_S.hPμ]
      exact (hJu_cold_amp x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp130 hKp0) hμ_pos_core.le)
    have hDir_v : DirectHyp a₀ ν Pr₀.μ Ps_var innerC0 Cq_var P_var.E P_var.F
        (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν)) := by
      rwa [hPμ_v] at hDir_var
    have h3cube : (3 : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
      rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hS_hotu'_2 : ∫ x in Ioi (xof Ps_var innerC0 (K_h_v * Real.log Ps_var)),
        gw a₀ x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha₀ (φS_var : H₀).1 x‖ ≤
        (27 * C_h_v * (a₀ + 1) ^ 22) * Ps_var ^ (-(3 : ℝ)) := by
      have h := hS_hotu'.2; rwa [h3cube] at h
    have hA_hotu'_2 : ∫ x in Ioi (xof Ps_var innerC0 (K_h_v * Real.log Ps_var)),
        gw a₀ x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha₀ (φA_var : H₀).1 x‖ ≤
        (27 * C_h_v * (a₀ + 1) ^ 22) * Ps_var ^ (-(3 : ℝ)) := by
      have h := hA_hotu'.2; rwa [h3cube] at h
    have hPdrS := amp_drift_pairing_at (K_h := K_h_v)
      (N_c := Kp * (a₀ + 1) ^ 65) (N_J := Kp * (a₀ + 1) ^ 260)
      (N_tv := C_tv2 * (a₀ + 1) ^ 28) (N_nat := C_nat * (a₀ + 1) ^ 35)
      (N_hot := 27 * C_h_v * (a₀ + 1) ^ 22) (N_v := C_v1 * (a₀ + 1) ^ 29)
      ha₀ ha800 hν1 hν2 hDir_v Hpd_amp.hm1.2 hPd_big hPd_xc_a hPs_xc_a' hPs_mu_raw hμ0
      (mul_nonneg hKp0 (pow_nonneg hT0.le 65)) (mul_nonneg hKp0 (pow_nonneg hT0.le 260))
      (mul_nonneg hCtv20 (pow_nonneg hT0.le 28)) (mul_nonneg hCnat0 (pow_nonneg hT0.le 35))
      (mul_nonneg (mul_nonneg (by norm_num) hChv0) (pow_nonneg hT0.le 22)) (mul_nonneg hCv10 (pow_nonneg hT0.le 29))
      (xi_minus_facts hDir_v).1 (xi_minus_le_one hDir_v).1
      (xi_minus_facts Hpd_amp).1 (xi_minus_le_one Hpd_amp).1 hxh1_v hxh2_v
      ψA wu_amp wv_amp hrep_ψA hDA_amp.hwu hDA_amp.hwv rfl ⟨hc_pos_amp.le, hc_hi_amp⟩
      hJu_cold' (fun x hx => by rw [D_S.hPμ]; exact hJu_hot_amp x hx)
      (fun x hx => by rw [D_S.hPμ]; exact hwv_cold_amp x hx)
      (fun x hx => by rw [D_S.hPμ]; exact hwv_hot_amp x hx)
      φS_var (fun x hx => by rw [← hPμ_v]; exact hS_nat x hx) hS_tv2
      ⟨hS_hotu'.1, hS_hotu'_2⟩ hS_tvv
    have hPdrA := amp_drift_pairing_at (K_h := K_h_v)
      (N_c := Kp * (a₀ + 1) ^ 65) (N_J := Kp * (a₀ + 1) ^ 260)
      (N_tv := C_tv2 * (a₀ + 1) ^ 28) (N_nat := C_nat * (a₀ + 1) ^ 35)
      (N_hot := 27 * C_h_v * (a₀ + 1) ^ 22) (N_v := C_v1 * (a₀ + 1) ^ 29)
      ha₀ ha800 hν1 hν2 hDir_v Hpd_amp.hm1.2 hPd_big hPd_xc_a hPs_xc_a' hPs_mu_raw hμ0
      (mul_nonneg hKp0 (pow_nonneg hT0.le 65)) (mul_nonneg hKp0 (pow_nonneg hT0.le 260))
      (mul_nonneg hCtv20 (pow_nonneg hT0.le 28)) (mul_nonneg hCnat0 (pow_nonneg hT0.le 35))
      (mul_nonneg (mul_nonneg (by norm_num) hChv0) (pow_nonneg hT0.le 22)) (mul_nonneg hCv10 (pow_nonneg hT0.le 29))
      (xi_minus_facts hDir_v).1 (xi_minus_le_one hDir_v).1
      (xi_minus_facts Hpd_amp).1 (xi_minus_le_one Hpd_amp).1 hxh1_v hxh2_v
      ψA wu_amp wv_amp hrep_ψA hDA_amp.hwu hDA_amp.hwv rfl ⟨hc_pos_amp.le, hc_hi_amp⟩
      hJu_cold' (fun x hx => by rw [D_S.hPμ]; exact hJu_hot_amp x hx)
      (fun x hx => by rw [D_S.hPμ]; exact hwv_cold_amp x hx)
      (fun x hx => by rw [D_S.hPμ]; exact hwv_hot_amp x hx)
      φA_var (fun x hx => by rw [← hPμ_v]; exact hA_nat x hx) hA_tv2
      ⟨hA_hotu'.1, hA_hotu'_2⟩ hA_tvv
    have hBdr_le := Wave2.amp_drift_poly_collapse ha₀ hKp0 hCnat0 hCtv20 hChv0 hCv10
    have hdrS : ‖ψA (Wave2.dom0Dil ha₀ (Wave2.dom0OfDom ha₀ φS))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
      have h1 : ‖ψA (Wave2.dom0Dil ha₀ (Wave2.dom0OfDom ha₀ φS_var))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
        rw [hCdr_eq]; exact hPdrS.2.2.2.trans (mul_le_mul_of_nonneg_right hBdr_le hμ0.le)
      rcases hφS_var_sign with hpos | hneg
      · have hsub : φS_var = φS := Subtype.ext hpos; rwa [hsub] at h1
      · have hsub : Wave2.dom0OfDom ha₀ φS_var = -Wave2.dom0OfDom ha₀ φS := by
          apply Wave2.dom0Incl_injective ha₀; simp only [Wave2.dom0Incl_dom0OfDom, map_neg, hneg]
        rwa [hsub, map_neg, map_neg, norm_neg] at h1
    have hdrA : ‖ψA (Wave2.dom0Dil ha₀ (Wave2.dom0OfDom ha₀ φA))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
      have hsub : φA_var = φA := Subtype.ext hφA_var_eq
      rw [← hsub, hCdr_eq]; exact hPdrA.2.2.2.trans (mul_le_mul_of_nonneg_right hBdr_le hμ0.le)
    obtain ⟨hint_burn, hbd_burn⟩ := hburn β₀ hβ_burn ha_amp P_amp lamA_amp φA_amp ψA_amp wu_amp wv_amp
      hDA_amp hψA_amp_n hlamA_amp_b
    have hPampE_eq : ∀ x > 0, P_amp.E x = ProfileC1.refE K K' ν β₀ x := fun x hx => by
      rw [hDA_amp.hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
    have hbd_burn' : ∫ x in Ioi 0, gw a₀ x * P_amp.E x *
        (-(ouRep ha₀ (wu_amp : Lp ℂ 2 (ouMeasure a₀)) x).re +
          ν⁻¹ * (ouRep ha₀ (wv_amp : Lp ℂ 2 (ouMeasure a₀)) x).re) ^ 2 ≤
        Kb * (a₀ + 1) ^ k_b * Pr₀.μ ^ 2 := by rw [D_S.hPμ]; exact hbd_burn
    constructor
    · rw [hCnum_eq, hknum_eq]
      exact Wave2.ampparamv4_lambda_num_at ha₀ hν0 hμ0.le hKN0 hCdr0 hCR0 hβ_asm_lt hE_cd hR_cd
        hE_val hR_val hf_pos_ref hW_pt ha_vel21 hμ_vel hPampE_eq hDA_amp.hwu hDA_amp.hwv hrep_ψA
        (by rw [← hψA_amp_eq]; exact hψA_amp_n) hint_burn hbd_burn' φS BφS
        (by rw [← hCcol_eq]; exact hφS_norm_le) hdrS hBφS_ae hBφS_n
    · rw [hCnum_eq, hknum_eq]
      exact Wave2.ampparamv4_lambda_num_at ha₀ hν0 hμ0.le hKN0 hCdr0 hCR0 hβ_asm_lt hE_cd hR_cd
        hE_val hR_val hf_pos_ref hW_pt ha_vel21 hμ_vel hPampE_eq hDA_amp.hwu hDA_amp.hwv hrep_ψA
        (by rw [← hψA_amp_eq]; exact hψA_amp_n) hint_burn hbd_burn' φA (hmemA_re.toLp _)
        (by rw [← hCcol_eq]; exact hφA_norm) hdrA hBφA_ae hBA_n
  -- Gap lower bound `a₀^4 / (2 * (1 - ν) * Ps_f) ≤ |lamS - lamA|`
  have hgap_inv : ‖((lamS : ℂ) - (lamA : ℂ))⁻¹‖ ≤ 2 * (1 - ν) * Ps_f / a₀ ^ 4 := by
    have has_s : |lamS * ((1 - ν) * Ps_f / a₀ ^ 4) + 1| ≤ 1 / 2 := by rw [← hlamS_f_eq]; exact hlamS_f_as
    have hlow : 1 / 2 ≤ (-lamS) * ((1 - ν) * Ps_f / a₀ ^ 4) := by linarith only [(abs_le.mp has_s).2]
    have hpos_den : 0 < 2 * (1 - ν) * Ps_f / a₀ ^ 4 :=
      div_pos (mul_pos (mul_pos two_pos h1mν) hPs_f_pos) (pow_pos ha₀ 4)
    have h1 : a₀ ^ 4 / (2 * (1 - ν) * Ps_f) ≤ -lamS := by
      rw [div_le_iff₀ (mul_pos (mul_pos two_pos h1mν) hPs_f_pos)]
      have hmul := mul_le_mul_of_nonneg_right hlow (pow_pos ha₀ 4).le
      have heq : (-lamS) * ((1 - ν) * Ps_f / a₀ ^ 4) * a₀ ^ 4 = (-lamS) * ((1 - ν) * Ps_f) := by
        field_simp [ha₀.ne']
      linarith only [hmul, heq]
    have hdiff : a₀ ^ 4 / (2 * (1 - ν) * Ps_f) ≤ |lamS - lamA| := by
      rw [abs_of_neg (by linarith only [hlamS_neg, hlamA_pos])]; linarith only [h1, hlamA_pos]
    rw [norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hpos_l : 0 < a₀ ^ 4 / (2 * (1 - ν) * Ps_f) :=
      div_pos (pow_pos ha₀ 4) (mul_pos (mul_pos two_pos h1mν) hPs_f_pos)
    calc |lamS - lamA|⁻¹ ≤ (a₀ ^ 4 / (2 * (1 - ν) * Ps_f))⁻¹ := inv_anti₀ hpos_l hdiff
      _ = 2 * (1 - ν) * Ps_f / a₀ ^ 4 := inv_div _ _
  have hgap_inv_rev : ‖((lamA : ℂ) - (lamS : ℂ))⁻¹‖ ≤ 2 * (1 - ν) * Ps_f / a₀ ^ 4 := by
    rw [← neg_sub (lamS : ℂ) (lamA : ℂ), inv_neg, norm_neg]; exact hgap_inv
  have hPs_f_Pstar : Ps_f / Pstar a₀ ≤ 120 * a₀ ^ 2 := by
    have hPst_pos : 0 < Pstar a₀ := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha₀) (Real.exp_pos _)) (Pstar_bounds ha1).1
    rw [div_le_iff₀ hPst_pos]
    have h1 : Ps_f ≤ 120 * a₀ ^ 2 * Real.exp (a₀ / 2) := by
      have h := mul_le_mul_of_nonneg_right hDir_f.hm1.2 (Real.exp_pos (a₀ / 2)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h; exact h
    have hsq1 : 1 ≤ Real.sqrt a₀ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    calc Ps_f ≤ 120 * a₀ ^ 2 * (1 * Real.exp (a₀ / 2)) := by simpa only [one_mul] using h1
      _ ≤ 120 * a₀ ^ 2 * (Real.sqrt a₀ * Real.exp (a₀ / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le)
            (mul_nonneg (by norm_num) (sq_nonneg _))
      _ ≤ 120 * a₀ ^ 2 * Pstar a₀ :=
          mul_le_mul_of_nonneg_left (Pstar_bounds ha1).1 (mul_nonneg (by norm_num) (sq_nonneg _))
  -- Apply `proj_deriv_four_blocks_at` to BOTH `Pi_s` and `Pi_a`!
  let Ld_op : Wave2.dom0Submodule ha₀ →L[ℂ] H₀ := β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀
  let Pi_s : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha₀).comp (Pi_s_dom t)
  let Pi_a : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha₀).comp (Pi_amp_dom t)
  have hPis_d_eq : deriv Pi_s β₀ = (2 * π * I : ℂ)⁻¹ •
      ∮ z in C(c_s, r_s), R₀ z * relComp R₀ (Kd_op β₀) z₀ z := hPis_deriv.deriv
  have hPia_d_eq : deriv Pi_a β₀ = (2 * π * I : ℂ)⁻¹ •
      ∮ z in C(c_a, r_a), R₀ z * relComp R₀ (Kd_op β₀) z₀ z := hPia_deriv.deriv
  have hblk_s := proj_deriv_four_blocks_at Pr₀ ha₀ hν1 hν2 hr₀ hr_s HR₀ hU₀ hR₀d hcpt₀ hz₀ hS0 hSs
    hcs_ball hlamS_in_s hlamA_not_cs hPic_split hPis_rank1 hPia_rank1 D_S.hφe D_A.hφe
    D_S.hψe D_A.hψe D_S.hψ1 (Ld := Ld_op) (ψi_Ld := ψS_Ld) (fun w => (hψS_Ld w).symm)
    (Pi_d := β₀ • deriv Pi_s β₀) (by rw [hPis_d_eq]; exact hPis_idem_d)
    (fun g => by rw [hPis_d_eq]; exact hPis_int g)
  have hblk_a := proj_deriv_four_blocks_at Pr₀ ha₀ hν1 hν2 hr₀ hr_a HR₀ hU₀ hR₀d hcpt₀ hz₀ hS0 hSa
    hca_ball hlamA_in_a hlamS_not_ca (by rw [hPic_split, add_comm]) hPia_rank1 hPis_rank1 D_A.hφe D_S.hφe
    D_A.hψe D_S.hψe D_A.hψ1 (Ld := Ld_op) (ψi_Ld := ψA_Ld) (fun w => (hψA_Ld w).symm)
    (Pi_d := β₀ • deriv Pi_a β₀) (by rw [hPia_d_eq]; exact hPia_idem_d)
    (fun g => by rw [hPia_d_eq]; exact hPia_int g)
  -- Helper: bound `‖R_c z (g + burnSource h)‖ ≤ C_red * C_rhs * (a₀ + 1)^(k_red + k_rhs)`
  have hRc_rhs : ∀ {z : ℂ} {g : H₀} {h : Lp ℂ 2 (ouMeasure a₀)},
      z ∈ closedBall (0 : ℂ) (r₀ / 2) → ‖g‖ + ‖h‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs →
      ‖cauchyRes R₀ 0 r₀ z (g + R10.burnSource ν Pr₀ h)‖ ≤ C_red * C_rhs * (a₀ + 1) ^ (k_red + k_rhs) := by
    intro z g h hz hgh
    obtain ⟨hRc_n, hRc_b⟩ := hRc_bds z hz
    have ha_neg : a₀ ^ (-(1 / 2 : ℝ)) ≤ (a₀ + 1) ^ k_red :=
      (Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)).trans (one_le_pow₀ hT1)
    rw [map_add]
    calc ‖cauchyRes R₀ 0 r₀ z g + cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)‖
        ≤ ‖cauchyRes R₀ 0 r₀ z g‖ + ‖cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)‖ := norm_add_le _ _
      _ ≤ ‖cauchyRes R₀ 0 r₀ z‖ * ‖g‖ + C_red * a₀ ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
          add_le_add ((cauchyRes R₀ 0 r₀ z).le_opNorm g) (hRc_b h)
      _ ≤ (C_red * (a₀ + 1) ^ k_red) * ‖g‖ + (C_red * (a₀ + 1) ^ k_red) * ‖h‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hRc_n (norm_nonneg g))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_neg hCred0) (norm_nonneg h))
      _ = C_red * (a₀ + 1) ^ k_red * (‖g‖ + ‖h‖) := by ring
      _ ≤ C_red * (a₀ + 1) ^ k_red * (C_rhs * (a₀ + 1) ^ k_rhs) :=
          mul_le_mul_of_nonneg_left hgh (mul_nonneg hCred0 (pow_nonneg hT0.le k_red))
      _ = C_red * C_rhs * ((a₀ + 1) ^ k_red * (a₀ + 1) ^ k_rhs) := by ring
      _ = C_red * C_rhs * (a₀ + 1) ^ (k_red + k_rhs) := by rw [← pow_add]
  -- Helper: gap * weak numerator and gap * amp numerator
  have hgap_wn : ∀ {v : H₀}, ‖ψS v‖ ≤ C_wn * (a₀ + 1) ^ k_wn / Pstar a₀ →
      (2 * (1 - ν) * Ps_f / a₀ ^ 4) * ‖ψS v‖ ≤ C_g * C_wn * (a₀ + 1) ^ k_wn := fun {v} hv => by
    have hPst_pos : 0 < Pstar a₀ := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha₀) (Real.exp_pos _)) (Pstar_bounds ha1).1
    have hmul : (2 * (1 - ν) * Ps_f / a₀ ^ 4) * (C_wn * (a₀ + 1) ^ k_wn / Pstar a₀) =
        2 * (1 - ν) * (Ps_f / Pstar a₀) * C_wn * (a₀ + 1) ^ k_wn / a₀ ^ 4 := by ring
    have ha24 : a₀ ^ 2 / a₀ ^ 4 ≤ 1 := by
      rw [div_le_one (pow_pos ha₀ 4)]; exact pow_le_pow_right₀ ha1 (by norm_num)
    calc (2 * (1 - ν) * Ps_f / a₀ ^ 4) * ‖ψS v‖
        ≤ (2 * (1 - ν) * Ps_f / a₀ ^ 4) * (C_wn * (a₀ + 1) ^ k_wn / Pstar a₀) :=
          mul_le_mul_of_nonneg_left hv (div_nonneg (mul_nonneg (mul_nonneg zero_le_two h1mν.le) hPs_f_pos.le) (pow_nonneg ha₀.le 4))
      _ = 2 * (1 - ν) * (Ps_f / Pstar a₀) * C_wn * (a₀ + 1) ^ k_wn / a₀ ^ 4 := hmul
      _ ≤ 2 * (1 - ν) * (120 * a₀ ^ 2) * C_wn * (a₀ + 1) ^ k_wn / a₀ ^ 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPs_f_Pstar (mul_nonneg zero_le_two h1mν.le)) hCwn0)
              (pow_nonneg hT0.le k_wn)) (pow_nonneg ha₀.le 4)
      _ = C_g * C_wn * (a₀ + 1) ^ k_wn * (a₀ ^ 2 / a₀ ^ 4) := by rw [hCg_eq]; ring
      _ ≤ C_g * C_wn * (a₀ + 1) ^ k_wn * 1 :=
          mul_le_mul_of_nonneg_left ha24 (mul_nonneg (mul_nonneg hCg0 hCwn0) (pow_nonneg hT0.le k_wn))
      _ = C_g * C_wn * (a₀ + 1) ^ k_wn := mul_one _
  have hgap_num : ∀ {v : H₀}, ‖ψA v‖ ≤ C_num * (a₀ + 1) ^ k_num * Pr₀.μ →
      (2 * (1 - ν) * Ps_f / a₀ ^ 4) * ‖ψA v‖ ≤ C_g * C_num * (a₀ + 1) ^ k_num := fun {v} hv => by
    have ha41 : (1 : ℝ) ≤ a₀ ^ 4 := one_le_pow₀ ha1
    calc (2 * (1 - ν) * Ps_f / a₀ ^ 4) * ‖ψA v‖
        ≤ (2 * (1 - ν) * Ps_f / a₀ ^ 4) * (C_num * (a₀ + 1) ^ k_num * Pr₀.μ) :=
          mul_le_mul_of_nonneg_left hv (div_nonneg (mul_nonneg (mul_nonneg zero_le_two h1mν.le) hPs_f_pos.le) (pow_nonneg ha₀.le 4))
      _ = 2 * (1 - ν) * (Pr₀.μ * Ps_f) * C_num * (a₀ + 1) ^ k_num / a₀ ^ 4 := by ring
      _ ≤ 2 * (1 - ν) * 120 * C_num * (a₀ + 1) ^ k_num / a₀ ^ 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hμ_Ps_f (mul_nonneg zero_le_two h1mν.le)) hCnum0)
              (pow_nonneg hT0.le k_num)) (pow_nonneg ha₀.le 4)
      _ = C_g * C_num * (a₀ + 1) ^ k_num / a₀ ^ 4 := by rw [hCg_eq]
      _ ≤ C_g * C_num * (a₀ + 1) ^ k_num :=
          div_le_self (mul_nonneg (mul_nonneg hCg0 hCnum0) (pow_nonneg hT0.le k_num)) ha41
  -- Exponent comparisons into `k_proj`
  have hp_b1 : (a₀ + 1) ^ (k_left + k_red + k_rhs) ≤ (a₀ + 1) ^ k_proj :=
    pow_le_pow_right₀ hT1 (by rw [hkproj_eq]; exact (le_max_left _ _).trans (le_max_left _ _))
  have hp_b3 : (a₀ + 1) ^ (k_left + k_red + 2) ≤ (a₀ + 1) ^ k_proj :=
    pow_le_pow_right₀ hT1 (by rw [hkproj_eq]; exact (le_max_right _ _).trans (le_max_left _ _))
  have hp_wn : (a₀ + 1) ^ (k_wn + k_left + 2) ≤ (a₀ + 1) ^ k_proj :=
    pow_le_pow_right₀ hT1 (by rw [hkproj_eq]; exact (le_max_left _ _).trans (le_max_right _ _))
  have hp_num : (a₀ + 1) ^ (k_num + k_left + 2) ≤ (a₀ + 1) ^ k_proj :=
    pow_le_pow_right₀ hT1 (by rw [hkproj_eq]; exact (le_max_right _ _).trans (le_max_right _ _))
  have hp_left : (a₀ + 1) ^ k_left ≤ (a₀ + 1) ^ k_proj :=
    pow_le_pow_right₀ hT1 (by
      rw [hkproj_eq]
      exact (Nat.le_add_right k_left k_red).trans
        ((Nat.le_add_right _ k_rhs).trans ((le_max_left _ _).trans (le_max_left _ _))))
  -- Bound `‖β₀ • deriv Pi_s β₀‖` via `hblk_s.2.2.2.2`
  have hPis_bd : ‖β₀ • deriv Pi_s β₀‖ ≤
      (C_left * (C_red * C_rhs) + C_g * C_num * C_left * C_col +
        C_left * C_red * C_col + C_g * C_wn * C_left * C_col) * (a₀ + 1) ^ k_proj := by
    have h1 := hblk_s.2.2.2.2
      (B₁ := C_left * (C_red * C_rhs) * (a₀ + 1) ^ k_proj)
      (B₂ := C_g * C_num * C_left * C_col * (a₀ + 1) ^ k_proj)
      (B₃ := C_left * C_red * C_col * (a₀ + 1) ^ k_proj)
      (B₄ := C_g * C_wn * C_left * C_col * (a₀ + 1) ^ k_proj)
      (mul_nonneg (mul_nonneg hCleft0 (mul_nonneg hCred0 hCrhs0)) (pow_nonneg hT0.le k_proj))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCnum0) hCleft0) hCcol0) (pow_nonneg hT0.le k_proj))
      (mul_nonneg (mul_nonneg (mul_nonneg hCleft0 hCred0) hCcol0) (pow_nonneg hT0.le k_proj))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCwn0) hCleft0) hCcol0) (pow_nonneg hT0.le k_proj))
      (by
        have hr := hRc_rhs hlamS_half hS_gh_rhs
        rw [show Ld_op (Wave2.dom0OfDom ha₀ φS) = gS + R10.burnSource ν Pr₀ hS from hS_act]
        calc ‖ψS‖ * ‖cauchyRes R₀ 0 r₀ (lamS : ℂ) (gS + R10.burnSource ν Pr₀ hS)‖
            ≤ (C_left * (a₀ + 1) ^ k_left) * (C_red * C_rhs * (a₀ + 1) ^ (k_red + k_rhs)) :=
              mul_le_mul hψSn hr (norm_nonneg _) (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left))
          _ = C_left * (C_red * C_rhs) * ((a₀ + 1) ^ k_left * (a₀ + 1) ^ (k_red + k_rhs)) := by ring
          _ = C_left * (C_red * C_rhs) * (a₀ + 1) ^ (k_left + k_red + k_rhs) := by
              rw [← pow_add, ← add_assoc]
          _ ≤ C_left * (C_red * C_rhs) * (a₀ + 1) ^ k_proj :=
              mul_le_mul_of_nonneg_left hp_b1 (mul_nonneg hCleft0 (mul_nonneg hCred0 hCrhs0)))
      (by
        have hga : ‖((lamS : ℂ) - (lamA : ℂ))⁻¹‖ * ‖ψA (Ld_op (Wave2.dom0OfDom ha₀ φS))‖ ≤
            C_g * C_num * (a₀ + 1) ^ k_num :=
          (mul_le_mul_of_nonneg_right hgap_inv (norm_nonneg _)).trans (hgap_num hnum_both.1)
        calc ‖((lamS : ℂ) - (lamA : ℂ))⁻¹‖ * ‖ψA (Ld_op (Wave2.dom0OfDom ha₀ φS))‖ * ‖ψS‖ * ‖(φA : H₀)‖
            ≤ (C_g * C_num * (a₀ + 1) ^ k_num) * (C_left * (a₀ + 1) ^ k_left) * (C_col * (a₀ + 1) ^ 2) :=
              mul_le_mul (mul_le_mul hga hψSn (norm_nonneg _) (mul_nonneg (mul_nonneg hCg0 hCnum0) (pow_nonneg hT0.le k_num)))
                hφA_norm (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCnum0) (pow_nonneg hT0.le k_num)) (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left)))
          _ = C_g * C_num * C_left * C_col * ((a₀ + 1) ^ k_num * (a₀ + 1) ^ k_left * (a₀ + 1) ^ 2) := by ring
          _ = C_g * C_num * C_left * C_col * (a₀ + 1) ^ (k_num + k_left + 2) := by rw [← pow_add, ← pow_add]
          _ ≤ C_g * C_num * C_left * C_col * (a₀ + 1) ^ k_proj :=
              mul_le_mul_of_nonneg_left hp_num (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCnum0) hCleft0) hCcol0))
      (by
        calc ‖ψS_Ld‖ * ‖cauchyRes R₀ 0 r₀ (lamS : ℂ)‖ * ‖(φS : H₀)‖
            ≤ (C_left * (a₀ + 1) ^ k_left) * (C_red * (a₀ + 1) ^ k_red) * (C_col * (a₀ + 1) ^ 2) :=
              mul_le_mul (mul_le_mul hψSLd_n (hRc_bds (lamS : ℂ) hlamS_half).1 (norm_nonneg _)
                (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left))) hφS_norm_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left)) (mul_nonneg hCred0 (pow_nonneg hT0.le k_red)))
          _ = C_left * C_red * C_col * ((a₀ + 1) ^ k_left * (a₀ + 1) ^ k_red * (a₀ + 1) ^ 2) := by ring
          _ = C_left * C_red * C_col * (a₀ + 1) ^ (k_left + k_red + 2) := by rw [← pow_add, ← pow_add]
          _ ≤ C_left * C_red * C_col * (a₀ + 1) ^ k_proj :=
              mul_le_mul_of_nonneg_left hp_b3 (mul_nonneg (mul_nonneg hCleft0 hCred0) hCcol0))
      (by
        have hgw : ‖((lamS : ℂ) - (lamA : ℂ))⁻¹‖ * ‖ψS (Ld_op (Wave2.dom0OfDom ha₀ φA))‖ ≤
            C_g * C_wn * (a₀ + 1) ^ k_wn :=
          (mul_le_mul_of_nonneg_right hgap_inv (norm_nonneg _)).trans (hgap_wn hwn_A_our)
        calc ‖((lamS : ℂ) - (lamA : ℂ))⁻¹‖ * ‖ψS (Ld_op (Wave2.dom0OfDom ha₀ φA))‖ * ‖ψA‖ * ‖(φS : H₀)‖
            ≤ (C_g * C_wn * (a₀ + 1) ^ k_wn) * (C_left * (a₀ + 1) ^ k_left) * (C_col * (a₀ + 1) ^ 2) :=
              mul_le_mul (mul_le_mul hgw hψAn (norm_nonneg _) (mul_nonneg (mul_nonneg hCg0 hCwn0) (pow_nonneg hT0.le k_wn)))
                hφS_norm_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCwn0) (pow_nonneg hT0.le k_wn)) (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left)))
          _ = C_g * C_wn * C_left * C_col * ((a₀ + 1) ^ k_wn * (a₀ + 1) ^ k_left * (a₀ + 1) ^ 2) := by ring
          _ = C_g * C_wn * C_left * C_col * (a₀ + 1) ^ (k_wn + k_left + 2) := by rw [← pow_add, ← pow_add]
          _ ≤ C_g * C_wn * C_left * C_col * (a₀ + 1) ^ k_proj :=
              mul_le_mul_of_nonneg_left hp_wn (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCwn0) hCleft0) hCcol0))
    exact h1.trans_eq (by ring)
  -- Bound `‖β₀ • deriv Pi_a β₀‖` via `hblk_a.2.2.2.2`
  have hPia_bd : ‖β₀ • deriv Pi_a β₀‖ ≤
      (C_left * (C_red * C_rhs) + C_g * C_wn * C_left * C_col +
        C_left * C_red * C_col + C_g * C_num * C_left * C_col) * (a₀ + 1) ^ k_proj := by
    have h1 := hblk_a.2.2.2.2
      (B₁ := C_left * (C_red * C_rhs) * (a₀ + 1) ^ k_proj)
      (B₂ := C_g * C_wn * C_left * C_col * (a₀ + 1) ^ k_proj)
      (B₃ := C_left * C_red * C_col * (a₀ + 1) ^ k_proj)
      (B₄ := C_g * C_num * C_left * C_col * (a₀ + 1) ^ k_proj)
      (mul_nonneg (mul_nonneg hCleft0 (mul_nonneg hCred0 hCrhs0)) (pow_nonneg hT0.le k_proj))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCwn0) hCleft0) hCcol0) (pow_nonneg hT0.le k_proj))
      (mul_nonneg (mul_nonneg (mul_nonneg hCleft0 hCred0) hCcol0) (pow_nonneg hT0.le k_proj))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCnum0) hCleft0) hCcol0) (pow_nonneg hT0.le k_proj))
      (by
        have hr := hRc_rhs hlamA_half hA_gh_rhs
        rw [show Ld_op (Wave2.dom0OfDom ha₀ φA) = gA + R10.burnSource ν Pr₀ hA from hA_act]
        calc ‖ψA‖ * ‖cauchyRes R₀ 0 r₀ (lamA : ℂ) (gA + R10.burnSource ν Pr₀ hA)‖
            ≤ (C_left * (a₀ + 1) ^ k_left) * (C_red * C_rhs * (a₀ + 1) ^ (k_red + k_rhs)) :=
              mul_le_mul hψAn hr (norm_nonneg _) (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left))
          _ = C_left * (C_red * C_rhs) * ((a₀ + 1) ^ k_left * (a₀ + 1) ^ (k_red + k_rhs)) := by ring
          _ = C_left * (C_red * C_rhs) * (a₀ + 1) ^ (k_left + k_red + k_rhs) := by
              rw [← pow_add, ← add_assoc]
          _ ≤ C_left * (C_red * C_rhs) * (a₀ + 1) ^ k_proj :=
              mul_le_mul_of_nonneg_left hp_b1 (mul_nonneg hCleft0 (mul_nonneg hCred0 hCrhs0)))
      (by
        have hgw : ‖((lamA : ℂ) - (lamS : ℂ))⁻¹‖ * ‖ψS (Ld_op (Wave2.dom0OfDom ha₀ φA))‖ ≤
            C_g * C_wn * (a₀ + 1) ^ k_wn :=
          (mul_le_mul_of_nonneg_right hgap_inv_rev (norm_nonneg _)).trans (hgap_wn hwn_A_our)
        calc ‖((lamA : ℂ) - (lamS : ℂ))⁻¹‖ * ‖ψS (Ld_op (Wave2.dom0OfDom ha₀ φA))‖ * ‖ψA‖ * ‖(φS : H₀)‖
            ≤ (C_g * C_wn * (a₀ + 1) ^ k_wn) * (C_left * (a₀ + 1) ^ k_left) * (C_col * (a₀ + 1) ^ 2) :=
              mul_le_mul (mul_le_mul hgw hψAn (norm_nonneg _) (mul_nonneg (mul_nonneg hCg0 hCwn0) (pow_nonneg hT0.le k_wn)))
                hφS_norm_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCwn0) (pow_nonneg hT0.le k_wn)) (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left)))
          _ = C_g * C_wn * C_left * C_col * ((a₀ + 1) ^ k_wn * (a₀ + 1) ^ k_left * (a₀ + 1) ^ 2) := by ring
          _ = C_g * C_wn * C_left * C_col * (a₀ + 1) ^ (k_wn + k_left + 2) := by rw [← pow_add, ← pow_add]
          _ ≤ C_g * C_wn * C_left * C_col * (a₀ + 1) ^ k_proj :=
              mul_le_mul_of_nonneg_left hp_wn (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCwn0) hCleft0) hCcol0))
      (by
        calc ‖ψA_Ld‖ * ‖cauchyRes R₀ 0 r₀ (lamA : ℂ)‖ * ‖(φA : H₀)‖
            ≤ (C_left * (a₀ + 1) ^ k_left) * (C_red * (a₀ + 1) ^ k_red) * (C_col * (a₀ + 1) ^ 2) :=
              mul_le_mul (mul_le_mul hψALd_n (hRc_bds (lamA : ℂ) hlamA_half).1 (norm_nonneg _)
                (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left))) hφA_norm (norm_nonneg _)
                (mul_nonneg (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left)) (mul_nonneg hCred0 (pow_nonneg hT0.le k_red)))
          _ = C_left * C_red * C_col * ((a₀ + 1) ^ k_left * (a₀ + 1) ^ k_red * (a₀ + 1) ^ 2) := by ring
          _ = C_left * C_red * C_col * (a₀ + 1) ^ (k_left + k_red + 2) := by rw [← pow_add, ← pow_add]
          _ ≤ C_left * C_red * C_col * (a₀ + 1) ^ k_proj :=
              mul_le_mul_of_nonneg_left hp_b3 (mul_nonneg (mul_nonneg hCleft0 hCred0) hCcol0))
      (by
        have hga : ‖((lamA : ℂ) - (lamS : ℂ))⁻¹‖ * ‖ψA (Ld_op (Wave2.dom0OfDom ha₀ φS))‖ ≤
            C_g * C_num * (a₀ + 1) ^ k_num :=
          (mul_le_mul_of_nonneg_right hgap_inv_rev (norm_nonneg _)).trans (hgap_num hnum_both.1)
        calc ‖((lamA : ℂ) - (lamS : ℂ))⁻¹‖ * ‖ψA (Ld_op (Wave2.dom0OfDom ha₀ φS))‖ * ‖ψS‖ * ‖(φA : H₀)‖
            ≤ (C_g * C_num * (a₀ + 1) ^ k_num) * (C_left * (a₀ + 1) ^ k_left) * (C_col * (a₀ + 1) ^ 2) :=
              mul_le_mul (mul_le_mul hga hψSn (norm_nonneg _) (mul_nonneg (mul_nonneg hCg0 hCnum0) (pow_nonneg hT0.le k_num)))
                hφA_norm (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCnum0) (pow_nonneg hT0.le k_num)) (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left)))
          _ = C_g * C_num * C_left * C_col * ((a₀ + 1) ^ k_num * (a₀ + 1) ^ k_left * (a₀ + 1) ^ 2) := by ring
          _ = C_g * C_num * C_left * C_col * (a₀ + 1) ^ (k_num + k_left + 2) := by rw [← pow_add, ← pow_add]
          _ ≤ C_g * C_num * C_left * C_col * (a₀ + 1) ^ k_proj :=
              mul_le_mul_of_nonneg_left hp_num (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCnum0) hCleft0) hCcol0))
    exact h1.trans_eq (by ring)
  -- Exact action `(β₀ • deriv Pi_a β₀) φA = R_c(lamA) (Ld φA) + ((lamA - lamS)⁻¹ ψS(Ld φA)) • φS`
  have hPia_dot_φA : (β₀ • deriv Pi_a β₀) (φA : H₀) =
      cauchyRes R₀ 0 r₀ (lamA : ℂ) (Ld_op (Wave2.dom0OfDom ha₀ φA)) +
      (((lamA : ℂ) - (lamS : ℂ))⁻¹ * ψS (Ld_op (Wave2.dom0OfDom ha₀ φA))) • (φS : H₀) := by
    have hPia_φA : rieszP R₀ c_a r_a (φA : H₀) = (φA : H₀) := by rw [hPia_rank1, D_A.hψ1, one_smul]
    have hidem_a : rieszP R₀ c_a r_a * rieszP R₀ c_a r_a = rieszP R₀ c_a r_a :=
      (riesz_package HR₀ hU₀ hR₀d hcpt₀ hr_a hSa).1
    have hdiag_0 : rieszP R₀ c_a r_a ((β₀ • deriv Pi_a β₀) (rieszP R₀ c_a r_a (φA : H₀))) = 0 := by
      have hidem_pt : ∀ v : H₀, rieszP R₀ c_a r_a (rieszP R₀ c_a r_a v) = rieszP R₀ c_a r_a v :=
        fun v => congrArg (fun T : H₀ →L[ℂ] H₀ => T v) hidem_a
      have h1 := congrArg (fun T : H₀ →L[ℂ] H₀ => (rieszP R₀ c_a r_a * T * rieszP R₀ c_a r_a) (φA : H₀))
        (show (β₀ • deriv Pi_a β₀) * rieszP R₀ c_a r_a + rieszP R₀ c_a r_a * (β₀ • deriv Pi_a β₀) = β₀ • deriv Pi_a β₀ by
          rw [hPia_d_eq]; exact hPia_idem_d)
      simp only [mul_add, add_mul, mul_assoc, hidem_a, add_apply, mul_apply_eq_comp, hidem_pt] at h1
      have h2 := congrArg (fun v => v - rieszP R₀ c_a r_a ((β₀ • deriv Pi_a β₀) (rieszP R₀ c_a r_a (φA : H₀)))) h1
      simpa only [add_sub_cancel_right, sub_self] using h2
    have hdecomp : ∀ v : H₀, v = (1 - rieszP R₀ 0 r₀) v + rieszP R₀ c_s r_s v + rieszP R₀ c_a r_a v := fun v => by
      have : (1 - rieszP R₀ 0 r₀) v = v - (rieszP R₀ c_s r_s v + rieszP R₀ c_a r_a v) := by
        rw [hPic_split]; simp only [sub_apply, one_apply_eq_self, add_apply]
      rw [this]; abel
    rw [← hPia_φA, hdecomp ((β₀ • deriv Pi_a β₀) (rieszP R₀ c_a r_a (φA : H₀))), hdiag_0, add_zero,
      hblk_a.1 (φA : H₀), hblk_a.2.1 (φA : H₀), D_A.hψ1, one_smul, mul_one]
  -- Assemble all conclusions
  have hCleft_le : C_left * (a₀ + 1) ^ k_left ≤ C_proj * (a₀ + 1) ^ k_proj :=
    mul_le_mul (by rw [hCproj_eq]; exact le_max_left _ _) hp_left (pow_nonneg hT0.le k_left) hCproj0
  have hsum_proj : ‖β₀ • deriv Pi_s β₀‖ + ‖β₀ • deriv Pi_a β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj :=
    (add_le_add hPis_bd hPia_bd).trans ((add_mul _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right (by rw [hCproj_eq]; exact le_max_right _ _) (pow_nonneg hT0.le k_proj)))
  exact ⟨ha₀, Pr₀, R₀, δ, lamS, lamA, φS, φA, ψS, ψA, wuS, wvS, wuA, wvA, Pi_s_dom, Pi_amp_dom,
    hδ0, D_S.hPE, D_S.hPμ, D_S.hPF, HR₀, hR₀d.continuousOn.mono hS0, hS0, hRc_a, hSa,
    D_S, hlamS_neg, D_A, hlamA_pos, hlamA_lt_ra, hlamS_half, hlamA_half,
    hPis_cd, hPia_cd,
    fun t ht => ⟨(hδ_ball t ht).2.2.1.2, (hδ_ball t ht).2.2.2.2⟩,
    hPis_base, hPia_base, by rw [hPic_split, hPis_base, hPia_base],
    fun g => by rw [hPis_base]; exact hPis_rank1 g,
    fun g => by rw [hPia_base]; exact hPia_rank1 g,
    hRc_bds,
    ⟨gS, gA, hS, hA, hS_act, hS_gh_rhs, hA_act, hA_gh_rhs⟩,
    hsum_proj, hψSn.trans hCleft_le, hψAn.trans hCleft_le,
    hgraphS_n.trans hCleft_le, hgraphA_n.trans hCleft_le,
    hPia_dot_φA, hdA_β₀, ha_vel3⟩

end CentralProjFamily

/-! ### Section 4: Complete Corollary `centralgraphv4:rows` (`paper.txt` lines 15866–15915) -/

section CentralRowsFamily

set_option maxHeartbeats 3000000 in
/-- **Complete Corollary `centralgraphv4:rows` for the constructed family** (`paper.txt` lines
15866–15915): for every fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exist uniform polynomial
constants `(C_row, C_diag, k_row, k_diag)` and `β_min` such that for every `β₀ ≥ β_min`:
1. **Equation `centralgraphv4:offrow`**: for either central mode `i ∈ {s, amp}` and ANY locally
   differentiable scalar normalization `ψ_t : ℝ → 𝓗₀ →L[ℂ] ℂ` with `∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t (Pi_i t U) = ψ_t U`
   and `ψ_{β₀} = ψ_i`,
     `‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_i β₀)‖ ≤ C_row * (a₀ + 1)^k_row`.
2. **Equation `centralgraphv4:rowformula`**: for any locally differentiable dual column `φ_t : ℝ → 𝓗₀`
   with `∀ᶠ t in 𝓝 β₀, ψ_t (φ_t t) = 1` and `φ_{β₀} = φ_i`, putting `γ_i := ψ_i (β₀ • deriv φ_t β₀)`,
     `∀ U, (β₀ • deriv ψ_t β₀) U = ψ_i ((β₀ • deriv Pi_i β₀) U) - γ_i * ψ_i U`.
3. **Core-normalized amplitude row bound**: for `ℓ_amp t := (Wave2.dom0EvalU0 ha₀).comp (Pi_amp_dom t)`
   and `φ_amp_dom` on `ball β₀ δ'`: `ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ')`, `ℓ_amp β₀ = ψA`,
   `‖ψA (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ ≤ C_diag * (a₀ + 1)^k_diag * Pr₀.μ * Pstar a₀`,
   and **`‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1)^k_row`**.
4. **Physical Gaussian density derivative & graph moment correction**: for any `p` differentiable
   at `β₀`, `(p · e^{-a x² / 2})' = (p' - ½ a' x² p) e^{-a x² / 2}` (`gaussian_density_deriv`), and
   `‖((1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀ : ℝ) : ℂ) • ax2Op ha₀ wu_i‖ + ‖... wv_i‖ ≤ C_row * (a₀ + 1)^k_row`
   for both `i ∈ {s, amp}`. -/
theorem centralgraphv4_rows_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_row C_diag : ℝ) (k_row k_diag : ℕ),
      0 ≤ C_row ∧ 0 ≤ C_diag ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile)
          (δ lamS lamA : ℝ)
          (φS φA : (ouDomain ha₀).prod (ouDomain ha₀))
          (ψS ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ)
          (wuS wvS wuA wvA : ouDomain ha₀)
          (Pi_s_dom Pi_amp_dom : ℝ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] Wave2.dom0Submodule ha₀)
          (φ_amp_dom : ℝ → Wave2.dom0Submodule ha₀),
          let a₀ := (mZero K K' β₀ ν).2.2.2.1
          let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
          let Pi_s : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha₀).comp (Pi_s_dom t)
          let Pi_a : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha₀).comp (Pi_amp_dom t)
          let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (Wave2.dom0EvalU0 ha₀).comp (Pi_amp_dom t)
          0 < δ ∧
          WeakRowData K K' ν N₀ β₀ hν1 hν2 ha₀ Pr₀ lamS φS ψS wuS wvS ∧ lamS < 0 ∧
          AmpRowData K K' ν N₀ β₀ hν1 hν2 ha₀ Pr₀ lamA φA ψA wuA wvA ∧ 0 < lamA ∧
          |lamA| < 2 * a₀ * N₀ / kumG (a₀ / 2) ∧
          ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ) ∧
          ℓ_amp β₀ = ψA ∧
          φ_amp_dom β₀ = Wave2.dom0OfDom ha₀ φA ∧
          -- (1) & (2) `centralgraphv4:offrow` & `centralgraphv4:rowformula` for weak mode `s`
          (∀ {ψ_t : ℝ → H₀ →L[ℂ] ℂ},
            DifferentiableAt ℝ ψ_t β₀ →
            (∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t t (Pi_s t U) = ψ_t t U) →
            ψ_t β₀ = ψS →
            ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_s β₀)‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
            ∀ {φ_t : ℝ → H₀}, DifferentiableAt ℝ φ_t β₀ →
              (∀ᶠ t in 𝓝 β₀, ψ_t t (φ_t t) = 1) → φ_t β₀ = (φS : H₀) →
              ∀ U, (β₀ • deriv ψ_t β₀) U = ψS ((β₀ • deriv Pi_s β₀) U) - ψS (β₀ • deriv φ_t β₀) * ψS U) ∧
          -- (1) & (2) `centralgraphv4:offrow` & `centralgraphv4:rowformula` for amplitude mode `amp`
          (∀ {ψ_t : ℝ → H₀ →L[ℂ] ℂ},
            DifferentiableAt ℝ ψ_t β₀ →
            (∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t t (Pi_a t U) = ψ_t t U) →
            ψ_t β₀ = ψA →
            ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_a β₀)‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
            ∀ {φ_t : ℝ → H₀}, DifferentiableAt ℝ φ_t β₀ →
              (∀ᶠ t in 𝓝 β₀, ψ_t t (φ_t t) = 1) → φ_t β₀ = (φA : H₀) →
              ∀ U, (β₀ • deriv ψ_t β₀) U = ψA ((β₀ • deriv Pi_a β₀) U) - ψA (β₀ • deriv φ_t β₀) * ψA U) ∧
          -- (3) Unconditional core-normalized amplitude row derivative bound `‖ℓ̇_amp‖ ≤ N(a)`
          ‖ψA (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ ≤
            C_diag * (a₀ + 1) ^ k_diag * Pr₀.μ * Pstar a₀ ∧
          ‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
          -- (4) Physical Gaussian density derivative & `X²` graph moment correction
          (∀ (p : ℝ → ℝ) (pd x : ℝ), HasDerivAt p pd β₀ →
            HasDerivAt (fun t => p t * Real.exp (-(ProfileC1.refA K K' ν t * x ^ 2) / 2))
              ((pd - 1 / 2 * deriv (ProfileC1.refA K K' ν) β₀ * x ^ 2 * p β₀) *
                Real.exp (-(a₀ * x ^ 2) / 2)) β₀) ∧
          ‖((1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀ : ℝ) : ℂ) • ax2Op ha₀ wuS‖ +
          ‖((1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀ : ℝ) : ℂ) • ax2Op ha₀ wvS‖ ≤
            C_row * (a₀ + 1) ^ k_row ∧
          ‖((1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀ : ℝ) : ℂ) • ax2Op ha₀ wuA‖ +
          ‖((1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀ : ℝ) : ℂ) • ax2Op ha₀ wvA‖ ≤
            C_row * (a₀ + 1) ^ k_row := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨_, _, C_proj, _, _, k_proj, _, _, hCproj0, β_pr, hpr⟩ :=
    centralgraphv4_projections_family hF hν1 hν2 hN₀
  obtain ⟨C_col, k_col, hCcol0, β_col, hcol⟩ := Wave2.ampdiagv4_column_family hF hν1 hν2 hN₀
  obtain ⟨C_lam, k_lam, hClam0, β_lam, hlam⟩ := Wave2.ampparamv4_lambda_family hF hν1 hν2 hN₀
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    Wave2.ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨_, _, C_tv2, _, _, C_nat, _, _, Cq, _, _, hCtv0, _, _, hCnat0, _, _, hCq0, β_var, hvar⟩ :=
    centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (R_end := 2) two_pos (J := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨_, _, Kp, _, kJ, _, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hW_pt_cd, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_f0, hf0_all⟩ := mZero_f0 hF
  -- Large-`a` thresholds for `ampdiagv4_cold_at` + `ampdiagv4_pairing_at` + `Pr.μ * Pstar a ≤ 1`
  obtain ⟨A_thr, hA_thr⟩ := eventually_atTop.mp (show ∀ᶠ a : ℝ in atTop,
      (max (3 * 10 ^ 5) Cq + 1) * (a + 1) ^ 8 ≤ Real.exp (a / 3) ∧
      204 * (a + 1) ^ 2 ≤ Real.exp (a / 3) ∧
      10 ^ 5 * a ^ 6 * Real.exp (-(a / 3 * (1 / ν))) ≤ 1 / 3 ∧
      480 * 10 ^ 5 * a ^ 7 * Real.exp (-(a / 3 * (1 / ν - 1))) ≤ 1 by
    have hδ : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
    have h1 := eventually_poly_le_exp (max (3 * 10 ^ 5) Cq + 1) (1 / 3) 8 (by norm_num)
    have h2 := eventually_poly_le_exp (204 : ℝ) (1 / 3) 2 (by norm_num)
    have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℝ) ((1 / ν) / 3)
      (div_pos (div_pos one_pos hν0) (by norm_num))).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (3 * 10 ^ 5) by norm_num))
    have h4 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7 : ℝ) ((1 / ν - 1) / 3)
      (div_pos hδ (by norm_num))).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (480 * 10 ^ 5) by norm_num))
    filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (1 : ℝ)] with a ha1 ha2 ha3 ha4 _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [show (1 / 3 : ℝ) * a = a / 3 by ring] at ha1
    · rwa [show (1 / 3 : ℝ) * a = a / 3 by ring] at ha2
    · have heq : -(a / 3 * (1 / ν)) = -((1 / ν) / 3) * a := by ring
      rw [heq, (Real.rpow_natCast a 6).symm]
      calc 10 ^ 5 * a ^ (6 : ℝ) * Real.exp (-((1 / ν) / 3) * a)
          = 10 ^ 5 * (a ^ (6 : ℝ) * Real.exp (-((1 / ν) / 3) * a)) := by ring
        _ ≤ 10 ^ 5 * (1 / (3 * 10 ^ 5)) := mul_le_mul_of_nonneg_left ha3.le (by norm_num)
        _ = 1 / 3 := by norm_num
    · have heq : -(a / 3 * (1 / ν - 1)) = -((1 / ν - 1) / 3) * a := by ring
      rw [heq, (Real.rpow_natCast a 7).symm]
      calc 480 * 10 ^ 5 * a ^ (7 : ℝ) * Real.exp (-((1 / ν - 1) / 3) * a)
          = 480 * 10 ^ 5 * (a ^ (7 : ℝ) * Real.exp (-((1 / ν - 1) / 3) * a)) := by ring
        _ ≤ 480 * 10 ^ 5 * (1 / (480 * 10 ^ 5)) := mul_le_mul_of_nonneg_left ha4.le (by norm_num)
        _ = 1 := by norm_num)
  -- Opaque uniform constants
  obtain ⟨C_cold, hCcold_eq⟩ : ∃ c : ℝ, c =
      4 * ((21 / 10) * C_nat + (C_lam + 9) * (1 + C_tv2)) + 16 * 10 ^ 5 * (C_R + C_col) := ⟨_, rfl⟩
  have hCcold0 : 0 ≤ C_cold := by
    rw [hCcold_eq]
    refine add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hCnat0)
      (mul_nonneg (by linarith only [hClam0]) (by linarith only [hCtv0]))))
      (mul_nonneg (by norm_num) (add_nonneg hCR0 hCcol0))
  obtain ⟨k_cold, hkcold_eq⟩ : ∃ k : ℕ, k = max (max 35 (k_lam + 28)) (max 26 k_col) := ⟨_, rfl⟩
  obtain ⟨C_diag, hCdiag_eq⟩ : ∃ c : ℝ, c =
      Kp * C_cold + 120 * 10 ^ 13 * Kp * C_col + 120 * Kp * C_col := ⟨_, rfl⟩
  have hCdiag0 : 0 ≤ C_diag := by
    rw [hCdiag_eq]
    exact add_nonneg (add_nonneg (mul_nonneg hKp0 hCcold0)
      (mul_nonneg (mul_nonneg (by norm_num) hKp0) hCcol0))
      (mul_nonneg (mul_nonneg (by norm_num) hKp0) hCcol0)
  obtain ⟨k_diag, hkdiag_eq⟩ : ∃ k : ℕ, k = max (k_cold + 65) (max (k_col + 71) (kJ + k_col + 3)) := ⟨_, rfl⟩
  obtain ⟨C_row, hCrow_eq⟩ : ∃ c : ℝ, c = C_proj + C_proj ^ 2 + C_diag * C_proj := ⟨_, rfl⟩
  have hCrow0 : 0 ≤ C_row := by
    rw [hCrow_eq]; exact add_nonneg (add_nonneg hCproj0 (sq_nonneg C_proj)) (mul_nonneg hCdiag0 hCproj0)
  obtain ⟨k_row, hkrow_eq⟩ : ∃ k : ℕ, k = max (2 * k_proj) (k_diag + k_proj) := ⟨_, rfl⟩
  let β_lo : ℝ := max (max (max β_pr β_col) (max β_lam β_re))
    (max (max β_var β_amp) (max (max β_pk (β_asm + 1)) (max (max β_core β_f0) (Real.exp (max 800 A_thr) + 2))))
  refine ⟨C_row, C_diag, k_row, k_diag, hCrow0, hCdiag0, β_lo + 1, fun β₀ hβ₀ => ?_⟩
  have hβ_ge : β_lo ≤ β₀ := by linarith only [hβ₀]
  have hβ1 : max (max β_pr β_col) (max β_lam β_re) ≤ β₀ := (le_max_left _ _).trans hβ_ge
  have hβ2 : max (max β_var β_amp) (max (max β_pk (β_asm + 1)) (max (max β_core β_f0) (Real.exp (max 800 A_thr) + 2))) ≤ β₀ :=
    (le_max_right _ _).trans hβ_ge
  have hβ_pr : β_pr ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_col : β_col ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_lam : β_lam ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_re : β_re ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_var : β_var ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_amp : β_amp ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_pk : β_pk ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_asm_lt : β_asm < β₀ := by
    have h := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
    linarith only [h]
  have hβ_core : β_core ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ2
  have hβ_f0 : β_f0 ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ2
  have hβ_exp : Real.exp (max 800 A_thr) + 2 ≤ β₀ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ2
  -- Unpack all upstream theorems at `β₀`
  obtain ⟨ha₀, Pr₀, R₀, δ₀, lamS, lamA, φS, φA, ψS, ψA, wuS, wvS, wuA, wvA, Pi_s_dom, Pi_amp_dom,
    hδ₀, hPE₀, hPμ₀, hPF₀, HR₀, hR₀c0, hS0, hR₀ca, hSa, D_S, hlamS_neg, D_A, hlamA_pos, hlamA_lt_ra,
    _, hlamA_half, hPis_cd, hPia_cd, hIdem, _, hPia_base, hPic_split, hPis_rank1, hPia_rank1,
    _, _, hProj_bd, hψSn, hψAn, hgraphS_n, hgraphA_n, hPia_dot_φA, hdA_β₀, ha_vel3⟩ :=
    hpr β₀ hβ_pr
  obtain ⟨_, P_col, _, _, φ_col_dom, _, _, lamA_col, φA_col, _,
    _, hPE_col, hPμ_col, hPF_col, _, _, _, _, _, _, _, _, _, hactA_col,
    hφA_col_eig, hφA_col0, _, hcol_bd_W9, hdiff_u0_W9, hdiff_eig_W9, _⟩ := hcol β₀ hβ_col
  obtain ⟨_, P_lam, _, _, _, _, _, _, hPμ_lam, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hlamAdot_bd⟩ := hlam β₀ hβ_lam
  obtain ⟨_, P_re, _, _, _, lamA_re, _, φA_re, _, _, hmemA_re, hPE_re, hPμ_re, hPF_re,
    _, _, _, hlamA_re_lt, _, _, _, hφA_re_eig, hφA_re0, _, _, _, _, hnormA_re⟩ := hreac β₀ hβ_re
  obtain ⟨_, P_var, _, Ps_var, _, lamA_var, _, φA_var, _,
    hPE_var, hPμ_var, hPF_var, _, _, _, hPs_var0, hDir_var, _,
    _, _, _, _, _, _, _, hlamA_var_lt, hφA_var_eig, hφA_var0, _, _, _, _, _,
    _, _, htv2_A, _, _, _, _, hnat_A, _, _⟩ := hvar β₀ hβ_var
  obtain ⟨_, P_amp, lamA_amp, φA_amp, ψA_amp, wu_amp, _, h₀_amp, J_amp, Pd_amp,
    hDA_amp, honlyA_amp, _, _, _, Hpd_amp, hh₀_ae, hψA_dec, _, _, _, hJ_bd, _,
    _, hc0_hi, _, _, _, _, _, hlamA_amp_rat, hlamA_amp_pos, hc0_pos, _⟩ := hamp β₀ hβ_amp
  obtain ⟨_, P_pk, R_pk, _, _, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    _, _, _, _, _, _, _, _, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, _⟩ := hpk β₀ hβ_pk
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
  obtain ⟨-, hla₀, -, -, -, -, hμ_pos_core, -, -⟩ := hcore β₀ hβ_core ν hνI
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let r₀ : ℝ := 1 / 32 * a₀
  let r_a : ℝ := 2 * a₀ * N₀ / kumG (a₀ / 2)
  let Pi_s : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha₀).comp (Pi_s_dom t)
  let Pi_a : ℝ → H₀ →L[ℂ] H₀ := fun t => (Wave2.dom0Incl ha₀).comp (Pi_amp_dom t)
  let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (Wave2.dom0EvalU0 ha₀).comp (Pi_amp_dom t)
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by linarith only [Real.exp_pos (max 800 A_thr)]) hβ_exp
  have ha_big : max 800 A_thr ≤ a₀ :=
    ((Real.le_log_iff_exp_le hβ₀_pos).mpr (by linarith only [hβ_exp])).trans hla₀
  have ha800 : 800 ≤ a₀ := (le_max_left 800 A_thr).trans ha_big
  have ha_thr : A_thr ≤ a₀ := (le_max_right 800 A_thr).trans ha_big
  have hT1 : (1 : ℝ) ≤ a₀ + 1 := by linarith only [ha800]
  have hT0 : 0 < a₀ + 1 := by linarith only [ha800]
  have ha1 : (1 : ℝ) ≤ a₀ := by linarith only [ha800]
  have hμ0 : 0 < Pr₀.μ := by rw [hPμ₀]; exact hμ_pos_core
  have hr₀ : 0 < r₀ := mul_pos (by norm_num) ha₀
  have hr_a : 0 < r_a := lt_of_le_of_lt (abs_nonneg _) hlamA_lt_ra
  -- Operator congruences & mode alignment
  have hL_congr : ∀ {P : CoupledProfile}, P.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      P.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, P.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      coupledLin ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) = L₀ := fun hPE hPμ hPF =>
    LinearMap.ext fun w => coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le
      (hPE.trans hPE₀.symm) (fun x => (hPF x).trans (hPF₀ x).symm) (hPμ.trans hPμ₀.symm) w
  have hL_pk := hL_congr hPE_pk hPμ_pk hPF_pk
  have hL_col := hL_congr hPE_col hPμ_col hPF_col
  have hL_re := hL_congr hPE_re hPμ_re hPF_re
  have hL_var := hL_congr hPE_var hPμ_var hPF_var
  have hL_amp := hL_congr hDA_amp.hPE hDA_amp.hPμ hDA_amp.hPF
  have HR_pk' : IsResolventOn L₀ (nonEig L₀) R_pk := by rwa [hL_pk] at HR_pk
  have hranka_R0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ 0 r_a : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ HR_pk' hr_a.le hSa]; exact hka_pk
  have hφA_uniq : ∀ {φ' : (ouDomain ha₀).prod (ouDomain ha₀)} {lam' : ℝ},
      coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) φ' = (lam' : ℂ) • (φ' : H₀) →
      ouRep ha₀ (φ' : H₀).1 0 = 1 → |lam'| < r_a → (φ' : H₀) = φA := fun hφ' h0' hlt' =>
    Wave2.ampparamv4_ampCol_unique ha₀ hν1 hν2 HR₀ hr_a hSa hranka_R0 hφ' D_A.hφe h0' D_A.hφ0 hlt' hlamA_lt_ra
  have hlamA_eq_pk : lamA = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA (lamA : ℂ) (by
      intro h0; have h1 := D_A.hφ0; have h01 : (φA : H₀).1 = 0 := congrArg Prod.fst h0
      rw [h01, ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1)
      (by change coupledLin ha₀ hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) φA = _; rw [hL_pk]; exact D_A.hφe)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt_ra))
  have hlamA_col_eq : lamA_col = lamA :=
    hactA_col.symm.trans (Wave2.actualLamA_eq hν1 hν2.le hPE₀ hPμ₀ hPF₀
      ⟨φA, by intro h0; have h1 := D_A.hφ0; have h01 : (φA : H₀).1 = 0 := congrArg Prod.fst h0; rw [h01, ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1, D_A.hφe⟩
      hlamA_lt_ra (fun w μ hw heig hlt => (honlyA_pk w μ hw
        (by change coupledLin ha₀ hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) w = _; rw [hL_pk]; exact heig) hlt).trans
        (congrArg Complex.ofReal hlamA_eq_pk.symm)))
  have hφA_col_eq : (φA_col : H₀) = φA :=
    hφA_uniq (by change L₀ φA_col = _; rw [← hL_col]; exact hφA_col_eig) hφA_col0 (by rw [hlamA_col_eq]; exact hlamA_lt_ra)
  have hφA_re_eq : (φA_re : H₀) = φA :=
    hφA_uniq (by change L₀ φA_re = _; rw [← hL_re]; exact hφA_re_eig) hφA_re0 hlamA_re_lt
  have hφA_var_eq : (φA_var : H₀) = φA :=
    hφA_uniq (by change L₀ φA_var = _; rw [← hL_var]; exact hφA_var_eig) hφA_var0 hlamA_var_lt
  have hlamA_amp_eq : lamA_amp = lamA :=
    (Complex.ofReal_injective (honlyA_amp φA (lamA : ℂ) (by
      intro h0; have h1 := D_A.hφ0; have h01 : (φA : H₀).1 = 0 := congrArg Prod.fst h0
      rw [h01, ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1)
      (by change coupledLin ha₀ hν1 hν2.le P_amp.Vm P_amp.Bm (P_amp.Cm hν0) (P_amp.Rm hν0) φA = _; rw [hL_amp]; exact D_A.hφe)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt_ra))).symm
  have hφA_amp_eq : (φA_amp : H₀) = φA :=
    hφA_uniq (by change L₀ φA_amp = _; rw [← hL_amp]; exact hDA_amp.hφe) hDA_amp.hφ0 (by rw [hlamA_amp_eq]; exact hlamA_lt_ra)
  have hψA_amp_eq : ψA_amp = ψA := by
    have hinv : ∀ g, ψA_amp (rieszP R₀ 0 r_a g) = ψA_amp g := fun g => by
      have hne : ∀ ζ ∈ sphere (0 : ℂ) r_a, ζ - (lamA : ℂ) ≠ 0 := fun ζ hζ h0 => by
        rw [sub_eq_zero] at h0; subst h0
        rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs] at hζ
        linarith only [hζ, hlamA_lt_ra]
      have hpt : EqOn (fun ζ => ψA_amp (R₀ ζ g)) (fun ζ => (ζ - (lamA : ℂ))⁻¹ • ψA_amp g) (sphere 0 r_a) := fun ζ hζ => by
        have h1 := congrArg ψA_amp (HR₀.right ζ (hSa hζ) g)
        have he : ψA_amp (L₀ ⟨R₀ ζ g, HR₀.mem ζ (hSa hζ) g⟩) = (lamA : ℂ) * ψA_amp (R₀ ζ g) := by
          rw [← hL_amp]; change ψA_amp (coupledOp _ _ _ _ _ _ _ _) = _; rw [hDA_amp.hψe, hlamA_amp_eq]
        rw [map_sub, map_smul, smul_eq_mul, he] at h1
        have h2 : (ζ - (lamA : ℂ)) * ψA_amp (R₀ ζ g) = ψA_amp g := by linear_combination h1
        simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hne ζ hζ), one_mul] using congrArg ((ζ - (lamA : ℂ))⁻¹ * ·) h2
      have hint_R : CircleIntegrable (fun ζ => R₀ ζ g) 0 r_a :=
        ((ContinuousLinearMap.apply ℂ H₀ g).continuous.comp_continuousOn hR₀ca).circleIntegrable hr_a.le
      have hev : (∮ ζ in C(0, r_a), R₀ ζ) g = ∮ ζ in C(0, r_a), R₀ ζ g :=
        (clm_circleIntegral (ContinuousLinearMap.apply ℂ H₀ g) (hR₀ca.circleIntegrable hr_a.le)).symm
      unfold rieszP cInt; simp only [smul_apply, one_smul]
      rw [map_smul, hev, ← clm_circleIntegral ψA_amp hint_R, circleIntegral.integral_congr hr_a.le hpt,
        circleIntegral.integral_smul_const,
        circleIntegral_sub_inv_in (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt_ra),
        smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
    apply ContinuousLinearMap.ext; intro g
    have h1 := hinv g
    rw [← hPia_base, hPia_rank1 g, map_smul, ← hφA_amp_eq, hDA_amp.hψ1, smul_eq_mul, mul_one] at h1
    exact h1.symm
  -- Build core-normalized `C¹` amplitude branch `φ_amp_dom, ℓ_amp` via `core_norm_amp_branch_at`
  have hlamA_r0 : (lamA : ℂ) ∈ ball (0 : ℂ) r₀ := by
    rw [mem_closedBall_zero_iff] at hlamA_half; rw [mem_ball_zero_iff]
    simp only [r₀] at hr₀ ⊢; linarith only [hlamA_half, hr₀]
  have hlamA_ra : (lamA : ℂ) ∈ ball (0 : ℂ) r_a := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt_ra
  obtain ⟨δ', φ_amp_dom, hδ'0, hδ'_le, hℓ_cd, hφ_cd, hℓ_base, hφ_base, hprops, heval_dot,
    _, huniq_dot⟩ := core_norm_amp_branch_at Pr₀ ha₀ hν1 hν2 hδ₀ hr₀ HR₀ hR₀c0 hS0 hr_a hSa hR₀ca
    hlamA_r0 hlamA_ra (by linarith only [hlamS_neg, hlamA_pos]) hPia_cd (fun t ht => (hIdem t ht).2)
    (fun g => hPia_rank1 g) (fun g => by rw [← hPia_base]; exact hPia_rank1 g)
    (fun g => by rw [hPic_split, add_apply, hPis_rank1, hPia_rank1]) D_S.hφe D_A.hφe D_A.hφ0 D_A.hψ1
    D_A.hψe hPia_dot_φA
  -- Match `β₀ • deriv φ_amp_dom β₀ = β₀ • deriv φ_col_dom β₀` by kernel uniqueness!
  have hdot_eq_W9 : β₀ • deriv φ_amp_dom β₀ = β₀ • deriv φ_col_dom β₀ := by
    have hsub_φ : φA_col = φA := Subtype.ext hφA_col_eq
    have hdiff_W9' : β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φA) +
        L₀ (Wave2.dom0ToDom ha₀ (β₀ • deriv φ_col_dom β₀)) =
        ((β₀ * deriv (Wave2.actualLamA K K' ν N₀) β₀ : ℝ) : ℂ) • (φA : H₀) +
        (lamA : ℂ) • Wave2.dom0Incl ha₀ (β₀ • deriv φ_col_dom β₀) := by
      have h := hdiff_eig_W9
      rw [hsub_φ, hlamA_col_eq] at h
      have hL_app : coupledOp ha₀ hν1 hν2.le P_col.Vm P_col.Bm (P_col.Cm hν0) (P_col.Rm hν0)
          (Wave2.dom0ToDom ha₀ (β₀ • deriv φ_col_dom β₀)) =
          L₀ (Wave2.dom0ToDom ha₀ (β₀ • deriv φ_col_dom β₀)) := by
        change coupledLin ha₀ hν1 hν2.le P_col.Vm P_col.Bm (P_col.Cm hν0) (P_col.Rm hν0) _ = _; rw [hL_col]
      rwa [hL_app] at h
    exact huniq_dot (β₀ • deriv φ_col_dom β₀) ((β₀ * deriv (Wave2.actualLamA K K' ν N₀) β₀ : ℝ) : ℂ)
      hdiff_u0_W9 hdiff_W9'
  have hcol_bd : ‖Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)‖ ≤ C_col * (a₀ + 1) ^ k_col := by
    rw [hdot_eq_W9]; exact hcol_bd_W9
  -- Cold bound via `Wave2.ampdiagv4_cold_at` + diagonal pairing bound via `Wave2.ampdiagv4_pairing_at`
  have hPμ_v : P_var.μ = Pr₀.μ := hPμ_var.trans hPμ₀.symm
  have hDir : DirectHyp a₀ ν Pr₀.μ Ps_var innerC0 Cq Pr₀.E Pr₀.F
      (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν)) := by
    have hEeq : P_var.E = Pr₀.E := hPE_var.trans hPE₀.symm
    have hFeq : P_var.F = Pr₀.F := funext fun x => (hPF_var x).trans (hPF₀ x).symm
    rwa [hPμ_v, hEeq, hFeq] at hDir_var
  have hPs1 : 1 ≤ Ps_var := by linarith only [P_large hDir.ha hDir.hPa.1]
  have hμ_third : Pr₀.μ ≤ 1 / 3 := by
    have h1 : Ps_var ^ (-(1 / ν)) ≤ Real.exp (-(a₀ / 3 * (1 / ν))) := by
      rw [Real.rpow_def_of_pos hPs_var0]; refine Real.exp_le_exp.mpr ?_
      have hlog : a₀ / 3 ≤ Real.log Ps_var := (Real.le_log_iff_exp_le hPs_var0).mpr hDir.hPa.1
      have hinv0 : 0 < 1 / ν := div_pos one_pos hν0
      nlinarith only [hlog, hinv0]
    exact hDir.hμ.2.trans ((mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (pow_nonneg ha₀.le 6))).trans
      (hA_thr a₀ ha_thr).2.2.1)
  have hμ_le1 : Pr₀.μ ≤ 1 := hμ_third.trans (by norm_num)
  have hCq_Ps : Cq ≤ Ps_var := by
    have h1 : Cq ≤ (max (3 * 10 ^ 5) Cq + 1) * (a₀ + 1) ^ 8 := by
      have hp : (1 : ℝ) ≤ (a₀ + 1) ^ 8 := one_le_pow₀ hT1
      have hm := le_max_right (3 * 10 ^ 5 : ℝ) Cq; nlinarith only [hm, hp, hCq0]
    exact h1.trans ((hA_thr a₀ ha_thr).1.trans hDir.hPa.1)
  have hPs_mu : Ps_var ^ (-(3 : ℝ)) ≤ 10 ^ 5 * Pr₀.μ := by
    have h1 : Ps_var ^ (-(3 : ℝ)) ≤ Ps_var ^ (-(1 / ν)) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 (by
        have : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
        linarith only [this])
    have h2 : Ps_var ^ (-(1 / ν)) ≤ 10 ^ 5 * Pr₀.μ := by linarith only [hDir.hμ.1]
    exact h1.trans h2
  have hlamA_le1 : |lamA| ≤ 1 := by
    rw [← hlamA_amp_eq, abs_of_pos hlamA_amp_pos]
    have hhi : lamA_amp / Pr₀.μ ≤ ν⁻¹ + 1 / 2 := by
      have h1 := (abs_le.mp hlamA_amp_rat).2
      change lamA_amp / mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 - ν⁻¹ ≤ 1 / 2 at h1
      rw [← hPμ₀] at h1; linarith only [h1]
    have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have h1 : lamA_amp ≤ (5 / 2) * Pr₀.μ := by
      have := (div_le_iff₀ hμ0).mp hhi; nlinarith only [this, hνinv, hμ0]
    linarith only [h1, hμ_third]
  -- Cold cut bounds & `Wave2.ampdiagv4_cold_at`
  let x_c : ℝ := stripX Ps_var (-(100 * Real.log Ps_var))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts hDir).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one hDir).1
  have hE_xc : ∀ s ∈ Icc 0 x_c, Pr₀.E s ≤ Cq * Ps_var ^ 2 * (Ps_var ^ 100)⁻¹ := fun s hs => by
    have h := hDir.hH4 s hs
    rwa [Real.exp_neg, show 100 * Real.log Ps_var = ((100 : ℕ) : ℝ) * Real.log Ps_var by norm_num,
      Real.exp_nat_mul, Real.exp_log hPs_var0] at h
  have hF_xc : ∀ s ∈ Icc 0 x_c, Pr₀.F s ≤ Cq * Ps_var ^ 3 * (Ps_var ^ 100)⁻¹ := fun s hs => by
    have hE1 := hE_xc s hs
    have hf1 : asmF K K' β₀ ν (mZero K K' β₀ ν) s ≤ Ps_var := (hDir.hfcold s hs).trans hDir.hf0
    rw [hDir.hF s hs.1]
    calc Pr₀.E s * asmF K K' β₀ ν (mZero K K' β₀ ν) s
        ≤ (Cq * Ps_var ^ 2 * (Ps_var ^ 100)⁻¹) * Ps_var :=
          mul_le_mul hE1 hf1 (hDir.henv s hs.1).1.le
            (mul_nonneg (mul_nonneg hCq0.le (sq_nonneg _)) (inv_nonneg.mpr (pow_nonneg hPs_var0.le 100)))
      _ = Cq * Ps_var ^ 3 * (Ps_var ^ 100)⁻¹ := by ring
  have hsub_re : φA_re = φA := Subtype.ext hφA_re_eq
  have hsub_var : φA_var = φA := Subtype.ext hφA_var_eq
  have hBφA_ae : (hmemA_re.toLp _ : ℝ → ℂ) =ᵐ[ouMeasure a₀] Wave2.reactionDerivFactor K K' ν β₀
      (ouRep ha₀ (φA : H₀).1) (ouRep ha₀ (φA : H₀).2) := by
    rw [← hsub_re]; exact hmemA_re.coeFn_toLp
  have hdiff_eig_our : β₀ • Wave2.physOpDomDeriv K K' ν ha₀ β₀ (Wave2.dom0OfDom ha₀ φA) +
      coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
        (Wave2.dom0ToDom ha₀ (β₀ • deriv φ_amp_dom β₀)) =
      ((β₀ * deriv (Wave2.actualLamA K K' ν N₀) β₀ : ℝ) : ℂ) • (φA : H₀) +
      (lamA : ℂ) • Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀) := by
    rw [hdot_eq_W9]
    have hsub_φ : φA_col = φA := Subtype.ext hφA_col_eq
    have h := hdiff_eig_W9
    rw [hsub_φ, hlamA_col_eq] at h
    have hL_app : coupledOp ha₀ hν1 hν2.le P_col.Vm P_col.Bm (P_col.Cm hν0) (P_col.Rm hν0)
        (Wave2.dom0ToDom ha₀ (β₀ • deriv φ_col_dom β₀)) =
        coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
          (Wave2.dom0ToDom ha₀ (β₀ • deriv φ_col_dom β₀)) := by
      change coupledLin ha₀ hν1 hν2.le P_col.Vm P_col.Bm (P_col.Cm hν0) (P_col.Rm hν0) _ = L₀ _
      rw [hL_col]
    rwa [hL_app] at h
  have hu_xc : ∀ s ∈ Icc 0 x_c, ‖ouRep ha₀ (φA : H₀).1 s‖ ≤ 1 + C_tv2 * (a₀ + 1) ^ 28 := by
    intro s hs
    -- Use `ouRep ha₀ φA.1 s = ouRep ha₀ φA.1 0 + ∫_0^s ouRepD ha₀ φA.1` via `htv2_A`!
    have hvar_bd : ∀ t ∈ Icc 0 x_c, ‖ouRep ha₀ (φA : H₀).1 t‖ ≤ 1 + C_tv2 * (a₀ + 1) ^ 28 := fun t ht => by
      have hfm : (φA : H₀).1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
      have hu_c : ContinuousOn (ouRep ha₀ (φA : H₀).1) (Icc 0 t) := (ouRep_spec ha₀ hfm).1.mono fun z hz => hz.1
      have hu_d : ∀ z ∈ Ioo 0 t, HasDerivAt (ouRep ha₀ (φA : H₀).1) (ouRepD ha₀ (φA : H₀).1 z) z :=
        fun z hz => (ouRep_domain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩).2.2.1 z hz.1
      have hd_c : ContinuousOn (ouRepD ha₀ (φA : H₀).1) (Icc 0 t) :=
        (ouRep_domain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩).1.mono fun z hz => hz.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hu_c hu_d (hd_c.intervalIntegrable_of_Icc ht.1)
      rw [D_A.hφ0] at hftc
      have hval : ouRep ha₀ (φA : H₀).1 t = 1 + ∫ z in (0 : ℝ)..t, ouRepD ha₀ (φA : H₀).1 z := by
        linear_combination -hftc
      rw [hval]
      have hint_le : ‖∫ z in (0 : ℝ)..t, ouRepD ha₀ (φA : H₀).1 z‖ ≤ C_tv2 * (a₀ + 1) ^ 28 := by
        rw [intervalIntegral.integral_of_le ht.1]
        have hI2 : IntegrableOn (fun z => ‖ouRepD ha₀ (φA : H₀).1 z‖) (Ioc 0 2) :=
          ((ouRep_domain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩).1.norm.mono
            (fun z (hz : z ∈ Icc (0 : ℝ) 2) => hz.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hmono : ∫ z in Ioc 0 t, ‖ouRepD ha₀ (φA : H₀).1 z‖ ≤ ∫ z in Ioc 0 2, ‖ouRepD ha₀ (φA : H₀).1 z‖ :=
          setIntegral_mono_set hI2 (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right (ht.2.trans (hxc1.trans one_le_two))))
        have htv : ∫ z in Ioc 0 2, ‖ouRepD ha₀ (φA : H₀).1 z‖ ≤ C_tv2 * (a₀ + 1) ^ 28 := by
          rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← hsub_var]; exact htv2_A
        exact (norm_integral_le_integral_norm _).trans (hmono.trans htv)
      calc ‖(1 : ℂ) + ∫ z in (0 : ℝ)..t, ouRepD ha₀ (φA : H₀).1 z‖
          ≤ ‖(1 : ℂ)‖ + ‖∫ z in (0 : ℝ)..t, ouRepD ha₀ (φA : H₀).1 z‖ := norm_add_le _ _
        _ ≤ 1 + C_tv2 * (a₀ + 1) ^ 28 := by rw [norm_one]; linarith only [hint_le]
    exact hvar_bd s hs
  have hcold_bd : ∀ x ∈ Icc 0 x_c,
      gw (a₀ / ν) x * ‖ouRep ha₀ (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)).1 x‖ ≤
        C_cold * (a₀ + 1) ^ k_cold * Pr₀.μ := by
    rw [hCcold_eq, hkcold_eq]
    exact Wave2.ampdiagv4_cold_at ha800 hν1 hν2 hβ_asm_lt hPs1 hxc0 hxc1 hCq0 hCq_Ps
      hClam0 hCtv0 hCnat0 hCR0 hCcol0 hE_cd hR_cd
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
      hf_pos (fun ξ hξ => ((hW_pt_cd ξ hξ).2.contDiffAt
        (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
      (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩) hvel.2.2.1 D_A.hEc D_A.hFc
      (fun x hx => by rw [hPE₀]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le])
      hPμ₀ hμ0 hμ_le1 hE_xc hF_xc hPs_mu hlamA_le1
      (by rw [hPμ₀, ← hPμ_lam]; exact hlamAdot_bd)
      hdiff_eig_our heval_dot hu_xc
      (fun s hs => by rw [← hsub_var, ← hPμ_v]; exact hnat_A s hs)
      hBφA_ae hnormA_re hcol_bd
  -- Pairing bound `‖ψA (dom0Incl (β₀ • deriv φ_amp_dom β₀))‖ ≤ C_diag (a₀+1)^k_diag Pr₀.μ Pstar a₀`
  have hP_le_Pstar : ∀ P', P' * Real.exp (-(a₀ / 2)) ≤ 120 * a₀ ^ 2 →
      P' ≤ 120 * a₀ ^ 2 * Pstar a₀ := fun P' hm2 => by
    have h1 : P' ≤ 120 * a₀ ^ 2 * Real.exp (a₀ / 2) := by
      have h := mul_le_mul_of_nonneg_right hm2 (Real.exp_pos (a₀ / 2)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h; exact h
    have hsq1 : (1 : ℝ) ≤ Real.sqrt a₀ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    calc P' ≤ 120 * a₀ ^ 2 * (1 * Real.exp (a₀ / 2)) := by simpa only [one_mul] using h1
      _ ≤ 120 * a₀ ^ 2 * (Real.sqrt a₀ * Real.exp (a₀ / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le)
            (mul_nonneg (by norm_num) (sq_nonneg _))
      _ ≤ 120 * a₀ ^ 2 * Pstar a₀ :=
          mul_le_mul_of_nonneg_left (Pstar_bounds ha1).1 (mul_nonneg (by norm_num) (sq_nonneg _))
  have hPs_xc_a : a₀ * (200 * Real.log Ps_var + 4) ≤ Ps_var := by
    have hlog_le : Real.log Ps_var ≤ a₀ := (Real.log_le_iff_le_exp hPs_var0).mpr hDir.hPa.2
    have h2 : a₀ * (200 * Real.log Ps_var + 4) ≤ 204 * (a₀ + 1) ^ 2 := by nlinarith only [hlog_le, ha1]
    exact h2.trans ((hA_thr a₀ ha_thr).2.1.trans hDir.hPa.1)
  have hγ_bd : ‖ψA (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ ≤
      C_diag * (a₀ + 1) ^ k_diag * Pr₀.μ * Pstar a₀ := by
    have hf0_eq : asmF K K' β₀ ν (mZero K K' β₀ ν) 0 = β₀ * ν := hf0_all β₀ hβ_f0 ν hνI
    have hh₀_ae' : (h₀_amp : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        fun x => ((gw (a₀ / ν) x / gw a₀ x *
          (asmF K K' β₀ ν (mZero K K' β₀ ν) x / asmF K K' β₀ ν (mZero K K' β₀ ν) 0) : ℝ) : ℂ) := by
      simpa only [hf0_eq] using hh₀_ae
    have hc0_bd : |(ouRep ha₀ (wu_amp : Lp ℂ 2 (ouMeasure a₀)) 0).re| ≤ Kp * (a₀ + 1) ^ 65 := by
      rw [abs_of_pos hc0_pos]; exact hc0_hi
    have hJ_bd' : ‖J_amp‖ ≤ Kp * (a₀ + 1) ^ (kJ + 1) * Pr₀.μ * Pd_amp := by
      rw [hPμ₀]; exact hJ_bd
    rw [← hψA_amp_eq, hCdiag_eq, hkdiag_eq]
    exact Wave2.ampdiagv4_pairing_at ha800 hν1 hν2 hμ0 hCcold0 hCcol0 hKp0 hDir hPs_xc_a
      (hP_le_Pstar Pd_amp Hpd_amp.hm1.2) (hP_le_Pstar Ps_var hDir.hm1.2)
      hh₀_ae' hψA_dec hc0_bd hJ_bd' hcol_bd hcold_bd
  -- `Pr₀.μ * Pstar a₀ ≤ 1`
  have hμ_Pstar_le1 : Pr₀.μ * Pstar a₀ ≤ 1 := by
    have hexp_le : Real.exp (a₀ / 2) ≤ 120 * Ps_var := by
      have h := mul_le_mul_of_nonneg_right hDir.hm1.1 (Real.exp_pos (a₀ / 2)).le
      have he : Ps_var * Real.exp (-(a₀ / 2)) * Real.exp (a₀ / 2) = Ps_var := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith only [h, he]
    have hsq_le : Real.sqrt a₀ ≤ a₀ := by
      have h1 : Real.sqrt a₀ ^ 2 = a₀ := Real.sq_sqrt ha₀.le
      have h2 : a₀ ≤ a₀ ^ 2 := le_self_pow₀ ha1 two_ne_zero
      exact le_of_pow_le_pow_left₀ two_ne_zero ha₀.le (h1.trans_le h2)
    have hPst_le : Pstar a₀ ≤ 480 * a₀ * Ps_var := by
      calc Pstar a₀ ≤ 4 * Real.sqrt a₀ * Real.exp (a₀ / 2) := (Pstar_bounds ha1).2
        _ ≤ 4 * a₀ * (120 * Ps_var) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hexp_le
              (Real.exp_pos _).le (mul_nonneg (by norm_num) ha₀.le)
        _ = 480 * a₀ * Ps_var := by ring
    have hmul : Ps_var ^ (-(1 / ν)) * Ps_var = Ps_var ^ (-(1 / ν - 1)) := by
      rw [← Real.rpow_add_one hPs_var0.ne']; congr 1; ring
    have hexp_dec : Ps_var ^ (-(1 / ν - 1)) ≤ Real.exp (-(a₀ / 3 * (1 / ν - 1))) := by
      rw [Real.rpow_def_of_pos hPs_var0]; refine Real.exp_le_exp.mpr ?_
      have hlog : a₀ / 3 ≤ Real.log Ps_var := (Real.le_log_iff_exp_le hPs_var0).mpr hDir.hPa.1
      have hinv1 : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
      nlinarith only [hlog, hinv1]
    calc Pr₀.μ * Pstar a₀ ≤ (10 ^ 5 * a₀ ^ 6 * Ps_var ^ (-(1 / ν))) * (480 * a₀ * Ps_var) :=
          mul_le_mul hDir.hμ.2 hPst_le (lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha₀) (Real.exp_pos _)) (Pstar_bounds ha1).1).le
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha₀.le 6)) (Real.rpow_nonneg hPs_var0.le _))
      _ = 480 * 10 ^ 5 * a₀ ^ 7 * (Ps_var ^ (-(1 / ν)) * Ps_var) := by ring
      _ = 480 * 10 ^ 5 * a₀ ^ 7 * Ps_var ^ (-(1 / ν - 1)) := by rw [hmul]
      _ ≤ 480 * 10 ^ 5 * a₀ ^ 7 * Real.exp (-(a₀ / 3 * (1 / ν - 1))) :=
          mul_le_mul_of_nonneg_left hexp_dec (mul_nonneg (by norm_num) (pow_nonneg ha₀.le 7))
      _ ≤ 1 := (hA_thr a₀ ha_thr).2.2.2
  -- Differentiability of `Pi_s, Pi_a` at `β₀` and general row statements via `row_offdiag_and_formula_at`
  have hcompIncl : ∀ (Pi_dom : ℝ → H₀ →L[ℂ] Wave2.dom0Submodule ha₀),
      ContDiffOn ℝ 1 Pi_dom (ball β₀ δ₀) →
      HasDerivAt (fun t => (Wave2.dom0Incl ha₀).comp (Pi_dom t))
        (deriv (fun t => (Wave2.dom0Incl ha₀).comp (Pi_dom t)) β₀) β₀ := fun Pi_dom hcd => by
    have hd : HasDerivAt Pi_dom (deriv Pi_dom β₀) β₀ :=
      ((hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))).differentiableAt one_ne_zero).hasDerivAt
    have hd' := Wave2.hasDerivAt_comp_left_clm (Wave2.dom0Incl ha₀) hd
    rwa [hd'.deriv]
  have hd_Pis := hcompIncl Pi_s_dom hPis_cd
  have hd_Pia := hcompIncl Pi_amp_dom hPia_cd
  have hPis_d_n : ‖β₀ • deriv Pi_s β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    linarith only [hProj_bd, norm_nonneg (β₀ • deriv Pi_a β₀)]
  have hPia_d_n : ‖β₀ • deriv Pi_a β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    linarith only [hProj_bd, norm_nonneg (β₀ • deriv Pi_s β₀)]
  have hp_kproj : (a₀ + 1) ^ k_proj ≤ (a₀ + 1) ^ k_row :=
    pow_le_pow_right₀ hT1 (by rw [hkrow_eq]; omega)
  have hp_2kproj : (a₀ + 1) ^ (2 * k_proj) ≤ (a₀ + 1) ^ k_row :=
    pow_le_pow_right₀ hT1 (by rw [hkrow_eq]; exact le_max_left _ _)
  have hp_diag_proj : (a₀ + 1) ^ (k_diag + k_proj) ≤ (a₀ + 1) ^ k_row :=
    pow_le_pow_right₀ hT1 (by rw [hkrow_eq]; exact le_max_right _ _)
  have hCproj2_le : C_proj ^ 2 * (a₀ + 1) ^ (2 * k_proj) ≤ C_row * (a₀ + 1) ^ k_row := by
    have h1 : C_proj ^ 2 ≤ C_row := by
      rw [hCrow_eq]; linarith only [hCproj0, mul_nonneg hCdiag0 hCproj0]
    exact mul_le_mul h1 hp_2kproj (pow_nonneg hT0.le (2 * k_proj)) hCrow0
  have hCproj_le : C_proj * (a₀ + 1) ^ k_proj ≤ C_row * (a₀ + 1) ^ k_row := by
    have h1 : C_proj ≤ C_row := by
      rw [hCrow_eq]; linarith only [sq_nonneg C_proj, mul_nonneg hCdiag0 hCproj0]
    exact mul_le_mul h1 hp_kproj (pow_nonneg hT0.le k_proj) hCrow0
  have hrow_s : ∀ {ψ_t : ℝ → H₀ →L[ℂ] ℂ}, DifferentiableAt ℝ ψ_t β₀ →
      (∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t t (Pi_s t U) = ψ_t t U) → ψ_t β₀ = ψS →
      ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_s β₀)‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
      ∀ {φ_t : ℝ → H₀}, DifferentiableAt ℝ φ_t β₀ →
        (∀ᶠ t in 𝓝 β₀, ψ_t t (φ_t t) = 1) → φ_t β₀ = (φS : H₀) →
        ∀ U, (β₀ • deriv ψ_t β₀) U = ψS ((β₀ • deriv Pi_s β₀) U) - ψS (β₀ • deriv φ_t β₀) * ψS U := by
    intro ψ_t hψd hPiψ hψ0
    obtain ⟨_, hnorm, hform⟩ := row_offdiag_and_formula_at hd_Pis hψd.hasDerivAt hPiψ
      (fun x => by rw [hψ0]; exact hPis_rank1 x)
    rw [hψ0] at hnorm hform
    refine ⟨?_, fun hφd hpair hφ0 U => hform hφd.hasDerivAt hpair hφ0 U⟩
    calc ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_s β₀)‖ ≤ ‖ψS‖ * ‖β₀ • deriv Pi_s β₀‖ := hnorm
      _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * (C_proj * (a₀ + 1) ^ k_proj) :=
          mul_le_mul hψSn hPis_d_n (norm_nonneg _) (mul_nonneg hCproj0 (pow_nonneg hT0.le k_proj))
      _ = C_proj ^ 2 * (a₀ + 1) ^ (2 * k_proj) := by rw [two_mul, pow_add]; ring
      _ ≤ C_row * (a₀ + 1) ^ k_row := hCproj2_le
  have hrow_a : ∀ {ψ_t : ℝ → H₀ →L[ℂ] ℂ}, DifferentiableAt ℝ ψ_t β₀ →
      (∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t t (Pi_a t U) = ψ_t t U) → ψ_t β₀ = ψA →
      ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_a β₀)‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
      ∀ {φ_t : ℝ → H₀}, DifferentiableAt ℝ φ_t β₀ →
        (∀ᶠ t in 𝓝 β₀, ψ_t t (φ_t t) = 1) → φ_t β₀ = (φA : H₀) →
        ∀ U, (β₀ • deriv ψ_t β₀) U = ψA ((β₀ • deriv Pi_a β₀) U) - ψA (β₀ • deriv φ_t β₀) * ψA U := by
    intro ψ_t hψd hPiψ hψ0
    obtain ⟨_, hnorm, hform⟩ := row_offdiag_and_formula_at hd_Pia hψd.hasDerivAt hPiψ
      (fun x => by rw [hψ0]; exact hPia_rank1 x)
    rw [hψ0] at hnorm hform
    refine ⟨?_, fun hφd hpair hφ0 U => hform hφd.hasDerivAt hpair hφ0 U⟩
    calc ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_a β₀)‖ ≤ ‖ψA‖ * ‖β₀ • deriv Pi_a β₀‖ := hnorm
      _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * (C_proj * (a₀ + 1) ^ k_proj) :=
          mul_le_mul hψAn hPia_d_n (norm_nonneg _) (mul_nonneg hCproj0 (pow_nonneg hT0.le k_proj))
      _ = C_proj ^ 2 * (a₀ + 1) ^ (2 * k_proj) := by rw [two_mul, pow_add]; ring
      _ ≤ C_row * (a₀ + 1) ^ k_row := hCproj2_le
  -- Unconditional bound `‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1)^k_row`
  have hℓ_bd : ‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1) ^ k_row := by
    have hnhds' : ball β₀ δ' ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (mem_ball_self hδ'0)
    have hd_ℓ : DifferentiableAt ℝ ℓ_amp β₀ := (hℓ_cd.contDiffAt hnhds').differentiableAt one_ne_zero
    have hd_φ : HasDerivAt φ_amp_dom (deriv φ_amp_dom β₀) β₀ :=
      ((hφ_cd.contDiffAt hnhds').differentiableAt one_ne_zero).hasDerivAt
    have hd_φH : HasDerivAt (fun t => Wave2.dom0Incl ha₀ (φ_amp_dom t))
        (Wave2.dom0Incl ha₀ (deriv φ_amp_dom β₀)) β₀ :=
      ((Wave2.dom0Incl ha₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ hd_φ
    have hform_ℓ := (hrow_a hd_ℓ (Filter.mem_of_superset hnhds' fun t ht => (hprops t ht).1) hℓ_base).2
      hd_φH.differentiableAt (Filter.mem_of_superset hnhds' fun t ht => (hprops t ht).2)
      (by rw [hφ_base, Wave2.dom0Incl_dom0OfDom])
    have hφH_d : β₀ • deriv (fun t => Wave2.dom0Incl ha₀ (φ_amp_dom t)) β₀ =
        Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀) := by
      rw [hd_φH.deriv, (Wave2.dom0Incl ha₀).map_smul_of_tower]
    have hγ_le_poly : ‖ψA (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ ≤ C_diag * (a₀ + 1) ^ k_diag :=
      hγ_bd.trans (by
        have hmul : C_diag * (a₀ + 1) ^ k_diag * Pr₀.μ * Pstar a₀ =
            C_diag * (a₀ + 1) ^ k_diag * (Pr₀.μ * Pstar a₀) := by ring
        rw [hmul]; exact mul_le_of_le_one_right (mul_nonneg hCdiag0 (pow_nonneg hT0.le k_diag)) hμ_Pstar_le1)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCrow0 (pow_nonneg hT0.le k_row)) fun U => ?_
    rw [hform_ℓ U, hφH_d]
    have ht1 : ‖ψA ((β₀ • deriv Pi_a β₀) U)‖ ≤ C_proj ^ 2 * (a₀ + 1) ^ k_row * ‖U‖ := by
      calc ‖ψA ((β₀ • deriv Pi_a β₀) U)‖ ≤ ‖ψA‖ * ‖(β₀ • deriv Pi_a β₀) U‖ := ψA.le_opNorm _
        _ ≤ ‖ψA‖ * (‖β₀ • deriv Pi_a β₀‖ * ‖U‖) := mul_le_mul_of_nonneg_left ((β₀ • deriv Pi_a β₀).le_opNorm U) (norm_nonneg _)
        _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * ((C_proj * (a₀ + 1) ^ k_proj) * ‖U‖) :=
            mul_le_mul hψAn (mul_le_mul_of_nonneg_right hPia_d_n (norm_nonneg U))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hCproj0 (pow_nonneg hT0.le k_proj))
        _ = C_proj ^ 2 * (a₀ + 1) ^ (2 * k_proj) * ‖U‖ := by rw [two_mul, pow_add]; ring
        _ ≤ C_proj ^ 2 * (a₀ + 1) ^ k_row * ‖U‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_2kproj (sq_nonneg C_proj)) (norm_nonneg U)
    have ht2 : ‖ψA (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)) * ψA U‖ ≤
        C_diag * C_proj * (a₀ + 1) ^ k_row * ‖U‖ := by
      rw [norm_mul]
      calc ‖ψA (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ * ‖ψA U‖
          ≤ (C_diag * (a₀ + 1) ^ k_diag) * (‖ψA‖ * ‖U‖) :=
            mul_le_mul hγ_le_poly (ψA.le_opNorm U) (norm_nonneg _) (mul_nonneg hCdiag0 (pow_nonneg hT0.le k_diag))
        _ ≤ (C_diag * (a₀ + 1) ^ k_diag) * (C_proj * (a₀ + 1) ^ k_proj * ‖U‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψAn (norm_nonneg U))
              (mul_nonneg hCdiag0 (pow_nonneg hT0.le k_diag))
        _ = C_diag * C_proj * ((a₀ + 1) ^ k_diag * (a₀ + 1) ^ k_proj) * ‖U‖ := by ring
        _ = C_diag * C_proj * (a₀ + 1) ^ (k_diag + k_proj) * ‖U‖ := by rw [← pow_add]
        _ ≤ C_diag * C_proj * (a₀ + 1) ^ k_row * ‖U‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_diag_proj (mul_nonneg hCdiag0 hCproj0)) (norm_nonneg U)
    have hCsum : C_proj ^ 2 + C_diag * C_proj ≤ C_row := by rw [hCrow_eq]; linarith only [hCproj0]
    calc ‖ψA ((β₀ • deriv Pi_a β₀) U) - ψA (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)) * ψA U‖
        ≤ ‖ψA ((β₀ • deriv Pi_a β₀) U)‖ + ‖ψA (Wave2.dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)) * ψA U‖ := norm_sub_le _ _
      _ ≤ (C_proj ^ 2 + C_diag * C_proj) * (a₀ + 1) ^ k_row * ‖U‖ := by linarith only [ht1, ht2]
      _ ≤ C_row * (a₀ + 1) ^ k_row * ‖U‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsum (pow_nonneg hT0.le k_row)) (norm_nonneg U)
  -- Gaussian density correction bound in `X²`
  have hcoef_le1 : |1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos ha₀, div_le_one ha₀]
    linarith only [ha_vel3, ha800]
  have hmom_bound : ∀ {wu wv : ouDomain ha₀},
      ‖DstarOp ha₀ wu‖ + ‖DstarOp ha₀ wv‖ + ‖ax2Op ha₀ wu‖ + ‖ax2Op ha₀ wv‖ ≤ C_proj * (a₀ + 1) ^ k_proj →
      ‖((1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀ : ℝ) : ℂ) • ax2Op ha₀ wu‖ +
      ‖((1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀ : ℝ) : ℂ) • ax2Op ha₀ wv‖ ≤
        C_row * (a₀ + 1) ^ k_row := fun {wu wv} hgr => by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀| * ‖ax2Op ha₀ wu‖ ≤ ‖ax2Op ha₀ wu‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hcoef_le1
    have h2 : |1 / 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) / a₀| * ‖ax2Op ha₀ wv‖ ≤ ‖ax2Op ha₀ wv‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hcoef_le1
    have h3 : ‖ax2Op ha₀ wu‖ + ‖ax2Op ha₀ wv‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
      linarith only [hgr, norm_nonneg (DstarOp ha₀ wu), norm_nonneg (DstarOp ha₀ wv)]
    linarith only [h1, h2, h3, hCproj_le]
  exact ⟨ha₀, Pr₀, δ', lamS, lamA, φS, φA, ψS, ψA, wuS, wvS, wuA, wvA, Pi_s_dom, Pi_amp_dom,
    φ_amp_dom, hδ'0, D_S, hlamS_neg, D_A, hlamA_pos, hlamA_lt_ra,
    hPis_cd.mono (Metric.ball_subset_ball hδ'_le), hPia_cd.mono (Metric.ball_subset_ball hδ'_le),
    hφ_cd, hℓ_cd, hℓ_base, hφ_base, hrow_s, hrow_a, hγ_bd, hℓ_bd,
    fun p pd x hp => gaussian_density_deriv hdA_β₀ hp,
    hmom_bound hgraphS_n, hmom_bound hgraphA_n⟩

end CentralRowsFamily

end ThermoBlowup.CentralSp
