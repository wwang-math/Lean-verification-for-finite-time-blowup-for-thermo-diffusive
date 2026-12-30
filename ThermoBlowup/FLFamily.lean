/-
Copyright (c) 2026. All rights reserved.

# The fixed-low resolvent for the constructed family (Theorem `fixedlowv4:resolvent`)

For a fixed small `0 < ρ ≤ 1/32`, for all large `β` the coupled operator `𝓛` of the constructed
profile has no eigenvalue on the circle `|z| = ρa`, and
`‖(z - 𝓛)⁻¹‖ ≤ K(a + 1)¹⁶/|z|` there (`fixedlow_resolvent_family`). The proof assembles, at every
point `z = 2ab`, `|b| = ρ/2`, of the circle:
* the reduction estimate on the low annulus and the Schur inverse `‖(I - S_z)⁻¹‖ ≤ K_ca²` off the
  frame discs (`family_reduction_at`, `region_inverse_uniform`);
* the fixed-low column `‖Φ_z√r‖ ≤ K₁/√P` (`fl_column_at`, with the compact-parameter Kummer ratio
  `freeH_ratio_annulus`);
* the elimination bound `fl_resolvent_core`, in which `√P` cancels (`fl_cpNres_le`), and the
  polynomial bound (`fl_poly_le`).
Consequently the reduced inverse `𝒯 = -(2πi)⁻¹∮_{|z|=ρa} z⁻¹(z - 𝓛)⁻¹dz` of Theorem `ampv4:theorem`
has `‖𝒯‖ ≤ K(a + 1)¹⁶` (`fixedlow_reduced_inverse_family`).
-/
import ThermoBlowup.FLColumnAt
import ThermoBlowup.FLCircle
import ThermoBlowup.CPCentralProj
import ThermoBlowup.RedFamilyInverse

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FLFamily

/-- The reduced inverse is at most `N/r` when `‖R(z)‖ ≤ N/|z|` on the circle `|z| = r`. -/
lemma redInv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R : ℂ → E →L[ℂ] E} {r N : ℝ} (hr : 0 < r)
    (hR : ∀ z ∈ sphere (0 : ℂ) r, ‖R z‖ ≤ N / ‖z‖) : ‖redInv R r‖ ≤ N / r := by
  have hb : ∀ z ∈ sphere (0 : ℂ) r, ‖(fun z => z⁻¹ • R z) z‖ ≤ N / r / r := by
    intro z hz
    have hzn : ‖z‖ = r := by simpa using hz
    have h1 := hR z hz
    rw [hzn] at h1
    show ‖z⁻¹ • R z‖ ≤ N / r / r
    rw [norm_smul, norm_inv, hzn]
    calc r⁻¹ * ‖R z‖ ≤ r⁻¹ * (N / r) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr.le)
      _ = N / r / r := by ring
  have h := riesz_projection_bound (c := 0) hr.le hb
  unfold redInv cInt
  rw [norm_neg]
  calc _ ≤ r * (N / r / r) := h
    _ = N / r := by field_simp

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **The fixed-low resolvent bound for the constructed family** (Theorem `fixedlowv4:resolvent`):
for fixed `0 < ρ ≤ 1/32` there is `K` such that for all large `β` the circle `|z| = ρa` is free of
eigenvalues of `𝓛` and `‖(z - 𝓛)⁻¹‖ ≤ K(a + 1)¹⁶/|z|` on it. -/
theorem fixedlow_resolvent_family (hF : ColdFamily K K') {ν μ₀ ρ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ KF : ℝ, 0 ≤ KF ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))),
        400 ≤ (mZero K K' β ν).2.2.2.1 ∧
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) ∧
        IsOpen (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) ∧
        sphere (0 : ℂ) (ρ * (mZero K K' β ν).2.2.2.1) ⊆ nonEig (coupledLin ha hν1 hν2.le P.Vm
          P.Bm (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) ∧
        ∀ z ∈ sphere (0 : ℂ) (ρ * (mZero K K' β ν).2.2.2.1),
          ‖R z‖ ≤ KF * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 / ‖z‖ := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hμ₀1 : μ₀ ≤ 1 := by linarith
  have hρ1' : ρ ≤ 1 := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1' (le_refl (3 / 2 : ℝ))
  have hΩre : ∀ b ∈ closure (lowAnnulus ρ (3 / 2)), -1 < b.re := fun b hb => by
    have := (closure_minimal (lowAnnulus_subset ρ (3 / 2)) (isClosed_lowAnnulusCl ρ (3 / 2)) hb).1
    linarith
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨Ainv, Kc, hKc, hinv⟩ :=
    region_inverse_uniform hν1 hν2 hμ₀.le hμ₀s hΩo hΩK hΩ0 hΩre hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ (3 / 2)) (isCompact_lowAnnulusCl ρ (3 / 2))
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M₀ (max (2 / ρ) (2 * (3 / 2))) := ⟨_, rfl⟩
  have hM₀M : M₀ ≤ M := by rw [hM]; exact le_max_left _ _
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  have hM0 : 0 ≤ M := by linarith
  have hMρ : 2 ≤ M * ρ := by
    have : 2 / ρ ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hρ0] at this; linarith
  have hMB : 2 * (3 / 2 : ℝ) ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hM3 : 3 ≤ M := by linarith
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * M + 30) (by linarith)
  obtain ⟨C, hC, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 2 + 5 * M ^ 4 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  obtain ⟨L₀, hL₀1, herr⟩ := reduction_error_eventually M innerC0 C Cf (KN + 96) hM1
    (by linarith) hC.le hCf0
  obtain ⟨Cg, hCg0, β₅, -, hclose⟩ := gauss_close_family hF
  obtain ⟨β₆, hmassF⟩ := reaction_mass_family hF
  obtain ⟨L₆, hL₆⟩ := eventually_pow_le_exp_half 16 (c := 4 * Cg ^ 2 + 1) (by positivity)
  obtain ⟨aK, CK, -, hCK, hkumF⟩ := freeH_ratio_annulus hν0 (ρ₁ := ρ / 4) (ρ₂ := ρ)
    (by positivity) (by linarith)
  -- the constant
  have hcZ : 0 ≤ KN + 96 := by linarith
  have hCrho := Real.sqrt_nonneg Crho
  obtain ⟨KF, hKF⟩ : ∃ KF : ℝ, KF = (63 + 146 * C₁) + (5 + 2 / ρ) * Kc *
      (5 * (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) * (CK + 1) + Cf) *
      ((175 + 148 * C₁) * Real.sqrt (801 * (KN + 96)) + 6 +
        2 * (2 * C₁ * (1 + 7 * Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2))) +
        128 * Real.sqrt 2 * (1 + C₁)) := ⟨_, rfl⟩
  have hKF0 : 0 ≤ KF := by rw [hKF]; positivity
  refine ⟨KF, hKF0, max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆)
    (Real.exp (max (max L₀ A₀) (max (8 * M + 400) (max (max Ainv aK) L₆))))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max (max L₀ A₀) (max (8 * M + 400) (max (max Ainv aK) L₆)) ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨⟨hlL₀, hlA₀⟩, hlM, ⟨hlAi, hlaK⟩, hlL₆⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, -⟩ :=
    hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, -, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.log_le_log hβ0 hβP
  -- the scale `P ≤ 2P_*`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by
    unfold cutZ; have := Fa.hlog; linarith
  have hsmall := Fa.hsmall
  have hε0 := Fa.hε0
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have : 10 ^ 25 * asmEps K K' β ν ≤ 1 / 1000 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith
    linarith
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  have hPβ : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * ((mZero K K' β ν).2.2.2.1 + 4) * β := by
    have h1 := (abs_le.mp Fa.hPβ).2
    linarith
  obtain ⟨-, -, hcl⟩ := hclose β hβ₅ ν hνI
  obtain ⟨hmassI, hmassV, -⟩ := hmassF β hβ₆ ν hνI
  have hLP : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans hlL₀ hlogP
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haA : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haM : 8 * M ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haAi : Ainv ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haK : aK ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hL₆a : L₆ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  obtain ⟨hwin, hfin⟩ := herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν (10 * Pstar (mZero K K' β ν).2.2.2.1) hPs0 hLP ha64 ha3 hνI (by positivity)
    (by linarith)
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun z hz hz0 =>
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzM g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn' : (mZero K K' β ν).2.2.2.1 / M ≤ ‖z‖ := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hCf]
    exact fuel_const_le (by linarith) hM1 hzn' (norm_nonneg _) hPf' (norm_nonneg _) hr
  have hMCf : M * Cf ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.2.2.2.2.2.2.2.2.1
  have hP1w : 1 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.2.2.2.2.2.2.2.1
  have hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ → ‖Φ z‖ ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := by
    intro z hzΦ' hz0 hzre hzM
    have h1 := fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ' hz0 hzre
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnum : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
        12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
          commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 13 * (1 + C₁) := by
      linarith
    have hinv' : 1 / ‖z‖ ≤ M / (mZero K K' β ν).2.2.2.1 := by
      rw [div_le_div_iff₀ hzn ha]; linarith
    have hCfge : 1 + C₁ ≤ Cf := by
      have h1' : 1 ≤ 1 + C₁ := by linarith
      have h2' : 1 + C₁ ≤ (1 + C₁) ^ 4 := by
        calc 1 + C₁ = (1 + C₁) ^ 1 := (pow_one _).symm
          _ ≤ (1 + C₁) ^ 4 := pow_le_pow_right₀ h1' (by norm_num)
      have h3' : 0 ≤ 5 * M ^ 4 * C₁ ^ 4 := by positivity
      rw [hCf]; linarith
    have k1 : M * (1 + C₁) ≤ M * Cf := mul_le_mul_of_nonneg_left hCfge hM0
    have k0 : 0 ≤ M * Cf := by positivity
    have k2 : M * Cf * 64 ≤ M * Cf * (mZero K K' β ν).2.2.2.1 := mul_le_mul_of_nonneg_left ha64 k0
    calc ‖Φ z‖ ≤ _ := h1
      _ = (‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
          12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖) * (1 / ‖z‖) := by ring
      _ ≤ (13 * (1 + C₁)) * (M / (mZero K K' β ν).2.2.2.1) :=
          mul_le_mul hnum hinv' (by positivity) (by positivity)
      _ ≤ M * Cf := by
          rw [mul_div_assoc', div_le_iff₀ ha]
          nlinarith
      _ ≤ _ := hMCf
  have htail13 := htail.trans
    (Real.rpow_le_rpow_of_exponent_le (z := -(13 : ℝ)) hP1w (by linarith))
  have htail21 : (∫ η in (innerC0 - (asmP K K' β ν (mZero K K' β ν) ξm))..(-(KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm))),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η * momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η * momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ≤
      (asmP K K' β ν (mZero K K' β ν) ξm) ^ (-(((20 : ℕ) : ℝ) + 1)) := by
    refine htail.trans (Real.rpow_le_rpow_of_exponent_le hP1w ?_)
    push_cast; linarith
  have hlog1 : 1 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans hL₀1 hLP
  have hred := family_reduction_at hν1 hν2 hμ₀1 ha Pr hPE hPμ0 hPF hPEc hPFc hPFb HΓ HΦ hCf0
    hM₀1 hM₀M haM hMρ hMB hzΦ hΦadj hΦP (hout _ haA) hmax Fa hPs0 ha64 hPstar hrel hhot hc0
    htail13 hcold hKN0 hlog1 hwin hfin
  -- the fixed-low column on the circle
  have hcol := fl_column_at hν1 hν2 hμ₀1 ha Pr hPE hPμ0 hPF hPEc hPFc HΦ hCf0 hM₀1 hM₀M haM hMρ
    hMB hzΦ hΦadj (hout _ haA) hmax Fa hPs0 ha64 hPstar hrel hhot hc0 htail13 hcold hKN0 hlog1
    hwin hfin htail21 ha3 ha400 hM3 hρ0 hρ1 (by linarith) (by positivity) (hkumF _ haK)
  -- the Schur inverse on the circle
  obtain ⟨Γ', HΓ', hΓ'd, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  obtain ⟨R', HR', hR'd, hR'o, -⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  have hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0)
      (Pr.Rm hν0))) :=
    hR'd.congr fun z hz => HR.eq_of_isResolventOn HR' hz
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus ρ (3 / 2))
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ0 (lowAnnulus_subset ρ (3 / 2) hb))
    H Pr.Vm hVm
  obtain ⟨r5, -⟩ := hinv _ ha haAi Pr hPμ0 (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs0) hΓd hΦd hΩΓ
    hΩΦ hred
  -- the pocket-side data
  have hk0 : 0 < β * ν := by positivity
  have hcl1 := close_scaled hk0 (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hcl)
  have hcl2 := close_scaled' hk0 (le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hcl)
  obtain ⟨hPlo, hPhi⟩ := Pstar_bounds ha1
  have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := lt_of_lt_of_le (by positivity) hPlo
  have hη := eta_small ha1 hCg0 hPlo (hL₆ _ hL₆a)
  have hηP := eta_P (Cg := Cg) (a := (mZero K K' β ν).2.2.2.1) hPst0 hPup
  have hη0 : 0 ≤ Cg * (mZero K K' β ν).2.2.2.1 ^ 8 / Real.sqrt (Pstar (mZero K K' β ν).2.2.2.1) := by positivity
  obtain ⟨hmi, hm⟩ := family_mass_Sr Pr hν0 ha hPF hmassI hmassV
  have hFd : (((⟨hcn.toH ha', hcn.mem_ouDomain ha'⟩ : ouDomain ha) :
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      fun x => (asmF K K' β ν (mZero K K' β ν) x : ℂ) :=
    (memLp_complex (hcn.memLp0 ha')).coeFn_toLp
  have hFform := ClassicalNeumann.formNormSq_toH ha' hcn
  have hlogPa : Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤ (mZero K K' β ν).2.2.2.1 := log_Ps_le ha400 hPs0 (by linarith)
  obtain ⟨hSi, hS⟩ := family_rint Fa Pr hν0 hPF hPFb hPstar0 hPs0 hP1w hPstar hKN0 hlog1 hc0
    htail21
  have hEφ := family_mass_E Pr hν0 hPE hPF hm
  have hPμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  have hZ21 : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.1
  have hZ0 : 0 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by linarith
  have hZle : (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤ (KN + 96) * ((mZero K K' β ν).2.2.2.1 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hcZ
  -- the lower bound `a²/P ≤ ρa`
  have hτP : 18 * (mZero K K' β ν).2.2.2.1 * ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.2.2.2.1
  have hZa := fl_Za hKN0 ha3 ha.le
  have hzlow := fl_zlow ha hρ0 hMρ haM hτP hZa hPs0
  -- the circle
  have hK₁0 : 0 ≤ 5 * (6 * (1 + (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) * Real.sqrt Crho + 1) *
      (CK * (mZero K K' β ν).2.2.2.1 ^ 3 + 1) + Cf := by positivity
  have hcirc := fl_circle_core Pr ha ha400 hν1 hν2 hν0 hPμ0.1 hPμ1 HΓ HΦ HR H hPμ.symm hVm hPf'
    hFd hFform hβ0 hPs0 hPβ hcl1 hcl2 hη0 hη hηP hEφ hSi hS hmi hm hρ0 hρ1 hzlow hzΦ hcol r5
    hKc.le hK₁0 hP1w (by linarith : (1 : ℝ) ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm))
  have hτ0 : 0 ≤ 2 * C₁ * (Real.sqrt (2 * (mZero K K' β ν).2.2.2.1) + Real.sqrt (Real.sqrt (64 * (16 + 8 * (mZero K K' β ν).2.2.2.1))) *
      Real.sqrt (1 / 4 + 800 * ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) * (2 * Cg ^ 2 * (mZero K K' β ν).2.2.2.1 ^ 16) * (mZero K K' β ν).2.2.2.1)) := by
    positivity
  have hMw0 : 0 ≤ Kc * (mZero K K' β ν).2.2.2.1 ^ 2 := by positivity
  have hK₁le := fl_K1_le (CK := CK) (Cf := Cf) ha1 hZ0 hZle hCK.le hCf0
  have hτle := fl_tau_le (Cg := Cg) ha1 hC₁0 hZ0 hZle
  have hMwle : Kc * (mZero K K' β ν).2.2.2.1 ^ 2 ≤ Kc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hKc.le
  have hN2 := fl_poly_le ha1 hC₁0 hρ0 hK₁0 hK₁le hMw0 hMwle hτ0 hτle hZ0 hZle
  refine ⟨ha, Pr, Γ, Φ, R, ha400, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, hRd, hR'o,
    fun z hz => (hcirc z hz).1, fun z hz => ?_⟩
  refine (hcirc z hz).2.trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
  rw [hKF]
  exact hN2

set_option maxHeartbeats 4000000 in
/-- **The reduced inverse on the fixed low circle** (Theorem `ampv4:theorem`, the bound
`‖𝒯‖ ≤ N(a)` of equation `ampv4:reducedinverse`): for fixed `0 < ρ ≤ 1/32` there is `K` such
that for all large `β`, `𝒯 = -(2πi)⁻¹∮_{|z|=ρa} z⁻¹(z - 𝓛)⁻¹dz` satisfies `𝓛𝒯 = I - Π`,
`𝒯𝓛 = I - Π` on `D(𝓛)`, `𝒯Π = Π𝒯 = 0` (`Π` the Riesz projection of the disc `|z| < ρa`) and
`‖𝒯‖ ≤ K(a + 1)¹⁶`. -/
theorem fixedlow_reduced_inverse_family (hF : ColdFamily K K') {ν μ₀ ρ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ KT : ℝ, 0 ≤ KT ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))),
        400 ≤ (mZero K K' β ν).2.2.2.1 ∧
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∀ g, ∃ h : redInv R (ρ * (mZero K K' β ν).2.2.2.1) g ∈
            (ouDomain ha).prod (ouDomain ha),
          coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
              (P.Rm (ν := ν) (by linarith)) ⟨_, h⟩ =
            g - rieszP R 0 (ρ * (mZero K K' β ν).2.2.2.1) g) ∧
        redInv R (ρ * (mZero K K' β ν).2.2.2.1) * rieszP R 0 (ρ * (mZero K K' β ν).2.2.2.1) = 0 ∧
        rieszP R 0 (ρ * (mZero K K' β ν).2.2.2.1) * redInv R (ρ * (mZero K K' β ν).2.2.2.1) = 0 ∧
        ‖redInv R (ρ * (mZero K K' β ν).2.2.2.1)‖ ≤ KT * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by
  obtain ⟨KF, hKF0, β₀, hfam⟩ := fixedlow_resolvent_family hF hν1 hν2 hμ₀ hμ₀s hρ0 hρ1
  refine ⟨KF / ρ, by positivity, β₀, fun β hβ => ?_⟩
  obtain ⟨ha, P, Γ, Φ, R, ha400, hPE, hPμ, hPμ0, hPF, -, -, HR, hRd, hRo, hS, hRb⟩ := hfam β hβ
  have hr : 0 < ρ * (mZero K K' β ν).2.2.2.1 := mul_pos hρ0 ha
  obtain ⟨p1, -, p3, p4⟩ := redInv_package HR hRo hRd hr hS
  refine ⟨ha, P, R, ha400, hPE, hPμ, hPμ0, hPF, HR, p1, p3, p4, ?_⟩
  refine (redInv_norm_le hr hRb).trans ?_
  rw [div_le_iff₀ hr]
  have h16 : 0 ≤ KF * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 := by positivity
  have e : KF / ρ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 * (ρ * (mZero K K' β ν).2.2.2.1) =
      KF * ((mZero K K' β ν).2.2.2.1 + 1) ^ 16 * (mZero K K' β ν).2.2.2.1 := by
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 by linarith) h16
  linarith

end FLFamily

end ThermoBlowup
