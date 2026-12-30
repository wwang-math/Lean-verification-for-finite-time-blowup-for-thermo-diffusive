/-
Copyright (c) 2026. All rights reserved.

# The fixed-space realizations of the constructed family: `C¹` Riesz branches

* `fixedOp D₀ β`: the realization of `𝓛_β` on the fixed space `𝓗₀ = X²_{β₀}` with the fixed domain `𝒟₀`;
* `fixedOp_C1`: the relative perturbation `(𝓛_β − 𝓛_{β₀})(z₀ − 𝓛_{β₀})^{-1}` is `C¹` near `β₀`;
* `eventually_compact_res`: compact subsets of the resolvent set stay in the resolvent set;
* **`exists_dom_branch`**: the Riesz projection of a circle in the resolvent set of `𝓛_{β₀}` is `C¹` in
  `ℬ(𝓗₀, 𝒟₀)` near `β₀`.
-/
import ThermoBlowup.RegRealizations

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2

/-! ### Abstract tools -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `C¹` at a point from derivatives near the point that are continuous near the point. -/
lemma contDiffAt_one_of_eventually {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f f' : ℝ → X} {x₀ : ℝ} (h : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x)
    (h' : ∀ᶠ x in 𝓝 x₀, ContinuousAt f' x) : ContDiffAt ℝ 1 f x₀ := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.mp (h.and h')
  exact (contDiffOn_one_of_hasDerivAt isOpen_ball (fun x hx => (h1 x hx).1)
    fun x hx => (h1 x hx).2.continuousWithinAt).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ))

/-- Conversely a `C¹` map has derivatives near the point, continuous there. -/
lemma eventually_of_contDiffAt_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {x₀ : ℝ} (h : ContDiffAt ℝ 1 f x₀) :
    ∀ᶠ x in 𝓝 x₀, HasDerivAt f (deriv f x) x ∧ ContinuousAt (deriv f) x := by
  have h1 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 f x := h.eventually (by simp)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.mp h1
  have h3 : ContDiffOn ℝ 1 f (ball x₀ δ) := fun x hx => (h2 x hx).contDiffWithinAt
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with x hx
  exact ⟨((h2 x hx).differentiableAt one_ne_zero).hasDerivAt,
    continuousAt_deriv_of_contDiffOn_one isOpen_ball h3 hx⟩

/-- On a compact subset of the resolvent set the perturbation factor is uniformly small near `β₀`. -/
lemma eventually_compact_res {U : Set ℂ} {R : ℂ → E →L[ℂ] E} (hRc : ContinuousOn R U) {C : Set ℂ}
    (hC : IsCompact C) (hCU : C ⊆ U) (z₀ : ℂ) {K : ℝ → E →L[ℂ] E} {β₀ : ℝ}
    (hKc : ContinuousAt K β₀) (hK0 : K β₀ = 0) :
    ∀ᶠ β in 𝓝 β₀, ∀ z ∈ C, ‖relComp R (K β) z₀ z‖ < 1 / 2 := by
  have hG : ContinuousOn (fun z => 1 + (z₀ - z) • R z) C :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul (hRc.mono hCU))
  obtain ⟨N, hN⟩ := hC.exists_bound_of_continuousOn hG
  have hN1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKt : Tendsto K (𝓝 β₀) (𝓝 0) := by simpa [hK0] using hKc.tendsto
  have hev : ∀ᶠ β in 𝓝 β₀, ‖K β‖ < 1 / (2 * max N 1) := by
    have h := hKt.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with β hβ z hz
  have h1 : ‖1 + (z₀ - z) • R z‖ ≤ max N 1 := (hN z hz).trans (le_max_left _ _)
  calc ‖relComp R (K β) z₀ z‖ ≤ ‖K β‖ * ‖1 + (z₀ - z) • R z‖ := norm_mul_le _ _
    _ ≤ ‖K β‖ * max N 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ < 1 / (2 * max N 1) * max N 1 := mul_lt_mul_of_pos_right hβ hN1
    _ = 1 / 2 := by field_simp

/-- A point of the resolvent set is not an eigenvalue. -/
lemma not_eigen_of_mem_res {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ}
    {R : ℂ → E →L[ℂ] E} (H : IsResolventOn T U R) {z : ℂ} (hz : z ∈ U) (u : D)
    (hu : T u = z • (u : E)) : (u : E) = 0 := by
  have h := H.left z hz u
  rw [hu, sub_self, map_zero] at h
  exact h.symm

end Abstract

/-! ### The fixed-space realization -/

variable {ν β₀ : ℝ}

/-- **The realization of `𝓛_β` on the fixed space `𝓗₀ = X²_{β₀}`** with the fixed domain. -/
noncomputable def fixedOp (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (β : ℝ) :
    (ouDomain D₀.ha).prod (ouDomain D₀.ha) →ₗ[ℂ] H2Space (refA ν β₀) :=
  driftFamily D₀.ha D₀.hν1 D₀.hν2 D₀.prof.Vm D₀.prof.Bm
    (D₀.prof.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) D₀.hν1))
    (D₀.prof.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) D₀.hν1))
    (ProfileC1.refA canonK canonK' ν) (physMultPert canonK canonK' ν β₀ D₀.ha) β

lemma fixedOp_self (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) : fixedOp D₀ β₀ = D₀.linOp := by
  have e : ProfileC1.refA canonK canonK' ν β₀ - refA ν β₀ = 0 := sub_self _
  unfold fixedOp driftFamily
  rw [physMultPert_self, e, Complex.ofReal_zero, zero_smul, sub_zero]
  show _ + LinearMap.comp (0 : H2Space (refA ν β₀) →ₗ[ℂ] H2Space (refA ν β₀)) _ = _
  rw [LinearMap.zero_comp, add_zero]
  rfl

/-- **The relative perturbation is `C¹`** (`ampparamv4:domain`): for `β₀` past a threshold, every
realization at `β₀` and every base point `z₀` of the resolvent set. -/
theorem fixedOp_C1 (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β₀ > β₁, ∀ (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (z₀ : ℂ)
      (hz₀ : z₀ ∈ nonEig D₀.linOp),
      ∃ K Kd : ℝ → H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀),
        (∀ β g, K β g = fixedOp D₀ β ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩ -
          D₀.linOp ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩) ∧
        K β₀ = 0 ∧
        (∀ β, Kd β = (physOpDomDeriv canonK canonK' ν D₀.ha β).comp
          (dom0Lift D₀.ha (D₀.res z₀) (D₀.hres.mem z₀ hz₀))) ∧
        ∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β ∧ ContinuousAt Kd β := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨hA_cd, hMu_cd, _, hE_cd, hR_cd, _⟩ := hasm_all ν hνI
  refine ⟨β_asm, fun β₀ hβ₀ D₀ z₀ hz₀ => ?_⟩
  obtain ⟨L_dil, hL_dil⟩ := dilProd_comp_bounded D₀.ha (D₀.res z₀) (D₀.hres.mem z₀ hz₀)
  obtain ⟨K, hK⟩ : ∃ K : ℝ → H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀), K = fun β =>
    (-(ProfileC1.refA canonK canonK' ν β - refA ν β₀)) • L_dil +
      (physMultPert canonK canonK' ν β₀ D₀.ha β) * D₀.res z₀ := ⟨_, rfl⟩
  obtain ⟨Kd, hKd⟩ : ∃ Kd : ℝ → H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀), Kd = fun β =>
    (-(deriv (ProfileC1.refA canonK canonK' ν) β)) • L_dil +
      (physMultPertDeriv canonK canonK' ν D₀.ha β) * D₀.res z₀ := ⟨_, rfl⟩
  refine ⟨K, Kd, fun β g => ?_, ?_, fun β => ?_, ?_⟩
  · rw [hK]
    simp only [fixedOp, driftFamily, add_apply, smul_apply, hL_dil, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe]
    have hsm : (-(ProfileC1.refA canonK canonK' ν β - refA ν β₀)) •
        dilProd D₀.ha ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩ =
        -(((ProfileC1.refA canonK canonK' ν β - refA ν β₀ : ℝ) : ℂ) •
          dilProd D₀.ha ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩) := by
      rw [neg_smul]; congr 1
    rw [hsm]
    change _ + physMultPert canonK canonK' ν β₀ D₀.ha β (D₀.res z₀ g) = _
    obtain ⟨A, hA⟩ : ∃ A, A = D₀.linOp ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩ := ⟨_, rfl⟩
    show _ = coupledLin D₀.ha D₀.hν1 D₀.hν2 D₀.prof.Vm D₀.prof.Bm _ _ _ - _ + _ - _
    change _ = D₀.linOp ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩ - _ + _ -
      D₀.linOp ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩
    rw [← hA]
    abel
  · rw [hK]
    apply ContinuousLinearMap.ext
    intro g
    have e : ProfileC1.refA canonK canonK' ν β₀ - refA ν β₀ = 0 := sub_self _
    show (-(ProfileC1.refA canonK canonK' ν β₀ - refA ν β₀)) • L_dil g +
      physMultPert canonK canonK' ν β₀ D₀.ha β₀ (D₀.res z₀ g) = 0
    rw [physMultPert_self, e, neg_zero, zero_smul, zero_apply, add_zero]
  · apply ContinuousLinearMap.ext
    intro g
    have hR0_eq : dom0Incl D₀.ha (dom0Lift D₀.ha (D₀.res z₀) (D₀.hres.mem z₀ hz₀) g) = D₀.res z₀ g :=
      congrArg (fun T : H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀) => T g)
        (dom0Incl_comp_dom0Lift D₀.ha (D₀.res z₀) (D₀.hres.mem z₀ hz₀))
    have hto : dom0ToDom D₀.ha (dom0Lift D₀.ha (D₀.res z₀) (D₀.hres.mem z₀ hz₀) g) =
        ⟨D₀.res z₀ g, D₀.hres.mem z₀ hz₀ g⟩ := Subtype.ext hR0_eq
    rw [hKd]
    simp only [physOpDomDeriv, add_apply, smul_apply, ContinuousLinearMap.comp_apply, hL_dil,
      dom0Dil_apply, hto, hR0_eq]
    rfl
  · obtain ⟨hM_cd, hM_d⟩ := physMultPert_C1 D₀.ha (β₀ := β₀) hMu_cd hE_cd hR_cd
    filter_upwards [isOpen_Ioi.mem_nhds hβ₀] with β hβ
    have hAO := hA_cd.mono Ioi_subset_Ici_self
    have hdA : HasDerivAt (ProfileC1.refA canonK canonK' ν)
        (deriv (ProfileC1.refA canonK canonK' ν) β) β :=
      ((hAO.contDiffAt (isOpen_Ioi.mem_nhds hβ)).differentiableAt one_ne_zero).hasDerivAt
    have hcA' : ContinuousAt (deriv (ProfileC1.refA canonK canonK' ν)) β :=
      continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hAO hβ
    have hd1 : HasDerivAt (fun t => (-(ProfileC1.refA canonK canonK' ν t - refA ν β₀)) • L_dil)
        ((-(deriv (ProfileC1.refA canonK canonK' ν) β)) • L_dil) β :=
      ((hdA.sub_const (refA ν β₀)).neg).smul_const L_dil
    have hd2 : HasDerivAt (fun t => physMultPert canonK canonK' ν β₀ D₀.ha t * D₀.res z₀)
        (physMultPertDeriv canonK canonK' ν D₀.ha β * D₀.res z₀) β :=
      (hM_d β hβ).1.mul_const (D₀.res z₀)
    have hc1 : ContinuousAt (fun t => (-(deriv (ProfileC1.refA canonK canonK' ν) t)) • L_dil) β :=
      hcA'.neg.smul continuousAt_const
    have hc2 : ContinuousAt (fun t => physMultPertDeriv canonK canonK' ν D₀.ha t * D₀.res z₀) β :=
      (hM_d β hβ).2.mul continuousAt_const
    rw [hK, hKd]
    exact ⟨hd1.add hd2, hc1.add hc2⟩

section Branch

variable {D₀ : ProfileCoupledData ν β₀ (refA ν β₀)} {z₀ : ℂ} (hz₀ : z₀ ∈ nonEig D₀.linOp)
  {K Kd : ℝ → H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀)}

include hz₀ in
/-- **The Riesz projections are `C¹` in `ℬ(𝓗₀, 𝒟₀)`** near `β₀`, for every circle in the resolvent set of
`𝓛_{β₀}` (Lemma `rc9:reg`(c)). -/
theorem exists_dom_branch (hK0 : K β₀ = 0) (hKd : ∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β)
    (hKdc : ∀ᶠ β in 𝓝 β₀, ContinuousAt Kd β) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ nonEig D₀.linOp) :
    ∃ P : ℝ → H2Space (refA ν β₀) →L[ℂ] dom0Submodule D₀.ha, ContDiffAt ℝ 1 P β₀ ∧
      (dom0Incl D₀.ha).comp (P β₀) = rieszP D₀.res c r ∧
      ∀ᶠ β in 𝓝 β₀, (dom0Incl D₀.ha).comp (P β) = rieszP (pertRes D₀.res (K β) z₀) c r := by
  have hRc : ContinuousOn D₀.res (sphere c r) := D₀.hres_diff.continuousOn.mono hS
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • D₀.res z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  have hC1 := leftPertInt_C1 hr hGc hRc z₀ hK0 hKd hKdc
  obtain ⟨R₀d, hR₀d⟩ : ∃ A, A = dom0Lift D₀.ha (D₀.res z₀) (D₀.hres.mem z₀ hz₀) := ⟨_, rfl⟩
  have hcomp : (dom0Incl D₀.ha).comp R₀d = D₀.res z₀ := by
    rw [hR₀d]; exact dom0Incl_comp_dom0Lift D₀.ha _ _
  have hsm := eventually_compact_res D₀.hres_diff.continuousOn (isCompact_sphere c r) hS z₀
    hKd.self_of_nhds.continuousAt hK0
  have hident : ∀ β, (∀ z ∈ sphere c r, ‖relComp D₀.res (K β) z₀ z‖ < 1 / 2) →
      (dom0Incl D₀.ha).comp (R₀d.comp
        (leftPertInt (fun z => 1 + (z₀ - z) • D₀.res z) D₀.res (K β) z₀ c r)) =
        rieszP (pertRes D₀.res (K β) z₀) c r := by
    intro β hβ
    rw [rieszP_pert_rebase D₀.hres hr hz₀ hS hRc fun z hz =>
      isUnit_one_sub_of_norm_lt_one ((hβ z hz).trans (by norm_num)),
      ← ContinuousLinearMap.comp_assoc, hcomp]
    rfl
  refine ⟨fun β => R₀d.comp (leftPertInt (fun z => 1 + (z₀ - z) • D₀.res z) D₀.res (K β) z₀ c r),
    ?_, ?_, ?_⟩
  · exact contDiffAt_one_of_eventually (hC1.mono fun β h => hasDerivAt_comp_left_clm R₀d h.1)
      (hC1.mono fun β h => continuousAt_comp_left_clm R₀d h.2)
  · rw [hident β₀ hsm.self_of_nhds]
    have e : pertRes D₀.res (K β₀) z₀ = D₀.res := by
      funext z; simp [pertRes, relComp, hK0]
    rw [e]
  · exact hsm.mono hident

end Branch

end ThermoBlowup.Reg
