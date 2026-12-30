/-
# The central count without `det₂`: the fuel Riesz projection and diagonal projections

* The regular part `R_m(z)` of the fuel resolvent is holomorphic on `Re z > -a/16`
  (from `R_m(w) - R_m(z) = (z - w)R_m(z)R_m(w)` and `‖R_m(z)‖ ≤ 12‖I - P_f‖/a`), with
  `R_m' = -R_m²`.
* Hence, from `Φ_z = z⁻¹P_f + R_m(z)`, the fuel Riesz projection on `|z| = r < a/16` is `P_f`,
  which has rank one (`n_T = 1` in Theorem `centralv4:two`).
* The Riesz projection of a diagonal family `R₁(z) × R₂(z)` is the product of the two Riesz
  projections, and its rank is the sum of their ranks.
-/
import ThermoBlowup.CentralTraceScalar
import ThermoBlowup.RedFamily

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace ThermoBlowup

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The regular fuel resolvent is holomorphic -/

section Fuel

/-- The regular part `R_m` as a total function (zero where `Re z < -a/16`). -/
noncomputable def CommonHyp.regResF {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (z : ℂ) :
    𝓗 →L[ℂ] 𝓗 :=
  if hz : -(a / 16) ≤ z.re then H.regRes z hz else 0

lemma CommonHyp.regResF_eq {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {z : ℂ}
    (hz : -(a / 16) ≤ z.re) : H.regResF z = H.regRes z hz := by
  simp only [CommonHyp.regResF, hz, dite_true]

lemma CommonHyp.norm_regResF_le {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec)
    (z : ℂ) :
    ‖H.regResF z‖ ≤ 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / a := by
  unfold CommonHyp.regResF
  split_ifs with hz
  · refine (H.norm_regRes_le z hz).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) ha (by linarith [norm_nonneg z])
  · rw [norm_zero]; positivity

lemma CommonHyp.regResF_identity {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {z w : ℂ}
    (hz : -(a / 16) ≤ z.re) (hw : -(a / 16) ≤ w.re) :
    H.regResF w - H.regResF z = (z - w) • (H.regResF z * H.regResF w) := by
  rw [H.regResF_eq hz, H.regResF_eq hw]
  exact H.regRes_identity z w hz hw

/-- `R_m` is continuous on `Re z > -a/16`. -/
theorem CommonHyp.regResF_continuousAt {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {z : ℂ} (hz : -(a / 16) < z.re) : ContinuousAt H.regResF z := by
  set C := 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / a with hC
  have hC0 : 0 ≤ C := by positivity
  have hev : ∀ᶠ w in 𝓝 z, -(a / 16) ≤ w.re := by
    have : IsOpen {w : ℂ | -(a / 16) < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [this.mem_nhds hz] with w hw
    exact le_of_lt hw
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _) ?_ (g := fun w => ‖w - z‖ * C ^ 2) ?_
  · filter_upwards [hev] with w hw
    rw [H.regResF_identity hz.le hw, norm_smul, norm_sub_rev]
    have h1 := norm_mul_le (H.regResF z) (H.regResF w)
    have h2 := H.norm_regResF_le z
    have h3 := H.norm_regResF_le w
    have h4 : ‖H.regResF z * H.regResF w‖ ≤ C ^ 2 := by
      calc ‖H.regResF z * H.regResF w‖ ≤ ‖H.regResF z‖ * ‖H.regResF w‖ := h1
        _ ≤ C * C := mul_le_mul h2 h3 (norm_nonneg _) hC0
        _ = C ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  · have : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝 z) (𝓝 0) := tendsto_norm_sub_self z
    simpa using this.mul_const (C ^ 2)

/-- **`R_m' = -R_m²`** on `Re z > -a/16`. -/
theorem CommonHyp.regResF_hasDerivAt {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) {z : ℂ} (hz : -(a / 16) < z.re) :
    HasDerivAt H.regResF (-(H.regResF z * H.regResF z)) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : ∀ᶠ w in 𝓝[≠] z, -(a / 16) ≤ w.re ∧ w ≠ z := by
    have h1 : IsOpen {w : ℂ | -(a / 16) < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : ∀ᶠ w in 𝓝 z, -(a / 16) < w.re := h1.mem_nhds hz
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with w hw hwz
    exact ⟨hw.le, hwz⟩
  have hc : Tendsto (fun w => -(H.regResF z * H.regResF w)) (𝓝[≠] z)
      (𝓝 (-(H.regResF z * H.regResF z))) := by
    have := (H.regResF_continuousAt hz).tendsto
    exact ((continuous_const.mul continuous_id).neg.tendsto _).comp
      (this.mono_left nhdsWithin_le_nhds)
  refine hc.congr' ?_
  filter_upwards [hev] with w hw
  rw [slope_def_module, H.regResF_identity hz.le hw.1]
  have hne : w - z ≠ 0 := sub_ne_zero.mpr hw.2
  rw [smul_smul, show (w - z)⁻¹ * (z - w) = -1 by field_simp; ring]
  exact (neg_one_smul ℂ _).symm

theorem CommonHyp.regResF_differentiableOn {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) : DifferentiableOn ℂ H.regResF {z : ℂ | -(a / 16) < z.re} := fun z hz =>
  (H.regResF_hasDerivAt hz).differentiableAt.differentiableWithinAt

/-! ### The fuel Riesz projection about zero -/

/-- **The fuel Riesz projection on `|z| = r < a/16` is `P_f`** (Theorem `centralv4:two`,
`n_T = 1`): `Φ_z = z⁻¹P_f + R_m(z)` with `R_m` holomorphic on the closed disc. -/
theorem rieszP_fuel_eq {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (Vm : Mult)
    (hVm : Vm.f = V) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    {r : ℝ} (hr0 : 0 < r) (hr : r < a / 16) :
    rieszP Φ 0 r = commonProj hvec (F : 𝓗) := by
  have hre : ∀ z ∈ closedBall (0 : ℂ) r, -(a / 16) < z.re := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := Complex.abs_re_le_norm z
    linarith [(abs_le.mp (h1.trans hz)).1]
  have hpt : ∀ z ∈ sphere (0 : ℂ) r, (fun _ => (1 : ℂ)) z • Φ z =
      z⁻¹ • commonProj hvec (F : 𝓗) + H.regResF z := by
    intro z hz
    have hz0 := ne_zero_of_mem_sphere_zero hr0 hz
    have hzre := (hre z (sphere_subset_closedBall hz)).le
    rw [one_smul, fuel_resolvent_eq H Vm hVm HΦ (mem_nonEig_commonLin ha hν1 hν2 H Vm hVm hzre hz0)
      hz0 hzre, H.regResF_eq hzre]
  have hopen : IsOpen {z : ℂ | -(a / 16) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff := H.regResF_differentiableOn
  have hB : closedBall (0 : ℂ) r ⊆ {z : ℂ | -(a / 16) < z.re} := fun z hz => hre z hz
  have hc1 : CircleIntegrable (fun z : ℂ => z⁻¹ • commonProj hvec (F : 𝓗)) 0 r := by
    refine ContinuousOn.circleIntegrable hr0.le ?_
    exact (inv_continuousOn_sphere hr0).smul continuousOn_const
  have hc2 : CircleIntegrable H.regResF 0 r :=
    (hdiff.continuousOn.mono (sphere_subset_closedBall.trans hB)).circleIntegrable hr0.le
  have hzero : (∮ z in C(0, r), H.regResF z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le countable_empty
      (hdiff.continuousOn.mono hB) fun z hz =>
        hdiff.differentiableAt (hopen.mem_nhds (hB (ball_subset_closedBall hz.1)))
  unfold rieszP cInt
  rw [circleIntegral.integral_congr hr0.le hpt, circleIntegral.integral_add hc1 hc2, hzero,
    add_zero, circleIntegral.integral_smul_const, circleIntegral_inv_center hr0, smul_smul,
    inv_mul_cancel₀ two_pi_I_ne, one_smul]

/-- **`P_f` has rank one**. -/
theorem finrank_range_commonProj {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) :
    Module.finrank ℂ (LinearMap.range (commonProj hvec (F : 𝓗) : 𝓗 →ₗ[ℂ] 𝓗)) = 1 := by
  have hF0 : (F : 𝓗) ≠ 0 := by
    intro h
    apply H.hhF
    rw [h, inner_zero_right]
  have hrange : LinearMap.range (commonProj hvec (F : 𝓗) : 𝓗 →ₗ[ℂ] 𝓗) = ℂ ∙ (F : 𝓗) := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨inner ℂ hvec w / inner ℂ hvec (F : 𝓗), by
        rw [ContinuousLinearMap.coe_coe, commonProj_apply]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(F : 𝓗), ?_⟩
      rw [ContinuousLinearMap.coe_coe, commonProj_apply, div_self H.hhF, one_smul]
  rw [hrange, finrank_span_singleton hF0]

end Fuel

/-! ### Diagonal (block) Riesz projections -/

section Diagonal

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]

/-- **The Riesz projection of a diagonal family is diagonal.** -/
theorem rieszP_prodMap {R₁ : ℂ → E₁ →L[ℂ] E₁} {R₂ : ℂ → E₂ →L[ℂ] E₂} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (h1 : ContinuousOn R₁ (sphere c r)) (h2 : ContinuousOn R₂ (sphere c r)) :
    rieszP (fun z => (R₁ z).prodMap (R₂ z)) c r = (rieszP R₁ c r).prodMap (rieszP R₂ c r) := by
  set L := ContinuousLinearMap.prodMapL ℂ E₁ E₁ E₂ E₂ with hL
  have hpair : CircleIntegrable (fun z => (R₁ z, R₂ z)) c r :=
    (h1.prodMk h2).circleIntegrable hr
  have hfst : (∮ z in C(c, r), (R₁ z, R₂ z)).1 = ∮ z in C(c, r), R₁ z := by
    have := clm_circleIntegral (ContinuousLinearMap.fst ℂ (E₁ →L[ℂ] E₁) (E₂ →L[ℂ] E₂)) hpair
    simpa using this.symm
  have hsnd : (∮ z in C(c, r), (R₁ z, R₂ z)).2 = ∮ z in C(c, r), R₂ z := by
    have := clm_circleIntegral (ContinuousLinearMap.snd ℂ (E₁ →L[ℂ] E₁) (E₂ →L[ℂ] E₂)) hpair
    simpa using this.symm
  have hmain : (∮ z in C(c, r), (R₁ z).prodMap (R₂ z)) =
      (∮ z in C(c, r), R₁ z).prodMap (∮ z in C(c, r), R₂ z) := by
    have h := clm_circleIntegral L hpair
    have e1 : (fun z => L (R₁ z, R₂ z)) = fun z => (R₁ z).prodMap (R₂ z) := rfl
    rw [e1] at h
    rw [h]
    show L (∮ z in C(c, r), (R₁ z, R₂ z)) = _
    rw [← Prod.mk.eta (p := ∮ z in C(c, r), (R₁ z, R₂ z)), hfst, hsnd]
    rfl
  unfold rieszP cInt
  simp only [one_smul]
  rw [hmain]
  ext x <;> simp

/-- The range of a product map is the product of the ranges, so ranks add. -/
theorem finrank_range_prodMap {P : E₁ →L[ℂ] E₁} {Q : E₂ →L[ℂ] E₂}
    [FiniteDimensional ℂ (LinearMap.range (P : E₁ →ₗ[ℂ] E₁))]
    [FiniteDimensional ℂ (LinearMap.range (Q : E₂ →ₗ[ℂ] E₂))] :
    Module.finrank ℂ (LinearMap.range ((P.prodMap Q : E₁ × E₂ →L[ℂ] E₁ × E₂) :
      E₁ × E₂ →ₗ[ℂ] E₁ × E₂)) =
      Module.finrank ℂ (LinearMap.range (P : E₁ →ₗ[ℂ] E₁)) +
        Module.finrank ℂ (LinearMap.range (Q : E₂ →ₗ[ℂ] E₂)) := by
  set p := LinearMap.range (P : E₁ →ₗ[ℂ] E₁)
  set q := LinearMap.range (Q : E₂ →ₗ[ℂ] E₂)
  have hr : LinearMap.range ((P.prodMap Q : E₁ × E₂ →L[ℂ] E₁ × E₂) : E₁ × E₂ →ₗ[ℂ] E₁ × E₂) =
      p.prod q := by
    rw [show ((P.prodMap Q : E₁ × E₂ →L[ℂ] E₁ × E₂) : E₁ × E₂ →ₗ[ℂ] E₁ × E₂) =
      (P : E₁ →ₗ[ℂ] E₁).prodMap (Q : E₂ →ₗ[ℂ] E₂) from rfl, LinearMap.range_prodMap]
  let e : (p.prod q) ≃ₗ[ℂ] (p × q) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [hr, e.finrank_eq, Module.finrank_prod]

end Diagonal

end ThermoBlowup
