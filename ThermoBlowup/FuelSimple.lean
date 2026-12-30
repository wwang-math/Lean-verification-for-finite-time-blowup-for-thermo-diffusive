/-
# Theorem `fuelv4:theorem`: the eigenvalues of the natural realization are simple

For the natural realization `T_ν = ν𝒜_b + V` (`b = a/ν`, `V` bounded measurable) on
`X_ν = L²((0, ∞), e^{-bx²/2})`:
* an eigenvector `T_νu = λu` has a `C¹` representative `ŷ` (the Hermite description of the
  domain, `ouRep_domain`) with `ŷ'(0) = 0` and the flux formula
  `m(x)ŷ'(x) = ∫_0^x m ν⁻¹(λ - V)ŷ`;
* uniqueness for this flux equation with zero data (Grönwall) shows that an eigenvector with
  `ŷ(0) = 0` vanishes; hence every eigenspace is one-dimensional (geometric simplicity, the
  "uniqueness of the scalar initial-value problem with `u'(0) = 0`" of the paper);
* by symmetry there are no Jordan chains at a real eigenvalue (algebraic simplicity).
-/
import ThermoBlowup.OUFunctions

open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

/-! ### Uniqueness for the flux equation -/

/-- **Grönwall for the flux equation**: if `z` is continuous on `[0, ∞)`, differentiable on
`(0, ∞)` with a derivative `z'` continuous on `[0, ∞)`, `z(0) = 0`, and on every `[0, R]`,
`‖z'(x)‖ ≤ C∫_0^x‖z‖`, then `z = 0` on `[0, ∞)`. -/
theorem zero_of_deriv_bound {z z' : ℝ → ℂ} (hz : ContinuousOn z (Ici 0))
    (hz' : ContinuousOn z' (Ici 0)) (hd : ∀ x, 0 < x → HasDerivAt z (z' x) x) (h0 : z 0 = 0)
    (hb : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 R, ‖z' x‖ ≤ C * ∫ t in (0 : ℝ)..x, ‖z t‖) :
    ∀ x, 0 ≤ x → z x = 0 := by
  intro x₀ hx₀
  obtain ⟨C, hC, hbd⟩ := hb x₀
  -- the extended norm `g(t) = ‖z(max t 0)‖` and its primitive `φ`
  set g : ℝ → ℝ := fun t => ‖z (max t 0)‖ with hg
  have hgc : Continuous g := by
    refine continuous_norm.comp ?_
    exact hz.comp_continuous (continuous_id.max continuous_const) fun t =>
      mem_Ici.mpr (le_max_right _ _)
  have hgeq : ∀ t, 0 ≤ t → g t = ‖z t‖ := fun t ht => by simp [hg, max_eq_left ht]
  set φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t with hφ
  have hφd : ∀ x, HasDerivAt φ (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  have hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x := fun x hx =>
    intervalIntegral.integral_nonneg hx fun t _ => norm_nonneg _
  have hφmono : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t := by
    intro s t hs hst
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hgc.intervalIntegrable 0 s) (hgc.intervalIntegrable s t)
    have h2 : 0 ≤ ∫ u in s..t, g u := intervalIntegral.integral_nonneg hst fun u _ => norm_nonneg _
    simp only [hφ]; linarith
  -- `‖z(t)‖ ≤ Cx₀φ(t)` on `[0, x₀]`
  have hzb : ∀ t ∈ Icc 0 x₀, ‖z t‖ ≤ C * x₀ * φ t := by
    intro t ht
    have hftc : ∫ s in (0 : ℝ)..t, z' s = z t - z 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (hz.mono Icc_subset_Ici_self)
        (fun s hs => (hd s hs.1).hasDerivWithinAt)
        ((hz'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)
    rw [h0, sub_zero] at hftc
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hmono : ∀ s ∈ Icc (0 : ℝ) t, ‖z' s‖ ≤ C * φ t := by
      intro s hs
      have h1 := hbd s ⟨hs.1, hs.2.trans ht.2⟩
      have h2 : ∫ u in (0 : ℝ)..s, ‖z u‖ = φ s := by
        simp only [hφ]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hs.1] at hu
        exact (hgeq u hu.1).symm
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hφmono s t hs.1 hs.2) hC)
    have hint : IntervalIntegrable (fun s => ‖z' s‖) volume 0 t :=
      ((continuous_norm.comp_continuousOn (hz'.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc
        ht.1
    calc ∫ s in (0 : ℝ)..t, ‖z' s‖ ≤ ∫ s in (0 : ℝ)..t, C * φ t :=
          intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const hmono
      _ = t * (C * φ t) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ x₀ * (C * φ t) := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hC (hφ0 t ht.1))
      _ = C * x₀ * φ t := by ring
  -- Grönwall for `φ`
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := φ) (f' := g) (δ := 0)
    (K := C * x₀) (ε := 0) (a := 0) (b := x₀)
    (fun t _ => (hφd t).continuousAt.continuousWithinAt)
    (fun t _ => (hφd t).hasDerivWithinAt) (by simp [hφ])
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (hφ0 t ht.1), add_zero, max_eq_left ht.1]
      exact hzb t ⟨ht.1, ht.2.le⟩)
  have hφz : φ x₀ = 0 := by
    have := hgr x₀ ⟨hx₀, le_rfl⟩
    rw [gronwallBound_ε0_δ0, Real.norm_eq_abs] at this
    exact le_antisymm (le_trans (le_abs_self _) this) (hφ0 x₀ hx₀)
  have := hzb x₀ ⟨hx₀, le_rfl⟩
  rw [hφz, mul_zero] at this
  exact norm_le_zero_iff.mp this

/-- **The flux equation gives the derivative bound**: if `m(x)z'(x) = ∫_0^x m q z` with `q`
measurable and `‖q‖ ≤ Q`, `z` continuous, then `‖z'(x)‖ ≤ e^{bR²/2}Q∫_0^x‖z‖` on `[0, R]`. -/
lemma flux_deriv_bound_ou {b Q : ℝ} (hb : 0 ≤ b) {z z' q : ℝ → ℂ} (hz : ContinuousOn z (Ici 0))
    (hqm : Measurable q) (hq : ∀ t, ‖q t‖ ≤ Q)
    (hflux : ∀ x, 0 ≤ x → (ouW b x : ℂ) * z' x =
      ∫ t in (0 : ℝ)..x, (ouW b t : ℂ) * (q t * z t)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 R, ‖z' x‖ ≤ C * ∫ t in (0 : ℝ)..x, ‖z t‖ := by
  have hQ : 0 ≤ Q := le_trans (norm_nonneg _) (hq 0)
  refine ⟨exp (b * R ^ 2 / 2) * Q, by positivity, fun x hx => ?_⟩
  have hfl := hflux x hx.1
  have hw : 0 < ouW b x := ouW_pos b x
  have hzc : ContinuousOn z (Icc 0 x) := hz.mono fun t ht => ht.1
  have hint2 : IntervalIntegrable (fun t => ‖z t‖) volume 0 x :=
    (continuous_norm.comp_continuousOn hzc).intervalIntegrable_of_Icc hx.1
  have hbound : ∀ t ∈ Icc (0 : ℝ) x, ‖(ouW b t : ℂ) * (q t * z t)‖ ≤ Q * ‖z t‖ := by
    intro t _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos b t)]
    have h1 : ouW b t ≤ 1 := by
      unfold ouW; rw [Real.exp_le_one_iff]; have := sq_nonneg t; nlinarith
    have h2 := hq t
    calc ouW b t * (‖q t‖ * ‖z t‖) ≤ 1 * (Q * ‖z t‖) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity)
            zero_le_one
      _ = Q * ‖z t‖ := one_mul _
  have hint1 : IntervalIntegrable (fun t => ‖(ouW b t : ℂ) * (q t * z t)‖) volume 0 x := by
    refine (hint2.const_mul Q).mono_fun ?_ ?_
    · have hm : AEStronglyMeasurable (fun t => (ouW b t : ℂ) * (q t * z t))
          (volume.restrict (uIoc 0 x)) := by
        refine ((Complex.continuous_ofReal.comp (continuous_ouW b)).aestronglyMeasurable).mul
          (hqm.aestronglyMeasurable.mul ?_)
        rw [uIoc_of_le hx.1]
        exact (hzc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hm.norm
    · rw [uIoc_of_le hx.1]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => ?_)
      beta_reduce
      rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hQ (norm_nonneg _))]
      exact hbound t (Ioc_subset_Icc_self ht)
  have h1 : ouW b x * ‖z' x‖ ≤ Q * ∫ t in (0 : ℝ)..x, ‖z t‖ := by
    have := congrArg norm hfl
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw] at this
    rw [this, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    exact intervalIntegral.integral_mono_on hx.1 hint1 (hint2.const_mul Q) hbound
  have hwinv : (ouW b x)⁻¹ ≤ exp (b * R ^ 2 / 2) := by
    rw [ouW, ← Real.exp_neg, neg_neg]
    apply exp_le_exp.mpr
    have : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
    have := hb
    nlinarith
  have hI : 0 ≤ ∫ t in (0 : ℝ)..x, ‖z t‖ := intervalIntegral.integral_nonneg hx.1 fun t _ => norm_nonneg _
  calc ‖z' x‖ = (ouW b x)⁻¹ * (ouW b x * ‖z' x‖) := by field_simp
    _ ≤ (ouW b x)⁻¹ * (Q * ∫ t in (0 : ℝ)..x, ‖z t‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hw.le)
    _ ≤ exp (b * R ^ 2 / 2) * (Q * ∫ t in (0 : ℝ)..x, ‖z t‖) :=
        mul_le_mul_of_nonneg_right hwinv (by positivity)
    _ = exp (b * R ^ 2 / 2) * Q * ∫ t in (0 : ℝ)..x, ‖z t‖ := by ring


/-! ### Eigenvectors of the natural realization -/

section Eigen

variable {b : ℝ} {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K}

/-- **Linearity of the continuous representative** on the Hermite domain. -/
lemma ouRep_lin (hb : 0 < b) (u v : ouDomain hb) (α β : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ouRep hb ((α • u + β • v : ouDomain hb) : Lp ℂ 2 (ouMeasure b)) x =
      α * ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x + β * ouRep hb (v : Lp ℂ 2 (ouMeasure b)) x := by
  have h1 := tendsto_partial_sum hb (mem_formDomain_of_ouDomain hb u) hx
  have h2 := tendsto_partial_sum hb (mem_formDomain_of_ouDomain hb v) hx
  have h3 := tendsto_partial_sum hb (mem_formDomain_of_ouDomain hb (α • u + β • v)) hx
  have h4 := (h1.const_mul α).add (h2.const_mul β)
  refine tendsto_nhds_unique h3 (h4.congr fun N => ?_)
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The flux formula for an eigenvector**: `m(x)ŷ'(x) = ∫_0^x m ν⁻¹(λ - V)ŷ`. -/
lemma eigen_flux (hν : 0 < ν) (l : ℂ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure b))) {x : ℝ} (hx : 0 ≤ x) :
    (ouW b x : ℂ) * ouRepD hb u x =
      ∫ t in (0 : ℝ)..x, (ouW b t : ℂ) * (((ν : ℂ)⁻¹ * (l - V t)) *
        ouRep hb (u : Lp ℂ 2 (ouMeasure b)) t) := by
  obtain ⟨-, -, -, hflux⟩ := ouRep_domain hb u
  rw [hflux x hx, setIntegral_ouMeasure_Ioc hx]
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hgen : ouGen hb u = (ν : ℂ)⁻¹ • (l • (u : Lp ℂ 2 (ouMeasure b)) -
      mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b))) := by
    rw [fuelOp] at hu
    rw [← hu, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hν', one_smul]
  have hae : ((ouGen hb u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) =ᵐ[ouMeasure b]
      fun t => ((ν : ℂ)⁻¹ * (l - V t)) * ouRep hb (u : Lp ℂ 2 (ouMeasure b)) t := by
    rw [hgen]
    obtain ⟨-, hrep, -, -⟩ := ouRep_spec hb (mem_formDomain_of_ouDomain hb u)
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (l • (u : Lp ℂ 2 (ouMeasure b)) -
        mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b))),
      Lp.coeFn_sub (l • (u : Lp ℂ 2 (ouMeasure b))) (mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b))),
      Lp.coeFn_smul l (u : Lp ℂ 2 (ouMeasure b)), mulOp_ae V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b)),
      hrep] with t h1 h2 h3 h4 h5
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  have hae' := (ouMeasure_ac b).ae_le hae
  have hae'' : ∀ᵐ t ∂(volume.restrict (Ioc 0 x)),
      ((ouGen hb u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) t =
        ((ν : ℂ)⁻¹ * (l - V t)) * ouRep hb (u : Lp ℂ 2 (ouMeasure b)) t :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae'
  refine integral_congr_ae ?_
  filter_upwards [hae''] with t ht
  rw [ht]

/-- The eigenvector's representative satisfies the derivative bound of the Grönwall lemma. -/
lemma eigen_deriv_bound (hν : 0 < ν) (l : ℂ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure b))) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 R,
      ‖ouRepD hb u x‖ ≤ C * ∫ t in (0 : ℝ)..x, ‖ouRep hb (u : Lp ℂ 2 (ouMeasure b)) t‖ := by
  refine flux_deriv_bound_ou (Q := ν⁻¹ * (‖l‖ + K)) (q := fun t => (ν : ℂ)⁻¹ * (l - V t)) hb.le
    (ouRep_spec hb (mem_formDomain_of_ouDomain hb u)).1
    (measurable_const.mul (measurable_const.sub (Complex.measurable_ofReal.comp hV)))
    (fun t => ?_) (fun x hx => eigen_flux hν l u hu hx) R
  beta_reduce
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_nonneg.mpr hν.le)
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [hK t]

/-- **An eigenvector whose representative vanishes at `0` is zero** (uniqueness for the scalar
initial-value problem with `u(0) = u'(0) = 0`). -/
theorem eigen_zero_of_zero (hν : 0 < ν) (l : ℂ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure b)))
    (h0 : ouRep hb (u : Lp ℂ 2 (ouMeasure b)) 0 = 0) : (u : Lp ℂ 2 (ouMeasure b)) = 0 := by
  obtain ⟨hc, hrep, -, -⟩ := ouRep_spec hb (mem_formDomain_of_ouDomain hb u)
  obtain ⟨hc', -, hd, -⟩ := ouRep_domain hb u
  have hz := zero_of_deriv_bound hc hc' hd h0 (eigen_deriv_bound hν l u hu)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hrep, ae_ouMeasure_of_pos (b := b) fun x hx => hx] with x h1 h2
  rw [h1, hz x h2.le]; rfl

/-- **Every eigenvalue of `T_ν` is geometrically simple**: two eigenvectors for the same
eigenvalue are proportional. -/
theorem eigen_simple (hν : 0 < ν) (l : ℂ) (u₁ u₂ : ouDomain hb)
    (h1 : fuelOp hb ν V hV hK0 hK u₁ = l • (u₁ : Lp ℂ 2 (ouMeasure b)))
    (h2 : fuelOp hb ν V hV hK0 hK u₂ = l • (u₂ : Lp ℂ 2 (ouMeasure b)))
    (hne : (u₁ : Lp ℂ 2 (ouMeasure b)) ≠ 0) :
    ∃ c : ℂ, (u₂ : Lp ℂ 2 (ouMeasure b)) = c • (u₁ : Lp ℂ 2 (ouMeasure b)) := by
  set α := ouRep hb (u₁ : Lp ℂ 2 (ouMeasure b)) 0 with hα
  set β := ouRep hb (u₂ : Lp ℂ 2 (ouMeasure b)) 0 with hβ
  have hα0 : α ≠ 0 := fun h => hne (eigen_zero_of_zero hν l u₁ h1 h)
  set w : ouDomain hb := α • u₂ + (-β) • u₁ with hw
  have hTw : fuelOp hb ν V hV hK0 hK w = l • (w : Lp ℂ 2 (ouMeasure b)) := by
    rw [hw, fuelOp_add, fuelOp_smul, fuelOp_smul, h1, h2, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, smul_add, smul_comm α l, smul_comm (-β) l]
  have hw0 : ouRep hb (w : Lp ℂ 2 (ouMeasure b)) 0 = 0 := by
    rw [hw, ouRep_lin hb u₂ u₁ α (-β) le_rfl, ← hα, ← hβ]; ring
  have hz := eigen_zero_of_zero hν l w hTw hw0
  rw [hw, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero] at hz
  refine ⟨β / α, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← hz, smul_smul, inv_mul_cancel₀ hα0, one_smul]

/-- **No Jordan chains at a real eigenvalue** (algebraic simplicity, by symmetry of `T_ν`): if
`T_νu = λu` with `λ` real and `(T_ν - λ)w = u`, then `u = 0`. -/
theorem eigen_no_jordan (l : ℝ) (u w : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b)))
    (hw : fuelOp hb ν V hV hK0 hK w - (l : ℂ) • (w : Lp ℂ 2 (ouMeasure b)) =
      (u : Lp ℂ 2 (ouMeasure b))) : (u : Lp ℂ 2 (ouMeasure b)) = 0 := by
  have hs := inner_fuelOp hb ν V hV hK0 hK u w
  rw [hu, inner_smul_left, Complex.conj_ofReal] at hs
  have h : inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (u : Lp ℂ 2 (ouMeasure b)) = 0 := by
    calc inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (u : Lp ℂ 2 (ouMeasure b)) =
          inner ℂ (u : Lp ℂ 2 (ouMeasure b))
            (fuelOp hb ν V hV hK0 hK w - (l : ℂ) • (w : Lp ℂ 2 (ouMeasure b))) := by rw [hw]
      _ = 0 := by rw [inner_sub_right, inner_smul_right, hs, sub_self]
  exact inner_self_eq_zero.mp h

end Eigen


/-- **Theorem `fuelv4:theorem`: every eigenvalue of the natural realization is real and simple**
(for the profile hypotheses `FuelHyp`): an eigenvalue `λ` with eigenvector `u ≠ 0` is real, its
eigenspace is `ℂu`, and there is no Jordan chain `(T_ν - λ)w = u`. -/
theorem FuelHyp.eigen_real_simple {b : ℝ} {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V}
    {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain hb}
    (H : FuelHyp hb ν V hV hK0 hK μ F) (l : ℂ) (u : ouDomain hb)
    (hu0 : (u : Lp ℂ 2 (ouMeasure b)) ≠ 0)
    (hl : fuelOp hb ν V hV hK0 hK u = l • (u : Lp ℂ 2 (ouMeasure b))) :
    l.im = 0 ∧ (∀ v : ouDomain hb, fuelOp hb ν V hV hK0 hK v = l • (v : Lp ℂ 2 (ouMeasure b)) →
      ∃ c : ℂ, (v : Lp ℂ 2 (ouMeasure b)) = c • (u : Lp ℂ 2 (ouMeasure b))) ∧
      ∀ w : ouDomain hb, fuelOp hb ν V hV hK0 hK w - l • (w : Lp ℂ 2 (ouMeasure b)) ≠
        (u : Lp ℂ 2 (ouMeasure b)) := by
  have him := (fuelOp_eigen (hb := hb) (hV := hV) (hK0 := hK0) (hK := hK) H.hν.le H.hVμ H.hgap F
    H.hF H.hF0 u hu0 l hl).1
  have hlr : l = (l.re : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨him, fun v hv => eigen_simple H.hν l u v hl hv hu0, fun w hw => ?_⟩
  rw [hlr] at hl hw
  exact hu0 (eigen_no_jordan l.re u w hl hw)

end ThermoBlowup
