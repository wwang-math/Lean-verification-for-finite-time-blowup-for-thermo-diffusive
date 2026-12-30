/-
# The central count without `det₂`: the data of the constructed family on the central circle

For the constructed family, on the central circle `|z| = ρa` (`0 < ρ ≤ 1/32`):

* the outer coefficient `c_out` is holomorphic near the circle, does not vanish on it, and its
  loop does not wind about zero (`∮ c_out'/c_out = 0`): `a²c_out(2ab)` is within
  `C/a + μ + 2(1 - ν)/16` of `2(1 - ν)` for `|b| = ρ/2 ≤ 1/64` (Theorem `centralv4:two`);
* collected from one witness: the scalar and coupled resolvent families with their holomorphy,
  the circle in all three resolvent sets, the Birman–Schwinger inverse `‖(I - S_z)⁻¹‖ ≤ Ka²`,
  the reduction estimate `‖US_zU⁻¹ - S₀ - c_out(z)u⟨v, ·⟩‖ ≤ a⁻³`, and the scalar counts
  `n_A = n_T = 1` (`central_count_family_data`).
-/
import ThermoBlowup.CentralTraceBlocks
import ThermoBlowup.RedFamilyCor
import ThermoBlowup.LowOuterCoefficient

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace ThermoBlowup

/-- **The central loop of `c_out` does not wind** (Theorem `centralv4:two`): for large `a` and
small `μ`, `c_out` is holomorphic near `|z| = ρa`, zero-free on it, and `∮ c_out'/c_out = 0`. -/
theorem cout_central_winding {ν μ₀ ρ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 ≤ μ₀)
    (hμ₀s : μ₀ ≤ (1 - ν) / 400) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ a, A₁ ≤ a → ∀ μ ∈ Icc 0 μ₀,
      (∃ U : Set ℂ, IsOpen U ∧ sphere (0 : ℂ) (ρ * a) ⊆ U ∧ DifferentiableOn ℂ (cOut a ν μ) U) ∧
      (∀ z ∈ sphere (0 : ℂ) (ρ * a), cOut a ν μ z ≠ 0) ∧
      (∮ z in C(0, ρ * a), deriv (cOut a ν μ) z / cOut a ν μ z) = 0 := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hK : IsCompact (sphere (0 : ℂ) (ρ / 2)) := isCompact_sphere 0 (ρ / 2)
  have hK0 : ∀ b ∈ sphere (0 : ℂ) (ρ / 2), b ≠ 0 := fun b hb =>
    ne_zero_of_mem_sphere_zero (by positivity) hb
  have hKre : ∀ b ∈ sphere (0 : ℂ) (ρ / 2), -1 < b.re := by
    intro b hb
    rw [mem_sphere_zero_iff_norm] at hb
    have h1 := Complex.abs_re_le_norm b
    rw [hb] at h1
    linarith [(abs_le.mp h1).1]
  obtain ⟨U, hUo, hKU, A₀, C, hA₀, hmain⟩ := lowv4_cexp_holomorphic hν0 hμ₀ hK hK0 hKre
  set A₁ := max A₀ (max 1 (|C| / (1 - ν) + 1)) with hA₁
  refine ⟨A₁, lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _)),
    fun a ha μ hμ => ?_⟩
  have haA₀ : A₀ ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have haC : |C| / (1 - ν) + 1 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha0 : 0 < a := by linarith
  obtain ⟨hdiff, hbound⟩ := hmain a haA₀ μ hμ
  have ha0' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have ha2 : ((a : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 ha0'
  have h2a : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne')
  -- the `z`-picture
  set Uz : Set ℂ := (fun z : ℂ => z / (2 * (a : ℂ))) ⁻¹' U with hUz
  have hUzo : IsOpen Uz := hUo.preimage (continuous_id.div_const _)
  have hS : sphere (0 : ℂ) (ρ * a) ⊆ Uz := by
    intro z hz
    apply hKU
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_div, hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    norm_num
    field_simp
  have hcz : ∀ z, cOut a ν μ z =
      ((a : ℂ) ^ 2)⁻¹ * ((a : ℂ) ^ 2 * cOut a ν μ (2 * a * (z / (2 * (a : ℂ))))) := by
    intro z
    rw [show (2 : ℂ) * a * (z / (2 * a)) = z by field_simp, ← mul_assoc, inv_mul_cancel₀ ha2,
      one_mul]
  have hdz : DifferentiableOn ℂ (cOut a ν μ) Uz := by
    have hcomp : DifferentiableOn ℂ
        (fun z => (a : ℂ) ^ 2 * cOut a ν μ (2 * a * (z / (2 * (a : ℂ))))) Uz :=
      hdiff.comp ((differentiable_id.div_const _).differentiableOn) fun z hz => hz
    exact (hcomp.const_mul (((a : ℂ) ^ 2)⁻¹)).congr fun z _ => hcz z
  -- closeness to `2(1 - ν)` on the circle
  have hclose : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      ‖(a : ℂ) ^ 2 * cOut a ν μ z - (2 * (1 - ν) : ℝ)‖ < ‖((2 * (1 - ν) : ℝ) : ℂ)‖ := by
    intro z hz
    set b := z / (2 * (a : ℂ)) with hb
    have hbK : b ∈ sphere (0 : ℂ) (ρ / 2) := by
      have hz' := hz
      rw [mem_sphere_zero_iff_norm] at hz' ⊢
      rw [hb, norm_div, hz', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      norm_num
      field_simp
    have hzb : (2 : ℂ) * a * b = z := by rw [hb]; field_simp
    have h1 := hbound b hbK
    rw [hzb] at h1
    have hbn : ‖b‖ = ρ / 2 := by rwa [mem_sphere_zero_iff_norm] at hbK
    have hq := quadratic_near_one b
    have hnum := central_disc_numeric (t := ‖b‖) (norm_nonneg b) (by rw [hbn]; linarith)
    have hq' : ‖(2 * (1 - ν) : ℂ) * ((1 - b) * (1 - 2 * b)) - (2 * (1 - ν) : ℂ)‖ ≤
        2 * (1 - ν) * (1 / 16) := by
      rw [show (2 * (1 - ν) : ℂ) * ((1 - b) * (1 - 2 * b)) - (2 * (1 - ν) : ℂ) =
        (2 * (1 - ν) : ℂ) * ((1 - b) * (1 - 2 * b) - 1) by ring, norm_mul]
      have : ‖(2 * (1 - ν) : ℂ)‖ = 2 * (1 - ν) := by
        rw [show (2 * (1 - ν) : ℂ) = ((2 * (1 - ν) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [this]
      exact mul_le_mul_of_nonneg_left (hq.trans hnum.le) (by linarith)
    have hC : C / a + μ ≤ (1 - ν) + (1 - ν) / 400 := by
      have hCa : C / a ≤ 1 - ν := by
        rw [div_le_iff₀ ha0]
        have : |C| ≤ (1 - ν) * (a - 1) := by
          have h := haC
          rw [← le_sub_iff_add_le, div_le_iff₀ h1ν] at h
          linarith
        nlinarith [le_abs_self C]
      linarith [hμ.2]
    have htri : ‖(a : ℂ) ^ 2 * cOut a ν μ z - (2 * (1 - ν) : ℝ)‖ ≤
        ‖(a : ℂ) ^ 2 * cOut a ν μ z - 2 * (1 - ν) * (1 - b) * (1 - 2 * b)‖ +
          ‖(2 * (1 - ν) : ℂ) * ((1 - b) * (1 - 2 * b)) - (2 * (1 - ν) : ℂ)‖ := by
      have e : (a : ℂ) ^ 2 * cOut a ν μ z - ((2 * (1 - ν) : ℝ) : ℂ) =
          ((a : ℂ) ^ 2 * cOut a ν μ z - 2 * (1 - ν) * (1 - b) * (1 - 2 * b)) +
            ((2 * (1 - ν) : ℂ) * ((1 - b) * (1 - 2 * b)) - (2 * (1 - ν) : ℂ)) := by
        push_cast; ring
      rw [e]; exact norm_add_le _ _
    have hw : ‖((2 * (1 - ν) : ℝ) : ℂ)‖ = 2 * (1 - ν) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hw]
    linarith
  have hne : ∀ z ∈ sphere (0 : ℂ) (ρ * a), cOut a ν μ z ≠ 0 := by
    intro z hz h0
    have := hclose z hz
    rw [h0, mul_zero, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  refine ⟨⟨Uz, hUzo, hS, hdz⟩, hne, ?_⟩
  -- the winding
  have hdf : DifferentiableOn ℂ (fun z => (a : ℂ) ^ 2 * cOut a ν μ z) Uz := hdz.const_mul _
  have hzero := integral_logDeriv_near_const (by positivity) hUzo hS hdf hclose
  refine (circleIntegral.integral_congr (by positivity) fun z hz => ?_).trans hzero
  have hdz' : DifferentiableAt ℂ (cOut a ν μ) z := hdz.differentiableAt (hUzo.mem_nhds (hS hz))
  show deriv (cOut a ν μ) z / cOut a ν μ z =
    deriv (fun z => (a : ℂ) ^ 2 * cOut a ν μ z) z / ((a : ℂ) ^ 2 * cOut a ν μ z)
  rw [deriv_const_mul _ hdz', mul_div_mul_left _ _ ha2]

/-! ### The data on the central circle, from one witness -/

/-- **The data of the central circle** `|z| = ρa` used by the trace count of Theorem
`centralv4:two`. -/
structure CentralData {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    (ρ Kc : ℝ) (P : CoupledProfile)
    (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
      Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) : Prop where
  hr : 0 < ρ * a
  hra : ρ * a < a / 16
  HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ
  hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))
  hΓo : IsOpen (nonEig (ouGenLin ha))
  HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ
  hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm))
  hΦo : IsOpen (nonEig (commonLin ha hν1 hν2 P.Vm))
  HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
    (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R
  hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
  hRo : IsOpen (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
  hRc : ∀ z, IsCompactOperator (R z)
  hΓS : sphere (0 : ℂ) (ρ * a) ⊆ nonEig (ouGenLin ha)
  hΦS : sphere (0 : ℂ) (ρ * a) ⊆ nonEig (commonLin ha hν1 hν2 P.Vm)
  hRS : sphere (0 : ℂ) (ρ * a) ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
  hunit : ∀ z ∈ sphere (0 : ℂ) (ρ * a), IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))
  hinv : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
    ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ ≤ Kc * a ^ 2
  hred : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
    ‖conjU U.symm (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) - thresholdOp -
      cOut a ν P.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3
  hrankΓ : Module.finrank ℂ (LinearMap.range (rieszP Γ 0 (ρ * a) :
    Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a))) = 1
  hrankΦ : Module.finrank ℂ (LinearMap.range (rieszP Φ 0 (ρ * a) :
    Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a))) = 1
  hcU : ∃ V : Set ℂ, IsOpen V ∧ sphere (0 : ℂ) (ρ * a) ⊆ V ∧ DifferentiableOn ℂ (cOut a ν P.μ) V
  hc0 : ∀ z ∈ sphere (0 : ℂ) (ρ * a), cOut a ν P.μ z ≠ 0
  hwind : (∮ z in C(0, ρ * a), deriv (cOut a ν P.μ) z / cOut a ν P.μ z) = 0

/-- **Assembling the central data** from the annulus reduction, the annulus inverse bound, the
fuel hypothesis and the winding of `c_out` (abstract in `a`). -/
theorem centralData_of_annulus {a : ℝ} (ha : 0 < a) {ν ρ Kc : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hν : 0 < ν) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (P : CoupledProfile)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (hΓo : IsOpen (nonEig (ouGenLin ha)))
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ)
    (hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)))
    (hΦo : IsOpen (nonEig (commonLin ha hν1 hν2.le P.Vm)))
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
      Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRc : ∀ z, IsCompactOperator (R z))
    {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}
    {F : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK μ F hvec) (hVm : P.Vm.f = V)
    (U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hred : ∀ b ∈ lowAnnulus ρ (3 / 2),
      ‖conjU U.symm (schurOp (P.Sr hν) P.ME (Γ (2 * a * b)) (Φ (2 * a * b))) - thresholdOp -
        cOut a ν P.μ (2 * a * b) • (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3)
    (hinv : ∀ b ∈ lowAnnulus ρ (3 / 2), b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
      IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ (2 * a * b)) (Φ (2 * a * b))) ∧
      ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ (2 * a * b)) (Φ (2 * a * b)))‖ ≤ Kc * a ^ 2)
    (hcU : ∃ V : Set ℂ, IsOpen V ∧ sphere (0 : ℂ) (ρ * a) ⊆ V ∧ DifferentiableOn ℂ (cOut a ν P.μ) V)
    (hc0 : ∀ z ∈ sphere (0 : ℂ) (ρ * a), cOut a ν P.μ z ≠ 0)
    (hwind : (∮ z in C(0, ρ * a), deriv (cOut a ν P.μ) z / cOut a ν P.μ z) = 0) :
    CentralData ha hν1 hν2.le hν ρ Kc P Γ Φ R U := by
  have hr : 0 < ρ * a := mul_pos hρ0 ha
  have hra : ρ * a < a / 16 := by nlinarith
  have ha0' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h2a : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero ha0'
  -- the circle in the annulus
  have hb : ∀ z ∈ sphere (0 : ℂ) (ρ * a), z / (2 * (a : ℂ)) ∈ lowAnnulus ρ (3 / 2) ∧
      2 * (a : ℂ) * (z / (2 * (a : ℂ))) = z := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hn2a : ‖2 * (a : ℂ)‖ = 2 * a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
    have hbn : ‖z / (2 * (a : ℂ))‖ = ρ / 2 := by
      rw [norm_div, hz, hn2a, mul_div_mul_right _ _ ha.ne']
    have hbre : -(ρ / 2) ≤ (z / (2 * (a : ℂ))).re := by
      have h1 := Complex.abs_re_le_norm (z / (2 * (a : ℂ)))
      rw [hbn] at h1
      exact (abs_le.mp h1).1
    refine ⟨⟨by linarith, by rw [hbn]; linarith, by rw [hbn]; linarith⟩, by field_simp⟩
  have hcirc : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) ∧
        ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ ≤ Kc * a ^ 2 ∧
        -(a / 16) ≤ z.re ∧ z ≠ 0 := fun z hz =>
    circle_from_annulus ha hρ0 hρ1 (fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) hinv z
      (by rwa [mem_sphere_zero_iff_norm] at hz)
  have hΓS : sphere (0 : ℂ) (ρ * a) ⊆ nonEig (ouGenLin ha) := fun z hz =>
    mem_nonEig_ouGenLin ha (by linarith [(hcirc z hz).2.2.1]) (hcirc z hz).2.2.2
  have hΦS : sphere (0 : ℂ) (ρ * a) ⊆ nonEig (commonLin ha hν1 hν2.le P.Vm) := fun z hz =>
    mem_nonEig_commonLin ha hν1 hν2.le H P.Vm hVm (hcirc z hz).2.2.1 (hcirc z hz).2.2.2
  have hRS : sphere (0 : ℂ) (ρ * a) ⊆
      nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν) (P.Rm hν)) := by
    intro z hz w hw
    by_contra hw0
    obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2.le P.Vm P.Bm (P.Cm hν) (P.Rm hν)
      (P.Sr hν) P.ME (P.hβ hν) (P.hγ hν) (P.hρ hν) z (Γ z) (Φ z) (HΓ.mem z (hΓS hz))
      (HΓ.right z (hΓS hz)) (HΓ.left z (hΓS hz)) (HΦ.mem z (hΦS hz)) (HΦ.right z (hΦS hz))
      (hΦS hz)).mp ⟨w, hw0, hw⟩
    apply hg0
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp (hcirc z hz).1).1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hSg, sub_self,
      map_zero]
  have hredS : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      ‖conjU U.symm (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν P.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ 1 / a ^ 3 := by
    intro z hz
    have h := hred _ (hb z hz).1
    rwa [(hb z hz).2] at h
  have hrankΓ := finrank_rieszP_thermal ha HΓ hr (by linarith) hΓS
    (hΓd.continuousOn.mono hΓS)
  have hrankΦ : Module.finrank ℂ (LinearMap.range (rieszP Φ 0 (ρ * a) :
      Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a))) = 1 := by
    rw [rieszP_fuel_eq H P.Vm hVm HΦ hr hra]
    exact finrank_range_commonProj H
  exact ⟨hr, hra, HΓ, hΓd, hΓo, HΦ, hΦd, hΦo, HR, hRd, hRo, hRc, hΓS, hΦS, hRS,
    fun z hz => (hcirc z hz).1, fun z hz => (hcirc z hz).2.1, hredS, hrankΓ, hrankΦ, hcU, hc0,
    hwind⟩

/-- **The constructed family satisfies the central data** for all large `β` (Theorem
`centralv4:two`, the inputs of the count). -/
theorem central_count_family_data {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ ρ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.μ ∈ Icc 0 μ₀ ∧
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        CentralData ha hν1 hν2.le (by linarith) ρ Kc P Γ Φ R
          (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ1' : ρ ≤ 1 := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, -, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1' (le_refl (3 / 2 : ℝ))
  have hΩre : ∀ b ∈ closure (lowAnnulus ρ (3 / 2)), -1 < b.re := fun b hb => by
    have := (closure_minimal (lowAnnulus_subset ρ (3 / 2)) (isClosed_lowAnnulusCl ρ (3 / 2)) hb).1
    linarith
  obtain ⟨A, Kc, hKc, hinv⟩ :=
    region_inverse_uniform hν1 hν2 hμ₀.le hμ₀s hΩo hΩK hΩ0 hΩre hΩ1 hΩ2
  obtain ⟨A₁, -, hwind⟩ := cout_central_winding hν1 hν2 hμ₀.le hμ₀s hρ0 hρ1
  obtain ⟨β₁, Kc₁, -, hfr⟩ := lowv4_annulus_family hF hν1 hν2 hμ₀ hμ₀s hρ0 hρ1'
    (le_refl (3 / 2 : ℝ))
  obtain ⟨β₂, hlarge⟩ := family_a_mu_large hF (max A A₁) hμ₀
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  refine ⟨max (max β₁ β₂) β₃, Kc, hKc, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃⟩ := hβ
  obtain ⟨ha, P, Γ, Φ, -, Ps, hPs, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, -, -, hred, -⟩ := hfr β hβ₁
  obtain ⟨haA, -, -⟩ := hlarge β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, -, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨Γ', HΓ', hΓ'd, hΓo, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, hΦo, -⟩ := fuel_resolvent_family ha hν1 hν2.le P.Vm
  obtain ⟨R, HR, hRd, hRo, hRc⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [hPE, hPμ]
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus ρ (3 / 2))
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ0 (lowAnnulus_subset ρ (3 / 2) hb))
    H P.Vm hVm
  obtain ⟨r5, -⟩ := hinv _ ha ((le_max_left _ _).trans haA) P hPμ0
    (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) hΓd hΦd hΩΓ hΩΦ hred
  obtain ⟨hcU, hc0, hw⟩ := hwind _ ((le_max_right _ _).trans haA) P.μ hPμ0
  exact ⟨ha, P, Γ, Φ, R, Ps, hPs, hPμ0, hPE, hPμ, hPF, centralData_of_annulus ha hν1 hν2 hν0 hρ0
    hρ1 P HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc H hVm _ hred r5 hcU hc0 hw⟩

lemma lowAnnulus_mono {ρ₁ ρ₂ B : ℝ} (h : ρ₁ ≤ ρ₂) : lowAnnulus ρ₂ B ⊆ lowAnnulus ρ₁ B :=
  fun _ hb => ⟨hb.1, lt_of_le_of_lt (by linarith) hb.2.1, hb.2.2⟩

/-- **The central data on two nested circles from one witness**: for `0 < ρ₁ ≤ ρ₂ ≤ 1/32`, the
constructed family satisfies `CentralData` on both `|z| = ρ₁a` and `|z| = ρ₂a` with the same
profile and resolvent families. -/
theorem central_count_family_data₂ {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ ρ₁ ρ₂ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ₁) (hρ12 : ρ₁ ≤ ρ₂) (hρ2 : ρ₂ ≤ 1 / 32) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.μ ∈ Icc 0 μ₀ ∧
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        CentralData ha hν1 hν2.le (by linarith) ρ₁ Kc P Γ Φ R
          (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) ∧
        CentralData ha hν1 hν2.le (by linarith) ρ₂ Kc P Γ Φ R
          (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ1 : ρ₁ ≤ 1 / 32 := hρ12.trans hρ2
  have hρ0' : 0 < ρ₂ := lt_of_lt_of_le hρ0 hρ12
  have hρ1' : ρ₁ ≤ 1 := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, -, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1' (le_refl (3 / 2 : ℝ))
  have hΩre : ∀ b ∈ closure (lowAnnulus ρ₁ (3 / 2)), -1 < b.re := fun b hb => by
    have := (closure_minimal (lowAnnulus_subset ρ₁ (3 / 2))
      (isClosed_lowAnnulusCl ρ₁ (3 / 2)) hb).1
    linarith
  obtain ⟨A, Kc, hKc, hinv⟩ :=
    region_inverse_uniform hν1 hν2 hμ₀.le hμ₀s hΩo hΩK hΩ0 hΩre hΩ1 hΩ2
  obtain ⟨A₁, -, hwind₁⟩ := cout_central_winding hν1 hν2 hμ₀.le hμ₀s hρ0 hρ1
  obtain ⟨A₂, -, hwind₂⟩ := cout_central_winding hν1 hν2 hμ₀.le hμ₀s hρ0' hρ2
  obtain ⟨β₁, Kc₁, -, hfr⟩ := lowv4_annulus_family hF hν1 hν2 hμ₀ hμ₀s hρ0 hρ1'
    (le_refl (3 / 2 : ℝ))
  obtain ⟨β₂, hlarge⟩ := family_a_mu_large hF (max A (max A₁ A₂)) hμ₀
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  refine ⟨max (max β₁ β₂) β₃, Kc, hKc, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃⟩ := hβ
  obtain ⟨ha, P, Γ, Φ, -, Ps, hPs, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, -, -, hred, -⟩ := hfr β hβ₁
  obtain ⟨haA, -, -⟩ := hlarge β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, -, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨Γ', HΓ', hΓ'd, hΓo, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, hΦo, -⟩ := fuel_resolvent_family ha hν1 hν2.le P.Vm
  obtain ⟨R, HR, hRd, hRo, hRc⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [hPE, hPμ]
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus ρ₁ (3 / 2))
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ0 (lowAnnulus_subset ρ₁ (3 / 2) hb))
    H P.Vm hVm
  obtain ⟨r5, -⟩ := hinv _ ha ((le_max_left _ _).trans haA) P hPμ0
    (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) hΓd hΦd hΩΓ hΩΦ hred
  obtain ⟨hcU₁, hc0₁, hw₁⟩ := hwind₁ _
    (((le_max_left _ _).trans (le_max_right _ _)).trans haA) P.μ hPμ0
  obtain ⟨hcU₂, hc0₂, hw₂⟩ := hwind₂ _
    (((le_max_right _ _).trans (le_max_right _ _)).trans haA) P.μ hPμ0
  refine ⟨ha, P, Γ, Φ, R, Ps, hPs, hPμ0, hPE, hPμ, hPF,
    centralData_of_annulus ha hν1 hν2 hν0 hρ0 hρ1 P HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc H hVm
      _ hred r5 hcU₁ hc0₁ hw₁,
    centralData_of_annulus ha hν1 hν2 hν0 hρ0' hρ2 P HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hRc H hVm
      _ (fun b hb => hred b (lowAnnulus_mono hρ12 hb))
      (fun b hb hb' => r5 b (lowAnnulus_mono hρ12 hb) hb') hcU₂ hc0₂ hw₂⟩

end ThermoBlowup
