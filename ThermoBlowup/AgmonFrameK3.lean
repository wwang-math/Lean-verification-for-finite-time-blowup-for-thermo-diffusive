/-
# Task F, part 3: the thermal kernel `Γ_z^{phys}`, its `y`-derivative and the frame kernel

For the thermal data and `z ∈ Good`, `k_x` is the kernel row of `Γ_z` at `x`
(`√m(x)(Γ_zg)^(x) = ⟨k_x, g⟩`); it is the kernel column of `Γ_{z̄}` (`thermal_row_eq_col`), so it
lies in the form domain, with the Agmon bounds of its values and of its weak derivative
(`thermal_row_M0`, `thermal_row_M1`).

* `thermalG z x y = conj(√m(y)k̂_x(y))` is the common-conjugated kernel `Ĝ_z(x, y)`, and
  `thermalPhys = √(m(y)/m(x))Ĝ_z` the physical kernel: `(Γ_zg)^(x) = ∫_0^∞ Γ_z^{phys}(x, y)g(y)dy`
  (`thermal_phys_repr`); it agrees a.e. in `y` with the round-1 kernel (`thermalG_ae`).
* `thermalGD`, `thermalPhysD` are their `y`-derivatives, built from the weak derivative of `k_x`;
  they are honest derivatives: `Ĝ_z(x, t) - Ĝ_z(x, s) = ∫_s^t ∂_yĜ_z(x, y)dy` and the same for
  `Γ_z^{phys}` (`thermalG_ftc`, `thermalPhys_ftc`).
* `frameKernel = ((1-ν)z - μ)Γ_z^{phys} - (1-ν)a∂_y(yΓ_z^{phys})`, the kernel `𝓕_z` of the lemma.
* `thermal_dil_repr`: `(Γ_z(x∂ₓY))^(x) = -∫_0^∞ ∂_y(yΓ_z^{phys}(x, y))Y(y)dy` for `Y` in the
  Hermite domain (the integration by parts of the frame identity).
-/
import ThermoBlowup.AgmonFrameK2

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The kernel rows of `Γ_z` -/

lemma norm_conj_eq (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z

lemma thermal_row_form (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ} (hx : 0 ≤ x) :
    (thermalData ha).row z x ∈ formDomain ha := by
  rw [thermal_row_eq_col ha h hx]
  exact (ScalarData.col_spec h.conj hx).2.2.2.2.1

/-- `∫ e^{2c√R|t - x|}|k_x|² dm ≤ 2¹²/(R√R)` for the rows of `Γ_z`. -/
lemma thermal_row_M0 (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t => Real.exp (2 * (√‖z‖ / 65) * |t - x|) *
      ‖((thermalData ha).row z x : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) ∧
    ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) * ‖((thermalData ha).row z x : ℝ → ℂ) t‖ ^ 2
      ∂(ouMeasure a) ≤ 2 ^ 12 / (‖z‖ * √‖z‖) := by
  rw [thermal_row_eq_col ha h hx]
  have := ScalarData.col_weighted_sq h.conj hx
  rwa [norm_conj_eq] at this

/-- `∫ e^{2c√R|t - x|}|k_x'|² dm ≤ 2¹⁴/√R` for the rows of `Γ_z`. -/
lemma thermal_row_M1 (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t => Real.exp (2 * (√‖z‖ / 65) * |t - x|) *
      ‖(wDer ha ((thermalData ha).row z x) : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) ∧
    ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - x|) *
      ‖(wDer ha ((thermalData ha).row z x) : ℝ → ℂ) t‖ ^ 2 ∂(ouMeasure a) ≤ 2 ^ 14 / √‖z‖ := by
  rw [thermal_row_eq_col ha h hx]
  have := ScalarData.col_deriv_weighted h.conj hx
  rwa [norm_conj_eq] at this

/-! ### The kernels -/

/-- **The common-conjugated thermal kernel** `Ĝ_z(x, y) = conj(√m(y)k̂_x(y))`. -/
noncomputable def thermalG (ha : 0 < a) (z : ℂ) (x y : ℝ) : ℂ :=
  conj (conjRep ha ((thermalData ha).row z x) y)

/-- **Its `y`-derivative** `∂_yĜ_z(x, y) = conj(√m(y)(k̂_x'(y) - (ay/2)k̂_x(y)))`, with the weak
derivative `k̂_x'`. -/
noncomputable def thermalGD (ha : 0 < a) (z : ℂ) (x y : ℝ) : ℂ :=
  conj ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * ((wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y -
    ((a * y / 2 : ℝ) : ℂ) * ouRep ha ((thermalData ha).row z x) y))

/-- **The physical thermal kernel** `Γ_z^{phys}(x, y) = √(m(y)/m(x))Ĝ_z(x, y)`. -/
noncomputable def thermalPhys (ha : 0 < a) (z : ℂ) (x y : ℝ) : ℂ :=
  (Real.exp (a * x ^ 2 / 4) : ℂ) * (Real.exp (-(a * y ^ 2) / 4) : ℂ) * thermalG ha z x y

/-- **Its `y`-derivative** `∂_yΓ_z^{phys} = √(m(y)/m(x))(∂_yĜ_z - (ay/2)Ĝ_z)`. -/
noncomputable def thermalPhysD (ha : 0 < a) (z : ℂ) (x y : ℝ) : ℂ :=
  (Real.exp (a * x ^ 2 / 4) : ℂ) * (Real.exp (-(a * y ^ 2) / 4) : ℂ) *
    (thermalGD ha z x y - ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y)

/-- **The frame kernel** `𝓕_z(x, y) = ((1-ν)z - μ)Γ_z^{phys}(x, y)
- (1-ν)a∂_y(yΓ_z^{phys}(x, y))`. -/
noncomputable def frameKernel (ha : 0 < a) (ν μ : ℝ) (z : ℂ) (x y : ℝ) : ℂ :=
  ((1 - ν) * z - μ) * thermalPhys ha z x y -
    (((1 - ν) * a : ℝ) : ℂ) * (thermalPhys ha z x y + (y : ℂ) * thermalPhysD ha z x y)

/-- `√m(y)² = m(y)`. -/
lemma exp_quarter_mul (a y : ℝ) :
    Real.exp (-(a * y ^ 2) / 4) * Real.exp (-(a * y ^ 2) / 4) = ouW a y := by
  rw [← Real.exp_add, ouW]; congr 1; ring

/-- The physical kernel through the row: `Γ_z^{phys}(x, y) = e^{ax²/4}m(y)conj(k̂_x(y))`. -/
lemma thermalPhys_eq (ha : 0 < a) (z : ℂ) (x y : ℝ) :
    thermalPhys ha z x y = (Real.exp (a * x ^ 2 / 4) : ℂ) * (ouW a y : ℂ) *
      conj (ouRep ha ((thermalData ha).row z x) y) := by
  simp only [thermalPhys, thermalG, conjRep, map_mul, Complex.conj_ofReal]
  rw [← exp_quarter_mul]
  push_cast
  ring

/-- `∂_yΓ_z^{phys}(x, y) = e^{ax²/4}m(y)conj(k̂_x'(y) - ayk̂_x(y))`. -/
lemma thermalPhysD_eq (ha : 0 < a) (z : ℂ) (x y : ℝ) :
    thermalPhysD ha z x y = (Real.exp (a * x ^ 2 / 4) : ℂ) * (ouW a y : ℂ) *
      conj ((wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y -
        ((a * y : ℝ) : ℂ) * ouRep ha ((thermalData ha).row z x) y) := by
  simp only [thermalPhysD, thermalGD, thermalG, conjRep, map_mul, map_sub,
    Complex.conj_ofReal]
  rw [← exp_quarter_mul]
  push_cast
  ring

/-- `∂_y(yΓ_z^{phys}) = e^{ax²/4}m(y)conj(yk̂_x' + k̂_x - ay²k̂_x)`. -/
lemma thermalPhys_dil_eq (ha : 0 < a) (z : ℂ) (x y : ℝ) :
    thermalPhys ha z x y + (y : ℂ) * thermalPhysD ha z x y =
      (Real.exp (a * x ^ 2 / 4) : ℂ) * (ouW a y : ℂ) *
        conj ((y : ℂ) * (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y +
          ouRep ha ((thermalData ha).row z x) y -
            (a : ℂ) * ((y : ℂ) * ((y : ℂ) * ouRep ha ((thermalData ha).row z x) y))) := by
  rw [thermalPhys_eq, thermalPhysD_eq]
  simp only [map_mul, map_sub, map_add, Complex.conj_ofReal]
  push_cast
  ring

/-! ### The derivatives are honest -/

/-- **`∂_yĜ_z` is the derivative of `Ĝ_z`**: `Ĝ_z(x, t) - Ĝ_z(x, s) = ∫_s^t ∂_yĜ_z(x, y)dy`
for `0 ≤ s ≤ t`. -/
theorem thermalG_ftc (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ} (hx : 0 ≤ x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    thermalG ha z x t - thermalG ha z x s = ∫ y in s..t, thermalGD ha z x y := by
  have hr := thermal_row_form ha h hx
  set ρ : ℝ → ℝ := fun y => Real.exp (-(a * y ^ 2) / 4) with hρ
  set ρ' : ℝ → ℝ := fun y => -(a * y / 2) * Real.exp (-(a * y ^ 2) / 4) with hρ'
  have hd : ∀ y, HasDerivAt ρ (ρ' y) y := by
    intro y
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have h3 : HasDerivAt (fun y : ℝ => -(a * y ^ 2) / 4) (-(a * (2 * y)) / 4) y :=
      ((h2.const_mul a).neg).div_const 4
    refine h3.exp.congr_deriv ?_
    simp only [hρ']; ring
  have hc : Continuous ρ' := by simp only [hρ']; fun_prop
  have key := wDer_ftc ha hr hd hc hs hst
  have e1 : ∀ y, thermalG ha z x y = conj ((ρ y : ℂ) * ouRep ha ((thermalData ha).row z x) y) :=
    fun y => rfl
  have e2 : ∀ y, thermalGD ha z x y = conj ((ρ' y : ℂ) * ouRep ha ((thermalData ha).row z x) y +
      (ρ y : ℂ) * (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y) := by
    intro y
    simp only [thermalGD, hρ, hρ']
    congr 1
    push_cast
    ring
  rw [e1, e1, ← map_sub, key, intervalIntegral.integral_of_le hst, ← integral_conj,
    intervalIntegral.integral_of_le hst]
  refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
  rw [e2]

/-- **`∂_yΓ_z^{phys}` is the derivative of `Γ_z^{phys}`** on `[0, ∞)`. -/
theorem thermalPhys_ftc (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ} (hx : 0 ≤ x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    thermalPhys ha z x t - thermalPhys ha z x s = ∫ y in s..t, thermalPhysD ha z x y := by
  have hr := thermal_row_form ha h hx
  set ρ : ℝ → ℝ := fun y => ouW a y with hρ
  set ρ' : ℝ → ℝ := fun y => -(a * y) * ouW a y with hρ'
  have hd : ∀ y, HasDerivAt ρ (ρ' y) y := fun y => hasDerivAt_ouW a y
  have hc : Continuous ρ' := (continuous_const.mul continuous_id).neg.mul (continuous_ouW a)
  have key := wDer_ftc ha hr hd hc hs hst
  have e1 : ∀ y, thermalPhys ha z x y = (Real.exp (a * x ^ 2 / 4) : ℂ) *
      conj ((ρ y : ℂ) * ouRep ha ((thermalData ha).row z x) y) := by
    intro y
    rw [thermalPhys_eq, map_mul, Complex.conj_ofReal]; ring
  have e2 : ∀ y, thermalPhysD ha z x y = (Real.exp (a * x ^ 2 / 4) : ℂ) *
      conj ((ρ' y : ℂ) * ouRep ha ((thermalData ha).row z x) y +
        (ρ y : ℂ) * (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y) := by
    intro y
    rw [thermalPhysD_eq]
    simp only [hρ, hρ', map_add, map_mul, map_sub, Complex.conj_ofReal]
    push_cast
    ring
  rw [e1, e1, ← mul_sub, ← map_sub, key, intervalIntegral.integral_of_le hst, ← integral_conj,
    intervalIntegral.integral_of_le hst, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
  rw [e2]

/-! ### The representation of `Γ_z` and the integration by parts -/

/-- `ouRep = e^{ax²/4}·conjRep`. -/
lemma ouRep_eq_conjRep (ha : 0 < a) (u : 𝓗) (x : ℝ) :
    ouRep ha u x = (Real.exp (a * x ^ 2 / 4) : ℂ) * conjRep ha u x := by
  simp only [conjRep]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have : a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 := by ring
  rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Integrals against `m dx` as Lebesgue integrals on `(0, ∞)`. -/
lemma integral_ouMeasure_complex (G : ℝ → ℂ) :
    ∫ y, G y ∂(ouMeasure a) = ∫ y in Ioi 0, (ouW a y : ℂ) * G y := by
  rw [integral_ouMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  rw [Complex.real_smul]

/-- **The kernel representation of `Γ_z`**: `(Γ_zg)^(x) = ∫_0^∞ Γ_z^{phys}(x, y)g(y)dy`. -/
theorem thermal_phys_repr (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ} (hx : 0 ≤ x)
    (g : 𝓗) :
    ouRep ha ((thermalData ha).inv z g) x = ∫ y in Ioi 0, thermalPhys ha z x y * g y := by
  have hr := thermal_row_form ha h hx
  rw [ouRep_eq_conjRep, (ScalarData.row_spec h hx).2.1 g,
    inner_eq_of_ae (ouRep_spec ha hr).2.1 (ae_eq_refl _), integral_ouMeasure_complex,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  rw [thermalPhys_eq]
  ring

/-- **The integration by parts of the frame identity**: for `Y` in the Hermite domain,
`(Γ_z(x∂ₓY))^(x) = -∫_0^∞ ∂_y(yΓ_z^{phys}(x, y))Ŷ(y)dy`. -/
theorem thermal_dil_repr (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ} (hx : 0 ≤ x)
    (Y : ouDomain ha) :
    ouRep ha ((thermalData ha).inv z (dilOp ha Y)) x =
      -∫ y in Ioi 0, (thermalPhys ha z x y + (y : ℂ) * thermalPhysD ha z x y) *
        ouRep ha (Y : 𝓗) y := by
  have hr := thermal_row_form ha h hx
  set r := (thermalData ha).row z x with hrdef
  have hYf := (ouRep_spec ha (mem_formDomain_of_ouDomain ha Y)).2.1
  rw [ouRep_eq_conjRep, (ScalarData.row_spec h hx).2.1, inner_dilOp_form ha hr Y]
  -- the three inner products as integrals against `m`
  have i1 : inner ℂ (wDer ha r) (xLp ha Y) = ∫ y, conj ((wDer ha r : ℝ → ℂ) y) *
      ((y : ℂ) * ouRep ha (Y : 𝓗) y) ∂(ouMeasure a) :=
    inner_eq_of_ae (ae_eq_refl _) (nice_ouRep ha Y).memX.coeFn_toLp
  have i2 : inner ℂ r (Y : 𝓗) = ∫ y, conj (ouRep ha r y) * ouRep ha (Y : 𝓗) y ∂(ouMeasure a) :=
    inner_eq_of_ae (ouRep_spec ha hr).2.1 hYf
  have i3 : inner ℂ (momLp ha r) (xLp ha Y) = ∫ y, conj ((y : ℂ) * ouRep ha r y) *
      ((y : ℂ) * ouRep ha (Y : 𝓗) y) ∂(ouMeasure a) :=
    inner_eq_of_ae (momLp_ae ha hr) (nice_ouRep ha Y).memX.coeFn_toLp
  -- integrability of the three integrands
  have int_of : ∀ (v w : 𝓗) (f g : ℝ → ℂ), (v : ℝ → ℂ) =ᵐ[ouMeasure a] f →
      (w : ℝ → ℂ) =ᵐ[ouMeasure a] g → Integrable (fun y => conj (f y) * g y) (ouMeasure a) := by
    intro v w f g hv hw
    refine (L2.integrable_inner (𝕜 := ℂ) v w).congr ?_
    filter_upwards [hv, hw] with y h1 h2
    rw [h1, h2, RCLike.inner_apply']
  have I1 := int_of (wDer ha r) (xLp ha Y) _ _ (ae_eq_refl _) (nice_ouRep ha Y).memX.coeFn_toLp
  have I2 := int_of r (Y : 𝓗) _ _ (ouRep_spec ha hr).2.1 hYf
  have I3 := int_of (momLp ha r) (xLp ha Y) _ _ (momLp_ae ha hr) (nice_ouRep ha Y).memX.coeFn_toLp
  rw [i1, i2, i3, ← integral_const_mul (a : ℂ)]
  have e : ∫ y, conj ((y : ℂ) * (wDer ha r : ℝ → ℂ) y + ouRep ha r y -
        (a : ℂ) * ((y : ℂ) * ((y : ℂ) * ouRep ha r y))) * ouRep ha (Y : 𝓗) y ∂(ouMeasure a) =
      (∫ y, conj ((wDer ha r : ℝ → ℂ) y) * ((y : ℂ) * ouRep ha (Y : 𝓗) y) ∂(ouMeasure a)) +
        (∫ y, conj (ouRep ha r y) * ouRep ha (Y : 𝓗) y ∂(ouMeasure a)) -
        ∫ y, (a : ℂ) * (conj ((y : ℂ) * ouRep ha r y) * ((y : ℂ) * ouRep ha (Y : 𝓗) y))
          ∂(ouMeasure a) := by
    have hfun : (fun y : ℝ => conj ((y : ℂ) * (wDer ha r : ℝ → ℂ) y + ouRep ha r y -
        (a : ℂ) * ((y : ℂ) * ((y : ℂ) * ouRep ha r y))) * ouRep ha (Y : 𝓗) y) =
        fun y => (conj ((wDer ha r : ℝ → ℂ) y) * ((y : ℂ) * ouRep ha (Y : 𝓗) y) +
          conj (ouRep ha r y) * ouRep ha (Y : 𝓗) y) -
          (a : ℂ) * (conj ((y : ℂ) * ouRep ha r y) * ((y : ℂ) * ouRep ha (Y : 𝓗) y)) := by
      funext y
      simp only [map_add, map_sub, map_mul, Complex.conj_ofReal]
      ring
    have I12 : Integrable (fun y : ℝ => conj ((wDer ha r : ℝ → ℂ) y) *
        ((y : ℂ) * ouRep ha (Y : 𝓗) y) + conj (ouRep ha r y) * ouRep ha (Y : 𝓗) y)
        (ouMeasure a) := I1.add I2
    have I3' : Integrable (fun y : ℝ => (a : ℂ) * (conj ((y : ℂ) * ouRep ha r y) *
        ((y : ℂ) * ouRep ha (Y : 𝓗) y))) (ouMeasure a) := I3.const_mul _
    rw [hfun, integral_sub I12 I3', integral_add I1 I2]
  have hsum : -(∫ y, conj ((wDer ha r : ℝ → ℂ) y) * ((y : ℂ) * ouRep ha (Y : 𝓗) y) ∂(ouMeasure a)) -
      (∫ y, conj (ouRep ha r y) * ouRep ha (Y : 𝓗) y ∂(ouMeasure a)) +
      (∫ y, (a : ℂ) * (conj ((y : ℂ) * ouRep ha r y) * ((y : ℂ) * ouRep ha (Y : 𝓗) y))
        ∂(ouMeasure a)) =
      -∫ y, conj ((y : ℂ) * (wDer ha r : ℝ → ℂ) y + ouRep ha r y -
        (a : ℂ) * ((y : ℂ) * ((y : ℂ) * ouRep ha r y))) * ouRep ha (Y : 𝓗) y ∂(ouMeasure a) := by
    rw [e]; ring
  rw [hsum, integral_ouMeasure_complex, ← integral_neg, ← integral_neg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  rw [thermalPhys_dil_eq]
  ring

end ThermoBlowup.AgmonScalar
