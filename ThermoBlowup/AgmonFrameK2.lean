/-
# Task F, part 2: the thermal kernel in its second variable (Lemma `interframev4:kernel`,
derivative bound in integrated form)

* `thermal_adjoint`: for the thermal data (`T = 𝒜₁`, self-adjoint) `Γ_z* = Γ_{z̄}` on all of
  `Good`; hence the kernel row of `Γ_z` at `x` is the kernel column of `Γ_{z̄}` at `x`
  (`thermal_row_eq_col`), so it lies in the form domain and inherits the column bounds.
* `ScalarData.col_deriv_weighted`: the weak derivative of every kernel column `j_y₀` of the scalar
  inverse obeys the Agmon bound `∫ e^{2c√R|t - y₀|}|j_y₀'(t)|² dm ≤ 2¹⁴/√R` (`c = 1/65`), from the
  weighted form-domain estimate `weighted_col_energy` and the product rule `wDer_mul_ae`, with
  Fatou's lemma removing the truncation of the weight.
* `col_weighted_sq`: the companion bound `∫ e^{2c√R|t - y₀|}|j_y₀(t)|² dm ≤ 2¹²/(R√R)`.
-/
import ThermoBlowup.AgmonFrameK

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The thermal resolvent is symmetric -/

/-- `𝒜₁` is symmetric on its domain. -/
lemma inner_ouGen_symm (ha : 0 < a) (u v : ouDomain ha) :
    inner ℂ (ouGen ha u) (v : 𝓗) = inner ℂ (u : 𝓗) (ouGen ha v) := by
  rw [inner_eq_tsum_repr ha, inner_eq_tsum_repr ha]
  congr 1; funext n
  rw [repr_ouGen, repr_ouGen]
  have e : conj (2 * (a : ℂ) * (n : ℂ)) = 2 * (a : ℂ) * (n : ℂ) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_natCast]
  rw [map_neg, map_mul, e]
  ring

lemma ScalarData.Good.conj {D : ScalarData a} {z : ℂ} (h : D.Good z) : D.Good (conj z) :=
  ⟨by simpa using h.1, by simpa using h.2⟩

/-- **The adjoint of the thermal inverse**: `Γ_z* = Γ_{z̄}` on `Good`. -/
theorem thermal_adjoint (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) :
    ContinuousLinearMap.adjoint ((thermalData ha).inv z) = (thermalData ha).inv (conj z) := by
  have hc := h.conj
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g k
  set u : ouDomain ha := ⟨(thermalData ha).inv (conj z) g, ScalarData.inv_mem hc g⟩ with hu
  set v : ouDomain ha := ⟨(thermalData ha).inv z k, ScalarData.inv_mem h k⟩ with hv
  have eu : conj z • (u : 𝓗) - ouGen ha u = g := by
    rw [← thermal_op ha u]; exact ScalarData.inv_eq hc g
  have ev : z • (v : 𝓗) - ouGen ha v = k := by
    rw [← thermal_op ha v]; exact ScalarData.inv_eq h k
  show inner ℂ (u : 𝓗) k = inner ℂ g (v : 𝓗)
  rw [← ev, ← eu, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
    Complex.conj_conj, inner_ouGen_symm]

/-- **The kernel rows of `Γ_z` are the kernel columns of `Γ_{z̄}`.** -/
theorem thermal_row_eq_col (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ}
    (hx : 0 ≤ x) : (thermalData ha).row z x = (thermalData ha).col (conj z) x := by
  have hc := h.conj
  refine ext_inner_right ℂ fun g => ?_
  rw [← (ScalarData.row_spec h hx).2.1 g, ← (ScalarData.col_spec hc hx).2.1 g,
    thermal_adjoint ha hc, Complex.conj_conj]

/-! ### The Agmon bound for the derivative of the kernel columns -/

namespace ScalarData

variable {D : ScalarData a}

/-- `∫ e^{2c√R|t - y₀|}|j_y₀|² dm ≤ 2¹²/(R√R)`. -/
lemma col_weighted_sq {z : ℂ} (h : D.Good z) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    Integrable (fun t => Real.exp (2 * (√‖z‖ / 65) * |t - y₀|) * ‖(D.col z y₀ : 𝓗) t‖ ^ 2)
      (ouMeasure a) ∧
    ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y₀|) * ‖(D.col z y₀ : 𝓗) t‖ ^ 2 ∂(ouMeasure a) ≤
      2 ^ 12 / (‖z‖ * √‖z‖) := by
  obtain ⟨-, -, hi, hb, -, -⟩ := col_spec h hy₀
  refine ⟨hi, ?_⟩
  have hR := h.pos
  have h0 : 0 ≤ ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y₀|) * ‖(D.col z y₀ : 𝓗) t‖ ^ 2
      ∂(ouMeasure a) := integral_nonneg fun t => by positivity
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (hb.trans (le_of_eq ?_))
  rw [div_pow, mul_pow, Real.sq_sqrt hR.le]
  ring

/-- **The Agmon bound for the derivative of the kernel columns**:
`∫ e^{2c√R|t - y₀|}|j_y₀'(t)|² dm ≤ 2¹⁴/√R` with `c = 1/65`, `R = |z|`. -/
theorem col_deriv_weighted {z : ℂ} (h : D.Good z) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    Integrable (fun t => Real.exp (2 * (√‖z‖ / 65) * |t - y₀|) *
      ‖(wDer D.ha (D.col z y₀) : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) ∧
    ∫ t, Real.exp (2 * (√‖z‖ / 65) * |t - y₀|) * ‖(wDer D.ha (D.col z y₀) : ℝ → ℂ) t‖ ^ 2
      ∂(ouMeasure a) ≤ 2 ^ 14 / √‖z‖ := by
  have ha := D.ha
  have hR := h.pos
  set c : ℝ := √‖z‖ / 65 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcR : 4225 * c ^ 2 ≤ ‖z‖ := by
    rw [hc, div_pow, Real.sq_sqrt hR.le]; linarith
  set j := D.col z y₀ with hjdef
  have hjf : j ∈ formDomain D.ha := (col_spec h hy₀).2.2.2.2.1
  have hsR : 0 < √‖z‖ := Real.sqrt_pos.mpr hR
  -- the truncated weights
  have hn : ∀ n : ℕ, Integrable (fun t => Real.exp (c * psi n (t - y₀)) ^ 2 *
      ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) ∧
      ∫ t, Real.exp (c * psi n (t - y₀)) ^ 2 * ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2 ∂(ouMeasure a) ≤
        2 ^ 14 / √‖z‖ := by
    intro n
    have hφ := psi_weight n y₀ hc0
    have hlow : ∀ x, -(c * ((n : ℝ) + 1)) ≤ -(c * psi n (x - y₀)) := fun x => by
      have := psi_le n (x - y₀)
      nlinarith
    have hφ0 : -(c * psi n (y₀ - y₀)) = 0 := by rw [sub_self, psi_zero]; ring
    obtain ⟨hf, hD, hN⟩ := weighted_col_energy (hν1 := D.hν1) (hν2 := D.hν2) (hK0 := D.hK0)
      (hK := D.hK) D.hVμ D.hμa h.1 h.2 h.ne_zero (D.inv z) (inv_mem h) (inv_eq h) hy₀
      (col_spec h hy₀).2.1 hφ hcR hφ0 hlow
    set jn := mulOp (fun x => Real.exp (-(fun y => -(c * psi n (y - y₀))) x))
      (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg) (Real.exp_pos _).le
        (exp_neg_bound hlow) j with hjn
    set ρ : ℝ → ℝ := fun t => Real.exp (c * psi n (t - y₀)) with hρdef
    set ρ' : ℝ → ℝ := fun t => c * psiD n (t - y₀) * Real.exp (c * psi n (t - y₀)) with hρ'def
    have hρd : ∀ t, HasDerivAt ρ (ρ' t) t := by
      intro t
      have h1 := (hasDerivAt_psi n (t - y₀)).comp t ((hasDerivAt_id t).sub_const y₀)
      have h2 := (h1.const_mul c).exp
      refine h2.congr_deriv ?_
      simp only [hρ'def, Function.comp_apply, id, mul_one]
      ring
    have hρ'c : Continuous ρ' :=
      (continuous_const.mul ((continuous_psiD n).comp (continuous_id.sub continuous_const))).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_psi n).comp
          (continuous_id.sub continuous_const))))
    have hρc : Continuous ρ := Real.continuous_exp.comp (continuous_const.mul
      ((continuous_psi n).comp (continuous_id.sub continuous_const)))
    have hρ0 : ∀ t, 0 < ρ t := fun t => Real.exp_pos _
    have hρ'le : ∀ t, |ρ' t| ≤ c * ρ t := by
      intro t
      simp only [hρ'def, hρdef]
      rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc0 (abs_psiD_le n _))
        (Real.exp_pos _).le
    have hρle : ∀ t, ρ t ≤ Real.exp (c * ((n : ℝ) + 1)) := fun t =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (psi_le n _) hc0)
    -- the representative of `jn`
    have hjae : (jn : ℝ → ℂ) =ᵐ[ouMeasure a] fun t => (ρ t : ℂ) * (j : ℝ → ℂ) t := by
      filter_upwards [mulOp_ae (fun x => Real.exp (-(fun y => -(c * psi n (y - y₀))) x))
        (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg) (Real.exp_pos _).le
        (exp_neg_bound hlow) j] with t ht
      rw [ht, neg_neg]
    have hrep : ∀ t, 0 ≤ t → ouRep D.ha jn t = (ρ t : ℂ) * ouRep D.ha j t := by
      have hc1 : ContinuousOn (ouRep D.ha jn) (Ici 0) := (ouRep_spec D.ha hf).1
      have hc2 : ContinuousOn (fun t => (ρ t : ℂ) * ouRep D.ha j t) (Ici 0) :=
        (continuous_ofReal.comp hρc).continuousOn.mul (ouRep_spec D.ha hjf).1
      have hae : ouRep D.ha jn =ᵐ[volume.restrict (Ioi 0)]
          fun t => (ρ t : ℂ) * ouRep D.ha j t := by
        refine (ouMeasure_ac a).ae_le ?_
        filter_upwards [(ouRep_spec D.ha hf).2.1, hjae, (ouRep_spec D.ha hjf).2.1]
          with t h1 h2 h3
        rw [← h1, h2, h3]
      exact eqOn_Ici_of_ae hc1 hc2 hae
    have hprod := wDer_mul_ae D.ha hjf hf hρd hρ'c hrep
    -- integrability
    have iW : Integrable (fun t => ‖(wDer D.ha jn : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) :=
      integrable_sq_of_memLp (Lp.memLp _)
    have iWj : Integrable (fun t => ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) :=
      integrable_sq_of_memLp (Lp.memLp _)
    have iJ : Integrable (fun t => ‖(jn : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) :=
      integrable_sq_of_memLp (Lp.memLp _)
    have hmeasW : AEStronglyMeasurable (fun t => Real.exp (c * psi n (t - y₀)) ^ 2 *
        ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) :=
      ((hρc.pow 2).aestronglyMeasurable).mul iWj.aestronglyMeasurable
    have iF : Integrable (fun t => Real.exp (c * psi n (t - y₀)) ^ 2 *
        ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) := by
      refine Integrable.mono' (iWj.const_mul (Real.exp (c * ((n : ℝ) + 1)) ^ 2)) hmeasW
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hρ0 t).le (hρle t) 2) (by positivity)
    refine ⟨iF, ?_⟩
    -- the pointwise inequality `ρ²|j'|² ≤ 2|jn'|² + 2c²|jn|²`
    have hpt : ∀ᵐ t ∂(ouMeasure a), Real.exp (c * psi n (t - y₀)) ^ 2 *
        ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2 ≤
        2 * ‖(wDer D.ha jn : ℝ → ℂ) t‖ ^ 2 + 2 * c ^ 2 * ‖(jn : ℝ → ℂ) t‖ ^ 2 := by
      filter_upwards [hprod, hjae, (ouRep_spec D.ha hjf).2.1] with t h1 h2 h3
      have e1 : (ρ t : ℂ) * (wDer D.ha j : ℝ → ℂ) t =
          (wDer D.ha jn : ℝ → ℂ) t - (ρ' t : ℂ) * ouRep D.ha j t := by rw [h1]; ring
      have n1 : Real.exp (c * psi n (t - y₀)) ^ 2 * ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2 =
          ‖(ρ t : ℂ) * (wDer D.ha j : ℝ → ℂ) t‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ0 t), mul_pow]
      have n2 : ‖(ρ' t : ℂ) * ouRep D.ha j t‖ ≤ c * ‖(jn : ℝ → ℂ) t‖ := by
        rw [h2, ← h3, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (hρ0 t), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hρ'le t) (norm_nonneg _)
      rw [n1, e1]
      have := norm_sub_le ((wDer D.ha jn : ℝ → ℂ) t) ((ρ' t : ℂ) * ouRep D.ha j t)
      have h0 := norm_nonneg ((wDer D.ha jn : ℝ → ℂ) t - (ρ' t : ℂ) * ouRep D.ha j t)
      have h0' := norm_nonneg ((ρ' t : ℂ) * ouRep D.ha j t)
      nlinarith [sq_nonneg (‖(wDer D.ha jn : ℝ → ℂ) t‖ - ‖(ρ' t : ℂ) * ouRep D.ha j t‖),
        norm_nonneg ((wDer D.ha jn : ℝ → ℂ) t), norm_nonneg ((jn : ℝ → ℂ) t)]
    have iS : Integrable (fun t => 2 * ‖(wDer D.ha jn : ℝ → ℂ) t‖ ^ 2 +
        2 * c ^ 2 * ‖(jn : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) :=
      (iW.const_mul 2).add (iJ.const_mul (2 * c ^ 2))
    have hint : ∫ t, Real.exp (c * psi n (t - y₀)) ^ 2 * ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2
        ∂(ouMeasure a) ≤ ∫ t, (2 * ‖(wDer D.ha jn : ℝ → ℂ) t‖ ^ 2 +
          2 * c ^ 2 * ‖(jn : ℝ → ℂ) t‖ ^ 2) ∂(ouMeasure a) := integral_mono_ae iF iS hpt
    rw [integral_add (iW.const_mul 2) (iJ.const_mul (2 * c ^ 2)), integral_const_mul,
      integral_const_mul, ← norm_sq_eq_integral, ← norm_sq_eq_integral, norm_wDer_sq D.ha hf]
      at hint
    refine hint.trans ?_
    -- the numbers
    have hF : formNormSq D.ha jn ≤ 2 ^ 12 / √‖z‖ := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (hD.trans ?_)
      rw [div_pow, Real.sq_sqrt hR.le, div_le_div_iff_of_pos_right hR]
      norm_num
    have hJ : ‖jn‖ ^ 2 ≤ 2 ^ 12 / (‖z‖ * √‖z‖) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      calc (‖jn‖ ^ 2) ^ 2 = ‖jn‖ ^ 4 := by ring
        _ ≤ 2 ^ 24 / ‖z‖ ^ 3 := hN
        _ = (2 ^ 12 / (‖z‖ * √‖z‖)) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hR.le]; ring
    have hc2 : c ^ 2 = ‖z‖ / 4225 := by rw [hc, div_pow, Real.sq_sqrt hR.le]; norm_num
    have e : 2 * c ^ 2 * (2 ^ 12 / (‖z‖ * √‖z‖)) = 2 ^ 13 / 4225 / √‖z‖ := by
      rw [hc2]; field_simp
    calc 2 * formNormSq D.ha jn + 2 * c ^ 2 * ‖jn‖ ^ 2 ≤
        2 * (2 ^ 12 / √‖z‖) + 2 * c ^ 2 * (2 ^ 12 / (‖z‖ * √‖z‖)) := by gcongr
      _ = 2 ^ 13 / √‖z‖ + 2 ^ 13 / 4225 / √‖z‖ := by rw [e]; ring
      _ ≤ 2 ^ 14 / √‖z‖ := by
          rw [← add_div]; gcongr; norm_num
  -- Fatou
  have hmeas : AEStronglyMeasurable (fun t => Real.exp (2 * c * |t - y₀|) *
      ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2) (ouMeasure a) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable).mul
      (integrable_sq_of_memLp (Lp.memLp (wDer D.ha j))).aestronglyMeasurable
  have hlim : ∀ t, Tendsto (fun n => Real.exp (c * psi n (t - y₀)) ^ 2 *
      ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2) atTop
      (𝓝 (Real.exp (2 * c * |t - y₀|) * ‖(wDer D.ha j : ℝ → ℂ) t‖ ^ 2)) := by
    intro t
    have h1 := ((Real.continuous_exp.tendsto _).comp ((tendsto_psi (t - y₀)).const_mul c)).pow 2
    have e : Real.exp (c * |t - y₀|) ^ 2 = Real.exp (2 * c * |t - y₀|) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← e]
    exact h1.mul_const _
  have hfat := fatou_bound (fun n t => by positivity) (fun n => (hn n).1) (fun n => (hn n).2)
    hlim hmeas
  exact hfat

end ScalarData

end ThermoBlowup.AgmonScalar
