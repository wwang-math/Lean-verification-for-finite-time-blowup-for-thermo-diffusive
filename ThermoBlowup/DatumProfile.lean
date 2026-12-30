import ThermoBlowup.DynV1
import ThermoBlowup.DynV2
import ThermoBlowup.DynV8
import ThermoBlowup.AssemblyFacts
import ThermoBlowup.AmpGCore
import ThermoBlowup.FluxTail
import ThermoBlowup.TermStatic
import ThermoBlowup.DynHotInitialData

/-!
# The reference profile as an initial datum

Facts about the reference fuel `f_β` that are used in the description of the datum at the start of Section
`combined:consequences` ("Fuel and temperature in the selected datum"):

* `pocket_fuel`: `f_β = νβ(1 + o(1))` on `[0, 1 − δ]`, the pocket;
* `layer_fuel_upper`: `f_β ≤ β^{−2}` on `[1 + δ, 2]`, behind the reaction layer;
* `hot_fuel_upper`: `f_β(x) ≤ β^{−2}e^{−P/25}` for `x ≥ 2`, `log x ≤ C_xβ^p`, `p < 1/ν`;
* `hot_fuel_lower`: `f_β(x) ≥ e^{−8P log P}` for `x ≥ 2`. As in the paper this uses the subsolution
  `ω = (1 + P/x)^{DP}` of `νω'' − axω' − Eω ≥ 0` (`E ≤ CP²/x²`); the maximum principle is replaced by the monotonicity of
  the weighted Wronskian of `f` and `ω` (`compare_halfline`);
* the scales `Θ₀`, `q₀`, `λ₀` of the datum: `dTheta`, `dLam`, `q_eq`, `dLam_eq`, `ev_PlogP_le`, `ev_P_scale`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.DatumShape

open ThermoBlowup

/-! ### The fuel in the pocket -/

/-- `a² e^{−δa/2} → 0`, quantitatively. -/
private lemma small_exp {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ a ≥ A₀, a ^ 2 * Real.exp (-(δ * a / 2)) ≤ ε := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : 0 < ε * (δ / 2) ^ 2 := by positivity
  obtain ⟨B, hB⟩ := (h1.eventually (ge_mem_nhds h2)).exists_forall_of_atTop
  refine ⟨max 1 (B / (δ / 2)), le_max_left _ _, fun a ha => ?_⟩
  have h3 : B ≤ δ / 2 * a := by
    have := (le_max_right _ _).trans ha
    rwa [div_le_iff₀' (by positivity)] at this
  have h4 := hB _ h3
  have e : δ / 2 * a = δ * a / 2 := by ring
  rw [e] at h4
  have e2 : (δ * a / 2) ^ 2 = (δ / 2) ^ 2 * a ^ 2 := by ring
  rw [e2] at h4
  have h5 : 0 < (δ / 2) ^ 2 := by positivity
  have h6 : (δ / 2) ^ 2 * (a ^ 2 * Real.exp (-(δ * a / 2))) ≤ (δ / 2) ^ 2 * ε := by
    calc _ = (δ / 2) ^ 2 * a ^ 2 * Real.exp (-(δ * a / 2)) := by ring
      _ ≤ ε * (δ / 2) ^ 2 := h4
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 h5

set_option maxHeartbeats 1600000 in
/-- **The reference fuel in the pocket.** For every `δ ∈ (0, 1)` and `ε > 0` and all large `β`:
`|f_β(x) − νβ| ≤ εβ` for `0 ≤ x ≤ 1 − δ`, uniformly in `ν ∈ [1/2, 1]`. The proof integrates the flux identity
`(m_νf')' = (E − μ)fm_ν/ν`: on the cold side `∫E f` is tiny, and `μe^{ax²/(2ν)} ≤ 12a^{3/2}e^{−aδ/(2ν)}`. -/
theorem pocket_fuel {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁, ∀ x ∈ Icc (0 : ℝ) (1 - δ),
      |profF ν β x - ν * β| ≤ ε * β := by
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βC, hC⟩ := core_facts canonColdFamily
  obtain ⟨βO, hO1, hO⟩ := V.prof_physODE_and_smooth
  obtain ⟨A₀, hA₀1, hA₀⟩ := small_exp (ε := ε / 96) hδ (by positivity)
  refine ⟨max (max (max βA βZ) (max βC βO)) (max (Real.exp A₀) (max (Real.exp (1 / δ)) (2 / ε + 2))),
    lt_of_lt_of_le hO1 ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))), ?_⟩
  intro ν hν β hβ x hx
  have b1 : βA ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ
  have b2 : βZ ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ
  have b3 : βC ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ
  have b4 : βO ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ
  have b5 : Real.exp A₀ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have b6 : Real.exp (1 / δ) ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  have b7 : 2 / ε + 2 ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  obtain ⟨hν1, hν2⟩ := hν
  have hν0 : 0 < ν := by linarith only [hν1]
  have hβ1 : 1 < β := by linarith only [b7, div_pos two_pos hε]
  have hβ0 : 0 < β := by linarith only [hβ1]
  obtain ⟨hy, hy0⟩ := hZ β b2 ν ⟨hν1, hν2⟩
  have Fa := hA β b1 ν ⟨hν1, hν2⟩ _ hy hy0
  obtain ⟨ha400, hloga, hβP, -, hPlo, -, hμ0, hμle, -, -, hf0, -⟩ := hC β b3 ν ⟨hν1, hν2⟩
  have hode := (hO ν ⟨hν1, hν2⟩ β b4).1
  set a := refA ν β with ha_def
  set P := Pstar a with hP_def
  set μ := refMu ν β with hμ_def
  set y := mZero canonK canonK' β ν with hy_def
  have ea : y.2.2.2.1 = a := rfl
  have ha1 : 1 ≤ a := by have : (400 : ℝ) ≤ a := ha400; linarith only [this]
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := lt_of_lt_of_le hβ0 hβP
  set ℓ := aEll β y with hℓ_def
  -- `log β`
  have hlogβ : 1 / δ ≤ Real.log β := by rwa [Real.le_log_iff_exp_le hβ0]
  have hlogA : A₀ ≤ Real.log β := by rwa [Real.le_log_iff_exp_le hβ0]
  have hZ6 : cutZ β = 6 * Real.log β := rfl
  have hlog6 : 10 ^ 6 ≤ Real.log β := Fa.hlog
  have hcZ1 : 1 ≤ cutZ β := by rw [hZ6]; linarith only [hlog6]
  have hcZ7 : cutZ β ^ 2 ≤ β := by
    have h1 : cutZ β ^ 2 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hcZ1 (by norm_num)
    have h2 := Fa.hbig
    have h3 : cutZ β ^ 7 ≤ 2 * 10 ^ 28 * cutZ β ^ 7 := by
      have : 0 ≤ cutZ β ^ 7 := by positivity
      linarith only [this]
    linarith only [h1, h2, h3]
  -- the cold interval contains `[0, 1 − δ]`
  have hℓ : 1 - δ ≤ ℓ := by
    have h1 : innerC0 + P * (ℓ - 1) = -cutZ β := Fa.hηℓ
    have h2 := innerC0_bounds.2
    have h3 : P * (1 - ℓ) ≤ 2 * cutZ β := by linarith only [h1, h2, hcZ1]
    have h4 : 1 / δ * 2 ≤ cutZ β := by rw [hZ6]; linarith only [hlogβ, hlog6]
    have h5 : 2 * cutZ β ≤ δ * P := by
      have h6 : 2 * cutZ β ≤ δ * cutZ β ^ 2 := by
        have h7 : 2 ≤ δ * cutZ β := by
          have := mul_le_mul_of_nonneg_left h4 hδ.le
          rw [← mul_assoc, mul_one_div_cancel hδ.ne', one_mul] at this
          exact this
        nlinarith only [h7, hcZ1]
      exact h6.trans (mul_le_mul_of_nonneg_left (hcZ7.trans hβP) hδ.le)
    have h8 : P * (1 - ℓ) ≤ P * δ := by linarith only [h3, h5]
    linarith only [le_of_mul_le_mul_left h8 hP0]
  have hℓ1 : ℓ < 1 := Fa.hℓ1
  have hxℓ : x ≤ ℓ := hx.2.trans hℓ
  -- the fuel and the reaction on the cold interval
  have hfe : ∀ t ∈ Icc (0 : ℝ) ℓ, profF ν β t = β * ν * (cPiece canonK canonK' β ν y).1 t ∧
      profW ν β t = (cPiece canonK canonK' β ν y).2.2.1 t ∧ 0 ≤ profF ν β t ∧ profF ν β t ≤ 2 * β := by
    intro t ht
    obtain ⟨h1, h2, h3, h4, -⟩ := Fa.cold t ht
    have e1 : profF ν β t = β * ν * (cPiece canonK canonK' β ν y).1 t := by
      unfold profF; rw [abs_of_nonneg ht.1]; exact h1
    have e2 : profW ν β t = (cPiece canonK canonK' β ν y).2.2.1 t := by
      unfold profW; rw [abs_of_nonneg ht.1]; exact h2
    refine ⟨e1, e2, by rw [e1]; positivity, ?_⟩
    rw [e1]
    calc β * ν * (cPiece canonK canonK' β ν y).1 t ≤ β * 1 * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hν2 hβ0.le) h4 h3.le (by positivity)
      _ = 2 * β := by ring
  -- the flux `G = m_ν f'`
  let m : ℝ → ℝ := fun t => Real.exp (-(a * t ^ 2 / (2 * ν)))
  have hm_deriv : ∀ t, HasDerivAt m (m t * (-(a * t / ν))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * ν))) (-(a * t / ν)) t := by
      have h2 := (((hasDerivAt_pow 2 t).const_mul a).div_const (2 * ν)).neg
      refine h2.congr_deriv ?_
      field_simp; norm_num
    exact h1.exp
  have hG_deriv : ∀ t, HasDerivAt (fun t => m t * profF' ν β t)
      (m t * ((Real.exp (profW ν β t) - μ) * profF ν β t / ν)) t := by
    intro t
    have h1 := (hm_deriv t).mul (hode t).2.1
    refine h1.congr_deriv ?_
    field_simp; ring
  have hF0' : profF' ν β 0 = 0 := by
    have h1 := (hode 0).1
    have h2 : HasDerivAt (fun t => profF ν β (-t)) (-(profF' ν β 0)) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      have h4 : HasDerivAt (profF ν β) (profF' ν β 0) (-(0 : ℝ)) := by rw [neg_zero]; exact h1
      have h5 := h4.comp (0 : ℝ) h3
      refine h5.congr_deriv (by ring)
    have h6 : (fun t => profF ν β (-t)) = profF ν β := funext fun t => V.profF_even ν β t
    rw [h6] at h2
    have := h1.unique h2
    linarith only [this]
  have hcW : Continuous (profW ν β) := continuous_iff_continuousAt.mpr fun t => (hode t).2.2.1.continuousAt
  have hcF : Continuous (profF ν β) := continuous_iff_continuousAt.mpr fun t => (hode t).1.continuousAt
  have hcm : Continuous m := continuous_iff_continuousAt.mpr fun t => (hm_deriv t).continuousAt
  have hm1 : ∀ t, m t ≤ 1 := fun t => Real.exp_le_one_iff.mpr (by have := ha0.le; have := hν0.le; simp; positivity)
  have hm0 : ∀ t, 0 < m t := fun t => Real.exp_pos _
  -- the integral of the reaction
  have hℓ0 : 0 ≤ ℓ := by have := Fa.hℓ0; linarith only [this]
  have hPa : P ≤ 2 * β * a := by
    have h3 := (abs_le.mp Fa.hPβ).2
    have h4 : Pstar y.2.2.2.1 = P := rfl
    rw [h4, ea] at h3
    have : (4 : ℝ) * β ≤ β * a := by have : (400 : ℝ) ≤ a := ha400; nlinarith only [this, hβ0]
    linarith only [h3, this]
  have hI : ∫ t in (0 : ℝ)..ℓ, Real.exp (profW ν β t) * profF ν β t ≤ 32000000 * a / β ^ 4 := by
    have h1 := Fa.coldI
    have h2 := Fa.hq
    have e1 : ∫ t in (0 : ℝ)..ℓ, Real.exp (profW ν β t) * profF ν β t =
        ν * (β * ∫ t in (0 : ℝ)..ℓ, Real.exp ((cPiece canonK canonK' β ν y).2.2.1 t) * (cPiece canonK canonK' β ν y).1 t) := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hℓ0] at ht
      obtain ⟨h3, h4, -⟩ := hfe t ht
      show Real.exp (profW ν β t) * profF ν β t = ν * β * _
      rw [h3, h4]; ring
    have h5 : 1600 * β * P * coldQ ν a (cutZ β * y.2.2.2.2) ≤ 1600 * β * P * (10 ^ 4 / β ^ 6) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h7 : 1600 * β * P * (10 ^ 4 / β ^ 6) ≤ 1600 * β * (2 * β * a) * (10 ^ 4 / β ^ 6) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPa (by positivity)) (by positivity)
    have h8 : 1600 * β * (2 * β * a) * (10 ^ 4 / β ^ 6) = 32000000 * a / β ^ 4 := by field_simp; norm_num
    rw [h8] at h7
    rw [e1]
    have h11 : 0 ≤ 32000000 * a / β ^ 4 := by positivity
    calc ν * _ ≤ ν * (32000000 * a / β ^ 4) := mul_le_mul_of_nonneg_left (h1.trans (h5.trans h7)) hν0.le
      _ ≤ 1 * (32000000 * a / β ^ 4) := mul_le_mul_of_nonneg_right hν2 h11
      _ = _ := one_mul _
  -- the flux bound
  have hflux : ∀ t ∈ Icc (0 : ℝ) ℓ, m t * |profF' ν β t| ≤ 2 * (32000000 * a / β ^ 4 + 2 * μ * β) := by
    intro t ht
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun s => Real.exp (profW ν β s) * profF ν β s) volume u v :=
      fun u v => (hcW.rexp.mul hcF).intervalIntegrable u v
    have h1 : ∫ s in (0 : ℝ)..t, m s * ((Real.exp (profW ν β s) - μ) * profF ν β s / ν) =
        m t * profF' ν β t := by
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hG_deriv s)
        ((hcm.mul (((hcW.rexp.sub continuous_const).mul hcF).div_const ν)).intervalIntegrable 0 t)
      rw [h2, hF0', mul_zero, sub_zero]
    have h3 : |∫ s in (0 : ℝ)..t, m s * ((Real.exp (profW ν β s) - μ) * profF ν β s / ν)| ≤
        ∫ s in (0 : ℝ)..t, 2 * (Real.exp (profW ν β s) * profF ν β s + 2 * μ * β) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs => ?_)
        (((hint 0 t).add intervalIntegrable_const).const_mul 2)
      have hsℓ : s ∈ Icc (0 : ℝ) ℓ := ⟨hs.1.le, hs.2.trans ht.2⟩
      obtain ⟨-, -, h4, h5⟩ := hfe s hsℓ
      have hE0 : 0 ≤ Real.exp (profW ν β s) := (Real.exp_pos _).le
      have hμ0' : 0 ≤ μ := le_of_lt hμ0
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hm0 s), abs_div, abs_mul, abs_of_nonneg h4, abs_of_pos hν0]
      have h6 : |Real.exp (profW ν β s) - μ| ≤ Real.exp (profW ν β s) + μ := by
        rw [abs_le]; constructor <;> linarith only [hE0, hμ0']
      have h7 : |Real.exp (profW ν β s) - μ| * profF ν β s ≤ Real.exp (profW ν β s) * profF ν β s + 2 * μ * β := by
        calc _ ≤ (Real.exp (profW ν β s) + μ) * profF ν β s := mul_le_mul_of_nonneg_right h6 h4
          _ = Real.exp (profW ν β s) * profF ν β s + μ * profF ν β s := by ring
          _ ≤ Real.exp (profW ν β s) * profF ν β s + μ * (2 * β) := by
              linarith only [mul_le_mul_of_nonneg_left h5 hμ0']
          _ = _ := by ring
      have h8 : 0 ≤ Real.exp (profW ν β s) * profF ν β s + 2 * μ * β := by positivity
      calc m s * (|Real.exp (profW ν β s) - μ| * profF ν β s / ν)
          ≤ 1 * (|Real.exp (profW ν β s) - μ| * profF ν β s / ν) :=
            mul_le_mul_of_nonneg_right (hm1 s) (by positivity)
        _ = |Real.exp (profW ν β s) - μ| * profF ν β s / ν := one_mul _
        _ ≤ (Real.exp (profW ν β s) * profF ν β s + 2 * μ * β) / ν := div_le_div_of_nonneg_right h7 hν0.le
        _ ≤ 2 * (Real.exp (profW ν β s) * profF ν β s + 2 * μ * β) := by
            rw [div_le_iff₀ hν0]; nlinarith only [h8, hν1]
    have h9 : ∫ s in (0 : ℝ)..t, 2 * (Real.exp (profW ν β s) * profF ν β s + 2 * μ * β) =
        2 * ((∫ s in (0 : ℝ)..t, Real.exp (profW ν β s) * profF ν β s) + 2 * μ * β * t) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint 0 t) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    have h10 : ∫ s in (0 : ℝ)..t, Real.exp (profW ν β s) * profF ν β s ≤
        ∫ s in (0 : ℝ)..ℓ, Real.exp (profW ν β s) * profF ν β s := by
      have h11 := intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t ℓ)
      have h12 : 0 ≤ ∫ s in t..ℓ, Real.exp (profW ν β s) * profF ν β s :=
        intervalIntegral.integral_nonneg ht.2 fun s hs =>
          mul_nonneg (Real.exp_pos _).le (hfe s ⟨ht.1.trans hs.1, hs.2⟩).2.2.1
      linarith only [h11, h12]
    have h13 : 2 * μ * β * t ≤ 2 * μ * β := by
      have hμ0' : 0 ≤ μ := le_of_lt hμ0
      have : 0 ≤ 2 * μ * β := by positivity
      exact mul_le_of_le_one_right this (ht.2.trans hℓ1.le)
    rw [h1, abs_mul, abs_of_pos (hm0 t), h9] at h3
    linarith only [h3, h10, h13, hI]
  -- the slope on `[0, 1 − δ]`
  have haZ : a ^ 3 ≤ β := by
    have h1 := (abs_le.mp Fa.haβ).2
    have h2 : Real.log (Real.log β) ≤ Real.log β :=
      (Real.log_le_sub_one_of_pos (by linarith only [hlog6])).trans (by linarith only)
    have h3 : a ≤ cutZ β := by
      rw [hZ6]; rw [ea] at h1; linarith only [h1, h2, hlog6]
    have h4 : a ^ 3 ≤ cutZ β ^ 7 :=
      (pow_le_pow_left₀ ha0.le h3 3).trans (pow_le_pow_right₀ hcZ1 (by norm_num))
    have h5 := Fa.hbig
    have h6 : 0 ≤ cutZ β ^ 7 := by positivity
    linarith only [h4, h5, h6]
  have haZ' : 2 * 10 ^ 28 * a ^ 3 ≤ β := by
    have h1 := (abs_le.mp Fa.haβ).2
    have h2 : Real.log (Real.log β) ≤ Real.log β :=
      (Real.log_le_sub_one_of_pos (by linarith only [hlog6])).trans (by linarith only)
    have h3 : a ≤ cutZ β := by
      rw [hZ6]; rw [ea] at h1; linarith only [h1, h2, hlog6]
    have h4 : a ^ 3 ≤ cutZ β ^ 7 :=
      (pow_le_pow_left₀ ha0.le h3 3).trans (pow_le_pow_right₀ hcZ1 (by norm_num))
    have h5 := Fa.hbig
    linarith only [h4, h5]
  have hslope : ∀ t ∈ Icc (0 : ℝ) x, |profF' ν β t| ≤ ε * β := by
    intro t ht
    have ht1 : t ≤ 1 - δ := ht.2.trans hx.2
    have ht01 : t ≤ 1 := by linarith only [ht1, hδ]
    have ht2 : t ^ 2 ≤ 1 - δ := by nlinarith only [ht.1, ht1, ht01]
    have h1 := hflux t ⟨ht.1, ht.2.trans hxℓ⟩
    have h2 : |profF' ν β t| = Real.exp (a * t ^ 2 / (2 * ν)) * (m t * |profF' ν β t|) := by
      show _ = Real.exp (a * t ^ 2 / (2 * ν)) * (Real.exp (-(a * t ^ 2 / (2 * ν))) * _)
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    -- the weight against `μ`
    have h3 : Real.exp (a * t ^ 2 / (2 * ν)) * μ ≤ 12 * (a ^ 2 * Real.exp (-(δ * a / 2))) := by
      have h4 : μ ≤ 12 * a * √a * Real.exp (-(a / (2 * ν))) := hμle
      have h5 : √a ≤ a := by
        rw [Real.sqrt_le_left ha0.le]; nlinarith only [ha1]
      calc Real.exp (a * t ^ 2 / (2 * ν)) * μ
          ≤ Real.exp (a * t ^ 2 / (2 * ν)) * (12 * a * √a * Real.exp (-(a / (2 * ν)))) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = 12 * (a * √a * (Real.exp (a * t ^ 2 / (2 * ν)) * Real.exp (-(a / (2 * ν))))) := by ring
        _ = 12 * (a * √a * Real.exp (a * t ^ 2 / (2 * ν) + -(a / (2 * ν)))) := by rw [Real.exp_add]
        _ ≤ 12 * (a * a * Real.exp (-(δ * a / 2))) := by
            have h6 : a * t ^ 2 / (2 * ν) + -(a / (2 * ν)) ≤ -(δ * a / 2) := by
              have h7 : a * t ^ 2 / (2 * ν) + -(a / (2 * ν)) = -(a * (1 - t ^ 2) / (2 * ν)) := by ring
              rw [h7, neg_le_neg_iff, le_div_iff₀ (by positivity)]
              have h8 : δ * a ≤ a * (1 - t ^ 2) := by nlinarith only [ht2, ha0]
              have h9 : δ * a / 2 * (2 * ν) ≤ δ * a := by nlinarith only [mul_pos hδ ha0, hν2]
              exact h9.trans h8
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h5 ha0.le) (Real.exp_le_exp.mpr h6) (Real.exp_pos _).le
              (by positivity)
        _ = _ := by ring
    -- the weight against the reaction integral
    have h10 : Real.exp (a * t ^ 2 / (2 * ν)) ≤ P ^ 2 := by
      have h11 : a * t ^ 2 / (2 * ν) ≤ a := by
        rw [div_le_iff₀ (by positivity)]
        have : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht01]
        nlinarith only [this, ha0, hν1]
      have h12 : Real.exp (a / 2) ≤ P := by
        have h13 : √a * Real.exp (a / 2) ≤ P := hPlo
        have h14 : 1 ≤ √a := Real.one_le_sqrt.mpr ha1
        exact (le_mul_of_one_le_left (Real.exp_pos _).le h14).trans h13
      calc Real.exp (a * t ^ 2 / (2 * ν)) ≤ Real.exp a := Real.exp_le_exp.mpr h11
        _ = Real.exp (a / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ P ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h12 2
    have h15 : Real.exp (a * t ^ 2 / (2 * ν)) * (32000000 * a / β ^ 4) ≤ ε * β / 4 := by
      have h16 : Real.exp (a * t ^ 2 / (2 * ν)) * (32000000 * a / β ^ 4) ≤ (2 * β * a) ^ 2 * (32000000 * a / β ^ 4) :=
        mul_le_mul_of_nonneg_right (h10.trans (pow_le_pow_left₀ hP0.le hPa 2)) (by positivity)
      have h17 : (2 * β * a) ^ 2 * (32000000 * a / β ^ 4) = 128000000 * a ^ 3 / β ^ 2 := by field_simp; norm_num
      rw [h17] at h16
      refine h16.trans ?_
      have h18 : 128000000 * a ^ 3 ≤ β / 4 := by linarith only [haZ', pow_pos ha0 3]
      calc 128000000 * a ^ 3 / β ^ 2 ≤ β / 4 / β ^ 2 := div_le_div_of_nonneg_right h18 (by positivity)
        _ = 1 / (4 * β) := by field_simp
        _ ≤ ε * β / 4 := by
            rw [div_le_iff₀ (by positivity)]
            have h19 : 2 / ε ≤ β := by linarith only [b7]
            have h20 : 1 ≤ ε * β := by
              rw [div_le_iff₀' hε] at h19; linarith only [h19]
            nlinarith only [h20, hβ1]
    have h21 := hA₀ a (hlogA.trans hloga)
    rw [h2]
    calc Real.exp (a * t ^ 2 / (2 * ν)) * (m t * |profF' ν β t|)
        ≤ Real.exp (a * t ^ 2 / (2 * ν)) * (2 * (32000000 * a / β ^ 4 + 2 * μ * β)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 2 * (Real.exp (a * t ^ 2 / (2 * ν)) * (32000000 * a / β ^ 4)) +
          4 * β * (Real.exp (a * t ^ 2 / (2 * ν)) * μ) := by ring
      _ ≤ 2 * (ε * β / 4) + 4 * β * (12 * (ε / 96)) := by
          have h22 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h21 (by norm_num))) (by positivity : 0 ≤ 4 * β)
          linarith only [h15, h22]
      _ = ε * β := by ring
  -- the mean value inequality
  have hf0' : profF ν β 0 = ν * β := by
    have h1 : profF ν β 0 = β * ν := by unfold profF; rw [abs_zero]; exact hf0
    rw [h1, mul_comm]
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := profF ν β) (f' := profF' ν β) (C := ε * β)
    (s := Icc (0 : ℝ) x) (fun t _ => (hode t).1.hasDerivWithinAt) (fun t ht => by rw [Real.norm_eq_abs]; exact hslope t ht)
    (convex_Icc 0 x) (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1, hf0'] at h1
  refine h1.trans ?_
  have h2 : 0 ≤ ε * β := by positivity
  exact mul_le_of_le_one_right h2 (by linarith only [hx.2, hδ])

/-! ### A comparison principle on a half-line -/

/-- **Comparison on a half-line** through the weighted Wronskian. If `f > 0` solves
`νf'' = axf' + (E − μ)f` with `μ ≥ 0`, `ω > 0` satisfies `νω'' − axω' − Eω ≥ 0` on `[x₀, ∞)`, and the weighted Wronskian
`e^{−ax²/(2ν)}(fω' − ωf')` tends to zero at infinity, then `f/ω` is nondecreasing on `[x₀, ∞)`. -/
lemma compare_halfline {a ν μ x₀ : ℝ} (hν : 0 < ν) (hμ : 0 ≤ μ) {f f' E ω ω' ω'' : ℝ → ℝ}
    (hf : ∀ x ≥ x₀, HasDerivAt f (f' x) x)
    (hf' : ∀ x ≥ x₀, HasDerivAt f' ((a * x * f' x - (μ - E x) * f x) / ν) x)
    (hω : ∀ x ≥ x₀, HasDerivAt ω (ω' x) x) (hω' : ∀ x ≥ x₀, HasDerivAt ω' (ω'' x) x)
    (hfpos : ∀ x ≥ x₀, 0 < f x) (hωpos : ∀ x ≥ x₀, 0 < ω x)
    (hsub : ∀ x ≥ x₀, E x * ω x ≤ ν * ω'' x - a * x * ω' x)
    (hlim : Tendsto (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) * (f x * ω' x - ω x * f' x)) atTop (𝓝 0)) :
    ∀ x ≥ x₀, f x₀ / ω x₀ * ω x ≤ f x := by
  let m : ℝ → ℝ := fun t => Real.exp (-(a * t ^ 2 / (2 * ν)))
  have hm_deriv : ∀ t, HasDerivAt m (m t * (-(a * t / ν))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * ν))) (-(a * t / ν)) t := by
      have h2 := (((hasDerivAt_pow 2 t).const_mul a).div_const (2 * ν)).neg
      refine h2.congr_deriv ?_
      field_simp; norm_num
    exact h1.exp
  have hm0 : ∀ t, 0 < m t := fun t => Real.exp_pos _
  let G : ℝ → ℝ := fun x => m x * (f x * ω' x - ω x * f' x)
  have hG : ∀ x ≥ x₀, HasDerivAt G (m x / ν * (f x * (ν * ω'' x - a * x * ω' x) - ω x * ((E x - μ) * f x))) x := by
    intro x hx
    have h1 := (hm_deriv x).mul (((hf x hx).mul (hω' x hx)).sub ((hω x hx).mul (hf' x hx)))
    refine h1.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp; ring
  have hGmono : MonotoneOn G (Ici x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₀)
      (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' : x ≥ x₀ := interior_subset hx
    rw [(hG x hx').deriv]
    have h1 := hsub x hx'
    have h2 := hfpos x hx'
    have h3 := hωpos x hx'
    refine mul_nonneg (div_nonneg (hm0 x).le hν.le) ?_
    have h4 : f x * (E x * ω x) ≤ f x * (ν * ω'' x - a * x * ω' x) := mul_le_mul_of_nonneg_left h1 h2.le
    have h5 : 0 ≤ μ * (f x * ω x) := by positivity
    linarith only [h4, h5]
  have hGle : ∀ x ≥ x₀, G x ≤ 0 := by
    intro x hx
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop x] with z hz
    exact hGmono hx (hx.trans hz) hz
  have hQ : MonotoneOn (fun x => f x / ω x) (Ici x₀) := by
    have hd : ∀ x ≥ x₀, HasDerivAt (fun x => f x / ω x) ((f' x * ω x - f x * ω' x) / ω x ^ 2) x :=
      fun x hx => (hf x hx).div (hω x hx) (hωpos x hx).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₀)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' : x ≥ x₀ := interior_subset hx
    rw [(hd x hx').deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have h1 : m x * (f x * ω' x - ω x * f' x) ≤ 0 := hGle x hx'
    have h2 : f x * ω' x - ω x * f' x ≤ 0 := by
      by_contra h
      push Not at h
      have := mul_pos (hm0 x) h
      linarith only [this, h1]
    linarith only [h2]
  intro x hx
  have h1 := hQ (mem_Ici.mpr le_rfl) hx hx
  have h2 := hωpos x hx
  calc f x₀ / ω x₀ * ω x ≤ f x / ω x * ω x := mul_le_mul_of_nonneg_right h1 h2.le
    _ = f x := div_mul_cancel₀ _ h2.ne'

/-! ### The subsolution -/

/-- `ω(x) = exp(DP[log(x + P) − log x])`, i.e. `(1 + P/x)^{DP}`. -/
private noncomputable def subω (D P x : ℝ) : ℝ := Real.exp (D * P * (Real.log (x + P) - Real.log x))

private noncomputable def subω1 (D P x : ℝ) : ℝ := subω D P x * (D * P * (1 / (x + P) - 1 / x))

private noncomputable def subω2 (D P x : ℝ) : ℝ :=
  subω D P x * ((D * P * (1 / (x + P) - 1 / x)) ^ 2 + D * P * (1 / x ^ 2 - 1 / (x + P) ^ 2))

private lemma hasDerivAt_subω {D P x : ℝ} (hP : 0 < P) (hx : 0 < x) :
    HasDerivAt (subω D P) (subω1 D P x) x ∧ HasDerivAt (subω1 D P) (subω2 D P x) x := by
  have hxP : 0 < x + P := by positivity
  have h1 : HasDerivAt (fun x => D * P * (Real.log (x + P) - Real.log x)) (D * P * (1 / (x + P) - 1 / x)) x := by
    have h2 := (((hasDerivAt_id x).add_const P).log hxP.ne').sub (Real.hasDerivAt_log hx.ne')
    refine (h2.const_mul (D * P)).congr_deriv ?_
    simp [one_div]
  have h3 : HasDerivAt (subω D P) (subω1 D P x) x := h1.exp
  refine ⟨h3, ?_⟩
  have h4 : HasDerivAt (fun x => D * P * (1 / (x + P) - 1 / x)) (D * P * (1 / x ^ 2 - 1 / (x + P) ^ 2)) x := by
    have h5 : HasDerivAt (fun x : ℝ => 1 / (x + P)) (-(1 / (x + P) ^ 2)) x := by
      have := ((hasDerivAt_id x).add_const P).inv hxP.ne'
      simp only [id, one_div] at this ⊢
      refine this.congr_deriv ?_
      field_simp
    have h6 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by
      have := hasDerivAt_inv hx.ne'
      simp only [one_div]
      exact this
    refine ((h5.sub h6).const_mul (D * P)).congr_deriv ?_
    ring
  refine (h3.mul h4).congr_deriv ?_
  simp only [subω1, subω2]
  ring

private lemma subω_sub {D P a ν E x : ℝ} (hD : 6 ≤ D) (hP : 1 ≤ P) (hν : 1 / 2 ≤ ν) (ha : 2 ≤ a) (hx : 1 ≤ x)
    (hE : E ≤ 6 * P ^ 2 / x ^ 2) :
    E * subω D P x ≤ ν * subω2 D P x - a * x * subω1 D P x := by
  have hP0 : 0 < P := by linarith only [hP]
  have hx0 : 0 < x := by linarith only [hx]
  have hxP : 0 < x + P := by positivity
  have hω : 0 < subω D P x := Real.exp_pos _
  have e1 : 1 / (x + P) - 1 / x = -(P / (x * (x + P))) := by field_simp; ring
  have h1 : 0 ≤ 1 / x ^ 2 - 1 / (x + P) ^ 2 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le (by linarith only [hP0]) 2)
  have key : E ≤ ν * ((D * P * (1 / (x + P) - 1 / x)) ^ 2 + D * P * (1 / x ^ 2 - 1 / (x + P) ^ 2)) -
      a * x * (D * P * (1 / (x + P) - 1 / x)) := by
    have h2 : 0 ≤ ν * (D * P * (1 / x ^ 2 - 1 / (x + P) ^ 2)) := by positivity
    have h3 : 1 / 2 * (D * P * (1 / (x + P) - 1 / x)) ^ 2 ≤ ν * (D * P * (1 / (x + P) - 1 / x)) ^ 2 :=
      mul_le_mul_of_nonneg_right hν (sq_nonneg _)
    have h4 : 6 * P ^ 2 / x ^ 2 ≤ 1 / 2 * (D * P * (1 / (x + P) - 1 / x)) ^ 2 - a * x * (D * P * (1 / (x + P) - 1 / x)) := by
      rw [e1]
      have e2 : 1 / 2 * (D * P * -(P / (x * (x + P)))) ^ 2 - a * x * (D * P * -(P / (x * (x + P)))) =
          P ^ 2 * (1 / 2 * D ^ 2 * P ^ 2 + a * D * x ^ 2 * (x + P)) / (x ^ 2 * (x + P) ^ 2) := by
        field_simp
        ring
      have e3 : 6 * P ^ 2 / x ^ 2 = P ^ 2 * (6 * (x + P) ^ 2) / (x ^ 2 * (x + P) ^ 2) := by field_simp
      rw [e2, e3]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      have h5 : 36 * P ^ 2 ≤ D ^ 2 * P ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hD]) (by positivity)
      have h6 : 12 * x ^ 2 ≤ a * D * x ^ 2 * (x + P) := by
        have h7 : 12 ≤ a * D := by nlinarith only [ha, hD]
        have h8 : 12 * x ^ 2 ≤ a * D * x ^ 2 := mul_le_mul_of_nonneg_right h7 (by positivity)
        have h9 : a * D * x ^ 2 ≤ a * D * x ^ 2 * (x + P) :=
          le_mul_of_one_le_right (by positivity) (by linarith only [hx, hP])
        exact h8.trans h9
      nlinarith only [h5, h6, sq_nonneg (x - P)]
    linarith only [h2, h3, h4, hE]
  calc E * subω D P x ≤ (ν * ((D * P * (1 / (x + P) - 1 / x)) ^ 2 + D * P * (1 / x ^ 2 - 1 / (x + P) ^ 2)) -
      a * x * (D * P * (1 / (x + P) - 1 / x))) * subω D P x := mul_le_mul_of_nonneg_right key hω.le
    _ = ν * subω2 D P x - a * x * subω1 D P x := by simp only [subω1, subω2]; ring

private lemma subω_bounds {D P x : ℝ} (hD : 0 ≤ D) (hP : 1 ≤ P) (hx : 1 ≤ x) :
    1 ≤ subω D P x ∧ subω D P x ≤ Real.exp (D * P * Real.log (1 + P)) ∧
      |subω1 D P x| ≤ D * P * Real.exp (D * P * Real.log (1 + P)) := by
  have hP0 : 0 < P := by linarith only [hP]
  have hx0 : 0 < x := by linarith only [hx]
  have h1 : 0 ≤ Real.log (x + P) - Real.log x := by
    rw [sub_nonneg]; exact Real.log_le_log hx0 (by linarith only [hP0])
  have h2 : Real.log (x + P) - Real.log x ≤ Real.log (1 + P) := by
    rw [← Real.log_div (by positivity) hx0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hx0]; nlinarith only [hx, hP0]
  have h3 : subω D P x ≤ Real.exp (D * P * Real.log (1 + P)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine ⟨Real.one_le_exp (by positivity), h3, ?_⟩
  have h4 : |1 / (x + P) - 1 / x| ≤ 1 := by
    have e1 : 1 / (x + P) - 1 / x = -(P / (x * (x + P))) := by field_simp; ring
    rw [e1, abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith only [hx, hP0, mul_pos hx0 hP0]
  unfold subω1
  rw [abs_mul, abs_of_pos (show 0 < subω D P x from Real.exp_pos _), abs_mul, abs_of_nonneg (by positivity : 0 ≤ D * P)]
  calc subω D P x * (D * P * |1 / (x + P) - 1 / x|) ≤ Real.exp (D * P * Real.log (1 + P)) * (D * P * 1) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

/-! ### The lower bound for the constructed family -/

set_option maxHeartbeats 1600000 in
/-- **Lower bound for the fuel on the hot side.** For all large `β`, uniformly in `ν ∈ [1/2, 1]`, with `P = P_*(a(β))`:
`f_β(x) ≥ exp(−8P log P)` for every `x ≥ 2`. -/
theorem hot_fuel_lower : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁, ∀ x ≥ (2 : ℝ),
    Real.exp (-(8 * (refP ν β * Real.log (refP ν β)))) ≤ profF ν β x := by
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βO, hO1, hO⟩ := V.prof_physODE_and_smooth
  obtain ⟨βp, hβp, hPt⟩ := fam_point canonColdFamily
  obtain ⟨C₁, hC₁, βa, hFa⟩ := Fa_family canonColdFamily
  refine ⟨max (max βA βZ) (max βO (max βp βa)), fun ν hν β hβ x hx => ?_⟩
  have b1 : βA ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have b2 : βZ ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have b3 : βO ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have b4 : βp ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  have b5 : βa ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ
  obtain ⟨hν1, hν2⟩ := hν
  have hν0 : 0 < ν := by linarith only [hν1]
  obtain ⟨hy, hy0⟩ := hZ β b2 ν ⟨hν1, hν2⟩
  have Fa := hA β b1 ν ⟨hν1, hν2⟩ _ hy hy0
  have hode := (hO ν ⟨hν1, hν2⟩ β b3).1
  obtain ⟨hxf, -, -⟩ := hFa β b5 ν ⟨hν1, hν2⟩
  obtain ⟨-, -, -, -, -, -, -, hμ0, -, -, -, hfenv, -⟩ := hPt β b4 ν ⟨hν1, hν2⟩
  set y := mZero canonK canonK' β ν with hy_def
  have ea : y.2.2.2.1 = refA ν β := rfl
  set a := refA ν β with ha_def
  have eP : Pstar y.2.2.2.1 = refP ν β := rfl
  set P := refP ν β with hP_def
  have ha : 50000 ≤ a := Fa.ha
  have hPb : 10 ^ 8 ≤ P := Fa.hPb
  have ha0 : 0 < a := by linarith only [ha]
  have hP1 : 1 ≤ P := by linarith only [hPb]
  have hP0 : 0 < P := by linarith only [hP1]
  set x₀ := aR β y with hx₀
  have hx₀1 : 1 ≤ x₀ := Fa.hR1
  have hx₀2 : x₀ < 2 := Fa.hR2
  have hβ0 : 0 < β := Fa.hβ
  -- values on the half-line
  have eF : ∀ t, 0 ≤ t → profF ν β t = asmF canonK canonK' β ν y t := fun t ht => by
    unfold profF; rw [abs_of_nonneg ht]
  have eF' : ∀ t, 0 ≤ t → profF' ν β t = asmF' canonK canonK' β ν y t := fun t ht => by
    unfold profF'; rw [if_pos ht]
  have eW : ∀ t, 0 ≤ t → profW ν β t = asmW canonK canonK' β ν y t := fun t ht => by
    unfold profW; rw [abs_of_nonneg ht]
  set M : ℝ := Real.exp (6 * P * Real.log (1 + P)) with hM
  have hM0 : 0 < M := Real.exp_pos _
  set A : ℝ := 4 * a * Real.exp a + 4 with hA_def
  have hA0 : 0 < A := by positivity
  -- the weighted Wronskian vanishes at infinity
  have hlim : Tendsto (fun x => Real.exp (-(a * x ^ 2 / (2 * ν))) *
      (profF ν β x * subω1 6 P x - subω 6 P x * profF' ν β x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (A * (6 * P * M) + M * (30 * P)) * (x ^ 0 * Real.exp (-x)) +
        (4 * (6 * P * M) + M * (30 * P)) * (x ^ 1 * Real.exp (-x))) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (A * (6 * P * M) + M * (30 * P))
      have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (4 * (6 * P * M) + M * (30 * P))
      have h4 := h2.add h3
      simpa using h4
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := by linarith only [ht]
    obtain ⟨-, w1, w2⟩ := subω_bounds (D := 6) (by norm_num) hP1 ht
    have f1 : 0 < profF ν β t ∧ profF ν β t ≤ A + 4 * t := by
      rw [eF t ht0]; exact ⟨(hfenv t ht0).1, (hfenv t ht0).2⟩
    have f2 : |profF' ν β t| ≤ 30 * P * (1 + t) := by
      have h5 := (hxf t ht0).1
      rw [eF' t ht0]
      rw [abs_mul, abs_of_nonneg ht0] at h5
      exact (le_mul_of_one_le_left (abs_nonneg _) ht).trans h5
    have w0 : 0 < subω 6 P t := Real.exp_pos _
    have g1 : |profF ν β t * subω1 6 P t - subω 6 P t * profF' ν β t| ≤
        (A + 4 * t) * (6 * P * M) + M * (30 * P * (1 + t)) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos f1.1]
        exact mul_le_mul f1.2 w2 (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_pos w0]
        exact mul_le_mul w1 f2 (abs_nonneg _) hM0.le
    have g2 : Real.exp (-(a * t ^ 2 / (2 * ν))) ≤ Real.exp (-t) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [le_div_iff₀ (by positivity)]
      have h6 : t * (2 * ν) ≤ t * 2 := mul_le_mul_of_nonneg_left (by linarith only [hν2]) ht0
      have h7 : t ≤ t ^ 2 := by nlinarith only [ht]
      have h8 : 2 * t ^ 2 ≤ a * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [ha]) (sq_nonneg t)
      linarith only [h6, h7, h8]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(a * t ^ 2 / (2 * ν))) * |profF ν β t * subω1 6 P t - subω 6 P t * profF' ν β t|
        ≤ Real.exp (-t) * ((A + 4 * t) * (6 * P * M) + M * (30 * P * (1 + t))) :=
          mul_le_mul g2 g1 (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have hcmp := compare_halfline (a := a) (ν := ν) (μ := refMu ν β) (x₀ := x₀) hν0 (le_of_lt hμ0)
    (f := profF ν β) (f' := profF' ν β) (E := fun x => Real.exp (profW ν β x)) (ω := subω 6 P) (ω' := subω1 6 P)
    (ω'' := subω2 6 P) (fun x _ => (hode x).1) (fun x _ => (hode x).2.1)
    (fun x hx => (hasDerivAt_subω hP0 (by linarith only [hx, hx₀1])).1)
    (fun x hx => (hasDerivAt_subω hP0 (by linarith only [hx, hx₀1])).2)
    (fun x hx => by
      have h0 : 0 ≤ x := by linarith only [hx, hx₀1]
      rw [eF x h0]; exact Fa.fpos x h0)
    (fun x _ => Real.exp_pos _)
    (fun x hx => by
      have h0 : 0 ≤ x := by linarith only [hx, hx₀1]
      have h1 := (Fa.hotE x hx).2
      refine subω_sub le_rfl hP1 hν1 (by linarith only [ha]) (hx₀1.trans hx) ?_
      show Real.exp (profW ν β x) ≤ _
      rw [eW x h0]; exact h1)
    hlim x (hx₀2.le.trans hx)
  obtain ⟨w1, -, -⟩ := subω_bounds (D := 6) (by norm_num) hP1 (show (1 : ℝ) ≤ x by linarith only [hx])
  obtain ⟨w1', w2', -⟩ := subω_bounds (D := 6) (by norm_num) hP1 hx₀1
  -- the value at the hot edge
  have hβP : β ≤ P := by
    have h1 := (abs_le.mp Fa.hPβ).1
    rw [eP, ea] at h1
    have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left ha hβ0.le
    linarith only [h1, h2, hβ0]
  have hlogP : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hβP
  have hZ6 : cutZ β = 6 * Real.log β := rfl
  have hf₀ : Real.exp (-(6 * Real.log P + 1)) ≤ profF ν β x₀ := by
    rw [eF x₀ (by linarith only [hx₀1]), Fa.hfR]
    have hs := Fa.hs1
    have hl := Fa.hlam1
    have h1 : 0 ≤ y.1 * (cutZ β - y.2.1) := by
      refine mul_nonneg (by linarith only [hl.1]) ?_
      rw [hZ6]; linarith only [hs.2, Fa.hlog]
    refine le_trans ?_ (innerTheta_bounds_pos h1).1
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h2 : y.1 * (cutZ β - y.2.1) ≤ 11 / 10 * (cutZ β + 1) := by
      refine mul_le_mul hl.2 (by linarith only [hs.1]) ?_ (by norm_num)
      rw [hZ6]; linarith only [hs.2, Fa.hlog]
    have h3 : (11 / 10 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_iff₀ (by positivity)]
    have h4 : 0 ≤ cutZ β + 1 := by rw [hZ6]; linarith only [Fa.hlog]
    calc y.1 * (cutZ β - y.2.1) ≤ 11 / 10 * (cutZ β + 1) := h2
      _ ≤ √2 * (cutZ β + 1) := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ √2 * (6 * Real.log P + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [hZ6]; linarith only [hlogP]
      _ = _ := mul_comm _ _
  -- conclusion
  have hf₀0 : 0 < profF ν β x₀ := lt_of_lt_of_le (Real.exp_pos _) hf₀
  have hw₀0 : 0 < subω 6 P x₀ := Real.exp_pos _
  have h1 : Real.exp (-(6 * Real.log P + 1)) / M ≤ profF ν β x := by
    calc Real.exp (-(6 * Real.log P + 1)) / M ≤ profF ν β x₀ / subω 6 P x₀ :=
          div_le_div₀ hf₀0.le hf₀ hw₀0 w2'
      _ ≤ profF ν β x₀ / subω 6 P x₀ * subω 6 P x := le_mul_of_one_le_right (by positivity) w1
      _ ≤ profF ν β x := hcmp
  refine le_trans ?_ h1
  rw [hM, ← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have hL : Real.log (1 + P) ≤ Real.log P + 1 / P := by
    have h2 : Real.log (1 + P) = Real.log P + Real.log (1 + 1 / P) := by
      rw [← Real.log_mul hP0.ne' (by positivity)]
      congr 1; field_simp; ring
    rw [h2]
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / P by positivity)
    linarith only [h3]
  have h4 : P * Real.log (1 + P) ≤ P * Real.log P + 1 := by
    have := mul_le_mul_of_nonneg_left hL hP0.le
    rwa [mul_add, mul_one_div_cancel hP0.ne'] at this
  have hlog1 : 10 ^ 6 ≤ Real.log P := Fa.hlog.trans hlogP
  have h5 : 6 * Real.log P + 7 ≤ 2 * (P * Real.log P) := by nlinarith only [hlog1, hPb]
  linarith only [h4, h5]

/-! ### The scales of the datum -/

/-- `Θ₀ = (β₀/(ρK₀))^{1/(ρ−1)}`. -/
noncomputable def dTheta (ρ : ℕ) (β₀ K₀ : ℝ) : ℝ := (β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1))

/-- `λ₀ = β₀ log β₀ · exp(−½Θ₀^ρ + h₀)`. -/
noncomputable def dLam (ρ : ℕ) (β₀ K₀ h₀ : ℝ) : ℝ :=
  β₀ * Real.log β₀ * Real.exp (-(1 / 2) * dTheta ρ β₀ K₀ ^ ρ + h₀)

lemma dTheta_eq (ρ : ℕ) (β₀ K₀ h₀ : ℝ) : (ChartState.mk β₀ K₀ h₀ 0 0).Theta ρ = dTheta ρ β₀ K₀ := rfl

lemma dTheta_pow {ρ : ℕ} (hρ : 2 ≤ ρ) {β₀ K₀ : ℝ} (hβ : 0 < β₀) (hK : 0 < K₀) :
    dTheta ρ β₀ K₀ ^ ρ = chartB ρ β₀ K₀ := by
  have h := V.Theta_rpow_eq_B hρ (y := ChartState.mk β₀ K₀ 0 0 0) hβ hK
  rw [Real.rpow_natCast] at h
  exact h

lemma dTheta_pos {ρ : ℕ} (hρ : 2 ≤ ρ) {β₀ K₀ : ℝ} (hβ : 0 < β₀) (hK : 0 < K₀) : 0 < dTheta ρ β₀ K₀ :=
  V.Theta_pos_of_pos hρ (y := ChartState.mk β₀ K₀ 0 0 0) hβ hK

/-- `q₀Θ₀ = ρΘ₀^ρ` with `q₀ = β₀/K₀`. -/
lemma q_mul_dTheta {ρ : ℕ} (hρ : 2 ≤ ρ) {β₀ K₀ : ℝ} (hβ : 0 < β₀) (hK : 0 < K₀) :
    β₀ / K₀ * dTheta ρ β₀ K₀ = ρ * dTheta ρ β₀ K₀ ^ ρ := by
  rw [dTheta_pow hρ hβ hK]
  exact V.q_mul_Theta_eq hρ (y := ChartState.mk β₀ K₀ 0 0 0) hβ hK

/-- `q₀ = β₀/K₀ = ρΘ₀^{ρ−1}`. -/
lemma q_eq {ρ : ℕ} (hρ : 2 ≤ ρ) {β₀ K₀ : ℝ} (hβ : 0 < β₀) (hK : 0 < K₀) :
    β₀ / K₀ = ρ * dTheta ρ β₀ K₀ ^ (ρ - 1) := by
  have h1 := q_mul_dTheta hρ hβ hK
  have h2 := dTheta_pos hρ hβ hK
  have e : dTheta ρ β₀ K₀ ^ ρ = dTheta ρ β₀ K₀ ^ (ρ - 1) * dTheta ρ β₀ K₀ := by
    rw [← pow_succ]; congr 1; omega
  rw [e, ← mul_assoc] at h1
  exact mul_right_cancel₀ h2.ne' h1

/-- The spatial scale of the chart is `λ₀`. -/
lemma dLam_eq {ρ : ℕ} (hρ : 2 ≤ ρ) {β₀ K₀ : ℝ} (h₀ : ℝ) (hβ : 1 < β₀) (hK : 0 < K₀) :
    (ChartState.mk β₀ K₀ h₀ 0 0).lam ρ = dLam ρ β₀ K₀ h₀ := by
  have hβ0 : 0 < β₀ := by linarith only [hβ]
  have hl : 0 < Real.log β₀ := Real.log_pos hβ
  unfold ChartState.lam dLam
  rw [dTheta_pow hρ hβ0 hK]
  have e : (calW β₀ - chartB ρ β₀ K₀) / 2 + h₀ = Real.log (β₀ * Real.log β₀) + (-(1 / 2) * chartB ρ β₀ K₀ + h₀) := by
    rw [Real.log_mul hβ0.ne' hl.ne']; unfold calW; ring
  show Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + h₀) = _
  rw [e, Real.exp_add, Real.exp_log (by positivity)]

/-! ### Growth of the scales -/

/-- `A(P log P + log β + 1) ≤ Θ^ρ` for all large `β`, for every constant `A`: here `p = ρ/(ρ−1) > 1` is used. -/
lemma ev_PlogP_le {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) {Kp : ℝ} (hKp : 0 < Kp) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kp →
      A * (refP ν β * Real.log (refP ν β) + Real.log β + 1) ≤ chartB ρ β K := by
  have hp1 : 1 < pExp ρ := V.one_lt_pExp_of_ge_two hρ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((ρ : ℝ) * Kp) ^ (-pExp ρ) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact Real.rpow_pos_of_pos (by positivity) _
  let N : PosPoly := PosPoly.oneAddPow (3 * A + 1) (by linarith only [hA]) 2
  filter_upwards [Terminal.ev_scales hν, Terminal.ev_poly hν N (sub_pos.mpr hp1) hκ0] with
    β ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hN K hK hKK
  have hβ0 : 0 < β := by linarith only [s1]
  have ha0 : 0 ≤ refA ν β := by linarith only [s2, s3]
  have hP0 : 0 < refP ν β := by linarith only [s1, s5]
  have h1 : κ * β ^ pExp ρ ≤ chartB ρ β K := by
    have h2 : (β / ((ρ : ℝ) * Kp)) ^ pExp ρ ≤ chartB ρ β K := by
      unfold chartB
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hβ0.le (by positivity)
        (mul_le_mul_of_nonneg_left hKK hρ0.le)) (by linarith only [hp1])
    have h3 : (β / ((ρ : ℝ) * Kp)) ^ pExp ρ = κ * β ^ pExp ρ := by
      rw [Real.div_rpow hβ0.le (by positivity), hκ, Real.rpow_neg (by positivity)]; ring
    linarith only [h2, h3]
  refine le_trans ?_ h1
  have hNe : N.eval (refA ν β) = (3 * A + 1) * (1 + refA ν β) ^ 2 := by
    simp only [N, PosPoly.eval_oneAddPow]
  rw [hNe] at hN
  have h4 : (3 * A + 1) * (1 + refA ν β) ^ 2 * β ≤ κ * β ^ pExp ρ := by
    have h5 := mul_le_mul_of_nonneg_right hN (Real.rpow_pos_of_pos hβ0 (pExp ρ)).le
    have e : β ^ (-(pExp ρ - 1)) * β ^ pExp ρ = β := by
      rw [← Real.rpow_add hβ0]; ring_nf; exact Real.rpow_one β
    rwa [mul_assoc, e] at h5
  refine le_trans ?_ h4
  have h6 : refP ν β ≤ β * (refA ν β + 4) := by linarith only [(abs_le.mp s7).2]
  have hlP0 : 0 ≤ Real.log (refP ν β) := Real.log_nonneg (by linarith only [s1, s5])
  have h7 : refP ν β * Real.log (refP ν β) ≤ β * (refA ν β + 4) * refA ν β :=
    mul_le_mul h6 s8 hlP0 (by positivity)
  have h8 : refP ν β * Real.log (refP ν β) + Real.log β + 1 ≤ 3 * (1 + refA ν β) ^ 2 * β := by
    have h9 : Real.log β ≤ β * refA ν β :=
      s3.trans (le_mul_of_one_le_left ha0 s1.le)
    nlinarith only [h7, h9, s1, mul_nonneg hβ0.le ha0, mul_nonneg hβ0.le (sq_nonneg (refA ν β))]
  calc A * (refP ν β * Real.log (refP ν β) + Real.log β + 1) ≤ A * (3 * (1 + refA ν β) ^ 2 * β) :=
        mul_le_mul_of_nonneg_left h8 hA
    _ ≤ (3 * A + 1) * (1 + refA ν β) ^ 2 * β := by
        have : 0 ≤ (1 + refA ν β) ^ 2 * β := by positivity
        nlinarith only [this]

/-- `P ≍ β log β`. -/
lemma ev_P_scale {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∀ᶠ β in atTop, β * Real.log β ≤ refP ν β ∧ refP ν β ≤ 4 * (β * Real.log β) := by
  filter_upwards [Terminal.ev_scales hν] with β ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
  have hβ0 : 0 < β := by linarith only [s1]
  have h1 := abs_le.mp s7
  have h2 : Real.log (Real.log β) ≤ Real.log β / 4 := by
    have h3 := Real.log_le_sub_one_of_pos (show 0 < Real.log β / 8 by linarith only [s2])
    have h4 : Real.log (Real.log β / 8) = Real.log (Real.log β) - Real.log 8 := by
      rw [Real.log_div (by linarith only [s2]) (by norm_num)]
    have h5 : Real.log 8 ≤ 7 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith only [h3, h4, h5, s2]
  have h6 := abs_le.mp s6
  have h7 : β * Real.log β ≤ β * (refA ν β - 4) := mul_le_mul_of_nonneg_left (by linarith only [h6.1, h2, s2]) hβ0.le
  have h8 : β * (refA ν β + 4) ≤ β * (4 * Real.log β) := mul_le_mul_of_nonneg_left (by linarith only [h6.2, h2, s2]) hβ0.le
  constructor <;> linarith only [h1.1, h1.2, h7, h8]

/-! ### Upper bounds of the fuel on the hot side -/

set_option maxHeartbeats 1600000 in
/-- **The far hot fuel**: for `x ≥ 2` with `log x ≤ C_xβ^p`, `p < 1/ν`, the reference fuel is at most
`β^{−2}exp(−P/25)`. -/
theorem hot_fuel_upper {ρ : ℕ} {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hp : pExp ρ < ν⁻¹) (Cx : ℝ) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ x : ℝ, 2 ≤ x → Real.log x ≤ Cx * β ^ pExp ρ →
      profF ν β x ≤ β⁻¹ ^ 2 * Real.exp (-(refP ν β / 25)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βs, hβs, hsm⟩ := DynCold.poly_rpow_small (16 * Real.exp 7 * Cx) 2 (κ := ν⁻¹ - pExp ρ) (η := 1)
    (by linarith) one_pos
  refine ⟨max (max βZ βA) (max (max βC βs) 18), fun β hβ x hx2 hlog => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβC : βC ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hβs' : βs ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hβ3 : 18 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hβ0 : 0 < β := by linarith
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  have FA := hA β hβA ν hνI _ hy hy0
  have cf := hC β hβC ν hνI
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = famA canonK canonK' ν β := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = famMu canonK canonK' ν β := ⟨_, rfl⟩
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have ha0 : 0 < a := by linarith
  have hμ0 : 0 < μ := by rw [hμ]; exact cf.hmu
  have hx0 : 0 < x := by linarith
  have hrF : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold profF; rw [abs_of_nonneg hx0.le]
  have h2 := FA.hotf2 x hx2
  rw [← hrF] at h2
  have eP : refP ν β = Pstar a := by rw [ha]; rfl
  have h2' : profF ν β x
      ≤ hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1
        * Real.exp (-(Pstar a / 25)) * (x / 2) ^ (μ / a) := by
    rw [ha, hμ]; exact h2
  obtain ⟨hA0, hA1⟩ := FA.hA
  have hmuP : μ * Pstar a ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := by
    rw [hμ, ha]; exact cf.hmuP
  have hPβ : β ≤ Pstar a := by rw [ha]; exact cf.hPβ
  have hμβ : μ ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) := by
    have h3 : μ * β ≤ μ * Pstar a := mul_le_mul_of_nonneg_left hPβ hμ0.le
    have h4 : β ^ (1 - 1 / ν) = β ^ (-ν⁻¹) * β := by
      rw [← Real.rpow_add_one hβ0.ne']
      congr 1
      rw [one_div]; ring
    rw [h4] at hmuP
    have h5 : μ * β ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) * β := by linarith
    exact le_of_mul_le_mul_right h5 hβ0
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have ht0 : 0 ≤ μ / a := (div_pos hμ0 ha0).le
  have hβp0 : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβ0 _
  have hexp1 : μ / a * Real.log x ≤ 1 := by
    have h6 := hsm β hβs' a ha0.le (by rw [ha]; exact cf.halog)
    have h7 : μ / a ≤ 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) := by
      rw [div_le_iff₀ ha0]
      have e : 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) * a = 16 * Real.exp 7 * a ^ 3 * β ^ (-ν⁻¹) := by
        ring
      rw [e]; exact hμβ
    have h8 : μ / a * Real.log x ≤ 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) * (Cx * β ^ pExp ρ) :=
      mul_le_mul h7 hlog hlogx (by positivity)
    have e9 : 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) * (Cx * β ^ pExp ρ)
        = 16 * Real.exp 7 * Cx * a ^ 2 * β ^ (-(ν⁻¹ - pExp ρ)) := by
      have e10 : β ^ (-ν⁻¹) * β ^ pExp ρ = β ^ (-(ν⁻¹ - pExp ρ)) := by
        rw [← Real.rpow_add hβ0]; congr 1; ring
      calc 16 * Real.exp 7 * a ^ 2 * β ^ (-ν⁻¹) * (Cx * β ^ pExp ρ)
          = 16 * Real.exp 7 * Cx * a ^ 2 * (β ^ (-ν⁻¹) * β ^ pExp ρ) := by ring
        _ = _ := by rw [e10]
    linarith
  have hpow : (x / 2) ^ (μ / a) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have h6 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
    have h7 : Real.log (x / 2) * (μ / a) ≤ Real.log x * (μ / a) :=
      mul_le_mul_of_nonneg_right h6 ht0
    linarith
  have he3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hpow0 : 0 ≤ (x / 2) ^ (μ / a) := Real.rpow_nonneg (by positivity) _
  have hA6 : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 * 3 ≤ β⁻¹ ^ 2 := by
    have h3 : 6 / β ^ 3 * 3 ≤ β⁻¹ ^ 2 := by
      have e : β⁻¹ ^ 2 = β / β ^ 3 := by field_simp
      rw [e, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith only [hβ3]) (by positivity)
    exact (mul_le_mul_of_nonneg_right hA1 (by norm_num)).trans h3
  rw [eP]
  calc profF ν β x ≤ _ := h2'
    _ ≤ hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 * Real.exp (-(Pstar a / 25)) * 3 :=
        mul_le_mul_of_nonneg_left (hpow.trans he3) (by positivity)
    _ = hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 * 3 * Real.exp (-(Pstar a / 25)) := by ring
    _ ≤ β⁻¹ ^ 2 * Real.exp (-(Pstar a / 25)) := mul_le_mul_of_nonneg_right hA6 (Real.exp_pos _).le

/-- **The fuel behind the reaction layer**: `f ≤ β^{−2}` on `[1 + δ, 2]`. -/
theorem layer_fuel_upper {δ : ℝ} (hδ : 0 < δ) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x : ℝ, 1 + δ ≤ x → x ≤ 2 → profF ν β x ≤ β⁻¹ ^ 2 := by
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  refine ⟨max (max βZ βA) (max 6 (Real.exp (2 / δ))), fun β hβ ν hν x hx1 hx2 => ?_⟩
  have b1 : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have b2 : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have b3 : 6 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have b4 : Real.exp (2 / δ) ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hβ0 : 0 < β := by linarith only [b3]
  obtain ⟨hy, hy0⟩ := hZ β b1 ν hν
  have Fa := hA β b2 ν hν _ hy hy0
  set y := mZero canonK canonK' β ν with hy_def
  obtain ⟨hA0, hA1⟩ := Fa.hA
  have hP8 := Fa.hPb
  -- the hot edge lies below `1 + δ`
  have hR : aR β y < 1 + δ := by
    have h1 : innerC0 + Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β := Fa.hηR
    have hZ6 : cutZ β = 6 * Real.log β := rfl
    have h2 := innerC0_bounds.1
    have hlog : 2 / δ ≤ Real.log β := by rwa [Real.le_log_iff_exp_le hβ0]
    have hl6 := Fa.hlog
    have hcZ1 : 1 ≤ cutZ β := by rw [hZ6]; linarith only [hl6]
    have h3 : Pstar y.2.2.2.1 * (aR β y - 1) ≤ 2 * cutZ β := by
      have h2' : (-5 / 4 : ℝ) ≤ innerC0 := h2
      linarith only [h1, h2', hcZ1, hZ6, hl6]
    have h4 : β ≤ Pstar y.2.2.2.1 := by
      have h5 := (abs_le.mp Fa.hPβ).1
      have h6 : β * 50000 ≤ β * y.2.2.2.1 := mul_le_mul_of_nonneg_left Fa.ha hβ0.le
      linarith only [h5, h6, hβ0]
    have h7 : cutZ β ^ 2 ≤ β := by
      have h8 : cutZ β ^ 2 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hcZ1 (by norm_num)
      have h9 := Fa.hbig
      have h10 : 0 ≤ cutZ β ^ 7 := by positivity
      linarith only [h8, h9, h10]
    have h11 : 2 * cutZ β < δ * cutZ β ^ 2 := by
      have h12 : 2 < δ * cutZ β := by
        rw [div_le_iff₀' hδ] at hlog
        rw [hZ6]
        nlinarith only [hlog, hδ, hl6]
      nlinarith only [h12, hcZ1]
    have h13 : Pstar y.2.2.2.1 * (aR β y - 1) < Pstar y.2.2.2.1 * δ := by
      calc _ ≤ 2 * cutZ β := h3
        _ < δ * cutZ β ^ 2 := h11
        _ ≤ δ * Pstar y.2.2.2.1 := mul_le_mul_of_nonneg_left (h7.trans h4) hδ.le
        _ = _ := mul_comm _ _
    have h14 := lt_of_mul_lt_mul_left h13 (by linarith only [hP8])
    linarith only [h14]
  have hx0 : 0 ≤ x := by linarith only [hx1, hδ]
  have e : profF ν β x = asmF canonK canonK' β ν y x := by unfold profF; rw [abs_of_nonneg hx0]
  rw [e]
  refine (Fa.hotf12 x ⟨by linarith only [hR, hx1], hx2⟩).trans ?_
  have h1 : Real.exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Pstar y.2.2.2.1 * (x - aR β y) / 20 := by
      have h2 : 0 ≤ x - aR β y := by linarith only [hR, hx1]
      have h3 : 0 ≤ Pstar y.2.2.2.1 := by linarith only [hP8]
      positivity
    linarith only [this]
  calc _ ≤ hotA β y.1 y.2.1 * 1 := mul_le_mul_of_nonneg_left h1 hA0.le
    _ ≤ 6 / β ^ 3 := by rw [mul_one]; exact hA1
    _ ≤ β⁻¹ ^ 2 := by
        have e : β⁻¹ ^ 2 = β / β ^ 3 := by field_simp
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith only [b3]) (by positivity)

end ThermoBlowup.Dyn.DatumShape
