/-
# Lemma `geompairv4:variation` for the constructed family

For the constructed profile, with `D = x∂ₓ`, `D²f = (x + ax³/ν)f' + ν⁻¹x²(E − μ)f`,
`D²w = (x + ax³)w' + 2ax² − x²r` (`r = ν⁻¹Ef`), `m = e^{-ax²/2}`, `m_ν = e^{-ax²/(2ν)}`:

* `(geompairv4:commonvariation)` `∫_0^∞(1 + x)m(|D²f| + |D²w|) ≤ N(a)`;
* `(geompairv4:naturalvariation)` `∫_0^∞m_ν(f/f(0))|D²f| ≤ N(a)μP`.

The proof follows the paper: on the cold interval the exact Neumann fluxes
`νm_νf' = ∫_0^x m_ν(E − μ)f`, `mw' = ∫_0^x m(2a − r)` and the scale relations give
`m|f'| + m|w'| ≤ N(a)` and `m_ν|f'| ≤ N(a)μP`; on the logarithmic strip the weighted `L²` bound
`‖DF_a‖_{X²} ≤ Ca⁷P` (`DFa_family`) and Cauchy–Schwarz suffice, the strip having length and
weight `O(P⁻¹)`; on the hot half-line the crude bounds `|xf'|, |xw' + 2| ≤ 30P_*(1 + x)`, the hot
suppression of `Ef` and the Gaussian tail `e^{-a/2} ≤ 120a²/P` (resp. `e^{-a/(2ν)} ≤ N(a)μ`) close
the estimate.
-/
import ThermoBlowup.ProfileMult
import ThermoBlowup.DFaFamily
import ThermoBlowup.GaussianReserve
import ThermoBlowup.AgmonCor2
import ThermoBlowup.FluxFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Scalar tools -/

/-- For `x ≥ 1`, `b ≥ 1`: `e^{-bx²/2} ≤ e^{-x²/2}e^{-(b-1)/2}`. -/
lemma gw_le_gw_one_mul {b x : ℝ} (hb : 1 ≤ b) (hx : 1 ≤ x) :
    gw b x ≤ gw 1 x * exp (-((b - 1) / 2)) := by
  unfold gw
  rw [← exp_add]
  apply exp_le_exp.mpr
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  nlinarith

/-- The Gaussian tail of a polynomial weight beyond `c ≥ 1`. -/
lemma tail_poly_gw_le {b c : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw b x) (Ioi c) ∧
    ∫ x in Ioi c, (1 + x) ^ k * gw b x ≤
      exp (-((b - 1) / 2)) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * gw 1 x := by
  have hI1 : IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw 1 x) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := (k : ℝ)) (b := 1) (by positivity) (by norm_num)
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only
    rw [Real.rpow_natCast]
  have hsub : Ioi c ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith)
  have hIb : IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw b x) (Ioi c) := by
    have h := integrableOn_poly_gw' (r := (k : ℝ)) (b := b) (by positivity) (by linarith)
    refine (h.mono_set hsub).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only
    rw [Real.rpow_natCast]
  refine ⟨hIb, ?_⟩
  have hmono : ∫ x in Ioi c, (1 + x) ^ k * gw b x ≤
      ∫ x in Ioi c, exp (-((b - 1) / 2)) * ((1 + x) ^ k * gw 1 x) := by
    apply setIntegral_mono_on hIb ((hI1.mono_set hsub).const_mul _) measurableSet_Ioi
    intro x hx
    have hx1 : 1 ≤ x := le_trans hc (le_of_lt hx)
    have h1 := gw_le_gw_one_mul hb hx1
    have hp : 0 ≤ (1 + x) ^ k := by positivity
    calc (1 + x) ^ k * gw b x ≤ (1 + x) ^ k * (gw 1 x * exp (-((b - 1) / 2))) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = exp (-((b - 1) / 2)) * ((1 + x) ^ k * gw 1 x) := by ring
  rw [integral_const_mul] at hmono
  refine hmono.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  apply setIntegral_mono_set hI1
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
    exact mul_nonneg (pow_nonneg this.le k) (gw_pos 1 x).le
  · exact Eventually.of_forall (fun x hx => hsub hx)

/-- **The cold weight ratio**: `μPe^{a(ν⁻¹ − 1)/2} ≤ 2·10¹¹a⁸` from the scale relations
`μ ≤ 10⁵a⁶P^{-1/ν}`, `1/120 ≤ Pe^{-a/2} ≤ 120a²`. -/
lemma cold_ratio_le {a ν μ P : ℝ} (ha : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hP : 0 < P)
    (hμ : μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))) (hm1 : 1 / 120 ≤ P * exp (-(a / 2)))
    (hm2 : P * exp (-(a / 2)) ≤ 120 * a ^ 2) (hμ0 : 0 ≤ μ) :
    μ * P * exp (a * (1 / ν - 1) / 2) ≤ 2 * 10 ^ 11 * a ^ 8 := by
  have hν0 : 0 < ν := by linarith
  have hL0 : 0 ≤ 1 / ν := by positivity
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have he : exp (a / 2) ≤ 120 * P := by
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
    have := mul_le_mul_of_nonneg_right hm1 (exp_pos (a / 2)).le
    rw [e] at this; linarith
  have h1 : exp (a * (1 / ν - 1) / 2) = exp (a / 2) ^ (1 / ν) * exp (-(a / 2)) := by
    rw [← Real.exp_mul, ← exp_add]; congr 1; ring
  have h2 : exp (a / 2) ^ (1 / ν) ≤ (120 * P) ^ (1 / ν) :=
    Real.rpow_le_rpow (exp_pos _).le he hL0
  have h3 : (120 * P) ^ (1 / ν) = (120 : ℝ) ^ (1 / ν) * P ^ (1 / ν) :=
    Real.mul_rpow (by norm_num) hP.le
  have h4 : (120 : ℝ) ^ (1 / ν) ≤ 14400 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 120) hL2
    have e : (120 : ℝ) ^ (2 : ℝ) = 14400 := by rw [Real.rpow_two]; norm_num
    linarith
  have h5 : P ^ (-(1 / ν)) * P ^ (1 / ν) = 1 := by
    rw [Real.rpow_neg hP.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hP _).ne']
  have hPr : 0 < P ^ (1 / ν) := Real.rpow_pos_of_pos hP _
  have hex := exp_pos (-(a / 2))
  rw [h1]
  calc μ * P * (exp (a / 2) ^ (1 / ν) * exp (-(a / 2)))
      ≤ (10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))) * P *
          (((120 : ℝ) ^ (1 / ν) * P ^ (1 / ν)) * exp (-(a / 2))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hμ hP.le) _ (by positivity) (by positivity)
        rw [← h3]
        exact mul_le_mul_of_nonneg_right h2 hex.le
    _ = 10 ^ 5 * a ^ 6 * (P ^ (-(1 / ν)) * P ^ (1 / ν)) * (120 : ℝ) ^ (1 / ν) *
          (P * exp (-(a / 2))) := by ring
    _ ≤ 10 ^ 5 * a ^ 6 * 1 * 14400 * (120 * a ^ 2) := by
        rw [h5]
        apply mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) hm2 (by positivity)
          (by positivity)
    _ ≤ 2 * 10 ^ 11 * a ^ 8 := by nlinarith [pow_pos (by linarith : (0:ℝ) < a) 8]

/-- **The natural Gaussian factor**: `e^{-a/(2ν)} ≤ 10⁵(120a²)²μ` from
`P^{-1/ν}/10⁵ ≤ μ` and `Pe^{-a/2} ≤ 120a²`. -/
lemma natural_gauss_le {a ν μ P : ℝ} (ha : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hP : 0 < P)
    (hμ : P ^ (-(1 / ν)) / 10 ^ 5 ≤ μ) (hm2 : P * exp (-(a / 2)) ≤ 120 * a ^ 2) :
    exp (-(a / ν / 2)) ≤ 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ := by
  have hν0 : 0 < ν := by linarith
  have hL0 : 0 ≤ 1 / ν := by positivity
  have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have he : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by rw [le_div_iff₀ hP]; linarith
  have h1 : exp (-(a / ν / 2)) = exp (-(a / 2)) ^ (1 / ν) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hA : 1 ≤ 120 * a ^ 2 := by nlinarith
  have h2 : exp (-(a / 2)) ^ (1 / ν) ≤ (120 * a ^ 2 / P) ^ (1 / ν) :=
    Real.rpow_le_rpow (exp_pos _).le he hL0
  have h3 : (120 * a ^ 2 / P) ^ (1 / ν) = (120 * a ^ 2) ^ (1 / ν) * P ^ (-(1 / ν)) := by
    rw [Real.div_rpow (by positivity) hP.le, Real.rpow_neg hP.le, div_eq_mul_inv]
  have h4 : (120 * a ^ 2) ^ (1 / ν) ≤ (120 * a ^ 2) ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hA hL2
    rwa [Real.rpow_two] at this
  have hPr : 0 < P ^ (-(1 / ν)) := Real.rpow_pos_of_pos hP _
  rw [h1]
  calc exp (-(a / 2)) ^ (1 / ν) ≤ (120 * a ^ 2) ^ (1 / ν) * P ^ (-(1 / ν)) := by rw [← h3]; exact h2
    _ ≤ (120 * a ^ 2) ^ 2 * (10 ^ 5 * μ) := by
        apply mul_le_mul h4 _ hPr.le (by positivity)
        linarith
    _ = 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ := by ring

/-- **The Neumann flux on `[0, x]`**: `m_b(x)g'(x) = g'(0) + ∫_0^x m_b(g'' − btg')`. -/
lemma gauss_flux_on {b x : ℝ} {g' g'' : ℝ → ℝ} (hx : 0 ≤ x)
    (hd : ∀ t ∈ Icc 0 x, HasDerivAt g' (g'' t) t) (hc : ContinuousOn g'' (Icc 0 x)) :
    gw b x * g' x = g' 0 + ∫ t in (0 : ℝ)..x, gw b t * (g'' t - b * t * g' t) := by
  have hcg : ContinuousOn g' (Icc 0 x) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hD : ∀ t ∈ Icc 0 x, HasDerivAt (fun t => gw b t * g' t)
      (gw b t * (g'' t - b * t * g' t)) t := by
    intro t ht
    exact ((hasDerivAt_gw_x b t).mul (hd t ht)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t => gw b t * (g'' t - b * t * g' t)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact (continuous_gw b).continuousOn.mul (hc.sub ((continuousOn_const.mul continuousOn_id).mul hcg))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hD t (by rwa [uIcc_of_le hx] at ht)) hint
  rw [hftc]
  have h0 : gw b 0 = 1 := by unfold gw; simp
  rw [h0]; ring

/-! ### The cold interval -/

/-- **The cold fluxes** under `DirectHyp`: on `[0, x_c]`, `x_c = x(-100 log P)`,
`m_ν|f'| ≤ 4μP`, `m|f'| ≤ 8·10¹¹a⁸`, `m|w'| ≤ 2a + 1`, and `E ≤ μ`. -/
lemma cold_fluxes {a ν μ P Cq : ℝ} {E F f f' w' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (hCq : 0 ≤ Cq) (hsmall : 10 ^ 5 * Cq ≤ P ^ 96)
    (hw : ∀ x, 0 ≤ x → HasDerivAt w' (a * x * w' x - 1 / ν * E x * f x + 2 * a) x)
    (hw0 : w' 0 = 0) {x : ℝ} (hx : 0 ≤ x) (hxc : x ≤ stripX P (-(100 * log P))) :
    gw (a / ν) x * |f' x| ≤ 4 * μ * P ∧ gw a x * |f' x| ≤ 8 * 10 ^ 11 * a ^ 8 ∧
    gw a x * |w' x| ≤ 2 * a + 1 ∧ E x ≤ μ := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hν1 := H.hν1
  have hν2 := H.hν2
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  obtain ⟨hX1, -⟩ := xi_minus_le_one H
  have hx1 : x ≤ 1 := le_trans hxc hX1
  set X := stripX P (-(100 * log P)) with hXdef
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  -- `E ≤ E_c ≤ 1/(10⁵P²) ≤ μ` on the cold interval
  have hEcs : ∀ t ∈ Icc 0 X, E t ≤ 1 / (10 ^ 5 * P ^ 2) := by
    intro t ht
    have h1 := H.hH4 t ht
    have e1 : exp (-(100 * log P)) = 1 / P ^ 100 := by
      have h := exp_neg_nat_mul_log hP0 100
      simpa using h
    rw [e1] at h1
    have h2 : Cq * P ^ 2 * (1 / P ^ 100) ≤ 1 / (10 ^ 5 * P ^ 2) := by
      rw [show Cq * P ^ 2 * (1 / P ^ 100) = Cq / P ^ 98 by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Cq * (10 ^ 5 * P ^ 2) = (10 ^ 5 * Cq) * P ^ 2 := by ring
        _ ≤ P ^ 96 * P ^ 2 := mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = 1 * P ^ 98 := by ring
    linarith
  have hEc : ∀ t ∈ Icc 0 X, E t ≤ μ := by
    intro t ht
    have h3 : 1 / (10 ^ 5 * P ^ 2) ≤ P ^ (-(1 / ν)) / 10 ^ 5 := by
      have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
      have h4 : P ^ (-(2 : ℝ)) ≤ P ^ (-(1 / ν)) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have h5 : P ^ (-(2 : ℝ)) = 1 / P ^ 2 := by
        rw [Real.rpow_neg hP0.le, Real.rpow_two, one_div]
      rw [h5] at h4
      have e : 1 / (10 ^ 5 * P ^ 2) = (1 / P ^ 2) / 10 ^ 5 := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h4 (by norm_num)
    linarith [hEcs t ht, H.hμ.1]
  -- the fuel flux with `b = a/ν`
  have hfd : ∀ t ∈ Icc 0 x, HasDerivAt f' ((a * t * f' t - (μ - E t) * f t) / ν) t :=
    fun t ht => (H.hode t ht.1).2
  have hcf : ContinuousOn f (Icc 0 x) := H.hfc.mono fun t ht => ht.1
  have hcE : ContinuousOn E (Icc 0 x) := H.hEc.mono fun t ht => ht.1
  have hcf' : ContinuousOn f' (Icc 0 x) := fun t ht => (hfd t ht).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (fun t => (a * t * f' t - (μ - E t) * f t) / ν) (Icc 0 x) :=
    (((continuousOn_const.mul continuousOn_id).mul hcf').sub
      ((continuousOn_const.sub hcE).mul hcf)).div_const ν
  have hfl := gauss_flux_on (b := a / ν) hx hfd hc1
  rw [H.hf'0, zero_add] at hfl
  have hint_eq : ∀ t, gw (a / ν) t * ((a * t * f' t - (μ - E t) * f t) / ν - a / ν * t * f' t) =
      gw (a / ν) t * ((E t - μ) * f t / ν) := fun t => by
    congr 1; field_simp; ring
  simp only [hint_eq] at hfl
  have hf0 : 0 < f 0 := (H.henv 0 le_rfl).1
  have hbnd : ∀ t ∈ Set.uIoc 0 x, ‖gw (a / ν) t * ((E t - μ) * f t / ν)‖ ≤ 2 * μ * P / ν := by
    intro t ht
    rw [uIoc_of_le hx] at ht
    have htX : t ∈ Icc 0 X := ⟨ht.1.le, le_trans ht.2 hxc⟩
    have hE0 := (H.hE t ht.1.le).1
    have hEt := hEc t htX
    have hft := H.hfcold t htX
    have hf0P := H.hf0
    have hft0 := (H.henv t ht.1.le).1
    have hg : gw (a / ν) t ≤ 1 := gw_le_one' (by positivity) t
    have hg0 := (gw_pos (a / ν) t).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0, abs_div, abs_mul, abs_of_pos hft0,
      abs_of_pos hν0]
    have h1 : |E t - μ| ≤ 2 * μ := by rw [abs_le]; constructor <;> linarith
    have h2 : |E t - μ| * f t ≤ 2 * μ * P := mul_le_mul h1 (hft.trans hf0P) hft0.le (by positivity)
    calc gw (a / ν) t * (|E t - μ| * f t / ν) ≤ 1 * (2 * μ * P / ν) :=
          mul_le_mul hg (div_le_div_of_nonneg_right h2 hν0.le) (by positivity) zero_le_one
      _ = 2 * μ * P / ν := one_mul _
  have hflux1 : gw (a / ν) x * |f' x| ≤ 4 * μ * P := by
    have h1 : |gw (a / ν) x * f' x| ≤ 2 * μ * P / ν * |x - 0| := by
      rw [hfl]; exact intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rw [abs_mul, abs_of_pos (gw_pos _ x), sub_zero, abs_of_nonneg hx] at h1
    have h2 : 2 * μ * P / ν * x ≤ 4 * μ * P := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hν0]
      have : 0 ≤ μ * P := by positivity
      nlinarith
    linarith
  refine ⟨hflux1, ?_, ?_, hEc x ⟨hx, hxc⟩⟩
  · -- `m|f'| = e^{a(ν⁻¹-1)x²/2}m_ν|f'|`
    have hratio : gw a x = gw (a / ν) x * exp (a * (1 / ν - 1) * x ^ 2 / 2) := by
      unfold gw; rw [← exp_add]; congr 1; field_simp; ring
    have hexp : exp (a * (1 / ν - 1) * x ^ 2 / 2) ≤ exp (a * (1 / ν - 1) / 2) := by
      apply exp_le_exp.mpr
      have hL : 0 ≤ 1 / ν - 1 := by
        have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
        linarith
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ a * (1 / ν - 1) := by positivity
      nlinarith
    have hR := cold_ratio_le ha1 hν1 hν2.le hP0 H.hμ.2 H.hm1.1 H.hm1.2 hμ0
    rw [hratio]
    calc gw (a / ν) x * exp (a * (1 / ν - 1) * x ^ 2 / 2) * |f' x|
        = exp (a * (1 / ν - 1) * x ^ 2 / 2) * (gw (a / ν) x * |f' x|) := by ring
      _ ≤ exp (a * (1 / ν - 1) / 2) * (4 * μ * P) :=
          mul_le_mul hexp hflux1 (mul_nonneg (gw_pos _ x).le (abs_nonneg _)) (exp_pos _).le
      _ = 4 * (μ * P * exp (a * (1 / ν - 1) / 2)) := by ring
      _ ≤ 4 * (2 * 10 ^ 11 * a ^ 8) := by linarith
      _ = 8 * 10 ^ 11 * a ^ 8 := by ring
  · -- the temperature flux with `b = a`
    have hcw' : ContinuousOn w' (Icc 0 x) := fun t ht => (hw t ht.1).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (fun t => a * t * w' t - 1 / ν * E t * f t + 2 * a) (Icc 0 x) :=
      (((continuousOn_const.mul continuousOn_id).mul hcw').sub
        ((continuousOn_const.mul hcE).mul hcf)).add continuousOn_const
    have hfl2 := gauss_flux_on (b := a) hx (fun t ht => hw t ht.1) hc2
    rw [hw0, zero_add] at hfl2
    have hint2 : ∀ t, gw a t * (a * t * w' t - 1 / ν * E t * f t + 2 * a - a * t * w' t) =
        gw a t * (2 * a - 1 / ν * E t * f t) := fun t => by congr 1; ring
    simp only [hint2] at hfl2
    have hbnd2 : ∀ t ∈ Set.uIoc 0 x, ‖gw a t * (2 * a - 1 / ν * E t * f t)‖ ≤ 2 * a + 1 := by
      intro t ht
      rw [uIoc_of_le hx] at ht
      have htX : t ∈ Icc 0 X := ⟨ht.1.le, le_trans ht.2 hxc⟩
      have hE0 := (H.hE t ht.1.le).1
      have hEt := hEcs t htX
      have hft := H.hfcold t htX
      have hft0 := (H.henv t ht.1.le).1
      have hg : gw a t ≤ 1 := gw_le_one' (by linarith) t
      have hg0 := (gw_pos a t).le
      have hr : 1 / ν * E t * f t ≤ 1 := by
        have h1 : E t * f t ≤ 1 / (10 ^ 5 * P ^ 2) * P :=
          mul_le_mul hEt (hft.trans H.hf0) hft0.le (by positivity)
        have h2 : 1 / (10 ^ 5 * P ^ 2) * P ≤ 1 / 2 := by
          rw [show 1 / (10 ^ 5 * P ^ 2) * P = 1 / (10 ^ 5 * P) by field_simp]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have h3 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
        calc 1 / ν * E t * f t = 1 / ν * (E t * f t) := by ring
          _ ≤ 2 * (1 / 2) := mul_le_mul h3 (h1.trans h2) (by positivity) (by norm_num)
          _ = 1 := by norm_num
      have hr0 : 0 ≤ 1 / ν * E t * f t := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
      have h4 : |2 * a - 1 / ν * E t * f t| ≤ 2 * a + 1 := by
        rw [abs_le]; constructor <;> linarith
      calc gw a t * |2 * a - 1 / ν * E t * f t| ≤ 1 * (2 * a + 1) :=
            mul_le_mul hg h4 (abs_nonneg _) zero_le_one
        _ = 2 * a + 1 := one_mul _
    have h1 : |gw a x * w' x| ≤ (2 * a + 1) * |x - 0| := by
      rw [hfl2]; exact intervalIntegral.norm_integral_le_of_norm_le_const hbnd2
    rw [abs_mul, abs_of_pos (gw_pos _ x), sub_zero, abs_of_nonneg hx] at h1
    have h2 : (2 * a + 1) * x ≤ 2 * a + 1 := by nlinarith
    linarith


/-- Arithmetic for the cold integrand. -/
lemma cold_sum_arith {a A1 A2 μP : ℝ} (ha : 1 ≤ a)
    (h1 : A1 ≤ (1 + 2 * a) * (8 * 10 ^ 11 * a ^ 8) + 4 * μP)
    (h2 : A2 ≤ (1 + a) * (2 * a + 1) + (2 * a + 2 * μP)) (hμP : μP ≤ 10 ^ 5 * a ^ 6) :
    A1 + A2 ≤ 25 * 10 ^ 11 * (a + 1) ^ 9 := by
  have ha0 : 0 ≤ a := by linarith
  have hb : 1 ≤ a + 1 := by linarith
  have p8 : a ^ 8 ≤ (a + 1) ^ 8 := pow_le_pow_left₀ ha0 (by linarith) 8
  have p6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0 (by linarith) 6
  have q6 : (a + 1) ^ 6 ≤ (a + 1) ^ 9 := pow_le_pow_right₀ hb (by norm_num)
  have q2 : (a + 1) ^ 2 ≤ (a + 1) ^ 9 := pow_le_pow_right₀ hb (by norm_num)
  have q1 : (a + 1) ≤ (a + 1) ^ 9 := by
    have := pow_le_pow_right₀ hb (by norm_num : 1 ≤ 9); simpa using this
  have t1 : (1 + 2 * a) * (8 * 10 ^ 11 * a ^ 8) ≤ 16 * 10 ^ 11 * (a + 1) ^ 9 := by
    have e : 16 * 10 ^ 11 * (a + 1) ^ 9 = (2 * (a + 1)) * (8 * 10 ^ 11 * (a + 1) ^ 8) := by ring
    rw [e]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have t2 : (1 + a) * (2 * a + 1) ≤ 2 * (a + 1) ^ 2 := by nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **The cold integrands**: on `[0, x_c]`,
`(1 + x)m(|D²f| + |D²w|) ≤ 5·10¹²(a + 1)⁹` and `m_ν(f/f(0))|D²f| ≤ 8(a + 1)μP`, where
`D²f = x(f' + x((axf' − (μ − E)f)/ν))`, `D²w = x(w' + x(axw' − ν⁻¹Ef + 2a))`. -/
lemma cold_integrands {a ν μ P Cq : ℝ} {E F f f' w' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (hCq : 0 ≤ Cq) (hsmall : 10 ^ 5 * Cq ≤ P ^ 96)
    (hw : ∀ x, 0 ≤ x → HasDerivAt w' (a * x * w' x - 1 / ν * E x * f x + 2 * a) x)
    (hw0 : w' 0 = 0) {x : ℝ} (hx : 0 ≤ x) (hxc : x ≤ stripX P (-(100 * log P))) :
    (1 + x) * gw a x * (|x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| +
        |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))|) ≤
      5 * 10 ^ 12 * (a + 1) ^ 9 ∧
    gw (a / ν) x * (f x / f 0) * |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| ≤
      8 * (a + 1) * μ * P := by
  obtain ⟨c1, c2, c3, hEμ⟩ := cold_fluxes H hCq hsmall hw hw0 hx hxc
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hν1 := H.hν1
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  obtain ⟨hX1, -⟩ := xi_minus_le_one H
  have hx1 : x ≤ 1 := le_trans hxc hX1
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  obtain ⟨-, -, hPμ, -⟩ := H.scale_facts
  have hE0 := (H.hE x hx).1
  have hf0x := (H.henv x hx).1
  have hfx : f x ≤ f 0 := H.hfcold x ⟨hx, hxc⟩
  have hf0 : 0 < f 0 := (H.henv 0 le_rfl).1
  have hfP : f x ≤ P := hfx.trans H.hf0
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have hg1 : gw a x ≤ 1 := gw_le_one' (by linarith) x
  have hgν1 : gw (a / ν) x ≤ 1 := gw_le_one' (by positivity) x
  have hg0 := (gw_pos a x).le
  have hgν0 := (gw_pos (a / ν) x).le
  -- `ν⁻¹Ef ≤ 1` on the cold interval (from `E ≤ μ ≤ …` is too weak; use `E f ≤ μP` and `μP` small
  -- relative to the polynomial bound): we only need `ν⁻¹Ef ≤ 2μP`.
  have hr : 1 / ν * E x * f x ≤ 2 * μ * P := by
    have : E x * f x ≤ μ * P := mul_le_mul hEμ hfP hf0x.le hμ0
    calc 1 / ν * E x * f x = 1 / ν * (E x * f x) := by ring
      _ ≤ 2 * (μ * P) := mul_le_mul hL2 this (by positivity) (by norm_num)
      _ = 2 * μ * P := by ring
  have hr0 : 0 ≤ 1 / ν * E x * f x := by positivity
  -- the fuel dilation
  have eF : x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν)) =
      (x + a * x ^ 3 * (1 / ν)) * f' x + x ^ 2 * (1 / ν) * ((E x - μ) * f x) := by
    field_simp; ring
  have hcoefF : 0 ≤ x + a * x ^ 3 * (1 / ν) ∧ x + a * x ^ 3 * (1 / ν) ≤ 1 + 2 * a := by
    constructor
    · positivity
    · have h3 : x ^ 3 ≤ 1 := by
        have := pow_le_pow_left₀ hx hx1 3; simpa using this
      have : a * x ^ 3 * (1 / ν) ≤ a * 1 * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (by linarith)) hL2 (by positivity) (by positivity)
      linarith
  have hEμf : |x ^ 2 * (1 / ν) * ((E x - μ) * f x)| ≤ 4 * μ * P := by
    have h1 : |E x - μ| ≤ μ := by rw [abs_le]; constructor <;> linarith
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (by positivity : (0:ℝ) < 1 / ν),
      abs_mul, abs_of_pos hf0x]
    calc x ^ 2 * (1 / ν) * (|E x - μ| * f x) ≤ 1 * 2 * (μ * P) := by
          apply mul_le_mul (mul_le_mul hx2 hL2 (by positivity) zero_le_one)
            (mul_le_mul h1 hfP hf0x.le hμ0) (by positivity) (by norm_num)
      _ = 2 * μ * P := by ring
      _ ≤ 4 * μ * P := by nlinarith [mul_nonneg hμ0 hP0.le]
  have hD2f : |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| ≤
      (1 + 2 * a) * |f' x| + 4 * μ * P := by
    rw [eF]
    calc |(x + a * x ^ 3 * (1 / ν)) * f' x + x ^ 2 * (1 / ν) * ((E x - μ) * f x)|
        ≤ |(x + a * x ^ 3 * (1 / ν)) * f' x| + |x ^ 2 * (1 / ν) * ((E x - μ) * f x)| :=
          abs_add_le _ _
      _ ≤ (1 + 2 * a) * |f' x| + 4 * μ * P := by
          rw [abs_mul, abs_of_nonneg hcoefF.1]
          exact add_le_add (mul_le_mul_of_nonneg_right hcoefF.2 (abs_nonneg _)) hEμf
  -- the temperature dilation
  have eW : x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a)) =
      (x + a * x ^ 3) * w' x + x ^ 2 * (2 * a - 1 / ν * E x * f x) := by ring
  have hD2w : gw a x * |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))| ≤
      (1 + a) * (2 * a + 1) + (2 * a + 2 * μ * P) := by
    rw [eW]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx3 : x ^ 3 ≤ 1 := by have := pow_le_pow_left₀ hx hx1 3; simpa using this
    have hcw : 0 ≤ x + a * x ^ 3 ∧ x + a * x ^ 3 ≤ 1 + a := by
      constructor
      · positivity
      · nlinarith
    have h2 : |x ^ 2 * (2 * a - 1 / ν * E x * f x)| ≤ 2 * a + 2 * μ * P := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      have : |2 * a - 1 / ν * E x * f x| ≤ 2 * a + 2 * μ * P := by
        rw [abs_le]; constructor <;> linarith
      calc x ^ 2 * |2 * a - 1 / ν * E x * f x| ≤ 1 * (2 * a + 2 * μ * P) :=
            mul_le_mul hx2 this (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc gw a x * |(x + a * x ^ 3) * w' x + x ^ 2 * (2 * a - 1 / ν * E x * f x)|
        ≤ gw a x * (|(x + a * x ^ 3) * w' x| + |x ^ 2 * (2 * a - 1 / ν * E x * f x)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hg0
      _ = (x + a * x ^ 3) * (gw a x * |w' x|) + gw a x * |x ^ 2 * (2 * a - 1 / ν * E x * f x)| := by
          rw [abs_mul, abs_of_nonneg hcw.1]; ring
      _ ≤ (1 + a) * (2 * a + 1) + 1 * (2 * a + 2 * μ * P) := by
          apply add_le_add (mul_le_mul hcw.2 c3 (by positivity) (by positivity))
          exact mul_le_mul hg1 h2 (abs_nonneg _) zero_le_one
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hF2 : gw a x * |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| ≤
        (1 + 2 * a) * (8 * 10 ^ 11 * a ^ 8) + 4 * μ * P := by
      calc gw a x * |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))|
          ≤ gw a x * ((1 + 2 * a) * |f' x| + 4 * μ * P) := mul_le_mul_of_nonneg_left hD2f hg0
        _ = (1 + 2 * a) * (gw a x * |f' x|) + gw a x * (4 * μ * P) := by ring
        _ ≤ (1 + 2 * a) * (8 * 10 ^ 11 * a ^ 8) + 1 * (4 * μ * P) := by
            apply add_le_add (mul_le_mul_of_nonneg_left c2 (by linarith))
            exact mul_le_mul_of_nonneg_right hg1 (by positivity)
        _ = _ := by ring
    have hsum : gw a x * |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| +
        gw a x * |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))| ≤
        25 * 10 ^ 11 * (a + 1) ^ 9 := by
      have hμP : μ * P ≤ 10 ^ 5 * a ^ 6 := by linarith [mul_comm P μ]
      have hF2' : gw a x * |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| ≤
          (1 + 2 * a) * (8 * 10 ^ 11 * a ^ 8) + 4 * (μ * P) := by linarith
      have hD2w' : gw a x * |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))| ≤
          (1 + a) * (2 * a + 1) + (2 * a + 2 * (μ * P)) := by linarith
      exact cold_sum_arith ha1 hF2' hD2w' hμP
    calc (1 + x) * gw a x * (|x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| +
          |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))|)
        = (1 + x) * (gw a x * |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| +
          gw a x * |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))|) := by ring
      _ ≤ 2 * (25 * 10 ^ 11 * (a + 1) ^ 9) :=
          mul_le_mul (by linarith) hsum (by positivity) (by norm_num)
      _ = 5 * 10 ^ 12 * (a + 1) ^ 9 := by ring
  · have hff : f x / f 0 ≤ 1 := by rw [div_le_one hf0]; exact hfx
    have hff0 : 0 ≤ f x / f 0 := by positivity
    calc gw (a / ν) x * (f x / f 0) *
          |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))|
        ≤ gw (a / ν) x * 1 * ((1 + 2 * a) * |f' x| + 4 * μ * P) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hff hgν0) hD2f (abs_nonneg _) (by positivity)
      _ = (1 + 2 * a) * (gw (a / ν) x * |f' x|) + gw (a / ν) x * (4 * μ * P) := by ring
      _ ≤ (1 + 2 * a) * (4 * μ * P) + 1 * (4 * μ * P) := by
          apply add_le_add (mul_le_mul_of_nonneg_left c1 (by linarith))
          exact mul_le_mul_of_nonneg_right hgν1 (by positivity)
      _ = (8 + 8 * a) * μ * P := by ring
      _ = 8 * (a + 1) * μ * P := by ring

/-! ### The hot half-line -/

/-- `Ef ≤ 35` beyond the hot cut. -/
lemma hot_Ef_le {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {x : ℝ}
    (hx : stripX P (100 * log P) ≤ x) : E x * f x ≤ 35 := by
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  obtain ⟨hp1, -, hpη⟩ := xi_plus_facts H
  have hx0 : 0 ≤ x := by linarith
  have hE := H.hE x hx0
  have hf := (H.henv x hx0).1
  rcases le_or_gt 2 x with hx2 | hx2
  · have h1 := H.hH3iv x hx2
    have h2 : exp (-(P / 50)) / (1 + x) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : exp (-(P / 50)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      linarith
    linarith
  · have hη : 100 * log P ≤ innerC0 + P * (x - 1) := by
      have : P * (stripX P (100 * log P) - 1) ≤ P * (x - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hP0.le
      linarith
    have hlog : 1 ≤ log P := by
      rw [Real.le_log_iff_exp_le hP0]
      have := Real.exp_one_lt_d9
      linarith
    have h20 : 20 ≤ innerC0 + P * (x - 1) := by linarith
    have hf1 := H.hH3iii x h20 hx2.le
    have hexp : exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ 3 / P ^ 2 := by
      have h1 : exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ exp (-((100 * log P - 20) / 50)) :=
        exp_le_exp.mpr (by linarith)
      have h2 : exp (-((100 * log P - 20) / 50)) = exp (2 / 5) * (1 / P ^ 2) := by
        have e1 : -((100 * log P - 20) / 50) = 2 / 5 + -(((2 : ℕ) : ℝ) * log P) := by
          push_cast; ring
        rw [e1, exp_add, exp_neg_nat_mul_log hP0 2]
      have h3 : exp (2 / 5) ≤ 3 := by
        have := Real.exp_one_lt_d9
        have h4 : exp (2 / 5) ≤ exp 1 := exp_le_exp.mpr (by norm_num)
        linarith
      rw [h2] at h1
      calc exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ exp (2 / 5) * (1 / P ^ 2) := h1
        _ ≤ 3 * (1 / P ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 3 / P ^ 2 := by ring
    have hfP : f x ≤ 69 / P ^ 2 := by
      have := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 23)
      have e : 23 * (3 / P ^ 2) = 69 / P ^ 2 := by ring
      linarith
    have hEP : E x ≤ P ^ 2 / 2 := by
      have h1 := hE.2
      have : ν * P ^ 2 / 2 ≤ P ^ 2 / 2 := by nlinarith [H.hν2, sq_nonneg P, H.hν1]
      linarith
    calc E x * f x ≤ P ^ 2 / 2 * (69 / P ^ 2) := mul_le_mul hEP hfP hf.le (by positivity)
      _ = 69 / 2 := by field_simp
      _ ≤ 35 := by norm_num

/-- Arithmetic for the hot integrand: `(1 + 2ax²)(1 + x) ≤ 3a(1 + x)³` etc. -/
lemma hot_poly_arith {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    (1 + 2 * a * x ^ 2) * (1 + x) ≤ 3 * a * (1 + x) ^ 3 ∧
    (1 + a * x ^ 2) * (1 + x) ≤ a * (1 + x) ^ 3 ∧ x ^ 2 ≤ (1 + x) ^ 3 ∧
    x ^ 2 * (1 + x) ≤ (1 + x) ^ 3 ∧ (1 : ℝ) ≤ (1 + x) ^ 3 := by
  have h1x : 1 ≤ 1 + x := by linarith
  have hx2 : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith
  have h2 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ h1x (by norm_num)
  have h3 : (1 : ℝ) ≤ (1 + x) ^ 3 := one_le_pow₀ h1x
  refine ⟨?_, ?_, by linarith, ?_, h3⟩
  · have : 1 + 2 * a * x ^ 2 ≤ 3 * a * (1 + x) ^ 2 := by nlinarith
    calc (1 + 2 * a * x ^ 2) * (1 + x) ≤ 3 * a * (1 + x) ^ 2 * (1 + x) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = 3 * a * (1 + x) ^ 3 := by ring
  · have : 1 + a * x ^ 2 ≤ a * (1 + x) ^ 2 := by nlinarith
    calc (1 + a * x ^ 2) * (1 + x) ≤ a * (1 + x) ^ 2 * (1 + x) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = a * (1 + x) ^ 3 := by ring
  · calc x ^ 2 * (1 + x) ≤ (1 + x) ^ 2 * (1 + x) :=
          mul_le_mul_of_nonneg_right hx2 (by linarith)
      _ = (1 + x) ^ 3 := by ring

set_option maxHeartbeats 1000000 in
/-- **The hot integrands**: beyond `x_h`, with the crude bounds `|xf'|, |xw' + 2| ≤ 30P_*(1 + x)`,
`(1 + x)m(|D²f| + |D²w|) ≤ 3·10⁵(a + 1)⁶(P_* + 1)(1 + x)⁴m` and
`m_ν(f/f(0))|D²f| ≤ 3·10⁵(a + 1)⁶(P_* + 1)(1 + x)⁴m_ν`. -/
lemma hot_integrands {a ν μ P Cq Ps : ℝ} {E F f f' w' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (hPs : 1 ≤ Ps) {x : ℝ}
    (hx : stripX P (100 * log P) ≤ x)
    (hxf : |x * f' x| ≤ 30 * Ps * (1 + x)) (hxw : |x * w' x + 2| ≤ 30 * Ps * (1 + x)) :
    (1 + x) * gw a x * (|x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| +
        |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))|) ≤
      3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ((1 + x) ^ 4 * gw a x) ∧
    gw (a / ν) x * (f x / f 0) * |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| ≤
      3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ((1 + x) ^ 4 * gw (a / ν) x) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  obtain ⟨hp1, -, -⟩ := xi_plus_facts H
  have hx1 : 1 ≤ x := le_trans hp1 hx
  have hx0 : 0 ≤ x := by linarith
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  obtain ⟨-, -, hPμ, -⟩ := H.scale_facts
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [H.hν1]
  have hL0 : 0 < 1 / ν := by positivity
  have hEf := hot_Ef_le H hx
  have hE0 := (H.hE x hx0).1
  have hfx := H.henv x hx0
  have hf0 : 0 < f 0 := (H.henv 0 le_rfl).1
  have hroot : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
    simpa using this
  have hff : f x / f 0 ≤ 1 + x := by
    rw [div_le_iff₀ hf0]
    calc f x ≤ f 0 * (1 + x) ^ (1 / 4 : ℝ) := hfx.2
      _ ≤ f 0 * (1 + x) := mul_le_mul_of_nonneg_left hroot hf0.le
      _ = (1 + x) * f 0 := by ring
  have hμf : μ * f x ≤ 10 ^ 5 * a ^ 6 * (1 + x) := by
    have h1 : f x ≤ P * (1 + x) := by
      calc f x ≤ f 0 * (1 + x) := by
            have := (div_le_iff₀ hf0).mp hff; linarith
        _ ≤ P * (1 + x) := mul_le_mul_of_nonneg_right H.hf0 (by linarith)
    calc μ * f x ≤ μ * (P * (1 + x)) := mul_le_mul_of_nonneg_left h1 hμ0
      _ = (P * μ) * (1 + x) := by ring
      _ ≤ 10 ^ 5 * a ^ 6 * (1 + x) := mul_le_mul_of_nonneg_right hPμ (by linarith)
  obtain ⟨q1, q2, q3, q4, q5⟩ := hot_poly_arith ha1 hx0
  -- the fuel dilation
  have eF : x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν)) =
      (1 + a * x ^ 2 * (1 / ν)) * (x * f' x) + x ^ 2 * (1 / ν) * (E x * f x - μ * f x) := by
    field_simp; ring
  have hD2f : |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| ≤
      (90 * a * Ps + 70 + 2 * 10 ^ 5 * a ^ 6) * (1 + x) ^ 3 := by
    rw [eF]
    have hc : 0 ≤ 1 + a * x ^ 2 * (1 / ν) := by positivity
    have hc2 : 1 + a * x ^ 2 * (1 / ν) ≤ 1 + 2 * a * x ^ 2 := by
      have : a * x ^ 2 * (1 / ν) ≤ a * x ^ 2 * 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
      linarith
    have k1 : |(1 + a * x ^ 2 * (1 / ν)) * (x * f' x)| ≤ 90 * a * Ps * (1 + x) ^ 3 := by
      rw [abs_mul, abs_of_nonneg hc]
      calc (1 + a * x ^ 2 * (1 / ν)) * |x * f' x| ≤ (1 + 2 * a * x ^ 2) * (30 * Ps * (1 + x)) :=
            mul_le_mul hc2 hxf (abs_nonneg _) (by positivity)
        _ = 30 * Ps * ((1 + 2 * a * x ^ 2) * (1 + x)) := by ring
        _ ≤ 30 * Ps * (3 * a * (1 + x) ^ 3) := mul_le_mul_of_nonneg_left q1 (by positivity)
        _ = 90 * a * Ps * (1 + x) ^ 3 := by ring
    have k2 : |x ^ 2 * (1 / ν) * (E x * f x - μ * f x)| ≤ (70 + 2 * 10 ^ 5 * a ^ 6) * (1 + x) ^ 3 := by
      have hEf0 : 0 ≤ E x * f x := mul_nonneg hE0 hfx.1.le
      have hμf0 : 0 ≤ μ * f x := mul_nonneg hμ0 hfx.1.le
      have h1 : |E x * f x - μ * f x| ≤ 35 + 10 ^ 5 * a ^ 6 * (1 + x) := by
        rw [abs_le]; constructor <;> nlinarith
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos hL0]
      calc x ^ 2 * (1 / ν) * |E x * f x - μ * f x| ≤ x ^ 2 * 2 * (35 + 10 ^ 5 * a ^ 6 * (1 + x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 (sq_nonneg x)) h1 (abs_nonneg _) (by positivity)
        _ = 70 * x ^ 2 + 2 * 10 ^ 5 * a ^ 6 * (x ^ 2 * (1 + x)) := by ring
        _ ≤ 70 * (1 + x) ^ 3 + 2 * 10 ^ 5 * a ^ 6 * (1 + x) ^ 3 := by
            apply add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num))
            exact mul_le_mul_of_nonneg_left q4 (by positivity)
        _ = (70 + 2 * 10 ^ 5 * a ^ 6) * (1 + x) ^ 3 := by ring
    calc |(1 + a * x ^ 2 * (1 / ν)) * (x * f' x) + x ^ 2 * (1 / ν) * (E x * f x - μ * f x)|
        ≤ |(1 + a * x ^ 2 * (1 / ν)) * (x * f' x)| + |x ^ 2 * (1 / ν) * (E x * f x - μ * f x)| :=
          abs_add_le _ _
      _ ≤ 90 * a * Ps * (1 + x) ^ 3 + (70 + 2 * 10 ^ 5 * a ^ 6) * (1 + x) ^ 3 := add_le_add k1 k2
      _ = (90 * a * Ps + 70 + 2 * 10 ^ 5 * a ^ 6) * (1 + x) ^ 3 := by ring
  -- the temperature dilation
  have eW : x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a)) =
      (1 + a * x ^ 2) * (x * w' x + 2) - 2 - x ^ 2 * (1 / ν * E x * f x) := by ring
  have hD2w : |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))| ≤
      (30 * a * Ps + 72) * (1 + x) ^ 3 := by
    rw [eW]
    have hr : 0 ≤ 1 / ν * E x * f x := by have := hfx.1; positivity
    have hr2 : 1 / ν * E x * f x ≤ 70 := by
      calc 1 / ν * E x * f x = 1 / ν * (E x * f x) := by ring
        _ ≤ 2 * 35 := mul_le_mul hL2 hEf (mul_nonneg hE0 hfx.1.le) (by norm_num)
        _ = 70 := by norm_num
    have k1 : |(1 + a * x ^ 2) * (x * w' x + 2)| ≤ 30 * a * Ps * (1 + x) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 + a * x ^ 2) * |x * w' x + 2| ≤ (1 + a * x ^ 2) * (30 * Ps * (1 + x)) :=
            mul_le_mul_of_nonneg_left hxw (by positivity)
        _ = 30 * Ps * ((1 + a * x ^ 2) * (1 + x)) := by ring
        _ ≤ 30 * Ps * (a * (1 + x) ^ 3) := mul_le_mul_of_nonneg_left q2 (by positivity)
        _ = 30 * a * Ps * (1 + x) ^ 3 := by ring
    have k2 : |x ^ 2 * (1 / ν * E x * f x)| ≤ 70 * (1 + x) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg hr]
      calc x ^ 2 * (1 / ν * E x * f x) ≤ (1 + x) ^ 3 * 70 :=
            mul_le_mul q3 hr2 hr (by positivity)
        _ = 70 * (1 + x) ^ 3 := by ring
    calc |(1 + a * x ^ 2) * (x * w' x + 2) - 2 - x ^ 2 * (1 / ν * E x * f x)|
        ≤ |(1 + a * x ^ 2) * (x * w' x + 2)| + 2 + |x ^ 2 * (1 / ν * E x * f x)| := by
          have := abs_sub (((1 + a * x ^ 2) * (x * w' x + 2)) - 2) (x ^ 2 * (1 / ν * E x * f x))
          have h2 := abs_sub ((1 + a * x ^ 2) * (x * w' x + 2)) 2
          rw [abs_two] at h2
          linarith
      _ ≤ 30 * a * Ps * (1 + x) ^ 3 + 2 * (1 + x) ^ 3 + 70 * (1 + x) ^ 3 := by
          have : (2 : ℝ) ≤ 2 * (1 + x) ^ 3 := by linarith
          linarith
      _ = (30 * a * Ps + 72) * (1 + x) ^ 3 := by ring
  -- the constants
  have hK : 90 * a * Ps + 70 + 2 * 10 ^ 5 * a ^ 6 + (30 * a * Ps + 72) ≤
      3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) := by
    have hb : 1 ≤ a + 1 := by linarith
    have p1 : a ≤ (a + 1) ^ 6 := by
      have := pow_le_pow_right₀ hb (by norm_num : 1 ≤ 6); simp at this; linarith
    have p6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
    have p0 : (1 : ℝ) ≤ (a + 1) ^ 6 := one_le_pow₀ hb
    have hA : 0 ≤ (a + 1) ^ 6 := by positivity
    have e1 : 120 * a * Ps ≤ 120 * (a + 1) ^ 6 * (Ps + 1) := by
      have : a * Ps ≤ (a + 1) ^ 6 * (Ps + 1) := mul_le_mul p1 (by linarith) (by linarith) hA
      linarith
    have e2 : 142 + 2 * 10 ^ 5 * a ^ 6 ≤ (142 + 2 * 10 ^ 5) * (a + 1) ^ 6 * (Ps + 1) := by
      have : (a + 1) ^ 6 ≤ (a + 1) ^ 6 * (Ps + 1) := le_mul_of_one_le_right hA (by linarith)
      nlinarith
    nlinarith
  have hK0 : 0 ≤ 90 * a * Ps + 70 + 2 * 10 ^ 5 * a ^ 6 := by positivity
  have hg := (gw_pos a x).le
  have hgν := (gw_pos (a / ν) x).le
  refine ⟨?_, ?_⟩
  · calc (1 + x) * gw a x * (|x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))| +
          |x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))|)
        ≤ (1 + x) * gw a x * ((90 * a * Ps + 70 + 2 * 10 ^ 5 * a ^ 6 + (30 * a * Ps + 72)) *
            (1 + x) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ ≤ (1 + x) * gw a x * (3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * (1 + x) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ((1 + x) ^ 4 * gw a x) := by ring
  · have hff0 : 0 ≤ f x / f 0 := div_nonneg hfx.1.le hf0.le
    calc gw (a / ν) x * (f x / f 0) *
          |x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))|
        ≤ gw (a / ν) x * (1 + x) * ((90 * a * Ps + 70 + 2 * 10 ^ 5 * a ^ 6) * (1 + x) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hff hgν) hD2f (abs_nonneg _) (by positivity)
      _ ≤ gw (a / ν) x * (1 + x) * (3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * (1 + x) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 0 ≤ 30 * a * Ps + 72 := by positivity
          linarith
      _ = 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ((1 + x) ^ 4 * gw (a / ν) x) := by ring

/-! ### The logarithmic strip: Cauchy–Schwarz with the weighted `L²` bound -/

set_option maxHeartbeats 1000000 in
/-- **The strip integrals by Cauchy–Schwarz**: on `S = [x_c, x_h] ⊂ (0, ∞)`, if
`∫_S (D₁² + D₂²)m ≤ Q²`, then `∫_S(1 + x)m(|D₁| + |D₂|) ≤ √(∫_S(1 + x)²m)·√2Q` and
`∫_S m_ν(f/f₀)|D₁| ≤ √(∫_S m_ν²(f/f₀)²/m)·Q`. -/
lemma strip_cs {a ν xc xh Q f0 : ℝ} {D1 D2 f : ℝ → ℝ} (hxc : 0 < xc) (hν : 0 < ν)
    (hD1 : AEStronglyMeasurable D1 (volume.restrict (Icc xc xh)))
    (hD2 : AEStronglyMeasurable D2 (volume.restrict (Icc xc xh)))
    (hfc : ContinuousOn f (Icc xc xh)) (hf0 : 0 < f0) (hfpos : ∀ x ∈ Icc xc xh, 0 ≤ f x)
    (hL2 : IntegrableOn (fun x => (D1 x ^ 2 + D2 x ^ 2) * gw a x) (Icc xc xh))
    (hL2b : ∫ x in Icc xc xh, (D1 x ^ 2 + D2 x ^ 2) * gw a x ≤ Q ^ 2) (hQ : 0 ≤ Q) :
    IntegrableOn (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|)) (Icc xc xh) ∧
    ∫ x in Icc xc xh, (1 + x) * gw a x * (|D1 x| + |D2 x|) ≤
      √(∫ x in Icc xc xh, (1 + x) ^ 2 * gw a x) * (√2 * Q) ∧
    IntegrableOn (fun x => gw (a / ν) x * (f x / f0) * |D1 x|) (Icc xc xh) ∧
    ∫ x in Icc xc xh, gw (a / ν) x * (f x / f0) * |D1 x| ≤
      √(∫ x in Icc xc xh, gw (a / ν) x ^ 2 * (f x / f0) ^ 2 / gw a x) * Q := by
  set S := Icc xc xh with hS
  have hSpos : ∀ x ∈ S, 0 < x := fun x hx => lt_of_lt_of_le hxc hx.1
  have hgm : AEStronglyMeasurable (gw a) (volume.restrict S) :=
    (continuous_gw a).aestronglyMeasurable
  have hsgm : AEStronglyMeasurable (fun t => √(gw a t)) (volume.restrict S) :=
    ((continuous_gw a).sqrt).aestronglyMeasurable
  -- the weighted squares
  have hW : ∀ t, gw a t * (|D1 t| + |D2 t|) ^ 2 ≤ 2 * ((D1 t ^ 2 + D2 t ^ 2) * gw a t) := by
    intro t
    have hg := (gw_pos a t).le
    have : (|D1 t| + |D2 t|) ^ 2 ≤ 2 * (D1 t ^ 2 + D2 t ^ 2) := by
      have e1 : |D1 t| ^ 2 = D1 t ^ 2 := sq_abs _
      have e2 : |D2 t| ^ 2 = D2 t ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|D1 t| - |D2 t|)]
    nlinarith
  have hv2int : IntegrableOn (fun t => gw a t * (|D1 t| + |D2 t|) ^ 2) S := by
    refine Integrable.mono' (hL2.const_mul 2) (hgm.mul ((hD1.norm.add hD2.norm).pow 2)) ?_
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a t).le (sq_nonneg _))]
      exact hW t
  have hv2le : ∫ t in S, gw a t * (|D1 t| + |D2 t|) ^ 2 ≤ 2 * Q ^ 2 := by
    calc ∫ t in S, gw a t * (|D1 t| + |D2 t|) ^ 2 ≤ ∫ t in S, 2 * ((D1 t ^ 2 + D2 t ^ 2) * gw a t) :=
          setIntegral_mono hv2int (hL2.const_mul 2) hW
      _ = 2 * ∫ t in S, (D1 t ^ 2 + D2 t ^ 2) * gw a t := integral_const_mul _ _
      _ ≤ 2 * Q ^ 2 := by linarith
  -- (1)
  have hu1 : IntegrableOn (fun t => (|1 + t| * √(gw a t)) ^ 2) S := by
    have hc : ContinuousOn (fun t => (|1 + t| * √(gw a t)) ^ 2) S :=
      (((continuous_const.add continuous_id).abs.mul (continuous_gw a).sqrt).pow 2).continuousOn
    exact hc.integrableOn_compact isCompact_Icc
  have hv1 : Integrable (fun t => (√(gw a t) * (|D1 t| + |D2 t|)) ^ 2) (volume.restrict S) := by
    refine hv2int.congr (Eventually.of_forall fun t => ?_)
    show gw a t * (|D1 t| + |D2 t|) ^ 2 = (√(gw a t) * (|D1 t| + |D2 t|)) ^ 2
    rw [mul_pow, Real.sq_sqrt (gw_pos a t).le]
  have hcs1 := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict S)
    (u := fun t => |1 + t| * √(gw a t)) (v := fun t => √(gw a t) * (|D1 t| + |D2 t|))
    (fun t => by positivity) (fun t => by positivity)
    (((continuous_const.add continuous_id).abs.mul (continuous_gw a).sqrt).aestronglyMeasurable)
    (hsgm.mul (hD1.norm.add hD2.norm)) hu1 hv1
  have hint1 : IntegrableOn (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|)) S := by
    have hm : AEStronglyMeasurable (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|))
        (volume.restrict S) :=
      ((continuous_const.add continuous_id).aestronglyMeasurable.mul hgm).mul
        (hD1.norm.add hD2.norm)
    refine Integrable.mono' ((hu1.add hv1).div_const 2) hm ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 := hSpos t ht
    have hsg := Real.sq_sqrt (gw_pos a t).le
    have hs0 := Real.sqrt_nonneg (gw a t)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (gw_pos a t).le)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))]
    show (1 + t) * gw a t * (|D1 t| + |D2 t|) ≤
      ((|1 + t| * √(gw a t)) ^ 2 + (√(gw a t) * (|D1 t| + |D2 t|)) ^ 2) / 2
    rw [abs_of_pos (by linarith : (0:ℝ) < 1 + t)]
    have hm := Real.mul_self_sqrt (gw_pos a t).le
    have e : (1 + t) * gw a t * (|D1 t| + |D2 t|) =
        ((1 + t) * √(gw a t)) * (√(gw a t) * (|D1 t| + |D2 t|)) := by
      linear_combination (-(1 + t) * (|D1 t| + |D2 t|)) * hm
    rw [e]
    nlinarith [sq_nonneg ((1 + t) * √(gw a t) - √(gw a t) * (|D1 t| + |D2 t|))]
  have hcongr1 : ∫ x in S, (1 + x) * gw a x * (|D1 x| + |D2 x|) =
      ∫ t in S, (|1 + t| * √(gw a t)) * (√(gw a t) * (|D1 t| + |D2 t|)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have ht0 := hSpos t ht
    show (1 + t) * gw a t * (|D1 t| + |D2 t|) = (|1 + t| * √(gw a t)) * (√(gw a t) * (|D1 t| + |D2 t|))
    rw [abs_of_pos (by linarith : (0:ℝ) < 1 + t)]
    have hm := Real.mul_self_sqrt (gw_pos a t).le
    linear_combination (-(1 + t) * (|D1 t| + |D2 t|)) * hm
  have hu1eq : ∫ t in S, (|1 + t| * √(gw a t)) ^ 2 = ∫ t in S, (1 + t) ^ 2 * gw a t := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    show (|1 + t| * √(gw a t)) ^ 2 = (1 + t) ^ 2 * gw a t
    rw [mul_pow, sq_abs, Real.sq_sqrt (gw_pos a t).le]
  have hv1eq : ∫ t in S, (√(gw a t) * (|D1 t| + |D2 t|)) ^ 2 =
      ∫ t in S, gw a t * (|D1 t| + |D2 t|) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    show (√(gw a t) * (|D1 t| + |D2 t|)) ^ 2 = gw a t * (|D1 t| + |D2 t|) ^ 2
    rw [mul_pow, Real.sq_sqrt (gw_pos a t).le]
  have hb1 : ∫ x in S, (1 + x) * gw a x * (|D1 x| + |D2 x|) ≤
      √(∫ x in S, (1 + x) ^ 2 * gw a x) * (√2 * Q) := by
    rw [hcongr1]
    refine hcs1.trans ?_
    rw [hu1eq, hv1eq]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc √(∫ t in S, gw a t * (|D1 t| + |D2 t|) ^ 2) ≤ √(2 * Q ^ 2) := Real.sqrt_le_sqrt hv2le
      _ = √2 * Q := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hQ]
  -- (2)
  have hgν : Continuous (gw (a / ν)) := continuous_gw _
  have hu2c : ContinuousOn (fun t => gw (a / ν) t * |f t / f0| / √(gw a t)) S := by
    refine ContinuousOn.div (hgν.continuousOn.mul ((hfc.div_const f0).abs)) (continuous_gw a).sqrt.continuousOn
      fun t _ => (Real.sqrt_pos.mpr (gw_pos a t)).ne'
  have hu2 : IntegrableOn (fun t => (gw (a / ν) t * |f t / f0| / √(gw a t)) ^ 2) S :=
    (hu2c.pow 2).integrableOn_compact isCompact_Icc
  have hv2' : Integrable (fun t => (√(gw a t) * |D1 t|) ^ 2) (volume.restrict S) := by
    refine Integrable.mono' hL2 (hsgm.mul hD1.norm |>.pow 2) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (gw_pos a t).le, sq_abs]
    have := sq_nonneg (D2 t)
    have hg := (gw_pos a t).le
    nlinarith
  have hcs2 := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict S)
    (u := fun t => gw (a / ν) t * |f t / f0| / √(gw a t)) (v := fun t => √(gw a t) * |D1 t|)
    (fun t => by have := (gw_pos (a / ν) t).le; have := Real.sqrt_nonneg (gw a t); positivity)
    (fun t => by positivity)
    (hu2c.aestronglyMeasurable measurableSet_Icc) (hsgm.mul hD1.norm) hu2 hv2'
  have hint2 : IntegrableOn (fun x => gw (a / ν) x * (f x / f0) * |D1 x|) S := by
    have hm : AEStronglyMeasurable (fun x => gw (a / ν) x * (f x / f0) * |D1 x|)
        (volume.restrict S) :=
      (hgν.aestronglyMeasurable.mul ((hfc.div_const f0).aestronglyMeasurable measurableSet_Icc)).mul
        hD1.norm
    refine Integrable.mono' ((hu2.add hv2').div_const 2) hm ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
    have hft := hfpos t ht
    have hs := Real.sqrt_pos.mpr (gw_pos a t)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := (gw_pos (a / ν) t).le; positivity)]
    show gw (a / ν) t * (f t / f0) * |D1 t| ≤
      ((gw (a / ν) t * |f t / f0| / √(gw a t)) ^ 2 + (√(gw a t) * |D1 t|) ^ 2) / 2
    rw [abs_of_nonneg (div_nonneg hft hf0.le)]
    have e : gw (a / ν) t * (f t / f0) * |D1 t| =
        (gw (a / ν) t * (f t / f0) / √(gw a t)) * (√(gw a t) * |D1 t|) := by
      field_simp
    rw [e]
    nlinarith [sq_nonneg (gw (a / ν) t * (f t / f0) / √(gw a t) - √(gw a t) * |D1 t|)]
  have hcongr2 : ∫ x in S, gw (a / ν) x * (f x / f0) * |D1 x| =
      ∫ t in S, (gw (a / ν) t * |f t / f0| / √(gw a t)) * (√(gw a t) * |D1 t|) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hft := hfpos t ht
    have hs := Real.sqrt_pos.mpr (gw_pos a t)
    show gw (a / ν) t * (f t / f0) * |D1 t| = (gw (a / ν) t * |f t / f0| / √(gw a t)) * (√(gw a t) * |D1 t|)
    rw [abs_of_nonneg (div_nonneg hft hf0.le)]
    field_simp
  have hu2eq : ∫ t in S, (gw (a / ν) t * |f t / f0| / √(gw a t)) ^ 2 =
      ∫ x in S, gw (a / ν) x ^ 2 * (f x / f0) ^ 2 / gw a x := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    show (gw (a / ν) t * |f t / f0| / √(gw a t)) ^ 2 = gw (a / ν) t ^ 2 * (f t / f0) ^ 2 / gw a t
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (gw_pos a t).le]
  have hv2eq : ∫ t in S, (√(gw a t) * |D1 t|) ^ 2 ≤ Q ^ 2 := by
    have h1 : ∫ t in S, (√(gw a t) * |D1 t|) ^ 2 ≤ ∫ t in S, (D1 t ^ 2 + D2 t ^ 2) * gw a t := by
      apply setIntegral_mono hv2' hL2
      intro t
      show (√(gw a t) * |D1 t|) ^ 2 ≤ (D1 t ^ 2 + D2 t ^ 2) * gw a t
      rw [mul_pow, Real.sq_sqrt (gw_pos a t).le, sq_abs]
      have := sq_nonneg (D2 t)
      have hg := (gw_pos a t).le
      nlinarith
    linarith
  have hb2 : ∫ x in S, gw (a / ν) x * (f x / f0) * |D1 x| ≤
      √(∫ x in S, gw (a / ν) x ^ 2 * (f x / f0) ^ 2 / gw a x) * Q := by
    rw [hcongr2]
    refine hcs2.trans ?_
    rw [hu2eq]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc √(∫ t in S, (√(gw a t) * |D1 t|) ^ 2) ≤ √(Q ^ 2) := Real.sqrt_le_sqrt hv2eq
      _ = Q := Real.sqrt_sq hQ
  exact ⟨hint1, hb1, hint2, hb2⟩

/-! ### The strip weights -/

/-- `e³ ≤ 21`. -/
lemma exp_three_le : exp 3 ≤ 21 := by
  have h : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h1 := Real.exp_one_lt_d9
  have h2 : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos 1).le h1.le 3
  linarith [show (2.7182818286 : ℝ) ^ 3 ≤ 21 by norm_num]

/-- **The logarithmic strip** `[x_c, x_h] = [x(-100 log P), x(100 log P)]` under `DirectHyp` and
`101(a + 1)² ≤ P`: `0 < x_c ≤ 1 ≤ x_h ≤ 2`, `x_h − x_c ≤ 200a/P`, and on the strip
`m ≤ 360a²/P`, `m_ν²/m ≤ 2520(10⁵(120a²)²μ)²P`. -/
lemma strip_facts {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (hbig : 101 * (a + 1) ^ 2 ≤ P) :
    0 < stripX P (-(100 * log P)) ∧ stripX P (-(100 * log P)) ≤ 1 ∧
    1 ≤ stripX P (100 * log P) ∧ stripX P (100 * log P) ≤ 2 ∧
    stripX P (100 * log P) - stripX P (-(100 * log P)) ≤ 200 * a / P ∧
    (∀ x ∈ Icc (stripX P (-(100 * log P))) (stripX P (100 * log P)),
      gw a x ≤ 360 * a ^ 2 / P ∧
      gw (a / ν) x ^ 2 / gw a x ≤ 2520 * (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) ^ 2 * P) := by
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have ha0 : 0 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [H.hν1]
  obtain ⟨hxc1, hxca⟩ := xi_minus_le_one H
  obtain ⟨hxh1, hxh2, -⟩ := xi_plus_facts H
  have hxc0 : 0 < stripX P (-(100 * log P)) := lt_of_lt_of_le (by positivity) hxca
  have hc := innerC0_bounds
  have hlogP : log P ≤ a := (Real.log_le_iff_le_exp hP0).2 H.hPa.2
  have hl1 := one_le_log_of_large hPl
  set δ := (100 * log P + innerC0) / P with hδ
  have hxcd : stripX P (-(100 * log P)) = 1 - δ := by unfold stripX; rw [hδ]; ring
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith [hc.1]) hP0.le
  have haδ : a * δ ≤ 1 := by
    rw [hδ, ← mul_div_assoc, div_le_one hP0]
    have : a * (100 * log P + innerC0) ≤ a * (100 * a + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.2]) ha0
    nlinarith
  have hwidth : stripX P (100 * log P) - stripX P (-(100 * log P)) = 200 * log P / P := by
    unfold stripX; field_simp; ring
  have hea : exp (a / 2) ≤ 120 * P := by
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
    have := mul_le_mul_of_nonneg_right H.hm1.1 (exp_pos (a / 2)).le
    rw [e] at this; linarith
  have hema : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by
    rw [le_div_iff₀ hP0]; linarith [H.hm1.2]
  have hng := natural_gauss_le ha1 H.hν1 H.hν2.le hP0 H.hμ.1 H.hm1.2
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  refine ⟨hxc0, hxc1, hxh1, hxh2, ?_, ?_⟩
  · rw [hwidth]
    exact div_le_div_of_nonneg_right (by linarith) hP0.le
  intro x hx
  have hx0 : 0 ≤ 1 - δ := by rw [← hxcd]; exact hxc0.le
  have hxl : 1 - δ ≤ x := by rw [← hxcd]; exact hx.1
  have hx2 : 1 - 2 * δ ≤ x ^ 2 := by nlinarith [sq_nonneg δ]
  constructor
  · unfold gw
    have h1 : -(a * x ^ 2) / 2 ≤ 1 + -(a / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hx2 ha0]
    calc exp (-(a * x ^ 2) / 2) ≤ exp (1 + -(a / 2)) := exp_le_exp.mpr h1
      _ = exp 1 * exp (-(a / 2)) := exp_add _ _
      _ ≤ 3 * (120 * a ^ 2 / P) := by
          apply mul_le_mul _ hema (exp_pos _).le (by norm_num)
          have := Real.exp_one_lt_d9; linarith
      _ = 360 * a ^ 2 / P := by ring
  · have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [H.hν2]
    have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [H.hν1]
    have hexp : gw (a / ν) x ^ 2 / gw a x = exp (-(a / ν) * x ^ 2 + a * x ^ 2 / 2) := by
      unfold gw
      rw [sq, ← exp_add, ← Real.exp_sub]; congr 1; ring
    have hexpo : -(a / ν) * x ^ 2 + a * x ^ 2 / 2 ≤ 3 + (-(a / ν / 2) + -(a / ν / 2)) + a / 2 := by
      have e1 : -(a / ν) * x ^ 2 + a * x ^ 2 / 2 = -(a * (1 / ν - 1 / 2)) * x ^ 2 := by ring
      have e2 : 3 + (-(a / ν / 2) + -(a / ν / 2)) + a / 2 = 3 - a * (1 / ν - 1 / 2) := by ring
      rw [e1, e2]
      have hk : 0 ≤ a * (1 / ν - 1 / 2) := mul_nonneg ha0 (by linarith)
      have h3 : a * (1 / ν - 1 / 2) * (1 - 2 * δ) ≤ a * (1 / ν - 1 / 2) * x ^ 2 :=
        mul_le_mul_of_nonneg_left hx2 hk
      have h4 : a * (1 / ν - 1 / 2) * (2 * δ) ≤ 3 := by
        have : a * (1 / ν - 1 / 2) * (2 * δ) = 2 * (1 / ν - 1 / 2) * (a * δ) := by ring
        rw [this]
        have h5 : 2 * (1 / ν - 1 / 2) ≤ 3 := by linarith
        have h6 : 0 ≤ 2 * (1 / ν - 1 / 2) := by linarith
        calc 2 * (1 / ν - 1 / 2) * (a * δ) ≤ 3 * 1 :=
              mul_le_mul h5 haδ (mul_nonneg ha0 hδ0) (by norm_num)
          _ = 3 := by ring
      nlinarith
    rw [hexp]
    have hg := exp_pos (-(a / ν / 2))
    calc exp (-(a / ν) * x ^ 2 + a * x ^ 2 / 2)
        ≤ exp (3 + (-(a / ν / 2) + -(a / ν / 2)) + a / 2) := exp_le_exp.mpr hexpo
      _ = exp 3 * (exp (-(a / ν / 2)) * exp (-(a / ν / 2))) * exp (a / 2) := by
          rw [exp_add, exp_add, exp_add]
      _ ≤ 21 * ((10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) * (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ)) *
            (120 * P) := by
          apply mul_le_mul (mul_le_mul exp_three_le (mul_le_mul hng hng hg.le (le_trans hg.le hng))
            (by positivity) (by norm_num)) hea (exp_pos _).le (by positivity)
      _ = 2520 * (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) ^ 2 * P := by ring

/-- `0 ≤ f/f(0) ≤ 1 + x` from the envelope `f ≤ f(0)(1 + x)^{1/4}`. -/
lemma f_ratio_le {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x / f 0 ∧ f x / f 0 ≤ 1 + x := by
  have hfx := H.henv x hx
  have hf0 : 0 < f 0 := (H.henv 0 le_rfl).1
  have hroot : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
    simpa using this
  refine ⟨div_nonneg hfx.1.le hf0.le, ?_⟩
  rw [div_le_iff₀ hf0]
  calc f x ≤ f 0 * (1 + x) ^ (1 / 4 : ℝ) := hfx.2
    _ ≤ f 0 * (1 + x) := mul_le_mul_of_nonneg_left hroot hf0.le
    _ = (1 + x) * f 0 := by ring

/-! ### Assembly under the direct hypotheses -/

set_option maxHeartbeats 8000000 in
/-- **Lemma `geompairv4:variation` under the direct hypotheses.** Let `DirectHyp` hold with the
temperature flux `w'` (`(w')' = axw' − ν⁻¹Ef + 2a`, `w'(0) = 0`), `10⁵C_q ≤ P⁹⁶`,
`101(a + 1)² ≤ P`, the crude bounds `|xf'|, |xw' + 2| ≤ 30P_*(1 + x)` and the weighted bound
`‖(D²f, D²w)‖_{L²(m)} ≤ Q`. Then, with `M₄ = ∫_0^∞(1 + x)⁴e^{-x²/2}`,
`∫_0^∞(1 + x)m(|D²f| + |D²w|) ≤ 5·10¹²(a + 1)⁹ + 1300a²Q/P + 10⁸(a + 1)⁸(P_* + 1)M₄/P` and
`∫_0^∞m_ν(f/f(0))|D²f| ≤ 8(a + 1)μP + 6·10¹²a⁵μQ + 10¹⁵(a + 1)¹⁰(P_* + 1)μM₄`,
both integrands being integrable. -/
theorem variation_of_hyp {a ν μ P Cq Ps Q : ℝ} {E F f f' w' D1 D2 : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (hCq : 0 ≤ Cq) (hsmall : 10 ^ 5 * Cq ≤ P ^ 96)
    (hbig : 101 * (a + 1) ^ 2 ≤ P)
    (hw : ∀ x, 0 ≤ x → HasDerivAt w' (a * x * w' x - 1 / ν * E x * f x + 2 * a) x)
    (hw0 : w' 0 = 0) (hPs : 1 ≤ Ps)
    (hcrude : ∀ x, 0 ≤ x → |x * f' x| ≤ 30 * Ps * (1 + x) ∧ |x * w' x + 2| ≤ 30 * Ps * (1 + x))
    (hD1 : ∀ x, 0 ≤ x → D1 x = x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν)))
    (hD2 : ∀ x, 0 ≤ x → D2 x = x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a)))
    (hL2 : IntegrableOn (fun x => (D1 x ^ 2 + D2 x ^ 2) * gw a x) (Ioi 0))
    (hQ0 : 0 ≤ Q) (hQ : √(∫ x in Ioi 0, (D1 x ^ 2 + D2 x ^ 2) * gw a x) ≤ Q) :
    IntegrableOn (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|)) (Ioi 0) ∧
    ∫ x in Ioi 0, (1 + x) * gw a x * (|D1 x| + |D2 x|) ≤
      5 * 10 ^ 12 * (a + 1) ^ 9 + 1300 * a ^ 2 * Q / P +
        10 ^ 8 * (a + 1) ^ 8 * (Ps + 1) * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) / P ∧
    IntegrableOn (fun x => gw (a / ν) x * (f x / f 0) * |D1 x|) (Ioi 0) ∧
    ∫ x in Ioi 0, gw (a / ν) x * (f x / f 0) * |D1 x| ≤
      8 * (a + 1) * μ * P + 6 * 10 ^ 12 * a ^ 5 * μ * Q +
        10 ^ 15 * (a + 1) ^ 10 * (Ps + 1) * μ * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := by
  -- basic facts
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have ha0 : 0 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  have hf0 : 0 < f 0 := (H.henv 0 le_rfl).1
  obtain ⟨hxc0, hxc1, hxh1, hxh2, hwid, hSw⟩ := strip_facts H hbig
  set xc := stripX P (-(100 * log P)) with hxcdef
  set xh := stripX P (100 * log P) with hxhdef
  have hxch : xc ≤ xh := by linarith
  set M4 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM4
  have hM40 : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  set Kμ := 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ with hKμ
  have hKμ0 : 0 ≤ Kμ := by positivity
  have hng : exp (-(a / ν / 2)) ≤ Kμ := natural_gauss_le ha1 H.hν1 H.hν2.le hP0 H.hμ.1 H.hm1.2
  have hema : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by
    rw [le_div_iff₀ hP0]; linarith [H.hm1.2]
  -- continuity
  have hf'c : ContinuousOn f' (Ici 0) := fun x hx =>
    (H.hode x hx).2.continuousAt.continuousWithinAt
  have hw'c : ContinuousOn w' (Ici 0) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hD1f : ContinuousOn
      (fun x => x * (f' x + x * ((a * x * f' x - (μ - E x) * f x) / ν))) (Ici 0) := by
    apply continuousOn_id.mul
    apply hf'c.add
    apply continuousOn_id.mul
    apply ContinuousOn.div_const
    exact ((continuousOn_const.mul continuousOn_id).mul hf'c).sub
      ((continuousOn_const.sub H.hEc).mul H.hfc)
  have hD2f : ContinuousOn
      (fun x => x * (w' x + x * (a * x * w' x - 1 / ν * E x * f x + 2 * a))) (Ici 0) := by
    apply continuousOn_id.mul
    apply hw'c.add
    apply continuousOn_id.mul
    exact (((continuousOn_const.mul continuousOn_id).mul hw'c).sub
      ((continuousOn_const.mul H.hEc).mul H.hfc)).add continuousOn_const
  have hD1c : ContinuousOn D1 (Ici 0) := hD1f.congr fun x hx => hD1 x hx
  have hD2c : ContinuousOn D2 (Ici 0) := hD2f.congr fun x hx => hD2 x hx
  have hg1c : ContinuousOn (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|)) (Ici 0) :=
    ((continuousOn_const.add continuousOn_id).mul (continuous_gw a).continuousOn).mul
      (hD1c.abs.add hD2c.abs)
  have hg2c : ContinuousOn (fun x => gw (a / ν) x * (f x / f 0) * |D1 x|) (Ici 0) :=
    ((continuous_gw _).continuousOn.mul (H.hfc.div_const _)).mul hD1c.abs
  -- the pointwise bounds
  have hcold : ∀ x, 0 ≤ x → x ≤ xc →
      (1 + x) * gw a x * (|D1 x| + |D2 x|) ≤ 5 * 10 ^ 12 * (a + 1) ^ 9 ∧
      gw (a / ν) x * (f x / f 0) * |D1 x| ≤ 8 * (a + 1) * μ * P := by
    intro x hx hxc
    rw [hD1 x hx, hD2 x hx]
    exact cold_integrands H hCq hsmall hw hw0 hx hxc
  have hhot : ∀ x, xh ≤ x →
      (1 + x) * gw a x * (|D1 x| + |D2 x|) ≤
        3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ((1 + x) ^ 4 * gw a x) ∧
      gw (a / ν) x * (f x / f 0) * |D1 x| ≤
        3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ((1 + x) ^ 4 * gw (a / ν) x) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    rw [hD1 x hx0, hD2 x hx0]
    exact hot_integrands H hPs hx (hcrude x hx0).1 (hcrude x hx0).2
  have hKh : 0 ≤ 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) := by positivity
  have hb1 : (1 : ℝ) ≤ a / ν := by rw [le_div_iff₀ hν0]; linarith [H.hν2]
  obtain ⟨hTa, hTa'⟩ := tail_poly_gw_le ha1 hxh1 4
  obtain ⟨hTn, hTn'⟩ := tail_poly_gw_le hb1 hxh1 4
  have hIcc : Icc 0 xh ⊆ Ici (0 : ℝ) := fun x hx => hx.1
  have hIoi : Ioi xh ⊆ Ici (0 : ℝ) := fun x hx => show (0 : ℝ) ≤ x by
    have := mem_Ioi.mp hx; linarith
  have hcover : Ioi (0 : ℝ) ⊆ Icc 0 xh ∪ Ioi xh := by
    intro x hx
    rcases le_or_gt x xh with h | h
    · exact Or.inl ⟨le_of_lt hx, h⟩
    · exact Or.inr h
  -- integrability
  have hint1 : IntegrableOn (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|)) (Ioi 0) := by
    have h1 : IntegrableOn (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|)) (Icc 0 xh) :=
      (hg1c.mono hIcc).integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|)) (Ioi xh) := by
      refine Integrable.mono' (hTa.const_mul (3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1)))
        ((hg1c.mono hIoi).aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have hx' : xh ≤ x := le_of_lt hx
      have hx0 : 0 ≤ x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (gw_pos a x).le)
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))]
      exact (hhot x hx').1
    exact (h1.union h2).mono_set hcover
  have hint2 : IntegrableOn (fun x => gw (a / ν) x * (f x / f 0) * |D1 x|) (Ioi 0) := by
    have h1 : IntegrableOn (fun x => gw (a / ν) x * (f x / f 0) * |D1 x|) (Icc 0 xh) :=
      (hg2c.mono hIcc).integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun x => gw (a / ν) x * (f x / f 0) * |D1 x|) (Ioi xh) := by
      refine Integrable.mono' (hTn.const_mul (3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1)))
        ((hg2c.mono hIoi).aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have hx' : xh ≤ x := le_of_lt hx
      have hx0 : 0 ≤ x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (gw_pos _ x).le
        (f_ratio_le H hx0).1) (abs_nonneg _))]
      exact (hhot x hx').2
    exact (h1.union h2).mono_set hcover
  -- the splitting
  have hsub1 : Ioc 0 xc ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
  have hsub2 : Ioi xc ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans hxc0 hx
  have hsub3 : Ioc xc xh ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans hxc0 hx.1
  have hsub4 : Ioi xh ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hxc0 (le_trans hxch (le_of_lt hx))
  have hsplit : ∀ g : ℝ → ℝ, IntegrableOn g (Ioi 0) →
      ∫ x in Ioi 0, g x = (∫ x in Ioc 0 xc, g x) + (∫ x in Icc xc xh, g x) +
        ∫ x in Ioi xh, g x := by
    intro g hg
    have e1 : Ioi (0 : ℝ) = Ioc 0 xc ∪ Ioi xc := (Ioc_union_Ioi_eq_Ioi hxc0.le).symm
    have e2 : Ioi xc = Ioc xc xh ∪ Ioi xh := (Ioc_union_Ioi_eq_Ioi hxch).symm
    rw [e1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hg.mono_set hsub1)
      (hg.mono_set hsub2), e2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg.mono_set hsub3) (hg.mono_set hsub4), integral_Icc_eq_integral_Ioc]
    ring
  -- the cold integrals
  have hcoldI : ∀ (g : ℝ → ℝ) (C : ℝ), ContinuousOn g (Ici 0) →
      (∀ x, 0 ≤ x → x ≤ xc → g x ≤ C) → 0 ≤ C → ∫ x in Ioc 0 xc, g x ≤ C := by
    intro g C hgc hgC hC
    have hsub : Icc 0 xc ⊆ Ici (0 : ℝ) := fun x hx => hx.1
    have hi : IntegrableOn g (Ioc 0 xc) :=
      ((hgc.mono hsub).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    calc ∫ x in Ioc 0 xc, g x ≤ ∫ _ in Ioc 0 xc, C :=
          setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Ioc
            (fun x hx => hgC x (le_of_lt hx.1) hx.2)
      _ = C * xc := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm, sub_zero]
      _ ≤ C := by nlinarith
  -- the strip
  have hSsub : Icc xc xh ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hxc0 hx.1
  have hSsub' : Icc xc xh ⊆ Ici (0 : ℝ) := fun x hx => le_trans hxc0.le hx.1
  have hL2tot : ∫ x in Ioi 0, (D1 x ^ 2 + D2 x ^ 2) * gw a x ≤ Q ^ 2 := by
    have h0 : 0 ≤ ∫ x in Ioi 0, (D1 x ^ 2 + D2 x ^ 2) * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos a x).le
    calc ∫ x in Ioi 0, (D1 x ^ 2 + D2 x ^ 2) * gw a x =
          (√(∫ x in Ioi 0, (D1 x ^ 2 + D2 x ^ 2) * gw a x)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ Q ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hQ 2
  have hL2S : IntegrableOn (fun x => (D1 x ^ 2 + D2 x ^ 2) * gw a x) (Icc xc xh) :=
    hL2.mono_set hSsub
  have hL2Sb : ∫ x in Icc xc xh, (D1 x ^ 2 + D2 x ^ 2) * gw a x ≤ Q ^ 2 := by
    refine le_trans (setIntegral_mono_set hL2 ?_ (Eventually.of_forall fun x hx => hSsub hx)) hL2tot
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x _ =>
      mul_nonneg (by positivity) (gw_pos a x).le)
  have hD1m : AEStronglyMeasurable D1 (volume.restrict (Icc xc xh)) :=
    (hD1c.mono hSsub').aestronglyMeasurable measurableSet_Icc
  have hD2m : AEStronglyMeasurable D2 (volume.restrict (Icc xc xh)) :=
    (hD2c.mono hSsub').aestronglyMeasurable measurableSet_Icc
  obtain ⟨-, hSb1, -, hSb2⟩ := strip_cs (ν := ν) hxc0 hν0 hD1m hD2m (H.hfc.mono hSsub') hf0
    (fun x hx => (H.henv x (le_trans hxc0.le hx.1)).1.le) hL2S hL2Sb hQ0
  have hS1w : ∫ x in Icc xc xh, (1 + x) ^ 2 * gw a x ≤ (805 * a ^ 2 / P) ^ 2 := by
    have h1 := setIntegral_Icc_le_const (f := fun x => (1 + x) ^ 2 * gw a x)
      (C := 9 * (360 * a ^ 2 / P)) hxch
      (((continuous_const.add continuous_id).pow 2).mul (continuous_gw a)).continuousOn
      (fun x hx => by
        have hx0 : 0 ≤ x := le_trans hxc0.le hx.1
        have hx2 : x ≤ 2 := le_trans hx.2 hxh2
        have h9 : (1 + x) ^ 2 ≤ 9 := by nlinarith
        exact mul_le_mul h9 (hSw x hx).1 (gw_pos a x).le (by norm_num))
    calc ∫ x in Icc xc xh, (1 + x) ^ 2 * gw a x ≤ 9 * (360 * a ^ 2 / P) * (xh - xc) := h1
      _ ≤ 9 * (360 * a ^ 2 / P) * (200 * a / P) :=
          mul_le_mul_of_nonneg_left hwid (by positivity)
      _ = 648000 * a ^ 3 / P ^ 2 := by field_simp; ring
      _ ≤ 648025 * a ^ 4 / P ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
          nlinarith [pow_nonneg ha0 3]
      _ = (805 * a ^ 2 / P) ^ 2 := by ring
  have hS1 : ∫ x in Icc xc xh, (1 + x) * gw a x * (|D1 x| + |D2 x|) ≤ 1300 * a ^ 2 * Q / P := by
    have hsq : √(∫ x in Icc xc xh, (1 + x) ^ 2 * gw a x) ≤ 805 * a ^ 2 / P := by
      calc √(∫ x in Icc xc xh, (1 + x) ^ 2 * gw a x) ≤ √((805 * a ^ 2 / P) ^ 2) :=
            Real.sqrt_le_sqrt hS1w
        _ = 805 * a ^ 2 / P := Real.sqrt_sq (by positivity)
    have hs2 : √2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = √((3 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc ∫ x in Icc xc xh, (1 + x) * gw a x * (|D1 x| + |D2 x|)
        ≤ √(∫ x in Icc xc xh, (1 + x) ^ 2 * gw a x) * (√2 * Q) := hSb1
      _ ≤ (805 * a ^ 2 / P) * (3 / 2 * Q) :=
          mul_le_mul hsq (mul_le_mul_of_nonneg_right hs2 hQ0) (by positivity) (by positivity)
      _ = 2415 / 2 * (a ^ 2 * Q) / P := by field_simp; ring
      _ ≤ 1300 * (a ^ 2 * Q) / P := by
          apply div_le_div_of_nonneg_right _ hP0.le
          have := mul_nonneg (sq_nonneg a) hQ0
          linarith
      _ = 1300 * a ^ 2 * Q / P := by ring
  have hS2w : ∫ x in Icc xc xh, gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x ≤
      (2200 * a * Kμ) ^ 2 := by
    have hcS : ContinuousOn (fun x => gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x) (Icc xc xh) :=
      ContinuousOn.div (((continuous_gw _).pow 2).continuousOn.mul
        (((H.hfc.mono hSsub').div_const _).pow 2)) (continuous_gw a).continuousOn
        fun x _ => (gw_pos a x).ne'
    have h1 := setIntegral_Icc_le_const (f := fun x => gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x)
      (C := 9 * (2520 * Kμ ^ 2 * P)) hxch hcS
      (fun x hx => by
        have hx0 : 0 ≤ x := le_trans hxc0.le hx.1
        have hx2 : x ≤ 2 := le_trans hx.2 hxh2
        obtain ⟨hff0, hff⟩ := f_ratio_le H hx0
        have h9 : (f x / f 0) ^ 2 ≤ 9 := by nlinarith
        have e : gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x =
            (gw (a / ν) x ^ 2 / gw a x) * (f x / f 0) ^ 2 := by ring
        show gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x ≤ 9 * (2520 * Kμ ^ 2 * P)
        rw [e]
        calc (gw (a / ν) x ^ 2 / gw a x) * (f x / f 0) ^ 2 ≤ (2520 * Kμ ^ 2 * P) * 9 :=
              mul_le_mul (hSw x hx).2 h9 (sq_nonneg _) (by positivity)
          _ = 9 * (2520 * Kμ ^ 2 * P) := by ring)
    calc ∫ x in Icc xc xh, gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x
        ≤ 9 * (2520 * Kμ ^ 2 * P) * (xh - xc) := h1
      _ ≤ 9 * (2520 * Kμ ^ 2 * P) * (200 * a / P) :=
          mul_le_mul_of_nonneg_left hwid (by positivity)
      _ = 4536000 * (a * Kμ ^ 2) := by field_simp; ring
      _ ≤ 4840000 * (a ^ 2 * Kμ ^ 2) := by
          have : a * Kμ ^ 2 ≤ a ^ 2 * Kμ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          have h0 : 0 ≤ a * Kμ ^ 2 := by positivity
          linarith
      _ = (2200 * a * Kμ) ^ 2 := by ring
  have hS2 : ∫ x in Icc xc xh, gw (a / ν) x * (f x / f 0) * |D1 x| ≤
      6 * 10 ^ 12 * a ^ 5 * μ * Q := by
    have hsq : √(∫ x in Icc xc xh, gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x) ≤
        2200 * a * Kμ := by
      calc √(∫ x in Icc xc xh, gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x)
          ≤ √((2200 * a * Kμ) ^ 2) := Real.sqrt_le_sqrt hS2w
        _ = 2200 * a * Kμ := Real.sqrt_sq (by positivity)
    calc ∫ x in Icc xc xh, gw (a / ν) x * (f x / f 0) * |D1 x|
        ≤ √(∫ x in Icc xc xh, gw (a / ν) x ^ 2 * (f x / f 0) ^ 2 / gw a x) * Q := hSb2
      _ ≤ (2200 * a * Kμ) * Q := mul_le_mul_of_nonneg_right hsq hQ0
      _ = 3168 * 10 ^ 9 * (a ^ 5 * μ * Q) := by rw [hKμ]; ring
      _ ≤ 6 * 10 ^ 12 * (a ^ 5 * μ * Q) := by
          have : 0 ≤ a ^ 5 * μ * Q := by positivity
          linarith
      _ = 6 * 10 ^ 12 * a ^ 5 * μ * Q := by ring
  -- the hot tails
  have he12 := exp_half_le_two
  have hH1 : ∫ x in Ioi xh, (1 + x) * gw a x * (|D1 x| + |D2 x|) ≤
      10 ^ 8 * (a + 1) ^ 8 * (Ps + 1) * M4 / P := by
    have hea1 : exp (-((a - 1) / 2)) ≤ 240 * a ^ 2 / P := by
      have e : exp (-((a - 1) / 2)) = exp (1 / 2) * exp (-(a / 2)) := by
        rw [← exp_add]; congr 1; ring
      rw [e]
      calc exp (1 / 2) * exp (-(a / 2)) ≤ 2 * (120 * a ^ 2 / P) :=
            mul_le_mul he12 hema (exp_pos _).le (by norm_num)
        _ = 240 * a ^ 2 / P := by ring
    calc ∫ x in Ioi xh, (1 + x) * gw a x * (|D1 x| + |D2 x|)
        ≤ ∫ x in Ioi xh, 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ((1 + x) ^ 4 * gw a x) :=
          setIntegral_mono_on (hint1.mono_set hsub4) (hTa.const_mul _) measurableSet_Ioi
            fun x hx => (hhot x (le_of_lt hx)).1
      _ = 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ∫ x in Ioi xh, (1 + x) ^ 4 * gw a x :=
          integral_const_mul _ _
      _ ≤ 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * (exp (-((a - 1) / 2)) * M4) :=
          mul_le_mul_of_nonneg_left hTa' hKh
      _ ≤ 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * (240 * a ^ 2 / P * M4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hea1 hM40) hKh
      _ = 72 * 10 ^ 6 * (a ^ 2 * ((a + 1) ^ 6 * ((Ps + 1) * M4))) / P := by field_simp; ring
      _ ≤ 10 ^ 8 * ((a + 1) ^ 2 * ((a + 1) ^ 6 * ((Ps + 1) * M4))) / P := by
          apply div_le_div_of_nonneg_right _ hP0.le
          have hX : 0 ≤ (a + 1) ^ 6 * ((Ps + 1) * M4) := by positivity
          have h2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha0 (by linarith) 2
          have h3 := mul_le_mul_of_nonneg_right h2 hX
          have h4 : 0 ≤ (a + 1) ^ 2 * ((a + 1) ^ 6 * ((Ps + 1) * M4)) := by positivity
          linarith
      _ = 10 ^ 8 * (a + 1) ^ 8 * (Ps + 1) * M4 / P := by ring
  have hH2 : ∫ x in Ioi xh, gw (a / ν) x * (f x / f 0) * |D1 x| ≤
      10 ^ 15 * (a + 1) ^ 10 * (Ps + 1) * μ * M4 := by
    have hean : exp (-((a / ν - 1) / 2)) ≤ 2 * Kμ := by
      have e : exp (-((a / ν - 1) / 2)) = exp (1 / 2) * exp (-(a / ν / 2)) := by
        rw [← exp_add]; congr 1; ring
      rw [e]
      exact mul_le_mul he12 hng (exp_pos _).le (by norm_num)
    calc ∫ x in Ioi xh, gw (a / ν) x * (f x / f 0) * |D1 x|
        ≤ ∫ x in Ioi xh, 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ((1 + x) ^ 4 * gw (a / ν) x) :=
          setIntegral_mono_on (hint2.mono_set hsub4) (hTn.const_mul _) measurableSet_Ioi
            fun x hx => (hhot x (le_of_lt hx)).2
      _ = 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * ∫ x in Ioi xh, (1 + x) ^ 4 * gw (a / ν) x :=
          integral_const_mul _ _
      _ ≤ 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * (exp (-((a / ν - 1) / 2)) * M4) :=
          mul_le_mul_of_nonneg_left hTn' hKh
      _ ≤ 3 * 10 ^ 5 * (a + 1) ^ 6 * (Ps + 1) * (2 * Kμ * M4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hean hM40) hKh
      _ = 864 * 10 ^ 12 * (a ^ 4 * ((a + 1) ^ 6 * ((Ps + 1) * μ * M4))) := by rw [hKμ]; ring
      _ ≤ 10 ^ 15 * ((a + 1) ^ 4 * ((a + 1) ^ 6 * ((Ps + 1) * μ * M4))) := by
          have hX : 0 ≤ (a + 1) ^ 6 * ((Ps + 1) * μ * M4) := by positivity
          have h2 : a ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ ha0 (by linarith) 4
          have h3 := mul_le_mul_of_nonneg_right h2 hX
          have h4 : 0 ≤ (a + 1) ^ 4 * ((a + 1) ^ 6 * ((Ps + 1) * μ * M4)) := by positivity
          linarith
      _ = 10 ^ 15 * (a + 1) ^ 10 * (Ps + 1) * μ * M4 := by ring
  -- assembly
  refine ⟨hint1, ?_, hint2, ?_⟩
  · have hs := hsplit _ hint1
    have hc := hcoldI (fun x => (1 + x) * gw a x * (|D1 x| + |D2 x|)) (5 * 10 ^ 12 * (a + 1) ^ 9)
      hg1c (fun x hx hxc => (hcold x hx hxc).1) (by positivity)
    beta_reduce at hs hc
    rw [hs]
    linarith
  · have hs := hsplit _ hint2
    have hc := hcoldI (fun x => gw (a / ν) x * (f x / f 0) * |D1 x|) (8 * (a + 1) * μ * P)
      hg2c (fun x hx hxc => (hcold x hx hxc).2) (by positivity)
    beta_reduce at hs hc
    rw [hs]
    linarith

/-! ### The constructed family -/

/-- The largeness conditions on `a` used for the family. -/
lemma variation_large (Cq : ℝ) :
    ∀ᶠ a : ℝ in atTop, 400 ≤ a ∧ 101 * (a + 1) ^ 2 ≤ exp (a / 3) ∧
      10 ^ 5 * Cq ≤ exp (a / 3) := by
  have h1 := eventually_poly_le_exp 101 (1 / 3) 2 (by norm_num)
  have h2 := eventually_poly_le_exp (10 ^ 5 * Cq) (1 / 3) 0 (by norm_num)
  filter_upwards [eventually_ge_atTop (400 : ℝ), h1, h2] with a ha a1 a2
  refine ⟨ha, ?_, ?_⟩
  · rw [show a / 3 = 1 / 3 * a by ring]; exact a1
  · rw [show a / 3 = 1 / 3 * a by ring]; simpa using a2

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **Lemma `geompairv4:variation` for the constructed family.** With `D = x∂ₓ`,
`D²f = x(xf')'`, `D²w = x(xw' + 2)'`, `m = e^{-ax²/2}`, `m_ν = e^{-ax²/(2ν)}`: there are an
absolute constant `C` and `β₁` such that for all `β ≥ β₁` and `ν ∈ [1/2, 1)`, at the matching
zero, both integrands below are integrable on `(0, ∞)` and
`∫_0^∞(1 + x)m(|D²f| + |D²w|) ≤ C(a + 1)¹⁰` (`geompairv4:commonvariation`),
`∫_0^∞m_ν(f/f(0))|D²f| ≤ C(a + 1)¹²μP_*(a)` (`geompairv4:naturalvariation`),
the integrals including the entire polynomial fuel tail. -/
theorem variation_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      IntegrableOn (fun x => (1 + x) * gw (famA K K' ν β) x *
        (|x * deriv (fun t => t * asmF' K K' β ν (mZero K K' β ν) t) x| +
          |x * deriv (fun t => t * asmW' K K' β ν (mZero K K' β ν) t + 2) x|)) (Ioi 0) ∧
      ∫ x in Ioi 0, (1 + x) * gw (famA K K' ν β) x *
        (|x * deriv (fun t => t * asmF' K K' β ν (mZero K K' β ν) t) x| +
          |x * deriv (fun t => t * asmW' K K' β ν (mZero K K' β ν) t + 2) x|) ≤
        C * (famA K K' ν β + 1) ^ 10 ∧
      IntegrableOn (fun x => gw (famA K K' ν β / ν) x *
        (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) *
        |x * deriv (fun t => t * asmF' K K' β ν (mZero K K' β ν) t) x|) (Ioi 0) ∧
      ∫ x in Ioi 0, gw (famA K K' ν β / ν) x *
        (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) *
        |x * deriv (fun t => t * asmF' K K' β ν (mZero K K' β ν) t) x| ≤
        C * (famA K K' ν β + 1) ^ 12 * famMu K K' ν β * Pstar (famA K K' ν β) := by
  obtain ⟨Cq, hCq, β₀, hD⟩ := directHyp_family hF
  obtain ⟨CD, hCD, βD, hDF⟩ := DFa_family hF
  obtain ⟨CF, -, βF, hFa⟩ := Fa_family hF
  obtain ⟨βN, hN⟩ := mZero_neumann hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨β₄, hsharp⟩ := fixedCut_sharp hF
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1 (variation_large Cq)
  set M4 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM4
  have hM40 : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  refine ⟨10 ^ 13 + 10 ^ 13 * CD + 10 ^ 16 * M4, by positivity,
    max (max (max β₀ βD) (max βF βN)) (max (max βZ βA) (max β₄ (exp a₀))),
    fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ0, hβD⟩, hβF, hβN⟩, ⟨hβZ, hβA⟩, hβ4, hβe⟩ := hβ
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨P, H⟩ := hD β hβ0 ν hν1 hν2
  obtain ⟨hL2, hQ⟩ := hDF β hβD ν hν
  obtain ⟨hFpt, -, -⟩ := hFa β hβF ν hν
  obtain ⟨-, hw0⟩ := hN β hβN ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have Fc := hA β hβA ν hν _ hy hy0
  obtain ⟨-, -, -, -, -, -, -, hlog, -⟩ := hsharp β hβ4 ν hν
  have hfamA : famA K K' ν β = (mZero K K' β ν).2.2.2.1 := rfl
  have hfamMu : famMu K K' ν β = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 := rfl
  rw [hfamA, hfamMu]
  rw [hfamMu] at H
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set Ps := Pstar a with hPsdef
  have hβpos : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have ha₀a : a₀ ≤ a :=
    le_trans ((Real.le_log_iff_exp_le hβpos).2 hβe) hlog
  obtain ⟨ha400, hbig', hCq'⟩ := ha₀ a ha₀a
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith
  have hP3 := H.hPa.1
  have hPl := P_large H.ha hP3
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hbig : 101 * (a + 1) ^ 2 ≤ P := le_trans hbig' hP3
  have hsmall : 10 ^ 5 * Cq ≤ P ^ 96 :=
    le_trans (le_trans hCq' hP3) (le_self_pow₀ hP1 (by norm_num))
  -- the scale `P_*`
  obtain ⟨hPsl, hPsu⟩ := Pstar_bounds ha1
  have hsa : √a ≤ a := by
    calc √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = a := Real.sqrt_sq ha0
  have hs1 : 1 ≤ √a := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
  have hea : exp (a / 2) ≤ 120 * P := by
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
    have := mul_le_mul_of_nonneg_right H.hm1.1 (exp_pos (a / 2)).le
    rw [e] at this; linarith
  have hPs1 : 1 ≤ Ps := by
    have : 1 ≤ √a * exp (a / 2) := by
      have := one_le_exp (by positivity : (0 : ℝ) ≤ a / 2)
      nlinarith
    linarith
  have hPsP : Ps ≤ 480 * a * P := by
    calc Ps ≤ 4 * √a * exp (a / 2) := hPsu
      _ ≤ 4 * a * (120 * P) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsa (by norm_num)) hea (exp_pos _).le
            (by positivity)
      _ = 480 * a * P := by ring
  obtain ⟨hPd, -, -, -⟩ := H.scale_facts
  -- the equations
  have hEx : ∀ x, 0 ≤ x → profE K K' β ν y x = exp (asmW K K' β ν y x) := by
    intro x hx; unfold profE; rw [max_eq_left hx]
  have hw : ∀ x, 0 ≤ x → HasDerivAt (asmW' K K' β ν y)
      (a * x * asmW' K K' β ν y x - 1 / ν * profE K K' β ν y x * asmF K K' β ν y x + 2 * a) x := by
    intro x hx
    rw [hEx x hx]
    exact (Fc.ode x hx).2.2.2
  have hD1 : ∀ x, 0 ≤ x → x * deriv (fun t => t * asmF' K K' β ν y t) x =
      x * (asmF' K K' β ν y x + x * ((a * x * asmF' K K' β ν y x -
        (μ - profE K K' β ν y x) * asmF K K' β ν y x) / ν)) := by
    intro x hx
    rw [((hasDerivAt_id' x).fun_mul (Fc.ode x hx).2.1).deriv, hEx x hx]; ring
  have hD2 : ∀ x, 0 ≤ x → x * deriv (fun t => t * asmW' K K' β ν y t + 2) x =
      x * (asmW' K K' β ν y x + x * (a * x * asmW' K K' β ν y x -
        1 / ν * profE K K' β ν y x * asmF K K' β ν y x + 2 * a)) := by
    intro x hx
    rw [(((hasDerivAt_id' x).fun_mul (Fc.ode x hx).2.2.2).add_const 2).deriv, hEx x hx]; ring
  have hQ0 : 0 ≤ CD * a ^ 7 * Ps := by
    have : 0 ≤ Ps := by linarith
    positivity
  obtain ⟨i1, b1, i2, b2⟩ := variation_of_hyp (w' := asmW' K K' β ν y)
    (D1 := fun x => x * deriv (fun t => t * asmF' K K' β ν y t) x)
    (D2 := fun x => x * deriv (fun t => t * asmW' K K' β ν y t + 2) x)
    H hCq.le hsmall hbig hw hw0 hPs1 (fun x hx => hFpt x hx) hD1 hD2 hL2 hQ0 hQ
  refine ⟨i1, ?_, i2, ?_⟩
  · refine b1.trans ?_
    -- `5·10¹²(a+1)⁹ + 1300a²Q/P + 10⁸(a+1)⁸(P_*+1)M₄/P ≤ C(a+1)¹⁰`
    have hb : 1 ≤ a + 1 := by linarith
    have p9 : (a + 1) ^ 9 ≤ (a + 1) ^ 10 := pow_le_pow_right₀ hb (by norm_num)
    have p10 : a ^ 10 ≤ (a + 1) ^ 10 := pow_le_pow_left₀ ha0 (by linarith) 10
    have hA10 : 0 ≤ (a + 1) ^ 10 := by positivity
    have t2 : 1300 * a ^ 2 * (CD * a ^ 7 * Ps) / P ≤ 624000 * CD * (a + 1) ^ 10 := by
      rw [div_le_iff₀ hP0]
      have h1 : 1300 * a ^ 2 * (CD * a ^ 7 * Ps) ≤ 1300 * a ^ 2 * (CD * a ^ 7 * (480 * a * P)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hPsP (by positivity)
      have h2 : 1300 * a ^ 2 * (CD * a ^ 7 * (480 * a * P)) = 624000 * CD * a ^ 10 * P := by ring
      have h3 : 624000 * CD * a ^ 10 * P ≤ 624000 * CD * (a + 1) ^ 10 * P := by
        apply mul_le_mul_of_nonneg_right _ hP0.le
        exact mul_le_mul_of_nonneg_left p10 (by positivity)
      linarith
    have t3 : 10 ^ 8 * (a + 1) ^ 8 * (Ps + 1) * M4 / P ≤ 481 * 10 ^ 8 * M4 * (a + 1) ^ 10 := by
      rw [div_le_iff₀ hP0]
      have hPs2 : Ps + 1 ≤ 481 * a * P := by nlinarith
      have h1 : 10 ^ 8 * (a + 1) ^ 8 * (Ps + 1) * M4 ≤ 10 ^ 8 * (a + 1) ^ 8 * (481 * a * P) * M4 := by
        apply mul_le_mul_of_nonneg_right _ hM40
        exact mul_le_mul_of_nonneg_left hPs2 (by positivity)
      have h2 : a * (a + 1) ^ 8 ≤ (a + 1) ^ 10 := by
        have : a ≤ (a + 1) ^ 2 := by nlinarith
        calc a * (a + 1) ^ 8 ≤ (a + 1) ^ 2 * (a + 1) ^ 8 :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = (a + 1) ^ 10 := by ring
      have h3 : 10 ^ 8 * (a + 1) ^ 8 * (481 * a * P) * M4 =
          481 * 10 ^ 8 * M4 * P * (a * (a + 1) ^ 8) := by ring
      have h4 : 481 * 10 ^ 8 * M4 * P * (a * (a + 1) ^ 8) ≤ 481 * 10 ^ 8 * M4 * P * (a + 1) ^ 10 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 481 * 10 ^ 8 * M4 * P * (a + 1) ^ 10 = 481 * 10 ^ 8 * M4 * (a + 1) ^ 10 * P := by
        ring
      linarith
    have t1 : 5 * 10 ^ 12 * (a + 1) ^ 9 ≤ 5 * 10 ^ 12 * (a + 1) ^ 10 :=
      mul_le_mul_of_nonneg_left p9 (by norm_num)
    have hfin : 5 * 10 ^ 12 * (a + 1) ^ 10 + 624000 * CD * (a + 1) ^ 10 +
        481 * 10 ^ 8 * M4 * (a + 1) ^ 10 ≤ (10 ^ 13 + 10 ^ 13 * CD + 10 ^ 16 * M4) * (a + 1) ^ 10 := by
      have e : (10 ^ 13 + 10 ^ 13 * CD + 10 ^ 16 * M4) * (a + 1) ^ 10 =
          10 ^ 13 * (a + 1) ^ 10 + 10 ^ 13 * CD * (a + 1) ^ 10 + 10 ^ 16 * M4 * (a + 1) ^ 10 := by
        ring
      rw [e]
      have q1 : 0 ≤ CD * (a + 1) ^ 10 := by positivity
      have q2 : 0 ≤ M4 * (a + 1) ^ 10 := by positivity
      nlinarith
    linarith
  · refine b2.trans ?_
    -- `8(a+1)μP + 6·10¹²a⁵μQ + 10¹⁵(a+1)¹⁰(P_*+1)μM₄ ≤ C(a+1)¹²μP_*`
    have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
    have hb : 1 ≤ a + 1 := by linarith
    have hPs0 : 0 ≤ Ps := by linarith
    have hX : 0 ≤ μ * Ps := mul_nonneg hμ0 hPs0
    have p12 : ∀ k : ℕ, k ≤ 12 → (a + 1) ^ k ≤ (a + 1) ^ 12 := fun k hk =>
      pow_le_pow_right₀ hb hk
    have t1 : 8 * (a + 1) * μ * P ≤ 960 * (a + 1) ^ 12 * (μ * Ps) := by
      have h1 : 8 * (a + 1) * μ * P ≤ 8 * (a + 1) * μ * (120 * a ^ 2 * Ps) :=
        mul_le_mul_of_nonneg_left hPd (by positivity)
      have h2 : (a + 1) * a ^ 2 ≤ (a + 1) ^ 12 := by
        have : (a + 1) * a ^ 2 ≤ (a + 1) ^ 3 := by nlinarith
        exact this.trans (p12 3 (by norm_num))
      have h3 : 8 * (a + 1) * μ * (120 * a ^ 2 * Ps) = 960 * ((a + 1) * a ^ 2) * (μ * Ps) := by
        ring
      have h4 : 960 * ((a + 1) * a ^ 2) * (μ * Ps) ≤ 960 * (a + 1) ^ 12 * (μ * Ps) := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith
    have t2 : 6 * 10 ^ 12 * a ^ 5 * μ * (CD * a ^ 7 * Ps) ≤
        6 * 10 ^ 12 * CD * (a + 1) ^ 12 * (μ * Ps) := by
      have h1 : 6 * 10 ^ 12 * a ^ 5 * μ * (CD * a ^ 7 * Ps) = 6 * 10 ^ 12 * CD * a ^ 12 * (μ * Ps) := by
        ring
      rw [h1]
      apply mul_le_mul_of_nonneg_right _ hX
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 (by linarith) 12) (by positivity)
    have t3 : 10 ^ 15 * (a + 1) ^ 10 * (Ps + 1) * μ * M4 ≤
        2 * 10 ^ 15 * M4 * (a + 1) ^ 12 * (μ * Ps) := by
      have h1 : 10 ^ 15 * (a + 1) ^ 10 * (Ps + 1) * μ * M4 ≤
          10 ^ 15 * (a + 1) ^ 10 * (2 * Ps) * μ * M4 := by
        apply mul_le_mul_of_nonneg_right _ hM40
        apply mul_le_mul_of_nonneg_right _ hμ0
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 10 ^ 15 * (a + 1) ^ 10 * (2 * Ps) * μ * M4 =
          2 * 10 ^ 15 * M4 * (a + 1) ^ 10 * (μ * Ps) := by ring
      have h3 : 2 * 10 ^ 15 * M4 * (a + 1) ^ 10 * (μ * Ps) ≤
          2 * 10 ^ 15 * M4 * (a + 1) ^ 12 * (μ * Ps) := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact mul_le_mul_of_nonneg_left (p12 10 (by norm_num)) (by positivity)
      linarith
    have hfin : 960 * (a + 1) ^ 12 * (μ * Ps) + 6 * 10 ^ 12 * CD * (a + 1) ^ 12 * (μ * Ps) +
        2 * 10 ^ 15 * M4 * (a + 1) ^ 12 * (μ * Ps) ≤
        (10 ^ 13 + 10 ^ 13 * CD + 10 ^ 16 * M4) * (a + 1) ^ 12 * μ * Ps := by
      have e : (10 ^ 13 + 10 ^ 13 * CD + 10 ^ 16 * M4) * (a + 1) ^ 12 * μ * Ps =
          10 ^ 13 * ((a + 1) ^ 12 * (μ * Ps)) + 10 ^ 13 * CD * ((a + 1) ^ 12 * (μ * Ps)) +
            10 ^ 16 * M4 * ((a + 1) ^ 12 * (μ * Ps)) := by ring
      rw [e]
      have q0 : 0 ≤ (a + 1) ^ 12 * (μ * Ps) := by positivity
      have q1 : 0 ≤ CD * ((a + 1) ^ 12 * (μ * Ps)) := by positivity
      have q2 : 0 ≤ M4 * ((a + 1) ^ 12 * (μ * Ps)) := by positivity
      nlinarith
    linarith

end ThermoBlowup
