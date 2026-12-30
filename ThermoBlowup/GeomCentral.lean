import ThermoBlowup.WeakGauge

/-!
# Geometric pairings, prepared geometric sources and the static pin: `geompairv4:variation`,
`geompairv4:theorem`, `geomprepv4:theorem`, `centralpinv4:theorem`

* Lemma `geompairv4:variation`: the exact second-dilation identities `fuel_second_dilation`,
  `temp_second_dilation` (equations `geompairv4:secondfuel`, `geompairv4:secondtemperature`),
  the Neumann flux `gauss_flux` (`m_df'(x) = f'(0) + ∫_0^x m_d(f'' - (a/d)tf')`), and the hot
  pointwise bound `hot_second_dilation`.
* Theorem `geompairv4:theorem`: `geom_DG_bound`, `Fa_dot_identity`, `Fa_dot_bound`.
* Theorem `geomprepv4:theorem`: the Mills estimate `mills_ratio`
  (`∫_x^∞e^{-ct²} ≤ e^{-cx²}/(2cx)`), the backward flux `backward_flux`, the region assembly
  `three_region_norm`.
* Theorem `centralpinv4:theorem`: `sum_cancel` (adding the divided fuel equation to the thermal
  equation cancels the reaction), `green_solvability`
  (`[θu' - θ'u]_α^β = ∫θs` for `u'' - pu = s`, `θ'' - pθ = 0`), `reduction_of_order`
  (`W = h∫_0^η(hW' - h'W)/h²` for `W(0) = 0`), `dstar_bound`.
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Lemma `geompairv4:variation` -/

/-- **Lemma `geompairv4:variation`, equation `geompairv4:secondfuel`.** If
`νf'' - axf' = (E - μ)f` at `x` (`ν ≠ 0`), then
`D²f = xf' + x²f'' = (x + ax³/ν)f' + ν⁻¹x²(E - μ)f`. -/
theorem fuel_second_dilation {ν a x f f' f'' E μ : ℝ} (hν : ν ≠ 0)
    (hode : ν * f'' - a * x * f' = (E - μ) * f) :
    x * f' + x ^ 2 * f'' = (x + a * x ^ 3 / ν) * f' + ν⁻¹ * x ^ 2 * (E - μ) * f := by
  have h : f'' = (a * x * f' + (E - μ) * f) / ν := by
    field_simp; linarith
  rw [h]
  field_simp
  ring

/-- **Lemma `geompairv4:variation`, equation `geompairv4:secondtemperature`.** If
`w'' - axw' = 2a - r`, then `D²w = (x + ax³)w' + 2ax² - x²r`. -/
theorem temp_second_dilation {a x w' w'' r : ℝ} (hode : w'' - a * x * w' = 2 * a - r) :
    x * w' + x ^ 2 * w'' = (x + a * x ^ 3) * w' + 2 * a * x ^ 2 - x ^ 2 * r := by
  have h : w'' = a * x * w' + 2 * a - r := by linarith
  rw [h]; ring

/-- **Lemma `geompairv4:variation`, the Neumann flux.** For `C²` functions,
`m_b(x)f'(x) = f'(0) + ∫_0^x m_b(f'' - btf')`, `m_b = e^{-bt²/2}`; with `b = a/ν` and
`νf'' - atf' = (E - μ)f` this is `νm_νf' = ∫_0^xm_ν(E - μ)f` for `f'(0) = 0`. -/
theorem gauss_flux {b x : ℝ} {f' f'' : ℝ → ℝ} (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hc : Continuous f'') :
    gw b x * f' x = f' 0 + ∫ t in (0 : ℝ)..x, gw b t * (f'' t - b * t * f' t) := by
  have cf' : Continuous f' := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have hd : ∀ t, HasDerivAt (fun t => gw b t * f' t) (gw b t * (f'' t - b * t * f' t)) t := by
    intro t
    exact ((hasDerivAt_gw b t).mul (hf' t)).congr_deriv (by ring)
  have hcont : Continuous fun t => gw b t * (f'' t - b * t * f' t) := by
    have := continuous_gw b
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _), gw_zero]
  ring

/-- **Lemma `geompairv4:variation`, the hot half-line.** If `x ≥ 1`, `|f'| ≤ C(P+1)f/x`,
`0 ≤ E ≤ CP²/x²`, `μ ≥ 0`, `0 ≤ f ≤ F` and
`D²f = (x + ax³/ν)f' + ν⁻¹x²(E - μ)f`, then
`|D²f| ≤ (C(1 + ax²/ν)(P+1) + (CP² + μx²)/ν)F`. -/
theorem hot_second_dilation {ν a x f f' E μ C P F D2f : ℝ} (hν : 0 < ν) (ha : 0 ≤ a)
    (hx : 1 ≤ x) (hC : 0 ≤ C) (hP : 0 ≤ P) (hμ : 0 ≤ μ) (hf0 : 0 ≤ f) (hfF : f ≤ F)
    (hE0 : 0 ≤ E) (hE : E ≤ C * P ^ 2 / x ^ 2) (hf' : |f'| ≤ C * (P + 1) * f / x)
    (hD : D2f = (x + a * x ^ 3 / ν) * f' + ν⁻¹ * x ^ 2 * (E - μ) * f) :
    |D2f| ≤ (C * (1 + a * x ^ 2 / ν) * (P + 1) + (C * P ^ 2 + μ * x ^ 2) / ν) * F := by
  have hx0 : 0 < x := by linarith
  have hcoef : 0 ≤ x + a * x ^ 3 / ν := by positivity
  have t1 : |(x + a * x ^ 3 / ν) * f'| ≤ C * (1 + a * x ^ 2 / ν) * (P + 1) * f := by
    rw [abs_mul, abs_of_nonneg hcoef]
    calc (x + a * x ^ 3 / ν) * |f'| ≤ (x + a * x ^ 3 / ν) * (C * (P + 1) * f / x) :=
          mul_le_mul_of_nonneg_left hf' hcoef
      _ = C * (1 + a * x ^ 2 / ν) * (P + 1) * f := by field_simp
  have t2 : |ν⁻¹ * x ^ 2 * (E - μ) * f| ≤ (C * P ^ 2 + μ * x ^ 2) / ν * f := by
    have hEμ : |E - μ| ≤ E + μ := by
      rw [abs_le]; constructor <;> linarith
    have hx2E : x ^ 2 * E ≤ C * P ^ 2 := by
      have := mul_le_mul_of_nonneg_left hE (sq_nonneg x)
      rwa [mul_div_cancel₀ _ (by positivity : x ^ 2 ≠ 0)] at this
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hf0, abs_of_pos (inv_pos.mpr hν),
      abs_of_nonneg (sq_nonneg x)]
    calc ν⁻¹ * x ^ 2 * |E - μ| * f ≤ ν⁻¹ * x ^ 2 * (E + μ) * f := by
          apply mul_le_mul_of_nonneg_right _ hf0
          exact mul_le_mul_of_nonneg_left hEμ (by positivity)
      _ = (x ^ 2 * E + μ * x ^ 2) / ν * f := by field_simp
      _ ≤ (C * P ^ 2 + μ * x ^ 2) / ν * f := by
          apply mul_le_mul_of_nonneg_right _ hf0
          exact div_le_div_of_nonneg_right (by linarith) hν.le
  rw [hD]
  have hsum := abs_add_le ((x + a * x ^ 3 / ν) * f') (ν⁻¹ * x ^ 2 * (E - μ) * f)
  have hK : 0 ≤ C * (1 + a * x ^ 2 / ν) * (P + 1) + (C * P ^ 2 + μ * x ^ 2) / ν := by positivity
  have := mul_le_mul_of_nonneg_left hfF hK
  nlinarith

/-! ### Theorem `geompairv4:theorem` -/

/-- **Theorem `geompairv4:theorem`, the reconstruction pairing.** If
`ψ(DG) = n·p_A + (γ/λ_s)ψ_s(F₀)·p_S + γ·p_T` with `|n| ≤ NP`, `|p_A|, |p_S| ≤ Nμ`, `|γ| ≤ Nμ`,
`|λ_s⁻¹| ≤ NP`, `|ψ_s(F₀)| ≤ NP`, `|p_T| ≤ NP` and `μP ≤ 1`, then `|ψ(DG)| ≤ (2N² + N⁴)μP`. -/
theorem geom_DG_bound {v n pA γ ls q pS pT N μ P : ℝ}
    (hv : v = n * pA + γ * ls * q * pS + γ * pT) (hn : |n| ≤ N * P) (hpA : |pA| ≤ N * μ)
    (hγ : |γ| ≤ N * μ) (hls : |ls| ≤ N * P) (hq : |q| ≤ N * P) (hpS : |pS| ≤ N * μ)
    (hpT : |pT| ≤ N * P) (hμP : μ * P ≤ 1) (hμ : 0 ≤ μ) (hP : 0 ≤ P) (hN : 0 ≤ N) :
    |v| ≤ (2 * N ^ 2 + N ^ 4) * (μ * P) := by
  have t1 : |n * pA| ≤ N ^ 2 * (μ * P) := by
    rw [abs_mul]
    calc |n| * |pA| ≤ N * P * (N * μ) := mul_le_mul hn hpA (abs_nonneg _) (by positivity)
      _ = N ^ 2 * (μ * P) := by ring
  have t2 : |γ * ls * q * pS| ≤ N ^ 4 * (μ * P) := by
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := mul_le_mul hγ hls (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hq (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul h2 hpS (abs_nonneg _) (by positivity)
    calc |γ| * |ls| * |q| * |pS| ≤ N * μ * (N * P) * (N * P) * (N * μ) := h3
      _ = N ^ 4 * (μ * P) * (μ * P) := by ring
      _ ≤ N ^ 4 * (μ * P) * 1 := mul_le_mul_of_nonneg_left hμP (by positivity)
      _ = N ^ 4 * (μ * P) := mul_one _
  have t3 : |γ * pT| ≤ N ^ 2 * (μ * P) := by
    rw [abs_mul]
    calc |γ| * |pT| ≤ N * μ * (N * P) := mul_le_mul hγ hpT (abs_nonneg _) (by positivity)
      _ = N ^ 2 * (μ * P) := by ring
  rw [hv]
  have a1 := abs_add_le (n * pA + γ * ls * q * pS) (γ * pT)
  have a2 := abs_add_le (n * pA) (γ * ls * q * pS)
  nlinarith

/-- **Theorem `geompairv4:theorem`, `Ḟ_a = DG - (ȧ/2a)DF_a`** from `G = Ṡ + (ȧ/2a)F_a` and
`Ḟ_a = DṠ`, for a linear dilation `D`. -/
theorem Fa_dot_identity {X : Type*} [AddCommGroup X] [Module ℝ X] (D : X →ₗ[ℝ] X)
    {G Sd Fa Fad : X} {c : ℝ} (hG : G = Sd + c • Fa) (hF : Fad = D Sd) :
    Fad = D G - c • D Fa := by
  rw [hF, hG, map_add, map_smul]
  abel

/-- **Theorem `geompairv4:theorem`, the second amplitude bound.** `|ψ(Ḟ_a)| ≤ |ψ(DG)| +
|ȧ/(2a)||ψ(DF_a)|`. -/
theorem Fa_dot_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ψ : X →L[ℝ] ℝ)
    {DG DFa : X} {c : ℝ} : |ψ (DG - c • DFa)| ≤ |ψ DG| + |c| * |ψ DFa| := by
  rw [map_sub, map_smul, smul_eq_mul]
  calc |ψ DG - c * ψ DFa| ≤ |ψ DG| + |c * ψ DFa| := abs_sub _ _
    _ = |ψ DG| + |c| * |ψ DFa| := by rw [abs_mul]

/-! ### Theorem `geomprepv4:theorem` -/

/-- **Theorem `geomprepv4:theorem`, the Mills estimate.** For `c, x > 0`,
`∫_x^∞e^{-ct²}dt ≤ e^{-cx²}/(2cx)`; with `c = a/(2d)` this is
`m_d(x)⁻¹∫_x^∞m_d ≤ d/(ax)`. -/
theorem mills_ratio {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ∫ t in Ioi x, Real.exp (-c * t ^ 2) ≤ Real.exp (-c * x ^ 2) / (2 * c * x) := by
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun t => -Real.exp (-c * t ^ 2) / (2 * c))
      (t * Real.exp (-c * t ^ 2)) t := by
    intro t _
    have h := (((hasDerivAt_pow 2 t).const_mul (-c)).exp).neg.div_const (2 * c)
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [eq_div_iff (by positivity)]
    ring
  have hlim : Tendsto (fun t => -Real.exp (-c * t ^ 2) / (2 * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * t ^ 2) atTop atBot := by
      have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).const_mul_atTop hc
      exact tendsto_neg_atTop_atBot.comp this |>.congr fun t => by simp [neg_mul]
    have h2 := (Real.tendsto_exp_atBot.comp h1).neg.div_const (2 * c)
    simpa using h2
  have hint : IntegrableOn (fun t => t * Real.exp (-c * t ^ 2)) (Ioi x) :=
    (integrable_mul_exp_neg_mul_sq hc).integrableOn
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hcmp : ∫ t in Ioi x, Real.exp (-c * t ^ 2) ≤ ∫ t in Ioi x, x⁻¹ * (t * Real.exp (-c * t ^ 2)) := by
    refine setIntegral_mono_on (integrable_exp_neg_mul_sq hc).integrableOn
      (hint.const_mul _) measurableSet_Ioi fun t ht => ?_
    have ht' : x < t := ht
    have hE := Real.exp_pos (-c * t ^ 2)
    rw [← mul_assoc]
    have : 1 ≤ x⁻¹ * t := by
      rw [le_inv_mul_iff₀ hx]; linarith
    nlinarith
  rw [integral_const_mul, hval] at hcmp
  calc ∫ t in Ioi x, Real.exp (-c * t ^ 2) ≤ x⁻¹ * (0 - -Real.exp (-c * x ^ 2) / (2 * c)) := hcmp
    _ = Real.exp (-c * x ^ 2) / (2 * c * x) := by field_simp; ring

/-- **Theorem `geomprepv4:theorem`, equations `geomprepv4:hotGfuel`/`geomprepv4:hotGtemperature`
(the backward flux).** If `m_bf' → 0` at infinity and the flux density is integrable, then
`m_b(x)f'(x) = -∫_x^∞m_b(f'' - btf')`. -/
theorem backward_flux {b x : ℝ} {f' f'' : ℝ → ℝ} (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hint : IntegrableOn (fun t => gw b t * (f'' t - b * t * f' t)) (Ioi x))
    (hlim : Tendsto (fun t => gw b t * f' t) atTop (𝓝 0)) :
    gw b x * f' x = -∫ t in Ioi x, gw b t * (f'' t - b * t * f' t) := by
  have hd : ∀ t ∈ Ici x, HasDerivAt (fun t => gw b t * f' t) (gw b t * (f'' t - b * t * f' t)) t :=
    fun t _ => ((hasDerivAt_gw b t).mul (hf' t)).congr_deriv (by ring)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  ring

/-- **Theorem `geomprepv4:theorem`, combining the regions.** If `‖V‖² = I_c + I_s + I_h` with
`I_c ≤ A²`, `I_s ≤ B²`, `I_h ≤ C²`, then `‖V‖ ≤ A + B + C`. -/
theorem three_region_norm {V Ic Is Ih A B C : ℝ} (hV : 0 ≤ V) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hsq : V ^ 2 = Ic + Is + Ih) (h1 : Ic ≤ A ^ 2) (h2 : Is ≤ B ^ 2)
    (h3 : Ih ≤ C ^ 2) : V ≤ A + B + C := by
  have : V ^ 2 ≤ (A + B + C) ^ 2 := by
    nlinarith [mul_nonneg hA hB, mul_nonneg hA hC, mul_nonneg hB hC]
  exact (sq_le_sq₀ hV (by positivity)).mp this

/-! ### Theorem `centralpinv4:theorem` -/

/-- **Theorem `centralpinv4:theorem`, the reaction cancels.** If
`νu'' - axu' + (μ - E - λ)u - Efv = 0` and `v'' - axv' - λv + ν⁻¹E(u + fv) = 0`, then
`d = u + v` satisfies `d'' = ax(ν⁻¹u' + v') + λ(ν⁻¹u + v) - (μ/ν)u`. -/
theorem sum_cancel {ν a x u u' u'' v v' v'' μ E f lam : ℝ} (hν : ν ≠ 0)
    (hfuel : ν * u'' - a * x * u' + (μ - E - lam) * u - E * f * v = 0)
    (htemp : v'' - a * x * v' - lam * v + ν⁻¹ * E * (u + f * v) = 0) :
    u'' + v'' = a * x * (ν⁻¹ * u' + v') + lam * (ν⁻¹ * u + v) - μ / ν * u := by
  have hu : u'' = (a * x * u' - (μ - E - lam) * u + E * f * v) / ν := by
    field_simp; linarith
  have hv : v'' = a * x * v' + lam * v - ν⁻¹ * E * (u + f * v) := by linarith
  rw [hu, hv]
  field_simp
  ring

/-- **Theorem `centralpinv4:theorem`, the solvability identity.** If `u'' - pu = s` and
`θ'' - pθ = 0` on `[α, β]` (with continuous `s, p`), then
`[θu' - θ'u]_α^β = ∫_α^βθs`. -/
theorem green_solvability {α β : ℝ} {u u' u'' θ θ' θ'' p s : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x)
    (hθ : ∀ x, HasDerivAt θ (θ' x) x) (hθ' : ∀ x, HasDerivAt θ' (θ'' x) x)
    (hs : Continuous s) (hθc : Continuous θ)
    (hueq : ∀ x, u'' x - p x * u x = s x) (hθeq : ∀ x, θ'' x - p x * θ x = 0) :
    (θ β * u' β - θ' β * u β) - (θ α * u' α - θ' α * u α) = ∫ x in α..β, θ x * s x := by
  have hd : ∀ x, HasDerivAt (fun x => θ x * u' x - θ' x * u x) (θ x * s x) x := by
    intro x
    have h := ((hθ x).mul (hu' x)).sub ((hθ' x).mul (hu x))
    refine h.congr_deriv ?_
    have e1 := hueq x
    have e2 := hθeq x
    have e3 : θ'' x = p x * θ x := by linarith
    have e4 : u'' x = s x + p x * u x := by linarith
    rw [e3, e4]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((hθc.mul hs).intervalIntegrable _ _)]

/-- **Theorem `centralpinv4:theorem`, reduction of order.** If `h > 0` on `[0, η]` and
`W(0) = 0`, then `W(η) = h(η)∫_0^η(hW' - h'W)/h²`. -/
theorem reduction_of_order {η : ℝ} {W W' h h' : ℝ → ℝ} (hW : ∀ x, HasDerivAt W (W' x) x)
    (hh : ∀ x, HasDerivAt h (h' x) x) (hcW : Continuous W') (hch : Continuous h')
    (hpos : ∀ x, 0 < h x) (hW0 : W 0 = 0) :
    W η = h η * ∫ x in (0 : ℝ)..η, (h x * W' x - h' x * W x) / h x ^ 2 := by
  have cW : Continuous W := continuous_iff_continuousAt.mpr fun x => (hW x).continuousAt
  have cH : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have hd : ∀ x, HasDerivAt (fun x => W x / h x) ((h x * W' x - h' x * W x) / h x ^ 2) x := by
    intro x
    exact ((hW x).div (hh x) (hpos x).ne').congr_deriv (by ring)
  have hcont : Continuous fun x => (h x * W' x - h' x * W x) / h x ^ 2 :=
    ((cH.mul hcW).sub (hch.mul cW)).div (cH.pow 2) fun x => pow_ne_zero 2 (hpos x).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable _ _), hW0, zero_div, sub_zero]
  field_simp [(hpos η).ne']

/-- **Theorem `centralpinv4:theorem`, the coefficient `d_*`.** If
`d_*·I = B - R` with `|I| ≥ 1/4`, `|B| ≤ ε`, `|R| ≤ ε` (the boundary and error terms), then
`|d_*| ≤ 8ε`. -/
theorem dstar_bound {dstar I B R ε : ℝ} (hid : dstar * I = B - R) (hI : 1 / 4 ≤ |I|)
    (hB : |B| ≤ ε) (hR : |R| ≤ ε) : |dstar| ≤ 8 * ε := by
  have h1 : |dstar| * |I| ≤ 2 * ε := by
    rw [← abs_mul, hid]; linarith [abs_sub B R]
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) hB
  by_contra h
  have h2 : 8 * ε < |dstar| := not_le.mp h
  have h3 : 8 * ε * (1 / 4) ≤ |dstar| * |I| := by
    have := mul_le_mul h2.le hI (by norm_num) (abs_nonneg _)
    linarith
  have h4 : 2 * ε < |dstar| * |I| := by
    have h5 : |dstar| * (1 / 4) ≤ |dstar| * |I| := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
    linarith
  linarith

end ThermoBlowup
