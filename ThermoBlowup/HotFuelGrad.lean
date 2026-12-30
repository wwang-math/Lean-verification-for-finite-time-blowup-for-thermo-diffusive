import ThermoBlowup.HotGradients

/-!
# Hot fuel gradients, the temperature cutoff and the coarse reserve: `hotfuelgradv5:cylinders`,
`hotfuelgradv5:theorem`, `hottempgradv5:cutoff`, `hottempv5:reserve`

* Lemma `hotfuelgradv5:cylinders`: `cylinder_drift_bounds` (for `r = c/(P + ax)`:
  `r·ax ≤ c`, `r²a ≤ c²` when `a ≤ P²`), `cylinder_scale_ratio`
  (`λ(t)/λ(s) = e^{∫a_eff} ∈ [e^{-K}, e^{K}]`), `log_oscillation` (`|log F(y) - log F(x)| ≤ Kr`).
* Theorem `hotfuelgradv5:theorem`: `rescaled_gradient` (`|∂_x𝓕| ≤ (C/r)sup|𝓕|`, so
  `|D𝓕| ≤ (CC'/c)x(P + ax)F̄`), `compensated_identity` (`√Ee^Q/E₀ = 1/√E` for `E₀ = Ee^Q`).
* Corollary `hottempgradv5:cutoff`: `dilation_product` (`D(χv) = χDv + (Dχ)v`).
* Corollary `hottempv5:reserve`: `reserve_power` (`P^{p-H} ≤ P^{1-p}` for `H ≥ 2p - 1`, `P ≥ 1`),
  `temperature_ratio_bound`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `hotfuelgradv5:cylinders` -/

/-- **Lemma `hotfuelgradv5:cylinders`, equation `hotfuelgradv5:radius`.** For
`r = c/(P + ax)` with `c, P > 0`, `a, x ≥ 0`: `r·ax ≤ c`, and `r²a ≤ c²` when `a ≤ P²`. -/
theorem cylinder_drift_bounds {c P a x : ℝ} (hc : 0 < c) (hP : 0 < P) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (haP : a ≤ P ^ 2) :
    c / (P + a * x) * (a * x) ≤ c ∧ (c / (P + a * x)) ^ 2 * a ≤ c ^ 2 := by
  have hD : 0 < P + a * x := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    have : 0 ≤ c * P := by positivity
    nlinarith
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : P ^ 2 ≤ (P + a * x) ^ 2 := pow_le_pow_left₀ hP.le (by nlinarith) 2
    have h2 : a ≤ (P + a * x) ^ 2 := le_trans haP h1
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg c)

/-- **Lemma `hotfuelgradv5:cylinders`, the outer boundary.** If `|∫_t^sa_eff| ≤ K`, then
`λ(t)/λ(s) = e^{∫_t^sa_eff}` lies in `[e^{-K}, e^{K}]`. -/
theorem cylinder_scale_ratio {I K : ℝ} (hI : |I| ≤ K) :
    Real.exp (-K) ≤ Real.exp I ∧ Real.exp I ≤ Real.exp K := by
  rw [abs_le] at hI
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr hI.2⟩

/-- **Lemma `hotfuelgradv5:cylinders`, parabolic comparability.** If `|∂_x log F| ≤ C/x` with
`x ≥ x₀ > 0`, then over a spatial step of size `≤ 2r` the logarithmic oscillation is
`≤ 2Cr/x₀`; similarly a temporal step `≤ r²` with `|∂_s log F| ≤ Ca` costs `≤ Car²`. -/
theorem log_oscillation {L L' : ℝ → ℝ} {C x₀ y z r : ℝ} (hx₀ : 0 < x₀)
    (hd : ∀ w, HasDerivAt L (L' w) w) (hb : ∀ w, x₀ ≤ w → |L' w| ≤ C / x₀) (hy : x₀ ≤ y)
    (hz : x₀ ≤ z) (hyz : |z - y| ≤ 2 * r) (hC : 0 ≤ C) :
    |L z - L y| ≤ 2 * C * r / x₀ := by
  have hconv : Convex ℝ (Ici x₀) := convex_Ici x₀
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := L) (f' := L')
    (fun w _ => (hd w).hasDerivWithinAt) (fun w hw => by rw [Real.norm_eq_abs]; exact hb w hw)
    (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hz)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |L z - L y| ≤ C / x₀ * |z - y| := h
    _ ≤ C / x₀ * (2 * r) := mul_le_mul_of_nonneg_left hyz (by positivity)
    _ = 2 * C * r / x₀ := by ring

/-! ### Theorem `hotfuelgradv5:theorem` -/

/-- **Theorem `hotfuelgradv5:theorem`, equation `hotfuelgradv5:barriergradient`.** If the
rescaled estimate gives `|∂_x𝓕(s, x)| ≤ (C/r)sup|𝓕|` with `r = c/(P + ax)` and
`sup|𝓕| ≤ C'F̄(s, x)` on the cylinder, then `|D𝓕| = x|∂_x𝓕| ≤ (CC'/c)x(P + ax)F̄`. -/
theorem rescaled_gradient {Fx S Fbar C C' c P a x : ℝ} (hc : 0 < c) (hP : 0 < P) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hC : 0 ≤ C) (hFx : |Fx| ≤ C / (c / (P + a * x)) * S) (hS : S ≤ C' * Fbar) :
    x * |Fx| ≤ C * C' / c * x * (P + a * x) * Fbar := by
  have hD : 0 < P + a * x := by positivity
  have e : C / (c / (P + a * x)) = C * (P + a * x) / c := by field_simp
  rw [e] at hFx
  have h1 : C * (P + a * x) / c * S ≤ C * (P + a * x) / c * (C' * Fbar) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  calc x * |Fx| ≤ x * (C * (P + a * x) / c * (C' * Fbar)) :=
        mul_le_mul_of_nonneg_left (hFx.trans h1) hx
    _ = C * C' / c * x * (P + a * x) * Fbar := by ring

/-- **Theorem `hotfuelgradv5:theorem`, the compensated identity.** If `E₀ = Ee^Q` (`E > 0`), then
`√Ee^Q/E₀ = 1/√E`. -/
theorem compensated_identity {E Q E₀ : ℝ} (hE : 0 < E) (hE₀ : E₀ = E * Real.exp Q) :
    √E * Real.exp Q / E₀ = 1 / √E := by
  have hs : 0 < √E := Real.sqrt_pos.mpr hE
  rw [hE₀, div_eq_div_iff (by positivity) hs.ne']
  rw [show √E * Real.exp Q * √E = (√E * √E) * Real.exp Q by ring, Real.mul_self_sqrt hE.le]
  ring

/-! ### Corollary `hottempgradv5:cutoff` -/

/-- **Corollary `hottempgradv5:cutoff`, the product rule for the dilation.**
`D(χv) = x(χv)' = χ·Dv + (Dχ)·v`. -/
theorem dilation_product {χ v : ℝ → ℝ} {χ' v' x : ℝ} (hχ : HasDerivAt χ χ' x)
    (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y => χ y * v y) (χ' * v x + χ x * v') x ∧
      x * (χ' * v x + χ x * v') = χ x * (x * v') + (x * χ') * v x := by
  exact ⟨hχ.mul hv, by ring⟩

/-! ### Corollary `hottempv5:reserve` -/

/-- **Corollary `hottempv5:reserve`, the reserve exponent.** For `P ≥ 1` and `H ≥ 2p - 1`,
`P^{-H}P^p ≤ P^{1-p}`, so `P_b^{-H}N(a)P_b^p ≤ N(a)Δ` when `Δ ≍ P_b^{1-p}`. -/
theorem reserve_power {P H p : ℝ} (hP : 1 ≤ P) (hH : 2 * p - 1 ≤ H) :
    P ^ (-H) * P ^ p ≤ P ^ (1 - p) := by
  have hP0 : 0 < P := by linarith
  rw [← Real.rpow_add hP0]
  exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

/-- **Corollary `hottempv5:reserve`, equation `hottempv5:physicalcap`.** If
`T/Θ = 1 + (y_h + v)/(ρB)` with `|y_h| + |v| ≤ ρB·K` (`ρB > 0`), then `T ≤ (1 + K)Θ`. -/
theorem temperature_ratio_bound {T Θ yh v ρB K : ℝ} (hΘ : 0 < Θ) (hρB : 0 < ρB)
    (hT : T / Θ = 1 + (yh + v) / ρB) (hb : |yh| + |v| ≤ ρB * K) : T ≤ (1 + K) * Θ := by
  have h1 : (yh + v) / ρB ≤ K := by
    rw [div_le_iff₀ hρB]
    have := abs_add_le yh v
    linarith [le_abs_self (yh + v)]
  have h2 : T / Θ ≤ 1 + K := by rw [hT]; linarith
  rwa [div_le_iff₀ hΘ] at h2

end ThermoBlowup
