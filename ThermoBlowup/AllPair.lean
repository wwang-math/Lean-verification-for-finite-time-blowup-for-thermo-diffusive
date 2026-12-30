import ThermoBlowup.MixedReact

/-!
# All-pair convolutions and modal differences: `depthobsv4:filtered`, `allpairv4:theorem`,
`allpairv4:unnormalized`, `modalpairv4:theorem`

* `amplitude_ratio`: `|(log 𝒜)'| ≤ C_A` gives `𝒜(y) ≤ e^{C_A|y - x|}𝒜(x)`
  (`allpairv4:theorem`).
* `log_deriv_rescale`: `(log(𝒜P^κ))' = 𝒜'/𝒜 + κP'/P`, so the rescaled amplitudes of
  `allpairv4:unnormalized` stay admissible.
* `separated_pair_decay`: `τ^qe^{-ηaτ} ≤ (q!/(ηa/2)^q)e^{-ηaδ₀/2}` for `τ ≥ δ₀`
  (the separated-pair bound `allpairv4:far`).
* `gaussian_moment_monotone`: `∫(1+x)^ke^{-ax²/2} ≤ ∫(1+x)^ke^{-x²/2}` for `a ≥ 1`
  (equation `allpairv4:ordinaryinput`).
* `pinned_column_X2` (`depthobsv4:filtered`): `‖φ - (ℓφ)F_a‖ ≤ N + N²`.
* `endpoint_velocity`, `modal_near_sum` (`modalpairv4:theorem`).
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Theorem `allpairv4:theorem` -/

/-- **Theorem `allpairv4:theorem`, the amplitude ratio.** If `𝒜 > 0` is differentiable on the
segment between `x` and `y` with `|𝒜'/𝒜| ≤ C_A` there, then `𝒜(y) ≤ e^{C_A|y - x|}𝒜(x)`. -/
theorem amplitude_ratio {A A' : ℝ → ℝ} {CA x y : ℝ} (hpos : ∀ z, 0 < A z)
    (hd : ∀ z, HasDerivAt A (A' z) z) (hb : ∀ z, |A' z / A z| ≤ CA) :
    A y ≤ Real.exp (CA * |y - x|) * A x := by
  have hlog : ∀ z, HasDerivAt (fun z => Real.log (A z)) (A' z / A z) z := fun z =>
    (hd z).log (hpos z).ne'
  have hmv : |Real.log (A y) - Real.log (A x)| ≤ CA * |y - x| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => Real.log (A z))
      (f' := fun z => A' z / A z) (s := Set.univ) (fun z _ => (hlog z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hb z) convex_univ (Set.mem_univ x)
      (Set.mem_univ y)
    simpa [Real.norm_eq_abs] using this
  have h1 : Real.log (A y) ≤ CA * |y - x| + Real.log (A x) := by
    have := (abs_le.mp hmv).2
    linarith
  calc A y = Real.exp (Real.log (A y)) := (Real.exp_log (hpos y)).symm
    _ ≤ Real.exp (CA * |y - x| + Real.log (A x)) := Real.exp_le_exp.mpr h1
    _ = Real.exp (CA * |y - x|) * A x := by rw [Real.exp_add, Real.exp_log (hpos x)]

/-- **Corollary `allpairv4:unnormalized`, the rescaled amplitudes.** For `𝒜, P > 0`,
`(log(𝒜P^κ))' = 𝒜'/𝒜 + κP'/P`; with `|𝒜'/𝒜| ≤ C_A` and `|P'/P| ≤ C_P` this is
`≤ C_A + |κ|C_P`. -/
theorem log_deriv_rescale {A P : ℝ → ℝ} {Ad Pd κ z CA CP : ℝ} (hA : HasDerivAt A Ad z)
    (hP : HasDerivAt P Pd z) (hA0 : 0 < A z) (hP0 : 0 < P z) (hCA : |Ad / A z| ≤ CA)
    (hCP : |Pd / P z| ≤ CP) :
    HasDerivAt (fun z => Real.log (A z * P z ^ κ)) (Ad / A z + κ * (Pd / P z)) z ∧
      |Ad / A z + κ * (Pd / P z)| ≤ CA + |κ| * CP := by
  have hPk : HasDerivAt (fun z => P z ^ κ) (Pd * κ * P z ^ (κ - 1)) z :=
    hP.rpow_const (Or.inl hP0.ne')
  have hprod := hA.mul hPk
  have hpos : 0 < A z * P z ^ κ := mul_pos hA0 (Real.rpow_pos_of_pos hP0 _)
  constructor
  · have h := hprod.log hpos.ne'
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [Real.rpow_sub_one hP0.ne']
    field_simp
  · calc |Ad / A z + κ * (Pd / P z)| ≤ |Ad / A z| + |κ * (Pd / P z)| := abs_add_le _ _
      _ = |Ad / A z| + |κ| * |Pd / P z| := by rw [abs_mul]
      _ ≤ CA + |κ| * CP := add_le_add hCA (mul_le_mul_of_nonneg_left hCP (abs_nonneg _))

/-- **Theorem `allpairv4:theorem`, equation `allpairv4:far`.** For `τ ≥ δ₀ ≥ 0` and `ηa > 0`,
`τ^qe^{-ηaτ} ≤ (q!/(ηa/2)^q)e^{-ηaδ₀/2}`. -/
theorem separated_pair_decay {τ δ₀ η a : ℝ} (hτ : δ₀ ≤ τ) (hδ : 0 ≤ δ₀) (hηa : 0 < η * a)
    (q : ℕ) :
    τ ^ q * Real.exp (-(η * a * τ)) ≤
      q.factorial / (η * a / 2) ^ q * Real.exp (-(η * a * δ₀ / 2)) := by
  have hτ0 : 0 ≤ τ := hδ.trans hτ
  have h1 := pow_exp_le_factorial hτ0 (by positivity : 0 < η * a / 2) q
  have e : Real.exp (-(η * a * τ)) = Real.exp (-(η * a / 2 * τ)) * Real.exp (-(η * a / 2 * τ)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(η * a / 2 * τ)) ≤ Real.exp (-(η * a * δ₀ / 2)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ η * a / 2)
    linarith
  rw [e, ← mul_assoc]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-- **Theorem `allpairv4:theorem`, equation `allpairv4:ordinaryinput`.** For `a ≥ 1` the polynomial
Gaussian moments are bounded by the `a = 1` moment. -/
theorem gaussian_moment_monotone {a : ℝ} (ha : 1 ≤ a) (k : ℕ)
    (hint : IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(x ^ 2) / 2)) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * Real.exp (-(a * x ^ 2) / 2) ≤
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * Real.exp (-(x ^ 2) / 2) := by
  have hle : ∀ x ∈ Ioi (0 : ℝ), (1 + x) ^ k * Real.exp (-(a * x ^ 2) / 2) ≤
      (1 + x) ^ k * Real.exp (-(x ^ 2) / 2) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ a * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) ha
    linarith
  have hint' : IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-(a * x ^ 2) / 2)) (Ioi 0) := by
    refine hint.mono' ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ =>
        (1 + x) ^ k * Real.exp (-(a * x ^ 2) / 2)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hx0 : (0 : ℝ) < x := hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle x hx
  exact setIntegral_mono_on hint' hint measurableSet_Ioi hle

/-! ### Corollary `depthobsv4:filtered` -/

/-- **Corollary `depthobsv4:filtered`, the pinned central columns in `X²`.** If `‖φ‖ ≤ N`,
`|ℓφ| ≤ N/P` and `‖F_a‖ ≤ NP` (`P > 0`), then `‖φ - (ℓφ)F_a‖ ≤ N + N²`. -/
theorem pinned_column_X2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ F : E}
    {c N P : ℝ} (hP : 0 < P) (hφ : ‖φ‖ ≤ N) (hc : |c| ≤ N / P) (hF : ‖F‖ ≤ N * P) :
    ‖φ - c • F‖ ≤ N + N ^ 2 := by
  have hN : 0 ≤ N := le_trans (norm_nonneg _) hφ
  calc ‖φ - c • F‖ ≤ ‖φ‖ + ‖c • F‖ := norm_sub_le _ _
    _ = ‖φ‖ + |c| * ‖F‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ N + N / P * (N * P) := add_le_add hφ (mul_le_mul hc hF (norm_nonneg _) (by positivity))
    _ = N + N ^ 2 := by field_simp

/-! ### Theorem `modalpairv4:theorem` -/

/-- **Theorem `modalpairv4:theorem`, equation `modalpairv4:nearvelocity`.** If
`|H(a_t) - H(a_s)| ≥ cP^pa^{-k}|a_t - a_s|` and `≤ C_v|s - t|`, then
`|a_t - a_s| ≤ (C_v/c)a^kP^{-p}|s - t|`. -/
theorem endpoint_velocity {Ht Hs at_ as_ s t c Cv Ppk : ℝ} (hc : 0 < c) (hPpk : 0 < Ppk)
    (hlow : c * Ppk * |at_ - as_| ≤ |Ht - Hs|) (hupp : |Ht - Hs| ≤ Cv * |s - t|) :
    |at_ - as_| ≤ Cv / c / Ppk * |s - t| := by
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Theorem `modalpairv4:theorem`, the three nearby contributions.** With `T = |s - t|`,
`|a_t - a_s| ≤ NP^{-p}T`, `|μ_t - μ_s| ≤ NμP^{-p}T`, `‖H‖ ≤ NP^{-p}T`, and kernel gains
`k₁ = ‖K_prep(DM)‖ ≤ G₁`, `k₂ ≤ G₂`, `k₃ ≤ G₃`, the sum is
`≤ NP^{-p}T(G₁ + μG₂ + G₃)`. -/
theorem modal_near_sum {da dμ dH G₁ G₂ G₃ N Pp T μ : ℝ} (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hG₃ : 0 ≤ G₃)
    (h1 : |da| ≤ N * Pp * T) (h2 : |dμ| ≤ N * μ * Pp * T) (h3 : dH ≤ N * Pp * T) :
    |da| * G₁ + |dμ| * G₂ + dH * G₃ ≤ N * Pp * T * (G₁ + μ * G₂ + G₃) := by
  have a1 := mul_le_mul_of_nonneg_right h1 hG₁
  have a2 := mul_le_mul_of_nonneg_right h2 hG₂
  have a3 := mul_le_mul_of_nonneg_right h3 hG₃
  nlinarith

end ThermoBlowup
