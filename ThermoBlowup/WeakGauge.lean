import ThermoBlowup.PinColumns
import ThermoBlowup.StripGrowth

/-!
# The weak gauge, the pin functional and the drift sources: `weakgaugev4:theorem`,
`pinparamv4:row`, `driftsourcev4:fuel`, `driftsourcev4:theorem`

* Lemma `weakgaugev4:theorem`: `proj_column_relation` (`Π̇φ + Pφ̇ = φ̇`, hence
  `φ̇ = Π̇φ + γφ` for the rank-one projection), `gauss_density_sq_deriv` (the moving Gaussian
  norm density), `weak_gamma` (`γ = (ȧ/4)‖xφ‖² - ⟨φ, Π̇φ⟩`), `gauss_moment_ibp`
  (`a∫x²v²m = ∫v²m + 2∫xvv'm`), `weak_moment_bound` (`a‖xφ‖² ≤ 1 + 2‖Dφ‖`), `weak_bounds`.
* Lemma `pinparamv4:row`: `zeta_param_deriv` (`ζ̇ = (Ṗ_b/P_b)(ζ - c₀)`), `pin_kernel_deriv`,
  `pin_normalized_deriv` (`ℓ̇ = j⁻¹ℓ̇_raw - j⁻¹j̇ℓ`), `reaction_scale_deriv`
  (`(LE/P²)˙ = (LE/P²)(ẇ - 2Ṗ/P)`), `inner_temp_interior` (the elementary interior estimate on
  `[-2, 2]`), `pin_local_row`.
* Lemma `driftsourcev4:fuel`: `cold_transpose` (the cold transpose identity), `cold_factor_bound`,
  `w0_operator`, `w0_supersolution`, `wG_supersolution`, `exp_tail_integral`,
  `column_mass_bound`, `cold_output_mass`.
* Theorem `driftsourcev4:theorem`: `drift_reconstruction`, `pin_reduced_row`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `weakgaugev4:theorem` -/

section WeakGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma `weakgaugev4:theorem`, differentiating `Π_sφ_s = φ_s`:** `Π̇φ + Pφ̇ = φ̇`. -/
theorem proj_column_relation {Pr : ℝ → E →L[ℝ] E} {Prd : E →L[ℝ] E} {φ : ℝ → E} {φd : E}
    {s : ℝ} (hPr : HasDerivAt Pr Prd s) (hφ : HasDerivAt φ φd s)
    (hfix : ∀ t, Pr t (φ t) = φ t) : Prd (φ s) + Pr s φd = φd := by
  have h1 : HasDerivAt (fun t => Pr t (φ t)) (Prd (φ s) + Pr s φd) s := hPr.clm_apply hφ
  have e : (fun t => Pr t (φ t)) = φ := funext hfix
  rw [e] at h1
  exact h1.unique hφ

/-- **Lemma `weakgaugev4:theorem`, `φ̇_s = Π̇_sφ_s + γ_sφ_s`** for the rank-one projection
`Π_sx = ψ_s(x)φ_s`, `γ_s = ψ_s(φ̇_s)`. -/
theorem weak_column_deriv {Pr : ℝ → E →L[ℝ] E} {Prd : E →L[ℝ] E} {φ : ℝ → E} {φd : E}
    {s : ℝ} (ψ : E →L[ℝ] ℝ) (hPr : HasDerivAt Pr Prd s) (hφ : HasDerivAt φ φd s)
    (hfix : ∀ t, Pr t (φ t) = φ t) (hrank : ∀ x, Pr s x = ψ x • φ s) :
    φd = Prd (φ s) + ψ φd • φ s := by
  have h := proj_column_relation hPr hφ hfix
  rw [hrank] at h
  exact h.symm

end WeakGauge

/-- **Lemma `weakgaugev4:theorem`, the moving Gaussian norm density:**
`(V²e^{-ax²/2})˙ = (2VV̇ - (ȧ/2)x²V²)e^{-ax²/2}`. -/
theorem gauss_density_sq_deriv {a V : ℝ → ℝ} {ad Vd x s : ℝ} (ha : HasDerivAt a ad s)
    (hV : HasDerivAt V Vd s) :
    HasDerivAt (fun t => V t ^ 2 * Real.exp (-(a t * x ^ 2) / 2))
      ((2 * V s * Vd - ad / 2 * x ^ 2 * V s ^ 2) * Real.exp (-(a s * x ^ 2) / 2)) s := by
  have hm : HasDerivAt (fun t => Real.exp (-(a t * x ^ 2) / 2))
      (Real.exp (-(a s * x ^ 2) / 2) * (-(ad * x ^ 2) / 2)) s :=
    ((ha.mul_const (x ^ 2)).neg.div_const 2).exp
  convert (hV.pow 2).mul hm using 1
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

/-- **Lemma `weakgaugev4:theorem`, the connection.** If `φ̇ = Π̇φ + γφ`, `‖φ‖ = 1` and the
derivative of the unit Gaussian norm gives `⟨φ, φ̇⟩ = (ȧ/4)‖xφ‖²`, then
`γ = (ȧ/4)‖xφ‖² - ⟨φ, Π̇φ⟩`. -/
theorem weak_gamma {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ φd Pφ : F}
    {γ ad M : ℝ} (hdec : φd = Pφ + γ • φ) (hunit : ‖φ‖ = 1)
    (hnorm : inner ℝ φ φd = ad / 4 * M) : γ = ad / 4 * M - inner ℝ φ Pφ := by
  rw [hdec, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit] at hnorm
  linarith

/-- **Lemma `weakgaugev4:theorem`, Gaussian integration by parts** on `[0, R]` for `v(R) = 0`:
`a∫x²v²m = ∫v²m + 2∫xvv'm`, `m = e^{-ax²/2}`. -/
theorem gauss_moment_ibp {a R : ℝ} {v v' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x)
    (hc : Continuous v') (hR0 : v R = 0) :
    a * ∫ x in (0 : ℝ)..R, x ^ 2 * v x ^ 2 * gw a x =
      (∫ x in (0 : ℝ)..R, v x ^ 2 * gw a x) + 2 * ∫ x in (0 : ℝ)..R, x * v x * v' x * gw a x := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have cg := continuous_gw a
  have hF : ∀ x, HasDerivAt (fun x => x * (v x * v x) * gw a x)
      (v x ^ 2 * gw a x + 2 * (x * v x * v' x * gw a x) - a * (x ^ 2 * v x ^ 2 * gw a x)) x := by
    intro x
    have h := ((hasDerivAt_id' x).mul ((hv x).mul (hv x))).mul (hasDerivAt_gw a x)
    convert h using 1
    simp only [Pi.mul_apply]
    ring
  have i1 : IntervalIntegrable (fun x => v x ^ 2 * gw a x) volume 0 R :=
    (by fun_prop : Continuous fun x => v x ^ 2 * gw a x).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 2 * (x * v x * v' x * gw a x)) volume 0 R :=
    (by fun_prop : Continuous fun x => 2 * (x * v x * v' x * gw a x)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => a * (x ^ 2 * v x ^ 2 * gw a x)) volume 0 R :=
    (by fun_prop : Continuous fun x => a * (x ^ 2 * v x ^ 2 * gw a x)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) ((i1.add i2).sub i3)
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hR0] at h
  simp only [mul_zero, zero_mul, sub_zero] at h
  linarith

/-- **Lemma `weakgaugev4:theorem`, the moment bound.** If `aM = 1 + 2p` with `|p| ≤ ‖Dφ‖` (the
Gaussian integration by parts with `‖φ‖ = 1` and Cauchy–Schwarz), then `aM ≤ 1 + 2‖Dφ‖`. -/
theorem weak_moment_bound {a M p Dn : ℝ} (h : a * M = 1 + 2 * p) (hp : |p| ≤ Dn) :
    a * M ≤ 1 + 2 * Dn := by
  rw [h]; linarith [le_abs_self p]

/-- **Lemma `weakgaugev4:theorem`, equation `weakgaugev4:bounds`.** With
`γ = (ȧ/4)M - ⟨φ, Π̇φ⟩`, `‖φ‖ = 1`, `|ȧ| ≤ C`, `0 ≤ M ≤ K` and `‖Π̇φ‖ ≤ B`:
`|γ| ≤ CK/4 + B` and `‖φ̇‖ ≤ B + CK/4 + B` for `φ̇ = Π̇φ + γφ`. -/
theorem weak_bounds {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ φd Pφ : F}
    {γ ad M C K B : ℝ} (hdec : φd = Pφ + γ • φ) (hunit : ‖φ‖ = 1)
    (hγ : γ = ad / 4 * M - inner ℝ φ Pφ) (had : |ad| ≤ C) (hM0 : 0 ≤ M) (hMK : M ≤ K)
    (hB : ‖Pφ‖ ≤ B) : |γ| ≤ C * K / 4 + B ∧ ‖φd‖ ≤ B + (C * K / 4 + B) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) had
  have hin : |inner ℝ φ Pφ| ≤ B := by
    have := abs_real_inner_le_norm φ Pφ
    rw [hunit, one_mul] at this
    linarith
  have hg : |γ| ≤ C * K / 4 + B := by
    rw [hγ]
    have h1 : |ad / 4 * M| ≤ C * K / 4 := by
      rw [abs_mul, abs_div, abs_of_nonneg hM0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := mul_le_mul had hMK hM0 hC
      linarith
    linarith [abs_sub (ad / 4 * M) (inner ℝ φ Pφ)]
  refine ⟨hg, ?_⟩
  rw [hdec]
  calc ‖Pφ + γ • φ‖ ≤ ‖Pφ‖ + ‖γ • φ‖ := norm_add_le _ _
    _ = ‖Pφ‖ + |γ| := by rw [norm_smul, hunit, mul_one, Real.norm_eq_abs]
    _ ≤ B + (C * K / 4 + B) := add_le_add hB hg

/-! ### Lemma `pinparamv4:row` -/

/-- **Lemma `pinparamv4:row`, the moving inner coordinate.** At a fixed physical point,
`ζ = c₀ + P_b(x - 1)` has `ζ̇ = (Ṗ_b/P_b)(ζ - c₀)`. -/
theorem zeta_param_deriv {Pb : ℝ → ℝ} {Pbd c₀ x s : ℝ} (hP : HasDerivAt Pb Pbd s) (hP0 : Pb s ≠ 0) :
    HasDerivAt (fun t => c₀ + Pb t * (x - 1)) (Pbd / Pb s * ((c₀ + Pb s * (x - 1)) - c₀)) s := by
  have h := (hP.mul_const (x - 1)).const_add c₀
  convert h using 1
  field_simp
  ring

/-- **Lemma `pinparamv4:row`, equation `pinparamv4:exact` (pointwise).** The kernel
`ω(ζ(β, x))` has parameter derivative `(Ṗ_b/P_b)(ζ - c₀)ω'(ζ)`. -/
theorem pin_kernel_deriv {ω ω' Pb : ℝ → ℝ} {Pbd c₀ x s : ℝ} (hω : ∀ ζ, HasDerivAt ω (ω' ζ) ζ)
    (hP : HasDerivAt Pb Pbd s) (hP0 : Pb s ≠ 0) :
    HasDerivAt (fun t => ω (c₀ + Pb t * (x - 1)))
      (Pbd / Pb s * ((c₀ + Pb s * (x - 1)) - c₀) * ω' (c₀ + Pb s * (x - 1))) s := by
  have h := HasDerivAt.comp (h₂ := ω) (h := fun t => c₀ + Pb t * (x - 1)) s
    (hω (c₀ + Pb s * (x - 1))) (zeta_param_deriv (c₀ := c₀) (x := x) hP hP0)
  exact h.congr_deriv (by ring)

/-- **Lemma `pinparamv4:row`, equation `pinparamv4:normalized`.** For `ℓ = j⁻¹ℓ_raw`,
`ℓ̇ = j⁻¹ℓ̇_raw - j⁻¹j̇ℓ`. -/
theorem pin_normalized_deriv {j ℓraw : ℝ → ℝ} {jd ℓrd s : ℝ} (hj : HasDerivAt j jd s)
    (hℓ : HasDerivAt ℓraw ℓrd s) (hj0 : j s ≠ 0) :
    HasDerivAt (fun t => (j t)⁻¹ * ℓraw t)
      ((j s)⁻¹ * ℓrd - (j s)⁻¹ * jd * ((j s)⁻¹ * ℓraw s)) s := by
  have h := (hj.inv hj0).mul hℓ
  convert h using 1
  simp only [Pi.inv_apply]
  field_simp
  ring

/-- **Lemma `pinparamv4:row`, the reaction coefficient.** For `E = κe^w`,
`(E/P²)˙ = (E/P²)(ẇ - 2Ṗ/P)`. -/
theorem reaction_scale_deriv {w P : ℝ → ℝ} {wd Pd κ s : ℝ} (hw : HasDerivAt w wd s)
    (hP : HasDerivAt P Pd s) (hP0 : P s ≠ 0) :
    HasDerivAt (fun t => κ * Real.exp (w t) / P t ^ 2)
      (κ * Real.exp (w s) / P s ^ 2 * (wd - 2 * Pd / P s)) s := by
  have h := ((hw.exp).const_mul κ).div (hP.pow 2) (pow_ne_zero 2 hP0)
  convert h using 1
  simp only [Nat.cast_ofNat, Pi.pow_apply, Nat.reduceSub, pow_one]
  field_simp

/-- **Lemma `pinparamv4:row`, the interior estimate on `[-2, 2]`.** If `h'' = bh' + g` on
`[-2, 2]` with `|b| ≤ C`, then `|h'(η₀)| ≤ e^{2C}(2 sup|h| + sup|g|)` for `η₀ ∈ [-1, 1]`. -/
theorem inner_temp_interior {C M G η₀ : ℝ} {h h' h'' b g : ℝ → ℝ} (hb : Continuous b)
    (hη₀ : η₀ ∈ Icc (-1 : ℝ) 1) (hb0 : ∀ η ∈ Icc (-2 : ℝ) 2, |b η| ≤ C)
    (hhc : ContinuousOn h (Icc (-2 : ℝ) 2)) (hd : ∀ η ∈ Icc (-2 : ℝ) 2, HasDerivAt h (h' η) η)
    (hd' : ∀ η ∈ Icc (-2 : ℝ) 2, HasDerivAt h' (h'' η) η)
    (hode : ∀ η ∈ Icc (-2 : ℝ) 2, h'' η = b η * h' η + g η)
    (hM : ∀ η ∈ Icc (-2 : ℝ) 2, |h η| ≤ M) (hG : ∀ η ∈ Icc (-2 : ℝ) 2, |g η| ≤ G) :
    |h' η₀| ≤ Real.exp (2 * C) * (2 * M + G) := by
  have sub : ∀ η ∈ Icc (η₀ - 1) η₀, η ∈ Icc (-2 : ℝ) 2 := fun η hη =>
    ⟨by linarith [hη.1, hη₀.1], by linarith [hη.2, hη₀.2]⟩
  have sub' : ∀ η ∈ Ioc (η₀ - 1) η₀, η ∈ Icc (-2 : ℝ) 2 := fun η hη =>
    sub η ⟨hη.1.le, hη.2⟩
  exact strip_deriv_bound hb (fun η hη => hb0 η (sub η hη)) (hhc.mono fun η hη => sub η hη)
    (fun η hη => hd η (sub' η hη)) (fun η hη => hd' η (sub' η hη))
    (fun η hη => hode η (sub' η hη)) (fun η hη => hM η (sub η hη)) (fun η hη => hG η (sub η hη))

/-- **Lemma `pinparamv4:row`, equation `pinparamv4:localrow`.** If the kernel satisfies
`|k| ≤ K` on a support of length `≤ N/P_b`, then `|∫kU| ≤ (KN/P_b)sup|U|`. -/
theorem pin_local_row {α β K N Pb S : ℝ} {k U : ℝ → ℝ} (hαβ : α ≤ β) (hlen : β - α ≤ N / Pb)
    (hk : ∀ x ∈ Icc α β, |k x| ≤ K) (hU : ∀ x ∈ Icc α β, |U x| ≤ S) (hK : 0 ≤ K) :
    |∫ x in α..β, k x * U x| ≤ K * N / Pb * S := by
  have hS : 0 ≤ S := le_trans (abs_nonneg _) (hU α ⟨le_refl α, hαβ⟩)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β)
    (f := fun x => k x * U x) (C := K * S) (by
      intro x hx
      rw [uIoc_of_le hαβ] at hx
      have hx' : x ∈ Icc α β := ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hk x hx') (hU x hx') (abs_nonneg _) hK)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ β - α)] at h
  calc |∫ x in α..β, k x * U x| ≤ K * S * (β - α) := h
    _ ≤ K * S * (N / Pb) := mul_le_mul_of_nonneg_left hlen (mul_nonneg hK hS)
    _ = K * N / Pb * S := by ring

/-! ### Lemma `driftsourcev4:fuel` -/

/-- **Lemma `driftsourcev4:fuel`, equation `driftsourcev4:coldphysical`.** If, for `y ≤ x_c ≤ x`,
the physical kernel has the product form `Φ(x, y) = A(x)H(y)e^{-ay²/(2ν)}`, then
`Φ(x, y) = Φ(x, x_c)(H(y)/H(x_c))e^{(a/2ν)(x_c² - y²)}`. -/
theorem cold_transpose {A H : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {a ν x y xc : ℝ}
    (hform : ∀ y', Φ x y' = A x * H y' * Real.exp (-(a * y' ^ 2) / (2 * ν))) (hH : H xc ≠ 0) :
    Φ x y = Φ x xc * (H y / H xc) * Real.exp (a / (2 * ν) * (xc ^ 2 - y ^ 2)) := by
  rw [hform y, hform xc]
  have e : Real.exp (-(a * y ^ 2) / (2 * ν)) =
      Real.exp (-(a * xc ^ 2) / (2 * ν)) * Real.exp (a / (2 * ν) * (xc ^ 2 - y ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  field_simp

/-- **Lemma `driftsourcev4:fuel`, the two factors.** If `|H(y)| ≤ Ne^{ay²/(2ν)}` and
`|H(x_c)| ≥ e^{ax_c²/(2ν)}/N`, then `|H(y)/H(x_c)|e^{(a/2ν)(x_c² - y²)} ≤ N²`. -/
theorem cold_factor_bound {H : ℝ → ℝ} {a ν y xc N : ℝ} (hN : 0 < N)
    (hy : |H y| ≤ N * Real.exp (a * y ^ 2 / (2 * ν)))
    (hxc : Real.exp (a * xc ^ 2 / (2 * ν)) / N ≤ |H xc|) :
    |H y / H xc| * Real.exp (a / (2 * ν) * (xc ^ 2 - y ^ 2)) ≤ N ^ 2 := by
  have hE := Real.exp_pos (a * xc ^ 2 / (2 * ν))
  have hHx : 0 < |H xc| := lt_of_lt_of_le (by positivity) hxc
  rw [abs_div, div_mul_eq_mul_div, div_le_iff₀ hHx]
  have e : Real.exp (a * y ^ 2 / (2 * ν)) * Real.exp (a / (2 * ν) * (xc ^ 2 - y ^ 2)) =
      Real.exp (a * xc ^ 2 / (2 * ν)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |H y| * Real.exp (a / (2 * ν) * (xc ^ 2 - y ^ 2))
      ≤ N * Real.exp (a * y ^ 2 / (2 * ν)) * Real.exp (a / (2 * ν) * (xc ^ 2 - y ^ 2)) :=
        mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
    _ = N * Real.exp (a * xc ^ 2 / (2 * ν)) := by rw [mul_assoc, e]
    _ = N ^ 2 * (Real.exp (a * xc ^ 2 / (2 * ν)) / N) := by field_simp
    _ ≤ N ^ 2 * |H xc| := mul_le_mul_of_nonneg_left hxc (by positivity)

/-- **Lemma `driftsourcev4:fuel`, the polynomial barrier operator.** For `w₀ = (1+x)²`,
`(κ - 𝒜_ν)w₀ = -2ν + 2ax(1+x) + κ(1+x)²`, with `𝒜_ν = ν∂² - ax∂`. -/
theorem w0_operator (ν a κ : ℝ) (x : ℝ) :
    odeOp ν (fun x => a * x) (fun _ => κ) (fun x => (1 + x) ^ 2) x =
      -2 * ν + 2 * a * x * (1 + x) + κ * (1 + x) ^ 2 := by
  have h1 : deriv (fun x : ℝ => (1 + x) ^ 2) = fun x => 2 * (1 + x) := by
    funext y
    have h : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + y)) y := by
      convert ((hasDerivAt_id' y).const_add 1).pow 2 using 1
      simp
    rw [h.deriv]
  have h2 : deriv (fun x : ℝ => 2 * (1 + x)) x = 2 := by
    have := ((hasDerivAt_id' x).const_add 1).const_mul 2
    rw [this.deriv]; ring
  unfold odeOp
  rw [h1, h2]
  ring

/-- **Lemma `driftsourcev4:fuel`, `(Re z - 𝒜_ν - μ + E)w₀ ≥ aw₀` on `x ≥ 2`** for
`Re z ≥ -a/32`, `μ ≤ a/32`, `E ≥ 0`, `ν ≤ 1`, `a ≥ 1`. -/
theorem w0_supersolution {a ν μ x E zr : ℝ} (ha : 1 ≤ a) (hν : ν ≤ 1) (hx : 2 ≤ x)
    (hz : -(a / 32) ≤ zr) (hμ : μ ≤ a / 32) (hE : 0 ≤ E) :
    a * (1 + x) ^ 2 ≤ -2 * ν + 2 * a * x * (1 + x) + (zr - μ + E) * (1 + x) ^ 2 := by
  have h1x : 3 ≤ 1 + x := by linarith
  have hk : -(a / 16) ≤ zr - μ + E := by linarith
  have h1 : -(a / 16) * (1 + x) ^ 2 ≤ (zr - μ + E) * (1 + x) ^ 2 :=
    mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have h2 : 2 * a * x * (1 + x) ≥ 4 / 3 * a * (1 + x) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a) (by linarith : (0 : ℝ) ≤ 1 + x))
      (by linarith : (0 : ℝ) ≤ x - 2)]
  have h3 : (1 + x) ^ 2 ≥ 9 := by nlinarith
  have h4 : 9 ≤ a * (1 + x) ^ 2 := by nlinarith
  linarith

/-- **Lemma `driftsourcev4:fuel`, the Gaussian barrier.** For `w_G = e^{3ax²/8}`,
`(Re z - 𝒜_ν - μ + E)w_G ≥ aw_G` on `x ≥ 2` when `Re z ≥ -a/32`, `μ ≤ a/32`, `E ≥ 0`,
`ν ≤ 1`, `a ≥ 3`. -/
theorem wG_supersolution {a ν μ x E zr : ℝ} (ha : 3 ≤ a) (hν : ν ≤ 1)
    (hx : 2 ≤ x) (hz : -(a / 32) ≤ zr) (hμ : μ ≤ a / 32) (hE : 0 ≤ E) :
    a * expSq (3 * a / 8) x ≤
      odeOp ν (fun x => a * x) (fun _ => zr - μ + E) (expSq (3 * a / 8)) x := by
  rw [odeOp_expSq]
  have hw := expSq_pos (3 * a / 8) x
  rw [mul_comm (a : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hw.le
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have hq : 0 ≤ 3 / 4 - 9 * ν / 16 := by linarith
  have h1 : 4 * a ^ 2 * (3 / 4 - 9 * ν / 16) ≤ a ^ 2 * x ^ 2 * (3 / 4 - 9 * ν / 16) := by
    have := mul_le_mul_of_nonneg_left hx2 (sq_nonneg a)
    nlinarith
  nlinarith

/-- **Lemma `driftsourcev4:fuel`, the exponential tail.** `∫_{x₊}^X e^{-k(x - x₊)}dx ≤ 1/k` for
`k > 0`. -/
theorem exp_tail_integral {k xp X : ℝ} (hk : 0 < k) :
    ∫ x in xp..X, Real.exp (-k * (x - xp)) ≤ 1 / k := by
  have hd : ∀ x, HasDerivAt (fun x => Real.exp (-k * (x - xp)) * (-1 / k))
      (Real.exp (-k * (x - xp))) x := by
    intro x
    have h := ((((hasDerivAt_id' x).sub_const xp).const_mul (-k)).exp).mul_const (-1 / k)
    convert h using 1
    rw [mul_one, mul_assoc, show -k * (-1 / k) = 1 by field_simp, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x => Real.exp (-k * (x - xp))).intervalIntegrable _ _)]
  have h0 : Real.exp (-k * (xp - xp)) = 1 := by simp
  rw [h0]
  have hpos := Real.exp_pos (-k * (X - xp))
  have : Real.exp (-k * (X - xp)) * (-1 / k) - 1 * (-1 / k) =
      (1 - Real.exp (-k * (X - xp))) / k := by ring
  rw [this, div_le_div_iff_of_pos_right hk]
  linarith

/-- **Lemma `driftsourcev4:fuel`, equation `driftsourcev4:columnmass`.** On the strip of length
`≤ N/P` the kernel is `≤ N/P` and `E ≤ CP²`; on the tail `[x₊, 2]` it is
`≤ (N/P)e^{-cP(x-x₊)}`. Then `∫_{x_c}^2 E|Φ| ≤ CN² + CN/c`. -/
theorem column_mass_bound {xc xp C N P c : ℝ} {Ef Φ : ℝ → ℝ} (hxc : xc ≤ xp) (hxp : xp ≤ 2)
    (hP : 0 < P) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 ≤ N) (hlen : xp - xc ≤ N / P)
    (hEf : Continuous Ef) (hΦ : Continuous Φ) (hE0 : ∀ x, 0 ≤ Ef x) (hE : ∀ x, Ef x ≤ C * P ^ 2)
    (hstrip : ∀ x ∈ Icc xc xp, |Φ x| ≤ N / P)
    (htail : ∀ x ∈ Icc xp 2, |Φ x| ≤ N / P * Real.exp (-(c * P) * (x - xp))) :
    ∫ x in xc..2, Ef x * |Φ x| ≤ C * N ^ 2 + C * N / c := by
  have hcont : Continuous fun x => Ef x * |Φ x| := hEf.mul (continuous_abs.comp hΦ)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable xc xp)
    (hcont.intervalIntegrable xp 2)]
  have s1 : ∫ x in xc..xp, Ef x * |Φ x| ≤ C * N ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := xc) (b := xp)
      (f := fun x => Ef x * |Φ x|) (C := C * P ^ 2 * (N / P)) (by
        intro x hx
        rw [uIoc_of_le hxc] at hx
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hE0 x)]
        exact mul_le_mul (hE x) (hstrip x ⟨hx.1.le, hx.2⟩) (abs_nonneg _) (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ xp - xc)] at h
    have h2 : C * P ^ 2 * (N / P) * (xp - xc) ≤ C * P ^ 2 * (N / P) * (N / P) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    have e : C * P ^ 2 * (N / P) * (N / P) = C * N ^ 2 := by field_simp
    linarith [le_abs_self (∫ x in xc..xp, Ef x * |Φ x|)]
  have s2 : ∫ x in xp..2, Ef x * |Φ x| ≤ C * N / c := by
    have hmono : ∫ x in xp..2, Ef x * |Φ x| ≤
        ∫ x in xp..2, C * P * N * Real.exp (-(c * P) * (x - xp)) := by
      refine intervalIntegral.integral_mono_on hxp (hcont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x =>
          C * P * N * Real.exp (-(c * P) * (x - xp))).intervalIntegrable _ _) fun x hx => ?_
      have := mul_le_mul (hE x) (htail x hx) (abs_nonneg _) (by positivity)
      calc Ef x * |Φ x| ≤ C * P ^ 2 * (N / P * Real.exp (-(c * P) * (x - xp))) := this
        _ = C * P * N * Real.exp (-(c * P) * (x - xp)) := by field_simp
    rw [intervalIntegral.integral_const_mul] at hmono
    have ht := exp_tail_integral (k := c * P) (xp := xp) (X := 2) (by positivity)
    have h3 : C * P * N * ∫ x in xp..2, Real.exp (-(c * P) * (x - xp)) ≤ C * P * N * (1 / (c * P)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have e : C * P * N * (1 / (c * P)) = C * N / c := by field_simp
    linarith
  linarith

/-- **Lemma `driftsourcev4:fuel`, the cold output interval.**
`∫_0^{x_c}E|Y| ≤ E_c(∫_0^{x_c}Y²m)^{1/2}(∫_0^{x_c}m⁻¹)^{1/2}` when `0 ≤ E ≤ E_c` there. -/
theorem cold_output_mass {xc Ec : ℝ} (hxc : 0 ≤ xc) {Ef Y m : ℝ → ℝ} (hEf : Continuous Ef)
    (hY : Continuous Y) (hm : Continuous m) (hm0 : ∀ x, 0 < m x)
    (hE0 : ∀ x ∈ Icc 0 xc, 0 ≤ Ef x) (hE : ∀ x ∈ Icc 0 xc, Ef x ≤ Ec) :
    (∫ x in (0 : ℝ)..xc, Ef x * |Y x|) ^ 2 ≤
      Ec ^ 2 * ((∫ x in (0 : ℝ)..xc, Y x ^ 2 * m x) * ∫ x in (0 : ℝ)..xc, (m x)⁻¹) := by
  have hEc : 0 ≤ Ec := le_trans (hE0 0 ⟨le_refl 0, hxc⟩) (hE 0 ⟨le_refl 0, hxc⟩)
  have hmono : ∫ x in (0 : ℝ)..xc, Ef x * |Y x| ≤ Ec * ∫ x in (0 : ℝ)..xc, |Y x| := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hxc
      ((hEf.mul (continuous_abs.comp hY)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_abs.comp hY)).intervalIntegrable _ _)
      fun x hx => mul_le_mul_of_nonneg_right (hE x hx) (abs_nonneg _)
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..xc, Ef x * |Y x| :=
    intervalIntegral.integral_nonneg hxc fun x hx => mul_nonneg (hE0 x hx) (abs_nonneg _)
  have hcs := interval_cs hxc (φ := fun x => |Y x|) (ψ := fun x => (m x)⁻¹) (w := m)
    (continuous_abs.comp hY).continuousOn
    ((hm.inv₀ fun x => (hm0 x).ne').continuousOn) hm.continuousOn fun x _ => (hm0 x).le
  have e1 : (fun x => |Y x| * (m x)⁻¹ * m x) = fun x => |Y x| := by
    funext x; field_simp [(hm0 x).ne']
  have e2 : (fun x => |Y x| ^ 2 * m x) = fun x => Y x ^ 2 * m x := by
    funext x; rw [sq_abs]
  have e3 : (fun x => ((m x)⁻¹) ^ 2 * m x) = fun x => (m x)⁻¹ := by
    funext x; field_simp [(hm0 x).ne']
  simp only [e1, e2, e3] at hcs
  have hI : 0 ≤ ∫ x in (0 : ℝ)..xc, |Y x| :=
    intervalIntegral.integral_nonneg hxc fun x _ => abs_nonneg _
  calc (∫ x in (0 : ℝ)..xc, Ef x * |Y x|) ^ 2 ≤ (Ec * ∫ x in (0 : ℝ)..xc, |Y x|) ^ 2 :=
        pow_le_pow_left₀ hnn hmono 2
    _ = Ec ^ 2 * (∫ x in (0 : ℝ)..xc, |Y x|) ^ 2 := by ring
    _ ≤ Ec ^ 2 * ((∫ x in (0 : ℝ)..xc, Y x ^ 2 * m x) * ∫ x in (0 : ℝ)..xc, (m x)⁻¹) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

/-! ### Theorem `driftsourcev4:theorem` -/

/-- **Theorem `driftsourcev4:theorem`, the reconstruction.** With
`v₀ = Γg_v + ν⁻¹ΓEY`, `u = Y - νΦ√rh`, `v = v₀ + 𝒦√rh` and local bounds
`|Y|, |Γg_v|, |ΓEY| ≤ A`, `|Φ√rh|, |𝒦√rh| ≤ C‖h‖`, `‖h‖ ≤ B`:
`|u| + |v| ≤ 2A + A/ν + (ν + 1)CB`. -/
theorem drift_reconstruction {u v Y Γgv ΓEY Φh Kh h ν A B C : ℝ} (hν : 0 < ν)
    (hu : u = Y - ν * Φh) (hv : v = Γgv + ν⁻¹ * ΓEY + Kh) (h1 : |Y| ≤ A) (h2 : |Γgv| ≤ A)
    (h3 : |ΓEY| ≤ A) (hh : h ≤ B) (hC : 0 ≤ C) (h5 : |Φh| ≤ C * h) (h6 : |Kh| ≤ C * h) :
    |u| + |v| ≤ 2 * A + A / ν + (ν + 1) * C * B := by
  have hCh : C * h ≤ C * B := mul_le_mul_of_nonneg_left hh hC
  have hu' : |u| ≤ A + ν * (C * h) := by
    rw [hu]
    calc |Y - ν * Φh| ≤ |Y| + |ν * Φh| := abs_sub _ _
      _ = |Y| + ν * |Φh| := by rw [abs_mul, abs_of_pos hν]
      _ ≤ A + ν * (C * h) := by
          have := mul_le_mul_of_nonneg_left h5 hν.le
          linarith
  have hv' : |v| ≤ A + ν⁻¹ * A + C * h := by
    rw [hv]
    have hνi : 0 < ν⁻¹ := inv_pos.mpr hν
    have a1 := abs_add_le (Γgv + ν⁻¹ * ΓEY) Kh
    have a2 := abs_add_le Γgv (ν⁻¹ * ΓEY)
    have a3 : |ν⁻¹ * ΓEY| ≤ ν⁻¹ * A := by
      rw [abs_mul, abs_of_pos hνi]; exact mul_le_mul_of_nonneg_left h3 hνi.le
    linarith
  have e : 2 * A + A / ν + (ν + 1) * C * B = (A + ν * (C * B)) + (A + ν⁻¹ * A + C * B) := by
    field_simp
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hCh hν.le
  linarith

/-- **Theorem `driftsourcev4:theorem`, the pin row.** If `|ℓU| ≤ (N/P)sup|U|` and
`sup_{I_M}|𝓡_Q(z)Dφ| ≤ N'`, then `|ℓ𝓡_Q(z)Dφ| ≤ NN'/P`. -/
theorem pin_reduced_row {ℓU N N' P S : ℝ} (hP : 0 < P) (hN : 0 ≤ N) (hℓ : |ℓU| ≤ N / P * S)
    (hS : S ≤ N') : |ℓU| ≤ N * N' / P := by
  have := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ N / P)
  calc |ℓU| ≤ N / P * S := hℓ
    _ ≤ N / P * N' := this
    _ = N * N' / P := by ring

end ThermoBlowup
