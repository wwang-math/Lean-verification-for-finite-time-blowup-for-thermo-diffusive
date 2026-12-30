import ThermoBlowup.GeomCentral

/-!
# Central spaces and the amplitude family: `centralspacev4:local`, `centralspacev4:hot`,
`centralspacev4:variation`, `ampv4:family`, `ampv4:theorem`, `ampadjv4:theorem`,
`ampoverlapv4:lemma`

* Lemma `centralspacev4:local`: `sqrt_weight_deriv` (`√m u' = (√m u)' + (ax/2)√m u`),
  `cold_square_integral`, `point_source_form`, `pocket_rows_bound`.
* Lemma `centralspacev4:hot`: `ft_operator_identity`
  (`(-ν∂² + ax∂ + E + λ - μ)(ft) = f{-νt'' + (ax - 2νf'/f)t' + λt}` from the profile equation),
  `quarter_power_derivs` (`t = (1+x)^{1/4}`: `t' = t/(4(1+x))`, `t'' < 0`), `ft_lower_bound`,
  `gauss_super_coeff`.
* Theorem `centralspacev4:variation`: `pochhammer_neg`, `pochhammer_pos` (the signs of the Kummer
  coefficients), `monotone_variation` (`∫|K'| = K(0) - K(x_c)` for decreasing `K`),
  `temp_flux_chain`.
* Lemma `ampv4:family`: `dilation_commutator` (`𝒜_d(Du) - D(𝒜_du) = 2du''`),
  `family_G_equation` (`𝓛G = (μȧ/a - μ̇)F₀`).
* Theorem `ampv4:theorem`: `amp_reconstruction` (`V = G - γλ_s⁻¹Π_sF₀ - γ𝒯F₀`),
  `amp_eigen_scale` (`|λ_amp| ≤ |γ|‖Π_ampF₀‖/‖V‖`).
* Theorem `ampadjv4:theorem`: `adjoint_decomposition_bound`.
* Lemma `ampoverlapv4:lemma`: `gaussian_core_integral` (`I₀ = √(πν/(2a))`), `overlap_weight_bound`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `centralspacev4:local` -/

/-- **Lemma `centralspacev4:local`, the physical derivative.** With `√m = e^{-ax²/4}`,
`√m u' = (√m u)' + (ax/2)√m u`. -/
theorem sqrt_weight_deriv {a x : ℝ} {u : ℝ → ℝ} {u' : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y => gw (a / 2) y * u y) (gw (a / 2) x * u' - a * x / 2 * (gw (a / 2) x * u x)) x := by
  exact ((hasDerivAt_gw (a / 2) x).mul hu).congr_deriv (by ring)

/-- **Lemma `centralspacev4:local`, the cold square integral.** If `B_c ≥ P^{L-1}/N`,
`e^{a(L-1/2)x_c²} ≤ NP^{2L-1}`, `P ≥ 1`, then `(N/P²)(1 + B_c^{-2}e^{a(L-1/2)x_c²}) ≤ (N + N⁴)/P`. -/
theorem cold_square_integral {N P Bc Ec L : ℝ} (hN : 0 < N) (hP : 1 ≤ P)
    (hB : P ^ (L - 1) / N ≤ Bc) (hE : Ec ≤ N * P ^ (2 * L - 1)) :
    N / P ^ 2 * (1 + Ec / Bc ^ 2) ≤ (N + N ^ 4) / P := by
  have hP0 : 0 < P := by linarith
  have hPL : 0 < P ^ (L - 1) := Real.rpow_pos_of_pos hP0 _
  have hB0 : 0 < Bc := lt_of_lt_of_le (by positivity) hB
  have hBsq : (P ^ (L - 1) / N) ^ 2 ≤ Bc ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
  have e1 : (P ^ (L - 1)) ^ 2 * P = P ^ (2 * L - 1) := by
    rw [← Real.rpow_natCast (P ^ (L - 1)) 2, ← Real.rpow_mul hP0.le,
      ← Real.rpow_add_one hP0.ne']
    congr 1
    push_cast
    ring
  have h1 : Ec / Bc ^ 2 ≤ N ^ 3 * P := by
    rw [div_le_iff₀ (by positivity)]
    calc Ec ≤ N * P ^ (2 * L - 1) := hE
      _ = N ^ 3 * P * (P ^ (L - 1) / N) ^ 2 := by rw [← e1]; field_simp
      _ ≤ N ^ 3 * P * Bc ^ 2 := mul_le_mul_of_nonneg_left hBsq (by positivity)
  calc N / P ^ 2 * (1 + Ec / Bc ^ 2) ≤ N / P ^ 2 * (1 + N ^ 3 * P) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = N / P ^ 2 + N ^ 4 / P := by field_simp
    _ ≤ N / P + N ^ 4 / P := by
        have : N / P ^ 2 ≤ N / P := by
          apply div_le_div_of_nonneg_left hN.le hP0
          nlinarith
        linarith
    _ = (N + N ^ 4) / P := by ring

/-- **Lemma `centralspacev4:local`, the point-source form.** If
`∫E|F|² ≤ |F(x,x)| + Ca∫|F|²` with `|F(x,x)| ≤ N/P` and `∫|F|² ≤ N/P`, then
`∫E|F|² ≤ (1 + Ca)N/P`. -/
theorem point_source_form {I0 Fxx I2 C a N P : ℝ} (hform : I0 ≤ |Fxx| + C * a * I2)
    (hF : |Fxx| ≤ N / P) (hI : I2 ≤ N / P) (hCa : 0 ≤ C * a) : I0 ≤ (1 + C * a) * (N / P) := by
  have := mul_le_mul_of_nonneg_left hI hCa
  nlinarith

/-- **Lemma `centralspacev4:local`, the pocket annulus.** If `ca²/P ≤ |z| ≤ N₁/P`, `a, P ≥ 1`,
then `√P + |z|⁻¹ + (P|z|²)⁻¹ ≤ (N₁ + 1 + 1/c)/|z|`. -/
theorem pocket_rows_bound {z a P c N₁ sP : ℝ} (hc : 0 < c) (ha : 1 ≤ a) (hP : 1 ≤ P)
    (hz1 : c * a ^ 2 / P ≤ z) (hz2 : z ≤ N₁ / P) (hsP : sP ^ 2 = P) (hsP0 : 0 ≤ sP) :
    sP + z⁻¹ + (P * z ^ 2)⁻¹ ≤ (N₁ + 1 + 1 / c) / z := by
  have hP0 : 0 < P := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz1
  have h1 : sP ≤ N₁ / z := by
    rw [le_div_iff₀ hz0]
    have hsP1 : 1 ≤ sP := by nlinarith
    calc sP * z ≤ sP * (N₁ / P) := mul_le_mul_of_nonneg_left hz2 hsP0
      _ = N₁ / sP := by rw [← hsP]; field_simp
      _ ≤ N₁ / 1 := by
          have hN : 0 ≤ N₁ := by
            have := le_trans hz1 hz2
            have h2 : 0 ≤ N₁ / P := le_trans hz0.le hz2
            exact (div_nonneg_iff.mp h2).elim (fun h => h.1) fun h => by linarith [h.2]
          exact div_le_div_of_nonneg_left hN zero_lt_one hsP1
      _ = N₁ := div_one _
  have h3 : (P * z ^ 2)⁻¹ ≤ 1 / c / z := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    rw [show (1 / c / z)⁻¹ = c * z by field_simp]
    have : c ≤ P * z := by
      have h5 := mul_le_mul_of_nonneg_left hz1 hP0.le
      rw [mul_div_cancel₀ _ hP0.ne'] at h5
      have ha2 : 1 ≤ a ^ 2 := by nlinarith
      have h6 : c ≤ c * a ^ 2 := le_mul_of_one_le_right hc.le ha2
      linarith
    calc c * z ≤ P * z * z := mul_le_mul_of_nonneg_right this hz0.le
      _ = P * z ^ 2 := by ring
  have e : (N₁ + 1 + 1 / c) / z = N₁ / z + z⁻¹ + 1 / c / z := by field_simp
  rw [e]
  linarith

/-! ### Lemma `centralspacev4:hot` -/

/-- **Lemma `centralspacev4:hot`, the fuel supersolution identity.** If
`νf'' - axf' = (E - μ)f` (`f ≠ 0`), then for `p = ft`
(`p' = f't + ft'`, `p'' = f''t + 2f't' + ft''`):
`-νp'' + axp' + (E + λ - μ)p = f(-νt'' + (ax - 2νf'/f)t' + λt)`. -/
theorem ft_operator_identity {ν a x f f' f'' t t' t'' E lam μ : ℝ} (hf : f ≠ 0)
    (hode : ν * f'' - a * x * f' = (E - μ) * f) :
    -ν * (f'' * t + 2 * f' * t' + f * t'') + a * x * (f' * t + f * t') + (E + lam - μ) * (f * t) =
      f * (-ν * t'' + (a * x - 2 * ν * (f' / f)) * t' + lam * t) := by
  have h : ν * f'' = a * x * f' + (E - μ) * f := by linarith
  have e : f * (f' / f) = f' := by field_simp
  rw [show f * (-ν * t'' + (a * x - 2 * ν * (f' / f)) * t' + lam * t) =
    -ν * f * t'' + a * x * f * t' - 2 * ν * (f * (f' / f)) * t' + lam * f * t by ring, e]
  linear_combination (-t) * h

/-- **Lemma `centralspacev4:hot`, the quarter power.** `t = (1+x)^{1/4}` has
`t' = t/(4(1+x))` and `t'' = -(3/16)(1+x)^{-7/4} < 0` on `x > -1`. -/
theorem quarter_power_derivs {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun y => (1 + y) ^ ((1 : ℝ) / 4)) ((1 + x) ^ ((1 : ℝ) / 4) / (4 * (1 + x))) x ∧
    HasDerivAt (fun y => (1 / 4 : ℝ) * (1 + y) ^ ((1 : ℝ) / 4 - 1))
      (-(3 / 16) * (1 + x) ^ ((1 : ℝ) / 4 - 2)) x ∧
    -(3 / 16 : ℝ) * (1 + x) ^ ((1 : ℝ) / 4 - 2) < 0 := by
  have h1x : 0 < 1 + x := by linarith
  have hb : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
  refine ⟨?_, ?_, ?_⟩
  · have h := hb.rpow_const (p := (1 : ℝ) / 4) (Or.inl h1x.ne')
    convert h using 1
    rw [Real.rpow_sub h1x, Real.rpow_one]
    field_simp
  · have h := (hb.rpow_const (p := (1 : ℝ) / 4 - 1) (Or.inl h1x.ne')).const_mul (1 / 4 : ℝ)
    convert h using 1
    rw [show (1 : ℝ) / 4 - 2 = (1 / 4 - 1) - 1 by norm_num]
    ring
  · have := Real.rpow_pos_of_pos h1x ((1 : ℝ) / 4 - 2)
    linarith

/-- **Lemma `centralspacev4:hot`, the lower bound.** If `t > 0`, `t' = t/(4(1+x))`, `t'' ≤ 0`,
`ρ ≤ μ/(ax)` (the power comparison `f'/f ≤ μ/(ax)`), `0 ≤ μ ≤ a/4`, `x ≥ 1`, `0 < ν ≤ 1`,
then `-νt'' + (ax - 2νρ)t' + λt ≥ (a/8 - 1/16 - |λ|)t`. -/
theorem ft_lower_bound {ν a x t t' t'' ρ μ lam : ℝ} (hν0 : 0 < ν) (hν : ν ≤ 1) (ha : 0 < a)
    (hx : 1 ≤ x) (ht : 0 < t) (ht' : t' = t / (4 * (1 + x))) (ht'' : t'' ≤ 0)
    (hρ : ρ ≤ μ / (a * x)) (hμ0 : 0 ≤ μ) (hμ : μ ≤ a / 4) :
    (a / 8 - 1 / 16 - |lam|) * t ≤ -ν * t'' + (a * x - 2 * ν * ρ) * t' + lam * t := by
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1 + x := by linarith
  have ht'0 : 0 ≤ t' := by rw [ht']; positivity
  have hνρ : -(2 * ν * ρ) ≥ -(2 * (μ / (a * x))) := by
    have h1 : ν * ρ ≤ ν * (μ / (a * x)) := mul_le_mul_of_nonneg_left hρ hν0.le
    have h2 : ν * (μ / (a * x)) ≤ μ / (a * x) := by
      have : 0 ≤ μ / (a * x) := by positivity
      nlinarith
    linarith
  have hkey1 : a * x * t' ≥ a / 8 * t := by
    rw [ht']
    rw [ge_iff_le, show a * x * (t / (4 * (1 + x))) = a * t * (x / (4 * (1 + x))) by ring]
    have : (1 : ℝ) / 8 ≤ x / (4 * (1 + x)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [mul_pos ha ht]
  have hkey2 : 2 * (μ / (a * x)) * t' ≤ 1 / 16 * t := by
    rw [ht']
    have hm : μ / (a * x) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hq : t / (4 * (1 + x)) ≤ t / 8 := by
      apply div_le_div_of_nonneg_left ht.le (by norm_num); linarith
    have hm0 : 0 ≤ μ / (a * x) := by positivity
    calc 2 * (μ / (a * x)) * (t / (4 * (1 + x))) ≤ 2 * (1 / 4) * (t / 8) := by
          apply mul_le_mul (by linarith) hq (by positivity) (by norm_num)
      _ = 1 / 16 * t := by ring
  have hlam : -|lam| * t ≤ lam * t := by
    have := neg_abs_le lam
    nlinarith
  have hνt : 0 ≤ -ν * t'' := by nlinarith
  have hsplit : (a * x - 2 * ν * ρ) * t' ≥ a * x * t' - 2 * (μ / (a * x)) * t' := by
    have h5 := mul_le_mul_of_nonneg_right (ge_iff_le.mp hνρ) ht'0
    linarith
  linarith

/-- **Lemma `centralspacev4:hot`, the Gaussian supersolution coefficient.** For `γ = 3a/8`,
`0 < ν ≤ 1`: `2γ(a - 2νγ)x² - 2νγ - 4νγμ/a - |λ| ≥ (3/16)a²x² - (3/4)a - (3/2)μ - |λ|`. -/
theorem gauss_super_coeff {a ν x μ lam : ℝ} (ha : 0 < a) (hν0 : 0 < ν) (hν : ν ≤ 1)
    (hμ : 0 ≤ μ) :
    3 / 16 * a ^ 2 * x ^ 2 - 3 / 4 * a - 3 / 2 * μ - |lam| ≤
      2 * (3 * a / 8) * (a - 2 * ν * (3 * a / 8)) * x ^ 2 - 2 * ν * (3 * a / 8) -
        4 * ν * (3 * a / 8) * μ / a - |lam| := by
  have e : 4 * ν * (3 * a / 8) * μ / a = 3 / 2 * ν * μ := by field_simp; ring
  rw [e]
  have h1 : 3 / 16 * a ^ 2 * x ^ 2 ≤ 2 * (3 * a / 8) * (a - 2 * ν * (3 * a / 8)) * x ^ 2 := by
    have : 3 / 16 * a ^ 2 ≤ 2 * (3 * a / 8) * (a - 2 * ν * (3 * a / 8)) := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg x)
  have h2 : 2 * ν * (3 * a / 8) ≤ 3 / 4 * a := by nlinarith
  have h3 : 3 / 2 * ν * μ ≤ 3 / 2 * μ := by nlinarith
  linarith

/-! ### Theorem `centralspacev4:variation` -/

/-- **Theorem `centralspacev4:variation`, the weak Kummer series.** For `-1 < b < 0` and
`n ≥ 1`, `(b)_n = ∏_{k<n}(b + k) < 0`: every nonconstant coefficient of `M(b, 1/2, s)` is
negative. -/
theorem pochhammer_neg {b : ℝ} (hb0 : -1 < b) (hb : b < 0) :
    ∀ n : ℕ, 1 ≤ n → ∏ k ∈ Finset.range n, (b + k) < 0 := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.prod_range_succ]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp; exact hb
    · have h1 := ih h
      have h2 : 0 < b + m := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast h
        linarith
      exact mul_neg_of_neg_of_pos h1 h2

/-- **Theorem `centralspacev4:variation`, the amplitude Kummer series.** For `b > 0`,
`(b)_n > 0`: every coefficient of `M(b, 1/2, s)` is positive. -/
theorem pochhammer_pos {b : ℝ} (hb : 0 < b) : ∀ n : ℕ, 0 < ∏ k ∈ Finset.range n, (b + k) := by
  intro n
  apply Finset.prod_pos
  intro k _
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- **Theorem `centralspacev4:variation`, monotone variation.** If `K' ≤ 0` on `[0, x_c]` (with
`K'` continuous), then `∫_0^{x_c}|K'| = K(0) - K(x_c)`. -/
theorem monotone_variation {xc : ℝ} (hxc : 0 ≤ xc) {K K' : ℝ → ℝ}
    (hK : ∀ x, HasDerivAt K (K' x) x) (hc : Continuous K') (hneg : ∀ x ∈ Icc 0 xc, K' x ≤ 0) :
    ∫ x in (0 : ℝ)..xc, |K' x| = K 0 - K xc := by
  have e : ∫ x in (0 : ℝ)..xc, |K' x| = ∫ x in (0 : ℝ)..xc, -K' x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hxc] at hx
    exact abs_of_nonpos (hneg x hx)
  rw [e, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hK x) (hc.intervalIntegrable _ _)]
  ring

/-- **Theorem `centralspacev4:variation`, equation `centralspacev4:tempTV` on the cold interval.**
If `|mv'| ≤ N(|λ| + E_cP)` on `[0, x_c]` with `|λ| ≤ N/P`, `E_cP ≤ 1/P` and `x_c ≤ 1`, then
`∫_0^{x_c}xm|v'| ≤ 2N²/P` for `N ≥ 1`. -/
theorem temp_flux_chain {xc N lam EcP P : ℝ} {mv : ℝ → ℝ} (hxc0 : 0 ≤ xc) (hxc : xc ≤ 1)
    (hP : 0 < P) (hN : 1 ≤ N) (hmv : ∀ x ∈ Icc 0 xc, |mv x| ≤ N * (|lam| + EcP))
    (hlam : |lam| ≤ N / P) (hE : EcP ≤ 1 / P) (hcont : Continuous mv) :
    ∫ x in (0 : ℝ)..xc, x * |mv x| ≤ 2 * N ^ 2 / P := by
  have hb : ∀ x ∈ Icc 0 xc, x * |mv x| ≤ 2 * N ^ 2 / P := by
    intro x hx
    have h1 : |mv x| ≤ N * (N / P + 1 / P) := le_trans (hmv x hx)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h2 : N * (N / P + 1 / P) ≤ 2 * N ^ 2 / P := by
      rw [show N * (N / P + 1 / P) = (N ^ 2 + N) / P by field_simp]
      apply div_le_div_of_nonneg_right _ hP.le
      nlinarith
    have hx1 : x ≤ 1 := hx.2.trans hxc
    calc x * |mv x| ≤ 1 * |mv x| := mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
      _ ≤ 2 * N ^ 2 / P := by rw [one_mul]; linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) hxc0
    ((continuous_id.mul (continuous_abs.comp hcont)).intervalIntegrable 0 xc)
    ((by fun_prop : Continuous fun _ : ℝ => 2 * N ^ 2 / P).intervalIntegrable 0 xc) hb
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  have hpos : 0 ≤ 2 * N ^ 2 / P := by positivity
  calc ∫ x in (0 : ℝ)..xc, x * |mv x| ≤ xc * (2 * N ^ 2 / P) := h
    _ ≤ 1 * (2 * N ^ 2 / P) := mul_le_mul_of_nonneg_right hxc hpos
    _ = 2 * N ^ 2 / P := one_mul _

/-! ### Lemma `ampv4:family` -/

/-- **Lemma `ampv4:family`, the dilation commutator.** For `𝒜_d = d∂² - ax∂` and `D = x∂`,
`𝒜_d(Du) - D(𝒜_du) = 2du''` (pointwise, with `u', u'', u'''` the derivatives at `x`). -/
theorem dilation_commutator (d a x u' u'' u''' : ℝ) :
    (d * (2 * u'' + x * u''') - a * x * (u' + x * u'')) - x * (d * u''' - a * u' - a * x * u'') =
      2 * d * u'' := by ring

/-- **Lemma `ampv4:family`, equation `ampv4:identities`.** If `𝓛Ṡ = -ȧF_a - μ̇F₀`,
`𝓛F_a = 2aF_a + 2μF₀` and `G = Ṡ + (ȧ/2a)F_a`, then `𝓛G = (μȧ/a - μ̇)F₀`. -/
theorem family_G_equation {X : Type*} [AddCommGroup X] [Module ℝ X] (L : X →ₗ[ℝ] X)
    {Sd Fa F0 G : X} {a ad μ μd : ℝ} (ha : a ≠ 0) (hS : L Sd = -(ad • Fa) - μd • F0)
    (hF : L Fa = (2 * a) • Fa + (2 * μ) • F0) (hG : G = Sd + (ad / (2 * a)) • Fa) :
    L G = (μ * ad / a - μd) • F0 := by
  rw [hG, map_add, map_smul, hS, hF, smul_add, smul_smul, smul_smul]
  have e1 : ad / (2 * a) * (2 * a) = ad := by field_simp
  have e2 : ad / (2 * a) * (2 * μ) = μ * ad / a := by field_simp
  rw [e1, e2, sub_smul]
  abel

/-! ### Theorem `ampv4:theorem` -/

/-- **Theorem `ampv4:theorem`, equation `ampv4:reconstruction`.** If `𝓛G = γF₀`,
`I = Π_s + Π_amp + Q`, `Q = 𝒯𝓛`, `Π_s𝓛 = λ_sΠ_s` (`λ_s ≠ 0`), then
`Π_ampG = G - γλ_s⁻¹Π_sF₀ - γ𝒯F₀`. -/
theorem amp_reconstruction {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L Ps Pa Q T : X →ₗ[ℝ] X) {G F0 : X} {γ ls : ℝ} (hls : ls ≠ 0) (hLG : L G = γ • F0)
    (hsum : ∀ x, Ps x + Pa x + Q x = x) (hQ : ∀ x, Q x = T (L x))
    (hsL : ∀ x, Ps (L x) = ls • Ps x) :
    Pa G = G - (γ / ls) • Ps F0 - γ • T F0 := by
  have h1 : Ps G = (γ / ls) • Ps F0 := by
    have := hsL G
    rw [hLG, map_smul] at this
    rw [div_eq_inv_mul, mul_smul, this, smul_smul, inv_mul_cancel₀ hls, one_smul]
  have h2 : Q G = γ • T F0 := by rw [hQ, hLG, map_smul]
  have h3 := hsum G
  have h4 : Pa G = G - Ps G - Q G := by
    calc Pa G = (Ps G + Pa G + Q G) - Ps G - Q G := by abel
      _ = G - Ps G - Q G := by rw [h3]
  rw [h4, h1, h2]

/-- **Theorem `ampv4:theorem`, equation `ampv4:scale`.** If `λV = γ·Π_ampF₀` with
`‖V‖ ≥ β/N > 0`, `|γ| ≤ Cμ`, `‖Π_ampF₀‖ ≤ βN`, then `|λ| ≤ CN²μ`. -/
theorem amp_eigen_scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V PF : X}
    {lam γ β N C μ : ℝ} (hβ : 0 < β) (hN : 0 < N) (heq : lam • V = γ • PF)
    (hV : β / N ≤ ‖V‖) (hγ : |γ| ≤ C * μ) (hPF : ‖PF‖ ≤ β * N) : |lam| ≤ C * N ^ 2 * μ := by
  have h1 : |lam| * ‖V‖ = |γ| * ‖PF‖ := by
    have := congrArg norm heq
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
  have hV0 : 0 < ‖V‖ := lt_of_lt_of_le (by positivity) hV
  have hCμ : 0 ≤ C * μ := le_trans (abs_nonneg _) hγ
  have h2 : |γ| * ‖PF‖ ≤ C * μ * (β * N) := mul_le_mul hγ hPF (norm_nonneg _) hCμ
  have h3 : |lam| * (β / N) ≤ |lam| * ‖V‖ := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have h4 : |lam| * (β / N) ≤ C * μ * (β * N) := by linarith
  have e : C * μ * (β * N) = C * N ^ 2 * μ * (β / N) := by field_simp
  rw [e] at h4
  exact le_of_mul_le_mul_right h4 (by positivity)

/-! ### Theorem `ampadjv4:theorem` -/

/-- **Theorem `ampadjv4:theorem`, the remainder.** If `J = ψ - cH₀` and the regional bounds
`|J_u| ≤ Nμ/m` (cold), `|ψ_v| ≤ NμP` (cold), `|J| ≤ NμP(1+x)` (hot) hold, then at each point the
remainder is bounded by the largest regional envelope. -/
theorem adjoint_decomposition_bound {Ju Jv m N μ P x : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hJu : |Ju| ≤ N * μ / m) (hJv : |Jv| ≤ N * μ * P) (hP : 1 ≤ P) (hx : 0 ≤ x)
    (hNμ : 0 ≤ N * μ) :
    |Ju| + |Jv| ≤ N * μ * P * (1 + x) / m * 2 := by
  have h1 : N * μ / m ≤ N * μ * P * (1 + x) / m := by
    apply div_le_div_of_nonneg_right _ hm.le
    have : 1 ≤ P * (1 + x) := by nlinarith
    nlinarith
  have h2 : N * μ * P ≤ N * μ * P * (1 + x) / m := by
    rw [le_div_iff₀ hm]
    have hNP : 0 ≤ N * μ * P := by positivity
    have : m ≤ 1 + x := by linarith
    nlinarith
  have e : N * μ * P * (1 + x) / m * 2 = N * μ * P * (1 + x) / m + N * μ * P * (1 + x) / m := by
    ring
  linarith

/-! ### Lemma `ampoverlapv4:lemma` -/

/-- **Lemma `ampoverlapv4:lemma`, equation `ampoverlapv4:overlap`.**
`I₀ = ∫_0^∞e^{-ax²/(2ν)}dx = √(πν/(2a))`. -/
theorem gaussian_core_integral {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(a / (2 * ν)) * x ^ 2) = √(π * ν / (2 * a)) := by
  rw [integral_gaussian_Ioi]
  have h1 : π / (a / (2 * ν)) = 4 * (π * ν / (2 * a)) := by field_simp; ring
  rw [h1, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  ring

/-- **Lemma `ampoverlapv4:lemma`, the cold weight.** If `μ²e^{2s}m ≤ Ne^{-a/2}` and
`e^{-a/2} ≤ N/P`, then `μ²e^{2s}m ≤ N²/P`. -/
theorem overlap_weight_bound {w N A P : ℝ} (hN : 0 ≤ N) (hw : w ≤ N * A) (hA : A ≤ N / P) :
    w ≤ N ^ 2 / P := by
  have := mul_le_mul_of_nonneg_left hA hN
  calc w ≤ N * A := hw
    _ ≤ N * (N / P) := this
    _ = N ^ 2 / P := by ring

end ThermoBlowup
