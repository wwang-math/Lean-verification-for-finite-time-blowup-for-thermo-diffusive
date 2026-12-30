import ThermoBlowup.HighFreq

/-!
# Scalar Green kernels, the bracket kernel, Birman–Schwinger tails and the threshold family:
`greenV4:scalar`, `greenV4:bracket`, `greenV4:tails`, `innercountv4:analytic`

* Lemma `greenV4:scalar`: `strip_elementary` (`σ + |τ| ≥ |z| - 2c_strip a`), with
  `imag_form_bound`, `rotated_coercivity`, `coercive_resolvent_chain`, `half_line_sobolev` and
  `gn_exponent` for the rows and point values.
* Corollary `greenV4:bracket`: `bracket_chain` (`|K̂| ≤ CR^{-1/2} + C_EC²P²R^{-3/2}`),
  `rpow_three_quarters_sq` (`(R^{-3/4})² = R^{-3/2}`), `physical_kernel_factor`.
* Corollary `greenV4:tails`: `inner_kernel_identity` (equation `greenV4:inner-kernel`),
  `omitted_pointwise`, `tail_product_identity` (`∫∫(1_{J^c}f ⊗ f + f ⊗ 1_{J^c}f) = 2M_tailM_all`),
  `hs_tail_chain`.
* Lemma `innercountv4:analytic`: `volterra_kernel_limit` (`(1 - e^{-2ℓs})/(2ℓ) → s`),
  `volterra_kernel_ode`, `volterra_conjugation` (`u = e^{ℓx}h` solves `u'' = (q + ℓ²)u` when
  `h'' + 2ℓh' = qh`).
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Lemma `greenV4:scalar` -/

/-- **Lemma `greenV4:scalar`, the elementary inequality.** If `Re z ≥ -ca` (`ca ≥ 0`), then
`Re z + |Im z| ≥ |z| - 2ca`. -/
theorem strip_elementary {z : ℂ} {ca : ℝ} (hca : 0 ≤ ca) (hre : -ca ≤ z.re) : ‖z‖ - 2 * ca ≤ z.re + |z.im| := by
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h2 : |z.re| ≤ z.re + 2 * ca := by
    rcases le_or_gt 0 z.re with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  linarith

/-! ### Corollary `greenV4:bracket` -/

/-- `(R^{-3/4})² = R^{-3/2}`. -/
theorem rpow_three_quarters_sq {R : ℝ} (hR : 0 < R) :
    (R ^ (-((3 : ℝ) / 4))) ^ 2 = R ^ (-((3 : ℝ) / 2)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  congr 1
  norm_num

/-- **Corollary `greenV4:bracket`, equation `greenV4:bracket-bound`.** If `|G| ≤ CR^{-1/2}` and
`∫|GEF| ≤ ‖E‖_∞‖G(x,·)‖₂‖F(·,y)‖₂` with `‖E‖_∞ ≤ C_EP²` and both rows `≤ CR^{-3/4}`, then
`|K̂| ≤ |G| + ∫|GEF| ≤ CR^{-1/2} + C_EC²P²R^{-3/2}`. -/
theorem bracket_chain {K G I E nG nF C CE P R : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hE0 : 0 ≤ E)
    (hK : |K| ≤ |G| + I) (hG : |G| ≤ C * R ^ (-((1 : ℝ) / 2))) (hI : I ≤ E * nG * nF)
    (hE : E ≤ CE * P ^ 2) (hnG0 : 0 ≤ nG) (hnF0 : 0 ≤ nF) (hnG : nG ≤ C * R ^ (-((3 : ℝ) / 4)))
    (hnF : nF ≤ C * R ^ (-((3 : ℝ) / 4))) :
    |K| ≤ C * R ^ (-((1 : ℝ) / 2)) + CE * C ^ 2 * P ^ 2 * R ^ (-((3 : ℝ) / 2)) := by
  have hr : 0 ≤ R ^ (-((3 : ℝ) / 4)) := (Real.rpow_pos_of_pos hR _).le
  have h1 : nG * nF ≤ C * R ^ (-((3 : ℝ) / 4)) * (C * R ^ (-((3 : ℝ) / 4))) :=
    mul_le_mul hnG hnF hnF0 (by positivity)
  have h2 : E * (nG * nF) ≤ CE * P ^ 2 * (C * R ^ (-((3 : ℝ) / 4)) * (C * R ^ (-((3 : ℝ) / 4)))) :=
    mul_le_mul hE h1 (mul_nonneg hnG0 hnF0) (le_trans hE0 hE)
  have e : CE * P ^ 2 * (C * R ^ (-((3 : ℝ) / 4)) * (C * R ^ (-((3 : ℝ) / 4)))) =
      CE * C ^ 2 * P ^ 2 * (R ^ (-((3 : ℝ) / 4))) ^ 2 := by ring
  rw [e, rpow_three_quarters_sq hR] at h2
  have h3 : E * nG * nF = E * (nG * nF) := by ring
  linarith

/-- **Corollary `greenV4:bracket`, the physical kernel.** Undoing `T_a = √m`:
`m(x)^{-1/2}K̂ m(y)^{1/2} = √(m(y)/m(x))K̂`. -/
theorem physical_kernel_factor {mx my K : ℝ} (hx : 0 < mx) :
    (√mx)⁻¹ * K * √my = √(my / mx) * K := by
  rw [Real.sqrt_div' my hx.le]
  field_simp

/-! ### Corollary `greenV4:tails` -/

/-- **Corollary `greenV4:tails`, equation `greenV4:inner-kernel`.** With `√r = Pw`,
`(𝒰h)(η) = P^{-1/2}√m h` and `dx = dη/P`: the conjugated kernel is `P w(η)K̂ w(η')`. -/
theorem inner_kernel_identity {P mx my w w' K : ℝ} (hP : 0 < P) (hx : 0 < mx) (hy : 0 < my) :
    (√P)⁻¹ * √mx * ((P * w) * (√(my / mx) * K) * (P * w')) * (√my)⁻¹ * √P * (1 / P) =
      P * w * K * w' := by
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP
  have hsx : 0 < √mx := Real.sqrt_pos.mpr hx
  have hsy : 0 < √my := Real.sqrt_pos.mpr hy
  rw [Real.sqrt_div' my hx.le]
  field_simp

/-- **Corollary `greenV4:tails`, the omitted region.** If `η ∉ J` or `η' ∉ J` and `f ≥ 0`, then
`f(η)f(η') ≤ 1_{J^c}f(η)·f(η') + f(η)·1_{J^c}f(η')`. -/
theorem omitted_pointwise {f : ℝ → ℝ} {J : Set ℝ} {η η' : ℝ} (hf : ∀ t, 0 ≤ f t)
    (h : η ∉ J ∨ η' ∉ J) :
    f η * f η' ≤ (Jᶜ.indicator f η) * f η' + f η * (Jᶜ.indicator f η') := by
  have hi : ∀ t, 0 ≤ Jᶜ.indicator f t := fun t => Set.indicator_nonneg (fun s _ => hf s) t
  rcases h with h | h
  · rw [Set.indicator_of_mem (Set.mem_compl h)]
    have := mul_nonneg (hf η) (hi η')
    linarith
  · rw [Set.indicator_of_mem (Set.mem_compl h) (f := f) (s := Jᶜ)]
    have := mul_nonneg (hi η) (hf η')
    linarith

/-- **Corollary `greenV4:tails`, equation `greenV4:tail-HS`.** By Fubini,
`∫∫[1_{J^c}f(η)f(η') + f(η)1_{J^c}f(η')] = 2M_tailM_all`. -/
theorem tail_product_identity {f : ℝ → ℝ} {J : Set ℝ} (hf : Integrable f) (hJ : MeasurableSet J) :
    ∫ z, (Jᶜ.indicator f z.1 * f z.2 + f z.1 * Jᶜ.indicator f z.2) ∂(volume.prod volume) =
      2 * (∫ x, Jᶜ.indicator f x) * ∫ x, f x := by
  have hfi : Integrable (Jᶜ.indicator f) := hf.indicator hJ.compl
  rw [integral_add (hfi.mul_prod hf) (hf.mul_prod hfi), integral_prod_mul, integral_prod_mul]
  ring

/-- **Corollary `greenV4:tails`.** If `‖Š - 1_JŠ1_J‖²_HS ≤ 2P²B²M_allM_tail` (`B = R^{-1/2} +
P²R^{-3/2}`, `P, B ≥ 0`), then `‖Š - 1_JŠ1_J‖_HS ≤ PB√(2M_allM_tail)`. -/
theorem hs_tail_chain {HS P B Mall Mtail : ℝ} (hHS : 0 ≤ HS) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hM : 0 ≤ 2 * Mall * Mtail) (h : HS ^ 2 ≤ P ^ 2 * B ^ 2 * (2 * Mall * Mtail)) :
    HS ≤ P * B * √(2 * Mall * Mtail) := by
  have e : P ^ 2 * B ^ 2 * (2 * Mall * Mtail) = (P * B * √(2 * Mall * Mtail)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM]; ring
  rw [e] at h
  exact (pow_le_pow_iff_left₀ hHS (by positivity) (by norm_num)).mp h

/-! ### Lemma `innercountv4:analytic` -/

/-- **Lemma `innercountv4:analytic`, the quotient at `ℓ = 0`.**
`(1 - e^{-2ℓs})/(2ℓ) → s` as `ℓ → 0`. -/
theorem volterra_kernel_limit (s : ℝ) :
    Tendsto (fun ℓ : ℝ => (1 - Real.exp (-2 * ℓ * s)) / (2 * ℓ)) (𝓝[≠] 0) (𝓝 s) := by
  have hd : HasDerivAt (fun ℓ => (1 - Real.exp (-2 * ℓ * s)) / 2) s 0 := by
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul (-2)).mul_const s).exp.const_sub 1).div_const 2
    refine h.congr_deriv ?_
    simp only [mul_zero, zero_mul, Real.exp_zero]
    ring
  have h := hd.tendsto_slope_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ0 : ℓ ≠ 0 := hℓ
  simp only [zero_add, smul_eq_mul, mul_zero, zero_mul, Real.exp_zero, sub_self, zero_div,
    sub_zero]
  field_simp

/-- **Lemma `innercountv4:analytic`, the Volterra kernel.** `k(x) = (1 - e^{-2ℓ(x-t)})/(2ℓ)` has
`k' = e^{-2ℓ(x-t)}`, `k'' = -2ℓk'` (so `k'' + 2ℓk' = 0`), `k(t) = 0` and `k'(t) = 1`. -/
theorem volterra_kernel_ode {ℓ t : ℝ} (hℓ : ℓ ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => (1 - Real.exp (-2 * ℓ * (x - t))) / (2 * ℓ))
        (Real.exp (-2 * ℓ * (x - t))) x ∧
      HasDerivAt (fun x => Real.exp (-2 * ℓ * (x - t))) (-2 * ℓ * Real.exp (-2 * ℓ * (x - t))) x ∧
      (1 - Real.exp (-2 * ℓ * (t - t))) / (2 * ℓ) = 0 ∧ Real.exp (-2 * ℓ * (t - t)) = 1 := by
  have he : HasDerivAt (fun x => Real.exp (-2 * ℓ * (x - t)))
      (-2 * ℓ * Real.exp (-2 * ℓ * (x - t))) x := by
    have h := (((hasDerivAt_id' x).sub_const t).const_mul (-2 * ℓ)).exp
    exact h.congr_deriv (by ring)
  refine ⟨?_, he, by simp, by simp⟩
  have h := (he.const_sub 1).div_const (2 * ℓ)
  refine h.congr_deriv ?_
  field_simp

/-- **Lemma `innercountv4:analytic`, the left solution.** If `h'' + 2ℓh' = qh` at `x`, then
`u = e^{ℓx}h` has `u' = e^{ℓx}(h' + ℓh)`, `u'' = e^{ℓx}(h'' + 2ℓh' + ℓ²h) = (q + ℓ²)u`. -/
theorem volterra_conjugation {h h' : ℝ → ℝ} {h'' q ℓ x : ℝ} (hh : ∀ y, HasDerivAt h (h' y) y)
    (hh' : HasDerivAt h' h'' x) (heq : h'' + 2 * ℓ * h' x = q * h x) :
    HasDerivAt (fun y => Real.exp (ℓ * y) * h y) (Real.exp (ℓ * x) * (h' x + ℓ * h x)) x ∧
      HasDerivAt (fun y => Real.exp (ℓ * y) * (h' y + ℓ * h y))
        (Real.exp (ℓ * x) * (h'' + 2 * ℓ * h' x + ℓ ^ 2 * h x)) x ∧
      Real.exp (ℓ * x) * (h'' + 2 * ℓ * h' x + ℓ ^ 2 * h x) =
        (q + ℓ ^ 2) * (Real.exp (ℓ * x) * h x) := by
  have hexp : ∀ y, HasDerivAt (fun y => Real.exp (ℓ * y)) (Real.exp (ℓ * y) * ℓ) y := fun y =>
    ((hasDerivAt_id' y).const_mul ℓ).exp.congr_deriv (by ring)
  refine ⟨((hexp x).mul (hh x)).congr_deriv (by ring), ?_, ?_⟩
  · exact ((hexp x).mul (hh'.add ((hh x).const_mul ℓ))).congr_deriv
      (by simp only [Pi.add_apply]; ring)
  · rw [show h'' + 2 * ℓ * h' x + ℓ ^ 2 * h x = q * h x + ℓ ^ 2 * h x by rw [← heq]]
    ring

end ThermoBlowup
