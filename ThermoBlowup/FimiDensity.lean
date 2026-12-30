import ThermoBlowup.FimiPin

/-!
# The burning density, the `F_a` row and the interior estimate: `fimiv7:burningdensity`,
`fimiv7:Farow`, `fimiv7:interior`

* Theorem `fimiv7:burningdensity`: `burning_decomposition` (the exact decomposition of
  `(f + u)e^{v+Q} - f - u - fv`), `abs_exp_sub_one_le_mul_exp` (`|e^v - 1| ≤ |v|e^{|v|}`),
  `abs_exp_sub_one_sub_le` (`|e^v - 1 - v| ≤ v²e^{|v|}`), `exp_sub_one_le_mul_exp`
  (`0 ≤ e^Q - 1 ≤ Qe^Q`), `QB_nonneg`, `QB_hasDerivAt`, `rpow_sub_rpow_le_mul`
  (`x^ρ - y^ρ ≤ ρx^{ρ-1}(x - y)`), `coarse_fuel_chain`, `strip_weight_chain`,
  `gaussian_flux_tail` (`∫_b^∞ xe^{-cx²} = e^{-cb²}/(2c)`).
* Lemma `fimiv7:Farow`: `Fa_source_identity` (`𝒜F_a = 2aF_a + D_F`), `Fa_resolvent`
  (equation `fimiv7:Faresolvent`), `Fa_partial_fractions`, `Fa_W_moment`, `Fa_kprime_moment`.
* Theorem `fimiv7:interior`: `A5_cancellation`, `C2_difference`, `delta_moment_chain`,
  `interior_sum`, `theta_tendsto_zero`.
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Theorem `fimiv7:burningdensity` -/

/-- **Theorem `fimiv7:burningdensity`, the exact decomposition.**
`(f + u)e^{v+Q} - f - u - fv = u(e^v - 1) + f(e^v - 1 - v) + (f + u)e^v(e^Q - 1)`. -/
theorem burning_decomposition (f u v Q : ℝ) :
    (f + u) * Real.exp (v + Q) - f - u - f * v =
      u * (Real.exp v - 1) + f * (Real.exp v - 1 - v) +
        (f + u) * Real.exp v * (Real.exp Q - 1) := by
  rw [Real.exp_add]; ring

/-- `e^v - 1 ≤ ve^v` for every `v`. -/
theorem exp_sub_one_le_mul_exp (v : ℝ) : Real.exp v - 1 ≤ v * Real.exp v := by
  have h1 := Real.add_one_le_exp (-v)
  have hmul : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos v
  nlinarith

/-- **Theorem `fimiv7:burningdensity`, first-order Taylor bound.** `|e^v - 1| ≤ |v|e^{|v|}`. -/
theorem abs_exp_sub_one_le_mul_exp (v : ℝ) : |Real.exp v - 1| ≤ |v| * Real.exp |v| := by
  rcases le_or_gt 0 v with hv | hv
  · have h1 : 0 ≤ Real.exp v - 1 := by linarith [Real.add_one_le_exp v]
    rw [abs_of_nonneg h1, abs_of_nonneg hv]
    exact exp_sub_one_le_mul_exp v
  · have he : Real.exp v ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hv.le
    rw [abs_of_nonpos (by linarith), abs_of_neg hv]
    have h3 : 1 ≤ Real.exp (-v) := Real.one_le_exp (by linarith)
    have h4 : 0 ≤ -v * (Real.exp (-v) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith [Real.add_one_le_exp v]

/-- **Theorem `fimiv7:burningdensity`, second-order Taylor bound.**
`0 ≤ e^v - 1 - v ≤ v²e^{|v|}`. -/
theorem abs_exp_sub_one_sub_le (v : ℝ) : |Real.exp v - 1 - v| ≤ v ^ 2 * Real.exp |v| := by
  have h0 : 0 ≤ Real.exp v - 1 - v := by linarith [Real.add_one_le_exp v]
  rw [abs_of_nonneg h0]
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    have h2 := exp_sub_one_le_mul_exp v
    have h3 : Real.exp v - 1 - v ≤ v * (Real.exp v - 1) := by nlinarith
    have h4 : v * (Real.exp v - 1) ≤ v * (v * Real.exp v) := mul_le_mul_of_nonneg_left h2 hv
    nlinarith
  · rw [abs_of_neg hv]
    have hw : 0 < -v := by linarith
    have h1 : Real.exp v * (1 + -v) ≤ 1 := by
      have := Real.add_one_le_exp (-v)
      have hmul : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos v]
    have h2 : Real.exp v - 1 - v ≤ -v * (1 - Real.exp v) := by nlinarith
    have h3 : 1 - Real.exp v ≤ -v := by linarith [Real.add_one_le_exp v]
    have h4 : -v * (1 - Real.exp v) ≤ -v * -v := mul_le_mul_of_nonneg_left h3 hw.le
    have h5 : 1 ≤ Real.exp (-v) := Real.one_le_exp hw.le
    have h6 : v ^ 2 ≤ v ^ 2 * Real.exp (-v) := le_mul_of_one_le_right (sq_nonneg v) h5
    nlinarith

/-- **Theorem `fimiv7:burningdensity`.** For `Q ≥ 0`: `0 ≤ e^Q - 1 ≤ Qe^Q`. -/
theorem exp_sub_one_bounds {Q : ℝ} (hQ : 0 ≤ Q) :
    0 ≤ Real.exp Q - 1 ∧ Real.exp Q - 1 ≤ Q * Real.exp Q :=
  ⟨by linarith [Real.add_one_le_exp Q], exp_sub_one_le_mul_exp Q⟩

/-- **Theorem `fimiv7:burningdensity`, `Q_B ≥ 0`.** For `B > 0`, `ρ ≥ 1` and `z ≥ -ρB`:
`Q_B(z) = B[(1 + z/(ρB))^ρ - 1] - z ≥ 0` (Bernoulli). -/
theorem QB_nonneg {B ρ z : ℝ} (hB : 0 < B) (hρ : 1 ≤ ρ) (hz : -(ρ * B) ≤ z) :
    0 ≤ B * ((1 + z / (ρ * B)) ^ ρ - 1) - z := by
  have hρB : 0 < ρ * B := mul_pos (by linarith) hB
  have hs : -1 ≤ z / (ρ * B) := by rw [le_div_iff₀ hρB]; linarith
  have h := one_add_mul_self_le_rpow_one_add hs hρ
  have e : ρ * (z / (ρ * B)) = z / B := by field_simp
  rw [e] at h
  have h2 : z / B ≤ (1 + z / (ρ * B)) ^ ρ - 1 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hB.le
  have e2 : B * (z / B) = z := by field_simp
  linarith

/-- **Theorem `fimiv7:burningdensity`, `Q_B'(z) = (1 + z/(ρB))^{ρ-1} - 1`.** -/
theorem QB_hasDerivAt {B ρ z : ℝ} (hB : 0 < B) (hρ : 1 ≤ ρ) :
    HasDerivAt (fun z => B * ((1 + z / (ρ * B)) ^ ρ - 1) - z)
      ((1 + z / (ρ * B)) ^ (ρ - 1) - 1) z := by
  have hρB : ρ * B ≠ 0 := (mul_pos (by linarith) hB).ne'
  have h1 : HasDerivAt (fun z => 1 + z / (ρ * B)) (1 / (ρ * B)) z :=
    ((hasDerivAt_id z).div_const (ρ * B)).const_add 1
  have h2 := h1.rpow_const (p := ρ) (Or.inr hρ)
  have hcoef : B * (1 / (ρ * B) * ρ) = 1 := by field_simp
  refine (((h2.sub_const 1).const_mul B).sub (hasDerivAt_id' z)).congr_deriv ?_
  linear_combination ((1 + z / (ρ * B)) ^ (ρ - 1)) * hcoef

/-- **Theorem `fimiv7:burningdensity`, the hot exponent.** For `0 < y ≤ x` and `ρ ≥ 1`:
`x^ρ - y^ρ ≤ ρx^{ρ-1}(x - y)`. -/
theorem rpow_sub_rpow_le_mul {x y ρ : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hρ : 1 ≤ ρ) :
    x ^ ρ - y ^ ρ ≤ ρ * x ^ (ρ - 1) * (x - y) := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have hs : -1 ≤ (y - x) / x := by rw [le_div_iff₀ hx]; linarith
  have h := one_add_mul_self_le_rpow_one_add hs hρ
  have e1 : 1 + (y - x) / x = y / x := by rw [sub_div, div_self hx.ne']; ring
  rw [e1, Real.div_rpow hy.le hx.le] at h
  have hxρ : 0 < x ^ ρ := Real.rpow_pos_of_pos hx ρ
  rw [le_div_iff₀ hxρ] at h
  rw [Real.rpow_sub_one hx.ne']
  have e3 : (1 + ρ * ((y - x) / x)) * x ^ ρ = x ^ ρ - ρ * (x ^ ρ / x) * (x - y) := by ring
  linarith

/-- **Theorem `fimiv7:burningdensity`, the coarse cold fuel.** From
`|u| ≤ NΔ + NμPΔ·I` with `I ≤ NP^L` and `μP^L ≤ M`: `|u| ≤ (N + N²M)PΔ` for `P ≥ 1`. -/
theorem coarse_fuel_chain {u0 N μ P Δ I M PL : ℝ} (hP : 1 ≤ P) (hN : 0 ≤ N) (hΔ : 0 ≤ Δ)
    (hμ : 0 ≤ μ) (hu : u0 ≤ N * Δ + N * μ * P * Δ * I) (hI : I ≤ N * PL) (hμPL : μ * PL ≤ M) :
    u0 ≤ (N + N ^ 2 * M) * P * Δ := by
  have hP0 : 0 ≤ P := by linarith
  have h1 : N * μ * P * Δ * I ≤ N * μ * P * Δ * (N * PL) :=
    mul_le_mul_of_nonneg_left hI (by positivity)
  have h2 : N ^ 2 * P * Δ * (μ * PL) ≤ N ^ 2 * P * Δ * M :=
    mul_le_mul_of_nonneg_left hμPL (by positivity)
  have h3 : N * Δ ≤ N * Δ * P := le_mul_of_one_le_right (by positivity) hP
  nlinarith

/-- **Theorem `fimiv7:burningdensity`, the strip weight.** `E ≤ CP²`, `m ≤ N/P` and length
`≤ N/P` give `len·Em ≤ CN²`. -/
theorem strip_weight_chain {E m len C N P : ℝ} (hP : 0 < P) (hE0 : 0 ≤ E) (hm0 : 0 ≤ m)
    (hE : E ≤ C * P ^ 2) (hm : m ≤ N / P) (hlen : len ≤ N / P) :
    len * (E * m) ≤ C * N ^ 2 := by
  have hN : 0 ≤ N / P := le_trans hm0 hm
  have h1 : E * m ≤ C * P ^ 2 * (N / P) := mul_le_mul hE hm hm0 (le_trans hE0 hE)
  have h2 : len * (E * m) ≤ N / P * (C * P ^ 2 * (N / P)) :=
    mul_le_mul hlen h1 (mul_nonneg hE0 hm0) hN
  calc len * (E * m) ≤ N / P * (C * P ^ 2 * (N / P)) := h2
    _ = C * N ^ 2 := by field_simp

/-- **Theorem `fimiv7:burningdensity`, the hot Gaussian flux.**
`∫_b^∞ x e^{-cx²}dx = e^{-cb²}/(2c)`; with `c = a/2` this is `m(b)/a`. -/
theorem gaussian_flux_tail {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∫ y in Ioi b, y * Real.exp (-c * y ^ 2) = Real.exp (-c * b ^ 2) / (2 * c) := by
  have hderiv : ∀ t ∈ Ici b, HasDerivAt (fun t => -Real.exp (-c * t ^ 2) / (2 * c))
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
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_mul_exp_neg_mul_sq hc).integrableOn hlim]
  ring

/-! ### Lemma `fimiv7:Farow` -/

section Farow

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Lemma `fimiv7:Farow`, `𝒜F_a = 2aF_a + D_F`.** If `𝓛F_a = 2aF_a + 2μF₀`, `𝓛φᵢ = λᵢφᵢ`,
`ΠF_a = Σdᵢφᵢ` and `𝒜 = 𝓛Q - aΠ` with `Q = I - Π`, then
`𝒜F_a = 2aF_a + (2μF₀ - Σ(λᵢ + a)dᵢφᵢ)`. -/
theorem Fa_source_identity (L Pi : X →ₗ[ℝ] X) {ι : Type*} (s : Finset ι) (φ : ι → X)
    (lam d : ι → ℝ) {Fa F0 : X} {a μ : ℝ} (hL : L Fa = (2 * a) • Fa + (2 * μ) • F0)
    (hφ : ∀ i, L (φ i) = lam i • φ i) (hPi : Pi Fa = ∑ i ∈ s, d i • φ i) :
    L (Fa - Pi Fa) - a • Pi Fa =
      (2 * a) • Fa + ((2 * μ) • F0 - ∑ i ∈ s, ((lam i + a) * d i) • φ i) := by
  rw [map_sub, hPi, map_sum, hL]
  simp only [map_smul, hφ, smul_smul, Finset.smul_sum]
  have h : ∑ i ∈ s, ((lam i + a) * d i) • φ i =
      ∑ i ∈ s, (d i * lam i) • φ i + ∑ i ∈ s, (a * d i) • φ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]; congr 1; ring
  rw [h]
  abel

/-- **Lemma `fimiv7:Farow`, equation `fimiv7:Faresolvent`.** If `R` inverts `z - 𝒜` on the left
and `𝒜F = 2aF + D` with `z ≠ 2a`, then `RF = (z - 2a)⁻¹(F + RD)`. -/
theorem Fa_resolvent {R A : X →ₗ[ℝ] X} {F D : X} {z a : ℝ} (hz : z - 2 * a ≠ 0)
    (hinv : ∀ x, R (z • x - A x) = x) (hA : A F = (2 * a) • F + D) :
    R F = (z - 2 * a)⁻¹ • (F + R D) := by
  have h := hinv F
  have e : z • F - A F = (z - 2 * a) • F - D := by rw [hA, sub_smul]; abel
  rw [e, map_sub, map_smul] at h
  have h2 : (z - 2 * a) • R F = F + R D := sub_eq_iff_eq_add.mp h
  rw [← h2, smul_smul, inv_mul_cancel₀ hz, one_smul]

end Farow

/-- **Lemma `fimiv7:Farow`, the partial fractions of equation `fimiv7:Famultipliers`.** -/
theorem Fa_partial_fractions {z P a : ℂ} (h1 : z + P ≠ 0) (h2 : z - 2 * a ≠ 0)
    (h3 : P + 2 * a ≠ 0) :
    z / ((z + P) * (z - 2 * a)) =
        2 * a / (P + 2 * a) * (1 / (z - 2 * a)) + P / (P + 2 * a) * (1 / (z + P)) ∧
      z * P / ((z + P) * (z - 2 * a)) =
        P / (P + 2 * a) * (2 * a / (z - 2 * a) + P / (z + P)) ∧
      P / ((z + P) * (z - 2 * a)) = P / (P + 2 * a) * (1 / (z - 2 * a) - 1 / (z + P)) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Lemma `fimiv7:Farow`, the `W` moments.** For `0 < a ≤ P`:
`NP[(2a/P)N_q/a^{q+1} + N_q/P^{q+1}] ≤ 3NN_q/a^q`. -/
theorem Fa_W_moment {N Nq P a : ℝ} (q : ℕ) (ha : 0 < a) (haP : a ≤ P) (hN : 0 ≤ N)
    (hNq : 0 ≤ Nq) :
    N * P * (2 * a / P * (Nq / a ^ (q + 1)) + Nq / P ^ (q + 1)) ≤ 3 * N * Nq / a ^ q := by
  have hP : 0 < P := lt_of_lt_of_le ha haP
  have e1 : N * P * (2 * a / P * (Nq / a ^ (q + 1))) = 2 * (N * Nq / a ^ q) := by
    rw [pow_succ]; field_simp
  have e2 : N * P * (Nq / P ^ (q + 1)) = N * Nq / P ^ q := by
    rw [pow_succ]; field_simp
  have b : N * Nq / P ^ q ≤ N * Nq / a ^ q :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le haP q)
  have e3 : 3 * N * Nq / a ^ q = 3 * (N * Nq / a ^ q) := by ring
  rw [mul_add, e1, e2, e3]
  linarith

/-- **Lemma `fimiv7:Farow`, the `k'` moments.** For `0 < a ≤ P`:
`2aN_q/a^{q+1} + PN_q/P^{q+1} ≤ 3N_q/a^q`. -/
theorem Fa_kprime_moment {Nq P a : ℝ} (q : ℕ) (ha : 0 < a) (haP : a ≤ P) (hNq : 0 ≤ Nq) :
    2 * a * (Nq / a ^ (q + 1)) + P * (Nq / P ^ (q + 1)) ≤ 3 * Nq / a ^ q := by
  have hP : 0 < P := lt_of_lt_of_le ha haP
  have e1 : 2 * a * (Nq / a ^ (q + 1)) = 2 * (Nq / a ^ q) := by rw [pow_succ]; field_simp
  have e2 : P * (Nq / P ^ (q + 1)) = Nq / P ^ q := by rw [pow_succ]; field_simp
  have b : Nq / P ^ q ≤ Nq / a ^ q :=
    div_le_div_of_nonneg_left hNq (by positivity) (pow_le_pow_left₀ ha.le haP q)
  have e3 : 3 * Nq / a ^ q = 3 * (Nq / a ^ q) := by ring
  rw [e1, e2, e3]
  linarith

/-! ### Theorem `fimiv7:interior` -/

/-- **Theorem `fimiv7:interior`, row A5 is zero.** `2μbχF₀ - 2μbF₀ = -2μb(1 - χ)F₀`, already
contained in row A9. -/
theorem A5_cancellation (μ b χ F0 : ℝ) :
    2 * μ * b * χ * F0 - 2 * μ * b * F0 = -(2 * μ * b * (1 - χ) * F0) := by ring

/-- **Theorem `fimiv7:interior`, row C2.** For differentiable `a, F, μ, F⁰`:
`2a_tF_t + 2μ_tF⁰_t - 2a_sF_s - 2μ_sF⁰_s = ∫_s^t(2ȧF + 2aḞ + 2μ̇F⁰ + 2μḞ⁰)`. -/
theorem C2_difference {a F μ F0 a' F' μ' F0' : ℝ → ℝ} {s t : ℝ}
    (ha : ∀ r, HasDerivAt a (a' r) r) (hF : ∀ r, HasDerivAt F (F' r) r)
    (hμ : ∀ r, HasDerivAt μ (μ' r) r) (hF0 : ∀ r, HasDerivAt F0 (F0' r) r)
    (hc : Continuous fun r => 2 * a' r * F r + 2 * a r * F' r + 2 * μ' r * F0 r +
      2 * μ r * F0' r) :
    2 * a t * F t + 2 * μ t * F0 t - (2 * a s * F s + 2 * μ s * F0 s) =
      ∫ r in s..t, (2 * a' r * F r + 2 * a r * F' r + 2 * μ' r * F0 r + 2 * μ r * F0' r) := by
  have hd : ∀ r, HasDerivAt (fun r => 2 * a r * F r + 2 * μ r * F0 r)
      (2 * a' r * F r + 2 * a r * F' r + 2 * μ' r * F0 r + 2 * μ r * F0' r) r := by
    intro r
    have h1 := ((ha r).const_mul 2).mul (hF r)
    have h2 := ((hμ r).const_mul 2).mul (hF0 r)
    exact (h1.add h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)]

/-- **Theorem `fimiv7:interior`, terms retaining `δ_b ≤ Ne|t - s|`.** They use the first moment:
`∫ δk ≤ Ne∫|s - t|k`. -/
theorem delta_moment_chain {δ k : ℝ → ℝ} {I : Set ℝ} {N e s : ℝ}
    (hint1 : IntegrableOn (fun t => δ t * k t) I) (hint2 : IntegrableOn (fun t => |s - t| * k t) I)
    (hk : ∀ t, 0 ≤ k t) (hδ : ∀ t, δ t ≤ N * e * |s - t|) :
    ∫ t in I, δ t * k t ≤ N * e * ∫ t in I, |s - t| * k t := by
  rw [← integral_const_mul]
  apply integral_mono hint1 (Integrable.const_mul hint2 (N * e))
  intro t
  have := mul_le_mul_of_nonneg_right (hδ t) (hk t)
  have e : N * e * |s - t| * k t = N * e * (|s - t| * k t) := by ring
  simp only
  linarith

/-- **Theorem `fimiv7:interior`, equations `fimiv7:interiorY`–`fimiv7:interiorX`.** If each row
cost is `≤ ϑᵢ𝔆Δ`, the total is `≤ (Σϑᵢ)𝔆Δ`. -/
theorem interior_sum {ι : Type*} (s : Finset ι) (cost θ : ι → ℝ) {C Δ : ℝ}
    (h : ∀ i ∈ s, cost i ≤ θ i * C * Δ) : ∑ i ∈ s, cost i ≤ (∑ i ∈ s, θ i) * C * Δ := by
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum h

/-- **Theorem `fimiv7:interior`, equation `fimiv7:theta`.** If each of the finitely many terms of
`ϑ` tends to zero, so does `N(a)·Σ`. -/
theorem theta_tendsto_zero {α ι : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℝ) (N : ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun b => N * ∑ i ∈ s, f i b) l (𝓝 0) := by
  have h := tendsto_finsetSum s hf
  simp only [Finset.sum_const_zero] at h
  simpa using h.const_mul N

end ThermoBlowup
