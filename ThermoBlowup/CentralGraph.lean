import ThermoBlowup.ColdDiag

/-!
# The central adjoint graph and the projection derivatives: `centralgraphv4:free`,
`centralgraphv4:adjoint`, `centralgraphv4:left`, `centralgraphv4:projections`

* Lemma `centralgraphv4:free` (the free adjoint oscillator graph). On the smooth core
  (`C²` functions on `[0, R]` vanishing at `R`):
  - `oscillator_ibp`: `∫x²vv'' = ∫v² - ∫x²v'²`;
  - `oscillator_identity`: `‖H₀v‖² = d²‖v''‖² + c²‖x²v‖² + 2dc‖xv'‖² - 2dc‖v‖²` for
    `H₀ = -d∂² + cx²`;
  - `oscillator_cs`: `(∫v''·x²v)² ≤ ‖v''‖²‖x²v‖²`;
  - `osc_cross`, `osc_xv`: `4dc(‖xv'‖² - ‖v‖²) ≤ ‖H₀v‖²`, hence `k‖xv'‖ ≤ ‖H₀v‖ + k‖v‖` with
    `k = 2√(dc)`;
  - `osc_ratio`: `25(1-d)² ≤ 9d(2-d)` on `[1/2, 1]`, i.e. `b/k ≤ 3/5 < 1` (the paper's `1/√3`);
  - `osc_relative`: `‖H₀v‖ ≤ (5/2)(‖H_d^*v‖ + ((3/5)k + a')‖v‖)` (equation `centralgraphv4:H0`);
  - `osc_moments`: `‖v''‖ + a²‖x²v‖ + a‖xv'‖ ≤ 8(‖H₀v‖ + a‖v‖)`;
  - `conj_derivs`, `conj_identity`: `-T𝒜_dT⁻¹ = H₀ + bx∂ - da/2` for `T = e^{-ax²/4}`;
  - `neumann_symmetric`, `drift_adjoint_ibp`, `oscillator_adjoint`: the adjoint
    `H_d^* = H₀ - bx∂ - a(1 - d/2)` on the core;
  - `dilation_conj`: `TD^*T⁻¹v = -(xv' + (1 - ax²/2)v)`;
  - `free_graph`: equations `centralgraphv4:Dgraph`, `centralgraphv4:moment`.
* Lemma `centralgraphv4:adjoint`: `adjoint_rhs_bound` (`‖𝒜_ν^*p‖ + ‖𝒜_1^*v‖ ≤
  (|λ| + μ)‖ψ‖ + N(a)Pb_i` from the adjoint equations), `Ef_hot_pointwise` (the hot part of
  `‖√Ef‖_∞ ≤ N(a)P`).
* Lemma `centralgraphv4:left`: `left_action_bound` and `far_tail_pointwise`.
* Theorem `centralgraphv4:projections`: `idem_deriv_relation`, `idem_corner`, `idem_blocks`
  (`ΠΠ̇Π = 0`, `Π̇ = (1-Π)Π̇Π + ΠΠ̇(1-Π)`), `block_reduced_right`, `block_reduced_left`
  (`(λᵢ - 𝓛)Q_cΠ̇ᵢΠᵢ = Q_c𝓛̇Πᵢ`, `Πᵢ Π̇ᵢQ_c(λᵢ - 𝓛) = Πᵢ𝓛̇Q_c`), `block_offdiag`,
  `block_offdiag'` (`(λᵢ - λⱼ)ΠⱼΠ̇ᵢΠᵢ = Πⱼ𝓛̇Πᵢ`, `(λᵢ - λⱼ)ΠᵢΠ̇ᵢΠⱼ = Πᵢ𝓛̇Πⱼ`),
  `projection_four_blocks` and `projection_deriv_bound`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `centralgraphv4:free` -/

section Oscillator

/-- **Lemma `centralgraphv4:free`, the integration by parts** `∫_0^R x²vv'' = ∫_0^R v² - ∫_0^R x²v'²`
for `C²` functions with `v(R) = 0`; there is no boundary term at `0`. -/
theorem oscillator_ibp {R : ℝ} {v v' v'' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (v'' x) x) (hc : Continuous v'') (hR0 : v R = 0) :
    ∫ x in (0 : ℝ)..R, x ^ 2 * v x * v'' x =
      (∫ x in (0 : ℝ)..R, v x ^ 2) - ∫ x in (0 : ℝ)..R, x ^ 2 * v' x ^ 2 := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have cv' : Continuous v' := continuous_iff_continuousAt.mpr fun x => (hv' x).continuousAt
  have hF : ∀ x, HasDerivAt (fun x => x * x * v x * v' x - x * (v x * v x))
      (x ^ 2 * v' x ^ 2 + x ^ 2 * v x * v'' x - v x ^ 2) x := by
    intro x
    have h1 := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).mul (hv x)).mul (hv' x)
    have h2 := (hasDerivAt_id' x).mul ((hv x).mul (hv x))
    convert h1.sub h2 using 1
    simp only [Pi.mul_apply]
    ring
  have i1 : IntervalIntegrable (fun x => x ^ 2 * v' x ^ 2) volume 0 R :=
    (by fun_prop : Continuous fun x => x ^ 2 * v' x ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => x ^ 2 * v x * v'' x) volume 0 R :=
    (by fun_prop : Continuous fun x => x ^ 2 * v x * v'' x).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => v x ^ 2) volume 0 R :=
    (by fun_prop : Continuous fun x => v x ^ 2).intervalIntegrable _ _
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((i1.add i2).sub i3)
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    hR0] at hint
  simp only [mul_zero, zero_mul, sub_zero] at hint
  linarith

/-- **Lemma `centralgraphv4:free`, the oscillator identity**
`‖H₀v‖² = d²‖v''‖² + c²‖x²v‖² + 2dc‖xv'‖² - 2dc‖v‖²` on `[0, R]`, `H₀ = -d∂² + cx²`. -/
theorem oscillator_identity {R d c : ℝ} {v v' v'' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (v'' x) x) (hc : Continuous v'') (hR0 : v R = 0) :
    ∫ x in (0 : ℝ)..R, (-(d * v'' x) + c * x ^ 2 * v x) ^ 2 =
      d ^ 2 * (∫ x in (0 : ℝ)..R, v'' x ^ 2) + c ^ 2 * (∫ x in (0 : ℝ)..R, (x ^ 2 * v x) ^ 2) +
        2 * d * c * (∫ x in (0 : ℝ)..R, x ^ 2 * v' x ^ 2) -
          2 * d * c * ∫ x in (0 : ℝ)..R, v x ^ 2 := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have e : ∀ x, (-(d * v'' x) + c * x ^ 2 * v x) ^ 2 =
      d ^ 2 * v'' x ^ 2 + c ^ 2 * (x ^ 2 * v x) ^ 2 - 2 * d * c * (x ^ 2 * v x * v'' x) :=
    fun x => by ring
  simp_rw [e]
  have i1 : IntervalIntegrable (fun x => d ^ 2 * v'' x ^ 2) volume 0 R :=
    (by fun_prop : Continuous fun x => d ^ 2 * v'' x ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => c ^ 2 * (x ^ 2 * v x) ^ 2) volume 0 R :=
    (by fun_prop : Continuous fun x => c ^ 2 * (x ^ 2 * v x) ^ 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => 2 * d * c * (x ^ 2 * v x * v'' x)) volume 0 R :=
    (by fun_prop : Continuous fun x => 2 * d * c * (x ^ 2 * v x * v'' x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, oscillator_ibp hv hv' hc hR0]
  ring

/-- **Lemma `centralgraphv4:free`, Cauchy–Schwarz** `(∫v''·x²v)² ≤ ‖v''‖²‖x²v‖²`. -/
theorem oscillator_cs {R : ℝ} (hR : 0 ≤ R) {v v'' : ℝ → ℝ} (hv : Continuous v)
    (hc : Continuous v'') :
    (∫ x in (0 : ℝ)..R, x ^ 2 * v x * v'' x) ^ 2 ≤
      (∫ x in (0 : ℝ)..R, v'' x ^ 2) * ∫ x in (0 : ℝ)..R, (x ^ 2 * v x) ^ 2 := by
  have h := interval_cs hR (φ := v'') (ψ := fun x => x ^ 2 * v x) (w := fun _ => 1)
    hc.continuousOn (by fun_prop : Continuous fun x => x ^ 2 * v x).continuousOn
    continuousOn_const fun _ _ => zero_le_one
  simp only [mul_one] at h
  have e : (fun x => v'' x * (x ^ 2 * v x)) = fun x => x ^ 2 * v x * v'' x := by
    funext x; ring
  rw [e] at h
  exact h

/-- **Lemma `centralgraphv4:free`, the cross term.** If `H = d²A + c²B + 2dcG - 2dcV` and
`(V - G)² ≤ AB` (`A, B ≥ 0`, `d, c > 0`), then `4dc(G - V) ≤ H`. -/
theorem osc_cross {d c A B G V H : ℝ} (hd : 0 < d) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : H = d ^ 2 * A + c ^ 2 * B + 2 * d * c * G - 2 * d * c * V)
    (hcs : (V - G) ^ 2 ≤ A * B) : 4 * d * c * (G - V) ≤ H := by
  have h1 : (2 * d * c * (V - G)) ^ 2 ≤ (d ^ 2 * A + c ^ 2 * B) ^ 2 := by
    have := mul_nonneg (sq_nonneg (2 * d * c)) (sub_nonneg.mpr hcs)
    nlinarith [sq_nonneg (d ^ 2 * A - c ^ 2 * B)]
  have h2 := abs_le_of_sq_le_sq' h1 (by positivity)
  linarith [h2.1]

/-- **Lemma `centralgraphv4:free`, `‖xv'‖ ≤ ‖H₀v‖/(2√(dc)) + ‖v‖`** in the form
`k‖xv'‖ ≤ ‖H₀v‖ + k‖v‖`, `k² = 4dc`. -/
theorem osc_xv {k h g n d c : ℝ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hg : 0 ≤ g) (hn : 0 ≤ n)
    (hk2 : k ^ 2 = 4 * d * c) (hcross : 4 * d * c * (g ^ 2 - n ^ 2) ≤ h ^ 2) :
    k * g ≤ h + k * n := by
  have h1 : (k * g) ^ 2 ≤ (h + k * n) ^ 2 := by
    have : (k * g) ^ 2 = k ^ 2 * g ^ 2 := by ring
    rw [this, hk2]
    nlinarith [mul_nonneg (mul_nonneg hh hk) hn]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp h1

/-- **Lemma `centralgraphv4:free`, the drift ratio.** For `d ∈ [1/2, 1]`,
`25(1-d)² ≤ 9d(2-d)`; with `b = a(1-d)` and `k² = 4dc = a²d(2-d)` this is `5b ≤ 3k`, the
paper's `b/(2√(dc)) ≤ 1/√3 < 1`. -/
theorem osc_ratio {d : ℝ} (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) : 25 * (1 - d) ^ 2 ≤ 9 * (d * (2 - d)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hd2)]

/-- `5b ≤ 3k` from the ratio, for `b = a(1-d) ≥ 0`, `k ≥ 0`, `k² = a²d(2-d)`. -/
theorem osc_ratio_bk {a d k : ℝ} (ha : 0 ≤ a) (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hk : 0 ≤ k)
    (hk2 : k ^ 2 = a ^ 2 * (d * (2 - d))) : 5 * (a * (1 - d)) ≤ 3 * k := by
  have hr := osc_ratio hd1 hd2
  have h1 : (5 * (a * (1 - d))) ^ 2 ≤ (3 * k) ^ 2 := by
    have : (3 * k) ^ 2 = 9 * k ^ 2 := by ring
    rw [this, hk2]
    have e : (5 * (a * (1 - d))) ^ 2 = a ^ 2 * (25 * (1 - d) ^ 2) := by ring
    rw [e]
    nlinarith [sq_nonneg a]
  have hb : 0 ≤ a * (1 - d) := mul_nonneg ha (by linarith)
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp h1

/-- **Lemma `centralgraphv4:free`, equation `centralgraphv4:H0`.** If
`‖H₀v‖ ≤ ‖H_d^*v‖ + b‖xv'‖ + a'‖v‖`, `k‖xv'‖ ≤ ‖H₀v‖ + k‖v‖` and `5b ≤ 3k`, then
`‖H₀v‖ ≤ (5/2)(‖H_d^*v‖ + ((3/5)k + a')‖v‖)`. -/
theorem osc_relative {h hs g n b k a' : ℝ} (hg : 0 ≤ g)
    (htri : h ≤ hs + b * g + a' * n) (hxv : k * g ≤ h + k * n) (hbk : 5 * b ≤ 3 * k) :
    h ≤ 5 / 2 * (hs + (3 / 5 * k + a') * n) := by
  have h1 : 5 * (b * g) ≤ 3 * (k * g) := by nlinarith
  have h2 : b * g ≤ 3 / 5 * h + 3 / 5 * k * n := by nlinarith
  nlinarith

/-- **Lemma `centralgraphv4:free`, the moments.** If
`h² = d²A + c²B + 2dcG - 2dcn²` (the oscillator identity, `h = ‖H₀v‖`, `n = ‖v‖`) with
`4dc(G - n²) ≤ h²`, `d ≥ 1/2`, `a²/4 ≤ c`, `3a²/4 ≤ 4dc ≤ a²`, and `A = v_A²`, `B = v_B²`,
`G = v_G²`, then `v_A + a²v_B + av_G ≤ 8(h + an)`, i.e.
`‖v''‖ + a²‖x²v‖ + a‖xv'‖ ≤ 8(‖H₀v‖ + a‖v‖)`. -/
theorem osc_moments {d c a A B G h n vA vB vG : ℝ} (hd1 : 1 / 2 ≤ d) (ha : 0 ≤ a) (hc1 : a ^ 2 / 4 ≤ c) (hdc1 : 3 * a ^ 2 / 4 ≤ 4 * d * c)
    (hdc2 : 4 * d * c ≤ a ^ 2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hH : h ^ 2 = d ^ 2 * A + c ^ 2 * B + 2 * d * c * G - 2 * d * c * n ^ 2)
    (hcross : 4 * d * c * (G - n ^ 2) ≤ h ^ 2) (hh : 0 ≤ h) (hn : 0 ≤ n)
    (hvA : 0 ≤ vA) (hvB : 0 ≤ vB) (hvG : 0 ≤ vG) (hA2 : A = vA ^ 2)
    (hB2 : B = vB ^ 2) (hG2 : G = vG ^ 2) :
    vA + a ^ 2 * vB + a * vG ≤ 8 * (h + a * n) := by
  have hc0 : 0 ≤ c := le_trans (by positivity) hc1
  have hd0 : 0 < d := by linarith
  have hdcG : 0 ≤ 2 * d * c * G := by positivity
  have hsum : d ^ 2 * A + c ^ 2 * B ≤ h ^ 2 + 2 * d * c * n ^ 2 := by linarith
  have hexp : (h + a * n) ^ 2 = h ^ 2 + 2 * a * h * n + a ^ 2 * n ^ 2 := by ring
  have hahn : 0 ≤ 2 * a * h * n := by positivity
  have hn2 : 2 * d * c * n ^ 2 ≤ a ^ 2 * n ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg n)
  have hbase : h ^ 2 + 2 * d * c * n ^ 2 ≤ (h + a * n) ^ 2 := by linarith
  have han : 0 ≤ h + a * n := by positivity
  have hd2' : 1 / 4 ≤ d ^ 2 := by nlinarith
  have hc2B : 0 ≤ c ^ 2 * B := by positivity
  have hd2A : 0 ≤ d ^ 2 * A := by positivity
  -- `‖v''‖ ≤ 2(h + an)`
  have tA : vA ≤ 2 * (h + a * n) := by
    have h1 : A ≤ 4 * (d ^ 2 * A) := by
      have := mul_le_mul_of_nonneg_right hd2' hA
      linarith
    have : vA ^ 2 ≤ (2 * (h + a * n)) ^ 2 := by
      have e : (2 * (h + a * n)) ^ 2 = 4 * (h + a * n) ^ 2 := by ring
      rw [e, ← hA2]
      linarith
    exact (sq_le_sq₀ hvA (by positivity)).mp this
  -- `a²‖x²v‖ ≤ 4(h + an)`
  have tB : a ^ 2 * vB ≤ 4 * (h + a * n) := by
    have hac : a ^ 2 ≤ 4 * c := by linarith
    have hac2 : (a ^ 2) ^ 2 ≤ (4 * c) ^ 2 := pow_le_pow_left₀ (by positivity) hac 2
    have h1 : (a ^ 2) ^ 2 * B ≤ (4 * c) ^ 2 * B := mul_le_mul_of_nonneg_right hac2 hB
    have e1 : (4 * c) ^ 2 * B = 16 * (c ^ 2 * B) := by ring
    have : (a ^ 2 * vB) ^ 2 ≤ (4 * (h + a * n)) ^ 2 := by
      have e : (a ^ 2 * vB) ^ 2 = (a ^ 2) ^ 2 * B := by rw [hB2]; ring
      have e2 : (4 * (h + a * n)) ^ 2 = 16 * (h + a * n) ^ 2 := by ring
      rw [e, e2]
      linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp this
  -- `a‖xv'‖ ≤ 2(h + an)`
  have tG : a * vG ≤ 2 * (h + a * n) := by
    have h1 : 3 * a ^ 2 / 4 * G ≤ 4 * d * c * G := mul_le_mul_of_nonneg_right hdc1 hG
    have h2 : 4 * d * c * n ^ 2 ≤ a ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right hdc2 (sq_nonneg n)
    have h3 : 4 * d * c * G ≤ h ^ 2 + 4 * d * c * n ^ 2 := by linarith
    have : (a * vG) ^ 2 ≤ (2 * (h + a * n)) ^ 2 := by
      have e : (a * vG) ^ 2 = a ^ 2 * G := by rw [hG2]; ring
      have e2 : (2 * (h + a * n)) ^ 2 = 4 * (h + a * n) ^ 2 := by ring
      rw [e, e2]
      linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp this
  linarith

/-- **Lemma `centralgraphv4:free`, the conjugation, derivatives.** For `u = e^{ax²/4}v`:
`u' = e^{ax²/4}(v' + (ax/2)v)` and `u'' = e^{ax²/4}(v'' + axv' + (a/2)v + (a²x²/4)v)`. -/
theorem conj_derivs {a : ℝ} {v v' v'' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (v'' x) x) (x : ℝ) :
    HasDerivAt (fun y => expSq (a / 4) y * v y) (expSq (a / 4) x * (v' x + a * x / 2 * v x)) x ∧
    HasDerivAt (fun y => expSq (a / 4) y * (v' y + a * y / 2 * v y))
      (expSq (a / 4) x * (v'' x + a * x * v' x + a / 2 * v x + a ^ 2 * x ^ 2 / 4 * v x)) x := by
  constructor
  · convert (hasDerivAt_expSq (a / 4) x).mul (hv x) using 1
    ring
  · have h1 : HasDerivAt (fun y => v' y + a * y / 2 * v y) (v'' x + (a / 2 * v x + a * x / 2 * v' x)) x := by
      have := (hv' x).add (((hasDerivAt_id' x).const_mul a).div_const 2 |>.mul (hv x))
      convert this using 1
      ring
    convert (hasDerivAt_expSq (a / 4) x).mul h1 using 1
    ring

/-- **Lemma `centralgraphv4:free`, the conjugation identity** `-T𝒜_dT⁻¹ = H₀ + bx∂ - da/2`:
for `u = e^{ax²/4}v`, `e^{-ax²/4}(du'' - axu') = dv'' - bxv' + (da/2)v - cx²v` with
`b = a(1-d)`, `c = a²(2-d)/4`. -/
theorem conj_identity (a d x v v' v'' : ℝ) :
    expSq (-(a / 4)) x * (d * (expSq (a / 4) x * (v'' + a * x * v' + a / 2 * v +
      a ^ 2 * x ^ 2 / 4 * v)) - a * x * (expSq (a / 4) x * (v' + a * x / 2 * v))) =
      d * v'' - a * (1 - d) * x * v' + d * a / 2 * v - a ^ 2 * (2 - d) / 4 * x ^ 2 * v := by
  have e : expSq (-(a / 4)) x * expSq (a / 4) x = 1 := by
    rw [expSq_mul_expSq, neg_add_cancel]; unfold expSq; simp
  linear_combination (d * (v'' + a * x * v' + a / 2 * v + a ^ 2 * x ^ 2 / 4 * v) -
    a * x * (v' + a * x / 2 * v)) * e

/-- **Lemma `centralgraphv4:free`, the symmetric part on the Neumann core.** For `C²` functions
with `u'(0) = w'(0) = 0` and `u(R) = u'(R) = 0`: `∫_0^R u''w = ∫_0^R uw''`. -/
theorem neumann_symmetric {R : ℝ} {u u' u'' w w' w'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : ∀ x, HasDerivAt w' (w'' x) x)
    (hcu : Continuous u'') (hcw : Continuous w'') (hu0 : u' 0 = 0) (hw0 : w' 0 = 0)
    (huR : u R = 0) (hu'R : u' R = 0) :
    ∫ x in (0 : ℝ)..R, u'' x * w x = ∫ x in (0 : ℝ)..R, u x * w'' x := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have hF : ∀ x, HasDerivAt (fun x => u' x * w x - u x * w' x) (u'' x * w x - u x * w'' x) x := by
    intro x
    convert ((hu' x).mul (hw x)).sub ((hu x).mul (hw' x)) using 1
    ring
  have i1 : IntervalIntegrable (fun x => u'' x * w x) volume 0 R :=
    (hcu.mul cw).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => u x * w'' x) volume 0 R :=
    (cu.mul hcw).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, huR, hu'R, hu0, hw0] at h
  simp only [zero_mul, mul_zero, sub_zero] at h
  linarith

/-- **Lemma `centralgraphv4:free`, the drift adjoint.** For `C¹` functions with `v(R) = 0`:
`∫_0^R (xv')w = -∫_0^R v(w + xw')`; the drift coefficient vanishes at `0`, so there is no boundary
change there. -/
theorem drift_adjoint_ibp {R : ℝ} {v v' w w' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hcv : Continuous v') (hcw : Continuous w')
    (hvR : v R = 0) :
    ∫ x in (0 : ℝ)..R, x * v' x * w x = -∫ x in (0 : ℝ)..R, v x * (w x + x * w' x) := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have hF : ∀ x, HasDerivAt (fun x => x * v x * w x)
      (x * v' x * w x + v x * (w x + x * w' x)) x := by
    intro x
    convert ((hasDerivAt_id' x).mul (hv x)).mul (hw x) using 1
    simp only [Pi.mul_apply]
    ring
  have i1 : IntervalIntegrable (fun x => x * v' x * w x) volume 0 R :=
    (by fun_prop : Continuous fun x => x * v' x * w x).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => v x * (w x + x * w' x)) volume 0 R :=
    (by fun_prop : Continuous fun x => v x * (w x + x * w' x)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2, hvR] at h
  simp only [mul_zero, zero_mul, sub_zero] at h
  linarith

/-- **Lemma `centralgraphv4:free`, the adjoint expression.** On the Neumann core, with
`H_du = -du'' + cx²u + bxu' - (da/2)u` and `H_d^*w = -dw'' + cx²w - bxw' - (b + da/2)w`,
`∫H_du·w = ∫u·H_d^*w`; note `b + da/2 = a(1 - d/2)` for `b = a(1-d)`. -/
theorem oscillator_adjoint {R a d b c : ℝ} {u u' u'' w w' w'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : ∀ x, HasDerivAt w' (w'' x) x)
    (hcu : Continuous u'') (hcw : Continuous w'') (hu0 : u' 0 = 0) (hw0 : w' 0 = 0)
    (huR : u R = 0) (hu'R : u' R = 0) :
    ∫ x in (0 : ℝ)..R, (-(d * u'' x) + c * x ^ 2 * u x + b * x * u' x - d * a / 2 * u x) * w x =
      ∫ x in (0 : ℝ)..R, u x * (-(d * w'' x) + c * x ^ 2 * w x - b * x * w' x -
        (b + d * a / 2) * w x) := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have cu' : Continuous u' := continuous_iff_continuousAt.mpr fun x => (hu' x).continuousAt
  have cw' : Continuous w' := continuous_iff_continuousAt.mpr fun x => (hw' x).continuousAt
  have hsym := neumann_symmetric hu hu' hw hw' hcu hcw hu0 hw0 huR hu'R
  have hdrift := drift_adjoint_ibp hu hw cu' cw' huR
  have e1 : ∀ x, (-(d * u'' x) + c * x ^ 2 * u x + b * x * u' x - d * a / 2 * u x) * w x =
      -d * (u'' x * w x) + (c * x ^ 2 * u x * w x - d * a / 2 * (u x * w x)) +
        b * (x * u' x * w x) := fun x => by ring
  have e2 : ∀ x, u x * (-(d * w'' x) + c * x ^ 2 * w x - b * x * w' x - (b + d * a / 2) * w x) =
      -d * (u x * w'' x) + (c * x ^ 2 * u x * w x - d * a / 2 * (u x * w x)) +
        (-b) * (u x * (w x + x * w' x)) := fun x => by ring
  simp_rw [e1, e2]
  have j1 : IntervalIntegrable (fun x => -d * (u'' x * w x)) volume 0 R :=
    (by fun_prop : Continuous fun x => -d * (u'' x * w x)).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun x => c * x ^ 2 * u x * w x - d * a / 2 * (u x * w x))
      volume 0 R := (by fun_prop : Continuous fun x =>
        c * x ^ 2 * u x * w x - d * a / 2 * (u x * w x)).intervalIntegrable _ _
  have j3 : IntervalIntegrable (fun x => b * (x * u' x * w x)) volume 0 R :=
    (by fun_prop : Continuous fun x => b * (x * u' x * w x)).intervalIntegrable _ _
  have j4 : IntervalIntegrable (fun x => -d * (u x * w'' x)) volume 0 R :=
    (by fun_prop : Continuous fun x => -d * (u x * w'' x)).intervalIntegrable _ _
  have j5 : IntervalIntegrable (fun x => (-b) * (u x * (w x + x * w' x))) volume 0 R :=
    (by fun_prop : Continuous fun x => (-b) * (u x * (w x + x * w' x))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (j1.add j2) j3, intervalIntegral.integral_add j1 j2,
    intervalIntegral.integral_add (j4.add j2) j5, intervalIntegral.integral_add j4 j2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsym, hdrift]
  ring

/-- **Lemma `centralgraphv4:free`, the dilation adjoint under conjugation.** For
`D^*p = -p - xp' + ax²p` (the adjoint of `x∂` in the weight `e^{-ax²/2}`) and `p = e^{ax²/4}v`:
`e^{-ax²/4}D^*p = -(xv' + (1 - ax²/2)v)`. -/
theorem dilation_conj (a x v v' : ℝ) :
    expSq (-(a / 4)) x * (-(expSq (a / 4) x * v) - x * (expSq (a / 4) x * (v' + a * x / 2 * v)) +
      a * x ^ 2 * (expSq (a / 4) x * v)) = -(x * v' + (1 - a * x ^ 2 / 2) * v) := by
  have e : expSq (-(a / 4)) x * expSq (a / 4) x = 1 := by
    rw [expSq_mul_expSq, neg_add_cancel]; unfold expSq; simp
  linear_combination (-v - x * (v' + a * x / 2 * v) + a * x ^ 2 * v) * e

/-- **Lemma `centralgraphv4:free`, equations `centralgraphv4:Dgraph` and
`centralgraphv4:moment`.** With `‖D^*p‖ ≤ ‖xv'‖ + ‖v‖ + (a/2)‖x²v‖` (from `dilation_conj`),
`‖v''‖ + a²‖x²v‖ + a‖xv'‖ ≤ 8(‖H₀v‖ + a‖v‖)` and `‖H₀v‖ ≤ 4(‖H_d^*v‖ + a‖v‖)`, `a ≥ 1`:
`‖D^*p‖ ≤ 61‖p‖ + 48‖𝒜_d^*p‖/a` and `a‖x²p‖ ≤ 40‖p‖ + 32‖𝒜_d^*p‖/a`
(`‖p‖_X = ‖v‖`, `‖𝒜_d^*p‖_X = ‖H_d^*v‖` by unitarity of `T`). -/
theorem free_graph {a Dp vA vB vG h hs n : ℝ} (ha : 1 ≤ a) (hvB : 0 ≤ vB) (hvG : 0 ≤ vG)
    (hvA : 0 ≤ vA) (hDp : Dp ≤ vG + n + a / 2 * vB)
    (hmom : vA + a ^ 2 * vB + a * vG ≤ 8 * (h + a * n)) (hrel : h ≤ 4 * (hs + a * n)) :
    Dp ≤ 61 * n + 48 * hs / a ∧ a * vB ≤ 40 * n + 32 * hs / a := by
  have ha0 : 0 < a := by linarith
  have hB0 : 0 ≤ a ^ 2 * vB := mul_nonneg (sq_nonneg a) hvB
  have hG0 : 0 ≤ a * vG := mul_nonneg ha0.le hvG
  have h1 : a * vG ≤ 8 * (h + a * n) := by linarith
  have h2 : a ^ 2 * vB ≤ 8 * (h + a * n) := by linarith
  have h3 : h + a * n ≤ 4 * hs + 5 * a * n := by linarith
  have g1 : vG ≤ 8 * (4 * hs + 5 * a * n) / a := by
    rw [le_div_iff₀ ha0]; linarith
  have g2 : a / 2 * vB ≤ 4 * (4 * hs + 5 * a * n) / a := by
    rw [le_div_iff₀ ha0]
    have : a / 2 * vB * a = a ^ 2 * vB / 2 := by ring
    rw [this]; linarith
  have g3 : a * vB ≤ 8 * (4 * hs + 5 * a * n) / a := by
    rw [le_div_iff₀ ha0]
    have : a * vB * a = a ^ 2 * vB := by ring
    rw [this]; linarith
  have e1 : 8 * (4 * hs + 5 * a * n) / a = 32 * hs / a + 40 * n := by field_simp; ring
  have e2 : 4 * (4 * hs + 5 * a * n) / a = 16 * hs / a + 20 * n := by field_simp; ring
  have e3 : 48 * hs / a = 32 * hs / a + 16 * hs / a := by ring
  constructor
  · linarith
  · linarith

end Oscillator

/-! ### Lemma `centralgraphv4:adjoint` -/

section AdjointGraph

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Lemma `centralgraphv4:adjoint`, the adjoint equations.** If
`𝒜_ν^*p = (λ - μ)p - Eς`, `𝒜_1^*v = λv - (Ef)ς`, `‖Eς‖ ≤ C_EP b` and `‖(Ef)ς‖ ≤ N_EP b`
(with `b = ‖√Eς‖` and the multiplier bounds `‖√E‖_∞ ≤ CP`, `‖√Ef‖_∞ ≤ N(a)P`), and
`‖p‖, ‖v‖ ≤ ‖ψ‖`, then `‖𝒜_ν^*p‖ + ‖𝒜_1^*v‖ ≤ (2|λ| + μ)‖ψ‖ + (C_E + N_E)Pb`. -/
theorem adjoint_rhs_bound {p v Ap Av Eς Efς : X} {lam μ CE NE P b ψn : ℝ} (hμ : 0 ≤ μ)
    (hAp : Ap = (lam - μ) • p - Eς) (hAv : Av = lam • v - Efς) (hE : ‖Eς‖ ≤ CE * P * b)
    (hEf : ‖Efς‖ ≤ NE * P * b) (hp : ‖p‖ ≤ ψn) (hv : ‖v‖ ≤ ψn) :
    ‖Ap‖ + ‖Av‖ ≤ (2 * |lam| + μ) * ψn + (CE + NE) * P * b := by
  have h1 : ‖Ap‖ ≤ (|lam| + μ) * ψn + CE * P * b := by
    rw [hAp]
    calc ‖(lam - μ) • p - Eς‖ ≤ ‖(lam - μ) • p‖ + ‖Eς‖ := norm_sub_le _ _
      _ = |lam - μ| * ‖p‖ + ‖Eς‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|lam| + μ) * ψn + CE * P * b := by
          have h2 : |lam - μ| ≤ |lam| + μ := by
            have := abs_sub lam μ
            rwa [abs_of_nonneg hμ] at this
          have := mul_le_mul h2 hp (norm_nonneg _) (by positivity)
          linarith
  have h2 : ‖Av‖ ≤ |lam| * ψn + NE * P * b := by
    rw [hAv]
    calc ‖lam • v - Efς‖ ≤ ‖lam • v‖ + ‖Efς‖ := norm_sub_le _ _
      _ = |lam| * ‖v‖ + ‖Efς‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |lam| * ψn + NE * P * b := by
          have := mul_le_mul_of_nonneg_left hv (abs_nonneg lam)
          linarith
  linarith

end AdjointGraph

/-- **Lemma `centralgraphv4:adjoint`, equation `centralgraphv4:Ef2` beyond the hot cut.** If
`√E ≤ CP/(1+x)` and `0 ≤ f ≤ P^{-H}(1+x)^{1/4}`, then `√Ef ≤ CP^{1-H}`. -/
theorem Ef_hot_pointwise {sE f C P H x : ℝ} (hP : 0 < P) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hf0 : 0 ≤ f) (hsE : sE ≤ C * P / (1 + x))
    (hf : f ≤ P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 4)) : sE * f ≤ C * P ^ (1 - H) := by
  have h1x : 0 < 1 + x := by linarith
  have hq : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x := by
    have := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx :
      (1 : ℝ) ≤ 1 + x) (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rwa [Real.rpow_one] at this
  have e1 : P ^ (1 - H) = P * P ^ (-H) := by
    rw [sub_eq_add_neg, Real.rpow_add hP, Real.rpow_one]
  have hPH : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP.le _
  calc sE * f ≤ C * P / (1 + x) * (P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul hsE hf hf0 (by positivity)
    _ ≤ C * P / (1 + x) * (P ^ (-H) * (1 + x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hPH) (by positivity)
    _ = C * P ^ (1 - H) := by rw [e1]; field_simp

/-! ### Lemma `centralgraphv4:left` -/

/-- **Lemma `centralgraphv4:left`, the remote tail.** If `0 ≤ Ef ≤ e^{-cP}(1+x)^{-1}` and
`|(Ef)˙| ≤ CP(1+x)Ef`, then `|(Ef)˙| ≤ CPe^{-cP}` on the whole remote half-line. -/
theorem far_tail_pointwise {Ef Efd C P c x : ℝ} (hx : 0 ≤ x) (hCP : 0 ≤ C * P)
    (hEf : Ef ≤ Real.exp (-(c * P)) / (1 + x)) (hd : |Efd| ≤ C * P * (1 + x) * Ef) :
    |Efd| ≤ C * P * Real.exp (-(c * P)) := by
  have h1x : 0 < 1 + x := by linarith
  calc |Efd| ≤ C * P * (1 + x) * Ef := hd
    _ ≤ C * P * (1 + x) * (Real.exp (-(c * P)) / (1 + x)) :=
        mul_le_mul_of_nonneg_left hEf (mul_nonneg hCP h1x.le)
    _ = C * P * Real.exp (-(c * P)) := by field_simp

/-- **Lemma `centralgraphv4:left`, equation `centralgraphv4:left-est`.** If
`ψ𝓛̇ = ȧ(ψD) + μ̇(ψM) + (C_r^*ψ)𝓑_loc + ψ𝓔_far` with `‖ψD‖ ≤ ‖D^*ψ‖ ≤ N`, `‖ψM‖ ≤ ‖ψ‖ ≤ N`,
`‖C_r^*ψ‖ = b`, `‖𝓑_loc‖ ≤ NP`, `‖𝓔_far‖ ≤ P^{-A}`, `|ȧ| ≤ N`, `|μ̇| ≤ Nμ`, then
`‖ψ𝓛̇‖ ≤ N² + N²μ + NPb + NP^{-A}`. -/
theorem left_action_bound {ℓ ad μd Dn Mn b Bn En ψn N μ P PA : ℝ}
    (hℓ : ℓ ≤ |ad| * Dn + |μd| * Mn + b * Bn + ψn * En) (had : |ad| ≤ N) (hμd : |μd| ≤ N * μ)
    (hDn : Dn ≤ N) (hMn : Mn ≤ N) (hb : 0 ≤ b) (hBn : Bn ≤ N * P) (hψn : ψn ≤ N) (hEn : En ≤ PA)
    (hDn0 : 0 ≤ Dn) (hMn0 : 0 ≤ Mn) (hEn0 : 0 ≤ En) :
    ℓ ≤ N ^ 2 + N ^ 2 * μ + N * P * b + N * PA := by
  have hN : 0 ≤ N := le_trans (abs_nonneg _) had
  have h1 := mul_le_mul had hDn hDn0 hN
  have h2 := mul_le_mul hμd hMn hMn0 (le_trans (abs_nonneg _) hμd)
  have h3 := mul_le_mul_of_nonneg_left hBn hb
  have h4 := mul_le_mul hψn hEn hEn0 hN
  nlinarith

/-! ### Theorem `centralgraphv4:projections` -/

section Projections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem `centralgraphv4:projections`, the idempotent relation.** If `Pr(t)` is a
differentiable family of idempotents, then `Π̇Π + ΠΠ̇ = Π̇`. -/
theorem idem_deriv_relation {Pr : ℝ → E →L[ℝ] E} {Prd : E →L[ℝ] E} {s : ℝ}
    (hPr : HasDerivAt Pr Prd s) (hidem : ∀ t, Pr t * Pr t = Pr t) :
    Prd * Pr s + Pr s * Prd = Prd := by
  have h1 := hPr.mul hPr
  have e : Pr * Pr = Pr := funext hidem
  rw [e] at h1
  exact h1.unique hPr

/-- **Theorem `centralgraphv4:projections`, `ΠΠ̇Π = 0`.** -/
theorem idem_corner {Pr Prd : E →ₗ[ℝ] E} (hidem : ∀ x, Pr (Pr x) = Pr x)
    (hrel : ∀ x, Prd (Pr x) + Pr (Prd x) = Prd x) (x : E) : Pr (Prd (Pr x)) = 0 := by
  have h := hrel (Pr x)
  rw [hidem] at h
  have : Prd (Pr x) + Pr (Prd (Pr x)) - Prd (Pr x) = 0 := by rw [h, sub_self]
  rwa [add_sub_cancel_left] at this

/-- **Theorem `centralgraphv4:projections`, the blocks of an idempotent derivative:**
`Π̇ = (1-Π)Π̇Π + ΠΠ̇(1-Π)`. -/
theorem idem_blocks {Pr Prd : E →ₗ[ℝ] E} (hidem : ∀ x, Pr (Pr x) = Pr x)
    (hrel : ∀ x, Prd (Pr x) + Pr (Prd x) = Prd x) (x : E) :
    Prd x = (Prd (Pr x) - Pr (Prd (Pr x))) + Pr (Prd (x - Pr x)) := by
  have h0 := idem_corner hidem hrel x
  rw [h0, sub_zero, map_sub, map_sub, h0, sub_zero]
  exact (hrel x).symm

/-- **Theorem `centralgraphv4:projections`, the reduced right block**
`(λᵢ - 𝓛)Q_cΠ̇ᵢΠᵢ = Q_c𝓛̇Πᵢ`, from `𝓛̇Πᵢ + 𝓛Π̇ᵢ = Π̇ᵢ𝓛 + Πᵢ𝓛̇`, `Q_c𝓛 = 𝓛Q_c`,
`𝓛Πᵢ = λᵢΠᵢ`, `Q_cΠᵢ = 0`. -/
theorem block_reduced_right {L Ld Pri Prd Q : E →ₗ[ℝ] E} {li : ℝ}
    (hrel : ∀ x, Ld (Pri x) + L (Prd x) = Prd (L x) + Pri (Ld x)) (hii : ∀ x, Pri (Pri x) = Pri x)
    (hQL : ∀ x, Q (L x) = L (Q x)) (hLi : ∀ x, L (Pri x) = li • Pri x) (hQi : ∀ x, Q (Pri x) = 0)
    (x : E) : li • Q (Prd (Pri x)) - L (Q (Prd (Pri x))) = Q (Ld (Pri x)) := by
  have h := congrArg Q (hrel (Pri x))
  rw [map_add, map_add, hii, hQL, hLi, map_smul, map_smul, hQi, add_zero] at h
  rw [← h]
  abel

/-- **Theorem `centralgraphv4:projections`, the reduced left block**
`ΠᵢΠ̇ᵢQ_c(λᵢ - 𝓛) = Πᵢ𝓛̇Q_c`, with `Πᵢ𝓛 = λᵢΠᵢ`, `ΠᵢQ_c = 0`, `𝓛Q_c = Q_c𝓛`. -/
theorem block_reduced_left {L Ld Pri Prd Q : E →ₗ[ℝ] E} {li : ℝ}
    (hrel : ∀ x, Ld (Pri x) + L (Prd x) = Prd (L x) + Pri (Ld x)) (hii : ∀ x, Pri (Pri x) = Pri x)
    (hLQ : ∀ x, L (Q x) = Q (L x)) (hiL : ∀ x, Pri (L x) = li • Pri x) (hiQ : ∀ x, Pri (Q x) = 0)
    (x : E) : li • Pri (Prd (Q x)) - Pri (Prd (Q (L x))) = Pri (Ld (Q x)) := by
  have h := congrArg Pri (hrel (Q x))
  rw [map_add, map_add, hiQ, map_zero, map_zero, zero_add, hiL, hii, hLQ] at h
  rw [h]
  abel

/-- **Theorem `centralgraphv4:projections`, the central off-diagonal block**
`(λᵢ - λⱼ)ΠⱼΠ̇ᵢΠᵢ = Πⱼ𝓛̇Πᵢ`. -/
theorem block_offdiag {L Ld Pri Prj Prd : E →ₗ[ℝ] E} {li lj : ℝ}
    (hrel : ∀ x, Ld (Pri x) + L (Prd x) = Prd (L x) + Pri (Ld x)) (hii : ∀ x, Pri (Pri x) = Pri x)
    (hji : ∀ x, Prj (Pri x) = 0) (hLi : ∀ x, L (Pri x) = li • Pri x)
    (hjL : ∀ x, Prj (L x) = lj • Prj x) (x : E) :
    (li - lj) • Prj (Prd (Pri x)) = Prj (Ld (Pri x)) := by
  have h := congrArg Prj (hrel (Pri x))
  rw [map_add, map_add, hii, hjL, hLi, map_smul, map_smul, hji, add_zero] at h
  rw [sub_smul, ← h, add_sub_cancel_right]

/-- **Theorem `centralgraphv4:projections`, the other off-diagonal block**
`(λᵢ - λⱼ)ΠᵢΠ̇ᵢΠⱼ = Πᵢ𝓛̇Πⱼ`. -/
theorem block_offdiag' {L Ld Pri Prj Prd : E →ₗ[ℝ] E} {li lj : ℝ}
    (hrel : ∀ x, Ld (Pri x) + L (Prd x) = Prd (L x) + Pri (Ld x)) (hii : ∀ x, Pri (Pri x) = Pri x)
    (hij : ∀ x, Pri (Prj x) = 0) (hiL : ∀ x, Pri (L x) = li • Pri x)
    (hLj : ∀ x, L (Prj x) = lj • Prj x) (x : E) :
    (li - lj) • Pri (Prd (Prj x)) = Pri (Ld (Prj x)) := by
  have h := congrArg Pri (hrel (Prj x))
  rw [map_add, map_add, hij, map_zero, map_zero, zero_add, hiL, hLj, map_smul, map_smul, hii] at h
  rw [sub_smul, h, add_sub_cancel_left]

/-- **Theorem `centralgraphv4:projections`, the four blocks.** With `1 = Q_c + Πᵢ + Πⱼ`,
`Π̇ᵢ = Q_cΠ̇ᵢΠᵢ + ΠⱼΠ̇ᵢΠᵢ + ΠᵢΠ̇ᵢQ_c + ΠᵢΠ̇ᵢΠⱼ`. -/
theorem projection_four_blocks {Pri Prj Prd Q : E →ₗ[ℝ] E} (hidem : ∀ x, Pri (Pri x) = Pri x)
    (hrel : ∀ x, Prd (Pri x) + Pri (Prd x) = Prd x) (hsum : ∀ x, Q x + Pri x + Prj x = x) (x : E) :
    Prd x = Q (Prd (Pri x)) + Prj (Prd (Pri x)) + Pri (Prd (Q x)) + Pri (Prd (Prj x)) := by
  have hb := idem_blocks hidem hrel x
  have h1 : Prd (Pri x) - Pri (Prd (Pri x)) = Q (Prd (Pri x)) + Prj (Prd (Pri x)) := by
    have hy := hsum (Prd (Pri x))
    calc Prd (Pri x) - Pri (Prd (Pri x))
        = (Q (Prd (Pri x)) + Pri (Prd (Pri x)) + Prj (Prd (Pri x))) - Pri (Prd (Pri x)) := by
          rw [hy]
      _ = Q (Prd (Pri x)) + Prj (Prd (Pri x)) := by abel
  have h2 : x - Pri x = Q x + Prj x := by
    have hx := hsum x
    calc x - Pri x = (Q x + Pri x + Prj x) - Pri x := by rw [hx]
      _ = Q x + Prj x := by abel
  rw [hb, h1, h2, map_add, map_add]
  abel

/-- **Theorem `centralgraphv4:projections`, equation `centralgraphv4:projection-est`.** If the
four blocks are bounded by `B₁‖x‖, …, B₄‖x‖`, then `‖Π̇ᵢx‖ ≤ (B₁ + B₂ + B₃ + B₄)‖x‖`. -/
theorem projection_deriv_bound {Pri Prj Prd Q : E →ₗ[ℝ] E} {B₁ B₂ B₃ B₄ : ℝ}
    (hidem : ∀ x, Pri (Pri x) = Pri x) (hrel : ∀ x, Prd (Pri x) + Pri (Prd x) = Prd x)
    (hsum : ∀ x, Q x + Pri x + Prj x = x) (h1 : ∀ x, ‖Q (Prd (Pri x))‖ ≤ B₁ * ‖x‖)
    (h2 : ∀ x, ‖Prj (Prd (Pri x))‖ ≤ B₂ * ‖x‖) (h3 : ∀ x, ‖Pri (Prd (Q x))‖ ≤ B₃ * ‖x‖)
    (h4 : ∀ x, ‖Pri (Prd (Prj x))‖ ≤ B₄ * ‖x‖) (x : E) :
    ‖Prd x‖ ≤ (B₁ + B₂ + B₃ + B₄) * ‖x‖ := by
  rw [projection_four_blocks hidem hrel hsum x]
  calc ‖Q (Prd (Pri x)) + Prj (Prd (Pri x)) + Pri (Prd (Q x)) + Pri (Prd (Prj x))‖
      ≤ ‖Q (Prd (Pri x))‖ + ‖Prj (Prd (Pri x))‖ + ‖Pri (Prd (Q x))‖ + ‖Pri (Prd (Prj x))‖ := by
        have a1 := norm_add_le (Q (Prd (Pri x)) + Prj (Prd (Pri x)) + Pri (Prd (Q x)))
          (Pri (Prd (Prj x)))
        have a2 := norm_add_le (Q (Prd (Pri x)) + Prj (Prd (Pri x))) (Pri (Prd (Q x)))
        have a3 := norm_add_le (Q (Prd (Pri x))) (Prj (Prd (Pri x)))
        linarith
    _ ≤ B₁ * ‖x‖ + B₂ * ‖x‖ + B₃ * ‖x‖ + B₄ * ‖x‖ := by
        linarith [h1 x, h2 x, h3 x, h4 x]
    _ = (B₁ + B₂ + B₃ + B₄) * ‖x‖ := by ring

end Projections

/-- **Theorem `centralgraphv4:projections`, dividing by the central gap.** If
`|λᵢ - λⱼ| ≥ g/P` and the numerator is `≤ N/P` (weak row) or `≤ Nμ ≤ N/P` (`μP ≤ 1`), then the
block coefficient is `≤ N/g`. -/
theorem offdiag_block_bound {num gap g N P : ℝ} (hg : 0 < g) (hP : 0 < P)
    (hgap : g / P ≤ |gap|) (hnum : |num| ≤ N / P) : |num / gap| ≤ N / g := by
  have hgP : 0 < g / P := by positivity
  have hpos : 0 < |gap| := lt_of_lt_of_le hgP hgap
  rw [abs_div, div_le_div_iff₀ hpos hg]
  have hN : 0 ≤ N / P := le_trans (abs_nonneg _) hnum
  calc |num| * g ≤ N / P * g := mul_le_mul_of_nonneg_right hnum hg.le
    _ = N * (g / P) := by ring
    _ ≤ N * |gap| := by
        have hN0 : 0 ≤ N := by
          have := mul_nonneg hN hP.le
          rwa [div_mul_cancel₀ N hP.ne'] at this
        exact mul_le_mul_of_nonneg_left hgap hN0

end ThermoBlowup
