import ThermoBlowup.UC8Initial

/-!
# Removing (Q), frame remainders, negligibility and admissibility: `rc9:Qfree`, `rc9:frames`,
`rc9:negl`, `rc9:admissible`

* Proposition `rc9:Qfree`: `eps_weight_limit` (bounds with the weight `1 + x + εw`, uniform in
  `ε`, pass to `1 + x`), `limit_zero_of_sq_integrable` (a limit of `g` with `∫g²w < ∞`, `w ≥ 1`,
  vanishes), `flux_vanishes` (`m_νu' → 0`), `flux_formula` (`g(x) = -∫_x^∞g'`).
* Proposition `rc9:frames`: `edge_flux_bound` (`|χ'(x)| ≤ |χ'(x_c)| + (x_c - x)S/ν` from
  `ν(mχ')' = mF`, `m` decreasing), `layer_ratio_chain` (`|χ| ≤ NAf`).
* Lemma `rc9:negl`: `gaussian_power_identity` (`e^{-aX²/2} = (e^{-a/2})^{X²}`),
  `gaussian_monotone_param`, `pin_support_transfer` (`|η_{s₀}| ≤ 2|c₀| + 1`),
  `dilation_derivative_identity`, `four_quarters`.
* Theorem `rc9:admissible`: `fuel_positivity_margin`, `temperature_positivity`,
  `layer_decay_one`.
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Proposition `rc9:Qfree` -/

/-- **Proposition `rc9:Qfree` (i), letting `ε → 0`.** If `|u| ≤ A(1 + x + εw)` for every
`ε > 0` (`A, w ≥ 0`), then `|u| ≤ A(1 + x)`. -/
theorem eps_weight_limit {u A w x : ℝ} (hA : 0 ≤ A) (hw : 0 ≤ w)
    (h : ∀ ε > 0, |u| ≤ A * (1 + x + ε * w)) : |u| ≤ A * (1 + x) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hε : 0 < δ / (A * w + 1) := by positivity
  have h1 := h _ hε
  have e : A * (1 + x + δ / (A * w + 1) * w) = A * (1 + x) + δ * (A * w / (A * w + 1)) := by
    ring
  have hfrac : A * w / (A * w + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 := mul_le_mul_of_nonneg_left hfrac hδ.le
  linarith

/-- **Proposition `rc9:Qfree` (i), the limit vanishes.** If `g → L` at infinity,
`∫_{x₀}^∞g²w < ∞` and `w ≥ 1` there, then `L = 0`. -/
theorem limit_zero_of_sq_integrable {g w : ℝ → ℝ} {L x₀ : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (hint : IntegrableOn (fun x => g x ^ 2 * w x) (Ioi x₀)) (hw : ∀ x ∈ Ioi x₀, 1 ≤ w x) :
    L = 0 := by
  by_contra hL
  have hL2 : 0 < L ^ 2 / 4 := by positivity
  have hev : ∀ᶠ x in atTop, L ^ 2 / 4 < g x ^ 2 := by
    have h2 : Tendsto (fun x => g x ^ 2) atTop (𝓝 (L ^ 2)) := hg.pow 2
    exact h2.eventually (lt_mem_nhds (by linarith))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  have hconst : IntegrableOn (fun _ : ℝ => L ^ 2 / 4) (Ioi (max R x₀)) := by
    refine Integrable.mono' (hint.mono_set (Ioi_subset_Ioi (le_max_right R x₀)))
      aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx1 : R ≤ x := le_trans (le_max_left R x₀) (le_of_lt hx)
    have hx2 : x ∈ Ioi x₀ := lt_of_le_of_lt (le_max_right R x₀) hx
    have h1 := hR x hx1
    have h2 := hw x hx2
    rw [Real.norm_eq_abs, abs_of_pos hL2]
    nlinarith [sq_nonneg (g x)]
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h | h
  · exact absurd (eNorm_eq_zero.mp h) hL2.ne'
  · rw [Real.volume_Ioi] at h; exact lt_irrefl _ h

/-- **Proposition `rc9:Qfree` (i), the flux at infinity.** If `g'` is integrable on `(x₀, ∞)`
(so `g` has a limit) and `∫g²w < ∞` with `w ≥ 1` (e.g. `g = m_νu'`, `w = m/m_ν²`), then
`g → 0`. -/
theorem flux_vanishes {g g' w : ℝ → ℝ} {x₀ : ℝ} (hd : ∀ x ∈ Ioi x₀, HasDerivAt g (g' x) x)
    (hg' : IntegrableOn g' (Ioi x₀)) (hint : IntegrableOn (fun x => g x ^ 2 * w x) (Ioi x₀))
    (hw : ∀ x ∈ Ioi x₀, 1 ≤ w x) : Tendsto g atTop (𝓝 0) := by
  have h := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hd hg'
  have h0 := limit_zero_of_sq_integrable h hint hw
  rwa [h0] at h

/-- **Proposition `rc9:Qfree` (i), the flux formula.** `g(x) = -∫_x^∞g'` when `g → 0`. -/
theorem flux_formula {g g' : ℝ → ℝ} {x : ℝ} (hd : ∀ y ∈ Ici x, HasDerivAt g (g' y) y)
    (hg' : IntegrableOn g' (Ioi x)) (hlim : Tendsto g atTop (𝓝 0)) :
    g x = -∫ y in Ioi x, g' y := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hg' hlim]; ring

/-! ### Proposition `rc9:frames` -/

/-- **Proposition `rc9:frames` (c), the edge layer.** If `G = mχ'` satisfies `νG' = mF`, `m` is
positive, continuous and decreasing on `[x, x_c]`, and `|F| ≤ S` there, then
`|χ'(x)| ≤ |χ'(x_c)| + (x_c - x)S/ν`. -/
theorem edge_flux_bound {G m F : ℝ → ℝ} {x xc ν S c' cc' : ℝ} (hxxc : x ≤ xc) (hν : 0 < ν)
    (hG : ∀ t, HasDerivAt G (m t * F t / ν) t) (hm : Continuous m) (hF : Continuous F)
    (hpos : ∀ t, 0 < m t) (hanti : AntitoneOn m (Icc x xc)) (hS : ∀ t ∈ Icc x xc, |F t| ≤ S)
    (hGx : G x = m x * c') (hGc : G xc = m xc * cc') :
    |c'| ≤ |cc'| + (xc - x) * S / ν := by
  have hcont : Continuous fun t => m t * F t / ν := (hm.mul hF).div_const ν
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (hcont.intervalIntegrable x xc)
  have hbound : |∫ t in x..xc, m t * F t / ν| ≤ m x * ((xc - x) * S / ν) := by
    calc |∫ t in x..xc, m t * F t / ν| ≤ ∫ t in x..xc, |m t * F t / ν| :=
          intervalIntegral.abs_integral_le_integral_abs hxxc
      _ ≤ ∫ _ in x..xc, m x * S / ν := by
          apply intervalIntegral.integral_mono_on hxxc
            ((continuous_abs.comp hcont).intervalIntegrable _ _) intervalIntegrable_const
          intro t ht
          show |m t * F t / ν| ≤ m x * S / ν
          rw [abs_div, abs_mul, abs_of_pos (hpos t), abs_of_pos hν,
            div_le_div_iff_of_pos_right hν]
          exact mul_le_mul (hanti ⟨le_refl x, hxxc⟩ ht ht.1) (hS t ht) (abs_nonneg _)
            (hpos x).le
      _ = m x * ((xc - x) * S / ν) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hmx := hpos x
  have hmc : m xc ≤ m x := hanti ⟨le_refl x, hxxc⟩ ⟨hxxc, le_refl xc⟩ hxxc
  have heq : m x * c' = m xc * cc' - ∫ t in x..xc, m t * F t / ν := by
    rw [hint, hGx, hGc]; ring
  have h1 : |m x * c'| ≤ m xc * |cc'| + m x * ((xc - x) * S / ν) := by
    rw [heq]
    calc |m xc * cc' - ∫ t in x..xc, m t * F t / ν| ≤
          |m xc * cc'| + |∫ t in x..xc, m t * F t / ν| := abs_sub _ _
      _ ≤ m xc * |cc'| + m x * ((xc - x) * S / ν) := by
          rw [abs_mul, abs_of_pos (hpos xc)]; linarith
  rw [abs_mul, abs_of_pos hmx] at h1
  have h2 : m xc * |cc'| ≤ m x * |cc'| := mul_le_mul_of_nonneg_right hmc (abs_nonneg _)
  have h3 : m x * |c'| ≤ m x * (|cc'| + (xc - x) * S / ν) := by linarith
  exact le_of_mul_le_mul_left h3 hmx

/-- **Proposition `rc9:frames` (c), values on the layer.** `|χ| ≤ A(1 + P(x_c - x))` and
`f ≥ 1 + (x_c - x)P/N` (`N ≥ 1`, `A ≥ 0`) give `|χ_u| ≤ NAf = θf`. -/
theorem layer_ratio_chain {χ A P xc x f N : ℝ} (hN : 1 ≤ N) (hA : 0 ≤ A)
    (hχ : |χ| ≤ A * (1 + P * (xc - x))) (hf : 1 + (xc - x) * P / N ≤ f) : |χ| ≤ N * A * f := by
  have hN0 : 0 < N := by linarith
  have h1 : 1 + P * (xc - x) ≤ N * f := by
    have := mul_le_mul_of_nonneg_left hf hN0.le
    have e : N * (1 + (xc - x) * P / N) = N + (xc - x) * P := by field_simp
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 hA
  nlinarith

/-! ### Lemma `rc9:negl` -/

/-- **Lemma `rc9:negl`, `m_{s₀}(X_c) = m_{s₀}(1)^{X_c²}`.** `e^{-(a/2)X²} = (e^{-a/2})^{X²}`. -/
theorem gaussian_power_identity (a X : ℝ) :
    Real.exp (-(a / 2) * X ^ 2) = Real.exp (-(a / 2)) ^ (X ^ 2) := Real.exp_mul _ _

/-- **Lemma `rc9:negl`, `m_s(X_c) ≤ m_{s₀}(X_c)`** since `a_s ≥ a₀`. -/
theorem gaussian_monotone_param {a0 as X : ℝ} (h : a0 ≤ as) :
    Real.exp (-(as / 2) * X ^ 2) ≤ Real.exp (-(a0 / 2) * X ^ 2) := by
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right h (sq_nonneg X)
  nlinarith

/-- **Lemma `rc9:negl`, the pin.** With `η_{s₀} = c₀ + ρ(η_s - c₀)`, `0 ≤ ρ = P₀/P_s ≤ 1` and
`|η_s| ≤ 1`: `|η_{s₀}| ≤ 2|c₀| + 1`. -/
theorem pin_support_transfer {c0 ρ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hη : |η| ≤ 1) :
    |c0 + ρ * (η - c0)| ≤ 2 * |c0| + 1 := by
  calc |c0 + ρ * (η - c0)| ≤ |c0| + |ρ * (η - c0)| := abs_add_le _ _
    _ = |c0| + ρ * |η - c0| := by rw [abs_mul, abs_of_nonneg hρ0]
    _ ≤ |c0| + 1 * (|η| + |c0|) := by
        gcongr
        exact abs_sub _ _
    _ ≤ 2 * |c0| + 1 := by linarith

/-- **Lemma `rc9:negl`, the dilated cutoff.** `∂_x[χ(λx)] = λχ'(λx)` and
`x·λχ'(λx) = (λx)χ'(λx)`; so `|x∂_xχ(λx)| ≤ sup_y|yχ'(y)|`. -/
theorem dilation_derivative_identity {χ χ' : ℝ → ℝ} {lam x C : ℝ}
    (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hC : ∀ y, |y * χ' y| ≤ C) :
    HasDerivAt (fun x => χ (lam * x)) (χ' (lam * x) * lam) x ∧
      |x * (χ' (lam * x) * lam)| ≤ C := by
  refine ⟨(hχ (lam * x)).comp x ((hasDerivAt_id' x).const_mul lam |>.congr_deriv (by ring)), ?_⟩
  have e : x * (χ' (lam * x) * lam) = (lam * x) * χ' (lam * x) := by ring
  rw [e]
  exact hC _

/-- **Lemma `rc9:negl`, the four contributions.** Each `≤ (1/4)P₀^{-H₀}(P_s/P₀)^{H+4}`, so the sum
is `≤ P₀^{-H₀}(P_s/P₀)^{H+4}`. -/
theorem four_quarters {c1 c2 c3 c4 B : ℝ} (h1 : c1 ≤ B / 4) (h2 : c2 ≤ B / 4) (h3 : c3 ≤ B / 4)
    (h4 : c4 ≤ B / 4) : c1 + c2 + c3 + c4 ≤ B := by linarith

/-! ### Theorem `rc9:admissible` -/

/-- **Theorem `rc9:admissible` (a), the fuel sign.** `|z_u| ≤ f/2` gives
`f/2 ≤ f + z_u ≤ 2f` (`f ≥ 0`). -/
theorem fuel_positivity_margin {f z : ℝ} (hf : 0 ≤ f) (hz : |z| ≤ f / 2) :
    f / 2 ≤ f + z ∧ f + z ≤ 2 * f := by
  have := abs_le.mp hz
  constructor <;> linarith [this.1, this.2]

/-- **Theorem `rc9:admissible` (a), the temperature sign.** With `q > 0`, `|y_h + z_v| ≤ M` and
`M/q ≤ Θ/2`: `Θ + (y_h + z_v)/q ≥ Θ/2`. -/
theorem temperature_positivity {Θ yz q M : ℝ} (hq : 0 < q) (hM : |yz| ≤ M) (hMq : M / q ≤ Θ / 2) :
    Θ / 2 ≤ Θ + yz / q := by
  have h1 : -M ≤ yz := (abs_le.mp hM).1
  have h2 : -M / q ≤ yz / q := div_le_div_of_nonneg_right h1 hq.le
  have e : -M / q = -(M / q) := by ring
  linarith

/-- **Theorem `rc9:admissible` (e).** If `log P ≤ k d` (`P > 0`), then `Pe^{-kd} ≤ 1`. -/
theorem layer_decay_one {P k d : ℝ} (hP : 0 < P) (h : Real.log P ≤ k * d) :
    P * Real.exp (-(k * d)) ≤ 1 := by
  rw [← Real.exp_log hP, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  linarith

end ThermoBlowup
