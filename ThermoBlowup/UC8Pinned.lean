import ThermoBlowup.FimiDensity

/-!
# Pinned eigenvectors, the fast eigenpair and the weak row: `uc8:pinned`, `uc8:fast`,
`uc8:weakrow`

* Theorem `uc8:pinned`: `Dtilde_equation` (equation `uc8:Dtilde`), `half_absorb`,
  `cold_power_absorb` (`C P^{L+3}/P^K ≤ C/P²` for `K ≥ L + 5`), `pinned_hot_system`,
  `linear_gaussian_tail` (`∫_x^∞(1+y)e^{-cy²} ≤ e^{-cx²}(1+x)/(2cx)`), `augmented_k_lower`
  (`|c|/2 ≤ |Pc/(λ + P)|`), `rj_chain` (equation `uc8:rj`).
* Lemma `uc8:fast`: `fast_energy_chain`, `gaussian_weight_param_deriv`, `gamma_fast_formula`,
  `gamma_fast_bound`, `strip_change_of_variables_eta` (`∫|φ|²dη = P∫|φ|²dx`), `fast_k_bounds`.
* Lemma `uc8:weakrow`: `volterra_kernel_bound` (`k₁(x,r) ≤ m(r)x/m(x)`), `strip_value_chain`,
  `weakrow_hot_absorb`, `pu_from_pv`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Theorem `uc8:pinned` -/

/-- **Theorem `uc8:pinned`, equation `uc8:Dtilde`.** With `A_d y = dy'' - axy'`, `Lν = 1` and the
eigen-equations `(λ - μ - A_ν)u = -R`, `(λ - A₁)v = LR`, the sum `D̃ = u + v` satisfies
`(λ - A₁)D̃ = -(L - 1)(λu + axu') + Lμu`. -/
theorem Dtilde_equation {lam μ ν L a x u u' u'' v v' v'' R : ℝ} (hLν : L * ν = 1)
    (h1 : (lam - μ) * u - (ν * u'' - a * x * u') = -R)
    (h2 : lam * v - (v'' - a * x * v') = L * R) :
    lam * (u + v) - ((u'' + v'') - a * x * (u' + v')) =
      -((L - 1) * (lam * u + a * x * u')) + L * μ * u := by
  linear_combination L * h1 + h2 + u'' * hLν

/-- **Theorem `uc8:pinned`, absorption.** `𝔐 ≤ A + δ𝔐` with `δ ≤ 1/2` gives `𝔐 ≤ 2A`. -/
theorem half_absorb {M A δ : ℝ} (hM : 0 ≤ M) (hδ : δ ≤ 1 / 2) (h : M ≤ A + δ * M) : M ≤ 2 * A := by
  nlinarith

/-- **Theorem `uc8:pinned`, Step 1.** For `P ≥ 1` and `K ≥ L + 5`:
`C·P^{L+3}/P^K ≤ C/P²`. -/
theorem cold_power_absorb {C P : ℝ} {L K : ℕ} (hC : 0 ≤ C) (hP : 1 ≤ P) (hK : L + 5 ≤ K) :
    C * P ^ (L + 3) / P ^ K ≤ C / P ^ 2 := by
  have hP0 : 0 < P := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : P ^ (L + 3) * P ^ 2 ≤ P ^ K := by
    rw [← pow_add]; exact pow_le_pow_right₀ hP (by omega)
  calc C * P ^ (L + 3) * P ^ 2 = C * (P ^ (L + 3) * P ^ 2) := by ring
    _ ≤ C * P ^ K := mul_le_mul_of_nonneg_left h hC

/-- **Theorem `uc8:pinned`, Step 2, the hot two-by-two system.** If
`M_u ≤ u₀ + ε(M_D + M_u)`, `M_D ≤ D₀ + KM_u + δM_D`, `δ ≤ 1/2`, `ε(2K + 1) ≤ 1/2` and
`8εK ≤ 2`, then `M_u ≤ 2u₀ + 4εD₀` and `M_D ≤ 4D₀ + 4Ku₀`. -/
theorem pinned_hot_system {Mu MD u0 D0 ε δ K : ℝ} (hMu : 0 ≤ Mu) (hMD : 0 ≤ MD) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hD0 : 0 ≤ D0) (hδ : δ ≤ 1 / 2) (hεK : ε * (2 * K + 1) ≤ 1 / 2)
    (hεK' : 8 * ε * K ≤ 2) (h1 : Mu ≤ u0 + ε * (MD + Mu)) (h2 : MD ≤ D0 + K * Mu + δ * MD) :
    Mu ≤ 2 * u0 + 4 * ε * D0 ∧ MD ≤ 4 * D0 + 4 * K * u0 := by
  have hMD2 : MD ≤ 2 * D0 + 2 * K * Mu := by nlinarith
  have h3 : Mu ≤ u0 + ε * (2 * D0 + 2 * K * Mu + Mu) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right hMD2 Mu) hε
    linarith
  have hMu2 : Mu ≤ 2 * u0 + 4 * ε * D0 := by nlinarith
  refine ⟨hMu2, ?_⟩
  have h4 : 2 * K * Mu ≤ 2 * K * (2 * u0 + 4 * ε * D0) := mul_le_mul_of_nonneg_left hMu2 (by positivity)
  have h5 : 8 * ε * K * D0 ≤ 2 * D0 := mul_le_mul_of_nonneg_right hεK' hD0
  nlinarith

/-- **Theorem `uc8:pinned`, Step 2, the linear Gaussian tail.** For `c, x > 0`:
`∫_x^∞(1 + y)e^{-cy²}dy ≤ e^{-cx²}(1 + x)/(2cx)`. -/
theorem linear_gaussian_tail {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ∫ y in Ioi x, (1 + y) * Real.exp (-c * y ^ 2) ≤
      Real.exp (-c * x ^ 2) * (1 + x) / (2 * c * x) := by
  have e : (fun y : ℝ => (1 + y) * Real.exp (-c * y ^ 2)) =
      fun y => Real.exp (-c * y ^ 2) + y * Real.exp (-c * y ^ 2) := by funext y; ring
  rw [e, integral_add (integrable_exp_neg_mul_sq hc).integrableOn
    (integrable_mul_exp_neg_mul_sq hc).integrableOn, gaussian_flux_tail hc x]
  have hm := mills_ratio hc hx
  have e2 : Real.exp (-c * x ^ 2) * (1 + x) / (2 * c * x) =
      Real.exp (-c * x ^ 2) / (2 * c * x) + Real.exp (-c * x ^ 2) / (2 * c) := by
    field_simp
  linarith

/-- **Theorem `uc8:pinned`, equation `uc8:rj`, the lower bound.** If `|λ| ≤ P`, `P > 0` and
`λ + P ≠ 0`, then `|c|/2 ≤ |Pc/(λ + P)| = |k|`. -/
theorem augmented_k_lower {lam P c : ℝ} (hP : 0 < P) (hl : |lam| ≤ P) (hne : lam + P ≠ 0) :
    |c| / 2 ≤ |P * c / (lam + P)| := by
  have hpos : 0 < |lam + P| := abs_pos.mpr hne
  have hle : |lam + P| ≤ 2 * P := by
    calc |lam + P| ≤ |lam| + |P| := abs_add_le _ _
      _ ≤ 2 * P := by rw [abs_of_pos hP]; linarith
  rw [abs_div, abs_mul, abs_of_pos hP, le_div_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle (abs_nonneg c)
  nlinarith

/-- **Theorem `uc8:pinned`, equation `uc8:rj`.** `‖Φ‖ ≤ Nϖa|c|` and `‖ψ‖ ≤ CN/(√P|c|)` (from
`‖Π‖ = ‖φ‖‖ψ‖ ≤ C` and `‖φ‖ ≥ √P|c|/N`) give `𝔯 = ‖Φ‖‖ψ‖ ≤ CN²ϖa/√P`. -/
theorem rj_chain {Φn ψn N ϖ a c C sP : ℝ} (hc : 0 < |c|) (hsP : 0 < sP) (hN : 0 ≤ N)
    (hϖ : 0 ≤ ϖ) (ha : 0 ≤ a) (hψ0 : 0 ≤ ψn) (hΦ : Φn ≤ N * ϖ * a * |c|)
    (hψ : ψn ≤ C * N / (sP * |c|)) : Φn * ψn ≤ C * N ^ 2 * ϖ * a / sP := by
  have h := mul_le_mul hΦ hψ hψ0 (by positivity)
  calc Φn * ψn ≤ N * ϖ * a * |c| * (C * N / (sP * |c|)) := h
    _ = C * N ^ 2 * ϖ * a / sP := by field_simp

/-! ### Lemma `uc8:fast` -/

/-- **Lemma `uc8:fast`, the energy chain.** If `ν‖Y'‖² ≤ ‖g‖‖Y‖ + CP²‖Y‖²` and
`‖Y‖ ≤ CP⁻²‖g‖`, then `ν‖Y'‖² ≤ (C + C³)‖g‖²/P²`. -/
theorem fast_energy_chain {ν y' g y C P : ℝ} (hP : 0 < P) (hC : 0 ≤ C) (hg : 0 ≤ g) (hy : 0 ≤ y)
    (h1 : ν * y' ^ 2 ≤ g * y + C * P ^ 2 * y ^ 2) (h2 : y ≤ C / P ^ 2 * g) :
    ν * y' ^ 2 ≤ (C + C ^ 3) * g ^ 2 / P ^ 2 := by
  have hP2 : 0 < P ^ 2 := by positivity
  have a1 : g * y ≤ g * (C / P ^ 2 * g) := mul_le_mul_of_nonneg_left h2 hg
  have a2 : y ^ 2 ≤ (C / P ^ 2 * g) ^ 2 := pow_le_pow_left₀ hy h2 2
  have a3 : C * P ^ 2 * y ^ 2 ≤ C * P ^ 2 * (C / P ^ 2 * g) ^ 2 :=
    mul_le_mul_of_nonneg_left a2 (by positivity)
  have e : g * (C / P ^ 2 * g) + C * P ^ 2 * (C / P ^ 2 * g) ^ 2 = (C + C ^ 3) * g ^ 2 / P ^ 2 := by
    field_simp
  linarith

/-- **Lemma `uc8:fast`, the moving Gaussian weight.** `∂_a e^{-ax²/2} = -(x²/2)e^{-ax²/2}`. -/
theorem gaussian_weight_param_deriv (x a : ℝ) :
    HasDerivAt (fun a => Real.exp (-(x ^ 2 / 2) * a)) (-(x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2) * a))
      a :=
  (((hasDerivAt_id' a).const_mul (-(x ^ 2 / 2))).exp).congr_deriv (by ring)

/-- **Lemma `uc8:fast`, the formula for `γ_f`.** Differentiating `‖φ‖² = 1` with
`φ̇ = SL̇φ + γφ` gives `2(⟨φ, SL̇φ⟩ + γ) - (ȧ/2)‖xφ‖² = 0`, i.e.
`γ = (ȧ/4)‖xφ‖² - ⟨φ, SL̇φ⟩`. -/
theorem gamma_fast_formula {A γ ad X : ℝ} (h : 2 * (A + γ) - ad / 2 * X = 0) :
    γ = ad / 4 * X - A := by linarith

/-- **Lemma `uc8:fast`, `|γ_f| ≤ N(a)`.** `|(ȧ/4)X| ≤ C` and `|A| ≤ CP⁻²(CP + NP²)` give
`|γ| ≤ C + C(C/P + N)`. -/
theorem gamma_fast_bound {γ ad X A C N P : ℝ} (hP : 0 < P) (hγ : γ = ad / 4 * X - A)
    (h1 : |ad / 4 * X| ≤ C) (h2 : |A| ≤ C / P ^ 2 * (C * P + N * P ^ 2)) :
    |γ| ≤ C + C * (C / P + N) := by
  have e : C / P ^ 2 * (C * P + N * P ^ 2) = C * (C / P + N) := by field_simp
  rw [hγ]
  calc |ad / 4 * X - A| ≤ |ad / 4 * X| + |A| := abs_sub _ _
    _ ≤ C + C * (C / P + N) := by linarith

/-- **Lemma `uc8:fast`, the strip change of variables.** With `x = η/P + d`:
`∫_{η₁}^{η₂} f(η/P + d)dη = P∫_{η₁/P+d}^{η₂/P+d} f(x)dx`. -/
theorem strip_change_of_variables_eta (f : ℝ → ℝ) {P : ℝ} (hP : P ≠ 0) (d η₁ η₂ : ℝ) :
    ∫ η in η₁..η₂, f (P⁻¹ * η + d) = P * ∫ x in P⁻¹ * η₁ + d..P⁻¹ * η₂ + d, f x := by
  rw [intervalIntegral.integral_comp_mul_add f (inv_ne_zero hP), inv_inv, smul_eq_mul]

/-- **Lemma `uc8:fast`, `|k_f| ≤ N/(cP)` and `|λ_fk_f| ≤ NP`.** For `λ ≥ cP²` (`c, P > 0`) and
`|ℓφ| ≤ N`, `k = Pℓφ/(λ + P)`. -/
theorem fast_k_bounds {lam P c lφ N : ℝ} (hP : 0 < P) (hc : 0 < c) (hlam : c * P ^ 2 ≤ lam)
    (hl : |lφ| ≤ N) :
    |P * lφ / (lam + P)| ≤ N / (c * P) ∧ |lam * (P * lφ / (lam + P))| ≤ N * P := by
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hden : 0 < lam + P := by linarith
  have hN : 0 ≤ N := le_trans (abs_nonneg _) hl
  constructor
  · rw [abs_div, abs_mul, abs_of_pos hP, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
    have h1 : P * |lφ| * (c * P) ≤ P * N * (c * P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hP.le) (by positivity)
    have h2 : P * N * (c * P) ≤ N * (lam + P) := by nlinarith
    linarith
  · rw [abs_mul, abs_div, abs_mul, abs_of_pos hP, abs_of_pos hden, abs_of_pos hlam0]
    rw [mul_div_assoc', div_le_iff₀ hden]
    have h1 : lam * (P * |lφ|) ≤ lam * (P * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hP.le) hlam0.le
    nlinarith

/-! ### Lemma `uc8:weakrow` -/

/-- **Lemma `uc8:weakrow`, the Volterra kernel.** For `m` continuous, positive and antitone on
`[r, x]` with `0 ≤ r ≤ x`: `k₁(x,r) = m(r)∫_r^x m⁻¹ ≤ m(r)x/m(x)`. -/
theorem volterra_kernel_bound {m : ℝ → ℝ} {r x : ℝ} (hr : 0 ≤ r) (hrx : r ≤ x)
    (hm : Continuous m) (hpos : ∀ t, 0 < m t) (hanti : AntitoneOn m (Icc r x)) :
    m r * ∫ t in r..x, (m t)⁻¹ ≤ m r * (x / m x) := by
  apply mul_le_mul_of_nonneg_left _ (hpos r).le
  have hle : ∫ t in r..x, (m t)⁻¹ ≤ ∫ t in r..x, (m x)⁻¹ := by
    apply intervalIntegral.integral_mono_on hrx
      ((hm.inv₀ fun t => (hpos t).ne').intervalIntegrable _ _) intervalIntegrable_const
    intro t ht
    have := hanti ht ⟨hrx, le_refl x⟩ ht.2
    exact inv_anti₀ (hpos x) this
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have h2 : (x - r) * (m x)⁻¹ ≤ x / m x := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (hpos x).le)
  linarith

/-- **Lemma `uc8:weakrow`, strip values.** `|∂_ηp| ≤ S` on `[η₀, η]` gives
`|p(η)| ≤ |p(η₀)| + (η - η₀)S`. -/
theorem strip_value_chain {p p' : ℝ → ℝ} {η₀ η S : ℝ} (hle : η₀ ≤ η)
    (hd : ∀ t, HasDerivAt p (p' t) t) (hS : ∀ t ∈ Icc η₀ η, |p' t| ≤ S) :
    |p η| ≤ |p η₀| + (η - η₀) * S := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := p) (f' := p')
    (s := Icc η₀ η) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hS t ht) (convex_Icc η₀ η)
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ η - η₀)] at h
  have := abs_sub_abs_le_abs_sub (p η) (p η₀)
  linarith

/-- **Lemma `uc8:weakrow`, the hot side.** `S_v ≤ N + S_v/4 + P⁻²` gives
`S_v ≤ (4/3)(N + P⁻²)`. -/
theorem weakrow_hot_absorb {Sv N P : ℝ} (h : Sv ≤ N + Sv / 4 + 1 / P ^ 2) :
    Sv ≤ 4 / 3 * (N + 1 / P ^ 2) := by linarith

/-- **Lemma `uc8:weakrow`, the fuel component.** `p_u = Lp_v - ς` gives
`|p_u| ≤ L|p_v| + |ς|` (`L ≥ 0`). -/
theorem pu_from_pv {pu pv ς L : ℝ} (hL : 0 ≤ L) (h : pu = L * pv - ς) :
    |pu| ≤ L * |pv| + |ς| := by
  rw [h]
  calc |L * pv - ς| ≤ |L * pv| + |ς| := abs_sub _ _
    _ = L * |pv| + |ς| := by rw [abs_mul, abs_of_nonneg hL]

end ThermoBlowup
