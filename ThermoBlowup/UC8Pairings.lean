import ThermoBlowup.UC8Pinned

/-!
# Central pairings, the fast column and input transfer: `uc8:pairings`, `uc8:fastcol`,
`ct17:transfer`

* Lemma `uc8:pairings`: `row_Fa_pairing` (`(λᵢ - 2a)ψᵢ(F_a) = 2μψᵢ(F₀)`), `row_Fa_bound`,
  `weak_cold_chain` (`μ/m_ν(1) ≤ NN₀^L`), `square_gap`, `gaussian_exterior_ratio`,
  `profile_pairing_power` (`P^{3/2-L} ≤ N'μP²`).
* Lemma `uc8:fastcol`: `interval_osc_bound`, `interval_sobolev` (the one-dimensional inequality
  `|I|y(x₀)² ≤ ∫_Iy² + |I|∫_I|2yy'|`), `landau_interpolation`
  (`|y'(x)| ≤ 2M₀/h + hM₂`), `fast_supersolution_decay`, `fast_supersolution_growth`,
  `fast_hot_system`.
* Lemma `ct17:transfer`: `weight_ratio_bound`, `exp_to_power` (`e^{-ak/2} ≤ N^kP^{-k}` from
  `P ≤ Ne^{a/2}`), `cut_inclusion`, `sqrt_E_ratio`, `strip_inclusion`, `quarter_power_ratio`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `uc8:pairings` -/

section Pairings

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Lemma `uc8:pairings`.** If `ψ𝓛 = λψ` and `(𝓛 - 2a)F_a = 2μF₀`, then
`(λ - 2a)ψ(F_a) = 2μψ(F₀)`. -/
theorem row_Fa_pairing (L : X →ₗ[ℝ] X) (ψ : X →ₗ[ℝ] ℝ) {Fa F0 : X} {lam a μ : ℝ}
    (hψ : ∀ x, ψ (L x) = lam * ψ x) (hF : L Fa - (2 * a) • Fa = (2 * μ) • F0) :
    (lam - 2 * a) * ψ Fa = 2 * μ * ψ F0 := by
  have h := congrArg ψ hF
  rw [map_sub, map_smul, map_smul, hψ, smul_eq_mul, smul_eq_mul] at h
  linarith

end Pairings

/-- **Lemma `uc8:pairings`, `|ψᵢ(F_a)| ≤ N(a)μP`.** From `(λ - 2a)ψ(F_a) = 2μψ(F₀)`,
`|λ - 2a| ≥ a > 0` and `|ψ(F₀)| ≤ NP`: `|ψ(F_a)| ≤ 2μNP/a`. -/
theorem row_Fa_bound {lam a μ ψF ψF0 N P : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) (hgap : a ≤ |lam - 2 * a|)
    (h : (lam - 2 * a) * ψF = 2 * μ * ψF0) (hF0 : |ψF0| ≤ N * P) :
    |ψF| ≤ 2 * μ * (N * P) / a := by
  have hpos : 0 < |lam - 2 * a| := lt_of_lt_of_le ha hgap
  have h1 : |lam - 2 * a| * |ψF| = 2 * μ * |ψF0| := by
    rw [← abs_mul, h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * μ)]
  rw [le_div_iff₀ ha]
  have h2 : a * |ψF| ≤ |lam - 2 * a| * |ψF| := mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
  have h3 : 2 * μ * |ψF0| ≤ 2 * μ * (N * P) := mul_le_mul_of_nonneg_left hF0 (by positivity)
  linarith

/-- **Lemma `uc8:pairings`, the weak-row cold integral.** If `μ ≤ N/P^L` and
`m_ν(1) ≥ 1/(N₀P)^L`, then `μ/m_ν(1) ≤ NN₀^L`. -/
theorem weak_cold_chain {μ N P N0 m : ℝ} (L : ℕ) (hP : 0 < P) (hN0 : 0 < N0) (hN : 0 ≤ N)
    (hμ : μ ≤ N / P ^ L) (hm : 1 / (N0 * P) ^ L ≤ m) : μ / m ≤ N * N0 ^ L := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [div_le_iff₀ hm0]
  have h1 : 1 ≤ m * (N0 * P) ^ L := by
    rw [div_le_iff₀ (by positivity)] at hm; linarith
  calc μ ≤ N / P ^ L := hμ
    _ ≤ N / P ^ L * (m * (N0 * P) ^ L) := le_mul_of_one_le_right (by positivity) h1
    _ = N * N0 ^ L * m := by rw [mul_pow]; field_simp

/-- **Lemma `uc8:pairings`, the exterior integral.** `x² - x_c² ≥ 2x_c(x - x_c)`. -/
theorem square_gap (x xc : ℝ) : 2 * xc * (x - xc) ≤ x ^ 2 - xc ^ 2 := by
  nlinarith [sq_nonneg (x - xc)]

/-- **Lemma `uc8:pairings`.** For `c ≥ 0`: `e^{-cx²} ≤ e^{-cx_c²}e^{-2cx_c(x - x_c)}`. -/
theorem gaussian_exterior_ratio {c : ℝ} (hc : 0 ≤ c) (x xc : ℝ) :
    Real.exp (-c * x ^ 2) ≤ Real.exp (-c * xc ^ 2) * Real.exp (-(2 * c * xc * (x - xc))) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left (square_gap x xc) hc
  nlinarith

/-- **Lemma `uc8:pairings`, the profile pairings.** For `P ≥ 1` and `P^{-L} ≤ N'μ`:
`P^{3/2-L} ≤ N'μP²`. -/
theorem profile_pairing_power {P L N' μ : ℝ} (hP : 1 ≤ P) (h : P ^ (-L) ≤ N' * μ) :
    P ^ ((3 : ℝ) / 2 - L) ≤ N' * μ * P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have e : P ^ ((3 : ℝ) / 2 - L) = P ^ ((3 : ℝ) / 2) * P ^ (-L) := by
    rw [← Real.rpow_add hP0]; ring_nf
  have h1 : P ^ ((3 : ℝ) / 2) ≤ P ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
  have h2 : 0 ≤ P ^ (-L) := (Real.rpow_pos_of_pos hP0 _).le
  rw [e]
  have h3 : P ^ ((3 : ℝ) / 2) * P ^ (-L) ≤ P ^ (2 : ℝ) * (N' * μ) :=
    mul_le_mul h1 h (h2) (by positivity)
  have e2 : P ^ (2 : ℝ) = P ^ 2 := by norm_cast
  rw [e2] at h3
  linarith

/-! ### Lemma `uc8:fastcol` -/

/-- **Lemma `uc8:fastcol`, oscillation of `y²`.** For `s₁, s₂ ∈ [α, β]`:
`|y(s₂)² - y(s₁)²| ≤ ∫_α^β|2yy'|`. -/
theorem interval_osc_bound {y y' : ℝ → ℝ} {α β s₁ s₂ : ℝ}
    (hy : ∀ t, HasDerivAt y (y' t) t) (hc : Continuous y')
    (h1 : s₁ ∈ Icc α β) (h2 : s₂ ∈ Icc α β) :
    |y s₂ ^ 2 - y s₁ ^ 2| ≤ ∫ t in α..β, |2 * (y t * y' t)| := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hd : ∀ t, HasDerivAt (fun t => y t ^ 2) (2 * (y t * y' t)) t := by
    intro t
    refine ((hy t).pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hcg : Continuous fun t => 2 * (y t * y' t) := continuous_const.mul (cy.mul hc)
  have key : ∀ a b, a ∈ Icc α β → b ∈ Icc α β → a ≤ b →
      |y b ^ 2 - y a ^ 2| ≤ ∫ t in α..β, |2 * (y t * y' t)| := by
    intro a b ha hb hab
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hcg.intervalIntegrable a b)]
    calc |∫ t in a..b, 2 * (y t * y' t)| ≤ ∫ t in a..b, |2 * (y t * y' t)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in α..β, |2 * (y t * y' t)| :=
          intervalIntegral.integral_mono_interval ha.1 hab hb.2
            (Filter.Eventually.of_forall fun t => abs_nonneg _)
            ((continuous_abs.comp hcg).intervalIntegrable _ _)
  rcases le_total s₁ s₂ with h | h
  · exact key s₁ s₂ h1 h2 h
  · rw [abs_sub_comm]; exact key s₂ s₁ h2 h1 h

/-- **Lemma `uc8:fastcol`, the one-dimensional inequality.** For `x₀ ∈ I = [α, β]`:
`|I|y(x₀)² ≤ ∫_Iy² + |I|∫_I|2yy'|`; with Cauchy–Schwarz (`interval_cs`) this is
`sup_I y² ≤ |I|⁻¹∫_Iy² + 2(∫_Iy²)^{1/2}(∫_Iy'²)^{1/2}`. -/
theorem interval_sobolev {y y' : ℝ → ℝ} {α β x₀ : ℝ} (hαβ : α ≤ β) (hx₀ : x₀ ∈ Icc α β)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hc : Continuous y') :
    (β - α) * y x₀ ^ 2 ≤
      (∫ t in α..β, y t ^ 2) + (β - α) * ∫ t in α..β, |2 * (y t * y' t)| := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  set S := ∫ t in α..β, |2 * (y t * y' t)|
  have hpt : ∀ t ∈ Icc α β, y x₀ ^ 2 ≤ y t ^ 2 + S := by
    intro t ht
    have h1 := interval_osc_bound hy hc ht hx₀
    have h2 := le_abs_self (y x₀ ^ 2 - y t ^ 2)
    linarith
  have hint : ∫ _ in α..β, y x₀ ^ 2 ≤ ∫ t in α..β, (y t ^ 2 + S) :=
    intervalIntegral.integral_mono_on hαβ intervalIntegrable_const
      (((cy.pow 2).add continuous_const).intervalIntegrable _ _) hpt
  have hi1 : IntervalIntegrable (fun t => y t ^ 2) volume α β := (cy.pow 2).intervalIntegrable _ _
  have hsplit : ∫ t in α..β, (y t ^ 2 + S) = (∫ t in α..β, y t ^ 2) + (β - α) * S := by
    have h := intervalIntegral.integral_add (μ := volume) hi1 (intervalIntegrable_const (c := S))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h
  rw [intervalIntegral.integral_const, smul_eq_mul, hsplit] at hint
  linarith

/-- **Lemma `uc8:fastcol`, the interpolation inequality.** If `|y| ≤ M₀` and `|y''| ≤ M₂` on
`[x, x + h]` (`h > 0`), then `|y'(x)| ≤ 2M₀/h + hM₂`; with `h = 1/P` this is
`sup|y'| ≤ 2P sup|y| + P⁻¹sup|y''|`. -/
theorem landau_interpolation {y y' y'' : ℝ → ℝ} {x h M0 M2 : ℝ} (hh : 0 < h)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (y'' t) t)
    (hM0 : ∀ t ∈ Icc x (x + h), |y t| ≤ M0) (hM2 : ∀ t ∈ Icc x (x + h), |y'' t| ≤ M2) :
    |y' x| ≤ 2 * M0 / h + h * M2 := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y y' (by linarith : x < x + h)
    cy.continuousOn (fun t _ => hy t)
  have hxh : x + h - x = h := by ring
  rw [hxh] at hslope
  have h1 : |y' ξ| ≤ 2 * M0 / h := by
    rw [hslope, abs_div, abs_of_pos hh]
    have a1 := hM0 (x + h) ⟨by linarith, le_refl _⟩
    have a2 := hM0 x ⟨le_refl _, by linarith⟩
    have a3 : |y (x + h) - y x| ≤ 2 * M0 := by
      calc |y (x + h) - y x| ≤ |y (x + h)| + |y x| := abs_sub _ _
        _ ≤ 2 * M0 := by linarith
    gcongr
  have h2 : |y' ξ - y' x| ≤ M2 * (ξ - x) := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := y') (f' := y'')
      (s := Icc x ξ) (fun t _ => (hy' t).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hM2 t ⟨ht.1, by linarith [ht.2, hξ.2]⟩)
      (convex_Icc x ξ) (left_mem_Icc.mpr hξ.1.le) (right_mem_Icc.mpr hξ.1.le)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hξ.1] : 0 ≤ ξ - x)]
      at this
  have hM2nn : 0 ≤ M2 := le_trans (abs_nonneg _) (hM2 x ⟨le_refl _, by linarith⟩)
  have h3 : M2 * (ξ - x) ≤ h * M2 := by nlinarith [hξ.2]
  have h4 := abs_sub_abs_le_abs_sub (y' x) (y' ξ)
  rw [abs_sub_comm] at h2
  linarith

/-- **Lemma `uc8:fastcol`, the decaying supersolution.** For `w = e^{-κ(x - x_h)}`
(`w' = -κw`, `w'' = κ²w`), `E ≥ 0`, `μ ≤ λ/2`, `8νκ² ≤ λ` and `8axκ ≤ λ`:
`(λ - μ + E)w - (νw'' - axw') ≥ (λ/4)w`. -/
theorem fast_supersolution_decay {lam μ E ν a x κ xh : ℝ} (hE : 0 ≤ E) (hμ : μ ≤ lam / 2)
    (hκ : 8 * (ν * κ ^ 2) ≤ lam) (hx : 8 * (a * x * κ) ≤ lam) :
    HasDerivAt (fun x => Real.exp (-κ * (x - xh))) (-κ * Real.exp (-κ * (x - xh))) x ∧
      lam / 4 * Real.exp (-κ * (x - xh)) ≤
        (lam - μ + E) * Real.exp (-κ * (x - xh)) -
          (ν * (κ ^ 2 * Real.exp (-κ * (x - xh))) - a * x * (-κ * Real.exp (-κ * (x - xh)))) := by
  constructor
  · have h := (((hasDerivAt_id' x).sub_const xh).const_mul (-κ)).exp
    exact h.congr_deriv (by ring)
  · have hw := Real.exp_pos (-κ * (x - xh))
    set w := Real.exp (-κ * (x - xh))
    have e : (lam - μ + E) * w - (ν * (κ ^ 2 * w) - a * x * (-κ * w)) - lam / 4 * w =
        ((lam / 2 - μ) + E + (lam - 8 * (ν * κ ^ 2)) / 8 + (lam - 8 * (a * x * κ)) / 8) * w := by
      ring
    have hpos : 0 ≤ ((lam / 2 - μ) + E + (lam - 8 * (ν * κ ^ 2)) / 8 +
        (lam - 8 * (a * x * κ)) / 8) * w := by
      apply mul_nonneg _ hw.le
      linarith
    linarith

/-- **Lemma `uc8:fastcol`, the growing supersolution.** For `w = (1 + x)e^{κ(x - X₁)}` with
`w' = (1 + κ(1 + x))e`, `w'' = (2κ + κ²(1 + x))e`, `x, a, κ, E ≥ 0`, `μ ≤ λ/2`, `8νκ² ≤ λ` and
`16νκ ≤ λ`: `(λ - μ + E)w - (νw'' - axw') ≥ (λ/4)w`. -/
theorem fast_supersolution_growth {lam μ E ν a x κ e : ℝ} (he : 0 < e) (hE : 0 ≤ E) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hκ0 : 0 ≤ κ) (hν : 0 ≤ ν) (hμ : μ ≤ lam / 2) (hκ : 8 * (ν * κ ^ 2) ≤ lam)
    (hκ' : 16 * (ν * κ) ≤ lam) :
    lam / 4 * ((1 + x) * e) ≤
      (lam - μ + E) * ((1 + x) * e) -
        (ν * ((2 * κ + κ ^ 2 * (1 + x)) * e) - a * x * ((1 + κ * (1 + x)) * e)) := by
  have hl : 0 ≤ lam := by linarith [mul_nonneg hν hκ0]
  have hin : lam / 4 * (1 + x) ≤ (lam - μ + E) * (1 + x) -
      (ν * (2 * κ + κ ^ 2 * (1 + x)) - a * x * (1 + κ * (1 + x))) := by
    have h1 : 0 ≤ E * (1 + x) := mul_nonneg hE (by linarith)
    have h2 : 0 ≤ a * x * (1 + κ * (1 + x)) := by positivity
    have h3 : 0 ≤ (lam / 8 - ν * κ ^ 2 + (lam / 2 - μ)) * x := by
      apply mul_nonneg _ hx; linarith
    have h4 : 0 ≤ lam / 8 * x := mul_nonneg (by linarith) hx
    nlinarith
  have := mul_le_mul_of_nonneg_right hin he.le
  nlinarith

/-- **Lemma `uc8:fastcol`, the hot values.** `M_u ≤ u_h + εM_v`, `M_v ≤ v_h + CM_u` with
`εC ≤ 1/2` give `M_u ≤ 2(u_h + εv_h)` and `M_v ≤ v_h + 2C(u_h + εv_h)`. -/
theorem fast_hot_system {Mu Mv uh vh ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hεC : ε * C ≤ 1 / 2)
    (hMu : 0 ≤ Mu) (h1 : Mu ≤ uh + ε * Mv) (h2 : Mv ≤ vh + C * Mu) :
    Mu ≤ 2 * (uh + ε * vh) ∧ Mv ≤ vh + 2 * C * (uh + ε * vh) := by
  have h3 : Mu ≤ uh + ε * (vh + C * Mu) := by
    have := mul_le_mul_of_nonneg_left h2 hε; linarith
  have h4 : Mu ≤ 2 * (uh + ε * vh) := by nlinarith
  refine ⟨h4, ?_⟩
  have := mul_le_mul_of_nonneg_left h4 hC
  linarith

/-! ### Lemma `ct17:transfer` -/

/-- **Lemma `ct17:transfer` (a), the Gaussian part.** For `|a_s - a_r| ≤ 1` and `|x| ≤ R₀`:
`m_s/m_r = e^{-(a_s - a_r)x²/2} ≤ e^{R₀²/2}`. -/
theorem weight_ratio_bound {as ar x R0 : ℝ} (ha : |as - ar| ≤ 1) (hx : |x| ≤ R0) :
    Real.exp (-((as - ar) * x ^ 2) / 2) ≤ Real.exp (R0 ^ 2 / 2) := by
  apply Real.exp_le_exp.mpr
  have hx2 : x ^ 2 ≤ R0 ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h1 : -((as - ar) * x ^ 2) ≤ |as - ar| * x ^ 2 := by
    have := neg_abs_le (as - ar)
    nlinarith [sq_nonneg x]
  have h2 : |as - ar| * x ^ 2 ≤ 1 * R0 ^ 2 :=
    mul_le_mul ha hx2 (sq_nonneg _) zero_le_one
  linarith

/-- **Lemma `ct17:transfer` (a), Gaussian smallness as a power.** If `0 < P ≤ Ne^{a/2}` and
`k ≥ 0`, then `e^{-ak/2} ≤ N^kP^{-k}`. -/
theorem exp_to_power {P N a k : ℝ} (hP : 0 < P) (hPN : P ≤ N * Real.exp (a / 2)) (hk : 0 ≤ k) :
    Real.exp (-(a * k) / 2) ≤ N ^ k * P ^ (-k) := by
  have hN : 0 < N := by
    rcases le_or_gt N 0 with h | h
    · nlinarith [Real.exp_pos (a / 2)]
    · exact h
  have h1 : P ^ k ≤ (N * Real.exp (a / 2)) ^ k := Real.rpow_le_rpow hP.le hPN hk
  rw [Real.mul_rpow hN.le (Real.exp_pos _).le, ← Real.exp_mul] at h1
  have hPk : 0 < P ^ k := Real.rpow_pos_of_pos hP k
  rw [Real.rpow_neg hP.le, ← div_eq_mul_inv, le_div_iff₀ hPk]
  have e : Real.exp (-(a * k) / 2) * Real.exp (a / 2 * k) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(a * k) / 2)).le
  nlinarith [Real.exp_pos (-(a * k) / 2), Real.rpow_pos_of_pos hN k]

/-- **Lemma `ct17:transfer` (a), the fuel tail.** With `K_out = 8(K_in + |c₀| + 1)`,
`0 ≤ ρ = P_s/P_r ≤ 2`, `0 ≤ ℓ_r ≤ 2ℓ_s`, `ℓ_s ≥ 1`, `K_in ≥ 0`:
`K_outℓ_s - c₀ ≥ ρ(K_inℓ_r - c₀)`, i.e. `x_s(K_out) ≥ x_r(K_in)`. -/
theorem cut_inclusion {Kin c0 ρ ℓr ℓs : ℝ} (hK : 0 ≤ Kin) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2)
    (hℓr0 : 0 ≤ ℓr) (hℓr : ℓr ≤ 2 * ℓs) (hℓs : 1 ≤ ℓs) :
    ρ * (Kin * ℓr - c0) ≤ 8 * (Kin + |c0| + 1) * ℓs - c0 := by
  have h1 : ρ * (Kin * ℓr - c0) ≤ ρ * (Kin * ℓr + |c0|) :=
    mul_le_mul_of_nonneg_left (by linarith [neg_abs_le c0]) hρ0
  have h2 : ρ * (Kin * ℓr + |c0|) ≤ 2 * (Kin * (2 * ℓs) + |c0|) := by
    apply mul_le_mul hρ _ (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_left hℓr hK
    linarith
  have h3 : |c0| ≤ |c0| * ℓs := le_mul_of_one_le_right (abs_nonneg _) hℓs
  have h4 : c0 ≤ |c0| := le_abs_self c0
  linarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ ℓs), abs_nonneg c0]

/-- **Lemma `ct17:transfer` (b).** If `|w_r - w_s| ≤ Mδ` (`E = e^w`), then
`√(E_r/E_s) ≤ e^{Mδ}`. -/
theorem sqrt_E_ratio {wr ws M δ : ℝ} (hMδ : 0 ≤ M * δ) (h : |wr - ws| ≤ M * δ) :
    √(Real.exp wr / Real.exp ws) ≤ Real.exp (M * δ) := by
  rw [← Real.exp_sub, Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := (abs_le.mp h).2
  linarith

/-- **Lemma `ct17:transfer` (c), the strip inclusion.** With `η_r = c₀ + ρ'(η_s - c₀)`,
`0 ≤ ρ' ≤ 2`, `|η_s| ≤ Kℓ_s`, `ℓ_s ≤ 2ℓ_r`, `ℓ_r ≥ 1`, `K ≥ 0`:
`|η_r| ≤ (4K + 3|c₀| + 1)ℓ_r`, i.e. `I_{K,s} ⊂ I_{K',r}`. -/
theorem strip_inclusion {c0 ρ' ηs K ℓs ℓr : ℝ} (hρ0 : 0 ≤ ρ') (hρ : ρ' ≤ 2) (hK : 0 ≤ K)
    (hη : |ηs| ≤ K * ℓs) (hℓ : ℓs ≤ 2 * ℓr) (hℓr : 1 ≤ ℓr) :
    |c0 + ρ' * (ηs - c0)| ≤ (4 * K + 3 * |c0| + 1) * ℓr := by
  have h1 : |c0 + ρ' * (ηs - c0)| ≤ |c0| + ρ' * (|ηs| + |c0|) := by
    calc |c0 + ρ' * (ηs - c0)| ≤ |c0| + |ρ' * (ηs - c0)| := abs_add_le _ _
      _ = |c0| + ρ' * |ηs - c0| := by rw [abs_mul, abs_of_nonneg hρ0]
      _ ≤ |c0| + ρ' * (|ηs| + |c0|) := by
          gcongr
          exact abs_sub _ _
  have h2 : ρ' * (|ηs| + |c0|) ≤ 2 * (K * (2 * ℓr) + |c0|) := by
    apply mul_le_mul hρ _ (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_left hℓ hK
    linarith
  have h3 : |c0| ≤ |c0| * ℓr := le_mul_of_one_le_right (abs_nonneg _) hℓr
  nlinarith [abs_nonneg c0]

/-- **Lemma `ct17:transfer` (c), `a_s^{-1/4} ≤ 2a_r^{-1/4}`.** For `a_r ≤ 2a_s`, `a_s > 0`. -/
theorem quarter_power_ratio {as ar : ℝ} (has : 0 < as) (har : 0 < ar) (h : ar ≤ 2 * as) :
    as ^ (-(1 : ℝ) / 4) ≤ 2 * ar ^ (-(1 : ℝ) / 4) := by
  have h1 : ar ^ ((1 : ℝ) / 4) ≤ (2 * as) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow har.le h (by norm_num)
  rw [Real.mul_rpow (by norm_num) has.le] at h1
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hA : 0 < as ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos has _
  have hB : 0 < ar ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos har _
  have e1 : as ^ (-(1 : ℝ) / 4) = (as ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg has.le]; ring_nf
  have e2 : ar ^ (-(1 : ℝ) / 4) = (ar ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg har.le]; ring_nf
  rw [e1, e2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hA hB]
  have h3 : ar ^ ((1 : ℝ) / 4) ≤ 2 * as ^ ((1 : ℝ) / 4) := by
    have := mul_le_mul_of_nonneg_right h2 hA.le
    linarith
  linarith

end ThermoBlowup
