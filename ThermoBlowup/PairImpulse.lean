import ThermoBlowup.ReducedResolvent

/-!
# Pair and impulse responses, frame-row derivatives and the initial tube:
`fimiv7:pair`, `ct17:causal`, `uc8:E3frame`, `rc9:initialstate`

* `pair_response`, `pair_direct`, `pair_moment_integral`, `pair_cost` (Lemma `fimiv7:pair`):
  `k(t) = e^{-Pt}(C + ∫_{t₀}^t e^{Pr}E(r) dr)` solves `k' = E - Pk`; the parameter-difference
  part of `E_st` vanishes at `t = s`, so `E_ss = -ε_sk̄_s`; and if `|E_r| ≤ A(s - r) + B` then
  `|∫_{s₀}^s e^{-P(s-r)}E_r dr| ≤ A/P² + B/P` (the first-moment factor `∫τe^{-Pτ} = P⁻²`).
* `impulse_filter`, `impulse_field`, `causal_A8_eigen`, `causal_A8_pin`, `causal_A8_integral`
  (Proposition `ct17:causal`): the augmented flow of a central impulse, with
  `k = ϖc(e^{-aτ} - e^{-ϖτ})/(ϖ - a)` solving `k' = ϖ(ce^{-aτ} - k)`, `k(0) = 0`, and
  `U - kF = χe^{-aτ} + cF(ϖe^{-ϖτ} - ae^{-aτ})/(ϖ - a)`; for row A8,
  `𝒜QF = 2aQF + 2μQF⁰`, `ℓ(QF) = 1 - Σcᵢdᵢ`, and `∫₀^∞ e^{-2aσ}e^{-P(τ+σ)}dσ = e^{-Pτ}/(2a + P)`.
* `family_identity_deriv`, `E3_LdotFa`, `E3_Y_equation`, `E3_decomposition`
  (Proposition `uc8:E3frame`): differentiating `𝓛F_a = 2aF_a + 2μF₀` along a `C¹` family gives
  `𝓛̇F_a = (2a - 𝓛)Ḟ_a + 2ȧF_a + 2μ̇F₀ + 2μḞ₀`, hence `(uc8:LdotFa)`; the corrector
  `Y = S_jR - ϖ₀F_a` satisfies `(λ_j - 𝓛)Y = (I - Π_j)R - ϖ₀[(λ_j - 2a)F_a - 2μF₀]`; and
  `𝓛̇S_jR = ȧDY + C_rh[Y] + μ̇E₁₁Y + ϖ₀𝓛̇F_a`.
* `initialstate_W` (Proposition `rc9:initialstate`): for `R = Σⱼαⱼφⱼ + q` and `k = ℓR`,
  `W = R - kF_a = Σⱼαⱼχⱼ + q - (ℓq)F_a` with `χⱼ = φⱼ - (ℓφⱼ)F_a`, and `k' = P(ℓR - k) = 0`.

> **Lemma `fimiv7:pair`.** The pair source `(-F_sE_st, E_st)` has the zero-data causal response
> `k_pair(t) = ∫_{-∞}^t e^{-P_s(t-r)}E_sr dr`, `W_pair = -F_sk_pair`, `k'_pair = E_st - P_sk_pair`;
> `E_ss = -ε_sk̄_s`; `|E_st| ≤ N(a_s)P_s^θe_s|t - s|C_ZΔ_s + ε_tKΔ_t`, and
> `‖W_pair(s)‖ + |k_pair(s)| + |k'_pair(s)| ≤ N(a_s)[e_sP_s^{θ-1}C_Z + ε_sK]Δ_s`.

> **Proposition `ct17:causal`.** (ii) `(φ_i(s), 0)` is a combination of eigenvectors of `B_s`
> with eigenvalues `-a_s`, `-P_s`; the flow is `U = φ_ie^{-aτ}`,
> `k = ϖc_i(e^{-aτ} - e^{-ϖτ})/(ϖ - a)`, `W = χ_ie^{-aτ} + c_iF_s(ϖe^{-ϖτ} - ae^{-aτ})/(ϖ - a)`.
> (iii) `e^{τB_s}P_s⁻(Q_sF_s, 0) = (j_F/(2a_s + P_s))e^{-P_sτ}(-F_s, 1) - 2μ_s∫₀^∞e^{-2a_sσ}
> e^{(τ+σ)B_s}P_s⁻(Q_sF⁰_s, 0)dσ`, `j_F = -P_sℓ_s(Q_sF_s) = -P_s(1 - Σcᵢdᵢ)`.

> **Proposition `uc8:E3frame`.** `‖Φ_j‖_𝒴|ψ_j(𝓛̇S_jR)| ≤ N(a)ϖ_j[‖(1+x)R‖_{X²} + ‖R‖_𝒢/√P]`.

> **Proposition `rc9:initialstate`.** At `s = s₀`: `‖W‖_{Y₀} ≤ Δ/8`, `|k| ≤ Δ/8`, `k' = 0`, ….
> *Proof.* `R(s₀) = Σⱼαⱼφⱼ + Qu₀`, `k(s₀) = ℓR(s₀)`, `W(s₀) = Σⱼαⱼχⱼ + Qu₀ - (ℓQu₀)F_a`, ….
-/

namespace ThermoBlowup

open Set MeasureTheory

/-! ### `fimiv7:pair` -/

/-- **Lemma `fimiv7:pair`, the response.** `k(t) = e^{-Pt}(C + ∫_{t₀}^t e^{Pr}E(r) dr)` solves
`k' = E - Pk`; the zero-data causal response is the case `C = ∫_{-∞}^{t₀} e^{Pr}E(r) dr`. -/
theorem pair_response {E : ℝ → ℝ} (hE : Continuous E) (P C t₀ t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(P * t)) * (C + ∫ r in t₀..t, Real.exp (P * r) * E r))
      (E t - P * (Real.exp (-(P * t)) * (C + ∫ r in t₀..t, Real.exp (P * r) * E r))) t := by
  have h1 : HasDerivAt (fun t => Real.exp (-(P * t))) (Real.exp (-(P * t)) * -(P * 1)) t :=
    ((hasDerivAt_id' t).const_mul P).neg.exp
  have hcont : Continuous (fun r => Real.exp (P * r) * E r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hE
  have h2 : HasDerivAt (fun t => C + ∫ r in t₀..t, Real.exp (P * r) * E r)
      (Real.exp (P * t) * E t) t :=
    (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add C
  have h3 := h1.mul h2
  have hee : Real.exp (-(P * t)) * Real.exp (P * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  convert h3 using 1
  linear_combination (-(E t)) * hee

/-- **Lemma `fimiv7:pair`, the direct term.** The parameter-difference part of
`E_st = (P_tℓ_t - P_sℓ_s)W̄_t - ε_tk̄_t` vanishes at `t = s`: `E_ss = -ε_sk̄_s`. -/
theorem pair_direct {V : Type*} [AddCommGroup V] [Module ℝ V] (ℓ : V →ₗ[ℝ] ℝ) (P ε k : ℝ)
    (W : V) : P * ℓ W - P * ℓ W - ε * k = -(ε * k) := by
  ring

/-- **Lemma `fimiv7:pair`, the moment integral.** For `P > 0`,
`∫_{s₀}^s e^{-P(s-r)}(A(s - r) + B) dr = A/P² + B/P - e^{-P(s-s₀)}(A(s - s₀)/P + A/P² + B/P)`. -/
theorem pair_moment_integral {A B P s s₀ : ℝ} (hP : 0 < P) :
    ∫ r in s₀..s, Real.exp (-(P * (s - r))) * (A * (s - r) + B) =
      (A / P ^ 2 + B / P) -
        Real.exp (-(P * (s - s₀))) * (A * (s - s₀) / P + A / P ^ 2 + B / P) := by
  have hP0 : P ≠ 0 := hP.ne'
  have hderiv : ∀ r ∈ uIcc s₀ s, HasDerivAt
      (fun r => Real.exp (-(P * (s - r))) * (A * (s - r) / P + A / P ^ 2 + B / P))
      (Real.exp (-(P * (s - r))) * (A * (s - r) + B)) r := by
    intro r _
    have h1 : HasDerivAt (fun r => Real.exp (-(P * (s - r))))
        (Real.exp (-(P * (s - r))) * -(P * -1)) r :=
      (((hasDerivAt_id' r).const_sub s).const_mul P).neg.exp
    have h2 : HasDerivAt (fun r => A * (s - r) / P + A / P ^ 2 + B / P) (A * -1 / P) r :=
      ((((hasDerivAt_id' r).const_sub s).const_mul A).div_const P).add_const _ |>.add_const _
    convert h1.mul h2 using 1
    field_simp
    ring
  have hcont : Continuous (fun r => Real.exp (-(P * (s - r))) * (A * (s - r) + B)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, zero_div, zero_add]

/-- **Lemma `fimiv7:pair`, equation `fimiv7:paircost`.** If `|E_r| ≤ A(s - r) + B` on
`[s₀, s]` with `A, B ≥ 0`, then `|∫_{s₀}^s e^{-P(s-r)}E_r dr| ≤ A/P² + B/P`. -/
theorem pair_cost {E : ℝ → ℝ} {A B P s s₀ : ℝ} (hP : 0 < P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hss : s₀ ≤ s) (hE : ContinuousOn E (Icc s₀ s))
    (hbound : ∀ r ∈ Icc s₀ s, |E r| ≤ A * (s - r) + B) :
    |∫ r in s₀..s, Real.exp (-(P * (s - r))) * E r| ≤ A / P ^ 2 + B / P := by
  have hw : Continuous (fun r => Real.exp (-(P * (s - r)))) := by fun_prop
  have hf : ContinuousOn (fun r => Real.exp (-(P * (s - r))) * E r) (uIcc s₀ s) := by
    rw [uIcc_of_le hss]
    exact hw.continuousOn.mul hE
  have hg : Continuous (fun r => Real.exp (-(P * (s - r))) * (A * (s - r) + B)) := by
    fun_prop
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (f := fun r => Real.exp (-(P * (s - r))) * E r) (μ := volume) hss
  have h2 : ∫ r in s₀..s, |Real.exp (-(P * (s - r))) * E r| ≤
      ∫ r in s₀..s, Real.exp (-(P * (s - r))) * (A * (s - r) + B) := by
    apply intervalIntegral.integral_mono_on hss
    · exact (hf.intervalIntegrable).abs
    · exact hg.intervalIntegrable _ _
    · intro r hr
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hbound r hr) (Real.exp_pos _).le
  rw [pair_moment_integral hP] at h2
  have hd : 0 ≤ s - s₀ := sub_nonneg.mpr hss
  have h3 : 0 ≤ A * (s - s₀) / P + A / P ^ 2 + B / P := by
    have := div_nonneg (mul_nonneg hA hd) hP.le
    have := div_nonneg hA (pow_nonneg hP.le 2)
    have := div_nonneg hB hP.le
    linarith
  have h4 := mul_nonneg (Real.exp_pos (-(P * (s - s₀)))).le h3
  linarith

/-! ### `ct17:causal` -/

/-- **Proposition `ct17:causal` (ii), the filter.** For `ϖ ≠ a`,
`k(τ) = ϖc(e^{-aτ} - e^{-ϖτ})/(ϖ - a)` solves `k' = ϖ(ce^{-aτ} - k)` with `k(0) = 0`. -/
theorem impulse_filter {ϖ a c : ℝ} (hϖa : ϖ - a ≠ 0) (τ : ℝ) :
    HasDerivAt (fun τ => ϖ * c * (Real.exp (-(a * τ)) - Real.exp (-(ϖ * τ))) / (ϖ - a))
        (ϖ * (c * Real.exp (-(a * τ)) -
          ϖ * c * (Real.exp (-(a * τ)) - Real.exp (-(ϖ * τ))) / (ϖ - a))) τ ∧
      ϖ * c * (Real.exp (-(a * 0)) - Real.exp (-(ϖ * 0))) / (ϖ - a) = 0 := by
  refine ⟨?_, by simp⟩
  have h1 : HasDerivAt (fun τ => Real.exp (-(a * τ))) (Real.exp (-(a * τ)) * -(a * 1)) τ :=
    ((hasDerivAt_id' τ).const_mul a).neg.exp
  have h2 : HasDerivAt (fun τ => Real.exp (-(ϖ * τ))) (Real.exp (-(ϖ * τ)) * -(ϖ * 1)) τ :=
    ((hasDerivAt_id' τ).const_mul ϖ).neg.exp
  have h3 := ((h1.sub h2).const_mul (ϖ * c)).div_const (ϖ - a)
  convert h3 using 1
  field_simp
  ring

/-- **Proposition `ct17:causal` (ii), the field.** With `χ = φ - cF`,
`e^{-aτ}φ - kF = e^{-aτ}χ + c(ϖe^{-ϖτ} - ae^{-aτ})/(ϖ - a) F` for the filter `k` above. -/
theorem impulse_field {V : Type*} [AddCommGroup V] [Module ℝ V] {ϖ a c e e' : ℝ}
    (hϖa : ϖ - a ≠ 0) (φ F : V) :
    e • φ - (ϖ * c * (e - e') / (ϖ - a)) • F =
      e • (φ - c • F) + (c * ((ϖ * e' - a * e) / (ϖ - a))) • F := by
  have hk : ϖ * c * (e - e') / (ϖ - a) = e * c - c * ((ϖ * e' - a * e) / (ϖ - a)) := by
    field_simp
    ring
  rw [hk]
  module

/-- **Proposition `ct17:causal` (iii), the column.** If `𝒜Q = Q𝓛` on `F` (that is,
`𝒜(QF) = Q(𝓛F)`) and `𝓛F = 2aF + 2μF⁰`, then `(2a - 𝒜)(QF) = -2μQF⁰`. -/
theorem causal_A8_eigen {V : Type*} [AddCommGroup V] [Module ℝ V] (A L Q : V →ₗ[ℝ] V)
    {F F0 : V} {a μ : ℝ} (hAQ : A (Q F) = Q (L F)) (hLF : L F = (2 * a) • F + (2 * μ) • F0) :
    (2 * a) • Q F - A (Q F) = -((2 * μ) • Q F0) := by
  rw [hAQ, hLF, map_add, map_smul, map_smul]
  abel

/-- **Proposition `ct17:causal` (iii), the pin.** If `ΠF = Σᵢdᵢφᵢ`, `ℓF = 1` and `ℓφᵢ = cᵢ`, then
`ℓ(QF) = ℓ(F - ΠF) = 1 - Σᵢcᵢdᵢ`, so `j_F = -Pℓ(QF) = -P(1 - Σᵢcᵢdᵢ)`. -/
theorem causal_A8_pin {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} (S : Finset ι)
    (ℓ : V →ₗ[ℝ] ℝ) (φ : ι → V) (c d : ι → ℝ) {F : V} (hF : ℓ F = 1)
    (hφ : ∀ i ∈ S, ℓ (φ i) = c i) :
    ℓ (F - ∑ i ∈ S, d i • φ i) = 1 - ∑ i ∈ S, c i * d i := by
  rw [map_sub, map_sum, hF]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, hφ i hi, smul_eq_mul, mul_comm]

/-- **Proposition `ct17:causal` (iii), the pair integral.** For `2a + P > 0`,
`∫₀^∞ e^{-2aσ}e^{-P(τ+σ)} dσ = e^{-Pτ}/(2a + P)`. -/
theorem causal_A8_integral {a P τ : ℝ} (h : 0 < 2 * a + P) :
    ∫ σ in Ioi 0, Real.exp (-(2 * a * σ)) * Real.exp (-(P * (τ + σ))) =
      Real.exp (-(P * τ)) / (2 * a + P) := by
  have heq : ∀ σ, Real.exp (-(2 * a * σ)) * Real.exp (-(P * (τ + σ))) =
      Real.exp (-(P * τ)) * Real.exp ((-(2 * a + P)) * σ) := by
    intro σ
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-! ### `uc8:E3frame` -/

/-- **Proposition `uc8:E3frame`, differentiating the family identity.** If
`𝓛(s)F(s) = 2a(s)F(s) + 2μ(s)F₀(s)` for all `s` and all factors are differentiable at `s`, then
`𝓛̇F + 𝓛Ḟ = 2ȧF + 2aḞ + 2μ̇F₀ + 2μḞ₀`. -/
theorem family_identity_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → E →L[ℝ] E} {F F0 : ℝ → E} {a μ : ℝ → ℝ} {L' : E →L[ℝ] E} {F' F0' : E}
    {a' μ' s : ℝ} (hL : HasDerivAt L L' s) (hF : HasDerivAt F F' s) (hF0 : HasDerivAt F0 F0' s)
    (ha : HasDerivAt a a' s) (hμ : HasDerivAt μ μ' s)
    (hfam : ∀ t, L t (F t) = (2 * a t) • F t + (2 * μ t) • F0 t) :
    L' (F s) + L s F' = (2 * a') • F s + (2 * a s) • F' + (2 * μ') • F0 s + (2 * μ s) • F0' := by
  have h1 : HasDerivAt (fun t => L t (F t)) (L' (F s) + L s F') s := hL.clm_apply hF
  have h2 : HasDerivAt (fun t => (2 * a t) • F t + (2 * μ t) • F0 t)
      ((2 * a s) • F' + (2 * a') • F s + ((2 * μ s) • F0' + (2 * μ') • F0 s)) s :=
    (ha.const_mul 2).smul hF |>.add ((hμ.const_mul 2).smul hF0)
  have h3 : HasDerivAt (fun t => L t (F t))
      ((2 * a s) • F' + (2 * a') • F s + ((2 * μ s) • F0' + (2 * μ') • F0 s)) s := by
    have hfun : (fun t => L t (F t)) = fun t => (2 * a t) • F t + (2 * μ t) • F0 t :=
      funext hfam
    rw [hfun]
    exact h2
  rw [h1.unique h3]
  abel

/-- **Proposition `uc8:E3frame`, equation `uc8:LdotFa`.** From the differentiated family identity
and `ψ𝓛 = λψ`: `ψ(𝓛̇F_a) = (2a - λ)ψ(Ḟ_a) + 2ȧψ(F_a) + 2μ̇ψ(F₀) + 2μψ(Ḟ₀)`. -/
theorem E3_LdotFa {E : Type*} [AddCommGroup E] [Module ℝ E] (ψ : E →ₗ[ℝ] ℝ) (L Ld : E →ₗ[ℝ] E)
    {Fa Fad F0 F0d : E} {a ad μ μd lam : ℝ} (hψ : ∀ x, ψ (L x) = lam * ψ x)
    (hder : Ld Fa + L Fad = (2 * ad) • Fa + (2 * a) • Fad + (2 * μd) • F0 + (2 * μ) • F0d) :
    ψ (Ld Fa) = (2 * a - lam) * ψ Fad + 2 * ad * ψ Fa + 2 * μd * ψ F0 + 2 * μ * ψ F0d := by
  have h : Ld Fa = (2 * ad) • Fa + (2 * a) • Fad + (2 * μd) • F0 + (2 * μ) • F0d - L Fad :=
    eq_sub_of_add_eq hder
  rw [h]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hψ]
  ring

/-- **Proposition `uc8:E3frame`, the corrector equation.** If `(λ - 𝓛)S = (I - Π_j)R` and
`𝓛F_a = 2aF_a + 2μF₀`, then `Y = S - ϖ₀F_a` satisfies
`(λ - 𝓛)Y = (I - Π_j)R - ϖ₀[(λ - 2a)F_a - 2μF₀]`. -/
theorem E3_Y_equation {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] E)
    {S R PjR Fa F0 : E} {lam a μ ϖ₀ : ℝ} (hS : lam • S - L S = R - PjR)
    (hfam : L Fa = (2 * a) • Fa + (2 * μ) • F0) :
    lam • (S - ϖ₀ • Fa) - L (S - ϖ₀ • Fa) =
      (R - PjR) - ϖ₀ • ((lam - 2 * a) • Fa - (2 * μ) • F0) := by
  rw [map_sub, map_smul, hfam, ← hS]
  module

/-- **Proposition `uc8:E3frame`, the decomposition.** If `𝓛̇ = ȧD + μ̇E₁₁ + Ḃ` and
`S = Y + ϖ₀F_a`, then `𝓛̇S = ȧDY + ḂY + μ̇E₁₁Y + ϖ₀𝓛̇F_a`; with `ḂY = C_rh[Y]` this is the
decomposition used in the proof, and the triangle inequality gives the sum of the three
bounds. -/
theorem E3_decomposition {E : Type*} [AddCommGroup E] [Module ℝ E] (D E11 Bd : E →ₗ[ℝ] E)
    {ad μd ϖ₀ : ℝ} (Y Fa : E) :
    (ad • D + μd • E11 + Bd) (Y + ϖ₀ • Fa) =
      ad • D Y + Bd Y + μd • E11 Y + ϖ₀ • (ad • D + μd • E11 + Bd) Fa := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  module

/-! ### `rc9:initialstate` -/

/-- **Proposition `rc9:initialstate`, the initial coordinates.** For `R = Σⱼαⱼφⱼ + q` and
`k = ℓR`: `R - kF_a = Σⱼαⱼ(φⱼ - (ℓφⱼ)F_a) + (q - (ℓq)F_a)`, and the filter velocity
`P(ℓR - k)` vanishes. -/
theorem initialstate_W {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} (S : Finset ι)
    (α : ι → ℝ) (φ : ι → V) (ℓ : V →ₗ[ℝ] ℝ) (Fa q : V) (P : ℝ) :
    (∑ j ∈ S, α j • φ j + q) - ℓ (∑ j ∈ S, α j • φ j + q) • Fa =
        ∑ j ∈ S, α j • (φ j - ℓ (φ j) • Fa) + (q - ℓ q • Fa) ∧
      P * (ℓ (∑ j ∈ S, α j • φ j + q) - ℓ (∑ j ∈ S, α j • φ j + q)) = 0 := by
  refine ⟨?_, by ring⟩
  have h1 : ℓ (∑ j ∈ S, α j • φ j + q) • Fa =
      ∑ j ∈ S, (α j * ℓ (φ j)) • Fa + ℓ q • Fa := by
    rw [map_add, map_sum, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  have h2 : ∑ j ∈ S, α j • (φ j - ℓ (φ j) • Fa) =
      ∑ j ∈ S, α j • φ j - ∑ j ∈ S, (α j * ℓ (φ j)) • Fa := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, smul_smul]
  rw [h1, h2]
  abel

end ThermoBlowup
