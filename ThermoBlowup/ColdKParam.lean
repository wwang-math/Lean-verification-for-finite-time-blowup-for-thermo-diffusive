/-
# The Kummer parameter bounds (Theorem `coldregv3:theorem`, Step 1, `coldregv3:Kparameter`)

The cold reference profile is `U_K(ξ) = K_{σ(b)}(ξ√(a/ν))` with `b = ζ√(a/ν)`,
`ζ = 1 + (z - c₀)/P_*(a)`. Step 1 of the proof of Theorem `coldregv3:theorem` bounds its
logarithmic parameter derivatives at a fixed physical point,
`|∂_a log U_K(ξ)| + |∂_z log U_K(ξ)| ≤ Ca` on `[0, ℓ]`, keeping the cancellation at the zero:
with `k = -K'(b)` and `y = -∂_σK_σ`,
`∂_bK(x) = k y(x)/y(b)` and `N(x) = xK'(x) + bk y(x)/y(b)` vanishes at `x = b`, so
`|N(x)| ≤ Cb³(b - x)` while concavity gives `K(x) ≥ (b - x)/b`.

This file proves:
* `hasDerivAt_K_curve`: `(σ, X) ↦ K_σ(X)` is differentiable along curves, with
  `∂_σK_σ = -y_σ` (from the quadratic remainder `var_remainder_le`);
* `ColdSol.concave_lower`: `K(x) ≥ (b - x)(-K'(x))` and `K(x) ≥ (b - x)/b` on `[0, b]`;
* `kparam_scalar`: for large `b`, `|N(x)| ≤ 40b³(b - x)`, `0 ≤ y(x)/y(b) ≤ 32`, `0 < k ≤ 2b`;
* `kparam_curve`: along any differentiable curve `t ↦ (a, z, ξ)` with `0 ≤ ξ < ζ`,
  `t ↦ log U_K(ξ; a, z)` is differentiable and
  `|D| ≤ 1280a|a'| + (512a(|z'| + |a'|)/P + |ξ'|)/(ζ - ξ)`.
With `ξ = ℓx` (`|ℓ'| ≤ 7a/P`) and `ζ - ℓ = h/P`, this is the pulled-back form of
`coldregv3:Kparameter`.
-/
import ThermoBlowup.ColdRegionRegime
import ThermoBlowup.ColdMatching

open Real Set Filter Topology

namespace ThermoBlowup

namespace ColdSol

variable {σ : ℝ} {K K' : ℝ → ℝ}

/-- **Concavity bounds** on `[0, b]`: `K(x) ≥ (b - x)(-K'(x))` and `K(x) ≥ (b - x)/b`. -/
lemma concave_lower (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) {x : ℝ}
    (hx : x ∈ Icc 0 b) : (b - x) * (-K' x) ≤ K x ∧ b - x ≤ b * K x := by
  have hanti := h.antitoneOn_deriv hσ hb
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := K) (φ' := K') (ψ := fun s => K' x * s)
    (ψ' := fun _ => K' x) hx.2 (fun s hs => h.hK s (hx.1.trans hs.1))
    (fun s _ => (hasDerivAt_id' s).const_mul (K' x) |>.congr_deriv (mul_one _))
    (fun s hs => hanti hx ⟨hx.1.trans hs.1, hs.2⟩ hs.1)
  have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun s => K' x * s) (φ' := fun _ => K' x) (ψ := K)
    (ψ' := K') hx.1 (fun s _ => (hasDerivAt_id' s).const_mul (K' x) |>.congr_deriv (mul_one _))
    (fun s hs => h.hK s hs.1) (fun s hs => hanti ⟨hs.1, hs.2.trans hx.2⟩ ⟨hx.1, hx.2⟩ hs.2)
  rw [hb.2.1] at h1
  rw [h.init] at h2
  have hA : (b - x) * (-K' x) ≤ K x := by nlinarith
  refine ⟨hA, ?_⟩
  have hB : 1 + x * K' x ≤ K x := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hA hx.1
  have h4 := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hx.2)
  nlinarith

end ColdSol

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

/-- **Differentiability of `(σ, X) ↦ K_σ(X)` along curves**, with `∂_σK_σ = -y_σ`. -/
theorem hasDerivAt_K_curve (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') {σ X : ℝ → ℝ}
    {t₀ σ' X' : ℝ} (hσ : HasDerivAt σ σ' t₀) (hσ0 : 0 < σ t₀) (hX : HasDerivAt X X' t₀)
    (hX0 : ∀ᶠ t in 𝓝 t₀, 0 ≤ X t) :
    HasDerivAt (fun t => K (σ t) (X t)) (-σ' * Y (σ t₀) (X t₀) + X' * K' (σ t₀) (X t₀)) t₀ := by
  obtain ⟨σ₀, hσ₀⟩ : ∃ s, s = σ t₀ := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ s, s = X t₀ := ⟨_, rfl⟩
  rw [← hσ₀, ← hX₀]
  rw [← hσ₀] at hσ0
  have hX₀0 : 0 ≤ X₀ := by rw [hX₀]; exact hX0.self_of_nhds
  have hsol := hF σ₀ hσ0
  have hvar := hY σ₀ hσ0
  obtain ⟨c, hc⟩ := hσ.isBigO_sub.bound
  set Λ := exp ((|1 - σ₀| + 1 + 2 * (X₀ + 1) + 1) * (X₀ + 1)) with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_exp (by positivity)
  have hA : HasDerivAt (fun t => K (σ t) (X t) - K σ₀ (X t) + (σ t - σ₀) * Y σ₀ (X t)) 0 t₀ := by
    apply hasDerivAt_zero_of_sq_bound (C := c ^ 2 * Λ ^ 2)
    · simp [← hσ₀]
    have hσc : ∀ᶠ t in 𝓝 t₀, |σ t - σ₀| < min (σ₀ / 2) 1 := by
      have h1 : Tendsto σ (𝓝 t₀) (𝓝 σ₀) := by rw [hσ₀]; exact hσ.continuousAt.tendsto
      filter_upwards [Metric.tendsto_nhds.mp h1 (min (σ₀ / 2) 1) (by positivity)] with t ht
      rwa [Real.dist_eq] at ht
    have hXc : ∀ᶠ t in 𝓝 t₀, |X t - X₀| < 1 := by
      have h1 : Tendsto X (𝓝 t₀) (𝓝 X₀) := by rw [hX₀]; exact hX.continuousAt.tendsto
      filter_upwards [Metric.tendsto_nhds.mp h1 _ one_pos] with t ht
      rwa [Real.dist_eq] at ht
    filter_upwards [hc, hσc, hXc, hX0] with t h1 h2 h3 h4
    rw [← hσ₀, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2a : |σ t - σ₀| < σ₀ / 2 := h2.trans_le (min_le_left _ _)
    have h2b : |σ t - σ₀| < 1 := h2.trans_le (min_le_right _ _)
    have hσt : 0 < σ t := by
      have := neg_abs_le (σ t - σ₀); linarith
    have hrem := hsol.var_remainder_le (hF (σ t) hσt) hvar h4
    have hXt : X t ≤ X₀ + 1 := by have := le_abs_self (X t - X₀); linarith
    have hE : ∀ s : ℝ, |s - σ₀| ≤ 1 → exp ((|1 - s| + 2 * X t + 1) * X t) ≤ Λ := by
      intro s hs
      apply exp_le_exp.mpr
      have e1 : |1 - s| ≤ |1 - σ₀| + 1 := by
        have := abs_sub_le (1 : ℝ) σ₀ s
        rw [abs_sub_comm σ₀ s] at this; linarith
      have e2 : 0 ≤ |1 - s| + 2 * X t + 1 := by positivity
      calc (|1 - s| + 2 * X t + 1) * X t ≤ (|1 - σ₀| + 1 + 2 * (X₀ + 1) + 1) * X t :=
            mul_le_mul_of_nonneg_right (by linarith) h4
        _ ≤ (|1 - σ₀| + 1 + 2 * (X₀ + 1) + 1) * (X₀ + 1) :=
            mul_le_mul_of_nonneg_left hXt (by positivity)
    have hE1 := hE σ₀ (by simp)
    have hE2 := hE (σ t) h2b.le
    set R := K (σ t) (X t) - K σ₀ (X t) + (σ t - σ₀) * Y σ₀ (X t) with hR
    have hR2 : R ^ 2 ≤ (σ t - σ₀) ^ 4 * (Λ ^ 2) ^ 2 := by
      have hp1 : 0 ≤ exp ((|1 - σ₀| + 2 * X t + 1) * X t) := (exp_pos _).le
      have hp2 : 0 ≤ exp ((|1 - σ t| + 2 * X t + 1) * X t) := (exp_pos _).le
      have h5 : exp ((|1 - σ₀| + 2 * X t + 1) * X t) * exp ((|1 - σ t| + 2 * X t + 1) * X t) *
          exp ((|1 - σ₀| + 2 * X t + 1) * X t) ≤ Λ * Λ * Λ :=
        mul_le_mul (mul_le_mul hE1 hE2 hp2 (by positivity)) hE1 hp1 (by positivity)
      have h6 : Λ * Λ * Λ ≤ (Λ ^ 2) ^ 2 := by nlinarith
      have h7 := sq_nonneg (K' (σ t) (X t) - K' σ₀ (X t) + (σ t - σ₀) * Y' σ₀ (X t))
      have h8 : 0 ≤ (σ t - σ₀) ^ 4 := by positivity
      have := mul_le_mul_of_nonneg_left (h5.trans h6) h8
      nlinarith
    have hR3 : |R| ≤ (σ t - σ₀) ^ 2 * Λ ^ 2 := by
      have h5 : (σ t - σ₀) ^ 4 * (Λ ^ 2) ^ 2 = ((σ t - σ₀) ^ 2 * Λ ^ 2) ^ 2 := by ring
      rw [h5] at hR2
      exact abs_le_of_sq_le_sq' hR2 (by positivity) |> fun h => abs_le.mpr ⟨h.1, h.2⟩
    have hδ : (σ t - σ₀) ^ 2 ≤ c ^ 2 * (t - t₀) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, sq_abs] at this; exact this
    calc |R| ≤ (σ t - σ₀) ^ 2 * Λ ^ 2 := hR3
      _ ≤ c ^ 2 * (t - t₀) ^ 2 * Λ ^ 2 := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = c ^ 2 * Λ ^ 2 * (t - t₀) ^ 2 := by ring
  have hYd : HasDerivAt (Y σ₀) (Y' σ₀ X₀) (X t₀) := by rw [← hX₀]; exact hvar.hy X₀ hX₀0
  have hKd : HasDerivAt (K σ₀) (K' σ₀ X₀) (X t₀) := by rw [← hX₀]; exact hsol.hK X₀ hX₀0
  have hYX : HasDerivAt (fun t => Y σ₀ (X t)) (Y' σ₀ X₀ * X') t₀ := hYd.comp t₀ hX
  have hB : HasDerivAt (fun t => (σ t - σ₀) * Y σ₀ (X t))
      (σ' * Y σ₀ (X t₀) + (σ t₀ - σ₀) * (Y' σ₀ X₀ * X')) t₀ := (hσ.sub_const σ₀).mul hYX
  have hC : HasDerivAt (fun t => K σ₀ (X t)) (K' σ₀ X₀ * X') t₀ := hKd.comp t₀ hX
  have hsum := (hA.sub hB).add hC
  have e : (fun t => K (σ t) (X t)) = fun t =>
      (K (σ t) (X t) - K σ₀ (X t) + (σ t - σ₀) * Y σ₀ (X t)) - (σ t - σ₀) * Y σ₀ (X t) +
        K σ₀ (X t) := by funext t; ring
  rw [e]
  refine hsum.congr_deriv ?_
  rw [← hσ₀, ← hX₀]; ring

/-- `σ log(1 + b)` and `σ` are small for large `b`; `I₂(b) ≥ 1/4`. -/
lemma kparam_small {b E σ : ℝ} (hb9 : 9 ≤ b) (hE : E = exp (-b ^ 2 / 2))
    (hσ : |σ - √(2 / π) * b * E * (1 - 1 / b ^ 2)| ≤ 40 * (b * E) / b ^ 4) :
    σ ≤ 1 ∧ σ * log (1 + b) ≤ 1 / 64 := by
  have hb0 : 0 < b := by linarith
  have hE0 : 0 < E := by rw [hE]; exact exp_pos _
  have hs : √(2 / π) ≤ 1 := by
    rw [sqrt_le_one]
    rw [div_le_one pi_pos]; linarith [pi_gt_three]
  have h94 : (9 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) hb9 4
  have hb4 : 40 / b ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hσ2 : σ ≤ 2 * b * E := by
    have h1 := (abs_le.mp hσ).2
    have h2 : √(2 / π) * b * E * (1 - 1 / b ^ 2) ≤ b * E := by
      have h3 : 1 - 1 / b ^ 2 ≤ 1 := by
        have : 0 ≤ 1 / b ^ 2 := by positivity
        linarith
      have h4 : 0 ≤ 1 - 1 / b ^ 2 := by
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
      calc √(2 / π) * b * E * (1 - 1 / b ^ 2) ≤ 1 * b * E * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hb0.le)
              hE0.le) h3 h4 (by positivity)
        _ = b * E := by ring
    have h5 : 40 * (b * E) / b ^ 4 ≤ b * E := by
      rw [div_le_iff₀ (by positivity)]
      have : 40 ≤ b ^ 4 := by linarith
      nlinarith [mul_pos hb0 hE0]
    linarith
  -- `b² E ≤ 384/b⁶`
  have hexp : b ^ 8 / 384 ≤ exp (b ^ 2 / 2) := by
    have := pow4_le_exp (x := b ^ 2 / 2) (by positivity)
    have e : (b ^ 2 / 2) ^ 4 / 24 = b ^ 8 / 384 := by ring
    linarith
  have hEe : E * exp (b ^ 2 / 2) = 1 := by rw [hE, ← exp_add]; ring_nf; simp
  have hb2E : b ^ 2 * E ≤ 1 / 256 := by
    have h1 : b ^ 2 * E * (b ^ 8 / 384) ≤ b ^ 2 * E * exp (b ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    have h2 : b ^ 2 * E * exp (b ^ 2 / 2) = b ^ 2 := by rw [mul_assoc, hEe, mul_one]
    rw [h2] at h1
    have h3 : (9 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) hb9 6
    have h4 : b ^ 2 * E * (b ^ 8 / 384) = (b ^ 2 * E) * b ^ 6 * (b ^ 2 / 384) := by ring
    rw [h4] at h1
    by_contra hcon
    push Not at hcon
    have h5 : 1 / 256 * 9 ^ 6 * (b ^ 2 / 384) < b ^ 2 * E * b ^ 6 * (b ^ 2 / 384) := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      calc 1 / 256 * 9 ^ 6 < b ^ 2 * E * 9 ^ 6 := mul_lt_mul_of_pos_right hcon (by norm_num)
        _ ≤ b ^ 2 * E * b ^ 6 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hlog : log (1 + b) ≤ b := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + b); linarith
  have hbE : b * E ≤ 1 / 2304 := by
    have h1 := mul_le_mul_of_nonneg_left hb9 (mul_pos hb0 hE0).le
    have h2 : b * E * b = b ^ 2 * E := by ring
    linarith
  refine ⟨by nlinarith, ?_⟩
  have hσ0' : σ * log (1 + b) ≤ 2 * b * E * b := by
    rcases le_or_gt σ 0 with h | h
    · have : σ * log (1 + b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (log_nonneg (by linarith))
      nlinarith
    · exact mul_le_mul hσ2 hlog (log_nonneg (by linarith)) (by positivity)
  nlinarith

end ColdFamily

namespace ColdSol

variable {σ : ℝ} {K K' : ℝ → ℝ}

/-- `m(t) y'(t) ≥ -4J_∞σ log(1 + b)` on `[0, b]`, from `(J - m y')' = σ m y ≥ 0`. -/
lemma var_flux_ge (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b)
    {y y' : ℝ → ℝ} (hy : VarSol σ K y y') {t : ℝ} (ht : t ∈ Icc 0 b) :
    -(4 * Jinf * σ * log (1 + b)) ≤ exp (-t ^ 2 / 2) * y' t := by
  have hp : ∀ s ∈ Icc t b, HasDerivAt (fun t => (coldFlux σ K' t - exp (-t ^ 2 / 2) * y' t) / σ)
      (exp (-s ^ 2 / 2) * y s) s := by
    intro s hs
    have hs0 : 0 ≤ s := ht.1.trans hs.1
    have := ((h.hasDerivAt_flux hσ.ne' hs0).fun_sub
      ((hasDerivAt_gaussian s).fun_mul (hy.hy' s hs0))).div_const σ
    refine this.congr_deriv ?_
    field_simp
    ring
  have hmono := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0)
    (ψ := fun t => (coldFlux σ K' t - exp (-t ^ 2 / 2) * y' t) / σ)
    (ψ' := fun s => exp (-s ^ 2 / 2) * y s) ht.2 (fun s _ => hasDerivAt_const s 0) hp
    (fun s hs => mul_nonneg (exp_pos _).le
      (h.var_nonneg hσ hb hy ⟨ht.1.trans hs.1, hs.2⟩))
  have hmass := (h.var_mass hσ hb hy).2
  have hJ := (h.flux_mem hσ hb ht).1
  simp only [sub_self] at hmono
  have h1 : (coldFlux σ K' t - exp (-t ^ 2 / 2) * y' t) / σ ≤ 4 * Jinf * log (1 + b) := by
    linarith
  rw [div_le_iff₀ hσ] at h1
  nlinarith

end ColdSol

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 400000 in
/-- **The scalar facts behind `coldregv3:Kparameter`**, for large `b` (with `σ = σ(b)`,
`k = -K'(b)`, `y = y_σ`): `|N(x)| ≤ 40b³(b - x)` for `N(x) = xK'(x) + bk y(x)/y(b)`,
`0 ≤ y(x)/y(b) ≤ 32`, `0 < k ≤ 2b`, and `I₂(b) = e^{-b²/2} k y(b)`. -/
lemma kparam_scalar (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ b₁ ≥ (9 : ℝ), ∀ b ≥ b₁, ∀ x ∈ Icc 0 b,
      |x * K' (sigmaOf K b) x + b * (-K' (sigmaOf K b) b) *
          (Y (sigmaOf K b) x / Y (sigmaOf K b) b)| ≤ 40 * b ^ 3 * (b - x) ∧
      0 ≤ Y (sigmaOf K b) x / Y (sigmaOf K b) b ∧ Y (sigmaOf K b) x / Y (sigmaOf K b) b ≤ 32 ∧
      0 < -K' (sigmaOf K b) b ∧ -K' (sigmaOf K b) b ≤ 2 * b ∧
      exp (-b ^ 2 / 2) * (-K' (sigmaOf K b) b) * Y (sigmaOf K b) b =
        ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K (sigmaOf K b) x ^ 2 ∧
      0 < Y (sigmaOf K b) b := by
  obtain ⟨b₁, hb₁9, hb₁⟩ := hF.large_b_facts hY
  refine ⟨b₁, hb₁9, fun b hb x hx => ?_⟩
  have hb9 : 9 ≤ b := hb₁9.trans hb
  have hb0 : 0 < b := by linarith
  obtain ⟨hσa, hka, -, -, -⟩ := hb₁ b hb
  obtain ⟨⟨hσ0, -⟩, hby⟩ := hF.sigmaOf_spec (by linarith : (1 : ℝ) ≤ b)
  obtain ⟨σ, hσdef⟩ : ∃ s, s = sigmaOf K b := ⟨_, rfl⟩
  rw [← hσdef] at hσa hka hσ0 hby ⊢
  have hsol := hF σ hσ0
  have hvar := hY σ hσ0
  have hbz : IsFirstZero (K σ) b := by have := hF.isFirstZero hσ0; rwa [hby] at this
  obtain ⟨hσ1, hσlog⟩ := kparam_small hb9 rfl hσa
  obtain ⟨k, hkdef⟩ : ∃ s, s = -K' σ b := ⟨_, rfl⟩
  rw [← hkdef] at hka ⊢
  -- `k`
  have hb3 : 18 / b ^ 3 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ (by norm_num) hb9 3]
  have hb1 : 1 / b ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hb9
  have hk0 : 0 < k := by
    have := (abs_le.mp hka).1; linarith
  have hk2 : k ≤ 2 * b := by
    have := (abs_le.mp hka).2
    have : 0 ≤ 1 / b := by positivity
    linarith
  -- `I₂ ≥ 1/4`
  have hJ := one_le_Jinf
  have hJ2 := Jinf_le_two
  have hI2 := (hsol.I2_bounds hσ0 hbz).1
  have hgf := hsol.gaussF_sub_flux_le hσ0 hbz
  have hg1 : 1 / 2 ≤ gaussF b := gaussF_one_ge.trans (monotone_gaussF (by linarith))
  have hlogb : 0 ≤ log (1 + b) := log_nonneg (by linarith)
  have hsl : 4 * Jinf * σ * log (1 + b) ≤ 1 / 8 := by
    have : 4 * Jinf * σ * log (1 + b) = 4 * Jinf * (σ * log (1 + b)) := by ring
    rw [this]
    have h1 : 4 * Jinf * (σ * log (1 + b)) ≤ 4 * 2 * (1 / 64) :=
      mul_le_mul (by linarith) hσlog (by positivity) (by norm_num)
    linarith
  obtain ⟨I₂, hI₂def⟩ : ∃ s, s = ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K σ x ^ 2 := ⟨_, rfl⟩
  rw [← hI₂def] at hI2 ⊢
  have hI₂ : 1 / 4 ≤ I₂ := by linarith
  -- `y(b)`
  obtain ⟨hvb, hyb⟩ := hsol.cold_variation hσ0 hbz hvar.hy hvar.hy' hvar.init hvar.init'
  rw [← hkdef, ← hI₂def] at hvb
  have hEe : exp (-b ^ 2 / 2) * exp (b ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
  have hyb' : exp (b ^ 2 / 2) / (8 * b) ≤ Y σ b := by
    have h1 : Y σ b = I₂ * exp (b ^ 2 / 2) / k := by
      have h2 : I₂ * exp (b ^ 2 / 2) = k * Y σ b := by
        rw [← hvb]
        calc exp (-b ^ 2 / 2) * k * Y σ b * exp (b ^ 2 / 2) =
            exp (-b ^ 2 / 2) * exp (b ^ 2 / 2) * (k * Y σ b) := by ring
          _ = k * Y σ b := by rw [hEe, one_mul]
      rw [eq_div_iff hk0.ne']; linarith
    rw [h1, div_le_div_iff₀ (by positivity) hk0]
    have := mul_le_mul hI₂ hk2 hk0.le (by linarith)
    nlinarith [exp_pos (b ^ 2 / 2)]
  -- `y(x) ≤ 4 e^{b²/2}/b`
  have hyx0 := hsol.var_nonneg hσ0 hbz hvar hx
  have hyx : Y σ x ≤ 4 * exp (b ^ 2 / 2) / b := by
    have h1 := hsol.var_le hσ0 hbz hvar hx
    have h2 : dawD x ≤ dawD b := monotone_dawD hx.2
    have h3 := dawD_le hb0
    have h4 : 2 / b * (exp (b ^ 2 / 2) - 1) ≤ 2 * exp (b ^ 2 / 2) / b := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb0]; nlinarith
    have h5 : 0 ≤ dawD x := by have := monotone_dawD hx.1; rwa [dawD_zero] at this
    calc Y σ x ≤ Jinf * dawD x := h1
      _ ≤ 2 * (2 * exp (b ^ 2 / 2) / b) := mul_le_mul hJ2 (h2.trans (h3.trans h4)) h5 (by norm_num)
      _ = 4 * exp (b ^ 2 / 2) / b := by ring
  have hratio : Y σ x / Y σ b ≤ 32 := by
    rw [div_le_iff₀ hyb]
    have h1 : 4 * exp (b ^ 2 / 2) / b = 32 * (exp (b ^ 2 / 2) / (8 * b)) := by
      field_simp; ring
    linarith
  refine ⟨?_, div_nonneg hyx0 hyb.le, hratio, hk0, hk2, hvb, hyb⟩
  -- the bound on `N`
  have hKs : ∀ s ∈ Icc x b, -k ≤ K' σ s ∧ K' σ s ≤ 0 ∧ 0 ≤ K σ s ∧ K σ s ≤ 1 := by
    intro s hs
    have hs' : s ∈ Icc 0 b := ⟨hx.1.trans hs.1, hs.2⟩
    have hanti := hsol.antitoneOn_deriv hσ0 hbz
    refine ⟨?_, hsol.deriv_nonpos hσ0 hbz hs', (hsol.K_mem hσ0 hbz hs').1,
      (hsol.K_mem hσ0 hbz hs').2⟩
    rw [hkdef, neg_neg]; exact hanti hs' ⟨hb0.le, le_rfl⟩ hs.2
  have hYs : ∀ s ∈ Icc x b, |Y' σ s| ≤ 2 * exp (s ^ 2 / 2) := by
    intro s hs
    have hs' : s ∈ Icc 0 b := ⟨hx.1.trans hs.1, hs.2⟩
    have hup := hsol.var_flux_le hσ0 hbz hvar hs'
    have hlo := hsol.var_flux_ge hσ0 hbz hvar hs'
    have hgs := gaussF_le_Jinf s
    have hE : exp (-s ^ 2 / 2) * exp (s ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
    have hEp := exp_pos (s ^ 2 / 2)
    rw [abs_le]
    constructor
    · have : -(2 : ℝ) ≤ exp (-s ^ 2 / 2) * Y' σ s := by linarith
      have h2 := mul_le_mul_of_nonneg_right this hEp.le
      rw [mul_comm (exp (-s ^ 2 / 2)), mul_assoc, hE, mul_one] at h2
      linarith
    · have : exp (-s ^ 2 / 2) * Y' σ s ≤ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right this hEp.le
      rw [mul_comm (exp (-s ^ 2 / 2)), mul_assoc, hE, mul_one] at h2
      linarith
  have hd : ∀ s ∈ Icc x b, HasDerivWithinAt
      (fun s => s * K' σ s + b * k * (Y σ s / Y σ b))
      (K' σ s + s * (s * K' σ s - σ * K σ s) + b * k * (Y' σ s / Y σ b)) (Icc x b) s := by
    intro s hs
    have hs0 : 0 ≤ s := hx.1.trans hs.1
    have := ((hasDerivAt_id' s).mul (hsol.hK' s hs0)).add
      (((hvar.hy s hs0).div_const (Y σ b)).const_mul (b * k))
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  have hdb : ∀ s ∈ Ico x b, ‖K' σ s + s * (s * K' σ s - σ * K σ s) +
      b * k * (Y' σ s / Y σ b)‖ ≤ 40 * b ^ 3 := by
    intro s hs
    have hs' : s ∈ Icc x b := Ico_subset_Icc_self hs
    have hs0 : 0 ≤ s := hx.1.trans hs'.1
    obtain ⟨h1, h2, h3, h4⟩ := hKs s hs'
    have h5 := hYs s hs'
    rw [Real.norm_eq_abs]
    have t1 : |K' σ s| ≤ 2 * b := by rw [abs_le]; constructor <;> linarith
    have t2 : |s * (s * K' σ s - σ * K σ s)| ≤ b * (b * (2 * b) + 1) := by
      rw [abs_mul, abs_of_nonneg hs0]
      apply mul_le_mul hs'.2 _ (abs_nonneg _) hb0.le
      have : |s * K' σ s| ≤ b * (2 * b) := by
        rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs'.2 t1 (abs_nonneg _) hb0.le
      have h6 : |σ * K σ s| ≤ 1 := by
        rw [abs_mul, abs_of_pos hσ0, abs_of_nonneg h3]
        calc σ * K σ s ≤ 1 * 1 := mul_le_mul hσ1 h4 h3 zero_le_one
          _ = 1 := by norm_num
      have := abs_sub (s * K' σ s) (σ * K σ s)
      linarith
    have t3 : |b * k * (Y' σ s / Y σ b)| ≤ 32 * b ^ 3 := by
      rw [abs_mul, abs_div, abs_of_pos hyb, abs_of_pos (by positivity : 0 < b * k)]
      have h6 : exp (s ^ 2 / 2) ≤ exp (b ^ 2 / 2) := exp_le_exp.mpr (by nlinarith [hs'.2])
      rw [mul_div_assoc', div_le_iff₀ hyb]
      have h7 : b * k * |Y' σ s| ≤ b * (2 * b) * (2 * exp (b ^ 2 / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk2 hb0.le) (h5.trans (by linarith))
          (abs_nonneg _) (by positivity)
      have h8 : 32 * b ^ 3 * (exp (b ^ 2 / 2) / (8 * b)) ≤ 32 * b ^ 3 * Y σ b :=
        mul_le_mul_of_nonneg_left hyb' (by positivity)
      have h9 : 32 * b ^ 3 * (exp (b ^ 2 / 2) / (8 * b)) = b * (2 * b) * (2 * exp (b ^ 2 / 2)) := by
        field_simp; ring
      linarith
    have h6 := abs_add_le (K' σ s + s * (s * K' σ s - σ * K σ s)) (b * k * (Y' σ s / Y σ b))
    have h7 := abs_add_le (K' σ s) (s * (s * K' σ s - σ * K σ s))
    have h8 : 3 * b ≤ 6 * b ^ 3 := by nlinarith
    have h9 : b * (b * (2 * b) + 1) = 2 * b ^ 3 + b := by ring
    linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hd hdb b ⟨hx.2, le_rfl⟩
  rw [Real.norm_eq_abs] at hmvt
  have hNb : b * K' σ b + b * k * (Y σ b / Y σ b) = 0 := by
    rw [div_self hyb.ne', hkdef]; ring
  rw [hNb, zero_sub, abs_neg] at hmvt
  have e : x * K' σ x + b * k * (Y σ x / Y σ b) = x * K' σ x + b * k * (Y σ x / Y σ b) := rfl
  exact hmvt

end ColdFamily

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

/-- The algebra of `coldregv3:Kparameter`: with `σ'(b) = -k/y(b)`, `b = ζs`, `X = ξs`,
`s' = s a'/(2a)`, the derivative `D₀ = -σ'b'y(X) + X'K'(X)` of `K_{σ(b)}(X)` satisfies
`|D₀|/K(X) ≤ 20|a'|b⁴/a + (64b²|ζ'| + |ξ'|)/(ζ - ξ)`. -/
lemma kparam_alg {a a' s ζ ζ' ξ ξ' b X k R N Kx Kd D₀ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hb : b = ζ * s) (hX : X = ξ * s) (hξζ : ξ < ζ) (hX0 : 0 ≤ X)
    (hD₀ : D₀ = k * (ζ' * s + ζ * (s * a' / (2 * a))) * R + (ξ' * s + ξ * (s * a' / (2 * a))) * Kd)
    (hN : N = X * Kd + b * k * R) (hNb : |N| ≤ 40 * b ^ 3 * (b - X))
    (hR0 : 0 ≤ R) (hR : R ≤ 32) (hk0 : 0 < k) (hk : k ≤ 2 * b)
    (hKd : Kd ≤ 0) (hK1 : (b - X) * (-Kd) ≤ Kx) (hK2 : b - X ≤ b * Kx) :
    |D₀ / Kx| ≤ 20 * |a'| * b ^ 4 / a + (64 * b ^ 2 * |ζ'| + |ξ'|) / (ζ - ξ) := by
  have hδ : 0 < ζ - ξ := by linarith
  have hbX : b - X = s * (ζ - ξ) := by rw [hb, hX]; ring
  have hbX0 : 0 < b - X := by rw [hbX]; positivity
  have hb0 : 0 < b := by linarith
  have hKx : 0 < Kx := by
    have : 0 < b * Kx := by linarith
    exact pos_of_mul_pos_right this hb0.le
  have e : D₀ = a' / (2 * a) * N + s * (ζ' * k * R + ξ' * Kd) := by
    rw [hD₀, hN, hb, hX]; field_simp; ring
  rw [e, abs_div, abs_of_pos hKx, div_le_iff₀ hKx]
  have t1 : |a' / (2 * a) * N| ≤ |a'| / (2 * a) * (40 * b ^ 3 * (b - X)) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * a)]
    exact mul_le_mul_of_nonneg_left hNb (by positivity)
  have t2 : |s * (ζ' * k * R)| ≤ s * |ζ'| * (64 * b) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hk0, abs_of_nonneg hR0]
    have : k * R ≤ 64 * b := by nlinarith
    calc s * (|ζ'| * k * R) = s * |ζ'| * (k * R) := by ring
      _ ≤ s * |ζ'| * (64 * b) := mul_le_mul_of_nonneg_left this (by positivity)
  have t3 : |s * (ξ' * Kd)| ≤ s * |ξ'| * (-Kd) := by
    rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonpos hKd]; ring_nf; exact le_rfl
  have h1 := abs_add_le (a' / (2 * a) * N) (s * (ζ' * k * R + ξ' * Kd))
  have h2 : |s * (ζ' * k * R + ξ' * Kd)| ≤ |s * (ζ' * k * R)| + |s * (ξ' * Kd)| := by
    rw [mul_add]; exact abs_add_le _ _
  -- the three terms against `Kx`
  have u1 : |a'| / (2 * a) * (40 * b ^ 3 * (b - X)) ≤ 20 * |a'| * b ^ 4 / a * Kx := by
    have h3 : |a'| / (2 * a) * (40 * b ^ 3 * (b - X)) = 20 * |a'| * b ^ 3 / a * (b - X) := by
      field_simp; ring
    have h4 : 20 * |a'| * b ^ 4 / a * Kx = 20 * |a'| * b ^ 3 / a * (b * Kx) := by
      ring
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_left hK2 (by positivity)
  have u2 : s * |ζ'| * (64 * b) ≤ 64 * b ^ 2 * |ζ'| / (ζ - ξ) * Kx := by
    have h3 : 64 * b ^ 2 * |ζ'| / (ζ - ξ) * Kx = 64 * b * |ζ'| / (b - X) * (b * Kx) * s := by
      rw [hbX]; field_simp
    rw [h3]
    have h4 : s * |ζ'| * (64 * b) = 64 * b * |ζ'| / (b - X) * (b - X) * s := by
      field_simp
    rw [h4]
    apply mul_le_mul_of_nonneg_right _ hs.le
    exact mul_le_mul_of_nonneg_left hK2 (by positivity)
  have u3 : s * |ξ'| * (-Kd) ≤ |ξ'| / (ζ - ξ) * Kx := by
    have h3 : |ξ'| / (ζ - ξ) * Kx = |ξ'| / (b - X) * Kx * s := by rw [hbX]; field_simp
    rw [h3]
    have h4 : s * |ξ'| * (-Kd) = |ξ'| / (b - X) * ((b - X) * (-Kd)) * s := by
      field_simp
    rw [h4]
    apply mul_le_mul_of_nonneg_right _ hs.le
    exact mul_le_mul_of_nonneg_left hK1 (by positivity)
  have e2 : (20 * |a'| * b ^ 4 / a + (64 * b ^ 2 * |ζ'| + |ξ'|) / (ζ - ξ)) * Kx =
      20 * |a'| * b ^ 4 / a * Kx + 64 * b ^ 2 * |ζ'| / (ζ - ξ) * Kx + |ξ'| / (ζ - ξ) * Kx := by
    ring
  rw [e2]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `coldregv3:Kparameter`, along curves.** For large `a`, along any differentiable curve
`t ↦ (a, z, ξ)` with `|z - c₀| ≤ 1` and `0 ≤ ξ < ζ = 1 + (z - c₀)/P_*(a)`, the logarithm of the
Kummer profile `U_K(ξ; a, z)` is differentiable, with
`|D| ≤ 1280a|a'| + (512a(|z'| + 2|a'|)/P + |ξ'|)/(ζ - ξ)`. -/
theorem kparam_curve (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ A ≥ (4 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ : ℝ, ∀ {a z ξ : ℝ → ℝ} {t₀ a' z' ξ' : ℝ},
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt ξ ξ' t₀ →
      A ≤ a t₀ → |z t₀ - c₀| ≤ 1 → (∀ᶠ t in 𝓝 t₀, 0 ≤ ξ t) →
      ξ t₀ < xiM c₀ (a t₀) (z t₀) →
      ∃ D, HasDerivAt (fun t => log (UKc K ν c₀ (a t) (z t) (ξ t))) D t₀ ∧
        |D| ≤ 1280 * a t₀ * |a'| +
          (512 * a t₀ * ((|z'| + 2 * |a'|) / Pstar (a t₀)) + |ξ'|) /
            (xiM c₀ (a t₀) (z t₀) - ξ t₀) := by
  obtain ⟨b₁, hb₁9, hscal⟩ := kparam_scalar hF hY
  refine ⟨4 * b₁ ^ 2, by nlinarith, fun ν hν c₀ a z ξ t₀ a' z' ξ' ha hz hξ hA hz0 hξ0 hξζ => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨a₀, ha₀⟩ : ∃ s, s = a t₀ := ⟨_, rfl⟩
  rw [← ha₀] at hA hξζ ⊢
  have ha4 : 4 ≤ a₀ := by nlinarith
  have ha0 : 0 < a₀ := by linarith
  have ha1 : 1 ≤ a₀ := by linarith
  -- `P` and `ζ`
  obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
  have hs1 : 1 ≤ √a₀ := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha1
  have he2 : 2 ≤ exp (a₀ / 2) := by have := add_one_le_exp (a₀ / 2); linarith
  have hP2 : 2 ≤ Pstar a₀ := by nlinarith
  have hP0 : 0 < Pstar a₀ := by linarith
  set P := Pstar a₀ with hPdef
  have hPa : HasDerivAt Pstar (P * (1 / 2 + 1 / (2 * a₀)) + 1) (a t₀) := by
    rw [← ha₀]; exact hasDerivAt_Pstar ha0
  have hPd : HasDerivAt (fun t => Pstar (a t)) ((P * (1 / 2 + 1 / (2 * a₀)) + 1) * a') t₀ :=
    hPa.comp t₀ ha
  obtain ⟨hζ1, hζ2⟩ := xi_bounds hP2 hz0
  set ζ₀ := xiM c₀ a₀ (z t₀) with hζ₀
  have hζe : ζ₀ = 1 + (z t₀ - c₀) / P := rfl
  set ζ' := z' / P - (z t₀ - c₀) * ((P * (1 / 2 + 1 / (2 * a₀)) + 1) * a') / P ^ 2 with hζ'
  have hPt : Pstar (a t₀) = P := by rw [← ha₀]
  have hζd : HasDerivAt (fun t => xiM c₀ (a t) (z t)) ζ' t₀ := by
    have h1 := (hz.sub_const c₀).div hPd (by rw [hPt]; exact hP0.ne')
    have h2 := h1.const_add 1
    refine h2.congr_deriv ?_
    rw [hPt, hζ']
    field_simp
  have hζ'b : |ζ'| ≤ (|z'| + 2 * |a'|) / P := by
    have h1 := xi_deriv_bound ha1 hP2 hz0
    have e : ζ' = z' / P + (-(z t₀ - c₀) * (P * (1 / 2 + 1 / (2 * a₀)) + 1) / P ^ 2) * a' := by
      rw [hζ']; ring
    rw [e]
    have h2 := abs_add_le (z' / P) (-(z t₀ - c₀) * (P * (1 / 2 + 1 / (2 * a₀)) + 1) / P ^ 2 * a')
    rw [abs_mul, abs_div, abs_of_pos hP0] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg a')
    have e2 : (|z'| + 2 * |a'|) / P = |z'| / P + 2 / P * |a'| := by ring
    linarith
  -- `s = √(a/ν)`, `b`, `X`
  set s₀ := √(a₀ / ν) with hs₀
  have hs0 : 0 < s₀ := sqrt_pos.mpr (div_pos ha0 hν0)
  have hs2 : s₀ ^ 2 = a₀ / ν := sq_sqrt (div_pos ha0 hν0).le
  obtain ⟨hr1, hr2⟩ := r_bounds ha0 hν hs2
  have hsq : HasDerivAt (fun x => √x) (1 / (2 * s₀)) (a t₀ / ν) := by
    rw [← ha₀]; exact hasDerivAt_sqrt (div_pos ha0 hν0).ne'
  have hsd : HasDerivAt (fun t => √(a t / ν)) (s₀ * a' / (2 * a₀)) t₀ := by
    have h1 := hsq.comp t₀ (ha.div_const ν)
    refine h1.congr_deriv ?_
    have : ν = a₀ / s₀ ^ 2 := by rw [hs2]; field_simp
    rw [this]
    field_simp
  set b₀ := ζ₀ * s₀ with hb₀
  have hbe : bM ν c₀ (a t₀) (z t₀) = b₀ := by rw [← ha₀]; rfl
  have hst : √(a t₀ / ν) = s₀ := by rw [← ha₀]
  have hζt : xiM c₀ (a t₀) (z t₀) = ζ₀ := by rw [← ha₀]
  have hbd : HasDerivAt (fun t => bM ν c₀ (a t) (z t)) (ζ' * s₀ + ζ₀ * (s₀ * a' / (2 * a₀))) t₀ := by
    have := hζd.mul hsd
    rw [hst, hζt] at this
    exact this
  have hb₀1 : b₁ ≤ b₀ := by
    have h1 : √(4 * b₁ ^ 2) = 2 * b₁ := by
      rw [show 4 * b₁ ^ 2 = (2 * b₁) ^ 2 by ring]; exact sqrt_sq (by linarith)
    have h2 : 2 * b₁ ≤ √a₀ := by rw [← h1]; exact sqrt_le_sqrt hA
    have h3 : √a₀ ≤ s₀ := by
      rw [hs₀]; apply sqrt_le_sqrt; rw [le_div_iff₀ hν0]; nlinarith [hν.2]
    have : (1 / 2) * (2 * b₁) ≤ ζ₀ * s₀ := mul_le_mul hζ1 (h2.trans h3) (by linarith) (by linarith)
    rw [hb₀]; linarith
  have hb₀9 : 9 ≤ b₀ := hb₁9.trans hb₀1
  have hb₀0 : 0 < b₀ := by linarith
  -- `σ(b)`
  obtain ⟨⟨hσ0, -⟩, hby⟩ := hF.sigmaOf_spec (by linarith : (1 : ℝ) ≤ b₀)
  have hσd := hF.hasDerivAt_sigmaOf (by linarith : (1 : ℝ) < b₀)
  have hσd' : HasDerivAt (sigmaOf K) (-(exp (-b₀ ^ 2 / 2) * K' (sigmaOf K b₀) b₀ ^ 2) /
      ∫ x in (0 : ℝ)..b₀, exp (-x ^ 2 / 2) * K (sigmaOf K b₀) x ^ 2) (bM ν c₀ (a t₀) (z t₀)) := by
    rw [hbe]; exact hσd
  have hσc := hσd'.comp t₀ hbd
  -- `X = ξ s`
  have hX : HasDerivAt (fun t => ξ t * √(a t / ν)) (ξ' * s₀ + ξ t₀ * (s₀ * a' / (2 * a₀))) t₀ := by
    have := hξ.mul hsd
    rw [hst] at this
    exact this
  have hX0 : ∀ᶠ t in 𝓝 t₀, 0 ≤ ξ t * √(a t / ν) := by
    filter_upwards [hξ0] with t ht; exact mul_nonneg ht (sqrt_nonneg _)
  have hσt : sigmaOf K (bM ν c₀ (a t₀) (z t₀)) = sigmaOf K b₀ := by rw [hbe]
  have hK := hasDerivAt_K_curve hF hY hσc (by rw [Function.comp_apply, hσt]; exact hσ0) hX hX0
  simp only [Function.comp_apply] at hK
  obtain ⟨σ₀, hσ₀⟩ : ∃ s, s = sigmaOf K b₀ := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ s, s = ξ t₀ * s₀ := ⟨_, rfl⟩
  rw [hσt, hst, ← hσ₀, ← hX₀] at hK
  rw [← hσ₀] at hσ0 hby
  have hX₀0 : 0 ≤ X₀ := by rw [hX₀]; exact mul_nonneg hξ0.self_of_nhds hs0.le
  have hX₀b : X₀ < b₀ := by rw [hX₀, hb₀]; exact mul_lt_mul_of_pos_right hξζ hs0
  have hscal' := hscal b₀ hb₀1 X₀ ⟨hX₀0, hX₀b.le⟩
  rw [← hσ₀] at hscal'
  obtain ⟨k, hk⟩ : ∃ s, s = -K' σ₀ b₀ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ s, s = ∫ x in (0 : ℝ)..b₀, exp (-x ^ 2 / 2) * K σ₀ x ^ 2 := ⟨_, rfl⟩
  rw [← hk, ← hI₂] at hscal'
  rw [← hI₂] at hK
  obtain ⟨hNb, hR0, hR32, hk0, hk2, hI, hyb⟩ := hscal'
  have hsol := hF σ₀ hσ0
  have hbz : IsFirstZero (K σ₀) b₀ := by have := hF.isFirstZero hσ0; rwa [hby] at this
  obtain ⟨hK1, hK2⟩ := hsol.concave_lower hσ0 hbz ⟨hX₀0, hX₀b.le⟩
  have hKd := hsol.deriv_nonpos hσ0 hbz ⟨hX₀0, hX₀b.le⟩
  have hKx : 0 < K σ₀ X₀ := by
    have : 0 < b₀ * K σ₀ X₀ := by linarith
    exact pos_of_mul_pos_right this hb₀0.le
  have hKx' : K (sigmaOf K (bM ν c₀ (a t₀) (z t₀))) (ξ t₀ * √(a t₀ / ν)) ≠ 0 := by
    rw [hσt, hst, ← hσ₀, ← hX₀]; exact hKx.ne'
  have hlog := hK.log hKx'
  rw [hσt, hst, ← hσ₀, ← hX₀] at hlog
  refine ⟨_, hlog, ?_⟩
  -- identify `-σ'(b) = k/y(b)`
  have hσ' : -(exp (-b₀ ^ 2 / 2) * K' σ₀ b₀ ^ 2) / I₂ = -(k / Y σ₀ b₀) := by
    have hI0 : 0 < I₂ := by rw [← hI]; positivity
    rw [← hI]
    field_simp
    rw [hk]; ring
  have hD₀ := kparam_alg (a := a₀) (a' := a') (s := s₀) (ζ := ζ₀) (ζ' := ζ') (ξ := ξ t₀) (ξ' := ξ')
    (b := b₀) (X := X₀) (k := k) (R := Y σ₀ X₀ / Y σ₀ b₀)
    (N := X₀ * K' σ₀ X₀ + b₀ * k * (Y σ₀ X₀ / Y σ₀ b₀)) (Kx := K σ₀ X₀) (Kd := K' σ₀ X₀)
    (D₀ := -(-(exp (-b₀ ^ 2 / 2) * K' σ₀ b₀ ^ 2) / I₂ *
        (ζ' * s₀ + ζ₀ * (s₀ * a' / (2 * a₀)))) * Y σ₀ X₀ +
      (ξ' * s₀ + ξ t₀ * (s₀ * a' / (2 * a₀))) * K' σ₀ X₀)
    ha0 hs0 hb₀ hX₀ hξζ hX₀0 (by rw [hσ']; field_simp) rfl hNb hR0 hR32 hk0 hk2 hKd hK1 hK2
  have hb2 : b₀ ^ 2 ≤ 8 * a₀ := by
    have h1 : b₀ ^ 2 = ζ₀ ^ 2 * s₀ ^ 2 := by rw [hb₀]; ring
    have h2 : ζ₀ ^ 2 ≤ 4 := by nlinarith
    rw [h1]; nlinarith
  have hb4 : b₀ ^ 4 ≤ 64 * a₀ ^ 2 := by
    have : b₀ ^ 4 = (b₀ ^ 2) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg b₀]
  have hδ : 0 < ζ₀ - ξ t₀ := by linarith
  have f1 : 20 * |a'| * b₀ ^ 4 / a₀ ≤ 1280 * a₀ * |a'| := by
    rw [div_le_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left hb4 (by positivity : (0 : ℝ) ≤ 20 * |a'|)
    calc 20 * |a'| * b₀ ^ 4 ≤ 20 * |a'| * (64 * a₀ ^ 2) := this
      _ = 1280 * a₀ * |a'| * a₀ := by ring
  have f2 : (64 * b₀ ^ 2 * |ζ'| + |ξ'|) / (ζ₀ - ξ t₀) ≤
      (512 * a₀ * ((|z'| + 2 * |a'|) / P) + |ξ'|) / (ζ₀ - ξ t₀) := by
    apply div_le_div_of_nonneg_right _ hδ.le
    have h1 : 64 * b₀ ^ 2 * |ζ'| ≤ 64 * (8 * a₀) * ((|z'| + 2 * |a'|) / P) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by norm_num)) hζ'b (abs_nonneg _) (by positivity)
    linarith
  calc _ ≤ 20 * |a'| * b₀ ^ 4 / a₀ + (64 * b₀ ^ 2 * |ζ'| + |ξ'|) / (ζ₀ - ξ t₀) := hD₀
    _ ≤ _ := by linarith

end ColdFamily

end ThermoBlowup
