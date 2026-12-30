/-
# The hot half-line, Step 3: the temperature fixed point

This file formalizes Step 3 of the proof of Lemma `hotv3:construction` (and the existence and
uniqueness assertions of the lemma) in an abstract form:

> Write `r = LEf` and define `(𝒯ω)(x) = ∫_R^x m(s)⁻¹ ∫_s^∞ m(t) r(t) dt ds`. By the bounds on
> `E` and the power comparison, `r(t) ≤ CP²At^{-2+μ/a}`, so `0 ≤ (𝒯ω)' ≤ Cb_*x^{-3+μ/a}`. For
> two temperature inputs, the logarithmic fuel slopes satisfy
> `(ρ₁ - ρ₂)' = k₁₂(ρ₁ - ρ₂) - (V₁ - V₂)` with `k₁₂ = ρ₁ + ρ₂ + ax/ν`; the difference is
> bounded, so `|ρ₁ - ρ₂| ≤ CPx⁻¹d` and `|log(f₁/f₂)(t)| ≤ CP log(t/R) d`. With
> `|u - v| ≤ max(u, v)|log u - log v|`, `|r₁ - r₂|(t) ≤ CP²At^{-3/2}d`, and
> `‖𝒯ω₁ - 𝒯ω₂‖_* ≤ Cb_*d < d/2`. The two contractions establish existence and uniqueness in the
> stated class.

The free temperature `W` (with `W'' = axW' + 2a`, i.e. `W' = v_a`) and all constants enter
through `HotData`: the envelope `νκ₀²/x² ≤ e^{W-1}`, `e^W ≤ C_E/x²`, the fuel decay rate `κ`
on `[R, 2]`, the Riccati radius `M`, and one smallness condition
`2Le C_E AΘ ≤ aδ`, where `Θ = 1 + Λ/κ + e^{-κ(2-R)}(1 + 4Λ)`, `Λ = eC_E/(νκ₀)`. In the paper's
regime `C_E, κ₀², κ², Λ²` are of size `P²`, so `Θ = O(1)` and the smallness condition is
`Cb_* ≤ δ = β^{-1.7}`.

The trial corrections are `ω' = τ(x)/x²` with `τ ∈ BCF([R, ∞))`, `‖τ‖ ≤ δ`; for each trial the
fuel comes from `HotFuel.lean`, and the fixed point from Mathlib's Banach fixed point theorem.
-/
import ThermoBlowup.HotFuel

open Real Set Filter Topology MeasureTheory intervalIntegral BoundedContinuousFunction

namespace ThermoBlowup

/-! ### Trial temperatures -/

/-- The trial slope `ω'(x) = τ(max(R, x))/max(R, x)²` of `τ ∈ BCF([R, ∞))`. -/
noncomputable def sig2 {R : ℝ} (τ : Ici R →ᵇ ℝ) (x : ℝ) : ℝ :=
  τ ⟨max R x, le_max_left R x⟩ / max R x ^ 2

/-- The trial correction `ω(x) = ∫_R^x ω'`. -/
noncomputable def omOf {R : ℝ} (τ : Ici R →ᵇ ℝ) (x : ℝ) : ℝ := ∫ t in R..x, sig2 τ t

/-- The trial potential `E = e^{W + ω}`. -/
noncomputable def Etr (W : ℝ → ℝ) {R : ℝ} (τ : Ici R →ᵇ ℝ) (x : ℝ) : ℝ := exp (W x + omOf τ x)

/-- Its derivative `E' = E(W' + ω')`. -/
noncomputable def Etr' (W W' : ℝ → ℝ) {R : ℝ} (τ : Ici R →ᵇ ℝ) (x : ℝ) : ℝ :=
  Etr W τ x * (W' x + sig2 τ x)

section Trial

variable {R : ℝ}

lemma sig2_of_le (τ : Ici R →ᵇ ℝ) {x : ℝ} (hx : R ≤ x) : sig2 τ x = τ ⟨x, hx⟩ / x ^ 2 := by
  unfold sig2
  have : (⟨max R x, le_max_left R x⟩ : Ici R) = ⟨x, hx⟩ := Subtype.ext (max_eq_right hx)
  rw [this, max_eq_right hx]

lemma continuous_sig2 (hR : 0 < R) (τ : Ici R →ᵇ ℝ) : Continuous (sig2 τ) := by
  unfold sig2
  have h1 : Continuous fun x : ℝ => (⟨max R x, le_max_left R x⟩ : Ici R) :=
    (continuous_const.max continuous_id).subtype_mk _
  exact (τ.continuous.comp h1).div ((continuous_const.max continuous_id).pow 2)
    fun x => (pow_pos (hR.trans_le (le_max_left R x)) 2).ne'

lemma abs_sig2_le (hR : 0 < R) (τ : Ici R →ᵇ ℝ) (x : ℝ) : |sig2 τ x| ≤ ‖τ‖ / R ^ 2 := by
  unfold sig2
  have hm : 0 < max R x := hR.trans_le (le_max_left R x)
  rw [abs_div, abs_of_pos (pow_pos hm 2)]
  calc |τ ⟨max R x, le_max_left R x⟩| / max R x ^ 2 ≤ ‖τ‖ / max R x ^ 2 :=
        div_le_div_of_nonneg_right (τ.norm_coe_le_norm _) (pow_pos hm 2).le
    _ ≤ ‖τ‖ / R ^ 2 := div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hR 2)
        (pow_le_pow_left₀ hR.le (le_max_left R x) 2)

lemma abs_sig2_le_of_le (hR : 0 < R) (τ : Ici R →ᵇ ℝ) {x : ℝ} (hx : R ≤ x) :
    |sig2 τ x| ≤ ‖τ‖ / x ^ 2 := by
  rw [sig2_of_le τ hx, abs_div, abs_of_pos (pow_pos (hR.trans_le hx) 2)]
  exact div_le_div_of_nonneg_right (τ.norm_coe_le_norm _) (pow_pos (hR.trans_le hx) 2).le

lemma abs_sig2_sub_le (hR : 0 < R) (τ₁ τ₂ : Ici R →ᵇ ℝ) {x : ℝ} (hx : R ≤ x) :
    |sig2 τ₁ x - sig2 τ₂ x| ≤ dist τ₁ τ₂ / x ^ 2 := by
  rw [sig2_of_le τ₁ hx, sig2_of_le τ₂ hx, ← sub_div, abs_div,
    abs_of_pos (pow_pos (hR.trans_le hx) 2), ← Real.dist_eq]
  exact div_le_div_of_nonneg_right
    (BoundedContinuousFunction.dist_coe_le_dist (f := τ₁) (g := τ₂) _)
    (pow_pos (hR.trans_le hx) 2).le

lemma hasDerivAt_omOf (hR : 0 < R) (τ : Ici R →ᵇ ℝ) (x : ℝ) :
    HasDerivAt (omOf τ) (sig2 τ x) x :=
  ((continuous_sig2 hR τ).integral_hasStrictDerivAt R x).hasDerivAt

lemma omOf_self (τ : Ici R →ᵇ ℝ) : omOf τ R = 0 := by simp [omOf]

lemma continuous_omOf (hR : 0 < R) (τ : Ici R →ᵇ ℝ) : Continuous (omOf τ) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_omOf hR τ x).continuousAt

/-- `|ω(x)| ≤ ‖τ‖|x - R|/R²` everywhere. -/
lemma abs_omOf_le (hR : 0 < R) (τ : Ici R →ᵇ ℝ) (x : ℝ) :
    |omOf τ x| ≤ ‖τ‖ / R ^ 2 * |x - R| := by
  unfold omOf
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := R) (b := x)
    (C := ‖τ‖ / R ^ 2) (f := sig2 τ) (fun t _ => by
      rw [Real.norm_eq_abs]; exact abs_sig2_le hR τ t)
  rw [Real.norm_eq_abs] at h
  exact h

/-- A comparison for the integral of `c/t²`: if `|g| ≤ c/t²` on `[R, x]`, then
`|∫_R^x g| ≤ c/R`. -/
lemma abs_integral_le_of_inv_sq (hR : 0 < R) {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ}
    (hc : 0 ≤ c) {x : ℝ} (hx : R ≤ x) (hb : ∀ t ∈ Icc R x, |g t| ≤ c / t ^ 2) :
    |∫ t in R..x, g t| ≤ c / R := by
  have hd : ∀ t ∈ Icc R x, HasDerivAt (fun t => -(c / t)) (c / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hR.trans_le ht.1).ne'
    have := ((hasDerivAt_id t).inv ht0).const_mul c
    refine this.fun_neg.congr_deriv ?_
    simp only [id]
    field_simp
  have hG := fun t (ht : t ∈ Icc R x) => (hg.integral_hasStrictDerivAt R t).hasDerivAt
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := fun t => ∫ s in R..t, g s) (φ' := g)
    (ψ := fun t => -(c / t)) (ψ' := fun t => c / t ^ 2) hx hG hd
    (fun t ht => (le_abs_self _).trans (hb t ht))
  have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun t => -(∫ s in R..t, g s)) (φ' := fun t => -g t)
    (ψ := fun t => -(c / t)) (ψ' := fun t => c / t ^ 2) hx (fun t ht => (hG t ht).neg) hd
    (fun t ht => (neg_le_abs _).trans (hb t ht))
  simp only [intervalIntegral.integral_same, neg_zero, sub_zero] at h1 h2
  have hx0 : 0 < x := hR.trans_le hx
  have h3 : 0 ≤ c / x := div_nonneg hc hx0.le
  rw [abs_le]
  constructor <;> linarith

/-- `|ω(x)| ≤ ‖τ‖/R` for `x ≥ R`. -/
lemma abs_omOf_le_of_le (hR : 0 < R) (τ : Ici R →ᵇ ℝ) {x : ℝ} (hx : R ≤ x) :
    |omOf τ x| ≤ ‖τ‖ / R :=
  abs_integral_le_of_inv_sq hR (continuous_sig2 hR τ) (norm_nonneg _) hx
    fun _ ht => abs_sig2_le_of_le hR τ ht.1

/-- `|ω₁(x) - ω₂(x)| ≤ d/R` for `x ≥ R`. -/
lemma abs_omOf_sub_le (hR : 0 < R) (τ₁ τ₂ : Ici R →ᵇ ℝ) {x : ℝ} (hx : R ≤ x) :
    |omOf τ₁ x - omOf τ₂ x| ≤ dist τ₁ τ₂ / R := by
  unfold omOf
  rw [← intervalIntegral.integral_sub ((continuous_sig2 hR τ₁).intervalIntegrable _ _)
    ((continuous_sig2 hR τ₂).intervalIntegrable _ _)]
  exact abs_integral_le_of_inv_sq hR ((continuous_sig2 hR τ₁).sub (continuous_sig2 hR τ₂))
    dist_nonneg hx fun t ht => abs_sig2_sub_le hR τ₁ τ₂ ht.1

end Trial

/-! ### The data -/

/-- `Λ = eC_E/(νκ₀)`, the Lipschitz constant of the fuel slopes (`|ρ₁ - ρ₂| ≤ Λd/x`). -/
noncomputable def hotLam (ν CE κ₀ : ℝ) : ℝ := exp 1 * CE / (ν * κ₀)

/-- `Θ = 1 + Λ/κ + e^{-κ(2-R)}(1 + 4Λ)`, the constant of the fuel envelope
`f(1 + Λ log(t/R)) ≤ AΘ√t`. -/
noncomputable def hotTheta (ν R CE κ₀ κ : ℝ) : ℝ :=
  (1 + hotLam ν CE κ₀ / κ) + exp (-(κ * (2 - R))) * (1 + 4 * hotLam ν CE κ₀)

/-- **The data of the hot half-line problem** (abstract form). -/
structure HotData (ν a μ R A L δ M Cw CE κ₀ κ : ℝ) (W W' : ℝ → ℝ) : Prop where
  hν : 0 < ν
  hν1 : ν ≤ 1
  ha : 0 < a
  hμ : 0 < μ
  hμa4 : 4 * μ ≤ a
  hR : 1 ≤ R
  hR2 : R < 2
  hA : 0 < A
  hL : 0 < L
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hW : ∀ x, HasDerivAt W (W' x) x
  hW' : ∀ x, HasDerivAt W' (a * x * W' x + 2 * a) x
  hWleft : ∀ x ≤ R, W R ≤ W x
  hμE : μ < exp (W R - 2)
  hμ4 : 4 * ν * μ < a ^ 2
  hμ8 : 8 * ν * μ ≤ a ^ 2 * R ^ 2
  hCw : 1 ≤ Cw
  hWd : ∀ x ≥ R, |W' x| ≤ (Cw - 1) / x
  hCE : 0 < CE
  hWup : ∀ x ≥ R, exp (W x) ≤ CE / x ^ 2
  hκ₀ : 0 < κ₀
  hWlow : ∀ x ≥ R, κ₀ / x ≤ √(exp (W x - 1) / ν)
  hκ : 0 < κ
  hdecay : ∀ x ∈ Icc R 2, κ + a * x / (2 * ν) + M / x ≤ √(exp (W x - 1) / ν)
  hM : 2 * (2 + Cw / 4) ≤ M
  hMa : 8 * ν * M ≤ a * R ^ 2
  hsmall : 2 * L * exp 1 * CE * A * hotTheta ν R CE κ₀ κ ≤ a * δ

namespace HotData

variable {ν a μ R A L δ M Cw CE κ₀ κ : ℝ} {W W' : ℝ → ℝ}

lemma hR0 (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') : 0 < R := by
  linarith [hD.hR]

lemma continuous_W (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') : Continuous W :=
  continuous_iff_continuousAt.mpr fun x => (hD.hW x).continuousAt

lemma continuous_W' (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') : Continuous W' :=
  continuous_iff_continuousAt.mpr fun x => (hD.hW' x).continuousAt

lemma hasDerivAt_Etr (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') (τ : Ici R →ᵇ ℝ)
    (x : ℝ) : HasDerivAt (Etr W τ) (Etr' W W' τ x) x := by
  have h := ((hD.hW x).add (hasDerivAt_omOf hD.hR0 τ x)).exp
  unfold Etr'
  refine h.congr_deriv ?_
  unfold Etr
  simp only [Pi.add_apply]

lemma omOf_le_one (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) {x : ℝ} (hx : R ≤ x) : |omOf τ x| ≤ 1 := by
  have h := abs_omOf_le_of_le hD.hR0 τ hx
  have h1 : ‖τ‖ / R ≤ 1 := by
    rw [div_le_one hD.hR0]; linarith [hD.hδ1, hD.hR]
  linarith

/-- On `[R, ∞)`: `e^{W-1} ≤ E ≤ eC_E/x²`. -/
lemma Etr_bounds (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) {x : ℝ} (hx : R ≤ x) :
    exp (W x - 1) ≤ Etr W τ x ∧ Etr W τ x ≤ exp 1 * CE / x ^ 2 := by
  have h := abs_le.mp (hD.omOf_le_one hτ hx)
  unfold Etr
  constructor
  · exact exp_le_exp.mpr (by linarith)
  · have h1 : exp (W x + omOf τ x) ≤ exp (W x) * exp 1 := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have h2 := hD.hWup x hx
    have h3 : exp (W x) * exp 1 ≤ CE / x ^ 2 * exp 1 :=
      mul_le_mul_of_nonneg_right h2 (exp_pos 1).le
    have e : CE / x ^ 2 * exp 1 = exp 1 * CE / x ^ 2 := by ring
    linarith

/-- **Each trial temperature is a prescribed temperature for the fuel step.** -/
lemma tempData (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) : HotTempData ν a μ R Cw (Etr W τ) (Etr' W W' τ) where
  hν := hD.hν
  ha := hD.ha
  hR := hD.hR0
  hμ := hD.hμ.le
  hμa := hD.hμ8
  hCw := by linarith [hD.hCw]
  hE := hD.hasDerivAt_Etr τ
  hE' := by
    unfold Etr'
    have h1 : Continuous (Etr W τ) := by
      unfold Etr
      exact (hD.continuous_W.add (continuous_omOf hD.hR0 τ)).rexp
    exact h1.mul (hD.continuous_W'.add (continuous_sig2 hD.hR0 τ))
  Epos x := exp_pos _
  Qpos x := by
    have hν := hD.hν
    have hR := hD.hR
    unfold Qf
    have hE : 0 < Etr W τ x := exp_pos _
    rcases le_or_gt R x with hx | hx
    · -- `x ≥ R`: `a²x²/(4ν²) ≥ 2μ/ν`
      have h1 : 8 * ν * μ ≤ a ^ 2 * x ^ 2 := by
        have : a ^ 2 * R ^ 2 ≤ a ^ 2 * x ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx 2) (sq_nonneg a)
        linarith [hD.hμ8]
      have h2 : μ / ν ≤ a ^ 2 * x ^ 2 / (4 * ν ^ 2) := by
        rw [div_le_div_iff₀ hν (by positivity)]
        have := hD.hμ.le
        nlinarith
      have h3 : 0 < Etr W τ x / ν := div_pos hE hν
      have e : (Etr W τ x - μ) / ν = Etr W τ x / ν - μ / ν := by ring
      linarith
    · rcases le_or_gt (-1) x with hx1 | hx1
      · -- `-1 ≤ x < R`: `E > μ`
        have h1 := abs_omOf_le hD.hR0 τ x
        have h2 : ‖τ‖ / R ^ 2 * |x - R| ≤ 2 := by
          rw [abs_of_neg (by linarith)]
          have h3 : ‖τ‖ / R ^ 2 ≤ 1 / R ^ 2 :=
            div_le_div_of_nonneg_right (hτ.trans hD.hδ1) (by positivity)
          have h4 : 1 / R ^ 2 * (-(x - R)) ≤ 2 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
            nlinarith
          calc ‖τ‖ / R ^ 2 * -(x - R) ≤ 1 / R ^ 2 * -(x - R) :=
                mul_le_mul_of_nonneg_right h3 (by linarith)
            _ ≤ 2 := h4
        have h5 : W R - 2 ≤ W x + omOf τ x := by
          have := hD.hWleft x hx.le
          have := (abs_le.mp (h1.trans h2)).1
          linarith
        have h6 : μ < Etr W τ x := lt_of_lt_of_le hD.hμE (exp_le_exp.mpr h5)
        have h7 : 0 < (Etr W τ x - μ) / ν := div_pos (by linarith) hν
        have h8 : 0 ≤ a ^ 2 * x ^ 2 / (4 * ν ^ 2) := by positivity
        linarith
      · -- `x < -1`: `a²x²/(4ν²) > μ/ν`
        have h1 : 1 ≤ x ^ 2 := by nlinarith
        have h2 : μ / ν < a ^ 2 * x ^ 2 / (4 * ν ^ 2) := by
          rw [div_lt_div_iff₀ hν (by positivity)]
          have h3 : a ^ 2 ≤ a ^ 2 * x ^ 2 := le_mul_of_one_le_right (sq_nonneg a) h1
          have h4 := hD.hμ4
          have h5 : μ * (4 * ν ^ 2) = ν * (4 * ν * μ) := by ring
          rw [h5]
          have h6 : ν * (4 * ν * μ) < ν * a ^ 2 := mul_lt_mul_of_pos_left h4 hν
          nlinarith
        have h3 : 0 < Etr W τ x / ν := div_pos hE hν
        have e : (Etr W τ x - μ) / ν = Etr W τ x / ν - μ / ν := by ring
        linarith
  hw x hx := by
    have hx0 : 0 < x := hD.hR0.trans_le hx
    unfold Etr'
    rw [abs_mul, abs_of_pos (show 0 < Etr W τ x from exp_pos _)]
    have h1 := hD.hWd x hx
    have h2 := abs_sig2_le_of_le hD.hR0 τ hx
    have h3 : ‖τ‖ / x ^ 2 ≤ 1 / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]
      nlinarith [hτ.trans hD.hδ1, hD.hR, norm_nonneg τ]
    have h4 : |W' x + sig2 τ x| ≤ Cw / x := by
      refine (abs_add_le _ _).trans ?_
      have e : Cw / x = (Cw - 1) / x + 1 / x := by ring
      linarith
    calc Etr W τ x * |W' x + sig2 τ x| ≤ Etr W τ x * (Cw / x) :=
          mul_le_mul_of_nonneg_left h4 (exp_pos _).le
      _ = Cw * Etr W τ x / x := by ring

end HotData

/-! ### Bounds for one trial -/

/-- The fuel properties of a Riccati correction `σ` for the trial `τ` (from `fuel_riccati`). -/
def FuelSigma (ν a μ R M : ℝ) (W W' : ℝ → ℝ) (τ : Ici R →ᵇ ℝ) (σ : ℝ → ℝ) : Prop :=
  Continuous σ ∧ (∀ x ≥ R, |σ x| ≤ M / x) ∧
    ∀ x ≥ R, HasDerivAt σ (kR ν a μ (Etr W τ) x * σ x + σ x ^ 2 -
      rhoRd ν a μ (Etr W τ) (Etr' W W' τ) x) x

/-- A comparison for integrals: if `|g| ≤ G'` on `[R, x]` with `G' = G'`, then
`|∫_R^x g| ≤ G(x) - G(R)`. -/
lemma abs_integral_le_of_deriv {R x : ℝ} (hx : R ≤ x) {g G G' : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ t ∈ Icc R x, HasDerivAt G (G' t) t) (hb : ∀ t ∈ Icc R x, |g t| ≤ G' t) :
    |∫ t in R..x, g t| ≤ G x - G R := by
  have hI := fun t (_ : t ∈ Icc R x) => (hg.integral_hasStrictDerivAt R t).hasDerivAt
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := fun t => ∫ s in R..t, g s) (φ' := g)
    hx hI hG (fun t ht => (le_abs_self _).trans (hb t ht))
  have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun t => -(∫ s in R..t, g s)) (φ' := fun t => -g t)
    hx (fun t ht => (hI t ht).neg) hG (fun t ht => (neg_le_abs _).trans (hb t ht))
  simp only [intervalIntegral.integral_same, neg_zero, sub_zero] at h1 h2
  rw [abs_le]
  constructor <;> linarith

namespace HotData

variable {ν a μ R A L δ M Cw CE κ₀ κ : ℝ} {W W' : ℝ → ℝ}

lemma hμa (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') : μ < a := by
  linarith [hD.hμa4, hD.hμ]

lemma hLam (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') : 0 ≤ hotLam ν CE κ₀ := by
  unfold hotLam
  have := hD.hν; have := hD.hCE; have := hD.hκ₀
  positivity

lemma hTheta (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') : 1 ≤ hotTheta ν R CE κ₀ κ := by
  unfold hotTheta
  have h1 := hD.hLam
  have h2 : 0 ≤ hotLam ν CE κ₀ / κ := div_nonneg h1 hD.hκ.le
  have h3 : 0 ≤ exp (-(κ * (2 - R))) * (1 + 4 * hotLam ν CE κ₀) := by positivity
  linarith

/-- The fuel decay rate: `ρ ≥ κ` on `[R, 2]`. -/
lemma rho_ge (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) {σ : ℝ → ℝ} (hσb : ∀ x ≥ R, |σ x| ≤ M / x) {x : ℝ} (hx : x ∈ Icc R 2) :
    κ ≤ rhoR ν a μ (Etr W τ) x + σ x := by
  have hT := hD.tempData hτ
  have hxR : R ≤ x := hx.1
  have h1 := hD.hdecay x hx
  have h2 : √(exp (W x - 1) / ν) ≤ √(Qf ν a μ (Etr W τ) x) := by
    apply Real.sqrt_le_sqrt
    have h3 := hT.Q_ge hxR
    have h4 : exp (W x - 1) / ν ≤ Etr W τ x / ν :=
      div_le_div_of_nonneg_right (hD.Etr_bounds hτ hxR).1 hD.hν.le
    have h5 : 0 ≤ a ^ 2 * x ^ 2 / (8 * ν ^ 2) := by positivity
    linarith
  have h3 := (abs_le.mp (hσb x hxR)).1
  unfold rhoR
  have e : -(a * x) / (2 * ν) = -(a * x / (2 * ν)) := by ring
  linarith

/-- `f ≤ Ae^{-κ(t-R)}` on `[R, 2]`. -/
lemma fuel_le_decay (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) {σ : ℝ → ℝ} (hσ : FuelSigma ν a μ R M W W' τ σ) {t : ℝ}
    (ht : t ∈ Icc R 2) :
    fuelOf A R (fun y => rhoR ν a μ (Etr W τ) y + σ y) t ≤ A * exp (-(κ * (t - R))) := by
  have hT := hD.tempData hτ
  have hρc : Continuous fun y => rhoR ν a μ (Etr W τ) y + σ y := hT.continuous_rhoR.add hσ.1
  have h1 := intervalIntegral.integral_mono_on ht.1
    (intervalIntegrable_const : IntervalIntegrable (fun _ => κ) volume R t)
    (hρc.intervalIntegrable R t) (fun s hs => hD.rho_ge hτ hσ.2.1 ⟨hs.1, hs.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  unfold fuelOf
  apply mul_le_mul_of_nonneg_left _ hD.hA.le
  apply exp_le_exp.mpr
  linarith

/-- `f(t) ≤ A(t/R)^{μ/a}` for `t ≥ R`. -/
lemma fuel_le_power (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) {σ : ℝ → ℝ} (hσ : FuelSigma ν a μ R M W W' τ σ) {t : ℝ} (ht : R ≤ t) :
    fuelOf A R (fun y => rhoR ν a μ (Etr W τ) y + σ y) t ≤ A * (t / R) ^ (μ / a) := by
  have h := (hD.tempData hτ).fuel_power hD.hμ hD.hμa hσ.1 hσ.2.2 hσ.2.1 hD.hA le_rfl ht
  rwa [fuelOf_self] at h

/-- `f(t) ≤ Ae^{-κ(2-R)}(t/2)^{μ/a}` for `t ≥ 2`. -/
lemma fuel_le_far (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) {σ : ℝ → ℝ} (hσ : FuelSigma ν a μ R M W W' τ σ) {t : ℝ} (ht : 2 ≤ t) :
    fuelOf A R (fun y => rhoR ν a μ (Etr W τ) y + σ y) t ≤
      A * exp (-(κ * (2 - R))) * (t / 2) ^ (μ / a) := by
  have h := (hD.tempData hτ).fuel_power hD.hμ hD.hμa hσ.1 hσ.2.2 hσ.2.1 hD.hA
    (t := 2) (by linarith [hD.hR2]) ht
  have h2 := hD.fuel_le_decay hτ hσ (t := 2) ⟨by linarith [hD.hR2], le_rfl⟩
  have h3 : 0 ≤ (t / 2) ^ (μ / a) := Real.rpow_nonneg (by linarith) _
  calc _ ≤ _ := h
    _ ≤ A * exp (-(κ * (2 - R))) * (t / 2) ^ (μ / a) := mul_le_mul_of_nonneg_right h2 h3

/-- **The fuel envelope**: `f(t)(1 + Λ log(t/R)) ≤ AΘ√t` for `t ≥ R`. -/
lemma fuel_env (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) {σ : ℝ → ℝ} (hσ : FuelSigma ν a μ R M W W' τ σ) {t : ℝ} (ht : R ≤ t) :
    fuelOf A R (fun y => rhoR ν a μ (Etr W τ) y + σ y) t * (1 + hotLam ν CE κ₀ * log (t / R)) ≤
      A * hotTheta ν R CE κ₀ κ * √t := by
  set F := fuelOf A R (fun y => rhoR ν a μ (Etr W τ) y + σ y) t with hF
  set Λ := hotLam ν CE κ₀ with hΛ
  have hΛ0 : 0 ≤ Λ := hD.hLam
  have hR := hD.hR
  have hR0 := hD.hR0
  have ht0 : 0 < t := hR0.trans_le ht
  have hF0 : 0 ≤ F := (fuelOf_pos hD.hA _ _).le
  have hlog0 : 0 ≤ log (t / R) := log_nonneg (by rw [le_div_iff₀ hR0]; linarith)
  have hsqrt : 1 ≤ √t := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  have hΘ := hD.hTheta
  rcases le_total t 2 with ht2 | ht2
  · -- the near interval
    have h1 := hD.fuel_le_decay hτ hσ ⟨ht, ht2⟩
    have hu : 0 ≤ t - R := by linarith
    have hlog : log (t / R) ≤ t - R := by
      have := Real.log_le_sub_one_of_pos (div_pos ht0 hR0)
      have h2 : t / R - 1 ≤ t - R := by
        rw [div_sub_one hR0.ne', div_le_iff₀ hR0]
        nlinarith
      linarith
    have hk := hD.hκ
    have hue : (t - R) * exp (-(κ * (t - R))) ≤ 1 / κ := by
      have h2 := add_one_le_exp (κ * (t - R))
      have h3 : exp (-(κ * (t - R))) * exp (κ * (t - R)) = 1 := by
        rw [← exp_add]; simp
      rw [le_div_iff₀ hk]
      have h4 : 0 ≤ exp (-(κ * (t - R))) := (exp_pos _).le
      nlinarith
    have hexp : exp (-(κ * (t - R))) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    calc F * (1 + Λ * log (t / R)) ≤ A * exp (-(κ * (t - R))) * (1 + Λ * (t - R)) := by
          apply mul_le_mul h1 (by nlinarith) (by positivity) (by have := hD.hA; positivity)
      _ = A * (exp (-(κ * (t - R))) + Λ * ((t - R) * exp (-(κ * (t - R))))) := by ring
      _ ≤ A * (1 + Λ * (1 / κ)) := by
          apply mul_le_mul_of_nonneg_left _ hD.hA.le
          have := mul_le_mul_of_nonneg_left hue hΛ0
          linarith
      _ ≤ A * hotTheta ν R CE κ₀ κ * 1 := by
          rw [mul_one]
          apply mul_le_mul_of_nonneg_left _ hD.hA.le
          unfold hotTheta
          have : 0 ≤ exp (-(κ * (2 - R))) * (1 + 4 * hotLam ν CE κ₀) := by positivity
          rw [← hΛ, mul_one_div]
          linarith
      _ ≤ A * hotTheta ν R CE κ₀ κ * √t :=
          mul_le_mul_of_nonneg_left hsqrt (by have := hD.hA; positivity)
  · -- the far interval
    have h1 := hD.fuel_le_far hτ hσ ht2
    have hp : μ / a ≤ 1 / 4 := by
      rw [div_le_iff₀ hD.ha]; linarith [hD.hμa4]
    have hq1 : (t / 2) ^ (μ / a) ≤ t ^ (1 / 4 : ℝ) := by
      calc (t / 2) ^ (μ / a) ≤ (t / 2) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ (by norm_num)]; linarith) hp
        _ ≤ t ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hq0 : 0 ≤ (t / 2) ^ (μ / a) := Real.rpow_nonneg (by linarith) _
    have hlog : log (t / R) ≤ 4 * t ^ (1 / 4 : ℝ) := by
      have h2 : log (t / R) ≤ log t :=
        log_le_log (div_pos ht0 hR0) (div_le_self ht0.le hR)
      have h3 := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 4)
      have e : t ^ (1 / 4 : ℝ) / (1 / 4) = 4 * t ^ (1 / 4 : ℝ) := by ring
      linarith
    have hs1 : 1 ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hss : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = √t := by
      rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
    have h2 : 1 + Λ * log (t / R) ≤ (1 + 4 * Λ) * t ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog hΛ0
      nlinarith
    calc F * (1 + Λ * log (t / R)) ≤
        A * exp (-(κ * (2 - R))) * (t / 2) ^ (μ / a) * ((1 + 4 * Λ) * t ^ (1 / 4 : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by have := hD.hA; positivity)
      _ ≤ A * exp (-(κ * (2 - R))) * t ^ (1 / 4 : ℝ) * ((1 + 4 * Λ) * t ^ (1 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hq1 (by have := hD.hA; positivity)
      _ = A * (exp (-(κ * (2 - R))) * (1 + 4 * Λ)) * (t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ)) := by
          ring
      _ ≤ A * hotTheta ν R CE κ₀ κ * √t := by
          rw [hss]
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hD.hA.le
          unfold hotTheta
          have : 0 ≤ hotLam ν CE κ₀ / κ := div_nonneg hΛ0 hD.hκ.le
          rw [← hΛ]
          linarith

/-- **The reaction envelope**: `r = LEf ≤ LeC_E AΘ/(t√t)` for `t ≥ R`. -/
lemma r_le (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ : Ici R →ᵇ ℝ}
    (hτ : ‖τ‖ ≤ δ) {σ : ℝ → ℝ} (hσ : FuelSigma ν a μ R M W W' τ σ) {t : ℝ} (ht : R ≤ t) :
    L * Etr W τ t * fuelOf A R (fun y => rhoR ν a μ (Etr W τ) y + σ y) t ≤
      L * exp 1 * CE * A * hotTheta ν R CE κ₀ κ / (t * √t) := by
  set F := fuelOf A R (fun y => rhoR ν a μ (Etr W τ) y + σ y) t with hF
  have ht0 : 0 < t := hD.hR0.trans_le ht
  have hF0 : 0 ≤ F := (fuelOf_pos hD.hA _ _).le
  have hE := (hD.Etr_bounds hτ ht).2
  have henv := hD.fuel_env hτ hσ ht
  have hlog0 : 0 ≤ hotLam ν CE κ₀ * log (t / R) :=
    mul_nonneg hD.hLam (log_nonneg (by rw [le_div_iff₀ hD.hR0]; linarith))
  have hF1 : F ≤ A * hotTheta ν R CE κ₀ κ * √t := by nlinarith
  have hst : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hs0 : 0 < √t := Real.sqrt_pos.mpr ht0
  have hL := hD.hL
  calc L * Etr W τ t * F ≤ L * (exp 1 * CE / t ^ 2) * (A * hotTheta ν R CE κ₀ κ * √t) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hE hL.le) hF1 hF0
        have := hD.hCE; positivity
    _ = L * exp 1 * CE * A * hotTheta ν R CE κ₀ κ / (t * √t) := by
        have ht2 : t ^ 2 = t * √t * √t := by rw [mul_assoc, hst]; ring
        rw [ht2]
        field_simp

end HotData

/-! ### Two trials -/

namespace HotData

variable {ν a μ R A L δ M Cw CE κ₀ κ : ℝ} {W W' : ℝ → ℝ}

/-- `|E₁ - E₂| ≤ eC_E d/t²` on `[R, ∞)`. -/
lemma Etr_sub_le (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ₁ τ₂ : Ici R →ᵇ ℝ}
    (h₁ : ‖τ₁‖ ≤ δ) (h₂ : ‖τ₂‖ ≤ δ) {t : ℝ} (ht : R ≤ t) :
    |Etr W τ₁ t - Etr W τ₂ t| ≤ exp 1 * CE * dist τ₁ τ₂ / t ^ 2 := by
  unfold Etr
  have h := abs_exp_sub_exp_le (W t + omOf τ₁ t) (W t + omOf τ₂ t)
  have hm : max (W t + omOf τ₁ t) (W t + omOf τ₂ t) ≤ W t + 1 :=
    max_le (by linarith [(abs_le.mp (hD.omOf_le_one h₁ ht)).2])
      (by linarith [(abs_le.mp (hD.omOf_le_one h₂ ht)).2])
  have hd : |W t + omOf τ₁ t - (W t + omOf τ₂ t)| ≤ dist τ₁ τ₂ := by
    rw [show W t + omOf τ₁ t - (W t + omOf τ₂ t) = omOf τ₁ t - omOf τ₂ t by ring]
    exact (abs_omOf_sub_le hD.hR0 τ₁ τ₂ ht).trans (div_le_self dist_nonneg hD.hR)
  have he : exp (max (W t + omOf τ₁ t) (W t + omOf τ₂ t)) ≤ exp 1 * CE / t ^ 2 := by
    refine (exp_le_exp.mpr hm).trans ?_
    rw [exp_add]
    have := mul_le_mul_of_nonneg_right (hD.hWup t ht) (exp_pos 1).le
    have e : CE / t ^ 2 * exp 1 = exp 1 * CE / t ^ 2 := by ring
    linarith
  calc |exp (W t + omOf τ₁ t) - exp (W t + omOf τ₂ t)| ≤
      exp (max (W t + omOf τ₁ t) (W t + omOf τ₂ t)) *
        |W t + omOf τ₁ t - (W t + omOf τ₂ t)| := h
    _ ≤ exp 1 * CE / t ^ 2 * dist τ₁ τ₂ :=
        mul_le_mul he hd (abs_nonneg _) (by have := hD.hCE; positivity)
    _ = exp 1 * CE * dist τ₁ τ₂ / t ^ 2 := by ring

set_option maxHeartbeats 1000000 in
/-- **The fuel slopes are Lipschitz**: `|ρ₁ - ρ₂| ≤ Λd/x` on `[R, ∞)`, from the bounded
solution of `Δ' = k₁₂Δ - (V₁ - V₂)`, `k₁₂ = ρ₁ + ρ₂ + ax/ν ≥ κ₀/x`. -/
lemma rho_sub_le (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ₁ τ₂ : Ici R →ᵇ ℝ}
    (h₁ : ‖τ₁‖ ≤ δ) (h₂ : ‖τ₂‖ ≤ δ) {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : FuelSigma ν a μ R M W W' τ₁ σ₁)
    (hσ₂ : FuelSigma ν a μ R M W W' τ₂ σ₂) {x : ℝ} (hx : R ≤ x) :
    |(rhoR ν a μ (Etr W τ₁) x + σ₁ x) - (rhoR ν a μ (Etr W τ₂) x + σ₂ x)| ≤
      hotLam ν CE κ₀ * dist τ₁ τ₂ / x := by
  have hT₁ := hD.tempData h₁
  have hT₂ := hD.tempData h₂
  have hν := hD.hν
  have ha := hD.ha
  have hR0 := hD.hR0
  set d := dist τ₁ τ₂ with hd
  have hd0 : 0 ≤ d := dist_nonneg
  set ρ₁ := fun y => rhoR ν a μ (Etr W τ₁) y + σ₁ y with hρ₁
  set ρ₂ := fun y => rhoR ν a μ (Etr W τ₂) y + σ₂ y with hρ₂
  have hρ₁c : Continuous ρ₁ := hT₁.continuous_rhoR.add hσ₁.1
  have hρ₂c : Continuous ρ₂ := hT₂.continuous_rhoR.add hσ₂.1
  set k₁₂ := fun y => ρ₁ y + ρ₂ y + a * y / ν with hk₁₂
  have hkc : Continuous k₁₂ := by
    simp only [hk₁₂]; exact (hρ₁c.add hρ₂c).add (by fun_prop)
  -- lower bounds for `k₁₂`
  have hkQ : ∀ t ≥ R, (√(Qf ν a μ (Etr W τ₁) t) + √(Qf ν a μ (Etr W τ₂) t)) / 2 ≤ k₁₂ t := by
    intro t ht
    have ht0 : 0 < t := hR0.trans_le ht
    have hs₁ := hT₁.sqrtQ_ge_lin ht
    have hs₂ := hT₂.sqrtQ_ge_lin ht
    have hb₁ := (abs_le.mp (hσ₁.2.1 t ht)).1
    have hb₂ := (abs_le.mp (hσ₂.2.1 t ht)).1
    have hM : M / t ≤ a * t / (8 * ν) := by
      rw [div_le_div_iff₀ ht0 (by positivity)]
      have h1 : a * R ^ 2 ≤ a * t ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le ht 2) ha.le
      nlinarith [hD.hMa]
    simp only [hk₁₂, hρ₁, hρ₂]
    unfold rhoR
    have e1 : a * t / (4 * ν) = 2 * (a * t / (8 * ν)) := by ring
    have e2 : -(a * t) / (2 * ν) = -(a * t / (2 * ν)) := by ring
    have e3 : a * t / ν = 2 * (a * t / (2 * ν)) := by ring
    linarith
  have hk_pos : ∀ t ≥ R, a * R / (4 * ν) ≤ k₁₂ t := by
    intro t ht
    have := hkQ t ht
    have hs₁ := hT₁.sqrtQ_ge_lin ht
    have hs₂ := hT₂.sqrtQ_ge_lin ht
    have h1 : a * R / (4 * ν) ≤ a * t / (4 * ν) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht ha.le) (by positivity)
    linarith
  have hk_κ₀ : ∀ t ≥ R, κ₀ / t ≤ k₁₂ t := by
    intro t ht
    have := hkQ t ht
    have hw := hD.hWlow t ht
    have hq : ∀ (τ : Ici R →ᵇ ℝ) (hτ : ‖τ‖ ≤ δ),
        √(exp (W t - 1) / ν) ≤ √(Qf ν a μ (Etr W τ) t) := by
      intro τ hτ
      apply Real.sqrt_le_sqrt
      have h3 := (hD.tempData hτ).Q_ge ht
      have h4 : exp (W t - 1) / ν ≤ Etr W τ t / ν :=
        div_le_div_of_nonneg_right (hD.Etr_bounds hτ ht).1 hν.le
      have h5 : 0 ≤ a ^ 2 * t ^ 2 / (8 * ν ^ 2) := by positivity
      linarith
    have := hq τ₁ h₁
    have := hq τ₂ h₂
    linarith
  have hB : BackKernel R (fun y => ∫ s in R..y, k₁₂ s) k₁₂ :=
    backKernel_of_integral hkc (by positivity) hk_pos
  -- the difference equation
  set g := fun y => (Etr W τ₁ y - Etr W τ₂ y) / ν with hg
  have hgc : Continuous g := by
    have h1 : Continuous (Etr W τ₁) := continuous_iff_continuousAt.mpr fun y =>
      (hD.hasDerivAt_Etr τ₁ y).continuousAt
    have h2 : Continuous (Etr W τ₂) := continuous_iff_continuousAt.mpr fun y =>
      (hD.hasDerivAt_Etr τ₂ y).continuousAt
    exact (h1.sub h2).div_const ν
  have hgb : ∀ t ≥ R, |g t| ≤ exp 1 * CE * d / (ν * t ^ 2) := by
    intro t ht
    simp only [hg]
    rw [abs_div, abs_of_pos hν, div_le_div_iff₀ hν (by have := hR0.trans_le ht; positivity)]
    have := hD.Etr_sub_le h₁ h₂ ht
    rw [le_div_iff₀ (by have := hR0.trans_le ht; positivity)] at this
    nlinarith
  have hΔ : ∀ t ≥ R, HasDerivAt (fun y => ρ₁ y - ρ₂ y) (k₁₂ t * (ρ₁ t - ρ₂ t) - g t) t := by
    intro t ht
    have h := (hT₁.hasDerivAt_rho (hσ₁.2.2 t ht)).sub (hT₂.hasDerivAt_rho (hσ₂.2.2 t ht))
    refine h.congr_deriv ?_
    simp only [hk₁₂, hρ₁, hρ₂, hg]
    ring
  -- boundedness of the difference
  have hρb : ∀ (τ : Ici R →ᵇ ℝ) (hτ : ‖τ‖ ≤ δ) (σ : ℝ → ℝ)
      (hσ : FuelSigma ν a μ R M W W' τ σ), ∀ t ≥ R,
      |rhoR ν a μ (Etr W τ) t + σ t| ≤
        (exp 1 * CE / R ^ 2 + μ) / ν / (a * R / (2 * ν)) + M / R := by
    intro τ hτ σ hσ t ht
    have ht0 : 0 < t := hR0.trans_le ht
    have h1 := (hD.tempData hτ).abs_rhoR_le_V ht
    have hE := (hD.Etr_bounds hτ ht).2
    have hE0 : 0 < Etr W τ t := exp_pos _
    have h2 : |(Etr W τ t - μ) / ν| ≤ (exp 1 * CE / R ^ 2 + μ) / ν := by
      rw [abs_div, abs_of_pos hν]
      apply div_le_div_of_nonneg_right _ hν.le
      have h3 : exp 1 * CE / t ^ 2 ≤ exp 1 * CE / R ^ 2 :=
        div_le_div_of_nonneg_left (by have := hD.hCE; positivity) (by positivity)
          (pow_le_pow_left₀ hR0.le ht 2)
      rw [abs_le]; constructor <;> linarith [hD.hμ]
    have h4 : |(Etr W τ t - μ) / ν| / (a * t / (2 * ν)) ≤
        (exp 1 * CE / R ^ 2 + μ) / ν / (a * R / (2 * ν)) := by
      apply div_le_div₀ (by have := hD.hCE; have := hD.hμ; positivity) h2 (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht ha.le) (by positivity)
    have h5 : |σ t| ≤ M / R :=
      (hσ.2.1 t ht).trans (div_le_div_of_nonneg_left (by linarith [hD.hM, hD.hCw]) hR0 ht)
    calc |rhoR ν a μ (Etr W τ) t + σ t| ≤ |rhoR ν a μ (Etr W τ) t| + |σ t| := abs_add_le _ _
      _ ≤ _ := add_le_add (h1.trans h4) h5
  have hint : IntegrableOn (fun t => exp (-(∫ s in R..t, k₁₂ s)) * g t) (Ioi x) := by
    refine hB.integrableOn_back hgc.continuousOn
      (G := exp 1 * CE * d / (ν * R ^ 2) / (a * R / (4 * ν))) (fun t ht => ?_) hx
    have h1 := hgb t ht
    have h2 : exp 1 * CE * d / (ν * t ^ 2) ≤ exp 1 * CE * d / (ν * R ^ 2) :=
      div_le_div_of_nonneg_left (by have := hD.hCE; positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le ht 2) hν.le)
    have h3 : exp 1 * CE * d / (ν * R ^ 2) =
        exp 1 * CE * d / (ν * R ^ 2) / (a * R / (4 * ν)) * (a * R / (4 * ν)) := by
      field_simp
    have h4 : exp 1 * CE * d / (ν * R ^ 2) / (a * R / (4 * ν)) * (a * R / (4 * ν)) ≤
        exp 1 * CE * d / (ν * R ^ 2) / (a * R / (4 * ν)) * k₁₂ t :=
      mul_le_mul_of_nonneg_left (hk_pos t ht) (by have := hD.hCE; positivity)
    linarith
  have heq := hB.back_unique (σ := fun y => ρ₁ y - ρ₂ y) hint (fun t ht => hΔ t (hx.trans ht))
    (B := 2 * ((exp 1 * CE / R ^ 2 + μ) / ν / (a * R / (2 * ν)) + M / R)) (fun t ht => by
      have h1 := hρb τ₁ h₁ σ₁ hσ₁ t (hx.trans ht)
      have h2 := hρb τ₂ h₂ σ₂ hσ₂ t (hx.trans ht)
      calc |ρ₁ t - ρ₂ t| ≤ |ρ₁ t| + |ρ₂ t| := abs_sub _ _
        _ ≤ _ := by simp only [hρ₁, hρ₂]; linarith)
  have hx0 : 0 < x := hR0.trans_le hx
  have hres := hB.abs_back_le (g := g) hx (G := hotLam ν CE κ₀ * d / x) (fun t ht => by
    have ht0 : 0 < t := hx0.trans_le ht
    have h1 := hgb t (hx.trans ht)
    have h2 := hk_κ₀ t (hx.trans ht)
    have h3 : exp 1 * CE * d / (ν * t ^ 2) = hotLam ν CE κ₀ * d / t * (κ₀ / t) := by
      unfold hotLam
      have := hD.hκ₀.ne'
      field_simp
    have h4 : hotLam ν CE κ₀ * d / t ≤ hotLam ν CE κ₀ * d / x :=
      div_le_div_of_nonneg_left (mul_nonneg hD.hLam hd0) hx0 ht
    have h5 : hotLam ν CE κ₀ * d / t * (κ₀ / t) ≤ hotLam ν CE κ₀ * d / x * k₁₂ t :=
      mul_le_mul h4 h2 (div_nonneg hD.hκ₀.le ht0.le)
        (div_nonneg (mul_nonneg hD.hLam hd0) hx0.le)
    linarith)
  rw [← heq] at hres
  simpa [hρ₁, hρ₂] using hres

/-- `|f₁ - f₂| ≤ max(f₁, f₂) Λd log(t/R)` on `[R, ∞)`. -/
lemma fuel_sub_le (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ₁ τ₂ : Ici R →ᵇ ℝ}
    (h₁ : ‖τ₁‖ ≤ δ) (h₂ : ‖τ₂‖ ≤ δ) {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : FuelSigma ν a μ R M W W' τ₁ σ₁)
    (hσ₂ : FuelSigma ν a μ R M W W' τ₂ σ₂) {t : ℝ} (ht : R ≤ t) :
    |fuelOf A R (fun y => rhoR ν a μ (Etr W τ₁) y + σ₁ y) t -
      fuelOf A R (fun y => rhoR ν a μ (Etr W τ₂) y + σ₂ y) t| ≤
      max (fuelOf A R (fun y => rhoR ν a μ (Etr W τ₁) y + σ₁ y) t)
        (fuelOf A R (fun y => rhoR ν a μ (Etr W τ₂) y + σ₂ y) t) *
      (hotLam ν CE κ₀ * dist τ₁ τ₂ * log (t / R)) := by
  have hT₁ := hD.tempData h₁
  have hT₂ := hD.tempData h₂
  have hR0 := hD.hR0
  set ρ₁ := fun y => rhoR ν a μ (Etr W τ₁) y + σ₁ y with hρ₁
  set ρ₂ := fun y => rhoR ν a μ (Etr W τ₂) y + σ₂ y with hρ₂
  have hρ₁c : Continuous ρ₁ := hT₁.continuous_rhoR.add hσ₁.1
  have hρ₂c : Continuous ρ₂ := hT₂.continuous_rhoR.add hσ₂.1
  -- the integrals
  have hI : |(∫ s in R..t, ρ₁ s) - ∫ s in R..t, ρ₂ s| ≤
      hotLam ν CE κ₀ * dist τ₁ τ₂ * log (t / R) := by
    rw [← intervalIntegral.integral_sub (hρ₁c.intervalIntegrable _ _)
      (hρ₂c.intervalIntegrable _ _)]
    have h := abs_integral_le_of_deriv ht (g := fun s => ρ₁ s - ρ₂ s) (hρ₁c.sub hρ₂c)
      (G := fun s => hotLam ν CE κ₀ * dist τ₁ τ₂ * log s)
      (G' := fun s => hotLam ν CE κ₀ * dist τ₁ τ₂ / s) (fun s hs => by
        have hs0 : s ≠ 0 := (hR0.trans_le hs.1).ne'
        have := (Real.hasDerivAt_log hs0).const_mul (hotLam ν CE κ₀ * dist τ₁ τ₂)
        refine this.congr_deriv ?_
        field_simp)
      (fun s hs => hD.rho_sub_le h₁ h₂ hσ₁ hσ₂ hs.1)
    have e : hotLam ν CE κ₀ * dist τ₁ τ₂ * log t - hotLam ν CE κ₀ * dist τ₁ τ₂ * log R =
        hotLam ν CE κ₀ * dist τ₁ τ₂ * log (t / R) := by
      rw [log_div (hR0.trans_le ht).ne' hR0.ne']; ring
    linarith
  unfold fuelOf
  have hA := hD.hA
  have h1 := abs_exp_sub_exp_le (-∫ s in R..t, ρ₁ s) (-∫ s in R..t, ρ₂ s)
  have hmax : A * exp (max (-∫ s in R..t, ρ₁ s) (-∫ s in R..t, ρ₂ s)) =
      max (A * exp (-∫ s in R..t, ρ₁ s)) (A * exp (-∫ s in R..t, ρ₂ s)) := by
    rcases le_total (-∫ s in R..t, ρ₁ s) (-∫ s in R..t, ρ₂ s) with h | h
    · rw [max_eq_right h, max_eq_right]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hA.le
    · rw [max_eq_left h, max_eq_left]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hA.le
  have e : |-(∫ s in R..t, ρ₁ s) - -(∫ s in R..t, ρ₂ s)| =
      |(∫ s in R..t, ρ₁ s) - ∫ s in R..t, ρ₂ s| := by
    rw [show -(∫ s in R..t, ρ₁ s) - -(∫ s in R..t, ρ₂ s) =
      -((∫ s in R..t, ρ₁ s) - ∫ s in R..t, ρ₂ s) by ring, abs_neg]
  rw [e] at h1
  rw [← mul_sub, abs_mul, abs_of_pos hA, ← hmax, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  exact h1.trans (mul_le_mul_of_nonneg_left hI (exp_pos _).le)

/-- **The reaction difference**: `|r₁ - r₂| ≤ LeC_E AΘd/(t√t)` on `[R, ∞)`. -/
lemma r_sub_le (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') {τ₁ τ₂ : Ici R →ᵇ ℝ}
    (h₁ : ‖τ₁‖ ≤ δ) (h₂ : ‖τ₂‖ ≤ δ) {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : FuelSigma ν a μ R M W W' τ₁ σ₁)
    (hσ₂ : FuelSigma ν a μ R M W W' τ₂ σ₂) {t : ℝ} (ht : R ≤ t) :
    |L * Etr W τ₁ t * fuelOf A R (fun y => rhoR ν a μ (Etr W τ₁) y + σ₁ y) t -
      L * Etr W τ₂ t * fuelOf A R (fun y => rhoR ν a μ (Etr W τ₂) y + σ₂ y) t| ≤
      L * exp 1 * CE * A * hotTheta ν R CE κ₀ κ * dist τ₁ τ₂ / (t * √t) := by
  set F₁ := fuelOf A R (fun y => rhoR ν a μ (Etr W τ₁) y + σ₁ y) t with hF₁
  set F₂ := fuelOf A R (fun y => rhoR ν a μ (Etr W τ₂) y + σ₂ y) t with hF₂
  set d := dist τ₁ τ₂ with hd
  set Λ := hotLam ν CE κ₀ with hΛ
  have hd0 : 0 ≤ d := dist_nonneg
  have ht0 : 0 < t := hD.hR0.trans_le ht
  have hL := hD.hL
  have hCE := hD.hCE
  have hF₁0 : 0 ≤ F₁ := (fuelOf_pos hD.hA _ _).le
  have hF₂0 : 0 ≤ F₂ := (fuelOf_pos hD.hA _ _).le
  have hlog0 : 0 ≤ log (t / R) := log_nonneg (by rw [le_div_iff₀ hD.hR0]; linarith)
  have hE₂ := (hD.Etr_bounds h₂ ht).2
  have hE₂0 : 0 ≤ Etr W τ₂ t := (exp_pos _).le
  have hdE := hD.Etr_sub_le h₁ h₂ ht
  have hdF := hD.fuel_sub_le h₁ h₂ hσ₁ hσ₂ ht
  have henv : max F₁ F₂ * (1 + Λ * log (t / R)) ≤ A * hotTheta ν R CE κ₀ κ * √t := by
    rcases le_total F₁ F₂ with h | h
    · rw [max_eq_right h]; exact hD.fuel_env h₂ hσ₂ ht
    · rw [max_eq_left h]; exact hD.fuel_env h₁ hσ₁ ht
  have hmax0 : 0 ≤ max F₁ F₂ := le_max_of_le_left hF₁0
  have e1 : L * Etr W τ₁ t * F₁ - L * Etr W τ₂ t * F₂ =
      L * ((Etr W τ₁ t - Etr W τ₂ t) * F₁ + Etr W τ₂ t * (F₁ - F₂)) := by ring
  have h1 : |(Etr W τ₁ t - Etr W τ₂ t) * F₁ + Etr W τ₂ t * (F₁ - F₂)| ≤
      exp 1 * CE * d / t ^ 2 * (max F₁ F₂ * (1 + Λ * log (t / R))) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hF₁0, abs_of_nonneg hE₂0]
    have h2 : |Etr W τ₁ t - Etr W τ₂ t| * F₁ ≤ exp 1 * CE * d / t ^ 2 * max F₁ F₂ :=
      mul_le_mul hdE (le_max_left _ _) hF₁0 (by positivity)
    have h3 : Etr W τ₂ t * |F₁ - F₂| ≤ exp 1 * CE / t ^ 2 * (max F₁ F₂ * (Λ * d * log (t / R))) :=
      mul_le_mul hE₂ hdF (abs_nonneg _) (by positivity)
    have e2 : exp 1 * CE * d / t ^ 2 * (max F₁ F₂ * (1 + Λ * log (t / R))) =
        exp 1 * CE * d / t ^ 2 * max F₁ F₂ +
          exp 1 * CE / t ^ 2 * (max F₁ F₂ * (Λ * d * log (t / R))) := by ring
    linarith
  have hst : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hs0 : 0 < √t := Real.sqrt_pos.mpr ht0
  rw [e1, abs_mul, abs_of_pos hL]
  calc L * |(Etr W τ₁ t - Etr W τ₂ t) * F₁ + Etr W τ₂ t * (F₁ - F₂)| ≤
      L * (exp 1 * CE * d / t ^ 2 * (A * hotTheta ν R CE κ₀ κ * √t)) := by
        apply mul_le_mul_of_nonneg_left (h1.trans ?_) hL.le
        exact mul_le_mul_of_nonneg_left henv (by positivity)
    _ = L * exp 1 * CE * A * hotTheta ν R CE κ₀ κ * d / (t * √t) := by
        have ht2 : t ^ 2 = t * √t * √t := by rw [mul_assoc, hst]; ring
        rw [ht2]
        field_simp

end HotData

/-! ### The theorem -/

/-- `c/(t√t) ≤ (c/(ay²√y))·(at)` for `0 < y ≤ t`. -/
lemma inv_three_halves_le {a c y t : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hy : 0 < y) (hyt : y ≤ t) :
    c / (t * √t) ≤ c / (a * (y ^ 2 * √y)) * (a * t) := by
  have ht : 0 < t := hy.trans_le hyt
  have hsy : 0 < √y := Real.sqrt_pos.mpr hy
  have hst : 0 < √t := Real.sqrt_pos.mpr ht
  have hs : √y ≤ √t := Real.sqrt_le_sqrt hyt
  have e : c / (a * (y ^ 2 * √y)) * (a * t) = c * t / (y ^ 2 * √y) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : y ^ 2 * √y ≤ t ^ 2 * √t :=
    mul_le_mul (pow_le_pow_left₀ hy.le hyt 2) hs hsy.le (by positivity)
  have h2 : c * (y ^ 2 * √y) ≤ c * (t ^ 2 * √t) := mul_le_mul_of_nonneg_left h1 hc
  nlinarith

lemma rhoR_congr {ν a μ x : ℝ} {E₁ E₂ : ℝ → ℝ} (h : E₁ x = E₂ x) :
    rhoR ν a μ E₁ x = rhoR ν a μ E₂ x := by
  unfold rhoR Qf; rw [h]

namespace HotData

variable {ν a μ R A L δ M Cw CE κ₀ κ : ℝ} {W W' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `hotv3:construction`: existence, uniqueness and the bounds** (abstract form).
Under `HotData`, the problem `νf'' - axf' + (μ - e^w)f = 0`, `w'' - axw' + Le^wf - 2a = 0`
on `[R, ∞)`, `f(R) = A`, `w(R) = W(R)`, has a solution with `w = W + ω`,
`0 ≤ ω' ≤ (LeC_E A/a)(x/R)^{μ/a}x⁻³`, `-f'/f = ρ_r + σ`, `|σ| ≤ M/x`, satisfying
`e^{W-1} ≤ e^w ≤ eC_E/x²`, `0 < f ≤ A(x/R)^{μ/a}`, `f ≤ Ae^{-κ(x-R)}` on `[R, 2]` and
`f ≤ Ae^{-κ(2-R)}(x/2)^{μ/a}` on `[2, ∞)`; it is the only solution in the class
`|ω'| ≤ δ/x²`, `|σ| ≤ M/x`. -/
theorem hot_bvp (hD : HotData ν a μ R A L δ M Cw CE κ₀ κ W W') :
    ∃ f f' w w' : ℝ → ℝ,
      (∀ x ≥ R, HasDerivAt f (f' x) x ∧
        HasDerivAt f' ((a * x * f' x - (μ - exp (w x)) * f x) / ν) x ∧
        HasDerivAt w (w' x) x ∧
        HasDerivAt w' (a * x * w' x - L * exp (w x) * f x + 2 * a) x) ∧
      f R = A ∧ w R = W R ∧
      (∀ x ≥ R, |-f' x / f x - rhoR ν a μ (fun y => exp (w y)) x| ≤ M / x) ∧
      (∀ x ≥ R, 0 ≤ w' x - W' x ∧
        w' x - W' x ≤ L * exp 1 * CE * A / a * (x / R) ^ (μ / a) / x ^ 3) ∧
      (∀ x ≥ R, exp (W x - 1) ≤ exp (w x) ∧ exp (w x) ≤ exp 1 * CE / x ^ 2) ∧
      (∀ x ≥ R, 0 < f x ∧ f x ≤ A * (x / R) ^ (μ / a)) ∧
      (∀ x ∈ Icc R 2, f x ≤ A * exp (-(κ * (x - R)))) ∧
      (∀ x ≥ 2, f x ≤ A * exp (-(κ * (2 - R))) * (x / 2) ^ (μ / a)) ∧
      (∀ g g' v v' : ℝ → ℝ,
        (∀ x ≥ R, HasDerivAt g (g' x) x ∧
          HasDerivAt g' ((a * x * g' x - (μ - exp (v x)) * g x) / ν) x ∧
          HasDerivAt v (v' x) x ∧
          HasDerivAt v' (a * x * v' x - L * exp (v x) * g x + 2 * a) x) →
        g R = A → v R = W R → (∀ x ≥ R, 0 < g x) →
        (∀ x ≥ R, |v' x - W' x| ≤ δ / x ^ 2) →
        (∀ x ≥ R, |-g' x / g x - rhoR ν a μ (fun y => exp (v y)) x| ≤ M / x) →
        ∀ x ≥ R, g x = f x ∧ v x = w x) := by
  have hν := hD.hν
  have ha := hD.ha
  have hR0 := hD.hR0
  have hδ := hD.hδ
  have hA := hD.hA
  have hL := hD.hL
  have hCE := hD.hCE
  have hΘ := hD.hTheta
  set Θ := hotTheta ν R CE κ₀ κ with hΘdef
  set C₃ := L * exp 1 * CE * A * Θ with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hC₃a : C₃ / a ≤ δ / 2 := by
    rw [div_le_iff₀ ha]; have := hD.hsmall; linarith
  -- the Riccati corrections of the trials
  have hex : ∀ τ : Ici R →ᵇ ℝ, ∃ σ : ℝ → ℝ, ‖τ‖ ≤ δ →
      FuelSigma ν a μ R M W W' τ σ ∧
      ∀ σ₁ : ℝ → ℝ, (∀ x ≥ R, HasDerivAt σ₁ (kR ν a μ (Etr W τ) x * σ₁ x + σ₁ x ^ 2 -
          rhoRd ν a μ (Etr W τ) (Etr' W W' τ) x) x) →
        (∀ x ≥ R, |σ₁ x| ≤ M / x) → ∀ x ≥ R, σ₁ x = σ x := by
    intro τ
    by_cases hτ : ‖τ‖ ≤ δ
    · obtain ⟨σ, h1, h2, h3, h4⟩ := (hD.tempData hτ).fuel_riccati hD.hM hD.hMa
      exact ⟨σ, fun _ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose σf hσf using hex
  set Ff : (Ici R →ᵇ ℝ) → ℝ → ℝ := fun τ =>
    fuelOf A R (fun y => rhoR ν a μ (Etr W τ) y + σf τ y) with hFf
  set rf : (Ici R →ᵇ ℝ) → ℝ → ℝ := fun τ t => L * Etr W τ t * Ff τ t with hrf
  set K₀ := fun x : ℝ => a * x ^ 2 / 2 with hK₀
  have hG : BackKernel R K₀ (fun x => a * x) := backKernel_gauss ha hR0.le
  -- properties of the reactions of trials in the ball
  have hrc : ∀ τ : Ici R →ᵇ ℝ, ‖τ‖ ≤ δ → Continuous (rf τ) := by
    intro τ hτ
    have hT := hD.tempData hτ
    have h1 : Continuous (Etr W τ) := hT.continuous_E
    have h2 : Continuous (Ff τ) := continuous_iff_continuousAt.mpr fun y =>
      (hasDerivAt_fuelOf (A := A) (R := R) (hT.continuous_rhoR.add (hσf τ hτ).1.1) y).continuousAt
    exact (continuous_const.mul h1).mul h2
  have hr0 : ∀ τ : Ici R →ᵇ ℝ, ∀ t, 0 ≤ rf τ t := fun τ t =>
    mul_nonneg (mul_nonneg hL.le (exp_pos _).le) (fuelOf_pos hA _ _).le
  have hrb : ∀ τ : Ici R →ᵇ ℝ, ‖τ‖ ≤ δ → ∀ t ≥ R, rf τ t ≤ C₃ / (t * √t) :=
    fun τ hτ t ht => hD.r_le hτ (hσf τ hτ).1 ht
  have hrk : ∀ τ : Ici R →ᵇ ℝ, ‖τ‖ ≤ δ → ∀ y ≥ R, ∀ t ≥ y,
      |rf τ t| ≤ C₃ / (a * (y ^ 2 * √y)) * (a * t) := by
    intro τ hτ y hy t ht
    rw [abs_of_nonneg (hr0 τ t)]
    exact (hrb τ hτ t (hy.trans ht)).trans
      (inv_three_halves_le ha hC₃0 (hR0.trans_le hy) ht)
  have hint : ∀ τ : Ici R →ᵇ ℝ, ‖τ‖ ≤ δ → ∀ x ≥ R,
      IntegrableOn (fun t => exp (-K₀ t) * rf τ t) (Ioi x) :=
    fun τ hτ x hx => hG.integrableOn_back (hrc τ hτ).continuousOn
      (fun t ht => hrk τ hτ R le_rfl t ht) hx
  have hbb : ∀ τ : Ici R →ᵇ ℝ, ‖τ‖ ≤ δ → ∀ y ≥ R, |back K₀ (rf τ) y| ≤ C₃ / (a * (y ^ 2 * √y)) :=
    fun τ hτ y hy => hG.abs_back_le hy (hrk τ hτ y hy)
  have hbc : ∀ τ : Ici R →ᵇ ℝ, ‖τ‖ ≤ δ → Continuous (back K₀ (rf τ)) :=
    fun τ hτ => hG.continuous_back (hrc τ hτ) (hint τ hτ R le_rfl)
  -- the map on the ball
  have hy2b : ∀ y : ℝ, R ≤ y → ∀ c : ℝ, 0 ≤ c → y ^ 2 * (c / (a * (y ^ 2 * √y))) ≤ c / a := by
    intro y hy c hc
    have hy0 : 0 < y := hR0.trans_le hy
    have hs1 : 1 ≤ √y := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by linarith [hD.hR])
    have e : y ^ 2 * (c / (a * (y ^ 2 * √y))) = c / a / √y := by
      field_simp
    rw [e]
    exact div_le_self (div_nonneg hc ha.le) hs1
  set S : Set (Ici R →ᵇ ℝ) := {τ | ‖τ‖ ≤ δ} with hSdef
  have hSc : IsClosed S := isClosed_le continuous_norm continuous_const
  set Tf : S → (Ici R →ᵇ ℝ) := fun τ =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici R => (y : ℝ) ^ 2 * back K₀ (rf τ) y)
      ((continuous_subtype_val.pow 2).mul ((hbc τ τ.2).comp continuous_subtype_val))
      (C₃ / a) (fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (hbb τ τ.2 y y.2) (sq_nonneg _)).trans
          (hy2b y y.2 C₃ hC₃0)) with hTfdef
  have hTf : ∀ (τ : S) (y : Ici R), Tf τ y = (y : ℝ) ^ 2 * back K₀ (rf τ) y := fun _ _ => rfl
  have hTS : ∀ τ : S, Tf τ ∈ S := by
    intro τ
    show ‖Tf τ‖ ≤ δ
    refine (BoundedContinuousFunction.norm_le hδ.le).mpr fun y => ?_
    rw [hTf, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have := (mul_le_mul_of_nonneg_left (hbb τ τ.2 y y.2) (sq_nonneg _)).trans
      (hy2b y y.2 C₃ hC₃0)
    linarith
  have hlip : ∀ τ₁ τ₂ : S, dist (Tf τ₁) (Tf τ₂) ≤ 2⁻¹ * dist τ₁ τ₂ := by
    intro τ₁ τ₂
    set d := dist (τ₁ : Ici R →ᵇ ℝ) τ₂ with hd
    have hd0 : 0 ≤ d := dist_nonneg
    rw [Subtype.dist_eq]
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun y => ?_
    have hy0 : 0 < (y : ℝ) := hR0.trans_le y.2
    rw [hTf, hTf, Real.dist_eq, ← mul_sub,
      BackKernel.back_sub (hint τ₁ τ₁.2 y y.2) (hint τ₂ τ₂.2 y y.2), abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    have hb : ∀ t ≥ (y : ℝ), |rf τ₁ t - rf τ₂ t| ≤
        C₃ * d / (a * ((y : ℝ) ^ 2 * √(y : ℝ))) * (a * t) := by
      intro t ht
      have h1 := hD.r_sub_le τ₁.2 τ₂.2 (hσf τ₁ τ₁.2).1 (hσf τ₂ τ₂.2).1 (y.2.trans ht)
      exact h1.trans (inv_three_halves_le ha (by positivity) hy0 ht)
    have h2 := hG.abs_back_le y.2 hb
    have h3 := (mul_le_mul_of_nonneg_left h2 (sq_nonneg (y : ℝ))).trans
      (hy2b y y.2 (C₃ * d) (by positivity))
    have h4 : C₃ * d / a ≤ 2⁻¹ * d := by
      rw [mul_div_right_comm]
      have : C₃ / a ≤ 2⁻¹ := by linarith [hD.hδ1]
      exact mul_le_mul_of_nonneg_right this hd0
    linarith
  -- the fixed point
  have : CompleteSpace S := hSc.completeSpace_coe
  have : Nonempty S := ⟨⟨0, by simp [hSdef, hδ.le]⟩⟩
  set Ts : S → S := fun τ => ⟨Tf τ, hTS τ⟩ with hTsdef
  have hcontr : ContractingWith 2⁻¹ Ts := by
    refine ⟨two_inv_lt_one, LipschitzWith.of_dist_le_mul fun τ₁ τ₂ => ?_⟩
    rw [Subtype.dist_eq]
    have := hlip τ₁ τ₂
    simpa using this
  set τs := ContractingWith.fixedPoint Ts hcontr with hτsdef
  have hfix : Ts τs = τs := ContractingWith.fixedPoint_isFixedPt hcontr
  have hfixval : ∀ y : Ici R, (y : ℝ) ^ 2 * back K₀ (rf τs) y = (τs : Ici R →ᵇ ℝ) y := by
    intro y
    have := congrArg (fun τ : S => (τ : Ici R →ᵇ ℝ) y) hfix
    simpa [hTsdef, hTf] using this
  set τ0 : Ici R →ᵇ ℝ := τs.1 with hτ0
  have hτsS : ‖τ0‖ ≤ δ := τs.2
  have hsig : ∀ x (hx : R ≤ x), sig2 τ0 x = back K₀ (rf τ0) x := by
    intro x hx
    rw [sig2_of_le _ hx, ← hfixval ⟨x, hx⟩]
    field_simp [(hR0.trans_le hx).ne']
  -- the solution
  set σ := σf τ0 with hσdef
  have hσ := (hσf τ0 hτsS).1
  have hT := hD.tempData hτsS
  set ρ := fun y => rhoR ν a μ (Etr W τ0) y + σ y with hρdef
  set f := Ff τ0 with hfdef
  set w := fun x => W x + omOf τ0 x with hwdef
  set w' := fun x => W' x + back K₀ (rf τ0) x with hw'def
  have hEw : ∀ x, Etr W τ0 x = exp (w x) := fun x => rfl
  have hf0 : ∀ x, 0 < f x := fun x => fuelOf_pos hA _ x
  refine ⟨f, fun x => -ρ x * f x, w, w', ?_, fuelOf_self _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hT.fuel_ode hσ.1 hσ.2.2 A hx
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [← hEw]; exact h2
    · have h := (hD.hW x).add (hasDerivAt_omOf hR0 τ0 x)
      refine h.congr_deriv ?_
      simp only [hw'def]
      rw [hsig x hx]
    · have h := (hD.hW' x).add (hG.hasDerivAt_back (hrc τ0 hτsS) (hint τ0 hτsS R le_rfl) x)
      refine h.congr_deriv ?_
      simp only [hw'def, hrf, hEw]
      ring
  · simp only [hwdef, omOf_self, add_zero]
  · -- the fuel class
    intro x hx
    have e : -(-ρ x * f x) / f x - rhoR ν a μ (fun y => exp (w y)) x = σ x := by
      have := (hf0 x).ne'
      have h1 : rhoR ν a μ (fun y => exp (w y)) x = rhoR ν a μ (Etr W τ0) x := rfl
      rw [h1]
      simp only [hρdef]
      field_simp
      ring
    rw [e]
    exact hσ.2.1 x hx
  · -- the temperature bound
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    have e : w' x - W' x = back K₀ (rf τ0) x := by simp only [hw'def]; ring
    rw [e]
    refine ⟨BackKernel.back_nonneg (K := K₀) fun t _ => hr0 τ0 t, ?_⟩
    have hp0 : 0 ≤ μ / a := div_nonneg hD.hμ.le ha.le
    have hp3 : μ / a ≤ 3 := by
      rw [div_le_iff₀ ha]; linarith [hD.hμa4]
    have hb := hG.abs_back_le hx (g := rf τ0)
      (G := L * exp 1 * CE * A / a * (x / R) ^ (μ / a) / x ^ 3) (fun t ht => by
        have htR : R ≤ t := hx.trans ht
        have ht0 : 0 < t := hx0.trans_le ht
        rw [abs_of_nonneg (hr0 τ0 t)]
        have hE := (hD.Etr_bounds hτsS htR).2
        have hF := hD.fuel_le_power hτsS hσ htR
        have h1 : rf τ0 t ≤ L * (exp 1 * CE / t ^ 2) * (A * (t / R) ^ (μ / a)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE hL.le) hF (fuelOf_pos hA _ _).le
            (by positivity)
        have hsplit : (t / R) ^ (μ / a) = (t / x) ^ (μ / a) * (x / R) ^ (μ / a) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp
        have htx : (t / x) ^ (μ / a) ≤ (t / x) ^ 3 := by
          have h2 : (t / x) ^ (μ / a) ≤ (t / x) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hx0]; linarith) hp3
          rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
        have hxR : 0 ≤ (x / R) ^ (μ / a) := Real.rpow_nonneg (by positivity) _
        have h3 : L * (exp 1 * CE / t ^ 2) * (A * ((t / x) ^ (μ / a) * (x / R) ^ (μ / a))) ≤
            L * (exp 1 * CE / t ^ 2) * (A * ((t / x) ^ 3 * (x / R) ^ (μ / a))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htx hxR) hA.le
        have e2 : L * (exp 1 * CE / t ^ 2) * (A * ((t / x) ^ 3 * (x / R) ^ (μ / a))) =
            L * exp 1 * CE * A / a * (x / R) ^ (μ / a) / x ^ 3 * (a * t) := by
          field_simp
        rw [hsplit] at h1
        linarith)
    exact (le_abs_self _).trans hb
  · intro x hx
    exact hD.Etr_bounds hτsS hx
  · intro x hx
    exact ⟨hf0 x, hD.fuel_le_power hτsS hσ hx⟩
  · intro x hx
    exact hD.fuel_le_decay hτsS hσ hx
  · intro x hx
    exact hD.fuel_le_far hτsS hσ hx
  · -- uniqueness in the class
    intro g g' v v' hsol hgR hvR hgpos hv'b hgclass
    have hv'c : ContinuousOn (fun y => v' y - W' y) (Ici R) := fun t ht =>
      ((hsol t ht).2.2.2.continuousAt.sub (hD.hW' t).continuousAt).continuousWithinAt
    set τv : Ici R →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici R => (y : ℝ) ^ 2 * (v' y - W' y))
      ((continuous_subtype_val.pow 2).mul hv'c.domRestrict) δ (fun y => by
        have hy0 : 0 < (y : ℝ) := hR0.trans_le y.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have := hv'b y y.2
        rw [le_div_iff₀ (by positivity)] at this
        linarith) with hτvdef
    have hτv : ∀ y : Ici R, τv y = (y : ℝ) ^ 2 * (v' y - W' y) := fun _ => rfl
    have hτvS : ‖τv‖ ≤ δ := by
      refine (BoundedContinuousFunction.norm_le hδ.le).mpr fun y => ?_
      have hy0 : 0 < (y : ℝ) := hR0.trans_le y.2
      rw [hτv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := hv'b y y.2
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have hsigv : ∀ x (hx : R ≤ x), sig2 τv x = v' x - W' x := by
      intro x hx
      rw [sig2_of_le _ hx, hτv]
      field_simp [(hR0.trans_le hx).ne']
    -- the temperature of `τv` is `v`
    have homv : ∀ x ≥ R, omOf τv x = v x - W x := by
      intro x hx
      have hq : ∀ t ∈ Icc R x, HasDerivAt (fun y => omOf τv y - (v y - W y)) 0 t := by
        intro t ht
        have h := (hasDerivAt_omOf hR0 τv t).sub ((hsol t ht.1).2.2.1.sub (hD.hW t))
        refine h.congr_deriv ?_
        rw [hsigv t ht.1]; ring
      have h0 := eq_of_hasDerivAt_zero hx hq
      simp only [omOf_self, hvR, sub_self] at h0
      linarith
    have hEv : ∀ x ≥ R, Etr W τv x = exp (v x) := by
      intro x hx
      unfold Etr
      rw [homv x hx]
      ring_nf
    have hTv := hD.tempData hτvS
    -- the fuel of `τv` is `g`
    have hgF : ∀ x ≥ R, g x = Ff τv x := by
      refine hTv.fuel_unique (hσf τv hτvS).1.1 (hσf τv hτvS).2 (f₁ := g) (f₁' := g')
        (fun x hx => (hsol x hx).1) (fun x hx => ?_) hgpos hgR (fun x hx => ?_)
      · have := (hsol x hx).2.1
        rw [hEv x hx]; exact this
      · rw [rhoR_congr (E₂ := fun y => exp (v y)) (hEv x hx)]
        exact hgclass x hx
    -- `v' - W'` is the backward integral of the reaction of `τv`
    have hbackv : ∀ x ≥ R, v' x - W' x = back K₀ (rf τv) x := by
      intro x hx
      refine hG.back_unique (hint τv hτvS x hx) (σ := fun y => v' y - W' y)
        (fun t ht => ?_) (B := δ / R ^ 2) (fun t ht => ?_)
      · have htR : R ≤ t := hx.trans ht
        have h := (hsol t htR).2.2.2.sub (hD.hW' t)
        refine h.congr_deriv ?_
        simp only [hrf]
        rw [hEv t htR, ← hgF t htR]
        ring
      · have htR : R ≤ t := hx.trans ht
        exact (hv'b t htR).trans (div_le_div_of_nonneg_left hδ.le (by positivity)
          (pow_le_pow_left₀ hR0.le htR 2))
    have hfixv : Ts ⟨τv, hτvS⟩ = ⟨τv, hτvS⟩ := by
      apply Subtype.ext
      ext y
      show Tf ⟨τv, hτvS⟩ y = τv y
      rw [hTf, hτv, hbackv y y.2]
    have heq : (⟨τv, hτvS⟩ : S) = τs := ContractingWith.fixedPoint_unique hcontr hfixv
    have heq' : τv = τ0 := congrArg Subtype.val heq
    intro x hx
    constructor
    · rw [hgF x hx, heq']
    · have := homv x hx
      rw [heq'] at this
      simp only [hwdef]
      linarith

end HotData

end ThermoBlowup
