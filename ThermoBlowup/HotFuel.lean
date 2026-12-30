/-
# The hot half-line, Step 2: the fuel equation for a prescribed temperature

This file formalizes Step 2 of the proof of Lemma `hotv3:construction`:

> Set `V = (E - μ)/ν`, `Q = a²x²/(4ν²) + V`, `k_r = 2√Q`, `ρ_r = -ax/(2ν) + √Q`. The bound on
> `μ` implies `Q ≥ E/ν`, `k_r ≥ c(ax + P/x)`. Direct differentiation gives `|ρ_r'|/k_r ≤ C/x`.
> On the Banach space with norm `sup x|σ(x)|`, set
> `(𝒮σ)(x) = ∫_x^∞ e^{-∫_x^t k_r}(ρ_r' - σ²)(t) dt`. The kernel inequality gives, on the ball of
> radius `M`, `‖𝒮σ‖ ≤ C + CM²/a` and `‖𝒮σ₁ - 𝒮σ₂‖ ≤ CM/a ‖σ₁ - σ₂‖`. The map is a strict
> contraction into the ball. Its fixed point solves `σ' = k_rσ + σ² - ρ_r'`. Thus
> `ρ = ρ_r + σ` solves `ρ' = ρ² + (ax/ν)ρ - V`, `f = A exp(-∫_R^x ρ) > 0`, and gives the
> required fuel equation.

The temperature enters only through `E = e^w` and `E' = Ew'` (`HotTempData`), with
`8νμ ≤ a²R²` and `|w'| ≤ C_w/x` on `[R, ∞)`. Explicitly, `|ρ_r'| ≤ (2 + C_w/4)k_r/x`; the map
`𝒮` is a `1/2`-contraction of the ball `sup x|σ| ≤ M` when `M ≥ 2(2 + C_w/4)` and
`8νM ≤ aR²` (`fuel_riccati`). The fixed point is unique among all solutions of the Riccati
equation with `|σ| ≤ M/x`, and the fuel `f` is unique among positive solutions with
`|-f'/f - ρ_r| ≤ M/x` (`fuel_unique`). Finally the power comparison of Lemma `htail:comparison`
gives `f(x) ≤ f(t)(x/t)^{μ/a}` (`fuel_power`).

The Banach space is `BCF([R, ∞))` via `τ(x) = xσ(x)`; the fixed point comes from Mathlib's
Banach fixed point theorem, and the backward integrals from `BackIntegral.lean`.
-/
import ThermoBlowup.BackIntegral
import ThermoBlowup.HotTail
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real Set Filter Topology MeasureTheory intervalIntegral BoundedContinuousFunction

namespace ThermoBlowup

/-! ### The large root of the Riccati equation -/

/-- `Q = a²x²/(4ν²) + (E - μ)/ν`. -/
noncomputable def Qf (ν a μ : ℝ) (E : ℝ → ℝ) (x : ℝ) : ℝ :=
  a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (E x - μ) / ν

/-- The large root `ρ_r = -ax/(2ν) + √Q` of `ρ² + (ax/ν)ρ - V = 0`. -/
noncomputable def rhoR (ν a μ : ℝ) (E : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(a * x) / (2 * ν) + √(Qf ν a μ E x)

/-- `k_r = 2√Q = 2ρ_r + ax/ν`. -/
noncomputable def kR (ν a μ : ℝ) (E : ℝ → ℝ) (x : ℝ) : ℝ := 2 * √(Qf ν a μ E x)

/-- The derivative `ρ_r'`. -/
noncomputable def rhoRd (ν a μ : ℝ) (E E' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(a / (2 * ν)) + (a ^ 2 * x / (2 * ν ^ 2) + E' x / ν) / (2 * √(Qf ν a μ E x))

/-- **A prescribed temperature on the hot half-line**: `E = e^w > 0` with `E' = Ew'`
continuous, `Q > 0`, `8νμ ≤ a²R²` and `|w'| ≤ C_w/x` on `[R, ∞)`. -/
structure HotTempData (ν a μ R Cw : ℝ) (E E' : ℝ → ℝ) : Prop where
  hν : 0 < ν
  ha : 0 < a
  hR : 0 < R
  hμ : 0 ≤ μ
  hμa : 8 * ν * μ ≤ a ^ 2 * R ^ 2
  hCw : 0 ≤ Cw
  hE : ∀ x, HasDerivAt E (E' x) x
  hE' : Continuous E'
  Epos : ∀ x, 0 < E x
  Qpos : ∀ x, 0 < Qf ν a μ E x
  hw : ∀ x ≥ R, |E' x| ≤ Cw * E x / x

namespace HotTempData

variable {ν a μ R Cw : ℝ} {E E' : ℝ → ℝ}

lemma continuous_E (hT : HotTempData ν a μ R Cw E E') : Continuous E :=
  continuous_iff_continuousAt.mpr fun x => (hT.hE x).continuousAt

lemma continuous_Q (hT : HotTempData ν a μ R Cw E E') : Continuous (Qf ν a μ E) := by
  unfold Qf
  have := hT.continuous_E
  fun_prop

lemma hasDerivAt_Q (hT : HotTempData ν a μ R Cw E E') (x : ℝ) :
    HasDerivAt (Qf ν a μ E) (a ^ 2 * x / (2 * ν ^ 2) + E' x / ν) x := by
  have hν := hT.hν.ne'
  have h1 := ((hasDerivAt_pow 2 x).const_mul (a ^ 2)).div_const (4 * ν ^ 2)
  have h2 := ((hT.hE x).sub_const μ).div_const ν
  refine (h1.add h2).congr_deriv ?_
  field_simp
  ring

lemma sqrtQ_pos (hT : HotTempData ν a μ R Cw E E') (x : ℝ) : 0 < √(Qf ν a μ E x) :=
  Real.sqrt_pos.mpr (hT.Qpos x)

lemma hasDerivAt_rhoR (hT : HotTempData ν a μ R Cw E E') (x : ℝ) :
    HasDerivAt (rhoR ν a μ E) (rhoRd ν a μ E E' x) x := by
  have h1 : HasDerivAt (fun x => -(a * x) / (2 * ν)) (-(a / (2 * ν))) x := by
    have := ((hasDerivAt_id' x).const_mul a).fun_neg.div_const (2 * ν)
    refine this.congr_deriv ?_
    ring
  exact h1.add ((hT.hasDerivAt_Q x).sqrt (hT.Qpos x).ne')

lemma continuous_rhoR (hT : HotTempData ν a μ R Cw E E') : Continuous (rhoR ν a μ E) :=
  continuous_iff_continuousAt.mpr fun x => (hT.hasDerivAt_rhoR x).continuousAt

lemma continuous_rhoRd (hT : HotTempData ν a μ R Cw E E') : Continuous (rhoRd ν a μ E E') := by
  unfold rhoRd
  have hQ := hT.continuous_Q
  have hE' := hT.hE'
  apply continuous_const.add
  exact Continuous.div (f := fun x => a ^ 2 * x / (2 * ν ^ 2) + E' x / ν)
    (g := fun x => 2 * √(Qf ν a μ E x)) (by fun_prop) (by fun_prop)
    fun x => mul_ne_zero two_ne_zero (hT.sqrtQ_pos x).ne'

lemma continuous_kR (hT : HotTempData ν a μ R Cw E E') : Continuous (kR ν a μ E) := by
  unfold kR
  have := hT.continuous_Q
  fun_prop

/-- `ρ_r` is a root: `ρ_r² + (ax/ν)ρ_r - V = 0`. -/
lemma riccati_root (hT : HotTempData ν a μ R Cw E E') (x : ℝ) :
    rhoR ν a μ E x ^ 2 + a * x / ν * rhoR ν a μ E x - (E x - μ) / ν = 0 := by
  have hs := Real.sq_sqrt (hT.Qpos x).le
  unfold rhoR
  unfold Qf at hs ⊢
  linear_combination hs

lemma kR_eq (x : ℝ) : kR ν a μ E x = 2 * rhoR ν a μ E x + a * x / ν := by
  unfold kR rhoR
  ring

/-- `Q ≥ a²x²/(8ν²) + E/ν` on `[R, ∞)`. -/
lemma Q_ge (hT : HotTempData ν a μ R Cw E E') {x : ℝ} (hx : R ≤ x) :
    a ^ 2 * x ^ 2 / (8 * ν ^ 2) + E x / ν ≤ Qf ν a μ E x := by
  unfold Qf
  have hν := hT.hν
  have h1 : 8 * ν * μ ≤ a ^ 2 * x ^ 2 := by
    have : a ^ 2 * R ^ 2 ≤ a ^ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.hR.le hx 2) (sq_nonneg a)
    linarith [hT.hμa]
  have h2 : μ / ν ≤ a ^ 2 * x ^ 2 / (8 * ν ^ 2) := by
    rw [div_le_div_iff₀ hν (by positivity)]
    calc μ * (8 * ν ^ 2) = ν * (8 * ν * μ) := by ring
      _ ≤ ν * (a ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_left h1 hν.le
      _ = a ^ 2 * x ^ 2 * ν := by ring
  have e : a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (E x - μ) / ν =
      2 * (a ^ 2 * x ^ 2 / (8 * ν ^ 2)) + E x / ν - μ / ν := by ring
  rw [e]
  linarith

lemma sqrtQ_ge_lin (hT : HotTempData ν a μ R Cw E E') {x : ℝ} (hx : R ≤ x) :
    a * x / (4 * ν) ≤ √(Qf ν a μ E x) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h := hT.Q_ge hx
  have hE : 0 ≤ E x / ν := div_nonneg (hT.Epos x).le hT.hν.le
  have h2 : (a * x / (4 * ν)) ^ 2 ≤ a ^ 2 * x ^ 2 / (8 * ν ^ 2) := by
    rw [div_pow, div_le_div_iff₀ (by have := hT.hν; positivity) (by have := hT.hν; positivity)]
    have : 0 ≤ (a * x) ^ 2 * ν ^ 2 := by positivity
    nlinarith
  have e : (a * x) ^ 2 = a ^ 2 * x ^ 2 := by ring
  linarith

lemma kR_ge_lin (hT : HotTempData ν a μ R Cw E E') {x : ℝ} (hx : R ≤ x) :
    a * x / (2 * ν) ≤ kR ν a μ E x := by
  unfold kR
  have := hT.sqrtQ_ge_lin hx
  have e : a * x / (2 * ν) = 2 * (a * x / (4 * ν)) := by ring
  linarith

lemma sq_sqrtQ_ge_E (hT : HotTempData ν a μ R Cw E E') {x : ℝ} (hx : R ≤ x) :
    E x / ν ≤ √(Qf ν a μ E x) ^ 2 := by
  rw [Real.sq_sqrt (hT.Qpos x).le]
  have := hT.Q_ge hx
  have : 0 ≤ a ^ 2 * x ^ 2 / (8 * ν ^ 2) := by positivity
  linarith

lemma abs_rhoR_le (hT : HotTempData ν a μ R Cw E E') {x : ℝ} (hx : R ≤ x) :
    |rhoR ν a μ E x| ≤ 2 * √(Qf ν a μ E x) := by
  unfold rhoR
  have hs := Real.sqrt_nonneg (Qf ν a μ E x)
  have hl := hT.sqrtQ_ge_lin hx
  have hx0 : 0 ≤ x := hT.hR.le.trans hx
  have hax : 0 ≤ a * x / (4 * ν) := by have := hT.hν; have := hT.ha; positivity
  have e : -(a * x) / (2 * ν) = -(2 * (a * x / (4 * ν))) := by ring
  rw [e, abs_le]
  constructor <;> linarith

/-- `ρ_r' = (-aρ_r + E')/(2ν√Q)`. -/
lemma rhoRd_eq (hT : HotTempData ν a μ R Cw E E') (x : ℝ) :
    rhoRd ν a μ E E' x = (-(a * rhoR ν a μ E x) + E' x) / (2 * ν * √(Qf ν a μ E x)) := by
  unfold rhoRd rhoR
  have hs := (hT.sqrtQ_pos x).ne'
  have hν := hT.hν.ne'
  field_simp
  ring

/-- **`|ρ_r'| ≤ (2 + C_w/4)k_r/x`** on `[R, ∞)`. -/
lemma abs_rhoRd_le (hT : HotTempData ν a μ R Cw E E') {x : ℝ} (hx : R ≤ x) :
    |rhoRd ν a μ E E' x| ≤ (2 + Cw / 4) * kR ν a μ E x / x := by
  rw [hT.rhoRd_eq x]
  have hs := hT.sqrtQ_pos x
  have hν := hT.hν
  have ha := hT.ha
  have hx0 : 0 < x := hT.hR.trans_le hx
  have hsl := hT.sqrtQ_ge_lin hx
  have hsE := hT.sq_sqrtQ_ge_E hx
  have hρ := hT.abs_rhoR_le hx
  have hw := hT.hw x hx
  have hE := hT.Epos x
  set s := √(Qf ν a μ E x) with hsdef
  have hkR : kR ν a μ E x = 2 * s := rfl
  rw [hkR, abs_div, abs_of_pos (by positivity : 0 < 2 * ν * s),
    div_le_div_iff₀ (by positivity) hx0]
  have h1 : |-(a * rhoR ν a μ E x) + E' x| ≤ a * (2 * s) + Cw * E x / x := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hw)
    rw [abs_neg, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hρ ha.le
  -- `ax ≤ 4νs` and `E ≤ νs²`
  have h2 : a * x ≤ 4 * ν * s := by
    rw [div_le_iff₀ (by positivity)] at hsl
    linarith
  have h3 : E x ≤ ν * s ^ 2 := by
    rw [div_le_iff₀ hν] at hsE
    linarith
  have h4 : |-(a * rhoR ν a μ E x) + E' x| * x ≤ 2 * s * (a * x) + Cw * E x := by
    have := mul_le_mul_of_nonneg_right h1 hx0.le
    have e : (a * (2 * s) + Cw * E x / x) * x = 2 * s * (a * x) + Cw * E x := by
      field_simp
    linarith
  have h5 : 2 * s * (a * x) ≤ 2 * s * (4 * ν * s) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : Cw * E x ≤ Cw * (ν * s ^ 2) := mul_le_mul_of_nonneg_left h3 hT.hCw
  have e : (2 + Cw / 4) * (2 * s) * (2 * ν * s) = 2 * s * (4 * ν * s) + Cw * (ν * s ^ 2) := by
    ring
  linarith

/-- `c/x² ≤ (2νc/(aR²)) k_r/x` on `[R, ∞)`, for `c ≥ 0`. -/
lemma div_sq_le_kR (hT : HotTempData ν a μ R Cw E E') {x c : ℝ} (hx : R ≤ x) (hc : 0 ≤ c) :
    c / x ^ 2 ≤ 2 * ν * c / (a * R ^ 2) * kR ν a μ E x / x := by
  have hk := hT.kR_ge_lin hx
  have hν := hT.hν
  have ha := hT.ha
  have hR := hT.hR
  have hx0 : 0 < x := hR.trans_le hx
  have h1 : 2 * ν * c / (a * R ^ 2) * (a * x / (2 * ν)) / x = c / R ^ 2 := by
    field_simp
  have h2 : 2 * ν * c / (a * R ^ 2) * (a * x / (2 * ν)) / x ≤
      2 * ν * c / (a * R ^ 2) * kR ν a μ E x / x := by
    apply div_le_div_of_nonneg_right _ hx0.le
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have h3 : c / x ^ 2 ≤ c / R ^ 2 :=
    div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_left₀ hR.le hx 2)
  linarith

/-- The exponent `K = ∫_R^x k_r` is a backward kernel. -/
lemma backKernel (hT : HotTempData ν a μ R Cw E E') :
    BackKernel R (fun x => ∫ t in R..x, kR ν a μ E t) (kR ν a μ E) := by
  have hν := hT.hν
  have ha := hT.ha
  have hR := hT.hR
  refine backKernel_of_integral hT.continuous_kR (c := a * R / (2 * ν)) (by positivity)
    fun x hx => ?_
  refine le_trans ?_ (hT.kR_ge_lin hx)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx ha.le) (by positivity)

end HotTempData

/-! ### The Riccati fixed point -/

/-- The trial function `σ(x) = τ(max(R, x))/max(R, x)` of `τ ∈ BCF([R, ∞))`. -/
noncomputable def sigOf {R : ℝ} (τ : Ici R →ᵇ ℝ) (x : ℝ) : ℝ :=
  τ ⟨max R x, le_max_left R x⟩ / max R x

lemma sigOf_of_le {R : ℝ} (τ : Ici R →ᵇ ℝ) {x : ℝ} (hx : R ≤ x) :
    sigOf τ x = τ ⟨x, hx⟩ / x := by
  unfold sigOf
  have : (⟨max R x, le_max_left R x⟩ : Ici R) = ⟨x, hx⟩ := Subtype.ext (max_eq_right hx)
  rw [this, max_eq_right hx]

lemma continuous_sigOf {R : ℝ} (hR : 0 < R) (τ : Ici R →ᵇ ℝ) : Continuous (sigOf τ) := by
  unfold sigOf
  have h1 : Continuous fun x : ℝ => (⟨max R x, le_max_left R x⟩ : Ici R) :=
    (continuous_const.max continuous_id).subtype_mk _
  exact (τ.continuous.comp h1).div (continuous_const.max continuous_id)
    fun x => (hR.trans_le (le_max_left R x)).ne'

lemma abs_sigOf_le {R : ℝ} (hR : 0 < R) (τ : Ici R →ᵇ ℝ) {x : ℝ} (hx : R ≤ x) :
    |sigOf τ x| ≤ ‖τ‖ / x := by
  rw [sigOf_of_le τ hx, abs_div, abs_of_pos (hR.trans_le hx)]
  exact div_le_div_of_nonneg_right (τ.norm_coe_le_norm _) (hR.trans_le hx).le

lemma abs_sigOf_sub_le {R : ℝ} (hR : 0 < R) (τ₁ τ₂ : Ici R →ᵇ ℝ) {x : ℝ} (hx : R ≤ x) :
    |sigOf τ₁ x - sigOf τ₂ x| ≤ dist τ₁ τ₂ / x := by
  rw [sigOf_of_le τ₁ hx, sigOf_of_le τ₂ hx, ← sub_div, abs_div, abs_of_pos (hR.trans_le hx),
    ← Real.dist_eq]
  exact div_le_div_of_nonneg_right
    (BoundedContinuousFunction.dist_coe_le_dist (f := τ₁) (g := τ₂) _) (hR.trans_le hx).le

namespace HotTempData

variable {ν a μ R Cw : ℝ} {E E' : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The fuel Riccati fixed point** (Step 2 of `hotv3:construction`): if
`M ≥ 2(2 + C_w/4)` and `8νM ≤ aR²`, there is a continuous `σ` with `|σ| ≤ M/x` on `[R, ∞)`
solving `σ' = k_rσ + σ² - ρ_r'` there, and it is the only such solution. -/
theorem fuel_riccati (hT : HotTempData ν a μ R Cw E E') {M : ℝ} (hM : 2 * (2 + Cw / 4) ≤ M)
    (haM : 8 * ν * M ≤ a * R ^ 2) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ x ≥ R, |σ x| ≤ M / x) ∧
      (∀ x ≥ R, HasDerivAt σ (kR ν a μ E x * σ x + σ x ^ 2 - rhoRd ν a μ E E' x) x) ∧
      ∀ σ₁ : ℝ → ℝ,
        (∀ x ≥ R, HasDerivAt σ₁ (kR ν a μ E x * σ₁ x + σ₁ x ^ 2 - rhoRd ν a μ E E' x) x) →
        (∀ x ≥ R, |σ₁ x| ≤ M / x) → ∀ x ≥ R, σ₁ x = σ x := by
  have hν := hT.hν
  have ha := hT.ha
  have hR := hT.hR
  set C₁ := 2 + Cw / 4 with hC₁
  have hC₁0 : 2 ≤ C₁ := by have := hT.hCw; linarith
  have hM0 : 0 < M := by linarith
  set K := fun x => ∫ t in R..x, kR ν a μ E t with hKdef
  have hB : BackKernel R K (kR ν a μ E) := hT.backKernel
  -- the right-hand sides
  set gg : (Ici R →ᵇ ℝ) → ℝ → ℝ := fun τ t => rhoRd ν a μ E E' t - sigOf τ t ^ 2 with hggdef
  have hgg_c : ∀ τ, Continuous (gg τ) := fun τ =>
    hT.continuous_rhoRd.sub ((continuous_sigOf hR τ).pow 2)
  have hgg_b : ∀ τ : Ici R →ᵇ ℝ, ∀ x ≥ R, ∀ t ≥ x,
      |gg τ t| ≤ (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) / x * kR ν a μ E t := by
    intro τ x hx t ht
    have htR : R ≤ t := hx.trans ht
    have ht0 : 0 < t := hR.trans_le htR
    have hx0 : 0 < x := hR.trans_le hx
    have hk : 0 ≤ kR ν a μ E t := hB.nonneg t htR
    have h1 := hT.abs_rhoRd_le htR
    have h2 : sigOf τ t ^ 2 ≤ ‖τ‖ ^ 2 / t ^ 2 := by
      have := abs_sigOf_le hR τ htR
      rw [← div_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h3 := hT.div_sq_le_kR htR (sq_nonneg ‖τ‖)
    have h4 : |gg τ t| ≤ (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) * kR ν a μ E t / t := by
      calc |gg τ t| ≤ |rhoRd ν a μ E E' t| + sigOf τ t ^ 2 := by
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg (sq_nonneg (sigOf τ t))]
        _ ≤ C₁ * kR ν a μ E t / t + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2) * kR ν a μ E t / t := by
            linarith
        _ = (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) * kR ν a μ E t / t := by ring
    have hG : 0 ≤ (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) * kR ν a μ E t := by positivity
    calc |gg τ t| ≤ (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) * kR ν a μ E t / t := h4
      _ ≤ (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) * kR ν a μ E t / x :=
          div_le_div_of_nonneg_left hG hx0 ht
      _ = (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) / x * kR ν a μ E t := by ring
  have hint : ∀ τ : Ici R →ᵇ ℝ, ∀ x ≥ R, IntegrableOn (fun t => exp (-K t) * gg τ t) (Ioi x) :=
    fun τ x hx => hB.integrableOn_back (hgg_c τ).continuousOn
      (fun t ht => hgg_b τ R le_rfl t ht) hx
  have hback_b : ∀ τ : Ici R →ᵇ ℝ, ∀ x ≥ R,
      |back K (gg τ) x| ≤ (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) / x :=
    fun τ x hx => hB.abs_back_le hx (hgg_b τ x hx)
  have hbc : ∀ τ, Continuous (back K (gg τ)) := fun τ =>
    hB.continuous_back (hgg_c τ) (hint τ R le_rfl)
  -- the map `τ ↦ x · 𝒮σ_τ`
  set Sf : (Ici R →ᵇ ℝ) → (Ici R →ᵇ ℝ) := fun τ =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y : Ici R => (y : ℝ) * back K (gg τ) y)
      (continuous_subtype_val.mul ((hbc τ).comp continuous_subtype_val))
      (C₁ + 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2)) (fun y => by
        have hy0 : 0 < (y : ℝ) := hR.trans_le y.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy0]
        have := hback_b τ y y.2
        rw [le_div_iff₀ hy0] at this
        linarith) with hSfdef
  have hSf : ∀ τ (y : Ici R), Sf τ y = (y : ℝ) * back K (gg τ) y := fun _ _ => rfl
  -- the ball
  set S : Set (Ici R →ᵇ ℝ) := {τ | ‖τ‖ ≤ M} with hSdef
  have hSc : IsClosed S := isClosed_le continuous_norm continuous_const
  have hsmall : 2 * ν * M ^ 2 / (a * R ^ 2) ≤ M / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hSmap : ∀ τ ∈ S, Sf τ ∈ S := by
    intro τ hτ
    show ‖Sf τ‖ ≤ M
    have hτ' : ‖τ‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
    have h1 : 2 * ν * ‖τ‖ ^ 2 / (a * R ^ 2) ≤ 2 * ν * M ^ 2 / (a * R ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hτ' (by positivity)
    refine (BoundedContinuousFunction.norm_le hM0.le).mpr fun y => ?_
    have hy0 : 0 < (y : ℝ) := hR.trans_le y.2
    rw [hSf, Real.norm_eq_abs, abs_mul, abs_of_pos hy0]
    have := hback_b τ y y.2
    rw [le_div_iff₀ hy0] at this
    linarith
  -- the contraction
  have hlip : ∀ τ₁ ∈ S, ∀ τ₂ ∈ S, dist (Sf τ₁) (Sf τ₂) ≤ 2⁻¹ * dist τ₁ τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂
    set d := dist τ₁ τ₂ with hd
    have hd0 : 0 ≤ d := dist_nonneg
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun y => ?_
    have hy0 : 0 < (y : ℝ) := hR.trans_le y.2
    rw [hSf, hSf, Real.dist_eq, ← mul_sub,
      BackKernel.back_sub (hint τ₁ y y.2) (hint τ₂ y y.2), abs_mul, abs_of_pos hy0]
    have hb : ∀ t ≥ (y : ℝ), |gg τ₁ t - gg τ₂ t| ≤ 4 * ν * M * d / (a * R ^ 2) / y *
        kR ν a μ E t := by
      intro t ht
      have htR : R ≤ t := y.2.trans ht
      have ht0 : 0 < t := hR.trans_le htR
      have e : gg τ₁ t - gg τ₂ t = (sigOf τ₂ t - sigOf τ₁ t) * (sigOf τ₂ t + sigOf τ₁ t) := by
        simp only [hggdef]; ring
      have h1 : |sigOf τ₂ t - sigOf τ₁ t| ≤ d / t := by
        rw [abs_sub_comm]; exact abs_sigOf_sub_le hR τ₁ τ₂ htR
      have h2 : |sigOf τ₂ t + sigOf τ₁ t| ≤ 2 * M / t := by
        refine (abs_add_le _ _).trans ?_
        have a1 := (abs_sigOf_le hR τ₂ htR).trans (div_le_div_of_nonneg_right hτ₂ ht0.le)
        have a2 := (abs_sigOf_le hR τ₁ htR).trans (div_le_div_of_nonneg_right hτ₁ ht0.le)
        have e2 : 2 * M / t = M / t + M / t := by ring
        linarith
      have h3 : |gg τ₁ t - gg τ₂ t| ≤ 2 * M * d / t ^ 2 := by
        rw [e, abs_mul]
        calc |sigOf τ₂ t - sigOf τ₁ t| * |sigOf τ₂ t + sigOf τ₁ t| ≤ d / t * (2 * M / t) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = 2 * M * d / t ^ 2 := by ring
      have h4 := hT.div_sq_le_kR htR (by positivity : 0 ≤ 2 * M * d)
      have hk : 0 ≤ kR ν a μ E t := hB.nonneg t htR
      have h5 : 2 * ν * (2 * M * d) / (a * R ^ 2) * kR ν a μ E t / t ≤
          2 * ν * (2 * M * d) / (a * R ^ 2) * kR ν a μ E t / y :=
        div_le_div_of_nonneg_left (by positivity) hy0 ht
      have e3 : 2 * ν * (2 * M * d) / (a * R ^ 2) * kR ν a μ E t / y =
          4 * ν * M * d / (a * R ^ 2) / y * kR ν a μ E t := by ring
      linarith
    have := hB.abs_back_le y.2 hb
    rw [le_div_iff₀ hy0] at this
    have h6 : 4 * ν * M * d / (a * R ^ 2) ≤ 2⁻¹ * d := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right haM hd0
      nlinarith
    calc (y : ℝ) * |back K (fun t => gg τ₁ t - gg τ₂ t) y| =
        |back K (fun t => gg τ₁ t - gg τ₂ t) y| * y := by ring
      _ ≤ 4 * ν * M * d / (a * R ^ 2) := this
      _ ≤ 2⁻¹ * d := h6
  -- the fixed point
  have : CompleteSpace S := hSc.completeSpace_coe
  have : Nonempty S := ⟨⟨0, by simp [hSdef, hM0.le]⟩⟩
  set Ts : S → S := fun τ => ⟨Sf τ, hSmap τ τ.2⟩ with hTsdef
  have hcontr : ContractingWith 2⁻¹ Ts := by
    refine ⟨two_inv_lt_one, LipschitzWith.of_dist_le_mul fun τ₁ τ₂ => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    have := hlip τ₁ τ₁.2 τ₂ τ₂.2
    simpa using this
  set τs := ContractingWith.fixedPoint Ts hcontr with hτsdef
  have hfix : Ts τs = τs := ContractingWith.fixedPoint_isFixedPt hcontr
  have hfixval : ∀ y : Ici R, (y : ℝ) * back K (gg τs) y = (τs : Ici R →ᵇ ℝ) y := by
    intro y
    have := congrArg (fun τ : S => (τ : Ici R →ᵇ ℝ) y) hfix
    simpa [hTsdef, hSf] using this
  have hτsS : ‖(τs : Ici R →ᵇ ℝ)‖ ≤ M := τs.2
  -- the solution
  refine ⟨back K (gg τs), hbc τs, ?_, ?_, ?_⟩
  · -- the agreement `σ = σ_τ` on `[R, ∞)` and the bound
    have hagree : ∀ x (hx : R ≤ x), back K (gg τs) x = sigOf (τs : Ici R →ᵇ ℝ) x := by
      intro x hx
      rw [sigOf_of_le _ hx, ← hfixval ⟨x, hx⟩]
      field_simp [(hR.trans_le hx).ne']
    intro x hx
    rw [hagree x hx]
    exact (abs_sigOf_le hR _ hx).trans (div_le_div_of_nonneg_right hτsS (hR.trans_le hx).le)
  · intro x hx
    have h := hB.hasDerivAt_back (hgg_c τs) (hint τs R le_rfl) x
    have hagree : back K (gg τs) x = sigOf (τs : Ici R →ᵇ ℝ) x := by
      rw [sigOf_of_le _ hx, ← hfixval ⟨x, hx⟩]
      field_simp [(hR.trans_le hx).ne']
    refine h.congr_deriv ?_
    simp only [hggdef]
    rw [← hagree]
    ring
  · -- uniqueness
    intro σ₁ hσ₁ hσ₁b x hx
    have hσ₁c : ContinuousOn σ₁ (Ici R) := fun t ht => (hσ₁ t ht).continuousAt.continuousWithinAt
    have hcont : Continuous fun y : Ici R => (y : ℝ) * σ₁ y :=
      continuous_subtype_val.mul (hσ₁c.domRestrict)
    set τ₁ : Ici R →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici R => (y : ℝ) * σ₁ y) hcont M (fun y => by
        have hy0 : 0 < (y : ℝ) := hR.trans_le y.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy0]
        have := hσ₁b y y.2
        rw [le_div_iff₀ hy0] at this
        linarith) with hτ₁def
    have hτ₁ : ∀ y : Ici R, τ₁ y = (y : ℝ) * σ₁ y := fun _ => rfl
    have hτ₁S : τ₁ ∈ S := by
      show ‖τ₁‖ ≤ M
      refine (BoundedContinuousFunction.norm_le hM0.le).mpr fun y => ?_
      have hy0 : 0 < (y : ℝ) := hR.trans_le y.2
      rw [hτ₁, Real.norm_eq_abs, abs_mul, abs_of_pos hy0]
      have := hσ₁b y y.2
      rw [le_div_iff₀ hy0] at this
      linarith
    have hsig₁ : ∀ t (ht : R ≤ t), sigOf τ₁ t = σ₁ t := by
      intro t ht
      rw [sigOf_of_le _ ht, hτ₁]
      field_simp [(hR.trans_le ht).ne']
    have hfix₁ : Sf τ₁ = τ₁ := by
      ext y
      rw [hSf, hτ₁]
      congr 1
      symm
      refine hB.back_unique (hint τ₁ y y.2) (fun t ht => ?_) (B := M / R) (fun t ht => ?_)
      · have htR : R ≤ t := y.2.trans ht
        refine (hσ₁ t htR).congr_deriv ?_
        simp only [hggdef]
        rw [hsig₁ t htR]
        ring
      · have htR : R ≤ t := y.2.trans ht
        exact (hσ₁b t htR).trans (div_le_div_of_nonneg_left hM0.le hR htR)
    have hfixS : Ts ⟨τ₁, hτ₁S⟩ = ⟨τ₁, hτ₁S⟩ := Subtype.ext hfix₁
    have heq : (⟨τ₁, hτ₁S⟩ : S) = τs := ContractingWith.fixedPoint_unique hcontr hfixS
    have heq' : τ₁ = (τs : Ici R →ᵇ ℝ) := congrArg Subtype.val heq
    rw [← hsig₁ x hx, heq', sigOf_of_le _ hx, ← hfixval ⟨x, hx⟩]
    field_simp [(hR.trans_le hx).ne']

end HotTempData

/-! ### The fuel -/

/-- The fuel `f = A exp(-∫_R^x ρ)`. -/
noncomputable def fuelOf (A R : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ := A * exp (-∫ t in R..x, ρ t)

lemma hasDerivAt_fuelOf {A R : ℝ} {ρ : ℝ → ℝ} (hρ : Continuous ρ) (x : ℝ) :
    HasDerivAt (fuelOf A R ρ) (-ρ x * fuelOf A R ρ x) x := by
  unfold fuelOf
  have h := (((hρ.integral_hasStrictDerivAt R x).hasDerivAt.fun_neg).exp).const_mul A
  refine h.congr_deriv ?_
  ring

lemma fuelOf_pos {A R : ℝ} (hA : 0 < A) (ρ : ℝ → ℝ) (x : ℝ) : 0 < fuelOf A R ρ x :=
  mul_pos hA (exp_pos _)

lemma fuelOf_self {A R : ℝ} (ρ : ℝ → ℝ) : fuelOf A R ρ R = A := by
  simp [fuelOf]

/-- The Riccati equation for `ρ = -f'/f` of a fuel solution. -/
lemma hasDerivAt_logDeriv {ν a μ : ℝ} (hν : 0 < ν) {E f f' : ℝ → ℝ} {x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hf' : HasDerivAt f' ((a * x * f' x - (μ - E x) * f x) / ν) x)
    (hfx : f x ≠ 0) :
    HasDerivAt (fun y => -f' y / f y)
      ((-f' x / f x) ^ 2 + a * x / ν * (-f' x / f x) - (E x - μ) / ν) x := by
  have h := hf'.fun_neg.div hf hfx
  refine h.congr_deriv ?_
  have := hν.ne'
  field_simp
  ring

namespace HotTempData

variable {ν a μ R Cw : ℝ} {E E' : ℝ → ℝ}

/-- `ρ_r ≥ -2μ/(ax)` on `[R, ∞)` (rationalizing `ρ_r`). -/
lemma rhoR_ge (hT : HotTempData ν a μ R Cw E E') {x : ℝ} (hx : R ≤ x) :
    -(2 * μ / (a * x)) ≤ rhoR ν a μ E x := by
  have hν := hT.hν
  have ha := hT.ha
  have hx0 : 0 < x := hT.hR.trans_le hx
  have hs := Real.sqrt_nonneg (Qf ν a μ E x)
  have hsq := Real.sq_sqrt (hT.Qpos x).le
  have hh : 0 < a * x / (2 * ν) := by positivity
  have hprod : rhoR ν a μ E x * (√(Qf ν a μ E x) + a * x / (2 * ν)) = (E x - μ) / ν := by
    unfold rhoR
    unfold Qf at hsq ⊢
    linear_combination hsq
  by_cases hr : 0 ≤ rhoR ν a μ E x
  · have : 0 ≤ 2 * μ / (a * x) := by have := hT.hμ; positivity
    linarith
  · push Not at hr
    have h1 : rhoR ν a μ E x * √(Qf ν a μ E x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr.le hs
    have h2 : -(μ / ν) ≤ (E x - μ) / ν := by
      have h3 : 0 < E x / ν := div_pos (hT.Epos x) hν
      have e : (E x - μ) / ν = E x / ν - μ / ν := by ring
      linarith
    have h3 : -(μ / ν) ≤ rhoR ν a μ E x * (a * x / (2 * ν)) := by nlinarith
    refine le_of_mul_le_mul_right ?_ hh
    have e : -(2 * μ / (a * x)) * (a * x / (2 * ν)) = -(μ / ν) := by
      field_simp
    linarith

/-- The rationalized form `ρ_r(√Q + ax/(2ν)) = V`. -/
lemma rhoR_mul (hT : HotTempData ν a μ R Cw E E') (x : ℝ) :
    rhoR ν a μ E x * (√(Qf ν a μ E x) + a * x / (2 * ν)) = (E x - μ) / ν := by
  have hsq := Real.sq_sqrt (hT.Qpos x).le
  unfold rhoR
  unfold Qf at hsq ⊢
  linear_combination hsq

/-- `|ρ_r| ≤ 2ν|V|/(ax)` on `[R, ∞)`. -/
lemma abs_rhoR_le_V (hT : HotTempData ν a μ R Cw E E') {x : ℝ} (hx : R ≤ x) :
    |rhoR ν a μ E x| ≤ |(E x - μ) / ν| / (a * x / (2 * ν)) := by
  have hν := hT.hν
  have ha := hT.ha
  have hx0 : 0 < x := hT.hR.trans_le hx
  have hh : 0 < a * x / (2 * ν) := by positivity
  have hs := Real.sqrt_nonneg (Qf ν a μ E x)
  rw [le_div_iff₀ hh, ← hT.rhoR_mul x, abs_mul,
    abs_of_pos (by positivity : 0 < √(Qf ν a μ E x) + a * x / (2 * ν))]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- The Riccati equation `ρ' = ρ² + (ax/ν)ρ - V` for `ρ = ρ_r + σ`. -/
lemma hasDerivAt_rho (hT : HotTempData ν a μ R Cw E E') {σ : ℝ → ℝ} {x : ℝ}
    (hσ : HasDerivAt σ (kR ν a μ E x * σ x + σ x ^ 2 - rhoRd ν a μ E E' x) x) :
    HasDerivAt (fun y => rhoR ν a μ E y + σ y)
      ((rhoR ν a μ E x + σ x) ^ 2 + a * x / ν * (rhoR ν a μ E x + σ x) - (E x - μ) / ν) x := by
  have h := (hT.hasDerivAt_rhoR x).add hσ
  refine h.congr_deriv ?_
  have hr := hT.riccati_root x
  have hk := kR_eq (ν := ν) (a := a) (μ := μ) (E := E) x
  linear_combination -hr + σ x * hk

/-- **The fuel equation** for `ρ = ρ_r + σ`: `f = A exp(-∫_R^x ρ)` satisfies `f' = -ρf` and
`νf'' = axf' - (μ - E)f` on `[R, ∞)`. -/
theorem fuel_ode (hT : HotTempData ν a μ R Cw E E') {σ : ℝ → ℝ} (hσc : Continuous σ)
    (hσ : ∀ x ≥ R, HasDerivAt σ (kR ν a μ E x * σ x + σ x ^ 2 - rhoRd ν a μ E E' x) x)
    (A : ℝ) {x : ℝ} (hx : R ≤ x) :
    HasDerivAt (fuelOf A R fun y => rhoR ν a μ E y + σ y)
        (-(rhoR ν a μ E x + σ x) * fuelOf A R (fun y => rhoR ν a μ E y + σ y) x) x ∧
      HasDerivAt (fun y => -(rhoR ν a μ E y + σ y) * fuelOf A R (fun y => rhoR ν a μ E y + σ y) y)
        ((a * x * (-(rhoR ν a μ E x + σ x) * fuelOf A R (fun y => rhoR ν a μ E y + σ y) x) -
          (μ - E x) * fuelOf A R (fun y => rhoR ν a μ E y + σ y) x) / ν) x := by
  set ρ := fun y => rhoR ν a μ E y + σ y with hρdef
  have hρc : Continuous ρ := hT.continuous_rhoR.add hσc
  have hf := hasDerivAt_fuelOf (A := A) (R := R) hρc x
  refine ⟨hf, ?_⟩
  have hρd : HasDerivAt ρ (rhoRd ν a μ E E' x +
      (kR ν a μ E x * σ x + σ x ^ 2 - rhoRd ν a μ E E' x)) x :=
    (hT.hasDerivAt_rhoR x).add (hσ x hx)
  have h := hρd.fun_neg.fun_mul hf
  refine h.congr_deriv ?_
  have hr := hT.riccati_root x
  have hk := kR_eq (ν := ν) (a := a) (μ := μ) (E := E) x
  simp only [hρdef]
  linear_combination fuelOf A R ρ x * hr - σ x * fuelOf A R ρ x * hk

/-- **Uniqueness of the fuel in the class** `|-f'/f - ρ_r| ≤ M/x`: given the Riccati fixed point
`σ` (with its uniqueness clause), every positive solution `f₁` of the fuel equation on `[R, ∞)`
with `f₁(R) = A` in the class equals `A exp(-∫_R^x (ρ_r + σ))`. -/
theorem fuel_unique (hT : HotTempData ν a μ R Cw E E') {σ : ℝ → ℝ} (hσc : Continuous σ)
    {M : ℝ}
    (huniq : ∀ σ₁ : ℝ → ℝ,
      (∀ x ≥ R, HasDerivAt σ₁ (kR ν a μ E x * σ₁ x + σ₁ x ^ 2 - rhoRd ν a μ E E' x) x) →
      (∀ x ≥ R, |σ₁ x| ≤ M / x) → ∀ x ≥ R, σ₁ x = σ x)
    {A : ℝ} {f₁ f₁' : ℝ → ℝ} (hf₁ : ∀ x ≥ R, HasDerivAt f₁ (f₁' x) x)
    (hf₁' : ∀ x ≥ R, HasDerivAt f₁' ((a * x * f₁' x - (μ - E x) * f₁ x) / ν) x)
    (hpos : ∀ x ≥ R, 0 < f₁ x) (hA : f₁ R = A)
    (hclass : ∀ x ≥ R, |-f₁' x / f₁ x - rhoR ν a μ E x| ≤ M / x) :
    ∀ x ≥ R, f₁ x = fuelOf A R (fun y => rhoR ν a μ E y + σ y) x := by
  set ρ := fun y => rhoR ν a μ E y + σ y with hρdef
  have hρc : Continuous ρ := hT.continuous_rhoR.add hσc
  -- the Riccati correction of `f₁`
  have hσ₁ : ∀ x ≥ R, HasDerivAt (fun y => -f₁' y / f₁ y - rhoR ν a μ E y)
      (kR ν a μ E x * (-f₁' x / f₁ x - rhoR ν a μ E x) +
        (-f₁' x / f₁ x - rhoR ν a μ E x) ^ 2 - rhoRd ν a μ E E' x) x := by
    intro x hx
    have h := (hasDerivAt_logDeriv hT.hν (hf₁ x hx) (hf₁' x hx) (hpos x hx).ne').sub
      (hT.hasDerivAt_rhoR x)
    refine h.congr_deriv ?_
    have hr := hT.riccati_root x
    have hk := kR_eq (ν := ν) (a := a) (μ := μ) (E := E) x
    linear_combination hr - (-f₁' x / f₁ x - rhoR ν a μ E x) * hk
  have heq := huniq _ hσ₁ hclass
  -- `f₁' = -ρ f₁` on `[R, ∞)`
  have hd : ∀ y ≥ R, f₁' y = -ρ y * f₁ y := by
    intro y hy
    have h1 := heq y hy
    have hy0 := (hpos y hy).ne'
    simp only [hρdef]
    rw [← h1]
    field_simp
    ring
  intro x hx
  have hF : ∀ y, 0 < fuelOf A R ρ y := by
    intro y
    have : 0 < A := hA ▸ hpos R le_rfl
    exact fuelOf_pos this ρ y
  have hq : ∀ y ∈ Icc R x, HasDerivAt (fun y => f₁ y / fuelOf A R ρ y) 0 y := by
    intro y hy
    have h := (hf₁ y hy.1).div (hasDerivAt_fuelOf (A := A) (R := R) hρc y) (hF y).ne'
    refine h.congr_deriv ?_
    rw [hd y hy.1]
    ring
  have h0 := eq_of_hasDerivAt_zero hx hq
  simp only [fuelOf_self, hA] at h0
  have hA0 : A ≠ 0 := (hA ▸ hpos R le_rfl).ne'
  rw [div_self hA0] at h0
  have := (hF x).ne'
  field_simp at h0
  linarith

/-- **The power comparison** (`hotv3:powercomparison`, from Lemma `htail:comparison`):
for `0 < μ < a`, the fuel satisfies `f(x) ≤ f(t)(x/t)^{μ/a}` for `x ≥ t ≥ R`. -/
theorem fuel_power (hT : HotTempData ν a μ R Cw E E') (hμ0 : 0 < μ) (hμa : μ < a)
    {σ : ℝ → ℝ} (hσc : Continuous σ)
    (hσ : ∀ x ≥ R, HasDerivAt σ (kR ν a μ E x * σ x + σ x ^ 2 - rhoRd ν a μ E E' x) x)
    {M : ℝ} (hσb : ∀ x ≥ R, |σ x| ≤ M / x) {A : ℝ} (hA : 0 < A) {t x : ℝ} (ht : R ≤ t)
    (htx : t ≤ x) :
    fuelOf A R (fun y => rhoR ν a μ E y + σ y) x ≤
      fuelOf A R (fun y => rhoR ν a μ E y + σ y) t * (x / t) ^ (μ / a) := by
  set ρ := fun y => rhoR ν a μ E y + σ y with hρdef
  have hρc : Continuous ρ := hT.continuous_rhoR.add hσc
  have hν := hT.hν
  have ha := hT.ha
  have hR := hT.hR
  have ht0 : 0 < t := hR.trans_le ht
  set F := fuelOf A R ρ with hFdef
  -- polynomial growth of the fuel
  set c₂ := 2 * μ / a + M with hc₂
  have hρlow : ∀ y ≥ R, -ρ y ≤ c₂ * y⁻¹ := by
    intro y hy
    have hy0 : 0 < y := hR.trans_le hy
    have h1 := hT.rhoR_ge hy
    have h2 := (abs_le.mp (hσb y hy)).1
    have e1 : 2 * μ / (a * y) = 2 * μ / a * y⁻¹ := by field_simp
    have e2 : M / y = M * y⁻¹ := div_eq_mul_inv _ _
    simp only [hρdef, hc₂]
    rw [e1] at h1
    rw [e2] at h2
    linarith
  have hpoly : ∃ C : ℝ, ∃ N : ℕ, ∀ y ≥ t, F y ≤ C * (1 + y) ^ N := by
    obtain ⟨N, hN⟩ := exists_nat_ge c₂
    refine ⟨A / R ^ N, N, fun y hy => ?_⟩
    have hyR : R ≤ y := ht.trans hy
    have hy0 : 0 < y := hR.trans_le hyR
    have hint : -∫ s in R..y, ρ s ≤ c₂ * log (y / R) := by
      rw [← intervalIntegral.integral_neg, ← integral_inv_of_pos hR hy0,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hyR (hρc.neg.intervalIntegrable _ _)
        ((continuousOn_const.mul (continuousOn_inv₀.mono fun s hs => by
          have : 0 < s := hR.trans_le hs.1
          exact this.ne')).intervalIntegrable_of_Icc hyR)
      intro s hs
      exact hρlow s hs.1
    have hlog : 0 ≤ log (y / R) := log_nonneg (by rw [le_div_iff₀ hR]; linarith)
    have h1 : F y ≤ A * exp (N * log (y / R)) := by
      simp only [hFdef, fuelOf]
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply exp_le_exp.mpr
      exact hint.trans (mul_le_mul_of_nonneg_right hN hlog)
    have h2 : exp (N * log (y / R)) = (y / R) ^ N := by
      rw [exp_nat_mul, exp_log (div_pos hy0 hR)]
    have h3 : (y / R) ^ N ≤ (1 + y) ^ N / R ^ N := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hy0.le hR.le)
        (div_le_div_of_nonneg_right (by linarith) hR.le) N
    calc F y ≤ A * (y / R) ^ N := by rw [← h2]; exact h1
      _ ≤ A * ((1 + y) ^ N / R ^ N) := mul_le_mul_of_nonneg_left h3 hA.le
      _ = A / R ^ N * (1 + y) ^ N := by ring
  have hc := htail_comparison (a := a) (ν := ν) (μ := μ) (R := t) ha hν hμ0 hμa ht0 (E := E)
    (f := F) (f' := fun y => -ρ y * F y)
    (f'' := fun y => (a * y * (-ρ y * F y) - (μ - E y) * F y) / ν)
    (fun y hy => (hT.fuel_ode hσc hσ A (ht.trans hy)).1)
    (fun y hy => (hT.fuel_ode hσc hσ A (ht.trans hy)).2)
    (fun y _ => by field_simp; ring) (fun y _ => (hT.Epos y).le)
    (fun y _ => fuelOf_pos hA ρ y) hpoly
  exact (hc.2 x htx).2

end HotTempData

end ThermoBlowup
