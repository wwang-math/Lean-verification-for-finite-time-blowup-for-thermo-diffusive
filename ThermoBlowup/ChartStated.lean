/-
Copyright (c) 2026. All rights reserved.

# Lemma `fimiv7:chart`, as stated

`Chart.lean` proves the exact identities (`chart_speed_identity`), the abstract inequalities
`chart_speed_bounds`, `chart_Kbeta`, `chart_clock_identity`. This file adds the asymptotic and
global parts of the lemma, for coefficients `a(β)`, `μ(β)` with `c₁ log β ≤ a ≤ c₂ log β`
(`a ≍ log β`) and `0 < μ ≤ N(a)β^{-L}`, `N(a) = K_N(1 + a)^k`, `1 < p < L`, and `K` in a fixed
positive compact interval:

* `chart_threshold`: beyond a threshold depending only on these data, `pBμ ≤ a`, `2𝒲̇ ≤ pB`,
  `pBμ/a ≤ β^{-δ}` (`δ = (L - p)/2`) and `4a ≤ pB`;
* `chart_point_stated` (`ChartPointStated`): `(fimiv7:speedbounds)` with its relative form, `e > 0`,
  `e ≍ aβ^{-p}`, `(fimiv7:Kbeta)` with `pBμ/a ≤ β^{-δ}`, and `(fimiv7:clock)`
  `dτ/dβ = β(log β)²e^{-B}(pB - 𝒲̇)/(2a - pBμ) ≤ Cβ^{p+1}(log β)e^{-cβ^p}`; `chart_tail_integral`:
  `∫_b^∞ β^{-δ} dβ/β = b^{-δ}/δ`;
* `chart_first_exit`: along every solution of the parameter system with `K(s₀) = K₀`,
  `K₀/2 < K ≤ K₀` on its existence interval;
* `chart_global_sigma`, `chart_global` (`ChartGlobalSol`): for every positive continuous phase
  factor `A` on `[s₀, ∞)` (and `C¹` coefficients `a`, `μ`) the parameter system has a unique global
  solution, obtained from the equations with phase factor one in the variable `σ = ∫A` (maximal
  solution of `ODEMaximal.lean` and the continuation criterion); `β → ∞` exactly when
  `∫_{s₀}^∞ A = ∞`; and every clock `τ_s = A exp(𝒲 - B)` has a finite limit (`τ + C/β` is
  nonincreasing, `chart_clock_le`);
* `fimiv7_chart_stated`: the lemma as stated, with one threshold for all parts.
-/
import ThermoBlowup.Chart
import ThermoBlowup.ODEMaximal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Elementary asymptotics -/

/-- `(1 + c log β)^k ≤ β^s` for all large `β` (`s > 0`). -/
lemma polylog_le_rpow (c : ℝ) (hc : 0 ≤ c) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ β in atTop, (1 + c * log β) ^ k ≤ β ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound
    (show (0 : ℝ) < 1 / (1 + c) ^ k by positivity)
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)]
    with β hb hl hβ
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at hb
  have h1 : 1 + c * log β ≤ (1 + c) * log β := by nlinarith
  have h2 : (1 + c * log β) ^ k ≤ ((1 + c) * log β) ^ k :=
    pow_le_pow_left₀ (by nlinarith) h1 k
  rw [mul_pow] at h2
  have h3 : (1 + c) ^ k * log β ^ k ≤ (1 + c) ^ k * (1 / (1 + c) ^ k * β ^ s) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h4 : (1 + c) ^ k * (1 / (1 + c) ^ k * β ^ s) = β ^ s := by
    field_simp
  linarith

/-- `x^s e^{-bx} ≤ 1` for all large `x` (`b > 0`). -/
lemma rpow_mul_exp_neg_le_one (s : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, x ^ s * exp (-b * x) ≤ 1 :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).eventually (ge_mem_nhds (by norm_num))


/-! ### The thresholds -/

/-- Two-sided bounds for `B = (β/(ρK))^p` on a compact `K`-range:
`β^p/(ρK₂)^p ≤ B ≤ β^p/(ρK₁)^p`. -/
lemma chartB_bounds {ρ : ℕ} (hρ : 2 ≤ ρ) {β K K₁ K₂ : ℝ} (hβ : 0 < β) (hK₁ : 0 < K₁)
    (h1 : K₁ ≤ K) (h2 : K ≤ K₂) :
    β ^ pExp ρ / ((ρ : ℝ) * K₂) ^ pExp ρ ≤ chartB ρ β K ∧
      chartB ρ β K ≤ β ^ pExp ρ / ((ρ : ℝ) * K₁) ^ pExp ρ := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp0 : 0 ≤ pExp ρ := le_of_lt (lt_trans one_pos (one_lt_pExp (by linarith)))
  have hK : 0 < K := lt_of_lt_of_le hK₁ h1
  unfold chartB
  rw [Real.div_rpow hβ.le (by positivity)]
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h2 hρ0.le) hp0
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h1 hρ0.le) hp0

/-- **The thresholds of Lemma `fimiv7:chart`**: for `1 < p < L`, `c₁ log β ≤ a ≤ c₂ log β`,
`0 ≤ μ ≤ K_N(1 + a)^kβ^{-L}` and `K ∈ [K₁, K₂]`, beyond a threshold depending only on these
constants: `pBμ ≤ a`, `2𝒲̇ ≤ pB`, `pBμ/a ≤ β^{-δ}` (`δ = (L - p)/2`), `4a ≤ pB`, and the growth
bound `4c₂ log β (ρK₂)^p ≤ pβ^p`. -/
lemma chart_threshold {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} (k : ℕ) (hL : pExp ρ < L)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hKN : 0 ≤ KN) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₁₂ : K₁ ≤ K₂) :
    ∃ β₀ : ℝ, 3 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ a μ K : ℝ, c₁ * log β ≤ a → a ≤ c₂ * log β → 0 ≤ μ →
      μ ≤ KN * (1 + a) ^ k * β ^ (-L) → K₁ ≤ K → K ≤ K₂ →
      pExp ρ * chartB ρ β K * μ ≤ a ∧ 2 * calWdot β ≤ pExp ρ * chartB ρ β K ∧
      pExp ρ * chartB ρ β K * μ / a ≤ β ^ (-((L - pExp ρ) / 2)) ∧
      4 * a ≤ pExp ρ * chartB ρ β K := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ1 : (1 : ℝ) < ρ := by linarith
  have hρ0 : (0 : ℝ) < ρ := by linarith
  set p := pExp ρ with hpdef
  have hp1 : 1 < p := one_lt_pExp hρ1
  have hp0 : 0 < p := by linarith
  set δ := (L - p) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set M₁ := ((ρ : ℝ) * K₁) ^ p with hM₁
  set M₂ := ((ρ : ℝ) * K₂) ^ p with hM₂
  have hM₁0 : 0 < M₁ := by positivity
  have hK₂0 : 0 < K₂ := by linarith
  have hM₂0 : 0 < M₂ := by positivity
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hcc : 0 ≤ 4 * c₂ * M₂ / p := by positivity
  -- the eventual facts
  have E1 := polylog_le_rpow c₂ hc₂0 k hδ0
  have E2 := polylog_le_rpow (4 * c₂ * M₂ / p) hcc 1 (by linarith : (0 : ℝ) < p - 1)
  have E3 : ∀ᶠ β in atTop, p * KN / (M₁ * c₁) ≤ log β :=
    tendsto_log_atTop.eventually_ge_atTop _
  have E4 : ∀ᶠ β in atTop, 8 * M₂ / p ≤ β ^ p :=
    (tendsto_rpow_atTop hp0).eventually_ge_atTop _
  have E5 : ∀ᶠ β in atTop, (1 : ℝ) ≤ log β := tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨β₀, hβ₀⟩ := Filter.eventually_atTop.1
    ((((E1.and E2).and E3).and E4).and (E5.and (eventually_ge_atTop (3 : ℝ))))
  refine ⟨max β₀ 3, le_max_right _ _, fun β hβ a μ K ha1 ha2 hμ0 hμ hK1 hK2 => ?_⟩
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5, e6⟩ := hβ₀ β (le_trans (le_max_left _ _) hβ)
  have hβ0 : 0 < β := by linarith
  have hlog0 : 0 < log β := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  obtain ⟨hB1, hB2⟩ := chartB_bounds hρ hβ0 hK₁ hK1 hK2
  have hBp : 0 < chartB ρ β K := lt_of_lt_of_le (by positivity) hB1
  -- `pBμ/a ≤ β^{-δ}`
  have hpow : β ^ p * β ^ (-L) * β ^ δ = β ^ (-δ) := by
    rw [← Real.rpow_add hβ0, ← Real.rpow_add hβ0]; congr 1; rw [hδ]; ring
  have h1a : (1 + a) ^ k ≤ β ^ δ := by
    have : (1 + a) ^ k ≤ (1 + c₂ * log β) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    linarith
  have T3 : p * chartB ρ β K * μ / a ≤ β ^ (-δ) := by
    rw [div_le_iff₀ ha0]
    have k1 : p * chartB ρ β K * μ ≤ p * (β ^ p / M₁) * (KN * (1 + a) ^ k * β ^ (-L)) := by
      have := mul_le_mul hB2 hμ hμ0 (by positivity)
      have hp0' := hp0.le
      calc p * chartB ρ β K * μ = p * (chartB ρ β K * μ) := by ring
        _ ≤ p * (β ^ p / M₁ * (KN * (1 + a) ^ k * β ^ (-L))) :=
            mul_le_mul_of_nonneg_left this hp0'
        _ = p * (β ^ p / M₁) * (KN * (1 + a) ^ k * β ^ (-L)) := by ring
    have k2 : p * (β ^ p / M₁) * (KN * (1 + a) ^ k * β ^ (-L)) ≤
        p * (β ^ p / M₁) * (KN * β ^ δ * β ^ (-L)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a hKN)
        (Real.rpow_nonneg hβ0.le _)
    have k3 : p * (β ^ p / M₁) * (KN * β ^ δ * β ^ (-L)) = p * KN / M₁ * β ^ (-δ) := by
      rw [← hpow]; field_simp
    have k4 : p * KN / M₁ * β ^ (-δ) ≤ β ^ (-δ) * a := by
      have h5 : p * KN / M₁ ≤ a := by
        have h5a : p * KN / M₁ = c₁ * (p * KN / (M₁ * c₁)) := by field_simp
        have h5b : c₁ * (p * KN / (M₁ * c₁)) ≤ c₁ * log β := mul_le_mul_of_nonneg_left e3 hc₁.le
        linarith
      calc p * KN / M₁ * β ^ (-δ) ≤ a * β ^ (-δ) :=
            mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hβ0.le _)
        _ = β ^ (-δ) * a := mul_comm _ _
    linarith
  have hδ1 : β ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  refine ⟨?_, ?_, T3, ?_⟩
  · have := T3.trans hδ1
    rwa [div_le_one ha0] at this
  · -- `2𝒲̇ ≤ 8 ≤ pB`
    have hW : 2 * calWdot β ≤ 8 := by
      unfold calWdot
      have : 2 / log β ≤ 2 := by rw [div_le_iff₀ hlog0]; linarith
      linarith
    have : 8 ≤ p * chartB ρ β K := by
      have k1 : 8 ≤ p * (β ^ p / M₂) := by
        rw [div_le_iff₀ hp0] at e4
        rw [mul_div_assoc', le_div_iff₀ hM₂0]
        linarith
      have k2 : p * (β ^ p / M₂) ≤ p * chartB ρ β K := mul_le_mul_of_nonneg_left hB1 hp0.le
      linarith
    linarith
  · -- `4a ≤ 4c₂ log β ≤ pβ^p/M₂ ≤ pB`
    have k1 : 4 * c₂ * M₂ / p * log β ≤ β ^ (p - 1) := by
      have := e2; rw [pow_one] at this; linarith
    have k2 : β ^ (p - 1) ≤ β ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have k3 : 4 * a ≤ p * (β ^ p / M₂) := by
      have : 4 * c₂ * M₂ * log β ≤ p * β ^ p := by
        have := k1.trans k2
        rw [div_mul_eq_mul_div, div_le_iff₀ hp0] at this
        linarith
      rw [mul_div_assoc', le_div_iff₀ hM₂0]
      nlinarith
    have k4 : p * (β ^ p / M₂) ≤ p * chartB ρ β K := mul_le_mul_of_nonneg_left hB1 hp0.le
    linarith


/-! ### The speed: relative form and size -/

/-- **The relative form of `(fimiv7:speedbounds)`**: `|e/(2Aa/(pB)) - 1| ≤ 2(pBμ/a + 𝒲̇/(pB))`. -/
lemma chart_speed_rel {A a pB μ Wd : ℝ} (hA : 0 < A) (ha : 0 < a) (hpB : 0 < pB) (hμ : 0 ≤ μ)
    (hsmall : pB * μ ≤ a) (hWd : 0 ≤ Wd) (hWd2 : 2 * Wd ≤ pB) :
    |chartSpeed A a pB μ Wd / (2 * A * a / pB) - 1| ≤ 2 * (pB * μ / a + Wd / pB) := by
  have hD : 0 < pB - Wd := by linarith
  have e : chartSpeed A a pB μ Wd / (2 * A * a / pB) - 1 =
      (2 * a * Wd - pB ^ 2 * μ) / (2 * a * (pB - Wd)) := by
    unfold chartSpeed; field_simp; ring
  have hden : 0 < 2 * a * (pB - Wd) := by positivity
  rw [e, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hpμ : 0 ≤ pB ^ 2 * μ := by positivity
  have haW : 0 ≤ 2 * a * Wd := by positivity
  have h1 : |2 * a * Wd - pB ^ 2 * μ| ≤ 2 * a * Wd + pB ^ 2 * μ := by
    rw [abs_le]; constructor <;> linarith
  have h3 : a * pB ≤ 2 * a * (pB - Wd) := by
    have : a * pB ≤ a * (2 * (pB - Wd)) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    linarith
  have h4 : 2 * (pB * μ / a + Wd / pB) * (a * pB) = 2 * (pB ^ 2 * μ + a * Wd) := by
    field_simp
  have h5 : 0 ≤ 2 * (pB * μ / a + Wd / pB) := by positivity
  have h6 := mul_le_mul_of_nonneg_left h3 h5
  have h7 : 2 * a * Wd + pB ^ 2 * μ ≤ 2 * (pB ^ 2 * μ + a * Wd) := by linarith
  linarith

/-- The chart velocity of the parameter system, `e(A, β, K)`. -/
noncomputable def chartE (ρ : ℕ) (a μ : ℝ → ℝ) (A β K : ℝ) : ℝ :=
  chartSpeed A (a β) (pExp ρ * chartB ρ β K) (μ β) (calWdot β)

/-- **The regime of Lemma `fimiv7:chart`**: `c₁ log β ≤ a(β) ≤ c₂ log β` (`a ≍ log β`) and
`0 < μ(β) ≤ K_N(1 + a(β))^kβ^{-L}` for `β ≥ b₁`. -/
def ChartRegime (L c₁ c₂ KN : ℝ) (k : ℕ) (b₁ : ℝ) (a μ : ℝ → ℝ) : Prop :=
  ∀ β ≥ b₁, c₁ * log β ≤ a β ∧ a β ≤ c₂ * log β ∧ 0 < μ β ∧ μ β ≤ KN * (1 + a β) ^ k * β ^ (-L)


/-- The chart thresholds as a hypothesis (the conclusion of `chart_threshold`). -/
def ChartThr (ρ : ℕ) (L c₁ c₂ KN : ℝ) (k : ℕ) (β₀ Kl Ku : ℝ) : Prop :=
  ∀ β ≥ β₀, ∀ a μ K : ℝ, c₁ * log β ≤ a → a ≤ c₂ * log β → 0 ≤ μ →
    μ ≤ KN * (1 + a) ^ k * β ^ (-L) → Kl ≤ K → K ≤ Ku →
    pExp ρ * chartB ρ β K * μ ≤ a ∧ 2 * calWdot β ≤ pExp ρ * chartB ρ β K ∧
    pExp ρ * chartB ρ β K * μ / a ≤ β ^ (-((L - pExp ρ) / 2)) ∧
    4 * a ≤ pExp ρ * chartB ρ β K

/-- **The chart velocity in the regime**: `e > 0`, `Aμ ≤ β^{-δ}e`, `e ≤ A`, and
`Aa/(pB) ≤ e ≤ 4Aa/(pB)`. -/
lemma chart_point {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ} {a μ : ℝ → ℝ}
    (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hKl : 0 < Kl)
    {A β K : ℝ} (hA : 0 < A) (hβ : max β₀ b₁ ≤ β) (hK1 : Kl ≤ K) (hK2 : K ≤ Ku) :
    0 < chartE ρ a μ A β K ∧ A * μ β ≤ β ^ (-((L - pExp ρ) / 2)) * chartE ρ a μ A β K ∧
      chartE ρ a μ A β K ≤ A ∧
      A * a β / (pExp ρ * chartB ρ β K) ≤ chartE ρ a μ A β K ∧
      chartE ρ a μ A β K ≤ 4 * A * a β / (pExp ρ * chartB ρ β K) := by
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ1 : b₁ ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha1, ha2, hμ0, hμ⟩ := hreg β hβ1
  obtain ⟨t1, t2, t3, t4⟩ := hthr β hβ0 (a β) (μ β) K ha1 ha2 hμ0.le hμ hK1 hK2
  have hβ3 : 3 ≤ β := le_trans hβ₀ hβ0
  have hlog : 0 < log β := Real.log_pos (by linarith)
  have ha0 : 0 < a β := lt_of_lt_of_le (by positivity) ha1
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp0 : 0 < pExp ρ := lt_trans one_pos (one_lt_pExp (by linarith))
  have hB0 : 0 < chartB ρ β K := by
    unfold chartB
    have : 0 < (ρ : ℝ) * K := mul_pos (by linarith) (lt_of_lt_of_le hKl hK1)
    positivity
  have hpB : 0 < pExp ρ * chartB ρ β K := mul_pos hp0 hB0
  have hWd : 0 ≤ calWdot β := (calWdot_pos (by linarith)).le
  obtain ⟨s1, s2⟩ := chart_speed_bounds hA ha0 hpB hμ0.le t1 hWd t2
  have he0 : 0 < chartE ρ a μ A β K := lt_of_lt_of_le (by positivity) s1
  obtain ⟨k1, k2⟩ := chart_Kbeta hA ha0 hpB hμ0.le t1 hWd t2
  refine ⟨he0, ?_, ?_, s1, s2⟩
  · -- `Aμ = (Aμ/e)e ≤ (pBμ/a)e ≤ β^{-δ}e`
    have h1 : A * μ β / chartE ρ a μ A β K ≤ β ^ (-((L - pExp ρ) / 2)) := by
      unfold chartE
      rw [k1]; exact k2.trans t3
    rwa [div_le_iff₀ he0] at h1
  · -- `e ≤ 4Aa/(pB) ≤ A`
    have h1 : 4 * A * a β / (pExp ρ * chartB ρ β K) ≤ A := by
      rw [div_le_iff₀ hpB]
      have := mul_le_mul_of_nonneg_left t4 hA.le
      linarith
    exact s2.trans h1

/-- `c ≤ f(u)` if `c ≤ f` on `[s₀, u)` and `f` is continuous on `[s₀, u]`. -/
lemma le_of_continuousOn_Ico {f : ℝ → ℝ} {s₀ u c : ℝ} (hsu : s₀ < u)
    (hf : ContinuousOn f (Icc s₀ u)) (h : ∀ s ∈ Ico s₀ u, c ≤ f s) : c ≤ f u := by
  have hT : IsClosed (Icc s₀ u ∩ f ⁻¹' Ici c) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : Ico s₀ u ⊆ Icc s₀ u ∩ f ⁻¹' Ici c := fun s hs => ⟨Ico_subset_Icc_self hs, h s hs⟩
  have hcl := hT.closure_subset_iff.mpr hsub
  rw [closure_Ico (ne_of_lt hsu)] at hcl
  exact (hcl (right_mem_Icc.mpr hsu.le)).2

set_option maxHeartbeats 1600000 in
/-- **The good interval**: if on `[s₀, u)` the solution stays in `K > K₀/2`, `β > max β₀ b₁`, then on
`[s₀, u]`: `K ≤ K₀`, `β ≥ β(s₀)` and `log K ≥ log K₀ - β(s₀)^{-δ}/δ`. -/
lemma chart_good_interval {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ} {a μ : ℝ → ℝ}
    (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hKl : 0 < Kl)
    (hδ : 0 < (L - pExp ρ) / 2)
    {A β K : ℝ → ℝ} {s₀ u K₀ : ℝ} (hsu : s₀ ≤ u) (hA : ∀ s ∈ Icc s₀ u, 0 < A s)
    (hβc : ContinuousOn β (Icc s₀ u)) (hKc : ContinuousOn K (Icc s₀ u))
    (hβd : ∀ s ∈ Ioo s₀ u, HasDerivAt β (β s * chartE ρ a μ (A s) (β s) (K s)) s)
    (hKd : ∀ s ∈ Ioo s₀ u, HasDerivAt K (-(A s * μ (β s) * K s)) s)
    (hK0 : K s₀ = K₀) (hK0l : Kl ≤ K₀ / 2) (hK0u : K₀ ≤ Ku)
    (hβs₀ : max β₀ b₁ < β s₀)
    (hgood : ∀ s ∈ Ico s₀ u, K₀ / 2 < K s ∧ max β₀ b₁ < β s) :
    ∀ s ∈ Icc s₀ u, K s ≤ K₀ ∧ β s₀ ≤ β s ∧
      log K₀ - β s₀ ^ (-((L - pExp ρ) / 2)) / ((L - pExp ρ) / 2) ≤ log (K s) := by
  set δ := (L - pExp ρ) / 2 with hδdef
  have hK₀ : 0 < K₀ := by linarith
  have hβs₀0 : 0 < β s₀ := by linarith [le_max_left β₀ b₁]
  have hq0 : 0 ≤ β s₀ ^ (-δ) / δ := by positivity
  rcases eq_or_lt_of_le hsu with hdeg | hlt
  · -- the degenerate interval
    intro s hs
    have : s = s₀ := le_antisymm (hdeg ▸ hs.2) hs.1
    subst this
    refine ⟨hK0.le, le_rfl, ?_⟩
    rw [hK0]; linarith
  -- the closure facts
  have hgood' : ∀ s ∈ Icc s₀ u, K₀ / 2 ≤ K s ∧ max β₀ b₁ ≤ β s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · subst h
      exact ⟨le_of_continuousOn_Ico hlt hKc fun t ht => (hgood t ht).1.le,
        le_of_continuousOn_Ico hlt hβc fun t ht => (hgood t ht).2.le⟩
    · have := hgood s ⟨hs.1, h⟩
      exact ⟨this.1.le, this.2.le⟩
  have hKpos : ∀ s ∈ Icc s₀ u, 0 < K s := fun s hs => by linarith [(hgood' s hs).1]
  have hβpos : ∀ s ∈ Icc s₀ u, 0 < β s := fun s hs => by
    have := (hgood' s hs).2
    have := le_max_left β₀ b₁
    linarith
  have hint : interior (Icc s₀ u) = Ioo s₀ u := interior_Icc
  -- `K` decreases
  have hKanti : AntitoneOn K (Icc s₀ u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ u) hKc ?_ ?_
    · rw [hint]; exact fun s hs => (hKd s hs).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro s hs
      rw [(hKd s hs).deriv]
      have hs' : s ∈ Icc s₀ u := Ioo_subset_Icc_self hs
      have hμ := (hreg (β s) (le_trans (le_max_right _ _) (hgood' s hs').2)).2.2.1
      have := hA s hs'
      have := hKpos s hs'
      have : 0 ≤ A s * μ (β s) * K s := by positivity
      linarith
  have hKle : ∀ s ∈ Icc s₀ u, K s ≤ K₀ := fun s hs => by
    rw [← hK0]; exact hKanti ⟨le_rfl, hsu⟩ hs hs.1
  -- the pointwise facts on the open interval
  have hpt : ∀ s ∈ Ioo s₀ u, 0 < chartE ρ a μ (A s) (β s) (K s) ∧
      A s * μ (β s) ≤ β s ^ (-δ) * chartE ρ a μ (A s) (β s) (K s) := by
    intro s hs
    have hs' : s ∈ Icc s₀ u := Ioo_subset_Icc_self hs
    obtain ⟨h1, h2, -, -, -⟩ := chart_point hρ hreg hthr hβ₀ hc₁ hKl (hA s hs') (hgood' s hs').2
      (le_trans hK0l (hgood' s hs').1) (le_trans (hKle s hs') hK0u)
    exact ⟨h1, h2⟩
  -- `β` increases
  have hβmono : MonotoneOn β (Icc s₀ u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ u) hβc ?_ ?_
    · rw [hint]; exact fun s hs => (hβd s hs).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro s hs
      rw [(hβd s hs).deriv]
      exact mul_nonneg (hβpos s (Ioo_subset_Icc_self hs)).le (hpt s hs).1.le
  -- the monotone quantity `log K - β^{-δ}/δ`
  have hΨc : ContinuousOn (fun s => log (K s) - β s ^ (-δ) / δ) (Icc s₀ u) := by
    refine ContinuousOn.sub (hKc.log fun s hs => (hKpos s hs).ne') ?_
    exact (hβc.rpow_const fun s hs => Or.inl (hβpos s hs).ne').div_const δ
  have hΨd : ∀ s ∈ Ioo s₀ u, HasDerivAt (fun s => log (K s) - β s ^ (-δ) / δ)
      (-(A s * μ (β s)) + β s ^ (-δ) * chartE ρ a μ (A s) (β s) (K s)) s := by
    intro s hs
    have hs' : s ∈ Icc s₀ u := Ioo_subset_Icc_self hs
    have hK := hKpos s hs'
    have hb := hβpos s hs'
    have h1 := (hKd s hs).log hK.ne'
    have h2 := ((hβd s hs).rpow_const (p := -δ) (Or.inl hb.ne')).div_const δ
    refine (h1.sub h2).congr_deriv ?_
    have e1 : β s ^ (-δ - 1) * β s = β s ^ (-δ) := by
      rw [Real.rpow_sub_one hb.ne']; field_simp
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp
    have e2 : β s * chartE ρ a μ (A s) (β s) (K s) * β s ^ (-δ - 1) =
        chartE ρ a μ (A s) (β s) (K s) * (β s ^ (-δ - 1) * β s) := by ring
    rw [e2, e1]
    ring
  have hΨmono : MonotoneOn (fun s => log (K s) - β s ^ (-δ) / δ) (Icc s₀ u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ u) hΨc ?_ ?_
    · rw [hint]; exact fun s hs => (hΨd s hs).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro s hs
      rw [(hΨd s hs).deriv]
      linarith [(hpt s hs).2]
  intro s hs
  refine ⟨hKle s hs, hβmono ⟨le_rfl, hsu⟩ hs hs.1, ?_⟩
  have h := hΨmono ⟨le_rfl, hsu⟩ hs hs.1
  simp only at h
  rw [hK0] at h
  have : 0 ≤ β s ^ (-δ) / δ := by have := hβpos s hs; positivity
  linarith


set_option maxHeartbeats 1600000 in
/-- **The first-exit argument of Lemma `fimiv7:chart`**: along every solution of the parameter system
`β_s = βe`, `K_s = -AμK` (`A > 0`) on an existence interval `[s₀, t]`, starting beyond the threshold
`b` (`b^{-δ}/δ < log 2`) with `K(s₀) = K₀` in the compact range, `K₀/2 < K ≤ K₀` and `β ≥ β(s₀)`
throughout. -/
theorem chart_first_exit {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ} {a μ : ℝ → ℝ}
    (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hKl : 0 < Kl)
    (hδ : 0 < (L - pExp ρ) / 2) {b : ℝ} (hb : max β₀ b₁ < b)
    (hbδ : b ^ (-((L - pExp ρ) / 2)) / ((L - pExp ρ) / 2) < log 2)
    {A β K : ℝ → ℝ} {s₀ t K₀ : ℝ} (hst : s₀ ≤ t) (hA : ∀ s ∈ Icc s₀ t, 0 < A s)
    (hβc : ContinuousOn β (Icc s₀ t)) (hKc : ContinuousOn K (Icc s₀ t))
    (hβd : ∀ s ∈ Ioo s₀ t, HasDerivAt β (β s * chartE ρ a μ (A s) (β s) (K s)) s)
    (hKd : ∀ s ∈ Ioo s₀ t, HasDerivAt K (-(A s * μ (β s) * K s)) s)
    (hβ0 : b ≤ β s₀) (hK0 : K s₀ = K₀) (hK0l : Kl ≤ K₀ / 2) (hK0u : K₀ ≤ Ku) :
    ∀ s ∈ Icc s₀ t, K₀ / 2 < K s ∧ K s ≤ K₀ ∧ β s₀ ≤ β s := by
  set δ := (L - pExp ρ) / 2 with hδdef
  set c := max β₀ b₁ with hc
  have hK₀ : 0 < K₀ := by linarith
  have hβs₀ : c < β s₀ := lt_of_lt_of_le hb hβ0
  have hb0 : 0 < b := by have := le_max_left β₀ b₁; linarith
  -- the strict lower bound from the logarithmic estimate
  have hstrict : ∀ x, 0 < x → log K₀ - β s₀ ^ (-δ) / δ ≤ log x → K₀ / 2 < x := by
    intro x hx h
    have h1 : β s₀ ^ (-δ) ≤ b ^ (-δ) := Real.rpow_le_rpow_of_nonpos hb0 hβ0 (by linarith)
    have h2 : β s₀ ^ (-δ) / δ ≤ b ^ (-δ) / δ := div_le_div_of_nonneg_right h1 hδ.le
    have h3 : log (K₀ / 2) < log x := by
      rw [Real.log_div hK₀.ne' (by norm_num)]; linarith
    exact (Real.log_lt_log_iff (by positivity) hx).mp h3
  -- the exit set
  set S := {s ∈ Icc s₀ t | K s ≤ K₀ / 2 ∨ β s ≤ c} with hS
  have hSc : IsClosed S := by
    have h1 : IsClosed (Icc s₀ t ∩ K ⁻¹' Iic (K₀ / 2)) :=
      hKc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h2 : IsClosed (Icc s₀ t ∩ β ⁻¹' Iic c) :=
      hβc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have e : S = (Icc s₀ t ∩ K ⁻¹' Iic (K₀ / 2)) ∪ (Icc s₀ t ∩ β ⁻¹' Iic c) := by
      ext s; simp only [hS, mem_setOf_eq, mem_union, mem_inter_iff, mem_preimage, mem_Iic]
      tauto
    rw [e]; exact h1.union h2
  have hSempty : S = ∅ := by
    by_contra hne
    obtain ⟨s₁, hs₁⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hbdd : BddBelow S := ⟨s₀, fun s hs => hs.1.1⟩
    set ts := sInf S with hts
    have hts_mem : ts ∈ S := hSc.csInf_mem ⟨s₁, hs₁⟩ hbdd
    have hts0 : s₀ ≤ ts := hts_mem.1.1
    have htst : ts ≤ t := hts_mem.1.2
    have hlt : s₀ < ts := by
      rcases eq_or_lt_of_le hts0 with h | h
      · exfalso
        have hm := hts_mem
        rw [← h] at hm
        rcases hm.2 with h1 | h1
        · rw [hK0] at h1; linarith
        · linarith
      · exact h
    have hgood : ∀ s ∈ Ico s₀ ts, K₀ / 2 < K s ∧ c < β s := by
      intro s hs
      have hsS : s ∉ S := fun h => by
        have := csInf_le hbdd h
        linarith [hs.2]
      have hsI : s ∈ Icc s₀ t := ⟨hs.1, by linarith [hs.2]⟩
      simp only [hS, mem_setOf_eq, not_and, not_or, not_le] at hsS
      exact hsS hsI
    have hsub : Icc s₀ ts ⊆ Icc s₀ t := Icc_subset_Icc le_rfl htst
    have hsubo : Ioo s₀ ts ⊆ Ioo s₀ t := Ioo_subset_Ioo le_rfl htst
    have hG := chart_good_interval hρ hreg hthr hβ₀ hc₁ hKl hδ hts0
      (fun s hs => hA s (hsub hs)) (hβc.mono hsub) (hKc.mono hsub)
      (fun s hs => hβd s (hsubo hs)) (fun s hs => hKd s (hsubo hs)) hK0 hK0l hK0u hβs₀ hgood
      ts ⟨hts0, le_rfl⟩
    have hKts : 0 < K ts := by
      have := le_of_continuousOn_Ico hlt (hKc.mono hsub) fun s hs => (hgood s hs).1.le
      linarith
    have h1 : K₀ / 2 < K ts := hstrict (K ts) hKts hG.2.2
    have h2 : c < β ts := lt_of_lt_of_le hβs₀ hG.2.1
    rcases hts_mem.2 with h | h <;> linarith
  -- the whole interval is good
  have hall : ∀ s ∈ Icc s₀ t, K₀ / 2 < K s ∧ c < β s := by
    intro s hs
    have hsS : s ∉ S := by rw [hSempty]; exact fun h => h
    simp only [hS, mem_setOf_eq, not_and, not_or, not_le] at hsS
    exact hsS hs
  have hG := chart_good_interval hρ hreg hthr hβ₀ hc₁ hKl hδ hst hA hβc hKc hβd hKd hK0 hK0l
    hK0u hβs₀ fun s hs => hall s (Ico_subset_Icc_self hs)
  intro s hs
  exact ⟨(hall s hs).1, (hG s hs).1, (hG s hs).2.1⟩


/-! ### Global existence for a prescribed phase factor -/

section Global

lemma hasDerivWithinAt_prod_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt f f' s x) : HasDerivWithinAt (fun t => (f t).1) f'.1 s x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt x h

lemma hasDerivWithinAt_prod_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt f f' s x) : HasDerivWithinAt (fun t => (f t).2) f'.2 s x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt x h

lemma hasDerivAt_prod_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun t => (f t).1) f'.1 x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt x h

lemma hasDerivAt_prod_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun t => (f t).2) f'.2 x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt x h

/-- Right derivatives of a solution on `[s₀, T]`, within `[s₀, ∞)`. -/
lemma IsSolIcc.hasDerivWithinAt_Ici_start {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → E} {U : Set E} {s₀ T : ℝ} {α : ℝ → E} (h : IsSolIcc Φ U s₀ T α) {t : ℝ}
    (ht : t ∈ Ico s₀ T) : HasDerivWithinAt α (Φ (α t)) (Ici s₀) t := by
  refine (h t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩

/-- A scalar multiple of a Lipschitz map. -/
lemma lipschitzOnWith_smul_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {C : Set E} {L : NNReal} (hf : LipschitzOnWith L f C) {c M : ℝ}
    (hc : ‖c‖ ≤ M) : LipschitzOnWith (Real.toNNReal M * L) (fun z => c • f z) C := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_smul₀]
  have h1 := hf.dist_le_mul x hx y hy
  have hM : 0 ≤ M := (norm_nonneg c).trans hc
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hM]
  calc ‖c‖ * dist (f x) (f y) ≤ M * (L * dist x y) := mul_le_mul hc h1 dist_nonneg hM
    _ = M * L * dist x y := by ring

/-- The phase factor enters linearly: `e(A, β, K) = A e(1, β, K)`. -/
lemma chartE_eq_mul (ρ : ℕ) (a μ : ℝ → ℝ) (A β K : ℝ) :
    chartE ρ a μ A β K = A * chartE ρ a μ 1 β K := by
  unfold chartE chartSpeed; ring

/-- The parameter field with phase factor one (the equations in the variable `σ = ∫A`):
`(β, K)' = (βe(1, β, K), -μ(β)K)`. -/
noncomputable def chartField (ρ : ℕ) (a μ : ℝ → ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 * chartE ρ a μ 1 y.1 y.2, -(μ y.1 * y.2))

/-- The open chart region `β > c`, `K_l < K < K_u`. -/
def chartRegion (c Kl Ku : ℝ) : Set (ℝ × ℝ) := {y | c < y.1 ∧ Kl < y.2 ∧ y.2 < Ku}

lemma isOpen_chartRegion (c Kl Ku : ℝ) : IsOpen (chartRegion c Kl Ku) := by
  have h1 : IsOpen {y : ℝ × ℝ | c < y.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {y : ℝ × ℝ | Kl < y.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {y : ℝ × ℝ | y.2 < Ku} := isOpen_lt continuous_snd continuous_const
  exact h1.inter (h2.inter h3)

/-- The chart field is `C¹` where `β > c > 1`, `K > 0` and `pB ≠ 𝒲̇`. -/
lemma chartField_contDiffAt {ρ : ℕ} (hρ : 2 ≤ ρ) {a μ : ℝ → ℝ} {c : ℝ} (hc : 1 < c)
    (ha : ContDiffOn ℝ 1 a (Ioi c)) (hμ : ContDiffOn ℝ 1 μ (Ioi c))
    {y : ℝ × ℝ} (hβ : c < y.1) (hK : 0 < y.2)
    (hden : pExp ρ * chartB ρ y.1 y.2 - calWdot y.1 ≠ 0) :
    ContDiffAt ℝ 1 (chartField ρ a μ) y := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hβ0 : 0 < y.1 := by linarith
  have hb : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => y.1) y := contDiff_fst.contDiffAt
  have hk : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => y.2) y := contDiff_snd.contDiffAt
  have ha' : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => a y.1) y :=
    (ha.contDiffAt (Ioi_mem_nhds hβ)).comp y hb
  have hμ' : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => μ y.1) y :=
    (hμ.contDiffAt (Ioi_mem_nhds hβ)).comp y hb
  have hB : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => chartB ρ y.1 y.2) y := by
    unfold chartB
    have hden' : (ρ : ℝ) * y.2 ≠ 0 := mul_ne_zero (by positivity) hK.ne'
    have h1 : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => y.1 / ((ρ : ℝ) * y.2)) y :=
      hb.div (contDiffAt_const.mul hk) hden'
    exact h1.rpow_const_of_ne (div_ne_zero hβ0.ne' hden')
  have hW : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => calWdot y.1) y := by
    unfold calWdot
    have hl : Real.log y.1 ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact contDiffAt_const.add (contDiffAt_const.div (hb.log hβ0.ne') hl)
  have hE : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => chartE ρ a μ 1 y.1 y.2) y := by
    unfold chartE chartSpeed
    exact (contDiffAt_const.mul ((contDiffAt_const.mul ha').sub
      ((contDiffAt_const.mul hB).mul hμ'))).div ((contDiffAt_const.mul hB).sub hW) hden
  unfold chartField
  exact (hb.mul hE).prodMk ((hμ'.mul hk).neg)

/-- In the chart region the denominator `pB - 𝒲̇` is positive. -/
lemma chart_den_pos {ρ : ℕ} {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ} {a μ : ℝ → ℝ}
    (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀)
    {β K : ℝ} (hβ : max β₀ b₁ ≤ β) (hK1 : Kl ≤ K) (hK2 : K ≤ Ku) :
    0 < pExp ρ * chartB ρ β K - calWdot β := by
  obtain ⟨ha1, ha2, hμ0, hμ⟩ := hreg β (le_trans (le_max_right _ _) hβ)
  obtain ⟨-, t2, -, -⟩ :=
    hthr β (le_trans (le_max_left _ _) hβ) (a β) (μ β) K ha1 ha2 hμ0.le hμ hK1 hK2
  have hβ1 : 1 < β := by linarith [le_max_left β₀ b₁]
  have := calWdot_pos hβ1
  linarith

/-- The chart field is locally Lipschitz on the chart region. -/
lemma chartField_locallyLipschitz {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ}
    {a μ : ℝ → ℝ} (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hKl : 0 < Kl)
    (ha : ContDiffOn ℝ 1 a (Ioi b₁)) (hμ : ContDiffOn ℝ 1 μ (Ioi b₁)) :
    LocallyLipschitzOn (chartRegion (max β₀ b₁) Kl Ku) (chartField ρ a μ) := by
  refine locallyLipschitzOn_of_contDiffOn (isOpen_chartRegion _ _ _) ?_
  intro y hy
  have hc : 1 < max β₀ b₁ := by linarith [le_max_left β₀ b₁]
  have hsub : Ioi (max β₀ b₁) ⊆ Ioi b₁ := Ioi_subset_Ioi (le_max_right _ _)
  refine (chartField_contDiffAt hρ hc (ha.mono hsub) (hμ.mono hsub) hy.1
    (lt_trans hKl hy.2.1) ?_).contDiffWithinAt
  exact (chart_den_pos hreg hthr hβ₀ hy.1.le hy.2.1.le hy.2.2.le).ne'

set_option maxHeartbeats 1600000 in
/-- A priori bounds along a solution of the `σ`-system on `[0, T]`: `K₀/2 < K ≤ K₀` and
`β(0) ≤ β ≤ β(0)e^σ`. -/
lemma chartSol_bounds {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ} {a μ : ℝ → ℝ}
    (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hKl : 0 < Kl)
    (hδ : 0 < (L - pExp ρ) / 2) {β_in K₀ : ℝ} (hb : max β₀ b₁ < β_in)
    (hbδ : β_in ^ (-((L - pExp ρ) / 2)) / ((L - pExp ρ) / 2) < log 2)
    (hK0l : Kl ≤ K₀ / 2) (hK0u : K₀ ≤ Ku)
    {y : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : IsSolIcc (chartField ρ a μ) (chartRegion (max β₀ b₁) Kl Ku) 0 T y)
    (hy0 : y 0 = (β_in, K₀)) :
    ∀ σ ∈ Icc 0 T, K₀ / 2 < (y σ).2 ∧ (y σ).2 ≤ K₀ ∧ β_in ≤ (y σ).1 ∧
      (y σ).1 ≤ β_in * exp σ := by
  have hc := hy.continuousOn
  have hβc : ContinuousOn (fun σ => (y σ).1) (Icc 0 T) := continuous_fst.comp_continuousOn hc
  have hKc : ContinuousOn (fun σ => (y σ).2) (Icc 0 T) := continuous_snd.comp_continuousOn hc
  have hβd : ∀ σ ∈ Ioo 0 T, HasDerivAt (fun σ => (y σ).1)
      ((y σ).1 * chartE ρ a μ 1 (y σ).1 (y σ).2) σ :=
    fun σ hσ => hasDerivAt_prod_fst (hy.hasDerivAt hσ)
  have hKd : ∀ σ ∈ Ioo 0 T, HasDerivAt (fun σ => (y σ).2) (-(1 * μ (y σ).1 * (y σ).2)) σ := by
    intro σ hσ
    refine (hasDerivAt_prod_snd (hy.hasDerivAt hσ)).congr_deriv ?_
    simp [chartField]
  have hβ0 : (y 0).1 = β_in := by rw [hy0]
  have hK0 : (y 0).2 = K₀ := by rw [hy0]
  have hfe := chart_first_exit hρ hreg hthr hβ₀ hc₁ hKl hδ hb hbδ (A := fun _ => (1 : ℝ))
    (β := fun σ => (y σ).1) (K := fun σ => (y σ).2) hT (fun _ _ => one_pos) hβc hKc hβd hKd
    hβ0.ge hK0 hK0l hK0u
  -- the exponential upper bound: `βe^{-σ}` is nonincreasing since `e(1, β, K) ≤ 1`
  have hanti : AntitoneOn (fun σ => (y σ).1 * exp (-σ)) (Icc 0 T) := by
    have hD : ∀ σ ∈ Ioo 0 T, HasDerivAt (fun σ => (y σ).1 * exp (-σ))
        ((y σ).1 * chartE ρ a μ 1 (y σ).1 (y σ).2 * exp (-σ) + (y σ).1 * (exp (-σ) * -1)) σ :=
      fun σ hσ => (hβd σ hσ).mul (hasDerivAt_neg σ).exp
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact hβc.mul (continuous_neg.rexp.continuousOn)
    · rw [interior_Icc]
      exact fun σ hσ => (hD σ hσ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro σ hσ
      rw [(hD σ hσ).deriv]
      have hmem := (hy σ (Ioo_subset_Icc_self hσ)).1
      obtain ⟨-, -, he1, -, -⟩ := chart_point hρ hreg hthr hβ₀ hc₁ hKl one_pos hmem.1.le
        hmem.2.1.le hmem.2.2.le
      have hpos : 0 < (y σ).1 := by linarith [hmem.1, le_max_left β₀ b₁]
      have hex : 0 < exp (-σ) := exp_pos _
      have e1 : (y σ).1 * chartE ρ a μ 1 (y σ).1 (y σ).2 * exp (-σ) + (y σ).1 * (exp (-σ) * -1) =
          (y σ).1 * exp (-σ) * (chartE ρ a μ 1 (y σ).1 (y σ).2 - 1) := by ring
      rw [e1]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  intro σ hσ
  obtain ⟨h1, h2, h3⟩ := hfe σ hσ
  refine ⟨h1, h2, by rw [← hβ0]; exact h3, ?_⟩
  have h4 := hanti ⟨le_rfl, hT⟩ hσ hσ.1
  simp only [neg_zero, exp_zero, mul_one] at h4
  rw [hβ0] at h4
  have hex : 0 < exp (-σ) := exp_pos _
  have e2 : (y σ).1 = (y σ).1 * exp (-σ) * exp σ := by
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [e2]
  exact mul_le_mul_of_nonneg_right h4 (exp_pos σ).le

/-- The growth of `β^p` along the chart: `pβ^pe(1, β, K) ≥ c₁(ρK_l)^p log 3`. -/
lemma chart_rpow_growth {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ} {a μ : ℝ → ℝ}
    (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hKl : 0 < Kl)
    {β K : ℝ} (hβ : max β₀ b₁ ≤ β) (hK1 : Kl ≤ K) (hK2 : K ≤ Ku) :
    c₁ * ((ρ : ℝ) * Kl) ^ pExp ρ * log 3 ≤ pExp ρ * β ^ pExp ρ * chartE ρ a μ 1 β K := by
  obtain ⟨-, -, -, h4, -⟩ := chart_point hρ hreg hthr hβ₀ hc₁ hKl one_pos hβ hK1 hK2
  obtain ⟨ha1, -, -, -⟩ := hreg β (le_trans (le_max_right _ _) hβ)
  have hβ3 : 3 ≤ β := le_trans hβ₀ (le_trans (le_max_left _ _) hβ)
  have hβ0 : 0 < β := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp0 : 0 < pExp ρ := lt_trans one_pos (one_lt_pExp (by linarith))
  have hK : 0 < K := lt_of_lt_of_le hKl hK1
  have hρK : 0 < (ρ : ℝ) * K := by positivity
  have hB : chartB ρ β K = β ^ pExp ρ / ((ρ : ℝ) * K) ^ pExp ρ := by
    unfold chartB; rw [Real.div_rpow hβ0.le hρK.le]
  have hβp : 0 < β ^ pExp ρ := by positivity
  have hρKp : 0 < ((ρ : ℝ) * K) ^ pExp ρ := by positivity
  have hlog3 : 0 < log 3 := Real.log_pos (by norm_num)
  have hlog : log 3 ≤ log β := Real.log_le_log (by norm_num) hβ3
  have ha0 : 0 ≤ a β := le_trans (mul_nonneg hc₁.le (Real.log_nonneg (by linarith))) ha1
  have key : pExp ρ * β ^ pExp ρ * (1 * a β / (pExp ρ * chartB ρ β K)) =
      a β * ((ρ : ℝ) * K) ^ pExp ρ := by
    rw [hB]; field_simp
  have s1 : pExp ρ * β ^ pExp ρ * (1 * a β / (pExp ρ * chartB ρ β K)) ≤
      pExp ρ * β ^ pExp ρ * chartE ρ a μ 1 β K :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have s2 : c₁ * log 3 ≤ a β := le_trans (mul_le_mul_of_nonneg_left hlog hc₁.le) ha1
  have s3 : ((ρ : ℝ) * Kl) ^ pExp ρ ≤ ((ρ : ℝ) * K) ^ pExp ρ :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hK1 (by positivity)) hp0.le
  have s4 : c₁ * log 3 * ((ρ : ℝ) * Kl) ^ pExp ρ ≤ a β * ((ρ : ℝ) * K) ^ pExp ρ :=
    mul_le_mul s2 s3 (by positivity) ha0
  linarith

set_option maxHeartbeats 3200000 in
/-- **Global existence in the variable `σ = ∫A`** (phase factor one): the maximal solution is
global, with `K₀/2 < K ≤ K₀`, `β ≥ β(0)`, `β` nondecreasing and `β → ∞`. -/
theorem chart_global_sigma {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ}
    {a μ : ℝ → ℝ} (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hKl : 0 < Kl)
    (hδ : 0 < (L - pExp ρ) / 2)
    (ha : ContDiffOn ℝ 1 a (Ioi b₁)) (hμ : ContDiffOn ℝ 1 μ (Ioi b₁))
    {β_in K₀ : ℝ} (hb : max β₀ b₁ < β_in)
    (hbδ : β_in ^ (-((L - pExp ρ) / 2)) / ((L - pExp ρ) / 2) < log 2)
    (hK0l : Kl < K₀ / 2) (hK0u : K₀ < Ku) :
    ∃ y : ℝ → ℝ × ℝ, y 0 = (β_in, K₀) ∧
      (∀ T, 0 ≤ T → IsSolIcc (chartField ρ a μ) (chartRegion (max β₀ b₁) Kl Ku) 0 T y) ∧
      (∀ σ, 0 ≤ σ → K₀ / 2 < (y σ).2 ∧ (y σ).2 ≤ K₀ ∧ β_in ≤ (y σ).1) ∧
      MonotoneOn (fun σ => (y σ).1) (Ici 0) ∧
      Tendsto (fun σ => (y σ).1) atTop atTop := by
  set U := chartRegion (max β₀ b₁) Kl Ku with hUdef
  have hU : IsOpen U := isOpen_chartRegion _ _ _
  have hΦ := chartField_locallyLipschitz hρ hreg hthr hβ₀ hKl ha hμ
  have hc3 : 3 ≤ max β₀ b₁ := le_trans hβ₀ (le_max_left _ _)
  have hβin : 0 < β_in := by linarith
  have hK₀ : 0 < K₀ := by linarith
  have hy₀ : ((β_in, K₀) : ℝ × ℝ) ∈ U := ⟨hb, by linarith, hK0u⟩
  obtain ⟨J, y, hJ0, hJge, hJdown, hJopen, hy0, hysol, -, hcont⟩ := ode_maximal hU hΦ hy₀ 0
  have hbd : ∀ T ∈ J, ∀ σ ∈ Icc 0 T, K₀ / 2 < (y σ).2 ∧ (y σ).2 ≤ K₀ ∧ β_in ≤ (y σ).1 ∧
      (y σ).1 ≤ β_in * exp σ := fun T hT =>
    chartSol_bounds hρ hreg hthr hβ₀ hc₁ hKl hδ hb hbδ hK0l.le hK0u.le (hJge T hT)
      (hysol T hT) hy0
  -- every time is reached: the continuation criterion with a compact box
  have hall : ∀ T, 0 ≤ T → T ∈ J := by
    intro T hT
    by_contra hTJ
    have hlt : ∀ s ∈ J, s < T := fun s hs => by
      by_contra h
      exact hTJ (hJdown s hs T hT (not_lt.mp h))
    have hBdd : BddAbove J := ⟨T, fun s hs => (hlt s hs).le⟩
    have hne : J.Nonempty := ⟨0, hJ0⟩
    obtain ⟨s', hs'J, hs'⟩ := hJopen 0 hJ0
    have hs₁pos : 0 < sSup J := lt_of_lt_of_le hs' (le_csSup hBdd hs'J)
    have hIco : Ico 0 (sSup J) ⊆ J := by
      intro s hs
      obtain ⟨s'', hs''J, hs''⟩ := exists_lt_of_lt_csSup hne hs.2
      exact hJdown s'' hs''J s hs.1 hs''.le
    have hC : IsCompact (Icc β_in (β_in * exp (sSup J)) ×ˢ Icc (K₀ / 2) K₀) :=
      isCompact_Icc.prod isCompact_Icc
    have hCU : Icc β_in (β_in * exp (sSup J)) ×ˢ Icc (K₀ / 2) K₀ ⊆ U := by
      intro z hz
      exact ⟨lt_of_lt_of_le hb hz.1.1, lt_of_lt_of_le hK0l hz.2.1, lt_of_le_of_lt hz.2.2 hK0u⟩
    have hin : ∀ s ∈ Ico 0 (sSup J),
        y s ∈ Icc β_in (β_in * exp (sSup J)) ×ˢ Icc (K₀ / 2) K₀ := by
      intro s hs
      obtain ⟨h1, h2, h3, h4⟩ := hbd s (hIco hs) s ⟨hs.1, le_rfl⟩
      refine ⟨⟨h3, h4.trans ?_⟩, ⟨h1.le, h2⟩⟩
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs.2.le) hβin.le
    have hs₁J := hcont (sSup J) hs₁pos hIco _ hC hCU hin
    obtain ⟨s'', hs''J, hs''⟩ := hJopen (sSup J) hs₁J
    exact absurd (le_csSup hBdd hs''J) (not_le.mpr hs'')
  have hsol : ∀ T, 0 ≤ T → IsSolIcc (chartField ρ a μ) U 0 T y := fun T hT => hysol T (hall T hT)
  have hbd' : ∀ σ, 0 ≤ σ → K₀ / 2 < (y σ).2 ∧ (y σ).2 ≤ K₀ ∧ β_in ≤ (y σ).1 := by
    intro σ hσ
    obtain ⟨h1, h2, h3, -⟩ := hbd σ (hall σ hσ) σ ⟨hσ, le_rfl⟩
    exact ⟨h1, h2, h3⟩
  have hdA : ∀ σ, 0 < σ → HasDerivAt y (chartField ρ a μ (y σ)) σ := fun σ hσ =>
    (hsol (σ + 1) (by linarith)).hasDerivAt ⟨hσ, by linarith⟩
  have hdW : ∀ σ, 0 ≤ σ → HasDerivWithinAt y (chartField ρ a μ (y σ)) (Ici 0) σ := fun σ hσ =>
    (hsol (σ + 1) (by linarith)).hasDerivWithinAt_Ici_start ⟨hσ, by linarith⟩
  have hmem : ∀ σ, 0 ≤ σ → y σ ∈ U := fun σ hσ => ((hsol σ hσ) σ ⟨hσ, le_rfl⟩).1
  have hcont1 : ContinuousOn (fun σ => (y σ).1) (Ici 0) := fun σ hσ =>
    (hasDerivWithinAt_prod_fst (hdW σ hσ)).continuousWithinAt
  have hd1 : ∀ σ, 0 < σ → HasDerivAt (fun σ => (y σ).1)
      ((y σ).1 * chartE ρ a μ 1 (y σ).1 (y σ).2) σ := fun σ hσ => hasDerivAt_prod_fst (hdA σ hσ)
  -- monotone
  have hmono : MonotoneOn (fun σ => (y σ).1) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont1 ?_ ?_
    · rw [interior_Ici]
      exact fun σ hσ => (hd1 σ hσ).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro σ hσ
      rw [(hd1 σ hσ).deriv]
      have hm := hmem σ (le_of_lt hσ)
      obtain ⟨he, -, -, -, -⟩ :=
        chart_point hρ hreg hthr hβ₀ hc₁ hKl one_pos hm.1.le hm.2.1.le hm.2.2.le
      have : 0 < (y σ).1 := by linarith [hm.1]
      exact (mul_pos this he).le
  -- growth: `β^p - κσ` is nondecreasing
  set κ := c₁ * ((ρ : ℝ) * Kl) ^ pExp ρ * log 3 with hκ
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp0 : 0 < pExp ρ := lt_trans one_pos (one_lt_pExp (by linarith))
  have hκ0 : 0 < κ := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    positivity
  have hdg : ∀ σ, 0 < σ → HasDerivAt (fun σ => (y σ).1 ^ pExp ρ - κ * σ)
      ((y σ).1 * chartE ρ a μ 1 (y σ).1 (y σ).2 * pExp ρ * (y σ).1 ^ (pExp ρ - 1) - κ * 1) σ := by
    intro σ hσ
    have hm := hmem σ (le_of_lt hσ)
    have hpos : 0 < (y σ).1 := by linarith [hm.1]
    exact ((hd1 σ hσ).rpow_const (Or.inl hpos.ne')).sub ((hasDerivAt_id' σ).const_mul κ)
  have hgrow : MonotoneOn (fun σ => (y σ).1 ^ pExp ρ - κ * σ) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
      exact hcont1.rpow_const fun σ _ => Or.inr hp0.le
    · rw [interior_Ici]
      exact fun σ hσ => (hdg σ hσ).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro σ hσ
      rw [(hdg σ hσ).deriv]
      have hm := hmem σ (le_of_lt hσ)
      have hpos : 0 < (y σ).1 := by linarith [hm.1]
      have hg := chart_rpow_growth hρ hreg hthr hβ₀ hc₁ hKl hm.1.le hm.2.1.le hm.2.2.le
      have e1 : (y σ).1 * chartE ρ a μ 1 (y σ).1 (y σ).2 * pExp ρ * (y σ).1 ^ (pExp ρ - 1) =
          pExp ρ * (y σ).1 ^ pExp ρ * chartE ρ a μ 1 (y σ).1 (y σ).2 := by
        rw [Real.rpow_sub_one hpos.ne']
        field_simp
      rw [e1, mul_one]
      linarith
  have htend : Tendsto (fun σ => (y σ).1) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    set M' := max M 1 with hM'
    rw [eventually_atTop]
    refine ⟨max 0 (M' ^ pExp ρ / κ), fun σ hσ => ?_⟩
    have hσ0 : 0 ≤ σ := le_trans (le_max_left _ _) hσ
    have h1 := hgrow (self_mem_Ici : (0 : ℝ) ∈ Ici 0) (hσ0 : σ ∈ Ici 0) hσ0
    simp only [mul_zero, sub_zero] at h1
    have hy0' : 0 ≤ (y 0).1 ^ pExp ρ := Real.rpow_nonneg (by rw [hy0]; exact hβin.le) _
    have h2 : M' ^ pExp ρ ≤ κ * σ := by
      have := le_trans (le_max_right _ _) hσ
      rw [div_le_iff₀ hκ0] at this
      linarith
    have h3 : M' ^ pExp ρ ≤ (y σ).1 ^ pExp ρ := by linarith
    have hM'0 : 0 ≤ M' := le_trans zero_le_one (le_max_right _ _)
    have hyσ : 0 ≤ (y σ).1 := by linarith [(hmem σ hσ0).1]
    have h4 := (Real.rpow_le_rpow_iff hM'0 hyσ hp0).mp h3
    exact le_trans (le_max_left _ _) h4
  exact ⟨y, hy0, hsol, hbd', hmono, htend⟩

/-- `x⁴e^{-x/c} ≤ (4c)⁴` for `x ≥ 0`. -/
lemma pow_four_mul_exp_neg_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 4 * exp (-(x / c)) ≤ (4 * c) ^ 4 := by
  have h1 : x / (4 * c) ≤ exp (x / (4 * c)) := by
    have := add_one_le_exp (x / (4 * c)); linarith
  have h2 : (x / (4 * c)) ^ 4 ≤ exp (x / (4 * c)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have h3 : exp (x / c) = exp (x / (4 * c)) ^ 4 := by
    have : x / c = x / (4 * c) + x / (4 * c) + x / (4 * c) + x / (4 * c) := by ring
    rw [this, exp_add, exp_add, exp_add]; ring
  have h4 : x ^ 4 = (4 * c) ^ 4 * (x / (4 * c)) ^ 4 := by
    field_simp
  have h5 : exp (x / c) * exp (-(x / c)) = 1 := by rw [← exp_add]; simp
  calc x ^ 4 * exp (-(x / c)) = (4 * c) ^ 4 * ((x / (4 * c)) ^ 4 * exp (-(x / c))) := by
        rw [h4]; ring
    _ ≤ (4 * c) ^ 4 * (exp (x / c) * exp (-(x / c))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (h2.trans h3.symm.le) (exp_pos _).le
    _ = (4 * c) ^ 4 := by rw [h5, mul_one]

set_option maxHeartbeats 1600000 in
/-- **The clock majorant**: `τ_s = A exp(𝒲 - B) ≤ (C/β²)·β_s` with
`C = 2p(8(ρK_u)^p)⁴/c₁`, i.e. `τ + C/β` is nonincreasing along the chart. -/
lemma chart_clock_le {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ} {a μ : ℝ → ℝ}
    (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hKl : 0 < Kl)
    {A β K : ℝ} (hA : 0 < A) (hβ : max β₀ b₁ ≤ β) (hK1 : Kl ≤ K) (hK2 : K ≤ Ku) :
    A * exp (calW β - chartB ρ β K) ≤
      2 * pExp ρ * (8 * ((ρ : ℝ) * Ku) ^ pExp ρ) ^ 4 / c₁ / β ^ 2 *
        (β * chartE ρ a μ A β K) := by
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ3 : 3 ≤ β := le_trans hβ₀ hβ0
  have hβpos : 0 < β := by linarith
  have hlog : 0 < log β := Real.log_pos (by linarith)
  obtain ⟨ha1, -, -, -⟩ := hreg β (le_trans (le_max_right _ _) hβ)
  have ha0 : 0 < a β := lt_of_lt_of_le (by positivity) ha1
  obtain ⟨he0, -, -, h4, -⟩ := chart_point hρ hreg hthr hβ₀ hc₁ hKl hA hβ hK1 hK2
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hp0 : 0 < pExp ρ := by linarith
  have hKu : 0 < Ku := by linarith
  obtain ⟨hB1, -⟩ := chartB_bounds hρ hβpos hKl hK1 hK2
  set p := pExp ρ with hpdef
  set B := chartB ρ β K with hBdef
  set e := chartE ρ a μ A β K with hedef
  set M₂ := ((ρ : ℝ) * Ku) ^ p with hM₂def
  have hM₂ : 0 < M₂ := by positivity
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB1
  have hβp : β ≤ β ^ p := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ β) hp1.le
    rwa [Real.rpow_one] at this
  have hBe : B * exp (-B) ≤ 2 * exp (-(β / (2 * M₂))) := by
    refine (ChartTrajectory.mul_exp_neg_le B).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    have h1 : β / M₂ ≤ B := le_trans (div_le_div_of_nonneg_right hβp hM₂.le) hB1
    have h2 : β / (2 * M₂) = β / M₂ / 2 := by ring
    rw [h2]
    linarith
  have h44 : β ^ 4 * exp (-(β / (2 * M₂))) ≤ (8 * M₂) ^ 4 := by
    have := pow_four_mul_exp_neg_le (by positivity : 0 < 2 * M₂) hβpos.le
    have e8 : (4 * (2 * M₂)) ^ 4 = (8 * M₂) ^ 4 := by ring
    rwa [e8] at this
  have hlogβ : log β ≤ β := by have := Real.log_le_sub_one_of_pos hβpos; linarith
  have hW : exp (calW β - B) = β ^ 2 * log β ^ 2 * exp (-B) := by
    rw [sub_eq_add_neg, exp_add, exp_calW (by linarith)]
  have hAle : A ≤ e * (p * B) / a β := by
    rw [div_le_iff₀ (by positivity)] at h4
    rw [le_div_iff₀ ha0]
    linarith
  have hE : 0 < exp (-(β / (2 * M₂))) := exp_pos _
  have S1 : A * (β ^ 2 * log β ^ 2 * exp (-B)) ≤
      e * (p * B) / a β * (β ^ 2 * log β ^ 2 * exp (-B)) :=
    mul_le_mul_of_nonneg_right hAle (by positivity)
  have S2 : e * (p * B) / a β * (β ^ 2 * log β ^ 2 * exp (-B)) =
      e * p * β ^ 2 * log β ^ 2 * (B * exp (-B)) / a β := by ring
  have S3 : e * p * β ^ 2 * log β ^ 2 * (B * exp (-B)) / a β ≤
      e * p * β ^ 2 * log β ^ 2 * (2 * exp (-(β / (2 * M₂)))) / a β :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBe (by positivity)) ha0.le
  have S4 : e * p * β ^ 2 * log β ^ 2 * (2 * exp (-(β / (2 * M₂)))) / a β ≤
      e * p * β ^ 2 * log β ^ 2 * (2 * exp (-(β / (2 * M₂)))) / (c₁ * log β) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) ha1
  have S5 : e * p * β ^ 2 * log β ^ 2 * (2 * exp (-(β / (2 * M₂)))) / (c₁ * log β) =
      2 * p * e / c₁ * (β ^ 2 * log β * exp (-(β / (2 * M₂)))) := by
    field_simp
  have S6 : β ^ 2 * log β * exp (-(β / (2 * M₂))) ≤ β ^ 2 * β * exp (-(β / (2 * M₂))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogβ (by positivity)) hE.le
  have S7 : β ^ 2 * β * exp (-(β / (2 * M₂))) =
      (β ^ 4 * exp (-(β / (2 * M₂)))) / β := by
    field_simp
  have S8 : (β ^ 4 * exp (-(β / (2 * M₂)))) / β ≤ (8 * M₂) ^ 4 / β :=
    div_le_div_of_nonneg_right h44 hβpos.le
  have hk0 : 0 ≤ 2 * p * e / c₁ := by positivity
  have S9 : 2 * p * e / c₁ * ((8 * M₂) ^ 4 / β) =
      2 * p * (8 * M₂) ^ 4 / c₁ / β ^ 2 * (β * e) := by
    field_simp
  rw [hW]
  calc A * (β ^ 2 * log β ^ 2 * exp (-B))
      ≤ e * p * β ^ 2 * log β ^ 2 * (2 * exp (-(β / (2 * M₂)))) / (c₁ * log β) := by
        rw [S2] at S1; linarith
    _ = 2 * p * e / c₁ * (β ^ 2 * log β * exp (-(β / (2 * M₂)))) := S5
    _ ≤ 2 * p * e / c₁ * ((8 * M₂) ^ 4 / β) := by
        apply mul_le_mul_of_nonneg_left _ hk0
        rw [← S7] at S8
        linarith
    _ = 2 * p * (8 * M₂) ^ 4 / c₁ / β ^ 2 * (β * e) := S9

/-- **The global conclusions of Lemma `fimiv7:chart`** for the phase factor `A` from `(β_in, K₀)` at
`s₀`: a solution of `β_s = βe(A, β, K)`, `K_s = -AμK` on `[s₀, ∞)` (right derivatives) with
`K₀/2 < K ≤ K₀` and `β ≥ β_in`; it is the only solution on every `[s₀, T]`; `β → ∞` exactly when
`∫_{s₀}^∞ A = ∞`; and every clock `τ_s = A exp(𝒲 - B)` has a finite limit. -/
def ChartGlobalSol (ρ : ℕ) (a μ A : ℝ → ℝ) (s₀ β_in K₀ : ℝ) : Prop :=
  ∃ β K : ℝ → ℝ, β s₀ = β_in ∧ K s₀ = K₀ ∧
    (∀ s ≥ s₀, HasDerivWithinAt β (β s * chartE ρ a μ (A s) (β s) (K s)) (Ici s₀) s ∧
      HasDerivWithinAt K (-(A s * μ (β s) * K s)) (Ici s₀) s ∧
      K₀ / 2 < K s ∧ K s ≤ K₀ ∧ β_in ≤ β s) ∧
    (∀ (T : ℝ) (β' K' : ℝ → ℝ), s₀ ≤ T → β' s₀ = β_in → K' s₀ = K₀ →
      (∀ s ∈ Icc s₀ T,
        HasDerivWithinAt β' (β' s * chartE ρ a μ (A s) (β' s) (K' s)) (Icc s₀ T) s ∧
        HasDerivWithinAt K' (-(A s * μ (β' s) * K' s)) (Icc s₀ T) s) →
      ∀ s ∈ Icc s₀ T, β' s = β s ∧ K' s = K s) ∧
    (Tendsto β atTop atTop ↔ Tendsto (fun s => ∫ t in s₀..s, A t) atTop atTop) ∧
    (∀ τ : ℝ → ℝ, (∀ s ≥ s₀, HasDerivWithinAt τ
        (A s * exp (calW (β s) - chartB ρ (β s) (K s))) (Ici s₀) s) →
      ∃ τinf : ℝ, Tendsto τ atTop (𝓝 τinf))

set_option maxHeartbeats 6400000 in
/-- **Global existence for a prescribed positive phase factor** (Lemma `fimiv7:chart`): with
`σ(s) = ∫_{s₀}^s A`, the solution is `(β, K)(s) = (β̃, K̃)(σ(s))` for the global solution of the
equations with phase factor one (`chart_global_sigma`). -/
theorem chart_global {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {b₁ : ℝ} {a μ : ℝ → ℝ}
    (hreg : ChartRegime L c₁ c₂ KN k b₁ a μ) {β₀ Kl Ku : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hKl : 0 < Kl)
    (hδ : 0 < (L - pExp ρ) / 2)
    (ha : ContDiffOn ℝ 1 a (Ioi b₁)) (hμ : ContDiffOn ℝ 1 μ (Ioi b₁))
    {β_in K₀ : ℝ} (hb : max β₀ b₁ < β_in)
    (hbδ : β_in ^ (-((L - pExp ρ) / 2)) / ((L - pExp ρ) / 2) < log 2)
    (hK0l : Kl < K₀ / 2) (hK0u : K₀ < Ku)
    {A : ℝ → ℝ} {s₀ : ℝ} (hAc : ContinuousOn A (Ici s₀)) (hA : ∀ s ≥ s₀, 0 < A s) :
    ChartGlobalSol ρ a μ A s₀ β_in K₀ := by
  obtain ⟨y, hy0, hysol, hybd, hymono, hytend⟩ :=
    chart_global_sigma hρ hreg hthr hβ₀ hc₁ hKl hδ ha hμ hb hbδ hK0l hK0u
  set U := chartRegion (max β₀ b₁) Kl Ku with hUdef
  have hΦ := chartField_locallyLipschitz hρ hreg hthr hβ₀ hKl ha hμ
  have hc3 : 3 ≤ max β₀ b₁ := le_trans hβ₀ (le_max_left _ _)
  have hβin : 0 < β_in := by linarith
  -- the time change `σ = ∫ A`
  set A' : ℝ → ℝ := fun t => A (max t s₀) with hA'def
  have hA'c : Continuous A' :=
    hAc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t s₀)
  have hA'pos : ∀ t, 0 < A' t := fun t => hA _ (le_max_right t s₀)
  have hA'eq : ∀ t ≥ s₀, A' t = A t := fun t ht => by simp only [hA'def, max_eq_left ht]
  set σ : ℝ → ℝ := fun s => ∫ t in s₀..s, A' t with hσdef
  have hσd : ∀ s, HasDerivAt σ (A' s) s := fun s =>
    (hA'c.integral_hasStrictDerivAt s₀ s).hasDerivAt
  have hσ0 : σ s₀ = 0 := intervalIntegral.integral_same
  have hσmono : Monotone σ :=
    (strictMono_of_deriv_pos (fun s => by rw [(hσd s).deriv]; exact hA'pos s)).monotone
  have hσnn : ∀ s ≥ s₀, 0 ≤ σ s := fun s hs => by rw [← hσ0]; exact hσmono hs
  have hmem : ∀ u, 0 ≤ u → y u ∈ U := fun u hu => ((hysol u hu) u ⟨hu, le_rfl⟩).1
  have hyd : ∀ u, 0 ≤ u → HasDerivWithinAt y (chartField ρ a μ (y u)) (Ici 0) u := fun u hu =>
    (hysol (u + 1) (by linarith)).hasDerivWithinAt_Ici_start ⟨hu, by linarith⟩
  have hmaps : MapsTo σ (Ici s₀) (Ici 0) := fun s hs => hσnn s hs
  have hcomp : ∀ s ≥ s₀, HasDerivWithinAt (fun s => y (σ s))
      (A s • chartField ρ a μ (y (σ s))) (Ici s₀) s := by
    intro s hs
    have h := (hyd (σ s) (hσnn s hs)).scomp s (hσd s).hasDerivWithinAt hmaps
    rw [hA'eq s hs] at h
    exact h
  have hβW : ∀ s ≥ s₀, HasDerivWithinAt (fun s => (y (σ s)).1)
      ((y (σ s)).1 * chartE ρ a μ (A s) (y (σ s)).1 (y (σ s)).2) (Ici s₀) s := by
    intro s hs
    refine (hasDerivWithinAt_prod_fst (hcomp s hs)).congr_deriv ?_
    rw [chartE_eq_mul ρ a μ (A s)]
    simp only [chartField, Prod.smul_fst, smul_eq_mul]
    ring
  have hKW : ∀ s ≥ s₀, HasDerivWithinAt (fun s => (y (σ s)).2)
      (-(A s * μ (y (σ s)).1 * (y (σ s)).2)) (Ici s₀) s := by
    intro s hs
    refine (hasDerivWithinAt_prod_snd (hcomp s hs)).congr_deriv ?_
    simp only [chartField, Prod.smul_snd, smul_eq_mul]
    ring
  have hinit : y (σ s₀) = (β_in, K₀) := by rw [hσ0, hy0]
  refine ⟨fun s => (y (σ s)).1, fun s => (y (σ s)).2, by simp only [hinit],
    by simp only [hinit], ?_, ?_, ?_, ?_⟩
  · -- the derivatives and the bounds
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hybd (σ s) (hσnn s hs)
    exact ⟨hβW s hs, hKW s hs, h1, h2, h3⟩
  · -- uniqueness: the first-exit argument keeps any solution in the chart region
    intro T β' K' hT hβ'0 hK'0 hsol'
    have hA_T : ∀ s ∈ Icc s₀ T, 0 < A s := fun s hs => hA s hs.1
    have hβ'c : ContinuousOn β' (Icc s₀ T) := fun s hs => (hsol' s hs).1.continuousWithinAt
    have hK'c : ContinuousOn K' (Icc s₀ T) := fun s hs => (hsol' s hs).2.continuousWithinAt
    have hβ'd : ∀ s ∈ Ioo s₀ T, HasDerivAt β' (β' s * chartE ρ a μ (A s) (β' s) (K' s)) s :=
      fun s hs => (hsol' s (Ioo_subset_Icc_self hs)).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hK'd : ∀ s ∈ Ioo s₀ T, HasDerivAt K' (-(A s * μ (β' s) * K' s)) s :=
      fun s hs => (hsol' s (Ioo_subset_Icc_self hs)).2.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hfe := chart_first_exit hρ hreg hthr hβ₀ hc₁ hKl hδ hb hbδ hT hA_T hβ'c hK'c hβ'd hK'd
      hβ'0.ge hK'0 hK0l.le hK0u.le
    have hfU : ∀ s ∈ Icc s₀ T, ((β' s, K' s) : ℝ × ℝ) ∈ U := by
      intro s hs
      obtain ⟨h1, h2, h3⟩ := hfe s hs
      exact ⟨lt_of_lt_of_le hb (hβ'0 ▸ h3), lt_trans hK0l h1, lt_of_le_of_lt h2 hK0u⟩
    have hfd : ∀ s ∈ Icc s₀ T, HasDerivWithinAt (fun s => ((β' s, K' s) : ℝ × ℝ))
        (A s • chartField ρ a μ (β' s, K' s)) (Icc s₀ T) s := by
      intro s hs
      refine ((hsol' s hs).1.prodMk (hsol' s hs).2).congr_deriv ?_
      refine Prod.ext ?_ ?_
      · simp only [chartField, Prod.smul_fst, smul_eq_mul]
        rw [chartE_eq_mul ρ a μ (A s)]
        ring
      · simp only [chartField, Prod.smul_snd, smul_eq_mul]
        ring
    have hfc : ContinuousOn (fun s => ((β' s, K' s) : ℝ × ℝ)) (Icc s₀ T) :=
      fun s hs => (hfd s hs).continuousWithinAt
    have hgc : ContinuousOn (fun s => y (σ s)) (Icc s₀ T) :=
      fun s hs => ((hcomp s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
    set C := (fun s => ((β' s, K' s) : ℝ × ℝ)) '' Icc s₀ T ∪ (fun s => y (σ s)) '' Icc s₀ T
      with hCdef
    have hC : IsCompact C := (isCompact_Icc.image_of_continuousOn hfc).union
      (isCompact_Icc.image_of_continuousOn hgc)
    have hCU : C ⊆ U := by
      rintro z (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact hfU s hs
      · exact hmem (σ s) (hσnn s hs.1)
    obtain ⟨Lc, hL⟩ := (hΦ.mono hCU).exists_lipschitzOnWith_of_compact hC
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hAc.mono (Icc_subset_Ici_self :
      Icc s₀ T ⊆ Ici s₀))
    have hv : ∀ t ∈ Ico s₀ T, LipschitzOnWith (Real.toNNReal M * Lc)
        ((fun t z => A t • chartField ρ a μ z) t) C :=
      fun t ht => lipschitzOnWith_smul_of_norm_le hL (hM t (Ico_subset_Icc_self ht))
    have hinit' : ((β' s₀, K' s₀) : ℝ × ℝ) = y (σ s₀) := by rw [hinit, hβ'0, hK'0]
    have heq := ODE_solution_unique_of_mem_Icc_right
      (v := fun t z => A t • chartField ρ a μ z) (s := fun _ => C) hv hfc
      (fun t ht => (hfd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2,
          fun z hz => ⟨ht.1.trans hz.2, le_of_lt hz.1⟩⟩))
      (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hgc
      (fun t ht => (hcomp t ht.1).mono (Ici_subset_Ici.mpr ht.1))
      (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) hinit'
    intro s hs
    have h := heq hs
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · -- `β → ∞ ⟺ ∫A = ∞`
    have hint_eq : ∀ s ≥ s₀, (∫ t in s₀..s, A t) = σ s := by
      intro s hs
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hs] at ht
      exact (hA'eq t ht.1).symm
    have hev : (fun s => ∫ t in s₀..s, A t) =ᶠ[atTop] σ := by
      filter_upwards [eventually_ge_atTop s₀] with s hs using hint_eq s hs
    rw [tendsto_congr' hev]
    constructor
    · intro hβt
      by_contra hσt
      have hbdd : BddAbove (range σ) := by
        by_contra h
        exact hσt (tendsto_atTop_atTop_of_monotone' hσmono h)
      obtain ⟨S, hS⟩ := hbdd
      have hS0 : 0 ≤ S := le_trans (hσnn s₀ le_rfl) (hS ⟨s₀, rfl⟩)
      obtain ⟨s, hs1, hs2⟩ :=
        ((hβt.eventually_gt_atTop (y S).1).and (eventually_ge_atTop s₀)).exists
      have h1 : (y (σ s)).1 ≤ (y S).1 :=
        hymono (hσnn s hs2 : σ s ∈ Ici 0) (hS0 : S ∈ Ici 0) (hS ⟨s, rfl⟩)
      linarith
    · intro hσt
      exact hytend.comp hσt
  · -- the clock has a finite limit
    intro τ hτ
    set Cc := 2 * pExp ρ * (8 * ((ρ : ℝ) * Ku) ^ pExp ρ) ^ 4 / c₁ with hCc
    have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    have hp0 : 0 < pExp ρ := lt_trans one_pos (one_lt_pExp (by linarith))
    have hKu : 0 < Ku := by linarith
    have hCc0 : 0 ≤ Cc := by positivity
    have hβpos : ∀ s ≥ s₀, 0 < (y (σ s)).1 := fun s hs => by
      linarith [(hmem (σ s) (hσnn s hs)).1]
    have hβd : ∀ s > s₀, HasDerivAt (fun s => (y (σ s)).1)
        ((y (σ s)).1 * chartE ρ a μ (A s) (y (σ s)).1 (y (σ s)).2) s :=
      fun s hs => (hβW s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have hτd : ∀ s > s₀, HasDerivAt τ
        (A s * exp (calW ((y (σ s)).1) - chartB ρ (y (σ s)).1 (y (σ s)).2)) s :=
      fun s hs => (hτ s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have hτc : ContinuousOn τ (Ici s₀) := fun s hs => (hτ s hs).continuousWithinAt
    have hβc : ContinuousOn (fun s => (y (σ s)).1) (Ici s₀) :=
      fun s hs => (hβW s hs).continuousWithinAt
    have hτmono : MonotoneOn τ (Ici s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici s₀) hτc ?_ ?_
      · rw [interior_Ici]
        exact fun s hs => (hτd s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro s hs
        rw [(hτd s hs).deriv]
        exact (mul_pos (hA s (le_of_lt hs)) (exp_pos _)).le
    have hFd : ∀ s > s₀, HasDerivAt (fun s => τ s + Cc * ((y (σ s)).1)⁻¹)
        (A s * exp (calW ((y (σ s)).1) - chartB ρ (y (σ s)).1 (y (σ s)).2) +
          Cc * (-((y (σ s)).1 * chartE ρ a μ (A s) (y (σ s)).1 (y (σ s)).2) /
            (y (σ s)).1 ^ 2)) s := by
      intro s hs
      have hinv : HasDerivAt (fun s => ((y (σ s)).1)⁻¹)
          (-((y (σ s)).1 * chartE ρ a μ (A s) (y (σ s)).1 (y (σ s)).2) / (y (σ s)).1 ^ 2) s :=
        (hβd s hs).inv (hβpos s hs.le).ne'
      exact (hτd s hs).add (hinv.const_mul Cc)
    have hanti : AntitoneOn (fun s => τ s + Cc * ((y (σ s)).1)⁻¹) (Ici s₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici s₀) ?_ ?_ ?_
      · exact hτc.add (continuousOn_const.mul (hβc.inv₀ fun s hs => (hβpos s hs).ne'))
      · rw [interior_Ici]
        exact fun s hs => (hFd s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro s hs
        rw [(hFd s hs).deriv]
        have hm := hmem (σ s) (hσnn s hs.le)
        have hcl := chart_clock_le hρ hreg hthr hβ₀ hc₁ hKl (hA s hs.le) hm.1.le hm.2.1.le
          hm.2.2.le
        have e1 : Cc * (-((y (σ s)).1 * chartE ρ a μ (A s) (y (σ s)).1 (y (σ s)).2) /
            (y (σ s)).1 ^ 2) = -(Cc / (y (σ s)).1 ^ 2 *
              ((y (σ s)).1 * chartE ρ a μ (A s) (y (σ s)).1 (y (σ s)).2)) := by ring
        rw [e1]
        linarith
    have hτm : Monotone (fun s => τ (max s s₀)) := fun s s' hss' =>
      hτmono (le_max_right s s₀ : max s s₀ ∈ Ici s₀) (le_max_right s' s₀ : max s' s₀ ∈ Ici s₀)
        (max_le_max hss' le_rfl)
    have hbdd : BddAbove (range fun s => τ (max s s₀)) := by
      refine ⟨τ s₀ + Cc * β_in⁻¹, ?_⟩
      rintro _ ⟨s, rfl⟩
      have hs : s₀ ≤ max s s₀ := le_max_right s s₀
      have h1 := hanti (self_mem_Ici : s₀ ∈ Ici s₀) (hs : max s s₀ ∈ Ici s₀) hs
      simp only [hinit] at h1
      have h2 : 0 ≤ Cc * ((y (σ (max s s₀))).1)⁻¹ :=
        mul_nonneg hCc0 (inv_nonneg.mpr (hβpos _ hs).le)
      simp only
      linarith
    refine ⟨⨆ s, τ (max s s₀), (tendsto_atTop_ciSup hτm hbdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop s₀] with s hs
    simp only [max_eq_left hs]

end Global

/-! ### The statement of Lemma `fimiv7:chart` -/

section Stated

/-- The thresholds for a `K`-interval hold on every subinterval. -/
lemma ChartThr.mono {ρ : ℕ} {L c₁ c₂ KN : ℝ} {k : ℕ} {β₀ Kl Ku Kl' Ku' : ℝ}
    (h : ChartThr ρ L c₁ c₂ KN k β₀ Kl Ku) (hl : Kl ≤ Kl') (hu : Ku' ≤ Ku) :
    ChartThr ρ L c₁ c₂ KN k β₀ Kl' Ku' :=
  fun β hβ a μ K h1 h2 h3 h4 h5 h6 => h β hβ a μ K h1 h2 h3 h4 (hl.trans h5) (h6.trans hu)

/-- **The pointwise conclusions of Lemma `fimiv7:chart`** at `(β, a, μ, K)` with phase factor `A`,
`e = A(2a - pBμ)/(pB - 𝒲̇)`: `pB ≠ 𝒲̇`; `(fimiv7:speedbounds)` `Aa/(pB) ≤ e ≤ 4Aa/(pB)` and
`|e/(2Aa/(pB)) - 1| ≤ 2(pBμ/a + 𝒲̇/(pB))`; `e > 0` and `e ≍ aβ^{-p}` (with the constants
`A(ρK₁)^p/p`, `4A(ρK₂)^p/p`); `(fimiv7:Kbeta)` `Aμ/e = μ(pB - 𝒲̇)/(2a - pBμ) ≤ pBμ/a`, and
`pBμ/a ≤ β^{-δ}`, `δ = (L - p)/2`; `(fimiv7:clock)` `τ_s/β_s = β(log β)²e^{-B}(pB - 𝒲̇)/(2a - pBμ)
≤ Cβ^{p+1}(log β)e^{-cβ^p}` with `C = p/(c₁(ρK₁)^p)`, `c = (ρK₂)^{-p}`. -/
def ChartPointStated (ρ : ℕ) (L c₁ K₁ K₂ β a μ K A : ℝ) : Prop :=
  pExp ρ * chartB ρ β K ≠ calWdot β ∧
  A * a / (pExp ρ * chartB ρ β K) ≤ chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) ∧
  chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) ≤ 4 * A * a / (pExp ρ * chartB ρ β K) ∧
  |chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) / (2 * A * a / (pExp ρ * chartB ρ β K))
      - 1| ≤ 2 * (pExp ρ * chartB ρ β K * μ / a + calWdot β / (pExp ρ * chartB ρ β K)) ∧
  0 < chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) ∧
  A * ((ρ : ℝ) * K₁) ^ pExp ρ / pExp ρ * a * β ^ (-pExp ρ) ≤
    chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) ∧
  chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) ≤
    4 * A * ((ρ : ℝ) * K₂) ^ pExp ρ / pExp ρ * a * β ^ (-pExp ρ) ∧
  A * μ / chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β) =
    μ * (pExp ρ * chartB ρ β K - calWdot β) / (2 * a - pExp ρ * chartB ρ β K * μ) ∧
  μ * (pExp ρ * chartB ρ β K - calWdot β) / (2 * a - pExp ρ * chartB ρ β K * μ) ≤
    pExp ρ * chartB ρ β K * μ / a ∧
  pExp ρ * chartB ρ β K * μ / a ≤ β ^ (-((L - pExp ρ) / 2)) ∧
  A * exp (calW β - chartB ρ β K) / (β * chartSpeed A a (pExp ρ * chartB ρ β K) μ (calWdot β)) =
    β * log β ^ 2 * exp (-chartB ρ β K) * (pExp ρ * chartB ρ β K - calWdot β) /
      (2 * a - pExp ρ * chartB ρ β K * μ) ∧
  β * log β ^ 2 * exp (-chartB ρ β K) * (pExp ρ * chartB ρ β K - calWdot β) /
      (2 * a - pExp ρ * chartB ρ β K * μ) ≤
    pExp ρ / (c₁ * ((ρ : ℝ) * K₁) ^ pExp ρ) * β ^ (pExp ρ + 1) * log β *
      exp (-(β ^ pExp ρ / ((ρ : ℝ) * K₂) ^ pExp ρ))

set_option maxHeartbeats 1600000 in
/-- The pointwise conclusions hold beyond the threshold. -/
lemma chart_point_stated {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} {k : ℕ} {β₀ K₁ K₂ : ℝ}
    (hthr : ChartThr ρ L c₁ c₂ KN k β₀ K₁ K₂) (hβ₀ : 3 ≤ β₀) (hc₁ : 0 < c₁) (hK₁ : 0 < K₁)
    {β a μ K A : ℝ} (hβ : β₀ ≤ β) (ha1 : c₁ * log β ≤ a) (ha2 : a ≤ c₂ * log β) (hμ0 : 0 < μ)
    (hμ : μ ≤ KN * (1 + a) ^ k * β ^ (-L)) (hK1 : K₁ ≤ K) (hK2 : K ≤ K₂) (hA : 0 < A) :
    ChartPointStated ρ L c₁ K₁ K₂ β a μ K A := by
  unfold ChartPointStated
  obtain ⟨t1, t2, t3, -⟩ := hthr β hβ a μ K ha1 ha2 hμ0.le hμ hK1 hK2
  have hβ3 : 3 ≤ β := le_trans hβ₀ hβ
  have hβpos : 0 < β := by linarith
  have hlog : 0 < log β := Real.log_pos (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hp0 : 0 < pExp ρ := by linarith
  have hK₂ : 0 < K₂ := by linarith
  obtain ⟨hB1, hB2⟩ := chartB_bounds hρ hβpos hK₁ hK1 hK2
  set p := pExp ρ with hpdef
  set B := chartB ρ β K with hBdef
  set M₁ := ((ρ : ℝ) * K₁) ^ p with hM₁def
  set M₂ := ((ρ : ℝ) * K₂) ^ p with hM₂def
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  have hβp : 0 < β ^ p := by positivity
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB1
  have hpB : 0 < p * B := mul_pos hp0 hB0
  have hWd0 : 0 < calWdot β := calWdot_pos (by linarith)
  obtain ⟨s1, s2⟩ := chart_speed_bounds hA ha0 hpB hμ0.le t1 hWd0.le t2
  obtain ⟨k1, k2⟩ := chart_Kbeta hA ha0 hpB hμ0.le t1 hWd0.le t2
  have hrel := chart_speed_rel hA ha0 hpB hμ0.le t1 hWd0.le t2
  have hD : 0 < p * B - calWdot β := by linarith
  have hN : 0 < 2 * a - p * B * μ := by linarith
  have hclock := chart_clock_identity (B := B) (by linarith : (1 : ℝ) < β) hA hD hN
  set e := chartSpeed A a (p * B) μ (calWdot β) with hedef
  have he0 : 0 < e := lt_of_lt_of_le (by positivity) s1
  have hneg : β ^ (-p) = (β ^ p)⁻¹ := Real.rpow_neg hβpos.le p
  have l1 : A * M₁ / p * a * β ^ (-p) ≤ A * a / (p * B) := by
    rw [hneg]
    have h1 : A * M₁ / p * a * (β ^ p)⁻¹ = A * a / (p * (β ^ p / M₁)) := by
      field_simp
    rw [h1]
    exact div_le_div_of_nonneg_left (by positivity) hpB (mul_le_mul_of_nonneg_left hB2 hp0.le)
  have u1 : 4 * A * a / (p * B) ≤ 4 * A * M₂ / p * a * β ^ (-p) := by
    rw [hneg]
    have h1 : 4 * A * M₂ / p * a * (β ^ p)⁻¹ = 4 * A * a / (p * (β ^ p / M₂)) := by
      field_simp
    rw [h1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hB1 hp0.le)
  have c1 : (p * B - calWdot β) / (2 * a - p * B * μ) ≤ p * B / a := by
    rw [div_le_div_iff₀ hN ha0]
    have g1 : (p * B - calWdot β) * a ≤ p * B * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha0.le
    have g2 : p * B * a ≤ p * B * (2 * a - p * B * μ) :=
      mul_le_mul_of_nonneg_left (by linarith) hpB.le
    linarith
  have c2 : p * B / a ≤ p * (β ^ p / M₁) / (c₁ * log β) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB2 hp0.le) (by positivity) ha1
  have c3 : exp (-B) ≤ exp (-(β ^ p / M₂)) := exp_le_exp.mpr (by linarith)
  have c4 : β * log β ^ 2 * exp (-B) * (p * B - calWdot β) / (2 * a - p * B * μ) =
      β * log β ^ 2 * exp (-B) * ((p * B - calWdot β) / (2 * a - p * B * μ)) := by ring
  have hX0 : 0 ≤ β * log β ^ 2 * exp (-B) := by positivity
  have c5 : β * log β ^ 2 * exp (-B) * (p * (β ^ p / M₁) / (c₁ * log β)) =
      p / (c₁ * M₁) * (β ^ p * β) * log β * exp (-B) := by
    field_simp
  have c6 : β ^ (p + 1) = β ^ p * β := Real.rpow_add_one hβpos.ne' p
  have c7 : 0 ≤ p / (c₁ * M₁) * (β ^ p * β) * log β := by positivity
  refine ⟨(sub_pos.mp hD).ne', s1, s2, hrel, he0, l1.trans s1, s2.trans u1, k1, k2, t3, hclock, ?_⟩
  rw [c4, c6]
  calc β * log β ^ 2 * exp (-B) * ((p * B - calWdot β) / (2 * a - p * B * μ))
      ≤ β * log β ^ 2 * exp (-B) * (p * B / a) := mul_le_mul_of_nonneg_left c1 hX0
    _ ≤ β * log β ^ 2 * exp (-B) * (p * (β ^ p / M₁) / (c₁ * log β)) :=
        mul_le_mul_of_nonneg_left c2 hX0
    _ = p / (c₁ * M₁) * (β ^ p * β) * log β * exp (-B) := c5
    _ ≤ p / (c₁ * M₁) * (β ^ p * β) * log β * exp (-(β ^ p / M₂)) :=
        mul_le_mul_of_nonneg_left c3 c7

/-- The tail of the majorant of `(fimiv7:Kbeta)` against `d log β`:
`∫_b^∞ β^{-δ} dβ/β = b^{-δ}/δ`. -/
lemma chart_tail_integral {δ : ℝ} (hδ : 0 < δ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi b, x ^ (-δ - 1) = b ^ (-δ) / δ := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hb]
  have : -δ - 1 + 1 = -δ := by ring
  rw [this, neg_div_neg_eq]

/-- **Lemma `fimiv7:chart`, as stated** (the asymptotic and global parts; the exact identities
`(fimiv7:speed)` are `chart_speed_identity`). Let `1 < p < L` (`ρ ≥ 2`), `a ≍ log β`
(`c₁ log β ≤ a ≤ c₂ log β`), `0 < μ ≤ N(a)β^{-L}` with `N(a) = K_N(1 + a)^k`, and let `[K₁, K₂]`
be the compact range of `K`. There is a threshold `b` depending only on these data such that:

1. for `β ≥ b`, `K ∈ [K₁, K₂]` and every phase factor `A > 0`, the pointwise conclusions
   `ChartPointStated` hold: `(fimiv7:speedbounds)` with its relative form, `e > 0`, `e ≍ aβ^{-p}`,
   `(fimiv7:Kbeta)` with `pBμ/a ≤ β^{-δ}` (`δ = (L - p)/2`), and `(fimiv7:clock)`;
2. the integral of that majorant over `[b', ∞)` against `d log β` is `b'^{-δ}/δ`, which tends to
   zero as `b' → ∞`;
3. (first exit) for coefficients `a(β)`, `μ(β)` in the regime beyond `b₁`, every solution of the
   parameter system on an existence interval `[s₀, t]` with positive phase factor, starting beyond
   `max b b₁` with `K(s₀) = K₀`, `K₁ ≤ K₀/2`, `K₀ ≤ K₂`, satisfies `K₀/2 < K ≤ K₀`;
4. (global) if moreover `a`, `μ` are `C¹`, then for every positive continuous phase factor `A` on
   `[s₀, ∞)` (in particular every positive bounded `C¹` one) the parameter system has a unique
   global solution, `β → ∞` exactly when `∫_{s₀}^∞ A = ∞`, and every clock `τ_s = A exp(𝒲 - B)` has
   a finite limit (`ChartGlobalSol`). -/
theorem fimiv7_chart_stated {ρ : ℕ} (hρ : 2 ≤ ρ) {L c₁ c₂ KN : ℝ} (k : ℕ) (hL : pExp ρ < L)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hKN : 0 ≤ KN) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₁₂ : K₁ ≤ K₂) :
    ∃ b : ℝ, 3 ≤ b ∧
      (∀ β ≥ b, ∀ a μ K A : ℝ, c₁ * log β ≤ a → a ≤ c₂ * log β → 0 < μ →
        μ ≤ KN * (1 + a) ^ k * β ^ (-L) → K₁ ≤ K → K ≤ K₂ → 0 < A →
        ChartPointStated ρ L c₁ K₁ K₂ β a μ K A) ∧
      (∀ b' > 0, ∫ x in Ioi b', x ^ (-((L - pExp ρ) / 2) - 1) =
          b' ^ (-((L - pExp ρ) / 2)) / ((L - pExp ρ) / 2)) ∧
      Tendsto (fun b' : ℝ => b' ^ (-((L - pExp ρ) / 2)) / ((L - pExp ρ) / 2)) atTop (𝓝 0) ∧
      (∀ (a μ : ℝ → ℝ) (b₁ : ℝ), ChartRegime L c₁ c₂ KN k b₁ a μ →
        (∀ (A β K : ℝ → ℝ) (s₀ t K₀ : ℝ), s₀ ≤ t → (∀ s ∈ Icc s₀ t, 0 < A s) →
            ContinuousOn β (Icc s₀ t) → ContinuousOn K (Icc s₀ t) →
            (∀ s ∈ Ioo s₀ t, HasDerivAt β (β s * chartE ρ a μ (A s) (β s) (K s)) s) →
            (∀ s ∈ Ioo s₀ t, HasDerivAt K (-(A s * μ (β s) * K s)) s) →
            max b b₁ < β s₀ → K s₀ = K₀ → K₁ ≤ K₀ / 2 → K₀ ≤ K₂ →
            ∀ s ∈ Icc s₀ t, K₀ / 2 < K s ∧ K s ≤ K₀ ∧ β s₀ ≤ β s) ∧
        (ContDiffOn ℝ 1 a (Ioi b₁) → ContDiffOn ℝ 1 μ (Ioi b₁) →
          ∀ (A : ℝ → ℝ) (s₀ β_in K₀ : ℝ), ContinuousOn A (Ici s₀) → (∀ s ≥ s₀, 0 < A s) →
            max b b₁ < β_in → K₁ ≤ K₀ / 2 → K₀ ≤ K₂ → ChartGlobalSol ρ a μ A s₀ β_in K₀)) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hK₂ : 0 < K₂ := by linarith
  set δ := (L - pExp ρ) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨β₀, hβ₀, hthr0⟩ := chart_threshold hρ k hL hc₁ hc₁₂ hKN (K₁ := K₁ / 2)
    (K₂ := 2 * K₂) (by positivity) (by linarith)
  have hthr : ChartThr ρ L c₁ c₂ KN k β₀ (K₁ / 2) (2 * K₂) := hthr0
  have hthr' : ChartThr ρ L c₁ c₂ KN k β₀ K₁ K₂ := hthr.mono (by linarith) (by linarith)
  have htend : Tendsto (fun b' : ℝ => b' ^ (-δ) / δ) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).div_const δ
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (Real.log_pos one_lt_two)))
  set b := max β₀ b₂ with hbdef
  have hβ₀b : β₀ ≤ b := le_max_left _ _
  have hβδ : ∀ x, b ≤ x → x ^ (-δ) / δ < log 2 := fun x hx =>
    hb₂ x (le_trans (le_max_right _ _) hx)
  refine ⟨b, le_trans hβ₀ hβ₀b, ?_, ?_, htend, ?_⟩
  · intro β hβ a μ K A ha1 ha2 hμ0 hμ hK1 hK2 hA
    exact chart_point_stated hρ hthr' hβ₀ hc₁ hK₁ (le_trans hβ₀b hβ) ha1 ha2 hμ0 hμ hK1 hK2 hA
  · intro b' hb'
    exact chart_tail_integral hδ hb'
  · intro a μ b₁ hreg
    have hKl : (0 : ℝ) < K₁ / 2 := by positivity
    refine ⟨?_, ?_⟩
    · intro A β K s₀ t K₀ hst hA hβc hKc hβd hKd hβ0 hK0 hK0l hK0u
      have hb' : max β₀ b₁ < β s₀ := lt_of_le_of_lt (max_le_max hβ₀b le_rfl) hβ0
      exact chart_first_exit hρ hreg hthr hβ₀ hc₁ hKl hδ hb'
        (hβδ _ (le_trans (le_max_left _ _) hβ0.le)) hst hA hβc hKc hβd hKd le_rfl hK0
        (by linarith) (by linarith)
    · intro ha hμ A s₀ β_in K₀ hAc hA hβin hK0l hK0u
      have hb' : max β₀ b₁ < β_in := lt_of_le_of_lt (max_le_max hβ₀b le_rfl) hβin
      exact chart_global hρ hreg hthr hβ₀ hc₁ hKl hδ ha hμ hb'
        (hβδ _ (le_trans (le_max_left _ _) hβin.le)) (by linarith) (by linarith) hAc hA

end Stated

end ThermoBlowup
