/-
# The chart: exact speed, fuel normalization and the finite clock (Lemma `fimiv7:chart`)

Notation of the paper (Part "The perturbation equation", Lemma `fimiv7:chart`):
`q = ρ Θ^{ρ-1}`, `B = Θ^ρ`, `β = K q`, `𝒲 = 2 log β + 2 log log β`, `𝒲̇ = 2 + 2/log β`,
`p = ρ/(ρ-1)`. The chart identities are
`e = β_s/β`, `q_s/q = e + Aμ`, `B_s - 𝒲_s = 2aA`.

We formalize:
* `chart_speed_identity` : the chart identities imply
  `e (pB - 𝒲̇) = A (2a - pBμ)` and `K_s = -AμK` (equation `fimiv7:speed`);
* `chart_speed_bounds`   : `Aa/(pB) ≤ e ≤ 4Aa/(pB)` (equation `fimiv7:speedbounds`);
* `chart_Kbeta`          : `-dlog K/dlog β = μ(pB-𝒲̇)/(2a-pBμ) ≤ pBμ/a` (`fimiv7:Kbeta`);
* `chart_clock_identity` : `dτ/dβ = β (log β)² e^{-B} (pB-𝒲̇)/(2a-pBμ)` (`fimiv7:clock`);
* `ChartTrajectory.tendsto_beta` and `ChartTrajectory.tendsto_tau` : along a global chart
  trajectory satisfying the a priori bounds of Lemma `rc9:tubeimplies` (a), `β(s) → ∞` and the
  physical time `τ(s)` increases to a **finite** limit (Step 5 of the proof of `rc9:main`).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ThermoBlowup.Parameters

open Real Set Filter Topology

namespace ThermoBlowup

/-- `𝒲(β) = 2 log β + 2 log log β`. -/
noncomputable def calW (β : ℝ) : ℝ := 2 * log β + 2 * log (log β)

/-- `𝒲̇(β) = β ∂β 𝒲(β) = 2 + 2 / log β`. -/
noncomputable def calWdot (β : ℝ) : ℝ := 2 + 2 / log β

lemma calWdot_pos {β : ℝ} (hβ : 1 < β) : 0 < calWdot β := by
  unfold calWdot
  have := log_pos hβ
  positivity

lemma exp_calW {β : ℝ} (hβ : 1 < β) : exp (calW β) = β ^ 2 * (log β) ^ 2 := by
  have h1 : 0 < β := by linarith
  have h2 : 0 < log β := log_pos hβ
  have e1 : exp (2 * log β) = β ^ 2 := by rw [two_mul, exp_add, exp_log h1]; ring
  have e2 : exp (2 * log (log β)) = (log β) ^ 2 := by rw [two_mul, exp_add, exp_log h2]; ring
  rw [calW, exp_add, e1, e2]

/-- The chain rule for `𝒲 ∘ β`: `𝒲_s = 𝒲̇ · β_s/β`. -/
lemma hasDerivAt_calW {β : ℝ → ℝ} {β' s : ℝ} (hβ : HasDerivAt β β' s) (h1 : 1 < β s) :
    HasDerivAt (fun t => calW (β t)) (calWdot (β s) * (β' / β s)) s := by
  have hb0 : β s ≠ 0 := by linarith
  have hl : 0 < log (β s) := log_pos h1
  have h2 : HasDerivAt (fun t => log (β t)) (β' / β s) s := hβ.log hb0
  have h3 : HasDerivAt (fun t => log (log (β t))) ((β' / β s) / log (β s)) s :=
    h2.log hl.ne'
  have h4 := (h2.const_mul 2).fun_add (h3.const_mul 2)
  convert h4 using 1
  · funext t; rfl
  · unfold calWdot
    field_simp

/-! ### The exact speed formula -/

/-- **Lemma `fimiv7:chart`, equation `fimiv7:speed`.** Let `q = ρΘ^{ρ-1}`, `B = Θ^ρ`, `β = Kq`
with `Θ > 0`, `β > 1`, `ρ ≥ 2`. If the chart identities hold at time `s`, i.e.
`β_s = e β`, `q_s = (e + Aμ) q` and `(B - 𝒲(β))_s = 2aA`, then
`e (pB - 𝒲̇) = A (2a - pBμ)` and `K_s = -AμK`. -/
theorem chart_speed_identity {ρ : ℕ} (hρ : 2 ≤ ρ) {Θ K : ℝ → ℝ} {s Θ' K' e A μ a : ℝ}
    (hΘ : HasDerivAt Θ Θ' s) (hK : HasDerivAt K K' s) (hΘpos : 0 < Θ s)
    (hβ1 : 1 < K s * ((ρ : ℝ) * Θ s ^ (ρ - 1)))
    (h_e : HasDerivAt (fun t => K t * ((ρ : ℝ) * Θ t ^ (ρ - 1)))
      (e * (K s * ((ρ : ℝ) * Θ s ^ (ρ - 1)))) s)
    (h_q : HasDerivAt (fun t => (ρ : ℝ) * Θ t ^ (ρ - 1)) ((e + A * μ) * ((ρ : ℝ) * Θ s ^ (ρ - 1))) s)
    (h_B : HasDerivAt (fun t => Θ t ^ ρ - calW (K t * ((ρ : ℝ) * Θ t ^ (ρ - 1)))) (2 * a * A) s) :
    e * (pExp ρ * Θ s ^ ρ - calWdot (K s * ((ρ : ℝ) * Θ s ^ (ρ - 1)))) =
      A * (2 * a - pExp ρ * Θ s ^ ρ * μ) ∧ K' = -(A * μ * K s) := by
  obtain ⟨n, rfl⟩ : ∃ n, ρ = n + 2 := ⟨ρ - 2, by omega⟩
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub] at hβ1 h_e h_q h_B ⊢
  set θ := Θ s with hθ
  set β₀ := K s * (((n + 2 : ℕ) : ℝ) * θ ^ (n + 1)) with hβ₀
  have hρR : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  -- the actual derivative of `q`
  have hq_act : HasDerivAt (fun t => ((n + 2 : ℕ) : ℝ) * Θ t ^ (n + 1))
      (((n + 2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * θ ^ n * Θ')) s := by
    have := (hΘ.fun_pow (n + 1)).const_mul (((n + 2 : ℕ) : ℝ))
    simpa using this
  have hq_eq := h_q.unique hq_act
  -- hence `(ρ - 1) Θ' = (e + Aμ) Θ`
  have hθn : 0 < θ ^ n := pow_pos hΘpos n
  have hΘ'eq : ((n : ℝ) + 1) * Θ' = (e + A * μ) * θ := by
    have h1 : ((n : ℝ) + 2) * θ ^ n * (((n : ℝ) + 1) * Θ' - (e + A * μ) * θ) = 0 := by
      rw [hρR] at hq_eq
      push_cast at hq_eq
      rw [pow_succ] at hq_eq
      linear_combination -hq_eq
    have h2 : ((n : ℝ) + 2) * θ ^ n ≠ 0 := by positivity
    have := (mul_eq_zero.mp h1).resolve_left h2
    linarith
  -- the actual derivative of `β = K q`
  have hβ_act := hK.fun_mul hq_act
  have hβ_eq := h_e.unique hβ_act
  -- the actual derivative of `B - 𝒲(β)`
  have hB_act : HasDerivAt (fun t => Θ t ^ (n + 2) - calW (K t * (((n + 2 : ℕ) : ℝ) * Θ t ^ (n + 1))))
      (((n + 2 : ℕ) : ℝ) * θ ^ (n + 1) * Θ' - calWdot β₀ * ((e * β₀) / β₀)) s := by
    have h1 : HasDerivAt (fun t => Θ t ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * θ ^ (n + 1) * Θ') s := by
      simpa using hΘ.fun_pow (n + 2)
    have h2 := hasDerivAt_calW h_e hβ1
    exact h1.fun_sub h2
  have hB_eq := h_B.unique hB_act
  have hβ₀pos : 0 < β₀ := by linarith
  have hdiv : (e * β₀) / β₀ = e := by field_simp
  rw [hdiv] at hB_eq
  -- `p B = ρ Θ^ρ/(ρ-1)`
  have hp : pExp ((n + 2 : ℕ) : ℝ) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
    unfold pExp; rw [hρR]; ring
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · rw [hp]
    -- from `hB_eq`: `ρ θ^{ρ-1} Θ' - 𝒲̇ e = 2 a A`, and `(ρ-1) Θ' = (e + Aμ) θ`
    rw [hρR] at hB_eq
    have key : ((n : ℝ) + 2) * θ ^ (n + 1) * Θ' * ((n : ℝ) + 1) =
        ((n : ℝ) + 2) * θ ^ (n + 2) * (e + A * μ) := by
      rw [pow_succ θ (n + 1)]
      linear_combination ((n : ℝ) + 2) * θ ^ (n + 1) * hΘ'eq
    have hmain : e * (((n : ℝ) + 2) * θ ^ (n + 2) - calWdot β₀ * ((n : ℝ) + 1)) =
        A * (2 * a * ((n : ℝ) + 1) - ((n : ℝ) + 2) * θ ^ (n + 2) * μ) := by
      linear_combination (-((n : ℝ) + 1)) * hB_eq - key
    field_simp
    linear_combination hmain
  · -- from `hβ_eq`: `e K q = K' q + K q'`, and `q' = (e + Aμ) q`
    have hq0 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) * θ ^ (n + 1) := by positivity
    have h1 : (K' + A * μ * K s) * (((n + 2 : ℕ) : ℝ) * θ ^ (n + 1)) = 0 := by
      have := hβ_eq
      rw [← hq_eq] at this
      linear_combination -this
    have := (mul_eq_zero.mp h1).resolve_right hq0.ne'
    linarith

/-! ### Speed bounds, the `K`–`β` relation and the clock -/

/-- The chart velocity `e = A (2a - pBμ)/(pB - 𝒲̇)`. -/
noncomputable def chartSpeed (A a pB μ Wd : ℝ) : ℝ := A * (2 * a - pB * μ) / (pB - Wd)

/-- **Equation `fimiv7:speedbounds`.** If `pBμ ≤ a` and `0 ≤ 𝒲̇ ≤ pB/2`, then
`Aa/(pB) ≤ e ≤ 4Aa/(pB)`. -/
theorem chart_speed_bounds {A a pB μ Wd : ℝ} (hA : 0 < A) (ha : 0 < a) (hpB : 0 < pB)
    (hμ : 0 ≤ μ) (hsmall : pB * μ ≤ a) (hWd : 0 ≤ Wd) (hWd2 : 2 * Wd ≤ pB) :
    A * a / pB ≤ chartSpeed A a pB μ Wd ∧ chartSpeed A a pB μ Wd ≤ 4 * A * a / pB := by
  unfold chartSpeed
  have hD : 0 < pB - Wd := by linarith
  have hN1 : a ≤ 2 * a - pB * μ := by linarith
  have hN2 : 2 * a - pB * μ ≤ 2 * a := by nlinarith
  constructor
  · rw [div_le_div_iff₀ hpB hD]
    have : A * a * (pB - Wd) ≤ A * a * pB := by
      have : 0 ≤ A * a := by positivity
      nlinarith
    have : A * a * pB ≤ A * (2 * a - pB * μ) * pB := by
      have : 0 ≤ A * pB := by positivity
      nlinarith
    linarith
  · rw [div_le_div_iff₀ hD hpB]
    have h1 : A * (2 * a - pB * μ) * pB ≤ A * (2 * a) * pB := by
      have : 0 ≤ A * pB := by positivity
      nlinarith
    have h2 : A * (2 * a) * pB ≤ 4 * A * a * (pB - Wd) := by
      have : 0 ≤ A * a := by positivity
      nlinarith
    linarith

/-- **Equation `fimiv7:Kbeta`.** With `e = A(2a - pBμ)/(pB - 𝒲̇)` and `K_s/K = -Aμ`,
`-d log K / d log β = (Aμ)/e = μ (pB - 𝒲̇)/(2a - pBμ) ≤ pBμ/a`. -/
theorem chart_Kbeta {A a pB μ Wd : ℝ} (hA : 0 < A) (ha : 0 < a) (hpB : 0 < pB)
    (hμ : 0 ≤ μ) (hsmall : pB * μ ≤ a) (hWd : 0 ≤ Wd) (hWd2 : 2 * Wd ≤ pB) :
    A * μ / chartSpeed A a pB μ Wd = μ * (pB - Wd) / (2 * a - pB * μ) ∧
      μ * (pB - Wd) / (2 * a - pB * μ) ≤ pB * μ / a := by
  have hD : 0 < pB - Wd := by linarith
  have hN : 0 < 2 * a - pB * μ := by linarith
  constructor
  · unfold chartSpeed
    field_simp
  · rw [div_le_div_iff₀ hN ha]
    have h1 : μ * (pB - Wd) * a ≤ μ * pB * a := by
      have : 0 ≤ μ * a := by positivity
      nlinarith
    have h2 : μ * pB * a ≤ pB * μ * (2 * a - pB * μ) := by
      have : 0 ≤ pB * μ := by positivity
      nlinarith
    linarith

/-- **Equation `fimiv7:clock`.** If `τ_s = A exp(𝒲 - B)` and `β_s = β e` with
`e = A(2a-pBμ)/(pB-𝒲̇)`, then `dτ/dβ = τ_s/β_s = β (log β)² e^{-B} (pB-𝒲̇)/(2a-pBμ)`;
the phase factor `A` cancels. -/
theorem chart_clock_identity {β A a B pB μ Wd : ℝ} (hβ : 1 < β) (hA : 0 < A)
    (hD : 0 < pB - Wd) (hN : 0 < 2 * a - pB * μ) :
    (A * exp (calW β - B)) / (β * chartSpeed A a pB μ Wd) =
      β * (log β) ^ 2 * exp (-B) * (pB - Wd) / (2 * a - pB * μ) := by
  unfold chartSpeed
  rw [sub_eq_add_neg, exp_add, exp_calW hβ]
  have : 0 < β := by linarith
  field_simp

/-! ### A global chart trajectory: `β → ∞` and the finite clock -/

/-- `B = (β/(ρK))^p`. -/
noncomputable def chartB (ρ : ℕ) (β K : ℝ) : ℝ := (β / (ρ * K)) ^ pExp ρ

/-- A global solution of the parameter system of the chart (Proposition `rc9:chart`,
velocities `Φ_β = βe`, `Φ_τ = λ² = A exp(𝒲 - B)`) on `[s₀, ∞)`, together with the a priori
information available on the tube: `A = e^{2h} ∈ [1/2, 2]` and `K ∈ (K₀/2, K₀]`
(Lemma `rc9:tubeimplies` (a)), `μ ≥ 0`, a positive lower bound for `a ≍ log β`, and the two
smallness conditions `pBμ ≤ a`, `pB ≥ 2𝒲̇` defining `β_ch` (Section `rc9:local`). -/
structure ChartTrajectory (ρ : ℕ) (s₀ : ℝ) (β K A a μ τ : ℝ → ℝ) (K₀ a₀ : ℝ) : Prop where
  two_le_rho : 2 ≤ ρ
  K₀_pos : 0 < K₀
  a₀_pos : 0 < a₀
  cont_β : ContinuousOn β (Ici s₀)
  cont_τ : ContinuousOn τ (Ici s₀)
  deriv_β : ∀ s > s₀, HasDerivAt β
    (β s * chartSpeed (A s) (a s) (pExp ρ * chartB ρ (β s) (K s)) (μ s) (calWdot (β s))) s
  deriv_τ : ∀ s > s₀, HasDerivAt τ (A s * exp (calW (β s) - chartB ρ (β s) (K s))) s
  β_gt_one : ∀ s ≥ s₀, 1 < β s
  A_bounds : ∀ s ≥ s₀, 1 / 2 ≤ A s ∧ A s ≤ 2
  K_bounds : ∀ s ≥ s₀, K₀ / 2 < K s ∧ K s ≤ K₀
  μ_nonneg : ∀ s ≥ s₀, 0 ≤ μ s
  a_lower : ∀ s ≥ s₀, a₀ ≤ a s
  small_μ : ∀ s ≥ s₀, pExp ρ * chartB ρ (β s) (K s) * μ s ≤ a s
  small_W : ∀ s ≥ s₀, 2 * calWdot (β s) ≤ pExp ρ * chartB ρ (β s) (K s)

namespace ChartTrajectory

variable {ρ : ℕ} {s₀ : ℝ} {β K A a μ τ : ℝ → ℝ} {K₀ a₀ : ℝ}

lemma rho_gt_one (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) : (1 : ℝ) < ρ := by
  have := h.two_le_rho
  have : (2 : ℝ) ≤ ρ := by exact_mod_cast this
  linarith

lemma p_gt_one (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) : 1 < pExp ρ :=
  one_lt_pExp h.rho_gt_one

lemma K_pos (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) {s : ℝ} (hs : s₀ ≤ s) : 0 < K s := by
  have := (h.K_bounds s hs).1
  have := h.K₀_pos
  linarith

lemma B_pos (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) {s : ℝ} (hs : s₀ ≤ s) :
    0 < chartB ρ (β s) (K s) := by
  unfold chartB
  have hβ : 0 < β s := by linarith [h.β_gt_one s hs]
  have hK := h.K_pos hs
  have hρ : (0 : ℝ) < ρ := by linarith [h.rho_gt_one]
  positivity

/-- The speed lower bound `e ≥ Aa/(pB)` along the trajectory. -/
lemma speed_lower (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) {s : ℝ} (hs : s₀ ≤ s) :
    A s * a s / (pExp ρ * chartB ρ (β s) (K s)) ≤
      chartSpeed (A s) (a s) (pExp ρ * chartB ρ (β s) (K s)) (μ s) (calWdot (β s)) := by
  have hA : 0 < A s := by linarith [(h.A_bounds s hs).1]
  have ha : 0 < a s := lt_of_lt_of_le h.a₀_pos (h.a_lower s hs)
  have hpB : 0 < pExp ρ * chartB ρ (β s) (K s) :=
    mul_pos (by linarith [h.p_gt_one]) (h.B_pos hs)
  exact (chart_speed_bounds hA ha hpB (h.μ_nonneg s hs) (h.small_μ s hs)
    (calWdot_pos (h.β_gt_one s hs)).le (h.small_W s hs)).1

lemma speed_pos (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) {s : ℝ} (hs : s₀ ≤ s) :
    0 < chartSpeed (A s) (a s) (pExp ρ * chartB ρ (β s) (K s)) (μ s) (calWdot (β s)) := by
  have hA : 0 < A s := by linarith [(h.A_bounds s hs).1]
  have ha : 0 < a s := lt_of_lt_of_le h.a₀_pos (h.a_lower s hs)
  have hpB : 0 < pExp ρ * chartB ρ (β s) (K s) :=
    mul_pos (by linarith [h.p_gt_one]) (h.B_pos hs)
  exact lt_of_lt_of_le (by positivity) (h.speed_lower hs)

/-- `β` is strictly increasing on `[s₀, ∞)`. -/
lemma strictMonoOn_beta (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) :
    StrictMonoOn β (Ici s₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici s₀) h.cont_β ?_
  intro s hs
  rw [interior_Ici] at hs
  rw [(h.deriv_β s hs).deriv]
  exact mul_pos (by linarith [h.β_gt_one s (le_of_lt hs)]) (h.speed_pos (le_of_lt hs))

/-- `(β^p)_s ≥ c₁ > 0`, with `c₁ = a₀ (ρK₀/2)^p / 2`. -/
lemma rpow_beta_deriv_lower (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) {s : ℝ} (hs : s₀ < s) :
    HasDerivAt (fun t => β t ^ pExp ρ)
      (pExp ρ * β s ^ (pExp ρ - 1) *
        (β s * chartSpeed (A s) (a s) (pExp ρ * chartB ρ (β s) (K s)) (μ s) (calWdot (β s)))) s ∧
    a₀ * ((ρ : ℝ) * K₀ / 2) ^ pExp ρ / 2 ≤
      pExp ρ * β s ^ (pExp ρ - 1) *
        (β s * chartSpeed (A s) (a s) (pExp ρ * chartB ρ (β s) (K s)) (μ s) (calWdot (β s))) := by
  have hs' : s₀ ≤ s := le_of_lt hs
  have hβ : 0 < β s := by linarith [h.β_gt_one s hs']
  have hp := h.p_gt_one
  have hp0 : 0 < pExp ρ := by linarith
  have hK := h.K_pos hs'
  have hρ : (0 : ℝ) < ρ := by linarith [h.rho_gt_one]
  refine ⟨((h.deriv_β s hs).rpow_const (p := pExp ρ) (Or.inl hβ.ne')).congr_deriv (by ring), ?_⟩
  set e := chartSpeed (A s) (a s) (pExp ρ * chartB ρ (β s) (K s)) (μ s) (calWdot (β s))
  have hel := h.speed_lower hs'
  -- `p β^{p-1} β e = p β^p e ≥ p β^p A a/(pB) = A a (ρK)^p`
  have hB : chartB ρ (β s) (K s) = β s ^ pExp ρ / ((ρ : ℝ) * K s) ^ pExp ρ := by
    unfold chartB
    rw [div_rpow hβ.le (by positivity)]
  have hBpos := h.B_pos hs'
  have hβp : β s ^ (pExp ρ - 1) * β s = β s ^ pExp ρ := by
    rw [rpow_sub_one hβ.ne']; field_simp
  have hA : 1 / 2 ≤ A s := (h.A_bounds s hs').1
  have ha : a₀ ≤ a s := h.a_lower s hs'
  have hKb : K₀ / 2 < K s := (h.K_bounds s hs').1
  calc a₀ * ((ρ : ℝ) * K₀ / 2) ^ pExp ρ / 2
      ≤ A s * a s * ((ρ : ℝ) * K s) ^ pExp ρ := by
        have h1 : ((ρ : ℝ) * K₀ / 2) ^ pExp ρ ≤ ((ρ : ℝ) * K s) ^ pExp ρ := by
          apply rpow_le_rpow (by have := h.K₀_pos; positivity) _ hp0.le
          have : (ρ : ℝ) * (K₀ / 2) ≤ ρ * K s := mul_le_mul_of_nonneg_left hKb.le hρ.le
          linarith
        have h2 : 0 ≤ ((ρ : ℝ) * K₀ / 2) ^ pExp ρ := by
          have := h.K₀_pos; positivity
        have h3 : a₀ / 2 ≤ A s * a s := by
          have := h.a₀_pos; nlinarith
        calc a₀ * ((ρ : ℝ) * K₀ / 2) ^ pExp ρ / 2 = (a₀ / 2) * ((ρ : ℝ) * K₀ / 2) ^ pExp ρ := by ring
          _ ≤ (A s * a s) * ((ρ : ℝ) * K s) ^ pExp ρ :=
              mul_le_mul h3 h1 h2 (by have := h.a₀_pos; nlinarith)
    _ = pExp ρ * β s ^ pExp ρ * (A s * a s / (pExp ρ * chartB ρ (β s) (K s))) := by
        rw [hB]
        have : 0 < β s ^ pExp ρ := by positivity
        have : 0 < ((ρ : ℝ) * K s) ^ pExp ρ := by positivity
        field_simp
    _ ≤ pExp ρ * β s ^ pExp ρ * e := by
        apply mul_le_mul_of_nonneg_left hel
        positivity
    _ = pExp ρ * β s ^ (pExp ρ - 1) * (β s * e) := by
        rw [← hβp]; ring

/-- **`β(s) → ∞`** along a global chart trajectory. -/
theorem tendsto_beta (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) :
    Tendsto β atTop atTop := by
  set c₁ := a₀ * ((ρ : ℝ) * K₀ / 2) ^ pExp ρ / 2 with hc₁
  have hc₁pos : 0 < c₁ := by
    have := h.K₀_pos; have := h.a₀_pos
    have hρ : (0 : ℝ) < ρ := by linarith [h.rho_gt_one]
    positivity
  have hp0 : 0 < pExp ρ := by linarith [h.p_gt_one]
  -- `β^p - c₁ s` is monotone on `[s₀, ∞)`
  have hmono : MonotoneOn (fun t => β t ^ pExp ρ - c₁ * t) (Ici s₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s₀) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
      refine h.cont_β.rpow_const fun t ht => Or.inr hp0.le
    · intro t ht
      rw [interior_Ici] at ht
      exact (((h.rpow_beta_deriv_lower ht).1).fun_sub ((hasDerivAt_id' t).const_mul c₁)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨hd, hl⟩ := h.rpow_beta_deriv_lower ht
      rw [(hd.fun_sub ((hasDerivAt_id' t).const_mul c₁)).deriv]
      simp only [mul_one]
      linarith
  have hlow : ∀ s ≥ s₀, β s₀ ^ pExp ρ + c₁ * (s - s₀) ≤ β s ^ pExp ρ := by
    intro s hs
    have := hmono self_mem_Ici hs hs
    simp only at this
    linarith
  -- conclude
  rw [tendsto_atTop]
  intro M
  have hβ0 : 0 < β s₀ := by linarith [h.β_gt_one s₀ le_rfl]
  have hM' : ∀ᶠ s in atTop, (max M 1) ^ pExp ρ ≤ β s₀ ^ pExp ρ + c₁ * (s - s₀) := by
    have : Tendsto (fun s => β s₀ ^ pExp ρ + c₁ * (s - s₀)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ⟨s₀ + (b - β s₀ ^ pExp ρ) / c₁, fun s hs => ?_⟩
      have h1 : (b - β s₀ ^ pExp ρ) / c₁ ≤ s - s₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hc₁pos.le
      rw [mul_div_cancel₀ _ hc₁pos.ne'] at h2
      linarith
    exact this.eventually_ge_atTop _
  filter_upwards [hM', eventually_ge_atTop s₀] with s hs hs₀
  have h1 : (max M 1) ^ pExp ρ ≤ β s ^ pExp ρ := le_trans hs (hlow s hs₀)
  have hβs : 0 < β s := by linarith [h.β_gt_one s hs₀]
  have h2 : max M 1 ≤ β s :=
    (rpow_le_rpow_iff (by positivity) hβs.le hp0).mp h1
  exact le_trans (le_max_left _ _) h2

/-- An elementary asymptotic comparison: for `p > 1`,
`C b (log b)² exp(-(b/κ)^p/2) ≤ exp(-b)` for all large `b`. -/
lemma eventually_clock_majorant_le {C κ p : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hp : 1 < p) :
    ∀ᶠ b in atTop, C * b * (log b) ^ 2 * exp (-((b / κ) ^ p) / 2) ≤ exp (-b) := by
  -- `(b/κ)^p ≥ 6 b` eventually
  have h1 : ∀ᶠ b in atTop, 6 * b ≤ (b / κ) ^ p := by
    have ht : Tendsto (fun b : ℝ => b ^ (p - 1)) atTop atTop := tendsto_rpow_atTop (by linarith)
    filter_upwards [ht.eventually_ge_atTop (6 * κ ^ p), eventually_gt_atTop 0] with b hb hb0
    rw [div_rpow hb0.le hκ.le]
    have hκp : 0 < κ ^ p := by positivity
    rw [le_div_iff₀ hκp]
    have : b ^ p = b ^ (p - 1) * b := by
      rw [rpow_sub_one hb0.ne']; field_simp
    rw [this]
    nlinarith
  -- `C b³ e^{-b} ≤ 1` eventually
  have h2 : ∀ᶠ b in atTop, C * (b ^ 3 * exp (-b)) ≤ 1 := by
    have ht := tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have : Tendsto (fun b : ℝ => C * (b ^ 3 * exp (-b))) atTop (𝓝 0) := by
      simpa using ht.const_mul C
    exact this.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with b hb1 hb2 hb
  have hlog0 : 0 ≤ log b := log_nonneg hb
  have hlog : log b ≤ b := by linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ) < b)]
  have hlog2 : (log b) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  have hexp : exp (-((b / κ) ^ p) / 2) ≤ exp (-(3 * b)) := by
    apply exp_le_exp.mpr; linarith
  have hb0 : 0 ≤ b := by linarith
  calc C * b * (log b) ^ 2 * exp (-((b / κ) ^ p) / 2)
      ≤ C * b * b ^ 2 * exp (-(3 * b)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlog2 (by positivity)) hexp (by positivity)
          (by positivity)
    _ = C * (b ^ 3 * exp (-b)) * exp (-b) * exp (-b) := by
        rw [show -(3 * b) = -b + -b + -b by ring, exp_add, exp_add]; ring
    _ ≤ 1 * exp (-b) * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hb2 (by positivity))
          (exp_le_one_iff.mpr (by linarith)) (by positivity) (by positivity)
    _ = exp (-b) := by ring

/-- `x e^{-x} ≤ 2 e^{-x/2}`. -/
lemma mul_exp_neg_le (x : ℝ) : x * exp (-x) ≤ 2 * exp (-x / 2) := by
  have h1 : x / 2 + 1 ≤ exp (x / 2) := add_one_le_exp _
  have h2 : exp (-x) = exp (-x / 2) * exp (-x / 2) := by rw [← exp_add]; ring_nf
  have h3 : exp (x / 2) * exp (-x / 2) = 1 := by
    rw [← exp_add, show x / 2 + -x / 2 = 0 by ring, exp_zero]
  have h4 : 0 < exp (-x / 2) := exp_pos _
  rw [h2]
  nlinarith

/-- The pointwise clock bound `τ_s ≤ β_s · G(β)` with
`G(b) = (2p/a₀) b (log b)² exp(-(b/(ρK₀))^p/2)`. -/
lemma tau_deriv_le (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) {s : ℝ} (hs : s₀ ≤ s) :
    A s * exp (calW (β s) - chartB ρ (β s) (K s)) ≤
      (β s * chartSpeed (A s) (a s) (pExp ρ * chartB ρ (β s) (K s)) (μ s) (calWdot (β s))) *
        ((2 * pExp ρ / a₀) * β s * (log (β s)) ^ 2 *
          exp (-((β s / ((ρ : ℝ) * K₀)) ^ pExp ρ) / 2)) := by
  set B := chartB ρ (β s) (K s) with hBdef
  set e := chartSpeed (A s) (a s) (pExp ρ * B) (μ s) (calWdot (β s))
  have hβ1 := h.β_gt_one s hs
  have hβ : 0 < β s := by linarith
  have hA : 0 < A s := by linarith [(h.A_bounds s hs).1]
  have ha : 0 < a s := lt_of_lt_of_le h.a₀_pos (h.a_lower s hs)
  have hp := h.p_gt_one
  have hp0 : 0 < pExp ρ := by linarith
  have hB : 0 < B := h.B_pos hs
  have hel : A s * a s / (pExp ρ * B) ≤ e := h.speed_lower hs
  -- `A ≤ e p B / a`
  have hAle : A s ≤ e * (pExp ρ * B) / a s := by
    rw [div_le_iff₀ (by positivity)] at hel
    rw [le_div_iff₀ ha]
    linarith
  -- `B ≥ (β/(ρK₀))^p`
  have hρ : (0 : ℝ) < ρ := by linarith [h.rho_gt_one]
  have hK := h.K_pos hs
  have hBlow : (β s / ((ρ : ℝ) * K₀)) ^ pExp ρ ≤ B := by
    rw [hBdef]; unfold chartB
    apply rpow_le_rpow (by have := h.K₀_pos; positivity) _ hp0.le
    apply div_le_div_of_nonneg_left hβ.le (by positivity)
    exact mul_le_mul_of_nonneg_left (h.K_bounds s hs).2 hρ.le
  have hBe : B * exp (-B) ≤ 2 * exp (-((β s / ((ρ : ℝ) * K₀)) ^ pExp ρ) / 2) := by
    refine le_trans (mul_exp_neg_le B) ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr; linarith
  have hlog : 0 ≤ log (β s) := (log_pos hβ1).le
  have he : 0 < e := h.speed_pos hs
  rw [sub_eq_add_neg, exp_add, exp_calW hβ1]
  calc A s * (β s ^ 2 * log (β s) ^ 2 * exp (-B))
      ≤ (e * (pExp ρ * B) / a s) * (β s ^ 2 * log (β s) ^ 2 * exp (-B)) :=
        mul_le_mul_of_nonneg_right hAle (by positivity)
    _ = (β s * e) * ((pExp ρ / a s) * β s * log (β s) ^ 2 * (B * exp (-B))) := by
        field_simp
    _ ≤ (β s * e) * ((pExp ρ / a s) * β s * log (β s) ^ 2 *
          (2 * exp (-((β s / ((ρ : ℝ) * K₀)) ^ pExp ρ) / 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left hBe (by positivity)
    _ ≤ (β s * e) * ((2 * pExp ρ / a₀) * β s * log (β s) ^ 2 *
          exp (-((β s / ((ρ : ℝ) * K₀)) ^ pExp ρ) / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : pExp ρ / a s ≤ pExp ρ / a₀ :=
          div_le_div_of_nonneg_left hp0.le h.a₀_pos (h.a_lower s hs)
        have h2 : 0 ≤ β s * log (β s) ^ 2 * exp (-((β s / ((ρ : ℝ) * K₀)) ^ pExp ρ) / 2) := by
          positivity
        set E := exp (-((β s / ((ρ : ℝ) * K₀)) ^ pExp ρ) / 2)
        have h3 : pExp ρ / a s * β s * log (β s) ^ 2 * (2 * E) =
            (pExp ρ / a s * 2) * (β s * log (β s) ^ 2 * E) := by ring
        have h4 : 2 * pExp ρ / a₀ * β s * log (β s) ^ 2 * E =
            (pExp ρ / a₀ * 2) * (β s * log (β s) ^ 2 * E) := by ring
        rw [h3, h4]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) h2

/-- `τ` is strictly increasing on `[s₀, ∞)`. -/
lemma strictMonoOn_tau (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) :
    StrictMonoOn τ (Ici s₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici s₀) h.cont_τ ?_
  intro s hs
  rw [interior_Ici] at hs
  rw [(h.deriv_τ s hs).deriv]
  exact mul_pos (by linarith [(h.A_bounds s (le_of_lt hs)).1]) (exp_pos _)

/-- **The physical clock is finite** (Lemma `fimiv7:chart`, last assertion; Step 5 of the proof
of `rc9:main`): `τ(s)` increases to a finite limit `τinf`, with `τ(s) < τinf` for all `s ≥ s₀`. -/
theorem tendsto_tau (h : ChartTrajectory ρ s₀ β K A a μ τ K₀ a₀) :
    ∃ τinf : ℝ, Tendsto τ atTop (𝓝 τinf) ∧ ∀ s ≥ s₀, τ s < τinf := by
  have hp := h.p_gt_one
  have hρ : (0 : ℝ) < ρ := by linarith [h.rho_gt_one]
  have hC : 0 < 2 * pExp ρ / a₀ := by have := h.a₀_pos; positivity
  have hκ : 0 < (ρ : ℝ) * K₀ := by have := h.K₀_pos; positivity
  -- choose `b₁` beyond which the majorant is below `e^{-b}`, and `s₁` with `β ≥ b₁` after it
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (eventually_clock_majorant_le hC hκ hp)
  obtain ⟨s₁', hs₁'⟩ := eventually_atTop.mp (h.tendsto_beta.eventually_ge_atTop b₁)
  set s₁ := max s₁' s₀ with hs₁
  have hs₁₀ : s₀ ≤ s₁ := le_max_right _ _
  -- `τ + e^{-β}` is nonincreasing on `[s₁, ∞)`
  have hanti : AntitoneOn (fun t => τ t + exp (-β t)) (Ici s₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici s₁) ?_ ?_ ?_
    · refine (h.cont_τ.mono (Ici_subset_Ici.mpr hs₁₀)).add ?_
      exact ((h.cont_β.mono (Ici_subset_Ici.mpr hs₁₀)).neg).rexp
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : s₀ < t := lt_of_le_of_lt hs₁₀ ht
      exact ((h.deriv_τ t ht0).fun_add (((h.deriv_β t ht0).fun_neg).exp)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : s₀ < t := lt_of_le_of_lt hs₁₀ ht
      rw [((h.deriv_τ t ht0).fun_add (((h.deriv_β t ht0).fun_neg).exp)).deriv]
      have hle := h.tau_deriv_le (le_of_lt ht0)
      have hG := hb₁ (β t) (hs₁' t (le_trans (le_max_left _ _) ht.le))
      set e := chartSpeed (A t) (a t) (pExp ρ * chartB ρ (β t) (K t)) (μ t) (calWdot (β t))
      have hβe : 0 ≤ β t * e :=
        (mul_pos (by linarith [h.β_gt_one t ht0.le]) (h.speed_pos ht0.le)).le
      have := mul_le_mul_of_nonneg_left hG hβe
      nlinarith
  -- boundedness of `τ` on `[s₀, ∞)`
  have hbound : ∀ s ≥ s₀, τ s ≤ τ s₁ + exp (-β s₁) := by
    intro s hs
    rcases le_total s s₁ with hss | hss
    · have := (h.strictMonoOn_tau.monotoneOn) hs hs₁₀ hss
      linarith [exp_pos (-β s₁)]
    · have := hanti self_mem_Ici hss hss
      simp only at this
      linarith [exp_pos (-β s)]
  -- monotone convergence
  set f : ℝ → ℝ := fun s => τ (max s s₀) with hf
  have hfmono : Monotone f := by
    intro x y hxy
    exact h.strictMonoOn_tau.monotoneOn (mem_Ici.mpr (le_max_right _ _))
      (mem_Ici.mpr (le_max_right _ _)) (max_le_max hxy le_rfl)
  have hfbdd : BddAbove (range f) := by
    refine ⟨τ s₁ + exp (-β s₁), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hbound _ (le_max_right _ _)
  refine ⟨⨆ x, f x, ?_, ?_⟩
  · have := tendsto_atTop_ciSup hfmono hfbdd
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop s₀] with s hs
    simp [hf, max_eq_left hs]
  · intro s hs
    have h1 : τ s < τ (s + 1) :=
      h.strictMonoOn_tau hs (show s₀ ≤ s + 1 by linarith) (by linarith)
    have h2 : f (s + 1) ≤ ⨆ x, f x := le_ciSup hfbdd _
    have h3 : f (s + 1) = τ (s + 1) := by
      simp [hf, max_eq_left (show s₀ ≤ s + 1 by linarith)]
    linarith

end ChartTrajectory

end ThermoBlowup
