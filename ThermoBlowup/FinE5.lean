/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Round 12 Track E — File 5: Terminal Duhamel asymptotic expansion (Pieces I, II, III)

Proves the three asymptotic pieces of the terminal temperature expansion in Corollary `evo:terminal`
(`paper.txt` lines 30737–30775) along the matching time `s_r(X)` with `|X| = D * λ(s_r(X))`:

1. **Piece I (`piece1_heat_average_tendsto_zero`)**:
   `q_r * ((G_{h_r} * T(τ_r))(X) - Θ_r) - (2 log P_r + log (ν / 2) - 2 log D - 𝒲_h(s_r)) → 0`
   as `X → 0, X ≠ 0`, splitting into `|Y - X| ≤ r / 2` (using `profW_sharp_hot_asymp`, `log`
   Lipschitz bound, `integral_abs_mul_heatKernel`, and `(N3)` `v` bound) and `|Y - X| > r / 2`
   (using `RegionalHypH2` temperature cap and `heatKernel_le_gaussBound` + `integral_gaussBound`).
2. **Piece II (`piece2_local_source_tendsto_zero`)**:
   `q_r * ∫_{Ioo τ_r τinf ×ˢ Icc (X - r/2) (X + r/2)} G(τinf - σ, X - Y) S(σ, Y) → 0`,
   using change of variables `σ = y.τ s`, `(N3)` hot fuel bound, `pow_diff_mul_B_le_one` for
   `G(v) ≤ e`, monotonicity of `q(s)`, and the antitone barrier `(∫_{s_r}^s a √(λ/r)) + 4 √(λ/r)`.
3. **Piece III (`piece3_remote_source_tendsto_zero`)**:
   `q_r * ∫_{Ioo τ_r τinf ×ˢ (Icc (X - r/2) (X + r/2))ᶜ} G(τinf - σ, X - Y) S(σ, Y) → 0`,
   partitioning into dyadic shells `2^j (r/2) < |Y - X| ≤ 2^{j+1} (r/2)` and combining
   `heatKernel_le_inv_abs_mul_exp` (`FinE2`) with `local_fuel_mass_budget` (`FinE4`).
4. **Assembly (`terminalInputs_of_centralPin`)**: proves every clause of `Need.TerminalInputs`
   given only the central `pinCoeff` bound.
-/
import ThermoBlowup.FinE4

open Real Set Filter Topology MeasureTheory Function
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.Final.E

/-! ### 0. Constants and elementary calculus helpers -/

/-- Universal matching constant `D = max 6 √(32 (2 p + 2))` satisfying `D ≥ 6` and `D² / 32 ≥ 2 p + 2`. -/
noncomputable def termD (ρ : ℕ) : ℝ := max 6 (Real.sqrt (32 * (2 * pExp ρ + 2)))

lemma termD_ge_six (ρ : ℕ) : (6 : ℝ) ≤ termD ρ := le_max_left _ _

lemma termD_pos (ρ : ℕ) : 0 < termD ρ := lt_of_lt_of_le (by norm_num) (termD_ge_six ρ)

lemma termD_sq_div_32_ge {ρ : ℕ} (hρ : 2 ≤ ρ) :
    2 * pExp ρ + 2 ≤ (termD ρ) ^ 2 / 32 := by
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hnn : 0 ≤ 32 * (2 * pExp ρ + 2) := by positivity
  have hle : Real.sqrt (32 * (2 * pExp ρ + 2)) ≤ termD ρ := le_max_right _ _
  have hsq : 32 * (2 * pExp ρ + 2) ≤ (termD ρ) ^ 2 := by
    calc 32 * (2 * pExp ρ + 2) = (Real.sqrt (32 * (2 * pExp ρ + 2))) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ (termD ρ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  linarith only [hsq]

/-- Lipschitz bound for `log` on `[r / 2, ∞)`: `|log u - log v| ≤ (2 / r) * |u - v|`. -/
lemma abs_log_sub_log_le {r u v : ℝ} (hr : 0 < r) (hu : r / 2 ≤ u) (hv : r / 2 ≤ v) :
    |Real.log u - Real.log v| ≤ (2 / r) * |u - v| := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  suffices h : ∀ a b : ℝ, r / 2 ≤ a → a ≤ b → Real.log b - Real.log a ≤ (2 / r) * (b - a) by
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu0 huv)),
        abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
      exact h u v hu huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv0 hvu)),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact h v u hv hvu
  intro a b ha hab
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  rw [← Real.log_div hb0.ne' ha0.ne']
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
  have h3 : (b - a) / a ≤ (b - a) / (r / 2) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) ha
  have h4 : (b - a) / (r / 2) = (2 / r) * (b - a) := by ring
  linarith only [h1, h2, h3, h4]

/-- Elementary bound on the nonlinear temperature-exponent perturbation:
if `u₂ = u₁ + v / (ρ * B)`, `1 ≤ B`, `0 ≤ u₂ ≤ 2`, `v ≤ 2 * δ`, `2 ≤ ρ`, `0 ≤ δ`, and
`2 ^ ρ * δ ≤ 1`, then `B * (u₂ ^ ρ - u₁ ^ ρ) ≤ 1`. -/
lemma pow_diff_mul_B_le_one {ρ : ℕ} {B u₁ u₂ v δ : ℝ}
    (hρ : 2 ≤ ρ) (hB1 : 1 ≤ B) (_hδ : 0 ≤ δ) (h2δ : (2 : ℝ) ^ ρ * δ ≤ 1)
    (hu2_nn : 0 ≤ u₂) (hu2_le2 : u₂ ≤ 2) (hv_le : v ≤ 2 * δ)
    (heq : u₂ = u₁ + v / ((ρ : ℝ) * B)) :
    B * (u₂ ^ ρ - u₁ ^ ρ) ≤ 1 := by
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hB : 0 < B := by linarith
  rcases le_or_gt v 0 with hv_np | hv_pos
  · have hu2_le_u1 : u₂ ≤ u₁ := by
      have : v / ((ρ : ℝ) * B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv_np (by positivity)
      linarith only [heq, this]
    have hpow : u₂ ^ ρ ≤ u₁ ^ ρ := pow_le_pow_left₀ hu2_nn hu2_le_u1 ρ
    have hmul : B * (u₂ ^ ρ - u₁ ^ ρ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr hpow)
    linarith only [hmul]
  · have hstep_pos : 0 < v / ((ρ : ℝ) * B) := div_pos hv_pos (mul_pos hρ0 hB)
    have hu1_lt_u2 : u₁ < u₂ := by linarith only [heq, hstep_pos]
    have h2pow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ρ := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ ρ := pow_le_pow_right₀ (by norm_num) hρ
    have hδ_le : δ ≤ 1 / 4 := by nlinarith only [h2δ, h2pow_ge4]
    have hstep_le2 : v / ((ρ : ℝ) * B) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hρ0 hB)]
      nlinarith only [hv_le, hδ_le, hρ2, hB1]
    have hu1_ge : -2 ≤ u₁ := by linarith only [heq, hu2_nn, hstep_le2]
    have hmv : ‖u₂ ^ ρ - u₁ ^ ρ‖ ≤ ((ρ : ℝ) * (2 : ℝ) ^ (ρ - 1)) * ‖u₂ - u₁‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc u₁ u₂)
        (f := fun u : ℝ => u ^ ρ) (f' := fun u : ℝ => (ρ : ℝ) * u ^ (ρ - 1))
        (fun u _ => (hasDerivAt_pow ρ u).hasDerivWithinAt)
        (fun u hu => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hρ0, abs_pow]
          have habs : |u| ≤ 2 := abs_le.mpr ⟨by linarith only [hu1_ge, hu.1], by linarith only [hu2_le2, hu.2]⟩
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) habs (ρ - 1)) hρ0.le)
        (convex_Icc u₁ u₂) (left_mem_Icc.mpr hu1_lt_u2.le) (right_mem_Icc.mpr hu1_lt_u2.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hdiff_eq : |u₂ - u₁| = v / ((ρ : ℝ) * B) := by
      rw [show u₂ - u₁ = v / ((ρ : ℝ) * B) by linarith only [heq], abs_of_pos hstep_pos]
    rw [hdiff_eq] at hmv
    have hle : u₂ ^ ρ - u₁ ^ ρ ≤ (2 : ℝ) ^ (ρ - 1) * v / B := by
      have h1 : u₂ ^ ρ - u₁ ^ ρ ≤ ((ρ : ℝ) * (2 : ℝ) ^ (ρ - 1)) * (v / ((ρ : ℝ) * B)) :=
        (le_abs_self _).trans hmv
      have h2 : ((ρ : ℝ) * (2 : ℝ) ^ (ρ - 1)) * (v / ((ρ : ℝ) * B)) = (2 : ℝ) ^ (ρ - 1) * v / B := by
        field_simp [hρ0.ne', hB.ne']
      linarith only [h1, h2]
    have hmul : B * (u₂ ^ ρ - u₁ ^ ρ) ≤ (2 : ℝ) ^ (ρ - 1) * v := by
      have h1 := mul_le_mul_of_nonneg_left hle hB.le
      rwa [mul_div_cancel₀ _ hB.ne'] at h1
    have hpow_eq : (2 : ℝ) ^ (ρ - 1) * 2 = (2 : ℝ) ^ ρ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc B * (u₂ ^ ρ - u₁ ^ ρ) ≤ (2 : ℝ) ^ (ρ - 1) * v := hmul
      _ ≤ (2 : ℝ) ^ (ρ - 1) * (2 * δ) := mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = ((2 : ℝ) ^ (ρ - 1) * 2) * δ := by ring
      _ = (2 : ℝ) ^ ρ * δ := by rw [hpow_eq]
      _ ≤ 1 := h2δ

/-- Monotonicity of `K` (antitone) along a chart trajectory solving `K' = -A μ K`. -/
lemma chart_K_antitoneOn {ν : ℝ} {ρ : ℕ} {y : ChartTraj}
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1)
    (hcK : ContinuousOn y.K (Ici 0))
    (hdK : ∀ s > 0, HasDerivAt y.K ((y.state s).phiK ν) s) :
    AntitoneOn y.K (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcK
    (fun s hs => by
      rw [interior_Ici] at hs
      exact (hdK s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Ici] at hs
      rw [(hdK s hs).deriv]
      unfold ChartState.phiK
      have hA : 0 ≤ (y.state s).A := (Real.exp_pos _).le
      have hμ : 0 ≤ (y.state s).mu ν := hChart.μ_nonneg s hs.le
      have hK : 0 ≤ y.K s := (hChart.K_pos hs.le).le
      have hAμ : 0 ≤ (y.state s).A * (y.state s).mu ν := mul_nonneg hA hμ
      change -((y.state s).A * (y.state s).mu ν * y.K s) ≤ 0
      nlinarith only [hAμ, hK])

/-- Monotonicity of `q = β / K` (nondecreasing) along a chart trajectory. -/
lemma chart_q_monotoneOn {ν : ℝ} {ρ : ℕ} {y : ChartTraj}
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1)
    (hcK : ContinuousOn y.K (Ici 0))
    (hdK : ∀ s > 0, HasDerivAt y.K ((y.state s).phiK ν) s) :
    MonotoneOn (fun s => (y.state s).q) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hβ1 : 0 < y.β s₁ := by linarith only [hChart.β_gt_one s₁ hs₁]
  have hK2 : 0 < y.K s₂ := hChart.K_pos hs₂
  have hβ_le : y.β s₁ ≤ y.β s₂ := hChart.strictMonoOn_beta.monotoneOn hs₁ hs₂ hle
  have hK_le : y.K s₂ ≤ y.K s₁ := chart_K_antitoneOn hChart hcK hdK hs₁ hs₂ hle
  change y.β s₁ / y.K s₁ ≤ y.β s₂ / y.K s₂
  exact (div_le_div_of_nonneg_left hβ1.le hK2 hK_le).trans
    (div_le_div_of_nonneg_right hβ_le hK2.le)

/-- Exact identities `B^{1/ρ} = Θ` and `ρ B^{1 - 1/ρ} = q` from `DynCold.theta_facts`. -/
lemma chartState_B_rpow_eq {ρ : ℕ} (hρ : 2 ≤ ρ) {y : ChartTraj} {s : ℝ}
    (hβ0 : 0 < y.β s) (hK0 : 0 < y.K s) :
    ((y.state s).B ρ) ^ (1 / (ρ : ℝ)) = (y.state s).Theta ρ ∧
    (ρ : ℝ) * ((y.state s).B ρ) ^ (1 - 1 / (ρ : ℝ)) = (y.state s).q := by
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (show 0 < ρ by omega)
  obtain ⟨hΘ0, hq_eq, hΘB⟩ := DynCold.theta_facts hρ hβ0 hK0
  have hΘB' : (y.state s).Theta ρ ^ (ρ : ℝ) = (y.state s).B ρ := hΘB
  have hΘ0' : 0 < (y.state s).Theta ρ := hΘ0
  constructor
  · rw [← hΘB', ← Real.rpow_mul hΘ0'.le, mul_one_div_cancel hρ0.ne', Real.rpow_one]
  · rw [← hΘB', ← Real.rpow_mul hΘ0'.le]
    have hexp : (ρ : ℝ) * (1 - 1 / (ρ : ℝ)) = (ρ : ℝ) - 1 := by field_simp [hρ0.ne']
    rw [hexp]
    exact hq_eq.symm

/-- Elementary inequality `j + 1 ≤ 4 ^ j` for all `j : ℕ`. -/
lemma nat_add_one_le_four_pow (j : ℕ) : (j : ℝ) + 1 ≤ (4 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith only [ih, h4k]

/-- Dyadic partition of `{Y : ℝ | r / 2 < |Y - X|}` into pairwise disjoint shells
`A_j = {Y | 2^j (r/2) < |Y - X| ≤ 2^{j+1} (r/2)}`. -/
lemma dyadic_shell_partition (X r : ℝ) (hr : 0 < r) :
    let A : ℕ → Set ℝ := fun j =>
      {Y : ℝ | (2 : ℝ) ^ j * (r / 2) < |Y - X| ∧ |Y - X| ≤ (2 : ℝ) ^ (j + 1) * (r / 2)}
    (∀ j, MeasurableSet (A j)) ∧
    Pairwise (Disjoint on A) ∧
    (⋃ j : ℕ, A j) = (Icc (X - r / 2) (X + r / 2))ᶜ := by
  intro A
  refine ⟨fun j => ?_, fun i j hij => ?_, ?_⟩
  · have habs_m : Measurable (fun Y : ℝ => |Y - X|) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    have h1 : MeasurableSet {Y : ℝ | (2 : ℝ) ^ j * (r / 2) < |Y - X|} :=
      measurableSet_lt measurable_const habs_m
    have h2 : MeasurableSet {Y : ℝ | |Y - X| ≤ (2 : ℝ) ^ (j + 1) * (r / 2)} :=
      measurableSet_le habs_m measurable_const
    exact h1.inter h2
  · rw [Function.onFun, Set.disjoint_left]
    intro Y hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      have hmul : (2 : ℝ) ^ (i + 1) * (r / 2) ≤ (2 : ℝ) ^ j * (r / 2) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      linarith only [hi.2, hj.1, hmul]
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      have hmul : (2 : ℝ) ^ (j + 1) * (r / 2) ≤ (2 : ℝ) ^ i * (r / 2) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      linarith only [hj.2, hi.1, hmul]
  · ext Y
    simp only [mem_iUnion, mem_compl_iff, mem_Icc, A, mem_ofPred_eq]
    constructor
    · rintro ⟨j, hlo, _⟩ hcc
      have habs : |Y - X| ≤ r / 2 := abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hle : r / 2 ≤ (2 : ℝ) ^ j * (r / 2) := by nlinarith only [h2j, hr]
      linarith only [hlo, habs, hle]
    · intro hnot
      have hgt : r / 2 < |Y - X| := by
        by_contra hle; push Not at hle
        have h := abs_le.mp hle
        exact hnot ⟨by linarith only [h.1], by linarith only [h.2]⟩
      have ht_gt1 : 1 < |Y - X| / (r / 2) := (one_lt_div (by positivity)).mpr hgt
      have hex : ∃ k : ℕ, |Y - X| / (r / 2) ≤ (2 : ℝ) ^ (k + 1) := by
        obtain ⟨n, hn⟩ := exists_nat_gt (|Y - X| / (r / 2))
        refine ⟨n, hn.le.trans ?_⟩
        have hnat : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        have hstep : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        exact hnat.trans hstep
      classical
      let j := Nat.find hex
      have hj_hi : |Y - X| / (r / 2) ≤ (2 : ℝ) ^ (j + 1) := Nat.find_spec hex
      have hj_lo : (2 : ℝ) ^ j < |Y - X| / (r / 2) := by
        cases h : j with
        | zero => simpa only [pow_zero] using ht_gt1
        | succ m =>
          have hlt : m < j := by omega
          have hnotm := Nat.find_min hex hlt
          exact lt_of_not_ge hnotm
      exact ⟨j, (lt_div_iff₀ (by positivity)).mp hj_lo, (div_le_iff₀ (by positivity)).mp hj_hi⟩

/-! ### 1. Piece I: Heat-kernel average at `τ_r = y.τ (s_r X)` -/

set_option maxHeartbeats 1200000 in
/-- **Piece I**: along `s_r(X)` with `|X| = D * λ(s_r X)` and `h_r = τinf - y.τ (s_r X) ≤ λ_r^2 / a_r`,
`q_r * ((G_{h_r} * T(τ_r))(X) - Θ_r) - (2 log P_r + log (ν / 2) - 2 log D - 𝒲_h(s_r)) → 0`
as `X → 0, X ≠ 0`. -/
theorem piece1_heat_average_tendsto_zero {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {M₀ Nδ Nn : PosPoly} {Cstar S0 Ccap : ℝ}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj} {s_r : ℝ → ℝ} {s₁ : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) (hCcap : 0 < Ccap)
    (hs₁ : 1 ≤ s₁)
    (hKlo : ∀ s ≥ 0, C.Kminus / 2 ≤ y.K s)
    (hh_bd : ∀ s ≥ 0, |y.h s| ≤ 1 / 4)
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s)
    (hH2 : ∀ s ≥ 0, RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y 0 s)
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1)
    (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hlag : ∀ s ≥ s₁, τinf - y.τ s ≤ ((y.state s).lam ρ) ^ 2 / refA ν (y.β s))
    (hsr_lim : Tendsto s_r (𝓝[≠] 0) atTop)
    (hsr_gt : ∀ᶠ X in 𝓝[≠] 0, s₁ < s_r X)
    (hsr_eq : ∀ᶠ X in 𝓝[≠] 0, |X| = termD ρ * (y.state (s_r X)).lam ρ) :
    Tendsto (fun X =>
      (y.state (s_r X)).q *
        ((∫ Y, heatKernel (τinf - y.τ (s_r X)) (X - Y) * T (y.τ (s_r X)) Y) - (y.state (s_r X)).Theta ρ) -
      (2 * Real.log (refP ν (y.β (s_r X))) + Real.log (ν / 2) - 2 * Real.log (termD ρ) -
        (y.state (s_r X)).Wh)) (𝓝[≠] 0) (𝓝 0) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hR : 0 < C.R := C.hR_pos
  have hKh0 : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  set D : ℝ := termD ρ
  have hD6 : 6 ≤ D := termD_ge_six ρ
  have hD0 : 0 < D := termD_pos ρ
  have hDsq : 2 * pExp ρ + 2 ≤ D ^ 2 / 32 := termD_sq_div_32_ge hρ
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  obtain ⟨_, hτ_lt, _⟩ := chartTraj_tau_strictMono_and_image hChart hτlim
  have hβ_lim : Tendsto (fun X => y.β (s_r X)) (𝓝[≠] 0) atTop := hChart.tendsto_beta.comp hsr_lim
  have ha_lim : Tendsto (fun X => refA ν (y.β (s_r X))) (𝓝[≠] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ (Real.tendsto_log_atTop.comp hβ_lim)
    filter_upwards [hβ_lim.eventually (eventually_ge_atTop β_st)] with X hβ
    exact (hSt (y.β (s_r X)) hβ ν hν).2.1
  -- Auxiliary limits to `0` as `X → 0, X ≠ 0`
  have hlim_lip : Tendsto (fun X => 8 / (D * Real.sqrt (π * refA ν (y.β (s_r X))))) (𝓝[≠] 0) (𝓝 0) := by
    have hden : Tendsto (fun X => D * Real.sqrt (π * refA ν (y.β (s_r X)))) (𝓝[≠] 0) atTop :=
      ((Real.tendsto_sqrt_atTop).comp (ha_lim.const_mul_atTop Real.pi_pos)).const_mul_atTop hD0
    exact tendsto_const_nhds.div_atTop hden
  let Nv : PosPoly := ((Nn.smulPos (Real.sqrt (3 * D)) (by positivity)).add (PosPoly.const 2 two_pos)).mul (Nδ.mul M₀)
  have hlim_v : Tendsto (fun X => Nv.eval (3 * Real.log (y.β (s_r X))) * (y.β (s_r X)) ^ (-(pExp ρ - 1)))
      (𝓝[≠] 0) (𝓝 0) :=
    (Nv.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)).comp hβ_lim
  set Ctail1 : ℝ := √2 * ((Ccap + 1) * (ρ : ℝ) * (2 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ)
  set Ctail2 : ℝ := √2 * (6 + |Real.log (ν / 2)| + 2 * |Real.log D|)
  have hlim_tail1 : Tendsto (fun X => Ctail1 * Real.exp (-(pExp ρ + 2) * refA ν (y.β (s_r X)))) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => Real.exp (-(pExp ρ + 2) * a)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by linarith : 0 < pExp ρ + 2))).congr
        fun a => by dsimp only [Function.comp_def, id_eq]; congr 1; ring
    simpa only [Function.comp_def, mul_zero] using (h1.comp ha_lim).const_mul Ctail1
  have hlim_tail2 : Tendsto (fun X => Ctail2 * Real.exp (-(D ^ 2 / 32) * refA ν (y.β (s_r X)))) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => Real.exp (-(D ^ 2 / 32) * a)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity : 0 < D ^ 2 / 32))).congr
        fun a => by dsimp only [Function.comp_def, id_eq]; congr 1; ring
    simpa only [Function.comp_def, mul_zero] using (h1.comp ha_lim).const_mul Ctail2
  have hbh_lim : Tendsto (fun X => (C.Kh + 2) * (2 * Real.log (y.β (s_r X))) / y.β (s_r X)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
      simpa only [pow_one, id_eq] using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun β : ℝ => (C.Kh + 2) * (2 * Real.log β) / β) atTop (𝓝 0) := by
      simpa only [mul_zero] using (h0.const_mul (2 * (C.Kh + 2))).congr fun β => by ring
    exact h1.comp hβ_lim
  -- Prove `Tendsto ... (𝓝 0)` via `Metric.tendsto_nhds`!
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨β_w, _, hWsharp⟩ := profW_sharp_hot_asymp hν (ε / 4) (by positivity)
  have hX_small : ∀ᶠ X in 𝓝[≠] (0 : ℝ), |X| ≤ C.R := by
    have hball : Metric.ball (0 : ℝ) C.R ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hR
    filter_upwards [nhdsWithin_le_nhds hball] with X hX
    exact le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hX)
  filter_upwards [self_mem_nhdsWithin, hsr_gt, hsr_eq, hX_small,
    hβ_lim.eventually (eventually_ge_atTop (max (max β_w β_st) 1000)),
    hbh_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlim_lip.eventually (Iic_mem_nhds (by positivity : 0 < ε / 5)),
    hlim_v.eventually (Iic_mem_nhds (by positivity : 0 < ε / 5)),
    hlim_tail1.eventually (Iic_mem_nhds (by positivity : 0 < ε / 10)),
    hlim_tail2.eventually (Iic_mem_nhds (by positivity : 0 < ε / 10))]
    with X hXne hsr1 hXeq hXR hβbig hbh_sm hlip_sm hv_sm ht1_sm ht2_sm
  rw [Real.dist_eq, sub_zero]
  set s := s_r X
  set r := |X|
  have hr : 0 < r := abs_pos.mpr hXne
  have hs0 : 0 ≤ s := by linarith only [hs₁, hsr1]
  have hs_pos : 0 < s := by linarith only [hs₁, hsr1]
  set τr := y.τ s
  set hr_lag := τinf - τr
  have hlag_pos : 0 < hr_lag := sub_pos.mpr (hτ_lt s hs0)
  have hlag_le : hr_lag ≤ ((y.state s).lam ρ) ^ 2 / refA ν (y.β s) := hlag s hsr1.le
  have hβ_w : β_w ≤ y.β s := (le_max_left _ _).trans ((le_max_left _ _).trans hβbig)
  have hβ_st : β_st ≤ y.β s := (le_max_right _ _).trans ((le_max_left _ _).trans hβbig)
  have hβ_1000 : (1000 : ℝ) ≤ y.β s := (le_max_right _ _).trans hβbig
  have hst := hSt (y.β s) hβ_st ν hν
  have hβ0 : 0 < y.β s := by linarith only [hβ_1000]
  have hK0 : 0 < y.K s := hChart.K_pos hs0
  have ha0 : 0 < refA ν (y.β s) := by linarith only [hst.1]
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  have hq0 : 0 < (y.state s).q := div_pos hβ0 hK0
  obtain ⟨hΘ0, hq_eq, hΘB⟩ := DynCold.theta_facts hρ hβ0 hK0
  have hΘ0' : 0 < (y.state s).Theta ρ := hΘ0
  have hB0' : 0 < (y.state s).B ρ := hChart.B_pos hs0
  -- `1 / 2 ≤ bh ≤ 2`
  have hbh_bd : 1 / 2 ≤ cutPoint C.Kh (refP ν (y.β s)) ∧ cutPoint C.Kh (refP ν (y.β s)) ≤ 2 := by
    have hP0 : 0 < refP ν (y.β s) := by linarith only [hst.2.2.2.2.2.2.2.1]
    have hPβ : y.β s ≤ refP ν (y.β s) := hst.2.2.2.2.2.1
    have hP_le6 : refP ν (y.β s) ≤ 6 * y.β s * Real.log (y.β s) := by
      nlinarith only [hst.2.2.2.2.2.2.1, hst.2.2.1, hβ0]
    have h6l : 6 * Real.log (y.β s) ≤ y.β s := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < y.β s / 12)
      have h2 : Real.log (y.β s / 12) = Real.log (y.β s) - Real.log 12 := Real.log_div hβ0.ne' (by norm_num)
      have h3 : Real.log 12 ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        exact (by norm_num : (12 : ℝ) ≤ (2.7 : ℝ) ^ 3).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3)
      linarith only [h1, h2, h3, hβ_1000]
    have hlogP2 : Real.log (refP ν (y.β s)) ≤ 2 * Real.log (y.β s) := by
      have h := Real.log_le_log hP0 (by nlinarith only [hP_le6, h6l, hβ0] : refP ν (y.β s) ≤ (y.β s) ^ 2)
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hlog1 : 1 ≤ Real.log (y.β s) := by
      have := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans (by linarith only [hβ_1000] : (2.7182818286 : ℝ) ≤ y.β s))
      rwa [Real.log_exp] at this
    have hlogP0 : 0 ≤ Real.log (refP ν (y.β s)) := Real.log_nonneg (by linarith only [hPβ, hβ_1000])
    have hc0 := innerC0_bounds
    have hdiv : |C.Kh * Real.log (refP ν (y.β s)) - innerC0| / refP ν (y.β s) ≤ 1 / 2 := by
      have hnum : |C.Kh * Real.log (refP ν (y.β s)) - innerC0| ≤ (C.Kh + 2) * (2 * Real.log (y.β s)) := by
        have ht1 := abs_sub (C.Kh * Real.log (refP ν (y.β s))) innerC0
        have ha : |C.Kh * Real.log (refP ν (y.β s))| ≤ C.Kh * (2 * Real.log (y.β s)) := by
          rw [abs_mul, abs_of_pos hKh0, abs_of_nonneg hlogP0]
          exact mul_le_mul_of_nonneg_left hlogP2 hKh0.le
        have hb : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
        nlinarith only [ht1, ha, hb, hlog1]
      exact ((div_le_div_of_nonneg_right hnum hP0.le).trans
        (div_le_div_of_nonneg_left (by nlinarith only [hKh0, hlog1]) hβ0 hPβ)).trans hbh_sm
    have h2' : |(C.Kh * Real.log (refP ν (y.β s)) - innerC0) / refP ν (y.β s)| ≤ 1 / 2 := by
      rwa [abs_div, abs_of_pos hP0]
    unfold cutPoint
    exact ⟨by linarith only [(abs_le.mp h2').1], by linarith only [(abs_le.mp h2').2]⟩
  -- Rewrite the target as a single heat-kernel integral and split on `B_X := Icc (X - r/2) (X + r/2)`
  set Lr : ℝ := 2 * Real.log (refP ν (y.β s)) + Real.log (ν / 2) - 2 * Real.log D - (y.state s).Wh
  have hctx := hCtx s hs_pos
  have hτr_mem : τr ∈ Ico 0 (y.τ (s + 1)) := hctx.τ_mem s ⟨hs0, le_rfl⟩
  have hTr_cont : Continuous (T τr) :=
    hctx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id) fun Y => ⟨hτr_mem, mem_univ Y⟩
  have hTr_cap : ∀ Y, 0 ≤ T τr Y ∧ T τr Y ≤ Ccap * (y.state s).Theta ρ := (hH2 s hs0 s ⟨hs0, le_rfl⟩).2.1
  have hTr_bdd : ∀ Y, |T τr Y| ≤ Ccap * (y.state s).Theta ρ := fun Y => by
    rw [abs_of_nonneg (hTr_cap Y).1]; exact (hTr_cap Y).2
  have hK1 : (∫ Y, heatKernel hr_lag (X - Y)) = 1 := by
    rw [integral_sub_left_eq_self (heatKernel hr_lag) volume X, integral_heatKernel hlag_pos]
  let g : ℝ → ℝ := fun Y => (y.state s).q * (T τr Y - (y.state s).Theta ρ) - Lr
  have hg_cont : Continuous g := (continuous_const.mul (hTr_cont.sub continuous_const)).sub continuous_const
  have hg_bdd : ∀ Y, |g Y| ≤ (y.state s).q * ((Ccap + 1) * (y.state s).Theta ρ) + |Lr| := fun Y => by
    have hTdiff : |T τr Y - (y.state s).Theta ρ| ≤ (Ccap + 1) * (y.state s).Theta ρ := by
      rw [abs_le]
      constructor
      · nlinarith only [(hTr_cap Y).1, hCcap, hΘ0']
      · linarith only [(hTr_cap Y).2, hΘ0']
    calc |g Y| ≤ |(y.state s).q * (T τr Y - (y.state s).Theta ρ)| + |Lr| := abs_sub _ _
      _ = (y.state s).q * |T τr Y - (y.state s).Theta ρ| + |Lr| := by rw [abs_mul, abs_of_pos hq0]
      _ ≤ (y.state s).q * ((Ccap + 1) * (y.state s).Theta ρ) + |Lr| :=
          add_le_add (mul_le_mul_of_nonneg_left hTdiff hq0.le) le_rfl
  have hint_g : Integrable (fun Y => heatKernel hr_lag (X - Y) * g Y) :=
    integrable_heatConv hlag_pos hg_cont.aestronglyMeasurable hg_bdd X
  have hrew : (y.state s).q * ((∫ Y, heatKernel hr_lag (X - Y) * T τr Y) - (y.state s).Theta ρ) - Lr =
      ∫ Y, heatKernel hr_lag (X - Y) * g Y := by
    have hint_T : Integrable (fun Y => heatKernel hr_lag (X - Y) * T τr Y) :=
      integrable_heatConv hlag_pos hTr_cont.aestronglyMeasurable hTr_bdd X
    have hint_c : Integrable (fun Y => heatKernel hr_lag (X - Y) * (y.state s).Theta ρ) :=
      ((integrable_heatKernel hlag_pos).comp_sub_left X).mul_const _
    have hint_L : Integrable (fun Y => heatKernel hr_lag (X - Y) * Lr) :=
      ((integrable_heatKernel hlag_pos).comp_sub_left X).mul_const _
    have h1 : (∫ Y, heatKernel hr_lag (X - Y) * g Y) =
        (y.state s).q * ((∫ Y, heatKernel hr_lag (X - Y) * T τr Y) -
          ∫ Y, heatKernel hr_lag (X - Y) * (y.state s).Theta ρ) -
        ∫ Y, heatKernel hr_lag (X - Y) * Lr := by
      have hint_sub : Integrable (fun Y => (y.state s).q *
          (heatKernel hr_lag (X - Y) * T τr Y - heatKernel hr_lag (X - Y) * (y.state s).Theta ρ)) :=
        (hint_T.sub hint_c).const_mul _
      have heq1 : (fun Y => heatKernel hr_lag (X - Y) * g Y) =
          fun Y => ((y.state s).q * (heatKernel hr_lag (X - Y) * T τr Y -
            heatKernel hr_lag (X - Y) * (y.state s).Theta ρ)) - heatKernel hr_lag (X - Y) * Lr := by
        funext Y; dsimp only [g]; ring
      rw [heq1, integral_sub hint_sub hint_L, integral_const_mul, integral_sub hint_T hint_c]
    rw [h1, integral_mul_const, integral_mul_const, hK1, one_mul, one_mul]
  rw [hrew]
  set BX : Set ℝ := Icc (X - r / 2) (X + r / 2)
  rw [← integral_add_compl measurableSet_Icc hint_g]
  -- Bound near part (`Y ∈ BX`)
  have hnear : |∫ Y in BX, heatKernel hr_lag (X - Y) * g Y| ≤
      ε / 4 + 8 / (D * Real.sqrt (π * refA ν (y.β s))) +
      Nv.eval (3 * Real.log (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) := by
    have hpt : ∀ Y ∈ BX,
        |g Y| ≤ ε / 4 + (4 / r) * |X - Y| + Nv.eval (3 * Real.log (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) := by
      intro Y hY
      have hXY_le : |Y - X| ≤ r / 2 := abs_le.mpr ⟨by linarith [hY.1], by linarith [hY.2]⟩
      have hY_lo : r / 2 ≤ |Y| := by
        have h1 : |X| - |Y| ≤ |Y - X| := by
          have := abs_sub_abs_le_abs_sub X Y
          rwa [abs_sub_comm] at this
        dsimp only [r] at hXY_le ⊢
        linarith only [h1, hXY_le]
      have hY_hi : |Y| ≤ 3 * r / 2 := by
        have := abs_sub_abs_le_abs_sub Y X
        dsimp only [r] at hXY_le ⊢
        linarith only [this, hXY_le]
      set x := |Y| / (y.state s).lam ρ
      have hx_lo : D / 2 ≤ x := by
        dsimp only [x]; rw [le_div_iff₀ hlam0]; linarith only [hY_lo, hXeq]
      have hx_hi : x ≤ 3 * D / 2 := by
        dsimp only [x]; rw [div_le_iff₀ hlam0]; linarith only [hY_hi, hXeq]
      have hx_ge2 : 2 ≤ x := by linarith only [hD6, hx_lo]
      have hx_2Xi : x ≤ 2 * (y.state s).Xi ρ C.R := by
        unfold ChartState.Xi; dsimp only [x]
        rw [show 2 * (C.R / (y.state s).lam ρ) = (2 * C.R) / (y.state s).lam ρ by ring]
        have hY_le2R : |Y| ≤ 2 * C.R := by linarith only [hY_hi, hXR, hr]
        exact div_le_div_of_nonneg_right hY_le2R hlam0.le
      have hN3 := (hH2 s hs0 s ⟨hs0, le_rfl⟩).1.2.2.1 x
        ⟨by change cutPoint C.Kh (refP ν (y.β s)) ≤ x; linarith only [hbh_bd.2, hD6, hx_lo], hx_2Xi⟩
      have hT_even : T τr Y = T τr |Y| := by
        rcases le_total 0 Y with hYnn | hYnp
        · rw [abs_of_nonneg hYnn]
        · rw [abs_of_nonpos hYnp, hctx.even_T τr hτr_mem Y]
      have hqT_eq : (y.state s).q * (T τr Y - (y.state s).Theta ρ) =
          profW ν (y.β s) x - (y.state s).Wh + (y.state s).rawZv ν ρ T x := by
        have hmul : (y.state s).lam ρ * x = |Y| := mul_div_cancel₀ _ hlam0.ne'
        rw [hT_even]
        unfold ChartState.rawZv
        change (y.state s).q * (T τr |Y| - (y.state s).Theta ρ) =
          profW ν (y.β s) x - (y.state s).Wh +
            ((y.state s).q * (T τr ((y.state s).lam ρ * x) - (y.state s).Theta ρ) -
              profW ν (y.β s) x + (y.state s).Wh)
        rw [hmul]; ring
      have hg_split : g Y =
          (profW ν (y.β s) x - (2 * Real.log (refP ν (y.β s)) + Real.log (ν / 2) - 2 * Real.log x)) +
          (2 * Real.log D - 2 * Real.log x) + (y.state s).rawZv ν ρ T x := by
        dsimp only [g, Lr]; rw [hqT_eq]; ring
      -- Term 1: sharp profile asymptotics
      have ht1 : |profW ν (y.β s) x - (2 * Real.log (refP ν (y.β s)) + Real.log (ν / 2) - 2 * Real.log x)| ≤
          ε / 4 := hWsharp (y.β s) hβ_w x hx_ge2
      -- Term 2: `|2 log D - 2 log x| ≤ (4 / r) * |X - Y|`
      have ht2 : |2 * Real.log D - 2 * Real.log x| ≤ (4 / r) * |X - Y| := by
        have hlogD : Real.log D = Real.log r - Real.log ((y.state s).lam ρ) := by
          have : D = r / (y.state s).lam ρ := eq_div_of_mul_eq hlam0.ne' hXeq.symm
          rw [this, Real.log_div hr.ne' hlam0.ne']
        have hlogx : Real.log x = Real.log |Y| - Real.log ((y.state s).lam ρ) :=
          Real.log_div (lt_of_lt_of_le (by positivity) hY_lo).ne' hlam0.ne'
        have hdiff : 2 * Real.log D - 2 * Real.log x = 2 * (Real.log |X| - Real.log |Y|) := by
          dsimp only [r] at hlogD; linarith only [hlogD, hlogx]
        rw [hdiff, abs_mul, abs_two]
        have hlip := abs_log_sub_log_le hr (by linarith only [hr] : r / 2 ≤ |X|) hY_lo
        have habs_tri : abs (|X| - |Y|) ≤ |X - Y| := abs_abs_sub_abs_le_abs_sub X Y
        have h1 : 2 * abs (Real.log |X| - Real.log |Y|) ≤ 2 * ((2 / r) * |X - Y|) := by
          have := hlip.trans (mul_le_mul_of_nonneg_left habs_tri (by positivity))
          linarith only [this]
        linarith only [h1, show 2 * ((2 / r) * |X - Y|) = (4 / r) * |X - Y| by ring]
      -- Term 3: `(N3)` bound on `|v(s, x)|`
      have ht3 : |(y.state s).rawZv ν ρ T x| ≤
          Nv.eval (3 * Real.log (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) := by
        set δs := Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)
        have hδs_nn : 0 ≤ δs := mul_nonneg (Nδ.eval_nonneg ha0.le)
          (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
        have hv_lo : -(Nn.eval (refA ν (y.β s)) * δs * Real.sqrt (x / cutPoint C.Kh (refP ν (y.β s)))) ≤
            (y.state s).rawZv ν ρ T x := hN3.2.2.2.1
        have hv_hi : (y.state s).rawZv ν ρ T x ≤ 2 * δs := hN3.2.2.2.2.1
        have hrad : Real.sqrt (x / cutPoint C.Kh (refP ν (y.β s))) ≤ Real.sqrt (3 * D) := by
          apply Real.sqrt_le_sqrt
          calc x / cutPoint C.Kh (refP ν (y.β s))
              ≤ (3 * D / 2) / (1 / 2) :=
                (div_le_div_of_nonneg_right hx_hi (by linarith only [hbh_bd.1])).trans
                  (div_le_div_of_nonneg_left (by positivity) (by norm_num) hbh_bd.1)
            _ = 3 * D := by ring
        have h1 : |(y.state s).rawZv ν ρ T x| ≤
            (Real.sqrt (3 * D) * Nn.eval (refA ν (y.β s)) + 2) * δs := by
          have hNn_nn : 0 ≤ Nn.eval (refA ν (y.β s)) := Nn.eval_nonneg ha0.le
          have hprod : Nn.eval (refA ν (y.β s)) * δs * Real.sqrt (x / cutPoint C.Kh (refP ν (y.β s))) ≤
              Real.sqrt (3 * D) * Nn.eval (refA ν (y.β s)) * δs := by
            have := mul_le_mul_of_nonneg_left hrad (mul_nonneg hNn_nn hδs_nn)
            linarith only [this]
          have hterm_nn : 0 ≤ Real.sqrt (3 * D) * Nn.eval (refA ν (y.β s)) * δs :=
            mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hNn_nn) hδs_nn
          rw [abs_le]
          constructor <;> linarith only [hv_lo, hv_hi, hprod, hterm_nn, hδs_nn]
        have heq_Nv : (Real.sqrt (3 * D) * Nn.eval (refA ν (y.β s)) + 2) * δs =
            Nv.eval (refA ν (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) := by
          simp only [Nv, δs, deltaScale, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_smulPos,
            PosPoly.eval_const]
          rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]; ring
        rw [heq_Nv] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (Nv.eval_mono ha0.le hst.2.2.1) (Real.rpow_nonneg hβ0.le _))
      rw [hg_split]
      calc |(profW ν (y.β s) x - (2 * Real.log (refP ν (y.β s)) + Real.log (ν / 2) - 2 * Real.log x)) +
              (2 * Real.log D - 2 * Real.log x) + (y.state s).rawZv ν ρ T x|
          ≤ |(profW ν (y.β s) x - (2 * Real.log (refP ν (y.β s)) + Real.log (ν / 2) - 2 * Real.log x)) +
              (2 * Real.log D - 2 * Real.log x)| + |(y.state s).rawZv ν ρ T x| := abs_add_le _ _
        _ ≤ |profW ν (y.β s) x - (2 * Real.log (refP ν (y.β s)) + Real.log (ν / 2) - 2 * Real.log x)| +
              |2 * Real.log D - 2 * Real.log x| + |(y.state s).rawZv ν ρ T x| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by linarith only [ht1, ht2, ht3]
    set C0 := ε / 4 + Nv.eval (3 * Real.log (y.β s)) * (y.β s) ^ (-(pExp ρ - 1))
    have hC0_nn : 0 ≤ C0 := add_nonneg (by positivity)
      (mul_nonneg (Nv.eval_nonneg (by linarith only [hst.1, hst.2.2.1])) (Real.rpow_nonneg hβ0.le _))
    have hint_dom : Integrable (fun Y => heatKernel hr_lag (X - Y) * (C0 + (4 / r) * |X - Y|)) := by
      have h1 : Integrable (fun Y => C0 * heatKernel hr_lag (X - Y)) :=
        ((integrable_heatKernel hlag_pos).comp_sub_left X).const_mul C0
      have h2 : Integrable (fun Y => (4 / r) * (|X - Y| * heatKernel hr_lag (X - Y))) :=
        ((integrable_abs_mul_heatKernel hlag_pos).comp_sub_left X).const_mul (4 / r)
      refine (h1.add h2).congr (Eventually.of_forall fun Y => ?_)
      dsimp only [Pi.add_apply]; ring
    have h1 : |∫ Y in BX, heatKernel hr_lag (X - Y) * g Y| ≤
        ∫ Y in BX, heatKernel hr_lag (X - Y) * (C0 + (4 / r) * |X - Y|) := by
      calc |∫ Y in BX, heatKernel hr_lag (X - Y) * g Y|
          ≤ ∫ Y in BX, |heatKernel hr_lag (X - Y) * g Y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun Y => heatKernel hr_lag (X - Y) * g Y)
        _ ≤ ∫ Y in BX, heatKernel hr_lag (X - Y) * (C0 + (4 / r) * |X - Y|) := by
            refine setIntegral_mono_on hint_g.norm.integrableOn hint_dom.integrableOn measurableSet_Icc fun Y hY => ?_
            rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left (by have := hpt Y hY; dsimp only [C0]; linarith only [this])
              (heatKernel_nonneg _ _)
    have h2 : (∫ Y in BX, heatKernel hr_lag (X - Y) * (C0 + (4 / r) * |X - Y|)) ≤
        ∫ Y, heatKernel hr_lag (X - Y) * (C0 + (4 / r) * |X - Y|) :=
      setIntegral_le_integral hint_dom (Eventually.of_forall fun Y =>
        mul_nonneg (heatKernel_nonneg _ _) (add_nonneg hC0_nn (mul_nonneg (by positivity) (abs_nonneg _))))
    have h3 : (∫ Y, heatKernel hr_lag (X - Y) * (C0 + (4 / r) * |X - Y|)) =
        C0 + (8 / r) * Real.sqrt (hr_lag / π) := by
      have heq : (fun Y => heatKernel hr_lag (X - Y) * (C0 + (4 / r) * |X - Y|)) =
          fun Y => C0 * heatKernel hr_lag (X - Y) + (4 / r) * (|X - Y| * heatKernel hr_lag (X - Y)) := by
        funext Y; ring
      rw [heq, integral_add (((integrable_heatKernel hlag_pos).comp_sub_left X).const_mul C0)
          (((integrable_abs_mul_heatKernel hlag_pos).comp_sub_left X).const_mul (4 / r)),
        integral_const_mul, integral_const_mul, hK1, mul_one,
        integral_sub_left_eq_self (fun z => |z| * heatKernel hr_lag z) volume X,
        integral_abs_mul_heatKernel hlag_pos]
      ring
    have h4 : (8 / r) * Real.sqrt (hr_lag / π) ≤ 8 / (D * Real.sqrt (π * refA ν (y.β s))) := by
      have hsq_le : Real.sqrt (hr_lag / π) ≤ (y.state s).lam ρ / Real.sqrt (π * refA ν (y.β s)) := by
        calc Real.sqrt (hr_lag / π)
            ≤ Real.sqrt (((y.state s).lam ρ ^ 2 / refA ν (y.β s)) / π) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlag_le Real.pi_pos.le)
          _ = Real.sqrt ((y.state s).lam ρ ^ 2 / (π * refA ν (y.β s))) := by rw [div_div, mul_comm (refA ν (y.β s)) π]
          _ = (y.state s).lam ρ / Real.sqrt (π * refA ν (y.β s)) := by
              rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hlam0.le]
      have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ 8 / r)
      refine hmul.trans_eq ?_
      rw [hXeq]
      have hden0 : Real.sqrt (π * refA ν (y.β s)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ha0)).ne'
      field_simp [hD0.ne', hlam0.ne', hden0]
    dsimp only [C0] at h3
    linarith only [h1, h2, h3, h4]
  -- Bound remote part (`Y ∈ BXᶜ`)
  have hfar : |∫ Y in BXᶜ, heatKernel hr_lag (X - Y) * g Y| ≤
      Ctail1 * Real.exp (-(pExp ρ + 2) * refA ν (y.β s)) +
      Ctail2 * Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) := by
    have hqΘ_eq : (y.state s).q * (y.state s).Theta ρ = (ρ : ℝ) * (y.state s).B ρ := by
      have hq_eq' : (y.state s).q = (ρ : ℝ) * (y.state s).Theta ρ ^ ((ρ : ℝ) - 1) := hq_eq
      have hΘB' : (y.state s).Theta ρ ^ (ρ : ℝ) = (y.state s).B ρ := hΘB
      rw [hq_eq', ← hΘB', mul_assoc, Real.rpow_sub_one hΘ0'.ne']
      field_simp [hΘ0'.ne']
    have hB_le : (y.state s).B ρ ≤ (2 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Real.exp (pExp ρ * refA ν (y.β s)) := by
      have hβ_exp : y.β s ≤ Real.exp (refA ν (y.β s)) :=
        calc y.β s = Real.exp (Real.log (y.β s)) := (Real.exp_log hβ0).symm
          _ ≤ Real.exp (refA ν (y.β s)) := Real.exp_le_exp.mpr hst.2.1
      have hdiv : y.β s / ((ρ : ℝ) * y.K s) ≤ (2 / ((ρ : ℝ) * C.Kminus)) * Real.exp (refA ν (y.β s)) := by
        calc y.β s / ((ρ : ℝ) * y.K s)
            ≤ y.β s / ((ρ : ℝ) * (C.Kminus / 2)) :=
              div_le_div_of_nonneg_left hβ0.le (by positivity) (mul_le_mul_of_nonneg_left (hKlo s hs0) hρ0.le)
          _ = (2 / ((ρ : ℝ) * C.Kminus)) * y.β s := by ring
          _ ≤ (2 / ((ρ : ℝ) * C.Kminus)) * Real.exp (refA ν (y.β s)) :=
              mul_le_mul_of_nonneg_left hβ_exp (by positivity)
      unfold ChartState.B chartB
      calc (y.β s / ((ρ : ℝ) * y.K s)) ^ pExp ρ
          ≤ ((2 / ((ρ : ℝ) * C.Kminus)) * Real.exp (refA ν (y.β s))) ^ pExp ρ :=
            Real.rpow_le_rpow (by positivity) hdiv (by linarith)
        _ = (2 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * (Real.exp (refA ν (y.β s))) ^ pExp ρ :=
            Real.mul_rpow (by positivity) (Real.exp_pos _).le
        _ = (2 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Real.exp (pExp ρ * refA ν (y.β s)) := by
            rw [← Real.exp_mul, mul_comm (refA ν (y.β s))]
    have hLr_le : |Lr| ≤ 6 + |Real.log (ν / 2)| + 2 * |Real.log D| := by
      have hbr : |2 * Real.log (refP ν (y.β s)) - (y.state s).Wh| ≤ 6 := by
        have h1 := hst.2.2.2.2.2.2.2.2.1
        have h2 := hh_bd s hs0
        change |2 * Real.log (refP ν (y.β s)) - (calW (y.β s) + 2 * y.h s)| ≤ 6
        have hrew : 2 * Real.log (refP ν (y.β s)) - (calW (y.β s) + 2 * y.h s) =
            (2 * Real.log (refP ν (y.β s)) - calW (y.β s)) - 2 * y.h s := by ring
        rw [hrew]
        have ht := abs_sub (2 * Real.log (refP ν (y.β s)) - calW (y.β s)) (2 * y.h s)
        rw [abs_mul, abs_two] at ht
        linarith only [ht, h1, h2]
      have hrew : Lr = (2 * Real.log (refP ν (y.β s)) - (y.state s).Wh) + Real.log (ν / 2) - 2 * Real.log D := by
        dsimp only [Lr]; ring
      rw [hrew]
      have h1 := abs_sub ((2 * Real.log (refP ν (y.β s)) - (y.state s).Wh) + Real.log (ν / 2)) (2 * Real.log D)
      have h2 := abs_add_le (2 * Real.log (refP ν (y.β s)) - (y.state s).Wh) (Real.log (ν / 2))
      rw [abs_mul, abs_two] at h1
      linarith only [h1, h2, hbr]
    set Mfar : ℝ := (Ccap + 1) * (ρ : ℝ) * ((2 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Real.exp (pExp ρ * refA ν (y.β s))) +
      (6 + |Real.log (ν / 2)| + 2 * |Real.log D|)
    have hMfar_nn : 0 ≤ Mfar := by positivity
    have hg_far : ∀ Y, |g Y| ≤ Mfar := fun Y => by
      have h1 := hg_bdd Y
      have h2 : (y.state s).q * ((Ccap + 1) * (y.state s).Theta ρ) = (Ccap + 1) * ((ρ : ℝ) * (y.state s).B ρ) := by
        rw [← hqΘ_eq]; ring
      have h3 : (Ccap + 1) * ((ρ : ℝ) * (y.state s).B ρ) ≤
          (Ccap + 1) * (ρ : ℝ) * ((2 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * Real.exp (pExp ρ * refA ν (y.β s))) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hB_le (by positivity)
      linarith only [h1, h2, h3, hLr_le]
    have hdom_int : Integrable (fun Y => gaussBound hr_lag (r / 2) (X - Y) * Mfar) :=
      ((integrable_gaussBound hlag_pos (r / 2)).comp_sub_left X).mul_const Mfar
    have h1 : |∫ Y in BXᶜ, heatKernel hr_lag (X - Y) * g Y| ≤
        ∫ Y in BXᶜ, gaussBound hr_lag (r / 2) (X - Y) * Mfar := by
      calc |∫ Y in BXᶜ, heatKernel hr_lag (X - Y) * g Y|
          ≤ ∫ Y in BXᶜ, |heatKernel hr_lag (X - Y) * g Y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun Y => heatKernel hr_lag (X - Y) * g Y)
        _ ≤ ∫ Y in BXᶜ, gaussBound hr_lag (r / 2) (X - Y) * Mfar := by
            refine setIntegral_mono_on hint_g.norm.integrableOn hdom_int.integrableOn
              measurableSet_Icc.compl fun Y hY => ?_
            rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
            have hXY_ge : r / 2 ≤ |X - Y| := by
              by_contra hlt; push Not at hlt
              have h := abs_le.mp hlt.le
              exact hY ⟨by linarith only [h.2], by linarith only [h.1]⟩
            exact mul_le_mul (heatKernel_le_gaussBound hlag_pos (by positivity) hXY_ge) (hg_far Y)
              (abs_nonneg _) (gaussBound_nonneg _ _ _)
    have h2 : (∫ Y in BXᶜ, gaussBound hr_lag (r / 2) (X - Y) * Mfar) ≤
        ∫ Y, gaussBound hr_lag (r / 2) (X - Y) * Mfar :=
      setIntegral_le_integral hdom_int (Eventually.of_forall fun Y =>
        mul_nonneg (gaussBound_nonneg _ _ _) hMfar_nn)
    have h3 : (∫ Y, gaussBound hr_lag (r / 2) (X - Y) * Mfar) =
        √2 * Real.exp (-(r / 2) ^ 2 / (8 * hr_lag)) * Mfar := by
      rw [integral_mul_const, integral_sub_left_eq_self (gaussBound hr_lag (r / 2)) volume X,
        integral_gaussBound hlag_pos (r / 2)]
    have hexp_le : Real.exp (-(r / 2) ^ 2 / (8 * hr_lag)) ≤ Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) := by
      apply Real.exp_le_exp.mpr
      have hnum : (D ^ 2 / 32) * refA ν (y.β s) ≤ (r / 2) ^ 2 / (8 * hr_lag) := by
        rw [hXeq, show (D * (y.state s).lam ρ / 2) ^ 2 / (8 * hr_lag) =
            (D ^ 2 / 32) * ((y.state s).lam ρ ^ 2 / hr_lag) by field_simp [hlag_pos.ne']; ring]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [le_div_iff₀ hlag_pos]
        exact (mul_comm _ _).trans_le ((le_div_iff₀ ha0).mp hlag_le)
      rw [neg_div, neg_mul]
      linarith only [hnum]
    have h4 : √2 * Real.exp (-(r / 2) ^ 2 / (8 * hr_lag)) * Mfar ≤
        Ctail1 * Real.exp (-(pExp ρ + 2) * refA ν (y.β s)) +
        Ctail2 * Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) := by
      have hmul : √2 * Real.exp (-(r / 2) ^ 2 / (8 * hr_lag)) * Mfar ≤
          √2 * Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) * Mfar :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg 2)) hMfar_nn
      refine hmul.trans ?_
      have hexp_split : Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) * Real.exp (pExp ρ * refA ν (y.β s)) ≤
          Real.exp (-(pExp ρ + 2) * refA ν (y.β s)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hDsq, ha0]
      have hterm1 : Ctail1 * (Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) * Real.exp (pExp ρ * refA ν (y.β s))) ≤
          Ctail1 * Real.exp (-(pExp ρ + 2) * refA ν (y.β s)) :=
        mul_le_mul_of_nonneg_left hexp_split (by positivity)
      have hrewM : √2 * Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) * Mfar =
          Ctail1 * (Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) * Real.exp (pExp ρ * refA ν (y.β s))) +
          Ctail2 * Real.exp (-(D ^ 2 / 32) * refA ν (y.β s)) := by
        dsimp only [Mfar, Ctail1, Ctail2]; ring
      linarith only [hrewM, hterm1]
    linarith only [h1, h2, h3, h4]
  have htri := abs_add_le (∫ Y in BX, heatKernel hr_lag (X - Y) * g Y)
    (∫ Y in BXᶜ, heatKernel hr_lag (X - Y) * g Y)
  linarith only [htri, hnear, hfar, hlip_sm, hv_sm, ht1_sm, ht2_sm, hε]

/-! ### 2. Piece II: Local post-`τ_r` source integral on `|Y - X| ≤ r / 2` -/

set_option maxHeartbeats 1200000 in
/-- **Piece II**: along `s_r(X)` with `|X| = D * λ(s_r X)`, the local post-`τ_r` source
contribution satisfies
`q_r * ∫_{Ioo τ_r τinf ×ˢ Icc (X - r/2) (X + r/2)} G(τinf - σ, X - Y) S(σ, Y) → 0`
as `X → 0, X ≠ 0`. -/
theorem piece2_local_source_tendsto_zero {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {M₀ Nδ Nn : PosPoly} {Cstar S0 Ccap : ℝ}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj} {s_r : ℝ → ℝ} {s₁ : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) (hCstar : 0 < Cstar)
    (hs₁ : 1 ≤ s₁)
    (hK_hi : ∀ s ≥ 0, y.K s ≤ C.Kplus)
    (hh_bd : ∀ s ≥ 0, |y.h s| ≤ 1 / 4)
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s)
    (hH2 : ∀ s ≥ 0, RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y 0 s)
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1)
    (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hlam_anti : StrictAntiOn (fun s => (y.state s).lam ρ) (Ici s₁))
    (hlam_cont : ContinuousOn (fun s => (y.state s).lam ρ) (Ici 0))
    (hlam_deriv : ∀ t > 0, HasDerivAt (fun r => (y.state r).lam ρ) (-(y.aEff ν t * (y.state t).lam ρ)) t)
    (haeff_lo : ∀ s ≥ s₁, refA ν (y.β s) / 2 ≤ y.aEff ν s)
    (hq_mono_on : MonotoneOn (fun s => (y.state s).q) (Ici 0))
    (hInt_duh : ∀ X : ℝ, X ≠ 0 → ∀ a ∈ Ico 0 τinf,
      IntegrableOn (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) *
          (F p.1 p.2 * expPow ρ (T p.1 p.2))) (Ioo a τinf ×ˢ univ))
    (hτ0 : y.τ 0 = 0)
    (hsr_lim : Tendsto s_r (𝓝[≠] 0) atTop)
    (hsr_gt : ∀ᶠ X in 𝓝[≠] 0, s₁ < s_r X)
    (hsr_eq : ∀ᶠ X in 𝓝[≠] 0, |X| = termD ρ * (y.state (s_r X)).lam ρ) :
    Tendsto (fun X =>
      (y.state (s_r X)).q *
        ∫ p in Ioo (y.τ (s_r X)) τinf ×ˢ Icc (X - |X| / 2) (X + |X| / 2),
          heatKernel (τinf - p.1) (X - p.2) * (F p.1 p.2 * expPow ρ (T p.1 p.2)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  have hR : 0 < C.R := C.hR_pos
  have hKh0 : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  have hJf_nn : 0 ≤ C.Jf := by linarith [C.hH, C.hJf]
  set D : ℝ := termD ρ
  have hD6 : 6 ≤ D := termD_ge_six ρ
  have hD0 : 0 < D := termD_pos ρ
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  obtain ⟨hτ_mono, hτ_lt, hτ_img⟩ := chartTraj_tau_strictMono_and_image hChart hτlim
  have hβ_lim : Tendsto (fun X => y.β (s_r X)) (𝓝[≠] 0) atTop := hChart.tendsto_beta.comp hsr_lim
  -- Threshold `β_loc` so for all `β ≥ β_loc`:
  -- (a) `β ≥ β_st`, `β ≥ 1000`, `B ≥ (β / (ρ K_+))^p ≥ 10`,
  -- (b) `bh ≤ 2`,
  -- (c) `(Nδ * M₀)(3 log β) * β^{-(p - 1) / 2} ≤ 1 / (2 ^ ρ + 1)` (so `2 ^ ρ * δ ≤ 1` AND `δ(s) ≤ β(s)^{-(p-1)/2}`)
  have hB_lim : Tendsto (fun β : ℝ => (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < pExp ρ)).comp (tendsto_id.atTop_div_const (mul_pos hρ0 hKp))
  have hbh_lim : Tendsto (fun β : ℝ => (C.Kh + 2) * (2 * Real.log β) / β) atTop (𝓝 0) := by
    have h0 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
      simpa only [pow_one, id_eq] using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
    simpa only [mul_zero] using (h0.const_mul (2 * (C.Kh + 2))).congr fun β => by ring
  have hδhalf_lim : Tendsto (fun β : ℝ => (Nδ.mul M₀).eval (3 * Real.log β) * β ^ (-((pExp ρ - 1) / 2)))
      atTop (𝓝 0) :=
    (Nδ.mul M₀).tendsto_eval_three_log_mul_rpow_neg (by linarith : 0 < (pExp ρ - 1) / 2)
  have hev_β : ∀ᶠ β : ℝ in atTop,
      β_st ≤ β ∧ (1000 : ℝ) ≤ β ∧
      (10 : ℝ) ≤ (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ∧
      (C.Kh + 2) * (2 * Real.log β) / β ≤ 1 / 2 ∧
      (Nδ.mul M₀).eval (3 * Real.log β) * β ^ (-((pExp ρ - 1) / 2)) ≤ 1 / ((2 : ℝ) ^ ρ + 1) := by
    filter_upwards [eventually_ge_atTop (max β_st 1000),
      hB_lim.eventually (eventually_ge_atTop (10 : ℝ)),
      hbh_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hδhalf_lim.eventually (Iic_mem_nhds (by positivity : 0 < 1 / ((2 : ℝ) ^ ρ + 1)))]
      with β h1 h2 h3 h4
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2, h3, h4⟩
  obtain ⟨β_loc, hβ_loc⟩ := eventually_atTop.mp hev_β
  -- Target upper bound `C_loc * (y.β (s_r X)) ^ (-(pExp ρ - 1)) → 0`
  set Cloc : ℝ := (2 * Cstar * Real.exp 1 / ν) * (4 / Real.sqrt D)
  have hCloc_pos : 0 < Cloc := by positivity
  have htop_lim : Tendsto (fun X => Cloc * (y.β (s_r X)) ^ (-(pExp ρ - 1))) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hp1)
    simpa only [Function.comp_def, mul_zero] using (h1.comp hβ_lim).const_mul Cloc
  have hX_small : ∀ᶠ X in 𝓝[≠] (0 : ℝ), |X| ≤ C.R := by
    have hball : Metric.ball (0 : ℝ) C.R ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hR
    filter_upwards [nhdsWithin_le_nhds hball] with X hX
    exact le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hX)
  refine squeeze_zero' ?_ ?_ htop_lim
  · -- Nonnegativity eventually on `𝓝[≠] 0`
    filter_upwards [self_mem_nhdsWithin, hsr_gt] with X _ hsr1
    have hs0 : 0 ≤ s_r X := by linarith only [hs₁, hsr1]
    have hβ_pos : 0 < y.β (s_r X) := by linarith only [hChart.β_gt_one (s_r X) hs0]
    have hq0 : 0 < (y.state (s_r X)).q := div_pos hβ_pos (hChart.K_pos hs0)
    refine mul_nonneg hq0.le (setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Icc) fun p hp => ?_)
    have hσ0 : 0 ≤ p.1 := by
      have h1 : y.τ 0 ≤ y.τ (s_r X) := hτ_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs0) hs0
      linarith only [hτ0, h1, hp.1.1]
    obtain ⟨S', hS'⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hp.1.2))
    have hctx' := hCtx (max S' 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    exact mul_nonneg (heatKernel_nonneg _ _)
      (mul_nonneg (hctx'.nonneg_F p.1 ⟨hσ0, hS' _ (le_trans (le_max_left _ _) (by linarith))⟩ p.2)
        (expPow_pos ρ _).le)
  · -- Upper bound eventually on `𝓝[≠] 0`
    filter_upwards [self_mem_nhdsWithin, hsr_gt, hsr_eq, hX_small,
      hβ_lim.eventually (eventually_ge_atTop β_loc)] with X hXne hsr1 hXeq hXR hβge
    set s₀ := s_r X
    set r := |X|
    have hr : 0 < r := abs_pos.mpr hXne
    have hs₀_0 : 0 ≤ s₀ := by linarith only [hs₁, hsr1]
    set τr := y.τ s₀
    have hτr_mem : τr ∈ Ico 0 τinf :=
      ⟨by have := hτ_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs₀_0) hs₀_0; linarith only [hτ0, this],
       hτ_lt s₀ hs₀_0⟩
    set BX : Set ℝ := Icc (X - r / 2) (X + r / 2)
    let src : ℝ → ℝ → ℝ := fun σ Y => F σ Y * expPow ρ (T σ Y)
    -- Step 1: Fubini + change of variables `σ = y.τ s` (`s ∈ Ioi s₀`)
    have hint_BX : IntegrableOn (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2)
        (Ioo τr τinf ×ˢ BX) :=
      (hInt_duh X hXne τr hτr_mem).mono_set (prod_mono Subset.rfl (subset_univ BX))
    have hm_BX : (volume.restrict (Ioo τr τinf ×ˢ BX) : Measure (ℝ × ℝ)) =
        (volume.restrict (Ioo τr τinf)).prod (volume.restrict BX) := by
      rw [Measure.prod_restrict]; rfl
    have hint_prod : Integrable (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2)
        ((volume.restrict (Ioo τr τinf)).prod (volume.restrict BX)) := by
      rwa [IntegrableOn, hm_BX] at hint_BX
    have hFub : (∫ p in Ioo τr τinf ×ˢ BX, heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2) =
        ∫ σ in Ioo τr τinf, ∫ Y in BX, heatKernel (τinf - σ) (X - Y) * src σ Y := by
      rw [hm_BX, integral_prod _ hint_prod]
    let innerF : ℝ → ℝ := fun σ => ∫ Y in BX, heatKernel (τinf - σ) (X - Y) * src σ Y
    have hinner_int : IntegrableOn innerF (Ioo τr τinf) := hint_prod.integral_prod_left
    have hcov : (∫ σ in Ioo τr τinf, innerF σ) =
        ∫ s in Ioi s₀, ((y.state s).lam ρ) ^ 2 * innerF (y.τ s) := by
      rw [← hτ_img s₀ hs₀_0, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun s hs => ((hChart.deriv_τ s (by linarith [mem_Ioi.mp hs])).congr_deriv
          (chartState_lam_sq ρ (y.state s)).symm).hasDerivWithinAt)
        (hτ_mono.injOn.mono fun s hs => mem_Ici.mpr (by linarith [mem_Ioi.mp hs]))]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [smul_eq_mul, abs_of_nonneg (sq_nonneg _)]
    have hpb_int : IntegrableOn (fun s => ((y.state s).lam ρ) ^ 2 * innerF (y.τ s)) (Ioi s₀) := by
      have h1 : IntegrableOn innerF (y.τ '' Ioi s₀) := by rwa [hτ_img s₀ hs₀_0]
      have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun s hs => ((hChart.deriv_τ s (by linarith only [hs₀_0, mem_Ioi.mp hs])).congr_deriv
          (chartState_lam_sq ρ (y.state s)).symm).hasDerivWithinAt)
        (hτ_mono.injOn.mono fun s hs => mem_Ici.mpr (by linarith only [hs₀_0, mem_Ioi.mp hs])) innerF).mp h1
      refine h2.congr_fun (fun s _ => ?_) measurableSet_Ioi
      dsimp only; rw [smul_eq_mul, abs_of_nonneg (sq_nonneg _)]
    -- Step 2: Pointwise bound on `(y.state s₀).q * λ(s)^2 * innerF (y.τ s)` for every `s > s₀`
    set β₀ := y.β s₀
    have hβ₀_pos : 0 < β₀ := by linarith only [(hβ_loc β₀ hβge).2.1]
    set C_X : ℝ := (2 * Cstar * Real.exp 1 / ν) * β₀ ^ (-(pExp ρ - 1))
    let ϕ : ℝ → ℝ := fun s => refA ν (y.β s) * Real.sqrt ((y.state s).lam ρ / r)
    have hpt_s : ∀ s > s₀,
        (y.state s₀).q * (((y.state s).lam ρ) ^ 2 * innerF (y.τ s)) ≤ C_X * ϕ s := by
      intro s hs_gt
      have hs0 : 0 ≤ s := by linarith only [hs₀_0, hs_gt]
      have hβ_ge_s₀ : β₀ ≤ y.β s := hChart.strictMonoOn_beta.monotoneOn (mem_Ici.mpr hs₀_0) (mem_Ici.mpr hs0) hs_gt.le
      obtain ⟨hβ_st, hβ_1000, hB10_raw, hbh_sm, hδhalf_sm⟩ := hβ_loc (y.β s) (hβge.trans hβ_ge_s₀)
      have hst := hSt (y.β s) hβ_st ν hν
      have hβ0 : 0 < y.β s := by linarith only [hβ_1000]
      have hK0 : 0 < y.K s := hChart.K_pos hs0
      have ha0 : 0 < refA ν (y.β s) := by linarith only [hst.1]
      have hP0 : 0 < refP ν (y.β s) := by linarith only [hst.2.2.2.2.2.2.2.1]
      have hP1 : 1 ≤ refP ν (y.β s) := by linarith only [hst.2.2.2.2.2.1, hβ_1000]
      have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
      have hq0 : 0 < (y.state s).q := div_pos hβ0 hK0
      have hB10 : 10 ≤ (y.state s).B ρ := by
        refine hB10_raw.trans ?_
        unfold ChartState.B chartB
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left (hK_hi s hs0) hρ0.le))
          (by linarith)
      have hB0 : 0 < (y.state s).B ρ := by linarith only [hB10]
      -- `bh ≤ 2`
      have hbh_le2 : cutPoint C.Kh (refP ν (y.β s)) ≤ 2 := by
        have hPβ : y.β s ≤ refP ν (y.β s) := hst.2.2.2.2.2.1
        have hP_le6 : refP ν (y.β s) ≤ 6 * y.β s * Real.log (y.β s) := by
          nlinarith only [hst.2.2.2.2.2.2.1, hst.2.2.1, hβ0]
        have h6l : 6 * Real.log (y.β s) ≤ y.β s := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < y.β s / 12)
          have h2 : Real.log (y.β s / 12) = Real.log (y.β s) - Real.log 12 := Real.log_div hβ0.ne' (by norm_num)
          have h3 : Real.log 12 ≤ 3 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [this]
            exact (by norm_num : (12 : ℝ) ≤ (2.7 : ℝ) ^ 3).trans
              (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3)
          linarith only [h1, h2, h3, hβ_1000]
        have hlogP2 : Real.log (refP ν (y.β s)) ≤ 2 * Real.log (y.β s) := by
          have h := Real.log_le_log hP0 (by nlinarith only [hP_le6, h6l, hβ0] : refP ν (y.β s) ≤ (y.β s) ^ 2)
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hlog1 : 1 ≤ Real.log (y.β s) := by
          have := Real.log_le_log (Real.exp_pos 1)
            (Real.exp_one_lt_d9.le.trans (by linarith only [hβ_1000] : (2.7182818286 : ℝ) ≤ y.β s))
          rwa [Real.log_exp] at this
        have hc0 := innerC0_bounds
        unfold cutPoint
        have hnum : C.Kh * Real.log (refP ν (y.β s)) - innerC0 ≤ (C.Kh + 2) * (2 * Real.log (y.β s)) := by
          nlinarith only [hlogP2, hKh0, hc0.1, hlog1]
        have hdiv : (C.Kh * Real.log (refP ν (y.β s)) - innerC0) / refP ν (y.β s) ≤ 1 / 2 :=
          ((div_le_div_of_nonneg_right hnum hP0.le).trans
            (div_le_div_of_nonneg_left (by nlinarith only [hKh0, hlog1]) hβ0 hPβ)).trans hbh_sm
        linarith only [hdiv]
      -- `δ(s) ≤ β(s)^{-(p-1)/2} / (2^ρ + 1) ≤ β₀^{-(p-1)/2}` and `2^ρ * δ(s) ≤ 1`
      set δs := Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)
      have hδs_nn : 0 ≤ δs := mul_nonneg (Nδ.eval_nonneg ha0.le)
        (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
      have hδs_bd : δs ≤ (1 / ((2 : ℝ) ^ ρ + 1)) * (y.β s) ^ (-((pExp ρ - 1) / 2)) := by
        have heq : δs = ((Nδ.mul M₀).eval (refA ν (y.β s)) * (y.β s) ^ (-((pExp ρ - 1) / 2))) *
            (y.β s) ^ (-((pExp ρ - 1) / 2)) := by
          simp only [δs, deltaScale, PosPoly.eval_mul]
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hβ0,
            show -((pExp ρ - 1) / 2) + -((pExp ρ - 1) / 2) = 1 - pExp ρ by ring]
        rw [heq]
        have h1 : (Nδ.mul M₀).eval (refA ν (y.β s)) * (y.β s) ^ (-((pExp ρ - 1) / 2)) ≤ 1 / ((2 : ℝ) ^ ρ + 1) :=
          (mul_le_mul_of_nonneg_right ((Nδ.mul M₀).eval_mono ha0.le hst.2.2.1)
            (Real.rpow_nonneg hβ0.le _)).trans hδhalf_sm
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβ0.le _)
      have h2ρ_δs : (2 : ℝ) ^ ρ * δs ≤ 1 := by
        have hpow_le1 : (y.β s) ^ (-((pExp ρ - 1) / 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hβ_1000]) (by linarith only [hp1])
        have h1 : δs ≤ 1 / ((2 : ℝ) ^ ρ + 1) := by
          have := hδs_bd.trans (mul_le_mul_of_nonneg_left hpow_le1 (by positivity))
          rwa [mul_one] at this
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ρ)
        refine h2.trans ?_
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ρ + 1 := by positivity
        rw [mul_one_div, div_le_one hpos2]; linarith
      have hδs_sq : δs ^ 2 ≤ β₀ ^ (-(pExp ρ - 1)) := by
        have h1 : δs ≤ β₀ ^ (-((pExp ρ - 1) / 2)) := by
          have h2 : (1 / ((2 : ℝ) ^ ρ + 1)) * (y.β s) ^ (-((pExp ρ - 1) / 2)) ≤
              (y.β s) ^ (-((pExp ρ - 1) / 2)) := by
            have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ ρ := by positivity
            have hinv : 1 / ((2 : ℝ) ^ ρ + 1) ≤ 1 := by
              rw [div_le_one (by linarith only [h2nn])]; linarith only [h2nn]
            have hnn := Real.rpow_nonneg hβ0.le (-((pExp ρ - 1) / 2))
            nlinarith only [hinv, hnn]
          have h3 : (y.β s) ^ (-((pExp ρ - 1) / 2)) ≤ β₀ ^ (-((pExp ρ - 1) / 2)) :=
            Real.rpow_le_rpow_of_nonpos hβ₀_pos hβ_ge_s₀ (by linarith only [hp1])
          exact hδs_bd.trans (h2.trans h3)
        calc δs ^ 2 ≤ (β₀ ^ (-((pExp ρ - 1) / 2))) ^ 2 := pow_le_pow_left₀ hδs_nn h1 2
          _ = β₀ ^ (-(pExp ρ - 1)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hβ₀_pos.le]; congr 1; push_cast; ring
      -- Bound `λ(s)^2 * src (y.τ s) Y` uniformly for `Y ∈ BX`!
      have hctx_s := hCtx (s + 1) (by linarith)
      have hτs_mem : y.τ s ∈ Ico 0 (y.τ ((s + 1) + 1)) := hctx_s.τ_mem s ⟨hs0, by linarith⟩
      obtain ⟨hΘ0, hq_eq, hΘB⟩ := DynCold.theta_facts hρ hβ0 hK0
      have hΘ0' : 0 < (y.state s).Theta ρ := hΘ0
      have hqΘ : (y.state s).q * (y.state s).Theta ρ = (ρ : ℝ) * (y.state s).B ρ := by
        have hq_eq' : (y.state s).q = (ρ : ℝ) * (y.state s).Theta ρ ^ ((ρ : ℝ) - 1) := hq_eq
        have hΘB' : (y.state s).Theta ρ ^ (ρ : ℝ) = (y.state s).B ρ := hΘB
        rw [hq_eq', ← hΘB', mul_assoc, Real.rpow_sub_one hΘ0'.ne']; field_simp [hΘ0'.ne']
      have hlam_lt : (y.state s).lam ρ < (y.state s₀).lam ρ :=
        hlam_anti (mem_Ici.mpr hsr1.le) (mem_Ici.mpr (by linarith only [hsr1, hs_gt])) hs_gt
      have hsrc_pt : ∀ Y ∈ BX,
          ((y.state s).lam ρ) ^ 2 * src (y.τ s) Y ≤
            ((2 * Cstar * Real.exp 1 / ((y.state s).q * ν)) * β₀ ^ (-(pExp ρ - 1))) * ϕ s := by
        intro Y hY
        have hXY_le : |Y - X| ≤ r / 2 := abs_le.mpr ⟨by linarith [hY.1], by linarith [hY.2]⟩
        have hY_lo : r / 2 ≤ |Y| := by
          have h1 : |X| - |Y| ≤ |Y - X| := by
            have := abs_sub_abs_le_abs_sub X Y; rwa [abs_sub_comm] at this
          linarith only [h1, hXY_le]
        have hY_hi : |Y| ≤ 3 * r / 2 := by
          have := abs_sub_abs_le_abs_sub Y X; linarith only [this, hXY_le]
        set x := |Y| / (y.state s).lam ρ
        have hx_pos : 0 < x := div_pos (lt_of_lt_of_le (by positivity) hY_lo) hlam0
        have hx_ge3 : 3 ≤ x := by
          dsimp only [x]; rw [le_div_iff₀ hlam0]
          have h1 : 3 * (y.state s).lam ρ ≤ (D / 2) * (y.state s).lam ρ := by nlinarith only [hD6, hlam0]
          have h2 : (D / 2) * (y.state s).lam ρ ≤ (D / 2) * (y.state s₀).lam ρ := by nlinarith only [hD0, hlam_lt]
          linarith only [h1, h2, hXeq, hY_lo]
        have hx_2Xi : x ≤ 2 * (y.state s).Xi ρ C.R := by
          unfold ChartState.Xi; dsimp only [x]
          rw [show 2 * (C.R / (y.state s).lam ρ) = (2 * C.R) / (y.state s).lam ρ by ring]
          have hY_le2R : |Y| ≤ 2 * C.R := by linarith only [hY_hi, hXR, hr]
          exact div_le_div_of_nonneg_right hY_le2R hlam0.le
        have hN3 := (hH2 s hs0 s ⟨hs0, le_rfl⟩).1.2.2.1 x
          ⟨by change cutPoint C.Kh (refP ν (y.β s)) ≤ x; linarith only [hbh_le2, hx_ge3], hx_2Xi⟩
        have hsrc_even : src (y.τ s) Y = src (y.τ s) ((y.state s).lam ρ * x) := by
          have hmul : (y.state s).lam ρ * x = |Y| := mul_div_cancel₀ _ hlam0.ne'
          rw [hmul]; dsimp only [src]
          rcases le_total 0 Y with hYnn | hYnp
          · rw [abs_of_nonneg hYnn]
          · rw [abs_of_nonpos hYnp, hctx_s.even_F (y.τ s) hτs_mem Y, hctx_s.even_T (y.τ s) hτs_mem Y]
        rw [hsrc_even]
        set yh := (y.state s).yh ν x
        set v := (y.state s).rawZv ν ρ T x
        set B := (y.state s).B ρ
        set u₁ := 1 + yh / ((ρ : ℝ) * B)
        set u₂ := 1 + (yh + v) / ((ρ : ℝ) * B)
        have hT_eq_u2 : T (y.τ s) ((y.state s).lam ρ * x) = (y.state s).Theta ρ * u₂ := by
          have hv_def : v = (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) - yh := by
            unfold v yh ChartState.rawZv ChartState.yh
            have hτs : (y.state s).τ = y.τ s := rfl
            rw [hτs]; ring
          dsimp only [u₂]
          rw [← hqΘ]
          field_simp [hq0.ne', hΘ0'.ne']
          linarith only [hv_def]
        have hTpow : T (y.τ s) ((y.state s).lam ρ * x) ^ ρ = B * u₂ ^ ρ := by
          rw [hT_eq_u2, mul_pow]
          have hΘpow : (y.state s).Theta ρ ^ ρ = B := by
            rw [← Real.rpow_natCast]; exact hΘB
          rw [hΘpow]
        -- Exact algebraic identity: `λ² * S = (fullFuel / (q * ν)) * E0 * exp(B * (u₂^ρ - u₁^ρ))`
        set E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B yh)
        have hE0_pos : 0 < E0 := mul_pos (Real.exp_pos _) (Real.exp_pos _)
        have halg : ((y.state s).lam ρ) ^ 2 * src (y.τ s) ((y.state s).lam ρ * x) =
            ((y.state s).fullFuel ν ρ F x / ((y.state s).q * ν)) * E0 * Real.exp (B * (u₂ ^ ρ - u₁ ^ ρ)) := by
          have hF_eq : F (y.τ s) ((y.state s).lam ρ * x) = (y.state s).fullFuel ν ρ F x / ((y.state s).q * ν) := by
            unfold ChartState.fullFuel
            change F (y.τ s) ((y.state s).lam ρ * x) =
              (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x) / ((y.state s).q * ν)
            field_simp [hq0.ne', hν0.ne']
          have hlam2_eq : ((y.state s).lam ρ) ^ 2 = Real.exp ((y.state s).Wh - B) := by
            rw [chartState_lam_sq]
            change Real.exp (2 * y.h s) * Real.exp (calW (y.β s) - B) =
              Real.exp (calW (y.β s) + 2 * y.h s - B)
            rw [← Real.exp_add]; congr 1; ring
          have hexp_eq : Real.exp ((y.state s).Wh - B) * expPow ρ (T (y.τ s) ((y.state s).lam ρ * x)) =
              E0 * Real.exp (B * (u₂ ^ ρ - u₁ ^ ρ)) := by
            unfold expPow E0 profEvalE lawQB
            rw [hTpow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            have hyh_def : yh = profW ν (y.β s) x - (y.state s).Wh := rfl
            dsimp only [u₁]
            linarith only [hyh_def, show B * (u₁ ^ ρ - 1) - yh + B * (u₂ ^ ρ - u₁ ^ ρ) =
              -B - yh + B * u₂ ^ ρ by ring]
          dsimp only [src]
          rw [hF_eq, hlam2_eq]
          calc Real.exp ((y.state s).Wh - B) *
                ((y.state s).fullFuel ν ρ F x / ((y.state s).q * ν) * expPow ρ (T (y.τ s) ((y.state s).lam ρ * x)))
              = ((y.state s).fullFuel ν ρ F x / ((y.state s).q * ν)) *
                  (Real.exp ((y.state s).Wh - B) * expPow ρ (T (y.τ s) ((y.state s).lam ρ * x))) := by ring
            _ = _ := by rw [hexp_eq]; ring
        rw [halg]
        -- Bound `exp(B * (u₂^ρ - u₁^ρ)) ≤ exp 1` via `pow_diff_mul_B_le_one`
        have hu2_nn : 0 ≤ u₂ := by
          have hTnn : 0 ≤ T (y.τ s) ((y.state s).lam ρ * x) := hN3.2.2.2.2.2
          rw [hT_eq_u2] at hTnn
          exact nonneg_of_mul_nonneg_right hTnn hΘ0'
        have hu2_le2 : u₂ ≤ 2 := by
          have hyh_le6 : yh ≤ 6 := by
            have hw5 := hst.2.2.2.2.2.2.2.2.2.1 x hx_pos.le
            have hh := (abs_le.mp (hh_bd s hs0)).1
            change profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) ≤ 6
            linarith only [hw5, hh]
          have hv_le1 : v ≤ 1 := by
            have hv2 : v ≤ 2 * δs := hN3.2.2.2.2.1
            have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ρ := by
              calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                _ ≤ (2 : ℝ) ^ ρ := pow_le_pow_right₀ (by norm_num) hρ
            nlinarith only [hv2, h2ρ_δs, h4, hδs_nn]
          dsimp only [u₂]
          have hdiv : (yh + v) / ((ρ : ℝ) * B) ≤ 1 := by
            rw [div_le_one (mul_pos hρ0 hB0)]; nlinarith only [hyh_le6, hv_le1, hρ2, hB10]
          linarith only [hdiv]
        have hG_le : Real.exp (B * (u₂ ^ ρ - u₁ ^ ρ)) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          exact pow_diff_mul_B_le_one hρ (by linarith only [hB10]) hδs_nn h2ρ_δs hu2_nn hu2_le2
            hN3.2.2.2.2.1 (by dsimp only [u₁, u₂]; ring)
        -- Bound `fullFuel * E0 ≤ 2 * Cstar * a * δs^2 * √(λ / r)` using `(N3)`
        have hFE_le : (y.state s).fullFuel ν ρ F x * E0 ≤
            2 * Cstar * refA ν (y.β s) * δs ^ 2 * Real.sqrt ((y.state s).lam ρ / r) := by
          have hff := hN3.2.1
          have hmul : (y.state s).fullFuel ν ρ F x * E0 ≤
              Cstar * refA ν (y.β s) * δs ^ 2 * (refP ν (y.β s)) ^ (-C.Jf) * E0⁻¹ *
                Real.sqrt (cutPoint C.Kh (refP ν (y.β s)) / x) * E0 :=
            mul_le_mul_of_nonneg_right hff hE0_pos.le
          have hsimp : Cstar * refA ν (y.β s) * δs ^ 2 * (refP ν (y.β s)) ^ (-C.Jf) * E0⁻¹ *
              Real.sqrt (cutPoint C.Kh (refP ν (y.β s)) / x) * E0 =
              Cstar * refA ν (y.β s) * δs ^ 2 * (refP ν (y.β s)) ^ (-C.Jf) *
              Real.sqrt (cutPoint C.Kh (refP ν (y.β s)) / x) := by
            field_simp [hE0_pos.ne']
          rw [hsimp] at hmul
          have hP_le1 : (refP ν (y.β s)) ^ (-C.Jf) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hJf_nn])
          have hrad : Real.sqrt (cutPoint C.Kh (refP ν (y.β s)) / x) ≤ 2 * Real.sqrt ((y.state s).lam ρ / r) := by
            have h1 : cutPoint C.Kh (refP ν (y.β s)) / x ≤ 4 * ((y.state s).lam ρ / r) := by
              have hx_lo' : r / (2 * (y.state s).lam ρ) ≤ x := by
                dsimp only [x]; rw [div_mul_eq_div_div]; exact div_le_div_of_nonneg_right hY_lo hlam0.le
              calc cutPoint C.Kh (refP ν (y.β s)) / x
                  ≤ 2 / (r / (2 * (y.state s).lam ρ)) :=
                    (div_le_div_of_nonneg_right hbh_le2 hx_pos.le).trans
                      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hx_lo')
                _ = 4 * ((y.state s).lam ρ / r) := by field_simp [hr.ne', hlam0.ne']; ring
            calc Real.sqrt (cutPoint C.Kh (refP ν (y.β s)) / x)
                ≤ Real.sqrt (4 * ((y.state s).lam ρ / r)) := Real.sqrt_le_sqrt h1
              _ = 2 * Real.sqrt ((y.state s).lam ρ / r) := by
                  rw [Real.sqrt_mul (by norm_num),
                    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have hbase_nn : 0 ≤ Cstar * refA ν (y.β s) * δs ^ 2 := by positivity
          calc (y.state s).fullFuel ν ρ F x * E0
              ≤ Cstar * refA ν (y.β s) * δs ^ 2 * (refP ν (y.β s)) ^ (-C.Jf) *
                  Real.sqrt (cutPoint C.Kh (refP ν (y.β s)) / x) := hmul
            _ ≤ Cstar * refA ν (y.β s) * δs ^ 2 * 1 * (2 * Real.sqrt ((y.state s).lam ρ / r)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hP_le1 hbase_nn) hrad (Real.sqrt_nonneg _)
                  (by linarith only [hbase_nn])
            _ = 2 * Cstar * refA ν (y.β s) * δs ^ 2 * Real.sqrt ((y.state s).lam ρ / r) := by ring
        -- Combine!
        have hff_nn : 0 ≤ (y.state s).fullFuel ν ρ F x := hN3.1
        calc ((y.state s).fullFuel ν ρ F x / ((y.state s).q * ν)) * E0 * Real.exp (B * (u₂ ^ ρ - u₁ ^ ρ))
            = (((y.state s).fullFuel ν ρ F x * E0) / ((y.state s).q * ν)) * Real.exp (B * (u₂ ^ ρ - u₁ ^ ρ)) := by ring
          _ ≤ ((2 * Cstar * refA ν (y.β s) * δs ^ 2 * Real.sqrt ((y.state s).lam ρ / r)) / ((y.state s).q * ν)) *
                Real.exp 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hFE_le (mul_pos hq0 hν0).le) hG_le (Real.exp_pos _).le (by positivity)
          _ ≤ ((2 * Cstar * refA ν (y.β s) * β₀ ^ (-(pExp ρ - 1)) * Real.sqrt ((y.state s).lam ρ / r)) /
                ((y.state s).q * ν)) * Real.exp 1 := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos 1).le
              apply div_le_div_of_nonneg_right _ (mul_pos hq0 hν0).le
              have hfac_nn : 0 ≤ 2 * Cstar * refA ν (y.β s) := by positivity
              have h1 := mul_le_mul_of_nonneg_left hδs_sq hfac_nn
              exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = ((2 * Cstar * Real.exp 1 / ((y.state s).q * ν)) * β₀ ^ (-(pExp ρ - 1))) * ϕ s := by
              dsimp only [ϕ]; ring
      -- Integrate `heatKernel (τinf - y.τ s) (X - Y)` over `Y ∈ BX` (`≤ 1`) and use `q(s₀) ≤ q(s)`!
      have hlag_s : 0 < τinf - y.τ s := sub_pos.mpr (hτ_lt s hs0)
      set Ms := ((2 * Cstar * Real.exp 1 / ((y.state s).q * ν)) * β₀ ^ (-(pExp ρ - 1))) * ϕ s
      have hMs_nn : 0 ≤ Ms := by positivity
      have hk_int : Integrable (fun Y => heatKernel (τinf - y.τ s) (X - Y) * Ms) :=
        ((integrable_heatKernel hlag_s).comp_sub_left X).mul_const Ms
      have hsrc_c_s : Continuous (src (y.τ s)) := by
        have hFσ : Continuous (F (y.τ s)) := hctx_s.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
          fun Y => ⟨hτs_mem, mem_univ Y⟩
        have hTσ : Continuous (T (y.τ s)) := hctx_s.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
          fun Y => ⟨hτs_mem, mem_univ Y⟩
        exact hFσ.mul ((Real.continuous_exp.comp (continuous_pow ρ)).comp hTσ)
      have hint_Y : IntegrableOn (fun Y => ((y.state s).lam ρ) ^ 2 * (heatKernel (τinf - y.τ s) (X - Y) * src (y.τ s) Y)) BX := by
        have hk_c : Continuous (fun Y => heatKernel (τinf - y.τ s) (X - Y)) := by unfold heatKernel; fun_prop
        exact (continuous_const.mul (hk_c.mul hsrc_c_s)).integrableOn_Icc
      have hinner_bd : ((y.state s).lam ρ) ^ 2 * innerF (y.τ s) ≤ Ms := by
        dsimp only [innerF]
        rw [← integral_const_mul]
        calc (∫ Y in BX, ((y.state s).lam ρ) ^ 2 * (heatKernel (τinf - y.τ s) (X - Y) * src (y.τ s) Y))
            ≤ ∫ Y in BX, heatKernel (τinf - y.τ s) (X - Y) * Ms := by
              refine setIntegral_mono_on hint_Y hk_int.integrableOn measurableSet_Icc fun Y hY => ?_
              have hrew : ((y.state s).lam ρ) ^ 2 * (heatKernel (τinf - y.τ s) (X - Y) * src (y.τ s) Y) =
                  heatKernel (τinf - y.τ s) (X - Y) * (((y.state s).lam ρ) ^ 2 * src (y.τ s) Y) := by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_left (hsrc_pt Y hY) (heatKernel_nonneg _ _)
          _ ≤ ∫ Y, heatKernel (τinf - y.τ s) (X - Y) * Ms :=
              setIntegral_le_integral hk_int (Eventually.of_forall fun Y => mul_nonneg (heatKernel_nonneg _ _) hMs_nn)
          _ = Ms := by
              rw [integral_mul_const, integral_sub_left_eq_self (heatKernel (τinf - y.τ s)) volume X,
                integral_heatKernel hlag_s, one_mul]
      have hq_mono : (y.state s₀).q ≤ (y.state s).q :=
        hq_mono_on (mem_Ici.mpr hs₀_0) (mem_Ici.mpr hs0) hs_gt.le
      have hq0_s₀ : 0 < (y.state s₀).q := div_pos hβ₀_pos (hChart.K_pos hs₀_0)
      calc (y.state s₀).q * (((y.state s).lam ρ) ^ 2 * innerF (y.τ s))
          ≤ (y.state s₀).q * Ms := mul_le_mul_of_nonneg_left hinner_bd hq0_s₀.le
        _ ≤ (y.state s).q * Ms := mul_le_mul_of_nonneg_right hq_mono hMs_nn
        _ = C_X * ϕ s := by dsimp only [Ms, C_X]; field_simp [hq0.ne', hν0.ne']
    -- Step 3: Antitone barrier `F_bar(t) := (∫ u in s₀..t, ϕ u) + 4 * √(λ(t) / r)` ⇒ `∫ u in s₀..S, ϕ u ≤ 4 / √D`!
    have hϕ_cont : ContinuousOn ϕ (Ici s₀) := by
      have ha_cont : ContinuousOn (fun t => refA ν (y.β t)) (Ici s₀) := fun t ht => by
        have ht0 : 0 ≤ t := by linarith only [hs₀_0, mem_Ici.mp ht]
        have hβ_t : β_st ≤ y.β t :=
          (hβ_loc (y.β t) (hβge.trans (hChart.strictMonoOn_beta.monotoneOn
            (mem_Ici.mpr hs₀_0) (mem_Ici.mpr ht0) (mem_Ici.mp ht)))).1
        obtain ⟨a', ha', _, _⟩ := (hSt (y.β t) hβ_t ν hν).2.2.2.2.2.2.2.2.2.2.2.2.1
        have hcβ : ContinuousOn y.β (Ici s₀) := hChart.cont_β.mono fun u hu => mem_Ici.mpr (by linarith only [hs₀_0, mem_Ici.mp hu])
        exact ha'.continuousAt.comp_continuousWithinAt (hcβ t ht)
      have hsq_cont : ContinuousOn (fun t => Real.sqrt ((y.state t).lam ρ / r)) (Ici s₀) :=
        ((hlam_cont.mono fun u hu => mem_Ici.mpr (by linarith only [hs₀_0, mem_Ici.mp hu])).div_const r).sqrt
      exact ha_cont.mul hsq_cont
    have hϕ_int_bd : ∀ S > s₀, ∫ u in s₀..S, ϕ u ≤ 4 / Real.sqrt D := by
      intro S hS
      let gbar : ℝ → ℝ := fun t => 4 * Real.sqrt ((y.state t).lam ρ / r)
      let Fbar : ℝ → ℝ := fun t => (∫ u in s₀..t, ϕ u) + gbar t
      have hg_deriv : ∀ t > s₀, HasDerivAt gbar (-(2 * y.aEff ν t * Real.sqrt ((y.state t).lam ρ / r))) t := by
        intro t ht
        have hpos : 0 < (y.state t).lam ρ / r := div_pos (Real.exp_pos _) hr
        have hd1 : HasDerivAt (fun u => (y.state u).lam ρ / r)
            (-(y.aEff ν t * (y.state t).lam ρ) / r) t :=
          (hlam_deriv t (by linarith only [hs₁, hsr1, ht])).div_const r
        have hd2 := (hd1.sqrt hpos.ne').const_mul 4
        refine hd2.congr_deriv ?_
        have hsq_pos : 0 < Real.sqrt ((y.state t).lam ρ / r) := Real.sqrt_pos.mpr hpos
        field_simp [hsq_pos.ne', hr.ne']
        rw [Real.sq_sqrt hpos.le]
        field_simp [hr.ne']
        ring
      have hF_anti : AntitoneOn Fbar (Icc s₀ S) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ S) ?_ ?_ ?_
        · have h1 : ContinuousOn (fun t => ∫ u in s₀..t, ϕ u) (Icc s₀ S) := by
            rw [← uIcc_of_le hS.le]
            exact intervalIntegral.continuousOn_primitive_interval (by
              rw [uIcc_of_le hS.le]
              exact (hϕ_cont.mono fun (u : ℝ) (hu : u ∈ Icc s₀ S) => mem_Ici.mpr hu.1).integrableOn_Icc (μ := volume))
          have h2 : ContinuousOn gbar (Icc s₀ S) :=
            continuousOn_const.mul (((hlam_cont.mono fun (u : ℝ) (hu : u ∈ Icc s₀ S) =>
              mem_Ici.mpr (by linarith only [hs₀_0, hu.1])).div_const r).sqrt)
          exact h1.add h2
        · intro t ht; rw [interior_Icc] at ht
          have hint_t : IntervalIntegrable ϕ volume s₀ t :=
            (hϕ_cont.mono fun (u : ℝ) (hu : u ∈ Icc s₀ t) => mem_Ici.mpr hu.1).intervalIntegrable_of_Icc ht.1.le
          have hmeas_t : StronglyMeasurableAtFilter ϕ (𝓝 t) volume :=
            ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hϕ_cont.mono Ioi_subset_Ici_self) t ht.1
          have hd_int : HasDerivAt (fun w => ∫ u in s₀..w, ϕ u) (ϕ t) t :=
            intervalIntegral.integral_hasDerivAt_right hint_t hmeas_t (hϕ_cont.continuousAt (Ici_mem_nhds ht.1))
          exact (hd_int.fun_add (hg_deriv t ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have hint_t : IntervalIntegrable ϕ volume s₀ t :=
            (hϕ_cont.mono fun (u : ℝ) (hu : u ∈ Icc s₀ t) => mem_Ici.mpr hu.1).intervalIntegrable_of_Icc ht.1.le
          have hmeas_t : StronglyMeasurableAtFilter ϕ (𝓝 t) volume :=
            ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hϕ_cont.mono Ioi_subset_Ici_self) t ht.1
          have hd_int : HasDerivAt (fun w => ∫ u in s₀..w, ϕ u) (ϕ t) t :=
            intervalIntegral.integral_hasDerivAt_right hint_t hmeas_t (hϕ_cont.continuousAt (Ici_mem_nhds ht.1))
          have hdF := hd_int.fun_add (hg_deriv t ht.1)
          rw [hdF.deriv]
          have haeff := haeff_lo t (by linarith only [hsr1, ht.1])
          have hsq_nn : 0 ≤ Real.sqrt ((y.state t).lam ρ / r) := Real.sqrt_nonneg _
          dsimp only [ϕ]
          nlinarith only [haeff, hsq_nn]
      have hle := hF_anti (left_mem_Icc.mpr hS.le) (right_mem_Icc.mpr hS.le) hS.le
      dsimp only [Fbar, gbar] at hle
      rw [intervalIntegral.integral_same, zero_add] at hle
      have hgbar_s₀ : 4 * Real.sqrt ((y.state s₀).lam ρ / r) = 4 / Real.sqrt D := by
        rw [hXeq]
        have h1 : (y.state s₀).lam ρ / (D * (y.state s₀).lam ρ) = 1 / D := by
          have hlam_s₀ : (y.state s₀).lam ρ ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hlam_s₀, hD0.ne']
        rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
      have hgbar_nn : 0 ≤ 4 * Real.sqrt ((y.state S).lam ρ / r) := by positivity
      linarith only [hle, hgbar_s₀, hgbar_nn]
    -- Step 4: Bound `∫ s in Ioo s₀ S, q_r * λ(s)^2 * innerF(y.τ s) ≤ C_X * (4 / √D)` and let `S → ∞`!
    have hsub_S : ∀ S > s₀,
        (y.state s₀).q * ∫ s in Ioo s₀ S, ((y.state s).lam ρ) ^ 2 * innerF (y.τ s) ≤
          Cloc * β₀ ^ (-(pExp ρ - 1)) := by
      intro S hS
      rw [← integral_const_mul]
      have h1 : (∫ s in Ioo s₀ S, (y.state s₀).q * (((y.state s).lam ρ) ^ 2 * innerF (y.τ s))) ≤
          ∫ s in Ioo s₀ S, C_X * ϕ s := by
        refine setIntegral_mono_on ((hpb_int.mono_set Ioo_subset_Ioi_self).const_mul _)
          (((hϕ_cont.mono fun (u : ℝ) (hu : u ∈ Icc s₀ S) => mem_Ici.mpr hu.1).integrableOn_Icc (μ := volume)).mono_set
            Ioo_subset_Icc_self |>.const_mul C_X)
          measurableSet_Ioo fun s hs => hpt_s s hs.1
      have h2 : (∫ s in Ioo s₀ S, C_X * ϕ s) = C_X * ∫ u in s₀..S, ϕ u := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS.le]
      have hC_X_nn : 0 ≤ C_X := by positivity
      calc (∫ s in Ioo s₀ S, (y.state s₀).q * (((y.state s).lam ρ) ^ 2 * innerF (y.τ s)))
          ≤ C_X * ∫ u in s₀..S, ϕ u := h1.trans_eq h2
        _ ≤ C_X * (4 / Real.sqrt D) := mul_le_mul_of_nonneg_left (hϕ_int_bd S hS) hC_X_nn
        _ = Cloc * β₀ ^ (-(pExp ρ - 1)) := by dsimp only [C_X, Cloc]; ring
    have hlim_S : Tendsto (fun S => ∫ s in Ioo s₀ S, ((y.state s).lam ρ) ^ 2 * innerF (y.τ s))
        atTop (𝓝 (∫ s in Ioi s₀, ((y.state s).lam ρ) ^ 2 * innerF (y.τ s))) := by
      have h1 : Tendsto (fun S => ∫ s in Ioi s₀, (Ioo s₀ S).indicator
          (fun s => ((y.state s).lam ρ) ^ 2 * innerF (y.τ s)) s)
          atTop (𝓝 (∫ s in Ioi s₀, ((y.state s).lam ρ) ^ 2 * innerF (y.τ s))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun s => ‖((y.state s).lam ρ) ^ 2 * innerF (y.τ s)‖) ?_ ?_ hpb_int.norm ?_
        · exact Eventually.of_forall fun S => hpb_int.aestronglyMeasurable.indicator measurableSet_Ioo
        · refine Eventually.of_forall fun S => ?_
          filter_upwards with s
          by_cases hs : s ∈ Ioo s₀ S
          · rw [indicator_of_mem hs]
          · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop s] with S hS
          rw [indicator_of_mem (show s ∈ Ioo s₀ S from ⟨hs, hS⟩)]
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop s₀] with S hS
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    rw [hFub, hcov]
    exact le_of_tendsto (hlim_S.const_mul (y.state s₀).q)
      (eventually_atTop.mpr ⟨s₀ + 1, fun S hS => hsub_S S (by linarith)⟩)

/-! ### 3. Piece III: Remote post-`τ_r` source integral on `|Y - X| > r / 2` -/

set_option maxHeartbeats 1200000 in
/-- **Piece III**: along `s_r(X)` with `|X| = D * λ(s_r X)` and `h_r ≤ λ_r^2 / a_r`, the remote
post-`τ_r` source contribution satisfies
`q_r * ∫_{Ioo τ_r τinf ×ˢ (Icc (X - r/2) (X + r/2))ᶜ} G(τinf - σ, X - Y) S(σ, Y) → 0`
as `X → 0, X ≠ 0`. -/
theorem piece3_remote_source_tendsto_zero {ν : ℝ} {ρ : ℕ} {C : CutsData}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf Fs : ℝ} {y : ChartTraj} {s_r : ℝ → ℝ} {s₁ : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) (hF₀ : IsAdmissibleDatum F₀)
    (hτinf_pos : 0 < τinf) (hFs_nn : 0 ≤ Fs) (hs₁ : 1 ≤ s₁) (hτ0 : y.τ 0 = 0)
    (hKlo : ∀ s ≥ 0, C.Kminus / 2 ≤ y.K s)
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s)
    (hF_cap : ∀ τ ∈ Ico 0 τinf, ∀ Z, 0 ≤ F τ Z ∧ F τ Z ≤ Fs)
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1)
    (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hlag : ∀ s ≥ s₁, τinf - y.τ s ≤ ((y.state s).lam ρ) ^ 2 / refA ν (y.β s))
    (hInt_duh : ∀ X : ℝ, X ≠ 0 → ∀ a ∈ Ico 0 τinf,
      IntegrableOn (fun p : ℝ × ℝ => heatKernel (τinf - p.1) (X - p.2) *
          (F p.1 p.2 * expPow ρ (T p.1 p.2))) (Ioo a τinf ×ˢ univ))
    (hsr_lim : Tendsto s_r (𝓝[≠] 0) atTop)
    (hsr_gt : ∀ᶠ X in 𝓝[≠] 0, s₁ < s_r X)
    (hsr_eq : ∀ᶠ X in 𝓝[≠] 0, |X| = termD ρ * (y.state (s_r X)).lam ρ) :
    Tendsto (fun X =>
      (y.state (s_r X)).q *
        ∫ p in Ioo (y.τ (s_r X)) τinf ×ˢ (Icc (X - |X| / 2) (X + |X| / 2))ᶜ,
          heatKernel (τinf - p.1) (X - p.2) * (F p.1 p.2 * expPow ρ (T p.1 p.2)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  set D : ℝ := termD ρ
  have hD6 : 6 ≤ D := termD_ge_six ρ
  have hD0 : 0 < D := termD_pos ρ
  have hDsq : 2 * pExp ρ + 2 ≤ D ^ 2 / 32 := termD_sq_div_32_ge hρ
  obtain ⟨Cφ, hCφ_nn, hBudget⟩ := local_fuel_mass_budget
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  obtain ⟨hτ_mono, hτ_lt, _⟩ := chartTraj_tau_strictMono_and_image hChart hτlim
  have hsrc_int : IntegrableOn (fun p : ℝ × ℝ => F p.1 p.2 * expPow ρ (T p.1 p.2)) (Ioo 0 τinf ×ˢ univ) :=
    source_integrableOn hν0 hF₀ hτinf_pos hτlim hCtx
  have hβ_lim : Tendsto (fun X => y.β (s_r X)) (𝓝[≠] 0) atTop := hChart.tendsto_beta.comp hsr_lim
  have ha_lim : Tendsto (fun X => refA ν (y.β (s_r X))) (𝓝[≠] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ (Real.tendsto_log_atTop.comp hβ_lim)
    filter_upwards [hβ_lim.eventually (eventually_ge_atTop β_st)] with X hβ
    exact (hSt (y.β (s_r X)) hβ ν hν).2.1
  set Crem : ℝ := (2 / C.Kminus) * (24 * Fs * (1 + Cφ * ν))
  have htop_lim : Tendsto (fun X => Crem * Real.exp (-(2 * pExp ρ + 1) * refA ν (y.β (s_r X))))
      (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => Real.exp (-(2 * pExp ρ + 1) * a)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by linarith : 0 < 2 * pExp ρ + 1))).congr
        fun a => by dsimp only [Function.comp_def, id_eq]; congr 1; ring
    simpa only [Function.comp_def, mul_zero] using (h1.comp ha_lim).const_mul Crem
  refine squeeze_zero' ?_ ?_ htop_lim
  · filter_upwards [self_mem_nhdsWithin, hsr_gt] with X _ hsr1
    have hs0 : 0 ≤ s_r X := by linarith only [hs₁, hsr1]
    have hβ_pos : 0 < y.β (s_r X) := by linarith only [hChart.β_gt_one (s_r X) hs0]
    have hq0 : 0 < (y.state (s_r X)).q := div_pos hβ_pos (hChart.K_pos hs0)
    refine mul_nonneg hq0.le (setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Icc.compl) fun p hp => ?_)
    have hσ0 : 0 ≤ p.1 := by
      have h1 : y.τ 0 ≤ y.τ (s_r X) := hτ_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs0) hs0
      linarith only [hτ0, h1, hp.1.1]
    exact mul_nonneg (heatKernel_nonneg _ _) (mul_nonneg (hF_cap p.1 ⟨hσ0, hp.1.2⟩ p.2).1 (expPow_pos ρ _).le)
  · filter_upwards [self_mem_nhdsWithin, hsr_gt, hsr_eq,
      hβ_lim.eventually (eventually_ge_atTop (max β_st 100))] with X hXne hsr1 hXeq hβbig
    set s₀ := s_r X
    set r := |X|
    have hr : 0 < r := abs_pos.mpr hXne
    have hs₀_0 : 0 ≤ s₀ := by linarith only [hs₁, hsr1]
    have hs₀_pos : 0 < s₀ := by linarith only [hs₁, hsr1]
    set τr := y.τ s₀
    have hτr_pos : 0 < τr := by
      have := hτ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs₀_0) hs₀_pos
      linarith only [hτ0, this]
    have hτr_lt : τr < τinf := hτ_lt s₀ hs₀_0
    set hr_lag := τinf - τr
    have hlag_pos : 0 < hr_lag := sub_pos.mpr hτr_lt
    have hlag_le : hr_lag ≤ ((y.state s₀).lam ρ) ^ 2 / refA ν (y.β s₀) := hlag s₀ hsr1.le
    have hst := hSt (y.β s₀) ((le_max_left _ _).trans hβbig) ν hν
    have hβ0 : 0 < y.β s₀ := by linarith only [(le_max_right _ _).trans hβbig]
    have ha1 : 1 ≤ refA ν (y.β s₀) := by linarith only [hst.1]
    have ha0 : 0 < refA ν (y.β s₀) := by linarith only [ha1]
    have hlam0 : 0 < (y.state s₀).lam ρ := Real.exp_pos _
    let src : ℝ → ℝ → ℝ := fun σ Y => F σ Y * expPow ρ (T σ Y)
    let f : ℝ × ℝ → ℝ := fun p => heatKernel (τinf - p.1) (X - p.2) * src p.1 p.2
    -- Dyadic shell decomposition of `Ioo τr τinf ×ˢ BXᶜ`
    let A : ℕ → Set ℝ := fun j =>
      {Y : ℝ | (2 : ℝ) ^ j * (r / 2) < |Y - X| ∧ |Y - X| ≤ (2 : ℝ) ^ (j + 1) * (r / 2)}
    obtain ⟨hA_meas, hA_disj, hA_union⟩ := dyadic_shell_partition X r hr
    let S_sh : ℕ → Set (ℝ × ℝ) := fun j => Ioo τr τinf ×ˢ A j
    have hS_meas : ∀ j, MeasurableSet (S_sh j) := fun j => measurableSet_Ioo.prod (hA_meas j)
    have hS_disj : Pairwise (Disjoint on S_sh) := fun i j hij => by
      rw [Function.onFun, Set.disjoint_left]
      intro p hi hj
      exact Set.disjoint_left.mp (hA_disj hij) hi.2 hj.2
    have hS_union : (⋃ j : ℕ, S_sh j) = Ioo τr τinf ×ˢ (Icc (X - r / 2) (X + r / 2))ᶜ := by
      rw [← hA_union]; ext p
      simp only [mem_iUnion, mem_prod, S_sh]
      constructor
      · rintro ⟨j, h1, h2⟩; exact ⟨h1, j, h2⟩
      · rintro ⟨h1, j, h2⟩; exact ⟨j, h1, h2⟩
    have hf_int_union : IntegrableOn f (⋃ j : ℕ, S_sh j) := by
      rw [hS_union]
      exact (hInt_duh X hXne τr ⟨hτr_pos.le, hτr_lt⟩).mono_set (prod_mono Subset.rfl (subset_univ _))
    have htsum_eq : (∫ p in Ioo τr τinf ×ˢ (Icc (X - r / 2) (X + r / 2))ᶜ, f p) =
        ∑' j : ℕ, ∫ p in S_sh j, f p := by
      rw [← hS_union, integral_iUnion hS_meas hS_disj hf_int_union]
    -- Bound each shell `j` by `(12 * Fs * (1 + Cφ * ν)) * (exp (-c)) ^ (j + 1)` with `c := (D^2 / 32) * a_r`!
    set c : ℝ := (D ^ 2 / 32) * refA ν (y.β s₀)
    have hc_ge4 : 4 ≤ c := by dsimp only [c]; nlinarith only [hDsq, hp1, ha1]
    have hshell_bd : ∀ j : ℕ,
        ∫ p in S_sh j, f p ≤ (12 * Fs * (1 + Cφ * ν)) * (Real.exp (-c)) ^ (j + 1) := by
      intro j
      set d_j : ℝ := (2 : ℝ) ^ j * r
      have hdj_pos : 0 < d_j := by positivity
      have hsub_dj : S_sh j ⊆ Ioo τr τinf ×ˢ Icc (X - d_j) (X + d_j) := by
        intro p hp
        have hle : |p.2 - X| ≤ d_j := by
          have := hp.2.2; dsimp only [d_j]; rw [pow_succ] at this; linarith only [this]
        have hcc := abs_le.mp hle
        exact ⟨hp.1, by linarith only [hcc.1], by linarith only [hcc.2]⟩
      have hsrc_int_dj : IntegrableOn (fun p : ℝ × ℝ => src p.1 p.2) (Ioo τr τinf ×ˢ Icc (X - d_j) (X + d_j)) :=
        hsrc_int.mono_set (prod_mono (fun (σ : ℝ) (hσ : σ ∈ Ioo τr τinf) => ⟨hτr_pos.trans hσ.1, hσ.2⟩) (subset_univ _))
      have hsrc_int_sh : IntegrableOn (fun p : ℝ × ℝ => src p.1 p.2) (S_sh j) :=
        hsrc_int_dj.mono_set hsub_dj
      -- Pointwise kernel bound on `S_sh j`: `G(τinf - p.1, X - p.2) ≤ (2 / d_j) * exp(-d_j^2 / (32 * hr_lag))`
      have hk_sh : ∀ p ∈ S_sh j,
          heatKernel (τinf - p.1) (X - p.2) ≤ (2 / d_j) * Real.exp (-d_j ^ 2 / (32 * hr_lag)) := by
        intro p hp
        have hdist : d_j / 2 < |X - p.2| := by
          rw [abs_sub_comm]; dsimp only [d_j]; have := hp.2.1; linarith only [this]
        have hne : X - p.2 ≠ 0 := abs_pos.mp (lt_trans (by positivity) hdist)
        have hlag_p : 0 < τinf - p.1 := sub_pos.mpr hp.1.2
        have hlag_p_le : τinf - p.1 ≤ hr_lag := by dsimp only [hr_lag]; linarith only [hp.1.1]
        have h1 := heatKernel_le_inv_abs_mul_exp hlag_p hne
        have hinv : 1 / |X - p.2| ≤ 2 / d_j := by
          rw [div_le_div_iff₀ (lt_trans (by positivity) hdist) hdj_pos]; linarith only [hdist]
        have hexp : Real.exp (-(X - p.2) ^ 2 / (8 * (τinf - p.1))) ≤ Real.exp (-d_j ^ 2 / (32 * hr_lag)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div, neg_div, neg_le_neg_iff]
          have hsq : (d_j / 2) ^ 2 ≤ (X - p.2) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hdist.le 2
            rwa [sq_abs] at this
          calc d_j ^ 2 / (32 * hr_lag)
              = (d_j / 2) ^ 2 / (8 * hr_lag) := by field_simp [hlag_pos.ne']; ring
            _ ≤ (X - p.2) ^ 2 / (8 * hr_lag) := div_le_div_of_nonneg_right hsq (by positivity)
            _ ≤ (X - p.2) ^ 2 / (8 * (τinf - p.1)) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hlag_p_le])
        exact h1.trans (mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity))
      -- Integrate pointwise bound + monotonicity in set + `local_fuel_mass_budget`!
      set Kj := (2 / d_j) * Real.exp (-d_j ^ 2 / (32 * hr_lag))
      have h1 : (∫ p in S_sh j, f p) ≤ Kj * ∫ p in S_sh j, src p.1 p.2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hf_int_union.mono_set (subset_iUnion S_sh j))
          (hsrc_int_sh.const_mul Kj) (hS_meas j) fun p hp =>
          mul_le_mul_of_nonneg_right (hk_sh p hp)
            (mul_nonneg (hF_cap p.1 ⟨(hτr_pos.trans hp.1.1).le, hp.1.2⟩ p.2).1 (expPow_pos ρ _).le)
      have h2 : (∫ p in S_sh j, src p.1 p.2) ≤ ∫ p in Ioo τr τinf ×ˢ Icc (X - d_j) (X + d_j), src p.1 p.2 :=
        setIntegral_mono_set hsrc_int_dj
          (by
            filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
            exact mul_nonneg (hF_cap p.1 ⟨(hτr_pos.trans hp.1.1).le, hp.1.2⟩ p.2).1 (expPow_pos ρ _).le)
          (Eventually.of_forall hsub_dj)
      have h3 : (∫ p in Ioo τr τinf ×ˢ Icc (X - d_j) (X + d_j), src p.1 p.2) ≤
          6 * Fs * (d_j + Cφ * ν * hr_lag / d_j) :=
        hBudget hν0 hF₀ hτinf_pos hFs_nn hτlim hCtx hF_cap hτr_pos hτr_lt X d_j hdj_pos
      have hhr_over_dj2 : hr_lag / d_j ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hdj_pos 2)]
        have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hlam_le_dj : (y.state s₀).lam ρ ≤ d_j := by
          dsimp only [d_j]; rw [hXeq]
          have h1' : (y.state s₀).lam ρ ≤ D * (y.state s₀).lam ρ := by nlinarith only [hD6, hlam0]
          nlinarith only [h1', h2j1, hD0, hlam0]
        calc hr_lag ≤ ((y.state s₀).lam ρ) ^ 2 / refA ν (y.β s₀) := hlag_le
          _ ≤ ((y.state s₀).lam ρ) ^ 2 := div_le_self (sq_nonneg _) ha1
          _ ≤ d_j ^ 2 := pow_le_pow_left₀ hlam0.le hlam_le_dj 2
      have hexp_j : Real.exp (-d_j ^ 2 / (32 * hr_lag)) ≤ (Real.exp (-c)) ^ (j + 1) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hge : ((j + 1 : ℕ) : ℝ) * c ≤ d_j ^ 2 / (32 * hr_lag) := by
          have h4j : ((j + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ j := by
            push_cast; exact nat_add_one_le_four_pow j
          have hdj2 : d_j ^ 2 = (4 : ℝ) ^ j * (D ^ 2 * ((y.state s₀).lam ρ) ^ 2) := by
            dsimp only [d_j]; rw [hXeq, mul_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
            norm_num
          rw [hdj2, show (4 : ℝ) ^ j * (D ^ 2 * ((y.state s₀).lam ρ) ^ 2) / (32 * hr_lag) =
              (4 : ℝ) ^ j * ((D ^ 2 / 32) * (((y.state s₀).lam ρ) ^ 2 / hr_lag)) by
              field_simp [hlag_pos.ne']]
          have hlag_inv : refA ν (y.β s₀) ≤ ((y.state s₀).lam ρ) ^ 2 / hr_lag := by
            rw [le_div_iff₀ hlag_pos]
            have h1 := (le_div_iff₀ ha0).mp hlag_le
            linarith only [h1, mul_comm hr_lag (refA ν (y.β s₀))]
          have hc_le : c ≤ (D ^ 2 / 32) * (((y.state s₀).lam ρ) ^ 2 / hr_lag) :=
            mul_le_mul_of_nonneg_left hlag_inv (by positivity)
          exact mul_le_mul h4j hc_le (by positivity) (by positivity)
        rw [neg_div, mul_neg]; linarith only [hge]
      calc (∫ p in S_sh j, f p)
          ≤ Kj * (6 * Fs * (d_j + Cφ * ν * hr_lag / d_j)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
        _ = 12 * Fs * (1 + Cφ * ν * (hr_lag / d_j ^ 2)) * Real.exp (-d_j ^ 2 / (32 * hr_lag)) := by
            dsimp only [Kj]; field_simp [hdj_pos.ne']; ring
        _ ≤ 12 * Fs * (1 + Cφ * ν) * (Real.exp (-c)) ^ (j + 1) := by
            apply mul_le_mul _ hexp_j (Real.exp_pos _).le (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hCν : 0 ≤ Cφ * ν := mul_nonneg hCφ_nn hν0.le
            nlinarith only [hhr_over_dj2, hCν]
    -- Sum the geometric series!
    have hexp_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc_ge4])
    have hexp_le_half : Real.exp (-c) ≤ 1 / 2 := by
      have h1 : Real.exp (-c) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hc_ge4])
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith [Real.exp_one_gt_d9])
      exact h1.trans h2
    have hsum_rhs : Summable (fun j : ℕ => (12 * Fs * (1 + Cφ * ν)) * (Real.exp (-c)) ^ (j + 1)) := by
      have hrew : (fun j : ℕ => (12 * Fs * (1 + Cφ * ν)) * (Real.exp (-c)) ^ (j + 1)) =
          fun j => (12 * Fs * (1 + Cφ * ν) * Real.exp (-c)) * (Real.exp (-c)) ^ j := by
        funext j; rw [pow_succ]; ring
      rw [hrew]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1).mul_left _
    have hsum_lhs : Summable (fun j : ℕ => ∫ p in S_sh j, f p) :=
      (hasSum_integral_iUnion hS_meas hS_disj hf_int_union).summable
    have hIrem_bd : (∫ p in Ioo τr τinf ×ˢ (Icc (X - r / 2) (X + r / 2))ᶜ, f p) ≤
        24 * Fs * (1 + Cφ * ν) * Real.exp (-c) := by
      rw [htsum_eq]
      calc (∑' j : ℕ, ∫ p in S_sh j, f p)
          ≤ ∑' j : ℕ, (12 * Fs * (1 + Cφ * ν)) * (Real.exp (-c)) ^ (j + 1) :=
            hsum_lhs.tsum_le_tsum hshell_bd hsum_rhs
        _ = (12 * Fs * (1 + Cφ * ν) * Real.exp (-c)) * ∑' j : ℕ, (Real.exp (-c)) ^ j := by
            rw [← tsum_mul_left]; congr 1; funext j; rw [pow_succ]; ring
        _ = (12 * Fs * (1 + Cφ * ν) * Real.exp (-c)) * (1 - Real.exp (-c))⁻¹ := by
            rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1]
        _ ≤ (12 * Fs * (1 + Cφ * ν) * Real.exp (-c)) * 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hexp_lt1])]
            linarith only [hexp_le_half]
        _ = 24 * Fs * (1 + Cφ * ν) * Real.exp (-c) := by ring
    -- Multiply by `q_r ≤ (2 / K_-) * exp a_r`
    have hq_le : (y.state s₀).q ≤ (2 / C.Kminus) * Real.exp (refA ν (y.β s₀)) := by
      have hβ_exp : y.β s₀ ≤ Real.exp (refA ν (y.β s₀)) :=
        calc y.β s₀ = Real.exp (Real.log (y.β s₀)) := (Real.exp_log hβ0).symm
          _ ≤ Real.exp (refA ν (y.β s₀)) := Real.exp_le_exp.mpr hst.2.1
      change y.β s₀ / y.K s₀ ≤ _
      calc y.β s₀ / y.K s₀ ≤ y.β s₀ / (C.Kminus / 2) :=
            div_le_div_of_nonneg_left hβ0.le (by positivity) (hKlo s₀ hs₀_0)
        _ = (2 / C.Kminus) * y.β s₀ := by ring
        _ ≤ (2 / C.Kminus) * Real.exp (refA ν (y.β s₀)) := mul_le_mul_of_nonneg_left hβ_exp (by positivity)
    have hIrem_nn : 0 ≤ ∫ p in Ioo τr τinf ×ˢ (Icc (X - r / 2) (X + r / 2))ᶜ, f p :=
      setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Icc.compl) fun p hp =>
        mul_nonneg (heatKernel_nonneg _ _)
          (mul_nonneg (hF_cap p.1 ⟨(hτr_pos.trans hp.1.1).le, hp.1.2⟩ p.2).1 (expPow_pos ρ _).le)
    calc (y.state s₀).q * (∫ p in Ioo τr τinf ×ˢ (Icc (X - r / 2) (X + r / 2))ᶜ, f p)
        ≤ ((2 / C.Kminus) * Real.exp (refA ν (y.β s₀))) * (24 * Fs * (1 + Cφ * ν) * Real.exp (-c)) :=
          mul_le_mul hq_le hIrem_bd hIrem_nn (by positivity)
      _ = Crem * (Real.exp (refA ν (y.β s₀)) * Real.exp (-c)) := by dsimp only [Crem]; ring
      _ ≤ Crem * Real.exp (-(2 * pExp ρ + 1) * refA ν (y.β s₀)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          dsimp only [c]; nlinarith only [hDsq, ha0]

/-! ### 4. Complete assembly of `Need.TerminalInputs` from central `pinCoeff` bound -/

set_option maxHeartbeats 1200000 in
/-- **All clauses of `Need.TerminalInputs`** derived from a central `pinCoeff` bound
`|pinCoeff i| ≤ Ncent(a) / P` (`i ∈ centralModes`). -/
theorem terminalInputs_of_centralPin {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (Ncent : PosPoly) (β_cp : ℝ)
    (hpin_cent : ∀ β (hβ : βmin ≤ β), β_cp ≤ β → ∀ i ∈ centralModes,
      |(PF.five β hβ).pinCoeff i| ≤ Ncent.eval (refA ν β) / refP ν β) :
    2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
    ∀ (sc : ShootingConstants) (Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
      sc.cuts = C → 0 < Cstar → 4 ≤ S0 → 0 < Ccap →
      ∃ βstar : ℝ, βmin ≤ βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf Kinf : ℝ) (y : ChartTraj) (hβ₀ : βmin ≤ y.β 0),
          IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
          βstar ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
          0 < Kinf → Tendsto y.K atTop (𝓝 Kinf) →
          (∃ α : Fin 4 → ℝ,
            InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν (y.β 0)) (refP ν (y.β 0)) (y.β 0) α ∧
            ∀ X, F₀ X = familyF0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X ∧
                 T₀ X = familyT0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X) →
          (∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) →
          y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0) →
          (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) →
          (∀ s ≥ 0, RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap F T y 0 s) →
          ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
            (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
          Tendsto y.τ atTop (𝓝 τinf) →
          (∀ r > 0, ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |T τ X| ≤ M) ∧
          ∃ (Tstar : ℝ → ℝ) (D : ℝ) (s_r : ℝ → ℝ) (o : ℝ → ℝ),
            (∀ X : ℝ, X ≠ 0 → Tendsto (fun τ => T τ X) (𝓝[<] τinf) (𝓝 (Tstar X))) ∧
            Tendsto s_r (𝓝[≠] 0) atTop ∧
            Tendsto o (𝓝[≠] 0) (𝓝 0) ∧
            (∀ᶠ X in 𝓝[≠] 0,
              (y.state (s_r X)).B ρ =
                Real.log (1 / |X| ^ 2) + 2 * Real.log D + (y.state (s_r X)).Wh) ∧
            (∀ᶠ X in 𝓝[≠] 0,
              Tstar X = ((y.state (s_r X)).B ρ) ^ (1 / (ρ : ℝ)) +
                (2 * Real.log (refP ν (y.β (s_r X))) + Real.log (ν / 2) - 2 * Real.log D -
                  (y.state (s_r X)).Wh + o X) /
                ((ρ : ℝ) * ((y.state (s_r X)).B ρ) ^ (1 - 1 / (ρ : ℝ)))) ∧
            (∃ Cbr : ℝ, ∀ᶠ X in 𝓝[≠] 0,
              |2 * Real.log (refP ν (y.β (s_r X))) - (y.state (s_r X)).Wh| ≤ Cbr) ∧
            Tendsto (fun X => (y.state (s_r X)).B ρ / Real.log (1 / |X| ^ 2)) (𝓝[≠] 0) (𝓝 1) ∧
            Tendsto (fun X => refP ν (y.β (s_r X)) / (y.β (s_r X) * refA ν (y.β (s_r X))))
              (𝓝[≠] 0) (𝓝 1) ∧
            Tendsto (fun X => refA ν (y.β (s_r X)) / (2 / pExp ρ * Real.log ((y.state (s_r X)).B ρ)))
              (𝓝[≠] 0) (𝓝 1) := by
  intro hν1 hν2 hρ hpL hχ sc Nδ Nn Cstar S0 Ccap hsc_cuts hCstar hS0 hCcap
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  obtain ⟨β_ext, hβext_min, hExt_thm⟩ := exterior_source_majorant PF hν1 hν2 hρ hpL hχ sc Nδ Nn
    Cstar S0 Ccap hsc_cuts hCstar hS0 Ncent β_cp hpin_cent
  obtain ⟨β_lag, _, hLag_thm⟩ := lag_bound_of_chart PF hν1 hν2 hρ sc hsc_cuts Ncent β_cp hpin_cent
  obtain ⟨_, β_g, _, hGauge⟩ := chart_gauge_of_centralPin PF hν1 hν2 hρ sc hsc_cuts Ncent β_cp hpin_cent
  obtain ⟨β_F, _, hF_init_bd⟩ := initial_fuel_uniform_bound PF hν1 hν2 hρ hpL hχ
    sc.M0 Nδ Nn sc.Pf sc.Pamp Ncent Cstar S0 β_cp sc.hPf1 sc.hPamp1 hCstar hS0
    (fun β hβ hb => hpin_cent β hβ hb .amp (by simp [centralModes]))
  refine ⟨max (max β_ext β_lag) (max β_g β_F),
    hβext_min.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro F₀ T₀ F T τinf Kinf y hβ₀ hF₀ hT₀ hβs hKlo hKhi hτ0 hKinf hKlim hα hCtx hTraj hTube hH2 hChart hτlim
  have hβext : β_ext ≤ y.β 0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hβs
  have hβlag : β_lag ≤ y.β 0 := ((le_max_right _ _).trans (le_max_left _ _)).trans hβs
  have hβg : β_g ≤ y.β 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hβs
  have hβF : β_F ≤ y.β 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hβs
  obtain ⟨_, hK_bd, _, _⟩ := hGauge F T τinf y hβg hKlo hKhi hTraj hTube hChart
  have hExt := hExt_thm F₀ T₀ F T τinf y hβ₀ hF₀ hT₀ hβext hKlo hKhi hτ0 hα hCtx hTraj hTube hH2 hChart hτlim
  obtain ⟨hτ_mono, hτ_lt, _⟩ := chartTraj_tau_strictMono_and_image hChart hτlim
  have hτinf_pos : 0 < τinf := by have := hτ_lt 0 le_rfl; linarith only [hτ0, this]
  have hh_bd : ∀ s ≥ 0, |y.h s| ≤ 1 / 4 := fun s hs => by
    have hm := (hTraj.1.1 s (mem_Ici.mpr hs)).2.2.2
    dsimp only [ChartTraj.state] at hm
    exact abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2.1]⟩
  -- Global fuel cap `0 ≤ F ≤ Fs := 8 * C.Kplus`
  set Fs : ℝ := 8 * C.Kplus
  have hF0_bd : ∀ Z, 0 ≤ F₀ Z ∧ F₀ Z ≤ Fs := by
    have hctx1 := hCtx 1 one_pos
    obtain ⟨α, hα_rng, hα_eq⟩ := hα
    exact hF_init_bd F₀ F T y hβ₀ hF₀ hβF hKlo hKhi hτ0 (hh_bd 0 le_rfl)
      (fun Z => hctx1.sol.initial_F Z) ⟨α, hα_rng, fun Z => (hα_eq Z).1⟩ (hH2 0 le_rfl 0 ⟨le_rfl, le_rfl⟩).1
  have hF_cap : ∀ τ ∈ Ico 0 τinf, ∀ Z, 0 ≤ F τ Z ∧ F τ Z ≤ Fs :=
    global_fuel_bound_of_chart hν0 hτlim hF0_bd hCtx
  -- (1) Uniform exterior boundedness + terminal limit & Duhamel formula
  have hUnif := uniform_exterior_boundedness hν0 hF₀ hT₀ hτinf_pos hτlim hCtx hExt
  obtain ⟨hTstar_lim, hDuh⟩ := terminal_limit_and_duhamel hν0 hF₀ hT₀ hτinf_pos hτlim hCtx hExt
  -- (2) Lag bound + matching time `s_r` for `D = termD ρ`
  obtain ⟨s₁, hs₁, hlam_anti, hlam_cont, hlam_lim, haeff_bd, hlag⟩ :=
    hLag_thm F T τinf y hβlag hKlo hKhi hTraj hTube hChart hτlim
  obtain ⟨s_r, hsr_lim, hsr_gt, hsr_eq, hB_eq⟩ :=
    matching_time_exists (termD_pos ρ) hs₁ hlam_anti hlam_cont hlam_lim
  -- (3) Part III profile scalings along `s_r`
  obtain ⟨hbr, hBU, hP_lim, ha_lim⟩ :=
    profile_scalings_along_sr hν hρ hKinf hKlim hChart hh_bd hsr_lim hB_eq
  -- (4) Derivative of `lam` at every `t > 0`
  have hlam_deriv : ∀ t > 0, HasDerivAt (fun r => (y.state r).lam ρ) (-(y.aEff ν t * (y.state t).lam ρ)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.le
    have hIci_mem : Ici (0 : ℝ) ∈ 𝓝 t := Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self
    have hdβ : HasDerivAt y.β ((y.state t).phiBeta ν ρ) t :=
      (hTraj.1.2.2.2.2.2.2.2.1 t ht0).hasDerivAt hIci_mem
    have hdK : HasDerivAt y.K ((y.state t).phiK ν) t :=
      (hTraj.1.2.2.2.2.2.2.2.2.1 t ht0).hasDerivAt hIci_mem
    obtain ⟨hs', hdh'⟩ := hTraj.1.2.2.2.2.2.2.2.2.2.1 t ht0
    have hdh : HasDerivAt y.h hs' t := hdh'.hasDerivAt hIci_mem
    obtain ⟨-, hlam_d, -, -⟩ :=
      DynCold.chart_derivs hρ y (hChart.β_gt_one t ht0) (hChart.K_pos ht0) (hChart.small_W t ht0) hdβ hdK hdh
    refine hlam_d.congr_deriv ?_
    dsimp only [ChartTraj.aEff, ChartTraj.cVel, ChartState.a, ChartState.lam, ChartState.B, ChartTraj.state]
    rw [hdh.deriv]
  -- (5) Monotonicity of `q(s)` and Pieces I, II, III tend to `0`!
  have hq_mono_on : MonotoneOn (fun s => (y.state s).q) (Ici 0) :=
    chart_q_monotoneOn hChart hTraj.1.2.2.2.1 fun t ht =>
      (hTraj.1.2.2.2.2.2.2.2.2.1 t ht.le).hasDerivAt (Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)
  have hP1 := piece1_heat_average_tendsto_zero hν hρ hCcap hs₁ (fun s hs => (hK_bd s hs).1)
    hh_bd hCtx hH2 hChart hτlim hlag hsr_lim hsr_gt hsr_eq
  have hP2 := piece2_local_source_tendsto_zero hν hρ hCstar hs₁ (fun s hs => (hK_bd s hs).2)
    hh_bd hCtx hH2 hChart hτlim hlam_anti hlam_cont hlam_deriv (fun s hs => (haeff_bd s hs).1)
    hq_mono_on (fun X hX a ha => (hDuh X hX a ha).1) hτ0 hsr_lim hsr_gt hsr_eq
  have hP3 := piece3_remote_source_tendsto_zero hν hρ hF₀ hτinf_pos (by positivity) hs₁ hτ0
    (fun s hs => (hK_bd s hs).1) hCtx hF_cap hChart hτlim hlag
    (fun X hX a ha => (hDuh X hX a ha).1) hsr_lim hsr_gt hsr_eq
  -- Define `o(X)` explicitly as the exact residual!
  set Tstar := terminalTemp T₀ F T ρ τinf
  set D := termD ρ
  let o : ℝ → ℝ := fun X =>
    (y.state (s_r X)).q * (Tstar X - (y.state (s_r X)).Theta ρ) -
      (2 * Real.log (refP ν (y.β (s_r X))) + Real.log (ν / 2) - 2 * Real.log D - (y.state (s_r X)).Wh)
  have ho_lim : Tendsto o (𝓝[≠] 0) (𝓝 0) := by
    have hsum := hP1.add (hP2.add hP3)
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsr_gt] with X hXne hsr1
    have hs0 : 0 ≤ s_r X := by linarith only [hs₁, hsr1]
    set τr := y.τ (s_r X)
    have hτr_mem : τr ∈ Ico 0 τinf :=
      ⟨by have := hτ_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs0) hs0; linarith only [hτ0, this],
       hτ_lt (s_r X) hs0⟩
    obtain ⟨hint_all, hduh_eq⟩ := hDuh X hXne τr hτr_mem
    set BX : Set ℝ := Icc (X - |X| / 2) (X + |X| / 2)
    have hsplit : (∫ p in Ioo τr τinf ×ˢ univ, heatKernel (τinf - p.1) (X - p.2) *
          (F p.1 p.2 * expPow ρ (T p.1 p.2))) =
        (∫ p in Ioo τr τinf ×ˢ BX, heatKernel (τinf - p.1) (X - p.2) *
          (F p.1 p.2 * expPow ρ (T p.1 p.2))) +
        (∫ p in Ioo τr τinf ×ˢ BXᶜ, heatKernel (τinf - p.1) (X - p.2) *
          (F p.1 p.2 * expPow ρ (T p.1 p.2))) := by
      have hset : Ioo τr τinf ×ˢ BX ∪ Ioo τr τinf ×ˢ BXᶜ = Ioo τr τinf ×ˢ univ := by
        ext p; simp only [mem_union, mem_prod, mem_univ, and_true, mem_compl_iff]; tauto
      rw [← hset, setIntegral_union
        (disjoint_left.mpr fun p (h1 : p ∈ Ioo τr τinf ×ˢ BX) (h2 : p ∈ Ioo τr τinf ×ˢ BXᶜ) => h2.2 h1.2)
        (measurableSet_Ioo.prod measurableSet_Icc.compl)
        (hint_all.mono_set (prod_mono Subset.rfl (subset_univ BX)))
        (hint_all.mono_set (prod_mono Subset.rfl (subset_univ BXᶜ)))]
    dsimp only [o]
    rw [hduh_eq, hsplit]
    ring
  have hT_exp : ∀ᶠ X in 𝓝[≠] 0,
      Tstar X = ((y.state (s_r X)).B ρ) ^ (1 / (ρ : ℝ)) +
        (2 * Real.log (refP ν (y.β (s_r X))) + Real.log (ν / 2) - 2 * Real.log D -
          (y.state (s_r X)).Wh + o X) /
        ((ρ : ℝ) * ((y.state (s_r X)).B ρ) ^ (1 - 1 / (ρ : ℝ))) := by
    filter_upwards [hsr_gt] with X hsr1
    have hs0 : 0 ≤ s_r X := by linarith only [hs₁, hsr1]
    have hβ0 : 0 < y.β (s_r X) := by linarith [hChart.β_gt_one _ hs0]
    have hK0 : 0 < y.K (s_r X) := hChart.K_pos hs0
    have hq0 : 0 < (y.state (s_r X)).q := div_pos hβ0 hK0
    obtain ⟨hB1, hB2⟩ := chartState_B_rpow_eq hρ hβ0 hK0
    rw [hB1, hB2]
    dsimp only [o]
    field_simp [hq0.ne']; ring
  exact ⟨hUnif, Tstar, D, s_r, o, hTstar_lim, hsr_lim, ho_lim, hB_eq, hT_exp, hbr, hBU, hP_lim, ha_lim⟩

end ThermoBlowup.Dyn.Final.E
