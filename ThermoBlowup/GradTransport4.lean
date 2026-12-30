/-
Copyright (c) 2026. All rights reserved.

# Track G, File 4: Backward adjoint, `L^∞`/`L¹` decay, short-time smoothing, forcing convolutions, and duality

This file completes the parabolic adjoint engine for Theorem `coldgradv5:theorem` (paper lines
21285–21470):

1. **`BackwardAdjoint` & `backward_adjoint_exists`**:
   Given `d > 0`, `s₀ < s`, `C²` moving endpoint `ζ` with `1/4 ≤ ζ ≤ 2`, `C¹` coefficients
   `A, ε`, and a nonnegative `C¹` terminal test function `ψ` on `[0, ζ(s)]` with
   `ψ(0) = ψ(ζ(s)) = 0`, constructs a classical solution `φ ≥ 0` on `[s₀, s] × [0, ζ(t)]` of
   `φ_t + d φ_xx + A(t) x φ_x + ε(t) φ = 0`, `φ(t, 0) = φ(t, ζ(t)) = 0`, `φ(s, x) = ψ(x)`,
   by global time-reparametrization `Θ(τ) = ∫_0^τ d / ζ(s - r)² dr` and `dirichlet_drift_exists`.
2. **`adjoint_Linf_decay` & `adjoint_L1_decay`**:
   For `q(τ, x) = exp(a(s - τ) x² / (2k)) φ(s - τ, x)` and ALL `0 < d ≤ k` (no split at
   `d / k = 3 / 4`):
   * `L^∞` decay: `q(τ, x) ≤ S₀ exp(-(d / (2k)) ∫_{s-τ}^s a)` via `weighted_coefficient` +
     `semilinear_comparison_interval`.
   * `L¹` decay: `∫_0^{ζ(s-τ)} q(τ, x) dx ≤ C_L1(d) √(a s) exp(-(d / (2k)) ∫_{s-τ}^s a) ∫_0^{ζ s} q(0, x) dx`
     via comparison with the explicit free-Gaussian supersolution
     `F(τ, x) = exp(-(d / (2k)) ∫_0^τ ã) heatSG(p(τ)) q₀ (σ(τ) x)`.
3. **`adjoint_short_grad_sup`, `adjoint_short_grad_L1`, `adjoint_forcing_sup_bound`,
   `adjoint_forcing_L1_bound`**:
   Translates `short_time_u_grad_sup` / `short_time_u_grad_L1` back to physical `(t, x)`
   variables and splits `[0, s - s₀]` at `τ₁ = min (s - s₀) (c₆ / a(s)²)` with far-time step
   `τ₀ = τ - c₆ / (4 ã(τ)²)` to bound the forcing convolutions for both `r = 1` and `r = ∞`.
4. **`duality_identity` & `duality_boundary_bound`**:
   Uses `moving_integral_change_var` on `[s₀, s - δ]` (sending `δ ↓ 0`) and Schwarz symmetry
   `z_tx = z_xt` to establish the exact duality identity for `w = z_x` and the boundary-trace
   bound via the explicit barrier `H · barrierJ` from `GradTransport1.lean`.
-/
import ThermoBlowup.GradTransport1
import ThermoBlowup.GradTransport2
import ThermoBlowup.GradTransport3
import ThermoBlowup.ParabolicComparison
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup.GradTransport

/-! ### 1. Global time reparametrization and backward adjoint existence -/

/-- The canonical short-time scale constant `c₆(d, k) > 0` for gradient smoothing. -/
noncomputable def shortScale (d k : ℝ) : ℝ :=
  min (min (1 / 4) (k / 3)) (min (k ^ 2 / (2048 * d)) (d / 100000000))

lemma shortScale_pos {d k : ℝ} (hd : 0 < d) (hk : 0 < k) : 0 < shortScale d k := by
  unfold shortScale
  exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))

lemma shortScale_le_quarter (d k : ℝ) : shortScale d k ≤ 1 / 4 :=
  le_trans (min_le_left _ _) (min_le_left _ _)

lemma shortScale_le_k_div_three (d k : ℝ) : shortScale d k ≤ k / 3 :=
  le_trans (min_le_left _ _) (min_le_right _ _)

lemma shortScale_le_k2_div (d k : ℝ) : shortScale d k ≤ k ^ 2 / (2048 * d) :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma shortScale_le_d_div (d k : ℝ) : shortScale d k ≤ d / 100000000 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-- Bundled classical backward adjoint solution `φ` of
`φ_t + d φ_xx + A(t) x φ_x + ε(t) φ = 0` on `[s₀, s] × [0, ζ(t)]` with `φ(s, ·) = ψ`
and zero Dirichlet conditions at `x = 0, ζ(t)`. -/
structure BackwardAdjoint (d s₀ s : ℝ) (ζ A ε ψ : ℝ → ℝ) where
  φ : ℝ → ℝ → ℝ
  φx : ℝ → ℝ → ℝ
  φxx : ℝ → ℝ → ℝ
  φt : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  uy : ℝ → ℝ → ℝ
  uyy : ℝ → ℝ → ℝ
  uθ : ℝ → ℝ → ℝ
  Θ : ℝ → ℝ
  τOf : ℝ → ℝ
  β : ℝ → ℝ
  T : ℝ
  hT : 0 < T
  hΘ0 : Θ 0 = 0
  hΘL : Θ (s - s₀) = T
  hΘ_strictMono : StrictMono Θ
  hΘ_inv : ∀ θ, Θ (τOf θ) = θ
  hτ_inv : ∀ τ, τOf (Θ τ) = τ
  hΘ_deriv : ∀ τ ∈ Icc 0 (s - s₀), HasDerivAt Θ (d / (ζ (s - τ)) ^ 2) τ
  hβc : Continuous β
  hβ_eq : ∀ τ ∈ Icc 0 (s - s₀),
    β (Θ τ) = (ζ (s - τ)) ^ 2 / d * (A (s - τ) - deriv ζ (s - τ) / ζ (s - τ))
  huc : Continuous (Function.uncurry u)
  huyc : Continuous (Function.uncurry uy)
  huyyc : ContinuousOn (Function.uncurry uyy) (Ioi 0 ×ˢ Icc 0 1)
  huθc : ContinuousOn (Function.uncurry uθ) (Ioi 0 ×ˢ Icc 0 1)
  hu_bdry : ∀ θ ∈ Icc 0 T, u θ 0 = 0 ∧ u θ 1 = 0
  hu_dx : ∀ θ ∈ Icc 0 T, ∀ y, HasDerivAt (u θ) (uy θ y) y
  hu_dxx : ∀ θ ∈ Ioc 0 T, ∀ y, HasDerivAt (uy θ) (uyy θ y) y
  hu_dt : ∀ θ ∈ Ioc 0 T, ∀ y ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun r => u r y) (uθ θ y) θ ∧ uθ θ y = uyy θ y + β θ * y * uy θ y
  hφ_eq : ∀ t x, φ t x = Real.exp (∫ r in t..s, ε r) * u (Θ (s - t)) (x / ζ t)
  hφx_eq : ∀ t x, φx t x = Real.exp (∫ r in t..s, ε r) * (ζ t)⁻¹ * uy (Θ (s - t)) (x / ζ t)
  hφ_cont : ContinuousOn (Function.uncurry φ) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)}
  hφx_cont : ContinuousOn (Function.uncurry φx) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)}
  hφxx_cont : ContinuousOn (Function.uncurry φxx) {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)}
  hφt_cont : ContinuousOn (Function.uncurry φt) {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)}
  hφ_bdry : ∀ t ∈ Icc s₀ s, φ t 0 = 0 ∧ φ t (ζ t) = 0
  hφ_term : ∀ x ∈ Icc 0 (ζ s), φ s x = ψ x
  hφ_nonneg : ∀ t ∈ Icc s₀ s, ∀ x ∈ Icc 0 (ζ t), 0 ≤ φ t x
  hφ_dx : ∀ t ∈ Icc s₀ s, ∀ x, HasDerivAt (φ t) (φx t x) x
  hφ_dxx : ∀ t ∈ Ico s₀ s, ∀ x, HasDerivAt (φx t) (φxx t x) x
  hφ_dt : ∀ t ∈ Ico s₀ s, ∀ x ∈ Icc 0 (ζ t),
    HasDerivAt (fun r => φ r x) (φt t x) t ∧
    φt t x + d * φxx t x + A t * x * φx t x + ε t * φ t x = 0
  hφ_dt_straight : ∀ t ∈ Ioo s₀ s, ∀ y ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun r => φ r (ζ r * y)) (φt t (ζ t * y) + deriv ζ t * y * φx t (ζ t * y)) t

lemma BackwardAdjoint.hs_lt {d s₀ s : ℝ} {ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ) : s₀ < s := by
  have h1 : adj.Θ 0 < adj.Θ (s - s₀) := by rw [adj.hΘ0, adj.hΘL]; exact adj.hT
  have h2 : 0 < s - s₀ := adj.hΘ_strictMono.lt_iff_lt.mp h1
  linarith

/-- Helper: clamping a real number to `[a, b]`. -/
def clampIcc (a b x : ℝ) : ℝ := max a (min x b)

lemma clampIcc_continuous (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b := by
  unfold clampIcc
  exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

lemma clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  unfold clampIcc
  rw [min_eq_left hx.2, max_eq_right hx.1]

set_option maxHeartbeats 400000 in
/-- **Global backward adjoint existence** for `C²` endpoint `ζ`, `C¹` coefficients `A, ε`,
and nonnegative `C¹` terminal datum `ψ` vanishing at `0` and `ζ(s)`. -/
theorem backward_adjoint_exists {d s₀ s : ℝ} {ζ A ε ψ ψ' : ℝ → ℝ}
    (hd : 0 < d) (hs : s₀ < s)
    (hζ : ContDiff ℝ 2 ζ) (hA : ContDiff ℝ 1 A) (hε : ContDiff ℝ 1 ε)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t)
    (hψc : ContinuousOn ψ (Icc 0 (ζ s))) (hψ'c : ContinuousOn ψ' (Icc 0 (ζ s)))
    (hψd : ∀ x ∈ Icc 0 (ζ s), HasDerivAt ψ (ψ' x) x)
    (hψ0 : ψ 0 = 0) (hψ1 : ψ (ζ s) = 0)
    (hψnn : ∀ x ∈ Icc 0 (ζ s), 0 ≤ ψ x) :
    Nonempty (BackwardAdjoint d s₀ s ζ A ε ψ) := by
  set L : ℝ := s - s₀ with hLdef
  have hL : 0 < L := sub_pos.mpr hs
  have hζc : Continuous ζ := hζ.continuous
  have hζ'c : Continuous (deriv ζ) := hζ.continuous_deriv (by norm_num)
  have hζ''c : Continuous (deriv (deriv ζ)) :=
    (hζ.deriv' (n := 1)).continuous_deriv le_rfl
  have hAc : Continuous A := hA.continuous
  have hA'c : Continuous (deriv A) := hA.continuous_deriv le_rfl
  have hεc : Continuous ε := hε.continuous
  have hζd1 : ∀ t, HasDerivAt ζ (deriv ζ t) t := fun t =>
    (hζ.differentiable (by norm_num) t).hasDerivAt
  have hζd2 : ∀ t, HasDerivAt (deriv ζ) (deriv (deriv ζ) t) t := fun t =>
    ((hζ.deriv' (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hAd1 : ∀ t, HasDerivAt A (deriv A t) t := fun t =>
    (hA.differentiable one_ne_zero t).hasDerivAt
  -- Step 1: Extend positivity `1/8 ≤ ζ` to `[s₀ - η, s + η]`
  have hη_ex : ∃ η > 0, ∀ t ∈ Icc (s₀ - η) (s + η), 1 / 8 ≤ ζ t := by
    have h1 : ∀ᶠ t in 𝓝 s₀, (1 / 8 : ℝ) < ζ t :=
      hζc.continuousAt.eventually (lt_mem_nhds (by linarith [hζlo s₀ ⟨le_rfl, hs.le⟩]))
    have h2 : ∀ᶠ t in 𝓝 s, (1 / 8 : ℝ) < ζ t :=
      hζc.continuousAt.eventually (lt_mem_nhds (by linarith [hζlo s ⟨hs.le, le_rfl⟩]))
    obtain ⟨η₁, hη₁, h1'⟩ := Metric.eventually_nhds_iff.mp h1
    obtain ⟨η₂, hη₂, h2'⟩ := Metric.eventually_nhds_iff.mp h2
    refine ⟨min (η₁ / 2) (η₂ / 2), lt_min (by positivity) (by positivity), fun t ht => ?_⟩
    by_cases hmid : t ∈ Icc s₀ s
    · linarith [hζlo t hmid]
    · rcases lt_or_ge t s₀ with hlt | hge
      · have hdist : dist t s₀ < η₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
          have : min (η₁ / 2) (η₂ / 2) ≤ η₁ / 2 := min_le_left _ _
          linarith [ht.1]
        exact (h1' hdist).le
      · have hgt : s < t := lt_of_not_ge fun hle => hmid ⟨hge, hle⟩
        have hdist : dist t s < η₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          have : min (η₁ / 2) (η₂ / 2) ≤ η₂ / 2 := min_le_right _ _
          linarith [ht.2]
        exact (h2' hdist).le
  obtain ⟨η, hη, hζ_ext⟩ := hη_ex
  have hηL : -η ≤ L + η := by linarith
  -- Step 2: Global strictly increasing homeomorphism `Θ(τ) = ∫_0^τ speed(r) dr`
  set rClamp : ℝ → ℝ := clampIcc (-η) (L + η) with hrClampDef
  have hrClamp_mem : ∀ r, s - rClamp r ∈ Icc (s₀ - η) (s + η) := fun r => by
    have hm := clampIcc_mem hηL r
    exact ⟨by linarith [hm.2, hLdef], by linarith [hm.1]⟩
  have hζ_clamp_pos : ∀ r, 1 / 8 ≤ ζ (s - rClamp r) := fun r => hζ_ext _ (hrClamp_mem r)
  set speed : ℝ → ℝ := fun r => d / (ζ (s - rClamp r)) ^ 2 with hspeedDef
  have hspeed_cont : Continuous speed := by
    refine continuous_const.div ?_ fun r => pow_ne_zero 2 (by linarith [hζ_clamp_pos r])
    exact (hζc.comp (continuous_const.sub (clampIcc_continuous (-η) (L + η)))).pow 2
  have hspeed_pos : ∀ r, 0 < speed r := fun r => by
    have h1 : 0 < ζ (s - rClamp r) := by linarith [hζ_clamp_pos r]
    unfold speed; positivity
  -- Positive lower bound on `speed` (since `ζ` is bounded above on compact `[s₀ - η, s + η]`)
  obtain ⟨Mζ, hMζ⟩ := (isCompact_Icc (a := s₀ - η) (b := s + η)).exists_bound_of_continuousOn
    hζc.continuousOn
  have hMζ_pos : 0 < max Mζ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set msp : ℝ := d / (max Mζ 1) ^ 2 with hmspDef
  have hmsp_pos : 0 < msp := by positivity
  have hspeed_ge : ∀ r, msp ≤ speed r := fun r => by
    have h1 : 0 < ζ (s - rClamp r) := by linarith [hζ_clamp_pos r]
    have h2 : ζ (s - rClamp r) ≤ max Mζ 1 := by
      have hb := hMζ (s - rClamp r) (hrClamp_mem r)
      rw [Real.norm_eq_abs, abs_of_pos h1] at hb
      exact le_trans hb (le_max_left _ _)
    have hsq : (ζ (s - rClamp r)) ^ 2 ≤ (max Mζ 1) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hd.le (sq_pos_of_pos h1) hsq
  set Θ : ℝ → ℝ := fun τ => ∫ r in (0 : ℝ)..τ, speed r with hΘdef
  have hΘ0 : Θ 0 = 0 := by simp [hΘdef]
  have hΘ_deriv_all : ∀ τ, HasDerivAt Θ (speed τ) τ := fun τ =>
    (hspeed_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hΘ_cont : Continuous Θ := continuous_iff_continuousAt.mpr fun τ => (hΘ_deriv_all τ).continuousAt
  have hΘ_strictMono : StrictMono Θ := strictMono_of_deriv_pos fun τ => by
    rw [(hΘ_deriv_all τ).deriv]; exact hspeed_pos τ
  have hΘ_atTop : Tendsto Θ atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun τ hτ => ?_)
      (Tendsto.const_mul_atTop hmsp_pos tendsto_id)
    have h1 := intervalIntegral.integral_mono_on hτ (intervalIntegrable_const (μ := volume) (c := msp))
      (hspeed_cont.intervalIntegrable 0 τ) (fun r _ => hspeed_ge r)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    change msp * τ ≤ ∫ r in (0 : ℝ)..τ, speed r
    linarith only [h1]
  have hΘ_atBot : Tendsto Θ atBot atBot := by
    refine tendsto_atBot_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono fun τ hτ => ?_)
      (Tendsto.const_mul_atBot hmsp_pos tendsto_id)
    have h1 := intervalIntegral.integral_mono_on hτ (intervalIntegrable_const (μ := volume) (c := msp))
      (hspeed_cont.intervalIntegrable τ 0) (fun r _ => hspeed_ge r)
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h1
    change (∫ r in (0 : ℝ)..τ, speed r) ≤ msp * τ
    rw [intervalIntegral.integral_symm]
    linarith only [h1]
  have hΘ_surj : Function.Surjective Θ := hΘ_cont.surjective hΘ_atTop hΘ_atBot
  let eΘ : ℝ ≃ₜ ℝ := (hΘ_strictMono.orderIsoOfSurjective Θ hΘ_surj).toHomeomorph
  set τOf : ℝ → ℝ := fun θ => eΘ.symm θ with hτOfDef
  have hτOf_cont : Continuous τOf := eΘ.symm.continuous
  have hΘ_inv : ∀ θ, Θ (τOf θ) = θ := fun θ => eΘ.apply_symm_apply θ
  have hτ_inv : ∀ τ, τOf (Θ τ) = τ := fun τ => eΘ.symm_apply_apply τ
  have hτOf_deriv : ∀ θ, HasDerivAt τOf ((speed (τOf θ))⁻¹) θ := fun θ =>
    HasDerivAt.of_local_left_inverse hτOf_cont.continuousAt
      (hΘ_deriv_all (τOf θ)) (hspeed_pos (τOf θ)).ne'
      (Eventually.of_forall hΘ_inv)
  set T : ℝ := Θ L with hTdef
  set Text : ℝ := Θ (L + η / 2) with hTextDef
  have hT : 0 < T := by rw [hTdef, ← hΘ0]; exact hΘ_strictMono hL
  have hT_lt_ext : T < Text := hΘ_strictMono (by linarith)
  have hText_pos : 0 < Text := lt_trans hT hT_lt_ext
  have hΘ_deriv : ∀ τ ∈ Icc 0 L, HasDerivAt Θ (d / (ζ (s - τ)) ^ 2) τ := by
    intro τ hτ
    have h := hΘ_deriv_all τ
    have hcl : rClamp τ = τ := clampIcc_eq_self ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    simpa [hspeedDef, hcl] using h
  -- Step 3: Define globally continuous `β, β'` which satisfy `HasDerivAt β (β' θ) θ` on `[0, Text]`
  set rawβ : ℝ → ℝ := fun r =>
    (ζ (s - rClamp r)) ^ 2 / d * (A (s - rClamp r) - deriv ζ (s - rClamp r) / ζ (s - rClamp r))
    with hrawβDef
  set rawβ' : ℝ → ℝ := fun r =>
    -(2 * ζ (s - rClamp r) * deriv ζ (s - rClamp r) / d) *
      (A (s - rClamp r) - deriv ζ (s - rClamp r) / ζ (s - rClamp r)) +
    (ζ (s - rClamp r)) ^ 2 / d *
      (-deriv A (s - rClamp r) +
        (deriv (deriv ζ) (s - rClamp r) * ζ (s - rClamp r) - (deriv ζ (s - rClamp r)) ^ 2) /
          (ζ (s - rClamp r)) ^ 2)
    with hrawβ'Def
  have hrc_cont : Continuous fun r => s - rClamp r :=
    continuous_const.sub (clampIcc_continuous (-η) (L + η))
  have hrawβ_cont : Continuous rawβ := by
    refine (((hζc.comp hrc_cont).pow 2).div_const d).mul ?_
    exact (hAc.comp hrc_cont).sub
      ((hζ'c.comp hrc_cont).div (hζc.comp hrc_cont) fun r => by linarith [hζ_clamp_pos r])
  have hrawβ'_cont : Continuous rawβ' := by
    have hζ1 := hζc.comp hrc_cont
    have hζ2 := hζ'c.comp hrc_cont
    have hζ3 := hζ''c.comp hrc_cont
    have hA1 := hAc.comp hrc_cont
    have hA2 := hA'c.comp hrc_cont
    have hne : ∀ r, ζ (s - rClamp r) ≠ 0 := fun r => by linarith [hζ_clamp_pos r]
    refine (((((continuous_const.mul hζ1).mul hζ2).div_const d).neg).mul
      (hA1.sub (hζ2.div hζ1 hne))).add ?_
    refine ((hζ1.pow 2).div_const d).mul ?_
    exact hA2.neg.add (((hζ3.mul hζ1).sub (hζ2.pow 2)).div (hζ1.pow 2) fun r => pow_ne_zero 2 (hne r))
  set β : ℝ → ℝ := fun θ => rawβ (τOf θ) with hβdef
  set β' : ℝ → ℝ := fun θ => rawβ' (τOf θ) * (speed (τOf θ))⁻¹ with hβ'def
  have hβc : Continuous β := hrawβ_cont.comp hτOf_cont
  have hβ'c : Continuous β' :=
    (hrawβ'_cont.comp hτOf_cont).mul ((hspeed_cont.comp hτOf_cont).inv₀ fun θ => (hspeed_pos _).ne')
  have hrawβ_deriv : ∀ r ∈ Ioo (-η) (L + η), HasDerivAt rawβ (rawβ' r) r := by
    intro r hr
    have hmem_nhds : Ioo (-η) (L + η) ∈ 𝓝 r := Ioo_mem_nhds hr.1 hr.2
    have hev : rawβ =ᶠ[𝓝 r] fun q =>
        (ζ (s - q)) ^ 2 / d * (A (s - q) - deriv ζ (s - q) / ζ (s - q)) := by
      filter_upwards [hmem_nhds] with q hq
      have hcl : rClamp q = q := clampIcc_eq_self (Ioo_subset_Icc_self hq)
      simp only [hrawβDef, hcl]
    have hcl_r : rClamp r = r := clampIcc_eq_self (Ioo_subset_Icc_self hr)
    have hζpos_r : 0 < ζ (s - r) := by
      have h1 := hζ_clamp_pos r; rw [hcl_r] at h1; linarith
    have hsub : HasDerivAt (fun q : ℝ => s - q) (-1) r :=
      ((hasDerivAt_const r s).fun_sub (hasDerivAt_id' r)).congr_deriv (by ring)
    have hζr : HasDerivAt (fun q => ζ (s - q)) (-deriv ζ (s - r)) r :=
      ((hζd1 (s - r)).comp r hsub).congr_deriv (by ring)
    have hζ'r : HasDerivAt (fun q => deriv ζ (s - q)) (-deriv (deriv ζ) (s - r)) r :=
      ((hζd2 (s - r)).comp r hsub).congr_deriv (by ring)
    have hAr : HasDerivAt (fun q => A (s - q)) (-deriv A (s - r)) r :=
      ((hAd1 (s - r)).comp r hsub).congr_deriv (by ring)
    have hfac1 : HasDerivAt (fun q => (ζ (s - q)) ^ 2 / d)
        (-(2 * ζ (s - r) * deriv ζ (s - r) / d)) r := by
      have h1 := ((hζr.pow 2).div_const d)
      refine h1.congr_deriv ?_; ring
    have hfac2 : HasDerivAt (fun q => A (s - q) - deriv ζ (s - q) / ζ (s - q))
        (-deriv A (s - r) +
          (deriv (deriv ζ) (s - r) * ζ (s - r) - (deriv ζ (s - r)) ^ 2) / (ζ (s - r)) ^ 2) r := by
      have hq := hζ'r.div hζr hζpos_r.ne'
      refine (hAr.sub hq).congr_deriv ?_
      have hne := hζpos_r.ne'
      field_simp; ring
    have hprod := (hfac1.mul hfac2).congr_of_eventuallyEq hev
    refine hprod.congr_deriv ?_
    simp only [hrawβ'Def, hcl_r]
  have hβd : ∀ θ ∈ Icc 0 Text, HasDerivAt β (β' θ) θ := by
    intro θ hθ
    have hτ_ge : 0 ≤ τOf θ := by
      rw [← hτ_inv 0, hΘ0]; exact hΘ_strictMono.le_iff_le.mp (by rw [hΘ_inv, hΘ_inv]; exact hθ.1)
    have hτ_le : τOf θ ≤ L + η / 2 := by
      rw [← hτ_inv (L + η / 2), ← hTextDef]
      exact hΘ_strictMono.le_iff_le.mp (by rw [hΘ_inv, hΘ_inv]; exact hθ.2)
    have hτ_oo : τOf θ ∈ Ioo (-η) (L + η) := ⟨by linarith, by linarith⟩
    exact (hrawβ_deriv (τOf θ) hτ_oo).comp θ (hτOf_deriv θ)
  have hβ_eq : ∀ τ ∈ Icc 0 L,
      β (Θ τ) = (ζ (s - τ)) ^ 2 / d * (A (s - τ) - deriv ζ (s - τ) / ζ (s - τ)) := by
    intro τ hτ
    have hcl : rClamp τ = τ := clampIcc_eq_self ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    simp only [hβdef, hτ_inv, hrawβDef, hcl]
  -- Step 4: Prepare `C¹` odd 2-periodic initial datum `u₀(y) = oddExt (y ↦ ψ (ζ s * y))`
  have hζs_pos : 0 < ζ s := by linarith [hζlo s ⟨hs.le, le_rfl⟩]
  set f₀ : ℝ → ℝ := fun y => ψ (ζ s * y) with hf₀def
  set f₀' : ℝ → ℝ := fun y => ζ s * ψ' (ζ s * y) with hf₀'def
  have hf₀_cont : ContinuousOn f₀ (Icc 0 1) :=
    hψc.comp (continuousOn_const.mul continuousOn_id) fun y hy =>
      ⟨mul_nonneg hζs_pos.le hy.1, by nlinarith [hy.2]⟩
  have hf₀'_cont : ContinuousOn f₀' (Icc 0 1) :=
    continuousOn_const.mul (hψ'c.comp (continuousOn_const.mul continuousOn_id) fun y hy =>
      ⟨mul_nonneg hζs_pos.le hy.1, by nlinarith [hy.2]⟩)
  have hf₀_0 : f₀ 0 = 0 := by simp [hf₀def, hψ0]
  have hf₀_1 : f₀ 1 = 0 := by simp [hf₀def, hψ1]
  have hf₀_deriv : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f₀ (f₀' y) (Icc 0 1) y := by
    intro y hy
    have hmem : ζ s * y ∈ Icc 0 (ζ s) := ⟨mul_nonneg hζs_pos.le hy.1, by nlinarith [hy.2]⟩
    have hd1 : HasDerivAt f₀ (f₀' y) y := by
      have h := (hψd (ζ s * y) hmem).comp y ((hasDerivAt_id' y).const_mul (ζ s))
      refine h.congr_deriv ?_; simp only [hf₀'def]; ring
    exact hd1.hasDerivWithinAt
  set u₀ : ℝ → ℝ := oddExt f₀ with hu₀def
  set u₀' : ℝ → ℝ := evenExt f₀' with hu₀'def
  have hu₀_cont : Continuous u₀ := continuous_oddExt hf₀_cont hf₀_0 hf₀_1
  have hu₀'_cont : Continuous u₀' :=
    hf₀'_cont.comp_continuous continuous_triDist fun y => ⟨triDist_nonneg y, triDist_le_one y⟩
  have hu₀_deriv : ∀ y, HasDerivAt u₀ (u₀' y) y := oddExt_hasDerivAt hf₀_0 hf₀_1 hf₀_deriv
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf₀_cont
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf₀'_cont
  have hu₀_c1 : C1Data M₀ M₁ u₀ u₀' :=
    ⟨hu₀_cont, hu₀_deriv, hu₀'_cont,
      fun y => (abs_oddExt_le_evenExt_abs (f := f₀) y).trans (by
        simpa [Real.norm_eq_abs] using hM₀ (triDist y) ⟨triDist_nonneg y, triDist_le_one y⟩),
      fun y => by
        simpa [hu₀'def, evenExt, Real.norm_eq_abs] using
          hM₁ (triDist y) ⟨triDist_nonneg y, triDist_le_one y⟩⟩
  have hu₀_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ u₀ y := fun y hy => by
    rw [hu₀def]
    rcases hy.1.eq_or_lt with rfl | h0
    · simp [oddExt_zero]
    · rcases hy.2.eq_or_lt with rfl | h1
      · simp [oddExt_one]
      · rw [oddExt_of_Ioo f₀ h0 h1]
        exact hψnn (ζ s * y) ⟨mul_nonneg hζs_pos.le hy.1, by nlinarith [hy.2]⟩
  -- Step 5: Solve `u_θ = u_yy + β(θ) y u_y` on `[0, Text]` via `dirichlet_drift_exists`
  obtain ⟨u, uy, uyy, uθ, huc, huyc, huyyc, huθc, hu_bdry_ext, hu_init, hu_nonneg_ext,
      hu_dx_ext, hu_dxx_ext, hu_dt_ext⟩ :=
    dirichlet_drift_exists hText_pos hβc hβ'c hβd hu₀_c1 (oddExt_neg f₀) (oddExt_add_two f₀)
      hu₀_nonneg
  -- Step 6: Transform back to physical `(t, x)` variables
  set Eε : ℝ → ℝ := fun t => Real.exp (∫ r in t..s, ε r) with hEεDef
  have hEε_cont : Continuous Eε := by
    have hInt : Continuous fun t => ∫ r in t..s, ε r := by
      have h1 : Continuous fun t => ∫ r in s..t, ε r :=
        continuous_iff_continuousAt.mpr fun t =>
          (hεc.integral_hasStrictDerivAt s t).hasDerivAt.continuousAt
      have heq : (fun t => ∫ r in t..s, ε r) = fun t => -(∫ r in s..t, ε r) :=
        funext fun t => intervalIntegral.integral_symm s t
      rw [heq]; exact h1.neg
    exact Real.continuous_exp.comp hInt
  have hEε_deriv : ∀ t, HasDerivAt Eε (-ε t * Eε t) t := fun t => by
    have h1 : HasDerivAt (fun r => ∫ q in r..s, ε q) (-ε t) t := by
      have heq : (fun r => ∫ q in r..s, ε q) = fun r => -(∫ q in s..r, ε q) :=
        funext fun r => intervalIntegral.integral_symm s r
      rw [heq]; exact (hεc.integral_hasStrictDerivAt s t).hasDerivAt.neg
    refine h1.exp.congr_deriv ?_; simp only [hEεDef]; ring
  set φ : ℝ → ℝ → ℝ := fun t x => Eε t * u (Θ (s - t)) (x / ζ t) with hφdef
  set φx : ℝ → ℝ → ℝ := fun t x => Eε t * (ζ t)⁻¹ * uy (Θ (s - t)) (x / ζ t) with hφxdef
  set φxx : ℝ → ℝ → ℝ := fun t x => Eε t * ((ζ t) ^ 2)⁻¹ * uyy (Θ (s - t)) (x / ζ t) with hφxxdef
  set φt : ℝ → ℝ → ℝ := fun t x =>
    -ε t * Eε t * u (Θ (s - t)) (x / ζ t) +
      Eε t * (-(d / (ζ t) ^ 2) * uθ (Θ (s - t)) (x / ζ t) -
        x * deriv ζ t / (ζ t) ^ 2 * uy (Θ (s - t)) (x / ζ t)) with hφtdef
  have hΘ_mem : ∀ t ∈ Icc s₀ s, Θ (s - t) ∈ Icc 0 T := fun t ht =>
    ⟨by rw [← hΘ0]; exact hΘ_strictMono.monotone (by linarith [ht.2]),
     by rw [hTdef]; exact hΘ_strictMono.monotone (by linarith [ht.1, hLdef])⟩
  have hΘ_mem_oo : ∀ t ∈ Ico s₀ s, Θ (s - t) ∈ Ioo 0 Text := fun t ht =>
    ⟨by rw [← hΘ0]; exact hΘ_strictMono (sub_pos.mpr ht.2),
     lt_of_le_of_lt (hΘ_mem t ⟨ht.1, ht.2.le⟩).2 hT_lt_ext⟩
  have hζ_pos_Icc : ∀ t ∈ Icc s₀ s, 0 < ζ t := fun t ht => by linarith [hζlo t ht]
  have hmap_cont : ContinuousOn (fun p : ℝ × ℝ => (Θ (s - p.1), p.2 / ζ p.1))
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} :=
    (hΘ_cont.comp (continuous_const.sub continuous_fst)).continuousOn.prodMk
      (continuousOn_snd.div (hζc.comp continuous_fst).continuousOn fun p hp =>
        (hζ_pos_Icc p.1 hp.1).ne')
  have hφ_cont : ContinuousOn (Function.uncurry φ)
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} :=
    (hEε_cont.comp continuous_fst).continuousOn.mul (huc.comp_continuousOn hmap_cont)
  have hφx_cont : ContinuousOn (Function.uncurry φx)
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} :=
    ((hEε_cont.comp continuous_fst).continuousOn.mul
      (((hζc.comp continuous_fst).continuousOn (s := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)})).inv₀
        fun p hp => (hζ_pos_Icc p.1 hp.1).ne')).mul
      (huyc.comp_continuousOn hmap_cont)
  have hmap_Ico : MapsTo (fun p : ℝ × ℝ => (Θ (s - p.1), p.2 / ζ p.1))
      {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} (Ioi 0 ×ˢ Icc 0 1) := by
    intro p hp
    have hζp := hζ_pos_Icc p.1 ⟨hp.1.1, hp.1.2.le⟩
    exact ⟨(hΘ_mem_oo p.1 hp.1).1, div_nonneg hp.2.1 hζp.le, (div_le_one hζp).mpr hp.2.2⟩
  have hmap_cont_Ico : ContinuousOn (fun p : ℝ × ℝ => (Θ (s - p.1), p.2 / ζ p.1))
      {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} :=
    hmap_cont.mono fun p hp => ⟨⟨hp.1.1, hp.1.2.le⟩, hp.2⟩
  have hφxx_cont : ContinuousOn (Function.uncurry φxx)
      {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} :=
    ((hEε_cont.comp continuous_fst).continuousOn.mul
      ((((hζc.comp continuous_fst).pow 2).continuousOn
        (s := {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)})).inv₀ fun p hp =>
        pow_ne_zero 2 (hζ_pos_Icc p.1 ⟨hp.1.1, hp.1.2.le⟩).ne')).mul
      (huyyc.comp hmap_cont_Ico hmap_Ico)
  have hφt_cont : ContinuousOn (Function.uncurry φt)
      {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} := by
    have hne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)}, (ζ p.1) ^ 2 ≠ 0 :=
      fun p hp => pow_ne_zero 2 (hζ_pos_Icc p.1 ⟨hp.1.1, hp.1.2.le⟩).ne'
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => -ε p.1 * Eε p.1 * u (Θ (s - p.1)) (p.2 / ζ p.1))
        {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} :=
      (((hεc.comp continuous_fst).neg.mul (hEε_cont.comp continuous_fst)).continuousOn).mul
        (huc.comp_continuousOn hmap_cont_Ico)
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => -(d / (ζ p.1) ^ 2) * uθ (Θ (s - p.1)) (p.2 / ζ p.1))
        {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} :=
      ((continuousOn_const.div ((hζc.comp continuous_fst).pow 2).continuousOn hne).neg).mul
        (huθc.comp hmap_cont_Ico hmap_Ico)
    have hc3 : ContinuousOn (fun p : ℝ × ℝ =>
        p.2 * deriv ζ p.1 / (ζ p.1) ^ 2 * uy (Θ (s - p.1)) (p.2 / ζ p.1))
        {p : ℝ × ℝ | p.1 ∈ Ico s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} :=
      ((continuousOn_snd.mul (hζ'c.comp continuous_fst).continuousOn).div
        ((hζc.comp continuous_fst).pow 2).continuousOn hne).mul
        (huyc.comp_continuousOn hmap_cont_Ico)
    exact hc1.add ((hEε_cont.comp continuous_fst).continuousOn.mul (hc2.sub hc3))
  have hφ_bdry : ∀ t ∈ Icc s₀ s, φ t 0 = 0 ∧ φ t (ζ t) = 0 := by
    intro t ht
    have hΘm := hΘ_mem t ht
    have hΘe : Θ (s - t) ∈ Icc 0 Text := ⟨hΘm.1, le_trans hΘm.2 hT_lt_ext.le⟩
    have hζne : ζ t ≠ 0 := (hζ_pos_Icc t ht).ne'
    constructor
    · simp only [hφdef, zero_div, (hu_bdry_ext _ hΘe).1, mul_zero]
    · simp only [hφdef, div_self hζne, (hu_bdry_ext _ hΘe).2, mul_zero]
  have hφ_term : ∀ x ∈ Icc 0 (ζ s), φ s x = ψ x := by
    intro x hx
    have hy : x / ζ s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hζs_pos.le, (div_le_one hζs_pos).mpr hx.2⟩
    simp only [hφdef, hEεDef, intervalIntegral.integral_same, Real.exp_zero, one_mul, sub_self, hΘ0,
      hu_init _ hy, hu₀def]
    rcases hy.1.eq_or_lt with h0 | h0
    · have hx0 : x = 0 := by
        have h := (div_eq_iff hζs_pos.ne').mp h0.symm
        linarith
      rw [← h0, oddExt_zero, hx0, hψ0]
    · rcases hy.2.eq_or_lt with h1 | h1
      · have hx1 : x = ζ s := by linarith [(div_eq_iff hζs_pos.ne').mp h1]
        rw [h1, oddExt_one, hx1, hψ1]
      · rw [oddExt_of_Ioo f₀ h0 h1, hf₀def]
        dsimp only
        rw [mul_div_cancel₀ _ hζs_pos.ne']
  have hφ_nonneg : ∀ t ∈ Icc s₀ s, ∀ x ∈ Icc 0 (ζ t), 0 ≤ φ t x := by
    intro t ht x hx
    have hΘe : Θ (s - t) ∈ Icc 0 Text := ⟨(hΘ_mem t ht).1, le_trans (hΘ_mem t ht).2 hT_lt_ext.le⟩
    have hζp := hζ_pos_Icc t ht
    exact mul_nonneg (Real.exp_pos _).le
      (hu_nonneg_ext _ hΘe _ ⟨div_nonneg hx.1 hζp.le, (div_le_one hζp).mpr hx.2⟩)
  have hφ_dx : ∀ t ∈ Icc s₀ s, ∀ x, HasDerivAt (φ t) (φx t x) x := by
    intro t ht x
    have hΘe : Θ (s - t) ∈ Icc 0 Text := ⟨(hΘ_mem t ht).1, le_trans (hΘ_mem t ht).2 hT_lt_ext.le⟩
    have h1 := ((hu_dx_ext _ hΘe (x / ζ t)).comp x ((hasDerivAt_id' x).div_const (ζ t))).const_mul (Eε t)
    refine h1.congr_deriv ?_; simp only [hφxdef, div_eq_mul_inv]; ring
  have hφ_dxx : ∀ t ∈ Ico s₀ s, ∀ x, HasDerivAt (φx t) (φxx t x) x := by
    intro t ht x
    have hΘoo := hΘ_mem_oo t ht
    have h1 := ((hu_dxx_ext _ ⟨hΘoo.1, hΘoo.2.le⟩ (x / ζ t)).comp x
      ((hasDerivAt_id' x).div_const (ζ t))).const_mul (Eε t * (ζ t)⁻¹)
    refine h1.congr_deriv ?_; simp only [hφxxdef, div_eq_mul_inv]; ring
  have hφ_dt : ∀ t ∈ Ico s₀ s, ∀ x ∈ Icc 0 (ζ t),
      HasDerivAt (fun r => φ r x) (φt t x) t ∧
      φt t x + d * φxx t x + A t * x * φx t x + ε t * φ t x = 0 := by
    intro t ht x hx
    have htI : t ∈ Icc s₀ s := ⟨ht.1, ht.2.le⟩
    have hζp := hζ_pos_Icc t htI
    have hΘoo := hΘ_mem_oo t ht
    have hy : x / ζ t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hζp.le, (div_le_one hζp).mpr hx.2⟩
    have hg : HasDerivAt (fun r => Θ (s - r)) (-(d / (ζ t) ^ 2)) t := by
      have hsub : HasDerivAt (fun r : ℝ => s - r) (-1) t :=
        ((hasDerivAt_const t s).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have h1 := (hΘ_deriv (s - t) ⟨by linarith [ht.2], by linarith [ht.1, hLdef]⟩).comp t hsub
      rw [sub_sub_cancel] at h1
      exact h1.congr_deriv (by ring)
    have hh : HasDerivAt (fun r => x / ζ r) (-(x * deriv ζ t / (ζ t) ^ 2)) t := by
      have h1 := (hasDerivAt_const t x).div (hζd1 t) hζp.ne'
      refine h1.congr_deriv ?_; ring
    have hcomp := hasDerivAt_comp_two (u := u) (ut := uθ) (ux := uy) hg hh
      (hu_dt_ext _ ⟨hΘoo.1, hΘoo.2.le⟩ _ hy).1
      (Filter.eventually_of_mem (Ioo_mem_nhds hΘoo.1 hΘoo.2) fun θ hθ =>
        hu_dx_ext θ (Ioo_subset_Icc_self hθ))
      huyc.continuousAt
    have hdt : HasDerivAt (fun r => φ r x) (φt t x) t := by
      refine ((hEε_deriv t).mul hcomp).congr_deriv ?_
      simp only [hφtdef]; ring
    refine ⟨hdt, ?_⟩
    have hpde_u := (hu_dt_ext _ ⟨hΘoo.1, hΘoo.2.le⟩ _ hy).2
    have hβt := hβ_eq (s - t) ⟨by linarith [ht.2], by linarith [ht.1, hLdef]⟩
    simp only [sub_sub_cancel] at hβt
    simp only [hφtdef, hφxxdef, hφxdef, hφdef, hpde_u, hβt]
    have hζne : ζ t ≠ 0 := hζp.ne'
    have hdne : d ≠ 0 := hd.ne'
    field_simp
    ring
  have hφ_dt_straight : ∀ t ∈ Ioo s₀ s, ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => φ r (ζ r * y)) (φt t (ζ t * y) + deriv ζ t * y * φx t (ζ t * y)) t := by
    intro t ht y hy
    have htI : t ∈ Icc s₀ s := Ioo_subset_Icc_self ht
    have hζp := hζ_pos_Icc t htI
    have hΘoo := hΘ_mem_oo t ⟨ht.1.le, ht.2⟩
    have hev : (fun r => φ r (ζ r * y)) =ᶠ[𝓝 t] fun r => Eε r * u (Θ (s - r)) y := by
      filter_upwards [hζc.continuousAt.eventually (lt_mem_nhds hζp)] with r hr
      simp only [hφdef, mul_div_cancel_left₀ y hr.ne']
    have hg : HasDerivAt (fun r => Θ (s - r)) (-(d / (ζ t) ^ 2)) t := by
      have hsub : HasDerivAt (fun r : ℝ => s - r) (-1) t :=
        ((hasDerivAt_const t s).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have h1 := (hΘ_deriv (s - t) ⟨by linarith [ht.2], by linarith [ht.1, hLdef]⟩).comp t hsub
      rw [sub_sub_cancel] at h1
      exact h1.congr_deriv (by ring)
    have hu_t : HasDerivAt (fun r => u (Θ (s - r)) y) (uθ (Θ (s - t)) y * -(d / (ζ t) ^ 2)) t := by
      have h1 := (hu_dt_ext _ ⟨hΘoo.1, hΘoo.2.le⟩ y hy).1.comp t hg
      exact h1
    refine (((hEε_deriv t).mul hu_t).congr_of_eventuallyEq hev).congr_deriv ?_
    have hζne : ζ t ≠ 0 := hζp.ne'
    simp only [hφtdef, hφxdef, mul_div_cancel_left₀ y hζne]
    field_simp; ring
  exact ⟨{
    φ := φ, φx := φx, φxx := φxx, φt := φt
    u := u, uy := uy, uyy := uyy, uθ := uθ
    Θ := Θ, τOf := τOf, β := β, T := T, hT := hT
    hΘ0 := hΘ0, hΘL := hTdef.symm, hΘ_strictMono := hΘ_strictMono
    hΘ_inv := hΘ_inv, hτ_inv := hτ_inv, hΘ_deriv := hΘ_deriv
    hβc := hβc, hβ_eq := hβ_eq
    huc := huc, huyc := huyc, huyyc := huyyc, huθc := huθc
    hu_bdry := fun θ hθ => hu_bdry_ext θ ⟨hθ.1, le_trans hθ.2 hT_lt_ext.le⟩
    hu_dx := fun θ hθ => hu_dx_ext θ ⟨hθ.1, le_trans hθ.2 hT_lt_ext.le⟩
    hu_dxx := fun θ hθ => hu_dxx_ext θ ⟨hθ.1, le_trans hθ.2 hT_lt_ext.le⟩
    hu_dt := fun θ hθ => hu_dt_ext θ ⟨hθ.1, le_trans hθ.2 hT_lt_ext.le⟩
    hφ_eq := fun t x => rfl, hφx_eq := fun t x => rfl
    hφ_cont := hφ_cont, hφx_cont := hφx_cont, hφxx_cont := hφxx_cont, hφt_cont := hφt_cont
    hφ_bdry := hφ_bdry, hφ_term := hφ_term, hφ_nonneg := hφ_nonneg
    hφ_dx := hφ_dx, hφ_dxx := hφ_dxx, hφ_dt := hφ_dt, hφ_dt_straight := hφ_dt_straight
  }⟩

/-! ### 2. Unified `L^∞` and `L¹` decay of the weighted adjoint `q(τ, x)` (all `0 < d ≤ k`) -/

/-- Weighted forward-time adjoint `q(τ, x) = exp(a(s - τ) x² / (2k)) φ(s - τ, x)`. -/
noncomputable def weightedAdj (a : ℝ → ℝ) (k s : ℝ) (φ : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  Real.exp (a (s - τ) * x ^ 2 / (2 * k)) * φ (s - τ) x

/-- Pointwise PDE for `q = weightedAdj`:
`q_τ - d q_xx + b(τ) x q_x = κ(τ, x) q ≤ -(d / (2k)) a(s - τ) q`. -/
lemma weightedAdj_pde {d k s₀ s : ℝ} {a ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k)
    (ha : ContDiff ℝ 1 a)
    (hapos : ∀ t ∈ Icc s₀ s, 0 < a t)
    (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hslow : ∀ t ∈ Icc s₀ s,
      (|A t - a t| + |ε t| + |deriv a t|) * (4 * a t / k + 2 / k + 1) ≤ d * a t / (2 * k))
    {τ : ℝ} (hτ : τ ∈ Ioc 0 (s - s₀)) {x : ℝ} (hx0 : 0 < x) (hxζ : x < ζ (s - τ)) :
    let q := weightedAdj a k s adj.φ
    DifferentiableAt ℝ (fun r => q r x) τ ∧
    DifferentiableAt ℝ (q τ) x ∧
    DifferentiableAt ℝ (deriv (q τ)) x ∧
    deriv (fun r => q r x) τ - d * deriv (deriv (q τ)) x +
      (2 * d * a (s - τ) / k - A (s - τ)) * x * deriv (q τ) x ≤
      -(d / (2 * k)) * a (s - τ) * q τ x := by
  intro q
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have htIco : s - τ ∈ Ico s₀ s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have htIcc : s - τ ∈ Icc s₀ s := ⟨htIco.1, htIco.2.le⟩
  have hxIcc : x ∈ Icc 0 (ζ (s - τ)) := ⟨hx0.le, hxζ.le⟩
  set W : ℝ → ℝ → ℝ := fun r y => Real.exp (a (s - r) * y ^ 2 / (2 * k)) with hWdef
  have hsub : HasDerivAt (fun r : ℝ => s - r) (-1) τ :=
    ((hasDerivAt_const τ s).fun_sub (hasDerivAt_id' τ)).congr_deriv (by ring)
  have had : HasDerivAt (fun r => a (s - r)) (-deriv a (s - τ)) τ :=
    ((ha.differentiable one_ne_zero (s - τ)).hasDerivAt.comp τ hsub).congr_deriv (by ring)
  have hWt : HasDerivAt (fun r => W r x) (W τ x * (-deriv a (s - τ) * x ^ 2 / (2 * k))) τ := by
    have h1 := ((had.mul_const (x ^ 2)).div_const (2 * k)).exp
    refine h1.congr_deriv ?_; simp only [hWdef]
  have hφt := adj.hφ_dt (s - τ) htIco x hxIcc
  have hφ_tau : HasDerivAt (fun r => adj.φ (s - r) x) (-adj.φt (s - τ) x) τ :=
    (hφt.1.comp τ hsub).congr_deriv (by ring)
  have hqt : HasDerivAt (fun r => q r x)
      (W τ x * (-deriv a (s - τ) * x ^ 2 / (2 * k)) * adj.φ (s - τ) x +
        W τ x * (-adj.φt (s - τ) x)) τ := hWt.mul hφ_tau
  have hqx_all : ∀ y, HasDerivAt (q τ)
      (W τ y * (a (s - τ) * y / k * adj.φ (s - τ) y + adj.φx (s - τ) y)) y := by
    intro y
    have hWx : HasDerivAt (W τ) (W τ y * (a (s - τ) * y / k)) y := by
      have h1 := (((hasDerivAt_pow 2 y).const_mul (a (s - τ))).div_const (2 * k)).exp
      refine h1.congr_deriv ?_; simp only [hWdef]; field_simp; ring
    refine (hWx.mul (adj.hφ_dx (s - τ) htIcc y)).congr_deriv ?_; ring
  have hderiv_q : deriv (q τ) = fun y => W τ y * (a (s - τ) * y / k * adj.φ (s - τ) y + adj.φx (s - τ) y) :=
    funext fun y => (hqx_all y).deriv
  have hqxx : HasDerivAt (deriv (q τ))
      (W τ x * ((a (s - τ) / k + (a (s - τ) * x / k) ^ 2) * adj.φ (s - τ) x +
        2 * (a (s - τ) * x / k) * adj.φx (s - τ) x + adj.φxx (s - τ) x)) x := by
    rw [hderiv_q]
    have hWx : HasDerivAt (W τ) (W τ x * (a (s - τ) * x / k)) x := by
      have h1 := (((hasDerivAt_pow 2 x).const_mul (a (s - τ))).div_const (2 * k)).exp
      refine h1.congr_deriv ?_; simp only [hWdef]; field_simp; ring
    have hlin : HasDerivAt (fun y => a (s - τ) * y / k) (a (s - τ) / k) x := by
      simpa using ((hasDerivAt_id' x).const_mul (a (s - τ))).div_const k
    have hinner := (hlin.fun_mul (adj.hφ_dx (s - τ) htIcc x)).fun_add (adj.hφ_dxx (s - τ) htIco x)
    refine (hWx.fun_mul hinner).congr_deriv ?_; ring
  refine ⟨hqt.differentiableAt, (hqx_all x).differentiableAt, hqxx.differentiableAt, ?_⟩
  rw [hqt.deriv, (hqx_all x).deriv, hqxx.deriv]
  have hcoef := weighted_coefficient hd hdk (hapos (s - τ) htIcc) hx0.le
    (hxζ.le.trans (hζhi (s - τ) htIcc)) le_rfl (hslow (s - τ) htIcc)
  have hqnn : 0 ≤ q τ x := mul_nonneg (Real.exp_pos _).le (adj.hφ_nonneg (s - τ) htIcc x hxIcc)
  have hφt_eq : -adj.φt (s - τ) x =
      d * adj.φxx (s - τ) x + A (s - τ) * x * adj.φx (s - τ) x + ε (s - τ) * adj.φ (s - τ) x := by
    linarith [hφt.2]
  have halg : W τ x * (-deriv a (s - τ) * x ^ 2 / (2 * k)) * adj.φ (s - τ) x +
      W τ x * (d * adj.φxx (s - τ) x + A (s - τ) * x * adj.φx (s - τ) x + ε (s - τ) * adj.φ (s - τ) x) -
      d * (W τ x * ((a (s - τ) / k + (a (s - τ) * x / k) ^ 2) * adj.φ (s - τ) x +
        2 * (a (s - τ) * x / k) * adj.φx (s - τ) x + adj.φxx (s - τ) x)) +
      (2 * d * a (s - τ) / k - A (s - τ)) * x *
        (W τ x * (a (s - τ) * x / k * adj.φ (s - τ) x + adj.φx (s - τ) x)) =
      (-(d * a (s - τ) / k) + a (s - τ) / k * (d * a (s - τ) / k - A (s - τ)) * x ^ 2 -
        deriv a (s - τ) * x ^ 2 / (2 * k) + ε (s - τ)) * q τ x := by
    change _ = _ * (W τ x * adj.φ (s - τ) x)
    have hkne : k ≠ 0 := hk.ne'
    field_simp; ring
  rw [hφt_eq, halg]
  calc (-(d * a (s - τ) / k) + a (s - τ) / k * (d * a (s - τ) / k - A (s - τ)) * x ^ 2 -
        deriv a (s - τ) * x ^ 2 / (2 * k) + ε (s - τ)) * q τ x
      ≤ -(d * a (s - τ) / (2 * k)) * q τ x := mul_le_mul_of_nonneg_right hcoef hqnn
    _ = -(d / (2 * k)) * a (s - τ) * q τ x := by ring

/-- **`L^∞` decay of the weighted adjoint** for ALL `0 < d ≤ k`:
`q(τ, x) ≤ S₀ * exp(-(d / (2k)) ∫_{s-τ}^s a)`. -/
theorem adjoint_Linf_decay {d k s₀ s S₀ : ℝ} {a ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k)
    (ha : ContDiff ℝ 1 a) (hζ : Continuous ζ) (hA : Continuous A)
    (hapos : ∀ t ∈ Icc s₀ s, 0 < a t)
    (hζlo : ∀ t ∈ Icc s₀ s, 0 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hslow : ∀ t ∈ Icc s₀ s,
      (|A t - a t| + |ε t| + |deriv a t|) * (4 * a t / k + 2 / k + 1) ≤ d * a t / (2 * k))
    (hS₀ : ∀ x ∈ Icc 0 (ζ s), weightedAdj a k s adj.φ 0 x ≤ S₀) :
    ∀ τ ∈ Icc 0 (s - s₀), ∀ x ∈ Icc 0 (ζ (s - τ)),
      weightedAdj a k s adj.φ τ x ≤
        S₀ * Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hs_lt : s₀ < s := adj.hs_lt
  have hS₀nn : 0 ≤ S₀ := by
    have h0 := hS₀ 0 ⟨le_rfl, hζlo s ⟨hs_lt.le, le_rfl⟩⟩
    have hnn : 0 ≤ weightedAdj a k s adj.φ 0 0 := by
      unfold weightedAdj
      simp only [sub_zero, (adj.hφ_bdry s ⟨hs_lt.le, le_rfl⟩).1, mul_zero, le_rfl]
    linarith
  set q := weightedAdj a k s adj.φ with hqdef
  set w₂ : ℝ → ℝ → ℝ := fun τ _ => S₀ * Real.exp (-(d / (2 * k)) * ∫ r in (0 : ℝ)..τ, a (s - r))
    with hw₂def
  have hInt_eq : ∀ τ, (∫ r in (0 : ℝ)..τ, a (s - r)) = ∫ r in (s - τ)..s, a r := fun τ => by
    have := intervalIntegral.integral_comp_sub_left a s (a := (0 : ℝ)) (b := τ)
    simp only [sub_zero] at this
    exact this
  have hζrev : Continuous fun τ => ζ (s - τ) := hζ.comp (continuous_const.sub continuous_id)
  have hq_cont : ContinuousOn (Function.uncurry q)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ p.2 ∧ p.2 ≤ ζ (s - p.1)} := by
    have hW : Continuous fun p : ℝ × ℝ => Real.exp (a (s - p.1) * p.2 ^ 2 / (2 * k)) :=
      Real.continuous_exp.comp
        (((ha.continuous.comp (continuous_const.sub continuous_fst)).mul (continuous_snd.pow 2)).div_const _)
    have hφ' : ContinuousOn (fun p : ℝ × ℝ => adj.φ (s - p.1) p.2)
        {p : ℝ × ℝ | p.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ p.2 ∧ p.2 ≤ ζ (s - p.1)} :=
      ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun p : ℝ × ℝ => (s - p.1, p.2))
        adj.hφ_cont ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2.1, hp.2.2⟩
    exact hW.continuousOn.mul hφ'
  have hw₂_deriv : ∀ τ, HasDerivAt (fun r => w₂ r 0) (-(d / (2 * k)) * a (s - τ) * w₂ τ 0) τ := by
    intro τ
    have hI : HasDerivAt (fun r => ∫ u in (0 : ℝ)..r, a (s - u)) (a (s - τ)) τ :=
      ((ha.continuous.comp (continuous_const.sub continuous_id)).integral_hasStrictDerivAt 0 τ).hasDerivAt
    refine ((hI.const_mul (-(d / (2 * k)))).exp.const_mul S₀).congr_deriv ?_
    simp only [hw₂def]; ring
  have hw₂_cont : Continuous (Function.uncurry w₂) := by
    have h1 : Continuous fun τ => w₂ τ 0 :=
      continuous_iff_continuousAt.mpr fun τ => (hw₂_deriv τ).continuousAt
    exact h1.comp continuous_fst
  obtain ⟨Bb, hBb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s - s₀)).exists_bound_of_continuousOn
    ((continuous_const.mul (ha.continuous.comp (continuous_const.sub continuous_id)) |>.div_const k).sub
      (hA.comp (continuous_const.sub continuous_id))).continuousOn
  have hBb_nn : 0 ≤ max Bb 0 := le_max_right _ _
  have hcmp := semilinear_comparison_interval (t₀ := 0) (t₁ := s - s₀) (L := 0) (D := d)
    (B := 2 * max Bb 0) (ℓ := fun _ => (0 : ℝ)) (r := fun τ => ζ (s - τ))
    continuous_const hζrev (w₁ := q) (w₂ := w₂)
    (d := fun _ _ => d) (b := fun τ x => (2 * d * a (s - τ) / k - A (s - τ)) * x)
    (f := fun τ _ u => -(d / (2 * k)) * a (s - τ) * u)
    hq_cont hw₂_cont.continuousOn
    (fun τ hτ x hx0 hxζ => (weightedAdj_pde adj hd hdk ha hapos hζhi hslow hτ hx0 hxζ).1)
    (fun τ _ _ _ _ => (hw₂_deriv τ).differentiableAt)
    (fun τ hτ x hx0 hxζ => (weightedAdj_pde adj hd hdk ha hapos hζhi hslow hτ hx0 hxζ).2.1)
    (fun _ _ _ _ _ => (hasDerivAt_const _ _).differentiableAt)
    (fun τ hτ x hx0 hxζ => (weightedAdj_pde adj hd hdk ha hapos hζhi hslow hτ hx0 hxζ).2.2.1)
    (fun τ _ x _ _ => by
      have : deriv (w₂ τ) = fun _ => 0 := funext fun y => deriv_const y _
      rw [this]; exact (hasDerivAt_const x (0 : ℝ)).differentiableAt)
    (fun _ _ _ _ _ => ⟨hd.le, le_rfl⟩)
    (fun τ hτ x hx0 hxζ => by
      have hτI := Ioc_subset_Icc_self hτ
      have h1 : |2 * d * a (s - τ) / k - A (s - τ)| ≤ max Bb 0 := by
        have hb := hBb τ hτI
        rw [Real.norm_eq_abs] at hb
        exact le_trans hb (le_max_left _ _)
      have hx2 : x ≤ 2 := hxζ.le.trans (hζhi (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      rw [abs_mul, abs_of_pos hx0]
      calc |2 * d * a (s - τ) / k - A (s - τ)| * x ≤ max Bb 0 * 2 :=
            mul_le_mul h1 hx2 hx0.le hBb_nn
        _ = 2 * max Bb 0 := by ring)
    (fun τ hτ x hx0 hxζ => (weightedAdj_pde adj hd hdk ha hapos hζhi hslow hτ hx0 hxζ).2.2.2)
    (fun τ _ x _ _ => by
      have h1 : deriv (w₂ τ) = fun _ => 0 := funext fun y => deriv_const y _
      rw [(hw₂_deriv τ).deriv, h1, deriv_const]; ring_nf; exact le_rfl)
    (fun τ hτ x _ _ hlt => by
      have ha_nn : 0 ≤ a (s - τ) := (hapos (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).le
      have hcoef : 0 ≤ d / (2 * k) * a (s - τ) := by positivity
      have hdiff : 0 ≤ q τ x - w₂ τ x := by linarith
      nlinarith)
    (fun x hx0 hxζ => by
      simp only [hw₂def, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
      exact hS₀ x ⟨hx0, by simpa only [sub_zero] using hxζ⟩)
    (fun τ hτ _ => by
      have htI : s - τ ∈ Icc s₀ s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simp only [hqdef, weightedAdj, (adj.hφ_bdry (s - τ) htI).1, mul_zero, hw₂def]
      exact mul_nonneg hS₀nn (Real.exp_pos _).le)
    (fun τ hτ _ => by
      have htI : s - τ ∈ Icc s₀ s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simp only [hqdef, weightedAdj, (adj.hφ_bdry (s - τ) htI).2, mul_zero, hw₂def]
      exact mul_nonneg hS₀nn (Real.exp_pos _).le)
  intro τ hτ x hx
  have hres := hcmp τ hτ x hx.1 hx.2
  simpa only [hw₂def, hInt_eq] using hres

/-- Product integrability of `(z, y) ↦ heatKernel P (z - y) * q₀ y` for `q₀ ∈ L¹`. -/
lemma integrable_heatKernel_mul {P : ℝ} (hP : 0 < P) {q₀ : ℝ → ℝ}
    (hq₀_int : Integrable q₀ volume) :
    Integrable (Function.uncurry fun z y => heatKernel P (z - y) * q₀ y) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun z y => heatKernel P (z - y) * q₀ y)
      (volume.prod volume) :=
    (heatKernel_continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hq₀_int.aestronglyMeasurable.comp_snd)
  rw [MeasureTheory.integrable_prod_iff' hmeas]
  refine ⟨Eventually.of_forall fun y => ((integrable_heatKernel hP).comp_sub_right y).mul_const (q₀ y), ?_⟩
  refine hq₀_int.norm.congr (Eventually.of_forall fun y => ?_)
  dsimp only [Function.uncurry]
  have h1 : (∫ z, ‖heatKernel P (z - y) * q₀ y‖) = (∫ z, heatKernel P (z - y)) * |q₀ y| := by
    rw [← integral_mul_const]
    exact congrArg (MeasureTheory.integral volume) (funext fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)])
  rw [h1, integral_sub_right_eq_self (heatKernel P) y, integral_heatKernel hP, one_mul, Real.norm_eq_abs]

/-- Helper: `∫ z, heatSG P q₀ z = ∫ y, q₀ y` for integrable `q₀`. -/
lemma integral_heatSG_eq {P : ℝ} (hP : 0 < P) {q₀ : ℝ → ℝ}
    (hq₀_int : Integrable q₀ volume) :
    (∫ z, heatSG P q₀ z) = ∫ y, q₀ y := by
  have hprod := integrable_heatKernel_mul hP hq₀_int
  unfold heatSG
  rw [MeasureTheory.integral_integral_swap hprod]
  refine congrArg (MeasureTheory.integral volume) (funext fun y => ?_)
  rw [integral_mul_const, integral_sub_right_eq_self (heatKernel P) y,
    integral_heatKernel hP, one_mul]

/-- Auxiliary drift coefficient `b(r) = 2 d a(s - r) / k - A(s - r)` for free-Gaussian comparison. -/
private noncomputable def fgDrift (d k s : ℝ) (a A : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * d * a (s - r) / k - A (s - r)

/-- Auxiliary rescaling `σ(τ) = exp(-∫_0^τ b)`. -/
private noncomputable def fgSigma (d k s : ℝ) (a A : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (-(∫ r in (0 : ℝ)..τ, fgDrift d k s a A r))

/-- Auxiliary variance `p(τ) = d ∫_0^τ σ²`. -/
private noncomputable def fgVar (d k s : ℝ) (a A : ℝ → ℝ) (τ : ℝ) : ℝ :=
  d * ∫ r in (0 : ℝ)..τ, (fgSigma d k s a A r) ^ 2

/-- Auxiliary decay factor `E(τ) = exp(-(d / (2k)) ∫_0^τ a(s - r))`. -/
private noncomputable def fgDecay (d k s : ℝ) (a : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (-(d / (2 * k)) * ∫ r in (0 : ℝ)..τ, a (s - r))

/-- Auxiliary free-Gaussian supersolution `F(τ, x)`. -/
private noncomputable def fgSupersol (d k s : ℝ) (a A q₀ : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  if 0 < τ then fgDecay d k s a τ * heatSG (fgVar d k s a A τ) q₀ (fgSigma d k s a A τ * x) else q₀ x

set_option maxHeartbeats 600000 in
/-- Helper (Steps 1–4 of `adjoint_L1_decay`): free-Gaussian supersolution domination `q ≤ fgSupersol`. -/
private lemma free_gauss_supersol_le {d k s₀ s Mq : ℝ} {a ζ A ε ψ q₀ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k)
    (ha : ContDiff ℝ 1 a) (hζ : Continuous ζ) (hA : Continuous A)
    (hapos : ∀ t ∈ Icc s₀ s, 0 < a t)
    (_hζlo : ∀ t ∈ Icc s₀ s, 0 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hslow : ∀ t ∈ Icc s₀ s,
      (|A t - a t| + |ε t| + |deriv a t|) * (4 * a t / k + 2 / k + 1) ≤ d * a t / (2 * k))
    (hq₀_cont : Continuous q₀) (hq₀_nn : ∀ y, 0 ≤ q₀ y) (hq₀_bdd : ∀ y, |q₀ y| ≤ Mq)
    (hq₀_eq : ∀ x ∈ Icc 0 (ζ s), q₀ x = weightedAdj a k s adj.φ 0 x) :
    ContinuousOn (Function.uncurry (fgSupersol d k s a A q₀))
      {r : ℝ × ℝ | r.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ r.2 ∧ r.2 ≤ ζ (s - r.1)} ∧
    (∀ τ ∈ Icc 0 (s - s₀), ∀ x ∈ Icc 0 (ζ (s - τ)),
      weightedAdj a k s adj.φ τ x ≤ fgSupersol d k s a A q₀ τ x) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hs_lt : s₀ < s := adj.hs_lt
  set q := weightedAdj a k s adj.φ with hqdef
  set b := fgDrift d k s a A with hbdef
  set σ := fgSigma d k s a A with hσdef
  set p := fgVar d k s a A with hpdef
  set E := fgDecay d k s a with hEdef
  set F := fgSupersol d k s a A q₀ with hFdef
  have hq_cont : ContinuousOn (Function.uncurry q)
      {r : ℝ × ℝ | r.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ r.2 ∧ r.2 ≤ ζ (s - r.1)} := by
    have hW : Continuous fun r : ℝ × ℝ => Real.exp (a (s - r.1) * r.2 ^ 2 / (2 * k)) :=
      Real.continuous_exp.comp
        (((ha.continuous.comp (continuous_const.sub continuous_fst)).mul (continuous_snd.pow 2)).div_const _)
    have hφ' : ContinuousOn (fun r : ℝ × ℝ => adj.φ (s - r.1) r.2)
        {r : ℝ × ℝ | r.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ r.2 ∧ r.2 ≤ ζ (s - r.1)} :=
      ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun r : ℝ × ℝ => (s - r.1, r.2))
        adj.hφ_cont ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
        fun r hr => ⟨⟨by linarith [hr.1.2], by linarith [hr.1.1]⟩, hr.2.1, hr.2.2⟩
    exact hW.continuousOn.mul hφ'
  have harev : Continuous fun r => a (s - r) := ha.continuous.comp (continuous_const.sub continuous_id)
  have hbc : Continuous b :=
    ((continuous_const.mul harev).div_const k).sub (hA.comp (continuous_const.sub continuous_id))
  have hσ_pos : ∀ τ, 0 < σ τ := fun _ => Real.exp_pos _
  have hσ_deriv : ∀ τ, HasDerivAt σ (-b τ * σ τ) τ := fun τ => by
    have h1 := ((hbc.integral_hasStrictDerivAt 0 τ).hasDerivAt.fun_neg).exp
    refine h1.congr_deriv ?_; simp only [hσdef, fgSigma]; ring
  have hσ_cont : Continuous σ := continuous_iff_continuousAt.mpr fun τ => (hσ_deriv τ).continuousAt
  have hp_deriv : ∀ τ, HasDerivAt p (d * (σ τ) ^ 2) τ := fun τ =>
    ((hσ_cont.pow 2).integral_hasStrictDerivAt 0 τ).hasDerivAt.const_mul d
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun τ => (hp_deriv τ).continuousAt
  have hp0 : p 0 = 0 := by simp [hpdef, fgVar]
  have hp_pos : ∀ {τ}, 0 < τ → 0 < p τ := fun {τ} hτ =>
    mul_pos hd (intervalIntegral.integral_pos hτ (hσ_cont.pow 2).continuousOn
      (fun r _ => sq_nonneg _) ⟨τ / 2, ⟨by linarith, by linarith⟩, sq_pos_of_pos (hσ_pos _)⟩)
  have hE_deriv : ∀ τ, HasDerivAt E (-(d / (2 * k)) * a (s - τ) * E τ) τ := fun τ => by
    have h1 := ((harev.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_mul (-(d / (2 * k)))).exp
    refine h1.congr_deriv ?_; simp only [hEdef, fgDecay]; ring
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun τ => (hE_deriv τ).continuousAt
  have hF_nn : ∀ τ x, 0 ≤ F τ x := fun τ x => by
    simp only [hFdef, fgSupersol]; split_ifs with h
    · exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun y =>
        mul_nonneg (heatKernel_nonneg _ _) (hq₀_nn y))
    · exact hq₀_nn x
  have hF_cont : ContinuousOn (Function.uncurry F)
      {r : ℝ × ℝ | r.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ r.2 ∧ r.2 ≤ ζ (s - r.1)} := by
    intro r hr
    rcases hr.1.1.eq_or_lt with h0 | hpos
    · have hr0 : r.1 = 0 := h0.symm
      rw [ContinuousWithinAt, Function.uncurry, show F r.1 r.2 = q₀ r.2 by simp [hFdef, fgSupersol, hr0]]
      have h1 : Tendsto (fun z : ℝ × ℝ => E z.1 * heatSG (p z.1) q₀ (σ z.1 * z.2))
          (𝓝[Ioi 0 ×ˢ univ] (0, r.2)) (𝓝 (q₀ r.2)) := by
        have hE1 : Tendsto (fun z : ℝ × ℝ => E z.1) (𝓝[Ioi 0 ×ˢ univ] (0, r.2)) (𝓝 1) := by
          have hc : ContinuousAt (fun z : ℝ × ℝ => E z.1) (0, r.2) :=
            (hE_cont.comp continuous_fst).continuousAt
          have he0 : E 0 = 1 := by simp [hEdef, fgDecay]
          simpa [he0] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hmap : Tendsto (fun z : ℝ × ℝ => (p z.1, σ z.1 * z.2))
            (𝓝[Ioi 0 ×ˢ univ] (0, r.2)) (𝓝[Ioi 0 ×ˢ univ] (0, r.2)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : ContinuousAt (fun z : ℝ × ℝ => (p z.1, σ z.1 * z.2)) (0, r.2) :=
              ((hp_cont.comp continuous_fst).prodMk
                ((hσ_cont.comp continuous_fst).mul continuous_snd)).continuousAt
            have hσ0 : σ 0 = 1 := by simp [hσdef, fgSigma]
            simpa [hp0, hσ0, one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact ⟨hp_pos hz.1, mem_univ _⟩
        have hSG := (tendsto_heatSG_zero hq₀_cont.aestronglyMeasurable hq₀_bdd
          hq₀_cont.continuousAt).comp hmap
        simpa [one_mul] using hE1.mul hSG
      rw [Metric.tendsto_nhds] at h1 ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.mem_nhdsWithin_iff.mp (h1 ε hε)
      obtain ⟨δ₂, hδ₂, h2'⟩ := Metric.continuousAt_iff.mp hq₀_cont.continuousAt ε hε
      change {z : ℝ × ℝ | dist (F z.1 z.2) (q₀ r.2) < ε} ∈
        𝓝[{p : ℝ × ℝ | p.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ p.2 ∧ p.2 ≤ ζ (s - p.1)}] r
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => ?_⟩
      have hz1 : z ∈ Metric.ball (0, r.2) δ₁ := by
        rw [Metric.mem_ball, ← hr0]; exact lt_of_lt_of_le (Metric.mem_ball.mp hz.1) (min_le_left _ _)
      have hz2 : dist z.2 r.2 < δ₂ := by
        have hle : dist z.2 r.2 ≤ dist z r := le_max_right _ _
        exact lt_of_le_of_lt hle (lt_of_lt_of_le (Metric.mem_ball.mp hz.1) (min_le_right _ _))
      change dist (F z.1 z.2) (q₀ r.2) < ε
      simp only [hFdef, fgSupersol]
      split_ifs with hzt
      · exact h1' ⟨hz1, hzt, mem_univ _⟩
      · exact h2' hz2
    · have hSGc : ContinuousAt (fun z : ℝ × ℝ => heatSG (p z.1) q₀ (σ z.1 * z.2)) r :=
        continuousAt_heatConv_param (T := fun z : ℝ × ℝ => p z.1)
          (xx := fun z : ℝ × ℝ => σ z.1 * z.2) (g := fun _ y => q₀ y) (M := Mq)
          (hp_cont.comp continuous_fst).continuousAt
          ((hσ_cont.comp continuous_fst).mul continuous_snd).continuousAt
          (hp_pos hpos) (Eventually.of_forall fun _ => hq₀_cont.aestronglyMeasurable)
          (Eventually.of_forall fun _ => hq₀_bdd) (fun _ => continuousAt_const)
      have hc : ContinuousAt (fun z : ℝ × ℝ => E z.1 * heatSG (p z.1) q₀ (σ z.1 * z.2)) r :=
        (hE_cont.comp continuous_fst).continuousAt.mul hSGc
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [(continuous_fst.continuousAt.eventually (lt_mem_nhds hpos))] with z hz
      have hz' : 0 < z.1 := hz
      simp only [Function.uncurry, hFdef, fgSupersol, hz', ↓reduceIte]; rfl
  have hF_pde : ∀ τ ∈ Ioc 0 (s - s₀), ∀ x,
      HasDerivAt (fun r => F r x)
        (-(d / (2 * k)) * a (s - τ) * F τ x +
          d * (E τ * (σ τ) ^ 2 * ∫ y, heatKernelXX (p τ) (σ τ * x - y) * q₀ y) -
          b τ * x * (E τ * σ τ * heatSGx (p τ) q₀ (σ τ * x))) τ ∧
      HasDerivAt (F τ) (E τ * σ τ * heatSGx (p τ) q₀ (σ τ * x)) x ∧
      HasDerivAt (deriv (F τ)) (E τ * (σ τ) ^ 2 * ∫ y, heatKernelXX (p τ) (σ τ * x - y) * q₀ y) x := by
    intro τ hτ x
    have hτpos : 0 < τ := hτ.1
    have hpτ : 0 < p τ := hp_pos hτpos
    have hFx_all : ∀ z, HasDerivAt (F τ) (E τ * σ τ * heatSGx (p τ) q₀ (σ τ * z)) z := by
      intro z
      have h1 := ((hasDerivAt_heatSG_x hpτ hq₀_cont.aestronglyMeasurable hq₀_bdd (σ τ * z)).comp z
        ((hasDerivAt_id' z).const_mul (σ τ))).const_mul (E τ)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun w => by
        simp only [hFdef, fgSupersol, hτpos, ↓reduceIte, Function.comp_apply]; rfl)).congr_deriv ?_
      ring
    have hF_dx_eq : deriv (F τ) = fun z => E τ * σ τ * heatSGx (p τ) q₀ (σ τ * z) :=
      funext fun z => (hFx_all z).deriv
    have hFxx : HasDerivAt (deriv (F τ))
        (E τ * (σ τ) ^ 2 * ∫ y, heatKernelXX (p τ) (σ τ * x - y) * q₀ y) x := by
      rw [hF_dx_eq]
      have h1 := ((hasDerivAt_heatSGx_x hpτ hq₀_cont.aestronglyMeasurable hq₀_bdd (σ τ * x)).comp x
        ((hasDerivAt_id' x).const_mul (σ τ))).const_mul (E τ * σ τ)
      refine h1.congr_deriv ?_; ring
    have hSG_t : HasDerivAt (fun r => heatSG (p r) q₀ (σ r * x))
        ((∫ y, heatKernelXX (p τ) (σ τ * x - y) * q₀ y) * (d * (σ τ) ^ 2) +
          heatSGx (p τ) q₀ (σ τ * x) * (-b τ * σ τ * x)) τ := by
      refine hasDerivAt_comp_two (u := fun P X => heatSG P q₀ X)
        (ut := fun P X => ∫ y, heatKernelXX P (X - y) * q₀ y)
        (ux := fun P X => heatSGx P q₀ X)
        (hp_deriv τ) ((hσ_deriv τ).mul_const x)
        (hasDerivAt_heatSG_time hpτ hq₀_cont.aestronglyMeasurable hq₀_bdd (σ τ * x))
        (Filter.eventually_of_mem (Ioi_mem_nhds hpτ) fun P hP X =>
          hasDerivAt_heatSG_x hP hq₀_cont.aestronglyMeasurable hq₀_bdd X)
        (continuousAt_heatConvX_param (T := Prod.fst) (xx := Prod.snd) (g := fun _ y => q₀ y)
          (M := Mq) continuous_fst.continuousAt continuous_snd.continuousAt hpτ
          (Eventually.of_forall fun _ => hq₀_cont.aestronglyMeasurable)
          (Eventually.of_forall fun _ => hq₀_bdd) (fun _ => continuousAt_const))
    have hFt : HasDerivAt (fun r => F r x)
        (-(d / (2 * k)) * a (s - τ) * F τ x +
          d * (E τ * (σ τ) ^ 2 * ∫ y, heatKernelXX (p τ) (σ τ * x - y) * q₀ y) -
          b τ * x * (E τ * σ τ * heatSGx (p τ) q₀ (σ τ * x))) τ := by
      have hev : (fun r => F r x) =ᶠ[𝓝 τ] fun r => E r * heatSG (p r) q₀ (σ r * x) := by
        filter_upwards [Ioi_mem_nhds hτpos] with r hr
        have hr' : 0 < r := hr
        simp only [hFdef, fgSupersol, hr', ↓reduceIte]; rfl
      refine (((hE_deriv τ).mul hSG_t).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [hFdef, fgSupersol, hτpos, ↓reduceIte]; ring
    exact ⟨hFt, hFx_all x, hFxx⟩
  obtain ⟨Bb, hBb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s - s₀)).exists_bound_of_continuousOn hbc.continuousOn
  have hBb_nn : 0 ≤ max Bb 0 := le_max_right _ _
  have hcmp := semilinear_comparison_interval (t₀ := 0) (t₁ := s - s₀) (L := 0) (D := d)
    (B := 2 * max Bb 0) (ℓ := fun _ => (0 : ℝ)) (r := fun τ => ζ (s - τ))
    continuous_const (hζ.comp (continuous_const.sub continuous_id)) (w₁ := q) (w₂ := F)
    (d := fun _ _ => d) (b := fun τ x => b τ * x)
    (f := fun τ _ u => -(d / (2 * k)) * a (s - τ) * u)
    hq_cont hF_cont
    (fun τ hτ x hx0 hxζ => (weightedAdj_pde adj hd hdk ha hapos hζhi hslow hτ hx0 hxζ).1)
    (fun τ hτ x _ _ => (hF_pde τ hτ x).1.differentiableAt)
    (fun τ hτ x hx0 hxζ => (weightedAdj_pde adj hd hdk ha hapos hζhi hslow hτ hx0 hxζ).2.1)
    (fun τ hτ x _ _ => (hF_pde τ hτ x).2.1.differentiableAt)
    (fun τ hτ x hx0 hxζ => (weightedAdj_pde adj hd hdk ha hapos hζhi hslow hτ hx0 hxζ).2.2.1)
    (fun τ hτ x _ _ => (hF_pde τ hτ x).2.2.differentiableAt)
    (fun _ _ _ _ _ => ⟨hd.le, le_rfl⟩)
    (fun τ hτ x hx0 hxζ => by
      have h1 : |b τ| ≤ max Bb 0 := le_trans (by simpa [Real.norm_eq_abs] using hBb τ (Ioc_subset_Icc_self hτ))
        (le_max_left _ _)
      have hx2 : x ≤ 2 := hxζ.le.trans (hζhi (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      rw [abs_mul, abs_of_pos hx0]
      calc |b τ| * x ≤ max Bb 0 * 2 := mul_le_mul h1 hx2 hx0.le hBb_nn
        _ = 2 * max Bb 0 := by ring)
    (fun τ hτ x hx0 hxζ => (weightedAdj_pde adj hd hdk ha hapos hζhi hslow hτ hx0 hxζ).2.2.2)
    (fun τ hτ x _ _ => by
      have hP := hF_pde τ hτ x
      rw [hP.1.deriv, hP.2.1.deriv, hP.2.2.deriv]; ring_nf; exact le_rfl)
    (fun τ hτ _ _ _ hlt => by
      have ha_nn : 0 ≤ a (s - τ) := (hapos (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).le
      have hcoef : 0 ≤ d / (2 * k) * a (s - τ) := by positivity
      nlinarith)
    (fun x hx0 hxζ => by
      simp only [hFdef, fgSupersol, lt_irrefl, ↓reduceIte]
      rw [hq₀_eq x ⟨hx0, by simpa only [sub_zero] using hxζ⟩])
    (fun τ hτ _ => by
      have htI : s - τ ∈ Icc s₀ s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simp only [hqdef, weightedAdj, (adj.hφ_bdry (s - τ) htI).1, mul_zero]; exact hF_nn τ 0)
    (fun τ hτ _ => by
      have htI : s - τ ∈ Icc s₀ s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simp only [hqdef, weightedAdj, (adj.hφ_bdry (s - τ) htI).2, mul_zero]; exact hF_nn τ _)
  exact ⟨hF_cont, fun τ hτ x hx => hcmp τ hτ x hx.1 hx.2⟩

set_option maxHeartbeats 600000 in
/-- **Unified `L¹` decay of the weighted adjoint** for ALL `0 < d ≤ k` (no split at `d/k = 3/4`!):
`∫_0^{ζ(s-τ)} q(τ, x) dx ≤ max (exp 4) (exp 4 / √(π * d)) * √(a s) * exp(-(d / (2k)) ∫_{s-τ}^s a) * ∫_0^{ζ s} q(0, x) dx`. -/
theorem adjoint_L1_decay {d k s₀ s : ℝ} {a ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k)
    (ha : ContDiff ℝ 1 a) (hζ : Continuous ζ) (hA : Continuous A)
    (ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t)
    (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 2)
    (hAa : ∀ t ∈ Icc s₀ s, |A t - a t| ≤ a t)
    (hζlo : ∀ t ∈ Icc s₀ s, 0 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hslow : ∀ t ∈ Icc s₀ s,
      (|A t - a t| + |ε t| + |deriv a t|) * (4 * a t / k + 2 / k + 1) ≤ d * a t / (2 * k)) :
    ∀ τ ∈ Icc 0 (s - s₀),
      (∫ x in (0 : ℝ)..ζ (s - τ), weightedAdj a k s adj.φ τ x) ≤
        max (Real.exp 4) (Real.exp 4 / √(π * d)) * √(a s) *
          Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) *
          (∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hs_lt : s₀ < s := adj.hs_lt
  have hapos : ∀ t ∈ Icc s₀ s, 0 < a t := fun t ht => by linarith [ha1 t ht]
  have has1 : 1 ≤ a s := ha1 s ⟨hs_lt.le, le_rfl⟩
  have haspos : 0 < a s := by linarith
  have hζs_nn : 0 ≤ ζ s := hζlo s ⟨hs_lt.le, le_rfl⟩
  set q := weightedAdj a k s adj.φ with hqdef
  have hq_cont : ContinuousOn (Function.uncurry q)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ p.2 ∧ p.2 ≤ ζ (s - p.1)} := by
    have hW : Continuous fun p : ℝ × ℝ => Real.exp (a (s - p.1) * p.2 ^ 2 / (2 * k)) :=
      Real.continuous_exp.comp
        (((ha.continuous.comp (continuous_const.sub continuous_fst)).mul (continuous_snd.pow 2)).div_const _)
    have hφ' : ContinuousOn (fun p : ℝ × ℝ => adj.φ (s - p.1) p.2)
        {p : ℝ × ℝ | p.1 ∈ Icc 0 (s - s₀) ∧ 0 ≤ p.2 ∧ p.2 ≤ ζ (s - p.1)} :=
      ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun p : ℝ × ℝ => (s - p.1, p.2))
        adj.hφ_cont ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2.1, hp.2.2⟩
    exact hW.continuousOn.mul hφ'
  -- Step 1: Globally continuous compactly supported initial profile `q₀`
  set q₀ : ℝ → ℝ := fun x => if x ∈ Icc 0 (ζ s) then q 0 x else 0 with hq₀def
  have hq0_cont : ContinuousOn (q 0) (Icc 0 (ζ s)) :=
    ContinuousOn.comp (g := Function.uncurry q) (f := fun x : ℝ => (0, x))
      hq_cont (continuousOn_const.prodMk continuousOn_id) fun x hx =>
      ⟨⟨le_rfl, sub_nonneg.mpr hs_lt.le⟩, hx.1, by simpa only [sub_zero] using hx.2⟩
  have hq0_bdry : q 0 0 = 0 ∧ q 0 (ζ s) = 0 := by
    have hb := adj.hφ_bdry s ⟨hs_lt.le, le_rfl⟩
    simp [hqdef, weightedAdj, hb.1, hb.2]
  have hq₀_cont : Continuous q₀ := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hxlt | rfl | hxpos
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hxlt) fun y hy => by
          have hnot : y ∉ Icc 0 (ζ s) := fun h => not_lt.mpr h.1 hy
          simp only [hq₀def, hnot, ↓reduceIte])
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp
        (hq0_cont 0 ⟨le_rfl, hζs_nn⟩) ε hε
      refine ⟨δ, hδ, fun y hy => ?_⟩
      simp only [hq₀def, hq0_bdry.1, left_mem_Icc.mpr hζs_nn, ↓reduceIte]
      split_ifs with hmem
      · simpa [hq0_bdry.1] using hδc hmem hy
      · simpa [Real.dist_eq] using hε
    · rcases lt_trichotomy x (ζ s) with hltζ | rfl | hgtζ
      · exact (hq0_cont.continuousAt (Icc_mem_nhds hxpos hltζ)).congr
          (Filter.eventually_of_mem (Ioo_mem_nhds hxpos hltζ) fun y hy => by
            simp only [hq₀def, Ioo_subset_Icc_self hy, ↓reduceIte])
      · rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp
          (hq0_cont (ζ s) ⟨hζs_nn, le_rfl⟩) ε hε
        refine ⟨δ, hδ, fun y hy => ?_⟩
        simp only [hq₀def, hq0_bdry.2, right_mem_Icc.mpr hζs_nn, ↓reduceIte]
        split_ifs with hmem
        · simpa [hq0_bdry.2] using hδc hmem hy
        · simpa [Real.dist_eq] using hε
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds hgtζ) fun y hy => by
            have hnot : y ∉ Icc 0 (ζ s) := fun h => not_lt.mpr h.2 hy
            simp only [hq₀def, hnot, ↓reduceIte])
  have hq₀_nn : ∀ y, 0 ≤ q₀ y := fun y => by
    simp only [hq₀def]; split_ifs with h
    · unfold q weightedAdj; simp only [sub_zero]
      exact mul_nonneg (Real.exp_pos _).le (adj.hφ_nonneg s ⟨hs_lt.le, le_rfl⟩ y h)
    · exact le_rfl
  obtain ⟨Mq, hMq⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ζ s)).exists_bound_of_continuousOn hq0_cont
  have hMq0 : 0 ≤ max Mq 0 := le_max_right _ _
  have hq₀_bdd : ∀ y, |q₀ y| ≤ max Mq 0 := fun y => by
    simp only [hq₀def]; split_ifs with h
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMq y h) (le_max_left _ _)
    · simp [hMq0]
  have hq₀_supp : HasCompactSupport q₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := ζ s))
      fun y hy => by
        by_contra hnot
        exact hy (by simp only [hq₀def, hnot, ↓reduceIte])
  have hq₀_int : Integrable q₀ volume := hq₀_cont.integrable_of_hasCompactSupport hq₀_supp
  set I₀ : ℝ := ∫ x in (0 : ℝ)..ζ s, q 0 x with hI₀def
  have hI₀_eq : (∫ y, q₀ y) = I₀ := by
    have h1 : (∫ y, q₀ y) = ∫ y in Icc 0 (ζ s), q 0 y := by
      rw [← integral_indicator measurableSet_Icc]
      exact congrArg (MeasureTheory.integral volume) (funext fun y => by
        simp [hq₀def, Set.indicator])
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hζs_nn, hI₀def]
  have hI₀_nn : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg hζs_nn fun x hx => by
      unfold q weightedAdj; simp only [sub_zero]
      exact mul_nonneg (Real.exp_pos _).le (adj.hφ_nonneg s ⟨hs_lt.le, le_rfl⟩ x hx)
  -- Step 2: Free-Gaussian supersolution domination via `free_gauss_supersol_le`
  set b := fgDrift d k s a A with hbdef
  set σ := fgSigma d k s a A with hσdef
  set p := fgVar d k s a A with hpdef
  set E := fgDecay d k s a with hEdef
  set F := fgSupersol d k s a A q₀ with hFdef
  have hbc : Continuous b :=
    ((continuous_const.mul (ha.continuous.comp (continuous_const.sub continuous_id))).div_const k).sub
      (hA.comp (continuous_const.sub continuous_id))
  have hσ_pos : ∀ τ, 0 < σ τ := fun _ => Real.exp_pos _
  have hσ_cont : Continuous σ :=
    Real.continuous_exp.comp
      (continuous_iff_continuousAt.mpr fun τ => (hbc.integral_hasStrictDerivAt 0 τ).hasDerivAt.continuousAt).neg
  have hp_pos : ∀ {τ}, 0 < τ → 0 < p τ := fun {τ} hτ =>
    mul_pos hd (intervalIntegral.integral_pos hτ (hσ_cont.pow 2).continuousOn
      (fun r _ => sq_nonneg _) ⟨τ / 2, ⟨by linarith, by linarith⟩, sq_pos_of_pos (hσ_pos _)⟩)
  obtain ⟨hF_cont, hq_le_F⟩ := free_gauss_supersol_le adj hd hdk ha hζ hA hapos hζlo hζhi hslow
    hq₀_cont hq₀_nn hq₀_bdd (fun x hx => by simp only [hq₀def, hx, ↓reduceIte]; rfl)
  -- Step 5: Bound `σ(r)` on `[0, min (s - s₀) (1 / a s)]`
  have hInt_eq : ∀ τ, (∫ r in (0 : ℝ)..τ, a (s - r)) = ∫ r in (s - τ)..s, a r := fun τ => by
    have := intervalIntegral.integral_comp_sub_left a s (a := (0 : ℝ)) (b := τ)
    rwa [sub_zero] at this
  have hσ_short : ∀ r ∈ Icc 0 (s - s₀), r ≤ 1 / a s →
      Real.exp (-4) ≤ σ r ∧ σ r ≤ Real.exp 4 := by
    intro r hr hrl
    have hb_le : ∀ u ∈ Icc 0 r, |b u| ≤ 4 * a s := by
      intro u hu
      have hsI : s - u ∈ Icc s₀ s := ⟨by linarith [hr.2, hu.2], by linarith [hu.1]⟩
      have hdiff := slow_a_diff_le (a := a) (t := s - u) (s := s) (by linarith [hu.1])
        (fun t ht => ha.differentiable one_ne_zero t)
        (fun t ht => ha' t ⟨le_trans hsI.1 ht.1, ht.2⟩)
      have hu1 : u ≤ 1 := hrl.trans' hu.2 |>.trans (div_le_one haspos |>.mpr has1)
      have ha_u : a (s - u) ≤ 2 * a s := by
        have := (abs_le.mp hdiff).1
        linarith
      have hb_u : |b u| ≤ 2 * a (s - u) := by
        have ha_u_pos : 0 < a (s - u) := hapos (s - u) hsI
        have h2d : 0 ≤ 2 * d * a (s - u) / k := by positivity
        have h2d_le : 2 * d * a (s - u) / k ≤ 2 * a (s - u) := by
          rw [div_le_iff₀ hk]; nlinarith
        have hA_lo : 0 ≤ A (s - u) := by linarith [(abs_le.mp (hAa (s - u) hsI)).1]
        have hA_hi : A (s - u) ≤ 2 * a (s - u) := by linarith [(abs_le.mp (hAa (s - u) hsI)).2]
        rw [hbdef, fgDrift, abs_le]; constructor <;> linarith
      linarith
    have hint_bd : |∫ u in (0 : ℝ)..r, b u| ≤ 4 := by
      rw [← Real.norm_eq_abs]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
        (f := b) (C := 4 * a s) fun u hu => by
          rw [uIoc_of_le hr.1] at hu
          rw [Real.norm_eq_abs]; exact hb_le u ⟨hu.1.le, hu.2⟩
      rw [sub_zero, abs_of_nonneg hr.1] at h1
      calc ‖∫ u in (0 : ℝ)..r, b u‖ ≤ 4 * a s * r := h1
        _ ≤ 4 * a s * (1 / a s) := mul_le_mul_of_nonneg_left hrl (by positivity)
        _ = 4 := by field_simp
    have hab := abs_le.mp hint_bd
    exact ⟨Real.exp_le_exp.mpr (by linarith [hab.2]), Real.exp_le_exp.mpr (by linarith [hab.1])⟩
  -- Step 6: Conclude for every `τ ∈ [0, s - s₀]` by splitting `τ ≤ 1 / a s` vs `τ > 1 / a s`
  intro τ hτ
  have htI : s - τ ∈ Icc s₀ s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hζτ_nn : 0 ≤ ζ (s - τ) := hζlo (s - τ) htI
  have hζτ_hi : ζ (s - τ) ≤ 2 := hζhi (s - τ) htI
  have hsq_ge1 : 1 ≤ √(a s) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt has1
  have hEeq : E τ = Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) := by
    rw [hEdef, fgDecay, hInt_eq]
  rw [← hEeq]
  rcases hτ.1.eq_or_lt with h0 | hτpos
  · subst h0
    have hE0 : E 0 = 1 := by simp [hEdef, fgDecay]
    rw [sub_zero, hE0, mul_one, ← hI₀def]
    have h1 : 1 ≤ max (Real.exp 4) (Real.exp 4 / √(π * d)) * √(a s) := by
      have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      have hmax : 1 ≤ max (Real.exp 4) (Real.exp 4 / √(π * d)) := le_trans he4 (le_max_left _ _)
      nlinarith
    exact le_mul_of_one_le_left hI₀_nn h1
  · have hqτ_int : IntervalIntegrable (q τ) volume 0 (ζ (s - τ)) :=
      (ContinuousOn.comp (g := Function.uncurry q) (f := fun x : ℝ => (τ, x)) hq_cont
        (continuousOn_const.prodMk continuousOn_id : ContinuousOn (fun x : ℝ => (τ, x)) (Icc 0 (ζ (s - τ))))
        fun x hx => ⟨hτ, hx.1, hx.2⟩).intervalIntegrable_of_Icc hζτ_nn
    have hFτ_int : IntervalIntegrable (F τ) volume 0 (ζ (s - τ)) :=
      (ContinuousOn.comp (g := Function.uncurry F) (f := fun x : ℝ => (τ, x)) hF_cont
        (continuousOn_const.prodMk continuousOn_id : ContinuousOn (fun x : ℝ => (τ, x)) (Icc 0 (ζ (s - τ))))
        fun x hx => ⟨hτ, hx.1, hx.2⟩).intervalIntegrable_of_Icc hζτ_nn
    have hmono : (∫ x in (0 : ℝ)..ζ (s - τ), q τ x) ≤ ∫ x in (0 : ℝ)..ζ (s - τ), F τ x :=
      intervalIntegral.integral_mono_on hζτ_nn hqτ_int hFτ_int fun x hx => hq_le_F τ hτ x hx
    refine hmono.trans ?_
    by_cases hshort : τ ≤ 1 / a s
    · -- Case 1: `0 < τ ≤ 1 / a s` — use `L¹` conservation of `heatSG` and `σ(τ)⁻¹ ≤ exp 4`
      have hσ_lo := (hσ_short τ hτ hshort).1
      have hSG_nn : ∀ z, 0 ≤ heatSG (p τ) q₀ z := fun z =>
        integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _) (hq₀_nn y)
      have hSG_int : Integrable (heatSG (p τ) q₀) volume :=
        (integrable_heatKernel_mul (hp_pos hτpos) hq₀_int).integral_prod_left
      have hcomp_int : Integrable (fun x => heatSG (p τ) q₀ (σ τ * x)) volume :=
        hSG_int.comp_mul_left' (hσ_pos τ).ne'
      have hset_le : (∫ x in (0 : ℝ)..ζ (s - τ), F τ x) ≤ E τ * ((σ τ)⁻¹ * I₀) := by
        have heq1 : (∫ x in (0 : ℝ)..ζ (s - τ), F τ x) =
            E τ * ∫ x in Ioc 0 (ζ (s - τ)), heatSG (p τ) q₀ (σ τ * x) := by
          rw [intervalIntegral.integral_of_le hζτ_nn, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by
            simp only [hFdef, fgSupersol, hτpos, ↓reduceIte]; rfl
        rw [heq1]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h2 := setIntegral_le_integral (s := Ioc 0 (ζ (s - τ))) hcomp_int
          (Eventually.of_forall fun x => hSG_nn (σ τ * x))
        have h3 : (∫ x, heatSG (p τ) q₀ (σ τ * x)) = (σ τ)⁻¹ * I₀ := by
          rw [Measure.integral_comp_mul_left (heatSG (p τ) q₀) (σ τ),
            abs_of_pos (inv_pos.mpr (hσ_pos τ)), smul_eq_mul, integral_heatSG_eq (hp_pos hτpos) hq₀_int, hI₀_eq]
        exact h2.trans_eq h3
      have hinv : (σ τ)⁻¹ ≤ Real.exp 4 := by
        rw [inv_le_comm₀ (hσ_pos τ) (Real.exp_pos _), ← Real.exp_neg]
        exact hσ_lo
      refine hset_le.trans ?_
      calc E τ * ((σ τ)⁻¹ * I₀) ≤ E τ * (Real.exp 4 * I₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hI₀_nn) (Real.exp_pos _).le
        _ = Real.exp 4 * E τ * I₀ := by ring
        _ ≤ Real.exp 4 * √(a s) * E τ * I₀ := by
            have h4 : Real.exp 4 ≤ Real.exp 4 * √(a s) := le_mul_of_one_le_right (Real.exp_pos _).le hsq_ge1
            have hE_nn : 0 ≤ E τ := (Real.exp_pos _).le
            have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hE_nn) hI₀_nn
            linarith only [h5]
        _ ≤ max (Real.exp 4) (Real.exp 4 / √(π * d)) * √(a s) * E τ * I₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le) hI₀_nn
    · -- Case 2: `1 / a s < τ` — lower-bound variance `p(τ) ≥ d e^{-8} / a(s)` and use `L¹ → L^∞` kernel bound
      push Not at hshort
      have hσ2 : Continuous fun r => (σ r) ^ 2 := hσ_cont.pow 2
      have hp_lo : d * Real.exp (-8) / a s ≤ p τ := by
        have h1 : (∫ r in (0 : ℝ)..(1 / a s), (σ r) ^ 2) ≤ ∫ r in (0 : ℝ)..τ, (σ r) ^ 2 := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hσ2.intervalIntegrable (μ := volume) 0 (1 / a s))
            (hσ2.intervalIntegrable (μ := volume) (1 / a s) τ)]
          have hnn : 0 ≤ ∫ r in (1 / a s)..τ, (σ r) ^ 2 :=
            intervalIntegral.integral_nonneg hshort.le fun r _ => sq_nonneg _
          linarith
        have h2 : Real.exp (-8) * (1 / a s) ≤ ∫ r in (0 : ℝ)..(1 / a s), (σ r) ^ 2 := by
          have hmono2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 1 / a s)
            (intervalIntegrable_const (μ := volume) (c := Real.exp (-8)))
            (hσ2.intervalIntegrable 0 (1 / a s)) fun r hr => by
              have hr_lo := (hσ_short r ⟨hr.1, hr.2.trans hshort.le |>.trans hτ.2⟩ hr.2).1
              have hsq : Real.exp (-4) ^ 2 ≤ (σ r) ^ 2 := by nlinarith [Real.exp_pos (-4)]
              have he8 : Real.exp (-8) = Real.exp (-4) ^ 2 := by
                rw [sq, ← Real.exp_add]; norm_num
              linarith
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono2
          linarith only [hmono2]
        have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hd.le
        simpa [hpdef, fgVar, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h3
      have hpt_F : ∀ x, F τ x ≤ E τ * (Real.exp 4 / (2 * √(π * d)) * √(a s) * I₀) := by
        intro x
        simp only [hFdef, fgSupersol, hτpos, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hpτ : 0 < p τ := hp_pos hτpos
        have hK_le : ∀ z, heatKernel (p τ) z ≤ (√(4 * π * p τ))⁻¹ := fun z => by
          unfold heatKernel
          have hexp : Real.exp (-z ^ 2 / (4 * p τ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by positivity))
          exact mul_le_of_le_one_right (by positivity) hexp
        have hSG_le : heatSG (p τ) q₀ (σ τ * x) ≤ (√(4 * π * p τ))⁻¹ * I₀ := by
          rw [← hI₀_eq, ← integral_const_mul]
          refine integral_mono ?_ (hq₀_int.const_mul _) fun y =>
            mul_le_mul_of_nonneg_right (hK_le _) (hq₀_nn y)
          exact (hq₀_int.const_mul _).mono'
            ((heatKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              hq₀_cont.aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), abs_of_nonneg (hq₀_nn y)]
              exact mul_le_mul_of_nonneg_right (hK_le _) (hq₀_nn y))
        have hsqrt_lo : 2 * Real.exp (-4) * √(π * d) / √(a s) ≤ √(4 * π * p τ) := by
          have hsq_eq : (2 * Real.exp (-4) * √(π * d) / √(a s)) ^ 2 =
              4 * π * (d * Real.exp (-8) / a s) := by
            have he8 : Real.exp (-4) ^ 2 = Real.exp (-8) := by rw [sq, ← Real.exp_add]; norm_num
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos Real.pi_pos hd).le,
              Real.sq_sqrt haspos.le, he8]
            ring
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.exp (-4) * √(π * d) / √(a s)), hsq_eq]
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp_lo (by positivity))
        have hinv_le : (√(4 * π * p τ))⁻¹ ≤ Real.exp 4 / (2 * √(π * d)) * √(a s) := by
          have h1 := inv_anti₀ (by positivity : 0 < 2 * Real.exp (-4) * √(π * d) / √(a s)) hsqrt_lo
          have heq : (2 * Real.exp (-4) * √(π * d) / √(a s))⁻¹ =
              Real.exp 4 / (2 * √(π * d)) * √(a s) := by
            rw [Real.exp_neg]; field_simp
          linarith only [h1, heq]
        exact hSG_le.trans (by
          have := mul_le_mul_of_nonneg_right hinv_le hI₀_nn
          linarith only [this])
      have hint_le := intervalIntegral.integral_mono_on hζτ_nn hFτ_int intervalIntegrable_const
        fun x _ => hpt_F x
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      refine hint_le.trans ?_
      have hE_nn : 0 ≤ E τ := (Real.exp_pos _).le
      calc ζ (s - τ) * (E τ * (Real.exp 4 / (2 * √(π * d)) * √(a s) * I₀))
          ≤ 2 * (E τ * (Real.exp 4 / (2 * √(π * d)) * √(a s) * I₀)) :=
            mul_le_mul_of_nonneg_right hζτ_hi (mul_nonneg hE_nn (by positivity))
        _ = (Real.exp 4 / √(π * d)) * √(a s) * E τ * I₀ := by ring
        _ ≤ max (Real.exp 4) (Real.exp 4 / √(π * d)) * √(a s) * E τ * I₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le) hI₀_nn

/-! ### 3. Short-time gradient smoothing in physical variables and forcing convolutions -/

/-- Helper verifying the three smallness conditions of `short_time_u_grad_sup`/`L1` on `[τ₀, τ₁]`. -/
private lemma short_time_params_ok {d k s₀ s τ₀ τ₁ : ℝ} {a ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k) (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ)
    (ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t)
    (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hζ' : ∀ t ∈ Icc s₀ s, |deriv ζ t| ≤ 1 / 4)
    (hAa : ∀ t ∈ Icc s₀ s, |A t - a t| ≤ 1 / 2)
    (hεb : ∀ t ∈ Icc s₀ s, |ε t| ≤ 1 / 2)
    (hτ₀ : 0 ≤ τ₀) (hτ01 : τ₀ < τ₁) (hτ₁ : τ₁ ≤ s - s₀)
    (hΔ : τ₁ - τ₀ ≤ shortScale d k / (a (s - τ₀)) ^ 2) :
    let B := a (s - τ₀) * (ζ (s - τ₀)) ^ 2 / (2 * k)
    let Bβ := 16 * a (s - τ₀) / d
    0 ≤ B ∧
    8 * B ^ 2 * (adj.Θ τ₁ - adj.Θ τ₀) ≤ 1 ∧
    0 ≤ Bβ ∧
    (∀ θ ∈ Icc (adj.Θ τ₀) (adj.Θ τ₁), |adj.β θ| ≤ Bβ) ∧
    Bβ * √(adj.Θ τ₁ - adj.Θ τ₀) ≤ 1 / 100 ∧
    (∀ τ ∈ Icc τ₀ τ₁,
      d / 4 * (τ - τ₀) ≤ adj.Θ τ - adj.Θ τ₀ ∧
      adj.Θ τ - adj.Θ τ₀ ≤ 16 * d * (τ - τ₀) ∧
      Real.exp (∫ r in (s - τ)..(s - τ₀), ε r) ≤ Real.exp 1 ∧
      ∀ y ∈ Icc (0 : ℝ) 1,
        Real.exp (a (s - τ) * (ζ (s - τ) * y) ^ 2 / (2 * k)) ≤ Real.exp 1 * Real.exp (B * y ^ 2)) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hc6 : 0 < shortScale d k := shortScale_pos hd hk
  have hτ₀I : s - τ₀ ∈ Icc s₀ s := ⟨by linarith, by linarith⟩
  have ha₀1 : 1 ≤ a (s - τ₀) := ha1 _ hτ₀I
  have ha₀pos : 0 < a (s - τ₀) := by linarith
  have hζ₀lo : 1 / 4 ≤ ζ (s - τ₀) := hζlo _ hτ₀I
  have hζ₀hi : ζ (s - τ₀) ≤ 2 := hζhi _ hτ₀I
  have hΔ_le_q : τ₁ - τ₀ ≤ 1 / 4 := by
    have h1 : shortScale d k / (a (s - τ₀)) ^ 2 ≤ shortScale d k :=
      div_le_self hc6.le (by nlinarith)
    exact hΔ.trans (h1.trans (shortScale_le_quarter d k))
  -- Bounds on `Θ(τ) - Θ(τ₀)` for `τ ∈ [τ₀, τ₁]`
  have hΘ_bd : ∀ τ ∈ Icc τ₀ τ₁,
      d / 4 * (τ - τ₀) ≤ adj.Θ τ - adj.Θ τ₀ ∧ adj.Θ τ - adj.Θ τ₀ ≤ 16 * d * (τ - τ₀) := by
    intro τ hτ
    have hΘd : ∀ r ∈ Icc τ₀ τ, HasDerivAt adj.Θ (d / (ζ (s - r)) ^ 2) r := fun r hr =>
      adj.hΘ_deriv r ⟨le_trans hτ₀ hr.1, le_trans hr.2 (le_trans hτ.2 hτ₁)⟩
    have hΘc : ContinuousOn adj.Θ (Icc τ₀ τ) := fun r hr => (hΘd r hr).continuousAt.continuousWithinAt
    have hspeed_c : ContinuousOn (fun r => d / (ζ (s - r)) ^ 2) (Icc τ₀ τ) :=
      continuousOn_const.div
        (((hζ.continuous.comp (continuous_const.sub continuous_id)).pow 2).continuousOn)
        fun r hr => pow_ne_zero 2 (by
          have hrI : s - r ∈ Icc s₀ s := ⟨by linarith [hr.2, hτ.2, hτ₁], by linarith [hτ₀, hr.1]⟩
          linarith [hζlo _ hrI])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hΘc
      (fun r hr => hΘd r (Ioo_subset_Icc_self hr)) (hspeed_c.intervalIntegrable_of_Icc hτ.1)
    rw [← hftc]
    constructor
    · have hm := intervalIntegral.integral_mono_on hτ.1 (intervalIntegrable_const (μ := volume) (c := d / 4))
        (hspeed_c.intervalIntegrable_of_Icc hτ.1) fun r hr => by
          have hrI : s - r ∈ Icc s₀ s := ⟨by linarith [hr.2, hτ.2, hτ₁], by linarith [hτ₀, hr.1]⟩
          have h1 : (ζ (s - r)) ^ 2 ≤ 4 := by nlinarith [hζlo _ hrI, hζhi _ hrI]
          exact div_le_div_of_nonneg_left hd.le (sq_pos_of_pos (by linarith [hζlo _ hrI])) h1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith only [hm]
    · have hm := intervalIntegral.integral_mono_on hτ.1 (hspeed_c.intervalIntegrable_of_Icc hτ.1)
        (intervalIntegrable_const (μ := volume) (c := 16 * d)) fun r hr => by
          have hrI : s - r ∈ Icc s₀ s := ⟨by linarith [hr.2, hτ.2, hτ₁], by linarith [hτ₀, hr.1]⟩
          have h1 : 1 / 16 ≤ (ζ (s - r)) ^ 2 := by nlinarith [hζlo _ hrI]
          rw [div_le_iff₀ (sq_pos_of_pos (by linarith [hζlo _ hrI]))]
          nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith only [hm]
  -- Local comparability of `a(s - r)` on `[τ₀, τ₁]`
  have ha_loc : ∀ r ∈ Icc τ₀ τ₁, a (s - r) ≤ 2 * a (s - τ₀) := by
    intro r hr
    have hd1 := slow_a_diff_le (a := a) (t := s - r) (s := s - τ₀) (by linarith [hr.1])
      (fun t ht => ha.differentiable one_ne_zero t)
      (fun t ht => by
        have htI : t ∈ Icc s₀ s := ⟨by linarith [ht.1, hr.2, hτ₁], by linarith [ht.2, hτ₀]⟩
        linarith [ha' t htI])
    have h1 := (abs_le.mp hd1).1
    linarith [hr.2, hΔ_le_q, ha₀1]
  have hΘ01 := hΘ_bd τ₁ ⟨hτ01.le, le_rfl⟩
  set B := a (s - τ₀) * (ζ (s - τ₀)) ^ 2 / (2 * k) with hBdef
  set Bβ := 16 * a (s - τ₀) / d with hBβdef
  refine ⟨by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · -- `8 * B² * (Θ τ₁ - Θ τ₀) ≤ 1`
    have hB_le : B ≤ 2 * a (s - τ₀) / k := by
      have hζ2 : (ζ (s - τ₀)) ^ 2 ≤ 4 := by nlinarith
      have h1 : a (s - τ₀) * (ζ (s - τ₀)) ^ 2 ≤ 4 * a (s - τ₀) := by nlinarith
      rw [hBdef, div_le_div_iff₀ (by positivity) hk]; nlinarith
    have hB2 : B ^ 2 ≤ 4 * (a (s - τ₀)) ^ 2 / k ^ 2 := by
      have h1 : B ^ 2 ≤ (2 * a (s - τ₀) / k) ^ 2 := by nlinarith [show 0 ≤ B by positivity]
      simpa [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h1
    have hΔθ : adj.Θ τ₁ - adj.Θ τ₀ ≤ 16 * d * (shortScale d k / (a (s - τ₀)) ^ 2) :=
      hΘ01.2.trans (mul_le_mul_of_nonneg_left hΔ (by positivity))
    calc 8 * B ^ 2 * (adj.Θ τ₁ - adj.Θ τ₀)
        ≤ 8 * (4 * (a (s - τ₀)) ^ 2 / k ^ 2) * (16 * d * (shortScale d k / (a (s - τ₀)) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB2 (by positivity)) hΔθ
            (sub_nonneg.mpr (adj.hΘ_strictMono.monotone hτ01.le)) (by positivity)
      _ = 512 * d / k ^ 2 * shortScale d k := by field_simp; ring
      _ ≤ 512 * d / k ^ 2 * (k ^ 2 / (2048 * d)) :=
          mul_le_mul_of_nonneg_left (shortScale_le_k2_div d k) (by positivity)
      _ = 1 / 4 := by field_simp; ring
      _ ≤ 1 := by norm_num
  · -- `|β θ| ≤ Bβ` on `[Θ τ₀, Θ τ₁]`
    intro θ hθ
    set r := adj.τOf θ
    have hr_ge : τ₀ ≤ r := adj.hΘ_strictMono.le_iff_le.mp (by rw [adj.hΘ_inv]; exact hθ.1)
    have hr_le : r ≤ τ₁ := adj.hΘ_strictMono.le_iff_le.mp (by rw [adj.hΘ_inv]; exact hθ.2)
    have hrI : s - r ∈ Icc s₀ s := ⟨by linarith, by linarith⟩
    have hβr := adj.hβ_eq r ⟨le_trans hτ₀ hr_ge, le_trans hr_le hτ₁⟩
    rw [adj.hΘ_inv] at hβr
    rw [hβr, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hd]
    have hζr_lo := hζlo _ hrI
    have hζr_hi := hζhi _ hrI
    have hζr_pos : 0 < ζ (s - r) := by linarith
    have hζr2 : (ζ (s - r)) ^ 2 ≤ 4 := by nlinarith
    have hAr : |A (s - r)| ≤ a (s - r) + 1 / 2 := by
      have htri := abs_sub_abs_le_abs_sub (A (s - r)) (a (s - r))
      have ha_abs : |a (s - r)| = a (s - r) := abs_of_pos (by linarith [ha1 _ hrI])
      rw [ha_abs] at htri
      linarith [hAa _ hrI]
    have hq : |deriv ζ (s - r) / ζ (s - r)| ≤ 1 := by
      rw [abs_div, abs_of_pos hζr_pos, div_le_one hζr_pos]
      linarith [hζ' _ hrI]
    have hinner : |A (s - r) - deriv ζ (s - r) / ζ (s - r)| ≤ 4 * a (s - τ₀) := by
      have htri := abs_sub (A (s - r)) (deriv ζ (s - r) / ζ (s - r))
      have ha_r := ha_loc r ⟨hr_ge, hr_le⟩
      linarith
    calc (ζ (s - r)) ^ 2 / d * |A (s - r) - deriv ζ (s - r) / ζ (s - r)|
        ≤ (4 / d) * (4 * a (s - τ₀)) :=
          mul_le_mul (div_le_div_of_nonneg_right hζr2 hd.le) hinner (abs_nonneg _) (by positivity)
      _ = Bβ := by rw [hBβdef]; ring
  · -- `Bβ * √(Θ τ₁ - Θ τ₀) ≤ 1 / 100`
    have hΔθ : adj.Θ τ₁ - adj.Θ τ₀ ≤ 16 * d * (shortScale d k / (a (s - τ₀)) ^ 2) :=
      hΘ01.2.trans (mul_le_mul_of_nonneg_left hΔ (by positivity))
    have hsq : √(adj.Θ τ₁ - adj.Θ τ₀) ≤ 4 * √(d * shortScale d k) / a (s - τ₀) := by
      have h1 := Real.sqrt_le_sqrt hΔθ
      have heq : √(16 * d * (shortScale d k / (a (s - τ₀)) ^ 2)) =
          4 * √(d * shortScale d k) / a (s - τ₀) := by
        rw [show 16 * d * (shortScale d k / (a (s - τ₀)) ^ 2) =
            (4 * √(d * shortScale d k) / a (s - τ₀)) ^ 2 by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring,
          Real.sqrt_sq (by positivity)]
      linarith only [h1, heq]
    have hsc : √(d * shortScale d k) ≤ d / 10000 := by
      have h1 : d * shortScale d k ≤ (d / 10000) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (shortScale_le_d_div d k) hd.le
        linarith only [this, show d * (d / 100000000) = (d / 10000) ^ 2 by ring]
      simpa [Real.sqrt_sq (by positivity : 0 ≤ d / 10000)] using Real.sqrt_le_sqrt h1
    calc Bβ * √(adj.Θ τ₁ - adj.Θ τ₀)
        ≤ (16 * a (s - τ₀) / d) * (4 * √(d * shortScale d k) / a (s - τ₀)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 64 * √(d * shortScale d k) / d := by field_simp; ring
      _ ≤ 64 * (d / 10000) / d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (by positivity)) hd.le
      _ = 64 / 10000 := by field_simp
      _ ≤ 1 / 100 := by norm_num
  · -- Pointwise `Θ`, `ε`-integral, and weight comparison for `τ ∈ [τ₀, τ₁]`
    intro τ hτ
    refine ⟨(hΘ_bd τ hτ).1, (hΘ_bd τ hτ).2, ?_, ?_⟩
    · apply Real.exp_le_exp.mpr
      have hle : s - τ ≤ s - τ₀ := by linarith [hτ.1]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s - τ) (b := s - τ₀)
        (f := ε) (C := 1 / 2) fun r hr => by
          rw [uIoc_of_le hle] at hr
          rw [Real.norm_eq_abs]
          exact hεb r ⟨by linarith [hr.1, hτ.2, hτ₁], by linarith [hr.2, hτ₀]⟩
      rw [Real.norm_eq_abs, show s - τ₀ - (s - τ) = τ - τ₀ by ring,
        abs_of_nonneg (sub_nonneg.mpr hτ.1)] at hbd
      have h2 := le_abs_self (∫ r in (s - τ)..(s - τ₀), ε r)
      linarith [hτ.2, hΔ_le_q]
    · -- Weight comparison: `|(a(s-τ) ζ(s-τ)² - a(s-τ₀) ζ(s-τ₀)²) y² / (2k)| ≤ 1`
      intro y hy
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      set g : ℝ → ℝ := fun r => a (s - r) * (ζ (s - r)) ^ 2
      have hgd : ∀ r ∈ Icc τ₀ τ, HasDerivAt g
          (-deriv a (s - r) * (ζ (s - r)) ^ 2 - 2 * a (s - r) * ζ (s - r) * deriv ζ (s - r)) r := by
        intro r _
        have hsub : HasDerivAt (fun q : ℝ => s - q) (-1) r :=
          ((hasDerivAt_const r s).fun_sub (hasDerivAt_id' r)).congr_deriv (by ring)
        have h1 : HasDerivAt (fun q => a (s - q)) (-deriv a (s - r)) r :=
          ((ha.differentiable one_ne_zero (s - r)).hasDerivAt.comp r hsub).congr_deriv (by ring)
        have h2 : HasDerivAt (fun q => (ζ (s - q)) ^ 2) (-2 * ζ (s - r) * deriv ζ (s - r)) r := by
          have hz : HasDerivAt (fun q => ζ (s - q)) (-deriv ζ (s - r)) r :=
            ((hζ.differentiable one_ne_zero (s - r)).hasDerivAt.comp r hsub).congr_deriv (by ring)
          refine (hz.pow 2).congr_deriv ?_; ring
        refine (h1.mul h2).congr_deriv ?_; ring
      have hg_lip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (s := Icc τ₀ τ) (C := 3 * a (s - τ₀))
        (fun r hr => (hgd r hr).hasDerivWithinAt)
        (fun r hr => by
          have hrI : s - r ∈ Icc s₀ s := ⟨by linarith [hr.2, hτ.2, hτ₁], by linarith [hτ₀, hr.1]⟩
          have har := ha_loc r ⟨hr.1, hr.2.trans hτ.2⟩
          have hζr_lo := hζlo _ hrI
          have hζr_hi := hζhi _ hrI
          have hζr2 : (ζ (s - r)) ^ 2 ≤ 4 := by nlinarith
          rw [Real.norm_eq_abs]
          have htri := abs_sub (-deriv a (s - r) * (ζ (s - r)) ^ 2)
            (2 * a (s - r) * ζ (s - r) * deriv ζ (s - r))
          have ht1 : |-deriv a (s - r) * (ζ (s - r)) ^ 2| ≤ 1 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (ζ (s - r)))]
            nlinarith [ha' _ hrI]
          have ht2 : |2 * a (s - r) * ζ (s - r) * deriv ζ (s - r)| ≤ 2 * a (s - τ₀) := by
            rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (by linarith [ha1 _ hrI]),
              abs_of_pos (by linarith)]
            have h2aζ : 2 * a (s - r) * ζ (s - r) ≤ 8 * a (s - τ₀) := by nlinarith
            calc 2 * a (s - r) * ζ (s - r) * |deriv ζ (s - r)|
                ≤ 8 * a (s - τ₀) * (1 / 4) :=
                  mul_le_mul h2aζ (hζ' _ hrI) (abs_nonneg _) (by positivity)
              _ = 2 * a (s - τ₀) := by ring
          linarith [ha₀1])
        (convex_Icc τ₀ τ) (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] at hg_lip
      have hdiff_le : g τ - g τ₀ ≤ 2 * k := by
        have h1 : g τ - g τ₀ ≤ 3 * a (s - τ₀) * (τ₁ - τ₀) :=
          le_trans (le_abs_self _) (hg_lip.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by positivity)))
        calc g τ - g τ₀ ≤ 3 * a (s - τ₀) * (shortScale d k / (a (s - τ₀)) ^ 2) :=
              h1.trans (mul_le_mul_of_nonneg_left hΔ (by positivity))
          _ = 3 * shortScale d k / a (s - τ₀) := by field_simp
          _ ≤ 3 * shortScale d k := div_le_self (by positivity) ha₀1
          _ ≤ 3 * (k / 3) := mul_le_mul_of_nonneg_left (shortScale_le_k_div_three d k) (by positivity)
          _ = k := by ring
          _ ≤ 2 * k := by linarith
      have hy2 : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ 1 := ⟨sq_nonneg y, by nlinarith [hy.1, hy.2]⟩
      have hrew : a (s - τ) * (ζ (s - τ) * y) ^ 2 / (2 * k) - B * y ^ 2 =
          (g τ - g τ₀) * y ^ 2 / (2 * k) := by rw [hBdef]; ring
      have hle1 : (g τ - g τ₀) * y ^ 2 / (2 * k) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [hdiff_le, hy2.1, hy2.2]
      linarith only [hrew, hle1]

/-- **Short-time weighted `L^∞` gradient smoothing** in physical `(t, x)` variables. -/
theorem adjoint_short_grad_sup {d k s₀ s τ₀ τ₁ S₀ : ℝ} {a ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k) (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ) (hε : Continuous ε)
    (ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t) (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hζ' : ∀ t ∈ Icc s₀ s, |deriv ζ t| ≤ 1 / 4)
    (hAa : ∀ t ∈ Icc s₀ s, |A t - a t| ≤ 1 / 2) (hεb : ∀ t ∈ Icc s₀ s, |ε t| ≤ 1 / 2)
    (hτ₀ : 0 ≤ τ₀) (hτ01 : τ₀ < τ₁) (hτ₁ : τ₁ ≤ s - s₀)
    (hΔ : τ₁ - τ₀ ≤ shortScale d k / (a (s - τ₀)) ^ 2)
    (hS₀ : ∀ x ∈ Icc 0 (ζ (s - τ₀)), weightedAdj a k s adj.φ τ₀ x ≤ S₀) :
    ∀ τ ∈ Ioc τ₀ τ₁, ∀ x ∈ Icc 0 (ζ (s - τ)),
      Real.exp (a (s - τ) * x ^ 2 / (2 * k)) * |adj.φx (s - τ) x| ≤
        (96 * Real.exp 2 / √d) / √(τ - τ₀) * S₀ := by
  have hok := short_time_params_ok adj hd hdk ha hζ ha1 ha' hζlo hζhi hζ' hAa hεb hτ₀ hτ01 hτ₁ hΔ
  set B := a (s - τ₀) * (ζ (s - τ₀)) ^ 2 / (2 * k) with hBdef
  set E₀ := Real.exp (∫ r in (s - τ₀)..s, ε r) with hE₀def
  have hE₀pos : 0 < E₀ := Real.exp_pos _
  have hτ₀I : s - τ₀ ∈ Icc s₀ s := ⟨by linarith, by linarith⟩
  have hζ₀pos : 0 < ζ (s - τ₀) := by linarith [hζlo _ hτ₀I]
  have hS₀nn : 0 ≤ S₀ := le_trans
    (mul_nonneg (Real.exp_pos _).le (adj.hφ_nonneg _ hτ₀I 0 ⟨le_rfl, hζ₀pos.le⟩))
    (hS₀ 0 ⟨le_rfl, hζ₀pos.le⟩)
  have hθ₀ : 0 ≤ adj.Θ τ₀ := by rw [← adj.hΘ0]; exact adj.hΘ_strictMono.monotone hτ₀
  have hθ01 : adj.Θ τ₀ < adj.Θ τ₁ := adj.hΘ_strictMono hτ01
  have hθ₁T : adj.Θ τ₁ ≤ adj.T := by rw [← adj.hΘL]; exact adj.hΘ_strictMono.monotone hτ₁
  have hu0_bd : ∀ y ∈ Icc (0 : ℝ) 1, Real.exp (B * y ^ 2) * |adj.u (adj.Θ τ₀) y| ≤ S₀ / E₀ := by
    intro y hy
    have hx : ζ (s - τ₀) * y ∈ Icc 0 (ζ (s - τ₀)) := ⟨mul_nonneg hζ₀pos.le hy.1, by nlinarith [hy.2]⟩
    have hq := hS₀ (ζ (s - τ₀) * y) hx
    have hφ_eq : adj.φ (s - τ₀) (ζ (s - τ₀) * y) = E₀ * adj.u (adj.Θ τ₀) y := by
      rw [adj.hφ_eq, sub_sub_cancel, mul_div_cancel_left₀ y hζ₀pos.ne']
    have hunn : 0 ≤ adj.u (adj.Θ τ₀) y := by
      have h1 := adj.hφ_nonneg (s - τ₀) hτ₀I (ζ (s - τ₀) * y) hx
      rw [hφ_eq] at h1
      exact nonneg_of_mul_nonneg_right h1 hE₀pos
    rw [abs_of_nonneg hunn, le_div_iff₀' hE₀pos]
    calc E₀ * (Real.exp (B * y ^ 2) * adj.u (adj.Θ τ₀) y)
        = Real.exp (a (s - τ₀) * (ζ (s - τ₀) * y) ^ 2 / (2 * k)) * (E₀ * adj.u (adj.Θ τ₀) y) := by
          rw [hBdef]; ring_nf
      _ = weightedAdj a k s adj.φ τ₀ (ζ (s - τ₀) * y) := by unfold weightedAdj; rw [hφ_eq]
      _ ≤ S₀ := hq
  have hshort := short_time_u_grad_sup adj.hβc adj.huc adj.huyc adj.huyyc adj.huθc
    adj.hu_bdry adj.hu_dx adj.hu_dxx adj.hu_dt hθ₀ hθ01 hθ₁T hok.1 hok.2.1 hok.2.2.1
    hok.2.2.2.1 hok.2.2.2.2.1 hu0_bd
  intro τ hτ x hx
  have hτI : s - τ ∈ Icc s₀ s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hζτlo := hζlo _ hτI
  have hζτpos : 0 < ζ (s - τ) := by linarith
  set y := x / ζ (s - τ)
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hζτpos.le, (div_le_one hζτpos).mpr hx.2⟩
  have hxy : ζ (s - τ) * y = x := mul_div_cancel₀ x hζτpos.ne'
  have hτ_ok := hok.2.2.2.2.2 τ (Ioc_subset_Icc_self hτ)
  have hE_rat : Real.exp (∫ r in (s - τ)..s, ε r) ≤ Real.exp 1 * E₀ := by
    have hsplit : (∫ r in (s - τ)..s, ε r) =
        (∫ r in (s - τ)..(s - τ₀), ε r) + ∫ r in (s - τ₀)..s, ε r :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hε.intervalIntegrable _ _) (hε.intervalIntegrable _ _)).symm
    rw [hsplit, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hτ_ok.2.2.1 hE₀pos.le
  have hW_rat : Real.exp (a (s - τ) * x ^ 2 / (2 * k)) ≤ Real.exp 1 * Real.exp (B * y ^ 2) := by
    rw [← hxy]; exact hτ_ok.2.2.2 y hy
  have hζinv : (ζ (s - τ))⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hζτpos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hθ_mem : adj.Θ τ ∈ Ioc (adj.Θ τ₀) (adj.Θ τ₁) :=
    ⟨adj.hΘ_strictMono hτ.1, adj.hΘ_strictMono.monotone hτ.2⟩
  have hu_grad := hshort (adj.Θ τ) hθ_mem y hy
  have hsqrt_lo : √d / 2 * √(τ - τ₀) ≤ √(adj.Θ τ - adj.Θ τ₀) := by
    have h1 := Real.sqrt_le_sqrt hτ_ok.1
    have heq : √(d / 4 * (τ - τ₀)) = √d / 2 * √(τ - τ₀) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div hd.le, show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    linarith only [h1, heq]
  have hinv_sqrt : 12 / √(adj.Θ τ - adj.Θ τ₀) ≤ (24 / √d) / √(τ - τ₀) := by
    have h1 : 12 / √(adj.Θ τ - adj.Θ τ₀) ≤ 12 / (√d / 2 * √(τ - τ₀)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr hτ.1)))
        hsqrt_lo
    have heq : 12 / (√d / 2 * √(τ - τ₀)) = (24 / √d) / √(τ - τ₀) := by field_simp; ring
    linarith only [h1, heq]
  rw [adj.hφx_eq, sub_sub_cancel, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (inv_pos.mpr hζτpos)]
  have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  calc Real.exp (a (s - τ) * x ^ 2 / (2 * k)) *
        (Real.exp (∫ r in (s - τ)..s, ε r) * (ζ (s - τ))⁻¹ * |adj.uy (adj.Θ τ) y|)
      ≤ (Real.exp 1 * Real.exp (B * y ^ 2)) * ((Real.exp 1 * E₀) * 4 * |adj.uy (adj.Θ τ) y|) :=
        mul_le_mul hW_rat
          (mul_le_mul_of_nonneg_right (mul_le_mul hE_rat hζinv (inv_nonneg.mpr hζτpos.le) (by positivity)) (abs_nonneg _))
          (by positivity) (by positivity)
    _ = 4 * Real.exp 2 * E₀ * (Real.exp (B * y ^ 2) * |adj.uy (adj.Θ τ) y|) := by
        linear_combination 4 * E₀ * Real.exp (B * y ^ 2) * |adj.uy (adj.Θ τ) y| * he2
    _ ≤ 4 * Real.exp 2 * E₀ * (12 / √(adj.Θ τ - adj.Θ τ₀) * (S₀ / E₀)) :=
        mul_le_mul_of_nonneg_left hu_grad (by positivity)
    _ = 4 * Real.exp 2 * (12 / √(adj.Θ τ - adj.Θ τ₀)) * S₀ := by field_simp
    _ ≤ 4 * Real.exp 2 * ((24 / √d) / √(τ - τ₀)) * S₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)) hS₀nn
    _ = (96 * Real.exp 2 / √d) / √(τ - τ₀) * S₀ := by ring

/-- **Short-time weighted `L¹` gradient smoothing** in physical `(t, x)` variables. -/
theorem adjoint_short_grad_L1 {d k s₀ s τ₀ τ₁ : ℝ} {a ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k) (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ) (hε : Continuous ε)
    (ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t) (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hζ' : ∀ t ∈ Icc s₀ s, |deriv ζ t| ≤ 1 / 4)
    (hAa : ∀ t ∈ Icc s₀ s, |A t - a t| ≤ 1 / 2) (hεb : ∀ t ∈ Icc s₀ s, |ε t| ≤ 1 / 2)
    (hτ₀ : 0 ≤ τ₀) (hτ01 : τ₀ < τ₁) (hτ₁ : τ₁ ≤ s - s₀)
    (hΔ : τ₁ - τ₀ ≤ shortScale d k / (a (s - τ₀)) ^ 2) :
    ∀ τ ∈ Ioc τ₀ τ₁,
      (∫ x in (0 : ℝ)..ζ (s - τ), Real.exp (a (s - τ) * x ^ 2 / (2 * k)) * |adj.φx (s - τ) x|) ≤
        (192 * Real.exp 2 / √d) / √(τ - τ₀) *
          (∫ x in (0 : ℝ)..ζ (s - τ₀), weightedAdj a k s adj.φ τ₀ x) := by
  have hok := short_time_params_ok adj hd hdk ha hζ ha1 ha' hζlo hζhi hζ' hAa hεb hτ₀ hτ01 hτ₁ hΔ
  set B := a (s - τ₀) * (ζ (s - τ₀)) ^ 2 / (2 * k) with hBdef
  set E₀ := Real.exp (∫ r in (s - τ₀)..s, ε r) with hE₀def
  have hE₀pos : 0 < E₀ := Real.exp_pos _
  have hτ₀I : s - τ₀ ∈ Icc s₀ s := ⟨by linarith, by linarith⟩
  have hζ₀lo := hζlo _ hτ₀I
  have hζ₀pos : 0 < ζ (s - τ₀) := by linarith
  have hθ₀ : 0 ≤ adj.Θ τ₀ := by rw [← adj.hΘ0]; exact adj.hΘ_strictMono.monotone hτ₀
  have hθ01 : adj.Θ τ₀ < adj.Θ τ₁ := adj.hΘ_strictMono hτ01
  have hθ₁T : adj.Θ τ₁ ≤ adj.T := by rw [← adj.hΘL]; exact adj.hΘ_strictMono.monotone hτ₁
  have hshort := short_time_u_grad_L1 adj.hβc adj.huc adj.huyc adj.huyyc adj.huθc
    adj.hu_bdry adj.hu_dx adj.hu_dxx adj.hu_dt hθ₀ hθ01 hθ₁T hok.1 hok.2.1 hok.2.2.1
    hok.2.2.2.1 hok.2.2.2.2.1
  have hI0_eq : E₀ * (∫ y in (0 : ℝ)..1, Real.exp (B * y ^ 2) * |adj.u (adj.Θ τ₀) y|) =
      (ζ (s - τ₀))⁻¹ * ∫ x in (0 : ℝ)..ζ (s - τ₀), weightedAdj a k s adj.φ τ₀ x := by
    have hcv := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := weightedAdj a k s adj.φ τ₀) (c := ζ (s - τ₀))
    simp only [mul_zero, mul_one, smul_eq_mul] at hcv
    rw [← hcv, ← mul_assoc, inv_mul_cancel₀ hζ₀pos.ne', one_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hx : ζ (s - τ₀) * y ∈ Icc 0 (ζ (s - τ₀)) := ⟨mul_nonneg hζ₀pos.le hy.1, by nlinarith [hy.2]⟩
    have hφ_eq : adj.φ (s - τ₀) (ζ (s - τ₀) * y) = E₀ * adj.u (adj.Θ τ₀) y := by
      rw [adj.hφ_eq, sub_sub_cancel, mul_div_cancel_left₀ y hζ₀pos.ne']
    have hunn : 0 ≤ adj.u (adj.Θ τ₀) y := by
      have h1 := adj.hφ_nonneg (s - τ₀) hτ₀I (ζ (s - τ₀) * y) hx
      rw [hφ_eq] at h1
      exact nonneg_of_mul_nonneg_right h1 hE₀pos
    unfold weightedAdj
    rw [hφ_eq, abs_of_nonneg hunn, hBdef]
    ring_nf
  have hI0_nn : 0 ≤ ∫ x in (0 : ℝ)..ζ (s - τ₀), weightedAdj a k s adj.φ τ₀ x :=
    intervalIntegral.integral_nonneg hζ₀pos.le fun x hx =>
      mul_nonneg (Real.exp_pos _).le (adj.hφ_nonneg (s - τ₀) hτ₀I x hx)
  intro τ hτ
  have hτI : s - τ ∈ Icc s₀ s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hζτpos : 0 < ζ (s - τ) := by linarith [hζlo _ hτI]
  have hτ_ok := hok.2.2.2.2.2 τ (Ioc_subset_Icc_self hτ)
  have hE_rat : Real.exp (∫ r in (s - τ)..s, ε r) ≤ Real.exp 1 * E₀ := by
    have hsplit : (∫ r in (s - τ)..s, ε r) =
        (∫ r in (s - τ)..(s - τ₀), ε r) + ∫ r in (s - τ₀)..s, ε r :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hε.intervalIntegrable _ _) (hε.intervalIntegrable _ _)).symm
    rw [hsplit, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hτ_ok.2.2.1 hE₀pos.le
  have hcv := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun x => Real.exp (a (s - τ) * x ^ 2 / (2 * k)) * |adj.φx (s - τ) x|) (c := ζ (s - τ))
  simp only [mul_zero, mul_one, smul_eq_mul] at hcv
  rw [← hcv, ← intervalIntegral.integral_const_mul]
  have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hInt1 : IntervalIntegrable
      (fun y => ζ (s - τ) * (Real.exp (a (s - τ) * (ζ (s - τ) * y) ^ 2 / (2 * k)) *
        |adj.φx (s - τ) (ζ (s - τ) * y)|)) volume 0 1 := by
    have hc : ContinuousOn (fun y => adj.φx (s - τ) (ζ (s - τ) * y)) (Icc 0 1) :=
      ContinuousOn.comp (g := Function.uncurry adj.φx) (f := fun y : ℝ => (s - τ, ζ (s - τ) * y))
        adj.hφx_cont (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id))
        fun y hy => ⟨hτI, mul_nonneg hζτpos.le hy.1, by nlinarith [hy.2]⟩
    have hcW : Continuous fun y : ℝ => Real.exp (a (s - τ) * (ζ (s - τ) * y) ^ 2 / (2 * k)) := by
      fun_prop
    exact (continuousOn_const.mul (hcW.continuousOn.mul hc.abs)).intervalIntegrable_of_Icc zero_le_one
  have hInt2 : IntervalIntegrable
      (fun y => Real.exp 2 * E₀ * (Real.exp (B * y ^ 2) * |adj.uy (adj.Θ τ) y|)) volume 0 1 :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      (adj.huyc.comp (continuous_const.prodMk continuous_id)).abs)).intervalIntegrable 0 1
  have hmono : (∫ y in (0 : ℝ)..1, ζ (s - τ) *
        (Real.exp (a (s - τ) * (ζ (s - τ) * y) ^ 2 / (2 * k)) * |adj.φx (s - τ) (ζ (s - τ) * y)|)) ≤
      ∫ y in (0 : ℝ)..1, Real.exp 2 * E₀ * (Real.exp (B * y ^ 2) * |adj.uy (adj.Θ τ) y|) := by
    refine intervalIntegral.integral_mono_on zero_le_one hInt1 hInt2 fun y hy => ?_
    rw [adj.hφx_eq, sub_sub_cancel, mul_div_cancel_left₀ y hζτpos.ne', abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hζτpos)]
    have hcancel : ζ (s - τ) * (Real.exp (a (s - τ) * (ζ (s - τ) * y) ^ 2 / (2 * k)) *
        (Real.exp (∫ r in (s - τ)..s, ε r) * (ζ (s - τ))⁻¹ * |adj.uy (adj.Θ τ) y|)) =
        Real.exp (a (s - τ) * (ζ (s - τ) * y) ^ 2 / (2 * k)) *
          (Real.exp (∫ r in (s - τ)..s, ε r) * |adj.uy (adj.Θ τ) y|) := by
      have hne : ζ (s - τ) ≠ 0 := hζτpos.ne'
      field_simp
    rw [hcancel]
    calc Real.exp (a (s - τ) * (ζ (s - τ) * y) ^ 2 / (2 * k)) *
          (Real.exp (∫ r in (s - τ)..s, ε r) * |adj.uy (adj.Θ τ) y|)
        ≤ (Real.exp 1 * Real.exp (B * y ^ 2)) * ((Real.exp 1 * E₀) * |adj.uy (adj.Θ τ) y|) :=
          mul_le_mul (hτ_ok.2.2.2 y hy) (mul_le_mul_of_nonneg_right hE_rat (abs_nonneg _))
            (by positivity) (by positivity)
      _ = Real.exp 2 * E₀ * (Real.exp (B * y ^ 2) * |adj.uy (adj.Θ τ) y|) := by
          linear_combination E₀ * Real.exp (B * y ^ 2) * |adj.uy (adj.Θ τ) y| * he2
  rw [intervalIntegral.integral_const_mul (r := Real.exp 2 * E₀)] at hmono
  have hθ_mem : adj.Θ τ ∈ Ioc (adj.Θ τ₀) (adj.Θ τ₁) :=
    ⟨adj.hΘ_strictMono hτ.1, adj.hΘ_strictMono.monotone hτ.2⟩
  have hu_grad := hshort (adj.Θ τ) hθ_mem
  have hsqrt_lo : √d / 2 * √(τ - τ₀) ≤ √(adj.Θ τ - adj.Θ τ₀) := by
    have h1 := Real.sqrt_le_sqrt hτ_ok.1
    have heq : √(d / 4 * (τ - τ₀)) = √d / 2 * √(τ - τ₀) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div hd.le, show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    linarith only [h1, heq]
  have hinv_sqrt : 24 / √(adj.Θ τ - adj.Θ τ₀) ≤ (48 / √d) / √(τ - τ₀) := by
    have h1 : 24 / √(adj.Θ τ - adj.Θ τ₀) ≤ 24 / (√d / 2 * √(τ - τ₀)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr hτ.1)))
        hsqrt_lo
    have heq : 24 / (√d / 2 * √(τ - τ₀)) = (48 / √d) / √(τ - τ₀) := by field_simp; ring
    linarith only [h1, heq]
  have hζ₀inv : (ζ (s - τ₀))⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hζ₀pos (by norm_num : (0 : ℝ) < 4)]; linarith
  refine hmono.trans ?_
  calc Real.exp 2 * E₀ * ∫ y in (0 : ℝ)..1, Real.exp (B * y ^ 2) * |adj.uy (adj.Θ τ) y|
      ≤ Real.exp 2 * E₀ * (24 / √(adj.Θ τ - adj.Θ τ₀) *
          ∫ y in (0 : ℝ)..1, Real.exp (B * y ^ 2) * |adj.u (adj.Θ τ₀) y|) :=
        mul_le_mul_of_nonneg_left hu_grad (by positivity)
    _ = Real.exp 2 * (24 / √(adj.Θ τ - adj.Θ τ₀)) *
          (E₀ * ∫ y in (0 : ℝ)..1, Real.exp (B * y ^ 2) * |adj.u (adj.Θ τ₀) y|) := by ring
    _ = Real.exp 2 * (24 / √(adj.Θ τ - adj.Θ τ₀)) *
          ((ζ (s - τ₀))⁻¹ * ∫ x in (0 : ℝ)..ζ (s - τ₀), weightedAdj a k s adj.φ τ₀ x) := by rw [hI0_eq]
    _ ≤ Real.exp 2 * ((48 / √d) / √(τ - τ₀)) *
          (4 * ∫ x in (0 : ℝ)..ζ (s - τ₀), weightedAdj a k s adj.φ τ₀ x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv_sqrt (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right hζ₀inv hI0_nn) (by positivity) (by positivity)
    _ = (192 * Real.exp 2 / √d) / √(τ - τ₀) *
          ∫ x in (0 : ℝ)..ζ (s - τ₀), weightedAdj a k s adj.φ τ₀ x := by ring

/-- Helper for far-time split `τ₀ = τ - shortScale d k / (4 * a (s - τ) ^ 2)`. -/
private lemma far_time_step_ok {d k s₀ s τ : ℝ} {a : ℝ → ℝ}
    (hd : 0 < d) (hdk : d ≤ k) (ha : ContDiff ℝ 1 a)
    (ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t) (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hτ : τ ∈ Ioc (shortScale d k / (a s) ^ 2) (s - s₀)) :
    let τ₀ := τ - shortScale d k / (4 * (a (s - τ)) ^ 2)
    0 < τ₀ ∧ τ₀ < τ ∧
    τ - τ₀ ≤ shortScale d k / (a (s - τ₀)) ^ 2 ∧
    Real.exp (-(d / (2 * k)) * ∫ r in (s - τ₀)..s, a r) ≤
      Real.exp 1 * Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) ∧
    (√(τ - τ₀))⁻¹ = 2 * a (s - τ) / √(shortScale d k) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hc6 : 0 < shortScale d k := shortScale_pos hd hk
  have hτ_pos : 0 < τ := lt_of_le_of_lt (by positivity) hτ.1
  have hτI : s - τ ∈ Icc s₀ s := ⟨by linarith [hτ.2], by linarith⟩
  have haτ1 : 1 ≤ a (s - τ) := ha1 _ hτI
  have haτpos : 0 < a (s - τ) := by linarith
  have has1 : 1 ≤ a s := ha1 s ⟨by linarith [hτ.2], le_rfl⟩
  set Δ : ℝ := shortScale d k / (4 * (a (s - τ)) ^ 2) with hΔdef
  set τ₀ : ℝ := τ - Δ with hτ₀def
  have hΔpos : 0 < Δ := by positivity
  have hΔle : Δ ≤ 1 / 16 := by
    have h1 : shortScale d k / (4 * (a (s - τ)) ^ 2) ≤ shortScale d k / 4 :=
      div_le_div_of_nonneg_left hc6.le (by positivity) (by nlinarith)
    linarith [shortScale_le_quarter d k]
  have hτ₀_pos : 0 < τ₀ := by
    by_cases h1 : 1 ≤ τ
    · linarith
    · push Not at h1
      have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := a) (f' := deriv a) (s := Icc (s - τ) s) (C := 1 / 4)
        (fun t _ => (ha.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact ha' t ⟨le_trans hτI.1 ht.1, ht.2⟩)
        (convex_Icc _ _) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show s - (s - τ) = τ by ring, abs_of_pos hτ_pos] at hdiff
      have has_le : a s ≤ (5 / 4) * a (s - τ) := by
        have := (abs_le.mp hdiff).2
        linarith
      have hsq : (a s) ^ 2 ≤ 2 * (a (s - τ)) ^ 2 := by nlinarith
      have hΔ_lt : Δ ≤ shortScale d k / (2 * (a s) ^ 2) := by
        rw [hΔdef]; exact div_le_div_of_nonneg_left hc6.le (by positivity) (by linarith)
      have hhalf : shortScale d k / (2 * (a s) ^ 2) = (shortScale d k / (a s) ^ 2) / 2 := by ring
      linarith [hτ.1]
  have hτ₀_lt : τ₀ < τ := by linarith
  have hdiff0 := slow_a_diff_le (a := a) (t := s - τ) (s := s - τ₀) (by linarith)
    (fun t _ => ha.differentiable one_ne_zero t)
    (fun t ht => by linarith [ha' t ⟨le_trans hτI.1 ht.1, by linarith [ht.2, hτ₀_pos]⟩])
  have ha0_le : a (s - τ₀) ≤ 2 * a (s - τ) := by
    have := (abs_le.mp hdiff0).2
    have e : s - τ₀ - (s - τ) = Δ := by linarith
    rw [e] at this
    linarith
  have hΔ_ok : τ - τ₀ ≤ shortScale d k / (a (s - τ₀)) ^ 2 := by
    have hsub : τ - τ₀ = Δ := by linarith
    rw [hsub, hΔdef]
    have ha0pos : 0 < a (s - τ₀) := by linarith [ha1 (s - τ₀) ⟨by linarith [hτ.2], by linarith⟩]
    exact div_le_div_of_nonneg_left hc6.le (sq_pos_of_pos ha0pos) (by nlinarith)
  have hexp_ok : Real.exp (-(d / (2 * k)) * ∫ r in (s - τ₀)..s, a r) ≤
      Real.exp 1 * Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsplit : (∫ r in (s - τ)..s, a r) =
        (∫ r in (s - τ)..(s - τ₀), a r) + ∫ r in (s - τ₀)..s, a r :=
      (intervalIntegral.integral_add_adjacent_intervals
        (ha.continuous.intervalIntegrable _ _) (ha.continuous.intervalIntegrable _ _)).symm
    have hint_le : (∫ r in (s - τ)..(s - τ₀), a r) ≤ 1 := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : s - τ ≤ s - τ₀)
        (ha.continuous.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume) (c := 2 * a (s - τ)))
        fun r hr => by
          have hd_r := slow_a_diff_le (a := a) (t := s - τ) (s := r) hr.1
            (fun t _ => ha.differentiable one_ne_zero t)
            (fun t ht => by
              have htI : t ∈ Icc s₀ s := ⟨le_trans hτI.1 ht.1, by linarith [ht.2, hr.2, hτ₀_pos]⟩
              linarith [ha' t htI])
          have := (abs_le.mp hd_r).2
          have hlen : r - (s - τ) ≤ Δ := by linarith [hr.2]
          linarith
      rw [intervalIntegral.integral_const, smul_eq_mul, show s - τ₀ - (s - τ) = Δ by linarith] at hmono
      refine hmono.trans ?_
      have h1 : Δ * (2 * a (s - τ)) = shortScale d k / (2 * a (s - τ)) := by
        rw [hΔdef]; field_simp; ring
      rw [h1]
      have h2 : shortScale d k / (2 * a (s - τ)) ≤ shortScale d k :=
        div_le_self hc6.le (by linarith)
      linarith [shortScale_le_quarter d k]
    have hdk1 : d / (2 * k) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hnn : 0 ≤ ∫ r in (s - τ)..(s - τ₀), a r :=
      intervalIntegral.integral_nonneg (by linarith) fun r hr =>
        by linarith [ha1 r ⟨le_trans hτI.1 hr.1, by linarith [hr.2, hτ₀_pos]⟩]
    rw [hsplit]
    nlinarith
  have hsq_eq : (√(τ - τ₀))⁻¹ = 2 * a (s - τ) / √(shortScale d k) := by
    have hsub : τ - τ₀ = Δ := by linarith
    rw [hsub, hΔdef, Real.sqrt_div hc6.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le],
      Real.sqrt_sq haτpos.le]
    field_simp
  exact ⟨hτ₀_pos, hτ₀_lt, hΔ_ok, hexp_ok, hsq_eq⟩

/-- **Pointwise near/far-time bound on weighted `L^∞` adjoint gradient** for ALL `τ ∈ (0, s - s₀]`. -/
theorem adjoint_grad_sup_pointwise {d k s₀ s S₀ : ℝ} {a ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k)
    (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ) (hA : Continuous A) (hε : Continuous ε)
    (ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t) (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hζ' : ∀ t ∈ Icc s₀ s, |deriv ζ t| ≤ 1 / 4)
    (hAa : ∀ t ∈ Icc s₀ s, |A t - a t| ≤ 1 / 2) (hεb : ∀ t ∈ Icc s₀ s, |ε t| ≤ 1 / 2)
    (hslow : ∀ t ∈ Icc s₀ s,
      (|A t - a t| + |ε t| + |deriv a t|) * (4 * a t / k + 2 / k + 1) ≤ d * a t / (2 * k))
    (hS₀ : ∀ x ∈ Icc 0 (ζ s), weightedAdj a k s adj.φ 0 x ≤ S₀) :
    ∀ τ ∈ Ioc 0 (s - s₀), ∀ x ∈ Icc 0 (ζ (s - τ)),
      Real.exp (a (s - τ) * x ^ 2 / (2 * k)) * |adj.φx (s - τ) x| ≤
        (if τ ≤ shortScale d k / (a s) ^ 2 then
          (96 * Real.exp 2 / √d) * (√τ)⁻¹
        else
          (192 * Real.exp 3 / √(d * shortScale d k)) * a (s - τ) *
            Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r)) * S₀ := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hc6 : 0 < shortScale d k := shortScale_pos hd hk
  have hs_lt : s₀ < s := adj.hs_lt
  have hS₀nn : 0 ≤ S₀ := by
    have h0 := hS₀ 0 ⟨le_rfl, by linarith [hζlo s ⟨hs_lt.le, le_rfl⟩]⟩
    have hnn : 0 ≤ weightedAdj a k s adj.φ 0 0 := by
      unfold weightedAdj; simp only [sub_zero, (adj.hφ_bdry s ⟨hs_lt.le, le_rfl⟩).1, mul_zero, le_rfl]
    linarith
  have hdecay := adjoint_Linf_decay adj hd hdk ha hζ.continuous hA
    (fun t ht => by linarith [ha1 t ht]) (fun t ht => by linarith [hζlo t ht]) hζhi hslow hS₀
  intro τ hτ x hx
  split_ifs with hshort
  · -- Near-time `0 < τ ≤ c₆ / a(s)²`: apply `adjoint_short_grad_sup` on `[0, τ]`
    have h1 := adjoint_short_grad_sup adj hd hdk ha hζ hε ha1 ha' hζlo hζhi hζ' hAa hεb
      le_rfl hτ.1 hτ.2 (by simpa using hshort) (by simpa using hS₀) τ ⟨hτ.1, le_rfl⟩ x hx
    simpa [sub_zero, div_eq_mul_inv] using h1
  · -- Far-time `c₆ / a(s)² < τ ≤ s - s₀`: compose `adjoint_Linf_decay` on `[0, τ₀]` with short-time on `[τ₀, τ]`
    push Not at hshort
    have hstep := far_time_step_ok hd hdk ha ha1 ha' ⟨hshort, hτ.2⟩
    set τ₀ := τ - shortScale d k / (4 * (a (s - τ)) ^ 2)
    have h1 := adjoint_short_grad_sup adj hd hdk ha hζ hε ha1 ha' hζlo hζhi hζ' hAa hεb
      hstep.1.le hstep.2.1 hτ.2 hstep.2.2.1
      (fun z hz => hdecay τ₀ ⟨hstep.1.le, le_trans hstep.2.1.le hτ.2⟩ z hz)
      τ ⟨hstep.2.1, le_rfl⟩ x hx
    refine h1.trans ?_
    have hE3 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
    have hsq : √d * √(shortScale d k) = √(d * shortScale d k) := (Real.sqrt_mul hd.le _).symm
    rw [div_eq_mul_inv (96 * Real.exp 2 / √d), hstep.2.2.2.2]
    have heq1 : 96 * Real.exp 2 / √d * (2 * a (s - τ) / √(shortScale d k)) *
        (S₀ * Real.exp (-(d / (2 * k)) * ∫ r in (s - τ₀)..s, a r)) =
        192 * Real.exp 2 / √(d * shortScale d k) * a (s - τ) *
          Real.exp (-(d / (2 * k)) * ∫ r in (s - τ₀)..s, a r) * S₀ := by
      rw [← hsq]; ring
    rw [heq1]
    have haτ_nn : 0 ≤ a (s - τ) := by linarith [ha1 (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩]
    calc 192 * Real.exp 2 / √(d * shortScale d k) * a (s - τ) *
          Real.exp (-(d / (2 * k)) * ∫ r in (s - τ₀)..s, a r) * S₀
        ≤ 192 * Real.exp 2 / √(d * shortScale d k) * a (s - τ) *
            (Real.exp 1 * Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r)) * S₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep.2.2.2.1 (by positivity)) hS₀nn
      _ = 192 * Real.exp 3 / √(d * shortScale d k) * a (s - τ) *
            Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) * S₀ := by
          linear_combination 192 / √(d * shortScale d k) * a (s - τ) *
            Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) * S₀ * hE3

/-- **Pointwise near/far-time bound on weighted `L¹` adjoint gradient** for ALL `τ ∈ (0, s - s₀]`. -/
theorem adjoint_grad_L1_pointwise {d k s₀ s : ℝ} {a ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (hdk : d ≤ k)
    (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ) (hA : Continuous A) (hε : Continuous ε)
    (ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t) (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hζ' : ∀ t ∈ Icc s₀ s, |deriv ζ t| ≤ 1 / 4)
    (hAa : ∀ t ∈ Icc s₀ s, |A t - a t| ≤ 1 / 2) (hεb : ∀ t ∈ Icc s₀ s, |ε t| ≤ 1 / 2)
    (hslow : ∀ t ∈ Icc s₀ s,
      (|A t - a t| + |ε t| + |deriv a t|) * (4 * a t / k + 2 / k + 1) ≤ d * a t / (2 * k)) :
    let CL1 := max (Real.exp 4) (Real.exp 4 / √(π * d))
    ∀ τ ∈ Ioc 0 (s - s₀),
      (∫ x in (0 : ℝ)..ζ (s - τ), Real.exp (a (s - τ) * x ^ 2 / (2 * k)) * |adj.φx (s - τ) x|) ≤
        (if τ ≤ shortScale d k / (a s) ^ 2 then
          (192 * Real.exp 2 / √d) * (√τ)⁻¹
        else
          (384 * Real.exp 3 * CL1 / √(d * shortScale d k)) * √(a s) * a (s - τ) *
            Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r)) *
          (∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x) := by
  intro CL1
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hc6 : 0 < shortScale d k := shortScale_pos hd hk
  have hs_lt : s₀ < s := adj.hs_lt
  have hI₀nn : 0 ≤ ∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x :=
    intervalIntegral.integral_nonneg (by linarith [hζlo s ⟨hs_lt.le, le_rfl⟩]) fun x hx => by
      unfold weightedAdj; simp only [sub_zero]
      exact mul_nonneg (Real.exp_pos _).le (adj.hφ_nonneg s ⟨hs_lt.le, le_rfl⟩ x hx)
  have hdecay := adjoint_L1_decay adj hd hdk ha hζ.continuous hA ha1
    (fun t ht => by linarith [ha' t ht]) (fun t ht => by linarith [hAa t ht, ha1 t ht])
    (fun t ht => by linarith [hζlo t ht]) hζhi hslow
  intro τ hτ
  split_ifs with hshort
  · have h1 := adjoint_short_grad_L1 adj hd hdk ha hζ hε ha1 ha' hζlo hζhi hζ' hAa hεb
      le_rfl hτ.1 hτ.2 (by simpa using hshort) τ ⟨hτ.1, le_rfl⟩
    simpa [sub_zero, div_eq_mul_inv] using h1
  · push Not at hshort
    have hstep := far_time_step_ok hd hdk ha ha1 ha' ⟨hshort, hτ.2⟩
    set τ₀ := τ - shortScale d k / (4 * (a (s - τ)) ^ 2)
    have h1 := adjoint_short_grad_L1 adj hd hdk ha hζ hε ha1 ha' hζlo hζhi hζ' hAa hεb
      hstep.1.le hstep.2.1 hτ.2 hstep.2.2.1 τ ⟨hstep.2.1, le_rfl⟩
    have h2 := hdecay τ₀ ⟨hstep.1.le, le_trans hstep.2.1.le hτ.2⟩
    refine h1.trans ?_
    have hE3 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
    have hsq : √d * √(shortScale d k) = √(d * shortScale d k) := (Real.sqrt_mul hd.le _).symm
    have hCL1_nn : 0 ≤ CL1 := le_trans (Real.exp_pos 4).le (le_max_left _ _)
    have haτ_nn : 0 ≤ a (s - τ) := by linarith [ha1 (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩]
    calc (192 * Real.exp 2 / √d) / √(τ - τ₀) *
          (∫ x in (0 : ℝ)..ζ (s - τ₀), weightedAdj a k s adj.φ τ₀ x)
        ≤ (192 * Real.exp 2 / √d) / √(τ - τ₀) *
            (CL1 * √(a s) * Real.exp (-(d / (2 * k)) * ∫ r in (s - τ₀)..s, a r) *
              ∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 384 * Real.exp 2 * CL1 / √(d * shortScale d k) * √(a s) * a (s - τ) *
            Real.exp (-(d / (2 * k)) * ∫ r in (s - τ₀)..s, a r) *
            ∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x := by
          rw [div_eq_mul_inv (192 * Real.exp 2 / √d), hstep.2.2.2.2, ← hsq]; ring
      _ ≤ 384 * Real.exp 2 * CL1 / √(d * shortScale d k) * √(a s) * a (s - τ) *
            (Real.exp 1 * Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r)) *
            ∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep.2.2.2.1 (by positivity)) hI₀nn
      _ = 384 * Real.exp 3 * CL1 / √(d * shortScale d k) * √(a s) * a (s - τ) *
            Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) *
            ∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x := by
          linear_combination 384 * CL1 / √(d * shortScale d k) * √(a s) * a (s - τ) *
            Real.exp (-(d / (2 * k)) * ∫ r in (s - τ)..s, a r) *
            (∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x) * hE3

/-- **One-dimensional forcing convolution bound**: integrates a slow forcing envelope `F(s - τ)`
against the near/far-time kernel `(if τ ≤ c₆ / a(s)² then C₁ / √τ else C₂ * a(s-τ) * exp(-(d/(2k)) ∫_{s-τ}^s a))`. -/
theorem forcing_convolution_integral_le {d k s₀ s C₁ C₂ : ℝ} {a F f : ℝ → ℝ}
    (hd : 0 < d) (hdk : d ≤ k) (hs : s₀ < s)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : ContDiff ℝ 1 a) (hF : ContDiff ℝ 1 F)
    (ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t) (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hFpos : ∀ t ∈ Icc s₀ s, 0 < F t)
    (hFlog : ∀ t ∈ Icc s₀ s, |deriv F t / F t| ≤ (d / (4 * k)) * a t)
    (hf_int : IntervalIntegrable f volume s₀ s)
    (hf_le : ∀ t ∈ Ico s₀ s,
      |f t| ≤ F t * (if s - t ≤ shortScale d k / (a s) ^ 2 then
        C₁ * (√(s - t))⁻¹
      else
        C₂ * a t * Real.exp (-(d / (2 * k)) * ∫ r in t..s, a r))) :
    |∫ t in s₀..s, f t| ≤ (2 * Real.exp 1 * C₁ + (4 * k / d) * C₂) * F s := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have hc6 : 0 < shortScale d k := shortScale_pos hd hk
  have has1 : 1 ≤ a s := ha1 s ⟨hs.le, le_rfl⟩
  have haspos : 0 < a s := by linarith
  have hFs_pos : 0 < F s := hFpos s ⟨hs.le, le_rfl⟩
  have hF_trans : ∀ t ∈ Icc s₀ s, F t ≤ F s * Real.exp ((d / (4 * k)) * ∫ r in t..s, a r) := by
    intro t ht
    exact (pos_log_deriv_transfer ht.2 (ha.continuous.continuousOn)
      (fun r hr => hFpos r ⟨le_trans ht.1 hr.1, hr.2⟩)
      (fun r _ => hF.differentiable one_ne_zero r)
      (fun r hr => hFlog r ⟨le_trans ht.1 hr.1, hr.2⟩)).1
  set t1 : ℝ := max s₀ (s - shortScale d k / (a s) ^ 2) with ht1def
  have ht1_ge : s₀ ≤ t1 := le_max_left _ _
  have ht1_lt : t1 < s := max_lt hs (sub_lt_self s (by positivity))
  have ht1_len : s - t1 ≤ shortScale d k / (a s) ^ 2 := by
    have : s - shortScale d k / (a s) ^ 2 ≤ t1 := le_max_right _ _
    linarith
  have ht1_len1 : s - t1 ≤ 1 := by
    have h1 : shortScale d k / (a s) ^ 2 ≤ shortScale d k := div_le_self hc6.le (by nlinarith)
    linarith [shortScale_le_quarter d k]
  -- Split `∫_{s₀}^s f = ∫_{s₀}^{t1} f + ∫_{t1}^s f`
  have hint_left : IntervalIntegrable f volume s₀ t1 :=
    hf_int.mono_set (by rw [uIcc_of_le hs.le, uIcc_of_le ht1_ge]; exact Icc_subset_Icc le_rfl ht1_lt.le)
  have hint_right : IntervalIntegrable f volume t1 s :=
    hf_int.mono_set (by rw [uIcc_of_le hs.le, uIcc_of_le ht1_lt.le]; exact Icc_subset_Icc ht1_ge le_rfl)
  have hsplit : (∫ t in s₀..s, f t) = (∫ t in s₀..t1, f t) + ∫ t in t1..s, f t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
  -- Bound the near-time piece `∫_{t1}^s |f|`
  have hnear : |∫ t in t1..s, f t| ≤ 2 * Real.exp 1 * C₁ * F s := by
    have hrpow : IntervalIntegrable (fun t => (s - t) ^ (-(1 / 2 : ℝ))) volume t1 s := by
      have h1 : IntervalIntegrable (fun u => u ^ (-(1 / 2 : ℝ))) volume 0 (s - t1) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa [sub_zero, sub_sub_cancel] using (h1.comp_sub_left s).symm
    have hrpow_val : (∫ t in t1..s, (s - t) ^ (-(1 / 2 : ℝ))) = 2 * √(s - t1) := by
      have h1 := integral_rpow (a := (0 : ℝ)) (b := s - t1) (r := -(1 / 2 : ℝ))
        (Or.inl (by norm_num))
      have h2 := intervalIntegral.integral_comp_sub_left (fun u => u ^ (-(1 / 2 : ℝ))) s
        (a := t1) (b := s)
      simp only [sub_self] at h2
      rw [h2, h1, Real.zero_rpow (by norm_num), sub_zero,
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      ring
    have hmaj_int : IntervalIntegrable (fun t => Real.exp 1 * F s * C₁ * (s - t) ^ (-(1 / 2 : ℝ)))
        volume t1 s := hrpow.const_mul _
    rw [← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le ht1_lt.le
      (f := f) (g := fun t => Real.exp 1 * F s * C₁ * (s - t) ^ (-(1 / 2 : ℝ))) ?_ hmaj_int
    · refine hbd.trans ?_
      rw [intervalIntegral.integral_const_mul, hrpow_val]
      have hsq1 : √(s - t1) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1_len1
      have h1 := mul_le_mul_of_nonneg_left hsq1 (by positivity : 0 ≤ Real.exp 1 * F s * C₁ * 2)
      linarith only [h1]
    · have hne : ({s} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton s
      filter_upwards [hne] with t ht hIoc
      have ht_lt : t < s := lt_of_le_of_ne hIoc.2 ht
      have ht_co : t ∈ Ico s₀ s := ⟨le_trans ht1_ge hIoc.1.le, ht_lt⟩
      have hshort_t : s - t ≤ shortScale d k / (a s) ^ 2 := by linarith [hIoc.1, ht1_len]
      have h1 := hf_le t ht_co
      simp only [hshort_t, ↓reduceIte] at h1
      -- Bound `F t ≤ Real.exp 1 * F s` on `[t1, s]`
      have hFt_le : F t ≤ Real.exp 1 * F s := by
        refine (hF_trans t ⟨ht_co.1, ht_co.2.le⟩).trans ?_
        rw [mul_comm (F s)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hFs_pos.le
        have hint_a : (∫ r in t..s, a r) ≤ 2 * a s * (s - t) := by
          have hm := intervalIntegral.integral_mono_on ht_lt.le (ha.continuous.intervalIntegrable t s)
            (intervalIntegrable_const (μ := volume) (c := 2 * a s)) fun r hr => by
              have hd1 := slow_a_diff_le (a := a) (t := r) (s := s) hr.2
                (fun u _ => ha.differentiable one_ne_zero u)
                (fun u hu => by linarith [ha' u ⟨le_trans ht_co.1 (le_trans hr.1 hu.1), hu.2⟩])
              have := (abs_le.mp hd1).1
              linarith [hr.1, hIoc.1, ht1_len1]
          rw [intervalIntegral.integral_const, smul_eq_mul] at hm
          linarith only [hm]
        have hst_le : 2 * a s * (s - t) ≤ 1 := by
          calc 2 * a s * (s - t) ≤ 2 * a s * (shortScale d k / (a s) ^ 2) :=
                mul_le_mul_of_nonneg_left hshort_t (by positivity)
            _ = 2 * shortScale d k / a s := by field_simp
            _ ≤ 2 * shortScale d k := div_le_self (by positivity) has1
            _ ≤ 1 := by linarith [shortScale_le_quarter d k]
        have hdk1 : d / (4 * k) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hdk_nn : 0 ≤ d / (4 * k) := by positivity
        nlinarith [hint_a, hst_le, hdk1, hdk_nn]
      rw [Real.norm_eq_abs, Real.rpow_neg (sub_pos.mpr ht_lt).le, ← Real.sqrt_eq_rpow]
      refine h1.trans ?_
      calc F t * (C₁ * (√(s - t))⁻¹) ≤ (Real.exp 1 * F s) * (C₁ * (√(s - t))⁻¹) :=
            mul_le_mul_of_nonneg_right hFt_le (by positivity)
        _ = Real.exp 1 * F s * C₁ * (√(s - t))⁻¹ := by ring
  -- Bound the far-time piece `∫_{s₀}^{t1} |f|`
  have hfar : |∫ t in s₀..t1, f t| ≤ (4 * k / d) * C₂ * F s := by
    rcases ht1_ge.eq_or_lt with h0 | hlt
    · rw [h0, intervalIntegral.integral_same, abs_zero]; positivity
    · have ht1_eq : t1 = s - shortScale d k / (a s) ^ 2 := by
        have h1 : t1 = max s₀ (s - shortScale d k / (a s) ^ 2) := rfl
        rcases max_cases s₀ (s - shortScale d k / (a s) ^ 2) with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith
        · exact heq
      have hIc : ContinuousOn (fun t => ∫ r in t..s, a r) (Icc s₀ t1) := by
        have h1 := continuousOn_primitive_Icc hs.le ha.continuous.continuousOn
        have heq : EqOn (fun t => ∫ r in t..s, a r)
            (fun t => (∫ r in s₀..s, a r) - ∫ r in s₀..t, a r) (Icc s₀ t1) := fun t _ => by
          dsimp only
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (ha.continuous.intervalIntegrable (μ := volume) s₀ t)
            (ha.continuous.intervalIntegrable (μ := volume) t s)
          linarith only [hadd]
        exact (continuousOn_const.sub (h1.mono (Icc_subset_Icc le_rfl ht1_lt.le))).congr heq
      have hmaj_c : ContinuousOn
          (fun t => C₂ * F s * (a t * Real.exp (-(d / (4 * k) * ∫ r in t..s, a r)))) (Icc s₀ t1) :=
        continuousOn_const.mul (ha.continuous.continuousOn.mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hIc).neg))
      rw [← Real.norm_eq_abs]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le hlt.le (f := f)
        (g := fun t => C₂ * F s * (a t * Real.exp (-(d / (4 * k) * ∫ r in t..s, a r)))) ?_
        (hmaj_c.intervalIntegrable_of_Icc (μ := volume) hlt.le)
      · refine hbd.trans ?_
        rw [intervalIntegral.integral_const_mul]
        have hsub_le : (∫ t in s₀..t1, a t * Real.exp (-(d / (4 * k) * ∫ r in t..s, a r))) ≤
            ∫ t in s₀..s, a t * Real.exp (-(d / (4 * k) * ∫ r in t..s, a r)) := by
          have hIc2 : ContinuousOn (fun t => ∫ r in t..s, a r) (Icc s₀ s) := by
            have h1 := continuousOn_primitive_Icc hs.le ha.continuous.continuousOn
            have heq : EqOn (fun t => ∫ r in t..s, a r)
                (fun t => (∫ r in s₀..s, a r) - ∫ r in s₀..t, a r) (Icc s₀ s) := fun t _ => by
              dsimp only
              have hadd := intervalIntegral.integral_add_adjacent_intervals
                (ha.continuous.intervalIntegrable (μ := volume) s₀ t)
                (ha.continuous.intervalIntegrable (μ := volume) t s)
              linarith only [hadd]
            exact (continuousOn_const.sub h1).congr heq
          have hc_all : ContinuousOn
              (fun t => a t * Real.exp (-(d / (4 * k) * ∫ r in t..s, a r))) (Icc s₀ s) :=
            ha.continuous.continuousOn.mul
              (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hIc2).neg)
          rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hc_all.mono (Icc_subset_Icc le_rfl ht1_lt.le)).intervalIntegrable_of_Icc hlt.le)
            ((hc_all.mono (Icc_subset_Icc hlt.le le_rfl)).intervalIntegrable_of_Icc ht1_lt.le)]
          have hnn : 0 ≤ ∫ t in t1..s, a t * Real.exp (-(d / (4 * k) * ∫ r in t..s, a r)) :=
            intervalIntegral.integral_nonneg ht1_lt.le fun t ht =>
              mul_nonneg (by linarith [ha1 t ⟨le_trans hlt.le ht.1, ht.2⟩]) (Real.exp_pos _).le
          linarith
        have hftc := integral_a_mul_exp_neg_integral_le (a := a) (t₀ := s₀) (s := s) (c := d / (4 * k))
          hs.le (by positivity) ha.continuous.continuousOn
        have h1div : 1 / (d / (4 * k)) = 4 * k / d := by field_simp
        calc C₂ * F s * ∫ t in s₀..t1, a t * Real.exp (-(d / (4 * k) * ∫ r in t..s, a r))
            ≤ C₂ * F s * (4 * k / d) :=
              mul_le_mul_of_nonneg_left (hsub_le.trans (hftc.trans_eq h1div)) (by positivity)
          _ = (4 * k / d) * C₂ * F s := by ring
      · have hne : ({t1} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton t1
        filter_upwards [hne] with t ht hIoc
        have ht_lt1 : t < t1 := lt_of_le_of_ne hIoc.2 ht
        have ht_co : t ∈ Ico s₀ s := ⟨hIoc.1.le, lt_trans ht_lt1 ht1_lt⟩
        have hnotshort : ¬(s - t ≤ shortScale d k / (a s) ^ 2) := by linarith [ht1_eq]
        have h1 := hf_le t ht_co
        simp only [hnotshort, ↓reduceIte] at h1
        have hFt := hF_trans t ⟨ht_co.1, ht_co.2.le⟩
        have ha_nn : 0 ≤ a t := by linarith [ha1 t ⟨ht_co.1, ht_co.2.le⟩]
        have hexp_comb : Real.exp (d / (4 * k) * ∫ r in t..s, a r) *
            Real.exp (-(d / (2 * k)) * ∫ r in t..s, a r) =
            Real.exp (-(d / (4 * k) * ∫ r in t..s, a r)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [Real.norm_eq_abs]
        refine h1.trans ?_
        calc F t * (C₂ * a t * Real.exp (-(d / (2 * k)) * ∫ r in t..s, a r))
            ≤ (F s * Real.exp (d / (4 * k) * ∫ r in t..s, a r)) *
                (C₂ * a t * Real.exp (-(d / (2 * k)) * ∫ r in t..s, a r)) :=
              mul_le_mul_of_nonneg_right hFt (by positivity)
          _ = C₂ * F s * (a t * (Real.exp (d / (4 * k) * ∫ r in t..s, a r) *
                Real.exp (-(d / (2 * k)) * ∫ r in t..s, a r))) := by ring
          _ = C₂ * F s * (a t * Real.exp (-(d / (4 * k) * ∫ r in t..s, a r))) := by rw [hexp_comb]
  rw [hsplit]
  have htri := abs_add_le (∫ t in s₀..t1, f t) (∫ t in t1..s, f t)
  linarith only [htri, hnear, hfar]

end ThermoBlowup.GradTransport

