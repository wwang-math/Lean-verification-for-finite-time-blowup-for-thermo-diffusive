/-
Copyright (c) 2026. All rights reserved.

# Corollary `depthobsv4:kernel`, as stated

The multiplier inequality `ω_* ≤ N_H(a)√E + P^{-H}` of Theorem `depthobsv4:upgrade`
(`observation_upgrade`) gives, for every source vector, `‖ω_*u‖_X ≤ N_H‖√E u‖_X + P^{-H}‖u‖_X`
(`mulOp_norm_le`, for the multiplication operators on `L²(m)`); taking operator norms
(`mulOp_comp_norm_le`) and integrating against any nonnegative time weight, in particular
`|t|^q e^{ca|t|}` (`kernel_transfer_op`), gives the corollary for every operator-valued kernel
`T_u(t)` whose weighted moments of `‖√E T_u(t)‖` and `‖T_u(t)‖` are integrable
(`depthobsv4_kernel_stated`).
-/
import ThermoBlowup.ObservationUpgrade
import ThermoBlowup.FuelNatural

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **The multiplier inequality on `L²`**: if `|ω| ≤ Ns + δ` with `s ≥ 0`, then
`‖ωu‖ ≤ N‖su‖ + δ‖u‖`. -/
lemma mulOp_norm_le {μ : Measure ℝ} {ω s : ℝ → ℝ} (hω : Measurable ω) (hs : Measurable s)
    {Kω Ks : ℝ} (hKω0 : 0 ≤ Kω) (hKs0 : 0 ≤ Ks) (hωb : ∀ x, |ω x| ≤ Kω) (hsb : ∀ x, |s x| ≤ Ks)
    {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hs0 : ∀ x, 0 ≤ s x) (hpt : ∀ x, |ω x| ≤ N * s x + δ)
    (u : Lp ℂ 2 μ) :
    ‖mulOp ω hω hKω0 hωb u‖ ≤ N * ‖mulOp s hs hKs0 hsb u‖ + δ * ‖u‖ := by
  have h1 : ‖mulOp ω hω hKω0 hωb u‖ ≤ ‖(N : ℂ) • mulOp s hs hKs0 hsb u + (δ : ℂ) • u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [mulOp_ae ω hω hKω0 hωb u, mulOp_ae s hs hKs0 hsb u,
      Lp.coeFn_add ((N : ℂ) • mulOp s hs hKs0 hsb u) ((δ : ℂ) • u),
      Lp.coeFn_smul (N : ℂ) (mulOp s hs hKs0 hsb u), Lp.coeFn_smul (δ : ℂ) u] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul]
    have e : (N : ℂ) * ((s x : ℂ) * u x) + (δ : ℂ) * u x = ((N * s x + δ : ℝ) : ℂ) * u x := by
      push_cast; ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by have := hs0 x; positivity : (0 : ℝ) ≤ N * s x + δ)]
    exact mul_le_mul_of_nonneg_right (hpt x) (norm_nonneg _)
  have h2 : ‖(N : ℂ) • mulOp s hs hKs0 hsb u + (δ : ℂ) • u‖ ≤
      N * ‖mulOp s hs hKs0 hsb u‖ + δ * ‖u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hN, abs_of_nonneg hδ]
  exact h1.trans h2

/-- **The operator-norm form**: `‖ω T‖ ≤ N‖s T‖ + δ‖T‖` for every bounded operator `T` into `L²`. -/
lemma mulOp_comp_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {μ : Measure ℝ}
    {ω s : ℝ → ℝ} (hω : Measurable ω) (hs : Measurable s) {Kω Ks : ℝ} (hKω0 : 0 ≤ Kω)
    (hKs0 : 0 ≤ Ks) (hωb : ∀ x, |ω x| ≤ Kω) (hsb : ∀ x, |s x| ≤ Ks) {N δ : ℝ} (hN : 0 ≤ N)
    (hδ : 0 ≤ δ) (hs0 : ∀ x, 0 ≤ s x) (hpt : ∀ x, |ω x| ≤ N * s x + δ)
    (T : G →L[ℂ] Lp ℂ 2 μ) :
    ‖(mulOp ω hω hKω0 hωb).comp T‖ ≤ N * ‖(mulOp s hs hKs0 hsb).comp T‖ + δ * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have h := mulOp_norm_le hω hs hKω0 hKs0 hωb hsb hN hδ hs0 hpt (T g)
  have k1 : ‖mulOp s hs hKs0 hsb (T g)‖ ≤ ‖(mulOp s hs hKs0 hsb).comp T‖ * ‖g‖ :=
    ((mulOp s hs hKs0 hsb).comp T).le_opNorm g
  have k2 : ‖T g‖ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
  have e : (N * ‖(mulOp s hs hKs0 hsb).comp T‖ + δ * ‖T‖) * ‖g‖ =
      N * (‖(mulOp s hs hKs0 hsb).comp T‖ * ‖g‖) + δ * (‖T‖ * ‖g‖) := by ring
  rw [ContinuousLinearMap.comp_apply, e]
  have := mul_le_mul_of_nonneg_left k1 hN
  have := mul_le_mul_of_nonneg_left k2 hδ
  linarith

/-- **The time-moment transfer for operator-valued kernels**: for every nonnegative weight `W` and
every a.e.-strongly measurable kernel `T(t)` with `W‖sT‖`, `W‖T‖` integrable,
`∫W‖ωT‖ ≤ N∫W‖sT‖ + δ∫W‖T‖`. -/
theorem kernel_transfer_op {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {μ : Measure ℝ}
    {ω s : ℝ → ℝ} (hω : Measurable ω) (hs : Measurable s) {Kω Ks : ℝ} (hKω0 : 0 ≤ Kω)
    (hKs0 : 0 ≤ Ks) (hωb : ∀ x, |ω x| ≤ Kω) (hsb : ∀ x, |s x| ≤ Ks) {N δ : ℝ} (hN : 0 ≤ N)
    (hδ : 0 ≤ δ) (hs0 : ∀ x, 0 ≤ s x) (hpt : ∀ x, |ω x| ≤ N * s x + δ)
    {T : ℝ → (G →L[ℂ] Lp ℂ 2 μ)} (hT : AEStronglyMeasurable T) {W : ℝ → ℝ}
    (hW0 : ∀ t, 0 ≤ W t) (hWm : AEStronglyMeasurable W)
    (hIs : Integrable fun t => W t * ‖(mulOp s hs hKs0 hsb).comp (T t)‖)
    (hIT : Integrable fun t => W t * ‖T t‖) :
    Integrable (fun t => W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖) ∧
      ∫ t, W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖ ≤
        N * (∫ t, W t * ‖(mulOp s hs hKs0 hsb).comp (T t)‖) + δ * ∫ t, W t * ‖T t‖ := by
  have hb : ∀ t, W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖ ≤
      N * (W t * ‖(mulOp s hs hKs0 hsb).comp (T t)‖) + δ * (W t * ‖T t‖) := fun t => by
    have := mul_le_mul_of_nonneg_left
      (mulOp_comp_norm_le hω hs hKω0 hKs0 hωb hsb hN hδ hs0 hpt (T t)) (hW0 t)
    linarith
  have hdom : Integrable fun t => N * (W t * ‖(mulOp s hs hKs0 hsb).comp (T t)‖) +
      δ * (W t * ‖T t‖) := (hIs.const_mul N).add (hIT.const_mul δ)
  have hmeas : AEStronglyMeasurable (fun t => W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖) := by
    have h1 : AEStronglyMeasurable (fun t => (mulOp ω hω hKω0 hωb).comp (T t)) :=
      ((ContinuousLinearMap.compL ℂ G _ _ (mulOp ω hω hKω0 hωb)).continuous.comp_aestronglyMeasurable
        hT)
    exact hWm.mul h1.norm
  have hI : Integrable fun t => W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖ := by
    refine hdom.mono' hmeas (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW0 t) (norm_nonneg _))]
    exact hb t
  refine ⟨hI, ?_⟩
  have := integral_mono hI hdom hb
  rwa [integral_add (hIs.const_mul N) (hIT.const_mul δ), integral_const_mul,
    integral_const_mul] at this


universe u

/-- **Corollary `depthobsv4:kernel`, as stated**: under the standing assumptions of
Theorem `depthobsv4:upgrade` (those of `observation_upgrade`: `P ≍_pol e^{a/2}`, `B` dominating
every polynomial, `Δ → 0`, `Δ log P → 0`, and `(depthobsv4:assumptions)` on `𝒱`), for every fixed
`H > 0` there is a polynomial `N_H(a) = K(1 + a)^m` such that, for all large `a`, the actual
multiplier `ω_* = 1_𝒱√E e^{Q_B(A-d)}(1 + d)^j e^{c₀Δd}` (bounded, as `E ≤ K_E`) satisfies, for every
operator-valued kernel `T_u(t)` into `L²(m)` and every nonnegative weight `W(t)` (in particular
`|t|^q e^{ca|t|}`) with `W‖√E T_u‖`, `W‖T_u‖` integrable,
`∫W‖ω_*T_u‖ ≤ N_H(a)∫W‖√E T_u‖ + P^{-H}∫W‖T_u‖`. -/
theorem depthobsv4_kernel_stated {ρ : ℕ} (hρ : 2 ≤ ρ) (j : ℕ) {c₀ K₀ m₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hK₀ : 0 ≤ K₀) {B P Δ : ℝ → ℝ}
    (hB : ∀ K k : ℝ, ∀ᶠ a in atTop, K * (1 + a) ^ k ≤ B a)
    (hPlow : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, exp (a / 2) ≤ K * (1 + a) ^ m * P a)
    (hPup : ∃ K m : ℝ, 0 < K ∧ ∀ᶠ a in atTop, P a ≤ K * (1 + a) ^ m * exp (a / 2))
    (hΔ : Tendsto Δ atTop (𝓝 0)) (hΔlog : Tendsto (fun a => Δ a * log (P a)) atTop (𝓝 0))
    {H : ℝ} (hH : 0 < H) :
    ∃ K m : ℝ, 0 ≤ K ∧ ∀ᶠ a in atTop, ∀ {V : Set ℝ} {d A wf E ω : ℝ → ℝ} {KE : ℝ},
      (∀ x ∈ V, 0 ≤ d x ∧ -B a ≤ A x - d x ∧ |A x| ≤ K₀ * (1 + a) ^ m₀ ∧
        exp (wf x / 2) ≤ K₀ * (1 + a) ^ m₀ * P a) →
      (∀ x, 0 ≤ E x) → (∀ x ∈ V, E x = exp (wf x - d x)) → (∀ x, E x ≤ KE) →
      (∀ x, ω x = V.indicator (fun x => √(E x) * exp (lawRem ρ (B a) (A x - d x)) *
        (1 + d x) ^ j * exp (c₀ * Δ a * d x)) x) →
      ∀ (hω : Measurable ω) (hE : Measurable E),
      ∃ (Kω : ℝ) (hKω0 : 0 ≤ Kω) (hωb : ∀ x, |ω x| ≤ Kω) (hKE : 0 ≤ √KE)
        (hsb : ∀ x, |√(E x)| ≤ √KE),
      ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G] {μ : Measure ℝ}
        {T : ℝ → (G →L[ℂ] Lp ℂ 2 μ)} {W : ℝ → ℝ},
        AEStronglyMeasurable T → (∀ t, 0 ≤ W t) → AEStronglyMeasurable W →
        Integrable (fun t => W t * ‖(mulOp (fun x => √(E x)) hE.sqrt hKE hsb).comp (T t)‖) →
        Integrable (fun t => W t * ‖T t‖) →
        Integrable (fun t => W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖) ∧
          ∫ t, W t * ‖(mulOp ω hω hKω0 hωb).comp (T t)‖ ≤
            K * (1 + a) ^ m * (∫ t, W t * ‖(mulOp (fun x => √(E x)) hE.sqrt hKE hsb).comp (T t)‖) +
              P a ^ (-H) * ∫ t, W t * ‖T t‖ := by
  obtain ⟨K, m, hK, hev⟩ := observation_upgrade (m₀ := m₀) hρ j hc₀ hK₀ hB hPlow hPup hΔ hΔlog hH
  refine ⟨K, m, hK, ?_⟩
  filter_upwards [hev, dominates_of_exp_le hPlow 1 0, eventually_ge_atTop (0 : ℝ)]
    with a hpt hP1 ha0
  intro V d A wf E ω KE hV hE0 hEV hEb hωdef hω hE
  simp only [rpow_zero, mul_one] at hP1
  have hP0 : 0 < P a := lt_of_lt_of_le (by positivity) hP1
  have hN0 : 0 ≤ K * (1 + a) ^ m := mul_nonneg hK (rpow_nonneg (by linarith) _)
  have hδ0 : 0 ≤ P a ^ (-H) := rpow_nonneg hP0.le _
  have hKE0 : 0 ≤ KE := le_trans (hE0 0) (hEb 0)
  -- the pointwise multiplier bound on the half-line
  have hω0 : ∀ x, 0 ≤ ω x := fun x => by
    rw [hωdef x]
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
      have := (hV x hx).1
      positivity
    · rw [indicator_of_notMem hx]
  have hpt' : ∀ x, |ω x| ≤ K * (1 + a) ^ m * √(E x) + P a ^ (-H) := fun x => by
    rw [abs_of_nonneg (hω0 x), hωdef x]
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
      obtain ⟨h1, h2, h3, h4⟩ := hV x hx
      have h := hpt (d x) (A x) (wf x) h1 h2 h3 h4
      rw [hEV x hx]
      exact h
    · rw [indicator_of_notMem hx]
      positivity
  have hωb : ∀ x, |ω x| ≤ K * (1 + a) ^ m * √KE + P a ^ (-H) := fun x => by
    have h1 := hpt' x
    have h2 : √(E x) ≤ √KE := Real.sqrt_le_sqrt (hEb x)
    have h3 := mul_le_mul_of_nonneg_left h2 hN0
    linarith
  have hsb : ∀ x, |√(E x)| ≤ √KE := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hEb x)
  refine ⟨K * (1 + a) ^ m * √KE + P a ^ (-H), by positivity, hωb, Real.sqrt_nonneg _, hsb, ?_⟩
  intro G _ _ μ T W hT hW0 hWm hIs hIT
  exact kernel_transfer_op hω hE.sqrt (by positivity) (Real.sqrt_nonneg _) hωb hsb hN0 hδ0
    (fun x => Real.sqrt_nonneg _) hpt' hT hW0 hWm hIs hIT

end ThermoBlowup
