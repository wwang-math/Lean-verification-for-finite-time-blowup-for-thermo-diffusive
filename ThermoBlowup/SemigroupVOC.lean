import ThermoBlowup.AugmentedSpectral

/-!
# Variation of constants with a strongly continuous family:
`fimiv7:representation`, `fimiv7:unstableODE` (equation `fimiv7:split`), `ct17:causal`

The semigroup `T(τ) = e^{τB_s}P_s⁻` is an input: a family of bounded operators with
`T(0) = I`, `‖T(τ)‖ ≤ M`, strongly continuous in `τ`, and differentiable along domain vectors
with `d/dτ T(τ)x = T(τ)Bx`. Its existence (sectoriality of the Gaussian Ornstein–Uhlenbeck
realization, bounded perturbations, the scalar filter) is what the paper cites.

* `strong_product_rule`: if `‖T‖ ≤ M` near `s - t₀`, `τ ↦ T(τ)u'` is continuous there,
  `d/dτ T(τ)u(t₀) = T(τ)Bu(t₀)` and `u'(t₀) = u'`, then
  `d/dt T(s - t)u(t) = T(s - t₀)u' - T(s - t₀)Bu(t₀)` at `t₀` (no norm continuity of `T`).
* `strong_continuousWithinAt`: `t ↦ T(φ(t))v(t)` is continuous where `v` is, for a bounded
  strongly continuous family.
* `voc_semigroup`: a classical solution of `u' = Bu + f` satisfies
  `u(s) = T(s - s₀)u(s₀) + ∫_{s₀}^s T(s - t)f(t) dt`.
* `semigroup_eigen`: if `d/dτ T(τ)v = μT(τ)v`, then `T(t)v = e^{μt}v`.
* `voc_stable`, `representation_full` (Proposition `fimiv7:representation`, equation
  `fimiv7:split`): with `P⁻ = I - ΣⱼΦⱼΨⱼ` (a bounded operator), `x(s) = T(s - s₀)P⁻x(s₀) + ∫_{s₀}^s T(s - t)P⁻𝔉(t)dt
  + Σⱼ[e^{-λⱼ(S-s)}Ψⱼ(x(S)) - ∫_s^S e^{λⱼ(s-t)}Ψⱼ(𝔉(t))dt]Φⱼ`.
* `causal_le_full`, `impulse_semigroup`, `causal_A8_formula` (Proposition `ct17:causal`):
  (i) for nonnegative integrands the causal integral is not larger than the two-sided one;
  (ii) the flow of `(φᵢ, 0) = (φᵢ - kᵢF, kᵢ) - kᵢ(-F, 1)` is
  `e^{-aτ}(φᵢ - kᵢF, kᵢ) - kᵢe^{-Pτ}(-F, 1)`; (iii) equation `ct17:A8`.

> **Proposition `fimiv7:representation`.** `(W̄, k̄)(s) = e^{B_s(s-s₀)}P_s⁻(W̄, k̄)(s₀) +
> Σⱼe^{-λ_{j,s}(S-s)}Ψⱼ((W̄, k̄)(S))Φⱼ + ∫_{s₀}^S 𝖪_s(s - t)𝔉_s(t)dt`, with
> `𝖪_s(t) = e^{B_st}P_s⁻1_{t>0} - Σⱼe^{λ_{j,s}t}ΦⱼΨⱼ1_{t<0}`.

> **Proposition `ct17:causal`.** (i) … the integral over `{t < s}` is not larger; (ii) row C3,
> the central impulses and the pair have inputs in the stable subspace; their two-sided kernels
> vanish for `τ < 0`; (iii) `e^{τB_s}P_s⁻(Q_sF_s, 0) = (j_F/(2a_s + P_s))e^{-P_sτ}(-F_s, 1)
> - 2μ_s∫₀^∞e^{-2a_sσ}e^{(τ+σ)B_s}P_s⁻(Q_sF⁰_s, 0)dσ`.
-/

namespace ThermoBlowup

open Filter Topology Asymptotics Set MeasureTheory

section VOC

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The strong product rule.** For `f(t) = T(s - t)u(t)`: if `‖T(τ)‖ ≤ M` near `s - t₀`,
`τ ↦ T(τ)u'` is continuous at `s - t₀`, `τ ↦ T(τ)u(t₀)` has derivative `T(s - t₀)Bu` at
`s - t₀` and `u'(t₀) = u'`, then `f'(t₀) = T(s - t₀)u' - T(s - t₀)Bu`. -/
theorem strong_product_rule {T : ℝ → X →L[ℝ] X} {u : ℝ → X} {u' Bu : X} {s t₀ M : ℝ}
    (hM : ∀ᶠ τ in 𝓝 (s - t₀), ‖T τ‖ ≤ M)
    (hcont : ContinuousAt (fun τ => T τ u') (s - t₀))
    (hT : HasDerivAt (fun τ => T τ (u t₀)) (T (s - t₀) Bu) (s - t₀))
    (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t => T (s - t) (u t)) (T (s - t₀) u' - T (s - t₀) Bu) t₀ := by
  have hsub : HasDerivAt (fun t => s - t) (-1) t₀ := (hasDerivAt_id' t₀).const_sub s
  have htend : Tendsto (fun t => s - t) (𝓝 t₀) (𝓝 (s - t₀)) := hsub.continuousAt.tendsto
  have hM' : ∀ᶠ t in 𝓝 t₀, ‖T (s - t)‖ ≤ M := htend.eventually hM
  have hA := (HasDerivAt.scomp t₀ hT hsub).isLittleO
  have hB : (fun t => T (s - t) (u t - u t₀ - (t - t₀) • u')) =o[𝓝 t₀] fun t => t - t₀ := by
    have hbig : (fun t => T (s - t) (u t - u t₀ - (t - t₀) • u')) =O[𝓝 t₀]
        (fun t => u t - u t₀ - (t - t₀) • u') := by
      refine IsBigO.of_bound M ?_
      filter_upwards [hM'] with t ht
      exact ((T (s - t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    exact hbig.trans_isLittleO hu.isLittleO
  have hC : (fun t => (t - t₀) • (T (s - t) u' - T (s - t₀) u')) =o[𝓝 t₀]
      fun t => t - t₀ := by
    have hw : Tendsto (fun t => T (s - t) u' - T (s - t₀) u') (𝓝 t₀) (𝓝 0) := by
      have h1 : Tendsto (fun t => T (s - t) u') (𝓝 t₀) (𝓝 (T (s - t₀) u')) :=
        hcont.tendsto.comp htend
      have h2 := h1.sub_const (T (s - t₀) u')
      rwa [sub_self] at h2
    have hw1 : (fun t => T (s - t) u' - T (s - t₀) u') =o[𝓝 t₀] (fun _ => (1 : ℝ)) :=
      (isLittleO_one_iff (F := ℝ)).mpr hw
    have h3 := (isBigO_refl (fun t => t - t₀) (𝓝 t₀)).smul_isLittleO hw1
    refine h3.congr_right fun t => ?_
    rw [smul_eq_mul, mul_one]
  rw [hasDerivAt_iff_isLittleO]
  refine ((hA.add hB).add hC).congr_left fun t => ?_
  simp only [Function.comp_apply, map_sub, map_smul]
  module

/-- **Continuity along a bounded strongly continuous family.** If `‖T(φ(t))‖ ≤ M` on `S`,
`t ↦ T(φ(t))v(t₀)` is continuous within `S` at `t₀` and `v` is, then so is `t ↦ T(φ(t))v(t)`. -/
theorem strong_continuousWithinAt {T : ℝ → X →L[ℝ] X} {v : ℝ → X} {φ : ℝ → ℝ} {S : Set ℝ}
    {t₀ M : ℝ} (hM : ∀ t ∈ S, ‖T (φ t)‖ ≤ M)
    (hTc : ContinuousWithinAt (fun t => T (φ t) (v t₀)) S t₀)
    (hv : ContinuousWithinAt v S t₀) :
    ContinuousWithinAt (fun t => T (φ t) (v t)) S t₀ := by
  have h1 : Tendsto (fun t => T (φ t) (v t - v t₀)) (𝓝[S] t₀) (𝓝 0) := by
    have h2 : Tendsto (fun t => M * ‖v t - v t₀‖) (𝓝[S] t₀) (𝓝 0) := by
      have h3 := (hv.tendsto.sub_const (v t₀)).norm
      rw [sub_self, norm_zero] at h3
      have h4 := h3.const_mul M
      rwa [mul_zero] at h4
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((T (φ t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
  have h3 := h1.add hTc
  rw [zero_add] at h3
  refine h3.congr fun t => ?_
  rw [map_sub, sub_add_cancel]

/-- **Variation of constants.** Let `T(0) = I`, `‖T(τ)‖ ≤ M` and `τ ↦ T(τ)x` continuous on
`[0, s - s₀]`, and `d/dτ T(τ)u(t) = T(τ)Bu(t)` at `τ = s - t` for `t ∈ (s₀, s)`. If `u` is
continuous on `[s₀, s]` with `u' = Bu + f` on `(s₀, s)` and `f` continuous, then
`u(s) = T(s - s₀)u(s₀) + ∫_{s₀}^s T(s - t)f(t) dt`. -/
theorem voc_semigroup [CompleteSpace X] {T : ℝ → X →L[ℝ] X} {B : X → X} {u f : ℝ → X} {s₀ s M : ℝ}
    (hss : s₀ ≤ s) (hT0 : T 0 = ContinuousLinearMap.id ℝ X)
    (hM : ∀ τ ∈ Icc 0 (s - s₀), ‖T τ‖ ≤ M)
    (hstrong : ∀ x, ContinuousOn (fun τ => T τ x) (Icc 0 (s - s₀)))
    (hgen : ∀ t ∈ Ioo s₀ s, HasDerivAt (fun τ => T τ (u t)) (T (s - t) (B (u t))) (s - t))
    (hu : ∀ t ∈ Ioo s₀ s, HasDerivAt u (B (u t) + f t) t) (hucont : ContinuousOn u (Icc s₀ s))
    (hf : ContinuousOn f (Icc s₀ s)) :
    u s = T (s - s₀) (u s₀) + ∫ t in s₀..s, T (s - t) (f t) := by
  have hmaps : MapsTo (fun t => s - t) (Icc s₀ s) (Icc 0 (s - s₀)) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsc : Continuous (fun t : ℝ => s - t) := continuous_const.sub continuous_id
  have hMS : ∀ t ∈ Icc s₀ s, ‖T (s - t)‖ ≤ M := fun t ht => hM _ (hmaps ht)
  have hcomp : ∀ x, ContinuousOn (fun t => T (s - t) x) (Icc s₀ s) := fun x =>
    (hstrong x).comp hsc.continuousOn hmaps
  have hgcont : ContinuousOn (fun t => T (s - t) (u t)) (Icc s₀ s) := fun t ht =>
    strong_continuousWithinAt (φ := fun t => s - t) hMS (hcomp (u t) t ht) (hucont t ht)
  have hgderiv : ∀ t ∈ Ioo s₀ s, HasDerivAt (fun t => T (s - t) (u t)) (T (s - t) (f t)) t := by
    intro t ht
    have hτ1 : 0 < s - t := by linarith [ht.2]
    have hτ2 : s - t < s - s₀ := by linarith [ht.1]
    have hnhds : Icc 0 (s - s₀) ∈ 𝓝 (s - t) := Icc_mem_nhds hτ1 hτ2
    have hMev : ∀ᶠ σ in 𝓝 (s - t), ‖T σ‖ ≤ M := Filter.mem_of_superset hnhds fun σ hσ => hM σ hσ
    have hca : ContinuousAt (fun τ => T τ (B (u t) + f t)) (s - t) :=
      (hstrong _).continuousAt hnhds
    have h := strong_product_rule hMev hca (hgen t ht) (hu t ht)
    convert h using 1
    rw [map_add]
    abel
  have hint : IntervalIntegrable (fun t => T (s - t) (f t)) volume s₀ s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hss]
    exact fun t ht =>
      strong_continuousWithinAt (φ := fun t => s - t) hMS (hcomp (f t) t ht) (hf t ht)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hss hgcont hgderiv hint
  rw [hFTC, sub_self, hT0, ContinuousLinearMap.id_apply]
  abel

/-- **Eigenvectors.** If `T(0) = I`, `τ ↦ T(τ)v` is continuous on `[0, t]` and
`d/dτ T(τ)v = μT(τ)v` on `(0, t)`, then `T(t)v = e^{μt}v`. -/
theorem semigroup_eigen [CompleteSpace X] {T : ℝ → X →L[ℝ] X} {v : X} {μ t : ℝ} (ht : 0 ≤ t)
    (hT0 : T 0 = ContinuousLinearMap.id ℝ X) (hcont : ContinuousOn (fun σ => T σ v) (Icc 0 t))
    (hgen : ∀ σ ∈ Ioo 0 t, HasDerivAt (fun σ => T σ v) (μ • T σ v) σ) :
    T t v = Real.exp (μ * t) • v := by
  have hF : ∀ σ ∈ Ioo 0 t, HasDerivAt (fun σ => Real.exp (-(μ * σ)) • T σ v) 0 σ := by
    intro σ hσ
    have h1 : HasDerivAt (fun σ => Real.exp (-(μ * σ))) (Real.exp (-(μ * σ)) * -(μ * 1)) σ :=
      ((hasDerivAt_id' σ).const_mul μ).neg.exp
    convert h1.smul (hgen σ hσ) using 1
    module
  have hFc : ContinuousOn (fun σ => Real.exp (-(μ * σ)) • T σ v) (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).smul hcont
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hFc hF
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, mul_zero, neg_zero, Real.exp_zero, one_smul, hT0,
    ContinuousLinearMap.id_apply] at h
  have h2 : Real.exp (-(μ * t)) • T t v = v := sub_eq_zero.mp h.symm
  calc T t v = (Real.exp (μ * t) * Real.exp (-(μ * t))) • T t v := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (μ * t) • v := by rw [← smul_smul, h2]

/-- **The stable part.** If `x' = Bx + 𝔉`, the projection `P⁻` commutes with `B` along `x`, and
`T` satisfies the hypotheses of `voc_semigroup` along `P⁻x`, then
`P⁻x(s) = T(s - s₀)P⁻x(s₀) + ∫_{s₀}^s T(s - t)P⁻𝔉(t) dt`. -/
theorem voc_stable [CompleteSpace X] {T : ℝ → X →L[ℝ] X} {B : X → X} {Pm : X →L[ℝ] X} {x F : ℝ → X}
    {s₀ s M : ℝ} (hss : s₀ ≤ s) (hT0 : T 0 = ContinuousLinearMap.id ℝ X)
    (hM : ∀ τ ∈ Icc 0 (s - s₀), ‖T τ‖ ≤ M)
    (hstrong : ∀ y, ContinuousOn (fun τ => T τ y) (Icc 0 (s - s₀)))
    (hgen : ∀ t ∈ Ioo s₀ s,
      HasDerivAt (fun τ => T τ (Pm (x t))) (T (s - t) (B (Pm (x t)))) (s - t))
    (hx : ∀ t ∈ Icc s₀ s, HasDerivAt x (B (x t) + F t) t)
    (hcomm : ∀ t ∈ Icc s₀ s, Pm (B (x t)) = B (Pm (x t)))
    (hF : ContinuousOn F (Icc s₀ s)) :
    Pm (x s) = T (s - s₀) (Pm (x s₀)) + ∫ t in s₀..s, T (s - t) (Pm (F t)) := by
  refine voc_semigroup (u := fun t => Pm (x t)) (f := fun t => Pm (F t)) hss hT0 hM hstrong
    hgen (fun t ht => ?_) ?_ ((Pm.continuous.comp_continuousOn hF))
  · have h := Pm.hasFDerivAt.comp_hasDerivAt t (hx t (Ioo_subset_Icc_self ht))
    have e : Pm (B (x t) + F t) = B (Pm (x t)) + Pm (F t) := by
      rw [map_add, hcomm t (Ioo_subset_Icc_self ht)]
    rw [e] at h
    exact h
  · exact Pm.continuous.comp_continuousOn fun t ht => (hx t ht).continuousAt.continuousWithinAt

/-- **Proposition `fimiv7:representation` and equation `fimiv7:split`.** Let `x' = Bx + 𝔉` on
`[s₀, S]`, `ΨⱼB = λⱼΨⱼ` along `x`, `P⁻y = y - ΣⱼΨⱼ(y)Φⱼ` commuting with `B` along `x`, and `T`
as in `voc_stable` on `[s₀, s]`. Then for `s ∈ [s₀, S]`
`x(s) = T(s - s₀)P⁻x(s₀) + ∫_{s₀}^s T(s - t)P⁻𝔉(t)dt
  + Σⱼ[e^{-λⱼ(S-s)}Ψⱼ(x(S)) - ∫_s^S e^{λⱼ(s-t)}Ψⱼ(𝔉(t))dt]Φⱼ`. -/
theorem representation_full [CompleteSpace X] {ι : Type*} [Fintype ι] {T : ℝ → X →L[ℝ] X} {B : X → X}
    {Φ : ι → X} {Ψ : ι → X →L[ℝ] ℝ} {lam : ι → ℝ} {Pm : X →L[ℝ] X} {x F : ℝ → X}
    {s₀ s S M : ℝ} (hPm_apply : ∀ y, Pm y = y - ∑ j, Ψ j y • Φ j) (hs₀ : s₀ ≤ s) (hsS : s ≤ S) (hT0 : T 0 = ContinuousLinearMap.id ℝ X)
    (hM : ∀ τ ∈ Icc 0 (s - s₀), ‖T τ‖ ≤ M)
    (hstrong : ∀ y, ContinuousOn (fun τ => T τ y) (Icc 0 (s - s₀)))
    (hgen : ∀ t ∈ Ioo s₀ s, HasDerivAt (fun τ => T τ (x t - ∑ j, Ψ j (x t) • Φ j))
      (T (s - t) (B (x t - ∑ j, Ψ j (x t) • Φ j))) (s - t))
    (hx : ∀ t ∈ Icc s₀ S, HasDerivAt x (B (x t) + F t) t)
    (hΨ : ∀ j, ∀ t ∈ Icc s₀ S, Ψ j (B (x t)) = lam j * Ψ j (x t))
    (hcomm : ∀ t ∈ Icc s₀ s,
      B (x t) - ∑ j, Ψ j (B (x t)) • Φ j = B (x t - ∑ j, Ψ j (x t) • Φ j))
    (hF : ContinuousOn F (Icc s₀ S)) :
    x s = (T (s - s₀) (x s₀ - ∑ j, Ψ j (x s₀) • Φ j) +
        ∫ t in s₀..s, T (s - t) (F t - ∑ j, Ψ j (F t) • Φ j)) +
      ∑ j, (Real.exp (-(lam j * (S - s))) * Ψ j (x S) -
        ∫ t in s..S, Real.exp (lam j * (s - t)) * Ψ j (F t)) • Φ j := by
  have hIcc : Icc s₀ s ⊆ Icc s₀ S := Icc_subset_Icc le_rfl hsS
  have hstab := voc_stable (Pm := Pm) (x := x) (F := F) hs₀ hT0 hM hstrong
    (fun t ht => by rw [hPm_apply]; exact hgen t ht) (fun t ht => hx t (hIcc ht))
    (fun t ht => by rw [hPm_apply, hPm_apply]; exact hcomm t ht) (hF.mono hIcc)
  simp only [hPm_apply] at hstab
  have hunst : ∀ j, Ψ j (x s) = Real.exp (-(lam j * (S - s))) * Ψ j (x S) -
      ∫ t in s..S, Real.exp (lam j * (s - t)) * Ψ j (F t) := by
    intro j
    have hIcc' : Icc s S ⊆ Icc s₀ S := Icc_subset_Icc hs₀ le_rfl
    refine voc_backward (a := fun t => Ψ j (x t)) (f := fun t => Ψ j (F t)) hsS (fun t ht => ?_)
      ((Ψ j).continuous.comp_continuousOn (hF.mono hIcc'))
    have h := (Ψ j).hasFDerivAt.comp_hasDerivAt t (hx t (hIcc' ht))
    have e : Ψ j (B (x t) + F t) = lam j * Ψ j (x t) + Ψ j (F t) := by
      rw [map_add, hΨ j t (hIcc' ht)]
    rw [e] at h
    exact h
  rw [← hstab]
  simp only [hunst]
  abel

/-- **Proposition `ct17:causal` (i).** For a nonnegative integrable `g`, the causal integral is
not larger than the two-sided one: `∫_{s₀}^s g ≤ ∫_ℝ g`. -/
theorem causal_le_full {g : ℝ → ℝ} {s₀ s : ℝ} (hss : s₀ ≤ s) (hg : Integrable g)
    (hg0 : ∀ t, 0 ≤ g t) : ∫ t in s₀..s, g t ≤ ∫ t, g t := by
  rw [intervalIntegral.integral_of_le hss]
  exact setIntegral_le_integral hg (Eventually.of_forall hg0)

/-- **Proposition `ct17:causal` (ii).** If `B(φ - kF, k) = -a(φ - kF, k)` and
`B(-F, 1) = -P(-F, 1)` are realized by `T` (`T(τ)v = e^{μτ}v`), then the flow of
`(φ, 0) = (φ - kF, k) - k(-F, 1)` is `e^{-aτ}(φ - kF, k) - ke^{-Pτ}(-F, 1)`. -/
theorem impulse_semigroup {T : ℝ → X →L[ℝ] X} {v w : X} {a P k τ : ℝ}
    (hv : T τ v = Real.exp (-a * τ) • v) (hw : T τ w = Real.exp (-P * τ) • w) :
    T τ (v - k • w) = Real.exp (-a * τ) • v - (k * Real.exp (-P * τ)) • w := by
  rw [map_sub, map_smul, hv, hw, smul_smul]

/-- **Proposition `ct17:causal` (iii), equation `ct17:A8`.** If
`T(τ)P⁻r = ∫₀^∞ e^{-2aσ}T(τ + σ)P⁻y dσ` (`uc8:trick` with `λ_* = 2a`) for
`y = y₁ + jw`, and the pair column is invariant, `T(τ + σ)P⁻w = e^{-P(τ+σ)}w` (`(-F, 1)` is the
eigenvector for `-P`), then
`T(τ)P⁻r = ∫₀^∞ e^{-2aσ}T(τ + σ)P⁻y₁ dσ + (j e^{-Pτ}/(2a + P))w`. -/
theorem causal_A8_formula [CompleteSpace X] {T : ℝ → X →L[ℝ] X} {Pm : X →L[ℝ] X}
    {r y₁ w : X} {a P j τ : ℝ} (haP : 0 < 2 * a + P)
    (hrep : T τ (Pm r) =
      ∫ σ in Ioi 0, Real.exp (-(2 * a * σ)) • T (τ + σ) (Pm (y₁ + j • w)))
    (hw : ∀ σ ∈ Ioi (0 : ℝ), T (τ + σ) (Pm w) = Real.exp (-(P * (τ + σ))) • w)
    (hint₁ : IntegrableOn (fun σ => Real.exp (-(2 * a * σ)) • T (τ + σ) (Pm y₁)) (Ioi 0)) :
    T τ (Pm r) = (∫ σ in Ioi 0, Real.exp (-(2 * a * σ)) • T (τ + σ) (Pm y₁)) +
      (j * (Real.exp (-(P * τ)) / (2 * a + P))) • w := by
  have hsplit : ∀ σ ∈ Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • T (τ + σ) (Pm (y₁ + j • w)) =
      Real.exp (-(2 * a * σ)) • T (τ + σ) (Pm y₁) +
        (j * (Real.exp (-(2 * a * σ)) * Real.exp (-(P * (τ + σ))))) • w := by
    intro σ hσ
    rw [map_add, map_add, map_smul, map_smul, hw σ hσ, smul_add, smul_smul, smul_smul]
    congr 2
    ring
  have hscalar : IntegrableOn
      (fun σ => j * (Real.exp (-(2 * a * σ)) * Real.exp (-(P * (τ + σ))))) (Ioi 0) := by
    have heq : (fun σ => j * (Real.exp (-(2 * a * σ)) * Real.exp (-(P * (τ + σ))))) =
        fun σ => (j * Real.exp (-(P * τ))) * Real.exp (-(2 * a + P) * σ) := by
      funext σ
      have e : Real.exp (-(2 * a * σ)) * Real.exp (-(P * (τ + σ))) =
          Real.exp (-(P * τ)) * Real.exp (-(2 * a + P) * σ) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [e]
      ring
    rw [heq]
    exact (exp_neg_integrableOn_Ioi 0 haP).const_mul _
  rw [hrep, setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_add hint₁ (hscalar.smul_const w), integral_smul_const, integral_const_mul,
    causal_A8_integral haP]

end VOC

end ThermoBlowup
