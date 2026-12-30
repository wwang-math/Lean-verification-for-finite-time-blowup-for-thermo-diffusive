/-
Copyright (c) 2026. All rights reserved.

# The low native kernel: row energy and the Green identity

For the low native problem (`LowNative`, `LowGreen6.lean`):
* `low_row_energy`: the row `t ↦ G_z(η, t)` has `∫_{−Z}^∞ W₀|G_z(η, t)|²dt ≤ 36C_trℓ(η)` (the
  point-source energy read along a row, by transposition symmetry);
* `low_green_solution`: the exact Green identity for a strong solution with an arbitrary potential
  `W_c` and Robin coefficient `θ'`:
  `R(η) − ∫G_z(η, t)s(t)dt = ∫G_z(η, t)(W − W_c)R + (θ_c − θ')R(−Z)G_z(η, −Z)`.
Both are the generic `Problem` statements of `GreenIdent3.lean`, `GreenIdent7.lean` for the
low problem.
-/
import ThermoBlowup.LowGreen6
import ThermoBlowup.GreenIdent7

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.LowNative

/-- **The low row energy**: `∫_{−Z}^∞ W₀|G_z(η, t)|²dt ≤ 36C_trℓ(η)` for `η ∈ [−Z, H]`. -/
theorem low_row_energy {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {η : ℝ} (hη : -Z ≤ η)
    (hηH : η ≤ N.H) :
    IntegrableOn (fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2) (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 ≤ 36 * N.Ctr * ell0 N.h η := by
  set g : (N.prob Z).S.H := (((N.prob Z).green η : (N.prob Z).S.V) : (N.prob Z).S.H) with hgd
  have hgV : g ∈ (N.prob Z).S.V := ((N.prob Z).green η).2
  have hE := ((N.prob Z).green_energy hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) hη hηH).2.1
  rw [mE_prob] at hE
  have hae : (fun t => (N.robin Z).W₀ t * ‖(fn g : ℝ → ℂ) t‖ ^ 2) =ᵐ[(N.robin Z).μ₁]
      fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2 := by
    filter_upwards [fn_ae_rep hgV, ae_gt_L (S := N.robin Z)] with t h1 h2
    have h2' : -Z < t := h2
    have hk : ‖N.green Z η t‖ = ‖rep g t‖ := by
      rw [N.low_green_symm Z hη h2'.le]
      show ‖(N.prob Z).kernel t η‖ = _
      rw [Problem.kernel, Complex.norm_conj]
    have h1' : ‖(fn g : ℝ → ℂ) t‖ = ‖rep g t‖ := congrArg norm h1
    rw [hk]
    exact congrArg (fun r => N.W₀ t * r ^ 2) h1'
  have hint : Integrable (fun t => (N.robin Z).W₀ t * ‖(fn g : ℝ → ℂ) t‖ ^ 2) (N.robin Z).μ₁ := by
    have hsq : Integrable (fun t => ‖(fn g : ℝ → ℂ) t‖ ^ 2) (N.robin Z).μ₂ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have := (integrable_μ₂_iff _).mp hsq
    simpa only [smul_eq_mul] using this
  refine ⟨hint.congr hae, ?_⟩
  have hnorm := norm_sq_μ₂ (fn g)
  have e : ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 = ‖fn g‖ ^ 2 := by
    rw [hnorm]
    exact (integral_congr_ae hae).symm
  rw [e]
  have hdw := sq_nonneg ‖dw g‖
  have : (6 + 4 / N.ch) * ell0 N.h η / (1 / 6) ^ 2 = 36 * N.Ctr * ell0 N.h η := by
    unfold LowNative.Ctr; ring
  linarith

/-- **The Green identity for the low native kernel** (the Robin mismatch and the potential
difference). -/
theorem low_green_solution (N : LowNative) {Z : ℝ} {R DR Wc s : ℝ → ℂ} {θ' : ℂ}
    (hR2 : MemLp R 2 (N.robin Z).μ₂) (hDR2 : MemLp DR 2 (N.robin Z).μ₁)
    (hftc : ∀ t, -Z ≤ t → R t = R (-Z) + ∫ r in (-Z)..t, DR r)
    (hflux : ∀ t, -Z ≤ t → DR t = DR (-Z) + ∫ r in (-Z)..t, (Wc r * R r - s r))
    (hloc : ∀ t, -Z ≤ t → IntervalIntegrable (fun r => Wc r * R r - s r) volume (-Z) t)
    (hrobin : DR (-Z) = θ' * R (-Z)) (hs : MemLp s 2 (N.robin Z).μ₁)
    (hf : MemLp (fun t => (N.W t - Wc t) * R t) 2 (N.robin Z).μ₁) {η : ℝ} (hη : -Z ≤ η) :
    R η - ∫ t in Ioi (-Z), N.green Z η t * s t =
      (∫ t in Ioi (-Z), N.green Z η t * ((N.W t - Wc t) * R t)) +
        (N.θc - θ') * R (-Z) * N.green Z η (-Z) := by
  set p : (N.robin Z).H := trip (hDR2.toLp _) (hR2.toLp _) (R (-Z)) with hp
  have hrep : ∀ t, -Z ≤ t → rep p t = R t := by
    intro t ht
    rw [rep, hp, dw_mk, bv_mk, intervalIntegral_congr_μ₁ hDR2.coeFn_toLp le_rfl ht]
    exact (hftc t ht).symm
  have hpV : p ∈ (N.robin Z).V := by
    refine mem_V_of_ae ?_
    have h1 : ((fn p : Lp ℂ 2 (N.robin Z).μ₂) : ℝ → ℂ) =ᵐ[(N.robin Z).μ₁] R := by
      rw [hp, fn_mk]; exact μ₁_ac.ae_le hR2.coeFn_toLp
    filter_upwards [h1, ae_gt_L (S := N.robin Z)] with t ht1 ht3
    rw [ht1, hrep t ht3.le]
  set f : ℝ → ℂ := fun t => s t + (N.W t - Wc t) * R t with hfd
  have hfL : MemLp f 2 (N.robin Z).μ₁ := hs.add hf
  have hint_eq : ∀ t, -Z ≤ t →
      ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - f r) = ∫ r in (-Z)..t, (Wc r * R r - s r) :=
    fun t ht => intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le ht] at hr
      rw [hrep r hr.1]
      show N.W r * R r - (s r + (N.W r - Wc r) * R r) = Wc r * R r - s r
      ring
  have hw := weak_of_strong_robin (N.prob Z) hpV (Dp := DR) (f := f) (θ' := θ')
    hDR2.coeFn_toLp
    (fun t ht => by
      show DR t = DR (-Z) + ∫ r in (-Z)..t, ((N.prob Z).W r * rep p r - f r)
      rw [hint_eq t ht]; exact hflux t ht)
    (fun t ht => by
      refine (hloc t ht).congr (fun r hr => ?_)
      rw [uIoc_of_le ht] at hr
      show Wc r * R r - s r = (N.prob Z).W r * rep p r - f r
      rw [hrep r hr.1.le]
      show Wc r * R r - s r = N.W r * R r - (s r + (N.W r - Wc r) * R r)
      ring)
    hrobin hfL
  have hk := kernel_rep_gen (N.prob Z) (p := p) (f := f)
    (c₁ := 0) (c₂ := ((N.prob Z).θ - θ') * @bv (N.prob Z).S p) (y₀ := (N.prob Z).S.L) le_rfl
    (fun v hv => by rw [hw v hv]; ring) hη hpV
  have hrep' : @rep (N.prob Z).S p η = R η := hrep η hη
  rw [hrep'] at hk
  have hbv : @bv (N.prob Z).S p = R (-Z) := rfl
  have hrow := memLp_kernel_row (N.prob Z) hη
  have i1 : Integrable (fun t => (N.prob Z).kernel η t * s t) (N.prob Z).S.μ₁ :=
    hrow.integrable_mul hs
  have i2 : Integrable (fun t => (N.prob Z).kernel η t * ((N.W t - Wc t) * R t))
      (N.prob Z).S.μ₁ := hrow.integrable_mul hf
  have hsplit : ∫ t, (N.prob Z).kernel η t * f t ∂(N.prob Z).S.μ₁ =
      (∫ t, (N.prob Z).kernel η t * s t ∂(N.prob Z).S.μ₁) +
        ∫ t, (N.prob Z).kernel η t * ((N.W t - Wc t) * R t) ∂(N.prob Z).S.μ₁ := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hfd]; ring
  rw [hsplit] at hk
  change R η - ∫ t, (N.prob Z).kernel η t * s t ∂(N.prob Z).S.μ₁ =
    (∫ t, (N.prob Z).kernel η t * ((N.W t - Wc t) * R t) ∂(N.prob Z).S.μ₁) +
      ((N.prob Z).θ - θ') * R (-Z) * (N.prob Z).kernel η (N.prob Z).S.L
  rw [hk, hbv]
  ring

end ThermoBlowup.GreenIdent
