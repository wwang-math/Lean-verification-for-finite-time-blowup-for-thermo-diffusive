/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `fimiv7:pinderivative`: the parameter derivative of the compact pin

`I_ω(U) = ∫₀^∞ω(c₀ + P(x − 1))U_v(x)dx` for a `C¹` weight `ω` supported in `(−1, 1)`, and
`ℓU = I_ω(U)/I_ω(F_a)`.  For an input `U` with `U_v` continuous on the pin
`|c₀ + P(x − 1)| ≤ 1`, the function `β ↦ P_βℓ_βU` is differentiable and
`|(Pℓ)˙U| ≤ N(a)P^θ sup_pin|U_v|`, where `(Pℓ)˙U = β∂_β[P_βℓ_βU]` at fixed `U`:

* `fimiv7_pinderivative_general`: for a general differentiable scale and a general differentiable
  temperature column on the pin, under `|I_ω(F_a)| ≥ |d₀|/2` and `sup_pin|Ḟ_{a,v}| ≤ NP^{1+θ}`;
* `fimiv7_pinderivative_family`: for the constructed family with `θ = 0` and no further
  hypothesis (the derivative of the normalization `ℓ_rawF_a` is bounded by
  `Wave2.pinNormDenom_hasDerivAt_family`), together with `|I_ω(F_a)| ≥ |d₀|/2`.

Since `ω` is supported in the open interval, for parameters near `β` the kernel lives on the pin of
the parameter `β` (`pin_integral_localize`), so no property of `U_v` outside the pin is used.
-/
import ThermoBlowup.DynStmt2
import ThermoBlowup.PinIntegral
import ThermoBlowup.FimiPin
import ThermoBlowup.Wave2_W2
import ThermoBlowup.DynColdDepth

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.PinDer

/-! ### The pin window -/

/-- A function supported in `(-1, 1)` vanishes on a neighbourhood of `{|η| ≥ 1}`. -/
lemma tsupport_gap {ω : ℝ → ℝ} (h : tsupport ω ⊆ Ioo (-1) 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ η, 1 - δ ≤ |η| → ω η = 0 := by
  have hK : IsCompact (tsupport ω) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ω) ((Metric.isBounded_Ioo _ _).subset h)
  rcases (tsupport ω).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, le_rfl, fun η _ => ?_⟩
    by_contra hη
    have : η ∈ tsupport ω := subset_tsupport ω hη
    rw [he] at this
    exact this
  · obtain ⟨η₀, hη₀, hmax⟩ := hK.exists_isMaxOn hne continuous_abs.continuousOn
    have h1 : |η₀| < 1 := abs_lt.mpr (h hη₀)
    refine ⟨(1 - |η₀|) / 2, by linarith, by linarith [abs_nonneg η₀], fun η hη => ?_⟩
    by_contra hη'
    have h2 : |η| ≤ |η₀| := hmax (subset_tsupport ω hη')
    linarith

/-- If the kernel at the scale `q` near `p` does not vanish at `x`, then `x` lies in the pin of the
scale `p`. -/
lemma pin_window {c₀ p q δ x : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hq : |q - p| ≤ δ * p / (2 * (1 + |c₀|))) (hx : |c₀ + q * (x - 1)| < 1 - δ) :
    |c₀ + p * (x - 1)| ≤ 1 := by
  have hc : 0 ≤ |c₀| := abs_nonneg _
  have hc1 : 0 < 2 * (1 + |c₀|) := by linarith
  have h1 : δ * p / (2 * (1 + |c₀|)) ≤ p / 2 := by
    rw [div_le_div_iff₀ hc1 (by norm_num)]
    have h2 : δ * p ≤ 1 * p := mul_le_mul_of_nonneg_right hδ1 hp.le
    have h3 : 0 ≤ p * |c₀| := mul_nonneg hp.le hc
    linarith
  have hq2 : p / 2 ≤ q := by linarith [(abs_le.mp (hq.trans h1)).1]
  have hq0 : 0 < q := by linarith
  have h2 : |q * (x - 1)| ≤ 1 + |c₀| := by
    have e : q * (x - 1) = (c₀ + q * (x - 1)) - c₀ := by ring
    rw [e]
    linarith [abs_sub (c₀ + q * (x - 1)) c₀]
  have h3 : p / 2 * |x - 1| ≤ 1 + |c₀| := by
    rw [abs_mul, abs_of_pos hq0] at h2
    exact (mul_le_mul_of_nonneg_right hq2 (abs_nonneg _)).trans h2
  have h4 : |(p - q) * (x - 1)| ≤ δ := by
    rw [abs_mul, abs_sub_comm p q]
    have h5 : |q - p| * |x - 1| ≤ δ * p / (2 * (1 + |c₀|)) * |x - 1| :=
      mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    have h6 : δ * p / (2 * (1 + |c₀|)) * |x - 1| = δ / (1 + |c₀|) * (p / 2 * |x - 1|) := by
      field_simp
    have h7 : δ / (1 + |c₀|) * (p / 2 * |x - 1|) ≤ δ / (1 + |c₀|) * (1 + |c₀|) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h8 : δ / (1 + |c₀|) * (1 + |c₀|) = δ := by field_simp
    linarith
  have e : c₀ + p * (x - 1) = (c₀ + q * (x - 1)) + (p - q) * (x - 1) := by ring
  rw [e]
  linarith [abs_add_le (c₀ + q * (x - 1)) ((p - q) * (x - 1))]

/-- The pin of the scale `p` is the interval `[1 + (-1 - c₀)/p, 1 + (1 - c₀)/p]`. -/
lemma mem_pin_iff {c₀ p x : ℝ} (hp : 0 < p) :
    |c₀ + p * (x - 1)| ≤ 1 ↔ x ∈ Icc (1 + (-1 - c₀) / p) (1 + (1 - c₀) / p) := by
  rw [abs_le, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (-1 - c₀) / p ≤ x - 1 := by rw [div_le_iff₀ hp]; linarith
      linarith
    · have : x - 1 ≤ (1 - c₀) / p := by rw [le_div_iff₀ hp]; linarith
      linarith
  · rintro ⟨h1, h2⟩
    have h1' : (-1 - c₀) / p ≤ x - 1 := by linarith
    have h2' : x - 1 ≤ (1 - c₀) / p := by linarith
    rw [div_le_iff₀ hp] at h1'
    rw [le_div_iff₀ hp] at h2'
    constructor <;> linarith

lemma pin_endpoints_le {c₀ p : ℝ} (hp : 0 < p) :
    1 + (-1 - c₀) / p ≤ 1 + (1 - c₀) / p := by
  have := div_le_div_of_nonneg_right (by linarith : -1 - c₀ ≤ 1 - c₀) hp.le
  linarith

/-- For a scale `q` near `p` the pin integral over the half-line is the integral over the pin of
the scale `p`. -/
lemma pin_integral_localize {ω : ℝ → ℝ} {c₀ p q δ : ℝ} (hp : 1 + |c₀| < p) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hω : ∀ η, 1 - δ ≤ |η| → ω η = 0)
    (hq : |q - p| ≤ δ * p / (2 * (1 + |c₀|))) (V : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), ω (c₀ + q * (x - 1)) * V x =
      ∫ x in (1 + (-1 - c₀) / p)..(1 + (1 - c₀) / p), ω (c₀ + q * (x - 1)) * V x := by
  have hc : 0 ≤ |c₀| := abs_nonneg _
  have hp0 : 0 < p := by linarith
  have hle := pin_endpoints_le (c₀ := c₀) hp0
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi ?_ ?_
  · intro x hx
    have h1 : -1 < (-1 - c₀) / p := by
      rw [lt_div_iff₀ hp0]
      linarith [neg_abs_le c₀, le_abs_self c₀]
    show 0 < x
    linarith [hx.1]
  · intro x hx
    have hx2 : ¬ |c₀ + p * (x - 1)| ≤ 1 := fun h => hx.2 ((mem_pin_iff hp0).mp h)
    have h1 : 1 - δ ≤ |c₀ + q * (x - 1)| := by
      by_contra h
      rw [not_le] at h
      exact hx2 (pin_window hp0 hδ hδ1 hq h)
    rw [hω _ h1, zero_mul]

/-- A bound for an integral over the pin: `|∫_pin g| ≤ (2/p)K` for `|g| ≤ K` there. -/
lemma pin_integral_bound {c₀ p K : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg : ∀ x, |c₀ + p * (x - 1)| ≤ 1 → |g x| ≤ K) :
    |∫ x in (1 + (-1 - c₀) / p)..(1 + (1 - c₀) / p), g x| ≤ 2 / p * K := by
  have hle := pin_endpoints_le (c₀ := c₀) hp
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 + (-1 - c₀) / p)
    (b := 1 + (1 - c₀) / p) (f := g) (C := K) (fun x hx => by
      rw [uIoc_of_le hle] at hx
      rw [Real.norm_eq_abs]
      exact hg x ((mem_pin_iff hp).mpr ⟨hx.1.le, hx.2⟩))
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [abs_of_nonneg (by linarith)]
  field_simp
  ring

/-- On the pin `|x - 1| ≤ (1 + |c₀|)/p`. -/
lemma pin_abs_sub_one {c₀ p x : ℝ} (hp : 0 < p) (hx : |c₀ + p * (x - 1)| ≤ 1) :
    |x - 1| ≤ (1 + |c₀|) / p := by
  rw [le_div_iff₀ hp]
  have e : (x - 1) * p = (c₀ + p * (x - 1)) - c₀ := by ring
  have h : |x - 1| * p = |(x - 1) * p| := by rw [abs_mul, abs_of_pos hp]
  rw [h, e]
  linarith [abs_sub (c₀ + p * (x - 1)) c₀]

/-! ### The derivative of the pin integral of a fixed input -/

/-- **The pin integral of a fixed input is differentiable in the parameter** for an input that is
continuous on the pin, with `β∂_βI_ω(U) = ∫ω'(ζ)Ṗ(x - 1)U_v dx` and
`|İ_ω(U)| ≤ (C/P) sup_pin|U_v|`. -/
theorem pin_integral_hasDerivAt {ω ω' : ℝ → ℝ} {c₀ Mω' : ℝ} (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hω'c : Continuous ω') (hω'b : ∀ η, |ω' η| ≤ Mω') (hωs : tsupport ω ⊆ Ioo (-1) 1)
    {P Pd : ℝ → ℝ} {β ε KP CP : ℝ} (hε : 0 < ε)
    (hP : ∀ t ∈ Metric.ball β ε, HasDerivAt P (Pd t) t ∧ |Pd t| ≤ KP)
    (hPb : 1 + |c₀| < P β) (hPd : |β * Pd β| ≤ CP * P β) {v : ℝ → ℝ}
    (hv : ContinuousOn v {x | |c₀ + P β * (x - 1)| ≤ 1}) :
    ∃ D : ℝ, HasDerivAt (fun t => ∫ x in Ioi (0 : ℝ), ω (c₀ + P t * (x - 1)) * v x) D β ∧
      ∀ S : ℝ, (∀ x, |c₀ + P β * (x - 1)| ≤ 1 → |v x| ≤ S) →
        |β * D| ≤ 2 / P β * (Mω' * (CP * (1 + |c₀|)) * S) := by
  obtain ⟨δ, hδ, hδ1, hω0⟩ := tsupport_gap hωs
  have hc : 0 ≤ |c₀| := abs_nonneg _
  have hp0 : 0 < P β := by linarith
  have hle := pin_endpoints_le (c₀ := c₀) hp0
  have hpin : {x | |c₀ + P β * (x - 1)| ≤ 1} =
      Icc (1 + (-1 - c₀) / P β) (1 + (1 - c₀) / P β) := by
    ext x; exact mem_pin_iff hp0
  have hvI : IntervalIntegrable v volume (1 + (-1 - c₀) / P β) (1 + (1 - c₀) / P β) := by
    rw [hpin] at hv
    exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hle]; exact hv)
  have hder := pin_raw_deriv (ω := ω) (ω' := ω') (Pb := P) (Pbd := Pd) (U := v) (c₀ := c₀) (s := β)
    (Cω := Mω') (CP := KP) hε hωd hω'c hω'b (fun t ht => (hP t ht).1) (fun t ht => (hP t ht).2)
    hvI hp0.ne'
  refine ⟨_, hder.congr_of_eventuallyEq ?_, fun S hS => ?_⟩
  · -- localization near `β`
    have hcont : ContinuousAt P β := (hP β (Metric.mem_ball_self hε)).1.continuousAt
    have hr : 0 < δ * P β / (2 * (1 + |c₀|)) := by positivity
    have hnear : ∀ᶠ t in 𝓝 β, |P t - P β| < δ * P β / (2 * (1 + |c₀|)) := by
      have := hcont (Metric.ball_mem_nhds (P β) hr)
      filter_upwards [this] with t ht
      rw [← Real.dist_eq]; exact ht
    filter_upwards [hnear] with t ht
    exact pin_integral_localize hPb hδ hδ1 hω0 ht.le v
  · -- the bound
    have hS0 : 0 ≤ S := by
      have h1 : |c₀ + P β * ((1 - c₀ / P β) - 1)| ≤ 1 := by
        have e : c₀ + P β * ((1 - c₀ / P β) - 1) = 0 := by field_simp; ring
        rw [e, abs_zero]; norm_num
      exact (abs_nonneg _).trans (hS _ h1)
    have hMω : 0 ≤ Mω' := (abs_nonneg _).trans (hω'b 0)
    have hCP : 0 ≤ CP := by
      by_contra h
      rw [not_le] at h
      have := mul_neg_of_neg_of_pos h hp0
      linarith [abs_nonneg (β * Pd β)]
    rw [← intervalIntegral.integral_const_mul]
    refine pin_integral_bound hp0 fun x hx => ?_
    have h1 := pin_abs_sub_one hp0 hx
    have e : β * (Pd β / P β * (c₀ + P β * (x - 1) - c₀) * ω' (c₀ + P β * (x - 1)) * v x) =
        ω' (c₀ + P β * (x - 1)) * ((β * Pd β) * (x - 1)) * v x := by
      field_simp
      ring
    rw [e, abs_mul, abs_mul]
    have h2 : |β * Pd β * (x - 1)| ≤ CP * (1 + |c₀|) := by
      rw [abs_mul]
      calc |β * Pd β| * |x - 1| ≤ CP * P β * ((1 + |c₀|) / P β) :=
            mul_le_mul hPd h1 (abs_nonneg _) (mul_nonneg hCP hp0.le)
        _ = CP * (1 + |c₀|) := by field_simp
    exact mul_le_mul (mul_le_mul (hω'b _) h2 (abs_nonneg _) hMω) (hS x hx) (abs_nonneg _)
      (mul_nonneg hMω (mul_nonneg hCP (by linarith)))

/-! ### The derivative of the pin integral of a moving column -/

/-- **The pin integral of a column `G_t` depending on the parameter**: if on the pin of the scale
`P(β)` the column is differentiable in the parameter near `β` with a locally bounded derivative,
then `I_ω(G)˙ = ∫{ω'(ζ)Ṗ(x - 1)G + ω(ζ)Ġ}dx` and
`|İ_ω(G)| ≤ (C/P) sup_pin|G| + (C/P) sup_pin|Ġ|`. -/
theorem pin_integral_column_hasDerivAt {ω ω' : ℝ → ℝ} {c₀ Mω Mω' : ℝ}
    (hωd : ∀ η, HasDerivAt ω (ω' η) η) (hω'c : Continuous ω') (hωb : ∀ η, |ω η| ≤ Mω)
    (hω'b : ∀ η, |ω' η| ≤ Mω') (hωs : tsupport ω ⊆ Ioo (-1) 1)
    {P Pd : ℝ → ℝ} {G Gd : ℝ → ℝ → ℝ} {β ε KP KG KG' CP : ℝ} (hε : 0 < ε)
    (hP : ∀ t ∈ Metric.ball β ε, HasDerivAt P (Pd t) t ∧ |Pd t| ≤ KP)
    (hPb : 1 + |c₀| < P β) (hPd : |β * Pd β| ≤ CP * P β)
    (hG : ∀ t ∈ Metric.ball β ε, ∀ x, |c₀ + P β * (x - 1)| ≤ 1 →
      HasDerivAt (fun t' => G t' x) (Gd t x) t ∧ |Gd t x| ≤ KG' ∧ |G t x| ≤ KG)
    (hGc : ∀ t ∈ Metric.ball β ε, ContinuousOn (G t) {x | |c₀ + P β * (x - 1)| ≤ 1})
    (hGdc : ContinuousOn (Gd β) {x | |c₀ + P β * (x - 1)| ≤ 1}) :
    ∃ D : ℝ, HasDerivAt (fun t => ∫ x in Ioi (0 : ℝ), ω (c₀ + P t * (x - 1)) * G t x) D β ∧
      ∀ S S' : ℝ, (∀ x, |c₀ + P β * (x - 1)| ≤ 1 → |G β x| ≤ S) →
        (∀ x, |c₀ + P β * (x - 1)| ≤ 1 → |β * Gd β x| ≤ S') →
        |β * D| ≤ 2 / P β * (Mω' * (CP * (1 + |c₀|)) * S + Mω * S') := by
  obtain ⟨δ, hδ, hδ1, hω0⟩ := tsupport_gap hωs
  have hωc : Continuous ω := continuous_iff_continuousAt.2 fun ζ => (hωd ζ).continuousAt
  have hc : 0 ≤ |c₀| := abs_nonneg _
  have hp0 : 0 < P β := by linarith
  have hle := pin_endpoints_le (c₀ := c₀) hp0
  have hβb : β ∈ Metric.ball β ε := Metric.mem_ball_self hε
  have hpin : {x | |c₀ + P β * (x - 1)| ≤ 1} =
      Icc (1 + (-1 - c₀) / P β) (1 + (1 - c₀) / P β) := by
    ext x; exact mem_pin_iff hp0
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 + (-1 - c₀) / P β := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 + (1 - c₀) / P β := ⟨_, rfl⟩
  rw [← hα, ← hb] at hle hpin
  have hmem : ∀ x ∈ Icc α b, |c₀ + P β * (x - 1)| ≤ 1 := fun x hx => by
    have : x ∈ {x | |c₀ + P β * (x - 1)| ≤ 1} := by rw [hpin]; exact hx
    exact this
  have hx1 : ∀ x ∈ Icc α b, |x - 1| ≤ (1 + |c₀|) / P β := fun x hx =>
    pin_abs_sub_one hp0 (hmem x hx)
  have hMω : 0 ≤ Mω := (abs_nonneg _).trans (hωb 0)
  have hMω' : 0 ≤ Mω' := (abs_nonneg _).trans (hω'b 0)
  have hcen : |c₀ + P β * ((1 - c₀ / P β) - 1)| ≤ 1 := by
    have e : c₀ + P β * ((1 - c₀ / P β) - 1) = 0 := by field_simp; ring
    rw [e, abs_zero]; norm_num
  have hKP : 0 ≤ KP := (abs_nonneg _).trans (hP β hβb).2
  have hKG : 0 ≤ KG := (abs_nonneg _).trans (hG β hβb _ hcen).2.2
  have hKG' : 0 ≤ KG' := (abs_nonneg _).trans (hG β hβb _ hcen).2.1
  have hkerc : ∀ t : ℝ, Continuous fun x : ℝ => ω (c₀ + P t * (x - 1)) := fun t =>
    hωc.comp (by fun_prop)
  have hkerc' : ∀ t : ℝ, Continuous fun x : ℝ => ω' (c₀ + P t * (x - 1)) := fun t =>
    hω'c.comp (by fun_prop)
  have hcontF : ∀ t ∈ Metric.ball β ε,
      ContinuousOn (fun x => ω (c₀ + P t * (x - 1)) * G t x) (Icc α b) := by
    intro t ht
    have h1 := hGc t ht
    rw [hpin] at h1
    exact (hkerc t).continuousOn.mul h1
  have hGdc' : ContinuousOn (Gd β) (Icc α b) := by rwa [hpin] at hGdc
  have hGcβ : ContinuousOn (G β) (Icc α b) := by
    have h1 := hGc β hβb
    rwa [hpin] at h1
  -- differentiation under the integral over the fixed pin
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc α b)) (s := Metric.ball β ε)
    (F := fun t x => ω (c₀ + P t * (x - 1)) * G t x)
    (F' := fun t x => ω' (c₀ + P t * (x - 1)) * (Pd t * (x - 1)) * G t x +
      ω (c₀ + P t * (x - 1)) * Gd t x)
    (x₀ := β) (bound := fun _ => Mω' * (KP * ((1 + |c₀|) / P β)) * KG + Mω * KG')
    (Metric.ball_mem_nhds β hε)
    (by
      filter_upwards [Metric.ball_mem_nhds β hε] with t ht
      exact (hcontF t ht).aestronglyMeasurable measurableSet_Icc)
    ((hcontF β hβb).integrableOn_Icc)
    ((((hkerc' β).continuousOn.mul (by fun_prop)).mul hGcβ).add
      ((hkerc β).continuousOn.mul hGdc') |>.aestronglyMeasurable measurableSet_Icc)
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun x hx t ht => ?_
      obtain ⟨-, h2, h3⟩ := hG t ht x (hmem x hx)
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hω'b _) (mul_le_mul (hP t ht).2 (hx1 x hx) (abs_nonneg _) hKP)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMω') h3 (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        exact mul_le_mul (hωb _) h2 (abs_nonneg _) hMω)
    (integrable_const _)
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun x hx t ht => ?_
      have h1 : HasDerivAt (fun t => c₀ + P t * (x - 1)) (Pd t * (x - 1)) t :=
        ((hP t ht).1.mul_const (x - 1)).const_add c₀
      have h2 : HasDerivAt (fun t => ω (c₀ + P t * (x - 1)))
          (ω' (c₀ + P t * (x - 1)) * (Pd t * (x - 1))) t :=
        HasDerivAt.comp (h₂ := ω) t (hωd _) h1
      exact h2.mul (hG t ht x (hmem x hx)).1)).2
  refine ⟨_, hder.congr_of_eventuallyEq ?_, fun S S' hS hS' => ?_⟩
  · have hcont : ContinuousAt P β := (hP β hβb).1.continuousAt
    have hr : 0 < δ * P β / (2 * (1 + |c₀|)) := by positivity
    have hnear : ∀ᶠ t in 𝓝 β, |P t - P β| < δ * P β / (2 * (1 + |c₀|)) := by
      have := hcont (Metric.ball_mem_nhds (P β) hr)
      filter_upwards [this] with t ht
      rw [← Real.dist_eq]; exact ht
    filter_upwards [hnear] with t ht
    have h1 := pin_integral_localize hPb hδ hδ1 hω0 ht.le (G t)
    rw [← hα, ← hb, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc] at h1
    exact h1
  · have hCP : 0 ≤ CP := by
      by_contra h
      rw [not_le] at h
      have := mul_neg_of_neg_of_pos h hp0
      linarith [abs_nonneg (β * Pd β)]
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS _ hcen)
    have hS'0 : 0 ≤ S' := (abs_nonneg _).trans (hS' _ hcen)
    rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      hα, hb]
    refine pin_integral_bound hp0 fun x hx => ?_
    have h1 := pin_abs_sub_one hp0 hx
    have e : β * (ω' (c₀ + P β * (x - 1)) * (Pd β * (x - 1)) * G β x +
        ω (c₀ + P β * (x - 1)) * Gd β x) =
        ω' (c₀ + P β * (x - 1)) * ((β * Pd β) * (x - 1)) * G β x +
          ω (c₀ + P β * (x - 1)) * (β * Gd β x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have h2 : |β * Pd β * (x - 1)| ≤ CP * (1 + |c₀|) := by
        rw [abs_mul]
        calc |β * Pd β| * |x - 1| ≤ CP * P β * ((1 + |c₀|) / P β) :=
              mul_le_mul hPd h1 (abs_nonneg _) (mul_nonneg hCP hp0.le)
          _ = CP * (1 + |c₀|) := by field_simp
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hω'b _) h2 (abs_nonneg _) hMω') (hS x hx) (abs_nonneg _)
        (mul_nonneg hMω' (mul_nonneg hCP (by linarith)))
    · rw [abs_mul]
      exact mul_le_mul (hωb _) (hS' x hx) (abs_nonneg _) hMω

/-! ### Lemma `fimiv7:pinderivative` for a general differentiable column -/

/-- The three-term bound of the quotient rule: if `|I| ≤ (2/p)A`, `|İ| ≤ (2/p)A'`,
`|J̇| ≤ B`, `1/|J| ≤ κ`, `|ṗ| ≤ C_Pp`, then
`|(pI/J)˙| ≤ 2C_PAκ + 2A'κ + 2ABκ²`. -/
lemma quotient_three_terms {p pd I Id J Jd A A' B κ CP : ℝ} (hp : 0 < p) (hJ : J ≠ 0)
    (hI : |I| ≤ 2 / p * A) (hId : |Id| ≤ 2 / p * A') (hJd : |Jd| ≤ B) (hκ : |J|⁻¹ ≤ κ)
    (hpd : |pd| ≤ CP * p) :
    |pd * (I / J) + p * ((Id * J - I * Jd) / J ^ 2)| ≤
      2 * CP * A * κ + 2 * A' * κ + 2 * A * B * κ ^ 2 := by
  have hJ0 : 0 < |J| := abs_pos.mpr hJ
  have hκ0 : 0 ≤ κ := (inv_nonneg.mpr hJ0.le).trans hκ
  have hA : 0 ≤ 2 / p * A := (abs_nonneg _).trans hI
  have hA' : 0 ≤ 2 / p * A' := (abs_nonneg _).trans hId
  have hB : 0 ≤ B := (abs_nonneg _).trans hJd
  have e : pd * (I / J) + p * ((Id * J - I * Jd) / J ^ 2) =
      pd * I * J⁻¹ + p * Id * J⁻¹ + -(p * I * Jd * (J⁻¹ * J⁻¹)) := by
    field_simp
    ring
  rw [e]
  have t1 : |pd * I * J⁻¹| ≤ 2 * CP * A * κ := by
    rw [abs_mul, abs_mul, abs_inv]
    calc |pd| * |I| * |J|⁻¹ ≤ CP * p * (2 / p * A) * κ :=
          mul_le_mul (mul_le_mul hpd hI (abs_nonneg _) ((abs_nonneg _).trans hpd)) hκ
            (inv_nonneg.mpr hJ0.le) (mul_nonneg ((abs_nonneg _).trans hpd) hA)
      _ = 2 * CP * A * κ := by field_simp
  have t2 : |p * Id * J⁻¹| ≤ 2 * A' * κ := by
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos hp]
    calc p * |Id| * |J|⁻¹ ≤ p * (2 / p * A') * κ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hId hp.le) hκ (inv_nonneg.mpr hJ0.le)
            (mul_nonneg hp.le hA')
      _ = 2 * A' * κ := by field_simp
  have t3 : |-(p * I * Jd * (J⁻¹ * J⁻¹))| ≤ 2 * A * B * κ ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hp]
    calc p * |I| * |Jd| * (|J|⁻¹ * |J|⁻¹) ≤ p * (2 / p * A) * B * (κ * κ) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hI hp.le) hJd (abs_nonneg _)
            (mul_nonneg hp.le hA)) (mul_le_mul hκ hκ (inv_nonneg.mpr hJ0.le) hκ0)
            (mul_nonneg (inv_nonneg.mpr hJ0.le) (inv_nonneg.mpr hJ0.le))
            (mul_nonneg (mul_nonneg hp.le hA) hB)
      _ = 2 * A * B * κ ^ 2 := by field_simp
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le (pd * I * J⁻¹) (p * Id * J⁻¹)
  linarith

/-- **Lemma `fimiv7:pinderivative`, the conditional assertion**, for a general scale `P` and a
general temperature column `G_t = (F_{a,t})_v` that are differentiable in the parameter near `β`
on the pin `|c₀ + P(β)(x - 1)| ≤ 1`: if `|Ṗ| ≤ C_PP`, `|G| ≤ C_FP`, `|I_ω(G)| ≥ d/2` and
`sup_pin|Ġ| ≤ NP^{1+θ}`, `θ ≥ 0`, then for every input `U` with `U_v` continuous on the pin the
function `t ↦ P_tℓ_tU = P_tI_ω(U)/I_ω(G_t)` is differentiable at `β`, with
`|(Pℓ)˙U| ≤ C(1 + N)P^θ sup_pin|U_v|`, `C` depending only on `ω, c₀, C_P, C_F, d`. -/
theorem fimiv7_pinderivative_general {ω ω' : ℝ → ℝ} {c₀ Mω Mω' : ℝ}
    (hωd : ∀ η, HasDerivAt ω (ω' η) η) (hω'c : Continuous ω') (hωb : ∀ η, |ω η| ≤ Mω)
    (hω'b : ∀ η, |ω' η| ≤ Mω') (hωs : tsupport ω ⊆ Ioo (-1) 1)
    {P Pd : ℝ → ℝ} {G Gd : ℝ → ℝ → ℝ} {β ε KP KG KG' CP CF N θ d : ℝ} (hε : 0 < ε)
    (hP : ∀ t ∈ Metric.ball β ε, HasDerivAt P (Pd t) t ∧ |Pd t| ≤ KP)
    (hPb : 1 + |c₀| < P β) (hPd : |β * Pd β| ≤ CP * P β)
    (hG : ∀ t ∈ Metric.ball β ε, ∀ x, |c₀ + P β * (x - 1)| ≤ 1 →
      HasDerivAt (fun t' => G t' x) (Gd t x) t ∧ |Gd t x| ≤ KG' ∧ |G t x| ≤ KG)
    (hGc : ∀ t ∈ Metric.ball β ε, ContinuousOn (G t) {x | |c₀ + P β * (x - 1)| ≤ 1})
    (hGdc : ContinuousOn (Gd β) {x | |c₀ + P β * (x - 1)| ≤ 1})
    (hθ : 0 ≤ θ) (hd : 0 < d)
    (hI : d / 2 ≤ |∫ x in Ioi (0 : ℝ), ω (c₀ + P β * (x - 1)) * G β x|)
    (hGb : ∀ x, |c₀ + P β * (x - 1)| ≤ 1 → |G β x| ≤ CF * P β)
    (hGdb : ∀ x, |c₀ + P β * (x - 1)| ≤ 1 → |β * Gd β x| ≤ N * P β ^ (1 + θ))
    {v : ℝ → ℝ} (hv : ContinuousOn v {x | |c₀ + P β * (x - 1)| ≤ 1}) :
    ∃ D : ℝ, HasDerivAt (fun t => P t * ((∫ x in Ioi (0 : ℝ), ω (c₀ + P t * (x - 1)) * v x) /
        ∫ x in Ioi (0 : ℝ), ω (c₀ + P t * (x - 1)) * G t x)) D β ∧
      ∀ S : ℝ, (∀ x, |c₀ + P β * (x - 1)| ≤ 1 → |v x| ≤ S) →
        |β * D| ≤ (4 * CP * Mω / d + 4 * (Mω' * (CP * (1 + |c₀|))) / d +
          16 * Mω * (Mω' * (CP * (1 + |c₀|)) * CF + Mω * N) / d ^ 2) * P β ^ θ * S := by
  have hc : 0 ≤ |c₀| := abs_nonneg _
  have hP1 : 1 ≤ P β := by linarith
  have hp0 : 0 < P β := by linarith
  have hβb : β ∈ Metric.ball β ε := Metric.mem_ball_self hε
  have hMω : 0 ≤ Mω := (abs_nonneg _).trans (hωb 0)
  have hMω' : 0 ≤ Mω' := (abs_nonneg _).trans (hω'b 0)
  have hcen : |c₀ + P β * ((1 - c₀ / P β) - 1)| ≤ 1 := by
    have e : c₀ + P β * ((1 - c₀ / P β) - 1) = 0 := by field_simp; ring
    rw [e, abs_zero]; norm_num
  have hCP : 0 ≤ CP := by
    by_contra h
    rw [not_le] at h
    have := mul_neg_of_neg_of_pos h hp0
    linarith [abs_nonneg (β * Pd β)]
  have hCF : 0 ≤ CF := by
    by_contra h
    rw [not_le] at h
    have := mul_neg_of_neg_of_pos h hp0
    linarith [(abs_nonneg _).trans (hGb _ hcen)]
  have hPθ1 : 1 ≤ P β ^ θ := Real.one_le_rpow hP1 hθ
  have hN : 0 ≤ N := by
    by_contra h
    rw [not_le] at h
    have := mul_neg_of_neg_of_pos h (Real.rpow_pos_of_pos hp0 (1 + θ))
    linarith [(abs_nonneg _).trans (hGdb _ hcen)]
  obtain ⟨Dv, hDv, hDvb⟩ := pin_integral_hasDerivAt hωd hω'c hω'b hωs hε hP hPb hPd hv
  obtain ⟨DG, hDG, hDGb⟩ := pin_integral_column_hasDerivAt hωd hω'c hωb hω'b hωs hε hP hPb hPd hG
    hGc hGdc
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ x in Ioi (0 : ℝ), ω (c₀ + P β * (x - 1)) * G β x := ⟨_, rfl⟩
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ x in Ioi (0 : ℝ), ω (c₀ + P β * (x - 1)) * v x := ⟨_, rfl⟩
  rw [← hJ] at hI
  have hJ0 : J ≠ 0 := by
    intro h
    rw [h, abs_zero] at hI
    linarith
  have hquot : HasDerivAt (fun t => P t * ((∫ x in Ioi (0 : ℝ), ω (c₀ + P t * (x - 1)) * v x) /
      ∫ x in Ioi (0 : ℝ), ω (c₀ + P t * (x - 1)) * G t x))
      (Pd β * (I / J) + P β * ((Dv * J - I * DG) / J ^ 2)) β := by
    have h := (hP β hβb).1.mul (hDv.div hDG (by rw [← hJ]; exact hJ0))
    simp only [Pi.div_apply] at h
    rw [← hJ, ← hIdef] at h
    exact h
  refine ⟨_, hquot, fun S hS => ?_⟩
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS _ hcen)
  obtain ⟨δ, hδ, hδ1, hω0⟩ := tsupport_gap hωs
  have hIb : |I| ≤ 2 / P β * (Mω * S) := by
    rw [hIdef, pin_integral_localize hPb hδ hδ1 hω0 (by rw [sub_self, abs_zero]; positivity) v]
    refine pin_integral_bound hp0 fun x hx => ?_
    rw [abs_mul]
    exact mul_le_mul (hωb _) (hS x hx) (abs_nonneg _) hMω
  have hκ : |J|⁻¹ ≤ 2 / d := by
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
    exact hI
  have hDGb' := hDGb (CF * P β) (N * P β ^ (1 + θ)) hGb hGdb
  have hrpow : P β ^ (1 + θ) = P β * P β ^ θ := by
    rw [Real.rpow_add hp0, Real.rpow_one]
  have hJd : |β * DG| ≤ 2 * (Mω' * (CP * (1 + |c₀|)) * CF + Mω * N) * P β ^ θ := by
    refine hDGb'.trans ?_
    rw [hrpow]
    have e1 : 2 / P β * (Mω' * (CP * (1 + |c₀|)) * (CF * P β) + Mω * (N * (P β * P β ^ θ))) =
        2 * (Mω' * (CP * (1 + |c₀|)) * CF) + 2 * (Mω * N) * P β ^ θ := by
      field_simp
    rw [e1]
    have h1 : 0 ≤ Mω' * (CP * (1 + |c₀|)) * CF := by positivity
    have h2 := mul_le_mul_of_nonneg_left hPθ1 h1
    linarith
  have key := quotient_three_terms (p := P β) (pd := β * Pd β) (I := I) (Id := β * Dv) (J := J)
    (Jd := β * DG) hp0 hJ0 hIb (hDvb S hS) hJd hκ hPd
  have e2 : β * (Pd β * (I / J) + P β * ((Dv * J - I * DG) / J ^ 2)) =
      β * Pd β * (I / J) + P β * ((β * Dv * J - I * (β * DG)) / J ^ 2) := by ring
  rw [e2]
  refine key.trans ?_
  have t1 : 0 ≤ (4 * CP * Mω / d + 4 * (Mω' * (CP * (1 + |c₀|))) / d) * S := by positivity
  have t2 := mul_le_mul_of_nonneg_left hPθ1 t1
  have e3 : 2 * CP * (Mω * S) * (2 / d) + 2 * (Mω' * (CP * (1 + |c₀|)) * S) * (2 / d) +
      2 * (Mω * S) * (2 * (Mω' * (CP * (1 + |c₀|)) * CF + Mω * N) * P β ^ θ) * (2 / d) ^ 2 =
      (4 * CP * Mω / d + 4 * (Mω' * (CP * (1 + |c₀|))) / d) * S * 1 +
        16 * Mω * (Mω' * (CP * (1 + |c₀|)) * CF + Mω * N) / d ^ 2 * P β ^ θ * S := by
    field_simp
    ring
  rw [e3]
  have e4 : (4 * CP * Mω / d + 4 * (Mω' * (CP * (1 + |c₀|))) / d +
      16 * Mω * (Mω' * (CP * (1 + |c₀|)) * CF + Mω * N) / d ^ 2) * P β ^ θ * S =
      (4 * CP * Mω / d + 4 * (Mω' * (CP * (1 + |c₀|))) / d) * S * P β ^ θ +
        16 * Mω * (Mω' * (CP * (1 + |c₀|)) * CF + Mω * N) / d ^ 2 * P β ^ θ * S := by ring
  linarith


/-! ### Lemma `fimiv7:pinderivative` for the constructed family -/

/-- The normalized pin of the statement layer is the quotient of the two pin integrals:
`ℓ_βU = I_ω(U)/I_ω(F_a)`, `I_ω(U) = ∫₀^∞ω(c₀ + P(x − 1))U_v(x)dx`. -/
lemma pinFnAt_eq_quotient {ω : ℝ → ℝ} (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) (ν β : ℝ)
    (u v : ℝ → ℝ) :
    Dyn.pinFnAt ω ν β u v =
      (∫ x in Ioi (0 : ℝ), ω (innerC0 + Dyn.refP ν β * (x - 1)) * v x) /
        ∫ x in Ioi (0 : ℝ), ω (innerC0 + Dyn.refP ν β * (x - 1)) * refFaV ν β x := by
  unfold Dyn.pinFnAt R10.pinNormDenom pinRaw
  rw [mul_div_mul_left _ _ (inv_ne_zero hd₀)]
  rfl

/-- The concrete pin weight of the statement layer is supported in `[-1/2, 1/2] ⊂ (-1, 1)`. -/
lemma tsupport_pinWeight : tsupport Dyn.pinWeight ⊆ Ioo (-1) 1 := by
  have h : Function.support Dyn.pinWeight ⊆ Icc (-(1 / 2)) (1 / 2) := by
    intro η hη
    by_contra hc
    apply hη
    apply Dyn.pinWeight_zero_of_half
    rw [mem_Icc, not_and_or, not_le, not_le] at hc
    rcases hc with h1 | h1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  refine (closure_minimal h isClosed_Icc).trans fun η hη => ⟨by linarith [hη.1], by linarith [hη.2]⟩

set_option maxHeartbeats 1600000 in
/-- **Lemma `fimiv7:pinderivative` for the constructed family** (`θ = 0`).  For every `C¹` pin
weight `ω` supported in `(−1, 1)` with `d₀ = ∫ωϑ' ≠ 0` there is a constant `C` such that for all
large `β`, uniformly in `ν ∈ [1/2, 1]`: `|I_ω(F_a)| ≥ |d₀|/2`, and for every input `U = (u, v)`
with `v` continuous on the pin `|c₀ + P_b(x − 1)| ≤ 1`, the function `β' ↦ P_{β'}ℓ_{β'}U` at fixed
`U` is differentiable at `β` with `|β∂_β[P_βℓ_βU]| ≤ C sup_pin|v|`.  (`ℓ` is the pin
`Dyn.pinFnAt`, the quotient `I_ω(U)/I_ω(F_a)` by `pinFnAt_eq_quotient`.) -/
theorem fimiv7_pinderivative_family {ω : ℝ → ℝ} (hω : ContDiff ℝ 1 ω)
    (hωs : tsupport ω ⊆ Ioo (-1) 1) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      |∫ η, ω η * deriv innerTheta η| / 2 ≤
        |∫ x in Ioi (0 : ℝ), ω (innerC0 + Dyn.refP ν β * (x - 1)) * refFaV ν β x| ∧
      ∀ u v : ℝ → ℝ, ContinuousOn v {x | |innerC0 + Dyn.refP ν β * (x - 1)| ≤ 1} →
        ∃ D : ℝ, HasDerivAt (fun β' => Dyn.refP ν β' * Dyn.pinFnAt ω ν β' u v) D β ∧
          ∀ S : ℝ, (∀ x, |innerC0 + Dyn.refP ν β * (x - 1)| ≤ 1 → |v x| ≤ S) →
            |β * D| ≤ C * S := by
  have hωc : Continuous ω := hω.continuous
  have hωd : ∀ η, HasDerivAt ω (deriv ω η) η := fun η =>
    ((hω.differentiable one_ne_zero) η).hasDerivAt
  have hω'c : Continuous (deriv ω) := hω.continuous_deriv le_rfl
  have hcs : HasCompactSupport ω :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ω)
      ((Metric.isBounded_Ioo _ _).subset hωs)
  have hωs' : ∀ η, 1 ≤ |η| → ω η = 0 := by
    intro η hη
    by_contra h
    have h1 : |η| < 1 := abs_lt.mpr (hωs (subset_tsupport ω h))
    linarith
  obtain ⟨Mω, hMω⟩ := hωc.bounded_above_of_compact_support hcs
  obtain ⟨Mω', hMω'⟩ := hω'c.bounded_above_of_compact_support hcs.deriv
  have hωb : ∀ η, |ω η| ≤ Mω := fun η => by rw [← Real.norm_eq_abs]; exact hMω η
  have hω'b : ∀ η, |deriv ω η| ≤ Mω' := fun η => by rw [← Real.norm_eq_abs]; exact hMω' η
  have hMω0 : 0 ≤ Mω := (abs_nonneg _).trans (hωb 0)
  have hMω'0 : 0 ≤ Mω' := (abs_nonneg _).trans (hω'b 0)
  obtain ⟨d₀, hd₀def⟩ : ∃ d₀ : ℝ, d₀ = ∫ η, ω η * deriv innerTheta η := ⟨_, rfl⟩
  have hd₀' : d₀ ≠ 0 := by rw [hd₀def]; exact hd₀
  have hdpos : 0 < |d₀| := abs_pos.mpr hd₀'
  obtain ⟨Cj, hCj⟩ : ∃ Cj : ℝ, Cj = 100 * |d₀|⁻¹ * ∫ η, |ω η| := ⟨_, rfl⟩
  have hCj0 : 0 ≤ Cj := by
    rw [hCj]
    exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (abs_nonneg _)))
      (integral_nonneg fun _ => abs_nonneg _)
  obtain ⟨βj, hj⟩ := ThermoBlowup.Wave2.pinNormDenom_hasDerivAt_family canonColdFamily hωc hωs'
  obtain ⟨Ch, -, hHC⟩ := highv4_coefficients_family canonColdFamily hωc hωs' hd₀ (M := 1) one_pos
  obtain ⟨βh, hh⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨12 * Mω * |d₀|⁻¹ + 4 * (Mω' * (3 * (1 + |innerC0|))) * |d₀|⁻¹ +
      8 * Mω * Cj * |d₀|⁻¹, by positivity,
    max (max βj βh) (βC + 1), fun β hβ ν hν => ?_⟩
  have h1 : βj ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have h2 : βh ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have h3 : βC + 1 ≤ β := le_trans (le_max_right _ _) hβ
  have Fc := hCF β (by linarith) ν hν
  have hβ1 : 1 < β := Fc.hβ
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := Fc.hPb
  obtain ⟨c1, c2⟩ := innerC0_bounds
  have hc0 : |innerC0| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
  have hc : 0 ≤ |innerC0| := abs_nonneg _
  have hPb : 1 + |innerC0| < Dyn.refP ν β := by
    have : (3 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hp0 : 0 < Dyn.refP ν β := by linarith
  -- the normalization
  obtain ⟨j', hjd, hjb⟩ := hj β h1 ν hν
  obtain ⟨-, -, -, hjne, hjone, -⟩ := hh β h2 ν hν
  have hden : ∀ b : ℝ, R10.pinNormDenom ω (Dyn.refP ν b) (profW' ν b) =
      R10.pinNormDenom ω (Pstar (mZero canonK canonK' b ν).2.2.2.1)
        (asmW' canonK canonK' b ν (mZero canonK canonK' b ν)) := by
    intro b
    unfold R10.pinNormDenom pinRaw
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    show ω (innerC0 + Dyn.refP ν b * (x - 1)) * (-(x * profW' ν b x) - 2) =
      ω (innerC0 + Dyn.refP ν b * (x - 1)) *
        (-(x * asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x) - 2)
    have e : profW' ν b x = asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x := by
      show (if 0 ≤ x then _ else _) = _
      simp only [hx0, ↓reduceIte]
    rw [e]
  have hjd' : HasDerivAt (fun b => R10.pinNormDenom ω (Dyn.refP ν b) (profW' ν b)) j' β :=
    hjd.congr_of_eventuallyEq (Eventually.of_forall hden)
  obtain ⟨j, hjdef⟩ : ∃ j : ℝ, j = R10.pinNormDenom ω (Dyn.refP ν β) (profW' ν β) := ⟨_, rfl⟩
  have hj1 : |j - 1| ≤ 1 / 2 := by rw [hjdef, hden]; exact hjone
  have hjlo : 1 / 2 ≤ j := by linarith [(abs_le.mp hj1).1]
  have hj0 : j ≠ 0 := by linarith
  have hκ : |j|⁻¹ ≤ 2 := by
    rw [abs_of_pos (by linarith), inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hjb' : |β * j'| ≤ Cj := by rw [hCj, hd₀def]; exact hjb
  refine ⟨?_, fun u v hv => ?_⟩
  · -- `|I_ω(F_a)| ≥ |d₀|/2`
    have e : ∫ x in Ioi (0 : ℝ), ω (innerC0 + Dyn.refP ν β * (x - 1)) * refFaV ν β x = d₀ * j := by
      rw [hjdef]
      unfold R10.pinNormDenom pinRaw
      rw [← hd₀def, ← mul_assoc, mul_inv_cancel₀ hd₀', one_mul]
      rfl
    rw [e, ← hd₀def, abs_mul, abs_of_pos (by linarith : 0 < j)]
    have := mul_le_mul_of_nonneg_left hjlo hdpos.le
    linarith
  -- the scale near `β`
  have hP : ∀ t ∈ Metric.ball β 1, HasDerivAt (fun b => Dyn.refP ν b)
      (deriv (fun b => Dyn.refP ν b) t) t ∧
      |deriv (fun b => Dyn.refP ν b) t| ≤ 18 * (β + 1) := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have Ft := hCF t (by linarith [ht.1]) ν hν
    obtain ⟨P', hP', hPb'⟩ := Ft.hdP
    have hP'' : HasDerivAt (fun b => Dyn.refP ν b) P' t := hP'
    refine ⟨hP''.differentiableAt.hasDerivAt, ?_⟩
    rw [hP''.deriv]
    have ht1 : 1 < t := Ft.hβ
    have hPa : Pstar (famA canonK canonK' ν t) ≤ 2 * t * famA canonK canonK' ν t := Ft.hPβa
    have hal : famA canonK canonK' ν t ≤ 3 * Real.log t := Ft.halog
    have hlt : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < t)]
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t)] at hPb'
    have h4 : t * |P'| ≤ t * (18 * t) := by
      have h5 : 2 * t * famA canonK canonK' ν t ≤ 2 * t * (3 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h5 := le_of_mul_le_mul_left h4 (by linarith : (0 : ℝ) < t)
    linarith [ht.2]
  have hPd : |β * deriv (fun b => Dyn.refP ν b) β| ≤ 3 * Dyn.refP ν β := by
    obtain ⟨P', hP', hPb'⟩ := Fc.hdP
    have hP'' : HasDerivAt (fun b => Dyn.refP ν b) P' β := hP'
    rw [hP''.deriv]
    exact hPb'
  obtain ⟨Dv, hDv, hDvb⟩ := pin_integral_hasDerivAt hωd hω'c hω'b hωs one_pos hP hPb hPd hv
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ x in Ioi (0 : ℝ), ω (innerC0 + Dyn.refP ν β * (x - 1)) * v x :=
    ⟨_, rfl⟩
  have hquot : HasDerivAt (fun b => Dyn.refP ν b * Dyn.pinFnAt ω ν b u v)
      (deriv (fun b => Dyn.refP ν b) β * (d₀⁻¹ * I / j) +
        Dyn.refP ν β * ((d₀⁻¹ * Dv * j - d₀⁻¹ * I * j') / j ^ 2)) β := by
    have h := (hP β (Metric.mem_ball_self one_pos)).1.mul
      ((hDv.const_mul d₀⁻¹).div hjd' (by rw [← hjdef]; exact hj0))
    simp only [Pi.div_apply] at h
    rw [← hjdef, ← hIdef] at h
    have e : (fun b => Dyn.refP ν b * Dyn.pinFnAt ω ν b u v) =
        ((fun b => Dyn.refP ν b) * ((fun y => d₀⁻¹ * ∫ x in Ioi (0 : ℝ),
          ω (innerC0 + Dyn.refP ν y * (x - 1)) * v x) /
            fun b => R10.pinNormDenom ω (Dyn.refP ν b) (profW' ν b))) := by
      funext b
      show Dyn.refP ν b * Dyn.pinFnAt ω ν b u v = Dyn.refP ν b * (_ / _)
      unfold Dyn.pinFnAt pinRaw
      rw [hd₀def]
    rw [e]
    exact h
  refine ⟨_, hquot, fun S hS => ?_⟩
  have hcen : |innerC0 + Dyn.refP ν β * ((1 - innerC0 / Dyn.refP ν β) - 1)| ≤ 1 := by
    have e : innerC0 + Dyn.refP ν β * ((1 - innerC0 / Dyn.refP ν β) - 1) = 0 := by
      field_simp; ring
    rw [e, abs_zero]; norm_num
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS _ hcen)
  obtain ⟨δ, hδ, hδ1, hω0⟩ := tsupport_gap hωs
  have hIb : |I| ≤ 2 / Dyn.refP ν β * (Mω * S) := by
    rw [hIdef, pin_integral_localize hPb hδ hδ1 hω0 (by rw [sub_self, abs_zero]; positivity) v]
    refine pin_integral_bound hp0 fun x hx => ?_
    rw [abs_mul]
    exact mul_le_mul (hωb _) (hS x hx) (abs_nonneg _) hMω0
  have hI' : |d₀⁻¹ * I| ≤ 2 / Dyn.refP ν β * (Mω * S * |d₀|⁻¹) := by
    rw [abs_mul, abs_inv]
    have := mul_le_mul_of_nonneg_left hIb (inv_nonneg.mpr hdpos.le)
    refine this.trans (le_of_eq ?_)
    ring
  have hD' : |β * (d₀⁻¹ * Dv)| ≤
      2 / Dyn.refP ν β * (Mω' * (3 * (1 + |innerC0|)) * S * |d₀|⁻¹) := by
    have e : β * (d₀⁻¹ * Dv) = d₀⁻¹ * (β * Dv) := by ring
    rw [e, abs_mul, abs_inv]
    have := mul_le_mul_of_nonneg_left (hDvb S hS) (inv_nonneg.mpr hdpos.le)
    refine this.trans (le_of_eq ?_)
    ring
  have key := quotient_three_terms (p := Dyn.refP ν β)
    (pd := β * deriv (fun b => Dyn.refP ν b) β) (I := d₀⁻¹ * I) (Id := β * (d₀⁻¹ * Dv)) (J := j)
    (Jd := β * j') hp0 hj0 hI' hD' hjb' hκ hPd
  have e2 : β * (deriv (fun b => Dyn.refP ν b) β * (d₀⁻¹ * I / j) +
      Dyn.refP ν β * ((d₀⁻¹ * Dv * j - d₀⁻¹ * I * j') / j ^ 2)) =
      β * deriv (fun b => Dyn.refP ν b) β * (d₀⁻¹ * I / j) +
        Dyn.refP ν β * ((β * (d₀⁻¹ * Dv) * j - d₀⁻¹ * I * (β * j')) / j ^ 2) := by ring
  rw [e2]
  refine key.trans (le_of_eq ?_)
  ring

end ThermoBlowup.PinDer
