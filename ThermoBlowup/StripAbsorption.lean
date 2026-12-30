/-
Copyright (c) 2026. All rights reserved.

# The strip absorption and the waiting time (`hotstripv5:absorption`, `hotstripv5:smalltrace`)

* Lemma `hotstripv5:absorption`: physical positivity `T = Θ + (y_h + v)/q ≥ 0` (`qΘ = ρB`) gives
  `1 + (y_h + v)/(ρB) = T/Θ ≥ 0`, hence `Q_B(y_h + v) ≥ 0` by convexity of `t^ρ`; with
  `E ≥ c_EP²` and `v ≥ -δ ≥ -1` this gives `𝒜 = Ee^{v + Q_B(y_h + v)} ≥ e⁻¹c_EP²`
  (`QB_nonneg_of_phys`, `strip_absorption`).
* Corollary `hotstripv5:smalltrace`, the waiting time: if `|(log P)'| ≤ κ` and `κ(s - s₀) ≤ log 2`,
  then `P₀/2 ≤ P ≤ 2P₀` (`log_slow_ratio`); then `γ∫_{s₀}^sP² ≥ J log P(s) + K` as soon as
  `s - s₀ ≥ 4(J log(2P₀) + K)/(γP₀²)` (`waiting_time_reached`); once reached, the condition
  persists since `P^Je^{-γ𝓘}` is nonincreasing (`prepared_monotone`).
-/
import ThermoBlowup.HotStrip
import ThermoBlowup.ElementaryTools

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- Physical positivity gives `Q_B(y_h + v) ≥ 0`. -/
theorem QB_nonneg_of_phys {T Θ q ρ B yh v : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B) (hΘ : 0 < Θ)
    (hq : 0 < q) (hqΘ : q * Θ = ρ * B) (hT : T = Θ + (yh + v) / q) (hT0 : 0 ≤ T) :
    0 ≤ 1 + (yh + v) / (ρ * B) ∧ 0 ≤ B * ((1 + (yh + v) / (ρ * B)) ^ ρ - 1) - (yh + v) := by
  have hρ0 : 0 < ρ := by linarith
  have hratio : 1 + (yh + v) / (ρ * B) = T / Θ := by
    rw [hT]
    have hq' : q = ρ * B / Θ := by field_simp; linarith
    rw [hq']
    field_simp
  have ht : 0 ≤ 1 + (yh + v) / (ρ * B) := by rw [hratio]; positivity
  refine ⟨ht, ?_⟩
  have h := absorption_convexity hρ ht
  have hρB : B * (ρ * (1 + (yh + v) / (ρ * B) - 1)) = yh + v := by field_simp; ring
  have := mul_nonneg hB.le h
  nlinarith

/-- **Lemma `hotstripv5:absorption`.** -/
theorem strip_absorption {T Θ q ρ B yh v E P cE δ : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B) (hΘ : 0 < Θ)
    (hq : 0 < q) (hqΘ : q * Θ = ρ * B) (hT : T = Θ + (yh + v) / q) (hT0 : 0 ≤ T)
    (hcE : 0 ≤ cE) (hE : cE * P ^ 2 ≤ E) (hv : -δ ≤ v) (hδ1 : δ ≤ 1) :
    Real.exp (-1) * cE * P ^ 2 ≤
      E * Real.exp (v + (B * ((1 + (yh + v) / (ρ * B)) ^ ρ - 1) - (yh + v))) := by
  have hQ := (QB_nonneg_of_phys hρ hB hΘ hq hqΘ hT hT0).2
  have hexp : Real.exp (-1) ≤ Real.exp (v + (B * ((1 + (yh + v) / (ρ * B)) ^ ρ - 1) - (yh + v))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hP : 0 ≤ cE * P ^ 2 := by positivity
  calc Real.exp (-1) * cE * P ^ 2 = cE * P ^ 2 * Real.exp (-1) := by ring
    _ ≤ E * Real.exp (v + (B * ((1 + (yh + v) / (ρ * B)) ^ ρ - 1) - (yh + v))) :=
        mul_le_mul hE hexp (Real.exp_pos _).le (le_trans hP hE)

/-- **Slow variation of the scale**: if `P > 0` is differentiable on `[s₀, s]` with
`|P'/P| ≤ κ` and `κ(s - s₀) ≤ log 2`, then `P(s₀)/2 ≤ P(t) ≤ 2P(s₀)` on `[s₀, s]`. -/
theorem log_slow_ratio {P Pd : ℝ → ℝ} {s₀ s κ : ℝ} (hss : s₀ ≤ s)
    (hP0 : ∀ t ∈ Icc s₀ s, 0 < P t) (hP : ∀ t ∈ Icc s₀ s, HasDerivAt P (Pd t) t)
    (hκ : ∀ t ∈ Icc s₀ s, |Pd t / P t| ≤ κ) (hsmall : κ * (s - s₀) ≤ Real.log 2) :
    ∀ t ∈ Icc s₀ s, P s₀ / 2 ≤ P t ∧ P t ≤ 2 * P s₀ := by
  intro t ht
  have hlog : ∀ u ∈ Icc s₀ s, HasDerivAt (fun u => Real.log (P u)) (Pd u / P u) u :=
    fun u hu => (hP u hu).log (hP0 u hu).ne'
  -- mean value bound on `[s₀, t]`
  have hmv : |Real.log (P t) - Real.log (P s₀)| ≤ κ * (t - s₀) := by
    have hsub : Icc s₀ t ⊆ Icc s₀ s := Icc_subset_Icc le_rfl ht.2
    have hcont : ContinuousOn (fun u => Real.log (P u)) (Icc s₀ t) := fun u hu =>
      (hlog u (hsub hu)).continuousAt.continuousWithinAt
    have hderiv : ∀ u ∈ Ico s₀ t, HasDerivWithinAt (fun u => Real.log (P u)) (Pd u / P u)
        (Ici u) u := fun u hu => (hlog u (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt
    have hbound : ∀ u ∈ Ico s₀ t, ‖Pd u / P u‖ ≤ κ := fun u hu => by
      rw [Real.norm_eq_abs]; exact hκ u (hsub (Ico_subset_Icc_self hu))
    have := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbound t
      (right_mem_Icc.mpr ht.1)
    rwa [Real.norm_eq_abs] at this
  have hκ0 : 0 ≤ κ := le_trans (abs_nonneg _) (hκ s₀ (left_mem_Icc.mpr hss))
  have hle : κ * (t - s₀) ≤ Real.log 2 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hκ0) hsmall
  have h1 : |Real.log (P t / P s₀)| ≤ Real.log 2 := by
    rw [Real.log_div (hP0 t ht).ne' (hP0 s₀ (left_mem_Icc.mpr hss)).ne']
    linarith
  have hPs₀ := hP0 s₀ (left_mem_Icc.mpr hss)
  have hPt := hP0 t ht
  have hr : 0 < P t / P s₀ := div_pos hPt hPs₀
  constructor
  · have h2 : -Real.log 2 ≤ Real.log (P t / P s₀) := by linarith [neg_abs_le (Real.log (P t / P s₀))]
    have h3 : Real.log (1 / 2) ≤ Real.log (P t / P s₀) := by
      rw [one_div, Real.log_inv]; exact h2
    have h4 := (Real.log_le_log_iff (by norm_num) hr).mp h3
    rw [le_div_iff₀ hPs₀] at h4
    linarith
  · have h2 : Real.log (P t / P s₀) ≤ Real.log 2 := le_trans (le_abs_self _) h1
    have h4 := (Real.log_le_log_iff hr (by norm_num)).mp h2
    rw [div_le_iff₀ hPs₀] at h4
    linarith

/-- **The waiting time of Corollary `hotstripv5:smalltrace`**: if `P` is continuous with
`P(s₀)/2 ≤ P ≤ 2P(s₀)` on `[s₀, s]`, `J ≥ 0`, `γ > 0` and
`s - s₀ ≥ 4(J log(2P₀) + K)/(γP₀²)`, then `γ∫_{s₀}^sP² ≥ J log P(s) + K`. -/
theorem waiting_time_reached {P : ℝ → ℝ} {s₀ s γ J K : ℝ} (hss : s₀ ≤ s) (hγ : 0 < γ)
    (hJ : 0 ≤ J) (hP₀ : 0 < P s₀) (hPc : ContinuousOn P (Icc s₀ s))
    (hP : ∀ t ∈ Icc s₀ s, P s₀ / 2 ≤ P t ∧ P t ≤ 2 * P s₀)
    (hwait : 4 * (J * Real.log (2 * P s₀) + K) / (γ * P s₀ ^ 2) ≤ s - s₀) :
    J * Real.log (P s) + K ≤ γ * ∫ t in s₀..s, P t ^ 2 := by
  have hint : (P s₀ / 2) ^ 2 * (s - s₀) ≤ ∫ t in s₀..s, P t ^ 2 := by
    have hc : ContinuousOn (fun t => P t ^ 2) (Icc s₀ s) := hPc.pow 2
    have hmono : ∫ _ in s₀..s, (P s₀ / 2) ^ 2 ≤ ∫ t in s₀..s, P t ^ 2 := by
      apply intervalIntegral.integral_mono_on hss intervalIntegrable_const
        (hc.intervalIntegrable_of_Icc hss)
      intro t ht
      have := (hP t ht).1
      have h0 : 0 ≤ P s₀ / 2 := by positivity
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hPs : P s ≤ 2 * P s₀ := (hP s (right_mem_Icc.mpr hss)).2
  have hPs0 : 0 < P s := lt_of_lt_of_le (by positivity) (hP s (right_mem_Icc.mpr hss)).1
  have hlog : J * Real.log (P s) ≤ J * Real.log (2 * P s₀) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hPs0 hPs) hJ
  have hγP : 0 < γ * P s₀ ^ 2 := by positivity
  have h1 : J * Real.log (2 * P s₀) + K ≤ γ * P s₀ ^ 2 / 4 * (s - s₀) := by
    rw [div_le_iff₀ hγP] at hwait
    nlinarith
  have h2 : γ * P s₀ ^ 2 / 4 * (s - s₀) = γ * ((P s₀ / 2) ^ 2 * (s - s₀)) := by ring
  have h3 : γ * ((P s₀ / 2) ^ 2 * (s - s₀)) ≤ γ * ∫ t in s₀..s, P t ^ 2 :=
    mul_le_mul_of_nonneg_left hint hγ.le
  linarith

end ThermoBlowup
