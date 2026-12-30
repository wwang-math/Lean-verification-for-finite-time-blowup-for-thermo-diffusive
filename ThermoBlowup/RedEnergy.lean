/-
Copyright (c) 2026. All rights reserved.

# Energy estimates on a half-line (tools for the low-annulus reduction `lowv4:reduction`)

For a `C²` solution of `-d'' + Qd = S` on `[α, ∞)` with `d, d'` square integrable and `Q|d|²`,
`Sd̄` integrable:
* the **energy identity** `∫_α^∞ (|d'|² + Q|d|²) = ∫_α^∞ Sd̄ - d'(α)d̄(α)`
  (`halfline_energy_identity`), the boundary term at infinity vanishing because `d'd̄` and its
  derivative are integrable;
* the **trace bound** `|d(α)| ≤ (∫_h^{h+1}|d|²)^{1/2} + (h + 1 - α)^{1/2}(∫_α^{h+1}|d'|²)^{1/2}`
  for `α ≤ h` (`trace_bound`), from `d(α) = ∫_h^{h+1}d - ∫_h^{h+1}∫_α^η d'`.

These replace the paper's pointwise Green-function comparison (the Kato domination by the
finite-barrier Green function in the proof of Theorem `transv4:theorem`, Steps 2–3) by energy
arguments.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

namespace ThermoBlowup

section HalfLine

variable {α : ℝ} {d d₁ Q S : ℝ → ℂ}

/-- `|uv| ≤ (|u|² + |v|²)/2`. -/
lemma norm_mul_le_half_sq (u v : ℂ) : ‖u * v‖ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  rw [norm_mul]
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- A product of two square integrable functions is integrable. -/
lemma integrableOn_mul_of_sq {s : Set ℝ} {f g : ℝ → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hs : MeasurableSet s) (hf2 : IntegrableOn (fun η => ‖f η‖ ^ 2) s)
    (hg2 : IntegrableOn (fun η => ‖g η‖ ^ 2) s) : IntegrableOn (fun η => f η * g η) s := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2) ((hf.mul hg).aestronglyMeasurable hs) ?_
  refine (ae_restrict_mem hs).mono fun η _ => ?_
  exact norm_mul_le_half_sq _ _

/-- **Energy identity on a half-line.** For `d'' = Qd - S` on `[α, ∞)`, with `d, d'` square
integrable and `Q|d|²`, `Sd̄` integrable, `∫_α^∞(|d'|² + Q|d|²) = ∫_α^∞Sd̄ - d'(α)d̄(α)`. -/
theorem halfline_energy_identity
    (hd : ∀ η ∈ Ici α, HasDerivAt d (d₁ η) η)
    (hd₁ : ∀ η ∈ Ici α, HasDerivAt d₁ (Q η * d η - S η) η)
    (hL2 : IntegrableOn (fun η => ‖d η‖ ^ 2) (Ioi α))
    (hL2' : IntegrableOn (fun η => ‖d₁ η‖ ^ 2) (Ioi α))
    (hQ : IntegrableOn (fun η => Q η * d η * conj (d η)) (Ioi α))
    (hS : IntegrableOn (fun η => S η * conj (d η)) (Ioi α)) :
    ∫ η in Ioi α, (d₁ η * conj (d₁ η) + Q η * d η * conj (d η)) =
      (∫ η in Ioi α, S η * conj (d η)) - d₁ α * conj (d α) := by
  have hdc : ContinuousOn d (Ici α) := fun η hη => (hd η hη).continuousAt.continuousWithinAt
  have hd₁c : ContinuousOn d₁ (Ici α) := fun η hη => (hd₁ η hη).continuousAt.continuousWithinAt
  have hcj : ContinuousOn (fun η => conj (d η)) (Ici α) :=
    (Complex.continuous_conj.comp_continuousOn hdc)
  -- the function `g = d₁ d̄` and its derivative
  set g : ℝ → ℂ := fun η => d₁ η * conj (d η) with hg
  set g' : ℝ → ℂ := fun η => (Q η * d η - S η) * conj (d η) + d₁ η * conj (d₁ η) with hg'
  have hderiv : ∀ η ∈ Ici α, HasDerivAt g (g' η) η := by
    intro η hη
    have h1 := hd₁ η hη
    have h2 : HasDerivAt (fun t => conj (d t)) (conj (d₁ η)) η := (hd η hη).star
    exact h1.mul h2
  have hsub : Ioi α ⊆ Ici α := Ioi_subset_Ici_self
  have hcjo : ContinuousOn (fun η => conj (d η)) (Ioi α) := hcj.mono hsub
  have hcj₁ : ContinuousOn (fun η => conj (d₁ η)) (Ioi α) :=
    (Complex.continuous_conj.comp_continuousOn (hd₁c.mono hsub))
  have hL2c : IntegrableOn (fun η => ‖conj (d η)‖ ^ 2) (Ioi α) := by
    simpa only [Complex.norm_conj] using hL2
  have hL2c' : IntegrableOn (fun η => ‖conj (d₁ η)‖ ^ 2) (Ioi α) := by
    simpa only [Complex.norm_conj] using hL2'
  have hgi : IntegrableOn g (Ioi α) :=
    integrableOn_mul_of_sq (hd₁c.mono hsub) hcjo measurableSet_Ioi hL2' hL2c
  have h11 : IntegrableOn (fun η => d₁ η * conj (d₁ η)) (Ioi α) :=
    integrableOn_mul_of_sq (hd₁c.mono hsub) hcj₁ measurableSet_Ioi hL2' hL2c'
  have hg'i : IntegrableOn g' (Ioi α) := by
    have e : g' = fun η => Q η * d η * conj (d η) - S η * conj (d η) + d₁ η * conj (d₁ η) := by
      funext η; simp only [hg']; ring
    rw [e]
    exact (hQ.sub hS).add h11
  have hlim : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := α)
      (fun η hη => hderiv η (hsub hη)) hg'i hgi
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (f := g) (f' := g') (a := α) hderiv hg'i hlim
  have e2 : ∫ η in Ioi α, g' η = (∫ η in Ioi α, (d₁ η * conj (d₁ η) + Q η * d η * conj (d η))) -
      ∫ η in Ioi α, S η * conj (d η) := by
    rw [← integral_sub (f := fun η => d₁ η * conj (d₁ η) + Q η * d η * conj (d η))
      (g := fun η => S η * conj (d η)) (h11.add hQ) hS]
    congr 1; funext η; simp only [hg']; ring
  rw [e2] at hI
  simp only [hg, zero_sub] at hI
  linear_combination hI

/-- **Trace bound.** For `α ≤ h`, `|d(α)| ≤ (∫_h^{h+1}|d|²)^{1/2} + (h + 1 - α)^{1/2}(∫_α^{h+1}|d'|²)^{1/2}`. -/
theorem trace_bound {h : ℝ} (hαh : α ≤ h) (hd : ∀ η ∈ Icc α (h + 1), HasDerivAt d (d₁ η) η)
    (hd₁c : ContinuousOn d₁ (Icc α (h + 1))) :
    ‖d α‖ ≤ Real.sqrt (∫ η in h..(h + 1), ‖d η‖ ^ 2) +
      Real.sqrt (h + 1 - α) * Real.sqrt (∫ η in α..(h + 1), ‖d₁ η‖ ^ 2) := by
  have hdc : ContinuousOn d (Icc α (h + 1)) := fun η hη => (hd η hη).continuousAt.continuousWithinAt
  have hd₁i : IntervalIntegrable d₁ volume α (h + 1) :=
    (hd₁c.intervalIntegrable_of_Icc (by linarith))
  -- `d(η) - d(α) = ∫_α^η d₁` for `η ∈ [α, h + 1]`
  have hftc : ∀ η ∈ Icc α (h + 1), d η - d α = ∫ t in α..η, d₁ t := by
    intro η hη
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := d)]
    · intro t ht
      rw [uIcc_of_le hη.1] at ht
      exact hd t ⟨ht.1, ht.2.trans hη.2⟩
    · exact (hd₁c.mono (Icc_subset_Icc le_rfl hη.2)).intervalIntegrable_of_Icc hη.1
  -- `|d(α)| ≤ |d(η)| + ∫_α^{h+1}|d₁|` for every `η ∈ [h, h + 1]`
  set M := ∫ t in α..(h + 1), ‖d₁ t‖ with hM
  have hpt : ∀ η ∈ Icc h (h + 1), ‖d α‖ ≤ ‖d η‖ + M := by
    intro η hη
    have hηI : η ∈ Icc α (h + 1) := ⟨hαh.trans hη.1, hη.2⟩
    have e := hftc η hηI
    have h1 : ‖∫ t in α..η, d₁ t‖ ≤ M := by
      refine (intervalIntegral.norm_integral_le_integral_norm (hαh.trans hη.1)).trans ?_
      apply intervalIntegral.integral_mono_interval le_rfl (hαh.trans hη.1) hη.2
      · exact Eventually.of_forall fun t => norm_nonneg _
      · exact (hd₁c.norm.intervalIntegrable_of_Icc (by linarith))
    have : d α = d η - ∫ t in α..η, d₁ t := by rw [← e]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  -- average over `η ∈ [h, h + 1]`
  have havg : ‖d α‖ ≤ (∫ η in h..(h + 1), ‖d η‖) + M := by
    have hint : IntervalIntegrable (fun η => ‖d η‖) volume h (h + 1) :=
      (hdc.mono (Icc_subset_Icc hαh le_rfl)).norm.intervalIntegrable_of_Icc (by linarith)
    have := intervalIntegral.integral_mono_on (by linarith : h ≤ h + 1)
      intervalIntegrable_const (hint.add intervalIntegrable_const) hpt
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at this
    rw [intervalIntegral.integral_add hint intervalIntegrable_const] at this
    simpa using this
  -- Cauchy–Schwarz on both integrals
  have cs : ∀ {f : ℝ → ℂ} {p q : ℝ}, p ≤ q → ContinuousOn f (Icc p q) →
      ∫ t in p..q, ‖f t‖ ≤ Real.sqrt (q - p) * Real.sqrt (∫ t in p..q, ‖f t‖ ^ 2) := by
    intro f p q hpq hf
    have hfi : IntervalIntegrable (fun t => ‖f t‖) volume p q :=
      hf.norm.intervalIntegrable_of_Icc hpq
    have hfi2 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume p q :=
      (hf.norm.pow 2).intervalIntegrable_of_Icc hpq
    have h0 : 0 ≤ ∫ t in p..q, ‖f t‖ := intervalIntegral.integral_nonneg hpq fun t _ => norm_nonneg _
    have h02 : 0 ≤ ∫ t in p..q, ‖f t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hpq fun t _ => sq_nonneg _
    rw [← Real.sqrt_mul (by linarith)]
    apply Real.le_sqrt_of_sq_le
    -- `(∫|f|)² ≤ (q - p)∫|f|²` by integrating `0 ≤ (|f(t)| - c)²` with `c` the mean
    rcases eq_or_lt_of_le hpq with hpq' | hpq'
    · subst hpq'; simp
    have hL : 0 < q - p := by linarith
    set c := (∫ t in p..q, ‖f t‖) / (q - p) with hc
    have hsq : 0 ≤ ∫ t in p..q, (‖f t‖ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hpq fun t _ => sq_nonneg _
    have e : ∫ t in p..q, (‖f t‖ - c) ^ 2 = (∫ t in p..q, ‖f t‖ ^ 2) -
        2 * c * (∫ t in p..q, ‖f t‖) + c ^ 2 * (q - p) := by
      have : (fun t => (‖f t‖ - c) ^ 2) = fun t => ‖f t‖ ^ 2 - 2 * c * ‖f t‖ + c ^ 2 := by
        funext t; ring
      rw [this, intervalIntegral.integral_add (hfi2.sub (hfi.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hfi2 (hfi.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [e, hc] at hsq
    field_simp at hsq
    nlinarith [hsq]
  have c1 := cs (f := d) (by linarith : h ≤ h + 1) (hdc.mono (Icc_subset_Icc hαh le_rfl))
  have c2 := cs (f := d₁) (by linarith : α ≤ h + 1) hd₁c
  simp only [add_sub_cancel_left, Real.sqrt_one, one_mul] at c1
  calc ‖d α‖ ≤ (∫ η in h..(h + 1), ‖d η‖) + M := havg
    _ ≤ _ := add_le_add c1 c2

/-- Cauchy–Schwarz on an interval: `∫_p^q|f| ≤ (q - p)^{1/2}(∫_p^q|f|²)^{1/2}`. -/
lemma integral_norm_le_sqrt_mul {f : ℝ → ℂ} {p q : ℝ} (hpq : p ≤ q) (hf : ContinuousOn f (Icc p q)) :
    ∫ t in p..q, ‖f t‖ ≤ Real.sqrt (q - p) * Real.sqrt (∫ t in p..q, ‖f t‖ ^ 2) := by
  have hfi : IntervalIntegrable (fun t => ‖f t‖) volume p q :=
    hf.norm.intervalIntegrable_of_Icc hpq
  have hfi2 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume p q :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc hpq
  have h0 : 0 ≤ ∫ t in p..q, ‖f t‖ := intervalIntegral.integral_nonneg hpq fun t _ => norm_nonneg _
  have h02 : 0 ≤ ∫ t in p..q, ‖f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hpq fun t _ => sq_nonneg _
  rw [← Real.sqrt_mul (by linarith)]
  apply Real.le_sqrt_of_sq_le
  rcases eq_or_lt_of_le hpq with hpq' | hpq'
  · subst hpq'; simp
  have hL : 0 < q - p := by linarith
  set c := (∫ t in p..q, ‖f t‖) / (q - p) with hc
  have hsq : 0 ≤ ∫ t in p..q, (‖f t‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hpq fun t _ => sq_nonneg _
  have e : ∫ t in p..q, (‖f t‖ - c) ^ 2 = (∫ t in p..q, ‖f t‖ ^ 2) -
      2 * c * (∫ t in p..q, ‖f t‖) + c ^ 2 * (q - p) := by
    have : (fun t => (‖f t‖ - c) ^ 2) = fun t => ‖f t‖ ^ 2 - 2 * c * ‖f t‖ + c ^ 2 := by
      funext t; ring
    rw [this, intervalIntegral.integral_add (hfi2.sub (hfi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hfi2 (hfi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e, hc] at hsq
  field_simp at hsq
  nlinarith [hsq]

/-- **Trace bound on an interval of length `ℓ`**: for `α ≤ h`,
`|d(α)| ≤ ℓ^{-1/2}(∫_h^{h+ℓ}|d|²)^{1/2} + (h + ℓ - α)^{1/2}(∫_α^{h+ℓ}|d'|²)^{1/2}`. -/
theorem trace_bound_len {h ℓ : ℝ} (hαh : α ≤ h) (hℓ : 0 < ℓ)
    (hd : ∀ η ∈ Icc α (h + ℓ), HasDerivAt d (d₁ η) η) (hd₁c : ContinuousOn d₁ (Icc α (h + ℓ))) :
    ‖d α‖ ≤ (Real.sqrt ℓ)⁻¹ * Real.sqrt (∫ η in h..(h + ℓ), ‖d η‖ ^ 2) +
      Real.sqrt (h + ℓ - α) * Real.sqrt (∫ η in α..(h + ℓ), ‖d₁ η‖ ^ 2) := by
  have hdc : ContinuousOn d (Icc α (h + ℓ)) := fun η hη => (hd η hη).continuousAt.continuousWithinAt
  have hftc : ∀ η ∈ Icc α (h + ℓ), d η - d α = ∫ t in α..η, d₁ t := by
    intro η hη
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := d)]
    · intro t ht
      rw [uIcc_of_le hη.1] at ht
      exact hd t ⟨ht.1, ht.2.trans hη.2⟩
    · exact (hd₁c.mono (Icc_subset_Icc le_rfl hη.2)).intervalIntegrable_of_Icc hη.1
  set M := ∫ t in α..(h + ℓ), ‖d₁ t‖ with hM
  have hpt : ∀ η ∈ Icc h (h + ℓ), ‖d α‖ ≤ ‖d η‖ + M := by
    intro η hη
    have hηI : η ∈ Icc α (h + ℓ) := ⟨hαh.trans hη.1, hη.2⟩
    have e := hftc η hηI
    have h1 : ‖∫ t in α..η, d₁ t‖ ≤ M := by
      refine (intervalIntegral.norm_integral_le_integral_norm (hαh.trans hη.1)).trans ?_
      apply intervalIntegral.integral_mono_interval le_rfl (hαh.trans hη.1) hη.2
      · exact Eventually.of_forall fun t => norm_nonneg _
      · exact (hd₁c.norm.intervalIntegrable_of_Icc (by linarith))
    have : d α = d η - ∫ t in α..η, d₁ t := by rw [← e]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hint : IntervalIntegrable (fun η => ‖d η‖) volume h (h + ℓ) :=
    (hdc.mono (Icc_subset_Icc hαh le_rfl)).norm.intervalIntegrable_of_Icc (by linarith)
  have havg : ℓ * ‖d α‖ ≤ (∫ η in h..(h + ℓ), ‖d η‖) + ℓ * M := by
    have := intervalIntegral.integral_mono_on (by linarith : h ≤ h + ℓ)
      intervalIntegrable_const (hint.add intervalIntegrable_const) hpt
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
    rw [intervalIntegral.integral_add hint intervalIntegrable_const] at this
    simpa [intervalIntegral.integral_const, mul_comm] using this
  have c1 := integral_norm_le_sqrt_mul (f := d) (by linarith : h ≤ h + ℓ)
    (hdc.mono (Icc_subset_Icc hαh le_rfl))
  have c2 := integral_norm_le_sqrt_mul (f := d₁) (by linarith : α ≤ h + ℓ) hd₁c
  rw [add_sub_cancel_left] at c1
  have hsl : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  have hll : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ.le
  have h1 : ‖d α‖ ≤ ℓ⁻¹ * (∫ η in h..(h + ℓ), ‖d η‖) + M := by
    rw [← sub_le_iff_le_add, ← mul_le_mul_iff_of_pos_left hℓ]
    field_simp
    linarith
  calc ‖d α‖ ≤ ℓ⁻¹ * (∫ η in h..(h + ℓ), ‖d η‖) + M := h1
    _ ≤ ℓ⁻¹ * (Real.sqrt ℓ * Real.sqrt (∫ η in h..(h + ℓ), ‖d η‖ ^ 2)) +
        Real.sqrt (h + ℓ - α) * Real.sqrt (∫ η in α..(h + ℓ), ‖d₁ η‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hℓ.le)) c2
    _ = _ := by
        congr 1
        have : ℓ⁻¹ * Real.sqrt ℓ = (Real.sqrt ℓ)⁻¹ := by
          have h2 : ℓ⁻¹ * Real.sqrt ℓ * Real.sqrt ℓ = 1 := by
            rw [mul_assoc, hll, inv_mul_cancel₀ hℓ.ne']
          exact (eq_inv_of_mul_eq_one_left h2)
        rw [← mul_assoc, this]

/-- The real energy `F(t) = ∫_t^∞(|d'|² + Re Q|d|²)`. -/
noncomputable def hlEnergy (d d₁ Q : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ η in Ioi t, (‖d₁ η‖ ^ 2 + (Q η).re * ‖d η‖ ^ 2)

/-- **Real energy identity**: `F(t) = Re∫_t^∞ Sd̄ - Re(d'(t)d̄(t))` for `t ≥ α`. -/
theorem hlEnergy_eq {t : ℝ} (ht : α ≤ t)
    (hd : ∀ η ∈ Ici α, HasDerivAt d (d₁ η) η)
    (hd₁ : ∀ η ∈ Ici α, HasDerivAt d₁ (Q η * d η - S η) η)
    (hL2 : IntegrableOn (fun η => ‖d η‖ ^ 2) (Ioi α))
    (hL2' : IntegrableOn (fun η => ‖d₁ η‖ ^ 2) (Ioi α))
    (hQ : IntegrableOn (fun η => Q η * d η * conj (d η)) (Ioi α))
    (hS : IntegrableOn (fun η => S η * conj (d η)) (Ioi α)) :
    hlEnergy d d₁ Q t = (∫ η in Ioi t, S η * conj (d η)).re - (d₁ t * conj (d t)).re := by
  have hsub : Ioi t ⊆ Ioi α := Ioi_subset_Ioi ht
  have hsub' : Ici t ⊆ Ici α := Ici_subset_Ici.mpr ht
  have hI := halfline_energy_identity (α := t) (fun η hη => hd η (hsub' hη))
    (fun η hη => hd₁ η (hsub' hη)) (hL2.mono_set hsub) (hL2'.mono_set hsub) (hQ.mono_set hsub)
    (hS.mono_set hsub)
  have hdc : ContinuousOn d (Ioi t) := fun η hη =>
    (hd η (hsub' (Ioi_subset_Ici_self hη))).continuousAt.continuousWithinAt
  have hd₁c : ContinuousOn d₁ (Ioi t) := fun η hη =>
    (hd₁ η (hsub' (Ioi_subset_Ici_self hη))).continuousAt.continuousWithinAt
  have h11 : IntegrableOn (fun η => d₁ η * conj (d₁ η)) (Ioi t) := by
    refine integrableOn_mul_of_sq hd₁c (Complex.continuous_conj.comp_continuousOn hd₁c)
      measurableSet_Ioi (hL2'.mono_set hsub) ?_
    simpa only [Complex.norm_conj] using hL2'.mono_set hsub
  have hre := congrArg Complex.re hI
  have hint : IntegrableOn (fun η => d₁ η * conj (d₁ η) + Q η * d η * conj (d η)) (Ioi t) :=
    h11.add (hQ.mono_set hsub)
  have hir := integral_re hint
  simp only [RCLike.re_to_complex] at hir
  rw [← hir] at hre
  rw [Complex.sub_re] at hre
  rw [hlEnergy, ← hre]
  congr 1
  funext η
  simp only [RCLike.re_to_complex, Complex.add_re]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.re_mul_ofReal]

/-- **Energy bound with a Robin end**: if `d'(α) = θd(α) + κ`, `Re Q > 0`, then
`F(α)/2 + Re θ |d(α)|² ≤ σ/2 + |κ||d(α)|` with `σ = ∫|S|²/Re Q`. -/
theorem hlEnergy_robin {θ κ : ℂ}
    (hd : ∀ η ∈ Ici α, HasDerivAt d (d₁ η) η)
    (hd₁ : ∀ η ∈ Ici α, HasDerivAt d₁ (Q η * d η - S η) η)
    (hL2 : IntegrableOn (fun η => ‖d η‖ ^ 2) (Ioi α))
    (hL2' : IntegrableOn (fun η => ‖d₁ η‖ ^ 2) (Ioi α))
    (hQ : IntegrableOn (fun η => Q η * d η * conj (d η)) (Ioi α))
    (hS : IntegrableOn (fun η => S η * conj (d η)) (Ioi α))
    (hQpos : ∀ η ∈ Ioi α, 0 < (Q η).re)
    (hSQ : IntegrableOn (fun η => ‖S η‖ ^ 2 / (Q η).re) (Ioi α))
    (hrob : d₁ α = θ * d α + κ) :
    hlEnergy d d₁ Q α / 2 + θ.re * ‖d α‖ ^ 2 ≤
      (∫ η in Ioi α, ‖S η‖ ^ 2 / (Q η).re) / 2 + ‖κ‖ * ‖d α‖ := by
  have hE := hlEnergy_eq le_rfl hd hd₁ hL2 hL2' hQ hS
  -- `|Re∫Sd̄| ≤ ∫|S||d| ≤ (∫Re Q|d|² + ∫|S|²/Re Q)/2`
  have hdc : ContinuousOn d (Ioi α) := fun η hη =>
    (hd η (Ioi_subset_Ici_self hη)).continuousAt.continuousWithinAt
  have hQd : IntegrableOn (fun η => (Q η).re * ‖d η‖ ^ 2) (Ioi α) := by
    have := hQ.re
    refine this.congr_fun (fun η _ => ?_) measurableSet_Ioi
    simp only [RCLike.re_to_complex]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
  have hpt : ∀ η ∈ Ioi α, ‖S η * conj (d η)‖ ≤
      ((Q η).re * ‖d η‖ ^ 2 + ‖S η‖ ^ 2 / (Q η).re) / 2 := by
    intro η hη
    have hq := hQpos η hη
    rw [norm_mul, Complex.norm_conj]
    have : 0 ≤ ((Q η).re * ‖d η‖ - ‖S η‖) ^ 2 / (Q η).re := div_nonneg (sq_nonneg _) hq.le
    have e : ((Q η).re * ‖d η‖ - ‖S η‖) ^ 2 / (Q η).re =
        (Q η).re * ‖d η‖ ^ 2 + ‖S η‖ ^ 2 / (Q η).re - 2 * (‖S η‖ * ‖d η‖) := by
      field_simp; ring
    linarith
  have hint : (∫ η in Ioi α, S η * conj (d η)).re ≤
      ((∫ η in Ioi α, (Q η).re * ‖d η‖ ^ 2) + ∫ η in Ioi α, ‖S η‖ ^ 2 / (Q η).re) / 2 := by
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    rw [← integral_add hQd hSQ, ← integral_div]
    exact setIntegral_mono_on hS.norm ((hQd.add hSQ).div_const 2) measurableSet_Ioi hpt
  have hF1 : ∫ η in Ioi α, (Q η).re * ‖d η‖ ^ 2 ≤ hlEnergy d d₁ Q α := by
    rw [hlEnergy, integral_add hL2' hQd]
    have : 0 ≤ ∫ η in Ioi α, ‖d₁ η‖ ^ 2 := setIntegral_nonneg measurableSet_Ioi fun η _ => sq_nonneg _
    linarith
  have hbd : -(d₁ α * conj (d α)).re ≤ -(θ.re * ‖d α‖ ^ 2) + ‖κ‖ * ‖d α‖ := by
    rw [hrob, add_mul, Complex.add_re, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.re_mul_ofReal]
    have : -(κ * conj (d α)).re ≤ ‖κ‖ * ‖d α‖ := by
      have h1 := Complex.abs_re_le_norm (κ * conj (d α))
      rw [norm_mul, Complex.norm_conj] at h1
      linarith [neg_abs_le (κ * conj (d α)).re]
    linarith
  linarith

/-- `F(α)` bounded through a Robin end and a trace bound `|d(α)|² ≤ T·F(α)`: if
`F/2 + Re θ|d(α)|² ≤ σ/2 + |κ||d(α)|`, `Re θ ≥ 0`, `|d(α)| ≤ √T √F`, then
`√F ≤ 2|κ|√T + √σ`. -/
lemma sqrt_energy_le {F σ θr k dα T : ℝ} (hF : 0 ≤ F) (hσ : 0 ≤ σ) (hθ : 0 ≤ θr) (hk : 0 ≤ k)
    (hT : 0 ≤ T) (hdα : 0 ≤ dα) (h : F / 2 + θr * dα ^ 2 ≤ σ / 2 + k * dα)
    (htr : dα ≤ Real.sqrt T * Real.sqrt F) :
    Real.sqrt F ≤ 2 * k * Real.sqrt T + Real.sqrt σ := by
  have h1 : F ≤ σ + 2 * k * dα := by nlinarith [mul_nonneg hθ (sq_nonneg dα)]
  have h2 : F ≤ σ + 2 * k * Real.sqrt T * Real.sqrt F := by
    nlinarith [mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ 2 * k)]
  set s := Real.sqrt F with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = F := Real.sq_sqrt hF
  set b := k * Real.sqrt T with hb
  have hb0 : 0 ≤ b := by positivity
  have h3 : s ^ 2 ≤ σ + 2 * b * s := by rw [hss]; nlinarith
  have hσs : σ = Real.sqrt σ ^ 2 := (Real.sq_sqrt hσ).symm
  have hσ0 : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (s - 2 * b - Real.sqrt σ)]

/-- **The energy bound with a Robin end and a local mass**: if `d'(α) = θd(α) + κ` with
`Re θ ≥ 0`, `Re Q > 0` on `(α, ∞)` and `Re Q ≥ c > 0` on `[h, h + ℓ]` (`α ≤ h`), then
`√F(α) ≤ 2|κ|√T + √σ` with `√T = (ℓc)^{-1/2} + (h + ℓ - α)^{1/2}` and `σ = ∫|S|²/Re Q`. -/
theorem hlEnergy_robin_trace {θ κ : ℂ} {h ℓ c : ℝ} (hαh : α ≤ h) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hd : ∀ η ∈ Ici α, HasDerivAt d (d₁ η) η)
    (hd₁ : ∀ η ∈ Ici α, HasDerivAt d₁ (Q η * d η - S η) η)
    (hL2 : IntegrableOn (fun η => ‖d η‖ ^ 2) (Ioi α))
    (hL2' : IntegrableOn (fun η => ‖d₁ η‖ ^ 2) (Ioi α))
    (hQ : IntegrableOn (fun η => Q η * d η * conj (d η)) (Ioi α))
    (hS : IntegrableOn (fun η => S η * conj (d η)) (Ioi α))
    (hQpos : ∀ η ∈ Ioi α, 0 < (Q η).re)
    (hQc : ∀ η ∈ Icc h (h + ℓ), c ≤ (Q η).re)
    (hSQ : IntegrableOn (fun η => ‖S η‖ ^ 2 / (Q η).re) (Ioi α))
    (hrob : d₁ α = θ * d α + κ) (hθ : 0 ≤ θ.re) :
    Real.sqrt (hlEnergy d d₁ Q α) ≤
      2 * ‖κ‖ * ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (h + ℓ - α)) +
        Real.sqrt (∫ η in Ioi α, ‖S η‖ ^ 2 / (Q η).re) := by
  have hR := hlEnergy_robin hd hd₁ hL2 hL2' hQ hS hQpos hSQ hrob
  set F := hlEnergy d d₁ Q α with hF
  have hQd : IntegrableOn (fun η => (Q η).re * ‖d η‖ ^ 2) (Ioi α) := by
    refine hQ.re.congr_fun (fun η _ => ?_) measurableSet_Ioi
    simp only [RCLike.re_to_complex]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
  have hQd0 : 0 ≤ᵐ[volume.restrict (Ioi α)] fun η => (Q η).re * ‖d η‖ ^ 2 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun η hη => mul_nonneg (hQpos η hη).le (sq_nonneg _)
  have hd10 : 0 ≤ᵐ[volume.restrict (Ioi α)] fun η => ‖d₁ η‖ ^ 2 :=
    Eventually.of_forall fun η => sq_nonneg _
  have hF0 : 0 ≤ F := by
    rw [hF, hlEnergy]
    refine setIntegral_nonneg measurableSet_Ioi fun η hη => ?_
    have := hQpos η hη
    positivity
  have hσ0 : 0 ≤ ∫ η in Ioi α, ‖S η‖ ^ 2 / (Q η).re :=
    setIntegral_nonneg measurableSet_Ioi fun η hη => div_nonneg (sq_nonneg _) (hQpos η hη).le
  have hFsplit : F = (∫ η in Ioi α, ‖d₁ η‖ ^ 2) + ∫ η in Ioi α, (Q η).re * ‖d η‖ ^ 2 := by
    rw [hF, hlEnergy, integral_add hL2' hQd]
  have hI10 : 0 ≤ ∫ η in Ioi α, ‖d₁ η‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun η _ => sq_nonneg _
  have hIQ0 : 0 ≤ ∫ η in Ioi α, (Q η).re * ‖d η‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun η hη => mul_nonneg (hQpos η hη).le (sq_nonneg _)
  -- the trace bound
  have hd₁c : ContinuousOn d₁ (Ici α) := fun η hη => (hd₁ η hη).continuousAt.continuousWithinAt
  have htr := trace_bound_len (d := d) (d₁ := d₁) hαh hℓ
    (fun η hη => hd η hη.1) (hd₁c.mono Icc_subset_Ici_self)
  have hsubI : Ioc h (h + ℓ) ⊆ Ioi α := fun η hη => lt_of_le_of_lt hαh hη.1
  have hsubI' : Ioc α (h + ℓ) ⊆ Ioi α := fun η hη => hη.1
  have hint1 : ∫ η in h..(h + ℓ), ‖d η‖ ^ 2 ≤ F / c := by
    rw [intervalIntegral.integral_of_le (by linarith), le_div_iff₀ hc, ← integral_mul_const]
    calc ∫ η in Ioc h (h + ℓ), ‖d η‖ ^ 2 * c ≤ ∫ η in Ioc h (h + ℓ), (Q η).re * ‖d η‖ ^ 2 := by
          refine setIntegral_mono_on ((hL2.mono_set hsubI).mul_const c) (hQd.mono_set hsubI)
            measurableSet_Ioc fun η hη => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hQc η (Ioc_subset_Icc_self hη)) (sq_nonneg _)
      _ ≤ ∫ η in Ioi α, (Q η).re * ‖d η‖ ^ 2 :=
          setIntegral_mono_set hQd hQd0 (ae_of_all _ hsubI)
      _ ≤ F := by linarith
  have hint2 : ∫ η in α..(h + ℓ), ‖d₁ η‖ ^ 2 ≤ F := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ η in Ioc α (h + ℓ), ‖d₁ η‖ ^ 2 ≤ ∫ η in Ioi α, ‖d₁ η‖ ^ 2 :=
          setIntegral_mono_set hL2' hd10 (ae_of_all _ hsubI')
      _ ≤ F := by linarith
  have hsc : 0 < ℓ * c := mul_pos hℓ hc
  have hT : ‖d α‖ ≤ ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (h + ℓ - α)) * Real.sqrt F := by
    refine htr.trans ?_
    have h1 : Real.sqrt (∫ η in h..(h + ℓ), ‖d η‖ ^ 2) ≤ Real.sqrt (F / c) := Real.sqrt_le_sqrt hint1
    have h2 : Real.sqrt (∫ η in α..(h + ℓ), ‖d₁ η‖ ^ 2) ≤ Real.sqrt F := Real.sqrt_le_sqrt hint2
    have e : (Real.sqrt ℓ)⁻¹ * Real.sqrt (F / c) = (Real.sqrt (ℓ * c))⁻¹ * Real.sqrt F := by
      rw [Real.sqrt_div' _ hc.le, Real.sqrt_mul hℓ.le, mul_inv]
      field_simp
    calc (Real.sqrt ℓ)⁻¹ * Real.sqrt (∫ η in h..(h + ℓ), ‖d η‖ ^ 2) +
          Real.sqrt (h + ℓ - α) * Real.sqrt (∫ η in α..(h + ℓ), ‖d₁ η‖ ^ 2)
        ≤ (Real.sqrt ℓ)⁻¹ * Real.sqrt (F / c) + Real.sqrt (h + ℓ - α) * Real.sqrt F :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.sqrt_nonneg _)))
            (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      _ = _ := by rw [e]; ring
  have hT' : ‖d α‖ ≤ Real.sqrt (((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (h + ℓ - α)) ^ 2) *
      Real.sqrt F := by
    rw [Real.sqrt_sq (by positivity)]; exact hT
  have := sqrt_energy_le hF0 hσ0 hθ (norm_nonneg κ) (sq_nonneg _) (norm_nonneg (d α)) hR hT'
  rw [Real.sqrt_sq (by positivity)] at this
  exact this

/-- The energy has derivative `-(|d'|² + Re Q|d|²)`. -/
theorem hlEnergy_hasDerivAt {t : ℝ} (ht : α < t)
    (hd : ∀ η ∈ Ici α, HasDerivAt d (d₁ η) η)
    (hd₁ : ∀ η ∈ Ici α, HasDerivAt d₁ (Q η * d η - S η) η)
    (hQc : ContinuousOn Q (Ici α))
    (hf : IntegrableOn (fun η => ‖d₁ η‖ ^ 2 + (Q η).re * ‖d η‖ ^ 2) (Ioi α)) :
    HasDerivAt (hlEnergy d d₁ Q) (-(‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2)) t := by
  set f : ℝ → ℝ := fun η => ‖d₁ η‖ ^ 2 + (Q η).re * ‖d η‖ ^ 2 with hfdef
  have hfc : ContinuousOn f (Ici α) := by
    have hdc : ContinuousOn d (Ici α) := fun η hη => (hd η hη).continuousAt.continuousWithinAt
    have hd₁c : ContinuousOn d₁ (Ici α) := fun η hη => (hd₁ η hη).continuousAt.continuousWithinAt
    exact (hd₁c.norm.pow 2).add ((Complex.continuous_re.comp_continuousOn hQc).mul (hdc.norm.pow 2))
  -- `F(s) = ∫_{Ioi α} f - ∫_α^s f` near `t`
  have hrep : ∀ s, α ≤ s → hlEnergy d d₁ Q s = (∫ η in Ioi α, f η) - ∫ η in α..s, f η := by
    intro s hs
    have hU : Ioi α = Ioc α s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs).symm
    rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hs)),
      intervalIntegral.integral_of_le hs, hlEnergy]
    ring
  have hderI : HasDerivAt (fun s => ∫ η in α..s, f η) (f t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hfc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le |>.mono_set
        (by rw [uIcc_of_le ht.le])
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hfc.mono Ioi_subset_Ici_self) t ht
    · exact (hfc t (le_of_lt ht)).continuousAt (Ici_mem_nhds ht)
  have hev : (fun s => (∫ η in Ioi α, f η) - ∫ η in α..s, f η) =ᶠ[𝓝 t] hlEnergy d d₁ Q :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => (hrep s (le_of_lt hs)).symm
  exact ((hasDerivAt_const t _).sub hderI).congr_of_eventuallyEq hev.symm |>.congr_deriv
    (by simp [hfdef])

/-- **Exponential decay of the energy (Agmon, by Grönwall)**: where `Re Q ≥ c > 0`, the
energy of a solution of `-d'' + Qd = S` decays at the rate `√c`, provided the source energy
`σ(s) = ∫_s^∞|S|²/Re Q` decays at a rate `γ ≥ 2√c`. -/
theorem hlEnergy_decay {c γ t₀ t₁ σ₀ : ℝ} (hc : 0 < c) (hγ : 2 * Real.sqrt c ≤ γ)
    (hαt₀ : α < t₀) (hσ₀ : 0 ≤ σ₀)
    (hd : ∀ η ∈ Ici α, HasDerivAt d (d₁ η) η)
    (hd₁ : ∀ η ∈ Ici α, HasDerivAt d₁ (Q η * d η - S η) η)
    (hQcont : ContinuousOn Q (Ici α))
    (hL2 : IntegrableOn (fun η => ‖d η‖ ^ 2) (Ioi α))
    (hL2' : IntegrableOn (fun η => ‖d₁ η‖ ^ 2) (Ioi α))
    (hQ : IntegrableOn (fun η => Q η * d η * conj (d η)) (Ioi α))
    (hS : IntegrableOn (fun η => S η * conj (d η)) (Ioi α))
    (hQpos : ∀ η ∈ Ioi α, 0 < (Q η).re)
    (hQc : ∀ η ∈ Icc t₀ t₁, c ≤ (Q η).re)
    (hSQ : IntegrableOn (fun η => ‖S η‖ ^ 2 / (Q η).re) (Ioi α))
    (hσ : ∀ s ∈ Icc t₀ t₁, ∫ η in Ioi s, ‖S η‖ ^ 2 / (Q η).re ≤ σ₀ * Real.exp (-γ * (s - t₀))) :
    ∀ t ∈ Icc t₀ t₁, hlEnergy d d₁ Q t ≤
      (hlEnergy d d₁ Q t₀ + σ₀) * Real.exp (-(Real.sqrt c) * (t - t₀)) := by
  set k := Real.sqrt c with hk
  have hk0 : 0 < k := Real.sqrt_pos.mpr hc
  have hkk : k * k = c := Real.mul_self_sqrt hc.le
  have hγk : 0 < γ - k := by linarith
  have hQd : IntegrableOn (fun η => (Q η).re * ‖d η‖ ^ 2) (Ioi α) := by
    refine hQ.re.congr_fun (fun η _ => ?_) measurableSet_Ioi
    simp only [RCLike.re_to_complex]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
  have hf : IntegrableOn (fun η => ‖d₁ η‖ ^ 2 + (Q η).re * ‖d η‖ ^ 2) (Ioi α) := hL2'.add hQd
  -- pointwise: `F(s) ≤ σ(s) + f(s)/k` on `[t₀, t₁]`
  have hpt : ∀ s ∈ Icc t₀ t₁, hlEnergy d d₁ Q s ≤
      (∫ η in Ioi s, ‖S η‖ ^ 2 / (Q η).re) + (‖d₁ s‖ ^ 2 + (Q s).re * ‖d s‖ ^ 2) / k := by
    intro s hs
    have hαs : α ≤ s := hαt₀.le.trans hs.1
    have hsub : Ioi s ⊆ Ioi α := Ioi_subset_Ioi hαs
    have hE := hlEnergy_eq hαs hd hd₁ hL2 hL2' hQ hS
    have hpt' : ∀ η ∈ Ioi s, ‖S η * conj (d η)‖ ≤
        ((Q η).re * ‖d η‖ ^ 2 + ‖S η‖ ^ 2 / (Q η).re) / 2 := by
      intro η hη
      have hq := hQpos η (hsub hη)
      rw [norm_mul, Complex.norm_conj]
      have : 0 ≤ ((Q η).re * ‖d η‖ - ‖S η‖) ^ 2 / (Q η).re := div_nonneg (sq_nonneg _) hq.le
      have e : ((Q η).re * ‖d η‖ - ‖S η‖) ^ 2 / (Q η).re =
          (Q η).re * ‖d η‖ ^ 2 + ‖S η‖ ^ 2 / (Q η).re - 2 * (‖S η‖ * ‖d η‖) := by
        field_simp; ring
      linarith
    have hint : (∫ η in Ioi s, S η * conj (d η)).re ≤
        ((∫ η in Ioi s, (Q η).re * ‖d η‖ ^ 2) + ∫ η in Ioi s, ‖S η‖ ^ 2 / (Q η).re) / 2 := by
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      rw [← integral_add (hQd.mono_set hsub) (hSQ.mono_set hsub), ← integral_div]
      exact setIntegral_mono_on (hS.mono_set hsub).norm
        (((hQd.mono_set hsub).add (hSQ.mono_set hsub)).div_const 2) measurableSet_Ioi hpt'
    have hF1 : ∫ η in Ioi s, (Q η).re * ‖d η‖ ^ 2 ≤ hlEnergy d d₁ Q s := by
      rw [hlEnergy, integral_add (hL2'.mono_set hsub) (hQd.mono_set hsub)]
      have : 0 ≤ ∫ η in Ioi s, ‖d₁ η‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi fun η _ => sq_nonneg _
      linarith
    have hbd : -(d₁ s * conj (d s)).re ≤ ‖d₁ s‖ * ‖d s‖ := by
      have h1 := Complex.abs_re_le_norm (d₁ s * conj (d s))
      rw [norm_mul, Complex.norm_conj] at h1
      linarith [neg_abs_le (d₁ s * conj (d s)).re]
    have hamgm : 2 * (‖d₁ s‖ * ‖d s‖) ≤ (‖d₁ s‖ ^ 2 + (Q s).re * ‖d s‖ ^ 2) / k := by
      rw [le_div_iff₀ hk0]
      have hQs := hQc s hs
      have : 0 ≤ (‖d₁ s‖ - k * ‖d s‖) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hQs (sq_nonneg ‖d s‖)]
    linarith
  -- the Grönwall function
  set F := hlEnergy d d₁ Q with hFdef
  set Ψ : ℝ → ℝ := fun t => Real.exp (k * (t - t₀)) * F t +
    k * σ₀ / (γ - k) * Real.exp ((k - γ) * (t - t₀)) with hΨ
  have hFd : ∀ t, α < t → HasDerivAt F (-(‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2)) t :=
    fun t ht => hlEnergy_hasDerivAt ht hd hd₁ hQcont hf
  have hΨd : ∀ t, α < t → HasDerivAt Ψ (Real.exp (k * (t - t₀)) * (k * F t -
      (‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2)) + k * σ₀ / (γ - k) * ((k - γ) *
        Real.exp ((k - γ) * (t - t₀)))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.exp (k * (t - t₀))) (Real.exp (k * (t - t₀)) * k) t := by
      have := ((hasDerivAt_id t).sub_const t₀).const_mul k
      simpa using this.exp
    have h2 : HasDerivAt (fun t => Real.exp ((k - γ) * (t - t₀)))
        (Real.exp ((k - γ) * (t - t₀)) * (k - γ)) t := by
      have := ((hasDerivAt_id t).sub_const t₀).const_mul (k - γ)
      simpa using this.exp
    have := (h1.mul (hFd t ht)).add (h2.const_mul (k * σ₀ / (γ - k)))
    convert this using 1
    ring
  have hΨc : ContinuousOn Ψ (Icc t₀ t₁) := fun t ht =>
    (hΨd t (hαt₀.trans_le ht.1)).continuousAt.continuousWithinAt
  have hanti : AntitoneOn Ψ (Icc t₀ t₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hΨc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hΨd t (hαt₀.trans ht.1)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hts : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
      have hp := hpt t hts
      have hs := hσ t hts
      have he : Real.exp (k * (t - t₀)) * Real.exp (-γ * (t - t₀)) =
          Real.exp ((k - γ) * (t - t₀)) := by rw [← Real.exp_add]; ring_nf
      have hE0 : 0 < Real.exp (k * (t - t₀)) := Real.exp_pos _
      have key : k * F t - (‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2) ≤ k * (σ₀ * Real.exp (-γ * (t - t₀))) := by
        have := mul_le_mul_of_nonneg_left hp hk0.le
        rw [mul_add, mul_div_cancel₀ _ hk0.ne'] at this
        nlinarith [mul_le_mul_of_nonneg_left hs hk0.le]
      have : Real.exp (k * (t - t₀)) * (k * F t - (‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2)) ≤
          k * σ₀ * Real.exp ((k - γ) * (t - t₀)) := by
        calc _ ≤ Real.exp (k * (t - t₀)) * (k * (σ₀ * Real.exp (-γ * (t - t₀)))) :=
              mul_le_mul_of_nonneg_left key hE0.le
          _ = k * σ₀ * (Real.exp (k * (t - t₀)) * Real.exp (-γ * (t - t₀))) := by ring
          _ = _ := by rw [he]
      have e2 : k * σ₀ / (γ - k) * ((k - γ) * Real.exp ((k - γ) * (t - t₀))) =
          -(k * σ₀ * Real.exp ((k - γ) * (t - t₀))) := by
        field_simp; ring
      linarith
  intro t ht
  have h1 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [hΨ, sub_self, mul_zero, Real.exp_zero, one_mul, mul_one] at h1
  have hE0 : 0 < Real.exp (k * (t - t₀)) := Real.exp_pos _
  have h2 : 0 ≤ k * σ₀ / (γ - k) * Real.exp ((k - γ) * (t - t₀)) := by positivity
  have h3 : k * σ₀ / (γ - k) ≤ σ₀ := by
    rw [div_le_iff₀ hγk]; nlinarith
  have h4 : Real.exp (k * (t - t₀)) * F t ≤ F t₀ + σ₀ := by linarith
  have h5 : Real.exp (-k * (t - t₀)) * Real.exp (k * (t - t₀)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc F t = Real.exp (-k * (t - t₀)) * (Real.exp (k * (t - t₀)) * F t) := by
        rw [← mul_assoc, h5, one_mul]
    _ ≤ Real.exp (-k * (t - t₀)) * (F t₀ + σ₀) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = _ := by ring

end HalfLine

end ThermoBlowup
