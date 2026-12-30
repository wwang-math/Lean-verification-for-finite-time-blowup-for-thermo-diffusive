/-
Copyright (c) 2026. All rights reserved.

# The fuel comparison by energy (low-annulus reduction `lowv4:reduction`, Step 3)

On the cut half-line `[-Z, ∞)` let `W'' = QW - σ` with a Robin end `W'(-Z) = θW(-Z) + κ`,
`|κ| ≤ ε|W(-Z)|`, `Re θ ≥ ε`, and let `W₀ = R₀σ` be the limiting solution (`idealSol`), with `σ`
supported in `[-Z, Z]`. The difference `d = W - W₀` solves `d'' = Qd - S`, `S = (q - Q)W₀`, with
`d'(-Z) = θ'd(-Z) + κ'`, `Re θ' ≥ 0`, `|κ'| ≤ (|θ| + |θ₀| + ε)|W₀(-Z)|`
(`θ₀ = u₋'(-Z)/u₋(-Z)`). The half-line energy bound with a local mass (`hlEnergy_robin_trace`)
gives (`energy_compare`)
`√F ≤ 2(|θ| + |θ₀| + ε)|W₀(-Z)|((ℓc)^{-1/2} + (h + ℓ + Z)^{1/2}) + (∫ρ|W₀|²)^{1/2}`
whenever `|Q - q|² ≤ ρ Re Q`, and the trace bounds turn the energy into
`sup_{[-Z,Z]}|d| ≤ ((ℓc)^{-1/2} + (2Z + ℓ)^{1/2})√F` (`energy_sup`). This replaces the
paper's Kato domination and the finite-barrier Green function (equations
`transv4:domination`, `transv4:fuelcompare`, `transv4:boundarycompare`).
-/
import ThermoBlowup.RedIdeal
import ThermoBlowup.RedEnergy
import ThermoBlowup.InnerCountScalar
import ThermoBlowup.MomentsCold

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

namespace ThermoBlowup

section Compare

variable {Z : ℝ} {W W₁ Q σ : ℝ → ℂ} {ρ : ℝ → ℝ}

/-- The left Robin coefficient of the limiting solution: `W₀'(-Z) = θ₀W₀(-Z)`. -/
lemma idealSolD_left_robin (hZ : 0 ≤ Z) (hσ : Continuous σ) (hsupp : ∀ t, t ∉ Icc (-Z) Z → σ t = 0) :
    idealSolD σ (-Z) Z (-Z) = ((uMinus' (-Z) / uMinus (-Z) : ℝ) : ℂ) * idealSol σ (-Z) Z (-Z) := by
  obtain ⟨h1, h2⟩ := idealSol_left hsupp (le_refl (-Z)) (by linarith) hσ
  rw [h1, h2]
  have hu : (uMinus (-Z) : ℂ) ≠ 0 := by exact_mod_cast (uMinus_pos _).ne'
  push_cast
  field_simp

/-- A product bound used for integrability: `‖Q‖|d|² ≤ 2‖Q‖(|W|² + |W₀|²)`. -/
lemma norm_sub_sq_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have := norm_sub_le u v
  nlinarith [norm_nonneg (u - v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]

/-- The squared integrability of a difference. -/
lemma integrableOn_norm_sub_sq {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℂ}
    (hfc : ContinuousOn f s) (hgc : ContinuousOn g s)
    (hf : IntegrableOn (fun η => ‖f η‖ ^ 2) s) (hg : IntegrableOn (fun η => ‖g η‖ ^ 2) s) :
    IntegrableOn (fun η => ‖f η - g η‖ ^ 2) s := by
  refine Integrable.mono' ((hf.add hg).const_mul 2) ?_ ?_
  · exact ((continuous_norm.comp_continuousOn (hfc.sub hgc)).pow 2).aestronglyMeasurable hs
  · refine (ae_restrict_iff' hs).mpr (Eventually.of_forall fun η _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le _ _

/-- The weighted squared integrability of a difference. -/
lemma integrableOn_weight_norm_sub_sq {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℂ} {w : ℝ → ℝ}
    (hw0 : ∀ η ∈ s, 0 ≤ w η) (hwc : ContinuousOn w s)
    (hfc : ContinuousOn f s) (hgc : ContinuousOn g s)
    (hf : IntegrableOn (fun η => w η * ‖f η‖ ^ 2) s) (hg : IntegrableOn (fun η => w η * ‖g η‖ ^ 2) s) :
    IntegrableOn (fun η => w η * ‖f η - g η‖ ^ 2) s := by
  refine Integrable.mono' ((hf.add hg).const_mul 2) ?_ ?_
  · exact (hwc.mul ((continuous_norm.comp_continuousOn (hfc.sub hgc)).pow 2)).aestronglyMeasurable hs
  · refine (ae_restrict_iff' hs).mpr (Eventually.of_forall fun η hη => ?_)
    have h0 := hw0 η hη
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    have := norm_sub_sq_le (f η) (g η)
    simp only [Pi.add_apply]
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **The fuel comparison by energy** (equations `transv4:fuelcompare`,
`transv4:boundarycompare`, by energy instead of Kato domination). -/
theorem energy_compare {h ℓ c ε : ℝ} {θ κ : ℂ} (hZ : 0 ≤ Z) (hh : -Z ≤ h) (hℓ : 0 < ℓ)
    (hc : 0 < c) (hε : 0 ≤ ε)
    (hW : ∀ η ∈ Ici (-Z), HasDerivAt W (W₁ η) η)
    (hW₁ : ∀ η ∈ Ici (-Z), HasDerivAt W₁ (Q η * W η - σ η) η)
    (hσ : Continuous σ) (hsupp : ∀ t, t ∉ Icc (-Z) Z → σ t = 0)
    (hQc : ContinuousOn Q (Ioi (-Z)))
    (hW2 : IntegrableOn (fun η => ‖W η‖ ^ 2) (Ioi (-Z)))
    (hW12 : IntegrableOn (fun η => ‖W₁ η‖ ^ 2) (Ioi (-Z)))
    (hQW : IntegrableOn (fun η => ‖Q η‖ * ‖W η‖ ^ 2) (Ioi (-Z)))
    (hW02 : IntegrableOn (fun η => ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi (-Z)))
    (hW012 : IntegrableOn (fun η => ‖idealSolD σ (-Z) Z η‖ ^ 2) (Ioi (-Z)))
    (hQW0 : IntegrableOn (fun η => ‖Q η‖ * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi (-Z)))
    (hQpos : ∀ η ∈ Ioi (-Z), 0 < (Q η).re)
    (hQmass : ∀ η ∈ Icc h (h + ℓ), c ≤ (Q η).re)
    (hρ : ∀ η ∈ Ioi (-Z), ‖Q η - innerQ η‖ ^ 2 ≤ ρ η * (Q η).re)
    (hρW0 : IntegrableOn (fun η => ρ η * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi (-Z)))
    (hrob : W₁ (-Z) = θ * W (-Z) + κ) (hκ : ‖κ‖ ≤ ε * ‖W (-Z)‖) (hθ : ε ≤ θ.re) :
    Real.sqrt (hlEnergy (fun η => W η - idealSol σ (-Z) Z η)
        (fun η => W₁ η - idealSolD σ (-Z) Z η) Q (-Z)) ≤
      2 * ((‖θ‖ + |uMinus' (-Z) / uMinus (-Z)| + ε) * ‖idealSol σ (-Z) Z (-Z)‖) *
        ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (h + ℓ - -Z)) +
      Real.sqrt (∫ η in Ioi (-Z), ρ η * ‖idealSol σ (-Z) Z η‖ ^ 2) := by
  set W₀ := idealSol σ (-Z) Z with hW₀
  set W₀₁ := idealSolD σ (-Z) Z with hW₀₁
  set d : ℝ → ℂ := fun η => W η - W₀ η with hd
  set d₁ : ℝ → ℂ := fun η => W₁ η - W₀₁ η with hd₁
  set S : ℝ → ℂ := fun η => ((innerQ η : ℂ) - Q η) * W₀ η with hS
  have hsub : Ioi (-Z) ⊆ Ici (-Z) := Ioi_subset_Ici_self
  have hWc : ContinuousOn W (Ioi (-Z)) := fun η hη =>
    (hW η (hsub hη)).continuousAt.continuousWithinAt
  have hW₁c : ContinuousOn W₁ (Ioi (-Z)) := fun η hη =>
    (hW₁ η (hsub hη)).continuousAt.continuousWithinAt
  have hW₀c : Continuous W₀ := continuous_idealSol hσ
  have hW₀₁c : Continuous W₀₁ := continuous_idealSolD hσ
  have hqc : Continuous fun η => (innerQ η : ℂ) := Complex.continuous_ofReal.comp continuous_innerQ
  -- the equation of the difference
  have hdd : ∀ η ∈ Ici (-Z), HasDerivAt d (d₁ η) η := fun η hη =>
    (hW η hη).sub (hasDerivAt_idealSol hσ η)
  have hdd₁ : ∀ η ∈ Ici (-Z), HasDerivAt d₁ (Q η * d η - S η) η := by
    intro η hη
    refine ((hW₁ η hη).sub (hasDerivAt_idealSolD hσ η)).congr_deriv ?_
    simp only [hd, hS, hW₀]
    ring
  -- integrability
  have hd2 : IntegrableOn (fun η => ‖d η‖ ^ 2) (Ioi (-Z)) :=
    integrableOn_norm_sub_sq measurableSet_Ioi hWc hW₀c.continuousOn hW2 hW02
  have hd12 : IntegrableOn (fun η => ‖d₁ η‖ ^ 2) (Ioi (-Z)) :=
    integrableOn_norm_sub_sq measurableSet_Ioi hW₁c hW₀₁c.continuousOn hW12 hW012
  have hQd : IntegrableOn (fun η => ‖Q η‖ * ‖d η‖ ^ 2) (Ioi (-Z)) :=
    integrableOn_weight_norm_sub_sq measurableSet_Ioi (fun _ _ => norm_nonneg _)
      (continuous_norm.comp_continuousOn hQc) hWc hW₀c.continuousOn hQW hQW0
  have hQdd : IntegrableOn (fun η => Q η * d η * conj (d η)) (Ioi (-Z)) := by
    refine Integrable.mono' hQd ?_ ?_
    · exact ((hQc.mul (hWc.sub hW₀c.continuousOn)).mul
        (Complex.continuous_conj.comp_continuousOn (hWc.sub hW₀c.continuousOn))).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      simp only [hd]
      nlinarith [norm_nonneg (Q η), norm_nonneg (W η - W₀ η)]
  have hqle : ∀ η, ‖(innerQ η : ℂ)‖ ≤ 1 := fun η => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (innerQ_pos' η)]
    linarith [innerQ_le_half η]
  have hSd : IntegrableOn (fun η => S η * conj (d η)) (Ioi (-Z)) := by
    have hint : IntegrableOn (fun η => (‖Q η‖ + 1) * (‖W₀ η‖ ^ 2 + ‖d η‖ ^ 2)) (Ioi (-Z)) := by
      have e : (fun η => (‖Q η‖ + 1) * (‖W₀ η‖ ^ 2 + ‖d η‖ ^ 2)) =
          fun η => ‖Q η‖ * ‖W₀ η‖ ^ 2 + ‖Q η‖ * ‖d η‖ ^ 2 + ‖W₀ η‖ ^ 2 + ‖d η‖ ^ 2 := by
        funext η; ring
      rw [e]
      exact ((hQW0.add hQd).add hW02).add hd2
    refine Integrable.mono' hint ?_ ?_
    · exact (((hqc.continuousOn.sub hQc).mul hW₀c.continuousOn).mul
        (Complex.continuous_conj.comp_continuousOn (hWc.sub hW₀c.continuousOn))).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η _ => ?_)
      simp only [hS, hd]
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have h1 : ‖(innerQ η : ℂ) - Q η‖ ≤ ‖Q η‖ + 1 := by
        have := norm_sub_le (innerQ η : ℂ) (Q η)
        linarith [hqle η]
      have h2 : ‖W₀ η‖ * ‖W η - W₀ η‖ ≤ ‖W₀ η‖ ^ 2 + ‖W η - W₀ η‖ ^ 2 := by
        nlinarith [sq_nonneg (‖W₀ η‖ - ‖W η - W₀ η‖), norm_nonneg (W₀ η),
          norm_nonneg (W η - W₀ η)]
      calc ‖(innerQ η : ℂ) - Q η‖ * ‖W₀ η‖ * ‖W η - W₀ η‖ =
            ‖(innerQ η : ℂ) - Q η‖ * (‖W₀ η‖ * ‖W η - W₀ η‖) := by ring
        _ ≤ (‖Q η‖ + 1) * (‖W₀ η‖ ^ 2 + ‖W η - W₀ η‖ ^ 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
  -- the source energy
  have hSQpt : ∀ η ∈ Ioi (-Z), ‖S η‖ ^ 2 / (Q η).re ≤ ρ η * ‖W₀ η‖ ^ 2 := by
    intro η hη
    have hQp := hQpos η hη
    simp only [hS]
    rw [norm_mul, mul_pow, div_le_iff₀ hQp]
    have h1 : ‖(innerQ η : ℂ) - Q η‖ ^ 2 ≤ ρ η * (Q η).re := by
      rw [norm_sub_rev]; exact hρ η hη
    calc ‖(innerQ η : ℂ) - Q η‖ ^ 2 * ‖W₀ η‖ ^ 2 ≤ ρ η * (Q η).re * ‖W₀ η‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ρ η * ‖W₀ η‖ ^ 2 * (Q η).re := by ring
  have hSQ : IntegrableOn (fun η => ‖S η‖ ^ 2 / (Q η).re) (Ioi (-Z)) := by
    refine Integrable.mono' hρW0 ?_ ?_
    · refine (((continuous_norm.comp_continuousOn
        ((hqc.continuousOn.sub hQc).mul hW₀c.continuousOn)).pow 2).div
        (Complex.continuous_re.comp_continuousOn hQc) fun η hη => (hQpos η hη).ne').aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η hη => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hQpos η hη).le)]
      exact hSQpt η hη
  have hSQle : ∫ η in Ioi (-Z), ‖S η‖ ^ 2 / (Q η).re ≤ ∫ η in Ioi (-Z), ρ η * ‖W₀ η‖ ^ 2 :=
    setIntegral_mono_on hSQ hρW0 measurableSet_Ioi hSQpt
  -- the Robin end of the difference
  set θ₀ : ℝ := uMinus' (-Z) / uMinus (-Z) with hθ₀
  have hW₀rob : W₀₁ (-Z) = (θ₀ : ℂ) * W₀ (-Z) := idealSolD_left_robin hZ hσ hsupp
  set ε' : ℂ := if W (-Z) = 0 then 0 else κ / W (-Z) with hε'
  have hκε : κ = ε' * W (-Z) := by
    by_cases h0 : W (-Z) = 0
    · have : ‖κ‖ ≤ 0 := by rw [h0, norm_zero, mul_zero] at hκ; exact hκ
      rw [norm_le_zero_iff.mp this, hε', if_pos h0, h0, mul_zero]
    · rw [hε', if_neg h0]; field_simp
  have hε'n : ‖ε'‖ ≤ ε := by
    by_cases h0 : W (-Z) = 0
    · rw [hε', if_pos h0, norm_zero]; exact hε
    · rw [hε', if_neg h0, norm_div, div_le_iff₀ (norm_pos_iff.mpr h0)]; exact hκ
  have hdrob : d₁ (-Z) = (θ + ε') * d (-Z) + (θ + ε' - θ₀) * W₀ (-Z) := by
    simp only [hd₁, hd]
    rw [hrob, hW₀rob, hκε]
    ring
  have hθ' : 0 ≤ (θ + ε').re := by
    have := Complex.abs_re_le_norm ε'
    rw [Complex.add_re]
    have := neg_abs_le ε'.re
    linarith
  have hT := hlEnergy_robin_trace (α := -Z) hh hℓ hc hdd hdd₁ hd2 hd12 hQdd hSd hQpos hQmass hSQ
    hdrob hθ'
  have hκ' : ‖(θ + ε' - θ₀) * W₀ (-Z)‖ ≤ (‖θ‖ + |θ₀| + ε) * ‖W₀ (-Z)‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖θ + ε' - (θ₀ : ℂ)‖ ≤ ‖θ + ε'‖ + ‖(θ₀ : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖θ‖ + ‖ε'‖ + |θ₀| := by
          rw [Complex.norm_real, Real.norm_eq_abs]; gcongr; exact norm_add_le _ _
      _ ≤ ‖θ‖ + |θ₀| + ε := by linarith
  have hTpos : 0 ≤ (Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (h + ℓ - -Z) := by positivity
  calc Real.sqrt (hlEnergy d d₁ Q (-Z))
      ≤ 2 * ‖(θ + ε' - θ₀) * W₀ (-Z)‖ * ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (h + ℓ - -Z)) +
          Real.sqrt (∫ η in Ioi (-Z), ‖S η‖ ^ 2 / (Q η).re) := hT
    _ ≤ 2 * ((‖θ‖ + |θ₀| + ε) * ‖W₀ (-Z)‖) * ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (h + ℓ - -Z)) +
          Real.sqrt (∫ η in Ioi (-Z), ρ η * ‖W₀ η‖ ^ 2) := by
        gcongr

/-- **From the energy to a pointwise bound on `[-Z, Z]`**: with `Re Q ≥ c` on `[h, Z + ℓ]`,
`|d(η)| ≤ ((ℓc)^{-1/2} + (2Z + ℓ)^{1/2})√F`. -/
theorem energy_sup {d d₁ : ℝ → ℂ} {h ℓ c : ℝ} (hZ : 0 ≤ Z) (hh : -Z ≤ h) (hhZ : h ≤ Z)
    (hℓ : 0 < ℓ) (hc : 0 < c)
    (hdd : ∀ η ∈ Ici (-Z), HasDerivAt d (d₁ η) η) (hd₁c : ContinuousOn d₁ (Ici (-Z)))
    (hQc : ContinuousOn Q (Ioi (-Z)))
    (hd2 : IntegrableOn (fun η => ‖d η‖ ^ 2) (Ioi (-Z)))
    (hd12 : IntegrableOn (fun η => ‖d₁ η‖ ^ 2) (Ioi (-Z)))
    (hQd : IntegrableOn (fun η => (Q η).re * ‖d η‖ ^ 2) (Ioi (-Z)))
    (hQpos : ∀ η ∈ Ioi (-Z), 0 < (Q η).re)
    (hQmass : ∀ η ∈ Icc h (Z + ℓ), c ≤ (Q η).re) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖d η‖ ≤ ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (2 * Z + ℓ)) * Real.sqrt (hlEnergy d d₁ Q (-Z)) := by
  set F := hlEnergy d d₁ Q (-Z) with hF
  have hint : IntegrableOn (fun t => ‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2) (Ioi (-Z)) := hd12.add hQd
  have hnn : ∀ t ∈ Ioi (-Z), 0 ≤ ‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2 := fun t ht =>
    add_nonneg (sq_nonneg _) (mul_nonneg (hQpos t ht).le (sq_nonneg _))
  have hdc : ContinuousOn d (Ici (-Z)) := fun t ht => (hdd t ht).continuousAt.continuousWithinAt
  -- sub-interval integrals are bounded by the energy
  have hsubI : ∀ p q, -Z ≤ p → p ≤ q → ∀ f : ℝ → ℝ, ContinuousOn f (Icc p q) →
      (∀ t ∈ Ioc p q, f t ≤ ‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2) →
      ∫ t in p..q, f t ≤ F := by
    intro p q hp hpq f hfc hf
    rw [intervalIntegral.integral_of_le hpq, hF]
    have hIoc : Ioc p q ⊆ Ioi (-Z) := fun t ht => lt_of_le_of_lt hp ht.1
    have hfi : IntegrableOn f (Ioc p q) :=
      (hfc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc ∫ t in Ioc p q, f t ≤ ∫ t in Ioc p q, (‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2) :=
          setIntegral_mono_on hfi (hint.mono_set hIoc) measurableSet_Ioc
            (fun t ht => hf t ht)
      _ ≤ ∫ t in Ioi (-Z), (‖d₁ t‖ ^ 2 + (Q t).re * ‖d t‖ ^ 2) :=
          setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
            (Eventually.of_forall hIoc)
      _ = hlEnergy d d₁ Q (-Z) := rfl
  -- the mass interval
  set h' := max η h with hh'
  have hηh' : η ≤ h' := le_max_left _ _
  have hh'Z : h' ≤ Z := max_le hη.2 hhZ
  have hh'h : h ≤ h' := le_max_right _ _
  have htr := trace_bound_len (α := η) (d := d) (d₁ := d₁) hηh' hℓ
    (fun t ht => hdd t (show -Z ≤ t from hη.1.trans ht.1))
    (hd₁c.mono fun t ht => (show -Z ≤ t from hη.1.trans ht.1))
  have hm1 : ∫ t in h'..(h' + ℓ), ‖d t‖ ^ 2 ≤ F / c := by
    have : ∫ t in h'..(h' + ℓ), c * ‖d t‖ ^ 2 ≤ F := by
      refine hsubI h' (h' + ℓ) (by linarith [hη.1]) (by linarith) _ ?_ ?_
      · exact continuousOn_const.mul ((continuous_norm.comp_continuousOn
          (hdc.mono fun t ht => (show -Z ≤ t by linarith [ht.1, hη.1]))).pow 2)
      · intro t ht
        have := hQmass t ⟨hh'h.trans ht.1.le, by linarith [ht.2]⟩
        have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖d t‖)
        linarith [sq_nonneg ‖d₁ t‖]
    rw [intervalIntegral.integral_const_mul] at this
    rw [le_div_iff₀ hc]; linarith
  have hm2 : ∫ t in η..(h' + ℓ), ‖d₁ t‖ ^ 2 ≤ F := by
    refine hsubI η (h' + ℓ) hη.1 (by linarith) _ ?_ ?_
    · exact (continuous_norm.comp_continuousOn
          (hd₁c.mono fun t ht => (show -Z ≤ t by linarith [ht.1, hη.1]))).pow 2
    · intro t ht
      have hQt : 0 < (Q t).re := hQpos t (lt_of_le_of_lt hη.1 ht.1)
      nlinarith [sq_nonneg ‖d t‖]
  have h1 : Real.sqrt (∫ t in h'..(h' + ℓ), ‖d t‖ ^ 2) ≤ Real.sqrt F / Real.sqrt c := by
    rw [← Real.sqrt_div' F hc.le]; exact Real.sqrt_le_sqrt hm1
  have h2 : Real.sqrt (h' + ℓ - η) ≤ Real.sqrt (2 * Z + ℓ) := Real.sqrt_le_sqrt (by linarith [hη.1])
  have h3 : Real.sqrt (∫ t in η..(h' + ℓ), ‖d₁ t‖ ^ 2) ≤ Real.sqrt F := Real.sqrt_le_sqrt hm2
  have hℓc : (Real.sqrt (ℓ * c))⁻¹ * Real.sqrt F = (Real.sqrt ℓ)⁻¹ * (Real.sqrt F / Real.sqrt c) := by
    rw [Real.sqrt_mul hℓ.le c]
    have : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
    field_simp
  calc ‖d η‖ ≤ (Real.sqrt ℓ)⁻¹ * Real.sqrt (∫ t in h'..(h' + ℓ), ‖d t‖ ^ 2) +
        Real.sqrt (h' + ℓ - η) * Real.sqrt (∫ t in η..(h' + ℓ), ‖d₁ t‖ ^ 2) := htr
    _ ≤ (Real.sqrt ℓ)⁻¹ * (Real.sqrt F / Real.sqrt c) + Real.sqrt (2 * Z + ℓ) * Real.sqrt F := by
        gcongr
    _ = ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (2 * Z + ℓ)) * Real.sqrt F := by rw [add_mul, hℓc]

/-- **The fuel comparison, pointwise on `[-Z, Z]`**: `energy_compare` followed by `energy_sup`. -/
theorem energy_compare_sup {h ℓ c ε : ℝ} {θ κ : ℂ} (hZ : 0 ≤ Z) (hh : -Z ≤ h) (hhZ : h ≤ Z)
    (hℓ : 0 < ℓ) (hc : 0 < c) (hε : 0 ≤ ε)
    (hW : ∀ η ∈ Ici (-Z), HasDerivAt W (W₁ η) η)
    (hW₁ : ∀ η ∈ Ici (-Z), HasDerivAt W₁ (Q η * W η - σ η) η)
    (hσ : Continuous σ) (hsupp : ∀ t, t ∉ Icc (-Z) Z → σ t = 0)
    (hQc : ContinuousOn Q (Ioi (-Z)))
    (hW2 : IntegrableOn (fun η => ‖W η‖ ^ 2) (Ioi (-Z)))
    (hW12 : IntegrableOn (fun η => ‖W₁ η‖ ^ 2) (Ioi (-Z)))
    (hQW : IntegrableOn (fun η => ‖Q η‖ * ‖W η‖ ^ 2) (Ioi (-Z)))
    (hW02 : IntegrableOn (fun η => ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi (-Z)))
    (hW012 : IntegrableOn (fun η => ‖idealSolD σ (-Z) Z η‖ ^ 2) (Ioi (-Z)))
    (hQW0 : IntegrableOn (fun η => ‖Q η‖ * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi (-Z)))
    (hQpos : ∀ η ∈ Ioi (-Z), 0 < (Q η).re)
    (hQmass : ∀ η ∈ Icc h (Z + ℓ), c ≤ (Q η).re)
    (hρ : ∀ η ∈ Ioi (-Z), ‖Q η - innerQ η‖ ^ 2 ≤ ρ η * (Q η).re)
    (hρW0 : IntegrableOn (fun η => ρ η * ‖idealSol σ (-Z) Z η‖ ^ 2) (Ioi (-Z)))
    (hrob : W₁ (-Z) = θ * W (-Z) + κ) (hκ : ‖κ‖ ≤ ε * ‖W (-Z)‖) (hθ : ε ≤ θ.re) :
    ∀ η ∈ Icc (-Z) Z, ‖W η - idealSol σ (-Z) Z η‖ ≤
      ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (2 * Z + ℓ)) *
        (2 * ((‖θ‖ + |uMinus' (-Z) / uMinus (-Z)| + ε) * ‖idealSol σ (-Z) Z (-Z)‖) *
          ((Real.sqrt (ℓ * c))⁻¹ + Real.sqrt (h + ℓ - -Z)) +
        Real.sqrt (∫ η in Ioi (-Z), ρ η * ‖idealSol σ (-Z) Z η‖ ^ 2)) := by
  intro η hη
  have hmass1 : ∀ η ∈ Icc h (h + ℓ), c ≤ (Q η).re := fun t ht =>
    hQmass t ⟨ht.1, by linarith [ht.2]⟩
  have hE := energy_compare hZ hh hℓ hc hε hW hW₁ hσ hsupp hQc hW2 hW12 hQW hW02 hW012 hQW0 hQpos
    hmass1 hρ hρW0 hrob hκ hθ
  have hsub : Ioi (-Z) ⊆ Ici (-Z) := Ioi_subset_Ici_self
  have hWc : ContinuousOn W (Ioi (-Z)) := fun t ht =>
    (hW t (hsub ht)).continuousAt.continuousWithinAt
  have hW₁c : ContinuousOn W₁ (Ici (-Z)) := fun t ht =>
    (hW₁ t ht).continuousAt.continuousWithinAt
  have hW₀c : Continuous (idealSol σ (-Z) Z) := continuous_idealSol hσ
  have hW₀₁c : Continuous (idealSolD σ (-Z) Z) := continuous_idealSolD hσ
  have hd2 := integrableOn_norm_sub_sq measurableSet_Ioi hWc hW₀c.continuousOn hW2 hW02
  have hd12 := integrableOn_norm_sub_sq measurableSet_Ioi (hW₁c.mono hsub)
    hW₀₁c.continuousOn hW12 hW012
  have hQd : IntegrableOn (fun t => ‖Q t‖ * ‖W t - idealSol σ (-Z) Z t‖ ^ 2) (Ioi (-Z)) :=
    integrableOn_weight_norm_sub_sq measurableSet_Ioi (fun _ _ => norm_nonneg _)
      (continuous_norm.comp_continuousOn hQc) hWc hW₀c.continuousOn hQW hQW0
  have hQdre : IntegrableOn (fun t => (Q t).re * ‖W t - idealSol σ (-Z) Z t‖ ^ 2) (Ioi (-Z)) := by
    refine Integrable.mono' hQd ?_ ?_
    · exact ((Complex.continuous_re.comp_continuousOn hQc).mul
        ((continuous_norm.comp_continuousOn (hWc.sub hW₀c.continuousOn)).pow 2)).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖_‖)]
      exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (sq_nonneg _)
  have hS := energy_sup (Q := Q) (d := fun t => W t - idealSol σ (-Z) Z t)
    (d₁ := fun t => W₁ t - idealSolD σ (-Z) Z t) hZ hh hhZ hℓ hc
    (fun t ht => (hW t ht).sub (hasDerivAt_idealSol hσ t)) (hW₁c.sub hW₀₁c.continuousOn) hQc
    hd2 hd12 hQdre hQpos hQmass hη
  refine hS.trans ?_
  exact mul_le_mul_of_nonneg_left hE (by positivity)

end Compare

end ThermoBlowup
