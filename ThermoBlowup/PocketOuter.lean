/-
Copyright (c) 2026. All rights reserved.

# The pocket outer coefficient (`pocketv4:outer`, equation `pocketv4:outerformula`)

On the annulus `N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)` (`ℰ_a = G(a/2)`, `b = z/(2a)`) the exact outer
coefficient is `c_out(2ab) = (1 + c_*(1 + bℰ_a)(1 + ε₁))/(bℰ_a(1 + ε₂))`, `c_* = 2(1 - ν)/a²`,
with `|ε₁| ≤ C/a` and `|ε₂| ≤ Ca³log a/ℰ_a`.

The even solutions at `x = 1` are Kummer functions (`even_logDeriv_kummer`):
`V_d + a/d = (a/d)M_s/M` at `s = a/(2d)`; the small-parameter estimates
(`kumM_small`, `kumM1_small`) give `M = (1 + bG)(1 + σ)`, `M_s = bG'(1 + ρ)`; the expansion
`g(s) = 2sG'/G = 2s - 1 - 1/s + O(s⁻²)` (`kum_g_expansion`) gives
`d = g_ν - g₁ - a(1/ν - 1) = 2(1 - ν)/a + O(a⁻²)`; the thermal branch `U + a = O(|b|)` is
`pocket_thermal_branch`.
-/
import ThermoBlowup.KummerSmall
import ThermoBlowup.LowOuterCoefficient

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

/-- **The logarithmic-derivative ratio**: if `|M - (1 + β)| ≤ η|β|`, `|M' - β'| ≤ η|β'|`,
`|β| ≥ 2` and `0 ≤ η ≤ 1/8`, then `M ≠ 0`, `1 + β ≠ 0` and `M'/M = β'/(1 + β)·(1 + τ)` with
`|τ| ≤ 4η`. -/
lemma kum_logderiv_ratio {M M' β β' : ℂ} {η : ℝ} (hβ : 2 ≤ ‖β‖) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8)
    (hM : ‖M - (1 + β)‖ ≤ η * ‖β‖) (hM' : ‖M' - β'‖ ≤ η * ‖β'‖) :
    M ≠ 0 ∧ 1 + β ≠ 0 ∧ ∃ τ : ℂ, ‖τ‖ ≤ 4 * η ∧ M' / M = β' / (1 + β) * (1 + τ) := by
  have h1β : ‖β‖ / 2 ≤ ‖1 + β‖ := by
    have := norm_sub_norm_le β (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at this
    linarith
  have h1β0 : 1 + β ≠ 0 := by
    intro h; rw [h, norm_zero] at h1β; linarith
  set σ := (M - (1 + β)) / (1 + β) with hσ
  have hσb : ‖σ‖ ≤ 2 * η := by
    rw [hσ, norm_div, div_le_iff₀ (by linarith)]
    have : η * ‖β‖ ≤ 2 * η * (‖β‖ / 2) := by ring_nf; linarith
    nlinarith
  have hMeq : M = (1 + β) * (1 + σ) := by rw [hσ]; field_simp; ring
  have h1σ : 3 / 4 ≤ ‖1 + σ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-σ)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h1σ0 : 1 + σ ≠ 0 := by intro h; rw [h, norm_zero] at h1σ; linarith
  have hM0 : M ≠ 0 := by rw [hMeq]; exact mul_ne_zero h1β0 h1σ0
  refine ⟨hM0, h1β0, ?_⟩
  by_cases hβ' : β' = 0
  · have : M' = 0 := by
      rw [hβ', sub_zero, norm_zero, mul_zero] at hM'
      exact norm_le_zero_iff.mp hM'
    refine ⟨0, by simp; positivity, ?_⟩
    rw [this, hβ']; simp
  · set ρ := (M' - β') / β' with hρ
    have hρb : ‖ρ‖ ≤ η := by
      rw [hρ, norm_div, div_le_iff₀ (norm_pos_iff.mpr hβ')]; exact hM'
    have hM'eq : M' = β' * (1 + ρ) := by rw [hρ]; field_simp; ring
    refine ⟨(ρ - σ) / (1 + σ), ?_, ?_⟩
    · rw [norm_div, div_le_iff₀ (by linarith)]
      calc ‖ρ - σ‖ ≤ ‖ρ‖ + ‖σ‖ := norm_sub_le _ _
        _ ≤ η + 2 * η := add_le_add hρb hσb
        _ ≤ 4 * η * (3 / 4) := by linarith
        _ ≤ 4 * η * ‖1 + σ‖ := by gcongr
    · rw [hM'eq, hMeq]
      field_simp
      ring

/-- The remainder `ε₂` of the denominator: `(X₁ - T)(1 + β)/(g₁β) - 1`, `β = bE`, `g₁ = aF₁/E`. -/
noncomputable def pkEps2 (a E F₁ : ℝ) (b X₁ T : ℂ) : ℂ :=
  (X₁ - T) * (1 + b * E) / (((a * F₁ / E : ℝ) : ℂ) * (b * E)) - 1

/-- The remainder `ε₁` of the numerator:
`((X_ν - X₁ - a(1/ν - 1))(1 + β)/g₁ - 1)/(c_*(1 + β)) - 1`, `c_* = 2(1 - ν)/a²`. -/
noncomputable def pkEps1 (a ν E F₁ : ℝ) (b X₁ Xν : ℂ) : ℂ :=
  ((Xν - X₁ - ((a * (1 / ν - 1) : ℝ) : ℂ)) * (1 + b * E) / ((a * F₁ / E : ℝ) : ℂ) - 1) /
    (((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ) * (1 + b * E)) - 1

lemma eps2_algebra {X₁ T β g₁ τ₁ : ℂ} (hg₁ : g₁ ≠ 0) (hβ : β ≠ 0)
    (hX₁ : X₁ * (1 + β) / g₁ = β * (1 + τ₁)) :
    (X₁ - T) * (1 + β) / (g₁ * β) - 1 = τ₁ - T * (1 + β) / (g₁ * β) := by
  have e : (X₁ - T) * (1 + β) / (g₁ * β) = X₁ * (1 + β) / g₁ / β - T * (1 + β) / (g₁ * β) := by
    field_simp
  rw [e, hX₁]
  field_simp
  ring

lemma eps1_algebra {Xν X₁ A β g₁ c gν δ τ₁ : ℂ} (hg₁ : g₁ ≠ 0) (hc : c ≠ 0) (h1β : 1 + β ≠ 0)
    (hXν : Xν = gν * (1 + δ)) (hX₁ : X₁ * (1 + β) / g₁ = β * (1 + τ₁)) :
    ((Xν - X₁ - A) * (1 + β) / g₁ - 1) / (c * (1 + β)) - 1 =
      ((gν - g₁ - A) / (g₁ * c) - 1) + gν * δ / (g₁ * c) - β * τ₁ / (c * (1 + β)) := by
  have e : (Xν - X₁ - A) * (1 + β) / g₁ = (Xν - A) * (1 + β) / g₁ - X₁ * (1 + β) / g₁ := by ring
  rw [e, hX₁, hXν]
  field_simp
  ring

lemma ident_algebra {N D β c g₁ : ℂ} (hg₁ : g₁ ≠ 0) (hc : c ≠ 0) (h1β : 1 + β ≠ 0) (hβ : β ≠ 0)
    (hD : D ≠ 0) :
    N / D = (1 + c * (1 + β) * (1 + ((N * (1 + β) / g₁ - 1) / (c * (1 + β)) - 1))) /
      (β * (1 + (D * (1 + β) / (g₁ * β) - 1))) := by
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- **The core estimate of the pocket coefficient.** With `X₁ = aM₁'/M₁`,
`X_ν = (a/ν)M_ν'/M_ν`, the small-parameter hypotheses on `M₁, M₁', M_ν, M_ν'`, `|T| ≤ 3|b|`,
`|bE| ≥ 2`, `|b_μE_ν| ≥ 2`: the denominators do not vanish,
`|ε₂| ≤ 4η₁ + 6|b|/g₁`,
`|ε₁| ≤ |d/(g₁c_*) - 1| + (g_ν/(g₁c_*))(4η_ν + 3/|b_μE_ν|) + 8η₁/c_*`
(`d = g_ν - g₁ - a(1/ν - 1)`), and
`(X_ν - X₁ - a(1/ν - 1))/(X₁ - T) = (1 + c_*(1 + β)(1 + ε₁))/(β(1 + ε₂))`. -/
theorem pocket_core {a ν E F₁ Eν Fν η₁ ην : ℝ} {b bμ M₁ M₁' Mν Mν' T : ℂ}
    (ha : 0 < a) (hν0 : 0 < ν) (hν1 : ν < 1) (hE : 0 < E) (hF₁ : 0 < F₁) (hEν : 0 < Eν)
    (hFν : 0 < Fν) (hη₁0 : 0 ≤ η₁) (hη₁ : η₁ ≤ 1 / 8) (hην0 : 0 ≤ ην) (hην : ην ≤ 1 / 8)
    (hβ : 2 ≤ ‖b * E‖) (hβν : 2 ≤ ‖bμ * Eν‖)
    (h1 : ‖M₁ - (1 + b * E)‖ ≤ η₁ * ‖b * E‖) (h1' : ‖M₁' - b * F₁‖ ≤ η₁ * ‖b * F₁‖)
    (h2 : ‖Mν - (1 + bμ * Eν)‖ ≤ ην * ‖bμ * Eν‖) (h2' : ‖Mν' - bμ * Fν‖ ≤ ην * ‖bμ * Fν‖)
    (hT : ‖T‖ ≤ 3 * ‖b‖) (hsmall : 4 * η₁ + 6 * ‖b‖ / (a * F₁ / E) ≤ 1 / 2) :
    M₁ ≠ 0 ∧ Mν ≠ 0 ∧ (a : ℂ) * M₁' / M₁ - T ≠ 0 ∧ 1 + b * E ≠ 0 ∧
    ‖pkEps2 a E F₁ b ((a : ℂ) * M₁' / M₁) T‖ ≤ 4 * η₁ + 6 * ‖b‖ / (a * F₁ / E) ∧
    ‖pkEps1 a ν E F₁ b ((a : ℂ) * M₁' / M₁) (((a / ν : ℝ) : ℂ) * Mν' / Mν)‖ ≤
      |(a / ν * Fν / Eν - a * F₁ / E - a * (1 / ν - 1)) / (a * F₁ / E * (2 * (1 - ν) / a ^ 2)) - 1| +
        a / ν * Fν / Eν / (a * F₁ / E * (2 * (1 - ν) / a ^ 2)) * (4 * ην + 3 / ‖bμ * Eν‖) +
        8 * η₁ / (2 * (1 - ν) / a ^ 2) ∧
    (((a / ν : ℝ) : ℂ) * Mν' / Mν - (a : ℂ) * M₁' / M₁ - ((a * (1 / ν - 1) : ℝ) : ℂ)) /
        ((a : ℂ) * M₁' / M₁ - T) =
      (1 + ((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ) * (1 + b * E) *
          (1 + pkEps1 a ν E F₁ b ((a : ℂ) * M₁' / M₁) (((a / ν : ℝ) : ℂ) * Mν' / Mν))) /
        (b * E * (1 + pkEps2 a E F₁ b ((a : ℂ) * M₁' / M₁) T)) := by
  obtain ⟨hM₁0, h1β0, τ₁, hτ₁, hX₁eq⟩ := kum_logderiv_ratio hβ hη₁0 hη₁ h1 h1'
  obtain ⟨hMν0, h1βν0, τν, hτν, hXνeq⟩ := kum_logderiv_ratio hβν hην0 hην h2 h2'
  have hEc : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hEνc : (Eν : ℂ) ≠ 0 := by exact_mod_cast hEν.ne'
  have hF₁c : (F₁ : ℂ) ≠ 0 := by exact_mod_cast hF₁.ne'
  have hFνc : (Fν : ℂ) ≠ 0 := by exact_mod_cast hFν.ne'
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0.ne'
  have hβ0 : b * (E : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hβ; linarith
  have hβν0 : bμ * (Eν : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hβν; linarith
  have hb0 : b ≠ 0 := by intro h; apply hβ0; rw [h, zero_mul]
  have hg₁p : 0 < a * F₁ / E := by positivity
  have hgνp : 0 < a / ν * Fν / Eν := by positivity
  have hcp : 0 < 2 * (1 - ν) / a ^ 2 := by
    have : 0 < 1 - ν := by linarith
    positivity
  have hg₁c : ((a * F₁ / E : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hg₁p.ne'
  have hcc : ((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcp.ne'
  have hnorm1 : ∀ w : ℂ, 2 ≤ ‖w‖ → ‖w‖ / 2 ≤ ‖1 + w‖ := by
    intro w hw
    have h := norm_sub_le (1 + w) (1 : ℂ)
    rw [add_sub_cancel_left, norm_one] at h
    linarith
  -- `X₁(1 + β)/g₁ = β(1 + τ₁)`
  have hX₁' : (a : ℂ) * M₁' / M₁ * (1 + b * E) / ((a * F₁ / E : ℝ) : ℂ) = b * E * (1 + τ₁) := by
    rw [mul_div_assoc (a : ℂ) M₁' M₁, hX₁eq]
    push_cast
    field_simp
  -- `X_ν = g_ν(1 + δ')`
  set δ' := bμ * (Eν : ℂ) / (1 + bμ * Eν) * (1 + τν) - 1 with hδ'
  have hXν' : ((a / ν : ℝ) : ℂ) * Mν' / Mν = ((a / ν * Fν / Eν : ℝ) : ℂ) * (1 + δ') := by
    rw [mul_div_assoc _ Mν' Mν, hXνeq, hδ']
    push_cast
    field_simp
    ring
  have hδ'b : ‖δ'‖ ≤ 4 * ην + 3 / ‖bμ * (Eν : ℂ)‖ := by
    have e : δ' = τν - (1 + τν) / (1 + bμ * Eν) := by rw [hδ']; field_simp; ring
    have h1βν := hnorm1 _ hβν
    have hτν' : ‖1 + τν‖ ≤ 3 / 2 := by
      calc ‖1 + τν‖ ≤ ‖(1 : ℂ)‖ + ‖τν‖ := norm_add_le _ _
        _ ≤ 3 / 2 := by rw [norm_one]; linarith
    rw [e]
    calc ‖τν - (1 + τν) / (1 + bμ * Eν)‖ ≤ ‖τν‖ + ‖(1 + τν) / (1 + bμ * Eν)‖ := norm_sub_le _ _
      _ ≤ 4 * ην + 3 / ‖bμ * (Eν : ℂ)‖ := by
          apply add_le_add hτν
          rw [norm_div, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_right hτν' (norm_nonneg (bμ * (Eν : ℂ)))]
  -- `ε₂ = τ₁ - T(1 + β)/(g₁β)`
  have hε₂ : pkEps2 a E F₁ b ((a : ℂ) * M₁' / M₁) T =
      τ₁ - T * (1 + b * E) / (((a * F₁ / E : ℝ) : ℂ) * (b * E)) := by
    unfold pkEps2
    exact eps2_algebra hg₁c hβ0 hX₁'
  have hTb : ‖T * (1 + b * E) / (((a * F₁ / E : ℝ) : ℂ) * (b * E))‖ ≤ 6 * ‖b‖ / (a * F₁ / E) := by
    have hn : ‖T * (1 + b * E) / (((a * F₁ / E : ℝ) : ℂ) * (b * E))‖ =
        ‖T‖ * ‖1 + b * (E : ℂ)‖ / ((a * F₁ / E) * ‖b * (E : ℂ)‖) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg₁p]
    rw [hn]
    have h1 : ‖1 + b * (E : ℂ)‖ ≤ 3 / 2 * ‖b * (E : ℂ)‖ := by
      calc ‖1 + b * (E : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖b * (E : ℂ)‖ := norm_add_le _ _
        _ ≤ 3 / 2 * ‖b * (E : ℂ)‖ := by rw [norm_one]; linarith
    have hβp : 0 < ‖b * (E : ℂ)‖ := by linarith
    rw [div_le_div_iff₀ (by positivity) hg₁p]
    have hP : 0 ≤ ‖b‖ * ((a * F₁ / E) * ‖b * (E : ℂ)‖) := by positivity
    calc ‖T‖ * ‖1 + b * (E : ℂ)‖ * (a * F₁ / E) ≤
        (3 * ‖b‖) * (3 / 2 * ‖b * (E : ℂ)‖) * (a * F₁ / E) := by gcongr
      _ = 9 / 2 * (‖b‖ * ((a * F₁ / E) * ‖b * (E : ℂ)‖)) := by ring
      _ ≤ 6 * ‖b‖ * ((a * F₁ / E) * ‖b * (E : ℂ)‖) := by nlinarith
  have hε₂b : ‖pkEps2 a E F₁ b ((a : ℂ) * M₁' / M₁) T‖ ≤ 4 * η₁ + 6 * ‖b‖ / (a * F₁ / E) := by
    rw [hε₂]
    exact (norm_sub_le _ _).trans (add_le_add hτ₁ hTb)
  have h1ε₂ : 1 + pkEps2 a E F₁ b ((a : ℂ) * M₁' / M₁) T ≠ 0 := by
    intro h
    have : ‖pkEps2 a E F₁ b ((a : ℂ) * M₁' / M₁) T‖ = 1 := by
      rw [show pkEps2 a E F₁ b ((a : ℂ) * M₁' / M₁) T = -1 by linear_combination h, norm_neg,
        norm_one]
    linarith
  have hX₁T : (a : ℂ) * M₁' / M₁ - T ≠ 0 := by
    intro h
    apply h1ε₂
    unfold pkEps2
    rw [h, zero_mul, zero_div, zero_sub, add_neg_cancel]
  -- `ε₁`
  have hε₁ := eps1_algebra (Xν := ((a / ν : ℝ) : ℂ) * Mν' / Mν) (X₁ := (a : ℂ) * M₁' / M₁)
    (A := ((a * (1 / ν - 1) : ℝ) : ℂ)) hg₁c hcc h1β0 hXν' hX₁'
  have hε₁' : pkEps1 a ν E F₁ b ((a : ℂ) * M₁' / M₁) (((a / ν : ℝ) : ℂ) * Mν' / Mν) =
      ((((a / ν * Fν / Eν : ℝ) : ℂ) - ((a * F₁ / E : ℝ) : ℂ) - ((a * (1 / ν - 1) : ℝ) : ℂ)) /
          (((a * F₁ / E : ℝ) : ℂ) * ((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ)) - 1) +
        ((a / ν * Fν / Eν : ℝ) : ℂ) * δ' / (((a * F₁ / E : ℝ) : ℂ) * ((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ)) -
        b * E * τ₁ / (((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ) * (1 + b * E)) := by
    unfold pkEps1
    exact hε₁
  set g₁ := a * F₁ / E with hg₁
  set gν := a / ν * Fν / Eν with hgν
  set c := 2 * (1 - ν) / a ^ 2 with hc
  have hdreal : (((gν : ℝ) : ℂ) - ((g₁ : ℝ) : ℂ) - ((a * (1 / ν - 1) : ℝ) : ℂ)) /
      (((g₁ : ℝ) : ℂ) * ((c : ℝ) : ℂ)) - 1 =
      (((gν - g₁ - a * (1 / ν - 1)) / (g₁ * c) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hε₁b : ‖pkEps1 a ν E F₁ b ((a : ℂ) * M₁' / M₁) (((a / ν : ℝ) : ℂ) * Mν' / Mν)‖ ≤
      |(gν - g₁ - a * (1 / ν - 1)) / (g₁ * c) - 1| +
        gν / (g₁ * c) * (4 * ην + 3 / ‖bμ * (Eν : ℂ)‖) + 8 * η₁ / c := by
    rw [hε₁', hdreal]
    have k1 : ‖(((gν - g₁ - a * (1 / ν - 1)) / (g₁ * c) - 1 : ℝ) : ℂ)‖ =
        |(gν - g₁ - a * (1 / ν - 1)) / (g₁ * c) - 1| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have k2 : ‖((gν : ℝ) : ℂ) * δ' / (((g₁ : ℝ) : ℂ) * ((c : ℝ) : ℂ))‖ ≤
        gν / (g₁ * c) * (4 * ην + 3 / ‖bμ * (Eν : ℂ)‖) := by
      have hn : ‖((gν : ℝ) : ℂ) * δ' / (((g₁ : ℝ) : ℂ) * ((c : ℝ) : ℂ))‖ = gν * ‖δ'‖ / (g₁ * c) := by
        simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgνp,
          abs_of_pos hg₁p, abs_of_pos hcp]
      rw [hn]
      calc gν * ‖δ'‖ / (g₁ * c) ≤ gν * (4 * ην + 3 / ‖bμ * (Eν : ℂ)‖) / (g₁ * c) := by gcongr
        _ = gν / (g₁ * c) * (4 * ην + 3 / ‖bμ * (Eν : ℂ)‖) := by ring
    have k3 : ‖b * E * τ₁ / (((c : ℝ) : ℂ) * (1 + b * E))‖ ≤ 8 * η₁ / c := by
      have h1β := hnorm1 _ hβ
      have hn : ‖b * E * τ₁ / (((c : ℝ) : ℂ) * (1 + b * E))‖ =
          ‖b * (E : ℂ)‖ * ‖τ₁‖ / (c * ‖1 + b * (E : ℂ)‖) := by
        rw [norm_div, norm_mul (b * (E : ℂ)) τ₁, norm_mul ((c : ℝ) : ℂ), Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hcp]
      have h1p : 0 < ‖1 + b * (E : ℂ)‖ := by linarith
      rw [hn, div_le_div_iff₀ (by positivity) hcp]
      calc ‖b * (E : ℂ)‖ * ‖τ₁‖ * c ≤ ‖b * (E : ℂ)‖ * (4 * η₁) * c := by gcongr
        _ = 8 * η₁ * c * (‖b * (E : ℂ)‖ / 2) := by ring
        _ ≤ 8 * η₁ * c * ‖1 + b * (E : ℂ)‖ := mul_le_mul_of_nonneg_left h1β (by positivity)
        _ = 8 * η₁ * (c * ‖1 + b * (E : ℂ)‖) := by ring
    calc ‖(((gν - g₁ - a * (1 / ν - 1)) / (g₁ * c) - 1 : ℝ) : ℂ) +
          ((gν : ℝ) : ℂ) * δ' / (((g₁ : ℝ) : ℂ) * ((c : ℝ) : ℂ)) -
          b * E * τ₁ / (((c : ℝ) : ℂ) * (1 + b * E))‖ ≤
        ‖(((gν - g₁ - a * (1 / ν - 1)) / (g₁ * c) - 1 : ℝ) : ℂ) +
          ((gν : ℝ) : ℂ) * δ' / (((g₁ : ℝ) : ℂ) * ((c : ℝ) : ℂ))‖ +
          ‖b * E * τ₁ / (((c : ℝ) : ℂ) * (1 + b * E))‖ := norm_sub_le _ _
      _ ≤ (‖(((gν - g₁ - a * (1 / ν - 1)) / (g₁ * c) - 1 : ℝ) : ℂ)‖ +
          ‖((gν : ℝ) : ℂ) * δ' / (((g₁ : ℝ) : ℂ) * ((c : ℝ) : ℂ))‖) +
          ‖b * E * τ₁ / (((c : ℝ) : ℂ) * (1 + b * E))‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by rw [k1]; linarith
  -- the identity
  have hident := ident_algebra
    (N := ((a / ν : ℝ) : ℂ) * Mν' / Mν - (a : ℂ) * M₁' / M₁ - ((a * (1 / ν - 1) : ℝ) : ℂ))
    (D := (a : ℂ) * M₁' / M₁ - T) hg₁c hcc h1β0 hβ0 hX₁T
  refine ⟨hM₁0, hMν0, hX₁T, h1β0, hε₂b, hε₁b, ?_⟩
  rw [hident]
  unfold pkEps1 pkEps2
  rfl

/-! ### Asymptotic facts for `G` -/

/-- The threshold `S_* = 2C_q` of `kum_g_expansion`. -/
noncomputable def kumS : ℝ := 2 * (672 * Real.exp 6 + 12)

lemma kumS_ge : 24 ≤ kumS := by
  unfold kumS; have := Real.exp_pos 6; linarith

lemma kum_q_bounds {s : ℝ} (hs : kumS ≤ s) :
    1 / 2 ≤ kumG s / kumF s ∧ kumG s / kumF s ≤ 2 ∧
      |2 * s * kumF s / kumG s - (2 * s - 1 - 1 / s)| ≤ (4 + 4 * (672 * Real.exp 6 + 12)) / s ^ 2 := by
  have h12 : 12 ≤ s := le_trans (by linarith [kumS_ge]) hs
  have hC : 2 * (672 * Real.exp 6 + 12) ≤ s ^ 3 := by
    have h1 : 2 * (672 * Real.exp 6 + 12) ≤ s := hs
    have h2 : s ≤ s ^ 3 := by
      have hs1 : 1 ≤ s ^ 2 := by nlinarith
      calc s = s * 1 := by ring
        _ ≤ s * s ^ 2 := mul_le_mul_of_nonneg_left hs1 (by linarith)
        _ = s ^ 3 := by ring
    linarith
  exact (kum_g_expansion h12).2 hC

/-- **Growth of `G`**: `G(s')e^{-s'/2} ≥ G(s)e^{-s/2}` for `S_* ≤ s ≤ s'`. -/
lemma kumG_growth {s s' : ℝ} (hs : kumS ≤ s) (hss' : s ≤ s') :
    kumG s * Real.exp ((s' - s) / 2) ≤ kumG s' := by
  have hDer : ∀ y, HasDerivAt (fun y => kumG y * Real.exp (-(y / 2)))
      (kumF y * Real.exp (-(y / 2)) + kumG y * (Real.exp (-(y / 2)) * (-(1 / 2)))) y := by
    intro y
    have := ((hasDerivAt_id y).div_const 2).neg.exp
    have h2 := (kumG_hasDerivAt y).mul this
    refine h2.congr_deriv ?_
    simp
  have hmono : MonotoneOn (fun y => kumG y * Real.exp (-(y / 2))) (Ici kumS) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici kumS)
    · exact fun y _ => (hDer y).continuousAt.continuousWithinAt
    · intro y _; exact (hDer y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : kumS ≤ y := le_of_lt hy
      rw [(hDer y).deriv]
      have hy0 : 0 < y := lt_of_lt_of_le (by linarith [kumS_ge]) hy'
      obtain ⟨-, hq2, -⟩ := kum_q_bounds hy'
      have hF := kumF_pos hy0.le
      have hG : kumG y ≤ 2 * kumF y := by rwa [div_le_iff₀ hF] at hq2
      have hE := Real.exp_pos (-(y / 2))
      nlinarith
  have h := hmono hs (le_trans hs hss') hss'
  simp only at h
  have e : kumG s' * Real.exp (-(s' / 2)) * Real.exp (s' / 2) = kumG s' := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have e2 : kumG s * Real.exp (-(s / 2)) * Real.exp (s' / 2) = kumG s * Real.exp ((s' - s) / 2) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← e, ← e2]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- **The weight bound**: if `|b|(1 + log(4s + 2)) ≤ 1`, `s ≥ 0`, then
`w(b, s) ≤ 3(1 + log(4s + 2))`. -/
lemma kumW_le {b : ℂ} {s : ℝ} (hs : 0 ≤ s) (hb : ‖b‖ * (1 + Real.log (4 * s + 2)) ≤ 1) :
    kumW b s ≤ 3 * (1 + Real.log (4 * s + 2)) := by
  unfold kumW
  set N := ⌈4 * s⌉₊ + 1 with hN
  have hN1 : (N : ℝ) ≤ 4 * s + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * s by linarith)
    push_cast [hN]; linarith
  have hNpos : (0 : ℝ) < N := by positivity
  have hH : harmR N ≤ 1 + Real.log (4 * s + 2) := by
    have h1 := harmR_le_log N
    have h2 : Real.log N ≤ Real.log (4 * s + 2) := Real.log_le_log hNpos hN1
    linarith
  have hH0 := harmR_nonneg N
  have hE : Real.exp (‖b‖ * harmR N) ≤ 3 := by
    have h1 : ‖b‖ * harmR N ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hH (norm_nonneg _)) hb
    calc Real.exp (‖b‖ * harmR N) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  calc harmR N * Real.exp (‖b‖ * harmR N) ≤ (1 + Real.log (4 * s + 2)) * 3 :=
        mul_le_mul hH hE (Real.exp_pos _).le (by linarith)
    _ = 3 * (1 + Real.log (4 * s + 2)) := by ring

/-- `aᵏe^{-κa}` is eventually small. -/
lemma eventually_pow_mul_exp_le (k : ℕ) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∀ᶠ a in atTop, a ^ k * Real.exp (-(κ * a)) ≤ δ := by
  have h1 : Tendsto (fun a : ℝ => κ * a) atTop atTop := tendsto_id.const_mul_atTop hκ
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1
  have h3 : Tendsto (fun a : ℝ => (κ ^ k)⁻¹ * ((κ * a) ^ k * Real.exp (-(κ * a)))) atTop (𝓝 0) := by
    simpa using h2.const_mul (κ ^ k)⁻¹
  have h4 : (fun a : ℝ => (κ ^ k)⁻¹ * ((κ * a) ^ k * Real.exp (-(κ * a)))) =
      fun a => a ^ k * Real.exp (-(κ * a)) := by
    funext a
    rw [mul_pow]
    field_simp
  rw [h4] at h3
  exact (h3.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le

set_option maxHeartbeats 2000000 in
/-- **The parameter shift `d`**: with `g₁ = g(a/2)`, `g_ν = g(a/(2ν))`, `c_* = 2(1 - ν)/a²`,
`|d/(g₁c_*) - 1| ≤ (16C_g + 6)/((1 - ν)a)` for `a ≥ 2S_*`, where `d = g_ν - g₁ - a(1/ν - 1)`. -/
lemma pocket_d_bound {a ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha : 2 * kumS ≤ a) :
    |(a / ν * kumF (a / (2 * ν)) / kumG (a / (2 * ν)) - a * kumF (a / 2) / kumG (a / 2) -
        a * (1 / ν - 1)) / (a * kumF (a / 2) / kumG (a / 2) * (2 * (1 - ν) / a ^ 2)) - 1| ≤
      (16 * (4 + 4 * (672 * Real.exp 6 + 12)) + 6) / ((1 - ν) * a) ∧
    a / 2 ≤ a * kumF (a / 2) / kumG (a / 2) ∧
    a / ν * kumF (a / (2 * ν)) / kumG (a / (2 * ν)) ≤ 4 * a := by
  set Cg := 4 + 4 * (672 * Real.exp 6 + 12) with hCg
  have hS := kumS_ge
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hs1 : kumS ≤ a / 2 := by linarith
  have hsν : a / 2 ≤ a / (2 * ν) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  obtain ⟨hq1lo, hq1hi, hgx1⟩ := kum_q_bounds hs1
  obtain ⟨hqνlo, hqνhi, hgxν⟩ := kum_q_bounds (le_trans hs1 hsν)
  have hs1p : 0 < a / 2 := by positivity
  have hsνp : 0 < a / (2 * ν) := by positivity
  have hF1 := kumF_pos hs1p.le
  have hG1 := kumG_pos hs1p
  have hFν := kumF_pos hsνp.le
  have hGν := kumG_pos hsνp
  set g₁ := a * kumF (a / 2) / kumG (a / 2) with hg₁
  set gν := a / ν * kumF (a / (2 * ν)) / kumG (a / (2 * ν)) with hgν
  have hg₁e : 2 * (a / 2) * kumF (a / 2) / kumG (a / 2) = g₁ := by rw [hg₁]; ring
  have hgνe : 2 * (a / (2 * ν)) * kumF (a / (2 * ν)) / kumG (a / (2 * ν)) = gν := by
    rw [hgν]; field_simp
  rw [hg₁e] at hgx1
  rw [hgνe] at hgxν
  -- `g₁ ≥ a/2` and `g_ν ≤ 4a`
  have hg₁lo : a / 2 ≤ g₁ := by
    have : g₁ = 2 * (a / 2) / (kumG (a / 2) / kumF (a / 2)) := by rw [hg₁]; field_simp
    rw [this, le_div_iff₀ (by linarith)]
    nlinarith
  have hgνhi : gν ≤ 4 * a := by
    have : gν = 2 * (a / (2 * ν)) / (kumG (a / (2 * ν)) / kumF (a / (2 * ν))) := by
      rw [hgν]; field_simp
    rw [this, div_le_iff₀ (by linarith)]
    have : 2 * (a / (2 * ν)) ≤ 2 * a := by
      rw [show 2 * (a / (2 * ν)) = a / ν by field_simp]
      rw [div_le_iff₀ hν0]; nlinarith
    nlinarith
  refine ⟨?_, hg₁lo, hgνhi⟩
  -- the expansion errors
  set e₁ := g₁ - (2 * (a / 2) - 1 - 1 / (a / 2)) with he₁
  set eν := gν - (2 * (a / (2 * ν)) - 1 - 1 / (a / (2 * ν))) with heν
  have he₁b : |e₁| ≤ 4 * Cg / a ^ 2 := by
    rw [he₁]
    calc _ ≤ Cg / (a / 2) ^ 2 := hgx1
      _ = 4 * Cg / a ^ 2 := by field_simp; norm_num
  have heνb : |eν| ≤ 4 * Cg / a ^ 2 := by
    rw [heν]
    calc _ ≤ Cg / (a / (2 * ν)) ^ 2 := hgxν
      _ = 4 * ν ^ 2 * Cg / a ^ 2 := by field_simp; norm_num
      _ ≤ 4 * Cg / a ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : ν ^ 2 ≤ 1 := by nlinarith
          have hC : 0 ≤ Cg := by rw [hCg]; positivity
          nlinarith
  set c := 2 * (1 - ν) / a ^ 2 with hc
  have hcp : 0 < c := by positivity
  have hdiff : (gν - g₁ - a * (1 / ν - 1)) - g₁ * c =
      eν - e₁ + 2 * (1 - ν) / a ^ 2 + 4 * (1 - ν) / a ^ 3 - 2 * (1 - ν) * e₁ / a ^ 2 := by
    rw [he₁, heν, hc]; field_simp; ring
  have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
  have ha1 : 1 ≤ a := by linarith
  have hdb : |(gν - g₁ - a * (1 / ν - 1)) - g₁ * c| ≤ (16 * Cg + 6) / a ^ 2 := by
    rw [hdiff]
    have ha2 : 0 < a ^ 2 := by positivity
    have ha3 : 0 < a ^ 3 := by positivity
    have ha23 : a ^ 2 ≤ a ^ 3 := by
      calc a ^ 2 = a ^ 2 * 1 := by ring
        _ ≤ a ^ 2 * a := mul_le_mul_of_nonneg_left ha1 ha2.le
        _ = a ^ 3 := by ring
    have h21 : 0 < 2 * (1 - ν) := by linarith
    have h41 : 0 < 4 * (1 - ν) := by linarith
    have k1 : |2 * (1 - ν) / a ^ 2| ≤ 2 / a ^ 2 := by
      rw [abs_of_pos (div_pos h21 ha2)]
      exact div_le_div_of_nonneg_right (by linarith) ha2.le
    have k2 : |4 * (1 - ν) / a ^ 3| ≤ 4 / a ^ 2 := by
      rw [abs_of_pos (div_pos h41 ha3)]
      calc 4 * (1 - ν) / a ^ 3 ≤ 4 / a ^ 3 := div_le_div_of_nonneg_right (by linarith) ha3.le
        _ ≤ 4 / a ^ 2 := div_le_div_of_nonneg_left (by norm_num) ha2 ha23
    have k3 : |2 * (1 - ν) * e₁ / a ^ 2| ≤ 8 * Cg / a ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos h21, abs_of_pos ha2]
      apply div_le_div_of_nonneg_right _ ha2.le
      have ha21 : 1 ≤ a ^ 2 := by nlinarith
      have : 4 * Cg / a ^ 2 ≤ 4 * Cg := div_le_self (by positivity) ha21
      have h2ν : 2 * (1 - ν) ≤ 2 := by linarith
      calc 2 * (1 - ν) * |e₁| ≤ 2 * (4 * Cg) := by
            apply mul_le_mul h2ν (he₁b.trans this) (abs_nonneg _) (by norm_num)
        _ = 8 * Cg := by ring
    calc |eν - e₁ + 2 * (1 - ν) / a ^ 2 + 4 * (1 - ν) / a ^ 3 - 2 * (1 - ν) * e₁ / a ^ 2| ≤
        |eν| + |e₁| + |2 * (1 - ν) / a ^ 2| + |4 * (1 - ν) / a ^ 3| + |2 * (1 - ν) * e₁ / a ^ 2| := by
          have t1 := abs_sub (eν - e₁ + 2 * (1 - ν) / a ^ 2 + 4 * (1 - ν) / a ^ 3)
            (2 * (1 - ν) * e₁ / a ^ 2)
          have t2 := abs_add_le (eν - e₁ + 2 * (1 - ν) / a ^ 2) (4 * (1 - ν) / a ^ 3)
          have t3 := abs_add_le (eν - e₁) (2 * (1 - ν) / a ^ 2)
          have t4 := abs_sub eν e₁
          linarith
      _ ≤ 4 * Cg / a ^ 2 + 4 * Cg / a ^ 2 + 2 / a ^ 2 + 4 / a ^ 2 + 8 * Cg / a ^ 2 := by
          gcongr
      _ = (16 * Cg + 6) / a ^ 2 := by ring
  have hg₁c : (1 - ν) / a ≤ g₁ * c := by
    rw [hc]
    calc (1 - ν) / a = a / 2 * (2 * (1 - ν) / a ^ 2) := by field_simp
      _ ≤ g₁ * (2 * (1 - ν) / a ^ 2) := by gcongr
  have hg₁cp : 0 < g₁ * c := lt_of_lt_of_le (by positivity) hg₁c
  have hg₁p : 0 < g₁ := by linarith
  rw [show (gν - g₁ - a * (1 / ν - 1)) / (g₁ * c) - 1 =
      ((gν - g₁ - a * (1 / ν - 1)) - g₁ * c) / (g₁ * c) by
        rw [div_sub_one hg₁cp.ne'], abs_div,
    abs_of_pos hg₁cp, div_le_div_iff₀ hg₁cp (by positivity)]
  calc |(gν - g₁ - a * (1 / ν - 1)) - g₁ * c| * ((1 - ν) * a) ≤
      (16 * Cg + 6) / a ^ 2 * ((1 - ν) * a) := by gcongr
    _ = (16 * Cg + 6) * ((1 - ν) / a) := by field_simp
    _ ≤ (16 * Cg + 6) * (g₁ * c) := by gcongr

end ThermoBlowup
