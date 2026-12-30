/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.ActualB2

/-!
# The true scale of `DirectHyp` is the maximum scale

* `directHyp_family_max`: `directHyp_family` with the scale `P = asmP(ξ_m) = √(2e^{w(ξ_m)}/ν)` at a
  maximum point `ξ_m` of `w` exhibited.
* `asmP_max_eq`: the scale does not depend on the maximum point.
-/

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **The direct hypotheses for the constructed family at the maximum scale**: as
`directHyp_family`, with `P = asmP(ξ_m)` for a maximum point `ξ_m ≥ 0` of `w` on `[0, ∞)`. -/
theorem directHyp_family_max (hF : ColdFamily K K') :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) ∧
      DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) (asmP K K' β ν (mZero K K' β ν) ξm)
        innerC0 Cq
        (profE K K' β ν (mZero K K' β ν))
        (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
        (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
  obtain ⟨Cq, hCq, βH, hH⟩ := profile_hyp_H hF (M := 100) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βE, -, hEnv⟩ := core_envelope_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  refine ⟨Cq, hCq, max (max βH βZ) (max βS (max βE βc)), fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβH, hβZ⟩, hβS, hβE, hβc⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨hy, hG⟩ := hZ β hβZ ν hνI
  obtain ⟨ξm, hξm, hwmax, ⟨hP1, hP2, hμ1, hμ2, hm1, hm2, hf00, hβP, hfc⟩, hH2, ⟨h3i, h3ii, h3iii,
    h3iv⟩, hH4⟩ := hH β hβH ν hνI _ hy hG
  have hSP := hS β hβS ν hνI
  obtain ⟨hfcont, henv⟩ := hEnv β hβE ν hνI
  obtain ⟨ha400, -, -, h1b, -, -, -, -, -, -, -, -⟩ := hcore β hβc ν hνI
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  set P := asmP K K' β ν (mZero K K' β ν) ξm with hPdef
  have hβν : 0 < β * ν := mul_pos (by linarith) hν0
  have hPsq : P ^ 2 = 2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
    rw [hPdef]; unfold asmP
    rw [Real.sq_sqrt (by positivity)]
  have hPl := P_large ha400 hP1
  have hP0 : 0 < P := by linarith
  have hwc : ContinuousOn (asmW K K' β ν (mZero K K' β ν)) (Ici 0) := fun x hx =>
    ((hSP.ode x hx).2.2.1).continuousAt.continuousWithinAt
  have hEc' : ContinuousOn (profE K K' β ν (mZero K K' β ν)) (Ici 0) := by
    have : ContinuousOn (fun x => exp (asmW K K' β ν (mZero K K' β ν) x)) (Ici 0) :=
      continuous_exp.comp_continuousOn hwc
    exact this.congr (fun x hx => by unfold profE; rw [max_eq_left (mem_Ici.mp hx)])
  refine ⟨ξm, hξm, hwmax, ?_⟩
  exact {
    ha := ha400
    hν1 := hν1
    hν2 := hν2
    hPa := ⟨hP1, hP2⟩
    hμ := ⟨hμ1, hμ2⟩
    hm1 := ⟨hm1, hm2⟩
    hf0 := by rw [hf00]; exact hβP
    hfcold := fun ξ hξ => (hfc ξ hξ).2
    henv := fun x hx => by
      obtain ⟨h1, h2⟩ := henv x hx
      rw [hf00]
      refine ⟨by have := mul_pos h1 hβν; rwa [div_mul_cancel₀ _ hβν.ne'] at this, ?_⟩
      rw [div_le_iff₀ hβν] at h2
      linarith
    hE := fun x hx => by
      refine ⟨(exp_pos _).le, ?_⟩
      unfold profE
      rw [max_eq_left hx]
      have h1 := exp_le_exp.mpr (hwmax x hx)
      have h2 : exp (asmW K K' β ν (mZero K K' β ν) ξm) = ν * P ^ 2 / 2 := by
        rw [hPsq]; field_simp
      linarith
    hEc := hEc'
    hF := fun x hx => by simp only [max_eq_left hx]
    hFc := by
      have h1 : ContinuousOn (fun x => profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) x) (Ici 0) := hEc'.mul hfcont
      exact h1.congr (fun x hx => by simp only [max_eq_left (mem_Ici.mp hx)])
    hfc := hfcont
    hode := fun x hx => by
      obtain ⟨h1, h2, -, -⟩ := hSP.ode x hx
      refine ⟨h1, ?_⟩
      unfold profE
      rw [max_eq_left hx]
      exact h2
    hf'0 := hSP.nf
    hH2 := fun η hη => by
      have h := hH2 η hη
      unfold momQ momF at h
      unfold profE
      rw [max_eq_left (xi_nonneg_of_cut hPl (by linarith))]
      exact h
    hH3i := fun ξ h1 h2 => by
      unfold profE
      have hc := innerC0_bounds
      have hξ : 0 ≤ ξ := by
        by_contra hneg
        push_neg at hneg
        have : P * (ξ - 1) < 0 := mul_neg_of_pos_of_neg hP0 (by linarith)
        linarith
      rw [max_eq_left hξ]
      exact h3i ξ h1 h2
    hH3ii := fun ξ h2 => by
      unfold profE
      rw [max_eq_left (by linarith)]
      exact h3ii ξ h2
    hH3iii := h3iii
    hH3iv := fun ξ h2 => by
      unfold profE
      rw [max_eq_left (by linarith)]
      exact h3iv ξ h2
    hH4 := fun ξ hξ => by
      unfold profE
      rw [max_eq_left hξ.1]
      exact hH4 ξ hξ }

/-- **The maximum scale is well defined**: two maximum points of `w` on `[0, ∞)` give the same
`P = √(2e^{w(ξ_m)}/ν)`. -/
lemma asmP_max_eq {β ν : ℝ} {y : V5} {ξ₁ ξ₂ : ℝ} (h1 : 0 ≤ ξ₁) (h2 : 0 ≤ ξ₂)
    (hm1 : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁)
    (hm2 : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₂) :
    asmP K K' β ν y ξ₁ = asmP K K' β ν y ξ₂ := by
  have e : asmW K K' β ν y ξ₁ = asmW K K' β ν y ξ₂ := le_antisymm (hm2 ξ₁ h1) (hm1 ξ₂ h2)
  unfold asmP
  rw [e]

end ThermoBlowup
