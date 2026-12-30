/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 2: the profile hypotheses.

`DirectHyp` collects Assumption `directv4:hyp:H` ((H1)–(H4), with the explicit constants of
`profile_hyp_H` and the cut `M = 100`), the bound `E ≤ νP²/2` that defines the true scale `P`,
`F = Ef`, the envelope `0 < f ≤ f(0)(1 + x)^{1/4}` and the exact fuel equation
`νf'' - axf' + (μ - E)f = 0`, `f'(0) = 0`; `directHyp_family` verifies it for the constructed
family at the matching zero (Corollary `directv4:actual`).
-/
import ThermoBlowup.ActualB
import ThermoBlowup.ZoneTransfer

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

/-- **The profile hypotheses of the direct argument** (Assumption `directv4:hyp:H`, with the
constants of `profile_hyp_H`, the cut `Z = 100 log P`, `η = c₀ + P(ξ - 1)`, `ξ₋ = ξ(-Z)`). -/
structure DirectHyp (a ν μ P c₀ Cq : ℝ) (E F f f' : ℝ → ℝ) : Prop where
  ha : 400 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν < 1
  hPa : exp (a / 3) ≤ P ∧ P ≤ exp a
  hμ : P ^ (-(1 / ν)) / 10 ^ 5 ≤ μ ∧ μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))
  hm1 : 1 / 120 ≤ P * exp (-(a / 2)) ∧ P * exp (-(a / 2)) ≤ 120 * a ^ 2
  hf0 : f 0 ≤ P
  hfcold : ∀ ξ ∈ Icc 0 (1 + (-(100 * log P) - c₀) / P), f ξ ≤ f 0
  henv : ∀ x, 0 ≤ x → 0 < f x ∧ f x ≤ f 0 * (1 + x) ^ (1 / 4 : ℝ)
  hE : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ ν * P ^ 2 / 2
  hEc : ContinuousOn E (Ici 0)
  hF : ∀ x, 0 ≤ x → F x = E x * f x
  hFc : ContinuousOn F (Ici 0)
  hfc : ContinuousOn f (Ici 0)
  hode : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x ∧
    HasDerivAt f' ((a * x * f' x - (μ - E x) * f x) / ν) x
  hf'0 : f' 0 = 0
  hH2 : ∀ η, |η| ≤ 100 * log P →
    |E (1 + (η - c₀) / P) / (ν * P ^ 2) - innerQ η| + |f (1 + (η - c₀) / P) - innerTheta η| ≤
      Cq * a ^ 6 / P * (1 + |η|)
  hH3i : ∀ ξ, 20 ≤ c₀ + P * (ξ - 1) → ξ ≤ 2 → 1 / 400 ≤ E ξ / (ν * P ^ 2) * (1 - f ξ)
  hH3ii : ∀ ξ, 2 ≤ ξ → P ^ 2 / (400 * (1 + ξ) ^ 2) ≤ E ξ ∧ E ξ ≤ 20 * P ^ 2 / (1 + ξ) ^ 2
  hH3iii : ∀ ξ, 20 ≤ c₀ + P * (ξ - 1) → ξ ≤ 2 →
    f ξ ≤ 23 * exp (-((c₀ + P * (ξ - 1) - 20) / 50))
  hH3iv : ∀ ξ, 2 ≤ ξ → E ξ * f ξ ≤ exp (-(P / 50)) / (1 + ξ)
  hH4 : ∀ ξ ∈ Icc 0 (1 + (-(100 * log P) - c₀) / P),
    E ξ ≤ Cq * P ^ 2 * exp (-(100 * log P))

/-- The true scale is large: `P ≥ e^{a/3} ≥ 160801` for `a ≥ 400`. -/
lemma P_large {a P : ℝ} (ha : 400 ≤ a) (hP : exp (a / 3) ≤ P) : 160801 ≤ P := by
  have h1 : exp (a / 3) = exp (a / 12) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : 1 + a / 12 ≤ exp (a / 12) := by linarith [Real.add_one_le_exp (a / 12)]
  have h3 : (34 : ℝ) ≤ 1 + a / 12 := by linarith
  have h4 : (34 : ℝ) ^ 4 ≤ exp (a / 12) ^ 4 := pow_le_pow_left₀ (by norm_num) (h3.trans h2) 4
  norm_num at h4
  linarith

/-- `100 log P + 2 ≤ P/2` for `P ≥ 160801`. -/
lemma log_cut_small {P : ℝ} (hP : 160801 ≤ P) : 100 * log P + 2 ≤ P / 2 := by
  have hP0 : 0 < P := by linarith
  have hs : 401 ≤ √P := by
    rw [show (401 : ℝ) = √(401 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hl : log P = 2 * log √P := by
    rw [← Real.log_rpow (Real.sqrt_pos.mpr hP0), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.sq_sqrt hP0.le]
  have hl2 : log √P ≤ √P - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hsq : √P * √P = P := Real.mul_self_sqrt hP0.le
  nlinarith

/-- The cut lies to the right of `0`: `ξ(η) = 1 + (η - c₀)/P ≥ 0` for `|η| ≤ 100 log P + 1`. -/
lemma xi_nonneg_of_cut {P η : ℝ} (hP : 160801 ≤ P) (hη : |η| ≤ 100 * log P + 1) :
    0 ≤ 1 + (η - innerC0) / P := by
  have hP0 : 0 < P := by linarith
  have hc := innerC0_bounds
  have h1 := log_cut_small hP
  have h2 : -P ≤ η - innerC0 := by
    have := (abs_le.mp hη).1
    linarith [hc.2]
  have h3 : -1 ≤ (η - innerC0) / P := by
    rw [le_div_iff₀ hP0]; linarith
  linarith

variable {K K' : ℝ → ℝ → ℝ}

/-- **Corollary `directv4:actual` for the constructed family**: for all large `β` and every
`ν ∈ [1/2, 1)`, the profile at the matching zero satisfies `DirectHyp` with `E = profE`,
`F = Ef(max · 0)`, `f = asmF`, `μ = famMu` and the true scale `P = asmP(ξ_m)`. -/
theorem directHyp_family (hF : ColdFamily K K') :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∃ P : ℝ, DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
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
  refine ⟨P, ?_⟩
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

end ThermoBlowup
