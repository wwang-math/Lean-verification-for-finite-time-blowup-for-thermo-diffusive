/-
Copyright (c) 2026. All rights reserved.

# The profile hypotheses of the direct argument at a general cut

`DirectHyp` (`ActualB2.lean`) fixes the cut `Z = 100 log P`. `DirectHypM Mc` is the same set of
hypotheses (Assumption `directv4:hyp:H` with the explicit constants of `profile_hyp_H`) at the cut
`Z = Mc log P`, together with the shortness of the cut `Mc log P + 2 ≤ P/2`.
`directHypM_family` verifies it for the constructed family at every fixed `M ≥ 10`.
-/
import ThermoBlowup.ActualB2

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

/-- **The profile hypotheses of the direct argument at the cut `Z = Mc log P`.** -/
structure DirectHypM (Mc a ν μ P c₀ Cq : ℝ) (E F f f' : ℝ → ℝ) : Prop where
  ha : 400 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν < 1
  hPa : exp (a / 3) ≤ P ∧ P ≤ exp a
  hμ : P ^ (-(1 / ν)) / 10 ^ 5 ≤ μ ∧ μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))
  hm1 : 1 / 120 ≤ P * exp (-(a / 2)) ∧ P * exp (-(a / 2)) ≤ 120 * a ^ 2
  hf0 : f 0 ≤ P
  hfcold : ∀ ξ ∈ Icc 0 (1 + (-(Mc * log P) - c₀) / P), f ξ ≤ f 0
  henv : ∀ x, 0 ≤ x → 0 < f x ∧ f x ≤ f 0 * (1 + x) ^ (1 / 4 : ℝ)
  hE : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ ν * P ^ 2 / 2
  hEc : ContinuousOn E (Ici 0)
  hF : ∀ x, 0 ≤ x → F x = E x * f x
  hFc : ContinuousOn F (Ici 0)
  hfc : ContinuousOn f (Ici 0)
  hode : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x ∧
    HasDerivAt f' ((a * x * f' x - (μ - E x) * f x) / ν) x
  hf'0 : f' 0 = 0
  hH2 : ∀ η, |η| ≤ Mc * log P →
    |E (1 + (η - c₀) / P) / (ν * P ^ 2) - innerQ η| + |f (1 + (η - c₀) / P) - innerTheta η| ≤
      Cq * a ^ 6 / P * (1 + |η|)
  hH3i : ∀ ξ, 20 ≤ c₀ + P * (ξ - 1) → ξ ≤ 2 → 1 / 400 ≤ E ξ / (ν * P ^ 2) * (1 - f ξ)
  hH3ii : ∀ ξ, 2 ≤ ξ → P ^ 2 / (400 * (1 + ξ) ^ 2) ≤ E ξ ∧ E ξ ≤ 20 * P ^ 2 / (1 + ξ) ^ 2
  hH3iii : ∀ ξ, 20 ≤ c₀ + P * (ξ - 1) → ξ ≤ 2 →
    f ξ ≤ 23 * exp (-((c₀ + P * (ξ - 1) - 20) / 50))
  hH3iv : ∀ ξ, 2 ≤ ξ → E ξ * f ξ ≤ exp (-(P / 50)) / (1 + ξ)
  hH4 : ∀ ξ ∈ Icc 0 (1 + (-(Mc * log P) - c₀) / P),
    E ξ ≤ Cq * P ^ 2 * exp (-(Mc * log P))
  hMc : 10 ≤ Mc
  hcut : Mc * log P + 2 ≤ P / 2

/-- The cut `100 log P` is an instance. -/
lemma DirectHyp.toM {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P c₀ Cq E F f f') : DirectHypM 100 a ν μ P c₀ Cq E F f f' where
  ha := H.ha
  hν1 := H.hν1
  hν2 := H.hν2
  hPa := H.hPa
  hμ := H.hμ
  hm1 := H.hm1
  hf0 := H.hf0
  hfcold := H.hfcold
  henv := H.henv
  hE := H.hE
  hEc := H.hEc
  hF := H.hF
  hFc := H.hFc
  hfc := H.hfc
  hode := H.hode
  hf'0 := H.hf'0
  hH2 := H.hH2
  hH3i := H.hH3i
  hH3ii := H.hH3ii
  hH3iii := H.hH3iii
  hH3iv := H.hH3iv
  hH4 := H.hH4
  hMc := by norm_num
  hcut := log_cut_small (P_large H.ha H.hPa.1)

/-- The cut lies to the right of `0`: `ξ(η) ≥ 0` for `|η| ≤ Mc log P + 1`. -/
lemma xi_nonneg_of_cutM {P Mc η : ℝ} (hP : 4 ≤ P) (hcut : Mc * log P + 2 ≤ P / 2)
    (hη : |η| ≤ Mc * log P + 1) : 0 ≤ 1 + (η - innerC0) / P := by
  have hP0 : 0 < P := by linarith
  have hc := innerC0_bounds
  have h2 : -P ≤ η - innerC0 := by
    have := (abs_le.mp hη).1
    linarith [hc.2]
  have h3 : -1 ≤ (η - innerC0) / P := by
    rw [le_div_iff₀ hP0]; linarith
  linarith

/-- `log P ≥ 10` and the cut `Z = Mc log P ≥ 100` under `DirectHypM`. -/
lemma DirectHypM.cut_ge {Mc a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHypM Mc a ν μ P c₀ Cq E F f f') : 100 ≤ Mc * log P := by
  have hPl := P_large H.ha H.hPa.1
  have h2 : (10 : ℝ) ≤ log P := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h1 : exp 10 = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 : exp 1 ^ 10 ≤ 2.7182818286 ^ 10 := pow_le_pow_left₀ (exp_pos 1).le h3.le 10
    rw [h1]; nlinarith
  nlinarith [H.hMc]

/-- `0 ≤ Mc` under `DirectHypM`. -/
lemma DirectHypM.Mc_nonneg {Mc a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHypM Mc a ν μ P c₀ Cq E F f f') : 0 ≤ Mc := by linarith [H.hMc]

/-- For every `M`, `M log P + 2 ≤ P/2` for all large `P`. -/
lemma eventually_cut_short (M : ℝ) : ∃ P₀ : ℝ, ∀ P ≥ P₀, M * log P + 2 ≤ P / 2 := by
  have h1 : Tendsto (fun P : ℝ => log P / P) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : ∀ᶠ P in atTop, |M| * (log P / P) ≤ 1 / 4 := by
    have := (h1.const_mul |M|)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (h2.and (eventually_ge_atTop (8 : ℝ)))
  refine ⟨P₀, fun P hP => ?_⟩
  obtain ⟨h3, h8⟩ := hP₀ P hP
  have hP0 : 0 < P := by linarith
  have hl : 0 ≤ log P := Real.log_nonneg (by linarith)
  have h4 : |M| * log P ≤ P / 4 := by
    have e : |M| * log P = |M| * (log P / P) * P := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h3 hP0.le
    linarith
  have h5 : M * log P ≤ |M| * log P := mul_le_mul_of_nonneg_right (le_abs_self M) hl
  linarith

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Corollary `directv4:actual` for the constructed family at every fixed cut `M ≥ 10`**: for
all large `β` and every `ν ∈ [1/2, 1)`, the profile at the matching zero satisfies `DirectHypM M`
with `E = profE`, `F = Ef(max · 0)`, `f = asmF`, `μ = famMu` and the true scale `P = asmP(ξ_m)`,
`ξ_m` a maximum point of `w` (`E(ξ_m) = νP²/2`); also `βν ≤ P`. -/
theorem directHypM_family (hF : ColdFamily K K') {M : ℝ} (hM : 10 ≤ M) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∃ P : ℝ, DirectHypM M (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
        (profE K K' β ν (mZero K K' β ν))
        (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
        (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧ β * ν ≤ P := by
  obtain ⟨Cq, hCq, βH, hH⟩ := profile_hyp_H hF hM
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βE, -, hEnv⟩ := core_envelope_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  obtain ⟨P₀, hP₀⟩ := eventually_cut_short M
  refine ⟨Cq, hCq, max (max βH βZ) (max (max βS (2 * P₀)) (max βE βc)), fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβH, hβZ⟩, ⟨hβS, hβP⟩, hβE, hβc⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨hy, hG⟩ := hZ β hβZ ν hνI
  obtain ⟨ξm, hξm, hwmax, ⟨hP1, hP2, hμ1, hμ2, hm1, hm2, hf00, hβP', hfc⟩, hH2, ⟨h3i, h3ii, h3iii,
    h3iv⟩, hH4⟩ := hH β hβH ν hνI _ hy hG
  have hSP := hS β hβS ν hνI
  obtain ⟨hfcont, henv⟩ := hEnv β hβE ν hνI
  obtain ⟨ha400, -, -, h1b, -, -, -, -, -, -, -, -⟩ := hcore β hβc ν hνI
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  set P := asmP K K' β ν (mZero K K' β ν) ξm with hPdef
  have hβν : 0 < β * ν := mul_pos (by linarith [P_large ha400 hP1]) hν0
  have hPsq : P ^ 2 = 2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
    rw [hPdef]; unfold asmP
    rw [Real.sq_sqrt (by positivity)]
  have hPl := P_large ha400 hP1
  have hP0 : 0 < P := by linarith
  -- the cut is short: `P ≥ βν ≥ β/2 ≥ P₀`
  have hPP₀ : P₀ ≤ P := by
    have : β / 2 ≤ β * ν := by nlinarith
    linarith
  have hcut := hP₀ P hPP₀
  have hwc : ContinuousOn (asmW K K' β ν (mZero K K' β ν)) (Ici 0) := fun x hx =>
    ((hSP.ode x hx).2.2.1).continuousAt.continuousWithinAt
  have hEc' : ContinuousOn (profE K K' β ν (mZero K K' β ν)) (Ici 0) := by
    have : ContinuousOn (fun x => exp (asmW K K' β ν (mZero K K' β ν) x)) (Ici 0) :=
      continuous_exp.comp_continuousOn hwc
    exact this.congr (fun x hx => by unfold profE; rw [max_eq_left (mem_Ici.mp hx)])
  have hEm : profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2 := by
    unfold profE
    rw [max_eq_left hξm, hPsq]
    field_simp
  refine ⟨P, ?_, ⟨ξm, hξm, hEm⟩, hβP'⟩
  exact {
    ha := ha400
    hν1 := hν1
    hν2 := hν2
    hPa := ⟨hP1, hP2⟩
    hμ := ⟨hμ1, hμ2⟩
    hm1 := ⟨hm1, hm2⟩
    hf0 := by rw [hf00]; exact hβP'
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
      rw [max_eq_left (xi_nonneg_of_cutM (by linarith) hcut (by linarith))]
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
      exact hH4 ξ hξ
    hMc := hM
    hcut := hcut }

end ThermoBlowup
