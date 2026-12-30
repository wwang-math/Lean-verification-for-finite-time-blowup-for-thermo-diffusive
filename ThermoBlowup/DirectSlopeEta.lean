/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `directv4:lem:psiv-hot`: the reaction integral in the inner variable

On `[ξ, 2]` the reaction is `Ef = νP²q_β(η)f_β(η)` with `η = η₀ + Pt`, `0 ≤ q_β ≤ 1/2` and
(H3)(iii) `f_β(η) ≤ C_f e^{−c_f(η − η_h)}`. Then
`∫_ξ^2 Ef ≤ νP·C_f/(2c_f)·e^{−c_f(η(ξ) − η_h)}` (`reaction_integral_eta`), and the slope bound of
`psiv_hot_near` takes the paper's form (`psiv_hot_near_eta`).
-/
import ThermoBlowup.DirectSlope

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `∫_ξ^b A e^{−κ(η₀ + Pt)} dt ≤ A/(κP) e^{−κ(η₀ + Pξ)}`. -/
lemma integral_exp_affine_le {A κ P η₀ ξ b : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ) (hP : 0 < P)
    (hξb : ξ ≤ b) :
    ∫ t in ξ..b, A * exp (-κ * (η₀ + P * t)) ≤ A / (κ * P) * exp (-κ * (η₀ + P * ξ)) := by
  have hd : ∀ t, HasDerivAt (fun t => -(A / (κ * P)) * exp (-κ * (η₀ + P * t)))
      (A * exp (-κ * (η₀ + P * t))) t := by
    intro t
    have h1 : HasDerivAt (fun t => -κ * (η₀ + P * t)) (-κ * P) t := by
      have := ((hasDerivAt_id t).const_mul P).const_add η₀ |>.const_mul (-κ)
      simpa using this
    have h2 := (h1.exp).const_mul (-(A / (κ * P)))
    convert h2 using 1
    field_simp
  have hcont : Continuous fun t => A * exp (-κ * (η₀ + P * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _)]
  have h3 : 0 ≤ A / (κ * P) * exp (-κ * (η₀ + P * b)) := by positivity
  linarith

/-- **The reaction integral in the inner variable** (proof of Lemma `directv4:lem:psiv-hot`).
If `Ef = νP²q_β(η)f_β(η)` on `[ξ, 2]` with `η = η₀ + Pt`, `0 ≤ q_β ≤ 1/2` and (H3)(iii)
`0 ≤ f_β(η) ≤ C_f e^{−c_f(η − η_h)}`, then `∫_ξ^2 Ef ≤ νP·C_f/(2c_f)·e^{−c_f(η(ξ) − η_h)}`. -/
theorem reaction_integral_eta {ν P η₀ ηh Cf cf ξ : ℝ} {E f q fβ : ℝ → ℝ} (hν : 0 ≤ ν)
    (hP : 0 < P) (hCf : 0 ≤ Cf) (hcf : 0 < cf) (hξ : ξ ≤ 2)
    (hEf : ∀ t ∈ Icc ξ 2, E t * f t = ν * P ^ 2 * (q (η₀ + P * t) * fβ (η₀ + P * t)))
    (hq : ∀ η, 0 ≤ q η ∧ q η ≤ 1 / 2)
    (hf : ∀ η, 0 ≤ fβ η ∧ fβ η ≤ Cf * exp (-cf * (η - ηh)))
    (hint : IntervalIntegrable (fun t => E t * f t) volume ξ 2) :
    ∫ t in ξ..2, E t * f t ≤ ν * P * Cf / (2 * cf) * exp (-cf * (η₀ + P * ξ - ηh)) := by
  set A := ν * P ^ 2 / 2 * Cf * exp (cf * ηh) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ t ∈ Icc ξ 2, E t * f t ≤ A * exp (-cf * (η₀ + P * t)) := by
    intro t ht
    rw [hEf t ht]
    obtain ⟨q0, q1⟩ := hq (η₀ + P * t)
    obtain ⟨f0, f1⟩ := hf (η₀ + P * t)
    have hqf : q (η₀ + P * t) * fβ (η₀ + P * t) ≤ 1 / 2 * (Cf * exp (-cf * (η₀ + P * t - ηh))) :=
      mul_le_mul q1 f1 f0 (by norm_num)
    have e : A * exp (-cf * (η₀ + P * t)) =
        ν * P ^ 2 * (1 / 2 * (Cf * exp (-cf * (η₀ + P * t - ηh)))) := by
      rw [hA, show -cf * (η₀ + P * t - ηh) = -cf * (η₀ + P * t) + cf * ηh by ring, exp_add]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hqf (by positivity)
  have hcont : Continuous fun t => A * exp (-cf * (η₀ + P * t)) := by fun_prop
  calc ∫ t in ξ..2, E t * f t ≤ ∫ t in ξ..2, A * exp (-cf * (η₀ + P * t)) :=
        intervalIntegral.integral_mono_on hξ hint (hcont.intervalIntegrable _ _) hpt
    _ ≤ A / (cf * P) * exp (-cf * (η₀ + P * ξ)) := integral_exp_affine_le hA0 hcf hP hξ
    _ = ν * P * Cf / (2 * cf) * exp (-cf * (η₀ + P * ξ - ηh)) := by
        rw [hA, show -cf * (η₀ + P * ξ - ηh) = -cf * (η₀ + P * ξ) + cf * ηh by ring, exp_add]
        field_simp

/-- **Lemma `directv4:lem:psiv-hot`, the bound on `[ξ_+, 2]` in the paper's form**:
`|ψ_v'(ξ)| ≤ 3|λ|S_v/a + (A₊ + 18LS_v)νP·C_f/(2c_f)·e^{−c_f(η(ξ) − η_h)} +
(A₊ + 6LS_v)e^{−c_fP}/(2a)`. -/
theorem psiv_hot_near_eta {a lam L Sv Ap cfP ξ ψv' ν P η₀ ηh Cf cf : ℝ}
    {ψv E f ς q fβ : ℝ → ℝ}
    (ha : 0 < a) (hξ1 : 1 / 2 ≤ ξ) (hξ2 : ξ ≤ 2) (hL : 0 ≤ L) (hSv : 0 ≤ Sv) (hAp : 0 ≤ Ap)
    (hflux : gw a ξ * ψv' = -∫ t in Ioi ξ, gw a t * (lam * ψv t - E t * f t * ς t))
    (hGint : IntegrableOn (fun t => gw a t * (lam * ψv t - E t * f t * ς t)) (Ioi ξ))
    (hEc : ContinuousOn E (Ici ξ)) (hfc : ContinuousOn f (Ici ξ))
    (hςc : ContinuousOn ς (Ici ξ))
    (hψv : ∀ t ≥ ξ, |ψv t| ≤ Sv * (1 + t))
    (hEf0 : ∀ t ≥ ξ, 0 ≤ E t * f t)
    (hEf : ∀ t ≥ 2, E t * f t * (1 + t) ≤ exp (-cfP))
    (hς : ∀ t ≥ ξ, |ς t| ≤ Ap + 6 * L * Sv * (1 + t))
    (hν : 0 ≤ ν) (hP : 0 < P) (hCf : 0 ≤ Cf) (hcf : 0 < cf)
    (hEfη : ∀ t ∈ Icc ξ 2, E t * f t = ν * P ^ 2 * (q (η₀ + P * t) * fβ (η₀ + P * t)))
    (hq : ∀ η, 0 ≤ q η ∧ q η ≤ 1 / 2)
    (hfβ : ∀ η, 0 ≤ fβ η ∧ fβ η ≤ Cf * exp (-cf * (η - ηh))) :
    |ψv'| ≤ 3 * |lam| * Sv / a +
      (Ap + 18 * L * Sv) * (ν * P * Cf / (2 * cf) * exp (-cf * (η₀ + P * ξ - ηh))) +
      (Ap + 6 * L * Sv) * exp (-cfP) / (2 * a) := by
  have h := psiv_hot_near ha hξ1 hξ2 hL hSv hAp hflux hGint hEc hfc hςc hψv hEf0 hEf hς
  have hint : IntervalIntegrable (fun t => E t * f t) volume ξ 2 :=
    ((hEc.mul hfc).mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hξ2
  have hI := reaction_integral_eta hν hP hCf hcf hξ2 hEfη hq hfβ hint
  have hc : 0 ≤ Ap + 18 * L * Sv := by positivity
  calc |ψv'| ≤ 3 * |lam| * Sv / a + (Ap + 18 * L * Sv) * (∫ t in ξ..2, E t * f t) +
        (Ap + 6 * L * Sv) * exp (-cfP) / (2 * a) := h
    _ ≤ _ := by gcongr

end ThermoBlowup
