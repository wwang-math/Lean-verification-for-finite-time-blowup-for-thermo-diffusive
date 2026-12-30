/-
# The hot half-line along curves of parameters, II: first differences

For two parameter points (later `t` and `t₀` on a curve) the hot solutions are compared in the
fixed coordinate `y ≥ 0`, `x_i = R_i + y`. In the paper's notation (Steps 3 and 5 of the proof of
Lemma `hotv3:construction`), with `ρ = -f'/f`, `τ = ω' = w' - v_a`, `h = ax/ν`, `V = (E - μ)/ν`,
`E = e^{W + ω}`, `r = LEf`, `f = A e^{-∫ρ}`:

> the logarithmic fuel slopes satisfy `(ρ₁ - ρ₂)' = k₁₂(ρ₁ - ρ₂) + (h₁ - h₂)ρ₂ - (V₁ - V₂)`,
> `k₁₂ = ρ₁ + ρ₂ + h₁ ≥ c(ax + P/x)`; the difference is bounded, so the kernel inequality applies;
> `|r₁ - r₂| ≤ max(r₁, r₂)|log r₁ - log r₂|` avoids any exponential loss, and the reaction
> difference is absorbed by the fuel decay.

The temperature differences satisfy `(τ₁ - τ₂)' = a₁x₁(τ₁ - τ₂) + (a₁x₁ - a₂x₂)τ₂ - (r₁ - r₂)`.
-/
import ThermoBlowup.HotC1Lin

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Weighted integrals -/

lemma continuousOn_div_pow_shift {R y : ℝ} (hR : 0 < R) (hy : 0 ≤ y) (N : ℝ) (n : ℕ) :
    ContinuousOn (fun u : ℝ => N / (R + u) ^ n) (uIcc 0 y) := by
  apply ContinuousOn.div continuousOn_const
  · exact (by fun_prop : Continuous fun u : ℝ => (R + u) ^ n).continuousOn
  · intro u hu
    rw [uIcc_of_le hy] at hu
    have : 0 < R + u := by linarith [hu.1]
    exact pow_ne_zero n this.ne'

lemma continuousOn_inv_pow_shift {R y : ℝ} (hR : 0 < R) (hy : 0 ≤ y) (n : ℕ) :
    ContinuousOn (fun u : ℝ => 1 / (R + u) ^ n) (uIcc 0 y) :=
  continuousOn_div_pow_shift hR hy 1 n

lemma integral_inv_sq_shift {R y : ℝ} (hR : 0 < R) (hy : 0 ≤ y) :
    ∫ u in (0 : ℝ)..y, 1 / (R + u) ^ 2 = 1 / R - 1 / (R + y) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -(1 / (R + u)))]
  · simp only [add_zero]; ring
  · intro u hu
    rw [uIcc_of_le hy] at hu
    have hu0 : 0 < R + u := by linarith [hu.1]
    have h := (((hasDerivAt_id' u).const_add R).inv hu0.ne').neg
    simp only [one_div]
    convert h using 1
    field_simp
  · exact (continuousOn_inv_pow_shift hR hy 2).intervalIntegrable

lemma integral_inv_shift {R y : ℝ} (hR : 0 < R) (hy : 0 ≤ y) :
    ∫ u in (0 : ℝ)..y, 1 / (R + u) = log ((R + y) / R) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => log (R + u)),
    log_div (by linarith) hR.ne', add_zero]
  · intro u hu
    rw [uIcc_of_le hy] at hu
    have hu0 : 0 < R + u := by linarith [hu.1]
    have h := ((hasDerivAt_id' u).const_add R).log hu0.ne'
    convert h using 1
  · have := (continuousOn_inv_pow_shift hR hy 1).intervalIntegrable (μ := volume)
    simpa using this

lemma abs_integral_le_inv_sq_shift {g : ℝ → ℝ} {R y N : ℝ} (hR : 0 < R) (hy : 0 ≤ y)
    (hN : 0 ≤ N) (hb : ∀ u ∈ Icc 0 y, |g u| ≤ N / (R + u) ^ 2) :
    |∫ u in (0 : ℝ)..y, g u| ≤ N / R := by
  have hint : IntervalIntegrable (fun u => N / (R + u) ^ 2) volume 0 y :=
    (continuousOn_div_pow_shift hR hy N 2).intervalIntegrable
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hy
    (Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hb u ⟨hu.1.le, hu.2⟩) hint
  have e : ∫ u in (0 : ℝ)..y, N / (R + u) ^ 2 = N * (1 / R - 1 / (R + y)) := by
    rw [← integral_inv_sq_shift hR hy, ← intervalIntegral.integral_const_mul]
    congr 1; funext u; ring
  rw [e, Real.norm_eq_abs] at h
  have h1 : 0 ≤ N * (1 / (R + y)) :=
    mul_nonneg hN (by have : 0 < R + y := by linarith
                      positivity)
  have h2 : N * (1 / R - 1 / (R + y)) ≤ N / R := by
    rw [mul_sub]
    have : N * (1 / R) = N / R := by ring
    linarith
  linarith

lemma abs_integral_le_inv_shift {g : ℝ → ℝ} {R y N : ℝ} (hR : 0 < R) (hy : 0 ≤ y)
    (hb : ∀ u ∈ Icc 0 y, |g u| ≤ N / (R + u)) :
    |∫ u in (0 : ℝ)..y, g u| ≤ N * log ((R + y) / R) := by
  have hint : IntervalIntegrable (fun u => N / (R + u)) volume 0 y := by
    have := (continuousOn_div_pow_shift hR hy N 1).intervalIntegrable (μ := volume)
    simpa using this
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hy
    (Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hb u ⟨hu.1.le, hu.2⟩) hint
  have e : ∫ u in (0 : ℝ)..y, N / (R + u) = N * log ((R + y) / R) := by
    rw [← integral_inv_shift hR hy, ← intervalIntegral.integral_const_mul]
    congr 1; funext u; ring
  rw [e, Real.norm_eq_abs] at h
  exact h

/-! ### The difference equations -/

/-- `(ρ₁ - ρ₂)' = (ρ₁ + ρ₂ + h₁)(ρ₁ - ρ₂) + (h₁ - h₂)ρ₂ - (V₁ - V₂)`. -/
lemma hasDerivAt_riccati_sub {ρ₁ ρ₂ : ℝ → ℝ} {h₁ h₂ V₁ V₂ y : ℝ}
    (h1 : HasDerivAt ρ₁ (ρ₁ y ^ 2 + h₁ * ρ₁ y - V₁) y)
    (h2 : HasDerivAt ρ₂ (ρ₂ y ^ 2 + h₂ * ρ₂ y - V₂) y) :
    HasDerivAt (fun y => ρ₁ y - ρ₂ y)
      ((ρ₁ y + ρ₂ y + h₁) * (ρ₁ y - ρ₂ y) + ((h₁ - h₂) * ρ₂ y - (V₁ - V₂))) y :=
  (h1.sub h2).congr_deriv (by ring)

/-- `(τ₁ - τ₂)' = k₁(τ₁ - τ₂) + (k₁ - k₂)τ₂ - (r₁ - r₂)`. -/
lemma hasDerivAt_linear_sub {τ₁ τ₂ : ℝ → ℝ} {k₁ k₂ r₁ r₂ y : ℝ}
    (h1 : HasDerivAt τ₁ (k₁ * τ₁ y - r₁) y) (h2 : HasDerivAt τ₂ (k₂ * τ₂ y - r₂) y) :
    HasDerivAt (fun y => τ₁ y - τ₂ y) (k₁ * (τ₁ y - τ₂ y) + ((k₁ - k₂) * τ₂ y - (r₁ - r₂))) y :=
  (h1.sub h2).congr_deriv (by ring)

/-! ### Primitives on `[0, ∞)` -/

lemma continuousOn_primitive_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun y => ∫ u in (0 : ℝ)..y, g u) (Ici 0) := by
  intro y₀ hy₀
  have hy0 : (0 : ℝ) ≤ y₀ := hy₀
  have hsub : uIcc (0 : ℝ) (y₀ + 1) ⊆ Ici 0 := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Ici_self
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0)
    (b := y₀ + 1) ((hg.mono hsub).integrableOn_compact isCompact_uIcc)
  have hmem : y₀ ∈ uIcc (0 : ℝ) (y₀ + 1) := by rw [uIcc_of_le (by linarith)]; exact ⟨hy0, by linarith⟩
  refine (hc y₀ hmem).mono_of_mem_nhdsWithin ?_
  rw [uIcc_of_le (by linarith)]
  exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ))
    (Iio_mem_nhds (by linarith : y₀ < y₀ + 1))) (fun u hu => ⟨hu.1, hu.2.le⟩)

lemma intervalIntegrable_of_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable g volume 0 y :=
  (hg.mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable

lemma continuousOn_of_hasDerivAt_Ici {g g' : ℝ → ℝ} (h : ∀ y ≥ (0 : ℝ), HasDerivAt g (g' y) y) :
    ContinuousOn g (Ici 0) := fun y hy => (h y hy).continuousAt.continuousWithinAt

/-! ### Two hot solutions -/

/-- **Two hot solutions in the fixed coordinate `y`** (at two parameter points), in the form
`ρ' = ρ² + hρ - V`, `τ' = axτ - r` with `ω = ∫_0^y τ`, `E = e^{W + ω}`, `r = LEe^{l - ∫ρ}`. -/
structure HotTwo (ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ : ℝ) (W₁ W₀ ρ₁ ρ₀ τ₁ τ₀ : ℝ → ℝ) : Prop where
  hν : 0 < ν
  hL : 0 < L
  ha₀ : 0 < a₀
  ha₁ : 0 < a₁
  hR₀ : 1 ≤ R₀
  hR₁ : 1 ≤ R₁
  hW₁ : ContinuousOn W₁ (Ici 0)
  hW₀ : ContinuousOn W₀ (Ici 0)
  hρ₁ : ∀ y ≥ (0 : ℝ), HasDerivAt ρ₁ (ρ₁ y ^ 2 + a₁ * (R₁ + y) / ν * ρ₁ y -
    (exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) - μ₁) / ν) y
  hρ₀ : ∀ y ≥ (0 : ℝ), HasDerivAt ρ₀ (ρ₀ y ^ 2 + a₀ * (R₀ + y) / ν * ρ₀ y -
    (exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) - μ₀) / ν) y
  hτ₁ : ∀ y ≥ (0 : ℝ), HasDerivAt τ₁ (a₁ * (R₁ + y) * τ₁ y -
    L * exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) * exp (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u)) y
  hτ₀ : ∀ y ≥ (0 : ℝ), HasDerivAt τ₀ (a₀ * (R₀ + y) * τ₀ y -
    L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u)) y

/-- The constant `G₀ = (2Δa + a₀ΔR)C_ρ/(νk₂) + C_EΔW/(νk₁) + Δμ/(νk₂)` of the fuel difference. -/
noncomputable def hotG0 (ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW : ℝ) : ℝ :=
  (2 * Δa + a₀ * ΔR) * Cρ / (ν * k₂) + CE * ΔW / (ν * k₁) + Δμ / (ν * k₂)

/-- The constant `A₀` of the temperature difference. -/
noncomputable def hotA0 (ν a₁ a₀ k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW : ℝ) : ℝ :=
  2 / a₁ * ((2 * Δa + a₀ * ΔR) * δτ + Cr * (ΔW + Δl + hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW / Λ))

namespace HotTwo

variable {ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ : ℝ} {W₁ W₀ ρ₁ ρ₀ τ₁ τ₀ : ℝ → ℝ}

lemma cρ₁ (hT : HotTwo ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ W₁ W₀ ρ₁ ρ₀ τ₁ τ₀) : ContinuousOn ρ₁ (Ici 0) :=
  continuousOn_of_hasDerivAt_Ici hT.hρ₁
lemma cρ₀ (hT : HotTwo ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ W₁ W₀ ρ₁ ρ₀ τ₁ τ₀) : ContinuousOn ρ₀ (Ici 0) :=
  continuousOn_of_hasDerivAt_Ici hT.hρ₀
lemma cτ₁ (hT : HotTwo ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ W₁ W₀ ρ₁ ρ₀ τ₁ τ₀) : ContinuousOn τ₁ (Ici 0) :=
  continuousOn_of_hasDerivAt_Ici hT.hτ₁
lemma cτ₀ (hT : HotTwo ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ W₁ W₀ ρ₁ ρ₀ τ₁ τ₀) : ContinuousOn τ₀ (Ici 0) :=
  continuousOn_of_hasDerivAt_Ici hT.hτ₀

/-- The exponent of `E` is continuous on `[0, ∞)`. -/
lemma cEx {W τ : ℝ → ℝ} (hW : ContinuousOn W (Ici 0)) (hτ : ContinuousOn τ (Ici 0)) :
    ContinuousOn (fun y => W y + ∫ u in (0 : ℝ)..y, τ u) (Ici 0) :=
  hW.add (continuousOn_primitive_Ici hτ)

end HotTwo

namespace HotTwo

variable {ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ : ℝ} {W₁ W₀ ρ₁ ρ₀ τ₁ τ₀ : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **One step of the two-point estimate**: if `x₀²|τ₁ - τ₀| ≤ N` on `[0, ∞)` then
`x₀|ρ₁ - ρ₀| ≤ G₀ + C_EN/(νk₁)` and `x₀²|τ₁ - τ₀| ≤ A₀ + κN`, `κ = (2C_r/a₁)(1 + C_E/(νk₁Λ))`. -/
lemma step (hT : HotTwo ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ W₁ W₀ ρ₁ ρ₀ τ₁ τ₀)
    {k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW N : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hΛ : 0 < Λ) (hCE : 0 ≤ CE) (hCr : 0 ≤ Cr)
    (hδτ : 0 ≤ δτ) (hCρ : 0 ≤ Cρ)
    (hK : ∀ y ≥ (0 : ℝ), k₁ / (R₀ + y) ≤ ρ₁ y + ρ₀ y + a₁ * (R₁ + y) / ν ∧
      k₂ * (R₀ + y) ≤ ρ₁ y + ρ₀ y + a₁ * (R₁ + y) / ν)
    (hρb : ∀ y ≥ (0 : ℝ), |ρ₁ y| ≤ Cρ / (R₀ + y) ∧ |ρ₀ y| ≤ Cρ / (R₀ + y))
    (hτb : ∀ y ≥ (0 : ℝ), |τ₀ y| ≤ δτ / (R₀ + y) ^ 2)
    (hEb : ∀ y ≥ (0 : ℝ), exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) ≤ CE / (R₀ + y) ^ 2 ∧
      exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) ≤ CE / (R₀ + y) ^ 2)
    (hrb : ∀ y ≥ (0 : ℝ),
      L * exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) * exp (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ≤ Cr / (R₀ + y) ∧
      L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ≤ Cr / (R₀ + y))
    (hda : |a₁ - a₀| ≤ Δa) (hdR : |R₁ - R₀| ≤ ΔR) (hdR2 : ΔR ≤ 1 / 2) (hdμ : |μ₁ - μ₀| ≤ Δμ)
    (hdl : |l₁ - l₀| ≤ Δl) (hdW : ∀ y ≥ (0 : ℝ), |W₁ y - W₀ y| ≤ ΔW)
    (hN : ∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y| ≤ N) :
    (∀ y ≥ (0 : ℝ), (R₀ + y) * |ρ₁ y - ρ₀ y| ≤
      hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW + CE * N / (ν * k₁)) ∧
    ∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y| ≤
      hotA0 ν a₁ a₀ k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW +
        2 * Cr / a₁ * (1 + CE / (ν * k₁ * Λ)) * N := by
  have hν := hT.hν
  have hL := hT.hL
  have ha₀ := hT.ha₀
  have ha₁ := hT.ha₁
  have hR₀ := hT.hR₀
  have hR₁ := hT.hR₁
  have hR₀0 : 0 < R₀ := by linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) (hN 0 le_rfl)
  have hΔa : 0 ≤ Δa := le_trans (abs_nonneg _) hda
  have hΔR : 0 ≤ ΔR := le_trans (abs_nonneg _) hdR
  have hΔμ : 0 ≤ Δμ := le_trans (abs_nonneg _) hdμ
  have hΔl : 0 ≤ Δl := le_trans (abs_nonneg _) hdl
  have hΔW : 0 ≤ ΔW := le_trans (abs_nonneg _) (hdW 0 le_rfl)
  -- abbreviations
  set X₁ : ℝ → ℝ := fun y => W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u with hX₁
  set X₀ : ℝ → ℝ := fun y => W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u with hX₀
  set Λ₁ : ℝ → ℝ := fun y => X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u) with hΛ₁
  set Λ₀ : ℝ → ℝ := fun y => X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) with hΛ₀
  have hcX₁ : ContinuousOn X₁ (Ici 0) := cEx hT.hW₁ hT.cτ₁
  have hcX₀ : ContinuousOn X₀ (Ici 0) := cEx hT.hW₀ hT.cτ₀
  have hcI₁ : ContinuousOn (fun y => ∫ u in (0 : ℝ)..y, ρ₁ u) (Ici 0) :=
    continuousOn_primitive_Ici hT.cρ₁
  have hcI₀ : ContinuousOn (fun y => ∫ u in (0 : ℝ)..y, ρ₀ u) (Ici 0) :=
    continuousOn_primitive_Ici hT.cρ₀
  -- (i) the corrections `ω`
  have hω : ∀ y ≥ (0 : ℝ), |X₁ y - X₀ y| ≤ ΔW + N := by
    intro y hy
    have h1 : (∫ u in (0 : ℝ)..y, τ₁ u) - ∫ u in (0 : ℝ)..y, τ₀ u =
        ∫ u in (0 : ℝ)..y, (τ₁ u - τ₀ u) :=
      (intervalIntegral.integral_sub (intervalIntegrable_of_Ici hT.cτ₁ hy)
        (intervalIntegrable_of_Ici hT.cτ₀ hy)).symm
    have h2 := abs_integral_le_inv_sq_shift (g := fun u => τ₁ u - τ₀ u) hR₀0 hy hN0
      (fun u hu => by
        have h3 := hN u hu.1
        rw [le_div_iff₀ (by have : 0 < R₀ + u := by linarith [hu.1]
                            positivity)]
        linarith [mul_comm ((R₀ + u) ^ 2) |τ₁ u - τ₀ u|])
    have h4 : N / R₀ ≤ N := div_le_self hN0 hR₀
    have e : X₁ y - X₀ y = (W₁ y - W₀ y) + ∫ u in (0 : ℝ)..y, (τ₁ u - τ₀ u) := by
      simp only [hX₁, hX₀]; rw [← h1]; ring
    rw [e]
    have := abs_add_le (W₁ y - W₀ y) (∫ u in (0 : ℝ)..y, (τ₁ u - τ₀ u))
    linarith [hdW y hy]
  -- (ii) `E`
  have hE : ∀ y ≥ (0 : ℝ), |exp (X₁ y) - exp (X₀ y)| ≤ CE / (R₀ + y) ^ 2 * (ΔW + N) := by
    intro y hy
    have h1 := abs_exp_sub_exp_le (X₁ y) (X₀ y)
    have h2 : exp (max (X₁ y) (X₀ y)) ≤ CE / (R₀ + y) ^ 2 := by
      rcases le_total (X₁ y) (X₀ y) with h | h
      · rw [max_eq_right h]; exact (hEb y hy).2
      · rw [max_eq_left h]; exact (hEb y hy).1
    calc _ ≤ _ := h1
      _ ≤ CE / (R₀ + y) ^ 2 * (ΔW + N) :=
        mul_le_mul h2 (hω y hy) (abs_nonneg _) (by have : 0 < R₀ + y := by linarith
                                                   positivity)
  -- (iii) the fuel slopes
  set G' := hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW + CE * N / (ν * k₁) with hG'
  have hG'0 : 0 ≤ G' := by rw [hG']; unfold hotG0; positivity
  have hρ : ∀ y ≥ (0 : ℝ), (R₀ + y) * |ρ₁ y - ρ₀ y| ≤ G' := by
    intro y hy
    have hx : 0 < R₀ + y := by linarith
    have hkc : ContinuousOn (fun t => ρ₁ t + ρ₀ t + a₁ * (R₁ + t) / ν) (Ici y) :=
      ((hT.cρ₁.add hT.cρ₀).add (by fun_prop : Continuous fun t => a₁ * (R₁ + t) / ν).continuousOn).mono
        (Ici_subset_Ici.mpr hy)
    have hFc : ContinuousOn (fun t => (a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) * ρ₀ t -
        ((exp (X₁ t) - μ₁) / ν - (exp (X₀ t) - μ₀) / ν)) (Ici y) := by
      refine (ContinuousOn.sub (ContinuousOn.mul (by fun_prop) hT.cρ₀) ?_).mono
        (Ici_subset_Ici.mpr hy)
      exact ((hcX₁.rexp.sub continuousOn_const).div_const ν).sub
        ((hcX₀.rexp.sub continuousOn_const).div_const ν)
    have hb := bdd_sol_le' (k := fun t => ρ₁ t + ρ₀ t + a₁ * (R₁ + t) / ν)
      (e := fun t => ρ₁ t - ρ₀ t) (y := y) (c := k₂) (B := 2 * Cρ) (G := G' / (R₀ + y))
      hkc hk₂
      (fun t ht => by
        have h1 := (hK t (hy.trans ht)).2
        have h2 : k₂ ≤ k₂ * (R₀ + t) := le_mul_of_one_le_right hk₂.le (by linarith [hy.trans ht])
        linarith)
      hFc
      (fun t ht => hasDerivAt_riccati_sub (hT.hρ₁ t (hy.trans ht)) (by
        have := hT.hρ₀ t (hy.trans ht)
        exact this))
      (fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        obtain ⟨h1, h2⟩ := hρb t ht0
        have h3 : Cρ / (R₀ + t) ≤ Cρ := div_le_self hCρ (by linarith)
        have := abs_sub (ρ₁ t) (ρ₀ t)
        linarith)
      (fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := hy.trans ht
        have hxt : 0 < R₀ + t := by linarith
        have hxt1 : 1 ≤ R₀ + t := by linarith
        obtain ⟨hK1, hK2⟩ := hK t ht0
        set k := ρ₁ t + ρ₀ t + a₁ * (R₁ + t) / ν with hk
        have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hK2
        -- `T₁ = |Δh||ρ₀| ≤ (2Δa + a₀ΔR)C_ρ/ν`
        have hR1t : R₁ + t ≤ 2 * (R₀ + t) := by
          have := (abs_le.mp hdR).2; linarith
        have hdh : |a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν| ≤
            (2 * Δa * (R₀ + t) + a₀ * ΔR) / ν := by
          have e : a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν =
              ((a₁ - a₀) * (R₁ + t) + a₀ * (R₁ - R₀)) / ν := by ring
          rw [e, abs_div, abs_of_pos hν, div_le_div_iff_of_pos_right hν]
          have h1 := abs_add_le ((a₁ - a₀) * (R₁ + t)) (a₀ * (R₁ - R₀))
          rw [abs_mul, abs_mul, abs_of_pos ha₀, abs_of_pos (by linarith : (0 : ℝ) < R₁ + t)] at h1
          have h2 : |a₁ - a₀| * (R₁ + t) ≤ Δa * (2 * (R₀ + t)) :=
            mul_le_mul hda hR1t (by linarith) hΔa
          have h3 : a₀ * |R₁ - R₀| ≤ a₀ * ΔR := mul_le_mul_of_nonneg_left hdR ha₀.le
          linarith
        have hT1 : |(a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) * ρ₀ t| ≤
            (2 * Δa + a₀ * ΔR) * Cρ / ν := by
          rw [abs_mul]
          have h1 := (hρb t ht0).2
          have h2 : (2 * Δa * (R₀ + t) + a₀ * ΔR) / ν * (Cρ / (R₀ + t)) ≤
              (2 * Δa + a₀ * ΔR) * Cρ / ν := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hν]
            have h3 : a₀ * ΔR * Cρ ≤ a₀ * ΔR * Cρ * (R₀ + t) :=
              le_mul_of_one_le_right (by positivity) hxt1
            nlinarith [mul_nonneg (mul_nonneg ha₀.le hΔR) hCρ]
          calc _ ≤ (2 * Δa * (R₀ + t) + a₀ * ΔR) / ν * (Cρ / (R₀ + t)) :=
                mul_le_mul hdh h1 (abs_nonneg _) (by positivity)
            _ ≤ _ := h2
        -- `T₂ + T₃ = |ΔV|`
        have hT2 : |(exp (X₁ t) - μ₁) / ν - (exp (X₀ t) - μ₀) / ν| ≤
            CE / (R₀ + t) ^ 2 * (ΔW + N) / ν + Δμ / ν := by
          have e : (exp (X₁ t) - μ₁) / ν - (exp (X₀ t) - μ₀) / ν =
              (exp (X₁ t) - exp (X₀ t)) / ν - (μ₁ - μ₀) / ν := by ring
          rw [e]
          have h1 := abs_sub ((exp (X₁ t) - exp (X₀ t)) / ν) ((μ₁ - μ₀) / ν)
          rw [abs_div, abs_div, abs_of_pos hν] at h1
          have h2 : |exp (X₁ t) - exp (X₀ t)| / ν ≤ CE / (R₀ + t) ^ 2 * (ΔW + N) / ν :=
            div_le_div_of_nonneg_right (hE t ht0) hν.le
          have h3 : |μ₁ - μ₀| / ν ≤ Δμ / ν := div_le_div_of_nonneg_right hdμ hν.le
          linarith
        -- compare with `G'k/x₀(y)`
        have hxy : R₀ + y ≤ R₀ + t := by linarith
        have hk2' : k₂ ≤ k / (R₀ + t) := by rw [le_div_iff₀ hxt]; linarith
        have hk1' : k₁ / (R₀ + t) ^ 2 ≤ k / (R₀ + t) := by
          have e : k₁ / (R₀ + t) ^ 2 = k₁ / (R₀ + t) / (R₀ + t) := by rw [div_div, ← sq]
          rw [e]; exact div_le_div_of_nonneg_right hK1 hxt.le
        have hc1 : (2 * Δa + a₀ * ΔR) * Cρ / ν ≤
            (2 * Δa + a₀ * ΔR) * Cρ / (ν * k₂) * (k / (R₀ + t)) := by
          have := mul_le_mul_of_nonneg_left hk2' (by positivity :
            (0 : ℝ) ≤ (2 * Δa + a₀ * ΔR) * Cρ / (ν * k₂))
          have e : (2 * Δa + a₀ * ΔR) * Cρ / (ν * k₂) * k₂ = (2 * Δa + a₀ * ΔR) * Cρ / ν := by
            field_simp
          linarith
        have hc2 : CE / (R₀ + t) ^ 2 * (ΔW + N) / ν ≤
            CE * (ΔW + N) / (ν * k₁) * (k / (R₀ + t)) := by
          have := mul_le_mul_of_nonneg_left hk1' (by positivity :
            (0 : ℝ) ≤ CE * (ΔW + N) / (ν * k₁))
          have e : CE * (ΔW + N) / (ν * k₁) * (k₁ / (R₀ + t) ^ 2) =
              CE / (R₀ + t) ^ 2 * (ΔW + N) / ν := by field_simp
          linarith
        have hc3 : Δμ / ν ≤ Δμ / (ν * k₂) * (k / (R₀ + t)) := by
          have := mul_le_mul_of_nonneg_left hk2' (by positivity : (0 : ℝ) ≤ Δμ / (ν * k₂))
          have e : Δμ / (ν * k₂) * k₂ = Δμ / ν := by field_simp
          linarith
        have hsum : (2 * Δa + a₀ * ΔR) * Cρ / (ν * k₂) + CE * (ΔW + N) / (ν * k₁) +
            Δμ / (ν * k₂) = G' := by
          rw [hG']; unfold hotG0; ring
        have h4 := abs_sub ((a₁ * (R₁ + t) / ν - a₀ * (R₀ + t) / ν) * ρ₀ t)
          ((exp (X₁ t) - μ₁) / ν - (exp (X₀ t) - μ₀) / ν)
        have h5 : G' * (k / (R₀ + t)) ≤ G' / (R₀ + y) * k := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hxt hx]
          exact mul_le_mul_of_nonneg_left hxy (mul_nonneg hG'0 hk0.le)
        have h6 : (2 * Δa + a₀ * ΔR) * Cρ / (ν * k₂) * (k / (R₀ + t)) +
            CE * (ΔW + N) / (ν * k₁) * (k / (R₀ + t)) + Δμ / (ν * k₂) * (k / (R₀ + t)) =
            G' * (k / (R₀ + t)) := by rw [← hsum]; ring
        linarith)
    have hx0 : 0 < R₀ + y := hx
    rw [mul_comm, ← le_div_iff₀ hx0]
    exact hb
  refine ⟨hρ, ?_⟩
  -- (iv) the reactions
  set M := ΔW + N + Δl + G' / Λ with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hr : ∀ y ≥ (0 : ℝ), |L * exp (X₁ y) * exp (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u) -
      L * exp (X₀ y) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u)| ≤ Cr / (R₀ + y) * M := by
    intro y hy
    have hx : 0 < R₀ + y := by linarith
    have hlog : 0 ≤ log ((R₀ + y) / R₀) := log_nonneg (by rw [le_div_iff₀ hR₀0]; linarith)
    have e1 : ∀ (X l I : ℝ), L * exp X * exp (l - I) = L * exp (X + (l - I)) := by
      intro X l I; rw [exp_add]; ring
    rw [e1, e1]
    -- `|ΔΛ| ≤ M(1 + Λ log(x₀/R₀))`
    have hI : |(∫ u in (0 : ℝ)..y, ρ₁ u) - ∫ u in (0 : ℝ)..y, ρ₀ u| ≤
        G' * log ((R₀ + y) / R₀) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_of_Ici hT.cρ₁ hy)
        (intervalIntegrable_of_Ici hT.cρ₀ hy)]
      exact abs_integral_le_inv_shift hR₀0 hy (fun u hu => by
        have h1 := hρ u hu.1
        rw [le_div_iff₀ (by have : 0 < R₀ + u := by linarith [hu.1]
                            positivity)]
        linarith [mul_comm (R₀ + u) |ρ₁ u - ρ₀ u|])
    have hΔΛ : |(X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u)) - (X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u))| ≤
        M * (1 + Λ * log ((R₀ + y) / R₀)) := by
      have e : (X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u)) - (X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u)) =
          (X₁ y - X₀ y) + (l₁ - l₀) - ((∫ u in (0 : ℝ)..y, ρ₁ u) - ∫ u in (0 : ℝ)..y, ρ₀ u) := by
        ring
      rw [e]
      have h1 := abs_sub ((X₁ y - X₀ y) + (l₁ - l₀))
        ((∫ u in (0 : ℝ)..y, ρ₁ u) - ∫ u in (0 : ℝ)..y, ρ₀ u)
      have h2 := abs_add_le (X₁ y - X₀ y) (l₁ - l₀)
      have h3 := hω y hy
      have h4 : (ΔW + N + Δl) ≤ (ΔW + N + Δl) * (1 + Λ * log ((R₀ + y) / R₀)) :=
        le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg hΛ.le hlog])
      have h5 : G' * log ((R₀ + y) / R₀) ≤ G' / Λ * (1 + Λ * log ((R₀ + y) / R₀)) := by
        have e2 : G' / Λ * (1 + Λ * log ((R₀ + y) / R₀)) = G' / Λ + G' * log ((R₀ + y) / R₀) := by
          field_simp
        rw [e2]; linarith [div_nonneg hG'0 hΛ.le]
      have e3 : M * (1 + Λ * log ((R₀ + y) / R₀)) =
          (ΔW + N + Δl) * (1 + Λ * log ((R₀ + y) / R₀)) +
            G' / Λ * (1 + Λ * log ((R₀ + y) / R₀)) := by rw [hM]; ring
      linarith
    have h1 := abs_exp_sub_exp_le (X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u))
      (X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u))
    have hmax : L * exp (max (X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u))
        (X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u))) * (1 + Λ * log ((R₀ + y) / R₀)) ≤
        Cr / (R₀ + y) := by
      obtain ⟨hr1, hr0⟩ := hrb y hy
      rw [e1] at hr1 hr0
      rcases le_total (X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u))
        (X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u)) with h | h
      · rw [max_eq_right h]; exact hr0
      · rw [max_eq_left h]; exact hr1
    rw [← mul_sub, abs_mul, abs_of_pos hL]
    calc L * |exp (X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u)) -
          exp (X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u))| ≤
        L * (exp (max (X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u))
          (X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u))) * (M * (1 + Λ * log ((R₀ + y) / R₀)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hΔΛ (exp_pos _).le))
            hL.le
      _ = L * exp (max (X₁ y + (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u))
          (X₀ y + (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u))) * (1 + Λ * log ((R₀ + y) / R₀)) * M := by
          ring
      _ ≤ Cr / (R₀ + y) * M := mul_le_mul_of_nonneg_right hmax hM0
  -- (v) the temperature corrections
  intro y hy
  have hx : 0 < R₀ + y := by linarith
  set B := (2 * Δa + a₀ * ΔR) * δτ + Cr * M with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hτc0 : ContinuousOn (fun t => a₁ * (R₁ + t)) (Ici y) :=
    (by fun_prop : Continuous fun t => a₁ * (R₁ + t)).continuousOn
  have hFc : ContinuousOn (fun t => (a₁ * (R₁ + t) - a₀ * (R₀ + t)) * τ₀ t -
      (L * exp (X₁ t) * exp (l₁ - ∫ u in (0 : ℝ)..t, ρ₁ u) -
        L * exp (X₀ t) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u))) (Ici y) := by
    refine (ContinuousOn.sub (ContinuousOn.mul (by fun_prop) hT.cτ₀) ?_).mono
      (Ici_subset_Ici.mpr hy)
    exact ((continuousOn_const.mul hcX₁.rexp).mul (continuousOn_const.sub hcI₁).rexp).sub
      ((continuousOn_const.mul hcX₀.rexp).mul (continuousOn_const.sub hcI₀).rexp)
  have hb := bdd_sol_le' (k := fun t => a₁ * (R₁ + t)) (e := fun t => τ₁ t - τ₀ t) (y := y)
    (c := a₁) (B := N) (G := 2 * B / (a₁ * (R₀ + y) ^ 2)) hτc0 ha₁
    (fun t ht => le_mul_of_one_le_right ha₁.le (by linarith [hy.trans ht]))
    hFc
    (fun t ht => hasDerivAt_linear_sub (hT.hτ₁ t (hy.trans ht)) (hT.hτ₀ t (hy.trans ht)))
    (fun t ht => by
      have ht0 : (0 : ℝ) ≤ t := hy.trans ht
      have h1 := hN t ht0
      have h2 : 1 ≤ (R₀ + t) ^ 2 := by nlinarith
      nlinarith [abs_nonneg (τ₁ t - τ₀ t)])
    (fun t ht => by
      have ht0 : (0 : ℝ) ≤ t := hy.trans ht
      have hxt : 0 < R₀ + t := by linarith
      have hxt1 : 1 ≤ R₀ + t := by linarith
      have hR1t : R₁ + t ≤ 2 * (R₀ + t) := by have := (abs_le.mp hdR).2; linarith
      have hR1t' : (R₀ + t) / 2 ≤ R₁ + t := by have := (abs_le.mp hdR).1; linarith
      -- `|Δ(ax)τ₀| ≤ (2Δa + a₀ΔR)δτ/x₀`
      have hdk : |a₁ * (R₁ + t) - a₀ * (R₀ + t)| ≤ 2 * Δa * (R₀ + t) + a₀ * ΔR := by
        have e : a₁ * (R₁ + t) - a₀ * (R₀ + t) = (a₁ - a₀) * (R₁ + t) + a₀ * (R₁ - R₀) := by ring
        rw [e]
        have h1 := abs_add_le ((a₁ - a₀) * (R₁ + t)) (a₀ * (R₁ - R₀))
        rw [abs_mul, abs_mul, abs_of_pos ha₀, abs_of_pos (by linarith : (0 : ℝ) < R₁ + t)] at h1
        have h2 : |a₁ - a₀| * (R₁ + t) ≤ Δa * (2 * (R₀ + t)) :=
          mul_le_mul hda hR1t (by linarith) hΔa
        have h3 : a₀ * |R₁ - R₀| ≤ a₀ * ΔR := mul_le_mul_of_nonneg_left hdR ha₀.le
        linarith
      have hT1 : |(a₁ * (R₁ + t) - a₀ * (R₀ + t)) * τ₀ t| ≤ (2 * Δa + a₀ * ΔR) * δτ / (R₀ + t) := by
        rw [abs_mul]
        have h1 := hτb t ht0
        calc _ ≤ (2 * Δa * (R₀ + t) + a₀ * ΔR) * (δτ / (R₀ + t) ^ 2) :=
              mul_le_mul hdk h1 (abs_nonneg _) (by positivity)
          _ ≤ (2 * Δa + a₀ * ΔR) * δτ / (R₀ + t) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hxt]
              have h3 : a₀ * ΔR * δτ ≤ a₀ * ΔR * δτ * (R₀ + t) :=
                le_mul_of_one_le_right (by positivity) hxt1
              have e : (R₀ + t) ^ 2 = (R₀ + t) * (R₀ + t) := by ring
              rw [e]
              nlinarith [mul_nonneg (mul_nonneg ha₀.le hΔR) hδτ, mul_nonneg hΔa hδτ]
      have hT2 := hr t ht0
      have h4 := abs_sub ((a₁ * (R₁ + t) - a₀ * (R₀ + t)) * τ₀ t)
        (L * exp (X₁ t) * exp (l₁ - ∫ u in (0 : ℝ)..t, ρ₁ u) -
          L * exp (X₀ t) * exp (l₀ - ∫ u in (0 : ℝ)..t, ρ₀ u))
      have h5 : (2 * Δa + a₀ * ΔR) * δτ / (R₀ + t) + Cr / (R₀ + t) * M = B / (R₀ + t) := by
        rw [hB]; ring
      -- `B/x₀(t) ≤ (2B/(a₁x₀(y)²)) a₁x₁(t)`
      have h6 : B / (R₀ + t) ≤ 2 * B / (a₁ * (R₀ + y) ^ 2) * (a₁ * (R₁ + t)) := by
        have hxy : R₀ + y ≤ R₀ + t := by linarith
        have e : 2 * B / (a₁ * (R₀ + y) ^ 2) * (a₁ * (R₁ + t)) = 2 * B * (R₁ + t) / (R₀ + y) ^ 2 := by
          field_simp
        rw [e, div_le_div_iff₀ hxt (by positivity)]
        have h7 : (R₀ + y) ^ 2 ≤ (R₀ + t) * (R₀ + y) := by nlinarith
        have h8 : (R₀ + t) * (R₀ + y) ≤ (R₀ + t) * (2 * (R₁ + t)) := by
          apply mul_le_mul_of_nonneg_left _ hxt.le; linarith
        nlinarith [mul_nonneg hB0 (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)]
      linarith)
  have h1 : (R₀ + y) ^ 2 * |τ₁ y - τ₀ y| ≤ 2 * B / a₁ := by
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)
    have e : (R₀ + y) ^ 2 * (2 * B / (a₁ * (R₀ + y) ^ 2)) = 2 * B / a₁ := by field_simp
    linarith
  have e2 : 2 * B / a₁ = hotA0 ν a₁ a₀ k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW +
      2 * Cr / a₁ * (1 + CE / (ν * k₁ * Λ)) * N := by
    rw [hB, hM, hG']; unfold hotA0; field_simp; ring
  linarith

end HotTwo

namespace HotTwo

variable {ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ : ℝ} {W₁ W₀ ρ₁ ρ₀ τ₁ τ₀ : ℝ → ℝ}

/-- **The two-point estimate** (first differences of the hot solutions in the fixed coordinate
`y`): if the coupling constant `κ = (2C_r/a₁)(1 + C_E/(νk₁Λ))` is at most `1/2`, then
`x₀²|τ₁ - τ₀| ≤ 2A₀` and `x₀|ρ₁ - ρ₀| ≤ G₀ + 2C_EA₀/(νk₁)` on `[0, ∞)`. -/
theorem lip (hT : HotTwo ν L a₁ a₀ R₁ R₀ μ₁ μ₀ l₁ l₀ W₁ W₀ ρ₁ ρ₀ τ₁ τ₀)
    {k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hΛ : 0 < Λ) (hCE : 0 ≤ CE) (hCr : 0 ≤ Cr)
    (hδτ : 0 ≤ δτ) (hCρ : 0 ≤ Cρ)
    (hK : ∀ y ≥ (0 : ℝ), k₁ / (R₀ + y) ≤ ρ₁ y + ρ₀ y + a₁ * (R₁ + y) / ν ∧
      k₂ * (R₀ + y) ≤ ρ₁ y + ρ₀ y + a₁ * (R₁ + y) / ν)
    (hρb : ∀ y ≥ (0 : ℝ), |ρ₁ y| ≤ Cρ / (R₀ + y) ∧ |ρ₀ y| ≤ Cρ / (R₀ + y))
    (hτb : ∀ y ≥ (0 : ℝ), |τ₁ y| ≤ δτ / (R₀ + y) ^ 2 ∧ |τ₀ y| ≤ δτ / (R₀ + y) ^ 2)
    (hEb : ∀ y ≥ (0 : ℝ), exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) ≤ CE / (R₀ + y) ^ 2 ∧
      exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) ≤ CE / (R₀ + y) ^ 2)
    (hrb : ∀ y ≥ (0 : ℝ),
      L * exp (W₁ y + ∫ u in (0 : ℝ)..y, τ₁ u) * exp (l₁ - ∫ u in (0 : ℝ)..y, ρ₁ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ≤ Cr / (R₀ + y) ∧
      L * exp (W₀ y + ∫ u in (0 : ℝ)..y, τ₀ u) * exp (l₀ - ∫ u in (0 : ℝ)..y, ρ₀ u) *
        (1 + Λ * log ((R₀ + y) / R₀)) ≤ Cr / (R₀ + y))
    (hda : |a₁ - a₀| ≤ Δa) (hdR : |R₁ - R₀| ≤ ΔR) (hdR2 : ΔR ≤ 1 / 2) (hdμ : |μ₁ - μ₀| ≤ Δμ)
    (hdl : |l₁ - l₀| ≤ Δl) (hdW : ∀ y ≥ (0 : ℝ), |W₁ y - W₀ y| ≤ ΔW)
    (hκ : 2 * Cr / a₁ * (1 + CE / (ν * k₁ * Λ)) ≤ 1 / 2) :
    (∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y| ≤
      2 * hotA0 ν a₁ a₀ k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW) ∧
    ∀ y ≥ (0 : ℝ), (R₀ + y) * |ρ₁ y - ρ₀ y| ≤ hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW +
      CE * (2 * hotA0 ν a₁ a₀ k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW) / (ν * k₁) := by
  have hν := hT.hν
  have ha₁ := hT.ha₁
  have ha₀ := hT.ha₀
  have hR₀ := hT.hR₀
  set A0 := hotA0 ν a₁ a₀ k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW with hA0
  set κ := 2 * Cr / a₁ * (1 + CE / (ν * k₁ * Λ)) with hκdef
  have hΔa : 0 ≤ Δa := le_trans (abs_nonneg _) hda
  have hΔR : 0 ≤ ΔR := le_trans (abs_nonneg _) hdR
  have hΔμ : 0 ≤ Δμ := le_trans (abs_nonneg _) hdμ
  have hΔl : 0 ≤ Δl := le_trans (abs_nonneg _) hdl
  have hΔW : 0 ≤ ΔW := le_trans (abs_nonneg _) (hdW 0 le_rfl)
  have hA00 : 0 ≤ A0 := by rw [hA0]; unfold hotA0 hotG0; positivity
  have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
  set P : ℝ → Prop := fun N => ∀ y ≥ (0 : ℝ), (R₀ + y) ^ 2 * |τ₁ y - τ₀ y| ≤ N with hP
  have hmono : ∀ N N', N ≤ N' → P N → P N' := fun N N' h hN y hy => (hN y hy).trans h
  have h0 : P (2 * δτ) := by
    intro y hy
    have hx : 0 < R₀ + y := by linarith
    obtain ⟨h1, h2⟩ := hτb y hy
    have h3 := abs_sub (τ₁ y) (τ₀ y)
    have h4 : |τ₁ y - τ₀ y| ≤ 2 * δτ / (R₀ + y) ^ 2 := by
      have e : 2 * δτ / (R₀ + y) ^ 2 = δτ / (R₀ + y) ^ 2 + δτ / (R₀ + y) ^ 2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)
    have e : (R₀ + y) ^ 2 * (2 * δτ / (R₀ + y) ^ 2) = 2 * δτ := by field_simp
    linarith
  have hstep : ∀ N, P N → P (A0 + κ * N) := fun N hN =>
    (hT.step hk₁ hk₂ hΛ hCE hCr hδτ hCρ hK hρb (fun y hy => (hτb y hy).2) hEb hrb hda hdR hdR2
      hdμ hdl hdW hN).2
  have hall : ∀ ε > 0, P (A0 / (1 - κ) + ε) := fun ε hε =>
    absorb hmono h0 hstep hκ0 (by linarith) hε
  have hfin : P (2 * A0) := by
    intro y hy
    have h1 : A0 / (1 - κ) ≤ 2 * A0 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hall ε hε y hy
    linarith
  exact ⟨hfin, (hT.step hk₁ hk₂ hΛ hCE hCr hδτ hCρ hK hρb (fun y hy => (hτb y hy).2) hEb hrb hda hdR
    hdR2 hdμ hdl hdW hfin).1⟩

end HotTwo

end ThermoBlowup
