/-
# Proposition `check:criticalchart` for the constructed family: `H(β) → ∞`

For the constructed family (`a(β)`, `μ(β)` of the matching zero), with `p ≥ L = 1/ν`:

* `famF_facts`: the integrand `z^p μ(z)/(a(z) z)` of `H` is continuous at every large `z`
  (Corollary `cutv3:global-C1`, `fixedCut_C1`), and `a, μ > 0`;
* `famF_lower`: `z^p μ(z)/(a(z) z) ≥ e^{-7}/(4z√(log z))`, from `|a - 2 log β| ≤ log log β + 7`
  (`assemblev3:scales`) and `μ ≥ ½ a√(2a/(πν)) e^{-a/(2ν)}` (`assemblev3:mu`):
  `z^p e^{-a/(2ν)} ≥ e^{(2 log z - a)/(2ν)} ≥ e^{-(log log z + 7)} = e^{-7}/log z`;
* `famH_tendsto`: hence `H(β) = ∫_{β*}^β z^p μ/a dz/z ≥ (e^{-7}/2)(√(log β) - √(log β*)) → ∞`
  (the paper's `H(β) → ∞`; the bound holds for every `ν ∈ [1/2, 1]`, since `(1 - L)/2 > -1`);
* `famH_hasDerivAt`: `H' = z^p μ/(a z)` (fundamental theorem of calculus);
* `critical_chart_family`: Proposition `check:criticalchart` for the constructed family: every
  positive trajectory of the chart system in the large-profile region has bounded `β`.
-/
import ThermoBlowup.FixedCutVelocity
import ThermoBlowup.CriticalChart

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `a(β)` of the matching zero. -/
noncomputable def famA (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ := (mZero K K' β ν).2.2.2.1

/-- `μ(β) = μ_K(a, η_z)` of the matching zero. -/
noncomputable def famMu (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ :=
  mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1

/-- The integrand `z^p μ(z)/(a(z) z)` of `H`. -/
noncomputable def famF (K K' : ℝ → ℝ → ℝ) (ν p z : ℝ) : ℝ :=
  z ^ p * (famMu K K' ν z / famA K K' ν z) / z

/-- `H(β) = ∫_{β*}^β z^p μ(z)/a(z) dz/z`. -/
noncomputable def famH (K K' : ℝ → ℝ → ℝ) (ν p βs β : ℝ) : ℝ := ∫ z in βs..β, famF K K' ν p z

set_option maxHeartbeats 4000000 in
/-- **The integrand of `H`**: continuous at every large `z`, with `a, μ > 0` and the lower bound
`z^p μ/(a z) ≥ e^{-7}/(4z√(log z))` for `p ≥ 1/ν`. -/
theorem famF_facts (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, exp 20 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ z ≥ β₁,
      (∀ p : ℝ, ContinuousAt (famF K K' ν p) z) ∧ 0 < famA K K' ν z ∧ 0 < famMu K K' ν z ∧
      ∀ p : ℝ, 1 / ν ≤ p → exp (-7) / 4 / (z * √(log z)) ≤ famF K K' ν p z := by
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨βS, hS⟩ := assembled_scales hF
  obtain ⟨βM, hM⟩ := assembled_mu hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  refine ⟨max (max βC βS) (max (max βM βZ) (exp 20)), le_trans (le_max_right _ _)
    (le_max_right _ _), fun ν hν z hz => ?_⟩
  have hm1 := le_max_left (max βC βS) (max (max βM βZ) (exp 20))
  have hm2 := le_max_right (max βC βS) (max (max βM βZ) (exp 20))
  have hzC : βC ≤ z := le_trans (le_trans (le_max_left _ _) hm1) hz
  have hzS : βS ≤ z := le_trans (le_trans (le_max_right _ _) hm1) hz
  have hzM : βM ≤ z := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hz
  have hzZ : βZ ≤ z := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hz
  have hzE : exp 20 ≤ z := le_trans (le_trans (le_max_right _ _) hm2) hz
  have hz0 : 0 < z := lt_of_lt_of_le (exp_pos _) hzE
  have hℓ : 20 ≤ log z := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (exp_pos _) hzE
  obtain ⟨a', z', μ', P', da, -, -, -, -, hμd, -, hμ0, -⟩ := hC z hzC ν hν
  obtain ⟨hy, hG⟩ := hZ z hzZ ν hν
  obtain ⟨hsc, -⟩ := hS z hzS ν hν _ hy hG
  have hmu := hM z hzM ν hν _ hy
  set a := (mZero K K' z ν).2.2.2.1 with ha
  set ℓ := log z with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hLL : log ℓ ≤ ℓ - 1 := Real.log_le_sub_one_of_pos hℓ0
  have hLL0 : 0 ≤ log ℓ := Real.log_nonneg (by linarith)
  have hsc' := abs_le.mp hsc
  have ha_lo : ℓ / 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hfamA : famA K K' ν z = a := rfl
  refine ⟨fun p => ?_, hfamA ▸ ha0, hμ0, fun p hp => ?_⟩
  · -- continuity
    have c1 : ContinuousAt (fun x : ℝ => x ^ p) z :=
      Real.continuousAt_rpow_const z p (Or.inl hz0.ne')
    have c2 : ContinuousAt (famMu K K' ν) z := hμd.continuousAt
    have c3 : ContinuousAt (famA K K' ν) z := da.continuousAt
    exact (c1.mul (c2.div c3 (by rw [hfamA]; exact ha0.ne'))).div continuousAt_id hz0.ne'
  · -- the lower bound
    have hν0 : 0 < ν := by linarith [hν.1]
    have hν1 := hν.2
    set m₀ := a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))) with hm₀
    have hm0 : 0 < m₀ := by positivity
    have hμlo : m₀ / 2 ≤ famMu K K' ν z := by
      have h1 := (abs_le.mp hmu).1
      have h2 : 5 / a * m₀ ≤ m₀ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ ha0 (by norm_num)]
        nlinarith
      have e : famMu K K' ν z = mMu K ν a (mZero K K' z ν).2.2.1 := rfl
      rw [e]; linarith
    -- `√(2a/(πν)) ≥ √ℓ/2`
    have hsq : √ℓ / 2 ≤ √(2 * a / (π * ν)) := by
      have h1 : ℓ / 4 ≤ 2 * a / (π * ν) := by
        rw [le_div_iff₀ (by positivity)]
        have hπ := Real.pi_lt_four
        have : π * ν ≤ 4 := by nlinarith [Real.pi_pos]
        nlinarith
      have h2 : √(ℓ / 4) = √ℓ / 2 := by
        rw [Real.sqrt_div' ℓ (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h2]; exact Real.sqrt_le_sqrt h1
    -- `z^p e^{-a/(2ν)} ≥ e^{-7}/ℓ`
    have hzp : z ^ p = exp (ℓ * p) := Real.rpow_def_of_pos hz0 p
    have hexp : exp (-7) / ℓ ≤ z ^ p * exp (-(a / (2 * ν))) := by
      rw [hzp, ← Real.exp_add]
      have e1 : exp (-7) / ℓ = exp (-(log ℓ + 7)) := by
        rw [show -(log ℓ + 7) = -7 + -log ℓ by ring, Real.exp_add, Real.exp_neg (log ℓ),
          Real.exp_log hℓ0, div_eq_mul_inv]
      rw [e1, Real.exp_le_exp]
      have h1 : ℓ / ν ≤ ℓ * p := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hp hℓ0.le
      have h2 : -(log ℓ + 7) ≤ (2 * ℓ - a) / (2 * ν) := by
        rw [le_div_iff₀ (by positivity)]
        have : (log ℓ + 7) * 1 ≤ (log ℓ + 7) * (2 * ν) :=
          mul_le_mul_of_nonneg_left (by linarith [hν.1]) (by linarith)
        linarith
      have h3 : (2 * ℓ - a) / (2 * ν) = ℓ / ν - a / (2 * ν) := by field_simp
      linarith
    -- assemble
    have hfam : famF K K' ν p z = z ^ p * (famMu K K' ν z / a) / z := rfl
    rw [hfam]
    have hμa : √ℓ / 4 * exp (-(a / (2 * ν))) ≤ famMu K K' ν z / a := by
      rw [le_div_iff₀ ha0]
      have h1 : √ℓ / 4 * exp (-(a / (2 * ν))) * a ≤ m₀ / 2 := by
        rw [hm₀]
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ a * exp (-(a / (2 * ν))))
        nlinarith [exp_pos (-(a / (2 * ν)))]
      linarith
    have hzp0 : 0 ≤ z ^ p := Real.rpow_nonneg hz0.le p
    have h1 : z ^ p * (√ℓ / 4 * exp (-(a / (2 * ν)))) ≤ z ^ p * (famMu K K' ν z / a) :=
      mul_le_mul_of_nonneg_left hμa hzp0
    have h2 : √ℓ / 4 * (exp (-7) / ℓ) ≤ z ^ p * (√ℓ / 4 * exp (-(a / (2 * ν)))) := by
      have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ √ℓ / 4)
      linarith
    have hs0 : 0 < √ℓ := Real.sqrt_pos.mpr hℓ0
    have e2 : √ℓ / 4 * (exp (-7) / ℓ) = exp (-7) / 4 / √ℓ := by
      calc √ℓ / 4 * (exp (-7) / ℓ) = exp (-7) / 4 * (√ℓ / ℓ) := by ring
        _ = exp (-7) / 4 * (1 / √ℓ) := by rw [Real.sqrt_div_self']
        _ = exp (-7) / 4 / √ℓ := by ring
    have e3 : exp (-7) / 4 / (z * √ℓ) = exp (-7) / 4 / √ℓ / z := by
      field_simp
    rw [e3]
    exact div_le_div_of_nonneg_right (by linarith) hz0.le

set_option maxHeartbeats 4000000 in
/-- **`H(β) → ∞`** for the constructed family, for every `p ≥ 1/ν` and every large base point. -/
theorem famH_tendsto (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ p : ℝ, 1 / ν ≤ p → ∀ βs ≥ β₁,
      Tendsto (famH K K' ν p βs) atTop atTop := by
  obtain ⟨β₁, hβ₁, h⟩ := famF_facts hF
  have hβ₁0 : 0 < β₁ := lt_of_lt_of_le (exp_pos _) hβ₁
  refine ⟨β₁, hβ₁0, fun ν hν p hp βs hβs => ?_⟩
  set c := exp (-7) / 4 with hc
  have hc0 : 0 < c := by positivity
  set g : ℝ → ℝ := fun z => c / (z * √(log z)) with hg
  set G : ℝ → ℝ := fun z => 2 * c * √(log z) with hG
  -- on `[βs, ∞)`: `log z ≥ 20`
  have hlog : ∀ z ≥ βs, 20 ≤ log z := fun z hz => by
    rw [← Real.log_exp 20]
    exact Real.log_le_log (exp_pos _) (hβ₁.trans (hβs.trans hz))
  have hpos : ∀ z ≥ βs, 0 < z := fun z hz => lt_of_lt_of_le hβ₁0 (hβs.trans hz)
  have hGd : ∀ z ≥ βs, HasDerivAt G (g z) z := by
    intro z hz
    have hz0 := hpos z hz
    have hl0 : 0 < log z := by linarith [hlog z hz]
    have h1 := ((Real.hasDerivAt_log hz0.ne').sqrt hl0.ne').const_mul (2 * c)
    convert h1 using 1
    have hs0 : 0 < √(log z) := Real.sqrt_pos.mpr hl0
    simp only [hg]
    field_simp
  have hgc : ∀ z ≥ βs, ContinuousAt g z := fun z hz => by
    have hz0 := hpos z hz
    have hl0 : 0 < log z := by linarith [hlog z hz]
    have hs0 : 0 < √(log z) := Real.sqrt_pos.mpr hl0
    exact continuousAt_const.div (continuousAt_id.mul
      ((Real.continuousAt_log hz0.ne').sqrt)) (mul_pos hz0 hs0).ne'
  -- the lower bound for `β ≥ βs`
  have hbound : ∀ β ≥ βs, G β - G βs ≤ famH K K' ν p βs β := by
    intro β hβ
    have hsub : uIcc βs β ⊆ Ici βs := by
      rw [uIcc_of_le hβ]; exact Icc_subset_Ici_self
    have hfi : IntervalIntegrable (famF K K' ν p) volume βs β := by
      refine ContinuousOn.intervalIntegrable (fun x hx => ?_)
      exact ((h ν hν x (hβs.trans (hsub hx))).1 p).continuousWithinAt
    have hgi : IntervalIntegrable g volume βs β := by
      refine ContinuousOn.intervalIntegrable (fun x hx => ?_)
      exact (hgc x (hsub hx)).continuousWithinAt
    have hFTC : ∫ z in βs..β, g z = G β - G βs :=
      integral_eq_sub_of_hasDerivAt (fun x hx => hGd x (hsub hx)) hgi
    rw [← hFTC]
    exact integral_mono_on hβ hgi hfi (fun x hx =>
      (h ν hν x (hβs.trans hx.1)).2.2.2 p hp)
  -- `G → ∞`
  have hGt : Tendsto (fun β => G β - G βs) atTop atTop := by
    have h1 : Tendsto (fun β => √(log β)) atTop atTop :=
      tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    have h2 := (h1.const_mul_atTop (by positivity : 0 < 2 * c)).atTop_add
      (tendsto_const_nhds (x := -G βs))
    refine h2.congr (fun β => ?_)
    simp only [hG]; ring
  refine tendsto_atTop_mono' atTop ?_ hGt
  filter_upwards [eventually_ge_atTop βs] with β hβ
  exact hbound β hβ

/-- **The derivative of `H`** at a large point (fundamental theorem of calculus). -/
theorem famH_hasDerivAt (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ p : ℝ, ∀ βs ≥ β₁, ∀ b > β₁,
      HasDerivAt (famH K K' ν p βs) (famF K K' ν p b) b ∧ 0 < famA K K' ν b ∧
        0 < famMu K K' ν b := by
  obtain ⟨β₁, hβ₁, h⟩ := famF_facts hF
  have hβ₁0 : 0 < β₁ := lt_of_lt_of_le (exp_pos _) hβ₁
  refine ⟨β₁, hβ₁0, fun ν hν p βs hβs b hb => ⟨?_, (h ν hν b hb.le).2.1, (h ν hν b hb.le).2.2.1⟩⟩
  have hcont : ContinuousOn (famF K K' ν p) (Ici β₁) := fun x hx =>
    ((h ν hν x hx).1 p).continuousWithinAt
  have hfi : IntervalIntegrable (famF K K' ν p) volume βs b := by
    refine (hcont.mono ?_).intervalIntegrable
    intro x hx
    rcases le_total βs b with hsb | hsb
    · rw [uIcc_of_le hsb] at hx; exact hβs.trans hx.1
    · rw [uIcc_of_ge hsb] at hx; exact hb.le.trans hx.1
  have hmeas : StronglyMeasurableAtFilter (famF K K' ν p) (𝓝 b) :=
    (hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi b hb
  exact integral_hasDerivAt_right hfi hmeas ((h ν hν b hb.le).1 p)

/-- **Proposition `check:criticalchart` for the constructed family.** For `p = ρ/(ρ - 1) ≥ L = 1/ν`,
every positive trajectory of the chart system (`β_s = βe`, `K_s = -AμK`, with the coefficients
`μ(β)`, `a(β)` of the constructed profiles and the speed bound `e ≤ 4aA/(pB)` of the large-`β`
region) that stays in the large-profile region has bounded `β`. -/
theorem critical_chart_family (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ρ : ℕ, 2 ≤ ρ → 1 / ν ≤ pExp ρ →
      ∀ {s₀ : ℝ} {β Kt A e : ℝ → ℝ},
      (∀ s ≥ s₀, β₁ < β s) → (∀ s ≥ s₀, HasDerivAt β (β s * e s) s) →
      (∀ s ≥ s₀, HasDerivAt Kt (-(A s * famMu K K' ν (β s) * Kt s)) s) →
      (∀ s ≥ s₀, e s ≤ 4 * famA K K' ν (β s) * A s / (pExp ρ * chartB ρ (β s) (Kt s))) →
      (∀ s ≥ s₀, 0 < Kt s) → (∀ s ≥ s₀, 0 < A s) →
      ∃ M, ∀ s ≥ s₀, β s ≤ M := by
  obtain ⟨β₁, hβ₁0, hT⟩ := famH_tendsto hF
  obtain ⟨β₂, hβ₂0, hD⟩ := famH_hasDerivAt hF
  refine ⟨max β₁ β₂, fun ν hν ρ hρ hp s₀ β Kt A e hβ hβd hK he hKpos hA => ?_⟩
  have hβ1 : ∀ s ≥ s₀, β₁ < β s := fun s hs => lt_of_le_of_lt (le_max_left _ _) (hβ s hs)
  have hβ2 : ∀ s ≥ s₀, β₂ < β s := fun s hs => lt_of_le_of_lt (le_max_right _ _) (hβ s hs)
  set βs := max β₁ β₂ with hβsdef
  have hβs1 : β₁ ≤ βs := le_max_left _ _
  have hβs2 : β₂ ≤ βs := le_max_right _ _
  refine critical_chart_beta_bounded hρ (H := famH K K' ν (pExp ρ) βs)
    (μ := fun s => famMu K K' ν (β s)) (a := fun s => famA K K' ν (β s))
    (hT ν hν (pExp ρ) hp βs hβs1) hK ?_ he (fun s hs => lt_trans hβ₁0 (hβ1 s hs)) hKpos hA
    (fun s hs => (hD ν hν (pExp ρ) βs hβs2 (β s) (hβ2 s hs)).2.2.le)
    (fun s hs => (hD ν hν (pExp ρ) βs hβs2 (β s) (hβ2 s hs)).2.1)
  intro s hs
  obtain ⟨hHd, -, -⟩ := hD ν hν (pExp ρ) βs hβs2 (β s) (hβ2 s hs)
  have hb0 : 0 < β s := lt_trans hβ₂0 (hβ2 s hs)
  have e : famF K K' ν (pExp ρ) (β s) * (β s * e s) =
      β s ^ pExp ρ * (famMu K K' ν (β s) / famA K K' ν (β s)) * e s := by
    unfold famF; field_simp
  exact (hHd.comp s (hβd s hs)).congr_deriv e

end ThermoBlowup
