/-
# Proposition `momv4:theorem`: the reaction moments of the constructed family

With the maximum scale `P = (2e^{max w}/ν)^{1/2}`, `η = c₀ + P(ξ - 1)`,
`q_β(η) = e^{w(x(η))}/(νP²)`, `f_β(η) = f(x(η))`, `x(η) = 1 + (η - c₀)/P`:

* `momv4:mass`: `∫_{c₀-P}^∞ q_βf_β dη → 1` (`mom_mass`), with the quantitative bound
  `|∫ q_βf_β - 1| ≤ 10³¹Z⁴/β` (`mom_mass_bound`).

The change of variables gives `∫_{c₀-P}^∞ q_βf_β dη = (νP)⁻¹∫_0^∞ e^wf dξ`. The cold region
contributes at most `1600βP_bq` (the temperature integral `I(ℓ)`); on the middle region
`e^wf = νP_b²·½e^{d-f}f` and `reaction_error_le` compares `½e^{d-f}f` with `λ²ϑ''(λ(ζ - s))`
relatively, whose integral is exact (`ϑ'' = -(|ϑ'|)'`); the hot region contributes at most
`120P_bA + 8P_b²Ae^{-P_b/25}` (the hot fuel bounds and `∫_2^∞ξ^{-7/4} ≤ 4/3`).
-/
import ThermoBlowup.AssemblyFacts
import ThermoBlowup.ThresholdOperator

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Changes of variables on half-lines -/

/-- `∫_{Ioi a} g(u + d) du = ∫_{Ioi (a + d)} g`. -/
lemma integral_Ioi_comp_add_right' (g : ℝ → ℝ) (a d : ℝ) :
    ∫ u in Ioi a, g (u + d) = ∫ v in Ioi (a + d), g v := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have h : (Ioi a).indicator (fun u => g (u + d)) =
      fun u => (Ioi (a + d)).indicator g (u + d) := by
    funext u
    by_cases hu : a < u
    · have : a + d < u + d := by linarith
      simp [Set.indicator, hu, this]
    · have : ¬(a + d < u + d) := fun h => hu (by linarith)
      simp [Set.indicator, hu, this]
  rw [h]
  exact integral_add_right_eq_self (fun v => (Ioi (a + d)).indicator g v) d

/-- `∫_{Ioi (c + P(b - 1))} g = P∫_{Ioi b} g(c + P(ξ - 1))`. -/
lemma integral_Ioi_affine (g : ℝ → ℝ) {P : ℝ} (hP : 0 < P) (c b : ℝ) :
    ∫ η in Ioi (c + P * (b - 1)), g η = P * ∫ ξ in Ioi b, g (c + P * (ξ - 1)) := by
  have h1 : ∫ ξ in Ioi b, g (c + P * (ξ - 1)) =
      ∫ ξ in Ioi b, (fun u => g (u + (c - P))) (P * ξ) := by
    congr 1; funext ξ; congr 1; ring
  rw [h1, integral_comp_mul_left_Ioi (fun u => g (u + (c - P))) b hP]
  beta_reduce
  rw [integral_Ioi_comp_add_right', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]
  have e : P * b + (c - P) = c + P * (b - 1) := by ring
  rw [e]

/-! ### The reaction of the assembled profile -/

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

/-- The reaction `e^wf` of the assembled profile. -/
noncomputable def asmR (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (ξ : ℝ) : ℝ :=
  exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ

namespace AsmFacts

lemma continuousOn_R (F : AsmFacts K K' β ν y) : ContinuousOn (asmR K K' β ν y) (Ici 0) := by
  intro ξ hξ
  obtain ⟨hf, -, hw, -⟩ := F.ode ξ hξ
  exact ContinuousAt.continuousWithinAt
    (ContinuousAt.mul (Real.continuous_exp.continuousAt.comp hw.continuousAt) hf.continuousAt)

lemma R_nonneg (F : AsmFacts K K' β ν y) {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 ≤ asmR K K' β ν y ξ :=
  mul_nonneg (exp_pos _).le (F.fpos ξ hξ).le

lemma intervalIntegrable_R (F : AsmFacts K K' β ν y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (asmR K K' β ν y) volume a b :=
  (F.continuousOn_R.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))).intervalIntegrable_of_Icc
    hab

lemma Pb_pos (F : AsmFacts K K' β ν y) : 0 < Pstar y.2.2.2.1 := by linarith [F.hPb]

lemma Z_ge (F : AsmFacts K K' β ν y) : 6 * 10 ^ 6 ≤ cutZ β := by
  have := F.hlog; unfold cutZ; linarith

/-! #### The cold region -/

/-- **The cold reaction**: `0 ≤ ∫_0^ℓ e^wf ≤ 1600νβP_bq`. -/
lemma cold_mass (F : AsmFacts K K' β ν y) :
    0 ≤ ∫ ξ in (0 : ℝ)..aEll β y, asmR K K' β ν y ξ ∧
      ∫ ξ in (0 : ℝ)..aEll β y, asmR K K' β ν y ξ ≤
        ν * (1600 * β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2)) := by
  have hℓ0 : (0 : ℝ) ≤ aEll β y := by linarith [F.hℓ0]
  have hν0 : 0 < ν := by linarith [F.hν.1]
  constructor
  · apply intervalIntegral.integral_nonneg hℓ0
    intro ξ hξ; exact F.R_nonneg hξ.1
  · have e : ∫ ξ in (0 : ℝ)..aEll β y, asmR K K' β ν y ξ =
        ∫ ξ in (0 : ℝ)..aEll β y, (β * ν) *
          (exp ((cPiece K K' β ν y).2.2.1 ξ) * (cPiece K K' β ν y).1 ξ) := by
      apply intervalIntegral.integral_congr
      intro ξ hξ
      rw [uIcc_of_le hℓ0] at hξ
      obtain ⟨hf, hw, -⟩ := F.cold ξ hξ
      simp only [asmR, hf, hw]
      ring
    rw [e, intervalIntegral.integral_const_mul]
    have := F.coldI
    have h2 : β * ν * ∫ ξ in (0 : ℝ)..aEll β y,
        exp ((cPiece K K' β ν y).2.2.1 ξ) * (cPiece K K' β ν y).1 ξ =
        ν * (β * ∫ ξ in (0 : ℝ)..aEll β y,
          exp ((cPiece K K' β ν y).2.2.1 ξ) * (cPiece K K' β ν y).1 ξ) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left this hν0.le

/-! #### The middle region -/

/-- The ideal reaction `λ²ϑ''(λ(ζ - s))` in the physical variable, `ζ = c₀ + P_b(ξ - 1)`. -/
noncomputable def idealR (y : V5) (ξ : ℝ) : ℝ :=
  y.1 ^ 2 * th2 (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) - y.2.1))

lemma continuous_th2' : Continuous th2 := by
  unfold th2; have := continuous_innerTheta; fun_prop

/-- `∫_a^b λ²ϑ''(λ(ζ - s))dξ = (λ/P_b)(|ϑ'|(λ(ζ(a) - s)) - |ϑ'|(λ(ζ(b) - s)))`. -/
lemma integral_idealR (y : V5) (hP : 0 < Pstar y.2.2.2.1) (a b : ℝ) :
    ∫ ξ in a..b, idealR y ξ =
      y.1 / Pstar y.2.2.2.1 *
        (thw (y.1 * (innerC0 + Pstar y.2.2.2.1 * (a - 1) - y.2.1)) -
          thw (y.1 * (innerC0 + Pstar y.2.2.2.1 * (b - 1) - y.2.1))) := by
  have hd : ∀ ξ, HasDerivAt
      (fun ξ => -(y.1 / Pstar y.2.2.2.1) *
        thw (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) - y.2.1))) (idealR y ξ) ξ := by
    intro ξ
    have hin : HasDerivAt (fun ξ => y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) - y.2.1))
        (y.1 * Pstar y.2.2.2.1) ξ := by
      have := ((((hasDerivAt_id ξ).sub_const 1).const_mul (Pstar y.2.2.2.1)).const_add
        innerC0).sub_const y.2.1 |>.const_mul y.1
      simpa using this
    have h := ((hasDerivAt_thw _).comp ξ hin).const_mul (-(y.1 / Pstar y.2.2.2.1))
    refine h.congr_deriv ?_
    unfold idealR
    have hP0 := hP.ne'
    field_simp
  have hc : Continuous (idealR y) := by
    unfold idealR; have := continuous_th2'; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd ξ) (hc.intervalIntegrable _ _)]
  ring

/-- The relative error of the middle reaction, `e_r = 3(D₁ + 6δ)`. -/
noncomputable def midErr (β : ℝ) (y : V5) : ℝ :=
  3 * (2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) +
    6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) *
      cutZ β)))

lemma midErr_le (F : AsmFacts K K' β ν y) :
    midErr β y ≤ 2 * 10 ^ 14 * asmEps K K' β ν * cutZ β := by
  unfold midErr
  have hz := F.hzEps
  have hZ1 : 1 ≤ cutZ β := by linarith [F.Z_ge]
  have hz0 : 0 ≤ zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) := by
    unfold zEps; have := F.Pb_pos; have : (0 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
    positivity
  have hε := F.hε0
  have h1 : zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤
      zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β := le_mul_of_one_le_right hz0 hZ1
  have h2 : zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β ≤
      32 * asmEps K K' β ν * cutZ β := mul_le_mul_of_nonneg_right hz (by linarith)
  nlinarith

lemma midErr_small (F : AsmFacts K K' β ν y) : midErr β y ≤ 1 / 10 ^ 10 := by
  have h := F.midErr_le
  have hs := F.hsmall
  have hZ1 : 1 ≤ cutZ β := by linarith [F.Z_ge]
  have hε := F.hε0
  have h4 : cutZ β ≤ cutZ β ^ 5 := by
    calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
      _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
  have h5 : asmEps K K' β ν * cutZ β ≤ asmEps K K' β ν * cutZ β ^ 5 :=
    mul_le_mul_of_nonneg_left h4 hε.le
  nlinarith

/-- **The middle reaction compared with the ideal one, pointwise**:
`|e^wf - νP_b²λ²ϑ''(λ(ζ - s))| ≤ e_r·νP_b²λ²ϑ''(λ(ζ - s))` on `(ℓ, R]`. -/
lemma mid_pointwise (F : AsmFacts K K' β ν y) {ξ : ℝ} (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) :
    |asmR K K' β ν y ξ - ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ| ≤
      midErr β y * (ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ) := by
  obtain ⟨Δ, hf, hΔ, hd⟩ := F.mid ξ h1 h2
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hP := F.Pb_pos
  have hlam0 : 0 < y.1 := by linarith [F.hlam1.1]
  set d := asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + asmF K K' β ν y ξ with hddef
  have hd' : |d - 2 * log y.1| ≤ 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) := by
    have e : d - 2 * log y.1 = asmW K K' β ν y ξ - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        asmF K K' β ν y ξ) - 2 * log y.1 := by rw [hddef]; ring
    rw [e]; exact hd
  have hlΔ : |y.1 * Δ| ≤ 11 / 10 * (70 * (3 * 10 ^ 9 + 5) *
      zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β) := by
    rw [abs_mul, abs_of_pos hlam0]
    exact mul_le_mul F.hlam1.2 hΔ (abs_nonneg _) (by norm_num)
  have hsm := F.midErr_small
  have hsmall : 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) +
      6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) *
        cutZ β)) ≤ 1 := by
    unfold midErr at hsm; linarith
  have hδ1 : 11 / 10 * (70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) *
      cutZ β) ≤ 1 := by
    have : 0 ≤ 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) := by
      unfold zEps; have : (0 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
      positivity
    linarith
  have key := reaction_error_le (η := innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) (s := y.2.1) hlam0 hd'
    hlΔ hsmall hδ1
  -- `e^wf = νP_b²·½e^{d-f}f`
  have hR : asmR K K' β ν y ξ = ν * Pstar y.2.2.2.1 ^ 2 *
      (exp (d - innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1))) *
        innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1)) / 2) := by
    unfold asmR
    rw [← hf]
    have e : asmW K K' β ν y ξ = log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + (d - asmF K K' β ν y ξ) := by
      rw [hddef]; ring
    rw [e, exp_add, exp_log (by positivity)]
    ring
  rw [hR]
  have e2 : ν * Pstar y.2.2.2.1 ^ 2 *
      (exp (d - innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1))) *
        innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1)) / 2) -
      ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ =
      ν * Pstar y.2.2.2.1 ^ 2 *
        (exp (d - innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1))) *
          innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1)) / 2 -
        y.1 ^ 2 * th2 (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) - y.2.1))) := by
    unfold idealR; ring
  have hk : 0 < ν * Pstar y.2.2.2.1 ^ 2 := by positivity
  rw [e2, abs_mul, abs_of_pos hk]
  calc ν * Pstar y.2.2.2.1 ^ 2 *
        |exp (d - innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1))) *
            innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1)) / 2 -
          y.1 ^ 2 * th2 (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) - y.2.1))|
      ≤ ν * Pstar y.2.2.2.1 ^ 2 * (midErr β y *
          (y.1 ^ 2 * th2 (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) - y.2.1)))) := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        unfold midErr
        exact key
    _ = midErr β y * (ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ) := by unfold idealR; ring


/-- **The middle reaction**: with `T₀ = |ϑ'|(λ(-Z - s)) - |ϑ'|(λ(Z - s))`,
`|∫_ℓ^R e^wf - νP_bλT₀| ≤ e_rνP_bλT₀`. -/
lemma mid_mass (F : AsmFacts K K' β ν y) :
    |(∫ ξ in aEll β y..aR β y, asmR K K' β ν y ξ) - ν * Pstar y.2.2.2.1 * y.1 *
        (thw (y.1 * (-cutZ β - y.2.1)) - thw (y.1 * (cutZ β - y.2.1)))| ≤
      midErr β y * (ν * Pstar y.2.2.2.1 * y.1 *
        (thw (y.1 * (-cutZ β - y.2.1)) - thw (y.1 * (cutZ β - y.2.1)))) := by
  have hP := F.Pb_pos
  have hℓR : aEll β y ≤ aR β y := by linarith [F.hℓ1, F.hR1]
  have hℓ0 : 0 ≤ aEll β y := by linarith [F.hℓ0]
  have hI := integral_idealR y hP (aEll β y) (aR β y)
  rw [F.hηℓ, F.hηR] at hI
  have hc : Continuous (idealR y) := by
    unfold idealR; have := continuous_th2'; fun_prop
  have hint1 := F.intervalIntegrable_R hℓ0 hℓR
  have hint2 : IntervalIntegrable (fun ξ => ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ) volume
      (aEll β y) (aR β y) := (hc.const_smul (ν * Pstar y.2.2.2.1 ^ 2)).intervalIntegrable _ _
  have e1 : ∫ ξ in aEll β y..aR β y, ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ =
      ν * Pstar y.2.2.2.1 * y.1 *
        (thw (y.1 * (-cutZ β - y.2.1)) - thw (y.1 * (cutZ β - y.2.1))) := by
    rw [intervalIntegral.integral_const_mul, hI]
    field_simp
  have e2 : ∫ ξ in aEll β y..aR β y, midErr β y * (ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ) =
      midErr β y * (ν * Pstar y.2.2.2.1 * y.1 *
        (thw (y.1 * (-cutZ β - y.2.1)) - thw (y.1 * (cutZ β - y.2.1)))) := by
    rw [intervalIntegral.integral_const_mul, e1]
  rw [← e2, ← e1, ← intervalIntegral.integral_sub hint1 hint2]
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun ξ =>
      asmR K K' β ν y ξ - ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ)
    (g := fun ξ => midErr β y * (ν * Pstar y.2.2.2.1 ^ 2 * idealR y ξ)) hℓR
    (Filter.Eventually.of_forall fun ξ hξ => by
      rw [Real.norm_eq_abs]; exact F.mid_pointwise hξ.1 hξ.2)
    ((hc.const_smul (ν * Pstar y.2.2.2.1 ^ 2)).const_smul (midErr β y) |>.intervalIntegrable _ _)
  rw [Real.norm_eq_abs] at hb
  exact hb

/-- `T₀ = |ϑ'|(λ(-Z - s)) - |ϑ'|(λ(Z - s))` lies in `[1 - 54Ze^{-2Z/5}, 1]`. -/
lemma T0_bounds (F : AsmFacts K K' β ν y) :
    1 - 54 * cutZ β * exp (-(2 * cutZ β / 5)) ≤
        thw (y.1 * (-cutZ β - y.2.1)) - thw (y.1 * (cutZ β - y.2.1)) ∧
      thw (y.1 * (-cutZ β - y.2.1)) - thw (y.1 * (cutZ β - y.2.1)) ≤ 1 := by
  have hZ : 100 ≤ cutZ β := by linarith [F.Z_ge]
  have hl : |y.1 - 1| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [F.hlam1.1], by linarith [F.hlam1.2]⟩
  have hs : |y.2.1| ≤ 1 := abs_le.mpr ⟨by linarith [F.hs1.1], by linarith [F.hs1.2]⟩
  obtain ⟨h1, -, -, -, h5, -⟩ := ideal_ends hZ hl hs
  have t1 := thw_le_one (y.1 * (-cutZ β - y.2.1))
  have t2 := thw_pos (y.1 * (cutZ β - y.2.1))
  constructor <;> nlinarith [exp_pos (-(2 * cutZ β / 5))]

/-! #### The hot region -/

/-- **The near hot reaction**: `0 ≤ ∫_R^2 e^wf ≤ 120P_bA`. -/
lemma hot_mass (F : AsmFacts K K' β ν y) :
    0 ≤ ∫ ξ in aR β y..2, asmR K K' β ν y ξ ∧
      ∫ ξ in aR β y..2, asmR K K' β ν y ξ ≤ 120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 := by
  have hP := F.Pb_pos
  have hR2 := F.hR2.le
  have hR0 : 0 ≤ aR β y := by linarith [F.hR1]
  have hA0 := F.hA.1
  constructor
  · apply intervalIntegral.integral_nonneg hR2
    intro ξ hξ; exact F.R_nonneg (by linarith [hξ.1])
  · set g : ℝ → ℝ := fun ξ =>
      6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 *
        exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20)) with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    have hpt : ∀ ξ ∈ Ioc (aR β y) 2, ‖asmR K K' β ν y ξ‖ ≤ g ξ := by
      intro ξ hξ
      have hξ1 : 1 ≤ ξ := by linarith [F.hR1, hξ.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (F.R_nonneg (by linarith))]
      have hE := (F.hotE ξ hξ.1.le).2
      have hf := F.hotf12 ξ hξ
      have hf0 := (F.fpos ξ (by linarith)).le
      have hE2 : 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2 ≤ 6 * Pstar y.2.2.2.1 ^ 2 := by
        apply div_le_self (by positivity)
        nlinarith
      unfold asmR
      calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ
          ≤ (6 * Pstar y.2.2.2.1 ^ 2) *
            (hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))) :=
            mul_le_mul (hE.trans hE2) hf hf0 (by positivity)
        _ = g ξ := by rw [hg]; ring
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hR2
      (Filter.Eventually.of_forall hpt) (hgc.intervalIntegrable _ _)
    have hgi : ∫ ξ in aR β y..2, g ξ ≤ 120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 := by
      have hd : ∀ ξ, HasDerivAt (fun ξ => -(120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1) *
          exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))) (g ξ) ξ := by
        intro ξ
        have h1 : HasDerivAt (fun ξ => -(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))
            (-(Pstar y.2.2.2.1 / 20)) ξ := by
          have h := ((hasDerivAt_id ξ).const_mul (-(Pstar y.2.2.2.1 / 20))).add_const
            (Pstar y.2.2.2.1 * aR β y / 20)
          convert h using 1
          · funext x; simp only [id]; ring
          · ring
        have h2 := (h1.exp).const_mul (-(120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1))
        refine h2.congr_deriv ?_
        rw [hg]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd ξ)
        (hgc.intervalIntegrable _ _)]
      have h3 : exp (-(Pstar y.2.2.2.1 * (aR β y - aR β y) / 20)) = 1 := by simp
      rw [h3]
      have h4 : 0 ≤ 120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 *
          exp (-(Pstar y.2.2.2.1 * (2 - aR β y) / 20)) := by positivity
      linarith
    have := le_abs_self (∫ ξ in aR β y..2, asmR K K' β ν y ξ)
    rw [Real.norm_eq_abs] at hb
    linarith

/-- The far hot reaction: `e^wf ≤ 6P_b²Ae^{-P_b/25}ξ^{-7/4}` for `ξ ≥ 2`. -/
lemma far_bound (F : AsmFacts K K' β ν y) {ξ : ℝ} (hξ : 2 ≤ ξ) :
    asmR K K' β ν y ξ ≤ 6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 *
      exp (-(Pstar y.2.2.2.1 / 25)) * ξ ^ (-(7 / 4) : ℝ) := by
  have hξ0 : 0 < ξ := by linarith
  have hR : aR β y ≤ ξ := by linarith [F.hR2]
  have hE := (F.hotE ξ hR).2
  have hf := F.hotf2 ξ hξ
  have hf0 := (F.fpos ξ hξ0.le).le
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  obtain ⟨hμ0, hμ4⟩ := F.hμ
  have hp0 : 0 ≤ mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1 := div_nonneg hμ0.le ha0.le
  have hp4 : mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1 ≤ 1 / 4 := by
    rw [div_le_iff₀ ha0]; linarith
  have hpow : (ξ / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ ξ ^ (1 / 4 : ℝ) := by
    calc (ξ / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ (ξ / 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hp4
      _ ≤ ξ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hrp : ξ ^ (-(7 / 4) : ℝ) = ξ ^ (1 / 4 : ℝ) / ξ ^ 2 := by
    rw [show (-(7 / 4) : ℝ) = 1 / 4 - 2 by norm_num, Real.rpow_sub hξ0, Real.rpow_two]
  rw [hrp]
  have hA0 := F.hA.1
  have hpow0 : 0 ≤ (ξ / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) :=
    Real.rpow_nonneg (by linarith) _
  unfold asmR
  calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ
      ≤ (6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2) * (hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) *
          (ξ / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1)) :=
        mul_le_mul hE hf hf0 (by positivity)
    _ ≤ (6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2) * (hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) *
          ξ ^ (1 / 4 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) *
          (ξ ^ (1 / 4 : ℝ) / ξ ^ 2) := by ring

lemma far_integrable (F : AsmFacts K K' β ν y) : IntegrableOn (asmR K K' β ν y) (Ioi 2) := by
  have hg : IntegrableOn (fun ξ : ℝ => 6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 *
      exp (-(Pstar y.2.2.2.1 / 25)) * ξ ^ (-(7 / 4) : ℝ)) (Ioi 2) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
  refine hg.mono' ?_ ?_
  · exact (F.continuousOn_R.mono (Ioi_subset_Ici (by norm_num))).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun ξ hξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (F.R_nonneg (by linarith [mem_Ioi.1 hξ]))]
    exact F.far_bound (le_of_lt hξ)

/-- **The far hot reaction**: `0 ≤ ∫_2^∞ e^wf ≤ 8P_b²Ae^{-P_b/25}`. -/
lemma far_mass (F : AsmFacts K K' β ν y) :
    0 ≤ ∫ ξ in Ioi 2, asmR K K' β ν y ξ ∧
      ∫ ξ in Ioi 2, asmR K K' β ν y ξ ≤
        8 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun ξ hξ =>
      F.R_nonneg (by linarith [mem_Ioi.1 hξ])
  · have hg : IntegrableOn (fun ξ : ℝ => 6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 *
        exp (-(Pstar y.2.2.2.1 / 25)) * ξ ^ (-(7 / 4) : ℝ)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
    have h1 := setIntegral_mono_on F.far_integrable hg measurableSet_Ioi
      (fun ξ hξ => F.far_bound (le_of_lt hξ))
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (-(7 / 4) + 1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(7 / 4) + 1 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hK : 0 ≤ 6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) := by
      have := F.hA.1; positivity
    have e : -(2 : ℝ) ^ (-(7 / 4) + 1 : ℝ) / (-(7 / 4) + 1) = 4 / 3 * (2 : ℝ) ^ (-(7 / 4) + 1 : ℝ) := by
      norm_num; ring
    rw [e] at h1
    have h4 : 6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) *
        (4 / 3 * (2 : ℝ) ^ (-(7 / 4) + 1 : ℝ)) ≤
        6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) * (4 / 3) := by
      apply mul_le_mul_of_nonneg_left _ hK; linarith
    linarith

/-! #### The mass -/

/-- **The splitting** `∫_0^∞ = ∫_0^ℓ + ∫_ℓ^R + ∫_R^2 + ∫_2^∞`. -/
lemma integral_R_split (F : AsmFacts K K' β ν y) :
    ∫ ξ in Ioi 0, asmR K K' β ν y ξ =
      (∫ ξ in (0 : ℝ)..aEll β y, asmR K K' β ν y ξ) +
        (∫ ξ in aEll β y..aR β y, asmR K K' β ν y ξ) +
        (∫ ξ in aR β y..2, asmR K K' β ν y ξ) + ∫ ξ in Ioi 2, asmR K K' β ν y ξ := by
  have hℓ0 : 0 ≤ aEll β y := by linarith [F.hℓ0]
  have hℓR : aEll β y ≤ aR β y := by linarith [F.hℓ1, F.hR1]
  have hR2 := F.hR2.le
  have hR0 : 0 ≤ aR β y := by linarith
  have h1 := intervalIntegral.integral_interval_add_Ioi' (μ := volume)
    (F.intervalIntegrable_R le_rfl (by norm_num : (0 : ℝ) ≤ 2)) F.far_integrable
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (F.intervalIntegrable_R le_rfl hℓ0) (F.intervalIntegrable_R hℓ0 (by linarith : aEll β y ≤ 2))
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (F.intervalIntegrable_R hℓ0 hℓR) (F.intervalIntegrable_R hR0 hR2)
  linarith

end AsmFacts

/-- `q_β(η) = e^{w(x(η))}/(νP²)`, `x(η) = 1 + (η - c₀)/P`. -/
noncomputable def momQ (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (P η : ℝ) : ℝ :=
  exp (asmW K K' β ν y (1 + (η - innerC0) / P)) / (ν * P ^ 2)

/-- `f_β(η) = f(x(η))`. -/
noncomputable def momF (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (P η : ℝ) : ℝ :=
  asmF K K' β ν y (1 + (η - innerC0) / P)

/-- **The change of variables**: `∫_{c₀-P}^∞ q_βf_β dη = (νP)⁻¹∫_0^∞ e^wf dξ`. -/
lemma mom_mass_eq {P : ℝ} (hP : 0 < P) :
    ∫ η in Ioi (innerC0 - P), momQ K K' β ν y P η * momF K K' β ν y P η =
      1 / (ν * P) * ∫ ξ in Ioi 0, asmR K K' β ν y ξ := by
  have e0 : innerC0 - P = innerC0 + P * (0 - 1) := by ring
  rw [e0, integral_Ioi_affine (fun η => momQ K K' β ν y P η * momF K K' β ν y P η) hP]
  have hx : ∀ ξ, momQ K K' β ν y P (innerC0 + P * (ξ - 1)) * momF K K' β ν y P (innerC0 + P * (ξ - 1))
      = 1 / (ν * P ^ 2) * asmR K K' β ν y ξ := by
    intro ξ
    have e : 1 + (innerC0 + P * (ξ - 1) - innerC0) / P = ξ := by field_simp; ring
    unfold momQ momF asmR
    rw [e]; ring
  simp only [hx]
  rw [MeasureTheory.integral_const_mul]
  field_simp

namespace AsmFacts

/-- `P_be^{-P_b/25} ≤ 1` for `P_b ≥ 10⁸`. -/
lemma Pb_exp_le (F : AsmFacts K K' β ν y) :
    Pstar y.2.2.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) ≤ 1 := by
  have hP := F.hPb
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Pstar y.2.2.2.1 / 25)
  have h2 : Pstar y.2.2.2.1 ≤ exp (Pstar y.2.2.2.1 / 25) := by nlinarith
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact h2

set_option maxHeartbeats 4000000 in
/-- **The mass, quantitatively**: if `|P/P_b - 1| ≤ 10²⁸ε`, then
`|∫_{c₀-P}^∞ q_βf_β dη - 1| ≤ 10³⁰Z³/β`. -/
theorem mom_mass_bound (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) :
    |(∫ η in Ioi (innerC0 - P), momQ K K' β ν y P η * momF K K' β ν y P η) - 1| ≤
      10 ^ 30 * cutZ β ^ 3 / β := by
  rw [mom_mass_eq hP, F.integral_R_split]
  obtain ⟨hc0, hc1⟩ := F.cold_mass
  have hm := F.mid_mass
  obtain ⟨hT1, hT2⟩ := F.T0_bounds
  obtain ⟨hh0, hh1⟩ := F.hot_mass
  obtain ⟨hf0, hf1⟩ := F.far_mass
  set Ic := ∫ ξ in (0 : ℝ)..aEll β y, asmR K K' β ν y ξ with hIc
  set Im := ∫ ξ in aEll β y..aR β y, asmR K K' β ν y ξ with hIm
  set Ih := ∫ ξ in aR β y..2, asmR K K' β ν y ξ with hIh
  set If := ∫ ξ in Ioi 2, asmR K K' β ν y ξ with hIf
  set T := thw (y.1 * (-cutZ β - y.2.1)) - thw (y.1 * (cutZ β - y.2.1)) with hT
  set Pb := Pstar y.2.2.2.1 with hPbdef
  set ε := asmEps K K' β ν with hεdef
  set Z := cutZ β with hZdef
  set q := coldQ ν y.2.2.2.1 (Z * y.2.2.2.2) with hqdef
  set A := hotA β y.1 y.2.1 with hAdef
  set er := midErr β y with herdef
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 : ν ≤ 1 := F.hν.2
  have hPb0 : 0 < Pb := F.Pb_pos
  have hb : 0 < β := F.hβ
  have hZ1 : 1 ≤ Z := by linarith [F.Z_ge]
  have hε0 : 0 < ε := F.hε0
  have hl1 := F.hlam1
  have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * ε) := F.hlam
  have hA0 : 0 < A := F.hA.1
  have hA1 : A ≤ 6 / β ^ 3 := F.hA.2
  have her0 : 0 ≤ er := by
    rw [herdef]; unfold midErr
    have : 0 ≤ zEps y.2.2.2.1 Pb Z := by
      unfold zEps; have : (0 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
      positivity
    positivity
  have her1 : er ≤ 2 * 10 ^ 14 * ε * Z := F.midErr_le
  have hq0 : 0 ≤ q := by rw [hqdef]; unfold coldQ; positivity
  have hq1 : q ≤ 10 ^ 4 / β ^ 6 := F.hq
  have hPe := F.Pb_exp_le
  have hT0 : 0 ≤ T := by
    have h := F.hexp25
    have : 54 * Z * exp (-(2 * Z / 5)) ≤ 1 / 2 := by
      have hb7 : (10 : ℝ) ^ 7 ≤ β := by
        have h7 : (1 : ℝ) ≤ Z ^ 7 := one_le_pow₀ hZ1
        linarith [F.hbig]
      have h1 : 54 * Z * exp (-(2 * Z / 5)) ≤ 54 * Z * (1 / β ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : 54 * Z * (1 / β ^ 2) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 2 * 10 ^ 28 * Z ^ 7 ≤ β := F.hbig
        have h4 : Z ≤ Z ^ 7 := by
          calc Z = Z ^ 1 := (pow_one _).symm
            _ ≤ Z ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
        have hb1 : 1 ≤ β := by linarith
        have h5 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left hb1 hb.le
        have h6 : β ^ 2 = β * β := by ring
        linarith
      linarith
    linarith
  -- the scale ratio
  have ht : 10 ^ 28 * ε ≤ 1 / 100 := by
    have h := F.hsmall
    have h5 : (10 : ℝ) ^ 5 ≤ Z ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [F.Z_ge]) 5
    have : 10 ^ 25 * ε * 10 ^ 5 ≤ 10 ^ 25 * ε * Z ^ 5 := mul_le_mul_of_nonneg_left h5 (by positivity)
    linarith
  have hρ' := abs_le.mp hρ
  have hPP : 99 / 100 * Pb ≤ P := by
    have : 99 / 100 ≤ P / Pb := by linarith
    rwa [le_div_iff₀ hPb0] at this
  have hr : |Pb / P - 1| ≤ 2 * (10 ^ 28 * ε) := by
    have e : Pb / P - 1 = -(P / Pb - 1) * (Pb / P) := by field_simp; ring
    have hq2 : Pb / P ≤ 2 := by rw [div_le_iff₀ hP]; linarith
    rw [e, abs_mul, abs_neg, abs_of_pos (div_pos hPb0 hP)]
    calc |P / Pb - 1| * (Pb / P) ≤ 10 ^ 28 * ε * 2 :=
          mul_le_mul hρ hq2 (div_pos hPb0 hP).le (by positivity)
      _ = 2 * (10 ^ 28 * ε) := by ring
  -- `|S - νP_bλT| ≤ νP_bW`
  set W := 1600 * β * q + 256 * A + 11 / 10 * er with hW
  have hS : |Ic + Im + Ih + If - ν * Pb * y.1 * T| ≤ ν * Pb * W := by
    have hIhb : Ih ≤ ν * Pb * (240 * A) := by
      have : 120 * Pb * A ≤ ν * Pb * (240 * A) := by
        have h := mul_le_mul_of_nonneg_right (by linarith [F.hν.1] : (120 : ℝ) ≤ ν * 240)
          (by positivity : (0 : ℝ) ≤ Pb * A)
        linarith
      linarith
    have hIfb : If ≤ ν * Pb * (16 * A) := by
      have h1 : 8 * Pb ^ 2 * A * exp (-(Pb / 25)) = Pb * A * (8 * (Pb * exp (-(Pb / 25)))) := by
        ring
      have h2 : Pb * A * (8 * (Pb * exp (-(Pb / 25)))) ≤ Pb * A * 8 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : Pb * A * 8 ≤ ν * Pb * (16 * A) := by
        have h := mul_le_mul_of_nonneg_right (by linarith [F.hν.1] : (8 : ℝ) ≤ ν * 16)
          (by positivity : (0 : ℝ) ≤ Pb * A)
        linarith
      linarith
    have hmb : |Im - ν * Pb * y.1 * T| ≤ ν * Pb * (11 / 10 * er) := by
      have h1 : er * (ν * Pb * y.1 * T) ≤ ν * Pb * (11 / 10 * er) := by
        have hlT : y.1 * T ≤ 11 / 10 := by
          have := mul_le_mul hl1.2 hT2 hT0 (by norm_num)
          linarith
        have h' : er * (y.1 * T) ≤ er * (11 / 10) := mul_le_mul_of_nonneg_left hlT her0
        have h'' := mul_le_mul_of_nonneg_left h' (mul_pos hν0 hPb0).le
        linarith
      exact hm.trans h1
    have e : Ic + Im + Ih + If - ν * Pb * y.1 * T = (Im - ν * Pb * y.1 * T) + (Ic + Ih + If) := by
      ring
    rw [e]
    calc |(Im - ν * Pb * y.1 * T) + (Ic + Ih + If)| ≤ |Im - ν * Pb * y.1 * T| + |Ic + Ih + If| :=
          abs_add_le _ _
      _ ≤ ν * Pb * (11 / 10 * er) + (ν * (1600 * β * Pb * q) + ν * Pb * (240 * A) +
            ν * Pb * (16 * A)) := by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Ic + Ih + If)]
          linarith
      _ = ν * Pb * W := by rw [hW]; ring
  -- `|S/(νP_b) - 1| ≤ V`
  have hlT : |y.1 * T - 1| ≤ 40 * (10 ^ 25 * ε) + 54 * Z * exp (-(2 * Z / 5)) := by
    have e : y.1 * T - 1 = (y.1 - 1) * T + (T - 1) := by ring
    rw [e]
    calc |(y.1 - 1) * T + (T - 1)| ≤ |(y.1 - 1) * T| + |T - 1| := abs_add_le _ _
      _ ≤ 40 * (10 ^ 25 * ε) * 1 + 54 * Z * exp (-(2 * Z / 5)) := by
          rw [abs_mul, abs_of_nonneg hT0, abs_of_nonpos (by linarith : T - 1 ≤ 0)]
          have := mul_le_mul hlam hT2 hT0 (by positivity)
          linarith
      _ = _ := by ring
  set V := W + (40 * (10 ^ 25 * ε) + 54 * Z * exp (-(2 * Z / 5))) with hV
  have hS1 : |(Ic + Im + Ih + If) / (ν * Pb) - 1| ≤ V := by
    have hk : 0 < ν * Pb := mul_pos hν0 hPb0
    have e : (Ic + Im + Ih + If) / (ν * Pb) - 1 =
        (Ic + Im + Ih + If - ν * Pb * y.1 * T) / (ν * Pb) + (y.1 * T - 1) := by
      field_simp; ring
    rw [e]
    calc |(Ic + Im + Ih + If - ν * Pb * y.1 * T) / (ν * Pb) + (y.1 * T - 1)| ≤
          |(Ic + Im + Ih + If - ν * Pb * y.1 * T) / (ν * Pb)| + |y.1 * T - 1| := abs_add_le _ _
      _ ≤ W + (40 * (10 ^ 25 * ε) + 54 * Z * exp (-(2 * Z / 5))) := by
          have : |(Ic + Im + Ih + If - ν * Pb * y.1 * T) / (ν * Pb)| ≤ W := by
            rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]; linarith
          linarith
  -- the final combination
  have hV0 : 0 ≤ V := by
    rw [hV, hW]; have := exp_pos (-(2 * Z / 5)); positivity
  have e : 1 / (ν * P) * (Ic + Im + Ih + If) - 1 =
      (Pb / P - 1) * ((Ic + Im + Ih + If) / (ν * Pb)) + ((Ic + Im + Ih + If) / (ν * Pb) - 1) := by
    field_simp; ring
  have hX : |(Ic + Im + Ih + If) / (ν * Pb)| ≤ 1 + V := by
    have := abs_sub_abs_le_abs_sub ((Ic + Im + Ih + If) / (ν * Pb)) 1
    rw [abs_one] at this; linarith
  have hfin : |1 / (ν * P) * (Ic + Im + Ih + If) - 1| ≤ 2 * (10 ^ 28 * ε) * (1 + V) + V := by
    rw [e]
    calc |(Pb / P - 1) * ((Ic + Im + Ih + If) / (ν * Pb)) +
            ((Ic + Im + Ih + If) / (ν * Pb) - 1)| ≤
          |(Pb / P - 1) * ((Ic + Im + Ih + If) / (ν * Pb))| +
            |(Ic + Im + Ih + If) / (ν * Pb) - 1| := abs_add_le _ _
      _ ≤ 2 * (10 ^ 28 * ε) * (1 + V) + V := by
          rw [abs_mul]
          have := mul_le_mul hr hX (abs_nonneg _) (by positivity)
          linarith
  refine hfin.trans ?_
  -- every error is a multiple of `Z³/β`
  set u := Z ^ 3 / β with hu
  have hu0 : 0 < u := by positivity
  have hb7 : (10 : ℝ) ^ 7 ≤ β := by
    have h7 : (1 : ℝ) ≤ Z ^ 7 := one_le_pow₀ hZ1
    linarith [F.hbig]
  have hZ3 : 1 ≤ Z ^ 3 := one_le_pow₀ hZ1
  have hinvb : 1 / β ≤ u := by
    rw [hu]; exact div_le_div_of_nonneg_right hZ3 hb.le
  have hεu : ε ≤ 2 * u := by
    have h := F.hεβ
    have h2 : Z ^ 2 ≤ Z ^ 3 := pow_le_pow_right₀ hZ1 (by norm_num)
    rw [hu]
    calc ε ≤ 2 * Z ^ 2 / β := h
      _ ≤ 2 * Z ^ 3 / β := by
          apply div_le_div_of_nonneg_right _ hb.le; linarith
      _ = 2 * (Z ^ 3 / β) := by ring
  have hεZu : ε * Z ≤ 2 * u := by
    have h := F.hεβ
    rw [hu]
    calc ε * Z ≤ 2 * Z ^ 2 / β * Z := mul_le_mul_of_nonneg_right h (by linarith)
      _ = 2 * (Z ^ 3 / β) := by ring
  have hβq : β * q ≤ u := by
    have h1 : β * q ≤ β * (10 ^ 4 / β ^ 6) := mul_le_mul_of_nonneg_left hq1 hb.le
    have h2 : β * (10 ^ 4 / β ^ 6) ≤ 1 / β := by
      rw [show β * (10 ^ 4 / β ^ 6) = 10 ^ 4 / β ^ 5 by field_simp,
        div_le_div_iff₀ (by positivity) hb]
      have : (10 : ℝ) ^ 4 ≤ β ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hb7 4
        calc (10 : ℝ) ^ 4 ≤ (10 ^ 7) ^ 4 := by norm_num
          _ ≤ β ^ 4 := this
      have h' := mul_le_mul_of_nonneg_left this hb.le
      have e : β * β ^ 4 = β ^ 5 := by ring
      linarith
    linarith
  have hAu : A ≤ 6 * u := by
    have h2 : 6 / β ^ 3 ≤ 6 * (1 / β) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hb]
      have : β ≤ β ^ 3 := by
        calc β = β ^ 1 := (pow_one _).symm
          _ ≤ β ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hexpu : 54 * Z * exp (-(2 * Z / 5)) ≤ 54 * u := by
    have h := F.hexp25
    have h1 : Z * exp (-(2 * Z / 5)) ≤ Z * (1 / β ^ 2) := mul_le_mul_of_nonneg_left h (by linarith)
    have h2 : Z * (1 / β ^ 2) ≤ u := by
      rw [hu, mul_one_div, div_le_div_iff₀ (by positivity) hb]
      have h3 : Z * β ≤ Z ^ 3 * β ^ 2 := by
        have hZ3' : Z ≤ Z ^ 3 := by
          calc Z = Z ^ 1 := (pow_one _).symm
            _ ≤ Z ^ 3 := pow_le_pow_right₀ hZ1 (by norm_num)
        have hβ2 : β ≤ β ^ 2 := by
          calc β = β ^ 1 := (pow_one _).symm
            _ ≤ β ^ 2 := pow_le_pow_right₀ (by linarith) (by norm_num)
        exact mul_le_mul hZ3' hβ2 hb.le (by positivity)
      linarith
    linarith
  have hVu : V ≤ 10 ^ 27 * u := by
    rw [hV, hW]
    have h1 : 11 / 10 * er ≤ 11 / 10 * (2 * 10 ^ 14 * (2 * u)) := by
      have := mul_le_mul_of_nonneg_left hεZu (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 14)
      have e : 2 * 10 ^ 14 * ε * Z = 2 * 10 ^ 14 * (ε * Z) := by ring
      linarith
    linarith
  have hVs : V ≤ 1 := by
    have : 10 ^ 27 * u ≤ 1 := by
      rw [hu]
      have hbig := F.hbig
      have h4 : Z ^ 3 ≤ Z ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
      rw [mul_div_assoc', div_le_one hb]
      linarith
    linarith
  have h1 : 2 * (10 ^ 28 * ε) * (1 + V) ≤ 2 * (10 ^ 28 * (2 * u)) * 2 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : 10 ^ 30 * Z ^ 3 / β = 10 ^ 30 * u := by rw [hu]; ring
  rw [h2]
  linarith

end AsmFacts

/-- **Proposition `momv4:theorem`, equation `momv4:mass`**: `∫_{c₀-P}^∞ q_βf_β dη → 1` as
`β → ∞`, uniformly in `ν ∈ [1/2, 1]`, with `P = (2e^{max w}/ν)^{1/2}`. -/
theorem mom_mass (hF : ColdFamily K K') :
    ∀ δ > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        |(∫ η in Ioi (innerC0 - asmP K K' β ν y ξm),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) -
          1| ≤ δ := by
  intro δ hδ
  obtain ⟨β₁, hfacts⟩ := asm_facts hF
  obtain ⟨β₂, hS⟩ := assembled_scales hF
  -- `10³⁰(6 log β)³/β → 0`
  have hlim : ∀ᶠ β in atTop, 10 ^ 30 * cutZ β ^ 3 / β ≤ δ := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound
      (by positivity : (0 : ℝ) < δ / (10 ^ 30 * 216))
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with β hβ hβ1
    have hb : 0 < β := by linarith
    have hl : 0 ≤ log β := log_nonneg hβ1.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 3),
      id, abs_of_pos hb] at hβ
    unfold cutZ
    rw [div_le_iff₀ hb]
    have : 10 ^ 30 * (6 * log β) ^ 3 = 10 ^ 30 * 216 * log β ^ 3 := by ring
    rw [this]
    have h2 : 10 ^ 30 * 216 * log β ^ 3 ≤ 10 ^ 30 * 216 * (δ / (10 ^ 30 * 216) * β) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    have h3 : 10 ^ 30 * 216 * (δ / (10 ^ 30 * 216) * β) = δ * β := by field_simp
    linarith
  obtain ⟨β₃, h3⟩ := eventually_atTop.mp hlim
  refine ⟨max (max β₁ β₂) β₃, fun β hβ ν hν y hy hG => ?_⟩
  have hβ1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ3 : β₃ ≤ β := le_trans (le_max_right _ _) hβ
  have F := hfacts β hβ1 ν hν y hy hG
  obtain ⟨-, -, ξm, hξm, hmax, hw⟩ := hS β hβ2 ν hν y hy hG
  refine ⟨ξm, hξm, hmax, ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPb := F.Pb_pos
  have hsm : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have h := F.hsmall
    have hZ1 : 1 ≤ cutZ β := by linarith [F.Z_ge]
    have h5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hZ1
    have := F.hε0
    have : 10 ^ 25 * asmEps K K' β ν ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      le_mul_of_one_le_right (by positivity) h5
    nlinarith
  have hρ : |asmP K K' β ν y ξm / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν :=
    scale_ratio hν0 hPb hsm hw
  have hP : 0 < asmP K K' β ν y ξm := by
    have h := abs_le.mp hρ
    have h1 : 0 < asmP K K' β ν y ξm / Pstar y.2.2.2.1 := by
      have : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 100 := by
        have h' := F.hsmall
        have h5 : (10 : ℝ) ^ 5 ≤ cutZ β ^ 5 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [F.Z_ge]) 5
        have := F.hε0
        have : 10 ^ 25 * asmEps K K' β ν * 10 ^ 5 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        linarith
      linarith
    exact (div_pos_iff_of_pos_right hPb).mp h1
  exact (F.mom_mass_bound hP hρ).trans (h3 β hβ3)

/-! ### The hot bounds `momv4:hot` -/

namespace AsmFacts

lemma t_small (F : AsmFacts K K' β ν y) : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 10 ^ 5 := by
  have h := F.hsmall
  have h5 : (10 : ℝ) ^ 5 ≤ cutZ β ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [F.Z_ge]) 5
  have := F.hε0
  have : 10 ^ 25 * asmEps K K' β ν * 10 ^ 5 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

/-- `10²⁵εZ ≤ 10⁻²⁰` and `10²⁵ε ≤ 10⁻²⁰`. -/
lemma eps_tiny (F : AsmFacts K K' β ν y) :
    10 ^ 25 * asmEps K K' β ν * cutZ β ≤ 1 / 10 ^ 20 ∧ 10 ^ 25 * asmEps K K' β ν ≤ 1 / 10 ^ 20 := by
  have h := F.hsmall
  have hZ := F.Z_ge
  have h4 : (10 : ℝ) ^ 24 ≤ cutZ β ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) (by linarith : (10 : ℝ) ^ 6 ≤ cutZ β) 4
    norm_num at this ⊢; linarith
  have hε := F.hε0
  have h1 : 10 ^ 25 * asmEps K K' β ν * cutZ β * 10 ^ 24 ≤
      10 ^ 25 * asmEps K K' β ν * cutZ β * cutZ β ^ 4 :=
    mul_le_mul_of_nonneg_left h4 (by have := F.Z_ge; positivity)
  have e : 10 ^ 25 * asmEps K K' β ν * cutZ β * cutZ β ^ 4 =
      10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 := by ring
  have h2 : 10 ^ 25 * asmEps K K' β ν * cutZ β ≤ 1 / 10 ^ 20 := by linarith
  refine ⟨h2, ?_⟩
  have : 10 ^ 25 * asmEps K K' β ν ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  linarith

/-- `e^{1.02} ≤ 2.78`. -/
lemma exp_102_le : exp (102 / 100 : ℝ) ≤ 278 / 100 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : exp (2 / 100 : ℝ) ≤ 1 / (1 - 2 / 100) :=
    (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le
  have e : exp (102 / 100 : ℝ) = exp 1 * exp (2 / 100) := by rw [← exp_add]; norm_num
  rw [e]
  have h3 : 0 < exp (2 / 100 : ℝ) := exp_pos _
  have h4 : exp 1 * exp (2 / 100) ≤ 2.7182818286 * (1 / (1 - 2 / 100)) :=
    mul_le_mul h1.le h2 h3.le (by norm_num)
  have h5 : (2.7182818286 : ℝ) * (1 / (1 - 2 / 100)) ≤ 278 / 100 := by norm_num
  linarith

/-- **The temperature on the hot interval**: `w(ξ) ≥ w(R) - 2log(ξ/R)` from `w' ≥ v_a ≥ -2/ξ`. -/
lemma hot_w_lower (F : AsmFacts K K' β ν y) {ξ : ℝ} (hξ : aR β y ≤ ξ) :
    asmW K K' β ν y (aR β y) - 2 * log ξ + 2 * log (aR β y) ≤ asmW K K' β ν y ξ := by
  have hR0 : 0 < aR β y := by linarith [F.hR1]
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun s => -2 * log s) (φ' := fun s => -(2 / s))
    (ψ := asmW K K' β ν y) (ψ' := asmW' K K' β ν y) hξ
    (fun s hs => by
      have hs0 : 0 < s := by linarith [hs.1]
      exact ((hasDerivAt_log hs0.ne').const_mul (-2)).congr_deriv (by field_simp))
    (fun s hs => (F.ode s (by linarith [hs.1])).2.2.1)
    (fun s hs => by
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h]; exact F.hotw'R
      · exact F.hotw' s h)
  linarith

set_option maxHeartbeats 4000000 in
/-- **`q_β ≥ 1/9` for `0 ≤ η ≤ P`**, in the physical variable: `e^{w(ξ)}/(νP²) ≥ 1/9` for
`1 - c₀/P ≤ ξ ≤ 2 - c₀/P`. -/
lemma hot_q_lower (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P)
    (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) {ξ : ℝ}
    (h1 : 1 - innerC0 / P ≤ ξ) (h2 : ξ ≤ 2 - innerC0 / P) :
    1 / 9 ≤ exp (asmW K K' β ν y ξ) / (ν * P ^ 2) := by
  have ht := F.t_small
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hρ' := abs_le.mp hρ
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hc := innerC0_bounds
  have hc54 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  have hP2 : ν * P ^ 2 ≤ (1 + 1 / 10 ^ 5) ^ 2 * (ν * Pstar y.2.2.2.1 ^ 2) := by
    have := pow_le_pow_left₀ hP.le hPP2 2
    rw [mul_pow] at this
    have := mul_le_mul_of_nonneg_left this hν0.le
    linarith
  have hP8 : 10 ^ 8 ≤ Pstar y.2.2.2.1 := F.hPb
  have hcP : |innerC0 / P| ≤ 1 / 10 ^ 7 := by
    rw [abs_div, abs_of_pos hP, div_le_div_iff₀ hP (by norm_num)]
    linarith
  have hcP' := abs_le.mp hcP
  have hws : exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) = ν * Pstar y.2.2.2.1 ^ 2 / 2 :=
    exp_log (by positivity)
  have hk : 0 < ν * P ^ 2 := by positivity
  have hX : 0 < ν * Pstar y.2.2.2.1 ^ 2 := by positivity
  rw [le_div_iff₀ hk]
  rcases le_or_gt ξ (aR β y) with hR | hR
  · -- the middle region
    have hζ : -(1 / 1000) ≤ innerC0 + Pstar y.2.2.2.1 * (ξ - 1) := by
      have hη0 : -innerC0 ≤ P * (ξ - 1) := by
        have : P * (ξ - 1) ≥ P * (-(innerC0 / P)) := mul_le_mul_of_nonneg_left (by linarith) hP.le
        have e : P * (-(innerC0 / P)) = -innerC0 := by field_simp
        linarith
      have hq : 0 < Pstar y.2.2.2.1 / P := div_pos hPb hP
      have e : Pstar y.2.2.2.1 * (ξ - 1) = (Pstar y.2.2.2.1 / P) * (P * (ξ - 1)) := by field_simp
      have h3 : (Pstar y.2.2.2.1 / P) * (-innerC0) ≤ (Pstar y.2.2.2.1 / P) * (P * (ξ - 1)) :=
        mul_le_mul_of_nonneg_left hη0 hq.le
      have hr1 : Pstar y.2.2.2.1 / P ≤ 1 + 1 / 10 ^ 4 := by rw [div_le_iff₀ hP]; linarith
      have hr2 : 1 - 1 / 10 ^ 4 ≤ Pstar y.2.2.2.1 / P := by rw [le_div_iff₀ hP]; linarith
      have h4 : |1 - Pstar y.2.2.2.1 / P| ≤ 1 / 10 ^ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h5 : |innerC0 * (1 - Pstar y.2.2.2.1 / P)| ≤ 5 / 4 * (1 / 10 ^ 4) := by
        rw [abs_mul]; exact mul_le_mul hc54 h4 (abs_nonneg _) (by norm_num)
      have h6 := (abs_le.mp h5).1
      have e2 : innerC0 + (Pstar y.2.2.2.1 / P) * (-innerC0) =
          innerC0 * (1 - Pstar y.2.2.2.1 / P) := by ring
      rw [e]; linarith
    have hℓ : aEll β y < ξ := by
      have hη := F.hηℓ
      have hZ := F.Z_ge
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hcon 1) hPb.le
      linarith
    obtain ⟨Δ, hf, hΔ, hd⟩ := F.mid ξ hℓ hR
    have hl := F.hlam1
    have hlam := F.hlam
    have hs := F.hs
    have hzE := F.hzEps
    have h7 : zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β ≤
        32 * asmEps K K' β ν * cutZ β := mul_le_mul_of_nonneg_right hzE (by linarith [F.Z_ge])
    have hΔs : |Δ| + |y.2.1| ≤ 1 / 1000 := by linarith
    have harg : -(1 / 100) ≤ y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1) := by
      have := neg_abs_le Δ; have := le_abs_self y.2.1
      have hx : -(2 / 1000) ≤ innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1 := by linarith
      rcases le_or_gt 0 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1) with h0 | h0
      · have := mul_nonneg (by linarith [hl.1] : (0 : ℝ) ≤ y.1) h0; linarith
      · have := mul_le_mul_of_nonpos_right hl.2 h0.le
        linarith
    have hf1 : asmF K K' β ν y ξ ≤ 1 + 1 / 100 := by
      rw [hf]
      rcases le_or_gt 0 (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1)) with h0 | h0
      · have := innerTheta_le_one h0; linarith
      · have := innerTheta_le_one_add_abs (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1))
        rw [abs_of_neg h0] at this; linarith
    have hd1 : -(1 / 1000) ≤ asmW K K' β ν y ξ - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        asmF K K' β ν y ξ) := by
      have hdl := (abs_le.mp hd).1
      have hlog : -(1 / 10 ^ 4) ≤ log y.1 := by
        have h1' := Real.one_sub_inv_le_log_of_pos (by linarith [hl.1] : (0 : ℝ) < y.1)
        have hl1 : 1 - 1 / 10 ^ 6 ≤ y.1 := by have := (abs_le.mp hlam).1; linarith
        have : y.1⁻¹ ≤ 1 + 1 / 10 ^ 5 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          have : (1 + 1 / 10 ^ 5 : ℝ)⁻¹ ≤ 1 - 1 / 10 ^ 6 := by norm_num
          linarith
        linarith
      have hD1 : 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤ 1 / 10 ^ 4 := by
        linarith
      linarith
    have he : exp (asmW K K' β ν y ξ) = ν * Pstar y.2.2.2.1 ^ 2 / 2 *
        exp (asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) := by
      rw [exp_sub, hws]; field_simp
    have hexp : exp (-(102 / 100)) ≤ exp (asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) := by
      apply exp_le_exp.mpr; linarith
    have hinv : 100 / 278 ≤ exp (-(102 / 100) : ℝ) := by
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
      have := exp_102_le
      rw [show (100 / 278 : ℝ)⁻¹ = 278 / 100 by norm_num]; exact this
    have h6 : ν * Pstar y.2.2.2.1 ^ 2 / 2 * (100 / 278) ≤ ν * Pstar y.2.2.2.1 ^ 2 / 2 *
        exp (asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (hinv.trans hexp) (by positivity)
    rw [he]
    have h8 : (1 / 9 : ℝ) * (1 + 1 / 10 ^ 5) ^ 2 ≤ 1 / 2 * (100 / 278) := by norm_num
    nlinarith
  · -- the hot region
    have hw := F.hot_w_lower hR.le
    have hwR := F.hwR
    have hA := F.hA
    have hl := F.hlam1
    have hR1 := F.hR1
    have hξ0 : 0 < ξ := by linarith
    have hR0 : 0 < aR β y := by linarith
    have hlow : ν * Pstar y.2.2.2.1 ^ 2 / 2 * (y.1 ^ 2 * exp (-hotA β y.1 y.2.1) *
        (aR β y / ξ) ^ 2) ≤ exp (asmW K K' β ν y ξ) := by
      have hl0 : 0 < y.1 := by linarith [hl.1]
      have e1 : ν * Pstar y.2.2.2.1 ^ 2 / 2 * (y.1 ^ 2 * exp (-hotA β y.1 y.2.1) * (aR β y / ξ) ^ 2) =
          exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - hotA β y.1 y.2.1 + 2 * log y.1 - 2 * log ξ +
            2 * log (aR β y)) := by
        have hl2 : exp (2 * log y.1) = y.1 ^ 2 := by
          rw [show 2 * log y.1 = log (y.1 ^ 2) by rw [Real.log_pow]; norm_num, exp_log (by positivity)]
        have hξ2 : exp (2 * log ξ) = ξ ^ 2 := by
          rw [show 2 * log ξ = log (ξ ^ 2) by rw [Real.log_pow]; norm_num, exp_log (by positivity)]
        have hR2' : exp (2 * log (aR β y)) = aR β y ^ 2 := by
          rw [show 2 * log (aR β y) = log (aR β y ^ 2) by rw [Real.log_pow]; norm_num,
            exp_log (by positivity)]
        rw [exp_add, exp_sub, exp_add, exp_sub, hws, hl2, hξ2, hR2', exp_neg]
        field_simp
      rw [e1]
      apply exp_le_exp.mpr
      linarith
    have hb7 : (10 : ℝ) ^ 7 ≤ β := by
      have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
      linarith [F.hbig]
    have hA1 : hotA β y.1 y.2.1 ≤ 1 / 10 ^ 6 := by
      have h := hA.2
      have h3 := pow_le_pow_left₀ (by norm_num) hb7 3
      have : 6 / β ^ 3 ≤ 1 / 10 ^ 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        norm_num at h3 ⊢; linarith
      linarith
    have hexpA : 1 - 1 / 10 ^ 6 ≤ exp (-hotA β y.1 y.2.1) := by
      have := Real.add_one_le_exp (-hotA β y.1 y.2.1); linarith
    have hl2 : 1 - 1 / 10 ^ 5 ≤ y.1 ^ 2 := by
      have hlam := F.hlam
      have h40 : 1 - 1 / 10 ^ 6 ≤ y.1 := by have := (abs_le.mp hlam).1; linarith
      have := pow_le_pow_left₀ (by norm_num) h40 2
      have h' : (1 - 1 / 10 ^ 5 : ℝ) ≤ (1 - 1 / 10 ^ 6) ^ 2 := by norm_num
      linarith
    have hRξ : (49 / 100 : ℝ) ^ 2 ≤ (aR β y / ξ) ^ 2 := by
      apply pow_le_pow_left₀ (by norm_num)
      rw [le_div_iff₀ hξ0]
      linarith
    have hprod : (1 - 1 / 10 ^ 5) * (1 - 1 / 10 ^ 6) * (49 / 100 : ℝ) ^ 2 ≤
        y.1 ^ 2 * exp (-hotA β y.1 y.2.1) * (aR β y / ξ) ^ 2 :=
      mul_le_mul (mul_le_mul hl2 hexpA (by norm_num) (by positivity)) hRξ (by positivity)
        (by positivity)
    have h9 : (24 / 100 : ℝ) ≤ (1 - 1 / 10 ^ 5) * (1 - 1 / 10 ^ 6) * (49 / 100 : ℝ) ^ 2 := by
      norm_num
    have h6 := mul_le_mul_of_nonneg_left (h9.trans hprod)
      (by positivity : (0 : ℝ) ≤ ν * Pstar y.2.2.2.1 ^ 2 / 2)
    have h8 : (1 / 9 : ℝ) * (1 + 1 / 10 ^ 5) ^ 2 ≤ 1 / 2 * (24 / 100) := by norm_num
    nlinarith

end AsmFacts

/-- **The facts and the maximum scale at the matching zero**: `AsmFacts`, a maximizer `ξ_m` of
`w`, and `P = (2e^{w(ξ_m)}/ν)^{1/2}` with `|P/P_b - 1| ≤ 10²⁸ε`. -/
theorem asm_scale (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → AsmFacts K K' β ν y ∧
        ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
          0 < asmP K K' β ν y ξm ∧
          |asmP K K' β ν y ξm / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν := by
  obtain ⟨β₁, hfacts⟩ := asm_facts hF
  obtain ⟨β₂, hS⟩ := assembled_scales hF
  refine ⟨max β₁ β₂, fun β hβ ν hν y hy hG => ?_⟩
  have F := hfacts β (le_trans (le_max_left _ _) hβ) ν hν y hy hG
  obtain ⟨-, -, ξm, hξm, hmax, hw⟩ := hS β (le_trans (le_max_right _ _) hβ) ν hν y hy hG
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPb := F.Pb_pos
  have ht := F.t_small
  have hρ : |asmP K K' β ν y ξm / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν :=
    scale_ratio hν0 hPb (by linarith) hw
  have hP : 0 < asmP K K' β ν y ξm := by
    have h := abs_le.mp hρ
    have h1 : 0 < asmP K K' β ν y ξm / Pstar y.2.2.2.1 := by linarith
    exact (div_pos_iff_of_pos_right hPb).mp h1
  exact ⟨F, ξm, hξm, hmax, hP, hρ⟩

/-- **Proposition `momv4:theorem`, equation `momv4:hot`, first bound**: for large `β`,
`q_β(η) ≥ 1/9` for `0 ≤ η ≤ P`. -/
theorem mom_hot_lower (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∀ η ∈ Icc 0 (asmP K K' β ν y ξm), 1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η := by
  obtain ⟨β₀, h⟩ := asm_scale hF
  refine ⟨β₀, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨F, ξm, hξm, hmax, hP, hρ⟩ := h β hβ ν hν y hy hG
  refine ⟨ξm, hξm, hmax, fun η hη => ?_⟩
  unfold momQ
  have e : 1 + (η - innerC0) / asmP K K' β ν y ξm =
      1 - innerC0 / asmP K K' β ν y ξm + η / asmP K K' β ν y ξm := by
    rw [sub_div]; ring
  have h0 : 0 ≤ η / asmP K K' β ν y ξm := div_nonneg hη.1 hP.le
  have h1 : η / asmP K K' β ν y ξm ≤ 1 := by rw [div_le_one hP]; exact hη.2
  exact F.hot_q_lower hP hρ (by rw [e]; linarith) (by rw [e]; linarith)

namespace AsmFacts

/-- On the reaction portion `e^w ≤ νP_b²`. -/
lemma mid_E_le (F : AsmFacts K K' β ν y) {ξ : ℝ} (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) :
    exp (asmW K K' β ν y ξ) ≤ ν * Pstar y.2.2.2.1 ^ 2 := by
  obtain ⟨Δ, -, -, hd⟩ := F.mid ξ h1 h2
  have hf := F.fpos ξ (by linarith [F.hℓ0])
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hPb := F.Pb_pos
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hl0 : 0 < y.1 := by linarith [F.hlam1.1]
  have hlog := Real.log_le_sub_one_of_pos hl0
  have hlam := (abs_le.mp F.hlam).2
  have hzE := F.hzEps
  have hD : 2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤ 1 / 10 := by
    linarith
  have hw : asmW K K' β ν y ξ ≤ log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + log 2 := by
    have h := (abs_le.mp hd).2
    have hl2 : (1 / 2 : ℝ) ≤ log 2 := by have := Real.log_two_gt_d9; linarith
    linarith
  calc exp (asmW K K' β ν y ξ) ≤ exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + log 2) :=
        exp_le_exp.mpr hw
    _ = ν * Pstar y.2.2.2.1 ^ 2 := by
        rw [exp_add, exp_log (by positivity), exp_log (by norm_num)]; ring

/-- **The temperature integral**: for `ℓ < x₀ ≤ R`, `e^w` is integrable on `(x₀, ∞)` and
`∫_{x₀}^∞ e^w ≤ νP_b²(R - x₀) + 6P_b²`. -/
lemma E_integral (F : AsmFacts K K' β ν y) {x₀ : ℝ} (hx₀ : aEll β y < x₀) (hx₀R : x₀ ≤ aR β y) :
    IntegrableOn (fun ξ => exp (asmW K K' β ν y ξ)) (Ioi x₀) ∧
      ∫ ξ in Ioi x₀, exp (asmW K K' β ν y ξ) ≤
        ν * Pstar y.2.2.2.1 ^ 2 * (aR β y - x₀) + 6 * Pstar y.2.2.2.1 ^ 2 := by
  have hR1 := F.hR1
  have hR0 : 0 < aR β y := by linarith
  have hx0 : 0 ≤ x₀ := by linarith [F.hℓ0]
  have hc : ContinuousOn (fun ξ => exp (asmW K K' β ν y ξ)) (Ici 0) := by
    intro ξ hξ
    exact (Real.continuous_exp.continuousAt.comp (F.ode ξ hξ).2.2.1.continuousAt).continuousWithinAt
  have hg : IntegrableOn (fun ξ : ℝ => 6 * Pstar y.2.2.2.1 ^ 2 * ξ ^ (-2 : ℝ)) (Ioi (aR β y)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR0).const_mul _
  have hpt : ∀ ξ ∈ Ioi (aR β y), exp (asmW K K' β ν y ξ) ≤ 6 * Pstar y.2.2.2.1 ^ 2 * ξ ^ (-2 : ℝ) := by
    intro ξ hξ
    have hξ0 : 0 < ξ := by linarith [mem_Ioi.1 hξ]
    rw [Real.rpow_neg hξ0.le, Real.rpow_two, ← div_eq_mul_inv]
    exact (F.hotE ξ (le_of_lt hξ)).2
  have hIR : IntegrableOn (fun ξ => exp (asmW K K' β ν y ξ)) (Ioi (aR β y)) := by
    refine hg.mono' ((hc.mono (Ioi_subset_Ici (by linarith))).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun ξ hξ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hpt ξ hξ
  have hII : IntervalIntegrable (fun ξ => exp (asmW K K' β ν y ξ)) volume x₀ (aR β y) :=
    (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hx0))).intervalIntegrable_of_Icc hx₀R
  have hint : IntegrableOn (fun ξ => exp (asmW K K' β ν y ξ)) (Ioi x₀) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx₀R]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀R).1 hII).union hIR
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_interval_add_Ioi' hII hIR]
  have h1 : ∫ ξ in x₀..aR β y, exp (asmW K K' β ν y ξ) ≤ ν * Pstar y.2.2.2.1 ^ 2 * (aR β y - x₀) := by
    have := intervalIntegral.integral_mono_on hx₀R hII (intervalIntegrable_const (c := ν * Pstar y.2.2.2.1 ^ 2))
      (fun ξ hξ => F.mid_E_le (lt_of_lt_of_le hx₀ hξ.1) hξ.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have h2 : ∫ ξ in Ioi (aR β y), exp (asmW K K' β ν y ξ) ≤ 6 * Pstar y.2.2.2.1 ^ 2 := by
    have := setIntegral_mono_on hIR hg measurableSet_Ioi hpt
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR0] at this
    have e : -aR β y ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = (aR β y)⁻¹ := by
      norm_num [Real.rpow_neg_one]
    rw [e] at this
    have h3 : (aR β y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have h4 : 6 * Pstar y.2.2.2.1 ^ 2 * (aR β y)⁻¹ ≤ 6 * Pstar y.2.2.2.1 ^ 2 :=
      mul_le_of_le_one_right (by positivity) h3
    linarith
  linarith

end AsmFacts

/-- **Proposition `momv4:theorem`, equation `momv4:hot`, second bound**: for large `β`,
`∫_0^∞ q_β dη ≤ 15P`. -/
theorem mom_hot_integral (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∫ η in Ioi 0, momQ K K' β ν y (asmP K K' β ν y ξm) η ≤ 15 * asmP K K' β ν y ξm := by
  obtain ⟨β₀, h⟩ := asm_scale hF
  refine ⟨β₀, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨F, ξm, hξm, hmax, hP, hρ⟩ := h β hβ ν hν y hy hG
  refine ⟨ξm, hξm, hmax, ?_⟩
  set P := asmP K K' β ν y ξm with hPdef
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have ht := F.t_small
  have hρ' := abs_le.mp hρ
  have hc := innerC0_bounds
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  set x₀ := 1 - innerC0 / P with hx₀
  have hcP : |innerC0 / P| ≤ 1 / 10 ^ 7 := by
    rw [abs_div, abs_of_pos hP, div_le_div_iff₀ hP (by norm_num)]
    have : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have := F.hPb
    linarith
  have hcP' := abs_le.mp hcP
  have hx₀R : x₀ ≤ aR β y := by
    have h1 : Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β - innerC0 := by linarith [F.hηR]
    have h2 : Pstar y.2.2.2.1 * (1 - x₀) = innerC0 * (Pstar y.2.2.2.1 / P) := by
      rw [hx₀]; field_simp; ring
    have hr1 : Pstar y.2.2.2.1 / P ≤ 1 + 1 / 10 ^ 4 := by rw [div_le_iff₀ hP]; linarith
    have hr2 : 0 ≤ Pstar y.2.2.2.1 / P := (div_pos hPb hP).le
    have h3 : |innerC0 * (Pstar y.2.2.2.1 / P)| ≤ 5 / 4 * 2 := by
      rw [abs_mul, abs_of_nonneg hr2]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩) (by linarith)
        hr2 (by norm_num)
    have h4 := (abs_le.mp h3).1
    have hZ := F.Z_ge
    by_contra hcon
    push Not at hcon
    have h5 := mul_neg_of_pos_of_neg hPb (by linarith : aR β y - x₀ < 0)
    have e : Pstar y.2.2.2.1 * (aR β y - x₀) =
        Pstar y.2.2.2.1 * (aR β y - 1) + Pstar y.2.2.2.1 * (1 - x₀) := by ring
    linarith
  have hℓx : aEll β y < x₀ := by
    have hη := F.hηℓ
    have hZ := F.Z_ge
    have hPZ := F.hPZ
    by_contra hcon
    push Not at hcon
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hcon 1) hPb.le
    have e : Pstar y.2.2.2.1 * (x₀ - 1) = -(innerC0 * (Pstar y.2.2.2.1 / P)) := by
      rw [hx₀]; field_simp; ring
    have h2 : Pstar y.2.2.2.1 / P ≤ 2 := by rw [div_le_iff₀ hP]; linarith
    have h3 : |innerC0 * (Pstar y.2.2.2.1 / P)| ≤ 5 / 4 * 2 := by
      rw [abs_mul, abs_of_pos (div_pos hPb hP)]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩) h2 (by positivity)
        (by norm_num)
    have h4 := (abs_le.mp h3).2
    linarith
  obtain ⟨hint, hbound⟩ := F.E_integral hℓx hx₀R
  have e0 : (0 : ℝ) = innerC0 + P * (x₀ - 1) := by rw [hx₀]; field_simp; ring
  rw [e0, integral_Ioi_affine (fun η => momQ K K' β ν y P η) hP]
  have hx : ∀ ξ, momQ K K' β ν y P (innerC0 + P * (ξ - 1)) =
      1 / (ν * P ^ 2) * exp (asmW K K' β ν y ξ) := by
    intro ξ
    have e : 1 + (innerC0 + P * (ξ - 1) - innerC0) / P = ξ := by field_simp; ring
    unfold momQ; rw [e]; ring
  simp only [hx]
  rw [MeasureTheory.integral_const_mul]
  have hRx : aR β y - x₀ ≤ 2 := by linarith [F.hR2]
  have h1 : ∫ ξ in Ioi x₀, exp (asmW K K' β ν y ξ) ≤
      2 * (ν * Pstar y.2.2.2.1 ^ 2) + 6 * Pstar y.2.2.2.1 ^ 2 := by
    have : ν * Pstar y.2.2.2.1 ^ 2 * (aR β y - x₀) ≤ ν * Pstar y.2.2.2.1 ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hRx (by positivity)
    linarith
  have h2 : P * (1 / (ν * P ^ 2) * ∫ ξ in Ioi x₀, exp (asmW K K' β ν y ξ)) =
      (∫ ξ in Ioi x₀, exp (asmW K K' β ν y ξ)) / (ν * P) := by field_simp
  rw [h2, div_le_iff₀ (by positivity)]
  have hP2 : (1 - 1 / 10 ^ 5) ^ 2 * Pstar y.2.2.2.1 ^ 2 ≤ P ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hPP1 2
    rw [mul_pow] at this; exact this
  have hν' : (1 / 2 : ℝ) ≤ ν := F.hν.1
  have hA1 : 1 / 2 * Pstar y.2.2.2.1 ^ 2 ≤ ν * Pstar y.2.2.2.1 ^ 2 :=
    mul_le_mul_of_nonneg_right hν' (sq_nonneg _)
  have hA2 : ν * ((1 - 1 / 10 ^ 5) ^ 2 * Pstar y.2.2.2.1 ^ 2) ≤ ν * P ^ 2 :=
    mul_le_mul_of_nonneg_left hP2 hν0.le
  have e1 : ν * ((1 - 1 / 10 ^ 5) ^ 2 * Pstar y.2.2.2.1 ^ 2) =
      (1 - 1 / 10 ^ 5) ^ 2 * (ν * Pstar y.2.2.2.1 ^ 2) := by ring
  have e2 : 15 * P * (ν * P) = 15 * (ν * P ^ 2) := by ring
  have hnum : (99 / 100 : ℝ) ≤ (1 - 1 / 10 ^ 5) ^ 2 := by norm_num
  have hX : 0 ≤ ν * Pstar y.2.2.2.1 ^ 2 := by positivity
  have h5 : 99 / 100 * (ν * Pstar y.2.2.2.1 ^ 2) ≤ (1 - 1 / 10 ^ 5) ^ 2 * (ν * Pstar y.2.2.2.1 ^ 2) :=
    mul_le_mul_of_nonneg_right hnum hX
  rw [e2]
  linarith

namespace AsmFacts

/-- `P_b ≥ 10³⁰` (from `P_b ≥ β(a - 4)`). -/
lemma Pb_huge (F : AsmFacts K K' β ν y) : 10 ^ 30 ≤ Pstar y.2.2.2.1 := by
  have h := (abs_le.mp F.hPβ).1
  have ha := F.ha
  have hb : (10 : ℝ) ^ 28 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
    linarith [F.hbig]
  have : 49996 * β ≤ β * y.2.2.2.1 - 4 * β := by nlinarith
  linarith

/-- `P_b ≥ 100Z`. -/
lemma Pb_ge_Z (F : AsmFacts K K' β ν y) : 100 * cutZ β ≤ Pstar y.2.2.2.1 := by
  have h := (abs_le.mp F.hPβ).1
  have ha := F.ha
  have hZ1 : 1 ≤ cutZ β := by linarith [F.Z_ge]
  have h7 : cutZ β ≤ cutZ β ^ 7 := by
    calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
      _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hb := F.hbig
  have hb0 := F.hβ
  have : 49996 * β ≤ β * y.2.2.2.1 - 4 * β := by nlinarith
  linarith

/-- `P_b³e^{-P_b/100} ≤ 1`. -/
lemma Pb_cube_exp_le (F : AsmFacts K K' β ν y) :
    Pstar y.2.2.2.1 ^ 3 * exp (-(Pstar y.2.2.2.1 / 100)) ≤ 1 := by
  have hP := F.Pb_huge
  have hP0 : 0 < Pstar y.2.2.2.1 := by linarith
  have h4 := Real.pow_div_factorial_le_exp (x := Pstar y.2.2.2.1 / 100) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h4
  have h5 : Pstar y.2.2.2.1 ^ 3 ≤ (Pstar y.2.2.2.1 / 100) ^ 4 / 24 := by
    rw [div_pow, div_div, le_div_iff₀ (by norm_num)]
    have : Pstar y.2.2.2.1 ^ 4 = Pstar y.2.2.2.1 ^ 3 * Pstar y.2.2.2.1 := by ring
    rw [this]
    have h3 : 0 ≤ Pstar y.2.2.2.1 ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : (100 : ℝ) ^ 4 * 24 ≤ Pstar y.2.2.2.1) h3
    linarith
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  linarith

/-- **The hot reaction past `x_h ≥ R + 1/5`**: `∫_{x_h}^2 e^wf ≤ 120P_bAe^{-P_b/100}`. -/
lemma hot_tail_mass (F : AsmFacts K K' β ν y) {xh : ℝ} (h1 : aR β y + 1 / 5 ≤ xh) (h2 : xh ≤ 2) :
    ∫ ξ in xh..2, asmR K K' β ν y ξ ≤
      120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 100)) := by
  have hP := F.Pb_pos
  have hA0 := F.hA.1
  set g : ℝ → ℝ := fun ξ =>
    6 * Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 *
      exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20)) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hpt : ∀ ξ ∈ Ioc xh 2, ‖asmR K K' β ν y ξ‖ ≤ g ξ := by
    intro ξ hξ
    have hRξ : aR β y < ξ := by linarith [hξ.1]
    have hξ1 : 1 ≤ ξ := by linarith [F.hR1]
    rw [Real.norm_eq_abs, abs_of_nonneg (F.R_nonneg (by linarith))]
    have hE := (F.hotE ξ hRξ.le).2
    have hf := F.hotf12 ξ ⟨hRξ, hξ.2⟩
    have hf0 := (F.fpos ξ (by linarith)).le
    have hE2 : 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2 ≤ 6 * Pstar y.2.2.2.1 ^ 2 := by
      apply div_le_self (by positivity); nlinarith
    unfold asmR
    calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ
        ≤ (6 * Pstar y.2.2.2.1 ^ 2) *
          (hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))) :=
          mul_le_mul (hE.trans hE2) hf hf0 (by positivity)
      _ = g ξ := by rw [hg]; ring
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) h2
    (Filter.Eventually.of_forall hpt) (hgc.intervalIntegrable _ _)
  have hd : ∀ ξ, HasDerivAt (fun ξ => -(120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1) *
      exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))) (g ξ) ξ := by
    intro ξ
    have h1' : HasDerivAt (fun ξ => -(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))
        (-(Pstar y.2.2.2.1 / 20)) ξ := by
      have h := ((hasDerivAt_id ξ).const_mul (-(Pstar y.2.2.2.1 / 20))).add_const
        (Pstar y.2.2.2.1 * aR β y / 20)
      convert h using 1
      · funext x; simp only [id]; ring
      · ring
    refine ((h1'.exp).const_mul (-(120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1))).congr_deriv ?_
    rw [hg]; ring
  have hgi : ∫ ξ in xh..2, g ξ ≤ 120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 *
      exp (-(Pstar y.2.2.2.1 * (xh - aR β y) / 20)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hd ξ) (hgc.intervalIntegrable _ _)]
    have h4 : 0 ≤ 120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 *
        exp (-(Pstar y.2.2.2.1 * (2 - aR β y) / 20)) := by positivity
    linarith
  have hexp : exp (-(Pstar y.2.2.2.1 * (xh - aR β y) / 20)) ≤ exp (-(Pstar y.2.2.2.1 / 100)) := by
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (by linarith : (1 / 5 : ℝ) ≤ xh - aR β y) hP.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left hexp (by positivity :
    (0 : ℝ) ≤ 120 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1)
  have := le_abs_self (∫ ξ in xh..2, asmR K K' β ν y ξ)
  rw [Real.norm_eq_abs] at hb
  linarith

end AsmFacts

/-- **Proposition `momv4:theorem`, equation `momv4:hot`, third bound**: for large `β`,
`P²∫_{P/2}^∞ q_βf_β dη ≤ 2400β⁻³` (in particular `→ 0`). -/
theorem mom_hot_tail (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        asmP K K' β ν y ξm ^ 2 * ∫ η in Ioi (asmP K K' β ν y ξm / 2),
          momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η ≤
        2400 / β ^ 3 := by
  obtain ⟨β₀, h⟩ := asm_scale hF
  refine ⟨β₀, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨F, ξm, hξm, hmax, hP, hρ⟩ := h β hβ ν hν y hy hG
  refine ⟨ξm, hξm, hmax, ?_⟩
  set P := asmP K K' β ν y ξm with hPdef
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have ht := F.t_small
  have hρ' := abs_le.mp hρ
  have hc := innerC0_bounds
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  set xh := 3 / 2 - innerC0 / P with hxh
  have hcP : |innerC0 / P| ≤ 1 / 10 ^ 7 := by
    rw [abs_div, abs_of_pos hP, div_le_div_iff₀ hP (by norm_num)]
    have : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
      have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
      rwa [le_div_iff₀ hPb] at this
    have := F.hPb
    linarith
  have hcP' := abs_le.mp hcP
  have hR : aR β y ≤ 5 / 4 := by
    have h1 : Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β - innerC0 := by linarith [F.hηR]
    have hPZ := F.Pb_ge_Z
    have hZ1 : 1 ≤ cutZ β := by linarith [F.Z_ge]
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left (by linarith : (1 / 4 : ℝ) < aR β y - 1) hPb
    linarith [hc.1]
  have hxR : aR β y + 1 / 5 ≤ xh := by rw [hxh]; linarith
  have hx2 : xh ≤ 2 := by rw [hxh]; linarith
  have hxh0 : 0 ≤ xh := by linarith [F.hR1]
  -- the change of variables
  have e0 : P / 2 = innerC0 + P * (xh - 1) := by rw [hxh]; field_simp; ring
  rw [e0, integral_Ioi_affine (fun η => momQ K K' β ν y P η * momF K K' β ν y P η) hP]
  have hx : ∀ ξ, momQ K K' β ν y P (innerC0 + P * (ξ - 1)) * momF K K' β ν y P (innerC0 + P * (ξ - 1))
      = 1 / (ν * P ^ 2) * asmR K K' β ν y ξ := by
    intro ξ
    have e : 1 + (innerC0 + P * (ξ - 1) - innerC0) / P = ξ := by field_simp; ring
    unfold momQ momF asmR; rw [e]; ring
  simp only [hx]
  rw [MeasureTheory.integral_const_mul]
  -- the split at `2`
  have hII : IntervalIntegrable (asmR K K' β ν y) volume xh 2 := F.intervalIntegrable_R hxh0 hx2
  rw [← intervalIntegral.integral_interval_add_Ioi' hII F.far_integrable]
  have h1 := F.hot_tail_mass hxR hx2
  obtain ⟨-, h2⟩ := F.far_mass
  have hA := F.hA
  have hPe := F.Pb_cube_exp_le
  have hPbig := F.Pb_huge
  -- `e^{-P_b/25} ≤ e^{-P_b/100}`
  have he : exp (-(Pstar y.2.2.2.1 / 25)) ≤ exp (-(Pstar y.2.2.2.1 / 100)) :=
    exp_le_exp.mpr (by linarith)
  set E := exp (-(Pstar y.2.2.2.1 / 100)) with hE
  set A := hotA β y.1 y.2.1 with hAdef
  have hA0 : 0 < A := hA.1
  have hE0 : 0 < E := exp_pos _
  have hsum : (∫ ξ in xh..2, asmR K K' β ν y ξ) + ∫ ξ in Ioi 2, asmR K K' β ν y ξ ≤
      128 * Pstar y.2.2.2.1 ^ 2 * A * E := by
    have h3 : 8 * Pstar y.2.2.2.1 ^ 2 * A * exp (-(Pstar y.2.2.2.1 / 25)) ≤
        8 * Pstar y.2.2.2.1 ^ 2 * A * E := mul_le_mul_of_nonneg_left he (by positivity)
    have h4 : 120 * Pstar y.2.2.2.1 * A * E ≤ 120 * Pstar y.2.2.2.1 ^ 2 * A * E := by
      have : Pstar y.2.2.2.1 ≤ Pstar y.2.2.2.1 ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 120 * A * E)
      linarith
    linarith
  have hfin : P ^ 2 * (P * (1 / (ν * P ^ 2) *
      ((∫ ξ in xh..2, asmR K K' β ν y ξ) + ∫ ξ in Ioi 2, asmR K K' β ν y ξ))) =
      P / ν * ((∫ ξ in xh..2, asmR K K' β ν y ξ) + ∫ ξ in Ioi 2, asmR K K' β ν y ξ) := by
    field_simp
  rw [hfin]
  have hPν : P / ν ≤ 3 * Pstar y.2.2.2.1 := by
    rw [div_le_iff₀ hν0]
    have : 3 * Pstar y.2.2.2.1 * (1 / 2) ≤ 3 * Pstar y.2.2.2.1 * ν :=
      mul_le_mul_of_nonneg_left F.hν.1 (by positivity)
    linarith
  have hS0 : 0 ≤ (∫ ξ in xh..2, asmR K K' β ν y ξ) + ∫ ξ in Ioi 2, asmR K K' β ν y ξ := by
    have := (F.far_mass).1
    have : 0 ≤ ∫ ξ in xh..2, asmR K K' β ν y ξ :=
      intervalIntegral.integral_nonneg hx2 (fun ξ hξ => F.R_nonneg (by linarith [hξ.1]))
    linarith
  calc P / ν * ((∫ ξ in xh..2, asmR K K' β ν y ξ) + ∫ ξ in Ioi 2, asmR K K' β ν y ξ)
      ≤ 3 * Pstar y.2.2.2.1 * (128 * Pstar y.2.2.2.1 ^ 2 * A * E) :=
        mul_le_mul hPν hsum hS0 (by positivity)
    _ = 384 * A * (Pstar y.2.2.2.1 ^ 3 * E) := by ring
    _ ≤ 384 * A * 1 := mul_le_mul_of_nonneg_left hPe (by positivity)
    _ ≤ 2400 / β ^ 3 := by
        have hinv : 0 ≤ (β ^ 3)⁻¹ := inv_nonneg.mpr (by have := F.hβ; positivity)
        have h6 := hA.2
        rw [div_eq_mul_inv] at h6 ⊢
        nlinarith

end ThermoBlowup
