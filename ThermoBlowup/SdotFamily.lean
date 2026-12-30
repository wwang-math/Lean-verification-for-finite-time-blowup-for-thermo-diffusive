/-
# The parameter derivative `Ṡ = (ḟ, ẇ)` in the Gaussian space (part of (H7))

For the profile at the matching zero, `|βẇ| ≤ 200(1 + |ζ|₋) ≤ 650P` on `[0, ∞)`
(`param_functions`, `|ζ|₋ ≤ |c₀| + P`), so with the fuel part of `F0_family`,
`‖Ṡ‖_{X²} ≤ ‖ḟ‖_X + ‖ẇ‖_X ≤ C(1 + a)P` in `X = L²(e^{-ax²/2}dx)` on `(0, ∞)`.
-/
import ThermoBlowup.ProfileH6

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The temperature part of `Ṡ`**: for all large `β₀`, uniformly in `ν`, `ẇ = β∂_βw` is
square integrable against `e^{-ax²/2}` on `(0, ∞)` and `‖ẇ‖_X ≤ 650√M·P`,
`M = ∫_0^∞(1 + x)⁴e^{-x²/2}`. -/
theorem Wdot_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      IntegrableOn (fun x => (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
        gw (mZero K K' β₀ ν).2.2.2.1 x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (mZero K K' β₀ ν).2.2.2.1 x) ≤ C * Pstar (mZero K K' β₀ ν).2.2.2.1 := by
  have hMi := integrableOn_poly4_gw
  set M := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM
  have hM0 : 0 ≤ M := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  have hsM := Real.sqrt_nonneg M
  refine ⟨650 * √M, by positivity, ?_⟩
  obtain ⟨βP, hP⟩ := param_functions hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max βP (max βZ βA), fun β₀ hβ₀ ν hν => ?_⟩
  have hβP : βP ≤ β₀ := le_trans (le_max_left _ _) hβ₀
  have hβZ : βZ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβA : βA ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  have hFa : ∀ β ≥ β₀, AsmFacts K K' β ν (mZero K K' β ν) := fun β hβ => by
    obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hν
    exact hA β (hβA.trans hβ) ν hν _ hy hy0
  have F := hFa β₀ le_rfl
  have ha1 : 1 ≤ (mZero K K' β₀ ν).2.2.2.1 := by linarith [F.ha]
  have hP1 : 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 := by linarith [F.hPb]
  have hc := innerC0_bounds
  set a := (mZero K K' β₀ ν).2.2.2.1 with ha
  set P := Pstar a with hPdef
  have hcont : ∀ β ≥ β₀, ContinuousOn (fun x => asmW K K' β ν (mZero K K' β ν) x) (Ioi 0) :=
    fun β hβ x hx => ((hFa β hβ).ode x (le_of_lt hx)).2.2.1.continuousAt.continuousWithinAt
  have hgw : ∀ x, gw a x ≤ gw 1 x := fun x => by
    unfold gw; apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right ha1 (sq_nonneg x)
    linarith
  have hdb : ∀ x, 0 < x →
      (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw a x ≤
        (650 * P) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    obtain ⟨wd, -, -, hwd, -, -, b1, -, -⟩ := hP β₀ hβP ν hν x hx.le
    rw [hwd.deriv]
    have b1' : |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + P * (x - 1)))) := b1
    have hm : max 0 (-(innerC0 + P * (x - 1))) ≤ 5 / 4 + P := by
      refine max_le (by linarith) ?_
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ P) hx.le
      linarith
    have hD : |β₀ * wd| ≤ 650 * P := by linarith
    have hsq : (β₀ * wd) ^ 2 ≤ (650 * P) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
    have h5 : gw a x ≤ (1 + x) ^ 4 * gw 1 x := by
      have := gw_pos 1 x
      nlinarith [hgw x]
    exact mul_le_mul hsq h5 (gw_pos a x).le (by positivity)
  have hDmeas : AEStronglyMeasurable
      (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀)
      (volume.restrict (Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) x => β₀ * ((1 / ((n : ℝ) + 1))⁻¹ *
        (asmW K K' (β₀ + 1 / ((n : ℝ) + 1)) ν (mZero K K' (β₀ + 1 / ((n : ℝ) + 1)) ν) x -
          asmW K K' β₀ ν (mZero K K' β₀ ν) x))) (fun n => ?_) ?_
    · have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h1 := hcont (β₀ + 1 / ((n : ℝ) + 1)) (by linarith)
      have h0 := hcont β₀ le_rfl
      exact (continuousOn_const.mul (continuousOn_const.mul (h1.sub h0))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨wd, -, -, hwd, -, -, -, -, -⟩ := hP β₀ hβP ν hν x (le_of_lt hx)
      rw [hwd.deriv]
      have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n => by
            simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
      have h := (hwd.tendsto_slope_zero.comp hseq).const_mul β₀
      refine h.congr fun n => ?_
      simp only [Function.comp, smul_eq_mul]
  have hDmeas2 : AEStronglyMeasurable
      (fun x => (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw a x)
      (volume.restrict (Ioi 0)) :=
    (hDmeas.pow 2).mul ((continuous_gw a).aestronglyMeasurable)
  have hI : IntegrableOn
      (fun x => (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw a x)
      (Ioi 0) := by
    refine Integrable.mono' (hMi.const_mul ((650 * P) ^ 2)) hDmeas2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact hdb x hx
  refine ⟨hI, ?_⟩
  have hJ : ∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
      gw a x ≤ (650 * P) ^ 2 * M := by
    calc _ ≤ ∫ x in Ioi 0, (650 * P) ^ 2 * ((1 + x) ^ 4 * gw 1 x) :=
          setIntegral_mono_on hI (hMi.const_mul _) measurableSet_Ioi hdb
      _ = (650 * P) ^ 2 * M := integral_const_mul _ _
  calc _ ≤ √((650 * P) ^ 2 * M) := Real.sqrt_le_sqrt hJ
    _ = 650 * P * √M := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ = 650 * √M * P := by ring

end ThermoBlowup
