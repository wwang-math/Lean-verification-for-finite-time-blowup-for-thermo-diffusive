/-
  FinC5c.lean — Track C (C3 degenerate initial-slice bounds at `s₀ = s₁`)

  Proves `init_slice_T1_T3_T9_at_s0`, factored cleanly into modular helper lemmas:
  1. `init_s0_annulus_bounds`: bounds on `cutVu, cutVv, dilOp cutVu, dilOp cutVv` on
     `[Ξ₀, 2 Ξ₀]` and vanishing on `(2 Ξ₀, ∞)`.
  2. `init_s0_cold_cutV_bound`: `[0, xc]` cold bound on `|z.1 x| + |z.2 x|` via MVT + `refMu_le_exp_nu`.
  3. `init_s0_DV_W_bounds`: global quartic `|DVu| + |DVv|`, global quadratic `|Wu| + |Wv|`,
     and `x2Norm a DVu DVv ≤ (Nadm1 + 1) √P Δ`.
  4. `init_slice_T1_T3_T9_at_s0`: full initial-slice `(T1)` (`prepFnNorm` + quartic `|DW|`),
     `(T3)` (`|W|`), and `(T9)` (`|DV|`) directly from `rc9_admissible_statement'`,
     `DynVI_2.filteredprepv6_columns_of`, and `DynVI_3.filteredprepv6_pinned_core`.
-/

import ThermoBlowup.FinC5b

namespace ThermoBlowup.Dyn.Final.C

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final

/-! ### Helper 1: Annulus `[Ξ₀, 2 Ξ₀]` and far-field `(2 Ξ₀, ∞)` bounds at `s₀` -/

private lemma init_s0_annulus_bounds {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hρ : 2 ≤ ρ)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin)
    (hχ : IsPhysCutoff C.R χ)
    {S₁ : ℝ} (hS₁0 : 0 ≤ S₁) (hSχ1 : ∀ r, |deriv χ r| ≤ S₁)
    {β₀ K₀ : ℝ} (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ)
    {cB cM0 Δ : ℝ} (hcB0 : 0 < cB) (hcM0 : 0 < cM0) (hΔ0 : 0 < Δ)
    (hβ_gt2 : 2 ≤ β₀) (hK0_pos : 0 < K₀) (hlogβ25 : 25 ≤ Real.log β₀)
    (hCF : ColdFacts canonK canonK' ν 10 β₀)
    (Fasm : AsmFacts canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν))
    (hhot_prof : ∃ α_h ≤ (1 / 4 : ℝ), ∀ x ≥ aR β₀ (mZero canonK canonK' β₀ ν) +
        20 * (C.H + 3) * Real.log (refP ν β₀) / refP ν β₀,
        asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x ≤
          refP ν β₀ ^ (-(C.H + 3)) * (1 + x) ^ α_h ∧
        |x * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| ≤
          5 * refP ν β₀ * asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x ∧
        |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| ≤ 3)
    (hSteady : SteadyProfile (refA ν β₀) (refMu ν β₀) ν
      (asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν))
      (asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν))
      (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν))
      (asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν)))
    (hFar_W : ∀ x ≥ 2, |profW ν β₀ x - calW β₀| ≤ 2 * Real.log x + 60)
    (hb_6M : 6 / cM0 + 1 ≤ β₀) (hb_2RS : 2 * C.R * S₁ + 1 ≤ β₀)
    (hb_2logR : 2 * |Real.log (2 * C.R)| / cB ≤ β₀)
    (hΔ_lo : cM0 * β₀ ^ (-1 : ℝ) ≤ Δ)
    (hh0_le1 : |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1)
    (hB_lo : cB * β₀ ^ pExp ρ ≤ (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).B ρ)
    (hXi_ge_Xc : C.Xc + 4 ≤ (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R)
    (hXi_div : ((4 * C.R * S₁ + 6) * (16 * (ρ : ℝ) * (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).B ρ + 200) + 100) ≤
        (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R * Δ)
    (hkpK : 4 * (C.K * Real.log (refP ν β₀) + |innerC0|) ≤ refP ν β₀)
    {F T : ℝ → ℝ → ℝ} {ys : ChartState}
    (hys_lam : ys.lam ρ = (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).lam ρ)
    (hrawZu_eq : ∀ x ≥ 0, ys.rawZu ν ρ F x =
      χ ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).lam ρ * x) * (familyZ Φ.PF C β₀ hβ₀ α).1 x +
      (χ ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).lam ρ * x) - 1) * profF ν β₀ x)
    (hrawZv_eq : ∀ x ≥ 0, ys.rawZv ν ρ T x =
      χ ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).lam ρ * x) * (familyZ Φ.PF C β₀ hβ₀ α).2 x +
      (χ ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).lam ρ * x) - 1) *
        ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).q * (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Theta ρ +
          (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).yh ν x))
    (hz1_zero : ∀ t > C.Xc + 1, (familyZ Φ.PF C β₀ hβ₀ α).1 t = 0)
    (hz2_zero : ∀ t ≥ C.Xc + 1, (familyZ Φ.PF C β₀ hβ₀ α).2 t = 0) :
    let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
    let P := refP ν β₀
    (∀ x ∈ Icc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R),
      |ys.cutVu ν ρ χ F x| ≤ Δ * (1 + x) ∧
      |ys.cutVv ν ρ χ T x| ≤ Δ * (1 + x) ∧
      |dilOp (ys.cutVu ν ρ χ F) x| ≤ P ^ (-C.H) * P * Δ * (1 + x) ∧
      |dilOp (ys.cutVv ν ρ χ T) x| ≤ P * Δ * (1 + x)) ∧
    (∀ x > 2 * y₀.Xi ρ C.R,
      ys.cutVu ν ρ χ F x = 0 ∧ ys.cutVv ν ρ χ T x = 0 ∧
      dilOp (ys.cutVu ν ρ χ F) x = 0 ∧ dilOp (ys.cutVv ν ρ χ T) x = 0) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hR0 : 0 < C.R := C.hR_pos
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  set y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  set P := refP ν β₀
  set B := y₀.B ρ
  set Cchi : ℝ := 4 * C.R * S₁ + 6
  have hβ0_pos : 0 < β₀ := by linarith only [hβ_gt2]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hPβ : β₀ ≤ P := hCF.hPβ
  have hlogP_ge10 : 10 ≤ Real.log P := by
    have hl := Real.log_le_log hβ0_pos hPβ; linarith only [hl, hlogβ25]
  have hlam0 : 0 < y₀.lam ρ := Real.exp_pos _
  have hB0 : 0 < B := lt_of_lt_of_le (mul_pos hcB0 (Real.rpow_pos_of_pos hβ0_pos _)) hB_lo
  have hXi_ge9 : 9 ≤ y₀.Xi ρ C.R := by linarith only [hXi_ge_Xc, C.five_lt_Xc]
  have hPΔ0 : 0 < P * Δ := mul_pos hP0 hΔ0
  obtain ⟨α_h, hαh_le, hhp_all⟩ := hhot_prof
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx_gt_Xc : C.Xc + 1 < x := by linarith only [hx.1, hXi_ge_Xc]
    have hx2 : 2 ≤ x := by linarith only [hx.1, hXi_ge9]
    have hx0 : 0 < x := by linarith only [hx2]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have hz_ev : ys.cutVu ν ρ χ F =ᶠ[𝓝 x]
        (fun t => χ (y₀.lam ρ * t) * (χ (y₀.lam ρ * t) - 1) * profF ν β₀ t) ∧
      ys.cutVv ν ρ χ T =ᶠ[𝓝 x]
        (fun t => χ (y₀.lam ρ * t) * (χ (y₀.lam ρ * t) - 1) * (y₀.q * y₀.Theta ρ + y₀.yh ν t)) := by
      have hmem : Ioi (C.Xc + 1) ∈ 𝓝 x := Ioi_mem_nhds hx_gt_Xc
      refine ⟨Filter.eventually_of_mem hmem fun t ht => ?_, Filter.eventually_of_mem hmem fun t ht => ?_⟩
      · have ht' : C.Xc + 1 < t := ht
        have ht0 : 0 ≤ t := by linarith only [ht', C.five_lt_Xc]
        unfold ChartState.cutVu; rw [hys_lam, hrawZu_eq t ht0, hz1_zero t ht']; ring
      · have ht' : C.Xc + 1 < t := ht
        have ht0 : 0 ≤ t := by linarith only [ht', C.five_lt_Xc]
        unfold ChartState.cutVv; rw [hys_lam, hrawZv_eq t ht0, hz2_zero t ht'.le]; ring
    have hχ_01 : 0 ≤ χ (y₀.lam ρ * x) ∧ χ (y₀.lam ρ * x) ≤ 1 := hχ.2.2.1 _
    have hχprod_le1 : |χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hχ_01.1]
      have hsub : |χ (y₀.lam ρ * x) - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hχ_01.1], by linarith only [hχ_01.2]⟩
      nlinarith only [hχ_01.1, hχ_01.2, hsub]
    have hd_χ : HasDerivAt (fun t => χ (y₀.lam ρ * t)) (deriv χ (y₀.lam ρ * x) * y₀.lam ρ) x := by
      have h1 := (hχ.1.of_le (by simp)).differentiable one_ne_zero (y₀.lam ρ * x)
      exact (h1.hasDerivAt.comp x ((hasDerivAt_id x).const_mul (y₀.lam ρ))).congr_deriv (by ring)
    have hd_χprod : HasDerivAt (fun t => χ (y₀.lam ρ * t) * (χ (y₀.lam ρ * t) - 1))
        ((2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ) x :=
      (hd_χ.mul (hd_χ.sub_const 1)).congr_deriv (by ring)
    have hlamx_le : y₀.lam ρ * x ≤ 2 * C.R := by
      have := mul_le_mul_of_nonneg_left hx.2 hlam0.le
      have heq : y₀.lam ρ * (2 * y₀.Xi ρ C.R) = 2 * C.R := by unfold ChartState.Xi; field_simp [hlam0.ne']
      linarith only [this, heq]
    have hxd_χprod : x * |(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ| ≤ 2 * C.R * S₁ := by
      have h2χ : |2 * χ (y₀.lam ρ * x) - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hχ_01.1], by linarith only [hχ_01.2]⟩
      have hdχ : |deriv χ (y₀.lam ρ * x)| ≤ S₁ := hSχ1 _
      rw [abs_mul, abs_mul, abs_of_pos hlam0]
      have h1 : |2 * χ (y₀.lam ρ * x) - 1| * |deriv χ (y₀.lam ρ * x)| ≤ S₁ := by
        calc |2 * χ (y₀.lam ρ * x) - 1| * |deriv χ (y₀.lam ρ * x)|
            ≤ 1 * S₁ := mul_le_mul h2χ hdχ (abs_nonneg _) zero_le_one
          _ = S₁ := one_mul S₁
      calc x * (|2 * χ (y₀.lam ρ * x) - 1| * |deriv χ (y₀.lam ρ * x)| * y₀.lam ρ)
          = (y₀.lam ρ * x) * (|2 * χ (y₀.lam ρ * x) - 1| * |deriv χ (y₀.lam ρ * x)|) := by ring
        _ ≤ (2 * C.R) * S₁ := mul_le_mul hlamx_le h1 (by positivity) (by positivity)
        _ = 2 * C.R * S₁ := by ring
    have hx_ge_hp : aR β₀ (mZero canonK canonK' β₀ ν) + 20 * (C.H + 3) * Real.log P / P ≤ x := by
      have hR2 : aR β₀ (mZero canonK canonK' β₀ ν) < 2 := Fasm.hR2
      have hKin_big : 20 * (C.H + 3) * Real.log P / P ≤ 1 := by
        have h1 : 20 * (C.H + 3) ≤ C.K := by
          have : C.Kin < C.K := by
            have := abs_nonneg innerC0; linarith only [C.hM_gt_Kin, C.hK_ge_M, C.hM_pos, this]
          linarith only [hKin, this, C.hH]
        have h2 : 20 * (C.H + 3) * Real.log P ≤ C.K * Real.log P :=
          mul_le_mul_of_nonneg_right h1 (by linarith only [hlogP_ge10])
        have hCK_pos : 0 < C.K := by linarith only [C.hKf, C.hK_ge_Kf]
        have hKlog_nn : 0 ≤ C.K * Real.log P := mul_nonneg hCK_pos.le (by linarith only [hlogP_ge10])
        rw [div_le_one hP0]; linarith only [h2, hkpK, hKlog_nn, abs_nonneg innerC0]
      linarith only [hR2, hKin_big, hx.1, hXi_ge9]
    have hhp_x := hhp_all x hx_ge_hp
    have hf_pos : 0 < profF ν β₀ x := by unfold profF; rw [abs_of_pos hx0]; exact Fasm.fpos x hx0.le
    have hf_le : profF ν β₀ x ≤ P ^ (-(C.H + 3)) * (1 + x) ^ (1 / 4 : ℝ) := by
      have h1 : profF ν β₀ x = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
        unfold profF; rw [abs_of_pos hx0]
      rw [h1]
      exact hhp_x.1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1x hαh_le) (Real.rpow_nonneg hP0.le _))
    have hd_profF : HasDerivAt (profF ν β₀) (asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) x := by
      have h1 := (steady_even hSteady hν0 x).1
      have heq : profF' ν β₀ x = asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
        unfold profF'; simp only [hx0.le, ↓reduceIte]
      exact h1.congr_deriv heq
    have hd_profW : HasDerivAt (profW ν β₀) (asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) x := by
      have h1 := (steady_even hSteady hν0 x).2.2.1
      have heq : profW' ν β₀ x = asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
        unfold profW'; simp only [hx0.le, ↓reduceIte]
      exact h1.congr_deriv heq
    have hP_sm : 6 * P ^ (-(C.H + 2)) ≤ P ^ (-C.H) * P * Δ := by
      have h6le : 6 ≤ P ^ (3 : ℝ) * (cM0 * β₀ ^ (-1 : ℝ)) := by
        have hP3' : β₀ ^ (3 : ℝ) ≤ P ^ (3 : ℝ) := Real.rpow_le_rpow hβ0_pos.le hPβ (by norm_num)
        have hβ2' : β₀ ^ (3 : ℝ) * β₀ ^ (-1 : ℝ) = β₀ ^ (2 : ℝ) := by
          rw [← Real.rpow_add hβ0_pos]; congr 1; norm_num
        have hβ1' : β₀ ≤ β₀ ^ (2 : ℝ) := Real.self_le_rpow_of_one_le (by linarith only [hβ_gt2]) (by norm_num)
        have h6b : 6 ≤ cM0 * β₀ := by
          have : 6 / cM0 ≤ β₀ := by linarith only [hb_6M]
          rw [div_le_iff₀ hcM0] at this; linarith only [this]
        calc (6 : ℝ) ≤ cM0 * β₀ := h6b
          _ ≤ cM0 * β₀ ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hβ1' hcM0.le
          _ = β₀ ^ (3 : ℝ) * (cM0 * β₀ ^ (-1 : ℝ)) := by rw [← hβ2']; ring
          _ ≤ P ^ (3 : ℝ) * (cM0 * β₀ ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_right hP3' (by positivity)
      have h6Δ : 6 ≤ P ^ (3 : ℝ) * Δ := h6le.trans (mul_le_mul_of_nonneg_left hΔ_lo (by positivity))
      have hmul := mul_le_mul_of_nonneg_left h6Δ (Real.rpow_nonneg hP0.le (-(C.H + 2)))
      have heq : P ^ (-(C.H + 2)) * (P ^ (3 : ℝ) * Δ) = P ^ (-C.H) * P * Δ := by
        calc P ^ (-(C.H + 2)) * (P ^ (3 : ℝ) * Δ)
            = (P ^ (-(C.H + 2)) * P ^ (3 : ℝ)) * Δ := by ring
          _ = P ^ (-(C.H + 2) + 3) * Δ := by rw [← Real.rpow_add hP0]
          _ = P ^ (-C.H + 1) * Δ := by congr 2; ring
          _ = (P ^ (-C.H) * P ^ (1 : ℝ)) * Δ := by rw [Real.rpow_add hP0]
          _ = P ^ (-C.H) * P * Δ := by rw [Real.rpow_one]
      linarith only [hmul, heq]
    have h1x_14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
        _ = 1 + x := Real.rpow_one _
    have hcu_bd : |ys.cutVu ν ρ χ F x| ≤ Δ * (1 + x) := by
      rw [hz_ev.1.eq_of_nhds, abs_mul, abs_of_pos hf_pos]
      have h1 : |χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| * profF ν β₀ x ≤
          P ^ (-(C.H + 3)) * (1 + x) :=
        (mul_le_mul hχprod_le1 (hf_le.trans (mul_le_mul_of_nonneg_left h1x_14 (Real.rpow_nonneg hP0.le _)))
          hf_pos.le zero_le_one).trans_eq (one_mul _)
      have hPH_le : P ^ (-(C.H + 3)) ≤ Δ := by
        have h2' : P ^ (-(C.H + 3)) = P ^ (-(C.H + 2)) * P⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hP0]; congr 1; ring
        rw [h2']
        have h3' := mul_le_mul_of_nonneg_right hP_sm (inv_nonneg.mpr hP0.le)
        have h4' : P ^ (-C.H) * P * Δ * P⁻¹ = P ^ (-C.H) * Δ := by field_simp [hP0.ne']
        have h5' : P ^ (-C.H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hH])
        have h6' : P ^ (-C.H) * Δ ≤ Δ := by nlinarith only [h5', hΔ0]
        nlinarith only [h3', h4', h6', Real.rpow_nonneg hP0.le (-(C.H + 2)), inv_nonneg.mpr hP0.le]
      exact h1.trans (mul_le_mul_of_nonneg_right hPH_le (by linarith only [h1x]))
    have hDVu_bd : |dilOp (ys.cutVu ν ρ χ F) x| ≤ P ^ (-C.H) * P * Δ * (1 + x) := by
      have hd_prod := (hd_χprod.mul hd_profF).congr_of_eventuallyEq hz_ev.1
      unfold dilOp; rw [abs_neg, hd_prod.deriv, abs_mul, abs_of_pos hx0]
      have htri := abs_add_le
        (((2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ) * profF ν β₀ x)
        ((χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)) * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x)
      rw [abs_mul _ (profF ν β₀ x), abs_mul _ (asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x),
        abs_of_pos hf_pos] at htri
      have h2RS_le_P : 2 * C.R * S₁ ≤ P := by linarith only [hb_2RS, hPβ]
      have hterm1 : x * (|(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ| * profF ν β₀ x) ≤
          P * profF ν β₀ x := by
        have h1 : x * (|(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ| * profF ν β₀ x) =
            (x * |(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ|) * profF ν β₀ x := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_right (hxd_χprod.trans h2RS_le_P) hf_pos.le
      have hterm2 : x * (|χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| *
          |asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x|) ≤ 5 * P * profF ν β₀ x := by
        have h1 : x * (|χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| *
            |asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x|) =
            |χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| *
            |x * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| := by
          rw [abs_mul x, abs_of_pos hx0]; ring
        rw [h1]
        have hf_eq : asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x = profF ν β₀ x := by
          unfold profF; rw [abs_of_pos hx0]
        have h2 := hhp_x.2.1; rw [hf_eq] at h2
        exact (mul_le_mul hχprod_le1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hsum : x * |(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ * profF ν β₀ x +
          χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1) * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| ≤
          6 * P * profF ν β₀ x := by
        have hmul := mul_le_mul_of_nonneg_left htri hx0.le
        linarith only [hmul, hterm1, hterm2]
      have hPP : P * P ^ (-(C.H + 3)) = P ^ (-(C.H + 2)) := by
        calc P * P ^ (-(C.H + 3)) = P ^ (1 : ℝ) * P ^ (-(C.H + 3)) := by rw [Real.rpow_one]
          _ = P ^ (1 + -(C.H + 3)) := (Real.rpow_add hP0 _ _).symm
          _ = P ^ (-(C.H + 2)) := by congr 1; ring
      calc x * |(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ * profF ν β₀ x +
            χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1) * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x|
          ≤ 6 * P * profF ν β₀ x := hsum
        _ ≤ 6 * P * (P ^ (-(C.H + 3)) * (1 + x)) :=
            mul_le_mul_of_nonneg_left (hf_le.trans (mul_le_mul_of_nonneg_left h1x_14 (Real.rpow_nonneg hP0.le _))) (by positivity)
        _ = 6 * (P * P ^ (-(C.H + 3))) * (1 + x) := by ring
        _ = 6 * P ^ (-(C.H + 2)) * (1 + x) := by rw [hPP]
        _ ≤ (P ^ (-C.H) * P * Δ) * (1 + x) := mul_le_mul_of_nonneg_right hP_sm (by linarith only [h1x])
        _ = P ^ (-C.H) * P * Δ * (1 + x) := by ring
    have hqTh_eq : y₀.q * y₀.Theta ρ = (ρ : ℝ) * B := by
      dsimp only [y₀, B, initStateOfAlpha]; unfold ChartState.q ChartState.Theta ChartState.B chartB; dsimp only
      have hbase_pos : 0 < β₀ / ((ρ : ℝ) * K₀) := by positivity
      have hexp : 1 + 1 / ((ρ : ℝ) - 1) = pExp ρ := by
        unfold pExp; field_simp [(show (ρ : ℝ) - 1 ≠ 0 by linarith only [hρ2])]; ring
      calc β₀ / K₀ * (β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1))
          = (ρ : ℝ) * ((β₀ / ((ρ : ℝ) * K₀)) ^ (1 : ℝ) * (β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1))) := by
            rw [Real.rpow_one]; field_simp [hρ0.ne', hK0_pos.ne']
        _ = (ρ : ℝ) * (β₀ / ((ρ : ℝ) * K₀)) ^ (1 + 1 / ((ρ : ℝ) - 1)) := by rw [← Real.rpow_add hbase_pos]
        _ = (ρ : ℝ) * (β₀ / ((ρ : ℝ) * K₀)) ^ pExp ρ := by rw [hexp]
    have hqTh_yh : |y₀.q * y₀.Theta ρ + y₀.yh ν x| ≤ 16 * (ρ : ℝ) * B + 200 := by
      have hlogx : Real.log x ≤ Real.log (2 * y₀.Xi ρ C.R) := Real.log_le_log hx0 hx.2
      have hlog2Xi : Real.log (2 * y₀.Xi ρ C.R) = Real.log (2 * C.R) + (B - calW β₀) / 2 - familyH0 Φ.PF β₀ hβ₀ α := by
        change Real.log (2 * (C.R / Real.exp ((calW β₀ - B) / 2 + familyH0 Φ.PF β₀ hβ₀ α))) = _
        have heq : 2 * (C.R / Real.exp ((calW β₀ - B) / 2 + familyH0 Φ.PF β₀ hβ₀ α)) =
            (2 * C.R) / Real.exp ((calW β₀ - B) / 2 + familyH0 Φ.PF β₀ hβ₀ α) := by ring
        rw [heq, Real.log_div (mul_ne_zero two_ne_zero hR0.ne') (Real.exp_pos _).ne', Real.log_exp]; ring
      have hll_nn : 0 ≤ Real.log (Real.log β₀) := Real.log_nonneg (by linarith only [hlogβ25])
      have hcalW0 : 0 ≤ calW β₀ := by unfold calW; linarith only [hll_nn, hlogβ25]
      have h2logR_le_B : 2 * |Real.log (2 * C.R)| ≤ B := by
        rw [div_le_iff₀ hcB0] at hb_2logR
        have hβp : β₀ ≤ β₀ ^ pExp ρ := Real.self_le_rpow_of_one_le (by linarith only [hβ_gt2]) hp1.le
        nlinarith only [hb_2logR, hβp, hB_lo, hcB0]
      have hW_far := hFar_W x hx2
      have hyh_bd : |y₀.yh ν x| ≤ 2 * B + 64 := by
        have hyh_eq : y₀.yh ν x = (profW ν β₀ x - calW β₀) - 2 * familyH0 Φ.PF β₀ hβ₀ α := by
          dsimp only [y₀, initStateOfAlpha]; unfold ChartState.yh ChartState.Wh; dsimp only; ring
        rw [hyh_eq]
        have h1 := abs_sub (profW ν β₀ x - calW β₀) (2 * familyH0 Φ.PF β₀ hβ₀ α)
        rw [abs_mul, abs_two] at h1
        linarith only [h1, hW_far, hlogx, hlog2Xi, hcalW0, h2logR_le_B,
          le_abs_self (Real.log (2 * C.R)), (abs_le.mp hh0_le1).1, (abs_le.mp hh0_le1).2, hh0_le1]
      rw [hqTh_eq]
      have htri := abs_add_le ((ρ : ℝ) * B) (y₀.yh ν x)
      rw [abs_of_pos (mul_pos hρ0 hB0)] at htri
      nlinarith only [htri, hyh_bd, hρ2, hB0]
    have hcv_bd : |ys.cutVv ν ρ χ T x| ≤ Δ * (1 + x) := by
      rw [hz_ev.2.eq_of_nhds, abs_mul]
      have h1 : |χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| * |y₀.q * y₀.Theta ρ + y₀.yh ν x| ≤
          16 * (ρ : ℝ) * B + 200 :=
        (mul_le_mul hχprod_le1 hqTh_yh (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : 16 * (ρ : ℝ) * B + 200 ≤ Cchi * (16 * (ρ : ℝ) * B + 200) + 100 := by
        have hCchi1 : 1 ≤ Cchi := by dsimp only [Cchi]; linarith only [mul_nonneg hR0.le hS₁0]
        have hρB : 0 ≤ 16 * (ρ : ℝ) * B := by positivity
        nlinarith only [hCchi1, hρB]
      nlinarith only [h1, h2, hXi_div, hx.1, hΔ0]
    have hDVv_bd : |dilOp (ys.cutVv ν ρ χ T) x| ≤ P * Δ * (1 + x) := by
      have hd_yh : HasDerivAt (fun t => y₀.q * y₀.Theta ρ + y₀.yh ν t)
          (asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) x := by
        have h : HasDerivAt (y₀.yh ν) (asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) x :=
          hd_profW.sub_const _
        exact h.const_add _
      have hd_prod := (hd_χprod.mul hd_yh).congr_of_eventuallyEq hz_ev.2
      unfold dilOp; rw [abs_neg, hd_prod.deriv, abs_mul, abs_of_pos hx0]
      have htri := abs_add_le
        (((2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ) * (y₀.q * y₀.Theta ρ + y₀.yh ν x))
        ((χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)) * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x)
      rw [abs_mul _ (y₀.q * y₀.Theta ρ + y₀.yh ν x),
        abs_mul _ (asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x)] at htri
      have hterm1 : x * (|(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ| *
          |y₀.q * y₀.Theta ρ + y₀.yh ν x|) ≤ (2 * C.R * S₁) * (16 * (ρ : ℝ) * B + 200) := by
        have h1 : x * (|(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ| *
            |y₀.q * y₀.Theta ρ + y₀.yh ν x|) =
            (x * |(2 * χ (y₀.lam ρ * x) - 1) * deriv χ (y₀.lam ρ * x) * y₀.lam ρ|) *
            |y₀.q * y₀.Theta ρ + y₀.yh ν x| := by ring
        rw [h1]; exact mul_le_mul hxd_χprod hqTh_yh (abs_nonneg _) (by positivity)
      have hterm2 : x * (|χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| *
          |asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x|) ≤ 3 := by
        have h1 : x * (|χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| *
            |asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x|) =
            |χ (y₀.lam ρ * x) * (χ (y₀.lam ρ * x) - 1)| *
            |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| := by
          rw [abs_mul x, abs_of_pos hx0]; ring
        rw [h1]
        exact (mul_le_mul hχprod_le1 hhp_x.2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hmul := mul_le_mul_of_nonneg_left htri hx0.le
      have h2leC : 2 * C.R * S₁ ≤ Cchi := by dsimp only [Cchi]; linarith only [mul_nonneg hR0.le hS₁0]
      have hρB : 0 ≤ 16 * (ρ : ℝ) * B := by positivity
      have hsum : (2 * C.R * S₁) * (16 * (ρ : ℝ) * B + 200) + 3 ≤ Cchi * (16 * (ρ : ℝ) * B + 200) + 100 := by
        nlinarith only [h2leC, hρB]
      have hΔx : Δ * (1 + x) ≤ P * Δ * (1 + x) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hP1, hΔ0]) (by linarith only [h1x])
      have hXi_xΔ : y₀.Xi ρ C.R * Δ ≤ Δ * (1 + x) := by nlinarith only [hx.1, hΔ0]
      linarith only [hmul, hterm1, hterm2, hsum, hXi_div, hXi_xΔ, hΔx]
    exact ⟨hcu_bd, hcv_bd, hDVu_bd, hDVv_bd⟩
  · intro x hx
    have hmem : Ioi (2 * y₀.Xi ρ C.R) ∈ 𝓝 x := Ioi_mem_nhds hx
    have hχz : ∀ t ∈ Ioi (2 * y₀.Xi ρ C.R), χ (y₀.lam ρ * t) = 0 := fun t ht => by
      have ht' : 2 * y₀.Xi ρ C.R < t := ht
      have ht0 : 0 < t := by linarith only [ht', hXi_ge9]
      have hgt : 2 * C.R ≤ y₀.lam ρ * t := by
        have h1 : y₀.lam ρ * (2 * y₀.Xi ρ C.R) = 2 * C.R := by unfold ChartState.Xi; field_simp [hlam0.ne']
        nlinarith only [ht', h1, hlam0]
      exact hχ.2.2.2.2 _ (by rw [abs_of_pos (mul_pos hlam0 ht0)]; exact hgt)
    have hevU : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem hmem fun t ht => by unfold ChartState.cutVu; rw [hys_lam, hχz t ht, zero_mul]; rfl
    have hevV : ys.cutVv ν ρ χ T =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem hmem fun t ht => by unfold ChartState.cutVv; rw [hys_lam, hχz t ht, zero_mul]; rfl
    refine ⟨hevU.eq_of_nhds, hevV.eq_of_nhds, ?_, ?_⟩
    · unfold dilOp; rw [hevU.deriv_eq]; simp
    · unfold dilOp; rw [hevV.deriv_eq]; simp

/-! ### Helper 2: Cold `[0, xc]` bound on `|z.1 x| + |z.2 x|` at `s₀` -/

private lemma init_s0_cold_z_bound {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData}
    (hν1 : 1 / 2 ≤ ν)
    {β₀ K₀ : ℝ} (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ)
    {epsStar Δ : ℝ} (hEps_nn : 0 ≤ epsStar) (hΔ0 : 0 < Δ)
    (hCF : ColdFacts canonK canonK' ν 10 β₀)
    (hμ_exp : refMu ν β₀ ≤ 10 ^ 6 * refA ν β₀ ^ 6 * Real.exp (-(refA ν β₀ / (2 * ν))))
    (hXi_ge9 : 9 ≤ (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R)
    (hxc_pos : 0 < cutPoint (-C.K) (refP ν β₀))
    (hxc_lt1 : cutPoint (-C.K) (refP ν β₀) < 1)
    {F : ℝ → ℝ → ℝ} {ys : ChartState}
    (hraw_diff : Differentiable ℝ (ys.rawZu ν ρ F))
    (hraw_even : ∀ r, ys.rawZu ν ρ F (-r) = ys.rawZu ν ρ F r)
    (hrawZu_eq : ∀ x ∈ Icc 0 ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R),
      ys.rawZu ν ρ F x = (familyZ Φ.PF C β₀ hβ₀ α).1 x)
    (hAdm_cold : ∀ x ∈ Icc 0 (cutPoint (-C.K) (refP ν β₀)),
      |(familyZ Φ.PF C β₀ hβ₀ α).2 x| ≤ epsStar * Δ * (1 + refDepth ν β₀ x) ∧
      gwNu (refA ν β₀) ν x * |deriv (familyZ Φ.PF C β₀ hβ₀ α).1 x| ≤ epsStar * refMu ν β₀ * refP ν β₀ * Δ)
    (hz1_xc : |(familyZ Φ.PF C β₀ hβ₀ α).1 (cutPoint (-C.K) (refP ν β₀))| ≤ epsStar * Δ)
    {x : ℝ} (hx0 : 0 ≤ x) (hle_xc : x ≤ cutPoint (-C.K) (refP ν β₀)) :
    |(familyZ Φ.PF C β₀ hβ₀ α).1 x| + |(familyZ Φ.PF C β₀ hβ₀ α).2 x| ≤
      (3 + 10 ^ 6 * refA ν β₀ ^ 6) * epsStar * refP ν β₀ * Δ := by
  have hν0 : 0 < ν := by linarith only [hν1]
  set a := refA ν β₀
  set P := refP ν β₀
  set μ := refMu ν β₀
  set xc := cutPoint (-C.K) P
  set y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  set z := familyZ Φ.PF C β₀ hβ₀ α
  have ha50 : 50000 ≤ a := hCF.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hcold := hAdm_cold x ⟨hx0, hle_xc⟩
  have hd_le : refDepth ν β₀ x ≤ P + 10 := by
    rw [DynCold.refDepth_eq]
    have hsh := (hCF.hshape x (by rw [abs_of_nonneg hx0]; linarith only [hle_xc, hxc_lt1])).2
    have hdep := hCF.hdepth0 x ⟨hx0, by linarith only [hle_xc, hxc_lt1]⟩
    rw [abs_of_nonneg hx0] at hsh
    change refWmax canonK canonK' ν β₀ - refW canonK canonK' ν β₀ x ≤ P + 10
    change depth (famA canonK canonK' ν β₀) 1 x ≤ P at hdep
    linarith only [hsh, hdep]
  have hz2_bd : |z.2 x| ≤ 2 * epsStar * P * Δ := by
    have h1 : 1 + refDepth ν β₀ x ≤ 2 * P := by linarith only [hd_le, hP8]
    calc |z.2 x| ≤ epsStar * Δ * (1 + refDepth ν β₀ x) := hcold.1
      _ ≤ epsStar * Δ * (2 * P) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hEps_nn hΔ0.le)
      _ = 2 * epsStar * P * Δ := by ring
  have hderiv_pos : ∀ t ∈ Ioc 0 xc, |deriv (ys.rawZu ν ρ F) t| ≤ 10 ^ 6 * a ^ 6 * epsStar * P * Δ := by
    intro t ht
    have hev_raw : ys.rawZu ν ρ F =ᶠ[𝓝 t] z.1 := by
      filter_upwards [Ioo_mem_nhds ht.1 (show t < y₀.Xi ρ C.R by linarith only [ht.2, hxc_lt1, hXi_ge9])] with r hr
      exact hrawZu_eq r (Ioo_subset_Icc_self hr)
    rw [hev_raw.deriv_eq]
    have h1 := (hAdm_cold t ⟨ht.1.le, ht.2⟩).2
    have hgw_ge : Real.exp (-(a / (2 * ν))) ≤ gwNu a ν t := by
      unfold gwNu; apply Real.exp_le_exp.mpr
      have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht.2, hxc_lt1]
      have : a * t ^ 2 ≤ a * 1 := mul_le_mul_of_nonneg_left ht2 ha0.le
      have h2ν : 0 < 2 * ν := by linarith only [hν0]
      have hdiv := div_le_div_of_nonneg_right this h2ν.le
      linarith only [hdiv, show -(a / ν * t ^ 2) / 2 = -(a * t ^ 2 / (2 * ν)) by ring,
        show a * 1 / (2 * ν) = a / (2 * ν) by ring]
    have hle_div : |deriv z.1 t| ≤ epsStar * μ * P * Δ / Real.exp (-(a / (2 * ν))) := by
      have hgw0 : 0 < gwNu a ν t := Real.exp_pos _
      have h2 : |deriv z.1 t| ≤ epsStar * μ * P * Δ / gwNu a ν t :=
        (le_div_iff₀ hgw0).mpr (by rw [mul_comm]; exact h1)
      have hμ0 : 0 ≤ μ := hCF.hmu.le
      exact h2.trans (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hgw_ge)
    calc |deriv z.1 t| ≤ epsStar * μ * P * Δ / Real.exp (-(a / (2 * ν))) := hle_div
      _ ≤ epsStar * (10 ^ 6 * a ^ 6 * Real.exp (-(a / (2 * ν)))) * P * Δ / Real.exp (-(a / (2 * ν))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hμ_exp hEps_nn) hP0.le) hΔ0.le) (Real.exp_pos _).le
      _ = 10 ^ 6 * a ^ 6 * epsStar * P * Δ := by field_simp [(Real.exp_pos _).ne']
  have hmvt : ‖ys.rawZu ν ρ F xc - ys.rawZu ν ρ F x‖ ≤
      (10 ^ 6 * a ^ 6 * epsStar * P * Δ) * ‖xc - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ys.rawZu ν ρ F) (s := Icc x xc) (C := 10 ^ 6 * a ^ 6 * epsStar * P * Δ)
      (fun t _ => (hraw_diff t).hasDerivAt.hasDerivWithinAt) ?_ (convex_Icc x xc)
      (left_mem_Icc.mpr hle_xc) (right_mem_Icc.mpr hle_xc)
    intro t ht
    rw [Real.norm_eq_abs]
    rcases (hx0.trans ht.1).eq_or_lt with h0 | ht_pos
    · rw [← h0, deriv_zero_of_even hraw_even, abs_zero]; positivity
    · exact hderiv_pos t ⟨ht_pos, ht.2⟩
  have hraw_x : ys.rawZu ν ρ F x = z.1 x := hrawZu_eq x ⟨hx0, by linarith only [hle_xc, hxc_lt1, hXi_ge9]⟩
  have hraw_xc : ys.rawZu ν ρ F xc = z.1 xc := hrawZu_eq xc ⟨hxc_pos.le, by linarith only [hxc_lt1, hXi_ge9]⟩
  rw [hraw_xc, hraw_x, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_xc)] at hmvt
  have htri : |z.1 x| ≤ |z.1 xc| + |z.1 xc - z.1 x| := by
    have := abs_sub_le (z.1 x) (z.1 xc) 0; rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith only [this]
  have hlen : xc - x ≤ 1 := by linarith only [hxc_lt1, hx0]
  have hmvt' : |z.1 xc - z.1 x| ≤ 10 ^ 6 * a ^ 6 * epsStar * P * Δ :=
    hmvt.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (mul_one _))
  have h1P : epsStar * Δ ≤ epsStar * P * Δ :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hP1, hEps_nn]) hΔ0.le
  linarith only [htri, hz1_xc, hz2_bd, hmvt', h1P]

/-! ### Helper 3: `x2Norm` bound on `(DVu, DVv)` at `s₀` -/

private lemma init_s0_x2Norm_DV {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {β₀ K₀ : ℝ} (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ)
    {Nadm Nadm1 : PosPoly} {epsStar Δ : ℝ}
    (ha50 : 50000 ≤ refA ν β₀) (hP1 : 1 ≤ refP ν β₀) (hΔ0 : 0 < Δ)
    (hNadm_eps : Nadm.eval (refA ν β₀) * epsStar ≤ Nadm1.eval (refA ν β₀))
    (hXi_ge_Xc : C.Xc + 4 ≤ (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R)
    (hP_le_Xi : refP ν β₀ ≤ (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R)
    (hexp_big : 1000 * ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R + 1) ^ 6 ≤
      Real.exp ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R))
    {F T : ℝ → ℝ → ℝ} {ys : ChartState}
    (hDV_cont : Continuous (dilOp (ys.cutVu ν ρ χ F)) ∧ Continuous (dilOp (ys.cutVv ν ρ χ T)))
    (hDV_int : IntegrableOn (fun x => dilOp (ys.cutVu ν ρ χ F) x ^ 2 * gw (refA ν β₀) x) (Ioi 0) ∧
      IntegrableOn (fun x => dilOp (ys.cutVv ν ρ χ T) x ^ 2 * gw (refA ν β₀) x) (Ioi 0))
    (hcut_eq_z_ev : ∀ x ∈ Ioo 0 ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R),
      ys.cutVu ν ρ χ F =ᶠ[𝓝 x] (familyZ Φ.PF C β₀ hβ₀ α).1 ∧
      ys.cutVv ν ρ χ T =ᶠ[𝓝 x] (familyZ Φ.PF C β₀ hβ₀ α).2)
    (hz1_zero : ∀ t > C.Xc + 1, (familyZ Φ.PF C β₀ hβ₀ α).1 t = 0)
    (hz2_zero : ∀ t ≥ C.Xc + 1, (familyZ Φ.PF C β₀ hβ₀ α).2 t = 0)
    (hAdm_g1 : x2Norm (refA ν β₀)
        (fun x => (1 + x) * dilOp (familyZ Φ.PF C β₀ hβ₀ α).1 x)
        (fun x => (1 + x) * dilOp (familyZ Φ.PF C β₀ hβ₀ α).2 x) ≤
      Nadm.eval (refA ν β₀) * epsStar * √(refP ν β₀) * Δ)
    (hAnn_DV : ∀ x ∈ Icc ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R)
        (2 * (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R),
      |dilOp (ys.cutVu ν ρ χ F) x| ≤ refP ν β₀ ^ (-C.H) * refP ν β₀ * Δ * (1 + x) ∧
      |dilOp (ys.cutVv ν ρ χ T) x| ≤ refP ν β₀ * Δ * (1 + x))
    (hFar_DV : ∀ x > 2 * (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R,
      dilOp (ys.cutVu ν ρ χ F) x = 0 ∧ dilOp (ys.cutVv ν ρ χ T) x = 0) :
    x2Norm (refA ν β₀) (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) ≤
      (Nadm1.eval (refA ν β₀) + 1) * √(refP ν β₀) * Δ := by
  set a := refA ν β₀
  set P := refP ν β₀
  set y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  set z := familyZ Φ.PF C β₀ hβ₀ α
  have ha0 : 0 < a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP1]
  have hPΔ0 : 0 < P * Δ := mul_pos hP0 hΔ0
  have hXi_ge9 : 9 ≤ y₀.Xi ρ C.R := by linarith only [hXi_ge_Xc, C.five_lt_Xc]
  have hsum_int : IntegrableOn
      (fun x => (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x) (Ioi 0) := by
    have heq : (fun x => (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x) =
        fun x => dilOp (ys.cutVu ν ρ χ F) x ^ 2 * gw a x + dilOp (ys.cutVv ν ρ χ T) x ^ 2 * gw a x :=
      funext fun x => by ring
    rw [heq]; exact hDV_int.1.add hDV_int.2
  have hsplit : ∫ x in Ioi (0 : ℝ), (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x =
      (∫ x in Ioc 0 (y₀.Xi ρ C.R), (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x) +
      (∫ x in Ioi (y₀.Xi ρ C.R), (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 (y₀.Xi ρ C.R) ∪ Ioi (y₀.Xi ρ C.R) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith only [hXi_ge9])).symm
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hsum_int.mono_set Ioc_subset_Ioi_self) (hsum_int.mono_set (Ioi_subset_Ioi (by linarith only [hXi_ge9])))]
  -- Piece 1: `Ioc 0 Ξ₀` bounded by `(Nadm1 * √P * Δ)^2`
  have hI1 : ∫ x in Ioc 0 (y₀.Xi ρ C.R),
      (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x ≤
      (Nadm1.eval a * √P * Δ) ^ 2 := by
    have hIoc_eq : ∫ x in Ioc 0 (y₀.Xi ρ C.R),
        (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x =
        ∫ x in Ioo 0 (y₀.Xi ρ C.R), (dilOp z.1 x ^ 2 + dilOp z.2 x ^ 2) * gw a x := by
      rw [integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hev := hcut_eq_z_ev x hx; unfold dilOp; rw [hev.1.deriv_eq, hev.2.deriv_eq]
    rw [hIoc_eq]
    have hz_zero_gt : ∀ x > C.Xc + 1, dilOp z.1 x = 0 ∧ dilOp z.2 x = 0 := fun x hx => by
      have hmem : Ioi (C.Xc + 1) ∈ 𝓝 x := Ioi_mem_nhds hx
      have e1 : z.1 =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun t ht => hz1_zero t ht
      have e2 : z.2 =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hmem fun t ht => hz2_zero t (le_of_lt ht)
      unfold dilOp; rw [e1.deriv_eq, e2.deriv_eq]; simp
    have hgz_int : IntegrableOn
        (fun x => (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x) (Ioi 0) := by
      have hIoo_int : IntegrableOn
          (fun x => (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x) (Ioo 0 (y₀.Xi ρ C.R)) := by
        have hcongr : EqOn (fun x => (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x)
            (fun x => (((1 + x) * dilOp (ys.cutVu ν ρ χ F) x) ^ 2 + ((1 + x) * dilOp (ys.cutVv ν ρ χ T) x) ^ 2) * gw a x)
            (Ioo 0 (y₀.Xi ρ C.R)) := fun x hx => by
          dsimp only; have hev := hcut_eq_z_ev x hx; unfold dilOp; rw [hev.1.deriv_eq, hev.2.deriv_eq]
        refine (IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioo)
        refine (Continuous.continuousOn ?_).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        exact ((((continuous_const.add continuous_id).mul hDV_cont.1).pow 2).add
          (((continuous_const.add continuous_id).mul hDV_cont.2).pow 2)).mul (continuous_gw a)
      have hIci_int : IntegrableOn
          (fun x => (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x) (Ici (y₀.Xi ρ C.R)) := by
        have h0 : EqOn (fun x => (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x) 0 (Ici (y₀.Xi ρ C.R)) :=
          fun x hx => by
            have hx' : y₀.Xi ρ C.R ≤ x := hx
            obtain ⟨h1, h2⟩ := hz_zero_gt x (by linarith only [hx', hXi_ge_Xc]); simp [h1, h2]
        exact integrableOn_zero.congr_fun h0.symm measurableSet_Ici
      have hunion : Ioi (0 : ℝ) = Ioo 0 (y₀.Xi ρ C.R) ∪ Ici (y₀.Xi ρ C.R) :=
        (Ioo_union_Ici_eq_Ioi (by linarith only [hXi_ge9])).symm
      rw [hunion]; exact hIoo_int.union hIci_int
    have hIoo_le : ∫ x in Ioo 0 (y₀.Xi ρ C.R), (dilOp z.1 x ^ 2 + dilOp z.2 x ^ 2) * gw a x ≤
        ∫ x in Ioi (0 : ℝ), (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x := by
      have h1 : ∫ x in Ioo 0 (y₀.Xi ρ C.R), (dilOp z.1 x ^ 2 + dilOp z.2 x ^ 2) * gw a x ≤
          ∫ x in Ioo 0 (y₀.Xi ρ C.R), (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x := by
        refine setIntegral_mono_on ?_ (hgz_int.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun x hx => ?_
        · have hcongr : EqOn (fun x => (dilOp z.1 x ^ 2 + dilOp z.2 x ^ 2) * gw a x)
              (fun x => (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x) (Ioo 0 (y₀.Xi ρ C.R)) :=
            fun x hx => by dsimp only; have hev := hcut_eq_z_ev x hx; unfold dilOp; rw [hev.1.deriv_eq, hev.2.deriv_eq]
          exact (hsum_int.mono_set Ioo_subset_Ioi_self).congr_fun hcongr.symm measurableSet_Ioo
        · refine mul_le_mul_of_nonneg_right ?_ (gw_pos a x).le
          have h1x : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith only [hx.1])
          rw [mul_pow, mul_pow]
          nlinarith only [h1x, sq_nonneg (dilOp z.1 x), sq_nonneg (dilOp z.2 x)]
      have h2 : ∫ x in Ioo 0 (y₀.Xi ρ C.R), (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x ≤
          ∫ x in Ioi (0 : ℝ), (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x :=
        setIntegral_mono_set hgz_int (Eventually.of_forall fun x => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)
          (Eventually.of_forall Ioo_subset_Ioi_self)
      exact h1.trans h2
    have hsq_g1 : ∫ x in Ioi (0 : ℝ), (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x ≤
        (Nadm.eval a * epsStar * √P * Δ) ^ 2 := by
      have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
      rw [← Real.sq_sqrt hnn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hAdm_g1 2
    have hbd : (Nadm.eval a * epsStar * √P * Δ) ^ 2 ≤ (Nadm1.eval a * √P * Δ) ^ 2 :=
      pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans hAdm_g1)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNadm_eps (Real.sqrt_nonneg _)) hΔ0.le) 2
    exact hIoo_le.trans (hsq_g1.trans hbd)
  -- Piece 2: `Ioi Ξ₀` bounded by `P * Δ ^ 2`
  have hI2 : ∫ x in Ioi (y₀.Xi ρ C.R),
      (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x ≤ P * Δ ^ 2 := by
    have hunion : Ioi (y₀.Xi ρ C.R) = Ioc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R) ∪ Ioi (2 * y₀.Xi ρ C.R) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith only [hXi_ge9])).symm
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hsum_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith only [hXi_ge9]))))
      (hsum_int.mono_set (Ioi_subset_Ioi (by linarith only [hXi_ge9])))]
    have hzero2 : ∫ x in Ioi (2 * y₀.Xi ρ C.R),
        (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        obtain ⟨h1, h2⟩ := hFar_DV x hx; simp [h1, h2]
    rw [hzero2, add_zero]
    have hpt : ∀ x ∈ Ioc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R),
        (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x ≤
          (2 * (P * Δ) ^ 2 * (1 + 2 * y₀.Xi ρ C.R) ^ 2 * Real.exp (-(y₀.Xi ρ C.R))) := by
      intro x hx
      obtain ⟨hdu, hdv⟩ := hAnn_DV x ⟨hx.1.le, hx.2⟩
      have hPH1 : P ^ (-C.H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hH])
      have hdu' : |dilOp (ys.cutVu ν ρ χ F) x| ≤ P * Δ * (1 + 2 * y₀.Xi ρ C.R) :=
        hdu.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith only [hPH1, hP0]) hΔ0.le)
          (by linarith only [hx.2]) (by linarith only [hx.1, hXi_ge9]) hPΔ0.le)
      have hdv' : |dilOp (ys.cutVv ν ρ χ T) x| ≤ P * Δ * (1 + 2 * y₀.Xi ρ C.R) :=
        hdv.trans (mul_le_mul_of_nonneg_left (by linarith only [hx.2]) hPΔ0.le)
      have hsq_sum : dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2 ≤
          2 * (P * Δ) ^ 2 * (1 + 2 * y₀.Xi ρ C.R) ^ 2 := by
        have h1 : dilOp (ys.cutVu ν ρ χ F) x ^ 2 ≤ (P * Δ * (1 + 2 * y₀.Xi ρ C.R)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdu' 2
        have h2 : dilOp (ys.cutVv ν ρ χ T) x ^ 2 ≤ (P * Δ * (1 + 2 * y₀.Xi ρ C.R)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdv' 2
        linarith only [h1, h2, show (P * Δ * (1 + 2 * y₀.Xi ρ C.R)) ^ 2 = (P * Δ) ^ 2 * (1 + 2 * y₀.Xi ρ C.R) ^ 2 by ring]
      have hgw_le : gw a x ≤ Real.exp (-(y₀.Xi ρ C.R)) := by
        unfold gw; apply Real.exp_le_exp.mpr
        have : y₀.Xi ρ C.R ≤ x ^ 2 := by nlinarith only [hx.1, hXi_ge9]
        nlinarith only [this, ha50, hXi_ge9]
      exact (mul_le_mul hsq_sum hgw_le (gw_pos a x).le (by positivity)).trans_eq (by ring)
    have hle_const : ∫ x in Ioc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R),
        (dilOp (ys.cutVu ν ρ χ F) x ^ 2 + dilOp (ys.cutVv ν ρ χ T) x ^ 2) * gw a x ≤
        ∫ _ in Ioc (y₀.Xi ρ C.R) (2 * y₀.Xi ρ C.R),
          (2 * (P * Δ) ^ 2 * (1 + 2 * y₀.Xi ρ C.R) ^ 2 * Real.exp (-(y₀.Xi ρ C.R))) :=
      setIntegral_mono_on (hsum_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith only [hXi_ge9]))))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [hXi_ge9]), smul_eq_mul] at hle_const
    have hpoly_le : (2 * y₀.Xi ρ C.R - y₀.Xi ρ C.R) * (2 * P * (1 + 2 * y₀.Xi ρ C.R) ^ 2) ≤
        1000 * (y₀.Xi ρ C.R + 1) ^ 6 := by
      have h1 : 1 + 2 * y₀.Xi ρ C.R ≤ 2 * (y₀.Xi ρ C.R + 1) := by linarith only [hXi_ge9]
      have h2 : (1 + 2 * y₀.Xi ρ C.R) ^ 2 ≤ 4 * (y₀.Xi ρ C.R + 1) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hXi_ge9]) h1 2; linarith only [this]
      have h3 : y₀.Xi ρ C.R ≤ y₀.Xi ρ C.R + 1 := by linarith only
      have h4 : P ≤ y₀.Xi ρ C.R + 1 := by linarith only [hP_le_Xi]
      have h5 : (y₀.Xi ρ C.R + 1) ^ 4 ≤ (y₀.Xi ρ C.R + 1) ^ 6 := pow_le_pow_right₀ (by linarith only [hXi_ge9]) (by norm_num)
      have hprod : y₀.Xi ρ C.R * (2 * P * (1 + 2 * y₀.Xi ρ C.R) ^ 2) ≤ 8 * (y₀.Xi ρ C.R + 1) ^ 4 := by
        calc y₀.Xi ρ C.R * (2 * P * (1 + 2 * y₀.Xi ρ C.R) ^ 2)
            ≤ (y₀.Xi ρ C.R + 1) * (2 * (y₀.Xi ρ C.R + 1) * (4 * (y₀.Xi ρ C.R + 1) ^ 2)) := by
              apply mul_le_mul h3 _ (by positivity) (by linarith only [hXi_ge9])
              exact mul_le_mul (by linarith only [h4]) h2 (by positivity) (by linarith only [hXi_ge9])
          _ = 8 * (y₀.Xi ρ C.R + 1) ^ 4 := by ring
      rw [show 2 * y₀.Xi ρ C.R - y₀.Xi ρ C.R = y₀.Xi ρ C.R by ring]
      have h4pos : 0 ≤ (y₀.Xi ρ C.R + 1) ^ 4 := pow_nonneg (by linarith only [hXi_ge9]) 4
      linarith only [hprod, h5, h4pos]
    have hfac_le1 : (2 * y₀.Xi ρ C.R - y₀.Xi ρ C.R) * (2 * P * (1 + 2 * y₀.Xi ρ C.R) ^ 2) *
        Real.exp (-(y₀.Xi ρ C.R)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right (hpoly_le.trans hexp_big) (Real.exp_pos (-(y₀.Xi ρ C.R))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have hrew : (2 * y₀.Xi ρ C.R - y₀.Xi ρ C.R) *
        (2 * (P * Δ) ^ 2 * (1 + 2 * y₀.Xi ρ C.R) ^ 2 * Real.exp (-(y₀.Xi ρ C.R))) =
        ((2 * y₀.Xi ρ C.R - y₀.Xi ρ C.R) * (2 * P * (1 + 2 * y₀.Xi ρ C.R) ^ 2) *
          Real.exp (-(y₀.Xi ρ C.R))) * (P * Δ ^ 2) := by ring
    rw [hrew] at hle_const
    exact hle_const.trans ((mul_le_mul_of_nonneg_right hfac_le1 (by positivity)).trans_eq (one_mul _))
  unfold x2Norm; rw [hsplit]
  have htot : (Nadm1.eval a * √P * Δ) ^ 2 + P * Δ ^ 2 ≤ ((Nadm1.eval a + 1) * √P * Δ) ^ 2 := by
    have hsqP : √P ^ 2 = P := Real.sq_sqrt hP0.le
    have hnn : 0 ≤ Nadm1.eval a := Nadm1.eval_nonneg ha0.le
    have h1 : (Nadm1.eval a * √P * Δ) ^ 2 + P * Δ ^ 2 = (Nadm1.eval a ^ 2 + 1) * (P * Δ ^ 2) := by
      rw [mul_pow, mul_pow, hsqP]; ring
    have h2 : ((Nadm1.eval a + 1) * √P * Δ) ^ 2 = (Nadm1.eval a + 1) ^ 2 * (P * Δ ^ 2) := by
      rw [mul_pow, mul_pow, hsqP]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hnn]) (by positivity)
  exact (Real.sqrt_le_sqrt ((add_le_add hI1 hI2).trans htot)).trans_eq
    (Real.sqrt_sq (by positivity [Nadm1.eval_nonneg ha0.le]))

/-! ### Main Theorem: Initial-slice `(T1)`, `(T3)`, `(T9)` at `s₀ = s₁` -/

set_option maxHeartbeats 2500000 in
/-- Degenerate `s₀ = s₁` initial-slice bounds `(T1)` (`prepFnNorm` + quartic `|DW|`),
`|W| ≤ CPr₀ P Δ (1 + x)^2`, and `|DVu| + |DVv| ≤ CG₀ P Δ (1 + x)^4` directly from
`rc9_admissible_statement'`, `DynVI_2.filteredprepv6_columns_of`, and
`DynVI_3.filteredprepv6_pinned_core`. -/
theorem init_slice_T1_T3_T9_at_s0 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν_twothirds : 2 / 3 < ν)
    (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) :
    ∃ (CD₀ CPr₀ CG₀ : PosPoly) (βinit0 : ℝ), Φ.β₁ ≤ βinit0 ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ),
        βinit0 ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s_ext : ℝ),
          let F₀ := familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α
          let T₀ := familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
          y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 → y.h s₀ = familyH0 Φ.PF β₀ hβ₀ α →
          ∀ hβ : Φ.β₁ ≤ y.β s₀,
            let ys := y.state s₀; let a := ys.a ν; let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s₀)
            let Wu := ys.filtWu Φ.PF ρ χ F T hβ
            let Wv := ys.filtWv Φ.PF ρ χ F T hβ
            let DVu := dilOp (ys.cutVu ν ρ χ F)
            let DVv := dilOp (ys.cutVv ν ρ χ T)
            let DWu := dilOp Wu; let DWv := dilOp Wv
            ys.gaugeG Φ.PF ρ χ F T hβ = 0 →
            |ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp| ≤ P * Δ →
            prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
              CD₀.eval a ∧
            (∀ x ≥ 0, |DWu x| + |DWv x| ≤ CD₀.eval a * P * Δ * (1 + x) ^ 4) ∧
            (∀ x ≥ 0, |Wu x| + |Wv x| ≤ CPr₀.eval a * P * Δ * (1 + x) ^ 2) ∧
            (∀ x ≥ 0, |DVu x| + |DVv x| ≤ CG₀.eval a * P * Δ * (1 + x) ^ 4) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hR0 : 0 < C.R := C.hR_pos
  have hKm0 : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm0 C.hKmp
  -- 1. Unpack Track F `rc9_admissible_statement'`, `alphaEpsStar` bound, `filteredprepv6_pinned_core`, `filteredprepv6_columns_of`
  obtain ⟨_, Nadm, _, Np, βadm, _, hβadm_m, hAdm_all⟩ :=
    hAdm hν_twothirds hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨βeps, _, hEps_le⟩ := finalData_alphaEpsStar_le Φ hρ M₀ Pf Pamp Np Nadm hPf1 hPamp1
  obtain ⟨Npin, βpin, _, hPin_q⟩ :=
    Dyn.VI.filteredprepv6_pinned_core Φ.PF C (finalData_centralpinv4_theorem_all Φ) hKin
  obtain ⟨Npin0, hPin_0⟩ := hPin_q 0
  obtain ⟨Ncol, βcol, _, hCol_all⟩ :=
    Dyn.VI.filteredprepv6_columns_of Φ.PF C (finalData_centralpinv4_theorem_all Φ C.M (by
      have h1 : 2 < C.Kh := by linarith only [C.hKh, C.hKf]
      have h2 : C.Kh < C.Kin := lt_trans C.hKhg C.hKin_gt_Kg
      linarith only [h1, h2, C.hM_gt_Kin]))
  -- 2. Auxiliary profile & cutoff facts
  obtain ⟨S₁, hS₁0, hSχ1⟩ := isPhysCutoff_deriv_bound hR0 hχ
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βhp, hhp⟩ := hot_profile_family canonColdFamily (B := C.H + 3) (by linarith only [C.hH])
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βmu, _, hmu_exp⟩ := refMu_le_exp_nu hν1 hν2
  obtain ⟨βfar, hfar⟩ := DynCold.ref_far_envelopes
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  let Nh : PosPoly := (Nadm.smulPos 2 two_pos).add (PosPoly.const 1 one_pos)
  obtain ⟨βh1, _, hh_small⟩ := DynCold.posPoly_prod_small Nh M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 4) (by linarith only [hp1]) (by norm_num)
  set βA_K : ℝ := Real.exp (192 * (C.K + |innerC0| + 1))
  set cB : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hcB0 : 0 < cB := Real.rpow_pos_of_pos (by positivity) _
  set cBhi : ℝ := (1 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ
  have hcBhi0 : 0 < cBhi := Real.rpow_pos_of_pos (by positivity) _
  set Cchi : ℝ := 4 * C.R * S₁ + 6
  have hCchi0 : 0 < Cchi := by positivity
  set cM0 : ℝ := M₀.coeff 0
  have hcM0 : 0 < cM0 := M₀.pos_zero
  obtain ⟨β_Xi1, hXi1_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((8 + 2 * |Real.log (C.R / (C.Xc + 4))|) / cB) 1 hp0)
  set C_big : ℝ := ((Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1) / C.R * Real.exp 2
  have hCbig0 : 0 < C_big := by positivity
  obtain ⟨β_Xi2, hXi2_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp C_big (cB / 4) 5 (by positivity))
  obtain ⟨β_Xi3, hXi3_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp 1000 1 6 one_pos)
  set β_aux : ℝ := max (max (max βcf βZ) (max βA βhp))
    (max (max (max βst βode) (max βmu βfar))
      (max (max (max βB7 βh1) (max βA_K β_Xi1))
        (max (max β_Xi2 β_Xi3)
          (max (max (6 / cM0 + 1) (2 * C.R * S₁ + 1))
            (max (max (2 * |Real.log (2 * C.R)| / cB) (|innerC0| + 10)) (Real.exp 25))))))
  set βinit0 : ℝ := max (max (max Φ.β₁ βadm) (max βeps βpin)) (max βcol β_aux)
  let Nadm1 : PosPoly := (Nadm.smulPos 8 (by norm_num)).mul Nadm
  let Nadm8 : PosPoly := Nadm.smulPos 8 (by norm_num)
  let N1a6 : PosPoly := PosPoly.oneAddPow (4 * 10 ^ 6) (by norm_num) 6
  let CG₀ : PosPoly := (Nadm1.add (PosPoly.const 4 (by norm_num))).smulPos (C.Xc + 4) (by linarith only [C.five_lt_Xc])
  let CD₀ : PosPoly := ((Nadm1.add (Npin0.add (Npin.smulPos 2 two_pos))).add CG₀).add (PosPoly.const 10 (by norm_num))
  let CPr₀ : PosPoly := ((((N1a6.mul Nadm8).add Nadm1).add Ncol).add (PosPoly.const 20 (by norm_num))).smulPos 4 (by norm_num)
  refine ⟨CD₀, CPr₀, CG₀, βinit0,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro β₀ K₀ hβ₀ α hβ₀_ge hKlo hKhi hα F T τmax y s₀ s_ext F₀ T₀ hctx hyβ₀ hyK₀ hyτ₀ hyh₀ hβ
  dsimp only
  intro hG hQ_le
  -- Unpack thresholds
  have hb_adm : βadm ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ₀_ge
  have hb_eps : βeps ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ₀_ge
  have hb_pin : βpin ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ₀_ge
  have hb_col : βcol ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀_ge
  have hb_aux : β_aux ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀_ge
  have hb_cf : βcf ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hb_aux
  have hb_Z : βZ ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hb_aux
  have hb_A : βA ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hb_aux
  have hb_hp : βhp ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hb_aux
  have hb_st : βst ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hb_aux
  have hb_ode : βode ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hb_aux
  have hb_mu : βmu ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hb_aux
  have hb_far : βfar ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hb_aux
  have hb_B7 : βB7 ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hb_aux
  have hb_h1 : βh1 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hb_aux
  have hb_AK : βA_K ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hb_aux
  have hb_Xi1 : β_Xi1 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hb_aux
  have hb_Xi2 : β_Xi2 ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hb_aux
  have hb_Xi3 : β_Xi3 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hb_aux
  have hb_6M : 6 / cM0 + 1 ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))).trans hb_aux
  have hb_2RS : 2 * C.R * S₁ + 1 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))).trans hb_aux
  have hb_2logR : 2 * |Real.log (2 * C.R)| / cB ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))).trans hb_aux
  have hb_e25 : Real.exp 25 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))).trans hb_aux
  -- Unpack Track F at `(β₀, K₀, α)`
  have hAdm_pt := (hAdm_all β₀ K₀ hβ₀ hb_adm hKlo hKhi).2 α hα
  obtain ⟨hAdm_F0, hAdm_T0, _, _, _, hAdm_cold, hAdm_strip, hAdm_hot_fuel, hAdm_hotT, _, hAdm_z2_zero,
      _, _, hAdm_b0, _, _, _, hAdm_g1, hAdm_g2, _⟩ := hAdm_pt
  set ys := y.state s₀
  set y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  set a := refA ν β₀
  set P := refP ν β₀
  set B := y₀.B ρ
  set Δ := deltaScale M₀ ρ a β₀
  set S := Φ.PF.five β₀ hβ₀
  set z := familyZ Φ.PF C β₀ hβ₀ α
  set epsStar := alphaEpsStar ν β₀ ρ M₀ Np Nadm (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) α
  have hys_β : ys.β = β₀ := hyβ₀
  have hys_K : ys.K = K₀ := hyK₀
  have hys_h : ys.h = familyH0 Φ.PF β₀ hβ₀ α := hyh₀
  have hys_a : ys.a ν = a := by unfold ChartState.a; rw [hys_β]
  have hys_P : ys.P ν = P := by unfold ChartState.P; rw [hys_β]
  have hys_q : ys.q = y₀.q := by dsimp only [y₀, initStateOfAlpha]; unfold ChartState.q; dsimp only; rw [hys_β, hys_K]
  have hys_Th : ys.Theta ρ = y₀.Theta ρ := by dsimp only [y₀, initStateOfAlpha]; unfold ChartState.Theta; dsimp only; rw [hys_β, hys_K]
  have hys_lam : ys.lam ρ = y₀.lam ρ := by dsimp only [y₀, initStateOfAlpha]; unfold ChartState.lam; dsimp only; rw [hys_β, hys_K, hys_h]
  have hys_Wh : ys.Wh = y₀.Wh := by dsimp only [y₀, initStateOfAlpha]; unfold ChartState.Wh; dsimp only; rw [hys_β, hys_h]
  -- Basic numerical facts at `β₀` (with syntactic `a`/`P` aliases!)
  have hCF := hcf β₀ hb_cf ν hνI
  obtain ⟨hyZ, hyZ0⟩ := hZ β₀ hb_Z ν hνI
  have Fasm := hA β₀ hb_A ν hνI _ hyZ hyZ0
  have hhot_prof := hhp β₀ hb_hp ν hνI
  have hSteady := hst β₀ hb_st ν hνI
  have hode := hode_all ν hνI β₀ hb_ode
  have hμ_exp : refMu ν β₀ ≤ 10 ^ 6 * a ^ 6 * Real.exp (-(a / (2 * ν))) := hmu_exp β₀ hb_mu
  have hFar := hfar β₀ hb_far ν hνI
  have ha50 : 50000 ≤ a := hCF.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha0 : 0 < a := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hPβ : β₀ ≤ P := hCF.hPβ
  have hloga : Real.log β₀ ≤ a := hCF.hloga
  have halog : a ≤ 3 * Real.log β₀ := hCF.halog
  have hPβa : P ≤ 2 * β₀ * a := hCF.hPβa
  have hlogP_a : Real.log P ≤ a := hCF.hlogP
  have hβ_gt2 : 2 ≤ β₀ := by linarith only [Real.add_one_le_exp (25 : ℝ), hb_e25]
  have hβ0_pos : 0 < β₀ := by linarith only [hβ_gt2]
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le hKm0 hKlo
  have hq0 : 0 < y₀.q := div_pos hβ0_pos hK0_pos
  have hlam0 : 0 < y₀.lam ρ := Real.exp_pos _
  have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0_pos _)
  have hPΔ0 : 0 < P * Δ := mul_pos hP0 hΔ0
  have hlogβ25 : 25 ≤ Real.log β₀ := by
    have hl := Real.log_le_log (Real.exp_pos 25) hb_e25; rwa [Real.log_exp] at hl
  have hlogP_ge10 : 10 ≤ Real.log P := by
    have hl := Real.log_le_log hβ0_pos hPβ; linarith only [hl, hlogβ25]
  -- `epsStar` bound
  have hEps : epsStar ≤ 8 * Nadm.eval a := hEps_le β₀ hβ₀ hb_eps α hα
  have hEps_nn : 0 ≤ epsStar := by
    unfold epsStar alphaEpsStar
    have hϖ0 : 0 ≤ frameVarpi ν β₀ (S.eig .frame1) Np := by
      unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _
    have hcs := fun i => VIIC.colScale_nonneg (N := Nadm) (Np := Np)
      (lam1 := S.eig .frame1) (c1 := S.pinCoeff .frame1) (c2 := S.pinCoeff .frame2) (i := i)
      ha0.le hP0 hϖ0
    exact mul_nonneg (inv_nonneg.mpr hΔ0.le) (by positivity [hcs .frame1, hcs .frame2, hcs .fast, hcs .amp])
  -- Phase bound `|h₀| ≤ 1`, `B` bounds, and `Ξ₀` very large
  have hh0_le1 : |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1 := by
    have hNh_sm : Nh.eval a * Δ ≤ 1 / 4 := by
      have h := hh_small β₀ hb_h1 a ha1 halog
      simp only [pow_zero, mul_one] at h
      have heq : Nh.eval a * M₀.eval a * β₀ ^ (-(pExp ρ - 1)) = Nh.eval a * Δ := by
        dsimp only [Δ]; unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
      rwa [heq] at h
    have hB0_le : |familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 4 := by
      have h1 : (Nadm.eval a * Pamp.recip a + 1 / 4) * Δ ≤ Nh.eval a * Δ := by
        refine mul_le_mul_of_nonneg_right ?_ hΔ0.le
        have hp := Pamp.recip_le_one hPamp1 ha0.le
        dsimp only [Nh]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
        nlinarith only [hp, Nadm.eval_nonneg ha0.le]
      exact (hAdm_b0.trans h1).trans hNh_sm
    show |Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) / 2| ≤ 1
    have h2 := abs_familyH0_le_two_abs_b hB0_le
    linarith only [h2, hB0_le]
  have hB_lo : cB * β₀ ^ pExp ρ ≤ B := by
    dsimp only [cB, B, y₀, initStateOfAlpha]; unfold ChartState.B chartB; dsimp only
    rw [← Real.mul_rpow (by positivity) hβ0_pos.le]
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hβ0_pos.le (mul_pos hρ0 hK0_pos) (mul_le_mul_of_nonneg_left hKhi hρ0.le)
  have hB_hi : B ≤ cBhi * β₀ ^ pExp ρ := by
    dsimp only [cBhi, B, y₀, initStateOfAlpha]; unfold ChartState.B chartB; dsimp only
    rw [← Real.mul_rpow (by positivity) hβ0_pos.le]
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hβ0_pos.le (mul_pos hρ0 hKm0) (mul_le_mul_of_nonneg_left hKlo hρ0.le)
  have hB0 : 0 < B := lt_of_lt_of_le (mul_pos hcB0 (Real.rpow_pos_of_pos hβ0_pos _)) hB_lo
  have hll : Real.log (Real.log β₀) ≤ Real.log β₀ := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ25] : 0 < Real.log β₀)]
  have hW4 : calW β₀ ≤ 4 * Real.log β₀ := by unfold calW; linarith only [hll]
  have hW4a : calW β₀ ≤ 4 * a := by linarith only [hW4, hloga]
  have hcalW_halfB : calW β₀ ≤ B / 2 := by
    have h7 := hB7 β₀ hb_B7 K₀ hK0_pos hKhi
    change 7 * β₀ * Real.log β₀ ≤ B at h7
    nlinarith only [h7, hW4, hβ_gt2, hlogβ25]
  have hXi_ge_Xc : C.Xc + 4 ≤ y₀.Xi ρ C.R := by
    have h := hXi1_ev β₀ hb_Xi1 a ha0.le halog
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hcB0] at h
    have h1 : 4 * a + 4 + 2 * |Real.log (C.R / (C.Xc + 4))| ≤
        (8 + 2 * |Real.log (C.R / (C.Xc + 4))|) * a := by
      nlinarith only [ha1, abs_nonneg (Real.log (C.R / (C.Xc + 4)))]
    have h2 : (calW β₀ - B) / 2 + familyH0 Φ.PF β₀ hβ₀ α ≤ Real.log (C.R / (C.Xc + 4)) := by
      linarith only [h, h1, hW4a, hB_lo, (abs_le.mp hh0_le1).2, neg_abs_le (Real.log (C.R / (C.Xc + 4)))]
    have hlam_le : y₀.lam ρ ≤ C.R / (C.Xc + 4) := by
      have he := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log (div_pos hR0 (by linarith only [C.five_lt_Xc]))] at he
    show C.Xc + 4 ≤ C.R / y₀.lam ρ
    rw [le_div_iff₀ hlam0]
    have := (le_div_iff₀ (show (0 : ℝ) < C.Xc + 4 by linarith only [C.five_lt_Xc])).mp hlam_le
    linarith only [this]
  have hXi_ge9 : 9 ≤ y₀.Xi ρ C.R := by linarith only [hXi_ge_Xc, C.five_lt_Xc]
  have hXi_exp : C.R * Real.exp (B / 4 - 2) ≤ y₀.Xi ρ C.R := by
    show C.R * Real.exp (B / 4 - 2) ≤ C.R / Real.exp ((calW β₀ - B) / 2 + familyH0 Φ.PF β₀ hβ₀ α)
    rw [show C.R / Real.exp ((calW β₀ - B) / 2 + familyH0 Φ.PF β₀ hβ₀ α) =
        C.R * Real.exp (-((calW β₀ - B) / 2 + familyH0 Φ.PF β₀ hβ₀ α)) by rw [div_eq_mul_inv, Real.exp_neg]]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR0.le
    linarith only [hcalW_halfB, (abs_le.mp hh0_le1).2]
  have hp_le2 : pExp ρ ≤ 2 := by
    unfold pExp; rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  have hΔ_lo : cM0 * β₀ ^ (-1 : ℝ) ≤ Δ := by
    dsimp only [Δ, cM0]; unfold deltaScale
    exact mul_le_mul (M₀.eval_ge_const ha0.le)
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hβ_gt2]) (by linarith only [hp_le2]))
      (Real.rpow_pos_of_pos hβ0_pos _).le (M₀.eval_nonneg ha0.le)
  have hXi_huge : (Cchi * (16 * (ρ : ℝ) * B + 200) + 100) / Δ ≤ y₀.Xi ρ C.R ∧ P ≤ y₀.Xi ρ C.R := by
    have hB_exp : cB / 4 * β₀ ≤ B / 4 := by
      have hβp : β₀ ≤ β₀ ^ pExp ρ := Real.self_le_rpow_of_one_le (by linarith only [hβ_gt2]) hp1.le
      nlinarith only [hB_lo, hβp, hcB0]
    have hCbig_le : C_big * (β₀ + 1) ^ 5 ≤ Real.exp (B / 4) :=
      (hXi2_ev β₀ hb_Xi2).trans (Real.exp_le_exp.mpr hB_exp)
    have hR_exp : (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1 * (β₀ + 1) ^ 5 ≤ y₀.Xi ρ C.R := by
      have h1 : (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1 * (β₀ + 1) ^ 5 =
          C.R * Real.exp (-2) * (C_big * (β₀ + 1) ^ 5) := by
        dsimp only [C_big]
        have he2 : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
        calc (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1 * (β₀ + 1) ^ 5
            = (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1 * (β₀ + 1) ^ 5 *
                (Real.exp (-2) * Real.exp 2) := by rw [he2, mul_one]
          _ = C.R * Real.exp (-2) *
                (((Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1) / C.R * Real.exp 2 * (β₀ + 1) ^ 5) := by
              field_simp [hR0.ne']
      rw [h1]
      calc C.R * Real.exp (-2) * (C_big * (β₀ + 1) ^ 5)
          ≤ C.R * Real.exp (-2) * Real.exp (B / 4) := mul_le_mul_of_nonneg_left hCbig_le (by positivity)
        _ = C.R * Real.exp (B / 4 - 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ y₀.Xi ρ C.R := hXi_exp
    have hβp2 : β₀ ^ pExp ρ ≤ (β₀ + 1) ^ 2 := by
      calc β₀ ^ pExp ρ ≤ β₀ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hβ_gt2]) hp_le2
        _ = β₀ ^ (2 : ℕ) := Real.rpow_natCast β₀ 2
        _ ≤ (β₀ + 1) ^ 2 := pow_le_pow_left₀ hβ0_pos.le (by linarith only) 2
    have hnum_le : Cchi * (16 * (ρ : ℝ) * B + 200) + 100 ≤
        (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * (β₀ + 1) ^ 2 := by
      have hsq1 : 1 ≤ (β₀ + 1) ^ 2 := by nlinarith only [hβ_gt2]
      have hB2 : B ≤ cBhi * (β₀ + 1) ^ 2 := hB_hi.trans (mul_le_mul_of_nonneg_left hβp2 hcBhi0.le)
      have h1 : 16 * (ρ : ℝ) * B + 200 ≤ (16 * (ρ : ℝ) * cBhi + 200) * (β₀ + 1) ^ 2 := by
        have h16 : 16 * (ρ : ℝ) * B ≤ 16 * (ρ : ℝ) * (cBhi * (β₀ + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
        linarith only [h16, show 200 ≤ 200 * (β₀ + 1) ^ 2 by nlinarith only [hsq1]]
      have h2 := mul_le_mul_of_nonneg_left h1 hCchi0.le
      nlinarith only [h2, hsq1]
    have hdiv_le : (Cchi * (16 * (ρ : ℝ) * B + 200) + 100) / Δ ≤
        (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1 * (β₀ + 1) ^ 5 := by
      rw [div_le_iff₀ hΔ0]
      have h1 : (β₀ + 1) ^ 2 ≤ β₀ ^ (-1 : ℝ) * (β₀ + 1) ^ 3 := by
        rw [Real.rpow_neg_one]
        calc (β₀ + 1) ^ 2 = 1 * (β₀ + 1) ^ 2 := (one_mul _).symm
          _ ≤ ((β₀ + 1) / β₀) * (β₀ + 1) ^ 2 := mul_le_mul_of_nonneg_right ((one_le_div hβ0_pos).mpr (by linarith only)) (sq_nonneg _)
          _ = β₀⁻¹ * (β₀ + 1) ^ 3 := by field_simp [hβ0_pos.ne']
      calc Cchi * (16 * (ρ : ℝ) * B + 200) + 100
          ≤ (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * (β₀ + 1) ^ 2 := hnum_le
        _ ≤ (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * (β₀ ^ (-1 : ℝ) * (β₀ + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * (1 / cM0) * (β₀ + 1) ^ 3 * (cM0 * β₀ ^ (-1 : ℝ)) := by
            field_simp [hcM0.ne']
        _ ≤ (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1 * (β₀ + 1) ^ 5 * Δ := by
            apply mul_le_mul _ hΔ_lo (by positivity) (by positivity)
            apply mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
              (pow_le_pow_right₀ (by linarith only [hβ_gt2]) (by norm_num)) (by positivity) (by positivity)
    have hP_le : P ≤ y₀.Xi ρ C.R := by
      have h1 : P ≤ 6 * β₀ * Real.log β₀ := by nlinarith only [hPβa, halog, hβ0_pos]
      have h2 : Real.log β₀ ≤ β₀ := (Real.log_le_sub_one_of_pos hβ0_pos).trans (by linarith only)
      have h3 : P ≤ 6 * (β₀ + 1) ^ 2 := by nlinarith only [h1, h2, hβ_gt2]
      have h4 : 6 * (β₀ + 1) ^ 2 ≤ (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1 * (β₀ + 1) ^ 5 := by
        have hm1 : 1 ≤ max (1 / cM0) 1 := le_max_right _ _
        have hcoef : 6 ≤ (Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100) * max (1 / cM0) 1 := by
          have : 100 ≤ Cchi * (16 * (ρ : ℝ) * cBhi + 200) + 100 := by
            have : 0 ≤ Cchi * (16 * (ρ : ℝ) * cBhi + 200) := by positivity
            linarith only [this]
          nlinarith only [this, hm1]
        exact mul_le_mul hcoef (pow_le_pow_right₀ (by linarith only [hβ_gt2]) (by norm_num)) (by positivity) (by positivity)
      exact (h3.trans h4).trans hR_exp
    exact ⟨hdiv_le.trans hR_exp, hP_le⟩
  -- Explicit formulas for `rawZu, rawZv, cutVu, cutVv` at `s₀`
  have hF_init : ∀ X, F (y.τ s₀) X = F₀ X := fun X => by rw [hyτ₀, hctx.sol.initial_F]
  have hT_init : ∀ X, T (y.τ s₀) X = T₀ X := fun X => by rw [hyτ₀, hctx.sol.initial_T]
  have hrawZu_eq : ∀ x ≥ 0, ys.rawZu ν ρ F x =
      χ (y₀.lam ρ * x) * z.1 x + (χ (y₀.lam ρ * x) - 1) * profF ν β₀ x := by
    intro x hx
    show ys.q * ν * F (y.τ s₀) (ys.lam ρ * x) - profF ν (y.β s₀) x = _
    rw [hF_init, hys_q, hys_lam, hyβ₀]
    unfold F₀ familyF0; dsimp only
    rw [show initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α = y₀ from rfl,
      abs_of_nonneg (mul_nonneg hlam0.le hx), mul_div_cancel_left₀ _ hlam0.ne']
    field_simp [hν0.ne', hq0.ne']; ring
  have hrawZv_eq : ∀ x ≥ 0, ys.rawZv ν ρ T x =
      χ (y₀.lam ρ * x) * z.2 x + (χ (y₀.lam ρ * x) - 1) * (y₀.q * y₀.Theta ρ + y₀.yh ν x) := by
    intro x hx
    show ys.q * (T (y.τ s₀) (ys.lam ρ * x) - ys.Theta ρ) - profW ν (y.β s₀) x + ys.Wh = _
    rw [hT_init, hys_q, hys_Th, hys_lam, hyβ₀, hys_Wh]
    unfold T₀ familyT0; dsimp only
    rw [show initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α = y₀ from rfl,
      abs_of_nonneg (mul_nonneg hlam0.le hx), mul_div_cancel_left₀ _ hlam0.ne']
    have hyh_def : y₀.yh ν x = profW ν β₀ x - y₀.Wh := rfl
    rw [hyh_def]; field_simp [hq0.ne']; ring
  have hχ1_le : ∀ x ∈ Icc 0 (y₀.Xi ρ C.R), χ (y₀.lam ρ * x) = 1 := fun x hx => by
    have hxR : y₀.lam ρ * x ≤ C.R := by
      have := (le_div_iff₀ hlam0).mp hx.2; linarith only [this]
    exact hχ.2.2.2.1 _ (by rw [abs_of_nonneg (mul_nonneg hlam0.le hx.1)]; exact hxR)
  have hcut_eq_z_on : ∀ x ∈ Icc 0 (y₀.Xi ρ C.R),
      ys.cutVu ν ρ χ F x = z.1 x ∧ ys.cutVv ν ρ χ T x = z.2 x := fun x hx => by
    have hc := hχ1_le x hx
    unfold ChartState.cutVu ChartState.cutVv
    rw [hys_lam, hrawZu_eq x hx.1, hrawZv_eq x hx.1, hc]
    exact ⟨by ring, by ring⟩
  have hcut_eq_z_ev : ∀ x ∈ Ioo 0 (y₀.Xi ρ C.R),
      ys.cutVu ν ρ χ F =ᶠ[𝓝 x] z.1 ∧ ys.cutVv ν ρ χ T =ᶠ[𝓝 x] z.2 := fun x hx => by
    have hmem : Ioo 0 (y₀.Xi ρ C.R) ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    exact ⟨Filter.eventually_of_mem hmem fun t ht => (hcut_eq_z_on t (Ioo_subset_Icc_self ht)).1,
      Filter.eventually_of_mem hmem fun t ht => (hcut_eq_z_on t (Ioo_subset_Icc_self ht)).2⟩
  -- Cut point facts for `xc, xZ`
  have hP3 : a ^ 3 / 48 ≤ P := by
    have h1 : a ^ 4 / 384 ≤ P := Pstar_ge_pow4 ha1
    have h2 : a ^ 3 / 48 ≤ a ^ 4 / 384 := by nlinarith only [ha50, pow_nonneg ha0.le 3]
    linarith only [h1, h2]
  have hCK_pos : 0 < C.K := by linarith only [C.hKf, C.hK_ge_Kf]
  have hAK_le : 192 * (C.K + |innerC0| + 1) ≤ a := by
    have hl := Real.log_le_log (Real.exp_pos _) hb_AK; rw [Real.log_exp] at hl; exact hl.trans hloga
  have hkpK : 4 * (C.K * Real.log P + |innerC0|) ≤ P :=
    VIIC.kp_small_of_a3 ha50 hCK_pos.le hAK_le (by linarith only [hlogP_a, ha1]) hP3
  set xc := cutPoint (-C.K) P
  set xZ := cutPoint C.K P
  have hxc_pos : 0 < xc := by
    unfold xc cutPoint
    have h1 : (C.K * Real.log P + innerC0) / P ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hkpK, le_abs_self innerC0]
    have e : 1 + (-C.K * Real.log P - innerC0) / P = 1 - (C.K * Real.log P + innerC0) / P := by ring
    linarith only [h1, e]
  have hxc_lt1 : xc < 1 := by
    unfold xc cutPoint
    have hCK8 : 8 ≤ C.K := by linarith only [C.hKf, C.hK_ge_Kf]
    have hnum : 0 < C.K * Real.log P + innerC0 := by nlinarith only [hCK8, hlogP_ge10, innerC0_bounds.1]
    have hdiv : 0 < (C.K * Real.log P + innerC0) / P := div_pos hnum hP0
    have e : 1 + (-C.K * Real.log P - innerC0) / P = 1 - (C.K * Real.log P + innerC0) / P := by ring
    linarith only [hdiv, e]
  have hxZ_le2 : xZ ≤ 2 := by
    unfold xZ cutPoint
    have h1 : (C.K * Real.log P - innerC0) / P ≤ 1 := by
      rw [div_le_one hP0]; linarith only [hkpK, neg_le_abs innerC0, hP0]
    linarith only [h1]
  have hz1_zero_ge_xZ : ∀ t ≥ xZ, z.1 t = 0 := fun t ht => by
    have hKfK : 2 * C.Kf + 2 < C.K := by
      have h1 : C.Kh < C.K := by
        have := abs_nonneg innerC0
        linarith only [C.hKhg, C.hKin_gt_Kg, C.hM_gt_Kin, C.hK_ge_M, C.hM_pos, this]
      linarith only [C.hKh, h1]
    have hη_xZ : etaCoord P xZ = C.K * Real.log P := by unfold etaCoord xZ cutPoint; field_simp [hP0.ne']; ring
    have hxZ_ge1 : 1 ≤ xZ := by
      unfold xZ cutPoint
      have hnum : 0 ≤ C.K * Real.log P - innerC0 := by nlinarith only [hCK_pos, C.hKf, C.hK_ge_Kf, hlogP_ge10, innerC0_bounds.2]
      linarith only [div_nonneg hnum hP0.le]
    have hη : 2 * C.Kf * Real.log P + 2 ≤ etaCoord P t := by
      have hmono : etaCoord P xZ ≤ etaCoord P t := by unfold etaCoord; nlinarith only [ht, hP0]
      nlinarith only [hmono, hη_xZ, hKfK, hlogP_ge10]
    exact hAdm_hot_fuel t (by linarith only [hxZ_ge1, ht]) hη
  have hz1_zero_gt_Xc : ∀ t > C.Xc + 1, z.1 t = 0 := fun t ht =>
    hz1_zero_ge_xZ t (by linarith only [hxZ_le2, C.five_lt_Xc, ht])
  -- Helper 1: Annulus & far-field bounds
  obtain ⟨hAnn_bounds, hFar_zero⟩ := init_s0_annulus_bounds Φ hν1 hρ hKin hχ hS₁0 hSχ1
    hβ₀ α hcB0 hcM0 hΔ0 hβ_gt2 hK0_pos hlogβ25 hCF Fasm
    ⟨_, hhot_prof.1, fun x hx => ⟨(hhot_prof.2 x hx).1, (hhot_prof.2 x hx).2.1, (hhot_prof.2 x hx).2.2.1⟩⟩
    hSteady (fun x hx => (hFar.2 x hx).2.2.2.2.2.2.1) hb_6M hb_2RS hb_2logR hΔ_lo hh0_le1 hB_lo
    hXi_ge_Xc ((div_le_iff₀ hΔ0).mp hXi_huge.1) hkpK hys_lam hrawZu_eq hrawZv_eq hz1_zero_gt_Xc hAdm_z2_zero
  -- Common polynomial inequalities
  have hNadm1_eq : Nadm1.eval a = 8 * Nadm.eval a * Nadm.eval a := by
    simp only [Nadm1, PosPoly.eval_mul, PosPoly.eval_smulPos]
  have hCG0_eq : CG₀.eval a = (C.Xc + 4) * (Nadm1.eval a + 4) := by
    simp only [CG₀, PosPoly.eval_smulPos, PosPoly.eval_add, PosPoly.eval_const]
  have hNadm_eps : Nadm.eval a * epsStar ≤ Nadm1.eval a := by
    rw [hNadm1_eq]; nlinarith only [hEps, Nadm.eval_nonneg ha0.le]
  -- (A) Global quartic bound on `|DVu| + |DVv|`
  have hDV_glob : ∀ x ≥ 0, |dilOp (ys.cutVu ν ρ χ F) x| + |dilOp (ys.cutVv ν ρ χ T) x| ≤
      CG₀.eval a * P * Δ * (1 + x) ^ 4 := by
    intro x hx0
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ h1x
    have h1x_le4 : 1 + x ≤ (1 + x) ^ 4 := by
      have : (1 + x) ^ 1 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num); simpa using this
    rcases hx0.eq_or_lt with rfl | hxpos
    · unfold dilOp; simp only [zero_mul, neg_zero, abs_zero, add_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (CG₀.eval_nonneg ha0.le) hP0.le) hΔ0.le) (by positivity)
    · rcases le_or_gt x 3 with hx3 | hgt3
      · have hev := hcut_eq_z_ev x ⟨hxpos, by linarith only [hx3, hXi_ge9]⟩
        unfold dilOp; rw [hev.1.deriv_eq, hev.2.deriv_eq]
        have h1 : |dilOp z.1 x| + |dilOp z.2 x| ≤ Nadm.eval a * epsStar * P * Δ := hAdm_g2 x ⟨hx0, hx3⟩
        have h2 : Nadm.eval a * epsStar ≤ CG₀.eval a := by
          rw [hCG0_eq]; nlinarith only [hNadm_eps, C.five_lt_Xc, Nadm1.eval_nonneg ha0.le]
        exact h1.trans (by
          calc Nadm.eval a * epsStar * P * Δ ≤ CG₀.eval a * P * Δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hP0.le) hΔ0.le
            _ ≤ CG₀.eval a * P * Δ * (1 + x) ^ 4 :=
                le_mul_of_one_le_right (mul_nonneg (mul_nonneg (CG₀.eval_nonneg ha0.le) hP0.le) hΔ0.le) h1x4)
      · rcases le_or_gt x (C.Xc + 1) with hxXc | hgtXc
        · have hev := hcut_eq_z_ev x ⟨hxpos, by linarith only [hxXc, hXi_ge_Xc]⟩
          have hz1_ev : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] 0 :=
            hev.1.trans (Filter.eventually_of_mem (Ioi_mem_nhds (show xZ < x by linarith only [hxZ_le2, hgt3]))
              fun t ht => hz1_zero_ge_xZ t (le_of_lt ht))
          have hdu : dilOp (ys.cutVu ν ρ χ F) x = 0 := by unfold dilOp; rw [hz1_ev.deriv_eq]; simp
          have hdv : dilOp (ys.cutVv ν ρ χ T) x = dilOp z.2 x := by unfold dilOp; rw [hev.2.deriv_eq]
          rw [hdu, abs_zero, zero_add, hdv]; unfold dilOp; rw [abs_neg, abs_mul, abs_of_pos hxpos]
          have hdz2 := (hAdm_hotT x (by linarith only [hxZ_le2, hgt3])).2
          have h1 : x * |deriv z.2 x| ≤ (C.Xc + 4) * Nadm1.eval a * P * Δ := by
            calc x * |deriv z.2 x|
                ≤ (C.Xc + 4) * (Nadm.eval a * epsStar * P * Δ) :=
                  mul_le_mul (by linarith only [hxXc]) hdz2 (abs_nonneg _) (by linarith only [C.five_lt_Xc])
              _ ≤ (C.Xc + 4) * (Nadm1.eval a * P * Δ) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNadm_eps hP0.le) hΔ0.le)
                    (by linarith only [C.five_lt_Xc])
              _ = (C.Xc + 4) * Nadm1.eval a * P * Δ := by ring
          have h2 : (C.Xc + 4) * Nadm1.eval a ≤ CG₀.eval a := by rw [hCG0_eq]; nlinarith only [C.five_lt_Xc]
          exact h1.trans (by
            calc (C.Xc + 4) * Nadm1.eval a * P * Δ ≤ CG₀.eval a * P * Δ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hP0.le) hΔ0.le
              _ ≤ CG₀.eval a * P * Δ * (1 + x) ^ 4 :=
                  le_mul_of_one_le_right (mul_nonneg (mul_nonneg (CG₀.eval_nonneg ha0.le) hP0.le) hΔ0.le) h1x4)
        · rcases lt_or_ge x (y₀.Xi ρ C.R) with hltXi | hgeXi
          · have hev := hcut_eq_z_ev x ⟨hxpos, hltXi⟩
            have hmem : Ioi (C.Xc + 1) ∈ 𝓝 x := Ioi_mem_nhds hgtXc
            have hz1_ev : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] 0 :=
              hev.1.trans (Filter.eventually_of_mem hmem fun t ht => hz1_zero_gt_Xc t ht)
            have hz2_ev : ys.cutVv ν ρ χ T =ᶠ[𝓝 x] 0 :=
              hev.2.trans (Filter.eventually_of_mem hmem fun t ht => hAdm_z2_zero t (le_of_lt ht))
            have hdu : dilOp (ys.cutVu ν ρ χ F) x = 0 := by unfold dilOp; rw [hz1_ev.deriv_eq]; simp
            have hdv : dilOp (ys.cutVv ν ρ χ T) x = 0 := by unfold dilOp; rw [hz2_ev.deriv_eq]; simp
            rw [hdu, hdv, abs_zero, add_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (CG₀.eval_nonneg ha0.le) hP0.le) hΔ0.le) (by positivity)
          · rcases le_or_gt x (2 * y₀.Xi ρ C.R) with hle2Xi | hgt2Xi
            · obtain ⟨_, _, hdu, hdv⟩ := hAnn_bounds x ⟨hgeXi, hle2Xi⟩
              have hPH1 : P ^ (-C.H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hH])
              have hdu' : |dilOp (ys.cutVu ν ρ χ F) x| ≤ P * Δ * (1 + x) :=
                hdu.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by nlinarith only [hPH1, hP0]) hΔ0.le) (by linarith only [h1x]))
              have h2le : 2 ≤ CG₀.eval a := by rw [hCG0_eq]; nlinarith only [C.five_lt_Xc, Nadm1.eval_nonneg ha0.le]
              have hsum : |dilOp (ys.cutVu ν ρ χ F) x| + |dilOp (ys.cutVv ν ρ χ T) x| ≤ 2 * P * Δ * (1 + x) := by
                linarith only [hdu', hdv]
              exact hsum.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le hP0.le) hΔ0.le)
                h1x_le4 (by linarith only [h1x]) (mul_nonneg (mul_nonneg (CG₀.eval_nonneg ha0.le) hP0.le) hΔ0.le))
            · obtain ⟨_, _, hdu, hdv⟩ := hFar_zero x hgt2Xi
              rw [hdu, hdv, abs_zero, add_zero]
              exact mul_nonneg (mul_nonneg (mul_nonneg (CG₀.eval_nonneg ha0.le) hP0.le) hΔ0.le) (by positivity)
  -- (B) Global `|Wu| + |Wv| ≤ CPr₀ P Δ (1 + x)^2`
  have hQ' : |ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp| ≤ P * Δ := by
    have hRHS : (y.state s₀).P ν * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) = P * Δ := by
      rw [show (y.state s₀).P ν = P from hys_P, show (y.state s₀).a ν = a from hys_a, hyβ₀]
    exact hQ_le.trans_eq hRHS
  have hodeF_y : ContDiff ℝ 2 (profF ν ys.β) := by rw [hys_β]; exact hode.2.1.of_le (by simp)
  have hodeW_y : ContDiff ℝ 2 (profW ν ys.β) := by rw [hys_β]; exact hode.2.2.of_le (by simp)
  have hys_a_ref : refA ν ys.β = a := hys_a
  have hys_P_ref : refP ν ys.β = P := hys_P
  have hW_glob : ∀ x ≥ 0, |ys.filtWu Φ.PF ρ χ F T hβ x| + |ys.filtWv Φ.PF ρ χ F T hβ x| ≤
      CPr₀.eval a * P * Δ * (1 + x) ^ 2 := by
    obtain ⟨hCol_chi, _, _, _⟩ := hCol_all β₀ hβ₀ hb_col
    have hF0_diff : Differentiable ℝ (F (y.τ s₀)) := by
      have heq : F (y.τ s₀) = F₀ := funext hF_init; rw [heq]; exact hAdm_F0.smooth.differentiable (by simp)
    have hraw_diff : Differentiable ℝ (ys.rawZu ν ρ F) := fun t =>
      (((hF0_diff _).comp t (differentiableAt_id.const_mul _)).const_mul _).sub
        (hodeF_y.differentiable (by norm_num) t)
    have hraw_even : ∀ r, ys.rawZu ν ρ F (-r) = ys.rawZu ν ρ F r := fun r => by
      show ys.q * ν * F (y.τ s₀) (ys.lam ρ * -r) - profF ν (y.β s₀) (-r) = _
      rw [mul_neg, hctx.even_F _ (hctx.τ_mem s₀ (left_mem_Icc.mpr hctx.s₀_lt_s₁.le))]
      have : profF ν (y.β s₀) (-r) = profF ν (y.β s₀) r := by rw [← DynCold.profF_abs, abs_neg, DynCold.profF_abs]
      rw [this]; rfl
    have hraw_eq_z : ∀ t ∈ Icc 0 (y₀.Xi ρ C.R), ys.rawZu ν ρ F t = z.1 t := fun t ht => by
      rw [hrawZu_eq t ht.1, hχ1_le t ht]; ring
    have hz1_xc : |z.1 xc| ≤ epsStar * Δ := by
      have hxc_strip : |etaCoord P xc| ≤ C.K * Real.log P := by
        have : etaCoord P xc = -(C.K * Real.log P) := by unfold etaCoord xc cutPoint; field_simp [hP0.ne']; ring
        rw [this, abs_neg, abs_of_nonneg (by nlinarith only [hCK_pos, hlogP_ge10])]
      have := (hAdm_strip xc hxc_pos.le hxc_strip).1; linarith only [this, abs_nonneg (z.2 xc)]
    intro x hx0
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ h1x
    have h1x_le2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [h1x]
    have hcut_bd : |ys.cutVu ν ρ χ F x| + |ys.cutVv ν ρ χ T x| ≤
        (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a * P * Δ * (1 + x) ^ 2 := by
      have hN_eq : (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a =
          (4 * 10 ^ 6 * (1 + a) ^ 6) * (8 * Nadm.eval a) + 8 * Nadm.eval a * Nadm.eval a + 20 := by
        simp only [N1a6, Nadm8, Nadm1, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_smulPos,
          PosPoly.eval_oneAddPow, PosPoly.eval_const]
      have hN0 : 0 ≤ (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a :=
        PosPoly.eval_nonneg _ ha0.le
      rcases le_or_gt x xc with hle_xc | hgt_xc
      · obtain ⟨hcu, hcv⟩ := hcut_eq_z_on x ⟨hx0, by linarith only [hle_xc, hxc_lt1, hXi_ge9]⟩
        rw [hcu, hcv]
        have hsum := init_s0_cold_z_bound Φ hν1 hβ₀ α hEps_nn hΔ0 hCF hμ_exp hXi_ge9 hxc_pos hxc_lt1
          hraw_diff hraw_even hraw_eq_z
          (fun t ht => ⟨(hAdm_cold t ht).1, (hAdm_cold t ht).2.1⟩) hz1_xc hx0 hle_xc
        have ha6_le : 3 + 10 ^ 6 * a ^ 6 ≤ 4 * 10 ^ 6 * (1 + a) ^ 6 := by
          have h1 : 1 ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha0])
          have h2 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith only) 6
          nlinarith only [h1, h2]
        have hcoef : (3 + 10 ^ 6 * a ^ 6) * epsStar ≤
            (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a := by
          rw [hN_eq]
          have h1 : (3 + 10 ^ 6 * a ^ 6) * epsStar ≤ (4 * 10 ^ 6 * (1 + a) ^ 6) * (8 * Nadm.eval a) :=
            mul_le_mul ha6_le hEps hEps_nn (by positivity)
          have h2 : 0 ≤ 8 * Nadm.eval a * Nadm.eval a := by nlinarith only [Nadm.eval_nonneg ha0.le]
          linarith only [h1, h2]
        exact hsum.trans (by
          calc (3 + 10 ^ 6 * a ^ 6) * epsStar * P * Δ
              ≤ (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a * P * Δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hP0.le) hΔ0.le
            _ ≤ _ := le_mul_of_one_le_right (by positivity) h1x2)
      · rcases le_or_gt x xZ with hle_xZ | hgt_xZ
        · obtain ⟨hcu, hcv⟩ := hcut_eq_z_on x ⟨hx0, by linarith only [hle_xZ, hxZ_le2, hXi_ge9]⟩
          rw [hcu, hcv]
          have hη_le : |etaCoord P x| ≤ C.K * Real.log P := by
            rw [abs_le]
            have hlo : etaCoord P xc ≤ etaCoord P x := by unfold etaCoord; nlinarith only [hgt_xc, hP0]
            have hhi : etaCoord P x ≤ etaCoord P xZ := by unfold etaCoord; nlinarith only [hle_xZ, hP0]
            have e1 : etaCoord P xc = -(C.K * Real.log P) := by unfold etaCoord xc cutPoint; field_simp [hP0.ne']; ring
            have e2 : etaCoord P xZ = C.K * Real.log P := by unfold etaCoord xZ cutPoint; field_simp [hP0.ne']; ring
            exact ⟨by linarith only [hlo, e1], by linarith only [hhi, e2]⟩
          have h1 := (hAdm_strip x hx0 hη_le).1
          have h2 : epsStar ≤ (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a := by
            rw [hN_eq]
            have h1a : 1 ≤ 4 * 10 ^ 6 * (1 + a) ^ 6 := by
              have : 1 ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha0]); linarith only [this]
            nlinarith only [hEps, h1a, Nadm.eval_nonneg ha0.le]
          exact h1.trans (by
            have hP_le : epsStar * Δ ≤ (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a * P * Δ :=
              (mul_le_mul_of_nonneg_right h2 hΔ0.le).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN0 hP1) hΔ0.le)
            exact hP_le.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hN0 hP0.le) hΔ0.le) h1x2))
        · rcases le_or_gt x (C.Xc + 1) with hle_Xc | hgt_Xc
          · obtain ⟨hcu, hcv⟩ := hcut_eq_z_on x ⟨hx0, by linarith only [hle_Xc, hXi_ge_Xc]⟩
            rw [hcu, hcv, hz1_zero_ge_xZ x hgt_xZ.le, abs_zero, zero_add]
            have h1 := (hAdm_hotT x hgt_xZ.le).1
            have h2 : Nadm.eval a * epsStar ≤
                (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a := by
              rw [hN_eq]
              have hne : Nadm.eval a * epsStar ≤ 8 * Nadm.eval a * Nadm.eval a := by
                nlinarith only [hEps, Nadm.eval_nonneg ha0.le]
              have hnn : 0 ≤ (4 * 10 ^ 6 * (1 + a) ^ 6) * (8 * Nadm.eval a) := by
                have := Nadm.eval_nonneg ha0.le; positivity
              linarith only [hne, hnn]
            exact h1.trans (by
              have hP_le : Nadm.eval a * epsStar * Δ ≤
                  (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a * P * Δ :=
                (mul_le_mul_of_nonneg_right h2 hΔ0.le).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN0 hP1) hΔ0.le)
              exact hP_le.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hN0 hP0.le) hΔ0.le) h1x2))
          · rcases lt_or_ge x (y₀.Xi ρ C.R) with hlt_Xi | hge_Xi
            · obtain ⟨hcu, hcv⟩ := hcut_eq_z_on x ⟨hx0, hlt_Xi.le⟩
              rw [hcu, hcv, hz1_zero_gt_Xc x hgt_Xc, hAdm_z2_zero x hgt_Xc.le, abs_zero, add_zero]
              exact mul_nonneg (mul_nonneg (mul_nonneg hN0 hP0.le) hΔ0.le) (sq_nonneg _)
            · rcases le_or_gt x (2 * y₀.Xi ρ C.R) with hle_2Xi | hgt_2Xi
              · obtain ⟨hcu, hcv, _, _⟩ := hAnn_bounds x ⟨hge_Xi, hle_2Xi⟩
                have h20 : 20 ≤ (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a := by
                  rw [hN_eq]
                  have hnn1 : 0 ≤ (4 * 10 ^ 6 * (1 + a) ^ 6) * (8 * Nadm.eval a) := by
                    have := Nadm.eval_nonneg ha0.le; positivity
                  have hnn2 : 0 ≤ 8 * Nadm.eval a * Nadm.eval a := by nlinarith only [Nadm.eval_nonneg ha0.le]
                  linarith only [hnn1, hnn2]
                have hsum : |ys.cutVu ν ρ χ F x| + |ys.cutVv ν ρ χ T x| ≤ 2 * Δ * (1 + x) := by linarith only [hcu, hcv]
                exact hsum.trans (by
                  calc 2 * Δ * (1 + x) ≤ 20 * (P * Δ) * (1 + x) ^ 2 :=
                        mul_le_mul (by nlinarith only [hP1, hΔ0]) h1x_le2 (by linarith only [h1x]) (by positivity)
                    _ = 20 * P * Δ * (1 + x) ^ 2 := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h20 hP0.le) hΔ0.le) (sq_nonneg _))
              · obtain ⟨hcu, hcv, _, _⟩ := hFar_zero x hgt_2Xi
                rw [hcu, hcv, abs_zero, add_zero]
                exact mul_nonneg (mul_nonneg (mul_nonneg hN0 hP0.le) hΔ0.le) (sq_nonneg _)
    have hV_eq := cutV_eq_filtW_add Φ.PF hG x
    have hw_c := (hCol_chi .weak (by simp [centralModes])).1 x hx0
    have ha_c := (hCol_chi .amp (by simp [centralModes])).1 x hx0
    have hsq_le : √(1 + x) ≤ (1 + x) ^ 2 :=
      ((Real.sqrt_le_left (by linarith only [h1x])).mpr (by nlinarith only [h1x])).trans h1x_le2
    have hW_tri : |ys.filtWu Φ.PF ρ χ F T hβ x| + |ys.filtWv Φ.PF ρ χ F T hβ x| ≤
        (|ys.cutVu ν ρ χ F x| + |ys.cutVv ν ρ χ T x|) +
        |ys.modeQ Φ.PF ρ χ F T hβ .weak| * (|(Φ.PF.five ys.β hβ).chiU .weak x| + |(Φ.PF.five ys.β hβ).chiV .weak x|) +
        |ys.modeQ Φ.PF ρ χ F T hβ .amp| * (|(Φ.PF.five ys.β hβ).chiU .amp x| + |(Φ.PF.five ys.β hβ).chiV .amp x|) := by
      have h1 : ys.filtWu Φ.PF ρ χ F T hβ x = ys.cutVu ν ρ χ F x -
          (ys.modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five ys.β hβ).chiU .weak x +
           ys.modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five ys.β hβ).chiU .amp x) := by linarith only [hV_eq.1]
      have h2 : ys.filtWv Φ.PF ρ χ F T hβ x = ys.cutVv ν ρ χ T x -
          (ys.modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five ys.β hβ).chiV .weak x +
           ys.modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five ys.β hβ).chiV .amp x) := by linarith only [hV_eq.2]
      rw [h1, h2]
      have a1 := abs_sub (ys.cutVu ν ρ χ F x)
        (ys.modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five ys.β hβ).chiU .weak x +
         ys.modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five ys.β hβ).chiU .amp x)
      have a2 := abs_add_le (ys.modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five ys.β hβ).chiU .weak x)
        (ys.modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five ys.β hβ).chiU .amp x)
      have b1 := abs_sub (ys.cutVv ν ρ χ T x)
        (ys.modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five ys.β hβ).chiV .weak x +
         ys.modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five ys.β hβ).chiV .amp x)
      have b2 := abs_add_le (ys.modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five ys.β hβ).chiV .weak x)
        (ys.modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five ys.β hβ).chiV .amp x)
      rw [abs_mul, abs_mul] at a2 b2; linarith only [a1, a2, b1, b2]
    have hchi_eq_w : |(Φ.PF.five ys.β hβ).chiU .weak x| + |(Φ.PF.five ys.β hβ).chiV .weak x| ≤ Ncol.eval a * (1 + x) ^ 2 := by
      have : (Φ.PF.five ys.β hβ).chiU .weak x = S.chiU .weak x ∧
          (Φ.PF.five ys.β hβ).chiV .weak x = S.chiV .weak x := by subst hyβ₀; exact ⟨rfl, rfl⟩
      rw [this.1, this.2]; exact hw_c.trans (mul_le_mul_of_nonneg_left hsq_le (Ncol.eval_nonneg ha0.le))
    have hchi_eq_a : |(Φ.PF.five ys.β hβ).chiU .amp x| + |(Φ.PF.five ys.β hβ).chiV .amp x| ≤ Ncol.eval a * (1 + x) ^ 2 := by
      have : (Φ.PF.five ys.β hβ).chiU .amp x = S.chiU .amp x ∧
          (Φ.PF.five ys.β hβ).chiV .amp x = S.chiV .amp x := by subst hyβ₀; exact ⟨rfl, rfl⟩
      rw [this.1, this.2]; exact ha_c.trans (mul_le_mul_of_nonneg_left hsq_le (Ncol.eval_nonneg ha0.le))
    have hQ_term : |ys.modeQ Φ.PF ρ χ F T hβ .weak| * (|(Φ.PF.five ys.β hβ).chiU .weak x| + |(Φ.PF.five ys.β hβ).chiV .weak x|) +
        |ys.modeQ Φ.PF ρ χ F T hβ .amp| * (|(Φ.PF.five ys.β hβ).chiU .amp x| + |(Φ.PF.five ys.β hβ).chiV .amp x|) ≤
        Ncol.eval a * P * Δ * (1 + x) ^ 2 := by
      have h1 := add_le_add
        (mul_le_mul_of_nonneg_left hchi_eq_w (abs_nonneg (ys.modeQ Φ.PF ρ χ F T hβ .weak)))
        (mul_le_mul_of_nonneg_left hchi_eq_a (abs_nonneg (ys.modeQ Φ.PF ρ χ F T hβ .amp)))
      have h2 := mul_le_mul_of_nonneg_right hQ' (mul_nonneg (Ncol.eval_nonneg ha0.le) (sq_nonneg (1 + x)))
      linarith only [h1, h2]
    have hCPr_ge : (((N1a6.mul Nadm8).add Nadm1).add (PosPoly.const 20 (by norm_num))).eval a + Ncol.eval a ≤
        CPr₀.eval a := by
      dsimp only [CPr₀]; simp only [PosPoly.eval_smulPos, PosPoly.eval_add, PosPoly.eval_const]
      have h1 : 0 ≤ (N1a6.mul Nadm8).eval a := PosPoly.eval_nonneg _ ha0.le
      have h2 : 0 ≤ Nadm1.eval a := Nadm1.eval_nonneg ha0.le
      have h3 : 0 ≤ Ncol.eval a := Ncol.eval_nonneg ha0.le
      linarith only [h1, h2, h3]
    have hfac := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCPr_ge hP0.le) hΔ0.le) (sq_nonneg (1 + x))
    linarith only [hW_tri, hcut_bd, hQ_term, hfac]
  -- (C) Exact dilation identity `DW = DV - qw Dχ_w - qa Dχ_a` on `x ≥ 0`
  have hDW_eq : ∀ x ≥ 0,
      dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x =
        dilOp (ys.cutVu ν ρ χ F) x -
        ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x -
        ys.modeQ Φ.PF ρ χ F T hβ .amp * dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x ∧
      dilOp (ys.filtWv Φ.PF ρ χ F T hβ) x =
        dilOp (ys.cutVv ν ρ χ T) x -
        ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x -
        ys.modeQ Φ.PF ρ χ F T hβ .amp * dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x := by
    intro x hx0
    rcases hx0.eq_or_lt with rfl | hxpos
    · unfold dilOp; simp
    · have hF0_diff : Differentiable ℝ (F (y.τ s₀)) := by
        have heq : F (y.τ s₀) = F₀ := funext hF_init; rw [heq]; exact hAdm_F0.smooth.differentiable (by simp)
      have hT0_diff : Differentiable ℝ (T (y.τ s₀)) := by
        have heq : T (y.τ s₀) = T₀ := funext hT_init; rw [heq]; exact hAdm_T0.smooth.differentiable (by simp)
      have hχ_diff : Differentiable ℝ (fun t => χ (ys.lam ρ * t)) :=
        ((hχ.1.of_le (by simp)).differentiable one_ne_zero).comp (differentiable_id.const_mul _)
      have hcu_diff : DifferentiableAt ℝ (ys.cutVu ν ρ χ F) x :=
        (hχ_diff x).mul ((((hF0_diff _).comp x (differentiableAt_id.const_mul _)).const_mul _).sub
          (hodeF_y.differentiable (by norm_num) x))
      have hcv_diff : DifferentiableAt ℝ (ys.cutVv ν ρ χ T) x :=
        (hχ_diff x).mul ((((((hT0_diff _).comp x (differentiableAt_id.const_mul _)).sub_const _).const_mul _).sub
          (hodeW_y.differentiable (by norm_num) x)).add_const _)
      have hSteady_y : SteadyProfile (refA ν ys.β) (refMu ν ys.β) ν
          (asmF canonK canonK' ys.β ν (mZero canonK canonK' ys.β ν))
          (asmF' canonK canonK' ys.β ν (mZero canonK canonK' ys.β ν))
          (asmW canonK canonK' ys.β ν (mZero canonK canonK' ys.β ν))
          (asmW' canonK canonK' ys.β ν (mZero canonK canonK' ys.β ν)) := by
        rw [hys_β]; exact hSteady
      have hdw := chi_diff_pos Φ.PF hβ hSteady_y .weak hxpos
      have hda := chi_diff_pos Φ.PF hβ hSteady_y .amp hxpos
      have hfunU : ys.filtWu Φ.PF ρ χ F T hβ = fun t =>
          ys.cutVu ν ρ χ F t -
          ys.modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five ys.β hβ).chiU .weak t -
          ys.modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five ys.β hβ).chiU .amp t :=
        funext fun t => by linarith only [(cutV_eq_filtW_add Φ.PF hG t).1]
      have hfunV : ys.filtWv Φ.PF ρ χ F T hβ = fun t =>
          ys.cutVv ν ρ χ T t -
          ys.modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five ys.β hβ).chiV .weak t -
          ys.modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five ys.β hβ).chiV .amp t :=
        funext fun t => by linarith only [(cutV_eq_filtW_add Φ.PF hG t).2]
      have hdU : deriv (ys.filtWu Φ.PF ρ χ F T hβ) x =
          deriv (ys.cutVu ν ρ χ F) x -
          ys.modeQ Φ.PF ρ χ F T hβ .weak * deriv ((Φ.PF.five ys.β hβ).chiU .weak) x -
          ys.modeQ Φ.PF ρ χ F T hβ .amp * deriv ((Φ.PF.five ys.β hβ).chiU .amp) x := by
        rw [hfunU]; exact ((hcu_diff.hasDerivAt.sub (hdw.1.hasDerivAt.const_mul _)).sub (hda.1.hasDerivAt.const_mul _)).deriv
      have hdV : deriv (ys.filtWv Φ.PF ρ χ F T hβ) x =
          deriv (ys.cutVv ν ρ χ T) x -
          ys.modeQ Φ.PF ρ χ F T hβ .weak * deriv ((Φ.PF.five ys.β hβ).chiV .weak) x -
          ys.modeQ Φ.PF ρ χ F T hβ .amp * deriv ((Φ.PF.five ys.β hβ).chiV .amp) x := by
        rw [hfunV]; exact ((hcv_diff.hasDerivAt.sub (hdw.2.hasDerivAt.const_mul _)).sub (hda.2.hasDerivAt.const_mul _)).deriv
      unfold dilOp; rw [hdU, hdV]; exact ⟨by ring, by ring⟩
  -- Unpack `filteredprepv6_pinned_core` at `ys.β = β₀`
  have hPin_w := hPin_0 ys.β hβ (by rw [hys_β]; exact hb_pin) .weak (by simp [centralModes])
  have hPin_a := hPin_0 ys.β hβ (by rw [hys_β]; exact hb_pin) .amp (by simp [centralModes])
  have hNpin_eq : Npin.eval (refA ν ys.β) = Npin.eval a := congrArg Npin.eval hys_a_ref
  have hNpin0_eq : Npin0.eval (refA ν ys.β) = Npin0.eval a := congrArg Npin0.eval hys_a_ref
  have hgw_eq : gw (refA ν ys.β) = gw a := congrArg gw hys_a_ref
  have hx2_eq : x2Norm (refA ν ys.β) = x2Norm a := congrArg x2Norm hys_a_ref
  -- (D) Pointwise `|DWu| + |DWv| ≤ CD₀ P Δ (1 + x)^4`
  have hDW_glob : ∀ x ≥ 0, |dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x| + |dilOp (ys.filtWv Φ.PF ρ χ F T hβ) x| ≤
      CD₀.eval a * P * Δ * (1 + x) ^ 4 := by
    intro x hx0
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x34 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
    have hd := hDW_eq x hx0
    have htri : |dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x| + |dilOp (ys.filtWv Φ.PF ρ χ F T hβ) x| ≤
        (|dilOp (ys.cutVu ν ρ χ F) x| + |dilOp (ys.cutVv ν ρ χ T) x|) +
        |ys.modeQ Φ.PF ρ χ F T hβ .weak| *
          (|dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x| + |dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x|) +
        |ys.modeQ Φ.PF ρ χ F T hβ .amp| *
          (|dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x| + |dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x|) := by
      rw [hd.1, hd.2]
      have a1 := abs_sub (dilOp (ys.cutVu ν ρ χ F) x - ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x)
        (ys.modeQ Φ.PF ρ χ F T hβ .amp * dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x)
      have a2 := abs_sub (dilOp (ys.cutVu ν ρ χ F) x) (ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x)
      have b1 := abs_sub (dilOp (ys.cutVv ν ρ χ T) x - ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x)
        (ys.modeQ Φ.PF ρ χ F T hβ .amp * dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x)
      have b2 := abs_sub (dilOp (ys.cutVv ν ρ χ T) x) (ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x)
      rw [abs_mul] at a1 a2 b1 b2; linarith only [a1, a2, b1, b2]
    have hpw : |dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x| + |dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x| ≤
        Npin.eval a * (1 + x) ^ 4 := by
      have h1 := hPin_w.2.2.2.2.2.2.2.2.1 x hx0; rw [hNpin_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h1x34 (Npin.eval_nonneg ha0.le))
    have hpa : |dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x| + |dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x| ≤
        Npin.eval a * (1 + x) ^ 4 := by
      have h1 := hPin_a.2.2.2.2.2.2.2.2.1 x hx0; rw [hNpin_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h1x34 (Npin.eval_nonneg ha0.le))
    have hQ_t : |ys.modeQ Φ.PF ρ χ F T hβ .weak| *
          (|dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x| + |dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x|) +
        |ys.modeQ Φ.PF ρ χ F T hβ .amp| *
          (|dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x| + |dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x|) ≤
        Npin.eval a * P * Δ * (1 + x) ^ 4 := by
      have h1 := add_le_add
        (mul_le_mul_of_nonneg_left hpw (abs_nonneg (ys.modeQ Φ.PF ρ χ F T hβ .weak)))
        (mul_le_mul_of_nonneg_left hpa (abs_nonneg (ys.modeQ Φ.PF ρ χ F T hβ .amp)))
      have h2 := mul_le_mul_of_nonneg_right hQ' (mul_nonneg (Npin.eval_nonneg ha0.le) (by positivity : 0 ≤ (1 + x) ^ 4))
      linarith only [h1, h2]
    have hCD_ge : CG₀.eval a + Npin.eval a ≤ CD₀.eval a := by
      dsimp only [CD₀]; simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
      linarith only [Nadm1.eval_nonneg ha0.le, Npin0.eval_nonneg ha0.le, Npin.eval_nonneg ha0.le]
    have hfac := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD_ge hP0.le) hΔ0.le) (by positivity : 0 ≤ (1 + x) ^ 4)
    linarith only [htri, hDV_glob x hx0, hQ_t, hfac]
  -- (E) `prepFnNorm a P C.H C.Jsp C.Kin (DWu / (P Δ)) (DWv / (P Δ)) ≤ CD₀.eval a`
  have hDW_prep : prepFnNorm a P C.H C.Jsp C.Kin
      (fun x => dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x / (P * Δ))
      (fun x => dilOp (ys.filtWv Φ.PF ρ χ F T hβ) x / (P * Δ)) ≤ CD₀.eval a := by
    have hDV_cont : Continuous (dilOp (ys.cutVu ν ρ χ F)) ∧ Continuous (dilOp (ys.cutVv ν ρ χ T)) := by
      have hF0_c2 : ContDiff ℝ 2 (F (y.τ s₀)) := by
        have heq : F (y.τ s₀) = F₀ := funext hF_init; rw [heq]; exact hAdm_F0.smooth.of_le (by simp)
      have hT0_c2 : ContDiff ℝ 2 (T (y.τ s₀)) := by
        have heq : T (y.τ s₀) = T₀ := funext hT_init; rw [heq]; exact hAdm_T0.smooth.of_le (by simp)
      have hχ_c2 : ContDiff ℝ 2 (fun t => χ (ys.lam ρ * t)) :=
        (hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)
      have hcu_c2 : ContDiff ℝ 2 (ys.cutVu ν ρ χ F) :=
        hχ_c2.mul ((contDiff_const.mul (hF0_c2.comp (contDiff_const.mul contDiff_id))).sub hodeF_y)
      have hcv_c2 : ContDiff ℝ 2 (ys.cutVv ν ρ χ T) :=
        hχ_c2.mul ((((contDiff_const.mul ((hT0_c2.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).sub
          hodeW_y).add contDiff_const))
      exact ⟨(continuous_id.mul (hcu_c2.continuous_deriv (by norm_num))).neg,
        (continuous_id.mul (hcv_c2.continuous_deriv (by norm_num))).neg⟩
    have hDV_int : IntegrableOn (fun x => dilOp (ys.cutVu ν ρ χ F) x ^ 2 * gw a x) (Ioi 0) ∧
        IntegrableOn (fun x => dilOp (ys.cutVv ν ρ χ T) x ^ 2 * gw a x) (Ioi 0) := by
      have hdom : IntegrableOn (fun x => (CG₀.eval a * P * Δ) ^ 2 * ((1 + x) ^ (8 : ℝ) * gw 1 x)) (Ioi 0) :=
        (integrableOn_poly_gw' (r := 8) (b := 1) (by norm_num) one_pos).const_mul _
      have hgw_le : ∀ x, gw a x ≤ gw 1 x := fun x => by
        unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [sq_nonneg x, ha1]
      refine ⟨hdom.mono' ((hDV_cont.1.pow 2).mul (continuous_gw a)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)),
        hdom.mono' ((hDV_cont.2.pow 2).mul (continuous_gw a)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))⟩
      · have hx0 := (mem_Ioi.mp hx).le
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        have h1 : |dilOp (ys.cutVu ν ρ χ F) x| ≤ CG₀.eval a * P * Δ * (1 + x) ^ 4 :=
          (le_add_of_nonneg_right (abs_nonneg _)).trans (hDV_glob x hx0)
        have h2 : dilOp (ys.cutVu ν ρ χ F) x ^ 2 ≤ (CG₀.eval a * P * Δ) ^ 2 * (1 + x) ^ (8 : ℝ) := by
          rw [← sq_abs]
          calc |dilOp (ys.cutVu ν ρ χ F) x| ^ 2 ≤ (CG₀.eval a * P * Δ * (1 + x) ^ 4) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = (CG₀.eval a * P * Δ) ^ 2 * (1 + x) ^ (8 : ℕ) := by ring
            _ = (CG₀.eval a * P * Δ) ^ 2 * (1 + x) ^ (8 : ℝ) := by
                rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc dilOp (ys.cutVu ν ρ χ F) x ^ 2 * gw a x
            ≤ ((CG₀.eval a * P * Δ) ^ 2 * (1 + x) ^ (8 : ℝ)) * gw 1 x :=
              mul_le_mul h2 (hgw_le x) (gw_pos a x).le (by positivity)
          _ = (CG₀.eval a * P * Δ) ^ 2 * ((1 + x) ^ (8 : ℝ) * gw 1 x) := by ring
      · have hx0 := (mem_Ioi.mp hx).le
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        have h1 : |dilOp (ys.cutVv ν ρ χ T) x| ≤ CG₀.eval a * P * Δ * (1 + x) ^ 4 :=
          (le_add_of_nonneg_left (abs_nonneg _)).trans (hDV_glob x hx0)
        have h2 : dilOp (ys.cutVv ν ρ χ T) x ^ 2 ≤ (CG₀.eval a * P * Δ) ^ 2 * (1 + x) ^ (8 : ℝ) := by
          rw [← sq_abs]
          calc |dilOp (ys.cutVv ν ρ χ T) x| ^ 2 ≤ (CG₀.eval a * P * Δ * (1 + x) ^ 4) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = (CG₀.eval a * P * Δ) ^ 2 * (1 + x) ^ (8 : ℕ) := by ring
            _ = (CG₀.eval a * P * Δ) ^ 2 * (1 + x) ^ (8 : ℝ) := by
                rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc dilOp (ys.cutVv ν ρ χ T) x ^ 2 * gw a x
            ≤ ((CG₀.eval a * P * Δ) ^ 2 * (1 + x) ^ (8 : ℝ)) * gw 1 x :=
              mul_le_mul h2 (hgw_le x) (gw_pos a x).le (by positivity)
          _ = (CG₀.eval a * P * Δ) ^ 2 * ((1 + x) ^ (8 : ℝ) * gw 1 x) := by ring
    have hexp_big : 1000 * (y₀.Xi ρ C.R + 1) ^ 6 ≤ Real.exp (y₀.Xi ρ C.R) := by
      have h := hXi3_ev (y₀.Xi ρ C.R) (hb_Xi3.trans (hPβ.trans hXi_huge.2))
      rwa [one_mul] at h
    have hx2_DV := init_s0_x2Norm_DV Φ hβ₀ α ha50 hP1 hΔ0 hNadm_eps hXi_ge_Xc hXi_huge.2 hexp_big
      hDV_cont hDV_int hcut_eq_z_ev hz1_zero_gt_Xc hAdm_z2_zero hAdm_g1
      (fun x hx => ⟨(hAnn_bounds x hx).2.2.1, (hAnn_bounds x hx).2.2.2⟩)
      (fun x hx => ⟨(hFar_zero x hx).2.2.1, (hFar_zero x hx).2.2.2⟩)
    have hX2_DW : x2Norm a (fun x => dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x / (P * Δ))
        (fun x => dilOp (ys.filtWv Φ.PF ρ χ F T hβ) x / (P * Δ)) ≤
        (Nadm1.eval a + 1 + Npin0.eval a) / √P := by
      set qw := ys.modeQ Φ.PF ρ χ F T hβ .weak
      set qa := ys.modeQ Φ.PF ρ χ F T hβ .amp
      have hdiv_x2 : x2Norm a (fun x => dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x / (P * Δ))
          (fun x => dilOp (ys.filtWv Φ.PF ρ χ F T hβ) x / (P * Δ)) =
          x2Norm a (dilOp (ys.filtWu Φ.PF ρ χ F T hβ)) (dilOp (ys.filtWv Φ.PF ρ χ F T hβ)) / (P * Δ) :=
        sqrt_integral_div_sq hPΔ0 _ _
      rw [hdiv_x2, div_le_iff₀ hPΔ0]
      have hcongr : x2Norm a (dilOp (ys.filtWu Φ.PF ρ χ F T hβ)) (dilOp (ys.filtWv Φ.PF ρ χ F T hβ)) =
          x2Norm a
            (fun x => (dilOp (ys.cutVu ν ρ χ F) x + (-qw) * dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x) +
              (-qa) * dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x)
            (fun x => (dilOp (ys.cutVv ν ρ χ T) x + (-qw) * dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x) +
              (-qa) * dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x) := by
        unfold x2Norm
        refine congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
        have hd := hDW_eq x (mem_Ioi.mp hx).le; rw [hd.1, hd.2]; ring
      rw [hcongr]
      have hpw_iu : IntegrableOn (fun x => dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x ^ 2 * gw a x) (Ioi 0) := by
        have h := hPin_w.2.2.1; rw [hgw_eq] at h; simpa only [pow_zero, one_mul] using h
      have hpw_iv : IntegrableOn (fun x => dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x ^ 2 * gw a x) (Ioi 0) := by
        have h := hPin_w.2.2.2.1; rw [hgw_eq] at h; simpa only [pow_zero, one_mul] using h
      have hpa_iu : IntegrableOn (fun x => dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x ^ 2 * gw a x) (Ioi 0) := by
        have h := hPin_a.2.2.1; rw [hgw_eq] at h; simpa only [pow_zero, one_mul] using h
      have hpa_iv : IntegrableOn (fun x => dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x ^ 2 * gw a x) (Ioi 0) := by
        have h := hPin_a.2.2.2.1; rw [hgw_eq] at h; simpa only [pow_zero, one_mul] using h
      have hpw_mu : AEStronglyMeasurable (dilOp ((Φ.PF.five ys.β hβ).chiU .weak)) (volume.restrict (Ioi 0)) :=
        hPin_w.1.aestronglyMeasurable measurableSet_Ioi
      have hpw_mv : AEStronglyMeasurable (dilOp ((Φ.PF.five ys.β hβ).chiV .weak)) (volume.restrict (Ioi 0)) :=
        hPin_w.2.1.aestronglyMeasurable measurableSet_Ioi
      have hpa_mu : AEStronglyMeasurable (dilOp ((Φ.PF.five ys.β hβ).chiU .amp)) (volume.restrict (Ioi 0)) :=
        hPin_a.1.aestronglyMeasurable measurableSet_Ioi
      have hpa_mv : AEStronglyMeasurable (dilOp ((Φ.PF.five ys.β hβ).chiV .amp)) (volume.restrict (Ioi 0)) :=
        hPin_a.2.1.aestronglyMeasurable measurableSet_Ioi
      have hsq_c : ∀ {c : ℝ} {f : ℝ → ℝ}, IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) →
          IntegrableOn (fun x => (c * f x) ^ 2 * gw a x) (Ioi 0) := fun {c f} hf =>
        IntegrableOn.congr_fun (hf.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi
      have hadd_i : ∀ {f g : ℝ → ℝ}, IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) →
          IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) →
          AEStronglyMeasurable f (volume.restrict (Ioi 0)) → AEStronglyMeasurable g (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => (f x + g x) ^ 2 * gw a x) (Ioi 0) := fun {f g} hf hg mf mg =>
        ((hf.add hg).const_mul 2).mono' (((mf.add mg).pow 2).mul (continuous_gw a).aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
            have h1 : (f x + g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2) := by nlinarith only [sq_nonneg (f x - g x)]
            have h2 := mul_le_mul_of_nonneg_right h1 (gw_pos a x).le
            dsimp only [Pi.add_apply]; linarith only [h2]))
      have htri1 := Dyn.VI.x2Norm_add_le
        (hadd_i hDV_int.1 (hsq_c (c := -qw) hpw_iu) hDV_cont.1.aestronglyMeasurable (hpw_mu.const_mul (-qw)))
        (hadd_i hDV_int.2 (hsq_c (c := -qw) hpw_iv) hDV_cont.2.aestronglyMeasurable (hpw_mv.const_mul (-qw)))
        (hsq_c (c := -qa) hpa_iu) (hsq_c (c := -qa) hpa_iv)
        (hDV_cont.1.aestronglyMeasurable.add (hpw_mu.const_mul (-qw)))
        (hDV_cont.2.aestronglyMeasurable.add (hpw_mv.const_mul (-qw)))
        (hpa_mu.const_mul (-qa)) (hpa_mv.const_mul (-qa))
      have htri2 := Dyn.VI.x2Norm_add_le hDV_int.1 hDV_int.2 (hsq_c (c := -qw) hpw_iu) (hsq_c (c := -qw) hpw_iv)
        hDV_cont.1.aestronglyMeasurable hDV_cont.2.aestronglyMeasurable (hpw_mu.const_mul (-qw)) (hpw_mv.const_mul (-qw))
      have hx2_cmul : ∀ (c : ℝ) (u v : ℝ → ℝ), x2Norm a (fun x => c * u x) (fun x => c * v x) = |c| * x2Norm a u v :=
        fun c u v => by
          unfold x2Norm
          have heq : (fun x => ((c * u x) ^ 2 + (c * v x) ^ 2) * gw a x) =
              fun x => c ^ 2 * ((u x ^ 2 + v x ^ 2) * gw a x) := funext fun x => by ring
          rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
      rw [hx2_cmul, abs_neg] at htri1 htri2
      have hpw_x2 : x2Norm a (dilOp ((Φ.PF.five ys.β hβ).chiU .weak)) (dilOp ((Φ.PF.five ys.β hβ).chiV .weak)) ≤
          Npin0.eval a / √P := by
        have h := hPin_w.2.2.2.2.2.2.2.1; rw [hx2_eq, hNpin0_eq, hys_P_ref] at h; simpa only [pow_zero, one_mul] using h
      have hpa_x2 : x2Norm a (dilOp ((Φ.PF.five ys.β hβ).chiU .amp)) (dilOp ((Φ.PF.five ys.β hβ).chiV .amp)) ≤
          Npin0.eval a / √P := by
        have h := hPin_a.2.2.2.2.2.2.2.1; rw [hx2_eq, hNpin0_eq, hys_P_ref] at h; simpa only [pow_zero, one_mul] using h
      have hQ_x2 : |qw| * x2Norm a (dilOp ((Φ.PF.five ys.β hβ).chiU .weak)) (dilOp ((Φ.PF.five ys.β hβ).chiV .weak)) +
          |qa| * x2Norm a (dilOp ((Φ.PF.five ys.β hβ).chiU .amp)) (dilOp ((Φ.PF.five ys.β hβ).chiV .amp)) ≤
          Npin0.eval a * √P * Δ := by
        have h1 := add_le_add (mul_le_mul_of_nonneg_left hpw_x2 (abs_nonneg qw))
          (mul_le_mul_of_nonneg_left hpa_x2 (abs_nonneg qa))
        have h2 : (|qw| + |qa|) * (Npin0.eval a / √P) ≤ (P * Δ) * (Npin0.eval a / √P) :=
          mul_le_mul_of_nonneg_right hQ' (div_nonneg (Npin0.eval_nonneg ha0.le) (Real.sqrt_nonneg _))
        have h3 : (P * Δ) * (Npin0.eval a / √P) = Npin0.eval a * √P * Δ := by
          have hsP : √P ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
          field_simp [hsP]; rw [Real.sq_sqrt hP0.le]; ring
        linarith only [h1, h2, h3]
      have hrew : (Nadm1.eval a + 1 + Npin0.eval a) / √P * (P * Δ) =
          (Nadm1.eval a + 1 + Npin0.eval a) * √P * Δ := by
        have hsP : √P ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
        field_simp [hsP]; rw [Real.sq_sqrt hP0.le]
      rw [hrew]; linarith only [htri1, htri2, hx2_DV, hQ_x2]
    have hSup03_DW : ∀ x ∈ Icc (0 : ℝ) 3,
        |dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x / (P * Δ)| +
        |dilOp (ys.filtWv Φ.PF ρ χ F T hβ) x / (P * Δ)| ≤ Nadm1.eval a + Npin.eval a := by
      intro x hx
      rw [abs_div, abs_div, abs_of_pos hPΔ0, ← add_div, div_le_iff₀ hPΔ0]
      have hd := hDW_eq x hx.1
      have hDV_03 : |dilOp (ys.cutVu ν ρ χ F) x| + |dilOp (ys.cutVv ν ρ χ T) x| ≤ Nadm1.eval a * P * Δ := by
        rcases hx.1.eq_or_lt with rfl | hxpos
        · unfold dilOp; simp only [zero_mul, neg_zero, abs_zero, add_zero]
          exact mul_nonneg (mul_nonneg (Nadm1.eval_nonneg ha0.le) hP0.le) hΔ0.le
        · have hev := hcut_eq_z_ev x ⟨hxpos, by linarith only [hx.2, hXi_ge9]⟩
          unfold dilOp; rw [hev.1.deriv_eq, hev.2.deriv_eq]
          exact (hAdm_g2 x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNadm_eps hP0.le) hΔ0.le)
      have hpw03 : |dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x| + |dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x| ≤ Npin.eval a := by
        have h := hPin_w.2.2.2.2.2.2.2.2.2.1 x hx; rwa [hNpin_eq] at h
      have hpa03 : |dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x| + |dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x| ≤ Npin.eval a := by
        have h := hPin_a.2.2.2.2.2.2.2.2.2.1 x hx; rwa [hNpin_eq] at h
      have htri : |dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x| + |dilOp (ys.filtWv Φ.PF ρ χ F T hβ) x| ≤
          (|dilOp (ys.cutVu ν ρ χ F) x| + |dilOp (ys.cutVv ν ρ χ T) x|) +
          (|ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp|) * Npin.eval a := by
        rw [hd.1, hd.2]
        have a1 := abs_sub (dilOp (ys.cutVu ν ρ χ F) x - ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x)
          (ys.modeQ Φ.PF ρ χ F T hβ .amp * dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x)
        have a2 := abs_sub (dilOp (ys.cutVu ν ρ χ F) x) (ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x)
        have b1 := abs_sub (dilOp (ys.cutVv ν ρ χ T) x - ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x)
          (ys.modeQ Φ.PF ρ χ F T hβ .amp * dilOp ((Φ.PF.five ys.β hβ).chiV .amp) x)
        have b2 := abs_sub (dilOp (ys.cutVv ν ρ χ T) x) (ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiV .weak) x)
        rw [abs_mul] at a1 a2 b1 b2
        have h1 := mul_le_mul_of_nonneg_left hpw03 (abs_nonneg (ys.modeQ Φ.PF ρ χ F T hβ .weak))
        have h2 := mul_le_mul_of_nonneg_left hpa03 (abs_nonneg (ys.modeQ Φ.PF ρ χ F T hβ .amp))
        linarith only [a1, a2, b1, b2, h1, h2]
      linarith only [htri, hDV_03, mul_le_mul_of_nonneg_right hQ' (Npin.eval_nonneg ha0.le)]
    have hTail_DW : ∀ x ≥ 1 + (C.Kin * Real.log P - innerC0) / P,
        (1 + x) ^ (-C.Jsp) * |dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x / (P * Δ)| ≤ (1 + Npin.eval a) * P ^ (-C.H) := by
      intro x hx
      have hKin_ge1 : 1 ≤ cutPoint C.Kin P := by
        unfold cutPoint
        have hKin_pos : 0 < C.Kin := by linarith only [hKin, C.hH]
        have hnum : 0 ≤ C.Kin * Real.log P - innerC0 := by nlinarith only [hKin_pos, hKin, C.hH, hlogP_ge10, innerC0_bounds.2]
        linarith only [div_nonneg hnum hP0.le]
      have hx1 : 1 ≤ x := hKin_ge1.trans hx
      have hx0 : 0 ≤ x := by linarith only [hx1]
      have h1x : 1 ≤ 1 + x := by linarith only [hx0]
      have hDVu_tail : (1 + x) ^ (-C.Jsp) * |dilOp (ys.cutVu ν ρ χ F) x| ≤ P ^ (-C.H) * P * Δ := by
        rcases lt_or_ge x (y₀.Xi ρ C.R) with hlt | hge
        · have hz1_ev : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] 0 := by
            have hev := (hcut_eq_z_ev x ⟨by linarith only [hx1], hlt⟩).1
            have hKin_gt : 2 * C.Kf + 2 < C.Kin := by linarith only [C.hKh, lt_trans C.hKhg C.hKin_gt_Kg]
            have hlt_cut : cutPoint (2 * C.Kf + 2) P < cutPoint C.Kin P := by
              unfold cutPoint
              have : (2 * C.Kf + 2) * Real.log P < C.Kin * Real.log P :=
                mul_lt_mul_of_pos_right hKin_gt (by linarith only [hlogP_ge10])
              have hdiv := div_lt_div_of_pos_right (show (2 * C.Kf + 2) * Real.log P - innerC0 < C.Kin * Real.log P - innerC0 by linarith only [this]) hP0
              linarith only [hdiv]
            filter_upwards [hev, Ioi_mem_nhds (lt_of_lt_of_le hlt_cut hx)] with t ht hgt
            rw [ht]
            have hgt' : cutPoint (2 * C.Kf + 2) P < t := hgt
            have hη : 2 * C.Kf * Real.log P + 2 ≤ etaCoord P t := by
              have h1 : etaCoord P (cutPoint (2 * C.Kf + 2) P) = (2 * C.Kf + 2) * Real.log P := by
                unfold etaCoord cutPoint; field_simp [hP0.ne']; ring
              have h2 : etaCoord P (cutPoint (2 * C.Kf + 2) P) ≤ etaCoord P t := by unfold etaCoord; nlinarith only [hgt', hP0]
              nlinarith only [h1, h2, hlogP_ge10]
            have ht0 : 0 ≤ t := by
              have : 1 ≤ cutPoint (2 * C.Kf + 2) P := by
                unfold cutPoint; have : 0 ≤ (2 * C.Kf + 2) * Real.log P - innerC0 := by
                  nlinarith only [C.hKf, hlogP_ge10, innerC0_bounds.2]
                linarith only [div_nonneg this hP0.le]
              linarith only [this, hgt']
            exact hAdm_hot_fuel t ht0 hη
          have hdu : dilOp (ys.cutVu ν ρ χ F) x = 0 := by unfold dilOp; rw [hz1_ev.deriv_eq]; simp
          rw [hdu, abs_zero, mul_zero]; positivity
        · rcases le_or_gt x (2 * y₀.Xi ρ C.R) with hle | hgt
          · have h1 := (hAnn_bounds x ⟨hge, hle⟩).2.2.1
            have h1x_le : (1 + x) ^ (-C.Jsp) * (1 + x) ≤ 1 := by
              calc (1 + x) ^ (-C.Jsp) * (1 + x) = (1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (1 + x) ^ (-C.Jsp + 1) := (Real.rpow_add (by linarith only [h1x]) _ _).symm
                _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [C.hJsp])
            calc (1 + x) ^ (-C.Jsp) * |dilOp (ys.cutVu ν ρ χ F) x|
                ≤ (1 + x) ^ (-C.Jsp) * (P ^ (-C.H) * P * Δ * (1 + x)) :=
                  mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith only [h1x]) _)
              _ = ((1 + x) ^ (-C.Jsp) * (1 + x)) * (P ^ (-C.H) * P * Δ) := by ring
              _ ≤ 1 * (P ^ (-C.H) * P * Δ) := mul_le_mul_of_nonneg_right h1x_le (by positivity)
              _ = P ^ (-C.H) * P * Δ := one_mul _
          · rw [(hFar_zero x hgt).2.2.1, abs_zero, mul_zero]; positivity
      have hpw_t : |dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x| ≤ Npin.eval a * P ^ (-C.H) * (1 + x) ^ 3 := by
        have h := hPin_w.2.2.2.2.2.2.2.2.2.2.1 x (by rw [hys_P_ref]; exact hx); rwa [hNpin_eq, hys_P_ref] at h
      have hpa_t : |dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x| ≤ Npin.eval a * P ^ (-C.H) * (1 + x) ^ 3 := by
        have h := hPin_a.2.2.2.2.2.2.2.2.2.2.1 x (by rw [hys_P_ref]; exact hx); rwa [hNpin_eq, hys_P_ref] at h
      have h1x_3J : (1 + x) ^ (-C.Jsp) * (1 + x) ^ 3 ≤ 1 := by
        calc (1 + x) ^ (-C.Jsp) * (1 + x) ^ 3 = (1 + x) ^ (-C.Jsp) * (1 + x) ^ (3 : ℝ) := by
              rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          _ = (1 + x) ^ (-C.Jsp + 3) := (Real.rpow_add (by linarith only [h1x]) _ _).symm
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [C.hJsp])
      have hd := (hDW_eq x hx0).1
      rw [abs_div, abs_of_pos hPΔ0, ← mul_div_assoc, div_le_iff₀ hPΔ0]
      have htri : |dilOp (ys.filtWu Φ.PF ρ χ F T hβ) x| ≤ |dilOp (ys.cutVu ν ρ χ F) x| +
          (|ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp|) *
            (Npin.eval a * P ^ (-C.H) * (1 + x) ^ 3) := by
        rw [hd]
        have a1 := abs_sub (dilOp (ys.cutVu ν ρ χ F) x - ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x)
          (ys.modeQ Φ.PF ρ χ F T hβ .amp * dilOp ((Φ.PF.five ys.β hβ).chiU .amp) x)
        have a2 := abs_sub (dilOp (ys.cutVu ν ρ χ F) x) (ys.modeQ Φ.PF ρ χ F T hβ .weak * dilOp ((Φ.PF.five ys.β hβ).chiU .weak) x)
        rw [abs_mul] at a1 a2
        have h1 := mul_le_mul_of_nonneg_left hpw_t (abs_nonneg (ys.modeQ Φ.PF ρ χ F T hβ .weak))
        have h2 := mul_le_mul_of_nonneg_left hpa_t (abs_nonneg (ys.modeQ Φ.PF ρ χ F T hβ .amp))
        linarith only [a1, a2, h1, h2]
      have hQ_t : (1 + x) ^ (-C.Jsp) * ((|ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp|) *
          (Npin.eval a * P ^ (-C.H) * (1 + x) ^ 3)) ≤ Npin.eval a * P ^ (-C.H) * (P * Δ) := by
        have h1 : (1 + x) ^ (-C.Jsp) * ((|ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp|) *
            (Npin.eval a * P ^ (-C.H) * (1 + x) ^ 3)) =
            ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 3) *
            ((|ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp|) * (Npin.eval a * P ^ (-C.H))) := by ring
        rw [h1]
        calc ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 3) *
              ((|ys.modeQ Φ.PF ρ χ F T hβ .weak| + |ys.modeQ Φ.PF ρ χ F T hβ .amp|) * (Npin.eval a * P ^ (-C.H)))
            ≤ 1 * ((P * Δ) * (Npin.eval a * P ^ (-C.H))) :=
              mul_le_mul h1x_3J (mul_le_mul_of_nonneg_right hQ' (mul_nonneg (Npin.eval_nonneg ha0.le) (Real.rpow_nonneg hP0.le _)))
                (by positivity [Npin.eval_nonneg ha0.le]) zero_le_one
          _ = Npin.eval a * P ^ (-C.H) * (P * Δ) := by ring
      have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (show 0 ≤ 1 + x by linarith only [h1x]) (-C.Jsp))
      have hrew_t : P ^ (-C.H) * P * Δ = P ^ (-C.H) * (P * Δ) := by ring
      linarith only [hmul, hDVu_tail, hQ_t, hrew_t]
    have hprep := prepNorm_le (H := C.H) hP0.le hX2_DW hSup03_DW hTail_DW
    have hPP : P ^ C.H * P ^ (-C.H) = 1 := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
    have hsP : √P * ((Nadm1.eval a + 1 + Npin0.eval a) / √P) = Nadm1.eval a + 1 + Npin0.eval a := by
      have : √P ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'; field_simp [this]
    have hTail_eq : P ^ C.H * ((1 + Npin.eval a) * P ^ (-C.H)) = 1 + Npin.eval a := by
      calc P ^ C.H * ((1 + Npin.eval a) * P ^ (-C.H)) = (1 + Npin.eval a) * (P ^ C.H * P ^ (-C.H)) := by ring
        _ = 1 + Npin.eval a := by rw [hPP, mul_one]
    have hCD_ge : (Nadm1.eval a + 1 + Npin0.eval a) + (Nadm1.eval a + Npin.eval a) + (1 + Npin.eval a) ≤ CD₀.eval a := by
      dsimp only [CD₀]; simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
      have hCG_ge : 2 * Nadm1.eval a + 4 ≤ CG₀.eval a := by
        rw [hCG0_eq]; nlinarith only [C.five_lt_Xc, Nadm1.eval_nonneg ha0.le]
      linarith only [hCG_ge, Nadm1.eval_nonneg ha0.le, Npin0.eval_nonneg ha0.le, Npin.eval_nonneg ha0.le]
    exact hprep.trans (by rw [hsP, hTail_eq]; exact hCD_ge)
  have hΔ_eq : deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) = Δ := by
    rw [show (y.state s₀).a ν = a from hys_a, hyβ₀]
  have hP_eq : (y.state s₀).P ν = P := hys_P
  have ha_eq : (y.state s₀).a ν = a := hys_a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [hΔ_eq, ha_eq, hP_eq]
  · intro x hx; rw [hΔ_eq, ha_eq, hP_eq]; exact hDW_glob x hx
  · intro x hx; rw [hΔ_eq, ha_eq, hP_eq]; exact hW_glob x hx
  · intro x hx; rw [hΔ_eq, ha_eq, hP_eq]; exact hDV_glob x hx

end ThermoBlowup.Dyn.Final.C
