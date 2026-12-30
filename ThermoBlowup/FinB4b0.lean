/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 4b): B2 Headline `uc8:forcing` (`uc8_forcing_final`)

Adapts `DynVIIB3c2.uc8_forcing_of` to consume:
- SEAMS S6 `FinStmt1.fimiv7_residues_final_statement` (`FinK8b.fimiv7_residues_final`), supplying
  `IsPrepFinite P C.Jsp C.Kout` on all 10 frame-forcing terms,
- SEAMS S12 `fasttransferv4_contour_boundedM_final` (`FinB3a`) + `uc8_E3frame_continuous_final` (`FinB3b`),
- fixed-`C` `S.unstableparamv4_rows_at` (`FinB4a`) in exact paper cut order (`6 ≤ H → ∃ K₀, K₀ ≤ C.Kin`),
- Track K's `FinK5.fimiv7_P32_final`, `FinK5.filteredprepv6_pinned_exists_cut_final`, and `KernelWindow`.
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynVIIB3c1

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section ForcingFinal


lemma abs_add3_le (x1 x2 x3 : ℝ) : |x1 + x2 + x3| ≤ |x1| + |x2| + |x3| := by
  have t1 := abs_add_le (x1 + x2) x3
  have t2 := abs_add_le x1 x2
  linarith only [t1, t2]

lemma abs_sum11_le (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) :
    |((((((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) + x8) + x9) - x10) + x11)| ≤
      |x1| + |x2| + |x3| + (|x4| + |x6|) + |x5| + |x7| + |x8| + |x9| + |x10| + |x11| := by
  have t1 := abs_add_le (((((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) + x8) + x9) - x10) x11
  have t2 := abs_sub ((((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) + x8) + x9) x10
  have t3 := abs_add_le (((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) + x8) x9
  have t4 := abs_add_le ((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) x8
  have t5 := abs_add_le (((((x1 + x2) - x3) + x4) - x5) + x6) x7
  have t6 := abs_add_le ((((x1 + x2) - x3) + x4) - x5) x6
  have t7 := abs_sub (((x1 + x2) - x3) + x4) x5
  have t8 := abs_add_le ((x1 + x2) - x3) x4
  have t9 := abs_sub (x1 + x2) x3
  have t10 := abs_add_le x1 x2
  linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

/-- Trivial `IsPrepFinite` for the zero pair `(0, 0)`. -/
lemma isPrepFinite_zero_b4 (P J K : ℝ) :
    IsPrepFinite P J K (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) :=
  ⟨⟨0, fun _ _ => by simp⟩, ⟨0, fun _ _ => by simp⟩⟩

/-- Standalone helper: `IsPrepFinite P C.Jsp C.Kin` for `(cutResU', cutResV')` along a sharp-tube slice. -/
lemma cutRes_isPrepFinite_b4 {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ s : ℝ} {Np₀ Nprof : PosPoly}
    (hχ : IsPhysCutoff C.R χ)
    (hE_c : Continuous (profEvalE ν (y.β s)))
    (hf_c : Continuous (profF ν (y.β s)))
    (hyh_c : Continuous ((y.state s).yh ν))
    (hZu_c1 : ContDiff ℝ 1 ((y.state s).rawZu ν ρ F))
    (hZv_c1 : ContDiff ℝ 1 ((y.state s).rawZv ν ρ T))
    (hVu_c : Continuous ((y.state s).cutVu ν ρ χ F))
    (hVv_c : Continuous ((y.state s).cutVv ν ρ χ T))
    (hFa_pt : ∀ x ≥ 0, |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤
      Np₀.eval (refA ν (y.β s)) * refP ν (y.β s) * (1 + x))
    (hP32_2 : ∀ x ≥ 0, |refF0U ν (y.β s) x| + |refSdotU ν (y.β s) x| + |refSdotV ν (y.β s) x| +
      |(y.state s).yh ν x| ≤ Nprof.eval (refA ν (y.β s)) * (refP ν (y.β s)) ^ 2 * (1 + x) ^ 2)
    (ha0 : 0 < refA ν (y.β s)) (hP0 : 0 < refP ν (y.β s)) (hμ0 : 0 < (y.state s).mu ν)
    (he_nn : 0 ≤ (y.state s).speedE ν ρ) (hε_nn : 0 ≤ (y.state s).eps ν ρ)
    (hcutKin0 : 0 ≤ cutPoint C.Kin (refP ν (y.β s))) :
    IsPrepFinite (refP ν (y.β s)) C.Jsp C.Kin
      (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) := by
  let ys := y.state s
  let β := y.β s
  let a := refA ν β
  let P := refP ν β
  let c := y.cVelOn ν (Icc s₀ s₁) s
  let e := ys.speedE ν ρ
  let μ := ys.mu ν
  let ε := ys.eps ν ρ
  have hμ0 : 0 < μ := hμ0
  have he_nn : 0 ≤ e := he_nn
  have hε_nn : 0 ≤ ε := hε_nn
  have hP32_s2 : ∀ x ≥ 0, |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤
      Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := hP32_2
  have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
  have hχ_cs : ∀ x, 2 * ys.Xi ρ C.R + 1 ≤ |x| →
      χ (ys.lam ρ * x) = 0 ∧ deriv χ (ys.lam ρ * x) = 0 ∧ deriv (deriv χ) (ys.lam ρ * x) = 0 := fun x hx => by
    have hopen : IsOpen {z : ℝ | 2 * C.R < |z|} := isOpen_lt continuous_const continuous_abs
    have hgt : 2 * C.R < |ys.lam ρ * x| := by
      rw [abs_mul, abs_of_pos hlam0]
      have h1 : 2 * C.R / ys.lam ρ < |x| := by
        have : 2 * ys.Xi ρ C.R = 2 * C.R / ys.lam ρ := by unfold ChartState.Xi; ring
        linarith only [this, hx]
      exact (div_lt_iff₀ hlam0).mp h1 |>.trans_eq (mul_comm _ _)
    have h0 : χ (ys.lam ρ * x) = 0 := hχ.2.2.2.2 _ hgt.le
    have hev1 : χ =ᶠ[𝓝 (ys.lam ρ * x)] (fun _ => 0) := Filter.eventually_of_mem (hopen.mem_nhds hgt) fun z hz => hχ.2.2.2.2 z hz.le
    have hev2 : deriv χ =ᶠ[𝓝 (ys.lam ρ * x)] (fun _ => 0) := Filter.eventually_of_mem (hopen.mem_nhds hgt) fun z hz => by
      have h' : χ =ᶠ[𝓝 z] (fun _ => 0) := Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => hχ.2.2.2.2 w hw.le
      rw [h'.deriv_eq, deriv_const]
    exact ⟨h0, by rw [hev1.deriv_eq, deriv_const], by rw [hev2.deriv_eq, deriv_const]⟩
  have hχ'_c : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
    (hχ.1.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
  have hχ''_c : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) := by
    have h2 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp (hχ.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞))).2.2
    exact (h2.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
  have hdiffU_c : Continuous (fun x => -(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
      2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) :=
    (continuous_const.mul (((continuous_const.mul hχ''_c).mul hZu_c1.continuous).add
      ((continuous_const.mul hχ'_c).mul (hZu_c1.continuous_deriv (by norm_num))))).neg
  have hdiffV_c : Continuous (fun x => -(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
      2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) :=
    (((continuous_const.mul hχ''_c).mul hZv_c1.continuous).add
      ((continuous_const.mul hχ'_c).mul (hZv_c1.continuous_deriv (by norm_num)))).neg
  have hnl_c : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
      Continuous (nonlinExpOnlyU ν β u v) ∧ Continuous (nonlinExpOnlyV ν β u v) ∧
      Continuous (lawRemLhU ν ρ ys u v) ∧ Continuous (lawRemLhV ν ρ ys u v) := fun u v hu hv => by
    have hQB : Continuous (fun x => lawQB ρ (ys.B ρ) (ys.yh ν x + v x)) := by
      unfold lawQB
      exact ((continuous_const.mul ((((continuous_const.add ((hyh_c.add hv).div_const _)).pow ρ).sub continuous_const))).sub
        (hyh_c.add hv))
    refine ⟨(hE_c.mul ((hf_c.mul (((Real.continuous_exp.comp hv).sub continuous_const).sub hv)).add
        (hu.mul ((Real.continuous_exp.comp hv).sub continuous_const)))).neg,
      (continuous_const.mul hE_c).mul ((hf_c.mul (((Real.continuous_exp.comp hv).sub continuous_const).sub hv)).add
        (hu.mul ((Real.continuous_exp.comp hv).sub continuous_const))),
      (((hE_c.mul (hf_c.add hu)).mul (Real.continuous_exp.comp hv)).mul
        ((Real.continuous_exp.comp hQB).sub continuous_const)).neg,
      (((continuous_const.mul hE_c).mul (hf_c.add hu)).mul (Real.continuous_exp.comp hv)).mul
        ((Real.continuous_exp.comp hQB).sub continuous_const)⟩
  have hχ_c : Continuous (fun x => χ (ys.lam ρ * x)) := hχ.1.continuous.comp (continuous_const.mul continuous_id)
  have hnlV := hnl_c _ _ hVu_c hVv_c; have hnlZ := hnl_c _ _ hZu_c1.continuous hZv_c1.continuous
  have hcommU_c : Continuous (nonlinCommU ν ρ χ F T ys) :=
    ((hχ_c.mul hnlZ.1).sub hnlV.1).add (hχ_c.mul (hnlZ.2.2.1.sub hnlV.2.2.1))
  have hcommV_c : Continuous (nonlinCommV ν ρ χ F T ys) :=
    ((hχ_c.mul hnlZ.2.1).sub hnlV.2.1).add (hχ_c.mul (hnlZ.2.2.2.sub hnlV.2.2.2))
  let Kbox := Icc (-(2 * ys.Xi ρ C.R + 1)) (2 * ys.Xi ρ C.R + 1)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hdiffU_c.abs.add hcommU_c.abs).add (hdiffV_c.abs.add hcommV_c.abs)).continuousOn (s := Kbox)
  let Mtot : ℝ := max M1 0 + 2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1))
  have hMtot_nn : 0 ≤ Mtot := by
    have := Np₀.eval_nonneg ha0.le; have := Nprof.eval_nonneg ha0.le; positivity
  refine isPrepFinite_of_poly4 C.hJsp hcutKin0 hMtot_nn fun x hx => ?_
  have h1x : 1 ≤ 1 + x := by linarith only [hx]
  have h1x_2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
  have h1x_1 : 1 + x ≤ (1 + x) ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ h1x (by norm_num : 1 ≤ 4)
  have h1_4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ h1x
  have hcs_bd : |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
        2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| + |nonlinCommU ν ρ χ F T ys x| +
      |-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
        2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)| + |nonlinCommV ν ρ χ F T ys x| ≤ max M1 0 := by
    by_cases hle : |x| ≤ 2 * ys.Xi ρ C.R + 1
    · have hm := hM1 x (abs_le.mp hle)
      have hm' : |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| + |nonlinCommU ν ρ χ F T ys x| +
          (|-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)| + |nonlinCommV ν ρ χ F T ys x|) ≤ M1 :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Pi.add_apply] using hm)
      linarith only [hm', le_max_left M1 0]
    · obtain ⟨hχ0, hχ'0, hχ''0⟩ := hχ_cs x (le_of_not_ge hle)
      have hV0u : ys.cutVu ν ρ χ F x = 0 := by unfold ChartState.cutVu; rw [hχ0, zero_mul]
      have hV0v : ys.cutVv ν ρ χ T x = 0 := by unfold ChartState.cutVv; rw [hχ0, zero_mul]
      have hcu0 : nonlinCommU ν ρ χ F T ys x = 0 := by
        unfold nonlinCommU nonlinExpOnlyU; dsimp only; rw [hχ0, hV0u, hV0v, Real.exp_zero]; ring
      have hcv0 : nonlinCommV ν ρ χ F T ys x = 0 := by
        unfold nonlinCommV nonlinExpOnlyV; dsimp only; rw [hχ0, hV0u, hV0v, Real.exp_zero]; ring
      rw [hχ'0, hχ''0, hcu0, hcv0]; simp
  have h1χ : |1 - χ (ys.lam ρ * x)| ≤ 1 := by
    have h := hχ.2.2.1 (ys.lam ρ * x); rw [abs_of_nonneg (by linarith only [h.2])]; linarith only [h.1]
  have hFa_b := hFa_pt x hx
  have hP32_b : |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 :=
    hP32_s2 x hx
  have hfar_u : |(1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
        e * (refF0U ν β x - refSdotU ν β x))| ≤
      (|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1χ).trans ?_
    have htri : |c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x + e * (refF0U ν β x - refSdotU ν β x)| ≤
        |c| * |refFaU ν β x| + 2 * μ * |ys.b| * |refF0U ν β x| + e * (|refF0U ν β x| + |refSdotU ν β x|) := by
      have t1 := abs_add_le (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x) (e * (refF0U ν β x - refSdotU ν β x))
      have t2 := abs_add_le (c * refFaU ν β x) (2 * μ * ys.b * refF0U ν β x)
      have t3 := abs_sub (refF0U ν β x) (refSdotU ν β x)
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ0, abs_of_nonneg he_nn] at t1 t2
      nlinarith only [t1, t2, t3, he_nn]
    have ha1' : |refFaU ν β x| ≤ Np₀.eval a * P * (1 + x) ^ 4 :=
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hFa_b).trans
        (mul_le_mul_of_nonneg_left h1x_1 (mul_nonneg (Np₀.eval_nonneg ha0.le) hP0.le))
    have ha2' : |refF0U ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 4 :=
      (by linarith only [hP32_b, abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x), abs_nonneg (ys.yh ν x)] :
        |refF0U ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2).trans
        (mul_le_mul_of_nonneg_left h1x_2 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
    have ha3' : |refF0U ν β x| + |refSdotU ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 4 :=
      (by linarith only [hP32_b, abs_nonneg (refSdotV ν β x), abs_nonneg (ys.yh ν x)] :
        |refF0U ν β x| + |refSdotU ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2).trans
        (mul_le_mul_of_nonneg_left h1x_2 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
    calc |c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x + e * (refF0U ν β x - refSdotU ν β x)|
        ≤ |c| * (Np₀.eval a * P * (1 + x) ^ 4) + 2 * μ * |ys.b| * (Nprof.eval a * P ^ 2 * (1 + x) ^ 4) +
            e * (Nprof.eval a * P ^ 2 * (1 + x) ^ 4) := by
          have m1 := mul_le_mul_of_nonneg_left ha1' (abs_nonneg c)
          have m2 := mul_le_mul_of_nonneg_left ha2' (by positivity : 0 ≤ 2 * μ * |ys.b|)
          have m3 := mul_le_mul_of_nonneg_left ha3' he_nn
          linarith only [htri, m1, m2, m3]
      _ = (|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 := by ring
  have hfar_v : |(1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x)| ≤
      (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1χ).trans ?_
    have htri : |c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x| ≤
        |c| * |refFaV ν β x| + ε * |ys.yh ν x| + e * |refSdotV ν β x| := by
      have t1 := abs_sub (c * refFaV ν β x + ε * ys.yh ν x) (e * refSdotV ν β x)
      have t2 := abs_add_le (c * refFaV ν β x) (ε * ys.yh ν x)
      simp only [abs_mul, abs_of_nonneg hε_nn, abs_of_nonneg he_nn] at t1 t2
      linarith only [t1, t2]
    have ha1' : |refFaV ν β x| ≤ Np₀.eval a * P * (1 + x) ^ 4 :=
      (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hFa_b).trans
        (mul_le_mul_of_nonneg_left h1x_1 (mul_nonneg (Np₀.eval_nonneg ha0.le) hP0.le))
    have ha2' : |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 4 :=
      (by linarith only [hP32_b, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x)] :
        |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2).trans
        (mul_le_mul_of_nonneg_left h1x_2 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
    have ha3' : |refSdotV ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 4 :=
      (by linarith only [hP32_b, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x), abs_nonneg (ys.yh ν x)] :
        |refSdotV ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2).trans
        (mul_le_mul_of_nonneg_left h1x_2 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
    calc |c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x|
        ≤ |c| * (Np₀.eval a * P * (1 + x) ^ 4) + ε * (Nprof.eval a * P ^ 2 * (1 + x) ^ 4) +
            e * (Nprof.eval a * P ^ 2 * (1 + x) ^ 4) := by
          have m1 := mul_le_mul_of_nonneg_left ha1' (abs_nonneg c)
          have m2 := mul_le_mul_of_nonneg_left ha2' hε_nn
          have m3 := mul_le_mul_of_nonneg_left ha3' he_nn
          linarith only [htri, m1, m2, m3]
      _ = (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 := by ring
  have hcu_tri : |y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| ≤
      |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
        2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| + |nonlinCommU ν ρ χ F T ys x| +
      |(1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
        e * (refF0U ν β x - refSdotU ν β x))| := by
    have heq : y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x =
        (-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)) + nonlinCommU ν ρ χ F T ys x) -
        (1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
          e * (refF0U ν β x - refSdotU ν β x)) := by
      unfold ChartTraj.cutResU' nonlinCommU; dsimp only [ys, c, e, μ, β, ChartState.mu]
      have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq]; ring
    rw [heq]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcv_tri : |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x| ≤
      |-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
        2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)| + |nonlinCommV ν ρ χ F T ys x| +
      |(1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x)| := by
    have heq : y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x =
        (-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x) + nonlinCommV ν ρ χ F T ys x) -
        (1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x) := by
      unfold ChartTraj.cutResV' nonlinCommV; dsimp only [ys, c, e, ε, β]
      have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq]; ring
    rw [heq]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hM1_4 : max M1 0 ≤ max M1 0 * (1 + x) ^ 4 := le_mul_of_one_le_right (le_max_right _ _) h1_4
  have hfar_sum : (|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) +
        (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2)) ≤
      2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1)) := by
    have h1 := Np₀.eval_nonneg ha0.le; have h2 := Nprof.eval_nonneg ha0.le
    have h3 : 0 ≤ |c| := abs_nonneg c; have h4 : 0 ≤ 2 * μ * |ys.b| := by positivity
    have h5 : 0 ≤ Np₀.eval a * P := by positivity
    have h6 : 0 ≤ Nprof.eval a * P ^ 2 := by positivity
    nlinarith only [h3, h4, he_nn, hε_nn, h5, h6]
  have h1 : |y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x| ≤
      (max M1 0 + 2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1))) * (1 + x) ^ 4 := by
    have hm := mul_le_mul_of_nonneg_right hfar_sum (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4)
    have hd1 : (|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 +
        (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 =
        ((|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) +
         (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2))) * (1 + x) ^ 4 := by ring
    have hd2 : max M1 0 * (1 + x) ^ 4 +
        2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1)) * (1 + x) ^ 4 =
        (max M1 0 + 2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1))) * (1 + x) ^ 4 := by ring
    linarith only [hcu_tri, hcv_tri, hcs_bd, hfar_u, hfar_v, hM1_4, hm, hd1, hd2]
  exact h1


/-- Universal 8-term linearity split of `Ss.psiFn i (sourceGU_u') (sourceGU_v')`. -/
lemma psiFn_sourceGU_split_b4 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {χ : ℝ → ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ s : ℝ} {hβ : βmin ≤ y.β s}
    (i : ModeIdx)
    (hdVu_m : MemLp (fun x => (dilOp ((y.state s).cutVu ν ρ χ F) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hdVv_m : MemLp (fun x => (dilOp ((y.state s).cutVv ν ρ χ T) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hNexpU_m : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hNexpV_m : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hcommU_m : MemLp (fun x => (nonlinCommU ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hcommV_m : MemLp (fun x => (nonlinCommV ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hprof1 : MemLp (fun x => ((refF0U ν (y.β s) x - refSdotU ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hprof2 : MemLp (fun x => ((-(refSdotV ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hVu_m : MemLp (fun x => ((y.state s).cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hyh_m : MemLp (fun x => ((y.state s).yh ν x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hFaDotU_m : MemLp (fun x => (refFaDotU ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hFaDotV_m : MemLp (fun x => (refFaDotV ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hFaU_m : MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hFaV_m : MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hcutResU_m : MemLp (fun x => (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hcutResV_m : MemLp (fun x => (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure (refA ν (y.β s)))) :
    let ys := y.state s; let β := y.β s
    let c := y.cVelOn ν (Icc s₀ s₁) s; let e := ys.speedE ν ρ
    let μ := ys.mu ν; let ε := ys.eps ν ρ
    let Vu := ys.cutVu ν ρ χ F; let Vv := ys.cutVv ν ρ χ T
    let hs_d := derivWithin y.h (Icc s₀ s₁) s
    let Ss := PF.five β hβ
    Ss.psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s) =
      c * Ss.psiFn i (dilOp Vu) (dilOp Vv) +
      Ss.psiFn i (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
      Ss.psiFn i (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
      e * Ss.psiFn i (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) -
      μ * Ss.psiFn i Vu (fun _ => 0) +
      ε * Ss.psiFn i (fun _ => 0) (ys.yh ν) +
      (ys.b * e) * Ss.psiFn i (refFaDotU ν β) (refFaDotV ν β) +
      (ys.b * (2 * hs_d - ε)) * Ss.psiFn i (refFaU ν β) (refFaV ν β) +
      Ss.psiFn i (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) := by
  intro ys β c e μ ε Vu Vv hs_d Ss
  let a := refA ν β
  have h0_m : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a)).ae_eq (Eventually.of_forall fun _ => by simp)
  have hadd_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun hf hg =>
    (hf.add hg).ae_eq (Eventually.of_forall fun _ => by simp [Complex.ofReal_add])
  have hsub_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun hf hg =>
    (hf.sub hg).ae_eq (Eventually.of_forall fun _ => by simp [Complex.ofReal_sub])
  have hsmul_m : ∀ (r : ℝ) {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((r * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun r {_} hf =>
    (hf.const_mul (r : ℂ)).ae_eq (Eventually.of_forall fun _ => by simp [Complex.ofReal_mul])
  have m1u := hsmul_m c hdVu_m; have m1v := hsmul_m c hdVv_m
  have m2u := hsub_m hNexpU_m hcommU_m; have m2v := hsub_m hNexpV_m hcommV_m
  have m3u := hsmul_m e hprof1; have m3v := hsmul_m e hprof2
  have m4u := hsmul_m (-μ) hVu_m
  have m5v := hsmul_m ε hyh_m
  have m6u := hsmul_m (ys.b * e) hFaDotU_m; have m6v := hsmul_m (ys.b * e) hFaDotV_m
  have m7u := hsmul_m (ys.b * (2 * hs_d - ε)) hFaU_m
  have m7v := hsmul_m (ys.b * (2 * hs_d - ε)) hFaV_m
  have s12u := hadd_m m1u m2u; have s12v := hadd_m m1v m2v
  have s13u := hadd_m s12u m3u; have s13v := hadd_m s12v m3v
  have s14u := hadd_m s13u m4u; have s14v := hadd_m s13v h0_m
  have s15u := hadd_m s14u h0_m; have s15v := hadd_m s14v m5v
  have s16u := hadd_m s15u m6u; have s16v := hadd_m s15v m6v
  have s17u := hadd_m s16u m7u; have s17v := hadd_m s16v m7v
  have hU_eq : y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
      (((((((c * dilOp Vu x + (nonlinExpU ν ρ χ F T ys x - nonlinCommU ν ρ χ F T ys x)) +
        e * (refF0U ν β x - refSdotU ν β x)) + ((-μ) * Vu x)) + 0) +
        (ys.b * e) * refFaDotU ν β x) + (ys.b * (2 * hs_d - ε)) * refFaU ν β x) +
        y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x) := by
    funext x; unfold ChartTraj.sourceGU_u'
    have hnl := nonlin_V_eq_burn_sub_comm_U ν ρ χ F T ys x
    dsimp only [ys, c, e, μ, ε, β, Vu, Vv, hs_d, ChartState.mu] at hnl ⊢
    have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq] at hnl ⊢
    rw [hnl]; ring
  have hV_eq : y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
      (((((((c * dilOp Vv x + (nonlinExpV ν ρ χ F T ys x - nonlinCommV ν ρ χ F T ys x)) +
        e * (-(refSdotV ν β x))) + 0) + ε * ys.yh ν x) +
        (ys.b * e) * refFaDotV ν β x) + (ys.b * (2 * hs_d - ε)) * refFaV ν β x) +
        y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x) := by
    funext x; unfold ChartTraj.sourceGU_v'
    have hnl := nonlin_V_eq_burn_sub_comm_V ν ρ χ F T ys x
    dsimp only [ys, c, e, μ, ε, β, Vu, Vv, hs_d] at hnl ⊢
    have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq] at hnl
    rw [hnl]; ring
  rw [hU_eq, hV_eq]
  have hsplit1 := psiFn_add Ss i s17u s17v hcutResU_m hcutResV_m
  have hsplit2 := psiFn_add Ss i s16u s16v m7u m7v
  have hsplit3 := psiFn_add Ss i s15u s15v m6u m6v
  have hsplit4 := psiFn_add Ss i s14u s14v h0_m m5v
  have hsplit5 := psiFn_add Ss i s13u s13v m4u h0_m
  have hsplit6 := psiFn_add Ss i s12u s12v m3u m3v
  have hsplit7 := psiFn_add Ss i m1u m1v m2u m2v
  dsimp only [ys, Vu, Vv, c, e, μ, ε, β, hs_d] at hsplit1 hsplit2 hsplit3 hsplit4 hsplit5 hsplit6 hsplit7 ⊢
  rw [hsplit1, hsplit2, hsplit3, hsplit4, hsplit5, hsplit6, hsplit7,
    psiFn_smul Ss i c hdVu_m hdVv_m,
    psiFn_sub Ss i hNexpU_m hNexpV_m hcommU_m hcommV_m,
    psiFn_smul Ss i e hprof1 hprof2,
    show Ss.psiFn i (fun x => (-μ) * Vu x) (fun _ => 0) = (-μ) * Ss.psiFn i Vu (fun _ => 0) from by
      simpa only [mul_zero] using psiFn_smul Ss i (-μ) hVu_m h0_m,
    show Ss.psiFn i (fun _ => 0) (fun x => ε * ys.yh ν x) = ε * Ss.psiFn i (fun _ => 0) (ys.yh ν) from by
      simpa only [mul_zero] using psiFn_smul Ss i ε h0_m hyh_m,
    psiFn_smul Ss i (ys.b * e) hFaDotU_m hFaDotV_m,
    psiFn_smul Ss i (ys.b * (2 * hs_d - ε)) hFaU_m hFaV_m]
  ring

/-- Prepared `P^{3/2}` finiteness and `Kout`-norm bounds for `(refF0U, 0)`, `(refSdotU, refSdotV)`, `(0, yh)`. -/
lemma forcing_p32_prep_bounds_b4 {ν β : ℝ} {C : CutsData} {ys : ChartState} {Nprof : PosPoly}
    (ha0 : 0 < refA ν β) (hP1 : 1 ≤ refP ν β) (hcutKin0 : 0 ≤ cutPoint C.Kin (refP ν β))
    (hP32_1 : prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin (fun x => refF0U ν β x / (refP ν β) ^ (3 / 2 : ℝ)) (fun _ => 0) +
      prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin (fun x => refSdotU ν β x / (refP ν β) ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / (refP ν β) ^ (3 / 2 : ℝ)) +
      prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / (refP ν β) ^ (3 / 2 : ℝ)) ≤ Nprof.eval (refA ν β))
    (hP32_2 : ∀ x ≥ 0, |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤
      Nprof.eval (refA ν β) * (refP ν β) ^ 2 * (1 + x) ^ 2) :
    let a := refA ν β; let P := refP ν β
    IsPrepFinite P C.Jsp C.Kin (refF0U ν β) (fun _ => 0) ∧
    IsPrepFinite P C.Jsp C.Kin (refSdotU ν β) (refSdotV ν β) ∧
    IsPrepFinite P C.Jsp C.Kin (fun _ => 0) (ys.yh ν) ∧
    prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤ Nprof.eval a * (P * √P) ∧
    prepFnNorm a P C.H C.Jsp C.Kout (refSdotU ν β) (refSdotV ν β) ≤ Nprof.eval a * (P * √P) ∧
    prepFnNorm a P C.H C.Jsp C.Kout (fun _ => 0) (ys.yh ν) ≤ Nprof.eval a * (P * √P) := by
  intro a P
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hP32_pos : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have hP32_eq : P ^ (3 / 2 : ℝ) = P * √P := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hP0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hP32_fin_F0 : IsPrepFinite P C.Jsp C.Kin (refF0U ν β) (fun _ => 0) :=
    isPrepFinite_of_poly4 (M := Nprof.eval a * P ^ 2) C.hJsp hcutKin0 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)) fun x hx => by
      have h := hP32_2 x hx
      have h1 : |refF0U ν β x| + |(0 : ℝ)| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := by
        rw [abs_zero, add_zero]; linarith only [h, abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x), abs_nonneg (ys.yh ν x)]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (2 : ℕ) ≤ 4))
        (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
  have hP32_fin_Sd : IsPrepFinite P C.Jsp C.Kin (refSdotU ν β) (refSdotV ν β) :=
    isPrepFinite_of_poly4 (M := Nprof.eval a * P ^ 2) C.hJsp hcutKin0 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)) fun x hx => by
      have h := hP32_2 x hx
      have h1 : |refSdotU ν β x| + |refSdotV ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := by
        linarith only [h, abs_nonneg (refF0U ν β x), abs_nonneg (ys.yh ν x)]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (2 : ℕ) ≤ 4))
        (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
  have hP32_fin_yh : IsPrepFinite P C.Jsp C.Kin (fun _ => 0) (ys.yh ν) :=
    isPrepFinite_of_poly4 (M := Nprof.eval a * P ^ 2) C.hJsp hcutKin0 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)) fun x hx => by
      have h := hP32_2 x hx
      have h1 : |(0 : ℝ)| + |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := by
        rw [abs_zero, zero_add]; linarith only [h, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x)]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (2 : ℕ) ≤ 4))
        (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
  refine ⟨hP32_fin_F0, hP32_fin_Sd, hP32_fin_yh, ?_, ?_, ?_⟩
  · refine (prepFnNorm_mono_K hP0 hP1 C.Kin_le_Kout hP32_fin_F0).trans ?_
    have hu : refF0U ν β = fun x => P ^ (3 / 2 : ℝ) * (refF0U ν β x / P ^ (3 / 2 : ℝ)) := by funext x; field_simp [hP32_pos.ne']
    have hv : (fun _ : ℝ => (0 : ℝ)) = fun _ => P ^ (3 / 2 : ℝ) * 0 := by funext _; ring
    rw [hu, hv, prepFnNorm_smul_real hP0 hcutKin0, abs_of_pos hP32_pos]
    have hle : prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) ≤ Nprof.eval a := by
      have h1 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      have h2 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      linarith only [hP32_1, h1, h2]
    calc P ^ (3 / 2 : ℝ) * prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0)
        ≤ P ^ (3 / 2 : ℝ) * Nprof.eval a := mul_le_mul_of_nonneg_left hle hP32_pos.le
      _ = Nprof.eval a * (P * √P) := by rw [hP32_eq]; ring
  · refine (prepFnNorm_mono_K hP0 hP1 C.Kin_le_Kout hP32_fin_Sd).trans ?_
    have hu : refSdotU ν β = fun x => P ^ (3 / 2 : ℝ) * (refSdotU ν β x / P ^ (3 / 2 : ℝ)) := by funext x; field_simp [hP32_pos.ne']
    have hv : refSdotV ν β = fun x => P ^ (3 / 2 : ℝ) * (refSdotV ν β x / P ^ (3 / 2 : ℝ)) := by funext x; field_simp [hP32_pos.ne']
    rw [hu, hv, prepFnNorm_smul_real hP0 hcutKin0, abs_of_pos hP32_pos]
    have hle : prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a := by
      have h1 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      have h2 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      linarith only [hP32_1, h1, h2]
    calc P ^ (3 / 2 : ℝ) * prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ))
        ≤ P ^ (3 / 2 : ℝ) * Nprof.eval a := mul_le_mul_of_nonneg_left hle hP32_pos.le
      _ = Nprof.eval a * (P * √P) := by rw [hP32_eq]; ring
  · refine (prepFnNorm_mono_K hP0 hP1 C.Kin_le_Kout hP32_fin_yh).trans ?_
    have hu : (fun _ : ℝ => (0 : ℝ)) = fun _ => P ^ (3 / 2 : ℝ) * 0 := by funext _; ring
    have hv : ys.yh ν = fun x => P ^ (3 / 2 : ℝ) * (ys.yh ν x / P ^ (3 / 2 : ℝ)) := by funext x; field_simp [hP32_pos.ne']
    rw [hu, hv, prepFnNorm_smul_real hP0 hcutKin0, abs_of_pos hP32_pos]
    have hle : prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a := by
      have h1 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      have h2 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      linarith only [hP32_1, h1, h2]
    calc P ^ (3 / 2 : ℝ) * prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ))
        ≤ P ^ (3 / 2 : ℝ) * Nprof.eval a := mul_le_mul_of_nonneg_left hle hP32_pos.le
      _ = Nprof.eval a * (P * √P) := by rw [hP32_eq]; ring

/-- Pure-`ℝ` combiner of the 10 frame-forcing bounds into the target `uc8ForcingFrame` inequality. -/
lemma forcing_frame_combine_b4 {ρ : ℕ}
    {a P B e μ ε Δ calS ϖ ϖ₀ frakC np0 nN K_dom aD X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 lhs
      t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : ℝ}
    (ha1 : 1 ≤ a) (ha0 : 0 < a) (hP0 : 0 < P) (hBpos : 0 < B) (hΔpos : 0 < Δ)
    (hϖ_ge1 : 1 ≤ ϖ) (_hϖ_pos : 0 < ϖ) (hfrakC1 : 1 ≤ frakC) (hNp0_ge1 : 1 ≤ np0)
    (hϖ_cmp : ϖ₀ ≤ np0 ^ 2 * ϖ)
    (hS_fr_nn : 0 ≤ Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ)
    (htri : lhs ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10)
    (h1 : t1 ≤ X1 * frakC * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h2 : t2 ≤ X2 * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h3 : t3 ≤ X3 * ϖ₀ * a * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h4 : t4 ≤ X4 * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h5 : t5 ≤ X5 * frakC * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h6 : t6 ≤ X6 * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h7 : t7 ≤ X7 * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h8 : t8 ≤ X8 * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h9 : t9 ≤ X9 * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (h10 : t10 ≤ X10 * ϖ₀ * frakC * (Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ))
    (hdom : X1 + X2 + X3 + X4 + X5 + X6 + X7 + X8 + X9 + X10 ≤ K_dom * aD)
    (hN_ge : K_dom * aD * np0 ^ 2 ≤ nN)
    (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hX3 : 0 ≤ X3) (hX4 : 0 ≤ X4) (hX5 : 0 ≤ X5)
    (hX6 : 0 ≤ X6) (hX7 : 0 ≤ X7) (hX8 : 0 ≤ X8) (hX9 : 0 ≤ X9) (hX10 : 0 ≤ X10) :
    lhs ≤ (nN * ϖ * P ^ (omega0 ρ) *
      (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε)) * frakC * a * deltaFlat ρ P Δ := by
  set S_fr : ℝ := Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ
  have hlift_plain : ∀ {X : ℝ}, 0 ≤ X → X * S_fr ≤ X * np0 ^ 2 * ϖ * frakC * a * S_fr := fun hX => by
    have hsq1 : 1 ≤ np0 ^ 2 := by nlinarith only [hNp0_ge1]
    have h1' : 1 ≤ np0 ^ 2 * ϖ * frakC * a := by
      have ha' := mul_le_mul hsq1 hϖ_ge1 zero_le_one (by positivity)
      have hb' := mul_le_mul ha' hfrakC1 zero_le_one (by positivity)
      have hc' := mul_le_mul hb' ha1 zero_le_one (by positivity)
      linarith only [hc']
    exact (le_mul_of_one_le_right (mul_nonneg hX hS_fr_nn) h1').trans_eq (by ring)
  have hlift_fr : ∀ {X : ℝ}, 0 ≤ X → X * frakC * S_fr ≤ X * np0 ^ 2 * ϖ * frakC * a * S_fr := fun hX => by
    have hsq1 : 1 ≤ np0 ^ 2 := by nlinarith only [hNp0_ge1]
    have h1' : 1 ≤ np0 ^ 2 * ϖ * a := by
      have ha' := mul_le_mul hsq1 hϖ_ge1 zero_le_one (by positivity)
      have hb' := mul_le_mul ha' ha1 zero_le_one (by positivity)
      linarith only [hb']
    exact (le_mul_of_one_le_right (by positivity) h1').trans_eq (by ring)
  have hlift_ϖ0a : ∀ {X : ℝ}, 0 ≤ X → X * ϖ₀ * a * S_fr ≤ X * np0 ^ 2 * ϖ * frakC * a * S_fr := fun {X} hX => by
    have h1' : X * ϖ₀ * a * S_fr ≤ X * (np0 ^ 2 * ϖ) * a * S_fr :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖ_cmp hX) ha0.le) hS_fr_nn
    exact h1'.trans ((le_mul_of_one_le_right (by positivity) hfrakC1).trans_eq (by ring))
  have hlift_ϖ0fr : ∀ {X : ℝ}, 0 ≤ X → X * ϖ₀ * frakC * S_fr ≤ X * np0 ^ 2 * ϖ * frakC * a * S_fr := fun {X} hX => by
    have h1' : X * ϖ₀ * frakC * S_fr ≤ X * (np0 ^ 2 * ϖ) * frakC * S_fr :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖ_cmp hX) (by linarith only [hfrakC1])) hS_fr_nn
    exact h1'.trans ((le_mul_of_one_le_right (by positivity) ha1).trans_eq (by ring))
  have hF_sum : lhs ≤ K_dom * aD * np0 ^ 2 * ϖ * frakC * a * S_fr := by
    have c1 := h1.trans (hlift_fr hX1)
    have c2 := h2.trans (hlift_plain hX2)
    have c3 := h3.trans (hlift_ϖ0a hX3)
    have c4 := h4.trans (hlift_plain hX4)
    have c5 := h5.trans (hlift_fr hX5)
    have c6 := h6.trans (hlift_plain hX6)
    have c7 := h7.trans (hlift_plain hX7)
    have c8 := h8.trans (hlift_plain hX8)
    have c9 := h9.trans (hlift_plain hX9)
    have c10 := h10.trans (hlift_ϖ0fr hX10)
    have hfac := mul_le_mul_of_nonneg_right hdom (show 0 ≤ np0 ^ 2 * ϖ * frakC * a * S_fr by positivity)
    linarith only [htri, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hfac]
  have htarget_eq : (nN * ϖ * P ^ (omega0 ρ) *
      (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε)) * frakC * a * deltaFlat ρ P Δ =
      nN * ϖ * frakC * a * S_fr := by
    have hPω : P ^ (omega0 ρ) * deltaFlat ρ P Δ = Δ := by
      unfold deltaFlat
      rw [show P ^ (omega0 ρ) * (Δ * P ^ (-(omega0 ρ))) = Δ * (P ^ (omega0 ρ) * P ^ (-(omega0 ρ))) by ring,
        ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
    have hinner : (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * Δ = S_fr := by
      unfold S_fr; field_simp [hΔpos.ne', hBpos.ne']
    calc (nN * ϖ * P ^ (omega0 ρ) *
          (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε)) * frakC * a * deltaFlat ρ P Δ
        = nN * ϖ * frakC * a *
            ((Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * (P ^ (omega0 ρ) * deltaFlat ρ P Δ)) := by ring
      _ = nN * ϖ * frakC * a * S_fr := by rw [hPω, hinner]
  rw [htarget_eq]
  have hmul := mul_le_mul_of_nonneg_right hN_ge (show 0 ≤ ϖ * frakC * a * S_fr by positivity)
  linarith only [hF_sum, hmul]

end ForcingFinal

end ThermoBlowup.Dyn.Final.B
