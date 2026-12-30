/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 3): Uniform-Window `ActualK3` & `ordinarykernelv4:theorem` (SEAMS S9)

Re-proves `ActualK3.family_ordinary_obs_package`, `ActualK3.ordinarykernelv4_bands_actual`, and
`ActualK4.ordinarykernelv4_theorem_actual` with the repaired quantifier order
`∃ ε_star > 0, ∀ {ν}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → ∀ cuts, ...` using `unifEpsStar hF`.
-/
import ThermoBlowup.FinK1
import ThermoBlowup.ActualK3
import ThermoBlowup.ActualK4

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Dyn.Final.K

open ThermoBlowup ThermoBlowup.SpecChain ThermoBlowup.BurnRows ThermoBlowup.R10
open ThermoBlowup.Wave2 ThermoBlowup.Canon ThermoBlowup.Actual

/-! ### Section 1: Uniform-window `ActualK3` (`family_ordinary_obs_package`, `ordinarykernelv4:bands`) -/

private lemma ordinary_obs_low_at {K K' : ℝ → ℝ → ℝ} {ν β M N_ab N : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hM0 : 0 < M)
    (ha : 0 < Actual.famA K K' ν β) (ha1 : 1 ≤ Actual.famA K K' ν β) (hP1 : 1 ≤ famP K K' ν β)
    (hNab1 : 1 ≤ N_ab)
    (h39 : 30 * (Actual.famA K K' ν β + 1) + 9 ≤ N) (h6N : 6 * N_ab ≤ N)
    (hQ_bd : ‖QCen K K' ν β‖ ≤ N_ab)
    (hRQ_eq : ∀ z : ℂ, z ∈ nonEig (lin K K' ν β ha hν1 hν2.le) →
      RQ K K' ν β z = (Actual.res K K' ν β z).comp (QCen K K' ν β))
    (hRQ_diff : DifferentiableOn ℂ (RQ K K' ν β) {z : ℂ | |z.re| < Actual.famA K K' ν β / 64})
    (hUobs_spec : ∀ z ∈ {z : ℂ | |z.re| < Actual.famA K K' ν β / 64}, ∀ g : X2Space (Actual.famA K K' ν β),
      ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
        Uobs K K' ν β M z g = Actual.toY0 (M := M) ha (Actual.prof K K' ν β) (by linarith) (RQ K K' ν β z g) hU)
    (hUobs_diff : DifferentiableOn ℂ (Uobs K K' ν β M) {z : ℂ | |z.re| < Actual.famA K K' ν β / 64})
    (hspec_strip : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < Actual.famA K K' ν β / 64 →
      z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ))
    (hPr_E : (Actual.prof K K' ν β).E = profE K K' β ν (mZero K K' β ν))
    (F_asm : AsmFacts K K' β ν (mZero K K' β ν))
    (hco : ∀ ξ ≥ 0, Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) +
      Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) * asmF K K' β ν (mZero K K' β ν) ξ +
      mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤ 73 * famP K K' ν β ^ 2)
    (hMa : 384 * (M + |innerC0|) ≤ Actual.famA K K' ν β ^ 2)
    (hPM2 : 16 * M ^ 2 + 2 * |innerC0| ≤ famP K K' ν β) :
    ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * Actual.famA K K' ν β →
      ‖Uobs K K' ν β M z‖ ≤ N * (famP K K' ν β * ‖RQ K K' ν β z‖ +
        √(famP K K' ν β) * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) := by
  let y := mZero K K' β ν
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hcW : ContinuousOn (asmW K K' β ν y) (Ici 0) := fun x hx =>
    (F_asm.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hcf : ContinuousOn (asmF K K' β ν y) (Ici 0) := fun x hx =>
    (F_asm.ode x hx).1.continuousAt.continuousWithinAt
  have hEc : Continuous (profE K K' β ν y) :=
    Real.continuous_exp.comp (hcW.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0)
  have hFc : Continuous (fun x => profE K K' β ν y x * asmF K K' β ν y (max x 0)) :=
    hEc.mul (hcf.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0)
  have hEb : ∀ x, profE K K' β ν y x ≤ 73 * P ^ 2 := fun x => by
    have h := hco (max x 0) (le_max_right x 0)
    have := mul_pos (Real.exp_pos (asmW K K' β ν y (max x 0))) (F_asm.fpos (max x 0) (le_max_right x 0))
    show Real.exp (asmW K K' β ν y (max x 0)) ≤ 73 * P ^ 2
    linarith [F_asm.hμ.1]
  have hFb : ∀ x, profE K K' β ν y x * asmF K K' β ν y (max x 0) ≤ 73 * P ^ 2 := fun x => by
    have h := hco (max x 0) (le_max_right x 0)
    have := Real.exp_pos (asmW K K' β ν y (max x 0))
    show Real.exp (asmW K K' β ν y (max x 0)) * asmF K K' β ν y (max x 0) ≤ 73 * P ^ 2
    linarith [F_asm.hμ.1]
  have hF0 : ∀ x, 0 ≤ profE K K' β ν y x * asmF K K' β ν y (max x 0) := fun x =>
    mul_nonneg (profE_nonneg K K' β ν y x) (F_asm.fpos (max x 0) (le_max_right x 0)).le
  let Pr_tr : CoupledProfile := ⟨profE K K' β ν y,
    fun x => profE K K' β ν y x * asmF K K' β ν y (max x 0), mMu K ν y.2.2.2.1 y.2.2.1,
    hEc.measurable, hFc.measurable, 73 * P ^ 2, 73 * P ^ 2, profE_nonneg K K' β ν y, hEb, hF0, hFb⟩
  have hK_bd : Pr_tr.Vm.K + Pr_tr.Bm.K + (Pr_tr.Cm hν0).K + (Pr_tr.Rm hν0).K ≤ 512 * P ^ 2 := by
    have hμ73 : mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤ 73 * P ^ 2 := by
      have h := hco 0 le_rfl
      have := mul_pos (Real.exp_pos (asmW K K' β ν y 0)) (F_asm.fpos 0 le_rfl)
      have := Real.exp_pos (asmW K K' β ν y 0)
      linarith
    have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 (by norm_num)).mpr (by linarith)
    have h1 : ν⁻¹ * (73 * P ^ 2) ≤ 2 * (73 * P ^ 2) := mul_le_mul_of_nonneg_right hνi (by positivity)
    change |mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1| + 73 * P ^ 2 + 73 * P ^ 2 +
      ν⁻¹ * (73 * P ^ 2) + ν⁻¹ * (73 * P ^ 2) ≤ 512 * P ^ 2
    rw [abs_of_pos F_asm.hμ.1]; linarith only [hμ73, h1, sq_nonneg P]
  have hL_tr : coupledLin ha hν1 hν2.le Pr_tr.Vm Pr_tr.Bm (Pr_tr.Cm hν0) (Pr_tr.Rm hν0) =
      lin K K' ν β ha hν1 hν2.le := by
    have hsp := prof_spec (K := K) (K' := K') (ν := ν) (β := β) ⟨Pr_tr, rfl, rfl, fun _ => rfl⟩
    exact LinearMap.ext fun w =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le hsp.1.symm (fun x => (hsp.2.2 x).symm)
        hsp.2.1.symm w
  have hSE_op_le : ‖((Actual.prof K K' ν β).SE.op : XSpace a →L[ℂ] XSpace a)‖ ≤ 9 * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hSE_tr : ((Actual.prof K K' ν β).SE.op : XSpace a →L[ℂ] XSpace a) = Pr_tr.SE.op :=
      prof_SE_eq hPr_E
    rw [hSE_tr]
    refine (Pr_tr.SE.op.le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    refine Pr_tr.SE.norm_op_le.trans ?_
    change Real.sqrt (73 * P ^ 2) ≤ 9 * P
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hP0.le]
    have h73 : Real.sqrt 73 ≤ 9 := by
      calc Real.sqrt 73 ≤ Real.sqrt (9 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 9 := Real.sqrt_sq (by norm_num)
    exact mul_le_mul_of_nonneg_right h73 hP0.le
  have htrace_nonEig : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      z ∈ nonEig (lin K K' ν β ha hν1 hν2.le) →
      ‖Uobs K K' ν β M z‖ ≤ N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) := by
    intro z hzre hzNE
    have hzU : z ∈ U_strip := by
      change |z.re| < a / 64; linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    obtain ⟨hUdom, hUobs_g⟩ := hUobs_spec z hzU g
    rw [hUobs_g]
    refine (norm_toY0_le hUdom).trans ?_
    have hU_eq : RQ K K' ν β z g = Actual.res K K' ν β z (QCen K K' ν β g) := by
      rw [hRQ_eq z hzNE]; rfl
    obtain ⟨HR0, -, -, -, -⟩ := res_spec K K' ν β ha hν1 hν2.le
    let Udom : (ouDomain ha).prod (ouDomain ha) :=
      ⟨Actual.res K K' ν β z (QCen K K' ν β g), HR0.mem z hzNE (QCen K K' ν β g)⟩
    let Udom1 : ouDomain ha := ⟨Udom.1.1, Udom.2.1⟩
    let Udom2 : ouDomain ha := ⟨Udom.1.2, Udom.2.2⟩
    have hU_coe : Udom.1 = RQ K K' ν β z g := hU_eq.symm
    have hres_eq : z • Udom.1 - lin K K' ν β ha hν1 hν2.le Udom = QCen K K' ν β g :=
      HR0.right z hzNE (QCen K K' ν β g)
    rw [← hL_tr] at hres_eq
    have hQ_g : ‖QCen K K' ν β g‖ ≤ N_ab * ‖g‖ :=
      ((QCen K K' ν β).le_opNorm g).trans (mul_le_mul_of_nonneg_right hQ_bd (norm_nonneg g))
    have hg1 : ‖z • (Udom1 : XSpace a) -
        commonOp ha hν1 hν2.le Pr_tr.Vm.f Pr_tr.Vm.meas Pr_tr.Vm.K0 Pr_tr.Vm.bound Udom1 -
        Pr_tr.Bm.op (Udom2 : XSpace a)‖ ≤ N_ab * ‖g‖ := by
      have hfst := congrArg Prod.fst hres_eq
      have heq : z • (Udom1 : XSpace a) -
          commonOp ha hν1 hν2.le Pr_tr.Vm.f Pr_tr.Vm.meas Pr_tr.Vm.K0 Pr_tr.Vm.bound Udom1 -
          Pr_tr.Bm.op (Udom2 : XSpace a) = (QCen K K' ν β g).1 := by
        simpa [coupledLin, coupledOp, couplingOp, blockOp, sub_sub, Udom1, Udom2] using hfst
      rw [heq]; exact (norm_fst_le _).trans hQ_g
    have hg2 : ‖z • (Udom2 : XSpace a) - ouGen ha Udom2 -
        (Pr_tr.Cm hν0).op (Udom1 : XSpace a) - (Pr_tr.Rm hν0).op (Udom2 : XSpace a)‖ ≤
        N_ab * ‖g‖ := by
      have hsnd := congrArg Prod.snd hres_eq
      have heq : z • (Udom2 : XSpace a) - ouGen ha Udom2 -
          (Pr_tr.Cm hν0).op (Udom1 : XSpace a) - (Pr_tr.Rm hν0).op (Udom2 : XSpace a) =
          (QCen K K' ν β g).2 := by
        simpa [coupledLin, coupledOp, couplingOp, blockOp, sub_sub, add_assoc, Udom1, Udom2] using hsnd
      rw [heq]; exact (norm_snd_le _).trans hQ_g
    have hME_le : (4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2)) ^ ((1 : ℝ) / 4) ≤ 10 * (a + 1) := by
      have h1 : 4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2) ≤ (10 * (a + 1)) ^ 4 := by
        have ha4 : a + 1 ≤ (a + 1) ^ 4 := le_self_pow₀ ha1_pos (by norm_num)
        have hlin : 4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2) ≤ 10000 * (a + 1) := by
          linarith only [ha1]
        have hmul : 10000 * (a + 1) ≤ (10 * (a + 1)) ^ 4 := by
          rw [mul_pow]; norm_num; linarith only [ha4]
        exact hlin.trans hmul
      calc (4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2)) ^ ((1 : ℝ) / 4)
          ≤ ((10 * (a + 1)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 10 * (a + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h16Q : (16 * N_ab) ^ ((1 : ℝ) / 4) ≤ 2 * N_ab := by
      have h1 : 16 * N_ab ≤ (2 * N_ab) ^ 4 := by
        have h4 : N_ab ≤ N_ab ^ 4 := le_self_pow₀ hNab1 (by norm_num)
        rw [mul_pow]; norm_num; linarith only [h4]
      calc (16 * N_ab) ^ ((1 : ℝ) / 4) ≤ ((2 * N_ab) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 2 * N_ab := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hU_norm : ‖Udom.1‖ ≤ ‖RQ K K' ν β z‖ * ‖g‖ := by
      rw [hU_coe]; exact (RQ K K' ν β z).le_opNorm g
    have hsup_le : R10.stripSup ha P M (RQ K K' ν β z g) ≤
        (30 * (a + 1) * P * ‖RQ K K' ν β z‖ + 6 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by
      refine R10.stripSup_le (by positivity) fun x hx => ?_
      have hm_inv : Real.exp (a * x ^ 2 / 4) ≤ 3 * Real.sqrt P :=
        F_asm.mInv_IM_le hM0 hPM2 hMa hx.1 hx.2
      have htr := Wave2.ordinarykernelv4_trace ha1 hν1 hν2.le (by norm_num : (0 : ℝ) ≤ 1 / 1024)
        hP1 (by norm_num : (0 : ℝ) ≤ 512) (by positivity) (by norm_num : (0 : ℝ) ≤ 3)
        Pr_tr.Vm Pr_tr.Bm (Pr_tr.Cm hν0) (Pr_tr.Rm hν0) hK_bd z hzre Udom1 Udom2 hg1 hg2 hx.1 hm_inv
      have hterm2 : (16 * (N_ab * ‖g‖)) ^ ((1 : ℝ) / 4) * √P * ‖Udom.1‖ ^ ((3 : ℝ) / 4) ≤
          (2 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by
        have hpowU : ‖Udom.1‖ ^ ((3 : ℝ) / 4) ≤ ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4) * ‖g‖ ^ ((3 : ℝ) / 4) := by
          rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) hU_norm (by norm_num)
        have hsplit : (16 * (N_ab * ‖g‖)) ^ ((1 : ℝ) / 4) = (16 * N_ab) ^ ((1 : ℝ) / 4) * ‖g‖ ^ ((1 : ℝ) / 4) := by
          rw [← mul_assoc, Real.mul_rpow (by positivity) (norm_nonneg g)]
        have hg1434 : ‖g‖ ^ ((1 : ℝ) / 4) * ‖g‖ ^ ((3 : ℝ) / 4) = ‖g‖ := by
          by_cases hg0 : ‖g‖ = 0
          · simp [hg0]
          · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0))]; norm_num
        calc (16 * (N_ab * ‖g‖)) ^ ((1 : ℝ) / 4) * √P * ‖Udom.1‖ ^ ((3 : ℝ) / 4)
            ≤ ((2 * N_ab) * ‖g‖ ^ ((1 : ℝ) / 4)) * √P * (‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4) * ‖g‖ ^ ((3 : ℝ) / 4)) := by
              rw [hsplit]
              exact mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h16Q (by positivity)) (Real.sqrt_nonneg P))
                hpowU (by positivity) (by positivity)
          _ = (2 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * (‖g‖ ^ ((1 : ℝ) / 4) * ‖g‖ ^ ((3 : ℝ) / 4)) := by ring
          _ = (2 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by rw [hg1434]
      have hterm1 : (4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2)) ^ ((1 : ℝ) / 4) * P *
          ‖Udom.1‖ ≤ (10 * (a + 1) * P * ‖RQ K K' ν β z‖) * ‖g‖ := by
        calc _ ≤ (10 * (a + 1)) * P * (‖RQ K K' ν β z‖ * ‖g‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hME_le hP0.le) hU_norm (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hpair : ∀ v : ℝ, v ≤ 3 * ((4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2)) ^ ((1 : ℝ) / 4) * P *
            ‖Udom.1‖ +
            (16 * (N_ab * ‖g‖)) ^ ((1 : ℝ) / 4) * √P * ‖Udom.1‖ ^ ((3 : ℝ) / 4)) →
          v ≤ (30 * (a + 1) * P * ‖RQ K K' ν β z‖ + 6 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by
        intro v hv; linarith
      rw [← hU_coe]
      exact ⟨hpair _ htr.1, hpair _ htr.2⟩
    have hSE_le : a ^ (-(1 / 4 : ℝ)) * ‖(Actual.prof K K' ν β).SE.op (RQ K K' ν β z g).1‖ ≤
        (9 * P * ‖RQ K K' ν β z‖) * ‖g‖ := by
      have ha14 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
      have h1 : ‖(Actual.prof K K' ν β).SE.op (RQ K K' ν β z g).1‖ ≤ 9 * P * (‖RQ K K' ν β z‖ * ‖g‖) :=
        ((Actual.prof K K' ν β).SE.op.le_opNorm _).trans
          (mul_le_mul hSE_op_le ((norm_fst_le _).trans ((RQ K K' ν β z).le_opNorm g))
            (norm_nonneg _) (by positivity))
      calc a ^ (-(1 / 4 : ℝ)) * ‖(Actual.prof K K' ν β).SE.op (RQ K K' ν β z g).1‖
          ≤ 1 * (9 * P * (‖RQ K K' ν β z‖ * ‖g‖)) := mul_le_mul ha14 h1 (norm_nonneg _) zero_le_one
        _ = (9 * P * ‖RQ K K' ν β z‖) * ‖g‖ := by ring
    unfold R10.y0Norm
    calc R10.stripSup ha P M (RQ K K' ν β z g) +
            a ^ (-(1 / 4 : ℝ)) * ‖(Actual.prof K K' ν β).SE.op (RQ K K' ν β z g).1‖
        ≤ ((30 * (a + 1) + 9) * P * ‖RQ K K' ν β z‖ +
            (6 * N_ab) * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by linarith
      _ ≤ (N * P * ‖RQ K K' ν β z‖ + N * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ :=
          mul_le_mul_of_nonneg_right
            (add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h39 hP0.le) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6N (Real.sqrt_nonneg P))
                (Real.rpow_nonneg (norm_nonneg _) _))) (norm_nonneg g)
      _ = N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by ring
  intro z hzre
  obtain ⟨lamS, lamA, hsp⟩ := hspec_strip
  let sgn : ℝ := if 0 ≤ z.im then 1 else -1
  let wseq : ℕ → ℂ := fun n => z + ((sgn / ((n : ℝ) + 1) : ℝ) : ℂ) * I
  have hw_tend : Tendsto wseq atTop (𝓝 z) := by
    have hdiv : Tendsto (fun n : ℕ => sgn / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := sgn)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ => ((sgn / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
      have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv).mul_const I
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using h2
    have h3 := (tendsto_const_nhds (x := z)).add h1
    simpa only [add_zero] using h3
  have hw_bd : ∀ n : ℕ, ‖Uobs K K' ν β M (wseq n)‖ ≤
      N * (P * ‖RQ K K' ν β (wseq n)‖ + √P * ‖RQ K K' ν β (wseq n)‖ ^ ((3 : ℝ) / 4)) := fun n => by
    have hre_n : |(wseq n).re| ≤ (1 / 1024 : ℝ) * a := by
      have hre_eq : (wseq n).re = z.re := by
        simp only [wseq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [hre_eq]; exact hzre
    have him_ne : (wseq n).im ≠ 0 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hneg : (-1 : ℝ) / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      simp only [wseq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sgn]
      split_ifs with hz0
      · linarith
      · push Not at hz0; linarith
    have hNE_n : wseq n ∈ nonEig (lin K K' ν β ha hν1 hν2.le) := by
      by_contra hnot
      rcases hsp (wseq n) (by linarith) hnot with h | h
      · exact him_ne (by rw [h]; simp)
      · exact him_ne (by rw [h]; simp)
    exact htrace_nonEig (wseq n) hre_n hNE_n
  have hzU : z ∈ U_strip := by change |z.re| < a / 64; linarith
  have hU_cont : ContinuousAt (fun w => ‖Uobs K K' ν β M w‖) z :=
    (hUobs_diff.continuousOn.continuousAt ((SpecChain.isOpen_vstrip (a / 64)).mem_nhds hzU)).norm
  have hR_cont : ContinuousAt (fun w => ‖RQ K K' ν β w‖) z :=
    (hRQ_diff.continuousOn.continuousAt ((SpecChain.isOpen_vstrip (a / 64)).mem_nhds hzU)).norm
  have hrhs_cont : ContinuousAt (fun w =>
      N * (P * ‖RQ K K' ν β w‖ + √P * ‖RQ K K' ν β w‖ ^ ((3 : ℝ) / 4))) z :=
    continuousAt_const.mul
      ((continuousAt_const.mul hR_cont).add
        (continuousAt_const.mul (hR_cont.rpow_const (Or.inr (by norm_num)))))
  exact le_of_tendsto_of_tendsto (hU_cont.tendsto.comp hw_tend) (hrhs_cont.tendsto.comp hw_tend)
    (Eventually.of_forall hw_bd)



/-- Uniform-window `family_strip_64_data` at `unifEpsStar hF`. -/
private lemma family_strip_64_data_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF) :
    ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (β_64 : ℝ),
      ∀ β ≥ β_64, ∀ (ha : 0 < Actual.famA K K' ν β),
        let a := Actual.famA K K' ν β
        sphere (0 : ℂ) (a / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) →
        (∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 →
          z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ)) ∧
        sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
        rieszP (Actual.res K K' ν β) 0 (a / 64) = PiCen K K' ν β := by
  obtain ⟨hν1, hν2, _, _, _, _, _, _, β_five, _, _, _, _, _, _, _, _, lamS_5, lamA_5, lam1_5, lam2_5, lamF_5, _, _, _, _, hfive_fam⟩ :=
    (SpecChain.frozenallv4_five_family hF).choose_spec.2 hL1 (lt_one_add_five_of_unifEpsStar hF hL2)
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  refine ⟨hν1, hν2, max β_five β_st, fun β hβ ha hSph32 => ?_⟩
  have hβ_five : β_five ≤ β := (le_max_left _ _).trans hβ
  have hβ_st : β_st ≤ β := (le_max_right _ _).trans hβ
  let a := Actual.famA K K' ν β
  obtain ⟨_, hst_β⟩ := hst β hβ_st
  obtain ⟨ha800, hc_prof, _, _, _, _, _, _, _, _,
    _, hlamS_1, _, hlamA_1, _, _, _, _, _, _, _, _, _, _, huniqC, -⟩ := hst_β ha
  have hL_canon := actual_lin_eq_canon_L hν1 hν2.le ha hc_prof
  have ha800' : 800 ≤ a := ha800
  have hspec_strip : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 →
      z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ) := by
    obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh,
      _, _, _, _, _, _, _, _, _, hd1, -⟩ := hfive_fam β hβ_five
    obtain ⟨_, hNE_5, -⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_5 hPμ_5 hPF_5 HR_5
    have hlam1_gt : a / 2 < lam1_5 β := by
      have hd1' : dist (lam1_5 β : ℂ) (a : ℂ) < a / 8 := hd1
      rw [dist_eq_norm] at hd1'
      have h1 : (lam1_5 β : ℂ) - (a : ℂ) = ((lam1_5 β - a : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at hd1'
      linarith [(abs_lt.mp hd1').1]
    refine ⟨lamS_5 β, lamA_5 β, fun z hz hnot => ?_⟩
    have hnot5 := mt (Set.ext_iff.mp hNE_5 z).mp hnot
    have hre : -(a / 32) ≤ z.re := by linarith [(abs_lt.mp hz).1]
    rcases (hexh z hre).mp hnot5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12, h2F]
  have hSph64 : sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    rw [hL_canon]
    intro u hu
    by_contra hne
    have hlt32 : ‖z‖ < 1 / 32 * Canon.a K K' ν β := by
      change ‖z‖ < 1 / 32 * a; linarith
    rcases huniqC u z hne hu hlt32 with h | h
    · rw [h, Complex.norm_real, Real.norm_eq_abs] at hz; linarith [hlamS_1, ha800']
    · rw [h, Complex.norm_real, Real.norm_eq_abs] at hz; linarith [hlamA_1, ha800']
  have hP64_eq : rieszP (Actual.res K K' ν β) 0 (a / 64) = PiCen K K' ν β := by
    obtain ⟨HR0, hRd0, hOpen0, hCpt0, -⟩ := res_spec K K' ν β ha hν1 hν2.le
    symm
    refine BurnRows.rieszP_eq_of_no_eigenvalues_annulus HR0 hOpen0 hRd0 hCpt0
      (by positivity) (by linarith) hSph64 hSph32 fun u lam hu hTu hlam32 => ?_
    rw [hL_canon] at hTu
    have hlt32 : ‖lam‖ < 1 / 32 * Canon.a K K' ν β := by
      change ‖lam‖ < 1 / 32 * a; linarith
    rcases huniqC u lam hu hTu hlt32 with h | h
    · rw [h, Complex.norm_real, Real.norm_eq_abs]; linarith [hlamS_1, ha800']
    · rw [h, Complex.norm_real, Real.norm_eq_abs]; linarith [hlamA_1, ha800']
  exact ⟨hspec_strip, hSph64, hP64_eq⟩


set_option maxHeartbeats 1600000 in
/-- **Uniform-window `family_ordinary_obs_package`** at `unifEpsStar hF` (SEAMS S9). -/
theorem family_ordinary_obs_package_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF)
    {M : ℝ} {ω : ℝ → ℝ} (hM0 : 0 < M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (_hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1),
    ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧
      ∀ β ≥ β₀,
        ∃ (_ha : 0 < Actual.famA K K' ν β) (_hP0 : 0 < famP K K' ν β),
          let a := Actual.famA K K' ν β
          let P := famP K K' ν β
          let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
          let N := KN * (a + 1) ^ DN
          1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
          IsOpen U_strip ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → z ∈ U_strip) ∧
          (∀ z ∈ U_strip, HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z) ∧
          (∀ z ∈ U_strip,
            HasDerivAt (Uobs K K' ν β M) (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) z) ∧
          DifferentiableOn ℂ (RQ K K' ν β) U_strip ∧
          DifferentiableOn ℂ (Uobs K K' ν β M) U_strip ∧
          ‖pinY0 K K' ν β M ω‖ ≤ N / P ∧
          ‖Actual.Fa K K' ν β‖ ≤ N * P ∧
          ‖FaY0 K K' ν β M‖ ≤ N * P ∧
          ‖burnOp K K' ν β‖ ≤ N * P ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
            ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4)) ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
            ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ))) ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
            ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ) / 2)) ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
            ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * P * (a + |z.im|) ^ (-(1 : ℝ))) ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
            ‖Uobs K K' ν β M z‖ ≤ N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4))) ∧
          (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
            ‖Uobs K K' ν β M z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4)) := by
  obtain ⟨β_hinv, hhinv_fam⟩ := highv4_inverse_family hF hM0
  obtain ⟨β_hco, hhco_fam⟩ := high_coefficients_family hF
  obtain ⟨C_FaX, hCFaX0, β_FaX, hFaX_fam⟩ := norm_Fa_le_family hF
  obtain ⟨β_Z, hZ_fam⟩ := mZero_spec hF
  obtain ⟨β_R, hR_fam⟩ := rel_facts hF
  obtain ⟨hν1, hν2, KN_ab, DN_ab, β_ab, hKNab1, hab_fam⟩ :=
    family_strip_ambient_burning_at_unifEpsStar hF hL1 hL2
  obtain ⟨_, _, β_64, h64_fam⟩ :=
    family_strip_64_data_at_unifEpsStar hF hL1 hL2
  obtain ⟨C_FaY, C_pin_c, β_rf, hCFaY0, hCpinc0, hrf_fam⟩ :=
    BurnRows.refCol_y0_pin_family hF hν1 hν2.le (M₁ := max M 1) (le_max_right _ _) hω hωs hd₀
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_hi_a, hhi_a⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max 100 (Real.sqrt (384 * (M + |innerC0|)) + 1)))
  -- Uniform polynomial amplitude constant absorbing all trace, high-freq, Actual.Fa, pin, and strip bounds
  -- (kept opaque via `obtain` so `whnf` never unfolds sums/powers in the final `refine`)
  obtain ⟨KN_tr, hKN_tr_def⟩ : ∃ x : ℝ, x = 30 * KN_ab + 250 * KN_ab + C_FaX + C_FaY + C_pin_c + 100 := ⟨_, rfl⟩
  obtain ⟨DN_tr, hDN_tr_def⟩ : ∃ d : ℕ, d = DN_ab + 2 := ⟨_, rfl⟩
  have hKNtr1 : 1 ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hKNab_le : KN_ab ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hCFaX_le : C_FaX ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hCFaY_le : C_FaY ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hCpinc_le : C_pin_c ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have h39_le : (39 : ℝ) ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have h6KN_le : 6 * KN_ab ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have h246KN_le : 246 * KN_ab ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hDN_le : DN_ab ≤ DN_tr := by omega
  have hDN_ge1 : 1 ≤ DN_tr := by omega
  let β_M : ℝ := max (16 * M ^ 2 + 2 * |innerC0|) (Real.exp (384 * (M + |innerC0|) + 6))
  refine ⟨hν1, hν2, KN_tr, DN_tr,
    max (max (max β_ab β_64) (max β_hinv β_hco))
        (max (max β_FaX β_rf) (max (max β_Z β_R) (max β_hi_a β_M))),
    hKNtr1, fun β hβ => ?_⟩
  have hβ1 : max (max β_ab β_64) (max β_hinv β_hco) ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : max (max β_FaX β_rf) (max (max β_Z β_R) (max β_hi_a β_M)) ≤ β :=
    (le_max_right _ _).trans hβ
  have hβ_ab : β_ab ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ1)
  have hβ_64 : β_64 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ1)
  have hβ_hinv : β_hinv ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ1)
  have hβ_hco : β_hco ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ1)
  have hβ_FaX : β_FaX ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ2)
  have hβ_rf : β_rf ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ2)
  have hβ_Z : β_Z ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ2))
  have hβ_R : β_R ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ2))
  have hβ_hia : β_hi_a ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ2))
  have hβ_M : β_M ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ2))
  obtain ⟨ha, ha1, hP1, haP, h2aP, hSph32, hU_out, hRQ_eq, hRQ_diff, hRQ_deriv,
    hPi_bd, hQ_bd, hburn_bd, hRQ_lo, hRQ_hi, hburn_lo, hburn_hi, -, -, -⟩ := hab_fam β hβ_ab
  let y := mZero K K' β ν
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  let N_ab := KN_ab * (a + 1) ^ DN_ab
  let N := KN_tr * (a + 1) ^ DN_tr
  have hP0 : 0 < P := by linarith
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hNab1 : 1 ≤ N_ab := one_le_mul_of_one_le_of_one_le hKNab1 (one_le_pow₀ ha1_pos)
  have hNab_le_N : N_ab ≤ N :=
    mul_le_mul hKNab_le (pow_le_pow_right₀ ha1_pos hDN_le) (by positivity) (by positivity)
  -- `highv4_inverse_family` package
  obtain ⟨_, Pr_hi, SE_hi, hPE_hi, hPF_hi, hPμ_hi, hSE_hi, R_hi, HR_hi, hhi_z⟩ :=
    hhinv_fam β hβ_hinv ν hνI
  obtain ⟨_, hNE_hi, hR_hi⟩ :=
    res_eq_of_isResolventOn ha hν1 hν2.le hPE_hi hPμ_hi hPF_hi HR_hi
  have hPr_E : (Actual.prof K K' ν β).E = profE K K' β ν y :=
    (prof_spec ⟨Pr_hi, hPE_hi, hPμ_hi, hPF_hi⟩).1
  have hSE_eq : (SE_hi.op : XSpace a →L[ℂ] XSpace a) = (Actual.prof K K' ν β).SE.op := by
    refine ContinuousLinearMap.ext fun u => Lp.ext ?_
    filter_upwards [SE_hi.op_ae u, (Actual.prof K K' ν β).SE.op_ae u] with x hx1 hx2
    rw [hx1, hx2, hSE_hi x]
    exact congrArg (fun r : ℝ => (r : ℂ) * u x) (congrArg (fun f : ℝ → ℝ => Real.sqrt (f x)) hPr_E.symm)
  obtain ⟨hspec_strip, hSph64, hP64_eq⟩ := h64_fam β hβ_64 ha hSph32
  -- High-frequency `y0Norm` bound from `highv4_inverse_family`
  have hhi_y0 : ∀ z : ℂ, 3600 * P ^ 2 ≤ |z.im| → |z.re| ≤ |z.im| / 4 →
      z ∈ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
      ∀ g : X2Space a,
        R10.stripSup ha P M (Actual.res K K' ν β z g) ≤ 51 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ ∧
        R10.y0Norm ha (Actual.prof K K' ν β) P M (Actual.res K K' ν β z g) ≤
          123 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ := by
    intro z hzim hzre
    obtain ⟨hz_hi, _, hvg⟩ := hhi_z z hzim hzre
    have hzL : z ∈ nonEig (lin K K' ν β ha hν1 hν2.le) := by rwa [← hNE_hi]
    have hReq := hR_hi z hzL
    refine ⟨hzL, fun g => ?_⟩
    obtain ⟨_, _, hpt, hse⟩ := hvg g
    rw [hReq] at hpt hse
    have hsup : R10.stripSup ha P M (Actual.res K K' ν β z g) ≤
        51 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ :=
      R10.stripSup_le (by positivity) fun x hx => hpt x hx.1 hx.2
    change a ^ (-(1 / 4 : ℝ)) * ‖(SE_hi.op : XSpace a →L[ℂ] XSpace a) (Actual.res K K' ν β z g).1‖ ≤
      72 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ at hse
    rw [hSE_eq] at hse
    refine ⟨hsup, ?_⟩
    unfold R10.y0Norm
    dsimp only [a] at hse
    linarith
  have hz0_im : ((((3600 * P ^ 2 : ℝ) : ℂ) * I)).im = 3600 * P ^ 2 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hz0_re : ((((3600 * P ^ 2 : ℝ) : ℂ) * I)).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hz0_hi := hhi_y0 (((3600 * P ^ 2 : ℝ) : ℂ) * I)
    (by rw [hz0_im, abs_of_pos (by positivity)])
    (by rw [hz0_re, hz0_im, abs_zero, abs_of_pos (by positivity)]; positivity)
  -- `Uobs` characterization & derivative ODE on `U_strip` via `ActualK2.Uobs_PiCenY0_strip`
  obtain ⟨hUobs_spec, hUobs_deriv, hUobs_diff, -⟩ :=
    Uobs_PiCenY0_strip ha hν1 hν2 hP0 hSph32 hSph64 hP64_eq hU_out hspec_strip hz0_hi.1
      (by positivity : 0 ≤ 51 * Real.sqrt P * (3600 * P ^ 2) ^ (-(3 / 4 : ℝ)))
      (fun g => by
        have h1 := (hz0_hi.2 g).1
        rw [hz0_im, abs_of_pos (by positivity)] at h1
        exact h1)
  -- `Actual.Fa`, `FaY0`, `pinY0` bounds
  have hFaX_bd : ‖Actual.Fa K K' ν β‖ ≤ N * P := by
    have h1 := hFaX_fam β hβ_FaX ν hνI
    exact h1.trans (mul_le_mul_of_nonneg_right
      (hCFaX_le.trans (le_mul_of_one_le_right (by linarith only [hKNtr1]) (one_le_pow₀ ha1_pos))) hP0.le)
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, _, hpin_c_le, hFa_dom_rf, hFa_y0_M1⟩ :=
    hrf_fam β hβ_rf
  have hpin_bd : ‖pinY0 K K' ν β M ω‖ ≤ N / P := by
    have h1 := (norm_pinY0_le (M := M) hP0 hω hωs).trans (div_le_div_of_nonneg_right hpin_c_le hP0.le)
    refine h1.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    exact hCpinc_le.trans (le_mul_of_one_le_right (by linarith only [hKNtr1]) (one_le_pow₀ ha1_pos))
  have hFaY_bd : ‖FaY0 K K' ν β M‖ ≤ N * P := by
    rw [FaY0_eq ha hP0 hFa_dom_rf]
    refine (norm_toY0_le hFa_dom_rf).trans ?_
    have hM_le : M ≤ max M 1 := le_max_left M 1
    have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hsub : R10.obsStrip P M ⊆ R10.obsStrip P (max M 1) := fun x hx =>
      ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM_le hlogP0)⟩
    have hsup_mono : R10.stripSup ha P M (Actual.Fa K K' ν β) ≤ R10.stripSup ha P (max M 1) (Actual.Fa K K' ν β) :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom_rf (hsub hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom_rf (hsub hx)⟩
    have hy0_mono : R10.y0Norm ha (Actual.prof K K' ν β) P M (Actual.Fa K K' ν β) ≤
        R10.y0Norm ha (Actual.prof K K' ν β) P (max M 1) (Actual.Fa K K' ν β) := by
      unfold R10.y0Norm; linarith
    refine (hy0_mono.trans (hFa_y0_M1 (Actual.prof K K' ν β) hPr_E)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (hCFaY_le.trans (le_mul_of_one_le_right (by linarith only [hKNtr1]) (one_le_pow₀ ha1_pos))) hP0.le
  -- Coarse trace observation bound `hobs_low` via opaque helper `ordinary_obs_low_at`
  have hobs_low : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
      ‖Uobs K K' ν β M z‖ ≤ N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) := by
    obtain ⟨hy, hy0⟩ := hZ_fam β hβ_Z ν hνI
    obtain ⟨F_asm, _⟩ := hR_fam β hβ_R ν hνI _ hy hy0
    obtain ⟨hco, -, -⟩ := hhco_fam β hβ_hco ν hνI
    have ha_big : max 100 (Real.sqrt (384 * (M + |innerC0|)) + 1) ≤ a := hhi_a β hβ_hia
    have hMa : 384 * (M + |innerC0|) ≤ a ^ 2 := by
      have h1 : Real.sqrt (384 * (M + |innerC0|)) ≤ a := by linarith [le_max_right 100 (Real.sqrt (384 * (M + |innerC0|)) + 1)]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hPM2 : 16 * M ^ 2 + 2 * |innerC0| ≤ P := by
      have hPβ : β ≤ P := by
        have h1 : -(4 * β) ≤ P - β * a := (abs_le.mp F_asm.hPβ).1
        have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left F_asm.ha F_asm.hβ.le
        linarith
      exact ((le_max_left _ _).trans hβ_M).trans hPβ
    have h39 : 30 * (a + 1) + 9 ≤ N := by
      have h1 : 30 * (a + 1) + 9 ≤ 39 * (a + 1) := by linarith only [ha1]
      have h3 : (a + 1) ≤ (a + 1) ^ DN_tr := le_self_pow₀ ha1_pos (by omega)
      calc 30 * (a + 1) + 9 ≤ 39 * (a + 1) := h1
        _ ≤ KN_tr * (a + 1) ^ DN_tr := mul_le_mul h39_le h3 (by positivity) (by positivity)
    have h6N : 6 * N_ab ≤ N := by
      calc 6 * N_ab = (6 * KN_ab) * (a + 1) ^ DN_ab := by unfold N_ab; ring
        _ ≤ KN_tr * (a + 1) ^ DN_tr :=
            mul_le_mul h6KN_le (pow_le_pow_right₀ ha1_pos hDN_le) (by positivity) (by positivity)
    intro z hzre _
    exact ordinary_obs_low_at hν1 hν2 hM0 ha ha1 hP1 hNab1 h39 h6N hQ_bd hRQ_eq hRQ_diff
      hUobs_spec hUobs_diff hspec_strip hPr_E F_asm hco hMa hPM2 z hzre
  -- High-frequency observed bound `hobs_high`
  have hobs_high : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
      ‖Uobs K K' ν β M z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
    intro z hzre hR
    have haP2 : a ≤ P ^ 2 := by
      calc a ≤ P := by linarith only [h2aP, ha]
        _ = P * 1 := (mul_one P).symm
        _ ≤ P * P := mul_le_mul_of_nonneg_left hP1 hP0.le
        _ = P ^ 2 := (sq P).symm
    have hzim : 3600 * P ^ 2 ≤ |z.im| := by linarith
    have hzre_im : |z.re| ≤ |z.im| / 4 := by linarith
    have hR_le_2im : a + |z.im| ≤ 2 * |z.im| := by linarith
    have hzU : z ∈ U_strip := by change |z.re| < a / 64; linarith
    obtain ⟨hzNE, hhi_g⟩ := hhi_y0 z hzim hzre_im
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    obtain ⟨hUdom, hUobs_g⟩ := hUobs_spec z hzU g
    rw [hUobs_g]
    refine (norm_toY0_le hUdom).trans ?_
    have hU_eq : RQ K K' ν β z g = Actual.res K K' ν β z (QCen K K' ν β g) := by
      rw [hRQ_eq z hzNE]; rfl
    rw [hU_eq]
    have hhi2 := (hhi_g (QCen K K' ν β g)).2
    rw [show -(3 / 4 : ℝ) = -(3 : ℝ) / 4 by ring] at hhi2
    refine hhi2.trans ?_
    have hQ_g : ‖QCen K K' ν β g‖ ≤ N_ab * ‖g‖ :=
      ((QCen K K' ν β).le_opNorm g).trans (mul_le_mul_of_nonneg_right hQ_bd (norm_nonneg g))
    have him_pow : |z.im| ^ (-(3 : ℝ) / 4) ≤ 2 * (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
      have him0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) hzim
      have h234 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h1 : (2 * |z.im|) ^ (-(3 : ℝ) / 4) ≤ (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
        rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hR_le_2im (by norm_num))
      rw [Real.mul_rpow (by norm_num) him0.le] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 4))
      rw [← mul_assoc, ← Real.rpow_add two_pos, show (3 : ℝ) / 4 + -(3 : ℝ) / 4 = 0 by ring,
        Real.rpow_zero, one_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right h234 (Real.rpow_nonneg (by positivity) _))
    have h246 : 246 * N_ab ≤ N := by
      calc 246 * N_ab = (246 * KN_ab) * (a + 1) ^ DN_ab := by unfold N_ab; ring
        _ ≤ KN_tr * (a + 1) ^ DN_tr :=
            mul_le_mul h246KN_le (pow_le_pow_right₀ ha1_pos hDN_le) (by positivity) (by positivity)
    calc 123 * Real.sqrt P * |z.im| ^ (-(3 : ℝ) / 4) * ‖QCen K K' ν β g‖
        ≤ 123 * Real.sqrt P * (2 * (a + |z.im|) ^ (-(3 : ℝ) / 4)) * (N_ab * ‖g‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left him_pow (by positivity)) hQ_g
            (norm_nonneg _) (by positivity)
      _ = (246 * N_ab) * Real.sqrt P * (a + |z.im|) ^ (-(3 : ℝ) / 4) * ‖g‖ := by ring
      _ ≤ N * Real.sqrt P * (a + |z.im|) ^ (-(3 : ℝ) / 4) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h246 (Real.sqrt_nonneg P))
            (Real.rpow_nonneg (by positivity) _)) (norm_nonneg g)
  -- Assemble final package
  refine ⟨ha, hP0, ?_⟩
  refine ⟨ha1, hP1, h2aP, SpecChain.isOpen_vstrip (a / 64), ?_, hRQ_deriv, hUobs_deriv,
    hRQ_diff, hUobs_diff, hpin_bd, hFaX_bd, hFaY_bd, ?_, ?_, ?_, ?_, ?_, hobs_low, hobs_high⟩
  · intro z hz; change |z.re| < a / 64; linarith only [hz, ha]
  · exact hburn_bd.trans (mul_le_mul_of_nonneg_right hNab_le_N hP0.le)
  · intro z hz _
    rw [show -(3 : ℝ) / 4 = -(3 / 4 : ℝ) by ring]
    exact (hRQ_lo z (by linarith only [hz, ha])).trans
      (mul_le_mul_of_nonneg_right hNab_le_N (Real.rpow_nonneg (by positivity) _))
  · intro z hz hR
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (hRQ_hi z (by linarith only [hz, ha]) hR).trans
      (div_le_div_of_nonneg_right hNab_le_N (by positivity))
  · intro z hz hR
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring]
    exact (hburn_lo z hz hR).trans
      (mul_le_mul_of_nonneg_right hNab_le_N (Real.rpow_nonneg (by positivity) _))
  · intro z hz hR
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (hburn_hi z hz hR).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNab_le_N hP0.le) (by positivity))



/-- **Headline uniform-window `family_ordinary_obs_package_unif` (SEAMS S9)**. -/
theorem family_ordinary_obs_package_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∀ {M : ℝ} {ω : ℝ → ℝ}, 0 < M →
          Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
          (∫ η, ω η * deriv innerTheta η ≠ 0) →
          ∃ (_hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1),
          ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧
            ∀ β ≥ β₀,
              ∃ (_ha : 0 < Actual.famA K K' ν β) (_hP0 : 0 < famP K K' ν β),
                let a := Actual.famA K K' ν β
                let P := famP K K' ν β
                let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
                let N := KN * (a + 1) ^ DN
                1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
                IsOpen U_strip ∧
                (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → z ∈ U_strip) ∧
                (∀ z ∈ U_strip, HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z) ∧
                (∀ z ∈ U_strip,
                  HasDerivAt (Uobs K K' ν β M) (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) z) ∧
                DifferentiableOn ℂ (RQ K K' ν β) U_strip ∧
                DifferentiableOn ℂ (Uobs K K' ν β M) U_strip ∧
                ‖pinY0 K K' ν β M ω‖ ≤ N / P ∧
                ‖Actual.Fa K K' ν β‖ ≤ N * P ∧
                ‖FaY0 K K' ν β M‖ ≤ N * P ∧
                ‖burnOp K K' ν β‖ ≤ N * P ∧
                (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                  ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4)) ∧
                (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                  ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ))) ∧
                (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                  ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ) / 2)) ∧
                (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                  ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * P * (a + |z.im|) ^ (-(1 : ℝ))) ∧
                (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                  ‖Uobs K K' ν β M z‖ ≤ N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4))) ∧
                (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                  ‖Uobs K K' ν β M z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4)) :=
  ⟨unifEpsStar hF, unifEpsStar_pos hF, fun {_ν} h1 h2 {_M} {_ω} hM hω hωs hd =>
    family_ordinary_obs_package_at_unifEpsStar hF h1 h2 hM hω hωs hd⟩

/-- **Uniform-window `ordinarykernelv4:bands`** at `unifEpsStar hF` (SEAMS S9). -/
theorem ordinarykernelv4_bands_actual_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF)
    {M c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (b Cstar KN : ℝ) (DN : ℕ) (C_band : ℕ → ℝ) (β₀ : ℝ),
      0 < b ∧ b ≤ 1 / 4 ∧ 0 < Cstar ∧ 1 ≤ KN ∧ (∀ j, 0 < C_band j) ∧
      ∀ β ≥ β₀,
        ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
          let a := Actual.famA K K' ν β
          let P := famP K K' ν β
          let N := KN * (a + 1) ^ DN
          1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
          ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
            let V : Set ℂ := {z : ℂ | |z.re| < a / 64} ∩ {z : ℂ | -(ϖ / 2) < z.re}
            IsOpen V ∧
            (∀ z : ℂ, |z.re| ≤ b * a → z ∈ V) ∧
            DifferentiableOn ℂ (WM K K' ν β M ω ϖ) V ∧
            DifferentiableOn ℂ (kM K K' ν β M ω ϖ) V ∧
            DifferentiableOn ℂ (vM K K' ν β M ω ϖ) V ∧
            DifferentiableOn ℂ (pinM K K' ν β M ω) V ∧
            DifferentiableOn ℂ (Mord K K' ν β M ω ϖ) V ∧
            ∀ j : ℕ, ∀ z : ℂ, |z.re| ≤ b * a →
              let R := a + |z.im|
              (R ≤ Cstar * P ^ 2 →
                ‖iteratedDeriv j (WM K K' ν β M ω ϖ) z‖ +
                  ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ +
                  ‖iteratedDeriv j (vM K K' ν β M ω ϖ) z‖ ≤
                  C_band j * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) ∧
                ‖iteratedDeriv j (pinM K K' ν β M ω) z‖ ≤
                  C_band j * N ^ (j + 4) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) ∧
              (Cstar * P ^ 2 ≤ R →
                ‖iteratedDeriv j (WM K K' ν β M ω ϖ) z‖ +
                  ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ +
                  ‖iteratedDeriv j (vM K K' ν β M ω ϖ) z‖ ≤
                  C_band j * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) ∧
                ‖iteratedDeriv j (pinM K K' ν β M ω) z‖ ≤
                  C_band j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨_, _, KN, DN, β₀, hKN1, hobs_fam⟩ :=
    family_ordinary_obs_package_at_unifEpsStar hF hL1 hL2 hM0 hω hωs hd₀
  refine ⟨1 / 1024, 7200, KN, DN, ordinaryBandConst c₂ 7200, β₀,
    by norm_num, by norm_num, by norm_num, hKN1,
    fun j => ordinaryBandConst_pos hc₂ (by norm_num) j, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hU_open, hU_sub, hRQ_d, hU_d, _, _, hpin_bd, _, hFaY_bd, _,
    hRQ_lo, hRQ_hi, _, _, hobs_lo, hobs_hi⟩ := hobs_fam β hβ
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let N := KN * (a + 1) ^ DN
  have hN1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le hKN1 (one_le_pow₀ (by linarith : 1 ≤ a + 1))
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun ϖ hϖa _ hϖ2 => ?_⟩
  obtain ⟨hV_open, hV_sub, hW_d, hk_d, hv_d, hpin_d, hbands⟩ :=
    ordinarykernelv4_bands_uniform ha1 hP1 (by norm_num : (1 / 1024 : ℝ) ≤ 1 / 4)
      hϖa hϖ2 (by norm_num : (0 : ℝ) < 7200) hN1 hU_open hU_sub
      (RQ K K' ν β) (Uobs K K' ν β M) hRQ_d hU_d
      (pinY0 K K' ν β M ω) (FaY0 K K' ν β M) hpin_bd hFaY_bd
      hRQ_lo hRQ_hi hobs_lo hobs_hi
  exact ⟨hV_open, hV_sub, hW_d, hk_d, hv_d, hpin_d, triple_differentiableOn hW_d hk_d hv_d, hbands⟩


/-- **Headline uniform-window `ordinarykernelv4_bands_actual_unif` (SEAMS S9)**. -/
theorem ordinarykernelv4_bands_actual_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∀ {M c₁ c₂ : ℝ} {ω : ℝ → ℝ},
          0 < M → 0 < c₁ → c₁ ≤ c₂ →
          Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
          (∫ η, ω η * deriv innerTheta η ≠ 0) →
          ∃ (b Cstar KN : ℝ) (DN : ℕ) (C_band : ℕ → ℝ) (β₀ : ℝ),
            0 < b ∧ b ≤ 1 / 4 ∧ 0 < Cstar ∧ 1 ≤ KN ∧ (∀ j, 0 < C_band j) ∧
            ∀ β ≥ β₀,
              ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
                let a := Actual.famA K K' ν β
                let P := famP K K' ν β
                let N := KN * (a + 1) ^ DN
                1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
                ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                  let V : Set ℂ := {z : ℂ | |z.re| < a / 64} ∩ {z : ℂ | -(ϖ / 2) < z.re}
                  IsOpen V ∧
                  (∀ z : ℂ, |z.re| ≤ b * a → z ∈ V) ∧
                  DifferentiableOn ℂ (WM K K' ν β M ω ϖ) V ∧
                  DifferentiableOn ℂ (kM K K' ν β M ω ϖ) V ∧
                  DifferentiableOn ℂ (vM K K' ν β M ω ϖ) V ∧
                  DifferentiableOn ℂ (pinM K K' ν β M ω) V ∧
                  DifferentiableOn ℂ (Mord K K' ν β M ω ϖ) V ∧
                  ∀ j : ℕ, ∀ z : ℂ, |z.re| ≤ b * a →
                    let R := a + |z.im|
                    (R ≤ Cstar * P ^ 2 →
                      ‖iteratedDeriv j (WM K K' ν β M ω ϖ) z‖ +
                        ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ +
                        ‖iteratedDeriv j (vM K K' ν β M ω ϖ) z‖ ≤
                        C_band j * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) ∧
                      ‖iteratedDeriv j (pinM K K' ν β M ω) z‖ ≤
                        C_band j * N ^ (j + 4) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) ∧
                    (Cstar * P ^ 2 ≤ R →
                      ‖iteratedDeriv j (WM K K' ν β M ω ϖ) z‖ +
                        ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ +
                        ‖iteratedDeriv j (vM K K' ν β M ω ϖ) z‖ ≤
                        C_band j * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) ∧
                      ‖iteratedDeriv j (pinM K K' ν β M ω) z‖ ≤
                        C_band j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) :=
  ⟨unifEpsStar hF, unifEpsStar_pos hF, fun {_ν} h1 h2 {_M _c₁ _c₂} {_ω} hM hc₁ hc₁₂ hω hωs hd =>
    ordinarykernelv4_bands_actual_at_unifEpsStar hF h1 h2 hM hc₁ hc₁₂ hω hωs hd⟩

/-! ### Section 2: Shared `ActualK4` Helpers & Uniform-Window `ordinarykernelv4:theorem` -/

lemma central_filter_split_X {E : Type*} [AddCommGroup E] [Module ℂ E]
    {z a ϖ : ℂ} (hza : z + a ≠ 0) (hzϖ : z + ϖ ≠ 0) (hϖa : ϖ - a ≠ 0)
    (R0 F0 x0 x1 : E) (p0 c0 c1 s0 s1 : ℂ) :
    R0 + (z + a)⁻¹ • (s0 • x0 + s1 • x1) -
        ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
    (R0 - ((ϖ / (z + ϖ)) * p0) • F0) +
      ((z + a)⁻¹ • ((s0 • x0 - ((ϖ / (ϖ - a)) * c0 * s0) • F0) +
                    (s1 • x1 - ((ϖ / (ϖ - a)) * c1 * s1) • F0)) +
       (z + ϖ)⁻¹ • (((ϖ / (ϖ - a)) * c0 * s0) • F0 +
                    ((ϖ / (ϖ - a)) * c1 * s1) • F0)) := by
  obtain ⟨hpf, -⟩ := partial_frac_filter hza hzϖ hϖa
  have hsc : ∀ c s : ℂ,
      -((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s * c))) =
        -((z + a)⁻¹ * ((ϖ / (ϖ - a)) * c * s)) + (z + ϖ)⁻¹ * ((ϖ / (ϖ - a)) * c * s) := fun c s => by
    linear_combination -(s * c) * hpf
  have hF : ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
      ((ϖ / (z + ϖ)) * p0) • F0 +
      ((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s0 * c0))) • F0 +
      ((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s1 * c1))) • F0 := by
    rw [← add_smul, ← add_smul]; congr 1; ring
  rw [hF]
  have hstep : ∀ c s : ℂ,
      -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s * c))) • F0) =
        -(((z + a)⁻¹ * ((ϖ / (ϖ - a)) * c * s)) • F0) +
        ((z + ϖ)⁻¹ * ((ϖ / (ϖ - a)) * c * s)) • F0 := fun c s => by
    rw [← neg_smul, hsc c s, add_smul, neg_smul]
  simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg, neg_add]
  rw [hstep c0 s0, hstep c1 s1]
  abel_nf

/-- Variant of `central_filter_split_X` matching `(VG_raw - VG_fil)` and `VG_fil`. -/
lemma central_filter_split_X2 {E : Type*} [AddCommGroup E] [Module ℂ E]
    {z a ϖ : ℂ} (hza : z + a ≠ 0) (hzϖ : z + ϖ ≠ 0) (hϖa : ϖ - a ≠ 0)
    (R0 F0 x0 x1 : E) (p0 c0 c1 s0 s1 : ℂ) :
    R0 + (z + a)⁻¹ • (s0 • x0 + s1 • x1) -
        ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
    (R0 - ((ϖ / (z + ϖ)) * p0) • F0) +
      ((z + a)⁻¹ • ((s0 • x0 + s1 • x1) -
                    (((ϖ / (ϖ - a)) * c0 * s0) • F0 + ((ϖ / (ϖ - a)) * c1 * s1) • F0)) +
       (z + ϖ)⁻¹ • (((ϖ / (ϖ - a)) * c0 * s0) • F0 +
                    ((ϖ / (ϖ - a)) * c1 * s1) • F0)) := by
  refine (central_filter_split_X hza hzϖ hϖa R0 F0 x0 x1 p0 c0 c1 s0 s1).trans ?_
  simp only [smul_add, smul_neg, sub_eq_add_neg, neg_add]
  abel_nf

/-- Abstract ℂ-module partial-fraction split for the full artificial filtered field in `Y₀`
(with `φ_i = χ_i + c_i F_a`). -/
lemma central_filter_split_Y {E : Type*} [AddCommGroup E] [Module ℂ E]
    {z a ϖ : ℂ} (hza : z + a ≠ 0) (hzϖ : z + ϖ ≠ 0) (hϖa : ϖ - a ≠ 0)
    (U0 F0 φ0 φ1 χ0 χ1 : E) (p0 c0 c1 s0 s1 : ℂ)
    (hφ0 : φ0 = χ0 + c0 • F0) (hφ1 : φ1 = χ1 + c1 • F0) :
    U0 + (z + a)⁻¹ • (s0 • φ0 + s1 • φ1) -
        ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
    (U0 - ((ϖ / (z + ϖ)) * p0) • F0) +
      (z + a)⁻¹ • ((s0 • χ0 - (a * c0 / (ϖ - a) * s0) • F0) +
                   (s1 • χ1 - (a * c1 / (ϖ - a) * s1) • F0)) +
      (z + ϖ)⁻¹ • (((ϖ / (ϖ - a)) * c0 * s0) • F0 +
                   ((ϖ / (ϖ - a)) * c1 * s1) • F0) := by
  subst hφ0; subst hφ1
  have hsc : ∀ c s : ℂ,
      (z + a)⁻¹ * (s * c) - (ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s * c)) =
        -((z + a)⁻¹ * (a * c / (ϖ - a) * s)) + (z + ϖ)⁻¹ * ((ϖ / (ϖ - a)) * c * s) := fun c s => by
    field_simp [hza, hzϖ, hϖa]; ring
  have hF : ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
      ((ϖ / (z + ϖ)) * p0) • F0 +
      ((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s0 * c0))) • F0 +
      ((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s1 * c1))) • F0 := by
    rw [← add_smul, ← add_smul]; congr 1; ring
  have hstep : ∀ c s : ℂ,
      ((z + a)⁻¹ * (s * c)) • F0 + -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s * c))) • F0) =
        -(((z + a)⁻¹ * (a * c / (ϖ - a) * s)) • F0) +
        ((z + ϖ)⁻¹ * ((ϖ / (ϖ - a)) * c * s)) • F0 := fun c s => by
    rw [← sub_eq_add_neg, ← sub_smul, hsc c s, add_smul, neg_smul]
  rw [hF]
  simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg, neg_add]
  have h0 := hstep c0 s0
  have h1 := hstep c1 s1
  have hLHS : U0 + (((z + a)⁻¹ * s0) • χ0 + ((z + a)⁻¹ * (s0 * c0)) • F0 +
      (((z + a)⁻¹ * s1) • χ1 + ((z + a)⁻¹ * (s1 * c1)) • F0)) +
      (-(((ϖ / (z + ϖ)) * p0) • F0) + -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s0 * c0))) • F0) +
        -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s1 * c1))) • F0)) =
      (U0 + -(((ϖ / (z + ϖ)) * p0) • F0)) + ((z + a)⁻¹ * s0) • χ0 + ((z + a)⁻¹ * s1) • χ1 +
      (((z + a)⁻¹ * (s0 * c0)) • F0 + -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s0 * c0))) • F0)) +
      (((z + a)⁻¹ * (s1 * c1)) • F0 + -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s1 * c1))) • F0)) := by abel_nf
  rw [hLHS, h0, h1]
  abel_nf



set_option maxHeartbeats 2400000 in
lemma ordinarykernelv4_pointwise_step
    {K K' : ℝ → ℝ → ℝ} {ν β M c₁ c₂ b c Cstar N Cdyad ϖ : ℝ} {ω : ℝ → ℝ}
    (ha : 0 < Actual.famA K K' ν β) (hP0 : 0 < famP K K' ν β)
    (ha1 : 1 ≤ Actual.famA K K' ν β) (hP1 : 1 ≤ famP K K' ν β)
    (hc : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4)
    (hc₁ : 0 < c₁) (hϖa : 2 * Actual.famA K K' ν β ≤ ϖ)
    (hϖ1 : c₁ * famP K K' ν β ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * famP K K' ν β)
    (hCs : 0 < Cstar) (hN : 1 ≤ N) (hCd : 0 < Cdyad)
    (hdyad : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a' b' c' D : ℝ} {M' : ℂ → E} {U : Set ℂ},
      1 ≤ a' → 0 < c' → c' < b' → 0 ≤ D →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b' * a' → z ∈ U) → DifferentiableOn ℂ M' U →
      (∀ z : ℂ, |z.re| ≤ b' * a' →
        ‖M' z‖ ≤ D * (a' + |z.im|) ^ (-(3 : ℝ) / 4) ∧
        ‖deriv M' z‖ ≤ D * (a' + |z.im|) ^ (-(3 : ℝ) / 2) ∧
        ‖deriv (deriv M') z‖ ≤ D * (a' + |z.im|) ^ (-(9 : ℝ) / 4)) →
      IsInvFourierCont (fun η : ℝ => M' ((η : ℂ) * I))
        (invFourierCont (fun η : ℝ => M' ((η : ℂ) * I))) ∧
      (∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b' * a' * |t|) * ‖invFourierCont (fun η : ℝ => M' ((η : ℂ) * I)) t‖ ≤ Cdyad * D) ∧
      (∀ q : ℕ,
        Integrable (fun t : ℝ =>
          |t| ^ q * Real.exp (c' * a' * |t|) * ‖invFourierCont (fun η : ℝ => M' ((η : ℂ) * I)) t‖) volume ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c' * a' * |t|) *
            ‖invFourierCont (fun η : ℝ => M' ((η : ℂ) * I)) t‖ ≤
          Cdyad * (q.factorial : ℝ) / ((b' - c') * a') ^ q * D))
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : ∀ z : ℂ, |z.re| ≤ b * Actual.famA K K' ν β → z ∈ U)
    (hRQ_d : ∀ z ∈ U, HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z)
    (hU_d : ∀ z ∈ U, HasDerivAt (Uobs K K' ν β M)
      (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) z)
    (hℓ : ‖pinY0 K K' ν β M ω‖ ≤ N / famP K K' ν β)
    (hFa : ‖FaY0 K K' ν β M‖ ≤ N * famP K K' ν β)
    (hRQ_lo : ∀ z : ℂ, |z.re| ≤ b * Actual.famA K K' ν β → Actual.famA K K' ν β + |z.im| ≤ Cstar * famP K K' ν β ^ 2 →
      ‖RQ K K' ν β z‖ ≤ N * (Actual.famA K K' ν β + |z.im|) ^ (-(3 : ℝ) / 4))
    (hRQ_hi : ∀ z : ℂ, |z.re| ≤ b * Actual.famA K K' ν β → Cstar * famP K K' ν β ^ 2 ≤ Actual.famA K K' ν β + |z.im| →
      ‖RQ K K' ν β z‖ ≤ N * (Actual.famA K K' ν β + |z.im|) ^ (-(1 : ℝ)))
    (hobs_lo : ∀ z : ℂ, |z.re| ≤ b * Actual.famA K K' ν β → Actual.famA K K' ν β + |z.im| ≤ Cstar * famP K K' ν β ^ 2 →
      ‖Uobs K K' ν β M z‖ ≤ N * (famP K K' ν β * ‖RQ K K' ν β z‖ +
        √(famP K K' ν β) * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)))
    (hobs_hi : ∀ z : ℂ, |z.re| ≤ b * Actual.famA K K' ν β → Cstar * famP K K' ν β ^ 2 ≤ Actual.famA K K' ν β + |z.im| →
      ‖Uobs K K' ν β M z‖ ≤ N * √(famP K K' ν β) * (Actual.famA K K' ν β + |z.im|) ^ (-(3 : ℝ) / 4))
    (φX : Fin 2 → X2Space (Actual.famA K K' ν β)) (ψ : Fin 2 → X2Space (Actual.famA K K' ν β) →L[ℂ] ℂ)
    (hφ_dom : ∀ i : Fin 2, R10.pairFormDomain ha (φX i))
    (hPi_sum : ∀ g : X2Space (Actual.famA K K' ν β), PiCen K K' ν β g = ∑ i : Fin 2, ψ i g • φX i)
    (hψ_bd : ∀ i : Fin 2, ‖ψ i‖ ≤ N)
    (hpin_split : ∀ i : Fin 2,
      let φY := Actual.toY0 (M := M) ha (Actual.prof K K' ν β) hP0 (φX i) (hφ_dom i)
      let c_i := pinY0 K K' ν β M ω φY
      let χ_i := φY - c_i • FaY0 K K' ν β M
      ‖c_i‖ ≤ N / famP K K' ν β ∧ ‖χ_i‖ ≤ N / famP K K' ν β) :
    let a := Actual.famA K K' ν β
    let P := famP K K' ν β
    let C_pt := ordThmPtConst Cdyad c₁ c₂ Cstar
    let C_mom := ordThmMomConst Cdyad b c c₁ c₂ Cstar
    IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I)) (Kord K K' ν β M ω ϖ) ∧
    IsInvFourierCont (fun η => pinM K K' ν β M ω ((η : ℂ) * I)) (KordPin K K' ν β M ω) ∧
    IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I)) (KordFull K K' ν β M ω ϖ) ∧
    IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I)) (KordPinFull K K' ν β M ω) ∧
    (∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_pt * N ^ 6 * P ∧
      |t| * Real.exp (b * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_pt * N ^ 6 ∧
      |t| * Real.exp (b * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤ C_pt * (a + 1) * N ^ 6 * P ∧
      |t| * Real.exp (b * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤ C_pt * N ^ 6) ∧
    (∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_mom q * N ^ 6 * P / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_mom q * N ^ 6 / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤
        C_mom q * (a + 1) * N ^ 6 * P / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤
        C_mom q * N ^ 6 / a ^ q) := by
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  have ha0 : 0 < a := ha
  have ha1_let : 1 ≤ a := ha1
  have hP0_let : 0 < P := hP0
  have hϖa_let : 2 * a ≤ ϖ := hϖa
  have hϖ0 : 0 < ϖ := by linarith
  have hc₂ : 0 < c₂ := by
    have : c₁ * P ≤ c₂ * P := hϖ1.trans hϖ2
    have h1 : c₁ ≤ c₂ := le_of_mul_le_mul_right this hP0
    linarith
  have hbc : 0 < b - c := by linarith
  have hϖ_sub : ϖ / 2 ≤ ϖ - a := by linarith
  have hϖ_sub0 : 0 < ϖ - a := by linarith
  have hϖ_over : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ hϖ_sub0]; linarith
  have hN_pow : ∀ m ≤ 6, N ^ m ≤ N ^ 6 := fun m hm => pow_le_pow_right₀ hN hm
  -- 1. Uniform band derivatives for `WM, kM, vM, pinM`
  obtain ⟨hV_open, hV_sub, hW_diff, hk_diff, hv_diff, hpin_diff, hband⟩ :=
    ordinarykernelv4_bands_uniform ha1 hP1 hb hϖa hϖ2 hCs hN hU hU_sub
      (RQ K K' ν β) (Uobs K K' ν β M) hRQ_d hU_d (pinY0 K K' ν β M ω) (FaY0 K K' ν β M)
      hℓ hFa hRQ_lo hRQ_hi hobs_lo hobs_hi
  set Bmax : ℝ := max (ordinaryBandConst c₂ Cstar 0)
    (max (ordinaryBandConst c₂ Cstar 1) (ordinaryBandConst c₂ Cstar 2))
  have hBmax0 : 0 < Bmax := lt_of_lt_of_le (ordinaryBandConst_pos hc₂ hCs 0) (le_max_left _ _)
  have hunif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ b * a →
      (‖iteratedDeriv j (WM K K' ν β M ω ϖ) z‖ + ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ +
        ‖iteratedDeriv j (vM K K' ν β M ω ϖ) z‖ ≤
          Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4))) ∧
      ‖iteratedDeriv j (pinM K K' ν β M ω) z‖ ≤
        Bmax * N ^ 6 * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hCj : ordinaryBandConst c₂ Cstar j ≤ Bmax := by
      unfold Bmax; interval_cases j
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hNj : N ^ (j + 4) ≤ N ^ 6 := hN_pow (j + 4) (by omega)
    have hsqrtP : √P ≤ P := by rw [Real.sqrt_le_left hP0.le]; exact le_self_pow₀ hP1 (by norm_num)
    have hPinv : P ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc P ^ (-(1 : ℝ) / 2) ≤ P ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        _ = 1 := Real.rpow_zero P
    have hRpow : R ^ (-(3 : ℝ) / 4 - (j : ℝ)) ≤ R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
    obtain ⟨hlo, hhi⟩ := hband j z hz
    rcases le_or_gt R (Cstar * P ^ 2) with hR | hR
    · obtain ⟨h1, h2⟩ := hlo hR
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hCj hNj (by positivity) hBmax0.le) hP0.le)
          (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul hCj hNj (by positivity) hBmax0.le) (by positivity)
    · obtain ⟨h1, h2⟩ := hhi hR.le
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · exact mul_le_mul
          (mul_le_mul (mul_le_mul hCj hNj (by positivity) hBmax0.le) hsqrtP (Real.sqrt_nonneg _) (by positivity))
          hRpow (by positivity) (by positivity)
      · calc ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))
            ≤ (Bmax * N ^ 6) * 1 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
              mul_le_mul (mul_le_mul (mul_le_mul hCj hNj (by positivity) hBmax0.le) hPinv (by positivity) (by positivity))
                hRpow (by positivity) (by positivity)
          _ = Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
  -- 2. Invert `WM`, `kM`, `vM`, `pinM` via `hdyad` into canonical `invFourierCont`
  have hcomp_inv : ∀ (F : ℂ → X2Space a →L[ℂ] Actual.Y0Space a P M),
      DifferentiableOn ℂ F (U ∩ {z : ℂ | -(ϖ / 2) < z.re}) →
      (∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ b * a →
        ‖iteratedDeriv j F z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4))) →
      IsInvFourierCont (fun η => F ((η : ℂ) * I)) (invFourierCont (fun η => F ((η : ℂ) * I))) ∧
      (∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖ ≤
        Cdyad * (Bmax * N ^ 6 * P)) ∧
      (∀ q : ℕ,
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖ ≤
          Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P)) := fun F hFd hFb =>
    hdyad ha1 hc hcb (by positivity) hV_open hV_sub hFd fun z hz => by
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hFb 0 (by norm_num) z hz; rw [iteratedDeriv_zero] at h0; convert h0 using 2; norm_num
      · have h1 := hFb 1 (by norm_num) z hz; rw [iteratedDeriv_one] at h1; convert h1 using 2; norm_num
      · have h2 := hFb 2 (by norm_num) z hz; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; convert h2 using 2; norm_num
  have hscal_inv : ∀ (F : ℂ → X2Space a →L[ℂ] ℂ) (D : ℝ), 0 ≤ D →
      DifferentiableOn ℂ F (U ∩ {z : ℂ | -(ϖ / 2) < z.re}) →
      (∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ b * a →
        ‖iteratedDeriv j F z‖ ≤ D * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4))) →
      IsInvFourierCont (fun η => F ((η : ℂ) * I)) (invFourierCont (fun η => F ((η : ℂ) * I))) ∧
      (∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖ ≤ Cdyad * D) ∧
      (∀ q : ℕ,
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖ ≤
          Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * D) := fun F D hD hFd hFb =>
    hdyad ha1 hc hcb hD hV_open hV_sub hFd fun z hz => by
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hFb 0 (by norm_num) z hz; rw [iteratedDeriv_zero] at h0; convert h0 using 2; norm_num
      · have h1 := hFb 1 (by norm_num) z hz; rw [iteratedDeriv_one] at h1; convert h1 using 2; norm_num
      · have h2 := hFb 2 (by norm_num) z hz; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; convert h2 using 2; norm_num
  obtain ⟨hKW_ifc, hKW_pt, hKW_mom⟩ := hcomp_inv (WM K K' ν β M ω ϖ) hW_diff fun j hj z hz =>
    le_trans (by
      linarith [norm_nonneg (iteratedDeriv j (kM K K' ν β M ω ϖ) z),
        norm_nonneg (iteratedDeriv j (vM K K' ν β M ω ϖ) z)]) (hunif j hj z hz).1
  obtain ⟨hKk_ifc, hKk_pt, hKk_mom⟩ := hscal_inv (kM K K' ν β M ω ϖ) (Bmax * N ^ 6 * P) (by positivity) hk_diff
    fun j hj z hz => le_trans (by
      linarith [norm_nonneg (iteratedDeriv j (WM K K' ν β M ω ϖ) z),
        norm_nonneg (iteratedDeriv j (vM K K' ν β M ω ϖ) z)]) (hunif j hj z hz).1
  obtain ⟨hKv_ifc, hKv_pt, hKv_mom⟩ := hscal_inv (vM K K' ν β M ω ϖ) (Bmax * N ^ 6 * P) (by positivity) hv_diff
    fun j hj z hz => le_trans (by
      linarith [norm_nonneg (iteratedDeriv j (WM K K' ν β M ω ϖ) z),
        norm_nonneg (iteratedDeriv j (kM K K' ν β M ω ϖ) z)]) (hunif j hj z hz).1
  obtain ⟨hKpin_ifc, hKpin_pt, hKpin_mom⟩ := hscal_inv (pinM K K' ν β M ω) (Bmax * N ^ 6) (by positivity) hpin_diff
    fun j hj z hz => (hunif j hj z hz).2
  -- Assemble canonical `Kord` as `(KW).prod ((Kk).prod (Kv))`
  let KW_c := invFourierCont (fun η => WM K K' ν β M ω ϖ ((η : ℂ) * I))
  let Kk_c := invFourierCont (fun η => kM K K' ν β M ω ϖ ((η : ℂ) * I))
  let Kv_c := invFourierCont (fun η => vM K K' ν β M ω ϖ ((η : ℂ) * I))
  have hKord_cand : IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => (KW_c t).prod ((Kk_c t).prod (Kv_c t))) :=
    isInvFourierCont_prod hKW_ifc (isInvFourierCont_prod hKk_ifc hKv_ifc)
  have hKord_eq : Kord K K' ν β M ω ϖ = fun t => (KW_c t).prod ((Kk_c t).prod (Kv_c t)) :=
    invFourierCont_eq_of_spec hKord_cand
  have hKord_ifc : IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I))
      (Kord K K' ν β M ω ϖ) := by rw [hKord_eq]; exact hKord_cand
  have hKord_norm : ∀ t : ℝ, ‖Kord K K' ν β M ω ϖ t‖ ≤ ‖KW_c t‖ + ‖Kk_c t‖ + ‖Kv_c t‖ := fun t => by
    rw [hKord_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    simp only [ContinuousLinearMap.prod_apply]
    have h1 := (KW_c t).le_opNorm g
    have h2 := (Kk_c t).le_opNorm g
    have h3 := (Kv_c t).le_opNorm g
    rw [Prod.norm_def]
    refine max_le (by nlinarith [norm_nonneg (Kk_c t), norm_nonneg (Kv_c t), norm_nonneg g]) ?_
    rw [Prod.norm_def]
    exact max_le (by nlinarith [norm_nonneg (KW_c t), norm_nonneg (Kv_c t), norm_nonneg g])
      (by nlinarith [norm_nonneg (KW_c t), norm_nonneg (Kk_c t), norm_nonneg g])
  have hKord_pt : ∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤
      3 * Cdyad * Bmax * N ^ 6 * P := fun t ht => by
    calc |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖
        ≤ |t| * Real.exp (b * a * |t|) * (‖KW_c t‖ + ‖Kk_c t‖ + ‖Kv_c t‖) :=
          mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity)
      _ = |t| * Real.exp (b * a * |t|) * ‖KW_c t‖ + |t| * Real.exp (b * a * |t|) * ‖Kk_c t‖ +
            |t| * Real.exp (b * a * |t|) * ‖Kv_c t‖ := by ring
      _ ≤ Cdyad * (Bmax * N ^ 6 * P) + Cdyad * (Bmax * N ^ 6 * P) + Cdyad * (Bmax * N ^ 6 * P) :=
          add_le_add (add_le_add (hKW_pt t ht) (hKk_pt t ht)) (hKv_pt t ht)
      _ = 3 * Cdyad * Bmax * N ^ 6 * P := by ring
  have hKord_mom : ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤
        (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P / a ^ q := fun q => by
    have hint : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume := by
      refine (((hKW_mom q).1.add (hKk_mom q).1).add (hKv_mom q).1).mono'
        ((((continuous_abs.pow q).mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_abs))).aestronglyMeasurable).mul
          hKord_ifc.1.aestronglyMeasurable.norm)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      exact (mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity)).trans_eq (by ring)
    refine ⟨hint, ?_⟩
    have hsum : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤
        (∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_c t‖) +
        (∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kk_c t‖) +
        (∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kv_c t‖) := by
      have h12 : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW_c t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖Kk_c t‖) volume := (hKW_mom q).1.add (hKk_mom q).1
      rw [← integral_add (hKW_mom q).1 (hKk_mom q).1, ← integral_add h12 (hKv_mom q).1]
      refine integral_mono hint (h12.add (hKv_mom q).1) fun t => ?_
      exact (mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity)).trans_eq (by ring)
    refine hsum.trans ?_
    have h3 := add_le_add (add_le_add (hKW_mom q).2 (hKk_mom q).2) (hKv_mom q).2
    refine h3.trans_eq ?_
    rw [mul_pow]; field_simp [hbc.ne', ha0.ne']; ring
  -- 3. Explicit central mode kernels `K_pin_cen` and `K_ord_cen` via `causalExpKernel`
  let φY : Fin 2 → Actual.Y0Space a P M := fun i => Actual.toY0 (M := M) ha (Actual.prof K K' ν β) hP0 (φX i) (hφ_dom i)
  let cc : Fin 2 → ℂ := fun i => pinY0 K K' ν β M ω (φY i)
  let χY : Fin 2 → Actual.Y0Space a P M := fun i => φY i - cc i • FaY0 K K' ν β M
  have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0 φX ψ hφ_dom hPi_sum
  -- Central pin operator `V_pin_cen = ∑ i, cc_i • ψ_i`
  let V_pin_cen : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, cc i • ψ i
  have hpinArt_eq : (fun η : ℝ => pinMArt K K' ν β M ω ((η : ℂ) * I)) =
      fun η : ℝ => pinM K K' ν β M ω ((η : ℂ) * I) + (((η : ℂ) * I + (a : ℂ))⁻¹ • V_pin_cen) := by
    funext η
    refine ContinuousLinearMap.ext fun g => ?_
    simp only [pinMArt, pinM, UobsArt, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, map_add, map_smul, hPiY0, sum_apply,
      ContinuousLinearMap.smulRight_apply, map_sum, V_pin_cen, smul_eq_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hKpinFull_cand : IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I))
      (fun t => KordPin K K' ν β M ω t + causalExpKernel a V_pin_cen t) := by
    rw [hpinArt_eq]
    exact isInvFourierCont_add hKpin_ifc (isInvFourierCont_causalExpKernel ha0 V_pin_cen)
  have hKpinFull_eq : (KordPinFull K K' ν β M ω : ℝ → X2Space a →L[ℂ] ℂ) =
      fun t => KordPin K K' ν β M ω t + causalExpKernel a V_pin_cen t :=
    invFourierCont_eq_of_spec hKpinFull_cand
  have hKpinFull_ifc : IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I))
      (KordPinFull K K' ν β M ω) := by
    rw [hKpinFull_eq]; exact hKpinFull_cand
  have hVpin_norm : ‖V_pin_cen‖ ≤ 2 * N ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖cc i • ψ i‖ ≤ N ^ 2 / P := fun i => by
      rw [norm_smul]
      calc ‖cc i‖ * ‖ψ i‖ ≤ (N / P) * N := mul_le_mul (hpin_split i).1 (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = N ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  -- Central ordinary operators `V_ord_a` (decay rate `a`) and `V_ord_ϖ` (decay rate `ϖ`)
  let r_wa : ℂ := ((ϖ : ℂ) / ((ϖ : ℂ) - (a : ℂ)))
  let V_W_a : X2Space a →L[ℂ] Actual.Y0Space a P M :=
    ∑ i : Fin 2, ((ψ i).smulRight (χY i) - ((a : ℂ) * cc i / ((ϖ : ℂ) - (a : ℂ))) • (ψ i).smulRight (FaY0 K K' ν β M))
  let V_W_ϖ : X2Space a →L[ℂ] Actual.Y0Space a P M :=
    ∑ i : Fin 2, (r_wa * cc i) • (ψ i).smulRight (FaY0 K K' ν β M)
  let V_k_a : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, (r_wa * cc i) • ψ i
  let V_k_ϖ : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, (-(r_wa * cc i)) • ψ i
  let V_v_a : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, (-((a : ℂ) * r_wa * cc i)) • ψ i
  let V_v_ϖ : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, ((ϖ : ℂ) * r_wa * cc i) • ψ i
  let V_ord_a : X2Space a →L[ℂ] YSpace a P M := V_W_a.prod (V_k_a.prod V_v_a)
  let V_ord_ϖ : X2Space a →L[ℂ] YSpace a P M := V_W_ϖ.prod (V_k_ϖ.prod V_v_ϖ)
  have hMordArt_eq : (fun η : ℝ => MordArt K K' ν β M ω ϖ ((η : ℂ) * I)) =
      fun η : ℝ => Mord K K' ν β M ω ϖ ((η : ℂ) * I) +
        ((((η : ℂ) * I + (a : ℂ))⁻¹ • V_ord_a) + (((η : ℂ) * I + (ϖ : ℂ))⁻¹ • V_ord_ϖ)) := by
    funext η
    set z : ℂ := (η : ℂ) * I
    have hza : z + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hϖaC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by
      have : ((ϖ - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_sub0.ne'
      simpa using this
    obtain ⟨hpf_k, hpf_v⟩ := partial_frac_filter hza hzϖ hϖaC
    refine ContinuousLinearMap.ext fun g => Prod.ext ?_ (Prod.ext ?_ ?_)
    · -- `W` component
      have hW_eq : WMArt K K' ν β M ω ϖ z g = WM K K' ν β M ω ϖ z g +
          (z + (a : ℂ))⁻¹ • V_W_a g + (z + (ϖ : ℂ))⁻¹ • V_W_ϖ g := by
        simp only [WMArt, WM, kMArt, kM, pinMArt, pinM, UobsArt, sub_apply,
          add_apply, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, hPiY0, map_add,
          map_smul, smul_eq_mul, smul_smul, V_W_a, V_W_ϖ, r_wa, Fin.sum_univ_two]
        exact central_filter_split_Y hza hzϖ hϖaC (Uobs K K' ν β M z g) (FaY0 K K' ν β M)
          (φY 0) (φY 1) (χY 0) (χY 1)
          (pinY0 K K' ν β M ω (Uobs K K' ν β M z g)) (cc 0) (cc 1) (ψ 0 g) (ψ 1 g)
          (sub_add_cancel _ _).symm (sub_add_cancel _ _).symm
      simpa [MordArt, Mord, V_ord_a, V_ord_ϖ, add_assoc] using hW_eq
    · -- `k` component
      have hk_eq : kMArt K K' ν β M ω ϖ z g = kM K K' ν β M ω ϖ z g +
          (z + (a : ℂ))⁻¹ * V_k_a g + (z + (ϖ : ℂ))⁻¹ * V_k_ϖ g := by
        simp only [kMArt, kM, pinMArt, pinM, UobsArt, ContinuousLinearMap.comp_apply,
          add_apply, smul_apply, hPiY0,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          smul_eq_mul, V_k_a, V_k_ϖ, r_wa, Fin.sum_univ_two]
        linear_combination (cc 0 * ψ 0 g + cc 1 * ψ 1 g) * hpf_k
      simpa [MordArt, Mord, V_ord_a, V_ord_ϖ, smul_eq_mul, add_assoc] using hk_eq
    · -- `v` component
      have hv_eq : vMArt K K' ν β M ω ϖ z g = vM K K' ν β M ω ϖ z g +
          (z + (a : ℂ))⁻¹ * V_v_a g + (z + (ϖ : ℂ))⁻¹ * V_v_ϖ g := by
        simp only [vMArt, vM, pinMArt, pinM, UobsArt, ContinuousLinearMap.comp_apply,
          add_apply, smul_apply, hPiY0,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          smul_eq_mul, V_v_a, V_v_ϖ, r_wa, Fin.sum_univ_two]
        linear_combination (cc 0 * ψ 0 g + cc 1 * ψ 1 g) * hpf_v
      simpa [MordArt, Mord, V_ord_a, V_ord_ϖ, smul_eq_mul, add_assoc] using hv_eq
  have hKordFull_cand : IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => Kord K K' ν β M ω ϖ t + (causalExpKernel a V_ord_a t + causalExpKernel ϖ V_ord_ϖ t)) := by
    rw [hMordArt_eq]
    exact isInvFourierCont_add hKord_ifc
      (isInvFourierCont_add (isInvFourierCont_causalExpKernel ha0 V_ord_a)
        (isInvFourierCont_causalExpKernel hϖ0 V_ord_ϖ))
  have hKordFull_eq : KordFull K K' ν β M ω ϖ =
      fun t => Kord K K' ν β M ω ϖ t + (causalExpKernel a V_ord_a t + causalExpKernel ϖ V_ord_ϖ t) :=
    invFourierCont_eq_of_spec hKordFull_cand
  have hKordFull_ifc : IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KordFull K K' ν β M ω ϖ) := by rw [hKordFull_eq]; exact hKordFull_cand
  -- Norm bounds on `V_ord_a` and `V_ord_ϖ`
  have hrwa_norm : ‖r_wa‖ ≤ 2 := by
    have h1 : ‖r_wa‖ = ϖ / (ϖ - a) := by
      unfold r_wa
      rw [show (ϖ : ℂ) - (a : ℂ) = ((ϖ - a : ℝ) : ℂ) by push_cast; rfl, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hϖ0.le,
        Real.norm_of_nonneg hϖ_sub0.le]
    rw [h1]; exact hϖ_over
  have hN2_le : N ^ 2 ≤ N ^ 6 := hN_pow 2 (by norm_num)
  have hN3_le : N ^ 3 ≤ N ^ 6 := hN_pow 3 (by norm_num)
  have hVWa_norm : ‖V_W_a‖ ≤ 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(ψ i).smulRight (χY i) -
        ((a : ℂ) * cc i / ((ϖ : ℂ) - (a : ℂ))) • (ψ i).smulRight (FaY0 K K' ν β M)‖ ≤
        (1 + 2 / c₁) * (a + 1) * N ^ 3 / P := fun i => by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(ψ i).smulRight (χY i)‖ ≤ N ^ 2 / P := by
        refine (opNorm_smulRight_le _ _).trans ?_
        calc ‖ψ i‖ * ‖χY i‖ ≤ N * (N / P) := mul_le_mul (hψ_bd i) (hpin_split i).2 (norm_nonneg _) (by positivity)
          _ = N ^ 2 / P := by ring
      have h1' : N ^ 2 / P ≤ 1 * (a + 1) * N ^ 3 / P := by
        refine div_le_div_of_nonneg_right ?_ hP0.le
        have hN23 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN (by norm_num)
        nlinarith [pow_pos (show 0 < N by linarith) 3]
      have ha_sub : a / (ϖ - a) ≤ 2 * a / (c₁ * P) := by
        calc a / (ϖ - a) ≤ a / (ϖ / 2) := div_le_div_of_nonneg_left ha0.le (by positivity) hϖ_sub
          _ = 2 * a / ϖ := by ring
          _ ≤ 2 * a / (c₁ * P) := div_le_div_of_nonneg_left (by positivity) (by positivity) hϖ1
      have h2 : ‖((a : ℂ) * cc i / ((ϖ : ℂ) - (a : ℂ))) • (ψ i).smulRight (FaY0 K K' ν β M)‖ ≤
          (2 / c₁) * (a + 1) * N ^ 3 / P := by
        rw [norm_smul, norm_div, norm_mul, show (ϖ : ℂ) - (a : ℂ) = ((ϖ - a : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hϖ_sub0.le]
        have hsr : ‖(ψ i).smulRight (FaY0 K K' ν β M)‖ ≤ N ^ 2 * P :=
          (opNorm_smulRight_le _ _).trans
            ((mul_le_mul (hψ_bd i) hFa (norm_nonneg _) (by positivity)).trans_eq (by ring))
        calc (a * ‖cc i‖ / (ϖ - a)) * ‖(ψ i).smulRight (FaY0 K K' ν β M)‖
            = (a / (ϖ - a)) * ‖cc i‖ * ‖(ψ i).smulRight (FaY0 K K' ν β M)‖ := by ring
          _ ≤ (2 * a / (c₁ * P)) * (N / P) * (N ^ 2 * P) :=
              mul_le_mul (mul_le_mul ha_sub (hpin_split i).1 (norm_nonneg _) (by positivity))
                hsr (norm_nonneg _) (by positivity)
          _ = (2 / c₁) * a * N ^ 3 / P := by field_simp [hP0.ne', hc₁.ne']
          _ ≤ (2 / c₁) * (a + 1) * N ^ 3 / P :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)) hP0.le
      exact (add_le_add (h1.trans h1') h2).trans_eq (by ring)
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVWϖ_norm : ‖V_W_ϖ‖ ≤ 4 * N ^ 3 := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(r_wa * cc i) • (ψ i).smulRight (FaY0 K K' ν β M)‖ ≤ 2 * N ^ 3 := fun i => by
      rw [norm_smul, norm_mul]
      have hsr : ‖(ψ i).smulRight (FaY0 K K' ν β M)‖ ≤ N ^ 2 * P :=
        (opNorm_smulRight_le _ _).trans
          ((mul_le_mul (hψ_bd i) hFa (norm_nonneg _) (by positivity)).trans_eq (by ring))
      calc ‖r_wa‖ * ‖cc i‖ * ‖(ψ i).smulRight (FaY0 K K' ν β M)‖
          ≤ (2 * (N / P)) * (N ^ 2 * P) :=
            mul_le_mul (mul_le_mul hrwa_norm (hpin_split i).1 (norm_nonneg _) (by norm_num))
              hsr (norm_nonneg _) (by positivity)
        _ = 2 * N ^ 3 := by field_simp [hP0_let.ne']
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVka_norm : ‖V_k_a‖ ≤ 4 * N ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(r_wa * cc i) • ψ i‖ ≤ 2 * N ^ 2 / P := fun i => by
      rw [norm_smul, norm_mul]
      calc ‖r_wa‖ * ‖cc i‖ * ‖ψ i‖ ≤ (2 * (N / P)) * N :=
            mul_le_mul (mul_le_mul hrwa_norm (hpin_split i).1 (norm_nonneg _) (by norm_num))
              (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = 2 * N ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVkϖ_norm : ‖V_k_ϖ‖ ≤ 4 * N ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(-(r_wa * cc i)) • ψ i‖ ≤ 2 * N ^ 2 / P := fun i => by
      rw [norm_smul, norm_neg, norm_mul]
      calc ‖r_wa‖ * ‖cc i‖ * ‖ψ i‖ ≤ (2 * (N / P)) * N :=
            mul_le_mul (mul_le_mul hrwa_norm (hpin_split i).1 (norm_nonneg _) (by norm_num))
              (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = 2 * N ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVva_norm : ‖V_v_a‖ ≤ 4 * a * N ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(-((a : ℂ) * r_wa * cc i)) • ψ i‖ ≤ 2 * a * N ^ 2 / P := fun i => by
      rw [norm_smul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      calc a * ‖r_wa‖ * ‖cc i‖ * ‖ψ i‖ ≤ (a * 2 * (N / P)) * N :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrwa_norm ha0.le) (hpin_split i).1
              (norm_nonneg _) (by positivity)) (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = 2 * a * N ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVvϖ_norm : ‖V_v_ϖ‖ ≤ 4 * c₂ * N ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖((ϖ : ℂ) * r_wa * cc i) • ψ i‖ ≤ 2 * c₂ * N ^ 2 := fun i => by
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ0.le]
      calc ϖ * ‖r_wa‖ * ‖cc i‖ * ‖ψ i‖ ≤ (c₂ * P * 2 * (N / P)) * N :=
            mul_le_mul (mul_le_mul (mul_le_mul hϖ2 hrwa_norm (norm_nonneg _) (by positivity))
              (hpin_split i).1 (norm_nonneg _) (by positivity)) (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = 2 * c₂ * N ^ 2 := by field_simp [hP0_let.ne']
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hprod_le : ∀ {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
      (T₁ : X2Space a →L[ℂ] E₁) (T₂ : X2Space a →L[ℂ] E₂) (T₃ : X2Space a →L[ℂ] E₃),
      ‖T₁.prod (T₂.prod T₃)‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ := fun T₁ T₂ T₃ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    simp only [ContinuousLinearMap.prod_apply]
    have h1 := T₁.le_opNorm g; have h2 := T₂.le_opNorm g; have h3 := T₃.le_opNorm g
    rw [Prod.norm_def]
    refine max_le (by nlinarith [norm_nonneg T₂, norm_nonneg T₃, norm_nonneg g]) ?_
    rw [Prod.norm_def]
    exact max_le (by nlinarith [norm_nonneg T₁, norm_nonneg T₃, norm_nonneg g])
      (by nlinarith [norm_nonneg T₁, norm_nonneg T₂, norm_nonneg g])
  have hVorda_norm : ‖V_ord_a‖ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
    have h1 := hprod_le V_W_a V_k_a V_v_a
    have hP_ge : (1 : ℝ) / P ≤ P := by
      calc 1 / P ≤ 1 := div_le_one_of_le₀ hP1 hP0.le
        _ ≤ P := hP1
    have hsub1 : 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 / P + 4 * N ^ 2 / P + 4 * a * N ^ 2 / P ≤
        6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
      have hdivP : ∀ X : ℝ, 0 ≤ X → X / P ≤ X * P := fun X hX => by
        rw [div_eq_mul_inv]
        have : P⁻¹ ≤ P := by simpa [one_div] using hP_ge
        exact mul_le_mul_of_nonneg_left this hX
      have hsum : 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 + 4 * N ^ 2 + 4 * a * N ^ 2 ≤
          6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 := by
        have ht1 : 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 ≤ (2 + 4 / c₁) * (a + 1) * N ^ 6 :=
          (mul_le_mul_of_nonneg_left hN3_le (by positivity)).trans_eq (by ring)
        have ht2 : 4 * N ^ 2 + 4 * a * N ^ 2 ≤ 4 * (a + 1) * N ^ 6 :=
          (show 4 * N ^ 2 + 4 * a * N ^ 2 = 4 * (a + 1) * N ^ 2 by ring) ▸
            mul_le_mul_of_nonneg_left hN2_le (by positivity)
        have hrem : 0 ≤ (6 * c₂ + 2 / c₁) * (a + 1) * N ^ 6 := by positivity
        have heq : 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 =
            ((2 + 4 / c₁) * (a + 1) * N ^ 6 + 4 * (a + 1) * N ^ 6) + (6 * c₂ + 2 / c₁) * (a + 1) * N ^ 6 := by ring
        linarith only [ht1, ht2, hrem, heq]
      calc 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 / P + 4 * N ^ 2 / P + 4 * a * N ^ 2 / P
          = (2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 + 4 * N ^ 2 + 4 * a * N ^ 2) / P := by ring
        _ ≤ (6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6) / P :=
            div_le_div_of_nonneg_right hsum hP0.le
        _ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := hdivP _ (by positivity)
    linarith only [h1, hVWa_norm, hVka_norm, hVva_norm, hsub1]
  have hVordϖ_norm : ‖V_ord_ϖ‖ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
    have h1 := hprod_le V_W_ϖ V_k_ϖ V_v_ϖ
    have h4k : 4 * N ^ 2 / P ≤ 4 * N ^ 6 :=
      (div_le_self (by positivity) hP1).trans (mul_le_mul_of_nonneg_left hN2_le (by norm_num))
    have hsum : 4 * N ^ 3 + 4 * N ^ 2 / P + 4 * c₂ * N ^ 2 ≤
        6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
      have h8 : 4 * N ^ 3 + 4 * N ^ 2 / P + 4 * c₂ * N ^ 2 ≤ 4 * (2 + c₂) * N ^ 6 := by
        have hc2N : 4 * c₂ * N ^ 2 ≤ 4 * c₂ * N ^ 6 :=
          mul_le_mul_of_nonneg_left hN2_le (by positivity)
        have h4N3 : 4 * N ^ 3 ≤ 4 * N ^ 6 := mul_le_mul_of_nonneg_left hN3_le (by norm_num)
        have heq : 4 * (2 + c₂) * N ^ 6 = 4 * N ^ 6 + 4 * N ^ 6 + 4 * c₂ * N ^ 6 := by ring
        linarith only [h4k, h4N3, hc2N, heq]
      have h2a : 4 * (2 + c₂) ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) := by
        have ha2 : (2 : ℝ) ≤ a + 1 := by linarith only [ha1]
        have h1 : 6 * (1 + c₂) * 2 ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) :=
          mul_le_mul (by linarith only [show (0 : ℝ) < 1 / c₁ by positivity]) ha2 (by norm_num) (by positivity)
        linarith only [h1, hc₂]
      calc 4 * N ^ 3 + 4 * N ^ 2 / P + 4 * c₂ * N ^ 2
          ≤ 4 * (2 + c₂) * N ^ 6 := h8
        _ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 :=
            mul_le_mul_of_nonneg_right h2a (by positivity)
        _ = 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * 1 := by ring
        _ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P :=
            mul_le_mul_of_nonneg_left hP1 (by positivity)
    linarith only [h1, hVWϖ_norm, hVkϖ_norm, hVvϖ_norm, hsum]
  -- 4. Assemble all 4 pointwise & moment bounds
  refine ⟨hKord_ifc, hKpin_ifc, hKordFull_ifc, hKpinFull_ifc, ?_, ?_⟩
  · -- Pointwise bounds (`t ≠ 0`)
    intro t ht
    have h2a_le : (2 : ℝ) / a ≤ 2 := div_le_self (by norm_num) ha1
    have hpin_c : |t| * Real.exp (b * a * |t|) * ‖causalExpKernel a V_pin_cen t‖ ≤ 4 * N ^ 6 := by
      calc |t| * Real.exp (b * a * |t|) * ‖causalExpKernel a V_pin_cen t‖
          ≤ (2 / a) * ‖V_pin_cen‖ := causalExpKernel_point_le ha1 (by linarith only [hb]) le_rfl V_pin_cen t
        _ ≤ 2 * (2 * N ^ 2 / P) := mul_le_mul h2a_le hVpin_norm (norm_nonneg _) (by norm_num)
        _ = 4 * N ^ 2 / P := by ring
        _ ≤ 4 * N ^ 2 := div_le_self (by positivity) hP1
        _ ≤ 4 * N ^ 6 := mul_le_mul_of_nonneg_left hN2_le (by norm_num)
    have horda_c : |t| * Real.exp (b * a * |t|) * ‖causalExpKernel a V_ord_a t‖ ≤
        12 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P :=
      (causalExpKernel_point_le ha1 (by linarith only [hb]) le_rfl V_ord_a t).trans
        ((mul_le_mul h2a_le hVorda_norm (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    have hordϖ_c : |t| * Real.exp (b * a * |t|) * ‖causalExpKernel ϖ V_ord_ϖ t‖ ≤
        12 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P :=
      (causalExpKernel_point_le (r := ϖ) ha1_let (by linarith only [hb]) (by linarith only [hϖa_let, ha0]) V_ord_ϖ t).trans
        ((mul_le_mul h2a_le hVordϖ_norm (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    have hCpt_unfold : ordThmPtConst Cdyad c₁ c₂ Cstar =
        3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hKord_pt t ht).trans ?_
      rw [hCpt_unfold]
      have hnn : 0 ≤ 24 * (1 + c₂ + 1 / c₁) * N ^ 6 * P := by positivity
      have heq : (3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 * P =
          3 * Cdyad * Bmax * N ^ 6 * P + 24 * (1 + c₂ + 1 / c₁) * N ^ 6 * P := by ring
      linarith only [hnn, heq]
    · refine (hKpin_pt t ht).trans ?_
      rw [hCpt_unfold]
      have hnn : 0 ≤ (2 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 := by positivity
      have heq : (3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 =
          Cdyad * (Bmax * N ^ 6) + (2 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 := by ring
      linarith only [hnn, heq]
    · rw [hKordFull_eq]
      have htri : ‖Kord K K' ν β M ω ϖ t + (causalExpKernel a V_ord_a t + causalExpKernel ϖ V_ord_ϖ t)‖ ≤
          ‖Kord K K' ν β M ω ϖ t‖ + ‖causalExpKernel a V_ord_a t‖ + ‖causalExpKernel ϖ V_ord_ϖ t‖ :=
        (norm_add_le _ _).trans (by linarith only [norm_add_le (causalExpKernel a V_ord_a t) (causalExpKernel ϖ V_ord_ϖ t)])
      have h1 : |t| * Real.exp (b * a * |t|) *
          ‖Kord K K' ν β M ω ϖ t + (causalExpKernel a V_ord_a t + causalExpKernel ϖ V_ord_ϖ t)‖ ≤
          3 * Cdyad * Bmax * N ^ 6 * P + 24 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
        have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ |t| * Real.exp (b * a * |t|))
        rw [mul_add, mul_add] at hmul
        exact hmul.trans ((add_le_add (add_le_add (hKord_pt t ht) horda_c) hordϖ_c).trans_eq (by ring))
      refine h1.trans ?_
      rw [hCpt_unfold]
      have hred_a : 3 * Cdyad * Bmax * N ^ 6 * P ≤ 3 * Cdyad * Bmax * (a + 1) * N ^ 6 * P := by
        have h1a : (1 : ℝ) ≤ a + 1 := by linarith only [ha0]
        calc 3 * Cdyad * Bmax * N ^ 6 * P = (3 * Cdyad * Bmax * N ^ 6 * P) * 1 := by ring
          _ ≤ (3 * Cdyad * Bmax * N ^ 6 * P) * (a + 1) := mul_le_mul_of_nonneg_left h1a (by positivity)
          _ = 3 * Cdyad * Bmax * (a + 1) * N ^ 6 * P := by ring
      have heq : (3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * (a + 1) * N ^ 6 * P =
          3 * Cdyad * Bmax * (a + 1) * N ^ 6 * P + 24 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by ring
      linarith only [hred_a, heq]
    · change |t| * Real.exp (b * a * |t|) *
          ‖(KordPinFull K K' ν β M ω : ℝ → X2Space a →L[ℂ] ℂ) t‖ ≤ _
      rw [hKpinFull_eq]
      have hmul := mul_le_mul_of_nonneg_left
        (norm_add_le (KordPin K K' ν β M ω t) (causalExpKernel a V_pin_cen t))
        (by positivity : 0 ≤ |t| * Real.exp (b * a * |t|))
      rw [mul_add] at hmul
      have hKpin_pt' : |t| * Real.exp (b * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ Cdyad * (Bmax * N ^ 6) :=
        hKpin_pt t ht
      have h1 : |t| * Real.exp (b * a * |t|) *
          ‖KordPin K K' ν β M ω t + causalExpKernel a V_pin_cen t‖ ≤
          Cdyad * (Bmax * N ^ 6) + 4 * N ^ 6 := hmul.trans (add_le_add hKpin_pt' hpin_c)
      refine h1.trans ?_
      rw [hCpt_unfold]
      have hdiff : (3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 -
          (Cdyad * (Bmax * N ^ 6) + 4 * N ^ 6) =
          (2 * Cdyad * Bmax + 20 + 24 * c₂ + 24 / c₁) * N ^ 6 := by ring
      have hnn : 0 ≤ (2 * Cdyad * Bmax + 20 + 24 * c₂ + 24 / c₁) * N ^ 6 := by positivity
      linarith only [hdiff, hnn]
  · -- Weighted moments (`q : ℕ`)
    intro q
    have hpin_c := causalExpKernel_moment_le ha1_let hc.le (by linarith only [hcb, hb]) le_rfl V_pin_cen q
    have horda_c := causalExpKernel_moment_le ha1_let hc.le (by linarith only [hcb, hb]) le_rfl V_ord_a q
    have hordϖ_c := causalExpKernel_moment_le (r := ϖ) ha1_let hc.le (by linarith only [hcb, hb]) (by linarith only [hϖa_let, ha0]) V_ord_ϖ q
    have hpin_c_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel a V_pin_cen t‖ ≤
        4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6 / a ^ q := by
      refine hpin_c.2.trans ?_
      have h1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖V_pin_cen‖ ≤
          (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (2 * N ^ 2 / P) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right ha1_let (by positivity))) hVpin_norm (norm_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [one_mul]
      have h2 : 2 * N ^ 2 / P ≤ 4 * N ^ 6 :=
        (div_le_self (by positivity) hP1).trans
          ((mul_le_mul_of_nonneg_left hN2_le (by norm_num)).trans (by linarith only [show (0 : ℝ) ≤ N ^ 6 by positivity]))
      calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / a ^ q * (2 * N ^ 2 / P)
          ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / a ^ q * (4 * N ^ 6) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6 / a ^ q := by ring
    have horda_c_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel a V_ord_a t‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q := by
      refine horda_c.2.trans ?_
      have h1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖V_ord_a‖ ≤
          (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) *
            (6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right ha1_let (by positivity))) hVorda_norm (norm_nonneg _) (by positivity)
      refine h1.trans_eq ?_; rw [one_mul]; ring
    have hordϖ_c_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel ϖ V_ord_ϖ t‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q := by
      refine hordϖ_c.2.trans ?_
      have h1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖V_ord_ϖ‖ ≤
          (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) *
            (6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [hϖa_let, ha1_let]) (by positivity))) hVordϖ_norm (norm_nonneg _) (by positivity)
      refine h1.trans_eq ?_; rw [one_mul]; ring
    have hcen_sum := moment_add_le horda_c.1 hordϖ_c.1 horda_c_bd hordϖ_c_bd
      ((isInvFourierCont_causalExpKernel ha0 V_ord_a).1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel hϖ0 V_ord_ϖ).1.aestronglyMeasurable)
    have hfull_ord := moment_add_le (hKord_mom q).1 hcen_sum.1 (hKord_mom q).2 hcen_sum.2
      (hKord_ifc.1.aestronglyMeasurable.add
        ((isInvFourierCont_causalExpKernel ha0 V_ord_a).1.aestronglyMeasurable.add
          (isInvFourierCont_causalExpKernel hϖ0 V_ord_ϖ).1.aestronglyMeasurable))
    have hfull_pin := moment_add_le (hKpin_mom q).1 hpin_c.1 (hKpin_mom q).2 hpin_c_bd
      (hKpin_ifc.1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel ha0 V_pin_cen).1.aestronglyMeasurable)
    have hCmom_unfold : ordThmMomConst Cdyad b c c₁ c₂ Cstar q =
        (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
          (q.factorial : ℝ) := rfl
    refine ⟨(hKord_mom q).1, (hKpin_mom q).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hKordFull_eq]; exact hfull_ord.1
    · change Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        ‖(KordPinFull K K' ν β M ω : ℝ → X2Space a →L[ℂ] ℂ) t‖) volume
      rw [hKpinFull_eq]; exact hfull_pin.1
    · refine (hKord_mom q).2.trans ?_
      rw [hCmom_unfold]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnn : 0 ≤ 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * N ^ 6 * P := by positivity
      have heq : (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
            (q.factorial : ℝ) * N ^ 6 * P =
          (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P +
            16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * N ^ 6 * P := by ring
      linarith only [hnn, heq]
    · refine (hKpin_mom q).2.trans ?_
      rw [hCmom_unfold, mul_pow]
      have h1 : Cdyad * (q.factorial : ℝ) / ((b - c) ^ q * a ^ q) * (Bmax * N ^ 6) =
          (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 / a ^ q := by
        field_simp [hbc.ne', ha0.ne']
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnn : 0 ≤ (2 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
          (q.factorial : ℝ) * N ^ 6 := by positivity
      have heq : (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
            (q.factorial : ℝ) * N ^ 6 =
          (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 +
            (2 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
              (q.factorial : ℝ) * N ^ 6 := by ring
      linarith only [hnn, heq]
    · rw [hKordFull_eq]
      refine hfull_ord.2.trans ?_
      rw [hCmom_unfold]
      have hred_a : (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P / a ^ q ≤
          (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha0]
        calc (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P
            = ((3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P) * 1 := by ring
          _ ≤ ((3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P) * (a + 1) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P := by ring
      have h416 : 0 ≤ 4 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) *
          (a + 1) * N ^ 6 * P / a ^ q := by positivity
      have heq : (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
            (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q =
          (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q +
          (6 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q +
           6 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q) +
          4 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q := by ring
      linarith only [hred_a, h416, heq]
    · change ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
          ‖(KordPinFull K K' ν β M ω : ℝ → X2Space a →L[ℂ] ℂ) t‖ ≤ _
      rw [hKpinFull_eq]
      refine hfull_pin.2.trans ?_
      rw [hCmom_unfold, mul_pow]
      have h1 : Cdyad * (q.factorial : ℝ) / ((b - c) ^ q * a ^ q) * (Bmax * N ^ 6) =
          (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 / a ^ q := by
        field_simp [hbc.ne', ha0.ne']
      rw [h1]
      have hsub : (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 +
          4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6 ≤
          (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
            (q.factorial : ℝ) * N ^ 6 := by
        have hpos : 0 ≤ (2 * Cdyad * Bmax / (b - c) ^ q +
            (2 : ℝ) ^ (q + 1) * (12 + 16 * c₂ + 16 / c₁)) * (q.factorial : ℝ) * N ^ 6 := by positivity
        have heq : (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
              (q.factorial : ℝ) * N ^ 6 =
            ((Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 +
              4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6) +
            (2 * Cdyad * Bmax / (b - c) ^ q +
              (2 : ℝ) ^ (q + 1) * (12 + 16 * c₂ + 16 / c₁)) * (q.factorial : ℝ) * N ^ 6 := by ring
        linarith only [hpos, heq]
      calc (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 / a ^ q +
              4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6 / a ^ q
          = ((Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 +
              4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6) / a ^ q := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hsub (by positivity)



/-- **Uniform-window `ordinarykernelv4:theorem`** at `unifEpsStar hF` (SEAMS S9). -/
theorem ordinarykernelv4_theorem_actual_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF)
    {M c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧
      ∀ {c : ℝ}, 0 < c → c < b →
        ∃ (KN : ℝ) (DN : ℕ) (C_pt : ℝ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
          1 ≤ KN ∧ 0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧
          ∀ β ≥ β₀,
            ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
              let a := Actual.famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I)) (Kord K K' ν β M ω ϖ) ∧
                IsInvFourierCont (fun η => pinM K K' ν β M ω ((η : ℂ) * I)) (KordPin K K' ν β M ω) ∧
                IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I)) (KordFull K K' ν β M ω ϖ) ∧
                IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I)) (KordPinFull K K' ν β M ω) ∧
                (∀ t : ℝ, t ≠ 0 →
                  |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_pt * N * P ∧
                  |t| * Real.exp (b * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_pt * N ∧
                  |t| * Real.exp (b * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤ C_pt * N * P ∧
                  |t| * Real.exp (b * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤ C_pt * N) ∧
                (∀ q : ℕ,
                  Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume ∧
                  Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖) volume ∧
                  Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖) volume ∧
                  Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖) volume ∧
                  ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_mom q * N * P / a ^ q ∧
                  ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_mom q * N / a ^ q ∧
                  ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤ C_mom q * N * P / a ^ q ∧
                  ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤ C_mom q * N / a ^ q) := by
  obtain ⟨Cdyad, hCd0, hdyad⟩ := dyadic_three_quarter_canon
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨hν1, hν2, KN_o, DN_o, β_o, hKNo1, hobs_fam⟩ :=
    family_ordinary_obs_package_at_unifEpsStar hF hL1 hL2 hM0 hω hωs hd₀
  obtain ⟨KN_c, DN_c, β_c, hKNc1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  let KN0 : ℝ := max KN_o KN_c
  let DN0 : ℕ := max DN_o DN_c
  have hKN01 : 1 ≤ KN0 := hKNo1.trans (le_max_left _ _)
  let KN : ℝ := KN0 ^ 6
  let DN : ℕ := 6 * DN0 + 1
  have hKN1 : 1 ≤ KN := one_le_pow₀ hKN01
  refine ⟨1 / 1024, by norm_num, by norm_num, fun {c} hc hcb => ?_⟩
  refine ⟨KN, DN, ordThmPtConst Cdyad c₁ c₂ 7200, ordThmMomConst Cdyad (1 / 1024) c c₁ c₂ 7200,
    max β_o β_c, hKN1, ordThmPtConst_pos hCd0 hc₁ hc₂ (by norm_num),
    fun q => ordThmMomConst_pos hCd0 hcb hc₁ hc₂ (by norm_num) q, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hU_open, hU_sub, hRQ_d, hU_d, _, _,
    hpin_bd, _, hFaY_bd, _, hRQ_lo, hRQ_hi, _, _, hobs_lo, hobs_hi⟩ :=
    hobs_fam β ((le_max_left _ _).trans hβ)
  obtain ⟨_, _, _, _, _, _, _, _, hφ_dom, hPi_sum, _, _, _, _, _, hψ_bd, _, _, hpin_split⟩ :=
    hcm_fam β ((le_max_right _ _).trans hβ)
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let N0 := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ DN
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN01 : 1 ≤ N0 := one_le_mul_of_one_le_of_one_le hKN01 (one_le_pow₀ ha1_pos)
  have hNo_le : KN_o * (a + 1) ^ DN_o ≤ N0 :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ ha1_pos (le_max_left _ _)) (by positivity) (by positivity)
  have hNc_le : KN_c * (a + 1) ^ DN_c ≤ N0 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha1_pos (le_max_right _ _)) (by positivity) (by positivity)
  have hN06_eq : (a + 1) * N0 ^ 6 = N := by
    unfold N N0 KN DN
    rw [mul_pow, ← pow_mul, pow_succ]; ring
  have hN06_le : N0 ^ 6 ≤ N := by
    rw [← hN06_eq]; exact le_mul_of_one_le_left (by positivity) ha1_pos
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  have hstep := ordinarykernelv4_pointwise_step (Cstar := 7200) (N := N0)
    ha hP0 ha1 hP1 hc hcb (by norm_num) hc₁ hϖa hϖ1 hϖ2 (by norm_num) hN01 hCd0 @hdyad
    hU_open hU_sub hRQ_d hU_d
    (hpin_bd.trans (div_le_div_of_nonneg_right hNo_le hP0.le))
    (hFaY_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le))
    (fun z hz hR => (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
    (fun z hz hR => (hRQ_hi z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
    (fun z hz hR => (hobs_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
    (fun z hz hR => (hobs_hi z hz hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNo_le (Real.sqrt_nonneg P)) (by positivity)))
    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
    ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
    hφ_dom hPi_sum
    (fun i => (hψ_bd i).trans hNc_le)
    (fun i => ⟨(hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le),
      (hpin_split i (hφ_dom i)).2.trans (div_le_div_of_nonneg_right hNc_le hP0.le)⟩)
  obtain ⟨h1, h2, h3, h4, hpt, hmom⟩ := hstep
  have hCpt0 := (ordThmPtConst_pos hCd0 hc₁ hc₂ (by norm_num : (0 : ℝ) < 7200)).le
  refine ⟨h1, h2, h3, h4, fun t ht => ?_, fun q => ?_⟩
  · obtain ⟨p1, p2, p3, p4⟩ := hpt t ht
    refine ⟨p1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN06_le hCpt0) hP0.le),
      p2.trans (mul_le_mul_of_nonneg_left hN06_le hCpt0),
      p3.trans_eq (by change _ = ordThmPtConst Cdyad c₁ c₂ 7200 * N * P; rw [← hN06_eq]; ring),
      p4.trans (mul_le_mul_of_nonneg_left hN06_le hCpt0)⟩
  · obtain ⟨i1, i2, i3, i4, m1, m2, m3, m4⟩ := hmom q
    have hCm0 := (ordThmMomConst_pos hCd0 hcb hc₁ hc₂ (by norm_num : (0 : ℝ) < 7200) q).le
    refine ⟨i1, i2, i3, i4,
      m1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN06_le hCm0) hP0.le) (by positivity)),
      m2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN06_le hCm0) (by positivity)),
      m3.trans_eq (by change _ = ordThmMomConst Cdyad (1 / 1024) c c₁ c₂ 7200 q * N * P / a ^ q; rw [← hN06_eq]; ring),
      m4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN06_le hCm0) (by positivity))⟩



/-- **Headline uniform-window `ordinarykernelv4_theorem_actual_unif` (SEAMS S9)**. -/
theorem ordinarykernelv4_theorem_actual_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∀ {M c₁ c₂ : ℝ} {ω : ℝ → ℝ},
          0 < M → 0 < c₁ → c₁ ≤ c₂ →
          Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
          (∫ η, ω η * deriv innerTheta η ≠ 0) →
          ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧
            ∀ {c : ℝ}, 0 < c → c < b →
              ∃ (KN : ℝ) (DN : ℕ) (C_pt : ℝ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
                1 ≤ KN ∧ 0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧
                ∀ β ≥ β₀,
                  ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
                    let a := Actual.famA K K' ν β
                    let P := famP K K' ν β
                    let N := KN * (a + 1) ^ DN
                    1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
                    ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                      IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I)) (Kord K K' ν β M ω ϖ) ∧
                      IsInvFourierCont (fun η => pinM K K' ν β M ω ((η : ℂ) * I)) (KordPin K K' ν β M ω) ∧
                      IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I)) (KordFull K K' ν β M ω ϖ) ∧
                      IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I)) (KordPinFull K K' ν β M ω) ∧
                      (∀ t : ℝ, t ≠ 0 →
                        |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_pt * N * P ∧
                        |t| * Real.exp (b * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_pt * N ∧
                        |t| * Real.exp (b * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤ C_pt * N * P ∧
                        |t| * Real.exp (b * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤ C_pt * N) ∧
                      (∀ q : ℕ,
                        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume ∧
                        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖) volume ∧
                        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖) volume ∧
                        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖) volume ∧
                        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_mom q * N * P / a ^ q ∧
                        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_mom q * N / a ^ q ∧
                        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤ C_mom q * N * P / a ^ q ∧
                        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤ C_mom q * N / a ^ q) :=
  ⟨unifEpsStar hF, unifEpsStar_pos hF, fun {_ν} h1 h2 {_M _c₁ _c₂} {_ω} hM hc₁ hc₁₂ hω hωs hd =>
    ordinarykernelv4_theorem_actual_at_unifEpsStar hF h1 h2 hM hc₁ hc₁₂ hω hωs hd⟩

end ThermoBlowup.Dyn.Final.K
