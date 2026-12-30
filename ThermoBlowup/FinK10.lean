/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 10): Repaired `#22 trajsourcev6:difference` (`SEAMS S4`)

Re-proves `trajsourcev6_difference_final_statement PF ρ C` from the repaired
`allpairv4_kernel_final PF C` (reusing the helpers from `FinK9`), and specializes to `Φ.PF` from any
uniform `KernelWindow wPin ε`:
- `trajsourcev6_difference_final_of`
- `trajsourcev6_difference_final`
-/
import ThermoBlowup.FinK9

open Real Set Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction Pointwise
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VI ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.K

set_option maxHeartbeats 1200000 in
/-- **Proof of general `k ≥ 0` `#22 trajsourcev6:difference`** from `allpairv4_kernel_final PF C`
(internally discharging `#6 reactbridgev5:near` via `Dyn.V.reactbridgev5_near_of` and `#17` via
`filteredprepv6_nearby_proved`). -/
theorem trajsourcev6_difference_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : allpairv4_kernel_final PF C) :
    trajsourcev6_difference_final_statement PF ρ C := by
  intro hρ k Cv M₀ N hk hCv
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hpm1 : 0 < pExp ρ - 1 := by linarith only [hp1]
  -- Unpack frozen-kernel interface, `#6 reactbridgev5:near` at `H = 1`, and `#17 filteredprepv6:nearby`
  obtain ⟨cKer, βKer, Nprep, Nburn, Nord, hcKer, hβKer_min, hKer_spec⟩ := hKer
  obtain ⟨K₁, N₁, βNear, hK₁_pos, _, hNear6⟩ := Dyn.V.reactbridgev5_near_of ν hν1 hν2 1 one_pos
  obtain ⟨Nout17, β17, _, hNear17_q, _⟩ := filteredprepv6_nearby_proved ν C hν1 hν2 2 N (by norm_num)
  obtain ⟨_, hNear17⟩ := hNear17_q 0
  -- Snapshot profile bounds & envelope constants
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βA, hβA, hLip⟩ := Dyn.V.refA_log_lip
  obtain ⟨βMu, hβMu, hMuDiff⟩ := refMu_near_diff
  obtain ⟨βEg, hβEg, hEglob⟩ := profEvalE_global_le
  obtain ⟨βF, hβF, hFu⟩ := Dyn.V.profF_global_upper
  obtain ⟨βAs, hProf_m⟩ := profF_and_E_joint_ind_meas hν
  obtain ⟨βsm, hβsm, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨Cm2, hCm2_pos, hEnv2⟩ := x2Norm_le_of_poly_env (m := 2)
  obtain ⟨Cm4, hCm4_pos, hEnv4⟩ := x2Norm_le_of_poly_env (m := 4)
  obtain ⟨Cpr2, hCpr2_nn, hPhys2⟩ := physical_reserve_norm (m := (2 : ℝ)) (by norm_num)
  obtain ⟨CN, hCN_pos, hN_le⟩ := posPoly_le_const_oneAddPow N
  obtain ⟨CM₀, hCM₀_pos, hM₀_le⟩ := posPoly_le_const_oneAddPow M₀
  set cM₀ : ℝ := M₀.coeff 0
  have hcM₀_pos : 0 < cM₀ := M₀.pos_zero
  -- Exponential absorption in `#6 reactbridgev5:near`: `N₁(as) * Ps * δ ≤ (cKer / 4) * as * |s - t|`
  set kN : ℕ := ⌈k⌉₊
  set Cvel : ℝ := Cv * (2 : ℝ) ^ (pExp ρ + k)
  have hCvel_pos : 0 < Cvel := by positivity
  set Cδ : ℝ := (10 / 19 : ℝ) * Cvel
  have hCδ_pos : 0 < Cδ := by positivity
  obtain ⟨Qexp, hQexp_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = N₁.eval a * (Cδ * (1 + a) ^ kN) :=
    ⟨N₁.mul (PosPoly.oneAddPow Cδ hCδ_pos kN), fun a => by rw [PosPoly.eval_mul, PosPoly.eval_oneAddPow]⟩
  obtain ⟨βexp, hβexp, hexp_small⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Qexp hpm1 (show 0 < cKer / 4 by positivity)
  -- Strip inclusion `stripSet Pt K₁ ⊆ Icc 0 2` (for `BddAbove` of `|Wv|` on `stripSet Pt K₁`)
  obtain ⟨Qst, hQst_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = |innerC0| + 1 + 3 * K₁ * a :=
    ⟨PosPoly.linear (|innerC0| + 1) (3 * K₁) (by positivity) (by positivity),
      fun a => by simp only [PosPoly.eval_linear]⟩
  obtain ⟨βst, hβst, hst_small⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Qst one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  set σ : ℝ := cKer / 4
  have hσ_pos : 0 < σ := by positivity
  set β_lo1 := max (max (max βKer βNear) (max β17 βS)) (max (max βA βMu) (max βEg βF))
  set β_lo2 := max (max βAs βsm) (max βexp (max βst (10 ^ 8)))
  set βstar : ℝ := max β_lo1 β_lo2
  have hβstar_min : βmin ≤ βstar :=
    hβKer_min.trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨K₁, σ, βstar, hK₁_pos, hσ_pos, hβstar_min, ?_⟩
  intro q
  -- Constants for the 3 nearby terms and the separated tail (`J_far = pExp ρ + 2`)
  set J_far : ℝ := pExp ρ + 2
  set d_sep : ℝ := (N.deg : ℝ) + (M₀.deg : ℝ) + 4
  set D_sep : ℝ := pExp ρ + 4
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ) (k := k) (Cv := Cv)
    (η := cKer / 2) (D := D_sep) (d := d_sep) (J' := J_far)
    hp0 hk hCv (by positivity) (by positivity) (by positivity) (by positivity)
  set CΔ_near : ℝ := (CM₀ * (2 : ℝ) ^ M₀.deg / cM₀) * Real.exp (pExp ρ - 1)
  have hCΔn_pos : 0 < CΔ_near := by positivity
  set C1 : ℝ := 2 * Cvel * CΔ_near
  set C2 : ℝ := 18 * Real.exp 5 * Cvel * Cm2 * CN * (2 : ℝ) ^ N.deg * CΔ_near
  set C3 : ℝ := Cδ * (1 + Cpr2) * CN * (2 : ℝ) ^ N.deg * CΔ_near
  set Csep : ℝ := 200 * (Cm4 + 1) * CN * (CM₀ / cM₀)
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := by positivity
  have hC3_pos : 0 < C3 := by positivity
  have hCsep_pos : 0 < Csep := by positivity
  -- Build `Nq : PosPoly` dominating all 4 contributions
  set P_t1 : PosPoly := ((PosPoly.oneAddPow C1 hC1_pos (kN + M₀.deg)).mul Nout17).mul (Nprep (q + 1))
  set P_t2 : PosPoly := (PosPoly.oneAddPow C2 hC2_pos (kN + N.deg + M₀.deg)).mul (Nord (q + 1))
  set P_t3 : PosPoly := ((PosPoly.oneAddPow C3 hC3_pos (kN + N.deg + M₀.deg)).mul N₁).mul (Nburn (q + 1))
  set P_far : PosPoly := (Nord q).smulPos (Csep * C_J) (by positivity)
  set Nq : PosPoly := ((P_t1.add P_t2).add P_t3).add P_far
  refine ⟨Nq, ?_⟩
  intro s₀ s₁ β Wu Wv hs₀₁ hβ_cont hβ_ge hderiv hWu_m hWv_m hDWu_m hDWv_m hBds s hs hβs
  -- Unpack threshold inequalities
  have hβ_all : ∀ t ∈ Icc s₀ s₁,
      βKer ≤ β t ∧ βNear ≤ β t ∧ β17 ≤ β t ∧ βS ≤ β t ∧ βA ≤ β t ∧ βMu ≤ β t ∧
      βEg ≤ β t ∧ βF ≤ β t ∧ βAs ≤ β t ∧ βsm ≤ β t ∧ βexp ≤ β t ∧ βst ≤ β t ∧ (10 ^ 8 : ℝ) ≤ β t := by
    intro t ht
    have hb := hβ_ge t ht
    have h1 : β_lo1 ≤ β t := (le_max_left _ _).trans hb
    have h2 : β_lo2 ≤ β t := (le_max_right _ _).trans hb
    have h11 := (le_max_left _ _).trans h1
    have h12 := (le_max_right _ _).trans h1
    have h21 := (le_max_left _ _).trans h2
    have h22 := (le_max_right _ _).trans h2
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h11),
      (le_max_right _ _).trans ((le_max_left _ _).trans h11),
      (le_max_left _ _).trans ((le_max_right _ _).trans h11),
      (le_max_right _ _).trans ((le_max_right _ _).trans h11),
      (le_max_left _ _).trans ((le_max_left _ _).trans h12),
      (le_max_right _ _).trans ((le_max_left _ _).trans h12),
      (le_max_left _ _).trans ((le_max_right _ _).trans h12),
      (le_max_right _ _).trans ((le_max_right _ _).trans h12),
      (le_max_left _ _).trans h21,
      (le_max_right _ _).trans h21,
      (le_max_left _ _).trans h22,
      (le_max_left _ _).trans ((le_max_right _ _).trans h22),
      (le_max_right _ _).trans ((le_max_right _ _).trans h22)⟩
  -- Build `IsSlowPathOnPow ν ρ k Cv 0 β (fun _ => 1) s₀ s₁`
  have hpath1 : Dyn.V.IsSlowPathOnPow ν ρ k Cv 0 β (fun _ => 1) s₀ s₁ := by
    refine ⟨hs₀₁, hβ_cont, fun t ht => ?_, hderiv, contDiffOn_const, ?_⟩
    · have ha50 : 50000 ≤ refA ν (β t) := (hS ν hν (β t) (hβ_all t ht).2.2.2.1).1
      exact ⟨by linarith only [(hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.2], by linarith only [ha50], one_pos⟩
    · intro a ha
      have hd0 : derivWithin (fun _ : ℝ => (1 : ℝ)) (Ici 1) a = 0 :=
        (hasDerivAt_const a (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 a ha)
      exact ⟨one_pos, by rw [hd0, zero_div, abs_zero]⟩
  set as := refA ν (β s)
  set Ps := refP ν (β s)
  set μs := refMu ν (β s)
  set Es := profEvalE ν (β s)
  set fs := profF ν (β s)
  set Δs := deltaScale M₀ ρ as (β s)
  let Ds := PF.coupled (β s) hβs
  let Ss := PF.five (β s) hβs
  have hsc_s := hS ν hν (β s) (hβ_all s hs).2.2.2.1
  have has50 : 50000 ≤ as := hsc_s.1
  have has_pos : 0 < as := by linarith only [has50]
  have hβs8 : (10 ^ 8 : ℝ) ≤ β s := (hβ_all s hs).2.2.2.2.2.2.2.2.2.2.2.2
  have hβs_pos : 0 < β s := by linarith only [hβs8]
  have hPs8 : 10 ^ 8 ≤ Ps := hβs8.trans hsc_s.2.2.2.2.2.1
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hμs_pos : 0 < μs := (hFu ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.1).2.2.1
  have hM₀s_ge : cM₀ ≤ M₀.eval as := by
    have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have := Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has_pos.le j)) h0
    unfold PosPoly.eval cM₀
    simpa only [pow_zero, mul_one] using this
  have hΔs_pos : 0 < Δs := mul_pos (lt_of_lt_of_le hcM₀_pos hM₀s_ge) (Real.rpow_pos_of_pos hβs_pos _)
  obtain ⟨KprepY, KprepX, Kburn, Kord, hK_nn, hK_prep, hK_burn, hK_ord, hK_dom,
    hM_prepY, hM_prepX, hM_burn, hM_ord, hK_meas⟩ := hKer_spec (β s) hβs (hβ_all s hs).1
  -- Define the 3 component fields and total `(dU, dV)`
  set rFn : ℝ → ℝ → ℝ := fun t x =>
    (profEvalE ν (β t) x - Es x) * Wu t x + (profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x) * Wv t x
  set d1U : ℝ → ℝ → ℝ := fun t x => (refA ν (β t) - as) * dilOp (Wu t) x
  set d1V : ℝ → ℝ → ℝ := fun t x => (refA ν (β t) - as) * dilOp (Wv t) x
  set d2U : ℝ → ℝ → ℝ := fun t x => (refMu ν (β t) - μs) * Wu t x
  set d2V : ℝ → ℝ → ℝ := fun _ _ => 0
  set d3U : ℝ → ℝ → ℝ := fun t x => -(rFn t x)
  set d3V : ℝ → ℝ → ℝ := fun t x => ν⁻¹ * rFn t x
  set dU : ℝ → ℝ → ℝ := fun t x => (refA ν (β t) - as) * dilOp (Wu t) x + (refMu ν (β t) - μs) * Wu t x - rFn t x
  set dV : ℝ → ℝ → ℝ := fun t x => (refA ν (β t) - as) * dilOp (Wv t) x + ν⁻¹ * rFn t x
  set outOf := fun t =>
    let src : H2Space as :=
      (R10.toLpOU as (fun x => (dU t x : ℂ)), R10.toLpOU as (fun x => (dV t x : ℂ)))
    Ss.splitKernel (s - t) (src, 0)
  set intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
  set intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
  -- Helper: `Δt / Δs` bounds for nearby (`|at' - as| ≤ 1`) and global (`A = max as at'`)
  have hΔ_near : ∀ t ∈ Icc s₀ s₁, |refA ν (β t) - as| ≤ 1 →
      deltaScale M₀ ρ (refA ν (β t)) (β t) ≤ CΔ_near * (1 + as) ^ M₀.deg * Δs := by
    intro t ht hnear
    set at' := refA ν (β t)
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.2.2.1
    have hβt_pos : 0 < β t := by linarith only [(hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.2]
    have hM₀_rat : M₀.eval at' ≤ (CM₀ * (2 : ℝ) ^ M₀.deg / cM₀) * (1 + as) ^ M₀.deg * M₀.eval as := by
      have h1 : M₀.eval at' ≤ CM₀ * (2 : ℝ) ^ M₀.deg * (1 + as) ^ M₀.deg := by
        have h2 := hM₀_le at' (by linarith only [hsc_t.1])
        have h3 : 1 + at' ≤ 2 * (1 + as) := by linarith only [(abs_le.mp hnear).2, has50]
        calc M₀.eval at' ≤ CM₀ * (1 + at') ^ M₀.deg := h2
          _ ≤ CM₀ * (2 * (1 + as)) ^ M₀.deg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hsc_t.1]) h3 _) hCM₀_pos.le
          _ = CM₀ * (2 : ℝ) ^ M₀.deg * (1 + as) ^ M₀.deg := by rw [mul_pow]; ring
      have hdiv : 1 ≤ M₀.eval as / cM₀ := (one_le_div hcM₀_pos).mpr hM₀s_ge
      calc M₀.eval at' ≤ CM₀ * (2 : ℝ) ^ M₀.deg * (1 + as) ^ M₀.deg * (M₀.eval as / cM₀) :=
            le_mul_of_one_le_right (by positivity) hdiv |> le_trans h1
        _ = (CM₀ * (2 : ℝ) ^ M₀.deg / cM₀) * (1 + as) ^ M₀.deg * M₀.eval as := by ring
    have hβ_rat : (β t) ^ (1 - pExp ρ) ≤ Real.exp (pExp ρ - 1) * (β s) ^ (1 - pExp ρ) := by
      have hlog := ((hLip ν hν).2 (β s) (β t) (hβ_all s hs).2.2.2.2.1 (hβ_all t ht).2.2.2.2.1).1
      have hlog1 : Real.log (β s) - Real.log (β t) ≤ 1 := by
        have h1 : |Real.log (β t) - Real.log (β s)| ≤ 1 := by linarith only [hlog, hnear]
        linarith only [(abs_le.mp h1).1]
      have hdiv_le : β s / β t ≤ Real.exp 1 := by
        rw [← Real.exp_log (div_pos hβs_pos hβt_pos), Real.log_div hβs_pos.ne' hβt_pos.ne']
        exact Real.exp_le_exp.mpr hlog1
      have hpow : (β s / β t) ^ (pExp ρ - 1) ≤ Real.exp (pExp ρ - 1) := by
        calc (β s / β t) ^ (pExp ρ - 1) ≤ Real.exp 1 ^ (pExp ρ - 1) := Real.rpow_le_rpow (by positivity) hdiv_le hpm1.le
          _ = Real.exp (pExp ρ - 1) := by rw [← Real.exp_mul, one_mul]
      have heq : (β t) ^ (1 - pExp ρ) = (β s / β t) ^ (pExp ρ - 1) * (β s) ^ (1 - pExp ρ) := by
        rw [Real.div_rpow hβs_pos.le hβt_pos.le, show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring,
          Real.rpow_neg hβt_pos.le, Real.rpow_neg hβs_pos.le]
        have h1 : (β s) ^ (pExp ρ - 1) ≠ 0 := (Real.rpow_pos_of_pos hβs_pos _).ne'
        rw [div_mul_eq_mul_div, mul_inv_cancel₀ h1, one_div]
      rw [heq]; exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hβs_pos.le _)
    unfold deltaScale
    calc M₀.eval at' * (β t) ^ (1 - pExp ρ)
        ≤ ((CM₀ * (2 : ℝ) ^ M₀.deg / cM₀) * (1 + as) ^ M₀.deg * M₀.eval as) *
            (Real.exp (pExp ρ - 1) * (β s) ^ (1 - pExp ρ)) :=
          mul_le_mul hM₀_rat hβ_rat (Real.rpow_nonneg hβt_pos.le _) (by have := M₀.eval_nonneg has_pos.le; positivity)
      _ = CΔ_near * (1 + as) ^ M₀.deg * Δs := by dsimp only [CΔ_near, Δs, deltaScale]; ring
  -- Global `X_s²` integrability and bound for `d1, d2, d3, (dU, dV)`
  have hglob : ∀ t ∈ Icc s₀ s₁,
      IntegrableOn (fun x => (d1U t x ^ 2 + d1V t x ^ 2) * gw as x) (Ioi 0) ∧
      IntegrableOn (fun x => (d2U t x ^ 2 + d2V t x ^ 2) * gw as x) (Ioi 0) ∧
      IntegrableOn (fun x => (d3U t x ^ 2 + d3V t x ^ 2) * gw as x) (Ioi 0) ∧
      IntegrableOn (fun x => (dU t x ^ 2 + dV t x ^ 2) * gw as x) (Ioi 0) ∧
      x2Norm as (dU t) (dV t) ≤
        Csep * (1 + max as (refA ν (β t))) ^ d_sep * Real.exp (D_sep * max as (refA ν (β t))) * Δs := by
    intro t ht
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    set μt := refMu ν (β t)
    set Δt := deltaScale M₀ ρ at' (β t)
    set A := max as at'
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.2.2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hβt8 : (10 ^ 8 : ℝ) ≤ β t := (hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.2
    have hβt_pos : 0 < β t := by linarith only [hβt8]
    have hPt_pos : 0 < Pt := by linarith only [hβt8, hsc_t.2.2.2.2.2.1]
    have hΔt_nn : 0 ≤ Δt := mul_nonneg (M₀.eval_nonneg (by linarith only [hat50])) (Real.rpow_nonneg hβt_pos.le _)
    have hA50 : 50000 ≤ A := has50.trans (le_max_left as at')
    have hWu_t : Measurable (Wu t) := hWu_m.comp (measurable_const.prodMk measurable_id)
    have hWv_t : Measurable (Wv t) := hWv_m.comp (measurable_const.prodMk measurable_id)
    have hDWu_t : Measurable (dilOp (Wu t)) := hDWu_m.comp (measurable_const.prodMk measurable_id)
    have hDWv_t : Measurable (dilOp (Wv t)) := hDWv_m.comp (measurable_const.prodMk measurable_id)
    have hEt_c : Continuous (profEvalE ν (β t)) := Real.continuous_exp.comp (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hEs_c : Continuous Es := Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hft_c : Continuous (profF ν (β t)) := (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hfs_c : Continuous fs := (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hr_t : Measurable (rFn t) :=
      ((hEt_c.sub hEs_c).measurable.mul hWu_t).add (((hEt_c.mul hft_c).sub (hEs_c.mul hfs_c)).measurable.mul hWv_t)
    -- Pointwise polynomial envelopes on `x ≥ 0`
    have h1_env : ∀ x ≥ (0 : ℝ), |d1U t x| + |d1V t x| ≤ (|at' - as| * N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
      intro x hx; dsimp only [d1U, d1V]; rw [abs_mul, abs_mul, ← mul_add]
      have h := mul_le_mul_of_nonneg_left ((hBds t ht).2.2.2.2 x hx) (abs_nonneg (at' - as))
      linarith only [h, show |at' - as| * (N.eval at' * Pt * Δt * (1 + x) ^ 4) =
        (|at' - as| * N.eval at' * Pt * Δt) * (1 + x) ^ 4 by ring]
    have h2_env : ∀ x ≥ (0 : ℝ), |d2U t x| + |d2V t x| ≤ (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 2 := by
      intro x hx; dsimp only [d2U, d2V]; rw [abs_zero, add_zero, abs_mul]
      have h1 : |Wu t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2 :=
        (le_add_of_nonneg_right (abs_nonneg (Wv t x))).trans ((hBds t ht).2.1 x hx)
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (μt - μs))
      linarith only [h2, show |μt - μs| * (N.eval at' * Pt * Δt * (1 + x) ^ 2) =
        (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 2 by ring]
    have h3_env : ∀ x ≥ (0 : ℝ), |d3U t x| + |d3V t x| ≤
        (18 * Real.exp (3 * A) * N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
      intro x hx
      have hEt_le : profEvalE ν (β t) x ≤ Real.exp (2 * A) :=
        (hEglob ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.1 x hx).trans (Real.exp_le_exp.mpr (by linarith only [le_max_right as at']))
      have hEs_le : Es x ≤ Real.exp (2 * A) :=
        (hEglob ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.1 x hx).trans (Real.exp_le_exp.mpr (by linarith only [le_max_left as at']))
      have hft_le : profF ν (β t) x ≤ 2 * Real.exp A * (1 + x) := by
        have h1 := ((hFu ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.1).1 x hx).2
        have hβe : β t ≤ Real.exp A := by
          rw [← Real.exp_log hβt_pos]; exact Real.exp_le_exp.mpr (hsc_t.2.1.trans (le_max_right as at'))
        have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith only [hx]) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hβe (by norm_num)) h14 (by positivity) (by positivity))
      have hfs_le : fs x ≤ 2 * Real.exp A * (1 + x) := by
        have h1 := ((hFu ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.1).1 x hx).2
        have hβe : β s ≤ Real.exp A := by
          rw [← Real.exp_log hβs_pos]; exact Real.exp_le_exp.mpr (hsc_s.2.1.trans (le_max_left as at'))
        have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith only [hx]) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hβe (by norm_num)) h14 (by positivity) (by positivity))
      have hft_nn : 0 ≤ profF ν (β t) x := ((hFu ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.1).1 x hx).1.le
      have hfs_nn : 0 ≤ fs x := ((hFu ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.1).1 x hx).1.le
      have hEt_pos : 0 < profEvalE ν (β t) x := Real.exp_pos _
      have hEs_pos : 0 < Es x := Real.exp_pos _
      have hEdiff : |profEvalE ν (β t) x - Es x| ≤ 2 * Real.exp (2 * A) := by
        have h1 := abs_sub (profEvalE ν (β t) x) (Es x)
        rw [abs_of_pos hEt_pos, abs_of_pos hEs_pos] at h1
        linarith only [h1, hEt_le, hEs_le]
      have hEfdiff : |profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x| ≤ 4 * Real.exp (3 * A) * (1 + x) := by
        have h1 := abs_sub (profEvalE ν (β t) x * profF ν (β t) x) (Es x * fs x)
        rw [abs_of_nonneg (mul_nonneg hEt_pos.le hft_nn), abs_of_nonneg (mul_nonneg hEs_pos.le hfs_nn)] at h1
        have h2 : profEvalE ν (β t) x * profF ν (β t) x ≤ 2 * Real.exp (3 * A) * (1 + x) := by
          calc profEvalE ν (β t) x * profF ν (β t) x ≤ Real.exp (2 * A) * (2 * Real.exp A * (1 + x)) :=
                mul_le_mul hEt_le hft_le hft_nn (Real.exp_pos _).le
            _ = 2 * (Real.exp (2 * A) * Real.exp A) * (1 + x) := by ring
            _ = 2 * Real.exp (3 * A) * (1 + x) := by rw [← Real.exp_add, show 2 * A + A = 3 * A by ring]
        have h3 : Es x * fs x ≤ 2 * Real.exp (3 * A) * (1 + x) := by
          calc Es x * fs x ≤ Real.exp (2 * A) * (2 * Real.exp A * (1 + x)) :=
                mul_le_mul hEs_le hfs_le hfs_nn (Real.exp_pos _).le
            _ = 2 * (Real.exp (2 * A) * Real.exp A) * (1 + x) := by ring
            _ = 2 * Real.exp (3 * A) * (1 + x) := by rw [← Real.exp_add, show 2 * A + A = 3 * A by ring]
        linarith only [h1, h2, h3]
      have hr_bd : |rFn t x| ≤ 6 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
        have ht1 := abs_add_le ((profEvalE ν (β t) x - Es x) * Wu t x)
          ((profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x) * Wv t x)
        rw [abs_mul, abs_mul] at ht1
        have hWbd := (hBds t ht).2.1 x hx
        have h1x_le : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
        have h1x_3 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
        have he23 : Real.exp (2 * A) ≤ Real.exp (3 * A) := Real.exp_le_exp.mpr (by linarith only [hA50])
        have ha : |profEvalE ν (β t) x - Es x| * |Wu t x| ≤ 2 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
          have hWu_le : |Wu t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 4 :=
            ((le_add_of_nonneg_right (abs_nonneg (Wv t x))).trans hWbd).trans
              (mul_le_mul_of_nonneg_left h1x_le (by have := N.eval_nonneg (by linarith only [hat50]); positivity))
          exact (mul_le_mul (hEdiff.trans (show 2 * Real.exp (2 * A) ≤ 2 * Real.exp (3 * A) by linarith only [he23]))
            hWu_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hb : |profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x| * |Wv t x| ≤
            4 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
          have hWv_le : |Wv t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2 :=
            (le_add_of_nonneg_left (abs_nonneg (Wu t x))).trans hWbd
          calc _ ≤ (4 * Real.exp (3 * A) * (1 + x)) * (N.eval at' * Pt * Δt * (1 + x) ^ 2) :=
                mul_le_mul hEfdiff hWv_le (abs_nonneg _) (by positivity)
            _ = 4 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 3 := by ring
            _ ≤ 4 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 4 :=
                mul_le_mul_of_nonneg_left h1x_3 (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
        linarith only [ht1, ha, hb]
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num : (0 : ℝ) < 2)]; linarith only [hν1]
      dsimp only [d3U, d3V]
      rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      nlinarith only [hr_bd, hνi, abs_nonneg (rFn t x)]
    have hd1U_m : Measurable (d1U t) := hDWu_t.const_mul _
    have hd1V_m : Measurable (d1V t) := hDWv_t.const_mul _
    have hd2U_m : Measurable (d2U t) := hWu_t.const_mul _
    have hd2V_m : Measurable (d2V t) := measurable_const
    have hd3U_m : Measurable (d3U t) := hr_t.neg
    have hd3V_m : Measurable (d3V t) := hr_t.const_mul _
    have hI1 := (hEnv4 (a := as) (by linarith only [has50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
      hd1U_m hd1V_m h1_env).1
    have hI2 := (hEnv2 (a := as) (by linarith only [has50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
      hd2U_m hd2V_m h2_env).1
    have hI3 := (hEnv4 (a := as) (by linarith only [has50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
      hd3U_m hd3V_m h3_env).1
    -- Combined pointwise envelope for `(dU t, dV t)`
    have hM_tot_bd : (|at' - as| + |μt - μs| + 18 * Real.exp (3 * A)) * N.eval at' * Pt * Δt ≤
        200 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by
      have hμt_le : μt ≤ at' / 4 := by
        have h : μt / at' ≤ 1 / 4 := (hFu ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.1).2.2.2
        rw [div_le_iff₀ (by linarith only [hat50] : 0 < at')] at h
        linarith only [h]
      have hμs_le : μs ≤ as / 4 := by
        have h : μs / as ≤ 1 / 4 := (hFu ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.1).2.2.2
        rw [div_le_iff₀ has_pos] at h
        linarith only [h]
      have hμt_pos : 0 < μt := (hFu ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.1).2.2.1
      have hμ_diff : |μt - μs| ≤ A := by
        have h1 := abs_sub μt μs; rw [abs_of_pos hμt_pos, abs_of_pos hμs_pos] at h1
        linarith only [h1, hμt_le, hμs_le, le_max_left as at', le_max_right as at', hA50]
      have ha_diff : |at' - as| ≤ 2 * A := by
        rw [abs_le]; constructor <;> linarith only [le_max_left as at', le_max_right as at', has50, hat50]
      have hsum_A : |at' - as| + |μt - μs| + 18 * Real.exp (3 * A) ≤ 25 * Real.exp (3 * A) := by
        have hA_e : A ≤ Real.exp (3 * A) := by linarith only [Real.add_one_le_exp (3 * A), hA50]
        linarith only [ha_diff, hμ_diff, hA_e, Real.exp_pos (3 * A)]
      have hNt : N.eval at' ≤ CN * (1 + A) ^ N.deg :=
        (hN_le at' (by linarith only [hat50])).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith only [hat50]) (by linarith only [le_max_right as at']) _) hCN_pos.le)
      have hPt_le : Pt ≤ 4 * (1 + A) * Real.exp (A / 2) := by
        have h1 := (Pstar_scale (by linarith only [hat50])).2
        have hsq : √at' ≤ 1 + A := by
          have : √at' ≤ at' := by rw [Real.sqrt_le_left (by linarith only [hat50])]; nlinarith only [hat50]
          linarith only [this, le_max_right as at']
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (Real.exp_le_exp.mpr (by linarith only [le_max_right as at'])) (Real.exp_pos _).le (by positivity))
      have hΔ_gl : Δt ≤ (CM₀ / cM₀) * (1 + A) ^ M₀.deg * Real.exp ((pExp ρ - 1) * A) * Δs := by
        have hM1 : M₀.eval at' ≤ (CM₀ / cM₀) * (1 + A) ^ M₀.deg * M₀.eval as := by
          have h1 : M₀.eval at' ≤ CM₀ * (1 + A) ^ M₀.deg :=
            (hM₀_le at' (by linarith only [hat50])).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith only [hat50]) (by linarith only [le_max_right as at']) _) hCM₀_pos.le)
          have hdiv : 1 ≤ M₀.eval as / cM₀ := (one_le_div hcM₀_pos).mpr hM₀s_ge
          calc M₀.eval at' ≤ CM₀ * (1 + A) ^ M₀.deg * (M₀.eval as / cM₀) :=
                le_mul_of_one_le_right (by positivity) hdiv |> le_trans h1
            _ = (CM₀ / cM₀) * (1 + A) ^ M₀.deg * M₀.eval as := by ring
        have hβ1 : (β t) ^ (1 - pExp ρ) ≤ Real.exp ((pExp ρ - 1) * A) * (β s) ^ (1 - pExp ρ) := by
          have hβs_e : β s ≤ Real.exp A := by
            rw [← Real.exp_log hβs_pos]; exact Real.exp_le_exp.mpr (hsc_s.2.1.trans (le_max_left as at'))
          have hdiv : β s / β t ≤ Real.exp A := (div_le_self hβs_pos.le (by linarith only [hβt8])).trans hβs_e
          have hpow : (β s / β t) ^ (pExp ρ - 1) ≤ Real.exp ((pExp ρ - 1) * A) := by
            calc (β s / β t) ^ (pExp ρ - 1) ≤ (Real.exp A) ^ (pExp ρ - 1) := Real.rpow_le_rpow (by positivity) hdiv hpm1.le
              _ = Real.exp ((pExp ρ - 1) * A) := by rw [← Real.exp_mul]; congr 1; ring
          have heq : (β t) ^ (1 - pExp ρ) = (β s / β t) ^ (pExp ρ - 1) * (β s) ^ (1 - pExp ρ) := by
            rw [Real.div_rpow hβs_pos.le hβt_pos.le, show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring,
              Real.rpow_neg hβt_pos.le, Real.rpow_neg hβs_pos.le]
            have h1 : (β s) ^ (pExp ρ - 1) ≠ 0 := (Real.rpow_pos_of_pos hβs_pos _).ne'
            rw [div_mul_eq_mul_div, mul_inv_cancel₀ h1, one_div]
          rw [heq]; exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hβs_pos.le _)
        unfold Δt deltaScale
        calc M₀.eval at' * (β t) ^ (1 - pExp ρ)
            ≤ ((CM₀ / cM₀) * (1 + A) ^ M₀.deg * M₀.eval as) * (Real.exp ((pExp ρ - 1) * A) * (β s) ^ (1 - pExp ρ)) :=
              mul_le_mul hM1 hβ1 (Real.rpow_nonneg hβt_pos.le _) (by have := M₀.eval_nonneg has_pos.le; positivity)
          _ = (CM₀ / cM₀) * (1 + A) ^ M₀.deg * Real.exp ((pExp ρ - 1) * A) * Δs := by unfold Δs deltaScale; ring
      have hpow_le : (1 + A) ^ N.deg * (1 + A) * (1 + A) ^ M₀.deg ≤ (1 + A) ^ d_sep := by
        calc (1 + A) ^ N.deg * (1 + A) * (1 + A) ^ M₀.deg
            = (1 + A) ^ (N.deg : ℝ) * (1 + A) ^ (1 : ℝ) * (1 + A) ^ (M₀.deg : ℝ) := by
                rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
          _ = (1 + A) ^ ((N.deg : ℝ) + 1 + (M₀.deg : ℝ)) := by
                rw [← Real.rpow_add (by linarith only [hA50]), ← Real.rpow_add (by linarith only [hA50])]
          _ ≤ (1 + A) ^ d_sep :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hA50]) (by dsimp only [d_sep]; linarith)
      have hexp_le : Real.exp (3 * A) * Real.exp (A / 2) * Real.exp ((pExp ρ - 1) * A) ≤ Real.exp (D_sep * A) := by
        rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
        dsimp only [D_sep]; nlinarith only [hA50]
      calc (|at' - as| + |μt - μs| + 18 * Real.exp (3 * A)) * N.eval at' * Pt * Δt
          ≤ (25 * Real.exp (3 * A)) * (CN * (1 + A) ^ N.deg) * (4 * (1 + A) * Real.exp (A / 2)) *
              ((CM₀ / cM₀) * (1 + A) ^ M₀.deg * Real.exp ((pExp ρ - 1) * A) * Δs) := by
            have p1 := mul_le_mul hsum_A hNt (N.eval_nonneg (by linarith only [hat50])) (by positivity)
            have p2 := mul_le_mul p1 hPt_le hPt_pos.le (by positivity)
            exact mul_le_mul p2 hΔ_gl hΔt_nn (by positivity)
        _ = 100 * CN * (CM₀ / cM₀) * ((1 + A) ^ N.deg * (1 + A) * (1 + A) ^ M₀.deg) *
              (Real.exp (3 * A) * Real.exp (A / 2) * Real.exp ((pExp ρ - 1) * A)) * Δs := by ring
        _ ≤ 100 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by
            apply mul_le_mul_of_nonneg_right _ hΔs_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hexp_le (by positivity) (by positivity)
        _ ≤ 200 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by
            have hnn : 0 ≤ CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by positivity
            linarith only [hnn]
    have htot_env : ∀ x ≥ (0 : ℝ), |dU t x| + |dV t x| ≤
        (200 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs) * (1 + x) ^ 4 := by
      intro x hx
      have h1x_24 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
      have htU : |dU t x| ≤ |d1U t x| + |d2U t x| + |d3U t x| := by
        dsimp only [dU, d1U, d2U, d3U]
        have a1 := abs_sub ((at' - as) * dilOp (Wu t) x + (μt - μs) * Wu t x) (rFn t x)
        have a2 := abs_add_le ((at' - as) * dilOp (Wu t) x) ((μt - μs) * Wu t x)
        rw [abs_neg]; linarith only [a1, a2]
      have htV : |dV t x| ≤ |d1V t x| + |d2V t x| + |d3V t x| := by
        dsimp only [dV, d1V, d2V, d3V]; rw [abs_zero, add_zero]
        exact abs_add_le _ _
      have h2' : |d2U t x| + |d2V t x| ≤ (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 4 :=
        (h2_env x hx).trans (mul_le_mul_of_nonneg_left h1x_24 (by have := N.eval_nonneg (by linarith only [hat50]); positivity))
      have hsum : |dU t x| + |dV t x| ≤
          ((|at' - as| + |μt - μs| + 18 * Real.exp (3 * A)) * N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
        have h1 := h1_env x hx; have h3 := h3_env x hx
        nlinarith only [htU, htV, h1, h2', h3]
      exact hsum.trans (mul_le_mul_of_nonneg_right hM_tot_bd (pow_nonneg (by linarith only [hx]) 4))
    have hdU_m : Measurable (dU t) := ((hDWu_t.const_mul _).add (hWu_t.const_mul _)).sub hr_t
    have hdV_m : Measurable (dV t) := (hDWv_t.const_mul _).add (hr_t.const_mul _)
    obtain ⟨hItot, _, _, hx2_tot⟩ := hEnv4 (a := as) (by linarith only [has50]) (by positivity)
      hdU_m hdV_m htot_env
    refine ⟨hI1, hI2, hI3, hItot, hx2_tot.trans ?_⟩
    have : Cm4 * (200 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs) ≤
        Csep * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by
      dsimp only [Csep]
      have hnn : 0 ≤ CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by positivity
      nlinarith only [hnn]
    exact this
  -- Joint measurability of `dU, dV` on `Icc s₀ s₁ ×ˢ Ioi 0`
  have hSset : MeasurableSet (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)) := measurableSet_Icc.prod measurableSet_Ioi
  have ha_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => refA ν (β p.1) - as)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => refA ν (β p.1) - as) (Icc s₀ s₁ ×ˢ univ) := by
      have ha_c : ContinuousOn (fun t => refA ν (β t)) (Icc s₀ s₁) :=
        fun t ht => (hS ν hν (β t) (hβ_all t ht).2.2.2.1).2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt.comp
          (hβ_cont t ht) (fun _ _ => mem_univ _)
      exact (ha_c.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).continuousOn
        (fun p (hp : p ∈ Icc s₀ s₁ ×ˢ univ) => hp.1)).sub continuousOn_const
    have h1 := (hcont.mono (Set.prod_mono Subset.rfl (subset_univ _))).measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) hSset
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => refA ν (β p.1) - as) =
        (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).piecewise (fun p : ℝ × ℝ => refA ν (β p.1) - as) (fun _ => (0 : ℝ)) := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;> simp only [Set.indicator, Set.piecewise, hp, ↓reduceIte]
    rw [heq]; exact h1
  have hμ_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => refMu ν (β p.1) - μs)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => refMu ν (β p.1) - μs) (Icc s₀ s₁ ×ˢ univ) := by
      have hμ_c : ContinuousOn (fun t => refMu ν (β t)) (Icc s₀ s₁) :=
        fun t ht => (hS ν hν (β t) (hβ_all t ht).2.2.2.1).2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt.comp
          (hβ_cont t ht) (fun _ _ => mem_univ _)
      exact (hμ_c.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).continuousOn
        (fun p (hp : p ∈ Icc s₀ s₁ ×ˢ univ) => hp.1)).sub continuousOn_const
    have h1 := (hcont.mono (Set.prod_mono Subset.rfl (subset_univ _))).measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) hSset
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => refMu ν (β p.1) - μs) =
        (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).piecewise (fun p : ℝ × ℝ => refMu ν (β p.1) - μs) (fun _ => (0 : ℝ)) := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;> simp only [Set.indicator, Set.piecewise, hp, ↓reduceIte]
    rw [heq]; exact h1
  obtain ⟨hFm, hEm⟩ := hProf_m hβ_cont (fun t ht => (hβ_all t ht).2.2.2.2.2.2.2.2.1)
  have hEs_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => Es p.2)) :=
    ((Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.2.continuous).comp continuous_snd).measurable.indicator hSset
  have hfs_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => fs p.2)) :=
    ((hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.1.continuous.comp continuous_snd).measurable.indicator hSset
  have hr_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn)) := by
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) =
        fun p => ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profEvalE ν (β q.1) q.2) p -
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => Es q.2) p) *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wu) p +
        ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profEvalE ν (β q.1) q.2) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profF ν (β q.1) q.2) p -
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => Es q.2) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => fs q.2) p) *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wv) p := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;>
        simp only [Set.indicator, hp, ↓reduceIte, Function.uncurry, rFn, mul_zero, sub_zero, add_zero]
    rw [heq]
    exact ((hEm.sub hEs_ind).mul (hWu_m.indicator hSset)).add
      (((hEm.mul hFm).sub (hEs_ind.mul hfs_ind)).mul (hWv_m.indicator hSset))
  have hdU_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry dU)) := by
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry dU) =
        fun p => (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => refA ν (β q.1) - as) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry (fun t => dilOp (Wu t))) p +
        (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => refMu ν (β q.1) - μs) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wu) p -
        (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) p := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;>
        simp only [Set.indicator, hp, ↓reduceIte, Function.uncurry, dU, mul_zero, sub_zero, add_zero]
    rw [heq]; exact ((ha_ind.mul (hDWu_m.indicator hSset)).add (hμ_ind.mul (hWu_m.indicator hSset))).sub hr_ind
  have hdV_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry dV)) := by
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry dV) =
        fun p => (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => refA ν (β q.1) - as) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry (fun t => dilOp (Wv t))) p +
        ν⁻¹ * (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) p := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;>
        simp only [Set.indicator, hp, ↓reduceIte, Function.uncurry, dV, mul_zero, add_zero]
    rw [heq]; exact (ha_ind.mul (hDWv_m.indicator hSset)).add (hr_ind.const_mul _)
  obtain ⟨hMY_k, hMX_k⟩ := hK_meas s₀ s₁ s dU dV hs₀₁ hs hdU_ind hdV_ind (fun t ht => (hglob t ht).2.2.2.1)
  have hwt_m : AEStronglyMeasurable (fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|)) (volume.restrict (Icc s₀ s₁)) :=
    (by fun_prop : Continuous fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|)).aestronglyMeasurable
  have hintY_m : AEStronglyMeasurable intY (volume.restrict (Icc s₀ s₁)) := hwt_m.mul hMY_k
  have hintX_m : AEStronglyMeasurable intX (volume.restrict (Icc s₀ s₁)) := hwt_m.mul hMX_k
  -- Define global integrable dominants
  set dom1Y : ℝ → ℝ := fun t => C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
    (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * KprepY (s - t))
  set dom1X : ℝ → ℝ := fun t => C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
    (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * KprepX (s - t))
  set dom2 : ℝ → ℝ := fun t => C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) *
    (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kord (s - t))
  set dom3 : ℝ → ℝ := fun t => C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) *
    (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kburn (s - t))
  set domFar : ℝ → ℝ := fun t => Csep * C_J * Δs * Ps ^ (-J_far) *
    (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t))
  -- Nearby 3-term split bound for `|at' - as| ≤ 1`
  have hnear_pt : ∀ t ∈ Icc s₀ s₁, |refA ν (β t) - as| ≤ 1 →
      intY t ≤ dom1Y t + dom2 t + dom3 t ∧ intX t ≤ dom1X t + dom2 t + dom3 t := by
    intro t ht hnear
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    set μt := refMu ν (β t)
    set Et := profEvalE ν (β t)
    set Δt := deltaScale M₀ ρ at' (β t)
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.2.2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hβt8 : (10 ^ 8 : ℝ) ≤ β t := (hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.2
    have hβt_pos : 0 < β t := by linarith only [hβt8]
    have hPt8 : 10 ^ 8 ≤ Pt := hβt8.trans hsc_t.2.2.2.2.2.1
    have hPt_pos : 0 < Pt := by linarith only [hPt8]
    have hΔt_pos : 0 < Δt := by
      have hge : cM₀ ≤ M₀.eval at' := by
        have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        have := Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg (by linarith only [hat50]) j)) h0
        unfold PosPoly.eval cM₀
        simpa only [pow_zero, mul_one] using this
      exact mul_pos (lt_of_lt_of_le hcM₀_pos hge) (Real.rpow_pos_of_pos hβt_pos _)
    have hWu_t : Measurable (Wu t) := hWu_m.comp (measurable_const.prodMk measurable_id)
    have hWv_t : Measurable (Wv t) := hWv_m.comp (measurable_const.prodMk measurable_id)
    have hDWu_t : Measurable (dilOp (Wu t)) := hDWu_m.comp (measurable_const.prodMk measurable_id)
    have hDWv_t : Measurable (dilOp (Wv t)) := hDWv_m.comp (measurable_const.prodMk measurable_id)
    have hEt_c : Continuous Et := Real.continuous_exp.comp (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hEs_c : Continuous Es := Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hft_c : Continuous (profF ν (β t)) := (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hfs_c : Continuous fs := (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hr_t : Measurable (rFn t) :=
      ((hEt_c.sub hEs_c).measurable.mul hWu_t).add (((hEt_c.mul hft_c).sub (hEs_c.mul hfs_c)).measurable.mul hWv_t)
    have hgl := hglob t ht
    -- Split `outOf t = out1 + out2 + out3` using `toLpOU_ofReal_add`, `splitKernel_add`, `augYNorm_add_le`
    have hmem_of : ∀ {u v : ℝ → ℝ}, Measurable u → Measurable v →
        IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw as x) (Ioi 0) →
        MemLp (fun x : ℝ => (u x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x : ℝ => (v x : ℂ)) 2 (ouMeasure as) := by
      intro u v hu hv hI
      have hIu : IntegrableOn (fun x => u x ^ 2 * gw as x) (Ioi 0) :=
        hI.mono' ((hu.pow_const 2).mul (continuous_gw as).measurable).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (v x)]) (gw_pos as x).le))
      have hIv : IntegrableOn (fun x => v x ^ 2 * gw as x) (Ioi 0) :=
        hI.mono' ((hv.pow_const 2).mul (continuous_gw as).measurable).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (u x)]) (gw_pos as x).le))
      exact ⟨memLp_ofReal_of_integrableOn_sq hu.aestronglyMeasurable hIu,
        memLp_ofReal_of_integrableOn_sq hv.aestronglyMeasurable hIv⟩
    obtain ⟨hm1u, hm1v⟩ := hmem_of (u := d1U t) (v := d1V t) (hDWu_t.const_mul _) (hDWv_t.const_mul _) hgl.1
    obtain ⟨hm2u, hm2v⟩ := hmem_of (u := d2U t) (v := d2V t) (hWu_t.const_mul _) measurable_const hgl.2.1
    obtain ⟨hm3u, hm3v⟩ := hmem_of (u := d3U t) (v := d3V t) hr_t.neg (hr_t.const_mul _) hgl.2.2.1
    set src1 : H2Space as := (R10.toLpOU as (fun x => (d1U t x : ℂ)), R10.toLpOU as (fun x => (d1V t x : ℂ)))
    set src2 : H2Space as := (R10.toLpOU as (fun x => (d2U t x : ℂ)), R10.toLpOU as (fun x => (d2V t x : ℂ)))
    set src3 : H2Space as := (R10.toLpOU as (fun x => (d3U t x : ℂ)), R10.toLpOU as (fun x => (d3V t x : ℂ)))
    have hsplit : outOf t = Ss.splitKernel (s - t) (src1, 0) +
        (Ss.splitKernel (s - t) (src2, 0) + Ss.splitKernel (s - t) (src3, 0)) := by
      rw [← splitKernel_add, ← splitKernel_add]
      have hsrc : (R10.toLpOU as (fun x => (dU t x : ℂ)), R10.toLpOU as (fun x => (dV t x : ℂ))) =
          src1 + (src2 + src3) := by
        ext1
        · have hu : dU t = fun x => d1U t x + (d2U t x + d3U t x) := by funext x; dsimp only [dU, d1U, d2U, d3U]; ring
          have hm23u : MemLp (fun x => ((d2U t x + d3U t x : ℝ) : ℂ)) 2 (ouMeasure as) := by
            have heq : (fun x => ((d2U t x + d3U t x : ℝ) : ℂ)) =
                (fun x => (d2U t x : ℂ)) + (fun x => (d3U t x : ℂ)) := by
              funext x; simp only [Pi.add_apply, Complex.ofReal_add]
            rw [heq]; exact hm2u.add hm3u
          rw [hu, toLpOU_ofReal_add hm1u hm23u, toLpOU_ofReal_add hm2u hm3u]; rfl
        · have hv : dV t = fun x => d1V t x + (d2V t x + d3V t x) := by funext x; dsimp only [dV, d1V, d2V, d3V]; ring
          have hm23v : MemLp (fun x => ((d2V t x + d3V t x : ℝ) : ℂ)) 2 (ouMeasure as) := by
            have heq : (fun x => ((d2V t x + d3V t x : ℝ) : ℂ)) =
                (fun x => (d2V t x : ℂ)) + (fun x => (d3V t x : ℂ)) := by
              funext x; simp only [Pi.add_apply, Complex.ofReal_add]
            rw [heq]; exact hm2v.add hm3v
          rw [hv, toLpOU_ofReal_add hm1v hm23v, toLpOU_ofReal_add hm2v hm3v]; rfl
      dsimp only [outOf]; rw [hsrc]; simp only [Prod.mk_add_mk, add_zero]
    have htriY : Ss.augYNorm C.M (outOf t) ≤
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (src1, 0)) +
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (src2, 0)) +
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (src3, 0)) := by
      rw [hsplit]
      have hd1 := hK_dom (s - t) src1
      have hd2 := hK_dom (s - t) src2
      have hd3 := hK_dom (s - t) src3
      have hd23 : R10.pairFormDomain Ds.ha ((Ss.splitKernel (s - t) (src2, 0) + Ss.splitKernel (s - t) (src3, 0)).1) := by
        rw [Prod.fst_add]; exact hd2.add hd3
      have h1 := augYNorm_add_le Ss C.M (Ss.splitKernel (s - t) (src1, 0))
        (Ss.splitKernel (s - t) (src2, 0) + Ss.splitKernel (s - t) (src3, 0)) hd1 hd23
      have h2 := augYNorm_add_le Ss C.M (Ss.splitKernel (s - t) (src2, 0)) (Ss.splitKernel (s - t) (src3, 0)) hd2 hd3
      linarith only [h1, h2]
    have htriX : ‖(outOf t).1‖ ≤
        ‖(Ss.splitKernel (s - t) (src1, 0)).1‖ +
        ‖(Ss.splitKernel (s - t) (src2, 0)).1‖ +
        ‖(Ss.splitKernel (s - t) (src3, 0)).1‖ := by
      rw [hsplit, Prod.fst_add, Prod.fst_add]
      have h1 := norm_add_le (Ss.splitKernel (s - t) (src1, 0)).1
        ((Ss.splitKernel (s - t) (src2, 0)).1 + (Ss.splitKernel (s - t) (src3, 0)).1)
      have h2 := norm_add_le (Ss.splitKernel (s - t) (src2, 0)).1 (Ss.splitKernel (s - t) (src3, 0)).1
      linarith only [h1, h2]
    -- Common nearby scale comparisons
    have hdiff_vel := Dyn.V.slowPath_near_a_diff hρ hk hpath1 hs ht (by linarith only [has50]) (by linarith only [hat50]) hnear
    have hak : as ^ k ≤ (1 + as) ^ kN := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow has_pos.le (by linarith only [has50]) hk).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [has50]) (Nat.le_ceil k))
    have hdiff_le : |at' - as| ≤ Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| := by
      calc |at' - as| ≤ Cv * (2 : ℝ) ^ (pExp ρ + k) * as ^ k * Ps ^ (-pExp ρ) * |s - t| := hdiff_vel
        _ = Cvel * as ^ k * Ps ^ (-pExp ρ) * |s - t| := rfl
        _ ≤ Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hak hCvel_pos.le)
              (Real.rpow_nonneg hPs_pos.le _)) (abs_nonneg _)
    have hPt_le_2Ps : Pt ≤ 2 * Ps :=
      (Dyn.V.Pstar_near_bounds (by linarith only [has50]) (by linarith only [hat50]) hnear).2
    have hΔt_le : Δt ≤ CΔ_near * (1 + as) ^ M₀.deg * Δs := hΔ_near t ht hnear
    have hNt_le : N.eval at' ≤ CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg := by
      have h1 := hN_le at' (by linarith only [hat50])
      have h2 : 1 + at' ≤ 2 * (1 + as) := by linarith only [(abs_le.mp hnear).2, has50]
      calc N.eval at' ≤ CN * (1 + at') ^ N.deg := h1
        _ ≤ CN * (2 * (1 + as)) ^ N.deg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hat50]) h2 _) hCN_pos.le
        _ = CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg := by rw [mul_pow]; ring
    have hP1p : Ps * Ps ^ (-pExp ρ) = Ps ^ (1 - pExp ρ) := by
      rw [show (1 : ℝ) - pExp ρ = 1 + (-pExp ρ) by ring, Real.rpow_add hPs_pos, Real.rpow_one]
    have hexp_sig_cKer : Real.exp (σ * as * |s - t|) ≤ Real.exp (cKer * as * |s - t|) :=
      Real.exp_le_exp.mpr (by
        dsimp only [σ]
        have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
        linarith only [hnn])
    -- **Term 1**: `(at' - as) * DW` via `#17 filteredprepv6_nearby_proved` + `KprepY/KprepX`
    have hTerm1 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) (src1, 0)) ≤ dom1Y t ∧
        |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t) (src1, 0)).1‖ ≤ dom1X t := by
      set gu1 : ℝ → ℝ := fun x => dilOp (Wu t) x / (Pt * Δt)
      set gv1 : ℝ → ℝ := fun x => dilOp (Wv t) x / (Pt * Δt)
      have hrat1 : Ps / Pt ≤ 2 := Pstar_div_le_two (by linarith only [has50]) (by linarith only [hat50]) (by rwa [abs_sub_comm])
      have hrat2 : Pt / Ps ≤ 2 := Pstar_div_le_two (by linarith only [hat50]) (by linarith only [has50]) hnear
      have hinv2 : (2 : ℝ)⁻¹ ≤ Ps / Pt := by
        have h1 : Ps / Pt = (Pt / Ps)⁻¹ := (inv_div Pt Ps).symm
        rw [h1]; exact inv_anti₀ (div_pos hPt_pos hPs_pos) hrat2
      have henv1 : ∀ x ≥ (0 : ℝ), |gu1 x| + |gv1 x| ≤ N.eval at' * (1 + x) ^ 4 := by
        intro x hx; dsimp only [gu1, gv1]
        rw [abs_div, abs_div, abs_of_pos (mul_pos hPt_pos hΔt_pos), ← add_div, div_le_iff₀ (mul_pos hPt_pos hΔt_pos)]
        have := (hBds t ht).2.2.2.2 x hx; linarith only [this, show N.eval at' * (1 + x) ^ 4 * (Pt * Δt) =
          N.eval at' * Pt * Δt * (1 + x) ^ 4 by ring]
      have h17 := (hNear17 (β s) (β t) (hβ_all s hs).2.2.1 (hβ_all t ht).2.2.1
        (by rwa [abs_sub_comm]) hinv2 hrat1 gu1 gv1 (hDWu_t.div_const _) (hDWv_t.div_const _)
        (hBds t ht).2.2.2.1 henv1).1
      have hd1_sc : d1U t = (fun x => ((at' - as) * (Pt * Δt)) * gu1 x) ∧
          d1V t = (fun x => ((at' - as) * (Pt * Δt)) * gv1 x) := by
        constructor <;> (funext x; dsimp only [d1U, d1V, gu1, gv1]; rw [mul_assoc, mul_div_cancel₀ _ (mul_pos hPt_pos hΔt_pos).ne'])
      have hprep1 : prepFnNorm as Ps C.H C.Jsp C.Kout (d1U t) (d1V t) ≤
          C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
        rw [hd1_sc.1, hd1_sc.2, prepFnNorm_abs_mul, abs_mul, abs_of_pos (mul_pos hPt_pos hΔt_pos)]
        have hcoef : |at' - as| * (Pt * Δt) ≤ C1 * (1 + as) ^ (kN + M₀.deg) * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
          calc |at' - as| * (Pt * Δt)
              ≤ (Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) * ((2 * Ps) * (CΔ_near * (1 + as) ^ M₀.deg * Δs)) :=
                mul_le_mul hdiff_le (mul_le_mul hPt_le_2Ps hΔt_le hΔt_pos.le (by positivity)) (by positivity) (by positivity)
            _ = (2 * Cvel * CΔ_near) * ((1 + as) ^ kN * (1 + as) ^ M₀.deg) * Δs * (Ps * Ps ^ (-pExp ρ)) * |s - t| := by ring
            _ = C1 * (1 + as) ^ (kN + M₀.deg) * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
                rw [← pow_add, hP1p]
        have h1 := mul_le_mul hcoef h17 (by
          unfold prepFnNorm prepNorm
          have a1 : 0 ≤ √Ps * √(∫ x in Ioi (0 : ℝ), (gu1 x ^ 2 + gv1 x ^ 2) * gw as x) := by positivity
          have a2 : 0 ≤ sSup ((fun x => |gu1 x| + |gv1 x|) '' Icc 0 3) :=
            Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
          have a3 : 0 ≤ Ps ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu1 x|) '' Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) := by
            apply mul_nonneg (Real.rpow_nonneg hPs_pos.le _)
            refine Real.sSup_nonneg fun _ ⟨x, hx, h⟩ => h ▸ mul_nonneg (Real.rpow_nonneg ?_ _) (abs_nonneg _)
            have hKout0 : 0 < C.Kout := lt_of_lt_of_le (lt_trans (lt_trans (by linarith only [C.hKf]) C.hK0)
              (lt_trans C.hK01 C.hKin_gt_K1)) C.Kin_le_Kout
            have hlogPs : 1 ≤ Real.log Ps := (Real.le_log_iff_exp_le hPs_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPs8])
            have hnum : -1 ≤ C.Kout * Real.log Ps - innerC0 := by nlinarith only [hKout0, hlogPs, innerC0_bounds.2]
            have hdiv : -1 / Ps ≤ (C.Kout * Real.log Ps - innerC0) / Ps := div_le_div_of_nonneg_right hnum hPs_pos.le
            have h1P : 1 / Ps ≤ 1 := (div_le_one hPs_pos).mpr (by linarith only [hPs8])
            have hx' : 1 + (C.Kout * Real.log Ps - innerC0) / Ps ≤ x := hx
            linarith only [hx', hdiv, h1P, show (-1 : ℝ) / Ps = -(1 / Ps) by ring]
          linarith only [a1, a2, a3]) (by positivity)
        linarith only [h1, show C1 * (1 + as) ^ (kN + M₀.deg) * Δs * Ps ^ (1 - pExp ρ) * |s - t| * Nout17.eval as =
          C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) * |s - t| by ring]
      obtain ⟨hKY, hKX⟩ := hK_prep (s - t) (d1U t) (d1V t) (hDWu_t.const_mul _).aestronglyMeasurable
        (hDWv_t.const_mul _).aestronglyMeasurable hgl.1
        (by
          rw [hd1_sc.1, hd1_sc.2]
          exact isPrepFinite_const_mul _
            (isPrepFinite_mono_cut (cutPoint_Kin_le_Kout_of_ratio C hPs8 hPt8 hrat1 hrat2) (hBds t ht).2.2.1))
      constructor
      · dsimp only [dom1Y]
        calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) (src1, 0))
            ≤ |s - t| ^ q * Real.exp (cKer * as * |s - t|) *
                (KprepY (s - t) * (C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) * |s - t|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_sig_cKer (pow_nonneg (abs_nonneg _) q))
                (hKY.trans (mul_le_mul_of_nonneg_left hprep1 (hK_nn (s - t)).1))
                (R10.y0C2Norm_nonneg _ _ _ _ _) (by positivity)
          _ = C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
                (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * KprepY (s - t)) := by rw [pow_succ]; ring
      · dsimp only [dom1X]
        calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t) (src1, 0)).1‖
            ≤ |s - t| ^ q * Real.exp (cKer * as * |s - t|) *
                (KprepX (s - t) * (C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) * |s - t|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_sig_cKer (pow_nonneg (abs_nonneg _) q))
                (hKX.trans (mul_le_mul_of_nonneg_left hprep1 (hK_nn (s - t)).2.1))
                (norm_nonneg _) (by positivity)
          _ = C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
                (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * KprepX (s - t)) := by rw [pow_succ]; ring
    -- **Term 2**: `((μt - μs) * Wu, 0)` via `refMu_near_diff` + `Kord`
    have hTerm2 : |s - t| ^ q * Real.exp (σ * as * |s - t|) *
        (Ss.augYNorm C.M (Ss.splitKernel (s - t) (src2, 0)) + ‖(Ss.splitKernel (s - t) (src2, 0)).1‖) ≤ dom2 t := by
      have hμ_le := hMuDiff ν hν (β s) (β t) (hβ_all s hs).2.2.2.2.2.1 (hβ_all t ht).2.2.2.2.2.1 hnear
      have henv2 : ∀ x ≥ (0 : ℝ), |d2U t x| + |d2V t x| ≤ (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 2 := by
        intro x hx; dsimp only [d2U, d2V]; rw [abs_zero, add_zero, abs_mul]
        have h1 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg (Wv t x))).trans ((hBds t ht).2.1 x hx))
          (abs_nonneg (μt - μs))
        linarith only [h1, show |μt - μs| * (N.eval at' * Pt * Δt * (1 + x) ^ 2) =
          (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 2 by ring]
      have hx2_2 : x2Norm as (d2U t) (d2V t) ≤
          C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
        have h1 := (hEnv2 (by linarith only [has50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
          (hWu_t.const_mul _) measurable_const henv2).2.2.2
        have hμ_vel : |μt - μs| ≤ (9 * Real.exp 5 * Cvel) * (1 + as) ^ kN * μs * Ps ^ (-pExp ρ) * |s - t| := by
          calc |μt - μs| ≤ 9 * Real.exp 5 * μs * |at' - as| := hμ_le
            _ ≤ 9 * Real.exp 5 * μs * (Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) :=
                mul_le_mul_of_nonneg_left hdiff_le (by positivity)
            _ = (9 * Real.exp 5 * Cvel) * (1 + as) ^ kN * μs * Ps ^ (-pExp ρ) * |s - t| := by ring
        calc x2Norm as (d2U t) (d2V t)
            ≤ Cm2 * (|μt - μs| * N.eval at' * Pt * Δt) := h1
          _ ≤ Cm2 * (((9 * Real.exp 5 * Cvel) * (1 + as) ^ kN * μs * Ps ^ (-pExp ρ) * |s - t|) *
                (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) * (2 * Ps) * (CΔ_near * (1 + as) ^ M₀.deg * Δs)) := by
              apply mul_le_mul_of_nonneg_left _ hCm2_pos.le
              have p1 := mul_le_mul hμ_vel hNt_le (N.eval_nonneg (by linarith only [hat50])) (by positivity)
              have p2 := mul_le_mul p1 hPt_le_2Ps hPt_pos.le (by positivity)
              exact mul_le_mul p2 hΔt_le hΔt_pos.le (by positivity)
          _ = (18 * Real.exp 5 * Cvel * Cm2 * CN * (2 : ℝ) ^ N.deg * CΔ_near) *
                ((1 + as) ^ kN * (1 + as) ^ N.deg * (1 + as) ^ M₀.deg) * μs * Δs * (Ps * Ps ^ (-pExp ρ)) * |s - t| := by ring
          _ = C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
              rw [← pow_add, ← pow_add, hP1p]
      have hord := hK_ord (s - t) (d2U t) (d2V t) (hWu_t.const_mul _).aestronglyMeasurable
        measurable_const.aestronglyMeasurable hgl.2.1
      dsimp only [dom2]
      calc |s - t| ^ q * Real.exp (σ * as * |s - t|) *
            (Ss.augYNorm C.M (Ss.splitKernel (s - t) (src2, 0)) + ‖(Ss.splitKernel (s - t) (src2, 0)).1‖)
          ≤ |s - t| ^ q * Real.exp (cKer * as * |s - t|) *
              (Kord (s - t) * (C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) * |s - t|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_sig_cKer (pow_nonneg (abs_nonneg _) q))
              (hord.trans (mul_le_mul_of_nonneg_left hx2_2 (hK_nn (s - t)).2.2.2))
              (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _)) (by positivity)
        _ = C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) *
              (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by rw [pow_succ]; ring
    -- **Term 3**: `(-rFn, ν⁻¹ rFn)` via `#6 reactbridgev5:near` (at `H = 1`) + `Kburn`
    have hTerm3 : |s - t| ^ q * Real.exp (σ * as * |s - t|) *
        (Ss.augYNorm C.M (Ss.splitKernel (s - t) (src3, 0)) + ‖(Ss.splitKernel (s - t) (src3, 0)).1‖) ≤ dom3 t := by
      -- Verify hypotheses of `hNear6` at `(β s, β t, Wu t, Wv t)`
      have hW_vec : ∀ x, 0 ≤ x → √(Wu t x ^ 2 + Wv t x ^ 2) ≤ (N.eval at' * Δt) * Pt ^ (1 : ℝ) * (1 + x) ^ (2 : ℝ) := by
        intro x hx
        rw [Real.rpow_one, Real.rpow_two]
        have hsq : √(Wu t x ^ 2 + Wv t x ^ 2) ≤ |Wu t x| + |Wv t x| := by
          rw [Real.sqrt_le_left (by positivity), ← sq_abs (Wu t x), ← sq_abs (Wv t x)]
          nlinarith only [abs_nonneg (Wu t x), abs_nonneg (Wv t x)]
        exact hsq.trans (((hBds t ht).2.1 x hx).trans_eq (by ring))
      obtain ⟨hHalf_sum, hHalf_bd⟩ := hPhys2 (by linarith only [hat50]) hPt_pos hWu_t hWv_t hW_vec
      have hHalf_u : IntegrableOn (fun x => Wu t x ^ 2 * gwHalf at' x) (Ioi 0) :=
        hHalf_sum.mono' ((hWu_t.pow_const 2).mul (continuous_gwHalf at').measurable).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gwHalf_pos at' x).le), gwHalf_eq_gw]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (Wv t x)]) (gw_pos _ x).le))
      have hHalf_v : IntegrableOn (fun x => Wv t x ^ 2 * gwHalf at' x) (Ioi 0) :=
        hHalf_sum.mono' ((hWv_t.pow_const 2).mul (continuous_gwHalf at').measurable).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gwHalf_pos at' x).le), gwHalf_eq_gw]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (Wu t x)]) (gw_pos _ x).le))
      have hEtWu_int : IntegrableOn (fun x => (√(Et x) * Wu t x) ^ 2 * gw at' x) (Ioi 0) := by
        have henv_eu : ∀ x ≥ (0 : ℝ), |√(Et x) * Wu t x| + |(0 : ℝ)| ≤
            (Real.exp at' * N.eval at' * Pt * Δt) * (1 + x) ^ 2 := by
          intro x hx; rw [abs_zero, add_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hEt_le : √(Et x) ≤ Real.exp at' := by
            have := Real.sqrt_le_sqrt (hEglob ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.1 x hx)
            rwa [← Real.exp_half, show 2 * at' / 2 = at' by ring] at this
          have hWu_le : |Wu t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2 :=
            (le_add_of_nonneg_right (abs_nonneg (Wv t x))).trans ((hBds t ht).2.1 x hx)
          exact (mul_le_mul hEt_le hWu_le (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
        exact (hEnv2 (by linarith only [hat50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
          ((Real.continuous_sqrt.comp hEt_c).measurable.mul hWu_t) measurable_const henv_eu).2.1
      have hstrip_sub : stripSet Pt K₁ ⊆ Icc (0 : ℝ) 2 := by
        intro x hx
        have hst := hst_small ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.1
        rw [hQst_eval, Real.rpow_neg hβt_pos.le, Real.rpow_one] at hst
        have hlogPt : Real.log Pt ≤ 3 * at' := by
          have h1 : Pt ≤ Real.exp (3 * at') := by
            have h2 := hsc_t.2.2.2.2.1
            have hβe : β t ≤ Real.exp at' := by rw [← Real.exp_log hβt_pos]; exact Real.exp_le_exp.mpr hsc_t.2.1
            have h2a : 2 * at' ≤ Real.exp (2 * at') := by linarith only [Real.add_one_le_exp (2 * at'), hat50]
            calc Pt ≤ 2 * β t * at' := h2
              _ = β t * (2 * at') := by ring
              _ ≤ Real.exp at' * Real.exp (2 * at') := mul_le_mul hβe h2a (by linarith only [hat50]) (Real.exp_pos _).le
              _ = Real.exp (3 * at') := by rw [← Real.exp_add]; congr 1; ring
          have := Real.log_le_log hPt_pos h1; rwa [Real.log_exp] at this
        have hnum : Pt * |x - 1| ≤ |innerC0| + 1 + 3 * K₁ * at' := by
          have h1 : |Pt * (x - 1)| ≤ |innerC0 + Pt * (x - 1)| + |innerC0| := by
            have := abs_sub (innerC0 + Pt * (x - 1)) innerC0
            simpa only [add_sub_cancel_left] using this
          rw [abs_mul, abs_of_pos hPt_pos] at h1
          have h2 : |innerC0 + Pt * (x - 1)| ≤ K₁ * Real.log Pt := hx.2
          have h3 : K₁ * Real.log Pt ≤ 3 * K₁ * at' := by nlinarith only [hlogPt, hK₁_pos]
          linarith only [h1, h2, h3]
        have hxm1 : |x - 1| ≤ 1 / 2 := by
          have hβP : (β t)⁻¹ ≥ Pt⁻¹ := inv_anti₀ hβt_pos hsc_t.2.2.2.2.2.1
          have h1 : |x - 1| ≤ (|innerC0| + 1 + 3 * K₁ * at') * Pt⁻¹ := by
            rw [← div_eq_mul_inv]; exact (le_div_iff₀' hPt_pos).mpr hnum
          have h2 : (|innerC0| + 1 + 3 * K₁ * at') * Pt⁻¹ ≤ (|innerC0| + 1 + 3 * K₁ * at') * (β t)⁻¹ :=
            mul_le_mul_of_nonneg_left hβP (by positivity)
          exact h1.trans (h2.trans hst)
        exact ⟨hx.1, by linarith only [(abs_le.mp hxm1).2]⟩
      have hWv_bdd : BddAbove ((fun x => |Wv t x|) '' stripSet Pt K₁) := by
        refine ⟨N.eval at' * Pt * Δt * (1 + 2) ^ 2, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hxm := hstrip_sub hx
        have h1 : |Wv t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2 :=
          (le_add_of_nonneg_left (abs_nonneg (Wu t x))).trans ((hBds t ht).2.1 x hxm.1)
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hxm.1]) (by linarith only [hxm.2]) 2)
          (by have := N.eval_nonneg (by linarith only [hat50]); positivity))
      obtain ⟨hHts_int, hHts_bd⟩ := hNear6 (β s) (β t) (hβ_all s hs).2.1 (hβ_all t ht).2.1
        (by rwa [abs_sub_comm]) (Wu t) (Wv t) hWu_t.aestronglyMeasurable hWv_t.aestronglyMeasurable
        hWv_bdd hEtWu_int hHalf_u hHalf_v
      -- Bound `reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) ≤ (1 + Cpr2) * N.eval at' * Δt`
      have hZ_bd : reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) ≤ (1 + Cpr2) * N.eval at' * Δt := by
        unfold reactBridgeZ
        have hst_le : sSup ((fun x => |Wv t x|) '' stripSet Pt K₁) ≤ stripSupFn Pt K₁ (Wu t) (Wv t) := by
          unfold stripSupFn
          by_cases hne : (stripSet Pt K₁).Nonempty
          · refine csSup_le (hne.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            have hbdd_max : BddAbove ((fun y => max |Wu t y| |Wv t y|) '' stripSet Pt K₁) := by
              refine ⟨N.eval at' * Pt * Δt * (1 + 2) ^ 2, ?_⟩
              rintro _ ⟨y, hy, rfl⟩
              have hym := hstrip_sub hy
              have h1 : max |Wu t y| |Wv t y| ≤ |Wu t y| + |Wv t y| :=
                max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
              exact h1.trans (((hBds t ht).2.1 y hym.1).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hym.1]) (by linarith only [hym.2]) 2)
                  (by have := N.eval_nonneg (by linarith only [hat50]); positivity)))
            exact (le_max_right |Wu t x| |Wv t x|).trans (le_csSup hbdd_max ⟨x, hx, rfl⟩)
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Set.image_empty, Real.sSup_empty]
        have hres_le : Pt ^ (-(1 : ℝ)) * √(xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2) ≤
            Cpr2 * (N.eval at' * Δt) := by
          have hIu_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Wu t x ^ 2 * gwHalf at' x :=
            setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gwHalf_pos at' x).le
          have hIv_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Wv t x ^ 2 * gwHalf at' x :=
            setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gwHalf_pos at' x).le
          have hsum_eq : xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2 =
              ∫ x in Ioi (0 : ℝ), (Wu t x ^ 2 + Wv t x ^ 2) * gw (at' / 2) x := by
            unfold xTildeNorm; rw [Real.sq_sqrt hIu_nn, Real.sq_sqrt hIv_nn, ← integral_add hHalf_u hHalf_v]
            exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
              simp only [gwHalf_eq_gw]; ring
          rw [hsum_eq, Real.rpow_neg hPt_pos.le, Real.rpow_one]
          rw [Real.rpow_one] at hHalf_bd
          have hmul := mul_le_mul_of_nonneg_left hHalf_bd (inv_pos.mpr hPt_pos).le
          have hrew : Pt⁻¹ * (Cpr2 * (N.eval at' * Δt) * Pt) = Cpr2 * (N.eval at' * Δt) := by
            rw [mul_comm Pt⁻¹, mul_assoc, mul_inv_cancel₀ hPt_pos.ne', mul_one]
          linarith only [hmul, hrew]
        have hmain := (hBds t ht).1
        linarith only [hst_le, hmain, hres_le]
      -- Bound `δ = |log βt - log βs|` and absorb `exp(N₁(as) * Ps * δ)` into `exp((cKer / 4) * as * |s - t|)`
      set δ := |Real.log (β t) - Real.log (β s)|
      have hδ_le : δ ≤ Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| := by
        have h1 := ((hLip ν hν).2 (β s) (β t) (hβ_all s hs).2.2.2.2.1 (hβ_all t ht).2.2.2.2.1).1
        have h2 : δ ≤ (10 / 19 : ℝ) * |at' - as| := by linarith only [h1]
        calc δ ≤ (10 / 19 : ℝ) * (Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) :=
              h2.trans (mul_le_mul_of_nonneg_left hdiff_le (by norm_num))
          _ = Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| := by dsimp only [Cδ]; ring
      have hexp_N1 : Real.exp (N₁.eval as * Ps * δ) ≤ Real.exp ((cKer / 4) * as * |s - t|) := by
        apply Real.exp_le_exp.mpr
        have h1 : N₁.eval as * Ps * δ ≤ Qexp.eval as * Ps ^ (1 - pExp ρ) * |s - t| := by
          rw [hQexp_eval]
          calc N₁.eval as * Ps * δ
              ≤ N₁.eval as * Ps * (Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) :=
                mul_le_mul_of_nonneg_left hδ_le (mul_nonneg (N₁.eval_nonneg has_pos.le) hPs_pos.le)
            _ = N₁.eval as * (Cδ * (1 + as) ^ kN) * (Ps * Ps ^ (-pExp ρ)) * |s - t| := by ring
            _ = N₁.eval as * (Cδ * (1 + as) ^ kN) * Ps ^ (1 - pExp ρ) * |s - t| := by rw [hP1p]
        have h2 : Qexp.eval as * Ps ^ (1 - pExp ρ) ≤ (cKer / 4) * as := by
          have hPβ : Ps ^ (1 - pExp ρ) ≤ (β s) ^ (-(pExp ρ - 1)) := by
            rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
            exact Real.rpow_le_rpow_of_nonpos hβs_pos hsc_s.2.2.2.2.2.1 (by linarith only [hp1])
          have hsm_e := hexp_small ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.2.1
          exact (mul_le_mul_of_nonneg_left hPβ (Qexp.eval_nonneg has_pos.le)).trans
            (hsm_e.trans (le_mul_of_one_le_right (by positivity) (by linarith only [has50])))
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      have hHts_final : xNorm as (fun x => (√(Es x))⁻¹ * rFn t x) ≤
          C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) * |s - t| *
            Real.exp ((cKer / 4) * as * |s - t|) := by
        have h1 : N₁.eval as * δ * Real.exp (N₁.eval as * Ps * δ) * reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) ≤
            N₁.eval as * (Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|) *
              ((1 + Cpr2) * (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) * (CΔ_near * (1 + as) ^ M₀.deg * Δs)) := by
          have hZ2 : reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) ≤
              (1 + Cpr2) * (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) * (CΔ_near * (1 + as) ^ M₀.deg * Δs) :=
            hZ_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hNt_le (by positivity)) hΔt_le hΔt_pos.le (by positivity))
          have hZ_nn : 0 ≤ reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) := by
            unfold reactBridgeZ
            have a1 : 0 ≤ sSup ((fun x => |Wv t x|) '' stripSet Pt K₁) :=
              Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _
            linarith only [a1, xNorm_nonneg at' (fun x => √(Et x) * Wu t x),
              mul_nonneg (Real.rpow_nonneg hPt_pos.le (-1 : ℝ)) (Real.sqrt_nonneg (xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2))]
          have p1 := mul_le_mul_of_nonneg_left hδ_le (N₁.eval_nonneg has_pos.le)
          have hN₁_nn := N₁.eval_nonneg has_pos.le
          have p2 := mul_le_mul p1 hexp_N1 (Real.exp_pos _).le (by positivity)
          exact mul_le_mul p2 hZ2 hZ_nn (by positivity)
        have hrew : N₁.eval as * (Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|) *
              ((1 + Cpr2) * (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) * (CΔ_near * (1 + as) ^ M₀.deg * Δs)) =
            C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) * |s - t| *
              Real.exp ((cKer / 4) * as * |s - t|) := by
          dsimp only [C3]; rw [pow_add, pow_add]; ring
        exact hHts_bd.trans (h1.trans_eq hrew)
      have hburn := hK_burn (s - t) (rFn t) hr_t.aestronglyMeasurable hHts_int
      have hsrc3_eq : src3 = (R10.toLpOU as (fun x => -(rFn t x : ℂ)),
          R10.toLpOU as (fun x => ((ν⁻¹ : ℝ) : ℂ) * (rFn t x : ℂ))) := by
        dsimp only [src3, d3U, d3V]
        exact Prod.ext
          (congrArg (R10.toLpOU as) (funext fun x => Complex.ofReal_neg (rFn t x)))
          (congrArg (R10.toLpOU as) (funext fun x => Complex.ofReal_mul ν⁻¹ (rFn t x)))
      have hexp_comb : Real.exp (σ * as * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|) ≤ Real.exp (cKer * as * |s - t|) := by
        dsimp only [σ]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
        linarith only [hnn]
      dsimp only [dom3]
      rw [hsrc3_eq]
      calc |s - t| ^ q * Real.exp (σ * as * |s - t|) *
            (Ss.augYNorm C.M (Ss.splitKernel (s - t)
              ((R10.toLpOU as (fun x => -(rFn t x : ℂ)),
                R10.toLpOU as (fun x => ((ν⁻¹ : ℝ) : ℂ) * (rFn t x : ℂ))), 0)) +
              ‖(Ss.splitKernel (s - t)
                ((R10.toLpOU as (fun x => -(rFn t x : ℂ)),
                  R10.toLpOU as (fun x => ((ν⁻¹ : ℝ) : ℂ) * (rFn t x : ℂ))), 0)).1‖)
          ≤ |s - t| ^ q * Real.exp (σ * as * |s - t|) *
              (Kburn (s - t) * (C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) * |s - t| *
                Real.exp ((cKer / 4) * as * |s - t|))) :=
            mul_le_mul_of_nonneg_left (hburn.trans (mul_le_mul_of_nonneg_left hHts_final (hK_nn (s - t)).2.2.1)) (by positivity)
        _ = C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) *
              (|s - t| ^ (q + 1) * (Real.exp (σ * as * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|)) * Kburn (s - t)) := by
            rw [pow_succ]; ring
        _ ≤ C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) *
              (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kburn (s - t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_comb
              (pow_nonneg (abs_nonneg _) (q + 1))) (hK_nn (s - t)).2.2.1)
              (by have := N₁.eval_nonneg has_pos.le; positivity)
    -- Combine Terms 1, 2, 3
    have hw_nn : 0 ≤ |s - t| ^ q * Real.exp (σ * as * |s - t|) := by positivity
    constructor
    · dsimp only [intY]
      have h1 := mul_le_mul_of_nonneg_left htriY hw_nn
      have h2 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) (src2, 0)) ≤ dom2 t :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hw_nn).trans hTerm2
      have h3 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) (src3, 0)) ≤ dom3 t :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hw_nn).trans hTerm3
      linarith only [h1, hTerm1.1, h2, h3]
    · dsimp only [intX]
      have h1 := mul_le_mul_of_nonneg_left htriX hw_nn
      have h2 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t) (src2, 0)).1‖ ≤ dom2 t :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (R10.y0C2Norm_nonneg _ _ _ _ _)) hw_nn).trans hTerm2
      have h3 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t) (src3, 0)).1‖ ≤ dom3 t :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (R10.y0C2Norm_nonneg _ _ _ _ _)) hw_nn).trans hTerm3
      linarith only [h1, hTerm1.2, h2, h3]
  -- Separated-pair bound (`1 < |at' - as|`) via `Kord` + `slowPath_far_absorption_const`
  have hfar_pt : ∀ t ∈ Icc s₀ s₁, 1 < |refA ν (β t) - as| → intY t + intX t ≤ domFar t := by
    intro t ht hsep
    have hWu_t : Measurable (Wu t) := hWu_m.comp (measurable_const.prodMk measurable_id)
    have hWv_t : Measurable (Wv t) := hWv_m.comp (measurable_const.prodMk measurable_id)
    have hDWu_t : Measurable (dilOp (Wu t)) := hDWu_m.comp (measurable_const.prodMk measurable_id)
    have hDWv_t : Measurable (dilOp (Wv t)) := hDWv_m.comp (measurable_const.prodMk measurable_id)
    have hEt_c : Continuous (profEvalE ν (β t)) := Real.continuous_exp.comp (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hEs_c : Continuous Es := Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hft_c : Continuous (profF ν (β t)) := (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hfs_c : Continuous fs := (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hr_t : Measurable (rFn t) :=
      ((hEt_c.sub hEs_c).measurable.mul hWu_t).add (((hEt_c.mul hft_c).sub (hEs_c.mul hfs_c)).measurable.mul hWv_t)
    have hdU_m : Measurable (dU t) := ((hDWu_t.const_mul _).add (hWu_t.const_mul _)).sub hr_t
    have hdV_m : Measurable (dV t) := (hDWv_t.const_mul _).add (hr_t.const_mul _)
    have hgl := hglob t ht
    have hord := hK_ord (s - t) (dU t) (dV t) hdU_m.aestronglyMeasurable hdV_m.aestronglyMeasurable hgl.2.2.2.1
    have hat50 : 50000 ≤ refA ν (β t) := (hS ν hν (β t) (hβ_all t ht).2.2.2.1).1
    have habs := hAbs_J hρ rfl hpath1 hs ht (by linarith only [has50]) (by linarith only [hat50]) hsep
    have hexp_split : Real.exp (σ * as * |s - t|) ≤
        Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
      dsimp only [σ]; linarith only [hnn]
    dsimp only [intY, intX, domFar]
    have hcomb : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t) +
        |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖ =
        |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖) := by ring
    rw [hcomb]
    calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
        ≤ |s - t| ^ q * (Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|))) *
            (Kord (s - t) * (Csep * (1 + max as (refA ν (β t))) ^ d_sep * Real.exp (D_sep * max as (refA ν (β t))) * Δs)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_split (pow_nonneg (abs_nonneg _) q))
            (hord.trans (mul_le_mul_of_nonneg_left hgl.2.2.2.2 (hK_nn (s - t)).2.2.2))
            (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _)) (by positivity)
      _ = Csep * Δs * (Real.exp (-(cKer / 2 * as * |s - t|)) * (1 + max as (refA ν (β t))) ^ d_sep *
            Real.exp (D_sep * max as (refA ν (β t)))) *
            (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
      _ ≤ Csep * Δs * (C_J * Ps ^ (-J_far)) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity))
            (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
      _ = Csep * C_J * Δs * Ps ^ (-J_far) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
  -- Integrability and final Bochner integral bounds
  have hdom1Y_int : Integrable dom1Y := ((hM_prepY (q + 1)).1.comp_sub_left s).const_mul _
  have hdom1X_int : Integrable dom1X := ((hM_prepX (q + 1)).1.comp_sub_left s).const_mul _
  have hdom2_int : Integrable dom2 := ((hM_ord (q + 1)).1.comp_sub_left s).const_mul _
  have hdom3_int : Integrable dom3 := ((hM_burn (q + 1)).1.comp_sub_left s).const_mul _
  have hdomF_int : Integrable domFar := ((hM_ord q).1.comp_sub_left s).const_mul _
  have hdom1Y_nn : ∀ t, 0 ≤ dom1Y t := fun t => mul_nonneg (by have := Nout17.eval_nonneg has_pos.le; positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).1)
  have hdom1X_nn : ∀ t, 0 ≤ dom1X t := fun t => mul_nonneg (by have := Nout17.eval_nonneg has_pos.le; positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).2.1)
  have hdom2_nn : ∀ t, 0 ≤ dom2 t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
  have hdom3_nn : ∀ t, 0 ≤ dom3 t := fun t => mul_nonneg (by have := N₁.eval_nonneg has_pos.le; positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.1)
  have hdomF_nn : ∀ t, 0 ≤ domFar t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
  have hintY_nn : ∀ t, 0 ≤ intY t := fun t => mul_nonneg (by positivity) (R10.y0C2Norm_nonneg _ _ _ _ _)
  have hintX_nn : ∀ t, 0 ≤ intX t := fun t => mul_nonneg (by positivity) (norm_nonneg _)
  have hintY_dom : ∀ t ∈ Icc s₀ s₁, intY t ≤ ((dom1Y t + dom2 t) + dom3 t) + domFar t := fun t ht => by
    rcases le_or_gt |refA ν (β t) - as| 1 with h | h
    · linarith only [(hnear_pt t ht h).1, hdomF_nn t]
    · linarith only [hfar_pt t ht h, hintX_nn t, hdom1Y_nn t, hdom2_nn t, hdom3_nn t]
  have hintX_dom : ∀ t ∈ Icc s₀ s₁, intX t ≤ ((dom1X t + dom2 t) + dom3 t) + domFar t := fun t ht => by
    rcases le_or_gt |refA ν (β t) - as| 1 with h | h
    · linarith only [(hnear_pt t ht h).2, hdomF_nn t]
    · linarith only [hfar_pt t ht h, hintY_nn t, hdom1X_nn t, hdom2_nn t, hdom3_nn t]
  have hdom12Y_int : Integrable (fun t => dom1Y t + dom2 t) := hdom1Y_int.add hdom2_int
  have hdom123Y_int : Integrable (fun t => (dom1Y t + dom2 t) + dom3 t) := hdom12Y_int.add hdom3_int
  have hdomY_int : Integrable (fun t => ((dom1Y t + dom2 t) + dom3 t) + domFar t) := hdom123Y_int.add hdomF_int
  have hdom12X_int : Integrable (fun t => dom1X t + dom2 t) := hdom1X_int.add hdom2_int
  have hdom123X_int : Integrable (fun t => (dom1X t + dom2 t) + dom3 t) := hdom12X_int.add hdom3_int
  have hdomX_int : Integrable (fun t => ((dom1X t + dom2 t) + dom3 t) + domFar t) := hdom123X_int.add hdomF_int
  have hintY_Icc : IntegrableOn intY (Icc s₀ s₁) :=
    hdomY_int.integrableOn.mono' hintY_m ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun t ht => by rw [Real.norm_of_nonneg (hintY_nn t)]; exact hintY_dom t ht))
  have hintX_Icc : IntegrableOn intX (Icc s₀ s₁) :=
    hdomX_int.integrableOn.mono' hintX_m ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun t ht => by rw [Real.norm_of_nonneg (hintX_nn t)]; exact hintX_dom t ht))
  -- Evaluate the 5 global dominant integrals
  have hI1Y : ∫ t, dom1Y t ≤ (P_t1.eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) := by
    dsimp only [dom1Y]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * KprepY T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_prepY (q + 1)).2
      (by have := Nout17.eval_nonneg has_pos.le; positivity : 0 ≤ C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ))
    have hPdiv : Ps ^ (1 - pExp ρ) / Ps = Ps ^ (-pExp ρ) := by
      rw [show (1 : ℝ) - pExp ρ = 1 + (-pExp ρ) by ring, Real.rpow_add hPs_pos, Real.rpow_one,
        mul_div_cancel_left₀ _ hPs_pos.ne']
    have hPt1_eq : P_t1.eval as = C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * (Nprep (q + 1)).eval as := by
      simp only [P_t1, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hPt1_eq]
    calc C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
          (∫ T, |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * KprepY T)
        ≤ C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
          ((Nprep (q + 1)).eval as / (Ps * as ^ (q + 1))) := h1
      _ = (C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * (Nprep (q + 1)).eval as * Δs / as ^ (q + 1)) *
          (Ps ^ (1 - pExp ρ) / Ps) := by ring
      _ = _ := by rw [hPdiv]
  have hI1X : ∫ t, dom1X t ≤ (P_t1.eval as * Δs / as ^ (q + 1)) * Ps ^ (1 - pExp ρ) := by
    dsimp only [dom1X]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * KprepX T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_prepX (q + 1)).2
      (by have := Nout17.eval_nonneg has_pos.le; positivity : 0 ≤ C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ))
    have hPt1_eq : P_t1.eval as = C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * (Nprep (q + 1)).eval as := by
      simp only [P_t1, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hPt1_eq]; linarith only [h1, show C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
      ((Nprep (q + 1)).eval as / as ^ (q + 1)) =
      (C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * (Nprep (q + 1)).eval as * Δs / as ^ (q + 1)) * Ps ^ (1 - pExp ρ) by ring]
  have hI2 : ∫ t, dom2 t ≤ (P_t2.eval as * Δs / as ^ (q + 1)) * (μs * Ps ^ (2 - pExp ρ)) := by
    dsimp only [dom2]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * Kord T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_ord (q + 1)).2
      (by positivity : 0 ≤ C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ))
    have hP2p : Ps ^ (1 - pExp ρ) * Ps = Ps ^ (2 - pExp ρ) := by
      rw [← Real.rpow_add_one hPs_pos.ne']; congr 1; ring
    have hPt2_eq : P_t2.eval as = C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * (Nord (q + 1)).eval as := by
      simp only [P_t2, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hPt2_eq]
    calc _ ≤ C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) *
          ((Nord (q + 1)).eval as * Ps / as ^ (q + 1)) := h1
      _ = (C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * (Nord (q + 1)).eval as * Δs / as ^ (q + 1)) *
          (μs * (Ps ^ (1 - pExp ρ) * Ps)) := by ring
      _ = _ := by rw [hP2p]
  have hI3 : ∫ t, dom3 t ≤ (P_t3.eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) := by
    dsimp only [dom3]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * Kburn T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_burn (q + 1)).2
      (by have := N₁.eval_nonneg has_pos.le; positivity : 0 ≤ C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ))
    have hPt3_eq : P_t3.eval as = C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * (Nburn (q + 1)).eval as := by
      simp only [P_t3, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hPt3_eq]; linarith only [h1, show C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) *
      ((Nburn (q + 1)).eval as / as ^ (q + 1)) =
      (C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * (Nburn (q + 1)).eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) by ring]
  have hIF : ∫ t, domFar t ≤ (P_far.eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) := by
    dsimp only [domFar]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_ord q).2 (by positivity : 0 ≤ Csep * C_J * Δs * Ps ^ (-J_far))
    have hPfar_eq : P_far.eval as = Csep * C_J * (Nord q).eval as := PosPoly.eval_smulPos _ _ _ _
    have hPmul : Ps ^ (-J_far) * Ps = Ps ^ (-pExp ρ) * Ps⁻¹ := by
      rw [← Real.rpow_add_one hPs_pos.ne', ← Real.rpow_neg_one Ps, ← Real.rpow_add hPs_pos]
      congr 1; dsimp only [J_far]; ring
    have hPinv : Ps⁻¹ ≤ as⁻¹ := inv_anti₀ has_pos hsc_s.2.2.2.2.2.2.1
    rw [hPfar_eq]
    calc _ ≤ Csep * C_J * Δs * Ps ^ (-J_far) * ((Nord q).eval as * Ps / as ^ q) := h1
      _ = Csep * C_J * (Nord q).eval as * Δs * (Ps ^ (-J_far) * Ps) / as ^ q := by ring
      _ = (Csep * C_J * (Nord q).eval as * Δs * Ps ^ (-pExp ρ) / as ^ q) * Ps⁻¹ := by rw [hPmul]; ring
      _ ≤ (Csep * C_J * (Nord q).eval as * Δs * Ps ^ (-pExp ρ) / as ^ q) * as⁻¹ :=
          mul_le_mul_of_nonneg_left hPinv (by have := (Nord q).eval_nonneg has_pos.le; positivity)
      _ = (Csep * C_J * (Nord q).eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) := by
          rw [pow_succ, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hNq_eq : Nq.eval as = P_t1.eval as + P_t2.eval as + P_t3.eval as + P_far.eval as := by
    simp only [Nq, PosPoly.eval_add]
  have hP_le1 : Ps ^ (-pExp ρ) ≤ Ps ^ (1 - pExp ρ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs8]) (by linarith)
  have hnn1 : 0 ≤ P_t1.eval as * Δs / as ^ (q + 1) := div_nonneg (mul_nonneg (P_t1.eval_nonneg has_pos.le) hΔs_pos.le) (by positivity)
  have hnn2 : 0 ≤ P_t2.eval as * Δs / as ^ (q + 1) := div_nonneg (mul_nonneg (P_t2.eval_nonneg has_pos.le) hΔs_pos.le) (by positivity)
  have hnn3 : 0 ≤ P_t3.eval as * Δs / as ^ (q + 1) := div_nonneg (mul_nonneg (P_t3.eval_nonneg has_pos.le) hΔs_pos.le) (by positivity)
  have hnnF : 0 ≤ P_far.eval as * Δs / as ^ (q + 1) := div_nonneg (mul_nonneg (P_far.eval_nonneg has_pos.le) hΔs_pos.le) (by positivity)
  refine ⟨hintY_Icc, hintX_Icc, ?_, ?_⟩
  · -- `(trajsourcev6:differenceY)`
    have h1 := setIntegral_mono_on hintY_Icc hdomY_int.integrableOn measurableSet_Icc hintY_dom
    have h2 := setIntegral_le_integral (s := Icc s₀ s₁) hdomY_int (ae_of_all _ fun t =>
      add_nonneg (add_nonneg (add_nonneg (hdom1Y_nn t) (hdom2_nn t)) (hdom3_nn t)) (hdomF_nn t))
    rw [integral_add hdom123Y_int hdomF_int, integral_add hdom12Y_int hdom3_int, integral_add hdom1Y_int hdom2_int] at h2
    rw [hNq_eq]
    have hP0 : 0 ≤ Ps ^ (-pExp ρ) := Real.rpow_nonneg hPs_pos.le _
    have hM0 : 0 ≤ μs * Ps ^ (2 - pExp ρ) := mul_nonneg hμs_pos.le (Real.rpow_nonneg hPs_pos.le _)
    have hrhs : ((P_t1.eval as + P_t2.eval as + P_t3.eval as + P_far.eval as) * Δs / as ^ (q + 1)) *
          (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) =
        (P_t1.eval as * Δs / as ^ (q + 1) + P_t2.eval as * Δs / as ^ (q + 1) +
          P_t3.eval as * Δs / as ^ (q + 1) + P_far.eval as * Δs / as ^ (q + 1)) *
          (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) := by ring
    rw [hrhs]
    nlinarith only [h1, h2, hI1Y, hI2, hI3, hIF, hnn1, hnn2, hnn3, hnnF, hP0, hM0]
  · -- `(trajsourcev6:differenceX)`
    have h1 := setIntegral_mono_on hintX_Icc hdomX_int.integrableOn measurableSet_Icc hintX_dom
    have h2 := setIntegral_le_integral (s := Icc s₀ s₁) hdomX_int (ae_of_all _ fun t =>
      add_nonneg (add_nonneg (add_nonneg (hdom1X_nn t) (hdom2_nn t)) (hdom3_nn t)) (hdomF_nn t))
    rw [integral_add hdom123X_int hdomF_int, integral_add hdom12X_int hdom3_int, integral_add hdom1X_int hdom2_int] at h2
    have hI3' : ∫ t, dom3 t ≤ (P_t3.eval as * Δs / as ^ (q + 1)) * Ps ^ (1 - pExp ρ) :=
      hI3.trans (mul_le_mul_of_nonneg_left hP_le1 hnn3)
    have hIF' : ∫ t, domFar t ≤ (P_far.eval as * Δs / as ^ (q + 1)) * Ps ^ (1 - pExp ρ) :=
      hIF.trans (mul_le_mul_of_nonneg_left hP_le1 hnnF)
    rw [hNq_eq]
    have hP0 : 0 ≤ Ps ^ (1 - pExp ρ) := Real.rpow_nonneg hPs_pos.le _
    have hM0 : 0 ≤ μs * Ps ^ (2 - pExp ρ) := mul_nonneg hμs_pos.le (Real.rpow_nonneg hPs_pos.le _)
    have hrhs : ((P_t1.eval as + P_t2.eval as + P_t3.eval as + P_far.eval as) * Δs / as ^ (q + 1)) *
          (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ)) =
        (P_t1.eval as * Δs / as ^ (q + 1) + P_t2.eval as * Δs / as ^ (q + 1) +
          P_t3.eval as * Δs / as ^ (q + 1) + P_far.eval as * Δs / as ^ (q + 1)) *
          (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ)) := by ring
    rw [hrhs]
    nlinarith only [h1, h2, hI1X, hI2, hI3', hIF', hnn1, hnn2, hnn3, hnnF, hP0, hM0]


/-- **Headline `#22 trajsourcev6:difference` for `Φ.PF`** from any uniform `KernelWindow wPin ε`. -/
theorem trajsourcev6_difference_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ε : ℝ} (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (ρ : ℕ) (C : CutsData) :
    trajsourcev6_difference_final_statement Φ.PF ρ C :=
  trajsourcev6_difference_final_of Φ.PF ρ C (hker.allpair hν C)

end ThermoBlowup.Dyn.Final.K
