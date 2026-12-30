/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 3a): Central Row Bounds Static Split & `C¹` Dual-Kernel Tail Bounds (`Need.central_row_bounds`, N9)

This file provides:
1. Literal split definitions `central_row_bounds_static` and `central_row_bounds_diff` of
   `Dyn.VIIA.Need.central_row_bounds`, together with the assembly lemma `central_row_bounds_of_parts`.
2. Unified hot `C¹` tail estimate `hot_row_c1_bound` for any real adjoint eigenrow (`RowODE` +
   `DirectHyp` + `RowGrowth`), proving `|u x| + |u' x| + |v x| + |v' x| ≤ N * (1 + x)^4` for all `x ≥ 4`
   via `actual_hot_package`, `actual_hot2` at `x = 3/2`, `actual_hot1` from `ξp = 3/2`, and Gaussian
   flux integration on `[x, ∞)`.
3. Full proof of `central_row_kernel_final` and `central_row_bounds_part13_final` (all static clauses
   of `Need.central_row_bounds Φ.PF` except the `sigmaDotFn` clause, which is proved in `FinS3b.lean`
   to keep peak RSS well below 5.5 GiB).
-/
import ThermoBlowup.FinS2b
import ThermoBlowup.DynVIIA8
import ThermoBlowup.ActualB29
import ThermoBlowup.ActualW12
import ThermoBlowup.AmpF0

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real ContDiff ComplexConjugate

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.PF
open ThermoBlowup.Dyn.Final

/-! ### Section 1: Literal Split Definitions & Assembly Lemma for `Need.central_row_bounds` (N9) -/

/-- **Static part of `Dyn.VIIA.Need.central_row_bounds` (N9, Track S deliverable S-c)**:
all clauses of `Need.central_row_bounds PF` except the two `DifferentiableAt` clauses in (1). -/
def central_row_bounds_static {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      (∀ i ∈ centralModes,
        |S.pinCoeff i| ≤ N.eval a / P ∧
        |S.eig i| ≤ N.eval a / P ∧
        ‖S.psi i‖ ≤ N.eval a ∧
        (∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ (N.eval a / P) * ‖h‖) ∧
        (∃ (ψu ψv : ℝ → ℝ),
          ContDiffOn ℝ 1 ψu (Ioi 0) ∧ ContDiffOn ℝ 1 ψv (Ioi 0) ∧
          (∀ (u v : ℝ → ℝ),
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
            S.psiFn i u v = ∫ x in Ioi (0 : ℝ), (ψu x * u x + ψv x * v x) * gw a x) ∧
          (∀ x ≥ 4, |ψu x| + |deriv ψu x| + |ψv x| + |deriv ψv x| ≤ N.eval a * (1 + x) ^ 4))) ∧
      (∀ (u v : ℝ → ℝ),
        MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
        |sigmaDotFn PF β u v| ≤ (N.eval a / P) * x2Norm a u v) ∧
      (x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ^ (3 / 2 : ℝ) ∧
        MemLp (fun x => (refFaDotU ν β x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (refFaDotV ν β x : ℂ)) 2 (ouMeasure a))

/-- **Differentiability part of `Dyn.VIIA.Need.central_row_bounds` (N9, Track M)**:
the two `DifferentiableAt` clauses in (1) of `Need.central_row_bounds PF`. -/
def central_row_bounds_diff {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ β₀ : ℝ, βmin ≤ β₀ ∧
    ∀ β (_hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      ∀ i ∈ centralModes,
        DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).pinCoeff i else 0) β ∧
        (∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i u v else 0) β)

/-- **Assembly lemma for `Dyn.VIIA.Need.central_row_bounds` (N9)**:
combines `central_row_bounds_static PF` (Track S) and `central_row_bounds_diff PF` (Track M). -/
theorem central_row_bounds_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin}
    (hS : central_row_bounds_static PF)
    (hM : central_row_bounds_diff PF) :
    Dyn.VIIA.Need.central_row_bounds PF := by
  obtain ⟨N, βS, hβS_min, hS_all⟩ := hS
  obtain ⟨βM, _, hM_all⟩ := hM
  refine ⟨N, max βS βM, hβS_min.trans (le_max_left _ _), fun β hβ hβmax => ?_⟩
  have hSβ := hS_all β hβ ((le_max_left _ _).trans hβmax)
  have hMβ := hM_all β hβ ((le_max_right _ _).trans hβmax)
  refine ⟨fun i hi => ?_, hSβ.2.1, hSβ.2.2⟩
  obtain ⟨hpin, heig, hpsi, hburn, hker⟩ := hSβ.1 i hi
  obtain ⟨hdp, hdψ⟩ := hMβ i hi
  exact ⟨hpin, heig, hpsi, hdp, hdψ, hburn, hker⟩

/-! ### Section 2: Gaussian Tail Flux Estimate and Unified Hot `C¹` Adjoint Row Bound -/

/-- For `a ≥ 100` and `x ≥ 4`, `∫_{t ∈ Ioi x} gw a t * (1 + t)^5 ≤ (2 / a) * (1 + x)^4 * gw a x`. -/
private lemma integral_gw_one_add_pow5_le {a x : ℝ} (ha : 100 ≤ a) (hx : 4 ≤ x) :
    IntegrableOn (fun t => gw a t * (1 + t) ^ 5) (Ioi x) ∧
    ∫ t in Ioi x, gw a t * (1 + t) ^ 5 ≤ (2 / a) * (1 + x) ^ 4 * gw a x := by
  have ha0 : 0 < a := by linarith only [ha]
  have hx0 : 0 < x := by linarith only [hx]
  let F : ℝ → ℝ := fun t => -(2 / a) * (1 + t) ^ 4 * gw a t
  let F' : ℝ → ℝ := fun t => gw a t * (1 + t) ^ 3 * (2 * t * (1 + t) - 8 / a)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have h1 : HasDerivAt (fun s => -(2 / a) * (1 + s) ^ 4) (-(2 / a) * (4 * (1 + t) ^ 3)) t := by
      have h1b : HasDerivAt (fun s : ℝ => (1 + s) ^ 4) (4 * (1 + t) ^ 3) t := by
        simpa using ((hasDerivAt_id t).const_add 1).fun_pow 4
      exact h1b.const_mul (-(2 / a))
    have h2 : HasDerivAt (gw a) (-(a * t) * gw a t) t := by
      have h2a : HasDerivAt (fun s : ℝ => -(a * s ^ 2) / 2) (-(a * t)) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul a
        refine (hp.neg.div_const 2).congr_deriv ?_; ring
      exact h2a.exp.congr_deriv (by unfold gw; ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']
    field_simp [ha0.ne']
    ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => (a / 2 * t) ^ 4 * Real.exp (-(a / 2 * t))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (tendsto_id.const_mul_atTop (by positivity))
    have h2 : Tendsto (fun t => (2 / a) * (2 ^ 4 * (2 / a) ^ 4) *
        ((a / 2 * t) ^ 4 * Real.exp (-(a / 2 * t)))) atTop (𝓝 0) := by
      simpa using h1.const_mul ((2 / a) * (2 ^ 4 * (2 / a) ^ 4))
    have h0 : Tendsto (fun t => -(2 / a * (2 ^ 4 * (2 / a) ^ 4) *
        ((a / 2 * t) ^ 4 * Real.exp (-(a / 2 * t))))) atTop (𝓝 0) := by
      simpa using h2.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith only [ht]
      have hg : gw a t ≤ Real.exp (-(a / 2 * t)) := by
        have ht2 : t ≤ t ^ 2 := by nlinarith only [ht]
        unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ht2, ha0])
      have h1t : (1 + t) ^ 4 ≤ (2 * t) ^ 4 := pow_le_pow_left₀ (by linarith only [ht]) (by linarith only [ht]) 4
      have hrew : (2 * t) ^ 4 = 2 ^ 4 * (2 / a) ^ 4 * (a / 2 * t) ^ 4 := by
        field_simp [ha0.ne']
      have hmul : (1 + t) ^ 4 * gw a t ≤ 2 ^ 4 * (2 / a) ^ 4 * ((a / 2 * t) ^ 4 * Real.exp (-(a / 2 * t))) := by
        calc (1 + t) ^ 4 * gw a t ≤ (2 * t) ^ 4 * Real.exp (-(a / 2 * t)) :=
              mul_le_mul h1t hg (gw_pos a t).le (by positivity)
          _ = 2 ^ 4 * (2 / a) ^ 4 * ((a / 2 * t) ^ 4 * Real.exp (-(a / 2 * t))) := by rw [hrew]; ring
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 / a)
      dsimp only [F]
      linarith only [hmul2]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [F]
      have hgw_pos := gw_pos a t
      have hnn : 0 ≤ (2 / a) * (1 + t) ^ 4 * gw a t := by positivity
      linarith only [hnn]
  have hge : ∀ t ∈ Ioi x, gw a t * (1 + t) ^ 5 ≤ F' t := fun t ht => by
    have ht4 : 4 ≤ t := hx.trans (le_of_lt ht)
    have h8a : 8 / a ≤ 1 := (div_le_one ha0).mpr (by linarith only [ha])
    have hquad : (1 + t) ^ 2 ≤ 2 * t * (1 + t) - 8 / a := by nlinarith only [ht4, h8a]
    have hgw_pos := gw_pos a t
    have hnn : 0 ≤ gw a t * (1 + t) ^ 3 := by positivity
    dsimp only [F']
    have h1 := mul_le_mul_of_nonneg_left hquad hnn
    calc gw a t * (1 + t) ^ 5 = gw a t * (1 + t) ^ 3 * (1 + t) ^ 2 := by ring
      _ ≤ gw a t * (1 + t) ^ 3 * (2 * t * (1 + t) - 8 / a) := h1
  have hF'_nn : ∀ t ∈ Ioi x, 0 ≤ F' t := fun t ht => by
    have hgw_pos := gw_pos a t
    have h1t : (0 : ℝ) ≤ 1 + t := by linarith only [hx, mem_Ioi.mp ht]
    exact le_trans (by positivity) (hge t ht)
  have hF'_int : IntegrableOn F' (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg (hF_deriv x).continuousAt.continuousWithinAt
      (fun t _ => hF_deriv t) (fun t ht => hF'_nn t ht) hF_tendsto
  have hF'_val : ∫ t in Ioi x, F' t = 0 - F x :=
    integral_Ioi_of_hasDerivAt_of_tendsto (hF_deriv x).continuousAt.continuousWithinAt
      (fun t _ => hF_deriv t) hF'_int hF_tendsto
  have hint : IntegrableOn (fun t => gw a t * (1 + t) ^ 5) (Ioi x) := by
    have hc : Continuous (fun t => gw a t * (1 + t) ^ 5) := (continuous_gw a).mul (by fun_prop)
    refine hF'_int.mono' hc.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hgw_pos := gw_pos a t
    have h1t : (0 : ℝ) ≤ 1 + t := by linarith only [hx, mem_Ioi.mp ht]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hge t ht
  refine ⟨hint, ?_⟩
  have hmono : ∫ t in Ioi x, gw a t * (1 + t) ^ 5 ≤ ∫ t in Ioi x, F' t :=
    setIntegral_mono_on hint hF'_int measurableSet_Ioi hge
  rw [hF'_val] at hmono
  dsimp only [F] at hmono
  linarith only [hmono]

/-- `exp (-(P / 160)) ≤ 1 / P ^ 2` for `P ≥ 10^8`. -/
private lemma exp_neg_div160_le_inv_sq {P : ℝ} (hP : 10 ^ 8 ≤ P) :
    Real.exp (-(P / 160)) ≤ 1 / P ^ 2 := by
  have hP0 : 0 < P := by linarith only [hP]
  have h1 : (P / 160) ^ 3 / 6 ≤ Real.exp (P / 160) := by
    have := Real.pow_div_factorial_le_exp (x := P / 160) (by positivity) 3
    simpa [Nat.factorial] using this
  have h2 : P ^ 2 ≤ (P / 160) ^ 3 / 6 := by
    have heq : (P / 160) ^ 3 / 6 = P ^ 2 * (P / 24576000) := by ring
    rw [heq]
    have hge : 1 ≤ P / 24576000 := by rw [le_div_iff₀ (by norm_num)]; linarith only [hP]
    nlinarith only [hge, sq_nonneg P]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (h2.trans h1)

set_option maxHeartbeats 1200000 in
/-- **Unified hot `C¹` bound for any real adjoint eigenrow on `x ≥ 4`**:
combines `actual_hot_package`, `actual_hot2` at `x = 3/2`, `actual_hot1` from `ξp = 3/2`,
and Gaussian flux integration on `[x, ∞)`. -/
private lemma hot_row_c1_bound
    {a ν lam μ P Cq S U0 Ap : ℝ} {E F f f' u u' v v' : ℝ → ℝ}
    (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (G : RowGrowth a ν u u' v v')
    (hS0 : 0 ≤ S) (hU0 : 0 ≤ U0) (hAp0 : 0 ≤ Ap)
    (hSv : ∀ t ≥ stripX P (100 * Real.log P), |v t| ≤ S * (1 + t))
    (hu_xp : |u (stripX P (100 * Real.log P))| ≤ U0)
    (hAp : |-u (stripX P (100 * Real.log P)) + ν⁻¹ * v (stripX P (100 * Real.log P))| ≤ Ap)
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * Real.exp (-((100 * Real.log P - 20) / 50)) ≤ 1 / 2)
    (hPa : 80 * a ≤ 3 * P)
    (hP8 : (10 : ℝ) ^ 8 ≤ P)
    (hlogP_small : 100 * Real.log P + 2 ≤ P / 4) :
    ∀ x ≥ 4,
      |u x| + |u' x| + |v x| + |v' x| ≤
        (10 ^ 9 * a ^ 2 * (S + U0 + Ap + 1)) * (1 + x) ^ 4 := by
  have ha400 : 400 ≤ a := H.ha
  have ha100 : 100 ≤ a := by linarith only [ha400]
  have ha1 : 1 ≤ a := by linarith only [ha400]
  have ha0 : 0 < a := by linarith only [ha400]
  have hν1 : 1 / 2 ≤ ν := H.hν1
  have hν2 : ν < 1 := H.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).mpr hν2
  have hL2 : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 two_pos).mpr (by linarith only [hν1])
  have hL0 : 0 < ν⁻¹ := by linarith only [hL1]
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  obtain ⟨hξp1, hξp2, hηξp⟩ := xi_plus_facts H
  set ξp := stripX P (100 * Real.log P)
  have hξp_le_54 : ξp ≤ 5 / 4 := by
    have hc := innerC0_bounds
    have hnum : 100 * Real.log P - innerC0 ≤ P / 4 := by linarith only [hlogP_small, hc.1]
    have hdiv : (100 * Real.log P - innerC0) / P ≤ 1 / 4 := by
      rw [div_le_iff₀ hP0]; linarith only [hnum]
    change 1 + (100 * Real.log P - innerC0) / P ≤ 5 / 4
    linarith only [hdiv]
  -- Step 1: Apply `actual_hot_package` on `[ξp, ∞)`
  set Ap0 := |-u ξp + ν⁻¹ * v ξp|
  have hAp0_le : Ap0 ≤ Ap := hAp
  have hAp0_nn : 0 ≤ Ap0 := abs_nonneg _
  set Φ := (Ap0 + 18 * ν⁻¹ * S) * (575 * ν * P * Real.exp (-((100 * Real.log P - 20) / 50))) +
      (Ap0 + 6 * ν⁻¹ * S) * Real.exp (-(P / 50)) / (2 * a)
  have hΦ_nn : 0 ≤ Φ := by positivity
  obtain ⟨hv'_hot, _, hu_hot⟩ := actual_hot_package R H G hS0 hSv rfl rfl
    hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall
  -- Bound `Φ ≤ 1000 * (Ap + 36 * S) / P`
  have hΦ_le : Φ ≤ 1000 * (Ap + 36 * S) := by
    have hexp1 : Real.exp (-((100 * Real.log P - 20) / 50)) = Real.exp (2 / 5) / P ^ 2 :=
      exp_cut50 hP0
    have he25 : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := exp_two_fifths_le
    have hρ_le : 575 * ν * P * Real.exp (-((100 * Real.log P - 20) / 50)) ≤ 1000 / P := by
      rw [hexp1]
      have h1 : 575 * ν * P * (Real.exp (2 / 5) / P ^ 2) = 575 * ν * Real.exp (2 / 5) / P := by
        field_simp [hP0.ne']
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      nlinarith only [hν2, hν0, he25]
    have hρ_le1 : 575 * ν * P * Real.exp (-((100 * Real.log P - 20) / 50)) ≤ 1 :=
      hρ_le.trans ((div_le_one hP0).mpr (by linarith only [hP8]))
    have hexp2 : Real.exp (-(P / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hP0])
    have h18 : 18 * ν⁻¹ * S ≤ 36 * S := by nlinarith only [hL2, hS0]
    have h6 : 6 * ν⁻¹ * S ≤ 36 * S := by nlinarith only [hL2, hS0]
    have ht1 : (Ap0 + 18 * ν⁻¹ * S) * (575 * ν * P * Real.exp (-((100 * Real.log P - 20) / 50))) ≤
        Ap + 36 * S :=
      (mul_le_mul_of_nonneg_left hρ_le1 (by positivity)).trans (by linarith only [hAp0_le, h18])
    have ht2 : (Ap0 + 6 * ν⁻¹ * S) * Real.exp (-(P / 50)) / (2 * a) ≤ Ap + 36 * S := by
      have hnum : (Ap0 + 6 * ν⁻¹ * S) * Real.exp (-(P / 50)) ≤ Ap + 36 * S :=
        (mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans (by linarith only [hAp0_le, h6])
      exact (div_le_self (by positivity) (by linarith only [ha1])).trans hnum
    dsimp only [Φ]; linarith only [ht1, ht2, hAp0, hS0]
  -- Define `Knum` so that `Kh = 1600 / P² * Knum`
  set Knum := (3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S + ν⁻¹ * (ν⁻¹ - 1) * a * Φ
  have hKnum_nn : 0 ≤ Knum := by
    have hLsub0 : 0 ≤ ν⁻¹ - 1 := by linarith only [hL1]
    positivity
  have hKnum_le : Knum ≤ 2000 * a ^ 2 * (Ap + 37 * S) := by
    have hLsub : ν⁻¹ - 1 ≤ 1 := by linarith only [hL2]
    have hLsub0 : 0 ≤ ν⁻¹ - 1 := by linarith only [hL1]
    have hc1 : 3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3 ≤ 7 := by nlinarith only [hL2, hLsub, hLsub0, hL0]
    have hc2 : ν⁻¹ * (ν⁻¹ - 1) ≤ 2 := by nlinarith only [hL2, hLsub, hLsub0, hL0]
    have h1 : (3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S ≤ 7 * a ^ 2 * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (sq_nonneg a)) hS0
    have h2 : ν⁻¹ * (ν⁻¹ - 1) * a * Φ ≤ 2 * a ^ 2 * (1000 * (Ap + 36 * S)) := by
      have ha_sq : a ≤ a ^ 2 := le_self_pow₀ ha1 (by norm_num)
      calc ν⁻¹ * (ν⁻¹ - 1) * a * Φ ≤ 2 * a * (1000 * (Ap + 36 * S)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc2 ha0.le) hΦ_le hΦ_nn (by positivity)
        _ ≤ 2 * a ^ 2 * (1000 * (Ap + 36 * S)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_sq zero_le_two) (by positivity)
    dsimp only [Knum]
    nlinarith only [h1, h2, sq_nonneg a, hS0, hAp0]
  -- Step 2: Apply `actual_hot2` on `[ξp, 2]` and evaluate at `x = 3/2`
  have hηξp_ge20 : 20 ≤ innerC0 + P * (ξp - 1) := by
    rw [hηξp]; have := one_le_log_of_large (by linarith only [hP8]); linarith only [this]
  have hfs_ξp : 23 * Real.exp (-((innerC0 + P * (ξp - 1) - 20) / 50)) ≤ 1 / 2 := by
    rw [hηξp]; exact hfsmall
  have hhot2 := actual_hot2 R H G hξp1 hξp2 hηξp_ge20 hS0 hΦ_nn hlam hμ1 hcond hcond3 hcond4
    hfs_ξp hPa hSv hv'_hot (3 / 2 : ℝ) ⟨by linarith only [hξp_le_54], by norm_num⟩
  have hς32_le : |-u (3 / 2) + ν⁻¹ * v (3 / 2)| ≤ (2 * Ap + 3 * 10 ^ 5 * Knum) / P ^ 2 := by
    have he1 : Real.exp (-(1 / 40 * P * (3 / 2 - ξp))) ≤ 1 / P ^ 2 := by
      refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_div160_le_inv_sq hP8)
      nlinarith only [hξp_le_54, hP0]
    have he2 : Real.exp (-(1 / 40 * P * (2 - 3 / 2))) ≤ 1 / P ^ 2 := by
      refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_div160_le_inv_sq hP8)
      nlinarith only [hP0]
    have hKeq : 4 / (1 / 400 * P ^ 2) * Knum = 1600 * Knum / P ^ 2 := by field_simp [hP0.ne']; ring
    rw [hKeq] at hhot2
    have ht1 : Ap0 * Real.exp (-(1 / 40 * P * (3 / 2 - ξp))) ≤ Ap / P ^ 2 := by
      calc Ap0 * Real.exp (-(1 / 40 * P * (3 / 2 - ξp))) ≤ Ap * (1 / P ^ 2) :=
            mul_le_mul hAp0_le he1 (Real.exp_pos _).le hAp0
        _ = Ap / P ^ 2 := by ring
    have ht2 : (Ap0 + 3 ^ 5 * (1600 * Knum / P ^ 2)) * Real.exp (-(1 / 40 * P * (2 - 3 / 2))) ≤
        (Ap + 1000 * Knum) / P ^ 2 := by
      have hP2_ge : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
      have h35 : 3 ^ 5 * (1600 * Knum / P ^ 2) ≤ 1000 * Knum := by
        have h1 : 1600 * Knum / P ^ 2 ≤ 1600 * Knum / 10 ^ 16 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hP8])
        linarith only [h1, hKnum_nn]
      calc (Ap0 + 3 ^ 5 * (1600 * Knum / P ^ 2)) * Real.exp (-(1 / 40 * P * (2 - 3 / 2)))
          ≤ (Ap + 1000 * Knum) * (1 / P ^ 2) :=
            mul_le_mul (by linarith only [hAp0_le, h35]) he2 (Real.exp_pos _).le (by positivity)
        _ = (Ap + 1000 * Knum) / P ^ 2 := by ring
    have ht3 : 1600 * Knum / P ^ 2 * (1 + 3 / 2 : ℝ) ^ 5 ≤ 160000 * Knum / P ^ 2 := by
      have h5 : (1 + 3 / 2 : ℝ) ^ 5 ≤ 100 := by norm_num
      have hnn : 0 ≤ 1600 * Knum / P ^ 2 := by positivity
      calc 1600 * Knum / P ^ 2 * (1 + 3 / 2 : ℝ) ^ 5 ≤ 1600 * Knum / P ^ 2 * 100 :=
            mul_le_mul_of_nonneg_left h5 hnn
        _ = 160000 * Knum / P ^ 2 := by ring
    have hsum : Ap / P ^ 2 + (Ap + 1000 * Knum) / P ^ 2 + 160000 * Knum / P ^ 2 ≤
        (2 * Ap + 3 * 10 ^ 5 * Knum) / P ^ 2 := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hKnum_nn]) (sq_nonneg P)
    linarith only [hhot2, ht1, ht2, ht3, hsum]
  -- Step 3: Apply `actual_hot1` starting from `ξp' = 3 / 2` to get `|ς(t)| ≤ (M_ς / P²) (1 + t)^5` for `t ≥ 3/2`
  have hc := innerC0_bounds
  have h32_Z : 20 ≤ innerC0 + P * (3 / 2 - 1) := by linarith only [hc.1, hP8]
  have h32_fs : 23 * Real.exp (-((innerC0 + P * (3 / 2 - 1) - 20) / 50)) ≤ 1 / 2 := by
    have h1 : innerC0 + P * (ξp - 1) ≤ innerC0 + P * (3 / 2 - 1) := by
      nlinarith only [hξp_le_54, hP0]
    have h2 : Real.exp (-((innerC0 + P * (3 / 2 - 1) - 20) / 50)) ≤
        Real.exp (-((innerC0 + P * (ξp - 1) - 20) / 50)) :=
      Real.exp_le_exp.mpr (by linarith only [h1])
    have h3 : 23 * Real.exp (-((innerC0 + P * (3 / 2 - 1) - 20) / 50)) ≤
        23 * Real.exp (-((innerC0 + P * (ξp - 1) - 20) / 50)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    exact h3.trans hfs_ξp
  have hhot1_32 := actual_hot1 R H G (ξp := 3 / 2) (by norm_num) h32_Z hS0 hΦ_nn hlam hμ1
    hcond hcond3 hcond4 h32_fs (fun t ht => hSv t (by linarith only [hξp_le_54, ht]))
    (fun t ht => hv'_hot t (by linarith only [hξp_le_54, ht]))
  set M_ς : ℝ := 2 * Ap + 301600 * Knum
  have hM_ς_nn : 0 ≤ M_ς := by positivity
  have hς_ge32 : ∀ t ≥ (3 / 2 : ℝ), |-u t + ν⁻¹ * v t| ≤ (M_ς / P ^ 2) * (1 + t) ^ 5 := by
    intro t ht
    have h1 := hhot1_32 t ht
    have hKeq : 4 / (1 / 400 * P ^ 2) * Knum = 1600 * Knum / P ^ 2 := by field_simp [hP0.ne']; ring
    rw [hKeq] at h1
    have h1t5 : 1 ≤ (1 + t) ^ 5 := one_le_pow₀ (by linarith only [ht])
    have h2 : (2 * Ap + 3 * 10 ^ 5 * Knum) / P ^ 2 ≤
        (2 * Ap + 3 * 10 ^ 5 * Knum) / P ^ 2 * (1 + t) ^ 5 :=
      le_mul_of_one_le_right (by positivity) h1t5
    have h3 : (2 * Ap + 3 * 10 ^ 5 * Knum) / P ^ 2 * (1 + t) ^ 5 + 1600 * Knum / P ^ 2 * (1 + t) ^ 5 =
        (M_ς / P ^ 2) * (1 + t) ^ 5 := by dsimp only [M_ς]; ring
    linarith only [h1, hς32_le, h2, h3]
  -- Step 4: For `t ≥ 4`, bound the flux integrand `|L(λ - μ) u t - L E t ς t| ≤ M_rhs * (1 + t)^5`
  have hu_ge4 : ∀ t ≥ (4 : ℝ), |u t| ≤ U0 + 4 * S * (1 + t) := fun t ht => by
    have h1 := hu_hot t (by linarith only [hξp_le_54, ht])
    have h2 : 2 * ν⁻¹ * S * (1 + t) ≤ 4 * S * (1 + t) := by
      have : 2 * ν⁻¹ * S ≤ 4 * S := by nlinarith only [hL2, hS0]
      exact mul_le_mul_of_nonneg_right this (by linarith only [ht])
    linarith only [h1, hu_xp, h2]
  set M_rhs : ℝ := 2 * (a / 16 + 1) * (U0 + 4 * S) + M_ς
  have hM_rhs_nn : 0 ≤ M_rhs := by positivity
  have hrhs_bd : ∀ t ≥ (4 : ℝ),
      |ν⁻¹ * (lam - μ) * u t - ν⁻¹ * E t * (-u t + ν⁻¹ * v t)| ≤ M_rhs * (1 + t) ^ 5 := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith only [ht]
    have h1t1 : 1 ≤ 1 + t := by linarith only [ht]
    have h1t5 : (1 + t) ≤ (1 + t) ^ 5 := le_self_pow₀ h1t1 (by norm_num)
    have h1_le_1t5 : 1 ≤ (1 + t) ^ 5 := one_le_pow₀ h1t1
    have hE_le : E t ≤ P ^ 2 / 2 := by
      have h := (H.hE t ht0).2
      have : ν * P ^ 2 / 2 ≤ P ^ 2 / 2 := by nlinarith only [hν2, sq_nonneg P]
      linarith only [h, this]
    have hE0 : 0 ≤ E t := (H.hE t ht0).1
    have hlam_μ : |lam - μ| ≤ a / 16 + 1 := by
      have := abs_sub lam μ; rw [abs_of_nonneg hμ0] at this; linarith only [this, hlam, hμ1]
    have hu_t : |u t| ≤ (U0 + 4 * S) * (1 + t) ^ 5 := by
      have h1 := hu_ge4 t ht
      have hU : U0 ≤ U0 * (1 + t) ^ 5 := le_mul_of_one_le_right hU0 h1_le_1t5
      have h4S : 4 * S * (1 + t) ≤ 4 * S * (1 + t) ^ 5 := mul_le_mul_of_nonneg_left h1t5 (by positivity)
      linarith only [h1, hU, h4S]
    have ht1 : |ν⁻¹ * (lam - μ) * u t| ≤ 2 * (a / 16 + 1) * (U0 + 4 * S) * (1 + t) ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_pos hL0]
      calc ν⁻¹ * |lam - μ| * |u t| ≤ 2 * (a / 16 + 1) * ((U0 + 4 * S) * (1 + t) ^ 5) :=
            mul_le_mul (mul_le_mul hL2 hlam_μ (abs_nonneg _) zero_le_two) hu_t (abs_nonneg _) (by positivity)
        _ = 2 * (a / 16 + 1) * (U0 + 4 * S) * (1 + t) ^ 5 := by ring
    have ht2 : |ν⁻¹ * E t * (-u t + ν⁻¹ * v t)| ≤ M_ς * (1 + t) ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_pos hL0, abs_of_nonneg hE0]
      have hςt := hς_ge32 t (by linarith only [ht])
      calc ν⁻¹ * E t * |-u t + ν⁻¹ * v t|
          ≤ 2 * (P ^ 2 / 2) * ((M_ς / P ^ 2) * (1 + t) ^ 5) :=
            mul_le_mul (mul_le_mul hL2 hE_le hE0 zero_le_two) hςt (abs_nonneg _) (by positivity)
        _ = M_ς * (1 + t) ^ 5 := by field_simp [hP0.ne']
    calc |ν⁻¹ * (lam - μ) * u t - ν⁻¹ * E t * (-u t + ν⁻¹ * v t)|
        ≤ |ν⁻¹ * (lam - μ) * u t| + |ν⁻¹ * E t * (-u t + ν⁻¹ * v t)| := abs_sub _ _
      _ ≤ 2 * (a / 16 + 1) * (U0 + 4 * S) * (1 + t) ^ 5 + M_ς * (1 + t) ^ 5 := add_le_add ht1 ht2
      _ = M_rhs * (1 + t) ^ 5 := by dsimp only [M_rhs]; ring
  -- Step 5: Integrate flux `(gw a t * (u' t + a (ν⁻¹ - 1) t u t))'` from `x ≥ 4` to `∞`
  intro x hx
  have hx0 : 0 < x := by linarith only [hx]
  let J : ℝ → ℝ := fun t => gw a t * (u' t + a * (ν⁻¹ - 1) * t * u t)
  let J' : ℝ → ℝ := fun t => gw a t * (ν⁻¹ * (lam - μ) * u t - ν⁻¹ * E t * (-u t + ν⁻¹ * v t))
  have hJ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt J (J' t) t := fun t ht => by
    have hgw_d : HasDerivAt (gw a) (-(a * t) * gw a t) t := by
      have h2a : HasDerivAt (fun s : ℝ => -(a * s ^ 2) / 2) (-(a * t)) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul a
        refine (hp.neg.div_const 2).congr_deriv ?_; ring
      exact h2a.exp.congr_deriv (by unfold gw; ring)
    have htu : HasDerivAt (fun s => a * (ν⁻¹ - 1) * s * u s)
        (a * (ν⁻¹ - 1) * u t + a * (ν⁻¹ - 1) * t * u' t) t := by
      have h1 : HasDerivAt (fun s => a * (ν⁻¹ - 1) * s) (a * (ν⁻¹ - 1)) t := by
        simpa using (hasDerivAt_id t).const_mul (a * (ν⁻¹ - 1))
      exact (h1.mul (R.du t ht)).congr_deriv (by ring)
    have hbr := (R.du' t ht).fun_add htu
    refine (hgw_d.mul hbr).congr_deriv ?_
    dsimp only [J']
    field_simp [hν0.ne']
    ring
  obtain ⟨hI5, hI5_le⟩ := integral_gw_one_add_pow5_le ha100 hx
  have hJ'_int : IntegrableOn J' (Ioi x) := by
    have hsub : Ioi x ⊆ Ici (0 : ℝ) := fun t ht => le_of_lt (hx0.trans ht)
    have hc : ContinuousOn J' (Ioi x) := by
      dsimp only [J']
      refine (continuous_gw a).continuousOn.mul ?_
      exact (continuousOn_const.mul (R.cu.mono hsub)).sub
        ((continuousOn_const.mul (H.hEc.mono hsub)).mul
          ((R.cu.mono hsub).neg.add (continuousOn_const.mul (R.cv.mono hsub))))
    refine (hI5.const_mul M_rhs).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [J']
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a t)]
    have hb := hrhs_bd t (hx.trans (le_of_lt ht))
    calc gw a t * |ν⁻¹ * (lam - μ) * u t - ν⁻¹ * E t * (-u t + ν⁻¹ * v t)|
        ≤ gw a t * (M_rhs * (1 + t) ^ 5) := mul_le_mul_of_nonneg_left hb (gw_pos a t).le
      _ = M_rhs * (gw a t * (1 + t) ^ 5) := by ring
  have hJ_int_eq : ∫ t in Ioi x, J' t = 0 - J x :=
    integral_Ioi_of_hasDerivAt_of_tendsto
      (hJ_deriv x hx0).continuousAt.continuousWithinAt
      (fun t ht => hJ_deriv t (hx0.trans ht))
      hJ'_int G.limu
  have hJ_abs : |J x| ≤ (2 * M_rhs / a) * (1 + x) ^ 4 * gw a x := by
    have h1 : |J x| = |∫ t in Ioi x, J' t| := by rw [hJ_int_eq, zero_sub, abs_neg]
    rw [h1]
    have h2 : |∫ t in Ioi x, J' t| ≤ ∫ t in Ioi x, |J' t| := abs_integral_le_integral_abs
    have h3 : ∫ t in Ioi x, |J' t| ≤ ∫ t in Ioi x, M_rhs * (gw a t * (1 + t) ^ 5) := by
      refine setIntegral_mono_on hJ'_int.abs (hI5.const_mul M_rhs) measurableSet_Ioi fun t ht => ?_
      dsimp only [J']
      rw [abs_mul, abs_of_pos (gw_pos a t)]
      calc gw a t * |ν⁻¹ * (lam - μ) * u t - ν⁻¹ * E t * (-u t + ν⁻¹ * v t)|
          ≤ gw a t * (M_rhs * (1 + t) ^ 5) := mul_le_mul_of_nonneg_left (hrhs_bd t (hx.trans (le_of_lt ht))) (gw_pos a t).le
        _ = M_rhs * (gw a t * (1 + t) ^ 5) := by ring
    rw [integral_const_mul] at h3
    calc |∫ t in Ioi x, J' t| ≤ M_rhs * ∫ t in Ioi x, gw a t * (1 + t) ^ 5 := h2.trans h3
      _ ≤ M_rhs * ((2 / a) * (1 + x) ^ 4 * gw a x) := mul_le_mul_of_nonneg_left hI5_le hM_rhs_nn
      _ = (2 * M_rhs / a) * (1 + x) ^ 4 * gw a x := by ring
  have hu'_flux : |u' x + a * (ν⁻¹ - 1) * x * u x| ≤ (2 * M_rhs / a) * (1 + x) ^ 4 := by
    have hgx := gw_pos a x
    have h1 : gw a x * |u' x + a * (ν⁻¹ - 1) * x * u x| ≤ gw a x * ((2 * M_rhs / a) * (1 + x) ^ 4) := by
      have heq : |J x| = gw a x * |u' x + a * (ν⁻¹ - 1) * x * u x| := by
        dsimp only [J]; rw [abs_mul, abs_of_pos hgx]
      linarith only [hJ_abs, heq]
    exact le_of_mul_le_mul_left h1 hgx
  -- Step 6: Combine `|u x|`, `|u' x|`, `|v x|`, `|v' x|`
  have h1x1 : 1 ≤ 1 + x := by linarith only [hx]
  have h1x_le4 : 1 + x ≤ (1 + x) ^ 4 := le_self_pow₀ h1x1 (by norm_num)
  have h1_le4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ h1x1
  have h1x2_le4 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x1 (by norm_num)
  have hu_x : |u x| ≤ (U0 + 4 * S) * (1 + x) ^ 4 := by
    have h1 := hu_ge4 x hx
    have h2 : U0 ≤ U0 * (1 + x) ^ 4 := le_mul_of_one_le_right hU0 h1_le4
    have h3 : 4 * S * (1 + x) ≤ 4 * S * (1 + x) ^ 4 := mul_le_mul_of_nonneg_left h1x_le4 (by positivity)
    linarith only [h1, h2, h3]
  have hv_x : |v x| ≤ S * (1 + x) ^ 4 :=
    (hSv x (by linarith only [hξp_le_54, hx])).trans (mul_le_mul_of_nonneg_left h1x_le4 hS0)
  have hv'_x : |v' x| ≤ (S + 1000 * (Ap + 36 * S)) * (1 + x) ^ 4 := by
    have h1 := hv'_hot x (by linarith only [hξp_le_54, hx])
    have h3lam : 3 * |lam| * S / a ≤ S := by
      rw [div_le_iff₀ ha0]; nlinarith only [hlam, hS0, ha0]
    have h2 : 3 * |lam| * S / a + Φ ≤ S + 1000 * (Ap + 36 * S) := by linarith only [h3lam, hΦ_le]
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) h1_le4)
  have hu'_x : |u' x| ≤ (2 * M_rhs / a + a * (U0 + 4 * S)) * (1 + x) ^ 4 := by
    have hsub : |u' x| ≤ |u' x + a * (ν⁻¹ - 1) * x * u x| + |a * (ν⁻¹ - 1) * x * u x| := by
      have := abs_sub (u' x + a * (ν⁻¹ - 1) * x * u x) (a * (ν⁻¹ - 1) * x * u x)
      simpa only [add_sub_cancel_right] using this
    have hterm : |a * (ν⁻¹ - 1) * x * u x| ≤ a * (U0 + 4 * S) * (1 + x) ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos (by linarith only [hL1] : 0 < ν⁻¹ - 1),
        abs_of_pos hx0]
      have hLsub : ν⁻¹ - 1 ≤ 1 := by linarith only [hL2]
      have hx1x : x ≤ 1 + x := by linarith only [hx]
      have hu1 : |u x| ≤ (U0 + 4 * S) * (1 + x) := by
        have h1 := hu_ge4 x hx
        have hU : U0 ≤ U0 * (1 + x) := le_mul_of_one_le_right hU0 h1x1
        linarith only [h1, hU]
      calc a * (ν⁻¹ - 1) * x * |u x| ≤ a * 1 * (1 + x) * ((U0 + 4 * S) * (1 + x)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hLsub ha0.le) hx1x hx0.le (by positivity))
              hu1 (abs_nonneg _) (by positivity)
        _ = a * (U0 + 4 * S) * (1 + x) ^ 2 := by ring
        _ ≤ a * (U0 + 4 * S) * (1 + x) ^ 4 := mul_le_mul_of_nonneg_left h1x2_le4 (by positivity)
    linarith only [hsub, hu'_flux, hterm]
  -- Simplify numeric coefficient: `2 * M_rhs / a + (a + 1) * (U0 + 4 S) + S + S + 1000*(Ap + 36 S) ≤ 10^8 * a^2 * (S + U0 + Ap + 1)`
  have hM_ς_le : M_ς ≤ 2 * Ap + 301600 * (2000 * a ^ 2 * (Ap + 37 * S)) := by
    dsimp only [M_ς]; linarith only [hKnum_le]
  have h2Mrhs_a : 2 * M_rhs / a ≤ 4 * (U0 + 4 * S) + 2 * M_ς / a := by
    have h1 : 2 * (2 * (a / 16 + 1) * (U0 + 4 * S)) / a ≤ 4 * (U0 + 4 * S) := by
      rw [div_le_iff₀ ha0]; nlinarith only [ha100, hU0, hS0]
    dsimp only [M_rhs]; rw [mul_add, add_div]; linarith only [h1]
  have h2Mς_a : 2 * M_ς / a ≤ 5 * 10 ^ 8 * a ^ 2 * (S + U0 + Ap + 1) := by
    have h1 : 2 * M_ς ≤ 2 * (2 * Ap + 301600 * (2000 * a ^ 2 * (Ap + 37 * S))) := by linarith only [hM_ς_le]
    have ha_a2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
    have h2 : 2 * M_ς / a ≤ 2 * M_ς / 100 := div_le_div_of_nonneg_left (by positivity) (by norm_num) ha100
    have h3 : 2 * (2 * Ap + 301600 * (2000 * a ^ 2 * (Ap + 37 * S))) / 100 ≤
        5 * 10 ^ 8 * a ^ 2 * (S + U0 + Ap + 1) := by
      have hAp_a2 : Ap ≤ a ^ 2 * Ap := le_mul_of_one_le_left hAp0 ha_a2
      nlinarith only [hAp_a2, hS0, hU0, hAp0, sq_nonneg a]
    linarith only [h1, h2, h3]
  have htot_coef : (U0 + 4 * S) + (2 * M_rhs / a + a * (U0 + 4 * S)) + S + (S + 1000 * (Ap + 36 * S)) ≤
      10 ^ 9 * a ^ 2 * (S + U0 + Ap + 1) := by
    have ha_sq : a ≤ a ^ 2 := le_self_pow₀ ha1 (by norm_num)
    have h1_sq : 1 ≤ a ^ 2 := one_le_pow₀ ha1
    nlinarith only [h2Mrhs_a, h2Mς_a, ha_sq, h1_sq, hS0, hU0, hAp0]
  have hsum4 : |u x| + |u' x| + |v x| + |v' x| ≤
      ((U0 + 4 * S) + (2 * M_rhs / a + a * (U0 + 4 * S)) + S + (S + 1000 * (Ap + 36 * S))) *
        (1 + x) ^ 4 := by
    linarith only [hu_x, hu'_x, hv_x, hv'_x]
  exact hsum4.trans (mul_le_mul_of_nonneg_right htot_coef (by positivity))

/-! ### Section 3: Integral Representation of `S.psiFn` from Real Riesz Densities -/

/-- If `ψ g = inner ℂ wu g.1 + inner ℂ wv g.2` with real `wu, wv : ouDomain ha`, then for any
real `u, v ∈ L²(ouMeasure a)` and real scalar `s`,
`(s * ψ (toLpOU a u, toLpOU a v)).re = ∫ x in Ioi 0, ((s * ψu x) * u x + (s * ψv x) * v x) * gw a x`. -/
private lemma psi_re_eq_integral_of_real_rep {a : ℝ} (ha : 0 < a)
    {ψ : H2Space a →L[ℂ] ℂ} {wu wv : ouDomain ha}
    (hrep : ∀ g : H2Space a, ψ g = inner ℂ (wu : HSpace a) g.1 + inner ℂ (wv : HSpace a) g.2)
    (hwu : star (wu : HSpace a) = wu) (hwv : star (wv : HSpace a) = wv)
    (s : ℝ) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    (((s : ℂ) * ψ (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).re) =
      ∫ x in Ioi (0 : ℝ),
        ((s * (ouRep ha (wu : HSpace a) x).re) * u x +
         (s * (ouRep ha (wv : HSpace a) x).re) * v x) * gw a x := by
  have hsingle : ∀ (w : ouDomain ha) (hw : star (w : HSpace a) = w) (g : ℝ → ℝ)
      (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)),
      IntegrableOn (fun x => ((ouRep ha (w : HSpace a) x).re * g x) * gw a x) (Ioi 0) ∧
      (inner ℂ (w : HSpace a) (R10.toLpOU a (fun x => (g x : ℂ)))).re =
        ∫ x in Ioi (0 : ℝ), ((ouRep ha (w : HSpace a) x).re * g x) * gw a x := by
    intro w hw g hg
    have hint_ou : Integrable (fun x => inner ℂ ((w : HSpace a) x) ((R10.toLpOU a (fun x => (g x : ℂ))) x))
        (ouMeasure a) := L2.integrable_inner (w : HSpace a) (R10.toLpOU a (fun x => (g x : ℂ)))
    have hae_eq : (fun x => inner ℂ ((w : HSpace a) x) ((R10.toLpOU a (fun x => (g x : ℂ))) x)) =ᵐ[ouMeasure a]
        fun x => (((ouRep ha (w : HSpace a) x).re * g x : ℝ) : ℂ) := by
      have hg_ae : ((R10.toLpOU a (fun x => (g x : ℂ)) : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
          fun x => (g x : ℂ) := by
        rw [R10.toLpOU_eq_of_memLp hg]; exact hg.coeFn_toLp
      filter_upwards [real_rep ha w hw, hg_ae] with x h1 h2
      rw [h1, h2]
      simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
    have hint_real_ou : Integrable (fun x => (ouRep ha (w : HSpace a) x).re * g x) (ouMeasure a) := by
      have h1 := Complex.reCLM.integrable_comp (hint_ou.congr hae_eq)
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h1
    have hint_Ioi : IntegrableOn (fun x => ((ouRep ha (w : HSpace a) x).re * g x) * gw a x) (Ioi 0) := by
      have h1 := integrableOn_ouW_mul ha hint_real_ou
      refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only; rw [ouW_eq_gw]; ring
    refine ⟨hint_Ioi, ?_⟩
    rw [L2.inner_def, integral_congr_ae hae_eq]
    have hre : (∫ x, (((ouRep ha (w : HSpace a) x).re * g x : ℝ) : ℂ) ∂(ouMeasure a)).re =
        ∫ x, (ouRep ha (w : HSpace a) x).re * g x ∂(ouMeasure a) := by
      have hof : (∫ x, (((ouRep ha (w : HSpace a) x).re * g x : ℝ) : ℂ) ∂(ouMeasure a)) =
          ((∫ x, (ouRep ha (w : HSpace a) x).re * g x ∂(ouMeasure a) : ℝ) : ℂ) := by
        simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_real_ou
      rw [hof, Complex.ofReal_re]
    rw [hre, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [ouW_eq_gw]; ring
  obtain ⟨hiu, hequ⟩ := hsingle wu hwu u hu
  obtain ⟨hiv, heqv⟩ := hsingle wv hwv v hv
  rw [hrep, Complex.re_ofReal_mul, Complex.add_re, hequ, heqv, ← integral_add hiu hiv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring

/-- Real `ContDiffOn ℝ 1` on `Ioi 0` from `HasDerivAt` and `ContinuousOn` derivative. -/
private lemma contDiffOn_one_Ioi_of_hasDerivAt {g g' : ℝ → ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt g (g' x) x) (hc' : ContinuousOn g' (Ici 0)) :
    ContDiffOn ℝ 1 g (Ioi 0) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  refine (hc'.mono Ioi_subset_Ici_self).congr fun x hx => ?_
  rw [derivWithin_of_isOpen isOpen_Ioi hx, (hd x hx).deriv]

/-! ### Section 4: `C¹` Dual Kernel & Static Part (1)+(3) of `Need.central_row_bounds` for `Φ.PF` -/

set_option maxHeartbeats 2000000 in
/-- **Central `C¹` dual kernel + `x ≥ 4` quartic tail bound for `Φ.PF`**. -/
theorem central_row_kernel_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let S := Φ.PF.five β hβ
        ∀ i ∈ centralModes,
          ∃ (ψu ψv : ℝ → ℝ),
            ContDiffOn ℝ 1 ψu (Ioi 0) ∧ ContDiffOn ℝ 1 ψv (Ioi 0) ∧
            (∀ (u v : ℝ → ℝ),
              MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
              MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
              S.psiFn i u v = ∫ x in Ioi (0 : ℝ), (ψu x * u x + ψv x * v x) * gw a x) ∧
            (∀ x ≥ 4, |ψu x| + |deriv ψu x| + |ψv x| + |deriv ψv x| ≤ N.eval a * (1 + x) ^ 4) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  -- (1) Shared `DirectHyp`, `strip_variation`, weak & amp row families
  obtain ⟨Cq, hCq, β_dh, hdh⟩ := directHyp_family canonColdFamily
  obtain ⟨Kw, hKw, _, Kn_w, _, kn_w, β_wk, hwk⟩ :=
    weak_row_family_hyp_sharp hν1 hν2 (N₀ := pocketN0) le_rfl hCq
  obtain ⟨β_wg, hwg⟩ := weakRowGrowth_of_data canonColdFamily (N₀ := pocketN0) hν1 hν2
  obtain ⟨KA, KN, _, _, _, hKA0, hKN0, _, _, _, β_ov, hov⟩ :=
    amp_overlap_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
  obtain ⟨β_ag, hag⟩ := rowGrowth_of_data canonColdFamily (N₀ := pocketN0) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  -- (2) Spectral identification (`CentralCol.central_rows_family` + `named.central` + `cold_facts`)
  obtain ⟨_, _, _, β_cr, hcr⟩ := CentralCol.central_rows_family hν1 hν2 Φ.isNamed.named.central
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨_, _, β_eig, _, heig_c⟩ := Φ.isNamed.named.central.eig
  obtain ⟨β_asA, hasA⟩ := Metric.tendsto_atTop.mp Φ.isNamed.named.central.asympA ν⁻¹ (inv_pos.mpr hν0)
  -- (3) Asymptotic thresholds for `FinHyp`, `nu_conditions`, `100 log P + 2 ≤ P / 4`, `80 a ≤ 3 P`, `6 μ P ≤ 1`
  obtain ⟨a₀_a, ha₀_a⟩ := Filter.eventually_atTop.mp
    ((eventually_poly_le_exp (10 ^ 40 * (1 + KA) * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      (eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num)))
  obtain ⟨β_A, hAβ⟩ := Filter.eventually_atTop.mp
    ((famA_tendsto_atTop canonColdFamily hνI).eventually_ge_atTop
      (max a₀_a (max 400 (2 + 400 / (ν⁻¹ - 1)))))
  have hL_mu_pos : 0 < 1 / ν - 1 := by
    have : 1 < 1 / ν := by rw [one_div]; exact Φ.hL1
    linarith only [this]
  obtain ⟨L_mu, hL_mu⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (10 ^ 5 * Real.exp 7) (1 / ν - 1) 3 hL_mu_pos)
  -- Single dominating polynomial for BOTH weak and amp rows on `x ≥ 4`
  obtain ⟨C_R, hC_R_def⟩ : ∃ x : ℝ, x = 10 ^ 14 * (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + Ksv) := ⟨_, rfl⟩
  have hC_R1 : 1 ≤ C_R := by
    have h1 : 1 ≤ 1 + KA := by linarith only [hKA0]
    have h2 : 1 ≤ (1 + KN) ^ 2 := one_le_pow₀ (by linarith only [hKN0])
    have h3 : 1 ≤ 1 + Cq := by linarith only [hCq]
    have h4 : 1 ≤ 1 + Ksv := by linarith only [hKsv0]
    have h12 := one_le_mul_of_one_le_of_one_le h1 h2
    have h123 := one_le_mul_of_one_le_of_one_le h12 h3
    have h1234 := one_le_mul_of_one_le_of_one_le h123 h4
    rw [hC_R_def]; nlinarith only [h1234]
  have hC_R0 : 0 ≤ C_R := by linarith only [hC_R1]
  obtain ⟨C_tot, hC_tot_def⟩ : ∃ x : ℝ,
      x = 10 ^ 9 * (max (9 * |Kn_w| + 10) (10 ^ 11 * C_R ^ 4 + 10)) := ⟨_, rfl⟩
  obtain ⟨D_tot, hD_tot_def⟩ : ∃ k : ℕ, k = max (kn_w + 2) 270 := ⟨_, rfl⟩
  have hC_tot_pos : 0 < C_tot := by
    have : (10 : ℝ) ≤ max (9 * |Kn_w| + 10) (10 ^ 11 * C_R ^ 4 + 10) := by
      have := abs_nonneg Kn_w; exact le_trans (by linarith only [this]) (le_max_left _ _)
    rw [hC_tot_def]; linarith only [this]
  let N : PosPoly := (PosPoly.const C_tot hC_tot_pos).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow D_tot)
  -- Choose `β₀`
  let β₀ : ℝ := max (max (max Φ.β₁ β_dh) (max β_wk β_wg))
    (max (max (max β_ov β_ag) (max β_cr β_cf)) (max (max β_eig β_asA) (max β_A (Real.exp L_mu))))
  refine ⟨N, β₀, (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)), fun β hβ hβ0 => ?_⟩
  have hβ_dh : β_dh ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ0
  have hβ_wk : β_wk ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ0
  have hβ_wg : β_wg ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ0
  have hβ_ov : β_ov ≤ β := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_ag : β_ag ≤ β := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_cr : β_cr ≤ β := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_cf : β_cf ≤ β := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_eig : β_eig ≤ β := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_asA : β_asA ≤ β := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_A : β_A ≤ β := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_Lmu : Real.exp L_mu ≤ β := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ0
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hCF := hcf β hβ_cf ν hνI
  have ha5 : (50000 : ℝ) ≤ a := hCF.ha
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hA1 : 1 ≤ a + 1 := by linarith only [ha5]
  have hA0 : 0 ≤ a + 1 := by linarith only [hA1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hμ0 : 0 < μ := hCF.hmu
  have hAa : max a₀_a (max 400 (2 + 400 / (ν⁻¹ - 1))) ≤ a := hAβ β hβ_A
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans hAa)
  have ha₀_a_le : a₀_a ≤ a := (le_max_left _ _).trans hAa
  obtain ⟨e1, e2⟩ := ha₀_a a ha₀_a_le
  -- Unpack `DirectHyp`, weak row, and amplitude row
  obtain ⟨Pd, Hdir⟩ := hdh β hβ_dh ν hν1 hν2
  obtain ⟨hPbig, hPD⟩ := fin_thresholds Hdir.hPa.1 e1 e2
  obtain ⟨ha_w, Pr_w, lamS_w, φs, ψs, wus, wvs, Dw, hψs_bd, hlamS_neg, hwk_Pd⟩ := hwk β hβ_wk
  obtain ⟨hlamS32, _, _, _, hstrip_w, hhot_w⟩ := hwk_Pd Pd Hdir
  have Gw := hwg β hβ_wg ha_w Pr_w lamS_w φs ψs wus wvs Dw
  obtain ⟨ha_a, Pr_a, lamA_a, φa, ψa, wua, wva, Da, honly_a, _, _, hψa_bd, hlamA_K, _, _, _, _, _, _, _, _, _, _⟩ :=
    hov β hβ_ov
  have Ga := hag β hβ_ag ha_a Pr_a lamA_a φa ψa wua wva Da
  -- Operator congruences
  have hLin_w : D.linOp = coupledLin ha_w hν1 hν2.le Pr_w.Vm Pr_w.Bm
      (Pr_w.Cm hν0) (Pr_w.Rm hν0) :=
    CentralCol.linOp_eq_of_profile hν1 hν2 hν0 ha_w Pr_w Dw.hPE Dw.hPμ Dw.hPF D
  have hLin_a : D.linOp = coupledLin ha_a hν1 hν2.le Pr_a.Vm Pr_a.Bm
      (Pr_a.Cm hν0) (Pr_a.Rm hν0) :=
    CentralCol.linOp_eq_of_profile hν1 hν2 hν0 ha_a Pr_a Da.hPE Da.hPμ Da.hPF D
  -- Identify `lamS_w = Φ.lam .weak β` and `lamA_a = Φ.lam .amp β`
  obtain ⟨_, hlamS_nam_neg, hlamA_nam_pos, _, hlamA_nam_ub, _⟩ := heig_c β hβ_eig
  have hlamS_eq : lamS_w = Φ.lam .weak β := by
    have hφs_ne : (φs.1 : H2Space a) ≠ 0 := by
      intro h0; have hφn := Dw.hφn; rw [h0, norm_zero] at hφn; norm_num at hφn
    have heig : D.linOp φs = (lamS_w : ℂ) • (φs.1 : H2Space a) := by rw [hLin_w]; exact Dw.hφe
    have hlamS32' : |lamS_w| ≤ a / 32 := hlamS32
    have hre : -(a / 32) ≤ (lamS_w : ℂ).re := by
      rw [Complex.ofReal_re]; linarith only [(abs_le.mp hlamS32').1]
    obtain ⟨i, hi⟩ := S.hspec_only φs (lamS_w : ℂ) hφs_ne heig hre
    have heq : lamS_w = S.eig i := Complex.ofReal_injective hi
    have hSeig : ∀ j, S.eig j = Φ.lam j β := fun j => Φ.isNamed.eig_eq β hβ j
    cases i with
    | weak => rw [heq, hSeig]
    | amp => rw [hSeig] at heq; linarith only [hlamS_neg, hlamA_nam_pos, heq]
    | frame1 => linarith only [hlamS_neg, S.heig_pos .frame1 (by simp [unstableModes]), heq]
    | frame2 => linarith only [hlamS_neg, S.heig_pos .frame2 (by simp [unstableModes]), heq]
    | fast => linarith only [hlamS_neg, S.heig_pos .fast (by simp [unstableModes]), heq]
  have hlamA_eq : lamA_a = Φ.lam .amp β := by
    have hφA_ne : (S.phi .amp : H2Space a) ≠ 0 := by
      intro h0
      have h1 := S.hnorm_amp
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl, Complex.zero_re] at h1
      norm_num at h1
    have heig : coupledOp ha_a hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0) (S.phi .amp) =
        (S.eig .amp : ℂ) • (S.phi .amp : H2Space a) := by
      change coupledLin ha_a hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0) (S.phi .amp) = _
      rw [← hLin_a]; exact S.hphi_eig .amp
    have hnorm_lt : ‖(S.eig .amp : ℂ)‖ < 2 * a * pocketN0 / kumG (a / 2) := by
      have hkum_pos : 0 < kumG (a / 2) := kumG_pos (half_pos ha0)
      have hkum_hi : kumG (a / 2) ≤ 2 * P :=
        (KummerFrame.kumG_le_two_exp (half_pos ha0).le).trans
          (mul_le_mul_of_nonneg_left hCF.hexpP zero_le_two)
      have hA_eq : S.eig .amp = Φ.lam .amp β := Φ.isNamed.eig_eq β hβ .amp
      have hA_bd : |S.eig .amp| ≤ 3 * μ := by
        have hdist := hasA β hβ_asA
        rw [Real.dist_eq, abs_lt] at hdist
        have hdiv : Φ.lam .amp β / μ ≤ 2 * ν⁻¹ := by linarith only [hdist.2]
        have hinv : ν⁻¹ ≤ 3 / 2 := by
          have h23 : (2 : ℝ) / 3 < ν := Φ.two_thirds_lt
          rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [h23]
        have hle3 : Φ.lam .amp β / μ ≤ 3 := by linarith only [hdiv, hinv]
        rw [hA_eq, abs_of_pos hlamA_nam_pos]
        exact (div_le_iff₀ hμ0).mp hle3
      have hlog_ge : L_mu ≤ Real.log β :=
        (Real.le_log_iff_exp_le (by linarith only [hCF.hβ])).mpr hβ_Lmu
      have hmuP_small : 6 * (μ * P) ≤ 1 := by
        have h1 : μ * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := hCF.hmuP
        have halog : a ≤ 3 * Real.log β := hCF.halog
        have halog1 : a ≤ 3 * (Real.log β + 1) := by linarith only [halog]
        have ha3 : a ^ 3 ≤ 27 * (Real.log β + 1) ^ 3 := by
          calc a ^ 3 ≤ (3 * (Real.log β + 1)) ^ 3 := pow_le_pow_left₀ ha0.le halog1 3
            _ = 27 * (Real.log β + 1) ^ 3 := by ring
        have hexp_le := hL_mu (Real.log β) hlog_ge
        have hβpow : β ^ (1 - 1 / ν) = (Real.exp ((1 / ν - 1) * Real.log β))⁻¹ := by
          rw [Real.rpow_def_of_pos (by linarith only [hCF.hβ]), ← Real.exp_neg]; congr 1; ring
        have hprod : 6 * (16 * Real.exp 7 * a ^ 3) ≤ Real.exp ((1 / ν - 1) * Real.log β) := by
          have hlog0 : 0 ≤ Real.log β + 1 := by linarith only [hCF.hlogβ]
          have h1' : 6 * (16 * Real.exp 7 * a ^ 3) ≤ 6 * (16 * Real.exp 7 * (27 * (Real.log β + 1) ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha3 (by positivity)) (by norm_num)
          have h2' : 6 * (16 * Real.exp 7 * (27 * (Real.log β + 1) ^ 3)) ≤
              10 ^ 5 * Real.exp 7 * (Real.log β + 1) ^ 3 := by
            have hnn : 0 ≤ Real.exp 7 * (Real.log β + 1) ^ 3 := by positivity
            nlinarith only [hnn]
          exact h1'.trans (h2'.trans hexp_le)
        calc 6 * (μ * P)
            ≤ 6 * (16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν)) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 6 * (16 * Real.exp 7 * a ^ 3) * (Real.exp ((1 / ν - 1) * Real.log β))⁻¹ := by
              rw [hβpow]; ring
          _ ≤ Real.exp ((1 / ν - 1) * Real.log β) * (Real.exp ((1 / ν - 1) * Real.log β))⁻¹ :=
              mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
      rw [Complex.norm_real, Real.norm_eq_abs, lt_div_iff₀ hkum_pos]
      have h4 : (4 : ℝ) ≤ pocketN0 := four_le_pocketN0
      calc |S.eig .amp| * kumG (a / 2) ≤ (3 * μ) * (2 * P) :=
            mul_le_mul hA_bd hkum_hi hkum_pos.le (by positivity)
        _ = 6 * (μ * P) := by ring
        _ ≤ 1 := hmuP_small
        _ < 2 * a * pocketN0 := by nlinarith only [ha5, h4]
    have hEqR : S.eig .amp = lamA_a := Complex.ofReal_injective (honly_a (S.phi .amp) (S.eig .amp : ℂ) hφA_ne heig hnorm_lt)
    rw [← hEqR, Φ.isNamed.eig_eq β hβ .amp]
  -- Identify `S.psi .weak = (sw : ℂ) • ψs` (`sw = ±1`) and `S.psi .amp = ψa` via `CentralPair`
  have hCP : CentralCol.CentralPair D (Φ.lam .weak β) (Φ.lam .amp β) φs φa ψs ψa := {
    eigS := by rw [hLin_w, ← hlamS_eq]; exact Dw.hφe
    eigA := by rw [hLin_a, ← hlamA_eq]; exact Da.hφe
    normS := Dw.hφn
    normA := Da.hφ0
    rowS := fun u => by rw [hLin_w, ← hlamS_eq]; exact Dw.hψe u
    rowA := fun u => by rw [hLin_a, ← hlamA_eq]; exact Da.hψe u
    SS := Dw.hψ1
    AA := Da.hψ1 }
  obtain ⟨_, _, hCR_all⟩ := hcr β hβ_cr D
  obtain ⟨hRS_riesz, hRA_riesz, _, _, _, _⟩ := hCR_all φs φa ψs ψa hCP
  have hS_eig_w : S.eig .weak = Φ.lam .weak β := Φ.isNamed.eig_eq β hβ .weak
  have hS_eig_a : S.eig .amp = Φ.lam .amp β := Φ.isNamed.eig_eq β hβ .amp
  have hrank_w : Module.finrank ℂ (LinearMap.range
      (rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) : H2Space a →ₗ[ℂ] H2Space a)) = 1 :=
    finrank_range_rank_one_riesz _ _ _ (S.hpsi_riesz .weak) (by simpa using S.hbiorth .weak .weak)
  have hrank_a : Module.finrank ℂ (LinearMap.range
      (rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) : H2Space a →ₗ[ℂ] H2Space a)) = 1 :=
    finrank_range_rank_one_riesz _ _ _ (S.hpsi_riesz .amp) (by simpa using S.hbiorth .amp .amp)
  have hriesz_w : ∀ g : H2Space a, S.psi .weak g • (S.phi .weak : H2Space a) = ψs g • (φs.1 : H2Space a) := fun g => by
    have h1 := hRS_riesz (S.eig .weak : ℂ) (S.rad .weak) (S.hrad_pos .weak) (S.hcirc .weak)
      (by rw [hS_eig_w, dist_self]; exact S.hrad_pos .weak) hrank_w g
    rwa [S.hpsi_riesz .weak g] at h1
  have hsw_ex : ∃ sw : ℝ, (sw = 1 ∨ sw = -1) ∧ ∀ g : H2Space a, S.psi .weak g = (sw : ℂ) * ψs g := by
    have hφ_eq : (S.phi .weak : H2Space a) = ψs (S.phi .weak : H2Space a) • (φs.1 : H2Space a) := by
      have h := hriesz_w (S.phi .weak : H2Space a)
      have hb : S.psi .weak (S.phi .weak : H2Space a) = 1 := by simpa using S.hbiorth .weak .weak
      rwa [hb, one_smul] at h
    let c : ℂ := ψs (S.phi .weak : H2Space a)
    have hφn : ‖(φs.1 : H2Space a)‖ = 1 := Dw.hφn
    have hc_norm : ‖c‖ = 1 := by
      have h1 : ‖(S.phi .weak : H2Space a)‖ = ‖c • (φs.1 : H2Space a)‖ := congrArg norm hφ_eq
      rw [S.hnorm_weak, norm_smul, hφn, mul_one] at h1
      exact h1.symm
    have hstar_φw : star (S.phi .weak : H2Space a) = (S.phi .weak : H2Space a) := by
      have hfd1 := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .weak).2).1⟩
      have hfd2 := mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .weak).2).2⟩
      have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
        (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
      refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
      · filter_upwards [Lp.coeFn_star (S.phi .weak : H2Space a).1, (ouRep_spec D.ha hfd1).2.1,
          hae_pos] with x h1 h2 hx
        change ((star (S.phi .weak : H2Space a).1 : HSpace a) : ℝ → ℂ) x = _
        rw [h1, Pi.star_apply, h2, Complex.star_def, Complex.conj_eq_iff_im.mpr (S.hphi_real .weak x hx.le).1]
      · filter_upwards [Lp.coeFn_star (S.phi .weak : H2Space a).2, (ouRep_spec D.ha hfd2).2.1,
          hae_pos] with x h1 h2 hx
        change ((star (S.phi .weak : H2Space a).2 : HSpace a) : ℝ → ℂ) x = _
        rw [h1, Pi.star_apply, h2, Complex.star_def, Complex.conj_eq_iff_im.mpr (S.hphi_real .weak x hx.le).2]
    have hc_conj : conj c = c := by
      have h : ψs (star (S.phi .weak : H2Space a)) = conj c :=
        Dw.hreal (S.phi .weak : H2Space a)
      have hs' : star (S.phi .weak : H2Space a) = (S.phi .weak : H2Space a) := hstar_φw
      have h' : ψs (S.phi .weak : H2Space a) = conj c := by
        calc ψs (S.phi .weak : H2Space a) = ψs (star (S.phi .weak : H2Space a)) := congrArg ψs hs'.symm
          _ = conj c := h
      exact h'.symm
    have hc_im : c.im = 0 := by
      have := congrArg Complex.im hc_conj; simp only [Complex.conj_im] at this; linarith
    have hc_sq : c.re ^ 2 = 1 := by
      have h1 : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hc_norm, hc_im] at h1; linarith
    refine ⟨c.re, sq_eq_one_iff.mp hc_sq, fun g => ?_⟩
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hc_im
    have hφ_eq' : (S.phi .weak : H2Space a) = c • (φs.1 : H2Space a) := hφ_eq
    have hφs_ne : (φs.1 : H2Space a) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hφn; norm_num at hφn
    have hmul : S.psi .weak g * c = ψs g := by
      have h2 : (S.psi .weak g * c) • (φs.1 : H2Space a) = ψs g • (φs.1 : H2Space a) := by
        rw [mul_smul]
        exact (congrArg (S.psi .weak g • ·) hφ_eq'.symm).trans (hriesz_w g)
      exact smul_left_injective ℂ hφs_ne h2
    have hcsqC : (c.re : ℂ) * (c.re : ℂ) = 1 := by norm_cast; rw [← sq, hc_sq]
    calc S.psi .weak g = (S.psi .weak g * (c.re : ℂ)) * (c.re : ℂ) := by rw [mul_assoc, hcsqC, mul_one]
      _ = ψs g * (c.re : ℂ) := by rw [← hc_eq, hmul]
      _ = (c.re : ℂ) * ψs g := mul_comm _ _
  obtain ⟨sw, hsw_pm, hpsi_weak_eq⟩ := hsw_ex
  have hsw_abs : |sw| = 1 := by rcases hsw_pm with rfl | rfl <;> norm_num
  have hpsi_amp_eq : ∀ g : H2Space a, S.psi .amp g = ψa g := fun g => by
    have h1 := hRA_riesz (S.eig .amp : ℂ) (S.rad .amp) (S.hrad_pos .amp) (S.hcirc .amp)
      (by rw [hS_eig_a, dist_self]; exact S.hrad_pos .amp) hrank_a g
    rw [S.hpsi_riesz .amp g] at h1
    have hpfS := R10.pairFormDomain.of_ouDomain (S.phi .amp).2
    have hpfa := R10.pairFormDomain.of_ouDomain φa.2
    have h2 := congrArg (fun U : H2Space a => ouRep D.ha U.1 0) h1
    have hS0 : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
      Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
    have hφa0 : ouRep D.ha (φa.1 : H2Space a).1 0 = 1 := Da.hφ0
    have hL := ouRep_smul_of_mem D.ha (S.psi .amp g) hpfS.1 (hpfS.smul (S.psi .amp g)).1 le_rfl
    have hR := ouRep_smul_of_mem D.ha (ψa g) hpfa.1 (hpfa.smul (ψa g)).1 le_rfl
    rw [Prod.smul_fst, Prod.smul_fst] at h2
    calc S.psi .amp g = S.psi .amp g * ouRep D.ha (S.phi .amp : H2Space a).1 0 := by rw [hS0, mul_one]
      _ = ouRep D.ha (S.psi .amp g • (S.phi .amp : H2Space a).1) 0 := hL.symm
      _ = ouRep D.ha (ψa g • (φa.1 : H2Space a).1) 0 := h2
      _ = ψa g * ouRep D.ha (φa.1 : H2Space a).1 0 := hR
      _ = ψa g := by rw [hφa0, mul_one]
  -- Common `FinHyp` & `nu_conditions` & `Pd` thresholds
  have hFH_a : FinHyp a ν μ Pd Cq Ksv KA KN lamA_a ‖ψa‖ := {
    ha := Hdir.ha, hν1 := hν1, hν2 := hν2, hPa := Hdir.hPa, hm1 := Hdir.hm1, hμ := Hdir.hμ,
    hCq := hCq.le, hK := hKsv0, hKA := hKA0, hKN := hKN0,
    hlam := hlamA_K, hNp0 := norm_nonneg _, hNp := hψa_bd, hPbig := hPbig, hPD := hPD }
  have hreg := hFH_a.regime
  obtain ⟨hC₀μ, hlam1, hlama, hℓ, _⟩ := hFH_a.misc
  obtain ⟨hα₁, hα23, hθ, hθv, hc, hCV, has, hP5, hPa_le, hfsmall, _⟩ :=
    coef_conditions hreg hFH_a.hK hFH_a.hCq hlam1 hFH_a.hPD
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ :=
    nu_conditions hFH_a.hν1 hFH_a.hν2 hFH_a.ha haν hFH_a.μ0.le hFH_a.μ1
  have hPd8 : (10 : ℝ) ^ 8 ≤ Pd := by linarith only [hFH_a.P1]
  have hlogPd_small : 100 * Real.log Pd + 2 ≤ Pd / 4 := by
    have hlog := hreg.hlog
    have hPA := hreg.hPA
    have h1 : (a + 1) ≤ (a + 1) ^ 12 := le_self_pow₀ hA1 (by norm_num)
    nlinarith only [hlog, hPA, h1, ha5]
  -- Dispatch `i ∈ centralModes`
  dsimp only
  intro i hi
  simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · -- Case 1: `i = .weak`
    let u0 : ℝ → ℝ := fun x => (ouRep ha_w (↑wus) x).re
    let u0' : ℝ → ℝ := fun x => (ouRepD ha_w (↑wus) x).re
    let v0 : ℝ → ℝ := fun x => (ouRep ha_w (↑wvs) x).re
    let v0' : ℝ → ℝ := fun x => (ouRepD ha_w (↑wvs) x).re
    let ψu : ℝ → ℝ := fun x => sw * u0 x
    let ψv : ℝ → ℝ := fun x => sw * v0 x
    have Rw : RowODE a ν lamS_w μ
        (profE canonK canonK' β ν (mZero canonK canonK' β ν))
        (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
        u0 u0' v0 v0' := by
      have R0 := weakRowODE_of_data Dw
      have hPF' : Pr_w.F = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := funext Dw.hPF
      rw [Dw.hPE, Dw.hPμ, hPF'] at R0
      exact R0
    refine ⟨ψu, ψv, ?_, ?_, ?_, ?_⟩
    · exact contDiffOn_const.mul (contDiffOn_one_Ioi_of_hasDerivAt Rw.du Rw.cu')
    · exact contDiffOn_const.mul (contDiffOn_one_Ioi_of_hasDerivAt Rw.dv Rw.cv')
    · intro u v hu hv
      change (S.psi .weak (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).re = _
      rw [hpsi_weak_eq]
      exact psi_re_eq_integral_of_real_rep ha_w Dw.hrep Dw.hwu Dw.hwv sw hu hv
    · intro x hx
      have hSw : 0 ≤ Kn_w * (a + 1) ^ kn_w := by
        have h1 := (hhot_w (stripX Pd (100 * Real.log Pd)) le_rfl).1
        have hpos : 0 < 1 + stripX Pd (100 * Real.log Pd) := by linarith only [(xi_plus_facts Hdir).1]
        have hnn : 0 ≤ Kn_w * (a + 1) ^ kn_w * (1 + stripX Pd (100 * Real.log Pd)) :=
          (abs_nonneg _).trans h1
        exact nonneg_of_mul_nonneg_left hnn hpos
      have hξm_le_p := (xi_minus_facts Hdir).2
      have hstrip_xp := hstrip_w (stripX Pd (100 * Real.log Pd)) ⟨hξm_le_p, le_rfl⟩
      have hstrip_xp1 : |u0 (stripX Pd (100 * Real.log Pd))| + |v0 (stripX Pd (100 * Real.log Pd))| ≤
          Kn_w * (a + 1) ^ kn_w := hstrip_xp.1
      have hu_xp : |u0 (stripX Pd (100 * Real.log Pd))| ≤ Kn_w * (a + 1) ^ kn_w := by
        linarith only [hstrip_xp1, abs_nonneg (v0 (stripX Pd (100 * Real.log Pd)))]
      have hAp_xp : |-u0 (stripX Pd (100 * Real.log Pd)) + ν⁻¹ * v0 (stripX Pd (100 * Real.log Pd))| ≤
          Kn_w * (a + 1) ^ kn_w := by
        have hPd1 : 1 ≤ Pd := by linarith only [hPd8]
        exact hstrip_xp.2.trans (div_le_self hSw hPd1)
      have hlamS32a : |lamS_w| ≤ a / 32 := hlamS32
      have hhot := hot_row_c1_bound Rw Hdir Gw hSw hSw hSw
        (fun t ht => (hhot_w t ht).1) hu_xp hAp_xp
        (by linarith only [hlamS32a, ha0]) hFH_a.μ1 hcond hcond2 hcond3 hcond4
        hfsmall hPa_le hPd8 hlogPd_small x hx
      have hx0 : 0 < x := by linarith only [hx]
      have hdu_eq : deriv ψu x = sw * u0' x := ((Rw.du x hx0).const_mul sw).deriv
      have hdv_eq : deriv ψv x = sw * v0' x := ((Rw.dv x hx0).const_mul sw).deriv
      rw [hdu_eq, hdv_eq]
      dsimp only [ψu, ψv]
      simp only [abs_mul, hsw_abs, one_mul]
      refine hhot.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      -- `10^8 * a^2 * (3 * Kn_w * (a+1)^kn_w + 1) ≤ N.eval a`
      have hKn_le : Kn_w ≤ |Kn_w| := le_abs_self Kn_w
      have ha2_le : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith only [ha1]) 2
      have h1_le : 1 ≤ (a + 1) ^ kn_w := one_le_pow₀ hA1
      have hcoef : 10 ^ 9 * a ^ 2 * (Kn_w * (a + 1) ^ kn_w + Kn_w * (a + 1) ^ kn_w + Kn_w * (a + 1) ^ kn_w + 1) ≤
          C_tot * (1 + 1 * a) ^ D_tot := by
        have h1 : Kn_w * (a + 1) ^ kn_w + Kn_w * (a + 1) ^ kn_w + Kn_w * (a + 1) ^ kn_w + 1 ≤
            (9 * |Kn_w| + 10) * (a + 1) ^ kn_w := by
          have : 3 * Kn_w * (a + 1) ^ kn_w ≤ 3 * |Kn_w| * (a + 1) ^ kn_w :=
            mul_le_mul_of_nonneg_right (by linarith only [hKn_le]) (pow_nonneg hA0 _)
          nlinarith only [this, h1_le, abs_nonneg Kn_w, pow_nonneg hA0 kn_w]
        have h2 : (9 * |Kn_w| + 10) ≤ max (9 * |Kn_w| + 10) (10 ^ 11 * C_R ^ 4 + 10) := le_max_left _ _
        have hpow : (a + 1) ^ 2 * (a + 1) ^ kn_w ≤ (1 + 1 * a) ^ D_tot := by
          rw [← pow_add, show 1 + 1 * a = a + 1 by ring, hD_tot_def]
          exact pow_le_pow_right₀ hA1 (le_trans (by omega) (le_max_left _ _))
        have h109 : 10 ^ 9 * (9 * |Kn_w| + 10) ≤ C_tot := by
          rw [hC_tot_def]; linarith only [h2]
        calc 10 ^ 9 * a ^ 2 * (Kn_w * (a + 1) ^ kn_w + Kn_w * (a + 1) ^ kn_w + Kn_w * (a + 1) ^ kn_w + 1)
            ≤ 10 ^ 9 * (a + 1) ^ 2 * ((9 * |Kn_w| + 10) * (a + 1) ^ kn_w) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha2_le (by norm_num)) h1 (by linarith only [hSw]) (by positivity)
          _ = 10 ^ 9 * (9 * |Kn_w| + 10) * ((a + 1) ^ 2 * (a + 1) ^ kn_w) := by ring
          _ ≤ C_tot * (1 + 1 * a) ^ D_tot :=
              mul_le_mul h109 hpow (by positivity) hC_tot_pos.le
      simpa only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear] using hcoef
  · -- Case 2: `i = .amp`
    let ψu : ℝ → ℝ := fun x => (ouRep ha_a (↑wua) x).re
    let u0' : ℝ → ℝ := fun x => (ouRepD ha_a (↑wua) x).re
    let ψv : ℝ → ℝ := fun x => (ouRep ha_a (↑wva) x).re
    let v0' : ℝ → ℝ := fun x => (ouRepD ha_a (↑wva) x).re
    have Ra : RowODE a ν lamA_a μ
        (profE canonK canonK' β ν (mZero canonK canonK' β ν))
        (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
        ψu u0' ψv v0' := by
      have R0 := rowODE_of_data Da
      have hPF' : Pr_a.F = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := funext Da.hPF
      rw [Da.hPE, Da.hPμ, hPF'] at R0
      exact R0
    refine ⟨ψu, ψv, ?_, ?_, ?_, ?_⟩
    · exact contDiffOn_one_Ioi_of_hasDerivAt Ra.du Ra.cu'
    · exact contDiffOn_one_Ioi_of_hasDerivAt Ra.dv Ra.cv'
    · intro u v hu hv
      change (S.psi .amp (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).re = _
      have h1 := psi_re_eq_integral_of_real_rep ha_a Da.hrep Da.hwu Da.hwv 1 hu hv
      rw [Complex.ofReal_one, one_mul] at h1
      rw [hpsi_amp_eq]
      exact h1.trans (setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp only [one_mul]; rfl)
    · intro x hx
      obtain ⟨hIu, hu2_raw⟩ := re_sq_integral_le ha_a wua
      obtain ⟨hIv, hv2_raw⟩ := re_sq_integral_le ha_a wva
      obtain ⟨hnu, hnv⟩ := density_norm_le ψa _ _ Da.hrep
      have hu2 := hu2_raw.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)
      have hv2 := hv2_raw.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
      have hC₀0 : 0 ≤ 1 + KA * (a + 1) ^ 21 := by positivity
      obtain ⟨hSv_dir, hSg_dir, _⟩ := actual_direct_inputs Ra Hdir Ga (norm_nonneg ψa)
        hIu hu2 hIv hv2 hKsv0 hKsv hC₀0 hℓ hC₀μ hlama hFH_a.μ1 hcond hcond2 hcond3 hcond4
        hfsmall hc hCV has hP5 hPa_le hα₁ hθ hα23 hθv
      obtain ⟨hSv0, hSv_le⟩ := hFH_a.SvB_le
      obtain ⟨hSg0, hSg_le⟩ := hFH_a.SgB_le
      obtain ⟨SvB, hSvB_eq⟩ : ∃ x, x = clSvB a ν Pd Cq lamA_a μ (1 + KA * (a + 1) ^ 21) ‖ψa‖ Ksv := ⟨_, rfl⟩
      obtain ⟨SgB, hSgB_eq⟩ : ∃ x, x = clC1 a ν Pd Ksv * clX a ν Pd Cq lamA_a ‖ψa‖ +
          clC2 a ν Pd Ksv lamA_a * SvB := ⟨_, rfl⟩
      have hSgB_def : SgB = clSgB a ν Pd Cq lamA_a μ (1 + KA * (a + 1) ^ 21) ‖ψa‖ Ksv := by
        unfold clSgB; rw [hSgB_eq, hSvB_eq]
      rw [← hSvB_eq] at hSv_dir hSv0 hSv_le hSg_dir
      rw [← hSgB_eq] at hSg_dir
      rw [← hSgB_def] at hSg0 hSg_le
      have hξm_le_p := (xi_minus_facts Hdir).2
      have hhot_u_all := actual_hot_u Ra Hdir Ga hSv0 hSv_dir
        (fun η hη => le_trans (by linarith only [abs_nonneg (stripS' ν u0' v0' Pd η)]) (hSg_dir η hη))
        hlama hFH_a.μ1 hcond hcond2 hcond3 hcond4 hfsmall
      have hU0_nn : 0 ≤ (10 * SvB + SgB) * 3 := by linarith only [hSv0, hSg0]
      have hu_xp : |ψu (stripX Pd (100 * Real.log Pd))| ≤ (10 * SvB + SgB) * 3 := by
        have h1 := hhot_u_all (stripX Pd (100 * Real.log Pd)) hξm_le_p
        have h2 : 1 + stripX Pd (100 * Real.log Pd) ≤ 3 := by linarith only [(xi_plus_facts Hdir).2.1]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith only [hSv0, hSg0]))
      have hAp_xp : |-ψu (stripX Pd (100 * Real.log Pd)) + ν⁻¹ * ψv (stripX Pd (100 * Real.log Pd))| ≤ SgB := by
        have hZ : 100 * Real.log Pd ∈ Icc (-(100 * Real.log Pd)) (100 * Real.log Pd) := by
          have := one_le_log_of_large (by linarith only [hPd8]); exact ⟨by linarith, le_rfl⟩
        have h1 := hSg_dir (100 * Real.log Pd) hZ
        change |-ψu (stripX Pd (100 * Real.log Pd)) + ν⁻¹ * ψv (stripX Pd (100 * Real.log Pd))| + _ ≤ SgB at h1
        linarith only [h1, abs_nonneg (stripS' ν u0' v0' Pd (100 * Real.log Pd))]
      have hhot := hot_row_c1_bound Ra Hdir Ga hSv0 hU0_nn hSg0
        (fun t ht => hSv_dir t (hξm_le_p.trans ht)) hu_xp hAp_xp
        hlama hFH_a.μ1 hcond hcond2 hcond3 hcond4 hfsmall hPa_le hPd8 hlogPd_small x hx
      have hx0 : 0 < x := by linarith only [hx]
      rw [(Ra.du x hx0).deriv, (Ra.dv x hx0).deriv]
      refine hhot.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      -- Bound `SvB ≤ 2052 * R^4 * (10^5 * (a+1)^6)` and `SgB ≤ 961 * R^4` where `R = C_R * (a+1)^65`
      have hμPd : μ * Pd ≤ 10 ^ 5 * (a + 1) ^ 6 := by
        have h1 : μ ≤ 10 ^ 5 * a ^ 6 / Pd := hFH_a.μ_le
        have h2 : μ * Pd ≤ 10 ^ 5 * a ^ 6 := (le_div_iff₀ hFH_a.P0).mp h1
        have h3 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith only [ha1]) 6
        linarith only [h2, h3]
      obtain ⟨CR4, hCR4_eq⟩ : ∃ x, x = C_R ^ 4 := ⟨_, rfl⟩
      obtain ⟨A260, hA260_eq⟩ : ∃ x, x = (a + 1) ^ 260 := ⟨_, rfl⟩
      obtain ⟨A266, hA266_eq⟩ : ∃ x, x = (a + 1) ^ 266 := ⟨_, rfl⟩
      have hR_eq : finR a Cq Ksv KA KN = C_R * (a + 1) ^ 65 := by unfold finR; rw [hC_R_def]
      have hR4 : finR a Cq Ksv KA KN ^ 4 = CR4 * A260 := by
        rw [hR_eq, mul_pow, ← pow_mul, hCR4_eq, hA260_eq]
      have hCR4_nn : 0 ≤ CR4 := by rw [hCR4_eq]; exact pow_nonneg hC_R0 4
      have hA260_nn : 0 ≤ A260 := by rw [hA260_eq]; exact pow_nonneg hA0 260
      have hA266_nn : 0 ≤ A266 := by rw [hA266_eq]; exact pow_nonneg hA0 266
      have hA260_mul : A260 * (a + 1) ^ 6 = A266 := by
        rw [hA260_eq, hA266_eq, ← pow_add]
      have hA260_le : A260 ≤ A266 := by
        rw [hA260_eq, hA266_eq]; exact pow_le_pow_right₀ hA1 (by norm_num)
      have hA266_ge1 : 1 ≤ A266 := by rw [hA266_eq]; exact one_le_pow₀ hA1
      have hSv_bd : SvB ≤ 3 * 10 ^ 8 * (CR4 * A266) := by
        calc SvB ≤ 2052 * finR a Cq Ksv KA KN ^ 4 * (μ * Pd) := hSv_le
          _ ≤ 2052 * (CR4 * A260) * (10 ^ 5 * (a + 1) ^ 6) := by
              rw [hR4]; exact mul_le_mul_of_nonneg_left hμPd (mul_nonneg (by norm_num) (mul_nonneg hCR4_nn hA260_nn))
          _ = 2052 * 10 ^ 5 * (CR4 * (A260 * (a + 1) ^ 6)) := by ring
          _ = 2052 * 10 ^ 5 * (CR4 * A266) := by rw [hA260_mul]
          _ ≤ 3 * 10 ^ 8 * (CR4 * A266) := by
              have hnn : 0 ≤ CR4 * A266 := mul_nonneg hCR4_nn hA266_nn
              linarith only [hnn]
      have hSg_bd : SgB ≤ 961 * (CR4 * A266) := by
        have h1 : SgB ≤ 961 * (CR4 * A260) * 1 := by
          rw [← hR4]; exact hSg_le.trans (mul_le_mul_of_nonneg_left hFH_a.μ1 (by rw [hR4]; exact mul_nonneg (by norm_num) (mul_nonneg hCR4_nn hA260_nn)))
        rw [mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA260_le hCR4_nn) (by norm_num))
      have hsum_bd : SvB + (10 * SvB + SgB) * 3 + SgB + 1 ≤ (10 ^ 11 * CR4 + 10) * A266 := by
        have hCR4_A : 0 ≤ CR4 * A266 := mul_nonneg hCR4_nn hA266_nn
        have hrhs : (10 ^ 11 * CR4 + 10) * A266 = 10 ^ 11 * (CR4 * A266) + 10 * A266 := by ring
        rw [hrhs]; linarith only [hSv_bd, hSg_bd, hA266_ge1, hCR4_A]
      have ha2_le : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith only [ha1]) 2
      have hmax : (10 ^ 11 * CR4 + 10) ≤ max (9 * |Kn_w| + 10) (10 ^ 11 * C_R ^ 4 + 10) := by
        rw [hCR4_eq]; exact le_max_right _ _
      have h109 : 10 ^ 9 * (10 ^ 11 * CR4 + 10) ≤ C_tot := by rw [hC_tot_def]; linarith only [hmax]
      have hpow : (a + 1) ^ 2 * A266 ≤ (1 + 1 * a) ^ D_tot := by
        rw [hA266_eq, ← pow_add, show 1 + 1 * a = a + 1 by ring, hD_tot_def]
        exact pow_le_pow_right₀ hA1 (le_trans (by norm_num) (le_max_right _ _))
      have hcoef : 10 ^ 9 * a ^ 2 * (SvB + (10 * SvB + SgB) * 3 + SgB + 1) ≤ C_tot * (1 + 1 * a) ^ D_tot :=
        calc 10 ^ 9 * a ^ 2 * (SvB + (10 * SvB + SgB) * 3 + SgB + 1)
            ≤ 10 ^ 9 * (a + 1) ^ 2 * ((10 ^ 11 * CR4 + 10) * A266) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha2_le (by norm_num)) hsum_bd (by linarith only [hSv0, hSg0])
                (mul_nonneg (by norm_num) (pow_nonneg hA0 2))
          _ = 10 ^ 9 * (10 ^ 11 * CR4 + 10) * ((a + 1) ^ 2 * A266) := by ring
          _ ≤ C_tot * (1 + 1 * a) ^ D_tot :=
              mul_le_mul h109 hpow (mul_nonneg (pow_nonneg hA0 2) hA266_nn) hC_tot_pos.le
      simpa only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear] using hcoef

set_option maxHeartbeats 1200000 in
/-- **Parts (1) and (3) of `central_row_bounds_static Φ.PF`** (everything except `sigmaDotFn`,
which is added in `FinS3b.lean`). -/
theorem central_row_bounds_part13_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := Φ.PF.coupled β hβ
        let S := Φ.PF.five β hβ
        (∀ i ∈ centralModes,
          |S.pinCoeff i| ≤ N.eval a / P ∧
          |S.eig i| ≤ N.eval a / P ∧
          ‖S.psi i‖ ≤ N.eval a ∧
          (∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ (N.eval a / P) * ‖h‖) ∧
          (∃ (ψu ψv : ℝ → ℝ),
            ContDiffOn ℝ 1 ψu (Ioi 0) ∧ ContDiffOn ℝ 1 ψv (Ioi 0) ∧
            (∀ (u v : ℝ → ℝ),
              MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
              MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
              S.psiFn i u v = ∫ x in Ioi (0 : ℝ), (ψu x * u x + ψv x * v x) * gw a x) ∧
            (∀ x ≥ 4, |ψu x| + |deriv ψu x| + |ψv x| + |deriv ψv x| ≤ N.eval a * (1 + x) ^ 4))) ∧
        (x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ^ (3 / 2 : ℝ) ∧
          MemLp (fun x => (refFaDotU ν β x : ℂ)) 2 (ouMeasure a) ∧
          MemLp (fun x => (refFaDotV ν β x : ℂ)) 2 (ouMeasure a)) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨N_ker, β_ker, _, hker⟩ := central_row_kernel_final Φ
  obtain ⟨N_p4, β_p4, _, hp4⟩ := fasttransferv4_contour_part4_final Φ Φ.two_thirds_lt.le hν2
  obtain ⟨K_cc, _, hcc_K⟩ :=
    CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central
      Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := 0) le_rfl
  obtain ⟨_, _, C_cc, n_cc, _, _, hC_cc1, β_cc, hcc⟩ := hcc_K K_cc le_rfl
  let C₀ : CutsData := {
    H := 6, Jsp := 4, H0 := 8, Xc := 10, Jf := 6, Kf := 1,
    kL := 5, kR := 6, K0 := 5, K1 := 6, Kh := 5, Kg := 6, Kc := 1,
    Kin := 200, M := 210, Kout := 8 * (200 + |innerC0| + 1),
    K := 8 * (200 + |innerC0| + 1) + 1000, R := 1, Kminus := 1, Kplus := 2,
    hH := le_rfl, hJsp := le_rfl, hH0 := le_rfl, hXc_pos := by norm_num,
    hXc_sq := by norm_num, hJf := le_rfl, hKf := by norm_num,
    hkL := by norm_num, hkLR := by norm_num, hK0 := by norm_num, hK01 := by norm_num,
    hKh := by norm_num, hKhg := by norm_num, hKc := by norm_num,
    hKin_gt_K1 := by norm_num, hKin_gt_Kg := by norm_num, hKin_gt_kR := by norm_num,
    hKin_gt_prof := by norm_num, hM_pos := by norm_num, hM_gt_Kin := by norm_num,
    hM_gt_Kc := by norm_num, hKout_eq := rfl, hK_ge_out := by linarith,
    hK_ge_M := by have := abs_nonneg innerC0; linarith,
    hK_ge_Kf := by have := abs_nonneg innerC0; linarith,
    hR_pos := by norm_num, hKminus_pos := by norm_num, hKmp := by norm_num }
  obtain ⟨N_up, β_up, _, hup⟩ := uc8_pairings_PF_final Φ C₀ Φ.two_thirds_lt hν2
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let N_cc : PosPoly := (PosPoly.const C_cc (by linarith only [hC_cc1])).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow n_cc)
  let N : PosPoly := (N_ker.add N_p4).add (N_cc.add N_up)
  let β₀ : ℝ := max (max Φ.β₁ β_ker) (max (max β_p4 β_cc) (max β_up β_cf))
  refine ⟨N, β₀, (le_max_left _ _).trans (le_max_left _ _), fun β hβ hβ0 => ?_⟩
  have hβ_ker : β_ker ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ0
  have hβ_p4 : β_p4 ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_cc : β_cc ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_up : β_up ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ0
  have hβ_cf : β_cf ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ0
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hCF := hcf β hβ_cf ν hνI
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hN_ker : N_ker.eval a ≤ N.eval a := by
    simp only [N, PosPoly.eval_add]
    linarith only [N_p4.eval_nonneg ha0.le, N_cc.eval_nonneg ha0.le, N_up.eval_nonneg ha0.le]
  have hN_p4 : N_p4.eval a ≤ N.eval a := by
    simp only [N, PosPoly.eval_add]
    linarith only [N_ker.eval_nonneg ha0.le, N_cc.eval_nonneg ha0.le, N_up.eval_nonneg ha0.le]
  have hN_cc : C_cc * a ^ n_cc ≤ N.eval a := by
    have h1 : C_cc * a ^ n_cc ≤ N_cc.eval a := by
      simp only [N_cc, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only [ha1]) n_cc) (by linarith only [hC_cc1])
    simp only [N, PosPoly.eval_add]
    linarith only [h1, N_ker.eval_nonneg ha0.le, N_p4.eval_nonneg ha0.le, N_up.eval_nonneg ha0.le]
  have hN_up : N_up.eval a ≤ N.eval a := by
    simp only [N, PosPoly.eval_add]
    linarith only [N_ker.eval_nonneg ha0.le, N_p4.eval_nonneg ha0.le, N_cc.eval_nonneg ha0.le]
  have hp4_β := (hp4 β hβ hβ_p4).1
  have hker_β := hker β hβ hβ_ker
  obtain ⟨_, _, _, _, _, hcc_D⟩ := hcc β hβ_cc
  have hup_β := hup β hβ hβ_up
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨hψ_i, hpin_i, hburn_i⟩ := hp4_β i hi
    obtain ⟨ψu, ψv, hc1, hc2, hint_i, htail_i⟩ := hker_β i hi
    have heig_i : |S.eig i| ≤ N.eval a / P := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have hCB := (hcc_D D (S.eig .weak) (S.phi .weak) (S.hphi_eig .weak)
          (Or.inl ⟨Φ.isNamed.eig_eq β hβ .weak, S.hnorm_weak⟩) _ rfl).2.2.2
        exact hCB.lamb.trans (div_le_div_of_nonneg_right hN_cc hP0.le)
      · have hS0 : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
          Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
        have hCB := (hcc_D D (S.eig .amp) (S.phi .amp) (S.hphi_eig .amp)
          (Or.inr ⟨Φ.isNamed.eig_eq β hβ .amp, hS0⟩) _ rfl).2.2.2
        exact hCB.lamb.trans (div_le_div_of_nonneg_right hN_cc hP0.le)
    refine ⟨hpin_i.trans (div_le_div_of_nonneg_right hN_p4 hP0.le), heig_i,
      hψ_i.trans hN_p4, fun h => (hburn_i h).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hN_p4 hP0.le) (norm_nonneg h)),
      ψu, ψv, hc1, hc2, hint_i, fun x hx => (htail_i x hx).trans
        (mul_le_mul_of_nonneg_right hN_ker (by positivity))⟩
  · have hFa_x2 := hup_β.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hFa_mU := hup_β.2.2.2.2.2.2.2.1
    have hFa_mV := hup_β.2.2.2.2.2.2.2.2.1
    have hP_le : P ≤ P ^ (3 / 2 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
      rwa [Real.rpow_one] at this
    refine ⟨hFa_x2.trans (mul_le_mul hN_up hP_le hP0.le (N.eval_nonneg ha0.le)), hFa_mU, hFa_mV⟩

end ThermoBlowup.Dyn.Final.S
