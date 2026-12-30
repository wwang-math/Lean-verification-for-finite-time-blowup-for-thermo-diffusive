/-
Copyright (c) 2026. All rights reserved.

# The structure of `𝓛̇` and the reaction density on the domain

* `hDensC`, **`opDot_split_family`**: `𝓛̇w = ȧDw + μ̇E₁₁w + C_rh[w]` with `h[w] = (Ėw_u + (Ef)˙w_v)/√E`;
* `strip_transfer`, `max_scale_facts`: the maximum scale and the reference scale;
* **`react_density_family`**: `‖h[w]‖_X ≤ N(a)‖w‖_{Y₀} + 32P⁻³(2‖w‖_{X²} + ‖xw‖)` (Lemma `uc8:hY` for the elements of
  the domain).
-/
import ThermoBlowup.ReactPinned
import ThermoBlowup.EnergyDomain
import ThermoBlowup.ReducedFrame

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-- The reaction density `h[y] = (Ėy_u + (Ef)˙y_v)/√E` for complex values. -/
noncomputable def hDensC (ν β : ℝ) (yu yv : ℂ) (x : ℝ) : ℂ :=
  (((famEw canonK canonK' ν β x * wDot canonK canonK' ν β x : ℝ) : ℂ) * yu +
    ((ν * rDot canonK canonK' ν β x : ℝ) : ℂ) * yv) / ((√(famEw canonK canonK' ν β x) : ℝ) : ℂ)

set_option maxHeartbeats 1600000 in
/-- **`𝓛̇ = ȧD + μ̇E₁₁ + 𝖡̇`, `𝖡̇w = C_rh[w]`** (`D = −x∂_x`). -/
theorem opDot_split_family : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
    ∀ (D : ProfileCoupledData ν β (refA ν β)) (w : dom0Submodule D.ha) (h : HSpace (refA ν β)),
      (h : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => hDensC ν β (ouRep D.ha (dom0Incl D.ha w).1 x)
        (ouRep D.ha (dom0Incl D.ha w).2 x) x) →
      opDot D w = -((β * deriv (refA ν) β : ℝ) : ℂ) • dilProd D.ha (dom0ToDom D.ha w) +
        ((β * deriv (refMu ν) β : ℝ) : ℂ) • ((dom0Incl D.ha w).1, (0 : HSpace (refA ν β))) +
        R10.burnSource ν D.prof h := by
  obtain ⟨β₁, h1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (β₁ + 1) β₃, fun ν hν β hβ D w h hh => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨b1, b3⟩ := hβ
  have b1' : β₁ < β := by linarith
  have hβ0 : 0 < β := by have := (h3 β b3 ν hν).hβ; linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨-, -, -, hE, hR, -, hFW, hall⟩ := h1 ν hν
  -- pointwise identification of the derivatives of the bounded continuous curves
  have hnhds : Ici β₁ ∈ 𝓝 β := Filter.mem_of_superset (Ioi_mem_nhds b1') Ioi_subset_Ici_self
  have hEd : HasDerivAt (ProfileC1.refEBcf canonK canonK' ν)
      (deriv (ProfileC1.refEBcf canonK canonK' ν) β) β :=
    ((hE.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hRd : HasDerivAt (ProfileC1.refRBcf canonK canonK' ν)
      (deriv (ProfileC1.refRBcf canonK canonK' ν) β) β :=
    ((hR.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hvals : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ),
      ProfileC1.refEBcf canonK canonK' ν t ξ = ProfileC1.refE canonK canonK' ν t ξ ∧
      ProfileC1.refRBcf canonK canonK' ν t ξ = ProfileC1.refR canonK canonK' ν t ξ := fun t ht ξ =>
    (hall t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ
  have hEpt : ∀ x : Ici (0 : ℝ), β * deriv (ProfileC1.refEBcf canonK canonK' ν) β x =
      famEw canonK canonK' ν β x * wDot canonK canonK' ν β x := by
    intro x
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have d1 : HasDerivAt (fun t => ProfileC1.refEBcf canonK canonK' ν t x)
        (deriv (ProfileC1.refEBcf canonK canonK' ν) β x) β :=
      ev.hasFDerivAt.comp_hasDerivAt β hEd
    have heq : (fun t => ProfileC1.refEBcf canonK canonK' ν t x) =ᶠ[𝓝 β]
        fun t => ProfileC1.refE canonK canonK' ν t x := by
      filter_upwards [hnhds] with t ht; exact (hvals t ht x).1
    have d2 : HasDerivAt (fun t => ProfileC1.refW canonK canonK' ν t x)
        (deriv (fun t => ProfileC1.refW canonK canonK' ν t x) β) β :=
      (((hFW x x.2).2.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    have d3 : HasDerivAt (fun t => ProfileC1.refE canonK canonK' ν t x)
        (ProfileC1.refE canonK canonK' ν β x * deriv (fun t => ProfileC1.refW canonK canonK' ν t x) β) β := by
      unfold ProfileC1.refE; exact d2.exp
    have e1 := (d1.congr_of_eventuallyEq heq.symm).unique d3
    rw [e1]
    show β * (famEw canonK canonK' ν β x * deriv (fun t => ProfileC1.refW canonK canonK' ν t x) β) =
      famEw canonK canonK' ν β x * (β * deriv (fun t => ProfileC1.refW canonK canonK' ν t x) β)
    ring
  have hRpt : ∀ x : Ici (0 : ℝ), β * deriv (ProfileC1.refRBcf canonK canonK' ν) β x =
      rDot canonK canonK' ν β x := by
    intro x
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have d1 : HasDerivAt (fun t => ProfileC1.refRBcf canonK canonK' ν t x)
        (deriv (ProfileC1.refRBcf canonK canonK' ν) β x) β :=
      ev.hasFDerivAt.comp_hasDerivAt β hRd
    have heq : (fun t => ProfileC1.refRBcf canonK canonK' ν t x) =ᶠ[𝓝 β]
        fun t => ProfileC1.refR canonK canonK' ν t x := by
      filter_upwards [hnhds] with t ht; exact (hvals t ht x).2
    have e1 := (d1.congr_of_eventuallyEq heq.symm).deriv
    rw [← e1]; rfl
  obtain ⟨E', hE'⟩ : ∃ E', E' = deriv (ProfileC1.refEBcf canonK canonK' ν) β := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = deriv (ProfileC1.refRBcf canonK canonK' ν) β := ⟨_, rfl⟩
  rw [← hE'] at hEpt
  rw [← hR'] at hRpt
  obtain ⟨U, hU⟩ : ∃ U, U = dom0Incl D.ha w := ⟨_, rfl⟩
  have hUd := (dom0ToDom D.ha w).2
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp hUd
  have s1 : (U.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] ouRep D.ha U.1 := by
    rw [hU]; exact (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨_, p1⟩)).2.1
  have s2 : (U.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] ouRep D.ha U.2 := by
    rw [hU]; exact (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha ⟨_, p2⟩)).2.1
  rw [← hU] at hh ⊢
  have e : physMultPertDeriv canonK canonK' ν D.ha β U =
      ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 - multOfBcfL D.ha E' U.1 +
          (-ν) • multOfBcfL D.ha R' U.2,
        ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2) := by
    rw [hE', hR']
    unfold physMultPertDeriv
    exact block2x2L_apply _ _ _ _ _
  rw [opDot_apply, ← hU, e, add_assoc]
  congr 1
  have hSE := D.prof.SE.op_ae h
  have hEx : ∀ x, 0 < x → D.prof.E x = famEw canonK canonK' ν β x := by
    intro x hx
    rw [D.hE_eq]; unfold profE famEw; rw [max_eq_left hx.le]
  have r1 : ∀ (c : ℝ) (x : HSpace (refA ν β)), c • x = (c : ℂ) • x := fun c x => rfl
  -- the source
  have key : ∀ᵐ x ∂(ouMeasure (refA ν β)), 0 < x ∧
      ((D.prof.SE.op h : HSpace (refA ν β)) : ℝ → ℂ) x =
        ((β * E' ⟨max x 0, le_max_right x 0⟩ : ℝ) : ℂ) * (U.1 : ℝ → ℂ) x +
          ((ν * (β * R' ⟨max x 0, le_max_right x 0⟩) : ℝ) : ℂ) * (U.2 : ℝ → ℂ) x := by
    filter_upwards [hSE, hh, s1, s2, ae_pos_ouMeasure (refA ν β)] with x q1 q2 q3 q4 hx
    refine ⟨hx, ?_⟩
    have hmx : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hx.le⟩ := Subtype.ext (max_eq_left hx.le)
    rw [q1, q2, hmx, hEpt ⟨x, hx.le⟩, hRpt ⟨x, hx.le⟩, q3, q4]
    have hsq : 0 < √(famEw canonK canonK' ν β x) := Real.sqrt_pos.mpr (Real.exp_pos _)
    have hsq' : ((√(famEw canonK canonK' ν β x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
    have e5 : D.prof.SE.f x = √(famEw canonK canonK' ν β x) := by
      show √(D.prof.E x) = _; rw [hEx x hx]
    rw [e5]
    unfold hDensC
    field_simp
  refine Prod.ext ?_ ?_
  · show (β : ℂ) • ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 - multOfBcfL D.ha E' U.1 +
          (-ν) • multOfBcfL D.ha R' U.2) = ((β * deriv (refMu ν) β : ℝ) : ℂ) • U.1 +
      (-(D.prof.SE.op h : HSpace (refA ν β)))
    have e2 : (β : ℂ) • ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 - multOfBcfL D.ha E' U.1 +
          (-ν) • multOfBcfL D.ha R' U.2) = ((β * deriv (refMu ν) β : ℝ) : ℂ) • U.1 +
        (-((β : ℂ) • multOfBcfL D.ha E' U.1 + ((ν * β : ℝ) : ℂ) • multOfBcfL D.ha R' U.2)) := by
      have e3 : deriv (refMu ν) β = deriv (ProfileC1.refMu canonK canonK' ν) β := rfl
      rw [r1, r1, e3]; push_cast; module
    rw [e2]
    congr 2
    refine Lp.ext ?_
    filter_upwards [key, Lp.coeFn_add ((β : ℂ) • (multOfBcfL D.ha E' U.1 : HSpace (refA ν β)))
        (((ν * β : ℝ) : ℂ) • (multOfBcfL D.ha R' U.2 : HSpace (refA ν β))),
      Lp.coeFn_smul (β : ℂ) (multOfBcfL D.ha E' U.1 : HSpace (refA ν β)),
      Lp.coeFn_smul ((ν * β : ℝ) : ℂ) (multOfBcfL D.ha R' U.2 : HSpace (refA ν β)),
      multOfBcf_ae D.ha E' U.1, multOfBcf_ae D.ha R' U.2] with x ⟨hx, q1⟩ q2 q3 q4 q5 q6
    have q5' : (multOfBcfL D.ha E' U.1 : ℝ → ℂ) x = (E' ⟨max x 0, le_max_right x 0⟩ : ℂ) * (U.1 : ℝ → ℂ) x := q5
    have q6' : (multOfBcfL D.ha R' U.2 : ℝ → ℂ) x = (R' ⟨max x 0, le_max_right x 0⟩ : ℂ) * (U.2 : ℝ → ℂ) x := q6
    rw [q2, Pi.add_apply, q3, q4, Pi.smul_apply, Pi.smul_apply, q5', q6', q1, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  · show (β : ℂ) • (ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2) =
      ((β * deriv (refMu ν) β : ℝ) : ℂ) • (0 : HSpace (refA ν β)) +
        ((ν : ℂ)⁻¹) • (D.prof.SE.op h : HSpace (refA ν β))
    have e2 : (β : ℂ) • (ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2) =
        ((ν : ℂ)⁻¹) • ((β : ℂ) • multOfBcfL D.ha E' U.1 + ((ν * β : ℝ) : ℂ) • multOfBcfL D.ha R' U.2) := by
      have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
      rw [r1, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      congr 2
      · push_cast; ring
      · push_cast; field_simp
    rw [e2, smul_zero, zero_add]
    congr 1
    refine Lp.ext ?_
    filter_upwards [key, Lp.coeFn_add ((β : ℂ) • (multOfBcfL D.ha E' U.1 : HSpace (refA ν β)))
        (((ν * β : ℝ) : ℂ) • (multOfBcfL D.ha R' U.2 : HSpace (refA ν β))),
      Lp.coeFn_smul (β : ℂ) (multOfBcfL D.ha E' U.1 : HSpace (refA ν β)),
      Lp.coeFn_smul ((ν * β : ℝ) : ℂ) (multOfBcfL D.ha R' U.2 : HSpace (refA ν β)),
      multOfBcf_ae D.ha E' U.1, multOfBcf_ae D.ha R' U.2] with x ⟨hx, q1⟩ q2 q3 q4 q5 q6
    have q5' : (multOfBcfL D.ha E' U.1 : ℝ → ℂ) x = (E' ⟨max x 0, le_max_right x 0⟩ : ℂ) * (U.1 : ℝ → ℂ) x := q5
    have q6' : (multOfBcfL D.ha R' U.2 : ℝ → ℂ) x = (R' ⟨max x 0, le_max_right x 0⟩ : ℂ) * (U.2 : ℝ → ℂ) x := q6
    rw [q2, Pi.add_apply, q3, q4, Pi.smul_apply, Pi.smul_apply, q5', q6', q1, smul_eq_mul, smul_eq_mul]
    push_cast; ring

/-! ### The strip in the two scales -/

/-- The strip `|η| ≤ K log P_m` in the scale `P_m` is contained in `|η| ≤ (2K + 1) log P` in the scale `P` when
`P/2 ≤ P_m ≤ 2P` and `P` is large. -/
lemma strip_transfer {P Pm K x : ℝ} (hK : 0 ≤ K) (hP : 1 ≤ P) (h1 : P / 2 ≤ Pm) (h2 : Pm ≤ 2 * P)
    (hlog : 2 * K + 4 ≤ Real.log P) (hx : |innerC0 + Pm * (x - 1)| ≤ K * Real.log Pm) :
    |innerC0 + P * (x - 1)| ≤ (2 * K + 1) * Real.log P := by
  have hP0 : 0 < P := by linarith
  have hPm0 : 0 < Pm := by linarith
  have hc0 := innerC0_bounds
  have hc : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
  have hlogm : Real.log Pm ≤ 1 + Real.log P := by
    have h3 := Real.log_le_log hPm0 h2
    rw [Real.log_mul two_ne_zero hP0.ne'] at h3
    have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h5 : Pm * |x - 1| ≤ K * Real.log Pm + 5 / 4 := by
    have e : Pm * (x - 1) = (innerC0 + Pm * (x - 1)) - innerC0 := by ring
    have h6 := congrArg abs e
    rw [abs_mul, abs_of_pos hPm0] at h6
    rw [h6]
    exact (abs_sub _ _).trans (add_le_add hx hc)
  have h7 : P * |x - 1| ≤ 2 * (K * Real.log Pm + 5 / 4) := by
    have h8 : P * |x - 1| ≤ 2 * Pm * |x - 1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have h9 : |innerC0 + P * (x - 1)| ≤ 5 / 4 + P * |x - 1| := by
    refine (abs_add_le _ _).trans (add_le_add hc ?_)
    rw [abs_mul, abs_of_pos hP0]
  have h10 : K * Real.log Pm ≤ K * (1 + Real.log P) := mul_le_mul_of_nonneg_left hlogm hK
  nlinarith

/-- The facts about the two scales: `P/2 ≤ P_m ≤ 2P` for the maximum scale `P_m`. -/
lemma max_scale_facts : ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, 50000 ≤ refA ν β ∧ (10 : ℝ) ^ 8 ≤ Dyn.refP ν β ∧
    (refA ν β / 2 ≤ Real.log (Dyn.refP ν β) ∧ Real.log (Dyn.refP ν β) ≤ refA ν β ∧
      Real.exp (refA ν β / 2) ≤ Dyn.refP ν β) ∧ ∀ ξm, 0 ≤ ξm →
      (∀ ξ ≥ 0, asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξ ≤
        asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) →
      Dyn.refP ν β / 2 ≤ asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ∧
        asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ≤ 2 * Dyn.refP ν β := by
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨β₃, fun β hβ ν hν => ?_⟩
  have hfac := h3 β hβ ν hν
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP0 : 0 < Dyn.refP ν β := lt_of_lt_of_le (by norm_num) hP8
  refine ⟨hfac.ha, hP8, ⟨?_, hfac.hlogP, hfac.hexpP⟩, fun ξm hξm hmax => ?_⟩
  · have h4 : Real.exp (refA ν β / 2) ≤ Dyn.refP ν β := hfac.hexpP
    exact (Real.le_log_iff_exp_le hP0).mpr h4
  · have e : ThermoBlowup.refP canonK canonK' ν β =
        asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
      unfold ThermoBlowup.refP asmP; rw [refWmax_eq hξm hmax]
    rw [← e]; exact hfac.hP

/-- `√√a = a^{1/4}`. -/
lemma sqrt_sqrt_eq {a : ℝ} (ha : 0 ≤ a) : √(√a) = a ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; norm_num

set_option maxHeartbeats 2000000 in
/-- **Lemma `uc8:hY` for the elements of the domain**: `h[w] ∈ X` and
`‖h[w]‖_X ≤ N(a)‖w‖_{Y₀} + 32P⁻³(2‖w‖_{X²} + ‖xw_u‖_X + ‖xw_v‖_X)`. -/
theorem react_density_family : ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ D : ProfileCoupledData ν β (refA ν β),
    ∀ M : ℝ, 801 ≤ M → ∀ w : (ouDomain D.ha).prod (ouDomain D.ha), ∀ H : ℝ → ℂ,
      H = (fun x => hDensC ν β (ouRep D.ha (w : H2Space (refA ν β)).1 x)
        (ouRep D.ha (w : H2Space (refA ν β)).2 x) x) →
      MemLp H 2 (ouMeasure (refA ν β)) ∧
      ‖R10.toLpOU (refA ν β) H‖ ≤ 10 ^ 19 * refA ν β ^ 5 *
          R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (w : H2Space (refA ν β)) +
        32 / Dyn.refP ν β ^ 3 * (2 * ‖(w : H2Space (refA ν β))‖ +
          ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * ouRep D.ha (w : H2Space (refA ν β)).1 x)‖ +
          ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * ouRep D.ha (w : H2Space (refA ν β)).2 x)‖) := by
  obtain ⟨β₁, h1⟩ := hY_pinned canonColdFamily
  obtain ⟨β₂, h2⟩ := max_scale_facts
  obtain ⟨β₃, h3⟩ := dot_aestronglyMeasurable canonColdFamily
  obtain ⟨β₄, h4⟩ := profile_continuousOn canonColdFamily
  refine ⟨max (max β₁ β₂) (max β₃ β₄), fun β hβ ν hν D M hM w H hH => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
  obtain ⟨ha5, hP8, ⟨hlogP, hlogU, hexpP⟩, hscale⟩ := h2 β b2 ν hν
  obtain ⟨ξm, hξm, hmax, Pm, hPm, -, -, -, hY⟩ := h1 β b1 ν hν
  obtain ⟨sc1, sc2⟩ := hscale ξm hξm hmax
  rw [← hPm] at sc1 sc2
  have hP0 : 0 < Dyn.refP ν β := lt_of_lt_of_le (by norm_num) hP8
  have hP1 : 1 ≤ Dyn.refP ν β := le_trans (by norm_num) hP8
  have hPm0 : 0 < Pm := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha := D.ha
  -- the representatives
  obtain ⟨a, haa⟩ : ∃ a, a = refA ν β := ⟨_, rfl⟩
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp w.2
  obtain ⟨U1, hU1⟩ : ∃ U1 : ouDomain ha, U1 = ⟨(w : H2Space (refA ν β)).1, p1⟩ := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : ouDomain ha, U2 = ⟨(w : H2Space (refA ν β)).2, p2⟩ := ⟨_, rfl⟩
  have e1 : (U1 : HSpace (refA ν β)) = (w : H2Space (refA ν β)).1 := by rw [hU1]
  have e2 : (U2 : HSpace (refA ν β)) = (w : H2Space (refA ν β)).2 := by rw [hU2]
  have hform : R10.pairFormDomain D.ha (w : H2Space (refA ν β)) := R10.pairFormDomain.of_ouDomain w.2
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep ha (w : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ u, u = ouRep ha (w : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  have s1 := ouRep_spec ha (mem_formDomain_of_ouDomain ha U1)
  have s2 := ouRep_spec ha (mem_formDomain_of_ouDomain ha U2)
  have x1 := (ouRep_moment_L2 ha U1).1
  have x2 := (ouRep_moment_L2 ha U2).1
  rw [e1, ← hu] at s1 x1
  rw [e2, ← hv] at s2 x2
  have mu : MemLp u 2 (ouMeasure (refA ν β)) := (memLp_congr_ae s1.2.1).mp (Lp.memLp _)
  have mv : MemLp v 2 (ouMeasure (refA ν β)) := (memLp_congr_ae s2.2.1).mp (Lp.memLp _)
  have nu : ‖R10.toLpOU (refA ν β) u‖ = ‖(w : H2Space (refA ν β)).1‖ := by
    rw [R10.toLpOU_eq_of_memLp mu]; congr 1
    exact Lp.ext (mu.coeFn_toLp.trans s1.2.1.symm)
  have nv : ‖R10.toLpOU (refA ν β) v‖ = ‖(w : H2Space (refA ν β)).2‖ := by
    rw [R10.toLpOU_eq_of_memLp mv]; congr 1
    exact Lp.ext (mv.coeFn_toLp.trans s2.2.1.symm)
  have hgw : ∀ x, 0 < gw (refA ν β) x := fun x => gw_pos _ x
  obtain ⟨iu, qu⟩ := EnergyDom.norm_sq_int mu
  obtain ⟨iv, qv⟩ := EnergyDom.norm_sq_int mv
  obtain ⟨ixu, qxu⟩ := EnergyDom.norm_sq_int x1
  obtain ⟨ixv, qxv⟩ := EnergyDom.norm_sq_int x2
  rw [nu] at qu
  rw [nv] at qv
  -- the fuel norm
  obtain ⟨SE, hSE⟩ : ∃ S : HSpace (refA ν β),
    S = (D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) (w : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  have hEx : ∀ x, 0 < x → D.prof.E x = famEw canonK canonK' ν β x := by
    intro x hx
    rw [D.hE_eq]; unfold profE famEw; rw [max_eq_left hx.le]
  have hSEae : (SE : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] fun x => ((√(D.prof.E x) : ℝ) : ℂ) * u x := by
    rw [hSE]
    filter_upwards [D.prof.SE.op_ae (w : H2Space (refA ν β)).1, s1.2.1] with x h1 h2
    rw [h1, h2]; rfl
  have mSE : MemLp (fun x => ((√(D.prof.E x) : ℝ) : ℂ) * u x) 2 (ouMeasure (refA ν β)) :=
    (memLp_congr_ae hSEae).mp (Lp.memLp _)
  have nSE : ‖R10.toLpOU (refA ν β) (fun x => ((√(D.prof.E x) : ℝ) : ℂ) * u x)‖ = ‖SE‖ := by
    rw [R10.toLpOU_eq_of_memLp mSE]; congr 1
    exact Lp.ext (mSE.coeFn_toLp.trans hSEae.symm)
  obtain ⟨iSE, qSE⟩ := EnergyDom.norm_sq_int mSE
  rw [nSE] at qSE
  -- the strip supremum
  obtain ⟨S, hS⟩ : ∃ S, S = R10.stripSup D.ha (Dyn.refP ν β) M (w : H2Space (refA ν β)) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact R10.stripSup_nonneg _ _ _ _
  have hy0 : R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (w : H2Space (refA ν β)) =
      S + refA ν β ^ (-(1 / 4 : ℝ)) * ‖SE‖ := by rw [hS, hSE]; rfl
  have hstrip : ∀ x ∈ Icc (stripX Pm (-(400 * Real.log Pm))) (stripX Pm (400 * Real.log Pm)),
      ‖u x‖ ≤ S ∧ ‖v x‖ ≤ S := by
    intro x hx
    have hx1 : |innerC0 + Pm * (x - 1)| ≤ 400 * Real.log Pm := by
      obtain ⟨h5, h6⟩ := hx
      unfold stripX at h5 h6
      have h7 : -(400 * Real.log Pm) - innerC0 ≤ Pm * (x - 1) := by
        have := (div_le_iff₀' hPm0).mp (by linarith : (-(400 * Real.log Pm) - innerC0) / Pm ≤ x - 1)
        linarith
      have h8 : Pm * (x - 1) ≤ 400 * Real.log Pm - innerC0 := by
        have := (le_div_iff₀' hPm0).mp (by linarith : x - 1 ≤ (400 * Real.log Pm - innerC0) / Pm)
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h9 := strip_transfer (K := 400) (by norm_num) hP1 sc1 sc2 (by linarith) hx1
    have h10 : |innerC0 + Dyn.refP ν β * (x - 1)| ≤ M * Real.log (Dyn.refP ν β) :=
      h9.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hx0 : 0 ≤ x := by
      by_contra hneg
      push Not at hneg
      have hc0 := innerC0_bounds
      have h11 := (abs_le.mp hx1).1
      have h12 : Real.log Pm ≤ 1 + refA ν β := by
        have h13 := Real.log_le_log hPm0 sc2
        rw [Real.log_mul two_ne_zero hP0.ne'] at h13
        have h14 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        linarith
      have h15 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ refA ν β / 2)
      have h16 : Pm * (x - 1) ≤ -Pm := by nlinarith
      nlinarith [hc0.2]
    have hmem : x ∈ R10.obsStrip (Dyn.refP ν β) M := ⟨hx0, h10⟩
    rw [hS, hu, hv]
    exact ⟨R10.norm_ouRep_fst_le_stripSup hP0 hform hmem, R10.norm_ouRep_snd_le_stripSup hP0 hform hmem⟩
  obtain ⟨hwm, hrm⟩ := h3 β b3 ν hν
  have haco := ouMeasure_ac' (refA ν β)
  have cu := s1.1
  have cv := s2.1
  have hmu : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
    (cu.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmv : AEStronglyMeasurable v (volume.restrict (Ioi 0)) :=
    (cv.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨X₁, hX₁⟩ : ∃ X, X = ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * u x)‖ := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X, X = ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * v x)‖ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * ‖(w : H2Space (refA ν β))‖ + X₁ + X₂ := ⟨_, rfl⟩
  have hX₁0 : 0 ≤ X₁ := by rw [hX₁]; exact norm_nonneg _
  have hX₂0 : 0 ≤ X₂ := by rw [hX₂]; exact norm_nonneg _
  have hW0 := norm_nonneg (w : H2Space (refA ν β))
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [← hX₁] at qxu
  rw [← hX₂] at qxv
  -- the estimate for the real and the imaginary part
  obtain ⟨T, hT⟩ : ∃ T, T = 10 ^ 17 * (refA ν β + 1) ^ 5 *
      R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (w : H2Space (refA ν β)) + 16 / Dyn.refP ν β ^ 3 * Z := ⟨_, rfl⟩
  have hy00 : 0 ≤ R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (w : H2Space (refA ν β)) := R10.y0Norm_nonneg _ _ _ _ _
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) → (∀ z, |L z| ≤ ‖z‖) →
      IntegrableOn (fun x => gw (refA ν β) x * L (H x) ^ 2) (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), gw (refA ν β) x * L (H x) ^ 2 ≤ T ^ 2 := by
    intro L hL hL1
    have hLs : ∀ z, L z ^ 2 ≤ ‖z‖ ^ 2 := fun z => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL1 z) 2
    have hLH : ∀ x, L (H x) = hDens canonK canonK' ν β (L (u x)) (L (v x)) x := by
      intro x
      rw [hH]
      show L (hDensC ν β (ouRep D.ha (w : H2Space (refA ν β)).1 x) (ouRep D.ha (w : H2Space (refA ν β)).2 x) x) = _
      rw [← hu, ← hv]
      unfold hDensC hDens
      have e5 : (((famEw canonK canonK' ν β x * wDot canonK canonK' ν β x : ℝ) : ℂ) * u x +
          ((ν * rDot canonK canonK' ν β x : ℝ) : ℂ) * v x) / ((√(famEw canonK canonK' ν β x) : ℝ) : ℂ) =
          ((√(famEw canonK canonK' ν β x))⁻¹ : ℝ) *
            (((famEw canonK canonK' ν β x * wDot canonK canonK' ν β x : ℝ) : ℂ) * u x +
              ((ν * rDot canonK canonK' ν β x : ℝ) : ℂ) * v x) := by
        rw [Complex.ofReal_inv, div_eq_inv_mul]
      rw [e5, hL, map_add, hL, hL, div_eq_inv_mul]
    have hsq2 : ∀ x : ℝ, (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := fun x => by nlinarith [sq_nonneg (1 - x)]
    have maj : ∀ x : ℝ, gw (refA ν β) x * (1 + x) ^ 2 * (L (u x) ^ 2 + L (v x) ^ 2) ≤
        2 * ((‖u x‖ ^ 2 * gw (refA ν β) x + ‖v x‖ ^ 2 * gw (refA ν β) x) +
          (‖(x : ℂ) * u x‖ ^ 2 * gw (refA ν β) x + ‖(x : ℂ) * v x‖ ^ 2 * gw (refA ν β) x)) := by
      intro x
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have q : 0 ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2 := by positivity
      have h5 : (1 + x) ^ 2 * (L (u x) ^ 2 + L (v x) ^ 2) ≤ 2 * (1 + x ^ 2) * (‖u x‖ ^ 2 + ‖v x‖ ^ 2) :=
        mul_le_mul (hsq2 x) (add_le_add (hLs _) (hLs _)) (by positivity) (by positivity)
      have h6 := mul_le_mul_of_nonneg_left h5 (hgw x).le
      calc _ = gw (refA ν β) x * ((1 + x) ^ 2 * (L (u x) ^ 2 + L (v x) ^ 2)) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have iM : IntegrableOn (fun x : ℝ => 2 * ((‖u x‖ ^ 2 * gw (refA ν β) x + ‖v x‖ ^ 2 * gw (refA ν β) x) +
          (‖(x : ℂ) * u x‖ ^ 2 * gw (refA ν β) x + ‖(x : ℂ) * v x‖ ^ 2 * gw (refA ν β) x))) (Ioi 0) :=
      ((iu.add iv).add (ixu.add ixv)).const_mul 2
    have IM : ∫ x in Ioi (0 : ℝ), 2 * ((‖u x‖ ^ 2 * gw (refA ν β) x + ‖v x‖ ^ 2 * gw (refA ν β) x) +
          (‖(x : ℂ) * u x‖ ^ 2 * gw (refA ν β) x + ‖(x : ℂ) * v x‖ ^ 2 * gw (refA ν β) x)) =
        2 * ((‖(w : H2Space (refA ν β)).1‖ ^ 2 + ‖(w : H2Space (refA ν β)).2‖ ^ 2) + (X₁ ^ 2 + X₂ ^ 2)) := by
      rw [integral_const_mul, qu, qv, qxu, qxv, ← integral_add iu iv, ← integral_add ixu ixv]
      congr 1
      exact integral_add (iu.add iv) (ixu.add ixv)
    have cLu : ContinuousOn (fun x => L (u x)) (Ici 0) := L.continuous.comp_continuousOn cu
    have cLv : ContinuousOn (fun x => L (v x)) (Ici 0) := L.continuous.comp_continuousOn cv
    obtain ⟨r1, r2⟩ := hY (fun x => L (u x)) (fun x => L (v x)) S hS0
      (L.continuous.comp_aestronglyMeasurable hmu) (L.continuous.comp_aestronglyMeasurable hmv)
      (EnergyDom.int_dom iM ((((continuous_gw _).continuousOn.mul
        ((continuousOn_const.add continuousOn_id).pow 2)).mul ((cLu.pow 2).add (cLv.pow 2)))) fun x _ =>
          ⟨mul_nonneg (mul_nonneg (hgw x).le (sq_nonneg _)) (by positivity), maj x⟩)
      (fun x hx => ⟨(hL1 _).trans (hstrip x hx).1, (hL1 _).trans (hstrip x hx).2⟩)
    have efun : (fun x => gw (refA ν β) x * L (H x) ^ 2) =
        fun x => gw (famA canonK canonK' ν β) x * hDens canonK canonK' ν β (L (u x)) (L (v x)) x ^ 2 := by
      funext x; rw [hLH]; rfl
    rw [efun]
    refine ⟨r1, ?_⟩
    have b1 : √(∫ x in Ioi 0, gw (famA canonK canonK' ν β) x * famEw canonK canonK' ν β x * L (u x) ^ 2) ≤ ‖SE‖ := by
      refine EnergyDom.sqrt_int_le (norm_nonneg _) iSE (fun x _ => mul_nonneg (sq_nonneg _) (hgw x).le)
        (fun x hx => ?_) (le_of_eq qSE.symm)
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (D.prof.hE0 x), hEx x hx]
      have h5 : famEw canonK canonK' ν β x * L (u x) ^ 2 ≤ famEw canonK canonK' ν β x * ‖u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hLs _) (Real.exp_pos _).le
      have h6 := mul_le_mul_of_nonneg_right h5 (hgw x).le
      calc _ = famEw canonK canonK' ν β x * L (u x) ^ 2 * gw (refA ν β) x := by
            show gw (refA ν β) x * _ * _ = _; ring
        _ ≤ _ := h6
    have b2 : √(∫ x in Ioi 0, gw (famA canonK canonK' ν β) x * (1 + x) ^ 2 * (L (u x) ^ 2 + L (v x) ^ 2)) ≤
        2 * Z := by
      refine EnergyDom.sqrt_int_le (by positivity) iM (fun x _ => ?_) (fun x _ => maj x) ?_
      · have := (hgw x).le; positivity
      · rw [IM, hZ]
        have n1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (w : H2Space (refA ν β))) 2
        have n2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (w : H2Space (refA ν β))) 2
        nlinarith [mul_nonneg hW0 hX₁0, mul_nonneg hW0 hX₂0, mul_nonneg hX₁0 hX₂0, sq_nonneg X₁, sq_nonneg X₂]
    have b3 : 1 / Pm ^ 3 ≤ 8 / Dyn.refP ν β ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hPm0 3) (pow_pos hP0 3)]
      have := pow_le_pow_left₀ (by positivity : 0 ≤ Dyn.refP ν β / 2) sc1 3
      have e6 : (Dyn.refP ν β / 2) ^ 3 = Dyn.refP ν β ^ 3 / 8 := by ring
      rw [e6] at this; linarith
    have b4 : √(∫ x in Ioi 0, gw (famA canonK canonK' ν β) x *
        hDens canonK canonK' ν β (L (u x)) (L (v x)) x ^ 2) ≤ T := by
      refine r2.trans ?_
      have h7 : S + √(∫ x in Ioi 0, gw (famA canonK canonK' ν β) x * famEw canonK canonK' ν β x * L (u x) ^ 2) /
          √(√(famA canonK canonK' ν β)) ≤
          R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (w : H2Space (refA ν β)) := by
        rw [hy0]
        refine add_le_add le_rfl ?_
        have h8 : √(√(famA canonK canonK' ν β)) = refA ν β ^ (1 / 4 : ℝ) := sqrt_sqrt_eq ha0.le
        rw [h8, Real.rpow_neg ha0.le, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left b1 (inv_nonneg.mpr (Real.rpow_nonneg ha0.le _))
      have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 10 ^ 17 * (refA ν β + 1) ^ 5)
      have h10 := mul_le_mul b3 b2 (Real.sqrt_nonneg _) (by positivity)
      have h11 : 8 / Dyn.refP ν β ^ 3 * (2 * Z) = 16 / Dyn.refP ν β ^ 3 * Z := by ring
      rw [h11] at h10
      rw [hT]
      exact add_le_add h9 h10
    exact (Real.sqrt_le_left hT0).mp b4
  obtain ⟨r1, r2⟩ := key Complex.reCLM (fun r z => Complex.re_ofReal_mul r z) Complex.abs_re_le_norm
  obtain ⟨i1, i2⟩ := key Complex.imCLM (fun r z => Complex.im_ofReal_mul r z) Complex.abs_im_le_norm
  -- measurability
  have hEm : AEStronglyMeasurable (famEw canonK canonK' ν β) (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (famEw canonK canonK' ν β) (Ici 0) := (h4 β b4 ν hν).1.rexp
    exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hHm : AEStronglyMeasurable H (ouMeasure (refA ν β)) := by
    refine AEStronglyMeasurable.mono_ac haco ?_
    rw [hH, ← hu, ← hv]
    have m1 : AEMeasurable (fun x => ((famEw canonK canonK' ν β x * wDot canonK canonK' ν β x : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) := (Complex.measurable_ofReal.comp_aemeasurable
          (hEm.aemeasurable.mul hwm.aemeasurable))
    have m2 : AEMeasurable (fun x => ((ν * rDot canonK canonK' ν β x : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
      Complex.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul hrm.aemeasurable)
    have m3 : AEMeasurable (fun x => ((√(famEw canonK canonK' ν β x) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
      Complex.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable hEm.aemeasurable)
    exact (((m1.mul hmu.aemeasurable).add (m2.mul hmv.aemeasurable)).div m3).aestronglyMeasurable
  have hsum : (fun x => ‖H x‖ ^ 2 * gw (refA ν β) x) =
      fun x => gw (refA ν β) x * (H x).re ^ 2 + gw (refA ν β) x * (H x).im ^ 2 := by
    funext x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hmem : MemLp H 2 (ouMeasure (refA ν β)) := by
    rw [memLp_two_iff_integrable_sq_norm hHm]
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (r1.add i1).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, ENNReal.toReal_ofReal (ouW_pos (refA ν β) x).le]
    have h5 := congrFun hsum x
    rw [ouW_eq_gw]
    exact h5.symm
  refine ⟨hmem, ?_⟩
  obtain ⟨-, qH⟩ := EnergyDom.norm_sq_int hmem
  have hle : ‖R10.toLpOU (refA ν β) H‖ ≤ 2 * T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [qH, hsum]
    have e6 : ∫ x in Ioi (0 : ℝ), (gw (refA ν β) x * (H x).re ^ 2 + gw (refA ν β) x * (H x).im ^ 2) =
        (∫ x in Ioi (0 : ℝ), gw (refA ν β) x * (H x).re ^ 2) + ∫ x in Ioi (0 : ℝ), gw (refA ν β) x * (H x).im ^ 2 :=
      integral_add r1 i1
    rw [e6]
    have h5 := add_le_add r2 i2
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h5
    nlinarith [sq_nonneg T]
  refine hle.trans ?_
  rw [← hu, ← hv, ← hX₁, ← hX₂, ← hZ, hT]
  have ha15 : (refA ν β + 1) ^ 5 ≤ 32 * refA ν β ^ 5 := by
    have := pow_le_pow_left₀ (by positivity) (by linarith : refA ν β + 1 ≤ 2 * refA ν β) 5
    calc _ ≤ (2 * refA ν β) ^ 5 := this
      _ = _ := by ring
  have h7 : 2 * (10 ^ 17 * (refA ν β + 1) ^ 5) ≤ 10 ^ 19 * refA ν β ^ 5 := by nlinarith [pow_pos ha0 5]
  have h8 := mul_le_mul_of_nonneg_right h7 hy00
  have h9 : 2 * (16 / Dyn.refP ν β ^ 3 * Z) = 32 / Dyn.refP ν β ^ 3 * Z := by ring
  rw [mul_add, h9]
  refine add_le_add ?_ le_rfl
  calc _ = 2 * (10 ^ 17 * (refA ν β + 1) ^ 5) *
        R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (w : H2Space (refA ν β)) := by ring
    _ ≤ _ := h8

end ThermoBlowup.Exact
