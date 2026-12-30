/-
Copyright (c) 2026. All rights reserved.

# The fast eigenpair in the Hilbert normalization (Lemma `uc8:fast`)

* `dil_graph`: `‖x∂_xw‖ ≤ (4/a)(‖𝓛w‖ + 2M‖w‖)` for `ν ≥ 5/6`;
* `opDot_bound_family`: `‖𝓛̇w‖ ≤ 3‖x∂_xw‖ + 10¹⁴(a + 1)³P²‖w‖`;
* `fast_xnorm`: `‖xφ_f‖ ≤ C`;
* **`uc8_fast_family`**: Lemma `uc8:fast` for the constructed family.
-/
import ThermoBlowup.ExactFastRow

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-! ### The graph bound of the dilation -/

section Graph

variable {a ν : ℝ}

/-- A multiplier bounded by `B` on `(0, ∞)`. -/
lemma mult_op_le (M : Mult) {B : ℝ} (hB : ∀ x, 0 < x → |M.f x| ≤ B) (u : HSpace a) :
    ‖(M.op u : HSpace a)‖ ≤ B * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [M.op_ae u, ae_pos_ouMeasure a] with x h1 h2
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB x h2) (norm_nonneg _)

/-- A bounded continuous multiplier bounded by `B` on `(0, ∞)`. -/
lemma multOfBcf_le (ha : 0 < a) (g : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ) {B : ℝ}
    (hB : ∀ x : Ici (0 : ℝ), |g x| ≤ B) (u : HSpace a) : ‖(multOfBcfL ha g u : HSpace a)‖ ≤ B * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [multOfBcf_ae ha g u] with x h1
  have h2 : (multOfBcfL ha g u : ℝ → ℂ) x = (g ⟨max x 0, le_max_right x 0⟩ : ℂ) * u x := h1
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

/-- **The graph bound of the dilation**: `‖x∂_xw‖ ≤ (4/a)(‖𝓛w‖ + 2M‖w‖)` when `ν ≥ 5/6` and the multipliers of
`𝓛` are bounded by `M`. -/
lemma dil_graph (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν56 : 5 / 6 ≤ ν) (Vm β γ ρ : Mult) {M : ℝ}
    (hM : 0 ≤ M) (h1 : ∀ x, 0 < x → |Vm.f x| ≤ M) (h2 : ∀ x, 0 < x → |β.f x| ≤ M)
    (h3 : ∀ x, 0 < x → |γ.f x| ≤ M) (h4 : ∀ x, 0 < x → |ρ.f x| ≤ M)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    ‖dilProd ha w‖ ≤ 4 / a * (‖coupledLin ha hν1 hν2 Vm β γ ρ w‖ + 2 * M * ‖(w : H2Space a)‖) := by
  obtain ⟨u, hu⟩ : ∃ u : ouDomain ha, u = ⟨(w : H2Space a).1, (Submodule.mem_prod.mp w.2).1⟩ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ouDomain ha, v = ⟨(w : H2Space a).2, (Submodule.mem_prod.mp w.2).2⟩ := ⟨_, rfl⟩
  have eu : (u : HSpace a) = (w : H2Space a).1 := by rw [hu]
  have ev : (v : HSpace a) = (w : H2Space a).2 := by rw [hv]
  obtain ⟨g, hg⟩ : ∃ g, g = coupledLin ha hν1 hν2 Vm β γ ρ w := ⟨_, rfl⟩
  have g1 : g.1 = freeOpLin ha hν1 hν2 u + Vm.op (w : H2Space a).1 + β.op (w : H2Space a).2 := by
    rw [hg, hu]; rfl
  have g2 : g.2 = ouGen ha v + (γ.op (w : H2Space a).1 + ρ.op (w : H2Space a).2) := by
    rw [hg, hv]; rfl
  have n1 : ‖(w : H2Space a).1‖ ≤ ‖(w : H2Space a)‖ := norm_fst_le _
  have n2 : ‖(w : H2Space a).2‖ ≤ ‖(w : H2Space a)‖ := norm_snd_le _
  have m1 : ‖(Vm.op (w : H2Space a).1 : HSpace a)‖ ≤ M * ‖(w : H2Space a)‖ :=
    (mult_op_le Vm h1 _).trans (mul_le_mul_of_nonneg_left n1 hM)
  have m2 : ‖(β.op (w : H2Space a).2 : HSpace a)‖ ≤ M * ‖(w : H2Space a)‖ :=
    (mult_op_le β h2 _).trans (mul_le_mul_of_nonneg_left n2 hM)
  have m3 : ‖(γ.op (w : H2Space a).1 : HSpace a)‖ ≤ M * ‖(w : H2Space a)‖ :=
    (mult_op_le γ h3 _).trans (mul_le_mul_of_nonneg_left n1 hM)
  have m4 : ‖(ρ.op (w : H2Space a).2 : HSpace a)‖ ≤ M * ‖(w : H2Space a)‖ :=
    (mult_op_le ρ h4 _).trans (mul_le_mul_of_nonneg_left n2 hM)
  obtain ⟨T, hT⟩ : ∃ T, T = ‖g‖ + 2 * M * ‖(w : H2Space a)‖ := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have k1 : ‖freeOpLin ha hν1 hν2 u‖ ≤ T := by
    have e : freeOpLin ha hν1 hν2 u = g.1 - Vm.op (w : H2Space a).1 - β.op (w : H2Space a).2 := by
      rw [g1]; abel
    rw [e, hT]
    have := norm_sub_le (g.1 - Vm.op (w : H2Space a).1) (β.op (w : H2Space a).2)
    have h6 := norm_sub_le g.1 (Vm.op (w : H2Space a).1)
    have h7 := norm_fst_le g
    linarith
  have k2 : ‖ouGen ha v‖ ≤ T := by
    have e : ouGen ha v = g.2 - (γ.op (w : H2Space a).1 + ρ.op (w : H2Space a).2) := by rw [g2]; abel
    rw [e, hT]
    have := norm_sub_le g.2 (γ.op (w : H2Space a).1 + ρ.op (w : H2Space a).2)
    have h6 := norm_add_le (γ.op (w : H2Space a).1 : HSpace a) (ρ.op (w : H2Space a).2)
    have h7 := norm_snd_le g
    linarith
  have k3 : ‖ouGen ha u‖ ≤ 2 * T := by
    have h5 := freeOpLin_eq_ouGen_dilOp ha hν1 hν2 u
    have e : (ν : ℂ) • ouGen ha u = freeOpLin ha hν1 hν2 u + (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u := by
      rw [h5]; abel
    have h6 := congrArg norm e
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h6
    have h7 := norm_add_le (freeOpLin ha hν1 hν2 u) ((((1 - ν) * a : ℝ) : ℂ) • dilOp ha u)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) ha.le)] at h7
    have h8 := mul_le_mul_of_nonneg_left (norm_dilOp_le ha u) (mul_nonneg (by linarith : 0 ≤ 1 - ν) ha.le)
    have h9 : (1 - ν) * a * (2 / a * ‖ouGen ha u‖) = 2 * (1 - ν) * ‖ouGen ha u‖ := by field_simp
    rw [h9] at h8
    have h10 : 1 / 2 * ‖ouGen ha u‖ ≤ (3 * ν - 2) * ‖ouGen ha u‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have k4 : ‖dilOp ha u‖ ≤ 4 / a * T := by
    refine (norm_dilOp_le ha u).trans ?_
    calc 2 / a * ‖ouGen ha u‖ ≤ 2 / a * (2 * T) := mul_le_mul_of_nonneg_left k3 (by positivity)
      _ = 4 / a * T := by ring
  have k5 : ‖dilOp ha v‖ ≤ 4 / a * T := by
    refine (norm_dilOp_le ha v).trans ?_
    calc 2 / a * ‖ouGen ha v‖ ≤ 2 / a * T := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ ≤ 4 / a * T := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) ha.le) hT0
  have e : dilProd ha w = (dilOp ha u, dilOp ha v) := by rw [hu, hv]; rfl
  rw [e, ← hg, ← hT, Prod.norm_def]
  exact max_le k4 k5

end Graph

/-! ### The differentiated operator -/

set_option maxHeartbeats 1600000 in
/-- **`‖𝓛̇w‖ ≤ 3‖x∂_xw‖ + 10¹⁴(a + 1)³P²‖w‖`** for the constructed family. -/
theorem opDot_bound_family : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
    ∀ (D : ProfileCoupledData ν β (refA ν β)) (w : dom0Submodule D.ha),
      ‖opDot D w‖ ≤ 3 * ‖dilProd D.ha (dom0ToDom D.ha w)‖ +
        10 ^ 14 * (refA ν β + 1) ^ 3 * Dyn.refP ν β ^ 2 * ‖dom0Incl D.ha w‖ := by
  obtain ⟨β₁, h1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨β₂, h2⟩ := react_dot_family canonColdFamily
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, h4⟩ := family_a_mu_large canonColdFamily 1 (μ₀ := 1) one_pos
  refine ⟨max (max (β₁ + 1) β₂) (max β₃ β₄), fun ν hν β hβ D w => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
  have b1' : β₁ < β := by linarith
  have hβ0 : 0 < β := by have := (h3 β b3 ν hν).hβ; linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hA, hMu, -, hE, hR, -, hFW, hall⟩ := h1 ν hν
  obtain ⟨-, -, -, -, -, -, -, -, ⟨v1, v2, v3, -⟩, -, -, -, -, hval⟩ := hall β b1'.le
  obtain ⟨-, hμ0, hμ1⟩ := h4 β b4 ν hν
  obtain ⟨ξm, hξm, hmax, -, hdot⟩ := h2 β b2 ν hν
  have hfac := h3 β b3 ν hν
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hPs : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ≤ 2 * Dyn.refP ν β := by
    have e : ThermoBlowup.refP canonK canonK' ν β =
        asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
      unfold ThermoBlowup.refP asmP; rw [refWmax_eq hξm hmax]
    rw [← e]; exact hfac.hP.2
  have hPs0 : 0 ≤ asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := Real.sqrt_nonneg _
  obtain ⟨B, hB⟩ : ∃ B, B = 12 * 10 ^ 12 * (refA ν β + 1) ^ 3 * Dyn.refP ν β ^ 2 := ⟨_, rfl⟩
  have ha3 : 1 ≤ (refA ν β + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hP2 : 1 ≤ Dyn.refP ν β ^ 2 := one_le_pow₀ (by linarith)
  have hB1 : 12 * 10 ^ 12 ≤ B := by
    rw [hB, mul_assoc]
    exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le ha3 hP2)
  have hdot' : ∀ x, 0 ≤ x → |famEw canonK canonK' ν β x * wDot canonK canonK' ν β x| ≤ B ∧
      |ν * rDot canonK canonK' ν β x| ≤ B := by
    intro x hx
    have h5 := hdot x hx
    have h6 : 3 * 10 ^ 12 * (famA canonK canonK' ν β + 1) ^ 3 *
        asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 ≤ B := by
      have h7 : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 ≤ (2 * Dyn.refP ν β) ^ 2 :=
        pow_le_pow_left₀ hPs0 hPs 2
      rw [hB]
      have h8 : (0 : ℝ) ≤ 3 * 10 ^ 12 * (refA ν β + 1) ^ 3 := by positivity
      calc 3 * 10 ^ 12 * (famA canonK canonK' ν β + 1) ^ 3 *
            asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 ≤
          3 * 10 ^ 12 * (refA ν β + 1) ^ 3 * (2 * Dyn.refP ν β) ^ 2 := mul_le_mul_of_nonneg_left h7 h8
        _ = _ := by ring
    have h9 := abs_nonneg (famEw canonK canonK' ν β x * wDot canonK canonK' ν β x)
    have h10 := abs_nonneg (ν * rDot canonK canonK' ν β x)
    exact ⟨by linarith, by linarith⟩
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
  have hEpt : ∀ x : Ici (0 : ℝ), |β * deriv (ProfileC1.refEBcf canonK canonK' ν) β x| ≤ B := by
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
    have e2 : β * deriv (ProfileC1.refEBcf canonK canonK' ν) β x =
        famEw canonK canonK' ν β x * wDot canonK canonK' ν β x := by
      rw [e1]
      show β * (famEw canonK canonK' ν β x * deriv (fun t => ProfileC1.refW canonK canonK' ν t x) β) =
        famEw canonK canonK' ν β x * (β * deriv (fun t => ProfileC1.refW canonK canonK' ν t x) β)
      ring
    rw [e2]; exact (hdot' x x.2).1
  have hRpt : ∀ x : Ici (0 : ℝ), |β * deriv (ProfileC1.refRBcf canonK canonK' ν) β x| ≤ 2 * B := by
    intro x
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have d1 : HasDerivAt (fun t => ProfileC1.refRBcf canonK canonK' ν t x)
        (deriv (ProfileC1.refRBcf canonK canonK' ν) β x) β :=
      ev.hasFDerivAt.comp_hasDerivAt β hRd
    have heq : (fun t => ProfileC1.refRBcf canonK canonK' ν t x) =ᶠ[𝓝 β]
        fun t => ProfileC1.refR canonK canonK' ν t x := by
      filter_upwards [hnhds] with t ht; exact (hvals t ht x).2
    have e1 := (d1.congr_of_eventuallyEq heq.symm).deriv
    have e2 : β * deriv (ProfileC1.refRBcf canonK canonK' ν) β x = rDot canonK canonK' ν β x := by
      rw [← e1]; rfl
    rw [e2]
    have h5 := (hdot' x x.2).2
    rw [abs_mul, abs_of_pos hν0] at h5
    have h6 := mul_le_mul_of_nonneg_right hν.1 (abs_nonneg (rDot canonK canonK' ν β x))
    linarith
  obtain ⟨E', hE'⟩ : ∃ E', E' = deriv (ProfileC1.refEBcf canonK canonK' ν) β := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = deriv (ProfileC1.refRBcf canonK canonK' ν) β := ⟨_, rfl⟩
  have hdiv : ∀ {g C : ℝ}, |β * g| ≤ C → |g| ≤ C / β := fun {g C} h => by
    rw [abs_mul, abs_of_pos hβ0] at h
    rw [le_div_iff₀ hβ0]; linarith
  have hE1 : ∀ u : HSpace (refA ν β), ‖(β : ℂ) • (multOfBcfL D.ha E' u : HSpace (refA ν β))‖ ≤ B * ‖u‖ := by
    intro u
    have h5 := multOfBcf_le D.ha E' (B := B / β) (fun x => hdiv (by rw [hE']; exact hEpt x)) u
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ0]
    calc β * ‖(multOfBcfL D.ha E' u : HSpace (refA ν β))‖ ≤ β * (B / β * ‖u‖) :=
          mul_le_mul_of_nonneg_left h5 hβ0.le
      _ = B * ‖u‖ := by field_simp
  have hR1 : ∀ u : HSpace (refA ν β), ‖(β : ℂ) • (multOfBcfL D.ha R' u : HSpace (refA ν β))‖ ≤
      2 * B * ‖u‖ := by
    intro u
    have h5 := multOfBcf_le D.ha R' (B := 2 * B / β) (fun x => hdiv (by rw [hR']; exact hRpt x)) u
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ0]
    calc β * ‖(multOfBcfL D.ha R' u : HSpace (refA ν β))‖ ≤ β * (2 * B / β * ‖u‖) :=
          mul_le_mul_of_nonneg_left h5 hβ0.le
      _ = 2 * B * ‖u‖ := by field_simp
  obtain ⟨U, hU⟩ : ∃ U, U = dom0Incl D.ha w := ⟨_, rfl⟩
  have n1 : ‖U.1‖ ≤ ‖U‖ := norm_fst_le _
  have n2 : ‖U.2‖ ≤ ‖U‖ := norm_snd_le _
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB1
  have hμ' : |β * deriv (ProfileC1.refMu canonK canonK' ν) β| ≤ 9 := by
    refine v3.trans ?_
    have : ProfileC1.refMu canonK canonK' ν β ≤ 1 := hμ1
    linarith
  have hνi : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hν0 two_pos]; linarith [hν.1]
  have hM : ‖((β : ℝ) : ℂ) • physMultPertDeriv canonK canonK' ν D.ha β U‖ ≤ (9 + 4 * B) * ‖U‖ := by
    have e : physMultPertDeriv canonK canonK' ν D.ha β U =
        ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 - multOfBcfL D.ha E' U.1 +
            (-ν) • multOfBcfL D.ha R' U.2,
          ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2) := by
      rw [hE', hR']
      unfold physMultPertDeriv
      exact block2x2L_apply _ _ _ _ _
    rw [e, Prod.smul_mk, Prod.norm_def]
    have r1 : ∀ (c : ℝ) (x : HSpace (refA ν β)), c • x = (c : ℂ) • x := fun c x => rfl
    refine max_le ?_ ?_
    · show ‖(β : ℂ) • ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 - multOfBcfL D.ha E' U.1 +
            (-ν) • multOfBcfL D.ha R' U.2)‖ ≤ _
      have e2 : (β : ℂ) • ((deriv (ProfileC1.refMu canonK canonK' ν) β) • U.1 - multOfBcfL D.ha E' U.1 +
            (-ν) • multOfBcfL D.ha R' U.2) =
          ((β * deriv (ProfileC1.refMu canonK canonK' ν) β : ℝ) : ℂ) • U.1 -
            (β : ℂ) • multOfBcfL D.ha E' U.1 + ((-ν : ℝ) : ℂ) • ((β : ℂ) • multOfBcfL D.ha R' U.2) := by
        rw [r1, r1]; push_cast; module
      rw [e2]
      have h5 := norm_add_le (((β * deriv (ProfileC1.refMu canonK canonK' ν) β : ℝ) : ℂ) • U.1 -
            (β : ℂ) • multOfBcfL D.ha E' U.1) (((-ν : ℝ) : ℂ) • ((β : ℂ) • multOfBcfL D.ha R' U.2))
      have h6 := norm_sub_le (((β * deriv (ProfileC1.refMu canonK canonK' ν) β : ℝ) : ℂ) • U.1)
            ((β : ℂ) • multOfBcfL D.ha E' U.1)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at h6
      rw [norm_smul (((-ν : ℝ) : ℂ)), Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hν0] at h5
      have h7 : |β * deriv (ProfileC1.refMu canonK canonK' ν) β| * ‖U.1‖ ≤ 9 * ‖U‖ :=
        mul_le_mul hμ' n1 (norm_nonneg _) (by norm_num)
      have h8 : ‖(β : ℂ) • (multOfBcfL D.ha E' U.1 : HSpace (refA ν β))‖ ≤ B * ‖U‖ :=
        (hE1 U.1).trans (mul_le_mul_of_nonneg_left n1 hB0)
      have h9 : ν * ‖(β : ℂ) • (multOfBcfL D.ha R' U.2 : HSpace (refA ν β))‖ ≤ 2 * B * ‖U‖ := by
        have := (hR1 U.2).trans (mul_le_mul_of_nonneg_left n2 (by linarith : 0 ≤ 2 * B))
        calc ν * ‖(β : ℂ) • (multOfBcfL D.ha R' U.2 : HSpace (refA ν β))‖ ≤
            1 * ‖(β : ℂ) • (multOfBcfL D.ha R' U.2 : HSpace (refA ν β))‖ :=
              mul_le_mul_of_nonneg_right hν.2 (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact this
      have h10 : 0 ≤ B * ‖U‖ := mul_nonneg hB0 (norm_nonneg _)
      linarith
    · show ‖(β : ℂ) • (ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2)‖ ≤ _
      have e2 : (β : ℂ) • (ν⁻¹ • multOfBcfL D.ha E' U.1 + multOfBcfL D.ha R' U.2) =
          ((ν⁻¹ : ℝ) : ℂ) • ((β : ℂ) • multOfBcfL D.ha E' U.1) + (β : ℂ) • multOfBcfL D.ha R' U.2 := by
        rw [r1]; module
      rw [e2]
      have h5 := norm_add_le (((ν⁻¹ : ℝ) : ℂ) • ((β : ℂ) • multOfBcfL D.ha E' U.1))
        ((β : ℂ) • multOfBcfL D.ha R' U.2)
      rw [norm_smul (((ν⁻¹ : ℝ) : ℂ)), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hν0)] at h5
      have h8 : ν⁻¹ * ‖(β : ℂ) • (multOfBcfL D.ha E' U.1 : HSpace (refA ν β))‖ ≤ 2 * (B * ‖U‖) :=
        mul_le_mul hνi ((hE1 U.1).trans (mul_le_mul_of_nonneg_left n1 hB0)) (norm_nonneg _) (by norm_num)
      have h9 : ‖(β : ℂ) • (multOfBcfL D.ha R' U.2 : HSpace (refA ν β))‖ ≤ 2 * B * ‖U‖ :=
        (hR1 U.2).trans (mul_le_mul_of_nonneg_left n2 (by linarith : 0 ≤ 2 * B))
      have h10 : 0 ≤ ‖U‖ := norm_nonneg _
      linarith
  rw [opDot_apply, ← hU]
  have hda : |β * deriv (refA ν) β| ≤ 3 := by
    have e : deriv (refA ν) β = deriv (ProfileC1.refA canonK canonK' ν) β := rfl
    rw [e, abs_le]; constructor <;> linarith
  have h5 := norm_add_le (-((β * deriv (refA ν) β : ℝ) : ℂ) • dilProd D.ha (dom0ToDom D.ha w))
    (((β : ℝ) : ℂ) • physMultPertDeriv canonK canonK' ν D.ha β U)
  rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h5
  have h6 := mul_le_mul_of_nonneg_right hda (norm_nonneg (dilProd D.ha (dom0ToDom D.ha w)))
  have h7 : (9 + 4 * B) * ‖U‖ ≤ 10 ^ 14 * (refA ν β + 1) ^ 3 * Dyn.refP ν β ^ 2 * ‖U‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have e : 10 ^ 14 * (refA ν β + 1) ^ 3 * Dyn.refP ν β ^ 2 = 100 / 12 * B := by rw [hB]; ring
    rw [e]; linarith
  linarith

/-! ### The Gaussian moment of the fast column -/

/-- `‖xφ‖² ≤ C'` for a normalized column with `|φ(x)| ≤ CP(1 + x)`, `P ≤ e^a`. -/
lemma xnorm_bound {a C P : ℝ} (ha : 2 ≤ a) (hP0 : 0 < P) (hP : P ≤ Real.exp a) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfb : ∀ x, 0 < x → |f x| ≤ C * P * (1 + x)) (hgb : ∀ x, 0 < x → |g x| ≤ C * P * (1 + x))
    (h1 : (∫ x in Ioi (0 : ℝ), ouW a x * f x ^ 2) + ∫ x in Ioi (0 : ℝ), ouW a x * g x ^ 2 ≤ 1) :
    0 ≤ (∫ x in Ioi (0 : ℝ), ouW a x * (x ^ 2 * (f x ^ 2 + g x ^ 2))) ∧
    (∫ x in Ioi (0 : ℝ), ouW a x * (x ^ 2 * (f x ^ 2 + g x ^ 2))) ≤
      4 + 2 * C ^ 2 * Real.exp 4 * ∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hfb' : ∀ x, 0 < x → |f x| ≤ C * P * (1 + x) ^ 1 := fun x hx => by rw [pow_one]; exact hfb x hx
  have hgb' : ∀ x, 0 < x → |g x| ≤ C * P * (1 + x) ^ 1 := fun x hx => by rw [pow_one]; exact hgb x hx
  obtain ⟨i1, -⟩ := sq_int ha0 hf hfb'
  obtain ⟨i2, -⟩ := sq_int ha0 hg hgb'
  obtain ⟨i3, -⟩ := sq_int (b := 2) two_pos (g := fun x => x * (1 + x)) (A := 1) (k := 2)
    (by fun_prop) fun x hx => by
      rw [abs_of_pos (by positivity), one_mul]
      nlinarith
  have hw0 : ∀ b x, 0 ≤ ouW b x := fun b x => (Real.exp_pos _).le
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ouW a x * (x ^ 2 * (f x ^ 2 + g x ^ 2)) ≤
      4 * (ouW a x * f x ^ 2 + ouW a x * g x ^ 2) +
        2 * C ^ 2 * Real.exp 4 * (ouW 2 x * (x * (1 + x)) ^ 2) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have e0 : 0 ≤ 2 * C ^ 2 * Real.exp 4 * (ouW 2 x * (x * (1 + x)) ^ 2) := by
      have := hw0 2 x
      positivity
    have e1 : 0 ≤ ouW a x * f x ^ 2 := mul_nonneg (hw0 a x) (sq_nonneg _)
    have e2 : 0 ≤ ouW a x * g x ^ 2 := mul_nonneg (hw0 a x) (sq_nonneg _)
    rcases le_or_gt x 2 with hx2 | hx2
    · have h5 : x ^ 2 ≤ 4 := by nlinarith
      have h6 : ouW a x * (x ^ 2 * (f x ^ 2 + g x ^ 2)) = x ^ 2 * (ouW a x * f x ^ 2 + ouW a x * g x ^ 2) := by
        ring
      rw [h6]
      have := mul_le_mul_of_nonneg_right h5 (add_nonneg e1 e2)
      linarith
    · have h5 : f x ^ 2 ≤ (C * P * (1 + x)) ^ 2 := by
        rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb x hx0) 2
      have h6 : g x ^ 2 ≤ (C * P * (1 + x)) ^ 2 := by
        rw [← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb x hx0) 2
      have h7 : ouW a x * P ^ 2 ≤ Real.exp 4 * ouW 2 x := by
        have h8 : P ^ 2 ≤ Real.exp (2 * a) := by
          have := pow_le_pow_left₀ hP0.le hP 2
          rwa [← Real.exp_nat_mul] at this
        have h9 : ouW a x * Real.exp (2 * a) ≤ Real.exp 4 * ouW 2 x := by
          unfold ouW
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h10 : (4 : ℝ) ≤ x ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ a - 2)]
        exact (mul_le_mul_of_nonneg_left h8 (hw0 a x)).trans h9
      have h8 : ouW a x * (x ^ 2 * (f x ^ 2 + g x ^ 2)) ≤
          ouW a x * (x ^ 2 * (2 * (C * P * (1 + x)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (hw0 a x)
      have h9 : ouW a x * (x ^ 2 * (2 * (C * P * (1 + x)) ^ 2)) =
          2 * C ^ 2 * (x * (1 + x)) ^ 2 * (ouW a x * P ^ 2) := by ring
      have h10 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * C ^ 2 * (x * (1 + x)) ^ 2)
      have h11 : 2 * C ^ 2 * (x * (1 + x)) ^ 2 * (Real.exp 4 * ouW 2 x) =
          2 * C ^ 2 * Real.exp 4 * (ouW 2 x * (x * (1 + x)) ^ 2) := by ring
      linarith
  have i4 : IntegrableOn (fun x => 4 * (ouW a x * f x ^ 2 + ouW a x * g x ^ 2) +
        2 * C ^ 2 * Real.exp 4 * (ouW 2 x * (x * (1 + x)) ^ 2)) (Ioi 0) :=
    ((i1.add i2).const_mul 4).add (i3.const_mul _)
  have h0 : ∀ x, 0 ≤ ouW a x * (x ^ 2 * (f x ^ 2 + g x ^ 2)) := fun x => by
    have := hw0 a x
    positivity
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun x _ => h0 x, ?_⟩
  have h2 : (∫ x in Ioi (0 : ℝ), ouW a x * (x ^ 2 * (f x ^ 2 + g x ^ 2))) ≤
      ∫ x in Ioi (0 : ℝ), (4 * (ouW a x * f x ^ 2 + ouW a x * g x ^ 2) +
        2 * C ^ 2 * Real.exp 4 * (ouW 2 x * (x * (1 + x)) ^ 2)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall h0) i4 ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt)
  have h3 : (∫ x in Ioi (0 : ℝ), (4 * (ouW a x * f x ^ 2 + ouW a x * g x ^ 2) +
        2 * C ^ 2 * Real.exp 4 * (ouW 2 x * (x * (1 + x)) ^ 2))) =
      4 * ((∫ x in Ioi (0 : ℝ), ouW a x * f x ^ 2) + ∫ x in Ioi (0 : ℝ), ouW a x * g x ^ 2) +
        2 * C ^ 2 * Real.exp 4 * ∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2 := by
    have j1 : IntegrableOn (fun x => 4 * (ouW a x * f x ^ 2 + ouW a x * g x ^ 2)) (Ioi 0) :=
      (i1.add i2).const_mul 4
    have j2 : IntegrableOn (fun x => 2 * C ^ 2 * Real.exp 4 * (ouW 2 x * (x * (1 + x)) ^ 2)) (Ioi 0) :=
      i3.const_mul _
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_add i1 i2]
  linarith

/-! ### The multipliers of `𝓛` -/

/-- The four multipliers of `𝓛` are bounded by `200P²`. -/
theorem linOp_mult_bounds : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
    ∀ (D : ProfileCoupledData ν β (refA ν β)) (hν0 : 0 < ν) (x : ℝ), 0 < x →
      |D.prof.Vm.f x| ≤ 200 * Dyn.refP ν β ^ 2 ∧ |D.prof.Bm.f x| ≤ 200 * Dyn.refP ν β ^ 2 ∧
      |(D.prof.Cm hν0).f x| ≤ 200 * Dyn.refP ν β ^ 2 ∧ |(D.prof.Rm hν0).f x| ≤ 200 * Dyn.refP ν β ^ 2 := by
  obtain ⟨β₁, h1⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₂, h2⟩ := react_sup_family canonColdFamily
  obtain ⟨β₃, h3⟩ := family_a_mu_large canonColdFamily 1 (μ₀ := 1) one_pos
  refine ⟨max β₁ (max β₂ β₃), fun ν hν β hβ D hν0 x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨b1, b2, b3⟩ := hβ
  have hfac := h1 β b1 ν hν
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP2 : 1 ≤ Dyn.refP ν β ^ 2 := one_le_pow₀ (by linarith)
  obtain ⟨-, hμ0, hμ1⟩ := h3 β b3 ν hν
  obtain ⟨p1, p2, p3⟩ := prof_eval D hx
  have e1 : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
    unfold profEvalE Dyn.profW; rw [abs_of_pos hx]
  have e2 : Dyn.profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profF; rw [abs_of_pos hx]
  have hE0 : 0 < D.prof.E x := by rw [p1, e1]; exact Real.exp_pos _
  have hE1 : D.prof.E x ≤ 2 * Dyn.refP ν β ^ 2 := by
    have h5 := hfac.hd0 x
    rw [refW_eq_abs, abs_of_pos hx] at h5
    rw [p1, e1]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hfac.hEmax
  have hF0 : 0 ≤ D.prof.F x := D.prof.hF0 x
  have hF1 : D.prof.F x ≤ 100 * ν * Dyn.refP ν β ^ 2 := by
    rw [p2, e1, e2]; exact h2 β b2 ν hν x hx.le
  have hμ1' : refMu ν β ≤ 1 := hμ1
  have hμ0' : 0 < refMu ν β := hμ0
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [hν.1]
  have hνi0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |D.prof.μ - D.prof.E x| ≤ _
    rw [p3, abs_le]
    constructor <;> linarith
  · show |-D.prof.F x| ≤ _
    rw [abs_neg, abs_of_nonneg hF0]
    have : 100 * ν * Dyn.refP ν β ^ 2 ≤ 100 * 1 * Dyn.refP ν β ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hν.2]) (by linarith)
    linarith
  · show |ν⁻¹ * D.prof.E x| ≤ _
    rw [abs_of_pos (mul_pos hνi0 hE0)]
    have := mul_le_mul hνi hE1 hE0.le (by norm_num)
    linarith
  · show |ν⁻¹ * D.prof.F x| ≤ _
    rw [abs_of_nonneg (mul_nonneg hνi0.le hF0)]
    have h6 := mul_le_mul_of_nonneg_left hF1 hνi0.le
    have h7 : ν⁻¹ * (100 * ν * Dyn.refP ν β ^ 2) = 100 * Dyn.refP ν β ^ 2 := by field_simp
    linarith

/-- **`‖x∂_xw‖ ≤ (4/a)(‖𝓛w‖ + 400P²‖w‖)`** for the constructed family, `5/6 ≤ ν ≤ 1`. -/
theorem dil_family : ∃ β₁ : ℝ, ∀ ν ∈ Icc (5 / 6 : ℝ) 1, ∀ β ≥ β₁,
    ∀ (D : ProfileCoupledData ν β (refA ν β)) (w : (ouDomain D.ha).prod (ouDomain D.ha)),
      ‖dilProd D.ha w‖ ≤ 4 / refA ν β * (‖D.linOp w‖ +
        400 * Dyn.refP ν β ^ 2 * ‖(w : H2Space (refA ν β))‖) := by
  obtain ⟨β₁, h1⟩ := linOp_mult_bounds
  refine ⟨β₁, fun ν hν β hβ D w => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have h2 := h1 ν ⟨by linarith [hν.1], hν.2⟩ β hβ D hν0
  have h3 := dil_graph D.ha D.hν1 D.hν2 hν.1 D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0)
    (M := 200 * Dyn.refP ν β ^ 2) (by positivity) (fun x hx => (h2 x hx).1) (fun x hx => (h2 x hx).2.1)
    (fun x hx => (h2 x hx).2.2.1) (fun x hx => (h2 x hx).2.2.2) w
  refine h3.trans (le_of_eq ?_)
  congr 2
  ring

end ThermoBlowup.Exact
