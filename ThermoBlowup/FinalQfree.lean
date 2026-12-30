import ThermoBlowup.FinalQfreeAt

/-!
# Proposition `rc9:Qfree` for a named profile family

* **`rc9_Qfree_named`**: `rc9_Qfree_final_statement` for every profile family with the named eigenvalues.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact ThermoBlowup.EnergyDom
open ThermoBlowup.AgmonScalar

section Named

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Proposition `rc9:Qfree`** for every profile family with the named eigenvalues. -/
theorem rc9_Qfree_named (h : IsNamed PF lam) : rc9_Qfree_final_statement PF := by
  intro hν1 hν2 Np ch Cf cf ηh _ _ _
  refine ⟨301, by norm_num, fun C hCM => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
  have hL2 : ν⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ hν0 (by norm_num)]; norm_num; linarith
  obtain ⟨β₁, h1⟩ := EnergyDom.uc8_energy_pinned canonColdFamily (M := 150) le_rfl
  obtain ⟨β₂, h2⟩ := max_scale_facts
  obtain ⟨β₃, h3⟩ := fuelHyp_family
  obtain ⟨β₄, h4⟩ := qualHypQ_named h
  obtain ⟨β₅, h5⟩ := eventually_atTop.mp ((refA_tendsto hνI).eventually_ge_atTop (8 * (C.M + 2)))
  have hCM0 : 0 ≤ C.M := by linarith
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = ∑ k ∈ Finset.range (Np.deg + 1), Np.coeff k := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCp]; exact posPoly_sum_nonneg Np
  obtain ⟨N, hN⟩ := exists_posPoly_ge (10 ^ 10 + 20 * Cp * (C.M + 2)) (Np.deg + 5)
  refine ⟨N, max βmin (max (max β₁ β₂) (max (max β₃ β₄) β₅)), le_max_left _ _, fun β hβ hb hprof => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, ⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := hb
  refine ⟨fun j _ => h4 β hβ b4 j, ?_⟩
  obtain ⟨ξm, hξm, hmax, hU⟩ := h1 β b1 ν hν1 hν2
  obtain ⟨ha5, hP8, ⟨hlogP, hlogU, hexpP⟩, hscale⟩ := h2 β b2 ν hνI
  obtain ⟨hEc, hFc, -⟩ := h3 β b3 ν hνI (PF.coupled β hβ)
  obtain ⟨sc1, sc2⟩ := hscale ξm hξm hmax
  have haM : 8 * (C.M + 2) ≤ refA ν β := h5 β b5
  have hgw1 : Dyn.refP ν β * gw (refA ν β) 1 ≤ Np.eval (refA ν β) := hprof.1.2.1
  intro l Y hl g Yu Yv gu gv hint nY nY0 nxY H1 Hx2
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  -- a point outside the spectrum
  have hz₀ : ((PF.five β hβ).eig .fast : ℂ) + ((PF.five β hβ).rad .fast : ℂ) ∈ nonEig (PF.coupled β hβ).linOp := by
    refine sphere_sub (PF.five β hβ) .fast ?_
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ((PF.five β hβ).hrad_pos .fast)]
  -- the scale
  have hMP : C.M * refA ν β + 2 ≤ Dyn.refP ν β := by
    have q1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ refA ν β / 2 by linarith)
    have q2 : refA ν β * (8 * (C.M + 2)) ≤ refA ν β * refA ν β := mul_le_mul_of_nonneg_left haM (by linarith)
    nlinarith
  have hU' : UC8Energy 150 (refA ν β) ν (PF.coupled β hβ).prof.μ
      (asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm) (PF.coupled β hβ).prof.E
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) := by
    rw [(PF.coupled β hβ).hμ_eq, (PF.coupled β hβ).hE_eq]; exact hU
  have hEP : ∀ x, 0 ≤ x → (PF.coupled β hβ).prof.E x ≤
      asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 / 2 := by
    intro x hx
    have e1 : (PF.coupled β hβ).prof.E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
      rw [(PF.coupled β hβ).hE_eq]; unfold profE; rw [max_eq_left hx]
    have e2 : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 =
        2 * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) / ν := by
      unfold asmP; rw [Real.sq_sqrt (by positivity)]
    rw [e1, e2]
    have h6 := Real.exp_le_exp.mpr (hmax x hx)
    have h7 : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) ≤
        ν⁻¹ * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hL1
    calc _ ≤ _ := h6
      _ ≤ _ := h7
      _ = _ := by field_simp
  have hNe : 10 ^ 10 * refA ν β ^ 4 + 20 * Np.eval (refA ν β) * (C.M * refA ν β + 2) ≤ N.eval (refA ν β) := by
    refine le_trans ?_ (hN (refA ν β) (by linarith))
    have q1 : Np.eval (refA ν β) ≤ Cp * refA ν β ^ Np.deg := by rw [hCp]; exact posPoly_eval_le Np ha1
    have q2 : C.M * refA ν β + 2 ≤ (C.M + 2) * refA ν β := by linarith
    have q3 : 0 ≤ C.M * refA ν β + 2 := by positivity
    have q4 : Np.eval (refA ν β) * (C.M * refA ν β + 2) ≤ Cp * refA ν β ^ Np.deg * ((C.M + 2) * refA ν β) :=
      mul_le_mul q1 q2 q3 (by positivity)
    have q5 : refA ν β ^ (Np.deg + 1) ≤ refA ν β ^ (Np.deg + 5) := pow_le_pow_right₀ ha1 (by omega)
    have q6 : refA ν β ^ 4 ≤ refA ν β ^ (Np.deg + 5) := pow_le_pow_right₀ ha1 (by omega)
    have q7 : Cp * (C.M + 2) * refA ν β ^ (Np.deg + 1) ≤ Cp * (C.M + 2) * refA ν β ^ (Np.deg + 5) :=
      mul_le_mul_of_nonneg_left q5 (by positivity)
    have q8 : Cp * refA ν β ^ Np.deg * ((C.M + 2) * refA ν β) = Cp * (C.M + 2) * refA ν β ^ (Np.deg + 1) := by
      rw [pow_succ]; ring
    rw [q8] at q4
    calc _ ≤ 10 ^ 10 * refA ν β ^ (Np.deg + 5) + 20 * (Cp * (C.M + 2) * refA ν β ^ (Np.deg + 5)) := by linarith
      _ = _ := by ring
  exact qfree_at (PF.coupled β hβ) hν1 hν2 hEc hFc (f := asmF canonK canonK' β ν (mZero canonK canonK' β ν))
    (fun x hx => by rw [(PF.coupled β hβ).hF_eq, (PF.coupled β hβ).hE_eq]; dsimp only; rw [max_eq_left hx]) hU' hz₀ ha5
    hP8 hlogP hlogU sc1 sc2 hCM hMP hEP hgw1 (E := profEvalE ν β)
    (fun x hx => by rw [(PF.coupled β hβ).hE_eq]; exact profEvalE_eq_profE hx) hl Y hNe rfl rfl rfl rfl hint

end Named

end ThermoBlowup.Dyn.Final
