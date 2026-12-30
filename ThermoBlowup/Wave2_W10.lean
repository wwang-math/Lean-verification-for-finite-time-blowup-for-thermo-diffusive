/-
Copyright (c) 2026. All rights reserved.

# Track W, File 10: Differentiated Cold Fuel & Sharp Diagonal Amplitude Connection (`ampdiagv4:cold`, `ampdiagv4:theorem`)

Full unconditional formalization for the constructed family (`ColdFamily K K'`) of:

1. **Lemma `ampdiagv4:cold`** (`ampdiagv4_cold_family`, `paper.txt` lines 15428–15512):
   - Natural-weight differentiated cold fuel bound on the wide logarithmic cold cut
     `x_c = stripX Ps (-(100 * log Ps))`:
     `∀ x ∈ Icc 0 x_c, gw (a / ν) x * ‖ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).1 x‖ ≤ C_cold * (a + 1) ^ k_cold * Pr.μ`.
   - Proved directly from the differentiated first eigen-equation in the fixed operator domain,
     `FuelClassical.commonOp_classical_ae`, `cold_volterra_sup_bound` (`Wave2_W9`),
     `physOpDomDerivFstReacRep_ae_eq` (`Wave2_W9`), `CentralSp7.centralspacev4_variation_family`,
     `ampparamv4_lambda_family` (`Wave2_W8`), and `ampdiagv4_column_family` (`Wave2_W9`).

2. **Theorem `ampdiagv4:theorem`** (`ampdiagv4_theorem_family`, `paper.txt` lines 15514–15566):
   - Sharp physical diagonal amplitude connection in the fixed physical core normalization:
     `‖ψ_amp (dom0Incl ha (β • deriv φ_amp_dom β))‖ ≤ C_diag * (a + 1) ^ k_diag * Pr.μ * Pstar a`.
   - Equivalent physical dual functional derivative statement with `ℓ_amp(t) := (dom0EvalU0 ha).comp (Pi_amp_dom t)`:
     `ContDiffOn ℝ 1 ℓ_amp (ball β δ)`, `ℓ_amp β = ψ_amp`, exact cancellation
     `(β • deriv ℓ_amp β) φ_amp + ψ_amp (dom0Incl ha (β • deriv φ_amp_dom β)) = 0`, and
     `‖(β • deriv ℓ_amp β) φ_amp‖ ≤ C_diag * (a + 1) ^ k_diag * Pr.μ * Pstar a`.
-/
import ThermoBlowup.Wave2_W9

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Wave2

/-! ### Section 1: Lemma `ampdiagv4:cold` -/

section AmpDiagCold

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- Point-level natural-weight Volterra estimate for the differentiated cold fuel
(`ampdiagv4:cold`), keeping `ampdiagv4_cold_family` concise and fast. -/
lemma ampdiagv4_cold_at {K K' : ℝ → ℝ → ℝ}
    {a ν β₁ β Ps x_c Cq lamA lamAdot C_lam C_tv2 C_nat C_R C_col : ℝ}
    {k_lam k_col : ℕ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hβ_lt : β₁ < β)
    (hPs1 : 1 ≤ Ps) (hxc0 : 0 ≤ x_c) (hxc1 : x_c ≤ 1)
    (_hCq0 : 0 < Cq) (hCq_Ps : Cq ≤ Ps)
    (hClam0 : 0 ≤ C_lam) (hCtv0 : 0 ≤ C_tv2) (hCnat0 : 0 ≤ C_nat) (hCR0 : 0 ≤ C_R) (hCcol0 : 0 ≤ C_col)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hf_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (ha_vel : |β * deriv (ProfileC1.refA K K' ν) β| ≤ 21 / 10)
    (hμ_vel : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 * ProfileC1.refMu K K' ν β)
    {Pr : CoupledProfile}
    (hPrEc : Continuous Pr.E) (hPrFc : Continuous Pr.F)
    (hPrE_eq : ∀ x, 0 < x → Pr.E x = ProfileC1.refE K K' ν β x)
    (hPrμ_eq : Pr.μ = ProfileC1.refMu K K' ν β)
    (hPrμ0 : 0 < Pr.μ) (hPrμ1 : Pr.μ ≤ 1)
    (hE_xc : ∀ s ∈ Icc 0 x_c, Pr.E s ≤ Cq * Ps ^ 2 * (Ps ^ 100)⁻¹)
    (hF_xc : ∀ s ∈ Icc 0 x_c, Pr.F s ≤ Cq * Ps ^ 3 * (Ps ^ 100)⁻¹)
    (hPs_mu : Ps ^ (-(3 : ℝ)) ≤ 10 ^ 5 * Pr.μ)
    (hlamA1 : |lamA| ≤ 1)
    (hlamAdot : |lamAdot| ≤ C_lam * (a + 1) ^ k_lam * Pr.μ)
    {φA : (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)).prod
      (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800))}
    {φdot : dom0Submodule (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)}
    {BφA : Lp ℂ 2 (ouMeasure a)}
    (hdiff_eig : β • physOpDomDeriv K K' ν (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) β
        (dom0OfDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φA) +
      coupledOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) hν1 hν2.le
        Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
        (dom0ToDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot) =
      (lamAdot : ℂ) • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) +
        (lamA : ℂ) • dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot)
    (hdiff_u0 : dom0EvalU0 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot = 0)
    (hu_xc : ∀ s ∈ Icc 0 x_c, ‖ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
      (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 s‖ ≤ 1 + C_tv2 * (a + 1) ^ 28)
    (hu'_xc : ∀ s ∈ Icc 0 x_c, gw (a / ν) s * ‖ouRepD (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
      (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 s‖ ≤ C_nat * (a + 1) ^ 35 * Pr.μ)
    (hBφA_ae : (BφA : ℝ → ℂ) =ᵐ[ouMeasure a]
      reactionDerivFactor K K' ν β
        (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
        (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2))
    (hBn : ‖BφA‖ ≤ C_R * (a + 1) ^ 26)
    (hφdot_n : ‖dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot‖ ≤
      C_col * (a + 1) ^ k_col) :
    ∀ x ∈ Icc 0 x_c,
      gw (a / ν) x * ‖ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
        (dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot).1 x‖ ≤
        (4 * ((21 / 10) * C_nat + (C_lam + 9) * (1 + C_tv2)) + 16 * 10 ^ 5 * (C_R + C_col)) *
          (a + 1) ^ (max (max 35 (k_lam + 28)) (max 26 k_col)) * Pr.μ := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha800
  have ha1_le : 1 ≤ a := by linarith only [ha800]
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hPs0 : 0 < Ps := lt_of_lt_of_le one_pos hPs1
  let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  let φdot_D := dom0ToDom ha φdot
  let udot : ouDomain ha := ⟨(dom0Incl ha φdot).1, (Submodule.mem_prod.mp φdot_D.2).1⟩
  let vdot : ouDomain ha := ⟨(dom0Incl ha φdot).2, (Submodule.mem_prod.mp φdot_D.2).2⟩
  let φA1 : ouDomain ha := ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
  let Ldot_φA : H₀ := β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA)
  -- Step 1: Identify `commonOp udot =ᵐ[ouMeasure a] f` with continuous `f` on `Ici 0`
  let f : ℝ → ℂ := fun x =>
    (lamA : ℂ) * ouRep ha udot.1 x + (lamAdot : ℂ) * ouRep ha φA1.1 x -
      physOpDomDerivFstRep K K' ν β ha φA x + (Pr.F x : ℂ) * ouRep ha vdot.1 x
  have hudot_c : ContinuousOn (ouRep ha udot.1) (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha udot)).1
  have hudot'_c : ContinuousOn (ouRepD ha udot.1) (Ici 0) := (ouRep_domain ha udot).1
  have hvdot_c : ContinuousOn (ouRep ha vdot.1) (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha vdot)).1
  have hφA1_c : ContinuousOn (ouRep ha φA1.1) (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha φA1)).1
  have hφA1'_c : ContinuousOn (ouRepD ha φA1.1) (Ici 0) := (ouRep_domain ha φA1).1
  have hfc : ContinuousOn f (Ici 0) :=
    (((continuousOn_const.mul hudot_c).add (continuousOn_const.mul hφA1_c)).sub
      (continuousOn_physOpDomDerivFstRep K K' ν β ha φA)).add
      ((Complex.continuous_ofReal.comp hPrFc).continuousOn.mul hvdot_c)
  have hVmc : Continuous Pr.Vm.f := continuous_const.sub hPrEc
  have hcom : commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound udot =
      (lamA : ℂ) • udot.1 + (lamAdot : ℂ) • φA1.1 - Ldot_φA.1 - Pr.Bm.op vdot.1 := by
    have h1 := congrArg Prod.fst hdiff_eig
    change Ldot_φA.1 + (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound udot +
      Pr.Bm.op vdot.1) = (lamAdot : ℂ) • φA1.1 + (lamA : ℂ) • udot.1 at h1
    have h2 : commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound udot +
        Pr.Bm.op vdot.1 = (lamA : ℂ) • udot.1 + (lamAdot : ℂ) • φA1.1 - Ldot_φA.1 := by
      rw [eq_sub_iff_add_eq]; rw [add_comm ((lamA : ℂ) • udot.1)]; rw [add_comm] at h1; exact h1
    exact eq_sub_of_add_eq h2
  have hcom_ae : (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound udot : ℝ → ℂ)
      =ᵐ[ouMeasure a] f := by
    rw [hcom]
    filter_upwards [
      Lp.coeFn_sub ((lamA : ℂ) • udot.1 + (lamAdot : ℂ) • φA1.1 - Ldot_φA.1) (Pr.Bm.op vdot.1),
      Lp.coeFn_sub ((lamA : ℂ) • udot.1 + (lamAdot : ℂ) • φA1.1) Ldot_φA.1,
      Lp.coeFn_add ((lamA : ℂ) • udot.1) ((lamAdot : ℂ) • φA1.1),
      Lp.coeFn_smul (lamA : ℂ) udot.1, Lp.coeFn_smul (lamAdot : ℂ) φA1.1,
      Pr.Bm.op_ae vdot.1, physOpDomDeriv_fst_ae K K' ν β ha φA,
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha udot)).2.1,
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha vdot)).2.1,
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha φA1)).2.1] with
      x hs1 hs2 ha1' hsm1 hsm2 hbm hld hu hv hA
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, ha1', Pi.add_apply, hsm1, Pi.smul_apply,
      hsm2, Pi.smul_apply, hbm, hld, hu, hv, hA, smul_eq_mul, smul_eq_mul]
    change _ - ((-Pr.F x : ℝ) : ℂ) * ouRep ha vdot.1 x = f x
    simp only [f, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
  -- Step 2: Decompose `f x - Vm x * u̇ x = c_R x * u̇ x + g0_C x + gR_C x`
  let c_R : ℝ → ℝ := fun x => lamA - Pr.μ + Pr.E x
  let g0_C : ℝ → ℂ := fun x =>
    ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha φA1.1 x) +
      ((lamAdot - β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) * ouRep ha φA1.1 x
  let gR_C : ℝ → ℂ := fun x =>
    physOpDomDerivFstReacRep K K' ν β ha φA x + (Pr.F x : ℂ) * ouRep ha vdot.1 x
  have hf_decomp : ∀ x, f x - (Pr.Vm.f x : ℂ) * ouRep ha udot.1 x =
      (c_R x : ℂ) * ouRep ha udot.1 x + g0_C x + gR_C x := fun x => by
    simp only [f, c_R, g0_C, gR_C, physOpDomDerivFstRep]
    change _ - ((Pr.μ - Pr.E x : ℝ) : ℂ) * _ = _
    push_cast; ring
  have hcR_c : ContinuousOn c_R (Icc 0 x_c) :=
    (continuousOn_const.add hPrEc.continuousOn).mono Icc_subset_Ici_self
  have hg0_c : ContinuousOn g0_C (Icc 0 x_c) :=
    ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul hφA1'_c)).add
      (continuousOn_const.mul hφA1_c)).mono Icc_subset_Ici_self
  have hgR_c : ContinuousOn gR_C (Icc 0 x_c) :=
    ((continuousOn_physOpDomDerivFstReacRep K K' ν β ha φA).add
      ((Complex.continuous_ofReal.comp hPrFc).continuousOn.mul hvdot_c)).mono Icc_subset_Ici_self
  -- Cold smallness of `Pr.E` and `Pr.F` on `Icc 0 x_c`
  have hE_le_inv97 : ∀ s ∈ Icc 0 x_c, Pr.E s ≤ Ps ^ (-(97 : ℝ)) := fun s hs => by
    have h1 := hE_xc s hs
    have h2 : Cq * Ps ^ 2 * (Ps ^ 100)⁻¹ ≤ Ps ^ (-(97 : ℝ)) := by
      have hpow : (Ps ^ 100)⁻¹ = Ps ^ (-(100 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hPs0.le]; norm_num
      rw [hpow]
      calc Cq * Ps ^ 2 * Ps ^ (-(100 : ℝ)) ≤ Ps * Ps ^ 2 * Ps ^ (-(100 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCq_Ps (sq_nonneg _))
              (Real.rpow_nonneg hPs0.le _)
        _ = Ps ^ (3 : ℝ) * Ps ^ (-(100 : ℝ)) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = Ps ^ (-(97 : ℝ)) := by rw [← Real.rpow_add hPs0]; norm_num
    exact h1.trans h2
  have hF_le_inv96 : ∀ s ∈ Icc 0 x_c, Pr.F s ≤ Ps ^ (-(96 : ℝ)) := fun s hs => by
    have h1 := hF_xc s hs
    have h2 : Cq * Ps ^ 3 * (Ps ^ 100)⁻¹ ≤ Ps ^ (-(96 : ℝ)) := by
      have hpow : (Ps ^ 100)⁻¹ = Ps ^ (-(100 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hPs0.le]; norm_num
      rw [hpow]
      calc Cq * Ps ^ 3 * Ps ^ (-(100 : ℝ)) ≤ Ps * Ps ^ 3 * Ps ^ (-(100 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCq_Ps (by positivity))
              (Real.rpow_nonneg hPs0.le _)
        _ = Ps ^ (4 : ℝ) * Ps ^ (-(100 : ℝ)) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = Ps ^ (-(96 : ℝ)) := by rw [← Real.rpow_add hPs0]; norm_num
    exact h1.trans h2
  have hPs_inv97_le6 : Ps ^ (-(97 : ℝ)) ≤ (Ps ^ (-(3 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast (Ps ^ (-(3 : ℝ))) 2, ← Real.rpow_mul hPs0.le]
    exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
  have hPs_inv96_le3 : Ps ^ (-(96 : ℝ)) ≤ Ps ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
  have hcR_bd : ∀ s ∈ Icc 0 x_c, |c_R s| ≤ 4 := fun s hs => by
    have h1 := abs_le.mp hlamA1
    have hE1 : Pr.E s ≤ 1 := (hE_le_inv97 s hs).trans
      ((Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num : -(97 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _))
    have hE0 := Pr.hE0 s
    exact abs_le.mpr ⟨by linarith only [h1.1, hPrμ1, hE0], by linarith only [h1.2, hPrμ0, hE1]⟩
  -- Step 3: Natural-weight bound on `g0_C`
  let k_0 : ℕ := max 35 (k_lam + 28)
  let M0 : ℝ := ((21 / 10) * C_nat + (C_lam + 9) * (1 + C_tv2)) * (a + 1) ^ k_0 * Pr.μ
  have hM0_nn : 0 ≤ M0 := by positivity
  have hg0_bd : ∀ s ∈ Icc 0 x_c, gw (a / ν) s * ‖g0_C s‖ ≤ M0 := fun s hs => by
    have hμv : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 * Pr.μ := by
      rw [hPrμ_eq]; exact hμ_vel
    have hcoef2 : |lamAdot - β * deriv (ProfileC1.refMu K K' ν) β| ≤
        (C_lam + 9) * (a + 1) ^ k_lam * Pr.μ := by
      have hp1 : (1 : ℝ) ≤ (a + 1) ^ k_lam := one_le_pow₀ ha1
      calc |lamAdot - β * deriv (ProfileC1.refMu K K' ν) β|
          ≤ |lamAdot| + |β * deriv (ProfileC1.refMu K K' ν) β| := abs_sub _ _
        _ ≤ C_lam * (a + 1) ^ k_lam * Pr.μ + 9 * Pr.μ := add_le_add hlamAdot hμv
        _ ≤ C_lam * (a + 1) ^ k_lam * Pr.μ + 9 * (a + 1) ^ k_lam * Pr.μ :=
            add_le_add le_rfl (by nlinarith only [hp1, hPrμ0])
        _ = (C_lam + 9) * (a + 1) ^ k_lam * Pr.μ := by ring
    have hgw1 : gw (a / ν) s ≤ 1 := gw_le_one' (by positivity) s
    have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2.trans hxc1
    have h1 : gw (a / ν) s * ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) *
        ((s : ℂ) * ouRepD ha φA1.1 s)‖ ≤ (21 / 10) * C_nat * (a + 1) ^ k_0 * Pr.μ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hp : (a + 1) ^ 35 ≤ (a + 1) ^ k_0 := pow_le_pow_right₀ ha1 (le_max_left _ _)
      calc gw (a / ν) s * (|β * deriv (ProfileC1.refA K K' ν) β| * (|s| * ‖ouRepD ha φA1.1 s‖))
          = |β * deriv (ProfileC1.refA K K' ν) β| * |s| * (gw (a / ν) s * ‖ouRepD ha φA1.1 s‖) := by ring
        _ ≤ ((21 / 10) * 1) * (C_nat * (a + 1) ^ 35 * Pr.μ) :=
            mul_le_mul (mul_le_mul ha_vel hs1 (abs_nonneg _) (by norm_num)) (hu'_xc s hs)
              (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) (by positivity)
        _ = (21 / 10) * C_nat * (a + 1) ^ 35 * Pr.μ := by ring
        _ ≤ (21 / 10) * C_nat * (a + 1) ^ k_0 * Pr.μ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPrμ0.le
    have h2 : gw (a / ν) s * ‖((lamAdot - β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) *
        ouRep ha φA1.1 s‖ ≤ (C_lam + 9) * (1 + C_tv2) * (a + 1) ^ k_0 * Pr.μ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hu1 : ‖ouRep ha φA1.1 s‖ ≤ (1 + C_tv2) * (a + 1) ^ 28 := by
        have hp28 : (1 : ℝ) ≤ (a + 1) ^ 28 := one_le_pow₀ ha1
        linarith only [hu_xc s hs, hp28]
      have hp : (a + 1) ^ (k_lam + 28) ≤ (a + 1) ^ k_0 := pow_le_pow_right₀ ha1 (le_max_right _ _)
      calc gw (a / ν) s * (|lamAdot - β * deriv (ProfileC1.refMu K K' ν) β| * ‖ouRep ha φA1.1 s‖)
          ≤ 1 * (((C_lam + 9) * (a + 1) ^ k_lam * Pr.μ) * ((1 + C_tv2) * (a + 1) ^ 28)) :=
            mul_le_mul hgw1 (mul_le_mul hcoef2 hu1 (norm_nonneg _) (by positivity))
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one
        _ = (C_lam + 9) * (1 + C_tv2) * ((a + 1) ^ k_lam * (a + 1) ^ 28) * Pr.μ := by ring
        _ = (C_lam + 9) * (1 + C_tv2) * (a + 1) ^ (k_lam + 28) * Pr.μ := by rw [← pow_add]
        _ ≤ (C_lam + 9) * (1 + C_tv2) * (a + 1) ^ k_0 * Pr.μ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPrμ0.le
    calc gw (a / ν) s * ‖g0_C s‖
        ≤ gw (a / ν) s * (‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) * ((s : ℂ) * ouRepD ha φA1.1 s)‖ +
            ‖((lamAdot - β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) * ouRep ha φA1.1 s‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (gw_pos _ _).le
      _ = gw (a / ν) s * ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) * ((s : ℂ) * ouRepD ha φA1.1 s)‖ +
            gw (a / ν) s * ‖((lamAdot - β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) * ouRep ha φA1.1 s‖ := by ring
      _ ≤ M0 := (add_le_add h1 h2).trans_eq (by simp only [M0]; ring)
  -- Step 4: Weighted `L²(ouMeasure a)` bound on `gR_C` over `Ioc 0 x_c`
  let k_R : ℕ := max 26 k_col
  let MR : ℝ := 2 * 10 ^ 5 * (C_R + C_col) * (a + 1) ^ k_R * Pr.μ
  have hMR_nn : 0 ≤ MR := by positivity
  have hgR_L2 : Real.sqrt (∫ s in Ioc 0 x_c, gw a s * ‖gR_C s‖ ^ 2) ≤ MR := by
    -- Helper: `IntegrableOn (gw a s * ‖g s‖^2) (Ioi 0)` and integral equals `‖g‖^2`
    have hou_sq : ∀ g : Lp ℂ 2 (ouMeasure a),
        IntegrableOn (fun s => gw a s * ‖(g : ℝ → ℂ) s‖ ^ 2) (Ioi 0) ∧
        ∫ s in Ioi 0, gw a s * ‖(g : ℝ → ℂ) s‖ ^ 2 = ‖g‖ ^ 2 := fun g => by
      have h1 : Integrable (fun s => ‖(g : ℝ → ℂ) s‖ ^ 2) (ouMeasure a) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      unfold ouMeasure at h1
      rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
      have h1' : IntegrableOn (fun s => ‖(g : ℝ → ℂ) s‖ ^ 2 * (ENNReal.ofReal (ouW a s)).toReal) (Ioi 0) :=
        ⟨h1.1, h1.2⟩
      have hint : IntegrableOn (fun s => gw a s * ‖(g : ℝ → ℂ) s‖ ^ 2) (Ioi 0) := by
        refine h1'.congr_fun (fun s _ => ?_) measurableSet_Ioi
        dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a s).le,
          show ouW a s = gw a s by unfold ouW gw; congr 1; ring, mul_comm]
      refine ⟨hint, ?_⟩
      rw [norm_sq_eq_integral, integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [show ouW a s = gw a s by unfold ouW gw; congr 1; ring]
    have hCr1 : ((R10.burnSource ν Pr BφA).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => -((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x := by
      rw [R10.burnSource_fst]
      filter_upwards [Lp.coeFn_neg (Pr.SE.op BφA), Pr.SE.op_ae BφA,
        ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hn hop hpos
      rw [hn, Pi.neg_apply, hop]
      change -(((Real.sqrt (Pr.E x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x) = _
      rw [hPrE_eq x hpos, neg_mul]
    have hCr2 : ((R10.burnSource ν Pr BφA).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x := by
      rw [R10.burnSource_snd]
      filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op BφA), Pr.SE.op_ae BφA,
        ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hs hop hpos
      rw [hs, Pi.smul_apply, hop, smul_eq_mul]
      change (ν : ℂ)⁻¹ * (((Real.sqrt (Pr.E x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x) = _
      rw [hPrE_eq x hpos]; push_cast; rw [mul_assoc]
    have hae_r := physOpDomDerivFstReacRep_ae_eq ha hν0 hβ_lt hE_cd hR_cd hE_val hR_val hf_pos
      hW_pt φA hBφA_ae hCr1 hCr2
    have hI1 : ∫ s in Ioc 0 x_c, gw a s * ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2 ≤
        (10 ^ 5 * C_R * (a + 1) ^ k_R * Pr.μ) ^ 2 := by
      have hcR1 : ContinuousOn (fun s => gw a s * ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2) (Icc 0 x_c) :=
        ((continuous_gw a).continuousOn.mul
          ((continuousOn_physOpDomDerivFstReacRep K K' ν β ha φA).norm.pow 2)).mono Icc_subset_Ici_self
      have hae_Ioc : physOpDomDerivFstReacRep K K' ν β ha φA =ᵐ[volume.restrict (Ioc 0 x_c)]
          fun x => ((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ((ouMeasure_ac a).ae_le hae_r)
      have hB := hou_sq BφA
      have hle_Ioc : ∫ s in Ioc 0 x_c, gw a s * ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2 ≤
          ∫ s in Ioc 0 x_c, (Ps ^ (-(3 : ℝ))) ^ 2 * (gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) := by
        refine setIntegral_mono_ae_restrict (hcR1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((hB.1.mono_set Ioc_subset_Ioi_self).const_mul _) ?_
        filter_upwards [hae_Ioc, self_mem_ae_restrict measurableSet_Ioc] with s hsr hs
        have hreE0 : 0 ≤ ProfileC1.refE K K' ν β s := (exp_pos _).le
        rw [hsr, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hreE0, ← hPrE_eq s hs.1]
        have hE_le : Pr.E s ≤ (Ps ^ (-(3 : ℝ))) ^ 2 := (hE_le_inv97 s ⟨hs.1.le, hs.2⟩).trans hPs_inv97_le6
        calc gw a s * (Pr.E s * ‖(BφA : ℝ → ℂ) s‖ ^ 2)
            = Pr.E s * (gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) := by ring
          _ ≤ (Ps ^ (-(3 : ℝ))) ^ 2 * (gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hE_le (mul_nonneg (gw_pos _ _).le (sq_nonneg _))
      have hsub : ∫ s in Ioc 0 x_c, (Ps ^ (-(3 : ℝ))) ^ 2 * (gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) ≤
          (Ps ^ (-(3 : ℝ))) ^ 2 * ‖BφA‖ ^ 2 := by
        have h1 : ∫ s in Ioc 0 x_c, gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2 ≤
            ∫ s in Ioi 0, gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2 :=
          setIntegral_mono_set hB.1
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ =>
              mul_nonneg (gw_pos _ _).le (sq_nonneg _)))
            (Eventually.of_forall Ioc_subset_Ioi_self)
        rw [hB.2] at h1
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have hp : (a + 1) ^ 26 ≤ (a + 1) ^ k_R := pow_le_pow_right₀ ha1 (le_max_left _ _)
      have hprod : Ps ^ (-(3 : ℝ)) * ‖BφA‖ ≤ 10 ^ 5 * C_R * (a + 1) ^ k_R * Pr.μ := by
        calc Ps ^ (-(3 : ℝ)) * ‖BφA‖ ≤ (10 ^ 5 * Pr.μ) * (C_R * (a + 1) ^ 26) :=
              mul_le_mul hPs_mu hBn (norm_nonneg _) (by positivity)
          _ = 10 ^ 5 * C_R * (a + 1) ^ 26 * Pr.μ := by ring
          _ ≤ 10 ^ 5 * C_R * (a + 1) ^ k_R * Pr.μ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPrμ0.le
      calc ∫ s in Ioc 0 x_c, gw a s * ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2
          ≤ (Ps ^ (-(3 : ℝ)) * ‖BφA‖) ^ 2 := by rw [mul_pow]; exact hle_Ioc.trans hsub
        _ ≤ (10 ^ 5 * C_R * (a + 1) ^ k_R * Pr.μ) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hPs0.le _) (norm_nonneg _)) hprod 2
    have hI2 : ∫ s in Ioc 0 x_c, gw a s * ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖ ^ 2 ≤
        (10 ^ 5 * C_col * (a + 1) ^ k_R * Pr.μ) ^ 2 := by
      have hcR2 : ContinuousOn (fun s => gw a s * ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖ ^ 2) (Icc 0 x_c) :=
        ((continuous_gw a).continuousOn.mul
          (((Complex.continuous_ofReal.comp hPrFc).continuousOn.mul hvdot_c).norm.pow 2)).mono Icc_subset_Ici_self
      have hae_v : (vdot.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 x_c)] ouRep ha vdot.1 :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
          ((ouMeasure_ac a).ae_le (ouRep_spec ha (mem_formDomain_of_ouDomain ha vdot)).2.1)
      have hv := hou_sq vdot.1
      have hle_Ioc : ∫ s in Ioc 0 x_c, gw a s * ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖ ^ 2 ≤
          ∫ s in Ioc 0 x_c, (Ps ^ (-(3 : ℝ))) ^ 2 * (gw a s * ‖(vdot.1 : ℝ → ℂ) s‖ ^ 2) := by
        refine setIntegral_mono_ae_restrict (hcR2.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((hv.1.mono_set Ioc_subset_Ioi_self).const_mul _) ?_
        filter_upwards [hae_v, self_mem_ae_restrict measurableSet_Ioc] with s hsv hs
        rw [hsv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hF0 s)]
        have hF_le : Pr.F s ^ 2 ≤ (Ps ^ (-(3 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Pr.hF0 s) ((hF_le_inv96 s ⟨hs.1.le, hs.2⟩).trans hPs_inv96_le3) 2
        calc gw a s * (Pr.F s ^ 2 * ‖ouRep ha vdot.1 s‖ ^ 2)
            = Pr.F s ^ 2 * (gw a s * ‖ouRep ha vdot.1 s‖ ^ 2) := by ring
          _ ≤ (Ps ^ (-(3 : ℝ))) ^ 2 * (gw a s * ‖ouRep ha vdot.1 s‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hF_le (mul_nonneg (gw_pos _ _).le (sq_nonneg _))
      have hsub : ∫ s in Ioc 0 x_c, (Ps ^ (-(3 : ℝ))) ^ 2 * (gw a s * ‖(vdot.1 : ℝ → ℂ) s‖ ^ 2) ≤
          (Ps ^ (-(3 : ℝ))) ^ 2 * ‖vdot.1‖ ^ 2 := by
        have h1 : ∫ s in Ioc 0 x_c, gw a s * ‖(vdot.1 : ℝ → ℂ) s‖ ^ 2 ≤
            ∫ s in Ioi 0, gw a s * ‖(vdot.1 : ℝ → ℂ) s‖ ^ 2 :=
          setIntegral_mono_set hv.1
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ =>
              mul_nonneg (gw_pos _ _).le (sq_nonneg _)))
            (Eventually.of_forall Ioc_subset_Ioi_self)
        rw [hv.2] at h1
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have hp : (a + 1) ^ k_col ≤ (a + 1) ^ k_R := pow_le_pow_right₀ ha1 (le_max_right _ _)
      have hv_n : ‖vdot.1‖ ≤ C_col * (a + 1) ^ k_col := (norm_snd_le (dom0Incl ha φdot)).trans hφdot_n
      have hprod : Ps ^ (-(3 : ℝ)) * ‖vdot.1‖ ≤ 10 ^ 5 * C_col * (a + 1) ^ k_R * Pr.μ := by
        calc Ps ^ (-(3 : ℝ)) * ‖vdot.1‖ ≤ (10 ^ 5 * Pr.μ) * (C_col * (a + 1) ^ k_col) :=
              mul_le_mul hPs_mu hv_n (norm_nonneg _) (by positivity)
          _ = 10 ^ 5 * C_col * (a + 1) ^ k_col * Pr.μ := by ring
          _ ≤ 10 ^ 5 * C_col * (a + 1) ^ k_R * Pr.μ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPrμ0.le
      calc ∫ s in Ioc 0 x_c, gw a s * ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖ ^ 2
          ≤ (Ps ^ (-(3 : ℝ)) * ‖vdot.1‖) ^ 2 := by rw [mul_pow]; exact hle_Ioc.trans hsub
        _ ≤ (10 ^ 5 * C_col * (a + 1) ^ k_R * Pr.μ) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hPs0.le _) (norm_nonneg _)) hprod 2
    -- Combine `hI1` and `hI2` using `‖z₁ + z₂‖^2 ≤ 2*(‖z₁‖^2 + ‖z₂‖^2)`
    have hi_gR : IntegrableOn (fun s => gw a s * ‖gR_C s‖ ^ 2) (Ioc 0 x_c) :=
      (((continuous_gw a).continuousOn.mul (hgR_c.norm.pow 2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hi1 : IntegrableOn (fun s => gw a s * ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2) (Ioc 0 x_c) :=
      ((((continuous_gw a).continuousOn.mul
        ((continuousOn_physOpDomDerivFstReacRep K K' ν β ha φA).norm.pow 2)).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s => gw a s * ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖ ^ 2) (Ioc 0 x_c) :=
      ((((continuous_gw a).continuousOn.mul
        (((Complex.continuous_ofReal.comp hPrFc).continuousOn.mul hvdot_c).norm.pow 2)).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hpt : ∀ s ∈ Ioc 0 x_c, gw a s * ‖gR_C s‖ ^ 2 ≤
        2 * (gw a s * ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2) +
        2 * (gw a s * ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖ ^ 2) := fun s _ => by
      have htri := norm_add_le (physOpDomDerivFstReacRep K K' ν β ha φA s) ((Pr.F s : ℂ) * ouRep ha vdot.1 s)
      have hsq : ‖gR_C s‖ ^ 2 ≤ 2 * (‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2 +
          ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖ ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ - ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖), h1]
      have hmul := mul_le_mul_of_nonneg_left hsq (gw_pos a s).le
      linarith only [hmul]
    have hmono := setIntegral_mono_on hi_gR ((hi1.const_mul 2).add (hi2.const_mul 2)) measurableSet_Ioc hpt
    change ∫ s in Ioc 0 x_c, gw a s * ‖gR_C s‖ ^ 2 ≤
      ∫ s in Ioc 0 x_c, (2 * (gw a s * ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2) +
        2 * (gw a s * ‖(Pr.F s : ℂ) * ouRep ha vdot.1 s‖ ^ 2)) at hmono
    rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul] at hmono
    have htot : ∫ s in Ioc 0 x_c, gw a s * ‖gR_C s‖ ^ 2 ≤ MR ^ 2 := by
      have h1 : 2 * (10 ^ 5 * C_R * (a + 1) ^ k_R * Pr.μ) ^ 2 +
          2 * (10 ^ 5 * C_col * (a + 1) ^ k_R * Pr.μ) ^ 2 ≤ MR ^ 2 := by
        have hA0 : 0 ≤ 10 ^ 5 * C_R * (a + 1) ^ k_R * Pr.μ := by positivity
        have hB0 : 0 ≤ 10 ^ 5 * C_col * (a + 1) ^ k_R * Pr.μ := by positivity
        have hMR_eq : MR = 2 * (10 ^ 5 * C_R * (a + 1) ^ k_R * Pr.μ +
            10 ^ 5 * C_col * (a + 1) ^ k_R * Pr.μ) := by simp only [MR]; ring
        rw [hMR_eq]
        nlinarith [sq_nonneg (10 ^ 5 * C_R * (a + 1) ^ k_R * Pr.μ),
          sq_nonneg (10 ^ 5 * C_col * (a + 1) ^ k_R * Pr.μ), mul_nonneg hA0 hB0]
      linarith only [hmono, hI1, hI2, h1]
    exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq hMR_nn)
  -- Step 5: Apply `cold_volterra_sup_bound` to real and imaginary parts
  have hpart : ∀ (proj : ℂ →L[ℝ] ℝ) (_hproj_le : ∀ z : ℂ, |proj z| ≤ ‖z‖),
      ∀ x ∈ Icc 0 x_c, gw (a / ν) x * |proj (ouRep ha udot.1 x)| ≤ 2 * (M0 / a + 2 * MR) := by
    intro proj hproj_le
    let w : ℝ → ℝ := fun x => proj (ouRep ha udot.1 x)
    let w' : ℝ → ℝ := fun x => proj (ouRepD ha udot.1 x)
    let g0 : ℝ → ℝ := fun x => proj (g0_C x)
    let gR : ℝ → ℝ := fun x => proj (gR_C x)
    let w'' : ℝ → ℝ := fun x => ν⁻¹ * (a * x * w' x + proj (f x - (Pr.Vm.f x : ℂ) * ouRep ha udot.1 x))
    have hwc : ContinuousOn w (Icc 0 x_c) := proj.continuous.comp_continuousOn (hudot_c.mono Icc_subset_Ici_self)
    have hw'c : ContinuousOn w' (Icc 0 x_c) := proj.continuous.comp_continuousOn (hudot'_c.mono Icc_subset_Ici_self)
    have hg0c : ContinuousOn g0 (Icc 0 x_c) := proj.continuous.comp_continuousOn hg0_c
    have hgRc : ContinuousOn gR (Icc 0 x_c) := proj.continuous.comp_continuousOn hgR_c
    have hfgc : ContinuousOn (fun x => f x - (Pr.Vm.f x : ℂ) * ouRep ha udot.1 x) (Icc 0 x_c) :=
      ((hfc.sub ((Complex.continuous_ofReal.comp hVmc).continuousOn.mul hudot_c)).mono Icc_subset_Ici_self)
    have hw''c : ContinuousOn w'' (Icc 0 x_c) :=
      continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).mul hw'c).add
        (proj.continuous.comp_continuousOn hfgc))
    have hw_d : ∀ x ∈ Ioo 0 x_c, HasDerivAt w (w' x) x := fun x hx =>
      proj.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha udot).2.2.1 x hx.1)
    have hw'_d : ∀ x ∈ Ioo 0 x_c, HasDerivAt w' (w'' x) x := fun x hx => by
      have hd := commonOp_classical_ae ha hν1 hν2.le Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound hVmc udot hfc hcom_ae hx.1
      refine (proj.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv ?_
      have hlin : ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha udot.1 x +
            f x - (Pr.Vm.f x : ℂ) * ouRep ha udot.1 x)) =
          ν⁻¹ • ((a * x) • ouRepD ha udot.1 x + (f x - (Pr.Vm.f x : ℂ) * ouRep ha udot.1 x)) := by
        simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]; ring
      rw [hlin, proj.map_smul, proj.map_add, proj.map_smul]; rfl
    have hw0 : w 0 = 0 := by
      have h0 : ouRep ha udot.1 0 = 0 := hdiff_u0
      simp only [w, h0, map_zero]
    have hw'0 : w' 0 = 0 := by simp only [w', (ouRep_domain ha udot).2.1, map_zero]
    have hode : ∀ s ∈ Icc 0 x_c, ν * w'' s - a * s * w' s = c_R s * w s + g0 s + gR s := fun s _ => by
      have h1 : ν * w'' s - a * s * w' s = proj (f s - (Pr.Vm.f s : ℂ) * ouRep ha udot.1 s) := by
        simp only [w'']; field_simp [hν0.ne']; ring
      rw [h1, hf_decomp s, proj.map_add, proj.map_add]
      have hsm : (c_R s : ℂ) * ouRep ha udot.1 s = c_R s • ouRep ha udot.1 s := (Complex.real_smul).symm
      rw [hsm, proj.map_smul]; rfl
    have hg0_bd' : ∀ s ∈ Icc 0 x_c, gw (a / ν) s * |g0 s| ≤ M0 := fun s hs =>
      (mul_le_mul_of_nonneg_left (hproj_le _) (gw_pos _ _).le).trans (hg0_bd s hs)
    have hgR_bd' : Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (gR s) ^ 2) ≤ MR := by
      have hmono : ∫ s in Ioc 0 x_c, gw a s * (gR s) ^ 2 ≤
          ∫ s in Ioc 0 x_c, gw a s * ‖gR_C s‖ ^ 2 := setIntegral_mono_on
        (((continuous_gw a).continuousOn.mul (hgRc.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (((continuous_gw a).continuousOn.mul (hgR_c.norm.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun s _ => by
          refine mul_le_mul_of_nonneg_left ?_ (gw_pos a s).le
          rw [← sq_abs (gR s)]; exact pow_le_pow_left₀ (abs_nonneg _) (hproj_le _) 2
      exact (Real.sqrt_le_sqrt hmono).trans hgR_L2
    exact cold_volterra_sup_bound ha800 hν1 hν2 hxc0 hxc1 hM0_nn hMR_nn
      hwc hw'c hw''c hcR_c hg0c hgRc hw_d hw'_d hw0 hw'0 hode hcR_bd hg0_bd' hgR_bd'
  intro x hx
  have hre := hpart Complex.reCLM Complex.abs_re_le_norm x hx
  have him := hpart Complex.imCLM Complex.abs_im_le_norm x hx
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  have hnorm_le : ‖ouRep ha udot.1 x‖ ≤ |(ouRep ha udot.1 x).re| + |(ouRep ha udot.1 x).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hM0_a : M0 / a ≤ M0 := div_le_self hM0_nn ha1_le
  have hcomb : gw (a / ν) x * ‖ouRep ha udot.1 x‖ ≤ 4 * M0 + 8 * MR := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_le (gw_pos (a / ν) x).le
    rw [mul_add] at h1
    linarith only [h1, hre, him, hM0_a]
  let k_tot : ℕ := max k_0 k_R
  have hp0 : (a + 1) ^ k_0 ≤ (a + 1) ^ k_tot := pow_le_pow_right₀ ha1 (le_max_left _ _)
  have hpR : (a + 1) ^ k_R ≤ (a + 1) ^ k_tot := pow_le_pow_right₀ ha1 (le_max_right _ _)
  have h1 : 4 * M0 ≤ 4 * ((21 / 10) * C_nat + (C_lam + 9) * (1 + C_tv2)) * (a + 1) ^ k_tot * Pr.μ := by
    simp only [M0]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp0
      (show 0 ≤ 4 * ((21 / 10) * C_nat + (C_lam + 9) * (1 + C_tv2)) by positivity)) hPrμ0.le
    linarith only [h]
  have h2 : 8 * MR ≤ 16 * 10 ^ 5 * (C_R + C_col) * (a + 1) ^ k_tot * Pr.μ := by
    simp only [MR]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpR
      (show 0 ≤ 16 * 10 ^ 5 * (C_R + C_col) by positivity)) hPrμ0.le
    linarith only [h]
  refine hcomb.trans ((add_le_add h1 h2).trans_eq ?_)
  ring

set_option maxHeartbeats 3000000 in
/-- **Lemma `ampdiagv4:cold` for the constructed family (`paper.txt` lines 15428–15512)**:
For every fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exist `C_cold, C_col ≥ 0`,
`k_cold, k_col : ℕ`, `Cq > 0`, and `β_min : ℝ` such that for all `β ≥ β_min`, the fixed-domain
physical derivative `φ̇_amp = β • deriv φ_amp_dom β` satisfies:
1. `‖dom0Incl ha (β • deriv φ_amp_dom β)‖ ≤ C_col * (a + 1) ^ k_col`,
2. on the wide logarithmic cold cut `x_c = stripX Ps (-(100 * log Ps))`,
   `∀ x ∈ Icc 0 x_c, gw (a / ν) x * ‖ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).1 x‖ ≤ C_cold * (a + 1) ^ k_cold * Pr.μ`,
together with `DirectHyp`, `Pi_amp_dom`, `φ_amp_dom`, and `ψA` ready for `ampdiagv4:theorem`. -/
theorem ampdiagv4_cold_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_cold C_col Cq : ℝ) (k_cold k_col : ℕ), 0 ≤ C_cold ∧ 0 ≤ C_col ∧ 0 < Cq ∧
      ∃ β_min : ℝ, ∀ β ≥ β_min,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (δ : ℝ)
          (Pi_amp_dom : ℝ →
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] dom0Submodule ha)
          (φ_amp_dom : ℝ → dom0Submodule ha)
          (Ps lamA : ℝ)
          (φA : (ouDomain ha).prod (ouDomain ha))
          (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          0 < δ ∧
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          0 < Ps ∧
          DirectHyp (mZero K K' β ν).2.2.2.1 ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
          ContDiffOn ℝ 1 Pi_amp_dom (ball β δ) ∧
          ContDiffOn ℝ 1 φ_amp_dom (ball β δ) ∧
          (∀ t ∈ ball β δ,
            Pi_amp_dom t (dom0Incl ha (φ_amp_dom t)) = φ_amp_dom t ∧
            dom0EvalU0 ha (φ_amp_dom t) = 1) ∧
          (∀ g, dom0Incl ha (Pi_amp_dom β g) = ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
          φ_amp_dom β = dom0OfDom ha φA ∧
          actualLamA K K' ν N₀ β = lamA ∧
          |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA =
            (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
          ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
          -- (1) Polynomial derivative norm from `ampdiagv4:column`
          ‖dom0Incl ha (β • deriv φ_amp_dom β)‖ ≤ C_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_col ∧
          -- (2) Natural-weight differentiated cold fuel bound (`ampdiagv4:coldbound`)
          (∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
            gw ((mZero K K' β ν).2.2.2.1 / ν) x *
              ‖ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).1 x‖ ≤
              C_cold * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_cold * Pr.μ) ∧
          -- (3) Exact Riesz projection characterization of `ψA, φA`
          (∀ R' : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
            IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
              (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
                (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R' →
            ∀ g, rieszP R' 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) g =
              ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_col, k_col, hCcol0, β_col, hcol⟩ := ampdiagv4_column_family hF hν1 hν2 hN₀
  obtain ⟨C_lam, k_lam, hClam0, β_lam, hlam⟩ := ampparamv4_lambda_family hF hν1 hν2 hN₀
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨_, _, C_tv2, _, _, C_nat, _, _, Cq, _, _, hCtv0, _, _, hCnat0, _, _, hCq0, β_var, hvar⟩ :=
    CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (R_end := 2) two_pos (J := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hW_pt_cd, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨A_small, hA_small⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (max (3 * 10 ^ 5) Cq + 1) (1 / 3) 8 (by norm_num))
  let C_cold : ℝ := 4 * ((21 / 10) * C_nat + (C_lam + 9) * (1 + C_tv2)) + 16 * 10 ^ 5 * (C_R + C_col)
  let k_cold : ℕ := max (max 35 (k_lam + 28)) (max 26 k_col)
  refine ⟨C_cold, C_col, Cq, k_cold, k_col, by positivity, hCcol0, hCq0,
    max (max (max β_col β_lam) (max β_re β_var))
      (max (max β_pk β_amp) (max (max (β_asm + 1) β_core) (Real.exp (max 800 A_small)))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_col, hβ_lam⟩, hβ_re, hβ_var⟩, ⟨hβ_pk, hβ_amp⟩, ⟨hβ_asm, hβ_core⟩, hβ_exp⟩ := hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  have hβ_asm_lt : β_asm < β := by linarith only [hβ_asm]
  -- Unpack upstream theorems at `β`
  obtain ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, _, _, lamA, φA, ψA,
    hδ, hPE, hPμ, hPF, hEc, hFc, _, hPa_cd, hφdom_cd, hφdom_props, hPi_amp_at_β, hφdom_at_β,
    _, hactA, hφA_eig, hφA0, hψA1, hcol_bd, hdiff_u0, hdiff_eig, hR_a_riesz⟩ := hcol β hβ_col
  obtain ⟨_, Pr_lam, _, _, _, _, _, _, hPμ_lam, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hlamAdot_bd⟩ := hlam β hβ_lam
  obtain ⟨_, Pr_re, _, _, _, lamA_re, _, φA_re, _, _, hmemA_re, hPE_re, hPμ_re, hPF_re,
    _, _, _, hlamA_re_lt, _, _, _, hφA_re_eig, hφA_re_0, _, _, _, _, hnormA_re⟩ := hreac β hβ_re
  obtain ⟨_, Pr_var, _, Ps_var, _, lamA_var, _, φA_var, _,
    hPE_var, hPμ_var, hPF_var, _, _, ha800, hPs_var_pos, hDir_var, _,
    _, _, _, _, _, _, _, hlamA_var_lt, hφA_var_eig, hφA_var_0, _, _, _, _, _,
    _, _, htv2_A, _, _, _, _, hnat_A, _, _⟩ := hvar β hβ_var
  obtain ⟨ha_pk, Pr_pk, R_pk, _, _, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    _, _, _, _, _, _, _, hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, _⟩ := hpk β hβ_pk
  obtain ⟨_, P_a, lamA_a, _, _, _, _, _, _, _, hDA, honlyA_a, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hlamA_a_rat, hlamA_a_pos, _, _⟩ := hamp β hβ_amp
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, _⟩ := hasm β hβ_asm_lt.le
  have ha_big : max 800 A_small ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have ha_small : A_small ≤ (mZero K K' β ν).2.2.2.1 := (le_max_right 800 A_small).trans ha_big
  have ha1_le : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  have hPs1 : 1 ≤ Ps_var := by linarith only [P_large hDir_var.ha hDir_var.hPa.1]
  have hPs0 : 0 < Ps_var := by linarith only [hPs1]
  -- Transfer `DirectHyp` from `Pr_var` to `Pr`
  have hDir : DirectHyp (mZero K K' β ν).2.2.2.1 ν Pr.μ Ps_var innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
    have hEeq : Pr.E = Pr_var.E := hPE.trans hPE_var.symm
    have hFeq : Pr.F = Pr_var.F := funext fun x => (hPF x).trans (hPF_var x).symm
    have hμeq : Pr.μ = Pr_var.μ := hPμ.trans hPμ_var.symm
    rw [hEeq, hFeq, hμeq]; exact hDir_var
  -- Scale bounds `Cq ≤ Ps_var`, `Pr.μ ≤ 1/3`, `|lamA| ≤ 1`, `Ps_var^(-3) ≤ 10^5 * Pr.μ`
  have hPs_ge : (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 ≤ Ps_var := by
    have ha_pow : (mZero K K' β ν).2.2.2.1 ^ 8 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 :=
      pow_le_pow_left₀ ha.le (le_add_of_nonneg_right zero_le_one) 8
    have h1 : (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 ≤
        exp (1 / 3 * (mZero K K' β ν).2.2.2.1) :=
      (mul_le_mul_of_nonneg_left ha_pow (by positivity)).trans (hA_small _ ha_small)
    rw [show 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 by ring] at h1
    exact h1.trans hDir.hPa.1
  have hCq_Ps : Cq ≤ Ps_var := by
    have hpow1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 ^ 8 := one_le_pow₀ ha1_le
    have h1 : Cq ≤ (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 := by
      have := le_max_right (3 * 10 ^ 5 : ℝ) Cq; nlinarith only [this, hpow1, hCq0]
    exact h1.trans hPs_ge
  have hPrμ_third : Pr.μ ≤ 1 / 3 := by
    have hinv : Ps_var ^ (-(1 / ν)) ≤ Ps_var⁻¹ := by
      have h1 : -(1 / ν) ≤ -(1 : ℝ) := by
        have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
        linarith only [this]
      exact (Real.rpow_le_rpow_of_exponent_le hPs1 h1).trans_eq (Real.rpow_neg_one _)
    have h1 : Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps_var⁻¹ :=
      hDir.hμ.2.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hPs0 (by norm_num : (0 : ℝ) < 3), one_mul]
    have ha68 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ (mZero K K' β ν).2.2.2.1 ^ 8 :=
      pow_le_pow_right₀ ha1_le (by norm_num)
    have h305 : (3 * 10 ^ 5 : ℝ) ≤ max (3 * 10 ^ 5) Cq + 1 := by
      linarith only [le_max_left (3 * 10 ^ 5 : ℝ) Cq]
    calc 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * 3 =
          3 * 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 := by ring
      _ ≤ (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 :=
          mul_le_mul h305 ha68 (by positivity) (by positivity)
      _ ≤ Ps_var := hPs_ge
  have hPrμ1 : Pr.μ ≤ 1 := by linarith only [hPrμ_third]
  have hPs_mu : Ps_var ^ (-(3 : ℝ)) ≤ 10 ^ 5 * Pr.μ := by
    have hinv : -(3 : ℝ) ≤ -(1 / ν) := by
      have h1 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
      linarith only [h1]
    have hpow : Ps_var ^ (-(3 : ℝ)) ≤ Ps_var ^ (-(1 / ν)) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 hinv
    have hμlo := hDir.hμ.1
    have hmul : Ps_var ^ (-(1 / ν)) ≤ 10 ^ 5 * Pr.μ := by linarith only [hμlo]
    exact hpow.trans hmul
  -- Align operators & `φA` across `Pr, Pr_re, Pr_var, Pr_pk, P_a`
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β ν (mZero K K' β ν) →
      Q.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) →
      ∀ U : (ouDomain ha).prod (ouDomain ha),
        coupledOp ha hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) U =
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun Q hQE hQμ hQF U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hQE.trans hPE.symm)
      (fun x => (hQF x).trans (hPF x).symm) (hQμ.trans hPμ.symm) U
  have hop_pk := hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk
  have hop_a := hL_eq_of P_a hDA.hPE hDA.hPμ hDA.hPF
  have hlamA_eq_pk : lamA = lamA_pk := by
    rw [← hactA]; exact actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk
  have hlamA_lt : |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) := by
    rw [hlamA_eq_pk]; exact habsA_pk
  have hlamA_a_eq_pk : lamA_a = lamA_pk := by
    obtain ⟨w_p, hw_ne, hw_eig⟩ := hlamA_pk_ex
    exact (Complex.ofReal_injective (honlyA_a w_p (lamA_pk : ℂ) hw_ne
      ((hop_a w_p).trans ((hop_pk w_p).symm.trans hw_eig))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact habsA_pk))).symm
  have hlamA_le1 : |lamA| ≤ 1 := by
    rw [hlamA_eq_pk, ← hlamA_a_eq_pk, abs_of_pos hlamA_a_pos]
    have hhi : lamA_a / Pr.μ ≤ ν⁻¹ + 1 / 2 := by
      have h1 := (abs_le.mp hlamA_a_rat).2
      change lamA_a / mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 - ν⁻¹ ≤ 1 / 2 at h1
      rw [← hPμ] at h1; linarith only [h1]
    have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have h1 : lamA_a ≤ (5 / 2) * Pr.μ := by
      have := (div_le_iff₀ hμ0).mp hhi; nlinarith only [this, hνinv, hμ0]
    linarith only [h1, hPrμ_third]
  let ra : ℝ := 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)
  have hra0 : 0 < ra := lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hφA_re_eq : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      ((hop_pk φA_re).trans ((hL_eq_of Pr_re hPE_re hPμ_re hPF_re φA_re).symm.trans hφA_re_eig))
      ((hop_pk φA).trans hφA_eig) hφA_re_0 hφA0 hlamA_re_lt hlamA_lt
  have hφA_var_eq : (φA_var : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      ((hop_pk φA_var).trans ((hL_eq_of Pr_var hPE_var hPμ_var hPF_var φA_var).symm.trans hφA_var_eig))
      ((hop_pk φA).trans hφA_eig) hφA_var_0 hφA0 hlamA_var_lt hlamA_lt
  -- Cold cut bounds `x_c ∈ [0, 1]`, `Pr.E ≤ Cq Ps^2 / Ps^100`, `Pr.F ≤ Cq Ps^3 / Ps^100`
  let x_c : ℝ := stripX Ps_var (-(100 * log Ps_var))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts hDir).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one hDir).1
  have hE_xc : ∀ s ∈ Icc 0 x_c, Pr.E s ≤ Cq * Ps_var ^ 2 * (Ps_var ^ 100)⁻¹ := fun s hs => by
    have h := hDir.hH4 s hs
    rwa [exp_neg, show 100 * log Ps_var = ((100 : ℕ) : ℝ) * log Ps_var by norm_num,
      exp_nat_mul, exp_log hPs0] at h
  have hF_xc : ∀ s ∈ Icc 0 x_c, Pr.F s ≤ Cq * Ps_var ^ 3 * (Ps_var ^ 100)⁻¹ := fun s hs => by
    have hE1 := hE_xc s hs
    have hf1 : asmF K K' β ν (mZero K K' β ν) s ≤ Ps_var := (hDir.hfcold s hs).trans hDir.hf0
    have hFeq : Pr.F s = Pr.E s * asmF K K' β ν (mZero K K' β ν) s := hDir.hF s hs.1
    rw [hFeq]
    calc Pr.E s * asmF K K' β ν (mZero K K' β ν) s
        ≤ (Cq * Ps_var ^ 2 * (Ps_var ^ 100)⁻¹) * Ps_var :=
          mul_le_mul hE1 hf1 (hDir.henv s hs.1).1.le (by positivity)
      _ = Cq * Ps_var ^ 3 * (Ps_var ^ 100)⁻¹ := by ring
  -- Fuel cold uniform bound `‖ouRep ha φA.1 s‖ ≤ 1 + C_tv2 * (a + 1)^28` from FTC + `htv2_A`
  have hu_xc : ∀ s ∈ Icc 0 x_c, ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 s‖ ≤
      1 + C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 := fun s hs => by
    let φA1 : ouDomain ha := ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hftc : ∫ t in (0 : ℝ)..s, ouRepD ha φA1.1 t = ouRep ha φA1.1 s - ouRep ha φA1.1 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        ((ouRep_spec ha (mem_formDomain_of_ouDomain ha φA1)).1.mono Icc_subset_Ici_self)
        (fun t ht => (ouRep_domain ha φA1).2.2.1 t ht.1)
        (((ouRep_domain ha φA1).1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
    have hdiff_le : ‖ouRep ha φA1.1 s - ouRep ha φA1.1 0‖ ≤ ∫ t in (0 : ℝ)..2, ‖ouRepD ha φA1.1 t‖ := by
      rw [← hftc, intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      calc ‖∫ t in Ioc 0 s, ouRepD ha φA1.1 t‖
          ≤ ∫ t in Ioc 0 s, ‖ouRepD ha φA1.1 t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioc 0 2, ‖ouRepD ha φA1.1 t‖ :=
            setIntegral_mono_set
              ((((ouRep_domain ha φA1).1.norm).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ _ => norm_nonneg _))
              (Eventually.of_forall (Ioc_subset_Ioc_right (hs.2.trans (hxc1.trans (by norm_num)))))
    have htv2' : ∫ t in (0 : ℝ)..2, ‖ouRepD ha φA1.1 t‖ ≤ C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28 := by
      simpa only [φA1, hφA_var_eq] using htv2_A
    have htri : ‖ouRep ha φA1.1 s‖ ≤ ‖ouRep ha φA1.1 0‖ + ‖ouRep ha φA1.1 s - ouRep ha φA1.1 0‖ := by
      have := norm_add_le (ouRep ha φA1.1 0) (ouRep ha φA1.1 s - ouRep ha φA1.1 0)
      simpa only [add_sub_cancel] using this
    rw [show ouRep ha φA1.1 0 = 1 from hφA0, norm_one] at htri
    rw [show ouRep ha φA1.1 0 = 1 from hφA0] at hdiff_le
    change ‖ouRep ha φA1.1 s‖ ≤ _
    linarith only [htri, hdiff_le, htv2']
  have hu'_xc : ∀ s ∈ Icc 0 x_c, gw ((mZero K K' β ν).2.2.2.1 / ν) s *
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 s‖ ≤
      C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35 * Pr.μ := fun s hs => by
    have h := hnat_A s hs
    rw [hφA_var_eq, hPμ_var, ← hPμ] at h
    exact h
  let BφA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) := hmemA_re.toLp _
  have hBφA_ae : (BφA : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    filter_upwards [hmemA_re.coeFn_toLp] with x hx; rw [hx, hφA_re_eq]
  have hcold := ampdiagv4_cold_at ha800 hν1 hν2 hβ_asm_lt hPs1 hxc0 hxc1 hCq0 hCq_Ps
    hClam0 hCtv0 hCnat0 hCR0 hCcol0 hE_cd hR_cd
    (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
    (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
    hf_pos (fun ξ hξ => ((hW_pt_cd ξ hξ).2.contDiffAt
      (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
    (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩) hvel.2.2.1 hEc hFc
    (fun x hx => by rw [hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le])
    hPμ hμ0 hPrμ1 hE_xc hF_xc hPs_mu hlamA_le1 (by rw [hPμ, ← hPμ_lam]; exact hlamAdot_bd)
    hdiff_eig hdiff_u0 hu_xc hu'_xc hBφA_ae hnormA_re hcol_bd
  exact ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, Ps_var, lamA, φA, ψA,
    hδ, hPE, hPμ, hPF, hPs_var_pos, hDir, hPa_cd, hφdom_cd,
    fun t ht => ⟨(hφdom_props t ht).2.1, (hφdom_props t ht).2.2⟩,
    hPi_amp_at_β, hφdom_at_β, hactA, hlamA_lt, hφA_eig, hφA0, hψA1, hcol_bd, hcold, hR_a_riesz⟩

end AmpDiagCold

/-! ### Section 2: Theorem `ampdiagv4:theorem` -/

section AmpDiagTheorem

variable {K K' : ℝ → ℝ → ℝ}

/-- Explicit Gaussian polynomial moment bound `∫_{Ioi 0} (1 + x)^4 * gw 4 x ≤ 400`. -/
private lemma gw4_poly4_int :
    IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw 4 x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 4 x ≤ 400 := by
  have hcont : Continuous (fun x : ℝ => (1 + x) ^ 4 * gw 4 x) :=
    ((continuous_const.add continuous_id).pow 4).mul (continuous_gw 4)
  have h1 : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw 4 x) (Ioc 0 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hexp : IntegrableOn (fun x : ℝ => (384 : ℝ) * exp (-x)) (Ioi 1) := by
    have h := (integrableOn_exp_mul_Ioi (a := -(1 : ℝ)) (by norm_num) (1 : ℝ)).const_mul 384
    exact IntegrableOn.congr_fun h (fun x _ => by congr 2; ring) measurableSet_Ioi
  have hpt : ∀ x ∈ Ioi (1 : ℝ), (1 + x) ^ 4 * gw 4 x ≤ 384 * exp (-x) := fun x hx => by
    have hx1 : 1 < x := hx
    have h1x : (1 + x) ^ 4 ≤ 16 * x ^ 4 := by
      have : 1 + x ≤ 2 * x := by linarith only [hx1]
      calc (1 + x) ^ 4 ≤ (2 * x) ^ 4 := pow_le_pow_left₀ (by linarith only [hx1]) this 4
        _ = 16 * x ^ 4 := by ring
    have hx4 : x ^ 4 ≤ 24 * exp x := by
      have h := Real.pow_div_factorial_le_exp x (by linarith only [hx1]) 4
      norm_num [Nat.factorial] at h; linarith only [h]
    have hgw : gw 4 x ≤ exp (-(2 * x)) := by
      unfold gw; apply exp_le_exp.mpr
      have : x ≤ x ^ 2 := by nlinarith only [hx1]
      nlinarith only [this, hx1]
    calc (1 + x) ^ 4 * gw 4 x ≤ (16 * (24 * exp x)) * exp (-(2 * x)) :=
          mul_le_mul (h1x.trans (by linarith only [hx4])) hgw (gw_pos 4 x).le (by positivity)
      _ = 384 * (exp x * exp (-(2 * x))) := by ring
      _ = 384 * exp (-x) := by rw [← exp_add]; congr 2; ring
  have h2 : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw 4 x) (Ioi 1) :=
    hexp.mono' hcont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) 4) (gw_pos 4 x).le)]
        exact hpt x hx))
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hint : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw 4 x) (Ioi 0) := by
    rw [← hu]; exact h1.union h2
  refine ⟨hint, ?_⟩
  rw [← hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
  have hb1 : ∫ x in Ioc (0 : ℝ) 1, (1 + x) ^ 4 * gw 4 x ≤ 16 := by
    have hmono := setIntegral_mono_on h1 (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (16 : ℝ)) (Ioc 0 1))
      measurableSet_Ioc fun x hx => by
        have h16 : (1 + x) ^ 4 ≤ 16 := by
          calc (1 + x) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) 4
            _ = 16 := by norm_num
        exact (mul_le_of_le_one_right (by positivity) (gw_le_one' (by norm_num) x)).trans h16
    simpa [Real.volume_real_Ioc_of_le zero_le_one] using hmono
  have hb2 : ∫ x in Ioi (1 : ℝ), (1 + x) ^ 4 * gw 4 x ≤ 384 := by
    have hmono := setIntegral_mono_on h2 hexp measurableSet_Ioi hpt
    have hev : ∫ x in Ioi (1 : ℝ), (384 : ℝ) * exp (-x) = 384 * exp (-1) := by
      rw [integral_const_mul]
      have h := integral_exp_mul_Ioi (a := -(1 : ℝ)) (by norm_num) (1 : ℝ)
      have heq : (fun x : ℝ => exp (-x)) = fun x => exp (-(1 : ℝ) * x) := by ext x; congr 1; ring
      rw [heq, h, mul_one]; ring
    rw [hev] at hmono
    have he1 : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    nlinarith only [hmono, he1]
  linarith only [hb1, hb2]

/-- Exterior `L²(ouMeasure a)` bound for the leading amplitude-adjoint density
`H₀(x) = (gw (a/ν) x / gw a x) * (f x / f 0)` on `Ioi (stripX Ps (-100 log Ps))`. -/
lemma ampdiagv4_ext_H0_L2 {a ν μ Ps Cq : ℝ} {E F f f' : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPs_xc_a : a * (200 * log Ps + 4) ≤ Ps) :
    let x_c := stripX Ps (-(100 * log Ps))
    IntegrableOn (fun x => gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2) (Ioi x_c) ∧
    Real.sqrt (∫ x in Ioi x_c, gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2) ≤
      10 ^ 13 * a ^ 4 * μ * Ps := by
  have ha : 0 < a := by linarith only [ha800]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hPs1 : 1 ≤ Ps := by linarith only [P_large hDir.ha hDir.hPa.1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hDir.hμ.1
  have hf0_pos : 0 < f 0 := (hDir.henv 0 le_rfl).1
  let x_c : ℝ := stripX Ps (-(100 * log Ps))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts hDir).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one hDir).1
  -- Step 1: Bound `gw (a / ν) x_c ≤ 3 * 10^5 * (120 * a^2)^2 * μ`
  have hgw_xc : gw (a / ν) x_c ≤ 3 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ := by
    have h1mx : 1 - x_c ≤ (100 * log Ps + 2) / Ps := by
      have hc0 := innerC0_bounds.2
      have hxeq : 1 - x_c = (100 * log Ps + innerC0) / Ps := by simp only [x_c, stripX]; ring
      rw [hxeq]; exact div_le_div_of_nonneg_right (by linarith only [hc0]) hPs0.le
    have hdiff : a / (2 * ν) * (1 - x_c ^ 2) ≤ 1 := by
      rw [show 1 - x_c ^ 2 = (1 + x_c) * (1 - x_c) by ring]
      have h2 : (1 + x_c) * (1 - x_c) ≤ (200 * log Ps + 4) / Ps := by
        calc (1 + x_c) * (1 - x_c) ≤ 2 * ((100 * log Ps + 2) / Ps) :=
              mul_le_mul (by linarith only [hxc1]) h1mx (by linarith only [hxc1]) (by norm_num)
          _ = (200 * log Ps + 4) / Ps := by ring
      calc a / (2 * ν) * ((1 + x_c) * (1 - x_c))
          ≤ a / (2 * ν) * ((200 * log Ps + 4) / Ps) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (a * (200 * log Ps + 4)) / (2 * ν * Ps) := by ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hPs_xc_a, hν1, hPs0]
    have hsplit : gw (a / ν) x_c = exp (-(a / ν / 2)) * exp (a / (2 * ν) * (1 - x_c ^ 2)) := by
      unfold gw; rw [← exp_add]; congr 1; ring
    have he3 : exp (a / (2 * ν) * (1 - x_c ^ 2)) ≤ 3 :=
      (exp_le_exp.mpr hdiff).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hng := natural_gauss_le ha1 hν1 hν2.le hPs0 hDir.hμ.1 hDir.hm1.2
    rw [hsplit]
    calc exp (-(a / ν / 2)) * exp (a / (2 * ν) * (1 - x_c ^ 2))
        ≤ (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) * 3 := mul_le_mul hng he3 (exp_pos _).le (by positivity)
      _ = 3 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ := by ring
  -- Step 2: Pointwise domination on `Ioi x_c` by `C_ext * ((1 + x)^4 * gw 4 x)`
  let A_coef : ℝ := 2 * a / ν - a - 4
  have hA_pos : 0 < A_coef := by
    have h2ν : (2 : ℝ) < 2 / ν := by rw [lt_div_iff₀ hν0]; linarith only [hν2]
    have ha_lt : a < 2 * a / ν - a := by
      have h1 : 2 * a < 2 * a / ν := by rw [lt_div_iff₀ hν0]; nlinarith only [ha, hν2]
      linarith only [h1]
    simp only [A_coef]; linarith only [ha_lt, ha800]
  have hgwA_xc : gw A_coef x_c ≤ (14 * 10 ^ 10 * a ^ 4 * μ * Ps) ^ 2 := by
    have hsplit : gw A_coef x_c = gw (a / ν) x_c ^ 2 * exp (a * x_c ^ 2 / 2) * exp (2 * x_c ^ 2) := by
      unfold gw; rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; simp only [A_coef]; ring
    have hexp_a : exp (a * x_c ^ 2 / 2) ≤ 120 * Ps := by
      have h1 : a * x_c ^ 2 / 2 ≤ a / 2 := by
        have hx2 : x_c ^ 2 ≤ 1 := by nlinarith only [hxc0, hxc1]
        nlinarith only [ha, hx2]
      have h2 : exp (a / 2) ≤ 120 * Ps := by
        have h := mul_le_mul_of_nonneg_right hDir.hm1.1 (exp_pos (a / 2)).le
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h; linarith only [h]
      exact (exp_le_exp.mpr h1).trans h2
    have hexp_2 : exp (2 * x_c ^ 2) ≤ 8 := by
      have h1 : 2 * x_c ^ 2 ≤ 2 := by nlinarith only [hxc0, hxc1]
      have h2 : exp 2 ≤ 8 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
        have he := Real.exp_one_lt_d9.le
        nlinarith only [he, exp_pos 1]
      exact (exp_le_exp.mpr h1).trans h2
    rw [hsplit]
    calc gw (a / ν) x_c ^ 2 * exp (a * x_c ^ 2 / 2) * exp (2 * x_c ^ 2)
        ≤ (3 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) ^ 2 * (120 * Ps) * 8 :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (gw_pos _ _).le hgw_xc 2) hexp_a (exp_pos _).le (by positivity))
            hexp_2 (exp_pos _).le (by positivity)
      _ = 960 * (4320000000 * a ^ 4 * μ) ^ 2 * Ps := by ring
      _ ≤ 1024 * (4320000000 * a ^ 4 * μ) ^ 2 * Ps ^ 2 := by
          have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
          have hnn : 0 ≤ (4320000000 * a ^ 4 * μ) ^ 2 := by positivity
          nlinarith only [hPs_sq, hnn, hPs0]
      _ = (138240000000 * a ^ 4 * μ * Ps) ^ 2 := by ring
      _ ≤ (14 * 10 ^ 10 * a ^ 4 * μ * Ps) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          have hnn : 0 ≤ a ^ 4 * μ * Ps := by positivity
          nlinarith only [hnn]
  have hpt : ∀ x ∈ Ioi x_c, gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2 ≤
      (14 * 10 ^ 10 * a ^ 4 * μ * Ps) ^ 2 * ((1 + x) ^ 4 * gw 4 x) := fun x hx => by
    have hx_gt : x_c < x := hx
    have hx0 : 0 ≤ x := hxc0.trans hx_gt.le
    have hgw_id : gw a x * (gw (a / ν) x / gw a x) ^ 2 = gw A_coef x * gw 4 x := by
      have hne : gw a x ≠ 0 := (gw_pos a x).ne'
      rw [div_pow, show gw a x * (gw (a / ν) x ^ 2 / gw a x ^ 2) = gw (a / ν) x ^ 2 / gw a x by
        rw [sq (gw a x), ← mul_div_assoc, mul_div_mul_left _ _ hne]]
      unfold gw
      rw [← exp_nat_mul, ← exp_sub, ← exp_add]; congr 1; simp only [A_coef]; ring
    have hgwA_le : gw A_coef x ≤ gw A_coef x_c := by
      unfold gw; apply exp_le_exp.mpr
      have hx2 : x_c ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxc0 hx_gt.le 2
      nlinarith only [hA_pos, hx2]
    have hf_le : (f x / f 0) ^ 2 ≤ (1 + x) ^ 4 := by
      have henv := hDir.henv x hx0
      have h1 : f x / f 0 ≤ (1 + x) ^ (1 / 4 : ℝ) := (div_le_iff₀ hf0_pos).mpr (by linarith only [henv.2])
      have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
        rw [show (1 + x) ^ (2 : ℕ) = (1 + x) ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by norm_num)
      calc (f x / f 0) ^ 2 ≤ ((1 + x) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg henv.1.le hf0_pos.le) (h1.trans h2) 2
        _ = (1 + x) ^ 4 := by ring
    calc gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2
        = (gw a x * (gw (a / ν) x / gw a x) ^ 2) * (f x / f 0) ^ 2 := by ring
      _ = gw A_coef x * gw 4 x * (f x / f 0) ^ 2 := by rw [hgw_id]
      _ ≤ (14 * 10 ^ 10 * a ^ 4 * μ * Ps) ^ 2 * gw 4 x * (1 + x) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hgwA_le.trans hgwA_xc) (gw_pos 4 x).le) hf_le
            (sq_nonneg _) (mul_nonneg (sq_nonneg _) (gw_pos 4 x).le)
      _ = (14 * 10 ^ 10 * a ^ 4 * μ * Ps) ^ 2 * ((1 + x) ^ 4 * gw 4 x) := by ring
  have hcont_lhs : ContinuousOn (fun x => gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2) (Ioi x_c) := by
    have hsub : Ioi x_c ⊆ Ici 0 := fun x hx => hxc0.trans (mem_Ioi.mp hx).le
    exact (continuous_gw a).continuousOn.mul
      ((((continuous_gw (a / ν)).continuousOn.div (continuous_gw a).continuousOn fun x _ => (gw_pos a x).ne').mul
        ((hDir.hfc.mono hsub).div_const (f 0))).pow 2)
  have hdom_int : IntegrableOn (fun x => (14 * 10 ^ 10 * a ^ 4 * μ * Ps) ^ 2 * ((1 + x) ^ 4 * gw 4 x)) (Ioi x_c) :=
    (gw4_poly4_int.1.mono_set (Ioi_subset_Ioi hxc0)).const_mul _
  have hint : IntegrableOn (fun x => gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2) (Ioi x_c) :=
    hdom_int.mono' (hcont_lhs.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a x).le (sq_nonneg _))]
        exact hpt x hx))
  refine ⟨hint, ?_⟩
  have hmono := setIntegral_mono_on hint hdom_int measurableSet_Ioi hpt
  rw [integral_const_mul] at hmono
  have hsub_int : ∫ x in Ioi x_c, (1 + x) ^ 4 * gw 4 x ≤ 400 :=
    (setIntegral_mono_set gw4_poly4_int.1
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
        mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) 4) (gw_pos 4 x).le))
      (Eventually.of_forall (Ioi_subset_Ioi hxc0))).trans gw4_poly4_int.2
  have hsq : ∫ x in Ioi x_c, gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2 ≤
      (10 ^ 13 * a ^ 4 * μ * Ps) ^ 2 := by
    calc ∫ x in Ioi x_c, gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2
        ≤ (14 * 10 ^ 10 * a ^ 4 * μ * Ps) ^ 2 * 400 :=
          hmono.trans (mul_le_mul_of_nonneg_left hsub_int (sq_nonneg _))
      _ = (28 * 10 ^ 11 * a ^ 4 * μ * Ps) ^ 2 := by ring
      _ ≤ (10 ^ 13 * a ^ 4 * μ * Ps) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          have hnn : 0 ≤ a ^ 4 * μ * Ps := by positivity
          nlinarith only [hnn]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Point-level sharp diagonal amplitude pairing bound `‖ψA φdot‖ ≤ N(a) μ Pstar a`
(`ampdiagv4:theorem`). -/
lemma ampdiagv4_pairing_at {a ν μ Ps Pd Cq c0 C_cold C_col Kp : ℝ} {k_cold k_col kJ : ℕ}
    {E F f f' : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hμ0 : 0 < μ) (hCcold0 : 0 ≤ C_cold) (hCcol0 : 0 ≤ C_col) (hKp0 : 0 ≤ Kp)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPs_xc_a : a * (200 * log Ps + 4) ≤ Ps)
    (hPd_Pstar : Pd ≤ 120 * a ^ 2 * Pstar a)
    (hPs_Pstar : Ps ≤ 120 * a ^ 2 * Pstar a)
    {ψA J : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {h₀ : Lp ℂ 2 (ouMeasure a)}
    {φdot : dom0Submodule (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)}
    (hh₀_ae : (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((gw (a / ν) x / gw a x * (f x / f 0) : ℝ) : ℂ))
    (hψA_dec : ∀ g, ψA g = (c0 : ℂ) * inner ℂ h₀ g.1 + J g)
    (hc0_bd : |c0| ≤ Kp * (a + 1) ^ 65)
    (hJ_bd : ‖J‖ ≤ Kp * (a + 1) ^ (kJ + 1) * μ * Pd)
    (hcol_bd : ‖dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot‖ ≤
      C_col * (a + 1) ^ k_col)
    (hcold_bd : ∀ x ∈ Icc 0 (stripX Ps (-(100 * log Ps))),
      gw (a / ν) x * ‖ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
        (dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot).1 x‖ ≤
        C_cold * (a + 1) ^ k_cold * μ) :
    ‖ψA (dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot)‖ ≤
      (Kp * C_cold + 120 * 10 ^ 13 * Kp * C_col + 120 * Kp * C_col) *
        (a + 1) ^ (max (k_cold + 65) (max (k_col + 71) (kJ + k_col + 3))) * μ * Pstar a := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha800
  have ha1_le : 1 ≤ a := by linarith only [ha800]
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hPs1 : 1 ≤ Ps := by linarith only [P_large hDir.ha hDir.hPa.1]
  have hPst_ge1 : (1 : ℝ) ≤ Pstar a := by
    have h1 := (Pstar_bounds ha1_le).1
    have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1_le
    have hexp : 1 ≤ exp (a / 2) := one_le_exp (by positivity)
    nlinarith only [h1, hsq, hexp]
  have hPst0 : 0 < Pstar a := lt_of_lt_of_le one_pos hPst_ge1
  have hf0_pos : 0 < f 0 := (hDir.henv 0 le_rfl).1
  let x_c : ℝ := stripX Ps (-(100 * log Ps))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts hDir).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one hDir).1
  let udot : ouDomain ha := ⟨(dom0Incl ha φdot).1, (Submodule.mem_prod.mp (dom0ToDom ha φdot).2).1⟩
  let udot_r : ℝ → ℂ := ouRep ha udot.1
  let H0_r : ℝ → ℝ := fun x => gw (a / ν) x / gw a x * (f x / f 0)
  -- Bound `‖inner ℂ h₀ udot.1‖` by splitting `Ioi 0 = Ioc 0 x_c ∪ Ioi x_c`
  have hinner_bd : ‖inner ℂ h₀ udot.1‖ ≤
      C_cold * (a + 1) ^ k_cold * μ + 10 ^ 13 * a ^ 4 * μ * Ps * (C_col * (a + 1) ^ k_col) := by
    rw [L2.inner_def]
    have hint_all : Integrable (fun x => inner ℂ ((h₀ : ℝ → ℂ) x) ((udot.1 : ℝ → ℂ) x)) (ouMeasure a) :=
      L2.integrable_inner h₀ udot.1
    have hae_in : (fun x => inner ℂ ((h₀ : ℝ → ℂ) x) ((udot.1 : ℝ → ℂ) x)) =ᵐ[ouMeasure a]
        fun x => (H0_r x : ℂ) * udot_r x := by
      filter_upwards [hh₀_ae, (ouRep_spec ha (mem_formDomain_of_ouDomain ha udot)).2.1] with x hh hu
      rw [hh, hu, RCLike.inner_apply, mul_comm, Complex.conj_ofReal]
    rw [integral_congr_ae hae_in, integral_ouMeasure]
    have hint_ou : IntegrableOn (fun x => gw a x * ‖(H0_r x : ℂ) * udot_r x‖) (Ioi 0) := by
      have h1 := (hint_all.congr hae_in).norm
      unfold ouMeasure at h1
      rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
      have h1' : IntegrableOn (fun x => ‖(H0_r x : ℂ) * udot_r x‖ * (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) :=
        ⟨h1.1, h1.2⟩
      refine h1'.congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a x).le,
        show ouW a x = gw a x by unfold ouW gw; congr 1; ring, mul_comm]
    have hnorm_in : ‖∫ x in Ioi 0, ouW a x • ((H0_r x : ℂ) * udot_r x)‖ ≤
        ∫ x in Ioi 0, gw a x * ‖(H0_r x : ℂ) * udot_r x‖ := by
      calc ‖∫ x in Ioi 0, ouW a x • ((H0_r x : ℂ) * udot_r x)‖
          ≤ ∫ x in Ioi 0, ‖ouW a x • ((H0_r x : ℂ) * udot_r x)‖ := norm_integral_le_integral_norm _
        _ = ∫ x in Ioi 0, gw a x * ‖(H0_r x : ℂ) * udot_r x‖ := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ouW_pos a x),
              show ouW a x = gw a x by unfold ouW gw; congr 1; ring]
    have hu : Ioc 0 x_c ∪ Ioi x_c = Ioi 0 := Ioc_union_Ioi_eq_Ioi hxc0
    rw [← hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_ou.mono_set Ioc_subset_Ioi_self) (hint_ou.mono_set (Ioi_subset_Ioi hxc0))] at hnorm_in
    -- Cold integral on `Ioc 0 x_c`
    have hI_cold : ∫ x in Ioc 0 x_c, gw a x * ‖(H0_r x : ℂ) * udot_r x‖ ≤
        C_cold * (a + 1) ^ k_cold * μ := by
      have hpt : ∀ x ∈ Ioc 0 x_c, gw a x * ‖(H0_r x : ℂ) * udot_r x‖ ≤ C_cold * (a + 1) ^ k_cold * μ :=
        fun x hx => by
          have hxm : x ∈ Icc 0 x_c := ⟨hx.1.le, hx.2⟩
          have hf_le1 : f x / f 0 ≤ 1 := (div_le_one hf0_pos).mpr (hDir.hfcold x hxm)
          have hf_nn : 0 ≤ f x / f 0 := div_nonneg (hDir.henv x hx.1.le).1.le hf0_pos.le
          have hH0_nn : 0 ≤ H0_r x := mul_nonneg (div_nonneg (gw_pos _ _).le (gw_pos _ _).le) hf_nn
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH0_nn]
          have heq : gw a x * (H0_r x * ‖udot_r x‖) = (f x / f 0) * (gw (a / ν) x * ‖udot_r x‖) := by
            simp only [H0_r]; field_simp [(gw_pos a x).ne']
          rw [heq]
          exact (mul_le_of_le_one_left (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) hf_le1).trans
            (hcold_bd x hxm)
      have hmono := setIntegral_mono_on (hint_ou.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => C_cold * (a + 1) ^ k_cold * μ) (Ioc 0 x_c))
        measurableSet_Ioc hpt
      have h1 : ∫ _ in Ioc 0 x_c, C_cold * (a + 1) ^ k_cold * μ = x_c * (C_cold * (a + 1) ^ k_cold * μ) := by
        simp [Real.volume_real_Ioc_of_le hxc0]
      rw [h1] at hmono
      exact hmono.trans (mul_le_of_le_one_left (by positivity) hxc1)
    -- Exterior integral on `Ioi x_c` via Cauchy–Schwarz + `ampdiagv4_ext_H0_L2`
    have hI_ext : ∫ x in Ioi x_c, gw a x * ‖(H0_r x : ℂ) * udot_r x‖ ≤
        10 ^ 13 * a ^ 4 * μ * Ps * (C_col * (a + 1) ^ k_col) := by
      obtain ⟨hExt_int, hExt_bd⟩ := ampdiagv4_ext_H0_L2 ha800 hν1 hν2 hDir hPs_xc_a
      let u1 : ℝ → ℝ := fun x => Real.sqrt (gw a x) * |H0_r x|
      let u2 : ℝ → ℝ := fun x => Real.sqrt (gw a x) * ‖udot_r x‖
      have hu1_sq : (fun x => u1 x ^ 2) = fun x => gw a x * (H0_r x) ^ 2 := by
        ext x; simp only [u1, mul_pow, Real.sq_sqrt (gw_pos a x).le, sq_abs]
      have hu2_sq : (fun x => u2 x ^ 2) = fun x => gw a x * ‖udot_r x‖ ^ 2 := by
        ext x; simp only [u2, mul_pow, Real.sq_sqrt (gw_pos a x).le]
      have hu2_int_all : IntegrableOn (fun x => gw a x * ‖udot_r x‖ ^ 2) (Ioi 0) ∧
          ∫ x in Ioi 0, gw a x * ‖udot_r x‖ ^ 2 = ‖udot.1‖ ^ 2 := by
        have h1 : Integrable (fun x => ‖(udot.1 : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
        have hae_u : (fun x => ‖(udot.1 : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a] fun x => ‖udot_r x‖ ^ 2 := by
          filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha udot)).2.1] with x hx; rw [hx]
        have h2 := h1.congr hae_u
        unfold ouMeasure at h2
        rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
        have h2' : IntegrableOn (fun x => ‖udot_r x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) :=
          ⟨h2.1, h2.2⟩
        have hint : IntegrableOn (fun x => gw a x * ‖udot_r x‖ ^ 2) (Ioi 0) := by
          refine h2'.congr_fun (fun x _ => ?_) measurableSet_Ioi
          dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a x).le,
            show ouW a x = gw a x by unfold ouW gw; congr 1; ring, mul_comm]
        refine ⟨hint, ?_⟩
        rw [norm_sq_eq_integral, integral_congr_ae hae_u, integral_ouMeasure_real]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        rw [show ouW a x = gw a x by unfold ouW gw; congr 1; ring]
      have hu1_c : ContinuousOn u1 (Ioi x_c) :=
        (Real.continuous_sqrt.comp (continuous_gw a)).continuousOn.mul
          ((((continuous_gw (a / ν)).continuousOn.div (continuous_gw a).continuousOn fun x _ => (gw_pos a x).ne').mul
            ((hDir.hfc.mono fun x hx => hxc0.trans (mem_Ioi.mp hx).le).div_const (f 0))).abs)
      have hu2_c : ContinuousOn u2 (Ioi x_c) :=
        (Real.continuous_sqrt.comp (continuous_gw a)).continuousOn.mul
          ((ouRep_spec ha (mem_formDomain_of_ouDomain ha udot)).1.mono
            (fun x hx => hxc0.trans (mem_Ioi.mp hx).le)).norm
      have hcs := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict (Ioi x_c)) (u := u1) (v := u2)
        (fun x => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (fun x => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (hu1_c.aestronglyMeasurable measurableSet_Ioi)
        (hu2_c.aestronglyMeasurable measurableSet_Ioi)
        (by rw [hu1_sq]; exact hExt_int)
        (by rw [hu2_sq]; exact hu2_int_all.1.mono_set (Ioi_subset_Ioi hxc0))
      have heq_in : ∫ x in Ioi x_c, gw a x * ‖(H0_r x : ℂ) * udot_r x‖ = ∫ x in Ioi x_c, u1 x * u2 x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        simp only [u1, u2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsq := Real.mul_self_sqrt (gw_pos a x).le
        calc gw a x * (|H0_r x| * ‖udot_r x‖) = (Real.sqrt (gw a x) * Real.sqrt (gw a x)) * (|H0_r x| * ‖udot_r x‖) := by
              rw [hsq]
          _ = Real.sqrt (gw a x) * |H0_r x| * (Real.sqrt (gw a x) * ‖udot_r x‖) := by ring
      have hu2_le : Real.sqrt (∫ x in Ioi x_c, u2 x ^ 2) ≤ C_col * (a + 1) ^ k_col := by
        rw [hu2_sq]
        have hsub := setIntegral_mono_set hu2_int_all.1
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ =>
            mul_nonneg (gw_pos a x).le (sq_nonneg _)))
          (Eventually.of_forall (Ioi_subset_Ioi hxc0))
        rw [hu2_int_all.2] at hsub
        exact ((Real.sqrt_le_sqrt hsub).trans_eq (Real.sqrt_sq (norm_nonneg _))).trans
          ((norm_fst_le (dom0Incl ha φdot)).trans hcol_bd)
      rw [heq_in]
      refine hcs.trans ?_
      rw [hu1_sq]
      exact mul_le_mul hExt_bd hu2_le (Real.sqrt_nonneg _) (by positivity)
    rw [← hu]
    exact hnorm_in.trans (add_le_add hI_cold hI_ext)
  -- Combine `c0 * inner ℂ h₀ udot.1` and `J φdot`
  rw [hψA_dec]
  refine (norm_add_le _ _).trans ?_
  let k_tot : ℕ := max (k_cold + 65) (max (k_col + 71) (kJ + k_col + 3))
  have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (le_add_of_nonneg_right zero_le_one) 2
  have ha4 : a ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ ha.le (le_add_of_nonneg_right zero_le_one) 4
  have hT1 : ‖(c0 : ℂ) * inner ℂ h₀ udot.1‖ ≤
      (Kp * C_cold + 120 * 10 ^ 13 * Kp * C_col) * (a + 1) ^ k_tot * μ * Pstar a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul hc0_bd hinner_bd (norm_nonneg _) (by positivity)
    rw [mul_add] at h1
    have h1a : Kp * (a + 1) ^ 65 * (C_cold * (a + 1) ^ k_cold * μ) ≤
        Kp * C_cold * (a + 1) ^ k_tot * μ * Pstar a := by
      have hp : (a + 1) ^ (k_cold + 65) ≤ (a + 1) ^ k_tot := pow_le_pow_right₀ ha1 (le_max_left _ _)
      calc Kp * (a + 1) ^ 65 * (C_cold * (a + 1) ^ k_cold * μ)
          = Kp * C_cold * ((a + 1) ^ k_cold * (a + 1) ^ 65) * μ * 1 := by ring
        _ = Kp * C_cold * (a + 1) ^ (k_cold + 65) * μ * 1 := by rw [← pow_add]
        _ ≤ Kp * C_cold * (a + 1) ^ k_tot * μ * Pstar a :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hμ0.le)
              hPst_ge1 zero_le_one (by positivity)
    have h1b : Kp * (a + 1) ^ 65 * (10 ^ 13 * a ^ 4 * μ * Ps * (C_col * (a + 1) ^ k_col)) ≤
        120 * 10 ^ 13 * Kp * C_col * (a + 1) ^ k_tot * μ * Pstar a := by
      have hp : (a + 1) ^ (k_col + 71) ≤ (a + 1) ^ k_tot :=
        pow_le_pow_right₀ ha1 ((le_max_left _ _).trans (le_max_right _ _))
      calc Kp * (a + 1) ^ 65 * (10 ^ 13 * a ^ 4 * μ * Ps * (C_col * (a + 1) ^ k_col))
          ≤ Kp * (a + 1) ^ 65 * (10 ^ 13 * a ^ 4 * μ * (120 * a ^ 2 * Pstar a) * (C_col * (a + 1) ^ k_col)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPs_Pstar (by positivity)) (by positivity)) (by positivity)
        _ = 120 * 10 ^ 13 * Kp * C_col * ((a + 1) ^ k_col * (a + 1) ^ 65 * (a ^ 4 * a ^ 2)) * μ * Pstar a := by ring
        _ ≤ 120 * 10 ^ 13 * Kp * C_col * ((a + 1) ^ k_col * (a + 1) ^ 65 * ((a + 1) ^ 4 * (a + 1) ^ 2)) * μ * Pstar a := by
            have h6 : a ^ 4 * a ^ 2 ≤ (a + 1) ^ 4 * (a + 1) ^ 2 := mul_le_mul ha4 ha2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity)) hμ0.le) hPst0.le
        _ = 120 * 10 ^ 13 * Kp * C_col * (a + 1) ^ (k_col + 71) * μ * Pstar a := by
            rw [← pow_add, ← pow_add, ← pow_add, show k_col + 65 + (4 + 2) = k_col + 71 by omega]
        _ ≤ 120 * 10 ^ 13 * Kp * C_col * (a + 1) ^ k_tot * μ * Pstar a :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp (by positivity)) hμ0.le) hPst0.le
    exact h1.trans ((add_le_add h1a h1b).trans_eq (by ring))
  have hT2 : ‖J (dom0Incl ha φdot)‖ ≤ 120 * Kp * C_col * (a + 1) ^ k_tot * μ * Pstar a := by
    have hp : (a + 1) ^ (kJ + k_col + 3) ≤ (a + 1) ^ k_tot :=
      pow_le_pow_right₀ ha1 ((le_max_right _ _).trans (le_max_right _ _))
    calc ‖J (dom0Incl ha φdot)‖ ≤ ‖J‖ * ‖dom0Incl ha φdot‖ := J.le_opNorm _
      _ ≤ (Kp * (a + 1) ^ (kJ + 1) * μ * (120 * a ^ 2 * Pstar a)) * (C_col * (a + 1) ^ k_col) :=
          mul_le_mul (hJ_bd.trans (mul_le_mul_of_nonneg_left hPd_Pstar (by positivity))) hcol_bd
            (norm_nonneg _) (by positivity)
      _ = 120 * Kp * C_col * ((a + 1) ^ (kJ + 1) * (a + 1) ^ k_col * a ^ 2) * μ * Pstar a := by ring
      _ ≤ 120 * Kp * C_col * ((a + 1) ^ (kJ + 1) * (a + 1) ^ k_col * (a + 1) ^ 2) * μ * Pstar a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by positivity)) hμ0.le) hPst0.le
      _ = 120 * Kp * C_col * (a + 1) ^ (kJ + k_col + 3) * μ * Pstar a := by
          rw [← pow_add, ← pow_add, show kJ + 1 + k_col + 2 = kJ + k_col + 3 by omega]
      _ ≤ 120 * Kp * C_col * (a + 1) ^ k_tot * μ * Pstar a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp (by positivity)) hμ0.le) hPst0.le
  exact (add_le_add hT1 hT2).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
/-- **Theorem `ampdiagv4:theorem` for the constructed family (`paper.txt` lines 15514–15566)**:
In the fixed physical core normalization (`φ_amp_dom`, `ℓ_amp(t) := (dom0EvalU0 ha).comp (Pi_amp_dom t)`):
1. `‖ψ_amp (dom0Incl ha (β • deriv φ_amp_dom β))‖ ≤ C_diag * (a + 1) ^ k_diag * Pr.μ * Pstar a`,
2. `ℓ_amp` is `ContDiffOn ℝ 1` on `ball β δ` with `ℓ_amp β = ψ_amp`,
3. exact physical cancellation
   `(β • deriv ℓ_amp β) (φ_amp : H₀) + ψ_amp (dom0Incl ha (β • deriv φ_amp_dom β)) = 0`,
4. `‖(β • deriv ℓ_amp β) (φ_amp : H₀)‖ ≤ C_diag * (a + 1) ^ k_diag * Pr.μ * Pstar a`. -/
theorem ampdiagv4_theorem_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_diag : ℝ) (k_diag : ℕ), 0 ≤ C_diag ∧ ∃ β_min : ℝ, ∀ β ≥ β_min,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (δ : ℝ)
        (Pi_amp_dom : ℝ →
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] dom0Submodule ha)
        (φ_amp_dom : ℝ → dom0Submodule ha)
        (lamA : ℝ)
        (φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        let ℓ_amp : ℝ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ :=
          fun t => (dom0EvalU0 ha).comp (Pi_amp_dom t)
        0 < δ ∧
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        ContDiffOn ℝ 1 Pi_amp_dom (ball β δ) ∧
        ContDiffOn ℝ 1 φ_amp_dom (ball β δ) ∧
        ContDiffOn ℝ 1 ℓ_amp (ball β δ) ∧
        ℓ_amp β = ψA ∧
        φ_amp_dom β = dom0OfDom ha φA ∧
        actualLamA K K' ν N₀ β = lamA ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA =
          (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        -- (1) Sharp physical diagonal amplitude connection (`ampdiagv4:connection`)
        ‖ψA (dom0Incl ha (β • deriv φ_amp_dom β))‖ ≤
          C_diag * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_diag * Pr.μ * Pstar (mZero K K' β ν).2.2.2.1 ∧
        -- (2) Exact cancellation identity `(ℓ̇_{amp,phys}) φ_amp + ψ_amp (φ̇_amp) = 0`
        (β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
          ψA (dom0Incl ha (β • deriv φ_amp_dom β)) = 0 ∧
        -- (3) Equivalent dual functional derivative bound
        ‖(β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          C_diag * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_diag * Pr.μ * Pstar (mZero K K' β ν).2.2.2.1 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_cold, C_col, Cq, k_cold, k_col, hCcold0, hCcol0, _, β_cold, hcold⟩ :=
    ampdiagv4_cold_family hF hν1 hν2 hN₀
  obtain ⟨_, _, Kp, _, kJ, _, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_f0, hf0_all⟩ := mZero_f0 hF
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨A_xc, hA_xc⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (204 : ℝ) (1 / 3) 2 (by norm_num))
  let C_diag : ℝ := Kp * C_cold + 120 * 10 ^ 13 * Kp * C_col + 120 * Kp * C_col
  let k_diag : ℕ := max (k_cold + 65) (max (k_col + 71) (kJ + k_col + 3))
  refine ⟨C_diag, k_diag, by positivity,
    max (max (max β_cold β_amp) (max β_core β_f0)) (max β_pk (Real.exp (max 800 A_xc))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_cold, hβ_amp⟩, hβ_core, hβ_f0⟩, hβ_pk, hβ_exp⟩ := hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  -- Unpack upstream theorems at `β`
  obtain ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, Ps, lamA, φA, ψA,
    hδ, hPE, hPμ, hPF, _, hDir, hPa_cd, hφdom_cd, hφdom_props, hPi_amp_at_β, hφdom_at_β,
    hactA, hlamA_lt, hφA_eig, hφA0, hψA1, hcol_bd, hcold_bd, hR_a_riesz⟩ := hcold β hβ_cold
  obtain ⟨ha_a, P_a, lamA_a, φA_a, ψA_a, wu_a, wv_a, h₀_a, J_a, Pd_a,
    hDA, honlyA_a, _, _, _, hDir_a, hh₀_ae, hψA_a_dec, _, _, _, hJ_bd, _,
    _, hc0_hi, _, _, _, _, _, _, _, hc0_pos, _⟩ := hamp β hβ_amp
  obtain ⟨ha_pk, Pr_pk, R_pk, _, _, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    _, _, _, _, _, _, _, hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, _⟩ := hpk β hβ_pk
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  have hf0_eq : asmF K K' β ν (mZero K K' β ν) 0 = β * ν := hf0_all β hβ_f0 ν hνI
  have ha_big : max 800 A_xc ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have ha800 : 800 ≤ (mZero K K' β ν).2.2.2.1 := (le_max_left 800 A_xc).trans ha_big
  have ha_xc : A_xc ≤ (mZero K K' β ν).2.2.2.1 := (le_max_right 800 A_xc).trans ha_big
  have ha1_le : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  -- Scale bounds `a * (200 log Ps + 4) ≤ Ps`, `Ps ≤ 120 a^2 Pstar a`, `Pd_a ≤ 120 a^2 Pstar a`
  have hP_le_Pstar : ∀ P', P' * exp (-((mZero K K' β ν).2.2.2.1 / 2)) ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 →
      P' ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 := fun P' hm2 => by
    have h1 : P' ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * exp ((mZero K K' β ν).2.2.2.1 / 2) := by
      have h := mul_le_mul_of_nonneg_right hm2 (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h; exact h
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1_le
    calc P' ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * (1 * exp ((mZero K K' β ν).2.2.2.1 / 2)) := by
          simpa only [one_mul] using h1
      _ ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 *
            (Real.sqrt (mZero K K' β ν).2.2.2.1 * exp ((mZero K K' β ν).2.2.2.1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (exp_pos _).le) (by positivity)
      _ ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 :=
          mul_le_mul_of_nonneg_left (Pstar_bounds ha1_le).1 (by positivity)
  have hPs_Pstar := hP_le_Pstar Ps hDir.hm1.2
  have hPd_Pstar := hP_le_Pstar Pd_a hDir_a.hm1.2
  have hPs_xc_a : (mZero K K' β ν).2.2.2.1 * (200 * log Ps + 4) ≤ Ps := by
    have hlog_le : log Ps ≤ (mZero K K' β ν).2.2.2.1 :=
      (Real.log_le_iff_le_exp (lt_of_lt_of_le (by norm_num) (P_large hDir.ha hDir.hPa.1))).mpr hDir.hPa.2
    have h2 : (mZero K K' β ν).2.2.2.1 * (200 * log Ps + 4) ≤ 204 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
      nlinarith only [hlog_le, ha1_le]
    have h3 : 204 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ≤ exp ((mZero K K' β ν).2.2.2.1 / 3) := by
      have h := hA_xc _ ha_xc
      rwa [show 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 by ring] at h
    exact h2.trans (h3.trans hDir.hPa.1)
  -- Identify `ψA_a = ψA`!
  have hop_pk : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_pk.trans hPE.symm)
      (fun x => (hPF_pk x).trans (hPF x).symm) (hPμ_pk.trans hPμ.symm) U
  have hop_a : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P_a.Vm P_a.Bm (P_a.Cm hν0) (P_a.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hDA.hPE.trans hPE.symm)
      (fun x => (hDA.hPF x).trans (hPF x).symm) (hDA.hPμ.trans hPμ.symm) U
  let ra : ℝ := 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)
  have hra0 : 0 < ra := lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hlamA_eq_pk : lamA = lamA_pk := by
    rw [← hactA]; exact actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk
  have hlamA_a_eq_pk : lamA_a = lamA_pk := by
    obtain ⟨w_p, hw_ne, hw_eig⟩ := hlamA_pk_ex
    exact (Complex.ofReal_injective (honlyA_a w_p (lamA_pk : ℂ) hw_ne
      ((hop_a w_p).trans ((hop_pk w_p).symm.trans hw_eig))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact habsA_pk))).symm
  have hφA_a_eq : (φA_a : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      ((hop_pk φA_a).trans ((hop_a φA_a).symm.trans hDA.hφe))
      ((hop_pk φA).trans hφA_eig) hDA.hφ0 hφA0 (by rw [hlamA_a_eq_pk]; exact habsA_pk) hlamA_lt
  have hψA_eq : ψA = ψA_a := by
    obtain ⟨R, HR, hRd, _, _⟩ :=
      coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    have hL_pk : coupledLin ha_pk hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) =
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) := LinearMap.ext hop_pk
    have hSa_Pr : sphere (0 : ℂ) ra ⊆
        nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
      rw [← hL_pk]; exact hSa_pk
    have hne : ∀ ζ ∈ sphere (0 : ℂ) ra, ζ - (lamA : ℂ) ≠ 0 := by
      intro ζ hζ h0; rw [sub_eq_zero] at h0; subst h0
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs] at hζ
      linarith only [hζ, hlamA_lt]
    have hψa_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
        ψA_a (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) =
          (lamA : ℂ) * ψA_a (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun U => by
      change ψA_a (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) = _
      rw [← hop_a U, hDA.hψe U, hlamA_a_eq_pk, ← hlamA_eq_pk]
    have hinv : ∀ g, ψA_a (rieszP R 0 ra g) = ψA_a g := fun g => by
      have hpt : EqOn (fun ζ => ψA_a (R ζ g)) (fun ζ => (ζ - (lamA : ℂ))⁻¹ • ψA_a g) (sphere 0 ra) := by
        intro ζ hζ
        have h1 := congrArg ψA_a (HR.right ζ (hSa_Pr hζ) g)
        rw [map_sub, map_smul, smul_eq_mul, hψa_eig ⟨R ζ g, HR.mem ζ (hSa_Pr hζ) g⟩] at h1
        have h2 : (ζ - (lamA : ℂ)) * ψA_a (R ζ g) = ψA_a g := by linear_combination h1
        have h3 := congrArg ((ζ - (lamA : ℂ))⁻¹ * ·) h2
        simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hne ζ hζ), one_mul] using h3
      have hRc := hRd.continuousOn.mono hSa_Pr
      have hint_R : CircleIntegrable (fun ζ => R ζ g) 0 ra :=
        (hRc.clm_apply continuousOn_const).circleIntegrable hra0.le
      have hev : (∮ ζ in C(0, ra), R ζ) g = ∮ ζ in C(0, ra), R ζ g :=
        (clm_circleIntegral (ContinuousLinearMap.apply ℂ _ g) (hRc.circleIntegrable hra0.le)).symm
      unfold rieszP cInt
      simp only [smul_apply, one_smul]
      rw [map_smul, hev, ← clm_circleIntegral ψA_a hint_R, circleIntegral.integral_congr hra0.le hpt,
        circleIntegral.integral_smul_const,
        circleIntegral_sub_inv_in (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt),
        smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne, one_mul]
    apply ContinuousLinearMap.ext; intro g
    have h1 := hinv g
    rw [hR_a_riesz R HR g, map_smul, smul_eq_mul, ← hφA_a_eq, hDA.hψ1, mul_one] at h1
    exact h1
  -- Now apply `ampdiagv4_pairing_at`!
  have hpair : ‖ψA (dom0Incl ha (β • deriv φ_amp_dom β))‖ ≤
      C_diag * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_diag * Pr.μ * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hψA_eq]
    have hh₀_ae' : (h₀_a : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
        fun x => ((gw ((mZero K K' β ν).2.2.2.1 / ν) x / gw (mZero K K' β ν).2.2.2.1 x *
          (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) : ℝ) : ℂ) := by
      simpa only [hf0_eq] using hh₀_ae
    have hc0_bd : |(ouRep ha_a (wu_a : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re| ≤
        Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65 := by
      rw [abs_of_pos hc0_pos]; exact hc0_hi
    have hJ_bd' : ‖J_a‖ ≤ Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ (kJ + 1) * Pr.μ * Pd_a := by
      rw [hPμ]; exact hJ_bd
    exact ampdiagv4_pairing_at ha800 hν1 hν2 hμ0 hCcold0 hCcol0 hKp0 hDir hPs_xc_a hPd_Pstar
      hPs_Pstar hh₀_ae' hψA_a_dec hc0_bd hJ_bd' hcol_bd hcold_bd
  -- Define `ℓ_amp(t) := (dom0EvalU0 ha).comp (Pi_amp_dom t)` and differentiate `ℓ_amp(t) (dom0Incl (φ_amp_dom t)) = 1`
  let H₀ := Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)
  let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ :=
    fun t => (dom0EvalU0 ha).comp (Pi_amp_dom t)
  let compEval : (H₀ →L[ℂ] dom0Submodule ha) →L[ℝ] (H₀ →L[ℂ] ℂ) :=
    ({ toFun := fun T => (dom0EvalU0 ha).comp T
       map_add' := fun S T => ContinuousLinearMap.comp_add _ S T
       map_smul' := fun r T => ContinuousLinearMap.ext fun g => by
         change dom0EvalU0 ha (r • T g) = r • dom0EvalU0 ha (T g)
         exact (dom0EvalU0 ha).map_smul_of_tower r (T g) } :
      (H₀ →L[ℂ] dom0Submodule ha) →ₗ[ℝ] (H₀ →L[ℂ] ℂ)).mkContinuous
      ‖dom0EvalU0 ha‖ fun T => ContinuousLinearMap.opNorm_comp_le _ T
  have hℓ_cd : ContDiffOn ℝ 1 ℓ_amp (ball β δ) := by
    change ContDiffOn ℝ 1 (⇑compEval ∘ Pi_amp_dom) (ball β δ)
    exact compEval.contDiff.comp_contDiffOn hPa_cd
  have hℓ_at_β : ℓ_amp β = ψA := by
    apply ContinuousLinearMap.ext; intro g
    change ouRep ha (dom0Incl ha (Pi_amp_dom β g)).1 0 = ψA g
    rw [hPi_amp_at_β g, Prod.smul_fst]
    have hfm := mem_formDomain_of_ouDomain ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA.2).1⟩
    rw [ouRep_smul_of_mem ha (ψA g) hfm (smul_mem_formDomain ha (ψA g) hfm) le_rfl, hφA0, mul_one]
  have hcancel : (β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
      ψA (dom0Incl ha (β • deriv φ_amp_dom β)) = 0 := by
    have hβ_mem : β ∈ ball β δ := Metric.mem_ball_self hδ
    have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds hβ_mem
    have hd_ℓ : HasDerivAt ℓ_amp (deriv ℓ_amp β) β :=
      ((hℓ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    have hd_φ : HasDerivAt φ_amp_dom (deriv φ_amp_dom β) β :=
      ((hφdom_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    have hd_φH : HasDerivAt (fun t => dom0Incl ha (φ_amp_dom t)) (dom0Incl ha (deriv φ_amp_dom β)) β :=
      ((dom0Incl ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hd_φ
    have hd_pair := hasDerivAt_clm_apply_clm hd_ℓ hd_φH
    have hev1 : (fun t => ℓ_amp t (dom0Incl ha (φ_amp_dom t))) =ᶠ[𝓝 β] fun _ => (1 : ℂ) := by
      filter_upwards [hnhds] with t ht
      change dom0EvalU0 ha (Pi_amp_dom t (dom0Incl ha (φ_amp_dom t))) = 1
      rw [(hφdom_props t ht).1, (hφdom_props t ht).2]
    have hraw : deriv ℓ_amp β (dom0Incl ha (φ_amp_dom β)) + ℓ_amp β (dom0Incl ha (deriv φ_amp_dom β)) = 0 :=
      (hd_pair.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_const β (1 : ℂ))
    rw [hφdom_at_β, dom0Incl_dom0OfDom, hℓ_at_β] at hraw
    have h1 := congrArg (β • ·) hraw
    rw [smul_add, smul_zero] at h1
    have h2 : β • ψA (dom0Incl ha (deriv φ_amp_dom β)) = ψA (dom0Incl ha (β • deriv φ_amp_dom β)) := by
      rw [(dom0Incl ha).map_smul_of_tower, ψA.map_smul_of_tower]
    have h3 : β • deriv ℓ_amp β (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
        (β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := rfl
    rw [h2, h3] at h1
    exact h1
  have hdual_bd : ‖(β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      C_diag * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_diag * Pr.μ * Pstar (mZero K K' β ν).2.2.2.1 := by
    have heq : (β • deriv ℓ_amp β) (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = -ψA (dom0Incl ha (β • deriv φ_amp_dom β)) :=
      eq_neg_of_add_eq_zero_left hcancel
    rw [heq, norm_neg]; exact hpair
  exact ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, lamA, φA, ψA,
    hδ, hPE, hPμ, hPF, hPa_cd, hφdom_cd, hℓ_cd, hℓ_at_β, hφdom_at_β, hactA,
    hφA_eig, hφA0, hψA1, hpair, hcancel, hdual_bd⟩

end AmpDiagTheorem

end ThermoBlowup.Wave2
