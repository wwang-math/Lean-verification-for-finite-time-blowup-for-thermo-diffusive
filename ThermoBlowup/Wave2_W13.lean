/-
Copyright (c) 2026. All rights reserved.

# Track W (Wave 2) — Module W13: Unconditional Lemma `pinmodesv4:ordinary` and Theorem `driftsourcev4:theorem`

Full unconditional operator-level formalization on the constructed family `ColdFamily K K'` for:
1. **Unconditional Lemma `pinmodesv4:ordinary`** (`pinmodesv4_ordinary_unconditional_family`):
   Discharges the Track B localized frame-column hypothesis of `Wave2_W3.pinmodesv4_ordinary_family`
   via `BurnRows1.burnlowv4_frame_family`, yielding the completely unconditional circle and
   reduced-resolvent strip estimates `sup_{I_K} |R(z) g| ≤ C (a + 1)^D √Ps ‖g‖` (`|z| = ρ a`) and
   `sup_{I_K} |R_Q(z) g| ≤ 2 C (a + 1)^D √Ps ‖g‖` (`|z| ≤ ρ a / 2`).
2. **Theorem `driftsourcev4:theorem`** (`paper.txt` lines 16382–16466, equations
   `driftsourcev4:thermal`, `driftsourcev4:circle`, `driftsourcev4:reduced`):
   - **Free physical thermal kernel estimates (`driftsourcev4:thermal`)**
     (`driftsourcev4_physGamma_bounds`): on `|z| = ρ a` (`0 < ρ ≤ 1/32`) and `x ∈ [3/4, 5/4]`,
     `‖physGamma a z x y‖ ≤ C_th a²` for `y ∈ [0, 2]` and
     `‖physGamma a z x y‖ ≤ C_th a² e^{a x² / 2} (1 + y) m(y)` for all `y ≥ 0`
     (hence `≤ N(a) Ps (1 + y) m(y)` on `I_M`);
   - **Exact free thermal kernel representation** (`ouRep_thermal_eq_physGamma`):
     `ouRep ha (Γ z g) x = ∫₀^∞ physGamma a z x y * gf y dy` for all `g ∈ 𝓗` and `x ∈ [3/4, 5/4]`;
   - **Actual central drift-source response (`driftsourcev4_theorem_family`)**:
     for BOTH normalized real central columns `φ ∈ {φS, φA}` (with Hilbert unit norm
     `‖φS.1‖² + ‖φS.2‖² = 1` and `ouRep φA.1 0 = 1`, and in fact for every weak eigenvector
     with `‖φ‖ ≤ 1`), for `D φ = (-dilOp ha φ.1, -dilOp ha φ.2)` (and identically for
     `(dilOp ha φ.1, dilOp ha φ.2)`):
     * `sup_{I_M} |R(z) (D φ)| ≤ C (a + 1)^D` on `|z| = ρ a` (`driftsourcev4:circle`);
     * `sup_{I_M} |R_Q(z) (D φ)| ≤ 2 C (a + 1)^D` on `|z| ≤ ρ a / 2` (`driftsourcev4:reduced`, part 1);
     * `‖ℓ(β) (R_Q(z) (D φ))‖ ≤ C (a + 1)^D / Ps` (and `/ P_b`) for every `C¹` compactly supported
       pin `ω` (`driftsourcev4:reduced`, part 2).
-/
import ThermoBlowup.Wave2_W2
import ThermoBlowup.Wave2_W3
import ThermoBlowup.Wave2_W5
import ThermoBlowup.BurnRows1
import ThermoBlowup.CentralSp7
import ThermoBlowup.CPProfileStated
import ThermoBlowup.PocketTwoFamily

open Real Complex MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Wave2

/-! ### Section 1: Unconditional Lemma `pinmodesv4:ordinary` -/

section UnconditionalOrdinary

variable {K K' : ℝ → ℝ → ℝ}

private lemma coupledLin_eq_of_profile_eq' {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {P₁ P₂ : CoupledProfile}
    (hE : P₁.E = P₂.E) (hμ : P₁.μ = P₂.μ) (hF : ∀ x, P₁.F x = P₂.F x) :
    coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) =
      coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0) := by
  have hVm : (P₁.Vm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = P₂.Vm.op :=
    BurnRows.mult_op_eq_of_eq P₁.Vm P₂.Vm fun x => by
      show P₁.μ - P₁.E x = P₂.μ - P₂.E x; rw [hE, hμ]
  have hBm : (P₁.Bm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = P₂.Bm.op :=
    BurnRows.mult_op_eq_of_eq P₁.Bm P₂.Bm fun x => by
      show -P₁.F x = -P₂.F x; rw [hF x]
  have hCm : ((P₁.Cm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (P₂.Cm hν0).op :=
    BurnRows.mult_op_eq_of_eq (P₁.Cm hν0) (P₂.Cm hν0) fun x => by
      show ν⁻¹ * P₁.E x = ν⁻¹ * P₂.E x; rw [hE]
  have hRm : ((P₁.Rm hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (P₂.Rm hν0).op :=
    BurnRows.mult_op_eq_of_eq (P₁.Rm hν0) (P₂.Rm hν0) fun x => by
      show ν⁻¹ * P₁.F x = ν⁻¹ * P₂.F x; rw [hF x]
  ext1 w
  show coupledOp ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) w =
    coupledOp ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0) w
  unfold coupledOp blockOp couplingOp commonOp
  have h1 : (mulOp P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound :
      Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = P₁.Vm.op := rfl
  have h2 : (mulOp P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound :
      Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = P₂.Vm.op := rfl
  rw [h1, h2, hVm, hBm, hCm, hRm]

set_option maxHeartbeats 1200000 in
/-- **Unconditional Lemma `pinmodesv4:ordinary`** on the constructed family `ColdFamily K K'`:
discharges the Track B localized frame-column hypothesis of `Wave2_W3.pinmodesv4_ordinary_family`
via `BurnRows1.burnlowv4_frame_family`. -/
theorem pinmodesv4_ordinary_unconditional_family (hF : ColdFamily K K') {ν ρ Kw : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hKw : 0 ≤ Kw) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (_ : 0 < Ps),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)))
          (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)))) R ∧
        DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
          (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith)))) ∧
        sphere (0 : ℂ) (ρ * (mZero K K' β ν).2.2.2.1) ⊆
          nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith))) ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        let a := (mZero K K' β ν).2.2.2.1
        let N := C * (a + 1) ^ D
        (∀ z ∈ sphere (0 : ℂ) (ρ * a),
          ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
            R10.pairFormDomain ha (R z g) ∧
            R10.stripSup ha Ps Kw (R z g) ≤ N * Real.sqrt Ps * ‖g‖ ∧
            ∀ x ∈ R10.obsStrip Ps Kw,
              ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ N * Real.sqrt Ps * ‖g‖) ∧
        (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
          ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
            R10.pairFormDomain ha (reducedResOp R (ρ * a) z g) ∧
            R10.stripSup ha Ps Kw (reducedResOp R (ρ * a) z g) ≤ 2 * N * Real.sqrt Ps * ‖g‖ ∧
            ∀ x ∈ R10.obsStrip Ps Kw,
              ‖ouRep ha (reducedResOp R (ρ * a) z g).1 x‖ +
                ‖ouRep ha (reducedResOp R (ρ * a) z g).2 x‖ ≤
                4 * N * Real.sqrt Ps * ‖g‖) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_fr, D_fr_r, hCfr0, hDfr0, β_fr, hfr⟩ :=
    BurnRows.burnlowv4_frame_family hF hν1 hν2 hρ0 hρ1 hKw
  set D_fr : ℕ := Nat.ceil D_fr_r with hDfr_def
  obtain ⟨C, hC0, D, β_ord, hord⟩ :=
    pinmodesv4_ordinary_family hF hν1 hν2 hρ0 hρ1 hKw hCfr0 D_fr
  obtain ⟨β_core, hcore⟩ := core_facts hF
  refine ⟨C, hC0, D, max (max β_fr β_ord) (max β_core (Real.exp 1)), fun β hβ => ?_⟩
  have hβ_fr : β_fr ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ_ord : β_ord ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ_core : β_core ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ_e1 : Real.exp 1 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  obtain ⟨ha, Pr, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPF, HΓ, HΦ, HR, hRd, hSph, hPs_max, h_imp⟩ :=
    hord β hβ_ord
  obtain ⟨ha', P', Γ', Φ', Ps', hPs', hPE', hPμ', hPF', HΓ', HΦ', hPs'_max, hfr_z⟩ :=
    hfr β hβ_fr
  have hPs_eq : Ps' = Ps := by
    obtain ⟨ξm, hξm, hm, rfl⟩ := hPs_max
    obtain ⟨ξm', hξm', hm', rfl⟩ := hPs'_max
    have h1 := hm ξm' hξm'
    have h2 := hm' ξm hξm
    simp only [asmP]; rw [le_antisymm h1 h2]
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by
    have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos 1) hβ_e1
    have h1 : 1 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβ_e1
    exact h1.trans (hcore β hβ_core ν hνI).2.1
  have hME_eq : (P'.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = Pr.ME.op :=
    BurnRows.mult_op_eq_of_eq P'.ME Pr.ME fun x => by show P'.E x = Pr.E x; rw [hPE', hPE]
  have hSr_eq : ((P'.Sr hν0).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = (Pr.Sr hν0).op :=
    BurnRows.mult_op_eq_of_eq (P'.Sr hν0) (Pr.Sr hν0) fun x => by
      show Real.sqrt (ν⁻¹ * P'.F x) = Real.sqrt (ν⁻¹ * Pr.F x); rw [hPF', hPF]
  have hΦ_eq := BurnRows.fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le (hPE'.trans hPE.symm)
    (hPμ'.trans hPμ.symm) HΦ' HΦ
  have hFrameHyp : ∀ z : ℂ, ‖z‖ = ρ * (mZero K K' β ν).2.2.2.1 →
      ∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
      ∀ x ∈ R10.obsStrip Ps Kw,
        ‖ouRep ha ((Γ z).comp (1 - (Pr.ME.op :
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp (Φ z))
          (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h)) x‖ ≤
          C_fr * ((mZero K K' β ν).2.2.2.1 + 1) ^ D_fr * ‖h‖ := by
    intro z hzn h x hx
    obtain ⟨hz, hz0, hzΓ, hzΦ', hfac, -, hSr_loc, -⟩ := hfr_z z hzn
    have hΓz : Γ' z = Γ z := by
      have h1 := (BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ' hz hz0).2
      have h2 := (BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ hz hz0).2
      rw [h1, h2]
    have hΦz : Φ' z = Φ z := hΦ_eq.2 z hzΦ'
    have hEq : (Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp (Φ z)) ((Pr.Sr hν0).op h) =
        frameB ha hz hz0 ν P'.μ (Φ' z ((P'.Sr hν0).op h)) := by
      rw [← hΓz, ← hΦz, ← hME_eq, ← hSr_eq]
      exact hfac ((P'.Sr hν0).op h)
    rw [hEq]
    have hx' : x ∈ R10.obsStrip Ps' Kw := hPs_eq.symm ▸ hx
    have hbd := (hSr_loc h).2 x hx'
    have hapow : (mZero K K' β ν).2.2.2.1 ^ D_fr_r ≤
        ((mZero K K' β ν).2.2.2.1 + 1) ^ D_fr := by
      calc (mZero K K' β ν).2.2.2.1 ^ D_fr_r
          ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ D_fr_r :=
            Real.rpow_le_rpow ha.le (by linarith only) hDfr0
        _ ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ (D_fr : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [ha1]) (Nat.le_ceil D_fr_r)
        _ = ((mZero K K' β ν).2.2.2.1 + 1) ^ D_fr := Real.rpow_natCast _ _
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hapow hCfr0) (norm_nonneg h))
  obtain ⟨hcirc, hred⟩ := h_imp hFrameHyp
  exact ⟨ha, Pr, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPF, HΓ, HΦ, HR, hRd, hSph, hPs_max, hcirc, hred⟩

end UnconditionalOrdinary

/-! ### Section 2: Free physical thermal kernel bounds (`driftsourcev4:thermal`) and integral identity -/

section ThermalKernel

open KummerFrame

set_option maxHeartbeats 800000 in
/-- **Free physical thermal kernel bounds (`driftsourcev4:thermal`)** on `|z| = ρ a`
(`0 < ρ ≤ 1/32`) and `x ∈ [3/4, 5/4]`:
1. `wronskian a (z / (2a)) 1 ≠ 0`;
2. `‖physGamma a z x y‖ ≤ C_th * a ^ 2` for all `y ∈ [0, 2]`;
3. `‖physGamma a z x y‖ ≤ C_th * a ^ 2 * Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y`
   for all `y ≥ 0`. -/
theorem driftsourcev4_physGamma_bounds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ∃ a_th C_th : ℝ, 1200 ≤ a_th ∧ 0 < C_th ∧
      ∀ a, a_th ≤ a → ∀ z : ℂ, ‖z‖ = ρ * a → ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4),
        wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0 ∧
        (∀ y ∈ Icc (0 : ℝ) 2, ‖physGamma a z x y‖ ≤ C_th * a ^ 2) ∧
        (∀ y : ℝ, 0 ≤ y →
          ‖physGamma a z x y‖ ≤
            C_th * a ^ 2 * Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y) := by
  have hK : IsCompact (Metric.sphere (0 : ℂ) (ρ / 2)) := isCompact_sphere 0 (ρ / 2)
  have hK0 : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), b ≠ 0 := by
    intro b hb h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hb; linarith
  have hKre : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), -1 < b.re := by
    intro b hb; rw [mem_sphere_zero_iff_norm] at hb
    linarith [(abs_le.mp ((Complex.abs_re_le_norm b).trans hb.le)).1]
  obtain ⟨a₂, cW, _, ha₂, hcW, -, hM2⟩ := m2_wronskian_bounds hρ0 hρ
  obtain ⟨a₃, _, CH, ha₃, _, hCH, hMag⟩ := evenHm_magnitude_compact one_pos hK hK0 hKre
  set B : ℝ := ρ / 2
  set CU : ℝ := 528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1)
  set a_th : ℝ := max (max a₂ a₃) (max 1200 (max (128 * (2 * B + 1)) (2 * CU)))
  set C₁ : ℝ := 4 * Real.exp 1 / cW * (2 + 16 * Real.exp 1)
  set C₂ : ℝ := 16 * CH * Real.exp 1 / cW
  set C₃ : ℝ := 24 * CH * Real.exp 1 / cW
  set C_th : ℝ := max (max C₁ C₂) C₃
  have hC₁0 : 0 < C₁ := by positivity
  have hC_th0 : 0 < C_th := lt_of_lt_of_le hC₁0 ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨a_th, C_th, (le_max_left _ _).trans (le_max_right _ _), hC_th0, fun a ha z hz x hx => ?_⟩
  have ha2 : a₂ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha)
  have ha3 : a₃ ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
  have ha12 : (1200 : ℝ) ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have haB : 128 * (2 * B + 1) ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha))
  have haCU : 2 * CU ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha))
  have ha800 : (800 : ℝ) ≤ a := by linarith only [ha12]
  have ha1 : (1 : ℝ) ≤ a := by linarith only [ha12]
  have ha0 : 0 < a := by linarith only [ha12]
  have hx0 : 0 < x := by linarith [hx.1]
  have hx_half : (1 / 2 : ℝ) ≤ x := by linarith [hx.1]
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have hbnorm : ‖b‖ = ρ / 2 := by
    rw [hbdef, norm_div, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]; field_simp
  have hb_sphere : b ∈ Metric.sphere (0 : ℂ) (ρ / 2) := by rwa [mem_sphere_zero_iff_norm]
  have hb_quarter : ‖b‖ ≤ 1 / 4 := by linarith only [hbnorm, hρ]
  have hbre_abs : |b.re| ≤ 1 / 64 := by
    have := (Complex.abs_re_le_norm b).trans hbnorm.le; linarith only [this, hρ]
  have hbre_lo : -(1 / 64 : ℝ) ≤ b.re := (abs_le.mp hbre_abs).1
  have hbre_hi : b.re ≤ 1 / 64 := (abs_le.mp hbre_abs).2
  have h2b_le : (2 : ℝ) ^ b.re ≤ 2 := by
    calc (2 : ℝ) ^ b.re ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hbre_hi])
      _ = 2 := Real.rpow_one 2
  have hW_lo : cW * Real.sqrt a ≤ ‖wronskian a b 1‖ := (hM2 a ha2 b hbnorm 1).2.1
  have hW_nz : wronskian a b 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hW_lo)
  have hYx_hi : ‖recY a b x‖ ≤ Real.exp 1 * (a * x ^ 2 / 2) ^ (-b.re) :=
    (recY_magnitude (B := B) hbnorm.le ha800 haB haCU x hx_half).2
  -- Region 1 (`0 ≤ y ≤ 1/2`): `‖physGamma‖ ≤ C₁ * a ^ 2`
  have hReg1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖physGamma a z x y‖ ≤ C₁ * a ^ 2 := by
    intro y hy0 hyhalf
    have hyx : y ≤ x := by linarith [hx.1]
    have hy1 : y ≤ 1 := by linarith
    rw [physGamma_of_le a z hyx, ← hbdef, norm_mul, norm_neg, norm_div]
    have hpow_x : (a * x ^ 2 / 2) ^ (-b.re) ≤ 4 * Real.sqrt a := by
      rw [show a * x ^ 2 / 2 = a * (x ^ 2 / 2) by ring,
        Real.mul_rpow ha0.le (by positivity : 0 ≤ x ^ 2 / 2)]
      have ha_pow : a ^ (-b.re) ≤ Real.sqrt a := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le ha1 (by linarith only [hbre_lo])
      have hx2_lo : (1 / 4 : ℝ) ≤ x ^ 2 / 2 := by nlinarith [hx.1]
      have hx2_hi : x ^ 2 / 2 ≤ 1 := by nlinarith [hx.2]
      have hx_pow : (x ^ 2 / 2) ^ (-b.re) ≤ 4 := by
        rcases le_or_gt 0 (-b.re) with hnn | hneg
        · calc (x ^ 2 / 2) ^ (-b.re) ≤ (1 : ℝ) ^ (-b.re) :=
                Real.rpow_le_rpow (by positivity) hx2_hi hnn
            _ = 1 := Real.one_rpow _
            _ ≤ 4 := by norm_num
        · have hinv : (x ^ 2 / 2)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
          calc (x ^ 2 / 2) ^ (-b.re) = ((x ^ 2 / 2)⁻¹) ^ b.re := by
                rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            _ ≤ (4 : ℝ) ^ b.re := Real.rpow_le_rpow (by positivity) hinv (by linarith)
            _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := Real.rpow_one 4
      have := mul_le_mul ha_pow hx_pow (Real.rpow_pos_of_pos (by positivity) _).le (Real.sqrt_nonneg a)
      linarith
    have hpref : ‖recY a b x‖ / ‖wronskian a b 1‖ ≤ 4 * Real.exp 1 / cW := by
      have hsqp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
      calc ‖recY a b x‖ / ‖wronskian a b 1‖
          ≤ (Real.exp 1 * (4 * Real.sqrt a)) / (cW * Real.sqrt a) :=
            div_le_div₀ (by positivity)
              (hYx_hi.trans (mul_le_mul_of_nonneg_left hpow_x (Real.exp_pos _).le))
              (by positivity) hW_lo
        _ = 4 * Real.exp 1 / cW := by field_simp
    have hS0 : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ (2 + 16 * Real.exp 1) * a ^ 2 := by
      have h := serSol_cold_poly_bound one_pos ha1 hb_quarter hy0 hy1
      have e : (2 + Real.exp 1 * (2 / (1 : ℝ) + 2) ^ 2) * a ^ 2 = (2 + 16 * Real.exp 1) * a ^ 2 := by
        ring
      rwa [e] at h
    calc ‖recY a b x‖ / ‖wronskian a b 1‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖
        ≤ (4 * Real.exp 1 / cW) * ((2 + 16 * Real.exp 1) * a ^ 2) :=
          mul_le_mul hpref hS0 (norm_nonneg _) (by positivity)
      _ = C₁ * a ^ 2 := by ring
  -- Region 2 (`1/2 ≤ y ≤ x`): `‖physGamma‖ ≤ C₂ / a`
  have hReg2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖physGamma a z x y‖ ≤ C₂ / a := by
    intro y hyhalf hyx
    have hy0 : 0 < y := by linarith
    obtain ⟨-, -, hShi⟩ := hMag a ha3 b hb_sphere y hyhalf
    rw [physGamma_of_le a z hyx, ← hbdef, norm_mul, norm_neg, norm_div]
    have hyx_pow : (y / x) ^ (2 * b.re) ≤ 4 := by
      have hle1 : y / x ≤ 1 := (div_le_one hx0).mpr hyx
      rcases le_or_gt 0 (2 * b.re) with hnn | hneg
      · calc (y / x) ^ (2 * b.re) ≤ (1 : ℝ) ^ (2 * b.re) :=
              Real.rpow_le_rpow (by positivity) hle1 hnn
          _ = 1 := Real.one_rpow _
          _ ≤ 4 := by norm_num
      · have hxy4 : x / y ≤ 4 := by rw [div_le_iff₀ hy0]; linarith [hx.2]
        calc (y / x) ^ (2 * b.re) = (x / y) ^ (-(2 * b.re)) := by
              rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          _ ≤ (4 : ℝ) ^ (-(2 * b.re)) := Real.rpow_le_rpow (by positivity) hxy4 (by linarith)
          _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := Real.rpow_one 4
    have hcancel := rpow_kernel_cancel (r := b.re) ha0 hy0 hx0
    have hnum : ‖recY a b x‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
        (CH * Real.exp 1) * ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re)) := by
      calc _ ≤ (Real.exp 1 * (a * x ^ 2 / 2) ^ (-b.re)) *
            (CH * (Real.sqrt a * y) ^ (2 * b.re - 1)) :=
            mul_le_mul hYx_hi hShi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖recY a b x‖ / ‖wronskian a b 1‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖
        = (‖recY a b x‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖) / ‖wronskian a b 1‖ := by ring
      _ ≤ ((CH * Real.exp 1) * ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re))) /
            (cW * Real.sqrt a) := div_le_div₀ (by positivity) hnum (by positivity) hW_lo
      _ = (CH * Real.exp 1 / cW) *
            ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re) / Real.sqrt a) := by
          ring
      _ = (CH * Real.exp 1 / cW) * ((2 : ℝ) ^ b.re * (y / x) ^ (2 * b.re) / (a * y)) := by
          rw [hcancel]
      _ ≤ (CH * Real.exp 1 / cW) * (2 * 4 / (a * (1 / 2))) := by gcongr
      _ = C₂ / a := by dsimp only [C₂]; field_simp; ring
  -- Region 3 (`x ≤ y`): `‖physGamma‖ ≤ (8 * CH * exp 1 / cW) / a * (1 + y) * exp (-(a*(y² - x²)/2))`
  have hReg3 : ∀ y : ℝ, x ≤ y →
      ‖physGamma a z x y‖ ≤
        (8 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
    intro y hxy
    have hy_half : (1 / 2 : ℝ) ≤ y := by linarith [hx.1]
    have hy0 : 0 < y := by linarith
    obtain ⟨-, -, hSxi⟩ := hMag a ha3 b hb_sphere x hx_half
    have hYy_hi : ‖recY a b y‖ ≤ Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) :=
      (recY_magnitude (B := B) hbnorm.le ha800 haB haCU y hy_half).2
    rw [physGamma_of_ge_exp a z hxy, ← hbdef, norm_mul, norm_neg, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hxy_pow : (x / y) ^ (2 * b.re) ≤ 2 * (1 + y) := by
      have hle1 : x / y ≤ 1 := (div_le_one hy0).mpr hxy
      rcases le_or_gt 0 (2 * b.re) with hnn | hneg
      · calc (x / y) ^ (2 * b.re) ≤ (1 : ℝ) ^ (2 * b.re) :=
              Real.rpow_le_rpow (by positivity) hle1 hnn
          _ = 1 := Real.one_rpow _
          _ ≤ 2 * (1 + y) := by linarith
      · have hyx2 : y / x ≤ 2 * (1 + y) := by rw [div_le_iff₀ hx0]; nlinarith [hx.1]
        calc (x / y) ^ (2 * b.re) = (y / x) ^ (-(2 * b.re)) := by
              rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          _ ≤ (2 * (1 + y)) ^ (-(2 * b.re)) :=
              Real.rpow_le_rpow (by positivity) hyx2 (by linarith)
          _ ≤ (2 * (1 + y)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 2 * (1 + y) := Real.rpow_one _
    have hcancel := rpow_kernel_cancel (r := b.re) ha0 hx0 hy0
    have hnum : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ ≤
        (CH * Real.exp 1) * ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re)) := by
      calc _ ≤ (CH * (Real.sqrt a * x) ^ (2 * b.re - 1)) *
            (Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re)) :=
            mul_le_mul hSxi hYy_hi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hax : a * (1 / 2) ≤ a * x := mul_le_mul_of_nonneg_left (by linarith [hx.1]) ha0.le
    have hfrac : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ / ‖wronskian a b 1‖ ≤
        (8 * CH * Real.exp 1 / cW) / a * (1 + y) := by
      calc _ ≤ ((CH * Real.exp 1) *
            ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re))) /
            (cW * Real.sqrt a) := div_le_div₀ (by positivity) hnum (by positivity) hW_lo
        _ = (CH * Real.exp 1 / cW) *
            ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re) / Real.sqrt a) := by
            ring
        _ = (CH * Real.exp 1 / cW) * ((2 : ℝ) ^ b.re * (x / y) ^ (2 * b.re) / (a * x)) := by
            rw [hcancel]
        _ ≤ (CH * Real.exp 1 / cW) * (2 * (2 * (1 + y)) / (a * (1 / 2))) := by gcongr
        _ = (8 * CH * Real.exp 1 / cW) / a * (1 + y) := by field_simp; ring
    exact mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
  have hinv_a2 : a⁻¹ ≤ a ^ 2 := by
    have h1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
    have h2 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha1
    linarith only [h1, h2]
  have hC1_le : C₁ ≤ C_th := (le_max_left _ _).trans (le_max_left _ _)
  have hC2_le : C₂ ≤ C_th := (le_max_right _ _).trans (le_max_left _ _)
  have hC3_le : C₃ ≤ C_th := le_max_right _ _
  -- Combine into both assertions
  refine ⟨hW_nz, ?_, ?_⟩
  · intro y hy
    rcases le_or_gt y (1 / 2) with hy1 | hy1
    · exact (hReg1 y hy.1 hy1).trans (mul_le_mul_of_nonneg_right hC1_le (sq_nonneg a))
    · rcases le_or_gt y x with hyx | hxy
      · calc ‖physGamma a z x y‖ ≤ C₂ / a := hReg2 y hy1.le hyx
          _ = C₂ * a⁻¹ := div_eq_mul_inv _ _
          _ ≤ C_th * a ^ 2 := mul_le_mul hC2_le hinv_a2 (inv_nonneg.mpr ha0.le) hC_th0.le
      · have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith [hx.1, hxy]
          nlinarith [ha0]
        calc ‖physGamma a z x y‖
            ≤ (8 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) :=
              hReg3 y hxy.le
          _ ≤ (8 * CH * Real.exp 1 / cW) / a * 3 * 1 := by
              gcongr; linarith [hy.2]
          _ = C₃ * a⁻¹ := by dsimp only [C₃]; ring
          _ ≤ C_th * a ^ 2 := mul_le_mul hC3_le hinv_a2 (inv_nonneg.mpr ha0.le) hC_th0.le
  · intro y hy0
    have hexp_eq : Real.exp (a * x ^ 2 / 2) * gw a y = Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
      unfold gw; rw [← Real.exp_add]; congr 1; ring
    rcases le_or_gt y x with hyx | hxy
    · have hexp_ge1 : 1 ≤ Real.exp (a * x ^ 2 / 2) * gw a y := by
        rw [hexp_eq, Real.one_le_exp_iff]
        have : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith [hy0, hyx]
        nlinarith [ha0]
      have hfac_ge1 : 1 ≤ Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y := by
        have h1y : 1 ≤ 1 + y := by linarith
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (Real.exp (a * x ^ 2 / 2) * gw a y) * (1 + y) :=
              mul_le_mul hexp_ge1 h1y zero_le_one (by positivity)
          _ = Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y := by ring
      have hbase : ‖physGamma a z x y‖ ≤ C_th * a ^ 2 := by
        rcases le_or_gt y (1 / 2) with hy1 | hy1
        · exact (hReg1 y hy0 hy1).trans (mul_le_mul_of_nonneg_right hC1_le (sq_nonneg a))
        · calc ‖physGamma a z x y‖ ≤ C₂ / a := hReg2 y hy1.le hyx
            _ = C₂ * a⁻¹ := div_eq_mul_inv _ _
            _ ≤ C_th * a ^ 2 := mul_le_mul hC2_le hinv_a2 (inv_nonneg.mpr ha0.le) hC_th0.le
      calc ‖physGamma a z x y‖ ≤ C_th * a ^ 2 := hbase
        _ ≤ (C_th * a ^ 2) * (Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y) :=
            le_mul_of_one_le_right (by positivity) hfac_ge1
        _ = C_th * a ^ 2 * Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y := by ring
    · have h8_le : 8 * CH * Real.exp 1 / cW ≤ C_th := by
        have hpos : 0 < CH * Real.exp 1 / cW := by positivity
        have h1 : 8 * CH * Real.exp 1 / cW ≤ C₃ := by
          dsimp only [C₃]
          linarith only [hpos, show 24 * CH * Real.exp 1 / cW - 8 * CH * Real.exp 1 / cW =
            16 * (CH * Real.exp 1 / cW) by ring]
        exact h1.trans hC3_le
      calc ‖physGamma a z x y‖
          ≤ (8 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) :=
            hReg3 y hxy.le
        _ = ((8 * CH * Real.exp 1 / cW) * a⁻¹) * (Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y) := by
            rw [← hexp_eq]; ring
        _ ≤ (C_th * a ^ 2) * (Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y) := by
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith only [hy0])) (gw_pos a y).le)
            exact mul_le_mul h8_le hinv_a2 (inv_nonneg.mpr ha0.le) hC_th0.le
        _ = C_th * a ^ 2 * Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y := by ring

private lemma ouW_eq_gw' (a y : ℝ) : ouW a y = gw a y := by
  unfold ouW gw; congr 1; ring

private lemma ouW_eq_gaussWeight' (a y : ℝ) : ouW a y = gaussWeight a y := rfl

set_option maxHeartbeats 800000 in
/-- **Exact integral representation of the free physical thermal resolvent**:
for `a ≥ 1200`, `‖z‖ ≤ a / 32`, `z ≠ 0`, `wronskian a (z / (2a)) 1 ≠ 0`, `x ∈ [3/4, 5/4]`,
and any `g : Lp ℂ 2 (ouMeasure a)` with a.e. representative `gf`,
`ouRep ha (Γ z g) x = ∫₀^∞ physGamma a z x y * gf y dy`. -/
theorem ouRep_thermal_eq_physGamma {a B1 B2 x : ℝ} {z : ℂ}
    (ha12 : 1200 ≤ a) (hzs : ‖z‖ ≤ a / 32) (hz0 : z ≠ 0)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (_hB1 : 0 ≤ B1) (_hB2 : 0 ≤ B2)
    (h1 : ∀ y ∈ Icc (0 : ℝ) 2, ‖physGamma a z x y‖ ≤ B1)
    (h2 : ∀ y : ℝ, 0 ≤ y → ‖physGamma a z x y‖ ≤ B2 * (1 + y) * gw a y)
    {Γ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin (by linarith : 0 < a))
      (nonEig (ouGenLin (by linarith : 0 < a))) Γ)
    (g : Lp ℂ 2 (ouMeasure a)) {gf : ℝ → ℂ} (hgf : (g : ℝ → ℂ) =ᵐ[ouMeasure a] gf) :
    IntegrableOn (fun y : ℝ => physGamma a z x y * gf y) (Ioi 0) ∧
    ouRep (by linarith : 0 < a) (Γ z g) x =
      ∫ y in Ioi (0 : ℝ), physGamma a z x y * gf y := by
  have ha : 0 < a := by linarith only [ha12]
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxh : 1 / 2 ≤ x := by linarith [hx.1]
  have hz8 : -(a / 8) ≤ z.re := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm z).trans hzs)).1
    linarith only [hre, ha12]
  have hΓeq : Γ z = freeResolvent ha hz8 hz0 :=
    (BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ hz8 hz0).2
  have hpg_cont : Continuous (fun y : ℝ => physGamma a z x y) := by
    unfold physGamma; dsimp only
    have hH : Continuous (evenH a (z / (2 * (a : ℂ)))) :=
      continuous_iff_continuousAt.mpr fun t => (evenH_hasDerivAt a _ t).continuousAt
    have hY : Continuous (recY a (z / (2 * (a : ℂ)))) :=
      continuous_iff_continuousAt.mpr fun t => (recY_hasDerivAt a _ t).continuousAt
    exact (((hH.comp (continuous_const.min continuous_id)).mul
      (hY.comp (continuous_const.max continuous_id))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop)))).div_const _ |>.neg
  set kf : ℝ → ℂ := fun y => conj (physGamma a z x y) * (((ouW a y)⁻¹ : ℝ) : ℂ) with hkfdef
  have hinv_cont : Continuous (fun y : ℝ => (((ouW a y)⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne')
  have hkf_cont : Continuous kf := (Complex.continuous_conj.comp hpg_cont).mul hinv_cont
  have hkf_meas : AEStronglyMeasurable kf (ouMeasure a) :=
    hkf_cont.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hkf_norm_sq : IntegrableOn (fun y : ℝ => ouW a y * ‖kf y‖ ^ 2) (Ioi 0) := by
    have hmeas_sq : AEStronglyMeasurable (fun y : ℝ => ouW a y * ‖kf y‖ ^ 2)
        (volume.restrict (Ioi 0)) :=
      ((continuous_ouW a).mul (hkf_cont.norm.pow 2)).aestronglyMeasurable
    have hunion : Ioi (0 : ℝ) = Ioc 0 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · set B : ℝ := B1 ^ 2 * Real.exp (2 * a)
      have hconst : IntegrableOn (fun _ : ℝ => B) (Ioc 0 2) :=
        (continuousOn_const (c := B)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine hconst.mono' (hmeas_sq.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hwpos : 0 < ouW a y := ouW_pos a y
      rw [Real.norm_of_nonneg (mul_nonneg hwpos.le (sq_nonneg _))]
      have hkeq : ouW a y * ‖kf y‖ ^ 2 = ‖physGamma a z x y‖ ^ 2 / ouW a y := by
        simp only [hkfdef, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_of_pos hwpos]
        field_simp
      rw [hkeq, div_eq_mul_inv]
      have hinv : (ouW a y)⁻¹ ≤ Real.exp (2 * a) := by
        unfold ouW; rw [← Real.exp_neg, neg_neg]
        apply Real.exp_le_exp.mpr
        have : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
        nlinarith [ha]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h1 y ⟨hy.1.le, hy.2⟩) 2)
        hinv (inv_nonneg.mpr hwpos.le) (sq_nonneg _)
    · have hdom := ((BurnRows.integrableOn_poly_mul_gaussWeight ha 2).mono_set
        (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))).const_mul (B2 ^ 2)
      refine hdom.mono' (hmeas_sq.mono_set (Ioi_subset_Ioi (by norm_num))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hwpos : 0 < ouW a y := ouW_pos a y
      rw [Real.norm_of_nonneg (mul_nonneg hwpos.le (sq_nonneg _))]
      have hkeq : ouW a y * ‖kf y‖ ^ 2 = ‖physGamma a z x y‖ ^ 2 / ouW a y := by
        simp only [hkfdef, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_of_pos hwpos]
        field_simp
      rw [hkeq]
      have h2y := h2 y (by linarith [mem_Ioi.mp hy])
      have hsq : ‖physGamma a z x y‖ ^ 2 ≤ B2 ^ 2 * (1 + y) ^ 2 * gw a y ^ 2 := by
        calc ‖physGamma a z x y‖ ^ 2 ≤ (B2 * (1 + y) * gw a y) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h2y 2
          _ = B2 ^ 2 * (1 + y) ^ 2 * gw a y ^ 2 := by ring
      calc ‖physGamma a z x y‖ ^ 2 / ouW a y
          ≤ B2 ^ 2 * (1 + y) ^ 2 * gw a y ^ 2 / ouW a y :=
            div_le_div_of_nonneg_right hsq hwpos.le
        _ = B2 ^ 2 * ((1 + y) ^ 2 * gaussWeight a y) := by
            rw [← ouW_eq_gw' a y, ouW_eq_gaussWeight' a y]
            have hgp : gaussWeight a y ≠ 0 := (gaussWeight_pos a y).ne'
            field_simp [hgp]
  have hmem : MemLp kf 2 (ouMeasure a) := by
    rw [memLp_two_iff_integrable_sq_norm hkf_meas]
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
    refine hkf_norm_sq.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm]
  set k : Lp ℂ 2 (ouMeasure a) := hmem.toLp kf with hkdef
  have hinner_rep : ∀ (u : Lp ℂ 2 (ouMeasure a)) (uf : ℝ → ℂ),
      (u : ℝ → ℂ) =ᵐ[ouMeasure a] uf →
      IntegrableOn (fun y : ℝ => physGamma a z x y * uf y) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), physGamma a z x y * uf y = inner ℂ k u := by
    intro u uf huf
    have hae_ou : ∀ᵐ y ∂(ouMeasure a), (k : ℝ → ℂ) y = kf y ∧ (u : ℝ → ℂ) y = uf y :=
      hmem.coeFn_toLp.and huf
    have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp hae_ou
    have hae_vol : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
        (ouW a y : ℝ) • inner ℂ ((k : ℝ → ℂ) y) ((u : ℝ → ℂ) y) = physGamma a z x y * uf y := by
      filter_upwards [hwd] with y hy
      obtain ⟨hk1, hu1⟩ := hy (ENNReal.ofReal_pos.mpr (ouW_pos a y)).ne'
      rw [hk1, hu1, RCLike.inner_apply', Complex.real_smul]
      simp only [hkfdef, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      have hwC : (ouW a y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a y).ne'
      push_cast; field_simp
    have hint_in : Integrable (fun y => inner ℂ ((k : ℝ → ℂ) y) ((u : ℝ → ℂ) y)) (ouMeasure a) :=
      L2.integrable_inner k u
    have hint_vol : IntegrableOn (fun y => (ouW a y : ℝ) • inner ℂ ((k : ℝ → ℂ) y) ((u : ℝ → ℂ) y))
        (Ioi 0) := by
      have hnorm : Integrable (fun y => ‖inner ℂ ((k : ℝ → ℂ) y) ((u : ℝ → ℂ) y)‖) (ouMeasure a) :=
        hint_in.norm
      unfold ouMeasure at hnorm
      have hnorm' := (integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun y => ENNReal.ofReal_lt_top)).mp hnorm
      have haesm : AEStronglyMeasurable
          (fun y => (ouW a y : ℝ) • inner ℂ ((k : ℝ → ℂ) y) ((u : ℝ → ℂ) y))
          (volume.restrict (Ioi 0)) :=
        ((by unfold ouW; fun_prop : Continuous (ouW a)).aestronglyMeasurable.restrict).smul
          (hint_in.aestronglyMeasurable.mono_ac (ouMeasure_ac a))
      refine hnorm'.mono' haesm (ae_of_all _ fun y => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ouW_pos a y),
        ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm]
      exact le_rfl
    refine ⟨hint_vol.congr hae_vol, ?_⟩
    rw [MeasureTheory.L2.inner_def, integral_ouMeasure]
    exact (integral_congr_ae hae_vol).symm
  obtain ⟨hint_g, heq_g⟩ := hinner_rep g gf hgf
  refine ⟨hint_g, ?_⟩
  rw [heq_g, hΓeq]
  -- Agree on every Hermite truncation `hTrunc ha g N`
  have htrunc_id : ∀ N : ℕ,
      ouRep ha (freeResolvent ha hz8 hz0 (hTrunc ha g N)) x = inner ℂ k (hTrunc ha g N) := by
    intro N
    induction N with
    | zero =>
      have h0 : hTrunc ha g 0 = 0 := by simp [hTrunc]
      rw [h0, map_zero, inner_zero_right]
      have h := ouRep_smul_of_mem ha (0 : ℂ)
        (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩)
        (by rw [zero_smul]; exact mem_formDomain_of_ouDomain ha ⟨0, (ouDomain ha).zero_mem⟩) hx0
      rw [zero_smul, zero_mul] at h; exact h
    | succ N ih =>
      set c := ((hermiteBasis ha).repr g : ℕ → ℂ) N
      have hstep : hTrunc ha g (N + 1) = hTrunc ha g N + c • hermiteBasis ha N := by
        unfold hTrunc; rw [Finset.sum_range_succ]
      have hfN : freeResolvent ha hz8 hz0 (hTrunc ha g N) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 _⟩
      have hfc : freeResolvent ha hz8 hz0 (c • hermiteBasis ha N) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 _⟩
      have hf1 : freeResolvent ha hz8 hz0 (hTrunc ha g (N + 1)) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 _⟩
      have hfn : freeResolvent ha hz8 hz0 (hermiteBasis ha N) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 _⟩
      have hzn : z + 2 * (a : ℂ) * (N : ℂ) ≠ 0 := by
        rcases Nat.eq_zero_or_pos N with rfl | hNp
        · simpa using hz0
        · have hre : 0 < (z + 2 * (a : ℂ) * (N : ℂ)).re := by
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNp
            simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
              Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
              sub_zero, mul_zero]; nlinarith only [hz8, ha, hN1]
          intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
      have hbasis_eq : ouRep ha (freeResolvent ha hz8 hz0 (hermiteBasis ha N)) x =
          inner ℂ k (hermiteBasis ha N) := by
        rw [freeResolvent_hermite ha hz8 hz0 N,
          ouRep_smul_of_mem ha (resCoeff a z N)
            (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩)
            (by rw [← freeResolvent_hermite ha hz8 hz0 N]; exact hfn) hx0,
          BurnRows.ouRep_hermiteBasis ha N hx0]
        have hkN := (hinner_rep (hermiteBasis ha N) (fun y => (hermFun a N y : ℂ))
          (by
            filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha
              ⟨_, hermiteBasis_mem_ouDomain ha N⟩)).2.1,
              ae_ouMeasure_of_pos (b := a) fun y hy => hy] with y hy1 hy2
            rw [hy1, BurnRows.ouRep_hermiteBasis ha N hy2.le])).2
        rw [← hkN]
        exact (BurnRows.physGamma_hermite ha12 hzs hW hxh N hzn).symm
      rw [hstep, map_add, map_smul,
        ouRep_add_of_mem ha hfN (by rw [← map_smul]; exact hfc)
          (by rw [← map_smul, ← map_add, ← hstep]; exact hf1) hx0,
        ouRep_smul_of_mem ha c hfn (by rw [← map_smul]; exact hfc) hx0,
        inner_add_right, inner_smul_right, ih, hbasis_eq]
  -- `hTrunc ha g N → g` in `𝓗`
  have ht_norm : Tendsto (fun N => ‖g - hTrunc ha g N‖) atTop (𝓝 0) := by
    have htail_sq : ∀ N : ℕ, ‖g - hTrunc ha g N‖ ^ 2 =
        (∑' n : ℕ, ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2) -
          ∑ n ∈ Finset.range N, ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
      intro N
      rw [norm_sq_eq_tsum_repr ha]
      have hsplit := (summable_repr_sq ha g).sum_add_tsum_nat_add N
      have hrepr_sub : ∀ n, ((hermiteBasis ha).repr (g - hTrunc ha g N) : ℕ → ℂ) n =
          if n < N then 0 else ((hermiteBasis ha).repr g : ℕ → ℂ) n := fun n => by
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_hTrunc]
        simp only [Finset.mem_range]; split_ifs <;> simp
      have hEq : (∑' n : ℕ, ‖((hermiteBasis ha).repr (g - hTrunc ha g N) : ℕ → ℂ) n‖ ^ 2) =
          ∑' n : ℕ, ‖((hermiteBasis ha).repr g : ℕ → ℂ) (n + N)‖ ^ 2 := by
        have hN := (summable_repr_sq ha (g - hTrunc ha g N)).sum_add_tsum_nat_add N
        have h0 : ∑ n ∈ Finset.range N,
            ‖((hermiteBasis ha).repr (g - hTrunc ha g N) : ℕ → ℂ) n‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun n hn => by
            rw [hrepr_sub n, ite_eq_left (Finset.mem_range.mp hn), norm_zero, zero_pow two_ne_zero]
        rw [h0, zero_add] at hN
        rw [← hN]
        refine tsum_congr fun n => ?_
        rw [hrepr_sub (n + N), ite_eq_right (by omega)]
      rw [hEq]; linarith
    have hsq_tend : Tendsto (fun N => ‖g - hTrunc ha g N‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [htail_sq]
      have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2)).sub
        (summable_repr_sq ha g).hasSum.tendsto_sum_nat
      rwa [sub_self] at hsub
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun N => Real.sqrt_sq (norm_nonneg _)
  have hlim_H : Tendsto (fun N => hTrunc ha g N) atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact ht_norm.congr fun N => norm_sub_rev _ _
  have hlim_rhs : Tendsto (fun N => inner ℂ k (hTrunc ha g N)) atTop (𝓝 (inner ℂ k g)) :=
    ((innerSL ℂ k).continuous.tendsto g).comp hlim_H
  have hlim_lhs : Tendsto (fun N => ouRep ha (freeResolvent ha hz8 hz0 (hTrunc ha g N)) x)
      atTop (𝓝 (ouRep ha (freeResolvent ha hz8 hz0 g) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C_ev : ℝ := 2 * Real.sqrt 2 * (‖freeResolvent ha hz8 hz0‖ + Real.sqrt (2 / a)) *
        Real.exp (a * (x + 1) ^ 2 / 4)
    have hbd : ∀ N : ℕ,
        ‖ouRep ha (freeResolvent ha hz8 hz0 (hTrunc ha g N)) x -
          ouRep ha (freeResolvent ha hz8 hz0 g) x‖ ≤ C_ev * ‖g - hTrunc ha g N‖ := by
      intro N
      set rN := g - hTrunc ha g N
      have hfm : freeResolvent ha hz8 hz0 rN ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 rN⟩
      have hfmN : freeResolvent ha hz8 hz0 (hTrunc ha g N) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 _⟩
      have hfmg : freeResolvent ha hz8 hz0 g ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 g⟩
      have hadd : freeResolvent ha hz8 hz0 g =
          freeResolvent ha hz8 hz0 (hTrunc ha g N) + freeResolvent ha hz8 hz0 rN := by
        rw [← map_add]; congr 1; simp [rN]
      have hdiff : ouRep ha (freeResolvent ha hz8 hz0 (hTrunc ha g N)) x -
          ouRep ha (freeResolvent ha hz8 hz0 g) x =
          -ouRep ha (freeResolvent ha hz8 hz0 rN) x := by
        rw [hadd, ouRep_add_of_mem ha hfmN hfm (by rw [← hadd]; exact hfmg) hx0]; ring
      rw [hdiff, norm_neg]
      have hn1 := norm_ouRep_le ha hfm hx0
      have hn2 := (freeResolvent ha hz8 hz0).le_opNorm rN
      have hn3 : Real.sqrt (formNormSq ha (freeResolvent ha hz8 hz0 rN)) ≤
          Real.sqrt (2 / a) * ‖rN‖ := by
        calc Real.sqrt (formNormSq ha (freeResolvent ha hz8 hz0 rN))
            ≤ Real.sqrt ((2 / a) * ‖rN‖ ^ 2) :=
              Real.sqrt_le_sqrt (formNormSq_freeResolvent_le ha hz8 hz0 rN)
          _ = Real.sqrt (2 / a) * Real.sqrt (‖rN‖ ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 / a) * ‖rN‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
      calc ‖ouRep ha (freeResolvent ha hz8 hz0 rN) x‖
          ≤ 2 * Real.sqrt 2 * (‖freeResolvent ha hz8 hz0 rN‖ +
              Real.sqrt (formNormSq ha (freeResolvent ha hz8 hz0 rN))) *
              Real.exp (a * (x + 1) ^ 2 / 4) := hn1
        _ ≤ 2 * Real.sqrt 2 * (‖freeResolvent ha hz8 hz0‖ * ‖rN‖ +
              Real.sqrt (2 / a) * ‖rN‖) * Real.exp (a * (x + 1) ^ 2 / 4) := by gcongr
        _ = C_ev * ‖rN‖ := by dsimp only [C_ev]; ring
    exact squeeze_zero (fun _ => norm_nonneg _) hbd
      (by simpa using ht_norm.const_mul C_ev)
  exact tendsto_nhds_unique (hlim_lhs.congr htrunc_id) hlim_rhs

end ThermalKernel

/-! ### Section 3: Pointwise `driftsourcev4` circle & reduced resolvent engine -/

section DriftSourceAt

/-- Elementary scale sandwich from `DirectHyp`: any `Ps_d` satisfying `DirectHyp` for the
profile with maximum scale `Ps = asmP ... ξm` satisfies `Ps ≤ Ps_d ≤ 2 * Ps` once `Ps` is large. -/
private lemma Ps_sandwich_of_directHyp {a ν μ Ps Ps_d Cq η₀ : ℝ} {E F f f' : ℝ → ℝ}
    (hν0 : 0 < ν) (hPs0 : 0 < Ps) (hPsd0 : 0 < Ps_d)
    (hDir : DirectHyp a ν μ Ps_d innerC0 Cq E F f f')
    (hE_max : ∀ x ≥ 0, E x ≤ ν * Ps ^ 2 / 2)
    (hE_att : ∃ ξm ≥ 0, E ξm = ν * Ps ^ 2 / 2)
    (hη₀_nn : 0 ≤ η₀) (hη₀_q : 1 / 4 ≤ innerQ η₀)
    (hη₀_cut : η₀ ≤ 100 * Real.log Ps_d)
    (hη₀_err : Cq * a ^ 6 / Ps_d * (1 + η₀) ≤ 1 / 8) :
    Ps ≤ Ps_d ∧ Ps_d ≤ 2 * Ps := by
  have hlo : Ps ≤ Ps_d := by
    obtain ⟨ξm, hξm, hEξm⟩ := hE_att
    have h1 := (hDir.hE ξm hξm).2
    rw [hEξm] at h1
    have hsq : Ps ^ 2 ≤ Ps_d ^ 2 := by nlinarith only [h1, hν0]
    exact (sq_le_sq₀ hPs0.le hPsd0.le).mp hsq
  have hhi : Ps_d ≤ 2 * Ps := by
    have hPl : 160801 ≤ Ps_d := P_large hDir.ha hDir.hPa.1
    have hη_abs : |η₀| ≤ 100 * Real.log Ps_d := by rwa [abs_of_nonneg hη₀_nn]
    have hx₀ : 0 ≤ 1 + (η₀ - innerC0) / Ps_d :=
      xi_nonneg_of_cut hPl (by linarith only [hη_abs])
    have hH2 := hDir.hH2 η₀ hη_abs
    rw [abs_of_nonneg hη₀_nn] at hH2
    have hE_lo : 1 / 8 ≤ E (1 + (η₀ - innerC0) / Ps_d) / (ν * Ps_d ^ 2) := by
      have h1 : |E (1 + (η₀ - innerC0) / Ps_d) / (ν * Ps_d ^ 2) - innerQ η₀| ≤ 1 / 8 :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans (hH2.trans hη₀_err)
      linarith only [(abs_le.mp h1).1, hη₀_q]
    have hE_hi : E (1 + (η₀ - innerC0) / Ps_d) ≤ ν * Ps ^ 2 / 2 := hE_max _ hx₀
    have hden : 0 < ν * Ps_d ^ 2 := by positivity
    have h2 : (1 / 8 : ℝ) * (ν * Ps_d ^ 2) ≤ ν * Ps ^ 2 / 2 :=
      ((le_div_iff₀ hden).mp hE_lo).trans hE_hi
    have hsq : Ps_d ^ 2 ≤ (2 * Ps) ^ 2 := by nlinarith only [h2, hν0]
    exact (sq_le_sq₀ hPsd0.le (by positivity)).mp hsq
  exact ⟨hlo, hhi⟩

/-- Outside `R10.obsStrip Ps M'` (`M' ≥ 500`), the reaction coefficient `r(x) = ν⁻¹ F(x)` is `≤ 1`. -/
private lemma reaction_le_one_outside_strip {a ν μ Ps Ps_d Cq M' : ℝ} {E F f f' : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hPs0 : 0 < Ps) (hPs_lo : Ps ≤ Ps_d) (hPs_hi : Ps_d ≤ 2 * Ps)
    (hM' : 500 ≤ M') (hCq0 : 0 < Cq)
    (hDir : DirectHyp a ν μ Ps_d innerC0 Cq E F f f')
    (hPs_big : 2 * Cq ≤ Ps_d ^ 97 ∧ 23 * Real.exp 1 ≤ Ps_d ^ 2 ∧ 2 * Real.exp (-(Ps_d / 50)) ≤ 1)
    {x : ℝ} (hx0 : 0 < x) (hxout : x ∉ R10.obsStrip Ps M') :
    ν⁻¹ * F x ≤ 1 := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPl : 160801 ≤ Ps_d := P_large hDir.ha hDir.hPa.1
  have hPsd0 : 0 < Ps_d := by linarith only [hPl]
  have hPs_ge : 80000 ≤ Ps := by linarith only [hPl, hPs_hi]
  have hlogPs : 1 ≤ Real.log Ps := by
    have : Real.exp 1 ≤ Ps := by linarith only [Real.exp_one_lt_d9, hPs_ge]
    exact (Real.le_log_iff_exp_le hPs0).mpr this
  have hlog_ratio : Real.log Ps_d ≤ 2 * Real.log Ps := by
    have h1 : Real.log Ps_d ≤ Real.log (2 * Ps) := Real.log_le_log hPsd0 hPs_hi
    rw [Real.log_mul (by norm_num) hPs0.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    linarith only [h1, h2, hlogPs]
  have hlogPsd : 1 ≤ Real.log Ps_d := hlogPs.trans (Real.log_le_log hPs0 hPs_lo)
  have hc0 := innerC0_bounds
  have habs_gt : M' * Real.log Ps < |innerC0 + Ps * (x - 1)| := by
    by_contra hle; push Not at hle; exact hxout ⟨hx0.le, hle⟩
  rw [hDir.hF x hx0.le]
  rcases le_or_gt x 2 with hx2 | hx2
  · rcases lt_or_ge (innerC0 + Ps * (x - 1)) 0 with hneg | hpos
    · -- Cold side: `innerC0 + Ps * (x - 1) < -M' * log Ps`
      rw [abs_of_neg hneg] at habs_gt
      have hx_lt1 : x - 1 < 0 := by
        have : Ps * (x - 1) < 0 := by nlinarith only [habs_gt, hM', hlogPs, hc0.1, hc0.2]
        nlinarith only [this, hPs0]
      have hPd_le : Ps_d * (x - 1) ≤ Ps * (x - 1) := by nlinarith only [hPs_lo, hx_lt1]
      have hcold_x : x ≤ 1 + (-(100 * Real.log Ps_d) - innerC0) / Ps_d := by
        have h1 : innerC0 + Ps_d * (x - 1) ≤ -(100 * Real.log Ps_d) := by
          nlinarith only [hPd_le, habs_gt, hM', hlog_ratio, hlogPs]
        have h2 : x - 1 ≤ (-(100 * Real.log Ps_d) - innerC0) / Ps_d := by
          rw [le_div_iff₀ hPsd0]; linarith only [h1]
        linarith only [h2]
      have hE_bd := hDir.hH4 x ⟨hx0.le, hcold_x⟩
      have hf_bd : f x ≤ Ps_d := (hDir.hfcold x ⟨hx0.le, hcold_x⟩).trans hDir.hf0
      have hf0 : 0 ≤ f x := (hDir.henv x hx0.le).1.le
      have hexp100 : Real.exp (-(100 * Real.log Ps_d)) = (Ps_d ^ 100)⁻¹ := by
        rw [Real.exp_neg, show (100 : ℝ) * Real.log Ps_d = ((100 : ℕ) : ℝ) * Real.log Ps_d by norm_num,
          Real.exp_nat_mul, Real.exp_log hPsd0]
      have hpow : Ps_d ^ 2 * Real.exp (-(100 * Real.log Ps_d)) * Ps_d = (Ps_d ^ 97)⁻¹ := by
        rw [hexp100]; field_simp [hPsd0.ne']
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
      calc ν⁻¹ * (E x * f x) ≤ 2 * ((Cq * Ps_d ^ 2 * Real.exp (-(100 * Real.log Ps_d))) * Ps_d) := by
            gcongr
            exact mul_nonneg (hDir.hE x hx0.le).1 hf0
        _ = 2 * Cq * (Ps_d ^ 2 * Real.exp (-(100 * Real.log Ps_d)) * Ps_d) := by ring
        _ = 2 * Cq / Ps_d ^ 97 := by rw [hpow, div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (by positivity)).mpr hPs_big.1
    · -- Hot side `≤ 2`: `innerC0 + Ps * (x - 1) > M' * log Ps`
      rw [abs_of_nonneg hpos] at habs_gt
      have hx_gt1 : 0 < x - 1 := by
        have : 0 < Ps * (x - 1) := by nlinarith only [habs_gt, hM', hlogPs, hc0.1, hc0.2]
        nlinarith only [this, hPs0]
      have hPd_ge : Ps * (x - 1) ≤ Ps_d * (x - 1) := by nlinarith only [hPs_lo, hx_gt1]
      have hη_ge : 200 * Real.log Ps_d ≤ innerC0 + Ps_d * (x - 1) := by
        nlinarith only [hPd_ge, habs_gt, hM', hlog_ratio, hlogPs]
      have h20 : 20 ≤ innerC0 + Ps_d * (x - 1) := by linarith only [hη_ge, hlogPsd]
      have hf_bd := hDir.hH3iii x h20 hx2
      have hE_bd := (hDir.hE x hx0.le).2
      have hexp_le : Real.exp (-((innerC0 + Ps_d * (x - 1) - 20) / 50)) ≤
          Real.exp 1 * (Ps_d ^ 4)⁻¹ := by
        have harg : -((innerC0 + Ps_d * (x - 1) - 20) / 50) ≤ 1 - 4 * Real.log Ps_d := by
          linarith only [hη_ge]
        calc Real.exp (-((innerC0 + Ps_d * (x - 1) - 20) / 50))
            ≤ Real.exp (1 - 4 * Real.log Ps_d) := Real.exp_le_exp.mpr harg
          _ = Real.exp 1 * Real.exp (-(4 * Real.log Ps_d)) := by rw [sub_eq_add_neg, Real.exp_add]
          _ = Real.exp 1 * (Ps_d ^ 4)⁻¹ := by
              congr 1
              rw [Real.exp_neg, show (4 : ℝ) * Real.log Ps_d = ((4 : ℕ) : ℝ) * Real.log Ps_d by norm_num,
                Real.exp_nat_mul, Real.exp_log hPsd0]
      have hE0 : 0 ≤ E x := (hDir.hE x hx0.le).1
      have hf0 : 0 ≤ f x := (hDir.henv x hx0.le).1.le
      calc ν⁻¹ * (E x * f x)
          ≤ ν⁻¹ * ((ν * Ps_d ^ 2 / 2) * (23 * (Real.exp 1 * (Ps_d ^ 4)⁻¹))) := by
            gcongr; exact hf_bd.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
        _ = (23 * Real.exp 1 / 2) / Ps_d ^ 2 := by
            field_simp [hν0.ne', hPsd0.ne']
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith only [hPs_big.2.1, Real.exp_pos 1]
  · -- Far hot side `x > 2`
    have hbd := hDir.hH3iv x hx2.le
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
    have h1x : 1 ≤ 1 + x := by linarith only [hx2]
    have hdiv : Real.exp (-(Ps_d / 50)) / (1 + x) ≤ Real.exp (-(Ps_d / 50)) :=
      div_le_self (Real.exp_pos _).le h1x
    have hEF0 : 0 ≤ E x * f x := mul_nonneg (hDir.hE x hx0.le).1 (hDir.henv x hx0.le).1.le
    calc ν⁻¹ * (E x * f x) ≤ 2 * Real.exp (-(Ps_d / 50)) :=
          mul_le_mul hνi (hbd.trans hdiv) hEF0 (by norm_num)
      _ ≤ 1 := hPs_big.2.2

set_option maxHeartbeats 1800000 in
/-- **Atomic fixed-`a` engine for Theorem `driftsourcev4:theorem`**:
bounds `v₀`, `‖√r v₀‖_X`, `R(z)(D φ)` on `|z| = ρ a`, and `R_Q(z)(D φ)` on `|z| ≤ ρ a / 2`
for ANY `φ : (ouDomain ha).prod (ouDomain ha)` satisfying the `driftsourcev4:fuel` output bounds,
`tempTV` (`J = 1`), and `‖dilOp‖` bounds. Atomic free `a : ℝ` avoids `mZero` kernel unfolding. -/
private lemma driftsourcev4_circle_and_reduced_at
    {a ν ρ Ps M M' C_th C_vJ C_dil C_out D_out Kc Cb C_fr D_fr_r CPhi : ℝ}
    (ha : 0 < a) (ha12 : 1200 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hPs0 : 0 < Ps) (hPs1 : 1 ≤ Ps)
    (hMM' : M ≤ M') (hCth0 : 0 < C_th) (hCvJ0 : 0 ≤ C_vJ) (hCdil0 : 0 ≤ C_dil)
    (hCout0 : 0 ≤ C_out) (hDout0 : 0 ≤ D_out) (hKc0 : 0 ≤ Kc) (hCb0 : 0 ≤ Cb)
    (hCfr0 : 0 ≤ C_fr) (hDfr0 : 0 ≤ D_fr_r) (hCPhi0 : 0 ≤ CPhi)
    (Pr : CoupledProfile) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {R : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hRd : DifferentiableOn ℂ R
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))))
    (hSph : sphere (0 : ℂ) (ρ * a) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hStrip_sub : R10.obsStrip Ps M' ⊆ Icc (3 / 4 : ℝ) (5 / 4))
    (hGauss : ∀ x ∈ R10.obsStrip Ps M', Real.exp (a * x ^ 2 / 2) ≤ 2 * Real.exp 2 * Ps)
    (hE_hot : ∀ y ≥ (2 : ℝ), Pr.E y ≤ 80 * Ps ^ 2 / (1 + y) ^ 2)
    (hr_out : ∀ x : ℝ, 0 < x → x ∉ R10.obsStrip Ps M' → ν⁻¹ * Pr.F x ≤ 1)
    (hr_mass_int : IntegrableOn (fun x => ν⁻¹ * Pr.F x * gw a x) (Ioi 0))
    (hr_mass : ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x * gw a x = 2 * a * ∫ x in Ioi (0 : ℝ), gw a x)
    (hTherm : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4),
      KummerFrame.wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0 ∧
      (∀ y ∈ Icc (0 : ℝ) 2, ‖KummerFrame.physGamma a z x y‖ ≤ C_th * a ^ 2) ∧
      (∀ y : ℝ, 0 ≤ y →
        ‖KummerFrame.physGamma a z x y‖ ≤
          C_th * a ^ 2 * Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y))
    (hΦ_sph : ∀ z : ℂ, ‖z‖ = ρ * a →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧ ‖Φ z‖ ≤ CPhi / a)
    (hLowInv : ∀ z : ℂ, ‖z‖ = ρ * a →
      IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ Kc * a ^ 2)
    (hBurnPhi : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
      ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) x‖ ≤ Cb * a * ‖h‖)
    (hBurnFrame : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M,
      ‖ouRep ha ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a)).comp (Φ z)) ((Pr.Sr hν0).op h)) x‖ ≤
        C_fr * a ^ D_fr_r * ‖h‖)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hDil_bd : ‖(dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
        (Submodule.mem_prod.mp φ.2).1⟩,
      dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
        (Submodule.mem_prod.mp φ.2).2⟩)‖ ≤ C_dil * (a + 1) ^ 22)
    (hTempTV_int : IntegrableOn (fun y => (1 + y) ^ (1 : ℝ) * gw a y * |y| *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖) (Ioi 0))
    (hTempTV_bd : ∫ y in Ioi (0 : ℝ), (1 + y) ^ (1 : ℝ) * gw a y * |y| *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖ ≤
        C_vJ * (a + 1) ^ 29 / Ps)
    (hFuel_out : ∀ z : ℂ, ‖z‖ = ρ * a →
      let Y := Φ z (dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
        (Submodule.mem_prod.mp φ.2).1⟩)
      ‖Y‖ ≤ C_out * a ^ D_out ∧
      (∀ x ∈ R10.obsStrip Ps M', ‖ouRep ha Y x‖ ≤ C_out * a ^ D_out / Ps) ∧
      (∫ y in (0 : ℝ)..2, Pr.E y * ‖ouRep ha Y y‖) ≤ C_out * a ^ D_out ∧
      (∀ y ≥ (2 : ℝ), ‖ouRep ha Y y‖ ≤ Ps ^ (-(4 : ℝ)) * (1 + y) ^ 2)) :
    let g_pos : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
      (dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
          (Submodule.mem_prod.mp φ.2).1⟩,
        dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
          (Submodule.mem_prod.mp φ.2).2⟩)
    let D_out_n : ℕ := Nat.ceil D_out
    let D_fr_n : ℕ := Nat.ceil D_fr_r
    let B_v0 : ℝ := (2 * Real.exp 2 * C_th) * C_vJ +
      ν⁻¹ * (C_th * C_out + 160 * (2 * Real.exp 2 * C_th))
    let D_v0 : ℕ := max 31 (D_out_n + 2)
    let B_L2 : ℝ := (2 / ρ) * C_dil + ν⁻¹ * ((2 / ρ) * C_dil + (9 + 12 / ρ) * C_out)
    let D_L2 : ℕ := max 22 D_out_n
    let B_r0 : ℝ := 2 * B_v0 + B_L2
    let D_r0 : ℕ := max (D_v0 + 1) D_L2
    let B_tot : ℝ := C_out + B_v0 + (ν * Cb + C_fr) * (Kc * B_r0)
    let D_tot : ℕ := max (max D_out_n D_v0) (D_r0 + max 1 D_fr_n + 2)
    (∀ z ∈ sphere (0 : ℂ) (ρ * a),
      R10.pairFormDomain ha (R z g_pos) ∧
      R10.stripSup ha Ps M (R z g_pos) ≤ B_tot * (a + 1) ^ D_tot ∧
      (∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (R z g_pos).1 x‖ + ‖ouRep ha (R z g_pos).2 x‖ ≤ B_tot * (a + 1) ^ D_tot) ∧
      R10.pairFormDomain ha (R z (-g_pos)) ∧
      R10.stripSup ha Ps M (R z (-g_pos)) ≤ B_tot * (a + 1) ^ D_tot ∧
      (∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (R z (-g_pos)).1 x‖ + ‖ouRep ha (R z (-g_pos)).2 x‖ ≤ B_tot * (a + 1) ^ D_tot)) ∧
    (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
      R10.pairFormDomain ha (reducedResOp R (ρ * a) z g_pos) ∧
      R10.stripSup ha Ps M (reducedResOp R (ρ * a) z g_pos) ≤ 2 * B_tot * (a + 1) ^ D_tot ∧
      (∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).1 x‖ +
          ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).2 x‖ ≤ 4 * B_tot * (a + 1) ^ D_tot) ∧
      R10.pairFormDomain ha (reducedResOp R (ρ * a) z (-g_pos)) ∧
      R10.stripSup ha Ps M (reducedResOp R (ρ * a) z (-g_pos)) ≤ 2 * B_tot * (a + 1) ^ D_tot ∧
      (∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z (-g_pos)).1 x‖ +
          ‖ouRep ha (reducedResOp R (ρ * a) z (-g_pos)).2 x‖ ≤ 4 * B_tot * (a + 1) ^ D_tot)) := by
  intro g_pos D_out_n D_fr_n B_v0 D_v0 B_L2 D_L2 B_r0 D_r0 B_tot D_tot
  let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  have ha1 : 1 ≤ a := by linarith only [ha12]
  have ha1p : 1 ≤ a + 1 := by linarith only [ha12]
  have hBv0_nn : 0 ≤ B_v0 := by positivity
  have hBL2_nn : 0 ≤ B_L2 := by positivity
  have hBr0_nn : 0 ≤ B_r0 := by positivity
  have hBtot_nn : 0 ≤ B_tot := by positivity
  have ha_Dout : a ^ D_out ≤ (a + 1) ^ D_out_n := by
    calc a ^ D_out ≤ (a + 1) ^ D_out := Real.rpow_le_rpow ha.le (by linarith only) hDout0
      _ ≤ (a + 1) ^ (D_out_n : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1p (Nat.le_ceil D_out)
      _ = (a + 1) ^ D_out_n := Real.rpow_natCast _ _
  have ha_Dfr : a ^ D_fr_r ≤ (a + 1) ^ D_fr_n := by
    calc a ^ D_fr_r ≤ (a + 1) ^ D_fr_r := Real.rpow_le_rpow ha.le (by linarith only) hDfr0
      _ ≤ (a + 1) ^ (D_fr_n : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1p (Nat.le_ceil D_fr_r)
      _ = (a + 1) ^ D_fr_n := Real.rpow_natCast _ _
  have hM_sub : R10.obsStrip Ps M ⊆ R10.obsStrip Ps M' := R10.obsStrip_mono hPs1 hMM'
  -- Helper: Gaussian integral `∫_{Ioi 2} (1 + y) * gw a y dy ≤ 2`
  have hI_hot_gw : IntegrableOn (fun y : ℝ => (1 + y) * gw a y) (Ioi 2) ∧
      ∫ y in Ioi (2 : ℝ), (1 + y) * gw a y ≤ 2 := by
    have h1 : IntegrableOn (fun y : ℝ => (1 + y) ^ 1 * KummerFrame.gaussWeight a y) (Ioi 0) :=
      BurnRows.integrableOn_poly_mul_gaussWeight ha 1
    have h1' : IntegrableOn (fun y : ℝ => (1 + y) * gw a y) (Ioi 0) :=
      h1.congr_fun (fun y _ => by
        dsimp only; rw [pow_one, ← ouW_eq_gaussWeight', ouW_eq_gw']) measurableSet_Ioi
    have hsub : Ioi (2 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
    refine ⟨h1'.mono_set hsub, ?_⟩
    have hdom : IntegrableOn (fun y : ℝ => 2 * (y * gw a y)) (Ioi 2) := by
      have := (h1'.mono_set hsub).const_mul 2
      refine this.mono' ((continuous_const.mul (continuous_id.mul (continuous_gw a))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := by linarith [mem_Ioi.mp hy]
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg hy0.le (gw_pos a y).le))]
      have : y ≤ 1 + y := by linarith
      nlinarith [gw_pos a y]
    have hmono : ∫ y in Ioi (2 : ℝ), (1 + y) * gw a y ≤ ∫ y in Ioi (2 : ℝ), 2 * (y * gw a y) := by
      refine setIntegral_mono_on (h1'.mono_set hsub) hdom measurableSet_Ioi fun y hy => ?_
      have hy2 : 2 < y := mem_Ioi.mp hy
      have : 1 + y ≤ 2 * y := by linarith
      nlinarith [gw_pos a y]
    have hftc : ∫ y in Ioi (2 : ℝ), 2 * (y * gw a y) = (2 / a) * gw a 2 := by
      have hd : ∀ y ∈ Ioi (2 : ℝ),
          HasDerivAt (fun t => -(2 / a) * gw a t) (2 * (y * gw a y)) y := fun y _ => by
        have h := (hasDerivAt_gw a y).const_mul (-(2 / a))
        refine h.congr_deriv ?_; field_simp [ha.ne']
      have hc : ContinuousWithinAt (fun t => -(2 / a) * gw a t) (Ici 2) 2 :=
        (continuous_const.mul (continuous_gw a)).continuousWithinAt
      have hinf : Tendsto (fun t => -(2 / a) * gw a t) atTop (𝓝 0) := by
        have hgw0 : Tendsto (gw a) atTop (𝓝 0) := by
          have : Tendsto (fun t : ℝ => -(a * t ^ 2) / 2) atTop atBot := by
            have ht2 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
              tendsto_pow_atTop (by norm_num : 2 ≠ 0)
            have hat2 : Tendsto (fun t : ℝ => a * t ^ 2) atTop atTop :=
              ht2.const_mul_atTop ha
            exact (tendsto_neg_atTop_atBot.comp hat2).atBot_div_const (by norm_num : (0 : ℝ) < 2)
          exact Real.tendsto_exp_atBot.comp this
        simpa using hgw0.const_mul (-(2 / a))
      have hval := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hdom hinf
      linarith only [hval]
    have hgw2 : gw a 2 ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]; nlinarith [ha]
    have h2a : 2 / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith only [ha1]
    calc ∫ y in Ioi (2 : ℝ), (1 + y) * gw a y ≤ (2 / a) * gw a 2 := by linarith only [hmono, hftc]
      _ ≤ 2 * 1 := mul_le_mul h2a hgw2 (gw_pos a 2).le (by norm_num)
      _ = 2 := mul_one 2
  -- Reaction mass bound: `∫_0^∞ r * gw ≤ 4 * a`
  have hr_mass_le : ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x * gw a x ≤ 4 * a := by
    rw [hr_mass, integral_gw_Ioi ha]
    have hsq : Real.sqrt (Real.pi / (2 * a)) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi, ha1]
    nlinarith only [hsq, ha]
  -- Core circle estimate for `g_pos` + uniform `formNormSq` on `sphere 0 (ρ * a)`
  have hcircle_pos : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      R10.pairFormDomain ha (R z g_pos) ∧
      (∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (R z g_pos).1 x‖ + ‖ouRep ha (R z g_pos).2 x‖ ≤ B_tot * (a + 1) ^ D_tot) ∧
      formNormSq ha (R z g_pos).1 ≤
        2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2) *
          (‖g_pos‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
            (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0))) ^ 2 ∧
      formNormSq ha (R z g_pos).2 ≤
        (32 / a + 256 * (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) *
          ((1 + ν⁻¹) * ‖g_pos‖ +
            ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
              (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0))) ^ 2 := by
    intro z hz
    have hzn : ‖z‖ = ρ * a := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hzn]; positivity)
    have hzs : ‖z‖ ≤ a / 32 := by rw [hzn]; nlinarith only [hρ1, ha]
    have hz8 : -(a / 8) ≤ z.re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hzs)).1; linarith only [this, ha]
    have hzΓ : z ∈ nonEig (ouGenLin ha) := (BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ hz8 hz0).1
    have hΓ_eq : Γ z = freeResolvent ha hz8 hz0 :=
      (BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ hz8 hz0).2
    obtain ⟨hzΦ, hΦn⟩ := hΦ_sph z hzn
    have hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := hSph hz
    obtain ⟨huS, hSinv⟩ := hLowInv z hzn
    obtain ⟨hRu, hRv⟩ := coupled_resolvent_reconstruct Pr ha hν1 hν2.le hν0 HΓ HΦ HR hzΓ hzΦ hzR
      huS g_pos
    set 𝒦 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
      (Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))
    set Y : Lp ℂ 2 (ouMeasure a) := Φ z g_pos.1
    set v₀ : Lp ℂ 2 (ouMeasure a) := Γ z g_pos.2 + ((ν : ℂ)⁻¹) • (Γ z g_pos.1 - 𝒦 g_pos.1)
    set h : Lp ℂ 2 (ouMeasure a) :=
      Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ((Pr.Sr hν0).op v₀)
    have hv₀_eq : v₀ = Γ z g_pos.2 + ((ν : ℂ)⁻¹) • Γ z (Pr.ME.op Y) := by
      dsimp only [v₀, 𝒦, Y]
      congr 2
      simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub, sub_sub_cancel]
    obtain ⟨hY_L2, hY_strip, hY_mass, hY_hot⟩ := hFuel_out z hzn
    -- (1) Strip bound `∀ x ∈ obsStrip Ps M', ‖ouRep ha v₀ x‖ ≤ B_v0 * (a + 1) ^ D_v0`
    have hf_Γgv : Γ z g_pos.2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hf_ΓEY : Γ z (Pr.ME.op Y) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hf_v0 : v₀ ∈ formDomain ha := by
      rw [hv₀_eq]; exact add_mem_formDomain ha hf_Γgv (smul_mem_formDomain ha _ hf_ΓEY)
    have hv₀_strip : ∀ x ∈ R10.obsStrip Ps M', ‖ouRep ha v₀ x‖ ≤ B_v0 * (a + 1) ^ D_v0 := by
      intro x hx
      have hxIcc : x ∈ Icc (3 / 4 : ℝ) (5 / 4) := hStrip_sub hx
      have hx0 : 0 ≤ x := hx.1
      obtain ⟨hW_nz, hTh1, hTh2⟩ := hTherm z hzn x hxIcc
      have hG := hGauss x hx
      have hTh2_Ps : ∀ y : ℝ, 0 ≤ y →
          ‖KummerFrame.physGamma a z x y‖ ≤
            (2 * Real.exp 2 * C_th) * a ^ 2 * Ps * (1 + y) * gw a y := fun y hy0 => by
        calc ‖KummerFrame.physGamma a z x y‖
            ≤ C_th * a ^ 2 * Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y := hTh2 y hy0
          _ ≤ C_th * a ^ 2 * (2 * Real.exp 2 * Ps) * (1 + y) * gw a y := by
              have := gw_pos a y; gcongr
          _ = (2 * Real.exp 2 * C_th) * a ^ 2 * Ps * (1 + y) * gw a y := by ring
      -- Bound `‖ouRep ha (Γ z g_pos.2) x‖`
      have hΓgv_bd : ‖ouRep ha (Γ z g_pos.2) x‖ ≤
          (2 * Real.exp 2 * C_th) * C_vJ * (a + 1) ^ 31 := by
        obtain ⟨hint1, hrep1⟩ := ouRep_thermal_eq_physGamma ha12 hzs hz0 hW_nz hxIcc
          (by positivity) (by positivity) hTh1 hTh2_Ps HΓ g_pos.2 (dilOp_ae ha _)
        rw [hrep1]
        have hdom_int : IntegrableOn (fun y : ℝ =>
            ((2 * Real.exp 2 * C_th) * a ^ 2 * Ps) *
              ((1 + y) ^ (1 : ℝ) * gw a y * |y| *
                ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖)) (Ioi 0) :=
          hTempTV_int.const_mul _
        have hle1 : ‖∫ y in Ioi (0 : ℝ), KummerFrame.physGamma a z x y *
              ((y : ℂ) * ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y)‖ ≤
            ∫ y in Ioi (0 : ℝ), ((2 * Real.exp 2 * C_th) * a ^ 2 * Ps) *
              ((1 + y) ^ (1 : ℝ) * gw a y * |y| *
                ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖) := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on hint1.norm hdom_int measurableSet_Ioi fun y hy => ?_
          have hy0 : 0 ≤ y := (mem_Ioi.mp hy).le
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hpg := hTh2_Ps y hy0
          rw [Real.rpow_one]
          calc ‖KummerFrame.physGamma a z x y‖ *
                (|y| * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖)
              ≤ ((2 * Real.exp 2 * C_th) * a ^ 2 * Ps * (1 + y) * gw a y) *
                (|y| * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖) :=
                mul_le_mul_of_nonneg_right hpg (by positivity)
            _ = _ := by ring
        rw [integral_const_mul] at hle1
        have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith only) 2
        calc ‖∫ y in Ioi (0 : ℝ), KummerFrame.physGamma a z x y *
              ((y : ℂ) * ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y)‖
            ≤ ((2 * Real.exp 2 * C_th) * a ^ 2 * Ps) * (C_vJ * (a + 1) ^ 29 / Ps) :=
              hle1.trans (mul_le_mul_of_nonneg_left hTempTV_bd (by positivity))
          _ = (2 * Real.exp 2 * C_th) * C_vJ * (a ^ 2 * (a + 1) ^ 29) := by
              field_simp [hPs0.ne']
          _ ≤ (2 * Real.exp 2 * C_th) * C_vJ * ((a + 1) ^ 2 * (a + 1) ^ 29) := by gcongr
          _ = (2 * Real.exp 2 * C_th) * C_vJ * (a + 1) ^ 31 := by ring
      -- Bound `‖ouRep ha (Γ z (Pr.ME.op Y)) x‖` by splitting `Ioi 0 = Ioc 0 2 ∪ Ioi 2`
      have hΓEY_bd : ‖ouRep ha (Γ z (Pr.ME.op Y)) x‖ ≤
          (C_th * C_out + 160 * (2 * Real.exp 2 * C_th)) * (a + 1) ^ (D_out_n + 2) := by
        have hY_fm : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
        have hEY_ae : ((Pr.ME.op Y : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
            fun y => (Pr.E y : ℂ) * ouRep ha Y y := by
          filter_upwards [Pr.ME.op_ae Y, (ouRep_spec ha hY_fm).2.1] with y h1 h2
          rw [h1, h2]; rfl
        obtain ⟨hint2, hrep2⟩ := ouRep_thermal_eq_physGamma ha12 hzs hz0 hW_nz hxIcc
          (by positivity) (by positivity) hTh1 hTh2_Ps HΓ (Pr.ME.op Y) hEY_ae
        rw [hrep2]
        have hunion : Ioi (0 : ℝ) = Ioc 0 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
        have hint_02 : IntegrableOn (fun y : ℝ => KummerFrame.physGamma a z x y *
            ((Pr.E y : ℂ) * ouRep ha Y y)) (Ioc 0 2) := hint2.mono_set Ioc_subset_Ioi_self
        have hint_2inf : IntegrableOn (fun y : ℝ => KummerFrame.physGamma a z x y *
            ((Pr.E y : ℂ) * ouRep ha Y y)) (Ioi 2) := hint2.mono_set (Ioi_subset_Ioi (by norm_num))
        have hsplit : ∫ y in Ioi (0 : ℝ), KummerFrame.physGamma a z x y *
              ((Pr.E y : ℂ) * ouRep ha Y y) =
            (∫ y in Ioc (0 : ℝ) 2, KummerFrame.physGamma a z x y *
              ((Pr.E y : ℂ) * ouRep ha Y y)) +
            (∫ y in Ioi (2 : ℝ), KummerFrame.physGamma a z x y *
              ((Pr.E y : ℂ) * ouRep ha Y y)) := by
          rw [hunion, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hint_02 hint_2inf]
        rw [hsplit]
        -- Part A (`Ioc 0 2`): `≤ C_th * a^2 * ∫₀² E |Y|`
        have hEY_Ioc : IntegrableOn (fun y => Pr.E y * ‖ouRep ha Y y‖) (Ioc 0 2) := by
          have hYc := (ouRep_spec ha hY_fm).1.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 2 ⊆ Ici 0)
          obtain ⟨M_Y, hMY⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
          have hmeas : AEStronglyMeasurable (fun y => Pr.E y * ‖ouRep ha Y y‖)
              (volume.restrict (Ioc 0 2)) :=
            (Pr.ME.meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
              (hYc.norm.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self)
          refine ((continuousOn_const (c := Pr.ME.K * max M_Y 0)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self).mono' hmeas ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (Pr.hE0 y) (norm_nonneg _))]
          have hEb : Pr.E y ≤ Pr.ME.K := by
            have := Pr.ME.bound y; change |Pr.E y| ≤ Pr.ME.K at this
            rwa [abs_of_nonneg (Pr.hE0 y)] at this
          exact mul_le_mul hEb ((hMY y ⟨hy.1.le, hy.2⟩).trans (le_max_left _ _))
            (norm_nonneg _) Pr.ME.K0
        have hPartA : ‖∫ y in Ioc (0 : ℝ) 2, KummerFrame.physGamma a z x y *
              ((Pr.E y : ℂ) * ouRep ha Y y)‖ ≤ C_th * C_out * (a + 1) ^ (D_out_n + 2) := by
          have h1 : ‖∫ y in Ioc (0 : ℝ) 2, KummerFrame.physGamma a z x y *
                ((Pr.E y : ℂ) * ouRep ha Y y)‖ ≤
              ∫ y in Ioc (0 : ℝ) 2, (C_th * a ^ 2) * (Pr.E y * ‖ouRep ha Y y‖) := by
            refine (norm_integral_le_integral_norm _).trans ?_
            refine setIntegral_mono_on hint_02.norm (hEY_Ioc.const_mul _) measurableSet_Ioc fun y hy => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hE0 y)]
            exact mul_le_mul_of_nonneg_right (hTh1 y ⟨hy.1.le, hy.2⟩)
              (mul_nonneg (Pr.hE0 y) (norm_nonneg _))
          conv_rhs at h1 =>
            rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
          have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith only) 2
          calc ‖∫ y in Ioc (0 : ℝ) 2, KummerFrame.physGamma a z x y *
                ((Pr.E y : ℂ) * ouRep ha Y y)‖
              ≤ (C_th * a ^ 2) * (C_out * a ^ D_out) :=
                h1.trans (mul_le_mul_of_nonneg_left hY_mass (by positivity))
            _ = C_th * C_out * (a ^ D_out * a ^ 2) := by ring
            _ ≤ C_th * C_out * ((a + 1) ^ D_out_n * (a + 1) ^ 2) := by gcongr
            _ = C_th * C_out * (a + 1) ^ (D_out_n + 2) := by rw [pow_add]
        -- Part B (`Ioi 2`): `≤ 160 * (2 e² C_th) * a^2`
        have hPartB : ‖∫ y in Ioi (2 : ℝ), KummerFrame.physGamma a z x y *
              ((Pr.E y : ℂ) * ouRep ha Y y)‖ ≤
            160 * (2 * Real.exp 2 * C_th) * (a + 1) ^ (D_out_n + 2) := by
          have hPs_inv : Ps * (Ps ^ 2 * Ps ^ (-(4 : ℝ))) ≤ 1 := by
            have e : Ps * (Ps ^ 2 * Ps ^ (-(4 : ℝ))) = Ps ^ (-(1 : ℝ)) := by
              rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]
              conv_lhs => lhs; rw [← Real.rpow_one Ps]
              rw [← Real.rpow_add hPs0]; norm_num
            rw [e]; exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
          have h1 : ‖∫ y in Ioi (2 : ℝ), KummerFrame.physGamma a z x y *
                ((Pr.E y : ℂ) * ouRep ha Y y)‖ ≤
              ∫ y in Ioi (2 : ℝ), (80 * (2 * Real.exp 2 * C_th) * a ^ 2) * ((1 + y) * gw a y) := by
            refine (norm_integral_le_integral_norm _).trans ?_
            refine setIntegral_mono_on hint_2inf.norm (hI_hot_gw.1.const_mul _) measurableSet_Ioi fun y hy => ?_
            have hy2 : 2 ≤ y := (mem_Ioi.mp hy).le
            have hy0 : 0 ≤ y := by linarith
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr.hE0 y)]
            have hpg := hTh2_Ps y hy0
            have hEy := hE_hot y hy2
            have hYy := hY_hot y hy2
            have h1y_ne : (1 + y) ^ 2 ≠ 0 := by positivity
            calc ‖KummerFrame.physGamma a z x y‖ * (Pr.E y * ‖ouRep ha Y y‖)
                ≤ ((2 * Real.exp 2 * C_th) * a ^ 2 * Ps * (1 + y) * gw a y) *
                  ((80 * Ps ^ 2 / (1 + y) ^ 2) * (Ps ^ (-(4 : ℝ)) * (1 + y) ^ 2)) :=
                  mul_le_mul hpg (mul_le_mul hEy hYy (norm_nonneg _) (by positivity))
                    (mul_nonneg (Pr.hE0 y) (norm_nonneg _))
                    (mul_nonneg (by positivity) (gw_pos a y).le)
              _ = 80 * (2 * Real.exp 2 * C_th) * a ^ 2 * (Ps * (Ps ^ 2 * Ps ^ (-(4 : ℝ)))) *
                    ((1 + y) * gw a y) := by field_simp [h1y_ne]
              _ ≤ 80 * (2 * Real.exp 2 * C_th) * a ^ 2 * 1 * ((1 + y) * gw a y) := by
                  have := gw_pos a y; gcongr
              _ = (80 * (2 * Real.exp 2 * C_th) * a ^ 2) * ((1 + y) * gw a y) := by ring
          rw [integral_const_mul] at h1
          have ha2 : a ^ 2 ≤ (a + 1) ^ (D_out_n + 2) := by
            calc a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith only) 2
              _ ≤ (a + 1) ^ (D_out_n + 2) := pow_le_pow_right₀ ha1p (Nat.le_add_left 2 D_out_n)
          calc ‖∫ y in Ioi (2 : ℝ), KummerFrame.physGamma a z x y *
                ((Pr.E y : ℂ) * ouRep ha Y y)‖
              ≤ (80 * (2 * Real.exp 2 * C_th) * a ^ 2) * 2 :=
                h1.trans (mul_le_mul_of_nonneg_left hI_hot_gw.2 (by positivity))
            _ = 160 * (2 * Real.exp 2 * C_th) * a ^ 2 := by ring
            _ ≤ 160 * (2 * Real.exp 2 * C_th) * (a + 1) ^ (D_out_n + 2) := by gcongr
        exact (norm_add_le _ _).trans (by linarith only [hPartA, hPartB])
      -- Combine `v₀ = Γ g_v + ν⁻¹ • Γ (E Y)`
      rw [hv₀_eq, ouRep_add_of_mem ha hf_Γgv (smul_mem_formDomain ha _ hf_ΓEY)
        (by rw [← hv₀_eq]; exact hf_v0) hx0,
        ouRep_smul_of_mem ha _ hf_ΓEY (smul_mem_formDomain ha _ hf_ΓEY) hx0]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      have hp1 : (a + 1) ^ 31 ≤ (a + 1) ^ D_v0 := pow_le_pow_right₀ ha1p (le_max_left _ _)
      have hp2 : (a + 1) ^ (D_out_n + 2) ≤ (a + 1) ^ D_v0 := pow_le_pow_right₀ ha1p (le_max_right _ _)
      calc ‖ouRep ha (Γ z g_pos.2) x‖ + ν⁻¹ * ‖ouRep ha (Γ z (Pr.ME.op Y)) x‖
          ≤ (2 * Real.exp 2 * C_th) * C_vJ * (a + 1) ^ 31 +
            ν⁻¹ * ((C_th * C_out + 160 * (2 * Real.exp 2 * C_th)) * (a + 1) ^ (D_out_n + 2)) :=
            add_le_add hΓgv_bd (mul_le_mul_of_nonneg_left hΓEY_bd (inv_nonneg.mpr hν0.le))
        _ ≤ (2 * Real.exp 2 * C_th) * C_vJ * (a + 1) ^ D_v0 +
            ν⁻¹ * ((C_th * C_out + 160 * (2 * Real.exp 2 * C_th)) * (a + 1) ^ D_v0) := by
            gcongr
        _ = B_v0 * (a + 1) ^ D_v0 := by dsimp only [B_v0]; ring
    -- (2) `‖v₀‖_X ≤ B_L2 * (a + 1) ^ D_L2`
    have hΓn : ‖Γ z‖ ≤ 2 / ρ := by
      rw [hΓ_eq]
      have h1 := norm_freeResolvent_le ha hz8 hz0
      have h2 : ‖freeResolvent ha hz8 hz0‖ ≤ 2 / (ρ * a) := by
        rw [le_div_iff₀ (by positivity), mul_comm, ← hzn]; exact h1
      calc ‖freeResolvent ha hz8 hz0‖ ≤ 2 / (ρ * a) := h2
        _ ≤ 2 / ρ := by
            rw [div_le_div_iff₀ (by positivity) hρ0]
            have : ρ ≤ ρ * a := le_mul_of_one_le_right hρ0.le ha1
            linarith only [this]
    have hKgu_eq : 𝒦 g_pos.1 = frameB ha hz8 hz0 ν Pr.μ Y := by
      dsimp only [𝒦, Y]
      rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, hΓ_eq]
      exact bracket_frame Pr ha hν1 hν2.le hz8 hz0 (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) g_pos.1
    have hBn : ‖frameB ha hz8 hz0 ν Pr.μ‖ ≤ 9 + 12 / ρ := by
      have h1 := norm_frameB_le ha (by positivity : 0 < ρ / 2) hz8
        (by rw [hzn]; nlinarith only [hρ0, ha]) hz0 hν1 hν2.le hμ0 (by linarith only [hμ1, ha12])
      have e : (9 : ℝ) + 6 / (ρ / 2) = 9 + 12 / ρ := by field_simp [hρ0.ne']; ring
      linarith only [h1, e]
    have hv₀_L2 : ‖v₀‖ ≤ B_L2 * (a + 1) ^ D_L2 := by
      have hg1 : ‖g_pos.1‖ ≤ C_dil * (a + 1) ^ 22 := (norm_fst_le g_pos).trans hDil_bd
      have hg2 : ‖g_pos.2‖ ≤ C_dil * (a + 1) ^ 22 := (norm_snd_le g_pos).trans hDil_bd
      have h1 : ‖Γ z g_pos.2‖ ≤ (2 / ρ) * C_dil * (a + 1) ^ 22 :=
        ((Γ z).le_opNorm g_pos.2).trans (by
          calc ‖Γ z‖ * ‖g_pos.2‖ ≤ (2 / ρ) * (C_dil * (a + 1) ^ 22) :=
                mul_le_mul hΓn hg2 (norm_nonneg _) (by positivity)
            _ = _ := by ring)
      have h2 : ‖Γ z g_pos.1‖ ≤ (2 / ρ) * C_dil * (a + 1) ^ 22 :=
        ((Γ z).le_opNorm g_pos.1).trans (by
          calc ‖Γ z‖ * ‖g_pos.1‖ ≤ (2 / ρ) * (C_dil * (a + 1) ^ 22) :=
                mul_le_mul hΓn hg1 (norm_nonneg _) (by positivity)
            _ = _ := by ring)
      have h3 : ‖𝒦 g_pos.1‖ ≤ (9 + 12 / ρ) * C_out * (a + 1) ^ D_out_n := by
        rw [hKgu_eq]
        calc ‖frameB ha hz8 hz0 ν Pr.μ Y‖ ≤ ‖frameB ha hz8 hz0 ν Pr.μ‖ * ‖Y‖ :=
              (frameB ha hz8 hz0 ν Pr.μ).le_opNorm Y
          _ ≤ (9 + 12 / ρ) * (C_out * a ^ D_out) :=
              mul_le_mul hBn hY_L2 (norm_nonneg _) (by positivity)
          _ ≤ (9 + 12 / ρ) * (C_out * (a + 1) ^ D_out_n) := by gcongr
          _ = _ := by ring
      have hp1 : (a + 1) ^ 22 ≤ (a + 1) ^ D_L2 := pow_le_pow_right₀ ha1p (le_max_left _ _)
      have hp2 : (a + 1) ^ D_out_n ≤ (a + 1) ^ D_L2 := pow_le_pow_right₀ ha1p (le_max_right _ _)
      dsimp only [v₀]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      have hsub := (norm_sub_le (Γ z g_pos.1) (𝒦 g_pos.1)).trans (add_le_add h2 h3)
      calc ‖Γ z g_pos.2‖ + ν⁻¹ * ‖Γ z g_pos.1 - 𝒦 g_pos.1‖
          ≤ (2 / ρ) * C_dil * (a + 1) ^ 22 +
            ν⁻¹ * ((2 / ρ) * C_dil * (a + 1) ^ 22 + (9 + 12 / ρ) * C_out * (a + 1) ^ D_out_n) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hν0.le))
        _ ≤ (2 / ρ) * C_dil * (a + 1) ^ D_L2 +
            ν⁻¹ * ((2 / ρ) * C_dil * (a + 1) ^ D_L2 + (9 + 12 / ρ) * C_out * (a + 1) ^ D_L2) := by
            gcongr
        _ = B_L2 * (a + 1) ^ D_L2 := by dsimp only [B_L2]; ring
    -- (3) `‖(Pr.Sr hν0).op v₀‖_X ≤ B_r0 * (a + 1) ^ D_r0`
    have hr0_L2 : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) v₀‖ ≤
        B_r0 * (a + 1) ^ D_r0 := by
      have hsq : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) v₀‖ ^ 2 ≤
          (2 * B_v0 * (a + 1) ^ (D_v0 + 1)) ^ 2 + (B_L2 * (a + 1) ^ D_L2) ^ 2 := by
        rw [norm_sq_eq_integral, integral_ouMeasure]
        have hae1 : (fun x => ‖(((Pr.Sr hν0).op v₀ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a]
            fun x => (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 := by
          filter_upwards [(Pr.Sr hν0).op_ae v₀, (ouRep_spec ha hf_v0).2.1] with x h1 h2
          rw [h1, h2]
          show ‖((Real.sqrt (ν⁻¹ * Pr.F x) : ℝ) : ℂ) * ouRep ha v₀ x‖ ^ 2 = _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
        have hI_lhs : IntegrableOn (fun x => (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 * gw a x) (Ioi 0) := by
          have h1 : Integrable (fun x => ‖(((Pr.Sr hν0).op v₀ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x‖ ^ 2)
              (ouMeasure a) :=
            (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
          have h2 : Integrable (fun x => (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2) (ouMeasure a) :=
            h1.congr hae1
          unfold ouMeasure at h2
          have h2' := (integrable_withDensity_iff (measurable_ouDensity a)
            (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp h2
          exact IntegrableOn.congr_fun h2' (fun x _ => by
            rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw' a x]) measurableSet_Ioi
        have hI_v0 : IntegrableOn (fun x => ‖ouRep ha v₀ x‖ ^ 2 * gw a x) (Ioi 0) := by
          have h1 : Integrable (fun x => ‖(v₀ : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
            (memLp_two_iff_integrable_sq_norm (Lp.memLp v₀).aestronglyMeasurable).mp (Lp.memLp v₀)
          have h2 : Integrable (fun x => ‖ouRep ha v₀ x‖ ^ 2) (ouMeasure a) :=
            h1.congr ((ouRep_spec ha hf_v0).2.1.mono fun x hx => by simp only [hx])
          unfold ouMeasure at h2
          have h2' := (integrable_withDensity_iff (measurable_ouDensity a)
            (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp h2
          exact IntegrableOn.congr_fun h2' (fun x _ => by
            rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw' a x]) measurableSet_Ioi
        have hv0_int : ∫ x in Ioi (0 : ℝ), ‖ouRep ha v₀ x‖ ^ 2 * gw a x = ‖v₀‖ ^ 2 := by
          rw [norm_sq_eq_integral v₀, integral_ouMeasure]
          refine (integral_congr_ae ?_).symm
          filter_upwards [(ouMeasure_ac a).ae_le (ouRep_spec ha hf_v0).2.1] with x hx
          rw [smul_eq_mul, hx, ouW_eq_gw' a x, mul_comm]
        have hEq_int : ∫ x in Ioi (0 : ℝ),
            ouW a x • ‖(((Pr.Sr hν0).op v₀ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x‖ ^ 2 =
            ∫ x in Ioi (0 : ℝ), (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 * gw a x := by
          refine integral_congr_ae ?_
          filter_upwards [(ouMeasure_ac a).ae_le hae1] with x hx
          rw [smul_eq_mul, hx, ouW_eq_gw' a x]; ring
        rw [hEq_int]
        -- Pointwise domination: `r * |v₀|² * gw ≤ (B_v0 (a+1)^D_v0)² * (r * gw) + |v₀|² * gw`
        have hdom_pt : ∀ x ∈ Ioi (0 : ℝ),
            (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 * gw a x ≤
              (B_v0 * (a + 1) ^ D_v0) ^ 2 * (ν⁻¹ * Pr.F x * gw a x) +
                ‖ouRep ha v₀ x‖ ^ 2 * gw a x := by
          intro x hx
          by_cases hxs : x ∈ R10.obsStrip Ps M'
          · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hv₀_strip x hxs) 2
            have h2 : (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 * gw a x ≤
                (B_v0 * (a + 1) ^ D_v0) ^ 2 * (ν⁻¹ * Pr.F x * gw a x) := by
              have hr0 : 0 ≤ ν⁻¹ * Pr.F x := mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)
              have hgw0 : 0 ≤ gw a x := (gw_pos a x).le
              calc (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 * gw a x
                  = ‖ouRep ha v₀ x‖ ^ 2 * (ν⁻¹ * Pr.F x * gw a x) := by ring
                _ ≤ (B_v0 * (a + 1) ^ D_v0) ^ 2 * (ν⁻¹ * Pr.F x * gw a x) :=
                    mul_le_mul_of_nonneg_right h1 (mul_nonneg hr0 hgw0)
            have h3 : 0 ≤ ‖ouRep ha v₀ x‖ ^ 2 * gw a x :=
              mul_nonneg (sq_nonneg _) (gw_pos a x).le
            linarith only [h2, h3]
          · have h1 := hr_out x (mem_Ioi.mp hx) hxs
            have h2 : (ν⁻¹ * Pr.F x) * ‖ouRep ha v₀ x‖ ^ 2 * gw a x ≤
                1 * (‖ouRep ha v₀ x‖ ^ 2 * gw a x) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg _) (gw_pos a x).le)
            have h3 : 0 ≤ (B_v0 * (a + 1) ^ D_v0) ^ 2 * (ν⁻¹ * Pr.F x * gw a x) :=
              mul_nonneg (sq_nonneg _)
                (mul_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)) (gw_pos a x).le)
            linarith only [h2, h3]
        have hdom_add : IntegrableOn (fun x : ℝ =>
            (B_v0 * (a + 1) ^ D_v0) ^ 2 * (ν⁻¹ * Pr.F x * gw a x) + ‖ouRep ha v₀ x‖ ^ 2 * gw a x)
            (Ioi 0) := (hr_mass_int.const_mul _).add hI_v0
        have hstep := setIntegral_mono_on hI_lhs hdom_add measurableSet_Ioi hdom_pt
        rw [integral_add (hr_mass_int.const_mul _) hI_v0, integral_const_mul, hv0_int] at hstep
        have h1 : (B_v0 * (a + 1) ^ D_v0) ^ 2 * ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x * gw a x ≤
            (2 * B_v0 * (a + 1) ^ (D_v0 + 1)) ^ 2 := by
          have ha_sq : a ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
          calc (B_v0 * (a + 1) ^ D_v0) ^ 2 * ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x * gw a x
              ≤ (B_v0 * (a + 1) ^ D_v0) ^ 2 * (4 * a) :=
                mul_le_mul_of_nonneg_left hr_mass_le (sq_nonneg _)
            _ ≤ (B_v0 * (a + 1) ^ D_v0) ^ 2 * (4 * (a + 1) ^ 2) := by gcongr
            _ = (2 * B_v0 * (a + 1) ^ (D_v0 + 1)) ^ 2 := by rw [pow_succ]; ring
        have h2 : ‖v₀‖ ^ 2 ≤ (B_L2 * (a + 1) ^ D_L2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hv₀_L2 2
        linarith only [hstep, h1, h2]
      have hsum_sq : (2 * B_v0 * (a + 1) ^ (D_v0 + 1)) ^ 2 + (B_L2 * (a + 1) ^ D_L2) ^ 2 ≤
          (B_r0 * (a + 1) ^ D_r0) ^ 2 := by
        have hp1 : (a + 1) ^ (D_v0 + 1) ≤ (a + 1) ^ D_r0 := pow_le_pow_right₀ ha1p (le_max_left _ _)
        have hp2 : (a + 1) ^ D_L2 ≤ (a + 1) ^ D_r0 := pow_le_pow_right₀ ha1p (le_max_right _ _)
        have hA : 2 * B_v0 * (a + 1) ^ (D_v0 + 1) ≤ 2 * B_v0 * (a + 1) ^ D_r0 := by gcongr
        have hB : B_L2 * (a + 1) ^ D_L2 ≤ B_L2 * (a + 1) ^ D_r0 := by gcongr
        have hA0 : 0 ≤ 2 * B_v0 * (a + 1) ^ D_r0 := by positivity
        have hB0 : 0 ≤ B_L2 * (a + 1) ^ D_r0 := by positivity
        have hsqA := pow_le_pow_left₀ (by positivity) hA 2
        have hsqB := pow_le_pow_left₀ (by positivity) hB 2
        have hcross : (2 * B_v0 * (a + 1) ^ D_r0) ^ 2 + (B_L2 * (a + 1) ^ D_r0) ^ 2 ≤
            (2 * B_v0 * (a + 1) ^ D_r0 + B_L2 * (a + 1) ^ D_r0) ^ 2 := by nlinarith only [hA0, hB0]
        have hcomb : 2 * B_v0 * (a + 1) ^ D_r0 + B_L2 * (a + 1) ^ D_r0 = B_r0 * (a + 1) ^ D_r0 := by
          dsimp only [B_r0]; ring
        rw [hcomb] at hcross
        linarith only [hsqA, hsqB, hcross]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans hsum_sq)
    have hh_bd : ‖h‖ ≤ Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0) :=
      (ContinuousLinearMap.le_opNorm
        (Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))) _).trans
        (mul_le_mul hSinv hr0_L2 (norm_nonneg _) (by positivity))
    -- (4) Strip bound on `(R z g_pos)` over `I_M`
    have hdom_R : R10.pairFormDomain ha (R z g_pos) :=
      R10.pairFormDomain.of_ouDomain (HR.mem z hzR g_pos)
    have hpt_M : ∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (R z g_pos).1 x‖ + ‖ouRep ha (R z g_pos).2 x‖ ≤ B_tot * (a + 1) ^ D_tot := by
      intro x hx
      have hx' : x ∈ R10.obsStrip Ps M' := hM_sub hx
      have hx0 : 0 ≤ x := hx.1
      have hf_Y : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
      have hf_Φh : Φ z ((Pr.Sr hν0).op h) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
      have hf_Kh : 𝒦 ((Pr.Sr hν0).op h) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
      have hu_pt : ‖ouRep ha (R z g_pos).1 x‖ ≤
          C_out * (a + 1) ^ D_out_n + ν * Cb * Kc * B_r0 * (a + 1) ^ (D_r0 + max 1 D_fr_n + 2) := by
        have hneg : -((ν : ℂ) • Φ z ((Pr.Sr hν0).op h)) = (-(ν : ℂ)) • Φ z ((Pr.Sr hν0).op h) :=
          (neg_smul (ν : ℂ) _).symm
        have hf_neg : -((ν : ℂ) • Φ z ((Pr.Sr hν0).op h)) ∈ formDomain ha := by
          rw [hneg]; exact smul_mem_formDomain ha (-(ν : ℂ)) hf_Φh
        rw [hRu, sub_eq_add_neg,
          ouRep_add_of_mem ha hf_Y hf_neg (by rw [← sub_eq_add_neg, ← hRu]; exact hdom_R.1) hx0,
          hneg, ouRep_smul_of_mem ha (-(ν : ℂ)) hf_Φh (smul_mem_formDomain ha _ hf_Φh) hx0]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
        have h1 : ‖ouRep ha Y x‖ ≤ C_out * (a + 1) ^ D_out_n :=
          (hY_strip x hx').trans ((div_le_self (by positivity) hPs1).trans (by gcongr))
        have ha_m1 : a ≤ (a + 1) ^ max 1 D_fr_n :=
          (by linarith only : a ≤ a + 1).trans (le_self_pow₀ ha1p (by omega))
        have ha_2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith only) 2
        have h2 : ν * ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) x‖ ≤
            ν * Cb * Kc * B_r0 * (a + 1) ^ (D_r0 + max 1 D_fr_n + 2) := by
          calc ν * ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) x‖
              ≤ ν * (Cb * a * ‖h‖) := mul_le_mul_of_nonneg_left (hBurnPhi z hzn h x hx) hν0.le
            _ ≤ ν * (Cb * a * (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0))) := by gcongr
            _ = ν * Cb * Kc * B_r0 * ((a + 1) ^ D_r0 * a * a ^ 2) := by ring
            _ ≤ ν * Cb * Kc * B_r0 * ((a + 1) ^ D_r0 * (a + 1) ^ max 1 D_fr_n * (a + 1) ^ 2) := by gcongr
            _ = ν * Cb * Kc * B_r0 * (a + 1) ^ (D_r0 + max 1 D_fr_n + 2) := by rw [pow_add, pow_add]
        exact add_le_add h1 h2
      have hv_pt : ‖ouRep ha (R z g_pos).2 x‖ ≤
          B_v0 * (a + 1) ^ D_v0 + C_fr * Kc * B_r0 * (a + 1) ^ (D_r0 + max 1 D_fr_n + 2) := by
        rw [hRv, ouRep_add_of_mem ha hf_v0 hf_Kh (by rw [← hRv]; exact hdom_R.2) hx0]
        refine (norm_add_le _ _).trans (add_le_add (hv₀_strip x hx') ?_)
        have ha_m2 : a ^ D_fr_r ≤ (a + 1) ^ max 1 D_fr_n :=
          ha_Dfr.trans (pow_le_pow_right₀ ha1p (le_max_right 1 D_fr_n))
        have ha_2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith only) 2
        calc ‖ouRep ha (𝒦 ((Pr.Sr hν0).op h)) x‖
            ≤ C_fr * a ^ D_fr_r * ‖h‖ := hBurnFrame z hzn h x hx
          _ ≤ C_fr * a ^ D_fr_r * (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0)) := by gcongr
          _ = C_fr * Kc * B_r0 * ((a + 1) ^ D_r0 * a ^ D_fr_r * a ^ 2) := by ring
          _ ≤ C_fr * Kc * B_r0 * ((a + 1) ^ D_r0 * (a + 1) ^ max 1 D_fr_n * (a + 1) ^ 2) := by gcongr
          _ = C_fr * Kc * B_r0 * (a + 1) ^ (D_r0 + max 1 D_fr_n + 2) := by rw [pow_add, pow_add]
      have hp1 : (a + 1) ^ D_out_n ≤ (a + 1) ^ D_tot :=
        pow_le_pow_right₀ ha1p ((le_max_left _ _).trans (le_max_left _ _))
      have hp2 : (a + 1) ^ D_v0 ≤ (a + 1) ^ D_tot :=
        pow_le_pow_right₀ ha1p ((le_max_right _ _).trans (le_max_left _ _))
      have hp3 : (a + 1) ^ (D_r0 + max 1 D_fr_n + 2) ≤ (a + 1) ^ D_tot :=
        pow_le_pow_right₀ ha1p (le_max_right _ _)
      have hcomb := add_le_add hu_pt hv_pt
      calc ‖ouRep ha (R z g_pos).1 x‖ + ‖ouRep ha (R z g_pos).2 x‖
          ≤ C_out * (a + 1) ^ D_out_n + B_v0 * (a + 1) ^ D_v0 +
              (ν * Cb + C_fr) * (Kc * B_r0) * (a + 1) ^ (D_r0 + max 1 D_fr_n + 2) := by
            linarith only [hcomb]
        _ ≤ C_out * (a + 1) ^ D_tot + B_v0 * (a + 1) ^ D_tot +
              (ν * Cb + C_fr) * (Kc * B_r0) * (a + 1) ^ D_tot := by gcongr
        _ = B_tot * (a + 1) ^ D_tot := by dsimp only [B_tot]; ring
    -- (5) Uniform `formNormSq` bounds on `sphere 0 (ρ * a)` for `ouRep_circleIntegral_comm`
    set D_φ : ℝ := 2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2)
    have hDφ0 : 0 ≤ D_φ := by positivity
    have hΦD : ∀ w : Lp ℂ 2 (ouMeasure a), formNormSq ha (Φ z w) ≤ D_φ * ‖w‖ ^ 2 := fun w =>
      BurnRows.fuel_formNormSq_le_of_resolvent Pr ha hν1 hν2.le hμ1 HΦ hzΦ hzs hΦn w
    have hBform : ∀ u ∈ formDomain ha,
        frameB ha hz8 hz0 ν Pr.μ u ∈ formDomain ha ∧
        formNormSq ha (frameB ha hz8 hz0 ν Pr.μ u) ≤ 16 * formNormSq ha u := fun u hu =>
      BurnRows.frameB_form_bound ha hν1 hν2.le hμ0 (by linarith only [hμ1, ha12]) hz8 hz0
        (by linarith only [hzs, ha]) hu
    have hKD : ∀ w : Lp ℂ 2 (ouMeasure a), formNormSq ha (𝒦 w) ≤ 16 * D_φ * ‖w‖ ^ 2 := fun w => by
      have hKw : 𝒦 w = frameB ha hz8 hz0 ν Pr.μ (Φ z w) := by
        dsimp only [𝒦]
        rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
          ContinuousLinearMap.comp_apply, hΓ_eq]
        exact bracket_frame Pr ha hν1 hν2.le hz8 hz0 (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) w
      rw [hKw]
      have h1 := (hBform _ (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ w⟩)).2
      have h2 := hΦD w
      linarith only [h1, h2]
    have hΓD : ∀ w : Lp ℂ 2 (ouMeasure a), formNormSq ha (Γ z w) ≤ (2 / a) * ‖w‖ ^ 2 := fun w => by
      rw [hΓ_eq]; exact formNormSq_freeResolvent_le ha hz8 hz0 w
    have hfm1 : formNormSq ha (R z g_pos).1 ≤
        D_φ * (‖g_pos‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
          (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0))) ^ 2 := by
      have hEq1 : (R z g_pos).1 = Φ z (g_pos.1 - (ν : ℂ) • (Pr.Sr hν0).op h) := by
        rw [hRu, map_sub, map_smul]
      rw [hEq1]
      have hw : ‖g_pos.1 - (ν : ℂ) • (Pr.Sr hν0).op h‖ ≤
          ‖g_pos‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
            (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0)) := by
        refine (norm_sub_le _ _).trans (add_le_add (norm_fst_le g_pos) ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
        have hsr := ((Pr.Sr hν0).op.le_opNorm h).trans
          (mul_le_mul_of_nonneg_left hh_bd (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left hsr hν0.le).trans (le_of_eq (by ring))
      exact (hΦD _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hDφ0)
    have hfm2 : formNormSq ha (R z g_pos).2 ≤
        (32 / a + 256 * D_φ) * ((1 + ν⁻¹) * ‖g_pos‖ +
          ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
            (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0))) ^ 2 := by
      have hf_Γgu : Γ z g_pos.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
      have hf_Kgu : 𝒦 g_pos.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
      have hf_Kh : 𝒦 ((Pr.Sr hν0).op h) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
      have hf_sub : Γ z g_pos.1 - 𝒦 g_pos.1 ∈ formDomain ha := by
        rw [sub_eq_add_neg]
        exact add_mem_formDomain ha hf_Γgu (by simpa using smul_mem_formDomain ha (-1 : ℂ) hf_Kgu)
      have hD_sub : formNormSq ha (Γ z g_pos.1 - 𝒦 g_pos.1) ≤
          (4 / a + 32 * D_φ) * ‖g_pos‖ ^ 2 := by
        rw [sub_eq_add_neg]
        have hneg : formNormSq ha (-𝒦 g_pos.1) = formNormSq ha (𝒦 g_pos.1) := by
          simpa using CentralSp.formNormSq_smul ha (-1 : ℂ) (𝒦 g_pos.1)
        have h1 := formNormSq_add_le2 ha hf_Γgu
          (by simpa using smul_mem_formDomain ha (-1 : ℂ) hf_Kgu)
        rw [hneg] at h1
        have h2 := (hΓD g_pos.1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le g_pos) 2) (by positivity))
        have h3 := (hKD g_pos.1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le g_pos) 2) (by positivity))
        linarith only [h1, h2, h3, show 2 * (2 / a * ‖g_pos‖ ^ 2) + 2 * (16 * D_φ * ‖g_pos‖ ^ 2) =
          (4 / a + 32 * D_φ) * ‖g_pos‖ ^ 2 by ring]
      have hD_v0 : formNormSq ha v₀ ≤
          (8 / a + 64 * D_φ) * ((1 + ν⁻¹) * ‖g_pos‖) ^ 2 := by
        have h1 := formNormSq_add_le2 ha hf_Γgv (smul_mem_formDomain ha ((ν : ℂ)⁻¹) hf_sub)
        rw [CentralSp.formNormSq_smul ha, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hν0] at h1
        have h2 := (hΓD g_pos.2).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le g_pos) 2) (by positivity))
        have h3 := mul_le_mul_of_nonneg_left hD_sub (sq_nonneg (ν⁻¹))
        have hνi0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
        have hsq_le : 1 + ν⁻¹ ^ 2 ≤ (1 + ν⁻¹) ^ 2 := by nlinarith only [hνi0]
        have hstep : 2 * (2 / a * ‖g_pos‖ ^ 2) + 2 * (ν⁻¹ ^ 2 * ((4 / a + 32 * D_φ) * ‖g_pos‖ ^ 2)) ≤
            (8 / a + 64 * D_φ) * (1 + ν⁻¹ ^ 2) * ‖g_pos‖ ^ 2 := by
          have ha_nn : 0 ≤ 4 / a := by positivity
          have hg2_nn : 0 ≤ ‖g_pos‖ ^ 2 := sq_nonneg _
          have h4_nn : 0 ≤ (4 / a + 64 * D_φ) * ‖g_pos‖ ^ 2 := by positivity
          linarith only [h4_nn, show (8 / a + 64 * D_φ) * (1 + ν⁻¹ ^ 2) * ‖g_pos‖ ^ 2 -
            (2 * (2 / a * ‖g_pos‖ ^ 2) + 2 * (ν⁻¹ ^ 2 * ((4 / a + 32 * D_φ) * ‖g_pos‖ ^ 2))) =
            (4 / a + 64 * D_φ) * ‖g_pos‖ ^ 2 by ring]
        have hstep2 : (8 / a + 64 * D_φ) * (1 + ν⁻¹ ^ 2) * ‖g_pos‖ ^ 2 ≤
            (8 / a + 64 * D_φ) * ((1 + ν⁻¹) * ‖g_pos‖) ^ 2 := by
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)) (by positivity)
        linarith only [h1, h2, h3, hstep, hstep2]
      have hD_kh : formNormSq ha (𝒦 ((Pr.Sr hν0).op h)) ≤
          16 * D_φ * (‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
            (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0))) ^ 2 := by
        have hsr := ((Pr.Sr hν0).op.le_opNorm h).trans
          (mul_le_mul_of_nonneg_left hh_bd (norm_nonneg _))
        exact (hKD _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsr 2) (by positivity))
      rw [hRv]
      have hadd := formNormSq_add_le2 ha hf_v0 hf_Kh
      set S1 : ℝ := (1 + ν⁻¹) * ‖g_pos‖
      set S2 : ℝ := ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
          (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0))
      have hS1_le : S1 ^ 2 ≤ (S1 + S2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
      have hS2_le : S2 ^ 2 ≤ (S1 + S2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 2
      have h1a : formNormSq ha v₀ ≤ (8 / a + 64 * D_φ) * (S1 + S2) ^ 2 :=
        hD_v0.trans (mul_le_mul_of_nonneg_left hS1_le (by positivity))
      have h2a : formNormSq ha (𝒦 ((Pr.Sr hν0).op h)) ≤ (8 / a + 64 * D_φ) * (S1 + S2) ^ 2 := by
        have hc : 16 * D_φ ≤ 8 / a + 64 * D_φ := by
          have : 0 ≤ 8 / a := by positivity
          linarith only [hDφ0, this]
        exact hD_kh.trans (mul_le_mul hc hS2_le (sq_nonneg _) (by positivity))
      calc formNormSq ha (v₀ + 𝒦 ((Pr.Sr hν0).op h))
          ≤ 2 * formNormSq ha v₀ + 2 * formNormSq ha (𝒦 ((Pr.Sr hν0).op h)) := hadd
        _ ≤ 2 * ((8 / a + 64 * D_φ) * (S1 + S2) ^ 2) +
              2 * ((8 / a + 64 * D_φ) * (S1 + S2) ^ 2) := by linarith only [h1a, h2a]
        _ = (32 / a + 256 * D_φ) * (S1 + S2) ^ 2 := by
            have h32 : 2 * (8 / a) + 2 * (8 / a) = 32 / a := by
              rw [show (32 : ℝ) = 2 * 8 + 2 * 8 by norm_num, add_div, mul_div_assoc]
            calc 2 * ((8 / a + 64 * D_φ) * (S1 + S2) ^ 2) +
                  2 * ((8 / a + 64 * D_φ) * (S1 + S2) ^ 2)
                = ((2 * (8 / a) + 2 * (8 / a)) + 256 * D_φ) * (S1 + S2) ^ 2 := by ring
              _ = (32 / a + 256 * D_φ) * (S1 + S2) ^ 2 := by rw [h32]
    exact ⟨hdom_R, hpt_M, hfm1, hfm2⟩
  -- Helper: negation invariance of `pairFormDomain`, `stripSup`, and pointwise sum
  have hneg_pair : ∀ (v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (B : ℝ),
      0 ≤ B → R10.pairFormDomain ha v →
      (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha v.1 x‖ + ‖ouRep ha v.2 x‖ ≤ B) →
      R10.pairFormDomain ha (-v) ∧
      R10.stripSup ha Ps M (-v) ≤ B ∧
      (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (-v).1 x‖ + ‖ouRep ha (-v).2 x‖ ≤ B) := by
    intro v B hB0 hv hpt
    have hdom_neg : R10.pairFormDomain ha (-v) := by
      refine ⟨?_, ?_⟩
      · change -v.1 ∈ formDomain ha; rw [show -v.1 = (-1 : ℂ) • v.1 by rw [neg_one_smul]]
        exact smul_mem_formDomain ha _ hv.1
      · change -v.2 ∈ formDomain ha; rw [show -v.2 = (-1 : ℂ) • v.2 by rw [neg_one_smul]]
        exact smul_mem_formDomain ha _ hv.2
    have hpt_neg : ∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (-v).1 x‖ + ‖ouRep ha (-v).2 x‖ ≤ B := by
      intro x hx
      have h1 : ouRep ha (-v).1 x = -ouRep ha v.1 x := by
        change ouRep ha (-v.1) x = _
        rw [show -v.1 = (-1 : ℂ) • v.1 by rw [neg_one_smul],
          ouRep_smul_of_mem ha (-1 : ℂ) hv.1 (by rw [neg_one_smul]; exact hdom_neg.1) hx.1]; ring
      have h2 : ouRep ha (-v).2 x = -ouRep ha v.2 x := by
        change ouRep ha (-v.2) x = _
        rw [show -v.2 = (-1 : ℂ) • v.2 by rw [neg_one_smul],
          ouRep_smul_of_mem ha (-1 : ℂ) hv.2 (by rw [neg_one_smul]; exact hdom_neg.2) hx.1]; ring
      rw [h1, h2, norm_neg, norm_neg]; exact hpt x hx
    refine ⟨hdom_neg, R10.stripSup_le hB0 fun x hx => ?_, hpt_neg⟩
    have h1 := hpt_neg x hx
    exact ⟨by linarith only [h1, norm_nonneg (ouRep ha (-v).2 x)],
      by linarith only [h1, norm_nonneg (ouRep ha (-v).1 x)]⟩
  -- Deduce circle and reduced resolvent bounds for both `g_pos` and `-g_pos`
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨hdom, hpt, -, -⟩ := hcircle_pos z hz
    have hsup : R10.stripSup ha Ps M (R z g_pos) ≤ B_tot * (a + 1) ^ D_tot :=
      R10.stripSup_le (by positivity) fun x hx =>
        ⟨by linarith only [hpt x hx, norm_nonneg (ouRep ha (R z g_pos).2 x)],
          by linarith only [hpt x hx, norm_nonneg (ouRep ha (R z g_pos).1 x)]⟩
    obtain ⟨hdom_n, hsup_n, hpt_n⟩ := hneg_pair (R z g_pos) (B_tot * (a + 1) ^ D_tot)
      (by positivity) hdom hpt
    rw [map_neg]
    exact ⟨hdom, hsup, hpt, hdom_n, hsup_n, hpt_n⟩
  · -- Reduced resolvent `R_Q(z) g_pos` via `ouRep_circleIntegral_comm`
    have hRc : ContinuousOn R (sphere (0 : ℂ) (ρ * a)) := hRd.continuousOn.mono hSph
    have hF1c : ContinuousOn (fun ζ => (R ζ g_pos).1) (sphere (0 : ℂ) (ρ * a)) :=
      (ContinuousLinearMap.fst ℂ _ _).continuous.comp_continuousOn (hRc.clm_apply continuousOn_const)
    have hF2c : ContinuousOn (fun ζ => (R ζ g_pos).2) (sphere (0 : ℂ) (ρ * a)) :=
      (ContinuousLinearMap.snd ℂ _ _).continuous.comp_continuousOn (hRc.clm_apply continuousOn_const)
    set M_D1 : ℝ := Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2)) *
      (‖g_pos‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
        (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0)))
    set M_D2 : ℝ := Real.sqrt (32 / a + 256 * (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) *
      ((1 + ν⁻¹) * ‖g_pos‖ +
        ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
          (Kc * a ^ 2 * (B_r0 * (a + 1) ^ D_r0)))
    have hRQ_eq : reducedResOp R (ρ * a) z g_pos =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ * a), (ζ - z)⁻¹ • R ζ g_pos :=
      reducedResOp_apply (by positivity) hRc (mem_closedBall_zero_iff.mp hz) g_pos
    have hζ_ne : ∀ ζ ∈ sphere (0 : ℂ) (ρ * a), ζ - z ≠ 0 := fun ζ hζ => by
      have h1 : ‖ζ‖ = ρ * a := mem_sphere_zero_iff_norm.mp hζ
      have h2 : ρ * a / 2 ≤ ‖ζ - z‖ := by
        linarith only [norm_sub_norm_le ζ z, h1, mem_closedBall_zero_iff.mp hz]
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h2)
    have hci : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • R ζ g_pos) 0 (ρ * a) :=
      (((continuousOn_id.sub continuousOn_const).inv₀ hζ_ne).smul
        (hRc.clm_apply continuousOn_const)).circleIntegrable (by positivity)
    have hRQ1 : (reducedResOp R (ρ * a) z g_pos).1 =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ * a), (ζ - z)⁻¹ • (R ζ g_pos).1 := by
      rw [hRQ_eq, Prod.smul_fst]; congr 1
      exact (clm_circleIntegral (ContinuousLinearMap.fst ℂ _ _) hci).symm.trans
        (circleIntegral.integral_congr (by positivity) fun _ _ => rfl)
    have hRQ2 : (reducedResOp R (ρ * a) z g_pos).2 =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ * a), (ζ - z)⁻¹ • (R ζ g_pos).2 := by
      rw [hRQ_eq, Prod.smul_snd]; congr 1
      exact (clm_circleIntegral (ContinuousLinearMap.snd ℂ _ _) hci).symm.trans
        (circleIntegral.integral_congr (by positivity) fun _ _ => rfl)
    obtain ⟨hdom1, _, hbd1⟩ := ouRep_circleIntegral_comm ha (by positivity) (by positivity : 0 ≤ M_D1)
      hF1c (fun ζ hζ => ⟨(hcircle_pos ζ hζ).1.1, by
        dsimp only [M_D1]; rw [mul_pow, Real.sq_sqrt (by positivity)]; exact (hcircle_pos ζ hζ).2.2.1⟩)
      (mem_closedBall_zero_iff.mp hz)
    obtain ⟨hdom2, _, hbd2⟩ := ouRep_circleIntegral_comm ha (by positivity) (by positivity : 0 ≤ M_D2)
      hF2c (fun ζ hζ => ⟨(hcircle_pos ζ hζ).1.2, by
        dsimp only [M_D2]; rw [mul_pow, Real.sq_sqrt (by positivity)]; exact (hcircle_pos ζ hζ).2.2.2⟩)
      (mem_closedBall_zero_iff.mp hz)
    rw [← hRQ1] at hdom1 hbd1
    rw [← hRQ2] at hdom2 hbd2
    have hdom_RQ : R10.pairFormDomain ha (reducedResOp R (ρ * a) z g_pos) := ⟨hdom1, hdom2⟩
    have hcomp_bd : ∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).1 x‖ ≤ 2 * (B_tot * (a + 1) ^ D_tot) ∧
        ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).2 x‖ ≤ 2 * (B_tot * (a + 1) ^ D_tot) := by
      intro x hx
      refine ⟨hbd1 hx.1 fun ζ hζ => ?_, hbd2 hx.1 fun ζ hζ => ?_⟩
      · linarith only [(hcircle_pos ζ hζ).2.1 x hx, norm_nonneg (ouRep ha (R ζ g_pos).2 x)]
      · linarith only [(hcircle_pos ζ hζ).2.1 x hx, norm_nonneg (ouRep ha (R ζ g_pos).1 x)]
    have hsup_RQ : R10.stripSup ha Ps M (reducedResOp R (ρ * a) z g_pos) ≤
        2 * B_tot * (a + 1) ^ D_tot :=
      R10.stripSup_le (by positivity) fun x hx =>
        ⟨by linarith only [(hcomp_bd x hx).1], by linarith only [(hcomp_bd x hx).2]⟩
    have hpt_RQ : ∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).1 x‖ +
          ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).2 x‖ ≤ 4 * B_tot * (a + 1) ^ D_tot :=
      fun x hx => by linarith only [(hcomp_bd x hx).1, (hcomp_bd x hx).2]
    have hdom_RQn : R10.pairFormDomain ha (reducedResOp R (ρ * a) z (-g_pos)) := by
      rw [map_neg]
      exact (hneg_pair _ (4 * B_tot * (a + 1) ^ D_tot) (by positivity) hdom_RQ hpt_RQ).1
    have hpt_RQn : ∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z (-g_pos)).1 x‖ +
          ‖ouRep ha (reducedResOp R (ρ * a) z (-g_pos)).2 x‖ ≤ 4 * B_tot * (a + 1) ^ D_tot := by
      rw [map_neg]
      exact (hneg_pair _ (4 * B_tot * (a + 1) ^ D_tot) (by positivity) hdom_RQ hpt_RQ).2.2
    have hsup_RQn : R10.stripSup ha Ps M (reducedResOp R (ρ * a) z (-g_pos)) ≤
        2 * B_tot * (a + 1) ^ D_tot := by
      rw [map_neg]
      refine R10.stripSup_le (by positivity) fun x hx => ?_
      have h1 : ouRep ha (-(reducedResOp R (ρ * a) z g_pos)).1 x =
          -ouRep ha (reducedResOp R (ρ * a) z g_pos).1 x := by
        change ouRep ha (-(reducedResOp R (ρ * a) z g_pos).1) x = _
        rw [show -(reducedResOp R (ρ * a) z g_pos).1 = (-1 : ℂ) • (reducedResOp R (ρ * a) z g_pos).1 by rw [neg_one_smul],
          ouRep_smul_of_mem ha (-1 : ℂ) hdom_RQ.1 (by rw [neg_one_smul]; rw [map_neg] at hdom_RQn; exact hdom_RQn.1) hx.1]; ring
      have h2 : ouRep ha (-(reducedResOp R (ρ * a) z g_pos)).2 x =
          -ouRep ha (reducedResOp R (ρ * a) z g_pos).2 x := by
        change ouRep ha (-(reducedResOp R (ρ * a) z g_pos).2) x = _
        rw [show -(reducedResOp R (ρ * a) z g_pos).2 = (-1 : ℂ) • (reducedResOp R (ρ * a) z g_pos).2 by rw [neg_one_smul],
          ouRep_smul_of_mem ha (-1 : ℂ) hdom_RQ.2 (by rw [neg_one_smul]; rw [map_neg] at hdom_RQn; exact hdom_RQn.2) hx.1]; ring
      rw [h1, h2, norm_neg, norm_neg]
      exact ⟨by linarith only [(hcomp_bd x hx).1], by linarith only [(hcomp_bd x hx).2]⟩
    exact ⟨hdom_RQ, hsup_RQ, hpt_RQ, hdom_RQn, hsup_RQn, hpt_RQn⟩

end DriftSourceAt

/-! ### Section 4: Full Theorem `driftsourcev4:theorem` on the constructed family -/

section DriftSourceTheorem

variable {K K' : ℝ → ℝ → ℝ}

/-- Rescaling invariance of the circle & reduced bounds for `D (c • φ)` when `‖c‖ ≤ 1`. -/
private lemma driftsourcev4_scale_le {a ρ Ps M B : ℝ} (ha : 0 < a) (_hρ0 : 0 < ρ)
    (hB0 : 0 ≤ B)
    {R : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    (φ φ₀ : (ouDomain ha).prod (ouDomain ha)) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (heq : (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      c • (φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hcirc : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      let g₀ := (dilOp ha ⟨(φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
          (Submodule.mem_prod.mp φ₀.2).1⟩,
        dilOp ha ⟨(φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
          (Submodule.mem_prod.mp φ₀.2).2⟩)
      R10.pairFormDomain ha (R z g₀) ∧
      (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (R z g₀).1 x‖ + ‖ouRep ha (R z g₀).2 x‖ ≤ B))
    (hred : ∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
      let g₀ := (dilOp ha ⟨(φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
          (Submodule.mem_prod.mp φ₀.2).1⟩,
        dilOp ha ⟨(φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
          (Submodule.mem_prod.mp φ₀.2).2⟩)
      R10.pairFormDomain ha (reducedResOp R (ρ * a) z g₀) ∧
      (∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z g₀).1 x‖ ≤ 2 * B ∧
        ‖ouRep ha (reducedResOp R (ρ * a) z g₀).2 x‖ ≤ 2 * B)) :
    let g := (dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
        (Submodule.mem_prod.mp φ.2).1⟩,
      dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
        (Submodule.mem_prod.mp φ.2).2⟩)
    (∀ z ∈ sphere (0 : ℂ) (ρ * a),
      R10.pairFormDomain ha (R z g) ∧
      R10.stripSup ha Ps M (R z g) ≤ B ∧
      (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ B) ∧
      R10.pairFormDomain ha (R z (-g)) ∧
      R10.stripSup ha Ps M (R z (-g)) ≤ B ∧
      (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (R z (-g)).1 x‖ + ‖ouRep ha (R z (-g)).2 x‖ ≤ B)) ∧
    (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
      R10.pairFormDomain ha (reducedResOp R (ρ * a) z g) ∧
      R10.stripSup ha Ps M (reducedResOp R (ρ * a) z g) ≤ 2 * B ∧
      (∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z g).1 x‖ +
          ‖ouRep ha (reducedResOp R (ρ * a) z g).2 x‖ ≤ 4 * B) ∧
      R10.pairFormDomain ha (reducedResOp R (ρ * a) z (-g)) ∧
      R10.stripSup ha Ps M (reducedResOp R (ρ * a) z (-g)) ≤ 2 * B ∧
      (∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z (-g)).1 x‖ +
          ‖ouRep ha (reducedResOp R (ρ * a) z (-g)).2 x‖ ≤ 4 * B)) := by
  intro g
  set g₀ := (dilOp ha ⟨(φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ₀.2).1⟩,
    dilOp ha ⟨(φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ₀.2).2⟩)
  have hg_eq : g = c • g₀ := by
    have h1 : (⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
          (Submodule.mem_prod.mp φ.2).1⟩ : ouDomain ha) =
        c • ⟨(φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
          (Submodule.mem_prod.mp φ₀.2).1⟩ :=
      Subtype.ext (congrArg Prod.fst heq)
    have h2 : (⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
          (Submodule.mem_prod.mp φ.2).2⟩ : ouDomain ha) =
        c • ⟨(φ₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
          (Submodule.mem_prod.mp φ₀.2).2⟩ :=
      Subtype.ext (congrArg Prod.snd heq)
    have hdil_smul : ∀ (u : ouDomain ha), dilOp ha (c • u) = c • dilOp ha u := fun u => by
      apply Lp.ext
      filter_upwards [dilOp_ae ha (c • u), Lp.coeFn_smul c (dilOp ha u), dilOp_ae ha u,
        ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x h1 h2 h3 hx
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
      have hd : ouRepD ha (c • u : Lp ℂ 2 (ouMeasure a)) x = c * ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x := by
        have h1' := (ouRep_domain ha u).2.2.1 x hx
        have h2' := (ouRep_domain ha (c • u)).2.2.1 x hx
        have heq_ev : (fun t => ouRep ha ((c • u : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) t) =ᶠ[𝓝 x]
            fun t => c * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t := by
          filter_upwards [Ioi_mem_nhds hx] with t ht
          exact ouRep_smul_of_mem ha c (mem_formDomain_of_ouDomain ha u)
            (mem_formDomain_of_ouDomain ha (c • u)) (le_of_lt ht)
        have hsc : HasDerivAt (fun t => ouRep ha ((c • u : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) t)
            (c * ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x) x :=
          (h1'.const_mul c).congr_of_eventuallyEq heq_ev
        exact h2'.unique hsc
      change (x : ℂ) * ouRepD ha (c • u : Lp ℂ 2 (ouMeasure a)) x =
        c * ((x : ℂ) * ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x)
      rw [hd]; ring
    ext1
    · change dilOp ha _ = c • dilOp ha _; rw [h1, hdil_smul]
    · change dilOp ha _ = c • dilOp ha _; rw [h2, hdil_smul]
  have hsmul_pair : ∀ (v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (B₁ B₂ : ℝ) (α : ℂ),
      0 ≤ B₁ → 0 ≤ B₂ → ‖α‖ ≤ 1 → R10.pairFormDomain ha v →
      (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha v.1 x‖ ≤ B₁ ∧ ‖ouRep ha v.2 x‖ ≤ B₁ ∧
        ‖ouRep ha v.1 x‖ + ‖ouRep ha v.2 x‖ ≤ B₂) →
      R10.pairFormDomain ha (α • v) ∧
      R10.stripSup ha Ps M (α • v) ≤ B₁ ∧
      (∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (α • v).1 x‖ + ‖ouRep ha (α • v).2 x‖ ≤ B₂) := by
    intro v B₁ B₂ α hB₁ hB₂ hα hv hpt
    have hdom : R10.pairFormDomain ha (α • v) :=
      ⟨smul_mem_formDomain ha α hv.1, smul_mem_formDomain ha α hv.2⟩
    have hrep1 : ∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (α • v).1 x‖ ≤ ‖α‖ * ‖ouRep ha v.1 x‖ := fun x hx => by
      change ‖ouRep ha (α • v.1) x‖ ≤ _
      rw [ouRep_smul_of_mem ha α hv.1 hdom.1 hx.1, norm_mul]
    have hrep2 : ∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (α • v).2 x‖ ≤ ‖α‖ * ‖ouRep ha v.2 x‖ := fun x hx => by
      change ‖ouRep ha (α • v.2) x‖ ≤ _
      rw [ouRep_smul_of_mem ha α hv.2 hdom.2 hx.1, norm_mul]
    refine ⟨hdom, R10.stripSup_le hB₁ fun x hx => ?_, fun x hx => ?_⟩
    · refine ⟨(hrep1 x hx).trans (mul_le_of_le_one_left (norm_nonneg _) hα |>.trans (hpt x hx).1),
        (hrep2 x hx).trans (mul_le_of_le_one_left (norm_nonneg _) hα |>.trans (hpt x hx).2.1)⟩
    · calc ‖ouRep ha (α • v).1 x‖ + ‖ouRep ha (α • v).2 x‖
          ≤ ‖α‖ * ‖ouRep ha v.1 x‖ + ‖α‖ * ‖ouRep ha v.2 x‖ := add_le_add (hrep1 x hx) (hrep2 x hx)
        _ = ‖α‖ * (‖ouRep ha v.1 x‖ + ‖ouRep ha v.2 x‖) := (mul_add _ _ _).symm
        _ ≤ 1 * B₂ := mul_le_mul hα (hpt x hx).2.2 (by positivity) zero_le_one
        _ = B₂ := one_mul B₂
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨hdom, hpt⟩ := hcirc z hz
    have hpt' : ∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (R z g₀).1 x‖ ≤ B ∧ ‖ouRep ha (R z g₀).2 x‖ ≤ B ∧
        ‖ouRep ha (R z g₀).1 x‖ + ‖ouRep ha (R z g₀).2 x‖ ≤ B := fun x hx =>
      ⟨by linarith only [hpt x hx, norm_nonneg (ouRep ha (R z g₀).2 x)],
        by linarith only [hpt x hx, norm_nonneg (ouRep ha (R z g₀).1 x)], hpt x hx⟩
    rw [hg_eq, map_smul, map_neg, map_smul, ← neg_smul]
    obtain ⟨a1, a2, a3⟩ := hsmul_pair (R z g₀) B B c hB0 hB0 hc hdom hpt'
    obtain ⟨b1, b2, b3⟩ := hsmul_pair (R z g₀) B B (-c) hB0 hB0 (by rwa [norm_neg]) hdom hpt'
    exact ⟨a1, a2, a3, b1, b2, b3⟩
  · obtain ⟨hdom, hpt⟩ := hred z hz
    have hpt' : ∀ x ∈ R10.obsStrip Ps M,
        ‖ouRep ha (reducedResOp R (ρ * a) z g₀).1 x‖ ≤ 2 * B ∧
        ‖ouRep ha (reducedResOp R (ρ * a) z g₀).2 x‖ ≤ 2 * B ∧
        ‖ouRep ha (reducedResOp R (ρ * a) z g₀).1 x‖ +
          ‖ouRep ha (reducedResOp R (ρ * a) z g₀).2 x‖ ≤ 4 * B := fun x hx =>
      ⟨(hpt x hx).1, (hpt x hx).2, by linarith only [(hpt x hx).1, (hpt x hx).2]⟩
    rw [hg_eq, map_smul, map_neg, map_smul, ← neg_smul]
    obtain ⟨a1, a2, a3⟩ := hsmul_pair (reducedResOp R (ρ * a) z g₀) (2 * B) (4 * B) c
      (by positivity) (by positivity) hc hdom hpt'
    obtain ⟨b1, b2, b3⟩ := hsmul_pair (reducedResOp R (ρ * a) z g₀) (2 * B) (4 * B) (-c)
      (by positivity) (by positivity) (by rwa [norm_neg]) hdom hpt'
    exact ⟨a1, a2, a3, b1, b2, b3⟩

set_option maxHeartbeats 1600000 in
/-- Fixed-`β` body of `driftsourcev4_theorem_family` with atomic free `a : ℝ`
(so `whnf` never unfolds `mZero` while manipulating `Lp ℂ 2 (ouMeasure a)`). -/
private lemma driftsourcev4_theorem_at
    {a ν ρ N₀ M M_use M' Ps P_b Ps_pk Ps_h Ps_v lamS lamA lamS_h lamA_h lamS_v lamA_v
      K_h C_h N_D Cq C_tv2 C_vJ C_dil C_g C_H C_out D_out Kc Cb C_fr D_fr_r C_th C_pin
      C₁ CPhi B_tot C : ℝ} {D_tot D : ℕ}
    {Ef Ff w'f ff ff' ω : ℝ → ℝ} {μf : ℝ}
    (ha : 0 < a) (ha400 : 400 ≤ a) (ha12 : 1200 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hN₀ : pocketN0 ≤ N₀)
    (_hM : 0 ≤ M) (hMMuse : M ≤ M_use) (h1Muse : 1 ≤ M_use) (_hMuse0 : 0 ≤ M_use)
    (hMM' : M_use ≤ M') (hM'500 : 500 ≤ M')
    (hPs0 : 0 < Ps) (hPs1 : 1 ≤ Ps) (hPb_pos : 0 < P_b) (hPsh0 : 0 < Ps_h)
    (hPsh_sand : Ps ≤ Ps_h ∧ Ps_h ≤ 2 * Ps) (hPsv_sand : Ps ≤ Ps_v ∧ Ps_v ≤ 2 * Ps)
    (hPs_le_2Pb : Ps ≤ 2 * P_b) (hPstar_le : P_b ≤ 2 * Ps) (hPspk_lo : Ps / 4 ≤ Ps_pk)
    (hPb_eq : P_b = Pstar a)
    (ha3log : a ≤ 3 * Real.log Ps) (hlogPs1 : 1 ≤ Real.log Ps)
    (hwin_ok : 3 * a * (M' * Real.log Ps + 2) ≤ Ps)
    (hM'_Ps4 : M' * Real.log Ps + 2 ≤ Ps / 4)
    (hCq_97 : 2 * Cq ≤ Ps ^ 97) (h23e : 23 * Real.exp 1 ≤ Ps ^ 2)
    (hexp50 : 2 * Real.exp (-(Ps / 50)) ≤ 1)
    (hN0_gap : 48 * N₀ * a ^ 2 < a ^ 4 / (4 * (1 - ν)))
    (hρ_gap : 3 * a ^ 3 < ρ * (1 - ν) * Ps)
    (hKh20 : 20 ≤ K_h) (hCh0 : 0 ≤ C_h) (hND0 : 0 ≤ N_D) (hCq0 : 0 < Cq)
    (hCtv20 : 0 ≤ C_tv2) (hCvJ0 : 0 ≤ C_vJ) (hCdil0 : 0 ≤ C_dil) (hCg0 : 0 ≤ C_g)
    (_hCH0 : 0 ≤ C_H) (hCout0 : 0 ≤ C_out) (hDout0 : 0 ≤ D_out) (hKc0 : 0 ≤ Kc)
    (hCb0 : 0 ≤ Cb) (hCfr0 : 0 ≤ C_fr) (hDfr0 : 0 ≤ D_fr_r) (hCth0 : 0 < C_th)
    (hCpin0 : 0 ≤ C_pin) (hCPhi0 : 0 ≤ CPhi) (hC0 : 0 < C)
    (hCdil_def : C_dil = 2 * N_D + 6 * C_h)
    (hCg_def : C_g = max (C_dil * 2 ^ 22) (2 * C_tv2 * 2 ^ 28))
    (hCH_def : C_H = C_h * 2 ^ 22)
    (_hC₁_def : C₁ = Real.sqrt (12 * resN))
    (hCPhi_def : CPhi = (C₁ + 12 * (1 + C₁)) / ρ)
    (hBtot_def : B_tot = C_out +
      ((2 * Real.exp 2 * C_th) * C_vJ + ν⁻¹ * (C_th * C_out + 160 * (2 * Real.exp 2 * C_th))) +
      (ν * Cb + C_fr) * (Kc * (2 * ((2 * Real.exp 2 * C_th) * C_vJ +
        ν⁻¹ * (C_th * C_out + 160 * (2 * Real.exp 2 * C_th))) +
        ((2 / ρ) * C_dil + ν⁻¹ * ((2 / ρ) * C_dil + (9 + 12 / ρ) * C_out)))))
    (hDtot_def : D_tot = max (max (Nat.ceil D_out) (max 31 (Nat.ceil D_out + 2)))
      (max (max 31 (Nat.ceil D_out + 2) + 1) (max 22 (Nat.ceil D_out)) + max 1 (Nat.ceil D_fr_r) + 2))
    (hC_def : C = max (max (2 * Real.exp 2 * C_th) B_tot) (4 * C_pin * B_tot + 1))
    (hD_def : D = max 2 D_tot)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (Pr Pr_low Pr_fds Pr_br Pr_fr Pr_pk Pr_h Pr_v : CoupledProfile)
    {Γ Γ_low Γ_fr Φ Φ_low Φ_fds Φ_br Φ_fr :
      ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {R R_pk : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    (hPE : Pr.E = Ef) (hPμ : Pr.μ = μf) (hPF : ∀ x, Pr.F x = Ff x)
    (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    (hPE_low : Pr_low.E = Ef) (hPμ_low : Pr_low.μ = μf) (hPF_low : ∀ x, Pr_low.F x = Ff x)
    (hPE_fds : Pr_fds.E = Ef) (hPμ_fds : Pr_fds.μ = μf)
    (hPE_br : Pr_br.E = Ef) (hPμ_br : Pr_br.μ = μf) (hPF_br : ∀ x, Pr_br.F x = Ff x)
    (hPE_fr : Pr_fr.E = Ef) (hPμ_fr : Pr_fr.μ = μf) (hPF_fr : ∀ x, Pr_fr.F x = Ff x)
    (hPE_pk : Pr_pk.E = Ef) (hPμ_pk : Pr_pk.μ = μf) (hPF_pk : ∀ x, Pr_pk.F x = Ff x)
    (hPE_h : Pr_h.E = Ef) (hPμ_h : Pr_h.μ = μf) (hPF_h : ∀ x, Pr_h.F x = Ff x)
    (hPE_v : Pr_v.E = Ef) (hPμ_v : Pr_v.μ = μf) (hPF_v : ∀ x, Pr_v.F x = Ff x)
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hRd : DifferentiableOn ℂ R
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))))
    (hSph : sphere (0 : ℂ) (ρ * a) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (HΓ_low : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ_low)
    (HΦ_low : IsResolventOn (commonLin ha hν1 hν2.le Pr_low.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr_low.Vm)) Φ_low)
    (HΦ_fds : IsResolventOn (commonLin ha hν1 hν2.le Pr_fds.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr_fds.Vm)) Φ_fds)
    (HΦ_br : IsResolventOn (commonLin ha hν1 hν2.le Pr_br.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr_br.Vm)) Φ_br)
    (HΓ_fr : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ_fr)
    (HΦ_fr : IsResolventOn (commonLin ha hν1 hν2.le Pr_fr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr_fr.Vm)) Φ_fr)
    (HR_pk : IsResolventOn (coupledLin ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0))) R_pk)
    (hSs_pk : sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0)))
    (hrankS_pk : Module.finrank ℂ (LinearMap.range (rieszP R_pk (pocketZ0 a ν)
      (1 / 4 * ‖pocketZ0 a ν‖) :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1)
    (hdistS_pk : dist (lamS : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖)
    (hlamA_lt_pk : |lamA| < 2 * a * N₀ / kumG (a / 2))
    (hra_Pspk : 2 * a * N₀ / kumG (a / 2) ≤ 12 * N₀ * a ^ 2 / Ps_pk)
    (hSa_pk : sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0)))
    (hrankA_pk : Module.finrank ℂ (LinearMap.range (rieszP R_pk 0 (2 * a * N₀ / kumG (a / 2)) :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1)
    (honlyA_pk : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
      coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) w =
        μ • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      ‖μ‖ < 2 * a * N₀ / kumG (a / 2) → μ = lamA)
    (honly2_pk : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
      coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) w =
        μ • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      ‖μ‖ < ρ * a → μ = lamS ∨ μ = lamA)
    (φS_h φA_h φS_v φA_v : (ouDomain ha).prod (ouDomain ha))
    (hDir_h : DirectHyp a ν Pr_h.μ Ps_h innerC0 Cq Pr_h.E Pr_h.F ff ff')
    (hlamS_h_le1 : |lamS_h| ≤ 1)
    (hlamS_h_asymp : |lamS_h * ((1 - ν) * Ps_h / a ^ 4) + 1| ≤ 1 / 2)
    (hφS_h_eig : coupledOp ha hν1 hν2.le Pr_h.Vm Pr_h.Bm (Pr_h.Cm hν0) (Pr_h.Rm hν0) φS_h =
      (lamS_h : ℂ) • (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφS_h_norm : ‖(φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1)
    (hφS_h_star : star (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS_h)
    (hlamA_h_lt : |lamA_h| < 2 * a * N₀ / kumG (a / 2)) (hlamA_h_le1 : |lamA_h| ≤ 1)
    (hφA_h_eig : coupledOp ha hν1 hν2.le Pr_h.Vm Pr_h.Bm (Pr_h.Cm hν0) (Pr_h.Rm hν0) φA_h =
      (lamA_h : ℂ) • (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA_h_0 : ouRep ha (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (_hφA_h_star : star (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA_h)
    (hφS_h_f1 : formNormSq ha (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hφS_h_f2 : formNormSq ha (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hφA_h_f1 : formNormSq ha (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hφA_h_f2 : formNormSq ha (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hxh1_h : 1 ≤ xof Ps_h innerC0 (K_h * Real.log Ps_h))
    (hxh2_h : xof Ps_h innerC0 (K_h * Real.log Ps_h) ≤ 3 / 2)
    (hS_pt_h : ∀ x ≥ xof Ps_h innerC0 (K_h * Real.log Ps_h),
      ‖ouRepD ha (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps_h ^ (-(10 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lamS_h| + Ps_h ^ (-(10 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hA_pt_h : ∀ x ≥ xof Ps_h innerC0 (K_h * Real.log Ps_h),
      ‖ouRepD ha (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps_h ^ (-(10 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lamA_h| + Ps_h ^ (-(10 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hlamS_v_asymp : |lamS_v * ((1 - ν) * Ps_v / a ^ 4) + 1| ≤ 1 / 2)
    (hφS_v_eig : coupledOp ha hν1 hν2.le Pr_v.Vm Pr_v.Bm (Pr_v.Cm hν0) (Pr_v.Rm hν0) φS_v =
      (lamS_v : ℂ) • (φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφS_v_norm : ‖(φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1)
    (hlamA_v_lt : |lamA_v| < 2 * a * N₀ / kumG (a / 2))
    (hφA_v_eig : coupledOp ha hν1 hν2.le Pr_v.Vm Pr_v.Bm (Pr_v.Cm hν0) (Pr_v.Rm hν0) φA_v =
      (lamA_v : ℂ) • (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA_v_0 : ouRep ha (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hS_tv2 : (∫ y in (0 : ℝ)..2,
      ‖ouRepD ha (φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 y‖) ≤ C_tv2 * (a + 1) ^ 28)
    (hA_tv2 : (∫ y in (0 : ℝ)..2,
      ‖ouRepD ha (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 y‖) ≤ C_tv2 * (a + 1) ^ 28)
    (hS_tempTV : IntegrableOn (fun y => (1 + y) ^ (1 : ℝ) * gw a y * |y| *
        ‖ouRepD ha (φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), (1 + y) ^ (1 : ℝ) * gw a y * |y| *
        ‖ouRepD ha (φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖ ≤
        C_vJ * (a + 1) ^ 29 / Ps_v)
    (hA_tempTV : IntegrableOn (fun y => (1 + y) ^ (1 : ℝ) * gw a y * |y| *
        ‖ouRepD ha (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), (1 + y) ^ (1 : ℝ) * gw a y * |y| *
        ‖ouRepD ha (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖ ≤
        C_vJ * (a + 1) ^ 29 / Ps_v)
    {f0 f1 f2 : ℝ → ℝ} (hcn : ClassicalNeumann f0 f1 f2)
    {hVm_meas : Measurable (fun x => μf - Ef x)} {KV : ℝ} {hKV : 0 ≤ KV}
    {hVb : ∀ x, |μf - Ef x| ≤ KV} {μ_val : ℝ}
    (Hcom : CommonHyp ha hν1 hν2.le (fun x => μf - Ef x) hVm_meas hKV hVb μ_val
      ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν1 hν2.le hcn))
    (hPf : ‖commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha)‖ ≤ C₁)
    (hr_mass_int : IntegrableOn (fun x => ν⁻¹ * Pr.F x * gw a x) (Ioi 0))
    (hr_mass : ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x * gw a x = 2 * a * ∫ x in Ioi (0 : ℝ), gw a x)
    (hTherm : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4),
      KummerFrame.wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0 ∧
      (∀ y ∈ Icc (0 : ℝ) 2, ‖KummerFrame.physGamma a z x y‖ ≤ C_th * a ^ 2) ∧
      (∀ y : ℝ, 0 ≤ y →
        ‖KummerFrame.physGamma a z x y‖ ≤
          C_th * a ^ 2 * Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y))
    (hLowInv_raw : ∀ b ∈ lowAnnulus ρ (3 / 2), b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
      IsUnit (1 - schurOp (Pr_low.Sr hν0) Pr_low.ME (Γ_low (2 * (a : ℂ) * b)) (Φ_low (2 * (a : ℂ) * b))) ∧
      ‖Ring.inverse (1 - schurOp (Pr_low.Sr hν0) Pr_low.ME (Γ_low (2 * (a : ℂ) * b))
        (Φ_low (2 * (a : ℂ) * b)))‖ ≤ Kc * a ^ 2)
    (hBurnR_pt : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ (h : Lp ℂ 2 (ouMeasure a)) (η : ℝ),
      |η| ≤ M_use * Real.log Ps →
      ‖ouRep ha (Φ_br z ((Pr_br.Sr hν0).op h)) (xof Ps innerC0 η)‖ ≤ Cb * a * ‖h‖)
    (hFr_z : ∀ z : ℂ, ‖z‖ = ρ * a →
      ∃ (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0),
        z ∈ nonEig (ouGenLin ha) ∧ z ∈ nonEig (commonLin ha hν1 hν2.le Pr_fr.Vm) ∧
        (∀ g : Lp ℂ 2 (ouMeasure a),
          Γ_fr z (g - (Pr_fr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ_fr z g)) =
            frameB ha hz hz0 ν Pr_fr.μ (Φ_fr z g)) ∧
        (∀ h : Lp ℂ 2 (ouMeasure a),
          frameB ha hz hz0 ν Pr_fr.μ (Φ_fr z ((Pr_fr.Sr hν0).op h)) ∈ formDomain ha ∧
          ∀ x ∈ R10.obsStrip Ps M_use,
            ‖ouRep ha (frameB ha hz hz0 ν Pr_fr.μ (Φ_fr z ((Pr_fr.Sr hν0).op h))) x‖ ≤
              C_fr * a ^ D_fr_r * ‖h‖))
    (hfds_pt : ∀ z : ℂ, ‖z‖ = ρ * a →
      ∀ (g : ℝ → ℂ) (g_Lp : Lp ℂ 2 (ouMeasure a)),
        ContinuousOn g (Ici 0) → (g_Lp : ℝ → ℂ) =ᵐ[ouMeasure a] g →
        ‖g_Lp‖ ≤ C_g * a ^ (28 : ℝ) →
        (∫ x in (0 : ℝ)..2, ‖g x‖) ≤ C_g * a ^ (28 : ℝ) →
        (∀ x ≥ xof Ps innerC0 ((2 * K_h + 2) * Real.log Ps),
          ‖g x‖ ≤ C_H * a ^ (22 : ℝ) * Ps ^ (-(10 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ)) →
        ‖Φ_fds z g_Lp‖ ≤ C_out * a ^ D_out ∧
        (∀ x ∈ R10.obsStrip Ps M', ‖ouRep ha (Φ_fds z g_Lp) x‖ ≤ C_out * a ^ D_out / Ps) ∧
        (∫ x in (0 : ℝ)..2, Pr_fds.E x * ‖ouRep ha (Φ_fds z g_Lp) x‖) ≤ C_out * a ^ D_out ∧
        (∀ x ≥ 2, ‖ouRep ha (Φ_fds z g_Lp) x‖ ≤ Ps ^ (-(4 : ℝ)) * (1 + x) ^ 2))
    (hℓ_loc : ∀ (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (S : ℝ),
      U.2 ∈ formDomain ha →
      (∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → ‖ouRep ha U.2 x‖ ≤ S) →
      ‖R10.pinCLM a ω P_b w'f hPb_pos hω hωs U‖ ≤ C_pin * S / P_b) :
    ∃ φS : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS =
        (lamS : ℂ) • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
      ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1‖ ^ 2 +
        ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2‖ ^ 2 = 1 ∧
      star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS ∧
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA_h =
        (lamA : ℂ) • (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
      (∀ z : ℂ, ‖z‖ = ρ * a → ∀ x ∈ R10.obsStrip Ps M,
        (∀ y ∈ Icc (0 : ℝ) 2, ‖KummerFrame.physGamma a z x y‖ ≤ C * (a + 1) ^ D) ∧
        (∀ y : ℝ, 0 ≤ y →
          ‖KummerFrame.physGamma a z x y‖ ≤ C * (a + 1) ^ D * Ps * (1 + y) * gw a y)) ∧
      (∀ (φ : (ouDomain ha).prod (ouDomain ha)),
        ((coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ = (lamS : ℂ) •
            (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
          ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ 1) ∨
         (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ = (lamA : ℂ) •
            (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
          ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)) →
        let Dφ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
          (-dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
              (Submodule.mem_prod.mp φ.2).1⟩,
           -dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
              (Submodule.mem_prod.mp φ.2).2⟩)
        let ℓ_β := R10.pinCLM a ω P_b w'f hPb_pos hω hωs
        (∀ z ∈ sphere (0 : ℂ) (ρ * a),
          R10.pairFormDomain ha (R z Dφ) ∧
          R10.stripSup ha Ps M (R z Dφ) ≤ C * (a + 1) ^ D ∧
          (∀ x ∈ R10.obsStrip Ps M,
            ‖ouRep ha (R z Dφ).1 x‖ + ‖ouRep ha (R z Dφ).2 x‖ ≤ C * (a + 1) ^ D)) ∧
        (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
          R10.pairFormDomain ha (reducedResOp R (ρ * a) z Dφ) ∧
          R10.stripSup ha Ps M (reducedResOp R (ρ * a) z Dφ) ≤ 2 * C * (a + 1) ^ D ∧
          (∀ x ∈ R10.obsStrip Ps M,
            ‖ouRep ha (reducedResOp R (ρ * a) z Dφ).1 x‖ +
              ‖ouRep ha (reducedResOp R (ρ * a) z Dφ).2 x‖ ≤ 4 * C * (a + 1) ^ D) ∧
          ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖ ≤ C * (a + 1) ^ D / Ps ∧
          ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖ ≤ C * (a + 1) ^ D / P_b)) := by
  let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  have ha1 : 1 ≤ a := by linarith only [ha12]
  have ha1p : 1 ≤ a + 1 := by linarith only [ha12]
  have hc0_abs : |innerC0| ≤ 2 := by
    have h := innerC0_bounds; exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  -- Operator equality across profiles
  have hL_pk : coupledLin ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    coupledLin_eq_of_profile_eq' ha hν1 hν2.le hν0 (hPE_pk.trans hPE.symm)
      (hPμ_pk.trans hPμ.symm) (fun x => (hPF_pk x).trans (hPF x).symm)
  have hL_h : coupledLin ha hν1 hν2.le Pr_h.Vm Pr_h.Bm (Pr_h.Cm hν0) (Pr_h.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    coupledLin_eq_of_profile_eq' ha hν1 hν2.le hν0 (hPE_h.trans hPE.symm)
      (hPμ_h.trans hPμ.symm) (fun x => (hPF_h x).trans (hPF x).symm)
  have hL_v : coupledLin ha hν1 hν2.le Pr_v.Vm Pr_v.Bm (Pr_v.Cm hν0) (Pr_v.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    coupledLin_eq_of_profile_eq' ha hν1 hν2.le hν0 (hPE_v.trans hPE.symm)
      (hPμ_v.trans hPμ.symm) (fun x => (hPF_v x).trans (hPF x).symm)
  have hR_pk_eq : ∀ z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)),
      R_pk z = R z := fun z hz => by
    have HR_pk' : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
        (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R_pk :=
      hL_pk ▸ HR_pk
    apply ContinuousLinearMap.ext; intro g
    have h1 := HR_pk'.right z hz g
    have h2 := HR.left z hz ⟨R_pk z g, HR_pk'.mem z hz g⟩
    rw [h1] at h2; exact h2.symm
  have hSs : sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := hL_pk ▸ hSs_pk
  have hSa : sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := hL_pk ▸ hSa_pk
  have hRieszS_eq : rieszP R_pk (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) =
      rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) := by
    unfold rieszP cInt; congr 1
    exact circleIntegral.integral_congr (by positivity) fun z hz => congrArg ((1 : ℂ) • ·) (hR_pk_eq z (hSs hz))
  have hRieszA_eq : rieszP R_pk 0 (2 * a * N₀ / kumG (a / 2)) =
      rieszP R 0 (2 * a * N₀ / kumG (a / 2)) := by
    unfold rieszP cInt; congr 1
    exact circleIntegral.integral_congr (lt_of_le_of_lt (abs_nonneg lamA) hlamA_lt_pk).le
      fun z hz => congrArg ((1 : ℂ) • ·) (hR_pk_eq z (hSa hz))
  have hrankS : Module.finrank ℂ (LinearMap.range (rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 := by
    rwa [← hRieszS_eq]
  have hrankA : Module.finrank ℂ (LinearMap.range (rieszP R 0 (2 * a * N₀ / kumG (a / 2)) :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 := by
    rwa [← hRieszA_eq]
  have hφS_h_eig' : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS_h =
      (lamS_h : ℂ) • (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    change coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS_h = _
    rw [← hL_h]; exact hφS_h_eig
  have hφS_v_eig' : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS_v =
      (lamS_v : ℂ) • (φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    change coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS_v = _
    rw [← hL_v]; exact hφS_v_eig
  have hφA_h_eig' : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA_h =
      (lamA_h : ℂ) • (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    change coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA_h = _
    rw [← hL_h]; exact hφA_h_eig
  have hφA_v_eig' : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA_v =
      (lamA_v : ℂ) • (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    change coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA_v = _
    rw [← hL_v]; exact hφA_v_eig
  have hlamS_eq_of : ∀ (lam : ℝ) (P_x : ℝ) (φ : (ouDomain ha).prod (ouDomain ha)),
      (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ =
        (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      Ps ≤ P_x → P_x ≤ 2 * Ps →
      |lam * ((1 - ν) * P_x / a ^ 4) + 1| ≤ 1 / 2 → lam = lamS := by
    intro lam P_x φ hne heig hPx_lo hPx_hi hasymp
    have hPx0 : 0 < P_x := lt_of_lt_of_le hPs0 hPx_lo
    have h1ν0 : 0 < 1 - ν := by linarith only [hν2]
    have hfac_pos : 0 < (1 - ν) * P_x / a ^ 4 := by positivity
    have hlam_norm_lt : ‖(lam : ℂ)‖ < ρ * a := by
      have h1 : |lam * ((1 - ν) * P_x / a ^ 4)| ≤ 3 / 2 := by
        rw [abs_le]; constructor <;> linarith only [(abs_le.mp hasymp).1, (abs_le.mp hasymp).2]
      rw [abs_mul, abs_of_pos hfac_pos] at h1
      have hmul : |lam| * ((1 - ν) * Ps) ≤ 3 * a ^ 4 := by
        have h1' := mul_le_mul_of_nonneg_right h1 (pow_nonneg ha.le 4)
        have e : |lam| * ((1 - ν) * P_x / a ^ 4) * a ^ 4 = |lam| * ((1 - ν) * P_x) := by
          field_simp [ha.ne']
        have h2' : |lam| * ((1 - ν) * Ps) ≤ |lam| * ((1 - ν) * P_x) := by gcongr
        linarith only [h1', e, h2', pow_nonneg ha.le 4]
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hlt : 3 * a ^ 4 < ρ * a * ((1 - ν) * Ps) := by
        have := mul_lt_mul_of_pos_left hρ_gap ha
        linarith only [this, show a * (3 * a ^ 3) = 3 * a ^ 4 by ring,
          show a * (ρ * (1 - ν) * Ps) = ρ * a * ((1 - ν) * Ps) by ring]
      exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul hlt) (by positivity)
    have hdisj := honly2_pk φ (lam : ℂ) hne
      (by change coupledLin _ _ _ _ _ _ _ φ = _; rw [hL_pk]; exact heig) hlam_norm_lt
    rcases hdisj with hS | hA
    · exact Complex.ofReal_injective hS
    · exfalso
      have hlam_eq : lam = lamA := Complex.ofReal_injective hA
      have h1 : 1 / 2 ≤ |lam * ((1 - ν) * P_x / a ^ 4)| := by
        have hneg : lam * ((1 - ν) * P_x / a ^ 4) ≤ -(1 / 2) := by
          linarith only [(abs_le.mp hasymp).2]
        rw [abs_of_neg (by linarith only [hneg])]; linarith only [hneg]
      rw [abs_mul, abs_of_pos hfac_pos] at h1
      have hlo_lam : a ^ 4 / (4 * (1 - ν) * Ps) ≤ |lam| := by
        have h1' : a ^ 4 / (2 * (1 - ν) * P_x) ≤ |lam| := by
          rw [div_le_iff₀ (by positivity)]
          have h2' := mul_le_mul_of_nonneg_right h1 (pow_nonneg ha.le 4)
          have e : |lam| * ((1 - ν) * P_x / a ^ 4) * a ^ 4 = |lam| * ((1 - ν) * P_x) := by
            field_simp [ha.ne']
          linarith only [h2', e]
        have hcmp : a ^ 4 / (4 * (1 - ν) * Ps) ≤ a ^ 4 / (2 * (1 - ν) * P_x) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hPx_hi, h1ν0])
        exact hcmp.trans h1'
      have hhi_lam : |lam| < 48 * N₀ * a ^ 2 / Ps := by
        have h1' : |lam| < 12 * N₀ * a ^ 2 / Ps_pk := by
          rw [hlam_eq]; exact lt_of_lt_of_le hlamA_lt_pk hra_Pspk
        have h2' : 12 * N₀ * a ^ 2 / Ps_pk ≤ 48 * N₀ * a ^ 2 / Ps := by
          have hN0_nn : 0 ≤ N₀ := by linarith only [hN₀, four_le_pocketN0]
          have : 12 * N₀ * a ^ 2 / Ps_pk ≤ 12 * N₀ * a ^ 2 / (Ps / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hPspk_lo
          have e : 12 * N₀ * a ^ 2 / (Ps / 4) = 48 * N₀ * a ^ 2 / Ps := by field_simp [hPs0.ne']; ring
          linarith only [this, e]
        exact lt_of_lt_of_le h1' h2'
      have hcontra : a ^ 4 / (4 * (1 - ν) * Ps) < 48 * N₀ * a ^ 2 / Ps := lt_of_le_of_lt hlo_lam hhi_lam
      have hcontra2 : a ^ 4 / (4 * (1 - ν)) < 48 * N₀ * a ^ 2 := by
        have := mul_lt_mul_of_pos_right hcontra hPs0
        have e1 : a ^ 4 / (4 * (1 - ν) * Ps) * Ps = a ^ 4 / (4 * (1 - ν)) := by
          field_simp [hPs0.ne', h1ν0.ne']
        have e2 : 48 * N₀ * a ^ 2 / Ps * Ps = 48 * N₀ * a ^ 2 := by field_simp [hPs0.ne']
        linarith only [this, e1, e2]
      linarith only [hcontra2, hN0_gap]
  have hφS_h_ne : (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_h_norm; norm_num at hφS_h_norm
  have hφS_v_ne : (φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_v_norm; norm_num at hφS_v_norm
  have hφA_h_ne : (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 := by
    intro h0
    have h1 : (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 = 0 := congrArg Prod.fst h0
    have hrep0 : ouRep ha (0 : Lp ℂ 2 (ouMeasure a)) 0 = 0 := by
      have h := ouRep_smul_of_mem ha (0 : ℂ)
        (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩)
        (by rw [zero_smul]; exact mem_formDomain_of_ouDomain ha ⟨0, (ouDomain ha).zero_mem⟩) le_rfl
      rw [zero_smul, zero_mul] at h; exact h
    rw [h1, hrep0] at hφA_h_0; norm_num at hφA_h_0
  have hφA_v_ne : (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 := by
    intro h0
    have h1 : (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 = 0 := congrArg Prod.fst h0
    have hrep0 : ouRep ha (0 : Lp ℂ 2 (ouMeasure a)) 0 = 0 := by
      have h := ouRep_smul_of_mem ha (0 : ℂ)
        (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩)
        (by rw [zero_smul]; exact mem_formDomain_of_ouDomain ha ⟨0, (ouDomain ha).zero_mem⟩) le_rfl
      rw [zero_smul, zero_mul] at h; exact h
    rw [h1, hrep0] at hφA_v_0; norm_num at hφA_v_0
  have hlamS_h_eq : lamS_h = lamS :=
    hlamS_eq_of lamS_h Ps_h φS_h hφS_h_ne hφS_h_eig' hPsh_sand.1 hPsh_sand.2 hlamS_h_asymp
  have hlamS_v_eq : lamS_v = lamS :=
    hlamS_eq_of lamS_v Ps_v φS_v hφS_v_ne hφS_v_eig' hPsv_sand.1 hPsv_sand.2 hlamS_v_asymp
  have hlamA_h_eq : lamA_h = lamA := Complex.ofReal_injective <|
    honlyA_pk φA_h (lamA_h : ℂ) hφA_h_ne
      (by change coupledLin _ _ _ _ _ _ _ φA_h = _; rw [hL_pk]; exact hφA_h_eig')
      (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hlamA_v_eq : lamA_v = lamA := Complex.ofReal_injective <|
    honlyA_pk φA_v (lamA_v : ℂ) hφA_v_ne
      (by change coupledLin _ _ _ _ _ _ _ φA_v = _; rw [hL_pk]; exact hφA_v_eig')
      (by rwa [Complex.norm_real, Real.norm_eq_abs])
  rw [hlamS_h_eq] at hφS_h_eig'
  rw [hlamS_v_eq] at hφS_v_eig'
  rw [hlamA_h_eq] at hφA_h_eig'
  rw [hlamA_v_eq] at hφA_v_eig'
  have hRieszS_fix : ∀ (φ : (ouDomain ha).prod (ouDomain ha)),
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ =
        (lamS : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
        (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
        (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := fun φ hφ =>
    rieszP_eigen_in HR (by positivity) hSs (hRd.continuousOn.mono hSs) φ hφ hdistS_pk
  have hRieszA_fix : ∀ (φ : (ouDomain ha).prod (ouDomain ha)),
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ =
        (lamA : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      rieszP R 0 (2 * a * N₀ / kumG (a / 2))
        (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
        (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := fun φ hφ =>
    rieszP_eigen_in HR (lt_of_le_of_lt (abs_nonneg lamA) hlamA_lt_pk).le hSa (hRd.continuousOn.mono hSa) φ hφ
      (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt_pk)
  have halign_S : ∀ (φ : (ouDomain ha).prod (ouDomain ha)),
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ =
        (lamS : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      ∃ c : ℂ, (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
        c • (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
        ‖c‖ = ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ := by
    intro φ hφ
    let WS := LinearMap.range (rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) : H₀ →ₗ[ℂ] H₀)
    have hmem0 : (φS_h : H₀) ∈ WS := ⟨(φS_h : H₀), hRieszS_fix φS_h hφS_h_eig'⟩
    have hmem : (φ : H₀) ∈ WS := ⟨(φ : H₀), hRieszS_fix φ hφ⟩
    have hne_sub : (⟨(φS_h : H₀), hmem0⟩ : WS) ≠ 0 := fun h0 => hφS_h_ne (congrArg Subtype.val h0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨(φS_h : H₀), hmem0⟩ : WS) hne_sub).mp hrankS ⟨(φ : H₀), hmem⟩
    have hce : (φ : H₀) = c • (φS_h : H₀) := (congrArg Subtype.val hc).symm
    refine ⟨c, hce, ?_⟩
    rw [hce, norm_smul, hφS_h_norm, mul_one]
  have halign_A : ∀ (φ : (ouDomain ha).prod (ouDomain ha)),
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ =
        (lamA : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1 →
      (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
        (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    intro φ hφ h0
    let WA := LinearMap.range (rieszP R 0 (2 * a * N₀ / kumG (a / 2)) : H₀ →ₗ[ℂ] H₀)
    have hmem0 : (φA_h : H₀) ∈ WA := ⟨(φA_h : H₀), hRieszA_fix φA_h hφA_h_eig'⟩
    have hmem : (φ : H₀) ∈ WA := ⟨(φ : H₀), hRieszA_fix φ hφ⟩
    have hne_sub : (⟨(φA_h : H₀), hmem0⟩ : WA) ≠ 0 := fun h0 => hφA_h_ne (congrArg Subtype.val h0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨(φA_h : H₀), hmem0⟩ : WA) hne_sub).mp hrankA ⟨(φ : H₀), hmem⟩
    have hce : (φ : H₀) = c • (φA_h : H₀) := (congrArg Subtype.val hc).symm
    have h1 : (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 =
        c • (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 := congrArg Prod.fst hce
    have hc1 : c = 1 := by
      have hrep := ouRep_smul_of_mem ha c
        (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp φA_h.2).1⟩)
        (by rw [← h1]; exact mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩) le_rfl
      rw [← h1, h0, hφA_h_0, mul_one] at hrep; exact hrep.symm
    rw [hce, hc1, one_smul]
  obtain ⟨cS_v, hcS_v_eq, hcS_v_norm⟩ := halign_S φS_v hφS_v_eig'
  rw [hφS_v_norm] at hcS_v_norm
  have hφA_v_eq : (φA_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (φA_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := halign_A φA_v hφA_v_eig' hφA_v_0
  have hrepD_S_eq : ∀ x ≥ 0,
      ‖ouRepD ha (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ =
        ‖ouRepD ha (φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ∧
      ‖ouRepD ha (φS_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ =
        ‖ouRepD ha (φS_v : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ := by
    have hcomp : ∀ (u v : ouDomain ha), (v : Lp ℂ 2 (ouMeasure a)) = cS_v • (u : Lp ℂ 2 (ouMeasure a)) →
        ∀ x ≥ 0, ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x‖ = ‖ouRepD ha (v : Lp ℂ 2 (ouMeasure a)) x‖ := by
      intro u v huv x hx
      rcases eq_or_lt_of_le hx with rfl | hxp
      · rw [(ouRep_domain ha u).2.1, (ouRep_domain ha v).2.1]
      · have h1 := (ouRep_domain ha u).2.2.1 x hxp
        have h2 := (ouRep_domain ha v).2.2.1 x hxp
        have heq_ev : (fun t => ouRep ha (v : Lp ℂ 2 (ouMeasure a)) t) =ᶠ[𝓝 x]
            fun t => cS_v * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t := by
          filter_upwards [Ioi_mem_nhds hxp] with t ht
          rw [huv]; exact ouRep_smul_of_mem ha cS_v (mem_formDomain_of_ouDomain ha u)
            (huv ▸ mem_formDomain_of_ouDomain ha v) (le_of_lt ht)
        have hsc : HasDerivAt (fun t => ouRep ha (v : Lp ℂ 2 (ouMeasure a)) t)
            (cS_v * ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x) x :=
          (h1.const_mul cS_v).congr_of_eventuallyEq heq_ev
        have heq := h2.unique hsc
        rw [heq, norm_mul, hcS_v_norm, one_mul]
    intro x hx
    exact ⟨hcomp ⟨_, (Submodule.mem_prod.mp φS_h.2).1⟩ ⟨_, (Submodule.mem_prod.mp φS_v.2).1⟩
        (congrArg Prod.fst hcS_v_eq) x hx,
      hcomp ⟨_, (Submodule.mem_prod.mp φS_h.2).2⟩ ⟨_, (Submodule.mem_prod.mp φS_v.2).2⟩
        (congrArg Prod.snd hcS_v_eq) x hx⟩
  -- Shared hypotheses for `driftsourcev4_circle_and_reduced_at`
  have hStrip_sub : R10.obsStrip Ps M' ⊆ Icc (3 / 4 : ℝ) (5 / 4) := by
    intro x hx
    obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
    have hdiff : |(η - innerC0) / Ps| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hPs0, div_le_iff₀ hPs0]
      have h1 : |η - innerC0| ≤ |η| + |innerC0| := abs_sub η innerC0
      linarith only [h1, hη, hc0_abs, hM'_Ps4]
    have h := abs_le.mp hdiff
    unfold xof; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hGauss : ∀ x ∈ R10.obsStrip Ps M', Real.exp (a * x ^ 2 / 2) ≤ 2 * Real.exp 2 * Ps := by
    intro x hx
    obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
    have hg := gauss_window_le ha400 hPs0 (hPb_eq ▸ hPstar_le) hc0_abs hη hwin_ok
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hg 2
    have h1 : Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ^ 2 = Real.exp (a * xof Ps innerC0 η ^ 2 / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : (Real.exp 1 * Real.sqrt (2 * Ps) / Real.sqrt (Real.sqrt a)) ^ 2 =
        2 * Real.exp 2 * Ps / Real.sqrt a := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Real.sqrt_nonneg a),
        show Real.exp 1 ^ 2 = Real.exp 2 by rw [sq, ← Real.exp_add]; norm_num]
      ring
    rw [h1, h2] at hsq
    have hsqa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    exact hsq.trans (div_le_self (by positivity) hsqa)
  have hE_hot : ∀ y ≥ (2 : ℝ), Pr.E y ≤ 80 * Ps ^ 2 / (1 + y) ^ 2 := fun y hy => by
    have h1 := (hDir_h.hH3ii y hy).2
    rw [hPE_h, ← hPE] at h1
    have h2 : Ps_h ^ 2 ≤ 4 * Ps ^ 2 := by
      have := pow_le_pow_left₀ hPsh0.le hPsh_sand.2 2
      linarith only [this, show (2 * Ps) ^ 2 = 4 * Ps ^ 2 by ring]
    calc Pr.E y ≤ 20 * Ps_h ^ 2 / (1 + y) ^ 2 := h1
      _ ≤ 20 * (4 * Ps ^ 2) / (1 + y) ^ 2 := by gcongr
      _ = 80 * Ps ^ 2 / (1 + y) ^ 2 := by ring
  have hr_out : ∀ x : ℝ, 0 < x → x ∉ R10.obsStrip Ps M' → ν⁻¹ * Pr.F x ≤ 1 := fun x hx0 hxout => by
    have h1 : Pr.F x = Pr_h.F x := by rw [hPF, hPF_h]
    rw [h1]
    exact reaction_le_one_outside_strip hν1 hPs0 hPsh_sand.1 hPsh_sand.2 hM'500 hCq0 hDir_h
      ⟨hCq_97.trans (pow_le_pow_left₀ hPs0.le hPsh_sand.1 97),
        h23e.trans (pow_le_pow_left₀ hPs0.le hPsh_sand.1 2),
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hPsh_sand.1]))
          (by norm_num)).trans hexp50⟩ hx0 hxout
  have hΦ_sph : ∀ z : ℂ, ‖z‖ = ρ * a →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧ ‖Φ z‖ ≤ CPhi / a := by
    intro z hzn
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hzn]; positivity)
    have hzs : ‖z‖ ≤ a / 32 := by rw [hzn]; nlinarith only [hρ1, ha]
    have hz16 : -(a / 16) ≤ z.re := by
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hzs)).1; linarith only [this, ha]
    have hVm : Pr.Vm.f = fun x => μf - Ef x :=
      funext fun x => by show Pr.μ - Pr.E x = _; rw [hPE, hPμ]
    have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
      mem_nonEig_commonLin ha hν1 hν2.le Hcom Pr.Vm hVm hz16 hz0
    refine ⟨hzΦ, ?_⟩
    have hr' : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
        commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha)‖ ≤ 1 + C₁ :=
      (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf)
    have h1 := fuel_opNorm_le Hcom Pr.Vm hVm HΦ hzΦ hz0 hz16
    have h2 : (‖commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha)‖ +
        12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
          commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha)‖) / ‖z‖ ≤ CPhi / a := by
      rw [hzn]
      calc _ ≤ (C₁ + 12 * (1 + C₁)) / (ρ * a) :=
            div_le_div_of_nonneg_right (add_le_add hPf (mul_le_mul_of_nonneg_left hr' (by norm_num)))
              (by positivity)
        _ = CPhi / a := by rw [hCPhi_def]; field_simp [hρ0.ne', ha.ne']
    exact h1.trans h2
  have hΦ_low_eq := BurnRows.fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le
    (hPE_low.trans hPE.symm) (hPμ_low.trans hPμ.symm) HΦ_low HΦ
  have hΦ_fds_eq := BurnRows.fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le
    (hPE_fds.trans hPE.symm) (hPμ_fds.trans hPμ.symm) HΦ_fds HΦ
  have hΦ_br_eq := BurnRows.fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le
    (hPE_br.trans hPE.symm) (hPμ_br.trans hPμ.symm) HΦ_br HΦ
  have hΦ_fr_eq := BurnRows.fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le
    (hPE_fr.trans hPE.symm) (hPμ_fr.trans hPμ.symm) HΦ_fr HΦ
  have hLowInv : ∀ z : ℂ, ‖z‖ = ρ * a →
      IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ Kc * a ^ 2 := by
    intro z hzn
    set b : ℂ := z / (2 * (a : ℂ))
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have h2ab : 2 * (a : ℂ) * b = z := by dsimp only [b]; field_simp [haC]
    have hbn : ‖b‖ = ρ / 2 := by
      dsimp only [b]; rw [norm_div, hzn, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; field_simp [ha.ne']
    have hb_ann : b ∈ lowAnnulus ρ (3 / 2) := by
      have hre := (abs_le.mp (hbn ▸ Complex.abs_re_le_norm b)).1
      exact ⟨by linarith only [hre, hρ1], by rw [hbn]; linarith only [hρ0], by rw [hbn]; linarith only [hρ1]⟩
    have hb_out : b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) := by
      rintro (h1 | h2)
      · rw [mem_ball, dist_eq_norm] at h1
        have h1a := norm_sub_norm_le (1 : ℂ) b
        rw [norm_one, hbn, norm_sub_rev] at h1a; linarith only [h1, h1a, hρ1]
      · rw [mem_ball, dist_eq_norm] at h2
        have h2a := norm_sub_norm_le (1 / 2 : ℂ) b
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hbn, norm_sub_rev] at h2a; linarith only [h2, h2a, hρ1]
    obtain ⟨hu, hinv⟩ := hLowInv_raw b hb_ann hb_out
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hzn]; positivity)
    have hz8 : -(a / 8) ≤ z.re := by
      have hzs : ‖z‖ ≤ a / 32 := by rw [hzn]; nlinarith only [hρ1, ha]
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hzs)).1
      linarith only [this, ha]
    have hΓeq : Γ_low z = Γ z := by
      rw [(BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ_low hz8 hz0).2,
        (BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ hz8 hz0).2]
    have hΦeq : Φ_low z = Φ z := hΦ_low_eq.2 z (hΦ_low_eq.1.symm ▸ (hΦ_sph z hzn).1)
    have hME_eq : (Pr_low.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.ME.op :=
      BurnRows.mult_op_eq_of_eq Pr_low.ME Pr.ME fun x => by show Pr_low.E x = Pr.E x; rw [hPE_low, hPE]
    have hSr_eq : ((Pr_low.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr.Sr hν0).op :=
      BurnRows.mult_op_eq_of_eq (Pr_low.Sr hν0) (Pr.Sr hν0) fun x => by
        show Real.sqrt (ν⁻¹ * Pr_low.F x) = Real.sqrt (ν⁻¹ * Pr.F x); rw [hPF_low, hPF]
    have hSeq : schurOp (Pr_low.Sr hν0) Pr_low.ME (Γ_low (2 * (a : ℂ) * b)) (Φ_low (2 * (a : ℂ) * b)) =
        schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
      rw [h2ab, hΓeq, hΦeq]; exact ContinuousLinearMap.ext fun u => by simp only [schurOp_apply, hSr_eq, hME_eq]
    rw [hSeq] at hu hinv
    exact ⟨hu, hinv⟩
  have hBurnPhi : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) x‖ ≤ Cb * a * ‖h‖ := by
    intro z hzn h x hx
    obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
    have h1 := hBurnR_pt z hzn h η hη
    have hΦeq : Φ_br z = Φ z := hΦ_br_eq.2 z (hΦ_br_eq.1.symm ▸ (hΦ_sph z hzn).1)
    have hSr_eq : ((Pr_br.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr.Sr hν0).op :=
      BurnRows.mult_op_eq_of_eq (Pr_br.Sr hν0) (Pr.Sr hν0) fun y => by
        show Real.sqrt (ν⁻¹ * Pr_br.F y) = Real.sqrt (ν⁻¹ * Pr.F y); rw [hPF_br, hPF]
    rwa [hΦeq, hSr_eq] at h1
  have hBurnFrame : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ h : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a)).comp (Φ z)) ((Pr.Sr hν0).op h)) x‖ ≤
        C_fr * a ^ D_fr_r * ‖h‖ := by
    intro z hzn h x hx
    obtain ⟨hz, hz0, _, hzΦ', hfac, hSr_loc⟩ := hFr_z z hzn
    have hΓz : Γ_fr z = Γ z := by
      rw [(BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ_fr hz hz0).2,
        (BurnRows.freeResolvent_eq_of_isResolventOn ha HΓ hz hz0).2]
    have hΦz : Φ_fr z = Φ z := hΦ_fr_eq.2 z hzΦ'
    have hME_eq : (Pr_fr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.ME.op :=
      BurnRows.mult_op_eq_of_eq Pr_fr.ME Pr.ME fun y => by show Pr_fr.E y = Pr.E y; rw [hPE_fr, hPE]
    have hSr_eq : ((Pr_fr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr.Sr hν0).op :=
      BurnRows.mult_op_eq_of_eq (Pr_fr.Sr hν0) (Pr.Sr hν0) fun y => by
        show Real.sqrt (ν⁻¹ * Pr_fr.F y) = Real.sqrt (ν⁻¹ * Pr.F y); rw [hPF_fr, hPF]
    have hEq : (Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a)).comp (Φ z)) ((Pr.Sr hν0).op h) =
        frameB ha hz hz0 ν Pr_fr.μ (Φ_fr z ((Pr_fr.Sr hν0).op h)) := by
      rw [← hΓz, ← hΦz, ← hME_eq, ← hSr_eq]; exact hfac ((Pr_fr.Sr hν0).op h)
    rw [hEq]
    exact (hSr_loc h).2 x hx
  have hPsh_m1 : Ps_h ^ (-(10 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hPs1.trans hPsh_sand.1) (by norm_num)
  have hPsh_m10 : Ps_h ^ (-(10 : ℝ)) ≤ Ps ^ (-(10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hPs0 hPsh_sand.1 (by norm_num)
  have hx_cut_le : xof Ps_h innerC0 (K_h * Real.log Ps_h) ≤
      xof Ps innerC0 ((2 * K_h + 2) * Real.log Ps) := by
    unfold xof
    have hlog_h : Real.log Ps_h ≤ 2 * Real.log Ps := by
      have h1 := Real.log_le_log hPsh0 hPsh_sand.2
      rw [Real.log_mul (by norm_num) hPs0.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
      linarith only [h1, h2, hlogPs1]
    have hnum_nn : 0 ≤ K_h * Real.log Ps_h - innerC0 := by
      have hlog_h1 : 1 ≤ Real.log Ps_h := hlogPs1.trans (Real.log_le_log hPs0 hPsh_sand.1)
      have hc := innerC0_bounds
      nlinarith only [hKh20, hlog_h1, hc.2]
    have h1 : (K_h * Real.log Ps_h - innerC0) / Ps_h ≤ (K_h * Real.log Ps_h - innerC0) / Ps :=
      div_le_div_of_nonneg_left hnum_nn hPs0 hPsh_sand.1
    have h2 : (K_h * Real.log Ps_h - innerC0) / Ps ≤ ((2 * K_h + 2) * Real.log Ps - innerC0) / Ps := by
      refine div_le_div_of_nonneg_right ?_ hPs0.le
      nlinarith only [hKh20, hlog_h, hlogPs1]
    linarith only [h1, h2]
  have hrun_mode : ∀ (φ : (ouDomain ha).prod (ouDomain ha)) (lam : ℝ),
      |lam| ≤ 1 →
      formNormSq ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 →
      formNormSq ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2 →
      (∀ x ≥ xof Ps_h innerC0 (K_h * Real.log Ps_h),
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
          C_h * (a + 1) ^ 22 * Ps_h ^ (-(10 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
          C_h * (a + 1) ^ 22 * (|lam| + Ps_h ^ (-(10 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      (∫ y in (0 : ℝ)..2, ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 y‖) ≤
        C_tv2 * (a + 1) ^ 28 →
      IntegrableOn (fun y => (1 + y) ^ (1 : ℝ) * gw a y * |y| *
          ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖) (Ioi 0) →
      (∫ y in Ioi (0 : ℝ), (1 + y) ^ (1 : ℝ) * gw a y * |y| *
          ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y‖) ≤
        C_vJ * (a + 1) ^ 29 / Ps →
      let g_pos := (dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
          (Submodule.mem_prod.mp φ.2).1⟩,
        dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
          (Submodule.mem_prod.mp φ.2).2⟩)
      (∀ z ∈ sphere (0 : ℂ) (ρ * a),
        R10.pairFormDomain ha (R z g_pos) ∧
        (∀ x ∈ R10.obsStrip Ps M_use, ‖ouRep ha (R z g_pos).1 x‖ + ‖ouRep ha (R z g_pos).2 x‖ ≤
          B_tot * (a + 1) ^ D_tot)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
        R10.pairFormDomain ha (reducedResOp R (ρ * a) z g_pos) ∧
        (∀ x ∈ R10.obsStrip Ps M_use,
          ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).1 x‖ ≤ 2 * (B_tot * (a + 1) ^ D_tot) ∧
          ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).2 x‖ ≤ 2 * (B_tot * (a + 1) ^ D_tot))) := by
    intro φ lam hlam1 hf1 hf2 hpt htv2 hT_int hT_bd g_pos
    have hp17 : (a + 1) ^ 17 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ ha1p (by norm_num)
    have hDil_bd : ‖g_pos‖ ≤ C_dil * (a + 1) ^ 22 := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · have h1 := CentralSp.dilation_norm_comp_at ha ha1 (by positivity) (by positivity)
          ⟨(φ : H₀).1, (Submodule.mem_prod.mp φ.2).1⟩ hf1 fun x hx =>
            (hpt x (by linarith only [hxh2_h, hx])).1.trans
              (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hPsh_m1)
                (Real.rpow_nonneg (by linarith only [hx]) _))
        have h2 := mul_le_mul_of_nonneg_left hp17 (by linarith only [hND0] : 0 ≤ 2 * N_D)
        have h3 : 0 ≤ 3 * C_h * (a + 1) ^ 22 := by positivity
        rw [hCdil_def]; linarith only [h1, h2, h3]
      · have h1 := CentralSp.dilation_norm_comp_at
          (F := N_D * (a + 1) ^ 17) (D_h := 2 * C_h * (a + 1) ^ 22) ha ha1
          (by positivity) (by positivity) ⟨(φ : H₀).2, (Submodule.mem_prod.mp φ.2).2⟩ hf2
          fun x hx => (hpt x (by linarith only [hxh2_h, hx])).2.trans
            (mul_le_mul_of_nonneg_right
              (calc C_h * (a + 1) ^ 22 * (|lam| + Ps_h ^ (-(10 : ℝ)))
                  ≤ C_h * (a + 1) ^ 22 * 2 := mul_le_mul_of_nonneg_left (by linarith only [hlam1, hPsh_m1]) (by positivity)
                _ = 2 * C_h * (a + 1) ^ 22 := by ring)
              (Real.rpow_nonneg (by linarith only [hx]) _))
        have h2 := mul_le_mul_of_nonneg_left hp17 (by linarith only [hND0] : 0 ≤ 2 * N_D)
        rw [hCdil_def]; linarith only [h1, h2]
    have hFuel_out : ∀ z : ℂ, ‖z‖ = ρ * a →
        let Y := Φ z g_pos.1
        ‖Y‖ ≤ C_out * a ^ D_out ∧
        (∀ x ∈ R10.obsStrip Ps M', ‖ouRep ha Y x‖ ≤ C_out * a ^ D_out / Ps) ∧
        (∫ y in (0 : ℝ)..2, Pr.E y * ‖ouRep ha Y y‖) ≤ C_out * a ^ D_out ∧
        (∀ y ≥ (2 : ℝ), ‖ouRep ha Y y‖ ≤ Ps ^ (-(4 : ℝ)) * (1 + y) ^ 2) := by
      intro z hzn
      have hΦeq : Φ_fds z = Φ z := hΦ_fds_eq.2 z (hΦ_fds_eq.1.symm ▸ (hΦ_sph z hzn).1)
      have hgu_cont : ContinuousOn (fun y : ℝ => (y : ℂ) * ouRepD ha (φ : H₀).1 y) (Ici 0) :=
        (Complex.continuous_ofReal.continuousOn).mul
          (ouRep_domain ha ⟨(φ : H₀).1, (Submodule.mem_prod.mp φ.2).1⟩).1
      have ha1_2a : a + 1 ≤ 2 * a := by linarith only [ha1]
      have hgu_L2 : ‖g_pos.1‖ ≤ C_g * a ^ (28 : ℝ) := by
        have h1 : (a + 1) ^ 22 ≤ 2 ^ 22 * a ^ 22 := by
          have := pow_le_pow_left₀ (by positivity) ha1_2a 22; rwa [mul_pow] at this
        have h2 : a ^ 22 ≤ a ^ (28 : ℝ) := by
          rw [← Real.rpow_natCast a 22]
          exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
        calc ‖g_pos.1‖ ≤ C_dil * (a + 1) ^ 22 := (norm_fst_le g_pos).trans hDil_bd
          _ ≤ C_dil * (2 ^ 22 * a ^ 22) := mul_le_mul_of_nonneg_left h1 hCdil0
          _ = (C_dil * 2 ^ 22) * a ^ 22 := by ring
          _ ≤ C_g * a ^ (28 : ℝ) := mul_le_mul (hCg_def ▸ le_max_left _ _) h2 (by positivity) hCg0
      have hgu_L1 : (∫ y in (0 : ℝ)..2, ‖(y : ℂ) * ouRepD ha (φ : H₀).1 y‖) ≤ C_g * a ^ (28 : ℝ) := by
        have hc1 : ContinuousOn (fun y => ‖ouRepD ha (φ : H₀).1 y‖) (Icc 0 2) :=
          ((ouRep_domain ha ⟨(φ : H₀).1, (Submodule.mem_prod.mp φ.2).1⟩).1.mono Icc_subset_Ici_self).norm
        have h1 : ∫ y in (0 : ℝ)..2, ‖(y : ℂ) * ouRepD ha (φ : H₀).1 y‖ ≤
            ∫ y in (0 : ℝ)..2, 2 * ‖ouRepD ha (φ : H₀).1 y‖ := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((hgu_cont.mono Icc_subset_Ici_self).norm.intervalIntegrable_of_Icc (by norm_num))
            ((continuousOn_const.mul hc1).intervalIntegrable_of_Icc (by norm_num)) fun y hy => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]
          exact mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _)
        rw [intervalIntegral.integral_const_mul] at h1
        have h2 : (a + 1) ^ 28 ≤ 2 ^ 28 * a ^ 28 := by
          have := pow_le_pow_left₀ (by positivity) ha1_2a 28; rwa [mul_pow] at this
        have h3 : a ^ 28 = a ^ (28 : ℝ) := (Real.rpow_natCast a 28).symm
        calc ∫ y in (0 : ℝ)..2, ‖(y : ℂ) * ouRepD ha (φ : H₀).1 y‖
            ≤ 2 * (C_tv2 * (a + 1) ^ 28) := h1.trans (mul_le_mul_of_nonneg_left htv2 (by norm_num))
          _ ≤ 2 * (C_tv2 * (2 ^ 28 * a ^ 28)) := by gcongr
          _ = (2 * C_tv2 * 2 ^ 28) * a ^ (28 : ℝ) := by rw [h3]; ring
          _ ≤ C_g * a ^ (28 : ℝ) := mul_le_mul_of_nonneg_right (hCg_def ▸ le_max_right _ _) (by positivity)
      have hgu_hot : ∀ y ≥ xof Ps innerC0 ((2 * K_h + 2) * Real.log Ps),
          ‖(y : ℂ) * ouRepD ha (φ : H₀).1 y‖ ≤ C_H * a ^ (22 : ℝ) * Ps ^ (-(10 : ℝ)) * (1 + y) ^ (1 / 2 : ℝ) := by
        intro y hy
        have hy_h : xof Ps_h innerC0 (K_h * Real.log Ps_h) ≤ y := hx_cut_le.trans hy
        have hy0 : 0 ≤ y := by linarith only [hxh1_h, hy_h]
        have h1y_pos : 0 < 1 + y := by linarith only [hy0]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
        have h1 := (hpt y hy_h).1
        have h2 : y * (1 + y) ^ (-(1 / 2 : ℝ)) ≤ (1 + y) ^ (1 / 2 : ℝ) := by
          have hle : y ≤ 1 + y := by linarith only
          have e : (1 + y) * (1 + y) ^ (-(1 / 2 : ℝ)) = (1 + y) ^ (1 / 2 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one (1 + y)]
            rw [← Real.rpow_add h1y_pos]; norm_num
          calc y * (1 + y) ^ (-(1 / 2 : ℝ)) ≤ (1 + y) * (1 + y) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg h1y_pos.le _)
            _ = (1 + y) ^ (1 / 2 : ℝ) := e
        have h3 : (a + 1) ^ 22 ≤ 2 ^ 22 * a ^ (22 : ℝ) := by
          rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have := pow_le_pow_left₀ (by positivity) ha1_2a 22; rwa [mul_pow] at this
        calc y * ‖ouRepD ha (φ : H₀).1 y‖
            ≤ y * (C_h * (a + 1) ^ 22 * Ps_h ^ (-(10 : ℝ)) * (1 + y) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hy0
          _ = (C_h * (a + 1) ^ 22 * Ps_h ^ (-(10 : ℝ))) * (y * (1 + y) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ (C_h * (2 ^ 22 * a ^ (22 : ℝ)) * Ps ^ (-(10 : ℝ))) * (1 + y) ^ (1 / 2 : ℝ) := by gcongr
          _ = C_H * a ^ (22 : ℝ) * Ps ^ (-(10 : ℝ)) * (1 + y) ^ (1 / 2 : ℝ) := by rw [hCH_def]; ring
      obtain ⟨r1, r2, r3, r4⟩ := hfds_pt z hzn _ g_pos.1 hgu_cont (dilOp_ae ha _) hgu_L2 hgu_L1 hgu_hot
      rw [hΦeq] at r1 r2 r3 r4
      rw [hPE_fds, ← hPE] at r3
      exact ⟨r1, r2, r3, r4⟩
    obtain ⟨hc_all, hr_all⟩ := driftsourcev4_circle_and_reduced_at ha ha12 hν1 hν2 hν0 hρ0 hρ1
      hPs0 hPs1 hMM' hCth0 hCvJ0 hCdil0 hCout0 hDout0 hKc0 hCb0 hCfr0 hDfr0 hCPhi0
      Pr hPμ0 hPμ1 HΓ HΦ HR hRd hSph hStrip_sub hGauss hE_hot
      hr_out hr_mass_int hr_mass hTherm hΦ_sph hLowInv hBurnPhi hBurnFrame
      φ hDil_bd hT_int hT_bd hFuel_out
    rw [← hBtot_def, ← hDtot_def] at hc_all hr_all
    refine ⟨fun z hz => ⟨(hc_all z hz).1, (hc_all z hz).2.2.1⟩, fun z hz => ?_⟩
    obtain ⟨hdom, hsup, -, -, -, -⟩ := hr_all z hz
    refine ⟨hdom, fun x hx => ?_⟩
    have h1 : ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).1 x‖ ≤ 2 * (B_tot * (a + 1) ^ D_tot) := by
      have := R10.norm_ouRep_fst_le_stripSup hPs0 hdom hx; linarith only [this, hsup]
    have h2 : ‖ouRep ha (reducedResOp R (ρ * a) z g_pos).2 x‖ ≤ 2 * (B_tot * (a + 1) ^ D_tot) := by
      have := R10.norm_ouRep_snd_le_stripSup hPs0 hdom hx; linarith only [this, hsup]
    exact ⟨h1, h2⟩
  have hS_tv2_h : (∫ y in (0 : ℝ)..2, ‖ouRepD ha (φS_h : H₀).1 y‖) ≤ C_tv2 * (a + 1) ^ 28 := by
    have hcongr : ∫ y in (0 : ℝ)..2, ‖ouRepD ha (φS_h : H₀).1 y‖ =
        ∫ y in (0 : ℝ)..2, ‖ouRepD ha (φS_v : H₀).1 y‖ :=
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le (by norm_num)] at hy; exact (hrepD_S_eq y hy.1).1
    rw [hcongr]; exact hS_tv2
  have hS_tempTV_h_int : IntegrableOn (fun y => (1 + y) ^ (1 : ℝ) * gw a y * |y| *
      ‖ouRepD ha (φS_h : H₀).2 y‖) (Ioi 0) :=
    hS_tempTV.1.congr_fun (fun y hy => by rw [(hrepD_S_eq y (mem_Ioi.mp hy).le).2]) measurableSet_Ioi
  have hS_tempTV_h_bd : (∫ y in Ioi (0 : ℝ), (1 + y) ^ (1 : ℝ) * gw a y * |y| *
      ‖ouRepD ha (φS_h : H₀).2 y‖) ≤ C_vJ * (a + 1) ^ 29 / Ps := by
    have hcongr : ∫ y in Ioi (0 : ℝ), (1 + y) ^ (1 : ℝ) * gw a y * |y| * ‖ouRepD ha (φS_h : H₀).2 y‖ =
        ∫ y in Ioi (0 : ℝ), (1 + y) ^ (1 : ℝ) * gw a y * |y| * ‖ouRepD ha (φS_v : H₀).2 y‖ :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [(hrepD_S_eq y (mem_Ioi.mp hy).le).2]
    rw [hcongr]
    exact hS_tempTV.2.trans (div_le_div_of_nonneg_left (by positivity) hPs0 hPsv_sand.1)
  have hA_tv2_h : (∫ y in (0 : ℝ)..2, ‖ouRepD ha (φA_h : H₀).1 y‖) ≤ C_tv2 * (a + 1) ^ 28 := by
    rw [← hφA_v_eq]; exact hA_tv2
  have hA_tempTV_h_int : IntegrableOn (fun y => (1 + y) ^ (1 : ℝ) * gw a y * |y| *
      ‖ouRepD ha (φA_h : H₀).2 y‖) (Ioi 0) := by
    rw [← hφA_v_eq]; exact hA_tempTV.1
  have hA_tempTV_h_bd : (∫ y in Ioi (0 : ℝ), (1 + y) ^ (1 : ℝ) * gw a y * |y| *
      ‖ouRepD ha (φA_h : H₀).2 y‖) ≤ C_vJ * (a + 1) ^ 29 / Ps := by
    rw [← hφA_v_eq]
    exact hA_tempTV.2.trans (div_le_div_of_nonneg_left (by positivity) hPs0 hPsv_sand.1)
  obtain ⟨hS_circ, hS_red⟩ := hrun_mode φS_h lamS_h hlamS_h_le1 hφS_h_f1 hφS_h_f2
    hS_pt_h hS_tv2_h hS_tempTV_h_int hS_tempTV_h_bd
  obtain ⟨hA_circ, hA_red⟩ := hrun_mode φA_h lamA_h hlamA_h_le1 hφA_h_f1 hφA_h_f2
    hA_pt_h hA_tv2_h hA_tempTV_h_int hA_tempTV_h_bd
  -- Rescale `φS_h` to Hilbert unit norm `φS`
  let n₀ : ℝ := Real.sqrt (‖(φS_h : H₀).1‖ ^ 2 + ‖(φS_h : H₀).2‖ ^ 2)
  have hn₀_lo : 1 ≤ n₀ := by
    have hsq : 1 ≤ ‖(φS_h : H₀).1‖ ^ 2 + ‖(φS_h : H₀).2‖ ^ 2 := by
      have hm : max ‖(φS_h : H₀).1‖ ‖(φS_h : H₀).2‖ = 1 := by rw [← Prod.norm_def]; exact hφS_h_norm
      rcases max_choice ‖(φS_h : H₀).1‖ ‖(φS_h : H₀).2‖ with h | h
      · rw [h] at hm; nlinarith only [hm, sq_nonneg ‖(φS_h : H₀).2‖]
      · rw [h] at hm; nlinarith only [hm, sq_nonneg ‖(φS_h : H₀).1‖]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ n₀ := Real.sqrt_le_sqrt hsq
  have hn₀_pos : 0 < n₀ := lt_of_lt_of_le zero_lt_one hn₀_lo
  let φS : (ouDomain ha).prod (ouDomain ha) := (n₀ : ℂ)⁻¹ • φS_h
  have hφS_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS =
      (lamS : ℂ) • (φS : H₀) := by
    show coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) ((n₀ : ℂ)⁻¹ • φS_h) = _
    rw [map_smul]; change (n₀ : ℂ)⁻¹ • coupledOp _ _ _ _ _ _ _ φS_h = _
    rw [hφS_h_eig', smul_comm]; rfl
  have hφS_hilb : ‖(φS : H₀).1‖ ^ 2 + ‖(φS : H₀).2‖ ^ 2 = 1 := by
    have h1 : ‖(φS : H₀).1‖ ^ 2 = n₀⁻¹ ^ 2 * ‖(φS_h : H₀).1‖ ^ 2 := by
      change ‖(n₀ : ℂ)⁻¹ • (φS_h : H₀).1‖ ^ 2 = _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn₀_pos, mul_pow]
    have h2 : ‖(φS : H₀).2‖ ^ 2 = n₀⁻¹ ^ 2 * ‖(φS_h : H₀).2‖ ^ 2 := by
      change ‖(n₀ : ℂ)⁻¹ • (φS_h : H₀).2‖ ^ 2 = _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn₀_pos, mul_pow]
    rw [h1, h2, ← mul_add, ← Real.sq_sqrt (show 0 ≤ ‖(φS_h : H₀).1‖ ^ 2 + ‖(φS_h : H₀).2‖ ^ 2 by positivity)]
    change n₀⁻¹ ^ 2 * n₀ ^ 2 = 1; field_simp [hn₀_pos.ne']
  have hφS_star : star (φS : H₀) = φS := by
    change star ((n₀ : ℂ)⁻¹ • (φS_h : H₀)) = (n₀ : ℂ)⁻¹ • (φS_h : H₀)
    have hlp_smul : ∀ (u : Lp ℂ 2 (ouMeasure a)),
        star (((n₀ : ℂ)⁻¹) • u) = ((n₀ : ℂ)⁻¹) • star u := fun u => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (((n₀ : ℂ)⁻¹) • u), Lp.coeFn_smul ((n₀ : ℂ)⁻¹) u,
        Lp.coeFn_smul ((n₀ : ℂ)⁻¹) (star u), Lp.coeFn_star u] with x h1 h2 h3 h4
      simp only [h1, h2, h3, h4, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hst1 : star (φS_h : H₀).1 = (φS_h : H₀).1 := congrArg Prod.fst hφS_h_star
    have hst2 : star (φS_h : H₀).2 = (φS_h : H₀).2 := congrArg Prod.snd hφS_h_star
    ext1
    · change star (((n₀ : ℂ)⁻¹) • (φS_h : H₀).1) = ((n₀ : ℂ)⁻¹) • (φS_h : H₀).1
      rw [hlp_smul, hst1]
    · change star (((n₀ : ℂ)⁻¹) • (φS_h : H₀).2) = ((n₀ : ℂ)⁻¹) • (φS_h : H₀).2
      rw [hlp_smul, hst2]
  have hpin_supp : ∀ x : ℝ, |innerC0 + P_b * (x - 1)| ≤ 1 → x ∈ R10.obsStrip Ps M_use := by
    intro x hx
    have hdx : |x - 1| ≤ 3 / P_b := by
      have h1 : |P_b * (x - 1)| ≤ 1 + |innerC0| := by
        have := abs_sub (innerC0 + P_b * (x - 1)) innerC0
        have e : innerC0 + P_b * (x - 1) - innerC0 = P_b * (x - 1) := by ring
        rw [e] at this; linarith only [this, hx]
      rw [abs_mul, abs_of_pos hPb_pos] at h1
      rw [le_div_iff₀ hPb_pos, mul_comm]; linarith only [h1, hc0_abs]
    have hx0 : 0 ≤ x := by
      have hPb4 : 4 ≤ P_b := by
        have h1 : Real.sqrt a * Real.exp (a / 2) ≤ P_b := hPb_eq ▸ (Pstar_bounds ha1).1
        have hsq1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
        have he4 : 4 ≤ Real.exp (a / 2) := by
          have := Real.add_one_le_exp (a / 2); linarith only [this, ha12]
        nlinarith only [h1, hsq1, he4]
      have h1 : |x - 1| ≤ 3 / 4 := hdx.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPb4)
      linarith only [(abs_le.mp h1).1]
    refine ⟨hx0, ?_⟩
    have hlogP10 : 10 ≤ Real.log Ps := by
      have : 1200 ≤ 3 * Real.log Ps := ha12.trans ha3log
      linarith only [this]
    have hPsx : Ps * |x - 1| ≤ 6 := by
      calc Ps * |x - 1| ≤ (2 * P_b) * (3 / P_b) := mul_le_mul hPs_le_2Pb hdx (abs_nonneg _) (by positivity)
        _ = 6 := by field_simp [hPb_pos.ne']; ring
    have htri : |innerC0 + Ps * (x - 1)| ≤ |innerC0| + Ps * |x - 1| := by
      have := abs_add_le innerC0 (Ps * (x - 1))
      rwa [abs_mul, abs_of_pos hPs0] at this
    have h8 : 8 ≤ M_use * Real.log Ps := by nlinarith only [h1Muse, hlogP10]
    linarith only [htri, hc0_abs, hPsx, h8]
  have hBtot0 : 0 ≤ B_tot := by rw [hBtot_def]; positivity
  have hBtot_le_C : B_tot * (a + 1) ^ D_tot ≤ C * (a + 1) ^ D := by
    have h1 : B_tot ≤ C := hC_def ▸ (le_max_right _ _).trans (le_max_left _ _)
    have h2 : (a + 1) ^ D_tot ≤ (a + 1) ^ D := pow_le_pow_right₀ ha1p (hD_def ▸ le_max_right 2 D_tot)
    exact mul_le_mul h1 h2 (by positivity) hC0.le
  refine ⟨φS, hφS_eig, hφS_hilb, hφS_star, hφA_h_eig', ?_, ?_⟩
  · intro z hzn x hx
    have hx' : x ∈ R10.obsStrip Ps M' := R10.obsStrip_mono hPs1 (hMMuse.trans hMM') hx
    obtain ⟨_, h1, h2⟩ := hTherm z hzn x (hStrip_sub hx')
    have ha2 : a ^ 2 ≤ (a + 1) ^ D :=
      (pow_le_pow_left₀ ha.le (by linarith only) 2).trans (pow_le_pow_right₀ ha1p (hD_def ▸ le_max_left 2 D_tot))
    have hCth_le : 2 * Real.exp 2 * C_th ≤ C := hC_def ▸ (le_max_left _ _).trans (le_max_left _ _)
    have hCth_le' : C_th ≤ C := by
      have h2e : 1 ≤ 2 * Real.exp 2 := by
        have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); linarith only [this]
      exact (by nlinarith only [h2e, hCth0] : C_th ≤ 2 * Real.exp 2 * C_th).trans hCth_le
    refine ⟨fun y hy => (h1 y hy).trans (mul_le_mul hCth_le' ha2 (sq_nonneg a) hC0.le), fun y hy0 => ?_⟩
    calc ‖KummerFrame.physGamma a z x y‖
        ≤ C_th * a ^ 2 * Real.exp (a * x ^ 2 / 2) * (1 + y) * gw a y := h2 y hy0
      _ ≤ C_th * a ^ 2 * (2 * Real.exp 2 * Ps) * (1 + y) * gw a y := by
          have := gw_pos a y; gcongr; exact hGauss x hx'
      _ = (2 * Real.exp 2 * C_th) * a ^ 2 * Ps * (1 + y) * gw a y := by ring
      _ ≤ C * (a + 1) ^ D * Ps * (1 + y) * gw a y := by
          have := gw_pos a y; gcongr
  · intro φ hφ_case Dφ ℓ_β
    have hDφ_eq : Dφ = -(dilOp ha ⟨(φ : H₀).1, (Submodule.mem_prod.mp φ.2).1⟩,
        dilOp ha ⟨(φ : H₀).2, (Submodule.mem_prod.mp φ.2).2⟩) := rfl
    have hres_pair : (∀ z ∈ sphere (0 : ℂ) (ρ * a),
        R10.pairFormDomain ha (R z Dφ) ∧
        R10.stripSup ha Ps M_use (R z Dφ) ≤ B_tot * (a + 1) ^ D_tot ∧
        (∀ x ∈ R10.obsStrip Ps M_use, ‖ouRep ha (R z Dφ).1 x‖ + ‖ouRep ha (R z Dφ).2 x‖ ≤
          B_tot * (a + 1) ^ D_tot)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
        R10.pairFormDomain ha (reducedResOp R (ρ * a) z Dφ) ∧
        R10.stripSup ha Ps M_use (reducedResOp R (ρ * a) z Dφ) ≤ 2 * (B_tot * (a + 1) ^ D_tot) ∧
        (∀ x ∈ R10.obsStrip Ps M_use,
          ‖ouRep ha (reducedResOp R (ρ * a) z Dφ).1 x‖ +
            ‖ouRep ha (reducedResOp R (ρ * a) z Dφ).2 x‖ ≤ 4 * (B_tot * (a + 1) ^ D_tot))) := by
      rcases hφ_case with ⟨hφS_e, hφS_n⟩ | ⟨hφA_e, hφA_0⟩
      · obtain ⟨c, hc_eq, hc_n⟩ := halign_S φ hφS_e
        obtain ⟨h1, h2⟩ := driftsourcev4_scale_le ha hρ0 (by positivity) φ φS_h c
          (hc_n.symm ▸ hφS_n) hc_eq hS_circ hS_red
        rw [hDφ_eq]
        exact ⟨fun z hz => let p := h1 z hz; ⟨p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩,
          fun z hz => let p := h2 z hz; ⟨p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩⟩
      · have hφ_eq := halign_A φ hφA_e hφA_0
        obtain ⟨h1, h2⟩ := driftsourcev4_scale_le ha hρ0 (by positivity) φ φA_h 1
          (by simp) (by simpa using hφ_eq) hA_circ hA_red
        rw [hDφ_eq]
        exact ⟨fun z hz => let p := h1 z hz; ⟨p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩,
          fun z hz => let p := h2 z hz; ⟨p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩⟩
    have hM_sub_use : R10.obsStrip Ps M ⊆ R10.obsStrip Ps M_use := R10.obsStrip_mono hPs1 hMMuse
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨hdom, -, hpt⟩ := hres_pair.1 z hz
      have hptM : ∀ x ∈ R10.obsStrip Ps M, ‖ouRep ha (R z Dφ).1 x‖ + ‖ouRep ha (R z Dφ).2 x‖ ≤
          C * (a + 1) ^ D := fun x hx => (hpt x (hM_sub_use hx)).trans hBtot_le_C
      refine ⟨hdom, R10.stripSup_le (by positivity) fun x hx => ?_, hptM⟩
      have h1 := hptM x hx
      exact ⟨by linarith only [h1, norm_nonneg (ouRep ha (R z Dφ).2 x)],
        by linarith only [h1, norm_nonneg (ouRep ha (R z Dφ).1 x)]⟩
    · obtain ⟨hdom, hsup_u, hpt_u⟩ := hres_pair.2 z hz
      have hptM : ∀ x ∈ R10.obsStrip Ps M,
          ‖ouRep ha (reducedResOp R (ρ * a) z Dφ).1 x‖ +
            ‖ouRep ha (reducedResOp R (ρ * a) z Dφ).2 x‖ ≤ 4 * C * (a + 1) ^ D := fun x hx =>
        (hpt_u x (hM_sub_use hx)).trans (by linarith only [hBtot_le_C])
      have hsupM : R10.stripSup ha Ps M (reducedResOp R (ρ * a) z Dφ) ≤ 2 * C * (a + 1) ^ D :=
        R10.stripSup_le (by positivity) fun x hx =>
          ⟨(R10.norm_ouRep_fst_le_stripSup hPs0 hdom (hM_sub_use hx)).trans
              (hsup_u.trans (by linarith only [hBtot_le_C])),
            (R10.norm_ouRep_snd_le_stripSup hPs0 hdom (hM_sub_use hx)).trans
              (hsup_u.trans (by linarith only [hBtot_le_C]))⟩
      have hpin_eval : ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖ ≤
          C_pin * (2 * (B_tot * (a + 1) ^ D_tot)) / P_b :=
        hℓ_loc (reducedResOp R (ρ * a) z Dφ) (2 * (B_tot * (a + 1) ^ D_tot)) hdom.2
          fun x hx => (R10.norm_ouRep_snd_le_stripSup hPs0 hdom (hpin_supp x hx)).trans hsup_u
      have h4C : 4 * C_pin * B_tot ≤ C :=
        (by linarith only : 4 * C_pin * B_tot ≤ 4 * C_pin * B_tot + 1).trans (hC_def ▸ le_max_right _ _)
      have h2C : 2 * C_pin * B_tot ≤ C := by
        have : 0 ≤ 2 * C_pin * B_tot := by positivity
        linarith only [this, h4C]
      have hD_pow : (a + 1) ^ D_tot ≤ (a + 1) ^ D := pow_le_pow_right₀ ha1p (hD_def ▸ le_max_right 2 D_tot)
      have hpin_Pb : ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖ ≤ C * (a + 1) ^ D / P_b := by
        calc ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖
            ≤ C_pin * (2 * (B_tot * (a + 1) ^ D_tot)) / P_b := hpin_eval
          _ = (2 * C_pin * B_tot) * (a + 1) ^ D_tot / P_b := by ring
          _ ≤ C * (a + 1) ^ D / P_b := by gcongr
      have hpin_Ps : ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖ ≤ C * (a + 1) ^ D / Ps := by
        calc ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖
            ≤ (2 * C_pin * B_tot) * (a + 1) ^ D_tot / P_b := by
              linarith only [hpin_eval, show C_pin * (2 * (B_tot * (a + 1) ^ D_tot)) / P_b =
                (2 * C_pin * B_tot) * (a + 1) ^ D_tot / P_b by ring]
          _ ≤ (2 * C_pin * B_tot) * (a + 1) ^ D_tot / (Ps / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hPs_le_2Pb])
          _ = (4 * C_pin * B_tot) * (a + 1) ^ D_tot / Ps := by field_simp [hPs0.ne']; ring
          _ ≤ C * (a + 1) ^ D / Ps := by gcongr
      exact ⟨hdom, hsupM, hptM, hpin_Ps, hpin_Pb⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem `driftsourcev4:theorem` (Full unconditional theorem on the constructed family,
`paper.txt` lines 16382–16466)**:
for every diffusivity `ν ∈ [1/2, 1)`, circle radius `0 < ρ ≤ 1/32`, pocket parameter
`N₀ ≥ pocketN0`, weak-circle ratio `0 < r ≤ 1/4`, strip width `M ≥ 0`, and `C¹` compactly
supported pin `(ω, ω')` supported in `[-1, 1]` with `∫ ω ϑ' ≠ 0`, there exist `C > 0`, `D : ℕ`,
and `β₀` such that for all `β ≥ β₀`:
1. **`(driftsourcev4:thermal)`**: on `|z| = ρ a` and `x ∈ R10.obsStrip Ps M`,
   `‖physGamma a z x y‖ ≤ C (a + 1)^D` on `[0, 2]` and
   `‖physGamma a z x y‖ ≤ C (a + 1)^D * Ps * (1 + y) * gw a y` on `[0, ∞)`;
2. **`(driftsourcev4:circle)`** and **`(driftsourcev4:reduced)`** for BOTH actual central columns
   `φ ∈ {φS, φA}` (with `φS` real and Hilbert unit-normalized `‖φS.1‖² + ‖φS.2‖² = 1`, `φA` real
   with `ouRep ha φA.1 0 = 1`, and in fact for EVERY weak eigenvector `φ` with `‖φ‖ ≤ 1`),
   for both `D φ = (-dilOp ha φ.1, -dilOp ha φ.2)` and `(dilOp ha φ.1, dilOp ha φ.2)`:
   * `sup_{I_M} |R(z) (D φ)| ≤ C (a + 1)^D` on `|z| = ρ a`;
   * `sup_{I_M} |R_Q(z) (D φ)| ≤ 2 C (a + 1)^D` on `|z| ≤ ρ a / 2`;
   * `‖ℓ(β) (R_Q(z) (D φ))‖ ≤ C (a + 1)^D / Ps` and `≤ C (a + 1)^D / P_b` on `|z| ≤ ρ a / 2`. -/
theorem driftsourcev4_theorem_family (hF : ColdFamily K K') {ν ρ N₀ r M : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hN₀ : pocketN0 ≤ N₀) (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hM : 0 ≤ M)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω')
    (hωd : ∀ η, HasDerivAt ω (ω' η) η) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      let a := (mZero K K' β ν).2.2.2.1
      let P_b := Pstar a
      ∃ (ha : 0 < a) (Pr : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))))
        (Ps lamS lamA : ℝ) (hPs : 0 < Ps) (hPb : 0 < P_b)
        (φS φA : (ouDomain ha).prod (ouDomain ha)),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)))
          (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)))) R ∧
        DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
          (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith)))) ∧
        sphere (0 : ℂ) (ρ * a) ⊆
          nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith))) ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        -- Actual central eigenpairs `(lamS, φS)` and `(lamA, φA)`
        lamS < 0 ∧ |lamS| < ρ * a ∧ |lamA| < ρ * a ∧ lamS ≠ lamA ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
          (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1‖ ^ 2 +
          ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2‖ ^ 2 = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
          (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA ∧
        -- (1) Equation `(driftsourcev4:thermal)` on `I_M`
        (∀ z : ℂ, ‖z‖ = ρ * a → ∀ x ∈ R10.obsStrip Ps M,
          (∀ y ∈ Icc (0 : ℝ) 2, ‖KummerFrame.physGamma a z x y‖ ≤ C * (a + 1) ^ D) ∧
          (∀ y : ℝ, 0 ≤ y →
            ‖KummerFrame.physGamma a z x y‖ ≤ C * (a + 1) ^ D * Ps * (1 + y) * gw a y)) ∧
        -- (2) & (3) Equations `(driftsourcev4:circle)` and `(driftsourcev4:reduced)` for
        -- EVERY weak eigenvector `φ` with `‖φ‖ ≤ 1` (including Hilbert-unit `φS`) AND `φA`
        (∀ (φ : (ouDomain ha).prod (ouDomain ha)),
          ((coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)) φ = (lamS : ℂ) •
              (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
            ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ 1) ∨
           (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)) φ = (lamA : ℂ) •
              (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
            ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)) →
          let Dφ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
            (-dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
                (Submodule.mem_prod.mp φ.2).1⟩,
             -dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
                (Submodule.mem_prod.mp φ.2).2⟩)
          let ℓ_β := R10.pinCLM a ω P_b (asmW' K K' β ν (mZero K K' β ν)) hPb hω hωs
          (∀ z ∈ sphere (0 : ℂ) (ρ * a),
            R10.pairFormDomain ha (R z Dφ) ∧
            R10.stripSup ha Ps M (R z Dφ) ≤ C * (a + 1) ^ D ∧
            (∀ x ∈ R10.obsStrip Ps M,
              ‖ouRep ha (R z Dφ).1 x‖ + ‖ouRep ha (R z Dφ).2 x‖ ≤ C * (a + 1) ^ D)) ∧
          (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
            R10.pairFormDomain ha (reducedResOp R (ρ * a) z Dφ) ∧
            R10.stripSup ha Ps M (reducedResOp R (ρ * a) z Dφ) ≤ 2 * C * (a + 1) ^ D ∧
            (∀ x ∈ R10.obsStrip Ps M,
              ‖ouRep ha (reducedResOp R (ρ * a) z Dφ).1 x‖ +
                ‖ouRep ha (reducedResOp R (ρ * a) z Dφ).2 x‖ ≤ 4 * C * (a + 1) ^ D) ∧
            ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖ ≤ C * (a + 1) ^ D / Ps ∧
            ‖ℓ_β (reducedResOp R (ρ * a) z Dφ)‖ ≤ C * (a + 1) ^ D / P_b)) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  set M_use : ℝ := max M 1 with hMuse_def
  have hMMuse : M ≤ M_use := le_max_left M 1
  have h1Muse : 1 ≤ M_use := le_max_right M 1
  have hMuse0 : 0 ≤ M_use := by linarith only [h1Muse]
  set M' : ℝ := max M_use 500 with hM'_def
  have hM'500 : 500 ≤ M' := le_max_right M_use 500
  have hMM' : M_use ≤ M' := le_max_left M_use 500
  have hM'0 : 0 ≤ M' := by linarith only [hM'500]
  -- Gather all upstream family theorems
  obtain ⟨K_h, C_h, _, N_D, _, _, Cq, _, hKh20, hCh0, _, hND0, _, _, hCq0, β_hot, hhot⟩ :=
    CentralSp.centralspacev4_hot_family hF hν1 hν2 hN₀ hr0 hr (K_strip := 0) le_rfl (Hexp := 10)
      (by norm_num) (q := 0) le_rfl
  obtain ⟨_, _, C_tv2, _, C_vJ, _, _, _, Cq_v, _, _, hCtv20, _, hCvJ0, _, _, _, hCqv0, β_var, hvar⟩ :=
    CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ hr0 hr (R_end := 2) (by norm_num)
      (J := 1) zero_le_one (Hexp := 10) (by norm_num) (q := 0) le_rfl
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ hρ0 hρ1 (ε := 1 / 2)
    (by norm_num)
  obtain ⟨C_dil, hCdil_def⟩ : ∃ x : ℝ, x = 2 * N_D + 6 * C_h := ⟨_, rfl⟩
  have hCdil0 : 0 ≤ C_dil := by rw [hCdil_def]; positivity
  obtain ⟨C_g, hCg_def⟩ : ∃ x : ℝ, x = max (C_dil * 2 ^ 22) (2 * C_tv2 * 2 ^ 28) := ⟨_, rfl⟩
  have hCg0 : 0 ≤ C_g := by rw [hCg_def]; positivity
  obtain ⟨C_H, hCH_def⟩ : ∃ x : ℝ, x = C_h * 2 ^ 22 := ⟨_, rfl⟩
  have hCH0 : 0 ≤ C_H := by rw [hCH_def]; positivity
  obtain ⟨C_out, D_out, hCout0, hDout0, β_fds, hfds⟩ :=
    driftsourcev4_fuel_family hF hν1 hν2 hρ0 hρ1 hM'0 (A := 4) (by norm_num) hCg0 (Dg := 28)
      (by norm_num) (Kh := 2 * K_h + 2) (by positivity) (H := 10) (by norm_num) hCH0 (DH := 22)
      (by norm_num)
  obtain ⟨_, _, β_res, hRes⟩ := fixedlow_resolvent_family hF hν1 hν2
    (μ₀ := (1 - ν) / 400) (by linarith) le_rfl hρ0 hρ1
  obtain ⟨β_low, Kc, _, hKc0, _, _, hLow⟩ := lowv4_theorem_family hF hν1 hν2 hρ0 (by linarith) le_rfl
  obtain ⟨Cb, hCb0, β_br, hBurnR⟩ := burnlowv4_local_Sr_family hF hν1 hν2 hρ0 hρ1 hMuse0
  obtain ⟨C_fr, D_fr_r, hCfr0, hDfr0, β_fr, hFr⟩ :=
    BurnRows.burnlowv4_frame_family hF hν1 hν2 hρ0 hρ1 hMuse0
  obtain ⟨β_fc, hFC⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β_rm, hRM⟩ := reaction_mass_family hF
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_scale, hscale⟩ := asm_scale hF
  obtain ⟨KN_d, _, hdat_all⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨_, _, β_dat, hdat⟩ := hdat_all KN_d le_rfl
  obtain ⟨a_th, C_th, ha_th12, hCth0, hTherm_all⟩ := driftsourcev4_physGamma_bounds hρ0 hρ1
  obtain ⟨C_pin, hCpin0, β_pin, hPin⟩ := pinparamv4_row_family hF hω hω' hωd hωs hd₀
  -- Pick a fixed `η₀ ≥ 0` with `innerQ η₀ ≥ 1 / 4` (from `tendsto_innerTheta_nhds_zero`)
  have hη₀_ex : ∃ η₀ : ℝ, 0 ≤ η₀ ∧ 1 / 4 ≤ innerQ η₀ := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hev := (tendsto_order.1 tendsto_innerTheta_nhds_zero).2 (Real.log 2) hlog2
    obtain ⟨η₀, hη₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (0 : ℝ)))
    obtain ⟨h1, h2⟩ := hη₀ η₀ le_rfl
    refine ⟨η₀, h2, ?_⟩
    unfold innerQ
    have h3 : Real.exp (-Real.log 2) ≤ Real.exp (-innerTheta η₀) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h3
    linarith
  obtain ⟨η₀, hη₀_nn, hη₀_q⟩ := hη₀_ex
  -- Opaque fixed constants `C₁`, `CPhi`, `B_tot`, `D_tot`, and headline `(C, D)`
  obtain ⟨C₁, hC₁_def⟩ : ∃ x : ℝ, x = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  obtain ⟨CPhi, hCPhi_def⟩ : ∃ x : ℝ, x = (C₁ + 12 * (1 + C₁)) / ρ := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁_def]; positivity
  have hCPhi0 : 0 ≤ CPhi := by rw [hCPhi_def]; positivity
  obtain ⟨B_tot, hBtot_def⟩ : ∃ x : ℝ, x = C_out +
      ((2 * Real.exp 2 * C_th) * C_vJ + ν⁻¹ * (C_th * C_out + 160 * (2 * Real.exp 2 * C_th))) +
      (ν * Cb + C_fr) * (Kc * (2 * ((2 * Real.exp 2 * C_th) * C_vJ +
        ν⁻¹ * (C_th * C_out + 160 * (2 * Real.exp 2 * C_th))) +
        ((2 / ρ) * C_dil + ν⁻¹ * ((2 / ρ) * C_dil + (9 + 12 / ρ) * C_out)))) := ⟨_, rfl⟩
  obtain ⟨D_tot, hDtot_def⟩ : ∃ k : ℕ, k = max (max (Nat.ceil D_out) (max 31 (Nat.ceil D_out + 2)))
      (max (max 31 (Nat.ceil D_out + 2) + 1) (max 22 (Nat.ceil D_out)) + max 1 (Nat.ceil D_fr_r) + 2) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = max (max (2 * Real.exp 2 * C_th) B_tot) (4 * C_pin * B_tot + 1) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ k : ℕ, k = max 2 D_tot := ⟨_, rfl⟩
  have hBtot0 : 0 ≤ B_tot := by rw [hBtot_def]; positivity
  have hC0 : 0 < C := by
    rw [hC_def]
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * C_pin * B_tot + 1) (le_max_right _ _)
  -- Thresholds for `L = Real.log Ps` / `β`
  set a_req : ℝ := max a_th (48 * N₀ + 1200)
  have hPs_alg : ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ a Ps : ℝ, a_req ≤ a → 0 < Ps → a ≤ 3 * Real.log Ps →
      L₁ ≤ Real.log Ps →
      3 * a * (M' * Real.log Ps + 2) ≤ Ps ∧
      M' * Real.log Ps + 2 ≤ Ps / 4 ∧
      η₀ ≤ 100 * Real.log Ps ∧
      8 * max Cq Cq_v * (1 + η₀) * a ^ 6 ≤ Ps ∧
      2 * Cq ≤ Ps ^ 97 ∧
      23 * Real.exp 1 ≤ Ps ^ 2 ∧
      2 * Real.exp (-(Ps / 50)) ≤ 1 ∧
      2 * K_h + 2 ≤ Ps / 4 ∧
      48 * N₀ * a ^ 2 < a ^ 4 / (4 * (1 - ν)) ∧
      3 * a ^ 3 < ρ * (1 - ν) * Ps := by
    set CqM : ℝ := max Cq Cq_v
    have hCqM0 : 0 < CqM := lt_of_lt_of_le hCq0 (le_max_left _ _)
    have h1ν0 : 0 < 1 - ν := by linarith only [hν2]
    set L₁ : ℝ := max (max 100 (max (54 * (M' + 2)) (η₀ + 2 * K_h + 10)))
      (max (8 * CqM * (1 + η₀) * 3 ^ 6 * (Nat.factorial 7 : ℝ) + 2 * Cq + 200)
        (24 * 81 / (ρ * (1 - ν)) + 100))
    refine ⟨L₁, by
      have h1 : (100 : ℝ) ≤ max 100 (max (54 * (M' + 2)) (η₀ + 2 * K_h + 10)) := le_max_left _ _
      have h2 := le_max_left (max 100 (max (54 * (M' + 2)) (η₀ + 2 * K_h + 10)))
        (max (8 * CqM * (1 + η₀) * 3 ^ 6 * (Nat.factorial 7 : ℝ) + 2 * Cq + 200)
          (24 * 81 / (ρ * (1 - ν)) + 100))
      dsimp only [L₁]; linarith only [h1, h2], fun a Ps ha_req hPs0 ha3 hL => ?_⟩
    have ha_N0 : 48 * N₀ + 1200 ≤ a := (le_max_right _ _).trans ha_req
    have ha12 : 1200 ≤ a := by linarith only [ha_N0, hN₀, four_le_pocketN0]
    set L := Real.log Ps with hLd
    have hL100 : 100 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
    have hLM' : 54 * (M' + 2) ≤ L :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
    have hLη : η₀ + 2 * K_h + 10 ≤ L :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
    have hLCq : 8 * CqM * (1 + η₀) * 3 ^ 6 * (Nat.factorial 7 : ℝ) + 2 * Cq + 200 ≤ L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL
    have hLρ : 24 * 81 / (ρ * (1 - ν)) + 100 ≤ L :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hL
    have hL1 : 1 ≤ L := by linarith only [hL100]
    have hPsL : Ps = Real.exp L := (Real.exp_log hPs0).symm
    have hexp3 := Real.pow_div_factorial_le_exp L (by linarith only [hL1]) 3
    norm_num [Nat.factorial] at hexp3
    have hexp4 := Real.pow_div_factorial_le_exp L (by linarith only [hL1]) 4
    norm_num [Nat.factorial] at hexp4
    have hexp7 := Real.pow_div_factorial_le_exp L (by linarith only [hL1]) 7
    have hPs_ge_L3 : L ^ 3 / 6 ≤ Ps := by rw [hPsL]; exact hexp3
    have hPs_ge_L4 : L ^ 4 / 24 ≤ Ps := by rw [hPsL]; exact hexp4
    have hPs_ge_L : L ≤ Ps := by
      have := Real.add_one_le_exp L; rw [← hPsL] at this; linarith only [this]
    have h1 : 3 * a * (M' * L + 2) ≤ Ps := by
      have ha_le : 3 * a * (M' * L + 2) ≤ 9 * (M' + 2) * L ^ 2 := by
        have hM2 : M' * L + 2 ≤ (M' + 2) * L := by nlinarith only [hL1, hM'0]
        calc 3 * a * (M' * L + 2) ≤ 3 * (3 * L) * ((M' + 2) * L) := by gcongr
          _ = 9 * (M' + 2) * L ^ 2 := by ring
      have h2 : 9 * (M' + 2) * L ^ 2 ≤ L ^ 3 / 6 := by
        have : 9 * (M' + 2) ≤ L / 6 := by linarith only [hLM']
        nlinarith only [this, sq_nonneg L]
      linarith only [ha_le, h2, hPs_ge_L3]
    have h2 : M' * L + 2 ≤ Ps / 4 := by
      have hML0 : 0 ≤ M' * L + 2 := by positivity
      have : 4 * (M' * L + 2) ≤ 3 * a * (M' * L + 2) := by nlinarith only [ha12, hML0]
      linarith only [this, h1]
    have h3 : η₀ ≤ 100 * L := by linarith only [hLη, hKh20, hL100]
    have h4 : 8 * CqM * (1 + η₀) * a ^ 6 ≤ Ps := by
      have ha6 : a ^ 6 ≤ (3 * L) ^ 6 := pow_le_pow_left₀ (by linarith only [ha12]) ha3 6
      have hfac : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by positivity
      have hL7 : L ^ 7 ≤ (Nat.factorial 7 : ℝ) * Ps := by
        rw [hPsL]; rwa [div_le_iff₀ hfac, mul_comm] at hexp7
      have hpre : 8 * CqM * (1 + η₀) * 3 ^ 6 * (Nat.factorial 7 : ℝ) ≤ L := by
        linarith only [hLCq, hCq0]
      have hmul : 8 * CqM * (1 + η₀) * 3 ^ 6 * L ^ 6 * (Nat.factorial 7 : ℝ) ≤ L ^ 7 := by
        have : 8 * CqM * (1 + η₀) * 3 ^ 6 * (Nat.factorial 7 : ℝ) * L ^ 6 ≤ L * L ^ 6 :=
          mul_le_mul_of_nonneg_right hpre (pow_nonneg (by linarith only [hL1]) 6)
        linarith only [this, show L * L ^ 6 = L ^ 7 by ring,
          show 8 * CqM * (1 + η₀) * 3 ^ 6 * L ^ 6 * (Nat.factorial 7 : ℝ) =
            8 * CqM * (1 + η₀) * 3 ^ 6 * (Nat.factorial 7 : ℝ) * L ^ 6 by ring]
      have h5 : 8 * CqM * (1 + η₀) * (3 * L) ^ 6 * (Nat.factorial 7 : ℝ) ≤ (Nat.factorial 7 : ℝ) * Ps := by
        rw [mul_pow]; linarith only [hmul, hL7]
      have h6 : 8 * CqM * (1 + η₀) * (3 * L) ^ 6 ≤ Ps :=
        le_of_mul_le_mul_right (by linarith only [h5]) hfac
      exact (mul_le_mul_of_nonneg_left ha6 (by positivity)).trans h6
    have h5 : 2 * Cq ≤ Ps ^ 97 := by
      have hPs1 : 1 ≤ Ps := by linarith only [hPs_ge_L, hL100]
      have h1' : 2 * Cq ≤ Ps := by
        linarith only [hLCq, hPs_ge_L,
          show (0 : ℝ) ≤ 8 * CqM * (1 + η₀) * 3 ^ 6 * (Nat.factorial 7 : ℝ) by positivity]
      exact h1'.trans (le_self_pow₀ hPs1 (by norm_num))
    have h6 : 23 * Real.exp 1 ≤ Ps ^ 2 := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hPs100 : 100 ≤ Ps := by linarith only [hPs_ge_L, hL100]
      nlinarith only [he, hPs100]
    have h7 : 2 * Real.exp (-(Ps / 50)) ≤ 1 := by
      have hPs100 : 100 ≤ Ps := by linarith only [hPs_ge_L, hL100]
      have h20 : (2 : ℝ) ≤ Ps / 50 := by linarith only [hPs100]
      have h2le : (2 : ℝ) ≤ Real.exp (Ps / 50) := by
        have := Real.add_one_le_exp (Ps / 50); linarith only [this, h20]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h2le
    have h8 : 2 * K_h + 2 ≤ Ps / 4 := by
      have hL3 : 24 * L ≤ L ^ 3 := by nlinarith only [hL100, sq_nonneg L]
      have hPs4 : 4 * L ≤ Ps := by linarith only [hPs_ge_L3, hL3]
      linarith only [hLη, hη₀_nn, hPs4]
    have h9 : 48 * N₀ * a ^ 2 < a ^ 4 / (4 * (1 - ν)) := by
      have h1ν : 4 * (1 - ν) ≤ 2 := by linarith only [hν1]
      have h4ν0 : 0 < 4 * (1 - ν) := by linarith only [hν2]
      rw [lt_div_iff₀ h4ν0]
      have hN0_pos : 0 < N₀ := by linarith only [hN₀, four_le_pocketN0]
      have ha2 : 96 * N₀ < a ^ 2 := by nlinarith only [ha_N0, ha12, hN0_pos]
      have h48_nn : 0 ≤ 48 * N₀ * a ^ 2 := by positivity
      have ha2_pos : 0 < a ^ 2 := by positivity
      have h1' : 48 * N₀ * a ^ 2 * (4 * (1 - ν)) ≤ 96 * N₀ * a ^ 2 := by
        nlinarith only [h1ν, h48_nn]
      have h2' : 96 * N₀ * a ^ 2 < a ^ 2 * a ^ 2 := by nlinarith only [ha2, ha2_pos]
      linarith only [h1', h2', show a ^ 2 * a ^ 2 = a ^ 4 by ring]
    have h10 : 3 * a ^ 3 < ρ * (1 - ν) * Ps := by
      have ha3_le : 3 * a ^ 3 ≤ 81 * L ^ 3 := by
        have h := pow_le_pow_left₀ (by linarith only [ha12]) ha3 3
        linarith only [h, show (3 * L) ^ 3 = 27 * L ^ 3 by ring]
      have hL3_lt : 81 * L ^ 3 < ρ * (1 - ν) * (L ^ 4 / 24) := by
        have hρ1ν : 0 < ρ * (1 - ν) := mul_pos hρ0 h1ν0
        have hlt : 24 * 81 / (ρ * (1 - ν)) < L := by linarith only [hLρ]
        have hmul : 24 * 81 < ρ * (1 - ν) * L := by
          rw [div_lt_iff₀ hρ1ν] at hlt; linarith only [hlt]
        have hL3_pos : 0 < L ^ 3 := pow_pos (by linarith only [hL1]) 3
        have h1' := mul_lt_mul_of_pos_right hmul hL3_pos
        linarith only [h1', show ρ * (1 - ν) * L * L ^ 3 = 24 * (ρ * (1 - ν) * (L ^ 4 / 24)) by ring,
          show 24 * 81 * L ^ 3 = 24 * (81 * L ^ 3) by ring]
      have h3' : ρ * (1 - ν) * (L ^ 4 / 24) ≤ ρ * (1 - ν) * Ps :=
        mul_le_mul_of_nonneg_left hPs_ge_L4 (by positivity)
      linarith only [ha3_le, hL3_lt, h3']
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨L₁, hL₁1, hPs_alg'⟩ := hPs_alg
  -- Also ensure `10^28 * (2 * cutZ β ^ 2 / β) ≤ 1 / 2` for `β ≥ β_cz`
  have hcz_small : ∃ β_cz : ℝ, 1 ≤ β_cz ∧ ∀ β ≥ β_cz,
      10 ^ 28 * (2 * cutZ β ^ 2 / β) ≤ 1 / 2 := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hpos : (0 : ℝ) < 1 / (4 * 10 ^ 32) := by positivity
    have hev := (tendsto_order.1 ht).2 _ hpos
    obtain ⟨β_cz, hβcz⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (10 : ℝ)))
    refine ⟨β_cz, by linarith [(hβcz β_cz le_rfl).2], fun β hβ => ?_⟩
    obtain ⟨hl, h10⟩ := hβcz β hβ
    have hβ0 : 0 < β := by linarith only [h10]
    simp only [one_mul, add_zero] at hl
    unfold cutZ
    have hsq : (6 * Real.log β) ^ 2 = 36 * Real.log β ^ 2 := by ring
    rw [hsq]
    have h1 : Real.log β ^ 2 / β ≤ 1 / (4 * 10 ^ 32) := hl.le
    calc 10 ^ 28 * (2 * (36 * Real.log β ^ 2) / β)
        = (72 * 10 ^ 28) * (Real.log β ^ 2 / β) := by ring
      _ ≤ (72 * 10 ^ 28) * (1 / (4 * 10 ^ 32)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨β_cz, _, hcz_sm⟩ := hcz_small
  set β₀ : ℝ := max (max (max (max β_hot β_var) (max β_pk β_fds))
      (max (max β_res β_low) (max β_br β_fr)))
    (max (max (max β_fc β_rm) (max β_core (max β_dat β_scale)))
      (max (max β_pin β_cz) (Real.exp (max L₁ a_req))))
  refine ⟨C, hC0, D, β₀, fun β hβ => ?_⟩
  simp only [β₀, ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨hβ_hot, hβ_var⟩, hβ_pk, hβ_fds⟩, ⟨hβ_res, hβ_low⟩, hβ_br, hβ_fr⟩,
    ⟨⟨hβ_fc, hβ_rm⟩, hβ_core, hβ_dat, hβ_scale⟩, ⟨hβ_pin, hβ_cz⟩, hβ_exp⟩ := hβ
  -- Unpack all upstream witnesses at `β`
  obtain ⟨ha, Pr, Γ, Φ, R, ha400, hPE, hPμ, hPμI, hPF, HΓ, HΦ, HR, hRd, _, hSph, _⟩ :=
    hRes β hβ_res
  obtain ⟨_, Pr_low, Γ_low, Φ_low, Ps, hPs0, hPE_low, hPμ_low, hPF_low, HΓ_low, HΦ_low,
    ⟨ξm, hξm0, hmax, hPs_eq⟩, _, _, _, _, _, _, _, hLowInv_raw, _⟩ := hLow β hβ_low
  obtain ⟨_, Pr_fds, Φ_fds, Ps_fds, _, hPE_fds, hPμ_fds, hPF_fds, HΦ_fds, hPs_fds_max, hfds_pt⟩ :=
    hfds β hβ_fds
  obtain ⟨_, Pr_br, Φ_br, Ps_br, _, hPE_br, hPμ_br, hPF_br, HΦ_br, hPs_br_max, hBurnR_pt⟩ :=
    hBurnR β hβ_br
  obtain ⟨_, Pr_fr, Γ_fr, Φ_fr, Ps_fr, _, hPE_fr, hPμ_fr, hPF_fr, HΓ_fr, HΦ_fr, hPs_fr_max, hFr_z⟩ :=
    hFr β hβ_fr
  obtain ⟨_, Pr_pk, R_pk, Ps_pk, lamS, lamA, hPE_pk, hPμ_pk, hPF_pk, hPspk0, hPspk_rat, HR_pk,
    ⟨wS_pk, hwS_ne, hwS_eig⟩, hlamS_neg, hlamS_asymp_pk, hSs_pk, hrankS_pk, hdistS_pk, honlyS_pk,
    ⟨wA_pk, hwA_ne, hwA_eig⟩, hlamA_lt_pk, hra_Pspk, hSa_pk, hrankA_pk, honlyA_pk,
    hlam_ne, hlamS_abs_pk, hlamA_abs_pk, honly2_pk⟩ := hpk β hβ_pk
  obtain ⟨_, Pr_h, R_h, Ps_h, lamS_h, lamA_h, φS_h, φA_h, ψA_h, hPE_h, hPμ_h, hPF_h, _, _,
    ha800_h, hPsh0, hDir_h, HR_h, hlamS_h_neg, hlamS_h_le1, hlamS_h_asymp, hφS_h_eig, hφS_h_norm,
    hφS_h_star, _, _, hlamA_h_lt, _, hlamA_h_le1, hφA_h_eig, hφA_h_0, _, _, hφA_h_star, _,
    hPia_h, _, _, _, hφS_h_f1, hφS_h_f2, hφA_h_f1, hφA_h_f2, hxh1_h, hxh2_h, hS_pt_h, hA_pt_h,
    _, _, _, _, _, _, _, _⟩ := hhot β hβ_hot
  obtain ⟨_, Pr_v, R_v, Ps_v, lamS_v, lamA_v, φS_v, φA_v, ψA_v, hPE_v, hPμ_v, hPF_v, _, _,
    _, hPsv0, hDir_v, HR_v, hlamS_v_neg, _, hlamS_v_asymp, hφS_v_eig, hφS_v_norm, hφS_v_star,
    _, hlamA_v_lt, hφA_v_eig, hφA_v_0, hφA_v_star, _, hPia_v, _, _,
    hS_tv2, _, hA_tv2, _, hS_tempTV, hA_tempTV, _, _, _, _⟩ := hvar β hβ_var
  obtain ⟨_, _, _, _, hcn, Hcom, -, hPf, -⟩ := hFC β hβ_fc ν hνI
  obtain ⟨hrm_int, hrm_eq, _⟩ := hRM β hβ_rm ν hνI
  obtain ⟨ξm_d, hξm_d, hmax_d, hbox_d, hGt_d, Fa_d, _, hβP_d, _, _, ha3log_d, hPstar_d, _, _, _, _, _⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨-, ξm_sc, hξm_sc, hmax_sc, -, hratio_sc⟩ := hscale β hβ_scale ν hνI _ hbox_d hGt_d
  obtain ⟨_, ℓ_raw_fn, ℓ_fn, _, ℓ'_fn, _, hℓ_ball, _, _, _, _, _, _, _, _, hℓ_loc, _⟩ :=
    hPin β hβ_pin ν hνI
  -- Unify `Ps` across all max-scale theorems (`let`, NOT `set`, to avoid rewriting 120 hypotheses!)
  let a : ℝ := (mZero K K' β ν).2.2.2.1
  let P_b : ℝ := Pstar a
  have hPs_uniq : ∀ ξ' ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
      asmW K K' β ν (mZero K K' β ν) ξ') → asmP K K' β ν (mZero K K' β ν) ξ' = Ps := by
    intro ξ' hξ' hmax'
    rw [hPs_eq]; unfold asmP; rw [le_antisymm (hmax ξ' hξ') (hmax' ξm hξm0)]
  have hPs_fds_eq : Ps_fds = Ps := by
    obtain ⟨ξ', hξ', hm', rfl⟩ := hPs_fds_max; exact hPs_uniq ξ' hξ' hm'
  have hPs_br_eq : Ps_br = Ps := by
    obtain ⟨ξ', hξ', hm', rfl⟩ := hPs_br_max; exact hPs_uniq ξ' hξ' hm'
  have hPs_fr_eq : Ps_fr = Ps := by
    obtain ⟨ξ', hξ', hm', rfl⟩ := hPs_fr_max; exact hPs_uniq ξ' hξ' hm'
  subst Ps_fds
  subst Ps_br
  subst Ps_fr
  have hPs_d_eq : asmP K K' β ν (mZero K K' β ν) ξm_d = Ps := hPs_uniq ξm_d hξm_d hmax_d
  have hPs_sc_eq : asmP K K' β ν (mZero K K' β ν) ξm_sc = Ps := hPs_uniq ξm_sc hξm_sc hmax_sc
  have hβP : β ≤ Ps := hPs_d_eq ▸ hβP_d
  have ha3log : a ≤ 3 * Real.log Ps := hPs_d_eq ▸ ha3log_d
  have hPstar_le : P_b ≤ 2 * Ps := hPs_d_eq ▸ hPstar_d
  -- Basic parameter bounds
  have hβ0_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  have hlogβ : max L₁ a_req ≤ Real.log β := (Real.le_log_iff_exp_le hβ0_pos).mpr hβ_exp
  have ha_req : a_req ≤ a := (le_max_right L₁ a_req).trans (hlogβ.trans (hcore β hβ_core ν hνI).2.1)
  have ha_th_le : a_th ≤ a := (le_max_left _ _).trans ha_req
  have ha12 : 1200 ≤ a := ha_th12.trans ha_th_le
  have ha1 : 1 ≤ a := by linarith only [ha12]
  have ha1p : 1 ≤ a + 1 := by linarith only [ha12]
  have hlogPs_ge : L₁ ≤ Real.log Ps := (le_max_left L₁ a_req).trans (hlogβ.trans (Real.log_le_log hβ0_pos hβP))
  have hPs1 : 1 ≤ Ps := by
    have : (1 : ℝ) ≤ Real.log Ps := hL₁1.trans hlogPs_ge
    have := Real.add_one_le_exp (Real.log Ps)
    rw [Real.exp_log hPs0] at this; linarith only [this, ‹1 ≤ Real.log Ps›]
  have hPb_pos : 0 < P_b := Fa_d.Pb_pos
  have hPs_le_2Pb : Ps ≤ 2 * P_b := by
    rw [hPs_sc_eq] at hratio_sc
    have hcz1 : 1 ≤ cutZ β := by unfold cutZ; have := Fa_d.hlog; linarith
    have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hcz1) (by positivity [Fa_d.hε0])
      linarith [Fa_d.hsmall]
    have h2 := (abs_le.mp (hratio_sc.trans hεs)).2
    rw [div_sub_one hPb_pos.ne', div_le_iff₀ hPb_pos] at h2
    linarith only [h2]
  have hPspk_lo : Ps / 4 ≤ Ps_pk := by
    have h1 := (abs_le.mp (hPspk_rat.trans (hcz_sm β hβ_cz))).1
    have h2 : P_b / 2 ≤ Ps_pk := by
      rw [div_sub_one hPb_pos.ne', le_div_iff₀ hPb_pos] at h1; linarith only [h1]
    linarith only [h2, hPs_le_2Pb]
  obtain ⟨hwin_ok, hM'_Ps4, hη₀_cut, hCq_Ps, hCq_97, h23e, hexp50, hKh_Ps4, hN0_gap, hρ_gap⟩ :=
    hPs_alg' a Ps ha_req hPs0 ha3log hlogPs_ge
  have hc0_abs : |innerC0| ≤ 2 := by
    have h := innerC0_bounds; exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  -- Scale sandwich for `Ps_h` and `Ps_v` (`Ps ≤ Ps_h ≤ 2 * Ps`, `Ps ≤ Ps_v ≤ 2 * Ps`)
  have hE_max_Ps : ∀ x ≥ 0, profE K K' β ν (mZero K K' β ν) x ≤ ν * Ps ^ 2 / 2 := fun x hx => by
    unfold profE; rw [max_eq_left hx]
    have h1 := Real.exp_le_exp.mpr (hmax x hx)
    have h2 : Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) = ν * Ps ^ 2 / 2 := by
      rw [hPs_eq]; unfold asmP; rw [Real.sq_sqrt (by positivity)]; field_simp [hν0.ne']
    linarith only [h1, h2]
  have hE_att_Ps : ∃ ξ ≥ 0, profE K K' β ν (mZero K K' β ν) ξ = ν * Ps ^ 2 / 2 :=
    ⟨ξm, hξm0, by
      unfold profE; rw [max_eq_left hξm0, hPs_eq]; unfold asmP
      rw [Real.sq_sqrt (by positivity)]; field_simp [hν0.ne']⟩
  have hPsh_sand : Ps ≤ Ps_h ∧ Ps_h ≤ 2 * Ps := by
    have hlo : Ps ≤ Ps_h := by
      obtain ⟨ξ, hξ, hEξ⟩ := hE_att_Ps
      have h1 := (hDir_h.hE ξ hξ).2; rw [hPE_h, hEξ] at h1
      exact (sq_le_sq₀ hPs0.le hPsh0.le).mp (by nlinarith only [h1, hν0])
    have hcut_h : η₀ ≤ 100 * Real.log Ps_h :=
      hη₀_cut.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hPs0 hlo) (by norm_num))
    have herr_h : Cq * a ^ 6 / Ps_h * (1 + η₀) ≤ 1 / 8 := by
      have h1 : 8 * Cq * (1 + η₀) * a ^ 6 ≤ Ps_h := by
        have hCq_le : Cq ≤ max Cq Cq_v := le_max_left _ _
        have : 8 * Cq * (1 + η₀) * a ^ 6 ≤ 8 * max Cq Cq_v * (1 + η₀) * a ^ 6 := by gcongr
        exact this.trans (hCq_Ps.trans hlo)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hPsh0 (by norm_num)]; linarith only [h1]
    exact Ps_sandwich_of_directHyp hν0 hPs0 hPsh0 hDir_h (by rw [hPE_h]; exact hE_max_Ps)
      (by rw [hPE_h]; exact hE_att_Ps) hη₀_nn hη₀_q hcut_h herr_h
  have hPsv_sand : Ps ≤ Ps_v ∧ Ps_v ≤ 2 * Ps := by
    have hlo : Ps ≤ Ps_v := by
      obtain ⟨ξ, hξ, hEξ⟩ := hE_att_Ps
      have h1 := (hDir_v.hE ξ hξ).2; rw [hPE_v, hEξ] at h1
      exact (sq_le_sq₀ hPs0.le hPsv0.le).mp (by nlinarith only [h1, hν0])
    have hcut_v : η₀ ≤ 100 * Real.log Ps_v :=
      hη₀_cut.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hPs0 hlo) (by norm_num))
    have herr_v : Cq_v * a ^ 6 / Ps_v * (1 + η₀) ≤ 1 / 8 := by
      have h1 : 8 * Cq_v * (1 + η₀) * a ^ 6 ≤ Ps_v := by
        have hCq_le : Cq_v ≤ max Cq Cq_v := le_max_right _ _
        have : 8 * Cq_v * (1 + η₀) * a ^ 6 ≤ 8 * max Cq Cq_v * (1 + η₀) * a ^ 6 := by gcongr
        exact this.trans (hCq_Ps.trans hlo)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hPsv0 (by norm_num)]; linarith only [h1]
    exact Ps_sandwich_of_directHyp hν0 hPs0 hPsv0 hDir_v (by rw [hPE_v]; exact hE_max_Ps)
      (by rw [hPE_v]; exact hE_att_Ps) hη₀_nn hη₀_q hcut_v herr_v
  -- Prepare reaction mass & pin local bound, then invoke atomic-`a` engine `driftsourcev4_theorem_at`
  have hr_eq_profR : ∀ x ∈ Ioi (0 : ℝ), ν⁻¹ * Pr.F x * gw a x = profR K K' ν β x * gw (famA K K' ν β) x := by
    intro x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [hPF x]; unfold profR profE famA; rw [max_eq_left hx0, one_div]; dsimp only [a]; ring
  have hr_mass_int : IntegrableOn (fun x => ν⁻¹ * Pr.F x * gw a x) (Ioi 0) :=
    hrm_int.congr_fun (fun x hx => (hr_eq_profR x hx).symm) measurableSet_Ioi
  have hr_mass : ∫ x in Ioi (0 : ℝ), ν⁻¹ * Pr.F x * gw a x = 2 * a * ∫ x in Ioi (0 : ℝ), gw a x := by
    rw [setIntegral_congr_fun measurableSet_Ioi hr_eq_profR, hrm_eq]; rfl
  obtain ⟨_, -, hℓ_eq_pin, -, -⟩ := hℓ_ball β (Metric.mem_ball_self (by norm_num))
  have hℓ_loc_at : ∀ (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (S : ℝ),
      U.2 ∈ formDomain ha →
      (∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → ‖ouRep ha U.2 x‖ ≤ S) →
      ‖R10.pinCLM a ω P_b (asmW' K K' β ν (mZero K K' β ν)) hPb_pos hω hωs U‖ ≤ C_pin * S / P_b := by
    intro U S hU2 hS
    have h1 := hℓ_loc U S hU2 hS
    have hnorm_eq : ‖ℓ_fn β U‖ =
        ‖R10.pinCLM a ω P_b (asmW' K K' β ν (mZero K K' β ν)) hPb_pos hω hωs U‖ :=
      congrArg (fun T => ‖T U‖) hℓ_eq_pin
    linarith only [h1, hnorm_eq, norm_nonneg (((β : ℝ) • ℓ'_fn) U)]
  obtain ⟨φS, hφS_eig, hφS_hilb, hφS_star, hφA_h_eig', hTherm_out, hModes_out⟩ :=
    driftsourcev4_theorem_at (a := a)
      (Ef := profE K K' β ν (mZero K K' β ν))
      (Ff := fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (μf := mMu K ν a (mZero K K' β ν).2.2.1)
      ha ha400 ha12 hν1 hν2 hν0 hρ0 hρ1 hN₀
      hM hMMuse h1Muse hMuse0 hMM' hM'500
      hPs0 hPs1 hPb_pos hPsh0 hPsh_sand hPsv_sand hPs_le_2Pb hPstar_le hPspk_lo
      rfl ha3log (hL₁1.trans hlogPs_ge)
      hwin_ok hM'_Ps4 hCq_97 h23e hexp50 hN0_gap hρ_gap
      hKh20 hCh0 hND0 hCq0 hCtv20 hCvJ0 hCdil0 hCg0 hCH0 hCout0 hDout0 hKc0.le
      hCb0 hCfr0 hDfr0 hCth0 hCpin0.le hCPhi0 hC0
      hCdil_def hCg_def hCH_def hC₁_def hCPhi_def hBtot_def hDtot_def hC_def hD_def
      hω hωs
      Pr Pr_low Pr_fds Pr_br Pr_fr Pr_pk Pr_h Pr_v
      hPE hPμ hPF hPμI.1 (by linarith only [hPμI.2, hν1])
      hPE_low hPμ_low hPF_low hPE_fds hPμ_fds hPE_br hPμ_br hPF_br
      hPE_fr hPμ_fr hPF_fr hPE_pk hPμ_pk hPF_pk hPE_h hPμ_h hPF_h hPE_v hPμ_v hPF_v
      HΓ HΦ HR hRd hSph HΓ_low HΦ_low HΦ_fds HΦ_br HΓ_fr HΦ_fr HR_pk
      hSs_pk hrankS_pk hdistS_pk hlamA_lt_pk hra_Pspk hSa_pk hrankA_pk honlyA_pk honly2_pk
      φS_h φA_h φS_v φA_v
      hDir_h hlamS_h_le1 hlamS_h_asymp hφS_h_eig hφS_h_norm hφS_h_star
      hlamA_h_lt hlamA_h_le1 hφA_h_eig hφA_h_0 hφA_h_star
      hφS_h_f1 hφS_h_f2 hφA_h_f1 hφA_h_f2 hxh1_h hxh2_h
      (fun x hx => ⟨(hS_pt_h x hx).2.2.1, (hS_pt_h x hx).2.2.2.2⟩)
      (fun x hx => ⟨(hA_pt_h x hx).2.2.1, (hA_pt_h x hx).2.2.2.2⟩)
      hlamS_v_asymp hφS_v_eig hφS_v_norm hlamA_v_lt hφA_v_eig hφA_v_0
      hS_tv2 hA_tv2 hS_tempTV hA_tempTV
      hcn Hcom (hC₁_def.symm ▸ hPf) hr_mass_int hr_mass (hTherm_all a ha_th_le) hLowInv_raw
      hBurnR_pt
      (fun z hzn => by
        obtain ⟨hz, hz0, h1, h2, h3, -, h5, -⟩ := hFr_z z hzn
        exact ⟨hz, hz0, h1, h2, h3, h5⟩)
      hfds_pt
      hℓ_loc_at
  exact ⟨ha, Pr, Γ, Φ, R, Ps, lamS, lamA, hPs0, hPb_pos, φS, φA_h, hPE, hPμ, hPF,
    HΓ, HΦ, HR, hRd, hSph, ⟨ξm, hξm0, hmax, hPs_eq⟩,
    hlamS_neg, hlamS_abs_pk, hlamA_abs_pk, hlam_ne,
    hφS_eig, hφS_hilb, hφS_star, hφA_h_eig', hφA_h_0, hφA_h_star, hTherm_out, hModes_out⟩

end DriftSourceTheorem

end ThermoBlowup.Wave2

