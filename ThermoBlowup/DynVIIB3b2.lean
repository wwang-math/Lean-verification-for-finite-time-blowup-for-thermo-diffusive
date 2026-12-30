/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3b2): Frame Row-Derivative Estimate (`#45 uc8:E3frame`) and Connection Coefficients (`#48 uc8:kappa`)

Delivers 2 of the 19 Part VIIB repaired statements from `DynStmtR5.lean`:
- `#45` `uc8_E3frame_of` (`uc8:E3frame`, `DynStmtR5.uc8_E3frame_statement'`)
- `#48` `uc8_kappa_of`   (`uc8:kappa`,   `DynStmtR5.uc8_kappa_statement'`)

Chains `uc8_pinned_of` (`DynVIIB3a2.lean`), `uc8_Sj_of` (`DynVIIB1.lean`),
`fimiv7_spectral_statement'`, `fimiv7_residues_statement'`, `fimiv7_pinderivative_statement'`,
and the shared Parts III–IV helpers in `DynVIIB3b.lean`.
-/
import ThermoBlowup.DynVIIB3b

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Shared helpers for `uc8:E3frame` and `uc8:kappa` -/

section Helpers3b2

/-- `R10.pinX` of a real-valued element of `H2Space a` is purely real. -/
lemma pinX_eq_ofReal_re_of_real {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} {U : H2Space a}
    (hreal : ∀ x ≥ 0, (ouRep D.ha U.2 x).im = 0) :
    R10.pinX D.ha wPin (refP ν β) (profW' ν β) U =
      (((R10.pinX D.ha wPin (refP ν β) (profW' ν β) U).re : ℝ) : ℂ) := by
  have hraw : R10.pinRawX D.ha wPin (refP ν β) U =
      (((R10.pinRawX D.ha wPin (refP ν β) U).re : ℝ) : ℂ) := by
    unfold R10.pinRawX R10.pinRawC
    have hcongr : (∫ x in Ioi (0 : ℝ), ((wPin (innerC0 + refP ν β * (x - 1)) : ℝ) : ℂ) * ouRep D.ha U.2 x) =
        ∫ x in Ioi (0 : ℝ), (((wPin (innerC0 + refP ν β * (x - 1)) * (ouRep D.ha U.2 x).re : ℝ)) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      apply Complex.ext
      · simp
      · simp [hreal x (mem_Ioi.mp hx).le]
    have hreal_int : (∫ x in Ioi (0 : ℝ), (((wPin (innerC0 + refP ν β * (x - 1)) * (ouRep D.ha U.2 x).re : ℝ)) : ℂ)) =
        ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * (ouRep D.ha U.2 x).re : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcongr, hreal_int, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold R10.pinX
  rw [hraw, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Every output of `S.artRedInv' j` lies in `pairFormDomain D.ha`. -/
lemma artRedInv'_pairFormDomain {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) (g : H2Space a) :
    R10.pairFormDomain D.ha (S.artRedInv' j g) := by
  unfold FiveModeData.artRedInv'
  simp only [add_apply, mul_apply_eq_comp, smul_apply]
  obtain ⟨hdom_red, _⟩ := reducedRes_dom_and_eq S j (S.projComp g)
  have hfd_red : R10.pairFormDomain D.ha (S.reducedRes j (S.projComp g)) :=
    R10.pairFormDomain.of_ouDomain hdom_red
  have hcent : S.projCentral g =
      S.psi .weak g • (S.phi .weak : H2Space a) + S.psi .amp g • (S.phi .amp : H2Space a) := by
    unfold FiveModeData.projCentral; rw [S.hcentral_split]
    simp only [add_apply, S.hpsi_riesz]
  have hfd_cent : R10.pairFormDomain D.ha (S.projCentral g) := by
    rw [hcent]
    exact (R10.pairFormDomain.of_ouDomain (S.phi .weak).2).smul _ |>.add
      ((R10.pairFormDomain.of_ouDomain (S.phi .amp).2).smul _)
  exact hfd_red.add (hfd_cent.smul _)

set_option maxHeartbeats 400000 in
/-- Pin bound transferring `S.artRedInv' j` to `S.reducedRes j` via central modes (`j ∈ frameModes`). -/
lemma reducedRes_pinX_central_bound {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j : ModeIdx} (hj : j ∈ frameModes) {Npar_val : ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ a) (hP0 : 0 < refP ν β)
    (hμ0 : 0 < refMu ν β) (hμa : refMu ν β ≤ a / 10)
    (hlam_j : (9 / 10) * a ≤ S.eig j)
    (hlam_amp : S.eig .amp ≤ 2 * ν⁻¹ * refMu ν β)
    (hpin_cent : ∀ i ∈ centralModes, |S.pinCoeff i| ≤ Npar_val / refP ν β)
    (g : H2Space a) :
    ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.reducedRes j g)‖ ≤
      ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.artRedInv' j g)‖ +
        (4 / a) * (Npar_val / refP ν β) * (‖S.psi .weak g‖ + ‖S.psi .amp g‖) := by
  have ha0 : 0 < a := by linarith only [ha5]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have hcoef : ∀ i ∈ centralModes,
      ‖(((S.eig j - S.eig i : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹)‖ ≤ 4 / a := fun i hi => by
    have hsep : a / 2 ≤ S.eig j - S.eig i := by
      simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · linarith only [hlam_j, S.heig_weak_neg, ha0]
      · have h1 : S.eig .amp ≤ 3 * refMu ν β := by
          have := mul_le_mul_of_nonneg_right hνi (show 0 ≤ 2 * refMu ν β by positivity)
          linarith only [hlam_amp, this, show ν⁻¹ * (2 * refMu ν β) = 2 * ν⁻¹ * refMu ν β by ring]
        linarith only [hlam_j, h1, hμa, ha0]
    have hsum : a / 2 ≤ S.eig j + a := by linarith only [hlam_j, ha0]
    have h1 : ‖(((S.eig j - S.eig i : ℝ) : ℂ)⁻¹)‖ ≤ 2 / a := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hsep, ha0])]
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [hsep, ha0]) ha0]; linarith only [hsep]
    have h2 : ‖(((S.eig j + a : ℝ) : ℂ)⁻¹)‖ ≤ 2 / a := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hsum, ha0])]
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [hsum, ha0]) ha0]; linarith only [hsum]
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2, show (2 : ℝ) / a + 2 / a = 4 / a by ring])
  have hdec := reducedRes_eq_artRedInv'_add_central S hj g
  have hsum_pair : (∑ i ∈ centralModes,
      ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi i g) •
        (S.phi i : H2Space a)) =
      ((((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .weak g) •
        (S.phi .weak : H2Space a) +
      ((((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .amp g) •
        (S.phi .amp : H2Space a) := by
    unfold centralModes; rw [Finset.sum_pair (by decide)]
  rw [hsum_pair] at hdec
  have hfd_art := artRedInv'_pairFormDomain S j g
  have hfd_w := R10.pairFormDomain.of_ouDomain (S.phi .weak).2
  have hfd_a := R10.pairFormDomain.of_ouDomain (S.phi .amp).2
  have hpin_eq : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.reducedRes j g) =
      R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.artRedInv' j g) +
      ((((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .weak g) *
        R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .weak : H2Space a) +
      ((((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .amp g) *
        R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space a) := by
    let cw : ℂ := (((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .weak g
    let ca : ℂ := (((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .amp g
    have hp1 : R10.pinX D.ha wPin (refP ν β) (profW' ν β)
          (S.artRedInv' j g + (cw • (S.phi .weak : H2Space a) + ca • (S.phi .amp : H2Space a))) =
        R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.artRedInv' j g) +
        R10.pinX D.ha wPin (refP ν β) (profW' ν β) (cw • (S.phi .weak : H2Space a) + ca • (S.phi .amp : H2Space a)) :=
      R10.pinX_add hP0 S.hwPin.1.continuous S.hwPin.2.1 hfd_art.2
        (add_mem_formDomain D.ha (smul_mem_formDomain D.ha cw hfd_w.2) (smul_mem_formDomain D.ha ca hfd_a.2))
    have hp2 : R10.pinX D.ha wPin (refP ν β) (profW' ν β)
          (cw • (S.phi .weak : H2Space a) + ca • (S.phi .amp : H2Space a)) =
        R10.pinX D.ha wPin (refP ν β) (profW' ν β) (cw • (S.phi .weak : H2Space a)) +
        R10.pinX D.ha wPin (refP ν β) (profW' ν β) (ca • (S.phi .amp : H2Space a)) :=
      R10.pinX_add hP0 S.hwPin.1.continuous S.hwPin.2.1
        (smul_mem_formDomain D.ha cw hfd_w.2) (smul_mem_formDomain D.ha ca hfd_a.2)
    have hp3 : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (cw • (S.phi .weak : H2Space a)) =
        cw * R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .weak : H2Space a) :=
      R10.pinX_smul hP0 S.hwPin.1.continuous S.hwPin.2.1 cw hfd_w.2
    have hp4 : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (ca • (S.phi .amp : H2Space a)) =
        ca * R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space a) :=
      R10.pinX_smul hP0 S.hwPin.1.continuous S.hwPin.2.1 ca hfd_a.2
    rw [hdec]
    exact hp1.trans (by rw [hp2, hp3, hp4, ← add_assoc])
  have hpin_w : ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .weak : H2Space a)‖ ≤ Npar_val / refP ν β := by
    rw [pinX_eq_ofReal_re_of_real (D := D) (fun x hx => (S.hphi_real .weak x hx).2), Complex.norm_real, Real.norm_eq_abs]
    exact hpin_cent .weak (by simp [centralModes])
  have hpin_a : ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space a)‖ ≤ Npar_val / refP ν β := by
    rw [pinX_eq_ofReal_re_of_real (D := D) (fun x hx => (S.hphi_real .amp x hx).2), Complex.norm_real, Real.norm_eq_abs]
    exact hpin_cent .amp (by simp [centralModes])
  rw [hpin_eq]
  have hw_bd : ‖((((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .weak g) *
      R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .weak : H2Space a)‖ ≤
      (4 / a) * (Npar_val / refP ν β) * ‖S.psi .weak g‖ := by
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul_of_nonneg_right (hcoef .weak (by simp [centralModes])) (norm_nonneg (S.psi .weak g))
    have h2 := mul_le_mul h1 hpin_w (norm_nonneg _) (by positivity)
    linarith only [h2, show 4 / a * ‖S.psi .weak g‖ * (Npar_val / refP ν β) =
      4 / a * (Npar_val / refP ν β) * ‖S.psi .weak g‖ by ring]
  have ha_bd : ‖((((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .amp g) *
      R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space a)‖ ≤
      (4 / a) * (Npar_val / refP ν β) * ‖S.psi .amp g‖ := by
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul_of_nonneg_right (hcoef .amp (by simp [centralModes])) (norm_nonneg (S.psi .amp g))
    have h2 := mul_le_mul h1 hpin_a (norm_nonneg _) (by positivity)
    linarith only [h2, show 4 / a * ‖S.psi .amp g‖ * (Npar_val / refP ν β) =
      4 / a * (Npar_val / refP ν β) * ‖S.psi .amp g‖ by ring]
  calc ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.artRedInv' j g) +
          ((((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .weak g) *
            R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .weak : H2Space a) +
          ((((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .amp g) *
            R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space a)‖
      ≤ ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.artRedInv' j g) +
          ((((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .weak g) *
            R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .weak : H2Space a)‖ +
        ‖((((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .amp g) *
            R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space a)‖ := norm_add_le _ _
    _ ≤ ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.artRedInv' j g)‖ +
        ‖((((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .weak g) *
            R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .weak : H2Space a)‖ +
        ‖((((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ - ((S.eig j + a : ℝ) : ℂ)⁻¹) * S.psi .amp g) *
            R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .amp : H2Space a)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith only [hw_bd, ha_bd]

set_option maxHeartbeats 600000 in
/-- `MemLp` of `h[u, v] = (Ė u + (E f)̇ v) / √E` and `𝓛̇(u, v)`, plus exact Hilbert-space
decomposition `𝓛̇ (u, v) = ȧ D(u, v) + μ̇ (u, 0) + C_r h[u, v]`. -/
lemma hY_memLp_and_Ldot_decomp {ν β a P M Cf cf ηh Npar_val : ℝ}
    {D : ProfileCoupledData ν β a} {u v u1 v1 : ℝ → ℝ}
    (ha0 : 0 < a) (hP1e8 : 10 ^ 8 ≤ P) (hM10 : 10 ≤ M)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hNpar : 0 < Npar_val)
    (hlogP10 : 10 ≤ Real.log P) (hηh_logP : |ηh| ≤ Real.log P)
    (hxMm_lo : 1 / 2 ≤ cutPoint (-M) P)
    (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_glob : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2)
    (hH3a : ∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 →
      profF ν β x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh))))
    (hhot_sqrtEf : ∀ x ≥ 2, √(profEvalE ν β x) * profF ν β x ≤ P ^ (-6 : ℝ))
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_strip : ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_val * (1 + M * Real.log P) * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * (1 + M * Real.log P) * profEvalE ν β x)
    (hEdot_cold : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-M) P),
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_val * P * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * P ^ 2 * profEvalE ν β x)
    (hEdot_hot : ∀ x ≥ cutPoint M P,
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_val * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤
        Npar_val * P * (1 + x) * profEvalE ν β x * profF ν β x)
    (huv_d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u1 x) x ∧ HasDerivAt v (v1 x) x)
    (huc : ContinuousOn u (Ici 0)) (hvc : ContinuousOn v (Ici 0))
    (hu1c : ContinuousOn u1 (Ici 0)) (hv1c : ContinuousOn v1 (Ici 0))
    (pu : PolyGrowth u) (pv : PolyGrowth v) (pu1 : PolyGrowth u1) (pv1 : PolyGrowth v1) :
    let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
    let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
    let hY := fun x => (Edot x * u x + Efdot x * v x) / √(profEvalE ν β x)
    MemLp (fun x => (hY x : ℂ)) 2 (ouMeasure a) ∧
    ‖R10.toLpOU a (fun x => (hY x : ℂ))‖ = xNorm a hY ∧
    MemLp (fun x => (linOpDotPtU ν β u v x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (linOpDotPtV ν β u v x : ℂ)) 2 (ouMeasure a) ∧
    ((R10.toLpOU a (fun x => (linOpDotPtU ν β u v x : ℂ)),
      R10.toLpOU a (fun x => (linOpDotPtV ν β u v x : ℂ))) : H2Space a) =
      (refDot (refA ν) β : ℂ) •
        (R10.toLpOU a (fun x => (dilOp u x : ℂ)), R10.toLpOU a (fun x => (dilOp v x : ℂ))) +
      (refDot (refMu ν) β : ℂ) •
        (R10.toLpOU a (fun x => (u x : ℂ)), (0 : HSpace a)) +
      R10.burnSource ν D.prof (R10.toLpOU a (fun x => (hY x : ℂ))) := by
  intro Edot Efdot hY
  have hP0 : 0 < P := by linarith only [hP1e8]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hE_ae : AEStronglyMeasurable (fun x => √(profEvalE ν β x)) (volume.restrict (Ioi 0)) :=
    (Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  have hu_ae : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
    (huc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hv_ae : AEStronglyMeasurable v (volume.restrict (Ioi 0)) :=
    (hvc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hsh_ae : AEStronglyMeasurable (fun x => Edot x * u x + Efdot x * v x) (volume.restrict (Ioi 0)) :=
    ((hEdot_m.aestronglyMeasurable.mul hu_ae).add (hEfdot_m.aestronglyMeasurable.mul hv_ae))
  have hhY_ae : AEStronglyMeasurable hY (volume.restrict (Ioi 0)) := by
    have heq : hY = fun x => (Edot x * u x + Efdot x * v x) * (√(profEvalE ν β x))⁻¹ :=
      funext fun x => div_eq_mul_inv _ _
    have hE_inv_ae : AEStronglyMeasurable (fun x => (√(profEvalE ν β x))⁻¹) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).inv₀
        fun x hx => (Real.sqrt_pos.mpr (hEf_pos x (mem_Ioi.mp hx).le).2).ne').aestronglyMeasurable measurableSet_Ioi
    rw [heq]; exact hsh_ae.mul hE_inv_ae
  -- Pointwise polynomial growth of `hY` on `Ioi 0`
  have ⟨Cu, ku, hCu⟩ := pu; have ⟨Cv, kv, hCv⟩ := pv
  obtain ⟨Ch, hCh_eq⟩ : ∃ Ch : ℝ, Ch = 4 * Npar_val * (1 + M * Real.log P + P ^ 2) *
      (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (max Cu 0 + max Cv 0 + 1) := ⟨_, rfl⟩
  have hCh_nn : 0 ≤ Ch := by rw [hCh_eq]; positivity
  have hhY_poly : ∀ x ≥ 0, |hY x| ≤ Ch * (1 + x) ^ (max ku kv + 2) := fun x hx => by
    have hEpos : 0 < profEvalE ν β x := (hEf_pos x hx).2
    have hsE_pos : 0 < √(profEvalE ν β x) := Real.sqrt_pos.mpr hEpos
    have hsE_le : √(profEvalE ν β x) ≤ 3 * P := by
      have h1 : √(profEvalE ν β x) ≤ √((3 * P) ^ 2) :=
        Real.sqrt_le_sqrt ((hE_glob x hx).trans (by nlinarith only [sq_nonneg P]))
      exact h1.trans_eq (Real.sqrt_sq (by positivity))
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have hu_bd : |u x| ≤ max Cu 0 * (1 + x) ^ max ku kv :=
      (hCu x hx).trans (mul_le_mul (le_max_left Cu 0) (pow_le_pow_right₀ h1x (le_max_left ku kv))
        (by positivity) (le_max_right Cu 0))
    have hv_bd : |v x| ≤ max Cv 0 * (1 + x) ^ max ku kv :=
      (hCv x hx).trans (mul_le_mul (le_max_left Cv 0) (pow_le_pow_right₀ h1x (le_max_right ku kv))
        (by positivity) (le_max_right Cv 0))
    have huv_bd : |u x| + |v x| ≤ (max Cu 0 + max Cv 0 + 1) * (1 + x) ^ max ku kv := by
      linarith only [hu_bd, hv_bd, pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) (max ku kv)]
    have h1x_pow : (1 + x) ^ max ku kv ≤ (1 + x) ^ (max ku kv + 2) :=
      pow_le_pow_right₀ h1x (by omega)
    have h1x_mul : (1 + x) * (1 + x) ^ max ku kv ≤ (1 + x) ^ (max ku kv + 2) := by
      have : (1 + x) * (1 + x) ^ max ku kv = (1 + x) ^ (max ku kv + 1) := by rw [pow_succ, mul_comm]
      rw [this]; exact pow_le_pow_right₀ h1x (by omega)
    -- Bound `|Edot x| / √(E x)` and `|Efdot x| / √(E x)` on each of the 3 zones
    have hdiv_bd : (|Edot x| + |Efdot x|) / √(profEvalE ν β x) ≤
        4 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) := by
      have hfac1 : 1 ≤ 1 + Cf * Real.exp (cf * |ηh|) + 1 := by
        have : 0 ≤ Cf * Real.exp (cf * |ηh|) := by positivity
        linarith only [this]
      by_cases hcold : x ≤ cutPoint (-M) P
      · obtain ⟨h1, h2⟩ := hEdot_cold x ⟨hx, hcold⟩
        have hsum : (|Edot x| + |Efdot x|) / √(profEvalE ν β x) ≤ Npar_val * (P + P ^ 2) * √(profEvalE ν β x) := by
          rw [div_le_iff₀ hsE_pos]
          have hsq : √(profEvalE ν β x) * √(profEvalE ν β x) = profEvalE ν β x := Real.mul_self_sqrt hEpos.le
          have hr : Npar_val * (P + P ^ 2) * √(profEvalE ν β x) * √(profEvalE ν β x) =
              Npar_val * P * profEvalE ν β x + Npar_val * P ^ 2 * profEvalE ν β x := by
            calc _ = Npar_val * (P + P ^ 2) * (√(profEvalE ν β x) * √(profEvalE ν β x)) := by ring
              _ = _ := by rw [hsq]; ring
          linarith only [h1, h2, hr]
        have hP2 : P + P ^ 2 ≤ 2 * (1 + M * Real.log P + P ^ 2) := by
          have : 0 ≤ M * Real.log P := by positivity
          nlinarith only [hP1, this]
        have hstep1 : Npar_val * (P + P ^ 2) * √(profEvalE ν β x) ≤
            Npar_val * (2 * (1 + M * Real.log P + P ^ 2)) * (3 * P) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP2 hNpar.le) hsE_le hsE_pos.le (by positivity)
        have hstep2 : 6 * Npar_val * (1 + M * Real.log P + P ^ 2) * P ≤
            4 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) := by
          have h2le : (2 : ℝ) ≤ 1 + Cf * Real.exp (cf * |ηh|) + 1 := by
            have : 0 ≤ Cf * Real.exp (cf * |ηh|) := by positivity
            linarith only [this]
          have hm1 : 6 * Npar_val * (1 + M * Real.log P + P ^ 2) * P ≤
              4 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P := by
            have hA : 0 ≤ Npar_val * (1 + M * Real.log P + P ^ 2) * P := by positivity
            have := mul_le_mul_of_nonneg_left h2le hA
            linarith only [this, hA,
              show 6 * Npar_val * (1 + M * Real.log P + P ^ 2) * P = 6 * (Npar_val * (1 + M * Real.log P + P ^ 2) * P) by ring,
              show 4 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P =
                4 * (Npar_val * (1 + M * Real.log P + P ^ 2) * P * (1 + Cf * Real.exp (cf * |ηh|) + 1)) by ring]
          exact hm1.trans (le_mul_of_one_le_right (by positivity) h1x)
        linarith only [hsum, hstep1, hstep2]
      · by_cases hstrip : x ≤ cutPoint M P
        · have hmem : x ∈ stripSet P M := by
            rw [stripSet_eq_Icc hP0 (by linarith only [hxMm_lo])]; exact ⟨le_of_not_ge hcold, hstrip⟩
          obtain ⟨h1, h2⟩ := hEdot_strip x hx hmem.2
          have hsum : (|Edot x| + |Efdot x|) / √(profEvalE ν β x) ≤
              2 * Npar_val * (1 + M * Real.log P) * √(profEvalE ν β x) := by
            rw [div_le_iff₀ hsE_pos]
            have hsq : √(profEvalE ν β x) * √(profEvalE ν β x) = profEvalE ν β x := Real.mul_self_sqrt hEpos.le
            have hr : 2 * Npar_val * (1 + M * Real.log P) * √(profEvalE ν β x) * √(profEvalE ν β x) =
                2 * (Npar_val * (1 + M * Real.log P) * profEvalE ν β x) := by
              calc _ = 2 * Npar_val * (1 + M * Real.log P) * (√(profEvalE ν β x) * √(profEvalE ν β x)) := by ring
                _ = _ := by rw [hsq]; ring
            linarith only [h1, h2, hr]
          have hstep1 : 2 * Npar_val * (1 + M * Real.log P) * √(profEvalE ν β x) ≤
              6 * Npar_val * (1 + M * Real.log P + P ^ 2) * P := by
            have h1' : 1 + M * Real.log P ≤ 1 + M * Real.log P + P ^ 2 := by nlinarith only [sq_nonneg P]
            have := mul_le_mul (mul_le_mul_of_nonneg_left h1' (show 0 ≤ 2 * Npar_val by positivity))
              hsE_le hsE_pos.le (by positivity)
            linarith only [this]
          have hstep2 : 6 * Npar_val * (1 + M * Real.log P + P ^ 2) * P ≤
              4 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) := by
            have h2le : (2 : ℝ) ≤ 1 + Cf * Real.exp (cf * |ηh|) + 1 := by
              have : 0 ≤ Cf * Real.exp (cf * |ηh|) := by positivity
              linarith only [this]
            have hm1 : 6 * Npar_val * (1 + M * Real.log P + P ^ 2) * P ≤
                4 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P := by
              have hA : 0 ≤ Npar_val * (1 + M * Real.log P + P ^ 2) * P := by positivity
              have := mul_le_mul_of_nonneg_left h2le hA
              linarith only [this, hA,
                show 6 * Npar_val * (1 + M * Real.log P + P ^ 2) * P = 6 * (Npar_val * (1 + M * Real.log P + P ^ 2) * P) by ring,
                show 4 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P =
                  4 * (Npar_val * (1 + M * Real.log P + P ^ 2) * P * (1 + Cf * Real.exp (cf * |ηh|) + 1)) by ring]
            exact hm1.trans (le_mul_of_one_le_right (by positivity) h1x)
          linarith only [hsum, hstep1, hstep2]
        · have hhot : cutPoint M P ≤ x := le_of_not_ge hstrip
          obtain ⟨h1, h2⟩ := hEdot_hot x hhot
          have hsEf : √(profEvalE ν β x) * profF ν β x ≤ 3 * P * (1 + Cf * Real.exp (cf * |ηh|) + 1) := by
            by_cases hx2 : x ≤ 2
            · have hη_ge : M * Real.log P ≤ etaCoord P x := by
                unfold cutPoint at hhot; unfold etaCoord
                have h' : M * Real.log P - innerC0 ≤ (x - 1) * P := (div_le_iff₀ hP0).mp (by linarith only [hhot])
                linarith only [h']
              have hη : ηh ≤ etaCoord P x := by
                have h1 := le_abs_self ηh
                nlinarith only [hM10, hlogP10, hηh_logP, hη_ge, h1]
              have hf1 := hH3a x hx hη hx2
              have hexp : Real.exp (-(cf * (etaCoord P x - ηh))) ≤ Real.exp (cf * |ηh|) := by
                apply Real.exp_le_exp.mpr
                have hη0 : 0 ≤ etaCoord P x := by nlinarith only [hM10, hlogP10, hη_ge]
                have hηh : ηh ≤ |ηh| := le_abs_self ηh
                nlinarith only [hcf, hη0, hηh]
              have hf2 : profF ν β x ≤ Cf * Real.exp (cf * |ηh|) :=
                hf1.trans (mul_le_mul_of_nonneg_left hexp hCf.le)
              exact mul_le_mul hsE_le (hf2.trans (by linarith)) (hEf_pos x hx).1.le (by positivity)
            · have h3 := hhot_sqrtEf x (le_of_not_ge hx2)
              have hP6 : P ^ (-6 : ℝ) ≤ 1 := by
                rw [Real.rpow_neg hP0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hP1 (by norm_num))
              calc √(profEvalE ν β x) * profF ν β x ≤ 1 := h3.trans hP6
                _ ≤ 3 * P * (1 + Cf * Real.exp (cf * |ηh|) + 1) := by nlinarith only [hP1, hfac1]
          have hsum : (|Edot x| + |Efdot x|) / √(profEvalE ν β x) ≤
              Npar_val * √(profEvalE ν β x) + Npar_val * P * (1 + x) * (√(profEvalE ν β x) * profF ν β x) := by
            rw [div_le_iff₀ hsE_pos]
            have hsq : √(profEvalE ν β x) * √(profEvalE ν β x) = profEvalE ν β x := Real.mul_self_sqrt hEpos.le
            have h1' : Npar_val * √(profEvalE ν β x) * √(profEvalE ν β x) = Npar_val * profEvalE ν β x := by
              rw [mul_assoc, hsq]
            have h2' : Npar_val * P * (1 + x) * (√(profEvalE ν β x) * profF ν β x) * √(profEvalE ν β x) =
                Npar_val * P * (1 + x) * profEvalE ν β x * profF ν β x := by
              calc _ = Npar_val * P * (1 + x) * (√(profEvalE ν β x) * √(profEvalE ν β x)) * profF ν β x := by ring
                _ = _ := by rw [hsq]
            linarith only [h1, h2, h1', h2',
              show (Npar_val * √(profEvalE ν β x) + Npar_val * P * (1 + x) * (√(profEvalE ν β x) * profF ν β x)) *
                  √(profEvalE ν β x) =
                Npar_val * √(profEvalE ν β x) * √(profEvalE ν β x) +
                  Npar_val * P * (1 + x) * (√(profEvalE ν β x) * profF ν β x) * √(profEvalE ν β x) by ring]
          have ht1 : Npar_val * √(profEvalE ν β x) ≤ 3 * Npar_val * P := by nlinarith only [hsE_le, hNpar]
          have ht2 : Npar_val * P * (1 + x) * (√(profEvalE ν β x) * profF ν β x) ≤
              3 * Npar_val * P ^ 2 * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) := by
            have := mul_le_mul_of_nonneg_left hsEf (show 0 ≤ Npar_val * P * (1 + x) by positivity)
            have hP2 : P * P ≤ P ^ 2 * P := by nlinarith only [hP1, sq_nonneg P]
            calc _ ≤ Npar_val * P * (1 + x) * (3 * P * (1 + Cf * Real.exp (cf * |ηh|) + 1)) := this
              _ = 3 * Npar_val * (P * P) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * (1 + x) := by ring
              _ ≤ 3 * Npar_val * (P ^ 2 * P) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * (1 + x) := by
                have hA : 0 ≤ 3 * Npar_val * (1 + Cf * Real.exp (cf * |ηh|) + 1) * (1 + x) := by positivity
                have hm := mul_le_mul_of_nonneg_right hP2 hA
                linarith only [hm,
                  show 3 * Npar_val * (P * P) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * (1 + x) =
                    (P * P) * (3 * Npar_val * (1 + Cf * Real.exp (cf * |ηh|) + 1) * (1 + x)) by ring,
                  show 3 * Npar_val * (P ^ 2 * P) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * (1 + x) =
                    (P ^ 2 * P) * (3 * Npar_val * (1 + Cf * Real.exp (cf * |ηh|) + 1) * (1 + x)) by ring]
              _ = _ := by ring
          have hP_le : P ^ 2 ≤ 1 + M * Real.log P + P ^ 2 := by
            have : 0 ≤ M * Real.log P := by positivity
            linarith only [this]
          have h1le : 1 ≤ 1 + M * Real.log P + P ^ 2 := by nlinarith only [hP1, hP_le]
          have ht1' : 3 * Npar_val * P ≤
              Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) := by
            have h3 : (3 : ℝ) ≤ (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) := by
              have : 3 ≤ 1 + M * Real.log P + P ^ 2 := by nlinarith only [hP1e8, hP_le]
              nlinarith only [this, hfac1]
            have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Npar_val * P by positivity)
            calc 3 * Npar_val * P = Npar_val * P * 3 := by ring
              _ ≤ Npar_val * P * ((1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1)) := this
              _ = Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P := by ring
              _ ≤ _ := le_mul_of_one_le_right (by positivity) h1x
          have ht2' : 3 * Npar_val * P ^ 2 * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) ≤
              3 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) := by
            have hA : 0 ≤ 3 * Npar_val * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) := by positivity
            have hm := mul_le_mul_of_nonneg_right hP_le hA
            linarith only [hm,
              show 3 * Npar_val * P ^ 2 * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) =
                P ^ 2 * (3 * Npar_val * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x)) by ring,
              show 3 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x) =
                (1 + M * Real.log P + P ^ 2) * (3 * Npar_val * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x)) by ring]
          linarith only [hsum, ht1, ht2, ht1', ht2']
    calc |hY x| = |Edot x * u x + Efdot x * v x| / √(profEvalE ν β x) := by
          unfold hY; rw [abs_div, abs_of_pos hsE_pos]
      _ ≤ (|Edot x| * |u x| + |Efdot x| * |v x|) / √(profEvalE ν β x) := by
          apply div_le_div_of_nonneg_right _ hsE_pos.le
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ ((|Edot x| + |Efdot x|) * (|u x| + |v x|)) / √(profEvalE ν β x) := by
          apply div_le_div_of_nonneg_right _ hsE_pos.le
          nlinarith only [abs_nonneg (Edot x), abs_nonneg (Efdot x), abs_nonneg (u x), abs_nonneg (v x)]
      _ = ((|Edot x| + |Efdot x|) / √(profEvalE ν β x)) * (|u x| + |v x|) := by ring
      _ ≤ (4 * Npar_val * (1 + M * Real.log P + P ^ 2) * (1 + Cf * Real.exp (cf * |ηh|) + 1) * P * (1 + x)) *
            ((max Cu 0 + max Cv 0 + 1) * (1 + x) ^ max ku kv) :=
          mul_le_mul hdiv_bd huv_bd (by positivity) (by positivity)
      _ = Ch * ((1 + x) * (1 + x) ^ max ku kv) := by rw [hCh_eq]; ring
      _ ≤ Ch * (1 + x) ^ (max ku kv + 2) := mul_le_mul_of_nonneg_left h1x_mul hCh_nn
  have hi_hY : IntegrableOn (fun x => hY x ^ 2 * gw a x) (Ioi 0) := by
    have hdom : PolyGrowth (fun x => Ch * (1 + x) ^ (max ku kv + 2)) :=
      (((PolyGrowth.const 1).add PolyGrowth.id').pow _).const_mul Ch
    have hdom_c : ContinuousOn (fun x => Ch * (1 + x) ^ (max ku kv + 2)) (Ici 0) :=
      (continuous_const.mul ((continuous_const.add continuous_id).pow (max ku kv + 2))).continuousOn
    exact ((hdom.pow 2).integrableOn ha0 (hdom_c.pow 2)).mono'
      ((hhY_ae.pow 2).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hhY_poly x (mem_Ioi.mp hx).le) 2
        rw [sq_abs] at h1
        exact mul_le_mul_of_nonneg_right h1 (gw_pos a x).le))
  obtain ⟨hhY_mem, hhY_norm⟩ := memLp_of_integrableOn_sq_gw hhY_ae hi_hY
  have hsh_mem : MemLp (fun x => ((√(profEvalE ν β x) * hY x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have hsh_ae2 : AEStronglyMeasurable (fun x => √(profEvalE ν β x) * hY x) (volume.restrict (Ioi 0)) :=
      hE_ae.mul hhY_ae
    have hdom : PolyGrowth (fun x => 3 * P * (Ch * (1 + x) ^ (max ku kv + 2))) :=
      ((((PolyGrowth.const 1).add PolyGrowth.id').pow _).const_mul Ch).const_mul (3 * P)
    have hdom_c : ContinuousOn (fun x => 3 * P * (Ch * (1 + x) ^ (max ku kv + 2))) (Ici 0) :=
      (continuous_const.mul (continuous_const.mul ((continuous_const.add continuous_id).pow (max ku kv + 2)))).continuousOn
    have hi_sh : IntegrableOn (fun x => (√(profEvalE ν β x) * hY x) ^ 2 * gw a x) (Ioi 0) :=
      ((hdom.pow 2).integrableOn ha0 (hdom_c.pow 2)).mono'
        ((hsh_ae2.pow 2).mul (continuous_gw a).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
          have hsE_le : √(profEvalE ν β x) ≤ 3 * P :=
            (Real.sqrt_le_sqrt ((hE_glob x (mem_Ioi.mp hx).le).trans (by nlinarith only [sq_nonneg P]))).trans_eq
              (Real.sqrt_sq (by positivity))
          have h1 : |√(profEvalE ν β x) * hY x| ≤ 3 * P * (Ch * (1 + x) ^ (max ku kv + 2)) := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul hsE_le (hhY_poly x (mem_Ioi.mp hx).le) (abs_nonneg _) (by positivity)
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          exact mul_le_mul_of_nonneg_right h2 (gw_pos a x).le))
    exact (memLp_of_integrableOn_sq_gw hsh_ae2 hi_sh).1
  have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
    unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
  have hu_mem := (memLp_of_polyGrowth ha0 huc pu).1
  have hDu_mem : MemLp (fun x => (dilOp u x : ℂ)) 2 (ouMeasure a) := by
    have h1 := (memLp_of_polyGrowth ha0 (continuousOn_id.mul hu1c).neg (PolyGrowth.id'.mul pu1).neg).1
    exact h1.ae_eq (hae_pos.mono fun x hx => by
      change ((-(x * u1 x) : ℝ) : ℂ) = (dilOp u x : ℂ)
      rw [dilOp, (huv_d x hx).1.deriv])
  have hDv_mem : MemLp (fun x => (dilOp v x : ℂ)) 2 (ouMeasure a) := by
    have h1 := (memLp_of_polyGrowth ha0 (continuousOn_id.mul hv1c).neg (PolyGrowth.id'.mul pv1).neg).1
    exact h1.ae_eq (hae_pos.mono fun x hx => by
      change ((-(x * v1 x) : ℝ) : ℂ) = (dilOp v x : ℂ)
      rw [dilOp, (huv_d x hx).2.deriv])
  have hsh_neg_mem : MemLp (fun x => ((-(√(profEvalE ν β x) * hY x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have : (fun x => ((-(√(profEvalE ν β x) * hY x) : ℝ) : ℂ)) = -(fun x => ((√(profEvalE ν β x) * hY x : ℝ) : ℂ)) :=
      funext fun _ => by simp
    rw [this]; exact hsh_mem.neg
  have hsh_nu_mem : MemLp (fun x => ((ν⁻¹ * (√(profEvalE ν β x) * hY x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have : (fun x => ((ν⁻¹ * (√(profEvalE ν β x) * hY x) : ℝ) : ℂ)) =
        ((ν⁻¹ : ℝ) : ℂ) • (fun x => ((√(profEvalE ν β x) * hY x : ℝ) : ℂ)) :=
      funext fun _ => by simp
    rw [this]; exact hsh_mem.const_smul _
  have hLu_ae : (fun x => (linOpDotPtU ν β u v x : ℂ)) =ᵐ[ouMeasure a]
      fun x => (refDot (refA ν) β : ℂ) * (dilOp u x : ℂ) + (refDot (refMu ν) β : ℂ) * (u x : ℂ) +
        ((-(√(profEvalE ν β x) * hY x) : ℝ) : ℂ) :=
    hae_pos.mono fun x hx => by
      have hEpos : 0 < profEvalE ν β x := (hEf_pos x hx.le).2
      have hmul : √(profEvalE ν β x) * hY x = Edot x * u x + Efdot x * v x := by
        unfold hY; exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hEpos).ne'
      dsimp only
      rw [linOpDotPtU_eq_linOpDotU]
      unfold linOpDotU
      change ((refDot (refA ν) β * dilOp u x + refDot (refMu ν) β * u x - (Edot x * u x + Efdot x * v x) : ℝ) : ℂ) = _
      rw [← hmul]; push_cast; ring
  have hLv_ae : (fun x => (linOpDotPtV ν β u v x : ℂ)) =ᵐ[ouMeasure a]
      fun x => (refDot (refA ν) β : ℂ) * (dilOp v x : ℂ) + ((ν⁻¹ * (√(profEvalE ν β x) * hY x) : ℝ) : ℂ) :=
    hae_pos.mono fun x hx => by
      have hEpos : 0 < profEvalE ν β x := (hEf_pos x hx.le).2
      have hmul : √(profEvalE ν β x) * hY x = Edot x * u x + Efdot x * v x := by
        unfold hY; exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hEpos).ne'
      dsimp only
      rw [linOpDotPtV_eq_linOpDotV]
      unfold linOpDotV
      change ((refDot (refA ν) β * dilOp v x + ν⁻¹ * (Edot x * u x + Efdot x * v x) : ℝ) : ℂ) = _
      rw [← hmul]; push_cast; ring
  have hLu_mem : MemLp (fun x => (linOpDotPtU ν β u v x : ℂ)) 2 (ouMeasure a) :=
    (((hDu_mem.const_mul _).add (hu_mem.const_mul _)).add hsh_neg_mem).ae_eq hLu_ae.symm
  have hLv_mem : MemLp (fun x => (linOpDotPtV ν β u v x : ℂ)) 2 (ouMeasure a) :=
    ((hDv_mem.const_mul _).add hsh_nu_mem).ae_eq hLv_ae.symm
  refine ⟨hhY_mem, hhY_norm, hLu_mem, hLv_mem, ?_⟩
  rw [burnSource_toLpOU_eq (D := D) hhY_mem hsh_mem]
  apply Prod.ext
  · change R10.toLpOU a (fun x => (linOpDotPtU ν β u v x : ℂ)) =
      (refDot (refA ν) β : ℂ) • R10.toLpOU a (fun x => (dilOp u x : ℂ)) +
      (refDot (refMu ν) β : ℂ) • R10.toLpOU a (fun x => (u x : ℂ)) +
      R10.toLpOU a (fun x => ((-(√(profEvalE ν β x) * hY x) : ℝ) : ℂ))
    rw [R10.toLpOU_eq_of_memLp hLu_mem, R10.toLpOU_eq_of_memLp hDu_mem,
      R10.toLpOU_eq_of_memLp hu_mem, R10.toLpOU_eq_of_memLp hsh_neg_mem]
    refine Lp.ext ?_
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp hLu_mem,
      Lp.coeFn_add ((refDot (refA ν) β : ℂ) • hDu_mem.toLp _ + (refDot (refMu ν) β : ℂ) • hu_mem.toLp _)
        (hsh_neg_mem.toLp _),
      Lp.coeFn_add ((refDot (refA ν) β : ℂ) • hDu_mem.toLp _) ((refDot (refMu ν) β : ℂ) • hu_mem.toLp _),
      Lp.coeFn_smul (refDot (refA ν) β : ℂ) (hDu_mem.toLp _),
      Lp.coeFn_smul (refDot (refMu ν) β : ℂ) (hu_mem.toLp _),
      MeasureTheory.MemLp.coeFn_toLp hDu_mem,
      MeasureTheory.MemLp.coeFn_toLp hu_mem,
      MeasureTheory.MemLp.coeFn_toLp hsh_neg_mem, hLu_ae] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · change R10.toLpOU a (fun x => (linOpDotPtV ν β u v x : ℂ)) =
      (refDot (refA ν) β : ℂ) • R10.toLpOU a (fun x => (dilOp v x : ℂ)) +
      (refDot (refMu ν) β : ℂ) • (0 : HSpace a) +
      R10.toLpOU a (fun x => ((ν⁻¹ * (√(profEvalE ν β x) * hY x) : ℝ) : ℂ))
    rw [smul_zero, add_zero, R10.toLpOU_eq_of_memLp hLv_mem, R10.toLpOU_eq_of_memLp hDv_mem,
      R10.toLpOU_eq_of_memLp hsh_nu_mem]
    refine Lp.ext ?_
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp hLv_mem,
      Lp.coeFn_add ((refDot (refA ν) β : ℂ) • hDv_mem.toLp _) (hsh_nu_mem.toLp _),
      Lp.coeFn_smul (refDot (refA ν) β : ℂ) (hDv_mem.toLp _),
      MeasureTheory.MemLp.coeFn_toLp hDv_mem,
      MeasureTheory.MemLp.coeFn_toLp hsh_nu_mem, hLv_ae] with x h1 h2 h3 h4 h5 h6
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
    rw [h1, h2, h3, h4, h5, h6]

/-- From `𝓛 F_a = 2 a F_a + 2 μ F_0` and `QualHypQ' D`, the derivatives of `(refFaU, refFaV)`
have polynomial growth, so `𝓛̇ F_a` lies in `L²(ouMeasure a)`. -/
lemma refFa_deriv_polyGrowth_and_Ldot_memLp {ν β a P Cpar Npar_val Np_val : ℝ}
    {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hν23 : 2 / 3 ≤ ν) (ha0 : 0 < a) (hP0 : 0 < P) (hCpar : 0 < Cpar)
    (hμa : refMu ν β ≤ a / 4)
    (hQ' : QualHypQ' D)
    (hfc : ContinuousOn (profF ν β) (Ici 0)) (hf'c : ContinuousOn (profF' ν β) (Ici 0))
    (hw'c : ContinuousOn (profW' ν β) (Ici 0)) (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hprofE_c : Continuous (profE canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hprofF_c : Continuous (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_glob : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2)
    (hEf_glob : ∀ x ≥ 0, profEvalE ν β x * profF ν β x ≤ 10 * P ^ 2)
    (hadot_bd : |refDot (refA ν) β| ≤ 3) (hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * refMu ν β)
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_glob : ∀ x ≥ 0, |refDot (fun β' => profEvalE ν β' x) β| +
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * P ^ 2)
    (hFa_sm : ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧ ContDiff ℝ ∞ (refF0U ν β))
    (hH9_Fa : ∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ Np_val * P * (1 + x))
    (hF0_poly : ∀ x ≥ 0, |refF0U ν β x| ≤ Npar_val * P ^ 2 * (1 + x) ^ 2)
    (hLFa : D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
      ((2 * a : ℝ) : ℂ) • refColAt ν β a +
        ((2 * refMu ν β : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)) :
    MemLp (fun x => (linOpDotPtU ν β (refFaU ν β) (refFaV ν β) x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (linOpDotPtV ν β (refFaU ν β) (refFaV ν β) x : ℂ)) 2 (ouMeasure a) := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have hFaU_c : ContinuousOn (refFaU ν β) (Ici 0) := hFa_sm.1.continuous.continuousOn
  have hFaV_c : ContinuousOn (refFaV ν β) (Ici 0) := hFa_sm.2.1.continuous.continuousOn
  have hF0U_c : ContinuousOn (refF0U ν β) (Ici 0) := hFa_sm.2.2.continuous.continuousOn
  have pFaU : PolyGrowth (refFaU ν β) :=
    ⟨Np_val * P, 1, fun x hx => by rw [pow_one]; exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH9_Fa x hx)⟩
  have pFaV : PolyGrowth (refFaV ν β) :=
    ⟨Np_val * P, 1, fun x hx => by rw [pow_one]; exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hH9_Fa x hx)⟩
  have pF0U : PolyGrowth (refF0U ν β) := ⟨Npar_val * P ^ 2, 2, hF0_poly⟩
  let gu : ℝ → ℝ := fun x => -(a * refFaU ν β x) - 2 * refMu ν β * refF0U ν β x
  let gv : ℝ → ℝ := fun x => -(a * refFaV ν β x)
  have hgu_sm : ContDiff ℝ ∞ gu := (contDiff_const.mul hFa_sm.1).neg.sub (contDiff_const.mul hFa_sm.2.2)
  have hgv_sm : ContDiff ℝ ∞ gv := (contDiff_const.mul hFa_sm.2.1).neg
  have pgu : PolyGrowth gu := (pFaU.const_mul a).neg.sub (pF0U.const_mul (2 * refMu ν β))
  have pgv : PolyGrowth gv := (pFaV.const_mul a).neg
  have hgu_mem := (memLp_of_polyGrowth ha0 hgu_sm.continuous.continuousOn pgu).1
  have hgv_mem := (memLp_of_polyGrowth ha0 hgv_sm.continuous.continuousOn pgv).1
  have hFaU_mem := (memLp_of_polyGrowth ha0 hFaU_c pFaU).1
  have hFaV_mem := (memLp_of_polyGrowth ha0 hFaV_c pFaV).1
  have hF0U_mem := (memLp_of_polyGrowth ha0 hF0U_c pF0U).1
  have hrep_Fa := ouRep_refColAt_eq S hf'c hw'c ⟨Np_val * P, hH9_Fa⟩
  have hFa_toLp : refColAt ν β a =
      (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)), R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) := by
    have h1 := pair_eq_toLpOU_of_real ha0 (R10.pairFormDomain.of_ouDomain S.hFa_dom)
      (fun x hx => by rw [(hrep_Fa x hx).1, (hrep_Fa x hx).2]; simp)
    rw [h1]
    have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
      unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
    have h1u : R10.toLpOU a (fun x => ((ouRep D.ha (refColAt ν β a).1 |x|).re : ℂ)) =
        R10.toLpOU a (fun x => (refFaU ν β x : ℂ)) := by
      have hae : (fun x => ((ouRep D.ha (refColAt ν β a).1 |x|).re : ℂ)) =ᵐ[ouMeasure a]
          fun x => (refFaU ν β x : ℂ) :=
        hae_pos.mono fun x hx => by dsimp only; rw [abs_of_pos hx, (hrep_Fa x hx.le).1]; simp
      have hm := hFaU_mem.ae_eq hae.symm
      rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp hFaU_mem]
      exact Lp.ext ((MeasureTheory.MemLp.coeFn_toLp hm).trans (hae.trans (MeasureTheory.MemLp.coeFn_toLp hFaU_mem).symm))
    have h1v : R10.toLpOU a (fun x => ((ouRep D.ha (refColAt ν β a).2 |x|).re : ℂ)) =
        R10.toLpOU a (fun x => (refFaV ν β x : ℂ)) := by
      have hae : (fun x => ((ouRep D.ha (refColAt ν β a).2 |x|).re : ℂ)) =ᵐ[ouMeasure a]
          fun x => (refFaV ν β x : ℂ) :=
        hae_pos.mono fun x hx => by dsimp only; rw [abs_of_pos hx, (hrep_Fa x hx.le).2]; simp
      have hm := hFaV_mem.ae_eq hae.symm
      rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp hFaV_mem]
      exact Lp.ext ((MeasureTheory.MemLp.coeFn_toLp hm).trans (hae.trans (MeasureTheory.MemLp.coeFn_toLp hFaV_mem).symm))
    exact Prod.ext h1u h1v
  have hFa_eq : (a : ℂ) • refColAt ν β a - D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))) := by
    rw [hLFa, hFa_toLp]
    apply Prod.ext
    · change (a : ℂ) • R10.toLpOU a (fun x => (refFaU ν β x : ℂ)) -
          (((2 * a : ℝ) : ℂ) • R10.toLpOU a (fun x => (refFaU ν β x : ℂ)) +
            ((2 * refMu ν β : ℝ) : ℂ) • R10.toLpOU a (fun x => (refF0U ν β x : ℂ))) =
        R10.toLpOU a (fun x => (gu x : ℂ))
      rw [R10.toLpOU_eq_of_memLp hFaU_mem, R10.toLpOU_eq_of_memLp hF0U_mem, R10.toLpOU_eq_of_memLp hgu_mem]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((a : ℂ) • hFaU_mem.toLp _)
          (((2 * a : ℝ) : ℂ) • hFaU_mem.toLp _ + ((2 * refMu ν β : ℝ) : ℂ) • hF0U_mem.toLp _),
        Lp.coeFn_add (((2 * a : ℝ) : ℂ) • hFaU_mem.toLp _) (((2 * refMu ν β : ℝ) : ℂ) • hF0U_mem.toLp _),
        Lp.coeFn_smul (a : ℂ) (hFaU_mem.toLp _),
        Lp.coeFn_smul ((2 * a : ℝ) : ℂ) (hFaU_mem.toLp _),
        Lp.coeFn_smul ((2 * refMu ν β : ℝ) : ℂ) (hF0U_mem.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hFaU_mem, MeasureTheory.MemLp.coeFn_toLp hF0U_mem,
        MeasureTheory.MemLp.coeFn_toLp hgu_mem] with x h1 h2 h3 h4 h5 h6 h7 h8
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5, h6, h7, h8]; unfold gu; push_cast; ring
    · change (a : ℂ) • R10.toLpOU a (fun x => (refFaV ν β x : ℂ)) -
          (((2 * a : ℝ) : ℂ) • R10.toLpOU a (fun x => (refFaV ν β x : ℂ)) +
            ((2 * refMu ν β : ℝ) : ℂ) • (0 : HSpace a)) =
        R10.toLpOU a (fun x => (gv x : ℂ))
      rw [smul_zero, add_zero, R10.toLpOU_eq_of_memLp hFaV_mem, R10.toLpOU_eq_of_memLp hgv_mem]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((a : ℂ) • hFaV_mem.toLp _) (((2 * a : ℝ) : ℂ) • hFaV_mem.toLp _),
        Lp.coeFn_smul (a : ℂ) (hFaV_mem.toLp _), Lp.coeFn_smul ((2 * a : ℝ) : ℂ) (hFaV_mem.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hFaV_mem, MeasureTheory.MemLp.coeFn_toLp hgv_mem] with x h1 h2 h3 h4 h5
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
      rw [h1, h2, h3, h4, h5]; unfold gv; push_cast; ring
  have hguv_poly : ∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg := by
    obtain ⟨C1, k1, hC1⟩ := pgu; obtain ⟨C2, k2, hC2⟩ := pgv
    refine ⟨max C1 0 + max C2 0, max k1 k2, fun x hx => ?_⟩
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have h1 : |gu x| ≤ max C1 0 * (1 + x) ^ max k1 k2 :=
      (hC1 x hx).trans (mul_le_mul (le_max_left C1 0) (pow_le_pow_right₀ h1x (le_max_left k1 k2))
        (by positivity) (le_max_right C1 0))
    have h2 : |gv x| ≤ max C2 0 * (1 + x) ^ max k1 k2 :=
      (hC2 x hx).trans (mul_le_mul (le_max_left C2 0) (pow_le_pow_right₀ h1x (le_max_right k1 k2))
        (by positivity) (le_max_right C2 0))
    linarith only [h1, h2]
  obtain ⟨u1, u2, v1, v2, hu_d, hu1_d, hv_d, hv1_d, hu2_c, hv2_c, hu10, hv10, hre_d, hode⟩ :=
    coupled_inhom_classical hfc hEc hprofE_c hprofF_c a ⟨refColAt ν β a, S.hFa_dom⟩ gu gv
      hgu_sm.continuous.continuousOn hgv_sm.continuous.continuousOn hgu_mem hgv_mem hFa_eq
  obtain ⟨_, pu1, _, _, pv1, _⟩ := polyGrowth_of_qualHypQ' hν0 ha0 hP0 hQ' a (by linarith only [ha0])
    ⟨refColAt ν β a, S.hFa_dom⟩ gu gv hgu_sm hgv_sm hguv_poly hFa_eq hEf_pos hE_glob hEf_glob
    hu2_c hv2_c hu10 hv10 hre_d hode
  -- On `Ioi 0`, `refFaU = (ouRep (refColAt).1 |·|).re`, so `HasDerivAt (refFaU) (u1 x) x`
  have hFa_d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (refFaU ν β) (u1 x) x ∧ HasDerivAt (refFaV ν β) (v1 x) x := fun x hx => by
    have hmem_nhds : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
    have hcongr_u : (fun y => (ouRep D.ha (refColAt ν β a).1 |y|).re) =ᶠ[𝓝 x] refFaU ν β :=
      Filter.eventually_of_mem hmem_nhds fun y hy => by dsimp only; rw [abs_of_pos hy, (hrep_Fa y (mem_Ioi.mp hy).le).1]; simp
    have hcongr_v : (fun y => (ouRep D.ha (refColAt ν β a).2 |y|).re) =ᶠ[𝓝 x] refFaV ν β :=
      Filter.eventually_of_mem hmem_nhds fun y hy => by dsimp only; rw [abs_of_pos hy, (hrep_Fa y (mem_Ioi.mp hy).le).2]; simp
    exact ⟨(hu_d x).congr_of_eventuallyEq hcongr_u.symm, (hv_d x).congr_of_eventuallyEq hcongr_v.symm⟩
  have hu1_c : ContinuousOn u1 (Ici 0) := fun x hx => (hu1_d x hx).continuousAt.continuousWithinAt
  have hv1_c : ContinuousOn v1 (Ici 0) := fun x hx => (hv1_d x hx).continuousAt.continuousWithinAt
  -- Now prove `MemLp` of `linOpDotPtU/V` on `refFaU, refFaV` via polynomial growth bound on `Ioi 0`
  have hae_pos : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun _ hx => hx)
  have hDu_ae : AEStronglyMeasurable (dilOp (refFaU ν β)) (volume.restrict (Ioi 0)) :=
    ((continuousOn_id.mul hu1_c).neg.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi).congr
      (hae_pos.mono fun x hx => by change -(x * u1 x) = dilOp (refFaU ν β) x; rw [dilOp, (hFa_d x hx).1.deriv])
  have hDv_ae : AEStronglyMeasurable (dilOp (refFaV ν β)) (volume.restrict (Ioi 0)) :=
    ((continuousOn_id.mul hv1_c).neg.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi).congr
      (hae_pos.mono fun x hx => by change -(x * v1 x) = dilOp (refFaV ν β) x; rw [dilOp, (hFa_d x hx).2.deriv])
  have hLu_ae : AEStronglyMeasurable (linOpDotPtU ν β (refFaU ν β) (refFaV ν β)) (volume.restrict (Ioi 0)) := by
    have hfun : linOpDotPtU ν β (refFaU ν β) (refFaV ν β) =
        fun x => refDot (refA ν) β * dilOp (refFaU ν β) x + refDot (refMu ν) β * refFaU ν β x -
          (refDot (fun β' => profEvalE ν β' x) β * refFaU ν β x +
            refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * refFaV ν β x) :=
      funext fun x => linOpDotPtU_eq_linOpDotU _ _ _ _ x
    rw [hfun]
    exact ((hDu_ae.const_mul _).add ((hFaU_c.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi).const_mul _)).sub
      ((hEdot_m.aestronglyMeasurable.mul (hFaU_c.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)).add
        (hEfdot_m.aestronglyMeasurable.mul (hFaV_c.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)))
  have hLv_ae : AEStronglyMeasurable (linOpDotPtV ν β (refFaU ν β) (refFaV ν β)) (volume.restrict (Ioi 0)) := by
    have hfun : linOpDotPtV ν β (refFaU ν β) (refFaV ν β) =
        fun x => refDot (refA ν) β * dilOp (refFaV ν β) x +
          ν⁻¹ * (refDot (fun β' => profEvalE ν β' x) β * refFaU ν β x +
            refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * refFaV ν β x) :=
      funext fun x => linOpDotPtV_eq_linOpDotV _ _ _ _ x
    rw [hfun]
    exact (hDv_ae.const_mul _).add
      (((hEdot_m.aestronglyMeasurable.mul (hFaU_c.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)).add
        (hEfdot_m.aestronglyMeasurable.mul (hFaV_c.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi))).const_mul _)
  have pg_abs : ∀ {f : ℝ → ℝ}, PolyGrowth f → PolyGrowth (fun x => |f x|) :=
    fun ⟨C, k, hC⟩ => ⟨C, k, fun x hx => by rw [abs_abs]; exact hC x hx⟩
  have hdom_u : PolyGrowth (fun x => 3 * (x * |u1 x|) + (Cpar * a + Npar_val * P ^ 2) * (|refFaU ν β x| + |refFaV ν β x|)) :=
    ((PolyGrowth.id'.mul (pg_abs pu1)).const_mul 3).add (((pg_abs pFaU).add (pg_abs pFaV)).const_mul (Cpar * a + Npar_val * P ^ 2))
  have hdom_uc : ContinuousOn (fun x => 3 * (x * |u1 x|) + (Cpar * a + Npar_val * P ^ 2) * (|refFaU ν β x| + |refFaV ν β x|)) (Ici 0) :=
    (continuousOn_const.mul (continuousOn_id.mul hu1_c.abs)).add (continuousOn_const.mul (hFaU_c.abs.add hFaV_c.abs))
  have hdom_v : PolyGrowth (fun x => 3 * (x * |v1 x|) + (2 * Npar_val * P ^ 2) * (|refFaU ν β x| + |refFaV ν β x|)) :=
    ((PolyGrowth.id'.mul (pg_abs pv1)).const_mul 3).add (((pg_abs pFaU).add (pg_abs pFaV)).const_mul (2 * Npar_val * P ^ 2))
  have hdom_vc : ContinuousOn (fun x => 3 * (x * |v1 x|) + (2 * Npar_val * P ^ 2) * (|refFaU ν β x| + |refFaV ν β x|)) (Ici 0) :=
    (continuousOn_const.mul (continuousOn_id.mul hv1_c.abs)).add (continuousOn_const.mul (hFaU_c.abs.add hFaV_c.abs))
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have hi_Lu : IntegrableOn (fun x => linOpDotPtU ν β (refFaU ν β) (refFaV ν β) x ^ 2 * gw a x) (Ioi 0) :=
    ((hdom_u.pow 2).integrableOn ha0 (hdom_uc.pow 2)).mono'
      ((hLu_ae.pow 2).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        have hpt : |linOpDotPtU ν β (refFaU ν β) (refFaV ν β) x| ≤
            3 * (x * |u1 x|) + (Cpar * a + Npar_val * P ^ 2) * (|refFaU ν β x| + |refFaV ν β x|) := by
          rw [linOpDotPtU_eq_linOpDotU]; unfold linOpDotU dilOp
          rw [(hFa_d x hx).1.deriv]
          have h1 : |refDot (refA ν) β * -(x * u1 x) + refDot (refMu ν) β * refFaU ν β x -
                (refDot (fun β' => profEvalE ν β' x) β * refFaU ν β x +
                  refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * refFaV ν β x)| ≤
              |refDot (refA ν) β * -(x * u1 x)| + |refDot (refMu ν) β * refFaU ν β x| +
                (|refDot (fun β' => profEvalE ν β' x) β * refFaU ν β x| +
                  |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * refFaV ν β x|) :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hx0, abs_mul, abs_mul, abs_mul] at h1
          have hEd := hEdot_glob x hx0
          have hμ_le : |refDot (refMu ν) β| ≤ Cpar * a := hμdot_bd.trans (by nlinarith only [hCpar, hμa, ha0])
          have ht1 : |refDot (refA ν) β| * (x * |u1 x|) ≤ 3 * (x * |u1 x|) :=
            mul_le_mul_of_nonneg_right hadot_bd (mul_nonneg hx0 (abs_nonneg _))
          have ht2 : |refDot (refMu ν) β| * |refFaU ν β x| ≤ Cpar * a * (|refFaU ν β x| + |refFaV ν β x|) := by
            have := mul_le_mul hμ_le (le_add_of_nonneg_right (abs_nonneg (refFaV ν β x))) (abs_nonneg (refFaU ν β x)) (by positivity)
            linarith only [this]
          have ht3 : |refDot (fun β' => profEvalE ν β' x) β| * |refFaU ν β x| +
              |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| * |refFaV ν β x| ≤
              Npar_val * P ^ 2 * (|refFaU ν β x| + |refFaV ν β x|) := by
            have hE1 : |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_val * P ^ 2 :=
              le_trans (le_add_of_nonneg_right (abs_nonneg (refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))) hEd
            have hE2 : |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * P ^ 2 :=
              le_trans (le_add_of_nonneg_left (abs_nonneg (refDot (fun β' => profEvalE ν β' x) β))) hEd
            nlinarith only [hE1, hE2, abs_nonneg (refFaU ν β x), abs_nonneg (refFaV ν β x)]
          linarith only [h1, ht1, ht2, ht3,
            show (Cpar * a + Npar_val * P ^ 2) * (|refFaU ν β x| + |refFaV ν β x|) =
              Cpar * a * (|refFaU ν β x| + |refFaV ν β x|) + Npar_val * P ^ 2 * (|refFaU ν β x| + |refFaV ν β x|) by ring]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hpt 2
        rw [sq_abs] at hsq
        exact mul_le_mul_of_nonneg_right hsq (gw_pos a x).le))
  have hi_Lv : IntegrableOn (fun x => linOpDotPtV ν β (refFaU ν β) (refFaV ν β) x ^ 2 * gw a x) (Ioi 0) :=
    ((hdom_v.pow 2).integrableOn ha0 (hdom_vc.pow 2)).mono'
      ((hLv_ae.pow 2).mul (continuous_gw a).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        have hpt : |linOpDotPtV ν β (refFaU ν β) (refFaV ν β) x| ≤
            3 * (x * |v1 x|) + (2 * Npar_val * P ^ 2) * (|refFaU ν β x| + |refFaV ν β x|) := by
          rw [linOpDotPtV_eq_linOpDotV]; unfold linOpDotV dilOp
          rw [(hFa_d x hx).2.deriv]
          have h1a := abs_add_le (refDot (refA ν) β * -(x * v1 x))
            (ν⁻¹ * (refDot (fun β' => profEvalE ν β' x) β * refFaU ν β x +
              refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * refFaV ν β x))
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hx0, abs_mul, abs_of_pos (inv_pos.mpr hν0)] at h1a
          have h1b : |refDot (fun β' => profEvalE ν β' x) β * refFaU ν β x +
              refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * refFaV ν β x| ≤
              |refDot (fun β' => profEvalE ν β' x) β| * |refFaU ν β x| +
              |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| * |refFaV ν β x| := by
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          have h1 := h1a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1b (inv_nonneg.mpr hν0.le)))
          have hEd := hEdot_glob x hx0
          have ht1 : |refDot (refA ν) β| * (x * |v1 x|) ≤ 3 * (x * |v1 x|) :=
            mul_le_mul_of_nonneg_right hadot_bd (mul_nonneg hx0 (abs_nonneg _))
          have ht2 : |refDot (fun β' => profEvalE ν β' x) β| * |refFaU ν β x| +
              |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| * |refFaV ν β x| ≤
              Npar_val * P ^ 2 * (|refFaU ν β x| + |refFaV ν β x|) := by
            have hE1 : |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_val * P ^ 2 :=
              le_trans (le_add_of_nonneg_right (abs_nonneg (refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))) hEd
            have hE2 : |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * P ^ 2 :=
              le_trans (le_add_of_nonneg_left (abs_nonneg (refDot (fun β' => profEvalE ν β' x) β))) hEd
            nlinarith only [hE1, hE2, abs_nonneg (refFaU ν β x), abs_nonneg (refFaV ν β x)]
          have ht3 : ν⁻¹ * (|refDot (fun β' => profEvalE ν β' x) β| * |refFaU ν β x| +
              |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| * |refFaV ν β x|) ≤
              2 * Npar_val * P ^ 2 * (|refFaU ν β x| + |refFaV ν β x|) := by
            have := mul_le_mul hνi ht2 (by positivity) (by norm_num)
            linarith only [this]
          linarith only [h1, ht1, ht3]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hpt 2
        rw [sq_abs] at hsq
        exact mul_le_mul_of_nonneg_right hsq (gw_pos a x).le))
  exact ⟨(memLp_of_integrableOn_sq_gw hLu_ae hi_Lu).1, (memLp_of_integrableOn_sq_gw hLv_ae hi_Lv).1⟩

/-- Nonnegativity of `prepFnNorm` whenever `0 ≤ P` and `-1 ≤ cutPoint Kc P`. -/
lemma prepFnNorm_nonneg {a P H J Kc : ℝ} (hP : 0 ≤ P) (hcut : -1 ≤ cutPoint Kc P)
    (gu gv : ℝ → ℝ) : 0 ≤ prepFnNorm a P H J Kc gu gv := by
  unfold prepFnNorm prepNorm
  have h1 : 0 ≤ √P * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h3 : 0 ≤ sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (Kc * Real.log P - innerC0) / P)) :=
    Real.sSup_nonneg fun _ ⟨x, hx, hEq⟩ => hEq ▸ mul_nonneg
      (Real.rpow_nonneg (by have : cutPoint Kc P ≤ x := hx; linarith only [hcut, this]) _) (abs_nonneg _)
  exact add_nonneg (add_nonneg h1 h2) (mul_nonneg (Real.rpow_nonneg hP _) h3)

end Helpers3b2

/-! ### 2. Proof of Proposition `uc8:E3frame` (`#45`, `DynStmtR5.uc8_E3frame_statement'`) -/

section E3Frame

/-- Large-`β` threshold bundle for `uc8_E3frame_of`. -/
private lemma uc8_E3frame_thresholds {ν : ℝ} {βmin : ℝ}
    (C : CutsData) (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1)
    (Np Npar : PosPoly) (Cf cf ηh : ℝ)
    (βfive βfast βreg βsc βpin βSj βres βcold βhot : ℝ)
    (hCf : 0 < Cf) (hcf : 0 < cf)
    (hreg_P : ∀ β ≥ βreg, β ≤ refP ν β ∧ refP ν β ≤ Real.exp (refA ν β) ∧
      Real.log β ≤ Real.log (refP ν β) ∧ Real.log (refP ν β) ≤ refA ν β)
    (hsc_core : ∀ β ≥ βsc,
      50000 ≤ refA ν β ∧ Real.log β ≤ refA ν β ∧ 10 ^ 8 ≤ refP ν β ∧
      Real.exp (refA ν β / 2) ≤ refP ν β ∧ Real.log (refP ν β) ≤ refA ν β) :
    ∃ β0 : ℝ, βmin ≤ β0 ∧ ∀ β ≥ β0,
      let a := refA ν β
      let P := refP ν β
      βfive ≤ β ∧ βfast ≤ β ∧ βreg ≤ β ∧ βsc ≤ β ∧ βpin ≤ β ∧ βSj ≤ β ∧ βres ≤ β ∧
      βcold ≤ β ∧ βhot ≤ β ∧
      10 ≤ Real.log P ∧
      Cf * P ^ (1 - C.K) ≤ 1 ∧
      |ηh| ≤ Real.log P ∧
      6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) ∧
      Real.exp (-(cf * P)) ≤ min (P ^ (-12 : ℝ)) (10 * P ^ 2) ∧
      4 * (C.M * Real.log P + |innerC0|) ≤ P ∧
      a * (C.M * Real.log P + |innerC0|) ≤ P / 2 ∧
      4 * Npar.eval a ≤ P ∧
      Np.eval a * P⁻¹ * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|) ≤ 1 / 4 ∧
      (C.K - 7) * Real.log P ≥ 0 ∧
      C.K * Real.log P - innerC0 ≥ 0 ∧
      2 * Real.exp (14 - innerC0) ≤ P ∧
      12 * P * Real.exp (-(P / 25)) ≤ P ^ (-6 : ℝ) ∧
      1 ≤ Np.eval a * P ∧
      4 * (C.K * Real.log P + |innerC0|) ≤ P := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have hCK10 : 10 ≤ C.K := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; have := C.hK_ge_out
    linarith [abs_nonneg innerC0]
  have hCM10 : 10 ≤ C.M := by
    have := C.hH; have := C.hKin_gt_prof; have := C.hM_gt_Kin; linarith
  have hNp1 : 0 < Np.eval 1 := Np.eval_pos zero_le_one
  have hNpar1 : 0 < Npar.eval 1 := Npar.eval_pos zero_le_one
  let M_dom : ℝ := max (4 * (C.K + C.M + |innerC0| + 1))
    (max (4 * Npar.eval 1) (max (4 * (10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg)
      (max (6 * Cf * Real.exp (cf * |ηh|) + 1)
        (max (2 * Real.exp (14 - innerC0) + 1) (max (48 / cf + 2500) (Np.eval 1)⁻¹)))))
  let D_dom : ℕ := max 4 (max (Npar.deg + 2) (2 * Np.deg + 4))
  have hM_dom_pos : 0 < M_dom := by
    have : 0 < 4 * (C.K + C.M + |innerC0| + 1) := by linarith only [hCK10, hCM10, abs_nonneg innerC0]
    exact lt_of_lt_of_le this (le_max_left _ _)
  obtain ⟨A0, hA0_ge, hA0_dom⟩ := exists_A0_dom (M := M_dom) hM_dom_pos D_dom (cf := 1) (H := 1) one_pos zero_le_one
  let β_exp : ℝ := Real.exp (max (max A0 100) (max (|ηh| + 10) (|innerC0| + 10)))
  let β0 : ℝ := max (max (max (max (max βmin βfive) (max βfast βreg))
    (max (max βsc βpin) (max βSj βres))) (max βcold βhot))
    (max (max β_exp (Real.exp 10)) (max (Cf + 1) 1000))
  refine ⟨β0, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _)))), fun β hβ => ?_⟩
  have hβ_five : βfive ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_fast : βfast ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_reg : βreg ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_sc : βsc ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_pin : βpin ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_Sj : βSj ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_res : βres ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) |>.trans hβ
  have hβ_cold : βcold ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hβ
  have hβ_hot : βhot ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hβ
  have hβ_e : β_exp ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hβ
  have hβ_e10 : Real.exp 10 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hβ
  have hβ_Cf : Cf + 1 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hβ
  have hβ_1000 : 1000 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hβ
  let a := refA ν β
  let P := refP ν β
  obtain ⟨hβP, _, hlogβ_logP, _⟩ := hreg_P β hβ_reg
  obtain ⟨ha5, hlogβ_a, hP8, hexp_P, hlogP_a⟩ := hsc_core β hβ_sc
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hlogβ_ge : max (max A0 100) (max (|ηh| + 10) (|innerC0| + 10)) ≤ Real.log β := by
    rw [← Real.log_exp (max (max A0 100) (max (|ηh| + 10) (|innerC0| + 10)))]
    exact Real.log_le_log (Real.exp_pos _) hβ_e
  have ha_A0 : A0 ≤ a := (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hlogβ_ge.trans hlogβ_a)
  have hdom : M_dom * a ^ D_dom ≤ Real.exp (a / 12) := (hA0_dom a ha_A0).1
  have hexp_a12_le : Real.exp (a / 12) ≤ P ^ (1 / 6 : ℝ) := by
    rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]
    have h1 : a / 2 ≤ Real.log P := by rw [← Real.log_exp (a / 2)]; exact Real.log_le_log (Real.exp_pos _) hexp_P
    linarith only [h1]
  have hP16_P : P ^ (1 / 6 : ℝ) ≤ P := (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)).trans_eq (Real.rpow_one P)
  have hP16_P14 : P ^ (1 / 6 : ℝ) ≤ P ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hdom_P14 : M_dom * a ^ D_dom ≤ P ^ (1 / 4 : ℝ) := hdom.trans (hexp_a12_le.trans hP16_P14)
  have hdom_P : M_dom * a ^ D_dom ≤ P := hdom.trans (hexp_a12_le.trans hP16_P)
  have hlogP10 : 10 ≤ Real.log P := by
    have h1 : 10 ≤ Real.log β := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβ_e10
    linarith only [h1, hlogβ_logP]
  have hCfK : Cf * P ^ (1 - C.K) ≤ 1 := by
    have h1 : P ^ (1 - C.K) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hCK10])
    rw [Real.rpow_neg_one] at h1
    have h2 : Cf * P⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hP0]; linarith only [hβ_Cf, hβP]
    exact (mul_le_mul_of_nonneg_left h1 hCf.le).trans h2
  have hηh_logP : |ηh| ≤ Real.log P := by
    have h1 : |ηh| + 10 ≤ Real.log β := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlogβ_ge
    linarith only [h1, hlogβ_logP]
  have hCf_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) := by
    have h1 : 6 * Cf * Real.exp (cf * |ηh|) ≤ M_dom :=
      (by linarith : 6 * Cf * Real.exp (cf * |ηh|) ≤ 6 * Cf * Real.exp (cf * |ηh|) + 1).trans
        (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))
    exact (h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1))).trans hdom_P14
  have h12logP_cfP : 12 * Real.log P ≤ cf * P := by
    have h1 : 48 / cf ≤ M_dom :=
      (by linarith : 48 / cf ≤ 48 / cf + 2500).trans
        (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
          (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))))
    have h2 : 48 / cf * a ≤ P :=
      (mul_le_mul h1 (by simpa only [pow_one] using pow_le_pow_right₀ ha1 (show 1 ≤ D_dom by omega))
        ha0.le (by positivity)).trans hdom_P
    have h3 : 48 * a ≤ cf * P := by
      have := mul_le_mul_of_nonneg_left h2 hcf.le
      rwa [show cf * (48 / cf * a) = 48 * a by field_simp [hcf.ne']] at this
    linarith only [h3, hlogP_a, ha0]
  have hexp_min : Real.exp (-(cf * P)) ≤ min (P ^ (-12 : ℝ)) (10 * P ^ 2) := by
    refine le_min ?_ ?_
    · rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]; linarith only [h12logP_cfP]
    · exact (Real.exp_le_one_iff.mpr (by nlinarith only [hcf, hP0])).trans (by nlinarith only [hP8])
  have haM_half : a * (C.M * Real.log P + |innerC0|) ≤ P / 2 := by
    have h1 : 4 * (C.K + C.M + |innerC0| + 1) ≤ M_dom := le_max_left _ _
    have h2 : 2 * a * (C.M * Real.log P + |innerC0|) ≤ 4 * (C.K + C.M + |innerC0| + 1) * a ^ 2 := by
      have h3 : C.M * Real.log P + |innerC0| ≤ (C.K + C.M + |innerC0| + 1) * a := by
        have h4 : C.M * Real.log P ≤ C.M * a := mul_le_mul_of_nonneg_left hlogP_a (by linarith only [hCM10])
        have h5 : |innerC0| ≤ |innerC0| * a := le_mul_of_one_le_right (abs_nonneg _) ha1
        have h6 : 0 ≤ C.K * a := by positivity
        linarith only [h4, h5, h6, ha1]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * a by positivity)
      have h5 : 0 ≤ 2 * (C.K + C.M + |innerC0| + 1) * a ^ 2 := by positivity
      linarith only [h4, h5, show 2 * a * ((C.K + C.M + |innerC0| + 1) * a) = 2 * (C.K + C.M + |innerC0| + 1) * a ^ 2 by ring]
    have h3 : 4 * (C.K + C.M + |innerC0| + 1) * a ^ 2 ≤ M_dom * a ^ D_dom :=
      mul_le_mul h1 (pow_le_pow_right₀ ha1 (by omega)) (sq_nonneg _) (by positivity)
    linarith only [h2, h3, hdom_P]
  have h4M : 4 * (C.M * Real.log P + |innerC0|) ≤ P := by
    have hnn : 0 ≤ C.M * Real.log P + |innerC0| := by positivity
    nlinarith only [haM_half, ha5, hnn]
  have h4Npar : 4 * Npar.eval a ≤ P := by
    have h1 : 4 * Npar.eval 1 ≤ M_dom := le_max_left _ _ |>.trans (le_max_right _ _)
    have h2 : Npar.eval a ≤ Npar.eval 1 * a ^ Npar.deg := PosPoly.eval_le_eval_one_mul_pow Npar ha1
    have h3 : 4 * Npar.eval a ≤ M_dom * a ^ D_dom :=
      calc 4 * Npar.eval a ≤ 4 * Npar.eval 1 * a ^ Npar.deg := by linarith only [h2]
        _ ≤ M_dom * a ^ D_dom := mul_le_mul h1 (pow_le_pow_right₀ ha1 (by omega)) (by positivity) (by positivity)
    exact h3.trans hdom_P
  have hH2_sm : Np.eval a * P⁻¹ * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|) ≤ 1 / 4 := by
    have h1 : 4 * (10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg ≤ M_dom :=
      le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))
    have h2 : Np.eval a ≤ Np.eval 1 * a ^ Np.deg := PosPoly.eval_le_eval_one_mul_pow Np ha1
    have h3a : 1 + C.K * Real.log P ≤ (1 + C.K) * a := by nlinarith only [hlogP_a, ha1, hCK10]
    have h3 : (1 + C.K * Real.log P) ^ Np.deg ≤ (1 + C.K) ^ Np.deg * a ^ Np.deg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3a Np.deg
    have h4a : 10 + C.K * Real.log P + |innerC0| ≤ (10 + C.K + |innerC0|) * a := by
      nlinarith only [hlogP_a, ha1, hCK10, abs_nonneg innerC0]
    have h4 : 4 * (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|)) ≤ M_dom * a ^ D_dom := by
      have hm1 := mul_le_mul h2 h3 (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 h4a (by positivity) (by positivity)
      have ha2 : a ^ Np.deg * a ^ Np.deg * a = a ^ (2 * Np.deg + 1) := by
        rw [← pow_add, ← pow_succ, two_mul]
      calc 4 * (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|))
          ≤ 4 * (Np.eval 1 * a ^ Np.deg * ((1 + C.K) ^ Np.deg * a ^ Np.deg) * ((10 + C.K + |innerC0|) * a)) := by
              linarith only [hm2]
        _ = (4 * (10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) * (a ^ Np.deg * a ^ Np.deg * a) := by ring
        _ = (4 * (10 + C.K + |innerC0|) * Np.eval 1 * (1 + C.K) ^ Np.deg) * a ^ (2 * Np.deg + 1) := by rw [ha2]
        _ ≤ M_dom * a ^ D_dom := mul_le_mul h1 (pow_le_pow_right₀ ha1 (by omega)) (by positivity) (by positivity)
    have h5 : 4 * (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|)) ≤ P :=
      h4.trans hdom_P
    have h6 : Np.eval a * P⁻¹ * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|) =
        (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg * (10 + C.K * Real.log P + |innerC0|)) / P := by
      rw [div_eq_mul_inv]; ring
    rw [h6, div_le_iff₀ hP0]; linarith only [h5]
  have hcut7K : (C.K - 7) * Real.log P ≥ 0 := mul_nonneg (by linarith only [hCK10]) (by linarith only [hlogP10])
  have hCK_c0 : C.K * Real.log P - innerC0 ≥ 0 := by
    have h1 : |innerC0| + 10 ≤ Real.log β := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hlogβ_ge
    have h2 : innerC0 ≤ |innerC0| := le_abs_self innerC0
    nlinarith only [h1, h2, hlogβ_logP, hCK10, hlogP10]
  have hcold_P : 2 * Real.exp (14 - innerC0) ≤ P := by
    have h1 : 2 * Real.exp (14 - innerC0) ≤ M_dom :=
      (by linarith : 2 * Real.exp (14 - innerC0) ≤ 2 * Real.exp (14 - innerC0) + 1).trans
        (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
          (le_max_right _ _ |>.trans (le_max_right _ _)))))
    exact (h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1))).trans hdom_P
  have hhot_P : 12 * P * Real.exp (-(P / 25)) ≤ P ^ (-6 : ℝ) := by
    have h1 : 2500 ≤ M_dom := by
      have hpos : 0 ≤ 48 / cf := by positivity
      exact (by linarith only [hpos] : (2500 : ℝ) ≤ 48 / cf + 2500).trans
        (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
          (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))))
    have h2 : 2500 * a ≤ P :=
      (mul_le_mul h1 (by simpa only [pow_one] using pow_le_pow_right₀ ha1 (show 1 ≤ D_dom by omega))
        ha0.le (by positivity)).trans hdom_P
    have h3 : 10 * Real.log P ≤ P / 25 := by linarith only [h2, hlogP_a, ha0]
    have h4 : Real.exp (-(P / 25)) ≤ P ^ (-10 : ℝ) := by
      rw [Real.rpow_def_of_pos hP0, Real.exp_le_exp]; linarith only [h3]
    have h5 : 12 * P * P ^ (-10 : ℝ) ≤ P ^ (-6 : ℝ) := by
      have h12 : (12 : ℝ) ≤ P ^ (3 : ℝ) := by
        rw [show P ^ (3 : ℝ) = P ^ 3 by norm_cast]; nlinarith only [hP8, sq_nonneg P]
      calc 12 * P * P ^ (-10 : ℝ) ≤ P ^ (3 : ℝ) * P ^ (1 : ℝ) * P ^ (-10 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hP0.le) (Real.rpow_nonneg hP0.le _)
        _ = P ^ ((3 : ℝ) + 1 + -10) := by rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]
        _ = P ^ (-6 : ℝ) := by norm_num
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans h5
  have hNp_P1 : 1 ≤ Np.eval a * P := by
    have h1 : Np.eval 1 ≤ Np.eval a := by
      unfold PosPoly.eval
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (by rw [one_pow]; exact one_le_pow₀ ha1) (Np.nonneg k)
    have h2 : (Np.eval 1)⁻¹ ≤ M_dom :=
      le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _)))))
    have h3 : (Np.eval 1)⁻¹ ≤ P :=
      (h2.trans (le_mul_of_one_le_right hM_dom_pos.le (one_le_pow₀ ha1))).trans hdom_P
    have h4 : 1 ≤ Np.eval 1 * P := by
      have := mul_le_mul_of_nonneg_left h3 hNp1.le
      rwa [mul_inv_cancel₀ hNp1.ne'] at this
    exact h4.trans (mul_le_mul_of_nonneg_right h1 hP0.le)
  have h4K : 4 * (C.K * Real.log P + |innerC0|) ≤ P := by
    have h1 : 4 * (C.K + C.M + |innerC0| + 1) ≤ M_dom := le_max_left _ _
    have h2 : C.K * Real.log P + |innerC0| ≤ (C.K + C.M + |innerC0| + 1) * a := by
      have h4 : C.K * Real.log P ≤ C.K * a := mul_le_mul_of_nonneg_left hlogP_a (by linarith only [hCK10])
      have h5 : |innerC0| ≤ |innerC0| * a := le_mul_of_one_le_right (abs_nonneg _) ha1
      have h6 : 0 ≤ C.M * a := by positivity
      linarith only [h4, h5, h6, ha1]
    have h3 : 4 * (C.K * Real.log P + |innerC0|) ≤ M_dom * a ^ D_dom :=
      calc 4 * (C.K * Real.log P + |innerC0|) ≤ 4 * ((C.K + C.M + |innerC0| + 1) * a) := by linarith only [h2]
        _ = 4 * (C.K + C.M + |innerC0| + 1) * a ^ 1 := by ring
        _ ≤ M_dom * a ^ D_dom := mul_le_mul h1 (pow_le_pow_right₀ ha1 (by omega)) (by positivity) (by positivity)
    exact h3.trans hdom_P
  exact ⟨hβ_five, hβ_fast, hβ_reg, hβ_sc, hβ_pin, hβ_Sj, hβ_res, hβ_cold, hβ_hot,
    hlogP10, hCfK, hηh_logP, hCf_P14, hexp_min, h4M, haM_half, h4Npar, hH2_sm,
    hcut7K, hCK_c0, hcold_P, hhot_P, hNp_P1, h4K⟩

set_option maxHeartbeats 1600000 in
/-- Pointwise fixed-`β` core bound for `uc8_E3frame_of`: bounds `nPhi * |modeLdotSjR|` by an explicit
algebraic combination of `(a, Np, Nfive, Npar, Npin, NSj, Nres, Cpar, C.M)` times `ϖj * (NR + ng / √P)`. -/
private lemma uc8_E3frame_core {ν β : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) (hβ : βmin ≤ β)
    {Np : PosPoly} {ch Cf cf ηh Cpar Nfive_v Npar_v Npin_v NSj_v Nres_v : ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ refA ν β) (hP8 : 10 ^ 8 ≤ refP ν β)
    (hP_ea : refP ν β ≤ Real.exp (refA ν β)) (hlogP10 : 10 ≤ Real.log (refP ν β))
    (hlogP_a : Real.log (refP ν β) ≤ refA ν β)
    (hμ0 : 0 < refMu ν β) (hμ1 : refMu ν β ≤ 1)
    (hCf : 0 < Cf) (hcf : 0 < cf) (hCpar : 0 < Cpar)
    (hNfive : 1 ≤ Nfive_v) (hNpar : 1 ≤ Npar_v) (hNpin : 1 ≤ Npin_v) (hNSj : 1 ≤ NSj_v) (hNres : 1 ≤ Nres_v)
    (hCM15 : 15 ≤ C.M) (hM_cf : 20 / cf + 2 ≤ C.M)
    (hηh_logP : |ηh| ≤ Real.log (refP ν β))
    (hCf_P14 : 6 * Cf * Real.exp (cf * |ηh|) ≤ (refP ν β) ^ (1 / 4 : ℝ))
    (hexp_P12 : Real.exp (-(cf * refP ν β)) ≤ (refP ν β) ^ (-12 : ℝ))
    (haM_half : refA ν β * (C.M * Real.log (refP ν β) + |innerC0|) ≤ refP ν β / 2)
    (h4Npar : 4 * Npar_v ≤ refP ν β)
    (hcutM_lo : 1 / 2 ≤ cutPoint (-C.M) (refP ν β)) (hcutMp_2 : cutPoint C.M (refP ν β) ≤ 2)
    (hNp_P1 : 1 ≤ Np.eval (refA ν β) * refP ν β)
    (hcold_E : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) (refP ν β)),
      profEvalE ν β x ≤ (refP ν β) ^ (-12 : ℝ) ∧ profF ν β x ≤ 2 * refP ν β)
    (hhot_sqrtEf : ∀ x ≥ 2, √(profEvalE ν β x) * profF ν β x ≤ (refP ν β) ^ (-6 : ℝ))
    (hH : ProfileHypH1_H9 ν β C Np ch Cf cf ηh)
    (hfc : ContinuousOn (profF ν β) (Ici 0)) (hf'c : ContinuousOn (profF' ν β) (Ici 0))
    (hw'c : ContinuousOn (profW' ν β) (Ici 0)) (hEc : ContinuousOn (profEvalE ν β) (Ici 0))
    (hprofE_c : Continuous (profE canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hprofF_c : Continuous (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)))
    (hEf_pos : ∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x)
    (hE_glob : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2)
    (hE_hot2 : ∀ x ≥ 2, profEvalE ν β x ≤ 6 * (refP ν β) ^ 2 / x ^ 2)
    (hEf_glob : ∀ x ≥ 0, profEvalE ν β x * profF ν β x ≤ 10 * (refP ν β) ^ 2)
    (hadot_bd : |refDot (refA ν) β| ≤ 3) (hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * refMu ν β)
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_glob : ∀ x ≥ 0, |refDot (fun β' => profEvalE ν β' x) β| +
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_v * (refP ν β) ^ 2)
    (hEdot_strip : ∀ x ≥ 0, |etaCoord (refP ν β) x| ≤ C.M * Real.log (refP ν β) →
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_v * (1 + C.M * Real.log (refP ν β)) * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_v * (1 + C.M * Real.log (refP ν β)) * profEvalE ν β x)
    (hEdot_cold : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) (refP ν β)),
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_v * refP ν β * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_v * (refP ν β) ^ 2 * profEvalE ν β x)
    (hEdot_hot : ∀ x ≥ cutPoint C.M (refP ν β),
      |refDot (fun β' => profEvalE ν β' x) β| ≤ Npar_v * profEvalE ν β x ∧
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤
        Npar_v * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x)
    (hFa_sm : ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧ ContDiff ℝ ∞ (refF0U ν β))
    (hF0_poly : ∀ x ≥ 0, |refF0U ν β x| ≤ Npar_v * (refP ν β) ^ 2 * (1 + x) ^ 2)
    (hFaF0_wx2 : x2Norm (refA ν β) (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) +
      x2Norm (refA ν β) (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤ Npar_v * refP ν β)
    (hFdot_norm : xNorm (refA ν β) (fun x => refDot (fun β' => refF0U ν β' x) β) +
      xNorm (refA ν β) (refFaDotU ν β) + xNorm (refA ν β) (refFaDotV ν β) ≤ Npar_v * refP ν β)
    (hLFa : (PF.coupled β hβ).linOp ⟨refColAt ν β (refA ν β), (PF.five β hβ).hFa_dom⟩ =
      ((2 * refA ν β : ℝ) : ℂ) • refColAt ν β (refA ν β) +
        ((2 * refMu ν β : ℝ) : ℂ) • (R10.toLpOU (refA ν β) (fun x => (refF0U ν β x : ℂ)), 0))
    (hQ' : QualHypQ' (PF.coupled β hβ))
    {j : ModeIdx} (_hj : j ∈ frameModes) (hQ : QualHypQ (PF.five β hβ) j)
    (hlam_lo : (9 / 10) * refA ν β ≤ (PF.five β hβ).eig j)
    (hlam_hi : (PF.five β hβ).eig j ≤ (22 / 10) * refA ν β)
    (hriesz_j : ‖rieszP (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ) ((PF.five β hβ).rad j)‖ ≤ Nfive_v)
    (hphi_sm : ContDiff ℝ ∞ ((PF.five β hβ).phiU j) ∧ ContDiff ℝ ∞ ((PF.five β hβ).phiV j))
    (hpsi_real : ∀ u v : ℝ → ℝ,
      ((PF.five β hβ).psi j (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
        R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0)
    (hLdotFa_id :
      (PF.five β hβ).psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β))
        (linOpDotPtV ν β (refFaU ν β) (refFaV ν β)) =
      (2 * refA ν β - (PF.five β hβ).eig j) * (PF.five β hβ).psiFn j (refFaDotU ν β) (refFaDotV ν β) +
      2 * refDot (refA ν) β * (PF.five β hβ).psiFn j (refFaU ν β) (refFaV ν β) +
      2 * refDot (refMu ν) β * (PF.five β hβ).psiFn j (refF0U ν β) (refF0V ν β) +
      2 * refMu ν β * (PF.five β hβ).psiFn j (fun x => refDot (fun β' => refF0U ν β' x) β) (fun _ => 0))
    (hPsiAug_zero : ∀ W : H2Space (refA ν β), (PF.five β hβ).PsiAug j (W, 0) = (PF.five β hβ).psi j W)
    (hres_burn : ∀ h : HSpace (refA ν β),
      (PF.five β hβ).augYNormWithDeriv C.M
        ((PF.five β hβ).PsiAug j (R10.burnSource ν (PF.coupled β hβ).prof h, 0) • (PF.five β hβ).PhiAug j)
        (((PF.five β hβ).eig j : ℂ) * (PF.five β hβ).PsiAug j (R10.burnSource ν (PF.coupled β hβ).prof h, 0) *
          ((PF.five β hβ).kMode j : ℂ)) ≤ Nres_v * ‖h‖)
    (hpin2_lo : Npin_v⁻¹ * √(refP ν β) * |(PF.five β hβ).pinCoeff j| ≤
      x2Norm (refA ν β) ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j))
    (hpin2_hi : x2Norm (refA ν β) ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j) ≤
      Npin_v * √(refP ν β) * |(PF.five β hβ).pinCoeff j|)
    (hhot_phi : ∀ x ≥ 2, |(PF.five β hβ).phiU j x| ≤ (refP ν β) ^ (1 - C.H) * |(PF.five β hβ).pinCoeff j| * (1 + x) ∧
      |(PF.five β hβ).phiV j x| ≤ Npin_v * frameVarpi ν β ((PF.five β hβ).eig j) Np * |(PF.five β hβ).pinCoeff j| * (1 + x))
    (hnPhi_psi : (PF.five β hβ).augYNormWithDeriv C.M ((PF.five β hβ).PhiAug j)
        ((((PF.five β hβ).eig j * (PF.five β hβ).kMode j : ℝ) : ℂ)) * ‖(PF.five β hβ).psi j‖ ≤
      Npin_v * frameVarpi ν β ((PF.five β hβ).eig j) Np * refA ν β / √(refP ν β))
    (hSj_eq : ∀ R : H2Space (refA ν β), (PF.five β hβ).projCentral R = 0 →
      (PF.five β hβ).artRedInv' j R = (PF.five β hβ).reducedRes j R)
    (hSj_norm : ‖(PF.five β hβ).artRedInv' j‖ ≤ NSj_v)
    (hSj_prep : ∀ (g : H2Space (refA ν β)) (gu gv : ℝ → ℝ),
      (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (gu x : ℂ)) →
      (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (gv x : ℂ)) →
      IsPrepFinite (refP ν β) C.Jsp C.Kout gu gv →
      R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (refP ν β) C.M
          (R10.pinProj (PF.coupled β hβ).ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β))
            ((PF.five β hβ).artRedInv' j g)) +
        ‖R10.pinX (PF.coupled β hβ).ha wPin (refP ν β) (profW' ν β) ((PF.five β hβ).artRedInv' j g)‖ ≤
        NSj_v / refP ν β * prepFnNorm (refA ν β) (refP ν β) C.H C.Jsp C.Kout gu gv)
    {Ru Rv : ℝ → ℝ} (hRu : Continuous Ru) (hRv : Continuous Rv)
    (pRu : PolyGrowth Ru) (pRv : PolyGrowth Rv)
    (hQ_inst : ∀ (Y : (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) (α ϖ₀ : ℝ),
      let gpu : ℝ → ℝ := fun x => Ru x - α * (PF.five β hβ).phiU j x -
        ϖ₀ * (((PF.five β hβ).eig j - 2 * refA ν β) * refFaU ν β x - 2 * refMu ν β * refF0U ν β x)
      let gpv : ℝ → ℝ := fun x => Rv x - α * (PF.five β hβ).phiV j x -
        ϖ₀ * (((PF.five β hβ).eig j - 2 * refA ν β) * refFaV ν β x)
      (∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gpu x| + |gpv x| ≤ Cg * (1 + x) ^ kg) →
      ((PF.five β hβ).eig j : ℂ) • (Y : H2Space (refA ν β)) - (PF.coupled β hβ).linOp Y =
        (R10.toLpOU (refA ν β) (fun x => (gpu x : ℂ)), R10.toLpOU (refA ν β) (fun x => (gpv x : ℂ))) →
      ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
        ‖ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 x‖ +
        ‖ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 x‖ +
        ‖deriv (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1) x‖ +
        ‖deriv (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2) x‖ ≤ CY * (1 + x) ^ kY)
    (hRprep : IsPrepFinite (refP ν β) C.Jsp C.Kin Ru Rv)
    (hcent : (PF.five β hβ).projCentral
      (R10.toLpOU (refA ν β) (fun x => (Ru x : ℂ)), R10.toLpOU (refA ν β) (fun x => (Rv x : ℂ))) = 0) :
    let a := refA ν β
    let P := refP ν β
    let S := PF.five β hβ
    let nPhi := S.augYNormWithDeriv C.M (S.PhiAug j) (((S.eig j * S.kMode j : ℝ) : ℂ))
    let Np_v := Np.eval a
    let Npin' : ℝ := max Npin_v Np_v
    let C_D : ℝ := 40 * √a * (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v +
        3 * a * NSj_v * Npar_v + 2 * NSj_v * (1 + Np_v) + NSj_v)
    let C_h : ℝ := 4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v))
    nPhi * |modeLdotSjR PF β hβ j Ru Rv| ≤
      ((3 + Cpar * a) * Npin_v * a * (C_D + 2 * NSj_v * (1 + Np_v)) +
        Nres_v * (C_h * NSj_v + C_D + 2 * NSj_v * (1 + Np_v)) +
        Npin_v * a * NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v))) *
      frameVarpi ν β (S.eig j) Np *
      (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
        prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P) := by
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  let E := profEvalE ν β
  let f := profF ν β
  let lam := S.eig j
  let cj := S.pinCoeff j
  let ϖj := frameVarpi ν β lam Np
  let nPhi := S.augYNormWithDeriv C.M (S.PhiAug j) (((lam * S.kMode j : ℝ) : ℂ))
  let Np_v := Np.eval a
  let Npin' : ℝ := max Npin_v Np_v
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hsqP_ge1 : 1 ≤ √P := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP1
  have hsqP_pos : 0 < √P := Real.sqrt_pos.mpr hP0
  have hμa : μ ≤ a / 4 := by linarith only [hμ1, ha5]
  have hNpa : 0 < Np_v := Np.eval_pos ha0.le
  have hNpin'_ge1 : 1 ≤ Npin' := le_trans hNpin (le_max_left _ _)
  have ⟨hϖ_ge1, hϖ_le⟩ := frameVarpi_bounds hν23 ha5 hP8 hμ0 (by linarith only [hμ1, ha5]) hlam_lo hlogP10 hNp_P1
  have hϖ_le_pin : ϖj ≤ Npin' * P := hϖ_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le)
  have hCM10 : 10 ≤ C.M := by linarith only [hCM15]
  have hstrip_ne : (R10.obsStrip P C.M).Nonempty := by
    have h1 : stripSet P C.M = Icc (cutPoint (-C.M) P) (cutPoint C.M P) := stripSet_eq_Icc hP0 (by linarith only [hcutM_lo])
    have hlen : cutPoint (-C.M) P ≤ cutPoint C.M P := cutPoint_mono hP1 (by linarith only [hCM10])
    exact ⟨cutPoint (-C.M) P, by show cutPoint (-C.M) P ∈ stripSet P C.M; rw [h1]; exact left_mem_Icc.mpr hlen⟩
  -- Basic bounds on `Ru, Rv, RX, NR, ng`
  have hRu_c : ContinuousOn Ru (Ici 0) := hRu.continuousOn
  have hRv_c : ContinuousOn Rv (Ici 0) := hRv.continuousOn
  have hRu_mem := (memLp_of_polyGrowth ha0 hRu_c pRu).1
  have hRv_mem := (memLp_of_polyGrowth ha0 hRv_c pRv).1
  let RX : H2Space a := (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
  let NR : ℝ := x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x)
  let ng : ℝ := prepFnNorm a P C.H C.Jsp C.Kin Ru Rv
  have hNR_nn : 0 ≤ NR := x2Norm_nonneg _ _ _
  have hng_nn : 0 ≤ ng := prepFnNorm_nonneg hP0.le (by
    have hKin0 : 0 ≤ C.Kin := by have := C.hH; have := C.hKin_gt_prof; linarith
    have := cutPoint_mono hP1 (show -C.M ≤ C.Kin by linarith only [hCM10, hKin0])
    linarith only [hcutM_lo, this]) Ru Rv
  have hRX_norm : ‖RX‖ ≤ NR := by
    have h1 := norm_pair_toLpOU_le_x2Norm hRu_mem hRv_mem
    have h2 : x2Norm a Ru Rv ≤ NR := by
      unfold NR x2Norm; apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on (((pRu.pow 2).add (pRv.pow 2)).integrableOn ha0 ((hRu_c.pow 2).add (hRv_c.pow 2)))
        ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pRu).pow 2).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pRv).pow 2)).integrableOn ha0
          ((((continuousOn_const.add continuousOn_id).mul hRu_c).pow 2).add
            (((continuousOn_const.add continuousOn_id).mul hRv_c).pow 2)))
        measurableSet_Ioi fun x hx => ?_
      apply mul_le_mul_of_nonneg_right _ (gw_pos a x).le
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      have hsq : 1 ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
      nlinarith only [hsq, sq_nonneg (Ru x), sq_nonneg (Rv x)]
    exact h1.trans h2
  -- `Y_vec = S.reducedRes j RX = S.artRedInv' j RX`, and `uc8:Sj` bounds
  let Y_vec : H2Space a := S.reducedRes j RX
  have hY_art : Y_vec = S.artRedInv' j RX := (hSj_eq RX hcent).symm
  have hY_norm : ‖Y_vec‖ ≤ NSj_v * NR := by
    rw [hY_art]
    exact (ContinuousLinearMap.le_opNorm _ RX).trans (mul_le_mul hSj_norm hRX_norm (norm_nonneg _) (by positivity))
  have hSj_R : R10.y0Norm D.ha D.prof P C.M (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) Y_vec) +
      ‖R10.pinX D.ha wPin P (profW' ν β) Y_vec‖ ≤ NSj_v / P * ng := by
    rw [hY_art]
    have hfin_out := isPrepFinite_mono_K hP1 C.Kin_le_Kout hRprep
    have hmono := prepFnNorm_mono_K (a := a) (H := C.H) hP0 hP1 C.Kin_le_Kout hRprep
    have h1 := hSj_prep RX Ru Rv (R10.toLpOU_coeFn_of_memLp hRu_mem) (R10.toLpOU_coeFn_of_memLp hRv_mem) hfin_out
    exact h1.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  -- Split `Y_vec = Yp_vec + ϖ₀ • F_a` with real `ϖ₀ = (pinX Y_vec).re`
  let ϖ₀ : ℝ := (R10.pinX D.ha wPin P (profW' ν β) Y_vec).re
  have hϖ₀_bd : |ϖ₀| ≤ NSj_v / P * ng :=
    (Complex.abs_re_le_norm _).trans (le_trans (le_add_of_nonneg_left (R10.y0Norm_nonneg D.ha D.prof P C.M _)) hSj_R)
  obtain ⟨hY_dom, hY_eq⟩ := reducedRes_dom_and_eq S j RX
  let Yp_vec : H2Space a := Y_vec - (ϖ₀ : ℂ) • refColAt ν β a
  have hYp_dom : Yp_vec ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
    ((ouDomain D.ha).prod (ouDomain D.ha)).sub_mem hY_dom
      (((ouDomain D.ha).prod (ouDomain D.ha)).smul_mem (ϖ₀ : ℂ) S.hFa_dom)
  let Yu : ℝ → ℝ := fun x => (ouRep D.ha Y_vec.1 |x|).re
  let Yv : ℝ → ℝ := fun x => (ouRep D.ha Y_vec.2 |x|).re
  let Ypu : ℝ → ℝ := fun x => (ouRep D.ha Yp_vec.1 |x|).re
  let Ypv : ℝ → ℝ := fun x => (ouRep D.ha Yp_vec.2 |x|).re
  have hrep_Fa := ouRep_refColAt_eq S hf'c hw'c ⟨Np_v * P, hH.2.2.2.2.2.2.2.2.2⟩
  have hY_fd := R10.pairFormDomain.of_ouDomain hY_dom
  have hFa_fd := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hYp_fd := R10.pairFormDomain.of_ouDomain hYp_dom
  have hYp_pt : ∀ x ≥ 0, Ypu x = Yu x - ϖ₀ * refFaU ν β x ∧ Ypv x = Yv x - ϖ₀ * refFaV ν β x := fun x hx => by
    have hsm_fd := hFa_fd.smul (-(ϖ₀ : ℂ))
    have hYp_add : Yp_vec = Y_vec + (-(ϖ₀ : ℂ)) • refColAt ν β a := by
      unfold Yp_vec; rw [neg_smul, sub_eq_add_neg]
    have h1u : ouRep D.ha Yp_vec.1 x = ouRep D.ha Y_vec.1 x - (ϖ₀ : ℂ) * (refFaU ν β x : ℂ) := by
      rw [hYp_add, Prod.fst_add, ouRep_add_of_mem D.ha hY_fd.1 hsm_fd.1 (hYp_add ▸ hYp_fd).1 hx,
        Prod.smul_fst, ouRep_smul_of_mem D.ha _ hFa_fd.1 hsm_fd.1 hx, (hrep_Fa x hx).1]
      ring
    have h1v : ouRep D.ha Yp_vec.2 x = ouRep D.ha Y_vec.2 x - (ϖ₀ : ℂ) * (refFaV ν β x : ℂ) := by
      rw [hYp_add, Prod.snd_add, ouRep_add_of_mem D.ha hY_fd.2 hsm_fd.2 (hYp_add ▸ hYp_fd).2 hx,
        Prod.smul_snd, ouRep_smul_of_mem D.ha _ hFa_fd.2 hsm_fd.2 hx, (hrep_Fa x hx).2]
      ring
    change (ouRep D.ha Yp_vec.1 |x|).re = _ ∧ (ouRep D.ha Yp_vec.2 |x|).re = _
    rw [abs_of_nonneg hx, h1u, h1v]
    simp [Yu, Yv, abs_of_nonneg hx]
  -- `Ypu, Ypv` match the real parts of `R10.pinProj Y_vec` on `[0, ∞)` (hence `y0FnNorm` bound!)
  have hYp_y0 : y0FnNorm a P C.M E Ypu Ypv ≤ NSj_v / P * ng := by
    let Zp : H2Space a := R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) Y_vec
    have hZp_add : Zp = Y_vec + (-(R10.pinX D.ha wPin P (profW' ν β) Y_vec)) • refColAt ν β a := by
      unfold Zp R10.pinProj; rw [neg_smul, sub_eq_add_neg]
    have hZp_fd : R10.pairFormDomain D.ha Zp := by rw [hZp_add]; exact hY_fd.add (hFa_fd.smul _)
    have hZp_re : ∀ x ≥ 0, (ouRep D.ha Zp.1 |x|).re = Ypu x ∧ (ouRep D.ha Zp.2 |x|).re = Ypv x := fun x hx => by
      have hsm_fd := hFa_fd.smul (-(R10.pinX D.ha wPin P (profW' ν β) Y_vec))
      rw [abs_of_nonneg hx, (hYp_pt x hx).1, (hYp_pt x hx).2]
      constructor
      · have h1 : ouRep D.ha Zp.1 x = ouRep D.ha Y_vec.1 x - R10.pinX D.ha wPin P (profW' ν β) Y_vec * (refFaU ν β x : ℂ) := by
          rw [hZp_add, Prod.fst_add, ouRep_add_of_mem D.ha hY_fd.1 hsm_fd.1 (hZp_add ▸ hZp_fd).1 hx,
            Prod.smul_fst, ouRep_smul_of_mem D.ha _ hFa_fd.1 hsm_fd.1 hx, (hrep_Fa x hx).1]; ring
        rw [h1, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        simp [Yu, ϖ₀, abs_of_nonneg hx]
      · have h1 : ouRep D.ha Zp.2 x = ouRep D.ha Y_vec.2 x - R10.pinX D.ha wPin P (profW' ν β) Y_vec * (refFaV ν β x : ℂ) := by
          rw [hZp_add, Prod.snd_add, ouRep_add_of_mem D.ha hY_fd.2 hsm_fd.2 (hZp_add ▸ hZp_fd).2 hx,
            Prod.smul_snd, ouRep_smul_of_mem D.ha _ hFa_fd.2 hsm_fd.2 hx, (hrep_Fa x hx).2]; ring
        rw [h1, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        simp [Yv, ϖ₀, abs_of_nonneg hx]
    have hyeq : y0FnNorm a P C.M E Ypu Ypv =
        y0FnNorm a P C.M E (fun x => (ouRep D.ha Zp.1 |x|).re) (fun x => (ouRep D.ha Zp.2 |x|).re) := by
      unfold y0FnNorm stripSupFn xNorm
      congr 1
      · congr 1; ext r; simp only [Set.mem_image]
        constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by rw [(hZp_re x hx.1).1, (hZp_re x hx.1).2]⟩
      · congr 2; apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx; dsimp only; rw [(hZp_re x (mem_Ioi.mp hx).le).1]
    rw [hyeq]
    exact (y0FnNorm_ouRep_re_le (D := D) hP0 hstrip_ne hZp_fd).trans
      (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hSj_R)
  have hP_Yp_y0 : P * y0FnNorm a P C.M E Ypu Ypv ≤ NSj_v * ng := by
    have := mul_le_mul_of_nonneg_left hYp_y0 hP0.le
    rwa [show P * (NSj_v / P * ng) = NSj_v * ng by field_simp [hP0.ne']] at this
  -- Bound `‖Yp_vec‖` and `x2Norm a Ypu Ypv`
  have hFa_x2_bd : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Np_v * P := by
    have h7 : x2Norm a (refFaU ν β) (refFaV ν β) + x2Norm a (refF0U ν β) (refF0V ν β) +
        x2Norm a (refSdotU ν β) (refSdotV ν β) ≤ Np_v * P := hH.2.2.2.2.2.2.1.1
    linarith only [h7, x2Norm_nonneg a (refF0U ν β) (refF0V ν β), x2Norm_nonneg a (refSdotU ν β) (refSdotV ν β)]
  have hF0_x2_bd : x2Norm a (refF0U ν β) (refF0V ν β) ≤ Np_v * P := by
    have h7 : x2Norm a (refFaU ν β) (refFaV ν β) + x2Norm a (refF0U ν β) (refF0V ν β) +
        x2Norm a (refSdotU ν β) (refSdotV ν β) ≤ Np_v * P := hH.2.2.2.2.2.2.1.1
    linarith only [h7, x2Norm_nonneg a (refFaU ν β) (refFaV ν β), x2Norm_nonneg a (refSdotU ν β) (refSdotV ν β)]
  have pFaU : PolyGrowth (refFaU ν β) :=
    ⟨Np_v * P, 1, fun x hx => by rw [pow_one]; exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hH.2.2.2.2.2.2.2.2.2 x hx)⟩
  have pFaV : PolyGrowth (refFaV ν β) :=
    ⟨Np_v * P, 1, fun x hx => by rw [pow_one]; exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hH.2.2.2.2.2.2.2.2.2 x hx)⟩
  have pF0U : PolyGrowth (refF0U ν β) := ⟨Npar_v * P ^ 2, 2, hF0_poly⟩
  have hFaU_mem := (memLp_of_polyGrowth ha0 hFa_sm.1.continuous.continuousOn pFaU).1
  have hFaV_mem := (memLp_of_polyGrowth ha0 hFa_sm.2.1.continuous.continuousOn pFaV).1
  have hF0U_mem := (memLp_of_polyGrowth ha0 hFa_sm.2.2.continuous.continuousOn pF0U).1
  have hFa_toLp : refColAt ν β a =
      (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)), R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) := by
    have h1 := pair_eq_toLpOU_of_real ha0 hFa_fd (fun x hx => by rw [(hrep_Fa x hx).1, (hrep_Fa x hx).2]; simp)
    rw [h1]
    have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
      unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
    have h1u : R10.toLpOU a (fun x => ((ouRep D.ha (refColAt ν β a).1 |x|).re : ℂ)) =
        R10.toLpOU a (fun x => (refFaU ν β x : ℂ)) := by
      have hae : (fun x => ((ouRep D.ha (refColAt ν β a).1 |x|).re : ℂ)) =ᵐ[ouMeasure a]
          fun x => (refFaU ν β x : ℂ) :=
        hae_pos.mono fun x hx => by dsimp only; rw [abs_of_pos hx, (hrep_Fa x hx.le).1]; simp
      have hm := hFaU_mem.ae_eq hae.symm
      rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp hFaU_mem]
      exact Lp.ext ((MeasureTheory.MemLp.coeFn_toLp hm).trans (hae.trans (MeasureTheory.MemLp.coeFn_toLp hFaU_mem).symm))
    have h1v : R10.toLpOU a (fun x => ((ouRep D.ha (refColAt ν β a).2 |x|).re : ℂ)) =
        R10.toLpOU a (fun x => (refFaV ν β x : ℂ)) := by
      have hae : (fun x => ((ouRep D.ha (refColAt ν β a).2 |x|).re : ℂ)) =ᵐ[ouMeasure a]
          fun x => (refFaV ν β x : ℂ) :=
        hae_pos.mono fun x hx => by dsimp only; rw [abs_of_pos hx, (hrep_Fa x hx.le).2]; simp
      have hm := hFaV_mem.ae_eq hae.symm
      rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp hFaV_mem]
      exact Lp.ext ((MeasureTheory.MemLp.coeFn_toLp hm).trans (hae.trans (MeasureTheory.MemLp.coeFn_toLp hFaV_mem).symm))
    exact Prod.ext h1u h1v
  have hFa_norm : ‖refColAt ν β a‖ ≤ Np_v * P := by
    rw [hFa_toLp]; exact (norm_pair_toLpOU_le_x2Norm hFaU_mem hFaV_mem).trans hFa_x2_bd
  have hYp_norm : ‖Yp_vec‖ ≤ NSj_v * NR + NSj_v * Np_v * ng := by
    have h1 : ‖Yp_vec‖ ≤ ‖Y_vec‖ + |ϖ₀| * ‖refColAt ν β a‖ := by
      unfold Yp_vec
      calc ‖Y_vec - (ϖ₀ : ℂ) • refColAt ν β a‖ ≤ ‖Y_vec‖ + ‖(ϖ₀ : ℂ) • refColAt ν β a‖ := norm_sub_le _ _
        _ = ‖Y_vec‖ + |ϖ₀| * ‖refColAt ν β a‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |ϖ₀| * ‖refColAt ν β a‖ ≤ NSj_v * Np_v * ng := by
      have hm := mul_le_mul hϖ₀_bd hFa_norm (norm_nonneg _) (by positivity)
      rwa [show NSj_v / P * ng * (Np_v * P) = NSj_v * Np_v * ng by field_simp [hP0.ne']] at hm
    linarith only [h1, hY_norm, h2]
  have hYp_x2 : x2Norm a Ypu Ypv ≤ 2 * NSj_v * (1 + Np_v) * (NR + ng) := by
    have h1 := x2Norm_ouRep_re_le (D := D) ⟨Yp_vec, hYp_dom⟩
    have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : √2 * ‖Yp_vec‖ ≤ 2 * (NSj_v * NR + NSj_v * Np_v * ng) :=
      mul_le_mul hsq2 hYp_norm (norm_nonneg _) (by norm_num)
    have h3 : 2 * (NSj_v * NR + NSj_v * Np_v * ng) ≤ 2 * NSj_v * (1 + Np_v) * (NR + ng) := by
      have hA : 0 ≤ 2 * NSj_v * Np_v * NR := by positivity
      have hB : 0 ≤ 2 * NSj_v * ng := by positivity
      linarith only [hA, hB]
    exact h1.trans (h2.trans h3)
  -- Inhomogeneous ODE for `Yp_vec`: `(lam - 𝓛) Yp_vec = (gp_u, gp_v)`
  let αj : ℝ := (S.psi j RX).re
  have hψR_eq : S.psi j RX = (αj : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hpsi_real Ru Rv)
  let φu := S.phiU j; let φv := S.phiV j
  obtain ⟨Cφ, hCφ⟩ := hQ
  have pφu : PolyGrowth φu := ⟨Cφ, 1, fun x hx => by
    rw [pow_one]; exact le_trans (by linarith [abs_nonneg (φv x), abs_nonneg (deriv φu x), abs_nonneg (deriv φv x)]) (hCφ x hx)⟩
  have pφv : PolyGrowth φv := ⟨Cφ, 1, fun x hx => by
    rw [pow_one]; exact le_trans (by linarith [abs_nonneg (φu x), abs_nonneg (deriv φu x), abs_nonneg (deriv φv x)]) (hCφ x hx)⟩
  have hφu_c : ContinuousOn φu (Ici 0) := hphi_sm.1.continuous.continuousOn
  have hφv_c : ContinuousOn φv (Ici 0) := hphi_sm.2.continuous.continuousOn
  have hφu_mem := (memLp_of_polyGrowth ha0 hφu_c pφu).1
  have hφv_mem := (memLp_of_polyGrowth ha0 hφv_c pφv).1
  have hφ_toLp : (S.phi j : H2Space a) =
      (R10.toLpOU a (fun x => (φu x : ℂ)), R10.toLpOU a (fun x => (φv x : ℂ))) :=
    pair_eq_toLpOU_of_real ha0 (R10.pairFormDomain.of_ouDomain (S.phi j).2) (S.hphi_real j)
  let gpu : ℝ → ℝ := fun x => Ru x - αj * φu x - ϖ₀ * ((lam - 2 * a) * refFaU ν β x - 2 * μ * refF0U ν β x)
  let gpv : ℝ → ℝ := fun x => Rv x - αj * φv x - ϖ₀ * ((lam - 2 * a) * refFaV ν β x)
  have hgpu_c : Continuous gpu :=
    (hRu.sub (continuous_const.mul hphi_sm.1.continuous)).sub
      (continuous_const.mul ((continuous_const.mul hFa_sm.1.continuous).sub (continuous_const.mul hFa_sm.2.2.continuous)))
  have hgpv_c : Continuous gpv :=
    (hRv.sub (continuous_const.mul hphi_sm.2.continuous)).sub (continuous_const.mul (continuous_const.mul hFa_sm.2.1.continuous))
  have pgpu : PolyGrowth gpu :=
    (pRu.sub (pφu.const_mul αj)).sub (((pFaU.const_mul (lam - 2 * a)).sub (pF0U.const_mul (2 * μ))).const_mul ϖ₀)
  have pgpv : PolyGrowth gpv :=
    (pRv.sub (pφv.const_mul αj)).sub ((pFaV.const_mul (lam - 2 * a)).const_mul ϖ₀)
  have hgpu_mem := (memLp_of_polyGrowth ha0 hgpu_c.continuousOn pgpu).1
  have hgpv_mem := (memLp_of_polyGrowth ha0 hgpv_c.continuousOn pgpv).1
  have hYp_eq : (lam : ℂ) • Yp_vec - D.linOp ⟨Yp_vec, hYp_dom⟩ =
      (R10.toLpOU a (fun x => (gpu x : ℂ)), R10.toLpOU a (fun x => (gpv x : ℂ))) := by
    have hlin : D.linOp ⟨Yp_vec, hYp_dom⟩ = D.linOp ⟨Y_vec, hY_dom⟩ - (ϖ₀ : ℂ) • D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ := by
      have hsub : (⟨Yp_vec, hYp_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
          ⟨Y_vec, hY_dom⟩ - (ϖ₀ : ℂ) • ⟨refColAt ν β a, S.hFa_dom⟩ := Subtype.ext rfl
      rw [hsub, map_sub, map_smul]
    have hstep_sub : (lam : ℂ) • Yp_vec - (D.linOp ⟨Y_vec, hY_dom⟩ - (ϖ₀ : ℂ) • D.linOp ⟨refColAt ν β a, S.hFa_dom⟩) =
        ((lam : ℂ) • Y_vec - D.linOp ⟨Y_vec, hY_dom⟩) -
          (ϖ₀ : ℂ) • ((lam : ℂ) • refColAt ν β a - D.linOp ⟨refColAt ν β a, S.hFa_dom⟩) := by
      show (lam : ℂ) • (Y_vec - (ϖ₀ : ℂ) • refColAt ν β a) - _ = _
      rw [smul_sub, smul_sub, smul_comm (lam : ℂ) (ϖ₀ : ℂ) (refColAt ν β a)]; abel
    rw [hlin, hstep_sub]
    rw [hY_eq, hψR_eq, hφ_toLp, hLFa, hFa_toLp]
    apply Prod.ext
    · change (R10.toLpOU a (fun x => (Ru x : ℂ)) - (αj : ℂ) • R10.toLpOU a (fun x => (φu x : ℂ))) -
          (ϖ₀ : ℂ) • ((lam : ℂ) • R10.toLpOU a (fun x => (refFaU ν β x : ℂ)) -
            (((2 * a : ℝ) : ℂ) • R10.toLpOU a (fun x => (refFaU ν β x : ℂ)) +
              ((2 * μ : ℝ) : ℂ) • R10.toLpOU a (fun x => (refF0U ν β x : ℂ)))) =
        R10.toLpOU a (fun x => (gpu x : ℂ))
      rw [R10.toLpOU_eq_of_memLp hRu_mem, R10.toLpOU_eq_of_memLp hφu_mem,
        R10.toLpOU_eq_of_memLp hFaU_mem, R10.toLpOU_eq_of_memLp hF0U_mem, R10.toLpOU_eq_of_memLp hgpu_mem]
      refine Lp.ext ?_
      filter_upwards [
        Lp.coeFn_sub (hRu_mem.toLp _ - (αj : ℂ) • hφu_mem.toLp _)
          ((ϖ₀ : ℂ) • ((lam : ℂ) • hFaU_mem.toLp _ - (((2 * a : ℝ) : ℂ) • hFaU_mem.toLp _ + ((2 * μ : ℝ) : ℂ) • hF0U_mem.toLp _))),
        Lp.coeFn_sub (hRu_mem.toLp _) ((αj : ℂ) • hφu_mem.toLp _),
        Lp.coeFn_smul (αj : ℂ) (hφu_mem.toLp _),
        Lp.coeFn_smul (ϖ₀ : ℂ) ((lam : ℂ) • hFaU_mem.toLp _ - (((2 * a : ℝ) : ℂ) • hFaU_mem.toLp _ + ((2 * μ : ℝ) : ℂ) • hF0U_mem.toLp _)),
        Lp.coeFn_sub ((lam : ℂ) • hFaU_mem.toLp _) (((2 * a : ℝ) : ℂ) • hFaU_mem.toLp _ + ((2 * μ : ℝ) : ℂ) • hF0U_mem.toLp _),
        Lp.coeFn_add (((2 * a : ℝ) : ℂ) • hFaU_mem.toLp _) (((2 * μ : ℝ) : ℂ) • hF0U_mem.toLp _),
        Lp.coeFn_smul (lam : ℂ) (hFaU_mem.toLp _),
        Lp.coeFn_smul ((2 * a : ℝ) : ℂ) (hFaU_mem.toLp _),
        Lp.coeFn_smul ((2 * μ : ℝ) : ℂ) (hF0U_mem.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hRu_mem, MeasureTheory.MemLp.coeFn_toLp hφu_mem,
        MeasureTheory.MemLp.coeFn_toLp hFaU_mem, MeasureTheory.MemLp.coeFn_toLp hF0U_mem,
        MeasureTheory.MemLp.coeFn_toLp hgpu_mem] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]; unfold gpu; push_cast; ring
    · change (R10.toLpOU a (fun x => (Rv x : ℂ)) - (αj : ℂ) • R10.toLpOU a (fun x => (φv x : ℂ))) -
          (ϖ₀ : ℂ) • ((lam : ℂ) • R10.toLpOU a (fun x => (refFaV ν β x : ℂ)) -
            (((2 * a : ℝ) : ℂ) • R10.toLpOU a (fun x => (refFaV ν β x : ℂ)) +
              ((2 * μ : ℝ) : ℂ) • (0 : HSpace a))) =
        R10.toLpOU a (fun x => (gpv x : ℂ))
      rw [smul_zero, add_zero, R10.toLpOU_eq_of_memLp hRv_mem, R10.toLpOU_eq_of_memLp hφv_mem,
        R10.toLpOU_eq_of_memLp hFaV_mem, R10.toLpOU_eq_of_memLp hgpv_mem]
      refine Lp.ext ?_
      filter_upwards [
        Lp.coeFn_sub (hRv_mem.toLp _ - (αj : ℂ) • hφv_mem.toLp _)
          ((ϖ₀ : ℂ) • ((lam : ℂ) • hFaV_mem.toLp _ - ((2 * a : ℝ) : ℂ) • hFaV_mem.toLp _)),
        Lp.coeFn_sub (hRv_mem.toLp _) ((αj : ℂ) • hφv_mem.toLp _),
        Lp.coeFn_smul (αj : ℂ) (hφv_mem.toLp _),
        Lp.coeFn_smul (ϖ₀ : ℂ) ((lam : ℂ) • hFaV_mem.toLp _ - ((2 * a : ℝ) : ℂ) • hFaV_mem.toLp _),
        Lp.coeFn_sub ((lam : ℂ) • hFaV_mem.toLp _) (((2 * a : ℝ) : ℂ) • hFaV_mem.toLp _),
        Lp.coeFn_smul (lam : ℂ) (hFaV_mem.toLp _),
        Lp.coeFn_smul ((2 * a : ℝ) : ℂ) (hFaV_mem.toLp _),
        MeasureTheory.MemLp.coeFn_toLp hRv_mem, MeasureTheory.MemLp.coeFn_toLp hφv_mem,
        MeasureTheory.MemLp.coeFn_toLp hFaV_mem, MeasureTheory.MemLp.coeFn_toLp hgpv_mem] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; unfold gpv; push_cast; ring
  have hgp_poly : ∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gpu x| + |gpv x| ≤ Cg * (1 + x) ^ kg := by
    obtain ⟨C1, k1, hC1⟩ := pgpu; obtain ⟨C2, k2, hC2⟩ := pgpv
    refine ⟨max C1 0 + max C2 0, max k1 k2, fun x hx => ?_⟩
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have h1 : |gpu x| ≤ max C1 0 * (1 + x) ^ max k1 k2 :=
      (hC1 x hx).trans (mul_le_mul (le_max_left C1 0) (pow_le_pow_right₀ h1x (le_max_left k1 k2))
        (by positivity) (le_max_right C1 0))
    have h2 : |gpv x| ≤ max C2 0 * (1 + x) ^ max k1 k2 :=
      (hC2 x hx).trans (mul_le_mul (le_max_left C2 0) (pow_le_pow_right₀ h1x (le_max_right k1 k2))
        (by positivity) (le_max_right C2 0))
    linarith only [h1, h2]
  -- Classical ODE and polynomial growth for `Ypu, Ypv`
  obtain ⟨Ypu1, Ypu2, Ypv1, Ypv2, hYpu_d, hYpu1_d, hYpv_d, hYpv1_d, hYpu2_c, hYpv2_c,
      hYpu10, hYpv10, hYpre_d, hYpode⟩ :=
    coupled_inhom_classical hfc hEc hprofE_c hprofF_c lam ⟨Yp_vec, hYp_dom⟩ gpu gpv
      hgpu_c.continuousOn hgpv_c.continuousOn hgpu_mem hgpv_mem hYp_eq
  obtain ⟨pYpu, pYpu1, pYpu2, pYpv, pYpv1, pYpv2⟩ :=
    polyGrowth_of_ouRep_bound D hν0 ha0 hP0 lam ⟨Yp_vec, hYp_dom⟩ gpu gpv
      (hQ_inst ⟨Yp_vec, hYp_dom⟩ αj ϖ₀ hgp_poly hYp_eq) hgp_poly hEf_pos hE_glob hEf_glob
      hYpu2_c hYpv2_c hYpu10 hYpv10 hYpre_d hYpode
  -- Weighted `X²` norm of `gp`
  have hgp_wx2 : x2Norm a (fun x => (1 + x) * gpu x) (fun x => (1 + x) * gpv x) ≤
      (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v) * NR + 3 * a * NSj_v * Npar_v * ng := by
    have hφ_wx2 : x2Norm a (fun x => (1 + x) * φu x) (fun x => (1 + x) * φv x) ≤
        (3 * Npin' + 40 * Npin' ^ 2) * √P * |cj| :=
      phi_frame_weighted_norm ha5 hP8 hP_ea (by linarith only [C.hH]) hNpin'_ge1 hϖ_ge1 hϖ_le_pin
        hφu_c hφv_c (hpin2_hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqP_pos.le) (abs_nonneg _)))
        (fun x hx => ⟨(hhot_phi x hx).1, (hhot_phi x hx).2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hϖ_ge1])) (abs_nonneg _))
          (by linarith only [hx]))⟩)
    have hα_cj : |αj| * (√P * |cj|) ≤ 2 * Npin' * Nfive_v * NR := by
      have h1 : |αj| * ‖(S.phi j : H2Space a)‖ ≤ Nfive_v * NR := by
        have hr : ‖rieszP D.res (lam : ℂ) (S.rad j) RX‖ = |αj| * ‖(S.phi j : H2Space a)‖ := by
          rw [S.hpsi_riesz j RX, hψR_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        rw [← hr]
        exact (ContinuousLinearMap.le_opNorm _ RX).trans (mul_le_mul hriesz_j hRX_norm (norm_nonneg _) (by positivity))
      have h2 : √P * |cj| ≤ Npin_v * (√2 * ‖(S.phi j : H2Space a)‖) := by
        have hlo := mul_le_mul_of_nonneg_left hpin2_lo (show 0 ≤ Npin_v by positivity)
        have h3 : Npin_v * (Npin_v⁻¹ * √P * |cj|) = √P * |cj| := by field_simp [show Npin_v ≠ 0 by linarith only [hNpin]]
        rw [h3] at hlo
        exact hlo.trans (mul_le_mul_of_nonneg_left (x2Norm_ouRep_re_le (D := D) (S.phi j)) (by positivity))
      have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hNpin'_nn : 0 ≤ Npin' := by linarith only [hNpin'_ge1]
      have h3 : √P * |cj| ≤ 2 * Npin' * ‖(S.phi j : H2Space a)‖ :=
        h2.trans (by
          have := mul_le_mul (le_max_left Npin_v Np_v) (mul_le_mul_of_nonneg_right hsq2 (norm_nonneg (S.phi j : H2Space a)))
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (S.phi j : H2Space a))) hNpin'_nn
          linarith only [this])
      calc |αj| * (√P * |cj|) ≤ |αj| * (2 * Npin' * ‖(S.phi j : H2Space a)‖) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = 2 * Npin' * (|αj| * ‖(S.phi j : H2Space a)‖) := by ring
        _ ≤ 2 * Npin' * (Nfive_v * NR) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * Npin' * Nfive_v * NR := by ring
    have hterm_φ : |αj| * x2Norm a (fun x => (1 + x) * φu x) (fun x => (1 + x) * φv x) ≤
        2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v * NR := by
      calc |αj| * x2Norm a (fun x => (1 + x) * φu x) (fun x => (1 + x) * φv x)
          ≤ |αj| * ((3 * Npin' + 40 * Npin' ^ 2) * √P * |cj|) := mul_le_mul_of_nonneg_left hφ_wx2 (abs_nonneg _)
        _ = (3 * Npin' + 40 * Npin' ^ 2) * (|αj| * (√P * |cj|)) := by ring
        _ ≤ (3 * Npin' + 40 * Npin' ^ 2) * (2 * Npin' * Nfive_v * NR) :=
            mul_le_mul_of_nonneg_left hα_cj (by positivity)
        _ = 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v * NR := by ring
    have hlam2a : |lam - 2 * a| ≤ 2 * a := by rw [abs_le]; constructor <;> linarith only [hlam_lo, hlam_hi, ha0]
    have hFa_wx : x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) ≤ Npar_v * P :=
      le_trans (le_add_of_nonneg_right (x2Norm_nonneg _ _ _)) hFaF0_wx2
    have hF0_wx : x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤ Npar_v * P :=
      le_trans (le_add_of_nonneg_left (x2Norm_nonneg _ _ _)) hFaF0_wx2
    have hterm_Fa : |-(ϖ₀ * (lam - 2 * a))| *
          x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) ≤
        2 * a * NSj_v * Npar_v * ng := by
      rw [abs_neg, abs_mul]
      have hm := mul_le_mul (mul_le_mul hϖ₀_bd hlam2a (abs_nonneg _) (by positivity)) hFa_wx
        (x2Norm_nonneg _ _ _) (by positivity)
      rwa [show NSj_v / P * ng * (2 * a) * (Npar_v * P) = 2 * a * NSj_v * Npar_v * ng by field_simp [hP0.ne']] at hm
    have hterm_F0 : |ϖ₀ * (2 * μ)| *
          x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤
        a * NSj_v * Npar_v * ng := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * μ by positivity)]
      have h2μ : 2 * μ ≤ a := by linarith only [hμ1, ha5]
      have hm := mul_le_mul (mul_le_mul hϖ₀_bd h2μ (by positivity) (by positivity)) hF0_wx
        (x2Norm_nonneg _ _ _) (by positivity)
      rwa [show NSj_v / P * ng * a * (Npar_v * P) = a * NSj_v * Npar_v * ng by field_simp [hP0.ne']] at hm
    -- Triangle inequality for `((1+x)*gpu, (1+x)*gpv)`
    have hdec_u : (fun x => (1 + x) * gpu x) =
        fun x => ((1 + x) * Ru x + (-αj) * ((1 + x) * φu x)) +
          ((-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaU ν β x) + (ϖ₀ * (2 * μ)) * ((1 + x) * refF0U ν β x)) := by
      funext x; unfold gpu; ring
    have hdec_v : (fun x => (1 + x) * gpv x) =
        fun x => ((1 + x) * Rv x + (-αj) * ((1 + x) * φv x)) +
          ((-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaV ν β x) + (ϖ₀ * (2 * μ)) * ((1 + x) * refF0V ν β x)) := by
      funext x; unfold gpv refF0V; ring
    have hi_R : IntegrableOn (fun x => (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x) (Ioi 0) :=
      (((((PolyGrowth.const 1).add PolyGrowth.id').mul pRu).pow 2).add
        ((((PolyGrowth.const 1).add PolyGrowth.id').mul pRv).pow 2)).integrableOn ha0
        ((((continuousOn_const.add continuousOn_id).mul hRu_c).pow 2).add
          (((continuousOn_const.add continuousOn_id).mul hRv_c).pow 2))
    have hi_φ : IntegrableOn (fun x => (((-αj) * ((1 + x) * φu x)) ^ 2 + ((-αj) * ((1 + x) * φv x)) ^ 2) * gw a x) (Ioi 0) :=
      ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pφu).const_mul (-αj)).pow 2).add
        (((((PolyGrowth.const 1).add PolyGrowth.id').mul pφv).const_mul (-αj)).pow 2)).integrableOn ha0
        ((((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hφu_c)).pow 2)).add
          (((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hφv_c)).pow 2)))
    have hi_Fa : IntegrableOn (fun x => (((-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaU ν β x)) ^ 2 +
        ((-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaV ν β x)) ^ 2) * gw a x) (Ioi 0) :=
      ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pFaU).const_mul _).pow 2).add
        (((((PolyGrowth.const 1).add PolyGrowth.id').mul pFaV).const_mul _).pow 2)).integrableOn ha0
        ((((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hFa_sm.1.continuous.continuousOn)).pow 2)).add
          (((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hFa_sm.2.1.continuous.continuousOn)).pow 2)))
    have hi_F0 : IntegrableOn (fun x => (((ϖ₀ * (2 * μ)) * ((1 + x) * refF0U ν β x)) ^ 2 +
        ((ϖ₀ * (2 * μ)) * ((1 + x) * refF0V ν β x)) ^ 2) * gw a x) (Ioi 0) :=
      ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pF0U).const_mul _).pow 2).add
        (((((PolyGrowth.const 1).add PolyGrowth.id').mul (PolyGrowth.const 0)).const_mul _).pow 2)).integrableOn ha0
        ((((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hFa_sm.2.2.continuous.continuousOn)).pow 2)).add
          (((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul continuousOn_const)).pow 2)))
    have hi_Rφ : IntegrableOn (fun x => (((1 + x) * Ru x + (-αj) * ((1 + x) * φu x)) ^ 2 +
        ((1 + x) * Rv x + (-αj) * ((1 + x) * φv x)) ^ 2) * gw a x) (Ioi 0) :=
      ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pRu).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pφu).const_mul (-αj))).pow 2).add
        (((((PolyGrowth.const 1).add PolyGrowth.id').mul pRv).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pφv).const_mul (-αj))).pow 2)).integrableOn ha0
        ((((((continuousOn_const.add continuousOn_id).mul hRu_c).add
            (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hφu_c))).pow 2)).add
          (((((continuousOn_const.add continuousOn_id).mul hRv_c).add
            (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hφv_c))).pow 2)))
    have hi_FaF0 : IntegrableOn (fun x => (((-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaU ν β x) +
          (ϖ₀ * (2 * μ)) * ((1 + x) * refF0U ν β x)) ^ 2 +
        ((-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaV ν β x) +
          (ϖ₀ * (2 * μ)) * ((1 + x) * refF0V ν β x)) ^ 2) * gw a x) (Ioi 0) :=
      (((((((PolyGrowth.const 1).add PolyGrowth.id').mul pFaU).const_mul _).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pF0U).const_mul _)).pow 2).add
        ((((((PolyGrowth.const 1).add PolyGrowth.id').mul pFaV).const_mul _).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul (PolyGrowth.const 0)).const_mul _)).pow 2)).integrableOn ha0
        ((((((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hFa_sm.1.continuous.continuousOn)).add
            (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hFa_sm.2.2.continuous.continuousOn))).pow 2)).add
          ((((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul hFa_sm.2.1.continuous.continuousOn)).add
            (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul continuousOn_const))).pow 2))))
    rw [hdec_u, hdec_v]
    have htri0 := x2Norm_add_le (a := a)
      (u1 := fun x => (1 + x) * Ru x + (-αj) * ((1 + x) * φu x))
      (u2 := fun x => (-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaU ν β x) + (ϖ₀ * (2 * μ)) * ((1 + x) * refF0U ν β x))
      (v1 := fun x => (1 + x) * Rv x + (-αj) * ((1 + x) * φv x))
      (v2 := fun x => (-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaV ν β x) + (ϖ₀ * (2 * μ)) * ((1 + x) * refF0V ν β x))
      (((continuous_const.add continuous_id).mul hRu).add (continuous_const.mul ((continuous_const.add continuous_id).mul hphi_sm.1.continuous)) |>.measurable)
      ((continuous_const.mul ((continuous_const.add continuous_id).mul hFa_sm.1.continuous)).add (continuous_const.mul ((continuous_const.add continuous_id).mul hFa_sm.2.2.continuous)) |>.measurable)
      (((continuous_const.add continuous_id).mul hRv).add (continuous_const.mul ((continuous_const.add continuous_id).mul hphi_sm.2.continuous)) |>.measurable)
      ((continuous_const.mul ((continuous_const.add continuous_id).mul hFa_sm.2.1.continuous)).add (continuous_const.mul ((continuous_const.add continuous_id).mul continuous_const)) |>.measurable)
      hi_Rφ hi_FaF0
    have htri1 := x2Norm_add_le (a := a)
      (u1 := fun x => (1 + x) * Ru x) (u2 := fun x => (-αj) * ((1 + x) * φu x))
      (v1 := fun x => (1 + x) * Rv x) (v2 := fun x => (-αj) * ((1 + x) * φv x))
      ((continuous_const.add continuous_id).mul hRu |>.measurable)
      (continuous_const.mul ((continuous_const.add continuous_id).mul hphi_sm.1.continuous) |>.measurable)
      ((continuous_const.add continuous_id).mul hRv |>.measurable)
      (continuous_const.mul ((continuous_const.add continuous_id).mul hphi_sm.2.continuous) |>.measurable)
      hi_R hi_φ
    have htri2 := x2Norm_add_le (a := a)
      (u1 := fun x => (-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaU ν β x))
      (u2 := fun x => (ϖ₀ * (2 * μ)) * ((1 + x) * refF0U ν β x))
      (v1 := fun x => (-(ϖ₀ * (lam - 2 * a))) * ((1 + x) * refFaV ν β x))
      (v2 := fun x => (ϖ₀ * (2 * μ)) * ((1 + x) * refF0V ν β x))
      (continuous_const.mul ((continuous_const.add continuous_id).mul hFa_sm.1.continuous) |>.measurable)
      (continuous_const.mul ((continuous_const.add continuous_id).mul hFa_sm.2.2.continuous) |>.measurable)
      (continuous_const.mul ((continuous_const.add continuous_id).mul hFa_sm.2.1.continuous) |>.measurable)
      (continuous_const.mul ((continuous_const.add continuous_id).mul continuous_const) |>.measurable)
      hi_Fa hi_F0
    rw [x2Norm_const_mul, abs_neg] at htri1
    rw [x2Norm_const_mul, x2Norm_const_mul] at htri2
    linarith only [htri0, htri1, htri2, hterm_φ, hterm_Fa, hterm_F0]
  -- Apply `frame_D_bound` to `(Ypu, Ypv)`
  obtain ⟨C_D, hC_D_eq⟩ : ∃ C_D : ℝ, C_D = 40 * √a * (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v +
      3 * a * NSj_v * Npar_v + 2 * NSj_v * (1 + Np_v) + NSj_v) := ⟨_, rfl⟩
  have hC_D_nn : 0 ≤ C_D := by rw [hC_D_eq]; positivity
  have hcold_small : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) P), E x * (1 + f x) ≤ 1 / 4 := fun x hx => by
    obtain ⟨hE1, hf1⟩ := hcold_E x hx
    have hP12 : P ^ (-12 : ℝ) * (1 + 2 * P) ≤ 1 / 4 := by
      have h1 : 1 + 2 * P ≤ 3 * P := by linarith only [hP1]
      have h2 : P ^ (-12 : ℝ) * (3 * P) = 3 * P ^ (-11 : ℝ) := by
        calc P ^ (-12 : ℝ) * (3 * P) = 3 * (P ^ (-12 : ℝ) * P ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 3 * P ^ ((-12 : ℝ) + 1) := by rw [← Real.rpow_add hP0]
          _ = 3 * P ^ (-11 : ℝ) := by norm_num
      have h3 : P ^ (-11 : ℝ) ≤ (10 ^ 8 : ℝ) ^ (-11 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hP8 (by norm_num)
      have h4 : (10 ^ 8 : ℝ) ^ (-11 : ℝ) ≤ 1 / 12 := by
        rw [Real.rpow_neg (by norm_num), show (10 ^ 8 : ℝ) ^ (11 : ℝ) = (10 ^ 8 : ℝ) ^ 11 by norm_cast]
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num
      have h34 : 3 * P ^ (-11 : ℝ) ≤ 3 * (1 / 12) := mul_le_mul_of_nonneg_left (h3.trans h4) (by norm_num)
      calc P ^ (-12 : ℝ) * (1 + 2 * P) ≤ P ^ (-12 : ℝ) * (3 * P) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hP0.le _)
        _ = 3 * P ^ (-11 : ℝ) := h2
        _ ≤ 3 * (1 / 12) := h34
        _ = 1 / 4 := by norm_num
    exact (mul_le_mul hE1 (by linarith only [hf1]) (by linarith only [(hEf_pos x hx.1).1]) (Real.rpow_nonneg hP0.le _)).trans hP12
  have hD_Yp := frame_D_bound hν23 hν1 ha5 hP8 hμ0 hμ1 hCM10 hCf hcf hlam_lo hlogP10 hηh_logP
    hM_cf hCf_P14 hexp_P12 hcutM_lo hcutMp_2 hcold_small hEc hfc hEf_pos hE_glob hE_hot2 hEf_glob
    (fun x hx hη hx2 => (hH.2.2.1.1 x hx hη hx2).2) (fun x hx => (hH.2.2.1.2 x hx).2.2)
    (fun x _ => hYpu_d x) hYpu1_d (fun x _ => hYpv_d x) hYpv1_d hYpu2_c hYpv2_c
    pYpu pYpu1 pYpu2 pYpv pYpv1 pYpv2 (fun x hx => (hYpode x hx).1) (fun x hx => (hYpode x hx).2)
  have hD_Yp_bd : x2Norm a (fun x => x * Ypu x) (fun x => x * Ypv x) + x2Norm a (dilOp Ypu) (dilOp Ypv) ≤
      C_D * (NR + ng) := by
    have hsum : x2Norm a (fun x => (1 + x) * gpu x) (fun x => (1 + x) * gpv x) +
        x2Norm a Ypu Ypv + P * y0FnNorm a P C.M E Ypu Ypv ≤
        (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v +
          3 * a * NSj_v * Npar_v + 2 * NSj_v * (1 + Np_v) + NSj_v) * (NR + ng) := by
      have h1 : (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v) * NR + 3 * a * NSj_v * Npar_v * ng ≤
          (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v + 3 * a * NSj_v * Npar_v) * (NR + ng) := by
        have hA : 0 ≤ (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v) * ng := by positivity
        have hB : 0 ≤ 3 * a * NSj_v * Npar_v * NR := by positivity
        linarith only [hA, hB]
      have h2 : NSj_v * ng ≤ NSj_v * (NR + ng) := by linarith only [mul_nonneg (show 0 ≤ NSj_v by positivity) hNR_nn]
      linarith only [hgp_wx2, hYp_x2, hP_Yp_y0, h1, h2]
    exact hD_Yp.trans (by
      have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 40 * √a by positivity)
      linarith only [this, show 40 * √a * ((1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v +
        3 * a * NSj_v * Npar_v + 2 * NSj_v * (1 + Np_v) + NSj_v) * (NR + ng)) = C_D * (NR + ng) by rw [hC_D_eq]; ring])
  have hYpu_c : ContinuousOn Ypu (Ici 0) := fun x _ => (hYpu_d x).continuousAt.continuousWithinAt
  have hYpv_c : ContinuousOn Ypv (Ici 0) := fun x _ => (hYpv_d x).continuousAt.continuousWithinAt
  have hYpu1_c : ContinuousOn Ypu1 (Ici 0) := fun x hx => (hYpu1_d x hx).continuousAt.continuousWithinAt
  have hYpv1_c : ContinuousOn Ypv1 (Ici 0) := fun x hx => (hYpv1_d x hx).continuousAt.continuousWithinAt
  have hYp_1x : x2Norm a (fun x => (1 + x) * Ypu x) (fun x => (1 + x) * Ypv x) ≤
      (C_D + 2 * NSj_v * (1 + Np_v)) * (NR + ng) := by
    have htri := x2Norm_add_le (a := a) (u1 := Ypu) (u2 := fun x => x * Ypu x) (v1 := Ypv) (v2 := fun x => x * Ypv x)
      (continuous_iff_continuousAt.mpr fun x => (hYpu_d x).continuousAt).measurable
      (continuous_id.mul (continuous_iff_continuousAt.mpr fun x => (hYpu_d x).continuousAt)).measurable
      (continuous_iff_continuousAt.mpr fun x => (hYpv_d x).continuousAt).measurable
      (continuous_id.mul (continuous_iff_continuousAt.mpr fun x => (hYpv_d x).continuousAt)).measurable
      (((pYpu.pow 2).add (pYpv.pow 2)).integrableOn ha0 ((hYpu_c.pow 2).add (hYpv_c.pow 2)))
      ((((PolyGrowth.id'.mul pYpu).pow 2).add ((PolyGrowth.id'.mul pYpv).pow 2)).integrableOn ha0
        (((continuousOn_id.mul hYpu_c).pow 2).add ((continuousOn_id.mul hYpv_c).pow 2)))
    have heq1 : (fun x => (1 + x) * Ypu x) = fun x => Ypu x + x * Ypu x := funext fun x => by ring
    have heq2 : (fun x => (1 + x) * Ypv x) = fun x => Ypv x + x * Ypv x := funext fun x => by ring
    rw [heq1, heq2]
    have hxY : x2Norm a (fun x => x * Ypu x) (fun x => x * Ypv x) ≤ C_D * (NR + ng) :=
      le_trans (le_add_of_nonneg_right (x2Norm_nonneg _ _ _)) hD_Yp_bd
    linarith only [htri, hYp_x2, hxY]
  -- Decomposition `Ldot Y = Ldot Yp + ϖ₀ • Ldot Fa`, and `Ldot Yp = ȧ D Yp + μ̇ (Ypu, 0) + C_r hYp`
  have hLdotFa_mem := refFa_deriv_polyGrowth_and_Ldot_memLp S hν23 ha0 hP0 hCpar
    hμa hQ' hfc hf'c hw'c hEc hprofE_c hprofF_c hEf_pos hE_glob hEf_glob hadot_bd hμdot_bd
    hEdot_m hEfdot_m hEdot_glob hFa_sm hH.2.2.2.2.2.2.2.2.2 hF0_poly hLFa
  obtain ⟨hhYp_mem, hhYp_norm, hLdotYp_mem1, hLdotYp_mem2, hLdotYp_eq⟩ := hY_memLp_and_Ldot_decomp (D := D) ha0 hP8 hCM10 hCf hcf
    (by linarith only [hNpar]) hlogP10 hηh_logP hcutM_lo hEc hEf_pos hE_glob
    (fun x hx hη hx2 => (hH.2.2.1.1 x hx hη hx2).2) hhot_sqrtEf hEdot_m hEfdot_m
    hEdot_strip hEdot_cold hEdot_hot (fun x _ => ⟨hYpu_d x, hYpv_d x⟩) hYpu_c hYpv_c hYpu1_c hYpv1_c
    pYpu pYpv pYpu1 pYpv1
  have hLdotYp_mem : MemLp (fun x => (linOpDotPtU ν β Ypu Ypv x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (linOpDotPtV ν β Ypu Ypv x : ℂ)) 2 (ouMeasure a) := ⟨hLdotYp_mem1, hLdotYp_mem2⟩
  have hmode_split : modeLdotSjR PF β hβ j Ru Rv =
      S.psiFn j (linOpDotPtU ν β Ypu Ypv) (linOpDotPtV ν β Ypu Ypv) +
      ϖ₀ * S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β)) (linOpDotPtV ν β (refFaU ν β) (refFaV ν β)) := by
    have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
      unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
    have hpt_u : (fun x => (linOpDotPtU ν β Yu Yv x : ℂ)) =ᵐ[ouMeasure a]
        fun x => (linOpDotPtU ν β Ypu Ypv x : ℂ) + (ϖ₀ : ℂ) * (linOpDotPtU ν β (refFaU ν β) (refFaV ν β) x : ℂ) :=
      hae_pos.mono fun x hx => by
        have hmem_nhds : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
        have hcongr_u : Yu =ᶠ[𝓝 x] fun y => Ypu y + ϖ₀ * refFaU ν β y :=
          Filter.eventually_of_mem hmem_nhds fun y hy => by linarith only [(hYp_pt y (mem_Ioi.mp hy).le).1]
        have hd_u : deriv Yu x = deriv Ypu x + ϖ₀ * deriv (refFaU ν β) x := by
          rw [hcongr_u.deriv_eq]
          have h1 : HasDerivAt (fun y => Ypu y + ϖ₀ * refFaU ν β y) (Ypu1 x + ϖ₀ * deriv (refFaU ν β) x) x :=
            (hYpu_d x).add ((hFa_sm.1.differentiable (by norm_num) x).hasDerivAt.const_mul ϖ₀)
          rw [h1.deriv, (hYpu_d x).deriv]
        dsimp only
        rw [linOpDotPtU_eq_linOpDotU, linOpDotPtU_eq_linOpDotU, linOpDotPtU_eq_linOpDotU]
        unfold linOpDotU dilOp
        have hYu : Yu x = Ypu x + ϖ₀ * refFaU ν β x := by linarith only [(hYp_pt x hx.le).1]
        have hYv : Yv x = Ypv x + ϖ₀ * refFaV ν β x := by linarith only [(hYp_pt x hx.le).2]
        rw [hd_u, hYu, hYv]; push_cast; ring
    have hpt_v : (fun x => (linOpDotPtV ν β Yu Yv x : ℂ)) =ᵐ[ouMeasure a]
        fun x => (linOpDotPtV ν β Ypu Ypv x : ℂ) + (ϖ₀ : ℂ) * (linOpDotPtV ν β (refFaU ν β) (refFaV ν β) x : ℂ) :=
      hae_pos.mono fun x hx => by
        have hmem_nhds : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
        have hcongr_v : Yv =ᶠ[𝓝 x] fun y => Ypv y + ϖ₀ * refFaV ν β y :=
          Filter.eventually_of_mem hmem_nhds fun y hy => by linarith only [(hYp_pt y (mem_Ioi.mp hy).le).2]
        have hd_v : deriv Yv x = deriv Ypv x + ϖ₀ * deriv (refFaV ν β) x := by
          rw [hcongr_v.deriv_eq]
          have h1 : HasDerivAt (fun y => Ypv y + ϖ₀ * refFaV ν β y) (Ypv1 x + ϖ₀ * deriv (refFaV ν β) x) x :=
            (hYpv_d x).add ((hFa_sm.2.1.differentiable (by norm_num) x).hasDerivAt.const_mul ϖ₀)
          rw [h1.deriv, (hYpv_d x).deriv]
        dsimp only
        rw [linOpDotPtV_eq_linOpDotV, linOpDotPtV_eq_linOpDotV, linOpDotPtV_eq_linOpDotV]
        unfold linOpDotV dilOp
        have hYu : Yu x = Ypu x + ϖ₀ * refFaU ν β x := by linarith only [(hYp_pt x hx.le).1]
        have hYv : Yv x = Ypv x + ϖ₀ * refFaV ν β x := by linarith only [(hYp_pt x hx.le).2]
        rw [hd_v, hYu, hYv]; push_cast; ring
    have hLu_mem := (hLdotYp_mem.1.add (hLdotFa_mem.1.const_mul (ϖ₀ : ℂ))).ae_eq hpt_u.symm
    have hLv_mem := (hLdotYp_mem.2.add (hLdotFa_mem.2.const_mul (ϖ₀ : ℂ))).ae_eq hpt_v.symm
    have hpair_eq : ((R10.toLpOU a (fun x => (linOpDotPtU ν β Yu Yv x : ℂ)),
        R10.toLpOU a (fun x => (linOpDotPtV ν β Yu Yv x : ℂ))) : H2Space a) =
        (R10.toLpOU a (fun x => (linOpDotPtU ν β Ypu Ypv x : ℂ)),
          R10.toLpOU a (fun x => (linOpDotPtV ν β Ypu Ypv x : ℂ))) +
        (ϖ₀ : ℂ) • (R10.toLpOU a (fun x => (linOpDotPtU ν β (refFaU ν β) (refFaV ν β) x : ℂ)),
          R10.toLpOU a (fun x => (linOpDotPtV ν β (refFaU ν β) (refFaV ν β) x : ℂ))) := by
      apply Prod.ext
      · change R10.toLpOU a (fun x => (linOpDotPtU ν β Yu Yv x : ℂ)) =
          R10.toLpOU a (fun x => (linOpDotPtU ν β Ypu Ypv x : ℂ)) +
          (ϖ₀ : ℂ) • R10.toLpOU a (fun x => (linOpDotPtU ν β (refFaU ν β) (refFaV ν β) x : ℂ))
        rw [R10.toLpOU_eq_of_memLp hLu_mem, R10.toLpOU_eq_of_memLp hLdotYp_mem.1, R10.toLpOU_eq_of_memLp hLdotFa_mem.1]
        refine Lp.ext ?_
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp hLu_mem,
          Lp.coeFn_add (hLdotYp_mem.1.toLp _) ((ϖ₀ : ℂ) • hLdotFa_mem.1.toLp _),
          Lp.coeFn_smul (ϖ₀ : ℂ) (hLdotFa_mem.1.toLp _),
          MeasureTheory.MemLp.coeFn_toLp hLdotYp_mem.1, MeasureTheory.MemLp.coeFn_toLp hLdotFa_mem.1, hpt_u] with x h1 h2 h3 h4 h5 h6
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3; rw [h1, h2, h3, h4, h5, h6]
      · change R10.toLpOU a (fun x => (linOpDotPtV ν β Yu Yv x : ℂ)) =
          R10.toLpOU a (fun x => (linOpDotPtV ν β Ypu Ypv x : ℂ)) +
          (ϖ₀ : ℂ) • R10.toLpOU a (fun x => (linOpDotPtV ν β (refFaU ν β) (refFaV ν β) x : ℂ))
        rw [R10.toLpOU_eq_of_memLp hLv_mem, R10.toLpOU_eq_of_memLp hLdotYp_mem.2, R10.toLpOU_eq_of_memLp hLdotFa_mem.2]
        refine Lp.ext ?_
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp hLv_mem,
          Lp.coeFn_add (hLdotYp_mem.2.toLp _) ((ϖ₀ : ℂ) • hLdotFa_mem.2.toLp _),
          Lp.coeFn_smul (ϖ₀ : ℂ) (hLdotFa_mem.2.toLp _),
          MeasureTheory.MemLp.coeFn_toLp hLdotYp_mem.2, MeasureTheory.MemLp.coeFn_toLp hLdotFa_mem.2, hpt_v] with x h1 h2 h3 h4 h5 h6
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3; rw [h1, h2, h3, h4, h5, h6]
    unfold modeLdotSjR FiveModeData.psiFn
    change (S.psi j (R10.toLpOU a (fun x => (linOpDotPtU ν β Yu Yv x : ℂ)),
        R10.toLpOU a (fun x => (linOpDotPtV ν β Yu Yv x : ℂ)))).re = _
    rw [hpair_eq, map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Bound the 4 pieces: `nPhi * |ȧ ψ_j(D Yp)|`, `nPhi * |μ̇ ψ_j(E11 Yp)|`, `nPhi * |ψ_j(C_r hYp)|`, `nPhi * |ϖ₀ ψ_j(Ldot Fa)|`
  have hnPhi_nn : 0 ≤ nPhi := by
    unfold nPhi FiveModeData.augYNormWithDeriv R10.y0C2Norm
    linarith only [R10.y0Norm_nonneg D.ha D.prof P C.M (S.PhiAug j).1, norm_nonneg (S.PhiAug j).2,
      norm_nonneg (((lam * S.kMode j : ℝ) : ℂ))]
  have hNR_ng_sq : (NR + ng) / √P ≤ NR + ng / √P := by
    rw [add_div]
    exact add_le_add (div_le_self hNR_nn hsqP_ge1) le_rfl
  let hYp := fun x => (refDot (fun β' => profEvalE ν β' x) β * Ypu x +
      refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * Ypv x) / √(E x)
  have hpart_Yp : nPhi * |S.psiFn j (linOpDotPtU ν β Ypu Ypv) (linOpDotPtV ν β Ypu Ypv)| ≤
      ((3 + Cpar * a) * Npin_v * a * (C_D + 2 * NSj_v * (1 + Np_v)) +
        Nres_v * (4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) * NSj_v +
          C_D + 2 * NSj_v * (1 + Np_v))) * ϖj * (NR + ng / √P) := by
    unfold FiveModeData.psiFn
    rw [hLdotYp_eq, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have htri : |((refDot (refA ν) β : ℂ) * S.psi j (R10.toLpOU a (fun x => (dilOp Ypu x : ℂ)),
          R10.toLpOU a (fun x => (dilOp Ypv x : ℂ))) +
        (refDot (refMu ν) β : ℂ) * S.psi j (R10.toLpOU a (fun x => (Ypu x : ℂ)), (0 : HSpace a)) +
        S.psi j (R10.burnSource ν D.prof (R10.toLpOU a (fun x => (hYp x : ℂ))))).re| ≤
      ‖(refDot (refA ν) β : ℂ) * S.psi j (R10.toLpOU a (fun x => (dilOp Ypu x : ℂ)),
          R10.toLpOU a (fun x => (dilOp Ypv x : ℂ)))‖ +
      ‖(refDot (refMu ν) β : ℂ) * S.psi j (R10.toLpOU a (fun x => (Ypu x : ℂ)), (0 : HSpace a))‖ +
      ‖S.psi j (R10.burnSource ν D.prof (R10.toLpOU a (fun x => (hYp x : ℂ))))‖ :=
      (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    -- 1. Drift term `nPhi * ‖ȧ * ψ_j(D Yp)‖`
    have hD_norm : ‖((R10.toLpOU a (fun x => (dilOp Ypu x : ℂ)), R10.toLpOU a (fun x => (dilOp Ypv x : ℂ))) : H2Space a)‖ ≤
        C_D * (NR + ng) := by
      have hae_pos : ∀ᵐ x ∂ouMeasure a, 0 < x := by
        unfold ouMeasure; rw [ae_withDensity_iff (measurable_ouDensity a)]
        exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx _ => hx)
      have hDu_m := ((memLp_of_polyGrowth ha0 (continuousOn_id.mul hYpu1_c).neg (PolyGrowth.id'.mul pYpu1).neg).1).ae_eq
        (hae_pos.mono fun x _ => by change ((-(x * Ypu1 x) : ℝ) : ℂ) = (dilOp Ypu x : ℂ); rw [dilOp, (hYpu_d x).deriv])
      have hDv_m := ((memLp_of_polyGrowth ha0 (continuousOn_id.mul hYpv1_c).neg (PolyGrowth.id'.mul pYpv1).neg).1).ae_eq
        (hae_pos.mono fun x _ => by change ((-(x * Ypv1 x) : ℝ) : ℂ) = (dilOp Ypv x : ℂ); rw [dilOp, (hYpv_d x).deriv])
      exact (norm_pair_toLpOU_le_x2Norm hDu_m hDv_m).trans (le_trans (le_add_of_nonneg_left (x2Norm_nonneg _ _ _)) hD_Yp_bd)
    have h1_bd : nPhi * ‖(refDot (refA ν) β : ℂ) * S.psi j (R10.toLpOU a (fun x => (dilOp Ypu x : ℂ)),
        R10.toLpOU a (fun x => (dilOp Ypv x : ℂ)))‖ ≤
        3 * Npin_v * a * C_D * ϖj * (NR + ng / √P) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm1 : ‖S.psi j (R10.toLpOU a (fun x => (dilOp Ypu x : ℂ)), R10.toLpOU a (fun x => (dilOp Ypv x : ℂ)))‖ ≤
          ‖S.psi j‖ * (C_D * (NR + ng)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hD_norm (norm_nonneg _))
      calc nPhi * (|refDot (refA ν) β| * ‖S.psi j _‖)
          ≤ nPhi * (3 * (‖S.psi j‖ * (C_D * (NR + ng)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hadot_bd hm1 (norm_nonneg _) (by norm_num)) hnPhi_nn
        _ = 3 * (nPhi * ‖S.psi j‖) * (C_D * (NR + ng)) := by ring
        _ ≤ 3 * (Npin_v * ϖj * a / √P) * (C_D * (NR + ng)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnPhi_psi (by norm_num)) (by positivity)
        _ = 3 * Npin_v * a * C_D * ϖj * ((NR + ng) / √P) := by ring
        _ ≤ 3 * Npin_v * a * C_D * ϖj * (NR + ng / √P) := mul_le_mul_of_nonneg_left hNR_ng_sq (by positivity)
    -- 2. `μ̇` term `nPhi * ‖μ̇ * ψ_j(Ypu, 0)‖`
    have hE11_norm : ‖((R10.toLpOU a (fun x => (Ypu x : ℂ)), (0 : HSpace a)) : H2Space a)‖ ≤
        2 * NSj_v * (1 + Np_v) * (NR + ng) := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact (norm_toLpOU_le_xNorm a Ypu).trans ((xNorm_le_x2Norm_left
        ((pYpu.pow 2).integrableOn ha0 (hYpu_c.pow 2)) ((pYpv.pow 2).integrableOn ha0 (hYpv_c.pow 2))).trans hYp_x2)
    have h2_bd : nPhi * ‖(refDot (refMu ν) β : ℂ) * S.psi j (R10.toLpOU a (fun x => (Ypu x : ℂ)), (0 : HSpace a))‖ ≤
        Cpar * a * Npin_v * a * (2 * NSj_v * (1 + Np_v)) * ϖj * (NR + ng / √P) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hμ_le : |refDot (refMu ν) β| ≤ Cpar * a := hμdot_bd.trans (by nlinarith only [hCpar, hμa, ha0])
      have hm1 : ‖S.psi j (R10.toLpOU a (fun x => (Ypu x : ℂ)), (0 : HSpace a))‖ ≤
          ‖S.psi j‖ * (2 * NSj_v * (1 + Np_v) * (NR + ng)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hE11_norm (norm_nonneg _))
      calc nPhi * (|refDot (refMu ν) β| * ‖S.psi j _‖)
          ≤ nPhi * ((Cpar * a) * (‖S.psi j‖ * (2 * NSj_v * (1 + Np_v) * (NR + ng)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hμ_le hm1 (norm_nonneg _) (by positivity)) hnPhi_nn
        _ = Cpar * a * (nPhi * ‖S.psi j‖) * (2 * NSj_v * (1 + Np_v) * (NR + ng)) := by ring
        _ ≤ Cpar * a * (Npin_v * ϖj * a / √P) * (2 * NSj_v * (1 + Np_v) * (NR + ng)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnPhi_psi (by positivity)) (by positivity)
        _ = Cpar * a * Npin_v * a * (2 * NSj_v * (1 + Np_v)) * ϖj * ((NR + ng) / √P) := by ring
        _ ≤ Cpar * a * Npin_v * a * (2 * NSj_v * (1 + Np_v)) * ϖj * (NR + ng / √P) :=
            mul_le_mul_of_nonneg_left hNR_ng_sq (by positivity)
    -- 3. Burning term `nPhi * ‖ψ_j(C_r hYp)‖ ≤ Nres_v * xNorm a hYp`
    have h3_res : nPhi * ‖S.psi j (R10.burnSource ν D.prof (R10.toLpOU a (fun x => (hYp x : ℂ))))‖ ≤
        Nres_v * xNorm a hYp := by
      let hh : HSpace a := R10.toLpOU a (fun x => (hYp x : ℂ))
      have hrb := hres_burn hh
      rw [hPsiAug_zero] at hrb
      have hPhi_fd : R10.pairFormDomain D.ha (S.PhiAug j).1 := by
        have hsub : (S.PhiAug j).1 = (S.phi j : H2Space a) + (-(S.kMode j : ℂ)) • refColAt ν β a := by
          change (S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a = _; rw [neg_smul, sub_eq_add_neg]
        rw [hsub]; exact (R10.pairFormDomain.of_ouDomain (S.phi j).2).add (hFa_fd.smul _)
      have hsm := augYNormWithDeriv_smul S hP0 hstrip_ne (S.psi j (R10.burnSource ν D.prof hh))
        (S.PhiAug j) (((lam * S.kMode j : ℝ) : ℂ)) hPhi_fd
      have h3eq : (lam : ℂ) * S.psi j (R10.burnSource ν D.prof hh) * (S.kMode j : ℂ) =
          S.psi j (R10.burnSource ν D.prof hh) * (((lam * S.kMode j : ℝ) : ℂ)) := by push_cast; ring
      rw [h3eq, hsm, mul_comm, hhYp_norm] at hrb
      exact hrb
    have hhYp_bd : xNorm a hYp ≤
        (4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) * NSj_v +
          C_D + 2 * NSj_v * (1 + Np_v)) * (NR + ng / √P) := by
      have hcold_sqE : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) P), √(E x) ≤ P ^ (-6 : ℝ) := fun x hx => by
        have h1 := (hcold_E x hx).1
        calc √(E x) ≤ √(P ^ (-12 : ℝ)) := Real.sqrt_le_sqrt h1
          _ = √((P ^ (-6 : ℝ)) ^ 2) := by
              rw [show (P ^ (-6 : ℝ)) ^ 2 = P ^ ((-6 : ℝ) * 2) by rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num]
              norm_num
          _ = P ^ (-6 : ℝ) := Real.sqrt_sq (Real.rpow_nonneg hP0.le _)
      have hi_1xY : IntegrableOn (fun x => (((1 + x) * Ypu x) ^ 2 + ((1 + x) * Ypv x) ^ 2) * gw a x) (Ioi 0) :=
        (((((PolyGrowth.const 1).add PolyGrowth.id').mul pYpu).pow 2).add
          ((((PolyGrowth.const 1).add PolyGrowth.id').mul pYpv).pow 2)).integrableOn ha0
          ((((continuousOn_const.add continuousOn_id).mul hYpu_c).pow 2).add
            (((continuousOn_const.add continuousOn_id).mul hYpv_c).pow 2))
      have hi_EYpu : IntegrableOn (fun x => (√(E x) * Ypu x) ^ 2 * gw a x) (Ioi 0) :=
        (((pYpu.pow 2).integrableOn ha0 (hYpu_c.pow 2)).const_mul (6 * P ^ 2)).mono'
          ((((Real.continuous_sqrt.comp_continuousOn (hEc.mono Ioi_subset_Ici_self)).mul
            (hYpu_c.mono Ioi_subset_Ici_self)).pow 2).mul (continuous_gw a).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le), mul_pow,
              Real.sq_sqrt (hEf_pos x (mem_Ioi.mp hx).le).2.le]
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hE_glob x (mem_Ioi.mp hx).le)
              (mul_nonneg (sq_nonneg (Ypu x)) (gw_pos a x).le)))
      have hh1 := uc8_hY_bound ha1 hP8 hCM10 hCf hcf hNpa (by linarith only [hNpar]) hlogP10 hlogP_a
        hηh_logP hM_cf hCf_P14 haM_half hH.1.2.1 hcutM_lo hcutMp_2 hcold_sqE hhot_sqrtEf h4Npar
        hEc hEf_pos hE_glob (fun x hx hη hx2 => (hH.2.2.1.1 x hx hη hx2).2)
        hEdot_m hEfdot_m hEdot_strip hEdot_cold hEdot_hot hYpu_c hYpv_c hi_1xY hi_EYpu
      have hPinv_sq : P⁻¹ ≤ (√P)⁻¹ := by
        rw [inv_le_inv₀ hP0 hsqP_pos]
        calc √P ≤ √P * √P := le_mul_of_one_le_right hsqP_pos.le hsqP_ge1
          _ = P := Real.mul_self_sqrt hP0.le
      have hP3_sq : P ^ (-3 : ℝ) ≤ (√P)⁻¹ := by
        have h1 : P ^ (-3 : ℝ) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        rw [Real.rpow_neg_one] at h1; exact h1.trans hPinv_sq
      have htA : 4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) * y0FnNorm a P C.M E Ypu Ypv ≤
          4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) * NSj_v * (NR + ng / √P) := by
        have h1 : y0FnNorm a P C.M E Ypu Ypv ≤ NSj_v * (NR + ng / √P) := by
          have hm : NSj_v / P * ng ≤ NSj_v * (ng / √P) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            have := mul_le_mul_of_nonneg_left hPinv_sq (show 0 ≤ NSj_v * ng by positivity)
            linarith only [this, show NSj_v * P⁻¹ * ng = NSj_v * ng * P⁻¹ by ring,
              show NSj_v * (ng * (√P)⁻¹) = NSj_v * ng * (√P)⁻¹ by ring]
          linarith only [hYp_y0, hm, mul_nonneg (show 0 ≤ NSj_v by positivity) hNR_nn]
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) by positivity)
        linarith only [this]
      have htB : P ^ (-3 : ℝ) * x2Norm a (fun x => (1 + x) * Ypu x) (fun x => (1 + x) * Ypv x) ≤
          (C_D + 2 * NSj_v * (1 + Np_v)) * (NR + ng / √P) := by
        have hm := mul_le_mul hP3_sq hYp_1x (x2Norm_nonneg _ _ _) (by positivity)
        have h2 : (√P)⁻¹ * ((C_D + 2 * NSj_v * (1 + Np_v)) * (NR + ng)) =
            (C_D + 2 * NSj_v * (1 + Np_v)) * ((NR + ng) / √P) := by rw [div_eq_mul_inv]; ring
        rw [h2] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left hNR_ng_sq (by positivity))
      linarith only [hh1, htA, htB]
    have h3_bd : nPhi * ‖S.psi j (R10.burnSource ν D.prof (R10.toLpOU a (fun x => (hYp x : ℂ))))‖ ≤
        Nres_v * (4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) * NSj_v +
          C_D + 2 * NSj_v * (1 + Np_v)) * ϖj * (NR + ng / √P) := by
      have h1 := h3_res.trans (mul_le_mul_of_nonneg_left hhYp_bd (by positivity))
      have h2 := le_mul_of_one_le_right (show 0 ≤ Nres_v * (4 * Npar_v * (1 + C.M * a) *
          (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) * NSj_v + C_D + 2 * NSj_v * (1 + Np_v)) *
          (NR + ng / √P) by positivity) hϖ_ge1
      linarith only [h1, h2]
    have h12_comb : 3 * Npin_v * a * C_D * ϖj * (NR + ng / √P) +
        Cpar * a * Npin_v * a * (2 * NSj_v * (1 + Np_v)) * ϖj * (NR + ng / √P) ≤
        (3 + Cpar * a) * Npin_v * a * (C_D + 2 * NSj_v * (1 + Np_v)) * ϖj * (NR + ng / √P) := by
      have hA : 0 ≤ 3 * Npin_v * a * (2 * NSj_v * (1 + Np_v)) * ϖj * (NR + ng / √P) := by positivity
      have hB : 0 ≤ Cpar * a * Npin_v * a * C_D * ϖj * (NR + ng / √P) := by positivity
      linarith only [hA, hB]
    have hcomb := mul_le_mul_of_nonneg_left htri hnPhi_nn
    linarith only [hcomb, h1_bd, h2_bd, h3_bd, h12_comb]
  -- 4. `ϖ₀ * Ldot Fa` term via `(uc8:LdotFa)`
  have hpart_Fa : nPhi * |ϖ₀ * S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β))
        (linOpDotPtV ν β (refFaU ν β) (refFaV ν β))| ≤
      Npin_v * a * NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * ϖj * (NR + ng / √P) := by
    have hLdotFa_bd : |S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β))
          (linOpDotPtV ν β (refFaU ν β) (refFaV ν β))| ≤
        ‖S.psi j‖ * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * P := by
      rw [hLdotFa_id]
      have hpsi_le : ∀ u v : ℝ → ℝ, |S.psiFn j u v| ≤ ‖S.psi j‖ * max (xNorm a u) (xNorm a v) := fun u v => by
        unfold FiveModeData.psiFn
        calc |(S.psi j _).re| ≤ ‖S.psi j _‖ := Complex.abs_re_le_norm _
          _ ≤ ‖S.psi j‖ * ‖((R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))) : H2Space a)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖S.psi j‖ * max (xNorm a u) (xNorm a v) := by
              rw [Prod.norm_def]
              exact mul_le_mul_of_nonneg_left (max_le_max (norm_toLpOU_le_xNorm a u) (norm_toLpOU_le_xNorm a v)) (norm_nonneg _)
      have ht1 : |(2 * a - lam) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β)| ≤ 2 * a * (‖S.psi j‖ * (Npar_v * P)) := by
        rw [abs_mul]
        have h1 : |2 * a - lam| ≤ 2 * a := by rw [abs_le]; constructor <;> linarith only [hlam_lo, hlam_hi, ha0]
        have h2 : max (xNorm a (refFaDotU ν β)) (xNorm a (refFaDotV ν β)) ≤ Npar_v * P := by
          exact max_le (by linarith only [hFdot_norm, xNorm_nonneg a (fun x => refDot (fun β' => refF0U ν β' x) β), xNorm_nonneg a (refFaDotV ν β)])
            (by linarith only [hFdot_norm, xNorm_nonneg a (fun x => refDot (fun β' => refF0U ν β' x) β), xNorm_nonneg a (refFaDotU ν β)])
        exact mul_le_mul h1 ((hpsi_le _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (abs_nonneg _) (by positivity)
      have ht2 : |2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ 6 * (‖S.psi j‖ * (Np_v * P)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : ‖((R10.toLpOU a (fun x => (refFaU ν β x : ℂ)), R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) : H2Space a)‖ ≤ Np_v * P :=
          (norm_pair_toLpOU_le_x2Norm hFaU_mem hFaV_mem).trans hFa_x2_bd
        have h2 : |S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ ‖S.psi j‖ * (Np_v * P) := by
          unfold FiveModeData.psiFn
          exact (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
        have h3 : 2 * |refDot (refA ν) β| ≤ 6 := by linarith only [hadot_bd]
        exact mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
      have ht3 : |2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β)| ≤ 2 * Cpar * (‖S.psi j‖ * (Np_v * P)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : ‖((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), R10.toLpOU a (fun x => (refF0V ν β x : ℂ))) : H2Space a)‖ ≤ Np_v * P :=
          (norm_pair_toLpOU_le_x2Norm hF0U_mem (by
            rw [show (fun x => (refF0V ν β x : ℂ)) = (0 : ℝ → ℂ) from funext fun _ => Complex.ofReal_zero]; exact MemLp.zero)).trans hF0_x2_bd
        have h2 : |S.psiFn j (refF0U ν β) (refF0V ν β)| ≤ ‖S.psi j‖ * (Np_v * P) := by
          unfold FiveModeData.psiFn
          exact (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
        have h3 : 2 * |refDot (refMu ν) β| ≤ 2 * Cpar := by nlinarith only [hμdot_bd, hμ1, hCpar]
        exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      have ht4 : |2 * μ * S.psiFn j (fun x => refDot (fun β' => refF0U ν β' x) β) (fun _ => 0)| ≤
          2 * (‖S.psi j‖ * (Npar_v * P)) := by
        rw [abs_mul, abs_of_pos (show 0 < 2 * μ by positivity)]
        have h0x : xNorm a (fun _ => (0 : ℝ)) = 0 := by unfold xNorm; simp
        have h2 : max (xNorm a (fun x => refDot (fun β' => refF0U ν β' x) β)) (xNorm a (fun _ => (0 : ℝ))) ≤ Npar_v * P := by
          rw [h0x, max_eq_left (xNorm_nonneg _ _)]
          linarith only [hFdot_norm, xNorm_nonneg a (refFaDotU ν β), xNorm_nonneg a (refFaDotV ν β)]
        exact mul_le_mul (by linarith only [hμ1]) ((hpsi_le _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
          (abs_nonneg _) (by norm_num)
      have htri : |(2 * a - lam) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β) +
            2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β) +
            2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β) +
            2 * μ * S.psiFn j (fun x => refDot (fun β' => refF0U ν β' x) β) (fun _ => 0)| ≤
          |(2 * a - lam) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β)| +
          |2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β)| +
          |2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β)| +
          |2 * μ * S.psiFn j (fun x => refDot (fun β' => refF0U ν β' x) β) (fun _ => 0)| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have hrem : 0 ≤ 2 * a * ‖S.psi j‖ * Np_v * P + (4 + 2 * Cpar) * ‖S.psi j‖ * Npar_v * P := by positivity
      have hring : 2 * a * (‖S.psi j‖ * (Npar_v * P)) + 6 * (‖S.psi j‖ * (Np_v * P)) +
          2 * Cpar * (‖S.psi j‖ * (Np_v * P)) + 2 * (‖S.psi j‖ * (Npar_v * P)) +
          (2 * a * ‖S.psi j‖ * Np_v * P + (4 + 2 * Cpar) * ‖S.psi j‖ * Npar_v * P) =
          ‖S.psi j‖ * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * P := by ring
      change |(2 * a - lam) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β) +
            2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β) +
            2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β) +
            2 * μ * S.psiFn j (fun x => refDot (fun β' => refF0U ν β' x) β) (fun _ => 0)| ≤ _
      linarith only [htri, ht1, ht2, ht3, ht4, hrem, hring]
    rw [abs_mul]
    have hP_cancel : (NSj_v / P * ng) * (‖S.psi j‖ * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * P) =
        ‖S.psi j‖ * (NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * ng) := by
      field_simp [hP0.ne']
    have hϖ_nn : 0 ≤ ϖj := by linarith only [hϖ_ge1]
    have hng_fac_nn : 0 ≤ NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * ng :=
      mul_nonneg (by positivity) hng_nn
    calc nPhi * (|ϖ₀| * |S.psiFn j _ _|)
        ≤ nPhi * ((NSj_v / P * ng) * (‖S.psi j‖ * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hϖ₀_bd hLdotFa_bd (abs_nonneg _) (mul_nonneg (by positivity) hng_nn)) hnPhi_nn
      _ = (nPhi * ‖S.psi j‖) * (NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * ng) := by
          rw [hP_cancel, ← mul_assoc]
      _ ≤ (Npin_v * ϖj * a / √P) * (NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * ng) :=
          mul_le_mul_of_nonneg_right hnPhi_psi hng_fac_nn
      _ = Npin_v * a * NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * ϖj * (ng / √P) := by ring
      _ ≤ Npin_v * a * NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) * ϖj * (NR + ng / √P) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hNR_nn) (mul_nonneg (by positivity) hϖ_nn)
  rw [hmode_split]
  have htri := mul_le_mul_of_nonneg_left
    (abs_add_le (S.psiFn j (linOpDotPtU ν β Ypu Ypv) (linOpDotPtV ν β Ypu Ypv))
      (ϖ₀ * S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β)) (linOpDotPtV ν β (refFaU ν β) (refFaV ν β))))
    hnPhi_nn
  have hfinal : nPhi * |S.psiFn j (linOpDotPtU ν β Ypu Ypv) (linOpDotPtV ν β Ypu Ypv) +
        ϖ₀ * S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β)) (linOpDotPtV ν β (refFaU ν β) (refFaV ν β))| ≤
      ((3 + Cpar * a) * Npin_v * a * (C_D + 2 * NSj_v * (1 + Np_v)) +
        Nres_v * (4 * Npar_v * (1 + C.M * a) * (a ^ (1 / 4 : ℝ) + 6 * √(C.M * a * Np_v)) * NSj_v +
          C_D + 2 * NSj_v * (1 + Np_v)) +
        Npin_v * a * NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v))) * ϖj * (NR + ng / √P) := by
    linarith only [htri, hpart_Yp, hpart_Fa]
  rw [hC_D_eq] at hfinal
  exact hfinal

set_option maxHeartbeats 800000 in
/-- Polynomial dominance helper for `uc8_E3frame_of`. -/
private lemma uc8_E3frame_poly_dom {a Cpar CM : ℝ} {Np Nfive Npar Npin NSj Nres : PosPoly}
    (ha1 : 1 ≤ a) (hCpar : 0 < Cpar) (hCM15 : 15 ≤ CM) :
    let Np_v := Np.eval a
    let Nfive_v := max (Nfive.eval a) 1
    let Npar_v := max (Npar.eval a) 1
    let Npin_v := max (Npin.eval a) 1
    let NSj_v := max (NSj.eval a) 1
    let Nres_v := max (Nres.eval a) 1
    let Npin' : ℝ := max Npin_v Np_v
    let C_D : ℝ := 40 * √a * (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v +
        3 * a * NSj_v * Npar_v + 2 * NSj_v * (1 + Np_v) + NSj_v)
    let C_h : ℝ := 4 * Npar_v * (1 + CM * a) * (a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_v))
    let Dmax : ℕ := 4 * max Npin.deg Np.deg + Nfive.deg + Npar.deg + NSj.deg + Nres.deg + 8
    let B0 : ℝ := 1 + max (Npin.eval 1) (Np.eval 1) + Nfive.eval 1 + Npar.eval 1 +
        NSj.eval 1 + Nres.eval 1 + Cpar + CM
    have hB0_pos : 0 < B0 := by
      have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
      have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
      linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]
    let K_coef : ℝ := 100000 * B0 ^ 8
    have hK_pos : 0 < K_coef := by positivity
    let N : PosPoly := polyDom K_coef hK_pos Dmax
    ((3 + Cpar * a) * Npin_v * a * (C_D + 2 * NSj_v * (1 + Np_v)) +
      Nres_v * (C_h * NSj_v + C_D + 2 * NSj_v * (1 + Np_v)) +
      Npin_v * a * NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v))) ≤ N.eval a := by
  intro Np_v Nfive_v Npar_v Npin_v NSj_v Nres_v Npin' C_D C_h Dmax B0 hB0_pos K_coef hK_pos N
  -- Replace all large `let`-bound expressions by opaque variables to prevent `whnf` blowup
  suffices h : ∀ (Np_o Nfive_o Npar_o Npin_o NSj_o Nres_o Npin'_o C_Do C_ho B0_o K_o : ℝ)
      (dp_o dD_o Dmax_o : ℕ),
      0 < Np_o → 1 ≤ Nfive_o → 1 ≤ Npar_o → 1 ≤ Npin_o → 1 ≤ NSj_o → 1 ≤ Nres_o →
      Npin'_o = max Npin_o Np_o →
      C_Do = 40 * √a * (1 + 2 * Npin'_o * (3 * Npin'_o + 40 * Npin'_o ^ 2) * Nfive_o +
        3 * a * NSj_o * Npar_o + 2 * NSj_o * (1 + Np_o) + NSj_o) →
      C_ho = 4 * Npar_o * (1 + CM * a) * (a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_o)) →
      1 ≤ B0_o → K_o = 100000 * B0_o ^ 8 →
      dp_o = max Npin.deg Np.deg →
      dD_o = 3 * dp_o + Nfive.deg + Npar.deg + NSj.deg + 2 →
      Dmax_o = 4 * dp_o + Nfive.deg + Npar.deg + NSj.deg + Nres.deg + 8 →
      Np_o ≤ B0_o * a ^ dp_o → Npin_o ≤ B0_o * a ^ dp_o →
      Nfive_o ≤ B0_o * a ^ Nfive.deg → Npar_o ≤ B0_o * a ^ Npar.deg →
      NSj_o ≤ B0_o * a ^ NSj.deg → Nres_o ≤ B0_o * a ^ Nres.deg →
      Cpar ≤ B0_o → CM ≤ B0_o →
      ((3 + Cpar * a) * Npin_o * a * (C_Do + 2 * NSj_o * (1 + Np_o)) +
        Nres_o * (C_ho * NSj_o + C_Do + 2 * NSj_o * (1 + Np_o)) +
        Npin_o * a * NSj_o * ((2 * a + 6 + 2 * Cpar) * (Npar_o + Np_o))) ≤ K_o * a ^ Dmax_o by
    have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have hB1 : 1 ≤ B0 := by
      have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
      have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
      linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]
    have hsum_all := h Np_v Nfive_v Npar_v Npin_v NSj_v Nres_v Npin' C_D C_h B0 K_coef
      (max Npin.deg Np.deg) (3 * max Npin.deg Np.deg + Nfive.deg + Npar.deg + NSj.deg + 2) Dmax
      (Np.eval_pos ha0.le) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _) rfl rfl rfl hB1 rfl rfl rfl rfl
      ((PosPoly.eval_le_eval_one_mul_pow Np ha1).trans (mul_le_mul (by
        have := Npin.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
        have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
        linarith [le_max_right (Npin.eval 1) (Np.eval 1), hCpar, hCM15])
        (pow_le_pow_right₀ ha1 (le_max_right _ _)) (by positivity) hB0_pos.le))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow Npin ha1).trans (mul_le_mul (by
        have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
        have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15])
        (pow_le_pow_right₀ ha1 (le_max_left _ _)) (by positivity) hB0_pos.le))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow Nfive ha1).trans (mul_le_mul_of_nonneg_right (by
        have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one
        have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]) (by positivity)))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow Npar ha1).trans (mul_le_mul_of_nonneg_right (by
        have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
        have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]) (by positivity)))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow NSj ha1).trans (mul_le_mul_of_nonneg_right (by
        have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
        have := Npar.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]) (by positivity)))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (max_le ((PosPoly.eval_le_eval_one_mul_pow Nres ha1).trans (mul_le_mul_of_nonneg_right (by
        have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
        have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one
        linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]) (by positivity)))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)))
      (by have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
          have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
          linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCM15])
      (by have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
          have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
          linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar])
    exact hsum_all.trans (polyDom_eval_ge hK_pos Dmax ha1)
  intro Np_v Nfive_v Npar_v Npin_v NSj_v Nres_v Npin' C_D C_h B0 K_coef dp dD Dmax
    hNp_pos hNfive_1 hNpar_1 hNpin_1 hNSj_1 hNres_1 hNpin'_eq hCD_eq hCh_eq hB1 hK_eq hdp_eq hdD_eq hDmax_eq
    hNp_le hNpin_le hNfive_le hNpar_le hNSj_le hNres_le hCpar_le hCM_le
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hB0_pos : 0 < B0 := lt_of_lt_of_le zero_lt_one hB1
  have hNpin'_ge1 : 1 ≤ Npin' := by rw [hNpin'_eq]; exact le_trans hNpin_1 (le_max_left _ _)
  have hNpin'_le : Npin' ≤ B0 * a ^ dp := by rw [hNpin'_eq]; exact max_le hNpin_le hNp_le
  have hsqa : √a ≤ a := by
    calc √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
      _ = a := Real.sqrt_sq ha0.le
  have ha14 : a ^ (1 / 4 : ℝ) ≤ a :=
    (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)).trans_eq (Real.rpow_one a)
  have hdom_mon : ∀ {k d : ℕ}, k ≤ 8 → d ≤ Dmax → B0 ^ k * a ^ d ≤ B0 ^ 8 * a ^ Dmax := fun hk hd =>
    mul_le_mul (pow_le_pow_right₀ hB1 hk) (pow_le_pow_right₀ ha1 hd) (by positivity) (by positivity)
  have hCD_le : C_D ≤ 4000 * B0 ^ 4 * a ^ dD := by
    have h1_le : (1 : ℝ) ≤ B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (one_le_pow₀ ha1)
    have h2_le : 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v ≤
        86 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by
      have hbr : 3 * Npin' + 40 * Npin' ^ 2 ≤ 43 * Npin' ^ 2 := by nlinarith only [hNpin'_ge1]
      have hcu : Npin' ^ 3 ≤ B0 ^ 3 * a ^ (3 * dp) := by
        calc Npin' ^ 3 ≤ (B0 * a ^ dp) ^ 3 := pow_le_pow_left₀ (by linarith only [hNpin'_ge1]) hNpin'_le 3
          _ = B0 ^ 3 * a ^ (3 * dp) := by rw [mul_pow, ← pow_mul, mul_comm dp 3]
      have hpr := mul_le_mul hcu hNfive_le (by linarith only [hNfive_1]) (by positivity)
      have ha_pow : a ^ (3 * dp) * a ^ Nfive.deg ≤ a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by omega)
      calc 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v
          ≤ 2 * Npin' * (43 * Npin' ^ 2) * Nfive_v := by
            have := mul_le_mul_of_nonneg_left hbr (show 0 ≤ 2 * Npin' by linarith only [hNpin'_ge1])
            exact mul_le_mul_of_nonneg_right this (by linarith only [hNfive_1])
        _ = 86 * (Npin' ^ 3 * Nfive_v) := by ring
        _ ≤ 86 * (B0 ^ 3 * a ^ (3 * dp) * (B0 * a ^ Nfive.deg)) := mul_le_mul_of_nonneg_left hpr (by norm_num)
        _ = 86 * B0 ^ 4 * (a ^ (3 * dp) * a ^ Nfive.deg) := by ring
        _ ≤ 86 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) :=
            mul_le_mul_of_nonneg_left ha_pow (by positivity)
    have h3_le : 3 * a * NSj_v * Npar_v ≤ 3 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by
      have hm := mul_le_mul hNSj_le hNpar_le (by linarith only [hNpar_1]) (by positivity)
      have hB24 : B0 ^ 2 ≤ B0 ^ 4 := pow_le_pow_right₀ hB1 (by omega)
      have ha_pow : a * (a ^ NSj.deg * a ^ Npar.deg) ≤ a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by
        rw [← pow_add, ← pow_succ']; exact pow_le_pow_right₀ ha1 (by omega)
      calc 3 * a * NSj_v * Npar_v = 3 * a * (NSj_v * Npar_v) := by ring
        _ ≤ 3 * a * (B0 * a ^ NSj.deg * (B0 * a ^ Npar.deg)) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 3 * B0 ^ 2 * (a * (a ^ NSj.deg * a ^ Npar.deg)) := by ring
        _ ≤ 3 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB24 (by norm_num)) ha_pow (by positivity) (by positivity)
    have h4_le : 2 * NSj_v * (1 + Np_v) + NSj_v ≤ 5 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by
      have h1Np : 1 + Np_v ≤ 2 * B0 * a ^ dp := by
        have h1 : (1 : ℝ) ≤ B0 * a ^ dp := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)
        linarith only [h1, hNp_le]
      have hm := mul_le_mul hNSj_le h1Np (by linarith only [hNp_pos]) (by positivity)
      have hB24 : B0 ^ 2 ≤ B0 ^ 4 := pow_le_pow_right₀ hB1 (by omega)
      have hB14 : B0 ≤ B0 ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ 4)
      have ha_p1 : a ^ NSj.deg * a ^ dp ≤ a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by omega)
      have ha_p2 : a ^ NSj.deg ≤ a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) :=
        pow_le_pow_right₀ ha1 (by omega)
      have hA : 2 * NSj_v * (1 + Np_v) ≤ 4 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by
        calc 2 * NSj_v * (1 + Np_v) = 2 * (NSj_v * (1 + Np_v)) := by ring
          _ ≤ 2 * (B0 * a ^ NSj.deg * (2 * B0 * a ^ dp)) := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = 4 * B0 ^ 2 * (a ^ NSj.deg * a ^ dp) := by ring
          _ ≤ 4 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hB24 (by norm_num)) ha_p1 (by positivity) (by positivity)
      have hB : NSj_v ≤ B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) :=
        hNSj_le.trans (mul_le_mul hB14 ha_p2 (by positivity) (by positivity))
      linarith only [hA, hB]
    have hsum : 1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v +
        3 * a * NSj_v * Npar_v + 2 * NSj_v * (1 + Np_v) + NSj_v ≤
        100 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by
      have hnn : 0 ≤ B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1) := by positivity
      linarith only [h1_le, h2_le, h3_le, h4_le, hnn]
    have hbr_nn : 0 ≤ 1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v +
        3 * a * NSj_v * Npar_v + 2 * NSj_v * (1 + Np_v) + NSj_v := by
      have : 0 < Npin' := by linarith only [hNpin'_ge1]
      have : 0 < Nfive_v := by linarith only [hNfive_1]
      have : 0 < Npar_v := by linarith only [hNpar_1]
      have : 0 < NSj_v := by linarith only [hNSj_1]
      positivity
    rw [hCD_eq, hdD_eq]
    calc 40 * √a * (1 + 2 * Npin' * (3 * Npin' + 40 * Npin' ^ 2) * Nfive_v +
            3 * a * NSj_v * Npar_v + 2 * NSj_v * (1 + Np_v) + NSj_v)
        ≤ 40 * a * (100 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqa (by norm_num)) hsum hbr_nn (by positivity)
      _ = 4000 * B0 ^ 4 * (a * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 1)) := by ring
      _ = 4000 * B0 ^ 4 * a ^ (3 * dp + Nfive.deg + Npar.deg + NSj.deg + 2) := by rw [← pow_succ']
  have h2NSj_le : 2 * NSj_v * (1 + Np_v) ≤ 4 * B0 ^ 4 * a ^ dD := by
    have h1Np : 1 + Np_v ≤ 2 * B0 * a ^ dp := by
      have h1 : (1 : ℝ) ≤ B0 * a ^ dp := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ ha1)
      linarith only [h1, hNp_le]
    have hm := mul_le_mul hNSj_le h1Np (by linarith only [hNp_pos]) (by positivity)
    have hB24 : B0 ^ 2 ≤ B0 ^ 4 := pow_le_pow_right₀ hB1 (by omega)
    have ha_p : a ^ NSj.deg * a ^ dp ≤ a ^ dD := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by omega)
    calc 2 * NSj_v * (1 + Np_v) = 2 * (NSj_v * (1 + Np_v)) := by ring
      _ ≤ 2 * (B0 * a ^ NSj.deg * (2 * B0 * a ^ dp)) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 4 * B0 ^ 2 * (a ^ NSj.deg * a ^ dp) := by ring
      _ ≤ 4 * B0 ^ 4 * a ^ dD := mul_le_mul (mul_le_mul_of_nonneg_left hB24 (by norm_num)) ha_p (by positivity) (by positivity)
  have hCh_le : C_h ≤ 56 * B0 ^ 4 * a ^ (Npar.deg + dp + 2) := by
    have h1CM : 1 + CM * a ≤ 2 * B0 * a := by
      have h1 : (1 : ℝ) ≤ B0 * a := one_le_mul_of_one_le_of_one_le hB1 ha1
      have h2 : CM * a ≤ B0 * a := mul_le_mul_of_nonneg_right hCM_le ha0.le
      linarith only [h1, h2]
    have hsq_rad : √(CM * a * Np_v) ≤ B0 * a ^ (dp + 1) := by
      have h1 : CM * a * Np_v ≤ (B0 * a ^ (dp + 1)) ^ 2 := by
        have hB12 : CM * B0 ≤ B0 ^ 2 := by nlinarith only [hCM_le, hB0_pos]
        have ha_p : a * a ^ dp ≤ a ^ (2 * (dp + 1)) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ ha1 (by omega)
        calc CM * a * Np_v ≤ CM * a * (B0 * a ^ dp) := mul_le_mul_of_nonneg_left hNp_le (by positivity)
          _ = (CM * B0) * (a * a ^ dp) := by ring
          _ ≤ B0 ^ 2 * a ^ (2 * (dp + 1)) := mul_le_mul hB12 ha_p (by positivity) (sq_nonneg _)
          _ = (B0 * a ^ (dp + 1)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (dp + 1) 2]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hbr : a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_v) ≤ 7 * B0 * a ^ (dp + 1) := by
      have h1 : a ≤ B0 * a ^ (dp + 1) := by
        have ha_p : a ≤ a ^ (dp + 1) := by simpa only [pow_one] using pow_le_pow_right₀ ha1 (by omega : 1 ≤ dp + 1)
        exact ha_p.trans (le_mul_of_one_le_left (by positivity) hB1)
      linarith only [ha14, h1, hsq_rad]
    have h1 := mul_le_mul (mul_le_mul hNpar_le h1CM (by positivity) (by positivity)) hbr (by positivity) (by positivity)
    have hB34 : B0 ^ 3 ≤ B0 ^ 4 := pow_le_pow_right₀ hB1 (by omega)
    rw [hCh_eq]
    calc 4 * Npar_v * (1 + CM * a) * (a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_v))
        = 4 * (Npar_v * (1 + CM * a) * (a ^ (1 / 4 : ℝ) + 6 * √(CM * a * Np_v))) := by ring
      _ ≤ 4 * (B0 * a ^ Npar.deg * (2 * B0 * a) * (7 * B0 * a ^ (dp + 1))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 56 * B0 ^ 3 * (a ^ Npar.deg * a * a ^ (dp + 1)) := by ring
      _ = 56 * B0 ^ 3 * a ^ (Npar.deg + dp + 2) := by
          rw [← pow_succ, ← pow_add]; congr 2; omega
      _ ≤ 56 * B0 ^ 4 * a ^ (Npar.deg + dp + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB34 (by norm_num)) (by positivity)
  have hCD_nn : 0 ≤ C_D := by
    rw [hCD_eq]
    have : 0 < Npin' := by linarith only [hNpin'_ge1]
    have : 0 < Nfive_v := by linarith only [hNfive_1]
    have : 0 < Npar_v := by linarith only [hNpar_1]
    have : 0 < NSj_v := by linarith only [hNSj_1]
    positivity
  have hCh_nn : 0 ≤ C_h := by
    rw [hCh_eq]
    have : 0 < Npar_v := by linarith only [hNpar_1]
    positivity
  have hT1 : (3 + Cpar * a) * Npin_v * a * (C_D + 2 * NSj_v * (1 + Np_v)) ≤ 20000 * B0 ^ 8 * a ^ Dmax := by
    have h3C : 3 + Cpar * a ≤ 4 * B0 * a := by
      have h1 : (1 : ℝ) ≤ B0 * a := one_le_mul_of_one_le_of_one_le hB1 ha1
      have h2 : Cpar * a ≤ B0 * a := mul_le_mul_of_nonneg_right hCpar_le ha0.le
      linarith only [h1, h2]
    have hsum : C_D + 2 * NSj_v * (1 + Np_v) ≤ 4004 * B0 ^ 4 * a ^ dD := by linarith only [hCD_le, h2NSj_le]
    have hm1 := mul_le_mul h3C hNpin_le (by linarith only [hNpin_1]) (by positivity)
    have hm2 := mul_le_mul (mul_le_mul_of_nonneg_right hm1 ha0.le) hsum (by
      have : 0 < NSj_v := by linarith only [hNSj_1]
      positivity) (by positivity)
    have hmon := hdom_mon (k := 6) (d := dp + dD + 2) (by omega) (by omega)
    calc (3 + Cpar * a) * Npin_v * a * (C_D + 2 * NSj_v * (1 + Np_v))
        ≤ 4 * B0 * a * (B0 * a ^ dp) * a * (4004 * B0 ^ 4 * a ^ dD) := hm2
      _ = 16016 * (B0 ^ 6 * (a ^ dp * a ^ dD * a ^ 2)) := by ring
      _ = 16016 * (B0 ^ 6 * a ^ (dp + dD + 2)) := by rw [← pow_add, ← pow_add]
      _ ≤ 16016 * (B0 ^ 8 * a ^ Dmax) := mul_le_mul_of_nonneg_left hmon (by norm_num)
      _ ≤ 20000 * B0 ^ 8 * a ^ Dmax := by
          have : 0 ≤ B0 ^ 8 * a ^ Dmax := by positivity
          linarith only [this]
  have hT2 : Nres_v * (C_h * NSj_v + C_D + 2 * NSj_v * (1 + Np_v)) ≤ 20000 * B0 ^ 8 * a ^ Dmax := by
    have hChS : C_h * NSj_v ≤ 56 * B0 ^ 5 * a ^ (Npar.deg + dp + NSj.deg + 2) := by
      have hm := mul_le_mul hCh_le hNSj_le (by linarith only [hNSj_1]) (by positivity)
      calc C_h * NSj_v ≤ 56 * B0 ^ 4 * a ^ (Npar.deg + dp + 2) * (B0 * a ^ NSj.deg) := hm
        _ = 56 * B0 ^ 5 * (a ^ (Npar.deg + dp + 2) * a ^ NSj.deg) := by ring
        _ = 56 * B0 ^ 5 * a ^ (Npar.deg + dp + NSj.deg + 2) := by rw [← pow_add]; congr 2; omega
    have hbr : C_h * NSj_v + C_D + 2 * NSj_v * (1 + Np_v) ≤ 5000 * B0 ^ 5 * a ^ dD := by
      have hB45 : B0 ^ 4 ≤ B0 ^ 5 := pow_le_pow_right₀ hB1 (by omega)
      have ha_p : a ^ (Npar.deg + dp + NSj.deg + 2) ≤ a ^ dD := pow_le_pow_right₀ ha1 (by omega)
      have hA : C_h * NSj_v ≤ 56 * B0 ^ 5 * a ^ dD := hChS.trans (mul_le_mul_of_nonneg_left ha_p (by positivity))
      have hB : C_D + 2 * NSj_v * (1 + Np_v) ≤ 4004 * B0 ^ 5 * a ^ dD :=
        (by linarith only [hCD_le, h2NSj_le] : C_D + 2 * NSj_v * (1 + Np_v) ≤ 4004 * B0 ^ 4 * a ^ dD).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB45 (by norm_num)) (by positivity))
      have hnn : 0 ≤ B0 ^ 5 * a ^ dD := by positivity
      linarith only [hA, hB, hnn]
    have hm := mul_le_mul hNres_le hbr (by
      have : 0 < NSj_v := by linarith only [hNSj_1]
      positivity) (by positivity)
    have hmon := hdom_mon (k := 6) (d := Nres.deg + dD) (by omega) (by omega)
    calc Nres_v * (C_h * NSj_v + C_D + 2 * NSj_v * (1 + Np_v))
        ≤ B0 * a ^ Nres.deg * (5000 * B0 ^ 5 * a ^ dD) := hm
      _ = 5000 * (B0 ^ 6 * (a ^ Nres.deg * a ^ dD)) := by ring
      _ = 5000 * (B0 ^ 6 * a ^ (Nres.deg + dD)) := by rw [← pow_add]
      _ ≤ 5000 * (B0 ^ 8 * a ^ Dmax) := mul_le_mul_of_nonneg_left hmon (by norm_num)
      _ ≤ 20000 * B0 ^ 8 * a ^ Dmax := by
          have : 0 ≤ B0 ^ 8 * a ^ Dmax := by positivity
          linarith only [this]
  have hT3 : Npin_v * a * NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v)) ≤ 20000 * B0 ^ 8 * a ^ Dmax := by
    have h1 : 2 * a + 6 + 2 * Cpar ≤ 10 * B0 * a := by
      have h1' : (1 : ℝ) ≤ B0 * a := one_le_mul_of_one_le_of_one_le hB1 ha1
      have h2' : a ≤ B0 * a := le_mul_of_one_le_left ha0.le hB1
      have h3' : Cpar ≤ B0 * a := hCpar_le.trans (le_mul_of_one_le_right hB0_pos.le ha1)
      linarith only [h1', h2', h3']
    have h2 : Npar_v + Np_v ≤ 2 * B0 * a ^ (Npar.deg + dp) := by
      have hA : Npar_v ≤ B0 * a ^ (Npar.deg + dp) :=
        hNpar_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by omega)) hB0_pos.le)
      have hB : Np_v ≤ B0 * a ^ (Npar.deg + dp) :=
        hNp_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by omega)) hB0_pos.le)
      linarith only [hA, hB]
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_right hNpin_le ha0.le) hNSj_le (by linarith only [hNSj_1]) (by positivity)
    have hm2 := mul_le_mul h1 h2 (by linarith only [hNpar_1, hNp_pos]) (by positivity)
    have hm := mul_le_mul hm1 hm2 (by
      have : 0 < Npar_v := by linarith only [hNpar_1]
      positivity) (by positivity)
    have hmon := hdom_mon (k := 4) (d := 2 * dp + NSj.deg + Npar.deg + 2) (by omega) (by omega)
    calc Npin_v * a * NSj_v * ((2 * a + 6 + 2 * Cpar) * (Npar_v + Np_v))
        ≤ B0 * a ^ dp * a * (B0 * a ^ NSj.deg) * (10 * B0 * a * (2 * B0 * a ^ (Npar.deg + dp))) := hm
      _ = 20 * (B0 ^ 4 * (a ^ dp * a ^ NSj.deg * a ^ (Npar.deg + dp) * a ^ 2)) := by ring
      _ = 20 * (B0 ^ 4 * a ^ (2 * dp + NSj.deg + Npar.deg + 2)) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 3; omega
      _ ≤ 20 * (B0 ^ 8 * a ^ Dmax) := mul_le_mul_of_nonneg_left hmon (by norm_num)
      _ ≤ 20000 * B0 ^ 8 * a ^ Dmax := by
          have : 0 ≤ B0 ^ 8 * a ^ Dmax := by positivity
          linarith only [this]
  have hnn : 0 ≤ B0 ^ 8 * a ^ Dmax := by positivity
  rw [hK_eq]; linarith only [hT1, hT2, hT3, hnn]

set_option maxHeartbeats 800000 in
private lemma uc8_E3frame_of_core {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    (hspec : fimiv7_spectral_statement' PF)
    (hres : ∀ C, fimiv7_residues_statement' PF C)
    (hfive : Need.frozenallv4_five PF)
    (hkern : Need.frozenallv4_kernel PF)
    (hfk : ∀ C, Need.artificialv4_fullkernel PF C)
    (hfast : Need.fasttransferv4_contour PF)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1)
    (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ)
    (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget) :
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData), C.H ≤ Htarget → Kstar ≤ C.Kin →
        ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            QualHypQ' D →
            ∀ j ∈ frameModes, QualHypQ S j →
              ∀ (Ru Rv : ℝ → ℝ),
                Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
                (∀ (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (α ϖ₀ : ℝ),
                  let gpu : ℝ → ℝ := fun x => Ru x - α * S.phiU j x -
                    ϖ₀ * ((S.eig j - 2 * a) * refFaU ν β x - 2 * refMu ν β * refF0U ν β x)
                  let gpv : ℝ → ℝ := fun x => Rv x - α * S.phiV j x -
                    ϖ₀ * ((S.eig j - 2 * a) * refFaV ν β x)
                  (∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gpu x| + |gpv x| ≤ Cg * (1 + x) ^ kg) →
                  (S.eig j : ℂ) • (Y : H2Space a) - D.linOp Y =
                    (R10.toLpOU a (fun x => (gpu x : ℂ)), R10.toLpOU a (fun x => (gpv x : ℂ))) →
                  ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
                    ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
                    ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ ≤
                      CY * (1 + x) ^ kY) →
                IsPrepFinite P C.Jsp C.Kin Ru Rv →
                let RX : H2Space a :=
                  (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
                S.projCentral RX = 0 →
                let nPhi := S.augYNormWithDeriv C.M (S.PhiAug j)
                  (((S.eig j * S.kMode j : ℝ) : ℂ))
                nPhi * |modeLdotSjR PF β hβ j Ru Rv| ≤
                  N.eval a * frameVarpi ν β (S.eig j) Np *
                    (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
                      prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  obtain ⟨Kpin, hKpin_pos, hpin_K⟩ := uc8_pinned_of PF hfive hν23 hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  let Kstar : ℝ := max Kpin (max 15 (20 / cf + 2))
  refine ⟨Kstar, lt_of_lt_of_le hKpin_pos (le_max_left _ _), fun C hCH hCKin => ?_⟩
  have hCKin_pin : Kpin ≤ C.Kin := le_trans (le_max_left _ _) hCKin
  have hCM15 : 15 ≤ C.M := by have := C.hM_gt_Kin; have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCKin; linarith
  have hM_cf : 20 / cf + 2 ≤ C.M := by have := C.hM_gt_Kin; have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hCKin; linarith
  have hCM10 : 10 ≤ C.M := by linarith only [hCM15]
  obtain ⟨Npin, βpin, _, hpin_all⟩ := hpin_K C hCH hCKin_pin
  obtain ⟨NSj, βSj, _, hSj_all⟩ := uc8_Sj_of PF C hspec hfive hkern (hfk C) hν23 hν1
  obtain ⟨Nres, βres, _, hres_all⟩ := hres C
  obtain ⟨βspec, _, hspec_all⟩ := hspec
  obtain ⟨_, _, Nfive, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨_, Cpar, Npar, βfast, _, hCpar, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βcold, _, hcold_all⟩ := cold_E_f_bound_M hν12 hν1 (by linarith only [hCM15])
  obtain ⟨βhot, _, hhot_all⟩ := hot_f_sqrtE_bound hν12 hν1
  obtain ⟨β0, hβ0_min, hβ0⟩ := uc8_E3frame_thresholds (βmin := βmin) C hν23 hν1
    Np Npar Cf cf ηh βfive βfast βreg βsc (max βpin βspec) βSj βres βcold βhot hCf hcf
    (fun β hβ => let h := hreg_all β hβ; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
    (fun β hβ => let h := hsc_all β hβ; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
  let Dmax : ℕ := 4 * max Npin.deg Np.deg + Nfive.deg + Npar.deg + NSj.deg + Nres.deg + 8
  let B0 : ℝ := 1 + max (Npin.eval 1) (Np.eval 1) + Nfive.eval 1 + Npar.eval 1 +
      NSj.eval 1 + Nres.eval 1 + Cpar + C.M
  have hB0_pos : 0 < B0 := by
    have := Npin.eval_pos zero_le_one; have := Np.eval_pos zero_le_one; have := Nfive.eval_pos zero_le_one
    have := Npar.eval_pos zero_le_one; have := NSj.eval_pos zero_le_one; have := Nres.eval_pos zero_le_one
    linarith [le_max_left (Npin.eval 1) (Np.eval 1), hCpar, hCM15]
  let K_coef : ℝ := 100000 * B0 ^ 8
  have hK_pos : 0 < K_coef := by positivity
  let N : PosPoly := polyDom K_coef hK_pos Dmax
  refine ⟨N, β0, hβ0_min, fun β hβ hβs hH hQ' j hj hQ Ru Rv hRu hRv pRu pRv hQ_inst hRprep hcent => ?_⟩
  obtain ⟨hβfive, hβfast, hβreg, hβsc, hβpin_spec, hβSj, hβres, hβcold, hβhot,
    hlogP10, hCfK, hηh_logP, hCf_P14, hexp_min, h4M, haM_half, h4Npar, hH2_sm,
    hcut7K, hCK_c0, hcold_P, hhot_P, hNp_P1, h4K⟩ := hβ0 β hβs
  let a := refA ν β; let P := refP ν β; let μ := refMu ν β; let D := PF.coupled β hβ; let S := PF.five β hβ
  have hfive_b := hfive_all β hβ hβfive
  have hfast_b := hfast_all β hβ hβfast
  have hpin_b := hpin_all β hβ (le_trans (le_max_left _ _) hβpin_spec) hH j hj hQ
  have hspec_b := hspec_all β hβ (le_trans (le_max_right _ _) hβpin_spec)
  have hSj_b := hSj_all β hβ hβSj j hj
  obtain ⟨ha5, hP8, _, hP_ea, _, hlogP_a, hμ0, _, hEf_pos, hfc, hf'c, _, hw'c, hEc, hprofE_c, hprofF_c, hhot_reg⟩ :=
    hreg_all β hβreg
  have hsc_b := hsc_all β hβsc
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hμ1 : μ ≤ 1 := by
    have h3 : μ * P ^ (1 / ν) ≤ 1024 * a ^ 3 := hsc_b.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h5 : P ≤ P ^ (1 / ν) := by
      conv_lhs => rw [← Real.rpow_one P]
      exact Real.rpow_le_rpow_of_exponent_le hP1
        (by rw [one_div]; exact (one_le_inv₀ (by linarith only [hν23])).mpr hν1.le)
    have h8 : Real.exp (a / 2) ≤ P := hsc_b.2.2.2.2.2.2.2.1
    have h9 : (a / 2) ^ 5 / 120 ≤ Real.exp (a / 2) := by
      have := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 5
      simpa [Nat.factorial] using this
    have h10 : 1024 * a ^ 3 ≤ (a / 2) ^ 5 / 120 := by
      have h11 : 1024 * 3840 ≤ a ^ 2 := by nlinarith only [ha5]
      have h12 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ a ^ 3 by positivity)
      linarith only [h12, show (a / 2) ^ 5 / 120 = a ^ 3 * a ^ 2 / 3840 by ring]
    have hPν : 0 < P ^ (1 / ν) := Real.rpow_pos_of_pos hP0 _
    nlinarith only [h3, h5, h8, h9, h10, hPν]
  obtain ⟨a', ha'd, ha'_lo, ha'_hi, -⟩ := hsc_b.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hadot_bd : |refDot (refA ν) β| ≤ 3 := by
    unfold refDot; rw [ha'd.deriv, abs_le]; constructor <;> linarith only [ha'_lo, ha'_hi]
  have hcut7_le_K : cutPoint 7 P ≤ cutPoint C.K P := by
    unfold cutPoint
    have h1 : 7 * Real.log P - innerC0 ≤ C.K * Real.log P - innerC0 := by linarith only [hcut7K]
    linarith only [div_le_div_of_nonneg_right h1 hP0.le]
  have hcut1_le_K : 1 ≤ cutPoint C.K P := by
    unfold cutPoint; linarith only [div_nonneg hCK_c0 hP0.le]
  have hηh_CK : ηh ≤ C.K * Real.log P := by
    have hCK1 : 1 ≤ C.K := by
      have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; have := C.hK_ge_out
      linarith [abs_nonneg innerC0]
    exact (le_abs_self ηh).trans (hηh_logP.trans (by nlinarith only [hCK1, hlogP10]))
  have hCf_hot : Cf * Real.exp (-(cf * (C.K * Real.log P - ηh))) ≤ 1 := by
    have hCK_ge_M : C.M ≤ C.K := by have := C.hK_ge_M; linarith [abs_nonneg innerC0, hCM10]
    have hcfK : 20 ≤ cf * C.K := by
      have h1 : 20 / cf ≤ C.K := by linarith only [hM_cf, hCK_ge_M]
      have h2 := mul_le_mul_of_nonneg_left h1 hcf.le
      rwa [show cf * (20 / cf) = 20 by field_simp [hcf.ne']] at h2
    have hexp_split : Real.exp (-(cf * (C.K * Real.log P - ηh))) ≤ Real.exp (cf * |ηh|) * P ^ (-20 : ℝ) := by
      rw [Real.rpow_def_of_pos hP0, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := le_abs_self ηh
      have h2 : 20 * Real.log P ≤ cf * C.K * Real.log P :=
        mul_le_mul_of_nonneg_right hcfK (by linarith only [hlogP10])
      nlinarith only [h1, h2, hcf]
    have hCf_le : Cf * Real.exp (cf * |ηh|) ≤ P ^ (1 / 4 : ℝ) := by
      have : 0 ≤ Cf * Real.exp (cf * |ηh|) := by positivity
      linarith only [hCf_P14, this]
    calc Cf * Real.exp (-(cf * (C.K * Real.log P - ηh)))
        ≤ Cf * (Real.exp (cf * |ηh|) * P ^ (-20 : ℝ)) := mul_le_mul_of_nonneg_left hexp_split hCf.le
      _ = (Cf * Real.exp (cf * |ηh|)) * P ^ (-20 : ℝ) := by ring
      _ ≤ P ^ (1 / 4 : ℝ) * P ^ (-20 : ℝ) := mul_le_mul_of_nonneg_right hCf_le (Real.rpow_nonneg hP0.le _)
      _ = P ^ ((1 / 4 : ℝ) + -20) := by rw [← Real.rpow_add hP0]
      _ ≤ P ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = 1 := Real.rpow_zero P
  have ⟨hE_glob, hEf_glob⟩ := profile_E_Ef_global hν12 hν1 ha5 hP8 hCf hcf hH hEf_pos
    (fun x hx => (hhot_reg x hx).2.2) hCfK hH2_sm hcut7_le_K hcut1_le_K hηh_CK hCf_hot
    (Real.exp_le_one_iff.mpr (by nlinarith only [hcf, hP0]))
  have hcutM_lo : 1 / 2 ≤ cutPoint (-C.M) P := (hcold_all β hβcold).1
  have hcutMp_2 : cutPoint C.M P ≤ 2 := by
    unfold cutPoint
    have h1 : C.M * Real.log P - innerC0 ≤ P / 4 := by
      have := neg_le_abs innerC0; linarith only [h4M, this]
    have h2 : (C.M * Real.log P - innerC0) / P ≤ 1 / 4 := (div_le_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hcut7_2 : cutPoint 7 P ≤ 2 := (cutPoint_mono hP1 (by linarith only [hCM10])).trans hcutMp_2
  have hE_hot2 : ∀ x ≥ 2, profEvalE ν β x ≤ 6 * P ^ 2 / x ^ 2 := fun x hx => (hhot_reg x (hcut7_2.trans hx)).2.2
  have hcold_E : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-C.M) P), profEvalE ν β x ≤ P ^ (-12 : ℝ) ∧ profF ν β x ≤ 2 * P := by
    intro x hx
    obtain ⟨hE1, hf1⟩ := (hcold_all β hβcold).2.2 x hx
    refine ⟨?_, hf1⟩
    have h1 : 2 * Real.exp (14 - innerC0) * P ^ (2 - C.M) ≤ P ^ (1 : ℝ) * P ^ (2 - C.M) := by
      rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hcold_P (Real.rpow_nonneg hP0.le _)
    have h2 : P ^ (1 : ℝ) * P ^ (2 - C.M) = P ^ (3 - C.M) := by
      rw [← Real.rpow_add hP0]; congr 1; ring
    have h3 : P ^ (3 - C.M) ≤ P ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hCM15])
    exact hE1.trans (h1.trans (h2 ▸ h3))
  have hhot_sqrtEf : ∀ x ≥ 2, √(profEvalE ν β x) * profF ν β x ≤ P ^ (-6 : ℝ) := fun x hx =>
    (hhot_all β hβhot x hx).trans hhot_P
  -- Unpack `hfast_b`
  obtain ⟨_, ⟨hμdot_bd, hEdot_m, hEfdot_m, hEdot_glob, hEdot_strip_all, hEdot_cold_all, hEdot_hot_all⟩,
    ⟨hphi_sm_all, hFaU_sm, hFaV_sm, hF0U_sm, hpsi_real_all, _, hLdotFa_all, hFdot_norm⟩,
    ⟨_, hFaF0_wx2, hF0_poly, hLFa⟩⟩ := hfast_b
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [unstableModes]
  have hlam_lo : (9 / 10) * a ≤ S.eig j := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hfive_b.2.2.2.2.2.2.1
    · linarith only [hfive_b.2.2.2.2.2.2.2.2.1, ha0]
  have hlam_hi : S.eig j ≤ (22 / 10) * a := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · linarith only [hfive_b.2.2.2.2.2.2.2.1, ha0]
    · exact hfive_b.2.2.2.2.2.2.2.2.2.1
  have hriesz_j : ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ ≤ max (Nfive.eval a) 1 := by
    have hsum := hfive_b.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact (by linarith only [hsum, norm_nonneg (rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)),
        norm_nonneg (rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)),
        norm_nonneg (rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))] : _ ≤ Nfive.eval a).trans (le_max_left _ _)
    · exact (by linarith only [hsum, norm_nonneg (rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)),
        norm_nonneg (rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)),
        norm_nonneg (rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1))] : _ ≤ Nfive.eval a).trans (le_max_left _ _)
  have hPsiAug_zero : ∀ W : H2Space a, S.PsiAug j (W, 0) = S.psi j W := fun W => by
    rw [(hspec_b.2.2.2 j hj_unst).2.2.2.1 W 0, zero_mul, add_zero]
  have hres_burn : ∀ h : HSpace a,
      S.augYNormWithDeriv C.M (S.PsiAug j (R10.burnSource ν D.prof h, 0) • S.PhiAug j)
        ((S.eig j : ℂ) * S.PsiAug j (R10.burnSource ν D.prof h, 0) * (S.kMode j : ℂ)) ≤
        max (Nres.eval a) 1 * ‖h‖ := fun h => by
    have h0ae : ((0 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] fun _ => ((0 : ℝ) : ℂ) :=
      (Lp.coeFn_zero ℂ 2 (ouMeasure a)).mono fun _ h => by simpa only [Pi.zero_apply, Complex.ofReal_zero] using h
    have hr := ((hres_all β hβ hβres 0 (fun _ => 0) (fun _ => 0) h measurable_const measurable_const h0ae h0ae).1 j hj).2.1
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h))
  -- Lift `Npin, Npar, NSj` to `max (eval a) 1`
  have hNpar_le1 : Npar.eval a ≤ max (Npar.eval a) 1 := le_max_left _ _
  have hNpin_le1 : Npin.eval a ≤ max (Npin.eval a) 1 := le_max_left _ _
  have hNSj_le1 : NSj.eval a ≤ max (NSj.eval a) 1 := le_max_left _ _
  have hpin2_lo' : (max (Npin.eval a) 1)⁻¹ * √P * |S.pinCoeff j| ≤ x2Norm a (S.phiU j) (S.phiV j) := by
    have hinv : (max (Npin.eval a) 1)⁻¹ ≤ (Npin.eval a)⁻¹ :=
      inv_anti₀ (Npin.eval_pos ha0.le) hNpin_le1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)) (abs_nonneg _)).trans
      hpin_b.2.2.2.1
  have hpin2_hi' : x2Norm a (S.phiU j) (S.phiV j) ≤ max (Npin.eval a) 1 * √P * |S.pinCoeff j| :=
    hpin_b.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpin_le1 (Real.sqrt_nonneg _)) (abs_nonneg _))
  have hcutK_le_2 : cutPoint C.K P ≤ 2 := by
    unfold cutPoint
    have h1 : C.K * Real.log P - innerC0 ≤ P / 4 := by
      have := neg_le_abs innerC0; linarith only [h4K, this]
    have h2 : (C.K * Real.log P - innerC0) / P ≤ 1 / 4 := (div_le_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hhot_phi : ∀ x ≥ 2, |S.phiU j x| ≤ P ^ (1 - C.H) * |S.pinCoeff j| * (1 + x) ∧
      |S.phiV j x| ≤ max (Npin.eval a) 1 * frameVarpi ν β (S.eig j) Np * |S.pinCoeff j| * (1 + x) := fun x hx => by
    have hηZ : C.K * Real.log P ≤ etaCoord P x := by
      have h1 : cutPoint C.K P ≤ x := hcutK_le_2.trans hx
      unfold cutPoint at h1; unfold etaCoord
      have h2 : C.K * Real.log P - innerC0 ≤ (x - 1) * P := (div_le_iff₀ hP0).mp (by linarith only [h1])
      linarith only [h2]
    have hp := hpin_b.2.2.2.2.2.2.2.2.1 x (by linarith only [hx]) hηZ
    refine ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) hp.1,
      hp.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNpin_le1 (by unfold frameVarpi; positivity)) (abs_nonneg _)) (by linarith only [hx]))⟩
  have hnPhi_psi : S.augYNormWithDeriv C.M (S.PhiAug j) (((S.eig j * S.kMode j : ℝ) : ℂ)) * ‖S.psi j‖ ≤
      max (Npin.eval a) 1 * frameVarpi ν β (S.eig j) Np * a / √P :=
    hpin_b.2.2.2.2.2.2.2.2.2.2.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpin_le1 (by unfold frameVarpi; positivity)) ha0.le)
      (Real.sqrt_nonneg _))
  have h4Npar' : 4 * max (Npar.eval a) 1 ≤ P := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    exact max_le h4Npar (by linarith only [hP8])
  have hcore := uc8_E3frame_core PF C hβ hν23 hν1 ha5 hP8 hP_ea hlogP10 hlogP_a hμ0 hμ1 hCf hcf hCpar
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    hCM15 hM_cf hηh_logP hCf_P14 (le_trans hexp_min (min_le_left _ _)) haM_half h4Npar'
    hcutM_lo hcutMp_2 hNp_P1 hcold_E hhot_sqrtEf hH hfc hf'c hw'c hEc hprofE_c hprofF_c
    hEf_pos hE_glob hE_hot2 hEf_glob hadot_bd hμdot_bd hEdot_m hEfdot_m
    (fun x hx => (hEdot_glob x hx).trans (mul_le_mul_of_nonneg_right hNpar_le1 (sq_nonneg _)))
    (fun x hx hη => ⟨(hEdot_strip_all C.M (by linarith only [hCM15]) x hx hη).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 (by positivity)) (hEf_pos x hx).2.le),
      (hEdot_strip_all C.M (by linarith only [hCM15]) x hx hη).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 (by positivity)) (hEf_pos x hx).2.le)⟩)
    (fun x hx => ⟨(hEdot_cold_all C.M (by linarith only [hCM15]) x hx).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 hP0.le) (hEf_pos x hx.1).2.le),
      (hEdot_cold_all C.M (by linarith only [hCM15]) x hx).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 (sq_nonneg _)) (hEf_pos x hx.1).2.le)⟩)
    (fun x hx => ⟨(hEdot_hot_all x ((cutPoint_mono hP1 (by linarith only [hCM10])).trans hx)).1.trans
        (mul_le_mul_of_nonneg_right hNpar_le1 (hEf_pos x (by linarith only [hcutM_lo, cutPoint_mono hP1 (show -C.M ≤ C.M by linarith only [hCM10]), hx])).2.le),
      (hEdot_hot_all x ((cutPoint_mono hP1 (by linarith only [hCM10])).trans hx)).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNpar_le1 hP0.le) (by linarith only [hcutM_lo, cutPoint_mono hP1 (show -C.M ≤ C.M by linarith only [hCM10]), hx]))
          (hEf_pos x (by linarith only [hcutM_lo, cutPoint_mono hP1 (show -C.M ≤ C.M by linarith only [hCM10]), hx])).2.le)
          (hEf_pos x (by linarith only [hcutM_lo, cutPoint_mono hP1 (show -C.M ≤ C.M by linarith only [hCM10]), hx])).1.le)⟩)
    ⟨hFaU_sm, hFaV_sm, hF0U_sm⟩
    (fun x hx => (hF0_poly x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNpar_le1 (sq_nonneg _)) (sq_nonneg _)))
    (hFaF0_wx2.trans (mul_le_mul_of_nonneg_right hNpar_le1 hP0.le))
    (hFdot_norm.trans (mul_le_mul_of_nonneg_right hNpar_le1 hP0.le))
    hLFa hQ' hj hQ hlam_lo hlam_hi hriesz_j (hphi_sm_all j hj_unst) (hpsi_real_all j hj_unst)
    (hLdotFa_all j hj) hPsiAug_zero hres_burn hpin2_lo' hpin2_hi' hhot_phi hnPhi_psi
    hSj_b.2.1 (hSj_b.2.2.1.trans hNSj_le1)
    (fun g gu gv h1 h2 hf => (hSj_b.2.2.2.1 g gu gv h1 h2 hf).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNSj_le1 hP0.le)
        (prepFnNorm_nonneg hP0.le (by
          have hKout0 : 0 ≤ C.Kout := by have := C.hH; have := C.hKin_gt_prof; have := C.hKout_eq; linarith [abs_nonneg innerC0]
          have := cutPoint_mono hP1 (show -C.M ≤ C.Kout by linarith only [hCM10, hKout0])
          linarith only [hcutM_lo, this]) gu gv)))
    hRu hRv pRu pRv hQ_inst hRprep hcent
  have hdom := uc8_E3frame_poly_dom (Np := Np) (Nfive := Nfive) (Npar := Npar) (Npin := Npin)
    (NSj := NSj) (Nres := Nres) ha1 hCpar hCM15
  have hRHS_nn : 0 ≤ frameVarpi ν β (S.eig j) Np *
      (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
        prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P) := by
    have h1 : 0 ≤ frameVarpi ν β (S.eig j) Np := by unfold frameVarpi; positivity
    have h2 : 0 ≤ x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) := x2Norm_nonneg _ _ _
    have h3 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin Ru Rv := prepFnNorm_nonneg hP0.le (by
      have hKin0 : 0 ≤ C.Kin := by have := C.hH; have := C.hKin_gt_prof; linarith
      have := cutPoint_mono hP1 (show -C.M ≤ C.Kin by linarith only [hCM10, hKin0])
      linarith only [hcutM_lo, this]) Ru Rv
    have h4 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P := div_nonneg h3 (Real.sqrt_nonneg _)
    exact mul_nonneg h1 (add_nonneg h2 h4)
  calc S.augYNormWithDeriv C.M (S.PhiAug j) (((S.eig j * S.kMode j : ℝ) : ℂ)) * |modeLdotSjR PF β hβ j Ru Rv|
      ≤ _ * frameVarpi ν β (S.eig j) Np * (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
          prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P) := hcore
    _ = _ * (frameVarpi ν β (S.eig j) Np * (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
          prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P)) := by ring
    _ ≤ N.eval a * (frameVarpi ν β (S.eig j) Np * (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
          prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P)) := mul_le_mul_of_nonneg_right hdom hRHS_nn
    _ = N.eval a * frameVarpi ν β (S.eig j) Np * (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
          prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P) := by ring

/-- **Proof of Proposition `uc8:E3frame` (`DynStmtR5.uc8_E3frame_statement'`)** chaining
`uc8_pinned_of`, `uc8_Sj_of`, `fimiv7_spectral_statement'`, `fimiv7_residues_statement'`,
and the literal Parts III–IV `Need.*` predicates. -/
theorem uc8_E3frame_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    (hspec : fimiv7_spectral_statement' PF)
    (hres : ∀ C, fimiv7_residues_statement' PF C)
    (hfive : Need.frozenallv4_five PF)
    (hkern : Need.frozenallv4_kernel PF)
    (hfk : ∀ C, Need.artificialv4_fullkernel PF C)
    (hfast : Need.fasttransferv4_contour PF) :
    uc8_E3frame_statement' PF := by
  intro hν23 hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  obtain ⟨Kstar, hKstar, hC_all⟩ := uc8_E3frame_of_core PF hspec hres hfive hkern hfk hfast
    hν23 hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large (by linarith only [hν23]) hν1
  refine ⟨Kstar, hKstar, fun C hCH hCKin => ?_⟩
  obtain ⟨N, βstar, hβmin, hcore⟩ := hC_all C hCH hCKin
  refine ⟨N, max βstar (max βfive (max βfast βreg)), le_trans hβmin (le_max_left _ _),
    fun β hβ hβs hH hQ' j hj hQ Ru Rv hRu hRv hRpoly hRprep hcent => ?_⟩
  have hfive_b := hfive_all β hβ (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs)
  have hfast_b := hfast_all β hβ (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans (le_max_right _ _ |>.trans hβs))
  have hreg_b := hreg_all β (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans (le_max_right _ _ |>.trans hβs))
  have ha0 : 0 < refA ν β := by linarith only [hreg_b.1]
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with rfl | rfl <;> simp
  have hlam_ge : refA ν β / 8 ≤ (PF.five β hβ).eig j := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · linarith only [hfive_b.2.2.2.2.2.2.1, ha0]
    · linarith only [hfive_b.2.2.2.2.2.2.2.2.1, ha0]
  have hphi_sm := hfast_b.2.2.1.1 j hj_unst
  have hFa_sm := hfast_b.2.2.1.2.1
  have hFaV_sm := hfast_b.2.2.1.2.2.1
  have hF0_sm := hfast_b.2.2.1.2.2.2.1
  obtain ⟨CR, kR, hCR⟩ := hRpoly
  have pRu : PolyGrowth Ru := ⟨CR, kR, fun x hx => le_trans (by linarith [abs_nonneg (Rv x), abs_nonneg (deriv Ru x), abs_nonneg (deriv Rv x)]) (hCR x hx)⟩
  have pRv : PolyGrowth Rv := ⟨CR, kR, fun x hx => le_trans (by linarith [abs_nonneg (Ru x), abs_nonneg (deriv Ru x), abs_nonneg (deriv Rv x)]) (hCR x hx)⟩
  exact hcore β hβ (le_trans (le_max_left _ _) hβs) hH hQ' j hj hQ Ru Rv
    hRu.continuous hRv.continuous pRu pRv (fun Y α ϖ₀ hg heq =>
      hQ' _ Y _ _ hlam_ge
        ((hRu.sub (contDiff_const.mul hphi_sm.1)).sub
          (contDiff_const.mul ((contDiff_const.mul hFa_sm).sub (contDiff_const.mul hF0_sm))))
        ((hRv.sub (contDiff_const.mul hphi_sm.2)).sub (contDiff_const.mul (contDiff_const.mul hFaV_sm)))
        hg heq)
    hRprep hcent

/-- Continuous-input version of `uc8_E3frame_of` (requiring only `Continuous Ru, Continuous Rv`
and `QualHypQ'_cont`, for classical solutions with `ContDiff ℝ 1` initial data). -/
theorem uc8_E3frame_of_continuous {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    (hspec : fimiv7_spectral_statement' PF)
    (hres : ∀ C, fimiv7_residues_statement' PF C)
    (hfive : Need.frozenallv4_five PF)
    (hkern : Need.frozenallv4_kernel PF)
    (hfk : ∀ C, Need.artificialv4_fullkernel PF C)
    (hfast : Need.fasttransferv4_contour PF)
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1)
    (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ)
    (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget) :
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData), C.H ≤ Htarget → Kstar ≤ C.Kin →
        ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            QualHypQ'_cont D →
            ∀ j ∈ frameModes, QualHypQ S j →
              ∀ (Ru Rv : ℝ → ℝ),
                Continuous Ru → Continuous Rv → PolyGrowth Ru → PolyGrowth Rv →
                IsPrepFinite P C.Jsp C.Kin Ru Rv →
                let RX : H2Space a :=
                  (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
                S.projCentral RX = 0 →
                let nPhi := S.augYNormWithDeriv C.M (S.PhiAug j)
                  (((S.eig j * S.kMode j : ℝ) : ℂ))
                nPhi * |modeLdotSjR PF β hβ j Ru Rv| ≤
                  N.eval a * frameVarpi ν β (S.eig j) Np *
                    (x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) +
                      prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P) := by
  obtain ⟨Kstar, hKstar, hC_all⟩ := uc8_E3frame_of_core PF hspec hres hfive hkern hfk hfast
    hν23 hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large (by linarith only [hν23]) hν1
  refine ⟨Kstar, hKstar, fun C hCH hCKin => ?_⟩
  obtain ⟨N, βstar, hβmin, hcore⟩ := hC_all C hCH hCKin
  refine ⟨N, max βstar (max βfive (max βfast βreg)), le_trans hβmin (le_max_left _ _),
    fun β hβ hβs hH hQc j hj hQ Ru Rv hRu hRv pRu pRv hRprep hcent => ?_⟩
  have hfive_b := hfive_all β hβ (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs)
  have hfast_b := hfast_all β hβ (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans (le_max_right _ _ |>.trans hβs))
  have hreg_b := hreg_all β (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans (le_max_right _ _ |>.trans hβs))
  have ha0 : 0 < refA ν β := by linarith only [hreg_b.1]
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with rfl | rfl <;> simp
  have hlam_ge : refA ν β / 8 ≤ (PF.five β hβ).eig j := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · linarith only [hfive_b.2.2.2.2.2.2.1, ha0]
    · linarith only [hfive_b.2.2.2.2.2.2.2.2.1, ha0]
  have hphi_sm := hfast_b.2.2.1.1 j hj_unst
  have hFa_sm := hfast_b.2.2.1.2.1
  have hFaV_sm := hfast_b.2.2.1.2.2.1
  have hF0_sm := hfast_b.2.2.1.2.2.2.1
  exact hcore β hβ (le_trans (le_max_left _ _) hβs) hH hQc.toQualHypQ' j hj hQ Ru Rv
    hRu hRv pRu pRv (fun Y α ϖ₀ hg heq =>
      hQc _ Y _ _ hlam_ge
        ((hRu.sub (continuous_const.mul hphi_sm.1.continuous)).sub
          (continuous_const.mul ((continuous_const.mul hFa_sm.continuous).sub (continuous_const.mul hF0_sm.continuous))))
        ((hRv.sub (continuous_const.mul hphi_sm.2.continuous)).sub (continuous_const.mul (continuous_const.mul hFaV_sm.continuous)))
        hg heq)
    hRprep hcent

end E3Frame

end ThermoBlowup.Dyn.VIIB
