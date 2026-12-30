/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track G (Part 1): Profile Asymptotics, Central/Frame/Fast Bounds, Initial Tails,
and Initial Transversality (`Need.ChartInputs` (1) & (3), `Need.InitialStateInputs` (1))

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this module establishes the shared static and
initial-time estimates used by both G1 (`rc9:chart`) and G3 (`rc9:initialstate`):
1. **`chart_part1_profile_asymp`**: G1 Part (1) profile asymptotics (`1 ≤ a ≤ 3 log β`,
   `0 ≤ μ ≤ Nmu(a) β^{-ν⁻¹}`).
2. **`central_bounds_final`** & **`sigmaFn_abs_le_final`**: central pin/eigenrow/column bounds
   and `|S.sigmaFn u v| ≤ (Nσ(a) / P) * x2Norm a u v`.
3. **`initialState_part1_final`** & **`frame_and_fast_norms_final`**: G3 Part (1) (`|c_1|, |c_2|,
   |k_1|, |k_2|, |k_f| ≤ Nk(a)`, zero external Track S hypothesis!), plus frame `(uc8:pin1)`/`(uc8:pin2)`
   (`y0FnNorm χ_j ≤ N |c_j|`, `x2Norm φ_j ≤ N √P |c_j|`) and `x2Norm φ_f ≤ 2`, unconditionally for
   every `C : CutsData` via `FrameNorms.frame_norms_family`, `FastCol.fastcol_norms_family`, and
   `FinK5.frozenallv4_five_final`.
4. **`frameVarpi_rpow_le_final`**, **`alphaEpsStar_le_poly_final`**, **`init_Xi_large`**,
   **`init_cutV_eq_z_add_base`**, **`init_tail_x2Norm_bounds`**: exact initial cut-field
   decomposition `V₀ = z + V_base` and Gaussian tail bounds for `(1 - χ(λ₀·)) F_a`, `V_base`,
   and `D V_base`.
5. **`chart_part3_transversality_final`**: G1 Part (3) (`1 / 2 ≤ y₀m.dPhaseG` for large `β₀`),
   taking ONLY `rc9_admissible_statement' Φ.PF ρ C χ`.
-/
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinK5
import ThermoBlowup.FinM4
import ThermoBlowup.DynVIIA8
import ThermoBlowup.DynV2
import ThermoBlowup.FrameNorms
import ThermoBlowup.FastColumnNorms

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.G

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.Final.K
open ThermoBlowup.Dyn.Final.M ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.V ThermoBlowup.Dyn.VIIA
open ThermoBlowup.FrameCol ThermoBlowup.FastCol

/-! ### 1. G1 Part (1): Profile Asymptotics -/

/-- **G1 Part (1) (`Need.ChartInputs` (1))**: profile asymptotics for `Φ.PF`. -/
theorem chart_part1_profile_asymp {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (C : CutsData) :
    ∃ (Nmu : PosPoly) (β_asy : ℝ), max Φ.β₁ 1 < β_asy ∧
      ∀ β ≥ β_asy, 1 ≤ refA ν β ∧ refA ν β ≤ 3 * Real.log β ∧
        0 ≤ refMu ν β ∧ refMu ν β ≤ Nmu.eval (refA ν β) * β ^ (-ν⁻¹) := by
  obtain ⟨Ncent, βcent, hMain⟩ := isMainsecBound_final Φ C
  refine ⟨Ncent, max (max Φ.β₁ 1 + 1) βcent,
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _), fun β hβ => ?_⟩
  have hβ_min : Φ.β₁ ≤ β := by
    have h1 : max Φ.β₁ 1 + 1 ≤ β := (le_max_left _ _).trans hβ
    linarith [le_max_left Φ.β₁ 1]
  have hβ_cent : βcent ≤ β := (le_max_right _ _).trans hβ
  have hm := hMain.2 β hβ_min hβ_cent
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩

/-! ### 2. Central Mode & `sigmaFn` Operator Bounds -/

/-- Central pin coefficients, dual row norms, column norms, and `sigmaFn` operator bound for `Φ.PF`. -/
theorem central_bounds_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (C : CutsData) :
    ∃ (Nc Nψ Nσ : PosPoly) (βc : ℝ), Φ.β₁ ≤ βc ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βc ≤ β →
        let a := refA ν β
        let P := refP ν β
        let S := Φ.PF.five β hβ
        (∀ i ∈ centralModes,
          |S.pinCoeff i| ≤ Nc.eval a / P ∧
          ‖S.psi i‖ ≤ Nψ.eval a ∧
          ‖(S.phi i : H2Space a)‖ ≤ Nψ.eval a) ∧
        ‖S.sigmaRow‖ ≤ Nσ.eval a / P ∧
        (∀ u v : ℝ → ℝ,
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |S.sigmaFn u v| ≤ (Nσ.eval a / P) * x2Norm a u v) := by
  obtain ⟨Ncent, βcent, hMain⟩ := isMainsecBound_final Φ C
  obtain ⟨Nrow, βrow, hβrow_min, hstat, _, _, _⟩ := centralgraphv4_rows_final_proved Φ hν1 hν2
  let Nσ : PosPoly := (PosPoly.const 2 two_pos).mul (Ncent.mul Nrow)
  let βc : ℝ := max βcent βrow
  refine ⟨Ncent, Nrow, Nσ, βc, hMain.1.trans (le_max_left _ _), fun β hβ hge => ?_⟩
  have hm := hMain.2 β hβ ((le_max_left _ _).trans hge)
  have hr := (hstat β hβ ((le_max_right _ _).trans hge)).1
  have ha_nn : 0 ≤ refA ν β := by linarith [hm.1]
  have hP_pos : 0 < refP ν β := by linarith [hm.2.2.2.2.2.1]
  have hc_le : ∀ i ∈ centralModes, |(Φ.PF.five β hβ).pinCoeff i| ≤ Ncent.eval (refA ν β) / refP ν β := by
    intro i hi
    exact (le_div_iff₀' hP_pos).mpr (hm.2.2.2.2.2.2.1 i hi).2
  have hNσ_eq : Nσ.eval (refA ν β) / refP ν β =
      2 * (Ncent.eval (refA ν β) / refP ν β) * Nrow.eval (refA ν β) := by
    dsimp only [Nσ]; rw [PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hsigRow_le : ‖(Φ.PF.five β hβ).sigmaRow‖ ≤ Nσ.eval (refA ν β) / refP ν β := by
    rw [hNσ_eq]
    unfold FiveModeData.sigmaRow
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul (hc_le .weak (by simp [centralModes]))
      (hr .weak (by simp [centralModes])).1 (norm_nonneg _)
      (div_nonneg (Ncent.eval_pos ha_nn).le hP_pos.le)
    have h2 := mul_le_mul (hc_le .amp (by simp [centralModes]))
      (hr .amp (by simp [centralModes])).1 (norm_nonneg _)
      (div_nonneg (Ncent.eval_pos ha_nn).le hP_pos.le)
    linarith
  refine ⟨fun i hi => ⟨hc_le i hi, (hr i hi).1, (hr i hi).2.1⟩, hsigRow_le, fun u v hmu hmv => ?_⟩
  have hbd := abs_sigmaFn_le_of_bounds (Φ.PF.five β hβ)
    (Cc := Ncent.eval (refA ν β) / refP ν β) (Cψ := Nrow.eval (refA ν β))
    hc_le (fun i hi => (hr i hi).1) hmu hmv
  exact hbd.trans (by rw [← hNσ_eq])

/-! ### 3. Frame & Fast Mode Static Bounds (`Need.InitialStateInputs` (1) & Frame `Y₀`/`X²` Norms) -/

/-- Exact relation `x2Norm a (S.phiU i) (S.phiV i) ≤ √2 * ‖(S.phi i : H2Space a)‖`. -/
lemma x2Norm_phi_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    x2Norm a (S.phiU i) (S.phiV i) ≤ √2 * ‖(S.phi i : H2Space a)‖ := by
  have ha : 0 < a := D.ha
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  have hf1 : (S.phi i : H2Space a).1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, p1⟩
  have hf2 : (S.phi i : H2Space a).2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, p2⟩
  have hreal := S.hphi_real i
  have hae1 : (S.phi i : H2Space a).1 =ᵐ[ouMeasure a] fun x => (S.phiU i x : ℂ) := by
    filter_upwards [(ouRep_spec ha hf1).2.1, ouMeasure_ae_pos a] with x hx hpos
    rw [hx]
    apply Complex.ext
    · simp [FiveModeData.phiU, abs_of_nonneg hpos.le]
    · simp [(hreal x hpos.le).1]
  have hae2 : (S.phi i : H2Space a).2 =ᵐ[ouMeasure a] fun x => (S.phiV i x : ℂ) := by
    filter_upwards [(ouRep_spec ha hf2).2.1, ouMeasure_ae_pos a] with x hx hpos
    rw [hx]
    apply Complex.ext
    · simp [FiveModeData.phiV, abs_of_nonneg hpos.le]
    · simp [(hreal x hpos.le).2]
  have hmu : MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (S.phi i : H2Space a).1).ae_eq hae1
  have hmv : MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) :=
    (Lp.memLp (S.phi i : H2Space a).2).ae_eq hae2
  have hsq1 : ∫ x in Ioi (0 : ℝ), S.phiU i x ^ 2 * gw a x = ‖(S.phi i : H2Space a).1‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_ouMeasure a]
    symm
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hae1)] with x hx hxi
    rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw, mul_comm]
  have hsq2 : ∫ x in Ioi (0 : ℝ), S.phiV i x ^ 2 * gw a x = ‖(S.phi i : H2Space a).2‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_ouMeasure a]
    symm
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hae2)] with x hx hxi
    rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw, mul_comm]
  have hint1 : IntegrableOn (fun x => S.phiU i x ^ 2 * gw a x) (Ioi 0) :=
    integrableOn_sq_mul_gw_of_memLp hmu
  have hint2 : IntegrableOn (fun x => S.phiV i x ^ 2 * gw a x) (Ioi 0) :=
    integrableOn_sq_mul_gw_of_memLp hmv
  have hsum : ∫ x in Ioi (0 : ℝ), (S.phiU i x ^ 2 + S.phiV i x ^ 2) * gw a x =
      ‖(S.phi i : H2Space a).1‖ ^ 2 + ‖(S.phi i : H2Space a).2‖ ^ 2 := by
    have heq : (fun x => (S.phiU i x ^ 2 + S.phiV i x ^ 2) * gw a x) =
        fun x => S.phiU i x ^ 2 * gw a x + S.phiV i x ^ 2 * gw a x := by funext x; ring
    rw [heq, integral_add hint1 hint2, hsq1, hsq2]
  unfold x2Norm
  rw [hsum]
  have h1 : ‖(S.phi i : H2Space a).1‖ ≤ ‖(S.phi i : H2Space a)‖ := norm_fst_le _
  have h2 : ‖(S.phi i : H2Space a).2‖ ≤ ‖(S.phi i : H2Space a)‖ := norm_snd_le _
  have hsq_le : ‖(S.phi i : H2Space a).1‖ ^ 2 + ‖(S.phi i : H2Space a).2‖ ^ 2 ≤
      2 * ‖(S.phi i : H2Space a)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖(S.phi i : H2Space a)‖ - ‖(S.phi i : H2Space a).1‖),
      sq_nonneg (‖(S.phi i : H2Space a)‖ - ‖(S.phi i : H2Space a).2‖), norm_nonneg (S.phi i : H2Space a),
      norm_nonneg (S.phi i : H2Space a).1, norm_nonneg (S.phi i : H2Space a).2]
  calc √(‖(S.phi i : H2Space a).1‖ ^ 2 + ‖(S.phi i : H2Space a).2‖ ^ 2)
      ≤ √(2 * ‖(S.phi i : H2Space a)‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = √2 * ‖(S.phi i : H2Space a)‖ := by
        rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 800000 in
/-- **G3 Part (1) (`Need.InitialStateInputs` (1)) + Frame/Fast Static Norms** for `Φ.PF`:
proved directly from `S.hnorm_frame1`, `S.hnorm_frame2`, `S.hnorm_fast`,
`FinK5.frozenallv4_five_final`, `FrameNorms.frame_norms_family`, and
`FastCol.fastcol_norms_family` (zero external Track S hypothesis, zero cut restrictions!). -/
theorem frame_and_fast_norms_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (C : CutsData) :
    ∃ (N : PosPoly) (βk : ℝ), Φ.β₁ ≤ βk ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βk ≤ β →
        let a := refA ν β
        let P := refP ν β
        let S := Φ.PF.five β hβ
        S.pinCoeff .frame1 = 1 ∧ S.pinCoeff .frame2 = 1 ∧
        |S.kMode .frame1| ≤ 1 ∧ |S.kMode .frame2| ≤ 1 ∧
        |S.pinCoeff .fast| ≤ N.eval a ∧ |S.kMode .fast| ≤ N.eval a / P ∧
        |S.kMode .fast| ≤ N.eval a ∧
        (∀ j ∈ frameModes,
          y0FnNorm a P C.M (profEvalE ν β) (S.chiU j) (S.chiV j) ≤ N.eval a * |S.pinCoeff j| ∧
          x2Norm a (S.phiU j) (S.phiV j) ≤ N.eval a * √P * |S.pinCoeff j|) ∧
        x2Norm a (S.phiU .fast) (S.phiV .fast) ≤ 2 := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  obtain ⟨Ω₁, Cfive, Nfive, βfive, hΩ₁, hCfive, hβfive_min, hfive⟩ := frozenallv4_five_final Φ
  -- Frame norms via `FrameNorms.frame_norms_family`
  obtain ⟨Nfr, hNfr1, βfr, hfr⟩ := frame_norms_family Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2
    (H := 0) (J := 1) (Mo := C.M) (K := max 2900 C.M)
    le_rfl le_rfl (by linarith [le_max_left (2900 : ℝ) C.M]) (le_max_right _ _)
  -- Fast column norms via `FastCol.fastcol_norms_family`
  let cL : ℝ := min (Ω₁ / 2) 1
  let CΛ : ℝ := max (2 * Ω₁) 100
  have hcL0 : 0 < cL := lt_min (by positivity) one_pos
  obtain ⟨Cf, hCf1, hfast_all⟩ := fastcol_norms_family hcL0 (min_le_right _ _) (le_max_right _ _)
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2
  obtain ⟨K₀f, _, hfast_K⟩ := hfast_all 0 2 0 le_rfl (by norm_num) le_rfl
  obtain ⟨βfast, hfast⟩ := hfast_K K₀f le_rfl
  obtain ⟨βell, _, hell⟩ := refColAt_ouRep_and_ell_eq_one Φ.hwPin
  obtain ⟨βsc, hβsc4, hsc⟩ := ref_scale_bounds
  -- Make `Nfive.eval (3 * log β) * β⁻¹ ≤ Ω₁ / 2` so `λ_f / P² ∈ [Ω₁ / 2, 2 Ω₁]`
  have htN5 : Tendsto (fun β : ℝ => Nfive.eval (3 * Real.log β) * β ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg Nfive one_pos
  obtain ⟨βn5, hβn5⟩ := eventually_atTop.mp (htN5.eventually (Iic_mem_nhds (show 0 < Ω₁ / 2 by positivity)))
  -- Assemble polynomial dominating `2 * Nfr * (1 + a)^11 + Cf + 2`
  let Ntot : PosPoly :=
    PosPoly.add (PosPoly.oneAddPow (2 * Nfr) (by positivity) 11) (PosPoly.const (Cf + 2) (by positivity))
  let βk : ℝ := max (max (max Φ.β₁ βfive) (max βfr βfast)) (max (max βell βsc) βn5)
  refine ⟨Ntot, βk, (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun β hβ hge => ?_⟩
  have hβ_five : βfive ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hge)
  have hβ_fr : βfr ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hge)
  have hβ_fast : βfast ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hge)
  have hβ_ell : βell ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hge)
  have hβ_sc : βsc ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hge)
  have hβ_n5 : βn5 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hge)
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hscb := hsc ν ⟨hν1, hν2.le⟩ β hβ_sc
  have hβpos : 0 < β := by linarith [hβsc4, hβ_sc]
  have ha1 : 1 ≤ a := by linarith [hscb.1]
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  have hP_ge_β : β ≤ P := hscb.2.2.2.2.2.1
  have hP1 : 1 ≤ P := by linarith [hscb.1, hscb.2.2.2.2.2.2.1]
  have hNtot_eval : Ntot.eval a = 2 * Nfr * (1 + a) ^ 11 + (Cf + 2) := by
    dsimp only [Ntot]; rw [PosPoly.eval_add, PosPoly.eval_oneAddPow, PosPoly.eval_const]
  have hCf_le_N : Cf ≤ Ntot.eval a := by
    rw [hNtot_eval]
    have h0 : 0 ≤ 2 * Nfr * (1 + a) ^ 11 := by positivity
    linarith
  -- (a) Frame pin coefficients = 1 and `|kMode| ≤ 1`
  have hc1 : S.pinCoeff .frame1 = 1 := S.hnorm_frame1
  have hc2 : S.pinCoeff .frame2 = 1 := S.hnorm_frame2
  have hk_frame : ∀ j ∈ frameModes, |S.kMode j| ≤ 1 := by
    intro j hj
    have hj_u : j ∈ unstableModes := by fin_cases hj <;> simp [unstableModes]
    have hl_pos : 0 < S.eig j := S.heig_pos j hj_u
    have hcj : S.pinCoeff j = 1 := by fin_cases hj <;> [exact hc1; exact hc2]
    unfold FiveModeData.kMode
    rw [hcj, mul_one, abs_of_pos (div_pos hP0 (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)
  -- (b) Fast pin coefficient and `kMode` via `fastcol_norms_family`
  obtain ⟨_, _, _, _, _, _, hf1_lo, hf1_hi, hf2_lo, hf2_hi, hfast_err, _, _⟩ := hfive β hβ hβ_five
  have hfast_err_le : Nfive.eval a / P ≤ Ω₁ / 2 := by
    have h1 := hβn5 β hβ_n5
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have h2 : Nfive.eval a ≤ Nfive.eval (3 * Real.log β) := Nfive.eval_mono ha0.le hscb.2.2.1
    exact (div_le_div₀ (Nfive.eval_pos (by linarith [hscb.1, hscb.2.2.1])).le h2 hβpos hP_ge_β).trans h1
  have hfast_div : Ω₁ / 2 ≤ S.eig .fast / P ^ 2 ∧ S.eig .fast / P ^ 2 ≤ 2 * Ω₁ := by
    have hab := abs_le.mp (hfast_err.trans hfast_err_le)
    constructor <;> linarith
  have hlamF_lo : cL * P ^ 2 ≤ S.eig .fast := by
    have h1 : (Ω₁ / 2) * P ^ 2 ≤ S.eig .fast := (le_div_iff₀ (sq_pos_of_pos hP0)).mp hfast_div.1
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg P)).trans h1
  have hlamF_hi : S.eig .fast ≤ CΛ * P ^ 2 := by
    have h1 : S.eig .fast ≤ (2 * Ω₁) * P ^ 2 := (div_le_iff₀ (sq_pos_of_pos hP0)).mp hfast_div.2
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg P))
  have hφf_n1 : ‖(S.phi .fast : H2Space a).1‖ ≤ 1 := (norm_fst_le _).trans S.hnorm_fast.le
  have hφf_n2 : ‖(S.phi .fast : H2Space a).2‖ ≤ 1 := (norm_snd_le _).trans S.hnorm_fast.le
  have hfb := hfast β hβ_fast ν hν1 hν2 D (S.phi .fast) (S.eig .fast) (S.hphi_eig .fast)
    hlamF_lo hlamF_hi hφf_n1 hφf_n2 P _ _ rfl rfl rfl
  have hpin_real_eq : ∀ i : ModeIdx,
      R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) = ((S.pinCoeff i : ℝ) : ℂ) := by
    intro i
    have him : (R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a)).im = 0 := by
      unfold R10.pinX R10.pinRawX R10.pinRawC
      have hreal_v : ∀ x ≥ 0, (ouRep D.ha (S.phi i : H2Space a).2 x).im = 0 := fun x hx => (S.hphi_real i x hx).2
      have hint_im : (∫ x in Ioi (0 : ℝ), ((wPin (innerC0 + P * (x - 1)) : ℝ) : ℂ) *
          ouRep D.ha (S.phi i : H2Space a).2 x).im = 0 := by
        have hcomp : ∀ x ∈ Ioi (0 : ℝ),
            (((wPin (innerC0 + P * (x - 1)) : ℝ) : ℂ) * ouRep D.ha (S.phi i : H2Space a).2 x) =
            (RCLike.ofReal (K := ℂ) (wPin (innerC0 + P * (x - 1)) * (ouRep D.ha (S.phi i : H2Space a).2 x).re)) := by
          intro x hx
          have h1 := hreal_v x (le_of_lt hx)
          apply Complex.ext
          · simp [Complex.mul_re, h1]
          · simp [Complex.mul_im, h1]
        rw [setIntegral_congr_fun measurableSet_Ioi hcomp, integral_ofReal]
        exact Complex.ofReal_im _
      simp [Complex.div_im, Complex.mul_im, hint_im]
    apply Complex.ext
    · rfl
    · simp [him]
  have hcf_bd : |S.pinCoeff .fast| ≤ Cf := by
    have h1 := hfb.2.2.2.2.1
    rw [hpin_real_eq .fast, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have hkf_bd : |S.kMode .fast| ≤ Cf / P := by
    have h1 := hfb.2.2.2.2.2
    rw [hpin_real_eq .fast] at h1
    have heq : (P : ℂ) / ((S.eig .fast : ℂ) + (P : ℂ)) * ((S.pinCoeff .fast : ℝ) : ℂ) =
        ((S.kMode .fast : ℝ) : ℂ) := by
      unfold FiveModeData.kMode
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  -- (c) Frame `y0FnNorm` and `x2Norm` via `frame_norms_family`
  have hfr_all := (hfr β hβ_fr ν hν1 hν2 D).2
  have hfr_modes : ∀ j ∈ frameModes,
      y0FnNorm a P C.M (profEvalE ν β) (S.chiU j) (S.chiV j) ≤ Ntot.eval a * |S.pinCoeff j| ∧
      x2Norm a (S.phiU j) (S.phiV j) ≤ Ntot.eval a * √P * |S.pinCoeff j| := by
    intro j hj
    have hlam_lo : 9 / 10 * a ≤ S.eig j := by
      fin_cases hj
      · exact hf1_lo
      · linarith only [hf2_lo, ha0]
    have hlam_hi : S.eig j ≤ 3 * a := by
      fin_cases hj
      · linarith only [hf1_hi, ha0]
      · linarith only [hf2_hi, ha0]
    have hφ_ne : (S.phi j : H2Space a) ≠ 0 := by
      intro h0
      have hb := S.hbiorth j j
      rw [ite_eq_left rfl, h0, map_zero] at hb
      exact zero_ne_one hb
    have hfrj := hfr_all (S.phi j) (S.eig j) (S.hphi_eig j) hφ_ne hlam_lo hlam_hi
      P ‖R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a)‖
      (R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a)) _ _ rfl rfl rfl rfl rfl
    have hc_norm : ‖R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a)‖ = |S.pinCoeff j| := by
      rw [hpin_real_eq j, Complex.norm_real, Real.norm_eq_abs]
    have ha_pow10 : a ^ 10 ≤ (1 + a) ^ 11 :=
      (pow_le_pow_left₀ ha0.le (by linarith) 10).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have ha_pow11 : a ^ 11 ≤ (1 + a) ^ 11 := pow_le_pow_left₀ ha0.le (by linarith) 11
    constructor
    · -- `y0FnNorm (S.chiU j) (S.chiV j)`
      have hy0 := hfrj.2.2.2.2.2.1
      rw [hc_norm] at hy0
      have hchi_fd : R10.pairFormDomain D.ha
          ((S.phi j : H2Space a) - R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a) :=
        (R10.pairFormDomain.of_ouDomain (S.phi j).2).sub
          ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _)
      have hFa_rep := (hell S hβ_ell).1
      have hrep : ∀ x ≥ 0,
          ouRep D.ha (((S.phi j : H2Space a) -
            R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a).1) x = (S.chiU j x : ℂ) ∧
          ouRep D.ha (((S.phi j : H2Space a) -
            R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a).2) x = (S.chiV j x : ℂ) := by
        intro x hx
        have hf1 := R10.pairFormDomain.of_ouDomain (S.phi j).2
        have hf2 := R10.pairFormDomain.of_ouDomain S.hFa_dom
        have hsc1 := hf2.smul (R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a))
        have hneg1 : (-1 : ℂ) • (R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a).1 ∈ formDomain D.ha :=
          smul_mem_formDomain D.ha (-1) hsc1.1
        have hneg2 : (-1 : ℂ) • (R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a).2 ∈ formDomain D.ha :=
          smul_mem_formDomain D.ha (-1) hsc1.2
        have hsub1 : (S.phi j : H2Space a).1 - (R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a).1 =
            (S.phi j : H2Space a).1 + (-1 : ℂ) • (R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a).1 := by
          rw [neg_one_smul, sub_eq_add_neg]
        have hsub2 : (S.phi j : H2Space a).2 - (R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a).2 =
            (S.phi j : H2Space a).2 + (-1 : ℂ) • (R10.pinX D.ha wPin P (profW' ν β) (S.phi j : H2Space a) • refColAt ν β a).2 := by
          rw [neg_one_smul, sub_eq_add_neg]
        rw [hpin_real_eq j] at hsc1 hneg1 hneg2 hsub1 hsub2 ⊢
        have hre1 : ouRep D.ha (S.phi j : H2Space a).1 x = (S.phiU j x : ℂ) := by
          apply Complex.ext
          · simp [FiveModeData.phiU, abs_of_nonneg hx]
          · simp [(S.hphi_real j x hx).1]
        have hre2 : ouRep D.ha (S.phi j : H2Space a).2 x = (S.phiV j x : ℂ) := by
          apply Complex.ext
          · simp [FiveModeData.phiV, abs_of_nonneg hx]
          · simp [(S.hphi_real j x hx).2]
        constructor
        · rw [Prod.fst_sub, hsub1,
            ouRep_add_of_mem D.ha hf1.1 hneg1 (add_mem_formDomain D.ha hf1.1 hneg1) hx,
            ouRep_smul_of_mem D.ha (-1 : ℂ) hsc1.1 hneg1 hx,
            Prod.smul_fst, ouRep_smul_of_mem D.ha _ hf2.1 hsc1.1 hx, hre1, (hFa_rep x hx).1]
          unfold FiveModeData.chiU; push_cast; ring
        · rw [Prod.snd_sub, hsub2,
            ouRep_add_of_mem D.ha hf1.2 hneg2 (add_mem_formDomain D.ha hf1.2 hneg2) hx,
            ouRep_smul_of_mem D.ha (-1 : ℂ) hsc1.2 hneg2 hx,
            Prod.smul_snd, ouRep_smul_of_mem D.ha _ hf2.2 hsc1.2 hx, hre2, (hFa_rep x hx).2]
          unfold FiveModeData.chiV; push_cast; ring
      rw [y0Norm_eq_y0FnNorm hchi_fd hrep] at hy0
      refine hy0.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      rw [hNtot_eval]
      have h1 : Nfr * a ^ 11 ≤ 2 * Nfr * (1 + a) ^ 11 := by
        have h0 : 0 ≤ a ^ 11 := by positivity
        nlinarith only [ha_pow11, hNfr1, h0]
      linarith only [h1, hCf1]
    · -- `x2Norm (S.phiU j) (S.phiV j)`
      have h1 := hfrj.2.1.1
      have h2 := hfrj.2.1.2
      rw [hc_norm] at h1 h2
      have hnorm : ‖(S.phi j : H2Space a)‖ ≤ Nfr * a ^ 10 * √P * |S.pinCoeff j| :=
        max_le h1 h2
      have hx2 := x2Norm_phi_le S j
      have hsqrt2 : √2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc x2Norm a (S.phiU j) (S.phiV j)
          ≤ √2 * (Nfr * a ^ 10 * √P * |S.pinCoeff j|) :=
            hx2.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
        _ ≤ 2 * (Nfr * (1 + a) ^ 11 * √P * |S.pinCoeff j|) := by
            refine mul_le_mul hsqrt2 ?_ (by positivity) (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha_pow10 (by linarith)) (Real.sqrt_nonneg _)) (abs_nonneg _)
        _ ≤ Ntot.eval a * √P * |S.pinCoeff j| := by
            rw [hNtot_eval]
            have h0 : 0 ≤ √P * |S.pinCoeff j| := by positivity
            nlinarith
  -- (d) `x2Norm (S.phiU .fast) (S.phiV .fast) ≤ 2`
  have hfast_x2 : x2Norm a (S.phiU .fast) (S.phiV .fast) ≤ 2 := by
    have h1 := x2Norm_phi_le S .fast
    rw [S.hnorm_fast, mul_one] at h1
    have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  exact ⟨hc1, hc2, hk_frame .frame1 (by simp [frameModes]), hk_frame .frame2 (by simp [frameModes]),
    hcf_bd.trans hCf_le_N,
    hkf_bd.trans (div_le_div_of_nonneg_right hCf_le_N hP0.le),
    (hkf_bd.trans (div_le_self (by linarith) hP1)).trans hCf_le_N,
    hfr_modes, hfast_x2⟩

/-- **Literal `Need.InitialStateInputs` part (1)** for `Φ.PF` (zero external Track S hypothesis!). -/
theorem initialState_part1_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (C : CutsData) :
    ∃ (Nk : PosPoly) (βk : ℝ), Φ.β₁ ≤ βk ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βk ≤ β →
        let a := refA ν β
        let S := Φ.PF.five β hβ
        |S.pinCoeff .frame1| ≤ Nk.eval a ∧ |S.pinCoeff .frame2| ≤ Nk.eval a ∧
        |S.kMode .frame1| ≤ Nk.eval a ∧ |S.kMode .frame2| ≤ Nk.eval a ∧
        |S.kMode .fast| ≤ Nk.eval a := by
  obtain ⟨N, βk, hβk_min, hall⟩ := frame_and_fast_norms_final Φ C
  refine ⟨N.add (PosPoly.const 1 one_pos), βk, hβk_min, fun β hβ hge => ?_⟩
  obtain ⟨hc1, hc2, hk1, hk2, _, _, hkf, _, _⟩ := hall β hβ hge
  have ha0 : 0 ≤ refA ν β := (Φ.PF.coupled β hβ).ha.le
  have h1_le : 1 ≤ (N.add (PosPoly.const 1 one_pos)).eval (refA ν β) := by
    rw [PosPoly.eval_add, PosPoly.eval_const]; linarith [N.eval_pos ha0]
  have hN_le : N.eval (refA ν β) ≤ (N.add (PosPoly.const 1 one_pos)).eval (refA ν β) := by
    rw [PosPoly.eval_add, PosPoly.eval_const]; linarith
  refine ⟨by rw [hc1, abs_one]; exact h1_le,
    by rw [hc2, abs_one]; exact h1_le,
    hk1.trans h1_le, hk2.trans h1_le, hkf.trans hN_le⟩

/-! ### 4. `frameVarpi`, `alphaEpsStar`, Cutoff Radius `Ξ₀`, and Initial Tail Bounds -/

/-- For any `Np : PosPoly` and `r > 0`, eventually `frameVarpi ν β (S.eig .frame1) Np ≤ P ^ r`. -/
theorem frameVarpi_rpow_le_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (Np : PosPoly) {r : ℝ} (hr : 0 < r) :
    ∃ βv : ℝ, Φ.β₁ ≤ βv ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βv ≤ β →
        frameVarpi ν β ((Φ.PF.five β hβ).eig .frame1) Np ≤ (refP ν β) ^ r := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith
  obtain ⟨_, _, _, βfive, _, _, _, hfive⟩ := frozenallv4_five_final Φ
  obtain ⟨βsc, hβsc4, hsc⟩ := ref_scale_bounds
  obtain ⟨βfg, _, hfg⟩ := profF_global_upper
  -- Choose `δ > 0` with `2 * ν⁻¹ * δ ≤ r`
  set δ : ℝ := min (r * ν / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  -- `Np.eval (3 log β) ≤ β` eventually (hence `Np.eval a * P ≤ P^2`)
  have htNp : Tendsto (fun β : ℝ => Np.eval (3 * Real.log β) * β ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg Np one_pos
  obtain ⟨βNp, hβNp⟩ := eventually_atTop.mp (htNp.eventually (Iic_mem_nhds one_pos))
  -- `1 / log β ≤ δ / 8` eventually
  have hlim_a : Tendsto (fun β : ℝ => 1 / Real.log β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  obtain ⟨βlog, hβlog⟩ := eventually_atTop.mp (hlim_a.eventually (Iic_mem_nhds (show 0 < δ / 8 by positivity)))
  have hlam1_tend : Tendsto (fun β => Φ.lam .frame1 β / refA ν β) atTop (𝓝 (1 : ℝ)) := by
    have h := Φ.isNamed.named.frame.asymp 1 (by simp)
    simpa [Modes.frameLam] using h
  obtain ⟨βl1, hβl1⟩ := eventually_atTop.mp
    (hlam1_tend.eventually (Ici_mem_nhds (show (1 : ℝ) - δ / 4 < 1 by linarith)))
  obtain ⟨βμ, hβμ⟩ := eventually_atTop.mp
    ((show Tendsto (fun β => refMu ν β / refA ν β) atTop (𝓝 0) from by
      obtain ⟨Nmu, βm, _, hm⟩ := chart_part1_profile_asymp Φ ⟨6, 4, 8, 10, 6, 1, 5, 6, 5, 6, 5, 6, 1,
        200, 210, 8 * (200 + |innerC0| + 1), 8 * (200 + |innerC0| + 1) + 4 * 211 + 3 * |innerC0| + 100,
        1, 1, 2, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, le_rfl, one_pos, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, one_pos, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
        by linarith [abs_nonneg innerC0], by linarith [abs_nonneg innerC0],
        by linarith [abs_nonneg innerC0], one_pos, one_pos, by norm_num⟩
      have ht := PosPoly.tendsto_eval_three_log_mul_rpow_neg Nmu (inv_pos.mpr hν0)
      refine squeeze_zero' ?_ ?_ ht
      · filter_upwards [eventually_ge_atTop βm] with β hβ
        have hb := hm β hβ
        exact div_nonneg hb.2.2.1 (by linarith [hb.1])
      · filter_upwards [eventually_ge_atTop (max βm 2)] with β hβ
        have hb := hm β ((le_max_left _ _).trans hβ)
        have hβpos : 0 < β := by linarith [(le_max_right βm 2).trans hβ]
        calc refMu ν β / refA ν β
            ≤ refMu ν β := div_le_self hb.2.2.1 hb.1
          _ ≤ Nmu.eval (refA ν β) * β ^ (-ν⁻¹) := hb.2.2.2
          _ ≤ Nmu.eval (3 * Real.log β) * β ^ (-ν⁻¹) :=
              mul_le_mul_of_nonneg_right (Nmu.eval_mono (by linarith [hb.1]) hb.2.1)
                (Real.rpow_pos_of_pos hβpos _).le).eventually
      (Iic_mem_nhds (show 0 < δ / 4 by positivity)))
  let βv : ℝ := max (max (max Φ.β₁ βfive) (max βsc βNp)) (max (max βlog βl1) βμ)
  refine ⟨βv, ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
    fun β hβ hge => ?_⟩
  have hβ_sc : βsc ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hge)
  have hβ_Np : βNp ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hge)
  have hβ_log : βlog ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hge)
  have hβ_l1 : βl1 ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hge)
  have hβ_μ : βμ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hge)
  have hscb := hsc ν ⟨hν1, hν2.le⟩ β hβ_sc
  have hβpos : 0 < β := by linarith [hβsc4, hβ_sc]
  have ha0 : 0 < refA ν β := by linarith [hscb.1]
  have hP_ge_β : β ≤ refP ν β := hscb.2.2.2.2.2.1
  have hP1 : 1 ≤ refP ν β := by linarith [hscb.1, hscb.2.2.2.2.2.2.1]
  have hPpos : 0 < refP ν β := by linarith
  have hlogβ_pos : 0 < Real.log β := by linarith [hscb.1, hscb.2.2.1]
  have hlogP_ge : Real.log β ≤ Real.log (refP ν β) := Real.log_le_log hβpos hP_ge_β
  have heig1 : (Φ.PF.five β hβ).eig .frame1 = Φ.lam .frame1 β := Φ.isNamed.eig_eq β hβ .frame1
  -- `frameDelta ≤ δ`
  have hfd_le : frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) ≤ δ := by
    unfold frameDelta
    rw [heig1]
    have h1 : 1 - (Φ.lam .frame1 β - refMu ν β) / refA ν β ≤ δ / 2 := by
      have hl := hβl1 β hβ_l1
      have hμ := hβμ β hβ_μ
      have hsub : (Φ.lam .frame1 β - refMu ν β) / refA ν β =
          Φ.lam .frame1 β / refA ν β - refMu ν β / refA ν β := sub_div _ _ _
      linarith
    have h2 : 2 / Real.log (refP ν β) ≤ δ / 4 := by
      have hinv := hβlog β hβ_log
      have hle : 1 / Real.log (refP ν β) ≤ 1 / Real.log β :=
        one_div_le_one_div_of_le hlogβ_pos hlogP_ge
      have h2eq : 2 / Real.log (refP ν β) = 2 * (1 / Real.log (refP ν β)) := by ring
      linarith
    have hmax : max 0 (1 - (Φ.lam .frame1 β - refMu ν β) / refA ν β) ≤ δ / 2 :=
      max_le (by linarith) h1
    linarith
  -- `Np.eval a ≤ P` so `Np.eval a * P ≤ P^2`
  have hNp_le_P : Np.eval (refA ν β) ≤ refP ν β := by
    have h1 := hβNp β hβ_Np
    have h2 : Np.eval (refA ν β) ≤ Np.eval (3 * Real.log β) :=
      Np.eval_mono ha0.le hscb.2.2.1
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hβpos] at h1
    exact h2.trans (h1.trans hP_ge_β)
  have hbase_le : Np.eval (refA ν β) * refP ν β ≤ refP ν β ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hNp_le_P hPpos.le
  have hexp_nn : 0 ≤ ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) := by
    refine mul_nonneg (inv_nonneg.mpr hν0.le) ?_
    unfold frameDelta
    exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) (Real.log_nonneg hP1))
  have hexp_le : 2 * (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1)) ≤ r := by
    have hδ_le : δ ≤ r * ν / 4 := min_le_left _ _
    have h1 : ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) ≤ ν⁻¹ * (r * ν / 4) :=
      mul_le_mul_of_nonneg_left (hfd_le.trans hδ_le) (inv_nonneg.mpr hν0.le)
    have h2 : ν⁻¹ * (r * ν / 4) = r / 4 := by field_simp [hν0.ne']
    linarith
  unfold frameVarpi
  calc (Np.eval (refA ν β) * refP ν β) ^ (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1))
      ≤ (refP ν β ^ 2) ^ (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1)) :=
        Real.rpow_le_rpow (mul_nonneg (Np.eval_pos ha0.le).le hPpos.le) hbase_le hexp_nn
    _ = refP ν β ^ (2 * (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1))) := by
        rw [← Real.rpow_natCast (refP ν β) 2, ← Real.rpow_mul hPpos.le]; norm_cast
    _ ≤ refP ν β ^ r := Real.rpow_le_rpow_of_exponent_le hP1 hexp_le

/-- Polynomial bound `alphaEpsStar ≤ 8 * N.eval a₀` under `InAlphaRange` for large `β₀`. -/
theorem alphaEpsStar_le_poly_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (M₀ Pf Pamp Np N : PosPoly)
    (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) :
    ∃ βe : ℝ, Φ.β₁ ≤ βe ∧
      ∀ (β₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀), βe ≤ β₀ →
        ∀ α : Fin 4 → ℝ,
          InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let S₀ := Φ.PF.five β₀ hβ₀
          alphaEpsStar ν β₀ ρ M₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α ≤
            8 * N.eval (refA ν β₀) := by
  have hω0_pos : 0 < omega0 ρ := by
    unfold omega0
    have hρ1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
    linarith [one_lt_pExp hρ1]
  obtain ⟨βv, hβv_min, hv⟩ := frameVarpi_rpow_le_final Φ Np (r := omega0 ρ) hω0_pos
  obtain ⟨βsc, hβsc4, hsc⟩ := ref_scale_bounds
  refine ⟨max βv βsc, hβv_min.trans (le_max_left _ _), fun β₀ hβ₀ hge α hα => ?_⟩
  have hβ_sc : βsc ≤ β₀ := (le_max_right _ _).trans hge
  have hscb := hsc ν ⟨Φ.hν1, Φ.hν2.le⟩ β₀ hβ_sc
  have hβ₀_pos : 0 < β₀ := by linarith [hβsc4, hβ_sc]
  have ha0 : 0 < refA ν β₀ := by linarith [hscb.1]
  have hP0 : 0 < refP ν β₀ := by linarith [hscb.1, hscb.2.2.2.2.2.2.1]
  have hP1 : 1 ≤ refP ν β₀ := by linarith [hscb.1, hscb.2.2.2.2.2.2.1]
  have hΔ0 : 0 < deltaScale M₀ ρ (refA ν β₀) β₀ := by
    unfold deltaScale; exact mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ₀_pos _)
  have hN0 : 0 ≤ N.eval (refA ν β₀) := (N.eval_pos ha0.le).le
  have hPf_rec : Pf.recip (refA ν β₀) ≤ 1 := Pf.recip_le_one hPf1 ha0.le
  have hPamp_rec : Pamp.recip (refA ν β₀) ≤ 1 := Pamp.recip_le_one hPamp1 ha0.le
  have hc1 : (Φ.PF.five β₀ hβ₀).pinCoeff .frame1 = 1 := (Φ.PF.five β₀ hβ₀).hnorm_frame1
  have hc2 : (Φ.PF.five β₀ hβ₀).pinCoeff .frame2 = 1 := (Φ.PF.five β₀ hβ₀).hnorm_frame2
  have hϖ : frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig .frame1) Np ≤ (refP ν β₀) ^ omega0 ρ :=
    hv β₀ hβ₀ ((le_max_left _ _).trans hge)
  have hϖ_nn : 0 ≤ frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig .frame1) Np := by
    unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg (Np.eval_pos ha0.le).le hP0.le) _
  have hPneg : (refP ν β₀) ^ (-omega0 ρ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hPmul : (refP ν β₀) ^ (-omega0 ρ) * (refP ν β₀) ^ omega0 ρ = 1 := by
    rw [← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero]
  obtain ⟨hα0, hα1, hα2, hα3⟩ := hα
  unfold alphaEpsStar colScale
  dsimp only
  rw [hc1, hc2, abs_one, mul_one, mul_one]
  set Δ := deltaScale M₀ ρ (refA ν β₀) β₀
  set P := refP ν β₀
  set a := refA ν β₀
  have t0 : |α 0| * (N.eval a * frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig .frame1) Np) ≤
      2 * N.eval a * Δ := by
    have h1 : |α 0| ≤ 2 * P ^ (-omega0 ρ) * Δ := by
      unfold deltaFlat at hα0; linarith
    calc |α 0| * (N.eval a * frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig .frame1) Np)
        ≤ (2 * P ^ (-omega0 ρ) * Δ) * (N.eval a * P ^ omega0 ρ) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left hϖ hN0) (mul_nonneg hN0 hϖ_nn) (by positivity)
      _ = 2 * N.eval a * Δ * (P ^ (-omega0 ρ) * P ^ omega0 ρ) := by ring
      _ = 2 * N.eval a * Δ := by rw [hPmul, mul_one]
  have t1 : |α 1| * N.eval a ≤ 2 * N.eval a * Δ := by
    have h1 : |α 1| ≤ 2 * Δ := by
      unfold deltaFlat at hα1
      have hα1' : |α 1| ≤ 2 * (P ^ (-omega0 ρ) * Δ) := by linarith only [hα1]
      calc |α 1| ≤ 2 * (P ^ (-omega0 ρ) * Δ) := hα1'
        _ ≤ 2 * (1 * Δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPneg hΔ0.le) (by norm_num)
        _ = 2 * Δ := by ring
    have := mul_le_mul_of_nonneg_right h1 hN0
    linarith
  have t2 : |α 2| * (N.eval a * P) ≤ 2 * N.eval a * Δ := by
    have h1 : |α 2| ≤ 2 * Δ / P := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPf_rec (by norm_num : (0 : ℝ) ≤ 2)) hΔ0.le
      exact hα2.trans (div_le_div_of_nonneg_right (by linarith) hP0.le)
    calc |α 2| * (N.eval a * P) ≤ (2 * Δ / P) * (N.eval a * P) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * N.eval a * Δ := by field_simp [hP0.ne']
  have t3 : |α 3| * (N.eval a / P) ≤ 2 * N.eval a * Δ := by
    have h1 : |α 3| ≤ 2 * P * Δ := by
      have hrec : 2 * Pamp.recip a * P ≤ 2 * P := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPamp_rec (by norm_num : (0 : ℝ) ≤ 2)) hP0.le
        linarith
      exact hα3.trans (mul_le_mul_of_nonneg_right hrec hΔ0.le)
    calc |α 3| * (N.eval a / P) ≤ (2 * P * Δ) * (N.eval a / P) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * N.eval a * Δ := by field_simp [hP0.ne']
  have hsum : |α 0| * (N.eval a * frameVarpi ν β₀ ((Φ.PF.five β₀ hβ₀).eig .frame1) Np) +
      |α 1| * N.eval a + |α 2| * (N.eval a * P) + |α 3| * (N.eval a / P) ≤ 8 * N.eval a * Δ := by
    linarith
  rw [← div_eq_inv_mul, div_le_iff₀ hΔ0]
  exact hsum

/-- For large `β₀`, `K₀ ∈ [C.Kminus, C.Kplus]`, `|h₀| ≤ 1/4`, the scaled cutoff radius `Ξ₀ = R / λ₀`
exceeds `max (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀)) (max 4 β₀)`. -/
theorem init_Xi_large {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (C : CutsData) :
    ∃ βX : ℝ, 4 < βX ∧
      ∀ (β₀ K₀ h₀ : ℝ), βX ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → |h₀| ≤ 1 / 4 →
        let y : ChartState := ⟨β₀, K₀, h₀, 0, 0⟩
        let P₀ := refP ν β₀
        max (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀)) (max 4 β₀) ≤ y.Xi ρ C.R := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hR0 : 0 < C.R := C.hR_pos
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  obtain ⟨βsc, hβsc4, hsc⟩ := ref_scale_bounds
  -- Lower bound `B ≥ cB * β^p`
  set cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB0 : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  -- Eventually `cB * β^p / 4 ≥ 4 * log β + 2 * |log C.R| + 10 + log(C.Xc + 10) + log β`
  have ht1 : Tendsto (fun β : ℝ => Real.log β / β ^ pExp ρ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < pExp ρ)).tendsto_div_nhds_zero
  have ht2 : Tendsto (fun β : ℝ => (1 : ℝ) / β ^ pExp ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  have hKf0 : 0 < C.Kf := C.hKf
  have hXc_log : 0 ≤ Real.log (C.Xc + 10) := Real.log_nonneg (by linarith [C.hXc_pos])
  obtain ⟨β1, hβ1⟩ := eventually_atTop.mp
    ((ht1.eventually (Iic_mem_nhds (show 0 < cB / 32 by positivity))).and
     (ht2.eventually (Iic_mem_nhds (show 0 < cB / (8 * (2 * |Real.log C.R| + 20 + Real.log (C.Xc + 10) +
       2 * C.Kf + |innerC0|)) by positivity))))
  let βX : ℝ := max (max βsc β1) (max (C.Xc + 10) (4 + 2 * C.Kf + |innerC0|))
  refine ⟨βX, lt_of_lt_of_le hβsc4 ((le_max_left _ _).trans (le_max_left _ _)),
    fun β₀ K₀ h₀ hge hKlo hKhi hh => ?_⟩
  have hβ_sc : βsc ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hge
  have hβ_1 : β1 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hge
  have hβ_Xc : C.Xc + 10 ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hge
  have hβ_Kf : 4 + 2 * C.Kf + |innerC0| ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hge
  have hscb := hsc ν ⟨hν1, hν2.le⟩ β₀ hβ_sc
  have hβpos : 0 < β₀ := by linarith [hβsc4, hβ_sc]
  have hP0 : 0 < refP ν β₀ := by linarith [hscb.1, hscb.2.2.2.2.2.2.1]
  have hP_ge_β : β₀ ≤ refP ν β₀ := hscb.2.2.2.2.2.1
  have hlogβ_pos : 0 < Real.log β₀ := by linarith [hscb.1, hscb.2.2.1]
  have hB_ge : cB * β₀ ^ pExp ρ ≤ chartB ρ β₀ K₀ := by
    have hKm_half : C.Kminus / 2 ≤ K₀ := by linarith [C.hKminus_pos, hKlo]
    have h1 := (Dyn.V.chartB_bounds hρ C.hKminus_pos hKm_half hKhi hβpos).1
    have h2 : (β₀ / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = cB * β₀ ^ pExp ρ := by
      dsimp only [cB]
      rw [Real.div_rpow hβpos.le (by positivity), Real.rpow_neg (by positivity)]; ring
    linarith
  have hW_le : calW β₀ ≤ 4 * Real.log β₀ := by
    unfold calW
    have h1 : Real.log (Real.log β₀) ≤ Real.log β₀ :=
      (Real.log_le_sub_one_of_pos hlogβ_pos).trans (by linarith)
    linarith
  have ⟨h1, h2⟩ := hβ1 β₀ hβ_1
  have hBp_pos : 0 < β₀ ^ pExp ρ := Real.rpow_pos_of_pos hβpos _
  have hlog_le : Real.log β₀ ≤ (cB / 32) * β₀ ^ pExp ρ := (div_le_iff₀ hBp_pos).mp h1
  set Mconst : ℝ := 2 * |Real.log C.R| + 20 + Real.log (C.Xc + 10) + 2 * C.Kf + |innerC0|
  have hlogXc_nn : 0 ≤ Real.log (C.Xc + 10) := Real.log_nonneg (by linarith [C.hXc_pos])
  have hM_pos : 0 < Mconst := by
    dsimp only [Mconst]
    linarith [abs_nonneg (Real.log C.R), C.hKf, abs_nonneg innerC0, hlogXc_nn]
  have hconst_le : Mconst ≤ (cB / 8) * β₀ ^ pExp ρ := by
    have hdiv := h2
    rw [div_le_div_iff₀ hBp_pos (by positivity)] at hdiv
    linarith
  -- Show `β₀ ≤ C.R / lam`
  have hXi_ge_β : β₀ ≤ (⟨β₀, K₀, h₀, 0, 0⟩ : ChartState).Xi ρ C.R := by
    unfold ChartState.Xi ChartState.lam
    dsimp only
    rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_log C.hR_pos,
      ← Real.log_le_iff_le_exp (mul_pos hβpos (Real.exp_pos _)),
      Real.log_mul hβpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hRlog : -|Real.log C.R| ≤ Real.log C.R := neg_abs_le _
    have hh_le : h₀ ≤ 1 / 4 := (abs_le.mp hh).2
    -- Need `log β₀ + (calW β₀ - B) / 2 + h₀ ≤ log C.R`, i.e. `B / 2 ≥ log β₀ + calW/2 + h₀ - log C.R`
    have hB_half : (cB / 2) * β₀ ^ pExp ρ ≤ chartB ρ β₀ K₀ / 2 := by linarith
    have hbound : Real.log β₀ + calW β₀ / 2 + h₀ - Real.log C.R ≤ (cB / 2) * β₀ ^ pExp ρ := by
      calc Real.log β₀ + calW β₀ / 2 + h₀ - Real.log C.R
          ≤ 3 * Real.log β₀ + Mconst := by
            dsimp only [Mconst]
            linarith [abs_nonneg (Real.log C.R), C.hKf, abs_nonneg innerC0, hlogXc_nn]
        _ ≤ 3 * ((cB / 32) * β₀ ^ pExp ρ) + (cB / 8) * β₀ ^ pExp ρ := by linarith
        _ ≤ (cB / 2) * β₀ ^ pExp ρ := by linarith [mul_pos hcB0 hBp_pos]
    linarith
  -- Now compare `max (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀)) (max 4 β₀) ≤ β₀ ≤ Xi`
  have hcut_le : cutPoint (2 * C.Kf + 3) (refP ν β₀) ≤ β₀ := by
    unfold cutPoint
    have hlogP : Real.log (refP ν β₀) ≤ refP ν β₀ :=
      (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
    have hnum : (2 * C.Kf + 3) * Real.log (refP ν β₀) - innerC0 ≤ (2 * C.Kf + 3 + |innerC0|) * refP ν β₀ := by
      have h1 : (2 * C.Kf + 3) * Real.log (refP ν β₀) ≤ (2 * C.Kf + 3) * refP ν β₀ :=
        mul_le_mul_of_nonneg_left hlogP (by linarith [C.hKf])
      have h2 : -innerC0 ≤ |innerC0| * refP ν β₀ := by
        calc -innerC0 ≤ |innerC0| := neg_le_abs _
          _ ≤ |innerC0| * refP ν β₀ := le_mul_of_one_le_right (abs_nonneg _) (by linarith [hβsc4, hβ_sc, hP_ge_β])
      linarith
    have hdiv : ((2 * C.Kf + 3) * Real.log (refP ν β₀) - innerC0) / refP ν β₀ ≤ 2 * C.Kf + 3 + |innerC0| :=
      (div_le_iff₀ hP0).mpr hnum
    linarith
  refine max_le (max_le (by linarith) hcut_le) (max_le (by linarith [hβsc4, hβ_sc]) le_rfl) |>.trans hXi_ge_β

/-- Exact initial decomposition `y₀m.cutVu = z.1 + Vbase_u` and `y₀m.cutVv = z.2 + Vbase_v`
for `x ≥ 0` when `z.1 = z.2 = 0` on `[Ξ₀, ∞)`. -/
lemma init_cutV_eq_z_add_base {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) {χ : ℝ → ℝ}
    (hχ : IsPhysCutoff C.R χ) {β₀ K₀ k₀ : ℝ} (hβ₀ : βmin ≤ β₀) (hβ₀_pos : 0 < β₀)
    (hK₀_pos : 0 < K₀) (α : Fin 4 → ℝ)
    (hz1_zero : ∀ x ≥ 0, (initStateOfAlpha PF β₀ K₀ hβ₀ α).Xi ρ C.R ≤ x →
      (familyZ PF C β₀ hβ₀ α).1 x = 0)
    (hz2_zero : ∀ x ≥ 0, (initStateOfAlpha PF β₀ K₀ hβ₀ α).Xi ρ C.R ≤ x →
      (familyZ PF C β₀ hβ₀ α).2 x = 0) :
    let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
    let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
    let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
    let lam := y₀m.lam ρ
    let z := familyZ PF C β₀ hβ₀ α
    (∀ x ≥ 0, y₀m.cutVu ν ρ χ Fconst x =
      z.1 x - χ (lam * x) * (1 - χ (lam * x)) * profF ν β₀ x) ∧
    (∀ x ≥ 0, y₀m.cutVv ν ρ χ Tconst x =
      z.2 x - χ (lam * x) * (1 - χ (lam * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x)) := by
  intro Fconst Tconst y₀m lam z
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) PF.hν1
  have hq0 : y₀m.q ≠ 0 := (div_pos hβ₀_pos hK₀_pos).ne'
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_eq : (initStateOfAlpha PF β₀ K₀ hβ₀ α).lam ρ = lam := rfl
  have hq_eq : (initStateOfAlpha PF β₀ K₀ hβ₀ α).q = y₀m.q := rfl
  have hTh_eq : (initStateOfAlpha PF β₀ K₀ hβ₀ α).Theta ρ = y₀m.Theta ρ := rfl
  have hyh_eq : ∀ x, (initStateOfAlpha PF β₀ K₀ hβ₀ α).yh ν x = y₀m.yh ν x := fun _ => rfl
  have hchi_sq_z1 : ∀ x ≥ 0, χ (lam * x) ^ 2 * z.1 x = z.1 x := by
    intro x hx
    rcases le_or_gt ((initStateOfAlpha PF β₀ K₀ hβ₀ α).Xi ρ C.R) x with hge | hlt
    · rw [hz1_zero x hx hge, mul_zero]
    · have hle : |lam * x| ≤ C.R := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx)]
        have hlt' : x < C.R / lam := hlt
        exact (lt_div_iff₀' hlam_pos).mp hlt' |>.le
      rw [hχ.2.2.2.1 (lam * x) hle, one_pow, one_mul]
  have hchi_sq_z2 : ∀ x ≥ 0, χ (lam * x) ^ 2 * z.2 x = z.2 x := by
    intro x hx
    rcases le_or_gt ((initStateOfAlpha PF β₀ K₀ hβ₀ α).Xi ρ C.R) x with hge | hlt
    · rw [hz2_zero x hx hge, mul_zero]
    · have hle : |lam * x| ≤ C.R := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx)]
        have hlt' : x < C.R / lam := hlt
        exact (lt_div_iff₀' hlam_pos).mp hlt' |>.le
      rw [hχ.2.2.2.1 (lam * x) hle, one_pow, one_mul]
  constructor
  · intro x hx
    unfold ChartState.cutVu ChartState.rawZu Fconst familyF0
    dsimp only [y₀m]
    rw [hlam_eq, hq_eq, abs_of_nonneg (mul_nonneg hlam_pos.le hx),
      mul_div_cancel_left₀ x hlam_pos.ne']
    have hcoef : y₀m.q * ν * (ν⁻¹ / y₀m.q) = 1 := by field_simp [hν0.ne', hq0]
    have hcalc : χ (lam * x) * (y₀m.q * ν * (ν⁻¹ / y₀m.q * χ (lam * x) * (profF ν β₀ x + z.1 x)) - profF ν β₀ x) =
        χ (lam * x) ^ 2 * z.1 x - χ (lam * x) * (1 - χ (lam * x)) * profF ν β₀ x := by
      calc _ = χ (lam * x) * ((y₀m.q * ν * (ν⁻¹ / y₀m.q)) * χ (lam * x) * (profF ν β₀ x + z.1 x) - profF ν β₀ x) := by ring
        _ = χ (lam * x) * (1 * χ (lam * x) * (profF ν β₀ x + z.1 x) - profF ν β₀ x) := by rw [hcoef]
        _ = _ := by ring
    change χ (lam * x) * (y₀m.q * ν * (ν⁻¹ / y₀m.q * χ (lam * x) * (profF ν β₀ x + z.1 x)) - profF ν β₀ x) = _
    rw [hcalc, hchi_sq_z1 x hx]
  · intro x hx
    unfold ChartState.cutVv ChartState.rawZv Tconst familyT0
    dsimp only [y₀m]
    rw [hlam_eq, hq_eq, hTh_eq, abs_of_nonneg (mul_nonneg hlam_pos.le hx),
      mul_div_cancel_left₀ x hlam_pos.ne']
    have hyh_def : y₀m.yh ν x = profW ν β₀ x - y₀m.Wh := rfl
    have h1 : y₀m.q * (χ (lam * x) * (y₀m.Theta ρ + (y₀m.yh ν x + z.2 x) / y₀m.q) - y₀m.Theta ρ) -
        profW ν β₀ x + y₀m.Wh =
        χ (lam * x) * z.2 x - (1 - χ (lam * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x) := by
      rw [hyh_def]; field_simp [hq0]; ring
    change χ (lam * x) * (y₀m.q * (χ (lam * x) * (y₀m.Theta ρ + (y₀m.yh ν x + z.2 x) / y₀m.q) - y₀m.Theta ρ) -
      profW ν β₀ x + y₀m.Wh) = _
    rw [h1]
    have h2 : χ (lam * x) * (χ (lam * x) * z.2 x - (1 - χ (lam * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x)) =
        χ (lam * x) ^ 2 * z.2 x - χ (lam * x) * (1 - χ (lam * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x) := by ring
    rw [h2, hchi_sq_z2 x hx]

/-- Gaussian tail bound for any pair of measurable functions vanishing on `(0, X)` with
polynomial envelope `|u x| + |v x| ≤ M * (1 + x) ^ k` (`k ≤ 4`, `a ≥ 1`, `X ≥ 4`). -/
lemma x2Norm_far_tail_bound {a X M : ℝ} (ha : 1 ≤ a) (hX : 4 ≤ X) (hM : 0 ≤ M) (k : ℕ) (hk : k ≤ 4)
    {u v : ℝ → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hvan : ∀ x > 0, x < X → u x = 0 ∧ v x = 0)
    (hbd : ∀ x ≥ X, |u x| + |v x| ≤ M * (1 + x) ^ k) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) ∧
    x2Norm a u v ≤ 4096 * M * Real.exp (-(a * X ^ 2 / 8)) := by
  have ha0 : 0 < a := by linarith
  have hpt_pos : ∀ x > 0, |u x| + |v x| ≤ M * (1 + x) ^ k := by
    intro x hx
    rcases lt_or_ge x X with hlt | hge
    · obtain ⟨hu0, hv0⟩ := hvan x hx hlt
      rw [hu0, hv0, abs_zero, add_zero]; positivity
    · exact hbd x hge
  have hmem_of : ∀ {w : ℝ → ℝ}, Measurable w → (∀ x > 0, |w x| ≤ M * (1 + x) ^ k) →
      MemLp (fun x => (w x : ℂ)) 2 (ouMeasure a) := by
    intro w hw_m hw_bd
    let w' : ℝ → ℝ := (Ioi (0 : ℝ)).piecewise w 0
    have hw'_m : Measurable w' := Measurable.piecewise measurableSet_Ioi hw_m measurable_const
    have hmem' : MemLp (fun x => (w' x : ℂ)) 2 (ouMeasure a) :=
      memLp_ouMeasure_of_poly_bound ha0 k hw'_m fun x hx => by
        dsimp only [w', Set.piecewise]
        split_ifs with h
        · exact hw_bd x h
        · rw [Pi.zero_apply, abs_zero]; positivity
    refine hmem'.ae_eq ?_
    filter_upwards [ouMeasure_ae_pos a] with x hx
    dsimp only [w', Set.piecewise]
    simp only [mem_Ioi.mpr hx, ↓reduceIte]
  have hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) :=
    hmem_of hu_m fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hpt_pos x hx)
  have hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) :=
    hmem_of hv_m fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hpt_pos x hx)
  refine ⟨hmu, hmv, ?_⟩
  obtain ⟨htail_int, htail_le⟩ := gaussian_far_tail_poly ha hX (2 * k) (by omega)
  have hsq_le_pt : ∀ x > X, (u x ^ 2 + v x ^ 2) * gw a x ≤ M ^ 2 * ((1 + x) ^ (2 * k) * gw a x) := by
    intro x hx
    have h1 := hbd x hx.le
    have h2 : u x ^ 2 + v x ^ 2 ≤ (|u x| + |v x|) ^ 2 := by
      have : u x ^ 2 + v x ^ 2 = |u x| ^ 2 + |v x| ^ 2 := by simp [sq_abs]
      nlinarith [abs_nonneg (u x), abs_nonneg (v x)]
    have h3 : (|u x| + |v x|) ^ 2 ≤ (M * (1 + x) ^ k) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) h1 2
    have h4 : (M * (1 + x) ^ k) ^ 2 = M ^ 2 * (1 + x) ^ (2 * k) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    calc (u x ^ 2 + v x ^ 2) * gw a x
        ≤ (M ^ 2 * (1 + x) ^ (2 * k)) * gw a x :=
          mul_le_mul_of_nonneg_right (h2.trans (h3.trans_eq h4)) (gw_pos a x).le
      _ = M ^ 2 * ((1 + x) ^ (2 * k) * gw a x) := by ring
  have hmeas_sq : Measurable (fun x => (u x ^ 2 + v x ^ 2) * gw a x) :=
    ((hu_m.pow_const 2).add (hv_m.pow_const 2)).mul (continuous_gw a).measurable
  -- `Ioi 0 = Ioc 0 X ∪ Ioi X` (ae equal to `Ioi X` on the integrand since `u = v = 0` on `Ioo 0 X`)
  have hIoi_eq : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x =
      ∫ x in Ioi X, (u x ^ 2 + v x ^ 2) * gw a x := by
    have hsub : Ioi X ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith)
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet hsub ?_
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ X := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hneX hx
    have hlt : x < X := lt_of_le_of_ne (not_lt.mp hx.2) hneX
    obtain ⟨hu0, hv0⟩ := hvan x hx.1 hlt
    rw [hu0, hv0]; ring
  have hint_sq : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi X) := by
    refine (htail_int.const_mul (M ^ 2)).mono' hmeas_sq.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
    exact hsq_le_pt x hx
  have hint_le : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤
      (4096 * M * Real.exp (-(a * X ^ 2 / 8))) ^ 2 := by
    rw [hIoi_eq]
    have h1 : ∫ x in Ioi X, (u x ^ 2 + v x ^ 2) * gw a x ≤
        M ^ 2 * (256 * ((8 : ℕ).factorial : ℝ) * Real.exp (-(a * X ^ 2 / 4))) := by
      calc ∫ x in Ioi X, (u x ^ 2 + v x ^ 2) * gw a x
          ≤ ∫ x in Ioi X, M ^ 2 * ((1 + x) ^ (2 * k) * gw a x) :=
            setIntegral_mono_on hint_sq (htail_int.const_mul (M ^ 2)) measurableSet_Ioi hsq_le_pt
        _ = M ^ 2 * ∫ x in Ioi X, (1 + x) ^ (2 * k) * gw a x := integral_const_mul _ _
        _ ≤ M ^ 2 * (256 * ((8 : ℕ).factorial : ℝ) * Real.exp (-(a * X ^ 2 / 4))) :=
            mul_le_mul_of_nonneg_left htail_le (sq_nonneg M)
    have hfac : (256 * ((8 : ℕ).factorial : ℝ)) ≤ 4096 ^ 2 := by
      norm_num [Nat.factorial]
    have hexp_sq : Real.exp (-(a * X ^ 2 / 8)) ^ 2 = Real.exp (-(a * X ^ 2 / 4)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc ∫ x in Ioi X, (u x ^ 2 + v x ^ 2) * gw a x
        ≤ M ^ 2 * (256 * ((8 : ℕ).factorial : ℝ) * Real.exp (-(a * X ^ 2 / 4))) := h1
      _ ≤ M ^ 2 * (4096 ^ 2 * Real.exp (-(a * X ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le) (sq_nonneg M)
      _ = (4096 * M * Real.exp (-(a * X ^ 2 / 8))) ^ 2 := by
          rw [mul_pow, mul_pow, hexp_sq]; ring
  unfold x2Norm
  calc √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)
      ≤ √((4096 * M * Real.exp (-(a * X ^ 2 / 8))) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = 4096 * M * Real.exp (-(a * X ^ 2 / 8)) :=
        Real.sqrt_sq (by positivity)

/-- Derivative of a physical cutoff `χ` is globally bounded on `ℝ`. -/
lemma isPhysCutoff_deriv_bdd {R : ℝ} (hR : 0 < R) {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ Cχ : ℝ, 1 ≤ Cχ ∧ ∀ t : ℝ, |deriv χ t| ≤ Cχ := by
  have hc : Continuous (deriv χ) := hχ.1.continuous_deriv (by norm_num)
  have hcomp : IsCompact (Icc (-(2 * R)) (2 * R)) := isCompact_Icc
  have hne : (Icc (-(2 * R)) (2 * R)).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMaxOn hne hc.abs.continuousOn
  refine ⟨max 1 |deriv χ t₀|, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-(2 * R)) (2 * R)
  · exact (ht₀ ht).trans (le_max_right _ _)
  · have hfar : 2 * R < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hfar] with s hs
      exact hχ.2.2.2.2 s (le_of_lt hs)
    have hd0 : deriv χ t = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [hd0, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)

set_option maxHeartbeats 800000 in
/-- Initial Gaussian tail bounds for `(1 - χ(λ₀·)) F_a`, `Vbase`, and `dilOp Vbase` at `y₀m`. -/
theorem init_tail_x2Norm_bounds {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) :
    ∃ βt : ℝ, Φ.β₁ ≤ βt ∧
      ∀ (β₀ K₀ h₀ k₀ : ℝ) (_hβ₀ : Φ.β₁ ≤ β₀),
        βt ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → |h₀| ≤ 1 / 4 →
        let y₀m : ChartState := ⟨β₀, K₀, h₀, k₀, 0⟩
        let a₀ := refA ν β₀
        let P₀ := refP ν β₀
        let lam := y₀m.lam ρ
        let G1u : ℝ → ℝ := fun x => (1 - χ (lam * x)) * refFaU ν β₀ x
        let G1v : ℝ → ℝ := fun x => (1 - χ (lam * x)) * refFaV ν β₀ x
        let Vbu : ℝ → ℝ := fun x => -(χ (lam * x) * (1 - χ (lam * x)) * profF ν β₀ x)
        let Vbv : ℝ → ℝ := fun x => -(χ (lam * x) * (1 - χ (lam * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x))
        max (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀)) (max 4 β₀) ≤ y₀m.Xi ρ C.R ∧
        MemLp (fun x => (G1u x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (G1v x : ℂ)) 2 (ouMeasure a₀) ∧
        x2Norm a₀ G1u G1v ≤ β₀ ^ (-(20 : ℝ)) ∧
        MemLp (fun x => (Vbu x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (Vbv x : ℂ)) 2 (ouMeasure a₀) ∧
        x2Norm a₀ Vbu Vbv ≤ β₀ ^ (-(20 : ℝ)) ∧
        MemLp (fun x => (dilOp Vbu x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (dilOp Vbv x : ℂ)) 2 (ouMeasure a₀) ∧
        x2Norm a₀ (dilOp Vbu) (dilOp Vbv) ≤ β₀ ^ (-(20 : ℝ)) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hKm0 : 0 < C.Kminus := C.hKminus_pos
  obtain ⟨Ncol, βcol, hβcol_min, hcol⟩ := filteredprepv6_columns_final Φ C
  obtain ⟨βX, hβX4, hXi⟩ := init_Xi_large hν1 hν2 hρ C
  obtain ⟨βsc, _, hsc⟩ := ref_scale_bounds
  obtain ⟨βfg, _, hfg⟩ := profF_global_upper
  obtain ⟨βD, _, hD⟩ := refDepth_bounds
  obtain ⟨βode, _, hode⟩ := prof_physODE_and_smooth
  obtain ⟨Cχ, hCχ1, hCχ⟩ := isPhysCutoff_deriv_bdd C.hR_pos hχ
  have hCχ0 : 0 < Cχ := by linarith
  have hR0 : 0 < C.R := C.hR_pos
  -- Upper constant for `q * Θ = ρ * B ≤ C_B * β^p`
  set CB : ℝ := ρ * ((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ)
  have hCB0 : 0 < CB := mul_pos hρ0 (Real.rpow_pos_of_pos (by positivity) _)
  -- Polynomial/exponential decay `M_env(β) * exp(-β^2 / 8) ≤ β^{-20}`
  let Mpoly : PosPoly := PosPoly.add
    ((PosPoly.const (4096 * (4 * C.R * Cχ + 10)) (by positivity)).mul
      (Ncol.mul (PosPoly.linear 1 2 one_pos (by norm_num))))
    (PosPoly.const (4096 * (4 * C.R * Cχ + 10) * (CB + 50)) (by positivity))
  have htexp : Tendsto (fun β : ℝ => Mpoly.eval (3 * Real.log β) * β ^ (pExp ρ + 22) *
      Real.exp (-(β ^ 2 / 8))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => Mpoly.eval (3 * Real.log β) * β ^ (-(1 : ℝ))) atTop (𝓝 0) :=
      PosPoly.tendsto_eval_three_log_mul_rpow_neg Mpoly one_pos
    have h2 : Tendsto (fun β : ℝ => β ^ (pExp ρ + 23) * Real.exp (-(β ^ 2 / 8))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => t ^ (pExp ρ + 23) / Real.exp t) atTop (𝓝 0) :=
        (isLittleO_rpow_exp_atTop (pExp ρ + 23)).tendsto_div_nhds_zero
      have h4 : Tendsto (fun β : ℝ => (8 : ℝ) ^ (pExp ρ + 23) *
          ((β * (8 : ℝ)⁻¹) ^ (pExp ρ + 23) / Real.exp (β * (8 : ℝ)⁻¹))) atTop (𝓝 0) := by
        have hcomp := (h3.comp (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < (8 : ℝ)⁻¹))).const_mul ((8 : ℝ) ^ (pExp ρ + 23))
        simpa only [Function.comp_def, id_eq, mul_zero] using hcomp
      refine squeeze_zero' ?_ ?_ h4
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ; positivity
      · filter_upwards [eventually_ge_atTop (16 : ℝ)] with β hβ
        have hβpos : 0 < β := by linarith
        have hsq : β * (8 : ℝ)⁻¹ ≤ β ^ 2 / 8 := by nlinarith
        have hexp : Real.exp (-(β ^ 2 / 8)) ≤ Real.exp (-(β * (8 : ℝ)⁻¹)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hpow : (8 : ℝ) ^ (pExp ρ + 23) * (β * (8 : ℝ)⁻¹) ^ (pExp ρ + 23) = β ^ (pExp ρ + 23) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
        calc β ^ (pExp ρ + 23) * Real.exp (-(β ^ 2 / 8))
            ≤ β ^ (pExp ρ + 23) * Real.exp (-(β * (8 : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hexp (Real.rpow_pos_of_pos hβpos _).le
          _ = β ^ (pExp ρ + 23) / Real.exp (β * (8 : ℝ)⁻¹) := by rw [Real.exp_neg, div_eq_mul_inv]
          _ = (8 : ℝ) ^ (pExp ρ + 23) * ((β * (8 : ℝ)⁻¹) ^ (pExp ρ + 23) / Real.exp (β * (8 : ℝ)⁻¹)) := by
              rw [← mul_div_assoc, hpow]
    have hprod : Tendsto (fun β : ℝ => (Mpoly.eval (3 * Real.log β) * β ^ (-(1 : ℝ))) *
        (β ^ (pExp ρ + 23) * Real.exp (-(β ^ 2 / 8)))) atTop (𝓝 0) := by
      simpa using h1.mul h2
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβpos : 0 < β := by linarith
    have hrp : β ^ (-(1 : ℝ)) * β ^ (pExp ρ + 23) = β ^ (pExp ρ + 22) := by
      rw [← Real.rpow_add hβpos]; congr 1; ring
    calc (Mpoly.eval (3 * Real.log β) * β ^ (-(1 : ℝ))) * (β ^ (pExp ρ + 23) * Real.exp (-(β ^ 2 / 8)))
        = Mpoly.eval (3 * Real.log β) * (β ^ (-(1 : ℝ)) * β ^ (pExp ρ + 23)) * Real.exp (-(β ^ 2 / 8)) := by ring
      _ = Mpoly.eval (3 * Real.log β) * β ^ (pExp ρ + 22) * Real.exp (-(β ^ 2 / 8)) := by rw [hrp]
  obtain ⟨βe, hβe⟩ := eventually_atTop.mp (htexp.eventually (Iic_mem_nhds one_pos))
  let βt : ℝ := max (max (max Φ.β₁ βcol) (max βX βsc)) (max (max βfg βD) (max βode βe))
  refine ⟨βt, ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
    fun β₀ K₀ h₀ k₀ hβ₀ hge hKlo hKhi hh => ?_⟩
  have hβ_col : βcol ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hge)
  have hβ_X : βX ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hge)
  have hβ_sc : βsc ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hge)
  have hβ_fg : βfg ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hge)
  have hβ_D : βD ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hge)
  have hβ_ode : βode ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hge)
  have hβ_e : βe ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hge)
  have hscb := hsc ν ⟨hν1, hν2.le⟩ β₀ hβ_sc
  have hβ4 : 4 < β₀ := lt_of_lt_of_le hβX4 hβ_X
  have hβpos : 0 < β₀ := by linarith
  have ha1 : 1 ≤ refA ν β₀ := by linarith [hscb.1]
  have ha0 : 0 < refA ν β₀ := by linarith
  have hP0 : 0 < refP ν β₀ := by linarith [hscb.1, hscb.2.2.2.2.2.2.1]
  have hP_le : refP ν β₀ ≤ 2 * β₀ * refA ν β₀ := hscb.2.2.2.2.1
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le hKm0 hKlo
  have hcol_pt := (hcol β₀ hβ₀ hβ_col).2.1
  have hfg_pt := hfg ν ⟨hν1, hν2.le⟩ β₀ hβ_fg
  have hD_pt := hD ν ⟨hν1, hν2.le⟩ β₀ hβ_D
  have hode_pt := hode ν ⟨hν1, hν2.le⟩ β₀ hβ_ode
  let y₀m : ChartState := ⟨β₀, K₀, h₀, k₀, 0⟩
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let lam := y₀m.lam ρ
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hXi_ge : max (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀)) (max 4 β₀) ≤ y₀m.Xi ρ C.R :=
    hXi β₀ K₀ h₀ hβ_X hKlo hKhi hh
  have hXi4 : 4 ≤ y₀m.Xi ρ C.R := (le_max_left 4 β₀).trans ((le_max_right _ _).trans hXi_ge)
  have hXiβ : β₀ ≤ y₀m.Xi ρ C.R := (le_max_right 4 β₀).trans ((le_max_right _ _).trans hXi_ge)
  -- Exponential factor comparison: `exp(-(a₀ * Xi^2 / 8)) ≤ exp(-(β₀^2 / 8))`
  have hexp_le : Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8)) ≤ Real.exp (-(β₀ ^ 2 / 8)) := by
    apply Real.exp_le_exp.mpr
    have hsq : β₀ ^ 2 ≤ (y₀m.Xi ρ C.R) ^ 2 := by nlinarith only [hXiβ, hβpos]
    have hsq2 : β₀ ^ 2 ≤ a₀ * (y₀m.Xi ρ C.R) ^ 2 := by nlinarith only [hsq, ha1, sq_nonneg (y₀m.Xi ρ C.R)]
    linarith only [hsq2]
  have hMpoly_exp : Mpoly.eval a₀ * β₀ ^ (pExp ρ + 2) * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8)) ≤
      β₀ ^ (-(20 : ℝ)) := by
    have hmono : Mpoly.eval a₀ ≤ Mpoly.eval (3 * Real.log β₀) := Mpoly.eval_mono ha0.le hscb.2.2.1
    have h1 := hβe β₀ hβ_e
    have hMpoly_nn : 0 ≤ Mpoly.eval (3 * Real.log β₀) :=
      (Mpoly.eval_pos (by linarith [hscb.1, hscb.2.2.1])).le
    have h2 : Mpoly.eval a₀ * β₀ ^ (pExp ρ + 22) * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8)) ≤ 1 := by
      calc Mpoly.eval a₀ * β₀ ^ (pExp ρ + 22) * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8))
          ≤ Mpoly.eval (3 * Real.log β₀) * β₀ ^ (pExp ρ + 22) * Real.exp (-(β₀ ^ 2 / 8)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmono (Real.rpow_pos_of_pos hβpos _).le)
              hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ 1 := h1
    have hpow : β₀ ^ (pExp ρ + 2) = β₀ ^ (pExp ρ + 22) * β₀ ^ (-(20 : ℝ)) := by
      rw [← Real.rpow_add hβpos]; congr 1; ring
    calc Mpoly.eval a₀ * β₀ ^ (pExp ρ + 2) * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8))
        = (Mpoly.eval a₀ * β₀ ^ (pExp ρ + 22) * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8))) *
            β₀ ^ (-(20 : ℝ)) := by rw [hpow]; ring
      _ ≤ 1 * β₀ ^ (-(20 : ℝ)) := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hβpos _).le
      _ = β₀ ^ (-(20 : ℝ)) := one_mul _
  -- Common envelope constant `M_env` for all three tail functions
  set M_env : ℝ := (4 * C.R * Cχ + 10) * (Ncol.eval a₀ * P₀ + CB * β₀ ^ pExp ρ + 50 * β₀)
  have hNcol_nn : 0 ≤ Ncol.eval a₀ := (Ncol.eval_pos ha0.le).le
  have hM_env_nn : 0 ≤ M_env := by positivity
  have hM_env_le : 4096 * M_env ≤ Mpoly.eval a₀ * β₀ ^ (pExp ρ + 2) := by
    have hMpoly_eval : Mpoly.eval a₀ =
        4096 * (4 * C.R * Cχ + 10) * (Ncol.eval a₀ * (1 + 2 * a₀)) +
        4096 * (4 * C.R * Cχ + 10) * (CB + 50) := by
      dsimp only [Mpoly]
      rw [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const,
        PosPoly.eval_const, PosPoly.eval_linear]
    have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
    have hβ_ge1 : (1 : ℝ) ≤ β₀ := by linarith
    have hβ_le_p2 : β₀ ≤ β₀ ^ (pExp ρ + 2) := by
      calc β₀ = β₀ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ β₀ ^ (pExp ρ + 2) := Real.rpow_le_rpow_of_exponent_le hβ_ge1 (by linarith)
    have hβp_le_p2 : β₀ ^ pExp ρ ≤ β₀ ^ (pExp ρ + 2) :=
      Real.rpow_le_rpow_of_exponent_le hβ_ge1 (by linarith)
    have hP_le' : P₀ ≤ (1 + 2 * a₀) * β₀ ^ (pExp ρ + 2) := by
      have h1 : 2 * β₀ * a₀ ≤ (1 + 2 * a₀) * β₀ := by nlinarith only [hβpos]
      have h2 : (1 + 2 * a₀) * β₀ ≤ (1 + 2 * a₀) * β₀ ^ (pExp ρ + 2) :=
        mul_le_mul_of_nonneg_left hβ_le_p2 (by linarith only [ha0])
      exact hP_le.trans (h1.trans h2)
    rw [hMpoly_eval]
    dsimp only [M_env]
    have hK_nn : 0 ≤ 4096 * (4 * C.R * Cχ + 10) := by positivity
    have h1 : Ncol.eval a₀ * P₀ ≤ Ncol.eval a₀ * (1 + 2 * a₀) * β₀ ^ (pExp ρ + 2) := by
      have := mul_le_mul_of_nonneg_left hP_le' hNcol_nn; linarith only [this]
    have h2 : CB * β₀ ^ pExp ρ + 50 * β₀ ≤ (CB + 50) * β₀ ^ (pExp ρ + 2) := by
      nlinarith only [hCB0, hβp_le_p2, hβ_le_p2]
    have h3 : Ncol.eval a₀ * P₀ + CB * β₀ ^ pExp ρ + 50 * β₀ ≤
        (Ncol.eval a₀ * (1 + 2 * a₀) + (CB + 50)) * β₀ ^ (pExp ρ + 2) := by linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 hK_nn
    linarith only [h4]
  have h4096_le : 4096 * M_env * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8)) ≤ β₀ ^ (-(20 : ℝ)) :=
    (mul_le_mul_of_nonneg_right hM_env_le (Real.exp_pos _).le).trans hMpoly_exp
  -- Smoothness & pointwise bounds on `[Xi, ∞)`
  have hχ_c : Continuous (fun x => χ (lam * x)) := hχ.1.continuous.comp (continuous_const.mul continuous_id)
  have hFaU_c : Continuous (refFaU ν β₀) := by
    unfold refFaU
    have hf'c : Continuous (profF' ν β₀) := by
      have : profF' ν β₀ = deriv (profF ν β₀) := funext fun x => (hode_pt.1 x).1.deriv.symm
      rw [this]; exact hode_pt.2.1.continuous_deriv (by norm_num)
    exact (continuous_id.mul hf'c).neg
  have hFaV_c : Continuous (refFaV ν β₀) := by
    unfold refFaV
    have hw'c : Continuous (profW' ν β₀) := by
      have : profW' ν β₀ = deriv (profW ν β₀) := funext fun x => (hode_pt.1 x).2.2.1.deriv.symm
      rw [this]; exact hode_pt.2.2.continuous_deriv (by norm_num)
    exact (continuous_id.mul hw'c).neg.sub continuous_const
  -- (A) `G1 = (1 - χ(lam * x)) * F_a`
  let G1u : ℝ → ℝ := fun x => (1 - χ (lam * x)) * refFaU ν β₀ x
  let G1v : ℝ → ℝ := fun x => (1 - χ (lam * x)) * refFaV ν β₀ x
  have hG1 : MemLp (fun x => (G1u x : ℂ)) 2 (ouMeasure a₀) ∧
      MemLp (fun x => (G1v x : ℂ)) 2 (ouMeasure a₀) ∧
      x2Norm a₀ G1u G1v ≤ 4096 * M_env * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8)) := by
    refine x2Norm_far_tail_bound ha1 hXi4 hM_env_nn 1 (by norm_num)
      ((continuous_const.sub hχ_c).mul hFaU_c).measurable
      ((continuous_const.sub hχ_c).mul hFaV_c).measurable
      (fun x hx0 hxlt => ?_) (fun x hxge => ?_)
    · have hle : |lam * x| ≤ C.R := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx0.le)]
        exact ((lt_div_iff₀' hlam_pos).mp hxlt).le
      have h1 : 1 - χ (lam * x) = 0 := by rw [hχ.2.2.2.1 _ hle, sub_self]
      exact ⟨by dsimp only [G1u]; rw [h1, zero_mul], by dsimp only [G1v]; rw [h1, zero_mul]⟩
    · have hx0 : 0 ≤ x := by linarith
      have h1χ : |1 - χ (lam * x)| ≤ 1 := by
        have hb := hχ.2.2.1 (lam * x); rw [abs_le]; constructor <;> linarith
      have hfa := hcol_pt x hx0
      have hbound : |G1u x| + |G1v x| ≤ Ncol.eval a₀ * P₀ * (1 + x) := by
        dsimp only [G1u, G1v]
        rw [abs_mul, abs_mul]
        calc |1 - χ (lam * x)| * |refFaU ν β₀ x| + |1 - χ (lam * x)| * |refFaV ν β₀ x|
            ≤ 1 * |refFaU ν β₀ x| + 1 * |refFaV ν β₀ x| :=
              add_le_add (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _))
                (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _))
          _ = |refFaU ν β₀ x| + |refFaV ν β₀ x| := by ring
          _ ≤ Ncol.eval a₀ * P₀ * (1 + x) := hfa
      have hNle : Ncol.eval a₀ * P₀ ≤ M_env := by
        dsimp only [M_env]
        have hK1 : 1 ≤ 4 * C.R * Cχ + 10 := by nlinarith only [hR0, hCχ1]
        have hpos1 : 0 ≤ Ncol.eval a₀ * P₀ := by positivity
        have hCBp : 0 < CB * β₀ ^ pExp ρ := mul_pos hCB0 (Real.rpow_pos_of_pos hβpos (pExp ρ))
        nlinarith only [hK1, hpos1, hCBp, hβpos]
      rw [pow_one]
      exact hbound.trans (mul_le_mul_of_nonneg_right hNle (by linarith))
  -- Pointwise bounds on `f`, `q Θ + y_h` for `x ≥ Xi`
  have hB_hi : y₀m.q * y₀m.Theta ρ ≤ CB * β₀ ^ pExp ρ := by
    rw [q_mul_Theta_eq hρ hβpos hK0_pos]
    have h1 := (Dyn.V.chartB_bounds hρ hKm0 (by linarith : C.Kminus / 2 ≤ K₀) hKhi hβpos).2
    have h2 : (β₀ / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ =
        ((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ) * β₀ ^ pExp ρ := by
      rw [Real.div_rpow hβpos.le (by positivity), Real.rpow_neg (by positivity)]; ring
    have h3 : (ρ : ℝ) * y₀m.B ρ ≤ (ρ : ℝ) * (((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ) * β₀ ^ pExp ρ) :=
      mul_le_mul_of_nonneg_left (h1.trans_eq h2) hρ0.le
    dsimp only [CB]; linarith
  have hWh_bd : |y₀m.Wh| ≤ 4 * Real.log β₀ + 1 := by
    unfold ChartState.Wh calW
    dsimp only [y₀m]
    have hlogβ_pos : 0 < Real.log β₀ := by linarith [hscb.1, hscb.2.2.1]
    have hll : |Real.log (Real.log β₀)| ≤ Real.log β₀ := by
      rw [abs_le]
      have h1 : Real.log (Real.log β₀) ≤ Real.log β₀ :=
        (Real.log_le_sub_one_of_pos hlogβ_pos).trans (by linarith)
      have h2 : 1 ≤ Real.log β₀ := by
        have h3 : 4 ≤ β₀ := by linarith
        have h4 : Real.exp 1 ≤ β₀ := (Real.exp_one_lt_d9.le).trans (by linarith)
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) h4
      have h3 : 0 ≤ Real.log (Real.log β₀) := Real.log_nonneg h2
      constructor <;> linarith
    have h1 := abs_add_le (2 * Real.log β₀ + 2 * Real.log (Real.log β₀)) (2 * h₀)
    have h2 := abs_add_le (2 * Real.log β₀) (2 * Real.log (Real.log β₀))
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hlogβ_pos] at h2
    linarith
  have hTbase_bd : ∀ x ≥ y₀m.Xi ρ C.R,
      |profF ν β₀ x| ≤ 1 + x ∧
      |y₀m.q * y₀m.Theta ρ + y₀m.yh ν x| ≤ (CB * β₀ ^ pExp ρ + 20 * β₀) * (1 + x) := by
    intro x hx
    have hx4 : 4 ≤ x := hXi4.trans hx
    have hx2 : 2 ≤ x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 ≤ x := by linarith
    constructor
    · have hf1 := (hfg_pt.1 x hx0).1
      have hf2 := hfg_pt.2.1 x hx2
      have hf3 : (1 + x) ^ (refMu ν β₀ / refA ν β₀) ≤ 1 + x := by
        calc (1 + x) ^ (refMu ν β₀ / refA ν β₀)
            ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hfg_pt.2.2.2])
          _ = 1 + x := Real.rpow_one _
      rw [abs_of_pos hf1]; exact hf2.trans hf3
    · have hw := hD_pt.2.2.2.2.2 x hx1
      have hw_abs : |profW ν β₀ x| ≤ 2 * Real.log P₀ + 2 * Real.log (1 + x) + 10 := by
        have h1 := abs_le.mp hw
        have hlogP_nn : 0 ≤ Real.log P₀ := Real.log_nonneg (by linarith [hscb.1, hscb.2.2.2.2.2.2.1])
        have hlogx_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
        rw [abs_le]; constructor <;> linarith
      have hlogP_le : Real.log P₀ ≤ 2 * β₀ := by
        have h1 : P₀ ≤ 2 * β₀ * (3 * Real.log β₀) := by
          have := mul_le_mul_of_nonneg_left hscb.2.2.1 (by positivity : 0 ≤ 2 * β₀); linarith
        have h2 : Real.log P₀ ≤ Real.log (6 * β₀ ^ 2) := by
          apply Real.log_le_log hP0
          have hlb : Real.log β₀ ≤ β₀ := (Real.log_le_sub_one_of_pos hβpos).trans (by linarith)
          nlinarith
        have h3 : Real.log (6 * β₀ ^ 2) ≤ 2 * β₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          have hlog6 : Real.log 6 ≤ 2 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
            simp [Finset.sum_range_succ, Nat.factorial] at h4; linarith
          have hlb : Real.log β₀ ≤ β₀ / 2 := by
            have := Real.log_le_sub_one_of_pos (show 0 < β₀ / 2 by linarith)
            have h2' : Real.log (β₀ / 2) = Real.log β₀ - Real.log 2 := Real.log_div hβpos.ne' two_pos.ne'
            have hlog2 : Real.log 2 ≤ 1 := by
              rw [Real.log_le_iff_le_exp two_pos]; linarith [Real.add_one_le_exp (1 : ℝ)]
            linarith
          push_cast; linarith
        exact h2.trans h3
      have hlogx_le : Real.log (1 + x) ≤ 1 + x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlogβ_le : Real.log β₀ ≤ β₀ := (Real.log_le_sub_one_of_pos hβpos).trans (by linarith)
      have hqTh_nn : 0 ≤ y₀m.q * y₀m.Theta ρ := by
        rw [q_mul_Theta_eq hρ hβpos hK0_pos]
        exact mul_nonneg hρ0.le (B_pos_of_pos hρ hβpos hK0_pos).le
      have htri : |y₀m.q * y₀m.Theta ρ + y₀m.yh ν x| ≤
          |y₀m.q * y₀m.Theta ρ| + |profW ν β₀ x| + |y₀m.Wh| := by
        unfold ChartState.yh
        have h1 := abs_add_le (y₀m.q * y₀m.Theta ρ) (profW ν β₀ x - y₀m.Wh)
        have h2 := abs_sub (profW ν β₀ x) y₀m.Wh
        linarith
      rw [abs_of_nonneg hqTh_nn] at htri
      have hsum : y₀m.q * y₀m.Theta ρ + |profW ν β₀ x| + |y₀m.Wh| ≤
          CB * β₀ ^ pExp ρ + 8 * β₀ + 11 + 2 * (1 + x) := by linarith
      have h1x : 1 ≤ 1 + x := by linarith
      calc |y₀m.q * y₀m.Theta ρ + y₀m.yh ν x|
          ≤ CB * β₀ ^ pExp ρ + 8 * β₀ + 11 + 2 * (1 + x) := htri.trans hsum
        _ ≤ (CB * β₀ ^ pExp ρ + 18 * β₀) * (1 + x) + 2 * (1 + x) := by
            have hBp : 0 < β₀ ^ pExp ρ := Real.rpow_pos_of_pos hβpos (pExp ρ)
            have hCBp : 0 < CB * β₀ ^ pExp ρ := mul_pos hCB0 hBp
            have : CB * β₀ ^ pExp ρ + 8 * β₀ + 11 ≤ (CB * β₀ ^ pExp ρ + 18 * β₀) * (1 + x) := by
              nlinarith only [h1x, hCBp, hβpos, hβ4]
            linarith only [this]
        _ ≤ (CB * β₀ ^ pExp ρ + 20 * β₀) * (1 + x) := by nlinarith only [h1x, hβ4]
  -- (B) `Vbase`
  let Vbu : ℝ → ℝ := fun x => -(χ (lam * x) * (1 - χ (lam * x)) * profF ν β₀ x)
  let Vbv : ℝ → ℝ := fun x => -(χ (lam * x) * (1 - χ (lam * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x))
  have hVbu_c : Continuous Vbu := ((hχ_c.mul (continuous_const.sub hχ_c)).mul hode_pt.2.1.continuous).neg
  have hVbv_c : Continuous Vbv :=
    ((hχ_c.mul (continuous_const.sub hχ_c)).mul
      (continuous_const.add (hode_pt.2.2.continuous.sub continuous_const))).neg
  have hVb : MemLp (fun x => (Vbu x : ℂ)) 2 (ouMeasure a₀) ∧
      MemLp (fun x => (Vbv x : ℂ)) 2 (ouMeasure a₀) ∧
      x2Norm a₀ Vbu Vbv ≤ 4096 * M_env * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8)) := by
    refine x2Norm_far_tail_bound ha1 hXi4 hM_env_nn 1 (by norm_num)
      hVbu_c.measurable hVbv_c.measurable (fun x hx0 hxlt => ?_) (fun x hxge => ?_)
    · have hle : |lam * x| ≤ C.R := by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx0.le)]
        exact ((lt_div_iff₀' hlam_pos).mp hxlt).le
      have h1 : 1 - χ (lam * x) = 0 := by rw [hχ.2.2.2.1 _ hle, sub_self]
      exact ⟨by dsimp only [Vbu]; rw [h1, mul_zero, zero_mul, neg_zero],
        by dsimp only [Vbv]; rw [h1, mul_zero, zero_mul, neg_zero]⟩
    · have hχ_bd : |χ (lam * x) * (1 - χ (lam * x))| ≤ 1 := by
        have hb := hχ.2.2.1 (lam * x)
        rw [abs_of_nonneg (mul_nonneg hb.1 (by linarith))]
        nlinarith
      obtain ⟨hf_b, hT_b⟩ := hTbase_bd x hxge
      dsimp only [Vbu, Vbv]
      rw [abs_neg, abs_neg,
        abs_mul (χ (lam * x) * (1 - χ (lam * x))) (profF ν β₀ x),
        abs_mul (χ (lam * x) * (1 - χ (lam * x))) (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x)]
      have h1 : |χ (lam * x) * (1 - χ (lam * x))| * |profF ν β₀ x| ≤ 1 + x :=
        (mul_le_mul_of_nonneg_right hχ_bd (abs_nonneg _)).trans (by rw [one_mul]; exact hf_b)
      have h2 : |χ (lam * x) * (1 - χ (lam * x))| * |y₀m.q * y₀m.Theta ρ + y₀m.yh ν x| ≤
          (CB * β₀ ^ pExp ρ + 20 * β₀) * (1 + x) :=
        (mul_le_mul_of_nonneg_right hχ_bd (abs_nonneg _)).trans (by rw [one_mul]; exact hT_b)
      have hcoef : 1 + (CB * β₀ ^ pExp ρ + 20 * β₀) ≤ M_env := by
        dsimp only [M_env]
        have hK1 : 10 ≤ 4 * C.R * Cχ + 10 := by nlinarith only [hR0, hCχ1]
        have hNnn : 0 ≤ Ncol.eval a₀ * P₀ := by positivity
        have hCBp : 0 < CB * β₀ ^ pExp ρ := mul_pos hCB0 (Real.rpow_pos_of_pos hβpos (pExp ρ))
        nlinarith only [hK1, hNnn, hCBp, hβpos, hβ4]
      rw [pow_one]
      have hsum : |χ (lam * x) * (1 - χ (lam * x))| * |profF ν β₀ x| +
          |χ (lam * x) * (1 - χ (lam * x))| * |y₀m.q * y₀m.Theta ρ + y₀m.yh ν x| ≤
          (1 + (CB * β₀ ^ pExp ρ + 20 * β₀)) * (1 + x) := by linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right hcoef (by linarith))
  -- (C) `dilOp Vbase`
  have hd_g : ∀ x : ℝ, HasDerivAt (fun t => χ (lam * t) * (1 - χ (lam * t)))
      ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam) x := fun x => by
    have h1 : HasDerivAt (fun t => χ (lam * t)) (deriv χ (lam * x) * lam) x :=
      ((hχ.1.differentiable (by norm_num) (lam * x)).hasDerivAt).comp x
        (by simpa using (hasDerivAt_id x).const_mul lam)
    have h2 : HasDerivAt (fun t => 1 - χ (lam * t)) (-(deriv χ (lam * x) * lam)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub h1 |>.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hd_Vbu : ∀ x : ℝ, dilOp Vbu x =
      x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam * profF ν β₀ x +
        χ (lam * x) * (1 - χ (lam * x)) * profF' ν β₀ x) := fun x => by
    unfold dilOp
    have h1 : HasDerivAt Vbu (-(((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam) * profF ν β₀ x +
        χ (lam * x) * (1 - χ (lam * x)) * profF' ν β₀ x)) x :=
      ((hd_g x).mul (hode_pt.1 x).1).neg
    rw [h1.deriv]; ring
  have hd_Vbv : ∀ x : ℝ, dilOp Vbv x =
      x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x) +
        χ (lam * x) * (1 - χ (lam * x)) * profW' ν β₀ x) := fun x => by
    unfold dilOp
    have hT_d : HasDerivAt (fun t => y₀m.q * y₀m.Theta ρ + y₀m.yh ν t) (profW' ν β₀ x) x := by
      unfold ChartState.yh
      exact ((hasDerivAt_const x _).add ((hode_pt.1 x).2.2.1.sub_const _)).congr_deriv (by ring)
    have h1 : HasDerivAt Vbv (-(((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam) *
        (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x) +
        χ (lam * x) * (1 - χ (lam * x)) * profW' ν β₀ x)) x :=
      ((hd_g x).mul hT_d).neg
    rw [h1.deriv]; ring
  have hDVbu_c : Continuous (dilOp Vbu) := by
    have heq : dilOp Vbu = fun x => x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam * profF ν β₀ x +
        χ (lam * x) * (1 - χ (lam * x)) * profF' ν β₀ x) := funext hd_Vbu
    rw [heq]
    have hdχ_c : Continuous (fun x => deriv χ (lam * x)) :=
      (hχ.1.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
    have hf'c : Continuous (profF' ν β₀) := by
      have : profF' ν β₀ = deriv (profF ν β₀) := funext fun x => (hode_pt.1 x).1.deriv.symm
      rw [this]; exact hode_pt.2.1.continuous_deriv (by norm_num)
    exact continuous_id.mul
      ((((((continuous_const.sub (continuous_const.mul hχ_c)).mul hdχ_c).mul continuous_const).mul
        hode_pt.2.1.continuous)).add
        ((hχ_c.mul (continuous_const.sub hχ_c)).mul hf'c))
  have hDVbv_c : Continuous (dilOp Vbv) := by
    have heq : dilOp Vbv = fun x => x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam *
        (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x) +
        χ (lam * x) * (1 - χ (lam * x)) * profW' ν β₀ x) := funext hd_Vbv
    rw [heq]
    have hdχ_c : Continuous (fun x => deriv χ (lam * x)) :=
      (hχ.1.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
    have hw'c : Continuous (profW' ν β₀) := by
      have : profW' ν β₀ = deriv (profW ν β₀) := funext fun x => (hode_pt.1 x).2.2.1.deriv.symm
      rw [this]; exact hode_pt.2.2.continuous_deriv (by norm_num)
    have hyh_c : Continuous (fun x => y₀m.q * y₀m.Theta ρ + y₀m.yh ν x) :=
      continuous_const.add (hode_pt.2.2.continuous.sub continuous_const)
    exact continuous_id.mul
      ((((((continuous_const.sub (continuous_const.mul hχ_c)).mul hdχ_c).mul continuous_const).mul hyh_c)).add
        ((hχ_c.mul (continuous_const.sub hχ_c)).mul hw'c))
  have hDVb : MemLp (fun x => (dilOp Vbu x : ℂ)) 2 (ouMeasure a₀) ∧
      MemLp (fun x => (dilOp Vbv x : ℂ)) 2 (ouMeasure a₀) ∧
      x2Norm a₀ (dilOp Vbu) (dilOp Vbv) ≤ 4096 * M_env * Real.exp (-(a₀ * (y₀m.Xi ρ C.R) ^ 2 / 8)) := by
    refine x2Norm_far_tail_bound ha1 hXi4 hM_env_nn 1 (by norm_num)
      hDVbu_c.measurable hDVbv_c.measurable (fun x hx0 hxlt => ?_) (fun x hxge => ?_)
    · have hopen : {t : ℝ | lam * t < C.R} ∈ 𝓝 x :=
        (isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds
          ((lt_div_iff₀' hlam_pos).mp hxlt)
      have hpos_nhds : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx0
      have hev_u : Vbu =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen, hpos_nhds] with t ht1 ht2
        have hle : |lam * t| ≤ C.R := by rw [abs_of_nonneg (mul_nonneg hlam_pos.le ht2.le)]; exact ht1.le
        dsimp only [Vbu]; rw [hχ.2.2.2.1 _ hle]; ring
      have hev_v : Vbv =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen, hpos_nhds] with t ht1 ht2
        have hle : |lam * t| ≤ C.R := by rw [abs_of_nonneg (mul_nonneg hlam_pos.le ht2.le)]; exact ht1.le
        dsimp only [Vbv]; rw [hχ.2.2.2.1 _ hle]; ring
      exact ⟨by unfold dilOp; rw [hev_u.deriv_eq, deriv_const, mul_zero, neg_zero],
        by unfold dilOp; rw [hev_v.deriv_eq, deriv_const, mul_zero, neg_zero]⟩
    · have hx0 : 0 ≤ x := by linarith
      -- If `2 * R < lam * x`, both `Vbu` and `Vbv` vanish on a neighborhood of `x`!
      rcases lt_or_ge (2 * C.R) (lam * x) with hfar | hnear
      · have hopen : {t : ℝ | 2 * C.R < lam * t} ∈ 𝓝 x :=
          (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hfar
        have hpos_nhds : Ioi (0 : ℝ) ∈ 𝓝 x :=
          isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith only [hXi4, hxge]))
        have hev_u : Vbu =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen, hpos_nhds] with t ht1 ht2
          have hge' : 2 * C.R ≤ |lam * t| := by rw [abs_of_nonneg (mul_nonneg hlam_pos.le ht2.le)]; exact ht1.le
          dsimp only [Vbu]; rw [hχ.2.2.2.2 _ hge']; ring
        have hev_v : Vbv =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen, hpos_nhds] with t ht1 ht2
          have hge' : 2 * C.R ≤ |lam * t| := by rw [abs_of_nonneg (mul_nonneg hlam_pos.le ht2.le)]; exact ht1.le
          dsimp only [Vbv]; rw [hχ.2.2.2.2 _ hge']; ring
        have hdu0 : dilOp Vbu x = 0 := by unfold dilOp; rw [hev_u.deriv_eq, deriv_const, mul_zero, neg_zero]
        have hdv0 : dilOp Vbv x = 0 := by unfold dilOp; rw [hev_v.deriv_eq, deriv_const, mul_zero, neg_zero]
        rw [hdu0, hdv0, abs_zero, add_zero]; positivity
      · -- On `lam * x ≤ 2 * C.R`, `|x * lam| = lam * x ≤ 2 * C.R`!
        obtain ⟨hf_b, hT_b⟩ := hTbase_bd x hxge
        have hχ_bd := hχ.2.2.1 (lam * x)
        have h12χ : |1 - 2 * χ (lam * x)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hχ_bd.1, hχ_bd.2]
        have hχ1χ : |χ (lam * x) * (1 - χ (lam * x))| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg hχ_bd.1 (by linarith only [hχ_bd.2]))]
          nlinarith only [hχ_bd.1, hχ_bd.2]
        have hxlam : |x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam)| ≤ 2 * C.R * Cχ := by
          have heq : x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam) =
              (lam * x) * (1 - 2 * χ (lam * x)) * deriv χ (lam * x) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hlam_pos.le hx0)]
          calc lam * x * |1 - 2 * χ (lam * x)| * |deriv χ (lam * x)|
              ≤ (2 * C.R) * 1 * Cχ :=
                mul_le_mul (mul_le_mul hnear h12χ (abs_nonneg _) (by positivity))
                  (hCχ _) (abs_nonneg _) (by positivity)
            _ = 2 * C.R * Cχ := by ring
        have hxF' : |x * profF' ν β₀ x| ≤ Ncol.eval a₀ * P₀ * (1 + x) := by
          have heq : |x * profF' ν β₀ x| = |refFaU ν β₀ x| := by unfold refFaU; rw [abs_neg]
          rw [heq]; linarith only [hcol_pt x hx0, abs_nonneg (refFaV ν β₀ x)]
        have hxW' : |x * profW' ν β₀ x| ≤ (Ncol.eval a₀ * P₀ + 2) * (1 + x) := by
          have h1 : |refFaV ν β₀ x| ≤ Ncol.eval a₀ * P₀ * (1 + x) := by
            linarith only [hcol_pt x hx0, abs_nonneg (refFaU ν β₀ x)]
          have h2 : x * profW' ν β₀ x = -(refFaV ν β₀ x) - 2 := by unfold refFaV; ring
          rw [h2]
          have h3 := abs_sub (-(refFaV ν β₀ x)) 2
          rw [abs_neg, show |(2 : ℝ)| = 2 by norm_num] at h3
          nlinarith only [h1, h3, hx0]
        have hdu : |dilOp Vbu x| ≤ (2 * C.R * Cχ + Ncol.eval a₀ * P₀) * (1 + x) := by
          rw [hd_Vbu x, mul_add]
          have h1 := abs_add_le
            (x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam * profF ν β₀ x))
            (x * (χ (lam * x) * (1 - χ (lam * x)) * profF' ν β₀ x))
          have h2 : |x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam * profF ν β₀ x)| ≤
              2 * C.R * Cχ * (1 + x) := by
            rw [show x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam * profF ν β₀ x) =
              (x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam)) * profF ν β₀ x by ring, abs_mul]
            exact mul_le_mul hxlam hf_b (abs_nonneg _) (by positivity)
          have h3 : |x * (χ (lam * x) * (1 - χ (lam * x)) * profF' ν β₀ x)| ≤
              Ncol.eval a₀ * P₀ * (1 + x) := by
            rw [show x * (χ (lam * x) * (1 - χ (lam * x)) * profF' ν β₀ x) =
              (χ (lam * x) * (1 - χ (lam * x))) * (x * profF' ν β₀ x) by ring, abs_mul]
            exact (mul_le_mul_of_nonneg_right hχ1χ (abs_nonneg _)).trans (by rw [one_mul]; exact hxF')
          linarith
        have hdv : |dilOp Vbv x| ≤
            (2 * C.R * Cχ * (CB * β₀ ^ pExp ρ + 20 * β₀) + (Ncol.eval a₀ * P₀ + 2)) * (1 + x) := by
          rw [hd_Vbv x, mul_add]
          have h1 := abs_add_le
            (x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x)))
            (x * (χ (lam * x) * (1 - χ (lam * x)) * profW' ν β₀ x))
          have h2 : |x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam *
              (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x))| ≤
              2 * C.R * Cχ * (CB * β₀ ^ pExp ρ + 20 * β₀) * (1 + x) := by
            rw [show x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam *
                (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x)) =
              (x * ((1 - 2 * χ (lam * x)) * deriv χ (lam * x) * lam)) *
                (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x) by ring, abs_mul]
            calc _ ≤ (2 * C.R * Cχ) * ((CB * β₀ ^ pExp ρ + 20 * β₀) * (1 + x)) :=
                  mul_le_mul hxlam hT_b (abs_nonneg _) (by positivity)
              _ = _ := by ring
          have h3 : |x * (χ (lam * x) * (1 - χ (lam * x)) * profW' ν β₀ x)| ≤
              (Ncol.eval a₀ * P₀ + 2) * (1 + x) := by
            rw [show x * (χ (lam * x) * (1 - χ (lam * x)) * profW' ν β₀ x) =
              (χ (lam * x) * (1 - χ (lam * x))) * (x * profW' ν β₀ x) by ring, abs_mul]
            exact (mul_le_mul_of_nonneg_right hχ1χ (abs_nonneg _)).trans (by rw [one_mul]; exact hxW')
          linarith
        have hcoef : (2 * C.R * Cχ + Ncol.eval a₀ * P₀) +
            (2 * C.R * Cχ * (CB * β₀ ^ pExp ρ + 20 * β₀) + (Ncol.eval a₀ * P₀ + 2)) ≤ M_env := by
          dsimp only [M_env]
          have hNnn : 0 ≤ Ncol.eval a₀ * P₀ := by positivity
          have hRC : 0 < C.R * Cχ := mul_pos hR0 hCχ0
          have hCBp : 0 < CB * β₀ ^ pExp ρ := mul_pos hCB0 (Real.rpow_pos_of_pos hβpos (pExp ρ))
          nlinarith only [hNnn, hRC, hCBp, hβpos, hβ4]
        rw [pow_one]
        calc |dilOp Vbu x| + |dilOp Vbv x|
            ≤ ((2 * C.R * Cχ + Ncol.eval a₀ * P₀) +
                (2 * C.R * Cχ * (CB * β₀ ^ pExp ρ + 20 * β₀) + (Ncol.eval a₀ * P₀ + 2))) * (1 + x) := by
              linarith
          _ ≤ M_env * (1 + x) := mul_le_mul_of_nonneg_right hcoef (by linarith)
  exact ⟨hXi_ge, hG1.1, hG1.2.1, hG1.2.2.trans h4096_le,
    hVb.1, hVb.2.1, hVb.2.2.trans h4096_le,
    hDVb.1, hDVb.2.1, hDVb.2.2.trans h4096_le⟩

/-! ### 5. G1 Part (3): Initial Transversality `1 / 2 ≤ y₀m.dPhaseG` -/

/-- A function continuous and bounded on `Ioi 0` belongs to `L²(ouMeasure a)`. -/
lemma memLp_ouMeasure_of_continuousOn_Ioi_bdd {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hbd : ∀ x > 0, |f x| ≤ M) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  classical
  have hM : 0 ≤ M := (abs_nonneg (f 1)).trans (hbd 1 one_pos)
  have hm_ind : Measurable ((Ioi (0 : ℝ)).indicator f) := by
    refine measurable_of_isOpen fun U hU => ?_
    have h1 : (Ioi (0 : ℝ)).indicator f ⁻¹' U =
        (Ioi (0 : ℝ) ∩ f ⁻¹' U) ∪ if (0 : ℝ) ∈ U then (Ioi (0 : ℝ))ᶜ else ∅ := by
      ext x
      by_cases hx : 0 < x
      · have hm : x ∈ Ioi (0 : ℝ) := hx
        by_cases h0 : (0 : ℝ) ∈ U <;> simp [hm, h0, not_le.mpr hx]
      · have hnm : x ∉ Ioi (0 : ℝ) := hx
        by_cases h0 : (0 : ℝ) ∈ U <;> simp [hnm, h0, le_of_not_gt hx]
    rw [h1]
    have hopen : IsOpen (Ioi (0 : ℝ) ∩ f ⁻¹' U) :=
      hf.isOpen_inter_preimage isOpen_Ioi hU
    refine hopen.measurableSet.union ?_
    split_ifs
    · exact measurableSet_Ioi.compl
    · exact MeasurableSet.empty
  have hmem : MemLp (fun x => (((Ioi (0 : ℝ)).indicator f x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_poly_bound ha 0 hm_ind fun x _ => by
      rw [pow_zero, mul_one]
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx]; exact hbd x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM
  refine hmem.ae_eq ?_
  filter_upwards [ouMeasure_ae_pos a] with x hx
  rw [Set.indicator_of_mem (mem_Ioi.mpr hx)]

set_option maxHeartbeats 800000 in
/-- **G1 Part (3) (`Need.ChartInputs` (3))**: initial transversality `1 / 2 ≤ y₀m.dPhaseG` for large
`β₀`, taking ONLY `rc9_admissible_statement' Φ.PF ρ C χ` as hypothesis. -/
theorem chart_part3_transversality_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (M₀ Pf Pamp : PosPoly) (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) :
    ∃ βtrans : ℝ, max Φ.β₁ 1 < βtrans ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ),
        βtrans ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        let Fconst := fun (_ : ℝ) X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
        let Tconst := fun (_ : ℝ) X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
        let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
        let k₀ := pinFnAt wPin ν β₀
          (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
        let y₀m : ChartState := ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ α, k₀, 0⟩
        1 / 2 ≤ y₀m.dPhaseG Φ.PF ρ χ Fconst Tconst hβ₀ := by
  have hν12 : 1 / 2 ≤ ν := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  obtain ⟨_, Nadm, _, Np, βadm, _, _, hAdm_on⟩ :=
    hAdm hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨_, _, Nσ, βσ, _, hσ_all⟩ := central_bounds_final Φ hν1 hν2 C
  obtain ⟨NFa, βFa, _, hFa_all⟩ := ct17_norms_final Φ C
  obtain ⟨βe, _, heps⟩ := alphaEpsStar_le_poly_final Φ hρ M₀ Pf Pamp Np Nadm hPf1 hPamp1
  obtain ⟨βt, _, htail⟩ := init_tail_x2Norm_bounds Φ hρ C hχ
  obtain ⟨βsc, _, hsc⟩ := ref_scale_bounds
  obtain ⟨βode, _, hode⟩ := prof_physODE_and_smooth
  obtain ⟨βmc, _, hmc⟩ := modes_classical_infty (SmoothPack.ofFinal Φ)
  obtain ⟨βrc, hrc⟩ := refCols_contDiff_infty (SmoothPack.ofFinal Φ)
  -- Asymptotic decay for the four error terms:
  -- (i) `(Nadm + 1) * M₀ * β^{-(p - 1)} ≤ 1 / 8` (gives `|familyB0| ≤ 1/8`, `|familyH0| ≤ 1/4`, `y₀m.A ≥ 3/4`)
  let P1 : PosPoly := (Nadm.add (PosPoly.const 1 one_pos)).mul M₀
  -- (ii) `8 * Nσ * Nadm^2 * M₀ * β^{-(1/2)} ≤ 1 / 24` (from `Nσ/P * 8 Nadm^2 √P Δ`)
  let P2 : PosPoly := ((PosPoly.const 8 (by norm_num)).mul Nσ).mul ((Nadm.mul Nadm).mul M₀)
  -- (iii) `(1/4) * Nσ * NFa * β^{-(1/2)} ≤ 1 / 12` (from `2 |b| (Nσ/P) (NFa √P)`)
  let P3 : PosPoly := Nσ.mul NFa
  -- (iv) `2 * Nσ * β^{-20} ≤ 1 / 24` (from `Nσ/P * β^{-20}`)
  have ht1 : Tendsto (fun β : ℝ => P1.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg P1 (sub_pos.mpr hp1)
  have ht2 : Tendsto (fun β : ℝ => P2.eval (3 * Real.log β) * β ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg P2 (by norm_num)
  have ht3 : Tendsto (fun β : ℝ => P3.eval (3 * Real.log β) * β ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg P3 (by norm_num)
  have ht4 : Tendsto (fun β : ℝ => Nσ.eval (3 * Real.log β) * β ^ (-(20 : ℝ))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg Nσ (by norm_num)
  obtain ⟨βasy, hβasy⟩ := eventually_atTop.mp
    (((ht1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
      (ht2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24)))).and
     ((ht3.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))).and
      (ht4.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24)))))
  let βtrans : ℝ := max (max (max (max Φ.β₁ 1 + 1) βadm) (max βσ βFa))
    (max (max (max βe βt) (max βsc βode)) (max (max (βmc + 1) (βrc + 1)) (max βasy 4)))
  refine ⟨βtrans, lt_of_lt_of_le (lt_add_one _)
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ K₀ hβ₀ α hge hKlo hKhi hα => ?_⟩
  have hL := (le_max_left _ _).trans hge
  have hR := (le_max_right _ _).trans hge
  have hβ_adm : βadm ≤ β₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hβ_σ : βσ ≤ β₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hβ_Fa : βFa ≤ β₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hβ_e : βe ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hR)
  have hβ_t : βt ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hR)
  have hβ_sc : βsc ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hR)
  have hβ_ode : βode ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hR)
  have hβ_mc : βmc < β₀ := by
    have : βmc + 1 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hR)
    linarith
  have hβ_rc : βrc < β₀ := by
    have : βrc + 1 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hR)
    linarith
  have hβ_asy : βasy ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hR)
  have hβ4 : 4 ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hR)
  have hscb := hsc ν ⟨hν12, hν2.le⟩ β₀ hβ_sc
  have hβpos : 0 < β₀ := by linarith
  have ha0 : 0 < refA ν β₀ := by linarith [hscb.1]
  have hP0 : 0 < refP ν β₀ := by linarith [hscb.1, hscb.2.2.2.2.2.2.1]
  have hP_ge_β : β₀ ≤ refP ν β₀ := hscb.2.2.2.2.2.1
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  let Fconst : ℝ → ℝ → ℝ := fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
  let Tconst : ℝ → ℝ → ℝ := fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X
  let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  let k₀ := pinFnAt wPin ν β₀
    (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
  let y₀m : ChartState := ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ α, k₀, 0⟩
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let S₀ := Φ.PF.five β₀ hβ₀
  let Δ₀ := deltaScale M₀ ρ a₀ β₀
  obtain ⟨_, _, _, _, _, _, _, hz1_hot, _, _, hz2_hot, _, _, hb1_adm, _, _, _, hadm_Dz_x2, hadm_Dz_03, _⟩ :=
    (hAdm_on β₀ K₀ hβ₀ hβ_adm hKlo hKhi).2 α hα
  have hPamp_rec : Pamp.recip a₀ ≤ 1 := Pamp.recip_le_one hPamp1 ha0.le
  -- Step 1: `|familyB0| ≤ 1 / 8`, `|familyH0| ≤ 1 / 4`, and `3 / 4 ≤ y₀m.A`
  have hb0_bd : |familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 8 := by
    have hb1 := hb1_adm
    have h1 : Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4 ≤ P1.eval (3 * Real.log β₀) / M₀.eval a₀ := by
      -- even simpler: `Nadm * Pamp.recip + 1/4 ≤ Nadm + 1`, multiply by `Δ₀`
      have : Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4 ≤ Nadm.eval a₀ + 1 := by
        nlinarith [Nadm.eval_pos ha0.le]
      have hM0_pos : 0 < M₀.eval a₀ := M₀.eval_pos ha0.le
      rw [le_div_iff₀ hM0_pos]
      have hP1 : (Nadm.eval a₀ + 1) * M₀.eval a₀ = P1.eval a₀ := by
        dsimp only [P1]; rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      have hmono : P1.eval a₀ ≤ P1.eval (3 * Real.log β₀) := P1.eval_mono ha0.le hscb.2.2.1
      nlinarith
    have hΔ_le : (Nadm.eval a₀ + 1) * Δ₀ ≤ 1 / 8 := by
      unfold Δ₀ deltaScale
      have heq : (Nadm.eval a₀ + 1) * (M₀.eval a₀ * β₀ ^ (1 - pExp ρ)) =
          P1.eval a₀ * β₀ ^ (-(pExp ρ - 1)) := by
        dsimp only [P1]; rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
        have : (1 - pExp ρ : ℝ) = -(pExp ρ - 1) := by ring
        rw [this]; ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right (P1.eval_mono ha0.le hscb.2.2.1)
        (Real.rpow_pos_of_pos hβpos _).le).trans (hβasy β₀ hβ_asy).1.1
    have hΔ0_nn : 0 ≤ Δ₀ := by unfold Δ₀ deltaScale; exact mul_nonneg (M₀.eval_pos ha0.le).le (Real.rpow_pos_of_pos hβpos _).le
    calc |familyB0 Φ.PF β₀ hβ₀ α|
        ≤ (Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ := hb1
      _ ≤ (Nadm.eval a₀ + 1) * Δ₀ := mul_le_mul_of_nonneg_right (by nlinarith [Nadm.eval_pos ha0.le]) hΔ0_nn
      _ ≤ 1 / 8 := hΔ_le
  have hh0_bd : |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1 / 4 := by
    unfold familyH0
    have h1 : 3 / 4 ≤ 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α := by linarith [(abs_le.mp hb0_bd).1]
    have h2 : 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α ≤ 5 / 4 := by linarith [(abs_le.mp hb0_bd).2]
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ two_pos, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    rw [abs_le]
    constructor
    · have h3 : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have h4 := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      rw [← Real.log_exp (-(1 / 2 : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (h3.trans h1)
    · have h3 : (5 / 4 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
        have h4 := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (by linarith) (h2.trans h3)
  have hy₀m_b : y₀m.b = familyB0 Φ.PF β₀ hβ₀ α := by
    unfold ChartState.b
    dsimp only [y₀m]
    unfold familyH0
    have hpos : 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α := by linarith [(abs_le.mp hb0_bd).1]
    rw [show 2 * (Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) / 2) =
      Real.log (1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) by ring, Real.exp_log hpos]
    ring
  have hy₀m_A : 3 / 4 ≤ y₀m.A := by
    have hAeq : y₀m.A = 1 + 2 * y₀m.b := by unfold ChartState.A ChartState.b; ring
    rw [hAeq, hy₀m_b]; linarith [(abs_le.mp hb0_bd).1]
  -- Step 2: Obtain tail bounds and decompose `y₀m.cutV = z + Vbase`
  obtain ⟨hXi_ge, hG1u_m, hG1v_m, hG1_x2, _, _, _, hDVbu_m, hDVbv_m, hDVb_x2⟩ :=
    htail β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) k₀ hβ₀ hβ_t hKlo hKhi hh0_bd
  have hσ_row := (hσ_all β₀ hβ₀ hβ_σ).2.1
  have hσ_op := (hσ_all β₀ hβ₀ hβ_σ).2.2
  -- Term 3: `|S₀.sigmaFn G1u G1v| ≤ 1 / 24`
  have hterm3 : |S₀.sigmaFn (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaU ν β₀ x)
      (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaV ν β₀ x)| ≤ 1 / 24 := by
    have h1 := hσ_op _ _ hG1u_m hG1v_m
    have h2 : Nσ.eval a₀ / P₀ * x2Norm a₀
        (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaU ν β₀ x)
        (fun x => (1 - χ (y₀m.lam ρ * x)) * refFaV ν β₀ x) ≤
        Nσ.eval (3 * Real.log β₀) * β₀ ^ (-(20 : ℝ)) := by
      have hdiv : Nσ.eval a₀ / P₀ ≤ Nσ.eval a₀ := div_le_self (Nσ.eval_pos ha0.le).le (by linarith)
      calc Nσ.eval a₀ / P₀ * x2Norm a₀ _ _
          ≤ Nσ.eval a₀ * β₀ ^ (-(20 : ℝ)) :=
            mul_le_mul hdiv hG1_x2 (Real.sqrt_nonneg _) (Nσ.eval_pos ha0.le).le
        _ ≤ Nσ.eval (3 * Real.log β₀) * β₀ ^ (-(20 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nσ.eval_mono ha0.le hscb.2.2.1)
              (Real.rpow_pos_of_pos hβpos _).le
    exact h1.trans (h2.trans (hβasy β₀ hβ_asy).2.2)
  -- Term 2: `|2 * y₀m.b * S₀.sigmaFn FaU FaV| ≤ 1 / 12`
  have hterm2 : |2 * y₀m.b * S₀.sigmaFn (refFaU ν β₀) (refFaV ν β₀)| ≤ 1 / 12 := by
    have hFa_norm : ‖refColAt ν β₀ a₀‖ ≤ NFa.eval a₀ * √P₀ := (hFa_all β₀ hβ₀ hβ_Fa).2.1
    have hsig_eq : S₀.sigmaFn (refFaU ν β₀) (refFaV ν β₀) = (S₀.sigmaRow (refColAt ν β₀ a₀)).re := by
      unfold FiveModeData.sigmaFn FiveModeData.psiFn FiveModeData.sigmaRow refColAt R10.refCol refFaU refFaV
      simp [Complex.add_re]
      rfl
    have hsig_le : |S₀.sigmaFn (refFaU ν β₀) (refFaV ν β₀)| ≤ (Nσ.eval a₀ / P₀) * (NFa.eval a₀ * √P₀) := by
      rw [hsig_eq]
      exact (Complex.abs_re_le_norm _).trans ((S₀.sigmaRow.le_opNorm _).trans
        (mul_le_mul hσ_row hFa_norm (norm_nonneg _) (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le)))
    have hsqrt_div : √P₀ / P₀ ≤ β₀ ^ (-(1 / 2 : ℝ)) := by
      have h1 : √P₀ / P₀ = P₀ ^ (-(1 / 2 : ℝ)) := by
        dsimp only [P₀]
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hP0.le]
        have hsq : refP ν β₀ ^ (1 / 2 : ℝ) * refP ν β₀ ^ (1 / 2 : ℝ) = refP ν β₀ := by
          rw [← Real.rpow_add hP0]; norm_num
        have hne : refP ν β₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP0 _).ne'
        calc refP ν β₀ ^ (1 / 2 : ℝ) / refP ν β₀ =
              refP ν β₀ ^ (1 / 2 : ℝ) / (refP ν β₀ ^ (1 / 2 : ℝ) * refP ν β₀ ^ (1 / 2 : ℝ)) := by rw [hsq]
          _ = (refP ν β₀ ^ (1 / 2 : ℝ))⁻¹ := by field_simp [hne]
      rw [h1]
      exact Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by norm_num)
    have hprod_le : |2 * y₀m.b * S₀.sigmaFn (refFaU ν β₀) (refFaV ν β₀)| ≤
        P3.eval (3 * Real.log β₀) * β₀ ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, hy₀m_b]
      have hP3_eq : Nσ.eval a₀ * NFa.eval a₀ = P3.eval a₀ := by
        dsimp only [P3]; rw [PosPoly.eval_mul]
      have hP3_nn : 0 ≤ P3.eval a₀ := (P3.eval_pos ha0.le).le
      calc 2 * |familyB0 Φ.PF β₀ hβ₀ α| * |S₀.sigmaFn (refFaU ν β₀) (refFaV ν β₀)|
          ≤ 2 * (1 / 8) * ((Nσ.eval a₀ / P₀) * (NFa.eval a₀ * √P₀)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb0_bd two_pos.le) hsig_le (abs_nonneg _) (by positivity)
        _ = (1 / 4) * (P3.eval a₀ * (√P₀ / P₀)) := by rw [← hP3_eq]; ring
        _ ≤ 1 * (P3.eval (3 * Real.log β₀) * β₀ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (by norm_num) (mul_le_mul (P3.eval_mono ha0.le hscb.2.2.1) hsqrt_div
              (div_nonneg (Real.sqrt_nonneg _) hP0.le) (P3.eval_pos (by linarith [hscb.1, hscb.2.2.1])).le)
              (by positivity) zero_le_one
        _ = P3.eval (3 * Real.log β₀) * β₀ ^ (-(1 / 2 : ℝ)) := one_mul _
    exact hprod_le.trans (hβasy β₀ hβ_asy).2.1
  -- Term 1: `|S₀.sigmaFn (dilOp Vu) (dilOp Vv)| ≤ 1 / 12`
  have hterm1 : |S₀.sigmaFn (dilOp (y₀m.cutVu ν ρ χ Fconst)) (dilOp (y₀m.cutVv ν ρ χ Tconst))| ≤
      1 / 12 := by
    let z := familyZ Φ.PF C β₀ hβ₀ α
    let lam := y₀m.lam ρ
    let Vbu : ℝ → ℝ := fun x => -(χ (lam * x) * (1 - χ (lam * x)) * profF ν β₀ x)
    let Vbv : ℝ → ℝ := fun x => -(χ (lam * x) * (1 - χ (lam * x)) * (y₀m.q * y₀m.Theta ρ + y₀m.yh ν x))
    have hXi_eq : (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R = y₀m.Xi ρ C.R := rfl
    have hz1_zero : ∀ x ≥ 0, (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R ≤ x → z.1 x = 0 := by
      intro x hx hge'
      have hcut_le : cutPoint (2 * C.Kf + 3) P₀ ≤ x :=
        ((le_max_right _ _).trans ((le_max_left _ _).trans hXi_ge)).trans (by rwa [← hXi_eq])
      have hη_ge : 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ x := by
        unfold etaCoord
        unfold cutPoint at hcut_le
        have h1 : (2 * C.Kf + 3) * Real.log P₀ - innerC0 ≤ P₀ * (x - 1) := by
          have := (div_le_iff₀ hP0).mp (by linarith : ((2 * C.Kf + 3) * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
          linarith
        have hlogP_ge1 : 1 ≤ Real.log P₀ := by
          rw [Real.le_log_iff_exp_le hP0]
          exact Real.exp_one_lt_d9.le.trans (by linarith)
        linarith
      exact hz1_hot x hx hη_ge
    have hz2_zero : ∀ x ≥ 0, (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).Xi ρ C.R ≤ x → z.2 x = 0 := by
      intro x hx hge'
      have hXc_le : C.Xc + 1 ≤ x :=
        ((le_max_left _ _).trans ((le_max_left _ _).trans hXi_ge)).trans (by rwa [← hXi_eq])
      exact hz2_hot x hXc_le
    have hdec := init_cutV_eq_z_add_base Φ.PF ρ C hχ (k₀ := k₀) hβ₀ hβpos hK0_pos α hz1_zero hz2_zero
    -- Smoothness of `z.1`, `z.2` on `Ioi 0`
    have hz_cd : ContDiffOn ℝ 1 z.1 (Ioi 0) ∧ ContDiffOn ℝ 1 z.2 (Ioi 0) := by
      have hchi_cd : ∀ i : ModeIdx, ContDiffOn ℝ 1 (S₀.chiU i) (Ioi 0) ∧ ContDiffOn ℝ 1 (S₀.chiV i) (Ioi 0) := by
        intro i
        have hφ := hmc β₀ hβ₀ hβ_mc.le i
        have hFa := hrc β₀ hβ_rc.le
        have hφ1 : ContDiffOn ℝ 1 (S₀.phiU i) (Ioi 0) :=
          (hφ.1.of_le (by exact_mod_cast le_top)).contDiffOn
        have hφ2 : ContDiffOn ℝ 1 (S₀.phiV i) (Ioi 0) :=
          (hφ.2.1.of_le (by exact_mod_cast le_top)).contDiffOn
        have hFa1 : ContDiffOn ℝ 1 (refFaU ν β₀) (Ioi 0) :=
          (hFa.2.2.1.of_le (by exact_mod_cast le_top)).contDiffOn
        have hFa2 : ContDiffOn ℝ 1 (refFaV ν β₀) (Ioi 0) :=
          (hFa.2.2.2.1.of_le (by exact_mod_cast le_top)).contDiffOn
        exact ⟨hφ1.sub (contDiffOn_const.mul hFa1), hφ2.sub (contDiffOn_const.mul hFa2)⟩
      have hκ1 : ContDiffOn ℝ 1 (kappa1Cutoff C.Xc) (Ioi 0) :=
        ((isKappa1_kappa1Cutoff C.Xc).1.of_le (by exact_mod_cast le_top)).contDiffOn
      have hκ2 : ContDiffOn ℝ 1 (fun x => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) (Ioi 0) :=
        (((isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)).1.of_le (by exact_mod_cast le_top)).comp
          (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))).contDiffOn
      have hsumU : ContDiffOn ℝ 1 (fun x =>
          α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
            α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x) (Ioi 0) :=
        (((contDiffOn_const.mul (hchi_cd .frame1).1).add (contDiffOn_const.mul (hchi_cd .frame2).1)).add
          (contDiffOn_const.mul (hchi_cd .fast).1)).add (contDiffOn_const.mul (hchi_cd .amp).1)
      have hsumV : ContDiffOn ℝ 1 (fun x =>
          α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
            α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x) (Ioi 0) :=
        (((contDiffOn_const.mul (hchi_cd .frame1).2).add (contDiffOn_const.mul (hchi_cd .frame2).2)).add
          (contDiffOn_const.mul (hchi_cd .fast).2)).add (contDiffOn_const.mul (hchi_cd .amp).2)
      exact ⟨(hκ1.mul hκ2).mul hsumU, hκ1.mul hsumV⟩
    -- Smoothness of `Vbu`, `Vbv` on `ℝ`
    have hode_pt := hode ν ⟨hν12, hν2.le⟩ β₀ hβ_ode
    have hVbu_diff : Differentiable ℝ Vbu := by
      have hχ1 : Differentiable ℝ (fun x => χ (lam * x)) :=
        (hχ.1.differentiable (by norm_num)).comp (differentiable_id.const_mul lam)
      exact ((hχ1.mul (differentiable_const 1 |>.sub hχ1)).mul (hode_pt.2.1.differentiable (by norm_num))).neg
    have hVbv_diff : Differentiable ℝ Vbv := by
      have hχ1 : Differentiable ℝ (fun x => χ (lam * x)) :=
        (hχ.1.differentiable (by norm_num)).comp (differentiable_id.const_mul lam)
      have hyh_d : Differentiable ℝ (y₀m.yh ν) :=
        (hode_pt.2.2.differentiable (by norm_num)).sub (differentiable_const _)
      exact ((hχ1.mul (differentiable_const 1 |>.sub hχ1)).mul ((differentiable_const _).add hyh_d)).neg
    -- Pointwise equality `dilOp Vu = dilOp z.1 + dilOp Vbu` on `Ioi 0`
    have hd_eq : ∀ x > 0,
        dilOp (y₀m.cutVu ν ρ χ Fconst) x = dilOp z.1 x + dilOp Vbu x ∧
        dilOp (y₀m.cutVv ν ρ χ Tconst) x = dilOp z.2 x + dilOp Vbv x := by
      intro x hx
      have hev_u : y₀m.cutVu ν ρ χ Fconst =ᶠ[𝓝 x] fun t => z.1 t + Vbu t := by
        filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx)] with t ht
        have h1 := hdec.1 t (mem_Ioi.mp ht).le
        dsimp only [Vbu, z, lam]; linarith
      have hev_v : y₀m.cutVv ν ρ χ Tconst =ᶠ[𝓝 x] fun t => z.2 t + Vbv t := by
        filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx)] with t ht
        have h1 := hdec.2 t (mem_Ioi.mp ht).le
        dsimp only [Vbv, z, lam]; linarith
      have hdz1 : DifferentiableAt ℝ z.1 x :=
        (hz_cd.1.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
      have hdz2 : DifferentiableAt ℝ z.2 x :=
        (hz_cd.2.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
      constructor
      · unfold dilOp
        rw [hev_u.deriv_eq, deriv_fun_add hdz1 (hVbu_diff x)]; ring
      · unfold dilOp
        rw [hev_v.deriv_eq, deriv_fun_add hdz2 (hVbv_diff x)]; ring
    -- `MemLp` for `dilOp z.1` and `dilOp z.2`
    have hDz_cont : ContinuousOn (dilOp z.1) (Ioi 0) ∧ ContinuousOn (dilOp z.2) (Ioi 0) := by
      have h1 : ContinuousOn (deriv z.1) (Ioi 0) := by
        refine ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hz_cd.1).2.congr fun x hx => ?_
        exact (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm
      have h2 : ContinuousOn (deriv z.2) (Ioi 0) := by
        refine ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hz_cd.2).2.congr fun x hx => ?_
        exact (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm
      exact ⟨(continuousOn_id.mul h1).neg, (continuousOn_id.mul h2).neg⟩
    have hDz_mem : MemLp (fun x => (dilOp z.1 x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (dilOp z.2 x : ℂ)) 2 (ouMeasure a₀) := by
      have hXi4' : 4 ≤ y₀m.Xi ρ C.R := (le_max_left 4 β₀).trans ((le_max_right _ _).trans hXi_ge)
      have hsub_c : Icc (1 : ℝ) (y₀m.Xi ρ C.R) ⊆ Ioi (0 : ℝ) := fun x hx =>
        mem_Ioi.mpr (by linarith only [hx.1])
      have hne_c : (Icc (1 : ℝ) (y₀m.Xi ρ C.R)).Nonempty :=
        ⟨1, le_rfl, by linarith only [hXi4']⟩
      obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn hne_c (hDz_cont.1.mono hsub_c).abs
      obtain ⟨x2, _, hx2⟩ := isCompact_Icc.exists_isMaxOn hne_c (hDz_cont.2.mono hsub_c).abs
      set Mz : ℝ := max (max |dilOp z.1 x1| |dilOp z.2 x2|)
        (Nadm.eval a₀ * alphaEpsStar ν β₀ ρ M₀ Np Nadm (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α * P₀ * Δ₀)
      have hbd_all : ∀ x > 0, |dilOp z.1 x| ≤ Mz ∧ |dilOp z.2 x| ≤ Mz := by
        intro x hx
        rcases le_or_gt x 3 with h3 | hgt3
        · have hb := hadm_Dz_03 x ⟨hx.le, h3⟩
          exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hb.trans (le_max_right _ _)),
            (le_add_of_nonneg_left (abs_nonneg _)).trans (hb.trans (le_max_right _ _))⟩
        · rcases le_or_gt x (y₀m.Xi ρ C.R) with hleX | hgtX
          · have hmem : x ∈ Icc (1 : ℝ) (y₀m.Xi ρ C.R) := ⟨by linarith only [hgt3], hleX⟩
            exact ⟨(hx1 hmem).trans ((le_max_left _ _).trans (le_max_left _ _)),
              (hx2 hmem).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
          · have hev1 : z.1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgtX)] with t ht
              have ht' : y₀m.Xi ρ C.R < t := mem_Ioi.mp ht
              exact hz1_zero t (by linarith only [hXi4', ht']) (by rw [hXi_eq]; exact le_of_lt ht')
            have hev2 : z.2 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgtX)] with t ht
              have ht' : y₀m.Xi ρ C.R < t := mem_Ioi.mp ht
              exact hz2_zero t (by linarith only [hXi4', ht']) (by rw [hXi_eq]; exact le_of_lt ht')
            have h01 : dilOp z.1 x = 0 := by unfold dilOp; rw [hev1.deriv_eq, deriv_const, mul_zero, neg_zero]
            have h02 : dilOp z.2 x = 0 := by unfold dilOp; rw [hev2.deriv_eq, deriv_const, mul_zero, neg_zero]
            have hMz_nn : 0 ≤ Mz := le_trans (abs_nonneg _) ((le_max_left _ _).trans (le_max_left _ _))
            rw [h01, h02, abs_zero]; exact ⟨hMz_nn, hMz_nn⟩
      exact ⟨memLp_ouMeasure_of_continuousOn_Ioi_bdd ha0 hDz_cont.1 (fun x hx => (hbd_all x hx).1),
        memLp_ouMeasure_of_continuousOn_Ioi_bdd ha0 hDz_cont.2 (fun x hx => (hbd_all x hx).2)⟩
    have hsig_split : S₀.sigmaFn (dilOp (y₀m.cutVu ν ρ χ Fconst)) (dilOp (y₀m.cutVv ν ρ χ Tconst)) =
        S₀.sigmaFn (dilOp z.1) (dilOp z.2) + S₀.sigmaFn (dilOp Vbu) (dilOp Vbv) := by
      have hsum_m1 : MemLp (fun x => (((dilOp z.1 x + dilOp Vbu x) : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
        (hDz_mem.1.add hDVbu_m).ae_eq (Filter.Eventually.of_forall fun x => by simp [Complex.ofReal_add]; rfl)
      have hsum_m2 : MemLp (fun x => (((dilOp z.2 x + dilOp Vbv x) : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
        (hDz_mem.2.add hDVbv_m).ae_eq (Filter.Eventually.of_forall fun x => by simp [Complex.ofReal_add]; rfl)
      rw [← sigmaFn_congr_Ioi S₀ hsum_m1 hsum_m2 (fun x hx => (hd_eq x hx).1.symm) (fun x hx => (hd_eq x hx).2.symm)]
      exact sigmaFn_add_of_memLp S₀ hDz_mem.1 hDz_mem.2 hDVbu_m hDVbv_m
    rw [hsig_split]
    have hDz_x2 : x2Norm a₀ (dilOp z.1) (dilOp z.2) ≤
        Nadm.eval a₀ * (8 * Nadm.eval a₀) * √P₀ * Δ₀ := by
      have hadm_g : x2Norm a₀ (fun x => (1 + x) * dilOp z.1 x) (fun x => (1 + x) * dilOp z.2 x) ≤
          Nadm.eval a₀ * alphaEpsStar ν β₀ ρ M₀ Np Nadm (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α *
            √P₀ * Δ₀ := hadm_Dz_x2
      have heps_le := heps β₀ hβ₀ hβ_e α hα
      have hmono_x2 : x2Norm a₀ (dilOp z.1) (dilOp z.2) ≤
          x2Norm a₀ (fun x => (1 + x) * dilOp z.1 x) (fun x => (1 + x) * dilOp z.2 x) := by
        unfold x2Norm
        apply Real.sqrt_le_sqrt
        have hint_z : IntegrableOn (fun x => (dilOp z.1 x ^ 2 + dilOp z.2 x ^ 2) * gw a₀ x) (Ioi 0) := by
          have heq : (fun x => (dilOp z.1 x ^ 2 + dilOp z.2 x ^ 2) * gw a₀ x) =
              fun x => dilOp z.1 x ^ 2 * gw a₀ x + dilOp z.2 x ^ 2 * gw a₀ x := by funext x; ring
          rw [heq]
          exact (integrableOn_sq_mul_gw_of_memLp hDz_mem.1).add (integrableOn_sq_mul_gw_of_memLp hDz_mem.2)
        have hint2 : IntegrableOn (fun x => (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a₀ x) (Ioi 0) := by
          refine (hint_z.const_mul ((1 + y₀m.Xi ρ C.R) ^ 2)).mono' ?_ ?_
          · have hmeas_z1 : AEStronglyMeasurable (dilOp z.1) (volume.restrict (Ioi 0)) :=
              hDz_cont.1.aestronglyMeasurable measurableSet_Ioi
            have hmeas_z2 : AEStronglyMeasurable (dilOp z.2) (volume.restrict (Ioi 0)) :=
              hDz_cont.2.aestronglyMeasurable measurableSet_Ioi
            have h1x : AEStronglyMeasurable (fun x : ℝ => 1 + x) (volume.restrict (Ioi 0)) :=
              (continuous_const.add continuous_id).aestronglyMeasurable
            exact (((h1x.mul hmeas_z1).pow 2).add ((h1x.mul hmeas_z2).pow 2)).mul
              (continuous_gw a₀).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ x).le)]
            rcases le_or_gt x (y₀m.Xi ρ C.R) with hle | hgt
            · have hsq : (1 + x) ^ 2 ≤ (1 + y₀m.Xi ρ C.R) ^ 2 := pow_le_pow_left₀ (by linarith [mem_Ioi.mp hx]) (by linarith) 2
              have heq : (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a₀ x =
                  (1 + x) ^ 2 * ((dilOp z.1 x ^ 2 + dilOp z.2 x ^ 2) * gw a₀ x) := by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_right hsq (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ x).le)
            · have hXi4'' : 4 ≤ y₀m.Xi ρ C.R := (le_max_left 4 β₀).trans ((le_max_right _ _).trans hXi_ge)
              have hev1 : z.1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
                filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht
                have ht' : y₀m.Xi ρ C.R < t := mem_Ioi.mp ht
                exact hz1_zero t (by linarith only [hXi4'', ht']) (by rw [hXi_eq]; exact le_of_lt ht')
              have hev2 : z.2 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
                filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht
                have ht' : y₀m.Xi ρ C.R < t := mem_Ioi.mp ht
                exact hz2_zero t (by linarith only [hXi4'', ht']) (by rw [hXi_eq]; exact le_of_lt ht')
              have h01 : dilOp z.1 x = 0 := by unfold dilOp; rw [hev1.deriv_eq, deriv_const, mul_zero, neg_zero]
              have h02 : dilOp z.2 x = 0 := by unfold dilOp; rw [hev2.deriv_eq, deriv_const, mul_zero, neg_zero]
              rw [h01, h02]; simp
        refine setIntegral_mono_on hint_z hint2 measurableSet_Ioi fun x hx => ?_
        have h1x : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith [mem_Ioi.mp hx])
        have heq : (((1 + x) * dilOp z.1 x) ^ 2 + ((1 + x) * dilOp z.2 x) ^ 2) * gw a₀ x =
            (1 + x) ^ 2 * ((dilOp z.1 x ^ 2 + dilOp z.2 x ^ 2) * gw a₀ x) := by ring
        rw [heq]
        exact le_mul_of_one_le_left (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ x).le) h1x
      have hΔ0_nn : 0 ≤ Δ₀ := by unfold Δ₀ deltaScale; exact mul_nonneg (M₀.eval_pos ha0.le).le (Real.rpow_pos_of_pos hβpos _).le
      calc x2Norm a₀ (dilOp z.1) (dilOp z.2)
          ≤ Nadm.eval a₀ * alphaEpsStar ν β₀ ρ M₀ Np Nadm (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α *
              √P₀ * Δ₀ := hmono_x2.trans hadm_g
        _ ≤ Nadm.eval a₀ * (8 * Nadm.eval a₀) * √P₀ * Δ₀ := by
            have := mul_le_mul_of_nonneg_left heps_le (Nadm.eval_pos ha0.le).le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)) hΔ0_nn
    have h1a : |S₀.sigmaFn (dilOp z.1) (dilOp z.2)| ≤ 1 / 24 := by
      have h1 := hσ_op _ _ hDz_mem.1 hDz_mem.2
      have hsqrt_div : √P₀ / P₀ ≤ β₀ ^ (-(1 / 2 : ℝ)) := by
        have heq : √P₀ / P₀ = P₀ ^ (-(1 / 2 : ℝ)) := by
          dsimp only [P₀]
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hP0.le]
          have hsq : refP ν β₀ ^ (1 / 2 : ℝ) * refP ν β₀ ^ (1 / 2 : ℝ) = refP ν β₀ := by
            rw [← Real.rpow_add hP0]; norm_num
          have hne : refP ν β₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP0 _).ne'
          calc refP ν β₀ ^ (1 / 2 : ℝ) / refP ν β₀ =
                refP ν β₀ ^ (1 / 2 : ℝ) / (refP ν β₀ ^ (1 / 2 : ℝ) * refP ν β₀ ^ (1 / 2 : ℝ)) := by rw [hsq]
            _ = (refP ν β₀ ^ (1 / 2 : ℝ))⁻¹ := by field_simp [hne]
        rw [heq]; exact Real.rpow_le_rpow_of_nonpos hβpos hP_ge_β (by norm_num)
      have hβ1p : β₀ ^ (1 - pExp ρ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hP2_eq : 8 * Nσ.eval a₀ * (Nadm.eval a₀ * Nadm.eval a₀ * M₀.eval a₀) = P2.eval a₀ := by
        dsimp only [P2]; simp [PosPoly.eval_mul, PosPoly.eval_const]
      have hP2_nn : 0 ≤ P2.eval a₀ := (P2.eval_pos ha0.le).le
      have h2 : Nσ.eval a₀ / P₀ * x2Norm a₀ (dilOp z.1) (dilOp z.2) ≤
          P2.eval (3 * Real.log β₀) * β₀ ^ (-(1 / 2 : ℝ)) := by
        calc Nσ.eval a₀ / P₀ * x2Norm a₀ (dilOp z.1) (dilOp z.2)
            ≤ Nσ.eval a₀ / P₀ * (Nadm.eval a₀ * (8 * Nadm.eval a₀) * √P₀ * Δ₀) :=
              mul_le_mul_of_nonneg_left hDz_x2 (div_nonneg (Nσ.eval_pos ha0.le).le hP0.le)
          _ = P2.eval a₀ * (√P₀ / P₀) * β₀ ^ (1 - pExp ρ) := by
              unfold Δ₀ deltaScale; rw [← hP2_eq]; ring
          _ ≤ P2.eval a₀ * (√P₀ / P₀) * 1 :=
              mul_le_mul_of_nonneg_left hβ1p (by positivity)
          _ = P2.eval a₀ * (√P₀ / P₀) := mul_one _
          _ ≤ P2.eval (3 * Real.log β₀) * β₀ ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul (P2.eval_mono ha0.le hscb.2.2.1) hsqrt_div
                (div_nonneg (Real.sqrt_nonneg _) hP0.le) (P2.eval_pos (by linarith [hscb.1, hscb.2.2.1])).le
      exact h1.trans (h2.trans (hβasy β₀ hβ_asy).1.2)
    have h1b : |S₀.sigmaFn (dilOp Vbu) (dilOp Vbv)| ≤ 1 / 24 := by
      have h1 := hσ_op _ _ hDVbu_m hDVbv_m
      have hdiv : Nσ.eval a₀ / P₀ ≤ Nσ.eval a₀ := div_le_self (Nσ.eval_pos ha0.le).le (by linarith)
      have h2 : Nσ.eval a₀ / P₀ * x2Norm a₀ (dilOp Vbu) (dilOp Vbv) ≤
          Nσ.eval (3 * Real.log β₀) * β₀ ^ (-(20 : ℝ)) := by
        calc Nσ.eval a₀ / P₀ * x2Norm a₀ (dilOp Vbu) (dilOp Vbv)
            ≤ Nσ.eval a₀ * β₀ ^ (-(20 : ℝ)) :=
              mul_le_mul hdiv hDVb_x2 (Real.sqrt_nonneg _) (Nσ.eval_pos ha0.le).le
          _ ≤ Nσ.eval (3 * Real.log β₀) * β₀ ^ (-(20 : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nσ.eval_mono ha0.le hscb.2.2.1)
                (Real.rpow_pos_of_pos hβpos _).le
      exact h1.trans (h2.trans (hβasy β₀ hβ_asy).2.2)
    have htri := abs_add_le (S₀.sigmaFn (dilOp z.1) (dilOp z.2)) (S₀.sigmaFn (dilOp Vbu) (dilOp Vbv))
    linarith
  -- Step 3: Combine into `1 / 2 ≤ y₀m.dPhaseG`
  unfold ChartState.dPhaseG
  dsimp only [y₀m] at hy₀m_A hterm1 hterm2 hterm3 ⊢
  have h1 := (abs_le.mp hterm1).1
  have h2 := (abs_le.mp hterm2).2
  have h3 := (abs_le.mp hterm3).2
  linarith

end ThermoBlowup.Dyn.Final.G


