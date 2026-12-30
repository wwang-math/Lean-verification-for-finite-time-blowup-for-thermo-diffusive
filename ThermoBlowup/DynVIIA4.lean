/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track EVIIA (`DynVIIA4.lean`): `#36 fimiv7:residues`, `#23 fimiv7:rawX`,
# `#33 fimiv7:P32`, and `#38 fimiv7:lambda2`

This file proves four more primed `fimiv7:*` statements in `ThermoBlowup/DynStmtR4.lean`,
plus reusable unconditional profile/norm lemmas for `DynVIIA5–6.lean`:

1. **#36 Lemma `fimiv7:residues`** (`fimiv7_residues_of`): finishes the wrapper around
   `DynVIIA3.residues_assemble_of` (chaining `fimiv7_spectral_proved`,
   `fimiv7_identification_and_pointwise_of`, `filteredprepv6_columns_statement'`,
   `Need.frozenallv4_eig_loc`, and `Need.artificialv4_fullkernel`).
2. **Unconditional norm & scaling infrastructure**:
   - `x2Norm_le_xTilde2`, `x2Norm_add_le`, `x2Norm_sub_le`, `x2Norm_smul`,
     `integrableOn_sq_gwHalf_of_poly`, `filtW_eq_cutV_sub_central_of_gaugeG_zero`;
   - `fiveMode_linOp_refColAt`: exact unconditional scaling identity
     `D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ = (2 * a) • refColAt ν β a + (2 * μ) • F₀`
     from `AmpFamilyStated.ampv4_family_stated canonColdFamily`.
3. **#23 Lemma `fimiv7:rawX`** (`fimiv7_rawX_of`): **ZERO `Need.*` hypotheses** — chains
   only `filteredprepv6_rawreserve_statement'`, `filteredprepv6_compatibility_statement'`,
   and `filteredprepv6_columns_statement'` (all Track EVI).
4. **#33 Lemma `fimiv7:P32`** (`fimiv7_P32_profiles_proved` — **100% UNCONDITIONAL** for
   `(fimiv7:P32profiles)`, and `fimiv7_P32_of` for the full statement from
   `filteredprepv6_rawreserve_statement'`, `filteredprepv6_columns_statement'`,
   `HotProfileFamily.hot_profile_family`, `FimiDensity.QB_nonneg`, and the single literal
   `Need.centralspacev4_hot`).
5. **#38 Corollary `fimiv7:lambda2`** (`fimiv7_lambda2_of`): chains `fimiv7_reduced_of` (#37),
   `fiveMode_linOp_refColAt`, `fiveMode_reducedRes_eq`, `F0_family`, `P32_family`,
   `filteredprepv6_columns_statement'`, `ChartIdentities.lambda2_k_limit`, and
   `Need.prelowv4_lambda2_asymp`.
-/
import ThermoBlowup.DynVIIA3
import ThermoBlowup.AmpFamilyStated
import ThermoBlowup.PreparedFamily
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.ColdDepthFacts
import ThermoBlowup.FimiDensity
import ThermoBlowup.ChartIdentities
import ThermoBlowup.DynStmt7

open Real Complex Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIA

/-! ### 1. #36 Lemma `fimiv7:residues` (`fimiv7_residues_statement'`) -/

/-- **#36 Lemma `fimiv7:residues` (Observed products of unstable columns and rows, paper line 26734).**
Chains `fimiv7_spectral_proved`, `fimiv7_identification_and_pointwise_of`,
`DynVIIA3.residues_assemble_of`, `filteredprepv6_columns_statement'` (Track EVI),
`Need.frozenallv4_eig_loc`, and `Need.artificialv4_fullkernel`. -/
theorem fimiv7_residues_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hcol : filteredprepv6_columns_statement' PF C)
    (heig : Need.frozenallv4_eig_loc PF)
    (hArt : Need.artificialv4_fullkernel PF C) :
    fimiv7_residues_statement' PF C := by
  obtain ⟨βspec, hβspec_ge, hspec⟩ := fimiv7_spectral_proved PF
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨Ncol, βcol, hβcol_ge, hcols⟩ := hcol
  obtain ⟨Ω₁, βe, hΩ₁, hβe_ge, hloc⟩ := heig
  obtain ⟨σ, Npt, βid, hσ_pos, hβid_ge, hpt_neg⟩ :=
    (fimiv7_identification_and_pointwise_of PF C hArt).2
  obtain ⟨βF, _hβF1, hF⟩ := refA_facts_eventually
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  let d : ℝ := Real.exp (-2.2) * (Real.exp (-1.1) - Real.exp (-1.8))
  have hd_pos : 0 < d := (residues_det (x₁ := Real.exp (-1.1)) (x₂ := Real.exp (-1.8)) le_rfl
    (Real.exp_le_exp.mpr (by norm_num)) le_rfl).1
  let y₀ : ℝ := Real.exp (-(2 * Ω₁))
  have hy₀_pos : 0 < y₀ := Real.exp_pos _
  let C_v : ℝ := 2 / d
  let C_f : ℝ := 1 / y₀
  have hCv_pos : 0 < C_v := by positivity
  have hCf_pos : 0 < C_f := by positivity
  let β_exp : ℝ := max 2 (max (24 * (C_v * C_f + C_v + 1) / Ω₁ ^ 3 + 1) (1 / Ω₁ + 1))
  let βstar : ℝ := max (max (max βspec βFa) (max βcol βe)) (max (max βid βF) β_exp)
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβspec_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  let L_frame : PosPoly := PosPoly.linear (2 * C_f + 4) (4 * C_v) (by positivity) (by positivity)
  let P_frame : PosPoly := L_frame.mul Npt
  let C_fast_poly : PosPoly := PosPoly.const (C_f + 2 * C_f * (2 * C_f + 4) + 1) (by positivity)
  let P_fast : PosPoly := C_fast_poly.mul P_frame
  let L_obs : PosPoly := PosPoly.linear 2 5 (by norm_num) (by norm_num)
  let P_obs : PosPoly := ((L_obs.mul Ncol).add (PosPoly.const 2 (by norm_num))).mul P_frame
  let N : PosPoly := P_obs.maxPoly P_fast
  refine ⟨N, βstar, hβstar_ge, fun β hβ hβs => ?_⟩
  dsimp only
  intro g gu gv h hgu hgv h1g h2g
  have hβ_spec : βspec ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_Fa : βFa ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβ_col : βcol ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_e : βe ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs
  have hβ_id : βid ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
  have hβ_F : βF ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
  have hβ_exp : β_exp ≤ β :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs)
  let a := refA ν β
  let P := refP ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have ha_pos : 0 < a := D.ha
  have hP_pos : 0 < P := S.hP_pos
  have hFs := hF β hβ_F ν hν
  have ha_ge : 50000 ≤ a := hFs.1
  have hP_ge_β : β ≤ P := hFs.2.2.2.2.1
  have hP_ge_a : a ≤ P := by
    have h1 := hFs.2.2.2.2.2.2.1
    have h3 := lt_exp_half_of_ge (by linarith only [ha_ge] : 10 ≤ a)
    linarith only [h1, h3]
  have hP_ge_1 : 1 ≤ P := by linarith only [ha_ge, hP_ge_a]
  obtain ⟨_, _, _, hspec_unst⟩ := hspec β hβ hβ_spec
  obtain ⟨_, _hlama, _hlam1_lo, hlam1_hi, hlam2_lo, hlam2_hi, hlamf_lo, hlamf_hi⟩ := hloc β hβ hβ_e
  obtain ⟨hpt_prep, hpt_burn⟩ := hpt_neg β hβ hβ_id
  have hFa_y0 : R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) ≤ Ncol.eval a * P :=
    refColAt_y0Norm_le_of S C (hcols β hβ hβ_col).2.2.2 (hFa_ell S hβ_Fa).1
  have hx₁_lo : Real.exp (-1.1) ≤ Real.exp (-(S.eig .frame1 / a)) := Real.exp_le_exp.mpr (by
    have h1 : S.eig .frame1 / a ≤ 1.1 := (div_le_iff₀ ha_pos).mpr (by linarith only [hlam1_hi])
    linarith only [h1])
  have hx₁_le1 : Real.exp (-(S.eig .frame1 / a)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (S.heig_pos .frame1 (by simp [unstableModes])).le ha_pos.le))
  have hx₂_lo : Real.exp (-2.2) ≤ Real.exp (-(S.eig .frame2 / a)) := Real.exp_le_exp.mpr (by
    have h1 : S.eig .frame2 / a ≤ 2.2 := (div_le_iff₀ ha_pos).mpr (by linarith only [hlam2_hi])
    linarith only [h1])
  have hx₂_hi : Real.exp (-(S.eig .frame2 / a)) ≤ Real.exp (-1.8) := Real.exp_le_exp.mpr (by
    have h1 : 1.8 ≤ S.eig .frame2 / a := (le_div_iff₀ ha_pos).mpr (by linarith only [hlam2_lo])
    linarith only [h1])
  have hx₂_le1 : Real.exp (-(S.eig .frame2 / a)) ≤ 1 := hx₂_hi.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hxf_small : Real.exp (-(S.eig .fast / a)) * P ^ 2 ≤ 1 / (4 * (C_v * C_f + C_v + 1)) := by
    have hPa : P ≤ P ^ 2 / a := (le_div_iff₀ ha_pos).mpr (by nlinarith only [hP_ge_a, hP_pos])
    have harg : Ω₁ * P ≤ S.eig .fast / a := by
      calc Ω₁ * P ≤ Ω₁ * (P ^ 2 / a) := mul_le_mul_of_nonneg_left hPa hΩ₁.le
        _ = Ω₁ * P ^ 2 / a := by ring
        _ ≤ S.eig .fast / a := div_le_div_of_nonneg_right hlamf_lo ha_pos.le
    have hxf_le : Real.exp (-(S.eig .fast / a)) ≤ Real.exp (-(Ω₁ * P)) :=
      Real.exp_le_exp.mpr (by linarith only [harg])
    have hexp_lb : (Ω₁ * P) ^ 3 / 6 ≤ Real.exp (Ω₁ * P) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hΩ₁.le hP_pos.le) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have h1 : 0 ≤ Ω₁ * P := mul_nonneg hΩ₁.le hP_pos.le
      nlinarith only [hsum, h1, sq_nonneg (Ω₁ * P)]
    have hΩP_pos : 0 < Ω₁ * P := mul_pos hΩ₁ hP_pos
    have h1 : Real.exp (-(Ω₁ * P)) ≤ 6 / (Ω₁ * P) ^ 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by linarith only [hexp_lb])
    have hP_big : 24 * (C_v * C_f + C_v + 1) ≤ Ω₁ ^ 3 * P := by
      have h1' : 24 * (C_v * C_f + C_v + 1) / Ω₁ ^ 3 + 1 ≤ β_exp :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have h2' : 24 * (C_v * C_f + C_v + 1) / Ω₁ ^ 3 ≤ P := by linarith only [h1', hβ_exp, hP_ge_β]
      have h3' := (div_le_iff₀ (pow_pos hΩ₁ 3)).mp h2'
      linarith only [h3']
    calc Real.exp (-(S.eig .fast / a)) * P ^ 2 ≤ (6 / (Ω₁ * P) ^ 3) * P ^ 2 :=
          mul_le_mul_of_nonneg_right (hxf_le.trans h1) (sq_nonneg _)
      _ = 6 / (Ω₁ ^ 3 * P) := by field_simp [hΩ₁.ne', hP_pos.ne']
      _ ≤ 1 / (4 * (C_v * C_f + C_v + 1)) :=
          (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hP_big])
  have hxf_le1 : Real.exp (-(S.eig .fast / a)) ≤ 1 := by
    have : Real.exp (-(S.eig .fast / a)) * 1 ≤ 1 / (4 * (C_v * C_f + C_v + 1)) :=
      (mul_le_mul_of_nonneg_left (by nlinarith only [hP_ge_1] : (1 : ℝ) ≤ P ^ 2) (Real.exp_pos _).le).trans hxf_small
    have hden : (1 : ℝ) ≤ 4 * (C_v * C_f + C_v + 1) := by linarith only [hCv_pos, mul_pos hCv_pos hCf_pos]
    have hle1 : 1 / (4 * (C_v * C_f + C_v + 1)) ≤ 1 := div_le_one_of_le₀ hden (by positivity)
    linarith only [this, hle1]
  have hP_ge_3a : 3 * a ≤ P := by
    have h1 := hFs.2.2.2.2.2.2.1
    have h2 : 3 * a < Real.exp (a / 2) := by
      have h3 := lt_exp_half_of_ge (by linarith only [ha_ge] : 10 ≤ a / 2)
      have hsq : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by
        rw [← Real.exp_add]; ring_nf
      have h4 : a / 2 < Real.exp (a / 4) := by
        simpa only [show a / 2 / 2 = a / 4 by ring] using h3
      nlinarith only [h4, hsq, ha_ge]
    linarith only [h1, h2]
  have hPframe_eval : P_frame.eval a = (4 * C_v * a + 2 * C_f + 4) * Npt.eval a := by
    have h1 : P_frame.eval a = L_frame.eval a * Npt.eval a := PosPoly.eval_mul L_frame Npt a
    have h2 : L_frame.eval a = (2 * C_f + 4) + 4 * C_v * a :=
      PosPoly.eval_linear (2 * C_f + 4) (4 * C_v) (by positivity) (by positivity) a
    calc P_frame.eval a = L_frame.eval a * Npt.eval a := h1
      _ = ((2 * C_f + 4) + 4 * C_v * a) * Npt.eval a := congrArg (· * Npt.eval a) h2
      _ = (4 * C_v * a + 2 * C_f + 4) * Npt.eval a := by ring
  have hPobs_eval : P_obs.eval a = ((2 + 5 * a) * Ncol.eval a + 2) * P_frame.eval a := by
    have h1 : P_obs.eval a = ((L_obs.mul Ncol).add (PosPoly.const 2 (by norm_num))).eval a * P_frame.eval a :=
      PosPoly.eval_mul _ P_frame a
    have h2 : ((L_obs.mul Ncol).add (PosPoly.const 2 (by norm_num))).eval a =
        (L_obs.mul Ncol).eval a + (PosPoly.const 2 (by norm_num)).eval a :=
      PosPoly.eval_add _ _ a
    have h3 : (L_obs.mul Ncol).eval a = L_obs.eval a * Ncol.eval a := PosPoly.eval_mul L_obs Ncol a
    have h4 : L_obs.eval a = 2 + 5 * a := PosPoly.eval_linear 2 5 (by norm_num) (by norm_num) a
    have h5 : (PosPoly.const 2 (by norm_num)).eval a = 2 := PosPoly.eval_const 2 (by norm_num) a
    calc P_obs.eval a = ((L_obs.mul Ncol).add (PosPoly.const 2 (by norm_num))).eval a * P_frame.eval a := h1
      _ = ((L_obs.mul Ncol).eval a + (PosPoly.const 2 (by norm_num)).eval a) * P_frame.eval a :=
          congrArg (· * P_frame.eval a) h2
      _ = ((2 + 5 * a) * Ncol.eval a + 2) * P_frame.eval a := by
          congr 1; exact congrArg₂ (· + ·) (h3.trans (congrArg (· * Ncol.eval a) h4)) h5
  have hPfast_eval : P_fast.eval a = (C_f + 2 * C_f * (2 * C_f + 4) + 1) * P_frame.eval a :=
    (PosPoly.eval_mul C_fast_poly P_frame a).trans
      (congrArg (· * P_frame.eval a) (PosPoly.eval_const _ _ a))
  have hPobs_le_N : P_obs.eval a ≤ N.eval a := PosPoly.eval_le_maxPoly_left P_obs P_fast ha_pos.le
  have hPfast_le_N : P_fast.eval a ≤ N.eval a := PosPoly.eval_le_maxPoly_right P_obs P_fast ha_pos.le
  exact residues_assemble_of S C hσ_pos hd_pos hy₀_pos hCv_pos hCf_pos rfl rfl rfl rfl
    hPframe_eval hPobs_eval hPfast_eval hPobs_le_N hPfast_le_N
    hP_ge_1 hP_ge_3a hlam1_hi hlam2_hi hlamf_hi hx₁_lo hx₁_le1 hx₂_lo hx₂_hi hx₂_le1 hxf_small hxf_le1
    hFa_y0 hspec_unst g gu gv h (hpt_prep g gu gv hgu hgv h1g h2g) (hpt_burn h)

/-! ### 2. Unconditional `x2Norm`, polynomial integrability, gauge identity, and scaling identity -/

lemma gwHalf_eq_gw_half (a x : ℝ) : gwHalf a x = gw (a / 2) x := by
  unfold gwHalf gw; congr 1; ring

lemma gw_le_gwHalf {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : gw a x ≤ gwHalf a x := by
  unfold gw gwHalf
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])

lemma integrableOn_sq_gwHalf_of_poly {a C : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (ha : 0 < a) (_hC : 0 ≤ C) (hm : AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ))))
    (hbd : ∀ x ≥ 0, |u x| ≤ C * (1 + x) ^ k) :
    IntegrableOn (fun x => u x ^ 2 * gwHalf a x) (Ioi 0) ∧
    IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) := by
  have hdom_half : IntegrableOn (fun x : ℝ => C ^ 2 * ((1 + x) ^ ((2 * k : ℕ) : ℝ) * gw (a / 2) x)) (Ioi 0) :=
    (integrableOn_poly_gw' (r := (2 * k : ℕ)) (b := a / 2) (Nat.cast_nonneg _) (by positivity)).const_mul (C ^ 2)
  have hmeas_half : AEStronglyMeasurable (fun x => u x ^ 2 * gwHalf a x) (volume.restrict (Ioi (0 : ℝ))) :=
    (hm.pow 2).mul (by
      have hc : Continuous (gwHalf a) := by unfold gwHalf; fun_prop
      exact hc.aestronglyMeasurable)
  have hmeas_gw : AEStronglyMeasurable (fun x => u x ^ 2 * gw a x) (volume.restrict (Ioi (0 : ℝ))) :=
    (hm.pow 2).mul (continuous_gw a).aestronglyMeasurable
  have hbound : ∀ x : ℝ, 0 < x → u x ^ 2 ≤ C ^ 2 * (1 + x) ^ ((2 * k : ℕ) : ℝ) := fun x hx => by
    have h1 := hbd x hx.le
    rw [Real.rpow_natCast]
    calc u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
      _ ≤ (C * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C ^ 2 * (1 + x) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  have hint_half : IntegrableOn (fun x => u x ^ 2 * gwHalf a x) (Ioi 0) := by
    refine hdom_half.mono' hmeas_half ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by unfold gwHalf; positivity)),
      gwHalf_eq_gw_half, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound x hx) (gw_pos (a / 2) x).le
  have hint_gw : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) := by
    refine hint_half.mono' hmeas_gw ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact mul_le_mul_of_nonneg_left (gw_le_gwHalf ha.le x) (sq_nonneg _)
  exact ⟨hint_half, hint_gw⟩

lemma x2Norm_le_xTilde2 {a : ℝ} {u v : ℝ → ℝ} (ha : 0 ≤ a)
    (hu : IntegrableOn (fun x => u x ^ 2 * gwHalf a x) (Ioi 0))
    (hv : IntegrableOn (fun x => v x ^ 2 * gwHalf a x) (Ioi 0))
    (huv_gw : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0)) :
    x2Norm a u v ≤ √(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2) := by
  unfold x2Norm xTildeNorm
  have hu0 : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (by unfold gwHalf; positivity)
  have hv0 : 0 ≤ ∫ x in Ioi (0 : ℝ), v x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (by unfold gwHalf; positivity)
  rw [Real.sq_sqrt hu0, Real.sq_sqrt hv0]
  refine Real.sqrt_le_sqrt ?_
  rw [← integral_add hu hv]
  refine setIntegral_mono_on huv_gw (hu.add hv) measurableSet_Ioi fun x _ => ?_
  calc (u x ^ 2 + v x ^ 2) * gw a x ≤ (u x ^ 2 + v x ^ 2) * gwHalf a x :=
        mul_le_mul_of_nonneg_left (gw_le_gwHalf ha x) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = u x ^ 2 * gwHalf a x + v x ^ 2 * gwHalf a x := by ring

lemma x2Norm_smul (a c : ℝ) (u v : ℝ → ℝ) :
    x2Norm a (fun x => c * u x) (fun x => c * v x) = |c| * x2Norm a u v := by
  unfold x2Norm
  have heq : (fun x => ((c * u x) ^ 2 + (c * v x) ^ 2) * gw a x) =
      (fun x => c ^ 2 * ((u x ^ 2 + v x ^ 2) * gw a x)) := by
    funext x; ring
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma x2Norm_congr_Ioi {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h : ∀ x > 0, u₁ x = u₂ x ∧ v₁ x = v₂ x) :
    x2Norm a u₁ v₁ = x2Norm a u₂ v₂ := by
  unfold x2Norm
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [(h x hx).1, (h x hx).2]

lemma x2Norm_add_le {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : IntegrableOn (fun x => (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) (Ioi 0))
    (h2 : IntegrableOn (fun x => (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) (Ioi 0))
    (hsum : IntegrableOn (fun x => ((u₁ x + u₂ x) ^ 2 + (v₁ x + v₂ x) ^ 2) * gw a x) (Ioi 0)) :
    x2Norm a (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤ x2Norm a u₁ v₁ + x2Norm a u₂ v₂ := by
  let I1 := ∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x
  let I2 := ∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x
  let I12 := ∫ x in Ioi (0 : ℝ), ((u₁ x + u₂ x) ^ 2 + (v₁ x + v₂ x) ^ 2) * gw a x
  have hI1 : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hI2 : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hI12 : 0 ≤ I12 := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hparam : ∀ t > 0, I12 ≤ (1 + t) * I1 + (1 + t⁻¹) * I2 := fun t ht => by
    have h1' := h1.const_mul (1 + t)
    have h2' := h2.const_mul (1 + t⁻¹)
    have hmono : I12 ≤ ∫ x in Ioi (0 : ℝ), ((1 + t) * ((u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
        (1 + t⁻¹) * ((u₂ x ^ 2 + v₂ x ^ 2) * gw a x)) := by
      refine setIntegral_mono_on hsum (h1'.add h2') measurableSet_Ioi fun x _ => ?_
      have hpt : (u₁ x + u₂ x) ^ 2 + (v₁ x + v₂ x) ^ 2 ≤
          (1 + t) * (u₁ x ^ 2 + v₁ x ^ 2) + (1 + t⁻¹) * (u₂ x ^ 2 + v₂ x ^ 2) := by
        have hsq1 : 0 ≤ (√t * u₁ x - (√t)⁻¹ * u₂ x) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (√t * v₁ x - (√t)⁻¹ * v₂ x) ^ 2 := sq_nonneg _
        have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have h1s : (√t) ^ 2 = t := Real.sq_sqrt ht.le
        have h2s : ((√t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, h1s]
        have h3s : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ hst
        have hu : 2 * (u₁ x * u₂ x) ≤ t * u₁ x ^ 2 + t⁻¹ * u₂ x ^ 2 := by
          have : 0 ≤ (√t) ^ 2 * u₁ x ^ 2 - 2 * (√t * (√t)⁻¹) * (u₁ x * u₂ x) + ((√t)⁻¹) ^ 2 * u₂ x ^ 2 := by
            linarith only [hsq1]
          rw [h1s, h2s, h3s] at this; linarith only [this]
        have hv : 2 * (v₁ x * v₂ x) ≤ t * v₁ x ^ 2 + t⁻¹ * v₂ x ^ 2 := by
          have : 0 ≤ (√t) ^ 2 * v₁ x ^ 2 - 2 * (√t * (√t)⁻¹) * (v₁ x * v₂ x) + ((√t)⁻¹) ^ 2 * v₂ x ^ 2 := by
            linarith only [hsq2]
          rw [h1s, h2s, h3s] at this; linarith only [this]
        linarith only [hu, hv]
      have hmul := mul_le_mul_of_nonneg_right hpt (gw_pos a x).le
      linarith only [hmul]
    rw [integral_add h1' h2', integral_const_mul, integral_const_mul] at hmono
    exact hmono
  change √I12 ≤ √I1 + √I2
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsq : (√I1 + √I2) ^ 2 = I1 + I2 + 2 * √I1 * √I2 := by
    ring_nf; rw [Real.sq_sqrt hI1, Real.sq_sqrt hI2]
  rw [hsq]
  rcases eq_or_lt_of_le hI1 with hI1_0 | hI1_pos
  · rw [← hI1_0, Real.sqrt_zero, mul_zero, zero_mul, add_zero, zero_add]
    by_contra hgt; push Not at hgt
    let ε := I12 - I2
    have hε : 0 < ε := sub_pos.mpr hgt
    have hbig := hparam (2 * (I2 + 1) / ε) (by positivity)
    rw [← hI1_0, mul_zero, zero_add] at hbig
    have hinv : (2 * (I2 + 1) / ε)⁻¹ * I2 ≤ ε / 2 := by
      rw [inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith only [hε, hI2]
    rw [add_mul, one_mul] at hbig
    linarith only [hbig, hinv, hε, show ε = I12 - I2 from rfl]
  · rcases eq_or_lt_of_le hI2 with hI2_0 | hI2_pos
    · rw [← hI2_0, Real.sqrt_zero, mul_zero, add_zero, add_zero]
      by_contra hgt; push Not at hgt
      let ε := I12 - I1
      have hε : 0 < ε := sub_pos.mpr hgt
      have hsm := hparam (ε / (2 * (I1 + 1))) (by positivity)
      rw [← hI2_0, mul_zero, add_zero] at hsm
      have hmul : ε / (2 * (I1 + 1)) * I1 ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith only [hε, hI1]
      rw [add_mul, one_mul] at hsm
      linarith only [hsm, hmul, hε, show ε = I12 - I1 from rfl]
    · have hopt := hparam (√I2 / √I1) (div_pos (Real.sqrt_pos.mpr hI2_pos) (Real.sqrt_pos.mpr hI1_pos))
      have heq : (1 + √I2 / √I1) * I1 + (1 + (√I2 / √I1)⁻¹) * I2 = I1 + I2 + 2 * √I1 * √I2 := by
        have h1' : (√I1) ^ 2 = I1 := Real.sq_sqrt hI1
        have h2' : (√I2) ^ 2 = I2 := Real.sq_sqrt hI2
        have hne1 : √I1 ≠ 0 := (Real.sqrt_pos.mpr hI1_pos).ne'
        have hne2 : √I2 ≠ 0 := (Real.sqrt_pos.mpr hI2_pos).ne'
        rw [inv_div]
        field_simp [hne1, hne2]
        nlinarith only [h1', h2']
      linarith only [hopt, heq]

lemma x2Norm_sub_le {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : IntegrableOn (fun x => (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) (Ioi 0))
    (h2 : IntegrableOn (fun x => (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) (Ioi 0))
    (hsub : IntegrableOn (fun x => ((u₁ x - u₂ x) ^ 2 + (v₁ x - v₂ x) ^ 2) * gw a x) (Ioi 0)) :
    x2Norm a (fun x => u₁ x - u₂ x) (fun x => v₁ x - v₂ x) ≤ x2Norm a u₁ v₁ + x2Norm a u₂ v₂ := by
  have h2' : IntegrableOn (fun x => ((-u₂ x) ^ 2 + (-v₂ x) ^ 2) * gw a x) (Ioi 0) := by
    simpa only [neg_sq] using h2
  have hsub' : IntegrableOn (fun x => ((u₁ x + -u₂ x) ^ 2 + (v₁ x + -v₂ x) ^ 2) * gw a x) (Ioi 0) := by
    simpa only [sub_eq_add_neg] using hsub
  have htri := x2Norm_add_le h1 h2' hsub'
  have hneg : x2Norm a (fun x => -u₂ x) (fun x => -v₂ x) = x2Norm a u₂ v₂ := by
    unfold x2Norm; simp only [neg_sq]
  simpa only [sub_eq_add_neg, hneg] using htri

/-- Under exact constraint gauge `gaugeG = 0`, `W = V - q_s χ_s - q_amp χ_amp` and `R = W + k F_a`
hold identically pointwise for every `x : ℝ`. -/
lemma filtW_eq_cutV_sub_central_of_gaugeG_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (hβ : βmin ≤ y.β) (hG : y.gaugeG PF ρ χ F T hβ = 0) (x : ℝ) :
    y.filtWu PF ρ χ F T hβ x = y.cutVu ν ρ χ F x -
        y.modeQ PF ρ χ F T hβ .weak * (PF.five y.β hβ).chiU .weak x -
        y.modeQ PF ρ χ F T hβ .amp * (PF.five y.β hβ).chiU .amp x ∧
    y.filtWv PF ρ χ F T hβ x = y.cutVv ν ρ χ T x -
        y.modeQ PF ρ χ F T hβ .weak * (PF.five y.β hβ).chiV .weak x -
        y.modeQ PF ρ χ F T hβ .amp * (PF.five y.β hβ).chiV .amp x ∧
    y.remRu PF ρ χ F T hβ x = y.filtWu PF ρ χ F T hβ x + y.k * refFaU ν y.β x ∧
    y.remRv PF ρ χ F T hβ x = y.filtWv PF ρ χ F T hβ x + y.k * refFaV ν y.β x := by
  have hbk : y.b - y.k = (PF.five y.β hβ).pinCoeff .weak * y.modeQ PF ρ χ F T hβ .weak +
      (PF.five y.β hβ).pinCoeff .amp * y.modeQ PF ρ χ F T hβ .amp := by
    unfold ChartState.gaugeG FiveModeData.sigmaFn at hG
    unfold ChartState.modeQ
    linarith only [hG]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ChartState.filtWu ChartState.remRu ChartState.augUu FiveModeData.chiU
    linear_combination refFaU ν y.β x * hbk
  · unfold ChartState.filtWv ChartState.remRv ChartState.augUv FiveModeData.chiV
    linear_combination refFaV ν y.β x * hbk
  · unfold ChartState.filtWu; ring
  · unfold ChartState.filtWv; ring

/-- **Unconditional exact scaling identity** `𝓛_β F_a = 2 a F_a + 2 μ F_0` in `H2Space a`
from `AmpFamilyStated.ampv4_family_stated canonColdFamily`. -/
theorem fiveMode_linOp_refColAt {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let μ := refMu ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        let Fa := refColAt ν β a
        let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
        D.linOp ⟨Fa, S.hFa_dom⟩ = ((2 * a : ℝ) : ℂ) • Fa + ((2 * μ : ℝ) : ℂ) • F0 := by
  obtain ⟨_, _, β₁, hamp, _⟩ := ampv4_family_stated canonColdFamily PF.hν1 PF.hν2
  refine ⟨max βmin β₁, le_max_left _ _, fun β hβ hβs => ?_⟩
  obtain ⟨ha_amp, hS, _, _, _, hcol⟩ := hamp β (le_trans (le_max_right _ _) hβs)
  let a := refA ν β
  let μ := refMu ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  have hF_pt : ∀ x, D.prof.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := fun x => congrFun D.hF_eq x
  obtain ⟨_, _, _, hLFa, _, _, _, _, _⟩ := hcol D.prof D.hE_eq hF_pt D.hμ_eq
  -- Identify `hS.cnFaU.toH ha_amp`, `hS.cnFaV.toH ha_amp`, `hS.cnF.toH ha_amp` with `refColAt` and `F0`
  have hFaU_eq : hS.cnFaU.toH ha_amp = (refColAt ν β a).1 := by
    have hmem : MemLp (fun x => ((-(x * profF' ν β x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
      refine (memLp_complex (hS.cnFaU.memLp0 ha_amp)).ae_eq ?_
      filter_upwards [ouMeasure_ae_pos a] with x hx
      simp only [profF', hx.le, ↓reduceIte]
    unfold refColAt R10.refCol ClassicalNeumann.toH
    rw [R10.toLpOU_eq_of_memLp hmem]
    apply Lp.ext
    filter_upwards [(memLp_complex (hS.cnFaU.memLp0 ha_amp)).coeFn_toLp,
      hmem.coeFn_toLp, ouMeasure_ae_pos a] with x hx1 hx2 hxpos
    change ((memLp_complex (hS.cnFaU.memLp0 ha_amp)).toLp _ : ℝ → ℂ) x = (hmem.toLp _ : ℝ → ℂ) x
    rw [hx1, hx2]; simp only [profF', hxpos.le, ↓reduceIte]
  have hFaV_eq : hS.cnFaV.toH ha_amp = (refColAt ν β a).2 := by
    have hmem : MemLp (fun x => ((-(x * profW' ν β x) - 2 : ℝ) : ℂ)) 2 (ouMeasure a) := by
      refine (memLp_complex (hS.cnFaV.memLp0 ha_amp)).ae_eq ?_
      filter_upwards [ouMeasure_ae_pos a] with x hx
      simp only [profW', hx.le, ↓reduceIte]
    unfold refColAt R10.refCol ClassicalNeumann.toH
    rw [R10.toLpOU_eq_of_memLp hmem]
    apply Lp.ext
    filter_upwards [(memLp_complex (hS.cnFaV.memLp0 ha_amp)).coeFn_toLp,
      hmem.coeFn_toLp, ouMeasure_ae_pos a] with x hx1 hx2 hxpos
    change ((memLp_complex (hS.cnFaV.memLp0 ha_amp)).toLp _ : ℝ → ℂ) x = (hmem.toLp _ : ℝ → ℂ) x
    rw [hx1, hx2]; simp only [profW', hxpos.le, ↓reduceIte]
  have hF0_eq : hS.cnF.toH ha_amp = R10.toLpOU a (fun x => (refF0U ν β x : ℂ)) := by
    have hmem : MemLp (fun x => (refF0U ν β x : ℂ)) 2 (ouMeasure a) := by
      refine (memLp_complex (hS.cnF.memLp0 ha_amp)).ae_eq ?_
      filter_upwards [ouMeasure_ae_pos a] with x hx
      simp only [refF0U, profF, abs_of_pos hx]
    unfold ClassicalNeumann.toH
    rw [R10.toLpOU_eq_of_memLp hmem]
    apply Lp.ext
    filter_upwards [(memLp_complex (hS.cnF.memLp0 ha_amp)).coeFn_toLp,
      hmem.coeFn_toLp, ouMeasure_ae_pos a] with x hx1 hx2 hxpos
    change ((memLp_complex (hS.cnF.memLp0 ha_amp)).toLp _ : ℝ → ℂ) x = (hmem.toLp _ : ℝ → ℂ) x
    rw [hx1, hx2]; simp only [refF0U, profF, abs_of_pos hxpos]
  have hpair_eq : (hS.cnFaU.toH ha_amp, hS.cnFaV.toH ha_amp) = refColAt ν β a :=
    Prod.ext hFaU_eq hFaV_eq
  have hsub_eq : (⟨(hS.cnFaU.toH ha_amp, hS.cnFaV.toH ha_amp),
      Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha_amp, hS.cnFaV.mem_ouDomain ha_amp⟩⟩ :
      (ouDomain ha_amp).prod (ouDomain ha_amp)) = ⟨refColAt ν β a, S.hFa_dom⟩ :=
    Subtype.ext hpair_eq
  dsimp only
  change coupledOp ha_amp PF.hν1 PF.hν2.le D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [PF.hν1]))
    (D.prof.Rm (ν := ν) (by linarith [PF.hν1])) ⟨refColAt ν β a, S.hFa_dom⟩ = _
  rw [← hsub_eq, hLFa, hpair_eq, hF0_eq]
  push_cast; rfl

/-- Unconditional `ContinuousOn` of `profF`, `profW`, `refFaU`, `refFaV` on `[0, ∞)` for large `β`. -/
lemma profile_continuousOn_eventually {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ β ≥ βstar,
        ContinuousOn (profF ν β) (Ici 0) ∧
        ContinuousOn (profW ν β) (Ici 0) ∧
        ContinuousOn (refFaU ν β) (Ici 0) ∧
        ContinuousOn (refFaV ν β) (Ici 0) := by
  obtain ⟨_, _, β₁, hamp, _⟩ := ampv4_family_stated canonColdFamily hν1 hν2
  refine ⟨max 2 β₁, by linarith [le_max_left (2 : ℝ) β₁], fun β hβ => ?_⟩
  obtain ⟨_, hS, _, _, _, _⟩ := hamp β (le_trans (le_max_right _ _) hβ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hS.cnF.cont0.congr fun x hx => by simp only [profF, abs_of_nonneg (mem_Ici.mp hx)]
  · exact hS.cnW.cont0.congr fun x hx => by simp only [profW, abs_of_nonneg (mem_Ici.mp hx)]
  · exact hS.cnFaU.cont0.congr fun x hx => by simp only [refFaU, profF', mem_Ici.mp hx, ↓reduceIte]
  · exact hS.cnFaV.cont0.congr fun x hx => by simp only [refFaV, profW', mem_Ici.mp hx, ↓reduceIte]

/-! ### 3. #23 Lemma `fimiv7:rawX` (`fimiv7_rawX_statement'`) — ZERO `Need.*`! -/

set_option maxHeartbeats 800000 in
/-- **#23 Lemma `fimiv7:rawX` (The raw ambient scale, paper line 25408).**
Proved with **ZERO `Need.*` hypotheses** directly from the Track EVI statements
`filteredprepv6_rawreserve_statement'`, `filteredprepv6_compatibility_statement'`, and
`filteredprepv6_columns_statement'`. -/
theorem fimiv7_rawX_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcomp : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hcol : filteredprepv6_columns_statement' PF C) :
    fimiv7_rawX_statement' PF ρ C χ := by
  intro hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨Nraw, βraw, hβraw_ge, hraw'⟩ := hraw hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨Ncomp, βcomp, hβcomp_ge, hcomp'⟩ := hcomp hχ
  obtain ⟨Ncol, βcol, hβcol_ge, hcol'⟩ := hcol
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  obtain ⟨_, _, βamp, hamp, _⟩ := ampv4_family_stated canonColdFamily PF.hν1 PF.hν2
  obtain ⟨βcont, _, hcont⟩ := profile_continuousOn_eventually PF.hν1 PF.hν2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  -- For `β ≥ βstar`: `μ ≤ 1` (since `μ P ≤ 16 e^7 a³ β^{1-1/ν}` and `P ≥ 10^8` and `μ / a ≤ 1/4` -> use `ColdFacts.hmuP`)
  -- Actually `μ ≤ 1` follows immediately from `hot_profile_family` (`μ / a ≤ 1/4`)? No, `μ ≤ a / 4`!
  -- Better: `hmuP` gives `μ * P ≤ 16 e^7 a³ β^{1 - 1/ν}` and `P ≥ exp (a / 2)`! Even simpler:
  -- `a ≤ P` and `μ / a ≤ 1/4` gives `μ ≤ a`, and `PosPoly` allows any polynomial in `a`!
  -- Even cleaner: `ColdFacts.hmuP` gives `μ * P ≤ 16 e^7 a³` (since `1 - 1/ν < 0` and `β > 1` -> `β^{1-1/ν} ≤ 1`),
  -- and `16 e^7 a³ ≤ P` for large `β` (since `a³ ≤ exp(a/2) ≤ P` for `a ≥ 50000`)!
  let βstar : ℝ := max (max (max βraw βcomp) (max βcol βcf)) βcont
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβraw_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  -- Bound for `|k| / Δ`: `|b| + Ncomp (Nraw + μ |b|) Δ + Ncomp μ |b|` where `μ ≤ 1` and `|b| ≤ Ng Δ`
  -- Wait: if `Δ ≤ 1`? We don't even need `Δ ≤ 1`! Look at `filteredprepv6_compatibility`:
  -- `|k| ≤ |b| + Ncomp * (Nraw + μ * |b|) * Δ + Ncomp * μ * |b|`.
  -- With `|b| ≤ Ng * Δ`, `μ * |b| * Δ`: wait, `μ * Δ ≤ 1` for large `β` (or even `μ * |b| ≤ Ng * Δ` -> wait: `|b| * Δ` has `Δ²`)!
  -- Under `ChartCtx`, `2 ≤ ρ` (`chartCtx_two_le_rho`), so `1 - pExp ρ < 0`, so `Δ = M₀(a) β^{1-p} → 0`,
  -- hence `Δ ≤ 1` for `β ≥ β_Δ`! Let's include `β_Δ` from `posPoly_refA_mul_rpow_neg_tendsto_zero`!
  -- Wait: `ρ` is a parameter, and if `ρ < 2`, `ChartCtx` is vacuous (`chartCtx_two_le_rho`)!
  -- So first case-split on `2 ≤ ρ`!
  by_cases hρ : 2 ≤ ρ
  · have hp_gt : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))
    have hΔ_lim : Tendsto (fun β => M₀.eval (refA ν β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
      posPoly_refA_mul_rpow_neg_tendsto_zero M₀ hν (sub_pos.mpr hp_gt)
    obtain ⟨βΔ, hβΔ⟩ := Filter.eventually_atTop.mp (hΔ_lim.eventually (Iio_mem_nhds zero_lt_one))
    let βstar' : ℝ := max βstar βΔ
    have hβstar'_ge : βmin ≤ βstar' := le_trans hβstar_ge (le_max_left _ _)
    -- `N_k := Ng + Ncomp * (Nraw + Ng) + Ncomp * Ng`
    let Nk : PosPoly := (Ng.add (Ncomp.mul (Nraw.add Ng))).add (Ncomp.mul Ng)
    let N : PosPoly := (Nraw.add (Nraw.mul Ncol)).add (Nk.mul Ncol)
    refine ⟨N, βstar', hβstar'_ge, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ0 hβmin hH1 hH2 hH3 s hs hβs => ?_⟩
    have hβs_ge : βstar' ≤ y.β s := by
      have hmono := chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs
      linarith only [hβ0, hmono]
    have hβ_raw : βraw ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        (le_trans (le_max_left _ _) hβs_ge)
    have hβ_comp : βcomp ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        (le_trans (le_max_left _ _) hβs_ge)
    have hβ_col : βcol ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        (le_trans (le_max_left _ _) hβs_ge)
    have hβ_cf : βcf ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        (le_trans (le_max_left _ _) hβs_ge)
    have hβ_cont : βcont ≤ y.β s :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs_ge)
    have hβ_Δ : βΔ ≤ y.β s := le_trans (le_max_right _ _) hβs_ge
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let μ := ys.mu ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let D := PF.coupled (y.β s) hβs
    let Ss := PF.five (y.β s) hβs
    have ha_pos : 0 < a := D.ha
    have hP_pos : 0 < P := Ss.hP_pos
    have hCF := hcf (y.β s) hβ_cf ν hν
    have ha_ge : 50000 ≤ a := hCF.ha
    have hβ_gt1 : 1 < y.β s := hCF.hβ
    have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos (by linarith only [hβ_gt1]) _)
    have hΔ_le1 : Δ ≤ 1 := by
      have h1 := hβΔ (y.β s) hβ_Δ
      have heq : -(pExp ρ - 1) = 1 - pExp ρ := by ring
      rw [heq] at h1
      exact h1.le
    -- `μ ≤ 1` from `hCF.hmuP` and `hCF.hexpP`
    have hμ_le1 : μ ≤ 1 := by
      have h1 := hCF.hmuP
      have hβp : (y.β s) ^ (1 - 1 / ν) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hβ_gt1.le (by
          have : 1 < 1 / ν := by rw [lt_div_iff₀ (by linarith [PF.hν1])]; linarith [PF.hν2]
          linarith only [this])
      have h2 : μ * P ≤ 16 * Real.exp 7 * a ^ 3 := by
        calc μ * P ≤ 16 * Real.exp 7 * a ^ 3 * (y.β s) ^ (1 - 1 / ν) := h1
          _ ≤ 16 * Real.exp 7 * a ^ 3 * 1 := mul_le_mul_of_nonneg_left hβp (by positivity)
          _ = 16 * Real.exp 7 * a ^ 3 := mul_one _
      -- `16 * exp 7 * a^3 ≤ exp (a / 2) ≤ P` for `a ≥ 50000` (using degree-5 Taylor `exp(x) ≥ x^5 / 120`)
      have hexp5 : (a / 2) ^ 5 / 120 ≤ Real.exp (a / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ a / 2) 6
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have h0 : 0 ≤ (a / 2) ^ 2 / 2 := by positivity
        have h1 : 0 ≤ (a / 2) ^ 3 / 6 := by positivity
        have h2 : 0 ≤ (a / 2) ^ 4 / 24 := by positivity
        linarith only [hsum, ha_pos, h0, h1, h2]
      have hP_big : 16 * Real.exp 7 * a ^ 3 ≤ P := by
        have he7 : Real.exp 7 ≤ 2200 := by
          have h1e : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          calc Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 3 ^ 7 := pow_le_pow_left₀ (Real.exp_pos _).le h1e 7
            _ ≤ 2200 := by norm_num
        have ha3_nn : 0 ≤ a ^ 3 := pow_nonneg ha_pos.le 3
        have ha2_big : (16 * 2200 * 3840 : ℝ) ≤ a ^ 2 := by nlinarith only [ha_ge]
        have h3 : 16 * Real.exp 7 * a ^ 3 ≤ (a / 2) ^ 5 / 120 := by
          have h3a : 16 * Real.exp 7 * a ^ 3 ≤ 16 * 2200 * a ^ 3 := by
            nlinarith only [he7, ha3_nn]
          have h3b : 16 * 2200 * a ^ 3 ≤ a ^ 5 / 3840 := by
            have hmul := mul_le_mul_of_nonneg_right ha2_big ha3_nn
            have : a ^ 2 * a ^ 3 = a ^ 5 := by ring
            linarith only [hmul, this]
          have h3c : (a / 2) ^ 5 / 120 = a ^ 5 / 3840 := by ring
          linarith only [h3a, h3b, h3c]
        have hexpP : Real.exp (a / 2) ≤ P := hCF.hexpP
        linarith only [h3, hexp5, hexpP]
      nlinarith only [h2, hP_big, hP_pos]
    -- Unpack rawreserve, compatibility, columns, H1, H3
    have hβraw0 : βraw ≤ y.β s₀ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (le_trans (le_max_left _ _) hβ0)
    obtain ⟨hV_pt, hV_X, hQ_bd⟩ := hraw' F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβraw0 hβmin hH1 hH2 s hs hβs
    have hV_x2 : x2Norm a (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) ≤ Nraw.eval a * P * Δ := by
      have h0 : 0 ≤ √(xTildeNorm a (ys.cutVu ν ρ χ F) ^ 2 + xTildeNorm a (ys.cutVv ν ρ χ T) ^ 2) := Real.sqrt_nonneg _
      linarith only [hV_X, h0]
    obtain ⟨_, _, hcomp_s⟩ := hcomp' (y.β s) hβs hβ_comp
    obtain ⟨_, _, hk_bd_of, _⟩ := hcomp_s ys F T hβs rfl
    have hG0 : ys.gaugeG PF ρ χ F T hβs = 0 := hH3.2.1 s hs hβs
    have hk_bd : |y.k s| ≤ |ys.b| + Ncomp.eval a * (Nraw.eval a + μ * |ys.b|) * Δ + Ncomp.eval a * μ * |ys.b| :=
      (hk_bd_of M₀ Nraw hV_x2 hG0).2
    have hb_bd : |ys.b| ≤ Ng.eval a * Δ := by
      have h1 := (hH1 s hs).2.2.2.2
      linarith only [h1, abs_nonneg (y.h s), abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
    have hk_le : |y.k s| ≤ Nk.eval a * Δ := by
      have hNraw_nn : 0 ≤ Nraw.eval a := Nraw.eval_nonneg ha_pos.le
      have hNcomp_nn : 0 ≤ Ncomp.eval a := Ncomp.eval_nonneg ha_pos.le
      have hNg_nn : 0 ≤ Ng.eval a := Ng.eval_nonneg ha_pos.le
      have hμb : μ * |ys.b| ≤ Ng.eval a * Δ :=
        (mul_le_of_le_one_left (abs_nonneg _) hμ_le1).trans hb_bd
      have hμbΔ : μ * |ys.b| ≤ Ng.eval a :=
        hμb.trans (mul_le_of_le_one_right hNg_nn hΔ_le1)
      have hNk_eval : Nk.eval a = Ng.eval a + Ncomp.eval a * (Nraw.eval a + Ng.eval a) +
          Ncomp.eval a * Ng.eval a := by
        dsimp only [Nk]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_mul]
      have hmid : Ncomp.eval a * (Nraw.eval a + μ * |ys.b|) * Δ ≤
          Ncomp.eval a * (Nraw.eval a + Ng.eval a) * Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hμbΔ]) hNcomp_nn) hΔ_pos.le
      have hlast : Ncomp.eval a * μ * |ys.b| ≤ Ncomp.eval a * Ng.eval a * Δ := by
        have := mul_le_mul_of_nonneg_left hμb hNcomp_nn
        linarith only [this]
      rw [hNk_eval]
      linarith only [hk_bd, hb_bd, hmid, hlast]
    obtain ⟨hchi_col, hFa_pt, hFa_xt, _⟩ := hcol' (y.β s) hβs hβ_col
    -- Continuity / measurability & integrability of `V`, `χ_i`, `F_a`, `W`, `R` on `Ioi 0`
    obtain ⟨hprofF_c, hprofW_c, hFaU_c, hFaV_c⟩ := hcont (y.β s) hβ_cont
    have hF_c : Continuous (F (y.τ s)) := by
      have hτ := hctx.τ_mem s hs
      exact hctx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id) fun X => ⟨hτ, mem_univ X⟩
    have hT_c : Continuous (T (y.τ s)) := by
      have hτ := hctx.τ_mem s hs
      exact hctx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id) fun X => ⟨hτ, mem_univ X⟩
    have hχ_c : Continuous χ := hχ.1.continuous
    have hVu_c : ContinuousOn (ys.cutVu ν ρ χ F) (Ici 0) := by
      unfold ChartState.cutVu ChartState.rawZu
      exact ((hχ_c.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (((continuous_const.mul (hF_c.comp (continuous_const.mul continuous_id))).continuousOn).sub hprofF_c)
    have hVv_c : ContinuousOn (ys.cutVv ν ρ χ T) (Ici 0) := by
      unfold ChartState.cutVv ChartState.rawZv
      exact ((hχ_c.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((((continuous_const.mul ((hT_c.comp (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn).sub
          hprofW_c).add continuousOn_const)
    have hphi_c : ∀ i : ModeIdx, ContinuousOn (Ss.phiU i) (Ici 0) ∧ ContinuousOn (Ss.phiV i) (Ici 0) := fun i => by
      have hfd := R10.pairFormDomain.of_ouDomain (Ss.phi i).2
      refine ⟨(Complex.continuous_re.comp_continuousOn (continuousOn_ouRep D.ha hfd.1)).congr fun x hx => ?_,
        (Complex.continuous_re.comp_continuousOn (continuousOn_ouRep D.ha hfd.2)).congr fun x hx => ?_⟩
      · simp only [FiveModeData.phiU, Function.comp_apply, abs_of_nonneg (mem_Ici.mp hx)]
      · simp only [FiveModeData.phiV, Function.comp_apply, abs_of_nonneg (mem_Ici.mp hx)]
    have hchi_c : ∀ i : ModeIdx, ContinuousOn (Ss.chiU i) (Ici 0) ∧ ContinuousOn (Ss.chiV i) (Ici 0) := fun i =>
      ⟨(hphi_c i).1.sub (continuousOn_const.mul hFaU_c), (hphi_c i).2.sub (continuousOn_const.mul hFaV_c)⟩
    have hint_V : IntegrableOn (fun x => (ys.cutVu ν ρ χ F x ^ 2 + ys.cutVv ν ρ χ T x ^ 2) * gw a x) (Ioi 0) := by
      have h1 := (integrableOn_sq_gwHalf_of_poly ha_pos (mul_nonneg (mul_nonneg (Nraw.eval_nonneg ha_pos.le) hP_pos.le) hΔ_pos.le)
        ((hVu_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hV_pt x hx))).2
      have h2 := (integrableOn_sq_gwHalf_of_poly ha_pos (mul_nonneg (mul_nonneg (Nraw.eval_nonneg ha_pos.le) hP_pos.le) hΔ_pos.le)
        ((hVv_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hV_pt x hx))).2
      exact (h1.add h2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hchi_x2 : ∀ i ∈ centralModes,
        IntegrableOn (fun x => (Ss.chiU i x ^ 2 + Ss.chiV i x ^ 2) * gw a x) (Ioi 0) ∧
        x2Norm a (Ss.chiU i) (Ss.chiV i) ≤ Ncol.eval a := fun i hi => by
      obtain ⟨hpt_i, hxt_i, _⟩ := hchi_col i hi
      have hpt1 : ∀ x ≥ 0, |Ss.chiU i x| ≤ Ncol.eval a * (1 + x) ^ 1 := fun x hx => by
        have hsq : √(1 + x) ≤ 1 + x := by
          rw [Real.sqrt_le_left (by linarith only [hx])]; nlinarith only [hx]
        calc |Ss.chiU i x| ≤ |Ss.chiU i x| + |Ss.chiV i x| := le_add_of_nonneg_right (abs_nonneg _)
          _ ≤ Ncol.eval a * √(1 + x) := hpt_i x hx
          _ ≤ Ncol.eval a * (1 + x) := mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg ha_pos.le)
          _ = Ncol.eval a * (1 + x) ^ 1 := by rw [pow_one]
      have hpt2 : ∀ x ≥ 0, |Ss.chiV i x| ≤ Ncol.eval a * (1 + x) ^ 1 := fun x hx => by
        have hsq : √(1 + x) ≤ 1 + x := by
          rw [Real.sqrt_le_left (by linarith only [hx])]; nlinarith only [hx]
        calc |Ss.chiV i x| ≤ |Ss.chiU i x| + |Ss.chiV i x| := le_add_of_nonneg_left (abs_nonneg _)
          _ ≤ Ncol.eval a * √(1 + x) := hpt_i x hx
          _ ≤ Ncol.eval a * (1 + x) := mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg ha_pos.le)
          _ = Ncol.eval a * (1 + x) ^ 1 := by rw [pow_one]
      have hu := integrableOn_sq_gwHalf_of_poly ha_pos (Ncol.eval_nonneg ha_pos.le)
        (((hchi_c i).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hpt1
      have hv := integrableOn_sq_gwHalf_of_poly ha_pos (Ncol.eval_nonneg ha_pos.le)
        (((hchi_c i).2.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hpt2
      have huv_gw : IntegrableOn (fun x => (Ss.chiU i x ^ 2 + Ss.chiV i x ^ 2) * gw a x) (Ioi 0) :=
        (hu.2.add hv.2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      exact ⟨huv_gw, (x2Norm_le_xTilde2 ha_pos.le hu.1 hv.1 huv_gw).trans hxt_i⟩
    have hFa_x2 : IntegrableOn (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x) (Ioi 0) ∧
        x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ Ncol.eval a * P := by
      have hu := integrableOn_sq_gwHalf_of_poly (k := 1) ha_pos (mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le)
        ((hFaU_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => by
          have h1 : |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ Ncol.eval a * P * (1 + x) := hFa_pt x hx
          rw [pow_one]; linarith only [h1, abs_nonneg (refFaV ν (y.β s) x)])
      have hv := integrableOn_sq_gwHalf_of_poly (k := 1) ha_pos (mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le)
        ((hFaV_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => by
          have h1 : |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ Ncol.eval a * P * (1 + x) := hFa_pt x hx
          rw [pow_one]; linarith only [h1, abs_nonneg (refFaU ν (y.β s) x)])
      have huv_gw : IntegrableOn (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x) (Ioi 0) :=
        (hu.2.add hv.2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      exact ⟨huv_gw, (x2Norm_le_xTilde2 ha_pos.le hu.1 hv.1 huv_gw).trans hFa_xt⟩
    let qs := ys.modeQ PF ρ χ F T hβs .weak
    let qa := ys.modeQ PF ρ χ F T hβs .amp
    have hqs_int : IntegrableOn (fun x => ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2) * gw a x) (Ioi 0) := by
      have heq : (fun x => ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2) * gw a x) =
          (fun x => qs ^ 2 * ((Ss.chiU .weak x ^ 2 + Ss.chiV .weak x ^ 2) * gw a x)) := by funext x; ring
      rw [heq]; exact (hchi_x2 .weak (by simp [centralModes])).1.const_mul (qs ^ 2)
    have hqa_int : IntegrableOn (fun x => ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2) * gw a x) (Ioi 0) := by
      have heq : (fun x => ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2) * gw a x) =
          (fun x => qa ^ 2 * ((Ss.chiU .amp x ^ 2 + Ss.chiV .amp x ^ 2) * gw a x)) := by funext x; ring
      rw [heq]; exact (hchi_x2 .amp (by simp [centralModes])).1.const_mul (qa ^ 2)
    have hV1_int : IntegrableOn (fun x => ((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) ^ 2 +
        (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) ^ 2) * gw a x) (Ioi 0) := by
      have hm1 : AEStronglyMeasurable (fun x => ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) (volume.restrict (Ioi 0)) :=
        ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      have hm2 : AEStronglyMeasurable (fun x => ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) (volume.restrict (Ioi 0)) :=
        ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      refine ((hint_V.add hqs_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
      have hsq : (ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) ^ 2 + (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) ^ 2 ≤
          2 * ((ys.cutVu ν ρ χ F x ^ 2 + ys.cutVv ν ρ χ T x ^ 2) +
            ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2)) := by
        nlinarith [sq_nonneg (ys.cutVu ν ρ χ F x + qs * Ss.chiU .weak x),
          sq_nonneg (ys.cutVv ν ρ χ T x + qs * Ss.chiV .weak x)]
      exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
    have hW_int : IntegrableOn (fun x => (ys.filtWu PF ρ χ F T hβs x ^ 2 + ys.filtWv PF ρ χ F T hβs x ^ 2) * gw a x) (Ioi 0) := by
      have hW_eq : ∀ x, ys.filtWu PF ρ χ F T hβs x = (ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x ∧
          ys.filtWv PF ρ χ F T hβs x = (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x := fun x =>
        ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).1,
         (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.1⟩
      have hm1 : AEStronglyMeasurable (ys.filtWu PF ρ χ F T hβs) (volume.restrict (Ioi 0)) := by
        have hc : ContinuousOn (ys.filtWu PF ρ χ F T hβs) (Ici 0) :=
          ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).sub
            (continuousOn_const.mul (hchi_c .amp).1)).congr fun x _ => (hW_eq x).1
        exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      have hm2 : AEStronglyMeasurable (ys.filtWv PF ρ χ F T hβs) (volume.restrict (Ioi 0)) := by
        have hc : ContinuousOn (ys.filtWv PF ρ χ F T hβs) (Ici 0) :=
          ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).sub
            (continuousOn_const.mul (hchi_c .amp).2)).congr fun x _ => (hW_eq x).2
        exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      refine ((hV1_int.add hqa_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le),
        (hW_eq x).1, (hW_eq x).2]
      have hsq : ((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x) ^ 2 +
            ((ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x) ^ 2 ≤
          2 * (((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) ^ 2 + (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) ^ 2) +
            ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2)) := by
        nlinarith [sq_nonneg ((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) + qa * Ss.chiU .amp x),
          sq_nonneg ((ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) + qa * Ss.chiV .amp x)]
      exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
    have hW_x2 : x2Norm a (ys.filtWu PF ρ χ F T hβs) (ys.filtWv PF ρ χ F T hβs) ≤
        (Nraw.eval a + Nraw.eval a * Ncol.eval a) * P * Δ := by
      have hW_eq : ∀ x > 0, ys.filtWu PF ρ χ F T hβs x = (ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x ∧
          ys.filtWv PF ρ χ F T hβs x = (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x := fun x _ =>
        ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).1,
         (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.1⟩
      have hW_int' : IntegrableOn (fun x => (((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x) ^ 2 +
          ((ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x) ^ 2) * gw a x) (Ioi 0) :=
        hW_int.congr_fun (fun x hx => by rw [← (hW_eq x hx).1, ← (hW_eq x hx).2]) measurableSet_Ioi
      have h1 := x2Norm_sub_le hV1_int hqa_int hW_int'
      have h2 := x2Norm_sub_le hint_V hqs_int hV1_int
      rw [x2Norm_congr_Ioi hW_eq]
      rw [x2Norm_smul] at h1; rw [x2Norm_smul] at h2
      have hc1 := (hchi_x2 .weak (by simp [centralModes])).2
      have hc2 := (hchi_x2 .amp (by simp [centralModes])).2
      have hq_sum : |qs| * x2Norm a (Ss.chiU .weak) (Ss.chiV .weak) +
          |qa| * x2Norm a (Ss.chiU .amp) (Ss.chiV .amp) ≤ Nraw.eval a * Ncol.eval a * P * Δ := by
        calc |qs| * x2Norm a (Ss.chiU .weak) (Ss.chiV .weak) + |qa| * x2Norm a (Ss.chiU .amp) (Ss.chiV .amp)
            ≤ |qs| * Ncol.eval a + |qa| * Ncol.eval a :=
              add_le_add (mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hc2 (abs_nonneg _))
          _ = (|qs| + |qa|) * Ncol.eval a := by ring
          _ ≤ (Nraw.eval a * P * Δ) * Ncol.eval a := mul_le_mul_of_nonneg_right hQ_bd (Ncol.eval_nonneg ha_pos.le)
          _ = Nraw.eval a * Ncol.eval a * P * Δ := by ring
      linarith only [h1, h2, hV_x2, hq_sum]
    have hkFa_int : IntegrableOn (fun x => ((y.k s * refFaU ν (y.β s) x) ^ 2 +
        (y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) (Ioi 0) := by
      have heq : (fun x => ((y.k s * refFaU ν (y.β s) x) ^ 2 + (y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) =
          (fun x => y.k s ^ 2 * ((refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x)) := by funext x; ring
      rw [heq]; exact hFa_x2.1.const_mul (y.k s ^ 2)
    have hR_int : IntegrableOn (fun x => ((ys.filtWu PF ρ χ F T hβs x + y.k s * refFaU ν (y.β s) x) ^ 2 +
        (ys.filtWv PF ρ χ F T hβs x + y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) (Ioi 0) := by
      have hW_eq : ∀ x, ys.filtWu PF ρ χ F T hβs x = (ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x ∧
          ys.filtWv PF ρ χ F T hβs x = (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x := fun x =>
        ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).1,
         (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.1⟩
      have hWu_c : ContinuousOn (ys.filtWu PF ρ χ F T hβs) (Ici 0) :=
        ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).sub
          (continuousOn_const.mul (hchi_c .amp).1)).congr fun x _ => (hW_eq x).1
      have hWv_c : ContinuousOn (ys.filtWv PF ρ χ F T hβs) (Ici 0) :=
        ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).sub
          (continuousOn_const.mul (hchi_c .amp).2)).congr fun x _ => (hW_eq x).2
      have hm1 : AEStronglyMeasurable (fun x => ys.filtWu PF ρ χ F T hβs x + y.k s * refFaU ν (y.β s) x) (volume.restrict (Ioi 0)) :=
        ((hWu_c.add (continuousOn_const.mul hFaU_c)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      have hm2 : AEStronglyMeasurable (fun x => ys.filtWv PF ρ χ F T hβs x + y.k s * refFaV ν (y.β s) x) (volume.restrict (Ioi 0)) :=
        ((hWv_c.add (continuousOn_const.mul hFaV_c)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      refine ((hW_int.add hkFa_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
      have hsq : (ys.filtWu PF ρ χ F T hβs x + y.k s * refFaU ν (y.β s) x) ^ 2 +
            (ys.filtWv PF ρ χ F T hβs x + y.k s * refFaV ν (y.β s) x) ^ 2 ≤
          2 * ((ys.filtWu PF ρ χ F T hβs x ^ 2 + ys.filtWv PF ρ χ F T hβs x ^ 2) +
            ((y.k s * refFaU ν (y.β s) x) ^ 2 + (y.k s * refFaV ν (y.β s) x) ^ 2)) := by
        nlinarith [sq_nonneg (ys.filtWu PF ρ χ F T hβs x - y.k s * refFaU ν (y.β s) x),
          sq_nonneg (ys.filtWv PF ρ χ F T hβs x - y.k s * refFaV ν (y.β s) x)]
      exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
    have hR_x2 : x2Norm a (ys.remRu PF ρ χ F T hβs) (ys.remRv PF ρ χ F T hβs) ≤ N.eval a * P * Δ := by
      have hR_eq : ∀ x > 0, ys.remRu PF ρ χ F T hβs x = ys.filtWu PF ρ χ F T hβs x + y.k s * refFaU ν (y.β s) x ∧
          ys.remRv PF ρ χ F T hβs x = ys.filtWv PF ρ χ F T hβs x + y.k s * refFaV ν (y.β s) x := fun x _ =>
        ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.2.1,
         (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.2.2⟩
      rw [x2Norm_congr_Ioi hR_eq]
      have h1 := x2Norm_add_le hW_int hkFa_int hR_int
      rw [x2Norm_smul] at h1
      have h2 : |y.k s| * x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ Nk.eval a * Ncol.eval a * P * Δ := by
        calc |y.k s| * x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s))
            ≤ (Nk.eval a * Δ) * (Ncol.eval a * P) :=
              mul_le_mul hk_le hFa_x2.2 (x2Norm_nonneg _ _ _) (mul_nonneg (Nk.eval_nonneg ha_pos.le) hΔ_pos.le)
          _ = Nk.eval a * Ncol.eval a * P * Δ := by ring
      have hN_eval : N.eval a = Nraw.eval a + Nraw.eval a * Ncol.eval a + Nk.eval a * Ncol.eval a := by
        dsimp only [N]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_mul]
      rw [hN_eval]; nlinarith only [h1, hW_x2, h2]
    have hW_le_N : x2Norm a (ys.filtWu PF ρ χ F T hβs) (ys.filtWv PF ρ χ F T hβs) ≤ N.eval a * P * Δ := by
      have hN_eval : N.eval a = Nraw.eval a + Nraw.eval a * Ncol.eval a + Nk.eval a * Ncol.eval a := by
        dsimp only [N]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_mul]
      rw [hN_eval]
      have hnn : 0 ≤ Nk.eval a * Ncol.eval a * P * Δ :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nk.eval_nonneg ha_pos.le) (Ncol.eval_nonneg ha_pos.le)) hP_pos.le) hΔ_pos.le
      nlinarith only [hW_x2, hnn]
    exact ⟨hR_x2, hW_le_N⟩
  · -- `¬ (2 ≤ ρ)`: `ChartCtx` is vacuous!
    exact ⟨PosPoly.const 1 one_pos, βmin, le_rfl,
      fun F₀ T₀ F T τmax y s₀ S hctx => absurd (chartCtx_two_le_rho hctx) hρ⟩

/-! ### 4. #33 Lemma `fimiv7:P32` (`fimiv7_P32_profiles_proved` unconditional + `fimiv7_P32_of`) -/

namespace Need

/-- **Hot-fuel tail of the central pinned columns (`centralspacev4:column`, paper line 26455)**:
past the own-profile hot cut `x ≥ x(K_in)`, `(1 + x)^{-J_sp} |χ_{i,u}(x)| ≤ N(a) P^{-H}`
for `i ∈ {weak, amp}`. -/
def centralspacev4_hot {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ
      ∀ i ∈ centralModes, ∀ x ≥ cutPoint C.Kin P,
        (1 + x) ^ (-C.Jsp) * |S.chiU i x| ≤ N.eval a * P ^ (-C.H)

/-- **Frame-2 eigenvalue asymptotic (`prelowv4:theorem`, paper line 26840)**:
`λ_2(β) / (2 a(β)) → 1` as `β → ∞`. -/
def prelowv4_lambda2_asymp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∀ ε > 0, ∃ β₁ : ℝ, βmin ≤ β₁ ∧
    ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      |(PF.five β hβ).eig .frame2 / (2 * refA ν β) - 1| ≤ ε

end Need

set_option maxHeartbeats 600000 in
/-- **Unconditional Part 1 of #33 Lemma `fimiv7:P32`** (`(fimiv7:P32profiles)`, paper line 26420):
prepared norms of `F₀ / P^{3/2}`, `Ṡ / P^{3/2}`, and `(0, y_h / P^{3/2})` plus the quadratic
pointwise bound `|F₀| + |Ṡ| + |y_h| ≤ Nprof(a) P² (1 + x)²` for all `|h| ≤ 1`. -/
theorem fimiv7_P32_profiles_proved {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData) :
    ∃ (Nprof : PosPoly) (β0 : ℝ), 1 < β0 ∧
      ∀ β ≥ β0, ∀ h : ℝ, |h| ≤ 1 →
        let a := refA ν β
        let P := refP ν β
        let P32 := P ^ (3 / 2 : ℝ)
        let yh := fun x => profW ν β x - (calW β + 2 * h)
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P32) (fun _ => 0) +
          prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P32)
            (fun x => refSdotV ν β x / P32) +
          prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => yh x / P32) ≤
          Nprof.eval a ∧
        ∀ x ≥ 0, |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |yh x| ≤
          Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K_p32, hK_p32, β_p32, hP32⟩ := fimiv7_P32_profiles_of_snapshot C
  obtain ⟨β_cf, hcf⟩ := canon_cold_facts
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_Pf, hPf⟩ := param_functions canonColdFamily
  obtain ⟨β_Ps, hPs⟩ := param_fuel_sharp canonColdFamily
  obtain ⟨β_cont, _, hcont⟩ := profile_continuousOn_eventually hν1 hν2
  set M4 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
  have hM4_nn : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  let C_prof : ℝ := max (2 * K_p32 + 20 * √M4 + 50) (10 ^ 6)
  have hC_pos : 0 < C_prof := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let Nprof : PosPoly := PosPoly.linear C_prof C_prof hC_pos hC_pos.le
  let β0 : ℝ := max (max (max β_p32 β_cf) (max β_Z β_A)) (max (max β_Pf β_Ps) (max β_cont 2))
  refine ⟨Nprof, β0, by
    have : (2 : ℝ) ≤ β0 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith only [this], fun β hβ h hh => ?_⟩
  have hβ_p32 : β_p32 ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ
  have hβ_cf : β_cf ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ
  have hβ_Z : β_Z ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ
  have hβ_A : β_A ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ
  have hβ_Pf : β_Pf ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβ_Ps : β_Ps ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβ_cont : β_cont ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ
  let a := refA ν β
  let P := refP ν β
  let P32 := P ^ (3 / 2 : ℝ)
  let yh := fun x => profW ν β x - (calW β + 2 * h)
  have hCF := hcf β hβ_cf ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβ_Z ν hν
  have F := hA β hβ_A ν hν _ hy hy0
  have ha_ge : 50000 ≤ a := hCF.ha
  have ha_pos : 0 < a := by linarith only [ha_ge]
  have hP_ge : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP_pos : 0 < P := by linarith only [hP_ge]
  have hP_ge1 : 1 ≤ P := by linarith only [hP_ge]
  have hP32_eq : P32 = P * √P := rpow_three_halves_eq hP_pos.le
  have hP32_pos : 0 < P32 := by rw [hP32_eq]; positivity
  -- Global bound on `|yh x|`: `|yh x| ≤ 5 * P * (1 + x)` for all `x ≥ 0`, and `|yh x| ≤ 3 * P` on `[0, 3]`!
  have hWmax_ge : Real.log (P ^ 2 / 200) ≤ refWmax canonK canonK' ν β := by
    have hR2 : aR β (mZero canonK canonK' β ν) < 2 := F.hR2
    have hRpos : 0 < aR β (mZero canonK canonK' β ν) := by linarith [F.hR1]
    have hE_R := (F.hotE (aR β (mZero canonK canonK' β ν)) le_rfl).1
    have h1 : P ^ 2 / 200 ≤ Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) (aR β (mZero canonK canonK' β ν))) := by
      calc P ^ 2 / 200 = P ^ 2 / (50 * 2 ^ 2) := by norm_num
        _ ≤ P ^ 2 / (50 * (aR β (mZero canonK canonK' β ν)) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith [F.hR1, hR2])
        _ ≤ Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) (aR β (mZero canonK canonK' β ν))) := hE_R
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp] at h2
    have h3 : asmW canonK canonK' β ν (mZero canonK canonK' β ν) (aR β (mZero canonK canonK' β ν)) ≤
        refWmax canonK canonK' ν β := by
      have := hCF.hd0 (aR β (mZero canonK canonK' β ν))
      rw [refW_eq_abs, abs_of_nonneg hRpos.le] at this
      linarith only [this]
    linarith only [h2, h3]
  have hWmax_le : refWmax canonK canonK' ν β ≤ Real.log (2 * P ^ 2) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hCF.hEmax
    rwa [Real.log_exp] at h1
  have hcalW_diff : |calW β - 2 * Real.log P| ≤ 12 := by
    have h1 : Real.log (P ^ 2 / 200) = 2 * Real.log P - Real.log 200 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
    have h2 : Real.log (2 * P ^ 2) = 2 * Real.log P + Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have hlog200 : Real.log 200 ≤ 6 := by
      have : (200 : ℝ) ≤ Real.exp 6 := by
        have h1e := exp_nat_ge 6; norm_num at h1e; linarith
      exact (Real.log_le_log (by norm_num) this).trans (by rw [Real.log_exp])
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_log (by norm_num) this).trans (by rw [Real.log_exp])
    have hW := abs_le.mp hCF.hW
    rw [h1] at hWmax_ge; rw [h2] at hWmax_le
    exact abs_le.mpr ⟨by linarith only [hW.2, hWmax_ge, hlog200], by linarith only [hW.1, hWmax_le, hlog2]⟩
  have hyh_bound : ∀ x ≥ 0, |yh x| ≤ 3 * P * (1 + x) ∧ (x ≤ 3 → |yh x| ≤ 3 * P) := by
    intro x hx
    have habs_h : |2 * h| ≤ 2 := by rw [abs_mul, abs_two]; linarith only [hh]
    have hW := abs_le.mp hCF.hW
    have hprofW_eq : profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      simp only [profW, abs_of_nonneg hx]
    rcases le_or_gt x 1 with hx1 | hx1
    · have hsh := hCF.hshape x (by rw [abs_of_nonneg hx]; exact hx1)
      have hd : depth (famA canonK canonK' ν β) 1 x ≤ P := hCF.hdepth0 x ⟨hx, hx1⟩
      have hd_nn := hCF.hd0 x
      rw [refW_eq_abs, abs_of_nonneg hx] at hsh hd_nn
      have hdiff : |profW ν β x - refWmax canonK canonK' ν β| ≤ P + 10 := by
        rw [hprofW_eq]; exact abs_le.mpr ⟨by linarith only [hsh.2, hd], by linarith only [hd_nn, hP_pos]⟩
      have htot : |yh x| ≤ P + 17 := by
        have : yh x = (profW ν β x - refWmax canonK canonK' ν β) +
            (refWmax canonK canonK' ν β - calW β) - 2 * h := by dsimp only [yh]; ring
        rw [this]
        have htri : |(profW ν β x - refWmax canonK canonK' ν β) +
              (refWmax canonK canonK' ν β - calW β) - 2 * h| ≤
            |profW ν β x - refWmax canonK canonK' ν β| +
              |refWmax canonK canonK' ν β - calW β| + |2 * h| := by
          have h1 := abs_sub ((profW ν β x - refWmax canonK canonK' ν β) +
            (refWmax canonK canonK' ν β - calW β)) (2 * h)
          have h2 := abs_add_le (profW ν β x - refWmax canonK canonK' ν β)
            (refWmax canonK canonK' ν β - calW β)
          linarith only [h1, h2]
        linarith only [htri, hdiff, hCF.hW, habs_h]
      exact ⟨by nlinarith only [htot, hP_ge, hx], fun _ => by linarith only [htot, hP_ge]⟩
    · rcases le_or_gt x (aR β (mZero canonK canonK' β ν)) with hR | hR
      · -- Middle region `1 < x ≤ aR < 2`
        have hxℓ : aEll β (mZero canonK canonK' β ν) < x := lt_trans F.hℓ1 hx1
        obtain ⟨_, _, _, hmid⟩ := F.mid x hxℓ hR
        have hfe := (F.f_envelope hx).2 hx1.le
        have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 3 := by
          have : 1 + x ≤ 3 := by linarith [F.hR2]
          calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = 1 + x := Real.rpow_one _
            _ ≤ 3 := this
        have hf_bd : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 12 := by linarith only [hfe, h14]
        have hf_nn : 0 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := (F.fpos x hx).le
        have hz_small : 2 * (3 * 10 ^ 9 + 13) * zEps (mZero canonK canonK' β ν).2.2.2.1 P (cutZ β) ≤ 1 := by
          have h1 : zEps (mZero canonK canonK' β ν).2.2.2.1 P (cutZ β) ≤ 32 * asmEps canonK canonK' β ν := F.hzEps
          have h2 : 10 ^ 25 * asmEps canonK canonK' β ν * cutZ β ^ 5 ≤ 1 / 1000 := F.hsmall
          have hZ1 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ (by linarith [F.Z_ge])
          have hε0 := F.hε0
          have h3 : 10 ^ 25 * asmEps canonK canonK' β ν ≤ 1 / 1000 := by nlinarith only [h2, hZ1, hε0]
          linarith only [h1, h3]
        have hlogy : |Real.log (mZero canonK canonK' β ν).1| ≤ 1 := by
          have hy1 := F.hlam1
          have hlo : Real.exp (-1) ≤ (mZero canonK canonK' β ν).1 := by
            have : Real.exp (-1) ≤ 1 / 2 := by
              rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) two_pos]
              linarith [Real.add_one_le_exp (1 : ℝ)]
            linarith only [this, hy1.1]
          have hhi : (mZero canonK canonK' β ν).1 ≤ Real.exp 1 := by
            linarith [Real.add_one_le_exp (1 : ℝ), hy1.2]
          exact abs_le.mpr ⟨by have := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at this,
            by have := Real.log_le_log (by linarith [hy1.1]) hhi; rwa [Real.log_exp] at this⟩
        have hlogν : |Real.log (ν * P ^ 2 / 2) - 2 * Real.log P| ≤ 2 := by
          have heq : Real.log (ν * P ^ 2 / 2) - 2 * Real.log P = Real.log (ν / 2) := by
            rw [show ν * P ^ 2 / 2 = (ν / 2) * P ^ 2 by ring,
              Real.log_mul (by linarith [hν1]) (by positivity), Real.log_pow]; push_cast; ring
          rw [heq]
          have hlo : Real.exp (-2) ≤ ν / 2 := by
            have : Real.exp (-2) ≤ 1 / 4 := by
              rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
              have := exp_nat_ge 2; norm_num at this; linarith
            linarith only [this, hν1]
          have hhi : ν / 2 ≤ 1 := by linarith [hν2]
          exact abs_le.mpr ⟨by have := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at this,
            (Real.log_nonpos (by linarith [hν1]) hhi).trans (by norm_num)⟩
        have htot : |yh x| ≤ 35 := by
          have hmid_c : |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x -
              (Real.log (ν * P ^ 2 / 2) - asmF canonK canonK' β ν (mZero canonK canonK' β ν) x) -
              2 * Real.log (mZero canonK canonK' β ν).1| ≤
              2 * (3 * 10 ^ 9 + 13) * zEps (mZero canonK canonK' β ν).2.2.2.1 P (cutZ β) := hmid
          have hmid' := abs_le.mp hmid_c
          have hcw := abs_le.mp hcalW_diff
          have hlν := abs_le.mp hlogν
          have hly := abs_le.mp hlogy
          have hhh := abs_le.mp habs_h
          dsimp only [yh]; rw [hprofW_eq]
          exact abs_le.mpr ⟨by linarith only [hmid'.1, hcw.2, hlν.1, hly.1, hhh.2, hf_bd, hz_small],
            by linarith only [hmid'.2, hcw.1, hlν.2, hly.2, hhh.1, hf_nn, hz_small]⟩
        exact ⟨by nlinarith only [htot, hP_ge, hx], fun _ => by linarith only [htot, hP_ge]⟩
      · -- Hot region `x > aR ≥ 1`
        have hx_ge1 : 1 ≤ x := by linarith [F.hR1]
        have hx_pos : 0 < x := by linarith only [hx_ge1]
        obtain ⟨hElo, hEhi⟩ := F.hotE x hR.le
        have hElo' : P ^ 2 / (50 * x ^ 2) ≤ Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := hElo
        have hEhi' : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤ 6 * P ^ 2 / x ^ 2 := hEhi
        have hw_lo : 2 * Real.log P - 2 * Real.log x - Real.log 50 ≤
            asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          have h1 := Real.log_le_log (by positivity) hElo'
          rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
          push_cast at h1; linarith only [h1]
        have hw_hi : asmW canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
            2 * Real.log P - 2 * Real.log x + Real.log 6 := by
          have h1 := Real.log_le_log (Real.exp_pos _) hEhi'
          rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
          push_cast at h1; linarith only [h1]
        have hlog50 : Real.log 50 ≤ 5 := by
          have : (50 : ℝ) ≤ Real.exp 5 := by have := exp_nat_ge 5; norm_num at this; linarith
          exact (Real.log_le_log (by norm_num) this).trans (by rw [Real.log_exp])
        have hlog6 : Real.log 6 ≤ 2 := by
          have : (6 : ℝ) ≤ Real.exp 2 := by have := exp_nat_ge 2; norm_num at this; linarith
          exact (Real.log_le_log (by norm_num) this).trans (by rw [Real.log_exp])
        have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
        have hlogx_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have hcw := abs_le.mp hcalW_diff
        have hhh := abs_le.mp habs_h
        have htot : |yh x| ≤ 2 * x + 20 := by
          dsimp only [yh]; rw [hprofW_eq]
          exact abs_le.mpr ⟨by linarith only [hw_lo, hcw.2, hhh.2, hlog50, hlogx_le],
            by linarith only [hw_hi, hcw.1, hhh.1, hlog6, hlogx_nn, hx_ge1]⟩
        exact ⟨by nlinarith only [htot, hP_ge, hx], fun hx3 => by linarith only [htot, hx3, hP_ge]⟩
  -- (1) Prepared norm bound
  obtain ⟨hP32_F0, hP32_Sdot⟩ := hP32 β hβ_p32 ν hν
  have hF0_eq : prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P32) (fun _ => 0) =
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P32) (fun x => refF0V ν β x / P32) := by
    congr 1; funext x; simp [refF0V]
  have hyh_prep : prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => yh x / P32) ≤ 3 * √M4 + 3 := by
    refine prepNorm_le hP_pos.le (A := 3 * √M4 / √P) (S := 3) (T := 0) ?_ ?_ ?_ |>.trans ?_
    · -- Gaussian norm `≤ 3 * √M4 / √P`
      have hsq : ∀ x ∈ Ioi (0 : ℝ), ((0 : ℝ) ^ 2 + (yh x / P32) ^ 2) * gw a x ≤
          (9 / P) * ((1 + x) ^ 4 * gw 1 x) := fun x hx => by
        have hyx := (hyh_bound x hx.le).1
        have h1x : 1 ≤ 1 + x := by linarith [mem_Ioi.mp hx]
        have hgw : gw a x ≤ gw 1 x := by
          unfold gw; exact Real.exp_le_exp.mpr (by nlinarith [ha_ge, sq_nonneg x])
        have hsq1 : (yh x / P32) ^ 2 ≤ (9 / P) * (1 + x) ^ 4 := by
          rw [div_pow, hP32_eq, mul_pow, Real.sq_sqrt hP_pos.le]
          have hnum : yh x ^ 2 ≤ 9 * P ^ 2 * (1 + x) ^ 4 := by
            calc yh x ^ 2 = |yh x| ^ 2 := (sq_abs _).symm
              _ ≤ (3 * P * (1 + x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hyx 2
              _ = 9 * P ^ 2 * (1 + x) ^ 2 := by ring
              _ ≤ 9 * P ^ 2 * (1 + x) ^ 4 := by
                  have h1x2 : 1 ≤ (1 + x) ^ 2 := by nlinarith only [h1x]
                  have : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := by nlinarith only [h1x2]
                  exact mul_le_mul_of_nonneg_left this (by positivity)
          rw [div_le_iff₀ (by positivity)]
          calc yh x ^ 2 ≤ 9 * P ^ 2 * (1 + x) ^ 4 := hnum
            _ = 9 / P * (1 + x) ^ 4 * (P ^ 2 * P) := by field_simp [hP_pos.ne']
        calc ((0 : ℝ) ^ 2 + (yh x / P32) ^ 2) * gw a x
            = (yh x / P32) ^ 2 * gw a x := by ring
          _ ≤ (9 / P) * (1 + x) ^ 4 * gw 1 x := mul_le_mul hsq1 hgw (gw_pos a x).le (by positivity)
          _ = (9 / P) * ((1 + x) ^ 4 * gw 1 x) := by ring
      have hint_lhs : IntegrableOn (fun x => ((0 : ℝ) ^ 2 + (yh x / P32) ^ 2) * gw a x) (Ioi 0) := by
        have hm : AEStronglyMeasurable (fun x => yh x / P32) (volume.restrict (Ioi 0)) :=
          ((((hcont β hβ_cont).2.1.sub continuousOn_const).div_const P32).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        refine (integrableOn_poly4_gw.const_mul (9 / P)).mono'
          (((aestronglyMeasurable_const.add (hm.pow 2)).mul (continuous_gw a).aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
        exact hsq x hx
      have hint_le : ∫ x in Ioi (0 : ℝ), ((0 : ℝ) ^ 2 + (yh x / P32) ^ 2) * gw a x ≤ (9 / P) * M4 := by
        calc ∫ x in Ioi (0 : ℝ), ((0 : ℝ) ^ 2 + (yh x / P32) ^ 2) * gw a x
            ≤ ∫ x in Ioi (0 : ℝ), (9 / P) * ((1 + x) ^ 4 * gw 1 x) :=
              setIntegral_mono_on hint_lhs (integrableOn_poly4_gw.const_mul (9 / P)) measurableSet_Ioi hsq
          _ = (9 / P) * M4 := integral_const_mul _ _
      calc √(∫ x in Ioi (0 : ℝ), ((0 : ℝ) ^ 2 + (yh x / P32) ^ 2) * gw a x)
          ≤ √((9 / P) * M4) := Real.sqrt_le_sqrt hint_le
        _ = 3 * √M4 / √P := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
              show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
    · intro x hx
      rw [abs_zero, zero_add, abs_div, abs_of_pos hP32_pos, div_le_iff₀ hP32_pos]
      have h1 := (hyh_bound x hx.1).2 hx.2
      have hsqP : 1 ≤ √P := by rw [Real.le_sqrt zero_le_one hP_pos.le]; linarith only [hP_ge1]
      rw [hP32_eq]; nlinarith only [h1, hsqP, hP_pos]
    · intro x _; simp
    · rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hP_pos).ne', mul_zero, add_zero]
  have hNprof_eval : Nprof.eval a = C_prof + C_prof * a := PosPoly.eval_linear C_prof C_prof hC_pos hC_pos.le a
  refine ⟨?_, fun x hx => ?_⟩
  · have hC1 : 2 * K_p32 + 20 * √M4 + 50 ≤ C_prof := le_max_left _ _
    rw [hF0_eq, hNprof_eval]
    nlinarith only [hP32_F0, hP32_Sdot, hyh_prep, hC1, hK_p32, hM4_nn, Real.sqrt_nonneg M4, ha_ge]
  · -- (2) Pointwise bound `|refF0U| + |refSdotU| + |refSdotV| + |yh| ≤ Nprof(a) * P² * (1 + x)²`
    have hf_pos : 0 < refF0U ν β x := by simpa only [refF0U, profF, abs_of_nonneg hx] using F.fpos x hx
    have hf_le : |refF0U ν β x| ≤ 4 * P * (1 + x) := by
      rw [abs_of_pos hf_pos]; simp only [refF0U, profF, abs_of_nonneg hx]
      rcases le_or_gt x 1 with hx1 | hx1
      · have h1 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ P := (F.f_envelope hx).1 hx1
        nlinarith only [h1, hP_pos, hx]
      · have h1 := (F.f_envelope hx).2 hx1.le
        have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = 1 + x := Real.rpow_one _
        nlinarith only [h1, h2, hP_ge1, hx]
    have hSdotU_le : |refSdotU ν β x| ≤ 300000 * P ^ 2 * (1 + x) ^ 2 := by
      obtain ⟨fd, hfd_d, hfd_bd⟩ := hPs β hβ_Ps ν hν x hx
      have hderiv_eq : refSdotU ν β x = β * fd := by
        unfold refSdotU refDot
        have hfun : (fun β' => profF ν β' x) = fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
          funext β'; simp only [profF, abs_of_nonneg hx]
        rw [hfun, hfd_d.deriv]
      rw [hderiv_eq]
      have hcutZ : 1 + cutZ (β * Real.exp (1 / 24)) + max 0 (innerC0 + P * (x - 1)) ≤ 3 * P * (1 + x) := by
        have hZ1 : cutZ (β * Real.exp (1 / 24)) ≤ P + 1 := by
          -- `cutZ (β e^{1/24}) = 6 log (β e^{1/24}) = 6 log β + 1/4 ≤ 6 a + 1/4 ≤ P + 1`
          have h1 : cutZ (β * Real.exp (1 / 24)) = 6 * Real.log β + 1 / 4 := by
            unfold cutZ
            rw [Real.log_mul (by linarith [hCF.hβ]) (Real.exp_pos _).ne', Real.log_exp]; ring
          have hlogβ : Real.log β ≤ a := hCF.hloga
          have h6a : 6 * a ≤ P := by
            have hexpP : Real.exp (a / 2) ≤ P := hCF.hexpP
            have h6 : 6 * a ≤ Real.exp (a / 2) := by
              have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ a / 2) 3
              simp [Finset.sum_range_succ, Nat.factorial] at hsum
              nlinarith only [hsum, ha_ge]
            linarith only [h6, hexpP]
          linarith only [h1, h6a, hlogβ]
        have hmax : max 0 (innerC0 + P * (x - 1)) ≤ P * (1 + x) :=
          max_le (by positivity) (by nlinarith only [innerC0_bounds.2, hP_ge1, hx])
        nlinarith only [hZ1, hmax, hP_ge, hx]
      have hf_eq : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x = |refF0U ν β x| := by
        rw [abs_of_pos hf_pos]; simp only [refF0U, profF, abs_of_nonneg hx]
      rw [hf_eq] at hfd_bd
      calc |β * fd| ≤ 10000 * (1 + cutZ (β * Real.exp (1 / 24)) + max 0 (innerC0 + P * (x - 1))) * |refF0U ν β x| := hfd_bd
        _ ≤ 10000 * (3 * P * (1 + x)) * (4 * P * (1 + x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcutZ (by norm_num)) hf_le (abs_nonneg _) (by positivity)
        _ = 120000 * P ^ 2 * (1 + x) ^ 2 := by ring
        _ ≤ 300000 * P ^ 2 * (1 + x) ^ 2 := by nlinarith [sq_nonneg P, sq_nonneg (1 + x)]
    have hSdotV_le : |refSdotV ν β x| ≤ 650 * P := by
      obtain ⟨wd, _, _, hwd_d, _, _, hwd_bd, _, _⟩ := hPf β hβ_Pf ν hν x hx
      have hderiv_eq : refSdotV ν β x = β * wd := by
        unfold refSdotV refDot
        have hfun : (fun β' => profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
          funext β'; simp only [profW, abs_of_nonneg hx]
        rw [hfun, hwd_d.deriv]
      rw [hderiv_eq]
      have hwd_bd' : |β * wd| ≤ 200 * (1 + max 0 (-(innerC0 + P * (x - 1)))) := hwd_bd
      have hmax : max 0 (-(innerC0 + P * (x - 1))) ≤ 2 + P :=
        max_le (by positivity) (by nlinarith only [innerC0_bounds.1, hP_pos, hx])
      linarith only [hwd_bd', hmax, hP_ge]
    have hyh_le : |yh x| ≤ 3 * P * (1 + x) := (hyh_bound x hx).1
    have hC2 : (10 : ℝ) ^ 6 ≤ C_prof := le_max_right _ _
    have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx]
    have hPx_ge1 : 1 ≤ P * (1 + x) := by nlinarith only [hP_ge1, h1x_ge1]
    have hP1 : P * (1 + x) ≤ P ^ 2 * (1 + x) ^ 2 := by
      have : P * (1 + x) ≤ (P * (1 + x)) ^ 2 := by nlinarith only [hPx_ge1]
      linarith only [this, show (P * (1 + x)) ^ 2 = P ^ 2 * (1 + x) ^ 2 by ring]
    have hP2 : P ≤ P ^ 2 * (1 + x) ^ 2 := by nlinarith only [hP1, hP_ge1, h1x_ge1]
    have hNge : (10 : ℝ) ^ 6 ≤ Nprof.eval a := by rw [hNprof_eval]; nlinarith only [hC2, ha_pos, hC_pos]
    have hP2_sq_nn : 0 ≤ P ^ 2 * (1 + x) ^ 2 := by positivity
    nlinarith only [hf_le, hSdotU_le, hSdotV_le, hyh_le, hP1, hP2, hNge, hP2_sq_nn]

private lemma abs_sub_mul_sub_mul_le (u c1 v1 c2 v2 : ℝ) :
    |(u - c1 * v1) - c2 * v2| ≤ |u| + |c1| * |v1| + |c2| * |v2| := by
  have h1 := abs_sub (u - c1 * v1) (c2 * v2)
  have h2 := abs_sub u (c1 * v1)
  rw [abs_mul] at h1
  rw [abs_mul] at h2
  linarith only [h1, h2]

set_option maxHeartbeats 2400000 in
/-- **#33 Lemma `fimiv7:P32` (The `P^{3/2}` prepared bounds, paper line 26420).**
Part 1 (`fimiv7:P32profiles`) is 100% unconditional (`fimiv7_P32_profiles_proved`); Part 2
(`fimiv7:P32fields`) chains `filteredprepv6_rawreserve_statement'`, `filteredprepv6_columns_statement'`,
`HotProfileFamily.hot_profile_family`, `FimiDensity.QB_nonneg`, and the single literal
hypothesis `Need.centralspacev4_hot` (no `coldtrajv5:scalarcut` or `p < ν⁻¹` needed!). -/
theorem fimiv7_P32_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcol : filteredprepv6_columns_statement' PF C)
    (hchi_hot : Need.centralspacev4_hot PF C) :
    fimiv7_P32_statement' PF ρ C χ := by
  intro hχ
  obtain ⟨Nprof, β0_raw, hβ0_gt1, hprof⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  let β0 := max βmin β0_raw
  refine ⟨Nprof, β0, le_max_left _ _, fun β hβ h hh => hprof β (le_trans (le_max_right _ _) hβ) h hh, ?_⟩
  intro M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  by_cases hρ : 2 ≤ ρ
  · obtain ⟨Nraw, βraw, hβraw_ge, hraw'⟩ := hraw hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
    obtain ⟨Ncol, βcol, hβcol_ge, hcol'⟩ := hcol
    obtain ⟨Nhot, βhot, hβhot_ge, hhot'⟩ := hchi_hot
    obtain ⟨βhf, hhf⟩ := hot_profile_family canonColdFamily (B := C.H + 1) (by linarith [C.hH])
    obtain ⟨βcf, hcf⟩ := canon_cold_facts
    obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
    obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
    obtain ⟨βcont, _, hcont⟩ := profile_continuousOn_eventually PF.hν1 PF.hν2
    have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
    have hp_gt : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))
    obtain ⟨βΔ, hβΔ⟩ := Filter.eventually_atTop.mp
      ((posPoly_refA_mul_rpow_neg_tendsto_zero M₀ hν (sub_pos.mpr hp_gt)).eventually (Iio_mem_nhds zero_lt_one))
    let βstar : ℝ := max (max (max (max β0 βraw) (max βcol βhot)) (max (max βhf βcf) (max βZ βA)))
      (max (max βcont βΔ) (16 * C.R + 2))
    have hβstar_ge : β0 ≤ βstar :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    let N_V : PosPoly := (Nraw.smulPos 20 (by norm_num)).add
      ((PosPoly.linear 1 (50 * Cstar) one_pos (by positivity)).mul (Nδ.pow 2))
    let N_chi : PosPoly := (Ncol.smulPos 3 (by norm_num)).add Nhot
    let N_Fa : PosPoly := (Ncol.smulPos 5 (by norm_num)).add (PosPoly.const 5 (by norm_num))
    let N : PosPoly := (N_V.smulPos 4 (by norm_num)).add
      ((N_chi.smulPos 4 (by norm_num)).add (N_Fa.smulPos 4 (by norm_num)))
    refine ⟨N, βstar, hβstar_ge, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ0 hβmin hH1 hH2 hH3 htube s hs hβs => ?_⟩
    have hβs_ge : βstar ≤ y.β s := by
      have hmono := chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs
      linarith only [hβ0, hmono]
    have hβ_raw0 : βraw ≤ y.β s₀ :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ0
    have hβ_col : βcol ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs_ge
    have hβ_hot : βhot ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs_ge
    have hβ_hf : βhf ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs_ge
    have hβ_cf : βcf ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs_ge
    have hβ_Z : βZ ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs_ge
    have hβ_A : βA ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs_ge
    have hβ_cont : βcont ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_ge
    have hβ_Δ : βΔ ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_ge
    have hβ_16R : 16 * C.R + 2 ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs_ge
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let sc := P ^ (3 / 2 : ℝ) * Δ
    let Vu := ys.cutVu ν ρ χ F
    let Vv := ys.cutVv ν ρ χ T
    let Wu := ys.filtWu PF ρ χ F T hβs
    let Wv := ys.filtWv PF ρ χ F T hβs
    let Ru := ys.remRu PF ρ χ F T hβs
    let Rv := ys.remRv PF ρ χ F T hβs
    let D := PF.coupled (y.β s) hβs
    let Ss := PF.five (y.β s) hβs
    have ha_pos : 0 < a := D.ha
    have hP_pos : 0 < P := Ss.hP_pos
    have hCF := hcf (y.β s) hβ_cf ν hν
    obtain ⟨hy, hy0⟩ := hZ (y.β s) hβ_Z ν hν
    have Fasm := hA (y.β s) hβ_A ν hν _ hy hy0
    have hP_ge : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
    have hP_ge1 : 1 ≤ P := by linarith only [hP_ge]
    have hsqP_pos : 0 < √P := Real.sqrt_pos.mpr hP_pos
    have hsqP_ge1 : 1 ≤ √P := by rw [Real.le_sqrt zero_le_one hP_pos.le]; linarith only [hP_ge1]
    have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos (by linarith [hCF.hβ]) _)
    have hΔ_le1 : Δ ≤ 1 := by
      have h1 := hβΔ (y.β s) hβ_Δ
      rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1; exact h1.le
    have hP32_eq : P ^ (3 / 2 : ℝ) = P * √P := rpow_three_halves_eq hP_pos.le
    have hsc_pos : 0 < sc := by dsimp only [sc]; rw [hP32_eq]; positivity
    obtain ⟨hV_pt, hV_X, _⟩ := hraw' F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_raw0 hβmin hH1 hH2 s hs hβs
    have hV_x2 : x2Norm a Vu Vv ≤ Nraw.eval a * P * Δ := by
      linarith only [hV_X, Real.sqrt_nonneg (xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2)]
    obtain ⟨hchi_col, hFa_pt, hFa_xt, _⟩ := hcol' (y.β s) hβs hβ_col
    have hchi_h := hhot' (y.β s) hβs hβ_hot
    obtain ⟨hμa, hhf_pt⟩ := hhf (y.β s) hβ_hf ν hν
    obtain ⟨_, _, _, _, hk_t4, _, hQ_t5, _⟩ := htube s hs hβs
    have hG0 : ys.gaugeG PF ρ χ F T hβs = 0 := hH3.2.1 s hs hβs
    let qs := ys.modeQ PF ρ χ F T hβs .weak
    let qa := ys.modeQ PF ρ χ F T hβs .amp
    have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith only [hP_ge])
    have hbh_le_Kin : cutPoint C.Kh P ≤ cutPoint C.Kin P :=
      cutPoint_mono hP_ge1 (lt_trans C.hKhg C.hKin_gt_Kg).le
    have haR_le_Kin : aR (y.β s) (mZero canonK canonK' (y.β s) ν) +
        20 * (C.H + 1) * Real.log P / P ≤ cutPoint C.Kin P := by
      have hR_eq : aR (y.β s) (mZero canonK canonK' (y.β s) ν) = 1 + (cutZ (y.β s) - innerC0) / P := by
        have hηR : innerC0 + P * (aR (y.β s) (mZero canonK canonK' (y.β s) ν) - 1) = cutZ (y.β s) := Fasm.hηR
        have h1 : P * (aR (y.β s) (mZero canonK canonK' (y.β s) ν) - 1) = cutZ (y.β s) - innerC0 := by linarith only [hηR]
        have h2 : aR (y.β s) (mZero canonK canonK' (y.β s) ν) - 1 = (cutZ (y.β s) - innerC0) / P :=
          (eq_div_iff hP_pos.ne').mpr (by linarith only [h1])
        linarith only [h2]
      have hZ_le : cutZ (y.β s) ≤ 6 * Real.log P := by
        unfold cutZ
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hCF.hβ]) hCF.hPβ) (by norm_num)
      rw [hR_eq]; unfold cutPoint
      have hnum : (cutZ (y.β s) - innerC0) + 20 * (C.H + 1) * Real.log P ≤ C.Kin * Real.log P - innerC0 := by
        nlinarith only [hZ_le, C.hKin_gt_prof, hlogP_pos]
      have hdiv := div_le_div_of_nonneg_right hnum hP_pos.le
      rw [add_div] at hdiv
      linarith only [hdiv]
    -- Hot-fuel tail of `Vu / sc` for `x ≥ cutPoint C.Kin P` (using exact `Wh` cancellation + `QB_nonneg`!)
    have hVu_hot : ∀ x ≥ cutPoint C.Kin P,
        (1 + x) ^ (-C.Jsp) * |Vu x / sc| ≤ 50 * Cstar * a * Nδ.eval a ^ 2 * P ^ (-C.H) := by
      intro x hx
      have hx_aR : aR (y.β s) (mZero canonK canonK' (y.β s) ν) ≤ x := by
        have hH1_nn : 0 ≤ C.H + 1 := by linarith [C.hH]
        have hterm_nn : 0 ≤ 20 * (C.H + 1) * Real.log P / P := by positivity
        linarith only [hx, haR_le_Kin, hterm_nn]
      have hx_ge1 : 1 ≤ x := le_trans Fasm.hR1 hx_aR
      have hx_pos : 0 < x := by linarith only [hx_ge1]
      have h1x_pos : 0 < 1 + x := by linarith only [hx_ge1]
      by_cases hfar : 2 * ys.Xi ρ C.R ≤ x
      · have hlam_pos : 0 < ys.lam ρ := by unfold ChartState.lam; positivity
        have hχ0 : χ (ys.lam ρ * x) = 0 := hχ.2.2.2.2 (ys.lam ρ * x) (by
          rw [abs_of_nonneg (mul_nonneg hlam_pos.le (by linarith only [hx_ge1]))]
          have hXi : ys.Xi ρ C.R = C.R / ys.lam ρ := rfl
          rw [hXi] at hfar
          have h1 := mul_le_mul_of_nonneg_left hfar hlam_pos.le
          have h2 : ys.lam ρ * (2 * (C.R / ys.lam ρ)) = 2 * C.R := by field_simp [hlam_pos.ne']
          linarith only [h1, h2])
        have hVu0 : Vu x = 0 := by dsimp only [Vu, ChartState.cutVu]; rw [hχ0, zero_mul]
        rw [hVu0, zero_div, abs_zero, mul_zero]
        have hNδ2 : 0 ≤ Nδ.eval a ^ 2 := sq_nonneg _
        have hPH : 0 ≤ P ^ (-C.H) := Real.rpow_nonneg hP_pos.le _
        positivity
      · push Not at hfar
        have hx_in : x ∈ Icc (cutPoint C.Kh P) (2 * ys.Xi ρ C.R) := ⟨le_trans hbh_le_Kin hx, hfar.le⟩
        obtain ⟨hFF0, hFF_le, hf_le, _, _, _⟩ := (hH2 s hs).1.2.2.1 x hx_in
        have hVu_le_Fbar : |Vu x| ≤ Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
            (profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x) := by
          dsimp only [Vu, ChartState.cutVu, ChartState.rawZu]
          have hχ_bd := hχ.2.2.1 (ys.lam ρ * x)
          have hf0 : 0 ≤ profF ν (y.β s) x := by
            simpa only [profF, abs_of_nonneg (by linarith only [hx_ge1] : 0 ≤ x)] using (Fasm.fpos x (by linarith)).le
          rw [abs_mul, abs_of_nonneg hχ_bd.1]
          have hFF_le' : ys.fullFuel ν ρ F x ≤ Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
              (profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x) := hFF_le
          have hf_le' : profF ν (y.β s) x ≤ Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
              (profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x) := hf_le
          have hdiff : |ys.fullFuel ν ρ F x - profF ν (y.β s) x| ≤
              Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
                (profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x) :=
            abs_le.mpr ⟨by linarith only [hFF0, hf_le'], by linarith only [hf0, hFF_le']⟩
          exact (mul_le_of_le_one_left (abs_nonneg _) hχ_bd.2).trans hdiff
        -- Exact `Wh` cancellation gives `ys.yh ν x ≥ -ys.B ρ ≥ -(ρ * ys.B ρ)` so `lawQB ≥ 0`!
        have hB_pos : 0 < ys.B ρ := by
          have hKpos := hctx.K_pos s hs
          have hβpos : 0 < y.β s := by linarith [hCF.hβ]
          have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
          unfold ChartState.B chartB
          exact Real.rpow_pos_of_pos (div_pos hβpos (mul_pos hρpos hKpos)) _
        have hElo : P ^ 2 / (50 * x ^ 2) ≤ profEvalE ν (y.β s) x := by
          have h1 : P ^ 2 / (50 * x ^ 2) ≤ Real.exp (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x) :=
            (Fasm.hotE x hx_aR).1
          simpa only [profEvalE, profW, abs_of_nonneg (by linarith only [hx_ge1] : 0 ≤ x)] using h1
        have hQB_nn : 0 ≤ lawQB ρ (ys.B ρ) (ys.yh ν x) := by
          have hw_lo : 2 * Real.log P - 2 * Real.log x - Real.log 50 ≤ profW ν (y.β s) x := by
            have h1 := Real.log_le_log (by positivity) hElo
            rw [profEvalE, Real.log_exp, Real.log_div (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
            push_cast at h1; linarith only [h1]
          have h2R_pos : 0 < 2 * C.R := by linarith [C.hR_pos]
          have hlog_Xi : 2 * Real.log (2 * ys.Xi ρ C.R) = 2 * Real.log (2 * C.R) - ys.Wh + ys.B ρ := by
            have hlam_pos : 0 < ys.lam ρ := by unfold ChartState.lam; positivity
            have hXi_eq : 2 * ys.Xi ρ C.R = (2 * C.R) / ys.lam ρ := by unfold ChartState.Xi; ring
            rw [hXi_eq, Real.log_div h2R_pos.ne' hlam_pos.ne']
            have hlog_lam : Real.log (ys.lam ρ) = (ys.Wh - ys.B ρ) / 2 := by
              unfold ChartState.lam ChartState.Wh ChartState.B
              rw [Real.log_exp]; ring
            rw [hlog_lam]; ring
          have hlogx_le : Real.log x ≤ Real.log (2 * ys.Xi ρ C.R) :=
            Real.log_le_log (by linarith only [hx_ge1]) hfar.le
          have hP_16R : 50 * (2 * C.R) ^ 2 ≤ P ^ 2 := by
            have hP_ge_β : y.β s ≤ P := hCF.hPβ
            have hP_ge_R : 16 * C.R ≤ P := by linarith only [hβ_16R, hP_ge_β]
            have hR_nn : 0 ≤ C.R := C.hR_pos.le
            nlinarith only [hP_ge_R, hR_nn]
          have hlog_P_R : Real.log 50 + 2 * Real.log (2 * C.R) ≤ 2 * Real.log P := by
            have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 50 * (2 * C.R) ^ 2) hP_16R
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
            push_cast at h1; linarith only [h1]
          have hyh_ge_negB : -((ρ : ℝ) * ys.B ρ) ≤ ys.yh ν x := by
            have h1 : -(ys.B ρ) ≤ ys.yh ν x := by
              change -(ys.B ρ) ≤ profW ν (y.β s) x - ys.Wh
              linarith only [hw_lo, hlog_Xi, hlogx_le, hlog_P_R]
            have hρ1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ρ)
            nlinarith only [h1, hρ1, hB_pos]
          have hqb := QB_nonneg hB_pos (by exact_mod_cast (by omega : 1 ≤ ρ)) hyh_ge_negB
          unfold lawQB
          simpa only [Real.rpow_natCast] using hqb
        have hexp_ge1 : 1 ≤ Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)) := Real.one_le_exp hQB_nn
        have hE0_inv : (profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)))⁻¹ ≤
            50 * x ^ 2 / P ^ 2 := by
          have hE0_lo : P ^ 2 / (50 * x ^ 2) ≤ profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)) := by
            calc P ^ 2 / (50 * x ^ 2) ≤ profEvalE ν (y.β s) x := hElo
              _ = profEvalE ν (y.β s) x * 1 := (mul_one _).symm
              _ ≤ profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)) :=
                  mul_le_mul_of_nonneg_left hexp_ge1 (Real.exp_pos _).le
          have hinv := inv_anti₀ (by positivity : (0 : ℝ) < P ^ 2 / (50 * x ^ 2)) hE0_lo
          rwa [inv_div] at hinv
        have hsqrt_le1 : √(cutPoint C.Kh P / x) ≤ 1 := by
          rw [Real.sqrt_le_one, div_le_one (by linarith only [hx_ge1])]
          exact hx_in.1
        have hVu_bd2 : |Vu x| ≤ 50 * Cstar * a * Nδ.eval a ^ 2 * Δ ^ 2 * P ^ (-C.Jf) * (x ^ 2 / P ^ 2) := by
          have h0 : 0 ≤ Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) :=
            mul_nonneg (mul_nonneg (mul_nonneg hCstar.le ha_pos.le) (sq_nonneg _)) (Real.rpow_nonneg hP_pos.le _)
          have h1 : Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) *
              (profEvalE ν (y.β s) x * Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x)))⁻¹ * √(cutPoint C.Kh P / x) ≤
              Cstar * a * (Nδ.eval a * Δ) ^ 2 * P ^ (-C.Jf) * (50 * x ^ 2 / P ^ 2) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hE0_inv h0) hsqrt_le1 (Real.sqrt_nonneg _)
              (mul_nonneg h0 (by positivity))
          exact hVu_le_Fbar.trans (h1.trans_eq (by ring))
        have hx2_J : (1 + x) ^ (-C.Jsp) * x ^ 2 ≤ 1 := by
          have h1 : x ^ 2 ≤ (1 + x) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; nlinarith only [hx_ge1]
          calc (1 + x) ^ (-C.Jsp) * x ^ 2 ≤ (1 + x) ^ (-C.Jsp) * (1 + x) ^ (2 : ℝ) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h1x_pos.le _)
            _ = (1 + x) ^ (-C.Jsp + 2) := (Real.rpow_add h1x_pos _ _).symm
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx_ge1]) (by linarith [C.hJsp])
        have hPJf_le : P ^ (-C.Jf) ≤ P ^ (-C.H) :=
          Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith [C.hJf])
        have hP2sc : Δ ^ 2 / (P ^ 2 * sc) ≤ 1 := by
          dsimp only [sc]; rw [hP32_eq]
          have : Δ ^ 2 / (P ^ 2 * (P * √P * Δ)) = Δ / (P ^ 3 * √P) := by
            field_simp [hP_pos.ne', hsqP_pos.ne', hΔ_pos.ne']
          rw [this, div_le_one (by positivity)]
          have : 1 ≤ P ^ 3 * √P := by
            have h1 : 1 ≤ P ^ 3 := one_le_pow₀ hP_ge1
            nlinarith only [h1, hsqP_ge1]
          linarith only [hΔ_le1, this]
        rw [abs_div, abs_of_pos hsc_pos]
        have hstep1 : (1 + x) ^ (-C.Jsp) * (|Vu x| / sc) ≤
            (1 + x) ^ (-C.Jsp) * (50 * Cstar * a * Nδ.eval a ^ 2 * Δ ^ 2 * P ^ (-C.Jf) * (x ^ 2 / P ^ 2) / sc) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hVu_bd2 hsc_pos.le) (Real.rpow_nonneg h1x_pos.le _)
        have hrew : (1 + x) ^ (-C.Jsp) * (50 * Cstar * a * Nδ.eval a ^ 2 * Δ ^ 2 * P ^ (-C.Jf) * (x ^ 2 / P ^ 2) / sc) =
            (50 * Cstar * a * Nδ.eval a ^ 2) * P ^ (-C.Jf) * (Δ ^ 2 / (P ^ 2 * sc)) * ((1 + x) ^ (-C.Jsp) * x ^ 2) := by
          ring
        rw [hrew] at hstep1
        have hcoef_nn : 0 ≤ 50 * Cstar * a * Nδ.eval a ^ 2 := by
          have := sq_nonneg (Nδ.eval a); positivity
        have hstep2 : (50 * Cstar * a * Nδ.eval a ^ 2) * P ^ (-C.Jf) * (Δ ^ 2 / (P ^ 2 * sc)) *
            ((1 + x) ^ (-C.Jsp) * x ^ 2) ≤ (50 * Cstar * a * Nδ.eval a ^ 2) * P ^ (-C.H) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPJf_le hcoef_nn) hP2sc (by positivity)
            (mul_nonneg hcoef_nn (Real.rpow_nonneg hP_pos.le _))) hx2_J
            (mul_nonneg (Real.rpow_nonneg h1x_pos.le _) (sq_nonneg x))
            (mul_nonneg (mul_nonneg hcoef_nn (Real.rpow_nonneg hP_pos.le _)) zero_le_one)
        linarith only [hstep1, hstep2]
    -- Hot-fuel tail of `refFaU` for `x ≥ cutPoint C.Kin P`
    have hFa_hot : ∀ x ≥ cutPoint C.Kin P,
        (1 + x) ^ (-C.Jsp) * |refFaU ν (y.β s) x| ≤ 5 * P ^ (-C.H) := by
      intro x hx
      have hx_ge := le_trans haR_le_Kin hx
      have hx_nn : 0 ≤ x := by
        have hH1_nn : 0 ≤ C.H + 1 := by linarith [C.hH]
        have hterm_nn : 0 ≤ 20 * (C.H + 1) * Real.log P / P := by positivity
        linarith only [hx_ge, Fasm.hR1, hterm_nn]
      have h1x_pos : 0 < 1 + x := by linarith only [hx_nn]
      obtain ⟨hf_h, hxf'_h, _, _⟩ := hhf_pt x hx_ge
      have hFaU_eq : |refFaU ν (y.β s) x| = |x * asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x| := by
        simp only [refFaU, profF', hx_nn, ↓reduceIte, abs_neg]
      rw [hFaU_eq]
      have h1 : |x * asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x| ≤
          5 * P ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ) := by
        have hP_exp : P * P ^ (-(C.H + 1)) = P ^ (-C.H) := by
          rw [show P * P ^ (-(C.H + 1)) = P ^ (1 : ℝ) * P ^ (-(C.H + 1)) by rw [Real.rpow_one],
            ← Real.rpow_add hP_pos]; congr 1; ring
        have hx_exp : (1 + x) ^ (refMu ν (y.β s) / a) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_nn]) hμa
        calc |x * asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x|
            ≤ 5 * P * asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x := hxf'_h
          _ ≤ 5 * P * (P ^ (-(C.H + 1)) * (1 + x) ^ (refMu ν (y.β s) / a)) :=
              mul_le_mul_of_nonneg_left hf_h (by positivity)
          _ = 5 * (P * P ^ (-(C.H + 1))) * (1 + x) ^ (refMu ν (y.β s) / a) := by ring
          _ = 5 * P ^ (-C.H) * (1 + x) ^ (refMu ν (y.β s) / a) := by rw [hP_exp]
          _ ≤ 5 * P ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hx_exp (by positivity)
      have hJ14 : (1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 4 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add h1x_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx_nn]) (by linarith [C.hJsp])
      calc (1 + x) ^ (-C.Jsp) * |x * asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) x|
          ≤ (1 + x) ^ (-C.Jsp) * (5 * P ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h1x_pos.le _)
        _ = 5 * P ^ (-C.H) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 5 * P ^ (-C.H) * 1 := mul_le_mul_of_nonneg_left hJ14 (by positivity)
        _ = 5 * P ^ (-C.H) := mul_one _
    -- Integrability & `x2Norm` bounds for `V`, `χ_i`, `F_a`, `W`, `R` (matching `#23`)
    obtain ⟨hprofF_c, hprofW_c, hFaU_c, hFaV_c⟩ := hcont (y.β s) hβ_cont
    have hF_c : Continuous (F (y.τ s)) :=
      hctx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id) fun X => ⟨hctx.τ_mem s hs, mem_univ X⟩
    have hT_c : Continuous (T (y.τ s)) :=
      hctx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id) fun X => ⟨hctx.τ_mem s hs, mem_univ X⟩
    have hχ_c : Continuous χ := hχ.1.continuous
    have hVu_c : ContinuousOn Vu (Ici 0) := by
      dsimp only [Vu]; unfold ChartState.cutVu ChartState.rawZu
      exact ((hχ_c.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (((continuous_const.mul (hF_c.comp (continuous_const.mul continuous_id))).continuousOn).sub hprofF_c)
    have hVv_c : ContinuousOn Vv (Ici 0) := by
      dsimp only [Vv]; unfold ChartState.cutVv ChartState.rawZv
      exact ((hχ_c.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((((continuous_const.mul ((hT_c.comp (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn).sub
          hprofW_c).add continuousOn_const)
    have hchi_c : ∀ i : ModeIdx, ContinuousOn (Ss.chiU i) (Ici 0) ∧ ContinuousOn (Ss.chiV i) (Ici 0) := fun i => by
      have hfd := R10.pairFormDomain.of_ouDomain (Ss.phi i).2
      refine ⟨((Complex.continuous_re.comp_continuousOn (continuousOn_ouRep D.ha hfd.1)).congr fun x hx => by
          simp only [FiveModeData.phiU, Function.comp_apply, abs_of_nonneg (mem_Ici.mp hx)]).sub (continuousOn_const.mul hFaU_c),
        ((Complex.continuous_re.comp_continuousOn (continuousOn_ouRep D.ha hfd.2)).congr fun x hx => by
          simp only [FiveModeData.phiV, Function.comp_apply, abs_of_nonneg (mem_Ici.mp hx)]).sub (continuousOn_const.mul hFaV_c)⟩
    have hint_V : IntegrableOn (fun x => (Vu x ^ 2 + Vv x ^ 2) * gw a x) (Ioi 0) := by
      have h1 := (integrableOn_sq_gwHalf_of_poly ha_pos
        (mul_nonneg (mul_nonneg (Nraw.eval_nonneg ha_pos.le) hP_pos.le) hΔ_pos.le)
        ((hVu_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hV_pt x hx))).2
      have h2 := (integrableOn_sq_gwHalf_of_poly ha_pos
        (mul_nonneg (mul_nonneg (Nraw.eval_nonneg ha_pos.le) hP_pos.le) hΔ_pos.le)
        ((hVv_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hV_pt x hx))).2
      exact (h1.add h2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hchi_x2 : ∀ i ∈ centralModes,
        IntegrableOn (fun x => (Ss.chiU i x ^ 2 + Ss.chiV i x ^ 2) * gw a x) (Ioi 0) ∧
        x2Norm a (Ss.chiU i) (Ss.chiV i) ≤ Ncol.eval a := fun i hi => by
      obtain ⟨hpt_i, hxt_i, _⟩ := hchi_col i hi
      have hpt_lin : ∀ x ≥ 0, |Ss.chiU i x| + |Ss.chiV i x| ≤ Ncol.eval a * (1 + x) ^ 1 := fun x hx => by
        have hsq : √(1 + x) ≤ 1 + x := by rw [Real.sqrt_le_left (by linarith only [hx])]; nlinarith only [hx]
        calc |Ss.chiU i x| + |Ss.chiV i x| ≤ Ncol.eval a * √(1 + x) := hpt_i x hx
          _ ≤ Ncol.eval a * (1 + x) := mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg ha_pos.le)
          _ = Ncol.eval a * (1 + x) ^ 1 := by rw [pow_one]
      have hu := integrableOn_sq_gwHalf_of_poly ha_pos (Ncol.eval_nonneg ha_pos.le)
        (((hchi_c i).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hpt_lin x hx))
      have hv := integrableOn_sq_gwHalf_of_poly ha_pos (Ncol.eval_nonneg ha_pos.le)
        (((hchi_c i).2.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hpt_lin x hx))
      have huv_gw : IntegrableOn (fun x => (Ss.chiU i x ^ 2 + Ss.chiV i x ^ 2) * gw a x) (Ioi 0) :=
        (hu.2.add hv.2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      exact ⟨huv_gw, (x2Norm_le_xTilde2 ha_pos.le hu.1 hv.1 huv_gw).trans hxt_i⟩
    have hFa_x2 : IntegrableOn (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x) (Ioi 0) ∧
        x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ Ncol.eval a * P := by
      have hu := integrableOn_sq_gwHalf_of_poly (k := 1) ha_pos (mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le)
        ((hFaU_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => by
          have h1 : |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ Ncol.eval a * P * (1 + x) := hFa_pt x hx
          rw [pow_one]; linarith only [h1, abs_nonneg (refFaV ν (y.β s) x)])
      have hv := integrableOn_sq_gwHalf_of_poly (k := 1) ha_pos (mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le)
        ((hFaV_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => by
          have h1 : |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ Ncol.eval a * P * (1 + x) := hFa_pt x hx
          rw [pow_one]; linarith only [h1, abs_nonneg (refFaU ν (y.β s) x)])
      have huv_gw : IntegrableOn (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x) (Ioi 0) :=
        (hu.2.add hv.2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      exact ⟨huv_gw, (x2Norm_le_xTilde2 ha_pos.le hu.1 hv.1 huv_gw).trans hFa_xt⟩
    have hW_eq : ∀ x, Wu x = (Vu x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x ∧
        Wv x = (Vv x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x := fun x =>
      ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).1,
       (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.1⟩
    have hR_eq : ∀ x, Ru x = Wu x + y.k s * refFaU ν (y.β s) x ∧
        Rv x = Wv x + y.k s * refFaV ν (y.β s) x := fun x =>
      ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.2.1,
       (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.2.2⟩
    have hW_x2_and_int : IntegrableOn (fun x => (Wu x ^ 2 + Wv x ^ 2) * gw a x) (Ioi 0) ∧
        x2Norm a Wu Wv ≤ (Nraw.eval a + Ncol.eval a * tp.Qstar.eval a) * P * Δ := by
      have hqs_int : IntegrableOn (fun x => ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2) * gw a x) (Ioi 0) := by
        have heq : (fun x => ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2) * gw a x) =
            (fun x => qs ^ 2 * ((Ss.chiU .weak x ^ 2 + Ss.chiV .weak x ^ 2) * gw a x)) := by funext x; ring
        rw [heq]; exact (hchi_x2 .weak (by simp [centralModes])).1.const_mul (qs ^ 2)
      have hqa_int : IntegrableOn (fun x => ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2) * gw a x) (Ioi 0) := by
        have heq : (fun x => ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2) * gw a x) =
            (fun x => qa ^ 2 * ((Ss.chiU .amp x ^ 2 + Ss.chiV .amp x ^ 2) * gw a x)) := by funext x; ring
        rw [heq]; exact (hchi_x2 .amp (by simp [centralModes])).1.const_mul (qa ^ 2)
      have hV1_int : IntegrableOn (fun x => ((Vu x - qs * Ss.chiU .weak x) ^ 2 +
          (Vv x - qs * Ss.chiV .weak x) ^ 2) * gw a x) (Ioi 0) := by
        have hm1 : AEStronglyMeasurable (fun x => Vu x - qs * Ss.chiU .weak x) (volume.restrict (Ioi 0)) :=
          ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        have hm2 : AEStronglyMeasurable (fun x => Vv x - qs * Ss.chiV .weak x) (volume.restrict (Ioi 0)) :=
          ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        refine ((hint_V.add hqs_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
        have hsq : (Vu x - qs * Ss.chiU .weak x) ^ 2 + (Vv x - qs * Ss.chiV .weak x) ^ 2 ≤
            2 * ((Vu x ^ 2 + Vv x ^ 2) + ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2)) := by
          nlinarith [sq_nonneg (Vu x + qs * Ss.chiU .weak x), sq_nonneg (Vv x + qs * Ss.chiV .weak x)]
        exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
      have hW_int : IntegrableOn (fun x => (Wu x ^ 2 + Wv x ^ 2) * gw a x) (Ioi 0) := by
        have hWu_c : ContinuousOn Wu (Ici 0) :=
          ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).sub (continuousOn_const.mul (hchi_c .amp).1)).congr fun x _ => (hW_eq x).1
        have hWv_c : ContinuousOn Wv (Ici 0) :=
          ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).sub (continuousOn_const.mul (hchi_c .amp).2)).congr fun x _ => (hW_eq x).2
        have hm1 : AEStronglyMeasurable Wu (volume.restrict (Ioi 0)) :=
          (hWu_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        have hm2 : AEStronglyMeasurable Wv (volume.restrict (Ioi 0)) :=
          (hWv_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        refine ((hV1_int.add hqa_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le),
          (hW_eq x).1, (hW_eq x).2]
        have hsq : ((Vu x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x) ^ 2 +
              ((Vv x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x) ^ 2 ≤
            2 * (((Vu x - qs * Ss.chiU .weak x) ^ 2 + (Vv x - qs * Ss.chiV .weak x) ^ 2) +
              ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2)) := by
          nlinarith [sq_nonneg ((Vu x - qs * Ss.chiU .weak x) + qa * Ss.chiU .amp x),
            sq_nonneg ((Vv x - qs * Ss.chiV .weak x) + qa * Ss.chiV .amp x)]
        exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
      have hW_int' : IntegrableOn (fun x => (((Vu x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x) ^ 2 +
          ((Vv x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x) ^ 2) * gw a x) (Ioi 0) :=
        hW_int.congr_fun (fun x _ => by rw [← (hW_eq x).1, ← (hW_eq x).2]) measurableSet_Ioi
      have h1 := x2Norm_sub_le hV1_int hqa_int hW_int'
      have h2 := x2Norm_sub_le hint_V hqs_int hV1_int
      rw [x2Norm_smul] at h1; rw [x2Norm_smul] at h2
      have hW_x2 : x2Norm a Wu Wv ≤ (Nraw.eval a + Ncol.eval a * tp.Qstar.eval a) * P * Δ := by
        rw [x2Norm_congr_Ioi (fun x _ => hW_eq x)]
        have hc1 := (hchi_x2 .weak (by simp [centralModes])).2
        have hc2 := (hchi_x2 .amp (by simp [centralModes])).2
        have hq_sum : |qs| * x2Norm a (Ss.chiU .weak) (Ss.chiV .weak) +
            |qa| * x2Norm a (Ss.chiU .amp) (Ss.chiV .amp) ≤ Ncol.eval a * tp.Qstar.eval a * P * Δ := by
          calc |qs| * x2Norm a (Ss.chiU .weak) (Ss.chiV .weak) + |qa| * x2Norm a (Ss.chiU .amp) (Ss.chiV .amp)
              ≤ |qs| * Ncol.eval a + |qa| * Ncol.eval a :=
                add_le_add (mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hc2 (abs_nonneg _))
            _ = (|qs| + |qa|) * Ncol.eval a := by ring
            _ ≤ (tp.Qstar.eval a * P * Δ) * Ncol.eval a := mul_le_mul_of_nonneg_right hQ_t5 (Ncol.eval_nonneg ha_pos.le)
            _ = Ncol.eval a * tp.Qstar.eval a * P * Δ := by ring
        linarith only [h1, h2, hV_x2, hq_sum]
      exact ⟨hW_int, hW_x2⟩
    have hR_x2 : x2Norm a Ru Rv ≤ (Nraw.eval a + Ncol.eval a * tp.Qstar.eval a + Ncol.eval a * tp.K.eval a) * P * Δ := by
      have hkFa_int : IntegrableOn (fun x => ((y.k s * refFaU ν (y.β s) x) ^ 2 +
          (y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) (Ioi 0) := by
        have heq : (fun x => ((y.k s * refFaU ν (y.β s) x) ^ 2 + (y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) =
            (fun x => y.k s ^ 2 * ((refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x)) := by funext x; ring
        rw [heq]; exact hFa_x2.1.const_mul (y.k s ^ 2)
      have hWu_c : ContinuousOn Wu (Ici 0) :=
        ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).sub (continuousOn_const.mul (hchi_c .amp).1)).congr fun x _ => (hW_eq x).1
      have hWv_c : ContinuousOn Wv (Ici 0) :=
        ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).sub (continuousOn_const.mul (hchi_c .amp).2)).congr fun x _ => (hW_eq x).2
      have hR_int : IntegrableOn (fun x => ((Wu x + y.k s * refFaU ν (y.β s) x) ^ 2 +
          (Wv x + y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) (Ioi 0) := by
        have hm1 : AEStronglyMeasurable (fun x => Wu x + y.k s * refFaU ν (y.β s) x) (volume.restrict (Ioi 0)) :=
          ((hWu_c.add (continuousOn_const.mul hFaU_c)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        have hm2 : AEStronglyMeasurable (fun x => Wv x + y.k s * refFaV ν (y.β s) x) (volume.restrict (Ioi 0)) :=
          ((hWv_c.add (continuousOn_const.mul hFaV_c)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        refine ((hW_x2_and_int.1.add hkFa_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
        have hsq : (Wu x + y.k s * refFaU ν (y.β s) x) ^ 2 + (Wv x + y.k s * refFaV ν (y.β s) x) ^ 2 ≤
            2 * ((Wu x ^ 2 + Wv x ^ 2) + ((y.k s * refFaU ν (y.β s) x) ^ 2 + (y.k s * refFaV ν (y.β s) x) ^ 2)) := by
          nlinarith [sq_nonneg (Wu x - y.k s * refFaU ν (y.β s) x), sq_nonneg (Wv x - y.k s * refFaV ν (y.β s) x)]
        exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
      rw [x2Norm_congr_Ioi (fun x _ => hR_eq x)]
      have h1 := x2Norm_add_le hW_x2_and_int.1 hkFa_int hR_int
      rw [x2Norm_smul] at h1
      have h2 : |y.k s| * x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ Ncol.eval a * tp.K.eval a * P * Δ := by
        calc |y.k s| * x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s))
            ≤ (tp.K.eval a * Δ) * (Ncol.eval a * P) :=
              mul_le_mul hk_t4 hFa_x2.2 (x2Norm_nonneg _ _ _) (mul_nonneg (tp.K.eval_nonneg ha_pos.le) hΔ_pos.le)
          _ = Ncol.eval a * tp.K.eval a * P * Δ := by ring
      linarith only [h1, hW_x2_and_int.2, h2]
    have hsc_ge : P * Δ ≤ sc := by
      dsimp only [sc]; rw [hP32_eq]
      have hPΔ_nn : 0 ≤ P * Δ := mul_nonneg hP_pos.le hΔ_pos.le
      calc P * Δ = P * Δ * 1 := (mul_one _).symm
        _ ≤ P * Δ * √P := mul_le_mul_of_nonneg_left hsqP_ge1 hPΔ_nn
        _ = P * √P * Δ := by ring
    -- Helper bounds for the 4 `prepFnNorm` terms
    have hV_sup03 : ∀ x ∈ Icc (0 : ℝ) 3, |Vu x / sc| + |Vv x / sc| ≤ 16 * Nraw.eval a := fun x hx => by
      rw [abs_div, abs_div, abs_of_pos hsc_pos, ← add_div, div_le_iff₀ hsc_pos]
      have h1 : |Vu x| + |Vv x| ≤ Nraw.eval a * P * Δ * (1 + x) ^ 2 := hV_pt x hx.1
      have h1x : (1 + x) ^ 2 ≤ 16 := by nlinarith only [hx.1, hx.2]
      have hnn : 0 ≤ Nraw.eval a * P * Δ := mul_nonneg (mul_nonneg (Nraw.eval_nonneg ha_pos.le) hP_pos.le) hΔ_pos.le
      have h2 : |Vu x| + |Vv x| ≤ 16 * Nraw.eval a * P * Δ := by
        calc |Vu x| + |Vv x| ≤ Nraw.eval a * P * Δ * (1 + x) ^ 2 := h1
          _ ≤ Nraw.eval a * P * Δ * 16 := mul_le_mul_of_nonneg_left h1x hnn
          _ = 16 * Nraw.eval a * P * Δ := by ring
      nlinarith only [h2, hsc_ge, Nraw.eval_nonneg ha_pos.le]
    have hchi_sup03 : ∀ i ∈ centralModes, ∀ x ∈ Icc (0 : ℝ) 3,
        |Ss.chiU i x| + |Ss.chiV i x| ≤ 2 * Ncol.eval a := fun i hi x hx => by
      have h1 : |Ss.chiU i x| + |Ss.chiV i x| ≤ Ncol.eval a * √(1 + x) := (hchi_col i hi).1 x hx.1
      have hsq : √(1 + x) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [hx.2]
      have h2 := mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg ha_pos.le)
      linarith only [h1, h2]
    have hFa_sup03 : ∀ x ∈ Icc (0 : ℝ) 3,
        |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ 4 * Ncol.eval a * P := fun x hx => by
      have h1 : |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ Ncol.eval a * P * (1 + x) := hFa_pt x hx.1
      have h1x : 1 + x ≤ 4 := by linarith only [hx.2]
      have h2 := mul_le_mul_of_nonneg_left h1x (mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le)
      linarith only [h1, h2]
    have hPH_mul : P ^ C.H * P ^ (-C.H) = 1 := by
      rw [← Real.rpow_add hP_pos, add_neg_cancel, Real.rpow_zero]
    have hV_prep : prepFnNorm a P C.H C.Jsp C.Kin (fun x => Vu x / sc) (fun x => Vv x / sc) ≤ N_V.eval a := by
      refine (prepNorm_le hP_pos.le (A := Nraw.eval a * P * Δ / sc) (S := 16 * Nraw.eval a)
        (T := 50 * Cstar * a * Nδ.eval a ^ 2 * P ^ (-C.H)) ?_ hV_sup03 hVu_hot).trans ?_
      · rw [sqrt_integral_div_sq hsc_pos Vu Vv]
        exact div_le_div_of_nonneg_right hV_x2 hsc_pos.le
      · have h1 : √P * (Nraw.eval a * P * Δ / sc) = Nraw.eval a := by
          dsimp only [sc]; rw [hP32_eq]; field_simp [hP_pos.ne', hsqP_pos.ne', hΔ_pos.ne']
        have h2 : P ^ C.H * (50 * Cstar * a * Nδ.eval a ^ 2 * P ^ (-C.H)) = 50 * Cstar * a * Nδ.eval a ^ 2 := by
          calc P ^ C.H * (50 * Cstar * a * Nδ.eval a ^ 2 * P ^ (-C.H))
              = 50 * Cstar * a * Nδ.eval a ^ 2 * (P ^ C.H * P ^ (-C.H)) := by ring
            _ = 50 * Cstar * a * Nδ.eval a ^ 2 := by rw [hPH_mul, mul_one]
        rw [h1, h2]
        have hNV_eval : N_V.eval a = 20 * Nraw.eval a + (1 + 50 * Cstar * a) * Nδ.eval a ^ 2 := by
          dsimp only [N_V]
          rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_pow]
        rw [hNV_eval]
        nlinarith only [Nraw.eval_nonneg ha_pos.le, sq_nonneg (Nδ.eval a)]
    have hVu0_prep : prepFnNorm a P C.H C.Jsp C.Kin (fun x => Vu x / sc) (fun _ => 0) ≤ N_V.eval a := by
      refine (prepNorm_le hP_pos.le (A := Nraw.eval a * P * Δ / sc) (S := 16 * Nraw.eval a)
        (T := 50 * Cstar * a * Nδ.eval a ^ 2 * P ^ (-C.H)) ?_ (fun x hx => by
          have := hV_sup03 x hx; rw [abs_zero, add_zero]; linarith only [this, abs_nonneg (Vv x / sc)]) hVu_hot).trans ?_
      · have hint_le : ∫ x in Ioi (0 : ℝ), ((Vu x / sc) ^ 2 + (0 : ℝ) ^ 2) * gw a x ≤
            ∫ x in Ioi (0 : ℝ), ((Vu x / sc) ^ 2 + (Vv x / sc) ^ 2) * gw a x := by
          have hI1 : IntegrableOn (fun x => ((Vu x / sc) ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) := by
            have hm : AEStronglyMeasurable (fun x => Vu x / sc) (volume.restrict (Ioi 0)) :=
              ((hVu_c.div_const sc).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
            refine (hint_V.div_const (sc ^ 2)).mono' (((hm.pow 2).add aestronglyMeasurable_const).mul (continuous_gw a).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
            have : ((Vu x / sc) ^ 2 + (0 : ℝ) ^ 2) * gw a x ≤ ((Vu x ^ 2 + Vv x ^ 2) * gw a x) / sc ^ 2 := by
              rw [div_pow, zero_pow two_ne_zero, add_zero, div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos a x).le) (sq_nonneg sc)
            exact this
          have hI2 : IntegrableOn (fun x => ((Vu x / sc) ^ 2 + (Vv x / sc) ^ 2) * gw a x) (Ioi 0) := by
            have heq : (fun x => ((Vu x / sc) ^ 2 + (Vv x / sc) ^ 2) * gw a x) =
                fun x => ((Vu x ^ 2 + Vv x ^ 2) * gw a x) / sc ^ 2 := by funext x; field_simp
            rw [heq]; exact hint_V.div_const (sc ^ 2)
          exact setIntegral_mono_on hI1 hI2 measurableSet_Ioi fun x _ =>
            mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (Vv x / sc)]) (gw_pos a x).le
        calc √(∫ x in Ioi (0 : ℝ), ((Vu x / sc) ^ 2 + (0 : ℝ) ^ 2) * gw a x)
            ≤ √(∫ x in Ioi (0 : ℝ), ((Vu x / sc) ^ 2 + (Vv x / sc) ^ 2) * gw a x) := Real.sqrt_le_sqrt hint_le
          _ = x2Norm a Vu Vv / sc := sqrt_integral_div_sq hsc_pos Vu Vv
          _ ≤ Nraw.eval a * P * Δ / sc := div_le_div_of_nonneg_right hV_x2 hsc_pos.le
      · have h1 : √P * (Nraw.eval a * P * Δ / sc) = Nraw.eval a := by
          dsimp only [sc]; rw [hP32_eq]; field_simp [hP_pos.ne', hsqP_pos.ne', hΔ_pos.ne']
        have h2 : P ^ C.H * (50 * Cstar * a * Nδ.eval a ^ 2 * P ^ (-C.H)) = 50 * Cstar * a * Nδ.eval a ^ 2 := by
          calc P ^ C.H * (50 * Cstar * a * Nδ.eval a ^ 2 * P ^ (-C.H))
              = 50 * Cstar * a * Nδ.eval a ^ 2 * (P ^ C.H * P ^ (-C.H)) := by ring
            _ = 50 * Cstar * a * Nδ.eval a ^ 2 := by rw [hPH_mul, mul_one]
        rw [h1, h2]
        have hNV_eval : N_V.eval a = 20 * Nraw.eval a + (1 + 50 * Cstar * a) * Nδ.eval a ^ 2 := by
          dsimp only [N_V]
          rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_pow]
        rw [hNV_eval]
        nlinarith only [Nraw.eval_nonneg ha_pos.le, sq_nonneg (Nδ.eval a)]
    have hq_sc : (|qs| + |qa|) / sc ≤ tp.Qstar.eval a := by
      rw [div_le_iff₀ hsc_pos]
      have hQ_t5' : |qs| + |qa| ≤ tp.Qstar.eval a * (P * Δ) := by
        have : |qs| + |qa| ≤ tp.Qstar.eval a * P * Δ := hQ_t5
        linarith only [this]
      exact hQ_t5'.trans (mul_le_mul_of_nonneg_left hsc_ge (tp.Qstar.eval_nonneg ha_pos.le))
    have hk_sc : |y.k s| / sc ≤ tp.K.eval a / P := by
      rw [div_le_div_iff₀ hsc_pos hP_pos]
      have hk_t4' : |y.k s| ≤ tp.K.eval a * Δ := hk_t4
      have h1 := mul_le_mul_of_nonneg_right hk_t4' hP_pos.le
      have h2 := mul_le_mul_of_nonneg_left hsc_ge (tp.K.eval_nonneg ha_pos.le)
      linarith only [h1, h2]
    have hW_sup03 : ∀ x ∈ Icc (0 : ℝ) 3, |Wu x / sc| + |Wv x / sc| ≤
        16 * Nraw.eval a + 2 * Ncol.eval a * tp.Qstar.eval a := fun x hx => by
      have hV3 := hV_sup03 x hx
      have hc1 := hchi_sup03 .weak (by simp [centralModes]) x hx
      have hc2 := hchi_sup03 .amp (by simp [centralModes]) x hx
      have hu_tri : |Wu x| ≤ |Vu x| + |qs| * |Ss.chiU .weak x| + |qa| * |Ss.chiU .amp x| := by
        rw [(hW_eq x).1]; exact abs_sub_mul_sub_mul_le _ _ _ _ _
      have hv_tri : |Wv x| ≤ |Vv x| + |qs| * |Ss.chiV .weak x| + |qa| * |Ss.chiV .amp x| := by
        rw [(hW_eq x).2]; exact abs_sub_mul_sub_mul_le _ _ _ _ _
      have htot : |Wu x| + |Wv x| ≤ (|Vu x| + |Vv x|) + (|qs| + |qa|) * (2 * Ncol.eval a) := by
        have h1 : |qs| * (|Ss.chiU .weak x| + |Ss.chiV .weak x|) ≤ |qs| * (2 * Ncol.eval a) :=
          mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
        have h2 : |qa| * (|Ss.chiU .amp x| + |Ss.chiV .amp x|) ≤ |qa| * (2 * Ncol.eval a) :=
          mul_le_mul_of_nonneg_left hc2 (abs_nonneg _)
        linarith only [hu_tri, hv_tri, h1, h2]
      rw [abs_div, abs_div, abs_of_pos hsc_pos, ← add_div]
      rw [abs_div, abs_div, abs_of_pos hsc_pos, ← add_div] at hV3
      have hdiv := div_le_div_of_nonneg_right htot hsc_pos.le
      conv_rhs at hdiv => rw [add_div, mul_div_right_comm]
      have h3 : (|qs| + |qa|) / sc * (2 * Ncol.eval a) ≤ tp.Qstar.eval a * (2 * Ncol.eval a) :=
        mul_le_mul_of_nonneg_right hq_sc (by linarith [Ncol.eval_nonneg ha_pos.le])
      linarith only [hdiv, hV3, h3]
    have hW_hot : ∀ x ≥ cutPoint C.Kin P, (1 + x) ^ (-C.Jsp) * |Wu x / sc| ≤
        (50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a) * P ^ (-C.H) := fun x hx => by
      have hV_h := hVu_hot x hx
      have hc1 := hchi_h .weak (by simp [centralModes]) x hx
      have hc2 := hchi_h .amp (by simp [centralModes]) x hx
      have hu_tri : |Wu x| ≤ |Vu x| + |qs| * |Ss.chiU .weak x| + |qa| * |Ss.chiU .amp x| := by
        rw [(hW_eq x).1]; exact abs_sub_mul_sub_mul_le _ _ _ _ _
      have hx_nn : 0 ≤ x := by
        have hH1 : 0 ≤ C.H + 1 := by linarith [C.hH]
        have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP_ge1
        have hterm : 0 ≤ 20 * (C.H + 1) * Real.log P / P := by positivity
        linarith only [hx, haR_le_Kin, Fasm.hR1, hterm]
      have hJ_nn : 0 ≤ (1 + x) ^ (-C.Jsp) := Real.rpow_nonneg (by linarith only [hx_nn]) _
      rw [abs_div, abs_of_pos hsc_pos]
      rw [abs_div, abs_of_pos hsc_pos] at hV_h
      have hstep1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_tri hsc_pos.le) hJ_nn
      have h1 : (|qs| / sc) * ((1 + x) ^ (-C.Jsp) * |Ss.chiU .weak x|) ≤ (|qs| / sc) * (Nhot.eval a * P ^ (-C.H)) :=
        mul_le_mul_of_nonneg_left hc1 (div_nonneg (abs_nonneg _) hsc_pos.le)
      have h2 : (|qa| / sc) * ((1 + x) ^ (-C.Jsp) * |Ss.chiU .amp x|) ≤ (|qa| / sc) * (Nhot.eval a * P ^ (-C.H)) :=
        mul_le_mul_of_nonneg_left hc2 (div_nonneg (abs_nonneg _) hsc_pos.le)
      have h3 : (|qs| + |qa|) / sc * (Nhot.eval a * P ^ (-C.H)) ≤ tp.Qstar.eval a * (Nhot.eval a * P ^ (-C.H)) :=
        mul_le_mul_of_nonneg_right hq_sc (mul_nonneg (Nhot.eval_nonneg ha_pos.le) (Real.rpow_nonneg hP_pos.le _))
      have hrew : (1 + x) ^ (-C.Jsp) * ((|Vu x| + |qs| * |Ss.chiU .weak x| + |qa| * |Ss.chiU .amp x|) / sc) =
          (1 + x) ^ (-C.Jsp) * (|Vu x| / sc) +
          (|qs| / sc) * ((1 + x) ^ (-C.Jsp) * |Ss.chiU .weak x|) +
          (|qa| / sc) * ((1 + x) ^ (-C.Jsp) * |Ss.chiU .amp x|) := by ring
      rw [hrew] at hstep1
      have hsum : (|qs| / sc) * (Nhot.eval a * P ^ (-C.H)) + (|qa| / sc) * (Nhot.eval a * P ^ (-C.H)) =
          (|qs| + |qa|) / sc * (Nhot.eval a * P ^ (-C.H)) := by ring
      linarith only [hstep1, hV_h, h1, h2, h3, hsum]
    have hW_prep : prepFnNorm a P C.H C.Jsp C.Kin (fun x => Wu x / sc) (fun x => Wv x / sc) ≤
        N_V.eval a + N_chi.eval a * tp.Qstar.eval a := by
      refine (prepNorm_le hP_pos.le (A := (Nraw.eval a + Ncol.eval a * tp.Qstar.eval a) * P * Δ / sc)
        (S := 16 * Nraw.eval a + 2 * Ncol.eval a * tp.Qstar.eval a)
        (T := (50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a) * P ^ (-C.H))
        ?_ hW_sup03 hW_hot).trans ?_
      · rw [sqrt_integral_div_sq hsc_pos Wu Wv]
        exact div_le_div_of_nonneg_right hW_x2_and_int.2 hsc_pos.le
      · have h1 : √P * ((Nraw.eval a + Ncol.eval a * tp.Qstar.eval a) * P * Δ / sc) =
            Nraw.eval a + Ncol.eval a * tp.Qstar.eval a := by
          dsimp only [sc]; rw [hP32_eq]; field_simp [hP_pos.ne', hsqP_pos.ne', hΔ_pos.ne']
        have h2 : P ^ C.H * ((50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a) * P ^ (-C.H)) =
            50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a := by
          calc P ^ C.H * ((50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a) * P ^ (-C.H))
              = (50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a) * (P ^ C.H * P ^ (-C.H)) := by ring
            _ = 50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a := by rw [hPH_mul, mul_one]
        rw [h1, h2]
        have hNV_eval : N_V.eval a = 20 * Nraw.eval a + (1 + 50 * Cstar * a) * Nδ.eval a ^ 2 := by
          dsimp only [N_V]
          rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_pow]
        have hNchi_eval : N_chi.eval a = 3 * Ncol.eval a + Nhot.eval a := by
          dsimp only [N_chi]; rw [PosPoly.eval_add, PosPoly.eval_smulPos]
        rw [hNV_eval, hNchi_eval]
        nlinarith only [Nraw.eval_nonneg ha_pos.le, sq_nonneg (Nδ.eval a)]
    have hR_sup03 : ∀ x ∈ Icc (0 : ℝ) 3, |Ru x / sc| + |Rv x / sc| ≤
        16 * Nraw.eval a + 2 * Ncol.eval a * tp.Qstar.eval a + 4 * Ncol.eval a * tp.K.eval a := fun x hx => by
      have hW3 := hW_sup03 x hx
      have hF3 := hFa_sup03 x hx
      have hu_tri : |Ru x| ≤ |Wu x| + |y.k s| * |refFaU ν (y.β s) x| := by
        rw [(hR_eq x).1]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
      have hv_tri : |Rv x| ≤ |Wv x| + |y.k s| * |refFaV ν (y.β s) x| := by
        rw [(hR_eq x).2]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
      have htot : |Ru x| + |Rv x| ≤ (|Wu x| + |Wv x|) + |y.k s| * (4 * Ncol.eval a * P) := by
        have h1 := mul_le_mul_of_nonneg_left hF3 (abs_nonneg (y.k s))
        linarith only [hu_tri, hv_tri, h1]
      rw [abs_div, abs_div, abs_of_pos hsc_pos, ← add_div]
      rw [abs_div, abs_div, abs_of_pos hsc_pos, ← add_div] at hW3
      have hdiv := div_le_div_of_nonneg_right htot hsc_pos.le
      conv_rhs at hdiv => rw [add_div, mul_div_right_comm]
      have h3 : |y.k s| / sc * (4 * Ncol.eval a * P) ≤ (tp.K.eval a / P) * (4 * Ncol.eval a * P) :=
        mul_le_mul_of_nonneg_right hk_sc (by linarith [mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le])
      have h4 : (tp.K.eval a / P) * (4 * Ncol.eval a * P) = 4 * Ncol.eval a * tp.K.eval a := by
        field_simp [hP_pos.ne']
      linarith only [hdiv, hW3, h3, h4]
    have hR_hot : ∀ x ≥ cutPoint C.Kin P, (1 + x) ^ (-C.Jsp) * |Ru x / sc| ≤
        (50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a + 5 * tp.K.eval a) * P ^ (-C.H) := fun x hx => by
      have hW_h := hW_hot x hx
      have hF_h := hFa_hot x hx
      have hu_tri : |Ru x| ≤ |Wu x| + |y.k s| * |refFaU ν (y.β s) x| := by
        rw [(hR_eq x).1]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
      have hx_nn : 0 ≤ x := by
        have hH1 : 0 ≤ C.H + 1 := by linarith [C.hH]
        have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP_ge1
        have hterm : 0 ≤ 20 * (C.H + 1) * Real.log P / P := by positivity
        linarith only [hx, haR_le_Kin, Fasm.hR1, hterm]
      have hJ_nn : 0 ≤ (1 + x) ^ (-C.Jsp) := Real.rpow_nonneg (by linarith only [hx_nn]) _
      rw [abs_div, abs_of_pos hsc_pos]
      rw [abs_div, abs_of_pos hsc_pos] at hW_h
      have hstep1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_tri hsc_pos.le) hJ_nn
      have hrew : (1 + x) ^ (-C.Jsp) * ((|Wu x| + |y.k s| * |refFaU ν (y.β s) x|) / sc) =
          (1 + x) ^ (-C.Jsp) * (|Wu x| / sc) + (|y.k s| / sc) * ((1 + x) ^ (-C.Jsp) * |refFaU ν (y.β s) x|) := by ring
      rw [hrew] at hstep1
      have hk_sc1 : |y.k s| / sc ≤ tp.K.eval a := hk_sc.trans (div_le_self (tp.K.eval_nonneg ha_pos.le) hP_ge1)
      have h1 : (|y.k s| / sc) * ((1 + x) ^ (-C.Jsp) * |refFaU ν (y.β s) x|) ≤ tp.K.eval a * (5 * P ^ (-C.H)) := by
        calc (|y.k s| / sc) * ((1 + x) ^ (-C.Jsp) * |refFaU ν (y.β s) x|)
            ≤ (|y.k s| / sc) * (5 * P ^ (-C.H)) := mul_le_mul_of_nonneg_left hF_h (div_nonneg (abs_nonneg _) hsc_pos.le)
          _ ≤ tp.K.eval a * (5 * P ^ (-C.H)) := mul_le_mul_of_nonneg_right hk_sc1 (by positivity)
      linarith only [hstep1, hW_h, h1]
    have hR_prep : prepFnNorm a P C.H C.Jsp C.Kin (fun x => Ru x / sc) (fun x => Rv x / sc) ≤
        N_V.eval a + N_chi.eval a * tp.Qstar.eval a + N_Fa.eval a * tp.K.eval a := by
      refine (prepNorm_le hP_pos.le (A := (Nraw.eval a + Ncol.eval a * tp.Qstar.eval a + Ncol.eval a * tp.K.eval a) * P * Δ / sc)
        (S := 16 * Nraw.eval a + 2 * Ncol.eval a * tp.Qstar.eval a + 4 * Ncol.eval a * tp.K.eval a)
        (T := (50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a + 5 * tp.K.eval a) * P ^ (-C.H))
        ?_ hR_sup03 hR_hot).trans ?_
      · rw [sqrt_integral_div_sq hsc_pos Ru Rv]
        exact div_le_div_of_nonneg_right hR_x2 hsc_pos.le
      · have h1 : √P * ((Nraw.eval a + Ncol.eval a * tp.Qstar.eval a + Ncol.eval a * tp.K.eval a) * P * Δ / sc) =
            Nraw.eval a + Ncol.eval a * tp.Qstar.eval a + Ncol.eval a * tp.K.eval a := by
          dsimp only [sc]; rw [hP32_eq]; field_simp [hP_pos.ne', hsqP_pos.ne', hΔ_pos.ne']
        have h2 : P ^ C.H * ((50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a + 5 * tp.K.eval a) * P ^ (-C.H)) =
            50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a + 5 * tp.K.eval a := by
          calc P ^ C.H * ((50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a + 5 * tp.K.eval a) * P ^ (-C.H))
              = (50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a + 5 * tp.K.eval a) * (P ^ C.H * P ^ (-C.H)) := by ring
            _ = 50 * Cstar * a * Nδ.eval a ^ 2 + Nhot.eval a * tp.Qstar.eval a + 5 * tp.K.eval a := by rw [hPH_mul, mul_one]
        rw [h1, h2]
        have hNV_eval : N_V.eval a = 20 * Nraw.eval a + (1 + 50 * Cstar * a) * Nδ.eval a ^ 2 := by
          dsimp only [N_V]
          rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_pow]
        have hNchi_eval : N_chi.eval a = 3 * Ncol.eval a + Nhot.eval a := by
          dsimp only [N_chi]; rw [PosPoly.eval_add, PosPoly.eval_smulPos]
        have hNFa_eval : N_Fa.eval a = 5 * Ncol.eval a + 5 := by
          dsimp only [N_Fa]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
        rw [hNV_eval, hNchi_eval, hNFa_eval]
        nlinarith only [Nraw.eval_nonneg ha_pos.le, sq_nonneg (Nδ.eval a)]
    have hN_eval : N.eval a = 4 * N_V.eval a + 4 * N_chi.eval a + 4 * N_Fa.eval a := by
      dsimp only [N]
      rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_smulPos, PosPoly.eval_smulPos]
      ring
    have hNV_nn : 0 ≤ N_V.eval a := N_V.eval_nonneg ha_pos.le
    have hNchi_nn : 0 ≤ N_chi.eval a := N_chi.eval_nonneg ha_pos.le
    have hNFa_nn : 0 ≤ N_Fa.eval a := N_Fa.eval_nonneg ha_pos.le
    have hQ_nn : 0 ≤ tp.Qstar.eval a := tp.Qstar.eval_nonneg ha_pos.le
    have hK_nn : 0 ≤ tp.K.eval a := tp.K.eval_nonneg ha_pos.le
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hN_eval]
      nlinarith only [hV_prep, hVu0_prep, hW_prep, hR_prep, hNV_nn, hNchi_nn, hNFa_nn, hQ_nn, hK_nn]
    · -- Pointwise bound `|Vu| + |Vv| + |Wu| + |Wv| + |Ru| + |Rv| ≤ N(a) * (1 + Qstar + K) * P² * Δ * (1 + x)²`
      have h1x_sq : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have hsq_1x : √(1 + x) ≤ (1 + x) ^ 2 :=
        (by rw [Real.sqrt_le_left (by linarith only [hx])]; nlinarith only [hx] : √(1 + x) ≤ 1 + x).trans h1x_sq
      have hV_pt_x := hV_pt x hx
      have hW_pt_x : |Wu x| + |Wv x| ≤ (Nraw.eval a + Ncol.eval a * tp.Qstar.eval a) * P * Δ * (1 + x) ^ 2 := by
        have hc1 := (hchi_col .weak (by simp [centralModes])).1 x hx
        have hc2 := (hchi_col .amp (by simp [centralModes])).1 x hx
        have hu_tri : |Wu x| ≤ |Vu x| + |qs| * |Ss.chiU .weak x| + |qa| * |Ss.chiU .amp x| := by
          rw [(hW_eq x).1]; exact abs_sub_mul_sub_mul_le _ _ _ _ _
        have hv_tri : |Wv x| ≤ |Vv x| + |qs| * |Ss.chiV .weak x| + |qa| * |Ss.chiV .amp x| := by
          rw [(hW_eq x).2]; exact abs_sub_mul_sub_mul_le _ _ _ _ _
        have h1 : |qs| * (|Ss.chiU .weak x| + |Ss.chiV .weak x|) ≤ |qs| * (Ncol.eval a * (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hc1.trans (mul_le_mul_of_nonneg_left hsq_1x (Ncol.eval_nonneg ha_pos.le))) (abs_nonneg _)
        have h2 : |qa| * (|Ss.chiU .amp x| + |Ss.chiV .amp x|) ≤ |qa| * (Ncol.eval a * (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hc2.trans (mul_le_mul_of_nonneg_left hsq_1x (Ncol.eval_nonneg ha_pos.le))) (abs_nonneg _)
        have h3 : (|qs| + |qa|) * (Ncol.eval a * (1 + x) ^ 2) ≤ (tp.Qstar.eval a * P * Δ) * (Ncol.eval a * (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_right hQ_t5 (mul_nonneg (Ncol.eval_nonneg ha_pos.le) (sq_nonneg _))
        linarith only [hu_tri, hv_tri, hV_pt_x, h1, h2, h3]
      have hR_pt_x : |Ru x| + |Rv x| ≤ (Nraw.eval a + Ncol.eval a * tp.Qstar.eval a + Ncol.eval a * tp.K.eval a) * P * Δ * (1 + x) ^ 2 := by
        have hF_x := hFa_pt x hx
        have hu_tri : |Ru x| ≤ |Wu x| + |y.k s| * |refFaU ν (y.β s) x| := by
          rw [(hR_eq x).1]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
        have hv_tri : |Rv x| ≤ |Wv x| + |y.k s| * |refFaV ν (y.β s) x| := by
          rw [(hR_eq x).2]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
        have h1 : |y.k s| * (|refFaU ν (y.β s) x| + |refFaV ν (y.β s) x|) ≤
            (tp.K.eval a * Δ) * (Ncol.eval a * P * (1 + x) ^ 2) :=
          mul_le_mul hk_t4 (hF_x.trans (mul_le_mul_of_nonneg_left h1x_sq (mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le)))
            (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hK_nn hΔ_pos.le)
        linarith only [hu_tri, hv_tri, hW_pt_x, h1]
      have hsum_pt : |Vu x| + |Vv x| + |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤
          (3 * Nraw.eval a + 2 * Ncol.eval a * tp.Qstar.eval a + Ncol.eval a * tp.K.eval a) * P * Δ * (1 + x) ^ 2 := by
        linarith only [hV_pt_x, hW_pt_x, hR_pt_x]
      have hcoef_le : 3 * Nraw.eval a + 2 * Ncol.eval a * tp.Qstar.eval a + Ncol.eval a * tp.K.eval a ≤
          N.eval a * (1 + tp.Qstar.eval a + tp.K.eval a) := by
        have hNV_ge : 20 * Nraw.eval a ≤ N_V.eval a := by
          dsimp only [N_V]; rw [PosPoly.eval_add, PosPoly.eval_smulPos]
          linarith only [((PosPoly.linear 1 (50 * Cstar) one_pos (by positivity)).mul (Nδ.pow 2)).eval_nonneg ha_pos.le]
        have hNchi_ge : 3 * Ncol.eval a ≤ N_chi.eval a := by
          dsimp only [N_chi]; rw [PosPoly.eval_add, PosPoly.eval_smulPos]
          linarith only [Nhot.eval_nonneg ha_pos.le]
        have hNFa_ge : 5 * Ncol.eval a ≤ N_Fa.eval a := by
          dsimp only [N_Fa]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
          linarith only [Ncol.eval_nonneg ha_pos.le]
        rw [hN_eval]
        nlinarith only [hNV_ge, hNchi_ge, hNFa_ge, hNV_nn, hNchi_nn, hNFa_nn, hQ_nn, hK_nn,
          Nraw.eval_nonneg ha_pos.le, Ncol.eval_nonneg ha_pos.le]
      have hP_le_P2 : P * Δ * (1 + x) ^ 2 ≤ P ^ 2 * Δ * (1 + x) ^ 2 := by
        have hnn : 0 ≤ Δ * (1 + x) ^ 2 := mul_nonneg hΔ_pos.le (sq_nonneg _)
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP_ge1]
        nlinarith only [hP12, hnn]
      calc |Vu x| + |Vv x| + |Wu x| + |Wv x| + |Ru x| + |Rv x|
          ≤ (3 * Nraw.eval a + 2 * Ncol.eval a * tp.Qstar.eval a + Ncol.eval a * tp.K.eval a) * (P * Δ * (1 + x) ^ 2) := by
            linarith only [hsum_pt]
        _ ≤ (N.eval a * (1 + tp.Qstar.eval a + tp.K.eval a)) * (P ^ 2 * Δ * (1 + x) ^ 2) :=
            mul_le_mul hcoef_le hP_le_P2 (mul_nonneg (mul_nonneg hP_pos.le hΔ_pos.le) (sq_nonneg _))
              (mul_nonneg (N.eval_nonneg ha_pos.le) (by linarith only [hQ_nn, hK_nn]))
        _ = N.eval a * (1 + tp.Qstar.eval a + tp.K.eval a) * P ^ 2 * Δ * (1 + x) ^ 2 := by ring
  · exact ⟨PosPoly.const 1 one_pos, β0, le_rfl, fun F₀ T₀ F T τmax y s₀ S hctx =>
      absurd (chartCtx_two_le_rho hctx) hρ⟩

/-! ### 5. #38 Corollary `fimiv7:lambda2` (`fimiv7_lambda2_statement'`) -/

/-- For any positive polynomial `N` and `c > 0`, `N(a(β)) * exp(-c * a(β)) → 0` as `β → ∞`. -/
lemma posPoly_refA_mul_exp_neg_tendsto_zero {ν c : ℝ} (N : PosPoly)
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hc : 0 < c) :
    Tendsto (fun β => N.eval (refA ν β) * Real.exp (-(c * refA ν β))) atTop (𝓝 0) := by
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  have ha_top : Tendsto (refA ν) atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [Filter.eventually_ge_atTop βcf] with β hβ; exact (hcf β hβ ν hν).hloga)
      Real.tendsto_log_atTop
  have hterm : ∀ k : ℕ, Tendsto (fun a : ℝ => a ^ k * Real.exp (-(c * a))) atTop (𝓝 0) := fun k => by
    have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have h2 : Tendsto (fun a : ℝ => (c * a) ^ k * Real.exp (-(c * a))) atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop hc)
    have h3 := h2.const_mul ((c ^ k)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr fun a => ?_
    rw [mul_pow]; field_simp [pow_ne_zero k hc.ne']
  have hsum_n : ∀ n : ℕ, Tendsto (fun a : ℝ =>
      ∑ k ∈ Finset.range n, N.coeff k * (a ^ k * Real.exp (-(c * a)))) atTop (𝓝 0) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have h1 : Tendsto (fun a : ℝ =>
          (∑ k ∈ Finset.range m, N.coeff k * (a ^ k * Real.exp (-(c * a)))) +
            N.coeff m * (a ^ m * Real.exp (-(c * a)))) atTop (𝓝 (0 + 0)) :=
        ih.add (by simpa only [mul_zero] using (hterm m).const_mul (N.coeff m))
      rw [add_zero] at h1
      exact h1.congr fun a => (Finset.sum_range_succ _ m).symm
  have hsum : Tendsto (fun a : ℝ => N.eval a * Real.exp (-(c * a))) atTop (𝓝 0) := by
    refine (hsum_n (N.deg + 1)).congr fun a => ?_
    unfold PosPoly.eval; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact hsum.comp ha_top

/-- For any positive polynomial `N`, `N(a(β)) * μ(β) * √(P(β)) → 0` as `β → ∞` for `1/2 ≤ ν < 1`. -/
lemma posPoly_refA_mul_mu_sqrtP_tendsto_zero {ν : ℝ} (N : PosPoly)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    Tendsto (fun β => N.eval (refA ν β) * refMu ν β * √(refP ν β)) atTop (𝓝 0) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  let Nbig : PosPoly := (N.smulPos (16 * Real.exp 7) (by positivity)).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow 3)
  have htop : Tendsto (fun β => Nbig.eval (refA ν β) * Real.exp (-(1 / 4 * refA ν β))) atTop (𝓝 0) :=
    posPoly_refA_mul_exp_neg_tendsto_zero Nbig hν (by norm_num)
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards [Filter.eventually_ge_atTop βcf] with β hβ
    have hCF := hcf β hβ ν hν
    have ha_ge : 50000 ≤ refA ν β := hCF.ha
    have ha0 : 0 ≤ refA ν β := by linarith only [ha_ge]
    have hμ0 : 0 ≤ refMu ν β := hCF.hmu.le
    exact mul_nonneg (mul_nonneg (N.eval_nonneg ha0) hμ0) (Real.sqrt_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop βcf] with β hβ
    have hCF := hcf β hβ ν hν
    let a := refA ν β
    let P := refP ν β
    let μ := refMu ν β
    have ha_ge : 50000 ≤ a := hCF.ha
    have ha_pos : 0 < a := by linarith only [ha_ge]
    have hP_ge : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
    have hP_pos : 0 < P := by linarith only [hP_ge]
    have hsqP_pos : 0 < √P := Real.sqrt_pos.mpr hP_pos
    have hβp : β ^ (1 - 1 / ν) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hCF.hβ.le (by
        have : 1 < 1 / ν := by rw [lt_div_iff₀ (by linarith [hν1])]; linarith [hν2]
        linarith only [this])
    have hμP : μ * P ≤ 16 * Real.exp 7 * a ^ 3 :=
      hCF.hmuP.trans (by
        calc 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν)
            ≤ 16 * Real.exp 7 * a ^ 3 * 1 := mul_le_mul_of_nonneg_left hβp (by positivity)
          _ = 16 * Real.exp 7 * a ^ 3 := mul_one _)
    have hsqP_ge : Real.exp (1 / 4 * a) ≤ √P := by
      rw [Real.le_sqrt (Real.exp_pos _).le hP_pos.le, ← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 4 * a) = a / 2 := by push_cast; ring
      rw [this]; exact hCF.hexpP
    have hμsqP : μ * √P ≤ 16 * Real.exp 7 * a ^ 3 * Real.exp (-(1 / 4 * a)) := by
      have h1 : μ * √P = (μ * P) / √P := by
        rw [eq_div_iff hsqP_pos.ne', mul_assoc, Real.mul_self_sqrt hP_pos.le]
      rw [h1, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) hμP (Real.exp_pos _) hsqP_ge
    have hNbig_eval : Nbig.eval a = 16 * Real.exp 7 * N.eval a * (1 + a) ^ 3 := by
      dsimp only [Nbig]
      rw [PosPoly.eval_mul, PosPoly.eval_smulPos, PosPoly.eval_pow, PosPoly.eval_linear]; ring
    rw [hNbig_eval]
    have ha3 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ ha_pos.le (by linarith) 3
    calc N.eval a * μ * √P = N.eval a * (μ * √P) := by ring
      _ ≤ N.eval a * (16 * Real.exp 7 * a ^ 3 * Real.exp (-(1 / 4 * a))) :=
          mul_le_mul_of_nonneg_left hμsqP (N.eval_nonneg ha_pos.le)
      _ = 16 * Real.exp 7 * N.eval a * a ^ 3 * Real.exp (-(1 / 4 * a)) := by ring
      _ ≤ 16 * Real.exp 7 * N.eval a * (1 + a) ^ 3 * Real.exp (-(1 / 4 * a)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 ?_) (Real.exp_pos _).le
          exact mul_nonneg (by positivity) (N.eval_nonneg ha_pos.le)

/-- Opaque per-`β` core of Corollary `fimiv7:lambda2` (keeping `D`, `S`, `P`, `a`, `μ` abstract
so Lean's kernel never unfolds `ProfileFamily`). -/
private lemma lambda2_core_of {ν β a P μ M Ncol_val Nred_val Nobs_val NF0_val : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hP_eq : P = refP ν β)
    (ha_pos : 0 < a) (hP_pos : 0 < P) (hμ_pos : 0 < μ)
    (hLFa : D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
      ((2 * a : ℝ) : ℂ) • refColAt ν β a +
      ((2 * μ : ℝ) : ℂ) • ((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) : H2Space a))
    (hell_Fa : R10.pinX D.ha wPin P (profW' ν β) (refColAt ν β a) = 1)
    (hFa_y0 : R10.y0Norm D.ha D.prof P M (refColAt ν β a) ≤ Ncol_val * P)
    (hlam2_lo : a ≤ S.eig .frame2) (hlam2_hi : S.eig .frame2 ≤ 3 * a)
    (hnot_other : ∀ i : ModeIdx, i ≠ .frame2 → 2 * a ≠ S.eig i)
    (hred_op : ‖S.reducedRes .frame2‖ ≤ Nred_val ∧
      ((2 * a : ℂ) ∈ nonEig D.linOp →
        ‖D.res (2 * a : ℂ) * (ContinuousLinearMap.id ℂ (H2Space a) -
          rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))‖ ≤ Nred_val))
    (hred_obs :
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
      let Q2 := ContinuousLinearMap.id ℂ (H2Space a) - Pi2
      (R10.y0Norm D.ha D.prof P M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.reducedRes .frame2 F0)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes .frame2 F0)‖ ≤ Nobs_val * √P) ∧
      ((2 * a : ℂ) ∈ nonEig D.linOp →
        R10.y0Norm D.ha D.prof P M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) ((D.res (2 * a : ℂ) * Q2) F0)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) ((D.res (2 * a : ℂ) * Q2) F0)‖ ≤ Nobs_val * √P))
    (hF0_norm : ‖((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) : H2Space a)‖ ≤ NF0_val * P)
    (hsmall : 2 * Nobs_val * μ * √P ≤ 1)
    (_hNcol_nn : 0 ≤ Ncol_val) (hNred_nn : 0 ≤ Nred_val) (_hNobs_nn : 0 ≤ Nobs_val)
    (_hNF0_nn : 0 ≤ NF0_val) (ha_ge1 : 1 ≤ a) :
    let Fa := refColAt ν β a
    let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
    let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
    let phi2t := Pi2 Fa
    let rho2 := phi2t - Fa
    let c2t := (R10.pinX D.ha wPin P (profW' ν β) phi2t).re
    let chi2t := R10.pinProj D.ha wPin P (profW' ν β) Fa phi2t
    let k2t := P * c2t / (S.eig .frame2 + P)
    let Phi2t : AugSpace a := (phi2t - (k2t : ℂ) • Fa, (k2t : ℂ))
    ((2 * a : ℂ) ∈ nonEig D.linOp →
      rho2 = ((2 * μ : ℝ) : ℂ) • (D.res (2 * a : ℂ) ((ContinuousLinearMap.id ℂ (H2Space a) - Pi2) F0))) ∧
    ‖rho2‖ ≤ (2 * Nred_val * NF0_val) * μ * P ∧
    R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha wPin P (profW' ν β) Fa rho2) +
      ‖R10.pinX D.ha wPin P (profW' ν β) rho2‖ ≤ (2 * Nobs_val) * μ * √P ∧
    |c2t - 1| ≤ (2 * Nobs_val) * μ * √P ∧
    R10.y0Norm D.ha D.prof P M chi2t ≤ (2 * Nobs_val) * μ * √P ∧
    S.augYNormWithDeriv M Phi2t ((S.eig .frame2 * k2t : ℝ) : ℂ) ≤ (6 * Ncol_val + 9) * a := by
  subst hP_eq
  let Fa := refColAt ν β a
  let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
  let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
  let Q2 := ContinuousLinearMap.id ℂ (H2Space a) - Pi2
  let phi2t := Pi2 Fa
  let rho2 := phi2t - Fa
  let c2t := (R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t).re
  let chi2t := R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa phi2t
  let k2t := refP ν β * c2t / (S.eig .frame2 + refP ν β)
  let Phi2t : AugSpace a := (phi2t - (k2t : ℂ) • Fa, (k2t : ℂ))
  have hphi2t_eq : phi2t = S.psi .frame2 Fa • (S.phi .frame2 : H2Space a) := S.hpsi_riesz .frame2 Fa
  have hphi2t_dom : phi2t ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    rw [hphi2t_eq]; exact Submodule.smul_mem _ _ (S.phi .frame2).2
  have hrho2_dom : rho2 ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
    Submodule.sub_mem _ hphi2t_dom S.hFa_dom
  have hL_phi2t : D.linOp ⟨phi2t, hphi2t_dom⟩ = Pi2 (D.linOp ⟨Fa, S.hFa_dom⟩) := by
    have h1 : ⟨phi2t, hphi2t_dom⟩ = S.psi .frame2 Fa • S.phi .frame2 := Subtype.ext hphi2t_eq
    rw [h1, LinearMap.map_smul, S.hphi_eig .frame2, S.hpsi_riesz .frame2,
      fiveMode_psi_linOp S .frame2 ⟨Fa, S.hFa_dom⟩, smul_smul, mul_comm]
  have hrho2_eq_op : ((2 * a : ℝ) : ℂ) • rho2 - D.linOp ⟨rho2, hrho2_dom⟩ =
      ((2 * μ : ℝ) : ℂ) • Q2 F0 := by
    have hsub_dom : ⟨rho2, hrho2_dom⟩ = (⟨phi2t, hphi2t_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) -
        ⟨Fa, S.hFa_dom⟩ := Subtype.ext rfl
    rw [hsub_dom, LinearMap.map_sub, hL_phi2t, hLFa]
    simp only [Q2, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
    dsimp only [rho2, phi2t]; module
  -- Case 1: `(2a : ℂ) ∈ nonEig D.linOp`
  have hcase1 : (2 * a : ℂ) ∈ nonEig D.linOp →
      rho2 = ((2 * μ : ℝ) : ℂ) • (D.res (2 * a : ℂ) (Q2 F0)) := fun h2a => by
    have hL : D.res (2 * a : ℂ) ((2 * a : ℂ) • rho2 - D.linOp ⟨rho2, hrho2_dom⟩) = rho2 :=
      D.hres.left (2 * a : ℂ) h2a ⟨rho2, hrho2_dom⟩
    have hcast : ((2 * a : ℝ) : ℂ) = (2 * a : ℂ) := by push_cast; rfl
    rw [hcast] at hrho2_eq_op
    rw [← hL, hrho2_eq_op, map_smul]
  -- Case 2: `(2a : ℂ) ∉ nonEig D.linOp` implies `2a = λ₂` and `rho2 = (2μ) • S.reducedRes .frame2 F0`
  have hcase2 : (2 * a : ℂ) ∉ nonEig D.linOp →
      rho2 = ((2 * μ : ℝ) : ℂ) • S.reducedRes .frame2 F0 := fun hnot => by
    unfold nonEig at hnot
    simp only [mem_ofPred_eq, not_forall] at hnot
    obtain ⟨u, hu_eig, hu_ne⟩ := hnot
    have hre : -(a / 32) ≤ (2 * a : ℂ).re := by
      have : (2 * a : ℂ).re = 2 * a := by simp
      linarith only [this, ha_pos]
    obtain ⟨i, hi_eq⟩ := S.hspec_only u (2 * a : ℂ) hu_ne hu_eig hre
    have hi_real : 2 * a = S.eig i := by
      have := congrArg Complex.re hi_eq; simpa using this
    have hi2 : i = .frame2 := by
      by_contra hne; exact hnot_other i hne hi_real
    subst hi2
    obtain ⟨⟨hw_dom, hw_eq⟩, hw_psi⟩ := fiveMode_reducedRes_eq S .frame2 F0
    let diff := rho2 - ((2 * μ : ℝ) : ℂ) • S.reducedRes .frame2 F0
    have hdiff_dom : diff ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
      Submodule.sub_mem _ hrho2_dom (Submodule.smul_mem _ _ hw_dom)
    have hdiff_eig : D.linOp ⟨diff, hdiff_dom⟩ = (S.eig .frame2 : ℂ) • diff := by
      have hsub_d : ⟨diff, hdiff_dom⟩ = (⟨rho2, hrho2_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) -
          ((2 * μ : ℝ) : ℂ) • ⟨S.reducedRes .frame2 F0, hw_dom⟩ := Subtype.ext rfl
      rw [hsub_d, LinearMap.map_sub, LinearMap.map_smul]
      have hQ2_F0 : Q2 F0 = F0 - S.psi .frame2 F0 • (S.phi .frame2 : H2Space a) := by
        simp only [Q2, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, Pi2, S.hpsi_riesz .frame2]
      have h1 : D.linOp ⟨rho2, hrho2_dom⟩ = (S.eig .frame2 : ℂ) • rho2 - ((2 * μ : ℝ) : ℂ) • Q2 F0 := by
        have hcast : ((2 * a : ℝ) : ℂ) = (S.eig .frame2 : ℂ) := by exact_mod_cast hi_real
        rw [hcast] at hrho2_eq_op
        rw [sub_eq_iff_eq_add] at hrho2_eq_op
        rw [eq_sub_iff_add_eq, add_comm]; exact hrho2_eq_op.symm
      have h2 : D.linOp ⟨S.reducedRes .frame2 F0, hw_dom⟩ =
          (S.eig .frame2 : ℂ) • S.reducedRes .frame2 F0 - Q2 F0 := by
        rw [hQ2_F0]
        rw [sub_eq_iff_eq_add] at hw_eq
        rw [hw_eq]; abel
      rw [h1, h2]; dsimp only [diff]; module
    have hdiff_psi : S.psi .frame2 diff = 0 := by
      have hpsi_rho : S.psi .frame2 rho2 = 0 := by
        dsimp only [rho2]; rw [map_sub, hphi2t_eq, map_smul, S.hbiorth .frame2 .frame2]
        simp
      dsimp only [diff]; rw [map_sub, map_smul, hpsi_rho, hw_psi]; ring
    have hPi2_diff : Pi2 diff = diff :=
      rieszP_eigen_in D.hres (S.hrad_pos .frame2).le (S.hcirc .frame2)
        (D.hres_diff.continuousOn.mono (S.hcirc .frame2)) ⟨diff, hdiff_dom⟩ hdiff_eig
        (by simp [S.hrad_pos .frame2])
    have hPi2_zero : Pi2 diff = 0 := by
      dsimp only [Pi2]; rw [S.hpsi_riesz .frame2, hdiff_psi, zero_smul]
    exact sub_eq_zero.mp (hPi2_diff.symm.trans hPi2_zero)
  -- Bounds (2) and (3) uniformly across Case 1 & Case 2!
  have h2μ_norm : ‖((2 * μ : ℝ) : ℂ)‖ = 2 * μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hμ_pos])]
  have hrho2_norm : ‖rho2‖ ≤ 2 * Nred_val * NF0_val * μ * refP ν β := by
    by_cases h2a : (2 * a : ℂ) ∈ nonEig D.linOp
    · rw [hcase1 h2a, norm_smul, h2μ_norm]
      have h1 : ‖D.res (2 * a : ℂ) (Q2 F0)‖ ≤ Nred_val * ‖F0‖ := by
        have hcomp : D.res (2 * a : ℂ) (Q2 F0) = (D.res (2 * a : ℂ) * Q2) F0 := rfl
        rw [hcomp]
        exact ((D.res (2 * a : ℂ) * Q2).le_opNorm F0).trans
          (mul_le_mul_of_nonneg_right (hred_op.2 h2a) (norm_nonneg _))
      have h2 : ‖D.res (2 * a : ℂ) (Q2 F0)‖ ≤ Nred_val * (NF0_val * refP ν β) :=
        h1.trans (mul_le_mul_of_nonneg_left hF0_norm hNred_nn)
      nlinarith only [h2, hμ_pos]
    · rw [hcase2 h2a, norm_smul, h2μ_norm]
      have h1 : ‖S.reducedRes .frame2 F0‖ ≤ Nred_val * ‖F0‖ :=
        ((S.reducedRes .frame2).le_opNorm F0).trans
          (mul_le_mul_of_nonneg_right hred_op.1 (norm_nonneg _))
      have h2 : ‖S.reducedRes .frame2 F0‖ ≤ Nred_val * (NF0_val * refP ν β) :=
        h1.trans (mul_le_mul_of_nonneg_left hF0_norm hNred_nn)
      nlinarith only [h2, hμ_pos]
  have hFa_fd : R10.pairFormDomain D.ha Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hpinX_eq : ∀ u : H2Space a, u.2 ∈ formDomain D.ha →
      R10.pinX D.ha wPin (refP ν β) (profW' ν β) u = S.ellCLM u := fun u hu =>
    R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 (w' := profW' ν β) hu
  have hpinProj_smul : ∀ (c : ℂ) (u : H2Space a), R10.pairFormDomain D.ha u →
      R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa (c • u) =
        c • R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa u := fun c u hu => by
    unfold R10.pinProj
    have hcu : (c • u).2 ∈ formDomain D.ha := (hu.smul c).2
    rw [hpinX_eq (c • u) hcu, hpinX_eq u hu.2, map_smul, smul_eq_mul, smul_sub, smul_smul]
  have hrho2_obs : R10.y0Norm D.ha D.prof (refP ν β) M
        (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa rho2) +
      ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) rho2‖ ≤ 2 * Nobs_val * μ * √(refP ν β) := by
    by_cases h2a : (2 * a : ℂ) ∈ nonEig D.linOp
    · have hu_dom : D.res (2 * a : ℂ) (Q2 F0) ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
        D.hres.mem (2 * a : ℂ) h2a (Q2 F0)
      have hu_fd : R10.pairFormDomain D.ha (D.res (2 * a : ℂ) (Q2 F0)) :=
        R10.pairFormDomain.of_ouDomain hu_dom
      have hpu_fd : R10.pairFormDomain D.ha
          (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa (D.res (2 * a : ℂ) (Q2 F0))) :=
        hu_fd.sub (hFa_fd.smul _)
      have hcu2 : (((2 * μ : ℝ) : ℂ) • D.res (2 * a : ℂ) (Q2 F0)).2 ∈ formDomain D.ha :=
        (hu_fd.smul _).2
      rw [hcase1 h2a, hpinProj_smul _ _ hu_fd, hpinX_eq _ hcu2, map_smul, ← hpinX_eq _ hu_fd.2,
        smul_eq_mul, norm_mul]
      have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) hP_pos ((2 * μ : ℝ) : ℂ) hpu_fd
      rw [h2μ_norm] at h1 ⊢
      have h2 : R10.y0Norm D.ha D.prof (refP ν β) M
            (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa (D.res (2 * a : ℂ) (Q2 F0))) +
          ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (D.res (2 * a : ℂ) (Q2 F0))‖ ≤
          Nobs_val * √(refP ν β) := hred_obs.2 h2a
      nlinarith only [h1, h2, hμ_pos]
    · obtain ⟨⟨hw_dom, _⟩, _⟩ := fiveMode_reducedRes_eq S .frame2 F0
      have hw_fd : R10.pairFormDomain D.ha (S.reducedRes .frame2 F0) :=
        R10.pairFormDomain.of_ouDomain hw_dom
      have hpw_fd : R10.pairFormDomain D.ha
          (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa (S.reducedRes .frame2 F0)) :=
        hw_fd.sub (hFa_fd.smul _)
      have hcw2 : (((2 * μ : ℝ) : ℂ) • S.reducedRes .frame2 F0).2 ∈ formDomain D.ha :=
        (hw_fd.smul _).2
      rw [hcase2 h2a, hpinProj_smul _ _ hw_fd, hpinX_eq _ hcw2, map_smul, ← hpinX_eq _ hw_fd.2,
        smul_eq_mul, norm_mul]
      have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) hP_pos ((2 * μ : ℝ) : ℂ) hpw_fd
      rw [h2μ_norm] at h1 ⊢
      have h2 := hred_obs.1
      nlinarith only [h1, h2, hμ_pos]
  -- Bounds (4) and (5): `|c2t - 1|` and `y0Norm chi2t`
  have hphi2t_fd : R10.pairFormDomain D.ha phi2t := R10.pairFormDomain.of_ouDomain hphi2t_dom
  have hrho2_fd : R10.pairFormDomain D.ha rho2 := R10.pairFormDomain.of_ouDomain hrho2_dom
  have hphi2t_split : phi2t = Fa + rho2 := by dsimp only [rho2]; abel
  have hpinX_phi2t : R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t =
      1 + R10.pinX D.ha wPin (refP ν β) (profW' ν β) rho2 := by
    rw [hpinX_eq phi2t hphi2t_fd.2, hphi2t_split, map_add,
      ← hpinX_eq Fa hFa_fd.2, ← hpinX_eq rho2 hrho2_fd.2, hell_Fa]
  have hc2t_sub1 : |c2t - 1| ≤ 2 * Nobs_val * μ * √(refP ν β) := by
    have hre : c2t - 1 = (R10.pinX D.ha wPin (refP ν β) (profW' ν β) rho2).re := by
      dsimp only [c2t]; rw [hpinX_phi2t]; simp
    rw [hre]
    have hnn := R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := refP ν β) (M := M)
      (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa rho2)
    exact (Complex.abs_re_le_norm _).trans (by linarith only [hrho2_obs, hnn])
  have hchi2t_eq : chi2t = R10.pinProj D.ha wPin (refP ν β) (profW' ν β) Fa rho2 := by
    dsimp only [chi2t]; unfold R10.pinProj
    rw [hpinX_phi2t, add_smul, one_smul]; dsimp only [rho2]; abel
  have hchi2t_y0 : R10.y0Norm D.ha D.prof (refP ν β) M chi2t ≤ 2 * Nobs_val * μ * √(refP ν β) := by
    rw [hchi2t_eq]
    linarith only [hrho2_obs, norm_nonneg (R10.pinX D.ha wPin (refP ν β) (profW' ν β) rho2)]
  -- Exact reality of `R10.pinX phi2t = (c2t : ℂ)` (zero imaginary residual!)
  have hpinX_phi2t_real : R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t = (c2t : ℂ) := by
    have h1 : R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t =
        S.psi .frame2 Fa * S.ellCLM (S.phi .frame2 : H2Space a) := by
      rw [hpinX_eq phi2t hphi2t_fd.2, hphi2t_eq, map_smul, smul_eq_mul]
    have hpsi_re : S.psi .frame2 Fa = ((S.psiFn .frame2 (refFaU ν β) (refFaV ν β) : ℝ) : ℂ) := by
      have hFa_eq : Fa = (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
          R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) := rfl
      rw [hFa_eq]
      exact fiveMode_psi_ofReal_eq S .frame2 (refFaU ν β) (refFaV ν β)
    have hprod_re : R10.pinX D.ha wPin (refP ν β) (profW' ν β) phi2t =
        ((S.psiFn .frame2 (refFaU ν β) (refFaV ν β) * S.pinCoeff .frame2 : ℝ) : ℂ) := by
      rw [h1, hpsi_re, fiveMode_ellCLM_phi_eq_pinCoeff S .frame2]; push_cast; rfl
    dsimp only [c2t]; rw [hprod_re]; simp
  -- Bound (6): `S.augYNormWithDeriv M Phi2t (λ₂ k̃₂) ≤ (6 Ncol + 9) a`
  have hPhi2t_bd : S.augYNormWithDeriv M Phi2t ((S.eig .frame2 * k2t : ℝ) : ℂ) ≤ (6 * Ncol_val + 9) * a := by
    have hPhi1_eq : Phi2t.1 = chi2t + ((c2t - k2t : ℝ) : ℂ) • Fa := by
      have hchi_unfold : chi2t = phi2t - (c2t : ℂ) • Fa := by
        dsimp only [chi2t]; unfold R10.pinProj; rw [hpinX_phi2t_real]
      dsimp only [Phi2t]; rw [hchi_unfold]; push_cast; module
    have hchi2t_fd : R10.pairFormDomain D.ha chi2t := hphi2t_fd.sub (hFa_fd.smul _)
    have hPhi1_y0 : R10.y0Norm D.ha D.prof (refP ν β) M Phi2t.1 ≤
        R10.y0Norm D.ha D.prof (refP ν β) M chi2t +
          |c2t - k2t| * R10.y0Norm D.ha D.prof (refP ν β) M Fa := by
      rw [hPhi1_eq]
      have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := M) hP_pos
        hchi2t_fd (hFa_fd.smul ((c2t - k2t : ℝ) : ℂ))
      have h2 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) hP_pos
        ((c2t - k2t : ℝ) : ℂ) hFa_fd
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      linarith only [h1, h2]
    have hc2t_le2 : |c2t| ≤ 2 := by
      have h1 := abs_le.mp (hc2t_sub1.trans hsmall)
      exact abs_le.mpr ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have hden_pos : 0 < S.eig .frame2 + refP ν β := by linarith only [hlam2_lo, ha_pos, hP_pos]
    have hk2t_le2 : |k2t| ≤ 2 := by
      dsimp only [k2t]
      rw [abs_div, abs_mul, abs_of_pos hP_pos, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have : refP ν β * |c2t| ≤ refP ν β * 2 := mul_le_mul_of_nonneg_left hc2t_le2 hP_pos.le
      nlinarith only [this, hlam2_lo, ha_pos]
    have hdiff_ck : |c2t - k2t| ≤ 6 * a / refP ν β := by
      have heq : c2t - k2t = S.eig .frame2 / (S.eig .frame2 + refP ν β) * c2t := by
        dsimp only [k2t]; field_simp [hden_pos.ne']; ring
      rw [heq, abs_mul, abs_div, abs_of_pos (by linarith only [hlam2_lo, ha_pos] : 0 < S.eig .frame2),
        abs_of_pos hden_pos]
      have hfrac : S.eig .frame2 / (S.eig .frame2 + refP ν β) ≤ 3 * a / refP ν β := by
        rw [div_le_div_iff₀ hden_pos hP_pos]
        nlinarith only [hlam2_lo, hlam2_hi, ha_pos, hP_pos]
      calc S.eig .frame2 / (S.eig .frame2 + refP ν β) * |c2t|
          ≤ (3 * a / refP ν β) * 2 := mul_le_mul hfrac hc2t_le2 (abs_nonneg _) (by positivity)
        _ = 6 * a / refP ν β := by ring
    have hterm_Fa : |c2t - k2t| * R10.y0Norm D.ha D.prof (refP ν β) M Fa ≤ 6 * Ncol_val * a := by
      calc |c2t - k2t| * R10.y0Norm D.ha D.prof (refP ν β) M Fa
          ≤ (6 * a / refP ν β) * (Ncol_val * refP ν β) :=
            mul_le_mul hdiff_ck hFa_y0
              (R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := refP ν β) (M := M) Fa) (by positivity)
        _ = 6 * Ncol_val * a := by field_simp [hP_pos.ne']
    have hterm_k' : |S.eig .frame2 * k2t| ≤ 6 * a := by
      rw [abs_mul, abs_of_pos (by linarith only [hlam2_lo, ha_pos] : 0 < S.eig .frame2)]
      nlinarith only [hlam2_lo, hlam2_hi, hk2t_le2, ha_pos, abs_nonneg k2t]
    unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
    have hk_norm : ‖Phi2t.2‖ = |k2t| := by
      dsimp only [Phi2t]; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hk_norm, Complex.norm_real, Real.norm_eq_abs]
    have hchi1 : R10.y0Norm D.ha D.prof (refP ν β) M chi2t ≤ 1 := hchi2t_y0.trans hsmall
    linarith only [hPhi1_y0, hchi1, hterm_Fa, hk2t_le2, hterm_k', ha_ge1]
  exact ⟨hcase1, hrho2_norm, hrho2_obs, hc2t_sub1, hchi2t_y0, hPhi2t_bd⟩

set_option maxHeartbeats 2400000 in
/-- **#38 Corollary `fimiv7:lambda2` (Structure of the `λ_2` column, paper line 26822).**
Chains `fimiv7_reduced_of` (#37), `fiveMode_linOp_refColAt`, `fiveMode_reducedRes_eq`,
`F0_family`, `P32_family`, `filteredprepv6_columns_statement'` (Track EVI),
`ChartIdentities.lambda2_k_limit`, and `Need.prelowv4_lambda2_asymp`. -/
theorem fimiv7_lambda2_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (heig : Need.frozenallv4_eig_loc PF)
    (hcirc : Need.prelowv4_circle_bounds PF C)
    (hcol : filteredprepv6_columns_statement' PF C)
    (hlasymp : Need.prelowv4_lambda2_asymp PF) :
    fimiv7_lambda2_statement' PF C := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨εred, Nred, βred, hεred_pos, hβred_ge, hred⟩ := fimiv7_reduced_of PF C heig hcirc
  obtain ⟨Ω₁, βeig, hΩ₁_pos, hβeig_ge, heig'⟩ := heig
  obtain ⟨Ncol, βcol, hβcol_ge, hcol'⟩ := hcol
  obtain ⟨βLFa, hβLFa_ge, hLFa⟩ := fiveMode_linOp_refColAt PF
  obtain ⟨βell, _, hell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨CF0, hCF0_nn, βF0, hF0⟩ := F0_family canonColdFamily
  obtain ⟨Cp32, hCp32_nn, βp32, hP32⟩ := P32_family canonColdFamily (H := C.H) (J := C.Jsp) (Kc := C.Kout)
    (by linarith [C.hH]) (by linarith [C.hJsp]) (le_trans C.hKin_gt_prof C.Kin_le_Kout)
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  obtain ⟨_, _, βamp, hamp, _⟩ := ampv4_family_stated canonColdFamily PF.hν1 PF.hν2
  obtain ⟨βcont, _, hcont⟩ := profile_continuousOn_eventually PF.hν1 PF.hν2
  -- Ensure `|λ₂ / (2a) - 1| ≤ min (εred / 4) (1 / 2)` so `|λ₂ - 2a| ≤ εred * a / 2` and `a ≤ λ₂ ≤ 3a`!
  let δlam : ℝ := min (εred / 4) (1 / 2)
  have hδlam_pos : 0 < δlam := lt_min (by positivity) (by norm_num)
  obtain ⟨βlam, hβlam_ge, hlam⟩ := hlasymp δlam hδlam_pos
  -- Polynomials for `NF0`, `Nobs`, `N`
  let NF0 : PosPoly := PosPoly.linear (CF0 + 1) (CF0 + 1) (by linarith only [hCF0_nn]) (by linarith only [hCF0_nn])
  let Np32 : PosPoly := PosPoly.linear (Cp32 + 1) (Cp32 + 1) (by linarith only [hCp32_nn]) (by linarith only [hCp32_nn])
  let Nobs : PosPoly := Nred.mul Np32
  let N : PosPoly := (((Nred.mul NF0).smulPos 2 two_pos).add (Nobs.smulPos 2 two_pos)).add
    ((Ncol.smulPos 6 (by norm_num)).add (PosPoly.const 9 (by norm_num)))
  -- Ensure `2 * Nobs(a) * μ * √P ≤ 1` and `2 * a < Ω₁ * P²` for `β ≥ βstar`
  have hsmall_lim : Tendsto (fun β => (Nobs.smulPos 2 two_pos).eval (refA ν β) * refMu ν β * √(refP ν β)) atTop (𝓝 0) :=
    posPoly_refA_mul_mu_sqrtP_tendsto_zero (Nobs.smulPos 2 two_pos) PF.hν1 PF.hν2
  obtain ⟨βsm, hβsm⟩ := Filter.eventually_atTop.mp (hsmall_lim.eventually (Iio_mem_nhds zero_lt_one))
  have haP_lim : Tendsto (fun β => refA ν β / refP ν β) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (posPoly_refA_mul_exp_neg_tendsto_zero (PosPoly.linear 1 1 one_pos zero_le_one) hν (by norm_num : (0 : ℝ) < 1 / 2))
    · filter_upwards [Filter.eventually_ge_atTop βcf] with β hβ
      have hCF := hcf β hβ ν hν
      have ha_ge : 50000 ≤ refA ν β := hCF.ha
      have hP_ge : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
      exact div_nonneg (by linarith only [ha_ge]) (by linarith only [hP_ge])
    · filter_upwards [Filter.eventually_ge_atTop βcf] with β hβ
      have hCF := hcf β hβ ν hν
      have ha_ge : 50000 ≤ refA ν β := hCF.ha
      have ha_pos : 0 < refA ν β := by linarith only [ha_ge]
      have hexpP : Real.exp (refA ν β / 2) ≤ refP ν β := hCF.hexpP
      rw [PosPoly.eval_linear, Real.exp_neg, ← div_eq_mul_inv]
      have h12 : 1 / 2 * refA ν β = refA ν β / 2 := by ring
      rw [h12]
      exact div_le_div₀ (by linarith only [ha_pos]) (by linarith only [ha_pos]) (Real.exp_pos _) hexpP
  obtain ⟨βfast, hβfast⟩ := Filter.eventually_atTop.mp
    (haP_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < Ω₁ / 2)))
  let βstar : ℝ := max (max (max (max βred βeig) (max βcol βLFa)) (max (max βell βF0) (max βp32 βcf)))
    (max (max βcont βlam) (max (max βsm βfast) βamp))
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβred_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hmain : ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
      let phi2t := Pi2 Fa
      let rho2 := phi2t - Fa
      let c2t := (R10.pinX D.ha wPin P (profW' ν β) phi2t).re
      let chi2t := R10.pinProj D.ha wPin P (profW' ν β) Fa phi2t
      let k2t := P * c2t / (S.eig .frame2 + P)
      let Phi2t : AugSpace a := (phi2t - (k2t : ℂ) • Fa, (k2t : ℂ))
      ((2 * a : ℂ) ∈ nonEig D.linOp →
        rho2 = ((2 * μ : ℝ) : ℂ) • (D.res (2 * a : ℂ) ((ContinuousLinearMap.id ℂ (H2Space a) - Pi2) F0))) ∧
      ‖rho2‖ ≤ N.eval a * μ * P ∧
      R10.y0Norm D.ha D.prof P C.M (R10.pinProj D.ha wPin P (profW' ν β) Fa rho2) +
        ‖R10.pinX D.ha wPin P (profW' ν β) rho2‖ ≤ N.eval a * μ * √P ∧
      |c2t - 1| ≤ N.eval a * μ * √P ∧
      R10.y0Norm D.ha D.prof P C.M chi2t ≤ N.eval a * μ * √P ∧
      S.augYNormWithDeriv C.M Phi2t ((S.eig .frame2 * k2t : ℝ) : ℂ) ≤ N.eval a * a := by
    intro β hβ hβs
    have hβ_red : βred ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs
    have hβ_eig : βeig ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs
    have hβ_col : βcol ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs
    have hβ_LFa : βLFa ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs
    have hβ_ell : βell ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
    have hβ_F0 : βF0 ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
    have hβ_p32 : βp32 ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
    have hβ_cf : βcf ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβs
    have hβ_cont : βcont ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
    have hβ_lam : βlam ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs
    have hβ_sm : βsm ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
    have hβ_fast : βfast ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβs
    have hβ_amp : βamp ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβs
    let a := refA ν β
    let P := refP ν β
    let μ := refMu ν β
    let D := PF.coupled β hβ
    let S := PF.five β hβ
    have hCF := hcf β hβ_cf ν hν
    have ha_pos : 0 < a := D.ha
    have ha_ge : 50000 ≤ a := hCF.ha
    have ha_ge1 : 1 ≤ a := by linarith only [ha_ge]
    have hP_pos : 0 < P := S.hP_pos
    have hP_ge : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
    have hP_ge1 : 1 ≤ P := by linarith only [hP_ge]
    have hμ_pos : 0 < μ := hCF.hmu
    -- Pin of `Fa` and `y0Norm Fa`
    have hell_Fa : R10.pinX D.ha wPin P (profW' ν β) (refColAt ν β a) = 1 :=
      (hell S hβ_ell).2.2.1
    have hFa_y0 : R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) ≤ Ncol.eval a * P :=
      refColAt_y0Norm_le_of S C (hcol' β hβ hβ_col).2.2.2 (hell S hβ_ell).1
    -- Eigenvalue location & separation from `2 * a`
    have hlam_d := hlam β hβ hβ_lam
    have hlam2_close : |S.eig .frame2 - 2 * a| ≤ 2 * a * δlam := by
      have h2a_pos : 0 < 2 * a := by linarith only [ha_pos]
      have h1 : |S.eig .frame2 - 2 * a| = 2 * a * |S.eig .frame2 / (2 * a) - 1| := by
        rw [← abs_of_pos h2a_pos, ← abs_mul]
        congr 1; field_simp [h2a_pos.ne']; rw [abs_of_pos h2a_pos]
      rw [h1]; exact mul_le_mul_of_nonneg_left hlam_d h2a_pos.le
    have hlam2_lo : a ≤ S.eig .frame2 := by
      have h1 := (abs_le.mp hlam2_close).1
      have h2 : δlam ≤ 1 / 2 := min_le_right _ _
      nlinarith only [h1, h2, ha_pos]
    have hlam2_hi : S.eig .frame2 ≤ 3 * a := by
      have h1 := (abs_le.mp hlam2_close).2
      have h2 : δlam ≤ 1 / 2 := min_le_right _ _
      nlinarith only [h1, h2, ha_pos]
    have hlam2_in_ball : ‖(2 * a : ℂ) - (S.eig .frame2 : ℂ)‖ ≤ εred * a / 2 := by
      have hnorm : ‖(2 * a : ℂ) - (S.eig .frame2 : ℂ)‖ = |S.eig .frame2 - 2 * a| := by
        rw [show (2 * a : ℂ) - (S.eig .frame2 : ℂ) = ((2 * a - S.eig .frame2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [hnorm]
      have h1 : δlam ≤ εred / 4 := min_le_left _ _
      nlinarith only [hlam2_close, h1, ha_pos]
    have hnot_other : ∀ i : ModeIdx, i ≠ .frame2 → 2 * a ≠ S.eig i := by
      obtain ⟨hw, hamp, hf1_lo, hf1_hi, _, _, hfast_lo, _⟩ := heig' β hβ hβ_eig
      have h2a_lt_fast : 2 * a < Ω₁ * P ^ 2 := by
        have h1 : a / P < Ω₁ / 2 := hβfast β hβ_fast
        have h2 : 2 * a < Ω₁ * P := by
          have := (div_lt_iff₀ hP_pos).mp h1; linarith only [this]
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP_ge1]
        nlinarith only [h2, hP12, hΩ₁_pos]
      intro i hi
      cases i with
      | weak => have := S.heig_weak_neg; linarith only [this, ha_pos]
      | amp => have := (abs_le.mp hamp).2; linarith only [this, ha_pos]
      | frame1 => linarith only [hf1_hi, ha_pos]
      | frame2 => exact absurd rfl hi
      | fast => linarith only [hfast_lo, h2a_lt_fast]
    -- `F0` measurability, `ae`-agreement, `X²` norm, and `prepFnNorm` at `C.Kout`
    obtain ⟨hF0_int, _, hF0_bd⟩ := hF0 β hβ_F0 ν hν
    have hF0_cont : Continuous (refF0U ν β) := by
      have h1 : ContinuousOn (profF ν β) (Ici 0) := (hcont β hβ_cont).1
      have heq : refF0U ν β = fun x => profF ν β |x| := by
        funext x; simp only [refF0U, profF, abs_abs]
      rw [heq]
      exact h1.comp_continuous continuous_abs fun x => abs_nonneg x
    have hF0_memLp : MemLp (fun x => (refF0U ν β x : ℂ)) 2 (ouMeasure a) := by
      obtain ⟨ha_amp, hS_amp, _, _, _, _⟩ := hamp β hβ_amp
      refine (memLp_complex (hS_amp.cnF.memLp0 ha_amp)).ae_eq ?_
      filter_upwards [ouMeasure_ae_pos a] with x hx
      simp only [refF0U, profF, abs_of_pos hx]
    have hF0_ae : ((R10.toLpOU a (fun x => (refF0U ν β x : ℂ))) : ℝ → ℂ) =ᵐ[ouMeasure a]
        (fun x => (refF0U ν β x : ℂ)) := by
      rw [R10.toLpOU_eq_of_memLp hF0_memLp]; exact hF0_memLp.coeFn_toLp
    have h0_ae : ((0 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] (fun _ => ((0 : ℝ) : ℂ)) :=
      Lp.coeFn_zero ℂ 2 (ouMeasure a)
    have hF0_norm : ‖((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) : H2Space a)‖ ≤ NF0.eval a * P := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      have hsq : ‖R10.toLpOU a (fun x => (refF0U ν β x : ℂ))‖ ^ 2 =
          ∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x := by
        rw [norm_sq_eq_integral, integral_ouMeasure a]
        have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
            ‖(R10.toLpOU a (fun x => (refF0U ν β x : ℂ)) : ℝ → ℂ) x‖ ^ 2 * ouW a x =
              asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi, ouMeasure_ac a hF0_ae] with x hx hval
          have hgx : ouW a x = gw a x := by unfold ouW gw; ring_nf
          rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgx]
          simp only [refF0U, profF, abs_of_pos (mem_Ioi.mp hx)]
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae] with x hx hxi
        rw [smul_eq_mul, mul_comm (ouW a x), hx hxi]
      have hnorm_eq : ‖R10.toLpOU a (fun x => (refF0U ν β x : ℂ))‖ =
          √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_eq]
      have hF0_bd' : √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x) +
          √(∫ x in Ioi (0 : ℝ), (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 * gw a x) ≤
          CF0 * (1 + a) * P := hF0_bd
      have h1 : √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x) ≤
          CF0 * (1 + a) * P := by linarith only [hF0_bd', Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ), (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 * gw a x)]
      have hNF0_eval : NF0.eval a = (CF0 + 1) * (1 + a) := by
        dsimp only [NF0]; rw [PosPoly.eval_linear]; ring
      rw [hNF0_eval]; nlinarith only [h1, ha_pos, hP_pos]
    have hF0_prep : prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤
        Np32.eval a * P ^ (3 / 2 : ℝ) := by
      have hP32_F0 : prepNorm a P C.H C.Jsp C.Kout
          (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) (fun _ => 0) ≤
          Cp32 * (1 + a) := (hP32 β hβ_p32 ν hν).1
      have hP32_pos : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP_pos _
      -- `prepNorm` scales linearly by `P^{3/2}`!
      have hscale : prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) =
          P ^ (3 / 2 : ℝ) * prepFnNorm a P C.H C.Jsp C.Kout (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) := by
        unfold prepFnNorm prepNorm
        have h1 : √(∫ x in Ioi (0 : ℝ), (refF0U ν β x ^ 2 + (0 : ℝ) ^ 2) * gw a x) =
            P ^ (3 / 2 : ℝ) * √(∫ x in Ioi (0 : ℝ), ((refF0U ν β x / P ^ (3 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) * gw a x) := by
          have hs := sqrt_integral_div_sq (a := a) hP32_pos (refF0U ν β) (fun _ => 0)
          simp only [zero_div] at hs
          rw [hs]; field_simp [hP32_pos.ne']
        have h2 : sSup ((fun x => |refF0U ν β x| + |(0 : ℝ)|) '' Icc 0 3) =
            P ^ (3 / 2 : ℝ) * sSup ((fun x => |refF0U ν β x / P ^ (3 / 2 : ℝ)| + |(0 : ℝ)|) '' Icc 0 3) := by
          rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hP32_pos.le]
          congr 1; ext y; simp only [mem_image, smul_eq_mul, mem_smul_set, abs_zero, add_zero]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨|refF0U ν β x / P ^ (3 / 2 : ℝ)|, ⟨x, hx, rfl⟩, ?_⟩
            rw [abs_div, abs_of_pos hP32_pos]; field_simp [hP32_pos.ne']
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            rw [abs_div, abs_of_pos hP32_pos]; field_simp [hP32_pos.ne']
        have h3 : sSup ((fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P)) =
            P ^ (3 / 2 : ℝ) * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x / P ^ (3 / 2 : ℝ)|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P)) := by
          conv_rhs => rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hP32_pos.le]
          congr 1; ext y; simp only [mem_image, smul_eq_mul, mem_smul_set]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨(1 + x) ^ (-C.Jsp) * |refF0U ν β x / P ^ (3 / 2 : ℝ)|, ⟨x, hx, rfl⟩, ?_⟩
            rw [abs_div, abs_of_pos hP32_pos]; field_simp [hP32_pos.ne']
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            rw [abs_div, abs_of_pos hP32_pos]; field_simp [hP32_pos.ne']
        rw [h1, h2, h3]; ring
      have heq_f : prepFnNorm a P C.H C.Jsp C.Kout (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) =
          prepNorm a P C.H C.Jsp C.Kout
            (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) (fun _ => 0) := by
        unfold prepFnNorm prepNorm
        have h1 : ∫ x in Ioi (0 : ℝ), ((refF0U ν β x / P ^ (3 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) * gw a x =
            ∫ x in Ioi (0 : ℝ), ((asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) * gw a x :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx => by
            simp only [refF0U, profF, abs_of_pos (mem_Ioi.mp hx)]
        have h2 : (fun x => |refF0U ν β x / P ^ (3 / 2 : ℝ)| + |(0 : ℝ)|) '' Icc 0 3 =
            (fun x => |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)| + |(0 : ℝ)|) '' Icc 0 3 := by
          ext y; simp only [mem_image]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg hx.1] using h⟩,
            fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg hx.1] using h⟩⟩
        have hcut_nn : 0 ≤ 1 + (C.Kout * Real.log P - innerC0) / P := by
          have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP_ge1
          have hKout_pos : 0 ≤ C.Kout := le_trans (by linarith [C.hH, C.hKin_gt_prof]) C.Kin_le_Kout
          have h1 : -innerC0 / P ≥ -1 := by
            rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_one hP_pos]
            linarith [innerC0_bounds.2, hCF.hPb]
          have h2 : 0 ≤ C.Kout * Real.log P / P := by positivity
          have : (C.Kout * Real.log P - innerC0) / P = C.Kout * Real.log P / P + (-innerC0 / P) := by ring
          linarith only [this, h1, h2]
        have h3 : (fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x / P ^ (3 / 2 : ℝ)|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P) =
            (fun x => (1 + x) ^ (-C.Jsp) * |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P) := by
          ext y; simp only [mem_image]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg (le_trans hcut_nn hx)] using h⟩,
            fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg (le_trans hcut_nn hx)] using h⟩⟩
        rw [h1, h2, h3]
      rw [hscale, heq_f]
      have hNp32_eval : Np32.eval a = (Cp32 + 1) * (1 + a) := by
        dsimp only [Np32]; rw [PosPoly.eval_linear]; ring
      rw [hNp32_eval]
      nlinarith only [hP32_F0, hP32_pos, ha_pos]
    -- Unpack `fimiv7_reduced_of` at `j = .frame2`
    obtain ⟨hred_S_norm, hred_S_obs, hred_z⟩ := hred β hβ hβ_red .frame2 (by simp)
    have hPinv_P32 : P⁻¹ * (Np32.eval a * P ^ (3 / 2 : ℝ)) = Np32.eval a * √P := by
      rw [rpow_three_halves_eq hP_pos.le]; field_simp [hP_pos.ne']
    have hNobs_eval : Nobs.eval a = Nred.eval a * Np32.eval a := PosPoly.eval_mul Nred Np32 a
    have hred_op : ‖S.reducedRes .frame2‖ ≤ Nred.eval a ∧
        ((2 * a : ℂ) ∈ nonEig D.linOp →
          ‖D.res (2 * a : ℂ) * (ContinuousLinearMap.id ℂ (H2Space a) -
            rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))‖ ≤ Nred.eval a) :=
      ⟨hred_S_norm, fun h2a => (hred_z (2 * a : ℂ) hlam2_in_ball h2a).1⟩
    have hred_obs :
        let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
        let Pi2 := rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)
        let Q2 := ContinuousLinearMap.id ℂ (H2Space a) - Pi2
        (R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.reducedRes .frame2 F0)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes .frame2 F0)‖ ≤ Nobs.eval a * √P) ∧
        ((2 * a : ℂ) ∈ nonEig D.linOp →
          R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) ((D.res (2 * a : ℂ) * Q2) F0)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) ((D.res (2 * a : ℂ) * Q2) F0)‖ ≤ Nobs.eval a * √P) := by
      refine ⟨?_, fun h2a => ?_⟩
      · have h1 := (hred_S_obs (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
            (refF0U ν β) (fun _ => 0) hF0_cont.measurable measurable_const hF0_ae h0_ae).1
        have h2 : Nred.eval a * P⁻¹ * prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤
            Nobs.eval a * √P := by
          rw [hNobs_eval, mul_assoc (Nred.eval a) (Np32.eval a) √P, ← hPinv_P32, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF0_prep (inv_nonneg.mpr hP_pos.le))
            (Nred.eval_nonneg ha_pos.le)
        exact h1.trans h2
      · have h1 := (hred_z (2 * a : ℂ) hlam2_in_ball h2a).2 (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
            (refF0U ν β) (fun _ => 0) hF0_cont.measurable measurable_const hF0_ae h0_ae
        have h2 : Nred.eval a * P⁻¹ * prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤
            Nobs.eval a * √P := by
          rw [hNobs_eval, mul_assoc (Nred.eval a) (Np32.eval a) √P, ← hPinv_P32, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF0_prep (inv_nonneg.mpr hP_pos.le))
            (Nred.eval_nonneg ha_pos.le)
        exact h1.trans h2
    have hsmall : 2 * Nobs.eval a * μ * √P ≤ 1 := by
      have h1 := (hβsm β hβ_sm).le
      rw [PosPoly.eval_smulPos] at h1
      linarith only [h1]
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := lambda2_core_of S rfl ha_pos hP_pos hμ_pos
      (hLFa β hβ hβ_LFa) hell_Fa hFa_y0 hlam2_lo hlam2_hi hnot_other hred_op hred_obs hF0_norm
      hsmall (Ncol.eval_nonneg ha_pos.le) (Nred.eval_nonneg ha_pos.le)
      (Nobs.eval_nonneg ha_pos.le) (NF0.eval_nonneg ha_pos.le) ha_ge1
    have hN_eval : N.eval a = 2 * (Nred.eval a * NF0.eval a) + 2 * Nobs.eval a + (6 * Ncol.eval a + 9) := by
      dsimp only [N]
      rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul,
        PosPoly.eval_smulPos, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
    have h1_le : 2 * Nred.eval a * NF0.eval a ≤ N.eval a := by
      rw [hN_eval]
      have := Nobs.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; linarith only [this, ‹0 ≤ Nobs.eval a›]
    have h2_le : 2 * Nobs.eval a ≤ N.eval a := by
      rw [hN_eval]
      have h1 : 0 ≤ Nred.eval a * NF0.eval a := mul_nonneg (Nred.eval_nonneg ha_pos.le) (NF0.eval_nonneg ha_pos.le)
      have h2 := Ncol.eval_nonneg ha_pos.le; linarith only [h1, h2]
    have h3_le : 6 * Ncol.eval a + 9 ≤ N.eval a := by
      rw [hN_eval]
      have h1 : 0 ≤ Nred.eval a * NF0.eval a := mul_nonneg (Nred.eval_nonneg ha_pos.le) (NF0.eval_nonneg ha_pos.le)
      have h2 := Nobs.eval_nonneg ha_pos.le; linarith only [h1, h2]
    exact ⟨hc1,
      hc2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le hμ_pos.le) hP_pos.le),
      hc3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hμ_pos.le) (Real.sqrt_nonneg _)),
      hc4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hμ_pos.le) (Real.sqrt_nonneg _)),
      hc5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hμ_pos.le) (Real.sqrt_nonneg _)),
      hc6.trans (mul_le_mul_of_nonneg_right h3_le ha_pos.le)⟩
  refine ⟨N, βstar, hβstar_ge, hmain, ?_⟩
  -- Part 2: `λ₂ k̃₂ / (2a) → 1` via `ChartIdentities.lambda2_k_limit`!
  let lamFn : ℝ → ℝ := fun β => if h : βmin ≤ β then (PF.five β h).eig .frame2 else 2
  let aFn : ℝ → ℝ := fun β => if βstar ≤ β then refA ν β else 1
  let PFn : ℝ → ℝ := fun β => if βstar ≤ β then refP ν β else 1
  let ellFn : ℝ → ℝ := fun β => if h : βmin ≤ β then
    (R10.pinX (PF.coupled β h).ha wPin (refP ν β) (profW' ν β)
      (rieszP (PF.coupled β h).res ((PF.five β h).eig .frame2 : ℂ) ((PF.five β h).rad .frame2)
        (refColAt ν β (refA ν β)))).re else 1
  have hP_pos_all : ∀ β, 0 < PFn β := fun β => by
    dsimp only [PFn]; split_ifs with h
    · exact (PF.five β (le_trans hβstar_ge h)).hP_pos
    · exact one_pos
  have ha_pos_all : ∀ β, 0 < aFn β := fun β => by
    dsimp only [aFn]; split_ifs with h
    · exact (PF.coupled β (le_trans hβstar_ge h)).ha
    · exact one_pos
  have h1_lim : Tendsto (fun β => lamFn β / (2 * aFn β)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β₁, hβ₁_ge, hβ₁⟩ := hlasymp (ε / 2) (by positivity)
    refine ⟨max βstar β₁, fun β hβ => ?_⟩
    have hβs : βstar ≤ β := le_trans (le_max_left _ _) hβ
    have hβm : βmin ≤ β := le_trans hβstar_ge hβs
    have hβ1 : β₁ ≤ β := le_trans (le_max_right _ _) hβ
    dsimp only [lamFn, aFn]
    simp only [hβm, hβs, ↓reduceDIte, ↓reduceIte, Real.dist_eq]
    exact lt_of_le_of_lt (hβ₁ β hβm hβ1) (by linarith only [hε])
  have h2_lim : Tendsto ellFn atTop (𝓝 1) := by
    have hN_lim : Tendsto (fun β => N.eval (refA ν β) * refMu ν β * √(refP ν β)) atTop (𝓝 0) :=
      posPoly_refA_mul_mu_sqrtP_tendsto_zero N PF.hν1 PF.hν2
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp (hN_lim.eventually (Iio_mem_nhds hε))
    refine ⟨max βstar β₁, fun β hβ => ?_⟩
    have hβs : βstar ≤ β := le_trans (le_max_left _ _) hβ
    have hβm : βmin ≤ β := le_trans hβstar_ge hβs
    have hβ1 : β₁ ≤ β := le_trans (le_max_right _ _) hβ
    dsimp only [ellFn]
    simp only [hβm, ↓reduceDIte, Real.dist_eq]
    have hc4 := (hmain β hβm hβs).2.2.2.1
    exact lt_of_le_of_lt hc4 (hβ₁ β hβ1)
  have h3_lim : Tendsto (fun β => aFn β / PFn β) atTop (𝓝 0) := by
    refine haP_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop βstar] with β hβ
    dsimp only [aFn, PFn]; simp only [hβ, ↓reduceIte]
  have hk_lim := lambda2_k_limit hP_pos_all ha_pos_all h1_lim h2_lim h3_lim
  intro ε hε
  obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp (hk_lim.eventually (Metric.closedBall_mem_nhds 1 hε))
  refine ⟨max βstar β₁, le_max_left _ _, fun β hβ hβ1 => ?_⟩
  have hβs : βstar ≤ β := le_trans (le_max_left _ _) hβ1
  have h1 := hβ₁ β (le_trans (le_max_right _ _) hβ1)
  rw [Real.dist_eq] at h1
  dsimp only [lamFn, aFn, PFn, ellFn] at h1
  simp only [hβ, hβs, ↓reduceDIte, ↓reduceIte] at h1
  exact h1

end ThermoBlowup.Dyn.VIIA
