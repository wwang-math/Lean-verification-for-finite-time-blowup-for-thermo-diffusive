/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3c2): Tube Forcing Bounds (`#49 uc8:forcing`)

Delivers `#49` `uc8_forcing_of` (`DynStmtR5.uc8_forcing_statement'`, paper line 27774),
chaining `uc8_pinned_of`, `uc8_E3frame_of_continuous`, `uc8_fast_of_continuous`,
`fimiv7_residues_statement'`, `fimiv7_P32_statement'`, `filteredprepv6_pinned_statement'`,
and the shared helpers from `DynVIIB3c1.lean`.
-/
import ThermoBlowup.DynVIIB3c1

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff Pointwise
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

section Forcing

private lemma abs_add3_le (x1 x2 x3 : ℝ) : |x1 + x2 + x3| ≤ |x1| + |x2| + |x3| := by
  have t1 := abs_add_le (x1 + x2) x3
  have t2 := abs_add_le x1 x2
  linarith only [t1, t2]

private lemma abs_sum11_le (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ) :
    |((((((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) + x8) + x9) - x10) + x11)| ≤
      |x1| + |x2| + |x3| + (|x4| + |x6|) + |x5| + |x7| + |x8| + |x9| + |x10| + |x11| := by
  have t1 := abs_add_le (((((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) + x8) + x9) - x10) x11
  have t2 := abs_sub ((((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) + x8) + x9) x10
  have t3 := abs_add_le (((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) + x8) x9
  have t4 := abs_add_le ((((((x1 + x2) - x3) + x4) - x5) + x6) + x7) x8
  have t5 := abs_add_le (((((x1 + x2) - x3) + x4) - x5) + x6) x7
  have t6 := abs_add_le ((((x1 + x2) - x3) + x4) - x5) x6
  have t7 := abs_sub (((x1 + x2) - x3) + x4) x5
  have t8 := abs_add_le ((x1 + x2) - x3) x4
  have t9 := abs_sub (x1 + x2) x3
  have t10 := abs_add_le x1 x2
  linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]

set_option maxHeartbeats 2500000 in
/-- **#49 Proposition `uc8:forcing` (`DynStmtR5.uc8_forcing_statement'`, paper line 27774)**
chaining `uc8_pinned_of`, `uc8_E3frame_of_continuous`, `uc8_fast_of_continuous`,
`fimiv7_residues_statement'`, `fimiv7_P32_statement'`, `filteredprepv6_pinned_statement'`,
`burnDensity_xNorm_single`, `nonlinComm_x2_small`, `R_norms_in_sharpTube`, and the literal
Parts III–IV `Need.*` predicates. -/
theorem uc8_forcing_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hspec : fimiv7_spectral_statement' PF)
    (hres : ∀ C', fimiv7_residues_statement' PF C')
    (hP32 : fimiv7_P32_statement' PF ρ C χ)
    (hpin6 : filteredprepv6_pinned_statement' PF C)
    (hfive : Need.frozenallv4_five PF)
    (hkern : Need.frozenallv4_kernel PF)
    (hfk : ∀ C', Need.artificialv4_fullkernel PF C')
    (hfast : Need.fasttransferv4_contour PF)
    (hpair : Need.uc8_pairings_PF PF C)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows : Need.unstableparamv4_rows PF) :
    uc8_forcing_statement' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Np Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch₀, hCf₀, hcf₀, hNp₀_c0, hprof_C⟩ := hprof hν23le hν1
  obtain ⟨Kpin, _, hpin_K⟩ := uc8_pinned_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ (by linarith only [C.hH])
  obtain ⟨KE3, _, hE3_K⟩ := uc8_E3frame_of_continuous PF hspec hres hfive hkern hfk hfast
    hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ (by linarith only [C.hH])
  let C_pin : CutsData := enlargeCuts C Kpin
  let C_E3 : CutsData := enlargeCuts C KE3
  obtain ⟨Npin, βpin, _, hpin_all⟩ := hpin_K C_pin le_rfl (enlargeCuts_Kin_ge_star C Kpin)
  obtain ⟨NE3, βE3, _, hE3_all⟩ := hE3_K C_E3 le_rfl (enlargeCuts_Kin_ge_star C KE3)
  obtain ⟨C0, Nfast, βfast_u, hC0, _, hfast_u_all⟩ := uc8_fast_of_continuous PF C hfive hfast
    hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ hch₀ hCf₀ hcf₀
  obtain ⟨Nres, βres, _, hres_all⟩ := hres C
  obtain ⟨Nprof, βprof32, _, hP32_prof, _⟩ := hP32 hχ
  obtain ⟨Npin6, βpin6, _, hpin6_q⟩ := hpin6
  obtain ⟨Npin60, hpin6_0⟩ := hpin6_q 0
  obtain ⟨Nburn, βburn, _, hburn_all⟩ := burnDensity_xNorm_single (C := C) hν12 hν1 hρ hpν hχ
    M₀ Ng Nδ Nn Cstar S0 Ccap hCs hS0 hCc
  obtain ⟨βcomm, _, hcomm_all⟩ := nonlinComm_x2_small (C := C) hν12 hν1 hρ hpν hχ
    M₀ Ng Nδ Nn Cstar S0 Ccap H' hCs hS0 hCc (by linarith only [hH'])
  obtain ⟨βRn, _, hRn_all⟩ := R_norms_in_sharpTube PF C χ hν23 hν1 hρ hpν M₀ sp
  obtain ⟨βprofC, _, hprofC_all⟩ := hprof_C C
  obtain ⟨βprofCp, _, hprofCp_all⟩ := hprof_C C_pin
  obtain ⟨βprofCe, _, hprofCe_all⟩ := hprof_C C_E3
  obtain ⟨βrows, _, hrows_id, _, hrows_C, _⟩ := hrows hν23 hν1
  obtain ⟨Nrows, βrowsC, _, hrowsC_all⟩ := hrows_C C
  obtain ⟨Npair, βpair, _, hpair_all⟩ := hpair hν23 hν1
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23le hν1
  obtain ⟨Cy, βyh, hCy, _, hyh_all⟩ := yh_xNorm_le hν12 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βc, hcold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨_, _, _, βsp, _, hsp_all⟩ := chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  -- Smallness thresholds: `Ng * Δ ≤ 1/4`, `Δ ≤ 1`, `B ≤ P^2` (via `B ≤ cBhi * β^p ≤ P^2` since `p < 2`), `P^{-2} ≤ B⁻¹`
  have hρ0 : (0 : ℝ) < ρ := by positivity
  let cBhi : ℝ := ((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ)
  have hcBhi_pos : 0 < cBhi := by unfold cBhi; have := C.hKminus_pos; positivity
  have h2mp : 0 < 2 - pExp ρ := by
    have hνinv : ν⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    linarith only [hpν, hνinv]
  obtain ⟨β_B, hβ_B⟩ := eventually_poly_rpow_neg_le hν12 hν1 h2mp (inv_pos.mpr hcBhi_pos) (PosPoly.const 1 one_pos)
  obtain ⟨β_Δ, hβ_Δ⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) (by norm_num : (0 : ℝ) < 1 / 4)
    (PosPoly.mul (PosPoly.add Ng (PosPoly.const 1 one_pos)) M₀)
  let C_q : ℝ := (sp.Ps.coeff 0)⁻¹ + (sp.Pamp.coeff 0)⁻¹
  have hCq_pos : 0 < C_q := add_pos (inv_pos.mpr sp.Ps.pos_zero) (inv_pos.mpr sp.Pamp.pos_zero)
  -- Dominating polynomial `N` (absorbing `Np₀ ^ 2` for `frameVarpi_le_of_H1`!)
  -- Keep `B_dom, K_dom, Ktot` opaque so `B_dom ^ 5` never expands in `whnf`/`ring`!
  obtain ⟨B_dom, hB_dom_eq⟩ : ∃ B : ℝ, B = 1 + C0 + Cy + C_q + Nres.eval 1 + Nburn.eval 1 + Nprof.eval 1 +
      Npin6.eval 1 + Npin60.eval 1 + Npin.eval 1 + NE3.eval 1 + Nfast.eval 1 +
      Nrows.eval 1 + Npair.eval 1 + Ng.eval 1 := ⟨_, rfl⟩
  let D_dom : ℕ := 2 * (Nres.deg + Nburn.deg + Nprof.deg + Npin6.deg + Npin60.deg +
    Npin.deg + NE3.deg + Nfast.deg + Nrows.deg + Npair.deg + Ng.deg + 4)
  obtain ⟨K_dom, hK_dom_eq⟩ : ∃ K : ℝ, K = 200 * B_dom ^ 5 := ⟨_, rfl⟩
  have hB_dom_pos : 0 < B_dom := by
    have h1 := Nres.eval_pos zero_le_one; have h2 := Nburn.eval_pos zero_le_one
    have h3 := Nprof.eval_pos zero_le_one; have h4 := Npin6.eval_pos zero_le_one
    have h5 := Npin60.eval_pos zero_le_one; have h6 := Npin.eval_pos zero_le_one
    have h7 := NE3.eval_pos zero_le_one; have h8 := Nfast.eval_pos zero_le_one
    have h9 := Nrows.eval_pos zero_le_one; have h10 := Npair.eval_pos zero_le_one
    have h11 := Ng.eval_pos zero_le_one
    rw [hB_dom_eq]; positivity
  have hK_dom_pos : 0 < K_dom := by rw [hK_dom_eq]; positivity
  let Dtot : ℕ := D_dom + 2 * Np₀.deg
  obtain ⟨Ktot, hKtot_eq⟩ : ∃ K : ℝ, K = K_dom * (Np₀.eval 1) ^ 2 + K_dom := ⟨_, rfl⟩
  have hKtot_pos : 0 < Ktot := by rw [hKtot_eq]; have := Np₀.eval_pos zero_le_one; positivity
  let N : PosPoly := polyDom Ktot hKtot_pos Dtot
  let βstar : ℝ := max (max (max (max (max βmin βpin) (max βE3 βfast_u))
      (max (max βres βprof32) (max βpin6 βburn)))
    (max (max (max βcomm βRn) (max βprofC βprofCp))
      (max (max βprofCe βrows) (max βrowsC βpair))))
    (max (max (max (max βfive βfast) (max βyh βreg))
      (max (max βsc βst) (max βsp β_B)))
      (max β_Δ (max βc (Real.exp 10))))
  have hβstar_min : βmin ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _))))
  refine ⟨N, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs₀ hs₁ hβ₀ hNp_H1 hH1 hH2 hCut hH3 hST hβ => ?_⟩
  -- Monotonicity of `y.β` along `[s₀, s]` from `ChartGaugeH1On`
  have hβ_mono : MonotoneOn y.β (Icc s₀ s) := beta_monoOn_of_chartGaugeH1 hCtx hs₁ hH1
  have hβs_star : βstar ≤ y.β s := hβ₀.trans (hβ_mono ⟨le_rfl, hs₀⟩ ⟨hs₀, le_rfl⟩ hs₀)
  have hs_cc : s ∈ Icc s₀ s₁ := ⟨hs₀, hs₁⟩
  have hs_s : s ∈ Icc s₀ s := ⟨hs₀, le_rfl⟩
  -- Extract individual thresholds at `y.β s`
  have hbL := le_trans (le_max_left _ _) hβs_star
  have hbR := le_trans (le_max_right _ _) hβs_star
  have hβs_pin : βpin ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_E3 : βE3 ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_fu : βfast_u ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_res : βres ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_p32 : βprof32 ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_pin6 : βpin6 ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_burn : βburn ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbL
  have hβs_comm : βcomm ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_Rn : βRn ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_pC : βprofC ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_pCp : βprofCp ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_pCe : βprofCe ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_rows : βrows ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_rowsC : βrowsC ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_pair : βpair ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hbL
  have hβs_five : βfive ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_fast : βfast ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_yh : βyh ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_reg : βreg ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_sc : βsc ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_st : βst ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_sp : βsp ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_B : β_B ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hbR
  have hβs_Δ : β_Δ ≤ y.β s := le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hbR
  have hβs_c : βc ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hbR
  have hβs_e10 : Real.exp 10 ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hbR
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set e := ys.speedE ν ρ
  set μ := refMu ν β
  set ε := ys.eps ν ρ
  set B := ys.B ρ
  set Δ := deltaScale M₀ ρ a β
  set calS := ambientS P Δ
  set Δb := deltaFlat ρ P Δ
  set Ds := PF.coupled β hβ
  set Ss := PF.five β hβ
  set c := y.cVelOn ν (Icc s₀ s₁) s
  set hs_d := derivWithin y.h (Icc s₀ s₁) s
  set Ru := ys.remRu PF ρ χ F T hβ
  set Rv := ys.remRv PF ρ χ F T hβ
  set Wu := ys.filtWu PF ρ χ F T hβ
  set Wv := ys.filtWv PF ρ χ F T hβ
  set Vu := ys.cutVu ν ρ χ F
  set Vv := ys.cutVv ν ρ χ T
  have hreg_s := hreg_all β hβs_reg
  have hsc_s := hsc_all β hβs_sc
  have ha5 : 50000 ≤ a := hreg_s.1
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ P := hreg_s.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hP_div_sqP : P / √P = √P := by rw [div_eq_iff hsqP0.ne', Real.mul_self_sqrt hP0.le]
  have hsqP1 : 1 ≤ √P := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hP1
  have hsqP_le_P : √P ≤ P := by rw [Real.sqrt_le_left hP0.le]; nlinarith only [hP8]
  have hβpos : 0 < β := lt_trans zero_lt_one (hCtx.β_gt_one s hs_cc)
  have hβP : β ≤ P := hreg_s.2.2.1
  have hμ0 : 0 < μ := hreg_s.2.2.2.2.2.2.1
  have hμ1 : μ ≤ a / 4 := hreg_s.2.2.2.2.2.2.2.1
  have hlogP10 : 10 ≤ Real.log P := by
    have h1 : 10 ≤ Real.log β := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβs_e10
    have h2 : Real.log β ≤ Real.log P := Real.log_le_log hβpos hreg_s.2.2.1
    linarith only [h1, h2]
  have hΔpos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hcalS_pos : 0 < calS := by unfold calS ambientS; positivity
  -- Chart gauge, speed bounds, `Δ ≤ 1/4`, `|h| ≤ 1/4`, `ε ≤ e + 2 μ`, `B ≤ P^2`
  have hH1_s := hH1 s hs_s
  have he_nn : 0 ≤ e := hH1_s.2.2.1
  have hbhc : |ys.b| + |y.h s| + |c| ≤ Ng.eval a * Δ := hH1_s.2.2.2.2
  have hb_bd : |ys.b| ≤ Ng.eval a * Δ := by linarith only [hbhc, abs_nonneg (y.h s), abs_nonneg c]
  have hc_bd : |c| ≤ Ng.eval a * Δ := by linarith only [hbhc, abs_nonneg ys.b, abs_nonneg (y.h s)]
  have hhs_bd : |hs_d| ≤ (2 * a + 1) * Ng.eval a * Δ := by
    have heq : hs_d = 2 * a * ys.b - c := by
      unfold c ChartTraj.cVelOn hs_d
      have ha_eq : a = refA ν (y.β s) := rfl
      rw [ha_eq]; ring
    rw [heq]
    calc |2 * a * ys.b - c| ≤ |2 * a * ys.b| + |c| := abs_sub _ _
      _ = 2 * a * |ys.b| + |c| := by rw [abs_mul, abs_of_pos (show 0 < 2 * a by positivity)]
      _ ≤ 2 * a * (Ng.eval a * Δ) + Ng.eval a * Δ := add_le_add (mul_le_mul_of_nonneg_left hb_bd (by positivity)) hc_bd
      _ = (2 * a + 1) * Ng.eval a * Δ := by ring
  have hNgΔ : (Ng.eval a + 1) * Δ ≤ 1 / 4 := by
    have h1 := hβ_Δ β hβs_Δ
    rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, mul_assoc] at h1
    have hrp : β ^ (-(pExp ρ - 1)) = β ^ (1 - pExp ρ) := by congr 1; ring
    rw [hrp] at h1
    exact h1
  have hΔ_le1 : Δ ≤ 1 := by
    have h1 : Δ ≤ (Ng.eval a + 1) * Δ := le_mul_of_one_le_left hΔpos.le (by linarith only [Ng.eval_nonneg ha0.le])
    linarith only [h1, hNgΔ]
  have hh_le1 : |y.h s| ≤ 1 := by
    have h1 : |y.h s| ≤ Ng.eval a * Δ := by linarith only [hbhc, abs_nonneg ys.b, abs_nonneg c]
    have h2 : Ng.eval a * Δ ≤ (Ng.eval a + 1) * Δ := mul_le_mul_of_nonneg_right (by linarith only []) hΔpos.le
    linarith only [h1, h2, hNgΔ]
  have hsp_s := hsp_all y (Icc s₀ s₁) s₀ s hH1 s hs_s hβs_sp
  have hBpos : 0 < B := lt_of_lt_of_le (by
    have hKm : 0 < C.Kminus := C.hKminus_pos
    have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
    exact Real.rpow_pos_of_pos (div_pos hβpos (mul_pos hρ0 hKp)) _) hsp_s.2.2.2.1
  have hε_nn : 0 ≤ ε := by
    unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ0.le)
  have hε_le : ε ≤ 2 * (e + μ) := by
    have hA2 : ys.A ≤ 2 := hsp_s.2.2.1
    change e + ys.A * μ ≤ 2 * (e + μ)
    nlinarith only [hA2, he_nn, hμ0]
  have hB_le_P2 : B ≤ P ^ 2 := by
    have hBhi : B ≤ cBhi * β ^ pExp ρ := by
      have h1 := hsp_s.2.2.2.2.1
      refine h1.trans (le_of_eq ?_)
      rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by have := C.hKminus_pos; positivity),
        Real.inv_rpow (by have := C.hKminus_pos; positivity), ← Real.rpow_neg (by have := C.hKminus_pos; positivity),
        mul_comm]
    have h2 := hβ_B β hβs_B
    rw [PosPoly.eval_const, one_mul] at h2
    have h3 : cBhi * β ^ pExp ρ ≤ β ^ (2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hβpos.le 2)
      rw [← Real.rpow_add hβpos, show -(2 - pExp ρ) + 2 = pExp ρ by ring] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul hcBhi_pos.le
      have hcancel : cBhi * (cBhi⁻¹ * β ^ (2 : ℝ)) = β ^ (2 : ℝ) := by field_simp [hcBhi_pos.ne']
      linarith only [hmul2, hcancel]
    have hβ2_P2 : β ^ (2 : ℝ) ≤ P ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hβpos.le hβP 2
    exact hBhi.trans (h3.trans hβ2_P2)
  have hP2_le_Binv : P ^ (-2 : ℝ) ≤ B⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast]
    exact inv_anti₀ hBpos hB_le_P2
  -- SharpTube bounds at `s`, `sp.frakC a ≥ 1`, `C_q` bounds on `|q_s|, |q_amp|`
  have hst_s := hST s hs_s hβ
  dsimp only [ChartState.a, ChartState.P, ChartState.mu, ChartTraj.state] at hst_s
  have hT3_s : ∀ x ≥ 0, |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 :=
    hst_s.2.2.2.1
  have hfrakC1 : 1 ≤ sp.frakC a := one_le_frakC sp ha0.le
  have hCD_le : sp.CD.eval a ≤ sp.frakC a := by
    unfold SharpTubeParams.frakC
    have h1 := sp.CP.eval_nonneg ha0.le; have h2 := sp.CG.eval_nonneg ha0.le
    have h3 := sp.K1.eval_nonneg ha0.le; have h4 := sp.Xstar.eval_nonneg ha0.le
    have h5 := sp.CD.eval_nonneg ha0.le; have h6 := sp.CZ.eval_nonneg ha0.le
    have h7 := sp.K.eval_nonneg ha0.le
    nlinarith only [h1, h2, h3, h4, h5, h6, h7]
  have hCP_le : sp.CP.eval a ≤ sp.frakC a := by
    unfold SharpTubeParams.frakC
    have h2 := sp.CG.eval_nonneg ha0.le; have h3 := sp.K1.eval_nonneg ha0.le
    have h4 := sp.Xstar.eval_nonneg ha0.le; have h5 : 0 ≤ (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2 := sq_nonneg _
    linarith only [h2, h3, h4, h5]
  have hK_le : sp.K.eval a ≤ sp.frakC a := by
    unfold SharpTubeParams.frakC
    have h1 := sp.CP.eval_nonneg ha0.le; have h2 := sp.CG.eval_nonneg ha0.le
    have h3 := sp.K1.eval_nonneg ha0.le; have h4 := sp.Xstar.eval_nonneg ha0.le
    have h5 := sp.CD.eval_nonneg ha0.le; have h6 := sp.CZ.eval_nonneg ha0.le
    have h7 := sp.K.eval_nonneg ha0.le
    nlinarith only [h1, h2, h3, h4, h5, h6, h7]
  have hXstar_le : sp.Xstar.eval a ≤ sp.frakC a := Xstar_le_frakC sp ha0.le
  have hq_bd : |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ C_q * P * Δ := by
    have hqw : |ys.modeQ PF ρ χ F T hβ .weak| ≤ (sp.Ps.coeff 0)⁻¹ * P * Δ := by
      refine hst_s.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0.le) hΔpos.le)
      unfold PosPoly.recip
      apply inv_anti₀ sp.Ps.pos_zero
      unfold PosPoly.eval
      have h0 : 0 ∈ Finset.range (sp.Ps.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Ps.coeff k * a ^ k)
        (fun k _ => mul_nonneg (sp.Ps.nonneg k) (pow_nonneg ha0.le k)) h0
    have hqa : |ys.modeQ PF ρ χ F T hβ .amp| ≤ (sp.Pamp.coeff 0)⁻¹ * P * Δ := by
      refine hst_s.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0.le) hΔpos.le)
      unfold PosPoly.recip
      apply inv_anti₀ sp.Pamp.pos_zero
      unfold PosPoly.eval
      have h0 : 0 ∈ Finset.range (sp.Pamp.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Pamp.coeff k * a ^ k)
        (fun k _ => mul_nonneg (sp.Pamp.nonneg k) (pow_nonneg ha0.le k)) h0
    unfold C_q; linarith only [hqw, hqa]
  have hcalS_le : calS ≤ 2 * P * Δ := by
    unfold calS ambientS
    have h1 : Δ ≤ P * Δ := le_mul_of_one_le_left hΔpos.le hP1
    have h2 : P * Δ ^ 2 ≤ P * Δ := by
      have := mul_le_mul_of_nonneg_left hΔ_le1 hΔpos.le
      rw [mul_one, ← sq] at this
      exact mul_le_mul_of_nonneg_left this hP0.le
    linarith only [h1, h2]
  -- Gather static/single-time analytic results at `s`
  have hSP := hst β hβs_st ν ⟨hν12, hν1.le⟩
  obtain ⟨hZu_c1, hZv_c1, hdVu_meas, hdVv_meas, hVu_m, hVv_m, hdVu_m, hdVv_m, hdiffU_m, hdiffV_m⟩ :=
    cut_fields_c1_memLp (C := C) hν0 hχ hCtx hF₀ hT₀ hs_cc hSP ha0
  have hH1_single : ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s s :=
    fun t ht => hH1 t (by have heq : t = s := le_antisymm ht.2 ht.1; rwa [heq])
  have hH2_single : RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s s :=
    fun t ht => hH2 t (by have heq : t = s := le_antisymm ht.2 ht.1; rwa [heq])
  obtain ⟨hburn_meas, hburn_m, hburn_xN, _⟩ :=
    hburn_all F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs_cc hβs_burn hH1_single hH2_single
  obtain ⟨hcommU_meas, hcommV_meas, hcommU_m, hcommV_m, hcomm_x2⟩ :=
    hcomm_all F₀ T₀ F T τmax y s₀ s s₁ hCtx hs_cc hβs_comm hH1_single hH2_single
  obtain ⟨hNexpU_m, hNexpV_m, hNexp_eq⟩ := toLpOU_nonlinExp_eq_burnSource (D := Ds) (y := ys) rfl hburn_m
  obtain ⟨hyh_meas, hyh_pt, hyh_m, hyh_xN⟩ := hyh_all β hβs_yh (y.h s) hh_le1
  have hpair_s := hpair_all β hβ hβs_pair
  have hprof_m := hpair_s.2.2.2.2.2
  have hrowsC_s := hrowsC_all β hβ hβs_rowsC
  have hprofC_s := hprofC_all β hβ hβs_pC
  have hprofCp_s := hprofCp_all β hβ hβs_pCp
  have hprofCe_s := hprofCe_all β hβ hβs_pCe
  have hfive_s := hfive_all β hβ hβs_five
  have hfast_s := hfast_all β hβ hβs_fast
  have hres_s := hres_all β hβ hβs_res
  have hP32_s := hP32_prof β hβs_p32 (y.h s) hh_le1
  have hpin6_s := hpin6_0 β hβ hβs_pin6
  have hfu_s := hfast_u_all β hβ hβs_fu hprofC_s.1 hprofC_s.2.1
  have hpsi_f_C0 : ‖Ss.psi .fast‖ ≤ C0 := hfu_s.1
  -- `MemLp` of `cutResU'`, `cutResV'`, `Ru`, `Rv`, `Wu`, `Wv`, and `IsPrepFinite` for `cutRes'`, `DW`, `Wu`, `P32`
  have hadd_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun hf hg => by
    convert hf.add hg using 1; ext x; simp [Pi.add_apply]
  have hsub_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun hf hg => by
    convert hf.sub hg using 1; ext x; simp [Pi.sub_apply]
  have hsmul_m : ∀ (r : ℝ) {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((r * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun r _ hf => by
    simpa only [Complex.ofReal_mul] using hf.const_mul (r : ℂ)
  have h0_m : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a)).ae_eq (Eventually.of_forall fun _ => by simp)
  have hmul1χ : ∀ f : ℝ → ℝ, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f hf => by
    have hc1χ : Continuous (fun x => (1 - χ (ys.lam ρ * x) : ℝ)) :=
      continuous_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id))
    have hmeas : AEStronglyMeasurable (fun x => (((1 - χ (ys.lam ρ * x)) * f x : ℝ) : ℂ)) (ouMeasure a) :=
      ((Complex.continuous_ofReal.comp hc1χ).measurable.aestronglyMeasurable).mul
        hf.aestronglyMeasurable |>.congr (Eventually.of_forall fun x => by simp [Complex.ofReal_mul])
    refine hf.mono hmeas (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hχb := hχ.2.2.1 (ys.lam ρ * x)
    have h1χ : |1 - χ (ys.lam ρ * x)| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hχb.2])]; linarith only [hχb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h1χ
  have hcutResU_m : MemLp (fun x => (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure a) := by
    have heq : y.cutResU' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
        (((-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          nonlinCommU ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x)) -
          (1 - χ (ys.lam ρ * x)) * (2 * μ * ys.b * refF0U ν β x) -
          (1 - χ (ys.lam ρ * x)) * (e * (refF0U ν β x - refSdotU ν β x)) := by
      funext x; unfold ChartTraj.cutResU' nonlinCommU; dsimp only [ys, c, e, μ, β, ChartState.mu]
      have hβ_eq : (y.state s).β = y.β s := rfl
      rw [hβ_eq]; ring
    rw [heq]
    exact hsub_m (hsub_m (hsub_m (hadd_m hdiffU_m hcommU_m) (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.1)))
      (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.2.2.1))) (hmul1χ _ (hsmul_m _ hprof_m.1))
  have hcutResV_m : MemLp (fun x => (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure a) := by
    have heq : y.cutResV' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
        (((-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) +
          nonlinCommV ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x)) -
          (1 - χ (ys.lam ρ * x)) * (ε * ys.yh ν x) -
          (1 - χ (ys.lam ρ * x)) * (e * (-(refSdotV ν β x))) := by
      funext x; unfold ChartTraj.cutResV' nonlinCommV; dsimp only [ys, c, e, ε, β]
      have hβ_eq : (y.state s).β = y.β s := rfl
      rw [hβ_eq]; ring
    rw [heq]
    exact hsub_m (hsub_m (hsub_m (hadd_m hdiffV_m hcommV_m) (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.2.1)))
      (hmul1χ _ (hsmul_m _ hyh_m))) (hmul1χ _ (hsmul_m _ hprof_m.2.1))
  have hphi_w := phi_memLp_of_five Ss .weak
  have hphi_a := phi_memLp_of_five Ss .amp
  have hRu_m : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure a) := by
    have heq : Ru = fun x => ((Vu x + ys.b * refFaU ν β x) -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x := by
      funext x; change (Vu x + ys.b * refFaU ν β x -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x) = _; ring
    rw [heq]
    exact hsub_m (hsub_m (hadd_m hVu_m (hsmul_m _ hprof_m.2.2.2.2.1)) (hsmul_m _ hphi_w.1)) (hsmul_m _ hphi_a.1)
  have hRv_m : MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure a) := by
    have heq : Rv = fun x => ((Vv x + ys.b * refFaV ν β x) -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x := by
      funext x; change (Vv x + ys.b * refFaV ν β x -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x) = _; ring
    rw [heq]
    exact hsub_m (hsub_m (hadd_m hVv_m (hsmul_m _ hprof_m.2.2.2.2.2.1)) (hsmul_m _ hphi_w.2)) (hsmul_m _ hphi_a.2)
  have hWu_m : MemLp (fun x => (Wu x : ℂ)) 2 (ouMeasure a) :=
    hsub_m hRu_m (hsmul_m _ hprof_m.2.2.2.2.1)
  have hWv_m : MemLp (fun x => (Wv x : ℂ)) 2 (ouMeasure a) :=
    hsub_m hRv_m (hsmul_m _ hprof_m.2.2.2.2.2.1)
  -- `Ru, Rv` are `Continuous`, `PolyGrowth`, and satisfy `Ss.projCentral RX = 0`
  have hVu_c : Continuous Vu := (hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul hZu_c1.continuous
  have hVv_c : Continuous Vv := (hχ.1.continuous.comp (continuous_const.mul continuous_id)).mul hZv_c1.continuous
  have hFaU_sm := hfast_s.2.2.1.2.1
  have hFaV_sm := hfast_s.2.2.1.2.2.1
  have hF0_sm := hfast_s.2.2.1.2.2.2.1
  have hφw_sm := (hrowsC_s.1 .weak (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφwV_sm := (hrowsC_s.1 .weak (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφa_sm := (hrowsC_s.1 .amp (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφaV_sm := (hrowsC_s.1 .amp (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRu_c : Continuous Ru :=
    ((hVu_c.add (continuous_const.mul hFaU_sm.continuous)).sub (continuous_const.mul hφw_sm.continuous)).sub
      (continuous_const.mul hφa_sm.continuous)
  have hRv_c : Continuous Rv :=
    ((hVv_c.add (continuous_const.mul hFaV_sm.continuous)).sub (continuous_const.mul hφwV_sm.continuous)).sub
      (continuous_const.mul hφaV_sm.continuous)
  have hWu_c : Continuous Wu := hRu_c.sub (continuous_const.mul hFaU_sm.continuous)
  have hT3_R : ∀ x ≥ 0, |Ru x| + |Rv x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 := fun x hx => by
    have h := hT3_s x hx; linarith only [h, abs_nonneg (Wu x), abs_nonneg (Wv x)]
  have pRu : PolyGrowth Ru := ⟨sp.CP.eval a * P * Δ, 2, fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hT3_R x hx)⟩
  have pRv : PolyGrowth Rv := ⟨sp.CP.eval a * P * Δ, 2, fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hT3_R x hx)⟩
  have hR_cent : Ss.projCentral
      (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ))) = 0 := by
    have hUu_m : MemLp (fun x => (ys.augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν β)) :=
      hadd_m hVu_m (hsmul_m _ hprof_m.2.2.2.2.1)
    have hUv_m : MemLp (fun x => (ys.augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (refA ν β)) :=
      hadd_m hVv_m (hsmul_m _ hprof_m.2.2.2.2.2.1)
    have hpw_m1 : MemLp (fun x => (Ss.phiU .weak x : ℂ)) 2 (ouMeasure (refA ν β)) := hphi_w.1
    have hpw_m2 : MemLp (fun x => (Ss.phiV .weak x : ℂ)) 2 (ouMeasure (refA ν β)) := hphi_w.2
    have hpa_m1 : MemLp (fun x => (Ss.phiU .amp x : ℂ)) 2 (ouMeasure (refA ν β)) := hphi_a.1
    have hpa_m2 : MemLp (fun x => (Ss.phiV .amp x : ℂ)) 2 (ouMeasure (refA ν β)) := hphi_a.2
    set UX : H2Space (refA ν β) := (R10.toLpOU (refA ν β) (fun x => (ys.augUu ν ρ χ F x : ℂ)),
      R10.toLpOU (refA ν β) (fun x => (ys.augUv ν ρ χ T x : ℂ)))
    have hpw_eq := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi .weak).2) (Ss.hphi_real .weak)).symm
    have hpa_eq := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi .amp).2) (Ss.hphi_real .amp)).symm
    have hRX_eq : (R10.toLpOU (refA ν β) (fun x => (Ru x : ℂ)), R10.toLpOU (refA ν β) (fun x => (Rv x : ℂ))) =
        UX - ((ys.modeQ PF ρ χ F T hβ .weak : ℝ) : ℂ) • (Ss.phi .weak : H2Space (refA ν β)) -
          ((ys.modeQ PF ρ χ F T hβ .amp : ℝ) : ℂ) • (Ss.phi .amp : H2Space (refA ν β)) := by
      set qw := ys.modeQ PF ρ χ F T hβ .weak
      set qa := ys.modeQ PF ρ χ F T hβ .amp
      have hu : Ru = fun x => (ys.augUu ν ρ χ F x - qw * Ss.phiU .weak x) - qa * Ss.phiU .amp x := rfl
      have hv : Rv = fun x => (ys.augUv ν ρ χ T x - qw * Ss.phiV .weak x) - qa * Ss.phiV .amp x := rfl
      have hm_w1 : MemLp (fun x => (((qw * Ss.phiU .weak x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) := hsmul_m qw hpw_m1
      have hm_w2 : MemLp (fun x => (((qw * Ss.phiV .weak x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) := hsmul_m qw hpw_m2
      have hm_a1 : MemLp (fun x => (((qa * Ss.phiU .amp x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) := hsmul_m qa hpa_m1
      have hm_a2 : MemLp (fun x => (((qa * Ss.phiV .amp x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) := hsmul_m qa hpa_m2
      have hm_s1 : MemLp (fun x => (((ys.augUu ν ρ χ F x - qw * Ss.phiU .weak x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) :=
        hsub_m hUu_m hm_w1
      have hm_s2 : MemLp (fun x => (((ys.augUv ν ρ χ T x - qw * Ss.phiV .weak x : ℝ)) : ℂ)) 2 (ouMeasure (refA ν β)) :=
        hsub_m hUv_m hm_w2
      rw [hu, hv]; dsimp only
      rw [toLpOU_sub hm_s1 hm_a1, toLpOU_sub hm_s2 hm_a2,
        toLpOU_sub hUu_m hm_w1, toLpOU_sub hUv_m hm_w2,
        toLpOU_smul qw hpw_m1, toLpOU_smul qw hpw_m2,
        toLpOU_smul qa hpa_m1, toLpOU_smul qa hpa_m2]
      rw [← hpw_eq, ← hpa_eq]; rfl
    have hψ_re : ∀ i ∈ centralModes, Ss.psi i UX = ((ys.modeQ PF ρ χ F T hβ i : ℝ) : ℂ) := fun i hi =>
      Complex.ext rfl ((hrows_id β hβ hβs_rows).2 i hi (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T))
    change Ss.projCentral (R10.toLpOU (refA ν β) (fun x => (Ru x : ℂ)), R10.toLpOU (refA ν β) (fun x => (Rv x : ℂ))) = 0
    rw [hRX_eq]
    unfold FiveModeData.projCentral
    rw [Ss.hcentral_split]
    simp only [add_apply, Ss.hpsi_riesz, map_sub, map_smul,
      hψ_re .weak (by simp [centralModes]), hψ_re .amp (by simp [centralModes]),
      Ss.hbiorth, ↓reduceIte, show ModeIdx.weak ≠ ModeIdx.amp by decide,
      show ModeIdx.amp ≠ ModeIdx.weak by decide]
    module
  -- Obtain `(uc8:Rnorms)` at `s`
  obtain ⟨hR_fin, hR_wx2, hR_prep_div⟩ := hRn_all F T y (Icc s₀ s₁) s₀ s s hs_s hβs_Rn hST hβ hRu_c hRv_c
  dsimp only [ChartState.a, ChartState.P, ChartTraj.state] at hR_fin hR_wx2 hR_prep_div
  -- Gauge-exact decomposition `V = W + q_s χ_s + q_amp χ_amp` and `D V = D W + q_s D χ_s + q_amp D χ_amp`
  have hgauge : ys.b - y.k s = Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
      Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp := by
    have hG := hH3.2.1 s hs_s hβ
    change ys.b - y.k s - (Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
      Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp) = 0 at hG
    linarith only [hG]
  have hVu_dec : Vu = fun x => (Wu x + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak x) +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp x := by
    funext x
    change Vu x = ((ys.cutVu ν ρ χ F x + ys.b * refFaU ν β x -
      ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x - ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x -
      y.k s * refFaU ν β x) + ys.modeQ PF ρ χ F T hβ .weak * (Ss.phiU .weak x - Ss.pinCoeff .weak * refFaU ν β x)) +
      ys.modeQ PF ρ χ F T hβ .amp * (Ss.phiU .amp x - Ss.pinCoeff .amp * refFaU ν β x)
    linear_combination -(refFaU ν β x) * hgauge
  have hVv_dec : Vv = fun x => (Wv x + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak x) +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp x := by
    funext x
    change Vv x = ((ys.cutVv ν ρ χ T x + ys.b * refFaV ν β x -
      ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x - ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x -
      y.k s * refFaV ν β x) + ys.modeQ PF ρ χ F T hβ .weak * (Ss.phiV .weak x - Ss.pinCoeff .weak * refFaV ν β x)) +
      ys.modeQ PF ρ χ F T hβ .amp * (Ss.phiV .amp x - Ss.pinCoeff .amp * refFaV ν β x)
    linear_combination -(refFaV ν β x) * hgauge
  have hchi_diff : ∀ i ∈ centralModes, Differentiable ℝ (Ss.chiU i) ∧ Differentiable ℝ (Ss.chiV i) := fun i hi => by
    have hsm := (hrowsC_s.1 i hi).2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨(hsm.1.differentiable (by norm_num)).sub (differentiable_const _ |>.mul (hFaU_sm.differentiable (by norm_num))),
      (hsm.2.1.differentiable (by norm_num)).sub (differentiable_const _ |>.mul (hFaV_sm.differentiable (by norm_num)))⟩
  have hVu_diff : Differentiable ℝ Vu := ((hχ.1.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id) |>.mul hZu_c1).differentiable (by norm_num)
  have hVv_diff : Differentiable ℝ Vv := ((hχ.1.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id) |>.mul hZv_c1).differentiable (by norm_num)
  have hWu_diff : Differentiable ℝ Wu := by
    have heq : Wu = fun x => (Vu x - ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp x := by funext x; rw [hVu_dec]; ring
    rw [heq]
    exact (hVu_diff.sub ((differentiable_const _).mul (hchi_diff .weak (by simp [centralModes])).1)).sub
      ((differentiable_const _).mul (hchi_diff .amp (by simp [centralModes])).1)
  have hWv_diff : Differentiable ℝ Wv := by
    have heq : Wv = fun x => (Vv x - ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp x := by funext x; rw [hVv_dec]; ring
    rw [heq]
    exact (hVv_diff.sub ((differentiable_const _).mul (hchi_diff .weak (by simp [centralModes])).2)).sub
      ((differentiable_const _).mul (hchi_diff .amp (by simp [centralModes])).2)
  have hdVu_dec : dilOp Vu = fun x => (dilOp Wu x + ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiU .weak) x) +
      ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiU .amp) x := by
    funext x; unfold dilOp
    have hd1 : HasDerivAt (fun z => (Wu z + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak z) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp z)
        ((deriv Wu x + ys.modeQ PF ρ χ F T hβ .weak * deriv (Ss.chiU .weak) x) +
          ys.modeQ PF ρ χ F T hβ .amp * deriv (Ss.chiU .amp) x) x :=
      ((hWu_diff x).hasDerivAt.add (((hchi_diff .weak (by simp [centralModes])).1 x).hasDerivAt.const_mul _)).add
        (((hchi_diff .amp (by simp [centralModes])).1 x).hasDerivAt.const_mul _)
    rw [hVu_dec, hd1.deriv]; ring
  have hdVv_dec : dilOp Vv = fun x => (dilOp Wv x + ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiV .weak) x) +
      ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiV .amp) x := by
    funext x; unfold dilOp
    have hd1 : HasDerivAt (fun z => (Wv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak z) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp z)
        ((deriv Wv x + ys.modeQ PF ρ χ F T hβ .weak * deriv (Ss.chiV .weak) x) +
          ys.modeQ PF ρ χ F T hβ .amp * deriv (Ss.chiV .amp) x) x :=
      ((hWv_diff x).hasDerivAt.add (((hchi_diff .weak (by simp [centralModes])).2 x).hasDerivAt.const_mul _)).add
        (((hchi_diff .amp (by simp [centralModes])).2 x).hasDerivAt.const_mul _)
    rw [hVv_dec, hd1.deriv]; ring
  -- Useful `cutPoint` nonnegativity facts
  have hcutKin0 : 0 ≤ cutPoint C.Kin P := by
    unfold cutPoint
    have hKin0 : 0 ≤ C.Kin := by linarith only [C.hH, C.hKin_gt_prof]
    have hc0 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
    have h1 : -(P / 2) ≤ C.Kin * Real.log P - innerC0 := by
      have hc0_le : innerC0 ≤ |innerC0| := le_abs_self innerC0
      have hKlog : 0 ≤ C.Kin * Real.log P := by positivity
      linarith only [hc0_le, hKlog, hc0, hP8]
    have h2 : -(1 / 2 : ℝ) ≤ (C.Kin * Real.log P - innerC0) / P := (le_div_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hcutKout0 : 0 ≤ cutPoint C.Kout P := hcutKin0.trans (cutPoint_mono hP1 C.Kin_le_Kout)
  -- Helper: `|Ss.psiFn j gu gv| ≤ Nres.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv` for `j ∈ frameModes`
  have hframe_prep : ∀ j ∈ frameModes, ∀ (gu gv : ℝ → ℝ),
      Measurable gu → Measurable gv →
      MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) →
      |Ss.psiFn j gu gv| ≤ Nres.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv := fun j hj gu gv hmu hmv hlu hlv => by
    set g : H2Space a := (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))
    have hbd := (hres_s g gu gv 0 hmu hmv (R10.toLpOU_coeFn_of_memLp hlu) (R10.toLpOU_coeFn_of_memLp hlv)).1 j hj
    have hobs1 : 1 ≤ R10.y0Norm Ds.ha Ds.prof P C.M (Ss.chiX2 j) + |Ss.pinCoeff j| + |Ss.eig j * Ss.kMode j| := by
      have hy0 : 0 ≤ R10.y0Norm Ds.ha Ds.prof P C.M (Ss.chiX2 j) := R10.y0Norm_nonneg Ds.ha Ds.prof P C.M _
      rw [pinCoeff_frame_eq_one Ss hj, abs_one]
      linarith only [hy0, abs_nonneg (Ss.eig j * Ss.kMode j)]
    have hle : ‖Ss.psi j g‖ ≤ Nres.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv :=
      (le_mul_of_one_le_right (norm_nonneg _) hobs1).trans hbd.2.2.1
    exact (Complex.abs_re_le_norm _).trans hle
  -- `MemLp` of `D χ_i`, `D W`, `χ_i`
  have hDchi_m : ∀ i ∈ centralModes,
      MemLp (fun x => (dilOp (Ss.chiU i) x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (dilOp (Ss.chiV i) x : ℂ)) 2 (ouMeasure a) ∧
      IsPrepFinite P C.Jsp C.Kin (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) := fun i hi => by
    have hp := hpin6_s i hi
    have hm := (hrowsC_s.1 i hi).2.2.2.2.2.2.2.2.2.2
    have hpt := hp.2.2.1
    refine ⟨memLp_of_poly_bound ha0 (Npin6.eval_nonneg ha0.le) hm.1
        (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hpt x hx)),
      memLp_of_poly_bound ha0 (Npin6.eval_nonneg ha0.le) hm.2.1
        (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hpt x hx)),
      isPrepFinite_of_poly4 (M := Npin6.eval a) C.hJsp hcutKin0 (Npin6.eval_nonneg ha0.le)
        (fun x hx => (hpt x hx).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (3 : ℕ) ≤ 4)) (Npin6.eval_nonneg ha0.le)))⟩
  have hDWu_m : MemLp (fun x => (dilOp Wu x : ℂ)) 2 (ouMeasure a) := by
    have heq : dilOp Wu = fun x => (dilOp Vu x - ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiU .weak) x) -
        ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiU .amp) x := by funext x; rw [hdVu_dec]; ring
    rw [heq]
    exact hsub_m (hsub_m hdVu_m (hsmul_m _ (hDchi_m .weak (by simp [centralModes])).1))
      (hsmul_m _ (hDchi_m .amp (by simp [centralModes])).1)
  have hDWv_m : MemLp (fun x => (dilOp Wv x : ℂ)) 2 (ouMeasure a) := by
    have heq : dilOp Wv = fun x => (dilOp Vv x - ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiV .weak) x) -
        ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiV .amp) x := by funext x; rw [hdVv_dec]; ring
    rw [heq]
    exact hsub_m (hsub_m hdVv_m (hsmul_m _ (hDchi_m .weak (by simp [centralModes])).2.1))
      (hsmul_m _ (hDchi_m .amp (by simp [centralModes])).2.1)
  have hDW_meas : Measurable (dilOp Wu) ∧ Measurable (dilOp Wv) := by
    have hequ : dilOp Wu = fun x => (dilOp Vu x - ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiU .weak) x) -
        ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiU .amp) x := by funext x; rw [hdVu_dec]; ring
    have heqv : dilOp Wv = fun x => (dilOp Vv x - ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiV .weak) x) -
        ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiV .amp) x := by funext x; rw [hdVv_dec]; ring
    have hmw := (hrowsC_s.1 .weak (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2
    have hma := (hrowsC_s.1 .amp (by simp [centralModes])).2.2.2.2.2.2.2.2.2.2
    rw [hequ, heqv]
    exact ⟨(hdVu_meas.sub (measurable_const.mul hmw.1)).sub (measurable_const.mul hma.1),
      (hdVv_meas.sub (measurable_const.mul hmw.2.1)).sub (measurable_const.mul hma.2.1)⟩
  have hDW_fin : IsPrepFinite P C.Jsp C.Kin (dilOp Wu) (dilOp Wv) :=
    isPrepFinite_of_poly4 (M := sp.CD.eval a * P * Δ) C.hJsp hcutKin0 (by have := sp.CD.eval_nonneg ha0.le; positivity) hst_s.2.1
  have hDW_prep : prepFnNorm a P C.H C.Jsp C.Kin (dilOp Wu) (dilOp Wv) ≤ sp.CD.eval a * P * Δ := by
    have hsc_pos : 0 < P * Δ := mul_pos hP0 hΔpos
    have h1 := hst_s.1
    have hequ : dilOp Wu = fun x => (P * Δ) * (dilOp Wu x / (P * Δ)) := by
      funext x; field_simp [hsc_pos.ne']
    have heqv : dilOp Wv = fun x => (P * Δ) * (dilOp Wv x / (P * Δ)) := by
      funext x; field_simp [hsc_pos.ne']
    rw [hequ, heqv, prepFnNorm_smul_real hP0 hcutKin0 (P * Δ), abs_of_pos hsc_pos]
    exact (mul_le_mul_of_nonneg_left h1 hsc_pos.le).trans_eq (by ring)
  have hchiU_m : ∀ i ∈ centralModes, MemLp (fun x => (Ss.chiU i x : ℂ)) 2 (ouMeasure a) := fun i hi => by
    have heq : Ss.chiU i = fun x => Ss.phiU i x - Ss.pinCoeff i * refFaU ν β x := rfl
    rw [heq]
    exact hsub_m (phi_memLp_of_five Ss i).1 (hsmul_m _ hprof_m.2.2.2.2.1)
  -- `prepFnNorm` bound on `(Wu, 0)` and `x2Norm` bound on `(Wu, 0)`
  have hWu_x2 : x2Norm a Wu (fun _ => 0) ≤ (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * P * Δ := by
    have h1 : x2Norm a Wu (fun _ => 0) ≤ x2Norm a Wu Wv := by
      unfold x2Norm; apply Real.sqrt_le_sqrt
      refine setIntegral_mono_on (integrableOn_sq_of_memLp hWu_m |>.congr_fun (fun x _ => by ring) measurableSet_Ioi)
        ((integrableOn_sq_of_memLp hWu_m).add (integrableOn_sq_of_memLp hWv_m) |>.congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi)
        measurableSet_Ioi fun x _ => by nlinarith only [sq_nonneg (Wv x), (gw_pos a x).le]
    have h2 : x2Norm a Wu Wv ≤ x2Norm a Ru Rv + |y.k s| * x2Norm a (refFaU ν β) (refFaV ν β) := by
      have hequ : Wu = fun x => Ru x + (-(y.k s)) * refFaU ν β x := by
        funext x; change Ru x - y.k s * refFaU ν β x = _; ring
      have heqv : Wv = fun x => Rv x + (-(y.k s)) * refFaV ν β x := by
        funext x; change Rv x - y.k s * refFaV ν β x = _; ring
      rw [hequ, heqv]
      have hi1 : IntegrableOn (fun x => (Ru x ^ 2 + Rv x ^ 2) * gw a x) (Ioi 0) :=
        ((integrableOn_sq_of_memLp hRu_m).add (integrableOn_sq_of_memLp hRv_m)).congr_fun
          (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      have hi2 : IntegrableOn (fun x => (((-(y.k s)) * refFaU ν β x) ^ 2 + ((-(y.k s)) * refFaV ν β x) ^ 2) * gw a x) (Ioi 0) :=
        ((integrableOn_sq_of_memLp (hsmul_m (-(y.k s)) hprof_m.2.2.2.2.1)).add
          (integrableOn_sq_of_memLp (hsmul_m (-(y.k s)) hprof_m.2.2.2.2.2.1))).congr_fun
          (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      have htri := x2Norm_add_le hRu_c.measurable (measurable_const.mul hFaU_sm.continuous.measurable)
        hRv_c.measurable (measurable_const.mul hFaV_sm.continuous.measurable) hi1 hi2
      have hsm : x2Norm a (fun x => (-(y.k s)) * refFaU ν β x) (fun x => (-(y.k s)) * refFaV ν β x) =
          |y.k s| * x2Norm a (refFaU ν β) (refFaV ν β) := by
        unfold x2Norm
        have hf : (fun x => ((-(y.k s) * refFaU ν β x) ^ 2 + (-(y.k s) * refFaV ν β x) ^ 2) * gw a x) =
            fun x => (y.k s) ^ 2 * ((refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) := by funext x; ring
        rw [hf, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rw [← hsm]; exact htri
    have hR_le : x2Norm a Ru Rv ≤ 2 * sp.Xstar.eval a * P * Δ :=
      hst_s.2.2.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hcalS_le (sp.Xstar.eval_nonneg ha0.le)).trans_eq (by ring))
    have hk_Fa : |y.k s| * x2Norm a (refFaU ν β) (refFaV ν β) ≤ sp.K.eval a * Npair.eval a * P * Δ := by
      have h1' := mul_le_mul hst_s.2.2.2.2.2.1 hprof_m.2.2.2.2.2.2.2.2.2 (x2Norm_nonneg _ _ _) (mul_nonneg (sp.K.eval_nonneg ha0.le) hΔpos.le)
      calc |y.k s| * x2Norm a (refFaU ν β) (refFaV ν β)
          ≤ sp.K.eval a * Δ * (Npair.eval a * √P) := h1'
        _ ≤ sp.K.eval a * Δ * (Npair.eval a * P) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqP_le_P (Npair.eval_nonneg ha0.le)) (mul_nonneg (sp.K.eval_nonneg ha0.le) hΔpos.le)
        _ = sp.K.eval a * Npair.eval a * P * Δ := by ring
    have hsum : 2 * sp.Xstar.eval a * P * Δ + sp.K.eval a * Npair.eval a * P * Δ =
        (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * P * Δ := by ring
    linarith only [h1, h2, hR_le, hk_Fa, hsum]
  have hWu_fin : IsPrepFinite P C.Jsp C.Kin Wu (fun _ => 0) :=
    isPrepFinite_of_poly4 (M := sp.CP.eval a * P * Δ) C.hJsp hcutKin0 (by have := sp.CP.eval_nonneg ha0.le; positivity) (fun x hx => by
      rw [abs_zero, add_zero]
      have h1 := hT3_s x hx
      have h2 : |Wu x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 := by
        linarith only [h1, abs_nonneg (Wv x), abs_nonneg (Ru x), abs_nonneg (Rv x)]
      exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (2 : ℕ) ≤ 4))
        (by have := sp.CP.eval_nonneg ha0.le; positivity)))
  have hWu_prep : prepFnNorm a P C.H C.Jsp C.Kin Wu (fun _ => 0) ≤
      (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a + 17 * sp.CP.eval a) * (P * √P * Δ) := by
    have hs1 : sSup ((fun x => |Wu x| + |(0 : ℝ)|) '' Icc (0 : ℝ) 3) ≤ 16 * sp.CP.eval a * P * Δ := by
      refine csSup_le ⟨|Wu 0| + |(0 : ℝ)|, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only; rw [abs_zero, add_zero]
      have h1 : |Wu x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 := by
        have hstx := hT3_s x hx.1; linarith only [hstx, abs_nonneg (Wv x), abs_nonneg (Ru x), abs_nonneg (Rv x)]
      calc |Wu x| ≤ sp.CP.eval a * P * Δ * 16 := h1.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hx.1, hx.2])
            (by have := sp.CP.eval_nonneg ha0.le; positivity))
        _ = 16 * sp.CP.eval a * P * Δ := by ring
    have hs2 : P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |Wu x|) '' Ici (cutPoint C.Kin P)) ≤
        sp.CP.eval a * P * Δ := by
      have hPH0 : 0 < P ^ C.H := Real.rpow_pos_of_pos hP0 C.H
      rw [← le_div_iff₀' hPH0]
      refine csSup_le ⟨(1 + cutPoint C.Kin P) ^ (-C.Jsp) * |Wu (cutPoint C.Kin P)|,
        ⟨cutPoint C.Kin P, self_mem_Ici, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [le_div_iff₀' hPH0, ← mul_assoc]
      have h1 := hst_s.2.2.2.2.1 x hx
      have hnn : 0 ≤ P ^ C.H * (1 + x) ^ (-C.Jsp) :=
        mul_nonneg hPH0.le (Real.rpow_nonneg (by linarith only [hcutKin0, show cutPoint C.Kin P ≤ x from hx]) _)
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (Ru x))) hnn).trans h1
    unfold prepFnNorm prepNorm
    change √P * x2Norm a Wu (fun _ => 0) + sSup ((fun x => |Wu x| + |(0 : ℝ)|) '' Icc 0 3) +
        P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |Wu x|) '' Ici (cutPoint C.Kin P)) ≤ _
    have h1 : √P * x2Norm a Wu (fun _ => 0) ≤ (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * (P * √P * Δ) :=
      (mul_le_mul_of_nonneg_left hWu_x2 hsqP0.le).trans_eq (by ring)
    have h2 : 17 * sp.CP.eval a * P * Δ ≤ 17 * sp.CP.eval a * (P * √P * Δ) := by
      have hnn : 0 ≤ 17 * sp.CP.eval a * P * Δ := by have := sp.CP.eval_nonneg ha0.le; positivity
      exact (le_mul_of_one_le_right hnn hsqP1).trans_eq (by ring)
    linarith only [h1, hs1, hs2, h2]
  -- `IsPrepFinite` & `Measurable` for `cutResU'`, `cutResV'`
  have hSdU_meas : Measurable (refSdotU ν β) := hrowsC_s.2.1
  have hSdV_meas : Measurable (refSdotV ν β) := hrowsC_s.2.2.1
  have hcutRes_meas : Measurable (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) ∧
      Measurable (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) := by
    have hχ_c : Continuous (fun x => χ (ys.lam ρ * x)) := hχ.1.continuous.comp (continuous_const.mul continuous_id)
    have hχ'_c : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
      (hχ.1.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
    have hχ''_c : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) := by
      have h2 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp (hχ.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞))).2.2
      exact (h2.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
    have hdZu_c : Continuous (deriv (ys.rawZu ν ρ F)) := hZu_c1.continuous_deriv (by norm_num)
    have hdZv_c : Continuous (deriv (ys.rawZv ν ρ T)) := hZv_c1.continuous_deriv (by norm_num)
    constructor
    · have heq : y.cutResU' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
          (-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          nonlinCommU ν ρ χ F T ys x -
          (1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
            e * (refF0U ν β x - refSdotU ν β x)) := by
        funext x; unfold ChartTraj.cutResU' nonlinCommU; dsimp only [ys, c, e, μ, β, ChartState.mu]
        have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq]; ring
      rw [heq]
      refine ((((((measurable_const.mul hχ''_c.measurable).mul hZu_c1.continuous.measurable).add
        ((measurable_const.mul hχ'_c.measurable).mul hdZu_c.measurable)).const_mul ν).neg).add hcommU_meas).sub
        ((measurable_const.sub hχ_c.measurable).mul
          (((measurable_const.mul hFaU_sm.continuous.measurable).add (measurable_const.mul hF0_sm.continuous.measurable)).add
            (measurable_const.mul (hF0_sm.continuous.measurable.sub hSdU_meas))))
    · have heq : y.cutResV' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
          (-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) +
          nonlinCommV ν ρ χ F T ys x -
          (1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x) := by
        funext x; unfold ChartTraj.cutResV' nonlinCommV; dsimp only [ys, c, e, ε, β]
        have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq]; ring
      rw [heq]
      refine ((((((measurable_const.mul hχ''_c.measurable).mul hZv_c1.continuous.measurable).add
        ((measurable_const.mul hχ'_c.measurable).mul hdZv_c.measurable)).neg).add hcommV_meas).sub
        ((measurable_const.sub hχ_c.measurable).mul
          (((measurable_const.mul hFaV_sm.continuous.measurable).add (measurable_const.mul hyh_meas)).sub
            (measurable_const.mul hSdV_meas))))
  have hcutRes_fin : IsPrepFinite P C.Jsp C.Kin
      (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) := by
    have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
    have hχ_cs : ∀ x, 2 * ys.Xi ρ C.R + 1 ≤ |x| →
        χ (ys.lam ρ * x) = 0 ∧ deriv χ (ys.lam ρ * x) = 0 ∧ deriv (deriv χ) (ys.lam ρ * x) = 0 := fun x hx => by
      have hopen : IsOpen {z : ℝ | 2 * C.R < |z|} := isOpen_lt continuous_const continuous_abs
      have hgt : 2 * C.R < |ys.lam ρ * x| := by
        rw [abs_mul, abs_of_pos hlam0]
        have h1 : 2 * C.R / ys.lam ρ < |x| := by
          have : 2 * ys.Xi ρ C.R = 2 * C.R / ys.lam ρ := by unfold ChartState.Xi; ring
          linarith only [this, hx]
        exact (div_lt_iff₀ hlam0).mp h1 |>.trans_eq (mul_comm _ _)
      have h0 : χ (ys.lam ρ * x) = 0 := hχ.2.2.2.2 _ hgt.le
      have hev1 : χ =ᶠ[𝓝 (ys.lam ρ * x)] (fun _ => 0) := Filter.eventually_of_mem (hopen.mem_nhds hgt) fun z hz => hχ.2.2.2.2 z hz.le
      have hev2 : deriv χ =ᶠ[𝓝 (ys.lam ρ * x)] (fun _ => 0) := Filter.eventually_of_mem (hopen.mem_nhds hgt) fun z hz => by
        have h' : χ =ᶠ[𝓝 z] (fun _ => 0) := Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => hχ.2.2.2.2 w hw.le
        rw [h'.deriv_eq, deriv_const]
      exact ⟨h0, by rw [hev1.deriv_eq, deriv_const], by rw [hev2.deriv_eq, deriv_const]⟩
    have hχ'_c : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
      (hχ.1.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
    have hχ''_c : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) := by
      have h2 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp (hχ.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞))).2.2
      exact (h2.continuous_deriv (by norm_num)).comp (continuous_const.mul continuous_id)
    have hdiffU_c : Continuous (fun x => -(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
        2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) :=
      (continuous_const.mul (((continuous_const.mul hχ''_c).mul hZu_c1.continuous).add
        ((continuous_const.mul hχ'_c).mul (hZu_c1.continuous_deriv (by norm_num))))).neg
    have hdiffV_c : Continuous (fun x => -(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
        2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) :=
      (((continuous_const.mul hχ''_c).mul hZv_c1.continuous).add
        ((continuous_const.mul hχ'_c).mul (hZv_c1.continuous_deriv (by norm_num)))).neg
    have hE_c : Continuous (profEvalE ν β) := Real.continuous_exp.comp
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt)
    have hf_c : Continuous (profF ν β) :=
      continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt
    have hyh_c : Continuous (ys.yh ν) := by
      unfold ChartState.yh; exact (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).sub continuous_const
    have hnl_c : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
        Continuous (nonlinExpOnlyU ν β u v) ∧ Continuous (nonlinExpOnlyV ν β u v) ∧
        Continuous (lawRemLhU ν ρ ys u v) ∧ Continuous (lawRemLhV ν ρ ys u v) := fun u v hu hv => by
      have hQB : Continuous (fun x => lawQB ρ (ys.B ρ) (ys.yh ν x + v x)) := by
        unfold lawQB
        exact ((continuous_const.mul ((((continuous_const.add ((hyh_c.add hv).div_const _)).pow ρ).sub continuous_const))).sub
          (hyh_c.add hv))
      refine ⟨(hE_c.mul ((hf_c.mul (((Real.continuous_exp.comp hv).sub continuous_const).sub hv)).add
          (hu.mul ((Real.continuous_exp.comp hv).sub continuous_const)))).neg,
        (continuous_const.mul hE_c).mul ((hf_c.mul (((Real.continuous_exp.comp hv).sub continuous_const).sub hv)).add
          (hu.mul ((Real.continuous_exp.comp hv).sub continuous_const))),
        (((hE_c.mul (hf_c.add hu)).mul (Real.continuous_exp.comp hv)).mul
          ((Real.continuous_exp.comp hQB).sub continuous_const)).neg,
        (((continuous_const.mul hE_c).mul (hf_c.add hu)).mul (Real.continuous_exp.comp hv)).mul
          ((Real.continuous_exp.comp hQB).sub continuous_const)⟩
    have hχ_c : Continuous (fun x => χ (ys.lam ρ * x)) := hχ.1.continuous.comp (continuous_const.mul continuous_id)
    have hnlV := hnl_c _ _ hVu_c hVv_c; have hnlZ := hnl_c _ _ hZu_c1.continuous hZv_c1.continuous
    have hcommU_c : Continuous (nonlinCommU ν ρ χ F T ys) :=
      ((hχ_c.mul hnlZ.1).sub hnlV.1).add (hχ_c.mul (hnlZ.2.2.1.sub hnlV.2.2.1))
    have hcommV_c : Continuous (nonlinCommV ν ρ χ F T ys) :=
      ((hχ_c.mul hnlZ.2.1).sub hnlV.2.1).add (hχ_c.mul (hnlZ.2.2.2.sub hnlV.2.2.2))
    let Kbox := Icc (-(2 * ys.Xi ρ C.R + 1)) (2 * ys.Xi ρ C.R + 1)
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hdiffU_c.abs.add hcommU_c.abs).add (hdiffV_c.abs.add hcommV_c.abs)).continuousOn (s := Kbox)
    have hFa_pt := hprofC_s.1.2.2.2.2.2.2.2.2.2
    let Mtot : ℝ := max M1 0 + 2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1))
    have hMtot_nn : 0 ≤ Mtot := by
      have := Np₀.eval_nonneg ha0.le; have := Nprof.eval_nonneg ha0.le; positivity
    refine isPrepFinite_of_poly4 C.hJsp hcutKin0 hMtot_nn fun x hx => ?_
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have h1x_2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
    have h1x_1 : 1 + x ≤ (1 + x) ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ h1x (by norm_num : 1 ≤ 4)
    have h1_4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ h1x
    have hcs_bd : |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| + |nonlinCommU ν ρ χ F T ys x| +
        |-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)| + |nonlinCommV ν ρ χ F T ys x| ≤ max M1 0 := by
      by_cases hle : |x| ≤ 2 * ys.Xi ρ C.R + 1
      · have hm := hM1 x (abs_le.mp hle)
        have hm' : |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
              2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| + |nonlinCommU ν ρ χ F T ys x| +
            (|-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
              2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)| + |nonlinCommV ν ρ χ F T ys x|) ≤ M1 :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Pi.add_apply] using hm)
        linarith only [hm', le_max_left M1 0]
      · obtain ⟨hχ0, hχ'0, hχ''0⟩ := hχ_cs x (le_of_not_ge hle)
        have hV0u : ys.cutVu ν ρ χ F x = 0 := by unfold ChartState.cutVu; rw [hχ0, zero_mul]
        have hV0v : ys.cutVv ν ρ χ T x = 0 := by unfold ChartState.cutVv; rw [hχ0, zero_mul]
        have hcu0 : nonlinCommU ν ρ χ F T ys x = 0 := by
          unfold nonlinCommU nonlinExpOnlyU; dsimp only; rw [hχ0, hV0u, hV0v, Real.exp_zero]; ring
        have hcv0 : nonlinCommV ν ρ χ F T ys x = 0 := by
          unfold nonlinCommV nonlinExpOnlyV; dsimp only; rw [hχ0, hV0u, hV0v, Real.exp_zero]; ring
        rw [hχ'0, hχ''0, hcu0, hcv0]; simp
    have h1χ : |1 - χ (ys.lam ρ * x)| ≤ 1 := by
      have h := hχ.2.2.1 (ys.lam ρ * x); rw [abs_of_nonneg (by linarith only [h.2])]; linarith only [h.1]
    have hFa_b := hFa_pt x hx
    have hP32_b : |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 :=
      hP32_s.2 x hx
    have hfar_u : |(1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
          e * (refF0U ν β x - refSdotU ν β x))| ≤
        (|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) h1χ).trans ?_
      have htri : |c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x + e * (refF0U ν β x - refSdotU ν β x)| ≤
          |c| * |refFaU ν β x| + 2 * μ * |ys.b| * |refF0U ν β x| + e * (|refF0U ν β x| + |refSdotU ν β x|) := by
        have t1 := abs_add_le (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x) (e * (refF0U ν β x - refSdotU ν β x))
        have t2 := abs_add_le (c * refFaU ν β x) (2 * μ * ys.b * refF0U ν β x)
        have t3 := abs_sub (refF0U ν β x) (refSdotU ν β x)
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ0, abs_of_nonneg he_nn] at t1 t2
        nlinarith only [t1, t2, t3, he_nn]
      have ha1' : |refFaU ν β x| ≤ Np₀.eval a * P * (1 + x) ^ 4 :=
        (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hFa_b).trans
          (mul_le_mul_of_nonneg_left h1x_1 (mul_nonneg (Np₀.eval_nonneg ha0.le) hP0.le))
      have ha2' : |refF0U ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 4 :=
        (by linarith only [hP32_b, abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x), abs_nonneg (ys.yh ν x)] :
          |refF0U ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2).trans
          (mul_le_mul_of_nonneg_left h1x_2 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
      have ha3' : |refF0U ν β x| + |refSdotU ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 4 :=
        (by linarith only [hP32_b, abs_nonneg (refSdotV ν β x), abs_nonneg (ys.yh ν x)] :
          |refF0U ν β x| + |refSdotU ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2).trans
          (mul_le_mul_of_nonneg_left h1x_2 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
      calc |c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x + e * (refF0U ν β x - refSdotU ν β x)|
          ≤ |c| * (Np₀.eval a * P * (1 + x) ^ 4) + 2 * μ * |ys.b| * (Nprof.eval a * P ^ 2 * (1 + x) ^ 4) +
              e * (Nprof.eval a * P ^ 2 * (1 + x) ^ 4) := by
            have m1 := mul_le_mul_of_nonneg_left ha1' (abs_nonneg c)
            have m2 := mul_le_mul_of_nonneg_left ha2' (by positivity : 0 ≤ 2 * μ * |ys.b|)
            have m3 := mul_le_mul_of_nonneg_left ha3' he_nn
            linarith only [htri, m1, m2, m3]
        _ = (|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 := by ring
    have hfar_v : |(1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x)| ≤
        (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) h1χ).trans ?_
      have htri : |c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x| ≤
          |c| * |refFaV ν β x| + ε * |ys.yh ν x| + e * |refSdotV ν β x| := by
        have t1 := abs_sub (c * refFaV ν β x + ε * ys.yh ν x) (e * refSdotV ν β x)
        have t2 := abs_add_le (c * refFaV ν β x) (ε * ys.yh ν x)
        simp only [abs_mul, abs_of_nonneg hε_nn, abs_of_nonneg he_nn] at t1 t2
        linarith only [t1, t2]
      have ha1' : |refFaV ν β x| ≤ Np₀.eval a * P * (1 + x) ^ 4 :=
        (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hFa_b).trans
          (mul_le_mul_of_nonneg_left h1x_1 (mul_nonneg (Np₀.eval_nonneg ha0.le) hP0.le))
      have ha2' : |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 4 :=
        (by linarith only [hP32_b, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x)] :
          |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2).trans
          (mul_le_mul_of_nonneg_left h1x_2 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
      have ha3' : |refSdotV ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 4 :=
        (by linarith only [hP32_b, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x), abs_nonneg (ys.yh ν x)] :
          |refSdotV ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2).trans
          (mul_le_mul_of_nonneg_left h1x_2 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
      calc |c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x|
          ≤ |c| * (Np₀.eval a * P * (1 + x) ^ 4) + ε * (Nprof.eval a * P ^ 2 * (1 + x) ^ 4) +
              e * (Nprof.eval a * P ^ 2 * (1 + x) ^ 4) := by
            have m1 := mul_le_mul_of_nonneg_left ha1' (abs_nonneg c)
            have m2 := mul_le_mul_of_nonneg_left ha2' hε_nn
            have m3 := mul_le_mul_of_nonneg_left ha3' he_nn
            linarith only [htri, m1, m2, m3]
        _ = (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 := by ring
    have hcu_tri : |y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| ≤
        |-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))| + |nonlinCommU ν ρ χ F T ys x| +
        |(1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
          e * (refF0U ν β x - refSdotU ν β x))| := by
      have heq : y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x =
          (-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)) + nonlinCommU ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
            e * (refF0U ν β x - refSdotU ν β x)) := by
        unfold ChartTraj.cutResU' nonlinCommU; dsimp only [ys, c, e, μ, β, ChartState.mu]
        have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq]; ring
      rw [heq]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hcv_tri : |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x| ≤
        |-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)| + |nonlinCommV ν ρ χ F T ys x| +
        |(1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x)| := by
      have heq : y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x =
          (-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x) + nonlinCommV ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x) := by
        unfold ChartTraj.cutResV' nonlinCommV; dsimp only [ys, c, e, ε, β]
        have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq]; ring
      rw [heq]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hM1_4 : max M1 0 ≤ max M1 0 * (1 + x) ^ 4 := le_mul_of_one_le_right (le_max_right _ _) h1_4
    have hfar_sum : (|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) +
          (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2)) ≤
        2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1)) := by
      have h1 := Np₀.eval_nonneg ha0.le; have h2 := Nprof.eval_nonneg ha0.le
      have h3 : 0 ≤ |c| := abs_nonneg c; have h4 : 0 ≤ 2 * μ * |ys.b| := by positivity
      have h5 : 0 ≤ Np₀.eval a * P := by positivity
      have h6 : 0 ≤ Nprof.eval a * P ^ 2 := by positivity
      nlinarith only [h3, h4, he_nn, hε_nn, h5, h6]
    have h1 : |y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x| ≤
        (max M1 0 + 2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1))) * (1 + x) ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right hfar_sum (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4)
      have hd1 : (|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 +
          (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2)) * (1 + x) ^ 4 =
          ((|c| * (Np₀.eval a * P) + (2 * μ * |ys.b| + e) * (Nprof.eval a * P ^ 2)) +
           (|c| * (Np₀.eval a * P) + (ε + e) * (Nprof.eval a * P ^ 2))) * (1 + x) ^ 4 := by ring
      have hd2 : max M1 0 * (1 + x) ^ 4 +
          2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1)) * (1 + x) ^ 4 =
          (max M1 0 + 2 * ((|c| + 2 * μ * |ys.b| + e + ε) * (Np₀.eval a * P + Nprof.eval a * P ^ 2 + 1))) * (1 + x) ^ 4 := by ring
      linarith only [hcu_tri, hcv_tri, hcs_bd, hfar_u, hfar_v, hM1_4, hm, hd1, hd2]
    exact h1
  -- Universal 8-term split of `Ss.psiFn i (sourceGU_u') (sourceGU_v')` for ANY `i : ModeIdx`
  have hpsi_split : ∀ i : ModeIdx,
      Ss.psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s) =
        c * Ss.psiFn i (dilOp Vu) (dilOp Vv) +
        Ss.psiFn i (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
        Ss.psiFn i (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
        e * Ss.psiFn i (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) -
        μ * Ss.psiFn i Vu (fun _ => 0) +
        ε * Ss.psiFn i (fun _ => 0) (ys.yh ν) +
        (ys.b * e) * Ss.psiFn i (refFaDotU ν β) (refFaDotV ν β) +
        (ys.b * (2 * hs_d - ε)) * Ss.psiFn i (refFaU ν β) (refFaV ν β) +
        Ss.psiFn i (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) := by
    intro i
    have hyh_m' : MemLp (fun x => (ys.yh ν x : ℂ)) 2 (ouMeasure a) := hyh_m
    have m1u := hsmul_m c hdVu_m; have m1v := hsmul_m c hdVv_m
    have m2u := hsub_m hNexpU_m hcommU_m; have m2v := hsub_m hNexpV_m hcommV_m
    have m3u := hsmul_m e hprof_m.1; have m3v := hsmul_m e hprof_m.2.1
    have m4u := hsmul_m (-μ) hVu_m
    have m5v := hsmul_m ε hyh_m'
    have m6u := hsmul_m (ys.b * e) hprof_m.2.2.1; have m6v := hsmul_m (ys.b * e) hprof_m.2.2.2.1
    have m7u := hsmul_m (ys.b * (2 * hs_d - ε)) hprof_m.2.2.2.2.1
    have m7v := hsmul_m (ys.b * (2 * hs_d - ε)) hprof_m.2.2.2.2.2.1
    have s12u := hadd_m m1u m2u; have s12v := hadd_m m1v m2v
    have s13u := hadd_m s12u m3u; have s13v := hadd_m s12v m3v
    have s14u := hadd_m s13u m4u; have s14v := hadd_m s13v h0_m
    have s15u := hadd_m s14u h0_m; have s15v := hadd_m s14v m5v
    have s16u := hadd_m s15u m6u; have s16v := hadd_m s15v m6v
    have s17u := hadd_m s16u m7u; have s17v := hadd_m s16v m7v
    have hU_eq : y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
        (((((((c * dilOp Vu x + (nonlinExpU ν ρ χ F T ys x - nonlinCommU ν ρ χ F T ys x)) +
          e * (refF0U ν β x - refSdotU ν β x)) + ((-μ) * Vu x)) + 0) +
          (ys.b * e) * refFaDotU ν β x) + (ys.b * (2 * hs_d - ε)) * refFaU ν β x) +
          y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x) := by
      funext x; unfold ChartTraj.sourceGU_u'
      have hnl := nonlin_V_eq_burn_sub_comm_U ν ρ χ F T ys x
      dsimp only [ys, c, e, μ, ε, β, Vu, Vv, hs_d, ChartState.mu] at hnl ⊢
      have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq] at hnl ⊢
      rw [hnl]; ring
    have hV_eq : y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
        (((((((c * dilOp Vv x + (nonlinExpV ν ρ χ F T ys x - nonlinCommV ν ρ χ F T ys x)) +
          e * (-(refSdotV ν β x))) + 0) + ε * ys.yh ν x) +
          (ys.b * e) * refFaDotV ν β x) + (ys.b * (2 * hs_d - ε)) * refFaV ν β x) +
          y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x) := by
      funext x; unfold ChartTraj.sourceGU_v'
      have hnl := nonlin_V_eq_burn_sub_comm_V ν ρ χ F T ys x
      dsimp only [ys, c, e, μ, ε, β, Vu, Vv, hs_d] at hnl ⊢
      have hβ_eq : (y.state s).β = y.β s := rfl; rw [hβ_eq] at hnl
      rw [hnl]; ring
    rw [hU_eq, hV_eq]
    have hsplit1 := psiFn_add Ss i s17u s17v hcutResU_m hcutResV_m
    have hsplit2 := psiFn_add Ss i s16u s16v m7u m7v
    have hsplit3 := psiFn_add Ss i s15u s15v m6u m6v
    have hsplit4 := psiFn_add Ss i s14u s14v h0_m m5v
    have hsplit5 := psiFn_add Ss i s13u s13v m4u h0_m
    have hsplit6 := psiFn_add Ss i s12u s12v m3u m3v
    have hsplit7 := psiFn_add Ss i m1u m1v m2u m2v
    dsimp only [ys, Vu, Vv, c, e, μ, ε, β, hs_d] at hsplit1 hsplit2 hsplit3 hsplit4 hsplit5 hsplit6 hsplit7 ⊢
    rw [hsplit1, hsplit2, hsplit3, hsplit4, hsplit5, hsplit6, hsplit7,
      psiFn_smul Ss i c hdVu_m hdVv_m,
      psiFn_sub Ss i hNexpU_m hNexpV_m hcommU_m hcommV_m,
      psiFn_smul Ss i e hprof_m.1 hprof_m.2.1,
      show Ss.psiFn i (fun x => (-μ) * Vu x) (fun _ => 0) = (-μ) * Ss.psiFn i Vu (fun _ => 0) from by
        simpa only [mul_zero] using psiFn_smul Ss i (-μ) hVu_m h0_m,
      show Ss.psiFn i (fun _ => 0) (fun x => ε * ys.yh ν x) = ε * Ss.psiFn i (fun _ => 0) (ys.yh ν) from by
        simpa only [mul_zero] using psiFn_smul Ss i ε h0_m hyh_m',
      psiFn_smul Ss i (ys.b * e) hprof_m.2.2.1 hprof_m.2.2.2.1,
      psiFn_smul Ss i (ys.b * (2 * hs_d - ε)) hprof_m.2.2.2.2.1 hprof_m.2.2.2.2.2.1]
    ring
  -- Global profile bound `profEvalE ν β x ≤ 6 * P^2` (from `cold_facts`)
  have hE6 : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2 := fun x _ => by
    have CF := hcold β hβs_c ν ⟨hν12, hν1.le⟩
    have h1 : Real.exp (profW ν β x) ≤ 2 * P ^ 2 := by
      have hd : 0 ≤ refWmax canonK canonK' ν β - profW ν β x := CF.hd0 x
      exact (Real.exp_le_exp.mpr (by linarith only [hd])).trans CF.hEmax
    show Real.exp (profW ν β x) ≤ 6 * P ^ 2
    nlinarith only [h1, hP0]
  -- Shared `MemLp`, `Measurable`, `IsPrepFinite`, and `prepFnNorm` bounds for source terms
  have hSdU_m : MemLp (fun x => (refSdotU ν β x : ℂ)) 2 (ouMeasure a) := by
    have heq : refSdotU ν β = fun x => refF0U ν β x - (refF0U ν β x - refSdotU ν β x) := by funext x; ring
    rw [heq]; exact hsub_m hprof_m.2.2.2.2.2.2.1 hprof_m.1
  have hSdV_m : MemLp (fun x => (refSdotV ν β x : ℂ)) 2 (ouMeasure a) := by
    have heq : refSdotV ν β = fun x => (-1 : ℝ) * (-(refSdotV ν β x)) := by funext x; ring
    rw [heq]; exact hsmul_m (-1) hprof_m.2.1
  have hP32_pos : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have hP32_eq : P ^ (3 / 2 : ℝ) = P * √P := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hP0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hP32_1 : prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) +
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) +
      prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a := hP32_s.1
  have hP32_2 : ∀ x ≥ 0, |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤
      Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := fun x hx => hP32_s.2 x hx
  have hP32_fin_F0 : IsPrepFinite P C.Jsp C.Kin (refF0U ν β) (fun _ => 0) :=
    isPrepFinite_of_poly4 (M := Nprof.eval a * P ^ 2) C.hJsp hcutKin0 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)) fun x hx => by
      have h := hP32_2 x hx
      have h1 : |refF0U ν β x| + |(0 : ℝ)| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := by
        rw [abs_zero, add_zero]; linarith only [h, abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x), abs_nonneg (ys.yh ν x)]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (2 : ℕ) ≤ 4))
        (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
  have hP32_fin_Sd : IsPrepFinite P C.Jsp C.Kin (refSdotU ν β) (refSdotV ν β) :=
    isPrepFinite_of_poly4 (M := Nprof.eval a * P ^ 2) C.hJsp hcutKin0 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)) fun x hx => by
      have h := hP32_2 x hx
      have h1 : |refSdotU ν β x| + |refSdotV ν β x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := by
        linarith only [h, abs_nonneg (refF0U ν β x), abs_nonneg (ys.yh ν x)]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (2 : ℕ) ≤ 4))
        (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
  have hP32_fin_yh : IsPrepFinite P C.Jsp C.Kin (fun _ => 0) (ys.yh ν) :=
    isPrepFinite_of_poly4 (M := Nprof.eval a * P ^ 2) C.hJsp hcutKin0 (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)) fun x hx => by
      have h := hP32_2 x hx
      have h1 : |(0 : ℝ)| + |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 := by
        rw [abs_zero, zero_add]; linarith only [h, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x)]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : (2 : ℕ) ≤ 4))
        (mul_nonneg (Nprof.eval_nonneg ha0.le) (sq_nonneg P)))
  have hprep_F0 : prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤ Nprof.eval a * (P * √P) := by
    refine (prepFnNorm_mono_K hP0 hP1 C.Kin_le_Kout hP32_fin_F0).trans ?_
    have hu : refF0U ν β = fun x => P ^ (3 / 2 : ℝ) * (refF0U ν β x / P ^ (3 / 2 : ℝ)) := by
      funext x; field_simp [hP32_pos.ne']
    have hv : (fun _ : ℝ => (0 : ℝ)) = fun _ => P ^ (3 / 2 : ℝ) * 0 := by funext _; ring
    rw [hu, hv, prepFnNorm_smul_real hP0 hcutKin0, abs_of_pos hP32_pos]
    have hle : prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) ≤ Nprof.eval a := by
      have h1 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      have h2 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      linarith only [hP32_1, h1, h2]
    calc P ^ (3 / 2 : ℝ) * prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0)
        ≤ P ^ (3 / 2 : ℝ) * Nprof.eval a := mul_le_mul_of_nonneg_left hle hP32_pos.le
      _ = Nprof.eval a * (P * √P) := by rw [hP32_eq]; ring
  have hprep_Sd : prepFnNorm a P C.H C.Jsp C.Kout (refSdotU ν β) (refSdotV ν β) ≤ Nprof.eval a * (P * √P) := by
    refine (prepFnNorm_mono_K hP0 hP1 C.Kin_le_Kout hP32_fin_Sd).trans ?_
    have hu : refSdotU ν β = fun x => P ^ (3 / 2 : ℝ) * (refSdotU ν β x / P ^ (3 / 2 : ℝ)) := by
      funext x; field_simp [hP32_pos.ne']
    have hv : refSdotV ν β = fun x => P ^ (3 / 2 : ℝ) * (refSdotV ν β x / P ^ (3 / 2 : ℝ)) := by
      funext x; field_simp [hP32_pos.ne']
    rw [hu, hv, prepFnNorm_smul_real hP0 hcutKin0, abs_of_pos hP32_pos]
    have hle : prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a := by
      have h1 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      have h2 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      linarith only [hP32_1, h1, h2]
    calc P ^ (3 / 2 : ℝ) * prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ))
        ≤ P ^ (3 / 2 : ℝ) * Nprof.eval a := mul_le_mul_of_nonneg_left hle hP32_pos.le
      _ = Nprof.eval a * (P * √P) := by rw [hP32_eq]; ring
  have hprep_yh : prepFnNorm a P C.H C.Jsp C.Kout (fun _ => 0) (ys.yh ν) ≤ Nprof.eval a * (P * √P) := by
    refine (prepFnNorm_mono_K hP0 hP1 C.Kin_le_Kout hP32_fin_yh).trans ?_
    have hu : (fun _ : ℝ => (0 : ℝ)) = fun _ => P ^ (3 / 2 : ℝ) * 0 := by funext _; ring
    have hv : ys.yh ν = fun x => P ^ (3 / 2 : ℝ) * (ys.yh ν x / P ^ (3 / 2 : ℝ)) := by
      funext x; field_simp [hP32_pos.ne']
    rw [hu, hv, prepFnNorm_smul_real hP0 hcutKin0, abs_of_pos hP32_pos]
    have hle : prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a := by
      have h1 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      have h2 : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) :=
        le_trans (mul_nonneg hsqP0.le (x2Norm_nonneg _ _ _)) (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 _ _)
      linarith only [hP32_1, h1, h2]
    calc P ^ (3 / 2 : ℝ) * prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ))
        ≤ P ^ (3 / 2 : ℝ) * Nprof.eval a := mul_le_mul_of_nonneg_left hle hP32_pos.le
      _ = Nprof.eval a * (P * √P) := by rw [hP32_eq]; ring
  have hcutRes_prep : prepFnNorm a P C.H C.Jsp C.Kout
      (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ B⁻¹ := by
    have h1 := prepFnNorm_mono_K (a := a) (H := C.H) hP0 hP1 C.Kin_le_Kout hcutRes_fin
    have h2 : prepFnNorm a P C.H C.Jsp C.Kin (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s)
        (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ P ^ (-H') := hCut s hs_s
    have h3 : P ^ (-H') ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH'])
    exact h1.trans (h2.trans (h3.trans hP2_le_Binv))
  have hcomm_B : x2Norm a (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) ≤ B⁻¹ := by
    have h1 : P ^ (-H' - 4) ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH'])
    exact hcomm_x2.trans (h1.trans hP2_le_Binv)
  -- Polynomial domination evaluation at `a`
  obtain ⟨hdom_fr, hdom_fa⟩ :
      Ng.eval a * Nres.eval a * (1 + C_q * Npin6.eval a) +
        Nres.eval a * Nburn.eval a + 2 * Npin.eval a +
        4 * Nres.eval a * Nprof.eval a +
        Nres.eval a * (2 + Npair.eval a + 17 + C_q * Nrows.eval a) +
        Ng.eval a * Nres.eval a * Nrows.eval a +
        Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Nrows.eval a +
        Nres.eval a + C_q * Nres.eval a * Nrows.eval a +
        2 * NE3.eval a * (6 + 18) ≤ K_dom * a ^ D_dom ∧
      C0 * Ng.eval a * (1 + C_q * Npin60.eval a) +
        4 * C0 * Nburn.eval a + C0 +
        C0 * (Npair.eval a + 2 * Cy) +
        C0 * (2 + Npair.eval a + C_q * Nrows.eval a) +
        C0 * Ng.eval a * Npair.eval a +
        2 * C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Npair.eval a +
        C0 + C0 * C_q * Nrows.eval a +
        Nfast.eval a * 6 ≤ K_dom * a ^ D_dom := by
    rw [hK_dom_eq, hB_dom_eq]
    exact uc8_forcing_poly_dom
      (Nres := Nres) (Nburn := Nburn) (Nprof := Nprof) (Npin6 := Npin6) (Npin60 := Npin60)
      (Npin := Npin) (NE3 := NE3) (Nfast := Nfast) (Nrows := Nrows) (Npair := Npair) (Ng := Ng)
      ha1 hC0 hCy hCq_pos
  have hN_ge_dom_Np0 : K_dom * a ^ D_dom * (Np₀.eval a) ^ 2 ≤ N.eval a := by
    have hNp0_le : Np₀.eval a ≤ Np₀.eval 1 * a ^ Np₀.deg := PosPoly.eval_le_eval_one_mul_pow Np₀ ha1
    have hsq : (Np₀.eval a) ^ 2 ≤ (Np₀.eval 1) ^ 2 * a ^ (2 * Np₀.deg) := by
      calc (Np₀.eval a) ^ 2 ≤ (Np₀.eval 1 * a ^ Np₀.deg) ^ 2 := pow_le_pow_left₀ (Np₀.eval_nonneg ha0.le) hNp0_le 2
        _ = (Np₀.eval 1) ^ 2 * a ^ (2 * Np₀.deg) := by rw [mul_pow, ← pow_mul]; ring
    have hK_le' : K_dom * (Np₀.eval 1) ^ 2 ≤ Ktot := by rw [hKtot_eq]; linarith only [hK_dom_pos]
    calc K_dom * a ^ D_dom * (Np₀.eval a) ^ 2
        ≤ K_dom * a ^ D_dom * ((Np₀.eval 1) ^ 2 * a ^ (2 * Np₀.deg)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K_dom * (Np₀.eval 1) ^ 2 * a ^ Dtot := by unfold Dtot; rw [pow_add]; ring
      _ ≤ Ktot * a ^ Dtot := mul_le_mul_of_nonneg_right hK_le' (by positivity)
      _ ≤ N.eval a := polyDom_eval_ge hKtot_pos Dtot ha1
  have hNp0_ge1 : 1 ≤ Np₀.eval a := by
    have h0 : 0 ∈ Finset.range (Np₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : Np₀.coeff 0 ≤ Np₀.eval a := by
      unfold PosPoly.eval
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => Np₀.coeff k * a ^ k)
        (fun k _ => mul_nonneg (Np₀.nonneg k) (pow_nonneg ha0.le k)) h0
    exact hNp₀_c0.trans hle
  have hN_ge_dom : K_dom * a ^ D_dom ≤ N.eval a := by
    have hsq1 : 1 ≤ (Np₀.eval a) ^ 2 := by nlinarith only [hNp0_ge1]
    exact (le_mul_of_one_le_right (by positivity) hsq1).trans hN_ge_dom_Np0
  -- Helper: `Ss.psiFn i (phiDotU i') (phiDotV i') = Ss.psiFn i (projPhiDotU i') (projPhiDotV i')` for `i ∈ unstableModes`, `i' ∈ centralModes`
  have hpsi_projPhiDot : ∀ i ∈ unstableModes, ∀ i' ∈ centralModes,
      Ss.psiFn i (phiDotU PF β i') (phiDotV PF β i') =
        Ss.psiFn i (projPhiDotU PF β hβ i') (projPhiDotV PF β hβ i') := fun i hi i' hi' => by
    have hzero : ∀ k ∈ centralModes, Ss.psiFn i (Ss.phiU k) (Ss.phiV k) = 0 := fun k hk => by
      have hne : i ≠ k := by
        simp only [unstableModes, centralModes, Finset.mem_insert, Finset.mem_singleton] at hi hk
        rcases hi with rfl | rfl | rfl <;> rcases hk with rfl | rfl <;> decide
      have htoLp := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi k).2) (Ss.hphi_real k)).symm
      unfold FiveModeData.psiFn FiveModeData.phiU FiveModeData.phiV
      rw [htoLp, Ss.hbiorth i k]
      simp only [hne, ↓reduceIte, Complex.zero_re]
    have hi_m := hrowsC_s.1 i' hi'
    set cw := Ss.psiFn .weak (phiDotU PF β i') (phiDotV PF β i')
    set ca := Ss.psiFn .amp (phiDotU PF β i') (phiDotV PF β i')
    have hequ : projPhiDotU PF β hβ i' = fun x =>
        (phiDotU PF β i' x - cw * Ss.phiU .weak x) - ca * Ss.phiU .amp x := by
      funext x; unfold projPhiDotU centralModes; dsimp only; rw [Finset.sum_pair (by decide)]; ring
    have heqv : projPhiDotV PF β hβ i' = fun x =>
        (phiDotV PF β i' x - cw * Ss.phiV .weak x) - ca * Ss.phiV .amp x := by
      funext x; unfold projPhiDotV centralModes; dsimp only; rw [Finset.sum_pair (by decide)]; ring
    have mu1 := hsub_m hi_m.1 (hsmul_m cw hphi_w.1)
    have mv1 := hsub_m hi_m.2.1 (hsmul_m cw hphi_w.2)
    rw [hequ, heqv]
    rw [psiFn_sub Ss i mu1 mv1 (hsmul_m ca hphi_a.1) (hsmul_m ca hphi_a.2),
      psiFn_sub Ss i hi_m.1 hi_m.2.1 (hsmul_m cw hphi_w.1) (hsmul_m cw hphi_w.2),
      psiFn_smul Ss i cw hphi_w.1 hphi_w.2, psiFn_smul Ss i ca hphi_a.1 hphi_a.2,
      hzero .weak (by simp [centralModes]), hzero .amp (by simp [centralModes])]
    ring
  -- Helper: `|Ss.psiFn i (dilOp Vu) (dilOp Vv)|` split via gauge-exact `D V = D W + q_w D χ_w + q_a D χ_a`
  have hpsi_DV : ∀ i : ModeIdx,
      Ss.psiFn i (dilOp Vu) (dilOp Vv) =
        Ss.psiFn i (dilOp Wu) (dilOp Wv) +
        ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn i (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn i (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)) := fun i => by
    have mw := hDchi_m .weak (by simp [centralModes])
    have ma := hDchi_m .amp (by simp [centralModes])
    rw [hdVu_dec, hdVv_dec,
      psiFn_add Ss i (hadd_m hDWu_m (hsmul_m _ mw.1)) (hadd_m hDWv_m (hsmul_m _ mw.2.1)) (hsmul_m _ ma.1) (hsmul_m _ ma.2.1),
      psiFn_add Ss i hDWu_m hDWv_m (hsmul_m _ mw.1) (hsmul_m _ mw.2.1),
      psiFn_smul Ss i _ mw.1 mw.2.1, psiFn_smul Ss i _ ma.1 ma.2.1]
  -- Helper: `Ss.psiFn i Vu 0` split via gauge-exact `Vu = Wu + q_w χ_{w,u} + q_a χ_{a,u}`
  have hpsi_Vu0 : ∀ i : ModeIdx,
      Ss.psiFn i Vu (fun _ => 0) =
        Ss.psiFn i Wu (fun _ => 0) +
        ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn i (Ss.chiU .weak) (fun _ => 0) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn i (Ss.chiU .amp) (fun _ => 0) := fun i => by
    have mw := hchiU_m .weak (by simp [centralModes])
    have ma := hchiU_m .amp (by simp [centralModes])
    have h0eq : (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 + ys.modeQ PF ρ χ F T hβ .weak * 0) +
        ys.modeQ PF ρ χ F T hβ .amp * 0 := by funext _; ring
    conv_lhs => rw [hVu_dec, h0eq]
    rw [psiFn_add Ss i (hadd_m hWu_m (hsmul_m _ mw)) (by simpa only [mul_zero, add_zero] using h0_m)
        (hsmul_m _ ma) (by simpa only [mul_zero] using h0_m),
      psiFn_add Ss i hWu_m h0_m (hsmul_m _ mw) (by simpa only [mul_zero] using h0_m),
      show Ss.psiFn i (fun x => ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak x) (fun _ => ys.modeQ PF ρ χ F T hβ .weak * 0) =
        ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn i (Ss.chiU .weak) (fun _ => 0) from psiFn_smul Ss i _ mw h0_m,
      show Ss.psiFn i (fun x => ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp x) (fun _ => ys.modeQ PF ρ χ F T hβ .amp * 0) =
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn i (Ss.chiU .amp) (fun _ => 0) from psiFn_smul Ss i _ ma h0_m]
  -- Helper: `Ss.psiFn i (refF0U - refSdotU) (-refSdotV) = Ss.psiFn i refF0U 0 - Ss.psiFn i refSdotU refSdotV`
  have hpsi_F0Sd : ∀ i : ModeIdx,
      Ss.psiFn i (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) =
        Ss.psiFn i (refF0U ν β) (fun _ => 0) - Ss.psiFn i (refSdotU ν β) (refSdotV ν β) := fun i => by
    have hveq : (fun x => -(refSdotV ν β x)) = fun x => 0 - refSdotV ν β x := by funext x; ring
    rw [hveq, psiFn_sub Ss i hprof_m.2.2.2.2.2.2.1 h0_m hSdU_m hSdV_m]
  -- Construct both parts of the conclusion
  constructor
  · -- PART 1: Frame forcing `j ∈ frameModes`
    intro j hj
    have hj_unst : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl <;> simp
    have hcj : Ss.pinCoeff j = 1 := pinCoeff_frame_eq_one Ss hj
    have hlam_lo : (9 / 10) * a ≤ Ss.eig j := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hfive_s.2.2.2.2.2.2.1
      · linarith only [hfive_s.2.2.2.2.2.2.2.2.1, ha0]
    have hlam_hi : Ss.eig j ≤ (11 / 5) * a := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · linarith only [hfive_s.2.2.2.2.2.2.2.1, ha0]
      · linarith only [hfive_s.2.2.2.2.2.2.2.2.2.1, ha0]
    set ϖ := frameVarpi ν β (Ss.eig j) Np
    set ϖ₀ := frameVarpi ν β (Ss.eig j) Np₀
    have hϖ_ge1 : 1 ≤ ϖ := by
      unfold ϖ frameVarpi
      have hgw1 : gw a 1 ≤ 1 := by
        unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0])
      have hH1_Np := hNp_H1 s hs_s
      have hNp_pos : 0 < Np.eval a := Np.eval_pos ha0.le
      have hbase1 : 1 ≤ Np.eval a * P := by
        have h1 : (Np.eval a)⁻¹ ≤ P := hH1_Np.trans (mul_le_of_le_one_right hP0.le hgw1)
        have h2 := mul_le_mul_of_nonneg_left h1 hNp_pos.le
        rwa [mul_inv_cancel₀ hNp_pos.ne'] at h2
      have hγ_nn : 0 ≤ ν⁻¹ * frameDelta ν β (Ss.eig j) := by
        unfold frameDelta; exact mul_nonneg (inv_nonneg.mpr hν0.le)
          (add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) (by linarith only [hlogP10])))
      exact Real.one_le_rpow hbase1 hγ_nn
    have hϖ_cmp : ϖ₀ ≤ (Np₀.eval a) ^ 2 * ϖ :=
      frameVarpi_le_of_H1 hν23le ha5 hP8 hμ1 hlam_lo hlogP10 hNp₀_c0
        hprofC_s.1.1.2.1 (hNp_H1 s hs_s)
    have hϖ0_nn : 0 ≤ ϖ₀ := Real.rpow_nonneg (mul_nonneg (Np₀.eval_nonneg ha0.le) hP0.le) _
    have hϖ_pos : 0 < ϖ := lt_of_lt_of_le zero_lt_one hϖ_ge1
    set S_fr : ℝ := Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ
    have hS_fr_nn : 0 ≤ S_fr := by positivity
    -- Bound each of the 10 frame terms!
    -- (F1) `|c * psiFn j (D Vu) (D Vv)|`
    have hF1 : |c * Ss.psiFn j (dilOp Vu) (dilOp Vv)| ≤
        Ng.eval a * Nres.eval a * (1 + C_q * Npin6.eval a) * sp.frakC a * S_fr := by
      have hDW_j : |Ss.psiFn j (dilOp Wu) (dilOp Wv)| ≤ Nres.eval a * sp.CD.eval a * Δ := by
        have h1 := hframe_prep j hj (dilOp Wu) (dilOp Wv) hDW_meas.1 hDW_meas.2 hDWu_m hDWv_m
        have h2 := prepFnNorm_mono_K (a := a) (H := C.H) hP0 hP1 C.Kin_le_Kout hDW_fin
        have h3 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans hDW_prep) (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))
        refine h3.trans_eq ?_; field_simp [hP0.ne']
      have hDc_j : ∀ i ∈ centralModes, |Ss.psiFn j (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i))| ≤
          Nres.eval a * Npin6.eval a / P := fun i hi => by
        have hm := (hrowsC_s.1 i hi).2.2.2.2.2.2.2.2.2.2
        have hD := hDchi_m i hi
        have h1 := hframe_prep j hj (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) hm.1 hm.2.1 hD.1 hD.2.1
        have h2 : prepFnNorm a P C.H C.Jsp C.Kout (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) ≤
            prepFnNorm a P C.H C.Jsp C.Kin (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) :=
          prepFnNorm_mono_K hP0 hP1 C.Kin_le_Kout hD.2.2
        have h3 : prepFnNorm a P C.H C.Jsp C.Kin (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) ≤
            Npin6.eval a := (hpin6_s i hi).1
        calc |Ss.psiFn j (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i))|
            ≤ Nres.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) := h1
          _ ≤ Nres.eval a / P * Npin6.eval a :=
              mul_le_mul_of_nonneg_left (h2.trans h3) (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le)
          _ = Nres.eval a * Npin6.eval a / P := by ring
      have hDV_j : |Ss.psiFn j (dilOp Vu) (dilOp Vv)| ≤
          Nres.eval a * (1 + C_q * Npin6.eval a) * sp.frakC a * Δ := by
        rw [hpsi_DV j]
        have htri := abs_add3_le (Ss.psiFn j (dilOp Wu) (dilOp Wv))
          (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn j (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)))
          (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn j (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)))
        rw [abs_mul, abs_mul] at htri
        have hw := hDc_j .weak (by simp [centralModes])
        have ha' := hDc_j .amp (by simp [centralModes])
        have hsum_q : |ys.modeQ PF ρ χ F T hβ .weak| * |Ss.psiFn j (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak))| +
            |ys.modeQ PF ρ χ F T hβ .amp| * |Ss.psiFn j (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp))| ≤
            Nres.eval a * (C_q * Npin6.eval a) * Δ := by
          have h1 := mul_le_mul_of_nonneg_left hw (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
          have h2 := mul_le_mul_of_nonneg_left ha' (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
          have h3 : (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) * (Nres.eval a * Npin6.eval a / P) ≤
              (C_q * P * Δ) * (Nres.eval a * Npin6.eval a / P) :=
            mul_le_mul_of_nonneg_right hq_bd (by have := Nres.eval_nonneg ha0.le; have := Npin6.eval_nonneg ha0.le; positivity)
          have h4 : (C_q * P * Δ) * (Nres.eval a * Npin6.eval a / P) = Nres.eval a * (C_q * Npin6.eval a) * Δ := by
            field_simp [hP0.ne']
          linarith only [h1, h2, h3, h4]
        have hCD_fr : Nres.eval a * sp.CD.eval a * Δ ≤ Nres.eval a * sp.frakC a * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCD_le (Nres.eval_nonneg ha0.le)) hΔpos.le
        have hq_fr : Nres.eval a * (C_q * Npin6.eval a) * Δ ≤ Nres.eval a * (C_q * Npin6.eval a) * sp.frakC a * Δ := by
          have hnn : 0 ≤ Nres.eval a * (C_q * Npin6.eval a) * Δ := by
            have := Nres.eval_nonneg ha0.le; have := Npin6.eval_nonneg ha0.le; positivity
          exact (le_mul_of_one_le_right hnn hfrakC1).trans_eq (by ring)
        linarith only [htri, hDW_j, hsum_q, hCD_fr, hq_fr]
      rw [abs_mul]
      have hm := mul_le_mul hc_bd hDV_j (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
      have hΔ2_le : Δ ^ 2 ≤ S_fr := by unfold S_fr; linarith only [show 0 ≤ B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ by positivity]
      calc |c| * |Ss.psiFn j (dilOp Vu) (dilOp Vv)|
          ≤ Ng.eval a * Nres.eval a * (1 + C_q * Npin6.eval a) * sp.frakC a * Δ ^ 2 :=
            hm.trans_eq (by ring)
        _ ≤ Ng.eval a * Nres.eval a * (1 + C_q * Npin6.eval a) * sp.frakC a * S_fr :=
            mul_le_mul_of_nonneg_left hΔ2_le (by have := Ng.eval_nonneg ha0.le; have := Nres.eval_nonneg ha0.le; have := Npin6.eval_nonneg ha0.le; positivity)
    -- (F2) `|psiFn j nonlinExpU nonlinExpV|`
    have hF2 : |Ss.psiFn j (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
        Nres.eval a * Nburn.eval a * S_fr := by
      set hB : HSpace a := R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))
      have hbd := (hres_s (0, 0) (fun _ => 0) (fun _ => 0) hB measurable_const measurable_const
        (by filter_upwards [Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x hx; simpa only [Pi.zero_apply, Complex.ofReal_zero] using hx)
        (by filter_upwards [Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x hx; simpa only [Pi.zero_apply, Complex.ofReal_zero] using hx)).1 j hj
      have hobs1 : 1 ≤ R10.y0Norm Ds.ha Ds.prof P C.M (Ss.chiX2 j) + |Ss.pinCoeff j| + |Ss.eig j * Ss.kMode j| := by
        have hy0 : 0 ≤ R10.y0Norm Ds.ha Ds.prof P C.M (Ss.chiX2 j) := R10.y0Norm_nonneg Ds.ha Ds.prof P C.M _
        rw [hcj, abs_one]; linarith only [hy0, abs_nonneg (Ss.eig j * Ss.kMode j)]
      have h1 : ‖Ss.psi j (R10.burnSource ν Ds.prof hB)‖ ≤ Nres.eval a * ‖hB‖ :=
        (le_mul_of_one_le_right (norm_nonneg _) hobs1).trans hbd.2.2.2
      have h2 : |Ss.psiFn j (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤ Nres.eval a * ‖hB‖ := by
        unfold FiveModeData.psiFn; rw [hNexp_eq]; exact (Complex.abs_re_le_norm _).trans h1
      have h3 : ‖hB‖ ≤ Nburn.eval a * (Δ ^ 2 + B⁻¹) := (norm_toLpOU_le_xNorm a _).trans hburn_xN
      have hΔB_le : Δ ^ 2 + B⁻¹ ≤ S_fr := by
        unfold S_fr; linarith only [show 0 ≤ (e + μ) * √P + e * P * Δ + e * calS + ε * Δ by positivity]
      calc |Ss.psiFn j (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)|
          ≤ Nres.eval a * (Nburn.eval a * (Δ ^ 2 + B⁻¹)) := h2.trans (mul_le_mul_of_nonneg_left h3 (Nres.eval_nonneg ha0.le))
        _ = Nres.eval a * Nburn.eval a * (Δ ^ 2 + B⁻¹) := by ring
        _ ≤ Nres.eval a * Nburn.eval a * S_fr := mul_le_mul_of_nonneg_left hΔB_le (by have := Nres.eval_nonneg ha0.le; have := Nburn.eval_nonneg ha0.le; positivity)
    -- (F3) `|psiFn j nonlinCommU nonlinCommV|`
    have hF3 : |Ss.psiFn j (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| ≤
        2 * Npin.eval a * ϖ₀ * a * S_fr := by
      have hpin_j := hpin_all β hβ hβs_pin hprofCp_s.1 j hj (hprofCp_s.2.2 j hj_unst)
      have hnPhi_lo : 1 / 2 ≤ Ss.augYNormWithDeriv C_pin.M (Ss.PhiAug j) (((Ss.eig j * Ss.kMode j : ℝ) : ℂ)) := by
        have h := hpin_j.2.2.2.2.2.2.2.2.2.1; rw [hcj, abs_one] at h; exact h
      have hpsi_n : ‖Ss.psi j‖ ≤ 2 * Npin.eval a * ϖ₀ * a := by
        have h := hpin_j.2.2.2.2.2.2.2.2.2.2.2
        have h1 : (1 / 2) * ‖Ss.psi j‖ ≤ Npin.eval a * ϖ₀ * a / √P :=
          (mul_le_mul_of_nonneg_right hnPhi_lo (norm_nonneg _)).trans h
        have h2 : Npin.eval a * ϖ₀ * a / √P ≤ Npin.eval a * ϖ₀ * a :=
          div_le_self (by have := Npin.eval_nonneg ha0.le; positivity) hsqP1
        linarith only [h1, h2]
      have hpair_n : ‖(R10.toLpOU a (fun x => (nonlinCommU ν ρ χ F T ys x : ℂ)),
          R10.toLpOU a (fun x => (nonlinCommV ν ρ χ F T ys x : ℂ)))‖ ≤ B⁻¹ :=
        (norm_pair_toLpOU_le_x2Norm hcommU_m hcommV_m).trans hcomm_B
      have hB_le : B⁻¹ ≤ S_fr := by
        unfold S_fr; linarith only [show 0 ≤ Δ ^ 2 + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ by positivity]
      calc |Ss.psiFn j (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)|
          ≤ ‖Ss.psi j (R10.toLpOU a (fun x => (nonlinCommU ν ρ χ F T ys x : ℂ)),
              R10.toLpOU a (fun x => (nonlinCommV ν ρ χ F T ys x : ℂ)))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Ss.psi j‖ * ‖(R10.toLpOU a (fun x => (nonlinCommU ν ρ χ F T ys x : ℂ)),
              R10.toLpOU a (fun x => (nonlinCommV ν ρ χ F T ys x : ℂ)))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * Npin.eval a * ϖ₀ * a) * B⁻¹ := mul_le_mul hpsi_n hpair_n (norm_nonneg _) (by have := Npin.eval_nonneg ha0.le; positivity)
        _ ≤ 2 * Npin.eval a * ϖ₀ * a * S_fr := mul_le_mul_of_nonneg_left hB_le (by have := Npin.eval_nonneg ha0.le; positivity)
    -- (F4 + F6) `|e * psiFn j (refF0U - refSdotU) (-refSdotV)| + |ε * psiFn j 0 (ys.yh)|`
    have hF46 : |e * Ss.psiFn j (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
        |ε * Ss.psiFn j (fun _ => 0) (ys.yh ν)| ≤ 4 * Nres.eval a * Nprof.eval a * S_fr := by
      have hF0_j : |Ss.psiFn j (refF0U ν β) (fun _ => 0)| ≤ Nres.eval a * Nprof.eval a * √P := by
        have h1 := hframe_prep j hj (refF0U ν β) (fun _ => 0) hF0_sm.continuous.measurable measurable_const hprof_m.2.2.2.2.2.2.1 h0_m
        exact (h1.trans (mul_le_mul_of_nonneg_left hprep_F0 (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))).trans_eq (by field_simp [hP0.ne'])
      have hSd_j : |Ss.psiFn j (refSdotU ν β) (refSdotV ν β)| ≤ Nres.eval a * Nprof.eval a * √P := by
        have h1 := hframe_prep j hj (refSdotU ν β) (refSdotV ν β) hSdU_meas hSdV_meas hSdU_m hSdV_m
        exact (h1.trans (mul_le_mul_of_nonneg_left hprep_Sd (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))).trans_eq (by field_simp [hP0.ne'])
      have hyh_j : |Ss.psiFn j (fun _ => 0) (ys.yh ν)| ≤ Nres.eval a * Nprof.eval a * √P := by
        have h1 := hframe_prep j hj (fun _ => 0) (ys.yh ν) measurable_const hyh_meas h0_m hyh_m
        exact (h1.trans (mul_le_mul_of_nonneg_left hprep_yh (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))).trans_eq (by field_simp [hP0.ne'])
      have h4 : |e * Ss.psiFn j (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| ≤
          2 * Nres.eval a * Nprof.eval a * ((e + μ) * √P) := by
        rw [abs_mul, abs_of_nonneg he_nn, hpsi_F0Sd j]
        have hsub := (abs_sub _ _).trans (add_le_add hF0_j hSd_j)
        have h1 := mul_le_mul_of_nonneg_left hsub he_nn
        have he_le : e ≤ e + μ := by linarith only [hμ0]
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_le (show 0 ≤ 2 * Nres.eval a * Nprof.eval a by have := Nres.eval_nonneg ha0.le; have := Nprof.eval_nonneg ha0.le; positivity)) hsqP0.le
        linarith only [h1, h2]
      have h6 : |ε * Ss.psiFn j (fun _ => 0) (ys.yh ν)| ≤ 2 * Nres.eval a * Nprof.eval a * ((e + μ) * √P) := by
        rw [abs_mul, abs_of_nonneg hε_nn]
        exact (mul_le_mul hε_le hyh_j (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hsq_le : (e + μ) * √P ≤ S_fr := by
        unfold S_fr; linarith only [show 0 ≤ Δ ^ 2 + B⁻¹ + e * P * Δ + e * calS + ε * Δ by positivity]
      have hsum : 4 * Nres.eval a * Nprof.eval a * ((e + μ) * √P) ≤ 4 * Nres.eval a * Nprof.eval a * S_fr :=
        mul_le_mul_of_nonneg_left hsq_le (by have := Nres.eval_nonneg ha0.le; have := Nprof.eval_nonneg ha0.le; positivity)
      linarith only [h4, h6, hsum]
    -- (F5) `|μ * psiFn j Vu 0|`
    have hF5 : |μ * Ss.psiFn j Vu (fun _ => 0)| ≤
        Nres.eval a * (2 + Npair.eval a + 17 + C_q * Nrows.eval a) * sp.frakC a * S_fr := by
      have hWu_j : |Ss.psiFn j Wu (fun _ => 0)| ≤
          Nres.eval a * (2 + Npair.eval a + 17) * sp.frakC a * √P := by
        have h1 := hframe_prep j hj Wu (fun _ => 0) hWu_c.measurable measurable_const hWu_m h0_m
        have h2 := prepFnNorm_mono_K (a := a) (H := C.H) hP0 hP1 C.Kin_le_Kout hWu_fin
        have hcoef : 2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a + 17 * sp.CP.eval a ≤
            (2 + Npair.eval a + 17) * sp.frakC a := by
          have hNp := Npair.eval_nonneg ha0.le
          have hm := mul_le_mul_of_nonneg_right hK_le hNp
          linarith only [hXstar_le, hm, hCP_le]
        have hΔP : P * √P * Δ ≤ P * √P := mul_le_of_le_one_right (by positivity) hΔ_le1
        have h3 : prepFnNorm a P C.H C.Jsp C.Kout Wu (fun _ => 0) ≤
            (2 + Npair.eval a + 17) * sp.frakC a * (P * √P) :=
          (h2.trans hWu_prep).trans (mul_le_mul hcoef hΔP (by positivity) (by have := Npair.eval_nonneg ha0.le; positivity))
        exact (h1.trans (mul_le_mul_of_nonneg_left h3 (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))).trans_eq (by field_simp [hP0.ne'])
      have hchi_j : ∀ i ∈ centralModes, |Ss.psiFn j (Ss.chiU i) (fun _ => 0)| ≤
          Nres.eval a * Nrows.eval a / √P := fun i hi => by
        have hr := hrowsC_s.1 i hi
        have h1 := hframe_prep j hj (Ss.chiU i) (fun _ => 0) hr.2.2.2.2.2.2.2.1 measurable_const (hchiU_m i hi) h0_m
        have h2 : prepFnNorm a P C.H C.Jsp C.Kout (Ss.chiU i) (fun _ => 0) ≤ Nrows.eval a * √P := hr.2.2.2.2.2.2.2.2.2.1
        refine (h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))).trans_eq ?_
        calc Nres.eval a / P * (Nrows.eval a * √P) = Nres.eval a * Nrows.eval a / (P / √P) := by field_simp [hP0.ne', hsqP0.ne']
          _ = Nres.eval a * Nrows.eval a / √P := by rw [hP_div_sqP]
      have hVu_j : |Ss.psiFn j Vu (fun _ => 0)| ≤
          Nres.eval a * (2 + Npair.eval a + 17 + C_q * Nrows.eval a) * sp.frakC a * √P := by
        rw [hpsi_Vu0 j]
        have htri := abs_add3_le (Ss.psiFn j Wu (fun _ => 0))
          (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn j (Ss.chiU .weak) (fun _ => 0))
          (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn j (Ss.chiU .amp) (fun _ => 0))
        rw [abs_mul, abs_mul] at htri
        have hw := hchi_j .weak (by simp [centralModes])
        have ha' := hchi_j .amp (by simp [centralModes])
        have hq_sum : |ys.modeQ PF ρ χ F T hβ .weak| * |Ss.psiFn j (Ss.chiU .weak) (fun _ => 0)| +
            |ys.modeQ PF ρ χ F T hβ .amp| * |Ss.psiFn j (Ss.chiU .amp) (fun _ => 0)| ≤
            Nres.eval a * (C_q * Nrows.eval a) * sp.frakC a * √P := by
          have h1 := mul_le_mul_of_nonneg_left hw (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
          have h2 := mul_le_mul_of_nonneg_left ha' (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
          have h3 : (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) * (Nres.eval a * Nrows.eval a / √P) ≤
              (C_q * P * Δ) * (Nres.eval a * Nrows.eval a / √P) :=
            mul_le_mul_of_nonneg_right hq_bd (by have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity)
          have h4 : (C_q * P * Δ) * (Nres.eval a * Nrows.eval a / √P) ≤
              (C_q * P) * (Nres.eval a * Nrows.eval a / √P) := by
            have hPΔ : C_q * P * Δ ≤ C_q * P := mul_le_of_le_one_right (by positivity) hΔ_le1
            exact mul_le_mul_of_nonneg_right hPΔ (by have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity)
          have h5 : (C_q * P) * (Nres.eval a * Nrows.eval a / √P) = Nres.eval a * (C_q * Nrows.eval a) * √P := by
            calc (C_q * P) * (Nres.eval a * Nrows.eval a / √P)
                = Nres.eval a * (C_q * Nrows.eval a) * (P / √P) := by ring
              _ = Nres.eval a * (C_q * Nrows.eval a) * √P := by rw [hP_div_sqP]
          have h6 : Nres.eval a * (C_q * Nrows.eval a) * √P ≤ Nres.eval a * (C_q * Nrows.eval a) * sp.frakC a * √P := by
            have hnn : 0 ≤ Nres.eval a * (C_q * Nrows.eval a) * √P := by
              have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity
            exact (le_mul_of_one_le_right hnn hfrakC1).trans_eq (by ring)
          linarith only [h1, h2, h3, h4, h5, h6]
        linarith only [htri, hWu_j, hq_sum]
      rw [abs_mul, abs_of_pos hμ0]
      have hμsq : μ * √P ≤ S_fr := by
        unfold S_fr; linarith only [show 0 ≤ Δ ^ 2 + B⁻¹ + e * √P + e * P * Δ + e * calS + ε * Δ by positivity]
      calc μ * |Ss.psiFn j Vu (fun _ => 0)|
          ≤ Nres.eval a * (2 + Npair.eval a + 17 + C_q * Nrows.eval a) * sp.frakC a * (μ * √P) :=
            (mul_le_mul_of_nonneg_left hVu_j hμ0.le).trans_eq (by ring)
        _ ≤ Nres.eval a * (2 + Npair.eval a + 17 + C_q * Nrows.eval a) * sp.frakC a * S_fr :=
            mul_le_mul_of_nonneg_left hμsq (by have := Nres.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity)
    -- (F7) `|(ys.b * e) * psiFn j refFaDotU refFaDotV|`
    have hF7 : |(ys.b * e) * Ss.psiFn j (refFaDotU ν β) (refFaDotV ν β)| ≤
        Ng.eval a * Nres.eval a * Nrows.eval a * S_fr := by
      have h1 := hframe_prep j hj (refFaDotU ν β) (refFaDotV ν β) hrowsC_s.2.2.2.1 hrowsC_s.2.2.2.2.1
        hprof_m.2.2.1 hprof_m.2.2.2.1
      have h2 : prepFnNorm a P C.H C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) ≤ Nrows.eval a * P ^ 2 :=
        hrowsC_s.2.2.2.2.2.2.1
      have h3 : |Ss.psiFn j (refFaDotU ν β) (refFaDotV ν β)| ≤ Nres.eval a * Nrows.eval a * P :=
        (h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))).trans_eq (by field_simp [hP0.ne'])
      rw [abs_mul, abs_mul, abs_of_nonneg he_nn]
      have hbe : |ys.b| * e ≤ Ng.eval a * Δ * e := mul_le_mul_of_nonneg_right hb_bd he_nn
      have hm := mul_le_mul hbe h3 (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
      have hePΔ : e * P * Δ ≤ S_fr := by
        unfold S_fr; linarith only [show 0 ≤ Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * calS + ε * Δ by positivity]
      exact (hm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hePΔ
        (by have := Ng.eval_nonneg ha0.le; have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity))
    -- (F8) `|(ys.b * (2 * hs_d - ε)) * psiFn j refFaU refFaV|`
    have hF8 : |(ys.b * (2 * hs_d - ε)) * Ss.psiFn j (refFaU ν β) (refFaV ν β)| ≤
        Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Nrows.eval a * S_fr := by
      have hFa_j : |Ss.psiFn j (refFaU ν β) (refFaV ν β)| ≤ Nrows.eval a := hrowsC_s.2.2.2.2.2.2.2 j hj
      have h2hs : |2 * hs_d - ε| ≤ (4 * a * Ng.eval a + 2 * Ng.eval a) * Δ + ε := by
        have h1 := abs_sub (2 * hs_d) ε
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hε_nn] at h1
        have h2 := mul_le_mul_of_nonneg_left hhs_bd (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [h1, h2]
      have hprod : |ys.b| * |2 * hs_d - ε| ≤ Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * S_fr := by
        have hm := mul_le_mul hb_bd h2hs (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
        have hΔ2 : Δ ^ 2 ≤ S_fr := by unfold S_fr; linarith only [show 0 ≤ B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ by positivity]
        have hεΔ : ε * Δ ≤ S_fr := by unfold S_fr; linarith only [show 0 ≤ Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + e * calS by positivity]
        have hstep : Ng.eval a * Δ * ((4 * a * Ng.eval a + 2 * Ng.eval a) * Δ + ε) =
            Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * Δ ^ 2 + Ng.eval a * (ε * Δ) := by ring
        have h1 : Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * Δ ^ 2 ≤
            Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * S_fr :=
          mul_le_mul_of_nonneg_left hΔ2 (by have := Ng.eval_nonneg ha0.le; positivity)
        have h2 : Ng.eval a * (ε * Δ) ≤ Ng.eval a * S_fr := mul_le_mul_of_nonneg_left hεΔ (Ng.eval_nonneg ha0.le)
        linarith only [hm, hstep, h1, h2]
      rw [abs_mul, abs_mul]
      exact (mul_le_mul hprod hFa_j (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)).trans_eq (by ring)
    -- (F9) `|psiFn j cutResU' cutResV'|`
    have hF9 : |Ss.psiFn j (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| ≤
        Nres.eval a * S_fr := by
      have h1 := hframe_prep j hj _ _ hcutRes_meas.1 hcutRes_meas.2 hcutResU_m hcutResV_m
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hcutRes_prep (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))
      have h3 : Nres.eval a / P * B⁻¹ ≤ Nres.eval a * B⁻¹ :=
        mul_le_mul_of_nonneg_right (div_le_self (Nres.eval_nonneg ha0.le) hP1) (inv_nonneg.mpr hBpos.le)
      have hB_le : B⁻¹ ≤ S_fr := by
        unfold S_fr; linarith only [show 0 ≤ Δ ^ 2 + (e + μ) * √P + e * P * Δ + e * calS + ε * Δ by positivity]
      exact (h2.trans h3).trans (mul_le_mul_of_nonneg_left hB_le (Nres.eval_nonneg ha0.le))
    -- (F10) `|e * (q_w * psiFn j (phiDot .weak) + q_a * psiFn j (phiDot .amp))|`
    have hF10 : |e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn j (phiDotU PF β .weak) (phiDotV PF β .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn j (phiDotU PF β .amp) (phiDotV PF β .amp))| ≤
        C_q * Nres.eval a * Nrows.eval a * S_fr := by
      have hpd_j : ∀ i ∈ centralModes, |Ss.psiFn j (phiDotU PF β i) (phiDotV PF β i)| ≤
          Nres.eval a * Nrows.eval a := fun i hi => by
        rw [hpsi_projPhiDot j hj_unst i hi]
        have hr := hrowsC_s.1 i hi
        have hproj_m : MemLp (fun x => (projPhiDotU PF β hβ i x : ℂ)) 2 (ouMeasure a) ∧
            MemLp (fun x => (projPhiDotV PF β hβ i x : ℂ)) 2 (ouMeasure a) := by
          have hequ : projPhiDotU PF β hβ i = fun x =>
              (phiDotU PF β i x - Ss.psiFn .weak (phiDotU PF β i) (phiDotV PF β i) * Ss.phiU .weak x) -
                Ss.psiFn .amp (phiDotU PF β i) (phiDotV PF β i) * Ss.phiU .amp x := by
            funext x; unfold projPhiDotU centralModes; dsimp only; rw [Finset.sum_pair (by decide)]; ring
          have heqv : projPhiDotV PF β hβ i = fun x =>
              (phiDotV PF β i x - Ss.psiFn .weak (phiDotU PF β i) (phiDotV PF β i) * Ss.phiV .weak x) -
                Ss.psiFn .amp (phiDotU PF β i) (phiDotV PF β i) * Ss.phiV .amp x := by
            funext x; unfold projPhiDotV centralModes; dsimp only; rw [Finset.sum_pair (by decide)]; ring
          rw [hequ, heqv]
          exact ⟨hsub_m (hsub_m hr.1 (hsmul_m _ hphi_w.1)) (hsmul_m _ hphi_a.1),
            hsub_m (hsub_m hr.2.1 (hsmul_m _ hphi_w.2)) (hsmul_m _ hphi_a.2)⟩
        have h1 := hframe_prep j hj _ _ hr.2.2.1 hr.2.2.2.1 hproj_m.1 hproj_m.2
        have h2 : prepFnNorm a P C.H C.Jsp C.Kout (projPhiDotU PF β hβ i) (projPhiDotV PF β hβ i) ≤ Nrows.eval a * √P :=
          hr.2.2.2.2.2.1
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nres.eval_nonneg ha0.le) hP0.le))
        have h4 : Nres.eval a / P * (Nrows.eval a * √P) = Nres.eval a * Nrows.eval a / √P := by
          calc Nres.eval a / P * (Nrows.eval a * √P) = Nres.eval a * Nrows.eval a / (P / √P) := by field_simp [hP0.ne', hsqP0.ne']
            _ = Nres.eval a * Nrows.eval a / √P := by rw [hP_div_sqP]
        rw [h4] at h3
        exact h3.trans (div_le_self (by have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity) hsqP1)
      rw [abs_mul, abs_of_nonneg he_nn]
      have htri := abs_add_le (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn j (phiDotU PF β .weak) (phiDotV PF β .weak))
        (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn j (phiDotU PF β .amp) (phiDotV PF β .amp))
      rw [abs_mul, abs_mul] at htri
      have hw := mul_le_mul_of_nonneg_left (hpd_j .weak (by simp [centralModes])) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
      have ha' := mul_le_mul_of_nonneg_left (hpd_j .amp (by simp [centralModes])) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
      have hsum := mul_le_mul_of_nonneg_right hq_bd
        (show 0 ≤ Nres.eval a * Nrows.eval a by have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity)
      have hinner : |ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn j (phiDotU PF β .weak) (phiDotV PF β .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn j (phiDotU PF β .amp) (phiDotV PF β .amp)| ≤
          C_q * Nres.eval a * Nrows.eval a * (P * Δ) := by
        calc |ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn j (phiDotU PF β .weak) (phiDotV PF β .weak) +
              ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn j (phiDotU PF β .amp) (phiDotV PF β .amp)|
            ≤ (C_q * P * Δ) * (Nres.eval a * Nrows.eval a) := by linarith only [htri, hw, ha', hsum]
          _ = C_q * Nres.eval a * Nrows.eval a * (P * Δ) := by ring
      have hePΔ : e * P * Δ ≤ S_fr := by
        unfold S_fr; linarith only [show 0 ≤ Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * calS + ε * Δ by positivity]
      exact ((mul_le_mul_of_nonneg_left hinner he_nn).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hePΔ (by have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity))
    -- (F11) `|e * modeLdotSjR PF β hβ j Ru Rv|` via `uc8_E3frame_of_continuous` on `C_E3`
    have hF11 : |e * modeLdotSjR PF β hβ j Ru Rv| ≤ 2 * NE3.eval a * (6 + 18) * ϖ₀ * sp.frakC a * S_fr := by
      have hR_fin_E3 : IsPrepFinite P C_E3.Jsp C_E3.Kin Ru Rv :=
        ⟨hR_fin.1, let ⟨M₂, hM₂⟩ := hR_fin.2; ⟨M₂, fun x hx =>
          hM₂ x ((cutPoint_mono hP1 (enlargeCuts_Kin_ge_self C KE3)).trans hx)⟩⟩
      have hE3 := hE3_all β hβ hβs_E3 hprofCe_s.1 hprofCe_s.2.1 j hj (hprofCe_s.2.2 j hj_unst)
        Ru Rv hRu_c hRv_c pRu pRv hR_fin_E3 hR_cent
      -- `1 / 2 ≤ nPhi_E3` directly from `R10.y0C2Norm ≥ ‖k_j‖ = P / (λ_j + P) ≥ 1 / 2`!
      have hnPhi_E3 : 1 / 2 ≤ Ss.augYNormWithDeriv C_E3.M (Ss.PhiAug j) (((Ss.eig j * Ss.kMode j : ℝ) : ℂ)) := by
        have h1 : |Ss.kMode j| ≤ Ss.augYNormWithDeriv C_E3.M (Ss.PhiAug j) (((Ss.eig j * Ss.kMode j : ℝ) : ℂ)) := by
          unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
          have hy0 : 0 ≤ R10.y0Norm Ds.ha Ds.prof P C_E3.M (Ss.PhiAug j).1 := R10.y0Norm_nonneg _ _ _ _ _
          have hk' : 0 ≤ ‖(((Ss.eig j * Ss.kMode j : ℝ) : ℂ))‖ := norm_nonneg _
          have hk : ‖(Ss.PhiAug j).2‖ = |Ss.kMode j| := by
            change ‖(Ss.kMode j : ℂ)‖ = |Ss.kMode j|; rw [Complex.norm_real, Real.norm_eq_abs]
          linarith only [hy0, hk', hk]
        have hk_ge : 1 / 2 ≤ Ss.kMode j := by
          unfold FiveModeData.kMode; rw [hcj, mul_one]
          have hden_pos : 0 < Ss.eig j + P := by linarith only [hlam_lo, ha0, hP0]
          have hden_le : Ss.eig j + P ≤ 2 * P := by
            have ha_le_P : (11 / 5) * a ≤ P := by
              have hexp1 : 1 + a / 4 ≤ Real.exp (a / 4) := by linarith only [Real.add_one_le_exp (a / 4)]
              have hexp2 : (1 + a / 4) ^ 2 ≤ Real.exp (a / 2) := by
                calc (1 + a / 4) ^ 2 ≤ Real.exp (a / 4) ^ 2 := pow_le_pow_left₀ (by linarith only [ha5]) hexp1 2
                  _ = Real.exp (a / 4 + a / 4) := by rw [sq, ← Real.exp_add]
                  _ = Real.exp (a / 2) := by ring_nf
              have hP_exp : Real.exp (a / 2) ≤ P := hsc_s.2.2.2.2.2.2.2.1
              nlinarith only [ha5, hexp2, hP_exp]
            linarith only [hlam_hi, ha_le_P]
          rw [le_div_iff₀ hden_pos]; linarith only [hden_le]
        exact hk_ge.trans ((le_abs_self _).trans h1)
      have hprep_E3 : prepFnNorm a P C_E3.H C_E3.Jsp C_E3.Kin Ru Rv / √P ≤
          18 * sp.frakC a * calS := by
        have hm := prepFnNorm_mono_K (a := a) (H := C_E3.H) hP0 hP1 (enlargeCuts_Kin_ge_self C KE3) hR_fin
        have h1 : prepFnNorm a P C_E3.H C_E3.Jsp C_E3.Kin Ru Rv / √P ≤ (sp.Xstar.eval a + 17 * sp.CP.eval a) * calS :=
          (div_le_div_of_nonneg_right hm hsqP0.le).trans hR_prep_div
        have h2 : sp.Xstar.eval a + 17 * sp.CP.eval a ≤ 18 * sp.frakC a := by linarith only [hXstar_le, hCP_le]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hcalS_pos.le)
      have hwx2_6 : x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) ≤ 6 * sp.frakC a * calS :=
        hR_wx2.trans (mul_le_mul_of_nonneg_right (by linarith only [hXstar_le, hCP_le]) hcalS_pos.le)
      have hLdot : |modeLdotSjR PF β hβ j Ru Rv| ≤ 2 * NE3.eval a * (6 + 18) * ϖ₀ * sp.frakC a * calS := by
        have h1 : (1 / 2) * |modeLdotSjR PF β hβ j Ru Rv| ≤
            NE3.eval a * ϖ₀ * (6 * sp.frakC a * calS + 18 * sp.frakC a * calS) :=
          ((mul_le_mul_of_nonneg_right hnPhi_E3 (abs_nonneg _)).trans hE3).trans
            (mul_le_mul_of_nonneg_left (add_le_add hwx2_6 hprep_E3) (mul_nonneg (NE3.eval_nonneg ha0.le) hϖ0_nn))
        linarith only [h1]
      rw [abs_mul, abs_of_nonneg he_nn]
      have heS : e * calS ≤ S_fr := by
        unfold S_fr; linarith only [show 0 ≤ Δ ^ 2 + B⁻¹ + (e + μ) * √P + e * P * Δ + ε * Δ by positivity]
      exact ((mul_le_mul_of_nonneg_left hLdot he_nn).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left heS (show 0 ≤ 2 * NE3.eval a * (6 + 18) * ϖ₀ * sp.frakC a by have := NE3.eval_nonneg ha0.le; positivity))
    -- Combine all 10 frame bounds!
    have hlift_plain : ∀ {X : ℝ}, 0 ≤ X → X * S_fr ≤ X * (Np₀.eval a) ^ 2 * ϖ * sp.frakC a * a * S_fr := fun hX => by
      have h1 : 1 ≤ (Np₀.eval a) ^ 2 * ϖ * sp.frakC a * a := by
        have hsq1 : 1 ≤ (Np₀.eval a) ^ 2 := by nlinarith only [hNp0_ge1]
        have h2 := mul_le_mul hsq1 hϖ_ge1 zero_le_one (by positivity)
        have h3 := mul_le_mul h2 hfrakC1 zero_le_one (by positivity)
        have h4 := mul_le_mul h3 ha1 zero_le_one (by positivity)
        linarith only [h4]
      exact (le_mul_of_one_le_right (mul_nonneg hX hS_fr_nn) h1).trans_eq (by ring)
    have hlift_fr : ∀ {X : ℝ}, 0 ≤ X → X * sp.frakC a * S_fr ≤ X * (Np₀.eval a) ^ 2 * ϖ * sp.frakC a * a * S_fr := fun hX => by
      have h1 : 1 ≤ (Np₀.eval a) ^ 2 * ϖ * a := by
        have hsq1 : 1 ≤ (Np₀.eval a) ^ 2 := by nlinarith only [hNp0_ge1]
        have h2 := mul_le_mul hsq1 hϖ_ge1 zero_le_one (by positivity)
        have h3 := mul_le_mul h2 ha1 zero_le_one (by positivity)
        linarith only [h3]
      exact (le_mul_of_one_le_right (by positivity) h1).trans_eq (by ring)
    have hlift_ϖ0a : ∀ {X : ℝ}, 0 ≤ X → X * ϖ₀ * a * S_fr ≤ X * (Np₀.eval a) ^ 2 * ϖ * sp.frakC a * a * S_fr := fun {X} hX => by
      have h1 : X * ϖ₀ * a * S_fr ≤ X * ((Np₀.eval a) ^ 2 * ϖ) * a * S_fr :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖ_cmp hX) ha0.le) hS_fr_nn
      exact h1.trans ((le_mul_of_one_le_right (by positivity) hfrakC1).trans_eq (by ring))
    have hlift_ϖ0fr : ∀ {X : ℝ}, 0 ≤ X → X * ϖ₀ * sp.frakC a * S_fr ≤ X * (Np₀.eval a) ^ 2 * ϖ * sp.frakC a * a * S_fr := fun {X} hX => by
      have h1 : X * ϖ₀ * sp.frakC a * S_fr ≤ X * ((Np₀.eval a) ^ 2 * ϖ) * sp.frakC a * S_fr :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖ_cmp hX) (show 0 ≤ sp.frakC a by positivity)) hS_fr_nn
      exact h1.trans ((le_mul_of_one_le_right (by positivity) ha1).trans_eq (by ring))
    have hF_split : uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j =
        c * Ss.psiFn j (dilOp Vu) (dilOp Vv) +
        Ss.psiFn j (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
        Ss.psiFn j (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
        e * Ss.psiFn j (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) -
        μ * Ss.psiFn j Vu (fun _ => 0) +
        ε * Ss.psiFn j (fun _ => 0) (ys.yh ν) +
        (ys.b * e) * Ss.psiFn j (refFaDotU ν β) (refFaDotV ν β) +
        (ys.b * (2 * hs_d - ε)) * Ss.psiFn j (refFaU ν β) (refFaV ν β) +
        Ss.psiFn j (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) -
        e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn j (phiDotU PF β .weak) (phiDotV PF β .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn j (phiDotU PF β .amp) (phiDotV PF β .amp)) +
        e * modeLdotSjR PF β hβ j Ru Rv := by
      unfold uc8ForcingFrame uc8PsiHNat centralModes
      dsimp only [ys, β, Ds, Ss, Ru, Rv]
      rw [hcj, one_mul, Finset.sum_pair (by decide), hpsi_split j]
    have hF_tri : |uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j| ≤
        |c * Ss.psiFn j (dilOp Vu) (dilOp Vv)| +
        |Ss.psiFn j (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| +
        |Ss.psiFn j (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| +
        (|e * Ss.psiFn j (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
          |ε * Ss.psiFn j (fun _ => 0) (ys.yh ν)|) +
        |μ * Ss.psiFn j Vu (fun _ => 0)| +
        |(ys.b * e) * Ss.psiFn j (refFaDotU ν β) (refFaDotV ν β)| +
        |(ys.b * (2 * hs_d - ε)) * Ss.psiFn j (refFaU ν β) (refFaV ν β)| +
        |Ss.psiFn j (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| +
        |e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn j (phiDotU PF β .weak) (phiDotV PF β .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn j (phiDotU PF β .amp) (phiDotV PF β .amp))| +
        |e * modeLdotSjR PF β hβ j Ru Rv| := by
      rw [hF_split]
      exact abs_sum11_le _ _ _ _ _ _ _ _ _ _ _
    have hF_sum : |uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j| ≤
        K_dom * a ^ D_dom * (Np₀.eval a) ^ 2 * ϖ * sp.frakC a * a * S_fr := by
      have c1 := hF1.trans (hlift_fr (by have := Ng.eval_nonneg ha0.le; have := Nres.eval_nonneg ha0.le; have := Npin6.eval_nonneg ha0.le; positivity))
      have c2 := hF2.trans (hlift_plain (by have := Nres.eval_nonneg ha0.le; have := Nburn.eval_nonneg ha0.le; positivity))
      have c3 := hF3.trans (hlift_ϖ0a (by have := Npin.eval_nonneg ha0.le; positivity))
      have c4 := hF46.trans (hlift_plain (by have := Nres.eval_nonneg ha0.le; have := Nprof.eval_nonneg ha0.le; positivity))
      have c5 := hF5.trans (hlift_fr (by have := Nres.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity))
      have c6 := hF7.trans (hlift_plain (by have := Ng.eval_nonneg ha0.le; have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity))
      have c7 := hF8.trans (hlift_plain (by have := Ng.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity))
      have c8 := hF9.trans (hlift_plain (Nres.eval_nonneg ha0.le))
      have c9 := hF10.trans (hlift_plain (by have := Nres.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity))
      have c10 := hF11.trans (hlift_ϖ0fr (by have := NE3.eval_nonneg ha0.le; positivity))
      have hfac := mul_le_mul_of_nonneg_right hdom_fr (show 0 ≤ (Np₀.eval a) ^ 2 * ϖ * sp.frakC a * a * S_fr by positivity)
      linarith only [hF_tri, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hfac]
    have htarget_eq : (N.eval a * ϖ * P ^ (omega0 ρ) *
        (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε)) * sp.frakC a * a * Δb =
        N.eval a * ϖ * sp.frakC a * a * S_fr := by
      have hPω : P ^ (omega0 ρ) * Δb = Δ := by
        unfold Δb deltaFlat
        rw [show P ^ (omega0 ρ) * (Δ * P ^ (-(omega0 ρ))) = Δ * (P ^ (omega0 ρ) * P ^ (-(omega0 ρ))) by ring,
          ← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
      have hinner : (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * Δ = S_fr := by
        unfold S_fr; field_simp [hΔpos.ne', hBpos.ne']
      calc (N.eval a * ϖ * P ^ (omega0 ρ) *
            (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε)) * sp.frakC a * a * Δb
          = N.eval a * ϖ * sp.frakC a * a *
              ((Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * (P ^ (omega0 ρ) * Δb)) := by ring
        _ = N.eval a * ϖ * sp.frakC a * a * S_fr := by rw [hPω, hinner]
    change |uc8ForcingFrame PF ρ χ F T y (Icc s₀ s₁) s hβ j| ≤
      (N.eval a * ϖ * P ^ (omega0 ρ) *
        (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε)) * sp.frakC a * a * Δb
    rw [htarget_eq]
    have hmul := mul_le_mul_of_nonneg_right hN_ge_dom_Np0 (show 0 ≤ ϖ * sp.frakC a * a * S_fr by positivity)
    linarith only [hF_sum, hmul]
  · -- PART 2: Fast forcing `uc8ForcingFast`
    set S_fa : ℝ := P * Δ ^ 2 + P * B⁻¹ + (e + μ) * P + e * P * Δ + e * calS
    have hS_fa_nn : 0 ≤ S_fa := by positivity
    have hfast_x2 : ∀ (gu gv : ℝ → ℝ), MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure a) →
        MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure a) →
        |Ss.psiFn .fast gu gv| ≤ C0 * x2Norm a gu gv := fun gu gv hlu hlv => by
      have h1 : |Ss.psiFn .fast gu gv| ≤ ‖Ss.psi .fast (R10.toLpOU a (fun x => (gu x : ℂ)),
          R10.toLpOU a (fun x => (gv x : ℂ)))‖ := Complex.abs_re_le_norm _
      have h2 := ContinuousLinearMap.le_opNorm (Ss.psi .fast)
        (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ)))
      have h3 := mul_le_mul hpsi_f_C0 (norm_pair_toLpOU_le_x2Norm hlu hlv) (norm_nonneg _) hC0.le
      exact h1.trans (h2.trans h3)
    -- (G1) `|c * psiFn .fast (D Vu) (D Vv)|`
    have hG1 : |c * Ss.psiFn .fast (dilOp Vu) (dilOp Vv)| ≤
        C0 * Ng.eval a * (1 + C_q * Npin60.eval a) * sp.frakC a * S_fa := by
      have hDW_x2 : x2Norm a (dilOp Wu) (dilOp Wv) ≤ sp.frakC a * P * Δ := by
        have h1 := (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKin0 (dilOp Wu) (dilOp Wv)).trans hDW_prep
        have h2 : x2Norm a (dilOp Wu) (dilOp Wv) ≤ sp.CD.eval a * √P * Δ := by
          refine ((le_div_iff₀' hsqP0).mpr h1).trans_eq ?_
          calc sp.CD.eval a * P * Δ / √P = sp.CD.eval a * (P / √P) * Δ := by ring
            _ = sp.CD.eval a * √P * Δ := by rw [hP_div_sqP]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul hCD_le hsqP_le_P hsqP0.le (by positivity)) hΔpos.le
        exact h2.trans h3
      have hDchi_x2 : ∀ i ∈ centralModes, x2Norm a (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) ≤ Npin60.eval a := fun i hi => by
        have h := (hpin6_s i hi).2.1
        have hfun : x2Norm a (fun x => (1 + x) ^ 0 * dilOp (Ss.chiU i) x) (fun x => (1 + x) ^ 0 * dilOp (Ss.chiV i) x) =
            x2Norm a (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) := by simp [pow_zero, one_mul]
        rw [hfun] at h
        exact h.trans (div_le_self (Npin60.eval_nonneg ha0.le) hsqP1)
      have hDV_f : |Ss.psiFn .fast (dilOp Vu) (dilOp Vv)| ≤ C0 * (1 + C_q * Npin60.eval a) * sp.frakC a * P * Δ := by
        rw [hpsi_DV .fast]
        have htri := abs_add3_le (Ss.psiFn .fast (dilOp Wu) (dilOp Wv))
          (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)))
          (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)))
        rw [abs_mul, abs_mul] at htri
        have h0 := (hfast_x2 _ _ hDWu_m hDWv_m).trans (mul_le_mul_of_nonneg_left hDW_x2 hC0.le)
        have hw := (hfast_x2 _ _ (hDchi_m .weak (by simp [centralModes])).1 (hDchi_m .weak (by simp [centralModes])).2.1).trans
          (mul_le_mul_of_nonneg_left (hDchi_x2 .weak (by simp [centralModes])) hC0.le)
        have ha' := (hfast_x2 _ _ (hDchi_m .amp (by simp [centralModes])).1 (hDchi_m .amp (by simp [centralModes])).2.1).trans
          (mul_le_mul_of_nonneg_left (hDchi_x2 .amp (by simp [centralModes])) hC0.le)
        have hq1 := mul_le_mul_of_nonneg_left hw (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
        have hq2 := mul_le_mul_of_nonneg_left ha' (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
        have hq3 := mul_le_mul_of_nonneg_right hq_bd (show 0 ≤ C0 * Npin60.eval a by have := Npin60.eval_nonneg ha0.le; positivity)
        have hq4 : C0 * C_q * Npin60.eval a * P * Δ ≤ C0 * C_q * Npin60.eval a * sp.frakC a * P * Δ := by
          have hnn : 0 ≤ C0 * C_q * Npin60.eval a * P * Δ := by have := Npin60.eval_nonneg ha0.le; positivity
          exact (le_mul_of_one_le_right hnn hfrakC1).trans_eq (by ring)
        linarith only [htri, h0, hq1, hq2, hq3, hq4]
      rw [abs_mul]
      have hm := mul_le_mul hc_bd hDV_f (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
      have hPΔ2 : P * Δ ^ 2 ≤ S_fa := by
        unfold S_fa; linarith only [show 0 ≤ P * B⁻¹ + (e + μ) * P + e * P * Δ + e * calS by positivity]
      exact (hm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hPΔ2
        (by have := Ng.eval_nonneg ha0.le; have := Npin60.eval_nonneg ha0.le; positivity))
    -- (G2) `|psiFn .fast nonlinExpU nonlinExpV|`
    have hG2 : |Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
        4 * C0 * Nburn.eval a * S_fa := by
      set hB : HSpace a := R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))
      have h1 : |Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
          ‖Ss.psi .fast (R10.burnSource ν Ds.prof hB)‖ := by
        unfold FiveModeData.psiFn; rw [hNexp_eq]; exact Complex.abs_re_le_norm _
      have h2 := ContinuousLinearMap.le_opNorm (Ss.psi .fast) (R10.burnSource ν Ds.prof hB)
      have h3 := burnSource_norm_le (D := Ds) hν23le hP0 hE6 hB
      have h4 : ‖hB‖ ≤ Nburn.eval a * (Δ ^ 2 + B⁻¹) := (norm_toLpOU_le_xNorm a _).trans hburn_xN
      have h5 : |Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
          4 * C0 * Nburn.eval a * (P * Δ ^ 2 + P * B⁻¹) := by
        have hm1 := mul_le_mul hpsi_f_C0 (h3.trans (mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * P by positivity))) (norm_nonneg _) hC0.le
        exact (h1.trans (h2.trans hm1)).trans_eq (by ring)
      have hle : P * Δ ^ 2 + P * B⁻¹ ≤ S_fa := by
        unfold S_fa; linarith only [show 0 ≤ (e + μ) * P + e * P * Δ + e * calS by positivity]
      exact h5.trans (mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * C0 * Nburn.eval a by have := Nburn.eval_nonneg ha0.le; positivity))
    -- (G3) `|psiFn .fast nonlinCommU nonlinCommV|`
    have hG3 : |Ss.psiFn .fast (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| ≤ C0 * S_fa := by
      have h1 := (hfast_x2 _ _ hcommU_m hcommV_m).trans (mul_le_mul_of_nonneg_left hcomm_B hC0.le)
      have h2 : B⁻¹ ≤ S_fa := by
        have hB_PB : B⁻¹ ≤ P * B⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hBpos.le) hP1
        unfold S_fa; linarith only [hB_PB, show 0 ≤ P * Δ ^ 2 + (e + μ) * P + e * P * Δ + e * calS by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0.le)
    -- (G4 + G6) `|e * psiFn .fast (refF0U - refSdotU) (-refSdotV)| + |ε * psiFn .fast 0 (ys.yh)|`
    have hG46 : |e * Ss.psiFn .fast (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
        |ε * Ss.psiFn .fast (fun _ => 0) (ys.yh ν)| ≤ C0 * (Npair.eval a + 2 * Cy) * S_fa := by
      have h4 : |e * Ss.psiFn .fast (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| ≤
          C0 * Npair.eval a * ((e + μ) * P) := by
        rw [abs_mul, abs_of_nonneg he_nn]
        have h1 := (hfast_x2 _ _ hprof_m.1 hprof_m.2.1).trans (mul_le_mul_of_nonneg_left hprof_m.2.2.2.2.2.2.2.1 hC0.le)
        have h2 := mul_le_mul_of_nonneg_left h1 he_nn
        have he_le : e ≤ e + μ := by linarith only [hμ0]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_le (show 0 ≤ C0 * Npair.eval a by have := Npair.eval_nonneg ha0.le; positivity)) hP0.le
        linarith only [h2, h3]
      have h6 : |ε * Ss.psiFn .fast (fun _ => 0) (ys.yh ν)| ≤ C0 * (2 * Cy) * ((e + μ) * P) := by
        rw [abs_mul, abs_of_nonneg hε_nn]
        have hy_x2 : x2Norm a (fun _ => 0) (ys.yh ν) ≤ Cy * P := by
          have heq : x2Norm a (fun _ => 0) (ys.yh ν) = xNorm a (ys.yh ν) := by
            unfold x2Norm xNorm; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          rw [heq]; exact hyh_xN
        have hyh_m' : MemLp (fun x => (ys.yh ν x : ℂ)) 2 (ouMeasure a) := hyh_m
        have h1 := (hfast_x2 _ _ h0_m hyh_m').trans (mul_le_mul_of_nonneg_left hy_x2 hC0.le)
        exact (mul_le_mul hε_le h1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have heμP : (e + μ) * P ≤ S_fa := by
        unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + e * P * Δ + e * calS by positivity]
      have hsum : C0 * (Npair.eval a + 2 * Cy) * ((e + μ) * P) ≤ C0 * (Npair.eval a + 2 * Cy) * S_fa :=
        mul_le_mul_of_nonneg_left heμP (by have := Npair.eval_nonneg ha0.le; positivity)
      linarith only [h4, h6, hsum]
    -- (G5) `|μ * psiFn .fast Vu 0|`
    have hG5 : |μ * Ss.psiFn .fast Vu (fun _ => 0)| ≤
        C0 * (2 + Npair.eval a + C_q * Nrows.eval a) * sp.frakC a * S_fa := by
      have hchi_x2 : ∀ i ∈ centralModes, x2Norm a (Ss.chiU i) (fun _ => 0) ≤ Nrows.eval a := fun i hi => by
        have hr2 : prepFnNorm a P C.H C.Jsp C.Kout (Ss.chiU i) (fun _ => 0) ≤ Nrows.eval a * √P :=
          (hrowsC_s.1 i hi).2.2.2.2.2.2.2.2.2.1
        have h1 := (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKout0 (Ss.chiU i) (fun _ => 0)).trans hr2
        exact ((le_div_iff₀' hsqP0).mpr h1).trans_eq (by field_simp [hsqP0.ne'])
      have hVu_f : |Ss.psiFn .fast Vu (fun _ => 0)| ≤
          C0 * (2 + Npair.eval a + C_q * Nrows.eval a) * sp.frakC a * P := by
        rw [hpsi_Vu0 .fast]
        have htri := abs_add3_le (Ss.psiFn .fast Wu (fun _ => 0))
          (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (Ss.chiU .weak) (fun _ => 0))
          (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (Ss.chiU .amp) (fun _ => 0))
        rw [abs_mul, abs_mul] at htri
        have hWu_le : x2Norm a Wu (fun _ => 0) ≤ (2 + Npair.eval a) * sp.frakC a * P := by
          have hcoef : 2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a ≤ (2 + Npair.eval a) * sp.frakC a := by
            have := mul_le_mul_of_nonneg_right hK_le (Npair.eval_nonneg ha0.le); linarith only [hXstar_le, this]
          have hPΔ : P * Δ ≤ P := mul_le_of_le_one_right hP0.le hΔ_le1
          calc x2Norm a Wu (fun _ => 0)
              ≤ (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * (P * Δ) := by
                have heq : (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * P * Δ =
                    (2 * sp.Xstar.eval a + sp.K.eval a * Npair.eval a) * (P * Δ) := by ring
                linarith only [hWu_x2, heq]
            _ ≤ ((2 + Npair.eval a) * sp.frakC a) * P :=
                mul_le_mul hcoef hPΔ (by positivity) (by have := Npair.eval_nonneg ha0.le; positivity)
            _ = (2 + Npair.eval a) * sp.frakC a * P := by ring
        have h0 := (hfast_x2 _ _ hWu_m h0_m).trans (mul_le_mul_of_nonneg_left hWu_le hC0.le)
        have hw := (hfast_x2 _ _ (hchiU_m .weak (by simp [centralModes])) h0_m).trans
          (mul_le_mul_of_nonneg_left (hchi_x2 .weak (by simp [centralModes])) hC0.le)
        have ha' := (hfast_x2 _ _ (hchiU_m .amp (by simp [centralModes])) h0_m).trans
          (mul_le_mul_of_nonneg_left (hchi_x2 .amp (by simp [centralModes])) hC0.le)
        have hq1 := mul_le_mul_of_nonneg_left hw (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
        have hq2 := mul_le_mul_of_nonneg_left ha' (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
        have hq3 := mul_le_mul_of_nonneg_right hq_bd (show 0 ≤ C0 * Nrows.eval a by have := Nrows.eval_nonneg ha0.le; positivity)
        have hq4 : C0 * (C_q * Nrows.eval a) * (P * Δ) ≤ C0 * (C_q * Nrows.eval a) * sp.frakC a * P := by
          have h1 : P * Δ ≤ sp.frakC a * P := by
            calc P * Δ ≤ P := mul_le_of_le_one_right hP0.le hΔ_le1
              _ ≤ sp.frakC a * P := le_mul_of_one_le_left hP0.le hfrakC1
          exact (mul_le_mul_of_nonneg_left h1 (show 0 ≤ C0 * (C_q * Nrows.eval a) by have := Nrows.eval_nonneg ha0.le; positivity)).trans_eq (by ring)
        linarith only [htri, h0, hq1, hq2, hq3, hq4]
      rw [abs_mul, abs_of_pos hμ0]
      have hμP : μ * P ≤ S_fa := by
        unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + e * P + e * P * Δ + e * calS by positivity]
      exact ((mul_le_mul_of_nonneg_left hVu_f hμ0.le).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hμP (show 0 ≤ C0 * (2 + Npair.eval a + C_q * Nrows.eval a) * sp.frakC a by have := Npair.eval_nonneg ha0.le; have := Nrows.eval_nonneg ha0.le; positivity))
    -- (G7) `|(ys.b * e) * psiFn .fast refFaDotU refFaDotV|`
    have hG7 : |(ys.b * e) * Ss.psiFn .fast (refFaDotU ν β) (refFaDotV ν β)| ≤
        C0 * Ng.eval a * Npair.eval a * S_fa := by
      rw [abs_mul, abs_mul, abs_of_nonneg he_nn]
      have h1 := (hfast_x2 _ _ hprof_m.2.2.1 hprof_m.2.2.2.1).trans (mul_le_mul_of_nonneg_left hprof_m.2.2.2.2.2.2.2.2.1 hC0.le)
      have hbe := mul_le_mul_of_nonneg_right hb_bd he_nn
      have hm := mul_le_mul hbe h1 (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
      have hePΔ : e * P * Δ ≤ S_fa := by
        unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + (e + μ) * P + e * calS by positivity]
      exact (hm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hePΔ
        (by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity))
    -- (G8) `|(ys.b * (2 * hs_d - ε)) * psiFn .fast refFaU refFaV|`
    have hG8 : |(ys.b * (2 * hs_d - ε)) * Ss.psiFn .fast (refFaU ν β) (refFaV ν β)| ≤
        2 * C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Npair.eval a * S_fa := by
      rw [abs_mul, abs_mul]
      have hFa_f : |Ss.psiFn .fast (refFaU ν β) (refFaV ν β)| ≤ C0 * Npair.eval a * P := by
        have hx2 : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Npair.eval a * √P := hprof_m.2.2.2.2.2.2.2.2.2
        have hx2' : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Npair.eval a * P :=
          hx2.trans (mul_le_mul_of_nonneg_left hsqP_le_P (Npair.eval_nonneg ha0.le))
        exact ((hfast_x2 _ _ hprof_m.2.2.2.2.1 hprof_m.2.2.2.2.2.1).trans
          (mul_le_mul_of_nonneg_left hx2' hC0.le)).trans_eq (by ring)
      have h2hs : |2 * hs_d - ε| ≤ (4 * a * Ng.eval a + 2 * Ng.eval a) * Δ + 2 * (e + μ) := by
        have h1 := abs_sub (2 * hs_d) ε
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hε_nn] at h1
        have h2 := mul_le_mul_of_nonneg_left hhs_bd (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [h1, h2, hε_le]
      have hm1 := mul_le_mul hb_bd h2hs (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
      have hm2 := mul_le_mul hm1 hFa_f (abs_nonneg _) (by have := Ng.eval_nonneg ha0.le; positivity)
      have hstep : Ng.eval a * Δ * ((4 * a * Ng.eval a + 2 * Ng.eval a) * Δ + 2 * (e + μ)) * (C0 * Npair.eval a * P) =
          C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * Npair.eval a * (P * Δ ^ 2) +
          2 * C0 * Ng.eval a * Npair.eval a * (Δ * ((e + μ) * P)) := by ring
      have h1 : P * Δ ^ 2 ≤ S_fa := by unfold S_fa; linarith only [show 0 ≤ P * B⁻¹ + (e + μ) * P + e * P * Δ + e * calS by positivity]
      have h2 : Δ * ((e + μ) * P) ≤ S_fa := by
        have h2a : Δ * ((e + μ) * P) ≤ (e + μ) * P := mul_le_of_le_one_left (by positivity) hΔ_le1
        unfold S_fa; linarith only [h2a, show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + e * P * Δ + e * calS by positivity]
      have hA := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * Npair.eval a by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity)
      have hB' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C0 * Ng.eval a * Npair.eval a by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity)
      have hnn_extra : 0 ≤ C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a) * Npair.eval a * S_fa := by
        have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity
      linarith only [hm2, hstep, hA, hB', hnn_extra]
    -- (G9) `|psiFn .fast cutResU' cutResV'|`
    have hG9 : |Ss.psiFn .fast (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| ≤
        C0 * S_fa := by
      have hx2_c : x2Norm a (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ B⁻¹ := by
        have h1 := (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcutKout0 _ _).trans hcutRes_prep
        have h2 : x2Norm a (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ B⁻¹ / √P :=
          (le_div_iff₀' hsqP0).mpr h1
        exact h2.trans (div_le_self (inv_nonneg.mpr hBpos.le) hsqP1)
      have hB_le : B⁻¹ ≤ S_fa := by
        have hB_PB : B⁻¹ ≤ P * B⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hBpos.le) hP1
        unfold S_fa; linarith only [hB_PB, show 0 ≤ P * Δ ^ 2 + (e + μ) * P + e * P * Δ + e * calS by positivity]
      exact ((hfast_x2 _ _ hcutResU_m hcutResV_m).trans (mul_le_mul_of_nonneg_left hx2_c hC0.le)).trans
        (mul_le_mul_of_nonneg_left hB_le hC0.le)
    -- (G10) `|e * (q_w * psiFn .fast (phiDot .weak) + q_a * psiFn .fast (phiDot .amp))|`
    have hG10 : |e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp))| ≤
        C0 * C_q * Nrows.eval a * S_fa := by
      have hpd_f : ∀ i ∈ centralModes, |Ss.psiFn .fast (phiDotU PF β i) (phiDotV PF β i)| ≤ C0 * Nrows.eval a := fun i hi => by
        have hr := hrowsC_s.1 i hi
        exact (hfast_x2 _ _ hr.1 hr.2.1).trans (mul_le_mul_of_nonneg_left hr.2.2.2.2.2.2.1 hC0.le)
      rw [abs_mul, abs_of_nonneg he_nn]
      have htri := abs_add_le (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak))
        (ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp))
      rw [abs_mul, abs_mul] at htri
      have hw := mul_le_mul_of_nonneg_left (hpd_f .weak (by simp [centralModes])) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
      have ha' := mul_le_mul_of_nonneg_left (hpd_f .amp (by simp [centralModes])) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
      have hsum := mul_le_mul_of_nonneg_right hq_bd (show 0 ≤ C0 * Nrows.eval a by have := Nrows.eval_nonneg ha0.le; positivity)
      have hinner : |ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp)| ≤
          C0 * C_q * Nrows.eval a * (P * Δ) := by linarith only [htri, hw, ha', hsum]
      have hePΔ : e * P * Δ ≤ S_fa := by
        unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + (e + μ) * P + e * calS by positivity]
      exact ((mul_le_mul_of_nonneg_left hinner he_nn).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hePΔ (show 0 ≤ C0 * C_q * Nrows.eval a by have := Nrows.eval_nonneg ha0.le; positivity))
    -- (G11) `|e * modeLdotSjR PF β hβ .fast Ru Rv|`
    have hG11 : |e * modeLdotSjR PF β hβ .fast Ru Rv| ≤ Nfast.eval a * 6 * sp.frakC a * S_fa := by
      have h1 := hfu_s.2.2.2.2 Ru Rv hRu_c hRv_c pRu pRv
      have hwx2_6 : x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) ≤ 6 * sp.frakC a * calS :=
        hR_wx2.trans (mul_le_mul_of_nonneg_right (by linarith only [hXstar_le, hCP_le]) hcalS_pos.le)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hwx2_6 (Nfast.eval_nonneg ha0.le))
      rw [abs_mul, abs_of_nonneg he_nn]
      have heS : e * calS ≤ S_fa := by
        unfold S_fa; linarith only [show 0 ≤ P * Δ ^ 2 + P * B⁻¹ + (e + μ) * P + e * P * Δ by positivity]
      exact ((mul_le_mul_of_nonneg_left h2 he_nn).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left heS (show 0 ≤ Nfast.eval a * 6 * sp.frakC a by have := Nfast.eval_nonneg ha0.le; positivity))
    -- Combine all 10 fast bounds!
    have hG_split : uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ =
        c * Ss.psiFn .fast (dilOp Vu) (dilOp Vv) +
        Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
        Ss.psiFn .fast (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
        e * Ss.psiFn .fast (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) -
        μ * Ss.psiFn .fast Vu (fun _ => 0) +
        ε * Ss.psiFn .fast (fun _ => 0) (ys.yh ν) +
        (ys.b * e) * Ss.psiFn .fast (refFaDotU ν β) (refFaDotV ν β) +
        (ys.b * (2 * hs_d - ε)) * Ss.psiFn .fast (refFaU ν β) (refFaV ν β) +
        Ss.psiFn .fast (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) -
        e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp)) +
        e * modeLdotSjR PF β hβ .fast Ru Rv := by
      unfold uc8ForcingFast uc8PsiHNat centralModes
      dsimp only [ys, β, Ds, Ss, Ru, Rv]
      rw [Finset.sum_pair (by decide), hpsi_split .fast]
    have hG_tri : |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤
        |c * Ss.psiFn .fast (dilOp Vu) (dilOp Vv)| +
        |Ss.psiFn .fast (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| +
        |Ss.psiFn .fast (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| +
        (|e * Ss.psiFn .fast (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
          |ε * Ss.psiFn .fast (fun _ => 0) (ys.yh ν)|) +
        |μ * Ss.psiFn .fast Vu (fun _ => 0)| +
        |(ys.b * e) * Ss.psiFn .fast (refFaDotU ν β) (refFaDotV ν β)| +
        |(ys.b * (2 * hs_d - ε)) * Ss.psiFn .fast (refFaU ν β) (refFaV ν β)| +
        |Ss.psiFn .fast (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| +
        |e * (ys.modeQ PF ρ χ F T hβ .weak * Ss.psiFn .fast (phiDotU PF β .weak) (phiDotV PF β .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * Ss.psiFn .fast (phiDotU PF β .amp) (phiDotV PF β .amp))| +
        |e * modeLdotSjR PF β hβ .fast Ru Rv| := by
      rw [hG_split]
      exact abs_sum11_le _ _ _ _ _ _ _ _ _ _ _
    have hlift_fa : ∀ {X : ℝ}, 0 ≤ X → X * S_fa ≤ X * sp.frakC a * S_fa := fun hX =>
      (le_mul_of_one_le_right (mul_nonneg hX hS_fa_nn) hfrakC1).trans_eq (by ring)
    have hG_sum : |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤ K_dom * a ^ D_dom * sp.frakC a * S_fa := by
      have c2 := hG2.trans (hlift_fa (by have := Nburn.eval_nonneg ha0.le; positivity))
      have c3 := hG3.trans (hlift_fa hC0.le)
      have c4 := hG46.trans (hlift_fa (by have := Npair.eval_nonneg ha0.le; positivity))
      have c6 := hG7.trans (hlift_fa (by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity))
      have c7 := hG8.trans (hlift_fa (by have := Ng.eval_nonneg ha0.le; have := Npair.eval_nonneg ha0.le; positivity))
      have c8 := hG9.trans (hlift_fa hC0.le)
      have c9 := hG10.trans (hlift_fa (by have := Nrows.eval_nonneg ha0.le; positivity))
      have hfac := mul_le_mul_of_nonneg_right hdom_fa (show 0 ≤ sp.frakC a * S_fa by positivity)
      linarith only [hG_tri, hG1, c2, c3, c4, hG5, c6, c7, c8, c9, hG11, hfac]
    have htarget_eq : (N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))) * sp.frakC a * P * Δ =
        N.eval a * sp.frakC a * S_fa := by
      have hinner : (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ)) * (P * Δ) = S_fa := by
        unfold S_fa; field_simp [hP0.ne', hΔpos.ne', hBpos.ne']
      calc (N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))) * sp.frakC a * P * Δ
          = N.eval a * sp.frakC a * ((Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ)) * (P * Δ)) := by ring
        _ = N.eval a * sp.frakC a * S_fa := by rw [hinner]
    change |uc8ForcingFast PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤
      (N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ))) * sp.frakC a * P * Δ
    rw [htarget_eq]
    have hmul := mul_le_mul_of_nonneg_right hN_ge_dom (show 0 ≤ sp.frakC a * S_fa by positivity)
    linarith only [hG_sum, hmul]

end Forcing

end ThermoBlowup.Dyn.VIIB
