/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 3b): A3 — `#26 fimiv7:phase` (`fimiv7_phase_of_final`, `fimiv7_phase_final_of_Kin`, `fimiv7_phase_final`)

Namespace: `ThermoBlowup.Dyn.Final.A`

Adapts `DynVIIA8.fimiv7_phase_of` to consume:
- `Dyn.VI.filteredprepv6_compatibility_statement''` (SEAMS S3, via `FinK5.filteredprepv6_compatibility_final`),
- `M.mode_classical_C1_final` (SEAMS S12, via `FinM3.mode_classical_C1_final_proved`),
- `M.central_row_bounds_final` (SEAMS S12, via `FinA1.central_row_bounds_final_proved`),
- `StrictMemLpHalf` (via `FinA1.strict_memLp_half_of_final`),

and instantiates unconditionally for `Φ.PF` in exact paper cut order (`6 ≤ H → ∃ K₀, 20 ≤ K₀ ∧ ∀ ρ C χ, C.H = H → K₀ ≤ C.Kin → fimiv7_phase_statement' Φ.PF ρ C χ`) with ZERO `hker` and ZERO `Need.*`!
-/
import ThermoBlowup.FinA3_burn
import ThermoBlowup.FinA3a2

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

set_option maxHeartbeats 3200000 in
/-- **#26 Lemma `fimiv7:phase` (Exact phase equation and velocity bounds, paper line 25850).**
Proves `fimiv7_phase_statement'` verbatim from `filteredprepv6_pinned_statement'`,
`filteredprepv6_columns_statement'`, `filteredprepv6_rawreserve_statement'`,
`filteredprepv6_compatibility_statement'` (all Track EVI), `fimiv7_P32_profiles_proved`
(`DynVIIA4`, unconditional), `Need.mode_classical_C1` (`DynVIIA2`), and `Need.central_row_bounds`. -/
theorem fimiv7_phase_of_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : Dyn.VI.filteredprepv6_compatibility_statement'' PF ρ C χ)
    (hC1 : M.mode_classical_C1_final PF)
    (hcr : M.central_row_bounds_final PF)
    (hStrict : StrictAugMemLpHalf PF) :
    fimiv7_phase_statement' PF ρ C χ := by
  intro hχ
  by_cases hρ : 2 ≤ ρ
  · -- Main physical case `2 ≤ ρ`
    have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
    have hν1 : 1 / 2 ≤ ν := PF.hν1
    have hν2 : ν < 1 := PF.hν2
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hρ1 : 1 ≤ ρ := by omega
    have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
    have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
    have hp_le2 : pExp ρ ≤ 2 := by
      unfold pExp
      have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
      rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
    have hpm1 : 0 < pExp ρ - 1 := sub_pos.mpr hp1
    have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
    have hR0 : 0 < C.R := C.hR_pos
    have hM_pos : 0 < C.M := C.hM_pos
    -- Unpack all `M₀`-independent inputs FIRST so `Nh, Nb, Nem, Nς` do not depend on `M₀, ..., tp`!
    obtain ⟨βp1, hβp1_ge, hp1_all⟩ := fimiv7_phase_part1_final PF hρ C hχ hcols hC1 hcr hStrict
    obtain ⟨Ncr, βcr, hβcr_ge, hcr_all⟩ := hcr
    obtain ⟨Npin, βpin, hβpin_ge, hpin_q⟩ := hpinned
    obtain ⟨Npin0, hpin0⟩ := hpin_q 0
    obtain ⟨Ncol, βcol, hβcol_ge, hcol_all⟩ := hcols
    obtain ⟨Ncom, βcom, hβcom_ge, hcom_all⟩ := hcompat hχ
    obtain ⟨Nprof, βprof, _, hprof_all⟩ := fimiv7_P32_profiles_proved hν1 hν2 C
    obtain ⟨Cpin, βpinfn, hCpin_pos, _, hpinfn_all⟩ := abs_pinFnAt_mul_P_le_of_stripSup hν1 hν2 PF.hwPin C
    obtain ⟨βSdot, _, hSdot_mem⟩ := memLp_refSdot_eventually hν1 hν2 C
    obtain ⟨βfw, _, hfw⟩ := filtWv_continuousOn_x PF
    obtain ⟨_, _, Cχ, hCχ_pos, hχd⟩ := isPhysCutoff_deriv_bounds hR0 hχ
    obtain ⟨βF, _, hF⟩ := refA_facts_eventually
    obtain ⟨βμ, _, hμ_as⟩ := refMu_asymp_canon hν1 hν2
    obtain ⟨βC, hC_diff⟩ := fixedCut_C1 canonColdFamily
    obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
    obtain ⟨βc, _, hc_prof⟩ := profile_continuousOn_eventually hν1 hν2
    obtain ⟨βT, hT_shape⟩ := thermal_shapes canonColdFamily
    obtain ⟨βFu, _, hF_up⟩ := Dyn.V.profF_global_upper
    obtain ⟨βB, _, hB_big⟩ := Dyn.V.chartB_large_bounds hρ C.hKminus_pos C.hKmp 8
      (2 * |Real.log (3 * C.R)| + 20)
    -- `bh ≤ 3` threshold via `posPoly_refA_mul_exp_neg_tendsto_zero`
    have hbh_lim : Tendsto (fun β => (|innerC0| + C.Kh * (3 * refA ν β)) / refP ν β) atTop (𝓝 0) := by
      have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
      have h1 := posPoly_refA_mul_exp_neg_tendsto_zero
        (PosPoly.linear (|innerC0| + 1) (3 * C.Kh) (by positivity) (by positivity))
        hν (show (0 : ℝ) < 1 / 2 by norm_num)
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
        have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
        have : 0 < refA ν β := by linarith only [hFb.1]
        have : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
        positivity
      · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
        have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
        have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
        have hP_ge : Real.exp (refA ν β / 2) ≤ refP ν β := hFb.2.2.2.2.2.2.1
        rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hP_ge)]
        let L_st : PosPoly := PosPoly.linear (|innerC0| + 1) (3 * C.Kh) (by positivity) (by positivity)
        have hlin : |innerC0| + C.Kh * (3 * refA ν β) ≤ L_st.eval (refA ν β) := by
          dsimp only [L_st]; simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]; linarith only []
        have hexp : Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc |innerC0| + C.Kh * (3 * refA ν β)
            ≤ L_st.eval (refA ν β) * 1 := by rw [mul_one]; exact hlin
          _ = L_st.eval (refA ν β) * (Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2)) := by rw [hexp]
          _ = (L_st.eval (refA ν β) * Real.exp (-(1 / 2 * refA ν β))) * Real.exp (refA ν β / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hP_ge (mul_nonneg (L_st.eval_nonneg ha_pos.le) (Real.exp_pos _).le)
    obtain ⟨βbh, hβbh⟩ := eventually_atTop.mp (hbh_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    -- Define the four `M₀, ..., tp`-independent `PosPoly`s
    let Nh : PosPoly := PosPoly.const (2 * Cpin + 1) (by positivity)
    let Nb : PosPoly := Ncr.add (PosPoly.const 1 one_pos)
    let Nem : PosPoly :=
      ((PosPoly.const 64 (by norm_num)).mul ((Ncr.pow 2).mul Nprof)).add (PosPoly.const 16 (by norm_num))
    let Nς : PosPoly :=
      (PosPoly.linear 2 2 two_pos two_pos.le).add
        (((PosPoly.const 2 two_pos).mul Nh).add ((PosPoly.const 4 (by norm_num)).mul Nem))
    refine ⟨Nh, Nb, Nem, Nς, fun M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap => ?_⟩
    -- Define `ϑh β = β ^ (-1/4)` and prove `Tendsto (fun β => ϑh β * (CD + Qstar + K)) atTop (𝓝 0)`
    let ϑh : ℝ → ℝ := fun β => β ^ (-(1 / 4 : ℝ))
    let P_sum : PosPoly := tp.CD.add (tp.Qstar.add tp.K)
    have hϑ_tendsto : Tendsto (fun β => ϑh β * (tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) +
        tp.K.eval (refA ν β))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨βe, _, hbe⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le P_sum (show (0 : ℝ) < 1 / 4 by norm_num)
        (show (0 : ℝ) < ε / 2 by positivity)
      refine ⟨max (max βe βF) 2, fun β hβ => ?_⟩
      have hβe : βe ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
      have hβF' : βF ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
      have hβ2 : 2 ≤ β := le_trans (le_max_right _ _) hβ
      have ha_pos : 0 < refA ν β := by linarith only [(hF β hβF' ν hν).1]
      have hPsum_eq : P_sum.eval (refA ν β) =
          tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) + tp.K.eval (refA ν β) := by
        dsimp only [P_sum]; simp only [PosPoly.eval_add]; ring
      have h1 := hbe ν hν β hβe
      rw [hPsum_eq] at h1
      have hnn : 0 ≤ ϑh β * (tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) + tp.K.eval (refA ν β)) :=
        mul_nonneg (Real.rpow_nonneg (by linarith only [hβ2]) _)
          (add_nonneg (add_nonneg (tp.CD.eval_nonneg ha_pos.le) (tp.Qstar.eval_nonneg ha_pos.le))
            (tp.K.eval_nonneg ha_pos.le))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      dsimp only [ϑh]; linarith only [h1, hε]
    -- Unpack `M₀`-dependent inputs
    obtain ⟨Nraw, βraw, hβraw_ge, hraw_all⟩ := hraw hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
    obtain ⟨Nburn, βburn, _, hburn_all⟩ := burnDensity_xNorm_coarse hν1 hν2 hρ C hχ M₀ Ng Nδ Nn hCstar hS0 hCcap
    -- Collect asymptotic smallness thresholds (all via `Dyn.V.posPoly_refA_mul_rpow_neg_le`!)
    set cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
    have hcB_pos : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
    set C_B : ℝ := ((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ)
    have hCB_pos : 0 < C_B := Real.rpow_pos_of_pos (mul_pos hρ0 (half_pos C.hKminus_pos)) _
    -- T1: Gauge smallness `(Ng + Nn + Nδ) * M₀ * β^{1 - p} ≤ 1 / 32` and raw smallness
    let Q_g : PosPoly := ((Ng.add (Nn.add Nδ)).add
      ((PosPoly.const 2 two_pos).mul (((Ncr.add (PosPoly.const 1 one_pos)).pow 2).mul
        (Nraw.add ((Ng.mul Ncol).add (PosPoly.const 1 one_pos)))))).mul M₀
    obtain ⟨βQ_g, _, hQ_g⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_g hpm1 (show (0 : ℝ) < 1 / 32 by norm_num)
    -- T2: `μ * β^{1/4}` smallness (using `μ ≤ 4 a^2 β^{-1/(2ν)}`, exponent `1/(2ν) - 1/4 > 1/4 > 0`)
    have hexp_μ : 0 < 1 / (2 * ν) - 1 / 4 := by
      have h1 : 1 / 2 < 1 / (2 * ν) := by
        rw [div_lt_div_iff₀ two_pos (by linarith only [hν1])]; linarith only [hν2]
      linarith only [h1]
    let Q_μ : PosPoly := (PosPoly.const 8 (by norm_num)).mul
      ((posOneAdd.pow 2).mul (Ncom.add ((Ncom.mul Ncr).add (Ncr.add (PosPoly.const 1 one_pos)))))
    obtain ⟨βQ_μ, _, hQ_μ⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_μ hexp_μ (show (0 : ℝ) < 1 / 64 by norm_num)
    -- T3: `β^{1/4 - p}` and `β^{3/4 - p}` smallness (for dilation, modal, `Ḟ_a`, `e ≤ 1/2` terms)
    have hexp_p34 : 0 < pExp ρ - 3 / 4 := by linarith only [hp1]
    let Q_dil : PosPoly :=
      (((PosPoly.const 8 (by norm_num)).mul ((posOneAdd.mul (Ng.add (PosPoly.const 1 one_pos))).mul
        (((Ncr.pow 2).mul ((tp.CD.add (Npin0.mul tp.Qstar)).add (Npin0.add (PosPoly.const 1 one_pos)))).mul M₀))).add
      ((PosPoly.const 8 (by norm_num)).mul (posOneAdd.mul
        (((Ncr.pow 3).mul (Ncr.add (PosPoly.const 1 one_pos))).mul (Ng.add (PosPoly.const 1 one_pos)))))).add
      ((Ncr.add (PosPoly.const 1 one_pos)).mul (Ng.add (PosPoly.const 1 one_pos)))
    obtain ⟨βQ_dil, _, hQ_dil⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_dil hexp_p34 (show (0 : ℝ) < 1 / 64 by norm_num)
    -- T4: `β^{-3/4}` smallness (for `Ncr^2 / P * β^{1/4}` and far-cutoff `Fa`)
    let Q_34 : PosPoly :=
      ((Ncr.pow 2).add ((PosPoly.const 40000 (by norm_num)).mul
        ((posOneAdd.mul (Ncr.add (PosPoly.const 1 one_pos))).mul ((Ncr.pow 2).mul Ncol))))
    obtain ⟨βQ_34, _, hQ_34⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_34 (show (0 : ℝ) < 3 / 4 by norm_num)
      (show (0 : ℝ) < 1 / 64 by norm_num)
    -- T5: Burning term & diffusion commutator vs `e + μ ≥ a / (2 p C_B) * β^{-p}`
    have hexp_burn : 0 < min (1 / 4 : ℝ) (pExp ρ - 1) := lt_min (by norm_num) hpm1
    let Q_burn : PosPoly :=
      (PosPoly.const (8 * pExp ρ * C_B * (1 + cB⁻¹)) (by positivity)).mul
        (((Ncr.pow 2).mul Nburn).mul (M₀.add (PosPoly.const 1 one_pos)))
    obtain ⟨βQ_burn, _, hQ_burn⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_burn hexp_burn (show (0 : ℝ) < 1 / 2 by norm_num)
    let Q_comm : PosPoly :=
      (PosPoly.const (2 * pExp ρ * C_B * 10 ^ 16 * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1)) (by positivity)).mul
        ((posOneAdd.pow 2).mul ((Ncr.pow 2).mul (Nn.add (PosPoly.const 2 two_pos))))
    obtain ⟨βQ_comm, _, hQ_comm⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_comm (show (0 : ℝ) < 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    -- Extra geometric thresholds for `cutPoint C.Kin P ≥ 0`, `300 * C.R ≤ P`, `1 ≤ bh ≤ 3`, `β ≥ 10`
    set βgeom : ℝ := max (max (max (300 * C.R + 2) (Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) + 10))
      (max (4 * (1 + |innerC0|) + 10) (Real.exp (C.M⁻¹ + 2) + 10))) (max βFu βbh)
    set βstar : ℝ :=
      max (max (max (max βcr βpin) (max βcol βcom)) (max (max βprof βpinfn) (max βp1 (max βSdot βfw))))
        (max (max (max (max βF βμ) (max βC βAs)) (max (max βc βT) (max βB βgeom)))
          (max (max (max βraw βburn) (max βQ_g βQ_μ)) (max (max βQ_dil βQ_34) (max βQ_burn βQ_comm))))
    have hβstar_min : βmin ≤ βstar :=
      le_trans hβcr_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
    refine ⟨ϑh, βstar, hϑ_tendsto, hβstar_min,
      fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβstar hβmin_all hH1 hH2 hH3 hTube => ?_⟩
    -- Unpack `βstar ≤ y.β s` for all `s ∈ Icc s₀ S`
    have hβ_all : ∀ s ∈ Icc s₀ S, βstar ≤ y.β s := fun s hs =>
      le_trans hβstar (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs)
    have hβp1_all : ∀ s ∈ Icc s₀ S, βp1 ≤ y.β s := fun s hs =>
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) (hβ_all s hs)
    have hβraw_s₀ : βraw ≤ y.β s₀ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβstar
    have hβburn_s₀ : βburn ≤ y.β s₀ :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβstar
    -- **(1) Exact ODEs `(fimiv7:bs)` and `(fimiv7:hs)` on `Ioo s₀ S`**
    have hpart1 := hp1_all F₀ T₀ F T τmax y s₀ S hctx hβp1_all hH3
    refine ⟨hpart1, ?_⟩
    -- **(2) First prove the main bound `|hs| ≤ Nh(a) CZ(a) Δ + ϑh(β) (CD + Qstar + K) Δ + Nem(a) (e + μ)` on `Ioo s₀ S`**
    have hraw_s := hraw_all F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβraw_s₀ hβmin_all hH1 hH2
    have hburn_s := hburn_all F₀ T₀ F T τmax y s₀ S hctx hβburn_s₀ hH1 hH2
    have hhs_Ioo : ∀ s ∈ Ioo s₀ S,
        let ys := y.state s
        let a := ys.a ν
        let e := ys.speedE ν ρ
        let μ := ys.mu ν
        let Δ := deltaScale M₀ ρ a (y.β s)
        |derivWithin y.h (Icc s₀ S) s| ≤
          Nh.eval a * tp.CZ.eval a * Δ +
          ϑh (y.β s) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ +
          Nem.eval a * (e + μ) := by
      intro s hs
      have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
      have hβ : βmin ≤ y.β s := hβmin_all s hs_cc
      have hβ_ge : βstar ≤ y.β s := hβ_all s hs_cc
      -- Extract individual threshold bounds at `β = y.β s`
      have hβcr_s : βcr ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
      have hβpin_s : βpin ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
      have hβcol_s : βcol ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
      have hβcom_s : βcom ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
      have hβprof_s : βprof ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβ_ge
      have hβpinfn_s : βpinfn ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβ_ge
      have hβSdot_s : βSdot ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβ_ge)
      have hβfw_s : βfw ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβ_ge)
      have hβF_s : βF ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβμ_s : βμ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβAs_s : βAs ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβc_s : βc ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβT_s : βT ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβB_s : βB ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβgeom_s : βgeom ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβQg_s : βQ_g ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQμ_s : βQ_μ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQdil_s : βQ_dil ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQ34_s : βQ_34 ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQburn_s : βQ_burn ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQcomm_s : βQ_comm ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      -- Local shorthands
      set ys := y.state s
      set β := y.β s
      set a := refA ν β
      set P := refP ν β
      set μ := refMu ν β
      set e := ys.speedE ν ρ
      set ε := ys.eps ν ρ
      set B := ys.B ρ
      set Δ := deltaScale M₀ ρ a β
      set δ := Nδ.eval a * Δ
      set Ds := PF.coupled β hβ
      set Ss := PF.five β hβ
      set hs_v := derivWithin y.h (Icc s₀ S) s
      set ks_v := derivWithin y.k (Icc s₀ S) s
      set c_v := y.cVelOn ν (Icc s₀ S) s
      set Vu := ys.cutVu ν ρ χ F
      set Vv := ys.cutVv ν ρ χ T
      set Uu := ys.augUu ν ρ χ F
      set Uv := ys.augUv ν ρ χ T
      set Wu := ys.filtWu PF ρ χ F T hβ
      set Wv := ys.filtWv PF ρ χ F T hβ
      set Zu := ys.rawZu ν ρ F
      set Zv := ys.rawZv ν ρ T
      set Xi := ys.Xi ρ C.R
      set bh := cutPoint C.Kh P
      have hys_β : ys.β = β := rfl
      have hFs := hF β hβF_s ν hν
      have ha5 : 50000 ≤ a := hFs.1
      have ha_pos : 0 < a := by linarith only [ha5]
      have ha1 : 1 ≤ a := by linarith only [ha5]
      have hP8 : (10 : ℝ) ^ 8 ≤ P := hFs.2.2.2.1
      have hP_pos : 0 < P := by linarith only [hP8]
      have hP1 : 1 ≤ P := by linarith only [hP8]
      have hβP : β ≤ P := hFs.2.2.2.2.1
      have hP_hi : P ≤ 2 * β * a := hFs.2.2.2.2.2.1
      have hμ_pos : 0 < μ := hFs.2.2.2.2.2.2.2.1
      have hβ10 : 10 ≤ β := by
        have h1 : Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) + 10 ≤ β :=
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s
        linarith only [h1, Real.exp_pos (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2)]
      have hβ_pos : 0 < β := by linarith only [hβ10]
      have hβ1 : 1 ≤ β := by linarith only [hβ10]
      have hlogβ_le_a : Real.log β ≤ a := hFs.2.2.1
      have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos hβ_pos _)
      have hH1s := hH1 s hs_cc
      have he_nn : 0 ≤ e := hH1s.2.2.1
      have he_hi : e ≤ Ng.eval a * β ^ (-pExp ρ) := hH1s.2.2.2.1
      have hB_lo : cB * β ^ pExp ρ ≤ B := by
        have hb := (Dyn.V.chartB_bounds hρ C.hKminus_pos hH1s.1 hH1s.2.1 hβ_pos).1
        have heq : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = cB * β ^ pExp ρ := by
          dsimp only [cB]; rw [Real.div_rpow hβ_pos.le (mul_pos hρ0 hKp0).le, Real.rpow_neg (mul_pos hρ0 hKp0).le]; ring
        exact heq.symm.le.trans hb
      have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hcB_pos (Real.rpow_pos_of_pos hβ_pos _)) hB_lo
      -- Unpack `hQ_g` smallness bounds
      have hQg_bd : ((Ng.eval a + Nn.eval a + Nδ.eval a) +
          2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * Δ ≤ 1 / 32 := by
        have h1 := hQ_g ν hν β hβQg_s
        have heq : Q_g.eval a = ((Ng.eval a + Nn.eval a + Nδ.eval a) +
            2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * M₀.eval a := by
          dsimp only [Q_g]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; ring
        rw [heq, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
        unfold Δ deltaScale; linarith only [h1]
      have hNgΔ : Ng.eval a * Δ ≤ 1 / 32 := by
        have hnn : 0 ≤ (Nn.eval a + Nδ.eval a + 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * Δ := by
          have := Nn.eval_nonneg ha_pos.le; have := Nδ.eval_nonneg ha_pos.le
          have := Ncr.eval_nonneg ha_pos.le; have := Nraw.eval_nonneg ha_pos.le
          have := Ng.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; positivity
        linarith only [hQg_bd, hnn]
      have hδ_le1 : δ ≤ 1 := by
        have hnn : 0 ≤ (Ng.eval a + Nn.eval a + 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * Δ := by
          have := Ng.eval_nonneg ha_pos.le; have := Nn.eval_nonneg ha_pos.le
          have := Ncr.eval_nonneg ha_pos.le; have := Nraw.eval_nonneg ha_pos.le
          have := Ncol.eval_nonneg ha_pos.le; positivity
        dsimp only [δ]; linarith only [hQg_bd, hnn]
      have hraw_Δ : 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1) * Δ ≤ 1 / 32 := by
        have hnn : 0 ≤ (Ng.eval a + Nn.eval a + Nδ.eval a) * Δ := by
          have := Ng.eval_nonneg ha_pos.le; have := Nn.eval_nonneg ha_pos.le; have := Nδ.eval_nonneg ha_pos.le; positivity
        linarith only [hQg_bd, hnn]
      have hh_abs : |y.h s| ≤ 1 / 8 := by
        have h1 := hH1s.2.2.2.2
        change |ys.b| + |y.h s| + |c_v| ≤ Ng.eval a * Δ at h1
        linarith only [h1, hNgΔ, abs_nonneg ys.b, abs_nonneg c_v]
      have hb_le32 : |ys.b| ≤ 1 / 32 := by
        have h1 := hH1s.2.2.2.2
        change |ys.b| + |y.h s| + |c_v| ≤ Ng.eval a * Δ at h1
        linarith only [h1, hNgΔ, abs_nonneg (y.h s), abs_nonneg c_v]
      have hA_lo : 3 / 4 ≤ ys.A := by
        unfold ChartState.A
        have h1 : -(1 / 4 : ℝ) ≤ 2 * y.h s := by linarith only [(abs_le.mp hh_abs).1]
        have h2 : -(1 / 4 : ℝ) + 1 ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
        exact (by norm_num : (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) + 1).trans (h2.trans (Real.exp_le_exp.mpr h1))
      have hA_hi : ys.A ≤ 2 := by
        unfold ChartState.A
        have h1 : 2 * y.h s ≤ 1 / 4 := by linarith only [(abs_le.mp hh_abs).2]
        have h2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ))
          have hm : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
          nlinarith only [this, hm, Real.exp_pos (1 / 4 : ℝ)]
        exact (Real.exp_le_exp.mpr h1).trans h2
      have hε_le_em : ε ≤ e + 2 * μ := by
        unfold ε ChartState.eps ChartState.mu; rw [hys_β]; nlinarith only [hA_hi, hμ_pos]
      -- Lower bound `e + μ ≥ a / (2 p C_B) * β ^ (-p)`
      have hem_lo : a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) ≤ e + μ :=
        speedE_add_mu_lower_bound hρ C.hKminus_pos hys_β hβ10 hH1s.1 hh_abs ha_pos hμ_pos he_nn (hctx.denom_pos s hs_cc)
      -- Asymptotic bound on `μ * β ^ (1/4)`
      have hμ_rpow : μ ≤ 4 * a ^ 2 * β ^ (-(1 / (2 * ν))) := by
        have h1 := (hμ_as β hβμ_s).2
        have hsqrt : √(2 * a / (Real.pi * ν)) ≤ 2 * a := by
          have hden : (3 / 2 : ℝ) ≤ Real.pi * ν := by nlinarith only [Real.pi_gt_three, hν1]
          have hq : 2 * a / (Real.pi * ν) ≤ (2 * a) ^ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith only [ha1, hden]
          exact (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq (by linarith only [ha_pos]))
        have h2 : Real.exp (-(a / (2 * ν))) ≤ β ^ (-(1 / (2 * ν))) := by
          rw [Real.rpow_def_of_pos hβ_pos]
          apply Real.exp_le_exp.mpr
          have hdiv : Real.log β / (2 * ν) ≤ a / (2 * ν) := div_le_div_of_nonneg_right hlogβ_le_a (by linarith only [hν1])
          linarith only [hdiv, show Real.log β * -(1 / (2 * ν)) = -(Real.log β / (2 * ν)) by ring]
        calc μ ≤ 2 * (a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν)))) := h1
          _ ≤ 2 * (a * (2 * a) * β ^ (-(1 / (2 * ν)))) := by gcongr
          _ = 4 * a ^ 2 * β ^ (-(1 / (2 * ν))) := by ring
      have hμ_Q : 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ ≤ ϑh β / 64 := by
        have h1 := hQ_μ ν hν β hβQμ_s
        have heq : Q_μ.eval a = 8 * (a + 1) ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) := by
          dsimp only [Q_μ]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const, eval_posOneAdd]; ring
        rw [heq] at h1
        have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
        have hpow_eq : β ^ (-(1 / (2 * ν))) = β ^ (-(1 / (2 * ν) - 1 / 4)) * ϑh β := by
          dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos]; congr 1; ring
        have hnn_f : 0 ≤ Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1 := by
          have := Ncom.eval_nonneg ha_pos.le; have := Ncr.eval_nonneg ha_pos.le; positivity
        calc 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ
            ≤ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * (4 * a ^ 2 * β ^ (-(1 / (2 * ν)))) :=
              mul_le_mul_of_nonneg_left hμ_rpow (by positivity)
          _ = 8 * a ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * (β ^ (-(1 / (2 * ν) - 1 / 4)) * ϑh β) := by
              rw [hpow_eq]; ring
          _ ≤ 8 * (a + 1) ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * (β ^ (-(1 / (2 * ν) - 1 / 4)) * ϑh β) := by
              have hA : 8 * a ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) ≤
                  8 * (a + 1) ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) := by gcongr
              exact mul_le_mul_of_nonneg_right hA
                (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) (Real.rpow_nonneg hβ_pos.le _))
          _ = (8 * (a + 1) ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * β ^ (-(1 / (2 * ν) - 1 / 4))) * ϑh β := by ring
          _ ≤ (1 / 64) * ϑh β := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβ_pos.le _)
          _ = ϑh β / 64 := by ring
      have hϑ_le1 : ϑh β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
      -- Unpack `hcr_all`, `hcom_all`, `hTube`, `hpin0`, `hcol_all`, `hprof_all`
      obtain ⟨hcr_m, hcr_σdot, hFaDot_x2, hFaDotU_mem, hFaDotV_mem⟩ := hcr_all β hβ hβcr_s
      have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
      have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
      have hcw_le : |Ss.pinCoeff .weak| ≤ Ncr.eval a / P := (hcr_m .weak hw_mem).1
      have hca_le : |Ss.pinCoeff .amp| ≤ Ncr.eval a / P := (hcr_m .amp ha_mem).1
      have hlw_le : |Ss.eig .weak| ≤ Ncr.eval a / P := (hcr_m .weak hw_mem).2.1
      have hla_le : |Ss.eig .amp| ≤ Ncr.eval a / P := (hcr_m .amp ha_mem).2.1
      have hψw_le : ‖Ss.psi .weak‖ ≤ Ncr.eval a := (hcr_m .weak hw_mem).2.2.1
      have hψa_le : ‖Ss.psi .amp‖ ≤ Ncr.eval a := (hcr_m .amp ha_mem).2.2.1
      have hσ_op : ∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |Ss.sigmaFn u v| ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a u v := fun u v hu hv => by
        have h1 := abs_sigmaFn_le_of_bounds Ss (fun i hi => (hcr_m i hi).1) (fun i hi => (hcr_m i hi).2.2.1) hu hv
        linarith only [h1, show 2 * (Ncr.eval a / P) * Ncr.eval a * x2Norm a u v = 2 * Ncr.eval a ^ 2 / P * x2Norm a u v by ring]
      obtain ⟨hδG_bd, _, hcom_st⟩ := hcom_all β hβ hβcom_s
      obtain ⟨hT1_prep, hT1_pt, hT2_y0, hT3_pt, hT4_k, _, hT5_Q, _⟩ := hTube s hs_cc hβ
      change prepFnNorm a P C.H C.Jsp C.Kin (fun x => dilOp Wu x / (P * Δ)) (fun x => dilOp Wv x / (P * Δ)) ≤ tp.CD.eval a at hT1_prep
      change ∀ x ≥ 0, |dilOp Wu x| + |dilOp Wv x| ≤ tp.CD.eval a * P * Δ * (1 + x) ^ 4 at hT1_pt
      change y0FnNorm a P C.M (profEvalE ν β) Wu Wv ≤ tp.CZ.eval a * Δ at hT2_y0
      change ∀ x ≥ 0, |Wu x| + |Wv x| + |ys.remRu PF ρ χ F T hβ x| + |ys.remRv PF ρ χ F T hβ x| ≤ tp.CP.eval a * P * Δ * (1 + x) ^ 2 at hT3_pt
      change |y.k s| ≤ tp.K.eval a * Δ at hT4_k
      change |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ tp.Qstar.eval a * P * Δ at hT5_Q
      -- `|ys.b| ≤ (tp.K(a) + Ncr(a) * tp.Qstar(a)) * Δ`
      have hq_id : ys.b - y.k s = Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
          Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp := by
        have hg0 := hH3.2.1 s hs_cc hβ
        change ys.b - y.k s - (Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp) = 0 at hg0
        linarith only [hg0]
      have hb_tube : |ys.b| ≤ (tp.K.eval a + Ncr.eval a * tp.Qstar.eval a) * Δ := by
        have hbeq : ys.b = y.k s + Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp := by linarith only [hq_id]
        rw [hbeq]
        have htri : |y.k s + Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| ≤
            |y.k s| + |Ss.pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
            |Ss.pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| := by
          have h1 : |y.k s + Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| ≤
              |y.k s| + |Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak| +
              |Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          rwa [abs_mul, abs_mul] at h1
        have hmod : |Ss.pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
            |Ss.pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| ≤ Ncr.eval a * tp.Qstar.eval a * Δ := by
          have h1 : |Ss.pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
              |Ss.pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| ≤
              (Ncr.eval a / P) * (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := by
            have hA := mul_le_mul_of_nonneg_right hcw_le (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
            have hB := mul_le_mul_of_nonneg_right hca_le (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
            linarith only [hA, hB]
          calc |Ss.pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
                |Ss.pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp|
              ≤ (Ncr.eval a / P) * (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := h1
            _ ≤ (Ncr.eval a / P) * (tp.Qstar.eval a * P * Δ) :=
                mul_le_mul_of_nonneg_left hT5_Q (div_nonneg (Ncr.eval_nonneg ha_pos.le) hP_pos.le)
            _ = Ncr.eval a * tp.Qstar.eval a * Δ := by field_simp [hP_pos.ne']
        linarith only [htri, hT4_k, hmod]
      have hb_tube' : |ys.b| ≤ (1 + Ncr.eval a) * (tp.K.eval a + tp.Qstar.eval a) * Δ := by
        have hKnn := tp.K.eval_nonneg ha_pos.le
        have hQnn := tp.Qstar.eval_nonneg ha_pos.le
        have hNnn := Ncr.eval_nonneg ha_pos.le
        have h1 : tp.K.eval a + Ncr.eval a * tp.Qstar.eval a ≤ (1 + Ncr.eval a) * (tp.K.eval a + tp.Qstar.eval a) := by
          nlinarith only [hKnn, hQnn, hNnn]
        exact hb_tube.trans (mul_le_mul_of_nonneg_right h1 hΔ_pos.le)
      -- **Core estimate on `|Ss.sigmaFn (dilOp Vu) (dilOp Vv)|` via `Vu = Wu + q_w χ_w + q_a χ_a`**
      have hσ_dV : |Ss.sigmaFn (dilOp Vu) (dilOp Vv)| ≤
          2 * Ncr.eval a ^ 2 / √P * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * Δ := by
        have hcut_Kin : 0 ≤ cutPoint C.Kin P := by
          unfold cutPoint
          have hKin_pos : 0 < C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
          have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
          have hlogP_ge : |innerC0| / C.Kin ≤ Real.log P := by
            have h1 : Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) ≤ P :=
              (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s |>.trans'
                (by linarith only [Real.exp_pos (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2)])).trans hβP
            have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
            linarith only [h2, inv_pos.mpr hM_pos, div_nonneg (abs_nonneg innerC0) hKh_pos.le]
          have hnum : 0 ≤ C.Kin * Real.log P - innerC0 := by
            have h1 := (div_le_iff₀ hKin_pos).mp hlogP_ge
            linarith only [h1, le_abs_self innerC0]
          linarith only [div_nonneg hnum hP_pos.le]
        exact phase_sigma_dilOp_bound PF C hχ hβ ha_pos hP_pos hΔ_pos hcut_Kin
          (hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs))
          (hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs))
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.1
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.2
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).1
          ((hc_prof β hβc_s).1.mono Ioi_subset_Ici_self)
          ((hc_prof β hβc_s).2.1.mono Ioi_subset_Ici_self)
          hq_id hT1_prep hT1_pt hT5_Q
          (fun i hi => ⟨by simpa only [pow_zero, one_mul] using (hpin0 β hβ hβpin_s i hi).2.1,
            (hpin0 β hβ hβpin_s i hi).2.2.1⟩)
          hσ_op
      -- Bound `hQ_dil` consequences on `|σ(DV)|`, `2 a |b| |σ(DV)|`, and `|b| e |σ(Ḟ_a)|`
      have hQdil_bd := hQ_dil ν hν β hβQdil_s
      have hQdil_eq : Q_dil.eval a =
          8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
            (Npin0.eval a + 1)) * M₀.eval a)) +
          8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) +
          (Ncr.eval a + 1) * (Ng.eval a + 1) := by
        dsimp only [Q_dil]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const, eval_posOneAdd]; ring
      rw [hQdil_eq] at hQdil_bd
      have hσ_dV_small : |Ss.sigmaFn (dilOp Vu) (dilOp Vv)| ≤ 1 / 16 := by
        have hsqP_ge : β ^ (1 / 2 : ℝ) ≤ √P := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hβ_pos.le hβP (by norm_num)
        have hΔ_sqP : Δ / √P ≤ M₀.eval a * β ^ (1 / 2 - pExp ρ) := by
          unfold Δ deltaScale
          calc M₀.eval a * β ^ (1 - pExp ρ) / √P
              ≤ M₀.eval a * β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ) :=
                div_le_div_of_nonneg_left (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
                  (Real.rpow_pos_of_pos hβ_pos _) hsqP_ge
            _ = M₀.eval a * (β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ)) := by ring
            _ = M₀.eval a * β ^ (1 / 2 - pExp ρ) := by rw [← Real.rpow_sub hβ_pos]; congr 2; ring
        have hpow_le : β ^ (1 / 2 - pExp ρ) ≤ β ^ (-(pExp ρ - 3 / 4)) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        have hcoef : 2 * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * M₀.eval a ≤
            Q_dil.eval a := by
          rw [hQdil_eq]
          have h1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha1]
          have h2 : (1 : ℝ) ≤ Ng.eval a + 1 := by linarith only [Ng.eval_nonneg ha_pos.le]
          have h3 : tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a ≤
              (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1) := by
            linarith only [Npin0.eval_nonneg ha_pos.le]
          have hnn2 : 0 ≤ Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1)) * M₀.eval a := by
            have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le
            have := tp.Qstar.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
          have hA : Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * M₀.eval a ≤
              Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1)) * M₀.eval a :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg (Ncr.eval a))) (M₀.eval_nonneg ha_pos.le)
          have hB : (1 : ℝ) ≤ (a + 1) * (Ng.eval a + 1) := by nlinarith only [h1, h2]
          have hnn3 : 0 ≤ 8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) +
              (Ncr.eval a + 1) * (Ng.eval a + 1) := by
            have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity
          nlinarith only [hA, hB, hnn2, hnn3]
        calc |Ss.sigmaFn (dilOp Vu) (dilOp Vv)|
            ≤ 2 * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * (Δ / √P) := by
              linarith only [hσ_dV, show 2 * Ncr.eval a ^ 2 / √P * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * Δ =
                2 * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * (Δ / √P) by ring]
          _ ≤ 2 * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * (M₀.eval a * β ^ (-(pExp ρ - 3 / 4))) := by
              have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
              exact mul_le_mul_of_nonneg_left (hΔ_sqP.trans (mul_le_mul_of_nonneg_left hpow_le (M₀.eval_nonneg ha_pos.le))) (by positivity)
          _ ≤ Q_dil.eval a * β ^ (-(pExp ρ - 3 / 4)) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le _)
          _ ≤ 1 / 64 := by rw [hQdil_eq]; exact hQdil_bd
          _ ≤ 1 / 16 := by norm_num
      have hterm_dil : |2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv)| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos ha_pos]
        have hb_g : |ys.b| ≤ Ng.eval a * Δ := by
          have h1 := hH1s.2.2.2.2; change |ys.b| + |y.h s| + |c_v| ≤ Ng.eval a * Δ at h1
          linarith only [h1, abs_nonneg (y.h s), abs_nonneg c_v]
        have hsqP_ge : β ^ (1 / 2 : ℝ) ≤ √P := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hβ_pos.le hβP (by norm_num)
        have hΔ_sqP : Δ / √P ≤ M₀.eval a * β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by
          have hpow : β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ) = β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by
            dsimp only [ϑh]; rw [← Real.rpow_sub hβ_pos, ← Real.rpow_add hβ_pos]; congr 1; ring
          unfold Δ deltaScale
          calc M₀.eval a * β ^ (1 - pExp ρ) / √P
              ≤ M₀.eval a * β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ) :=
                div_le_div_of_nonneg_left (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
                  (Real.rpow_pos_of_pos hβ_pos _) hsqP_ge
            _ = M₀.eval a * (β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ)) := by ring
            _ = M₀.eval a * β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by rw [hpow]; ring
        have hCDQ : tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a ≤
            (Npin0.eval a + 1) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) := by
          have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
          have := tp.K.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le
          nlinarith only [this, tp.CD.eval_nonneg ha_pos.le, tp.Qstar.eval_nonneg ha_pos.le, tp.K.eval_nonneg ha_pos.le]
        have hcoef : 4 * a * Ng.eval a * Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a ≤ Q_dil.eval a := by
          rw [hQdil_eq]
          have h1 : a ≤ a + 1 := by linarith only []
          have h2 : Ng.eval a ≤ Ng.eval a + 1 := by linarith only []
          have h3 : Npin0.eval a + 1 ≤ (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1) := by
            have hCD := tp.CD.eval_nonneg ha_pos.le
            have hNp := Npin0.eval_nonneg ha_pos.le
            have hQs := tp.Qstar.eval_nonneg ha_pos.le
            nlinarith only [hCD, hNp, hQs]
          have hA : a * Ng.eval a ≤ (a + 1) * (Ng.eval a + 1) := mul_le_mul h1 h2 (Ng.eval_nonneg ha_pos.le) (by positivity)
          have hB : Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a ≤
              Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1)) * M₀.eval a :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (M₀.eval_nonneg ha_pos.le)
          have hAB := mul_le_mul hA hB
            (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [Npin0.eval_nonneg ha_pos.le])) (M₀.eval_nonneg ha_pos.le))
            (mul_nonneg (by linarith only [ha1]) (by linarith only [Ng.eval_nonneg ha_pos.le]))
          have hnn2 : 0 ≤ 8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) +
              (Ncr.eval a + 1) * (Ng.eval a + 1) := by
            have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity
          have hnn1 : 0 ≤ (a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
              (Npin0.eval a + 1)) * M₀.eval a) := by
            have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
            have := Ng.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
          linarith only [hAB, hnn1, hnn2, show 4 * a * Ng.eval a * Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a =
            4 * (a * Ng.eval a * (Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a)) by ring]
        have hsum_nn : 0 ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le; positivity
        calc 2 * a * |ys.b| * |Ss.sigmaFn (dilOp Vu) (dilOp Vv)|
            ≤ 2 * a * (Ng.eval a * Δ) * (2 * Ncr.eval a ^ 2 / √P * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * Δ) := by
              have h1 := mul_le_mul_of_nonneg_left hb_g (by positivity : 0 ≤ 2 * a)
              exact mul_le_mul h1 hσ_dV (abs_nonneg _) (by have := Ng.eval_nonneg ha_pos.le; positivity)
          _ = 4 * a * Ng.eval a * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * (Δ / √P) * Δ := by ring
          _ ≤ 4 * a * Ng.eval a * Ncr.eval a ^ 2 * ((Npin0.eval a + 1) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a)) *
                (M₀.eval a * β ^ (-(pExp ρ - 3 / 4)) * ϑh β) * Δ := by
              have := Ng.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le
              have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
              gcongr
          _ = (4 * a * Ng.eval a * Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a * β ^ (-(pExp ρ - 3 / 4))) *
                ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by ring
          _ ≤ (1 / 64) * ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
              have h1 : 4 * a * Ng.eval a * Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a * β ^ (-(pExp ρ - 3 / 4)) ≤ 1 / 64 := by
                have hA := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le (-(pExp ρ - 3 / 4)))
                rw [hQdil_eq] at hA; exact hA.trans hQdil_bd
              have hpos : 0 ≤ ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ :=
                mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) hsum_nn) hΔ_pos.le
              have := mul_le_mul_of_nonneg_right h1 hpos
              linarith only [this]
          _ ≤ (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
              have hpos : 0 ≤ ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ :=
                mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) hsum_nn) hΔ_pos.le
              linarith only [hpos]
      -- **Far cutoff `σ((1 - χ) Fa)` estimate + `Xi ≥ 4`**
      have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
      have hXi_mul : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
      have hXi_ge4 : 4 ≤ Xi := by
        have hBb := hB_big ν hν β hβB_s (y.K s) ⟨hH1s.1, hH1s.2.1⟩
        unfold Xi ChartState.Xi ChartState.lam
        have hXi_eq : C.R / Real.exp ((calW β - B) / 2 + y.h s) =
            Real.exp ((B - calW β) / 2 - y.h s + Real.log C.R) := by
          conv_rhs => rw [Real.exp_add, Real.exp_log hR0]
          rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]; congr 2; ring
        change 4 ≤ C.R / Real.exp ((calW β - B) / 2 + y.h s)
        rw [hXi_eq]
        have hlogR : -|Real.log (3 * C.R)| - 2 ≤ Real.log C.R := by
          have h1 : Real.log (3 * C.R) = Real.log 3 + Real.log C.R := Real.log_mul (by norm_num) hR0.ne'
          have hlog3 : Real.log 3 ≤ 2 := by
            have := Real.log_le_log (by norm_num) ((by linarith only [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2))
            rwa [Real.log_exp] at this
          linarith only [neg_abs_le (Real.log (3 * C.R)), h1, hlog3]
        have hexp4 : 4 ≤ Real.exp (4 : ℝ) := by linarith only [Real.add_one_le_exp (4 : ℝ)]
        have hBsub : calW β + (2 * |Real.log (3 * C.R)| + 20) ≤ B := hBb.2.2.1
        exact hexp4.trans (Real.exp_le_exp.mpr (by linarith only [hBsub, hlogR, (abs_le.mp hh_abs).2, abs_nonneg (Real.log (3 * C.R))]))
      have h1mχ_cont : Continuous (fun x => 1 - χ (ys.lam ρ * x)) :=
        continuous_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id))
      have h1mχ_le1 : ∀ x, |1 - χ (ys.lam ρ * x)| ≤ 1 := fun x => by
        obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x)
        rw [abs_of_nonneg (by linarith only [h1])]; linarith only [h0]
      have hFaU_mem : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Ncol.eval a * P) ha_pos 1
          ((hc_prof β hβc_s).2.2.1.mono Ioi_subset_Ici_self) fun x hx => by
            have := (hcol_all β hβ hβcol_s).2.1 x hx.le; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
      have hFaV_mem : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Ncol.eval a * P) ha_pos 1
          ((hc_prof β hβc_s).2.2.2.mono Ioi_subset_Ici_self) fun x hx => by
            have := (hcol_all β hβ hβcol_s).2.1 x hx.le; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
      have h1mχFa_mem := x2Norm_mul_bdd_le h1mχ_cont h1mχ_le1 hFaU_mem hFaV_mem
      have hσ_1mχFa : |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤ 20000 * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ) :=
        phase_sigma_1mχFa_bound PF C hχ hβ ha_pos ha1 (by linarith only [ha5]) hP_pos hβ_pos hlogβ_le_a
          hlam_pos hXi_mul hXi_ge4 h1mχ_le1 h1mχFa_mem (hcol_all β hβ hβcol_s).2.1 hσ_op
      have hQ34_bd := hQ_34 ν hν β hβQ34_s
      have hQ34_eq : Q_34.eval a = Ncr.eval a ^ 2 +
          40000 * ((a + 1) * (Ncr.eval a + 1) * (Ncr.eval a ^ 2 * Ncol.eval a)) := by
        dsimp only [Q_34]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const, eval_posOneAdd]; ring
      rw [hQ34_eq] at hQ34_bd
      have hσ_1mχFa_small : |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤ 1 / 16 := by
        have h1 : 20000 * Ncr.eval a ^ 2 * Ncol.eval a ≤ Q_34.eval a := by
          rw [hQ34_eq]
          have hA : (1 : ℝ) ≤ (a + 1) * (Ncr.eval a + 1) := by nlinarith only [ha1, Ncr.eval_nonneg ha_pos.le]
          have hnn : 0 ≤ Ncr.eval a ^ 2 * Ncol.eval a := by have := Ncol.eval_nonneg ha_pos.le; positivity
          nlinarith only [hA, hnn, sq_nonneg (Ncr.eval a)]
        have hpow : β ^ (-2 : ℝ) ≤ β ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        calc |Ss.sigmaFn _ _| ≤ 20000 * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ) := hσ_1mχFa
          _ ≤ Q_34.eval a * β ^ (-(3 / 4 : ℝ)) := mul_le_mul h1 hpow (Real.rpow_nonneg hβ_pos.le _) (Q_34.eval_nonneg ha_pos.le)
          _ ≤ 1 / 64 := by rw [hQ34_eq]; exact hQ34_bd
          _ ≤ 1 / 16 := by norm_num
      -- **Bracket lower bound `1 / 2 ≤ B_eff`**
      set B_eff : ℝ := ys.A + Ss.sigmaFn (dilOp Vu) (dilOp Vv) - 2 * ys.b * (1 - Ss.deltaG) -
        Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)
      have h1mδG : |1 - Ss.deltaG| ≤ 1 / 16 := by
        have h1 : |1 - Ss.deltaG| ≤ Ncom.eval a * μ := by rwa [abs_sub_comm]
        have h2 : Ncom.eval a * μ ≤ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ := by
          have hNcom_nn := Ncom.eval_nonneg ha_pos.le; have hNcr_nn := Ncr.eval_nonneg ha_pos.le
          have hprod_nn : 0 ≤ Ncom.eval a * Ncr.eval a := mul_nonneg hNcom_nn hNcr_nn
          nlinarith only [hNcom_nn, hNcr_nn, hprod_nn, hμ_pos]
        linarith only [h1, h2, hμ_Q, hϑ_le1]
      have hBeff_ge : 1 / 2 ≤ B_eff := by
        have h2bδ : |2 * ys.b * (1 - Ss.deltaG)| ≤ 1 / 16 := by
          rw [abs_mul, abs_mul, abs_two]
          have h1 := mul_le_mul hb_le32 h1mδG (abs_nonneg _) (by norm_num)
          linarith only [h1]
        dsimp only [B_eff]
        linarith only [hA_lo, (abs_le.mp hσ_dV_small).1, (abs_le.mp h2bδ).2, (abs_le.mp hσ_1mχFa_small).2]
      -- **Rewrite `(fimiv7:hs)` moving `hs_v * σ((1 - χ) Fa)` to the LHS (`hs_v * B_eff = rhs_tot`)**
      have hhs_eq := (hpart1 s hs hβ).2
      -- Prove `MemLp` for all profile, cutoff, and commutator pieces
      have hF0U_mem : MemLp (fun x => (refF0U ν β x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Nprof.eval a * P ^ 2) ha_pos 2
          ((hc_prof β hβc_s).1.mono Ioi_subset_Ici_self) fun x hx => by
            have hpt := (hprof_all β hβprof_s (y.h s) (by linarith only [hh_abs])).2 x hx.le
            change |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 at hpt
            linarith only [hpt, abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x), abs_nonneg (ys.yh ν x)]
      have hyh_mem : MemLp (fun x => (ys.yh ν x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Nprof.eval a * P ^ 2) ha_pos 2
          (((hc_prof β hβc_s).2.1.sub continuousOn_const).mono Ioi_subset_Ici_self) fun x hx => by
            have hpt := (hprof_all β hβprof_s (y.h s) (by linarith only [hh_abs])).2 x hx.le
            change |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 at hpt
            linarith only [hpt, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x)]
      obtain ⟨hSdotU_mem, hSdotV_mem⟩ := hSdot_mem β hβSdot_s
      have h0_mem : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simp only [Complex.ofReal_zero]
        exact (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a))
      have hVu_mem : MemLp (fun x => (Vu x : ℂ)) 2 (ouMeasure a) := by
        have hF_c2 := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
        have hc : ContinuousOn Vu (Ici 0) :=
          (hχ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((continuous_const.mul (hF_c2.continuous.comp (continuous_const.mul continuous_id))).continuousOn.sub
              (hc_prof β hβc_s).1)
        obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hc.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
        refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mv) ha_pos (hc.mono Ioi_subset_Ici_self) fun x hx => ?_
        by_cases hle : x ≤ 2 * Xi
        · have := hMv x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mv)
        · have h2R : 2 * C.R ≤ |ys.lam ρ * x| := by
            rw [abs_of_pos (mul_pos hlam_pos hx)]
            have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge hle) hlam_pos.le
            have hXi_mul : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
            nlinarith only [h1, hXi_mul]
          unfold Vu ChartState.cutVu; rw [hχ.2.2.2.2 _ h2R, zero_mul, abs_zero]; exact le_max_left 0 Mv
      have hVv_mem : MemLp (fun x => (Vv x : ℂ)) 2 (ouMeasure a) := by
        have hT_c2 := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
        have hc : ContinuousOn Vv (Ici 0) :=
          (hχ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((((continuous_const.mul ((hT_c2.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn).sub
              (hc_prof β hβc_s).2.1).add continuousOn_const)
        obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hc.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
        refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mv) ha_pos (hc.mono Ioi_subset_Ici_self) fun x hx => ?_
        by_cases hle : x ≤ 2 * Xi
        · have := hMv x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mv)
        · have h2R : 2 * C.R ≤ |ys.lam ρ * x| := by
            rw [abs_of_pos (mul_pos hlam_pos hx)]
            have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge hle) hlam_pos.le
            nlinarith only [h1, hXi_mul]
          unfold Vv ChartState.cutVv; rw [hχ.2.2.2.2 _ h2R, zero_mul, abs_zero]; exact le_max_left 0 Mv
      obtain ⟨hhs_burn_mem, hnu_mem, hnv_mem, hburn_xN⟩ := hburn_s s hs
      change MemLp (fun x => (burnDensity ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) at hhs_burn_mem
      change MemLp (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) at hnu_mem
      change MemLp (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) at hnv_mem
      change xNorm a (burnDensity ν ρ χ F T ys) ≤ Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹) at hburn_xN
      -- Commutator `diffCommU, diffCommV`
      let diffCommU : ℝ → ℝ := fun x =>
        ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zu x + 2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zu x
      let diffCommV : ℝ → ℝ := fun x =>
        ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zv x + 2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zv x
      have hZu_c1 : ContDiffOn ℝ 1 Zu (Ioi 0) := by
        have hF_c2 := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
        have hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.1
        exact ((contDiff_const.mul ((hF_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id))).contDiffOn).sub
          (((hprofF_c.of_le (by simp)).mono Ioi_subset_Ici_self).congr fun x hx => Dyn.V.profF_eq_pc1 (le_of_lt hx))
      have hZv_c1 : ContDiffOn ℝ 1 Zv (Ioi 0) := by
        have hT_c2 := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
        have hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν β) (Ici 0) :=
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.2
        exact (((contDiff_const.mul (((hT_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).contDiffOn).sub
          (((hprofW_c.of_le (by simp)).mono Ioi_subset_Ici_self).congr fun x hx => Dyn.V.profW_eq_pc1 (le_of_lt hx))).add contDiffOn_const
      have hcomm_mem : ∀ (Z : ℝ → ℝ), ContDiffOn ℝ 1 Z (Ioi 0) →
          MemLp (fun x => ((ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Z x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Z x : ℝ) : ℂ)) 2 (ouMeasure a) := fun Z hZ => by
        have hZc : ContinuousOn Z (Ioi 0) := hZ.continuousOn
        have hZd : ContinuousOn (deriv Z) (Ioi 0) :=
          (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hZ).2).congr fun x hx => by
            rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
        have hc1 : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
          (contDiff_infty_deriv hχ.1).continuous.comp (continuous_const.mul continuous_id)
        have hc2 : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) :=
          (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp (continuous_const.mul continuous_id)
        have hcont : ContinuousOn (fun x => ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Z x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Z x) (Ioi 0) :=
          ((continuousOn_const.mul hc2.continuousOn).mul hZc).add ((continuousOn_const.mul hc1.continuousOn).mul hZd)
        have hsub : Icc Xi (2 * Xi) ⊆ Ioi (0 : ℝ) := fun x hx => by show 0 < x; linarith only [hXi_ge4, hx.1]
        obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
        refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mc) ha_pos hcont fun x hx => ?_
        by_cases hmem : x ∈ Icc Xi (2 * Xi)
        · have := hMc x hmem; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mc)
        · have hzero : deriv χ (ys.lam ρ * x) = 0 ∧ deriv (deriv χ) (ys.lam ρ * x) = 0 := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hmem
            rcases hmem with hlt | hgt
            · have hltR : |ys.lam ρ * x| < C.R := by
                rw [abs_of_pos (mul_pos hlam_pos hx)]
                have h1 := mul_lt_mul_of_pos_left hlt hlam_pos
                linarith only [h1, hXi_mul]
              have hev : χ =ᶠ[𝓝 (ys.lam ρ * x)] fun _ => 1 := by
                filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hltR] with y hy
                exact hχ.2.2.2.1 y hy.le
              exact ⟨hev.deriv_eq.trans (deriv_const _ _),
                (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
            · have hgt2R : 2 * C.R < |ys.lam ρ * x| := by
                rw [abs_of_pos (mul_pos hlam_pos hx)]
                have h1 := mul_lt_mul_of_pos_left hgt hlam_pos
                linarith only [h1, hXi_mul]
              have hev : χ =ᶠ[𝓝 (ys.lam ρ * x)] fun _ => 0 := by
                filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt2R] with y hy
                exact hχ.2.2.2.2 y hy.le
              exact ⟨hev.deriv_eq.trans (deriv_const _ _),
                (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
          rw [hzero.1, hzero.2]; simp only [mul_zero, zero_mul, add_zero, abs_zero]; exact le_max_left 0 Mc
      have hcommU_mem : MemLp (fun x => (diffCommU x : ℂ)) 2 (ouMeasure a) := hcomm_mem Zu hZu_c1
      have hcommV_mem : MemLp (fun x => (diffCommV x : ℂ)) 2 (ouMeasure a) := hcomm_mem Zv hZv_c1
      have hcmul_m : ∀ (k : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => ((k * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun k f hf => by
        have heq : (fun x => ((k * f x : ℝ) : ℂ)) = fun x => (k : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
        rw [heq]; exact hf.const_mul (k : ℂ)
      have hadd_m : ∀ (f g : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f g hf hg => by
        have heq : (fun x => ((f x + g x : ℝ) : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) := by funext x; push_cast; rfl
        rw [heq]; exact hf.add hg
      have h1mχF0_mem := x2Norm_mul_bdd_le h1mχ_cont h1mχ_le1 hF0U_mem h0_mem
      have h1mχSd_mem := x2Norm_mul_bdd_le h1mχ_cont h1mχ_le1 hSdotU_mem hSdotV_mem
      have h1mχyh_mem := x2Norm_mul_bdd_le h1mχ_cont h1mχ_le1 h0_mem hyh_mem
      -- Split `Ss.sigmaFn restU restV` cleanly into its 10 bounded pieces!
      let restU : ℝ → ℝ := fun x =>
        nonlinExpOnlyU ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
          e * (refF0U ν β x - refSdotU ν β x) - μ * Vu x + y.cutResU' ν ρ χ F T (Icc s₀ S) s x
      let restV : ℝ → ℝ := fun x =>
        nonlinExpOnlyV ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
          ε * ys.yh ν x - e * refSdotV ν β x + y.cutResV' ν ρ χ F T (Icc s₀ S) s x
      have hrest_split : Ss.sigmaFn restU restV =
          Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) +
          e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
          (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
          ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
          (-μ) * Ss.sigmaFn Vu (fun _ => 0) +
          (-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV +
          (-c_v) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x) +
          (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
          e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
          (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x) :=
        phase_rest_split_eq PF hβ hnu_mem hnv_mem hF0U_mem hSdotU_mem hSdotV_mem hyh_mem h0_mem
          hVu_mem hcommU_mem hcommV_mem h1mχFa_mem h1mχF0_mem h1mχSd_mem h1mχyh_mem
      -- Now bound each of the remaining 11 RHS pieces cleanly!
      -- Piece 1: `|ks_v| ≤ Cpin * tp.CZ.eval a * Δ`
      have hT_ks : |ks_v| ≤ Cpin * tp.CZ.eval a * Δ := by
        have hks_eq : ks_v = ys.phik PF ρ χ F T hβ :=
          (hH3.2.2.1 s hs_cc hβ).derivWithin (hctx.uniqueDiffOn s hs_cc)
        have hphik_eq : ys.phik PF ρ χ F T hβ = P * pinFnAt wPin ν β Wu Wv :=
          ((hcom_st ys F T hβ rfl hVu_mem hVv_mem).2.2.2 (hH3.2.1 s hs_cc hβ)).1
        have hWv_cont : ContinuousOn Wv (Icc (1 / 4 : ℝ) 2) :=
          (hfw hχ hctx s hs_cc hβ hβfw_s).mono fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
        have hstrip_bdd : BddAbove ((fun x => max |Wu x| |Wv x|) '' stripSet P C.M) := by
          refine ⟨tp.CP.eval a * P * Δ * (1 + (1 + (C.M * Real.log P + |innerC0|) / P)) ^ 2, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          have hx_le : x ≤ 1 + (C.M * Real.log P + |innerC0|) / P := by
            have h1 := (abs_le.mp hx.2).2; unfold etaCoord at h1
            have h2 : x - 1 ≤ (C.M * Real.log P + |innerC0|) / P := by
              rw [le_div_iff₀ hP_pos]; linarith only [h1, neg_abs_le innerC0]
            linarith only [h2]
          have hT3 := hT3_pt x hx.1
          have hmax : max |Wu x| |Wv x| ≤ tp.CP.eval a * P * Δ * (1 + x) ^ 2 :=
            max_le (by linarith only [hT3, abs_nonneg (Wv x), abs_nonneg (ys.remRu PF ρ χ F T hβ x), abs_nonneg (ys.remRv PF ρ χ F T hβ x)])
              (by linarith only [hT3, abs_nonneg (Wu x), abs_nonneg (ys.remRu PF ρ χ F T hβ x), abs_nonneg (ys.remRv PF ρ χ F T hβ x)])
          have h1x_sq : (1 + x) ^ 2 ≤ (1 + (1 + (C.M * Real.log P + |innerC0|) / P)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx_le]) 2
          exact hmax.trans (mul_le_mul_of_nonneg_left h1x_sq (by have := tp.CP.eval_nonneg ha_pos.le; positivity))
        have hWv_bd : ∀ x ∈ stripSet P C.M, |Wv x| ≤ tp.CZ.eval a * Δ := fun x hx => by
          have h1 : |Wv x| ≤ stripSupFn P C.M Wu Wv :=
            (le_max_right |Wu x| |Wv x|).trans (le_csSup hstrip_bdd ⟨x, hx, rfl⟩)
          have h2 : stripSupFn P C.M Wu Wv ≤ y0FnNorm a P C.M (profEvalE ν β) Wu Wv := by
            unfold y0FnNorm
            linarith only [mul_nonneg (Real.rpow_nonneg ha_pos.le (-(1 / 4 : ℝ))) (xNorm_nonneg a (fun x => √(profEvalE ν β x) * Wu x))]
          exact h1.trans (h2.trans hT2_y0)
        rw [hks_eq, hphik_eq]
        have h1 := hpinfn_all β hβpinfn_s Wu Wv (tp.CZ.eval a * Δ)
          (mul_nonneg (tp.CZ.eval_nonneg ha_pos.le) hΔ_pos.le) hWv_cont hWv_bd
        linarith only [h1]
      -- Piece 2: `|c_w (λ_w + ε) q_w + c_a (λ_a + ε) q_a| ≤ (ϑh β / 16) * (CD + Qstar + K) * Δ`
      have hT_mod : |Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
          Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        have hε_bd : |ε| ≤ Ng.eval a * β ^ (-pExp ρ) + 2 * μ := by
          have hε_nn : 0 ≤ ε := by unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ_pos.le)
          rw [abs_of_nonneg hε_nn]; linarith only [hε_le_em, he_hi]
        have hfac : ∀ i ∈ centralModes, |Ss.pinCoeff i * (Ss.eig i + ε)| ≤
            (Ncr.eval a / P) * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) := fun i hi => by
          rw [abs_mul]
          have hc := (hcr_m i hi).1
          have hl := (hcr_m i hi).2.1
          have h1 : |Ss.eig i + ε| ≤ Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ :=
            (abs_add_le _ _).trans (by linarith only [hl, hε_bd])
          exact mul_le_mul hc h1 (abs_nonneg _) (div_nonneg (Ncr.eval_nonneg ha_pos.le) hP_pos.le)
        have hrate : Ncr.eval a * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) ≤ ϑh β / 16 := by
          have hr1 : Ncr.eval a ^ 2 / P ≤ ϑh β / 64 := by
            have hP_rpow : β ^ (3 / 4 : ℝ) * (ϑh β)⁻¹ ≤ P := by
              have heq : β ^ (3 / 4 : ℝ) * (ϑh β)⁻¹ = β := by
                dsimp only [ϑh]; rw [← Real.rpow_neg hβ_pos.le, neg_neg, ← Real.rpow_add hβ_pos]; norm_num
              rw [heq]; exact hβP
            have h1 : Ncr.eval a ^ 2 / P ≤ Ncr.eval a ^ 2 * β ^ (-(3 / 4 : ℝ)) * ϑh β := by
              rw [div_le_iff₀ hP_pos]
              have hinv : 1 ≤ β ^ (-(3 / 4 : ℝ)) * ϑh β * P := by
                have hA : β ^ (-(3 / 4 : ℝ)) * ϑh β = β⁻¹ := by
                  dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos, show -(3 / 4 : ℝ) + -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
                rw [hA, inv_mul_eq_div, one_le_div hβ_pos]; exact hβP
              calc Ncr.eval a ^ 2 = Ncr.eval a ^ 2 * 1 := (mul_one _).symm
                _ ≤ Ncr.eval a ^ 2 * (β ^ (-(3 / 4 : ℝ)) * ϑh β * P) := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
                _ = Ncr.eval a ^ 2 * β ^ (-(3 / 4 : ℝ)) * ϑh β * P := by ring
            have h2 : Ncr.eval a ^ 2 * β ^ (-(3 / 4 : ℝ)) ≤ 1 / 64 := by
              have hnn : 0 ≤ 40000 * ((a + 1) * (Ncr.eval a + 1) * (Ncr.eval a ^ 2 * Ncol.eval a)) := by
                have := Ncr.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; positivity
              exact (mul_le_mul_of_nonneg_right (by linarith only [hnn] : Ncr.eval a ^ 2 ≤ _) (Real.rpow_nonneg hβ_pos.le _)).trans hQ34_bd
            exact h1.trans (by nlinarith only [h2, Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))])
          have hr2 : Ncr.eval a * (Ng.eval a * β ^ (-pExp ρ)) ≤ ϑh β / 64 := by
            have hpow : β ^ (-pExp ρ) = β ^ (-(pExp ρ - 1 / 4)) * ϑh β := by
              dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos]; congr 1; ring
            have hpow2 : β ^ (-(pExp ρ - 1 / 4)) ≤ β ^ (-(pExp ρ - 3 / 4)) :=
              Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
            have hcoef : Ncr.eval a * Ng.eval a ≤ Q_dil.eval a := by
              rw [hQdil_eq]
              have h1 : Ncr.eval a * Ng.eval a ≤ (Ncr.eval a + 1) * (Ng.eval a + 1) := by
                have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; nlinarith only [this, Ncr.eval_nonneg ha_pos.le]
              have hnn : 0 ≤ 8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
                  (Npin0.eval a + 1)) * M₀.eval a)) +
                  8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) := by
                have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
                have := Ng.eval_nonneg ha_pos.le; have := Ncr.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
              linarith only [h1, hnn]
            calc Ncr.eval a * (Ng.eval a * β ^ (-pExp ρ))
                = (Ncr.eval a * Ng.eval a * β ^ (-(pExp ρ - 1 / 4))) * ϑh β := by rw [hpow]; ring
              _ ≤ (Q_dil.eval a * β ^ (-(pExp ρ - 3 / 4))) * ϑh β := by
                  have hA := mul_le_mul hcoef hpow2 (Real.rpow_nonneg hβ_pos.le _) (Q_dil.eval_nonneg ha_pos.le)
                  exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hβ_pos.le _)
              _ ≤ (1 / 64) * ϑh β := by rw [hQdil_eq]; exact mul_le_mul_of_nonneg_right hQdil_bd (Real.rpow_nonneg hβ_pos.le _)
              _ = ϑh β / 64 := by ring
          have hr3 : Ncr.eval a * (2 * μ) ≤ ϑh β / 64 := by
            have h1 : 2 * Ncr.eval a * μ ≤ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ := by
              have hNcom_nn := Ncom.eval_nonneg ha_pos.le; have hNcr_nn := Ncr.eval_nonneg ha_pos.le
              have hprod_nn : 0 ≤ Ncom.eval a * Ncr.eval a := mul_nonneg hNcom_nn hNcr_nn
              nlinarith only [hNcom_nn, hNcr_nn, hprod_nn, hμ_pos]
            linarith only [h1, hμ_Q]
          have h1 : Ncr.eval a * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) =
              Ncr.eval a ^ 2 / P + Ncr.eval a * (Ng.eval a * β ^ (-pExp ρ)) + Ncr.eval a * (2 * μ) := by ring
          linarith only [h1, hr1, hr2, hr3, Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))]
        have htri : |Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp| ≤
            (Ncr.eval a / P) * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) *
              (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := by
          have h1 := abs_add_le
            (Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak)
            (Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp)
          rw [abs_mul (Ss.pinCoeff .weak * (Ss.eig .weak + ε)),
            abs_mul (Ss.pinCoeff .amp * (Ss.eig .amp + ε))] at h1
          have hA := mul_le_mul_of_nonneg_right (hfac .weak hw_mem) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
          have hB := mul_le_mul_of_nonneg_right (hfac .amp ha_mem) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
          linarith only [h1, hA, hB]
        have hsum_nn : 0 ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le; positivity
        calc |Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp|
            ≤ (Ncr.eval a / P) * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) *
                (tp.Qstar.eval a * P * Δ) :=
              htri.trans (mul_le_mul_of_nonneg_left hT5_Q (by have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity))
          _ = Ncr.eval a * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) * tp.Qstar.eval a * Δ := by
              field_simp [hP_pos.ne']
          _ ≤ (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
              have hQle : tp.Qstar.eval a ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
                linarith only [tp.CD.eval_nonneg ha_pos.le, tp.K.eval_nonneg ha_pos.le]
              have h1 := mul_le_mul hrate hQle (tp.Qstar.eval_nonneg ha_pos.le) (by positivity)
              exact mul_le_mul_of_nonneg_right h1 hΔ_pos.le
      -- Piece 3: `|-(2 a b) * σ((1-χ) Fa)| ≤ (ϑh β / 16) * (CD + Qstar + K) * Δ`
      have hT_farFa : |-(2 * a * ys.b) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos ha_pos]
        have hpow : β ^ (-2 : ℝ) ≤ β ^ (-(3 / 4 : ℝ)) * ϑh β := by
          dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        have hcoef : 40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a ≤ Q_34.eval a := by
          rw [hQ34_eq]
          have h1 : a ≤ a + 1 := by linarith only []
          have hnn : 0 ≤ (Ncr.eval a + 1) * (Ncr.eval a ^ 2 * Ncol.eval a) := by
            have := Ncr.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; positivity
          have hA := mul_le_mul_of_nonneg_right h1 hnn
          linarith only [hA, sq_nonneg (Ncr.eval a), show 40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a =
            40000 * (a * ((Ncr.eval a + 1) * (Ncr.eval a ^ 2 * Ncol.eval a))) by ring]
        have hKQ : tp.K.eval a + tp.Qstar.eval a ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          linarith only [tp.CD.eval_nonneg ha_pos.le]
        have h1 : 2 * a * |ys.b| * |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
              (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤
            (40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ)) *
              (tp.K.eval a + tp.Qstar.eval a) * Δ := by
          have hA := mul_le_mul_of_nonneg_left hb_tube' (by positivity : 0 ≤ 2 * a)
          have hB := mul_le_mul hA hσ_1mχFa (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; positivity)
          linarith only [hB]
        have h2 : 40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ) ≤ ϑh β / 16 := by
          calc 40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ)
              ≤ Q_34.eval a * (β ^ (-(3 / 4 : ℝ)) * ϑh β) :=
                mul_le_mul hcoef hpow (Real.rpow_nonneg hβ_pos.le _) (Q_34.eval_nonneg ha_pos.le)
            _ = (Q_34.eval a * β ^ (-(3 / 4 : ℝ))) * ϑh β := by ring
            _ ≤ (1 / 64) * ϑh β := by rw [hQ34_eq]; exact mul_le_mul_of_nonneg_right hQ34_bd (Real.rpow_nonneg hβ_pos.le _)
            _ ≤ ϑh β / 16 := by linarith only [Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))]
        have hKQ_nn : 0 ≤ tp.K.eval a + tp.Qstar.eval a := add_nonneg (tp.K.eval_nonneg ha_pos.le) (tp.Qstar.eval_nonneg ha_pos.le)
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul h2 hKQ hKQ_nn (by positivity)) hΔ_pos.le)
      -- Piece 4: `|b * e * σ(Ḟ_a)| ≤ (ϑh β / 16) * (CD + Qstar + K) * Δ`
      have hT_FaDot : |ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        rw [abs_mul, abs_mul, abs_of_nonneg he_nn]
        have hσ_fd : |Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)| ≤ 2 * Ncr.eval a ^ 3 * √P := by
          have hP32 : P ^ (3 / 2 : ℝ) = P * √P := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hP_pos.le (by norm_num)]; congr 1; norm_num
          calc |Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)|
              ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a (refFaDotU ν β) (refFaDotV ν β) := hσ_op _ _ hFaDotU_mem hFaDotV_mem
            _ ≤ 2 * Ncr.eval a ^ 2 / P * (Ncr.eval a * P ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hFaDot_x2 (by positivity)
            _ = 2 * Ncr.eval a ^ 3 * √P := by rw [hP32]; field_simp [hP_pos.ne']
        have hsqP_hi : √P ≤ 2 * a * β ^ (1 / 2 : ℝ) := by
          have ha2 : 2 * a ≤ (2 * a) ^ 2 := by nlinarith only [ha1]
          have h1 : P ≤ (2 * a) ^ 2 * β := by nlinarith only [hP_hi, ha2, hβ_pos]
          calc √P ≤ √((2 * a) ^ 2 * β) := Real.sqrt_le_sqrt h1
            _ = √((2 * a) ^ 2) * √β := Real.sqrt_mul (sq_nonneg _) _
            _ = 2 * a * β ^ (1 / 2 : ℝ) := by rw [Real.sqrt_sq (by linarith only [ha_pos]), Real.sqrt_eq_rpow]
        have hpow_eq : β ^ (1 / 2 : ℝ) * β ^ (-pExp ρ) = β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by
          dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos, ← Real.rpow_add hβ_pos]; congr 1; ring
        have hrate : (1 + Ncr.eval a) * Ng.eval a * (2 * Ncr.eval a ^ 3 * (2 * a * β ^ (1 / 2 : ℝ))) * β ^ (-pExp ρ) ≤
            ϑh β / 16 := by
          have hcoef : 4 * a * Ncr.eval a ^ 3 * (1 + Ncr.eval a) * Ng.eval a ≤ Q_dil.eval a := by
            rw [hQdil_eq]
            have h1 : a ≤ a + 1 := by linarith only []
            have h2 : Ng.eval a ≤ Ng.eval a + 1 := by linarith only []
            have hA := mul_le_mul h1 h2 (Ng.eval_nonneg ha_pos.le) (by positivity)
            have hnn1 : 0 ≤ Ncr.eval a ^ 3 * (Ncr.eval a + 1) := by have := Ncr.eval_nonneg ha_pos.le; positivity
            have hnn2 : 0 ≤ 8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
                (Npin0.eval a + 1)) * M₀.eval a)) + (Ncr.eval a + 1) * (Ng.eval a + 1) := by
              have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
              have := Ng.eval_nonneg ha_pos.le; have := Ncr.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
            have hB := mul_le_mul_of_nonneg_right hA hnn1
            have hB_nn : 0 ≤ (a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1)) :=
              mul_nonneg (mul_nonneg (by linarith only [ha1]) (by linarith only [Ng.eval_nonneg ha_pos.le])) hnn1
            calc 4 * a * Ncr.eval a ^ 3 * (1 + Ncr.eval a) * Ng.eval a
                = 4 * (a * Ng.eval a * (Ncr.eval a ^ 3 * (Ncr.eval a + 1))) := by ring
              _ ≤ 4 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1))) :=
                  mul_le_mul_of_nonneg_left hB (by norm_num)
              _ ≤ 8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1))) := by linarith only [hB_nn]
              _ = 8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) := by ring
              _ ≤ _ := by linarith only [hnn2]
          calc (1 + Ncr.eval a) * Ng.eval a * (2 * Ncr.eval a ^ 3 * (2 * a * β ^ (1 / 2 : ℝ))) * β ^ (-pExp ρ)
              = (4 * a * Ncr.eval a ^ 3 * (1 + Ncr.eval a) * Ng.eval a) * (β ^ (1 / 2 : ℝ) * β ^ (-pExp ρ)) := by ring
            _ = (4 * a * Ncr.eval a ^ 3 * (1 + Ncr.eval a) * Ng.eval a) * β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by rw [hpow_eq]; ring
            _ ≤ (Q_dil.eval a * β ^ (-(pExp ρ - 3 / 4))) * ϑh β :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le _)) (Real.rpow_nonneg hβ_pos.le _)
            _ ≤ (1 / 64) * ϑh β := by rw [hQdil_eq]; exact mul_le_mul_of_nonneg_right hQdil_bd (Real.rpow_nonneg hβ_pos.le _)
            _ ≤ ϑh β / 16 := by linarith only [Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))]
        have hKQ : tp.K.eval a + tp.Qstar.eval a ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          linarith only [tp.CD.eval_nonneg ha_pos.le]
        have hKQ_nn : 0 ≤ tp.K.eval a + tp.Qstar.eval a := add_nonneg (tp.K.eval_nonneg ha_pos.le) (tp.Qstar.eval_nonneg ha_pos.le)
        calc |ys.b| * e * |Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)|
            ≤ ((1 + Ncr.eval a) * (tp.K.eval a + tp.Qstar.eval a) * Δ) * (Ng.eval a * β ^ (-pExp ρ)) *
                (2 * Ncr.eval a ^ 3 * (2 * a * β ^ (1 / 2 : ℝ))) := by
              have h1 := mul_le_mul hb_tube' he_hi he_nn (by have := Ncr.eval_nonneg ha_pos.le; positivity)
              have h2 := hσ_fd.trans (mul_le_mul_of_nonneg_left hsqP_hi (by have := Ncr.eval_nonneg ha_pos.le; positivity))
              exact mul_le_mul h1 h2 (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity)
          _ = ((1 + Ncr.eval a) * Ng.eval a * (2 * Ncr.eval a ^ 3 * (2 * a * β ^ (1 / 2 : ℝ))) * β ^ (-pExp ρ)) *
                (tp.K.eval a + tp.Qstar.eval a) * Δ := by ring
          _ ≤ (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hrate hKQ hKQ_nn (by positivity)) hΔ_pos.le
      -- Piece 5: `|-b * ε * (1 - δ_G)| ≤ (ϑh β / 16) * (CD + Qstar + K) * Δ`
      have hT_dG : |-(ys.b * ε * (1 - Ss.deltaG))| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        rw [abs_neg, abs_mul, abs_mul]
        have hε_le1 : |ε| ≤ 1 := by
          have hε_nn : 0 ≤ ε := by unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ_pos.le)
          rw [abs_of_nonneg hε_nn]
          have h2μ : 2 * μ ≤ 1 / 2 := by
            have h1 : 2 * μ ≤ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ := by
              have hNcom_nn := Ncom.eval_nonneg ha_pos.le; have hNcr_nn := Ncr.eval_nonneg ha_pos.le
              have hprod_nn : 0 ≤ Ncom.eval a * Ncr.eval a := mul_nonneg hNcom_nn hNcr_nn
              nlinarith only [hNcom_nn, hNcr_nn, hprod_nn, hμ_pos]
            linarith only [h1, hμ_Q, hϑ_le1]
          have he12 : e ≤ 1 / 2 := by
            have hNg_le : Ng.eval a ≤ Q_dil.eval a := by
              rw [hQdil_eq]
              have h1 : Ng.eval a ≤ (Ncr.eval a + 1) * (Ng.eval a + 1) := by
                have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; nlinarith only [this, Ncr.eval_nonneg ha_pos.le]
              have hnn : 0 ≤ 8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
                  (Npin0.eval a + 1)) * M₀.eval a)) +
                  8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) := by
                have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
                have := Ng.eval_nonneg ha_pos.le; have := Ncr.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
              linarith only [h1, hnn]
            have hpow : β ^ (-pExp ρ) ≤ β ^ (-(pExp ρ - 3 / 4)) :=
              Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
            calc e ≤ Ng.eval a * β ^ (-pExp ρ) := he_hi
              _ ≤ Q_dil.eval a * β ^ (-(pExp ρ - 3 / 4)) :=
                  mul_le_mul hNg_le hpow (Real.rpow_nonneg hβ_pos.le _) (Q_dil.eval_nonneg ha_pos.le)
              _ ≤ 1 / 64 := by rw [hQdil_eq]; exact hQdil_bd
              _ ≤ 1 / 2 := by norm_num
          linarith only [hε_le_em, he12, h2μ]
        have hrate : (1 + Ncr.eval a) * |1 - Ss.deltaG| ≤ ϑh β / 16 := by
          have h1 : |1 - Ss.deltaG| ≤ Ncom.eval a * μ := by rwa [abs_sub_comm]
          have h2 : (1 + Ncr.eval a) * (Ncom.eval a * μ) ≤
              2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ := by
            have hNcom_nn := Ncom.eval_nonneg ha_pos.le; have hNcr_nn := Ncr.eval_nonneg ha_pos.le
            have hprod_nn : 0 ≤ Ncom.eval a * Ncr.eval a := mul_nonneg hNcom_nn hNcr_nn
            nlinarith only [hNcom_nn, hNcr_nn, hprod_nn, hμ_pos]
          calc (1 + Ncr.eval a) * |1 - Ss.deltaG|
              ≤ (1 + Ncr.eval a) * (Ncom.eval a * μ) := mul_le_mul_of_nonneg_left h1 (by have := Ncr.eval_nonneg ha_pos.le; positivity)
            _ ≤ ϑh β / 64 := h2.trans hμ_Q
            _ ≤ ϑh β / 16 := by linarith only [Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))]
        have hKQ : tp.K.eval a + tp.Qstar.eval a ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          linarith only [tp.CD.eval_nonneg ha_pos.le]
        have hKQ_nn : 0 ≤ tp.K.eval a + tp.Qstar.eval a := add_nonneg (tp.K.eval_nonneg ha_pos.le) (tp.Qstar.eval_nonneg ha_pos.le)
        calc |ys.b| * |ε| * |1 - Ss.deltaG|
            ≤ ((1 + Ncr.eval a) * (tp.K.eval a + tp.Qstar.eval a) * Δ) * 1 * |1 - Ss.deltaG| :=
              mul_le_mul_of_nonneg_right (mul_le_mul hb_tube' hε_le1 (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)) (abs_nonneg _)
          _ = ((1 + Ncr.eval a) * |1 - Ss.deltaG|) * (tp.K.eval a + tp.Qstar.eval a) * Δ := by ring
          _ ≤ (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hrate hKQ hKQ_nn (by positivity)) hΔ_pos.le
      -- Piece 6: `|e * sigmaDotFn PF β Uu Uv| ≤ e`
      have hraw_x2 : x2Norm a Vu Vv ≤ Nraw.eval a * P * Δ := by
        have h1 := (hraw_s s hs_cc hβ).2.1
        change x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ Nraw.eval a * P * Δ at h1
        linarith only [h1, Real.sqrt_nonneg (xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2)]
      have hT_σdot : |e * sigmaDotFn PF β Uu Uv| ≤ 1 * (e + μ) := by
        rw [abs_mul, abs_of_nonneg he_nn]
        have hUu_m : MemLp (fun x => (Uu x : ℂ)) 2 (ouMeasure a) := hadd_m _ _ hVu_mem (hcmul_m _ _ hFaU_mem)
        have hUv_m : MemLp (fun x => (Uv x : ℂ)) 2 (ouMeasure a) := hadd_m _ _ hVv_mem (hcmul_m _ _ hFaV_mem)
        have hFa_x2 : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Ncol.eval a * P := by
          have h1 : x2Norm a (refFaU ν β) (refFaV ν β) ≤ √(xTildeNorm a (refFaU ν β) ^ 2 + xTildeNorm a (refFaV ν β) ^ 2) := by
            unfold x2Norm xTildeNorm
            have hI1 : 0 ≤ ∫ x in Ioi (0 : ℝ), refFaU ν β x ^ 2 * gwHalf a x :=
              setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
            have hI2 : 0 ≤ ∫ x in Ioi (0 : ℝ), refFaV ν β x ^ 2 * gwHalf a x :=
              setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
            rw [Real.sq_sqrt hI1, Real.sq_sqrt hI2]
            refine Real.sqrt_le_sqrt ?_
            have hgw_half : ∀ x, gw a x ≤ gwHalf a x := fun x => by
              unfold gw gwHalf; exact Real.exp_le_exp.mpr (by nlinarith only [ha_pos, sq_nonneg x])
            have hint1 : IntegrableOn (fun x => refFaU ν β x ^ 2 * gwHalf a x) (Ioi 0) := by
              have h1 := memLp_ouMeasure_of_continuousOn_Ioi_poly (a := a / 2) (M := Ncol.eval a * P) (half_pos ha_pos) 1
                ((hc_prof β hβc_s).2.2.1.mono Ioi_subset_Ici_self) fun x hx => by
                  have := (hcol_all β hβ hβcol_s).2.1 x hx.le; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
              have hgw_eq : (fun x => refFaU ν β x ^ 2 * gw (a / 2) x) = fun x => refFaU ν β x ^ 2 * gwHalf a x := by
                funext x; unfold gw gwHalf; congr 2; ring
              rw [← hgw_eq]; exact integrableOn_sq_mul_gw_of_memLp h1
            have hint2 : IntegrableOn (fun x => refFaV ν β x ^ 2 * gwHalf a x) (Ioi 0) := by
              have h1 := memLp_ouMeasure_of_continuousOn_Ioi_poly (a := a / 2) (M := Ncol.eval a * P) (half_pos ha_pos) 1
                ((hc_prof β hβc_s).2.2.2.mono Ioi_subset_Ici_self) fun x hx => by
                  have := (hcol_all β hβ hβcol_s).2.1 x hx.le; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
              have hgw_eq : (fun x => refFaV ν β x ^ 2 * gw (a / 2) x) = fun x => refFaV ν β x ^ 2 * gwHalf a x := by
                funext x; unfold gw gwHalf; congr 2; ring
              rw [← hgw_eq]; exact integrableOn_sq_mul_gw_of_memLp h1
            rw [← integral_add hint1 hint2]
            have hint_l : IntegrableOn (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) (Ioi 0) := by
              have heq : (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) =
                  fun x => refFaU ν β x ^ 2 * gw a x + refFaV ν β x ^ 2 * gw a x := by funext x; ring
              rw [heq]; exact (integrableOn_sq_mul_gw_of_memLp hFaU_mem).add (integrableOn_sq_mul_gw_of_memLp hFaV_mem)
            refine setIntegral_mono_on hint_l (hint1.add hint2) measurableSet_Ioi fun x _ => ?_
            have := mul_le_mul_of_nonneg_left (hgw_half x) (add_nonneg (sq_nonneg (refFaU ν β x)) (sq_nonneg (refFaV ν β x)))
            linarith only [this]
          exact h1.trans (hcol_all β hβ hβcol_s).2.2.1
        have hU_x2 : x2Norm a Uu Uv ≤ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a) * P * Δ := by
          have hb_g : |ys.b| ≤ Ng.eval a * Δ := by
            have h1 := hH1s.2.2.2.2; change |ys.b| + |y.h s| + |c_v| ≤ Ng.eval a * Δ at h1
            linarith only [h1, abs_nonneg (y.h s), abs_nonneg c_v]
          have h1 := x2Norm_add_le_two hVu_mem hVv_mem (hcmul_m ys.b _ hFaU_mem) (hcmul_m ys.b _ hFaV_mem)
          rw [x2Norm_smul] at h1
          change x2Norm a Uu Uv ≤ 2 * (x2Norm a Vu Vv + |ys.b| * x2Norm a (refFaU ν β) (refFaV ν β)) at h1
          have h2 : |ys.b| * x2Norm a (refFaU ν β) (refFaV ν β) ≤ Ng.eval a * Ncol.eval a * P * Δ := by
            calc |ys.b| * x2Norm a (refFaU ν β) (refFaV ν β)
                ≤ (Ng.eval a * Δ) * (Ncol.eval a * P) := mul_le_mul hb_g hFa_x2 (x2Norm_nonneg _ _ _) (by have := Ng.eval_nonneg ha_pos.le; positivity)
              _ = Ng.eval a * Ncol.eval a * P * Δ := by ring
          linarith only [h1, hraw_x2, h2]
        have hσd_le : |sigmaDotFn PF β Uu Uv| ≤ 1 := by
          have h1 := hcr_σdot Uu Uv hUu_m hUv_m
          have hNcr_le : Ncr.eval a ≤ (Ncr.eval a + 1) ^ 2 := by nlinarith only [Ncr.eval_nonneg ha_pos.le]
          calc |sigmaDotFn PF β Uu Uv|
              ≤ (Ncr.eval a / P) * x2Norm a Uu Uv := h1
            _ ≤ (Ncr.eval a / P) * (2 * (Nraw.eval a + Ng.eval a * Ncol.eval a) * P * Δ) :=
                mul_le_mul_of_nonneg_left hU_x2 (div_nonneg (Ncr.eval_nonneg ha_pos.le) hP_pos.le)
            _ = 2 * Ncr.eval a * (Nraw.eval a + Ng.eval a * Ncol.eval a) * Δ := by field_simp [hP_pos.ne']
            _ ≤ 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1) * Δ := by
                have := Nraw.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le
                have hA : Nraw.eval a + Ng.eval a * Ncol.eval a ≤ Nraw.eval a + Ng.eval a * Ncol.eval a + 1 := by linarith only []
                have hB := mul_le_mul hNcr_le hA (by positivity) (by positivity)
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB two_pos.le) hΔ_pos.le
                linarith only [this]
            _ ≤ 1 := by linarith only [hraw_Δ]
        nlinarith only [hσd_le, he_nn, hμ_pos]
      -- Piece 7: Burning term `|σ(nonlinExpU, nonlinExpV)| ≤ 1 * (e + μ)`
      have hT_burn : |Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤ 1 * (e + μ) := by
        have hburn_i : ∀ i ∈ centralModes,
            |Ss.psiFn i (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
              (Ncr.eval a / P) * xNorm a (burnDensity ν ρ χ F T ys) := fun i hi => by
          have heq := psiFn_nonlinExp_eq_burnSource Ss i rfl hhs_burn_mem hnu_mem hnv_mem
          rw [heq]
          set hin : HSpace a := R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))
          calc |(Ss.psi i (R10.burnSource ν Ds.prof hin)).re|
              ≤ ‖Ss.psi i (R10.burnSource ν Ds.prof hin)‖ := Complex.abs_re_le_norm _
            _ ≤ (Ncr.eval a / P) * ‖hin‖ := (hcr_m i hi).2.2.2.2.2.1 hin
            _ = (Ncr.eval a / P) * xNorm a (burnDensity ν ρ χ F T ys) := by rw [norm_toLpOU_eq_xNorm hhs_burn_mem]
        have hσ_burn : |Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
            2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) := by
          unfold FiveModeData.sigmaFn
          have hA := mul_le_mul hcw_le (hburn_i .weak hw_mem) (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)
          have hB := mul_le_mul hca_le (hburn_i .amp ha_mem) (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)
          have h1 : |Ss.pinCoeff .weak * Ss.psiFn .weak (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) +
              Ss.pinCoeff .amp * Ss.psiFn .amp (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
              2 * (Ncr.eval a / P * (Ncr.eval a / P * xNorm a (burnDensity ν ρ χ F T ys))) := by
            have h0 := abs_add_le
              (Ss.pinCoeff .weak * Ss.psiFn .weak (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys))
              (Ss.pinCoeff .amp * Ss.psiFn .amp (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys))
            rw [abs_mul, abs_mul] at h0
            linarith only [h0, hA, hB]
          have h2 : 2 * (Ncr.eval a / P * (Ncr.eval a / P * xNorm a (burnDensity ν ρ χ F T ys))) ≤
              2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) := by
            have := mul_le_mul_of_nonneg_left hburn_xN (by positivity : 0 ≤ 2 * Ncr.eval a ^ 2 / P ^ 2)
            linarith only [this, show 2 * (Ncr.eval a / P * (Ncr.eval a / P * xNorm a (burnDensity ν ρ χ F T ys))) =
              2 * Ncr.eval a ^ 2 / P ^ 2 * xNorm a (burnDensity ν ρ χ F T ys) by ring]
          linarith only [h1, h2]
        have hβp_P2 : β ^ pExp ρ / P ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hP_pos)]
          calc β ^ pExp ρ ≤ β ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ1 hp_le2
            _ = β ^ 2 := Real.rpow_two β
            _ ≤ P ^ 2 := pow_le_pow_left₀ hβ_pos.le hβP 2
        have hsc_le : P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹ ≤
            (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := by
          have ht1 : P ^ (-(1 / 4 : ℝ)) ≤ β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := by
            calc P ^ (-(1 / 4 : ℝ)) ≤ β ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_nonpos hβ_pos hβP (by norm_num)
              _ ≤ β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := Real.rpow_le_rpow_of_exponent_le hβ1 (neg_le_neg (min_le_left _ _))
          have ht2 : Δ ≤ M₀.eval a * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := by
            unfold Δ deltaScale
            have h1 : β ^ (1 - pExp ρ) ≤ β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) :=
              Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [min_le_right (1 / 4 : ℝ) (pExp ρ - 1)])
            exact mul_le_mul_of_nonneg_left h1 (M₀.eval_nonneg ha_pos.le)
          have ht3 : B⁻¹ ≤ cB⁻¹ * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := by
            have h1 : B⁻¹ ≤ cB⁻¹ * β ^ (-pExp ρ) := by
              have hinv := inv_anti₀ (mul_pos hcB_pos (Real.rpow_pos_of_pos hβ_pos _)) hB_lo
              rwa [mul_inv, ← Real.rpow_neg hβ_pos.le] at hinv
            have h2 : β ^ (-pExp ρ) ≤ β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) :=
              Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [min_le_right (1 / 4 : ℝ) (pExp ρ - 1)])
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcB_pos.le))
          have hMnn := M₀.eval_nonneg ha_pos.le
          have hcBnn : 0 ≤ cB⁻¹ := inv_nonneg.mpr hcB_pos.le
          have hcoef : 1 + M₀.eval a + cB⁻¹ ≤ (M₀.eval a + 1) * (1 + cB⁻¹) := by nlinarith only [hMnn, hcBnn]
          have := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le (-min (1 / 4 : ℝ) (pExp ρ - 1)))
          linarith only [ht1, ht2, ht3, this]
        have hQb := hQ_burn ν hν β hβQburn_s
        have hQb_eq : Q_burn.eval a = 8 * pExp ρ * C_B * (1 + cB⁻¹) * (Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1)) := by
          dsimp only [Q_burn]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]
        rw [hQb_eq] at hQb
        have hp0 : 0 < pExp ρ := lt_trans zero_lt_one hp1
        have hstep : 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) ≤
            a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) := by
          have hinv_p : β ^ (-pExp ρ) * β ^ pExp ρ = 1 := by rw [← Real.rpow_add hβ_pos]; simp
          have h1 : 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) ≤
              (2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) *
                (β ^ pExp ρ / P ^ 2) * β ^ (-pExp ρ) := by
            have hA : 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) ≤
                2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * ((M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc_le (Nburn.eval_nonneg ha_pos.le)) (by positivity)
            refine hA.trans_eq ?_
            calc 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * ((M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))))
                = 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * ((M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)))) *
                    (β ^ (-pExp ρ) * β ^ pExp ρ) := by rw [hinv_p, mul_one]
              _ = _ := by ring
          have h2 : 2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) ≤
              a / (2 * pExp ρ * C_B) := by
            rw [le_div_iff₀ (by positivity)]
            have h3 : (2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) *
                (2 * pExp ρ * C_B) ≤ 1 / 2 := by
              have : (2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) *
                  (2 * pExp ρ * C_B) =
                  (1 / 2) * (8 * pExp ρ * C_B * (1 + cB⁻¹) * (Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1)) *
                    β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) := by ring
              rw [this]; linarith only [hQb]
            linarith only [h3, ha1]
          calc 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹))
              ≤ (2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) *
                  (β ^ pExp ρ / P ^ 2) * β ^ (-pExp ρ) := h1
            _ ≤ (a / (2 * pExp ρ * C_B)) * 1 * β ^ (-pExp ρ) := by
                have := Nburn.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le
                exact mul_le_mul_of_nonneg_right (mul_le_mul h2 hβp_P2 (by positivity) (by positivity)) (Real.rpow_nonneg hβ_pos.le _)
            _ = a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) := by rw [mul_one]
        linarith only [hσ_burn, hstep, hem_lo]
      -- Piece 8: Profile terms (own + far): `≤ 28 * Ncr(a)^2 * Nprof(a) * (e + μ)`
      have hcut_Kin : 0 ≤ cutPoint C.Kin P := by
        unfold cutPoint
        have hKin_pos : 0 < C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
        have hlogP_ge : |innerC0| / C.Kin ≤ Real.log P := by
          have h1 : Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) ≤ P :=
            (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s |>.trans'
              (by linarith only [Real.exp_pos (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2)])).trans hβP
          have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
          linarith only [h2, inv_pos.mpr hM_pos, div_nonneg (abs_nonneg innerC0) hKh_pos.le]
        have hnum : 0 ≤ C.Kin * Real.log P - innerC0 := by
          have h1 := (div_le_iff₀ hKin_pos).mp hlogP_ge
          linarith only [h1, le_abs_self innerC0]
        linarith only [div_nonneg hnum hP_pos.le]
      have hprof_prep := (hprof_all β hβprof_s (y.h s) (by linarith only [hh_abs])).1
      change prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) +
          prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) +
          prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a at hprof_prep
      have hP32_extract : ∀ (u v : ℝ → ℝ),
          prepFnNorm a P C.H C.Jsp C.Kin (fun x => u x / P ^ (3 / 2 : ℝ)) (fun x => v x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a →
          x2Norm a u v ≤ Nprof.eval a * P := fun u v hle => by
        have h1 := (x2Norm_le_of_prepFnNorm hP_pos.le hcut_Kin).trans hle
        have hP32_pos : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP_pos _
        have hdiv : x2Norm a (fun x => u x / P ^ (3 / 2 : ℝ)) (fun x => v x / P ^ (3 / 2 : ℝ)) =
            (P ^ (3 / 2 : ℝ))⁻¹ * x2Norm a u v := by
          have hfun1 : (fun x => u x / P ^ (3 / 2 : ℝ)) = fun x => (P ^ (3 / 2 : ℝ))⁻¹ * u x := funext fun x => div_eq_inv_mul _ _
          have hfun2 : (fun x => v x / P ^ (3 / 2 : ℝ)) = fun x => (P ^ (3 / 2 : ℝ))⁻¹ * v x := funext fun x => div_eq_inv_mul _ _
          rw [hfun1, hfun2, x2Norm_smul, abs_of_pos (inv_pos.mpr hP32_pos)]
        rw [hdiv] at h1
        have hmul := mul_le_mul_of_nonneg_right h1 hP_pos.le
        have hP32_eq : P ^ (3 / 2 : ℝ) = √P * P := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hP_pos.le (by norm_num)]; congr 1; norm_num
        have hlhs : √P * ((P ^ (3 / 2 : ℝ))⁻¹ * x2Norm a u v) * P = x2Norm a u v := by
          rw [hP32_eq]; field_simp [(Real.sqrt_pos.mpr hP_pos).ne', hP_pos.ne']
        linarith only [hmul, hlhs]
      have hprep_nn : ∀ (u v : ℝ → ℝ), 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin u v := fun u v =>
        le_trans (mul_nonneg (Real.sqrt_nonneg P) (x2Norm_nonneg a u v)) (x2Norm_le_of_prepFnNorm hP_pos.le hcut_Kin)
      have hF0_x2 : x2Norm a (refF0U ν β) (fun _ => 0) ≤ Nprof.eval a * P :=
        hP32_extract _ _ (by
          have h0eq : (fun _ : ℝ => (0 : ℝ) / P ^ (3 / 2 : ℝ)) = fun _ => 0 := funext fun _ => zero_div _
          rw [h0eq]; linarith only [hprof_prep, hprep_nn (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)),
            hprep_nn (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ))])
      have hSd_x2 : x2Norm a (refSdotU ν β) (refSdotV ν β) ≤ Nprof.eval a * P :=
        hP32_extract _ _ (by
          linarith only [hprof_prep, hprep_nn (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0),
            hprep_nn (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ))])
      have hyh_x2 : x2Norm a (fun _ => 0) (ys.yh ν) ≤ Nprof.eval a * P :=
        hP32_extract _ _ (by
          have h0eq : (fun _ : ℝ => (0 : ℝ) / P ^ (3 / 2 : ℝ)) = fun _ => 0 := funext fun _ => zero_div _
          rw [h0eq]; linarith only [hprof_prep, hprep_nn (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0),
            hprep_nn (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ))])
      have hσ_prof_bd : ∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          x2Norm a u v ≤ Nprof.eval a * P → |Ss.sigmaFn u v| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := fun u v hu hv hx2 => by
        calc |Ss.sigmaFn u v| ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a u v := hσ_op u v hu hv
          _ ≤ 2 * Ncr.eval a ^ 2 / P * (Nprof.eval a * P) := mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = 2 * Ncr.eval a ^ 2 * Nprof.eval a := by field_simp [hP_pos.ne']
      have hT_prof :
          |e * Ss.sigmaFn (refF0U ν β) (fun _ => 0)| +
          |(-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β)| +
          |ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν)| +
          |(-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0)| +
          |e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x)| +
          |(-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)| ≤
          28 * Ncr.eval a ^ 2 * Nprof.eval a * (e + μ) := by
        have hε_nn : 0 ≤ ε := by unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ_pos.le)
        have h1 : |Ss.sigmaFn (refF0U ν β) (fun _ => 0)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := hσ_prof_bd _ _ hF0U_mem h0_mem hF0_x2
        have h2 : |Ss.sigmaFn (refSdotU ν β) (refSdotV ν β)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := hσ_prof_bd _ _ hSdotU_mem hSdotV_mem hSd_x2
        have h3 : |Ss.sigmaFn (fun _ => 0) (ys.yh ν)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := hσ_prof_bd _ _ h0_mem hyh_mem hyh_x2
        have h4 : |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := by
          have heq0 : (fun x => (1 - χ (ys.lam ρ * x)) * (0 : ℝ)) = fun _ => 0 := funext fun _ => mul_zero _
          exact hσ_prof_bd _ _ h1mχF0_mem.1 h0_mem (by rw [← heq0]; exact h1mχF0_mem.2.2.trans hF0_x2)
        have h5 : |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a :=
          hσ_prof_bd _ _ h1mχSd_mem.1 h1mχSd_mem.2.1 (h1mχSd_mem.2.2.trans hSd_x2)
        have h6 : |Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := by
          have heq0 : (fun x => (1 - χ (ys.lam ρ * x)) * (0 : ℝ)) = fun _ => 0 := funext fun _ => mul_zero _
          exact hσ_prof_bd _ _ h0_mem h1mχyh_mem.2.1 (by rw [← heq0]; exact h1mχyh_mem.2.2.trans hyh_x2)
        have h2μb_e : |-(2 * μ * ys.b + e)| ≤ e + μ := by
          rw [abs_neg]
          have h1 := abs_add_le (2 * μ * ys.b) e
          rw [abs_mul, abs_mul, abs_two, abs_of_pos hμ_pos, abs_of_nonneg he_nn] at h1
          nlinarith only [h1, hb_le32, hμ_pos]
        set M_p := 2 * Ncr.eval a ^ 2 * Nprof.eval a
        have hMp_nn : 0 ≤ M_p := by dsimp only [M_p]; have := Nprof.eval_nonneg ha_pos.le; positivity
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_neg,
          abs_of_nonneg he_nn, abs_of_nonneg hε_nn]
        have ha1 := mul_le_mul_of_nonneg_left h1 he_nn
        have ha2 := mul_le_mul_of_nonneg_left h2 he_nn
        have ha3 := mul_le_mul_of_nonneg_left h3 hε_nn
        have ha4 := mul_le_mul h2μb_e h4 (abs_nonneg _) (by linarith only [he_nn, hμ_pos])
        rw [abs_neg] at ha4
        have ha5 := mul_le_mul_of_nonneg_left h5 he_nn
        have ha6 := mul_le_mul_of_nonneg_left h6 hε_nn
        have hgoal_eq : 28 * Ncr.eval a ^ 2 * Nprof.eval a * (e + μ) = 14 * M_p * (e + μ) := by
          dsimp only [M_p]; ring
        rw [hgoal_eq]
        nlinarith only [ha1, ha2, ha3, ha4, ha5, ha6, hε_le_em, hMp_nn, he_nn, hμ_pos]
      -- Piece 9: `|-μ * σ(Vu, 0)| ≤ 1 * (e + μ)`
      have hT_Vu : |(-μ) * Ss.sigmaFn Vu (fun _ => 0)| ≤ 1 * (e + μ) := by
        rw [abs_mul, abs_neg, abs_of_pos hμ_pos]
        have h1 : |Ss.sigmaFn Vu (fun _ => 0)| ≤ 1 := by
          have hN2 : Ncr.eval a ^ 2 ≤ (Ncr.eval a + 1) ^ 2 := by nlinarith only [Ncr.eval_nonneg ha_pos.le]
          calc |Ss.sigmaFn Vu (fun _ => 0)|
              ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a Vu (fun _ => 0) := hσ_op Vu _ hVu_mem h0_mem
            _ ≤ 2 * Ncr.eval a ^ 2 / P * (Nraw.eval a * P * Δ) :=
                mul_le_mul_of_nonneg_left ((x2Norm_fst_le hVu_mem hVv_mem).trans hraw_x2) (by positivity)
            _ = 2 * Ncr.eval a ^ 2 * Nraw.eval a * Δ := by field_simp [hP_pos.ne']
            _ ≤ 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1) * Δ := by
                have := Nraw.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le
                have hA : Nraw.eval a ≤ Nraw.eval a + Ng.eval a * Ncol.eval a + 1 := by
                  linarith only [mul_nonneg (Ng.eval_nonneg ha_pos.le) (Ncol.eval_nonneg ha_pos.le)]
                have hB := mul_le_mul hN2 hA (by positivity) (by positivity)
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB two_pos.le) hΔ_pos.le
                linarith only [this]
            _ ≤ 1 := by linarith only [hraw_Δ]
        nlinarith only [h1, hμ_pos, he_nn]
      -- Piece 10: Diffusion commutator `|(-1) * σ(ν diffCommU, diffCommV)| ≤ 1 * (e + μ)` via `ibp_cutoff_comm_bound`
      have hT_comm : |(-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV| ≤ 1 * (e + μ) := by
        rw [abs_mul, abs_neg, abs_one, one_mul]
        -- Bound `|Zu x|` and `|Zv x|` on `Icc Xi (2 * Xi)` from `(N3)`
        have hN3 := (hH2 s hs_cc).1.2.2.1
        obtain ⟨_, _, hhot_sh⟩ := hT_shape β hβT_s ν hν
        have hβFu_s : βFu ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβgeom_s
        have hβbh_s : βbh ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβgeom_s
        have hlogP_le : Real.log P ≤ 3 * a := by
          have h2 : 2 * β * a ≤ Real.exp (3 * a) := by
            have hβe : β ≤ Real.exp a := by have := Real.exp_le_exp.mpr hlogβ_le_a; rwa [Real.exp_log hβ_pos] at this
            have h2ae : 2 * a ≤ Real.exp (2 * a) := by linarith only [Real.add_one_le_exp (2 * a)]
            calc 2 * β * a = (2 * a) * β := by ring
              _ ≤ Real.exp (2 * a) * Real.exp a := mul_le_mul h2ae hβe hβ_pos.le (Real.exp_pos _).le
              _ = Real.exp (3 * a) := by rw [← Real.exp_add]; congr 1; ring
          have h3 := Real.log_le_log hP_pos (hP_hi.trans h2); rwa [Real.log_exp] at h3
        have hbh_le_Xi : bh ≤ Xi := by
          have h1 := hβbh β hβbh_s
          have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
          have hnum : C.Kh * Real.log P - innerC0 ≤ |innerC0| + C.Kh * (3 * a) := by
            have hA := mul_le_mul_of_nonneg_left hlogP_le hKh_pos.le
            linarith only [hA, neg_le_abs innerC0]
          have hdiv := (div_le_div_of_nonneg_right hnum hP_pos.le).trans h1.le
          unfold bh cutPoint; linarith only [hdiv, hXi_ge4]
        have hbh1 : 1 ≤ bh := by
          unfold bh cutPoint
          have hKin_pos : 0 < C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
          have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
          have hlogP_ge : |innerC0| / C.Kh ≤ Real.log P := by
            have h1 : Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) ≤ P :=
              (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s |>.trans'
                (by linarith only [Real.exp_pos (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2)])).trans hβP
            have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
            linarith only [h2, inv_pos.mpr hM_pos, div_nonneg (abs_nonneg innerC0) hKin_pos.le]
          have : 0 ≤ C.Kh * Real.log P - innerC0 := by
            have := (div_le_iff₀ hKh_pos).mp hlogP_ge; linarith only [this, le_abs_self innerC0]
          linarith only [div_nonneg this hP_pos.le]
        set MZ : ℝ := 2 * Cstar * a * 10 ^ 4 * (1 + 2 * Xi) + (Nn.eval a + 2)
        have hMZ_nn : 0 ≤ MZ := by dsimp only [MZ]; have := Nn.eval_nonneg ha_pos.le; positivity
        have hZ_bd : ∀ x ∈ Icc Xi (2 * Xi), |Zu x| ≤ MZ * (1 + x) ∧ |Zv x| ≤ MZ * (1 + x) := by
          intro x hx
          have hx_ge1 : 1 ≤ x := by linarith only [hXi_ge4, hx.1]
          have hx_nn : 0 ≤ x := by linarith only [hx_ge1]
          have hx_N3 : x ∈ Icc bh (2 * Xi) := ⟨hbh_le_Xi.trans hx.1, hx.2⟩
          obtain ⟨hfu_nn, hfu_le, hf_le, hv_lo, hv_hi, _⟩ := hN3 x hx_N3
          change 0 ≤ ys.fullFuel ν ρ F x at hfu_nn
          change ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
            (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x) at hfu_le
          change profF ν β x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
            (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x) at hf_le
          change -(Nn.eval a * δ * √(x / bh)) ≤ Zv x at hv_lo
          change Zv x ≤ 2 * δ at hv_hi
          have hE_eq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
            unfold profEvalE profW; rw [abs_of_nonneg hx_nn]
          have hE_lo : P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ profEvalE ν β x := by
            rw [hE_eq]; exact (hhot_sh x hx_ge1).1
          have hyh_ge : -B ≤ ys.yh ν x := by
            have h300R : 300 * C.R ≤ P :=
              (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s |>.trans'
                (by linarith only [])).trans hβP
            have h1x_sq : (1 + x) ^ 2 ≤ 9 * Xi ^ 2 := by
              have : 1 + x ≤ 3 * Xi := by linarith only [hx.2, hXi_ge4]
              nlinarith only [this, hx_ge1, hXi_ge4]
            have hratio : ys.lam ρ ^ 2 ≤ profEvalE ν β x := by
              have hlam_eq : ys.lam ρ = C.R / Xi := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
              rw [hlam_eq, div_pow]
              have hnum : C.R ^ 2 ≤ P ^ 2 / (9 * 10 ^ 4) := by
                rw [le_div_iff₀ (by positivity)]
                have := pow_le_pow_left₀ (by positivity) h300R 2
                linarith only [this, show (300 * C.R) ^ 2 = 9 * 10 ^ 4 * C.R ^ 2 by ring]
              calc C.R ^ 2 / Xi ^ 2 ≤ (P ^ 2 / (9 * 10 ^ 4)) / Xi ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
                _ = P ^ 2 / (10 ^ 4 * (9 * Xi ^ 2)) := by ring
                _ ≤ P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) := div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [h1x_sq])
                _ ≤ profEvalE ν β x := hE_lo
            rw [ChartCtx.lam_sq_eq ys ρ, hys_β] at hratio
            unfold profEvalE at hratio
            have hlog := Real.exp_le_exp.mp hratio
            unfold ChartState.yh ChartState.Wh; rw [hys_β]; linarith only [hlog]
          have hQyh_nn : 0 ≤ lawQB ρ B (ys.yh ν x) := by
            have h := QB_nonneg (z := ys.yh ν x) hB_pos hρR1 (by nlinarith only [hyh_ge, hρR1, hB_pos])
            rwa [Real.rpow_natCast] at h
          have hFbar_le : Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
              (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x) ≤
              Cstar * a * 10 ^ 4 * (1 + 2 * Xi) * (1 + x) := by
            have hinv_E0 : (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ ≤ 10 ^ 4 * (1 + x) ^ 2 / P ^ 2 := by
              have h1 : P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)) :=
                hE_lo.trans (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hQyh_nn))
              have h2 := inv_anti₀ (by positivity : 0 < P ^ 2 / (10 ^ 4 * (1 + x) ^ 2)) h1
              rwa [inv_div] at h2
            have hδ2 : δ ^ 2 ≤ 1 := by
              have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le
              nlinarith only [hδ_nn, hδ_le1]
            have hPJ : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hH, C.hJf])
            have hbhx : √(bh / x) ≤ 1 := by rw [Real.sqrt_le_one]; exact (div_le_one (by linarith only [hx_ge1])).mpr hx_N3.1
            have hinv_P2 : 10 ^ 4 * (1 + x) ^ 2 / P ^ 2 ≤ 10 ^ 4 * (1 + 2 * Xi) * (1 + x) := by
              have h1 : (1 + x) ^ 2 ≤ (1 + 2 * Xi) * (1 + x) := by
                have : 1 + x ≤ 1 + 2 * Xi := by linarith only [hx.2]
                nlinarith only [this, hx_ge1]
              have h2 : 10 ^ 4 * (1 + x) ^ 2 / P ^ 2 ≤ 10 ^ 4 * (1 + x) ^ 2 :=
                div_le_self (by positivity) (by nlinarith only [hP1])
              linarith only [h2, mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 ^ 4)]
            calc Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
                  (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)
                ≤ Cstar * a * 1 * 1 * (10 ^ 4 * (1 + 2 * Xi) * (1 + x)) * 1 := by
                  have hinv_le := hinv_E0.trans hinv_P2
                  have hinv_nn : 0 ≤ (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ :=
                    inv_nonneg.mpr (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  gcongr
              _ = Cstar * a * 10 ^ 4 * (1 + 2 * Xi) * (1 + x) := by ring
          have hZu_bd : |Zu x| ≤ MZ * (1 + x) := by
            have hfu_eq : ys.fullFuel ν ρ F x = profF ν β x + Zu x := by
              dsimp only [Zu]; unfold ChartState.fullFuel ChartState.rawZu; rw [hys_β]; ring
            rw [hfu_eq] at hfu_nn hfu_le
            have hf_nn : 0 ≤ profF ν β x := ((hF_up ν hν β hβFu_s).1 x hx_nn).1.le
            have h1 : |Zu x| ≤ (profF ν β x + Zu x) + profF ν β x := by
              rw [abs_le]; exact ⟨by linarith only [hfu_nn, hf_nn], by linarith only [hf_nn]⟩
            have h2 : 2 * (Cstar * a * 10 ^ 4 * (1 + 2 * Xi) * (1 + x)) ≤ MZ * (1 + x) := by
              dsimp only [MZ]; have := Nn.eval_nonneg ha_pos.le; nlinarith only [this, hx_ge1]
            linarith only [h1, hfu_le, hf_le, hFbar_le, h2]
          have hZv_bd : |Zv x| ≤ MZ * (1 + x) := by
            have hxbh : √(x / bh) ≤ 1 + x := by
              have h1 : x / bh ≤ x := div_le_self hx_nn hbh1
              have h2 : √x ≤ 1 + x := by have := Real.sq_sqrt hx_nn; nlinarith only [this, Real.sqrt_nonneg x]
              exact (Real.sqrt_le_sqrt h1).trans h2
            have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le
            have h1 : |Zv x| ≤ (Nn.eval a + 2) * (1 + x) := by
              rw [abs_le]
              refine ⟨?_, ?_⟩
              · have hA : Nn.eval a * δ * √(x / bh) ≤ Nn.eval a * 1 * (1 + x) := by have := Nn.eval_nonneg ha_pos.le; gcongr
                have hB : 0 ≤ 2 * (1 + x) := by positivity
                linarith only [hv_lo, hA, hB]
              · have hA : 2 * δ ≤ 2 * (1 + x) := by nlinarith only [hδ_le1, hx_ge1]
                have hB : 0 ≤ Nn.eval a * (1 + x) := mul_nonneg (Nn.eval_nonneg ha_pos.le) (by positivity)
                linarith only [hv_hi, hA, hB]
            have h2 : Nn.eval a + 2 ≤ MZ := by
              dsimp only [MZ]
              have hnn : 0 ≤ 2 * Cstar * a * 10 ^ 4 * (1 + 2 * Xi) := by positivity
              linarith only [hnn]
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
          exact ⟨hZu_bd, hZv_bd⟩
        have hpsi_comm : ∀ i ∈ centralModes,
            |Ss.psiFn i (fun x => ν * diffCommU x) diffCommV| ≤
              40 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) :=
          fun i hi => phase_psi_comm_ibp_bound PF C hν1 hν2 hR0 hχ hCχ_pos hχd hβ ha_pos ha1
            hlam_pos hXi_mul hXi_ge4 hMZ_nn hZu_c1 hZv_c1 hZ_bd hcommU_mem hcommV_mem (hcr_m i hi).2.2.2.2.2.2
        -- Combine modes `.weak` and `.amp` + bound `(1 + 2 * Xi)^8 * exp(-a Xi^2 / 2)` vs `e + μ`
        have hσ_comm : |Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV| ≤
            80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := by
          unfold FiveModeData.sigmaFn
          have hA := mul_le_mul hcw_le (hpsi_comm .weak hw_mem) (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)
          have hB := mul_le_mul hca_le (hpsi_comm .amp ha_mem) (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)
          have h1 : |Ss.pinCoeff .weak * Ss.psiFn .weak (fun x => ν * diffCommU x) diffCommV +
              Ss.pinCoeff .amp * Ss.psiFn .amp (fun x => ν * diffCommU x) diffCommV| ≤
              |Ss.pinCoeff .weak| * |Ss.psiFn .weak (fun x => ν * diffCommU x) diffCommV| +
              |Ss.pinCoeff .amp| * |Ss.psiFn .amp (fun x => ν * diffCommU x) diffCommV| := by
            have h0 := abs_add_le
              (Ss.pinCoeff .weak * Ss.psiFn .weak (fun x => ν * diffCommU x) diffCommV)
              (Ss.pinCoeff .amp * Ss.psiFn .amp (fun x => ν * diffCommU x) diffCommV)
            rwa [abs_mul, abs_mul] at h0
          linarith only [h1, hA, hB, show 2 * (Ncr.eval a / P * (40 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)))) =
            80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) by ring]
        have hQc := hQ_comm ν hν β hβQcomm_s
        have hQc_eq : Q_comm.eval a =
            2 * pExp ρ * C_B * 10 ^ 16 * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
              ((a + 1) ^ 2 * (Ncr.eval a ^ 2 * (Nn.eval a + 2))) := by
          dsimp only [Q_comm]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const, eval_posOneAdd]; ring
        rw [hQc_eq] at hQc
        have hstep : 80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) ≤
            a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) :=
          phase_comm_numeric_bound ha1 (by linarith only [ha5]) hP1 hβ_pos hβ1 hlogβ_le_a hXi_ge4
            hCstar hCχ_pos hR0 hCB_pos hp1 hp_le2 (Ncr.eval_nonneg ha_pos.le) (Nn.eval_nonneg ha_pos.le) hQc
        linarith only [hσ_comm, hstep, hem_lo]
      -- **Combine all 10 RHS pieces via `hs_v * B_eff = rhs_tot` and `B_eff ≥ 1 / 2`**
      have hBeff_eq : hs_v * B_eff =
          ks_v +
          (Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp) +
          2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv) +
          (-(2 * a * ys.b) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)) +
          ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β) +
          (-(ys.b * ε * (1 - Ss.deltaG))) +
          e * sigmaDotFn PF β Uu Uv +
          Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) +
          (e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
            (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
            ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
            (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
            e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
              (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
            (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)) +
          (-μ) * Ss.sigmaFn Vu (fun _ => 0) +
          (-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV := by
        have hc_def : c_v = 2 * a * ys.b - hs_v := rfl
        have h1 : hs_v * (ys.A + Ss.sigmaFn (dilOp Vu) (dilOp Vv) - 2 * ys.b * (1 - Ss.deltaG)) =
            ks_v +
              Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
              2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv) +
              Ss.sigmaFn restU restV +
              ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β) -
              ys.b * ε * (1 - Ss.deltaG) + e * sigmaDotFn PF β Uu Uv := hhs_eq
        rw [hrest_split, hc_def] at h1
        dsimp only [B_eff]
        linarith only [h1]
      have hNh_eval : Nh.eval a = 2 * Cpin + 1 := by dsimp only [Nh]; simp [PosPoly.eval_const]
      have hNem_eval : Nem.eval a = 64 * (Ncr.eval a ^ 2 * Nprof.eval a) + 16 := by
        dsimp only [Nem]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const]
      change |hs_v| ≤ Nh.eval a * tp.CZ.eval a * Δ +
        ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ + Nem.eval a * (e + μ)
      rw [hNh_eval, hNem_eval]
      exact phase_combine_abs11 hBeff_ge hBeff_eq hT_ks hT_mod hterm_dil hT_farFa hT_FaDot hT_dG
        hT_σdot hT_burn hT_prof hT_Vu hT_comm
        (mul_nonneg (tp.CZ.eval_nonneg ha_pos.le) hΔ_pos.le)
        (by have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le
            exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) (by positivity)) hΔ_pos.le)
        (by have := Nprof.eval_nonneg ha_pos.le; positivity)
        (by linarith only [he_nn, hμ_pos])
    exact phase_finish_on_Icc PF C hρ0 hctx hH1 hH3 hTube
      (fun β hβC => by obtain ⟨_, _, _, _, da, _⟩ := hC_diff β hβC ν hν; exact da.differentiableAt)
      (fun β hβC => by obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _⟩ := hC_diff β hβC ν hν; exact dμ.differentiableAt)
      (fun β hβF => ⟨by linarith only [(hF β hβF ν hν).1],
        by linarith only [(hF β hβF ν hν).2.2.2.1],
        (hF β hβF ν hν).2.2.2.2.2.2.2.1⟩)
      (fun β hβ hβcr i hi => ((hcr_all β hβ hβcr).1 i hi).1)
      (fun s hs => le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) (hβ_all s hs))
      (fun s hs => le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) (hβ_all s hs))
      (fun s hs => le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) (hβ_all s hs))
      (fun s hs => by
        set β := y.β s; set a := refA ν β; set Δ := deltaScale M₀ ρ a β
        have hβF_s : βF ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) (hβ_all s hs)
        have hβQg_s : βQ_g ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) (hβ_all s hs)
        have ha_pos : 0 < a := by linarith only [(hF β hβF_s ν hν).1]
        have hβ_pos : 0 < β := lt_trans zero_lt_one (hctx.β_gt_one s hs)
        have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos hβ_pos _)
        have hQg := hQ_g ν hν β hβQg_s
        have heq : Q_g.eval a = ((Ng.eval a + Nn.eval a + Nδ.eval a) +
            2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * M₀.eval a := by
          dsimp only [Q_g]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; ring
        rw [heq, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at hQg
        have hnn : 0 ≤ (Nn.eval a + Nδ.eval a + 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * Δ := by
          have := Nn.eval_nonneg ha_pos.le; have := Nδ.eval_nonneg ha_pos.le
          have := Ncr.eval_nonneg ha_pos.le; have := Nraw.eval_nonneg ha_pos.le
          have := Ng.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; positivity
        unfold Δ deltaScale at *; linarith only [hQg, hnn])
      hhs_Ioo
  · -- Vacuous case `¬ (2 ≤ ρ)`: `ChartCtx` implies `2 ≤ ρ` via `chartCtx_two_le_rho`!
    exact ⟨PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, PosPoly.const 1 one_pos,
      fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ => 0, βmin, by simp, le_rfl,
        fun _ _ _ _ _ _ _ _ hctx => absurd (chartCtx_two_le_rho hctx) hρ⟩⟩


end ThermoBlowup.Dyn.Final.A
