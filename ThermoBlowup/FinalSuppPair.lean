import ThermoBlowup.FinA2b
import ThermoBlowup.DynVIIA10
import Batteries.Tactic.OpenPrivate

/-!
# Lemma `fimiv7:pair`: the response integral and its derivative

The zero-data causal response of the pair source: `k_pair' = E − P k_pair`, the kernel of the pair direction and the
representation of the response as an integral against it (supplement to `FinA2b.lean`).
-/

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA
open private pairDefectE_continuousOn_Ioo_final from ThermoBlowup.FinA2b

/-- The pair defect `t ↦ E_{st}` is bounded on the chart interval. -/
theorem pairDefectE_bounded {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ {ρ : ℕ} {C : CutsData} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
        {y : ChartTraj} {s₀ S : ℝ} {M₀ : PosPoly} {tp : CoarseTubeParams},
        IsPhysCutoff C.R χ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContinuousOn y.k (Icc s₀ S) →
        (∀ t ∈ Icc s₀ S, β₁ ≤ y.β t) →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∃ Bd : ℝ, ∀ t ∈ Icc s₀ S,
          |if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0| ≤ Bd := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Cpin, βpin, hCpin, _, hpin⟩ := pinFnAt_differentiableAt_and_bound PF.hν1 PF.hν2 PF.hwPin
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βfw, _, hfw⟩ := filtWv_continuousOn_x PF
  refine ⟨max (max βmin βpin) (max (max βC βF) βfw), (le_max_left _ _).trans (le_max_left _ _),
    fun {ρ C χ F₀ T₀ F T τmax y s₀ S M₀ tp} hχ hctx hk_cont hβ1 hT s hs => ?_⟩
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => ((le_max_left _ _).trans (le_max_left _ _)).trans (hβ1 t ht)
  have hβ_pin : ∀ t ∈ Icc s₀ S, βpin ≤ y.β t := fun t ht => ((le_max_right _ _).trans (le_max_left _ _)).trans (hβ1 t ht)
  have hβ_C : ∀ t ∈ Icc s₀ S, βC ≤ y.β t := fun t ht =>
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (hβ1 t ht)
  have hβ_F : ∀ t ∈ Icc s₀ S, βF ≤ y.β t := fun t ht =>
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (hβ1 t ht)
  have hβ_fw : ∀ t ∈ Icc s₀ S, βfw ≤ y.β t := fun t ht => ((le_max_right _ _).trans (le_max_right _ _)).trans (hβ1 t ht)
  have hC_cont : ∀ β ≥ βC, ContinuousAt (refA ν) β ∧ ContinuousAt (refMu ν) β := fun β hβ' => by
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) :=
    chartPathCtx_continuousOn_eps hctx.toChartPathCtx hC_cont hβ_C
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht =>
    (hC_cont (y.β t) (hβ_C t ht)).1.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨P', hPd, _⟩ := (hF (y.β t) (hβ_F t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hJ_pos : ∀ t ∈ Icc s₀ S, 0 < y.factorJ ν ρ s₀ t := fun _ _ => Real.exp_pos _
  have hcont_env : ContinuousOn (fun t =>
      tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
        deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * 9 / y.factorJ ν ρ s₀ t) (Icc s₀ S) := by
    have hΔ : ContinuousOn (fun t => deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) (Icc s₀ S) := by
      unfold deltaScale
      exact (M₀.continuous_eval.comp_continuousOn hca).mul
        (hctx.cont_β.rpow_const fun t ht => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one t ht)).ne')
    exact ((((tp.CP.continuous_eval.comp_continuousOn hca).mul hcP).mul hΔ).mul continuousOn_const).div
      hcJ fun t ht => (hJ_pos t ht).ne'
  obtain ⟨M_env, hM_env⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_env
  set M_bar : ℝ := max 0 M_env
  have hbarWv_bd : ∀ t ∈ Icc s₀ S, ∀ hβt : βmin ≤ y.β t, ∀ x ∈ Icc (1 / 4 : ℝ) 2,
      |(y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t| ≤ M_bar := fun t ht hβt x hx => by
    rw [abs_div, abs_of_pos (hJ_pos t ht)]
    have hT3 : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| +
        |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤
        tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
          deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 :=
      (hT t ht hβt).2.2.2.1 x (by linarith only [hx.1])
    have h1x : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2]
    have hWv : |(y.state t).filtWv PF ρ χ F T hβt x| ≤
        tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
          deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * 9 := by
      have ha_nn : 0 ≤ refA ν (y.β t) := by
        have := (hF (y.β t) (hβ_F t ht) ν hν).1; linarith only [this]
      have hP_nn : 0 ≤ refP ν (y.β t) := by
        have := (hF (y.β t) (hβ_F t ht) ν hν).2.2.2.1; linarith only [this]
      have hΔ_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
        unfold deltaScale
        exact mul_nonneg (M₀.eval_nonneg ha_nn) (Real.rpow_nonneg (lt_trans zero_lt_one (hctx.β_gt_one t ht)).le _)
      have hCP_nn := tp.CP.eval_nonneg ha_nn
      have h0 : |(y.state t).filtWv PF ρ χ F T hβt x| ≤
          tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) *
            deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
        linarith only [hT3, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x),
          abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x),
          abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
      exact h0.trans (mul_le_mul_of_nonneg_left h1x (by positivity))
    have hdiv := div_le_div_of_nonneg_right hWv (hJ_pos t ht).le
    have hme := hM_env t ht
    rw [Real.norm_eq_abs] at hme
    exact hdiv.trans ((le_abs_self _).trans (hme.trans (le_max_right _ _)))
  have hk3 : ContinuousOn (fun t => (y.state t).eps ν ρ * (y.k t / y.factorJ ν ρ s₀ t)) (Icc s₀ S) :=
    hceps.mul (hk_cont.div hcJ fun t ht => (hJ_pos t ht).ne')
  obtain ⟨M_k, hM_k⟩ := isCompact_Icc.exists_bound_of_continuousOn hk3
  refine ⟨Cpin * M_bar + Cpin * M_bar + M_k, fun t ht => ?_⟩
  have hβt := hβ_min t ht
  rw [dite_eq_left hβt]
  have hcont_x : ContinuousOn (fun x => (y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) (Icc (1 / 4 : ℝ) 2) :=
    ((hfw hχ hctx t ht hβt (hβ_fw t ht)).mono
      (fun x (hx : x ∈ Icc (1 / 4 : ℝ) 2) => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)).div_const _
  have b1 := ((hpin (y.β t) (hβ_pin t ht)).2.2.2 (fun x => (y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)
    _ M_bar hcont_x (hbarWv_bd t ht hβt)).2
  have b2 := ((hpin (y.β s) (hβ_pin s hs)).2.2.2 (fun x => (y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)
    _ M_bar hcont_x (hbarWv_bd t ht hβt)).2
  have b3 := hM_k t ht
  rw [Real.norm_eq_abs] at b3
  unfold pairDefectE
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3)

/-- The causal exponential response `∫_{s₀}^t e^{−P(t−r)}E_r dr` of a source which is integrable on `[s₀, S]` and
continuous on `(s₀, S)` solves `k' = E − Pk`. -/
theorem hasDerivAt_exp_response {E : ℝ → ℝ} {P s₀ S : ℝ} (hE : IntegrableOn E (Icc s₀ S))
    (hEc : ContinuousOn E (Ioo s₀ S)) {t : ℝ} (ht : t ∈ Ioo s₀ S) :
    HasDerivAt (fun t => ∫ r in s₀..t, Real.exp (-(P * (t - r))) * E r)
      (E t - P * ∫ r in s₀..t, Real.exp (-(P * (t - r))) * E r) t := by
  have hfun : (fun t => ∫ r in s₀..t, Real.exp (-(P * (t - r))) * E r) =
      fun t => Real.exp (-(P * t)) * ∫ r in s₀..t, Real.exp (P * r) * E r := by
    funext u
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcexp : Continuous fun r : ℝ => Real.exp (P * r) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint : IntegrableOn (fun r => Real.exp (P * r) * E r) (Icc s₀ S) :=
    hE.continuousOn_mul hcexp.continuousOn isCompact_Icc
  have hii : IntervalIntegrable (fun r => Real.exp (P * r) * E r) volume s₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr (hint.mono_set (Icc_subset_Icc_right ht.2.le))
  have hcont : ContinuousOn (fun r => Real.exp (P * r) * E r) (Ioo s₀ S) := hcexp.continuousOn.mul hEc
  have hG : HasDerivAt (fun t => ∫ r in s₀..t, Real.exp (P * r) * E r) (Real.exp (P * t) * E t) t :=
    intervalIntegral.integral_hasDerivAt_right hii (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have he : HasDerivAt (fun t : ℝ => Real.exp (-(P * t))) (Real.exp (-(P * t)) * (-(P * 1))) t :=
    (((hasDerivAt_id t).const_mul P).neg).exp
  rw [hfun]
  refine (he.mul hG).congr_deriv ?_
  have h1 : Real.exp (-(P * t)) * (Real.exp (P * t) * E t) = E t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h2 : (∫ r in s₀..t, Real.exp (-(P * (t - r))) * E r) =
      Real.exp (-(P * t)) * ∫ r in s₀..t, Real.exp (P * r) * E r := congrFun hfun t
  rw [h2]
  linear_combination h1

/-- **Lemma `fimiv7:pair`, the zero-data causal response.** For the pair source `(−F_sE_{st}, E_{st})` in the frozen
equation, `k_pair(t) = ∫_{s₀}^t e^{−P_s(t−r)}E_{sr} dr` satisfies `k_pair' = E_{st} − P_sk_pair`, and
`(−F_sk_pair, k_pair)` is the response of the kernel `𝖪_s`: the kernel of the pair direction is
`1_{t>0}e^{−P_st}(−F_s, 1)`, and the atom of `k'` at `t = 0` is the term `E_{st}`. The moments, the direct term
`E_{ss} = −ε_sk̄_s`, `(fimiv7:Ebound)` and `(fimiv7:paircost)` are `A.fimiv7_pair_final`. -/
theorem fimiv7_pair_response_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ : PosPoly) (tp : CoarseTubeParams)
        (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        IsPhysCutoff C.R χ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContinuousOn y.k (Icc s₀ S) →
        (∀ t ∈ Icc s₀ S, βstar ≤ y.β t) →
        CoarseTube' Φ.PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : Φ.β₁ ≤ y.β s,
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          let Ss := Φ.PF.five (y.β s) hβs
          let Fs : H2Space as := refColAt ν (y.β s) as
          let Est := fun t => if ht : Φ.β₁ ≤ y.β t then pairDefectE Φ.PF ρ χ F T y s₀ s t ht else 0
          let kpair := fun t => ∫ r in s₀..t, Real.exp (-(Ps * (t - r))) * Est r
          IntegrableOn Est (Icc s₀ S) ∧
          kpair s₀ = 0 ∧
          (∀ t ∈ Ioo s₀ S, HasDerivAt kpair (Est t - Ps * kpair t) t) ∧
          (∀ τ : ℝ, Ss.splitKernel τ (-Fs, (1 : ℂ)) = if 0 < τ then Real.exp (-(Ps * τ)) • (-Fs, (1 : ℂ)) else 0) ∧
          ∀ t ∈ Icc s₀ S,
            IntegrableOn (fun r => Ss.splitKernel (t - r) (-(((Est r : ℝ) : ℂ) • Fs), ((Est r : ℝ) : ℂ))) (Icc s₀ S) ∧
            (∫ r in Icc s₀ S, Ss.splitKernel (t - r) (-(((Est r : ℝ) : ℂ) • Fs), ((Est r : ℝ) : ℂ))) =
              (-(((kpair t : ℝ) : ℂ) • Fs), ((kpair t : ℝ) : ℂ)) := by
  obtain ⟨β₁, hβ₁, hcont⟩ := pairDefectE_continuousOn_Ioo_final Φ.PF (M.mode_classical_C1_final_proved Φ)
  obtain ⟨β₂, _, hbd⟩ := pairDefectE_bounded Φ.PF
  obtain ⟨β₃, _, hker⟩ := splitKernel_pairVec_eq Φ.PF
  refine ⟨max β₁ (max β₂ β₃), hβ₁.trans (le_max_left _ _),
    fun ρ C χ M₀ tp F₀ T₀ F T τmax y s₀ S hχ hctx hk hβ hT s hs hβs => ?_⟩
  have hc := hcont hχ hctx hk (fun t ht => (le_max_left _ _).trans (hβ t ht)) hT s hs
  obtain ⟨Bd, hBd⟩ := hbd hχ hctx hk (fun t ht => ((le_max_left _ _).trans (le_max_right _ _)).trans (hβ t ht)) hT s hs
  have hkv := hker (y.β s) hβs (((le_max_right _ _).trans (le_max_right _ _)).trans (hβ s hs))
  dsimp only
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Ss := Φ.PF.five (y.β s) hβs
  set Fs : H2Space as := refColAt ν (y.β s) as
  set Est : ℝ → ℝ := fun t => if ht : Φ.β₁ ≤ y.β t then pairDefectE Φ.PF ρ χ F T y s₀ s t ht else 0
  have hEint : IntegrableOn Est (Icc s₀ S) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    refine Integrable.mono' (g := fun _ => Bd) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact hBd t (Ioo_subset_Icc_self ht)
  refine ⟨hEint, intervalIntegral.integral_same, fun t ht => hasDerivAt_exp_response hEint hc ht, hkv, fun t ht => ?_⟩
  have hker_r : ∀ r : ℝ, Ss.splitKernel (t - r) (-(((Est r : ℝ) : ℂ) • Fs), ((Est r : ℝ) : ℂ)) =
      (((Iio t).indicator (fun r => Real.exp (-(Ps * (t - r))) * Est r) r : ℝ) : ℂ) • ((-Fs, (1 : ℂ)) : AugSpace as) := by
    intro r
    have h1 : ((-(((Est r : ℝ) : ℂ) • Fs), ((Est r : ℝ) : ℂ)) : AugSpace as) = ((Est r : ℝ) : ℂ) • (-Fs, (1 : ℂ)) :=
      Prod.ext (smul_neg _ _).symm (by change _ = ((Est r : ℝ) : ℂ) • (1 : ℂ); rw [smul_eq_mul, mul_one])
    rw [h1, splitKernel_smul, hkv]
    by_cases hr : r < t
    · have h2 : 0 < t - r := sub_pos.mpr hr
      rw [ite_eq_left h2, indicator_of_mem (show r ∈ Iio t from hr),
        mul_comm (Real.exp (-(Ps * (t - r)))) (Est r), Complex.ofReal_mul, mul_smul]
      exact congrArg (fun v => ((Est r : ℝ) : ℂ) • v) (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
    · have h2 : ¬ 0 < t - r := fun h => hr (sub_pos.mp h)
      rw [ite_eq_right h2, indicator_of_notMem (show r ∉ Iio t from hr), smul_zero, Complex.ofReal_zero, zero_smul]
  have hgi : IntegrableOn (fun r => Real.exp (-(Ps * (t - r))) * Est r) (Icc s₀ S) :=
    hEint.continuousOn_mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)).neg).continuousOn isCompact_Icc
  have hind : IntegrableOn ((Iio t).indicator fun r => Real.exp (-(Ps * (t - r))) * Est r) (Icc s₀ S) :=
    hgi.indicator measurableSet_Iio
  have hfun : (fun r => Ss.splitKernel (t - r) (-(((Est r : ℝ) : ℂ) • Fs), ((Est r : ℝ) : ℂ))) = fun r =>
      (((Iio t).indicator (fun r => Real.exp (-(Ps * (t - r))) * Est r) r : ℝ) : ℂ) • ((-Fs, (1 : ℂ)) : AugSpace as) :=
    funext hker_r
  rw [hfun]
  refine ⟨(Integrable.ofReal hind).smul_const _, ?_⟩
  have hval : (∫ r in Icc s₀ S, (Iio t).indicator (fun r => Real.exp (-(Ps * (t - r))) * Est r) r) =
      ∫ r in s₀..t, Real.exp (-(Ps * (t - r))) * Est r := by
    rw [setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le ht.1, ← integral_Ico_eq_integral_Ioc]
    congr 2
    ext r
    simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans ht.2⟩, h.2⟩⟩
  have h3 := integral_smul_const (μ := volume.restrict (Icc s₀ S))
    (fun r => (((Iio t).indicator (fun r => Real.exp (-(Ps * (t - r))) * Est r) r : ℝ) : ℂ))
    ((-Fs, (1 : ℂ)) : AugSpace as)
  rw [h3, integral_complex_ofReal, hval]
  exact Prod.ext (smul_neg _ _) (by change ((_ : ℝ) : ℂ) • (1 : ℂ) = _; rw [smul_eq_mul, mul_one])

end ThermoBlowup.Dyn.Final
