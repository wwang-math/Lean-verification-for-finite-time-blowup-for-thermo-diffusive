import ThermoBlowup.DynVIIA4
import ThermoBlowup.DynStmtR5
import ThermoBlowup.FimiDensity
import ThermoBlowup.BoundChains
import ThermoBlowup.SemigroupReal2

/-!
# Track EVIIA — File 5: Bochner `Y₀`/`𝒴` norm toolkit, chart speed / slow-path bridge, and #32 `fimiv7:Farow`

This file builds the shared analytical infrastructure for the dynamic integral estimates of Part VIIA
and proves **#32 Lemma `fimiv7:Farow`**:

1. **Bochner-integral and measurability toolkit for `R10.y0Norm` and `FiveModeData.augYNorm`**
   (100% unconditional):
   - `avgCLM`: bounded averaging functional `u ↦ (q - p)⁻¹ ∫_{(p, q)} u` on `HSpace a`;
   - `y0Norm_integral_le`, `augYNorm_integral_le`, `augYNormWithDeriv_integral_le`: Minkowski's
     integral inequality for `R10.y0Norm`, `S.augYNorm`, and `S.augYNormWithDeriv`;
   - `aestronglyMeasurable_y0Norm_of_aestronglyMeasurable`,
     `aestronglyMeasurable_augYNorm_of_aestronglyMeasurable`,
     `aestronglyMeasurable_splitKernel_of`, `aestronglyMeasurable_causalKernel_of`.
2. **Chart speed, automatic regime elimination, and `IsSlowPathOnPow` bridge**:
   - `IsSlowPathOnPow` (matching Track EV `DynV4.lean` verbatim) and general-degree
     `trajsourcev6_theorem_statement''` / `trajsourcev6_difference_statement''` (with `'' → '` at
     `k = 2`);
   - `chart_rho_ge_two_of_pathCtx`, `refMu_asymp_canon`, `chart_speed_two_sided_of_gauge`.
3. **#32 Lemma `fimiv7:Farow`** (`fimiv7_Farow_of : fimiv7_Farow_statement' PF ρ C`):
   - Part 1: exact algebraic, resolvent, and multiplier identities `(fimiv7:Faresolvent)`–
     `(fimiv7:Famultipliers)` from `fiveMode_linOp_refColAt` and `S.hresB.resolvent.left`;
   - Part 2: exact time-domain formula for `S.splitKernel t (Fa, 0)` (via
     `SemigroupReal.causal_A8_of_riesz` for `t ≥ 0` and exact unstable-mode FTC for `t < 0`),
     chained with `augYNorm_integral_le`, Tonelli weighted-convolution lemma,
     `fimiv7_identification_full_of`, `fimiv7_spectral_proved`, `P32_family`,
     `filteredprepv6_columns_statement'`, `Need.frozenallv4_eig_loc`, and
     `Need.centralspacev4_Fa_rows`;
   - Part 3: nearby path costs for `diffF` and `diffQF` (both `splitKernel` and `causalKernel`).
-/

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.VIIA

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. Averaging CLMs, Minkowski's inequality, and measurability for `y0Norm` / `augYNorm` -/

section Y0IntegralToolkit

/-- Compactly supported test vector in `HSpace a` whose inner product with `u` computes the
interval average `(q - p)⁻¹ ∫_{(p, q)} u(x) dx` for `0 ≤ p < q`. -/
noncomputable def avgTestFn (a p q : ℝ) (x : ℝ) : ℂ :=
  Set.indicator (Ioo p q) (fun t => ((((q - p) * ouW a t)⁻¹ : ℝ) : ℂ)) x

lemma avgTestFn_memLp {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q) :
    MemLp (avgTestFn a p q) 2 (ouMeasure a) := by
  have hmeas : AEStronglyMeasurable (avgTestFn a p q) (ouMeasure a) := by
    unfold avgTestFn
    refine ((Continuous.aestronglyMeasurable ?_).indicator measurableSet_Ioo)
    have hcont_ou : Continuous (fun t => ((q - p) * ouW a t)⁻¹) := by
      refine Continuous.inv₀ (continuous_const.mul (continuous_ouW a)) fun t => ?_
      exact mul_ne_zero (sub_pos.mpr hpq).ne' (Real.exp_pos _).ne'
    exact Complex.continuous_ofReal.comp hcont_ou
  have hM_pos : 0 < ((q - p) * Real.exp (-(a * q ^ 2 / 2)))⁻¹ := by
    have := sub_pos.mpr hpq; positivity
  refine ((memLp_const_iff (c := ((q - p) * Real.exp (-(a * q ^ 2 / 2)))⁻¹)
    (by norm_num : (2 : ENNReal) ≠ 0) ENNReal.ofNat_ne_top).mpr
    (Or.inr (isFiniteMeasure_ouMeasure ha).measure_univ_lt_top)).mono' hmeas ?_
  · filter_upwards with x
    unfold avgTestFn
    by_cases hx : x ∈ Ioo p q
    · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 0 < (q - p) * ouW a x := mul_pos (sub_pos.mpr hpq) (Real.exp_pos _)
      rw [abs_of_pos (inv_pos.mpr hpos)]
      refine inv_anti₀ (mul_pos (sub_pos.mpr hpq) (Real.exp_pos _)) ?_
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr hpq).le
      unfold ouW
      apply Real.exp_le_exp.mpr
      have hsq : x ^ 2 ≤ q ^ 2 := by nlinarith only [hp, hx.1, hx.2]
      nlinarith only [ha, hsq]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact hM_pos.le

/-- Bounded continuous linear functional `u ↦ (q - p)⁻¹ ∫_{(p, q)} u(x) dx` on `HSpace a`. -/
noncomputable def avgCLM (a p q : ℝ) : HSpace a →L[ℂ] ℂ :=
  innerSL ℂ (R10.toLpOU a (avgTestFn a p q))

lemma avgCLM_apply_of_formDomain {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q)
    {u : HSpace a} (hu : u ∈ formDomain ha) :
    avgCLM a p q u = (((q - p)⁻¹ : ℝ) : ℂ) * ∫ x in Ioo p q, ouRep ha u x := by
  unfold avgCLM
  rw [innerSL_apply_apply, MeasureTheory.L2.inner_def, integral_ouMeasure a]
  have hmem := avgTestFn_memLp ha hp hpq
  have hae_test : (R10.toLpOU a (avgTestFn a p q) : ℝ → ℂ) =ᵐ[ouMeasure a] avgTestFn a p q := by
    rw [R10.toLpOU_eq_of_memLp hmem]; exact hmem.coeFn_toLp
  have hae_u : (u : ℝ → ℂ) =ᵐ[ouMeasure a] ouRep ha u := (ouRep_spec ha hu).2.1
  have hae_vol : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ouW a x • inner ℂ ((R10.toLpOU a (avgTestFn a p q) : ℝ → ℂ) x) ((u : ℝ → ℂ) x) =
        Set.indicator (Ioo p q) (fun t => (((q - p)⁻¹ : ℝ) : ℂ) * ouRep ha u t) x := by
    filter_upwards [ouMeasure_ac a hae_test, ouMeasure_ac a hae_u] with x ht hv
    rw [ht, hv, RCLike.inner_apply, avgTestFn]
    by_cases hx : x ∈ Ioo p q
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.conj_ofReal, Complex.real_smul]
      have hou_ne : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      have hqp_ne : ((q - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hpq).ne'
      push_cast; field_simp [hou_ne, hqp_ne]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero, mul_zero, smul_zero]
  rw [setIntegral_congr_ae measurableSet_Ioi (by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_vol] with x hx hxi; exact hx hxi),
    setIntegral_indicator measurableSet_Ioo]
  have hsub : Ioi (0 : ℝ) ∩ Ioo p q = Ioo p q := inter_eq_right.mpr fun x hx => lt_of_le_of_lt hp hx.1
  rw [hsub, integral_const_mul]

lemma avgCLM_norm_le_of_bound {a p q M : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q)
    (_hM : 0 ≤ M) {u : HSpace a} (hu : u ∈ formDomain ha)
    (hb : ∀ x ∈ Ioo p q, ‖ouRep ha u x‖ ≤ M) :
    ‖avgCLM a p q u‖ ≤ M := by
  rw [avgCLM_apply_of_formDomain ha hp hpq hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sub_pos.mpr hpq))]
  have hcont : ContinuousOn (ouRep ha u) (Icc p q) :=
    (ouRep_spec ha hu).1.mono fun x hx => le_trans hp hx.1
  have hint : IntegrableOn (ouRep ha u) (Ioo p q) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h1 : ‖∫ x in Ioo p q, ouRep ha u x‖ ≤ ∫ x in Ioo p q, ‖ouRep ha u x‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ x in Ioo p q, ‖ouRep ha u x‖ ≤ ∫ _ in Ioo p q, M :=
    setIntegral_mono_on hint.norm
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo hb
  have h3 : ∫ _ in Ioo p q, M = (q - p) * M := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hpq).le]
  calc (q - p)⁻¹ * ‖∫ x in Ioo p q, ouRep ha u x‖
      ≤ (q - p)⁻¹ * ((q - p) * M) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) (inv_pos.mpr (sub_pos.mpr hpq)).le
    _ = M := by field_simp [(sub_pos.mpr hpq).ne']

lemma tendsto_avgCLM_right {a x₀ : ℝ} (ha : 0 < a) (hx₀ : 0 ≤ x₀)
    {u : HSpace a} (hu : u ∈ formDomain ha) :
    Tendsto (fun n : ℕ => avgCLM a x₀ (x₀ + 1 / ((n : ℝ) + 1)) u) atTop (𝓝 (ouRep ha u x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousWithinAt (ouRep ha u) (Ici 0) x₀ := (ouRep_spec ha hu).1 x₀ hx₀
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hδ_spec⟩ := hcont (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_lt : h < δ := by
    dsimp only [h]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 : 1 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    have := (div_lt_iff₀ hδ).mp h1
    linarith only [this]
  rw [dist_eq_norm, avgCLM_apply_of_formDomain ha hx₀ (by linarith only [hh_pos]) hu]
  have hsub_eq : x₀ + h - x₀ = h := by ring
  rw [hsub_eq]
  have hconst : ouRep ha u x₀ = ((h⁻¹ : ℝ) : ℂ) * ∫ _ in Ioo x₀ (x₀ + h), ouRep ha u x₀ := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, hsub_eq, ENNReal.toReal_ofReal hh_pos.le,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hh_pos.ne',
      Complex.ofReal_one, one_mul]
  have hint1 : IntegrableOn (ouRep ha u) (Ioo x₀ (x₀ + h)) :=
    (((ouRep_spec ha hu).1.mono (fun x (hx : x ∈ Icc x₀ (x₀ + h)) => le_trans hx₀ hx.1)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun _ : ℝ => ouRep ha u x₀) (Ioo x₀ (x₀ + h)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  conv_lhs => rw [hconst]
  rw [← mul_sub, ← integral_sub hint1 hint2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh_pos)]
  have hbound : ‖∫ x in Ioo x₀ (x₀ + h), (ouRep ha u x - ouRep ha u x₀)‖ ≤ h * (ε / 2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm : ∫ x in Ioo x₀ (x₀ + h), ‖ouRep ha u x - ouRep ha u x₀‖ ≤ ∫ _ in Ioo x₀ (x₀ + h), (ε / 2) := by
      refine setIntegral_mono_on (hint1.sub hint2).norm
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun x hx => ?_
      have hx0 : x ∈ Ici (0 : ℝ) := le_trans hx₀ hx.1.le
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        linarith only [hx.2, hh_lt]
      rw [← dist_eq_norm]
      exact (hδ_spec hx0 hdist).le
    refine hm.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, hsub_eq, ENNReal.toReal_ofReal hh_pos.le]
  calc h⁻¹ * ‖∫ x in Ioo x₀ (x₀ + h), (ouRep ha u x - ouRep ha u x₀)‖
      ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hh_pos).le
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := half_lt_self hε

lemma tendsto_avgCLM_left {a x₀ : ℝ} (ha : 0 < a) (hx₀ : 0 < x₀)
    {u : HSpace a} (hu : u ∈ formDomain ha) :
    Tendsto (fun n : ℕ => avgCLM a (x₀ - 1 / ((n : ℝ) + 1)) x₀ u) atTop (𝓝 (ouRep ha u x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousWithinAt (ouRep ha u) (Ici 0) x₀ := (ouRep_spec ha hu).1 x₀ hx₀.le
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hδ_spec⟩ := hcont (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ x₀)
  refine ⟨N, fun n hn => ?_⟩
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hmin_pos : 0 < min δ x₀ := lt_min hδ hx₀
  have hh_lt_min : h < min δ x₀ := by
    dsimp only [h]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 : 1 / min δ x₀ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    have := (div_lt_iff₀ hmin_pos).mp h1
    linarith only [this]
  have hh_lt : h < δ := lt_of_lt_of_le hh_lt_min (min_le_left _ _)
  have hp_nn : 0 ≤ x₀ - h := by linarith only [lt_of_lt_of_le hh_lt_min (min_le_right _ _)]
  rw [dist_eq_norm, avgCLM_apply_of_formDomain ha hp_nn (by linarith only [hh_pos]) hu]
  have hsub_eq : x₀ - (x₀ - h) = h := by ring
  rw [hsub_eq]
  have hconst : ouRep ha u x₀ = ((h⁻¹ : ℝ) : ℂ) * ∫ _ in Ioo (x₀ - h) x₀, ouRep ha u x₀ := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, hsub_eq, ENNReal.toReal_ofReal hh_pos.le,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hh_pos.ne',
      Complex.ofReal_one, one_mul]
  have hint1 : IntegrableOn (ouRep ha u) (Ioo (x₀ - h) x₀) :=
    (((ouRep_spec ha hu).1.mono (fun x (hx : x ∈ Icc (x₀ - h) x₀) => le_trans hp_nn hx.1)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun _ : ℝ => ouRep ha u x₀) (Ioo (x₀ - h) x₀) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  conv_lhs => rw [hconst]
  rw [← mul_sub, ← integral_sub hint1 hint2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh_pos)]
  have hbound : ‖∫ x in Ioo (x₀ - h) x₀, (ouRep ha u x - ouRep ha u x₀)‖ ≤ h * (ε / 2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm : ∫ x in Ioo (x₀ - h) x₀, ‖ouRep ha u x - ouRep ha u x₀‖ ≤ ∫ _ in Ioo (x₀ - h) x₀, (ε / 2) := by
      refine setIntegral_mono_on (hint1.sub hint2).norm
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun x hx => ?_
      have hx0 : x ∈ Ici (0 : ℝ) := le_trans hp_nn hx.1.le
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        linarith only [hx.1, hh_lt]
      rw [← dist_eq_norm]
      exact (hδ_spec hx0 hdist).le
    refine hm.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, hsub_eq, ENNReal.toReal_ofReal hh_pos.le]
  calc h⁻¹ * ‖∫ x in Ioo (x₀ - h) x₀, (ouRep ha u x - ouRep ha u x₀)‖
      ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hh_pos).le
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := half_lt_self hε

/-- Endpoints of `R10.obsStrip P M`: when `1 < P`, `0 < M`, and `innerC0 < P`, `obsStrip P M` is a
nondegenerate closed interval `[xL, xR]` with `0 ≤ xL < xR`. -/
lemma obsStrip_endpoints {P M : ℝ} (hP : 1 < P) (hM : 0 < M) (hc : innerC0 < P) :
    let xL := max 0 (xof P innerC0 (-(M * Real.log P)))
    let xR := xof P innerC0 (M * Real.log P)
    R10.obsStrip P M = Icc xL xR ∧ 0 ≤ xL ∧ xL < xR := by
  have hP0 : 0 < P := lt_trans zero_lt_one hP
  have hlog : 0 < Real.log P := Real.log_pos hP
  have hMlog : 0 < M * Real.log P := mul_pos hM hlog
  refine ⟨R10.obsStrip_eq_Icc hP0, le_max_left _ _, max_lt ?_ ?_⟩
  · unfold xof
    rw [show (0 : ℝ) < 1 + (M * Real.log P - innerC0) / P ↔ -1 < (M * Real.log P - innerC0) / P by
      constructor <;> intro h <;> linarith]
    rw [lt_div_iff₀ hP0]; linarith only [hMlog, hc]
  · unfold xof
    have : (-(M * Real.log P) - innerC0) / P < (M * Real.log P - innerC0) / P :=
      div_lt_div_of_pos_right (by linarith only [hMlog]) hP0
    linarith only [this]

/-- **Minkowski's integral inequality for `R10.y0Norm`**: if `E` is measurable, `f : ℝ → H2Space a`
is Bochner integrable on `E`, `f t ∈ pairFormDomain ha` a.e. on `E`, `∫ t in E, f t ∈ pairFormDomain ha`,
and `t ↦ R10.y0Norm ha Pr P M (f t)` is integrable on `E`, then
`R10.y0Norm ha Pr P M (∫ t in E, f t) ≤ ∫ t in E, R10.y0Norm ha Pr P M (f t)`. -/
theorem y0Norm_integral_le {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile}
    (hP : 1 < P) (hM : 0 < M) (hc : innerC0 < P)
    {E : Set ℝ} {f : ℝ → H2Space a}
    (hf_int : IntegrableOn f E)
    (hf_dom : ∀ᵐ t ∂(volume.restrict E), R10.pairFormDomain ha (f t))
    (hU_dom : R10.pairFormDomain ha (∫ t in E, f t))
    (hy0_int : IntegrableOn (fun t => R10.y0Norm ha Pr P M (f t)) E) :
    R10.y0Norm ha Pr P M (∫ t in E, f t) ≤ ∫ t in E, R10.y0Norm ha Pr P M (f t) := by
  have hP0 : 0 < P := lt_trans zero_lt_one hP
  obtain ⟨hstrip_eq, hxL_nn, hxL_lt⟩ := obsStrip_endpoints hP hM hc
  set xL := max 0 (xof P innerC0 (-(M * Real.log P)))
  set xR := xof P innerC0 (M * Real.log P)
  set U : H2Space a := ∫ t in E, f t
  have hU1 : U.1 = ∫ t in E, (f t).1 :=
    (((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).restrictScalars ℝ).integral_comp_comm hf_int).symm
  have hU2 : U.2 = ∫ t in E, (f t).2 :=
    (((ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).restrictScalars ℝ).integral_comp_comm hf_int).symm
  have hf1_int : IntegrableOn (fun t => (f t).1) E :=
    ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).restrictScalars ℝ).integrable_comp hf_int
  have hf2_int : IntegrableOn (fun t => (f t).2) E :=
    ((ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).restrictScalars ℝ).integrable_comp hf_int
  have hSE_int : IntegrableOn (fun t => a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (f t).1‖) E := by
    have hm : AEStronglyMeasurable (fun t => a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (f t).1‖)
        (volume.restrict E) :=
      aestronglyMeasurable_const.mul
        (((Pr.SE.op : HSpace a →L[ℂ] HSpace a).continuous).comp_aestronglyMeasurable hf1_int.aestronglyMeasurable).norm
    refine hy0_int.mono' hm ?_
    filter_upwards with t
    have hnn : 0 ≤ a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (f t).1‖ :=
      mul_nonneg (Real.rpow_nonneg ha.le _) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold R10.y0Norm
    have hss_nn : 0 ≤ R10.stripSup ha P M (f t) :=
      Real.sSup_nonneg fun r hr => by rcases hr with ⟨_, _, rfl⟩; exact norm_nonneg _
    linarith only [hss_nn]
  have hstrip_int : IntegrableOn (fun t => R10.stripSup ha P M (f t)) E := by
    have heq : (fun t => R10.stripSup ha P M (f t)) =
        fun t => R10.y0Norm ha Pr P M (f t) - a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (f t).1‖ := by
      funext t; unfold R10.y0Norm; ring
    rw [heq]; exact hy0_int.sub hSE_int
  have havg_bd : ∀ {p q : ℝ}, 0 ≤ p → p < q → Ioo p q ⊆ R10.obsStrip P M →
      ‖avgCLM a p q U.1‖ ≤ ∫ t in E, R10.stripSup ha P M (f t) ∧
      ‖avgCLM a p q U.2‖ ≤ ∫ t in E, R10.stripSup ha P M (f t) := by
    intro p q hp hpq hsub
    have hcomp1 : avgCLM a p q U.1 = ∫ t in E, avgCLM a p q (f t).1 := by
      rw [hU1]; exact ((avgCLM a p q).restrictScalars ℝ).integral_comp_comm hf1_int |>.symm
    have hcomp2 : avgCLM a p q U.2 = ∫ t in E, avgCLM a p q (f t).2 := by
      rw [hU2]; exact ((avgCLM a p q).restrictScalars ℝ).integral_comp_comm hf2_int |>.symm
    have hpt1 : ∀ᵐ t ∂(volume.restrict E), ‖avgCLM a p q (f t).1‖ ≤ R10.stripSup ha P M (f t) := by
      filter_upwards [hf_dom] with t ht
      have hss_nn : 0 ≤ R10.stripSup ha P M (f t) :=
        Real.sSup_nonneg fun r hr => by rcases hr with ⟨_, _, rfl⟩; exact norm_nonneg _
      refine avgCLM_norm_le_of_bound ha hp hpq hss_nn ht.1 fun x hx => ?_
      exact (le_max_left _ _).trans (le_csSup (R10.stripSup_bddAbove hP0 ht) ⟨x, hsub hx, rfl⟩)
    have hpt2 : ∀ᵐ t ∂(volume.restrict E), ‖avgCLM a p q (f t).2‖ ≤ R10.stripSup ha P M (f t) := by
      filter_upwards [hf_dom] with t ht
      have hss_nn : 0 ≤ R10.stripSup ha P M (f t) :=
        Real.sSup_nonneg fun r hr => by rcases hr with ⟨_, _, rfl⟩; exact norm_nonneg _
      refine avgCLM_norm_le_of_bound ha hp hpq hss_nn ht.2 fun x hx => ?_
      exact (le_max_right _ _).trans (le_csSup (R10.stripSup_bddAbove hP0 ht) ⟨x, hsub hx, rfl⟩)
    refine ⟨?_, ?_⟩
    · rw [hcomp1]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (((avgCLM a p q).restrictScalars ℝ).integrable_comp hf1_int).norm hstrip_int hpt1)
    · rw [hcomp2]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (((avgCLM a p q).restrictScalars ℝ).integrable_comp hf2_int).norm hstrip_int hpt2)
  have hstrip_le : R10.stripSup ha P M U ≤ ∫ t in E, R10.stripSup ha P M (f t) := by
    unfold R10.stripSup
    refine csSup_le ((R10.obsStrip_nonempty hP.le hM.le hc.le).image _) ?_
    rintro _ ⟨x₀, hx₀, rfl⟩
    rw [hstrip_eq] at hx₀
    have hx₀_nn : 0 ≤ x₀ := le_trans hxL_nn hx₀.1
    dsimp only
    rw [Prod.norm_def, max_le_iff]
    rcases lt_or_eq_of_le hx₀.2 with hlt | rfl
    · have ht1 := (tendsto_avgCLM_right ha hx₀_nn hU_dom.1).norm
      have ht2 := (tendsto_avgCLM_right ha hx₀_nn hU_dom.2).norm
      have hev : ∀ᶠ n : ℕ in atTop,
          ‖avgCLM a x₀ (x₀ + 1 / ((n : ℝ) + 1)) U.1‖ ≤ ∫ t in E, R10.stripSup ha P M (f t) ∧
          ‖avgCLM a x₀ (x₀ + 1 / ((n : ℝ) + 1)) U.2‖ ≤ ∫ t in E, R10.stripSup ha P M (f t) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (xR - x₀))
        filter_upwards [eventually_ge_atTop N] with n hn
        have hh_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have hh_le : 1 / ((n : ℝ) + 1) ≤ xR - x₀ := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have h1 : 1 / (xR - x₀) < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
          have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp h1
          linarith only [this]
        refine havg_bd hx₀_nn (by linarith only [hh_pos]) ?_
        rw [hstrip_eq]
        exact fun x hx => ⟨le_trans hx₀.1 hx.1.le, by linarith only [hx.2, hh_le]⟩
      exact ⟨le_of_tendsto ht1 (hev.mono fun _ h => h.1), le_of_tendsto ht2 (hev.mono fun _ h => h.2)⟩
    · have hxR_pos : 0 < xR := lt_of_le_of_lt hxL_nn hxL_lt
      have ht1 := (tendsto_avgCLM_left ha hxR_pos hU_dom.1).norm
      have ht2 := (tendsto_avgCLM_left ha hxR_pos hU_dom.2).norm
      have hev : ∀ᶠ n : ℕ in atTop,
          ‖avgCLM a (xR - 1 / ((n : ℝ) + 1)) xR U.1‖ ≤ ∫ t in E, R10.stripSup ha P M (f t) ∧
          ‖avgCLM a (xR - 1 / ((n : ℝ) + 1)) xR U.2‖ ≤ ∫ t in E, R10.stripSup ha P M (f t) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (xR - xL))
        filter_upwards [eventually_ge_atTop N] with n hn
        have hh_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have hh_le : 1 / ((n : ℝ) + 1) ≤ xR - xL := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have h1 : 1 / (xR - xL) < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
          have := (div_lt_iff₀ (sub_pos.mpr hxL_lt)).mp h1
          linarith only [this]
        refine havg_bd (by linarith only [hxL_nn, hh_le]) (by linarith only [hh_pos]) ?_
        rw [hstrip_eq]
        exact fun x hx => ⟨by linarith only [hx.1, hh_le], hx.2.le⟩
      exact ⟨le_of_tendsto ht1 (hev.mono fun _ h => h.1), le_of_tendsto ht2 (hev.mono fun _ h => h.2)⟩
  have hSE_le : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ≤
      ∫ t in E, a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (f t).1‖ := by
    have hcomp : (Pr.SE.op : HSpace a →L[ℂ] HSpace a) U.1 =
        ∫ t in E, (Pr.SE.op : HSpace a →L[ℂ] HSpace a) (f t).1 := by
      rw [hU1]; exact ((Pr.SE.op : HSpace a →L[ℂ] HSpace a).restrictScalars ℝ).integral_comp_comm hf1_int |>.symm
    rw [hcomp, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.rpow_nonneg ha.le _)
  have hadd : (∫ t in E, R10.stripSup ha P M (f t)) +
      (∫ t in E, a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (f t).1‖) =
      ∫ t in E, R10.y0Norm ha Pr P M (f t) := by
    rw [← integral_add hstrip_int hSE_int]; rfl
  have hgoal : R10.y0Norm ha Pr P M U =
      R10.stripSup ha P M U + a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ := rfl
  rw [← hadd, hgoal]
  linarith only [hstrip_le, hSE_le]

/-- **Minkowski's integral inequality for `S.augYNorm C.M`**. -/
theorem augYNorm_integral_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (C : CutsData)
    (hP : 1 < refP ν β) (hc : innerC0 < refP ν β)
    {E : Set ℝ} {f : ℝ → AugSpace a}
    (hf_int : IntegrableOn f E)
    (hf_dom : ∀ᵐ t ∂(volume.restrict E), R10.pairFormDomain D.ha (f t).1)
    (hU_dom : R10.pairFormDomain D.ha (∫ t in E, f t).1)
    (hy_int : IntegrableOn (fun t => S.augYNorm C.M (f t)) E) :
    S.augYNorm C.M (∫ t in E, f t) ≤ ∫ t in E, S.augYNorm C.M (f t) := by
  set U : AugSpace a := ∫ t in E, f t
  have hfst_int : IntegrableOn (fun t => (f t).1) E :=
    ((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integrable_comp hf_int
  have hsnd_int : IntegrableOn (fun t => (f t).2) E :=
    ((ContinuousLinearMap.snd ℂ (H2Space a) ℂ).restrictScalars ℝ).integrable_comp hf_int
  have hU1 : U.1 = ∫ t in E, (f t).1 :=
    (((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integral_comp_comm hf_int).symm
  have hU2 : U.2 = ∫ t in E, (f t).2 :=
    (((ContinuousLinearMap.snd ℂ (H2Space a) ℂ).restrictScalars ℝ).integral_comp_comm hf_int).symm
  have hell_int : IntegrableOn (fun t => ((refP ν β : ℂ) * S.ellCLM (f t).1)) E :=
    (((refP ν β : ℂ) • S.ellCLM).restrictScalars ℝ).integrable_comp hfst_int
  have hUell : (refP ν β : ℂ) * S.ellCLM U.1 = ∫ t in E, (refP ν β : ℂ) * S.ellCLM (f t).1 := by
    rw [hU1]
    exact ((((refP ν β : ℂ) • S.ellCLM).restrictScalars ℝ).integral_comp_comm hfst_int).symm
  have hy0_int : IntegrableOn (fun t => R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1) E := by
    have heq : (fun t => R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1) =
        fun t => S.augYNorm C.M (f t) - ‖(f t).2‖ - ‖(refP ν β : ℂ) * S.ellCLM (f t).1‖ := by
      funext t; unfold FiveModeData.augYNorm R10.y0C2Norm; ring
    rw [heq]; exact (hy_int.sub hsnd_int.norm).sub hell_int.norm
  have h1 : R10.y0Norm D.ha D.prof (refP ν β) C.M U.1 ≤
      ∫ t in E, R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1 := by
    rw [hU1]
    exact y0Norm_integral_le hP C.hM_pos hc hfst_int hf_dom (hU1 ▸ hU_dom) hy0_int
  have h2 : ‖U.2‖ ≤ ∫ t in E, ‖(f t).2‖ := by
    rw [hU2]; exact norm_integral_le_integral_norm _
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM U.1‖ ≤ ∫ t in E, ‖(refP ν β : ℂ) * S.ellCLM (f t).1‖ := by
    rw [hUell]; exact norm_integral_le_integral_norm _
  unfold FiveModeData.augYNorm R10.y0C2Norm
  have hsum : ∫ t in E, (R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1 +
        ‖(f t).2‖ + ‖(refP ν β : ℂ) * S.ellCLM (f t).1‖) =
      (∫ t in E, R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1) +
      (∫ t in E, ‖(f t).2‖) + (∫ t in E, ‖(refP ν β : ℂ) * S.ellCLM (f t).1‖) := by
    have h12 := integral_add hy0_int hsnd_int.norm
    have h123 := integral_add (hy0_int.add hsnd_int.norm) hell_int.norm
    exact h123.trans (congrArg (· + _) h12)
  linarith only [h1, h2, h3, hsum]

/-- **Minkowski's integral inequality for `S.augYNormWithDeriv C.M`** with separate `k'` integrand. -/
theorem augYNormWithDeriv_integral_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (C : CutsData)
    (hP : 1 < refP ν β) (hc : innerC0 < refP ν β)
    {E : Set ℝ} {f : ℝ → AugSpace a} {g : ℝ → ℂ}
    (hf_int : IntegrableOn f E) (hg_int : IntegrableOn g E)
    (hf_dom : ∀ᵐ t ∂(volume.restrict E), R10.pairFormDomain D.ha (f t).1)
    (hU_dom : R10.pairFormDomain D.ha (∫ t in E, f t).1)
    (hy_int : IntegrableOn (fun t => S.augYNormWithDeriv C.M (f t) (g t)) E) :
    S.augYNormWithDeriv C.M (∫ t in E, f t) (∫ t in E, g t) ≤
      ∫ t in E, S.augYNormWithDeriv C.M (f t) (g t) := by
  set U : AugSpace a := ∫ t in E, f t
  have hfst_int : IntegrableOn (fun t => (f t).1) E :=
    ((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integrable_comp hf_int
  have hsnd_int : IntegrableOn (fun t => (f t).2) E :=
    ((ContinuousLinearMap.snd ℂ (H2Space a) ℂ).restrictScalars ℝ).integrable_comp hf_int
  have hU1 : U.1 = ∫ t in E, (f t).1 :=
    (((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integral_comp_comm hf_int).symm
  have hU2 : U.2 = ∫ t in E, (f t).2 :=
    (((ContinuousLinearMap.snd ℂ (H2Space a) ℂ).restrictScalars ℝ).integral_comp_comm hf_int).symm
  have hy0_int : IntegrableOn (fun t => R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1) E := by
    have heq : (fun t => R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1) =
        fun t => S.augYNormWithDeriv C.M (f t) (g t) - ‖(f t).2‖ - ‖g t‖ := by
      funext t; unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm; ring
    rw [heq]; exact (hy_int.sub hsnd_int.norm).sub hg_int.norm
  have h1 : R10.y0Norm D.ha D.prof (refP ν β) C.M U.1 ≤
      ∫ t in E, R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1 := by
    rw [hU1]; exact y0Norm_integral_le hP C.hM_pos hc hfst_int hf_dom (hU1 ▸ hU_dom) hy0_int
  have h2 : ‖U.2‖ ≤ ∫ t in E, ‖(f t).2‖ := by
    rw [hU2]; exact norm_integral_le_integral_norm _
  have h3 : ‖∫ t in E, g t‖ ≤ ∫ t in E, ‖g t‖ := norm_integral_le_integral_norm _
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
  have hsum : ∫ t in E, (R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1 + ‖(f t).2‖ + ‖g t‖) =
      (∫ t in E, R10.y0Norm D.ha D.prof (refP ν β) C.M (f t).1) +
      (∫ t in E, ‖(f t).2‖) + (∫ t in E, ‖g t‖) := by
    have h12 := integral_add hy0_int hsnd_int.norm
    have h123 := integral_add (hy0_int.add hsnd_int.norm) hg_int.norm
    exact h123.trans (congrArg (· + _) h12)
  linarith only [h1, h2, h3, hsum]

/-- Pointwise evaluation `t ↦ ouRep ha (f t) x₀` is `AEStronglyMeasurable`. -/
lemma aestronglyMeasurable_ouRep_eval {a x₀ : ℝ} (ha : 0 < a) (hx₀ : 0 ≤ x₀)
    {E : Set ℝ} {f : ℝ → HSpace a}
    (hf : AEStronglyMeasurable f (volume.restrict E))
    (hdom : ∀ᵐ t ∂(volume.restrict E), f t ∈ formDomain ha) :
    AEStronglyMeasurable (fun t => ouRep ha (f t) x₀) (volume.restrict E) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) t => avgCLM a x₀ (x₀ + 1 / ((n : ℝ) + 1)) (f t)) ?_ ?_
  · intro n
    exact ((avgCLM a x₀ (x₀ + 1 / ((n : ℝ) + 1))).continuous).comp_aestronglyMeasurable hf
  · filter_upwards [hdom] with t ht
    exact tendsto_avgCLM_right ha hx₀ ht

/-- **`AEStronglyMeasurable` of `t ↦ R10.y0Norm ha Pr P M (f t)`** via countable rational suprema
on the nondegenerate compact interval `obsStrip P M = [xL, xR]`. -/
theorem aestronglyMeasurable_y0Norm_of_aestronglyMeasurable
    {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile}
    (hP : 1 < P) (hM : 0 < M) (hc : innerC0 < P)
    {E : Set ℝ} {f : ℝ → H2Space a}
    (hf : AEStronglyMeasurable f (volume.restrict E))
    (hdom : ∀ᵐ t ∂(volume.restrict E), R10.pairFormDomain ha (f t)) :
    AEStronglyMeasurable (fun t => R10.y0Norm ha Pr P M (f t)) (volume.restrict E) := by
  have hP0 : 0 < P := lt_trans zero_lt_one hP
  obtain ⟨hstrip_eq, hxL_nn, hxL_lt⟩ := obsStrip_endpoints hP hM hc
  set xL := max 0 (xof P innerC0 (-(M * Real.log P)))
  set xR := xof P innerC0 (M * Real.log P)
  have hf1 : AEStronglyMeasurable (fun t => (f t).1) (volume.restrict E) :=
    continuous_fst.comp_aestronglyMeasurable hf
  have hf2 : AEStronglyMeasurable (fun t => (f t).2) (volume.restrict E) :=
    continuous_snd.comp_aestronglyMeasurable hf
  let Q := {q : ℚ // (q : ℝ) ∈ Ioo xL xR}
  have hQ_nonempty : Nonempty Q := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxL_lt
    exact ⟨⟨q, hq1, hq2⟩⟩
  have hstrip_eq_iSup : ∀ᵐ t ∂(volume.restrict E),
      R10.stripSup ha P M (f t) = ⨆ q : Q, ‖(ouRep ha (f t).1 q.1, ouRep ha (f t).2 q.1)‖ := by
    filter_upwards [hdom] with t ht
    unfold R10.stripSup
    have hbdd : BddAbove ((fun x => ‖(ouRep ha (f t).1 x, ouRep ha (f t).2 x)‖) '' R10.obsStrip P M) :=
      R10.stripSup_bddAbove hP0 ht
    have hbddQ : BddAbove (range fun q : Q => ‖(ouRep ha (f t).1 q.1, ouRep ha (f t).2 q.1)‖) := by
      obtain ⟨B, hB⟩ := hbdd
      refine ⟨B, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact hB ⟨q.1, hstrip_eq ▸ Ioo_subset_Icc_self q.2, rfl⟩
    apply le_antisymm
    · refine csSup_le ((R10.obsStrip_nonempty hP.le hM.le hc.le).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      by_contra hlt
      push Not at hlt
      set Ssup := ⨆ q : Q, ‖(ouRep ha (f t).1 q.1, ouRep ha (f t).2 q.1)‖
      have hcont : ContinuousOn (fun y => ‖(ouRep ha (f t).1 y, ouRep ha (f t).2 y)‖) (Icc xL xR) :=
        (((ouRep_spec ha ht.1).1.mono (fun y (hy : y ∈ Icc xL xR) => le_trans hxL_nn hy.1)).prodMk
          ((ouRep_spec ha ht.2).1.mono (fun y (hy : y ∈ Icc xL xR) => le_trans hxL_nn hy.1))).norm
      rw [hstrip_eq] at hx
      have hc_at := Metric.continuousWithinAt_iff.mp (hcont x hx) (‖(ouRep ha (f t).1 x, ouRep ha (f t).2 x)‖ - Ssup)
        (sub_pos.mpr hlt)
      obtain ⟨δ, hδ, hδ_spec⟩ := hc_at
      have ha_lt_b : max xL (x - δ) < min xR (x + δ) := by
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨hxL_lt, by linarith only [hx.2, hδ]⟩, ⟨by linarith only [hx.1, hδ], by linarith only [hδ]⟩⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha_lt_b
      have hq_mem : (q : ℝ) ∈ Ioo xL xR := ⟨lt_of_le_of_lt (le_max_left _ _) hq1, lt_of_lt_of_le hq2 (min_le_left _ _)⟩
      have hq_dist : dist (q : ℝ) x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith only [lt_of_le_of_lt (le_max_right _ _) hq1],
          by linarith only [lt_of_lt_of_le hq2 (min_le_right _ _)]⟩
      have hval := hδ_spec (Ioo_subset_Icc_self hq_mem) hq_dist
      rw [Real.dist_eq] at hval
      have hq_le : ‖(ouRep ha (f t).1 q, ouRep ha (f t).2 q)‖ ≤ Ssup :=
        le_ciSup hbddQ ⟨q, hq_mem⟩
      have habs := (abs_lt.mp hval).1
      linarith only [habs, hq_le]
    · refine ciSup_le fun q => ?_
      exact le_csSup hbdd ⟨q.1, hstrip_eq ▸ Ioo_subset_Icc_self q.2, rfl⟩
  have hstrip_meas : AEStronglyMeasurable (fun t => R10.stripSup ha P M (f t)) (volume.restrict E) := by
    refine AEStronglyMeasurable.congr ?_ (hstrip_eq_iSup.mono fun t ht => ht.symm)
    have hq_meas : ∀ q : Q, AEMeasurable (fun t => ‖(ouRep ha (f t).1 q.1, ouRep ha (f t).2 q.1)‖)
        (volume.restrict E) := fun q => by
      have hq_nn : 0 ≤ (q.1 : ℝ) := le_trans hxL_nn q.2.1.le
      have m1 := aestronglyMeasurable_ouRep_eval ha hq_nn hf1 (hdom.mono fun _ h => h.1)
      have m2 := aestronglyMeasurable_ouRep_eval ha hq_nn hf2 (hdom.mono fun _ h => h.2)
      exact (m1.prodMk m2).norm.aemeasurable
    exact (AEMeasurable.iSup hq_meas).aestronglyMeasurable
  have hSE_meas : AEStronglyMeasurable
      (fun t => a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (f t).1‖)
      (volume.restrict E) :=
    aestronglyMeasurable_const.mul
      (((Pr.SE.op : HSpace a →L[ℂ] HSpace a).continuous).comp_aestronglyMeasurable hf1).norm
  exact hstrip_meas.add hSE_meas

/-- `AEStronglyMeasurable` of `t ↦ S.augYNorm C.M (f t)` from `AEStronglyMeasurable f`. -/
theorem aestronglyMeasurable_augYNorm_of_aestronglyMeasurable
    {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (C : CutsData)
    (hP : 1 < refP ν β) (hc : innerC0 < refP ν β)
    {E : Set ℝ} {f : ℝ → AugSpace a}
    (hf : AEStronglyMeasurable f (volume.restrict E))
    (hdom : ∀ᵐ t ∂(volume.restrict E), R10.pairFormDomain D.ha (f t).1) :
    AEStronglyMeasurable (fun t => S.augYNorm C.M (f t)) (volume.restrict E) := by
  have hf1 : AEStronglyMeasurable (fun t => (f t).1) (volume.restrict E) :=
    continuous_fst.comp_aestronglyMeasurable hf
  have hf2 : AEStronglyMeasurable (fun t => (f t).2) (volume.restrict E) :=
    continuous_snd.comp_aestronglyMeasurable hf
  have hy0 := aestronglyMeasurable_y0Norm_of_aestronglyMeasurable (Pr := D.prof) hP C.hM_pos hc hf1 hdom
  have hell : AEStronglyMeasurable (fun t => ‖(refP ν β : ℂ) * S.ellCLM (f t).1‖) (volume.restrict E) :=
    ((((refP ν β : ℂ) • S.ellCLM).continuous).comp_aestronglyMeasurable hf1).norm
  exact (hy0.add hf2.norm).add hell

/-- Every nonzero time slice `S.splitKernel τ x` (`τ ≠ 0`) lies in `SemigroupReal.augDom D.ha`. -/
lemma splitKernel_mem_pairFormDomain {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D)
    (hPhi_dom : ∀ j ∈ unstableModes, S.PhiAug j ∈ SemigroupReal.augDom D.ha)
    {τ : ℝ} (hτ : τ ≠ 0) (x : AugSpace a) :
    R10.pairFormDomain D.ha (S.splitKernel τ x).1 := by
  have hmem : S.splitKernel τ x ∈ SemigroupReal.augDom D.ha := by
    unfold FiveModeData.splitKernel
    by_cases hpos : 0 < τ
    · simp only [hpos, ↓reduceIte]
      exact Sectorial.semigroup_mem_dom S.hresB hpos (S.projStable x)
    · have hneg : τ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hτ
      simp only [hpos, hneg, ↓reduceIte]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hPhi_dom j hj))
  exact R10.pairFormDomain.of_ouDomain (Submodule.mem_prod.mp hmem).1

set_option maxHeartbeats 600000 in
/-- Joint continuity of `(τ, x) ↦ S.augSemigroup τ x` on `(0, ∞) × AugSpace a`, giving
`AEStronglyMeasurable` of `t ↦ S.splitKernel (s - t) (g t)` on any measurable set `E`. -/
theorem aestronglyMeasurable_splitKernel_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (s : ℝ) {E : Set ℝ} (hE : MeasurableSet E) {g : ℝ → AugSpace a}
    (hg : AEStronglyMeasurable g (volume.restrict E)) :
    AEStronglyMeasurable (fun t => S.splitKernel (s - t) (g t)) (volume.restrict E) := by
  have hS_cont_pos : ContinuousOn S.augSemigroup (Ioi (0 : ℝ)) := fun τ hτ =>
    ((Sectorial.semigroup_hasDerivAt S.hresB hτ).differentiableAt.continuousAt).continuousWithinAt
  have hlt : AEStronglyMeasurable (fun t => S.splitKernel (s - t) (g t))
      (volume.restrict (E ∩ Iio s)) := by
    have heq : ∀ᵐ t ∂(volume.restrict (E ∩ Iio s)),
        S.splitKernel (s - t) (g t) = S.augSemigroup (s - t) (S.projStable (g t)) := by
      filter_upwards [ae_restrict_mem (hE.inter measurableSet_Iio)] with t ht
      have hpos : 0 < s - t := sub_pos.mpr ht.2
      unfold FiveModeData.splitKernel; simp only [hpos, ↓reduceIte]
    refine AEStronglyMeasurable.congr ?_ (heq.mono fun _ h => h.symm)
    have hpair : AEStronglyMeasurable (fun t => (s - t, g t)) (volume.restrict (E ∩ Iio s)) :=
      (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
        (hg.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) t => S.augSemigroup (max (1 / ((n : ℝ) + 1)) (s - t)) (S.projStable (g t))) ?_ ?_
    · intro n
      have h1 : Continuous (fun p : ℝ × AugSpace a => S.augSemigroup (max (1 / ((n : ℝ) + 1)) p.1)) :=
        hS_cont_pos.comp_continuous (continuous_const.max continuous_fst) fun p =>
          lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (le_max_left _ _)
      have h2 : Continuous (fun p : ℝ × AugSpace a => S.projStable p.2) :=
        S.projStable.continuous.comp continuous_snd
      have hcont : Continuous (fun p : ℝ × AugSpace a =>
          S.augSemigroup (max (1 / ((n : ℝ) + 1)) p.1) (S.projStable p.2)) :=
        (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := AugSpace a) (F := AugSpace a)).continuous.comp (h1.prodMk h2)
      exact hcont.comp_aestronglyMeasurable hpair
    · filter_upwards [ae_restrict_mem (hE.inter measurableSet_Iio)] with t ht
      have hst : 0 < s - t := sub_pos.mpr ht.2
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s - t))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hle : 1 / ((n : ℝ) + 1) ≤ s - t := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 : 1 / (s - t) < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have := (div_lt_iff₀ hst).mp h1
        linarith only [this]
      rw [max_eq_right hle]
  have hgt : AEStronglyMeasurable (fun t => S.splitKernel (s - t) (g t))
      (volume.restrict (E ∩ Ioi s)) := by
    have heq : ∀ᵐ t ∂(volume.restrict (E ∩ Ioi s)),
        S.splitKernel (s - t) (g t) =
          -(∑ j ∈ unstableModes, (Real.exp (S.eig j * (s - t)) : ℂ) • (S.PsiAug j (g t) • S.PhiAug j)) := by
      filter_upwards [ae_restrict_mem (hE.inter measurableSet_Ioi)] with t ht
      have hst : s - t < 0 := sub_neg.mpr ht.2
      have hnot : ¬ (0 < s - t) := not_lt.mpr hst.le
      unfold FiveModeData.splitKernel; simp only [hnot, hst, ↓reduceIte]
    refine AEStronglyMeasurable.congr ?_ (heq.mono fun _ h => h.symm)
    have hg' : AEStronglyMeasurable g (volume.restrict (E ∩ Ioi s)) :=
      hg.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hterm : ∀ j : ModeIdx, AEStronglyMeasurable
        (fun t => (Real.exp (S.eig j * (s - t)) : ℂ) • (S.PsiAug j (g t) • S.PhiAug j))
        (volume.restrict (E ∩ Ioi s)) := fun j => by
      have h1 : AEStronglyMeasurable (fun t => (Real.exp (S.eig j * (s - t)) : ℂ))
          (volume.restrict (E ∩ Ioi s)) :=
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t => S.PsiAug j (g t) • S.PhiAug j)
          (volume.restrict (E ∩ Ioi s)) :=
        ((S.PsiAug j).continuous.comp_aestronglyMeasurable hg').smul aestronglyMeasurable_const
      exact h1.smul h2
    have hsum_eq : (fun t => -(∑ j ∈ unstableModes,
          (Real.exp (S.eig j * (s - t)) : ℂ) • (S.PsiAug j (g t) • S.PhiAug j))) =
        fun t => -((Real.exp (S.eig .frame1 * (s - t)) : ℂ) • (S.PsiAug .frame1 (g t) • S.PhiAug .frame1) +
          ((Real.exp (S.eig .frame2 * (s - t)) : ℂ) • (S.PsiAug .frame2 (g t) • S.PhiAug .frame2) +
          (Real.exp (S.eig .fast * (s - t)) : ℂ) • (S.PsiAug .fast (g t) • S.PhiAug .fast))) := by
      funext t
      have h1 : unstableModes = ({.frame1, .frame2, .fast} : Finset ModeIdx) := rfl
      rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hsum_eq]
    exact ((hterm .frame1).add ((hterm .frame2).add (hterm .fast))).neg
  have hunion : AEStronglyMeasurable (fun t => S.splitKernel (s - t) (g t))
      (volume.restrict ((E ∩ Iio s) ∪ (E ∩ Ioi s))) :=
    aestronglyMeasurable_union_iff.mpr ⟨hlt, hgt⟩
  have hae_eq : volume.restrict E = volume.restrict ((E ∩ Iio s) ∪ (E ∩ Ioi s)) := by
    refine Measure.restrict_congr_set ?_
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : E \ (E ∩ Iio s ∪ E ∩ Ioi s) ⊆ {s} := by
        intro t ht
        rcases ht with ⟨hE_t, hnot⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact hnot (Or.inl ⟨hE_t, h1⟩)
        · exact hnot (Or.inr ⟨hE_t, h2⟩)
      exact measure_mono_null hsub (by simp)
    · have hemp : (E ∩ Iio s ∪ E ∩ Ioi s) \ E = ∅ := by
        ext t; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro h; exact fun hE_t => hE_t (h.elim And.left And.left)
      rw [hemp, measure_empty]
  rwa [hae_eq]

/-- `AEStronglyMeasurable` of `t ↦ S.causalKernel (s - t) (g t)` on any measurable set `E`. -/
theorem aestronglyMeasurable_causalKernel_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (s : ℝ) {E : Set ℝ} (hE : MeasurableSet E) {g : ℝ → AugSpace a}
    (hg : AEStronglyMeasurable g (volume.restrict E)) :
    AEStronglyMeasurable (fun t => S.causalKernel (s - t) (g t)) (volume.restrict E) := by
  have heq : (fun t => S.causalKernel (s - t) (g t)) =
      Set.indicator (Iio s) (fun t => S.splitKernel (s - t) (g t)) := by
    funext t
    by_cases ht : t < s
    · rw [Set.indicator_of_mem ht]
      simp only [FiveModeData.causalKernel, FiveModeData.splitKernel, sub_pos.mpr ht, ↓reduceIte]
    · rw [Set.indicator_of_notMem ht]
      have hnot : ¬ (0 < s - t) := by linarith
      simp only [FiveModeData.causalKernel, hnot, ↓reduceIte]
  rw [heq]
  exact (aestronglyMeasurable_splitKernel_of S s hE hg).indicator measurableSet_Iio

/-- Pointwise comparison `S.augYNorm C.M (S.causalKernel τ x) ≤ S.augYNorm C.M (S.splitKernel τ x)`
and `‖(S.causalKernel τ x).1‖ ≤ ‖(S.splitKernel τ x).1‖`. -/
lemma causalKernel_norm_le_splitKernel {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    (τ : ℝ) (x : AugSpace a) :
    S.augYNorm C.M (S.causalKernel τ x) ≤ S.augYNorm C.M (S.splitKernel τ x) ∧
    ‖(S.causalKernel τ x).1‖ ≤ ‖(S.splitKernel τ x).1‖ := by
  by_cases hpos : 0 < τ
  · simp only [FiveModeData.causalKernel, FiveModeData.splitKernel, hpos, ↓reduceIte]
    exact ⟨le_rfl, le_rfl⟩
  · simp only [FiveModeData.causalKernel, hpos, ↓reduceIte]
    have h0 : S.augYNorm C.M (0 : AugSpace a) = 0 := by
      unfold FiveModeData.augYNorm R10.y0C2Norm
      have hy0 : R10.y0Norm D.ha D.prof (refP ν β) C.M (0 : H2Space a) = 0 := by
        unfold R10.y0Norm R10.stripSup
        have hrep0 : ∀ x, ouRep D.ha (0 : HSpace a) x = 0 := fun x => by
          unfold ouRep hLim cRe cIm; simp [hSum, tendsto_const_nhds.limUnder_eq]
        have hss : sSup ((fun x => ‖(ouRep D.ha (0 : HSpace a) x, ouRep D.ha (0 : HSpace a) x)‖) '' R10.obsStrip (refP ν β) C.M) = 0 := by
          apply le_antisymm
          · refine Real.sSup_le ?_ le_rfl
            rintro _ ⟨x, _, rfl⟩
            dsimp only
            rw [hrep0 x, Prod.norm_def, norm_zero, max_self]
          · exact Real.sSup_nonneg fun r hr => by rcases hr with ⟨_, _, rfl⟩; exact norm_nonneg _
        change sSup ((fun x => ‖(ouRep D.ha (0 : HSpace a) x, ouRep D.ha (0 : HSpace a) x)‖) '' R10.obsStrip (refP ν β) C.M) +
            a ^ (-(1 / 4 : ℝ)) * ‖D.prof.SE.op (0 : HSpace a)‖ = 0
        rw [hss, map_zero, norm_zero, mul_zero, add_zero]
      simp [hy0]
    have hnn : 0 ≤ S.augYNorm C.M (S.splitKernel τ x) := by
      unfold FiveModeData.augYNorm R10.y0C2Norm
      have := R10.y0Norm_nonneg (ha := D.ha) (Pr := D.prof) (P := refP ν β) (M := C.M) (S.splitKernel τ x).1
      linarith only [this, norm_nonneg (S.splitKernel τ x).2, norm_nonneg ((refP ν β : ℂ) * S.ellCLM (S.splitKernel τ x).1)]
    exact ⟨by rw [h0]; exact hnn, by simp⟩

end Y0IntegralToolkit

/-! ### 2. General slow-path predicate `IsSlowPathOnPow` and chart speed / time-gap bridge -/

/-- General slow-path predicate matching Track EV `ThermoBlowup.Dyn.V.IsSlowPathOnPow` verbatim
(allowing arbitrary polynomial degree `k ≥ 0` in `|a'(t)| ≤ Cv * a(t)^k * P(t)^{-p}`). -/
def IsSlowPathOnPow (ν : ℝ) (ρ : ℕ) (k Cv CA : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop :=
  s₀ < s₁ ∧ ContinuousOn β (Icc s₀ s₁) ∧
  (∀ t ∈ Icc s₀ s₁, 1 < β t ∧ 0 < refA ν (β t) ∧ 0 < Afn (refA ν (β t))) ∧
  (∀ t ∈ Icc s₀ s₁, DifferentiableWithinAt ℝ (fun r => refA ν (β r)) (Icc s₀ s₁) t ∧
    |derivWithin (fun r => refA ν (β r)) (Icc s₀ s₁) t| ≤
      Cv * (refA ν (β t)) ^ k * (refP ν (β t)) ^ (-pExp ρ)) ∧
  ContDiffOn ℝ 1 Afn (Ici 1) ∧
  (∀ a ≥ 1, 0 < Afn a ∧ |derivWithin Afn (Ici 1) a / Afn a| ≤ CA)

lemma isSlowPathOn_iff_pow_two (ν : ℝ) (ρ : ℕ) (Cv CA : ℝ) (β Afn : ℝ → ℝ) (s₀ s₁ : ℝ) :
    IsSlowPathOn ν ρ Cv CA β Afn s₀ s₁ ↔ IsSlowPathOnPow ν ρ 2 Cv CA β Afn s₀ s₁ := by
  unfold IsSlowPathOn IsSlowPathOnPow
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- General-degree `trajsourcev6:theorem` using `IsSlowPathOnPow` (`k ≥ 0`). -/
def trajsourcev6_theorem_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (k Cv CA Mexp : ℝ) (m : ℕ) (N : PosPoly), 0 ≤ k → 0 < Cv → 0 ≤ CA → 0 ≤ Mexp →
    ∃ (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J' : ℝ), 0 < J' → ∃ (Nq NqJ : PosPoly),
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ),
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁ →
          (∀ (Gu Gv : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
                N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Icc s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              let intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
              let intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
              IntegrableOn intY E ∧ IntegrableOn intX E ∧
              (∫ t in E, intY t) ≤ Nq.eval as * Afn as / (Ps * as ^ q) ∧
              (∫ t in E, intX t) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, intY t + intX t) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q)) ∧
          (∀ (h : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry h) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              xNorm at' (h t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |h t x| ≤ N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Icc s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let Et := profEvalE ν (β t)
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (-(√(Et x) * h t x) : ℂ)),
                   R10.toLpOU as (fun x => (ν⁻¹ * √(Et x) * h t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              let intYX := fun t =>
                |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
              IntegrableOn intYX E ∧
              (∫ t in E, intYX t) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, intYX t) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q))

theorem trajsourcev6_theorem_statement''_imp' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) :
    trajsourcev6_theorem_statement'' PF ρ C → trajsourcev6_theorem_statement' PF ρ C := by
  intro h Cv CA Mexp m N hCv hCA hMexp
  obtain ⟨σ, βstar, hσ, hβ, hall⟩ := h 2 Cv CA Mexp m N (by norm_num) hCv hCA hMexp
  refine ⟨σ, βstar, hσ, hβ, fun q J' hJ' => ?_⟩
  obtain ⟨Nq, NqJ, hq⟩ := hall q J' hJ'
  exact ⟨Nq, NqJ, fun s₀ s₁ β Afn hβt hslow =>
    hq s₀ s₁ β Afn hβt ((isSlowPathOn_iff_pow_two ν ρ Cv CA β Afn s₀ s₁).mp hslow)⟩

/-- General-degree `trajsourcev6:difference` allowing arbitrary `k ≥ 0`. -/
def trajsourcev6_difference_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  ∀ (k Cv : ℝ) (M₀ N : PosPoly), 0 ≤ k → 0 < Cv →
    ∃ (K σ βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          s₀ < s₁ →
          ContinuousOn β (Icc s₀ s₁) →
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          (∀ t ∈ Icc s₀ s₁, DifferentiableWithinAt ℝ (fun r => refA ν (β r)) (Icc s₀ s₁) t ∧
            |derivWithin (fun r => refA ν (β r)) (Icc s₀ s₁) t| ≤
              Cv * (refA ν (β t)) ^ k * (refP ν (β t)) ^ (-pExp ρ)) →
          Measurable (Function.uncurry Wu) →
          Measurable (Function.uncurry Wv) →
          (∀ t ∈ Icc s₀ s₁,
            let at' := refA ν (β t)
            let Pt := refP ν (β t)
            let Et := profEvalE ν (β t)
            let Δt := deltaScale M₀ ρ at' (β t)
            let DWu := dilOp (Wu t)
            let DWv := dilOp (Wv t)
            stripSupFn Pt K (Wu t) (Wv t) + xNorm at' (fun x => √(Et x) * Wu t x) ≤
              N.eval at' * Δt ∧
            (∀ x ≥ 0, |Wu t x| + |Wv t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2) ∧
            prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => DWu x / (Pt * Δt))
              (fun x => DWv x / (Pt * Δt)) ≤ N.eval at' ∧
            (∀ x ≥ 0, |DWu x| + |DWv x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 4)) →
          ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
            let as := refA ν (β s)
            let Ps := refP ν (β s)
            let μs := refMu ν (β s)
            let Es := profEvalE ν (β s)
            let fs := profF ν (β s)
            let Δs := deltaScale M₀ ρ as (β s)
            let Ss := PF.five (β s) hβs
            let outOf := fun t =>
              let at' := refA ν (β t)
              let μt := refMu ν (β t)
              let Et := profEvalE ν (β t)
              let ft := profF ν (β t)
              let dU := fun x => (at' - as) * dilOp (Wu t) x + (μt - μs) * Wu t x -
                ((Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x)
              let dV := fun x => (at' - as) * dilOp (Wv t) x +
                ν⁻¹ * ((Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x)
              let src : H2Space as :=
                (R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ)))
              Ss.splitKernel (s - t) (src, 0)
            let intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
            let intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
            IntegrableOn intY (Icc s₀ s₁) ∧ IntegrableOn intX (Icc s₀ s₁) ∧
            (∫ t in Icc s₀ s₁, intY t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) ∧
            (∫ t in Icc s₀ s₁, intX t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ))

theorem trajsourcev6_difference_statement''_imp' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) :
    trajsourcev6_difference_statement'' PF ρ C → trajsourcev6_difference_statement' PF ρ C := by
  intro h Cv M₀ N hCv
  obtain ⟨K, σ, βstar, hK, hσ, hβ, hall⟩ := h 2 Cv M₀ N (by norm_num) hCv
  refine ⟨K, σ, βstar, hK, hσ, hβ, fun q => ?_⟩
  obtain ⟨Nq, hq⟩ := hall q
  refine ⟨Nq, fun s₀ s₁ β Wu Wv hlt hcont hβt hderiv => hq s₀ s₁ β Wu Wv hlt hcont hβt fun t ht => ?_⟩
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hderiv t ht

/-- Any `ChartPathCtx` forces `2 ≤ ρ` because `calWdot (y.β s₀) > 0` while `pExp ρ = 0` for `ρ ≤ 1`. -/
lemma chart_rho_ge_two_of_pathCtx {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (hctx : ChartPathCtx ν ρ y s₀ s₁) : 2 ≤ ρ := by
  by_contra hlt
  have hle1 : ρ ≤ 1 := by omega
  have hp0 : pExp ρ = 0 := by
    unfold pExp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl <;> norm_num
  have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
  have hden := hctx.denom_pos s₀ hs0
  rw [hp0, zero_mul] at hden
  exact not_lt_of_ge (calWdot_pos (hctx.β_gt_one s₀ hs0)).le hden

/-- Two-sided canonical asymptotics for `refMu ν β` (from `assembled_mu canonColdFamily`). -/
lemma refMu_asymp_canon {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ β ≥ β₀,
      let a := refA ν β
      let M := a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))
      (1 / 2) * M ≤ refMu ν β ∧ refMu ν β ≤ 2 * M := by
  obtain ⟨βM, hM⟩ := assembled_mu canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βC, hC⟩ := canon_cold_facts
  refine ⟨max (max βM βZ) (max βC 2),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun β hβ => ?_⟩
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hβM : βM ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβC : βC ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hCF := hC β hβC ν hν
  obtain ⟨hy_box, _⟩ := hZ β hβZ ν hν
  have hm := hM β hβM ν hν (mZero canonK canonK' β ν) hy_box
  have ha_ge : 50000 ≤ refA ν β := hCF.ha
  set a := refA ν β
  set M := a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))
  have hM_nn : 0 ≤ M := by
    have ha0 : 0 < a := by linarith only [ha_ge]
    have hν0 : 0 < ν := by linarith only [hν1]
    dsimp only [M]; positivity
  have h5a : 5 / a ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith only [ha_ge]) two_pos]; linarith only [ha_ge]
  have hm' : |refMu ν β - M| ≤ 5 / a * M := hm
  have h1 := abs_le.mp hm'
  have hmul : 5 / a * M ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right h5a hM_nn
  exact ⟨by linarith only [h1.1, hmul], by linarith only [h1.2, hmul, hM_nn]⟩

/-- Upper bound `PosPoly.eval a ≤ N.eval 1 * a ^ N.deg` for `a ≥ 1`. -/
lemma posPoly_eval_le_const_mul_pow (N : PosPoly) {a : ℝ} (ha : 1 ≤ a) :
    N.eval a ≤ N.eval 1 * a ^ N.deg := by
  unfold PosPoly.eval
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [one_pow, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (N.nonneg k)
  exact pow_le_pow_right₀ ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Scaling bound `N.eval (2 * a) ≤ 2 ^ N.deg * N.eval a` for `a ≥ 0`. -/
lemma posPoly_eval_two_mul_le (N : PosPoly) {a : ℝ} (ha : 0 ≤ a) :
    N.eval (2 * a) ≤ 2 ^ N.deg * N.eval a := by
  unfold PosPoly.eval
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (mul_nonneg (N.nonneg k) (pow_nonneg ha k))

/-- Monotonicity of `PosPoly.eval` on `[0, ∞)`. -/
lemma posPoly_eval_mono (N : PosPoly) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    N.eval a ≤ N.eval b := by
  unfold PosPoly.eval
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab k) (N.nonneg k)

/-- Auxiliary regime Dichotomy for `p * B * μ` vs `a`:
- if `pExp ρ > ν⁻¹`, then `2 a < p B μ` for all large `β` (forcing `speedE < 0`);
- if `pExp ρ ≤ ν⁻¹`, then `p B μ ≤ a` for all large `β` (even at the boundary `pExp ρ = ν⁻¹`!). -/
private lemma chart_pBmu_regime {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    {Kminus Kplus : ℝ} (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) :
    ∃ βreg : ℝ, 1 < βreg ∧ ∀ β ≥ βreg, ∀ K : ℝ, Kminus / 2 ≤ K → K ≤ Kplus →
      let a := refA ν β
      let B := chartB ρ β K
      let μ := refMu ν β
      (pExp ρ > ν⁻¹ → 2 * a < pExp ρ * B * μ) ∧
      (pExp ρ ≤ ν⁻¹ → pExp ρ * B * μ ≤ a) := by
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν_pos : 0 < ν := by linarith only [hν1]
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
  have hp_gt1 : 1 < pExp ρ := one_lt_pExp hρ_gt1
  have hp_pos : 0 < pExp ρ := lt_trans zero_lt_one hp_gt1
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  obtain ⟨βμ, _, hμ_asymp⟩ := refMu_asymp_canon hν1 hν2
  obtain ⟨βasm, hasm⟩ := asm_facts canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  rcases lt_or_ge ν⁻¹ (pExp ρ) with hgt | hle
  · -- Case `pExp ρ > ν⁻¹`: `p B μ / a → +∞`
    let c₀ : ℝ := pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ *
      (1 / 2 * √(2 / (π * ν)) * Real.exp (-(7 / (2 * ν))))
    have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
    have hlim : Tendsto (fun β => (PosPoly.linear 1 1 one_pos zero_le_one).eval (refA ν β) *
        Real.exp (-((pExp ρ - ν⁻¹) / 4 * refA ν β))) atTop (𝓝 0) :=
      posPoly_refA_mul_exp_neg_tendsto_zero (PosPoly.linear 1 1 one_pos zero_le_one)
        hν_mem (by linarith only [hgt])
    obtain ⟨β1, hβ1⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (by positivity : 0 < c₀ / 4)))
    refine ⟨max (max βcf βμ) (max β1 2),
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)),
      fun β hβ K hKlo hKhi => ⟨fun _ => ?_, fun hbad => absurd hgt (not_lt.mpr hbad)⟩⟩
    have hβcf : βcf ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    have hβμ : βμ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hβ1' : β1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hCF := hcf β hβcf ν hν_mem
    let a := refA ν β
    have ha_ge : 50000 ≤ a := hCF.ha
    have ha_pos : 0 < a := by linarith only [ha_ge]
    have hβ_pos : 0 < β := by linarith only [hCF.hβ]
    have hlog_ge : 10 ^ 6 ≤ Real.log β := hCF.hlogβ
    have hlog_pos : 0 < Real.log β := by linarith only [hlog_ge]
    have hK_pos : 0 < K := by linarith only [hKm, hKlo]
    have hB_lo : β ^ pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ ≤ chartB ρ β K := by
      unfold chartB
      rw [← Real.div_rpow hβ_pos.le (mul_pos hρ_pos hKp).le]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ_pos.le (mul_pos hρ_pos hK_pos) (mul_le_mul_of_nonneg_left hKhi hρ_pos.le))
        hp_pos.le
    have hμ_lo := (hμ_asymp β hβμ).1
    have haβ' : |a - 2 * Real.log β| ≤ Real.log (Real.log β) + 7 := hCF.haβ
    have halog' : a ≤ 3 * Real.log β := hCF.halog
    have ha_ub : a ≤ 2 * Real.log β + Real.log (Real.log β) + 7 := by
      linarith only [(abs_le.mp haβ').2]
    have hexp_lo : Real.exp (-(7 / (2 * ν))) * β ^ (-ν⁻¹) * (Real.log β) ^ (-(1 / (2 * ν))) ≤
        Real.exp (-(a / (2 * ν))) := by
      rw [Real.rpow_def_of_pos hβ_pos, Real.rpow_def_of_pos hlog_pos, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -(2 * Real.log β + Real.log (Real.log β) + 7) / (2 * ν) ≤ -(a / (2 * ν)) := by
        have hdiv := div_le_div_of_nonneg_right ha_ub (by linarith only [hν_pos] : (0 : ℝ) ≤ 2 * ν)
        rw [neg_div]; linarith only [hdiv]
      have hrew : -(7 / (2 * ν)) + Real.log β * -ν⁻¹ + Real.log (Real.log β) * -(1 / (2 * ν)) =
          -(2 * Real.log β + Real.log (Real.log β) + 7) / (2 * ν) := by field_simp [hν_pos.ne']; ring
      linarith only [h1, hrew]
    have hlog_pow : a⁻¹ ≤ (Real.log β) ^ (-(1 / (2 * ν))) := by
      have h1 : (Real.log β) ^ (1 / (2 * ν)) ≤ (Real.log β) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_ge])
          (by rw [div_le_one (by linarith only [hν_pos])]; linarith only [hν1])
      rw [Real.rpow_one] at h1
      rw [Real.rpow_neg hlog_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) (h1.trans hCF.hloga)
    have hβ1_val := hβ1 β hβ1'
    rw [PosPoly.eval_linear] at hβ1_val
    have ha_mul_exp : a * Real.exp (-((pExp ρ - ν⁻¹) / 4 * a)) < c₀ / 4 := by
      have hpos : 0 < Real.exp (-((pExp ρ - ν⁻¹) / 4 * a)) := Real.exp_pos _
      nlinarith only [hβ1_val, hpos]
    have hβ_rpow_ge : Real.exp ((pExp ρ - ν⁻¹) / 4 * a) ≤ β ^ (pExp ρ - ν⁻¹) := by
      rw [Real.rpow_def_of_pos hβ_pos]
      apply Real.exp_le_exp.mpr
      nlinarith only [halog', hgt, hlog_pos]
    have h4_lt : 4 * a / c₀ < β ^ (pExp ρ - ν⁻¹) := by
      have h1 : a * (Real.exp ((pExp ρ - ν⁻¹) / 4 * a))⁻¹ < c₀ / 4 := by
        simpa only [Real.exp_neg] using ha_mul_exp
      have h2 : 4 * a / c₀ < Real.exp ((pExp ρ - ν⁻¹) / 4 * a) := by
        rw [div_lt_iff₀ hc₀]
        have h3 := mul_lt_mul_of_pos_right h1 (Real.exp_pos ((pExp ρ - ν⁻¹) / 4 * a))
        have hrew3 : a * (Real.exp ((pExp ρ - ν⁻¹) / 4 * a))⁻¹ * Real.exp ((pExp ρ - ν⁻¹) / 4 * a) = a := by
          field_simp [(Real.exp_pos _).ne']
        rw [hrew3] at h3
        linarith only [h3]
      exact lt_of_lt_of_le h2 hβ_rpow_ge
    have hsq_split : √(2 * a / (π * ν)) = √a * √(2 / (π * ν)) := by
      rw [show 2 * a / (π * ν) = a * (2 / (π * ν)) by ring, Real.sqrt_mul ha_pos.le]
    have hsq_ge1 : 1 ≤ √a := by rw [Real.le_sqrt zero_le_one ha_pos.le]; linarith only [ha_ge]
    have hβ_comb : β ^ pExp ρ * β ^ (-ν⁻¹) = β ^ (pExp ρ - ν⁻¹) := by
      rw [← Real.rpow_add hβ_pos, sub_eq_add_neg]
    have hprod_lo : c₀ * a * (a⁻¹ * β ^ (pExp ρ - ν⁻¹)) ≤ pExp ρ * chartB ρ β K * refMu ν β := by
      have hstep1 : c₀ * a * (a⁻¹ * β ^ (pExp ρ - ν⁻¹)) ≤
          pExp ρ * (β ^ pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ) *
            (1 / 2 * (a * (√a * √(2 / (π * ν))) *
              (Real.exp (-(7 / (2 * ν))) * β ^ (-ν⁻¹) * (Real.log β) ^ (-(1 / (2 * ν)))))) := by
        have hmul1 : a⁻¹ ≤ √a * (Real.log β) ^ (-(1 / (2 * ν))) := by
          calc a⁻¹ = 1 * a⁻¹ := (one_mul _).symm
            _ ≤ √a * (Real.log β) ^ (-(1 / (2 * ν))) :=
                mul_le_mul hsq_ge1 hlog_pow (inv_nonneg.mpr ha_pos.le) (Real.sqrt_nonneg _)
        have heq_l : c₀ * a * (a⁻¹ * β ^ (pExp ρ - ν⁻¹)) =
            (pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ * (1 / 2 * √(2 / (π * ν)) * Real.exp (-(7 / (2 * ν)))) *
              a * (β ^ pExp ρ * β ^ (-ν⁻¹))) * a⁻¹ := by
          dsimp only [c₀]; rw [hβ_comb]; ring
        have heq_r : pExp ρ * (β ^ pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ) *
              (1 / 2 * (a * (√a * √(2 / (π * ν))) *
                (Real.exp (-(7 / (2 * ν))) * β ^ (-ν⁻¹) * (Real.log β) ^ (-(1 / (2 * ν)))))) =
            (pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ * (1 / 2 * √(2 / (π * ν)) * Real.exp (-(7 / (2 * ν)))) *
              a * (β ^ pExp ρ * β ^ (-ν⁻¹))) * (√a * (Real.log β) ^ (-(1 / (2 * ν)))) := by ring
        rw [heq_l, heq_r]
        exact mul_le_mul_of_nonneg_left hmul1 (by positivity)
      have hstep2 : 1 / 2 * (a * (√a * √(2 / (π * ν))) *
            (Real.exp (-(7 / (2 * ν))) * β ^ (-ν⁻¹) * (Real.log β) ^ (-(1 / (2 * ν))))) ≤ refMu ν β := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_lo (by positivity)) (by norm_num)).trans ?_
        rw [← hsq_split]; exact hμ_lo
      have hB_nn : 0 ≤ pExp ρ * chartB ρ β K := by
        unfold chartB; exact mul_nonneg hp_pos.le (Real.rpow_nonneg (div_nonneg hβ_pos.le (mul_pos hρ_pos hK_pos).le) _)
      exact hstep1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hB_lo hp_pos.le) hstep2 (by positivity) hB_nn)
    have hstrict : 2 * a < c₀ * a * (a⁻¹ * β ^ (pExp ρ - ν⁻¹)) := by
      have hmul_a : c₀ * a * (a⁻¹ * β ^ (pExp ρ - ν⁻¹)) = c₀ * β ^ (pExp ρ - ν⁻¹) := by
        field_simp [ha_pos.ne']
      rw [hmul_a]
      have h1 := (div_lt_iff₀ hc₀).mp h4_lt
      linarith only [h1, ha_pos]
    exact lt_of_lt_of_le hstrict hprod_lo
  · -- Case `pExp ρ ≤ ν⁻¹`: `p B μ ≤ C * a^{(3 - 1/ν)/2} ≤ a` for large `β` (since `ν < 1`)!
    have hα_pos : 0 < (ν⁻¹ - 1) / 2 := by
      have : 1 < ν⁻¹ := one_lt_inv₀ hν_pos |>.mpr hν2
      linarith only [this]
    let C₁ : ℝ := pExp ρ / ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ *
      (2 * √(2 / (π * ν)) * (8 : ℝ) ^ ν⁻¹)
    have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
    -- Choose `βreg` so that `a ^ ((ν⁻¹ - 1)/2) ≥ C₁` (since `a ≥ log β`)
    let A_thr : ℝ := (max C₁ 1) ^ (2 / (ν⁻¹ - 1)) + 1
    refine ⟨max (max (max βcf βμ) (max βasm βZ)) (max (Real.exp A_thr) 2),
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)),
      fun β hβ K hKlo hKhi => ⟨fun hbad => absurd hbad (not_lt.mpr hle), fun _ => ?_⟩⟩
    have hβcf : βcf ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ
    have hβμ : βμ ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ
    have hβasm : βasm ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ
    have hβZ : βZ ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ
    have hβA : Real.exp A_thr ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hCF := hcf β hβcf ν hν_mem
    obtain ⟨hy_box, hy_zero⟩ := hZ β hβZ ν hν_mem
    have hF := hasm β hβasm ν hν_mem (mZero canonK canonK' β ν) hy_box hy_zero
    let a := refA ν β
    have ha_ge : 50000 ≤ a := hCF.ha
    have ha_pos : 0 < a := by linarith only [ha_ge]
    have ha_ge1 : 1 ≤ a := by linarith only [ha_ge]
    have hβ_pos : 0 < β := by linarith only [hCF.hβ]
    have hβ_ge1 : 1 ≤ β := hCF.hβ.le
    have hK_pos : 0 < K := by linarith only [hKm, hKlo]
    -- `B ≤ β^p / (ρ (K_-/2))^p`
    have hB_hi : chartB ρ β K ≤ β ^ pExp ρ / ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ := by
      unfold chartB
      rw [← Real.div_rpow hβ_pos.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ_pos.le (by positivity) (mul_le_mul_of_nonneg_left hKlo hρ_pos.le))
        hp_pos.le
    -- `Pstar a ≥ β * a / 2` (from `hF.hPβ : |Pstar a - β * a| ≤ 4 * β`) and `Pstar a ≤ 4 * √a * exp(a/2)` (`Pstar_bounds`)
    have hP_lo : β * a / 2 ≤ Pstar a := by
      have hPβ' : |Pstar a - β * a| ≤ 4 * β := hF.hPβ
      have h1 := (abs_le.mp hPβ').1
      nlinarith only [h1, ha_ge, hβ_pos]
    have hP_hi : Pstar a ≤ 4 * √a * Real.exp (a / 2) := (Pstar_bounds ha_ge1).2
    have hexp_ge : β * √a / 8 ≤ Real.exp (a / 2) := by
      have hsq : √a * √a = a := Real.mul_self_sqrt ha_pos.le
      have hsq_pos : 0 < √a := Real.sqrt_pos.mpr ha_pos
      have h1 : β * (√a * √a) / 2 ≤ 4 * √a * Real.exp (a / 2) := by rw [hsq]; linarith only [hP_lo, hP_hi]
      nlinarith only [h1, hsq_pos]
    have hexp_neg_hi : Real.exp (-(a / (2 * ν))) ≤ (8 : ℝ) ^ ν⁻¹ * β ^ (-ν⁻¹) * a ^ (-(1 / (2 * ν))) := by
      have h1 : Real.exp (-(a / (2 * ν))) = (Real.exp (a / 2)) ^ (-ν⁻¹) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hν_pos.ne']
      rw [h1]
      have h2 : (Real.exp (a / 2)) ^ (-ν⁻¹) ≤ (β * √a / 8) ^ (-ν⁻¹) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hexp_ge (by linarith only [inv_pos.mpr hν_pos])
      refine h2.trans_eq ?_
      rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num), inv_div,
        Real.mul_rpow hβ_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul ha_pos.le, Real.rpow_neg hβ_pos.le, Real.rpow_neg ha_pos.le]
      have : (1 / 2 : ℝ) * ν⁻¹ = 1 / (2 * ν) := by ring
      rw [this]; ring
    have hμ_hi := (hμ_asymp β hβμ).2
    have hsq_split : √(2 * a / (π * ν)) = √a * √(2 / (π * ν)) := by
      rw [show 2 * a / (π * ν) = a * (2 / (π * ν)) by ring, Real.sqrt_mul ha_pos.le]
    have hβ_pow : β ^ pExp ρ * β ^ (-ν⁻¹) ≤ 1 := by
      rw [← Real.rpow_add hβ_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hβ_ge1 (by linarith only [hle])
    have ha_pow : √a * a ^ (-(1 / (2 * ν))) = a ^ (-((ν⁻¹ - 1) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha_pos]; congr 1; field_simp [hν_pos.ne']; ring
    have ha_big : A_thr ≤ a := by
      have h1 := Real.log_le_log (Real.exp_pos _) hβA
      rw [Real.log_exp] at h1
      exact h1.trans hCF.hloga
    have hC₁_le : C₁ * a ^ (-((ν⁻¹ - 1) / 2)) ≤ 1 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos ha_pos _)]
      have hmax : (max C₁ 1) ≤ a ^ ((ν⁻¹ - 1) / 2) := by
        have hle1 : (max C₁ 1) ^ (2 / (ν⁻¹ - 1)) ≤ a := by dsimp only [A_thr] at ha_big; linarith only [ha_big]
        have h2 := Real.rpow_le_rpow (by positivity) hle1 hα_pos.le
        rw [← Real.rpow_mul (le_trans zero_le_one (le_max_right C₁ 1))] at h2
        have hmul : (2 / (ν⁻¹ - 1)) * ((ν⁻¹ - 1) / 2) = 1 := by
          have : ν⁻¹ - 1 ≠ 0 := by linarith only [hα_pos]
          field_simp [this]
        rw [hmul, Real.rpow_one] at h2
        exact h2
      exact (le_max_left C₁ 1).trans hmax
    have hmain_hi : pExp ρ * chartB ρ β K * refMu ν β ≤ (C₁ * a ^ (-((ν⁻¹ - 1) / 2))) * a := by
      calc pExp ρ * chartB ρ β K * refMu ν β
          ≤ pExp ρ * (β ^ pExp ρ / ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ) *
              (2 * (a * (√a * √(2 / (π * ν))) * ((8 : ℝ) ^ ν⁻¹ * β ^ (-ν⁻¹) * a ^ (-(1 / (2 * ν)))))) := by
            have hμ_pos : 0 < refMu ν β := hCF.hmu
            refine mul_le_mul (mul_le_mul_of_nonneg_left hB_hi hp_pos.le) ?_ hμ_pos.le (by positivity)
            refine hμ_hi.trans ?_
            rw [hsq_split]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_neg_hi (by positivity)) (by norm_num)
        _ = C₁ * (β ^ pExp ρ * β ^ (-ν⁻¹)) * (√a * a ^ (-(1 / (2 * ν)))) * a := by dsimp only [C₁]; ring
        _ ≤ C₁ * 1 * a ^ (-((ν⁻¹ - 1) / 2)) * a := by
            rw [ha_pow]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hβ_pow hC₁.le) (Real.rpow_nonneg ha_pos.le _)) ha_pos.le
        _ = (C₁ * a ^ (-((ν⁻¹ - 1) / 2))) * a := by ring
    nlinarith only [hmain_hi, hC₁_le, ha_pos]

set_option maxHeartbeats 1200000 in
/-- **Chart speed, automatic regime elimination (`2 ≤ ρ ∧ pExp ρ ≤ ν⁻¹`), and nearby/far comparisons**:
under `ChartPathCtx` + `ChartGaugeH1'` on `[s₀, S]` with sufficiently large `β₀`:
1. `2 ≤ ρ` and `pExp ρ ≤ ν⁻¹` hold automatically;
2. `a / (2 p B) ≤ speedE ≤ 6 a / (p B)` and slow-path derivative bound on `a(β(s))` at every `s ∈ Icc s₀ S`;
3. `y.β` and `refA ν ∘ y.β` are monotone nondecreasing on `Icc s₀ S`;
4. for `|a_t - a_s| ≤ 1`: `P_s / P_t`, `e_t / e_s`, `Δ_t / Δ_s` are bounded by `Cnear`, and
   `|log (y.β t) - log (y.β s)| ≤ Cnear * e_s * |t - s|`;
5. for `|a_t - a_s| > 1`: `|s - t| ≥ (refP ν (y.β s)) ^ pExp ρ / (Cv * (refA ν (y.β s)) ^ (Ng.deg + 2))`. -/
theorem chart_speed_two_sided_of_gauge {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Kminus Kplus : ℝ} (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng : PosPoly) :
    ∃ (Cnear Cv βstar : ℝ), 1 ≤ Cnear ∧ 0 < Cv ∧ 1 < βstar ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ),
        ChartPathCtx ν ρ y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ S →
        2 ≤ ρ ∧ pExp ρ ≤ ν⁻¹ ∧
        (∀ s ∈ Icc s₀ S, βstar ≤ y.β s) ∧
        (∀ s ∈ Icc s₀ S,
          let ys := y.state s
          let a := ys.a ν
          let B := ys.B ρ
          let p := pExp ρ
          a / (2 * p * B) ≤ ys.speedE ν ρ ∧ ys.speedE ν ρ ≤ 6 * a / (p * B) ∧
          DifferentiableWithinAt ℝ (fun r => refA ν (y.β r)) (Icc s₀ S) s ∧
          |derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) s| ≤
            Cv * a ^ (Ng.deg + 2) * (refP ν (y.β s)) ^ (-p)) ∧
        (∀ s ∈ Icc s₀ S, ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - refA ν (y.β s)| ≤ 1 →
          let as := refA ν (y.β s)
          let at' := refA ν (y.β t)
          let Ps := refP ν (y.β s)
          let Pt := refP ν (y.β t)
          let es := (y.state s).speedE ν ρ
          let et := (y.state t).speedE ν ρ
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Δt := deltaScale M₀ ρ at' (y.β t)
          Cnear⁻¹ ≤ Ps / Pt ∧ Ps / Pt ≤ Cnear ∧
          et ≤ Cnear * es ∧
          Δt ≤ Cnear * Δs ∧
          |Real.log (y.β t) - Real.log (y.β s)| ≤ Cnear * es * |t - s|) ∧
        (∀ s ∈ Icc s₀ S, ∀ t ∈ Icc s₀ S, 1 < |refA ν (y.β t) - refA ν (y.β s)| →
          (refP ν (y.β s)) ^ pExp ρ / (Cv * (refA ν (y.β s)) ^ (Ng.deg + 2)) ≤ |s - t|) := by
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  by_cases hρ : 2 ≤ ρ
  · have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
    have hρ_gt1 : (1 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 1 < ρ)
    have hp_gt1 : 1 < pExp ρ := one_lt_pExp hρ_gt1
    have hp_pos : 0 < pExp ρ := lt_trans zero_lt_one hp_gt1
    have hp_le2 : pExp ρ ≤ 2 := by
      unfold pExp
      rw [div_le_iff₀ (by linarith only [hρ_gt1])]
      have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
      linarith only [this]
    obtain ⟨βcf, hcf⟩ := canon_cold_facts
    obtain ⟨βreg, hβreg_gt1, hreg⟩ := chart_pBmu_regime hν1 hν2 hρ hKm hKmp
    -- Threshold for `Ng * Δ ≤ 1/4`
    have hΔ_lim : Tendsto (fun β => Ng.eval (refA ν β) * deltaScale M₀ ρ (refA ν β) β) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β => (Ng.mul M₀).eval (refA ν β) * Real.exp (-((pExp ρ - 1) / 3 * refA ν β)))
          atTop (𝓝 0) :=
        posPoly_refA_mul_exp_neg_tendsto_zero (Ng.mul M₀) hν_mem (by linarith only [hp_gt1])
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop (max βcf 2)] with β hβ
        have hCF := hcf β (le_trans (le_max_left _ _) hβ) ν hν_mem
        have ha_ge : 50000 ≤ refA ν β := hCF.ha
        have ha_nn : 0 ≤ refA ν β := by linarith only [ha_ge]
        unfold deltaScale
        exact mul_nonneg (Ng.eval_nonneg ha_nn)
          (mul_nonneg (M₀.eval_nonneg ha_nn) (Real.rpow_nonneg (by linarith only [hCF.hβ]) _))
      · filter_upwards [eventually_ge_atTop (max βcf 2)] with β hβ
        have hCF := hcf β (le_trans (le_max_left _ _) hβ) ν hν_mem
        have ha_ge : 50000 ≤ refA ν β := hCF.ha
        have ha_nn : 0 ≤ refA ν β := by linarith only [ha_ge]
        have hβ_pos : 0 < β := by linarith only [hCF.hβ]
        have hrp : β ^ (1 - pExp ρ) ≤ Real.exp (-((pExp ρ - 1) / 3 * refA ν β)) := by
          rw [Real.rpow_def_of_pos hβ_pos]
          apply Real.exp_le_exp.mpr
          have hlog : Real.log β ≤ refA ν β := hCF.hloga
          have halog : refA ν β ≤ 3 * Real.log β := hCF.halog
          nlinarith only [halog, hp_gt1]
        unfold deltaScale
        rw [PosPoly.eval_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrp (M₀.eval_nonneg ha_nn)) (Ng.eval_nonneg ha_nn)
    obtain ⟨βΔ, hβΔ⟩ := eventually_atTop.mp (hΔ_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    -- Explicit constants `Cnear`, `Cv_raw`, and `Cv`
    let Cnear : ℝ := max (300 * (2 * Kplus / Kminus) ^ pExp ρ * 2 ^ M₀.deg) 100
    have hCnear_ge1 : 1 ≤ Cnear := le_trans (by norm_num) (le_max_right _ _)
    let Cv_raw : ℝ := 100 * Ng.eval 1
    have hNg1_pos : 0 < Ng.eval 1 := Ng.eval_pos (by norm_num)
    let Cv : ℝ := max (Cv_raw * 2 ^ (Ng.deg + 2) * Cnear ^ 2) 1
    have hCv_pos : 0 < Cv := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hCv_raw_le : Cv_raw ≤ Cv := by
      have h1 : (1 : ℝ) ≤ 2 ^ (Ng.deg + 2) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ Cnear ^ 2 := by nlinarith only [hCnear_ge1]
      have hraw_nn : 0 ≤ Cv_raw := by dsimp only [Cv_raw]; positivity
      have h3 : Cv_raw ≤ Cv_raw * 2 ^ (Ng.deg + 2) * Cnear ^ 2 := by
        calc Cv_raw = Cv_raw * 1 * 1 := by ring
          _ ≤ Cv_raw * 2 ^ (Ng.deg + 2) * Cnear ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hraw_nn) h2 zero_le_one (mul_nonneg hraw_nn (by positivity))
      exact h3.trans (le_max_left _ _)
    let βB : ℝ := max 2 ((ρ : ℝ) * Kplus * (6 / pExp ρ))
    let βstar : ℝ := max (max βcf βreg) (max (max βΔ βB) (Real.exp 100))
    have hβstar_gt1 : 1 < βstar :=
      lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)])
        (le_trans (le_max_right _ _) (le_max_right _ _))
    refine ⟨Cnear, Cv, βstar, hCnear_ge1, hCv_pos, hβstar_gt1, fun y s₀ S hctx hβ₀ hH1 => ?_⟩
    -- Monotonicity of `y.β` on `Icc s₀ S`: `y.β s₀ ≤ y.β s`
    have hcont_β : ContinuousOn y.β (Icc s₀ S) := fun s hs => (hctx.deriv_β s hs).continuousWithinAt
    have hβ_mono : MonotoneOn y.β (Icc s₀ S) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ S) hcont_β
        (fun s hs => by
          rw [interior_Icc] at hs
          exact ((hctx.deriv_β s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      rw [interior_Icc] at hs
      have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
      have hd := (hctx.deriv_β s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      rw [hd.deriv]; unfold ChartState.phiBeta; dsimp only [ChartTraj.state]
      have hβ1_gt := hctx.β_gt_one s hs_cc
      exact mul_nonneg (by linarith only [hβ1_gt]) (hH1 s hs_cc).2.2.1
    have hβ_ge : ∀ s ∈ Icc s₀ S, βstar ≤ y.β s := fun s hs =>
      hβ₀.trans (hβ_mono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ hs hs.1)
    -- Helpers to unpack `βcf`, `βreg`, `βΔ`, `βB`
    have hCF_at : ∀ s ∈ Icc s₀ S, ColdFacts canonK canonK' ν 7 (y.β s) := fun s hs =>
      hcf (y.β s) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ_ge s hs)) ν hν_mem
    have hreg_at : ∀ s ∈ Icc s₀ S,
        (pExp ρ > ν⁻¹ → 2 * (y.state s).a ν < pExp ρ * (y.state s).B ρ * (y.state s).mu ν) ∧
        (pExp ρ ≤ ν⁻¹ → pExp ρ * (y.state s).B ρ * (y.state s).mu ν ≤ (y.state s).a ν) := fun s hs =>
      hreg (y.β s) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβ_ge s hs))
        (y.K s) (hH1 s hs).1 (hH1 s hs).2.1
    -- `A ∈ [1/2, 3/2]` and `calWdot ≤ 3 ≤ p B / 2` on `Icc s₀ S`
    have hA_and_B : ∀ s ∈ Icc s₀ S,
        1 / 2 ≤ (y.state s).A ∧ (y.state s).A ≤ 3 / 2 ∧
        calWdot (y.β s) ≤ pExp ρ * (y.state s).B ρ / 2 ∧
        0 < pExp ρ * (y.state s).B ρ - calWdot (y.β s) := by
      intro s hs
      have hβΔ' : βΔ ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβ_ge s hs)
      have hβB' : βB ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hβ_ge s hs)
      have hΔ_sm := (hβΔ (y.β s) hβΔ').le
      have hb_le : |(y.state s).b| ≤ 1 / 4 := by
        have h1 := (hH1 s hs).2.2.2.2
        have : |(y.state s).b| ≤ Ng.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
          linarith only [h1, abs_nonneg (y.h s), abs_nonneg (y.cVelWithin ν s₀ S s)]
        exact this.trans hΔ_sm
      have hA_lo : 1 / 2 ≤ (y.state s).A := by
        have h1 := (abs_le.mp hb_le).1
        unfold ChartState.b at h1; unfold ChartState.A; linarith only [h1]
      have hA_hi : (y.state s).A ≤ 3 / 2 := by
        have h2 := (abs_le.mp hb_le).2
        unfold ChartState.b at h2; unfold ChartState.A; linarith only [h2]
      have hCF := hCF_at s hs
      have hWdot : calWdot (y.β s) ≤ 3 := by
        unfold calWdot
        have h1 : 2 / Real.log (y.β s) ≤ 1 := by
          rw [div_le_one (by linarith only [hCF.hlogβ])]; linarith only [hCF.hlogβ]
        linarith only [h1]
      have hB_ge : 6 / pExp ρ ≤ (y.state s).B ρ := by
        unfold ChartState.B chartB; dsimp only [ChartTraj.state]
        have hK_pos : 0 < y.K s := hctx.K_pos s hs
        have h1 : 6 / pExp ρ ≤ y.β s / ((ρ : ℝ) * y.K s) := by
          have hβB2 : (ρ : ℝ) * Kplus * (6 / pExp ρ) ≤ y.β s := le_trans (le_max_right _ _) hβB'
          rw [le_div_iff₀ (mul_pos hρ_pos hK_pos)]
          have hKp_le : (ρ : ℝ) * y.K s ≤ (ρ : ℝ) * Kplus := mul_le_mul_of_nonneg_left (hH1 s hs).2.1 hρ_pos.le
          have h6p : 0 < 6 / pExp ρ := by positivity
          nlinarith only [hβB2, hKp_le, h6p]
        have hge1 : 1 ≤ 6 / pExp ρ := by rw [one_le_div hp_pos]; linarith only [hp_le2]
        calc 6 / pExp ρ = (6 / pExp ρ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (6 / pExp ρ) ^ pExp ρ := Real.rpow_le_rpow_of_exponent_le hge1 hp_gt1.le
          _ ≤ (y.β s / ((ρ : ℝ) * y.K s)) ^ pExp ρ := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
      have hpB_ge6 : 6 ≤ pExp ρ * (y.state s).B ρ := by
        have hmul := mul_le_mul_of_nonneg_left hB_ge hp_pos.le
        have heq : pExp ρ * (6 / pExp ρ) = 6 := by field_simp [hp_pos.ne']
        linarith only [hmul, heq]
      exact ⟨hA_lo, hA_hi, by linarith only [hWdot, hpB_ge6], by linarith only [hWdot, hpB_ge6]⟩
    -- Automatic regime elimination: `pExp ρ ≤ ν⁻¹`!
    have hp_le_invν : pExp ρ ≤ ν⁻¹ := by
      by_contra hbad
      push Not at hbad
      have hs0 : s₀ ∈ Icc s₀ S := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
      have hgt := (hreg_at s₀ hs0).1 hbad
      obtain ⟨hA_lo, _, _, hden_pos⟩ := hA_and_B s₀ hs0
      have he_neg : (y.state s₀).speedE ν ρ < 0 := by
        unfold ChartState.speedE chartSpeed
        exact div_neg_of_neg_of_pos (by nlinarith only [hA_lo, hgt]) hden_pos
      exact not_lt_of_ge (hH1 s₀ hs0).2.2.1 he_neg
    -- Speed two-sided bounds and raw slow-path derivative bound on `a(β(s))` (with `Cv_raw`)
    have hspeed_and_da_raw : ∀ s ∈ Icc s₀ S,
        let ys := y.state s
        let a := ys.a ν
        let B := ys.B ρ
        let p := pExp ρ
        a / (2 * p * B) ≤ ys.speedE ν ρ ∧ ys.speedE ν ρ ≤ 6 * a / (p * B) ∧
        HasDerivWithinAt (fun r => refA ν (y.β r)) (derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) s) (Icc s₀ S) s ∧
        |derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) s| ≤
          Cv_raw * a ^ (Ng.deg + 2) * (refP ν (y.β s)) ^ (-p) := by
      intro s hs
      have hCF := hCF_at s hs
      obtain ⟨hA_lo, hA_hi, hWdot_le, hden_pos⟩ := hA_and_B s hs
      have hpBμ : pExp ρ * (y.state s).B ρ * (y.state s).mu ν ≤ (y.state s).a ν :=
        (hreg_at s hs).2 hp_le_invν
      have ha_eq : (y.state s).a ν = refA ν (y.β s) := rfl
      have hmu_eq : (y.state s).mu ν = refMu ν (y.β s) := rfl
      have ha_ge : 50000 ≤ (y.state s).a ν := hCF.ha
      have ha_pos : 0 < (y.state s).a ν := by linarith only [ha_ge]
      have ha_ge1 : 1 ≤ (y.state s).a ν := by linarith only [ha_ge]
      have hB_pos : 0 < (y.state s).B ρ := by
        unfold ChartState.B chartB; dsimp only [ChartTraj.state]
        exact Real.rpow_pos_of_pos (div_pos (by linarith only [hCF.hβ]) (mul_pos hρ_pos (hctx.K_pos s hs))) _
      have hpB_pos : 0 < pExp ρ * (y.state s).B ρ := mul_pos hp_pos hB_pos
      have he_lo : (y.state s).a ν / (2 * pExp ρ * (y.state s).B ρ) ≤ (y.state s).speedE ν ρ := by
        unfold ChartState.speedE chartSpeed
        change (y.state s).a ν / (2 * pExp ρ * (y.state s).B ρ) ≤
          (y.state s).A * (2 * (y.state s).a ν - pExp ρ * (y.state s).B ρ * (y.state s).mu ν) /
            (pExp ρ * (y.state s).B ρ - calWdot (y.β s))
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        have hden_le : pExp ρ * (y.state s).B ρ - calWdot (y.β s) ≤ pExp ρ * (y.state s).B ρ := by
          linarith only [calWdot_pos (hctx.β_gt_one s hs)]
        have hnum_ge : (1 / 2) * (y.state s).a ν ≤
            (y.state s).A * (2 * (y.state s).a ν - pExp ρ * (y.state s).B ρ * (y.state s).mu ν) := by
          nlinarith only [hA_lo, hpBμ, ha_pos]
        nlinarith only [hden_le, hnum_ge, ha_pos, hpB_pos]
      have he_hi : (y.state s).speedE ν ρ ≤ 6 * (y.state s).a ν / (pExp ρ * (y.state s).B ρ) := by
        unfold ChartState.speedE chartSpeed
        change (y.state s).A * (2 * (y.state s).a ν - pExp ρ * (y.state s).B ρ * (y.state s).mu ν) /
            (pExp ρ * (y.state s).B ρ - calWdot (y.β s)) ≤
          6 * (y.state s).a ν / (pExp ρ * (y.state s).B ρ)
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        have hnum_le : (y.state s).A * (2 * (y.state s).a ν - pExp ρ * (y.state s).B ρ * (y.state s).mu ν) ≤
            3 * (y.state s).a ν := by
          have hmu_nn : 0 ≤ (y.state s).mu ν := hCF.hmu.le
          have : 0 ≤ pExp ρ * (y.state s).B ρ * (y.state s).mu ν := mul_nonneg (mul_nonneg hp_pos.le hB_pos.le) hmu_nn
          nlinarith only [hA_lo, hA_hi, this, ha_pos]
        have hden_ge : pExp ρ * (y.state s).B ρ / 2 ≤ pExp ρ * (y.state s).B ρ - calWdot (y.β s) := by
          linarith only [hWdot_le]
        nlinarith only [hnum_le, hden_ge, ha_pos, hpB_pos]
      obtain ⟨a', ha'_d, ha'_lo, ha'_hi⟩ := hCF.hda
      have hcomp : HasDerivWithinAt (fun r => refA ν (y.β r)) (a' * (y.state s).phiBeta ν ρ) (Icc s₀ S) s :=
        ha'_d.comp_hasDerivWithinAt s (hctx.deriv_β s hs)
      have hderiv_eq : derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) s = a' * (y.state s).phiBeta ν ρ :=
        hcomp.derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁ s hs)
      have hda_bd : |derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) s| ≤
          Cv_raw * (y.state s).a ν ^ (Ng.deg + 2) * (refP ν (y.β s)) ^ (-pExp ρ) := by
        rw [hderiv_eq]
        unfold ChartState.phiBeta
        change |a' * (y.β s * (y.state s).speedE ν ρ)| ≤ _
        have hrew : a' * (y.β s * (y.state s).speedE ν ρ) = (y.β s * a') * (y.state s).speedE ν ρ := by ring
        rw [hrew, abs_mul, abs_of_pos (by linarith only [ha'_lo] : 0 < y.β s * a'),
          abs_of_nonneg (hH1 s hs).2.2.1]
        have hβ_pos : 0 < y.β s := by linarith only [hCF.hβ]
        have hPb_ge : (10 : ℝ) ^ 8 ≤ refP ν (y.β s) := hCF.hPb
        have hP_pos : 0 < refP ν (y.β s) := by linarith only [hPb_ge]
        have hβ_rpow : (y.β s) ^ (-pExp ρ) ≤ 4 * (y.state s).a ν ^ 2 * (refP ν (y.β s)) ^ (-pExp ρ) := by
          have hP_le : refP ν (y.β s) ≤ 2 * y.β s * (y.state s).a ν := hCF.hPβa
          have h1 : (refP ν (y.β s) / y.β s) ^ pExp ρ ≤ (2 * (y.state s).a ν) ^ 2 := by
            have hdiv : refP ν (y.β s) / y.β s ≤ 2 * (y.state s).a ν := by
              rw [div_le_iff₀ hβ_pos]; linarith only [hP_le]
            have hge1 : 1 ≤ 2 * (y.state s).a ν := by linarith only [ha_ge1]
            calc (refP ν (y.β s) / y.β s) ^ pExp ρ
                ≤ (2 * (y.state s).a ν) ^ pExp ρ := Real.rpow_le_rpow (by positivity) hdiv hp_pos.le
              _ ≤ (2 * (y.state s).a ν) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hp_le2
              _ = (2 * (y.state s).a ν) ^ 2 := by norm_cast
          have hrew2 : (y.β s) ^ (-pExp ρ) = (refP ν (y.β s) / y.β s) ^ pExp ρ * (refP ν (y.β s)) ^ (-pExp ρ) := by
            rw [Real.div_rpow hP_pos.le hβ_pos.le, Real.rpow_neg hβ_pos.le, Real.rpow_neg hP_pos.le]
            field_simp [(Real.rpow_pos_of_pos hP_pos _).ne', (Real.rpow_pos_of_pos hβ_pos _).ne']
          rw [hrew2]
          calc (refP ν (y.β s) / y.β s) ^ pExp ρ * (refP ν (y.β s)) ^ (-pExp ρ)
              ≤ (2 * (y.state s).a ν) ^ 2 * (refP ν (y.β s)) ^ (-pExp ρ) :=
                mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP_pos.le _)
            _ = 4 * (y.state s).a ν ^ 2 * (refP ν (y.β s)) ^ (-pExp ρ) := by ring
        have hNg_bd : Ng.eval ((y.state s).a ν) ≤ Ng.eval 1 * (y.state s).a ν ^ Ng.deg :=
          posPoly_eval_le_const_mul_pow Ng ha_ge1
        have he_Ng : (y.state s).speedE ν ρ ≤ Ng.eval ((y.state s).a ν) * (y.β s) ^ (-pExp ρ) :=
          (hH1 s hs).2.2.2.1
        calc (y.β s * a') * (y.state s).speedE ν ρ
            ≤ (11 / 5) * (Ng.eval 1 * (y.state s).a ν ^ Ng.deg *
                (4 * (y.state s).a ν ^ 2 * (refP ν (y.β s)) ^ (-pExp ρ))) := by
              refine mul_le_mul ha'_hi ?_ (hH1 s hs).2.2.1 (by norm_num)
              exact he_Ng.trans (mul_le_mul hNg_bd hβ_rpow (Real.rpow_nonneg hβ_pos.le _) (by positivity))
          _ = (44 / 5 * Ng.eval 1) * (y.state s).a ν ^ (Ng.deg + 2) * (refP ν (y.β s)) ^ (-pExp ρ) := by
              rw [pow_add]; ring
          _ ≤ Cv_raw * (y.state s).a ν ^ (Ng.deg + 2) * (refP ν (y.β s)) ^ (-pExp ρ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
                (Real.rpow_nonneg hP_pos.le _)
              dsimp only [Cv_raw]; linarith only [hNg1_pos]
      exact ⟨he_lo, he_hi, hderiv_eq ▸ hcomp, hda_bd⟩
    have hspeed_and_da : ∀ s ∈ Icc s₀ S,
        let ys := y.state s
        let a := ys.a ν
        let B := ys.B ρ
        let p := pExp ρ
        a / (2 * p * B) ≤ ys.speedE ν ρ ∧ ys.speedE ν ρ ≤ 6 * a / (p * B) ∧
        DifferentiableWithinAt ℝ (fun r => refA ν (y.β r)) (Icc s₀ S) s ∧
        |derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) s| ≤
          Cv * a ^ (Ng.deg + 2) * (refP ν (y.β s)) ^ (-p) := fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hspeed_and_da_raw s hs
      have hCF := hCF_at s hs
      have ha_ge : 50000 ≤ (y.state s).a ν := hCF.ha
      have hPb_ge : (10 : ℝ) ^ 8 ≤ refP ν (y.β s) := hCF.hPb
      have ha_nn : 0 ≤ (y.state s).a ν := by linarith only [ha_ge]
      have hP_nn : 0 ≤ refP ν (y.β s) := by linarith only [hPb_ge]
      refine ⟨h1, h2, h3.differentiableWithinAt, h4.trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCv_raw_le (pow_nonneg ha_nn _))
        (Real.rpow_nonneg hP_nn _)
    -- Monotonicity of `refA ν ∘ y.β` on `Icc s₀ S` (since `a' > 0` and `e ≥ 0`)
    have ha_cont : ContinuousOn (fun r => refA ν (y.β r)) (Icc s₀ S) :=
      fun r hr => (hspeed_and_da r hr).2.2.1.continuousWithinAt
    have ha_mono : MonotoneOn (fun r => refA ν (y.β r)) (Icc s₀ S) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ S) ha_cont
        (fun r hr => by
          rw [interior_Icc] at hr
          exact (hspeed_and_da r (Ioo_subset_Icc_self hr)).2.2.1.mono (by rw [interior_Icc]; exact Ioo_subset_Icc_self))
        fun r hr => ?_
      rw [interior_Icc] at hr
      have hr_cc : r ∈ Icc s₀ S := Ioo_subset_Icc_self hr
      have hCF := hCF_at r hr_cc
      obtain ⟨a', ha'_d, ha'_lo, _⟩ := hCF.hda
      have hcomp : HasDerivAt (fun r => refA ν (y.β r)) (a' * (y.state r).phiBeta ν ρ) r :=
        (ha'_d.comp_hasDerivWithinAt r (hctx.deriv_β r hr_cc)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      rw [hcomp.deriv]; unfold ChartState.phiBeta
      change 0 ≤ a' * (y.β r * (y.state r).speedE ν ρ)
      have hrew : a' * (y.β r * (y.state r).speedE ν ρ) = (y.β r * a') * (y.state r).speedE ν ρ := by ring
      rw [hrew]; exact mul_nonneg (by linarith only [ha'_lo]) (hH1 r hr_cc).2.2.1
    -- Pointwise nearby comparability on `|a_t - a_s| ≤ 1` (factored for reuse inside MVT)
    have hnear_pt : ∀ s ∈ Icc s₀ S, ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - refA ν (y.β s)| ≤ 1 →
        Cnear⁻¹ ≤ refP ν (y.β s) / refP ν (y.β t) ∧
        refP ν (y.β s) / refP ν (y.β t) ≤ Cnear ∧
        (y.state t).speedE ν ρ ≤ Cnear * (y.state s).speedE ν ρ ∧
        deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ Cnear * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
      intro s hs t ht hda1
      have hCFs := hCF_at s hs
      have hCFt := hCF_at t ht
      let as := refA ν (y.β s); let at' := refA ν (y.β t)
      let Ps := refP ν (y.β s); let Pt := refP ν (y.β t)
      have has_ge : 50000 ≤ as := hCFs.ha
      have hat_ge : 50000 ≤ at' := hCFt.ha
      have has_pos : 0 < as := by linarith only [has_ge]
      have hat_pos : 0 < at' := by linarith only [hat_ge]
      have hPs_ge : (10 : ℝ) ^ 8 ≤ Ps := hCFs.hPb
      have hPt_ge : (10 : ℝ) ^ 8 ≤ Pt := hCFt.hPb
      have hPs_pos : 0 < Ps := by linarith only [hPs_ge]
      have hPt_pos : 0 < Pt := by linarith only [hPt_ge]
      have hβs_pos : 0 < y.β s := by linarith only [hCFs.hβ]
      have hβt_pos : 0 < y.β t := by linarith only [hCFt.hβ]
      have ha_ratio1 : as / 2 ≤ at' := by linarith only [(abs_le.mp hda1).1, has_ge]
      have ha_ratio2 : at' ≤ 2 * as := by linarith only [(abs_le.mp hda1).2, has_ge]
      have hPstar_s := Pstar_bounds (by linarith only [has_ge] : 1 ≤ as)
      have hPstar_t := Pstar_bounds (by linarith only [hat_ge] : 1 ≤ at')
      have he1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hP_hi : Ps / Pt ≤ 16 := by
        rw [div_le_iff₀ hPt_pos]
        have h1 : Ps ≤ 4 * √as * Real.exp (as / 2) := hPstar_s.2
        have h2 : √at' * Real.exp (at' / 2) ≤ Pt := hPstar_t.1
        have hsq : √as ≤ 2 * √at' := by
          have : as ≤ 4 * at' := by linarith only [ha_ratio1, has_pos]
          calc √as ≤ √(4 * at') := Real.sqrt_le_sqrt this
            _ = 2 * √at' := by rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hexp : Real.exp (as / 2) ≤ 2 * Real.exp (at' / 2) := by
          have : Real.exp (as / 2) = Real.exp ((as - at') / 2) * Real.exp (at' / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hda1).1])).trans he1
        have h3 : 4 * √as * Real.exp (as / 2) ≤ 16 * (√at' * Real.exp (at' / 2)) := by
          have := mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
          linarith only [this]
        linarith only [h1, h2, h3]
      have hP_lo : (16 : ℝ)⁻¹ ≤ Ps / Pt := by
        have hswap : Pt / Ps ≤ 16 := by
          rw [div_le_iff₀ hPs_pos]
          have h1 : Pt ≤ 4 * √at' * Real.exp (at' / 2) := hPstar_t.2
          have h2 : √as * Real.exp (as / 2) ≤ Ps := hPstar_s.1
          have hsq : √at' ≤ 2 * √as := by
            have : at' ≤ 4 * as := by linarith only [ha_ratio2, has_pos]
            calc √at' ≤ √(4 * as) := Real.sqrt_le_sqrt this
              _ = 2 * √as := by rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have hexp : Real.exp (at' / 2) ≤ 2 * Real.exp (as / 2) := by
            have : Real.exp (at' / 2) = Real.exp ((at' - as) / 2) * Real.exp (as / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [this]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hda1).2])).trans he1
          have h3 : 4 * √at' * Real.exp (at' / 2) ≤ 16 * (√as * Real.exp (as / 2)) := by
            have := mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
            linarith only [this]
          linarith only [h1, h2, h3]
        have h1 : Pt ≤ 16 * Ps := (div_le_iff₀ hPs_pos).mp hswap
        rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hPt_pos]
        linarith only [h1]
      have hlogβ_diff : |Real.log (y.β t) - Real.log (y.β s)| ≤ 1 := by
        have hmvt : ∀ u v : ℝ, βstar ≤ u → u ≤ v → (9 / 5) * (Real.log v - Real.log u) ≤ refA ν v - refA ν u := by
          intro u v hu huv
          have hu_pos : 0 < u := lt_trans zero_lt_one (lt_of_lt_of_le hβstar_gt1 hu)
          have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
          have h1 : ∀ z ∈ Icc (Real.log u) (Real.log v),
              HasDerivAt (fun w => refA ν (Real.exp w) - (9 / 5) * w)
                (Real.exp z * deriv (refA ν) (Real.exp z) - 9 / 5) z := by
            intro z hz
            have hez : βstar ≤ Real.exp z := by
              have hle := Real.exp_le_exp.mpr hz.1
              rw [Real.exp_log hu_pos] at hle
              exact hu.trans hle
            have hCFz := hcf (Real.exp z) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hez) ν hν_mem
            obtain ⟨a', ha'_d, _, _⟩ := hCFz.hda
            have ha'_d' : HasDerivAt (refA ν) a' (Real.exp z) := ha'_d
            have hd := (ha'_d'.comp z (Real.hasDerivAt_exp z)).sub ((hasDerivAt_id z).const_mul (9 / 5))
            rw [← ha'_d'.deriv] at hd
            refine hd.congr_deriv ?_; ring
          have hmono : MonotoneOn (fun w => refA ν (Real.exp w) - (9 / 5) * w) (Icc (Real.log u) (Real.log v)) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
              (fun z hz => (h1 z hz).continuousAt.continuousWithinAt)
              (fun z hz => by
                rw [interior_Icc] at hz
                exact (h1 z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
              fun z hz => ?_
            rw [interior_Icc] at hz
            have hz_cc := Ioo_subset_Icc_self hz
            rw [(h1 z hz_cc).deriv]
            have hez : βstar ≤ Real.exp z := by
              have hle := Real.exp_le_exp.mpr hz_cc.1
              rw [Real.exp_log hu_pos] at hle
              exact hu.trans hle
            have hCFz := hcf (Real.exp z) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hez) ν hν_mem
            obtain ⟨a', ha'_d, ha'_lo, _⟩ := hCFz.hda
            have ha'_d' : HasDerivAt (refA ν) a' (Real.exp z) := ha'_d
            rw [ha'_d'.deriv]; linarith only [ha'_lo]
          have hle_log : Real.log u ≤ Real.log v := Real.log_le_log hu_pos huv
          have hval := hmono ⟨le_rfl, hle_log⟩ ⟨hle_log, le_rfl⟩ hle_log
          dsimp only at hval
          rw [Real.exp_log hu_pos, Real.exp_log hv_pos] at hval
          linarith only [hval]
        rcases le_or_gt (y.β s) (y.β t) with hle | hgt
        · have h1 := hmvt (y.β s) (y.β t) (hβ_ge s hs) hle
          have h2 : 0 ≤ Real.log (y.β t) - Real.log (y.β s) := sub_nonneg.mpr (Real.log_le_log hβs_pos hle)
          rw [abs_of_nonneg h2]; linarith only [h1, (abs_le.mp hda1).2]
        · have h1 := hmvt (y.β t) (y.β s) (hβ_ge t ht) hgt.le
          have h2 : 0 ≤ Real.log (y.β s) - Real.log (y.β t) := sub_nonneg.mpr (Real.log_le_log hβt_pos hgt.le)
          rw [abs_sub_comm, abs_of_nonneg h2]; linarith only [h1, (abs_le.mp hda1).1]
      have hβ_ratio1 : y.β s / y.β t ≤ 3 := by
        have h1 : Real.log (y.β s / y.β t) ≤ 1 := by
          rw [Real.log_div hβs_pos.ne' hβt_pos.ne']; linarith only [(abs_le.mp hlogβ_diff).1]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (div_pos hβs_pos hβt_pos)] at h2
        linarith only [h2, Real.exp_one_lt_d9]
      have hB_ratio : (y.state s).B ρ / (y.state t).B ρ ≤ (6 * Kplus / Kminus) ^ pExp ρ := by
        unfold ChartState.B chartB; dsimp only [ChartTraj.state]
        have hKs_pos : 0 < y.K s := hctx.K_pos s hs
        have hKt_pos : 0 < y.K t := hctx.K_pos t ht
        rw [← Real.div_rpow (div_nonneg hβs_pos.le (mul_pos hρ_pos hKs_pos).le)
          (div_nonneg hβt_pos.le (mul_pos hρ_pos hKt_pos).le)]
        refine Real.rpow_le_rpow (by positivity) ?_ hp_pos.le
        have hrew : y.β s / ((ρ : ℝ) * y.K s) / (y.β t / ((ρ : ℝ) * y.K t)) =
            (y.β s / y.β t) * (y.K t / y.K s) := by field_simp [hρ_pos.ne', hKs_pos.ne', hKt_pos.ne', hβt_pos.ne']
        rw [hrew]
        have hK_rat : y.K t / y.K s ≤ 2 * Kplus / Kminus := by
          rw [div_le_div_iff₀ hKs_pos hKm]
          have h1 := (hH1 s hs).1; have h2 := (hH1 t ht).2.1
          nlinarith only [h1, h2, hKm, hKp]
        calc (y.β s / y.β t) * (y.K t / y.K s)
            ≤ 3 * (2 * Kplus / Kminus) := mul_le_mul hβ_ratio1 hK_rat (by positivity) (by norm_num)
          _ = 6 * Kplus / Kminus := by ring
      have het_le : (y.state t).speedE ν ρ ≤ Cnear * (y.state s).speedE ν ρ := by
        have h1 := (hspeed_and_da t ht).2.1
        have h2 := (hspeed_and_da s hs).1
        have hBs_pos : 0 < (y.state s).B ρ := by
          unfold ChartState.B chartB; exact Real.rpow_pos_of_pos (div_pos hβs_pos (mul_pos hρ_pos (hctx.K_pos s hs))) _
        have hBt_pos : 0 < (y.state t).B ρ := by
          unfold ChartState.B chartB; exact Real.rpow_pos_of_pos (div_pos hβt_pos (mul_pos hρ_pos (hctx.K_pos t ht))) _
        have h6p : (6 * Kplus / Kminus) ^ pExp ρ ≤ 9 * (2 * Kplus / Kminus) ^ pExp ρ := by
          rw [show 6 * Kplus / Kminus = 3 * (2 * Kplus / Kminus) by ring,
            Real.mul_rpow (by norm_num) (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          calc (3 : ℝ) ^ pExp ρ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_le2
            _ = 9 := by norm_num
        have hC_ge : 24 * (6 * Kplus / Kminus) ^ pExp ρ ≤ Cnear := by
          have hM1 : (1 : ℝ) ≤ 2 ^ M₀.deg := one_le_pow₀ (by norm_num)
          have h300 : 300 * (2 * Kplus / Kminus) ^ pExp ρ * 2 ^ M₀.deg ≤ Cnear := le_max_left _ _
          have hpos_rpow : 0 ≤ (2 * Kplus / Kminus) ^ pExp ρ := Real.rpow_nonneg (by positivity) _
          have hstep1 : 24 * (6 * Kplus / Kminus) ^ pExp ρ ≤ 300 * (2 * Kplus / Kminus) ^ pExp ρ := by
            linarith only [h6p, hpos_rpow]
          have hstep2 : 300 * (2 * Kplus / Kminus) ^ pExp ρ ≤
              300 * (2 * Kplus / Kminus) ^ pExp ρ * 2 ^ M₀.deg := by
            calc 300 * (2 * Kplus / Kminus) ^ pExp ρ
                = 300 * (2 * Kplus / Kminus) ^ pExp ρ * 1 := by ring
              _ ≤ 300 * (2 * Kplus / Kminus) ^ pExp ρ * 2 ^ M₀.deg :=
                  mul_le_mul_of_nonneg_left hM1 (by positivity)
          exact (hstep1.trans hstep2).trans h300
        have hstep : 6 * at' / (pExp ρ * (y.state t).B ρ) ≤
            24 * (6 * Kplus / Kminus) ^ pExp ρ * (as / (2 * pExp ρ * (y.state s).B ρ)) := by
          have hrew : 6 * at' / (pExp ρ * (y.state t).B ρ) =
              12 * (at' / as) * ((y.state s).B ρ / (y.state t).B ρ) * (as / (2 * pExp ρ * (y.state s).B ρ)) := by
            field_simp [has_pos.ne', hp_pos.ne', hBs_pos.ne', hBt_pos.ne']; ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hrat : at' / as ≤ 2 := by rw [div_le_iff₀ has_pos]; linarith only [ha_ratio2]
          calc 12 * (at' / as) * ((y.state s).B ρ / (y.state t).B ρ)
              ≤ 12 * 2 * (6 * Kplus / Kminus) ^ pExp ρ :=
                mul_le_mul (by linarith only [hrat]) hB_ratio (by positivity) (by norm_num)
            _ = 24 * (6 * Kplus / Kminus) ^ pExp ρ := by ring
        exact h1.trans (hstep.trans (mul_le_mul hC_ge h2 (by positivity) (by linarith only [hCnear_ge1])))
      have hΔt_le : deltaScale M₀ ρ at' (y.β t) ≤ Cnear * deltaScale M₀ ρ as (y.β s) := by
        unfold deltaScale
        have hM_rat : M₀.eval at' ≤ 2 ^ M₀.deg * M₀.eval as :=
          (posPoly_eval_mono M₀ hat_pos.le ha_ratio2).trans (posPoly_eval_two_mul_le M₀ has_pos.le)
        have hβ_pow : (y.β t) ^ (1 - pExp ρ) ≤ 9 * (y.β s) ^ (1 - pExp ρ) := by
          have hrew : (y.β t) ^ (1 - pExp ρ) = (y.β s / y.β t) ^ (pExp ρ - 1) * (y.β s) ^ (1 - pExp ρ) := by
            rw [Real.div_rpow hβs_pos.le hβt_pos.le]
            have h1 : (y.β s) ^ (pExp ρ - 1) * (y.β s) ^ (1 - pExp ρ) = 1 := by
              rw [← Real.rpow_add hβs_pos]; norm_num
            have h2 : (y.β t) ^ (pExp ρ - 1) * (y.β t) ^ (1 - pExp ρ) = 1 := by
              rw [← Real.rpow_add hβt_pos]; norm_num
            field_simp [(Real.rpow_pos_of_pos hβt_pos _).ne']
            linarith only [h1, h2, mul_comm ((y.β s) ^ (pExp ρ - 1)) ((y.β s) ^ (1 - pExp ρ))]
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hβs_pos.le _)
          calc (y.β s / y.β t) ^ (pExp ρ - 1)
              ≤ (3 : ℝ) ^ (pExp ρ - 1) := Real.rpow_le_rpow (by positivity) hβ_ratio1 (by linarith only [hp_gt1])
            _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp_le2])
            _ = 9 := by norm_num
        have hC_ge : 9 * 2 ^ M₀.deg ≤ Cnear := by
          have h1 : (1 : ℝ) ≤ (2 * Kplus / Kminus) ^ pExp ρ :=
            Real.one_le_rpow (by rw [one_le_div hKm]; linarith only [hKmp, hKm]) hp_pos.le
          have h2 : 300 * (2 * Kplus / Kminus) ^ pExp ρ * 2 ^ M₀.deg ≤ Cnear := le_max_left _ _
          have h2_nn : (0 : ℝ) ≤ 2 ^ M₀.deg := pow_nonneg (by norm_num) _
          nlinarith only [h1, h2, h2_nn]
        calc M₀.eval at' * (y.β t) ^ (1 - pExp ρ)
            ≤ (2 ^ M₀.deg * M₀.eval as) * (9 * (y.β s) ^ (1 - pExp ρ)) :=
              mul_le_mul hM_rat hβ_pow (Real.rpow_nonneg hβt_pos.le _)
                (mul_nonneg (pow_nonneg (by norm_num) _) (M₀.eval_nonneg has_pos.le))
          _ = (9 * 2 ^ M₀.deg) * (M₀.eval as * (y.β s) ^ (1 - pExp ρ)) := by ring
          _ ≤ Cnear * (M₀.eval as * (y.β s) ^ (1 - pExp ρ)) :=
              mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (M₀.eval_nonneg has_pos.le) (Real.rpow_nonneg hβs_pos.le _))
      have hC_ge16 : 16 ≤ Cnear := le_trans (by norm_num) (le_max_right _ _)
      exact ⟨(inv_anti₀ (by norm_num) hC_ge16).trans hP_lo, hP_hi.trans hC_ge16, het_le, hΔt_le⟩
    -- Full nearby comparability (including `|log β_t - log β_s| ≤ Cnear * e_s * |t - s|`)
    have hnear : ∀ s ∈ Icc s₀ S, ∀ t ∈ Icc s₀ S, |refA ν (y.β t) - refA ν (y.β s)| ≤ 1 →
        let as := refA ν (y.β s); let at' := refA ν (y.β t)
        let Ps := refP ν (y.β s); let Pt := refP ν (y.β t)
        let es := (y.state s).speedE ν ρ; let et := (y.state t).speedE ν ρ
        let Δs := deltaScale M₀ ρ as (y.β s); let Δt := deltaScale M₀ ρ at' (y.β t)
        Cnear⁻¹ ≤ Ps / Pt ∧ Ps / Pt ≤ Cnear ∧ et ≤ Cnear * es ∧ Δt ≤ Cnear * Δs ∧
        |Real.log (y.β t) - Real.log (y.β s)| ≤ Cnear * es * |t - s| := by
      intro s hs t ht hda1
      obtain ⟨hP1, hP2, het_le, hΔt_le⟩ := hnear_pt s hs t ht hda1
      have hlog_mvt : |Real.log (y.β t) - Real.log (y.β s)| ≤ Cnear * (y.state s).speedE ν ρ * |t - s| := by
        let a_i := min s t; let b_i := max s t
        have hsub_i : Icc a_i b_i ⊆ Icc s₀ S :=
          Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
        have hder : ∀ r ∈ Icc a_i b_i,
            HasDerivWithinAt (fun u => Real.log (y.β u)) ((y.state r).speedE ν ρ) (Icc a_i b_i) r := by
          intro r hr
          have hr_cc := hsub_i hr
          have hβr_pos : 0 < y.β r := lt_trans zero_lt_one (hctx.β_gt_one r hr_cc)
          have h1 := ((hctx.deriv_β r hr_cc).mono hsub_i).log hβr_pos.ne'
          refine h1.congr_deriv ?_
          unfold ChartState.phiBeta; dsimp only [ChartTraj.state]; field_simp [hβr_pos.ne']
        have hbd : ∀ r ∈ Icc a_i b_i, ‖(y.state r).speedE ν ρ‖ ≤ Cnear * (y.state s).speedE ν ρ := by
          intro r hr
          have hr_cc := hsub_i hr
          rw [Real.norm_eq_abs, abs_of_nonneg (hH1 r hr_cc).2.2.1]
          have hda_r : |refA ν (y.β r) - refA ν (y.β s)| ≤ 1 := by
            rcases le_or_gt s t with hst | hts
            · have ha_i : a_i = s := min_eq_left hst
              have hb_i : b_i = t := max_eq_right hst
              have h1 := ha_mono hs hr_cc (ha_i ▸ hr.1)
              have h2 := ha_mono hr_cc ht (hb_i ▸ hr.2)
              rw [abs_of_nonneg (sub_nonneg.mpr h1)]
              linarith only [h2, (abs_le.mp hda1).2]
            · have ha_i : a_i = t := min_eq_right hts.le
              have hb_i : b_i = s := max_eq_left hts.le
              have h1 := ha_mono ht hr_cc (ha_i ▸ hr.1)
              have h2 := ha_mono hr_cc hs (hb_i ▸ hr.2)
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
              linarith only [h1, (abs_le.mp hda1).1]
          exact (hnear_pt s hs r hr_cc hda_r).2.2.1
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u => Real.log (y.β u)) (f' := fun r => (y.state r).speedE ν ρ)
          (s := Icc a_i b_i) (C := Cnear * (y.state s).speedE ν ρ)
          (fun r hr => hder r hr) (fun r hr => hbd r hr) (convex_Icc a_i b_i)
          (⟨min_le_left s t, le_max_left s t⟩) (⟨min_le_right s t, le_max_right s t⟩)
        simpa only [Real.norm_eq_abs] using hm
      exact ⟨hP1, hP2, het_le, hΔt_le, hlog_mvt⟩
    -- Far time gap: `1 < |a_t - a_s| → P_s^p / (Cv * a_s^{Ng.deg + 2}) ≤ |s - t|`
    have hfar : ∀ s ∈ Icc s₀ S, ∀ t ∈ Icc s₀ S, 1 < |refA ν (y.β t) - refA ν (y.β s)| →
        (refP ν (y.β s)) ^ pExp ρ / (Cv * (refA ν (y.β s)) ^ (Ng.deg + 2)) ≤ |s - t| := by
      intro s hs t ht hfar_a
      have hCFs := hCF_at s hs
      let as := refA ν (y.β s)
      let Ps := refP ν (y.β s)
      have has_ge : 50000 ≤ as := hCFs.ha
      have has_pos : 0 < as := by linarith only [has_ge]
      have hPs_ge : (10 : ℝ) ^ 8 ≤ Ps := hCFs.hPb
      have hPs_pos : 0 < Ps := by linarith only [hPs_ge]
      -- Common slope bound for any `u ∈ Icc s₀ S` with `|a_u - a_s| ≤ 1`
      have hslope : ∀ u ∈ Icc s₀ S, |refA ν (y.β u) - as| ≤ 1 →
          ‖derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) u‖ ≤
            Cv * as ^ (Ng.deg + 2) * Ps ^ (-pExp ρ) := by
        intro u hu hda_u
        rw [Real.norm_eq_abs]
        have hCFu := hCF_at u hu
        have hau_ge : 50000 ≤ refA ν (y.β u) := hCFu.ha
        have hPu_ge : (10 : ℝ) ^ 8 ≤ refP ν (y.β u) := hCFu.hPb
        have hPu_pos : 0 < refP ν (y.β u) := by linarith only [hPu_ge]
        have hau_le : refA ν (y.β u) ≤ 2 * as := by linarith only [(abs_le.mp hda_u).2, has_ge]
        have hP_rat : Ps / refP ν (y.β u) ≤ Cnear := (hnear_pt s hs u hu hda_u).2.1
        have hder := (hspeed_and_da_raw u hu).2.2.2
        have hpow_a : (refA ν (y.β u)) ^ (Ng.deg + 2) ≤ 2 ^ (Ng.deg + 2) * as ^ (Ng.deg + 2) := by
          calc (refA ν (y.β u)) ^ (Ng.deg + 2)
              ≤ (2 * as) ^ (Ng.deg + 2) := pow_le_pow_left₀ (by linarith only [hau_ge]) hau_le _
            _ = 2 ^ (Ng.deg + 2) * as ^ (Ng.deg + 2) := mul_pow _ _ _
        have hpow_P : (refP ν (y.β u)) ^ (-pExp ρ) ≤ Cnear ^ 2 * Ps ^ (-pExp ρ) := by
          have hrew : (refP ν (y.β u)) ^ (-pExp ρ) = (Ps / refP ν (y.β u)) ^ pExp ρ * Ps ^ (-pExp ρ) := by
            rw [Real.div_rpow hPs_pos.le hPu_pos.le, Real.rpow_neg hPu_pos.le, Real.rpow_neg hPs_pos.le]
            field_simp [(Real.rpow_pos_of_pos hPs_pos _).ne', (Real.rpow_pos_of_pos hPu_pos _).ne']
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hPs_pos.le _)
          calc (Ps / refP ν (y.β u)) ^ pExp ρ
              ≤ Cnear ^ pExp ρ := Real.rpow_le_rpow (by positivity) hP_rat hp_pos.le
            _ ≤ Cnear ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCnear_ge1 hp_le2
            _ = Cnear ^ 2 := by norm_cast
        have hCv_ge : Cv_raw * 2 ^ (Ng.deg + 2) * Cnear ^ 2 ≤ Cv := le_max_left _ _
        have hraw_nn : 0 ≤ Cv_raw := by dsimp only [Cv_raw]; positivity
        calc |derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) u|
            ≤ Cv_raw * (refA ν (y.β u)) ^ (Ng.deg + 2) * (refP ν (y.β u)) ^ (-pExp ρ) := hder
          _ ≤ Cv_raw * (2 ^ (Ng.deg + 2) * as ^ (Ng.deg + 2)) * (Cnear ^ 2 * Ps ^ (-pExp ρ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_a hraw_nn) hpow_P
                (Real.rpow_nonneg hPu_pos.le _) (by positivity)
          _ = (Cv_raw * 2 ^ (Ng.deg + 2) * Cnear ^ 2) * as ^ (Ng.deg + 2) * Ps ^ (-pExp ρ) := by ring
          _ ≤ Cv * as ^ (Ng.deg + 2) * Ps ^ (-pExp ρ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCv_ge (by positivity))
                (Real.rpow_nonneg hPs_pos.le _)
      -- Helper to conclude `Ps^p / (Cv * as^{Ng.deg+2}) ≤ |s - t|` from `1 ≤ Cv * as^{Ng.deg+2} * Ps^{-p} * |s - t|`
      have hfinish : 1 ≤ Cv * as ^ (Ng.deg + 2) * Ps ^ (-pExp ρ) * |s - t| →
          Ps ^ pExp ρ / (Cv * as ^ (Ng.deg + 2)) ≤ |s - t| := by
        intro h1
        rw [div_le_iff₀ (by positivity)]
        have hmul : Ps ^ pExp ρ * Ps ^ (-pExp ρ) = 1 := by
          rw [← Real.rpow_add hPs_pos, add_neg_cancel, Real.rpow_zero]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hPs_pos.le (pExp ρ))
        calc Ps ^ pExp ρ = Ps ^ pExp ρ * 1 := (mul_one _).symm
          _ ≤ Ps ^ pExp ρ * (Cv * as ^ (Ng.deg + 2) * Ps ^ (-pExp ρ) * |s - t|) := h2
          _ = (Ps ^ pExp ρ * Ps ^ (-pExp ρ)) * (|s - t| * (Cv * as ^ (Ng.deg + 2))) := by ring
          _ = |s - t| * (Cv * as ^ (Ng.deg + 2)) := by rw [hmul, one_mul]
      apply hfinish
      rcases le_or_gt s t with hst | hts
      · -- `s ≤ t`: `a_s + 1 < a_t`, pick `r₁ ∈ [s, t]` with `a_{r₁} = a_s + 1`
        have h1 : as + 1 < refA ν (y.β t) := by
          have := ha_mono hs ht hst
          rw [abs_of_nonneg (sub_nonneg.mpr this)] at hfar_a
          linarith only [hfar_a]
        obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hst
          (ha_cont.mono (Icc_subset_Icc hs.1 ht.2)) ⟨by linarith only [has_pos], h1.le⟩
        have hr₁_cc : r₁ ∈ Icc s₀ S := Icc_subset_Icc hs.1 ht.2 hr₁_mem
        have hsub_r : Icc s r₁ ⊆ Icc s₀ S := Icc_subset_Icc hs.1 hr₁_cc.2
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r => refA ν (y.β r))
          (f' := fun u => derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) u)
          (s := Icc s r₁) (C := Cv * as ^ (Ng.deg + 2) * Ps ^ (-pExp ρ))
          (fun u hu => (hspeed_and_da_raw u (hsub_r hu)).2.2.1.mono hsub_r)
          (fun u hu => hslope u (hsub_r hu) (by
            have hlo := ha_mono hs (hsub_r hu) hu.1
            have hhi := ha_mono (hsub_r hu) hr₁_cc hu.2
            rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith only [hhi, hr₁_eq]))
          (convex_Icc s r₁) ⟨le_rfl, hr₁_mem.1⟩ ⟨hr₁_mem.1, le_rfl⟩
        simp only [Real.norm_eq_abs, hr₁_eq, as, add_sub_cancel_left, abs_one] at hm
        have hle_gap : |r₁ - s| ≤ |s - t| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hr₁_mem.1), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
          linarith only [hr₁_mem.2]
        exact hm.trans (mul_le_mul_of_nonneg_left hle_gap (by positivity))
      · -- `t < s`: `a_t < a_s - 1`, pick `r₁ ∈ [t, s]` with `a_{r₁} = a_s - 1`
        have h1 : refA ν (y.β t) < as - 1 := by
          have := ha_mono ht hs hts.le
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr this)] at hfar_a
          linarith only [hfar_a]
        obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hts.le
          (ha_cont.mono (Icc_subset_Icc ht.1 hs.2)) ⟨h1.le, by linarith only [has_pos]⟩
        have hr₁_cc : r₁ ∈ Icc s₀ S := Icc_subset_Icc ht.1 hs.2 hr₁_mem
        have hsub_r : Icc r₁ s ⊆ Icc s₀ S := Icc_subset_Icc hr₁_cc.1 hs.2
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r => refA ν (y.β r))
          (f' := fun u => derivWithin (fun r => refA ν (y.β r)) (Icc s₀ S) u)
          (s := Icc r₁ s) (C := Cv * as ^ (Ng.deg + 2) * Ps ^ (-pExp ρ))
          (fun u hu => (hspeed_and_da_raw u (hsub_r hu)).2.2.1.mono hsub_r)
          (fun u hu => hslope u (hsub_r hu) (by
            have hlo := ha_mono hr₁_cc (hsub_r hu) hu.1
            have hhi := ha_mono (hsub_r hu) hs hu.2
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hhi)]; linarith only [hlo, hr₁_eq]))
          (convex_Icc r₁ s) ⟨le_rfl, hr₁_mem.2⟩ ⟨hr₁_mem.2, le_rfl⟩
        simp only [Real.norm_eq_abs, hr₁_eq, as, sub_sub_cancel, abs_one] at hm
        have hle_gap : |s - r₁| ≤ |s - t| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hr₁_mem.2), abs_of_nonneg (sub_nonneg.mpr hts.le)]
          linarith only [hr₁_mem.1]
        exact hm.trans (mul_le_mul_of_nonneg_left hle_gap (by positivity))
    exact ⟨hρ, hp_le_invν, hβ_ge, hspeed_and_da, hnear, hfar⟩
  · exact ⟨2, 1, 2, by norm_num, one_pos, by norm_num, fun y s₀ S hctx _ _ =>
      absurd (chart_rho_ge_two_of_pathCtx hctx) hρ⟩

/-! ### 3. Exponential-moment & Tonelli weighted-convolution toolkit, plus literal `Need.*` -/

/-- Exact exponential moments on `(0, ∞)`: `∫_{u > 0} u^q e^{-α u} du = q! / α^{q + 1}` for `α > 0`. -/
lemma gamma_exp_moment (q : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ => u ^ q * Real.exp (-(α * u))) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), u ^ q * Real.exp (-(α * u))) = (q.factorial : ℝ) / α ^ (q + 1) := by
  have hint_all : ∀ k : ℕ, ∀ c > 0,
      IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(c * u))) (Ioi 0) := by
    intro k c hc
    have hlim : Tendsto (fun u : ℝ => (c / 2 * u) ^ k * Real.exp (-(c / 2 * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Filter.Tendsto.const_mul_atTop (half_pos hc) tendsto_id)
    have hlim' : Tendsto (fun u : ℝ => u ^ k * Real.exp (-(c / 2 * u))) atTop (𝓝 0) := by
      have hscale : (fun u : ℝ => u ^ k * Real.exp (-(c / 2 * u))) =
          fun u => (c / 2)⁻¹ ^ k * ((c / 2 * u) ^ k * Real.exp (-(c / 2 * u))) := by
        funext u; rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (half_pos hc).ne', one_pow, one_mul]
      rw [hscale]
      simpa only [mul_zero] using hlim.const_mul ((c / 2)⁻¹ ^ k)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim'.eventually (Iio_mem_nhds one_pos))
    let R₁ : ℝ := max R 0
    have hcont : ContinuousOn (fun u : ℝ => u ^ k * Real.exp (-(c / 2 * u))) (Icc 0 R₁) :=
      ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    let M : ℝ := max M₀ 1
    have hbd : ∀ u ≥ 0, u ^ k * Real.exp (-(c / 2 * u)) ≤ M := fun u hu => by
      by_cases hle : u ≤ R₁
      · exact (hM₀ ⟨u, ⟨hu, hle⟩, rfl⟩).trans (le_max_left _ _)
      · push Not at hle
        exact (hR u (le_trans (le_max_left R 0) hle.le)).le.trans (le_max_right _ _)
    have hbase : IntegrableOn (fun u : ℝ => M * Real.exp (-(c / 2 * u))) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith only [hc] : -(c / 2) < 0) 0).congr_fun
        (fun u _ => by ring_nf) measurableSet_Ioi |>.const_mul M
    refine hbase.mono' (((continuous_pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_nn : 0 ≤ u := (mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu_nn k) (Real.exp_pos _).le)]
    have hsplit : Real.exp (-(c * u)) = Real.exp (-(c / 2 * u)) * Real.exp (-(c / 2 * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd u hu_nn) (Real.exp_pos _).le
  induction q with
  | zero =>
    refine ⟨hint_all 0 α hα, ?_⟩
    have h1 : (∫ u in Ioi (0 : ℝ), u ^ 0 * Real.exp (-(α * u))) =
        ∫ u in Ioi (0 : ℝ), Real.exp ((-α) * u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp [neg_mul]
    rw [h1, integral_exp_mul_Ioi (by linarith only [hα] : -α < 0) 0]
    simp [div_eq_mul_inv]
  | succ k ih =>
    refine ⟨hint_all (k + 1) α hα, ?_⟩
    let G : ℝ → ℝ := fun u => -(α⁻¹ * (u ^ (k + 1) * Real.exp (-(α * u))))
    have hG_deriv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt G (u ^ (k + 1) * Real.exp (-(α * u)) -
          (((k + 1 : ℕ) : ℝ) / α) * (u ^ k * Real.exp (-(α * u)))) u := by
      intro u _
      have hd1 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * u ^ k) u :=
        hasDerivAt_pow (k + 1) u
      have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-(α * t))) ((-α) * Real.exp (-(α * u))) u := by
        have hlin : HasDerivAt (fun t : ℝ => -(α * t)) (-α) u := by
          have h0 : HasDerivAt (fun t : ℝ => (-α) * t) (-α) u := by simpa using (hasDerivAt_id u).const_mul (-α)
          convert h0 using 1; funext t; ring
        have hc := (Real.hasDerivAt_exp (-(α * u))).comp u hlin
        exact hc.congr_deriv (mul_comm _ _)
      have hprod := (hd1.mul hd2).const_mul α⁻¹ |>.neg
      refine hprod.congr_deriv ?_
      push_cast; field_simp [hα.ne']; ring
    have hG_lim : Tendsto G atTop (𝓝 0) := by
      have hlim : Tendsto (fun u : ℝ => (α * u) ^ (k + 1) * Real.exp (-(α * u))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
          (Filter.Tendsto.const_mul_atTop hα tendsto_id)
      have hscale : G = fun u => -(α⁻¹ ^ (k + 2)) * ((α * u) ^ (k + 1) * Real.exp (-(α * u))) := by
        funext u; dsimp only [G]; rw [inv_pow, mul_pow, pow_succ α (k + 1)]; field_simp [hα.ne']
      rw [hscale]
      simpa only [mul_zero] using hlim.const_mul (-(α⁻¹ ^ (k + 2)))
    have hI_int : IntegrableOn (fun u : ℝ => u ^ (k + 1) * Real.exp (-(α * u)) -
        (((k + 1 : ℕ) : ℝ) / α) * (u ^ k * Real.exp (-(α * u)))) (Ioi 0) :=
      (hint_all (k + 1) α hα).sub (ih.1.const_mul _)
    have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hI_int hG_lim
    have hG0 : G 0 = 0 := by dsimp only [G]; simp
    rw [hG0, sub_zero] at hFTC
    rw [integral_sub (hint_all (k + 1) α hα) (ih.1.const_mul _), integral_const_mul, ih.2] at hFTC
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hval : ∫ u in Ioi (0 : ℝ), u ^ (k + 1) * Real.exp (-(α * u)) =
        (((k + 1 : ℕ) : ℝ) / α) * ((k.factorial : ℝ) / α ^ (k + 1)) := by linarith only [hFTC]
    rw [hval, hfac, pow_succ α (k + 1)]; field_simp [hα.ne']

/-- Exact exponential moments on `(-∞, 0)`: `∫_{t < 0} |t|^q e^{-α |t|} dt = q! / α^{q + 1}`. -/
lemma gamma_exp_moment_Iio (q : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => |t| ^ q * Real.exp (-(α * |t|))) (Iio 0) ∧
    (∫ t in Iio (0 : ℝ), |t| ^ q * Real.exp (-(α * |t|))) = (q.factorial : ℝ) / α ^ (q + 1) := by
  have ⟨hi, heq⟩ := gamma_exp_moment q hα
  have hrew_pos : ∀ u ∈ Ioi (0 : ℝ), |-u| ^ q * Real.exp (-(α * |-u|)) = u ^ q * Real.exp (-(α * u)) :=
    fun u hu => by rw [abs_neg, abs_of_pos (mem_Ioi.mp hu)]
  have hi_neg : IntegrableOn (fun u : ℝ => |-u| ^ q * Real.exp (-(α * |-u|))) (Ioi 0) :=
    hi.congr_fun (fun u hu => (hrew_pos u hu).symm) measurableSet_Ioi
  have h1 : IntegrableOn (fun t : ℝ => |t| ^ q * Real.exp (-(α * |t|))) (Iio 0) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Iio (0 : ℝ)) (f := fun t => |t| ^ q * Real.exp (-(α * |t|)))
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
    rw [hpre] at this
    exact this.mp hi_neg
  refine ⟨h1, ?_⟩
  have hcomp := integral_comp_neg_Ioi (f := fun t : ℝ => |t| ^ q * Real.exp (-(α * |t|))) (c := (0 : ℝ))
  simp only [neg_zero] at hcomp
  rw [← integral_Iic_eq_integral_Iio, ← hcomp]
  exact (setIntegral_congr_fun measurableSet_Ioi hrew_pos).trans heq

/-- **Universal Tonelli weighted-convolution bound**: for any nonnegative `G` with `0 < σ₀ ≤ a`,
convolving `σ ↦ exp(-2 a σ) G(t + σ)` over `σ ∈ (0, ∞)` maps `(M_0, M_q)` weighted moments at
exponential rate `σ₀` to `(2^q / a) M_q + (2^q q! / a^{q+1}) M_0`. -/
lemma weighted_conv_bound {a σ₀ : ℝ} (ha : 0 < a) (hσ₀ : 0 < σ₀) (hσa : σ₀ ≤ a) (q : ℕ)
    {G : ℝ → ℝ} (hG_nn : ∀ u, 0 ≤ G u)
    (hG_m0 : Integrable (fun u : ℝ => Real.exp (σ₀ * |u|) * G u))
    (hG_mq : Integrable (fun u : ℝ => |u| ^ q * Real.exp (σ₀ * |u|) * G u)) :
    let H : ℝ → ℝ := fun t => ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * G (t + σ)
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ₀ * |t|) * H t) ∧
    (∫ t : ℝ, |t| ^ q * Real.exp (σ₀ * |t|) * H t) ≤
      (2 ^ q / a) * (∫ u : ℝ, |u| ^ q * Real.exp (σ₀ * |u|) * G u) +
      (2 ^ q * (q.factorial : ℝ) / a ^ (q + 1)) * (∫ u : ℝ, Real.exp (σ₀ * |u|) * G u) := by
  intro H
  have hG_meas : AEStronglyMeasurable G volume := by
    have heq : G = fun u => Real.exp (-(σ₀ * |u|)) * (Real.exp (σ₀ * |u|) * G u) := by
      funext u; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).aestronglyMeasurable.mul
      hG_m0.aestronglyMeasurable
  -- Quasi-measure-preserving `(t, σ) ↦ t + σ` on `volume.prod (volume.restrict (Ioi 0))`
  have hadd_qmp : QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 + p.2)
      (volume.prod (volume.restrict (Ioi 0))) volume := by
    have hadd_meas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
    refine ⟨hadd_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol => ?_⟩
    rw [Measure.map_apply hadd_meas hs, Measure.prod_apply (hadd_meas hs)]
    have ht0 : ∀ t : ℝ, (volume.restrict (Ioi 0)) (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s)) = 0 := fun t => by
      have hsub : Prod.mk t ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) = (fun σ => t + σ) ⁻¹' s := rfl
      have hm_add : Measurable (fun σ : ℝ => t + σ) := measurable_const.add measurable_id
      rw [hsub, Measure.restrict_apply (hm_add hs)]
      refine measure_mono_null inter_subset_left ?_
      have : volume ((fun σ => t + σ) ⁻¹' s) = volume s :=
        (measurePreserving_add_left volume t).measure_preimage hs.nullMeasurableSet
      rw [this, hvol]
    simp_rw [ht0, lintegral_zero]
  have hG_prod : AEStronglyMeasurable (fun p : ℝ × ℝ => G (p.1 + p.2))
      (volume.prod (volume.restrict (Ioi 0))) := hG_meas.comp_quasiMeasurePreserving hadd_qmp
  have hkern_prod : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-(2 * a * p.2)) * G (p.1 + p.2))
      (volume.prod (volume.restrict (Ioi 0))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg).aestronglyMeasurable.mul hG_prod
  have hH_meas : AEStronglyMeasurable H volume := hkern_prod.integral_prod_right'
  have hH_nn : ∀ t, 0 ≤ H t := fun t =>
    setIntegral_nonneg measurableSet_Ioi fun σ _ => mul_nonneg (Real.exp_pos _).le (hG_nn _)
  have hf_meas : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (σ₀ * |t|) * H t) volume :=
    ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable.mul hH_meas
  let Mq : ℝ := ∫ u : ℝ, |u| ^ q * Real.exp (σ₀ * |u|) * G u
  let M0 : ℝ := ∫ u : ℝ, Real.exp (σ₀ * |u|) * G u
  have hMq_nn : 0 ≤ Mq := integral_nonneg fun u =>
    mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg u) q) (Real.exp_pos _).le) (hG_nn u)
  have hM0_nn : 0 ≤ M0 := integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (hG_nn u)
  let B : ℝ := (2 ^ q / a) * Mq + (2 ^ q * (q.factorial : ℝ) / a ^ (q + 1)) * M0
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  -- Pointwise kernel inequality for `σ > 0`:
  have hpt : ∀ (t σ : ℝ), 0 < σ →
      |t| ^ q * Real.exp (σ₀ * |t|) * (Real.exp (-(2 * a * σ)) * G (t + σ)) ≤
        2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ)) +
          (σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))) := by
    intro t σ hσ
    have htri : |t| ≤ |t + σ| + σ := by
      have h1 : |t| = |(t + σ) - σ| := by congr 1; ring
      rw [h1]
      calc |(t + σ) - σ| ≤ |t + σ| + |σ| := abs_sub (t + σ) σ
        _ = |t + σ| + σ := by rw [abs_of_pos hσ]
    have hpow : |t| ^ q ≤ 2 ^ q * (|t + σ| ^ q + σ ^ q) := by
      have h1 : |t| ≤ 2 * max |t + σ| σ := by
        have := le_max_left |t + σ| σ; have := le_max_right |t + σ| σ; linarith only [htri, ‹|t + σ| ≤ _›, ‹σ ≤ _›]
      calc |t| ^ q ≤ (2 * max |t + σ| σ) ^ q := pow_le_pow_left₀ (abs_nonneg t) h1 q
        _ = 2 ^ q * (max |t + σ| σ) ^ q := mul_pow _ _ _
        _ ≤ 2 ^ q * (|t + σ| ^ q + σ ^ q) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) q)
            rcases le_total |t + σ| σ with h | h
            · rw [max_eq_right h]; linarith only [pow_nonneg (abs_nonneg (t + σ)) q]
            · rw [max_eq_left h]; linarith only [pow_nonneg hσ.le q]
    have hexp : Real.exp (σ₀ * |t|) * Real.exp (-(2 * a * σ)) ≤
        Real.exp (σ₀ * |t + σ|) * Real.exp (-(a * σ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [htri, hσ₀, hσa, hσ]
    calc |t| ^ q * Real.exp (σ₀ * |t|) * (Real.exp (-(2 * a * σ)) * G (t + σ))
        = |t| ^ q * (Real.exp (σ₀ * |t|) * Real.exp (-(2 * a * σ))) * G (t + σ) := by ring
      _ ≤ (2 ^ q * (|t + σ| ^ q + σ ^ q)) * (Real.exp (σ₀ * |t + σ|) * Real.exp (-(a * σ))) * G (t + σ) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hpow hexp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity))
            (hG_nn _)
      _ = 2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ)) +
            (σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))) := by ring
  -- Tonelli `lintegral` bound
  have hlint : ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ q * Real.exp (σ₀ * |t|) * H t) ≤ ENNReal.ofReal B := by
    have hstep1 : ∀ t : ℝ, ENNReal.ofReal (|t| ^ q * Real.exp (σ₀ * |t|) * H t) ≤
        ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (|t| ^ q * Real.exp (σ₀ * |t|) * (Real.exp (-(2 * a * σ)) * G (t + σ))) := by
      intro t
      rw [show |t| ^ q * Real.exp (σ₀ * |t|) * H t =
          ∫ σ in Ioi (0 : ℝ), |t| ^ q * Real.exp (σ₀ * |t|) * (Real.exp (-(2 * a * σ)) * G (t + σ)) from
        (integral_const_mul _ _).symm]
      by_cases hint : IntegrableOn (fun σ : ℝ => |t| ^ q * Real.exp (σ₀ * |t|) * (Real.exp (-(2 * a * σ)) * G (t + σ))) (Ioi 0)
      · exact (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun σ => mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (hG_nn _)))).le
      · rw [integral_undef hint, ENNReal.ofReal_zero]; exact bot_le
    have hstep2 : (∫⁻ t : ℝ, ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (|t| ^ q * Real.exp (σ₀ * |t|) * (Real.exp (-(2 * a * σ)) * G (t + σ)))) ≤
        ∫⁻ t : ℝ, ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ)))) +
          ENNReal.ofReal (2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ)))) := by
      refine lintegral_mono fun t => setLIntegral_mono_ae' measurableSet_Ioi ?_
      filter_upwards with σ hσ
      have h1nn : 0 ≤ 2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ))) :=
        mul_nonneg (pow_nonneg (by norm_num) q) (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hG_nn _)))
      have h2nn : 0 ≤ 2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))) :=
        mul_nonneg (pow_nonneg (by norm_num) q) (mul_nonneg (mul_nonneg (pow_nonneg (mem_Ioi.mp hσ).le q) (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (hG_nn _)))
      rw [← ENNReal.ofReal_add h1nn h2nn]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hpt t σ hσ])
    have hm1 : AEMeasurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (2 ^ q * (Real.exp (-(a * p.2)) * (|p.1 + p.2| ^ q * Real.exp (σ₀ * |p.1 + p.2|) * G (p.1 + p.2)))))
        (volume.prod (volume.restrict (Ioi 0))) := by
      have hc1 : Continuous (fun p : ℝ × ℝ =>
          2 ^ q * (Real.exp (-(a * p.2)) * (|p.1 + p.2| ^ q * Real.exp (σ₀ * |p.1 + p.2|)))) :=
        continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg).mul
          (((continuous_abs.pow q).comp (continuous_fst.add continuous_snd)).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_fst.add continuous_snd))))))
      have hrew : (fun p : ℝ × ℝ =>
          2 ^ q * (Real.exp (-(a * p.2)) * (|p.1 + p.2| ^ q * Real.exp (σ₀ * |p.1 + p.2|) * G (p.1 + p.2)))) =
          fun p => (2 ^ q * (Real.exp (-(a * p.2)) * (|p.1 + p.2| ^ q * Real.exp (σ₀ * |p.1 + p.2|)))) * G (p.1 + p.2) := by
        funext p; ring
      have hm1_r : AEMeasurable (fun p : ℝ × ℝ =>
          2 ^ q * (Real.exp (-(a * p.2)) * (|p.1 + p.2| ^ q * Real.exp (σ₀ * |p.1 + p.2|) * G (p.1 + p.2))))
          (volume.prod (volume.restrict (Ioi 0))) := by
        rw [hrew]; exact (hc1.aestronglyMeasurable.mul hG_prod).aemeasurable
      exact hm1_r.ennreal_ofReal
    have hm2 : AEMeasurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (2 ^ q * ((p.2 ^ q * Real.exp (-(a * p.2))) * (Real.exp (σ₀ * |p.1 + p.2|) * G (p.1 + p.2)))))
        (volume.prod (volume.restrict (Ioi 0))) := by
      have hc2 : Continuous (fun p : ℝ × ℝ =>
          2 ^ q * ((p.2 ^ q * Real.exp (-(a * p.2))) * Real.exp (σ₀ * |p.1 + p.2|))) :=
        continuous_const.mul (((continuous_snd.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg)).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_fst.add continuous_snd)))))
      have hrew : (fun p : ℝ × ℝ =>
          2 ^ q * ((p.2 ^ q * Real.exp (-(a * p.2))) * (Real.exp (σ₀ * |p.1 + p.2|) * G (p.1 + p.2)))) =
          fun p => (2 ^ q * ((p.2 ^ q * Real.exp (-(a * p.2))) * Real.exp (σ₀ * |p.1 + p.2|))) * G (p.1 + p.2) := by
        funext p; ring
      have hm2_r : AEMeasurable (fun p : ℝ × ℝ =>
          2 ^ q * ((p.2 ^ q * Real.exp (-(a * p.2))) * (Real.exp (σ₀ * |p.1 + p.2|) * G (p.1 + p.2))))
          (volume.prod (volume.restrict (Ioi 0))) := by
        rw [hrew]; exact (hc2.aestronglyMeasurable.mul hG_prod).aemeasurable
      exact hm2_r.ennreal_ofReal
    -- Swap and evaluate both double lintegrals!
    have heval1 : (∫⁻ t : ℝ, ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ))))) =
        ENNReal.ofReal ((2 ^ q / a) * Mq) := by
      rw [lintegral_lintegral_swap hm1]
      have hinner : ∀ σ : ℝ,
          (∫⁻ t : ℝ, ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ))))) =
            ENNReal.ofReal (2 ^ q * Real.exp (-(a * σ))) * ENNReal.ofReal Mq := fun σ => by
        have hrew : ∀ t : ℝ, ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ)))) =
            ENNReal.ofReal (2 ^ q * Real.exp (-(a * σ))) * ENNReal.ofReal (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ)) := fun t => by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right_eq_self (fun u => ENNReal.ofReal (|u| ^ q * Real.exp (σ₀ * |u|) * G u)) σ,
          ← ofReal_integral_eq_lintegral_ofReal hG_mq (ae_of_all _ fun u =>
            mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg u) q) (Real.exp_pos _).le) (hG_nn u))]
      simp_rw [hinner]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hg0 := gamma_exp_moment 0 ha
      have hrew0 : (fun σ : ℝ => ENNReal.ofReal (2 ^ q * Real.exp (-(a * σ)))) =
          fun σ => ENNReal.ofReal (2 ^ q * (σ ^ 0 * Real.exp (-(a * σ)))) := by funext σ; simp
      rw [hrew0, ← ofReal_integral_eq_lintegral_ofReal (hg0.1.const_mul _) (ae_of_all _ fun σ => by positivity),
        integral_const_mul, hg0.2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp [div_eq_mul_inv]
    have heval2 : (∫⁻ t : ℝ, ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))))) =
        ENNReal.ofReal ((2 ^ q * (q.factorial : ℝ) / a ^ (q + 1)) * M0) := by
      rw [lintegral_lintegral_swap hm2]
      have hinner : ∀ σ ∈ Ioi (0 : ℝ),
          (∫⁻ t : ℝ, ENNReal.ofReal (2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))))) =
            ENNReal.ofReal (2 ^ q * (σ ^ q * Real.exp (-(a * σ)))) * ENNReal.ofReal M0 := fun σ hσ => by
        have hσ_nn : 0 ≤ σ := (mem_Ioi.mp hσ).le
        have hrew : ∀ t : ℝ, ENNReal.ofReal (2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ)))) =
            ENNReal.ofReal (2 ^ q * (σ ^ q * Real.exp (-(a * σ)))) * ENNReal.ofReal (Real.exp (σ₀ * |t + σ|) * G (t + σ)) := fun t => by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right_eq_self (fun u => ENNReal.ofReal (Real.exp (σ₀ * |u|) * G u)) σ,
          ← ofReal_integral_eq_lintegral_ofReal hG_m0 (ae_of_all _ fun u =>
            mul_nonneg (Real.exp_pos _).le (hG_nn u))]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hgq := gamma_exp_moment q ha
      rw [← ofReal_integral_eq_lintegral_ofReal (hgq.1.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => by
          have : 0 ≤ σ := (mem_Ioi.mp hσ).le; positivity),
        integral_const_mul, hgq.2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hsplit : (∫⁻ t : ℝ, ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ)))) +
          ENNReal.ofReal (2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))))) =
        (∫⁻ t : ℝ, ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ))))) +
        (∫⁻ t : ℝ, ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))))) := by
      obtain ⟨g1, hg1, h1ae⟩ := hm1
      have h1_ae_t := Measure.ae_ae_of_ae_prod h1ae
      have hm1_t : ∀ᵐ t ∂volume, AEMeasurable (fun σ =>
          ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ)))))
          (volume.restrict (Ioi 0)) := by
        filter_upwards [h1_ae_t] with t ht
        exact (hg1.comp measurable_prodMk_left).aemeasurable.congr (Filter.EventuallyEq.symm ht)
      have hae_add : (fun t => ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ)))) +
          ENNReal.ofReal (2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))))) =ᵐ[volume]
          fun t => (∫⁻ σ in Ioi (0 : ℝ),
            ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ))))) +
            (∫⁻ σ in Ioi (0 : ℝ),
            ENNReal.ofReal (2 ^ q * ((σ ^ q * Real.exp (-(a * σ))) * (Real.exp (σ₀ * |t + σ|) * G (t + σ))))) := by
        filter_upwards [hm1_t] with t h1
        exact lintegral_add_left' h1 _
      have hm1_outer : AEMeasurable (fun t : ℝ => ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (2 ^ q * (Real.exp (-(a * σ)) * (|t + σ| ^ q * Real.exp (σ₀ * |t + σ|) * G (t + σ))))) volume := by
        refine (hg1.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).aemeasurable.congr ?_
        filter_upwards [h1_ae_t] with t ht
        exact (lintegral_congr_ae ht).symm
      rw [lintegral_congr_ae hae_add, lintegral_add_left' hm1_outer]
    calc ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ q * Real.exp (σ₀ * |t|) * H t)
        ≤ ∫⁻ t : ℝ, ∫⁻ σ in Ioi (0 : ℝ),
            ENNReal.ofReal (|t| ^ q * Real.exp (σ₀ * |t|) * (Real.exp (-(2 * a * σ)) * G (t + σ))) :=
          lintegral_mono hstep1
      _ ≤ _ := hstep2
      _ = ENNReal.ofReal ((2 ^ q / a) * Mq) + ENNReal.ofReal ((2 ^ q * (q.factorial : ℝ) / a ^ (q + 1)) * M0) := by
          rw [hsplit, heval1, heval2]
      _ = ENNReal.ofReal B := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  -- Convert `lintegral ≤ ENNReal.ofReal B` into `Integrable` + `integral ≤ B`!
  have hint_H : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ₀ * |t|) * H t) := by
    refine ⟨hf_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t : ℝ => ‖|t| ^ q * Real.exp (σ₀ * |t|) * H t‖ₑ) =
        fun t => ENNReal.ofReal (|t| ^ q * Real.exp (σ₀ * |t|) * H t) := by
      funext t
      rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos _).le) (hH_nn t))]
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint_H, ?_⟩
  have hof : ENNReal.ofReal (∫ t : ℝ, |t| ^ q * Real.exp (σ₀ * |t|) * H t) ≤ ENNReal.ofReal B := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_H
      (ae_of_all _ fun t => mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos _).le) (hH_nn t))]
    exact hlint
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hof

namespace Need

/-- **Prepared-input operator-norm kernel bounds (`ambientkernelv4:rawprep`, `ambientkernelv4:k`,
`filteredkernelv4:prepared-L1` via `artificialv4:fullkernel`, paper lines 26379–26393)**:
at each profile `β ≥ β₀`, there exist nonnegative pointwise envelopes `kY, kX : ℝ → ℝ`
controlling `S.augYNorm C.M (S.splitKernel τ (g, 0))` and `‖(S.splitKernel τ (g, 0)).1‖`
for all measurable prepared inputs `g`, with weighted exponential moments
`M_q(kY) ≤ N_q(a) / (P a^q)` and `M_q(kX) ≤ N_q(a) / (√P a^q)`. -/
def artificialv4_opnorm_kernel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (β₀ : ℝ) (NqFam : ℕ → PosPoly), 0 < σ ∧ βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ
      ∃ (kY kX : ℝ → ℝ),
        (∀ τ, 0 ≤ kY τ ∧ 0 ≤ kX τ) ∧
        (∀ q : ℕ,
          Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kY τ) ∧
          Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) ∧
          (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kY τ) ≤ (NqFam q).eval a / (P * a ^ q) ∧
          (∫ τ : ℝ, |τ| ^ q * Real.exp (σ * a * |τ|) * kX τ) ≤ (NqFam q).eval a / (√P * a ^ q)) ∧
        ∀ (τ : ℝ) (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          IsPrepFinite P C.Jsp C.Kout gu gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          S.augYNorm C.M (S.splitKernel τ (g, 0)) ≤ kY τ * prepFnNorm a P C.H C.Jsp C.Kout gu gv ∧
          ‖(S.splitKernel τ (g, 0)).1‖ ≤ kX τ * prepFnNorm a P C.H C.Jsp C.Kout gu gv

/-- **Central modal pairings with `F_a` and `𝒢^{in}` column bounds (`centralspacev4:pinpair`,
`mixedsourcev4:modalobservation`, `ampparamv4:domain`, `centralgraphv4:rows`,
paper lines 19867–19874, 26370–26371, 26407–26412)**:
for `i ∈ centralModes`:
- `‖S.psi i (refColAt ν β a)‖ ≤ N(a) μ P`,
- `|S.pinCoeff i| ≤ N(a) / P`,
- `prepFnNorm a P C.H C.Jsp C.Kin (S.phiU i / √P) (S.phiV i / √P) ≤ N(a)`,
- continuity in `β` of `ψ_i(β)(F_a(β))` in `ℝ` and `φ_i(β)` in `H2Space a_s`. -/
def centralspacev4_Fa_rows {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧
    (∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      ∀ i ∈ centralModes,
        ‖S.psi i (refColAt ν β a)‖ ≤ N.eval a * μ * P ∧
        |S.pinCoeff i| ≤ N.eval a / P ∧
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => S.phiU i x / √P) (fun x => S.phiV i x / √P) ≤ N.eval a) ∧
    (∀ i ∈ centralModes,
      ContinuousOn (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i (refFaU ν β') (refFaV ν β') else 0) (Ici β₀) ∧
      ∀ βs ≥ β₀,
        let as := refA ν βs
        ContinuousOn (fun β' => if h : βmin ≤ β' then
          ((R10.toLpOU as (fun x => ((PF.five β' h).phiU i x : ℂ)),
            R10.toLpOU as (fun x => ((PF.five β' h).phiV i x : ℂ))) : H2Space as) else 0) (Ici β₀))

/-- **Nearby `F_a` difference in the output prepared norm (`geomprepv4:prepared`,
`mixedsourcev4:gaussian`, `mixedsourcev4:cuts`, paper lines 26395–26399)**:
for nearby profiles `βs, β₁, β₂ ≥ β₀` with `|a(βs) - a(β₁)| ≤ 1` and `|a(βs) - a(β₂)| ≤ 1`,
`prepFnNorm a_s P_s C.H C.Jsp C.Kout (refFaU β₂ - refFaU β₁) (refFaV β₂ - refFaV β₁) ≤ N(a_s) |log β₂ - log β₁| P_s²`. -/
def geomprepv4_Fa_diff (ν : ℝ) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), 1 < β₀ ∧
    ∀ βs β₁ β₂ : ℝ, β₀ ≤ βs → β₀ ≤ β₁ → β₀ ≤ β₂ →
      |refA ν βs - refA ν β₁| ≤ 1 → |refA ν βs - refA ν β₂| ≤ 1 →
      prepFnNorm (refA ν βs) (refP ν βs) C.H C.Jsp C.Kout
          (fun x => refFaU ν β₂ x - refFaU ν β₁ x) (fun x => refFaV ν β₂ x - refFaV ν β₁ x) ≤
        N.eval (refA ν βs) * |Real.log β₂ - Real.log β₁| * (refP ν βs) ^ 2

end Need

/-! ### 4. #32 Lemma `fimiv7:Farow` (`fimiv7_Farow_of`) -/

/-- Any measurable `f : ℝ → ℝ` with polynomial growth `|f x| ≤ M * (1 + x)^k` on `[0, ∞)` is in
`L²(ouMeasure a)` (for `a > 0`). -/
lemma memLp_ouMeasure_of_poly_bound {a M : ℝ} (ha : 0 < a) (k : ℕ) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bd : ∀ x ≥ 0, |f x| ≤ M * (1 + x) ^ k) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  have hM_nn : 0 ≤ M := by
    have := hf_bd 0 le_rfl; simp at this; exact le_trans (abs_nonneg _) this
  have hsq_int : IntegrableOn (fun x : ℝ => (M * (1 + x) ^ k) ^ 2 * gw a x) (Ioi 0) := by
    have hrew : (fun x : ℝ => (M * (1 + x) ^ k) ^ 2 * gw a x) =
        fun x => M ^ 2 * ((1 + x) ^ ((2 * k : ℕ) : ℝ) * gw a x) := by
      funext x; rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm k 2]; ring
    rw [hrew]
    exact (integrableOn_poly_gw' (Nat.cast_nonneg (2 * k)) ha).const_mul (M ^ 2)
  have hmem : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
    have h_aesm : AEStronglyMeasurable (fun x => (f x : ℂ)) (ouMeasure a) :=
      (Complex.continuous_ofReal.measurable.comp hf_meas).aestronglyMeasurable
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) ENNReal.ofNat_ne_top h_aesm]
    simp only [ENNReal.toReal_ofNat]
    have hle : (∫⁻ x, ‖(f x : ℂ)‖ₑ ^ (2 : ℝ) ∂ouMeasure a) ≤
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((M * (1 + x) ^ k) ^ 2 * gw a x) := by
      have hm_w : AEMeasurable (fun x => ENNReal.ofReal (ouW a x)) (volume.restrict (Ioi (0 : ℝ))) :=
        (ENNReal.measurable_ofReal.comp (continuous_ouW a).measurable).aemeasurable
      have hm_f : AEMeasurable (fun x => ‖(f x : ℂ)‖ₑ ^ (2 : ℝ)) (volume.restrict (Ioi (0 : ℝ))) :=
        ((Complex.continuous_ofReal.measurable.comp hf_meas).eNorm.pow_const _).aemeasurable
      rw [ouMeasure, lintegral_withDensity_eq_lintegral_mul₀ hm_w hm_f]
      refine setLIntegral_mono_ae' measurableSet_Ioi ?_
      filter_upwards with x hx
      have hx_nn : 0 ≤ x := (mem_Ioi.mp hx).le
      have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
      dsimp only [Pi.mul_apply]
      rw [hgw, ENNReal.ofReal_mul (sq_nonneg _), mul_comm (ENNReal.ofReal ((M * (1 + x) ^ k) ^ 2))]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [abs_nonneg (f x), hf_bd x hx_nn]) (hf_bd x hx_nn))
    exact lt_of_le_of_lt hle (by
      rw [← ofReal_integral_eq_lintegral_ofReal hsq_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      exact ENNReal.ofReal_lt_top)
  exact hmem

/-- Helper: `MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)` implies `IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0)`. -/
lemma integrableOn_sq_mul_gw_of_memLp {a : ℝ} {f : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)) :
    IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) := by
  have h1 : Integrable (fun x => ‖(f x : ℂ)‖ ^ 2) (ouMeasure a) := hf.norm.integrable_sq
  have hm_w : Measurable (fun x => ENNReal.ofReal (ouW a x)) :=
    ENNReal.measurable_ofReal.comp (continuous_ouW a).measurable
  rw [ouMeasure, integrable_withDensity_iff hm_w (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
  have h1' : IntegrableOn (fun x => ‖(f x : ℂ)‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) :=
    ⟨h1.1, h1.2⟩
  refine h1'.congr_fun (fun x _ => ?_) measurableSet_Ioi
  have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
  have hnn : 0 ≤ ouW a x := by rw [hgw]; exact (gw_pos a x).le
  dsimp only
  rw [ENNReal.toReal_ofReal hnn, hgw, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Helper: `MemLp (fun x => (f x : ℂ)) 2 (ouMeasure (a / 2))` implies `IntegrableOn (fun x => f x ^ 2 * gwHalf a x) (Ioi 0)`. -/
lemma integrableOn_sq_mul_gwHalf_of_memLp {a : ℝ} {f : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure (a / 2))) :
    IntegrableOn (fun x => f x ^ 2 * gwHalf a x) (Ioi 0) := by
  refine (integrableOn_sq_mul_gw_of_memLp hf).congr_fun (fun x _ => ?_) measurableSet_Ioi
  have hgw : gw (a / 2) x = gwHalf a x := by unfold gw gwHalf; ring_nf
  dsimp only
  rw [hgw]

/-- Helper: `x2Norm a u v ≤ √(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2)` whenever `u² gwHalf` and `v² gwHalf` are integrable. -/
lemma x2Norm_le_xTildeNorm_pair {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => u x ^ 2 * gwHalf a x) (Ioi 0))
    (hv : IntegrableOn (fun x => v x ^ 2 * gwHalf a x) (Ioi 0)) :
    x2Norm a u v ≤ √(xTildeNorm a u ^ 2 + xTildeNorm a v ^ 2) := by
  have hgw_le : ∀ x : ℝ, gw a x ≤ gwHalf a x := fun x => by
    unfold gw gwHalf
    apply Real.exp_le_exp.mpr
    have : 0 ≤ a * x ^ 2 := mul_nonneg ha.le (sq_nonneg x)
    linarith only [this]
  have h1_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have h2_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), v x ^ 2 * gwHalf a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsum_int : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gwHalf a x) (Ioi 0) := by
    have heq : (fun x => (u x ^ 2 + v x ^ 2) * gwHalf a x) =
        fun x => u x ^ 2 * gwHalf a x + v x ^ 2 * gwHalf a x := by funext x; ring
    rw [heq]; exact hu.add hv
  have hdom_int : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := by
    refine hsum_int.mono' ?_ (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
      exact mul_le_mul_of_nonneg_left (hgw_le x) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hrew : (fun x => (u x ^ 2 + v x ^ 2) * gw a x) =
        fun x => (gw a x / gwHalf a x) * ((u x ^ 2 + v x ^ 2) * gwHalf a x) := by
      funext x
      have hne : gwHalf a x ≠ 0 := by unfold gwHalf; exact (Real.exp_pos _).ne'
      field_simp [hne]
    rw [hrew]
    have hcont : Continuous (fun x => gw a x / gwHalf a x) :=
      (Real.continuous_exp.comp (by fun_prop)).div (Real.continuous_exp.comp (by fun_prop)) fun x => (Real.exp_pos _).ne'
    exact hcont.aestronglyMeasurable.mul hsum_int.aestronglyMeasurable
  unfold x2Norm xTildeNorm
  rw [Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn, ← integral_add hu hv]
  refine Real.sqrt_le_sqrt (setIntegral_mono_on hdom_int (hu.add hv) measurableSet_Ioi fun x _ => ?_)
  calc (u x ^ 2 + v x ^ 2) * gw a x
      ≤ (u x ^ 2 + v x ^ 2) * gwHalf a x := mul_le_mul_of_nonneg_left (hgw_le x) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = u x ^ 2 * gwHalf a x + v x ^ 2 * gwHalf a x := by ring

/-- Helper: `S.splitKernel τ` is `ℂ`-linear in its second argument. -/
private lemma splitKernel_linear {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (u : ℝ) (c : ℂ) (x y : AugSpace a) :
    S.splitKernel u (x + y) = S.splitKernel u x + S.splitKernel u y ∧
    S.splitKernel u (x - y) = S.splitKernel u x - S.splitKernel u y ∧
    S.splitKernel u (c • x) = c • S.splitKernel u x := by
  unfold FiveModeData.splitKernel
  split_ifs with h1 h2
  · exact ⟨by rw [map_add, map_add], by rw [map_sub, map_sub], by rw [map_smul, map_smul]⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hsum : (∑ j ∈ unstableModes, ((Real.exp (S.eig j * u) : ℝ) : ℂ) • (S.PsiAug j (x + y) • S.PhiAug j)) =
          (∑ j ∈ unstableModes, ((Real.exp (S.eig j * u) : ℝ) : ℂ) • (S.PsiAug j x • S.PhiAug j)) +
          (∑ j ∈ unstableModes, ((Real.exp (S.eig j * u) : ℝ) : ℂ) • (S.PsiAug j y • S.PhiAug j)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_smul, smul_add]
      rw [hsum]; abel
    · have hsum : (∑ j ∈ unstableModes, ((Real.exp (S.eig j * u) : ℝ) : ℂ) • (S.PsiAug j (x - y) • S.PhiAug j)) =
          (∑ j ∈ unstableModes, ((Real.exp (S.eig j * u) : ℝ) : ℂ) • (S.PsiAug j x • S.PhiAug j)) -
          (∑ j ∈ unstableModes, ((Real.exp (S.eig j * u) : ℝ) : ℂ) • (S.PsiAug j y • S.PhiAug j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [map_sub, sub_smul, smul_sub]
      rw [hsum]; abel
    · rw [smul_neg]; congr 1; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_smul, smul_smul, smul_smul]; congr 1; ring
  · exact ⟨by simp, by simp, by simp⟩

/-- Helper: `ouRep ha (u - v) x = ouRep ha u x - ouRep ha v x` on `x ≥ 0`. -/
private lemma ouRep_sub_of_pair {a : ℝ} (ha : 0 < a) {u v : HSpace a}
    (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (u - v) x = ouRep ha u x - ouRep ha v x := by
  have hneg : (-v) ∈ formDomain ha := by simpa using smul_mem_formDomain ha (-1 : ℂ) hv
  rw [sub_eq_add_neg, ouRep_add_of_mem ha hu hneg (add_mem_formDomain ha hu hneg) hx]
  have hsm := ouRep_smul_of_mem ha (-1 : ℂ) hv (smul_mem_formDomain ha (-1 : ℂ) hv) hx
  simp only [neg_one_smul] at hsm
  rw [hsm]; ring

/-- Measurability of `refFaU ν β` and `refFaV ν β` on `ℝ` for large `β` (from `profile_continuousOn_eventually`). -/
lemma refFa_measurable_eventually {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ β ≥ β₀, Measurable (refFaU ν β) ∧ Measurable (refFaV ν β) := by
  obtain ⟨βc, hβc, hc⟩ := profile_continuousOn_eventually hν1 hν2
  refine ⟨βc, hβc, fun β hβ => ?_⟩
  obtain ⟨_, _, hcu, hcv⟩ := hc β hβ
  have heven_u : refFaU ν β = fun x => refFaU ν β |x| := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · have hlt : x < 0 := not_le.mp hx
      rw [abs_of_neg hlt]
      simp [refFaU, profF', hx, le_of_lt (neg_pos.mpr hlt)]
  have heven_v : refFaV ν β = fun x => refFaV ν β |x| := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · have hlt : x < 0 := not_le.mp hx
      rw [abs_of_neg hlt]
      simp [refFaV, profW', hx, le_of_lt (neg_pos.mpr hlt)]
  exact ⟨(by rw [heven_u]; exact (hcu.comp_continuous continuous_abs fun x => abs_nonneg x).measurable),
    (by rw [heven_v]; exact (hcv.comp_continuous continuous_abs fun x => abs_nonneg x).measurable)⟩

/-- Abstract-`D, S` core for **Part 1 of #32 `fimiv7:Farow`** (algebraic, resolvent, and multiplier
identities `(fimiv7:Faresolvent)`–`(fimiv7:Famultipliers)`), plus the exact augmented operator action
on `(Fa, 0)`. -/
private lemma fimiv7_Farow_part1_core {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hP_pos : 0 < refP ν β)
    (hLFa : D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
      ((2 * a : ℝ) : ℂ) • refColAt ν β a +
      ((2 * refMu ν β : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0))
    (hell_Fa : S.ellCLM (refColAt ν β a) = 1)
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ)))
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * Complex.I ∈ nonEig S.augLinOp) :
    let P := refP ν β
    let μ := refMu ν β
    let Fa := refColAt ν β a
    let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
    let DF : H2Space a := ((2 * μ : ℝ) : ℂ) • F0 -
      ∑ i ∈ centralModes, (((S.eig i + a : ℝ) : ℂ) * S.psi i Fa) • (S.phi i : H2Space a)
    S.artOp ⟨Fa, S.hFa_dom⟩ = ((2 * a : ℝ) : ℂ) • Fa + DF ∧
    S.augLinOp ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩ =
      ((2 * a : ℝ) : ℂ) • (Fa, (0 : ℂ)) + (P : ℂ) • (-Fa, (1 : ℂ)) + (DF, (0 : ℂ)) ∧
    ∀ (ξ : ℝ),
      let z : ℂ := Complex.I * (ξ : ℂ)
      let RAg := fun g : H2Space a => (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • Fa
      RAg Fa = (z - (2 * a : ℂ))⁻¹ • (Fa + RAg DF) ∧
      S.resB z (Fa, 0) =
        ((z / ((z + (P : ℂ)) * (z - (2 * a : ℂ)))) • Fa,
         (P : ℂ) / ((z + (P : ℂ)) * (z - (2 * a : ℂ)))) +
        (z - (2 * a : ℂ))⁻¹ • S.resB z (DF, 0) := by
  intro P μ Fa F0 DF
  have ha_pos : 0 < a := D.ha
  -- 1. Compute `S.artOp ⟨Fa, S.hFa_dom⟩` via `SemigroupReal.artificialLin_apply`
  have hart_Fa : S.artOp ⟨Fa, S.hFa_dom⟩ = ((2 * a : ℝ) : ℂ) • Fa + DF := by
    obtain ⟨hQ, hEq⟩ := SemigroupReal.artificialLin_apply (coupled_isSectorial D)
      S.hcentralRad_pos S.hcentralCirc (a : ℂ) ⟨Fa, S.hFa_dom⟩
    have hPc : rieszP D.res 0 S.centralRad Fa =
        S.psi .weak Fa • (S.phi .weak : H2Space a) + S.psi .amp Fa • (S.phi .amp : H2Space a) :=
      fiveMode_projCentral_apply S Fa
    have hQeq : (⟨(1 - rieszP D.res 0 S.centralRad) Fa, hQ⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
        ⟨Fa, S.hFa_dom⟩ - S.psi .weak Fa • S.phi .weak - S.psi .amp Fa • S.phi .amp := by
      ext1; simp only [Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub, Pi.sub_apply,
        one_apply_eq_self, hPc]; abel
    have hsum_c : ∑ i ∈ centralModes, (((S.eig i + a : ℝ) : ℂ) * S.psi i Fa) • (S.phi i : H2Space a) =
        (((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa) • (S.phi .weak : H2Space a) +
        (((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa) • (S.phi .amp : H2Space a) := by
      have hc : centralModes = ({.weak, .amp} : Finset ModeIdx) := rfl
      rw [hc, Finset.sum_pair (by decide)]
    show SemigroupReal.artificialLin D.linOp D.res 0 S.centralRad (a : ℂ) ⟨Fa, S.hFa_dom⟩ = _
    rw [hEq, hQeq, map_sub, map_sub, map_smul, map_smul, hLFa, S.hphi_eig .weak, S.hphi_eig .amp, hPc]
    dsimp only [DF]; rw [hsum_c]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, add_smul, smul_add, smul_smul]
    rw [mul_comm (S.psi .weak Fa) (S.eig .weak : ℂ), mul_comm (S.psi .amp Fa) (S.eig .amp : ℂ)]
    abel
  -- 2. Compute `S.augLinOp ⟨(Fa, 0), _⟩`
  have haug_Fa : S.augLinOp ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩ =
      ((2 * a : ℝ) : ℂ) • (Fa, (0 : ℂ)) + (P : ℂ) • (-Fa, (1 : ℂ)) + (DF, (0 : ℂ)) := by
    have h1 := SemigroupReal.frozenBComplex_apply S.artOp S.ellCLM ⟨Fa, S.hFa_dom⟩ (P : ℂ)
      ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩
    show SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨Fa, S.hFa_dom⟩ (P : ℂ) ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩ = _
    rw [h1]
    have hsub : (⟨Fa + (0 : ℂ) • Fa, by simpa using S.hFa_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
        ⟨Fa, S.hFa_dom⟩ := by ext1; simp
    refine Prod.ext ?_ ?_
    · change S.artOp ⟨Fa + (0 : ℂ) • Fa, _⟩ - ((P : ℂ) * S.ellCLM Fa) • Fa = _
      rw [hsub, hart_Fa, hell_Fa, mul_one]
      simp only [Prod.fst_add, Prod.smul_fst, smul_neg]
      abel
    · change (P : ℂ) * S.ellCLM Fa = _
      rw [hell_Fa]; simp
  refine ⟨hart_Fa, haug_Fa, fun ξ => ?_⟩
  intro z RAg
  have hz_mem : z ∈ nonEig S.augLinOp := by
    have h1 : z = (ξ : ℂ) * Complex.I := by dsimp only [z]; ring
    rw [h1]; exact himag ξ
  have hz_re : z.re = 0 := by simp [z]
  have hz2a_ne : z - (2 * a : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hz_re] at this; linarith only [this, ha_pos]
  have hzP_ne : z + (P : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hz_re] at this; linarith only [this, hP_pos]
  -- Apply `S.hresB.resolvent.left z hz_mem` to `(-Fa, 1)` and `(Fa, 0)`!
  obtain ⟨hdomF, hF_eig⟩ := hFa_eig
  have hres_pair : S.resB z (-Fa, (1 : ℂ)) = (z + (P : ℂ))⁻¹ • (-Fa, (1 : ℂ)) := by
    have hleft := S.hresB.resolvent.left z hz_mem ⟨(-Fa, 1), hdomF⟩
    have hlhs : z • ((-Fa, (1 : ℂ)) : AugSpace a) - S.augLinOp ⟨(-Fa, 1), hdomF⟩ =
        (z + (P : ℂ)) • (-Fa, (1 : ℂ)) := by
      rw [hF_eig, neg_smul, sub_neg_eq_add, ← add_smul]
    rw [hlhs, map_smul] at hleft
    calc S.resB z (-Fa, (1 : ℂ))
        = (z + (P : ℂ))⁻¹ • ((z + (P : ℂ)) • S.resB z (-Fa, (1 : ℂ))) := by
          rw [smul_smul, inv_mul_cancel₀ hzP_ne, one_smul]
      _ = (z + (P : ℂ))⁻¹ • (-Fa, (1 : ℂ)) := by rw [hleft]
  have hres_Fa : S.resB z (Fa, 0) =
      ((z / ((z + (P : ℂ)) * (z - (2 * a : ℂ)))) • Fa,
       (P : ℂ) / ((z + (P : ℂ)) * (z - (2 * a : ℂ)))) +
      (z - (2 * a : ℂ))⁻¹ • S.resB z (DF, 0) := by
    have hleft := S.hresB.resolvent.left z hz_mem ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩
    have hlhs : z • ((Fa, (0 : ℂ)) : AugSpace a) - S.augLinOp ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩ =
        (z - (2 * a : ℂ)) • (Fa, (0 : ℂ)) - (P : ℂ) • (-Fa, (1 : ℂ)) - (DF, (0 : ℂ)) := by
      rw [haug_Fa, sub_smul]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; abel
    rw [hlhs, map_sub, map_sub, map_smul, map_smul, hres_pair] at hleft
    have hmul : (z - (2 * a : ℂ)) • S.resB z (Fa, 0) =
        (Fa, (0 : ℂ)) + (P : ℂ) • ((z + (P : ℂ))⁻¹ • (-Fa, (1 : ℂ))) + S.resB z (DF, 0) := by
      have h1 : (z - (2 * a : ℂ)) • S.resB z (Fa, 0) - (P : ℂ) • ((z + (P : ℂ))⁻¹ • (-Fa, (1 : ℂ))) =
          (Fa, (0 : ℂ)) + S.resB z (DF, 0) := eq_add_of_sub_eq hleft
      have h2 : (z - (2 * a : ℂ)) • S.resB z (Fa, 0) =
          (Fa, (0 : ℂ)) + S.resB z (DF, 0) + (P : ℂ) • ((z + (P : ℂ))⁻¹ • (-Fa, (1 : ℂ))) :=
        eq_add_of_sub_eq h1
      rw [h2]; abel
    have hdiv : S.resB z (Fa, 0) =
        (z - (2 * a : ℂ))⁻¹ • ((Fa, (0 : ℂ)) + (P : ℂ) • ((z + (P : ℂ))⁻¹ • (-Fa, (1 : ℂ)))) +
        (z - (2 * a : ℂ))⁻¹ • S.resB z (DF, 0) := by
      calc S.resB z (Fa, 0)
          = (z - (2 * a : ℂ))⁻¹ • ((z - (2 * a : ℂ)) • S.resB z (Fa, 0)) := by
            rw [smul_smul, inv_mul_cancel₀ hz2a_ne, one_smul]
        _ = (z - (2 * a : ℂ))⁻¹ • (((Fa, (0 : ℂ)) + (P : ℂ) • ((z + (P : ℂ))⁻¹ • (-Fa, (1 : ℂ)))) + S.resB z (DF, 0)) := by
            rw [hmul]
        _ = _ := smul_add _ _ _
    rw [hdiv]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_add, smul_neg, smul_smul]
      rw [← sub_eq_add_neg]
      conv_lhs => arg 2; arg 1; rw [← one_smul ℂ Fa]
      rw [← sub_smul, smul_smul]
      congr 1; field_simp [hzP_ne, hz2a_ne]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_one, zero_add]
      field_simp [hzP_ne, hz2a_ne]
  refine ⟨?_, hres_Fa⟩
  dsimp only [RAg]
  rw [hres_Fa]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_smul, smul_add]
  have hc1 : (z / ((z + (P : ℂ)) * (z - (2 * a : ℂ)))) • Fa +
      ((P : ℂ) / ((z + (P : ℂ)) * (z - (2 * a : ℂ)))) • Fa = (z - (2 * a : ℂ))⁻¹ • Fa := by
    rw [← add_smul]; congr 1; field_simp [hzP_ne, hz2a_ne]
  rw [← add_assoc, add_right_comm _ ((z - (2 * a : ℂ))⁻¹ • (S.resB z (DF, 0)).1), hc1, smul_smul]
  abel

set_option maxHeartbeats 600000 in
/-- Abstract-`D, S` exact time-domain formula for `S.splitKernel t (Fa, 0)` at every `t ≠ 0`
(via `SemigroupReal.causal_A8_of_riesz` for `t ≥ 0` and exact unstable-mode FTC for `t < 0`). -/
private lemma fimiv7_Farow_splitKernel_formula {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {c₁ : ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hcirc : sphere c₁ r₁ ⊆ nonEig S.augLinOp)
    (hspec_out : ∀ z : ℂ, -(a / 64) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp)
    (hPiB_eq : rieszP S.resB c₁ r₁ = S.projUnstable)
    (hP_pos : 0 < refP ν β)
    (DF : H2Space a)
    (haug_Fa : S.augLinOp ⟨(refColAt ν β a, 0), ⟨S.hFa_dom, trivial⟩⟩ =
      ((2 * a : ℝ) : ℂ) • (refColAt ν β a, (0 : ℂ)) +
      (refP ν β : ℂ) • (-(refColAt ν β a), (1 : ℂ)) + (DF, (0 : ℂ)))
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ)))
    (hspec_unst : ∀ j ∈ unstableModes,
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      (∀ W k, S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a))) :
    let P := refP ν β
    let Fa := refColAt ν β a
    ∀ t : ℝ, t ≠ 0 →
      IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) (Ioi 0) ∧
      (0 < t → S.splitKernel t (Fa, 0) =
        (P * Real.exp (-(P * t)) / (2 * a + P)) • (Fa, (-1 : ℂ)) -
        ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) ∧
      (t < 0 → S.splitKernel t (Fa, 0) =
        -(Real.exp (2 * a * t) • (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ))) -
        ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) := by
  intro P Fa
  have ha_pos : 0 < a := D.ha
  have h2a_gt : -(a / 64) < 2 * a := by linarith only [ha_pos]
  have haP : 0 < 2 * a + P := by linarith only [ha_pos, hP_pos]
  have hDense : Dense (SemigroupReal.augDom D.ha : Set (AugSpace a)) :=
    SemigroupReal.dense_prod_submodule (SemigroupReal.coupledDomain_dense D.ha) dense_univ
  obtain ⟨hdomF, hF_eig⟩ := hFa_eig
  have hPsi_pair : ∀ j ∈ unstableModes, S.PsiAug j (-Fa, (1 : ℂ)) = 0 := fun j hj => by
    rw [(hspec_unst j hj).2, map_neg, one_mul, neg_add_cancel]
  have hw_ker : rieszP S.resB c₁ r₁ (-Fa, (1 : ℂ)) = 0 := by
    rw [hPiB_eq]; unfold FiveModeData.projUnstable
    rw [sum_apply]
    exact Finset.sum_eq_zero fun j hj => by
      change S.PsiAug j (-Fa, (1 : ℂ)) • S.PhiAug j = 0
      rw [hPsi_pair j hj, zero_smul]
  have hy_alg : ((2 * a : ℝ) : ℂ) • ((Fa, (0 : ℂ)) : AugSpace a) -
      S.augLinOp ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩ =
      -(DF, (0 : ℂ)) + ((-P : ℝ) : ℂ) • (-Fa, (1 : ℂ)) := by
    rw [haug_Fa, Complex.ofReal_neg, neg_smul]; abel
  have hw_eig : S.augLinOp ⟨(-Fa, 1), hdomF⟩ = ((-P : ℝ) : ℂ) • (-Fa, (1 : ℂ)) := by
    rw [Complex.ofReal_neg]; exact hF_eig
  -- Apply `SemigroupReal.causal_A8_of_riesz` at arbitrary `τ ≥ 0`
  have hA8 : ∀ τ : ℝ, 0 ≤ τ →
      IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (DF, 0))) (Ioi 0) ∧
      S.augSemigroup τ (S.projStable (Fa, 0)) =
        (P * Real.exp (-(P * τ)) / (2 * a + P)) • (Fa, (-1 : ℂ)) -
        ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (DF, 0)) := by
    intro τ hτ
    have hbase := SemigroupReal.integrableOn_laplace_subspace_real S.hresB hr₁ hcirc hspec_out h2a_gt (DF, (0 : ℂ))
    have hint_pos : IntegrableOn (fun σ : ℝ =>
        Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (DF, 0))) (Ioi 0) := by
      have hcomp := (S.augSemigroup τ |>.restrictScalars ℝ).integrable_comp hbase
      refine hcomp.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
      show (S.augSemigroup τ |>.restrictScalars ℝ) (Real.exp (-(2 * a * σ)) •
          Sectorial.semigroup S.resB S.ωB S.θB σ ((1 - rieszP S.resB c₁ r₁) (DF, 0))) = _
      rw [map_smul]
      have hPs : (1 - rieszP S.resB c₁ r₁) (DF, (0 : ℂ)) = S.projStable (DF, 0) := by
        rw [hPiB_eq]; rfl
      rw [hPs]
      show Real.exp (-(2 * a * σ)) • ((Sectorial.semigroup S.resB S.ωB S.θB τ *
          Sectorial.semigroup S.resB S.ωB S.θB σ) (S.projStable (DF, 0))) = _
      rw [Sectorial.semigroup_mul S.hresB hτ (mem_Ioi.mp hσ).le]; rfl
    have hform := SemigroupReal.causal_A8_of_riesz S.hresB hDense hr₁ hcirc hspec_out h2a_gt haP hτ
      (r := ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩) (w := ⟨(-Fa, 1), hdomF⟩) (y₁ := -(DF, 0))
      hy_alg hw_ker hw_eig
    have hPs_eq : (1 - rieszP S.resB c₁ r₁) = S.projStable := by rw [hPiB_eq]; rfl
    rw [hPs_eq] at hform
    dsimp only at hform
    have hneg_int : (∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) •
        Sectorial.semigroup S.resB S.ωB S.θB (τ + σ) (S.projStable (-(DF, (0 : ℂ))))) =
        -(∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (DF, 0))) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
      simp only [map_neg, smul_neg]; rfl
    have hpair_smul : ((-P) * (Real.exp (-(P * τ)) / (2 * a + P))) • (-Fa, (1 : ℂ)) =
        (P * Real.exp (-(P * τ)) / (2 * a + P)) • (Fa, (-1 : ℂ)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, smul_neg, ← neg_smul]; congr 1; ring
      · simp only [Prod.smul_snd, Complex.real_smul, mul_one, mul_neg, ← Complex.ofReal_neg]
        congr 1; ring
    refine ⟨hint_pos, ?_⟩
    have hform' : S.augSemigroup τ (S.projStable (Fa, 0)) =
        (∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) •
          Sectorial.semigroup S.resB S.ωB S.θB (τ + σ) (S.projStable (-(DF, (0 : ℂ))))) +
        ((-P) * (Real.exp (-(P * τ)) / (2 * a + P))) • (-Fa, (1 : ℂ)) := hform
    rw [hform', hneg_int, hpair_smul]; abel
  -- Exact value of `∫ σ in Ioi 0, exp(-2a σ) • S.splitKernel σ (DF, 0)` from `τ = 0`
  have hI0_int : IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.splitKernel σ (DF, 0)) (Ioi 0) :=
    (hA8 0 le_rfl).1.congr_fun (fun σ hσ => by
      have hpos : 0 < σ := mem_Ioi.mp hσ
      unfold FiveModeData.splitKernel; simp only [zero_add, hpos, ↓reduceIte]) measurableSet_Ioi
  have hI0_eq : (∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.splitKernel σ (DF, 0)) =
      (P / (2 * a + P)) • (Fa, (-1 : ℂ)) - S.projStable (Fa, 0) := by
    have h0 := (hA8 0 le_rfl).2
    have hsem0 : S.augSemigroup 0 (S.projStable (Fa, 0)) = S.projStable (Fa, 0) :=
      congrFun (congrArg DFunLike.coe (Sectorial.semigroup_zero S.resB S.ωB S.θB)) _
    rw [hsem0] at h0
    have hint_eq : (∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.augSemigroup (0 + σ) (S.projStable (DF, 0))) =
        ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.splitKernel σ (DF, 0) :=
      setIntegral_congr_fun measurableSet_Ioi fun σ hσ => by
        have hpos : 0 < σ := mem_Ioi.mp hσ
        unfold FiveModeData.splitKernel; simp only [zero_add, hpos, ↓reduceIte]
    rw [hint_eq, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
    calc (∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.splitKernel σ (DF, 0))
        = (P / (2 * a + P)) • (Fa, (-1 : ℂ)) -
            ((P / (2 * a + P)) • (Fa, (-1 : ℂ)) - ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.splitKernel σ (DF, 0)) := by abel
      _ = (P / (2 * a + P)) • (Fa, (-1 : ℂ)) - S.projStable (Fa, 0) := by rw [← h0]
  -- Unstable mode eigen-pairing `S.PsiAug j (DF, 0) = (λ_j - 2a) * S.PsiAug j (Fa, 0)`
  have hPsi_DF : ∀ j ∈ unstableModes,
      S.PsiAug j (DF, 0) = ((S.eig j - 2 * a : ℝ) : ℂ) * S.PsiAug j (Fa, 0) := fun j hj => by
    have h1 := (hspec_unst j hj).1 ⟨(Fa, 0), ⟨S.hFa_dom, trivial⟩⟩
    rw [haug_Fa, map_add, map_add, map_smul, map_smul, hPsi_pair j hj, smul_zero, add_zero] at h1
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] at h1 ⊢
    linear_combination h1
  -- Now prove all 3 parts for arbitrary `t ≠ 0`
  intro t ht_ne
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · -- Case `t < 0`: split `Ioi 0` into `Ioo 0 (-t)` and `Ioi (-t)`!
    have hnt_pos : 0 < -t := neg_pos.mpr ht_neg
    have h1_int : IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) (Ioo 0 (-t)) := by
      have heq : EqOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0))
          (fun σ => -(∑ j ∈ unstableModes,
            (Real.exp (-(2 * a * σ)) * Real.exp (S.eig j * (t + σ))) • (S.PsiAug j (DF, 0) • S.PhiAug j)))
          (Ioo 0 (-t)) := fun σ hσ => by
        have hlt : t + σ < 0 := by linarith only [hσ.2]
        have hnot : ¬ (0 < t + σ) := not_lt.mpr hlt.le
        unfold FiveModeData.splitKernel
        simp only [hnot, hlt, ↓reduceIte, smul_neg, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.coe_algebraMap, algebraMap_smul, smul_smul]
      refine ContinuousOn.integrableOn_Icc (a := 0) (b := -t) ?_ |>.mono_set Ioo_subset_Icc_self |>.congr_fun
        (fun σ hσ => (heq hσ).symm) measurableSet_Ioo
      have hterm_c : ∀ j : ModeIdx, Continuous (fun σ : ℝ =>
          (Real.exp (-(2 * a * σ)) * Real.exp (S.eig j * (t + σ))) • (S.PsiAug j (DF, 0) • S.PhiAug j)) := fun j =>
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add continuous_id)))).smul continuous_const
      have hsum_c : Continuous (fun σ : ℝ => ∑ j ∈ unstableModes,
          (Real.exp (-(2 * a * σ)) * Real.exp (S.eig j * (t + σ))) • (S.PsiAug j (DF, 0) • S.PhiAug j)) := by
        have hun : unstableModes = ({.frame1, .frame2, .fast} : Finset ModeIdx) := rfl
        simp_rw [hun, Finset.sum_insert (by decide : ModeIdx.frame1 ∉ ({.frame2, .fast} : Finset ModeIdx)),
          Finset.sum_pair (by decide : ModeIdx.frame2 ≠ .fast)]
        exact (hterm_c .frame1).add ((hterm_c .frame2).add (hterm_c .fast))
      exact hsum_c.neg.continuousOn
    have h2_int : IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) (Ioi (-t)) := by
      have hshift : IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * (t + σ))) • S.splitKernel (t + σ) (DF, 0)) (Ioi (-t)) := by
        have := (measurePreserving_add_left (volume : Measure ℝ) t).integrableOn_comp_preimage
          (MeasurableEquiv.addLeft t).measurableEmbedding (s := Ioi (0 : ℝ))
          (f := fun u => Real.exp (-(2 * a * u)) • S.splitKernel u (DF, 0))
        have hpre : (fun σ => t + σ) ⁻¹' Ioi (0 : ℝ) = Ioi (-t) := by ext σ; simp [neg_lt_iff_pos_add]
        rw [hpre] at this
        exact this.mpr hI0_int
      have hrew : EqOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0))
          (fun σ => Real.exp (2 * a * t) • (Real.exp (-(2 * a * (t + σ))) • S.splitKernel (t + σ) (DF, 0))) (Ioi (-t)) :=
        fun σ _ => by dsimp only; rw [smul_smul, ← Real.exp_add]; congr 2; ring
      exact IntegrableOn.congr_fun (Integrable.smul (Real.exp (2 * a * t)) hshift)
        (fun σ hσ => (hrew hσ).symm) measurableSet_Ioi
    have hIoi_ae : Ioi (0 : ℝ) =ᵐ[volume] Ioo 0 (-t) ∪ Ioi (-t) := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : Ioi (0 : ℝ) \ (Ioo 0 (-t) ∪ Ioi (-t)) ⊆ {-t} := fun σ ⟨h1, h2⟩ => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact h2 (Or.inl ⟨h1, hlt⟩)
          · exact h2 (Or.inr hgt)
        exact measure_mono_null hsub (by simp)
      · have hemp : (Ioo 0 (-t) ∪ Ioi (-t)) \ Ioi (0 : ℝ) = ∅ := by
          ext σ; simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioi, mem_empty_iff_false, iff_false, not_and, not_not]
          rintro (⟨h1, _⟩ | h2)
          · exact h1
          · linarith only [h2, hnt_pos]
        rw [hemp, measure_empty]
    have htot_int : IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) (Ioi 0) :=
      (h1_int.union h2_int).congr_set_ae hIoi_ae
    refine ⟨htot_int, fun hbad => absurd hbad (not_lt.mpr ht_neg.le), fun _ => ?_⟩
    have hsplit_int : (∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) =
        (∫ σ in Ioo 0 (-t), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) +
        (∫ σ in Ioi (-t), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) := by
      rw [setIntegral_congr_set hIoi_ae,
        setIntegral_union (Set.disjoint_left.mpr fun σ h1 h2 => not_lt.mpr (mem_Ioo.mp h1).2.le (mem_Ioi.mp h2)) measurableSet_Ioi h1_int h2_int]
    -- Evaluate first integral over `Ioo 0 (-t)` by exact FTC!
    have hpart1 : (∫ σ in Ioo 0 (-t), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) =
        -(Real.exp (2 * a * t) • S.projUnstable (Fa, 0)) - S.splitKernel t (Fa, 0) := by
      have hterm_int : ∀ j : ModeIdx, IntegrableOn (fun σ : ℝ =>
          (Real.exp (S.eig j * t) * ((S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ))) •
            (S.PsiAug j (Fa, 0) • S.PhiAug j)) (Ioo 0 (-t)) := fun j =>
        ((Continuous.smul (continuous_const.mul (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))) continuous_const).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
      have hun : unstableModes = ({.frame1, .frame2, .fast} : Finset ModeIdx) := rfl
      have hcongr : (∫ σ in Ioo 0 (-t), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) =
          -(∑ j ∈ unstableModes, ∫ σ in Ioo 0 (-t),
            (Real.exp (S.eig j * t) * ((S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ))) •
              (S.PsiAug j (Fa, 0) • S.PhiAug j)) := by
        have hsum_int : (∑ j ∈ unstableModes, ∫ σ in Ioo 0 (-t),
            (Real.exp (S.eig j * t) * ((S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ))) •
              (S.PsiAug j (Fa, 0) • S.PhiAug j)) =
            ∫ σ in Ioo 0 (-t), ∑ j ∈ unstableModes,
              (Real.exp (S.eig j * t) * ((S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ))) •
                (S.PsiAug j (Fa, 0) • S.PhiAug j) := by
          simp_rw [hun, Finset.sum_insert (by decide : ModeIdx.frame1 ∉ ({.frame2, .fast} : Finset ModeIdx)),
            Finset.sum_pair (by decide : ModeIdx.frame2 ≠ .fast)]
          have h23 : IntegrableOn (fun σ : ℝ =>
              (Real.exp (S.eig .frame2 * t) * ((S.eig .frame2 - 2 * a) * Real.exp ((S.eig .frame2 - 2 * a) * σ))) •
                (S.PsiAug .frame2 (Fa, 0) • S.PhiAug .frame2) +
              (Real.exp (S.eig .fast * t) * ((S.eig .fast - 2 * a) * Real.exp ((S.eig .fast - 2 * a) * σ))) •
                (S.PsiAug .fast (Fa, 0) • S.PhiAug .fast)) (Ioo 0 (-t)) :=
            (hterm_int .frame2).add (hterm_int .fast)
          rw [← integral_add (hterm_int .frame2) (hterm_int .fast), ← integral_add (hterm_int .frame1) h23]
        rw [hsum_int, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
        have hlt : t + σ < 0 := by linarith only [hσ.2]
        have hnot : ¬ (0 < t + σ) := not_lt.mpr hlt.le
        unfold FiveModeData.splitKernel
        simp only [hnot, hlt, ↓reduceIte, smul_neg, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        rw [hPsi_DF j hj, ← algebraMap_smul ℂ (Real.exp (-(2 * a * σ))),
          ← algebraMap_smul ℂ (Real.exp (S.eig j * t) * ((S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ))),
          Complex.coe_algebraMap, smul_smul, smul_smul, smul_smul]
        congr 1
        have hex : Real.exp (-(2 * a * σ)) * Real.exp (S.eig j * (t + σ)) =
            Real.exp (S.eig j * t) * Real.exp ((S.eig j - 2 * a) * σ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hreal : Real.exp (-(2 * a * σ)) * Real.exp (S.eig j * (t + σ)) * (S.eig j - 2 * a) =
            Real.exp (S.eig j * t) * ((S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ)) := by
          linear_combination (S.eig j - 2 * a) * hex
        have hC : ((Real.exp (-(2 * a * σ)) * Real.exp (S.eig j * (t + σ)) * (S.eig j - 2 * a) : ℝ) : ℂ) =
            ((Real.exp (S.eig j * t) * ((S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ)) : ℝ) : ℂ) :=
          congrArg Complex.ofReal hreal
        simp only [Complex.ofReal_mul] at hC ⊢
        linear_combination S.PsiAug j (Fa, 0) * hC
      rw [hcongr]
      have hterm_ftc : ∀ j ∈ unstableModes,
          (∫ σ in Ioo 0 (-t), (Real.exp (S.eig j * t) * ((S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ))) •
            (S.PsiAug j (Fa, 0) • S.PhiAug j)) =
          (Real.exp (2 * a * t) - Real.exp (S.eig j * t)) • (S.PsiAug j (Fa, 0) • S.PhiAug j) := fun j _ => by
        rw [integral_smul_const]
        congr 1
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hnt_pos.le]
        have hftc : (∫ σ in (0 : ℝ)..(-t), (S.eig j - 2 * a) * Real.exp ((S.eig j - 2 * a) * σ)) =
            Real.exp ((S.eig j - 2 * a) * (-t)) - Real.exp ((S.eig j - 2 * a) * 0) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun σ => Real.exp ((S.eig j - 2 * a) * σ))
            (fun σ _ => by
              have h1 := (Real.hasDerivAt_exp ((S.eig j - 2 * a) * σ)).comp σ ((hasDerivAt_id σ).const_mul (S.eig j - 2 * a))
              exact h1.congr_deriv (by ring)) ?_
          exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
        rw [hftc, mul_zero, Real.exp_zero, mul_sub, mul_one, ← Real.exp_add]
        congr 1; ring_nf
      rw [Finset.sum_congr rfl hterm_ftc]
      have hnot_t : ¬ (0 < t) := not_lt.mpr ht_neg.le
      have hPu_apply : S.projUnstable (Fa, 0) = ∑ j ∈ unstableModes, S.PsiAug j (Fa, 0) • S.PhiAug j := by
        unfold FiveModeData.projUnstable
        rw [sum_apply]
        exact Finset.sum_congr rfl fun j _ => rfl
      rw [hPu_apply]
      unfold FiveModeData.splitKernel
      simp only [hnot_t, ht_neg, ↓reduceIte, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, sub_neg_eq_add]
      have hrew_sum : (∑ j ∈ unstableModes, (Real.exp (S.eig j * t) : ℂ) • (S.PsiAug j (Fa, 0) • S.PhiAug j)) =
          ∑ j ∈ unstableModes, Real.exp (S.eig j * t) • (S.PsiAug j (Fa, 0) • S.PhiAug j) :=
        Finset.sum_congr rfl fun j _ => by rw [← Complex.coe_algebraMap, algebraMap_smul]
      rw [hrew_sum]; abel
    -- Evaluate second integral over `Ioi (-t)` by translation `u = t + σ`
    have hpart2 : (∫ σ in Ioi (-t), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) =
        Real.exp (2 * a * t) • ((P / (2 * a + P)) • (Fa, (-1 : ℂ)) - S.projStable (Fa, 0)) := by
      have hrew : (∫ σ in Ioi (-t), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) =
          Real.exp (2 * a * t) • ∫ σ in Ioi (-t), Real.exp (-(2 * a * (t + σ))) • S.splitKernel (t + σ) (DF, 0) := by
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
        rw [smul_smul, ← Real.exp_add]; congr 2; ring
      have htr : (∫ σ in Ioi (-t), Real.exp (-(2 * a * (t + σ))) • S.splitKernel (t + σ) (DF, 0)) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-(2 * a * u)) • S.splitKernel u (DF, 0) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        have hrew_ind : (fun σ : ℝ => (Ioi (-t)).indicator (fun σ => Real.exp (-(2 * a * (t + σ))) • S.splitKernel (t + σ) (DF, 0)) σ) =
            fun σ => (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-(2 * a * u)) • S.splitKernel u (DF, 0)) (t + σ) := by
          funext σ
          by_cases h : -t < σ
          · have h0 : 0 < t + σ := by linarith only [h]
            rw [Set.indicator_of_mem h, Set.indicator_of_mem h0]
          · have h0 : ¬ (0 < t + σ) := by linarith only [h]
            rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h0]
        rw [hrew_ind]
        exact integral_add_left_eq_self (fun u => (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-(2 * a * u)) • S.splitKernel u (DF, 0)) u) t
      rw [hrew, htr, hI0_eq]
    rw [hsplit_int, hpart1, hpart2]
    have hsum_proj : S.projUnstable (Fa, (0 : ℂ)) + S.projStable (Fa, (0 : ℂ)) = (Fa, (0 : ℂ)) := by
      unfold FiveModeData.projStable; simp
    have hcomb : -(Real.exp (2 * a * t) • S.projUnstable (Fa, 0)) +
        Real.exp (2 * a * t) • ((P / (2 * a + P)) • (Fa, (-1 : ℂ)) - S.projStable (Fa, 0)) =
        -(Real.exp (2 * a * t) • (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ))) := by
      have h1 : -(Real.exp (2 * a * t) • S.projUnstable (Fa, 0)) +
          Real.exp (2 * a * t) • ((P / (2 * a + P)) • (Fa, (-1 : ℂ)) - S.projStable (Fa, 0)) =
          Real.exp (2 * a * t) • ((P / (2 * a + P)) • (Fa, (-1 : ℂ)) - (S.projUnstable (Fa, 0) + S.projStable (Fa, 0))) := by
        simp only [smul_sub, smul_add]; abel
      rw [h1, hsum_proj, ← smul_neg]
      congr 1
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_neg]
        rw [← algebraMap_smul ℂ (P / (2 * a + P)), Complex.coe_algebraMap,
          show ((P / (2 * a + P) : ℝ) : ℂ) • Fa - Fa = (((P / (2 * a + P) : ℝ) : ℂ) - 1) • Fa by
            rw [sub_smul, one_smul], ← neg_smul]
        congr 1; push_cast
        have h2aP_ne : (2 : ℂ) * (a : ℂ) + (P : ℂ) ≠ 0 := by exact_mod_cast haP.ne'
        field_simp [h2aP_ne]; ring
      · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_neg, mul_neg, mul_one, sub_zero, Complex.real_smul]
    calc S.splitKernel t (Fa, 0)
        = (-(Real.exp (2 * a * t) • S.projUnstable (Fa, 0)) +
            Real.exp (2 * a * t) • ((P / (2 * a + P)) • (Fa, (-1 : ℂ)) - S.projStable (Fa, 0))) -
          (-(Real.exp (2 * a * t) • S.projUnstable (Fa, 0)) - S.splitKernel t (Fa, 0) +
            Real.exp (2 * a * t) • ((P / (2 * a + P)) • (Fa, (-1 : ℂ)) - S.projStable (Fa, 0))) := by abel
      _ = _ := by rw [hcomb]
  · -- Case `t > 0`: directly from `hA8 t ht_pos.le`!
    have heq_f : EqOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.augSemigroup (t + σ) (S.projStable (DF, 0)))
        (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)) (Ioi 0) := fun σ hσ => by
      have hpos : 0 < t + σ := add_pos ht_pos (mem_Ioi.mp hσ)
      unfold FiveModeData.splitKernel; simp only [hpos, ↓reduceIte]
    have hint_t := (hA8 t ht_pos.le).1.congr_fun heq_f measurableSet_Ioi
    refine ⟨hint_t, fun _ => ?_, fun hbad => absurd hbad (not_lt.mpr ht_pos.le)⟩
    have hform := (hA8 t ht_pos.le).2
    rw [setIntegral_congr_fun measurableSet_Ioi heq_f] at hform
    unfold FiveModeData.splitKernel; simp only [ht_pos, ↓reduceIte]
    exact hform

/-- Abstract-`D, S` exact closed-form kernel `S.splitKernel u (S.phi i, 0)` for `i ∈ centralModes`:
equals `exp(-a u) • (φ_i - k_i F_a, k_i) + (k_i exp(-P u)) • (F_a, -1)` for `u > 0`, and `0` for `u ≤ 0`! -/
private lemma fimiv7_Farow_central_splitKernel {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {c₁ : ℂ} {r₁ : ℝ} (_hPiB_eq : rieszP S.resB c₁ r₁ = S.projUnstable)
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ)))
    (hcent_eig : ∀ i ∈ centralModes,
      let ki : ℂ := ((refP ν β * S.pinCoeff i / (refP ν β - a) : ℝ) : ℂ)
      let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
      ∃ hdom : vec ∈ SemigroupReal.augDom D.ha, S.augLinOp ⟨vec, hdom⟩ = (-(a : ℂ)) • vec)
    (hPsi_formula : ∀ j ∈ unstableModes, ∀ W k,
      S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a))
    {i : ModeIdx} (hi : i ∈ centralModes) (u : ℝ) :
    let P := refP ν β
    let Fa := refColAt ν β a
    let ki : ℂ := ((P * S.pinCoeff i / (P - a) : ℝ) : ℂ)
    let vec : AugSpace a := ((S.phi i : H2Space a) - ki • Fa, ki)
    S.splitKernel u ((S.phi i : H2Space a), 0) =
      if 0 < u then
        Real.exp (-(a * u)) • vec + (ki * (Real.exp (-(P * u)) : ℂ)) • (Fa, (-1 : ℂ))
      else 0 := by
  intro P Fa ki vec
  have hDense : Dense (SemigroupReal.augDom D.ha : Set (AugSpace a)) :=
    SemigroupReal.dense_prod_submodule (SemigroupReal.coupledDomain_dense D.ha) dense_univ
  have hPsi_phi : ∀ j ∈ unstableModes, S.PsiAug j ((S.phi i : H2Space a), 0) = 0 := fun j hj => by
    rw [hPsi_formula j hj, zero_mul, add_zero]
    have hne : j ≠ i := by fin_cases hj <;> fin_cases hi <;> decide
    have := S.hbiorth j i; simp [hne] at this; exact this
  have hPsi_pair : ∀ j ∈ unstableModes, S.PsiAug j (-Fa, (1 : ℂ)) = 0 := fun j hj => by
    rw [hPsi_formula j hj, map_neg, one_mul, neg_add_cancel]
  have hsplit_vec : (((S.phi i : H2Space a), (0 : ℂ)) : AugSpace a) = vec + ki • (Fa, (-1 : ℂ)) := by
    refine Prod.ext ?_ ?_
    · dsimp only [vec]; simp
    · dsimp only [vec]; simp
  by_cases hu : 0 < u
  · simp only [hu, ↓reduceIte]
    unfold FiveModeData.splitKernel
    simp only [hu, ↓reduceIte]
    have hPs_phi : S.projStable ((S.phi i : H2Space a), 0) = ((S.phi i : H2Space a), 0) := by
      have hPu : S.projUnstable ((S.phi i : H2Space a), 0) = 0 := by
        unfold FiveModeData.projUnstable
        rw [sum_apply]
        exact Finset.sum_eq_zero fun j hj => by
          rw [ContinuousLinearMap.smulRight_apply, hPsi_phi j hj, zero_smul]
      show ((S.phi i : H2Space a), 0) - S.projUnstable ((S.phi i : H2Space a), 0) = _
      rw [hPu, sub_zero]
    obtain ⟨hdomV, hV_eig⟩ := hcent_eig i hi
    obtain ⟨hdomF, hF_eig⟩ := hFa_eig
    have hsemV : S.augSemigroup u vec = Real.exp (-(a * u)) • vec := by
      have h := SemigroupReal.semigroup_eigen_of_sectorial S.hresB hDense ⟨vec, hdomV⟩ hu.le
        (by show S.augLinOp ⟨vec, hdomV⟩ = ((-a : ℝ) : ℂ) • vec; rw [Complex.ofReal_neg]; exact hV_eig)
      rw [neg_mul] at h; exact h
    have hsemF : S.augSemigroup u (-Fa, (1 : ℂ)) = Real.exp (-(P * u)) • (-Fa, (1 : ℂ)) := by
      have h := SemigroupReal.semigroup_eigen_of_sectorial S.hresB hDense ⟨(-Fa, 1), hdomF⟩ hu.le
        (by show S.augLinOp ⟨(-Fa, 1), hdomF⟩ = ((-P : ℝ) : ℂ) • (-Fa, (1 : ℂ)); rw [Complex.ofReal_neg]; exact hF_eig)
      rw [neg_mul] at h; exact h
    have hpair_neg : (Fa, (-1 : ℂ)) = -((-Fa, (1 : ℂ)) : AugSpace a) := by ext <;> simp
    rw [hPs_phi, hsplit_vec, map_add, map_smul, hpair_neg, map_neg, hsemV, hsemF]
    congr 1
    rw [← smul_neg, ← hpair_neg, ← algebraMap_smul ℂ (Real.exp (-(P * u))), Complex.coe_algebraMap, smul_smul]
  · simp only [hu, ↓reduceIte]
    unfold FiveModeData.splitKernel
    simp only [hu, ↓reduceIte]
    split_ifs with hlt
    · rw [Finset.sum_eq_zero fun j hj => by rw [hPsi_phi j hj, zero_smul, smul_zero], neg_zero]
    · rfl

/-- Helper: `S.augYNorm` satisfies nonnegativity, subadditivity, and scalar homogeneity on `pairFormDomain`. -/
private lemma augYNorm_nonneg {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (x : AugSpace a) :
    0 ≤ S.augYNorm M x := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  have := R10.y0Norm_nonneg D.ha D.prof (refP ν β) M x.1
  linarith only [this, norm_nonneg x.2, norm_nonneg ((refP ν β : ℂ) * S.ellCLM x.1)]

private lemma augYNorm_add_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (hP : 0 < refP ν β)
    {x y : AugSpace a} (hx : R10.pairFormDomain D.ha x.1) (hy : R10.pairFormDomain D.ha y.1) :
    S.augYNorm M (x + y) ≤ S.augYNorm M x + S.augYNorm M y := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  dsimp only [Prod.fst_add, Prod.snd_add]
  have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := M) hP hx hy
  have h2 : ‖x.2 + y.2‖ ≤ ‖x.2‖ + ‖y.2‖ := norm_add_le _ _
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM (x.1 + y.1)‖ ≤
      ‖(refP ν β : ℂ) * S.ellCLM x.1‖ + ‖(refP ν β : ℂ) * S.ellCLM y.1‖ := by
    rw [map_add, mul_add]; exact norm_add_le _ _
  linarith only [h1, h2, h3]

private lemma augYNorm_smul_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (hP : 0 < refP ν β) (c : ℂ)
    {x : AugSpace a} (hx : R10.pairFormDomain D.ha x.1) :
    S.augYNorm M (c • x) ≤ ‖c‖ * S.augYNorm M x := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  dsimp only [Prod.smul_fst, Prod.smul_snd]
  have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) hP c hx
  have h2 : ‖c • x.2‖ = ‖c‖ * ‖x.2‖ := norm_smul c x.2
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM (c • x.1)‖ = ‖c‖ * ‖(refP ν β : ℂ) * S.ellCLM x.1‖ := by
    rw [map_smul, smul_eq_mul, mul_left_comm, norm_mul]
  rw [h2, h3]; linarith only [h1]

private lemma augYNorm_sub_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (hP : 0 < refP ν β)
    {x y : AugSpace a} (hx : R10.pairFormDomain D.ha x.1) (hy : R10.pairFormDomain D.ha y.1) :
    S.augYNorm M (x - y) ≤ S.augYNorm M x + S.augYNorm M y := by
  rw [sub_eq_add_neg]
  have hneg : S.augYNorm M (-y) ≤ S.augYNorm M y := by
    have := augYNorm_smul_le S M hP (-1 : ℂ) hy
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using this
  have hy_neg : R10.pairFormDomain D.ha (-y).1 := hy.neg
  exact (augYNorm_add_le S M hP hx hy_neg).trans (by linarith only [hneg])

private lemma augYNorm_zero {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (hP : 0 < refP ν β) :
    S.augYNorm M (0 : AugSpace a) = 0 := by
  have h := augYNorm_smul_le S M hP 0 (x := (0 : AugSpace a)) (R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _))
  simp only [zero_smul, norm_zero, zero_mul] at h
  exact le_antisymm h (augYNorm_nonneg S M 0)
private lemma refF0_prep_at_Kout {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData) :
    ∃ (Np32 : PosPoly) (β₀ : ℝ), 1 < β₀ ∧
      ∀ β ≥ β₀,
        let a := refA ν β
        let P := refP ν β
        Measurable (refF0U ν β) ∧
        ((R10.toLpOU a (fun x => (refF0U ν β x : ℂ))) : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (refF0U ν β x : ℂ)) ∧
        prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) ≤ Np32.eval a * P ^ (3 / 2 : ℝ) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  obtain ⟨Cp32, hCp32_nn, βp32, hP32⟩ := P32_family canonColdFamily
    (H := C.H) (J := C.Jsp) (Kc := C.Kout)
    (by linarith [C.hH] : 0 ≤ C.H) (by linarith [C.hJsp] : 5 / 4 ≤ C.Jsp)
    (by linarith [C.hH, C.hKin_gt_prof, C.Kin_le_Kout])
  obtain ⟨_, _, βamp, hamp, _⟩ := ampv4_family_stated canonColdFamily hν1 hν2
  obtain ⟨βcont, _, hcont⟩ := profile_continuousOn_eventually hν1 hν2
  let Np32 : PosPoly := PosPoly.linear (Cp32 + 1) (Cp32 + 1) (by linarith only [hCp32_nn]) (by linarith only [hCp32_nn])
  refine ⟨Np32, max (max βcf βp32) (max βamp (max βcont 2)),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun β hβ => ?_⟩
  have hβcf : βcf ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβp32 : βp32 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβamp : βamp ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβcont : βcont ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ
  have hCF := hcf β hβcf ν hν
  let a := refA ν β
  let P := refP ν β
  have ha_ge : 50000 ≤ a := hCF.ha
  have ha_pos : 0 < a := by linarith only [ha_ge]
  have hP_ge : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP_pos : 0 < P := by linarith only [hP_ge]
  have hP_ge1 : 1 ≤ P := by linarith only [hP_ge]
  have hF0_cont : Continuous (refF0U ν β) := by
    have h1 : ContinuousOn (profF ν β) (Ici 0) := (hcont β hβcont).1
    have heq : refF0U ν β = fun x => profF ν β |x| := by funext x; simp only [refF0U, profF, abs_abs]
    rw [heq]; exact h1.comp_continuous continuous_abs fun x => abs_nonneg x
  have hF0_memLp : MemLp (fun x => (refF0U ν β x : ℂ)) 2 (ouMeasure a) := by
    obtain ⟨ha_amp, hS_amp, _, _, _, _⟩ := hamp β hβamp
    refine (memLp_complex (hS_amp.cnF.memLp0 ha_amp)).ae_eq ?_
    filter_upwards [ouMeasure_ae_pos a] with x hx
    simp only [refF0U, profF, abs_of_pos hx]
  have hF0_ae : ((R10.toLpOU a (fun x => (refF0U ν β x : ℂ))) : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => (refF0U ν β x : ℂ)) := by
    rw [R10.toLpOU_eq_of_memLp hF0_memLp]; exact hF0_memLp.coeFn_toLp
  refine ⟨hF0_cont.measurable, hF0_ae, ?_⟩
  have hP32_F0 : prepNorm a P C.H C.Jsp C.Kout
      (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) (fun _ => 0) ≤
      Cp32 * (1 + a) := (hP32 β hβp32 ν hν).1
  have hP32_pos : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP_pos _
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
  have hcut_nn : 0 ≤ 1 + (C.Kout * Real.log P - innerC0) / P := by
    have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP_ge1
    have hKout_pos : 0 ≤ C.Kout := le_trans (by linarith [C.hH, C.hKin_gt_prof]) C.Kin_le_Kout
    have h1 : -innerC0 / P ≥ -1 := by
      rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_one hP_pos]
      linarith [innerC0_bounds.2, hP_ge]
    have h2 : 0 ≤ C.Kout * Real.log P / P := by positivity
    have : (C.Kout * Real.log P - innerC0) / P = C.Kout * Real.log P / P + (-innerC0 / P) := by ring
    linarith only [this, h1, h2]
  have heq_f : prepFnNorm a P C.H C.Jsp C.Kout (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) =
      prepNorm a P C.H C.Jsp C.Kout
        (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) (fun _ => 0) := by
    unfold prepFnNorm prepNorm
    have h1 : ∫ x in Ioi (0 : ℝ), ((refF0U ν β x / P ^ (3 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) * gw a x =
        ∫ x in Ioi (0 : ℝ), ((asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp only [refF0U, profF, abs_of_pos (mem_Ioi.mp hx)]
    have h2 : (fun x => |refF0U ν β x / P ^ (3 / 2 : ℝ)| + |(0 : ℝ)|) '' Icc 0 3 =
        (fun x => |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)| + |(0 : ℝ)|) '' Icc 0 3 := by
      ext y; simp only [mem_image]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg hx.1] using h⟩,
        fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg hx.1] using h⟩⟩
    have h3 : (fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x / P ^ (3 / 2 : ℝ)|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P) =
        (fun x => (1 + x) ^ (-C.Jsp) * |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / P ^ (3 / 2 : ℝ)|) '' Ici (1 + (C.Kout * Real.log P - innerC0) / P) := by
      ext y; simp only [mem_image]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg (le_trans hcut_nn hx)] using h⟩,
        fun ⟨x, hx, h⟩ => ⟨x, hx, by simpa only [refF0U, profF, abs_of_nonneg (le_trans hcut_nn hx)] using h⟩⟩
    rw [h1, h2, h3]
  rw [hscale, heq_f]
  have hNp32 : Np32.eval a = (Cp32 + 1) * (1 + a) := by dsimp only [Np32]; rw [PosPoly.eval_linear]; ring
  rw [hNp32]
  exact (mul_le_mul_of_nonneg_left (by nlinarith only [hP32_F0, ha_pos]) hP32_pos.le).trans_eq (mul_comm _ _)

set_option maxHeartbeats 600000 in
/-- Factored central-mode `splitKernel` norm bound (extracted from `fimiv7_Farow_part2_core` for fast elaboration). -/
private lemma fimiv7_Farow_central_bd {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    {c₁ : ℂ} {r₁ : ℝ} (_hPiB_eq : rieszP S.resB c₁ r₁ = S.projUnstable)
    (ha_ge : 50000 ≤ a) (hP_ge : (10 : ℝ) ^ 8 ≤ refP ν β) (ha_le_P2 : 2 * a ≤ refP ν β)
    (hell_Fa : S.ellCLM (refColAt ν β a) = 1)
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ)))
    (hcent_eig : ∀ i ∈ centralModes,
      let ki : ℂ := ((refP ν β * S.pinCoeff i / (refP ν β - a) : ℝ) : ℂ)
      let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
      ∃ hdom : vec ∈ SemigroupReal.augDom D.ha, S.augLinOp ⟨vec, hdom⟩ = (-(a : ℂ)) • vec)
    (hPsi_formula : ∀ j ∈ unstableModes, ∀ W k,
      S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a))
    {CFa Cchi Crow : ℝ} (hCFa : 0 ≤ CFa) (hCchi : 0 ≤ Cchi) (hCrow : 0 ≤ Crow)
    (hFa_y0 : R10.y0Norm D.ha D.prof (refP ν β) C.M (refColAt ν β a) ≤ CFa * refP ν β)
    (hFa_X2 : ‖refColAt ν β a‖ ≤ CFa * refP ν β)
    {i : ModeIdx} (hi : i ∈ centralModes)
    (hchiY : R10.y0Norm D.ha D.prof (refP ν β) C.M (S.chiX2 i) ≤ Cchi / refP ν β)
    (hchiX : ‖S.chiX2 i‖ ≤ Cchi)
    (hci_bd : |S.pinCoeff i| ≤ Crow / refP ν β)
    (u : ℝ) :
    let P := refP ν β
    let BiY : ℝ := Cchi + 2 * Crow * (CFa + 2)
    let BiX : ℝ := Cchi + 2 * Crow * CFa
    S.augYNorm C.M (S.splitKernel u ((S.phi i : H2Space a), 0)) ≤
      (if 0 < u then Real.exp (-(a * u)) * (2 * a * BiY) + Real.exp (-(P * u)) * (2 * Crow * (CFa + 2)) else 0) ∧
    ‖(S.splitKernel u ((S.phi i : H2Space a), 0)).1‖ ≤
      (if 0 < u then Real.exp (-(a * u)) * BiX + Real.exp (-(P * u)) * (2 * Crow * CFa) else 0) := by
  intro P BiY BiX
  let Fa := refColAt ν β a
  let ki : ℝ := P * S.pinCoeff i / (P - a)
  have ha_pos : 0 < a := by linarith only [ha_ge]
  have ha_ge1 : 1 ≤ a := by linarith only [ha_ge]
  have hP_pos : 0 < P := by linarith only [hP_ge]
  have hP_ge1 : 1 ≤ P := by linarith only [hP_ge]
  have hPa_pos : 0 < P - a := by linarith only [ha_le_P2, ha_pos]
  have hPa_ge : P / 2 ≤ P - a := by linarith only [ha_le_P2]
  have hFa_fd : R10.pairFormDomain D.ha Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hformula := fimiv7_Farow_central_splitKernel S _hPiB_eq hFa_eig hcent_eig hPsi_formula hi u
  rw [hformula]
  by_cases hu : 0 < u
  · simp only [hu, ↓reduceIte]
    have hki_bd : |ki| ≤ 2 * Crow / P := by
      dsimp only [ki]
      rw [abs_div, abs_mul, abs_of_pos hP_pos, abs_of_pos hPa_pos]
      calc P * |S.pinCoeff i| / (P - a)
          ≤ P * (Crow / P) / (P / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hci_bd hP_pos.le) (half_pos hP_pos) hPa_ge
        _ = 2 * Crow / P := by field_simp [hP_pos.ne']
    have hki_le_2C : |ki| ≤ 2 * Crow :=
      hki_bd.trans (div_le_self (by positivity) hP_ge1)
    have hchi_eq : S.chiX2 i = (S.phi i : H2Space a) - ((S.pinCoeff i : ℝ) : ℂ) • Fa := by
      unfold FiveModeData.chiX2 R10.pinProj
      have hpin : R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) = ((S.pinCoeff i : ℝ) : ℂ) := by
        rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 (R10.pairFormDomain.of_ouDomain (S.phi i).2).2]
        exact fiveMode_ellCLM_phi_eq_pinCoeff S i
      rw [hpin]
    have hPa_neC : (P : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hPa_pos.ne'
    have hvec1_eq : (S.phi i : H2Space a) - (ki : ℂ) • Fa =
        S.chiX2 i - (((a * S.pinCoeff i / (P - a) : ℝ) : ℂ)) • Fa := by
      rw [hchi_eq]; dsimp only [ki]
      have hsc : ((S.pinCoeff i : ℝ) : ℂ) + ((a * S.pinCoeff i / (P - a) : ℝ) : ℂ) =
          ((P * S.pinCoeff i / (P - a) : ℝ) : ℂ) := by
        push_cast; field_simp [hPa_neC]; ring
      rw [sub_sub, ← add_smul, hsc]
    have hchi_fd : R10.pairFormDomain D.ha (S.chiX2 i) := by
      rw [hchi_eq]; exact (R10.pairFormDomain.of_ouDomain (S.phi i).2).sub (hFa_fd.smul _)
    have hvec_fd : R10.pairFormDomain D.ha ((S.phi i : H2Space a) - (ki : ℂ) • Fa) :=
      (R10.pairFormDomain.of_ouDomain (S.phi i).2).sub (hFa_fd.smul _)
    have hcoeff_bd : |a * S.pinCoeff i / (P - a)| ≤ 2 * a * Crow / P ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos ha_pos, abs_of_pos hPa_pos]
      calc a * |S.pinCoeff i| / (P - a)
          ≤ a * (Crow / P) / (P / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hci_bd ha_pos.le) (half_pos hP_pos) hPa_ge
        _ = 2 * a * Crow / P ^ 2 := by field_simp [hP_pos.ne']
    have hvec_y0 : R10.y0Norm D.ha D.prof P C.M ((S.phi i : H2Space a) - (ki : ℂ) • Fa) ≤
        Cchi + 2 * a * Crow * CFa / P := by
      rw [hvec1_eq]
      have h1 := R10.y0Norm_sub_le (Pr := D.prof) (P := P) (M := C.M) hP_pos hchi_fd
        (hFa_fd.smul (((a * S.pinCoeff i / (P - a) : ℝ) : ℂ)))
      have h2 := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP_pos
        (((a * S.pinCoeff i / (P - a) : ℝ) : ℂ)) hFa_fd
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 : |a * S.pinCoeff i / (P - a)| * R10.y0Norm D.ha D.prof P C.M Fa ≤ 2 * a * Crow * CFa / P := by
        calc |a * S.pinCoeff i / (P - a)| * R10.y0Norm D.ha D.prof P C.M Fa
            ≤ (2 * a * Crow / P ^ 2) * (CFa * P) :=
              mul_le_mul hcoeff_bd hFa_y0 (R10.y0Norm_nonneg _ _ _ _ _) (by positivity)
          _ = 2 * a * Crow * CFa / P := by field_simp [hP_pos.ne']
      have h4 : Cchi / P ≤ Cchi := div_le_self hCchi hP_ge1
      linarith only [h1, h2, h3, h4, hchiY]
    have hell_vec : (P : ℂ) * S.ellCLM ((S.phi i : H2Space a) - (ki : ℂ) • Fa) = -(a : ℂ) * (ki : ℂ) := by
      rw [map_sub, map_smul, fiveMode_ellCLM_phi_eq_pinCoeff S i, hell_Fa, smul_eq_mul, mul_one]
      dsimp only [ki]; push_cast; field_simp [hPa_neC]; ring
    have hvec_augY : S.augYNorm C.M ((S.phi i : H2Space a) - (ki : ℂ) • Fa, (ki : ℂ)) ≤ 2 * a * BiY := by
      unfold FiveModeData.augYNorm R10.y0C2Norm
      dsimp only
      rw [hell_vec]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
      have h1 : 2 * a * Crow * CFa / P ≤ 2 * a * Crow * CFa := div_le_self (by positivity) hP_ge1
      have h2 : a * |ki| ≤ 2 * a * Crow :=
        (mul_le_mul_of_nonneg_left hki_le_2C ha_pos.le).trans_eq (by ring)
      have h3 : Cchi ≤ 2 * a * Cchi := by nlinarith only [hCchi, ha_ge1]
      have h4 : |ki| ≤ 2 * a * (2 * Crow) := by nlinarith only [hki_le_2C, hCrow, ha_ge1]
      have haCC : 0 ≤ a * Crow * CFa := by positivity
      have haC : 0 ≤ a * Crow := by positivity
      dsimp only [BiY]; linarith only [hvec_y0, h1, h2, h3, h4, haCC, haC]
    have hFa1_augY : S.augYNorm C.M (Fa, (-1 : ℂ)) ≤ (CFa + 2) * P := by
      unfold FiveModeData.augYNorm R10.y0C2Norm
      dsimp only
      rw [hell_Fa, mul_one, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP_pos]
      linarith only [hFa_y0, hP_ge1]
    have hvec_X2 : ‖(S.phi i : H2Space a) - (ki : ℂ) • Fa‖ ≤ BiX := by
      rw [hvec1_eq]
      have h1 : ‖S.chiX2 i - (((a * S.pinCoeff i / (P - a) : ℝ) : ℂ)) • Fa‖ ≤
          ‖S.chiX2 i‖ + |a * S.pinCoeff i / (P - a)| * ‖Fa‖ := by
        calc _ ≤ ‖S.chiX2 i‖ + ‖(((a * S.pinCoeff i / (P - a) : ℝ) : ℂ)) • Fa‖ := norm_sub_le _ _
          _ = ‖S.chiX2 i‖ + |a * S.pinCoeff i / (P - a)| * ‖Fa‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |a * S.pinCoeff i / (P - a)| * ‖Fa‖ ≤ 2 * Crow * CFa := by
        have h2a_div : 2 * a / P ≤ 2 := by rw [div_le_iff₀ hP_pos]; linarith only [ha_le_P2, hP_pos]
        calc |a * S.pinCoeff i / (P - a)| * ‖Fa‖
            ≤ (2 * a * Crow / P ^ 2) * (CFa * P) := mul_le_mul hcoeff_bd hFa_X2 (norm_nonneg _) (by positivity)
          _ = (2 * a / P) * (Crow * CFa) := by field_simp [hP_pos.ne']
          _ ≤ 2 * (Crow * CFa) := mul_le_mul_of_nonneg_right h2a_div (by positivity)
          _ = 2 * Crow * CFa := by ring
      dsimp only [BiX]; linarith only [h1, h2, hchiX]
    refine ⟨?_, ?_⟩
    · let v1 : AugSpace a := ((S.phi i : H2Space a) - (ki : ℂ) • Fa, (ki : ℂ))
      let v2 : AugSpace a := (Fa, (-1 : ℂ))
      have hd1 : R10.pairFormDomain D.ha (Real.exp (-(a * u)) • v1).1 := by
        simpa only [Prod.smul_fst, ← algebraMap_smul ℂ (Real.exp (-(a * u)))] using hvec_fd.smul _
      have hd2 : R10.pairFormDomain D.ha (((ki : ℂ) * (Real.exp (-(P * u)) : ℂ)) • v2).1 :=
        hFa_fd.smul _
      have hadd := augYNorm_add_le S C.M hP_pos (x := Real.exp (-(a * u)) • v1)
        (y := ((ki : ℂ) * (Real.exp (-(P * u)) : ℂ)) • v2) hd1 hd2
      have hs1 : S.augYNorm C.M (Real.exp (-(a * u)) • v1) ≤
          Real.exp (-(a * u)) * (2 * a * BiY) := by
        have := augYNorm_smul_le S C.M hP_pos (Real.exp (-(a * u)) : ℂ) (x := v1) hvec_fd
        rw [← Complex.coe_algebraMap, algebraMap_smul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)] at this
        exact this.trans (mul_le_mul_of_nonneg_left hvec_augY (Real.exp_pos _).le)
      have hs2 : S.augYNorm C.M (((ki : ℂ) * (Real.exp (-(P * u)) : ℂ)) • v2) ≤
          Real.exp (-(P * u)) * (2 * Crow * (CFa + 2)) := by
        have := augYNorm_smul_le S C.M hP_pos ((ki : ℂ) * (Real.exp (-(P * u)) : ℂ)) (x := v2) hFa_fd
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)] at this
        calc _ ≤ |ki| * Real.exp (-(P * u)) * ((CFa + 2) * P) :=
              this.trans (mul_le_mul_of_nonneg_left hFa1_augY (by positivity))
          _ ≤ (2 * Crow / P) * Real.exp (-(P * u)) * ((CFa + 2) * P) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hki_bd (Real.exp_pos _).le) (by positivity)
          _ = Real.exp (-(P * u)) * (2 * Crow * (CFa + 2)) := by field_simp [hP_pos.ne']
      linarith only [hadd, hs1, hs2]
    · calc ‖(Real.exp (-(a * u)) • ((S.phi i : H2Space a) - (ki : ℂ) • Fa) +
            ((ki : ℂ) * (Real.exp (-(P * u)) : ℂ)) • Fa)‖
          ≤ ‖Real.exp (-(a * u)) • ((S.phi i : H2Space a) - (ki : ℂ) • Fa)‖ +
            ‖((ki : ℂ) * (Real.exp (-(P * u)) : ℂ)) • Fa‖ := norm_add_le _ _
        _ ≤ Real.exp (-(a * u)) * BiX + Real.exp (-(P * u)) * (2 * Crow * CFa) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_smul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            refine add_le_add (mul_le_mul_of_nonneg_left hvec_X2 (Real.exp_pos _).le) ?_
            calc |ki| * Real.exp (-(P * u)) * ‖Fa‖
                ≤ (2 * Crow / P) * Real.exp (-(P * u)) * (CFa * P) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hki_bd (Real.exp_pos _).le) hFa_X2 (norm_nonneg _) (by positivity)
              _ = Real.exp (-(P * u)) * (2 * Crow * CFa) := by field_simp [hP_pos.ne']
  · simp only [hu, ↓reduceIte, Prod.fst_zero, norm_zero]
    have h0 : S.augYNorm C.M (0 : AugSpace a) = 0 := augYNorm_zero S C.M hP_pos
    exact ⟨by rw [h0], le_rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Part 2 of #32 `fimiv7:Farow`**: weighted `𝒴` and `X²` kernel moments for `(Fa, 0)`. -/
private lemma fimiv7_Farow_part2_core {ν β a σ₀ : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    {c₁ : ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hcirc : sphere c₁ r₁ ⊆ nonEig S.augLinOp)
    (hspec_out : ∀ z : ℂ, -(a / 64) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp)
    (hPiB_eq : rieszP S.resB c₁ r₁ = S.projUnstable)
    (ha_ge : 50000 ≤ a) (hP_ge : (10 : ℝ) ^ 8 ≤ refP ν β) (ha_le_P2 : 2 * a ≤ refP ν β)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1 / 2)
    (hμ_nn : 0 ≤ refMu ν β) (hμP_le1 : refMu ν β * refP ν β ≤ 1)
    (hLFa : D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
      ((2 * a : ℝ) : ℂ) • refColAt ν β a +
      ((2 * refMu ν β : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0))
    (hell_Fa : S.ellCLM (refColAt ν β a) = 1)
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ)))
    (hcent_eig : ∀ i ∈ centralModes,
      let ki : ℂ := ((refP ν β * S.pinCoeff i / (refP ν β - a) : ℝ) : ℂ)
      let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
      ∃ hdom : vec ∈ SemigroupReal.augDom D.ha, S.augLinOp ⟨vec, hdom⟩ = (-(a : ℂ)) • vec)
    (hspec_unst : ∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      (∀ W k, S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)))
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * Complex.I ∈ nonEig S.augLinOp)
    -- Concrete bounds at this `β`
    {CFa Cchi Crow CF0 C0Y C0X CqY CqX : ℝ} (hCFa : 0 ≤ CFa) (hCchi : 0 ≤ Cchi)
    (hCrow : 0 ≤ Crow) (hCF0 : 0 ≤ CF0) (hC0Y : 0 ≤ C0Y) (hC0X : 0 ≤ C0X) (hCqY : 0 ≤ CqY) (hCqX : 0 ≤ CqX)
    (hFa_y0 : R10.y0Norm D.ha D.prof (refP ν β) C.M (refColAt ν β a) ≤ CFa * refP ν β)
    (hFa_X2 : ‖refColAt ν β a‖ ≤ CFa * refP ν β)
    (hchi_bd : ∀ i ∈ centralModes,
      R10.y0Norm D.ha D.prof (refP ν β) C.M (S.chiX2 i) ≤ Cchi / refP ν β ∧
      ‖S.chiX2 i‖ ≤ Cchi ∧
      |S.eig i + a| ≤ 2 * a ∧
      ‖S.psi i (refColAt ν β a)‖ ≤ Crow * refMu ν β * refP ν β ∧
      |S.pinCoeff i| ≤ Crow / refP ν β)
    (q : ℕ)
    (hkY_kX : ∃ (kY kX : ℝ → ℝ), (∀ τ, 0 ≤ kY τ ∧ 0 ≤ kX τ) ∧
      Integrable (fun τ => Real.exp (σ₀ * a * |τ|) * kY τ) ∧
      Integrable (fun τ => |τ| ^ q * Real.exp (σ₀ * a * |τ|) * kY τ) ∧
      Integrable (fun τ => Real.exp (σ₀ * a * |τ|) * kX τ) ∧
      Integrable (fun τ => |τ| ^ q * Real.exp (σ₀ * a * |τ|) * kX τ) ∧
      (∫ τ, Real.exp (σ₀ * a * |τ|) * kY τ) ≤ C0Y / refP ν β ∧
      (∫ τ, |τ| ^ q * Real.exp (σ₀ * a * |τ|) * kY τ) ≤ CqY / (refP ν β * a ^ q) ∧
      (∫ τ, Real.exp (σ₀ * a * |τ|) * kX τ) ≤ C0X / √(refP ν β) ∧
      (∫ τ, |τ| ^ q * Real.exp (σ₀ * a * |τ|) * kX τ) ≤ CqX / (√(refP ν β) * a ^ q) ∧
      ∀ τ, S.augYNorm C.M (S.splitKernel τ ((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0), 0)) ≤
          kY τ * (CF0 * refP ν β ^ (3 / 2 : ℝ)) ∧
        ‖(S.splitKernel τ ((R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0), 0)).1‖ ≤
          kX τ * (CF0 * refP ν β ^ (3 / 2 : ℝ))) :
    let P := refP ν β
    let Fa := refColAt ν β a
    let fY := fun t : ℝ => |t| ^ q * Real.exp (σ₀ * a * |t|) * S.augYNorm C.M (S.splitKernel t (Fa, 0))
    let fX := fun t : ℝ => |t| ^ q * Real.exp (σ₀ * a * |t|) * ‖(S.splitKernel t (Fa, 0)).1‖
    Integrable fY ∧ Integrable fX ∧
    (∫ t : ℝ, fY t) ≤
      ((q.factorial : ℝ) * 2 ^ (q + 4) * (CFa + 2) +
        2 ^ (q + 2) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
        (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * (Cchi + 2 * Crow * (CFa + 2))) / a ^ q ∧
    (∫ t : ℝ, fX t) ≤
      ((q.factorial : ℝ) * 2 ^ (q + 4) * CFa +
        2 ^ (q + 2) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
        (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * (Cchi + 2 * Crow * CFa)) * P / a ^ q := by
  intro P Fa fY fX
  have ha_pos : 0 < a := by linarith only [ha_ge]
  have ha_ge1 : 1 ≤ a := by linarith only [ha_ge]
  have hP_pos : 0 < P := by linarith only [hP_ge]
  have hP_gt1 : 1 < P := by linarith only [hP_ge]
  have hP_ge1 : 1 ≤ P := hP_gt1.le
  have hc0_lt_P : innerC0 < P := by linarith [innerC0_bounds.2, hP_ge]
  have hPa_pos : 0 < P - a := by linarith only [ha_le_P2, ha_pos]
  have hPa_ge : P / 2 ≤ P - a := by linarith only [ha_le_P2]
  have h2aP_pos : 0 < 2 * a + P := by linarith only [ha_pos, hP_pos]
  have hP_rpow32 : P ^ (3 / 2 : ℝ) = P * √P := rpow_three_halves_eq hP_pos.le
  have hμsqrtP_le1 : refMu ν β * √P ≤ 1 := by
    have h1 : √P ≤ P := by
      have : √P ^ 2 ≤ P ^ 2 := by rw [Real.sq_sqrt hP_pos.le]; nlinarith only [hP_ge1]
      nlinarith only [this, Real.sqrt_nonneg P, hP_pos]
    exact (mul_le_mul_of_nonneg_left h1 hμ_nn).trans hμP_le1
  have hPhi_dom : ∀ j ∈ unstableModes, S.PhiAug j ∈ SemigroupReal.augDom D.ha :=
    fun j hj => (hspec_unst j hj).1.choose
  have hFa_fd : R10.pairFormDomain D.ha Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
  let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
  let DF : H2Space a := ((2 * refMu ν β : ℝ) : ℂ) • F0 -
    ∑ i ∈ centralModes, (((S.eig i + a : ℝ) : ℂ) * S.psi i Fa) • (S.phi i : H2Space a)
  obtain ⟨_, haug_Fa, _⟩ := fimiv7_Farow_part1_core S hP_pos hLFa hell_Fa hFa_eig himag
  have hform := fimiv7_Farow_splitKernel_formula S hr₁ hcirc hspec_out hPiB_eq hP_pos DF haug_Fa
    hFa_eig (fun j hj => ⟨(hspec_unst j hj).2.1, (hspec_unst j hj).2.2⟩)
  obtain ⟨kY, kX, hk_nn, hk0Y, hkqY, hk0X, hkqX, hI0Y, hIqY, hI0X, hIqX, hF0_k⟩ := hkY_kX
  -- Bound `S.augYNorm C.M (S.splitKernel u (DF, 0))` and `‖(S.splitKernel u (DF, 0)).1‖` by explicit `GY u, GX u`!
  have hcent_bd : ∀ i ∈ centralModes, ∀ u : ℝ,
      let BiY : ℝ := Cchi + 2 * Crow * (CFa + 2)
      let BiX : ℝ := Cchi + 2 * Crow * CFa
      S.augYNorm C.M (S.splitKernel u ((S.phi i : H2Space a), 0)) ≤
        (if 0 < u then Real.exp (-(a * u)) * (2 * a * BiY) + Real.exp (-(P * u)) * (2 * Crow * (CFa + 2)) else 0) ∧
      ‖(S.splitKernel u ((S.phi i : H2Space a), 0)).1‖ ≤
        (if 0 < u then Real.exp (-(a * u)) * BiX + Real.exp (-(P * u)) * (2 * Crow * CFa) else 0) :=
    fun i hi u =>
      fimiv7_Farow_central_bd S C hPiB_eq ha_ge hP_ge ha_le_P2 hell_Fa hFa_eig hcent_eig
        (fun j hj => (hspec_unst j hj).2.2) hCFa hCchi hCrow hFa_y0 hFa_X2 hi
        (hchi_bd i hi).1 (hchi_bd i hi).2.1 (hchi_bd i hi).2.2.2.2 u
  -- Assemble pointwise envelopes `GY u, GX u` for `S.splitKernel u (DF, 0)`!
  let BY_cent : ℝ := Cchi + 2 * Crow * (CFa + 2)
  let BX_cent : ℝ := Cchi + 2 * Crow * CFa
  let GY : ℝ → ℝ := fun u =>
    2 * refMu ν β * (kY u * (CF0 * P ^ (3 / 2 : ℝ))) +
    2 * (2 * a * Crow) * (if 0 < u then Real.exp (-(a * u)) * (2 * a * BY_cent) +
      Real.exp (-(P * u)) * (2 * Crow * (CFa + 2)) else 0)
  let GX : ℝ → ℝ := fun u =>
    2 * refMu ν β * (kX u * (CF0 * P ^ (3 / 2 : ℝ))) +
    2 * (2 * a * Crow) * (if 0 < u then Real.exp (-(a * u)) * BX_cent +
      Real.exp (-(P * u)) * (2 * Crow * CFa) else 0)
  have hDF_split : ∀ u : ℝ, S.splitKernel u (DF, 0) =
      ((2 * refMu ν β : ℝ) : ℂ) • S.splitKernel u (F0, 0) -
      (((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa) • S.splitKernel u ((S.phi .weak : H2Space a), 0) -
      (((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa) • S.splitKernel u ((S.phi .amp : H2Space a), 0) := fun u => by
    have hDF_eq : ((DF, (0 : ℂ)) : AugSpace a) =
        ((2 * refMu ν β : ℝ) : ℂ) • (F0, 0) -
        (((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa) • ((S.phi .weak : H2Space a), 0) -
        (((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa) • ((S.phi .amp : H2Space a), 0) := by
      dsimp only [DF]
      have hc : centralModes = ({.weak, .amp} : Finset ModeIdx) := rfl
      rw [hc, Finset.sum_pair (by decide)]
      refine Prod.ext ?_ ?_ <;> simp [sub_sub]
    rw [hDF_eq, (splitKernel_linear S u 0 _ _).2.1, (splitKernel_linear S u 0 _ _).2.1,
      (splitKernel_linear S u _ _ 0).2.2, (splitKernel_linear S u _ _ 0).2.2, (splitKernel_linear S u _ _ 0).2.2]
  have hDF_bd : ∀ u : ℝ, u ≠ 0 →
      S.augYNorm C.M (S.splitKernel u (DF, 0)) ≤ GY u ∧
      ‖(S.splitKernel u (DF, 0)).1‖ ≤ GX u := by
    intro u hu
    rw [hDF_split u]
    have hdF0 := splitKernel_mem_pairFormDomain S hPhi_dom hu (F0, 0)
    have hdW := splitKernel_mem_pairFormDomain S hPhi_dom hu ((S.phi .weak : H2Space a), 0)
    have hdA := splitKernel_mem_pairFormDomain S hPhi_dom hu ((S.phi .amp : H2Space a), 0)
    have hcoef : ∀ i ∈ centralModes, ‖(((S.eig i + a : ℝ) : ℂ) * S.psi i Fa)‖ ≤ 2 * a * Crow := fun i hi => by
      obtain ⟨_, _, heig, hpsi, _⟩ := hchi_bd i hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |S.eig i + a| * ‖S.psi i Fa‖
          ≤ (2 * a) * (Crow * refMu ν β * P) := mul_le_mul heig hpsi (norm_nonneg _) (by positivity)
        _ = (2 * a * Crow) * (refMu ν β * P) := by ring
        _ ≤ (2 * a * Crow) * 1 := mul_le_mul_of_nonneg_left hμP_le1 (by positivity)
        _ = 2 * a * Crow := mul_one _
    refine ⟨?_, ?_⟩
    · let x0 : AugSpace a := ((2 * refMu ν β : ℝ) : ℂ) • S.splitKernel u (F0, 0)
      let xW : AugSpace a := (((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa) • S.splitKernel u ((S.phi .weak : H2Space a), 0)
      let xA : AugSpace a := (((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa) • S.splitKernel u ((S.phi .amp : H2Space a), 0)
      have hdx0 : R10.pairFormDomain D.ha x0.1 := hdF0.smul _
      have hdxW : R10.pairFormDomain D.ha xW.1 := hdW.smul _
      have hdxA : R10.pairFormDomain D.ha xA.1 := hdA.smul _
      have h1 := augYNorm_sub_le S C.M hP_pos (x := x0 - xW) (y := xA) (hdx0.sub hdxW) hdxA
      have h2 := augYNorm_sub_le S C.M hP_pos (x := x0) (y := xW) hdx0 hdxW
      have hs0 := augYNorm_smul_le S C.M hP_pos ((2 * refMu ν β : ℝ) : ℂ) (x := S.splitKernel u (F0, 0)) hdF0
      have hsW := augYNorm_smul_le S C.M hP_pos (((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa)
        (x := S.splitKernel u ((S.phi .weak : H2Space a), 0)) hdW
      have hsA := augYNorm_smul_le S C.M hP_pos (((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa)
        (x := S.splitKernel u ((S.phi .amp : H2Space a), 0)) hdA
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hμ_nn])] at hs0
      have hb0 := (hF0_k u).1
      have hbW := (hcent_bd .weak (by decide) u).1
      have hbA := (hcent_bd .amp (by decide) u).1
      have hcW := hcoef .weak (by decide)
      have hcA := hcoef .amp (by decide)
      have hstep0 : 2 * refMu ν β * S.augYNorm C.M (S.splitKernel u (F0, 0)) ≤
          2 * refMu ν β * (kY u * (CF0 * P ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hb0 (by linarith only [hμ_nn])
      have hstepW : ‖((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa‖ *
            S.augYNorm C.M (S.splitKernel u ((S.phi .weak : H2Space a), 0)) ≤
          (2 * a * Crow) * (if 0 < u then Real.exp (-(a * u)) * (2 * a * BY_cent) +
            Real.exp (-(P * u)) * (2 * Crow * (CFa + 2)) else 0) :=
        mul_le_mul hcW hbW (augYNorm_nonneg _ _ _) (by positivity)
      have hstepA : ‖((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa‖ *
            S.augYNorm C.M (S.splitKernel u ((S.phi .amp : H2Space a), 0)) ≤
          (2 * a * Crow) * (if 0 < u then Real.exp (-(a * u)) * (2 * a * BY_cent) +
            Real.exp (-(P * u)) * (2 * Crow * (CFa + 2)) else 0) :=
        mul_le_mul hcA hbA (augYNorm_nonneg _ _ _) (by positivity)
      have hif_nn : 0 ≤ (if 0 < u then Real.exp (-(a * u)) * (2 * a * BY_cent) +
          Real.exp (-(P * u)) * (2 * Crow * (CFa + 2)) else 0) := by
        split_ifs
        · dsimp only [BY_cent]; positivity
        · exact le_rfl
      dsimp only [GY]
      nlinarith only [h1, h2, hs0, hsW, hsA, hstep0, hstepW, hstepA, hif_nn, ha_pos, hCrow]
    · have h1 : ‖(((2 * refMu ν β : ℝ) : ℂ) • S.splitKernel u (F0, 0) -
          (((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa) • S.splitKernel u ((S.phi .weak : H2Space a), 0) -
          (((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa) • S.splitKernel u ((S.phi .amp : H2Space a), 0)).1‖ ≤
          2 * refMu ν β * ‖(S.splitKernel u (F0, 0)).1‖ +
          ‖((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa‖ * ‖(S.splitKernel u ((S.phi .weak : H2Space a), 0)).1‖ +
          ‖((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa‖ * ‖(S.splitKernel u ((S.phi .amp : H2Space a), 0)).1‖ := by
        simp only [Prod.fst_sub, Prod.smul_fst]
        calc _ ≤ ‖((2 * refMu ν β : ℝ) : ℂ) • (S.splitKernel u (F0, 0)).1 -
                (((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa) • (S.splitKernel u ((S.phi .weak : H2Space a), 0)).1‖ +
                ‖(((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa) • (S.splitKernel u ((S.phi .amp : H2Space a), 0)).1‖ :=
              norm_sub_le _ _
          _ ≤ ‖((2 * refMu ν β : ℝ) : ℂ) • (S.splitKernel u (F0, 0)).1‖ +
                ‖(((S.eig .weak + a : ℝ) : ℂ) * S.psi .weak Fa) • (S.splitKernel u ((S.phi .weak : H2Space a), 0)).1‖ +
                ‖(((S.eig .amp + a : ℝ) : ℂ) * S.psi .amp Fa) • (S.splitKernel u ((S.phi .amp : H2Space a), 0)).1‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ = _ := by rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by linarith only [hμ_nn])]
      have hb0 := (hF0_k u).2
      have hbW := (hcent_bd .weak (by decide) u).2
      have hbA := (hcent_bd .amp (by decide) u).2
      have hcW := hcoef .weak (by decide)
      have hcA := hcoef .amp (by decide)
      have hif_nn : 0 ≤ (if 0 < u then Real.exp (-(a * u)) * BX_cent +
          Real.exp (-(P * u)) * (2 * Crow * CFa) else 0) := by
        split_ifs
        · dsimp only [BX_cent]; positivity
        · exact le_rfl
      dsimp only [GX]
      have hs0 := mul_le_mul_of_nonneg_left hb0 (by linarith only [hμ_nn])
      have hsW := mul_le_mul hcW hbW (norm_nonneg _) (by positivity)
      have hsA := mul_le_mul hcA hbA (norm_nonneg _) (by positivity)
      nlinarith only [h1, hs0, hsW, hsA, hif_nn, ha_pos, hCrow]
  -- Moment bounds for `GY` and `GX` at order `0` and `q` (for `weighted_conv_bound`)!
  have hαa_ge : a / 2 ≤ a - σ₀ * a := by nlinarith only [hσ₀_le, ha_pos]
  have hαa_pos : 0 < a - σ₀ * a := by linarith only [hαa_ge, ha_pos]
  have hαP_ge : P / 2 ≤ P - σ₀ * a := by nlinarith only [hσ₀_le, ha_le_P2, ha_pos]
  have hαP_pos : 0 < P - σ₀ * a := by linarith only [hαP_ge, hP_pos]
  have hα2a_ge : a ≤ 2 * a - σ₀ * a := by nlinarith only [hσ₀_le, ha_pos]
  have hα2a_pos : 0 < 2 * a - σ₀ * a := by linarith only [hα2a_ge, ha_pos]
  -- Helper: `∫_{u > 0} u^r e^{σ₀ a u} e^{-β u} du = r! / (β - σ₀ a)^{r+1}`
  have hexp_pos_int : ∀ (r : ℕ) (γ : ℝ), σ₀ * a < γ →
      Integrable (fun u : ℝ => |u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(γ * u)) else 0)) ∧
      (∫ u : ℝ, |u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(γ * u)) else 0)) =
        (r.factorial : ℝ) / (γ - σ₀ * a) ^ (r + 1) := fun r γ hγ => by
    have hg := gamma_exp_moment r (sub_pos.mpr hγ)
    have hrew : (fun u : ℝ => |u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(γ * u)) else 0)) =
        Set.indicator (Ioi 0) (fun u => u ^ r * Real.exp (-((γ - σ₀ * a) * u))) := by
      funext u
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem hu, abs_of_pos hu]; simp only [hu, ↓reduceIte]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem hu]; simp only [hu, ↓reduceIte, mul_zero]
    rw [hrew, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi]
    exact hg
  -- Integrability & moment bounds of `GY` and `GX` at order `r ∈ {0, q}`
  have hG_moms : ∀ r : ℕ, (r = 0 ∨ r = q) →
      let CkY : ℝ := if r = 0 then C0Y else CqY
      let CkX : ℝ := if r = 0 then C0X else CqX
      Integrable (fun u => |u| ^ r * Real.exp (σ₀ * a * |u|) * GY u) ∧
      Integrable (fun u => |u| ^ r * Real.exp (σ₀ * a * |u|) * GX u) ∧
      (∫ u, |u| ^ r * Real.exp (σ₀ * a * |u|) * GY u) ≤
        (2 * CF0 * CkY + (r.factorial : ℝ) * 2 ^ (r + 5) * Crow * BY_cent) * a / a ^ r ∧
      (∫ u, |u| ^ r * Real.exp (σ₀ * a * |u|) * GX u) ≤
        (2 * CF0 * CkX + (r.factorial : ℝ) * 2 ^ (r + 5) * Crow * BX_cent) * a * P / a ^ r := by
    intro r hr CkY CkX
    have hkY_r : Integrable (fun u => |u| ^ r * Real.exp (σ₀ * a * |u|) * kY u) ∧
        (∫ u, |u| ^ r * Real.exp (σ₀ * a * |u|) * kY u) ≤ CkY / (P * a ^ r) := by
      rcases hr with rfl | rfl
      · simpa [CkY] using And.intro hk0Y hI0Y
      · by_cases hr0 : r = 0
        · subst hr0; simpa [CkY] using And.intro hk0Y hI0Y
        · simpa [CkY, hr0] using And.intro hkqY hIqY
    have hkX_r : Integrable (fun u => |u| ^ r * Real.exp (σ₀ * a * |u|) * kX u) ∧
        (∫ u, |u| ^ r * Real.exp (σ₀ * a * |u|) * kX u) ≤ CkX / (√P * a ^ r) := by
      rcases hr with rfl | rfl
      · simpa [CkX] using And.intro hk0X hI0X
      · by_cases hr0 : r = 0
        · subst hr0; simpa [CkX] using And.intro hk0X hI0X
        · simpa [CkX, hr0] using And.intro hkqX hIqX
    have heA := hexp_pos_int r a (by linarith only [hαa_pos])
    have heP := hexp_pos_int r P (by linarith only [hαP_pos])
    have hpow_a : (r.factorial : ℝ) / (a - σ₀ * a) ^ (r + 1) ≤ (r.factorial : ℝ) * 2 ^ (r + 1) / a ^ (r + 1) := by
      calc (r.factorial : ℝ) / (a - σ₀ * a) ^ (r + 1)
          ≤ (r.factorial : ℝ) / (a / 2) ^ (r + 1) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (half_pos ha_pos) _)
              (pow_le_pow_left₀ (half_pos ha_pos).le hαa_ge _)
        _ = (r.factorial : ℝ) * 2 ^ (r + 1) / a ^ (r + 1) := by rw [div_pow]; field_simp [ha_pos.ne']
    have hpow_P : (r.factorial : ℝ) / (P - σ₀ * a) ^ (r + 1) ≤ (r.factorial : ℝ) * 2 ^ (r + 1) / P ^ (r + 1) := by
      calc (r.factorial : ℝ) / (P - σ₀ * a) ^ (r + 1)
          ≤ (r.factorial : ℝ) / (P / 2) ^ (r + 1) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (half_pos hP_pos) _)
              (pow_le_pow_left₀ (half_pos hP_pos).le hαP_ge _)
        _ = (r.factorial : ℝ) * 2 ^ (r + 1) / P ^ (r + 1) := by rw [div_pow]; field_simp [hP_pos.ne']
    have hPa_pow : a ^ (r + 1) ≤ P ^ (r + 1) := pow_le_pow_left₀ ha_pos.le (by linarith only [ha_le_P2, ha_pos]) _
    have hGY_rew : (fun u => |u| ^ r * Real.exp (σ₀ * a * |u|) * GY u) =
        fun u => (2 * refMu ν β * (CF0 * P ^ (3 / 2 : ℝ))) * (|u| ^ r * Real.exp (σ₀ * a * |u|) * kY u) +
          (2 * (2 * a * Crow) * (2 * a * BY_cent)) *
            (|u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(a * u)) else 0)) +
          (2 * (2 * a * Crow) * (2 * Crow * (CFa + 2))) *
            (|u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(P * u)) else 0)) := by
      funext u; dsimp only [GY]; split_ifs <;> ring
    have hGX_rew : (fun u => |u| ^ r * Real.exp (σ₀ * a * |u|) * GX u) =
        fun u => (2 * refMu ν β * (CF0 * P ^ (3 / 2 : ℝ))) * (|u| ^ r * Real.exp (σ₀ * a * |u|) * kX u) +
          (2 * (2 * a * Crow) * BX_cent) *
            (|u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(a * u)) else 0)) +
          (2 * (2 * a * Crow) * (2 * Crow * CFa)) *
            (|u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(P * u)) else 0)) := by
      funext u; dsimp only [GX]; split_ifs <;> ring
    have hGY_int : Integrable (fun u => |u| ^ r * Real.exp (σ₀ * a * |u|) * GY u) := by
      rw [hGY_rew]; exact ((hkY_r.1.const_mul _).add (heA.1.const_mul _)).add (heP.1.const_mul _)
    have hGX_int : Integrable (fun u => |u| ^ r * Real.exp (σ₀ * a * |u|) * GX u) := by
      rw [hGX_rew]; exact ((hkX_r.1.const_mul _).add (heA.1.const_mul _)).add (heP.1.const_mul _)
    have hBY_nn : 0 ≤ BY_cent := by dsimp only [BY_cent]; positivity
    have hBX_nn : 0 ≤ BX_cent := by dsimp only [BX_cent]; positivity
    refine ⟨hGY_int, hGX_int, ?_, ?_⟩
    · have hGY12_int : Integrable (fun u =>
          (2 * refMu ν β * (CF0 * P ^ (3 / 2 : ℝ))) * (|u| ^ r * Real.exp (σ₀ * a * |u|) * kY u) +
          (2 * (2 * a * Crow) * (2 * a * BY_cent)) *
            (|u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(a * u)) else 0))) :=
        (hkY_r.1.const_mul _).add (heA.1.const_mul _)
      rw [hGY_rew, integral_add hGY12_int (heP.1.const_mul _),
        integral_add (hkY_r.1.const_mul _) (heA.1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, heA.2, heP.2]
      have h1 : 2 * refMu ν β * (CF0 * P ^ (3 / 2 : ℝ)) * ∫ u, |u| ^ r * Real.exp (σ₀ * a * |u|) * kY u ≤
          2 * CF0 * CkY * a / a ^ r := by
        have hCkY_nn : 0 ≤ CkY := by dsimp only [CkY]; split_ifs <;> assumption
        calc _ ≤ 2 * refMu ν β * (CF0 * (P * √P)) * (CkY / (P * a ^ r)) := by
              rw [hP_rpow32]; exact mul_le_mul_of_nonneg_left hkY_r.2 (by positivity)
          _ = 2 * CF0 * CkY * (refMu ν β * √P) / a ^ r := by field_simp [hP_pos.ne', (pow_pos ha_pos r).ne']
          _ ≤ 2 * CF0 * CkY * a / a ^ r := by
              refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le r)
              exact mul_le_mul_of_nonneg_left (hμsqrtP_le1.trans ha_ge1) (by positivity)
      have h2 : 2 * (2 * a * Crow) * (2 * a * BY_cent) * ((r.factorial : ℝ) / (a - σ₀ * a) ^ (r + 1)) ≤
          (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BY_cent * a / a ^ r := by
        calc _ ≤ 2 * (2 * a * Crow) * (2 * a * BY_cent) * ((r.factorial : ℝ) * 2 ^ (r + 1) / a ^ (r + 1)) :=
              mul_le_mul_of_nonneg_left hpow_a (by positivity)
          _ = (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BY_cent * a / a ^ r := by
              rw [pow_succ a r, show (2 : ℝ) ^ (r + 4) = 8 * 2 ^ (r + 1) by rw [show r + 4 = (r + 1) + 3 by omega, pow_add]; ring]
              field_simp [ha_pos.ne', (pow_pos ha_pos r).ne']; ring
      have h3 : 2 * (2 * a * Crow) * (2 * Crow * (CFa + 2)) * ((r.factorial : ℝ) / (P - σ₀ * a) ^ (r + 1)) ≤
          (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BY_cent * a / a ^ r := by
        have hle_BY : 2 * Crow * (CFa + 2) ≤ BY_cent := by dsimp only [BY_cent]; linarith only [hCchi]
        have hle_2aBY : 2 * Crow * (CFa + 2) ≤ 2 * a * BY_cent := by nlinarith only [hle_BY, hBY_nn, ha_ge1]
        calc _ ≤ 2 * (2 * a * Crow) * (2 * a * BY_cent) * ((r.factorial : ℝ) * 2 ^ (r + 1) / P ^ (r + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hle_2aBY (by positivity)) hpow_P (by positivity) (by positivity)
          _ ≤ 2 * (2 * a * Crow) * (2 * a * BY_cent) * ((r.factorial : ℝ) * 2 ^ (r + 1) / a ^ (r + 1)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (pow_pos ha_pos _) hPa_pow) (by positivity)
          _ = (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BY_cent * a / a ^ r := by
              rw [pow_succ a r, show (2 : ℝ) ^ (r + 4) = 8 * 2 ^ (r + 1) by rw [show r + 4 = (r + 1) + 3 by omega, pow_add]; ring]
              field_simp [ha_pos.ne', (pow_pos ha_pos r).ne']; ring
      have hpow5 : (2 : ℝ) ^ (r + 5) = 2 * 2 ^ (r + 4) := by rw [pow_succ]; ring
      have hsum : 2 * CF0 * CkY * a / a ^ r +
          (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BY_cent * a / a ^ r +
          (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BY_cent * a / a ^ r =
          (2 * CF0 * CkY + (r.factorial : ℝ) * 2 ^ (r + 5) * Crow * BY_cent) * a / a ^ r := by
        rw [hpow5]; ring
      linarith only [h1, h2, h3, hsum]
    · have hGX12_int : Integrable (fun u =>
          (2 * refMu ν β * (CF0 * P ^ (3 / 2 : ℝ))) * (|u| ^ r * Real.exp (σ₀ * a * |u|) * kX u) +
          (2 * (2 * a * Crow) * BX_cent) *
            (|u| ^ r * Real.exp (σ₀ * a * |u|) * (if 0 < u then Real.exp (-(a * u)) else 0))) :=
        (hkX_r.1.const_mul _).add (heA.1.const_mul _)
      rw [hGX_rew, integral_add hGX12_int (heP.1.const_mul _),
        integral_add (hkX_r.1.const_mul _) (heA.1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, heA.2, heP.2]
      have h1 : 2 * refMu ν β * (CF0 * P ^ (3 / 2 : ℝ)) * ∫ u, |u| ^ r * Real.exp (σ₀ * a * |u|) * kX u ≤
          2 * CF0 * CkX * a * P / a ^ r := by
        have hCkX_nn : 0 ≤ CkX := by dsimp only [CkX]; split_ifs <;> assumption
        have hsqP_pos : 0 < √P := Real.sqrt_pos.mpr hP_pos
        calc _ ≤ 2 * refMu ν β * (CF0 * (P * √P)) * (CkX / (√P * a ^ r)) := by
              rw [hP_rpow32]; exact mul_le_mul_of_nonneg_left hkX_r.2 (by positivity)
          _ = 2 * CF0 * CkX * (refMu ν β * P) / a ^ r := by field_simp [hsqP_pos.ne', (pow_pos ha_pos r).ne']
          _ ≤ 2 * CF0 * CkX * (a * P) / a ^ r := by
              refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le r)
              exact mul_le_mul_of_nonneg_left (hμP_le1.trans (by nlinarith only [ha_ge1, hP_ge1])) (by positivity)
          _ = 2 * CF0 * CkX * a * P / a ^ r := by ring
      have h2 : 2 * (2 * a * Crow) * BX_cent * ((r.factorial : ℝ) / (a - σ₀ * a) ^ (r + 1)) ≤
          (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BX_cent * a * P / a ^ r := by
        calc _ ≤ 2 * (2 * a * Crow) * BX_cent * ((r.factorial : ℝ) * 2 ^ (r + 1) / a ^ (r + 1)) :=
              mul_le_mul_of_nonneg_left hpow_a (by positivity)
          _ = (r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent / a ^ r := by
              rw [pow_succ a r, show (2 : ℝ) ^ (r + 3) = 4 * 2 ^ (r + 1) by rw [show r + 3 = (r + 1) + 2 by omega, pow_add]; ring]
              field_simp [ha_pos.ne', (pow_pos ha_pos r).ne']; ring
          _ ≤ (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BX_cent * a * P / a ^ r := by
              refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le r)
              have h1_le : (1 : ℝ) ≤ 2 * a * P := by nlinarith only [ha_ge1, hP_ge1]
              have hpow4 : (2 : ℝ) ^ (r + 4) = 2 * 2 ^ (r + 3) := by rw [pow_succ]; ring
              have hfac : 0 ≤ (r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent := by positivity
              rw [hpow4]
              calc (r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent
                  = ((r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent) * 1 := (mul_one _).symm
                _ ≤ ((r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent) * (2 * a * P) := mul_le_mul_of_nonneg_left h1_le hfac
                _ = (r.factorial : ℝ) * (2 * 2 ^ (r + 3)) * Crow * BX_cent * a * P := by ring
      have h3 : 2 * (2 * a * Crow) * (2 * Crow * CFa) * ((r.factorial : ℝ) / (P - σ₀ * a) ^ (r + 1)) ≤
          (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BX_cent * a * P / a ^ r := by
        have hle_BX : 2 * Crow * CFa ≤ BX_cent := by dsimp only [BX_cent]; linarith only [hCchi]
        calc _ ≤ 2 * (2 * a * Crow) * BX_cent * ((r.factorial : ℝ) * 2 ^ (r + 1) / P ^ (r + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hle_BX (by positivity)) hpow_P (by positivity) (by positivity)
          _ ≤ 2 * (2 * a * Crow) * BX_cent * ((r.factorial : ℝ) * 2 ^ (r + 1) / a ^ (r + 1)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (pow_pos ha_pos _) hPa_pow) (by positivity)
          _ = (r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent / a ^ r := by
              rw [pow_succ a r, show (2 : ℝ) ^ (r + 3) = 4 * 2 ^ (r + 1) by rw [show r + 3 = (r + 1) + 2 by omega, pow_add]; ring]
              field_simp [ha_pos.ne', (pow_pos ha_pos r).ne']; ring
          _ ≤ (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BX_cent * a * P / a ^ r := by
              refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le r)
              have h1_le : (1 : ℝ) ≤ 2 * a * P := by nlinarith only [ha_ge1, hP_ge1]
              have hpow4 : (2 : ℝ) ^ (r + 4) = 2 * 2 ^ (r + 3) := by rw [pow_succ]; ring
              have hfac : 0 ≤ (r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent := by positivity
              rw [hpow4]
              calc (r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent
                  = ((r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent) * 1 := (mul_one _).symm
                _ ≤ ((r.factorial : ℝ) * 2 ^ (r + 3) * Crow * BX_cent) * (2 * a * P) := mul_le_mul_of_nonneg_left h1_le hfac
                _ = (r.factorial : ℝ) * (2 * 2 ^ (r + 3)) * Crow * BX_cent * a * P := by ring
      have hpow5 : (2 : ℝ) ^ (r + 5) = 2 * 2 ^ (r + 4) := by rw [pow_succ]; ring
      have hsum : 2 * CF0 * CkX * a * P / a ^ r +
          (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BX_cent * a * P / a ^ r +
          (r.factorial : ℝ) * 2 ^ (r + 4) * Crow * BX_cent * a * P / a ^ r =
          (2 * CF0 * CkX + (r.factorial : ℝ) * 2 ^ (r + 5) * Crow * BX_cent) * a * P / a ^ r := by
        rw [hpow5]; ring
      linarith only [h1, h2, h3, hsum]
  -- Apply `weighted_conv_bound` to `GY` and `GX`!
  have hGY_nn : ∀ u, 0 ≤ GY u := fun u => by
    dsimp only [GY, BY_cent]; have := (hk_nn u).1; split_ifs <;> positivity
  have hGX_nn : ∀ u, 0 ≤ GX u := fun u => by
    dsimp only [GX, BX_cent]; have := (hk_nn u).2; split_ifs <;> positivity
  have hGY0 := hG_moms 0 (Or.inl rfl)
  have hGYq := hG_moms q (Or.inr rfl)
  have hconvY := weighted_conv_bound ha_pos (mul_pos hσ₀_pos ha_pos) (by nlinarith only [hσ₀_le, ha_pos]) q
    hGY_nn (by simpa using hGY0.1) hGYq.1
  have hconvX := weighted_conv_bound ha_pos (mul_pos hσ₀_pos ha_pos) (by nlinarith only [hσ₀_le, ha_pos]) q
    hGX_nn (by simpa using hGY0.2.1) hGYq.2.1
  let HY : ℝ → ℝ := fun t => ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * GY (t + σ)
  let HX : ℝ → ℝ := fun t => ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * GX (t + σ)
  -- Pointwise domination of `S.augYNorm C.M (S.splitKernel t (Fa, 0))` and `‖(S.splitKernel t (Fa, 0)).1‖` for `t ≠ 0`!
  let E_Y : ℝ → ℝ := fun t =>
    (if 0 < t then Real.exp (-(P * t)) * ((CFa + 2) * P) else 0) +
    (if t < 0 then Real.exp (2 * a * t) * (2 * a * (CFa + 2)) else 0) + HY t
  let E_X : ℝ → ℝ := fun t =>
    (if 0 < t then Real.exp (-(P * t)) * (CFa * P) else 0) +
    (if t < 0 then Real.exp (2 * a * t) * (2 * a * CFa) else 0) + HX t
  have hdom_pt : ∀ t : ℝ, t ≠ 0 →
      S.augYNorm C.M (S.splitKernel t (Fa, 0)) ≤ E_Y t ∧
      ‖(S.splitKernel t (Fa, 0)).1‖ ≤ E_X t := by
    intro t ht_ne
    obtain ⟨hint_t, hpos_f, hneg_f⟩ := hform t ht_ne
    -- Integrability of `σ ↦ exp(-2a σ) * GY (t + σ)` and `GX (t + σ)` on `Ioi 0`
    have hGY_int_t : IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) * GY (t + σ)) (Ioi 0) := by
      have hsh : Integrable (fun σ : ℝ => Real.exp (σ₀ * a * |t + σ|) * GY (t + σ)) :=
        (by simpa using hGY0.1 : Integrable (fun u => Real.exp (σ₀ * a * |u|) * GY u)).comp_add_left t
      refine (hsh.integrableOn.const_mul (Real.exp (σ₀ * a * |t|))).mono' ?_ ?_
      · have hmG : AEStronglyMeasurable (fun σ => GY (t + σ)) (volume.restrict (Ioi 0)) := by
          have heq : (fun σ => GY (t + σ)) = fun σ => Real.exp (-(σ₀ * a * |t + σ|)) * (Real.exp (σ₀ * a * |t + σ|) * GY (t + σ)) := by
            funext σ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          rw [heq]
          exact (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_const.add continuous_id))).neg).aestronglyMeasurable.mul
            hsh.integrableOn.aestronglyMeasurable
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul hmG
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
        have hσ_pos : 0 < σ := mem_Ioi.mp hσ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hGY_nn _))]
        have h1 : Real.exp (-(2 * a * σ)) ≤ Real.exp (σ₀ * a * |t|) * Real.exp (σ₀ * a * |t + σ|) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : 0 ≤ σ₀ * a * |t| + σ₀ * a * |t + σ| := by positivity
          nlinarith only [this, ha_pos, hσ_pos]
        exact mul_le_mul_of_nonneg_right h1 (hGY_nn _) |>.trans_eq (mul_assoc _ _ _)
    have hGX_int_t : IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) * GX (t + σ)) (Ioi 0) := by
      have hsh : Integrable (fun σ : ℝ => Real.exp (σ₀ * a * |t + σ|) * GX (t + σ)) :=
        (by simpa using hGY0.2.1 : Integrable (fun u => Real.exp (σ₀ * a * |u|) * GX u)).comp_add_left t
      refine (hsh.integrableOn.const_mul (Real.exp (σ₀ * a * |t|))).mono' ?_ ?_
      · have hmG : AEStronglyMeasurable (fun σ => GX (t + σ)) (volume.restrict (Ioi 0)) := by
          have heq : (fun σ => GX (t + σ)) = fun σ => Real.exp (-(σ₀ * a * |t + σ|)) * (Real.exp (σ₀ * a * |t + σ|) * GX (t + σ)) := by
            funext σ; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          rw [heq]
          exact (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_const.add continuous_id))).neg).aestronglyMeasurable.mul
            hsh.integrableOn.aestronglyMeasurable
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul hmG
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
        have hσ_pos : 0 < σ := mem_Ioi.mp hσ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hGX_nn _))]
        have h1 : Real.exp (-(2 * a * σ)) ≤ Real.exp (σ₀ * a * |t|) * Real.exp (σ₀ * a * |t + σ|) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : 0 ≤ σ₀ * a * |t| + σ₀ * a * |t + σ| := by positivity
          nlinarith only [this, ha_pos, hσ_pos]
        exact mul_le_mul_of_nonneg_right h1 (hGX_nn _) |>.trans_eq (mul_assoc _ _ _)
    let I_t : AugSpace a := ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)
    have hIt_dom : R10.pairFormDomain D.ha I_t.1 := by
      have hsk_dom := splitKernel_mem_pairFormDomain S hPhi_dom ht_ne (Fa, 0)
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · have heq : I_t = -(Real.exp (2 * a * t) • (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ))) -
            S.splitKernel t (Fa, 0) := by
          calc I_t = -(Real.exp (2 * a * t) • (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ))) -
                (-(Real.exp (2 * a * t) • (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ))) - I_t) := by abel
            _ = _ := by rw [← hneg_f ht_neg]
        rw [heq]; exact ((hFa_fd.smul _).smul _).neg.sub hsk_dom
      · have heq : I_t = (P * Real.exp (-(P * t)) / (2 * a + P)) • (Fa, (-1 : ℂ)) - S.splitKernel t (Fa, 0) := by
          calc I_t = (P * Real.exp (-(P * t)) / (2 * a + P)) • (Fa, (-1 : ℂ)) -
                ((P * Real.exp (-(P * t)) / (2 * a + P)) • (Fa, (-1 : ℂ)) - I_t) := by abel
            _ = _ := by rw [← hpos_f ht_pos]
        rw [heq]; exact (hFa_fd.smul _).sub hsk_dom
    have hne_ae : ∀ᵐ σ ∂(volume.restrict (Ioi (0 : ℝ))), t + σ ≠ 0 := by
      rw [ae_iff]
      have hsub : {σ : ℝ | ¬ (t + σ ≠ 0)} ⊆ {-t} := fun σ h => by
        simp only [Set.mem_ofPred_eq, not_not] at h
        show σ = -t; linarith
      exact measure_mono_null hsub (by simp)
    have hconv_ae_dom : ∀ᵐ σ ∂(volume.restrict (Ioi (0 : ℝ))),
        R10.pairFormDomain D.ha (Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)).1 := by
      filter_upwards [hne_ae] with σ hσ_ne
      exact (splitKernel_mem_pairFormDomain S hPhi_dom hσ_ne (DF, 0)).smul _
    have hconv_Y_int : IntegrableOn (fun σ : ℝ => S.augYNorm C.M (Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0))) (Ioi 0) := by
      refine hGY_int_t.mono' (aestronglyMeasurable_augYNorm_of_aestronglyMeasurable S C hP_gt1 hc0_lt_P
        hint_t.aestronglyMeasurable hconv_ae_dom) ?_
      filter_upwards [hne_ae] with σ hσ_ne
      rw [Real.norm_eq_abs, abs_of_nonneg (augYNorm_nonneg S C.M _)]
      have hsm := augYNorm_smul_le S C.M hP_pos (Real.exp (-(2 * a * σ)) : ℂ)
        (x := S.splitKernel (t + σ) (DF, 0)) (splitKernel_mem_pairFormDomain S hPhi_dom hσ_ne (DF, 0))
      rw [← Complex.coe_algebraMap, algebraMap_smul, Complex.coe_algebraMap, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hsm
      exact hsm.trans (mul_le_mul_of_nonneg_left (hDF_bd (t + σ) hσ_ne).1 (Real.exp_pos _).le)
    have hIt_Y : S.augYNorm C.M I_t ≤ HY t := by
      refine (augYNorm_integral_le S C hP_gt1 hc0_lt_P hint_t hconv_ae_dom hIt_dom hconv_Y_int).trans ?_
      refine integral_mono_ae hconv_Y_int hGY_int_t ?_
      filter_upwards [hne_ae] with σ hσ_ne
      have hsm := augYNorm_smul_le S C.M hP_pos (Real.exp (-(2 * a * σ)) : ℂ)
        (x := S.splitKernel (t + σ) (DF, 0)) (splitKernel_mem_pairFormDomain S hPhi_dom hσ_ne (DF, 0))
      rw [← Complex.coe_algebraMap, algebraMap_smul, Complex.coe_algebraMap, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hsm
      exact hsm.trans (mul_le_mul_of_nonneg_left (hDF_bd (t + σ) hσ_ne).1 (Real.exp_pos _).le)
    have hIt_X : ‖I_t.1‖ ≤ HX t := by
      have hf1_int : IntegrableOn (fun σ : ℝ => (Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)).1) (Ioi 0) :=
        ((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integrable_comp hint_t
      have hI1 : I_t.1 = ∫ σ in Ioi (0 : ℝ), (Real.exp (-(2 * a * σ)) • S.splitKernel (t + σ) (DF, 0)).1 :=
        (((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integral_comp_comm hint_t).symm
      rw [hI1]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hf1_int.norm hGX_int_t ?_)
      filter_upwards [hne_ae] with σ hσ_ne
      rw [Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hDF_bd (t + σ) hσ_ne).2 (Real.exp_pos _).le
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have hnot : ¬ (0 < t) := not_lt.mpr ht_neg.le
      rw [hneg_f ht_neg]
      dsimp only [E_Y, E_X]
      simp only [hnot, ht_neg, ↓reduceIte, zero_add]
      have hratio_le : 2 * a / (2 * a + P) ≤ 2 * a / P :=
        div_le_div_of_nonneg_left (by positivity) hP_pos (by linarith only [ha_pos])
      have hP_rat_le1 : P / (2 * a + P) ≤ 1 := (div_le_one h2aP_pos).mpr (by linarith only [ha_pos])
      have hterm_Y : S.augYNorm C.M (-(Real.exp (2 * a * t) •
          (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ)))) ≤
          Real.exp (2 * a * t) * (2 * a * (CFa + 2)) := by
        let vt : AugSpace a := (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ))
        have hvt_fd : R10.pairFormDomain D.ha vt.1 := hFa_fd.smul _
        have hneg_sm : S.augYNorm C.M (-(Real.exp (2 * a * t) • vt)) ≤
            Real.exp (2 * a * t) * S.augYNorm C.M vt := by
          have := augYNorm_smul_le S C.M hP_pos (-(Real.exp (2 * a * t) : ℂ)) (x := vt) hvt_fd
          rw [neg_smul, ← Complex.coe_algebraMap, algebraMap_smul, Complex.coe_algebraMap, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
          exact this
        refine hneg_sm.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        unfold FiveModeData.augYNorm R10.y0C2Norm
        have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP_pos ((2 * a / (2 * a + P) : ℝ) : ℂ) hFa_fd
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) h2aP_pos)] at h1
        have h1' : (2 * a / (2 * a + P)) * R10.y0Norm D.ha D.prof P C.M Fa ≤ 2 * a * CFa := by
          calc _ ≤ (2 * a / P) * (CFa * P) := mul_le_mul hratio_le hFa_y0 (R10.y0Norm_nonneg _ _ _ _ _) (by positivity)
            _ = 2 * a * CFa := by field_simp [hP_pos.ne']
        have h2 : ‖((P / (2 * a + P) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hP_pos h2aP_pos)]; exact hP_rat_le1
        have h3 : ‖(P : ℂ) * S.ellCLM (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa)‖ ≤ 2 * a := by
          rw [map_smul, hell_Fa, smul_eq_mul, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hP_pos, abs_of_pos (div_pos (by positivity) h2aP_pos)]
          calc P * (2 * a / (2 * a + P)) ≤ P * (2 * a / P) := mul_le_mul_of_nonneg_left hratio_le hP_pos.le
            _ = 2 * a := by field_simp [hP_pos.ne']
        linarith only [h1, h1', h2, h3, ha_ge1]
      have hterm_X : ‖(-(Real.exp (2 * a * t) • (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ)))).1‖ ≤
          Real.exp (2 * a * t) * (2 * a * CFa) := by
        simp only [Prod.fst_neg, Prod.smul_fst, norm_neg, norm_smul, Real.norm_eq_abs, Complex.norm_real,
          abs_of_pos (Real.exp_pos _)]
        rw [abs_of_pos (div_pos (by positivity) h2aP_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc 2 * a / (2 * a + P) * ‖Fa‖ ≤ (2 * a / P) * (CFa * P) := mul_le_mul hratio_le hFa_X2 (norm_nonneg _) (by positivity)
          _ = 2 * a * CFa := by field_simp [hP_pos.ne']
      let vt0 : AugSpace a := -(Real.exp (2 * a * t) • (((2 * a / (2 * a + P) : ℝ) : ℂ) • Fa, ((P / (2 * a + P) : ℝ) : ℂ)))
      have hvt0_fd : R10.pairFormDomain D.ha vt0.1 := by
        simpa only [vt0, Prod.fst_neg, Prod.smul_fst, ← algebraMap_smul ℂ (Real.exp (2 * a * t))] using
          ((hFa_fd.smul _).smul _).neg
      refine ⟨(augYNorm_sub_le S C.M hP_pos (x := vt0) (y := I_t) hvt0_fd hIt_dom).trans (add_le_add hterm_Y hIt_Y), ?_⟩
      exact (norm_sub_le _ _).trans (add_le_add hterm_X hIt_X)
    · have hnot : ¬ (t < 0) := not_lt.mpr ht_pos.le
      rw [hpos_f ht_pos]
      dsimp only [E_Y, E_X]
      simp only [ht_pos, hnot, ↓reduceIte, add_zero]
      have hP_rat_le1 : P / (2 * a + P) ≤ 1 := (div_le_one h2aP_pos).mpr (by linarith only [ha_pos])
      have hcoeff_le : P * Real.exp (-(P * t)) / (2 * a + P) ≤ Real.exp (-(P * t)) := by
        rw [mul_div_right_comm]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hP_rat_le1
      have hFa1_augY : S.augYNorm C.M (Fa, (-1 : ℂ)) ≤ (CFa + 2) * P := by
        unfold FiveModeData.augYNorm R10.y0C2Norm
        rw [hell_Fa, mul_one, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP_pos]
        linarith only [hFa_y0, hP_ge1]
      have hterm_Y : S.augYNorm C.M ((P * Real.exp (-(P * t)) / (2 * a + P)) • (Fa, (-1 : ℂ))) ≤
          Real.exp (-(P * t)) * ((CFa + 2) * P) := by
        have := augYNorm_smul_le S C.M hP_pos ((P * Real.exp (-(P * t)) / (2 * a + P) : ℝ) : ℂ) (x := (Fa, (-1 : ℂ))) hFa_fd
        rw [← Complex.coe_algebraMap, algebraMap_smul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos (mul_pos hP_pos (Real.exp_pos _)) h2aP_pos)] at this
        exact this.trans (mul_le_mul hcoeff_le hFa1_augY (augYNorm_nonneg _ _ _) (Real.exp_pos _).le)
      have hterm_X : ‖((P * Real.exp (-(P * t)) / (2 * a + P)) • (Fa, (-1 : ℂ))).1‖ ≤
          Real.exp (-(P * t)) * (CFa * P) := by
        rw [Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos hP_pos (Real.exp_pos _)) h2aP_pos)]
        exact mul_le_mul hcoeff_le hFa_X2 (norm_nonneg _) (Real.exp_pos _).le
      let vp0 : AugSpace a := (P * Real.exp (-(P * t)) / (2 * a + P)) • (Fa, (-1 : ℂ))
      have hvp0_fd : R10.pairFormDomain D.ha vp0.1 := by
        simpa only [vp0, Prod.smul_fst, ← algebraMap_smul ℂ (P * Real.exp (-(P * t)) / (2 * a + P))] using hFa_fd.smul _
      refine ⟨(augYNorm_sub_le S C.M hP_pos (x := vp0) (y := I_t) hvp0_fd hIt_dom).trans (add_le_add hterm_Y hIt_Y), ?_⟩
      exact (norm_sub_le _ _).trans (add_le_add hterm_X hIt_X)
  -- Integrability and moment bounds of `|t|^q exp(σ₀ a |t|) * E_Y t` and `E_X t`!
  have heP_q := hexp_pos_int q P (by linarith only [hαP_pos])
  have he2a_neg : Integrable (fun t : ℝ => |t| ^ q * Real.exp (σ₀ * a * |t|) * (if t < 0 then Real.exp (2 * a * t) else 0)) ∧
      (∫ t : ℝ, |t| ^ q * Real.exp (σ₀ * a * |t|) * (if t < 0 then Real.exp (2 * a * t) else 0)) =
        (q.factorial : ℝ) / (2 * a - σ₀ * a) ^ (q + 1) := by
    have hg := gamma_exp_moment_Iio q hα2a_pos
    have hrew : (fun t : ℝ => |t| ^ q * Real.exp (σ₀ * a * |t|) * (if t < 0 then Real.exp (2 * a * t) else 0)) =
        Set.indicator (Iio 0) (fun t => |t| ^ q * Real.exp (-((2 * a - σ₀ * a) * |t|))) := by
      funext t
      by_cases ht : t < 0
      · rw [Set.indicator_of_mem ht, abs_of_neg ht]; simp only [ht, ↓reduceIte]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem ht]; simp only [ht, ↓reduceIte, mul_zero]
    rw [hrew, integrable_indicator_iff measurableSet_Iio, integral_indicator measurableSet_Iio]
    exact hg
  have hEY_rew : (fun t => |t| ^ q * Real.exp (σ₀ * a * |t|) * E_Y t) =
      fun t => ((CFa + 2) * P) * (|t| ^ q * Real.exp (σ₀ * a * |t|) * (if 0 < t then Real.exp (-(P * t)) else 0)) +
        (2 * a * (CFa + 2)) * (|t| ^ q * Real.exp (σ₀ * a * |t|) * (if t < 0 then Real.exp (2 * a * t) else 0)) +
        |t| ^ q * Real.exp (σ₀ * a * |t|) * HY t := by funext t; dsimp only [E_Y]; split_ifs <;> ring
  have hEX_rew : (fun t => |t| ^ q * Real.exp (σ₀ * a * |t|) * E_X t) =
      fun t => (CFa * P) * (|t| ^ q * Real.exp (σ₀ * a * |t|) * (if 0 < t then Real.exp (-(P * t)) else 0)) +
        (2 * a * CFa) * (|t| ^ q * Real.exp (σ₀ * a * |t|) * (if t < 0 then Real.exp (2 * a * t) else 0)) +
        |t| ^ q * Real.exp (σ₀ * a * |t|) * HX t := by funext t; dsimp only [E_X]; split_ifs <;> ring
  have hEY_int : Integrable (fun t => |t| ^ q * Real.exp (σ₀ * a * |t|) * E_Y t) := by
    rw [hEY_rew]; exact ((heP_q.1.const_mul _).add (he2a_neg.1.const_mul _)).add hconvY.1
  have hEX_int : Integrable (fun t => |t| ^ q * Real.exp (σ₀ * a * |t|) * E_X t) := by
    rw [hEX_rew]; exact ((heP_q.1.const_mul _).add (he2a_neg.1.const_mul _)).add hconvX.1
  -- `AEStronglyMeasurable` of `t ↦ S.splitKernel t (Fa, 0)` on `ℝ` via `aestronglyMeasurable_splitKernel_of` at `s = 0` + neg!
  have hsk_meas : AEStronglyMeasurable (fun t : ℝ => S.splitKernel t (Fa, 0)) volume := by
    have h1 := aestronglyMeasurable_splitKernel_of S 0 MeasurableSet.univ (aestronglyMeasurable_const (b := (Fa, (0 : ℂ))))
    rw [Measure.restrict_univ] at h1
    have hcomp := h1.comp_quasiMeasurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    simpa only [Function.comp_def, zero_sub, neg_neg] using hcomp
  have hsk_dom_ae : ∀ᵐ t ∂volume, R10.pairFormDomain D.ha (S.splitKernel t (Fa, 0)).1 := by
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
    exact splitKernel_mem_pairFormDomain S hPhi_dom ht (Fa, 0)
  have hfY_meas : AEStronglyMeasurable fY volume := by
    have hm1 := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable S C hP_gt1 hc0_lt_P
      (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])
    rw [Measure.restrict_univ] at hm1
    exact ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable.mul hm1
  have hfX_meas : AEStronglyMeasurable fX volume :=
    ((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable.mul
      (continuous_fst.comp_aestronglyMeasurable hsk_meas).norm
  have hfY_int : Integrable fY := by
    refine hEY_int.mono' hfY_meas ?_
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos _).le) (augYNorm_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (hdom_pt t ht).1 (by positivity)
  have hfX_int : Integrable fX := by
    refine hEX_int.mono' hfX_meas ?_
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) q) (Real.exp_pos _).le) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hdom_pt t ht).2 (by positivity)
  -- Final integral comparisons!
  have hP_q_pow : (q.factorial : ℝ) / (P - σ₀ * a) ^ (q + 1) ≤ (q.factorial : ℝ) * 2 ^ (q + 1) / P ^ (q + 1) := by
    calc _ ≤ (q.factorial : ℝ) / (P / 2) ^ (q + 1) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (half_pos hP_pos) _) (pow_le_pow_left₀ (half_pos hP_pos).le hαP_ge _)
      _ = (q.factorial : ℝ) * 2 ^ (q + 1) / P ^ (q + 1) := by rw [div_pow]; field_simp [hP_pos.ne']
  have h2a_q_pow : (q.factorial : ℝ) / (2 * a - σ₀ * a) ^ (q + 1) ≤ (q.factorial : ℝ) / a ^ (q + 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos ha_pos _) (pow_le_pow_left₀ ha_pos.le hα2a_ge _)
  have haq_le_Pq : a ^ q ≤ P ^ q := pow_le_pow_left₀ ha_pos.le (by linarith only [ha_le_P2, ha_pos]) _
  refine ⟨hfY_int, hfX_int, ?_, ?_⟩
  · have hmono : (∫ t : ℝ, fY t) ≤ ∫ t : ℝ, |t| ^ q * Real.exp (σ₀ * a * |t|) * E_Y t := by
      refine integral_mono_ae hfY_int hEY_int ?_
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
      exact mul_le_mul_of_nonneg_left (hdom_pt t ht).1 (by positivity)
    refine hmono.trans ?_
    have hEY12_int : Integrable (fun t =>
        ((CFa + 2) * P) * (|t| ^ q * Real.exp (σ₀ * a * |t|) * (if 0 < t then Real.exp (-(P * t)) else 0)) +
        (2 * a * (CFa + 2)) * (|t| ^ q * Real.exp (σ₀ * a * |t|) * (if t < 0 then Real.exp (2 * a * t) else 0))) :=
      (heP_q.1.const_mul _).add (he2a_neg.1.const_mul _)
    rw [hEY_rew, integral_add hEY12_int hconvY.1,
      integral_add (heP_q.1.const_mul _) (he2a_neg.1.const_mul _),
      integral_const_mul, integral_const_mul, heP_q.2, he2a_neg.2]
    have ht1 : (CFa + 2) * P * ((q.factorial : ℝ) / (P - σ₀ * a) ^ (q + 1)) ≤
        (q.factorial : ℝ) * 2 ^ (q + 1) * (CFa + 2) / a ^ q := by
      calc _ ≤ (CFa + 2) * P * ((q.factorial : ℝ) * 2 ^ (q + 1) / P ^ (q + 1)) := mul_le_mul_of_nonneg_left hP_q_pow (by positivity)
        _ = (q.factorial : ℝ) * 2 ^ (q + 1) * (CFa + 2) / P ^ q := by rw [pow_succ]; field_simp [hP_pos.ne', (pow_pos hP_pos q).ne']; ring
        _ ≤ (q.factorial : ℝ) * 2 ^ (q + 1) * (CFa + 2) / a ^ q :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos ha_pos q) haq_le_Pq
    have ht2 : 2 * a * (CFa + 2) * ((q.factorial : ℝ) / (2 * a - σ₀ * a) ^ (q + 1)) ≤
        (q.factorial : ℝ) * 2 * (CFa + 2) / a ^ q := by
      calc _ ≤ 2 * a * (CFa + 2) * ((q.factorial : ℝ) / a ^ (q + 1)) := mul_le_mul_of_nonneg_left h2a_q_pow (by positivity)
        _ = (q.factorial : ℝ) * 2 * (CFa + 2) / a ^ q := by rw [pow_succ]; field_simp [ha_pos.ne', (pow_pos ha_pos q).ne']
    have ht3 : (∫ t : ℝ, |t| ^ q * Real.exp (σ₀ * a * |t|) * HY t) ≤
        (2 ^ (q + 2) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
          (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * BY_cent) / a ^ q := by
      have hBY_nn : 0 ≤ BY_cent := by dsimp only [BY_cent]; positivity
      have hM0_bd : (∫ u : ℝ, Real.exp (σ₀ * a * |u|) * GY u) ≤ (2 * CF0 * C0Y + 32 * Crow * BY_cent) * a := by
        have h := hGY0.2.2.1
        simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, div_one, ↓reduceIte] at h
        norm_num at h; exact h
      have hMq_bd : (∫ u : ℝ, |u| ^ q * Real.exp (σ₀ * a * |u|) * GY u) ≤
          (2 * CF0 * (if q = 0 then C0Y else CqY) + (q.factorial : ℝ) * 2 ^ (q + 5) * Crow * BY_cent) * a / a ^ q :=
        hGYq.2.2.1
      have hif_le : (if q = 0 then C0Y else CqY) ≤ CqY + (q.factorial : ℝ) * C0Y := by
        split_ifs with hq0
        · subst hq0; simp [hCqY]
        · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q.factorial) hC0Y]
      have hMq_bd' : (∫ u : ℝ, |u| ^ q * Real.exp (σ₀ * a * |u|) * GY u) ≤
          (2 * CF0 * (CqY + (q.factorial : ℝ) * C0Y) + (q.factorial : ℝ) * 2 ^ (q + 5) * Crow * BY_cent) * a / a ^ q := by
        refine hMq_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha_pos.le) (pow_nonneg ha_pos.le q))
        nlinarith only [hif_le, hCF0]
      have hc1 : (2 ^ q / a) * (∫ u : ℝ, |u| ^ q * Real.exp (σ₀ * a * |u|) * GY u) ≤
          (2 ^ (q + 1) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BY_cent) / a ^ q := by
        calc _ ≤ (2 ^ q / a) * ((2 * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
              (q.factorial : ℝ) * 2 ^ (q + 5) * Crow * BY_cent) * a / a ^ q) :=
              mul_le_mul_of_nonneg_left hMq_bd' (by positivity)
          _ = (2 ^ (q + 1) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
              (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BY_cent) / a ^ q := by
              rw [show (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 by rw [pow_succ],
                show (2 : ℝ) ^ (2 * q + 5) = 2 ^ q * 2 ^ (q + 5) by rw [← pow_add]; congr 1; omega]
              field_simp [ha_pos.ne', (pow_pos ha_pos q).ne']
      have hc2 : (2 ^ q * (q.factorial : ℝ) / a ^ (q + 1)) * (∫ u : ℝ, Real.exp (σ₀ * a * |u|) * GY u) ≤
          (2 ^ (q + 1) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BY_cent) / a ^ q := by
        have hpow_le : (2 : ℝ) ^ q * 32 ≤ 2 ^ (2 * q + 5) := by
          rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc _ ≤ (2 ^ q * (q.factorial : ℝ) / a ^ (q + 1)) * ((2 * CF0 * C0Y + 32 * Crow * BY_cent) * a) :=
              mul_le_mul_of_nonneg_left hM0_bd (by positivity)
          _ = (2 ^ (q + 1) * CF0 * ((q.factorial : ℝ) * C0Y) +
              (q.factorial : ℝ) * (2 ^ q * 32) * Crow * BY_cent) / a ^ q := by
              rw [pow_succ a q, show (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 by rw [pow_succ]]
              field_simp [ha_pos.ne', (pow_pos ha_pos q).ne']
          _ ≤ (2 ^ (q + 1) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
              (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BY_cent) / a ^ q := by
              refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (pow_nonneg ha_pos.le q)
              · exact mul_le_mul_of_nonneg_left (by linarith only [hCqY]) (by positivity)
              · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) hCrow) hBY_nn
      have hle_sum : (2 ^ (q + 1) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BY_cent) / a ^ q +
          (2 ^ (q + 1) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BY_cent) / a ^ q ≤
          (2 ^ (q + 2) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * BY_cent) / a ^ q := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le q)
        have hp1 : (2 : ℝ) ^ (q + 2) = 2 * 2 ^ (q + 1) := by rw [pow_succ]; ring
        have hp2 : (2 : ℝ) ^ (2 * q + 8) = 8 * 2 ^ (2 * q + 5) := by rw [show 2 * q + 8 = (2 * q + 5) + 3 by omega, pow_add]; ring
        have hfac : 0 ≤ (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BY_cent := by positivity
        rw [hp1, hp2]; linarith only [hfac]
      exact hconvY.2.trans ((add_le_add hc1 hc2).trans hle_sum)
    have hcomb12 : (q.factorial : ℝ) * 2 ^ (q + 1) * (CFa + 2) / a ^ q +
        (q.factorial : ℝ) * 2 * (CFa + 2) / a ^ q ≤
        (q.factorial : ℝ) * 2 ^ (q + 4) * (CFa + 2) / a ^ q := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le q)
      have hp1 : (2 : ℝ) ^ (q + 1) + 2 ≤ 2 ^ (q + 4) := by
        have h1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
        rw [show (2 : ℝ) ^ (q + 4) = 16 * 2 ^ q by rw [pow_add]; ring,
          show (2 : ℝ) ^ (q + 1) = 2 * 2 ^ q by rw [pow_add]; ring]
        linarith only [h1]
      have hfac : 0 ≤ (q.factorial : ℝ) * (CFa + 2) := by positivity
      calc (q.factorial : ℝ) * 2 ^ (q + 1) * (CFa + 2) + (q.factorial : ℝ) * 2 * (CFa + 2)
          = (q.factorial : ℝ) * (CFa + 2) * (2 ^ (q + 1) + 2) := by ring
        _ ≤ (q.factorial : ℝ) * (CFa + 2) * 2 ^ (q + 4) := mul_le_mul_of_nonneg_left hp1 hfac
        _ = (q.factorial : ℝ) * 2 ^ (q + 4) * (CFa + 2) := by ring
    have hadd_div : (q.factorial : ℝ) * 2 ^ (q + 4) * (CFa + 2) / a ^ q +
        (2 ^ (q + 2) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
          (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * BY_cent) / a ^ q =
        ((q.factorial : ℝ) * 2 ^ (q + 4) * (CFa + 2) +
          2 ^ (q + 2) * CF0 * (CqY + (q.factorial : ℝ) * C0Y) +
          (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * BY_cent) / a ^ q := by ring
    linarith only [ht1, ht2, ht3, hcomb12, hadd_div]
  · have hmono : (∫ t : ℝ, fX t) ≤ ∫ t : ℝ, |t| ^ q * Real.exp (σ₀ * a * |t|) * E_X t := by
      refine integral_mono_ae hfX_int hEX_int ?_
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
      exact mul_le_mul_of_nonneg_left (hdom_pt t ht).2 (by positivity)
    refine hmono.trans ?_
    have hEX12_int : Integrable (fun t =>
        (CFa * P) * (|t| ^ q * Real.exp (σ₀ * a * |t|) * (if 0 < t then Real.exp (-(P * t)) else 0)) +
        (2 * a * CFa) * (|t| ^ q * Real.exp (σ₀ * a * |t|) * (if t < 0 then Real.exp (2 * a * t) else 0))) :=
      (heP_q.1.const_mul _).add (he2a_neg.1.const_mul _)
    rw [hEX_rew, integral_add hEX12_int hconvX.1,
      integral_add (heP_q.1.const_mul _) (he2a_neg.1.const_mul _),
      integral_const_mul, integral_const_mul, heP_q.2, he2a_neg.2]
    have ht1 : CFa * P * ((q.factorial : ℝ) / (P - σ₀ * a) ^ (q + 1)) ≤
        (q.factorial : ℝ) * 2 ^ (q + 1) * CFa * P / a ^ q := by
      calc _ ≤ CFa * P * ((q.factorial : ℝ) * 2 ^ (q + 1) / P ^ (q + 1)) := mul_le_mul_of_nonneg_left hP_q_pow (by positivity)
        _ = (q.factorial : ℝ) * 2 ^ (q + 1) * CFa / P ^ q := by rw [pow_succ]; field_simp [hP_pos.ne', (pow_pos hP_pos q).ne']; ring
        _ ≤ (q.factorial : ℝ) * 2 ^ (q + 1) * CFa * P / a ^ q := by
            refine (div_le_div_of_nonneg_left (by positivity) (pow_pos ha_pos q) haq_le_Pq).trans ?_
            refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le q)
            exact le_mul_of_one_le_right (by positivity) hP_ge1
    have ht2 : 2 * a * CFa * ((q.factorial : ℝ) / (2 * a - σ₀ * a) ^ (q + 1)) ≤
        (q.factorial : ℝ) * 2 * CFa * P / a ^ q := by
      calc _ ≤ 2 * a * CFa * ((q.factorial : ℝ) / a ^ (q + 1)) := mul_le_mul_of_nonneg_left h2a_q_pow (by positivity)
        _ = (q.factorial : ℝ) * 2 * CFa / a ^ q := by rw [pow_succ]; field_simp [ha_pos.ne', (pow_pos ha_pos q).ne']
        _ ≤ (q.factorial : ℝ) * 2 * CFa * P / a ^ q := by
            refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le q)
            exact le_mul_of_one_le_right (by positivity) hP_ge1
    have ht3 : (∫ t : ℝ, |t| ^ q * Real.exp (σ₀ * a * |t|) * HX t) ≤
        (2 ^ (q + 2) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
          (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * BX_cent) * P / a ^ q := by
      have hBX_nn : 0 ≤ BX_cent := by dsimp only [BX_cent]; positivity
      have hM0_bd : (∫ u : ℝ, Real.exp (σ₀ * a * |u|) * GX u) ≤ (2 * CF0 * C0X + 32 * Crow * BX_cent) * a * P := by
        have h := hGY0.2.2.2
        simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, div_one, ↓reduceIte] at h
        norm_num at h; exact h
      have hMq_bd : (∫ u : ℝ, |u| ^ q * Real.exp (σ₀ * a * |u|) * GX u) ≤
          (2 * CF0 * (if q = 0 then C0X else CqX) + (q.factorial : ℝ) * 2 ^ (q + 5) * Crow * BX_cent) * a * P / a ^ q :=
        hGYq.2.2.2
      have hif_le : (if q = 0 then C0X else CqX) ≤ CqX + (q.factorial : ℝ) * C0X := by
        split_ifs with hq0
        · subst hq0; simp [hCqX]
        · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q.factorial) hC0X]
      have hMq_bd' : (∫ u : ℝ, |u| ^ q * Real.exp (σ₀ * a * |u|) * GX u) ≤
          (2 * CF0 * (CqX + (q.factorial : ℝ) * C0X) + (q.factorial : ℝ) * 2 ^ (q + 5) * Crow * BX_cent) * a * P / a ^ q := by
        refine hMq_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ ha_pos.le) hP_pos.le) (pow_nonneg ha_pos.le q))
        nlinarith only [hif_le, hCF0]
      have hc1 : (2 ^ q / a) * (∫ u : ℝ, |u| ^ q * Real.exp (σ₀ * a * |u|) * GX u) ≤
          (2 ^ (q + 1) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BX_cent) * P / a ^ q := by
        calc _ ≤ (2 ^ q / a) * ((2 * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
              (q.factorial : ℝ) * 2 ^ (q + 5) * Crow * BX_cent) * a * P / a ^ q) :=
              mul_le_mul_of_nonneg_left hMq_bd' (by positivity)
          _ = (2 ^ (q + 1) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
              (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BX_cent) * P / a ^ q := by
              rw [show (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 by rw [pow_succ],
                show (2 : ℝ) ^ (2 * q + 5) = 2 ^ q * 2 ^ (q + 5) by rw [← pow_add]; congr 1; omega]
              field_simp [ha_pos.ne', (pow_pos ha_pos q).ne']
      have hc2 : (2 ^ q * (q.factorial : ℝ) / a ^ (q + 1)) * (∫ u : ℝ, Real.exp (σ₀ * a * |u|) * GX u) ≤
          (2 ^ (q + 1) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BX_cent) * P / a ^ q := by
        have hpow_le : (2 : ℝ) ^ q * 32 ≤ 2 ^ (2 * q + 5) := by
          rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc _ ≤ (2 ^ q * (q.factorial : ℝ) / a ^ (q + 1)) * ((2 * CF0 * C0X + 32 * Crow * BX_cent) * a * P) :=
              mul_le_mul_of_nonneg_left hM0_bd (by positivity)
          _ = (2 ^ (q + 1) * CF0 * ((q.factorial : ℝ) * C0X) +
              (q.factorial : ℝ) * (2 ^ q * 32) * Crow * BX_cent) * P / a ^ q := by
              rw [pow_succ a q, show (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 by rw [pow_succ]]
              field_simp [ha_pos.ne', (pow_pos ha_pos q).ne']
          _ ≤ (2 ^ (q + 1) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
              (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BX_cent) * P / a ^ q := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hP_pos.le) (pow_nonneg ha_pos.le q)
              · exact mul_le_mul_of_nonneg_left (by linarith only [hCqX]) (by positivity)
              · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) hCrow) hBX_nn
      have hle_sum : (2 ^ (q + 1) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BX_cent) * P / a ^ q +
          (2 ^ (q + 1) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BX_cent) * P / a ^ q ≤
          (2 ^ (q + 2) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * BX_cent) * P / a ^ q := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le q)
        have hp1 : (2 : ℝ) ^ (q + 2) = 2 * 2 ^ (q + 1) := by rw [pow_succ]; ring
        have hp2 : (2 : ℝ) ^ (2 * q + 8) = 8 * 2 ^ (2 * q + 5) := by rw [show 2 * q + 8 = (2 * q + 5) + 3 by omega, pow_add]; ring
        rw [hp1, hp2]
        have hstep : 2 * (2 ^ (q + 1) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
            (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BX_cent) ≤
            2 * 2 ^ (q + 1) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
            (q.factorial : ℝ) * (8 * 2 ^ (2 * q + 5)) * Crow * BX_cent := by
          have hfac : 0 ≤ (q.factorial : ℝ) * 2 ^ (2 * q + 5) * Crow * BX_cent := by positivity
          linarith only [hfac]
        nlinarith only [hstep, hP_pos]
      exact hconvX.2.trans ((add_le_add hc1 hc2).trans hle_sum)
    have hcomb12 : (q.factorial : ℝ) * 2 ^ (q + 1) * CFa * P / a ^ q +
        (q.factorial : ℝ) * 2 * CFa * P / a ^ q ≤
        (q.factorial : ℝ) * 2 ^ (q + 4) * CFa * P / a ^ q := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha_pos.le q)
      have hp1 : (2 : ℝ) ^ (q + 1) + 2 ≤ 2 ^ (q + 4) := by
        have h1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
        rw [show (2 : ℝ) ^ (q + 4) = 16 * 2 ^ q by rw [pow_add]; ring,
          show (2 : ℝ) ^ (q + 1) = 2 * 2 ^ q by rw [pow_add]; ring]
        linarith only [h1]
      have hnon : 0 ≤ (q.factorial : ℝ) * CFa * P := by positivity
      nlinarith only [hp1, hnon]
    have hadd_div : (q.factorial : ℝ) * 2 ^ (q + 4) * CFa * P / a ^ q +
        (2 ^ (q + 2) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
          (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * BX_cent) * P / a ^ q =
        ((q.factorial : ℝ) * 2 ^ (q + 4) * CFa +
          2 ^ (q + 2) * CF0 * (CqX + (q.factorial : ℝ) * C0X) +
          (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Crow * BX_cent) * P / a ^ q := by ring
    linarith only [ht1, ht2, ht3, hcomb12, hadd_div]

/-- Helper: `prepFnNorm a P H J K gu gv ≥ 0` whenever `0 ≤ P` and `0 ≤ cutPoint K P`. -/
lemma prepFnNorm_nonneg {a P H J K : ℝ} (hP : 0 ≤ P) (hcut : 0 ≤ cutPoint K P) (gu gv : ℝ → ℝ) :
    0 ≤ prepFnNorm a P H J K gu gv := by
  unfold prepFnNorm prepNorm
  have h1 : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun r hr => by rcases hr with ⟨x, _, rfl⟩; positivity
  have h2 : 0 ≤ sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) :=
    Real.sSup_nonneg fun r hr => by
      rcases hr with ⟨x, hx, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (by linarith only [le_trans hcut hx]) _) (abs_nonneg _)
  have h3 : 0 ≤ P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) :=
    mul_nonneg (Real.rpow_nonneg hP _) h2
  have h0 : 0 ≤ √P * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) :=
    mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg _)
  linarith only [h0, h1, h3]

/-- Helper: any `(gu, gv)` with polynomial growth `|gu x| + |gv x| ≤ M * (1 + x)^k` (`k ≤ J`) on `[0, ∞)`
satisfies `IsPrepFinite P J K gu gv` whenever `0 ≤ cutPoint K P`. -/
lemma isPrepFinite_of_poly_bound {P J K M : ℝ} {k : ℕ} (hM : 0 ≤ M) (hk : (k : ℝ) ≤ J)
    (hcut : 0 ≤ cutPoint K P) {gu gv : ℝ → ℝ}
    (hbd : ∀ x ≥ 0, |gu x| + |gv x| ≤ M * (1 + x) ^ k) :
    IsPrepFinite P J K gu gv := by
  refine ⟨⟨M * 4 ^ k, fun x hx => ?_⟩, ⟨M, fun x hx => ?_⟩⟩
  · have h1 : (1 + x) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) k
    exact (hbd x hx.1).trans (mul_le_mul_of_nonneg_left h1 hM)
  · have hx_nn : 0 ≤ x := le_trans hcut hx
    have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx_nn]
    have h1x_pos : 0 < 1 + x := by linarith only [hx_nn]
    have hgu_le : |gu x| ≤ M * (1 + x) ^ k := by linarith only [hbd x hx_nn, abs_nonneg (gv x)]
    calc (1 + x) ^ (-J) * |gu x|
        ≤ (1 + x) ^ (-J) * (M * (1 + x) ^ k) := mul_le_mul_of_nonneg_left hgu_le (Real.rpow_nonneg h1x_pos.le _)
      _ = M * ((1 + x) ^ (-J) * (1 + x) ^ (k : ℝ)) := by rw [Real.rpow_natCast]; ring
      _ = M * (1 + x) ^ ((k : ℝ) - J) := by rw [← Real.rpow_add h1x_pos]; congr 2; ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos h1x_ge1 (by linarith only [hk])) hM
      _ = M := mul_one M

/-- Helper: `refMu ν β * refP ν β → 0` as `β → ∞` for `1/2 ≤ ν < 1` (since `μ P ~ a^{5/2} exp(-a(1-ν)/(2ν))`). -/
lemma refMu_mul_refP_eventually_le_one {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ β ≥ β₀, refMu ν β * refP ν β ≤ 1 := by
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν_pos : 0 < ν := by linarith only [hν1]
  have hc_pos : 0 < (1 - ν) / (2 * ν) := div_pos (by linarith only [hν2]) (by linarith only [hν1])
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  obtain ⟨βμ, _, hμ⟩ := refMu_asymp_canon hν1 hν2
  let Ppoly : PosPoly := PosPoly.linear 16 16 (by norm_num) (by norm_num)
  let Npoly : PosPoly := (Ppoly.mul (PosPoly.linear 1 1 one_pos zero_le_one)).mul (PosPoly.linear 1 1 one_pos zero_le_one)
  have hlim := posPoly_refA_mul_exp_neg_tendsto_zero Npoly hν_mem hc_pos
  obtain ⟨β1, hβ1⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos))
  refine ⟨max (max βcf βμ) (max β1 2),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun β hβ => ?_⟩
  have hβcf : βcf ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβμ : βμ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ1' : β1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hCF := hcf β hβcf ν hν_mem
  let a := refA ν β
  have ha_ge : 50000 ≤ a := hCF.ha
  have ha_pos : 0 < a := by linarith only [ha_ge]
  have ha_ge1 : 1 ≤ a := by linarith only [ha_ge]
  have hP_hi : refP ν β ≤ 4 * √a * Real.exp (a / 2) := (Pstar_bounds ha_ge1).2
  have hμ_hi : refMu ν β ≤ 2 * (a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))) := (hμ β hβμ).2
  have hsq_le : √(2 * a / (π * ν)) * √a ≤ 2 * a := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : 2 * a / (π * ν) * a ≤ (2 * a) ^ 2 := by
      have hπ : 1 ≤ π * ν := by nlinarith [Real.pi_gt_three, hν1]
      have hdiv : 2 * a / (π * ν) ≤ 2 * a := div_le_self (by positivity) hπ
      nlinarith only [hdiv, ha_pos]
    calc √(2 * a / (π * ν) * a) ≤ √((2 * a) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * a := Real.sqrt_sq (by positivity)
  have hexp_eq : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) = Real.exp (-((1 - ν) / (2 * ν) * a)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hν_pos.ne']; ring
  have hN_ge : 16 * a ^ 2 ≤ Npoly.eval a := by
    dsimp only [Npoly, Ppoly]
    rw [PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_linear]
    nlinarith only [ha_ge1]
  have hμ_nn : 0 ≤ refMu ν β := hCF.hmu.le
  have hP_ge : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
  have hP_nn : 0 ≤ refP ν β := by linarith only [hP_ge]
  calc refMu ν β * refP ν β
      ≤ (2 * (a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν))))) * (4 * √a * Real.exp (a / 2)) :=
        mul_le_mul hμ_hi hP_hi hP_nn (by positivity)
    _ = 8 * a * (√(2 * a / (π * ν)) * √a) * (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
    _ ≤ 8 * a * (2 * a) * Real.exp (-((1 - ν) / (2 * ν) * a)) := by
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity)) (Real.exp_pos _).le
    _ = 16 * a ^ 2 * Real.exp (-((1 - ν) / (2 * ν) * a)) := by ring
    _ ≤ Npoly.eval a * Real.exp (-((1 - ν) / (2 * ν) * a)) := mul_le_mul_of_nonneg_right hN_ge (Real.exp_pos _).le
    _ ≤ 1 := (hβ1 β hβ1').le

set_option maxHeartbeats 2400000 in
/-- **#32 Lemma `fimiv7:Farow` (Undifferentiated `F_a` source at one profile, paper line 26308).**
Chains:
- `fiveMode_linOp_refColAt`, `fimiv7_spectral_proved`, `fiveMode_aug_rieszP_eq_projUnstable`,
  `refColAt_ouRep_and_ell_eq_one`, `P32_family`, `chart_speed_two_sided_of_gauge`,
- Track EVI statements `filteredprepv6_columns_statement'` and `filteredprepv6_nearby_statement'`,
- literal Parts III–IV `Need.*` predicates: `Need.frozenallv4_eig_loc`,
  `Need.artificialv4_opnorm_kernel` (with `IsPrepFinite`), `Need.centralspacev4_Fa_rows`, and
  `Need.geomprepv4_Fa_diff`. -/
theorem fimiv7_Farow_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hcol : filteredprepv6_columns_statement' PF C)
    (hnear_prep : filteredprepv6_nearby_statement' ν C)
    (hEig : Need.frozenallv4_eig_loc PF)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C) :
    fimiv7_Farow_statement' PF ρ C := by
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  obtain ⟨βLFa, hβLFa_ge, hLFa⟩ := fiveMode_linOp_refColAt PF
  obtain ⟨βspec, hβspec_ge, hspec⟩ := fimiv7_spectral_proved PF
  obtain ⟨βrp, hβrp_ge, hrp⟩ := fiveMode_aug_rieszP_eq_projUnstable PF
  obtain ⟨βFa, _, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨βmeas, _, hFa_meas⟩ := refFa_measurable_eventually PF.hν1 PF.hν2
  obtain ⟨βμP, _, hμP_le1⟩ := refMu_mul_refP_eventually_le_one PF.hν1 PF.hν2
  obtain ⟨βμa, _, hμ_asymp⟩ := refMu_asymp_canon PF.hν1 PF.hν2
  obtain ⟨Np32, βp32, _, hF0_prep⟩ := refF0_prep_at_Kout PF.hν1 PF.hν2 C
  obtain ⟨Nprof, βprof, _, hP32_prof⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  obtain ⟨Ncol, βcol, hβcol_ge, hcol'⟩ := hcol
  obtain ⟨Ω₁, βeig, hΩ₁, hβeig_ge, heig'⟩ := hEig
  obtain ⟨σ_op, βop, NqOp, hσ_op, hβop_ge, hOp'⟩ := hOp
  obtain ⟨Nrow, βrow, hβrow_ge, hrow_bd, hrow_cont⟩ := hFaRows
  obtain ⟨Ndiff, βdiff, _, hdiff'⟩ := hFaDiff
  let σ : ℝ := min σ_op (1 / 2)
  have hσ_pos : 0 < σ := lt_min hσ_op (by norm_num)
  have hσ_le_op : σ ≤ σ_op := min_le_left _ _
  have hσ_le_half : σ ≤ 1 / 2 := min_le_right _ _
  let βstar : ℝ := max (max (max βcf βLFa) (max βspec βrp))
    (max (max (max βFa βmeas) (max βμP βμa))
      (max (max (max βp32 βprof) (max βcol βeig)) (max (max βop βrow) (max βdiff (max βmin 2)))))
  have hβstar_ge : βmin ≤ βstar :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))
  -- Unpacking helper for `β ≥ βstar`
  have hunpack : ∀ β ≥ βstar,
      βcf ≤ β ∧ βLFa ≤ β ∧ βspec ≤ β ∧ βrp ≤ β ∧ βFa ≤ β ∧ βmeas ≤ β ∧ βμP ≤ β ∧ βμa ≤ β ∧
      βp32 ≤ β ∧ βprof ≤ β ∧ βcol ≤ β ∧ βeig ≤ β ∧ βop ≤ β ∧ βrow ≤ β ∧ βdiff ≤ β ∧ (2 : ℝ) ≤ β := by
    intro β hβ
    have hL := le_trans (le_max_left _ _) hβ
    have hR := le_trans (le_max_right _ _) hβ
    have hRL := le_trans (le_max_left _ _) hR
    have hRR := le_trans (le_max_right _ _) hR
    have hRRL := le_trans (le_max_left _ _) hRR
    have hRRR := le_trans (le_max_right _ _) hRR
    exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hRL),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hRL),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hRL),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hRL),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hRRL),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hRRL),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hRRL),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hRRL),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hRRR),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hRRR),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hRRR),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hRRR))⟩
  -- Helper: `2 * refA ν β ≤ refP ν β` and `0 ≤ cutPoint C.Kout (refP ν β)` for `β ≥ βstar`
  have ha_le_P2_of : ∀ β ≥ βstar, 2 * refA ν β ≤ refP ν β ∧ 0 ≤ cutPoint C.Kout (refP ν β) := fun β hβ => by
    have hCF := hcf β (hunpack β hβ).1 ν hν_mem
    have ha_ge : 50000 ≤ refA ν β := hCF.ha
    have hP_ge : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
    have hP_pos : 0 < refP ν β := by linarith only [hP_ge]
    refine ⟨?_, ?_⟩
    · have h1 := (Pstar_bounds (by linarith only [ha_ge] : 1 ≤ refA ν β)).1
      have hsq : (1 : ℝ) ≤ √(refA ν β) := by rw [Real.le_sqrt zero_le_one (by linarith only [ha_ge])]; linarith only [ha_ge]
      have hexp : 2 * refA ν β ≤ Real.exp (refA ν β / 2) := by
        have := Real.sum_le_exp_of_nonneg (by linarith only [ha_ge] : 0 ≤ refA ν β / 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        nlinarith only [this, ha_ge]
      have hP_eq : refP ν β = Pstar (refA ν β) := rfl
      rw [hP_eq]; nlinarith only [h1, hsq, hexp, ha_ge]
    · unfold cutPoint
      have hlog : 0 ≤ Real.log (refP ν β) := Real.log_nonneg (by linarith only [hP_ge])
      have hKout : 0 ≤ C.Kout := le_trans (by linarith [C.hH, C.hKin_gt_prof]) C.Kin_le_Kout
      have h1 : -innerC0 / refP ν β ≥ -1 := by
        rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_one hP_pos]; linarith [innerC0_bounds.2, hP_ge]
      have h2 : 0 ≤ C.Kout * Real.log (refP ν β) / refP ν β := by positivity
      linarith only [h1, h2, show (C.Kout * Real.log (refP ν β) - innerC0) / refP ν β =
        C.Kout * Real.log (refP ν β) / refP ν β + (-innerC0 / refP ν β) by ring]
  refine ⟨σ, βstar, hσ_pos, hβstar_ge, ?_, ?_, ?_⟩
  · -- **PART 1**: exact algebraic, resolvent, and multiplier identities!
    intro β hβ hβs
    have hu := hunpack β hβs
    have hCF := hcf β hu.1 ν hν_mem
    have hP_ge_s : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
    have hP_pos : 0 < refP ν β := by linarith only [hP_ge_s]
    obtain ⟨_, hFa_eig, _, _⟩ := hspec β hβ hu.2.2.1
    obtain ⟨_, _, _, _, _, himag, _, _, _⟩ := hrp β hβ hu.2.2.2.1
    have hell := (hFa_ell (PF.five β hβ) hu.2.2.2.2.1).2.2.2
    obtain ⟨hart, _, hres⟩ := fimiv7_Farow_part1_core (PF.five β hβ) hP_pos (hLFa β hβ hu.2.1) hell hFa_eig himag
    exact ⟨hart, hres⟩
  · -- **PART 2**: weighted `𝒴` and `X²` kernel moments for `(Fa, 0)`!
    intro q
    let Cq1 : ℝ := (q.factorial : ℝ) * 2 ^ (q + 4)
    let Cq2 : ℝ := 2 ^ (q + 2)
    let Cq3 : ℝ := (q.factorial : ℝ) * 2 ^ (2 * q + 8)
    have hCq1 : 0 < Cq1 := by dsimp only [Cq1]; positivity
    have hCq2 : 0 < Cq2 := by dsimp only [Cq2]; positivity
    have hCq3 : 0 < Cq3 := by dsimp only [Cq3]; positivity
    let P_CFa : PosPoly := Ncol.add (PosPoly.const 2 two_pos)
    let P_Y : PosPoly :=
      ((PosPoly.const Cq1 hCq1).mul P_CFa).add
      (((PosPoly.const Cq2 hCq2).mul (Np32.mul ((NqOp q).add ((PosPoly.const (q.factorial : ℝ)
          (by exact_mod_cast Nat.factorial_pos q)).mul (NqOp 0))))).add
      ((PosPoly.const Cq3 hCq3).mul (Nrow.mul (Ncol.add ((PosPoly.const 2 two_pos).mul (Nrow.mul P_CFa))))))
    refine ⟨P_Y, fun β hβ hβs => ?_⟩
    have hu := hunpack β hβs
    have hCF := hcf β hu.1 ν hν_mem
    have ha_ge : 50000 ≤ refA ν β := hCF.ha
    have hP_ge : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
    have hμ_nn : 0 ≤ refMu ν β := hCF.hmu.le
    obtain ⟨ha_le_P2, hcut_nn⟩ := ha_le_P2_of β hβs
    obtain ⟨_, hFa_eig, hcent_eig, hspec_unst⟩ := hspec β hβ hu.2.2.1
    obtain ⟨c₁, r₁, hr₁, hcirc, hspec_out, himag, hPiB_eq, _, _⟩ := hrp β hβ hu.2.2.2.1
    have hFa_rep := (hFa_ell (PF.five β hβ) hu.2.2.2.2.1).1
    have hell := (hFa_ell (PF.five β hβ) hu.2.2.2.2.1).2.2.2
    obtain ⟨hchi_col, hFa_pt, hFa_xt, hFa_y0fn⟩ := hcol' β hβ hu.2.2.2.2.2.2.2.2.2.2.1
    have heig_loc := heig' β hβ hu.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨kY, kX, hk_nn, hk_moms, hk_app⟩ := hOp' β hβ hu.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hrow_at := hrow_bd β hβ hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hF0_meas, hF0_ae, hF0_p⟩ := hF0_prep β hu.2.2.2.2.2.2.2.2.1
    have hF0_pt := (hP32_prof β hu.2.2.2.2.2.2.2.2.2.1 0 (by simp)).2
    -- `y0Norm` & `X²` bounds for `Fa` and `S.chiX2 i`
    let S := PF.five β hβ
    let D := PF.coupled β hβ
    have hFa_y0 : R10.y0Norm D.ha D.prof (refP ν β) C.M (refColAt ν β (refA ν β)) ≤
        Ncol.eval (refA ν β) * refP ν β :=
      refColAt_y0Norm_le_of S C hFa_y0fn hFa_rep
    have hFa_X2 : ‖refColAt ν β (refA ν β)‖ ≤ Ncol.eval (refA ν β) * refP ν β := by
      have ha_pos : 0 < refA ν β := by linarith only [ha_ge]
      have hP_pos : 0 < refP ν β := by linarith only [hP_ge]
      have hmu_Fa := hFa_meas β hu.2.2.2.2.2.1
      have hmem1 : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure (refA ν β)) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν β) * refP ν β) ha_pos 1 hmu_Fa.1 fun x hx => by
          have := hFa_pt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
      have hmem2 : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure (refA ν β)) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν β) * refP ν β) ha_pos 1 hmu_Fa.2 fun x hx => by
          have := hFa_pt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
      have hmem1_h : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure (refA ν β / 2)) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν β) * refP ν β) (half_pos ha_pos) 1 hmu_Fa.1 fun x hx => by
          have := hFa_pt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
      have hmem2_h : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure (refA ν β / 2)) :=
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν β) * refP ν β) (half_pos ha_pos) 1 hmu_Fa.2 fun x hx => by
          have := hFa_pt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
      have hle_x2 : ‖refColAt ν β (refA ν β)‖ ≤ x2Norm (refA ν β) (refFaU ν β) (refFaV ν β) := by
        rw [Prod.norm_def, max_le_iff]
        have hsq : ∀ (f : ℝ → ℝ) (hm : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure (refA ν β))),
            ‖R10.toLpOU (refA ν β) (fun x => (f x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw (refA ν β) x := fun f hm => by
          rw [norm_sq_eq_integral, integral_ouMeasure (refA ν β)]
          have hae : (R10.toLpOU (refA ν β) (fun x => (f x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (f x : ℂ)) := by
            rw [R10.toLpOU_eq_of_memLp hm]; exact hm.coeFn_toLp
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac (refA ν β) hae)] with x hx hxi
          have hgw : ouW (refA ν β) x = gw (refA ν β) x := by unfold ouW gw; ring_nf
          rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
        have h1_int : IntegrableOn (fun x => refFaU ν β x ^ 2 * gw (refA ν β) x) (Ioi 0) :=
          integrableOn_sq_mul_gw_of_memLp hmem1
        have h2_int : IntegrableOn (fun x => refFaV ν β x ^ 2 * gw (refA ν β) x) (Ioi 0) :=
          integrableOn_sq_mul_gw_of_memLp hmem2
        unfold x2Norm
        refine ⟨?_, ?_⟩
        · change ‖R10.toLpOU (refA ν β) (fun x => (refFaU ν β x : ℂ))‖ ≤ _
          rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hmem1]
          exact Real.sqrt_le_sqrt (setIntegral_mono_on h1_int (by
            have hadd : (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw (refA ν β) x) =
                fun x => refFaU ν β x ^ 2 * gw (refA ν β) x + refFaV ν β x ^ 2 * gw (refA ν β) x := by funext x; ring
            rw [hadd]; exact h1_int.add h2_int) measurableSet_Ioi fun x _ => by
              have := gw_pos (refA ν β) x; nlinarith only [sq_nonneg (refFaV ν β x), this])
        · change ‖R10.toLpOU (refA ν β) (fun x => (refFaV ν β x : ℂ))‖ ≤ _
          rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hmem2]
          exact Real.sqrt_le_sqrt (setIntegral_mono_on h2_int (by
            have hadd : (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw (refA ν β) x) =
                fun x => refFaU ν β x ^ 2 * gw (refA ν β) x + refFaV ν β x ^ 2 * gw (refA ν β) x := by funext x; ring
            rw [hadd]; exact h1_int.add h2_int) measurableSet_Ioi fun x _ => by
              have := gw_pos (refA ν β) x; nlinarith only [sq_nonneg (refFaU ν β x), this])
      have h1_ih : IntegrableOn (fun x => refFaU ν β x ^ 2 * gwHalf (refA ν β) x) (Ioi 0) :=
        integrableOn_sq_mul_gwHalf_of_memLp hmem1_h
      have h2_ih : IntegrableOn (fun x => refFaV ν β x ^ 2 * gwHalf (refA ν β) x) (Ioi 0) :=
        integrableOn_sq_mul_gwHalf_of_memLp hmem2_h
      exact hle_x2.trans ((x2Norm_le_xTildeNorm_pair ha_pos h1_ih h2_ih).trans hFa_xt)
    have hchi_bd : ∀ i ∈ centralModes,
        R10.y0Norm D.ha D.prof (refP ν β) C.M (S.chiX2 i) ≤ Ncol.eval (refA ν β) / refP ν β ∧
        ‖S.chiX2 i‖ ≤ Ncol.eval (refA ν β) ∧
        |S.eig i + refA ν β| ≤ 2 * refA ν β ∧
        ‖S.psi i (refColAt ν β (refA ν β))‖ ≤ Nrow.eval (refA ν β) * refMu ν β * refP ν β ∧
        |S.pinCoeff i| ≤ Nrow.eval (refA ν β) / refP ν β := by
      intro i hi
      obtain ⟨hchi_pt, hchi_xt, hchi_y0fn⟩ := hchi_col i hi
      obtain ⟨hpsi_bd, hci_bd, _⟩ := hrow_at i hi
      have hchi_eq : S.chiX2 i = (S.phi i : H2Space (refA ν β)) - ((S.pinCoeff i : ℝ) : ℂ) • refColAt ν β (refA ν β) := by
        unfold FiveModeData.chiX2 R10.pinProj
        have hpin : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space (refA ν β)) = ((S.pinCoeff i : ℝ) : ℂ) := by
          rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 (R10.pairFormDomain.of_ouDomain (S.phi i).2).2]
          exact fiveMode_ellCLM_phi_eq_pinCoeff S i
        rw [hpin]
      have hchi_dom : R10.pairFormDomain D.ha (S.chiX2 i) := by
        rw [hchi_eq]
        exact (R10.pairFormDomain.of_ouDomain (S.phi i).2).sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _)
      have hchi_rep : ∀ x ≥ 0, ouRep D.ha (S.chiX2 i).1 x = (S.chiU i x : ℂ) ∧
          ouRep D.ha (S.chiX2 i).2 x = (S.chiV i x : ℂ) := by
        intro x hx
        have hphi_r1 : ouRep D.ha (S.phi i : H2Space (refA ν β)).1 x = (S.phiU i x : ℂ) := by
          have hst : star (S.phi i : H2Space (refA ν β)).1 = (S.phi i : H2Space (refA ν β)).1 :=
            congrArg Prod.fst (fiveMode_phi_star S i)
          have hrep_st := ouRep_star D.ha (R10.pairFormDomain.of_ouDomain (S.phi i).2).1 hx
          rw [hst] at hrep_st
          have him : (ouRep D.ha (S.phi i : H2Space (refA ν β)).1 x).im = 0 := Complex.conj_eq_iff_im.mp hrep_st.symm
          apply Complex.ext
          · simp [FiveModeData.phiU, abs_of_nonneg hx]
          · simp [him]
        have hphi_r2 : ouRep D.ha (S.phi i : H2Space (refA ν β)).2 x = (S.phiV i x : ℂ) := by
          have hst : star (S.phi i : H2Space (refA ν β)).2 = (S.phi i : H2Space (refA ν β)).2 :=
            congrArg Prod.snd (fiveMode_phi_star S i)
          have hrep_st := ouRep_star D.ha (R10.pairFormDomain.of_ouDomain (S.phi i).2).2 hx
          rw [hst] at hrep_st
          have him : (ouRep D.ha (S.phi i : H2Space (refA ν β)).2 x).im = 0 := Complex.conj_eq_iff_im.mp hrep_st.symm
          apply Complex.ext
          · simp [FiveModeData.phiV, abs_of_nonneg hx]
          · simp [him]
        have hsub1 := ouRep_sub_of_pair D.ha (R10.pairFormDomain.of_ouDomain (S.phi i).2).1
          (smul_mem_formDomain D.ha ((S.pinCoeff i : ℝ) : ℂ) (R10.pairFormDomain.of_ouDomain S.hFa_dom).1) hx
        have hsub2 := ouRep_sub_of_pair D.ha (R10.pairFormDomain.of_ouDomain (S.phi i).2).2
          (smul_mem_formDomain D.ha ((S.pinCoeff i : ℝ) : ℂ) (R10.pairFormDomain.of_ouDomain S.hFa_dom).2) hx
        have hsm1 := ouRep_smul_of_mem D.ha ((S.pinCoeff i : ℝ) : ℂ) (R10.pairFormDomain.of_ouDomain S.hFa_dom).1
          (smul_mem_formDomain D.ha _ (R10.pairFormDomain.of_ouDomain S.hFa_dom).1) hx
        have hsm2 := ouRep_smul_of_mem D.ha ((S.pinCoeff i : ℝ) : ℂ) (R10.pairFormDomain.of_ouDomain S.hFa_dom).2
          (smul_mem_formDomain D.ha _ (R10.pairFormDomain.of_ouDomain S.hFa_dom).2) hx
        rw [hchi_eq]
        refine ⟨?_, ?_⟩
        · simp only [Prod.fst_sub, Prod.smul_fst, hsub1, hsm1, hphi_r1, (hFa_rep x hx).1, FiveModeData.chiU]
          push_cast; ring
        · simp only [Prod.snd_sub, Prod.smul_snd, hsub2, hsm2, hphi_r2, (hFa_rep x hx).2, FiveModeData.chiV]
          push_cast; ring
      have hchi_y0 : R10.y0Norm D.ha D.prof (refP ν β) C.M (S.chiX2 i) ≤ Ncol.eval (refA ν β) / refP ν β := by
        rw [y0Norm_eq_y0FnNorm hchi_dom hchi_rep]; exact hchi_y0fn
      have hchi_X2 : ‖S.chiX2 i‖ ≤ Ncol.eval (refA ν β) := by
        have ha_pos : 0 < refA ν β := by linarith only [ha_ge]
        have hchi_meas_u : Measurable (S.chiU i) := by
          have h1 : Continuous (S.phiU i) :=
            ((Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha
              (R10.pairFormDomain.of_ouDomain (S.phi i).2).1).1).comp_continuous continuous_abs fun x => abs_nonneg x)
          exact h1.measurable.sub (measurable_const.mul (hFa_meas β hu.2.2.2.2.2.1).1)
        have hchi_meas_v : Measurable (S.chiV i) := by
          have h1 : Continuous (S.phiV i) :=
            ((Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha
              (R10.pairFormDomain.of_ouDomain (S.phi i).2).2).1).comp_continuous continuous_abs fun x => abs_nonneg x)
          exact h1.measurable.sub (measurable_const.mul (hFa_meas β hu.2.2.2.2.2.1).2)
        have hle_x2 : ‖S.chiX2 i‖ ≤ x2Norm (refA ν β) (S.chiU i) (S.chiV i) := by
          rw [Prod.norm_def, max_le_iff]
          have hae1 : ((S.chiX2 i).1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (S.chiU i x : ℂ)) := by
            filter_upwards [(ouRep_spec D.ha hchi_dom.1).2.1, ouMeasure_ae_pos (refA ν β)] with x hx hpos
            rw [hx, (hchi_rep x hpos.le).1]
          have hae2 : ((S.chiX2 i).2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] (fun x => (S.chiV i x : ℂ)) := by
            filter_upwards [(ouRep_spec D.ha hchi_dom.2).2.1, ouMeasure_ae_pos (refA ν β)] with x hx hpos
            rw [hx, (hchi_rep x hpos.le).2]
          have hsq1 : ‖(S.chiX2 i).1‖ ^ 2 = ∫ x in Ioi (0 : ℝ), S.chiU i x ^ 2 * gw (refA ν β) x := by
            rw [norm_sq_eq_integral, integral_ouMeasure (refA ν β)]
            refine setIntegral_congr_ae measurableSet_Ioi ?_
            filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac (refA ν β) hae1)] with x hx hxi
            have hgw : ouW (refA ν β) x = gw (refA ν β) x := by unfold ouW gw; ring_nf
            rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
          have hsq2 : ‖(S.chiX2 i).2‖ ^ 2 = ∫ x in Ioi (0 : ℝ), S.chiV i x ^ 2 * gw (refA ν β) x := by
            rw [norm_sq_eq_integral, integral_ouMeasure (refA ν β)]
            refine setIntegral_congr_ae measurableSet_Ioi ?_
            filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac (refA ν β) hae2)] with x hx hxi
            have hgw : ouW (refA ν β) x = gw (refA ν β) x := by unfold ouW gw; ring_nf
            rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
          have h1_int : IntegrableOn (fun x => S.chiU i x ^ 2 * gw (refA ν β) x) (Ioi 0) :=
            integrableOn_sq_mul_gw_of_memLp ((Lp.memLp (S.chiX2 i).1).ae_eq hae1)
          have h2_int : IntegrableOn (fun x => S.chiV i x ^ 2 * gw (refA ν β) x) (Ioi 0) :=
            integrableOn_sq_mul_gw_of_memLp ((Lp.memLp (S.chiX2 i).2).ae_eq hae2)
          unfold x2Norm
          refine ⟨?_, ?_⟩
          · rw [← Real.sqrt_sq (norm_nonneg _), hsq1]
            exact Real.sqrt_le_sqrt (setIntegral_mono_on h1_int (by
              have hadd : (fun x => (S.chiU i x ^ 2 + S.chiV i x ^ 2) * gw (refA ν β) x) =
                  fun x => S.chiU i x ^ 2 * gw (refA ν β) x + S.chiV i x ^ 2 * gw (refA ν β) x := by funext x; ring
              rw [hadd]; exact h1_int.add h2_int) measurableSet_Ioi fun x _ => by
                have := gw_pos (refA ν β) x; nlinarith only [sq_nonneg (S.chiV i x), this])
          · rw [← Real.sqrt_sq (norm_nonneg _), hsq2]
            exact Real.sqrt_le_sqrt (setIntegral_mono_on h2_int (by
              have hadd : (fun x => (S.chiU i x ^ 2 + S.chiV i x ^ 2) * gw (refA ν β) x) =
                  fun x => S.chiU i x ^ 2 * gw (refA ν β) x + S.chiV i x ^ 2 * gw (refA ν β) x := by funext x; ring
              rw [hadd]; exact h1_int.add h2_int) measurableSet_Ioi fun x _ => by
                have := gw_pos (refA ν β) x; nlinarith only [sq_nonneg (S.chiU i x), this])
        have hchi_sq : ∀ x ≥ 0, √(1 + x) ≤ 1 + x := fun x hx => by
          have : √(1 + x) ^ 2 ≤ (1 + x) ^ 2 := by rw [Real.sq_sqrt (by linarith only [hx])]; nlinarith only [hx]
          nlinarith only [this, Real.sqrt_nonneg (1 + x), hx]
        have hm1_h : MemLp (fun x => (S.chiU i x : ℂ)) 2 (ouMeasure (refA ν β / 2)) :=
          memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν β)) (half_pos ha_pos) 1 hchi_meas_u fun x hx => by
            have h1 := hchi_pt x hx; rw [pow_one]
            have h2 := mul_le_mul_of_nonneg_left (hchi_sq x hx) (Ncol.eval_nonneg ha_pos.le)
            linarith only [h1, h2, abs_nonneg (S.chiV i x)]
        have hm2_h : MemLp (fun x => (S.chiV i x : ℂ)) 2 (ouMeasure (refA ν β / 2)) :=
          memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν β)) (half_pos ha_pos) 1 hchi_meas_v fun x hx => by
            have h1 := hchi_pt x hx; rw [pow_one]
            have h2 := mul_le_mul_of_nonneg_left (hchi_sq x hx) (Ncol.eval_nonneg ha_pos.le)
            linarith only [h1, h2, abs_nonneg (S.chiU i x)]
        have h1_ih : IntegrableOn (fun x => S.chiU i x ^ 2 * gwHalf (refA ν β) x) (Ioi 0) :=
          integrableOn_sq_mul_gwHalf_of_memLp hm1_h
        have h2_ih : IntegrableOn (fun x => S.chiV i x ^ 2 * gwHalf (refA ν β) x) (Ioi 0) :=
          integrableOn_sq_mul_gwHalf_of_memLp hm2_h
        exact hle_x2.trans ((x2Norm_le_xTildeNorm_pair ha_pos h1_ih h2_ih).trans hchi_xt)
      have heig_bd : |S.eig i + refA ν β| ≤ 2 * refA ν β := by
        fin_cases hi
        · have h1 := heig_loc.1; have h2 := S.heig_weak_neg
          rw [abs_le]; constructor <;> linarith only [h1, h2, ha_ge]
        · have h1 := abs_le.mp heig_loc.2.1
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, ha_ge]
      exact ⟨hchi_y0, hchi_X2, heig_bd, hpsi_bd, hci_bd⟩
    -- Package `kY, kX` at rate `σ ≤ σ_op` and apply `fimiv7_Farow_part2_core`!
    have hk_at_σ : ∃ (kY' kX' : ℝ → ℝ), (∀ τ, 0 ≤ kY' τ ∧ 0 ≤ kX' τ) ∧
        Integrable (fun τ => Real.exp (σ * refA ν β * |τ|) * kY' τ) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (σ * refA ν β * |τ|) * kY' τ) ∧
        Integrable (fun τ => Real.exp (σ * refA ν β * |τ|) * kX' τ) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (σ * refA ν β * |τ|) * kX' τ) ∧
        (∫ τ, Real.exp (σ * refA ν β * |τ|) * kY' τ) ≤ (NqOp 0).eval (refA ν β) / refP ν β ∧
        (∫ τ, |τ| ^ q * Real.exp (σ * refA ν β * |τ|) * kY' τ) ≤ (NqOp q).eval (refA ν β) / (refP ν β * refA ν β ^ q) ∧
        (∫ τ, Real.exp (σ * refA ν β * |τ|) * kX' τ) ≤ (NqOp 0).eval (refA ν β) / √(refP ν β) ∧
        (∫ τ, |τ| ^ q * Real.exp (σ * refA ν β * |τ|) * kX' τ) ≤ (NqOp q).eval (refA ν β) / (√(refP ν β) * refA ν β ^ q) ∧
        ∀ τ, S.augYNorm C.M (S.splitKernel τ ((R10.toLpOU (refA ν β) (fun x => (refF0U ν β x : ℂ)), 0), 0)) ≤
            kY' τ * (Np32.eval (refA ν β) * refP ν β ^ (3 / 2 : ℝ)) ∧
          ‖(S.splitKernel τ ((R10.toLpOU (refA ν β) (fun x => (refF0U ν β x : ℂ)), 0), 0)).1‖ ≤
            kX' τ * (Np32.eval (refA ν β) * refP ν β ^ (3 / 2 : ℝ)) := by
      have ha_pos : 0 < refA ν β := by linarith only [ha_ge]
      have hexp_le : ∀ τ : ℝ, Real.exp (σ * refA ν β * |τ|) ≤ Real.exp (σ_op * refA ν β * |τ|) := fun τ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le_op ha_pos.le) (abs_nonneg τ))
      have h0 := hk_moms 0; have hq := hk_moms q
      have hmY0 : Integrable (fun τ => Real.exp (σ * refA ν β * |τ|) * kY τ) := by
        have h0' : Integrable (fun τ => Real.exp (σ_op * refA ν β * |τ|) * kY τ) := by simpa using h0.1
        refine h0'.mono' ?_ (ae_of_all _ fun τ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hk_nn τ).1)]
          exact mul_le_mul_of_nonneg_right (hexp_le τ) (hk_nn τ).1)
        have hrew : (fun τ => Real.exp (σ * refA ν β * |τ|) * kY τ) =
            fun τ => Real.exp (-((σ_op - σ) * refA ν β * |τ|)) * (Real.exp (σ_op * refA ν β * |τ|) * kY τ) := by
          funext τ; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrew]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).aestronglyMeasurable.mul h0'.aestronglyMeasurable
      have hmX0 : Integrable (fun τ => Real.exp (σ * refA ν β * |τ|) * kX τ) := by
        have h0' : Integrable (fun τ => Real.exp (σ_op * refA ν β * |τ|) * kX τ) := by simpa using h0.2.1
        refine h0'.mono' ?_ (ae_of_all _ fun τ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hk_nn τ).2)]
          exact mul_le_mul_of_nonneg_right (hexp_le τ) (hk_nn τ).2)
        have hrew : (fun τ => Real.exp (σ * refA ν β * |τ|) * kX τ) =
            fun τ => Real.exp (-((σ_op - σ) * refA ν β * |τ|)) * (Real.exp (σ_op * refA ν β * |τ|) * kX τ) := by
          funext τ; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrew]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).aestronglyMeasurable.mul h0'.aestronglyMeasurable
      have hmYq : Integrable (fun τ => |τ| ^ q * Real.exp (σ * refA ν β * |τ|) * kY τ) := by
        refine hq.1.mono' ?_ (ae_of_all _ fun τ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg τ) q) (Real.exp_pos _).le) (hk_nn τ).1)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le τ) (pow_nonneg (abs_nonneg τ) q)) (hk_nn τ).1)
        have hrew : (fun τ => |τ| ^ q * Real.exp (σ * refA ν β * |τ|) * kY τ) =
            fun τ => Real.exp (-((σ_op - σ) * refA ν β * |τ|)) * (|τ| ^ q * Real.exp (σ_op * refA ν β * |τ|) * kY τ) := by
          funext τ
          have hex : Real.exp (-((σ_op - σ) * refA ν β * |τ|)) * Real.exp (σ_op * refA ν β * |τ|) =
              Real.exp (σ * refA ν β * |τ|) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination -(|τ| ^ q * kY τ) * hex
        rw [hrew]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).aestronglyMeasurable.mul hq.1.aestronglyMeasurable
      have hmXq : Integrable (fun τ => |τ| ^ q * Real.exp (σ * refA ν β * |τ|) * kX τ) := by
        refine hq.2.1.mono' ?_ (ae_of_all _ fun τ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg τ) q) (Real.exp_pos _).le) (hk_nn τ).2)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le τ) (pow_nonneg (abs_nonneg τ) q)) (hk_nn τ).2)
        have hrew : (fun τ => |τ| ^ q * Real.exp (σ * refA ν β * |τ|) * kX τ) =
            fun τ => Real.exp (-((σ_op - σ) * refA ν β * |τ|)) * (|τ| ^ q * Real.exp (σ_op * refA ν β * |τ|) * kX τ) := by
          funext τ
          have hex : Real.exp (-((σ_op - σ) * refA ν β * |τ|)) * Real.exp (σ_op * refA ν β * |τ|) =
              Real.exp (σ * refA ν β * |τ|) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination -(|τ| ^ q * kX τ) * hex
        rw [hrew]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).aestronglyMeasurable.mul hq.2.1.aestronglyMeasurable
      have hF0_fin : IsPrepFinite (refP ν β) C.Jsp C.Kout (refF0U ν β) (fun _ => 0) :=
        isPrepFinite_of_poly_bound (k := 2) (M := Nprof.eval (refA ν β) * refP ν β ^ 2)
          (mul_nonneg (Nprof.eval_nonneg ha_pos.le) (sq_nonneg (refP ν β)))
          (by norm_num; linarith [C.hJsp]) hcut_nn fun x hx => by
            have := hF0_pt x hx
            dsimp only at this
            rw [abs_zero, add_zero]
            linarith only [this, abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x),
              abs_nonneg (profW ν β x - (calW β + 2 * 0))]
      refine ⟨kY, kX, hk_nn, hmY0, hmYq, hmX0, hmXq,
        (integral_mono hmY0 (by simpa using h0.1) fun τ => mul_le_mul_of_nonneg_right (hexp_le τ) (hk_nn τ).1).trans (by simpa using h0.2.2.1),
        (integral_mono hmYq hq.1 fun τ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le τ) (pow_nonneg (abs_nonneg τ) q)) (hk_nn τ).1).trans hq.2.2.1,
        (integral_mono hmX0 (by simpa using h0.2.1) fun τ => mul_le_mul_of_nonneg_right (hexp_le τ) (hk_nn τ).2).trans (by simpa using h0.2.2.2),
        (integral_mono hmXq hq.2.1 fun τ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le τ) (pow_nonneg (abs_nonneg τ) q)) (hk_nn τ).2).trans hq.2.2.2,
        fun τ => ?_⟩
      have ha_k := hk_app τ (R10.toLpOU (refA ν β) (fun x => (refF0U ν β x : ℂ)), 0) (refF0U ν β) (fun _ => 0)
        hF0_meas measurable_const hF0_fin hF0_ae (Lp.coeFn_zero ℂ 2 (ouMeasure (refA ν β)))
      exact ⟨ha_k.1.trans (mul_le_mul_of_nonneg_left hF0_p (hk_nn τ).1),
        ha_k.2.trans (mul_le_mul_of_nonneg_left hF0_p (hk_nn τ).2)⟩
    have ha_pos : 0 < refA ν β := by linarith only [ha_ge]
    have hcore := fimiv7_Farow_part2_core S C hr₁ hcirc hspec_out hPiB_eq ha_ge hP_ge ha_le_P2 hσ_pos hσ_le_half
      hμ_nn (hμP_le1 β hu.2.2.2.2.2.2.1) (hLFa β hβ hu.2.1) hell hFa_eig hcent_eig
      (fun j hj => ⟨(hspec_unst j hj).1, (hspec_unst j hj).2.1, (hspec_unst j hj).2.2.2.1⟩) himag
      (Ncol.eval_nonneg ha_pos.le) (Ncol.eval_nonneg ha_pos.le) (Nrow.eval_nonneg ha_pos.le)
      (Np32.eval_nonneg ha_pos.le) ((NqOp 0).eval_nonneg ha_pos.le) ((NqOp 0).eval_nonneg ha_pos.le)
      ((NqOp q).eval_nonneg ha_pos.le) ((NqOp q).eval_nonneg ha_pos.le) hFa_y0 hFa_X2 hchi_bd q hk_at_σ
    have hPY_eval : P_Y.eval (refA ν β) =
        Cq1 * (Ncol.eval (refA ν β) + 2) +
        Cq2 * (Np32.eval (refA ν β) * ((NqOp q).eval (refA ν β) + (q.factorial : ℝ) * (NqOp 0).eval (refA ν β))) +
        Cq3 * (Nrow.eval (refA ν β) * (Ncol.eval (refA ν β) + 2 * (Nrow.eval (refA ν β) * (Ncol.eval (refA ν β) + 2)))) := by
      dsimp only [P_Y, P_CFa]
      simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
    refine ⟨hcore.1, hcore.2.1, hcore.2.2.1.trans (by rw [hPY_eval]; dsimp only [Cq1, Cq2, Cq3]; ring_nf; exact le_rfl),
      hcore.2.2.2.trans ?_⟩
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith only [hP_ge])) (pow_nonneg ha_pos.le q)
    rw [hPY_eval]; dsimp only [Cq1, Cq2, Cq3]
    have h1 : 0 ≤ (q.factorial : ℝ) * 2 ^ (q + 4) * 2 := by positivity
    have h2 : 0 ≤ (q.factorial : ℝ) * 2 ^ (2 * q + 8) * Nrow.eval (refA ν β) * (2 * Nrow.eval (refA ν β) * 2) :=
      mul_nonneg (mul_nonneg (by positivity) (Nrow.eval_nonneg ha_pos.le)) (mul_nonneg (mul_nonneg (by norm_num) (Nrow.eval_nonneg ha_pos.le)) (by norm_num))
    nlinarith only [h1, h2]
  · -- **PART 3**: nearby path costs for `diffF` and `diffQF` (`splitKernel` and `causalKernel`)!
    intro M₀ Ng
    obtain ⟨Cnear, Cv, βsp, hCnear_ge1, _, _, hspeed⟩ :=
      chart_speed_two_sided_of_gauge PF.hν1 PF.hν2 C.hKminus_pos C.hKmp M₀ Ng
    -- `filteredprepv6_nearby_statement'` transfers `St.phiU i / √Pt` (`Nin := Nrow + Ncol`) to `𝒢_s^{out}`!
    let Nin : PosPoly := (Nrow.add Ncol).add (Nrow.mul Ncol)
    obtain ⟨Ntr, βtr, _, htr_q, _⟩ := hnear_prep PF.hν1 PF.hν2 Cnear Nin hCnear_ge1
    obtain ⟨_, htr0⟩ := htr_q 0
    -- Assemble polynomial `N` for Part 3!
    let cN : ℝ := max (200 * Cnear * Real.sqrt Cnear) 200
    have hcN : 0 < cN := by dsimp only [cN]; positivity
    let N_F : PosPoly := (PosPoly.const cN hcN).mul ((NqOp 1).mul Ndiff)
    let N_Q : PosPoly := (PosPoly.const cN hcN).mul (((NqOp 0).mul (Nrow.mul Ntr)).mul (PosPoly.const (2 ^ Nrow.deg) (by positivity)))
    let N_part3 : PosPoly := N_F.add N_Q
    let β1 : ℝ := max (max βstar βsp) βtr
    refine ⟨N_part3, β1, le_trans (le_max_left _ _) (le_max_left _ _),
      fun y s₀ S γ γstar hctx hβ₀ hγ_meas hγ_bd hH1 s hs hβs => ?_⟩
    have hβ₀_sp : βsp ≤ y.β s₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀
    have hβ₀_star : βstar ≤ y.β s₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
    have hβ₀_tr : βtr ≤ y.β s₀ := le_trans (le_max_right _ _) hβ₀
    obtain ⟨_, _, hβ_ge_sp, hsp_da, hsp_near, _⟩ := hspeed y s₀ S hctx hβ₀_sp hH1
    have hβ_mono : MonotoneOn y.β (Icc s₀ S) := by
      have hcont_β : ContinuousOn y.β (Icc s₀ S) := fun r hr => (hctx.deriv_β r hr).continuousWithinAt
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ S) hcont_β
        (fun r hr => by
          rw [interior_Icc] at hr
          exact ((hctx.deriv_β r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).differentiableAt.differentiableWithinAt)
        fun r hr => ?_
      rw [interior_Icc] at hr
      have hr_cc := Ioo_subset_Icc_self hr
      rw [((hctx.deriv_β r hr_cc).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv]
      unfold ChartState.phiBeta; dsimp only [ChartTraj.state]
      exact mul_nonneg (by linarith [hctx.β_gt_one r hr_cc]) (hH1 r hr_cc).2.2.1
    have hβ_ge_star : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
      hβ₀_star.trans (hβ_mono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ ht ht.1)
    have hβ_ge_tr : ∀ t ∈ Icc s₀ S, βtr ≤ y.β t := fun t ht =>
      hβ₀_tr.trans (hβ_mono ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ ht ht.1)
    have hγstar_nn : 0 ≤ γstar := le_trans (abs_nonneg (γ s)) (hγ_bd s hs).2
    let as := refA ν (y.β s)
    let Ps := refP ν (y.β s)
    let es := (y.state s).speedE ν ρ
    let μs := refMu ν (y.β s)
    let Ss := PF.five (y.β s) hβs
    let Ds := PF.coupled (y.β s) hβs
    have hus := hunpack (y.β s) (hβ_ge_star s hs)
    have hCFs := hcf (y.β s) hus.1 ν hν_mem
    have has_ge : 50000 ≤ as := hCFs.ha
    have has_pos : 0 < as := by linarith only [has_ge]
    have has_ge1 : 1 ≤ as := by linarith only [has_ge]
    have hPs_ge : (10 : ℝ) ^ 8 ≤ Ps := hCFs.hPb
    have hPs_pos : 0 < Ps := by linarith only [hPs_ge]
    have hPs_gt1 : 1 < Ps := by linarith only [hPs_ge]
    have hc0_lt_Ps : innerC0 < Ps := by linarith [innerC0_bounds.2, hPs_ge]
    have hcut_s_nn : 0 ≤ cutPoint C.Kout Ps := (ha_le_P2_of (y.β s) (hβ_ge_star s hs)).2
    have hμs_pos : 0 < μs := hCFs.hmu
    have hes_nn : 0 ≤ es := (hH1 s hs).2.2.1
    obtain ⟨_, _, _, hspec_unst_s⟩ := hspec (y.β s) hβs hus.2.2.1
    have hPhi_dom_s : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha :=
      fun j hj => (hspec_unst_s j hj).1.choose
    obtain ⟨kY, kX, hk_nn, hk_moms, hk_app⟩ := hOp' (y.β s) hβs hus.2.2.2.2.2.2.2.2.2.2.2.2.1
    -- `nearSet` is closed, hence measurable!
    let nearSet := {t ∈ Icc s₀ S | |refA ν (y.β t) - as| ≤ 1}
    have hnear_meas : MeasurableSet nearSet := by
      have ha_c : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) :=
        fun t ht => (hsp_da t ht).2.2.1.continuousWithinAt
      have ha_cont : ContinuousOn (fun t => |refA ν (y.β t) - as|) (Icc s₀ S) :=
        (ha_c.sub continuousOn_const).abs
      exact (ha_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
    -- Named functions `diffF` and `diffQF`
    let diffF : ℝ → H2Space as := fun t =>
      let Ft : H2Space as :=
        (R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)),
         R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ)))
      ((γ t : ℝ) : ℂ) • (Ft - refColAt ν (y.β s) as)
    let diffQF : ℝ → H2Space as := fun t =>
      if ht : βmin ≤ y.β t then
        let St := PF.five (y.β t) ht
        let QFt : H2Space as :=
          (R10.toLpOU as (fun x => ((refFaU ν (y.β t) x -
            St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
            St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
           R10.toLpOU as (fun x => ((refFaV ν (y.β t) x -
            St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
            St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)))
        ((γ t : ℝ) : ℂ) • (QFt - Ss.projComp (refColAt ν (y.β s) as))
      else 0
    -- Helper: `MemLp` of `refFaU/V` and `St.phiU/V i` in `ouMeasure as` for every `t ∈ nearSet`
    have hFa_memLp_as : ∀ t ∈ nearSet,
        MemLp (fun x => (refFaU ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν (y.β t) x : ℂ)) 2 (ouMeasure as) := fun t ht => by
      have hut := hunpack (y.β t) (hβ_ge_star t ht.1)
      have hmt := hFa_meas (y.β t) hut.2.2.2.2.2.1
      have hpt := (hcol' (y.β t) (hγ_bd t ht.1).1 hut.2.2.2.2.2.2.2.2.2.2.1).2.1
      exact ⟨memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν (y.β t)) * refP ν (y.β t)) has_pos 1 hmt.1 fun x hx => by
          have := hpt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν (y.β t) x)],
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν (y.β t)) * refP ν (y.β t)) has_pos 1 hmt.2 fun x hx => by
          have := hpt x hx; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν (y.β t) x)]⟩
    have hphi_pt_as : ∀ t ∈ nearSet, ∀ (htβ : βmin ≤ y.β t), ∀ i ∈ centralModes,
        let St := PF.five (y.β t) htβ
        let at' := refA ν (y.β t)
        let Pt := refP ν (y.β t)
        Measurable (St.phiU i) ∧ Measurable (St.phiV i) ∧
        (∀ x ≥ 0, |St.phiU i x| + |St.phiV i x| ≤ Nin.eval at' * (1 + x)) ∧
        MemLp (fun x => (St.phiU i x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (St.phiV i x : ℂ)) 2 (ouMeasure as) ∧
        prepFnNorm as Ps C.H C.Jsp C.Kout (St.phiU i) (St.phiV i) ≤ Ntr.eval as * √Pt := by
      intro t ht htβ i hi St at' Pt
      have hut := hunpack (y.β t) (hβ_ge_star t ht.1)
      have hCFt := hcf (y.β t) hut.1 ν hν_mem
      have hat_ge : 50000 ≤ at' := hCFt.ha
      have hat_pos : 0 < at' := by linarith only [hat_ge]
      have hPt_ge : (10 : ℝ) ^ 8 ≤ Pt := hCFt.hPb
      have hPt_pos : 0 < Pt := by linarith only [hPt_ge]
      have hsqPt_pos : 0 < √Pt := Real.sqrt_pos.mpr hPt_pos
      have hsqPt_ge1 : 1 ≤ √Pt := by rw [Real.le_sqrt zero_le_one hPt_pos.le]; linarith only [hPt_ge]
      have hphi_cont_u : Continuous (St.phiU i) :=
        ((Complex.continuous_re.comp_continuousOn (ouRep_spec (PF.coupled (y.β t) htβ).ha
          (R10.pairFormDomain.of_ouDomain (St.phi i).2).1).1).comp_continuous continuous_abs fun x => abs_nonneg x)
      have hphi_cont_v : Continuous (St.phiV i) :=
        ((Complex.continuous_re.comp_continuousOn (ouRep_spec (PF.coupled (y.β t) htβ).ha
          (R10.pairFormDomain.of_ouDomain (St.phi i).2).2).1).comp_continuous continuous_abs fun x => abs_nonneg x)
      obtain ⟨hchi_col_t, hFa_pt_t, _, _⟩ := hcol' (y.β t) htβ hut.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨_, hci_t, hphi_in⟩ := hrow_bd (y.β t) htβ hut.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
      have hpt_phi : ∀ x ≥ 0, |St.phiU i x| + |St.phiV i x| ≤ Nin.eval at' * (1 + x) := fun x hx => by
        have h1 : |St.chiU i x| + |St.chiV i x| ≤ Ncol.eval at' * √(1 + x) := (hchi_col_t i hi).1 x hx
        have h2 : |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| ≤ Ncol.eval at' * Pt * (1 + x) := hFa_pt_t x hx
        have hsq : √(1 + x) ≤ 1 + x := by
          have : √(1 + x) ^ 2 ≤ (1 + x) ^ 2 := by rw [Real.sq_sqrt (by linarith only [hx])]; nlinarith only [hx]
          nlinarith only [this, Real.sqrt_nonneg (1 + x), hx]
        have hu_eq : St.phiU i x = St.chiU i x + St.pinCoeff i * refFaU ν (y.β t) x := by unfold FiveModeData.chiU; ring
        have hv_eq : St.phiV i x = St.chiV i x + St.pinCoeff i * refFaV ν (y.β t) x := by unfold FiveModeData.chiV; ring
        have htri : |St.phiU i x| + |St.phiV i x| ≤
            (|St.chiU i x| + |St.chiV i x|) + |St.pinCoeff i| * (|refFaU ν (y.β t) x| + |refFaV ν (y.β t) x|) := by
          rw [hu_eq, hv_eq]
          have a1 := abs_add_le (St.chiU i x) (St.pinCoeff i * refFaU ν (y.β t) x)
          have a2 := abs_add_le (St.chiV i x) (St.pinCoeff i * refFaV ν (y.β t) x)
          rw [abs_mul] at a1 a2; linarith only [a1, a2]
        have hci_mul : |St.pinCoeff i| * (|refFaU ν (y.β t) x| + |refFaV ν (y.β t) x|) ≤
            Nrow.eval at' * Ncol.eval at' * (1 + x) := by
          calc _ ≤ (Nrow.eval at' / Pt) * (Ncol.eval at' * Pt * (1 + x)) :=
                mul_le_mul hci_t h2 (add_nonneg (abs_nonneg _) (abs_nonneg _))
                  (div_nonneg (Nrow.eval_nonneg hat_pos.le) hPt_pos.le)
            _ = Nrow.eval at' * Ncol.eval at' * (1 + x) := by field_simp [hPt_pos.ne']
        have hNin_ge : Ncol.eval at' + Nrow.eval at' * Ncol.eval at' ≤ Nin.eval at' := by
          dsimp only [Nin]; simp only [PosPoly.eval_add, PosPoly.eval_mul]
          linarith only [Nrow.eval_nonneg hat_pos.le]
        have hchi_le : |St.chiU i x| + |St.chiV i x| ≤ Ncol.eval at' * (1 + x) :=
          h1.trans (mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg hat_pos.le))
        nlinarith only [htri, hchi_le, hci_mul, hNin_ge, hx]
      have hmem_u := memLp_ouMeasure_of_poly_bound (M := Nin.eval at') has_pos 1 hphi_cont_u.measurable fun x hx => by
        have := hpt_phi x hx; rw [pow_one]; linarith only [this, abs_nonneg (St.phiV i x)]
      have hmem_v := memLp_ouMeasure_of_poly_bound (M := Nin.eval at') has_pos 1 hphi_cont_v.measurable fun x hx => by
        have := hpt_phi x hx; rw [pow_one]; linarith only [this, abs_nonneg (St.phiU i x)]
      -- Transfer `St.phi i / √Pt` via `htr0` (`filteredprepv6_nearby_statement'`)!
      have hnear_st := hsp_near s hs t ht.1 ht.2
      have hNin_ge_row : Nrow.eval at' ≤ Nin.eval at' := by
        dsimp only [Nin]; simp only [PosPoly.eval_add, PosPoly.eval_mul]
        linarith only [Ncol.eval_nonneg hat_pos.le, mul_nonneg (Nrow.eval_nonneg hat_pos.le) (Ncol.eval_nonneg hat_pos.le)]
      have htr_bd := (htr0 (y.β s) (y.β t) (hβ_ge_tr s hs) (hβ_ge_tr t ht.1) (by rw [abs_sub_comm]; exact ht.2)
        hnear_st.1 hnear_st.2.1 (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt)
        (hphi_cont_u.measurable.div_const _) (hphi_cont_v.measurable.div_const _)
        (hphi_in.trans hNin_ge_row) (fun x hx => by
          rw [abs_div, abs_div, abs_of_pos hsqPt_pos, ← add_div]
          calc (|St.phiU i x| + |St.phiV i x|) / √Pt
              ≤ (Nin.eval at' * (1 + x)) / 1 :=
                div_le_div₀ (mul_nonneg (Nin.eval_nonneg hat_pos.le) (by linarith only [hx]))
                  (hpt_phi x hx) zero_lt_one hsqPt_ge1
            _ ≤ Nin.eval at' * (1 + x) ^ 4 := by
                rw [div_one]
                have h14 : 1 + x ≤ (1 + x) ^ 4 := by
                  have h1x : 1 ≤ 1 + x := by linarith only [hx]
                  calc 1 + x = (1 + x) ^ 1 := (pow_one _).symm
                    _ ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
                exact mul_le_mul_of_nonneg_left h14 (Nin.eval_nonneg hat_pos.le))).1
      have hscale : prepFnNorm as Ps C.H C.Jsp C.Kout (St.phiU i) (St.phiV i) =
          √Pt * prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := by
        unfold prepFnNorm prepNorm
        have h1 : √(∫ x in Ioi (0 : ℝ), (St.phiU i x ^ 2 + St.phiV i x ^ 2) * gw as x) =
            √Pt * √(∫ x in Ioi (0 : ℝ), ((St.phiU i x / √Pt) ^ 2 + (St.phiV i x / √Pt) ^ 2) * gw as x) := by
          have hs' := sqrt_integral_div_sq (a := as) hsqPt_pos (St.phiU i) (St.phiV i)
          rw [hs']; field_simp [hsqPt_pos.ne']
        have h2 : sSup ((fun x => |St.phiU i x| + |St.phiV i x|) '' Icc 0 3) =
            √Pt * sSup ((fun x => |St.phiU i x / √Pt| + |St.phiV i x / √Pt|) '' Icc 0 3) := by
          rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hsqPt_pos.le]
          congr 1; ext y; simp only [mem_image, smul_eq_mul, mem_smul_set]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨|St.phiU i x / √Pt| + |St.phiV i x / √Pt|, ⟨x, hx, rfl⟩, ?_⟩
            rw [abs_div, abs_div, abs_of_pos hsqPt_pos]; field_simp [hsqPt_pos.ne']
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            rw [abs_div, abs_div, abs_of_pos hsqPt_pos]; field_simp [hsqPt_pos.ne']
        have h3 : sSup ((fun x => (1 + x) ^ (-C.Jsp) * |St.phiU i x|) '' Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) =
            √Pt * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |St.phiU i x / √Pt|) '' Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) := by
          conv_rhs => rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hsqPt_pos.le]
          congr 1; ext y; simp only [mem_image, smul_eq_mul, mem_smul_set]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨(1 + x) ^ (-C.Jsp) * |St.phiU i x / √Pt|, ⟨x, hx, rfl⟩, ?_⟩
            rw [abs_div, abs_of_pos hsqPt_pos]; field_simp [hsqPt_pos.ne']
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            rw [abs_div, abs_of_pos hsqPt_pos]; field_simp [hsqPt_pos.ne']
        rw [h1, h2, h3]; ring
      refine ⟨hphi_cont_u.measurable, hphi_cont_v.measurable, hpt_phi, hmem_u, hmem_v, ?_⟩
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right htr_bd hsqPt_pos.le
    -- `AEStronglyMeasurable` of `diffF` and `diffQF` on `nearSet`!
    have hFt_cont : ContinuousOn (fun t =>
        ((R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)),
          R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ))) : H2Space as)) nearSet := by
      have hβ_c : ContinuousOn y.β (Icc s₀ S) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
      have hlog_cont : ContinuousOn (fun t => Real.log (y.β t)) nearSet :=
        (hβ_c.mono (fun t (ht : t ∈ nearSet) => ht.1)).log
          fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t ht.1)).ne'
      rw [Metric.continuousOn_iff]
      intro t₁ ht₁ ε hε
      let L : ℝ := Ndiff.eval as * Ps ^ 2 + 1
      have hL_pos : 0 < L := by dsimp only [L]; have := Ndiff.eval_nonneg has_pos.le; positivity
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp hlog_cont t₁ ht₁ (ε / L) (div_pos hε hL_pos)
      refine ⟨δ, hδ, fun t₂ ht₂ hdist => ?_⟩
      rw [dist_eq_norm]
      have hm1 := hFa_memLp_as t₁ ht₁; have hm2 := hFa_memLp_as t₂ ht₂
      have h2u : (R10.toLpOU as (fun x => (refFaU ν (y.β t₂) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => (refFaU ν (y.β t₂) x : ℂ)) := by rw [R10.toLpOU_eq_of_memLp hm2.1]; exact hm2.1.coeFn_toLp
      have h1u : (R10.toLpOU as (fun x => (refFaU ν (y.β t₁) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => (refFaU ν (y.β t₁) x : ℂ)) := by rw [R10.toLpOU_eq_of_memLp hm1.1]; exact hm1.1.coeFn_toLp
      have h2v : (R10.toLpOU as (fun x => (refFaV ν (y.β t₂) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => (refFaV ν (y.β t₂) x : ℂ)) := by rw [R10.toLpOU_eq_of_memLp hm2.2]; exact hm2.2.coeFn_toLp
      have h1v : (R10.toLpOU as (fun x => (refFaV ν (y.β t₁) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => (refFaV ν (y.β t₁) x : ℂ)) := by rw [R10.toLpOU_eq_of_memLp hm1.2]; exact hm1.2.coeFn_toLp
      have hae_u : ((R10.toLpOU as (fun x => (refFaU ν (y.β t₂) x : ℂ)) -
          R10.toLpOU as (fun x => (refFaU ν (y.β t₁) x : ℂ)) : HSpace as) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => ((refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x : ℝ) : ℂ)) := by
        filter_upwards [Lp.coeFn_sub (R10.toLpOU as (fun x => (refFaU ν (y.β t₂) x : ℂ)))
          (R10.toLpOU as (fun x => (refFaU ν (y.β t₁) x : ℂ))), h2u, h1u] with x hsub h2 h1
        rw [hsub, Pi.sub_apply, h2, h1, Complex.ofReal_sub]
      have hae_v : ((R10.toLpOU as (fun x => (refFaV ν (y.β t₂) x : ℂ)) -
          R10.toLpOU as (fun x => (refFaV ν (y.β t₁) x : ℂ)) : HSpace as) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => ((refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x : ℝ) : ℂ)) := by
        filter_upwards [Lp.coeFn_sub (R10.toLpOU as (fun x => (refFaV ν (y.β t₂) x : ℂ)))
          (R10.toLpOU as (fun x => (refFaV ν (y.β t₁) x : ℂ))), h2v, h1v] with x hsub h2 h1
        rw [hsub, Pi.sub_apply, h2, h1, Complex.ofReal_sub]
      have hnorm_le_x2 : ‖((R10.toLpOU as (fun x => (refFaU ν (y.β t₂) x : ℂ)),
            R10.toLpOU as (fun x => (refFaV ν (y.β t₂) x : ℂ))) : H2Space as) -
            (R10.toLpOU as (fun x => (refFaU ν (y.β t₁) x : ℂ)),
             R10.toLpOU as (fun x => (refFaV ν (y.β t₁) x : ℂ)))‖ ≤
          x2Norm as (fun x => refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x)
            (fun x => refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) := by
        rw [Prod.norm_def, max_le_iff]
        have hsq1 : ‖(R10.toLpOU as (fun x => (refFaU ν (y.β t₂) x : ℂ)) -
            R10.toLpOU as (fun x => (refFaU ν (y.β t₁) x : ℂ)))‖ ^ 2 =
            ∫ x in Ioi (0 : ℝ), (refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x) ^ 2 * gw as x := by
          rw [norm_sq_eq_integral, integral_ouMeasure as]
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac as hae_u)] with x hx hxi
          have hgw : ouW as x = gw as x := by unfold ouW gw; ring_nf
          rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
        have hsq2 : ‖(R10.toLpOU as (fun x => (refFaV ν (y.β t₂) x : ℂ)) -
            R10.toLpOU as (fun x => (refFaV ν (y.β t₁) x : ℂ)))‖ ^ 2 =
            ∫ x in Ioi (0 : ℝ), (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ^ 2 * gw as x := by
          rw [norm_sq_eq_integral, integral_ouMeasure as]
          refine setIntegral_congr_ae measurableSet_Ioi ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac as hae_v)] with x hx hxi
          have hgw : ouW as x = gw as x := by unfold ouW gw; ring_nf
          rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
        have h1_int : IntegrableOn (fun x => (refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x) ^ 2 * gw as x) (Ioi 0) := by
          have hsub : MemLp (fun x => ((refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x : ℝ) : ℂ)) 2 (ouMeasure as) :=
            (hm2.1.sub hm1.1).ae_eq (ae_of_all _ fun x => by simp [Pi.sub_apply])
          exact integrableOn_sq_mul_gw_of_memLp hsub
        have h2_int : IntegrableOn (fun x => (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ^ 2 * gw as x) (Ioi 0) := by
          have hsub : MemLp (fun x => ((refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x : ℝ) : ℂ)) 2 (ouMeasure as) :=
            (hm2.2.sub hm1.2).ae_eq (ae_of_all _ fun x => by simp [Pi.sub_apply])
          exact integrableOn_sq_mul_gw_of_memLp hsub
        unfold x2Norm
        refine ⟨?_, ?_⟩
        · rw [← Real.sqrt_sq (norm_nonneg _), Prod.fst_sub, hsq1]
          exact Real.sqrt_le_sqrt (setIntegral_mono_on h1_int (by
            have hadd : (fun x => ((refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x) ^ 2 +
                (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ^ 2) * gw as x) =
                fun x => (refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x) ^ 2 * gw as x +
                  (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ^ 2 * gw as x := by funext x; ring
            rw [hadd]; exact h1_int.add h2_int) measurableSet_Ioi fun x _ => by
              have := gw_pos as x; nlinarith only [sq_nonneg (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x), this])
        · rw [← Real.sqrt_sq (norm_nonneg _), Prod.snd_sub, hsq2]
          exact Real.sqrt_le_sqrt (setIntegral_mono_on h2_int (by
            have hadd : (fun x => ((refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x) ^ 2 +
                (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ^ 2) * gw as x) =
                fun x => (refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x) ^ 2 * gw as x +
                  (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ^ 2 * gw as x := by funext x; ring
            rw [hadd]; exact h1_int.add h2_int) measurableSet_Ioi fun x _ => by
              have := gw_pos as x; nlinarith only [sq_nonneg (refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x), this])
      have hx2_le_prep : x2Norm as (fun x => refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x)
            (fun x => refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ≤
          prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x)
            (fun x => refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) := by
        unfold prepFnNorm prepNorm x2Norm
        have hsqP : 1 ≤ √Ps := by rw [Real.le_sqrt zero_le_one hPs_pos.le]; linarith only [hPs_ge]
        have h0 : √(∫ x in Ioi (0 : ℝ), ((refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x) ^ 2 +
              (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ^ 2) * gw as x) ≤
            √Ps * √(∫ x in Ioi (0 : ℝ), ((refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x) ^ 2 +
              (refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x) ^ 2) * gw as x) :=
          le_mul_of_one_le_left (Real.sqrt_nonneg _) hsqP
        have h1 : 0 ≤ sSup ((fun x => |refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x| +
            |refFaV ν (y.β t₂) x - refFaV ν (y.β t₁) x|) '' Icc 0 3) :=
          Real.sSup_nonneg fun r hr => by rcases hr with ⟨x, _, rfl⟩; positivity
        have h2 : 0 ≤ sSup ((fun x => (1 + x) ^ (-C.Jsp) * |refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x|) ''
            Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) :=
          Real.sSup_nonneg fun r hr => by
            rcases hr with ⟨x, hx, rfl⟩
            exact mul_nonneg (Real.rpow_nonneg (by linarith only [le_trans hcut_s_nn hx]) _) (abs_nonneg _)
        have h3 : 0 ≤ Ps ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |refFaU ν (y.β t₂) x - refFaU ν (y.β t₁) x|) ''
            Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) := mul_nonneg (Real.rpow_nonneg hPs_pos.le _) h2
        linarith only [h0, h1, h3]
      have hdiff_bd := hdiff' (y.β s) (y.β t₁) (y.β t₂) hus.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hunpack (y.β t₁) (hβ_ge_star t₁ ht₁.1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hunpack (y.β t₂) (hβ_ge_star t₂ ht₂.1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by rw [abs_sub_comm]; exact ht₁.2) (by rw [abs_sub_comm]; exact ht₂.2)
      have hlog_lt := hδ_spec t₂ ht₂ hdist
      rw [Real.dist_eq] at hlog_lt
      calc _ ≤ Ndiff.eval as * |Real.log (y.β t₂) - Real.log (y.β t₁)| * Ps ^ 2 :=
            hnorm_le_x2.trans (hx2_le_prep.trans hdiff_bd)
        _ ≤ L * |Real.log (y.β t₂) - Real.log (y.β t₁)| := by
            dsimp only [L]; nlinarith only [abs_nonneg (Real.log (y.β t₂) - Real.log (y.β t₁))]
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hlog_lt hL_pos
        _ = ε := mul_div_cancel₀ ε hL_pos.ne'
    have hdiffF_meas : AEStronglyMeasurable (fun t => (diffF t, (0 : ℂ))) (volume.restrict nearSet) := by
      have h1 : AEStronglyMeasurable (fun t => ((γ t : ℝ) : ℂ)) (volume.restrict nearSet) :=
        (Complex.continuous_ofReal.measurable.comp hγ_meas).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t =>
          ((R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)),
            R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ))) : H2Space as) - refColAt ν (y.β s) as)
          (volume.restrict nearSet) :=
        (hFt_cont.sub continuousOn_const).aestronglyMeasurable hnear_meas
      exact (h1.smul h2).prodMk aestronglyMeasurable_const
    -- Express `diffQF t` on `nearSet` explicitly as `diffF t - γ(t) Π_t(F_t) + γ(t) Π_s(F_s)`!
    have hdiffQF_eq : ∀ t ∈ nearSet, ∀ htβ : βmin ≤ y.β t,
        let St := PF.five (y.β t) htβ
        diffQF t = diffF t -
          ((γ t * St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) •
            (R10.toLpOU as (fun x => (St.phiU .weak x : ℂ)), R10.toLpOU as (fun x => (St.phiV .weak x : ℂ))) -
          ((γ t * St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) •
            (R10.toLpOU as (fun x => (St.phiU .amp x : ℂ)), R10.toLpOU as (fun x => (St.phiV .amp x : ℂ))) +
          ((γ t : ℝ) : ℂ) • Ss.projCentral (refColAt ν (y.β s) as) := by
      intro t ht htβ St
      have hFa_m := hFa_memLp_as t ht
      have hpw_m := hphi_pt_as t ht htβ .weak (by decide)
      have hpa_m := hphi_pt_as t ht htβ .amp (by decide)
      have hQFt_eq :
          (R10.toLpOU as (fun x => ((refFaU ν (y.β t) x -
            St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
            St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
           R10.toLpOU as (fun x => ((refFaV ν (y.β t) x -
            St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
            St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ))) =
          (R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)), R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ))) -
          ((St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) •
            (R10.toLpOU as (fun x => (St.phiU .weak x : ℂ)), R10.toLpOU as (fun x => (St.phiV .weak x : ℂ))) -
          ((St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) : ℝ) : ℂ) •
            (R10.toLpOU as (fun x => (St.phiU .amp x : ℂ)), R10.toLpOU as (fun x => (St.phiV .amp x : ℂ))) := by
        have hlin : ∀ (f g h : ℝ → ℝ) (c₁ c₂ : ℝ),
            MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
            MemLp (fun x => (g x : ℂ)) 2 (ouMeasure as) →
            MemLp (fun x => (h x : ℂ)) 2 (ouMeasure as) →
            R10.toLpOU as (fun x => (f x : ℂ) - (c₁ : ℂ) * (g x : ℂ) - (c₂ : ℂ) * (h x : ℂ)) =
              R10.toLpOU as (fun x => (f x : ℂ)) - (c₁ : ℂ) • R10.toLpOU as (fun x => (g x : ℂ)) -
                (c₂ : ℂ) • R10.toLpOU as (fun x => (h x : ℂ)) := fun f g h c₁ c₂ hf hg hh => by
          have hm : MemLp (fun x => (f x : ℂ) - (c₁ : ℂ) * (g x : ℂ) - (c₂ : ℂ) * (h x : ℂ)) 2 (ouMeasure as) := by
            have heq : (fun x => (f x : ℂ) - (c₁ : ℂ) * (g x : ℂ) - (c₂ : ℂ) * (h x : ℂ)) =
                fun x => (f x : ℂ) - (c₁ : ℂ) • (g x : ℂ) - (c₂ : ℂ) • (h x : ℂ) := by funext x; simp
            rw [heq]; exact (hf.sub (hg.const_smul (c₁ : ℂ))).sub (hh.const_smul (c₂ : ℂ))
          rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg, R10.toLpOU_eq_of_memLp hh]
          let Fp : HSpace as := hf.toLp _
          let Gp : HSpace as := hg.toLp _
          let Hp : HSpace as := hh.toLp _
          refine Lp.ext ?_
          filter_upwards [hm.coeFn_toLp, Lp.coeFn_sub (Fp - (c₁ : ℂ) • Gp) ((c₂ : ℂ) • Hp),
            Lp.coeFn_sub Fp ((c₁ : ℂ) • Gp), Lp.coeFn_smul (c₁ : ℂ) Gp, Lp.coeFn_smul (c₂ : ℂ) Hp,
            hf.coeFn_toLp, hg.coeFn_toLp, hh.coeFn_toLp] with x h0 hs1 hs2 hsm1 hsm2 h1 h2 h3
          rw [h0, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, h1, h2, h3]
          simp [smul_eq_mul]
        let cw : ℝ := St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t))
        let ca : ℝ := St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t))
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sub, Prod.smul_fst]
          exact hlin (refFaU ν (y.β t)) (St.phiU .weak) (St.phiU .amp) cw ca hFa_m.1 hpw_m.2.2.2.1 hpa_m.2.2.2.1
        · simp only [Prod.snd_sub, Prod.smul_snd]
          exact hlin (refFaV ν (y.β t)) (St.phiV .weak) (St.phiV .amp) cw ca hFa_m.2 hpw_m.2.2.2.2.1 hpa_m.2.2.2.2.1
      have hdiffQF_at : diffQF t = ((γ t : ℝ) : ℂ) •
          ((R10.toLpOU as (fun x => ((refFaU ν (y.β t) x -
              St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
              St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
            R10.toLpOU as (fun x => ((refFaV ν (y.β t) x -
              St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
              St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ))) -
            Ss.projComp (refColAt ν (y.β s) as)) := by
        dsimp only [diffQF, St]
        simp only [htβ, ↓reduceDIte]
      rw [hdiffQF_at, hQFt_eq]
      have hcomp_eq : Ss.projComp (refColAt ν (y.β s) as) =
          refColAt ν (y.β s) as - Ss.projCentral (refColAt ν (y.β s) as) := rfl
      rw [hcomp_eq]
      dsimp only [diffF]
      simp only [smul_sub, smul_smul, Complex.ofReal_mul]
      abel
    have hdiffQF_meas : AEStronglyMeasurable (fun t => (diffQF t, (0 : ℂ))) (volume.restrict nearSet) := by
      have hβ_c : ContinuousOn y.β (Icc s₀ S) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
      have hβ_cont : ContinuousOn y.β nearSet := hβ_c.mono fun t ht => ht.1
      have hterm_meas : ∀ i ∈ centralModes,
          AEStronglyMeasurable (fun t =>
            ((γ t * (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (refFaU ν (y.β t)) (refFaV ν (y.β t)) else 0) : ℝ) : ℂ) •
            (if ht : βmin ≤ y.β t then
              ((R10.toLpOU as (fun x => ((PF.five (y.β t) ht).phiU i x : ℂ)),
                R10.toLpOU as (fun x => ((PF.five (y.β t) ht).phiV i x : ℂ))) : H2Space as) else 0))
            (volume.restrict nearSet) := fun i hi => by
        have h1 : AEStronglyMeasurable (fun t => ((γ t : ℝ) : ℂ)) (volume.restrict nearSet) :=
          (Complex.continuous_ofReal.measurable.comp hγ_meas).aestronglyMeasurable
        have h2 : ContinuousOn (fun t => if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (refFaU ν (y.β t)) (refFaV ν (y.β t)) else 0) nearSet :=
          (hrow_cont i hi).1.comp hβ_cont fun t ht => (hunpack (y.β t) (hβ_ge_star t ht.1)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h3 : ContinuousOn (fun t => if ht : βmin ≤ y.β t then
            ((R10.toLpOU as (fun x => ((PF.five (y.β t) ht).phiU i x : ℂ)),
              R10.toLpOU as (fun x => ((PF.five (y.β t) ht).phiV i x : ℂ))) : H2Space as) else 0) nearSet :=
          ((hrow_cont i hi).2 (y.β s) hus.2.2.2.2.2.2.2.2.2.2.2.2.2.1).comp hβ_cont
            fun t ht => (hunpack (y.β t) (hβ_ge_star t ht.1)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsc : AEStronglyMeasurable (fun t =>
            ((γ t * (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (refFaU ν (y.β t)) (refFaV ν (y.β t)) else 0) : ℝ) : ℂ))
            (volume.restrict nearSet) := by
          have heq : (fun t => ((γ t * (if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (refFaU ν (y.β t)) (refFaV ν (y.β t)) else 0) : ℝ) : ℂ)) =
              fun t => ((γ t : ℝ) : ℂ) * ((if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (refFaU ν (y.β t)) (refFaV ν (y.β t)) else 0 : ℝ) : ℂ) := by
            funext t; push_cast; rfl
          rw [heq]; exact h1.mul (Complex.continuous_ofReal.comp_continuousOn h2 |>.aestronglyMeasurable hnear_meas)
        exact hsc.smul (h3.aestronglyMeasurable hnear_meas)
      have h1 : AEStronglyMeasurable (fun t => ((γ t : ℝ) : ℂ) • Ss.projCentral (refColAt ν (y.β s) as))
          (volume.restrict nearSet) :=
        ((Complex.continuous_ofReal.measurable.comp hγ_meas).aestronglyMeasurable).smul aestronglyMeasurable_const
      have hdiffF_1 : AEStronglyMeasurable diffF (volume.restrict nearSet) :=
        continuous_fst.comp_aestronglyMeasurable hdiffF_meas
      have hQF_1 : AEStronglyMeasurable diffQF (volume.restrict nearSet) := by
        refine (((hdiffF_1.sub (hterm_meas .weak (by decide))).sub (hterm_meas .amp (by decide))).add h1).congr ?_
        filter_upwards [ae_restrict_mem hnear_meas] with t ht
        have htβ := (hγ_bd t ht.1).1
        rw [hdiffQF_eq t ht htβ]
        simp only [Pi.add_apply, Pi.sub_apply, htβ, ↓reduceDIte]
      exact hQF_1.prodMk aestronglyMeasurable_const
    -- Pointwise bounds on `diffF t` and `diffQF t` for `t ∈ nearSet` (`t ≠ s`)!
    have hdiffF_pt : ∀ t ∈ nearSet,
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffF t, 0)) ≤
          kY (s - t) * (γstar * (Ndiff.eval as * (Cnear * es * |s - t|) * Ps ^ 2)) ∧
        ‖(Ss.splitKernel (s - t) (diffF t, 0)).1‖ ≤
          kX (s - t) * (γstar * (Ndiff.eval as * (Cnear * es * |s - t|) * Ps ^ 2)) := by
      intro t ht
      have hmt := hFa_memLp_as t ht
      have hms := hFa_memLp_as s ⟨hs, by show |refA ν (y.β s) - as| ≤ 1; simp [as]⟩
      have hut := hunpack (y.β t) (hβ_ge_star t ht.1)
      have hmeas_t := hFa_meas (y.β t) hut.2.2.2.2.2.1
      have hmeas_s := hFa_meas (y.β s) hus.2.2.2.2.2.1
      have hpt_t := (hcol' (y.β t) (hγ_bd t ht.1).1 hut.2.2.2.2.2.2.2.2.2.2.1).2.1
      have hpt_s := (hcol' (y.β s) hβs hus.2.2.2.2.2.2.2.2.2.2.1).2.1
      let gu : ℝ → ℝ := fun x => refFaU ν (y.β t) x - refFaU ν (y.β s) x
      let gv : ℝ → ℝ := fun x => refFaV ν (y.β t) x - refFaV ν (y.β s) x
      let g : H2Space as :=
        (R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)),
         R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ))) - refColAt ν (y.β s) as
      have htu : (R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => (refFaU ν (y.β t) x : ℂ)) := by rw [R10.toLpOU_eq_of_memLp hmt.1]; exact hmt.1.coeFn_toLp
      have hsu : (R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => (refFaU ν (y.β s) x : ℂ)) := by rw [R10.toLpOU_eq_of_memLp hms.1]; exact hms.1.coeFn_toLp
      have htv : (R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => (refFaV ν (y.β t) x : ℂ)) := by rw [R10.toLpOU_eq_of_memLp hmt.2]; exact hmt.2.coeFn_toLp
      have hsv : (R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as]
          (fun x => (refFaV ν (y.β s) x : ℂ)) := by rw [R10.toLpOU_eq_of_memLp hms.2]; exact hms.2.coeFn_toLp
      have hgu_ae : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gu x : ℂ)) := by
        change ((R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)) -
            R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ)) : HSpace as) : ℝ → ℂ) =ᵐ[ouMeasure as] _
        filter_upwards [Lp.coeFn_sub (R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)))
          (R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ))), htu, hsu] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]; dsimp only [gu]; push_cast; rfl
      have hgv_ae : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gv x : ℂ)) := by
        change ((R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ)) -
            R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ)) : HSpace as) : ℝ → ℂ) =ᵐ[ouMeasure as] _
        filter_upwards [Lp.coeFn_sub (R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ)))
          (R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ))), htv, hsv] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]; dsimp only [gv]; push_cast; rfl
      have hfin : IsPrepFinite Ps C.Jsp C.Kout gu gv := by
        have hCFt := hcf (y.β t) hut.1 ν hν_mem
        have hat_ge_t : 50000 ≤ refA ν (y.β t) := hCFt.ha
        have hat_nn : 0 ≤ refA ν (y.β t) := by linarith only [hat_ge_t]
        have hPt_ge_t : (10 : ℝ) ^ 8 ≤ refP ν (y.β t) := hCFt.hPb
        have hPt_nn : 0 ≤ refP ν (y.β t) := by linarith only [hPt_ge_t]
        refine isPrepFinite_of_poly_bound (k := 1) (add_nonneg (mul_nonneg (Ncol.eval_nonneg hat_nn) hPt_nn)
          (mul_nonneg (Ncol.eval_nonneg has_pos.le) hPs_pos.le)) (by norm_num; linarith [C.hJsp]) hcut_s_nn fun x hx => ?_
        have h1 := hpt_t x hx; have h2 := hpt_s x hx
        have a1 := abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x)
        have a2 := abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x)
        dsimp only [gu, gv]; rw [pow_one]; linarith only [h1, h2, a1, a2]
      have hprep := hk_app (s - t) g gu gv (hmeas_t.1.sub hmeas_s.1) (hmeas_t.2.sub hmeas_s.2) hfin hgu_ae hgv_ae
      have hdiff_bd := hdiff' (y.β s) (y.β s) (y.β t) hus.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hus.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by simp) (by rw [abs_sub_comm]; exact ht.2)
      have hlog_bd : |Real.log (y.β t) - Real.log (y.β s)| ≤ Cnear * es * |s - t| := by
        have h1 := (hsp_near s hs t ht.1 ht.2).2.2.2.2
        rw [abs_sub_comm t s] at h1
        exact h1
      have hprep_le : prepFnNorm as Ps C.H C.Jsp C.Kout gu gv ≤ Ndiff.eval as * (Cnear * es * |s - t|) * Ps ^ 2 :=
        hdiff_bd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_bd (Ndiff.eval_nonneg has_pos.le)) (sq_nonneg Ps))
      have hsk_smul : Ss.splitKernel (s - t) (diffF t, 0) = ((γ t : ℝ) : ℂ) • Ss.splitKernel (s - t) (g, 0) := by
        have hpair : ((diffF t, (0 : ℂ)) : AugSpace as) = ((γ t : ℝ) : ℂ) • (g, (0 : ℂ)) := by
          refine Prod.ext rfl (by simp)
        rw [hpair]; exact (splitKernel_linear Ss (s - t) _ _ 0).2.2
      rw [hsk_smul]
      by_cases hst : s - t = 0
      · have h0 : Ss.splitKernel (s - t) (g, 0) = 0 := by
          unfold FiveModeData.splitKernel; simp [hst]
        rw [h0, smul_zero, augYNorm_zero Ss C.M hPs_pos, Prod.fst_zero, norm_zero]
        have hN_nn := Ndiff.eval_nonneg has_pos.le
        exact ⟨mul_nonneg (hk_nn _).1 (by positivity), mul_nonneg (hk_nn _).2 (by positivity)⟩
      · have hdom_g := splitKernel_mem_pairFormDomain Ss hPhi_dom_s hst (g, 0)
        have hγ_le : |γ t| ≤ γstar := (hγ_bd t ht.1).2
        refine ⟨?_, ?_⟩
        · have hsm := augYNorm_smul_le Ss C.M hPs_pos ((γ t : ℝ) : ℂ) (x := Ss.splitKernel (s - t) (g, 0)) hdom_g
          rw [Complex.norm_real, Real.norm_eq_abs] at hsm
          calc _ ≤ |γ t| * (kY (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv) :=
                hsm.trans (mul_le_mul_of_nonneg_left hprep.1 (abs_nonneg _))
            _ ≤ γstar * (kY (s - t) * (Ndiff.eval as * (Cnear * es * |s - t|) * Ps ^ 2)) :=
                mul_le_mul hγ_le (mul_le_mul_of_nonneg_left hprep_le (hk_nn _).1)
                  (mul_nonneg (hk_nn _).1 (prepFnNorm_nonneg hPs_pos.le hcut_s_nn gu gv)) hγstar_nn
            _ = _ := by ring
        · rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          calc _ ≤ |γ t| * (kX (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv) :=
                mul_le_mul_of_nonneg_left hprep.2 (abs_nonneg _)
            _ ≤ γstar * (kX (s - t) * (Ndiff.eval as * (Cnear * es * |s - t|) * Ps ^ 2)) :=
                mul_le_mul hγ_le (mul_le_mul_of_nonneg_left hprep_le (hk_nn _).2)
                  (mul_nonneg (hk_nn _).2 (prepFnNorm_nonneg hPs_pos.le hcut_s_nn gu gv)) hγstar_nn
            _ = _ := by ring
    -- Pointwise bounds on the central-projection correction terms `diffQF t - diffF t`!
    let Bproj : ℝ := 200 * Cnear * √Cnear * 2 ^ Nrow.deg * (Nrow.eval as * Ntr.eval as) * μs * Ps ^ (3 / 2 : ℝ)
    have hdiffQF_pt : ∀ t ∈ nearSet,
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0)) ≤
          kY (s - t) * (γstar * (Ndiff.eval as * (Cnear * es * |s - t|) * Ps ^ 2 + Bproj)) ∧
        ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖ ≤
          kX (s - t) * (γstar * (Ndiff.eval as * (Cnear * es * |s - t|) * Ps ^ 2 + Bproj)) := by
      intro t ht
      have htβ := (hγ_bd t ht.1).1
      have hγ_le : |γ t| ≤ γstar := (hγ_bd t ht.1).2
      -- Helper to bound `|St.psiFn i (Fa_t)| * prepFnNorm as Ps (St.phi i)` for ANY `r ∈ nearSet`!
      have hmode_bd : ∀ r ∈ nearSet, ∀ hrβ : βmin ≤ y.β r, ∀ i ∈ centralModes,
          let Sr := PF.five (y.β r) hrβ
          let phiEmb : H2Space as :=
            (R10.toLpOU as (fun x => (Sr.phiU i x : ℂ)), R10.toLpOU as (fun x => (Sr.phiV i x : ℂ)))
          |Sr.psiFn i (refFaU ν (y.β r)) (refFaV ν (y.β r))| *
            prepFnNorm as Ps C.H C.Jsp C.Kout (Sr.phiU i) (Sr.phiV i) ≤
            (50 * Cnear * √Cnear * 2 ^ Nrow.deg * (Nrow.eval as * Ntr.eval as)) * μs * Ps ^ (3 / 2 : ℝ) ∧
          (Ss.augYNorm C.M (Ss.splitKernel (s - t) (phiEmb, 0)) ≤ kY (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout (Sr.phiU i) (Sr.phiV i)) ∧
          (‖(Ss.splitKernel (s - t) (phiEmb, 0)).1‖ ≤ kX (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout (Sr.phiU i) (Sr.phiV i)) := by
        intro r hr hrβ i hi Sr phiEmb
        have hur := hunpack (y.β r) (hβ_ge_star r hr.1)
        have hCFr := hcf (y.β r) hur.1 ν hν_mem
        let ar := refA ν (y.β r); let Pr := refP ν (y.β r); let μr := refMu ν (y.β r)
        have har_ge : 50000 ≤ ar := hCFr.ha
        have har_pos : 0 < ar := by linarith only [har_ge]
        have hPr_ge : (10 : ℝ) ^ 8 ≤ Pr := hCFr.hPb
        have hPr_pos : 0 < Pr := by linarith only [hPr_ge]
        have hnear_sr := hsp_near s hs r hr.1 hr.2
        have hPr_le : Pr ≤ Cnear * Ps := by
          have h4 := (le_div_iff₀ hPr_pos).mp hnear_sr.1
          have h5 := mul_le_mul_of_nonneg_left h4 (lt_of_lt_of_le zero_lt_one hCnear_ge1).le
          rw [← mul_assoc, mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one hCnear_ge1).ne', one_mul] at h5
          linarith only [h5]
        have hμr_le : μr ≤ 48 * μs := by
          have h1 := (hμ_asymp (y.β r) hur.2.2.2.2.2.2.2.1).2
          have h2 := (hμ_asymp (y.β s) hus.2.2.2.2.2.2.2.1).1
          have har_le : ar ≤ 2 * as := by linarith only [(abs_le.mp hr.2).2, has_ge]
          have hsq : √(2 * ar / (π * ν)) ≤ 2 * √(2 * as / (π * ν)) := by
            have hν_pos : 0 < ν := by linarith [PF.hν1]
            calc √(2 * ar / (π * ν)) ≤ √(4 * (2 * as / (π * ν))) := Real.sqrt_le_sqrt (by
                  have : 2 * ar ≤ 4 * (2 * as) := by linarith only [har_le, has_pos]
                  have := div_le_div_of_nonneg_right this (mul_pos Real.pi_pos hν_pos).le
                  linarith only [this, show 4 * (2 * as / (π * ν)) = 4 * (2 * as) / (π * ν) by ring])
              _ = 2 * √(2 * as / (π * ν)) := by
                  rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
                    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have hexp : Real.exp (-(ar / (2 * ν))) ≤ 3 * Real.exp (-(as / (2 * ν))) := by
            have h1' : Real.exp (-(ar / (2 * ν))) = Real.exp ((as - ar) / (2 * ν)) * Real.exp (-(as / (2 * ν))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [h1']
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hle1 : (as - ar) / (2 * ν) ≤ 1 := by
              rw [div_le_one (by linarith [PF.hν1])]; linarith only [(abs_le.mp hr.2).1, PF.hν1]
            exact (Real.exp_le_exp.mpr hle1).trans (by linarith [Real.exp_one_lt_d9])
          have hν_pos : 0 < ν := by linarith [PF.hν1]
          have hmul := mul_le_mul (mul_le_mul har_le hsq (Real.sqrt_nonneg _) (by positivity)) hexp (Real.exp_pos _).le (by positivity)
          linarith only [h1, h2, hmul]
        have hNrow_le : Nrow.eval ar ≤ 2 ^ Nrow.deg * Nrow.eval as :=
          (posPoly_eval_mono Nrow har_pos.le (by linarith only [(abs_le.mp hr.2).2, has_ge])).trans
            (posPoly_eval_two_mul_le Nrow has_pos.le)
        have hpsi_bd : |Sr.psiFn i (refFaU ν (y.β r)) (refFaV ν (y.β r))| ≤ Nrow.eval ar * μr * Pr := by
          have h1 := (hrow_bd (y.β r) hrβ hur.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).1
          have hre : |Sr.psiFn i (refFaU ν (y.β r)) (refFaV ν (y.β r))| ≤ ‖Sr.psi i (refColAt ν (y.β r) ar)‖ :=
            Complex.abs_re_le_norm _
          exact hre.trans h1
        obtain ⟨hmu, hmv, hpt_r, hmem_u, hmem_v, hprep_r⟩ := hphi_pt_as r hr hrβ i hi
        have hfin_r : IsPrepFinite Ps C.Jsp C.Kout (Sr.phiU i) (Sr.phiV i) :=
          isPrepFinite_of_poly_bound (k := 1) (Nin.eval_nonneg har_pos.le) (by norm_num; linarith [C.hJsp]) hcut_s_nn
            fun x hx => by rw [pow_one]; exact hpt_r x hx
        have hae_u : (phiEmb.1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (Sr.phiU i x : ℂ)) := by
          dsimp only [phiEmb]; rw [R10.toLpOU_eq_of_memLp hmem_u]; exact hmem_u.coeFn_toLp
        have hae_v : (phiEmb.2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (Sr.phiV i x : ℂ)) := by
          dsimp only [phiEmb]; rw [R10.toLpOU_eq_of_memLp hmem_v]; exact hmem_v.coeFn_toLp
        have hop := hk_app (s - t) phiEmb (Sr.phiU i) (Sr.phiV i) hmu hmv hfin_r hae_u hae_v
        refine ⟨?_, hop.1, hop.2⟩
        have hPr32 : Pr * √Pr ≤ Cnear * √Cnear * Ps ^ (3 / 2 : ℝ) := by
          rw [rpow_three_halves_eq hPs_pos.le]
          have hsq : √Pr ≤ √Cnear * √Ps := by
            rw [← Real.sqrt_mul (by linarith only [hCnear_ge1])]; exact Real.sqrt_le_sqrt hPr_le
          calc Pr * √Pr ≤ (Cnear * Ps) * (√Cnear * √Ps) := mul_le_mul hPr_le hsq (Real.sqrt_nonneg _) (by positivity)
            _ = Cnear * √Cnear * (Ps * √Ps) := by ring
        calc |Sr.psiFn i (refFaU ν (y.β r)) (refFaV ν (y.β r))| *
              prepFnNorm as Ps C.H C.Jsp C.Kout (Sr.phiU i) (Sr.phiV i)
            ≤ (Nrow.eval ar * μr * Pr) * (Ntr.eval as * √Pr) :=
              mul_le_mul hpsi_bd hprep_r (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _)
                (mul_nonneg (mul_nonneg (Nrow.eval_nonneg har_pos.le) hCFr.hmu.le) hPr_pos.le)
          _ = Nrow.eval ar * Ntr.eval as * μr * (Pr * √Pr) := by ring
          _ ≤ (2 ^ Nrow.deg * Nrow.eval as) * Ntr.eval as * (48 * μs) * (Cnear * √Cnear * Ps ^ (3 / 2 : ℝ)) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hNrow_le (Ntr.eval_nonneg has_pos.le))
                hμr_le hCFr.hmu.le (mul_nonneg (mul_nonneg (by positivity) (Nrow.eval_nonneg has_pos.le)) (Ntr.eval_nonneg has_pos.le)))
                hPr32 (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nrow.eval_nonneg has_pos.le)) (Ntr.eval_nonneg has_pos.le)) (by linarith only [hμs_pos]))
          _ ≤ (50 * Cnear * √Cnear * 2 ^ Nrow.deg * (Nrow.eval as * Ntr.eval as)) * μs * Ps ^ (3 / 2 : ℝ) := by
              have h1 : 0 ≤ Cnear * √Cnear * 2 ^ Nrow.deg := by positivity
              have h2 : 0 ≤ Nrow.eval as * Ntr.eval as := mul_nonneg (Nrow.eval_nonneg has_pos.le) (Ntr.eval_nonneg has_pos.le)
              have hnon : 0 ≤ Cnear * √Cnear * 2 ^ Nrow.deg * (Nrow.eval as * Ntr.eval as) * μs * Ps ^ (3 / 2 : ℝ) :=
                mul_nonneg (mul_nonneg (mul_nonneg h1 h2) hμs_pos.le) (Real.rpow_nonneg hPs_pos.le _)
              nlinarith only [hnon]
      -- Combine via `hdiffQF_eq` and linearity of `Ss.splitKernel (s - t)`!
      by_cases hst : s - t = 0
      · have h0 : Ss.splitKernel (s - t) (diffQF t, 0) = 0 := by unfold FiveModeData.splitKernel; simp [hst]
        rw [h0, augYNorm_zero Ss C.M hPs_pos, Prod.fst_zero, norm_zero]
        have hB_nn : 0 ≤ Bproj := by
          dsimp only [Bproj]
          have := Nrow.eval_nonneg has_pos.le; have := Ntr.eval_nonneg has_pos.le; positivity
        have hN_nn := Ndiff.eval_nonneg has_pos.le
        exact ⟨mul_nonneg (hk_nn _).1 (by positivity), mul_nonneg (hk_nn _).2 (by positivity)⟩
      · have hproj_s : Ss.projCentral (refColAt ν (y.β s) as) =
            ((Ss.psiFn .weak (refFaU ν (y.β s)) (refFaV ν (y.β s)) : ℝ) : ℂ) •
              (R10.toLpOU as (fun x => (Ss.phiU .weak x : ℂ)), R10.toLpOU as (fun x => (Ss.phiV .weak x : ℂ))) +
            ((Ss.psiFn .amp (refFaU ν (y.β s)) (refFaV ν (y.β s)) : ℝ) : ℂ) •
              (R10.toLpOU as (fun x => (Ss.phiU .amp x : ℂ)), R10.toLpOU as (fun x => (Ss.phiV .amp x : ℂ))) := by
          rw [fiveMode_projCentral_apply]
          have hphi_lp : ∀ i : ModeIdx, (Ss.phi i : H2Space as) =
              (R10.toLpOU as (fun x => (Ss.phiU i x : ℂ)), R10.toLpOU as (fun x => (Ss.phiV i x : ℂ))) := fun i => by
            have hdom := R10.pairFormDomain.of_ouDomain (Ss.phi i).2
            have hae1 : (fun x => (Ss.phiU i x : ℂ)) =ᵐ[ouMeasure as] (Ss.phi i : H2Space as).1 := by
              filter_upwards [(ouRep_spec Ds.ha hdom.1).2.1, ouMeasure_ae_pos as] with x hx hpos
              have hst' : star (Ss.phi i : H2Space as).1 = (Ss.phi i : H2Space as).1 :=
                congrArg Prod.fst (fiveMode_phi_star Ss i)
              have hrep_st := ouRep_star Ds.ha hdom.1 hpos.le
              rw [hst'] at hrep_st
              have him := Complex.conj_eq_iff_im.mp hrep_st.symm
              rw [hx]; apply Complex.ext <;> simp [FiveModeData.phiU, abs_of_pos hpos, him]
            have hae2 : (fun x => (Ss.phiV i x : ℂ)) =ᵐ[ouMeasure as] (Ss.phi i : H2Space as).2 := by
              filter_upwards [(ouRep_spec Ds.ha hdom.2).2.1, ouMeasure_ae_pos as] with x hx hpos
              have hst' : star (Ss.phi i : H2Space as).2 = (Ss.phi i : H2Space as).2 :=
                congrArg Prod.snd (fiveMode_phi_star Ss i)
              have hrep_st := ouRep_star Ds.ha hdom.2 hpos.le
              rw [hst'] at hrep_st
              have him := Complex.conj_eq_iff_im.mp hrep_st.symm
              rw [hx]; apply Complex.ext <;> simp [FiveModeData.phiV, abs_of_pos hpos, him]
            have hm1 : MemLp (fun x => (Ss.phiU i x : ℂ)) 2 (ouMeasure as) := (Lp.memLp (Ss.phi i : H2Space as).1).ae_eq hae1.symm
            have hm2 : MemLp (fun x => (Ss.phiV i x : ℂ)) 2 (ouMeasure as) := (Lp.memLp (Ss.phi i : H2Space as).2).ae_eq hae2.symm
            refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
            · rw [R10.toLpOU_eq_of_memLp hm1]; exact hae1.symm.trans hm1.coeFn_toLp.symm
            · rw [R10.toLpOU_eq_of_memLp hm2]; exact hae2.symm.trans hm2.coeFn_toLp.symm
          change (Ss.psi .weak) (R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ)),
              R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ))) • (Ss.phi .weak : H2Space as) +
            (Ss.psi .amp) (R10.toLpOU as (fun x => (refFaU ν (y.β s) x : ℂ)),
              R10.toLpOU as (fun x => (refFaV ν (y.β s) x : ℂ))) • (Ss.phi .amp : H2Space as) = _
          rw [fiveMode_psi_ofReal_eq Ss .weak, fiveMode_psi_ofReal_eq Ss .amp, hphi_lp .weak, hphi_lp .amp]
        let St := PF.five (y.β t) htβ
        let e1 : H2Space as := (R10.toLpOU as (fun x => (St.phiU .weak x : ℂ)), R10.toLpOU as (fun x => (St.phiV .weak x : ℂ)))
        let e2 : H2Space as := (R10.toLpOU as (fun x => (St.phiU .amp x : ℂ)), R10.toLpOU as (fun x => (St.phiV .amp x : ℂ)))
        let e3 : H2Space as := (R10.toLpOU as (fun x => (Ss.phiU .weak x : ℂ)), R10.toLpOU as (fun x => (Ss.phiV .weak x : ℂ)))
        let e4 : H2Space as := (R10.toLpOU as (fun x => (Ss.phiU .amp x : ℂ)), R10.toLpOU as (fun x => (Ss.phiV .amp x : ℂ)))
        let c1 : ℝ := γ t * St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t))
        let c2 : ℝ := γ t * St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t))
        let c3 : ℝ := γ t * Ss.psiFn .weak (refFaU ν (y.β s)) (refFaV ν (y.β s))
        let c4 : ℝ := γ t * Ss.psiFn .amp (refFaU ν (y.β s)) (refFaV ν (y.β s))
        have hsk_split : Ss.splitKernel (s - t) (diffQF t, 0) =
            Ss.splitKernel (s - t) (diffF t, 0) -
            (c1 : ℂ) • Ss.splitKernel (s - t) (e1, 0) -
            (c2 : ℂ) • Ss.splitKernel (s - t) (e2, 0) +
            (c3 : ℂ) • Ss.splitKernel (s - t) (e3, 0) +
            (c4 : ℂ) • Ss.splitKernel (s - t) (e4, 0) := by
          have hvec : ((diffQF t, (0 : ℂ)) : AugSpace as) =
              (diffF t, 0) - (c1 : ℂ) • (e1, 0) - (c2 : ℂ) • (e2, 0) + (c3 : ℂ) • (e3, 0) + (c4 : ℂ) • (e4, 0) := by
            rw [hdiffQF_eq t ht htβ, hproj_s]
            refine Prod.ext ?_ (by simp)
            dsimp only [c1, c2, c3, c4, e1, e2, e3, e4]
            simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_add, smul_smul, Complex.ofReal_mul]
            abel
          rw [hvec, (splitKernel_linear Ss (s - t) 0 _ _).1, (splitKernel_linear Ss (s - t) 0 _ _).1,
            (splitKernel_linear Ss (s - t) 0 _ _).2.1, (splitKernel_linear Ss (s - t) 0 _ _).2.1,
            (splitKernel_linear Ss (s - t) _ _ 0).2.2, (splitKernel_linear Ss (s - t) _ _ 0).2.2,
            (splitKernel_linear Ss (s - t) _ _ 0).2.2, (splitKernel_linear Ss (s - t) _ _ 0).2.2]
        have hs_mem : s ∈ nearSet := ⟨hs, by show |refA ν (y.β s) - as| ≤ 1; simp [as]⟩
        have hm1 := hmode_bd t ht htβ .weak (by decide)
        have hm2 := hmode_bd t ht htβ .amp (by decide)
        have hm3 := hmode_bd s hs_mem hβs .weak (by decide)
        have hm4 := hmode_bd s hs_mem hβs .amp (by decide)
        have hF_bd := hdiffF_pt t ht
        have hterm_b : ∀ (c : ℝ) (ψ : ℝ) (P_n : ℝ) (kval : ℝ) (hP_nn : 0 ≤ P_n) (hk_n : 0 ≤ kval),
            c = γ t * ψ →
            |ψ| * P_n ≤ (50 * Cnear * √Cnear * 2 ^ Nrow.deg * (Nrow.eval as * Ntr.eval as)) * μs * Ps ^ (3 / 2 : ℝ) →
            |c| * (kval * P_n) ≤ kval * (γstar * ((50 * Cnear * √Cnear * 2 ^ Nrow.deg * (Nrow.eval as * Ntr.eval as)) * μs * Ps ^ (3 / 2 : ℝ))) :=
          fun c ψ P_n kval hP_nn hk_n hc hψ => by
            rw [hc, abs_mul]
            calc |γ t| * |ψ| * (kval * P_n) = kval * (|γ t| * (|ψ| * P_n)) := by ring
              _ ≤ kval * (γstar * ((50 * Cnear * √Cnear * 2 ^ Nrow.deg * (Nrow.eval as * Ntr.eval as)) * μs * Ps ^ (3 / 2 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hγ_le hψ (mul_nonneg (abs_nonneg _) hP_nn) hγstar_nn) hk_n
        have hd0 := splitKernel_mem_pairFormDomain Ss hPhi_dom_s hst (diffF t, 0)
        have hd1 := splitKernel_mem_pairFormDomain Ss hPhi_dom_s hst (e1, 0)
        have hd2 := splitKernel_mem_pairFormDomain Ss hPhi_dom_s hst (e2, 0)
        have hd3 := splitKernel_mem_pairFormDomain Ss hPhi_dom_s hst (e3, 0)
        have hd4 := splitKernel_mem_pairFormDomain Ss hPhi_dom_s hst (e4, 0)
        rw [hsk_split]
        refine ⟨?_, ?_⟩
        · let y0 : AugSpace as := Ss.splitKernel (s - t) (diffF t, 0)
          let y1 : AugSpace as := (c1 : ℂ) • Ss.splitKernel (s - t) (e1, 0)
          let y2 : AugSpace as := (c2 : ℂ) • Ss.splitKernel (s - t) (e2, 0)
          let y3 : AugSpace as := (c3 : ℂ) • Ss.splitKernel (s - t) (e3, 0)
          let y4 : AugSpace as := (c4 : ℂ) • Ss.splitKernel (s - t) (e4, 0)
          have hdy1 : R10.pairFormDomain Ds.ha y1.1 := hd1.smul _
          have hdy2 : R10.pairFormDomain Ds.ha y2.1 := hd2.smul _
          have hdy3 : R10.pairFormDomain Ds.ha y3.1 := hd3.smul _
          have hdy4 : R10.pairFormDomain Ds.ha y4.1 := hd4.smul _
          have ha1 := augYNorm_add_le Ss C.M hPs_pos (x := y0 - y1 - y2 + y3) (y := y4) (((hd0.sub hdy1).sub hdy2).add hdy3) hdy4
          have ha2 := augYNorm_add_le Ss C.M hPs_pos (x := y0 - y1 - y2) (y := y3) ((hd0.sub hdy1).sub hdy2) hdy3
          have ha3 := augYNorm_sub_le Ss C.M hPs_pos (x := y0 - y1) (y := y2) (hd0.sub hdy1) hdy2
          have ha4 := augYNorm_sub_le Ss C.M hPs_pos (x := y0) (y := y1) hd0 hdy1
          have hs1 : Ss.augYNorm C.M y1 ≤ |c1| * (kY (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout (St.phiU .weak) (St.phiV .weak)) := by
            have h := augYNorm_smul_le Ss C.M hPs_pos (c1 : ℂ) (x := Ss.splitKernel (s - t) (e1, 0)) hd1
            rw [Complex.norm_real, Real.norm_eq_abs] at h
            exact h.trans (mul_le_mul_of_nonneg_left hm1.2.1 (abs_nonneg _))
          have hs2 : Ss.augYNorm C.M y2 ≤ |c2| * (kY (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout (St.phiU .amp) (St.phiV .amp)) := by
            have h := augYNorm_smul_le Ss C.M hPs_pos (c2 : ℂ) (x := Ss.splitKernel (s - t) (e2, 0)) hd2
            rw [Complex.norm_real, Real.norm_eq_abs] at h
            exact h.trans (mul_le_mul_of_nonneg_left hm2.2.1 (abs_nonneg _))
          have hs3 : Ss.augYNorm C.M y3 ≤ |c3| * (kY (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout (Ss.phiU .weak) (Ss.phiV .weak)) := by
            have h := augYNorm_smul_le Ss C.M hPs_pos (c3 : ℂ) (x := Ss.splitKernel (s - t) (e3, 0)) hd3
            rw [Complex.norm_real, Real.norm_eq_abs] at h
            exact h.trans (mul_le_mul_of_nonneg_left hm3.2.1 (abs_nonneg _))
          have hs4 : Ss.augYNorm C.M y4 ≤ |c4| * (kY (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout (Ss.phiU .amp) (Ss.phiV .amp)) := by
            have h := augYNorm_smul_le Ss C.M hPs_pos (c4 : ℂ) (x := Ss.splitKernel (s - t) (e4, 0)) hd4
            rw [Complex.norm_real, Real.norm_eq_abs] at h
            exact h.trans (mul_le_mul_of_nonneg_left hm4.2.1 (abs_nonneg _))
          have hb1 := hterm_b c1 _ _ (kY (s - t)) (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _) (hk_nn _).1 rfl hm1.1
          have hb2 := hterm_b c2 _ _ (kY (s - t)) (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _) (hk_nn _).1 rfl hm2.1
          have hb3 := hterm_b c3 _ _ (kY (s - t)) (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _) (hk_nn _).1 rfl hm3.1
          have hb4 := hterm_b c4 _ _ (kY (s - t)) (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _) (hk_nn _).1 rfl hm4.1
          dsimp only [Bproj]; linarith only [ha1, ha2, ha3, ha4, hs1, hs2, hs3, hs4, hb1, hb2, hb3, hb4, hF_bd.1]
        · have htri : ‖(Ss.splitKernel (s - t) (diffF t, 0) -
              (c1 : ℂ) • Ss.splitKernel (s - t) (e1, 0) -
              (c2 : ℂ) • Ss.splitKernel (s - t) (e2, 0) +
              (c3 : ℂ) • Ss.splitKernel (s - t) (e3, 0) +
              (c4 : ℂ) • Ss.splitKernel (s - t) (e4, 0)).1‖ ≤
              ‖(Ss.splitKernel (s - t) (diffF t, 0)).1‖ +
              |c1| * ‖(Ss.splitKernel (s - t) (e1, 0)).1‖ +
              |c2| * ‖(Ss.splitKernel (s - t) (e2, 0)).1‖ +
              |c3| * ‖(Ss.splitKernel (s - t) (e3, 0)).1‖ +
              |c4| * ‖(Ss.splitKernel (s - t) (e4, 0)).1‖ := by
            simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst]
            have t1 := norm_add_le ((Ss.splitKernel (s - t) (diffF t, 0)).1 - (c1 : ℂ) • (Ss.splitKernel (s - t) (e1, 0)).1 -
                (c2 : ℂ) • (Ss.splitKernel (s - t) (e2, 0)).1 + (c3 : ℂ) • (Ss.splitKernel (s - t) (e3, 0)).1)
              ((c4 : ℂ) • (Ss.splitKernel (s - t) (e4, 0)).1)
            have t2 := norm_add_le ((Ss.splitKernel (s - t) (diffF t, 0)).1 - (c1 : ℂ) • (Ss.splitKernel (s - t) (e1, 0)).1 -
                (c2 : ℂ) • (Ss.splitKernel (s - t) (e2, 0)).1) ((c3 : ℂ) • (Ss.splitKernel (s - t) (e3, 0)).1)
            have t3 := norm_sub_le ((Ss.splitKernel (s - t) (diffF t, 0)).1 - (c1 : ℂ) • (Ss.splitKernel (s - t) (e1, 0)).1)
              ((c2 : ℂ) • (Ss.splitKernel (s - t) (e2, 0)).1)
            have t4 := norm_sub_le (Ss.splitKernel (s - t) (diffF t, 0)).1 ((c1 : ℂ) • (Ss.splitKernel (s - t) (e1, 0)).1)
            simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs] at t1 t2 t3 t4
            linarith only [t1, t2, t3, t4]
          have hb1 := (mul_le_mul_of_nonneg_left hm1.2.2 (abs_nonneg c1)).trans
            (hterm_b c1 _ _ (kX (s - t)) (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _) (hk_nn _).2 rfl hm1.1)
          have hb2 := (mul_le_mul_of_nonneg_left hm2.2.2 (abs_nonneg c2)).trans
            (hterm_b c2 _ _ (kX (s - t)) (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _) (hk_nn _).2 rfl hm2.1)
          have hb3 := (mul_le_mul_of_nonneg_left hm3.2.2 (abs_nonneg c3)).trans
            (hterm_b c3 _ _ (kX (s - t)) (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _) (hk_nn _).2 rfl hm3.1)
          have hb4 := (mul_le_mul_of_nonneg_left hm4.2.2 (abs_nonneg c4)).trans
            (hterm_b c4 _ _ (kX (s - t)) (prepFnNorm_nonneg hPs_pos.le hcut_s_nn _ _) (hk_nn _).2 rfl hm4.1)
          dsimp only [Bproj]; linarith only [htri, hb1, hb2, hb3, hb4, hF_bd.2]
    -- Integrate the `kY (s - t)` and `kX (s - t)` envelopes over `t ∈ nearSet` via `τ = s - t`!
    have hk_int_shift : ∀ (r : ℕ),
        IntegrableOn (fun t : ℝ => |s - t| ^ r * kY (s - t)) nearSet ∧
        IntegrableOn (fun t : ℝ => |s - t| ^ r * kX (s - t)) nearSet ∧
        (∫ t in nearSet, |s - t| ^ r * kY (s - t)) ≤ (NqOp r).eval as / (Ps * as ^ r) ∧
        (∫ t in nearSet, |s - t| ^ r * kX (s - t)) ≤ (NqOp r).eval as / (√Ps * as ^ r) := fun r => by
      have hm := hk_moms r
      have hsub_le : ∀ (k : ℝ → ℝ), (∀ τ, 0 ≤ k τ) →
          Integrable (fun τ => |τ| ^ r * Real.exp (σ_op * as * |τ|) * k τ) →
          Integrable (fun τ => |τ| ^ r * k τ) ∧
          (∫ τ : ℝ, |τ| ^ r * k τ) ≤ ∫ τ : ℝ, |τ| ^ r * Real.exp (σ_op * as * |τ|) * k τ := fun k hk hki => by
        have hint : Integrable (fun τ => |τ| ^ r * k τ) := by
          refine hki.mono' ?_ (ae_of_all _ fun τ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg τ) r) (hk τ))]
            have h1 : 1 ≤ Real.exp (σ_op * as * |τ|) := Real.one_le_exp (by positivity)
            calc |τ| ^ r * k τ = |τ| ^ r * 1 * k τ := by ring
              _ ≤ |τ| ^ r * Real.exp (σ_op * as * |τ|) * k τ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg τ) r)) (hk τ))
          have hrew : (fun τ => |τ| ^ r * k τ) =
              fun τ => Real.exp (-(σ_op * as * |τ|)) * (|τ| ^ r * Real.exp (σ_op * as * |τ|) * k τ) := by
            funext τ
            rw [show Real.exp (-(σ_op * as * |τ|)) * (|τ| ^ r * Real.exp (σ_op * as * |τ|) * k τ) =
                |τ| ^ r * (Real.exp (-(σ_op * as * |τ|)) * Real.exp (σ_op * as * |τ|)) * k τ by ring,
              ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          rw [hrew]
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).aestronglyMeasurable.mul hki.aestronglyMeasurable
        exact ⟨hint, integral_mono hint hki fun τ => by
          have h1 : 1 ≤ Real.exp (σ_op * as * |τ|) := Real.one_le_exp (by positivity)
          calc |τ| ^ r * k τ = |τ| ^ r * 1 * k τ := by ring
            _ ≤ |τ| ^ r * Real.exp (σ_op * as * |τ|) * k τ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg τ) r)) (hk τ)⟩
      have hy := hsub_le kY (fun τ => (hk_nn τ).1) hm.1
      have hx := hsub_le kX (fun τ => (hk_nn τ).2) hm.2.1
      have hcompY : Integrable (fun t : ℝ => |s - t| ^ r * kY (s - t)) := by
        simpa only [Function.comp_def] using hy.1.comp_sub_left s
      have hcompX : Integrable (fun t : ℝ => |s - t| ^ r * kX (s - t)) := by
        simpa only [Function.comp_def] using hx.1.comp_sub_left s
      refine ⟨hcompY.integrableOn, hcompX.integrableOn, ?_, ?_⟩
      · calc (∫ t in nearSet, |s - t| ^ r * kY (s - t))
            ≤ ∫ t : ℝ, |s - t| ^ r * kY (s - t) :=
              setIntegral_le_integral hcompY (ae_of_all _ fun t => mul_nonneg (pow_nonneg (abs_nonneg _) r) (hk_nn _).1)
          _ = ∫ τ : ℝ, |τ| ^ r * kY τ := integral_sub_left_eq_self (fun τ => |τ| ^ r * kY τ) volume s
          _ ≤ (NqOp r).eval as / (Ps * as ^ r) := hy.2.trans hm.2.2.1
      · calc (∫ t in nearSet, |s - t| ^ r * kX (s - t))
            ≤ ∫ t : ℝ, |s - t| ^ r * kX (s - t) :=
              setIntegral_le_integral hcompX (ae_of_all _ fun t => mul_nonneg (pow_nonneg (abs_nonneg _) r) (hk_nn _).2)
          _ = ∫ τ : ℝ, |τ| ^ r * kX τ := integral_sub_left_eq_self (fun τ => |τ| ^ r * kX τ) volume s
          _ ≤ (NqOp r).eval as / (√Ps * as ^ r) := hx.2.trans hm.2.2.2
    have hsh0 := hk_int_shift 0
    have hsh1 := hk_int_shift 1
    -- `AEStronglyMeasurable` of all 6 integrands on `nearSet`!
    have hne_s_ae : ∀ᵐ t ∂(volume.restrict nearSet), s - t ≠ 0 := by
      rw [ae_iff]
      have hsub : {t : ℝ | ¬ (s - t ≠ 0)} ⊆ {s} := fun t h => by
        simp only [Set.mem_ofPred_eq, not_not] at h
        show t = s; linarith
      exact measure_mono_null hsub (by simp)
    have hskF_meas := aestronglyMeasurable_splitKernel_of Ss s hnear_meas hdiffF_meas
    have hskQF_meas := aestronglyMeasurable_splitKernel_of Ss s hnear_meas hdiffQF_meas
    have hckQF_meas := aestronglyMeasurable_causalKernel_of Ss s hnear_meas hdiffQF_meas
    have hdomF_ae : ∀ᵐ t ∂(volume.restrict nearSet), R10.pairFormDomain Ds.ha (Ss.splitKernel (s - t) (diffF t, 0)).1 := by
      filter_upwards [hne_s_ae] with t ht; exact splitKernel_mem_pairFormDomain Ss hPhi_dom_s ht _
    have hdomQF_ae : ∀ᵐ t ∂(volume.restrict nearSet), R10.pairFormDomain Ds.ha (Ss.splitKernel (s - t) (diffQF t, 0)).1 := by
      filter_upwards [hne_s_ae] with t ht; exact splitKernel_mem_pairFormDomain Ss hPhi_dom_s ht _
    have hdomcQF_ae : ∀ᵐ t ∂(volume.restrict nearSet), R10.pairFormDomain Ds.ha (Ss.causalKernel (s - t) (diffQF t, 0)).1 := by
      filter_upwards [hne_s_ae] with t ht
      by_cases hpos : 0 < s - t
      · simp only [FiveModeData.causalKernel, hpos, ↓reduceIte]
        have := splitKernel_mem_pairFormDomain Ss hPhi_dom_s ht (diffQF t, 0)
        unfold FiveModeData.splitKernel at this; simpa only [hpos, ↓reduceIte] using this
      · simp only [FiveModeData.causalKernel, hpos, ↓reduceIte]
        exact R10.pairFormDomain.of_ouDomain (Submodule.zero_mem _)
    have hFY_int : IntegrableOn (fun t => Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffF t, 0))) nearSet := by
      refine (hsh1.1.const_mul (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2)).mono'
        (aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C hPs_gt1 hc0_lt_Ps hskF_meas hdomF_ae) ?_
      filter_upwards [ae_restrict_mem hnear_meas] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (augYNorm_nonneg Ss C.M _)]
      exact (hdiffF_pt t ht).1.trans_eq (by rw [pow_one]; ring)
    have hFX_int : IntegrableOn (fun t => ‖(Ss.splitKernel (s - t) (diffF t, 0)).1‖) nearSet := by
      refine (hsh1.2.1.const_mul (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2)).mono'
        (continuous_fst.comp_aestronglyMeasurable hskF_meas).norm ?_
      filter_upwards [ae_restrict_mem hnear_meas] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (hdiffF_pt t ht).2.trans_eq (by rw [pow_one]; ring)
    have hQFY_int : IntegrableOn (fun t => Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0))) nearSet := by
      refine ((hsh1.1.const_mul (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2)).add
          (hsh0.1.const_mul (γstar * Bproj))).mono'
        (aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C hPs_gt1 hc0_lt_Ps hskQF_meas hdomQF_ae) ?_
      filter_upwards [ae_restrict_mem hnear_meas] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (augYNorm_nonneg Ss C.M _)]
      exact (hdiffQF_pt t ht).1.trans_eq (by simp only [Pi.add_apply, pow_one, pow_zero, one_mul]; ring)
    have hQFX_int : IntegrableOn (fun t => ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) nearSet := by
      refine ((hsh1.2.1.const_mul (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2)).add
          (hsh0.2.1.const_mul (γstar * Bproj))).mono'
        (continuous_fst.comp_aestronglyMeasurable hskQF_meas).norm ?_
      filter_upwards [ae_restrict_mem hnear_meas] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (hdiffQF_pt t ht).2.trans_eq (by simp only [Pi.add_apply, pow_one, pow_zero, one_mul]; ring)
    have hcQFY_int : IntegrableOn (fun t => Ss.augYNorm C.M (Ss.causalKernel (s - t) (diffQF t, 0))) nearSet := by
      refine hQFY_int.mono' (aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C hPs_gt1 hc0_lt_Ps hckQF_meas hdomcQF_ae) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (augYNorm_nonneg Ss C.M _)]
      exact (causalKernel_norm_le_splitKernel Ss C (s - t) _).1
    have hcQFX_int : IntegrableOn (fun t => ‖(Ss.causalKernel (s - t) (diffQF t, 0)).1‖) nearSet := by
      refine hQFX_int.mono' (continuous_fst.comp_aestronglyMeasurable hckQF_meas).norm ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (causalKernel_norm_le_splitKernel Ss C (s - t) _).2
    -- Final 6 integral bounds!
    have hNF_le : N_F.eval as ≤ N_part3.eval as := by
      dsimp only [N_part3]; rw [PosPoly.eval_add]; linarith only [N_Q.eval_nonneg has_pos.le]
    have hNQ_le : N_Q.eval as ≤ N_part3.eval as := by
      dsimp only [N_part3]; rw [PosPoly.eval_add]; linarith only [N_F.eval_nonneg has_pos.le]
    have hCnear_le_cN : Cnear ≤ cN := by
      have h1 : 1 ≤ √Cnear := by rw [Real.le_sqrt zero_le_one (by linarith only [hCnear_ge1])]; linarith only [hCnear_ge1]
      have h2 : Cnear ≤ 200 * Cnear * √Cnear := by nlinarith only [hCnear_ge1, h1]
      exact h2.trans (le_max_left _ _)
    have h200_le_cN : 200 * Cnear * √Cnear ≤ cN := le_max_left _ _
    have hFY_bd : (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffF t, 0))) ≤
        N_F.eval as * es * Ps * γstar := by
      have h1 : (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffF t, 0))) ≤
          ∫ t in nearSet, (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * (|s - t| ^ 1 * kY (s - t)) := by
        refine setIntegral_mono_on hFY_int (hsh1.1.const_mul _) hnear_meas fun t ht => ?_
        exact (hdiffF_pt t ht).1.trans_eq (by rw [pow_one]; ring)
      rw [integral_const_mul] at h1
      refine h1.trans ?_
      have hNdiff_nn := Ndiff.eval_nonneg has_pos.le
      have hNq1_nn := (NqOp 1).eval_nonneg has_pos.le
      calc (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * ∫ t in nearSet, |s - t| ^ 1 * kY (s - t)
          ≤ (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * ((NqOp 1).eval as / (Ps * as ^ 1)) :=
            mul_le_mul_of_nonneg_left hsh1.2.2.1 (by positivity)
        _ = (Cnear / as) * ((NqOp 1).eval as * Ndiff.eval as) * es * Ps * γstar := by
            rw [pow_one]; field_simp [hPs_pos.ne', has_pos.ne']
        _ ≤ cN * ((NqOp 1).eval as * Ndiff.eval as) * es * Ps * γstar := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((div_le_self (by linarith only [hCnear_ge1]) has_ge1).trans hCnear_le_cN)
                (mul_nonneg hNq1_nn hNdiff_nn)) hes_nn) hPs_pos.le) hγstar_nn
        _ = N_F.eval as * es * Ps * γstar := by
            dsimp only [N_F]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hFX_bd : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffF t, 0)).1‖) ≤
        N_F.eval as * es * Ps ^ (3 / 2 : ℝ) * γstar := by
      have h1 : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffF t, 0)).1‖) ≤
          ∫ t in nearSet, (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * (|s - t| ^ 1 * kX (s - t)) := by
        refine setIntegral_mono_on hFX_int (hsh1.2.1.const_mul _) hnear_meas fun t ht => ?_
        exact (hdiffF_pt t ht).2.trans_eq (by rw [pow_one]; ring)
      rw [integral_const_mul] at h1
      refine h1.trans ?_
      have hNdiff_nn := Ndiff.eval_nonneg has_pos.le
      have hNq1_nn := (NqOp 1).eval_nonneg has_pos.le
      have hsqP_pos : 0 < √Ps := Real.sqrt_pos.mpr hPs_pos
      have hP2_div : Ps ^ 2 / √Ps = Ps ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_eq hPs_pos.le, div_eq_iff hsqP_pos.ne']; nlinarith [Real.sq_sqrt hPs_pos.le]
      calc (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * ∫ t in nearSet, |s - t| ^ 1 * kX (s - t)
          ≤ (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * ((NqOp 1).eval as / (√Ps * as ^ 1)) :=
            mul_le_mul_of_nonneg_left hsh1.2.2.2 (by positivity)
        _ = (Cnear / as) * ((NqOp 1).eval as * Ndiff.eval as) * es * (Ps ^ 2 / √Ps) * γstar := by
            rw [pow_one]; field_simp [hsqP_pos.ne', has_pos.ne']
        _ = (Cnear / as) * ((NqOp 1).eval as * Ndiff.eval as) * es * Ps ^ (3 / 2 : ℝ) * γstar := by rw [hP2_div]
        _ ≤ cN * ((NqOp 1).eval as * Ndiff.eval as) * es * Ps ^ (3 / 2 : ℝ) * γstar := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((div_le_self (by linarith only [hCnear_ge1]) has_ge1).trans hCnear_le_cN)
                (mul_nonneg hNq1_nn hNdiff_nn)) hes_nn) (Real.rpow_nonneg hPs_pos.le _)) hγstar_nn
        _ = N_F.eval as * es * Ps ^ (3 / 2 : ℝ) * γstar := by
            dsimp only [N_F]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
    have hQFY_bd : (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0))) ≤
        N_part3.eval as * (es * Ps + μs * √Ps) * γstar := by
      have h1 : (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0))) ≤
          (∫ t in nearSet, (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * (|s - t| ^ 1 * kY (s - t))) +
          (∫ t in nearSet, (γstar * Bproj) * (|s - t| ^ 0 * kY (s - t))) := by
        rw [← integral_add (hsh1.1.const_mul _) (hsh0.1.const_mul _)]
        refine setIntegral_mono_on hQFY_int ((hsh1.1.const_mul _).add (hsh0.1.const_mul _)) hnear_meas fun t ht => ?_
        exact (hdiffQF_pt t ht).1.trans_eq (by simp only [pow_one, pow_zero, one_mul]; ring)
      rw [integral_const_mul, integral_const_mul] at h1
      have hNdiff_nn := Ndiff.eval_nonneg has_pos.le
      have hNq1_nn := (NqOp 1).eval_nonneg has_pos.le
      have hNq0_nn := (NqOp 0).eval_nonneg has_pos.le
      have hNrow_nn := Nrow.eval_nonneg has_pos.le
      have hNtr_nn := Ntr.eval_nonneg has_pos.le
      have hB_nn : 0 ≤ Bproj := by dsimp only [Bproj]; positivity
      have ht1 : (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * ∫ t in nearSet, |s - t| ^ 1 * kY (s - t) ≤
          N_F.eval as * (es * Ps) * γstar := by
        calc _ ≤ (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * ((NqOp 1).eval as / (Ps * as ^ 1)) :=
              mul_le_mul_of_nonneg_left hsh1.2.2.1 (by positivity)
          _ = (Cnear / as) * ((NqOp 1).eval as * Ndiff.eval as) * (es * Ps) * γstar := by
              rw [pow_one]; field_simp [hPs_pos.ne', has_pos.ne']
          _ ≤ N_F.eval as * (es * Ps) * γstar := by
              dsimp only [N_F]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                ((div_le_self (by linarith only [hCnear_ge1]) has_ge1).trans hCnear_le_cN) (mul_nonneg hNq1_nn hNdiff_nn))
                (mul_nonneg hes_nn hPs_pos.le)) hγstar_nn
      have ht2 : (γstar * Bproj) * ∫ t in nearSet, |s - t| ^ 0 * kY (s - t) ≤
          N_Q.eval as * (μs * √Ps) * γstar := by
        calc _ ≤ (γstar * Bproj) * ((NqOp 0).eval as / (Ps * as ^ 0)) :=
              mul_le_mul_of_nonneg_left hsh0.2.2.1 (mul_nonneg hγstar_nn hB_nn)
          _ = (200 * Cnear * √Cnear) * ((NqOp 0).eval as * (Nrow.eval as * Ntr.eval as) * 2 ^ Nrow.deg) * (μs * √Ps) * γstar := by
              dsimp only [Bproj]; rw [pow_zero, mul_one, rpow_three_halves_eq hPs_pos.le]
              field_simp [hPs_pos.ne']
          _ ≤ N_Q.eval as * (μs * √Ps) * γstar := by
              dsimp only [N_Q]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h200_le_cN
                (by positivity)) (mul_nonneg hμs_pos.le (Real.sqrt_nonneg Ps))) hγstar_nn
      have hcomb : N_F.eval as * (es * Ps) * γstar + N_Q.eval as * (μs * √Ps) * γstar ≤
          N_part3.eval as * (es * Ps + μs * √Ps) * γstar := by
        have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNF_le (mul_nonneg hes_nn hPs_pos.le)) hγstar_nn
        have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNQ_le (mul_nonneg hμs_pos.le (Real.sqrt_nonneg Ps))) hγstar_nn
        linarith only [a1, a2]
      exact h1.trans ((add_le_add ht1 ht2).trans hcomb)
    have hQFX_bd : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) ≤
        N_part3.eval as * (es * Ps ^ (3 / 2 : ℝ) + μs * Ps) * γstar := by
      have h1 : (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) ≤
          (∫ t in nearSet, (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * (|s - t| ^ 1 * kX (s - t))) +
          (∫ t in nearSet, (γstar * Bproj) * (|s - t| ^ 0 * kX (s - t))) := by
        rw [← integral_add (hsh1.2.1.const_mul _) (hsh0.2.1.const_mul _)]
        refine setIntegral_mono_on hQFX_int ((hsh1.2.1.const_mul _).add (hsh0.2.1.const_mul _)) hnear_meas fun t ht => ?_
        exact (hdiffQF_pt t ht).2.trans_eq (by simp only [pow_one, pow_zero, one_mul]; ring)
      rw [integral_const_mul, integral_const_mul] at h1
      have hNdiff_nn := Ndiff.eval_nonneg has_pos.le
      have hNq1_nn := (NqOp 1).eval_nonneg has_pos.le
      have hNq0_nn := (NqOp 0).eval_nonneg has_pos.le
      have hNrow_nn := Nrow.eval_nonneg has_pos.le
      have hNtr_nn := Ntr.eval_nonneg has_pos.le
      have hB_nn : 0 ≤ Bproj := by dsimp only [Bproj]; positivity
      have hsqP_pos : 0 < √Ps := Real.sqrt_pos.mpr hPs_pos
      have hP2_div : Ps ^ 2 / √Ps = Ps ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_eq hPs_pos.le, div_eq_iff hsqP_pos.ne']; nlinarith [Real.sq_sqrt hPs_pos.le]
      have ht1 : (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * ∫ t in nearSet, |s - t| ^ 1 * kX (s - t) ≤
          N_F.eval as * (es * Ps ^ (3 / 2 : ℝ)) * γstar := by
        calc _ ≤ (γstar * Ndiff.eval as * Cnear * es * Ps ^ 2) * ((NqOp 1).eval as / (√Ps * as ^ 1)) :=
              mul_le_mul_of_nonneg_left hsh1.2.2.2 (by positivity)
          _ = (Cnear / as) * ((NqOp 1).eval as * Ndiff.eval as) * (es * (Ps ^ 2 / √Ps)) * γstar := by
              rw [pow_one]; field_simp [hsqP_pos.ne', has_pos.ne']
          _ = (Cnear / as) * ((NqOp 1).eval as * Ndiff.eval as) * (es * Ps ^ (3 / 2 : ℝ)) * γstar := by rw [hP2_div]
          _ ≤ N_F.eval as * (es * Ps ^ (3 / 2 : ℝ)) * γstar := by
              dsimp only [N_F]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                ((div_le_self (by linarith only [hCnear_ge1]) has_ge1).trans hCnear_le_cN) (mul_nonneg hNq1_nn hNdiff_nn))
                (mul_nonneg hes_nn (Real.rpow_nonneg hPs_pos.le _))) hγstar_nn
      have ht2 : (γstar * Bproj) * ∫ t in nearSet, |s - t| ^ 0 * kX (s - t) ≤
          N_Q.eval as * (μs * Ps) * γstar := by
        calc _ ≤ (γstar * Bproj) * ((NqOp 0).eval as / (√Ps * as ^ 0)) :=
              mul_le_mul_of_nonneg_left hsh0.2.2.2 (mul_nonneg hγstar_nn hB_nn)
          _ = (200 * Cnear * √Cnear) * ((NqOp 0).eval as * (Nrow.eval as * Ntr.eval as) * 2 ^ Nrow.deg) * (μs * Ps) * γstar := by
              dsimp only [Bproj]; rw [pow_zero, mul_one, rpow_three_halves_eq hPs_pos.le]
              field_simp [hsqP_pos.ne']
          _ ≤ N_Q.eval as * (μs * Ps) * γstar := by
              dsimp only [N_Q]; simp only [PosPoly.eval_mul, PosPoly.eval_const]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h200_le_cN
                (by positivity)) (mul_nonneg hμs_pos.le hPs_pos.le)) hγstar_nn
      have hcomb : N_F.eval as * (es * Ps ^ (3 / 2 : ℝ)) * γstar + N_Q.eval as * (μs * Ps) * γstar ≤
          N_part3.eval as * (es * Ps ^ (3 / 2 : ℝ) + μs * Ps) * γstar := by
        have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNF_le (mul_nonneg hes_nn (Real.rpow_nonneg hPs_pos.le (3 / 2 : ℝ)))) hγstar_nn
        have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNQ_le (mul_nonneg hμs_pos.le hPs_pos.le)) hγstar_nn
        linarith only [a1, a2]
      exact h1.trans ((add_le_add ht1 ht2).trans hcomb)
    exact ⟨hFY_int, hFX_int, hQFY_int, hQFX_int, hcQFY_int, hcQFX_int,
      hFY_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNF_le hes_nn) hPs_pos.le) hγstar_nn),
      hFX_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNF_le hes_nn) (Real.rpow_nonneg hPs_pos.le _)) hγstar_nn),
      hQFY_bd, hQFX_bd,
      (setIntegral_mono_on hcQFY_int hQFY_int hnear_meas fun t _ => (causalKernel_norm_le_splitKernel Ss C (s - t) _).1).trans hQFY_bd,
      (setIntegral_mono_on hcQFX_int hQFX_int hnear_meas fun t _ => (causalKernel_norm_le_splitKernel Ss C (s - t) _).2).trans hQFX_bd⟩

end ThermoBlowup.Dyn.VIIA
