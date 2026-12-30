/-
# Task F, part 7: the form domain of a Robin problem on a half-line (Theorem
`nativesectorv4:green`, functional setting)

For a left end point `L` and a measurable confining weight `W₀ ≥ κ₀ > 0` on `(L, ∞)` the form
domain is realized as a closed subspace `V` of the Hilbert space
`H = L²((L, ∞), dt) × L²((L, ∞), W₀dt) × ℂ`: a triple `(w, U, c)` (derivative, function,
boundary value) lies in `V` iff `∫_L^t U = (t - L)c + ∫_L^t (t - r)w(r)dr` for all `t ≥ L`
(`constraint`); then `U(t) = c + ∫_L^t w` for a.e. `t > L` (`fn_ae_rep`), so `V` consists of the
absolutely continuous `u` with `u' ∈ L²`, `√W₀u ∈ L²`, and `‖v‖² = ‖u'‖² + ∫W₀|u|² + |u(L)|²`.

* `rep v t = c + ∫_L^t w`, the continuous representative; `evL t` (`v ↦ v(t)`) is a continuous
  linear functional on `V` with `|v(t)| ≤ |v(L)| + √(t - L)‖v'‖` (`norm_rep_le`) and
  `|v(t) - v(s)| ≤ √|t - s|‖v'‖` (`norm_rep_sub_le`).
* `cmulOp`: multiplication by a bounded measurable complex function on `L²`.

Namespace `ThermoBlowup.SectorGreen`.
-/
import ThermoBlowup.AgmonFrameK

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

/-! ### Multiplication by a bounded complex function -/

section CMul

variable {μ : Measure ℝ}

lemma cmul_memLp (m : ℝ → ℂ) (hm : Measurable m) {K : ℝ} (hK : ∀ x, ‖m x‖ ≤ K)
    (u : Lp ℂ 2 μ) : MemLp (fun x => m x * u x) 2 μ :=
  MemLp.of_le_mul (Lp.memLp u) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

/-- **Multiplication by a bounded measurable complex function** `m`, `‖M_m‖ ≤ K`. -/
noncomputable def cmulOp (m : ℝ → ℂ) (hm : Measurable m) {K : ℝ}
    (hK : ∀ x, ‖m x‖ ≤ K) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u => (cmul_memLp m hm hK u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(cmul_memLp m hm hK (u + v)).coeFn_toLp,
          (cmul_memLp m hm hK u).coeFn_toLp, (cmul_memLp m hm hK v).coeFn_toLp,
          Lp.coeFn_add ((cmul_memLp m hm hK u).toLp _) ((cmul_memLp m hm hK v).toLp _),
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(cmul_memLp m hm hK (c • u)).coeFn_toLp,
          (cmul_memLp m hm hK u).coeFn_toLp,
          Lp.coeFn_smul c ((cmul_memLp m hm hK u).toLp _), Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    K (fun u => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(cmul_memLp m hm hK u).coeFn_toLp] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

lemma cmulOp_ae (m : ℝ → ℂ) (hm : Measurable m) {K : ℝ} (hK : ∀ x, ‖m x‖ ≤ K)
    (u : Lp ℂ 2 μ) :
    ((cmulOp (μ := μ) m hm hK u : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun x => m x * u x :=
  (cmul_memLp m hm hK u).coeFn_toLp

end CMul

/-! ### The data of the form domain -/

/-- A left end point `L` and a measurable confining weight `W₀ ≥ κ₀ > 0`. -/
structure Robin where
  L : ℝ
  W₀ : ℝ → ℝ
  meas : Measurable W₀
  κ₀ : ℝ
  pos : 0 < κ₀
  low : ∀ t, κ₀ ≤ W₀ t

namespace Robin

variable (S : Robin)

/-- Lebesgue measure on `(L, ∞)`. -/
noncomputable def μ₁ : Measure ℝ := volume.restrict (Ioi S.L)

/-- `W₀ dt` on `(L, ∞)`. -/
noncomputable def μ₂ : Measure ℝ := S.μ₁.withDensity fun t => ENNReal.ofReal (S.W₀ t)

/-- **The ambient Hilbert space** `L²(dt) × L²(W₀dt) × ℂ` on `(L, ∞)`. -/
abbrev H := WithLp 2 (Lp ℂ 2 S.μ₁ × WithLp 2 (Lp ℂ 2 S.μ₂ × ℂ))

variable {S}

lemma W₀_pos (t : ℝ) : 0 < S.W₀ t := S.pos.trans_le (S.low t)

lemma measurable_density : Measurable fun t => ENNReal.ofReal (S.W₀ t) :=
  S.meas.ennreal_ofReal

lemma μ₂_ac : S.μ₂ ≪ S.μ₁ := withDensity_absolutelyContinuous _ _

lemma μ₁_ac : S.μ₁ ≪ S.μ₂ :=
  withDensity_absolutelyContinuous' measurable_density.aemeasurable
    (ae_of_all _ fun t => (ENNReal.ofReal_pos.mpr (W₀_pos t)).ne')

/-- Integrals against `W₀ dt`. -/
lemma integral_μ₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ t, g t ∂S.μ₂ = ∫ t, S.W₀ t • g t ∂S.μ₁ := by
  unfold μ₂
  rw [integral_withDensity_eq_integral_toReal_smul measurable_density
    (ae_of_all _ fun t => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ENNReal.toReal_ofReal (W₀_pos t).le]

/-- Integrability against `W₀ dt`. -/
lemma integrable_μ₂_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    Integrable g S.μ₂ ↔ Integrable (fun t => S.W₀ t • g t) S.μ₁ := by
  unfold μ₂
  rw [integrable_withDensity_iff_integrable_smul' measurable_density
    (ae_of_all _ fun t => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun t => ?_)
  simp only [ENNReal.toReal_ofReal (W₀_pos t).le]

/-- The derivative component. -/
def dw (v : S.H) : Lp ℂ 2 S.μ₁ := v.fst

/-- The function component. -/
def fn (v : S.H) : Lp ℂ 2 S.μ₂ := v.snd.fst

/-- The boundary value component. -/
def bv (v : S.H) : ℂ := v.snd.snd

variable (S) in
/-- The derivative component as a continuous linear map. -/
noncomputable def dwL : S.H →L[ℂ] Lp ℂ 2 S.μ₁ := WithLp.fstL 2 ℂ _ _

variable (S) in
noncomputable def fnL : S.H →L[ℂ] Lp ℂ 2 S.μ₂ :=
  (WithLp.fstL 2 ℂ _ _).comp (WithLp.sndL 2 ℂ _ _)

variable (S) in
noncomputable def bvL : S.H →L[ℂ] ℂ := (WithLp.sndL 2 ℂ _ _).comp (WithLp.sndL 2 ℂ _ _)

@[simp] lemma dwL_apply (v : S.H) : S.dwL v = dw v := rfl
@[simp] lemma fnL_apply (v : S.H) : S.fnL v = fn v := rfl
@[simp] lemma bvL_apply (v : S.H) : S.bvL v = bv v := rfl

lemma dw_add (u v : S.H) : dw (u + v) = dw u + dw v := map_add S.dwL u v
lemma fn_add (u v : S.H) : fn (u + v) = fn u + fn v := map_add S.fnL u v
lemma bv_add (u v : S.H) : bv (u + v) = bv u + bv v := map_add S.bvL u v
lemma dw_smul (c : ℂ) (v : S.H) : dw (c • v) = c • dw v := map_smul S.dwL c v
lemma fn_smul (c : ℂ) (v : S.H) : fn (c • v) = c • fn v := map_smul S.fnL c v
lemma bv_smul (c : ℂ) (v : S.H) : bv (c • v) = c * bv v := map_smul S.bvL c v

/-- The inner product of `H`. -/
lemma inner_H (u v : S.H) :
    inner ℂ u v = inner ℂ (dw u) (dw v) + inner ℂ (fn u) (fn v) + conj (bv u) * bv v := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, RCLike.inner_apply', add_assoc]
  rfl

/-- The norm of `H`: `‖v‖² = ‖w‖² + ‖U‖² + |c|²`. -/
lemma norm_H_sq (v : S.H) : ‖v‖ ^ 2 = ‖dw v‖ ^ 2 + ‖fn v‖ ^ 2 + ‖bv v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_assoc]
  rfl

/-- The constructor. -/
def trip (w : Lp ℂ 2 S.μ₁) (U : Lp ℂ 2 S.μ₂) (c : ℂ) : S.H :=
  WithLp.toLp 2 (w, WithLp.toLp 2 (U, c))

@[simp] lemma dw_mk (w : Lp ℂ 2 S.μ₁) (U : Lp ℂ 2 S.μ₂) (c : ℂ) : dw (trip w U c) = w := rfl
@[simp] lemma fn_mk (w : Lp ℂ 2 S.μ₁) (U : Lp ℂ 2 S.μ₂) (c : ℂ) : fn (trip w U c) = U := rfl
@[simp] lemma bv_mk (w : Lp ℂ 2 S.μ₁) (U : Lp ℂ 2 S.μ₂) (c : ℂ) : bv (trip w U c) = c := rfl

/-! ### Local integrability -/

lemma μ₁_restrict_Ioc {t : ℝ} : S.μ₁.restrict (Ioc S.L t) = volume.restrict (Ioc S.L t) := by
  rw [μ₁, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact Set.inter_eq_left.mpr fun r hr => hr.1

lemma μ₁_Ioc_ne_top (t : ℝ) : S.μ₁ (Ioc S.L t) ≠ ∞ := by
  rw [μ₁, Measure.restrict_apply measurableSet_Ioc]
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono inter_subset_left)

/-- Elements of `L²(dt)` are integrable on bounded intervals. -/
lemma integrableOn_dw (w : Lp ℂ 2 S.μ₁) (t : ℝ) : IntegrableOn (w : ℝ → ℂ) (Ioc S.L t) := by
  have h1 : MemLp (w : ℝ → ℂ) 2 (S.μ₁.restrict (Ioc S.L t)) := (Lp.memLp w).restrict _
  have hfin : IsFiniteMeasure (S.μ₁.restrict (Ioc S.L t)) :=
    isFiniteMeasure_restrict.mpr (μ₁_Ioc_ne_top t)
  have := h1.integrable one_le_two
  rwa [μ₁_restrict_Ioc] at this

/-- Elements of `L²(W₀dt)` lie in `L²(dt)` on `(L, ∞)`: `∫|U|² ≤ ‖U‖²/κ₀`. -/
lemma integrable_fn_sq (U : Lp ℂ 2 S.μ₂) :
    Integrable (fun t => ‖(U : ℝ → ℂ) t‖ ^ 2) S.μ₁ ∧
      ∫ t, ‖(U : ℝ → ℂ) t‖ ^ 2 ∂S.μ₁ ≤ ‖U‖ ^ 2 / S.κ₀ := by
  have hsq : Integrable (fun t => ‖(U : ℝ → ℂ) t‖ ^ 2) S.μ₂ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hW : Integrable (fun t => S.W₀ t * ‖(U : ℝ → ℂ) t‖ ^ 2) S.μ₁ := by
    unfold μ₂ at hsq
    rw [integrable_withDensity_iff measurable_density
      (ae_of_all _ fun t => ENNReal.ofReal_lt_top)] at hsq
    refine hsq.congr (ae_of_all _ fun t => ?_)
    simp only [ENNReal.toReal_ofReal (W₀_pos t).le]
    exact mul_comm _ _
  have hmeas : AEStronglyMeasurable (fun t => ‖(U : ℝ → ℂ) t‖ ^ 2) S.μ₁ :=
    ((Lp.aestronglyMeasurable U).mono_ac μ₁_ac).norm.pow 2
  have hle : ∀ t, ‖(U : ℝ → ℂ) t‖ ^ 2 ≤ S.κ₀⁻¹ * (S.W₀ t * ‖(U : ℝ → ℂ) t‖ ^ 2) := by
    intro t
    rw [← mul_assoc, ← div_eq_inv_mul]
    have h1 : 1 ≤ S.W₀ t / S.κ₀ := by rw [le_div_iff₀ S.pos]; linarith [S.low t]
    nlinarith [sq_nonneg ‖(U : ℝ → ℂ) t‖]
  have hint : Integrable (fun t => ‖(U : ℝ → ℂ) t‖ ^ 2) S.μ₁ :=
    (hW.const_mul S.κ₀⁻¹).mono' hmeas (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle t)
  refine ⟨hint, ?_⟩
  have hnorm : ‖U‖ ^ 2 = ∫ t, S.W₀ t * ‖(U : ℝ → ℂ) t‖ ^ 2 ∂S.μ₁ := by
    rw [norm_sq_eq_integral, integral_μ₂]; rfl
  rw [hnorm, div_eq_inv_mul, ← integral_const_mul]
  exact integral_mono hint (hW.const_mul _) hle

lemma integrableOn_fn (U : Lp ℂ 2 S.μ₂) (t : ℝ) : IntegrableOn (U : ℝ → ℂ) (Ioc S.L t) := by
  have hm : MemLp (U : ℝ → ℂ) 2 S.μ₁ :=
    (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable U).mono_ac μ₁_ac)).mpr
      (integrable_fn_sq U).1
  have hfin : IsFiniteMeasure (S.μ₁.restrict (Ioc S.L t)) :=
    isFiniteMeasure_restrict.mpr (μ₁_Ioc_ne_top t)
  have := (hm.restrict (Ioc S.L t)).integrable one_le_two
  rwa [μ₁_restrict_Ioc] at this

/-! ### The constraint -/

/-- `𝟙_{(L,t]}` in `L²(dt)`: `⟨e₃, w⟩ = ∫_L^t w`. -/
noncomputable def e₃ (t : ℝ) : Lp ℂ 2 S.μ₁ :=
  indicatorConstLp 2 measurableSet_Ioc (μ₁_Ioc_ne_top t) (1 : ℂ)

lemma inner_e₃ {t : ℝ} (ht : S.L ≤ t) (w : Lp ℂ 2 S.μ₁) :
    inner ℂ (e₃ t) w = ∫ r in S.L..t, (w : ℝ → ℂ) r := by
  rw [e₃, L2.inner_indicatorConstLp_one, μ₁_restrict_Ioc, intervalIntegral.integral_of_le ht]

lemma memLp_e₁ (t : ℝ) :
    MemLp ((Ioc S.L t).indicator fun r => ((t - r : ℝ) : ℂ)) 2 S.μ₁ := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  have hfin : IsFiniteMeasure (S.μ₁.restrict (Ioc S.L t)) :=
    isFiniteMeasure_restrict.mpr (μ₁_Ioc_ne_top t)
  refine MemLp.of_bound (by fun_prop) (|t - S.L|)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => ?_))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2]),
    abs_of_nonneg (by linarith [hr.1, hr.2])]
  linarith [hr.1]

/-- `𝟙_{(L,t]}(r)(t - r)` in `L²(dt)`: `⟨e₁, w⟩ = ∫_L^t (t - r)w(r)dr`. -/
noncomputable def e₁ (t : ℝ) : Lp ℂ 2 S.μ₁ := (memLp_e₁ t).toLp _

lemma inner_e₁ {t : ℝ} (ht : S.L ≤ t) (w : Lp ℂ 2 S.μ₁) :
    inner ℂ (e₁ t) w = ∫ r in S.L..t, ((t - r : ℝ) : ℂ) * (w : ℝ → ℂ) r := by
  rw [L2.inner_def, intervalIntegral.integral_of_le ht, ← μ₁_restrict_Ioc,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_e₁ (S := S) t).coeFn_toLp] with r hr
  rw [e₁, hr, RCLike.inner_apply']
  by_cases h : r ∈ Ioc S.L t
  · rw [indicator_of_mem h, indicator_of_mem h, Complex.conj_ofReal]
  · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero, zero_mul]

lemma memLp_e₂ (t : ℝ) :
    MemLp ((Ioc S.L t).indicator fun r => (((S.W₀ r)⁻¹ : ℝ) : ℂ)) 2 S.μ₂ := by
  have hm : AEStronglyMeasurable ((Ioc S.L t).indicator fun r => (((S.W₀ r)⁻¹ : ℝ) : ℂ)) S.μ₂ :=
    ((Complex.measurable_ofReal.comp S.meas.inv).indicator measurableSet_Ioc).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  unfold μ₂
  rw [integrable_withDensity_iff measurable_density (ae_of_all _ fun t => ENNReal.ofReal_lt_top)]
  have hfin : IsFiniteMeasure (S.μ₁.restrict (Ioc S.L t)) :=
    isFiniteMeasure_restrict.mpr (μ₁_Ioc_ne_top t)
  have hb : ∀ r, ‖(Ioc S.L t).indicator (fun r => (((S.W₀ r)⁻¹ : ℝ) : ℂ)) r‖ ^ 2 *
      (ENNReal.ofReal (S.W₀ r)).toReal = (Ioc S.L t).indicator (fun r => (S.W₀ r)⁻¹) r := by
    intro r
    by_cases h : r ∈ Ioc S.L t
    · rw [indicator_of_mem h, indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (W₀_pos r)), ENNReal.toReal_ofReal (W₀_pos r).le]
      field_simp
    · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]; ring
  simp_rw [hb]
  rw [integrable_indicator_iff measurableSet_Ioc]
  refine Integrable.of_bound (S.meas.inv.aestronglyMeasurable) (S.κ₀⁻¹)
    (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (W₀_pos r))]
  exact inv_anti₀ S.pos (S.low r)

/-- `𝟙_{(L,t]}/W₀` in `L²(W₀dt)`: `⟨e₂, U⟩ = ∫_L^t U`. -/
noncomputable def e₂ (t : ℝ) : Lp ℂ 2 S.μ₂ := (memLp_e₂ t).toLp _

lemma inner_e₂ {t : ℝ} (ht : S.L ≤ t) (U : Lp ℂ 2 S.μ₂) :
    inner ℂ (e₂ t) U = ∫ r in S.L..t, (U : ℝ → ℂ) r := by
  rw [L2.inner_def, intervalIntegral.integral_of_le ht, ← μ₁_restrict_Ioc,
    ← integral_indicator measurableSet_Ioc]
  have h1 : ∫ r, inner ℂ ((e₂ t : Lp ℂ 2 S.μ₂) r) ((U : ℝ → ℂ) r) ∂S.μ₂ =
      ∫ r, (Ioc S.L t).indicator (fun r => (((S.W₀ r)⁻¹ : ℝ) : ℂ) * (U : ℝ → ℂ) r) r ∂S.μ₂ := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_e₂ (S := S) t).coeFn_toLp] with r hr
    rw [e₂, hr, RCLike.inner_apply']
    by_cases h : r ∈ Ioc S.L t
    · rw [indicator_of_mem h, indicator_of_mem h, Complex.conj_ofReal]
    · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero, zero_mul]
  rw [h1, integral_μ₂]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  show S.W₀ r • (Ioc S.L t).indicator (fun r => (((S.W₀ r)⁻¹ : ℝ) : ℂ) * (U : ℝ → ℂ) r) r =
    (Ioc S.L t).indicator (fun r => (U : ℝ → ℂ) r) r
  by_cases h : r ∈ Ioc S.L t
  · rw [indicator_of_mem h, indicator_of_mem h, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (W₀_pos r).ne', Complex.ofReal_one, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]

variable (S) in
/-- **The constraint functional**
`ℓ_t(w, U, c) = ∫_L^t U - (t - L)c - ∫_L^t (t - r)w(r)dr`. -/
noncomputable def ell (t : ℝ) : S.H →L[ℂ] ℂ :=
  (innerSL ℂ (e₂ t)).comp S.fnL - ((t - S.L : ℝ) : ℂ) • S.bvL - (innerSL ℂ (e₁ t)).comp S.dwL

lemma ell_apply {t : ℝ} (ht : S.L ≤ t) (v : S.H) :
    S.ell t v = (∫ r in S.L..t, (fn v : ℝ → ℂ) r) - ((t - S.L : ℝ) : ℂ) * bv v -
      ∫ r in S.L..t, ((t - r : ℝ) : ℂ) * (dw v : ℝ → ℂ) r := by
  simp only [ell, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, fnL_apply, bvL_apply, dwL_apply,
    smul_eq_mul]
  rw [inner_e₂ ht, inner_e₁ ht]

variable (S) in
/-- **The form domain** `V = {v ∈ H : ℓ_t v = 0 for all t ≥ L}`. -/
def V : Submodule ℂ S.H where
  carrier := {v | ∀ t, S.L ≤ t → S.ell t v = 0}
  add_mem' := fun {u v} hu hv t ht => by rw [map_add, hu t ht, hv t ht, add_zero]
  zero_mem' := fun t _ => map_zero _
  smul_mem' := fun c v hv t ht => by rw [map_smul, hv t ht, smul_zero]

lemma isClosed_V : IsClosed (S.V : Set S.H) := by
  have : (S.V : Set S.H) = ⋂ t ∈ Ici S.L, {v | S.ell t v = 0} := by
    ext v; simp [V]
  rw [this]
  exact isClosed_biInter fun t _ => isClosed_eq (S.ell t).continuous continuous_const

instance : CompleteSpace S.V := isClosed_V.completeSpace_coe

/-! ### The continuous representative -/

/-- **The continuous representative** `v(t) = c + ∫_L^t w`. -/
noncomputable def rep (v : S.H) (t : ℝ) : ℂ := bv v + ∫ r in S.L..t, (dw v : ℝ → ℂ) r

lemma intervalIntegrable_dw (w : Lp ℂ 2 S.μ₁) {s t : ℝ} (hs : S.L ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (w : ℝ → ℂ) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  exact (integrableOn_dw w t).mono_set (Ioc_subset_Ioc_left hs)

lemma intervalIntegrable_fn (U : Lp ℂ 2 S.μ₂) {s t : ℝ} (hs : S.L ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (U : ℝ → ℂ) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  exact (integrableOn_fn U t).mono_set (Ioc_subset_Ioc_left hs)

lemma rep_L (v : S.H) : rep v S.L = bv v := by simp [rep]

lemma rep_sub {v : S.H} {s t : ℝ} (hs : S.L ≤ s) (hst : s ≤ t) :
    rep v t - rep v s = ∫ r in s..t, (dw v : ℝ → ℂ) r := by
  simp only [rep, add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_dw (dw v) le_rfl (hs.trans hst)) (intervalIntegrable_dw (dw v) le_rfl hs)

lemma continuousOn_rep (v : S.H) : ContinuousOn (rep v) (Ici S.L) := by
  intro t ht
  have hT : ∀ T, S.L ≤ T → ContinuousOn (fun t => ∫ r in S.L..t, (dw v : ℝ → ℂ) r) (Icc S.L T) :=
    fun T hT => intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_dw (dw v)
      le_rfl hT) (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT) |>.mono (by
        rw [uIcc_of_le hT])
  have h1 := hT (t + 1) (by have : S.L ≤ t := ht; linarith)
  have h2 : ContinuousWithinAt (fun t => ∫ r in S.L..t, (dw v : ℝ → ℂ) r) (Icc S.L (t + 1)) t :=
    h1 t ⟨ht, by linarith⟩
  have hnhds : Icc S.L (t + 1) ∈ 𝓝[Ici S.L] t := by
    refine mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun r hr => ⟨hr.2, hr.1.le⟩⟩
  exact (continuousWithinAt_const.add (h2.mono_of_mem_nhdsWithin hnhds))

/-- **Elements of `V` are absolutely continuous**: `U = c + ∫_L^· w` a.e. on `(L, ∞)`. -/
theorem fn_ae_rep {v : S.H} (hv : v ∈ S.V) : (fn v : ℝ → ℂ) =ᵐ[S.μ₁] rep v := by
  set U : ℝ → ℂ := (fn v : ℝ → ℂ) with hU
  set w : ℝ → ℂ := (dw v : ℝ → ℂ) with hw
  set c := bv v with hc
  have hwI : ∀ t, S.L ≤ t → IntervalIntegrable w volume S.L t := fun t ht =>
    intervalIntegrable_dw (dw v) le_rfl ht
  have hUI : ∀ t, S.L ≤ t → IntervalIntegrable U volume S.L t := fun t ht =>
    intervalIntegrable_fn (fn v) le_rfl ht
  have hrwI : ∀ t, S.L ≤ t → IntervalIntegrable (fun r => (r : ℂ) * w r) volume S.L t := by
    intro t ht
    have := (hwI t ht).continuousOn_mul (g := fun r : ℝ => (r : ℂ))
      continuous_ofReal.continuousOn
    exact this
  -- the constraint in split form
  have hI : ∀ t, S.L ≤ t → ∫ r in S.L..t, U r =
      ((t - S.L : ℝ) : ℂ) * c + ((t : ℂ) * ∫ r in S.L..t, w r) - ∫ r in S.L..t, (r : ℂ) * w r := by
    intro t ht
    have h0 := hv t ht
    rw [ell_apply ht, sub_sub, sub_eq_zero] at h0
    rw [h0]
    have e : ∫ r in S.L..t, ((t - r : ℝ) : ℂ) * w r =
        ((t : ℂ) * ∫ r in S.L..t, w r) - ∫ r in S.L..t, (r : ℂ) * w r := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((hwI t ht).const_mul _) (hrwI t ht)]
      refine intervalIntegral.integral_congr fun r _ => ?_
      push_cast; ring
    rw [e]; ring
  -- Lebesgue differentiation on `[L, L + n + 1]`
  have hn : ∀ n : ℕ, ∀ᵐ x, x ∈ Ioo S.L (S.L + n + 1) → U x = rep v x := by
    intro n
    have hT : S.L ≤ S.L + n + 1 := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral (hUI _ hT),
      IntervalIntegrable.ae_hasDerivAt_integral (hwI _ hT),
      IntervalIntegrable.ae_hasDerivAt_integral (hrwI _ hT)] with x h1 h2 h3 hx
    have hxI : x ∈ uIcc S.L (S.L + n + 1) := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hx
    have hLI : S.L ∈ uIcc S.L (S.L + n + 1) := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
    have D1 := h1 hxI S.L hLI
    have D2 := h2 hxI S.L hLI
    have D3 := h3 hxI S.L hLI
    have DΨ : HasDerivAt (fun t => ((t - S.L : ℝ) : ℂ) * c + ((t : ℂ) * ∫ r in S.L..t, w r) -
        ∫ r in S.L..t, (r : ℂ) * w r) (c + (∫ r in S.L..x, w r)) x := by
      have e1 : HasDerivAt (fun t : ℝ => ((t - S.L : ℝ) : ℂ)) 1 x := by
        have := ((hasDerivAt_id x).sub_const S.L).ofReal_comp
        simpa using this
      have e2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      have := ((e1.mul_const c).add (e2.mul D2)).sub D3
      refine this.congr_deriv ?_
      ring
    have heq : (fun t => ∫ r in S.L..t, U r) =ᶠ[𝓝 x] fun t => ((t - S.L : ℝ) : ℂ) * c +
        ((t : ℂ) * ∫ r in S.L..t, w r) - ∫ r in S.L..t, (r : ℂ) * w r := by
      filter_upwards [Ioi_mem_nhds hx.1] with t ht using hI t (le_of_lt ht)
    have := D1.unique (DΨ.congr_of_eventuallyEq heq)
    rw [this]
    rfl
  have hall : ∀ᵐ x, ∀ n : ℕ, x ∈ Ioo S.L (S.L + n + 1) → U x = rep v x := ae_all_iff.mpr hn
  rw [Filter.EventuallyEq, μ₁, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hall] with x hx hxL
  obtain ⟨n, hn⟩ := exists_nat_gt (x - S.L)
  exact hx n ⟨hxL, by linarith⟩

/-! ### Point evaluations -/

lemma μ₁_Ioc_ne_top' {s t : ℝ} : S.μ₁ (Ioc s t) ≠ ∞ := by
  rw [μ₁, Measure.restrict_apply measurableSet_Ioc]
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono inter_subset_left)

/-- `𝟙_{(s,t]}` in `L²(dt)` (`L ≤ s`). -/
noncomputable def eI (s t : ℝ) : Lp ℂ 2 S.μ₁ :=
  indicatorConstLp 2 (measurableSet_Ioc (a := s) (b := t)) (μ₁_Ioc_ne_top' (s := s) (t := t))
    (1 : ℂ)

lemma μ₁_restrict_Ioc' {s t : ℝ} (hs : S.L ≤ s) :
    S.μ₁.restrict (Ioc s t) = volume.restrict (Ioc s t) := by
  rw [μ₁, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact Set.inter_eq_left.mpr fun r hr => lt_of_le_of_lt hs hr.1

lemma inner_eI {s t : ℝ} (hs : S.L ≤ s) (hst : s ≤ t) (w : Lp ℂ 2 S.μ₁) :
    inner ℂ (eI s t) w = ∫ r in s..t, (w : ℝ → ℂ) r := by
  rw [eI, L2.inner_indicatorConstLp_one, intervalIntegral.integral_of_le hst,
    μ₁_restrict_Ioc' hs]

lemma norm_eI {s t : ℝ} (hs : S.L ≤ s) (hst : s ≤ t) : ‖(eI s t : Lp ℂ 2 S.μ₁)‖ = √(t - s) := by
  rw [eI, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, μ₁,
    measureReal_restrict_apply measurableSet_Ioc]
  have e : Ioc s t ∩ Ioi S.L = Ioc s t := Set.inter_eq_left.mpr fun r hr => lt_of_le_of_lt hs hr.1
  rw [e, Real.volume_real_Ioc_of_le hst, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

/-- **The Sobolev modulus**: `|v(t) - v(s)| ≤ √(t - s)‖v'‖`. -/
lemma norm_rep_sub_le (v : S.H) {s t : ℝ} (hs : S.L ≤ s) (hst : s ≤ t) :
    ‖rep v t - rep v s‖ ≤ √(t - s) * ‖dw v‖ := by
  rw [rep_sub hs hst, ← inner_eI hs hst, ← norm_eI hs hst]
  exact norm_inner_le_norm _ _

/-- `|v(t)| ≤ |v(L)| + √(t - L)‖v'‖`. -/
lemma norm_rep_le (v : S.H) {t : ℝ} (ht : S.L ≤ t) :
    ‖rep v t‖ ≤ ‖bv v‖ + √(t - S.L) * ‖dw v‖ := by
  have h := norm_rep_sub_le v le_rfl ht
  rw [rep_L] at h
  calc ‖rep v t‖ = ‖bv v + (rep v t - bv v)‖ := by ring_nf
    _ ≤ ‖bv v‖ + ‖rep v t - bv v‖ := norm_add_le _ _
    _ ≤ ‖bv v‖ + √(t - S.L) * ‖dw v‖ := by gcongr

variable (S) in
/-- **The point evaluation** `v ↦ v(t)` on `V`. -/
noncomputable def evL (t : ℝ) : S.V →L[ℂ] ℂ :=
  (S.bvL + (innerSL ℂ (eI S.L t)).comp S.dwL).comp S.V.subtypeL

lemma evL_apply {t : ℝ} (ht : S.L ≤ t) (v : S.V) : S.evL t v = rep (v : S.H) t := by
  simp only [evL, ContinuousLinearMap.comp_apply, add_apply, Submodule.subtypeL_apply,
    bvL_apply, innerSL_apply_apply, dwL_apply]
  rw [inner_eI le_rfl ht]
  rfl

end Robin

end ThermoBlowup.SectorGreen
