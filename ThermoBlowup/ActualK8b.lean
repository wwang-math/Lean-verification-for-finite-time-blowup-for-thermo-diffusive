/-
Copyright (c) 2026. All rights reserved.

# Track A, File 8b: Generic Modal Sobolev, `L²`, and `OwnSourceEnvelope` Builders

Helper module for `ThermoBlowup.ActualK8c` / `ThermoBlowup.ActualK8` (`mixedsourcev4`),
kept independent of `Canon6` and `GeomPrepFamily` to minimize peak elaboration RSS:
- Cold Sobolev (`cold_sobolev_Icc`) and real-component `L²` helpers (`pair_L2_of_real`,
  `modal_L2_of_real`),
- Per-column modal envelope builders `k8_modal_preparedNorm_props`, `k8_modal_build_DW`,
  `k8_modal_build_DM`, `k8_modal_build_M`,
- Smooth bump witness `k8_exists_bump_witness` and function-transfer helper `k8_transfer_src_pair`.
-/
import ThermoBlowup.ActualK0
import ThermoBlowup.CentralSp11
import ThermoBlowup.Wave2_K3

open Real Complex MeasureTheory Set Filter Topology Metric
open ThermoBlowup.CentralSp ThermoBlowup.Wave2 ThermoBlowup.BurnRows
open scoped ENNReal

namespace ThermoBlowup.Actual

section ModalBuilders

private lemma measurable_ite_Ici_k8b {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Measurable (fun x : ℝ => if 0 ≤ x then f x else 0) := by
  have h1 : Measurable (fun x : ℝ => f (max x 0)) :=
    (hf.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0).measurable
  have heq : (fun x : ℝ => if 0 ≤ x then f x else 0) =
      fun x => if x ∈ Ici (0 : ℝ) then f (max x 0) else 0 := by
    ext x; by_cases hx : 0 ≤ x <;> simp [mem_Ici, hx]
  rw [heq]; exact Measurable.ite measurableSet_Ici h1 measurable_const

/-- Cold Sobolev bound on `[0, 1]` (including `x = 0` by continuity) from `formNormSq`. -/
private lemma cold_sobolev_Icc {a : ℝ} (ha : 0 < a) (u : ouDomain ha)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖ouRep ha (u : XSpace a) x‖ ≤
      ‖ouRep ha (u : XSpace a) 1‖ +
        Real.exp (a / 4) * √(formNormSq ha (u : XSpace a) + 1) := by
  have hpos : ∀ y : ℝ, 0 < y → y ≤ 1 →
      ‖ouRep ha (u : XSpace a) y‖ ≤
        ‖ouRep ha (u : XSpace a) 1‖ +
          Real.exp (a / 4) * √(formNormSq ha (u : XSpace a) + 1) := fun y hy0 hy1 => by
    have hdom := ouRep_domain ha u
    have hderiv : ∀ t ∈ uIcc y 1,
        HasDerivAt (ouRep ha (u : XSpace a)) (ouRepD ha (u : XSpace a) t) t := fun t ht => by
      rw [uIcc_of_le hy1] at ht; exact hdom.2.2.1 t (lt_of_lt_of_le hy0 ht.1)
    have hint : IntervalIntegrable (ouRepD ha (u : XSpace a)) volume y 1 :=
      (hdom.1.mono (fun t ht => by rw [uIcc_of_le hy1] at ht; exact (lt_of_lt_of_le hy0 ht.1).le)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hdiff_le : ‖ouRep ha (u : XSpace a) y - ouRep ha (u : XSpace a) 1‖ ≤
        ∫ t in Ioc y 1, ‖ouRepD ha (u : XSpace a) t‖ := by
      rw [norm_sub_rev, ← hftc, intervalIntegral.integral_of_le hy1]
      exact norm_integral_le_integral_norm _
    have hD_int : IntegrableOn (fun t => gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2) (Ioi 0) := by
      have hm := (ouRepD_L2 ha u).1
      have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      exact (integrableOn_ouW_mul ha hi).congr_fun (fun t _ => by dsimp only; rw [ouW_eq_gw a t]) measurableSet_Ioi
    have hD_eq : ∫ t in Ioi (0 : ℝ), gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2 =
        formNormSq ha (u : XSpace a) := by
      rw [← (ouRepD_L2 ha u).2, integral_ouMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [smul_eq_mul, ouW_eq_gw a t]
    have hfn0 : 0 ≤ formNormSq ha (u : XSpace a) := tsum_nonneg fun n => by positivity
    let c : ℝ := √(formNormSq ha (u : XSpace a) + 1)
    have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith only [hfn0])
    have hc_sq : c ^ 2 = formNormSq ha (u : XSpace a) + 1 := Real.sq_sqrt (by linarith only [hfn0])
    have hIoc_sub : Ioc y 1 ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans hy0 ht.1
    have hnorm_int : IntegrableOn (fun t => ‖ouRepD ha (u : XSpace a) t‖) (Ioc y 1) :=
      (hdom.1.norm.mono (show Icc y 1 ⊆ Ici 0 from fun t ht => (lt_of_lt_of_le hy0 ht.1).le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hdom_int : IntegrableOn
        (fun t => (Real.exp (a / 4) / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2) + c))
        (Ioc y 1) :=
      (((hD_int.mono_set hIoc_sub).const_mul c⁻¹).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul _
    have hpt : ∀ t ∈ Ioc y 1, ‖ouRepD ha (u : XSpace a) t‖ ≤
        (Real.exp (a / 4) / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2) + c) := fun t ht => by
      have ht0 : 0 < t := lt_trans hy0 ht.1
      have hsq1 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht.2]
      have hexp_le : Real.exp (a * t ^ 2 / 4) ≤ Real.exp (a / 4) :=
        Real.exp_le_exp.mpr (by nlinarith only [ha, hsq1])
      have hexp_cancel : Real.exp (a * t ^ 2 / 4) * Real.exp (-(a * t ^ 2 / 4)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hgw_sq : (Real.exp (-(a * t ^ 2 / 4))) ^ 2 = gw a t := by
        rw [sq, ← Real.exp_add]; unfold gw; congr 1; ring
      have hAM : Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : XSpace a) t‖ ≤
          (1 / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2) + c) := by
        have hsq_nn : 0 ≤ (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : XSpace a) t‖ / √c - √c) ^ 2 :=
          sq_nonneg _
        have hrc0 : 0 < √c := Real.sqrt_pos.mpr hc0
        have hexp_sq : (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : XSpace a) t‖ / √c) ^ 2 =
            c⁻¹ * (gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2) := by
          rw [div_pow, mul_pow, hgw_sq, Real.sq_sqrt hc0.le]; ring
        have hcross : 2 * (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : XSpace a) t‖ / √c) * √c =
            2 * (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : XSpace a) t‖) := by
          field_simp [hrc0.ne']
        nlinarith only [hsq_nn, hexp_sq, hcross, Real.sq_sqrt hc0.le]
      calc ‖ouRepD ha (u : XSpace a) t‖
          = Real.exp (a * t ^ 2 / 4) * (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : XSpace a) t‖) := by
            rw [← mul_assoc, hexp_cancel, one_mul]
        _ ≤ Real.exp (a / 4) * ((1 / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2) + c)) :=
            mul_le_mul hexp_le hAM (by positivity) (Real.exp_pos _).le
        _ = (Real.exp (a / 4) / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2) + c) := by ring
    have hint_le : ∫ t in Ioc y 1, ‖ouRepD ha (u : XSpace a) t‖ ≤ Real.exp (a / 4) * c := by
      have h1 := setIntegral_mono_on hnorm_int hdom_int measurableSet_Ioc hpt
      rw [integral_const_mul,
        integral_add ((hD_int.mono_set hIoc_sub).const_mul c⁻¹) (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
        integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le hy1, smul_eq_mul] at h1
      have hmono : ∫ t in Ioc y 1, gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2 ≤ formNormSq ha (u : XSpace a) := by
        rw [← hD_eq]
        exact setIntegral_mono_set hD_int (Eventually.of_forall fun t => mul_nonneg (gw_pos a t).le (sq_nonneg _))
          (Eventually.of_forall hIoc_sub)
      have hlen : (1 - y) * c ≤ c := by nlinarith only [hy0, hc0]
      have hfc : c⁻¹ * formNormSq ha (u : XSpace a) ≤ c := by
        have h1' : formNormSq ha (u : XSpace a) ≤ c * c := by rw [← sq, hc_sq]; linarith only
        calc c⁻¹ * formNormSq ha (u : XSpace a) ≤ c⁻¹ * (c * c) :=
              mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hc0.le)
          _ = c := by field_simp [hc0.ne']
      have htot : c⁻¹ * (∫ t in Ioc y 1, gw a t * ‖ouRepD ha (u : XSpace a) t‖ ^ 2) + (1 - y) * c ≤ 2 * c := by
        have := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hc0.le)
        linarith only [this, hfc, hlen]
      calc ∫ t in Ioc y 1, ‖ouRepD ha (u : XSpace a) t‖
          ≤ (Real.exp (a / 4) / 2) * (2 * c) := h1.trans (mul_le_mul_of_nonneg_left htot (by positivity))
        _ = Real.exp (a / 4) * c := by ring
    have htri : ‖ouRep ha (u : XSpace a) y‖ ≤
        ‖ouRep ha (u : XSpace a) 1‖ + ‖ouRep ha (u : XSpace a) y - ouRep ha (u : XSpace a) 1‖ := by
      simpa only [add_sub_cancel] using norm_add_le (ouRep ha (u : XSpace a) 1)
        (ouRep ha (u : XSpace a) y - ouRep ha (u : XSpace a) 1)
    linarith only [htri, hdiff_le, hint_le]
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · have hcont := ((ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).1.norm 0 Set.self_mem_Ici).tendsto
    have hlim : Tendsto (fun n : ℕ => ‖ouRep ha (u : XSpace a) (1 / ((n : ℝ) + 1))‖) atTop
        (𝓝 ‖ouRep ha (u : XSpace a) 0‖) := by
      refine hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · exact Eventually.of_forall fun n => by show 0 ≤ 1 / ((n : ℝ) + 1); positivity
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    exact hpos (1 / ((n : ℝ) + 1)) (by positivity) (div_le_one (by positivity) |>.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  · exact hpos x hxpos hx1

/-- Generic `L²` integrability and `√2`-norm control for any `V : X2Space a` whose components
equal real-valued functions `(f1, f2)` a.e. -/
private lemma pair_L2_of_real {a : ℝ} (ha₀ : 0 < a) (V : X2Space a) (f1 f2 : ℝ → ℝ)
    (hae1 : (V.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (f1 x : ℂ))
    (hae2 : (V.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (f2 x : ℂ)) :
    IntegrableOn (fun x => (f1 x ^ 2 + f2 x ^ 2) * gw a x) (Ioi 0) ∧
    √(∫ x in Ioi 0, (f1 x ^ 2 + f2 x ^ 2) * gw a x) ≤ √2 * ‖V‖ := by
  have hcomp : ∀ (F : XSpace a) (f : ℝ → ℝ),
      ((F : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (f x : ℂ)) →
      IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) ∧
      ∫ x in Ioi 0, f x ^ 2 * gw a x = ‖F‖ ^ 2 := fun F f hae => by
    have hm := (Lp.memLp F).ae_eq hae
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    have hint : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) :=
      (integrableOn_ouW_mul ha₀ hi).congr_fun (fun x _ => by
        dsimp only; rw [ouW_eq_gw, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]) measurableSet_Ioi
    have heq : ∫ x in Ioi 0, f x ^ 2 * gw a x = ‖F‖ ^ 2 := by
      rw [norm_sq_eq_integral, integral_congr_ae (hae.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx),
        integral_ouMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        rw [smul_eq_mul, ouW_eq_gw, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
    exact ⟨hint, heq⟩
  obtain ⟨hI1, hE1⟩ := hcomp V.1 f1 hae1
  obtain ⟨hI2, hE2⟩ := hcomp V.2 f2 hae2
  refine ⟨(hI1.add hI2).congr_fun (fun x _ => by rw [Pi.add_apply, add_mul]) measurableSet_Ioi, ?_⟩
  have hsplit : ∫ x in Ioi 0, (f1 x ^ 2 + f2 x ^ 2) * gw a x = ‖V.1‖ ^ 2 + ‖V.2‖ ^ 2 := by
    rw [← hE1, ← hE2, ← integral_add hI1 hI2]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [add_mul]
  rw [hsplit]
  have a1 := pow_le_pow_left₀ (norm_nonneg V.1) (norm_fst_le V) 2
  have a2 := pow_le_pow_left₀ (norm_nonneg V.2) (norm_snd_le V) 2
  have h1 : ‖V.1‖ ^ 2 + ‖V.2‖ ^ 2 ≤ 2 * ‖V‖ ^ 2 := by linarith only [a1, a2]
  calc √(‖V.1‖ ^ 2 + ‖V.2‖ ^ 2) ≤ √(2 * ‖V‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = √2 * ‖V‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg V)]

set_option maxHeartbeats 800000 in
/-- Helper: `L²` integrability and `√2`-norm control of real-valued `ouRep` / `dilPair` parts of
a self-conjugate `U ∈ (ouDomain ha₀)²`. -/
private lemma modal_L2_of_real {a : ℝ} (ha₀ : 0 < a) (U : (ouDomain ha₀).prod (ouDomain ha₀))
    (hU_star : star (U : X2Space a) = U) :
    IntegrableOn (fun x => ((ouRep ha₀ (U : X2Space a).1 x).re ^ 2 +
        (ouRep ha₀ (U : X2Space a).2 x).re ^ 2) * gw a x) (Ioi 0) ∧
    √(∫ x in Ioi 0, ((ouRep ha₀ (U : X2Space a).1 x).re ^ 2 +
        (ouRep ha₀ (U : X2Space a).2 x).re ^ 2) * gw a x) ≤ √2 * ‖(U : X2Space a)‖ ∧
    IntegrableOn (fun x => ((-(x * (ouRepD ha₀ (U : X2Space a).1 x).re)) ^ 2 +
        (-(x * (ouRepD ha₀ (U : X2Space a).2 x).re)) ^ 2) * gw a x) (Ioi 0) ∧
    √(∫ x in Ioi 0, ((-(x * (ouRepD ha₀ (U : X2Space a).1 x).re)) ^ 2 +
        (-(x * (ouRepD ha₀ (U : X2Space a).2 x).re)) ^ 2) * gw a x) ≤ √2 * ‖CentralSp.dilPair ha₀ U‖ := by
  let U1 : ouDomain ha₀ := ⟨(U : X2Space a).1, (Submodule.mem_prod.mp U.2).1⟩
  let U2 : ouDomain ha₀ := ⟨(U : X2Space a).2, (Submodule.mem_prod.mp U.2).2⟩
  obtain ⟨hre1, hd1⟩ := ouRep_re_of_star ha₀ U1 (congrArg Prod.fst hU_star)
  obtain ⟨hre2, hd2⟩ := ouRep_re_of_star ha₀ U2 (congrArg Prod.snd hU_star)
  have haeU1 : ((U : X2Space a).1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((ouRep ha₀ (U : X2Space a).1 x).re : ℂ) := by
    filter_upwards [(ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ U1)).2.1,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx1 hx
    rw [hx1]; exact (hre1 x hx.le).1
  have haeU2 : ((U : X2Space a).2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((ouRep ha₀ (U : X2Space a).2 x).re : ℂ) := by
    filter_upwards [(ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ U2)).2.1,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx2 hx
    rw [hx2]; exact (hre2 x hx.le).1
  have haeD1 : ((CentralSp.dilPair ha₀ U).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (((x * (ouRepD ha₀ (U : X2Space a).1 x).re : ℝ)) : ℂ) := by
    filter_upwards [ThermoBlowup.dilOp_ae ha₀ U1,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx1 hx
    change ((dilOp ha₀ U1 : XSpace a) : ℝ → ℂ) x = (((x * (ouRepD ha₀ (↑U1) x).re : ℝ)) : ℂ)
    rw [hx1, Complex.ofReal_mul, (hd1 x hx).2.1, Complex.ofReal_re]
  have haeD2 : ((CentralSp.dilPair ha₀ U).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (((x * (ouRepD ha₀ (U : X2Space a).2 x).re : ℝ)) : ℂ) := by
    filter_upwards [ThermoBlowup.dilOp_ae ha₀ U2,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx2 hx
    change ((dilOp ha₀ U2 : XSpace a) : ℝ → ℂ) x = (((x * (ouRepD ha₀ (↑U2) x).re : ℝ)) : ℂ)
    rw [hx2, Complex.ofReal_mul, (hd2 x hx).2.1, Complex.ofReal_re]
  obtain ⟨hU_int, hU_bd⟩ := pair_L2_of_real ha₀ (U : X2Space a) _ _ haeU1 haeU2
  obtain ⟨hD_int, hD_bd⟩ := pair_L2_of_real ha₀ (CentralSp.dilPair ha₀ U) _ _ haeD1 haeD2
  refine ⟨hU_int, hU_bd, ?_, ?_⟩
  · exact hD_int.congr_fun (fun x _ => by dsimp only; rw [neg_sq, neg_sq]) measurableSet_Ioi
  · have heq : ∫ x in Ioi 0, ((-(x * (ouRepD ha₀ (U : X2Space a).1 x).re)) ^ 2 +
        (-(x * (ouRepD ha₀ (U : X2Space a).2 x).re)) ^ 2) * gw a x =
        ∫ x in Ioi 0, ((x * (ouRepD ha₀ (U : X2Space a).1 x).re) ^ 2 +
        (x * (ouRepD ha₀ (U : X2Space a).2 x).re) ^ 2) * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [neg_sq, neg_sq]
    rw [heq]; exact hD_bd

/-- Helper: `preparedNorm` nonnegativity and pointwise compact bound on `[0, 3]`. -/
lemma k8_modal_preparedNorm_props {a Ps K_g : ℝ} (H J : ℝ) (ha₀ : 0 < a) (hPs0 : 0 < Ps)
    (hxg1 : 1 ≤ xof Ps innerC0 (K_g * Real.log Ps))
    (U : (ouDomain ha₀).prod (ouDomain ha₀)) :
    0 ≤ preparedNorm Ps H J K_g (CentralSp.dilPair ha₀ U)
      (fun x => (x : ℂ) * ouRepD ha₀ (U : X2Space a).1 x)
      (fun x => (x : ℂ) * ouRepD ha₀ (U : X2Space a).2 x) ∧
    (∀ x ∈ Icc (0 : ℝ) 3,
      ‖((x : ℂ) * ouRepD ha₀ (U : X2Space a).1 x, (x : ℂ) * ouRepD ha₀ (U : X2Space a).2 x)‖ ≤
        preparedNorm Ps H J K_g (CentralSp.dilPair ha₀ U)
          (fun x => (x : ℂ) * ouRepD ha₀ (U : X2Space a).1 x)
          (fun x => (x : ℂ) * ouRepD ha₀ (U : X2Space a).2 x)) := by
  let gu : ℝ → ℂ := fun x => (x : ℂ) * ouRepD ha₀ (U : X2Space a).1 x
  let gv : ℝ → ℂ := fun x => (x : ℂ) * ouRepD ha₀ (U : X2Space a).2 x
  have hgu_c : ContinuousOn gu (Ici 0) :=
    Complex.continuous_ofReal.continuousOn.mul (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp U.2).1⟩).1
  have hgv_c : ContinuousOn gv (Ici 0) :=
    Complex.continuous_ofReal.continuousOn.mul (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp U.2).2⟩).1
  have hbdd_cpt : BddAbove ((fun x => ‖(gu x, gv x)‖) '' Icc (0 : ℝ) 3) :=
    (isCompact_Icc.image_of_continuousOn
      ((hgu_c.prodMk hgv_c).norm.mono (show Icc (0 : ℝ) 3 ⊆ Ici 0 from fun _ hx => hx.1))).bddAbove
  have hsCpt_nn : 0 ≤ sSup ((fun x => ‖(gu x, gv x)‖) '' Icc (0 : ℝ) 3) :=
    le_trans (norm_nonneg _) (le_csSup hbdd_cpt ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  have hsTail_nn : 0 ≤ sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof Ps innerC0 (K_g * Real.log Ps))) :=
    Real.sSup_nonneg fun y hy => by
      rcases hy with ⟨x, hx, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (by linarith only [hxg1, mem_Ici.mp hx]) _) (norm_nonneg _)
  unfold preparedNorm
  refine ⟨add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsCpt_nn)
      (mul_nonneg (Real.rpow_nonneg hPs0.le _) hsTail_nn), fun x hx => ?_⟩
  have hle := le_csSup hbdd_cpt ⟨x, hx, rfl⟩
  linarith only [hle, mul_nonneg (Real.sqrt_nonneg Ps) (norm_nonneg (CentralSp.dilPair ha₀ U)),
    mul_nonneg (Real.rpow_nonneg hPs0.le H) hsTail_nn]

private lemma modal_vec_le (u v : ℝ) : √(u ^ 2 + v ^ 2) ≤ |u| + |v| := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have h2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  nlinarith only [h1, h2, abs_nonneg u, abs_nonneg v]

/-- Part 1 of modal-column envelope builder: `OwnSourceEnvelope` for `DW_col / P`. -/
lemma k8_modal_build_DW {a P Ps Ps_dir H J Kin C_sp C_H K_H K_base : ℝ} {k_sp k_H k_tot : ℕ}
    (ha₀ : 0 < a) (_ha1 : 1 ≤ a) (hP0 : 0 < P) (hP1 : 1 ≤ P) (hPs0 : 0 < Ps)
    (hPs_le_dir : Ps ≤ Ps_dir) (hPb_le_2Ps : P ≤ 2 * Ps) (hdir_le_Pst : Ps_dir ≤ 9 / 2 * P)
    (hPsdir100 : 100 ≤ Ps_dir) (hP_xh32 : xof Ps_dir innerC0 (K_H * Real.log Ps_dir) ≤ 3 / 2)
    (hxh_le_cut : xof Ps_dir innerC0 (K_H * Real.log Ps_dir) ≤ cutX innerC0 P Kin)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hCsp0 : 0 ≤ C_sp) (hCH0 : 0 ≤ C_H)
    (hk_sp : k_sp ≤ k_tot) (hk_H : k_H ≤ k_tot)
    (hKb_Csp : 9 / 2 * C_sp ≤ K_base) (hKb_CH : (2 : ℝ) ^ H * C_H ≤ K_base)
    (hKb_2CH : 2 * C_H ≤ K_base)
    (W_col : (ouDomain ha₀).prod (ouDomain ha₀))
    (hW_star : star (W_col : X2Space a) = W_col)
    (hW_dil_n : ‖CentralSp.dilPair ha₀ W_col‖ ≤ C_sp * (a + 1) ^ k_sp)
    (hW_cpt : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| +
      |x * (ouRepD ha₀ (W_col : X2Space a).2 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps_dir)
    (hW_hot : ∀ x ≥ xof Ps_dir innerC0 (K_H * Real.log Ps_dir),
      |(ouRep ha₀ (W_col : X2Space a).1 x).re| +
      |x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| ≤
        C_H * (a + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |x * (ouRepD ha₀ (W_col : X2Space a).2 x).re| ≤
        C_H * (a + 1) ^ k_H * Ps_dir ^ (-1 : ℝ) * (1 + x)) :
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K_base (k_tot : ℝ)
      (fun x => (if 0 ≤ x then -(x * (ouRepD ha₀ (W_col : X2Space a).1 x).re) else 0) / P)
      (fun x => (if 0 ≤ x then -(x * (ouRepD ha₀ (W_col : X2Space a).2 x).re) else 0) / P) := by
  have hKbase0 : 0 ≤ K_base := by linarith only [hKb_Csp, hCsp0]
  have h1a : 1 ≤ 1 + a := by linarith only [ha₀]
  have hpow_ksp : (a + 1) ^ k_sp ≤ (1 + a) ^ (k_tot : ℝ) := by
    rw [add_comm a 1, Real.rpow_natCast]; exact pow_le_pow_right₀ h1a hk_sp
  have hpow_kH : (a + 1) ^ k_H ≤ (1 + a) ^ (k_tot : ℝ) := by
    rw [add_comm a 1, Real.rpow_natCast]; exact pow_le_pow_right₀ h1a hk_H
  have hPs_H : Ps ^ (-H) ≤ (2 : ℝ) ^ H * P ^ (-H) := by
    have h1 : P / 2 ≤ Ps := by linarith only [hPb_le_2Ps]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < P / 2) h1 (by linarith only [hH] : -H ≤ 0)).trans_eq ?_
    rw [Real.div_rpow hP0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  have hPsdir_H : Ps_dir ^ (-H) ≤ (2 : ℝ) ^ H * P ^ (-H) :=
    (Real.rpow_le_rpow_of_nonpos hPs0 hPs_le_dir (by linarith only [hH])).trans hPs_H
  have hPsdir_negH_1 : Ps_dir ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPsdir100]) (by linarith only [hH])
  have hPsdir_neg1_1 : Ps_dir ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPsdir100]) (by norm_num)
  have hW_c1 : ContinuousOn (fun x => -(x * (ouRepD ha₀ (W_col : X2Space a).1 x).re)) (Ici 0) :=
    (continuousOn_id.mul (Complex.continuous_re.comp_continuousOn
      (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp W_col.2).1⟩).1)).neg
  have hW_c2 : ContinuousOn (fun x => -(x * (ouRepD ha₀ (W_col : X2Space a).2 x).re)) (Ici 0) :=
    (continuousOn_id.mul (Complex.continuous_re.comp_continuousOn
      (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp W_col.2).2⟩).1)).neg
  obtain ⟨_, _, hDW_int, hDW_L2⟩ := modal_L2_of_real ha₀ W_col hW_star
  have hP_neg1 : P ^ (-(1 : ℝ)) = P⁻¹ := by rw [Real.rpow_neg hP0.le, Real.rpow_one]
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
  refine ⟨(measurable_ite_Ici_k8b hW_c1).div_const P,
    (measurable_ite_Ici_k8b hW_c2).div_const P,
    IntegrableOn.congr_fun (hDW_int.div_const (P ^ 2)) (fun x hx => by
      simp only [le_of_lt (mem_Ioi.mp hx), ↓reduceIte]; field_simp [hP0.ne']) measurableSet_Ioi,
    ?_, ?_, ?_, ?_⟩
  · have heq : ∫ x in Ioi 0, (((if 0 ≤ x then -(x * (ouRepD ha₀ (W_col : X2Space a).1 x).re) else 0) / P) ^ 2 +
        ((if 0 ≤ x then -(x * (ouRepD ha₀ (W_col : X2Space a).2 x).re) else 0) / P) ^ 2) * gw a x =
        (∫ x in Ioi 0, ((-(x * (ouRepD ha₀ (W_col : X2Space a).1 x).re)) ^ 2 +
          (-(x * (ouRepD ha₀ (W_col : X2Space a).2 x).re)) ^ 2) * gw a x) / P ^ 2 := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp only [le_of_lt (mem_Ioi.mp hx), ↓reduceIte]; field_simp [hP0.ne']
    rw [heq, Real.sqrt_div' _ (sq_nonneg P), Real.sqrt_sq hP0.le, hP_neg1, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hP0.le
    calc √(∫ x in Ioi 0, ((-(x * (ouRepD ha₀ (W_col : X2Space a).1 x).re)) ^ 2 +
            (-(x * (ouRepD ha₀ (W_col : X2Space a).2 x).re)) ^ 2) * gw a x)
        ≤ √2 * ‖CentralSp.dilPair ha₀ W_col‖ := hDW_L2
      _ ≤ 2 * (C_sp * (a + 1) ^ k_sp) := mul_le_mul hs2 hW_dil_n (norm_nonneg _) zero_le_two
      _ = (2 * C_sp) * (a + 1) ^ k_sp := by ring
      _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) := mul_le_mul (by linarith only [hKb_Csp, hCsp0]) hpow_ksp (by positivity) hKbase0
  · intro x hx
    refine (modal_vec_le _ _).trans ?_
    simp only [hx.1, ↓reduceIte, abs_div, abs_of_pos hP0, abs_neg, ← add_div]
    rw [div_le_iff₀ hP0]
    calc |x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| + |x * (ouRepD ha₀ (W_col : X2Space a).2 x).re|
        ≤ C_sp * (a + 1) ^ k_sp * Ps_dir := hW_cpt x hx
      _ ≤ C_sp * (a + 1) ^ k_sp * (9 / 2 * P) := mul_le_mul_of_nonneg_left hdir_le_Pst (by positivity)
      _ = (9 / 2 * C_sp) * (a + 1) ^ k_sp * P := by ring
      _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul hKb_Csp hpow_ksp (by positivity) hKbase0) hP0.le
  · intro x hx0 hxc
    simp only [hx0, ↓reduceIte, abs_div, abs_of_pos hP0, abs_neg]
    have h1 := (hW_hot x (hxh_le_cut.trans hxc)).1
    have h2 : |x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| ≤
        C_H * (a + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
      linarith only [h1, abs_nonneg (ouRep ha₀ (W_col : X2Space a).1 x).re]
    have hJ54 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ J :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by linarith only [hJ])
    calc |x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| / P
        ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := (div_le_self (abs_nonneg _) hP1).trans h2
      _ ≤ C_H * (a + 1) ^ k_H * ((2 : ℝ) ^ H * P ^ (-H)) * (1 + x) ^ J :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPsdir_H (by positivity)) hJ54 (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ H * C_H) * (a + 1) ^ k_H * P ^ (-H) * (1 + x) ^ J := by ring
      _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * P ^ (-H) * (1 + x) ^ J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hKb_CH hpow_kH (by positivity) hKbase0) (Real.rpow_nonneg hP0.le _)) (by positivity)
  · intro x hx0
    rcases le_or_gt x 3 with hx3 | hx3
    · have h1x3 : 1 ≤ (1 + x) ^ (3 : ℝ) := Real.one_le_rpow (by linarith only [hx0]) (by norm_num)
      refine (modal_vec_le _ _).trans ?_
      simp only [hx0, ↓reduceIte, abs_div, abs_of_pos hP0, abs_neg, ← add_div]
      rw [div_le_iff₀ hP0]
      calc |x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| + |x * (ouRepD ha₀ (W_col : X2Space a).2 x).re|
          ≤ (9 / 2 * C_sp) * (a + 1) ^ k_sp * P := by
            have h1 := (hW_cpt x ⟨hx0, hx3⟩).trans (mul_le_mul_of_nonneg_left hdir_le_Pst (by positivity))
            linarith only [h1]
        _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * (1 + x) ^ (3 : ℝ) * P :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul hKb_Csp hpow_ksp (by positivity) hKbase0).trans (le_mul_of_one_le_right (by positivity) h1x3)) hP0.le
    · have hxh : xof Ps_dir innerC0 (K_H * Real.log Ps_dir) ≤ x := by linarith only [hP_xh32, hx3]
      obtain ⟨h1, h2⟩ := hW_hot x hxh
      refine (modal_vec_le _ _).trans ?_
      simp only [hx0, ↓reduceIte, abs_div, abs_of_pos hP0, abs_neg, ← add_div]
      have h54_3 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by norm_num)
      have h1_3 : 1 + x ≤ (1 + x) ^ (3 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0] : (1 : ℝ) ≤ 1 + x) (by norm_num : (1 : ℝ) ≤ 3)
      have hu1 : |x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ^ (3 : ℝ) := by
        have ha1' : |x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| ≤
            C_H * (a + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
          linarith only [h1, abs_nonneg (ouRep ha₀ (W_col : X2Space a).1 x).re]
        exact ha1'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hPsdir_negH_1 (by positivity))
          h54_3 (by positivity) (by positivity)).trans_eq (by ring))
      have hv1 : |x * (ouRepD ha₀ (W_col : X2Space a).2 x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ^ (3 : ℝ) :=
        h2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hPsdir_neg1_1 (by positivity))
          h1_3 (by linarith only [hx0]) (by positivity)).trans_eq (by ring))
      have hdiv : (|x * (ouRepD ha₀ (W_col : X2Space a).1 x).re| +
          |x * (ouRepD ha₀ (W_col : X2Space a).2 x).re|) / P ≤
          2 * C_H * (a + 1) ^ k_H * (1 + x) ^ (3 : ℝ) :=
        (div_le_self (by positivity) hP1).trans (by linarith only [hu1, hv1])
      exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul hKb_2CH hpow_kH (by positivity) hKbase0) (by positivity))

/-- Part 2 of modal-column envelope builder: `OwnSourceEnvelope` for `DM_col / P`. -/
lemma k8_modal_build_DM {a P Ps H J Kin K_g C_pr K_dil K_base : ℝ} {k_pr k_tot : ℕ}
    (ha₀ : 0 < a) (_ha1 : 1 ≤ a) (hP0 : 0 < P) (hP1 : 1 ≤ P) (hPs100 : 100 ≤ Ps)
    (hPb_le_2Ps : P ≤ 2 * Ps) (hPs_le_2Pb : Ps ≤ 2 * P)
    (hxg1 : 1 ≤ xof Ps innerC0 (K_g * Real.log Ps))
    (hxg32 : xof Ps innerC0 (K_g * Real.log Ps) ≤ 3 / 2)
    (hxg_le_cut : xof Ps innerC0 (K_g * Real.log Ps) ≤ cutX innerC0 P Kin)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hCpr0 : 0 ≤ C_pr) (hk_pr : k_pr ≤ k_tot)
    (hKb_dil : 2 * K_dil ≤ K_base) (hKb_4Cpr : 4 * C_pr ≤ K_base) (hKb_2H_Cpr : (2 : ℝ) ^ H * C_pr ≤ K_base)
    (M_col : (ouDomain ha₀).prod (ouDomain ha₀))
    (hM_star : star (M_col : X2Space a) = M_col)
    (hM_dil_n : ‖CentralSp.dilPair ha₀ M_col‖ ≤ K_dil * (1 + a) ^ (k_tot : ℝ))
    (hDM_prep_le : preparedNorm Ps H J K_g (CentralSp.dilPair ha₀ M_col)
        (fun x => (x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x)
        (fun x => (x : ℂ) * ouRepD ha₀ (M_col : X2Space a).2 x) ≤ C_pr * (a + 1) ^ k_pr * Ps)
    (hM_hot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖ouRep ha₀ (M_col : X2Space a).1 x‖ +
      ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x‖ ≤
        C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space a).2 x‖ ≤
        C_pr * (a + 1) ^ k_pr * Ps ^ (-1 : ℝ) * (1 + x)) :
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K_base (k_tot : ℝ)
      (fun x => (if 0 ≤ x then -(x * (ouRepD ha₀ (M_col : X2Space a).1 x).re) else 0) / P)
      (fun x => (if 0 ≤ x then -(x * (ouRepD ha₀ (M_col : X2Space a).2 x).re) else 0) / P) := by
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hKbase0 : 0 ≤ K_base := by linarith only [hKb_4Cpr, hCpr0]
  have h1a : 1 ≤ 1 + a := by linarith only [ha₀]
  have hpow_kpr : (a + 1) ^ k_pr ≤ (1 + a) ^ (k_tot : ℝ) := by
    rw [add_comm a 1, Real.rpow_natCast]; exact pow_le_pow_right₀ h1a hk_pr
  have hPs_H : Ps ^ (-H) ≤ (2 : ℝ) ^ H * P ^ (-H) := by
    have h1 : P / 2 ≤ Ps := by linarith only [hPb_le_2Ps]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < P / 2) h1 (by linarith only [hH] : -H ≤ 0)).trans_eq ?_
    rw [Real.div_rpow hP0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  have hPs_negH_1 : Ps ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPs100]) (by linarith only [hH])
  have hPs_neg1_1 : Ps ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPs100]) (by norm_num)
  have hM_c1 : ContinuousOn (fun x => -(x * (ouRepD ha₀ (M_col : X2Space a).1 x).re)) (Ici 0) :=
    (continuousOn_id.mul (Complex.continuous_re.comp_continuousOn
      (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp M_col.2).1⟩).1)).neg
  have hM_c2 : ContinuousOn (fun x => -(x * (ouRepD ha₀ (M_col : X2Space a).2 x).re)) (Ici 0) :=
    (continuousOn_id.mul (Complex.continuous_re.comp_continuousOn
      (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp M_col.2).2⟩).1)).neg
  obtain ⟨_, _, hDM_int, hDM_L2⟩ := modal_L2_of_real ha₀ M_col hM_star
  have hprep_cpt := (k8_modal_preparedNorm_props H J ha₀ hPs0 hxg1 M_col).2
  have hP_neg1 : P ^ (-(1 : ℝ)) = P⁻¹ := by rw [Real.rpow_neg hP0.le, Real.rpow_one]
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
  have hDM_cpt : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| + |x * (ouRepD ha₀ (M_col : X2Space a).2 x).re| ≤
        K_base * (1 + a) ^ (k_tot : ℝ) * P := fun x hx => by
    have hpt := (hprep_cpt x hx).trans hDM_prep_le
    have h1 : |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| ≤ C_pr * (a + 1) ^ k_pr * Ps := by
      have ha1' : |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| ≤ ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x‖ := by
        rw [abs_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg x)
      exact ha1'.trans ((norm_fst_le _).trans hpt)
    have h2 : |x * (ouRepD ha₀ (M_col : X2Space a).2 x).re| ≤ C_pr * (a + 1) ^ k_pr * Ps := by
      have ha2' : |x * (ouRepD ha₀ (M_col : X2Space a).2 x).re| ≤ ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space a).2 x‖ := by
        rw [abs_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg x)
      exact ha2'.trans ((norm_snd_le _).trans hpt)
    calc |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| + |x * (ouRepD ha₀ (M_col : X2Space a).2 x).re|
        ≤ 2 * (C_pr * (a + 1) ^ k_pr * Ps) := by linarith only [h1, h2]
      _ ≤ 2 * (C_pr * (a + 1) ^ k_pr * (2 * P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPs_le_2Pb (by positivity)) zero_le_two
      _ = (4 * C_pr) * (a + 1) ^ k_pr * P := by ring
      _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul hKb_4Cpr hpow_kpr (by positivity) hKbase0) hP0.le
  refine ⟨(measurable_ite_Ici_k8b hM_c1).div_const P,
    (measurable_ite_Ici_k8b hM_c2).div_const P,
    IntegrableOn.congr_fun (hDM_int.div_const (P ^ 2)) (fun x hx => by
      simp only [le_of_lt (mem_Ioi.mp hx), ↓reduceIte]; field_simp [hP0.ne']) measurableSet_Ioi,
    ?_, ?_, ?_, ?_⟩
  · have heq : ∫ x in Ioi 0, (((if 0 ≤ x then -(x * (ouRepD ha₀ (M_col : X2Space a).1 x).re) else 0) / P) ^ 2 +
        ((if 0 ≤ x then -(x * (ouRepD ha₀ (M_col : X2Space a).2 x).re) else 0) / P) ^ 2) * gw a x =
        (∫ x in Ioi 0, ((-(x * (ouRepD ha₀ (M_col : X2Space a).1 x).re)) ^ 2 +
          (-(x * (ouRepD ha₀ (M_col : X2Space a).2 x).re)) ^ 2) * gw a x) / P ^ 2 := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp only [le_of_lt (mem_Ioi.mp hx), ↓reduceIte]; field_simp [hP0.ne']
    rw [heq, Real.sqrt_div' _ (sq_nonneg P), Real.sqrt_sq hP0.le, hP_neg1, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hP0.le
    calc √(∫ x in Ioi 0, ((-(x * (ouRepD ha₀ (M_col : X2Space a).1 x).re)) ^ 2 +
            (-(x * (ouRepD ha₀ (M_col : X2Space a).2 x).re)) ^ 2) * gw a x)
        ≤ √2 * ‖CentralSp.dilPair ha₀ M_col‖ := hDM_L2
      _ ≤ 2 * (K_dil * (1 + a) ^ (k_tot : ℝ)) := mul_le_mul hs2 hM_dil_n (norm_nonneg _) zero_le_two
      _ = (2 * K_dil) * (1 + a) ^ (k_tot : ℝ) := by ring
      _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) := mul_le_mul_of_nonneg_right hKb_dil (by positivity)
  · intro x hx
    refine (modal_vec_le _ _).trans ?_
    simp only [hx.1, ↓reduceIte, abs_div, abs_of_pos hP0, abs_neg, ← add_div]
    rw [div_le_iff₀ hP0]; exact hDM_cpt x hx
  · intro x hx0 hxc
    simp only [hx0, ↓reduceIte, abs_div, abs_of_pos hP0, abs_neg]
    have h1 := (hM_hot x (hxg_le_cut.trans hxc)).1
    have ha1' : |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| ≤ ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x‖ := by
      rw [abs_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg x)
    have h2 : |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| ≤
        C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
      linarith only [h1, ha1', norm_nonneg (ouRep ha₀ (M_col : X2Space a).1 x)]
    have hJ54 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ J :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by linarith only [hJ])
    calc |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| / P
        ≤ C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := (div_le_self (abs_nonneg _) hP1).trans h2
      _ ≤ C_pr * (a + 1) ^ k_pr * ((2 : ℝ) ^ H * P ^ (-H)) * (1 + x) ^ J :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPs_H (by positivity)) hJ54 (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ H * C_pr) * (a + 1) ^ k_pr * P ^ (-H) * (1 + x) ^ J := by ring
      _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * P ^ (-H) * (1 + x) ^ J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hKb_2H_Cpr hpow_kpr (by positivity) hKbase0) (Real.rpow_nonneg hP0.le _)) (by positivity)
  · intro x hx0
    rcases le_or_gt x 3 with hx3 | hx3
    · have h1x3 : 1 ≤ (1 + x) ^ (3 : ℝ) := Real.one_le_rpow (by linarith only [hx0]) (by norm_num)
      refine (modal_vec_le _ _).trans ?_
      simp only [hx0, ↓reduceIte, abs_div, abs_of_pos hP0, abs_neg, ← add_div]
      rw [div_le_iff₀ hP0]
      exact (hDM_cpt x ⟨hx0, hx3⟩).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) h1x3) hP0.le)
    · have hxg : xof Ps innerC0 (K_g * Real.log Ps) ≤ x := by linarith only [hxg32, hx3]
      obtain ⟨h1, h2⟩ := hM_hot x hxg
      refine (modal_vec_le _ _).trans ?_
      simp only [hx0, ↓reduceIte, abs_div, abs_of_pos hP0, abs_neg, ← add_div]
      have h54_3 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by norm_num)
      have h1_3 : 1 + x ≤ (1 + x) ^ (3 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0] : (1 : ℝ) ≤ 1 + x) (by norm_num : (1 : ℝ) ≤ 3)
      have hu1 : |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| ≤ C_pr * (a + 1) ^ k_pr * (1 + x) ^ (3 : ℝ) := by
        have ha1' : |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| ≤ ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x‖ := by
          rw [abs_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg x)
        have hle : |x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| ≤
            C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
          linarith only [h1, ha1', norm_nonneg (ouRep ha₀ (M_col : X2Space a).1 x)]
        exact hle.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hPs_negH_1 (by positivity))
          h54_3 (by positivity) (by positivity)).trans_eq (by ring))
      have hv1 : |x * (ouRepD ha₀ (M_col : X2Space a).2 x).re| ≤ C_pr * (a + 1) ^ k_pr * (1 + x) ^ (3 : ℝ) := by
        have ha2' : |x * (ouRepD ha₀ (M_col : X2Space a).2 x).re| ≤ ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space a).2 x‖ := by
          rw [abs_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg x)
        exact (ha2'.trans h2).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hPs_neg1_1 (by positivity))
          h1_3 (by linarith only [hx0]) (by positivity)).trans_eq (by ring))
      have hdiv : (|x * (ouRepD ha₀ (M_col : X2Space a).1 x).re| +
          |x * (ouRepD ha₀ (M_col : X2Space a).2 x).re|) / P ≤ 2 * C_pr * (a + 1) ^ k_pr * (1 + x) ^ (3 : ℝ) :=
        (div_le_self (by positivity) hP1).trans (by linarith only [hu1, hv1])
      exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hKb_4Cpr, hCpr0]) hpow_kpr (by positivity) hKbase0) (by positivity))

set_option maxHeartbeats 800000 in
/-- Part 3 of modal-column envelope builder: `OwnSourceEnvelope` for `M_col / √P`. -/
lemma k8_modal_build_M {a P Ps H J Kin K_g K_st_in C_pr K_form K_base : ℝ} {k_pr k_tot : ℕ}
    (ha₀ : 0 < a) (ha1 : 1 ≤ a) (hP0 : 0 < P) (hP1 : 1 ≤ P) (hPs100 : 100 ≤ Ps)
    (hPb_le_2Ps : P ≤ 2 * Ps) (hlogPs_a : Real.log Ps ≤ 2 * (a + 1)) (hPstar_lo : √a * Real.exp (a / 2) ≤ P)
    (hKg100 : 100 ≤ K_g) (hKstin100 : 100 ≤ K_st_in)
    (hxg1 : 1 ≤ xof Ps innerC0 (K_g * Real.log Ps))
    (hxg32 : xof Ps innerC0 (K_g * Real.log Ps) ≤ 3 / 2)
    (hxg_le_cut : xof Ps innerC0 (K_g * Real.log Ps) ≤ cutX innerC0 P Kin)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hCpr0 : 0 ≤ C_pr) (_hKform0 : 0 ≤ K_form)
    (hk_pr1 : k_pr + 1 ≤ k_tot)
    (hKb_form : C_pr + 4 * K_form ≤ K_base)
    (hKb_ftc : (4 * (K_g + 1) + 1) * C_pr ≤ K_base)
    (hKb_20Cpr : 20 * C_pr ≤ K_base)
    (hKb_2H_Cpr : (2 : ℝ) ^ H * C_pr ≤ K_base)
    (M_col : (ouDomain ha₀).prod (ouDomain ha₀))
    (hM_star : star (M_col : X2Space a) = M_col)
    (hM_n : ‖(M_col : X2Space a)‖ ≤ C_pr * (a + 1) ^ k_pr)
    (hM_form : √(formNormSq ha₀ (M_col : X2Space a).1 + 1) + √(formNormSq ha₀ (M_col : X2Space a).2 + 1) ≤
      4 * K_form * (1 + a) ^ (k_tot : ℝ))
    (hDM_prep_le : preparedNorm Ps H J K_g (CentralSp.dilPair ha₀ M_col)
        (fun x => (x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x)
        (fun x => (x : ℂ) * ouRepD ha₀ (M_col : X2Space a).2 x) ≤ C_pr * (a + 1) ^ k_pr * Ps)
    (hM_strip : ∀ η : ℝ, |η| ≤ K_st_in * Real.log Ps →
      ‖ouRep ha₀ (M_col : X2Space a).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha₀ (M_col : X2Space a).2 (xof Ps innerC0 η)‖ ≤ C_pr * (a + 1) ^ k_pr)
    (hM_hot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖ouRep ha₀ (M_col : X2Space a).1 x‖ +
      ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x‖ ≤
        C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha₀ (M_col : X2Space a).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * (1 + x)) :
    OwnSourceEnvelope a P innerC0 H J Kin (1 / 2) 2 K_base (k_tot : ℝ)
      (fun x => (if 0 ≤ x then (ouRep ha₀ (M_col : X2Space a).1 x).re else 0) / √P)
      (fun x => (if 0 ≤ x then (ouRep ha₀ (M_col : X2Space a).2 x).re else 0) / √P) := by
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hKbase0 : 0 ≤ K_base := by linarith only [hKb_20Cpr, hCpr0]
  have h1a : 1 ≤ 1 + a := by linarith only [ha1]
  have hpow_kpr : (a + 1) ^ k_pr ≤ (1 + a) ^ (k_tot : ℝ) := by
    rw [add_comm a 1, Real.rpow_natCast]; exact pow_le_pow_right₀ h1a (Nat.le_of_succ_le hk_pr1)
  have hpow_kpr1 : (a + 1) ^ (k_pr + 1) ≤ (1 + a) ^ (k_tot : ℝ) := by
    rw [add_comm a 1, Real.rpow_natCast]; exact pow_le_pow_right₀ h1a hk_pr1
  have hc0_2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
  have hlogPs4 : 4 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]
    have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 4).trans (by linarith only [hPs100])
  have hPs_H : Ps ^ (-H) ≤ (2 : ℝ) ^ H * P ^ (-H) := by
    have h1 : P / 2 ≤ Ps := by linarith only [hPb_le_2Ps]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < P / 2) h1 (by linarith only [hH] : -H ≤ 0)).trans_eq ?_
    rw [Real.div_rpow hP0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  have hPs_negH_1 : Ps ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPs100]) (by linarith only [hH])
  have hM_c1 : ContinuousOn (fun x => (ouRep ha₀ (M_col : X2Space a).1 x).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn
      (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp M_col.2).1⟩)).1
  have hM_c2 : ContinuousOn (fun x => (ouRep ha₀ (M_col : X2Space a).2 x).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn
      (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp M_col.2).2⟩)).1
  obtain ⟨hM_int, hM_L2, _, _⟩ := modal_L2_of_real ha₀ M_col hM_star
  have hprep_cpt := (k8_modal_preparedNorm_props H J ha₀ hPs0 hxg1 M_col).2
  have hP_neghalf : P ^ (-(1 / 2 : ℝ)) = (√P)⁻¹ := by rw [Real.rpow_neg hP0.le, Real.sqrt_eq_rpow]
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
  have hexp_sqP : Real.exp (a / 4) ≤ √P := by
    rw [Real.le_sqrt (Real.exp_pos _).le hP0.le, sq, ← Real.exp_add, show a / 4 + a / 4 = a / 2 by ring]
    calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
      _ ≤ √a * Real.exp (a / 2) := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr ha1) (Real.exp_pos _).le
      _ ≤ P := hPstar_lo
  have hM_at1 : ‖ouRep ha₀ (M_col : X2Space a).1 1‖ + ‖ouRep ha₀ (M_col : X2Space a).2 1‖ ≤
      C_pr * (a + 1) ^ k_pr := by
    have hx1 : xof Ps innerC0 innerC0 = 1 := by unfold xof; simp
    have hη : |innerC0| ≤ K_st_in * Real.log Ps := by nlinarith only [hc0_2, hKstin100, hlogPs4]
    simpa only [hx1] using hM_strip innerC0 hη
  have hM_cpt_bd : ∀ x ∈ Icc (0 : ℝ) 3,
      |(ouRep ha₀ (M_col : X2Space a).1 x).re| + |(ouRep ha₀ (M_col : X2Space a).2 x).re| ≤
        K_base * (1 + a) ^ (k_tot : ℝ) * √P := fun x hx => by
    refine (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans ?_
    have hsqP1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
    rcases le_or_gt x 1 with hx1 | hx1
    · have hs1 := cold_sobolev_Icc ha₀ ⟨_, (Submodule.mem_prod.mp M_col.2).1⟩ hx.1 hx1
      have hs2' := cold_sobolev_Icc ha₀ ⟨_, (Submodule.mem_prod.mp M_col.2).2⟩ hx.1 hx1
      calc ‖ouRep ha₀ (M_col : X2Space a).1 x‖ + ‖ouRep ha₀ (M_col : X2Space a).2 x‖
          ≤ (‖ouRep ha₀ (M_col : X2Space a).1 1‖ + ‖ouRep ha₀ (M_col : X2Space a).2 1‖) +
            Real.exp (a / 4) * (√(formNormSq ha₀ (M_col : X2Space a).1 + 1) +
              √(formNormSq ha₀ (M_col : X2Space a).2 + 1)) := by linarith only [hs1, hs2']
        _ ≤ C_pr * (1 + a) ^ (k_tot : ℝ) * √P + √P * (4 * K_form * (1 + a) ^ (k_tot : ℝ)) :=
            add_le_add ((hM_at1.trans (mul_le_mul_of_nonneg_left hpow_kpr hCpr0)).trans
              (le_mul_of_one_le_right (by positivity) hsqP1))
              (mul_le_mul hexp_sqP hM_form (by positivity) (Real.sqrt_nonneg P))
        _ = (C_pr + 4 * K_form) * (1 + a) ^ (k_tot : ℝ) * √P := by ring
        _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * √P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKb_form (by positivity)) (Real.sqrt_nonneg P)
    · rcases le_or_gt x (xof Ps innerC0 (K_g * Real.log Ps)) with hxg | hxg
      · have hftc_comp : ∀ (u : ouDomain ha₀),
            (∀ t ∈ Icc (1 : ℝ) x, ‖ouRepD ha₀ u.1 t‖ ≤ C_pr * (a + 1) ^ k_pr * Ps) →
            ‖ouRep ha₀ u.1 x‖ ≤ ‖ouRep ha₀ u.1 1‖ + (x - 1) * (C_pr * (a + 1) ^ k_pr * Ps) := fun u hDbd => by
          have hdom := ouRep_domain ha₀ u
          have hderiv : ∀ t ∈ uIcc 1 x, HasDerivAt (ouRep ha₀ u.1) (ouRepD ha₀ u.1 t) t := fun t ht => by
            rw [uIcc_of_le hx1.le] at ht; exact hdom.2.2.1 t (by linarith only [ht.1])
          have hint : IntervalIntegrable (ouRepD ha₀ u.1) volume 1 x :=
            (hdom.1.mono fun t ht => by rw [uIcc_of_le hx1.le] at ht; exact mem_Ici.mpr (by linarith only [ht.1])).intervalIntegrable
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
          have hnorm : ‖ouRep ha₀ u.1 x - ouRep ha₀ u.1 1‖ ≤ (x - 1) * (C_pr * (a + 1) ^ k_pr * Ps) := by
            rw [← hftc]
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_pr * (a + 1) ^ k_pr * Ps)
              fun t ht => by rw [uIoc_of_le hx1.le] at ht; exact hDbd t ⟨ht.1.le, ht.2⟩
            rwa [abs_of_nonneg (by linarith only [hx1] : 0 ≤ x - 1), mul_comm] at h1
          have htri := norm_add_le (ouRep ha₀ u.1 1) (ouRep ha₀ u.1 x - ouRep ha₀ u.1 1)
          rw [add_sub_cancel] at htri; linarith only [htri, hnorm]
        have hD1_bd : ∀ t ∈ Icc (1 : ℝ) x, ‖ouRepD ha₀ (M_col : X2Space a).1 t‖ ≤ C_pr * (a + 1) ^ k_pr * Ps := fun t ht => by
          have h1 : ‖(t : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 t‖ ≤ C_pr * (a + 1) ^ k_pr * Ps :=
            (norm_fst_le _).trans ((hprep_cpt t ⟨by linarith only [ht.1], ht.2.trans hx.2⟩).trans hDM_prep_le)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [ht.1])] at h1
          exact (le_mul_of_one_le_left (norm_nonneg _) ht.1).trans h1
        have hD2_bd : ∀ t ∈ Icc (1 : ℝ) x, ‖ouRepD ha₀ (M_col : X2Space a).2 t‖ ≤ C_pr * (a + 1) ^ k_pr * Ps := fun t ht => by
          have h1 : ‖(t : ℂ) * ouRepD ha₀ (M_col : X2Space a).2 t‖ ≤ C_pr * (a + 1) ^ k_pr * Ps :=
            (norm_snd_le _).trans ((hprep_cpt t ⟨by linarith only [ht.1], ht.2.trans hx.2⟩).trans hDM_prep_le)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [ht.1])] at h1
          exact (le_mul_of_one_le_left (norm_nonneg _) ht.1).trans h1
        have hf1 := hftc_comp ⟨_, (Submodule.mem_prod.mp M_col.2).1⟩ hD1_bd
        have hf2 := hftc_comp ⟨_, (Submodule.mem_prod.mp M_col.2).2⟩ hD2_bd
        have hdx_Ps : (x - 1) * Ps ≤ (K_g + 1) * Real.log Ps := by
          unfold xof at hxg
          have h2 := (le_div_iff₀ hPs0).mp (by linarith only [hxg] : x - 1 ≤ (K_g * Real.log Ps - innerC0) / Ps)
          linarith only [h2, (abs_le.mp hc0_2).1, hlogPs4]
        have hdx_prod : 2 * ((x - 1) * (C_pr * (a + 1) ^ k_pr * Ps)) ≤
            4 * (K_g + 1) * C_pr * (a + 1) ^ (k_pr + 1) := by
          calc 2 * ((x - 1) * (C_pr * (a + 1) ^ k_pr * Ps))
              = 2 * ((x - 1) * Ps) * (C_pr * (a + 1) ^ k_pr) := by ring
            _ ≤ 2 * ((K_g + 1) * Real.log Ps) * (C_pr * (a + 1) ^ k_pr) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx_Ps zero_le_two) (by positivity)
            _ ≤ 2 * ((K_g + 1) * (2 * (a + 1))) * (C_pr * (a + 1) ^ k_pr) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlogPs_a (by linarith only [hKg100])) zero_le_two) (by positivity)
            _ = 4 * (K_g + 1) * C_pr * (a + 1) ^ (k_pr + 1) := by rw [pow_succ]; ring
        calc ‖ouRep ha₀ (M_col : X2Space a).1 x‖ + ‖ouRep ha₀ (M_col : X2Space a).2 x‖
            ≤ (‖ouRep ha₀ (M_col : X2Space a).1 1‖ + ‖ouRep ha₀ (M_col : X2Space a).2 1‖) +
              2 * ((x - 1) * (C_pr * (a + 1) ^ k_pr * Ps)) := by linarith only [hf1, hf2]
          _ ≤ C_pr * (a + 1) ^ k_pr + 4 * (K_g + 1) * C_pr * (a + 1) ^ (k_pr + 1) := add_le_add hM_at1 hdx_prod
          _ ≤ C_pr * (1 + a) ^ (k_tot : ℝ) + 4 * (K_g + 1) * C_pr * (1 + a) ^ (k_tot : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hpow_kpr hCpr0)
                (mul_le_mul_of_nonneg_left hpow_kpr1
                  (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKg100])) hCpr0))
          _ = (4 * (K_g + 1) + 1) * C_pr * (1 + a) ^ (k_tot : ℝ) := by ring
          _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * √P :=
              (mul_le_mul_of_nonneg_right hKb_ftc (by positivity)).trans (le_mul_of_one_le_right (by positivity) hsqP1)
      · obtain ⟨h1, h2⟩ := hM_hot x hxg.le
        have h1x4 : 1 + x ≤ 4 := by linarith only [hx.2]
        have h54_4 : (1 + x) ^ (5 / 4 : ℝ) ≤ 16 := by
          have h1' : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx.1]) (by norm_num)
          have h2' : (1 + x) ^ (2 : ℝ) = (1 + x) ^ 2 := by exact_mod_cast Real.rpow_natCast (1 + x) 2
          rw [h2'] at h1'
          exact h1'.trans (by nlinarith only [h1x4, hx.1])
        have hu1 : ‖ouRep ha₀ (M_col : X2Space a).1 x‖ ≤ 16 * C_pr * (a + 1) ^ k_pr := by
          have ha1' : ‖ouRep ha₀ (M_col : X2Space a).1 x‖ ≤ C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
            linarith only [h1, norm_nonneg ((x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x)]
          exact ha1'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hPs_negH_1 (by positivity))
            h54_4 (by positivity) (by positivity)).trans_eq (by ring))
        have hv1 : ‖ouRep ha₀ (M_col : X2Space a).2 x‖ ≤ 4 * C_pr * (a + 1) ^ k_pr :=
          h2.trans ((mul_le_mul_of_nonneg_left h1x4 (by positivity)).trans_eq (by ring))
        calc ‖ouRep ha₀ (M_col : X2Space a).1 x‖ + ‖ouRep ha₀ (M_col : X2Space a).2 x‖
            ≤ 20 * C_pr * (a + 1) ^ k_pr := by linarith only [hu1, hv1]
          _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * √P :=
              (mul_le_mul hKb_20Cpr hpow_kpr (by positivity) hKbase0).trans (le_mul_of_one_le_right (by positivity) hsqP1)
  refine ⟨(measurable_ite_Ici_k8b hM_c1).div_const (√P),
    (measurable_ite_Ici_k8b hM_c2).div_const (√P),
    IntegrableOn.congr_fun (hM_int.div_const P) (fun x hx => by
      simp only [le_of_lt (mem_Ioi.mp hx), ↓reduceIte]
      rw [div_pow, div_pow, Real.sq_sqrt hP0.le]; ring) measurableSet_Ioi,
    ?_, ?_, ?_, ?_⟩
  · have heq : ∫ x in Ioi 0, (((if 0 ≤ x then (ouRep ha₀ (M_col : X2Space a).1 x).re else 0) / √P) ^ 2 +
        ((if 0 ≤ x then (ouRep ha₀ (M_col : X2Space a).2 x).re else 0) / √P) ^ 2) * gw a x =
        (∫ x in Ioi 0, ((ouRep ha₀ (M_col : X2Space a).1 x).re ^ 2 +
          (ouRep ha₀ (M_col : X2Space a).2 x).re ^ 2) * gw a x) / P := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp only [le_of_lt (mem_Ioi.mp hx), ↓reduceIte]
        rw [div_pow, div_pow, Real.sq_sqrt hP0.le]; ring
    rw [heq, Real.sqrt_div' _ hP0.le, hP_neghalf, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg P)
    calc √(∫ x in Ioi 0, ((ouRep ha₀ (M_col : X2Space a).1 x).re ^ 2 +
            (ouRep ha₀ (M_col : X2Space a).2 x).re ^ 2) * gw a x)
        ≤ √2 * ‖(M_col : X2Space a)‖ := hM_L2
      _ ≤ 2 * (C_pr * (a + 1) ^ k_pr) := mul_le_mul hs2 hM_n (norm_nonneg _) zero_le_two
      _ = (2 * C_pr) * (a + 1) ^ k_pr := by ring
      _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) := mul_le_mul (by linarith only [hKb_20Cpr, hCpr0]) hpow_kpr (by positivity) hKbase0
  · intro x hx
    refine (modal_vec_le _ _).trans ?_
    simp only [hx.1, ↓reduceIte, abs_div, abs_of_pos (Real.sqrt_pos.mpr hP0), ← add_div]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hP0)]; exact hM_cpt_bd x hx
  · intro x hx0 hxc
    simp only [hx0, ↓reduceIte, abs_div, abs_of_pos (Real.sqrt_pos.mpr hP0)]
    have h1 := (hM_hot x (hxg_le_cut.trans hxc)).1
    have h2 : |(ouRep ha₀ (M_col : X2Space a).1 x).re| ≤
        C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
      have hre := Complex.abs_re_le_norm (ouRep ha₀ (M_col : X2Space a).1 x)
      linarith only [h1, hre, norm_nonneg ((x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x)]
    have hJ54 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ J :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by linarith only [hJ])
    calc |(ouRep ha₀ (M_col : X2Space a).1 x).re| / √P
        ≤ C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) :=
          (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr hP1)).trans h2
      _ ≤ C_pr * (a + 1) ^ k_pr * ((2 : ℝ) ^ H * P ^ (-H)) * (1 + x) ^ J :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPs_H (by positivity)) hJ54 (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ H * C_pr) * (a + 1) ^ k_pr * P ^ (-H) * (1 + x) ^ J := by ring
      _ ≤ K_base * (1 + a) ^ (k_tot : ℝ) * P ^ (-H) * (1 + x) ^ J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hKb_2H_Cpr hpow_kpr (by positivity) hKbase0) (Real.rpow_nonneg hP0.le _)) (by positivity)
  · intro x hx0
    rcases le_or_gt x 3 with hx3 | hx3
    · have h1x2 : 1 ≤ (1 + x) ^ (2 : ℝ) := Real.one_le_rpow (by linarith only [hx0]) (by norm_num)
      refine (modal_vec_le _ _).trans ?_
      simp only [hx0, ↓reduceIte, abs_div, abs_of_pos (Real.sqrt_pos.mpr hP0), ← add_div]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hP0)]
      exact (hM_cpt_bd x ⟨hx0, hx3⟩).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) h1x2) (Real.sqrt_nonneg P))
    · have hxg : xof Ps innerC0 (K_g * Real.log Ps) ≤ x := by linarith only [hxg32, hx3]
      obtain ⟨h1, h2⟩ := hM_hot x hxg
      refine (modal_vec_le _ _).trans ?_
      simp only [hx0, ↓reduceIte, abs_div, abs_of_pos (Real.sqrt_pos.mpr hP0), ← add_div]
      have h54_2 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by norm_num)
      have h1_2 : 1 + x ≤ (1 + x) ^ (2 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0] : (1 : ℝ) ≤ 1 + x) (by norm_num : (1 : ℝ) ≤ 2)
      have hu1 : |(ouRep ha₀ (M_col : X2Space a).1 x).re| ≤ C_pr * (a + 1) ^ k_pr * (1 + x) ^ (2 : ℝ) := by
        have hle : |(ouRep ha₀ (M_col : X2Space a).1 x).re| ≤
            C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
          have hre := Complex.abs_re_le_norm (ouRep ha₀ (M_col : X2Space a).1 x)
          linarith only [h1, hre, norm_nonneg ((x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x)]
        exact hle.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hPs_negH_1 (by positivity))
          h54_2 (by positivity) (by positivity)).trans_eq (by ring))
      have hv1 : |(ouRep ha₀ (M_col : X2Space a).2 x).re| ≤ C_pr * (a + 1) ^ k_pr * (1 + x) ^ (2 : ℝ) :=
        ((Complex.abs_re_le_norm _).trans h2).trans (mul_le_mul_of_nonneg_left h1_2 (by positivity))
      have hdiv : (|(ouRep ha₀ (M_col : X2Space a).1 x).re| +
          |(ouRep ha₀ (M_col : X2Space a).2 x).re|) / √P ≤ 2 * C_pr * (a + 1) ^ k_pr * (1 + x) ^ (2 : ℝ) :=
        (div_le_self (by positivity) (Real.one_le_sqrt.mpr hP1)).trans (by linarith only [hu1, hv1])
      exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hKb_20Cpr, hCpr0]) hpow_kpr (by positivity) hKbase0) (by positivity))

/-- Standard smooth-enough compactly supported bump on `[-1, 1]` with nonzero `innerTheta'` pairing. -/
lemma k8_exists_bump_witness :
    ∃ bump : ℝ → ℝ, Continuous bump ∧ (∀ η, 1 ≤ |η| → bump η = 0) ∧
      ∫ η, bump η * deriv innerTheta η ≠ 0 := by
  let bump : ℝ → ℝ := fun η => if |η| < 1 then (1 - η ^ 2) ^ 2 else 0
  have hbump_cont : Continuous bump := by
    have h1 : ∀ η, HasDerivAt bump (if |η| < 1 then -4 * η * (1 - η ^ 2) else 0) η := fun η => by
      rcases lt_trichotomy |η| 1 with hlt | heq | hgt
      · have hnhds : {t : ℝ | |t| < 1} ∈ 𝓝 η := (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
        have hev : bump =ᶠ[𝓝 η] fun t => (1 - t ^ 2) ^ 2 := by
          filter_upwards [hnhds] with t ht; simp only [bump, ht, ↓reduceIte]
        have h1' : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * η)) η := by
          simpa using (hasDerivAt_const η (1 : ℝ)).fun_sub (hasDerivAt_pow 2 η)
        have hd : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2) (-4 * η * (1 - η ^ 2)) η :=
          (h1'.pow 2).congr_deriv (by ring)
        simp only [hlt, ↓reduceIte]; exact hd.congr_of_eventuallyEq hev
      · simp only [not_lt.mpr heq.ge, ↓reduceIte]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hsq : η ^ 2 = 1 := by have := sq_abs η; rw [heq, one_pow] at this; exact this.symm
        have hval : bump η = 0 := by simp only [bump, not_lt.mpr heq.ge, ↓reduceIte]
        refine squeeze_zero_norm' (a := fun t : ℝ => 9 * |t|) ?_ (by
          have ht0 : Tendsto (fun t : ℝ => 9 * |t|) (𝓝[≠] 0) (𝓝 (9 * |(0 : ℝ)|)) :=
            ((continuous_const.mul continuous_abs).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          simpa using ht0)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        rw [hval, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        dsimp only [bump]
        split_ifs with hlt
        · have hdiff : 1 - (η + t) ^ 2 = -(2 * η * t + t ^ 2) := by linear_combination -hsq
          rw [hdiff, neg_sq, abs_of_nonneg (a := (2 * η * t + t ^ 2) ^ 2) (sq_nonneg _)]
          have habs : |2 * η * t + t ^ 2| ≤ 3 * |t| := by
            calc |2 * η * t + t ^ 2| ≤ |2 * η * t| + |t ^ 2| := abs_add_le _ _
              _ = 2 * |η| * |t| + |t| * |t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, sq]
              _ = 2 * |t| + |t| * |t| := by rw [heq, mul_one]
              _ ≤ 2 * |t| + 1 * |t| := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))
              _ = 3 * |t| := by ring
          rcases eq_or_ne t 0 with rfl | ht0
          · simp
          · calc |t|⁻¹ * (2 * η * t + t ^ 2) ^ 2
                ≤ |t|⁻¹ * (3 * |t|) ^ 2 := by
                  rw [← sq_abs (2 * η * t + t ^ 2)]
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 2) (inv_nonneg.mpr (abs_nonneg _))
              _ = 9 * |t| := by field_simp [abs_ne_zero.mpr ht0]; ring
        · simp
      · have hnhds : {t : ℝ | 1 < |t|} ∈ 𝓝 η := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
        have hev : bump =ᶠ[𝓝 η] fun _ => (0 : ℝ) := by
          filter_upwards [hnhds] with t ht; simp only [bump, not_lt.mpr ht.le, ↓reduceIte]
        simp only [not_lt.mpr hgt.le, ↓reduceIte]
        exact (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq hev
    exact continuous_iff_continuousAt.mpr fun η => (h1 η).continuousAt
  have hbump_supp : ∀ η, 1 ≤ |η| → bump η = 0 := fun η hη => by simp only [bump, not_lt.mpr hη, ↓reduceIte]
  have hbump_int : ∫ η, bump η * deriv innerTheta η ≠ 0 := by
    have hneg : (fun η => -(bump η * deriv innerTheta η)) = fun η => bump η * Real.sqrt (innerF (innerTheta η)) := by
      ext η; rw [(hasDerivAt_innerTheta η).deriv]; ring
    have hc : Continuous (fun η => bump η * Real.sqrt (innerF (innerTheta η))) :=
      hbump_cont.mul (Real.continuous_sqrt.comp (continuous_innerF.comp continuous_innerTheta))
    have hcs : HasCompactSupport (fun η => bump η * Real.sqrt (innerF (innerTheta η))) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun η hη => by
        by_contra hnot; simp only [mem_Icc, not_and_or, not_le] at hnot
        have habs : 1 ≤ |η| := by rcases hnot with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
        exact Function.mem_support.mp hη (by rw [hbump_supp η habs, zero_mul])
    have hpos : 0 < ∫ η, bump η * Real.sqrt (innerF (innerTheta η)) :=
      (integral_pos_iff_support_of_nonneg (fun η => mul_nonneg (by dsimp only [bump]; split_ifs <;> positivity) (Real.sqrt_nonneg _))
        (hc.integrable_of_hasCompactSupport hcs)).mpr
        (hc.isOpen_support.measure_pos _ ⟨0, by
          change bump 0 * Real.sqrt (innerF (innerTheta 0)) ≠ 0
          have hb0 : bump 0 = 1 := by dsimp only [bump]; norm_num
          rw [hb0, one_mul]; exact (Real.sqrt_pos.mpr (innerF_pos (innerTheta_pos 0))).ne'⟩)
    intro h0; have : ∫ η, -(bump η * deriv innerTheta η) = 0 := by rw [integral_neg, h0, neg_zero]
    rw [hneg] at this; linarith
  exact ⟨bump, hbump_cont, hbump_supp, hbump_int⟩

/-- Helper: transfer `ContinuousOn (Ici 0)` and `OwnSourceEnvelope` across equal real functions. -/
lemma k8_transfer_src_pair {a P c0 H J Kin α q0 K0 m0 : ℝ} {f1 f2 g1 g2 h1 h2 : ℝ → ℝ}
    (h1eq : ∀ x, g1 x = if 0 ≤ x then h1 x else 0)
    (h2eq : ∀ x, g2 x = if 0 ≤ x then h2 x else 0)
    (hf1 : ∀ x, f1 x = g1 x / (P ^ α)) (hf2 : ∀ x, f2 x = g2 x / (P ^ α))
    (hc1 : ContinuousOn h1 (Ici 0)) (hc2 : ContinuousOn h2 (Ici 0))
    (henv : OwnSourceEnvelope a P c0 H J Kin α q0 K0 m0
      (fun x => (if 0 ≤ x then h1 x else 0) / P ^ α) (fun x => (if 0 ≤ x then h2 x else 0) / P ^ α)) :
    ContinuousOn g1 (Ici 0) ∧ ContinuousOn g2 (Ici 0) ∧
    OwnSourceEnvelope a P c0 H J Kin α q0 K0 m0 f1 f2 := by
  have he1 : f1 = fun x => (if 0 ≤ x then h1 x else 0) / P ^ α := funext fun x => by rw [hf1 x, h1eq x]
  have he2 : f2 = fun x => (if 0 ≤ x then h2 x else 0) / P ^ α := funext fun x => by rw [hf2 x, h2eq x]
  exact ⟨hc1.congr fun x hx => by rw [h1eq x, ite_eq_left (mem_Ici.mp hx)],
    hc2.congr fun x hx => by rw [h2eq x, ite_eq_left (mem_Ici.mp hx)], he1 ▸ he2 ▸ henv⟩

end ModalBuilders

end ThermoBlowup.Actual
