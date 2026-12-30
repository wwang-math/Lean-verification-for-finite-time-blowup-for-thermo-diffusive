/-
Copyright (c) 2026. All rights reserved.

# The exterior Birman–Schwinger bound (`innerfinitev4:contours`, `fasttransferv4`)

**The kernel bound for a sandwiched operator** (`schur_norm_kernel`). If the column representers of
`𝒦` lie in the form domain with conjugated kernel `|K̂(x, y)| ≤ K₀`, then for a bounded multiplier
`√r` with `∫_0^∞ r < ∞`: `‖√r𝒦√r‖ ≤ K₀∫_0^∞ r`. Indeed
`⟨g, √r𝒦√rh⟩ = ⟨𝒦*√rg, √rh⟩ = ∫_y \overline{(𝒦*√rg)^(y)} √r(y)ĥ(y)dy`, the inner value is
`∫_x \overline{K̂(x, y)} √r(x)ĝ(x)dx`, and `∫√r|ĝ| ≤ (∫r)^{1/2}‖g‖` (Cauchy–Schwarz); no Fubini or
Hilbert–Schmidt theory is needed.

**The exterior bound** (`exterior_schur_bound`, `exterior_neumann`). On `greenV4:region` the bracket
kernel bound of `green_bracket_kernel` gives
`‖S_z‖ ≤ (A₀ + ‖E‖_∞B₀C₀)∫r`, `A₀ = (2¹⁹/R⁴)^{1/8}`, `B₀ = (48/R³)^{1/4}`, `C₀ = (4608/R³)^{1/4}`,
i.e. `‖S_z‖ ≤ C(P/√R + P³/R^{3/2})` for `‖E‖_∞ ≤ CP²`, `∫r ≤ CP`; when this is `≤ 1/2`,
`‖(I - S_z)⁻¹‖ ≤ 2` (Neumann series), and with `fast_ordinary_resolvent`
`‖(z - 𝓛)⁻¹‖ ≤ 98/R + 9024‖r‖_∞/R²` (`exterior_resolvent`).
-/
import ThermoBlowup.FastOrdinary

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

section SchurNorm

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma ae_restrict_of_ae_ouMeasure {P : ℝ → Prop} (h : ∀ᵐ x ∂(ouMeasure a), P x) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), P x := by
  have h' : ∀ᵐ x ∂((volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (ouW a x))),
      P x := h
  rw [ae_withDensity_iff (measurable_ouDensity a)] at h'
  filter_upwards [h'] with x hx
  exact hx (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ouW_pos a x)

lemma exp_quarter_sq (a x : ℝ) : Real.exp (-(a * x ^ 2) / 4) ^ 2 = ouW a x := by
  rw [ouW, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- `∫_0^∞ (√m|g|)² = ‖g‖²`. -/
lemma conj_sq_integral (g : 𝓗) :
    IntegrableOn (fun x => (Real.exp (-(a * x ^ 2) / 4) * ‖g x‖) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, (Real.exp (-(a * x ^ 2) / 4) * ‖g x‖) ^ 2 = ‖g‖ ^ 2 := by
  have hint : Integrable (fun x => ‖g x‖ ^ 2) (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have e : (fun x => (Real.exp (-(a * x ^ 2) / 4) * ‖g x‖) ^ 2) =
      fun x => ouW a x * ‖g x‖ ^ 2 := by
    funext x; rw [mul_pow, exp_quarter_sq]
  refine ⟨?_, ?_⟩
  · rw [e]
    have h := hint
    unfold ouMeasure at h
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    show ‖g x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal = ouW a x * ‖g x‖ ^ 2
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, mul_comm]
  · rw [e, norm_sq_eq_integral, integral_ouMeasure]
    simp only [smul_eq_mul]

/-- **The weighted `L¹` bound** `∫_0^∞|√m (√rg)| ≤ (∫r)^{1/2}‖g‖` (Cauchy–Schwarz). -/
lemma sr_l1_bound (sr : Mult) (hr : IntegrableOn (fun x => sr.f x ^ 2) (Ioi 0)) (g : 𝓗) :
    IntegrableOn (fun x => ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op g : 𝓗) x‖) (Ioi 0) ∧
      ∫ x in Ioi 0, ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op g : 𝓗) x‖ ≤
        √(∫ x in Ioi 0, sr.f x ^ 2) * ‖g‖ := by
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op g : 𝓗) x‖ =
        |sr.f x| * (Real.exp (-(a * x ^ 2) / 4) * ‖g x‖) := by
    filter_upwards [ae_restrict_of_ae_ouMeasure (sr.op_ae g)] with x hx
    rw [hx, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    ring
  obtain ⟨hgi, hgv⟩ := conj_sq_integral g
  have hgmeas : StronglyMeasurable (g : ℝ → ℂ) := Lp.stronglyMeasurable g
  have hfm : AEStronglyMeasurable (fun x => |sr.f x|) (volume.restrict (Ioi 0)) :=
    (continuous_abs.measurable.comp sr.meas).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun x => Real.exp (-(a * x ^ 2) / 4) * ‖g x‖)
      (volume.restrict (Ioi 0)) := by
    have h1 : Measurable fun x : ℝ => Real.exp (-(a * x ^ 2) / 4) := by fun_prop
    exact (h1.mul hgmeas.measurable.norm).aestronglyMeasurable
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hf2 : MemLp (fun x => |sr.f x|) (ENNReal.ofReal 2) (volume.restrict (Ioi 0)) := by
    rw [h2, memLp_two_iff_integrable_sq hfm]
    exact hr.congr (ae_of_all _ fun x => (sq_abs (sr.f x)).symm)
  have hg2 : MemLp (fun x => Real.exp (-(a * x ^ 2) / 4) * ‖g x‖) (ENNReal.ofReal 2)
      (volume.restrict (Ioi 0)) := by
    rw [h2, memLp_two_iff_integrable_sq hgm]; exact hgi
  have hprod : IntegrableOn (fun x => |sr.f x| * (Real.exp (-(a * x ^ 2) / 4) * ‖g x‖))
      (Ioi 0) := by
    refine Integrable.mono' ((hr.add hgi).div_const 2) (hfm.mul hgm) (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ |sr.f x| * (Real.exp (-(a * x ^ 2) / 4) * ‖g x‖) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    show |sr.f x| * (Real.exp (-(a * x ^ 2) / 4) * ‖g x‖) ≤
      (sr.f x ^ 2 + (Real.exp (-(a * x ^ 2) / 4) * ‖g x‖) ^ 2) / 2
    nlinarith [sq_nonneg (|sr.f x| - Real.exp (-(a * x ^ 2) / 4) * ‖g x‖), sq_abs (sr.f x)]
  refine ⟨hprod.congr (hae.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hae]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => abs_nonneg _)
    (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hf2 hg2
  refine hH.trans (le_of_eq ?_)
  simp only [Real.rpow_two, sq_abs]
  rw [hgv, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- **The kernel bound for a sandwiched operator**: `‖√r𝒦√r‖ ≤ K₀∫_0^∞r`. -/
theorem schur_norm_kernel (ha : 0 < a) (sr : Mult) (𝒦 : 𝓗 →L[ℂ] 𝓗)
    (hKf : ∀ g, ContinuousLinearMap.adjoint 𝒦 g ∈ formDomain ha) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hJ : ∀ y, 0 ≤ y → ∃ J : 𝓗, J ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint 𝒦 g) y = inner ℂ J g) ∧
      ∀ x, 0 ≤ x → ‖conjRep ha J x‖ ≤ K₀)
    (hr : IntegrableOn (fun x => sr.f x ^ 2) (Ioi 0)) :
    ‖(sr.op : 𝓗 →L[ℂ] 𝓗).comp (𝒦.comp sr.op)‖ ≤ K₀ * ∫ x in Ioi 0, sr.f x ^ 2 := by
  set Rm := ∫ x in Ioi 0, sr.f x ^ 2 with hRm
  have hRm0 : 0 ≤ Rm := setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  set N : 𝓗 → ℝ := fun g => ∫ x in Ioi 0, ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op g : 𝓗) x‖
    with hNdef
  have hN : ∀ g, N g ≤ √Rm * ‖g‖ := fun g => (sr_l1_bound sr hr g).2
  have hNi : ∀ g, IntegrableOn
      (fun x => ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op g : 𝓗) x‖) (Ioi 0) :=
    fun g => (sr_l1_bound sr hr g).1
  -- the column values
  have hcol : ∀ g y, 0 < y → ‖conjRep ha (ContinuousLinearMap.adjoint 𝒦 (sr.op g)) y‖ ≤
      K₀ * N g := by
    intro g y hy
    obtain ⟨J, hJf, hJg, hJb⟩ := hJ y hy.le
    rw [hJg, inner_eq_integral_conjRep ha hJf]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [hNdef, ← integral_const_mul]
    refine setIntegral_mono_on ?_ ((hNi g).const_mul K₀) measurableSet_Ioi fun x hx => ?_
    · refine Integrable.mono' ((hNi g).const_mul K₀) ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun x => conj (conjRep ha J x))
            (volume.restrict (Ioi 0)) := by
          refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
          exact (Complex.continuous_conj.comp_continuousOn
            ((conjRep_continuousOn ha hJf).mono Ioi_subset_Ici_self))
        have hm2 : AEStronglyMeasurable
            (fun x => (Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op g : 𝓗) x)
            (volume.restrict (Ioi 0)) := by
          have h1 : Continuous fun x : ℝ => (Real.exp (-(a * x ^ 2) / 4) : ℂ) := by fun_prop
          exact h1.aestronglyMeasurable.mul
            (Lp.stronglyMeasurable (sr.op g : 𝓗)).aestronglyMeasurable
        exact (hm1.mul hm2).norm
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
        rw [norm_norm, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hJb x (le_of_lt hx)) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hJb x (le_of_lt hx)) (norm_nonneg _)
  -- the pairing
  have key : ∀ g h, ‖inner ℂ g ((sr.op : 𝓗 →L[ℂ] 𝓗).comp (𝒦.comp sr.op) h)‖ ≤
      K₀ * Rm * ‖g‖ * ‖h‖ := by
    intro g h
    have e1 : inner ℂ g ((sr.op : 𝓗 →L[ℂ] 𝓗).comp (𝒦.comp sr.op) h) =
        inner ℂ (ContinuousLinearMap.adjoint 𝒦 (sr.op g)) (sr.op h) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Mult.op, inner_mulOp,
        ContinuousLinearMap.adjoint_inner_left]
    rw [e1, inner_eq_integral_conjRep ha (hKf _)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hb : ∀ x ∈ Ioi (0 : ℝ),
        ‖conj (conjRep ha (ContinuousLinearMap.adjoint 𝒦 (sr.op g)) x) *
          ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op h : 𝓗) x)‖ ≤
        K₀ * N g * ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op h : 𝓗) x‖ := by
      intro x hx
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hcol g x hx) (norm_nonneg _)
    have hint : IntegrableOn
        (fun x => K₀ * N g * ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op h : 𝓗) x‖) (Ioi 0) :=
      (hNi h).const_mul _
    calc ∫ x in Ioi 0, ‖conj (conjRep ha (ContinuousLinearMap.adjoint 𝒦 (sr.op g)) x) *
          ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op h : 𝓗) x)‖
        ≤ ∫ x in Ioi 0, K₀ * N g * ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op h : 𝓗) x‖ := by
          refine setIntegral_mono_on ?_ hint measurableSet_Ioi hb
          refine Integrable.mono' hint ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
          · have hw := hKf (sr.op g)
            have hm1 : AEStronglyMeasurable
                (fun x => conj (conjRep ha (ContinuousLinearMap.adjoint 𝒦 (sr.op g)) x))
                (volume.restrict (Ioi 0)) :=
              ContinuousOn.aestronglyMeasurable (Complex.continuous_conj.comp_continuousOn
                ((conjRep_continuousOn ha hw).mono Ioi_subset_Ici_self)) measurableSet_Ioi
            have hm2 : AEStronglyMeasurable
                (fun x => (Real.exp (-(a * x ^ 2) / 4) : ℂ) * (sr.op h : 𝓗) x)
                (volume.restrict (Ioi 0)) := by
              have h1 : Continuous fun x : ℝ => (Real.exp (-(a * x ^ 2) / 4) : ℂ) := by fun_prop
              exact h1.aestronglyMeasurable.mul
                (Lp.stronglyMeasurable (sr.op h : 𝓗)).aestronglyMeasurable
            exact (hm1.mul hm2).norm
          · rw [norm_norm]; exact hb x hx
      _ = K₀ * N g * N h := by rw [integral_const_mul]
      _ ≤ K₀ * (√Rm * ‖g‖) * (√Rm * ‖h‖) := by
          have hNg0 : 0 ≤ N g := integral_nonneg fun x => norm_nonneg _
          have hNh0 : 0 ≤ N h := integral_nonneg fun x => norm_nonneg _
          gcongr
          · exact hN g
          · exact hN h
      _ = K₀ * Rm * ‖g‖ * ‖h‖ := by
          rw [show K₀ * (√Rm * ‖g‖) * (√Rm * ‖h‖) = K₀ * (√Rm * √Rm) * ‖g‖ * ‖h‖ by ring,
            Real.mul_self_sqrt hRm0]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  set T := (sr.op : 𝓗 →L[ℂ] 𝓗).comp (𝒦.comp sr.op) with hT
  have h1 : ‖inner ℂ (T h) (T h)‖ ≤ K₀ * Rm * ‖T h‖ * ‖h‖ := key (T h) h
  rw [inner_self_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  rcases (norm_nonneg (T h)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have h2 : ‖T h‖ * ‖T h‖ ≤ (K₀ * Rm * ‖h‖) * ‖T h‖ := by nlinarith only [h1]
    exact le_of_mul_le_mul_right h2 hpos

end SchurNorm

section Exterior

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma le_root4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 4 ≤ t) : x ≤ √(√t) := by
  have e : (√(√t)) ^ 4 = t := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt ht]
  rw [← e] at h
  exact (pow_le_pow_iff_left₀ hx (Real.sqrt_nonneg _) (by norm_num)).mp h

lemma le_root8 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 8 ≤ t) : x ≤ √(√(√t)) := by
  have e : (√(√(√t))) ^ 8 = t := by
    rw [show (8 : ℕ) = 2 * 2 * 2 from rfl, pow_mul, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ht]
  rw [← e] at h
  exact (pow_le_pow_iff_left₀ hx (Real.sqrt_nonneg _) (by norm_num)).mp h

/-- **The Neumann inverse**: `‖S‖ ≤ 1/2` gives a two-sided inverse of `I - S` of norm `≤ 2`. -/
lemma neumann_inverse (S : 𝓗 →L[ℂ] 𝓗) (hS : ‖S‖ ≤ 1 / 2) :
    ∃ W : 𝓗 →L[ℂ] 𝓗, ‖W‖ ≤ 2 ∧ (∀ h, W h - S (W h) = h) ∧ ∀ h, W (h - S h) = h := by
  have h1 : ‖S‖ < 1 := by linarith
  refine ⟨∑' n : ℕ, S ^ n, ?_, fun h => ?_, fun h => ?_⟩
  · refine (tsum_geometric_le_of_norm_lt_one S h1).trans ?_
    have hn1 : ‖(1 : 𝓗 →L[ℂ] 𝓗)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    have h2 : (1 - ‖S‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  · have := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T h) (mul_neg_geom_series S h1)
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] using this
  · have := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T h) (geom_series_mul_neg S h1)
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, map_sub] using this

variable {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The exterior Birman–Schwinger bound on `greenV4:region`** (Corollary `innerfinitev4:contours`,
second part): `‖√r𝒦_z√r‖ ≤ (A₀ + ‖E‖_∞B₀C₀)∫_0^∞r` with `A₀ = (2¹⁹/R⁴)^{1/8}`,
`B₀ = (48/R³)^{1/4}`, `C₀ = (4608/R³)^{1/4}`. -/
theorem green_schur_bound (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (h4a : 4 * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗) (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) (E : ℝ → ℝ) (hE : Measurable E) {KE : ℝ}
    (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE) (sr : Mult)
    (hr : IntegrableOn (fun x => sr.f x ^ 2) (Ioi 0)) :
    ‖(sr.op : 𝓗 →L[ℂ] 𝓗).comp ((freeResolvent ha hz8 hz0 -
        (freeResolvent ha hz8 hz0).comp ((mulOp E hE hKE0 hKE).comp Φ)).comp sr.op)‖ ≤
      (√(√(√(2 ^ 19 / ‖z‖ ^ 4))) + KE * √(√(48 / ‖z‖ ^ 3)) * √(√(4608 / ‖z‖ ^ 3))) *
        ∫ x in Ioi 0, sr.f x ^ 2 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have haR : a ≤ ‖z‖ := by linarith
  set Γ := freeResolvent ha hz8 hz0 with hΓdef
  set M := mulOp (μ := ouMeasure a) E hE hKE0 hKE with hMdef
  obtain ⟨hΦadj, -, -⟩ := green_adjoint_dual hVμ hμa hc hzre hzR Φ hm hΦ
  have hΓadj : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := by
    intro g; rw [hΓdef, adjoint_freeResolvent]; exact freeResolvent_mem_ouDomain ha _ _ g
  have hadj : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g =
      ContinuousLinearMap.adjoint Γ g -
        ContinuousLinearMap.adjoint Φ (M (ContinuousLinearMap.adjoint Γ g)) := by
    intro g
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ,
      ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, ← inner_mulOp]
  have hKf : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g ∈ formDomain ha := by
    intro g
    rw [hadj]
    exact mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).sub_mem (hΓadj g) (hΦadj _)⟩
  have hA : (0 : ℝ) ≤ 2 ^ 19 / ‖z‖ ^ 4 := by positivity
  have hB : (0 : ℝ) ≤ 48 / ‖z‖ ^ 3 := by positivity
  have hC : (0 : ℝ) ≤ 4608 / ‖z‖ ^ 3 := by positivity
  have hB4 : 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ≤ 48 / ‖z‖ ^ 3 := by
    have h2 : 32 * a / ‖z‖ ^ 4 ≤ 32 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 32 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e2 : (48 : ℝ) / ‖z‖ ^ 3 = 16 / ‖z‖ ^ 3 + 32 / ‖z‖ ^ 3 := by ring
    rw [e2]; linarith
  have hC4 : 4096 / ‖z‖ ^ 3 + 512 * a / ‖z‖ ^ 4 ≤ 4608 / ‖z‖ ^ 3 := by
    have h2 : 512 * a / ‖z‖ ^ 4 ≤ 512 / ‖z‖ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 512 * ‖z‖ ^ 3)
      nlinarith only [this]
    have e2 : (4608 : ℝ) / ‖z‖ ^ 3 = 4096 / ‖z‖ ^ 3 + 512 / ‖z‖ ^ 3 := by ring
    rw [e2]; linarith
  refine schur_norm_kernel ha sr (Γ - Γ.comp (M.comp Φ)) hKf (by positivity) (fun y hy => ?_) hr
  obtain ⟨J, hJf, hJg, hJb⟩ := green_bracket_kernel hVμ hμa hc hzre hzR hz8 hz0 h4a Φ hm hΦ E hE
    hKE0 hKE hy
  refine ⟨J, hJf, hJg, fun x hx => ?_⟩
  obtain ⟨A, B, C, hA0, hB0, hC0, hA8, hB4', hC4', hb⟩ := hJb x hx
  refine hb.trans ?_
  have h1 := le_root8 hA0 hA hA8
  have h2 := le_root4 hB0 hB (hB4'.trans hB4)
  have h3 := le_root4 hC0 hC (hC4'.trans hC4)
  have h4 : KE * B * C ≤ KE * √(√(48 / ‖z‖ ^ 3)) * √(√(4608 / ‖z‖ ^ 3)) := by
    gcongr
  linarith

/-- **The exterior resolvent** (Corollary `innerfinitev4:contours` and the exterior part of
Theorem `fasttransferv4:theorem`): for a coupled profile with `0 ≤ μ ≤ a`, on `Re z ≥ -ca`,
`R = |z| ≥ max((4c + 3)a, 4a)`, if `(A₀ + ‖E‖_∞B₀C₀)∫_0^∞r ≤ 1/2`, then `‖(I - S_z)⁻¹‖ ≤ 2` and
`z - 𝓛` is invertible with `‖(z - 𝓛)⁻¹‖ ≤ 98/R + 9024‖r‖_∞/R²`. -/
theorem exterior_resolvent (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ P.μ) (hμa : P.μ ≤ a) {c : ℝ} (hc0 : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (h4a : 4 * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗) (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - commonOp ha hν1 hν2 P.Vm.f P.Vm.meas P.Vm.K0 P.Vm.bound ⟨Φ g, hm g⟩ = g)
    (hr : IntegrableOn (fun x => ν⁻¹ * P.F x) (Ioi 0))
    (hsmall : (√(√(√(2 ^ 19 / ‖z‖ ^ 4))) + P.KE * √(√(48 / ‖z‖ ^ 3)) * √(√(4608 / ‖z‖ ^ 3))) *
      ∫ x in Ioi 0, ν⁻¹ * P.F x ≤ 1 / 2) :
    ∃ Rz : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗, ∃ hRm : ∀ g, Rz g ∈ (ouDomain ha).prod (ouDomain ha),
      (∀ g, z • Rz g - P.L ha hν1 hν2 ⟨Rz g, hRm g⟩ = g) ∧
      (∀ w : (ouDomain ha).prod (ouDomain ha), P.L ha hν1 hν2 w = z • (w : 𝓗 × 𝓗) →
        (w : 𝓗 × 𝓗) = 0) ∧
      ‖Rz‖ ≤ 98 / ‖z‖ + 9024 * (ν⁻¹ * P.KF) / ‖z‖ ^ 2 := by
  have hν : 0 < ν := by linarith
  have hVμ : ∀ x, P.Vm.f x ≤ P.μ := fun x => by
    show P.μ - P.E x ≤ P.μ
    linarith [P.hE0 x]
  have hsq : ∀ x, (P.Sr hν).f x ^ 2 = ν⁻¹ * P.F x := fun x =>
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (P.hF0 x))
  have hr' : IntegrableOn (fun x => (P.Sr hν).f x ^ 2) (Ioi 0) := by
    simp only [hsq]; exact hr
  have hS := green_schur_bound (hν1 := hν1) (hν2 := hν2) (hV := P.Vm.meas) (hK0 := P.Vm.K0)
    (hK := P.Vm.bound) hVμ hμa hc0 hzre hzR hz8 hz0 h4a Φ hm hΦ P.ME.f P.ME.meas P.ME.K0
    P.ME.bound (P.Sr hν) hr'
  simp only [hsq] at hS
  have hschur : schurOp (P.Sr hν) P.ME (freeResolvent ha hz8 hz0) Φ =
      ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗).comp ((freeResolvent ha hz8 hz0 -
        (freeResolvent ha hz8 hz0).comp ((mulOp P.ME.f P.ME.meas P.ME.K0 P.ME.bound).comp
          Φ)).comp (P.Sr hν).op) := by
    ext h : 1
    rw [schurOp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    rfl
  have hSn : ‖schurOp (P.Sr hν) P.ME (freeResolvent ha hz8 hz0) Φ‖ ≤ 1 / 2 := by
    rw [hschur]; exact hS.trans hsmall
  obtain ⟨W, hWn, hW, hW'⟩ := neumann_inverse _ hSn
  obtain ⟨Rz, hRm, hsol, hinj, hRn⟩ := fast_ordinary_resolvent P ha hν1 hν2 hμ0 hμa hc0 hzre hzR
    hz8 hz0 Φ hm hΦ W hWn hW hW'
  refine ⟨Rz, hRm, hsol, hinj, hRn.trans (le_of_eq ?_)⟩
  ring

end Exterior

end ThermoBlowup
