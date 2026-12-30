/-
Copyright (c) 2026. All rights reserved.

# Track I, Part 1: `H²(ℝ)`, `𝓛_L`, and the scalar resolvents `G_Ω`, `R_Ω`

This file sets up the limiting operator on `L²(ℝ)²` of Section `innercountv4:section` (paper lines
4885–4922):
  `𝓛_L (φ, ψ) = (L⁻¹ (φ'' - qφ - Vψ), ψ'' + qφ + Vψ)`, `D(𝓛_L) = H²(ℝ)²`,
where `q = innerQ = e^{-ϑ}/2`, `V = thV = qϑ`, `w = √V`.

Main contents:
* `slitSqrt`: the principal square root `exp (log z / 2)` on `Complex.slitPlane = ℂ \ (-∞, 0]`,
  with `0 < (slitSqrt z).re`, `(slitSqrt z)^2 = z`, holomorphy, conjugation symmetry, and
  connectedness of `Complex.slitPlane`.
* `H2Domain : Submodule ℂ L2R` and `d2Op : H2Domain →ₗ[ℂ] L2R`: the classical Sobolev space
  `H²(ℝ)` of elements `u ∈ L²(ℝ)` having a `C¹` representative `f` with locally absolutely
  continuous derivative `f'` (`f'(b) - f'(a) = ∫_a^b f''`) and `f', f'' ∈ L²(ℝ)`. We prove
  uniqueness of `(f, f', f'')`, decay at `±∞`, and integration by parts `⟨u, ∂²v⟩ = -⟨u', v'⟩`.
* Bounded multiplication operators `qMult`, `vMult`, `wMult` and the linear operators `d2SubQ`
  (`∂² - q`) and `innerLin L` (`𝓛_L`).
* `GRes Ω = (Ω - ∂²)⁻¹` on `Complex.slitPlane`: constructed via the explicit kernel
  `(2k)⁻¹ e^{-k|x-y|}` (`k = slitSqrt Ω`), Schur `L²` bound `‖GRes Ω‖ ≤ (‖k‖ * k.re)⁻¹`,
  two-sided `IsResolventOn`, and holomorphy on `Complex.slitPlane`.
* `RRes z = (z - ∂² + q)⁻¹` on `Complex.slitPlane` (`ROmega L Ω = RRes (L * Ω)`): coercivity
  `‖ℓ‖ * ℓ.re * ‖u‖ ≤ ‖(ℓ² - ∂² + q)u‖`, existence via Neumann series at `z = 1` and
  open-and-closed continuation on `Complex.slitPlane`, two-sided `IsResolventOn`, holomorphy, and
  the resolvent identity `RRes z = GRes z * (1 - qMult * RRes z)`.
-/
import ThermoBlowup.ThresholdOp
import ThermoBlowup.InnerCountScalar
import ThermoBlowup.GreenScalar
import ThermoBlowup.RieszProj
import ThermoBlowup.BasisTrace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter Topology Complex Metric
open scoped InnerProductSpace ENNReal Real ComplexConjugate

namespace ThermoBlowup.InnerCount

/-- The complex Hilbert space `L²(ℝ)` with Lebesgue measure. -/
noncomputable abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

/-! ### Principal square root on `ℂ \ (-∞, 0]` -/

/-- The principal square root `exp (log z / 2)` on `Complex.slitPlane = ℂ \ (-∞, 0]`. -/
noncomputable def slitSqrt (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

lemma slitPlane_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : z ≠ 0 := by
  intro h
  rw [h, mem_slitPlane_iff] at hz
  simp at hz

lemma slitSqrt_sq {z : ℂ} (hz : z ∈ slitPlane) : slitSqrt z ^ 2 = z := by
  unfold slitSqrt
  rw [sq, ← Complex.exp_add]
  have e : Complex.log z / 2 + Complex.log z / 2 = Complex.log z := by ring
  rw [e, Complex.exp_log (slitPlane_ne_zero hz)]

lemma slitSqrt_re_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (slitSqrt z).re := by
  unfold slitSqrt
  rw [Complex.exp_re]
  have h1 : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have h2 : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  have him : (Complex.log z / 2).im = z.arg / 2 := by
    simp [Complex.div_ofNat_im, Complex.log_im]
  rw [him]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

lemma slitSqrt_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : slitSqrt z ≠ 0 := by
  intro h
  have := slitSqrt_re_pos hz
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

lemma sq_mem_slitPlane {k : ℂ} (hk : 0 < k.re) : k ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : k.im = 0
  · left
    rw [sq, Complex.mul_re, him]
    nlinarith
  · right
    rw [sq, Complex.mul_im]
    have : k.re * k.im + k.im * k.re = 2 * k.re * k.im := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hk.ne') him

lemma slitSqrt_sq_cancel {k : ℂ} (hk : 0 < k.re) : slitSqrt (k ^ 2) = k := by
  have hsq : slitSqrt (k ^ 2) ^ 2 = k ^ 2 := slitSqrt_sq (sq_mem_slitPlane hk)
  have hfac : (slitSqrt (k ^ 2) - k) * (slitSqrt (k ^ 2) + k) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hre := slitSqrt_re_pos (sq_mem_slitPlane hk)
    have hsum : (slitSqrt (k ^ 2) + k).re = 0 := by rw [h, Complex.zero_re]
    rw [Complex.add_re] at hsum
    linarith

lemma hasDerivAt_slitSqrt {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt slitSqrt (1 / (2 * slitSqrt z)) z := by
  have h1 : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log hz
  have h2 : HasDerivAt (fun w => Complex.log w / 2) (z⁻¹ / 2) z := h1.div_const 2
  have h3 : HasDerivAt slitSqrt (Complex.exp (Complex.log z / 2) * (z⁻¹ / 2)) z := h2.cexp
  refine h3.congr_deriv ?_
  have hsq := slitSqrt_sq hz
  have hne := slitSqrt_ne_zero hz
  have hz0 := slitPlane_ne_zero hz
  change slitSqrt z * (z⁻¹ / 2) = 1 / (2 * slitSqrt z)
  calc slitSqrt z * (z⁻¹ / 2) = slitSqrt z / (2 * z) := by ring
    _ = slitSqrt z / (2 * slitSqrt z ^ 2) := by rw [hsq]
    _ = 1 / (2 * slitSqrt z) := by field_simp

lemma differentiableOn_slitSqrt : DifferentiableOn ℂ slitSqrt slitPlane := fun _ hz =>
  (hasDerivAt_slitSqrt hz).differentiableAt.differentiableWithinAt

lemma continuousOn_slitSqrt : ContinuousOn slitSqrt slitPlane :=
  differentiableOn_slitSqrt.continuousOn

lemma slitSqrt_conj {z : ℂ} (hz : z ∈ slitPlane) : slitSqrt (conj z) = conj (slitSqrt z) := by
  have hsq : (conj (slitSqrt z)) ^ 2 = conj z := by
    rw [← map_pow, slitSqrt_sq hz]
  have hre : 0 < (conj (slitSqrt z)).re := by
    rw [Complex.conj_re]; exact slitSqrt_re_pos hz
  rw [← hsq, slitSqrt_sq_cancel hre]

lemma slitSqrt_ofReal {r : ℝ} (hr : 0 < r) : slitSqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  have hre : 0 < ((Real.sqrt r : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr hr
  have hsq : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  rw [← hsq, slitSqrt_sq_cancel hre]

lemma mul_mem_slitPlane {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ slitPlane) :
    (r : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero]
  rcases hz with h | h
  · left; exact mul_pos hr h
  · right; exact mul_ne_zero hr.ne' h

lemma slitSqrt_mul_ofReal {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ slitPlane) :
    slitSqrt ((r : ℂ) * z) = (Real.sqrt r : ℂ) * slitSqrt z := by
  have hre : 0 < ((Real.sqrt r : ℝ) * slitSqrt z).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (Real.sqrt_pos.mpr hr) (slitSqrt_re_pos hz)
  have hsq : ((Real.sqrt r : ℝ) * slitSqrt z) ^ 2 = (r : ℂ) * z := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr.le, slitSqrt_sq hz]
  rw [← hsq, slitSqrt_sq_cancel hre]

lemma isConnected_slitPlane' : IsConnected slitPlane := by
  refine ⟨⟨1, by rw [mem_slitPlane_iff]; simp⟩, ?_⟩
  refine isPreconnected_iff_subset_of_disjoint_closed.mpr fun U V hU hV hsub hdisj => ?_
  have h1mem : (1 : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; simp
  have hseg : ∀ {a b : ℂ}, (∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ slitPlane) →
      (a ∈ U → b ∈ U) ∧ (a ∈ V → b ∈ V) := by
    intro a b hpath
    have hconn : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
    let γ : ℝ → ℂ := fun t => (1 - (t : ℂ)) * a + (t : ℂ) * b
    have hγc : Continuous γ := by fun_prop
    have hpre : IsPreconnected (γ '' Icc 0 1) := hconn.isPreconnected.image γ hγc.continuousOn
    have hsub' : γ '' Icc 0 1 ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩; exact hsub (hpath t ht)
    have hdisj' : γ '' Icc 0 1 ∩ (U ∩ V) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨t, ht, rfl⟩, hx2⟩
      exact Set.eq_empty_iff_forall_notMem.mp hdisj (γ t) ⟨hpath t ht, hx2⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre U V hU hV hsub' hdisj' with
      hU' | hV'
    · have ha : a ∈ U := hU' ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
      have hb : b ∈ U := hU' ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
      refine ⟨fun _ => hb, fun haV => ?_⟩
      exfalso
      exact Set.eq_empty_iff_forall_notMem.mp hdisj a
        ⟨by simpa [γ] using hpath 0 ⟨le_rfl, zero_le_one⟩, ha, haV⟩
    · have ha : a ∈ V := hV' ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
      have hb : b ∈ V := hV' ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
      refine ⟨fun haU => ?_, fun _ => hb⟩
      exfalso
      exact Set.eq_empty_iff_forall_notMem.mp hdisj a
        ⟨by simpa [γ] using hpath 0 ⟨le_rfl, zero_le_one⟩, haU, ha⟩
  have hreach : ∀ z ∈ slitPlane, (1 ∈ U → z ∈ U) ∧ (1 ∈ V → z ∈ V) := by
    intro z hz
    rw [mem_slitPlane_iff] at hz
    rcases hz with hre | him
    · refine hseg fun t ht => ?_
      rw [mem_slitPlane_iff]; left
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_one, sub_zero, zero_mul]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · linarith
      · have : 0 < t * z.re := mul_pos ht0' hre
        linarith
    · have h1 : (1 ∈ U → (1 : ℂ) + Complex.I * (z.im : ℂ) ∈ U) ∧
          (1 ∈ V → (1 : ℂ) + Complex.I * (z.im : ℂ) ∈ V) := hseg fun t _ => by
        rw [mem_slitPlane_iff]; left
        simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
          mul_zero, Complex.sub_im, Complex.one_im, Complex.add_im, zero_add]
        linarith
      have h2 : ((1 : ℂ) + Complex.I * (z.im : ℂ) ∈ U → z ∈ U) ∧
          ((1 : ℂ) + Complex.I * (z.im : ℂ) ∈ V → z ∈ V) := hseg fun t _ => by
        rw [mem_slitPlane_iff]; right
        simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.I_re,
          Complex.I_im, zero_mul, mul_zero, add_zero, sub_zero, zero_add, one_mul]
        have : (1 - t) * z.im + t * z.im = z.im := by ring
        rw [this]
        exact him
      exact ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  rcases hsub h1mem with h1U | h1V
  · left; exact fun z hz => (hreach z hz).1 h1U
  · right; exact fun z hz => (hreach z hz).2 h1V

/-! ### Locally absolutely continuous functions and integration by parts -/

/-- A function in `L²(ℝ)` is integrable on every compact interval `[a, b]`. -/
lemma memLp_two_integrableOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MemLp f 2 volume) (a b : ℝ) : IntegrableOn f (Icc a b) volume :=
  (hf.restrict (Icc a b)).integrable one_le_two

lemma memLp_two_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MemLp f 2 volume) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have h1 := memLp_two_integrableOn_Icc hf (min a b) (max a b)
  rw [intervalIntegrable_iff]
  exact h1.mono_set (by
    rw [uIoc_eq_union]
    intro x hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1.le, le_trans h2 (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) h1.le, le_trans h2 (le_max_left _ _)⟩)

/-- A real `L²` function whose integral over every interval vanishes is zero a.e. -/
lemma ae_eq_zero_of_forall_intervalIntegral_eq_zero_real {f : ℝ → ℝ}
    (hf : MemLp f 2 volume) (h0 : ∀ a b : ℝ, ∫ t in a..b, f t = 0) :
    f =ᵐ[volume] 0 := by
  set g : ℝ → ℝ := hf.aestronglyMeasurable.mk with hgdef
  have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg2 : MemLp g 2 volume := hf.ae_eq hfg
  have hIoc : ∀ a b : ℝ, a < b → ∫ t in Ioc a b, g t = 0 := by
    intro a b hab
    have h1 := h0 a b
    rw [intervalIntegral.integral_of_le hab.le] at h1
    rw [← integral_congr_ae (ae_restrict_of_ae hfg)]
    exact h1
  let gp : ℝ → ℝ := fun x => max (g x) 0
  let gm : ℝ → ℝ := fun x => max (-g x) 0
  have hgpm : Measurable gp := hgm.max measurable_const
  have hgmm : Measurable gm := hgm.neg.max measurable_const
  have hgp_nn : ∀ x, 0 ≤ gp x := fun x => le_max_right _ _
  have hgm_nn : ∀ x, 0 ≤ gm x := fun x => le_max_right _ _
  have hsub : ∀ x, gp x - gm x = g x := fun x => by
    simp only [gp, gm]
    rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hgp_int : ∀ a b, IntegrableOn gp (Icc a b) volume := fun a b => by
    refine (memLp_two_integrableOn_Icc hg2 a b).norm.mono' hgpm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hgp_nn x), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgm_int : ∀ a b, IntegrableOn gm (Icc a b) volume := fun a b => by
    refine (memLp_two_integrableOn_Icc hg2 a b).norm.mono' hgmm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hgm_nn x), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  set μp : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gp x)) with hμp
  set μm : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gm x)) with hμm
  have : IsLocallyFiniteMeasure μp := by
    refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [hμp, withDensity_apply _ measurableSet_Ioo]
    have hi := (hgp_int (x - 1) (x + 1)).mono_set Ioo_subset_Icc_self
    have hlt := hi.2
    refine lt_of_le_of_lt (lintegral_mono fun t => ?_) hlt
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hgp_nn t)]
  have hμeq : μp = μm := by
    refine Measure.ext_of_Ioc μp μm fun a b hab => ?_
    rw [hμp, hμm, withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc]
    have hip := (hgp_int a b).mono_set Ioc_subset_Icc_self
    have him := (hgm_int a b).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hip (Eventually.of_forall hgp_nn),
      ← ofReal_integral_eq_lintegral_ofReal him (Eventually.of_forall hgm_nn)]
    congr 1
    have hd := integral_sub hip him
    have : (fun t => gp t - gm t) = g := funext hsub
    rw [this, hIoc a b hab] at hd
    linarith
  have hgp_zero : ∀ n : ℕ, gp =ᵐ[volume.restrict (Icc (-(n : ℝ)) n)] 0 := by
    intro n
    set S : Set ℝ := Icc (-(n : ℝ)) n ∩ {x | 0 < g x} with hS
    have hSm : MeasurableSet S := measurableSet_Icc.inter (measurableSet_lt measurable_const hgm)
    have h1 : μp S = μm S := by rw [hμeq]
    rw [hμp, hμm, withDensity_apply _ hSm, withDensity_apply _ hSm] at h1
    have hzero : ∫⁻ x in S, ENNReal.ofReal (gm x) = 0 := by
      refine (lintegral_eq_zero_iff hgmm.ennreal_ofReal).mpr ?_
      filter_upwards [ae_restrict_mem hSm] with x hx
      have hx0 : 0 < g x := hx.2
      simp [gm, max_eq_right (by linarith : -g x ≤ 0)]
    rw [hzero] at h1
    have hae : ∀ᵐ x ∂volume, x ∈ S → ENNReal.ofReal (gp x) = 0 :=
      (ae_restrict_iff' hSm).mp ((lintegral_eq_zero_iff hgpm.ennreal_ofReal).mp h1)
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hae] with x hx hxI
    by_cases hgpos : 0 < g x
    · have h0' := hx ⟨hxI, hgpos⟩
      rw [ENNReal.ofReal_eq_zero] at h0'
      exact le_antisymm h0' (hgp_nn x)
    · push Not at hgpos
      simp [gp, max_eq_right hgpos]
  have hgm_zero : ∀ n : ℕ, gm =ᵐ[volume.restrict (Icc (-(n : ℝ)) n)] 0 := by
    intro n
    set S : Set ℝ := Icc (-(n : ℝ)) n ∩ {x | g x < 0} with hS
    have hSm : MeasurableSet S := measurableSet_Icc.inter (measurableSet_lt hgm measurable_const)
    have h1 : μp S = μm S := by rw [hμeq]
    rw [hμp, hμm, withDensity_apply _ hSm, withDensity_apply _ hSm] at h1
    have hzero : ∫⁻ x in S, ENNReal.ofReal (gp x) = 0 := by
      refine (lintegral_eq_zero_iff hgpm.ennreal_ofReal).mpr ?_
      filter_upwards [ae_restrict_mem hSm] with x hx
      have hx0 : g x < 0 := hx.2
      simp [gp, max_eq_right hx0.le]
    rw [hzero] at h1
    have hae : ∀ᵐ x ∂volume, x ∈ S → ENNReal.ofReal (gm x) = 0 :=
      (ae_restrict_iff' hSm).mp ((lintegral_eq_zero_iff hgmm.ennreal_ofReal).mp h1.symm)
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [hae] with x hx hxI
    by_cases hgneg : g x < 0
    · have h0' := hx ⟨hxI, hgneg⟩
      rw [ENNReal.ofReal_eq_zero] at h0'
      exact le_antisymm h0' (hgm_nn x)
    · push Not at hgneg
      simp [gm, max_eq_right (by linarith : -g x ≤ 0)]
  have hg_zero : g =ᵐ[volume] 0 := by
    have hall : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Icc (-(n : ℝ)) n → g x = 0 := by
      intro n
      have h1 := (ae_restrict_iff' measurableSet_Icc).mp (hgp_zero n)
      have h2 := (ae_restrict_iff' measurableSet_Icc).mp (hgm_zero n)
      filter_upwards [h1, h2] with x hx1 hx2 hxI
      have := hsub x
      rw [hx1 hxI, hx2 hxI, sub_self] at this
      exact this.symm
    filter_upwards [ae_all_iff.mpr hall] with x hx
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    have hxI : x ∈ Icc (-(n : ℝ)) n := by
      rw [mem_Icc]; exact abs_le.mp hn
    exact hx n hxI
  exact hfg.trans hg_zero

/-- A complex `L²` function whose integral over every interval vanishes is zero a.e. -/
lemma ae_eq_zero_of_forall_intervalIntegral_eq_zero {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (h0 : ∀ a b : ℝ, ∫ t in a..b, f t = 0) :
    f =ᵐ[volume] 0 := by
  have hre : (fun x => (f x).re) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_intervalIntegral_eq_zero_real hf.re fun a b => ?_
    have hi := memLp_two_intervalIntegrable hf a b
    have h1 := Complex.reCLM.intervalIntegral_comp_comm hi
    change ∫ t in a..b, (f t).re = (∫ t in a..b, f t).re at h1
    rw [h1, h0 a b, Complex.zero_re]
  have him : (fun x => (f x).im) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_intervalIntegral_eq_zero_real hf.im fun a b => ?_
    have hi := memLp_two_intervalIntegrable hf a b
    have h1 := Complex.imCLM.intervalIntegral_comp_comm hi
    change ∫ t in a..b, (f t).im = (∫ t in a..b, f t).im at h1
    rw [h1, h0 a b, Complex.zero_im]
  filter_upwards [hre, him] with x h1 h2
  exact Complex.ext h1 h2

/-- Continuity of an indefinite integral of a locally integrable function. -/
lemma continuous_of_forall_intervalIntegral {g g' : ℝ → ℂ}
    (hg' : ∀ a b : ℝ, IntervalIntegrable g' volume a b)
    (h : ∀ a b : ℝ, g b - g a = ∫ t in a..b, g' t) : Continuous g := by
  have heq : g = fun x => g 0 + ∫ t in (0 : ℝ)..x, g' t := by
    funext x
    have := h 0 x
    linear_combination this
  rw [heq]
  exact continuous_const.add (intervalIntegral.continuous_primitive hg' 0)

/-- **Integration by parts for locally AC functions** via Fubini on `[a, b]²`:
if `g(y) - g(x) = ∫_x^y g'` and `h(y) - h(x) = ∫_x^y h'` with `g', h'` locally integrable, then
`∫_a^b (g' h + g h') = g(b) h(b) - g(a) h(a)`. -/
lemma ibp_ac_interval {g g' h h' : ℝ → ℂ}
    (hg' : ∀ a b : ℝ, IntervalIntegrable g' volume a b)
    (hh' : ∀ a b : ℝ, IntervalIntegrable h' volume a b)
    (hg : ∀ a b : ℝ, g b - g a = ∫ t in a..b, g' t)
    (hh : ∀ a b : ℝ, h b - h a = ∫ t in a..b, h' t) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, (g' t * h t + g t * h' t) = g b * h b - g a * h a := by
  have hgc : Continuous g := continuous_of_forall_intervalIntegral hg' hg
  have hhc : Continuous h := continuous_of_forall_intervalIntegral hh' hh
  have hg'I : IntegrableOn g' (Ioc a b) volume := (hg' a b).1
  have hh'I : IntegrableOn h' (Ioc a b) volume := (hh' a b).1
  have h1 : ∀ s ∈ Ioc a b, h s = h a + ∫ t in Ioc a s, h' t := fun s hs => by
    have := hh a s
    rw [intervalIntegral.integral_of_le hs.1.le] at this
    linear_combination this
  have h2 : ∀ t ∈ Ioc a b, g t = g a + ∫ s in Ioc a t, g' s := fun t ht => by
    have := hg a t
    rw [intervalIntegral.integral_of_le ht.1.le] at this
    linear_combination this
  set μ := volume.restrict (Ioc a b) with hμdef
  have hprod : Integrable (fun p : ℝ × ℝ => g' p.1 * h' p.2) (μ.prod μ) :=
    hg'I.mul_prod hh'I
  set T₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hT₁
  set T₂ : Set (ℝ × ℝ) := {p | p.1 < p.2} with hT₂
  have hT₁m : MeasurableSet T₁ := measurableSet_le measurable_snd measurable_fst
  have hT₂m : MeasurableSet T₂ := measurableSet_lt measurable_fst measurable_snd
  have hpart : ∀ p : ℝ × ℝ,
      T₁.indicator (fun p => g' p.1 * h' p.2) p + T₂.indicator (fun p => g' p.1 * h' p.2) p =
        g' p.1 * h' p.2 := by
    intro p
    by_cases hp : p.2 ≤ p.1
    · rw [indicator_of_mem hp, indicator_of_notMem (not_lt.mpr hp), add_zero]
    · have hp' : p.1 < p.2 := not_le.mp hp
      rw [indicator_of_notMem hp, indicator_of_mem hp', zero_add]
  have hsum_int : ∫ p, T₁.indicator (fun p => g' p.1 * h' p.2) p ∂(μ.prod μ) +
      ∫ p, T₂.indicator (fun p => g' p.1 * h' p.2) p ∂(μ.prod μ) =
      (∫ s in Ioc a b, g' s) * (∫ t in Ioc a b, h' t) := by
    rw [← integral_add (hprod.indicator hT₁m) (hprod.indicator hT₂m)]
    simp_rw [hpart]
    exact integral_prod_mul g' h'
  have htri1 : ∫ p, T₁.indicator (fun p => g' p.1 * h' p.2) p ∂(μ.prod μ) =
      ∫ s in Ioc a b, g' s * ∫ t in Ioc a s, h' t := by
    rw [MeasureTheory.integral_prod _ (hprod.indicator hT₁m)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [← integral_const_mul]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    have e : ∀ t, (Ioc a b).indicator (fun t => T₁.indicator (fun p => g' p.1 * h' p.2) (s, t)) t =
        (Ioc a s).indicator (fun t => g' s * h' t) t := by
      intro t
      by_cases ht : t ∈ Ioc a s
      · have htb : t ∈ Ioc a b := ⟨ht.1, ht.2.trans hs.2⟩
        rw [indicator_of_mem htb, indicator_of_mem (show t ≤ s from ht.2), indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        by_cases htb : t ∈ Ioc a b
        · rw [indicator_of_mem htb]
          have hts : ¬ (t ≤ s) := fun h => ht ⟨htb.1, h⟩
          rw [indicator_of_notMem hts]
        · rw [indicator_of_notMem htb]
    simp_rw [e]
  have htri2 : ∫ p, T₂.indicator (fun p => g' p.1 * h' p.2) p ∂(μ.prod μ) =
      ∫ t in Ioc a b, (∫ s in Ioc a t, g' s) * h' t := by
    rw [MeasureTheory.integral_prod_symm _ (hprod.indicator hT₂m)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [← integral_mul_const]
    have hdiag : (fun s => T₂.indicator (fun p => g' p.1 * h' p.2) (s, t)) =ᵐ[μ]
        (Ioc a t).indicator (fun s => g' s * h' t) := by
      have hne : ∀ᵐ s ∂μ, s ≠ t := by
        refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
        have h0 : ∀ᵐ s ∂volume, s ≠ t := by
          rw [ae_iff]
          have : {s : ℝ | ¬ s ≠ t} = {t} := by ext s; simp
          rw [this]; simp
        filter_upwards [h0] with s hs _
        exact hs
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with s hst hs
      by_cases hlt : s < t
      · have hs1 : s ∈ Ioc a t := ⟨hs.1, hlt.le⟩
        rw [indicator_of_mem (show (s, t) ∈ T₂ from hlt), indicator_of_mem hs1]
      · have hgt : ¬ (s ≤ t) := fun h => hlt (lt_of_le_of_ne h hst)
        rw [indicator_of_notMem (show (s, t) ∉ T₂ from hlt),
          indicator_of_notMem (fun h : s ∈ Ioc a t => hgt h.2)]
    rw [integral_congr_ae hdiag, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1; funext s
    by_cases hs : s ∈ Ioc a t
    · have hsb : s ∈ Ioc a b := ⟨hs.1, hs.2.trans ht.2⟩
      rw [indicator_of_mem hsb, indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      by_cases hsb : s ∈ Ioc a b
      · rw [indicator_of_mem hsb, indicator_of_notMem hs]
      · rw [indicator_of_notMem hsb]
  have hI1 : IntegrableOn (fun s => g' s * h s) (Ioc a b) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hhc.continuousOn
    refine (hg'I.norm.const_mul M).mono' (hg'I.aestronglyMeasurable.mul hhc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s (Ioc_subset_Icc_self hs)) (norm_nonneg _)
  have hI2 : IntegrableOn (fun t => g t * h' t) (Ioc a b) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc.continuousOn
    refine (hh'I.norm.const_mul M).mono' (hgc.aestronglyMeasurable.mul hh'I.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le hab, integral_add hI1 hI2]
  have e1 : ∫ s in Ioc a b, g' s * h s =
      (∫ s in Ioc a b, g' s) * h a + ∫ s in Ioc a b, g' s * ∫ t in Ioc a s, h' t := by
    have hsplit : EqOn (fun s => g' s * h s) (fun s => g' s * h a + g' s * ∫ t in Ioc a s, h' t)
        (Ioc a b) := fun s hs => by simp only; rw [h1 s hs, mul_add]
    rw [setIntegral_congr_fun measurableSet_Ioc hsplit]
    have hia : IntegrableOn (fun s => g' s * h a) (Ioc a b) volume := hg'I.mul_const _
    have hib : IntegrableOn (fun s => g' s * ∫ t in Ioc a s, h' t) (Ioc a b) volume := by
      have heq : EqOn (fun s => g' s * ∫ t in Ioc a s, h' t) (fun s => g' s * h s - g' s * h a)
          (Ioc a b) := fun s hs => by
        show g' s * ∫ t in Ioc a s, h' t = g' s * h s - g' s * h a
        have := hsplit hs; linear_combination -this
      exact (hI1.sub hia).congr_fun heq.symm measurableSet_Ioc
    rw [integral_add hia hib, integral_mul_const]
  have e2 : ∫ t in Ioc a b, g t * h' t =
      g a * (∫ t in Ioc a b, h' t) + ∫ t in Ioc a b, (∫ s in Ioc a t, g' s) * h' t := by
    have hsplit : EqOn (fun t => g t * h' t) (fun t => g a * h' t + (∫ s in Ioc a t, g' s) * h' t)
        (Ioc a b) := fun t ht => by simp only; rw [h2 t ht, add_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hsplit]
    have hia : IntegrableOn (fun t => g a * h' t) (Ioc a b) volume := hh'I.const_mul _
    have hib : IntegrableOn (fun t => (∫ s in Ioc a t, g' s) * h' t) (Ioc a b) volume := by
      have heq : EqOn (fun t => (∫ s in Ioc a t, g' s) * h' t) (fun t => g t * h' t - g a * h' t)
          (Ioc a b) := fun t ht => by
        show (∫ s in Ioc a t, g' s) * h' t = g t * h' t - g a * h' t
        have := hsplit ht; linear_combination -this
      exact (hI2.sub hia).congr_fun heq.symm measurableSet_Ioc
    rw [integral_add hia hib, integral_const_mul]
  rw [e1, e2, ← htri1, ← htri2]
  have hga : ∫ s in Ioc a b, g' s = g b - g a := by
    rw [← intervalIntegral.integral_of_le hab, ← hg a b]
  have hha : ∫ t in Ioc a b, h' t = h b - h a := by
    rw [← intervalIntegral.integral_of_le hab, ← hh a b]
  set X := ∫ p, T₁.indicator (fun p => g' p.1 * h' p.2) p ∂(μ.prod μ)
  set Y := ∫ p, T₂.indicator (fun p => g' p.1 * h' p.2) p ∂(μ.prod μ)
  have hXY : X + Y = (g b - g a) * (h b - h a) := by rw [hsum_int, hga, hha]
  rw [hga, hha]
  linear_combination hXY

/-- Product of two `L²(ℝ)` functions is integrable on `ℝ`. -/
lemma integrable_mul_of_memLp_two {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) volume :=
  hf.integrable_mul hg

/-- An `L²(ℝ)` function that is locally AC with `L²(ℝ)` derivative vanishes at `±∞`. -/
lemma tendsto_zero_of_memLp_ac {g g' : ℝ → ℂ} (hg2 : MemLp g 2 volume) (hg'2 : MemLp g' 2 volume)
    (hg : ∀ a b : ℝ, g b - g a = ∫ t in a..b, g' t) :
    Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  have hconj : MemLp (fun x => conj (g' x)) 2 volume := by
    have : (fun x => conj (g' x)) = (starRingEnd ℂ) ∘ g' := rfl
    rw [this]
    exact (memLp_congr_norm hg'2.aestronglyMeasurable.star hg'2.aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp)).mpr hg'2
  have hconj_int : ∀ a b : ℝ, conj (g b) - conj (g a) = ∫ t in a..b, conj (g' t) := by
    intro a b
    rw [← map_sub, hg a b]
    have := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (memLp_two_intervalIntegrable hg'2 a b)
    exact this.symm
  have hsq_diff : ∀ a b : ℝ, a ≤ b →
      ((‖g b‖ ^ 2 : ℝ) : ℂ) - ((‖g a‖ ^ 2 : ℝ) : ℂ) =
        ∫ t in a..b, (conj (g' t) * g t + conj (g t) * g' t) := by
    intro a b hab
    have h := ibp_ac_interval (memLp_two_intervalIntegrable hconj)
      (memLp_two_intervalIntegrable hg'2) hconj_int hg hab
    rw [h]
    have e1 : conj (g b) * g b = ((‖g b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; norm_cast
    have e2 : conj (g a) * g a = ((‖g a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; norm_cast
    rw [e1, e2]
  have hcg2 : MemLp (fun x => conj (g x)) 2 volume :=
    (memLp_congr_norm hg2.aestronglyMeasurable.star hg2.aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp)).mpr hg2
  have hsq_re : ∀ a b : ℝ, a ≤ b →
      ‖g b‖ ^ 2 - ‖g a‖ ^ 2 = ∫ t in a..b, (conj (g' t) * g t + conj (g t) * g' t).re := by
    intro a b hab
    have h := congrArg Complex.re (hsq_diff a b hab)
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    rw [h]
    have hint : Integrable (fun t => conj (g' t) * g t + conj (g t) * g' t) volume :=
      (integrable_mul_of_memLp_two hconj hg2).add (integrable_mul_of_memLp_two hcg2 hg'2)
    have hre := Complex.reCLM.intervalIntegral_comp_comm (hint.intervalIntegrable (a := a) (b := b))
    exact hre.symm
  set F : ℝ → ℝ := fun t => (conj (g' t) * g t + conj (g t) * g' t).re with hFdef
  have hFI : Integrable F volume :=
    ((integrable_mul_of_memLp_two hconj hg2).add (integrable_mul_of_memLp_two hcg2 hg'2)).re
  have hnsqI : Integrable (fun x => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
  have htop_lim : Tendsto (fun x => ‖g x‖ ^ 2) atTop (𝓝 (‖g 0‖ ^ 2 + ∫ t in Ioi 0, F t)) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hFI.integrableOn tendsto_id
    have h2 := h1.const_add (‖g 0‖ ^ 2)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h3 := hsq_re 0 x hx
    show ‖g 0‖ ^ 2 + ∫ t in (0 : ℝ)..x, F t = ‖g x‖ ^ 2
    linarith [h3]
  have hbot_lim : Tendsto (fun x => ‖g x‖ ^ 2) atBot (𝓝 (‖g 0‖ ^ 2 - ∫ t in Iic 0, F t)) := by
    have h1 := intervalIntegral_tendsto_integral_Iic (0 : ℝ) hFI.integrableOn tendsto_id
    have h2 := tendsto_const_nhds (x := ‖g 0‖ ^ 2) |>.sub h1
    refine h2.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have h3 := hsq_re x 0 hx
    show ‖g 0‖ ^ 2 - ∫ t in x..(0 : ℝ), F t = ‖g x‖ ^ 2
    linarith [h3]
  have hlim0_top : ‖g 0‖ ^ 2 + ∫ t in Ioi 0, F t = 0 := by
    set c := ‖g 0‖ ^ 2 + ∫ t in Ioi 0, F t
    have hc0 : 0 ≤ c := ge_of_tendsto htop_lim (Eventually.of_forall fun x => sq_nonneg _)
    by_contra hne
    have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (htop_lim.eventually (lt_mem_nhds (show c / 2 < c by linarith)))
    have hconst : IntegrableOn (fun _ : ℝ => c / 2) (Ioi R) volume := by
      refine hnsqI.integrableOn.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (half_pos hcpos)]
      exact (hR x hx.le).le
    rcases (integrableOn_const_iff (C := c / 2) eNorm_ne_top).1 hconst with h | h
    · simp at h; linarith
    · rw [Real.volume_Ioi] at h; exact lt_irrefl _ h
  have hlim0_bot : ‖g 0‖ ^ 2 - ∫ t in Iic 0, F t = 0 := by
    set c := ‖g 0‖ ^ 2 - ∫ t in Iic 0, F t
    have hc0 : 0 ≤ c := ge_of_tendsto hbot_lim (Eventually.of_forall fun x => sq_nonneg _)
    by_contra hne
    have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
    obtain ⟨R, hR⟩ := eventually_atBot.mp
      (hbot_lim.eventually (lt_mem_nhds (show c / 2 < c by linarith)))
    have hconst : IntegrableOn (fun _ : ℝ => c / 2) (Iic R) volume := by
      refine hnsqI.integrableOn.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (half_pos hcpos)]
      exact (hR x hx).le
    rcases (integrableOn_const_iff (C := c / 2) eNorm_ne_top).1 hconst with h | h
    · simp at h; linarith
    · rw [Real.volume_Iic] at h; exact lt_irrefl _ h
  rw [hlim0_top] at htop_lim
  rw [hlim0_bot] at hbot_lim
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto 0).comp htop_lim
    rw [Real.sqrt_zero] at this
    refine this.congr fun x => ?_
    simp [Real.sqrt_sq (norm_nonneg _)]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto 0).comp hbot_lim
    rw [Real.sqrt_zero] at this
    refine this.congr fun x => ?_
    simp [Real.sqrt_sq (norm_nonneg _)]

/-! ### The Sobolev space `H²(ℝ)` and `∂²` -/

/-- Classical `H²(ℝ)` representation predicate: `u = f` a.e., `f` is everywhere differentiable with
derivative `f'`, `f'` is locally AC with weak derivative `f''`, and `f', f'' ∈ L²(ℝ)`. -/
def IsH2Rep (u : L2R) (f f' f'' : ℝ → ℂ) : Prop :=
  (u : ℝ → ℂ) =ᵐ[volume] f ∧
    MemLp f' 2 volume ∧
    MemLp f'' 2 volume ∧
    (∀ x, HasDerivAt f (f' x) x) ∧
    (∀ a b : ℝ, f' b - f' a = ∫ t in a..b, f'' t)

lemma isH2Rep_unique {u : L2R} {f₁ f₁' f₁'' f₂ f₂' f₂'' : ℝ → ℂ}
    (h₁ : IsH2Rep u f₁ f₁' f₁'') (h₂ : IsH2Rep u f₂ f₂' f₂'') :
    f₁ = f₂ ∧ f₁' = f₂' ∧ f₁'' =ᵐ[volume] f₂'' := by
  have hc₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun x => (h₁.2.2.2.1 x).continuousAt
  have hc₂ : Continuous f₂ := continuous_iff_continuousAt.mpr fun x => (h₂.2.2.2.1 x).continuousAt
  have hf : f₁ = f₂ := (hc₁.ae_eq_iff_eq volume hc₂).mp (h₁.1.symm.trans h₂.1)
  have hf' : f₁' = f₂' := by
    funext x
    rw [← (h₁.2.2.2.1 x).deriv, ← (h₂.2.2.2.1 x).deriv, hf]
  have hf'' : f₁'' =ᵐ[volume] f₂'' := by
    have hdiff : f₁'' - f₂'' =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_forall_intervalIntegral_eq_zero (h₁.2.2.1.sub h₂.2.2.1) fun a b => ?_
      rw [show (fun t => (f₁'' - f₂'') t) = fun t => f₁'' t - f₂'' t from rfl,
        intervalIntegral.integral_sub (memLp_two_intervalIntegrable h₁.2.2.1 a b)
          (memLp_two_intervalIntegrable h₂.2.2.1 a b),
        ← h₁.2.2.2.2 a b, ← h₂.2.2.2.2 a b, hf', sub_self]
    filter_upwards [hdiff] with x hx
    exact sub_eq_zero.mp hx
  exact ⟨hf, hf', hf''⟩

/-- **The Sobolev space `H²(ℝ)`** as a `ℂ`-submodule of `L²(ℝ)`. -/
def H2Domain : Submodule ℂ L2R where
  carrier := {u | ∃ f f' f'', IsH2Rep u f f' f''}
  zero_mem' := ⟨0, 0, 0, Lp.coeFn_zero ℂ 2 volume, MemLp.zero, MemLp.zero,
    fun x => hasDerivAt_const x (0 : ℂ), fun a b => by simp⟩
  add_mem' := by
    rintro u v ⟨f₁, f₁', f₁'', h₁⟩ ⟨f₂, f₂', f₂'', h₂⟩
    refine ⟨f₁ + f₂, f₁' + f₂', f₁'' + f₂'', ?_, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1,
      fun x => (h₁.2.2.2.1 x).add (h₂.2.2.2.1 x), fun a b => ?_⟩
    · exact (Lp.coeFn_add u v).trans (h₁.1.add h₂.1)
    · simp only [Pi.add_apply]
      rw [intervalIntegral.integral_add (memLp_two_intervalIntegrable h₁.2.2.1 a b)
        (memLp_two_intervalIntegrable h₂.2.2.1 a b), ← h₁.2.2.2.2 a b, ← h₂.2.2.2.2 a b]
      ring
  smul_mem' := by
    rintro c u ⟨f, f', f'', h⟩
    refine ⟨fun x => c * f x, fun x => c * f' x, fun x => c * f'' x, ?_,
      h.2.1.const_mul c, h.2.2.1.const_mul c, fun x => (h.2.2.2.1 x).const_mul c, fun a b => ?_⟩
    · filter_upwards [Lp.coeFn_smul c u, h.1] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    · rw [intervalIntegral.integral_const_mul, ← h.2.2.2.2 a b]
      ring

/-- The unique `C¹` representative of `u ∈ H²(ℝ)`. -/
noncomputable def h2Rep (u : H2Domain) : ℝ → ℂ := Classical.choose u.2

/-- The unique continuous derivative `f'` of `u ∈ H²(ℝ)`. -/
noncomputable def h2Deriv (u : H2Domain) : ℝ → ℂ := Classical.choose (Classical.choose_spec u.2)

/-- The `a.e.`-unique second derivative `f''` of `u ∈ H²(ℝ)`. -/
noncomputable def h2Deriv2 (u : H2Domain) : ℝ → ℂ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec u.2))

lemma h2Rep_spec (u : H2Domain) : IsH2Rep (u : L2R) (h2Rep u) (h2Deriv u) (h2Deriv2 u) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec u.2))

lemma h2Rep_eq_of_isH2Rep {u : H2Domain} {f f' f'' : ℝ → ℂ} (h : IsH2Rep (u : L2R) f f' f'') :
    h2Rep u = f ∧ h2Deriv u = f' ∧ h2Deriv2 u =ᵐ[volume] f'' :=
  isH2Rep_unique (h2Rep_spec u) h

/-- The first derivative `u' ∈ L²(ℝ)` of `u ∈ H²(ℝ)`. -/
noncomputable def h2DerivLp (u : H2Domain) : L2R := (h2Rep_spec u).2.1.toLp _

/-- The second derivative `u'' ∈ L²(ℝ)` of `u ∈ H²(ℝ)` as a linear map `H²(ℝ) → L²(ℝ)`. -/
noncomputable def d2Op : H2Domain →ₗ[ℂ] L2R where
  toFun u := (h2Rep_spec u).2.2.1.toLp _
  map_add' u v := by
    have hu := h2Rep_spec u
    have hv := h2Rep_spec v
    have hsum : IsH2Rep ((u + v : H2Domain) : L2R) (h2Rep u + h2Rep v) (h2Deriv u + h2Deriv v)
        (h2Deriv2 u + h2Deriv2 v) :=
      ⟨(Lp.coeFn_add (u : L2R) (v : L2R)).trans (hu.1.add hv.1),
       hu.2.1.add hv.2.1, hu.2.2.1.add hv.2.2.1,
       fun x => (hu.2.2.2.1 x).add (hv.2.2.2.1 x),
       fun a b => by
         simp only [Pi.add_apply]
         rw [intervalIntegral.integral_add (memLp_two_intervalIntegrable hu.2.2.1 a b)
           (memLp_two_intervalIntegrable hv.2.2.1 a b), ← hu.2.2.2.2 a b, ← hv.2.2.2.2 a b]
         ring⟩
    have hae := (h2Rep_eq_of_isH2Rep hsum).2.2
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr (h2Rep_spec (u + v)).2.2.1 (hu.2.2.1.add hv.2.2.1) hae
  map_smul' c u := by
    have hu := h2Rep_spec u
    have hsm : IsH2Rep ((c • u : H2Domain) : L2R) (fun x => c * h2Rep u x)
        (fun x => c * h2Deriv u x) (fun x => c * h2Deriv2 u x) :=
      ⟨by rw [SetLike.val_smul]
          filter_upwards [Lp.coeFn_smul c (u : L2R), hu.1] with x h1 h2
          rw [h1, Pi.smul_apply, h2, smul_eq_mul],
       hu.2.1.const_mul c, hu.2.2.1.const_mul c,
       fun x => (hu.2.2.2.1 x).const_mul c,
       fun a b => by
         rw [intervalIntegral.integral_const_mul, ← hu.2.2.2.2 a b]; ring⟩
    have hae := (h2Rep_eq_of_isH2Rep hsm).2.2
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr (h2Rep_spec (c • u)).2.2.1 (hu.2.2.1.const_smul c)
      (hae.trans (Eventually.of_forall fun _ => rfl))

lemma d2Op_eq_toLp {u : H2Domain} {f f' f'' : ℝ → ℂ} (h : IsH2Rep (u : L2R) f f' f'') :
    d2Op u = h.2.2.1.toLp f'' :=
  MemLp.toLp_congr (h2Rep_spec u).2.2.1 h.2.2.1 (h2Rep_eq_of_isH2Rep h).2.2

lemma d2Op_ae (u : H2Domain) : (d2Op u : ℝ → ℂ) =ᵐ[volume] h2Deriv2 u :=
  MemLp.coeFn_toLp (h2Rep_spec u).2.2.1

lemma h2DerivLp_ae (u : H2Domain) : (h2DerivLp u : ℝ → ℂ) =ᵐ[volume] h2Deriv u :=
  MemLp.coeFn_toLp (h2Rep_spec u).2.1

lemma h2Rep_continuous (u : H2Domain) : Continuous (h2Rep u) :=
  continuous_iff_continuousAt.mpr fun x => ((h2Rep_spec u).2.2.2.1 x).continuousAt

lemma h2Deriv_continuous (u : H2Domain) : Continuous (h2Deriv u) :=
  continuous_of_forall_intervalIntegral (memLp_two_intervalIntegrable (h2Rep_spec u).2.2.1)
    (h2Rep_spec u).2.2.2.2

lemma h2Rep_memLp (u : H2Domain) : MemLp (h2Rep u) 2 volume :=
  (Lp.memLp (u : L2R)).ae_eq (h2Rep_spec u).1

lemma h2Rep_tendsto_zero (u : H2Domain) :
    Tendsto (h2Rep u) atTop (𝓝 0) ∧ Tendsto (h2Rep u) atBot (𝓝 0) :=
  tendsto_zero_of_memLp_ac (h2Rep_memLp u) (h2Rep_spec u).2.1 fun a b =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (h2Rep_spec u).2.2.2.1 x)
      ((h2Deriv_continuous u).intervalIntegrable a b)).symm

lemma h2Deriv_tendsto_zero (u : H2Domain) :
    Tendsto (h2Deriv u) atTop (𝓝 0) ∧ Tendsto (h2Deriv u) atBot (𝓝 0) :=
  tendsto_zero_of_memLp_ac (h2Rep_spec u).2.1 (h2Rep_spec u).2.2.1 (h2Rep_spec u).2.2.2.2

/-- **Integration by parts on `H²(ℝ)`**: `⟨u, ∂²v⟩ = -⟨u', v'⟩`. -/
theorem inner_d2Op (u v : H2Domain) :
    ⟪(u : L2R), d2Op v⟫_ℂ = -⟪h2DerivLp u, h2DerivLp v⟫_ℂ := by
  have hu := h2Rep_spec u
  have hv := h2Rep_spec v
  have hcu2 : MemLp (fun x => conj (h2Rep u x)) 2 volume :=
    (memLp_congr_norm (h2Rep_memLp u).aestronglyMeasurable.star
      (h2Rep_memLp u).aestronglyMeasurable (Eventually.of_forall fun _ => by simp)).mpr
      (h2Rep_memLp u)
  have hcu'2 : MemLp (fun x => conj (h2Deriv u x)) 2 volume :=
    (memLp_congr_norm hu.2.1.aestronglyMeasurable.star hu.2.1.aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp)).mpr hu.2.1
  have h1 : Integrable (fun x => conj (h2Deriv u x) * h2Deriv v x) volume :=
    integrable_mul_of_memLp_two hcu'2 hv.2.1
  have h2 : Integrable (fun x => conj (h2Rep u x) * h2Deriv2 v x) volume :=
    integrable_mul_of_memLp_two hcu2 hv.2.2.1
  have htot := h1.add h2
  have hcu_int : ∀ a b : ℝ, conj (h2Rep u b) - conj (h2Rep u a) =
      ∫ t in a..b, conj (h2Deriv u t) := by
    intro a b
    have hsub : h2Rep u b - h2Rep u a = ∫ t in a..b, h2Deriv u t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu.2.2.2.1 x)
        ((h2Deriv_continuous u).intervalIntegrable a b)).symm
    rw [← map_sub, hsub]
    exact (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (memLp_two_intervalIntegrable hu.2.1 a b)).symm
  have hibp : ∀ n : ℕ, ∫ t in (-(n : ℝ))..(n : ℝ),
      (conj (h2Deriv u t) * h2Deriv v t + conj (h2Rep u t) * h2Deriv2 v t) =
      conj (h2Rep u n) * h2Deriv v n - conj (h2Rep u (-(n : ℝ))) * h2Deriv v (-(n : ℝ)) := by
    intro n
    exact ibp_ac_interval (memLp_two_intervalIntegrable hcu'2)
      (memLp_two_intervalIntegrable hv.2.2.1) hcu_int hv.2.2.2.2
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim_int : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..(n : ℝ),
      (conj (h2Deriv u t) * h2Deriv v t + conj (h2Rep u t) * h2Deriv2 v t))
      atTop (𝓝 (∫ t, (conj (h2Deriv u t) * h2Deriv v t + conj (h2Rep u t) * h2Deriv2 v t))) :=
    intervalIntegral_tendsto_integral htot
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim_bd : Tendsto (fun n : ℕ =>
      conj (h2Rep u n) * h2Deriv v n - conj (h2Rep u (-(n : ℝ))) * h2Deriv v (-(n : ℝ)))
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ => conj (h2Rep u n)) atTop (𝓝 0) := by
      have h0 := (Complex.conjCLE.continuous.tendsto 0).comp
        ((h2Rep_tendsto_zero u).1.comp tendsto_natCast_atTop_atTop)
      rw [map_zero] at h0
      exact h0
    have ht2 : Tendsto (fun n : ℕ => h2Deriv v n) atTop (𝓝 0) :=
      (h2Deriv_tendsto_zero v).1.comp tendsto_natCast_atTop_atTop
    have hb1 : Tendsto (fun n : ℕ => conj (h2Rep u (-(n : ℝ)))) atTop (𝓝 0) := by
      have h0 := (Complex.conjCLE.continuous.tendsto 0).comp
        ((h2Rep_tendsto_zero u).2.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
      rw [map_zero] at h0
      exact h0
    have hb2 : Tendsto (fun n : ℕ => h2Deriv v (-(n : ℝ))) atTop (𝓝 0) :=
      (h2Deriv_tendsto_zero v).2.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa using (ht1.mul ht2).sub (hb1.mul hb2)
  have hzero : ∫ t, (conj (h2Deriv u t) * h2Deriv v t + conj (h2Rep u t) * h2Deriv2 v t) = 0 :=
    tendsto_nhds_unique hlim_int (hlim_bd.congr fun n => (hibp n).symm)
  rw [integral_add h1 h2] at hzero
  have eL : ⟪(u : L2R), d2Op v⟫_ℂ = ∫ t, conj (h2Rep u t) * h2Deriv2 v t := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.1, d2Op_ae v] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, mul_comm]
  have eR : ⟪h2DerivLp u, h2DerivLp v⟫_ℂ = ∫ t, conj (h2Deriv u t) * h2Deriv v t := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h2DerivLp_ae u, h2DerivLp_ae v] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, mul_comm]
  rw [eL, eR]
  linear_combination hzero

/-- `⟨u, ∂²u⟩ = -‖u'‖²` on `H²(ℝ)`. -/
theorem inner_self_d2Op (u : H2Domain) :
    ⟪(u : L2R), d2Op u⟫_ℂ = -((‖h2DerivLp u‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_d2Op u u, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-! ### Bounded multipliers and the operators `d2SubQ` and `𝓛_L` -/

lemma multFun_memLp {m : ℝ → ℝ} (hm : Measurable m) {C : ℝ} (hb : ∀ x, |m x| ≤ C)
    (g : L2R) : MemLp (fun x => (m x : ℂ) * g x) 2 volume := by
  have hsm : AEStronglyMeasurable (fun x => (m x : ℂ) * g x) volume :=
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)
  have hCg : MemLp (fun x => C * ‖g x‖) 2 volume := (Lp.memLp g).norm.const_mul C
  refine hCg.mono' hsm (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- Bounded real multiplication operator `g ↦ m · g` on `L²(ℝ)`. -/
noncomputable def multOp (m : ℝ → ℝ) (hm : Measurable m) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, |m x| ≤ C) : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun g => (multFun_memLp hm hb g).toLp _
      map_add' := fun g₁ g₂ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp only [Pi.smul_apply, smul_eq_mul, hx]
        ring }
    C
    (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hsm : AEStronglyMeasurable (fun x => (m x : ℂ) * g x) volume :=
        (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable g)
      have hle : eLpNorm (fun x => (m x : ℂ) * g x) 2 volume ≤
          ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) 2 volume := by
        calc eLpNorm (fun x => (m x : ℂ) * g x) 2 volume ≤
            eLpNorm ((C : ℂ) • (g : ℝ → ℂ)) 2 volume := by
              refine eLpNorm_mono_ae hsm (Eventually.of_forall fun x => ?_)
              simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hC]
              exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
          _ = ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) 2 volume := by
              rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hC]
      calc (eLpNorm (fun x => (m x : ℂ) * g x) 2 volume).toReal ≤
          (ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle
        _ = C * (eLpNorm (g : ℝ → ℂ) 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

lemma multOp_ae {m : ℝ → ℝ} (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |m x| ≤ C)
    (g : L2R) : (multOp m hm C hC hb g : ℝ → ℂ) =ᵐ[volume] fun x => (m x : ℂ) * g x :=
  MemLp.coeFn_toLp (multFun_memLp hm hb g)

lemma norm_multOp_le {m : ℝ → ℝ} (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |m x| ≤ C) :
    ‖multOp m hm C hC hb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

lemma continuous_innerQ : Continuous innerQ := by
  unfold innerQ; have := continuous_innerTheta; fun_prop

/-- Multiplication by `q = e^{-ϑ}/2` on `L²(ℝ)`. -/
noncomputable def qMult : L2R →L[ℂ] L2R :=
  multOp innerQ continuous_innerQ.measurable (1 / 2) (by norm_num) fun x => by
    rw [abs_of_pos (innerQ_pos' x)]; exact innerQ_le_half x

/-- Multiplication by `V = qϑ` on `L²(ℝ)`. -/
noncomputable def vMult : L2R →L[ℂ] L2R :=
  multOp thV continuous_thV.measurable 1 zero_le_one fun x => by
    rw [abs_of_pos (thV_pos x)]
    have h1 := thV_le x
    have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : 1 / (2 * Real.exp 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith

/-- Multiplication by `w = √V` on `L²(ℝ)`. -/
noncomputable def wMult : L2R →L[ℂ] L2R :=
  multOp uVec continuous_uVec.measurable 1 zero_le_one fun x => by
    unfold uVec
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : thV x ≤ 1 := by
      have h2 := thV_le x
      have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : 1 / (2 * Real.exp 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    calc Real.sqrt (thV x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one

lemma qMult_ae (g : L2R) : (qMult g : ℝ → ℂ) =ᵐ[volume] fun x => (innerQ x : ℂ) * g x :=
  multOp_ae _ _ _ g

lemma vMult_ae (g : L2R) : (vMult g : ℝ → ℂ) =ᵐ[volume] fun x => (thV x : ℂ) * g x :=
  multOp_ae _ _ _ g

lemma wMult_ae (g : L2R) : (wMult g : ℝ → ℂ) =ᵐ[volume] fun x => (uVec x : ℂ) * g x :=
  multOp_ae _ _ _ g

lemma wMult_mul_wMult : wMult * wMult = vMult := by
  ext1 g
  apply Lp.ext
  filter_upwards [wMult_ae (wMult g), wMult_ae g, vMult_ae g] with x h1 h2 h3
  change (wMult (wMult g) : ℝ → ℂ) x = (vMult g : ℝ → ℂ) x
  rw [h1, h2, h3, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  exact sqrt_thV_mul_self x

lemma wMult_injective : Function.Injective wMult := by
  intro g₁ g₂ h
  apply Lp.ext
  have hae : (wMult g₁ : ℝ → ℂ) =ᵐ[volume] (wMult g₂ : ℝ → ℂ) := by rw [h]
  filter_upwards [hae, wMult_ae g₁, wMult_ae g₂] with x h0 h1 h2
  rw [h1, h2] at h0
  have hw0 : (uVec x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (thV_pos x)).ne'
  exact mul_left_cancel₀ hw0 h0

lemma inner_self_qMult (g : L2R) :
    ∃ r : ℝ, 0 ≤ r ∧ ⟪g, qMult g⟫_ℂ = (r : ℂ) := by
  have hint : Integrable (fun x => innerQ x * ‖g x‖ ^ 2) volume := by
    have hgn : Integrable (fun x => ‖g x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    refine (hgn.const_mul (1 / 2)).mono'
      (continuous_innerQ.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable g).norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (innerQ_pos' x).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (innerQ_le_half x) (sq_nonneg _)
  refine ⟨∫ x, innerQ x * ‖g x‖ ^ 2, integral_nonneg fun x =>
    mul_nonneg (innerQ_pos' x).le (sq_nonneg _), ?_⟩
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [qMult_ae g] with x hx
  rw [hx, RCLike.inner_apply]
  have e : conj (g x) * g x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; norm_cast
  calc (innerQ x : ℂ) * g x * (starRingEnd ℂ) (g x) =
      (innerQ x : ℂ) * (conj (g x) * g x) := by ring
    _ = ((innerQ x * ‖g x‖ ^ 2 : ℝ) : ℂ) := by rw [e]; push_cast; ring

/-- The scalar operator `∂² - q` on `H²(ℝ)` (so `z - d2SubQ = z - ∂² + q`). -/
noncomputable def d2SubQ : H2Domain →ₗ[ℂ] L2R where
  toFun u := d2Op u - qMult (u : L2R)
  map_add' u v := by simp only [map_add, Submodule.coe_add]; abel
  map_smul' c u := by simp only [map_smul, SetLike.val_smul, RingHom.id_apply, smul_sub]

/-- **The limiting inner operator `𝓛_L`** on `D(𝓛_L) = H²(ℝ)² ⊂ L²(ℝ)²` (paper line 4889):
`𝓛_L (φ, ψ) = (L⁻¹ (φ'' - qφ - Vψ), ψ'' + qφ + Vψ)`. -/
noncomputable def innerLin (L : ℝ) : H2Domain.prod H2Domain →ₗ[ℂ] L2R × L2R where
  toFun u :=
    (((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨u.1.1, u.2.1⟩ - qMult u.1.1 - vMult u.1.2),
     d2Op ⟨u.1.2, u.2.2⟩ + qMult u.1.1 + vMult u.1.2)
  map_add' u v := by
    apply Prod.ext
    · change ((L⁻¹ : ℝ) : ℂ) • (d2Op (⟨u.1.1, u.2.1⟩ + ⟨v.1.1, v.2.1⟩) -
          qMult (u.1.1 + v.1.1) - vMult (u.1.2 + v.1.2)) =
        ((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨u.1.1, u.2.1⟩ - qMult u.1.1 - vMult u.1.2) +
        ((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨v.1.1, v.2.1⟩ - qMult v.1.1 - vMult v.1.2)
      simp only [map_add, smul_add, smul_sub]
      abel
    · change d2Op (⟨u.1.2, u.2.2⟩ + ⟨v.1.2, v.2.2⟩) + qMult (u.1.1 + v.1.1) +
          vMult (u.1.2 + v.1.2) =
        (d2Op ⟨u.1.2, u.2.2⟩ + qMult u.1.1 + vMult u.1.2) +
        (d2Op ⟨v.1.2, v.2.2⟩ + qMult v.1.1 + vMult v.1.2)
      simp only [map_add]
      abel
  map_smul' c u := by
    apply Prod.ext
    · change ((L⁻¹ : ℝ) : ℂ) • (d2Op (c • (⟨u.1.1, u.2.1⟩ : H2Domain)) -
          qMult (c • u.1.1) - vMult (c • u.1.2)) =
        c • (((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨u.1.1, u.2.1⟩ - qMult u.1.1 - vMult u.1.2))
      simp only [map_smul, smul_sub, smul_comm c]
    · change d2Op (c • (⟨u.1.2, u.2.2⟩ : H2Domain)) + qMult (c • u.1.1) + vMult (c • u.1.2) =
        c • (d2Op ⟨u.1.2, u.2.2⟩ + qMult u.1.1 + vMult u.1.2)
      simp only [map_smul, smul_add]

/-- Definition of eigenvalue for `𝓛_L` on `D(𝓛_L) = H²(ℝ)²`. -/
def IsInnerEigenvalue (L : ℝ) (Ω : ℂ) : Prop :=
  ∃ u : H2Domain.prod H2Domain, (u : L2R × L2R) ≠ 0 ∧ innerLin L u = Ω • (u : L2R × L2R)

lemma isInnerEigenvalue_iff_not_mem_nonEig (L : ℝ) (Ω : ℂ) :
    IsInnerEigenvalue L Ω ↔ Ω ∉ nonEig (innerLin L) := by
  simp only [IsInnerEigenvalue, nonEig, Set.mem_ofPred_eq, not_forall, exists_prop]
  constructor
  · rintro ⟨u, hu0, hu⟩; exact ⟨u, hu, hu0⟩
  · rintro ⟨u, hu, hu0⟩; exact ⟨u, hu0, hu⟩

/-! ### Schur test for integral operators on `L²(ℝ)` -/

/-- **Schur test on `L²(ℝ)`**: if a measurable kernel `K : ℝ × ℝ → ℂ` satisfies
`∫ |K(x, y)| dy ≤ M₁` and `∫ |K(x, y)| dx ≤ M₂` uniformly, then `(Kg)(x) = ∫ K(x, y) g(y) dy`
satisfies `‖Kg‖₂ ≤ √(M₁ M₂) ‖g‖₂`. -/
lemma schur_kerFun_memLp_and_bound {K : ℝ × ℝ → ℂ} (hK : Measurable K) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow : ∀ x, ∫⁻ y, ‖K (x, y)‖ₑ ≤ ENNReal.ofReal M₁)
    (hcol : ∀ y, ∫⁻ x, ‖K (x, y)‖ₑ ≤ ENNReal.ofReal M₂)
    {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun x => ∫ y, K (x, y) * g y) 2 volume ∧
      eLpNorm (fun x => ∫ y, K (x, y) * g y) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (M₁ * M₂)) * eLpNorm g 2 volume := by
  have hsm : AEStronglyMeasurable (fun x => ∫ y, K (x, y) * g y) volume :=
    kerFun_aestronglyMeasurable hK hg.aestronglyMeasurable
  have hpt : ∀ x, ‖∫ y, K (x, y) * g y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal M₁ * ∫⁻ y, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
    intro x
    have hkx : Measurable fun y => K (x, y) := hK.comp measurable_prodMk_left
    have h1 : ‖∫ y, K (x, y) * g y‖ₑ ≤ ∫⁻ y, ‖K (x, y) * g y‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    have h2 : ∫⁻ y, ‖K (x, y) * g y‖ₑ =
        ∫⁻ y, ((fun y => ‖K (x, y)‖ₑ ^ (1 / (2 : ℝ))) *
          (fun y => ‖K (x, y)‖ₑ ^ (1 / (2 : ℝ)) * ‖g y‖ₑ)) y := by
      congr 1; funext y
      simp only [Pi.mul_apply, eNorm_mul]
      rw [← mul_assoc]
      congr 1
      rw [← ENNReal.rpow_add_of_nonneg (y := 1 / (2 : ℝ)) (z := 1 / (2 : ℝ)) (by norm_num) (by norm_num)]
      norm_num
    have h3 : ∫⁻ y, ((fun y => ‖K (x, y)‖ₑ ^ (1 / (2 : ℝ))) *
          (fun y => ‖K (x, y)‖ₑ ^ (1 / (2 : ℝ)) * ‖g y‖ₑ)) y ≤
        (∫⁻ y, (‖K (x, y)‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y, (‖K (x, y)‖ₑ ^ (1 / (2 : ℝ)) * ‖g y‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).measurable.comp hkx.eNorm).aemeasurable
        (((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).measurable.comp
          hkx.eNorm).aemeasurable.mul hg.aestronglyMeasurable.aemeasurable.eNorm)
    have hA : ∫⁻ y, (‖K (x, y)‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = ∫⁻ y, ‖K (x, y)‖ₑ := by
      congr 1; funext y; rw [← ENNReal.rpow_mul]; norm_num
    have hB : ∫⁻ y, (‖K (x, y)‖ₑ ^ (1 / (2 : ℝ)) * ‖g y‖ₑ) ^ (2 : ℝ) =
        ∫⁻ y, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
      congr 1; funext y
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
    rw [hA, hB] at h3
    have h4 : ‖∫ y, K (x, y) * g y‖ₑ ≤
        (∫⁻ y, ‖K (x, y)‖ₑ) ^ (1 / (2 : ℝ)) *
          (∫⁻ y, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := h1.trans (h2 ▸ h3)
    calc ‖∫ y, K (x, y) * g y‖ₑ ^ (2 : ℝ) ≤
        ((∫⁻ y, ‖K (x, y)‖ₑ) ^ (1 / (2 : ℝ)) *
          (∫⁻ y, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h4 (by norm_num)
      _ = (∫⁻ y, ‖K (x, y)‖ₑ) * ∫⁻ y, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ ENNReal.ofReal M₁ * ∫⁻ y, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
          gcongr; exact hrow x
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ‖K p‖ₑ * ‖g p.2‖ₑ ^ (2 : ℝ))
      (volume.prod volume) :=
    hK.eNorm.aemeasurable.mul
      ((hg.aestronglyMeasurable.aemeasurable.eNorm.pow_const _).comp_snd)
  have hint_le : ∫⁻ x, ‖∫ y, K (x, y) * g y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (M₁ * M₂) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ x, ‖∫ y, K (x, y) * g y‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x, ENNReal.ofReal M₁ * ∫⁻ y, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
      _ = ENNReal.ofReal M₁ * ∫⁻ x, ∫⁻ y, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M₁ * ∫⁻ y, ∫⁻ x, ‖K (x, y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_lintegral_swap hmeas]
      _ = ENNReal.ofReal M₁ * ∫⁻ y, (∫⁻ x, ‖K (x, y)‖ₑ) * ‖g y‖ₑ ^ (2 : ℝ) := by
          congr 1; refine lintegral_congr fun y => ?_
          exact lintegral_mul_const _ (hK.comp measurable_prodMk_right).eNorm
      _ ≤ ENNReal.ofReal M₁ * ∫⁻ y, ENNReal.ofReal M₂ * ‖g y‖ₑ ^ (2 : ℝ) := by
          gcongr with y; exact hcol y
      _ = ENNReal.ofReal M₁ * (ENNReal.ofReal M₂ * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (M₁ * M₂) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) := by
          rw [← mul_assoc, ENNReal.ofReal_mul hM₁]
  have help : eLpNorm (fun x => ∫ y, K (x, y) * g y) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (M₁ * M₂)) * eLpNorm g 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    calc (∫⁻ x, ‖∫ y, K (x, y) * g y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        (ENNReal.ofReal (M₁ * M₂) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hint_le (by norm_num)
      _ = ENNReal.ofReal (M₁ * M₂) ^ (1 / (2 : ℝ)) * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (M₁ * M₂)) * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM₁ hM₂) (by norm_num),
            Real.sqrt_eq_rpow]
  refine ⟨?_, help⟩
  show eLpNorm _ 2 volume < ∞
  exact lt_of_le_of_lt help (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

/-- `∫_ℝ e^{-a|x - y|} dy = 2 / a` for `a > 0`. -/
lemma lintegral_exp_neg_abs_sub {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-a * |x - y|)) = ENNReal.ofReal (2 / a) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-a * |t|)) volume := by
    have hpos : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hneg : IntegrableOn (fun t : ℝ => Real.exp (a * t)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic ha 0
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine hneg.congr_fun (fun t ht => ?_) measurableSet_Iic
      show Real.exp (a * t) = Real.exp (-a * |t|)
      rw [abs_of_nonpos (mem_Iic.mp ht)]; congr 1; ring
    · refine hpos.congr_fun (fun t ht => ?_) measurableSet_Ioi
      show Real.exp (-a * t) = Real.exp (-a * |t|)
      rw [abs_of_pos (mem_Ioi.mp ht)]
  have hint : Integrable (fun y : ℝ => Real.exp (-a * |x - y|)) volume := h1.comp_sub_left x
  have hval : ∫ y : ℝ, Real.exp (-a * |x - y|) = 2 / a := by
    have hsh : ∫ y : ℝ, Real.exp (-a * |x - y|) = ∫ t : ℝ, Real.exp (-a * |t|) := by
      simpa using MeasureTheory.integral_sub_left_eq_self (fun t : ℝ => Real.exp (-a * |t|)) volume x
    rw [hsh]
    have hpos : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hneg : IntegrableOn (fun t : ℝ => Real.exp (a * t)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic ha 0
    have hI1 : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Iic 0) volume :=
      hneg.congr_fun (fun t ht => by
        show Real.exp (a * t) = Real.exp (-a * |t|)
        rw [abs_of_nonpos (mem_Iic.mp ht)]; congr 1; ring) measurableSet_Iic
    have hI2 : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ioi 0) volume :=
      hpos.congr_fun (fun t ht => by
        show Real.exp (-a * t) = Real.exp (-a * |t|)
        rw [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
    rw [← intervalIntegral.integral_Iic_add_Ioi hI1 hI2]
    have e1 : ∫ t in Iic (0 : ℝ), Real.exp (-a * |t|) = 1 / a := by
      rw [setIntegral_congr_fun measurableSet_Iic
        (fun t ht => by show Real.exp (-a * |t|) = Real.exp (a * t); rw [abs_of_nonpos ht]; congr 1; ring)]
      have hd : ∀ t ∈ Iic (0 : ℝ), HasDerivAt (fun t => Real.exp (a * t) / a) (Real.exp (a * t)) t :=
        fun t _ => by
          have := ((hasDerivAt_id' t).const_mul a).exp.div_const a
          refine this.congr_deriv ?_
          field_simp
      have hbot : Tendsto (fun t => Real.exp (a * t) / a) atBot (𝓝 0) := by
        have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)).div_const a
        simpa using h
      rw [integral_Iic_of_hasDerivAt_of_tendsto' hd hneg hbot]
      simp
    have e2 : ∫ t in Ioi (0 : ℝ), Real.exp (-a * |t|) = 1 / a := by
      rw [setIntegral_congr_fun measurableSet_Ioi
        (fun t ht => by show Real.exp (-a * |t|) = Real.exp (-a * t); rw [abs_of_pos ht])]
      have hd : ∀ t ∈ Ici (0 : ℝ),
          HasDerivAt (fun t => -Real.exp (-a * t) / a) (Real.exp (-a * t)) t := fun t _ => by
        have := (((hasDerivAt_id' t).const_mul (-a)).exp.neg).div_const a
        refine this.congr_deriv ?_
        field_simp
      have htop : Tendsto (fun t => -Real.exp (-a * t) / a) atTop (𝓝 0) := by
        have h := ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by linarith : -a < 0))).neg).div_const a
        simpa using h
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hpos htop]
      simp; ring
    rw [e1, e2]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => (Real.exp_pos _).le),
    hval]

/-! ### The free resolvent `G_Ω = (Ω - ∂²)⁻¹` -/

/-- The free Green kernel `G_{k²}(x, y) = (2k)⁻¹ e^{-k|x - y|}` for `Re k > 0`. -/
noncomputable def freeGKer (k : ℂ) (x y : ℝ) : ℂ :=
  (2 * k)⁻¹ * Complex.exp (-k * ((|x - y| : ℝ) : ℂ))

lemma continuous_freeGKer (k : ℂ) : Continuous (fun p : ℝ × ℝ => freeGKer k p.1 p.2) := by
  unfold freeGKer
  have h1 : Continuous fun p : ℝ × ℝ => |p.1 - p.2| := (continuous_fst.sub continuous_snd).abs
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp h1)))

lemma norm_freeGKer (k : ℂ) (x y : ℝ) :
    ‖freeGKer k x y‖ = (2 * ‖k‖)⁻¹ * Real.exp (-k.re * |x - y|) := by
  unfold freeGKer
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

lemma lintegral_freeGKer_row {k : ℂ} (hk : 0 < k.re) (x : ℝ) :
    ∫⁻ y, ‖freeGKer k x y‖ₑ ≤ ENNReal.ofReal ((‖k‖ * k.re)⁻¹) := by
  have hk0 : k ≠ 0 := fun h => by rw [h, Complex.zero_re] at hk; exact lt_irrefl _ hk
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have e : ∀ y, ‖freeGKer k x y‖ₑ =
      ENNReal.ofReal (2 * ‖k‖)⁻¹ * ENNReal.ofReal (Real.exp (-k.re * |x - y|)) := fun y => by
    rw [← ofReal_norm, norm_freeGKer, ENNReal.ofReal_mul (by positivity)]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_abs_sub hk x,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

lemma lintegral_freeGKer_col {k : ℂ} (hk : 0 < k.re) (y : ℝ) :
    ∫⁻ x, ‖freeGKer k x y‖ₑ ≤ ENNReal.ofReal ((‖k‖ * k.re)⁻¹) := by
  have e : ∀ x, ‖freeGKer k x y‖ₑ = ‖freeGKer k y x‖ₑ := fun x => by
    simp only [freeGKer, abs_sub_comm]
  simp_rw [e]
  exact lintegral_freeGKer_row hk y

lemma freeG_memLp {k : ℂ} (hk : 0 < k.re) (g : L2R) :
    MemLp (fun x => ∫ y, freeGKer k x y * g y) 2 volume :=
  (schur_kerFun_memLp_and_bound (continuous_freeGKer k).measurable (by positivity) (by positivity)
    (lintegral_freeGKer_row hk) (lintegral_freeGKer_col hk) (Lp.memLp g)).1

lemma freeG_row_integrable {k : ℂ} (hk : 0 < k.re) (g : L2R) (x : ℝ) :
    Integrable (fun y => freeGKer k x y * g y) volume := by
  have hcont : Continuous fun y => freeGKer k x y := by
    unfold freeGKer; fun_prop
  have hk2 : MemLp (fun y => freeGKer k x y) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    have h1 : Integrable (fun y => Real.exp (-(2 * k.re) * |x - y|)) volume := by
      have hlin := lintegral_exp_neg_abs_sub (a := 2 * k.re) (by linarith) x
      have hm : Measurable (fun y => Real.exp (-(2 * k.re) * |x - y|)) := by fun_prop
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      show ∫⁻ y, ‖Real.exp (-(2 * k.re) * |x - y|)‖ₑ < ∞
      have e : ∀ y, ‖Real.exp (-(2 * k.re) * |x - y|)‖ₑ =
          ENNReal.ofReal (Real.exp (-(2 * k.re) * |x - y|)) := fun y => by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp_rw [e]
      rw [hlin]; exact ENNReal.ofReal_lt_top
    refine (h1.const_mul (((2 * ‖k‖)⁻¹) ^ 2)).congr (Eventually.of_forall fun y => ?_)
    show ((2 * ‖k‖)⁻¹) ^ 2 * Real.exp (-(2 * k.re) * |x - y|) = ‖freeGKer k x y‖ ^ 2
    rw [norm_freeGKer, mul_pow, ← Real.exp_nat_mul]
    have e : (↑(2 : ℕ) : ℝ) * (-k.re * |x - y|) = -(2 * k.re) * |x - y| := by push_cast; ring
    rw [e]
  exact integrable_mul_of_memLp_two hk2 (Lp.memLp g)

/-- The free resolvent operator `freeG k = (k² - ∂²)⁻¹` on `L²(ℝ)` for `Re k > 0`. -/
noncomputable def freeG (k : ℂ) (hk : 0 < k.re) : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun g => (freeG_memLp hk g).toLp _
      map_add' := fun g₁ g₂ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        rw [Pi.add_apply, ← integral_add (freeG_row_integrable hk g₁ x)
          (freeG_row_integrable hk g₂ x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    (‖k‖ * k.re)⁻¹
    (fun g => by
      have hM : 0 ≤ (‖k‖ * k.re)⁻¹ := by positivity
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hbd := (schur_kerFun_memLp_and_bound (continuous_freeGKer k).measurable hM hM
        (lintegral_freeGKer_row hk) (lintegral_freeGKer_col hk) (Lp.memLp g)).2
      rw [Real.sqrt_mul_self hM] at hbd
      calc (eLpNorm (fun x => ∫ y, freeGKer k x y * g y) 2 volume).toReal ≤
          (ENNReal.ofReal (‖k‖ * k.re)⁻¹ * eLpNorm (g : ℝ → ℂ) 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hbd
        _ = (‖k‖ * k.re)⁻¹ * (eLpNorm (g : ℝ → ℂ) 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])

lemma freeG_ae {k : ℂ} (hk : 0 < k.re) (g : L2R) :
    (freeG k hk g : ℝ → ℂ) =ᵐ[volume] fun x => ∫ y, freeGKer k x y * g y :=
  MemLp.coeFn_toLp (freeG_memLp hk g)

lemma norm_freeG_le {k : ℂ} (hk : 0 < k.re) : ‖freeG k hk‖ ≤ (‖k‖ * k.re)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- `freeG k hk` maps into `H²(ℝ)` and solves `(k² - ∂²)(freeG k hk g) = g`. -/
theorem freeG_mem_H2_and_right {k : ℂ} (hk : 0 < k.re) (g : L2R) :
    ∃ hmem : freeG k hk g ∈ H2Domain,
      k ^ 2 • freeG k hk g - d2Op ⟨freeG k hk g, hmem⟩ = g := by
  have hk0 : k ≠ 0 := fun h => by rw [h, Complex.zero_re] at hk; exact lt_irrefl _ hk
  have hI_neg_int : ∀ x : ℝ,
      IntegrableOn (fun y : ℝ => Complex.exp (k * (y : ℂ)) * g y) (Iic x) volume := by
    intro x
    have h1 : MemLp (fun y : ℝ => Complex.exp (k * (y : ℂ))) 2 (volume.restrict (Iic x)) := by
      rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
      have he : (fun y : ℝ => ‖Complex.exp (k * (y : ℂ))‖ ^ 2) =
          fun y => Real.exp ((2 * k.re) * y) := by
        funext y
        rw [Complex.norm_exp, ← Real.exp_nat_mul]
        congr 1; simp [Complex.mul_re]; ring
      rw [he]
      exact integrableOn_exp_mul_Iic (by linarith) x
    exact h1.integrable_mul ((Lp.memLp g).restrict (Iic x))
  have hI_pos_int : ∀ x : ℝ,
      IntegrableOn (fun y : ℝ => Complex.exp (-k * (y : ℂ)) * g y) (Ioi x) volume := by
    intro x
    have h1 : MemLp (fun y : ℝ => Complex.exp (-k * (y : ℂ))) 2 (volume.restrict (Ioi x)) := by
      rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
      have he : (fun y : ℝ => ‖Complex.exp (-k * (y : ℂ))‖ ^ 2) =
          fun y => Real.exp (-(2 * k.re) * y) := by
        funext y
        rw [Complex.norm_exp, ← Real.exp_nat_mul]
        congr 1; simp [Complex.mul_re]; ring
      rw [he]
      exact integrableOn_exp_mul_Ioi (by linarith) x
    exact h1.integrable_mul ((Lp.memLp g).restrict (Ioi x))
  let Im : ℝ → ℂ := fun x => ∫ y in Iic x, Complex.exp (k * (y : ℂ)) * g y
  let Ip : ℝ → ℂ := fun x => ∫ y in Ioi x, Complex.exp (-k * (y : ℂ)) * g y
  let f : ℝ → ℂ := fun x =>
    (2 * k)⁻¹ * (Complex.exp (-k * (x : ℂ)) * Im x + Complex.exp (k * (x : ℂ)) * Ip x)
  let f' : ℝ → ℂ := fun x =>
    (2 : ℂ)⁻¹ * (-Complex.exp (-k * (x : ℂ)) * Im x + Complex.exp (k * (x : ℂ)) * Ip x)
  let f'' : ℝ → ℂ := fun x => k ^ 2 * f x - g x
  have hf_eq : ∀ x, f x = ∫ y, freeGKer k x y * g y := by
    intro x
    have h1 : EqOn (fun y => freeGKer k x y * g y)
        (fun y => (2 * k)⁻¹ * Complex.exp (-k * (x : ℂ)) * (Complex.exp (k * (y : ℂ)) * g y))
        (Iic x) := by
      intro y hy
      have hyx : y ≤ x := hy
      simp only [freeGKer, abs_of_nonneg (sub_nonneg.mpr hyx), Complex.ofReal_sub]
      rw [show -k * ((x : ℂ) - y) = -k * x + k * y by ring, Complex.exp_add]
      ring
    have h2 : EqOn (fun y => freeGKer k x y * g y)
        (fun y => (2 * k)⁻¹ * Complex.exp (k * (x : ℂ)) * (Complex.exp (-k * (y : ℂ)) * g y))
        (Ioi x) := by
      intro y hy
      have hxy : x < y := hy
      simp only [freeGKer, abs_of_neg (sub_neg.mpr hxy), Complex.ofReal_neg, Complex.ofReal_sub]
      rw [show -k * -((x : ℂ) - y) = k * x + -k * y by ring, Complex.exp_add]
      ring
    have hi1 : IntegrableOn (fun y => freeGKer k x y * g y) (Iic x) volume :=
      IntegrableOn.congr_fun ((hI_neg_int x).const_mul _) h1.symm measurableSet_Iic
    have hi2 : IntegrableOn (fun y => freeGKer k x y * g y) (Ioi x) volume :=
      IntegrableOn.congr_fun ((hI_pos_int x).const_mul _) h2.symm measurableSet_Ioi
    rw [← intervalIntegral.integral_Iic_add_Ioi hi1 hi2,
      setIntegral_congr_fun measurableSet_Iic h1, setIntegral_congr_fun measurableSet_Ioi h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    simp only [f, Im, Ip]; ring
  have hf'_memLp : MemLp f' 2 volume := by
    let Kd : ℝ × ℝ → ℂ := fun p =>
      (2 : ℂ)⁻¹ * (if p.1 < p.2 then 1 else -1) * Complex.exp (-k * ((|p.1 - p.2| : ℝ) : ℂ))
    have hKdm : Measurable Kd := by
      have hm1 : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then (1 : ℂ) else -1) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
          measurable_const
      have hm2 : Measurable (fun p : ℝ × ℝ => Complex.exp (-k * ((|p.1 - p.2| : ℝ) : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            ((continuous_fst.sub continuous_snd).abs.measurable)))
      exact (measurable_const.mul hm1).mul hm2
    have hKdn : ∀ x y, ‖Kd (x, y)‖ = (2 : ℝ)⁻¹ * Real.exp (-k.re * |x - y|) := fun x y => by
      simp only [Kd, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_exp]
      have hif : ‖(if x < y then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
      rw [hif, mul_one]
      congr 2; simp [Complex.mul_re]
    have hrow : ∀ x, ∫⁻ y, ‖Kd (x, y)‖ₑ ≤ ENNReal.ofReal (k.re⁻¹) := fun x => by
      have e : ∀ y, ‖Kd (x, y)‖ₑ =
          ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal (Real.exp (-k.re * |x - y|)) := fun y => by
        rw [← ofReal_norm, hKdn, ENNReal.ofReal_mul (by norm_num)]
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_abs_sub hk x,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); field_simp
    have hcol : ∀ y, ∫⁻ x, ‖Kd (x, y)‖ₑ ≤ ENNReal.ofReal (k.re⁻¹) := fun y => by
      have e : ∀ x, ‖Kd (x, y)‖ₑ = ‖Kd (y, x)‖ₑ := fun x => by
        rw [← ofReal_norm, ← ofReal_norm, hKdn, hKdn, abs_sub_comm]
      simp_rw [e]; exact hrow y
    have hsc := (schur_kerFun_memLp_and_bound hKdm (by positivity) (by positivity)
      hrow hcol (Lp.memLp g)).1
    have hf'_eq : f' = fun x => ∫ y, Kd (x, y) * g y := by
      funext x
      have h1 : EqOn (fun y => Kd (x, y) * g y)
          (fun y => (2 : ℂ)⁻¹ * (-Complex.exp (-k * (x : ℂ))) *
            (Complex.exp (k * (y : ℂ)) * g y)) (Iic x) := by
        intro y hy
        have hyx : y ≤ x := hy
        simp only [Kd, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hyx)),
          abs_of_nonneg (sub_nonneg.mpr hyx), Complex.ofReal_sub]
        rw [show -k * ((x : ℂ) - y) = -k * x + k * y by ring, Complex.exp_add]
        ring
      have h2 : EqOn (fun y => Kd (x, y) * g y)
          (fun y => (2 : ℂ)⁻¹ * Complex.exp (k * (x : ℂ)) *
            (Complex.exp (-k * (y : ℂ)) * g y)) (Ioi x) := by
        intro y hy
        have hxy : x < y := hy
        simp only [Kd, ite_eq_left_iff.mpr (fun h => absurd hxy h),
          abs_of_neg (sub_neg.mpr hxy), Complex.ofReal_neg, Complex.ofReal_sub]
        rw [show -k * -((x : ℂ) - y) = k * x + -k * y by ring, Complex.exp_add]
        ring
      have hi1 : IntegrableOn (fun y => Kd (x, y) * g y) (Iic x) volume :=
        IntegrableOn.congr_fun ((hI_neg_int x).const_mul _) h1.symm measurableSet_Iic
      have hi2 : IntegrableOn (fun y => Kd (x, y) * g y) (Ioi x) volume :=
        IntegrableOn.congr_fun ((hI_pos_int x).const_mul _) h2.symm measurableSet_Ioi
      rw [← intervalIntegral.integral_Iic_add_Ioi hi1 hi2,
        setIntegral_congr_fun measurableSet_Iic h1, setIntegral_congr_fun measurableSet_Ioi h2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      simp only [f', Im, Ip]; ring
    rw [hf'_eq]; exact hsc
  have hIm_int : ∀ a b : ℝ,
      IntervalIntegrable (fun y : ℝ => Complex.exp (k * (y : ℂ)) * g y) volume a b := by
    intro a b
    have h1 : IntegrableOn (fun y : ℝ => Complex.exp (k * (y : ℂ)) * g y)
        (Icc (min a b) (max a b)) volume :=
      (hI_neg_int (max a b)).mono_set fun y hy => hy.2
    rw [intervalIntegrable_iff]
    exact h1.mono_set fun y hy => by
      rw [uIoc_eq_union] at hy
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_trans (min_le_left _ _) h1.le, le_trans h2 (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) h1.le, le_trans h2 (le_max_left _ _)⟩
  have hIp_int : ∀ a b : ℝ,
      IntervalIntegrable (fun y : ℝ => -(Complex.exp (-k * (y : ℂ)) * g y)) volume a b := by
    intro a b
    have h1 : IntegrableOn (fun y : ℝ => Complex.exp (-k * (y : ℂ)) * g y)
        (Icc (min a b) (max a b)) volume :=
      (hI_pos_int (min a b - 1)).mono_set fun y hy => mem_Ioi.mpr (by linarith [hy.1])
    rw [intervalIntegrable_iff]
    exact (h1.neg).mono_set fun y hy => by
      rw [uIoc_eq_union] at hy
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_trans (min_le_left _ _) h1.le, le_trans h2 (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) h1.le, le_trans h2 (le_max_left _ _)⟩
  have hIm_ac : ∀ a b : ℝ, Im b - Im a = ∫ t in a..b, Complex.exp (k * (t : ℂ)) * g t :=
    fun a b => intervalIntegral.integral_Iic_sub_Iic (hI_neg_int a) (hI_neg_int b)
  have hIp_ac : ∀ a b : ℝ, Ip b - Ip a = ∫ t in a..b, -(Complex.exp (-k * (t : ℂ)) * g t) := by
    intro a b
    simp only [Ip]
    rw [intervalIntegral.integral_neg]
    rcases le_total a b with hab | hba
    · have hsub := intervalIntegral.integral_Ioi_sub_Ioi (hI_pos_int a) hab
      linear_combination -hsub
    · have hsub := intervalIntegral.integral_Ioi_sub_Ioi (hI_pos_int b) hba
      rw [intervalIntegral.integral_symm]
      linear_combination hsub
  have hexp_neg_ac : ∀ a b : ℝ, Complex.exp (-k * (b : ℂ)) - Complex.exp (-k * (a : ℂ)) =
      ∫ t in a..b, -k * Complex.exp (-k * (t : ℂ)) := fun a b => by
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => Complex.exp (-k * (t : ℂ)))
        (-k * Complex.exp (-k * (t : ℂ))) t := fun t _ => by
      have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-k)).cexp)
      refine h.congr_deriv ?_; simp; ring
    have hc : Continuous fun t : ℝ => -k * Complex.exp (-k * (t : ℂ)) := by fun_prop
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)).symm
  have hexp_pos_ac : ∀ a b : ℝ, Complex.exp (k * (b : ℂ)) - Complex.exp (k * (a : ℂ)) =
      ∫ t in a..b, k * Complex.exp (k * (t : ℂ)) := fun a b => by
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => Complex.exp (k * (t : ℂ)))
        (k * Complex.exp (k * (t : ℂ))) t := fun t _ => by
      have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k).cexp)
      refine h.congr_deriv ?_; simp; ring
    have hc : Continuous fun t : ℝ => k * Complex.exp (k * (t : ℂ)) := by fun_prop
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)).symm
  have hterm1 : ∀ a b : ℝ, a ≤ b →
      Complex.exp (-k * (b : ℂ)) * Im b - Complex.exp (-k * (a : ℂ)) * Im a =
        ∫ t in a..b, (-k * Complex.exp (-k * (t : ℂ)) * Im t + g t) := by
    intro a b hab
    have h := ibp_ac_interval (fun a b => (by fun_prop : Continuous fun t : ℝ =>
      -k * Complex.exp (-k * (t : ℂ))).intervalIntegrable a b) hIm_int hexp_neg_ac hIm_ac hab
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have he : Complex.exp (-k * (t : ℂ)) * Complex.exp (k * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc -k * Complex.exp (-k * (t : ℂ)) * Im t +
          Complex.exp (-k * (t : ℂ)) * (Complex.exp (k * (t : ℂ)) * g t) =
        -k * Complex.exp (-k * (t : ℂ)) * Im t +
          (Complex.exp (-k * (t : ℂ)) * Complex.exp (k * (t : ℂ))) * g t := by ring
      _ = -k * Complex.exp (-k * (t : ℂ)) * Im t + g t := by rw [he, one_mul]
  have hterm2 : ∀ a b : ℝ, a ≤ b →
      Complex.exp (k * (b : ℂ)) * Ip b - Complex.exp (k * (a : ℂ)) * Ip a =
        ∫ t in a..b, (k * Complex.exp (k * (t : ℂ)) * Ip t - g t) := by
    intro a b hab
    have h := ibp_ac_interval (fun a b => (by fun_prop : Continuous fun t : ℝ =>
      k * Complex.exp (k * (t : ℂ))).intervalIntegrable a b) hIp_int hexp_pos_ac hIp_ac hab
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have he : Complex.exp (k * (t : ℂ)) * Complex.exp (-k * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc k * Complex.exp (k * (t : ℂ)) * Ip t +
          Complex.exp (k * (t : ℂ)) * -(Complex.exp (-k * (t : ℂ)) * g t) =
        k * Complex.exp (k * (t : ℂ)) * Ip t -
          (Complex.exp (k * (t : ℂ)) * Complex.exp (-k * (t : ℂ))) * g t := by ring
      _ = k * Complex.exp (k * (t : ℂ)) * Ip t - g t := by rw [he, one_mul]
  have hIm_c : Continuous Im := continuous_of_forall_intervalIntegral hIm_int hIm_ac
  have hIp_c : Continuous Ip := continuous_of_forall_intervalIntegral hIp_int hIp_ac
  have hf'_c : Continuous f' := by
    simp only [f']
    exact continuous_const.mul
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg.mul
        hIm_c).add
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hIp_c))
  have hf_int : ∀ a b : ℝ, f b - f a = ∫ t in a..b, f' t := by
    have hle : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, f' t := by
      intro a b hab
      have h1 := hterm1 a b hab
      have h2 := hterm2 a b hab
      have hi1 : IntervalIntegrable (fun t => -k * Complex.exp (-k * (t : ℂ)) * Im t + g t)
          volume a b :=
        ((by fun_prop : Continuous fun t : ℝ =>
          -k * Complex.exp (-k * (t : ℂ)) * Im t).intervalIntegrable a b).add
          (memLp_two_intervalIntegrable (Lp.memLp g) a b)
      have hi2 : IntervalIntegrable (fun t => k * Complex.exp (k * (t : ℂ)) * Ip t - g t)
          volume a b :=
        ((by fun_prop : Continuous fun t : ℝ =>
          k * Complex.exp (k * (t : ℂ)) * Ip t).intervalIntegrable a b).sub
          (memLp_two_intervalIntegrable (Lp.memLp g) a b)
      have hadd : (Complex.exp (-k * (b : ℂ)) * Im b - Complex.exp (-k * (a : ℂ)) * Im a) +
          (Complex.exp (k * (b : ℂ)) * Ip b - Complex.exp (k * (a : ℂ)) * Ip a) =
          ∫ t in a..b, (k * (-Complex.exp (-k * (t : ℂ)) * Im t +
            Complex.exp (k * (t : ℂ)) * Ip t)) := by
        rw [h1, h2, ← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun t _ => ?_; ring
      have := congrArg (fun z => (2 * k)⁻¹ * z) hadd
      rw [← intervalIntegral.integral_const_mul] at this
      calc f b - f a = (2 * k)⁻¹ *
            ((Complex.exp (-k * (b : ℂ)) * Im b - Complex.exp (-k * (a : ℂ)) * Im a) +
            (Complex.exp (k * (b : ℂ)) * Ip b - Complex.exp (k * (a : ℂ)) * Ip a)) := by
              simp only [f]; ring
        _ = ∫ t in a..b, (2 * k)⁻¹ * (k * (-Complex.exp (-k * (t : ℂ)) * Im t +
              Complex.exp (k * (t : ℂ)) * Ip t)) := this
        _ = ∫ t in a..b, f' t := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            simp only [f']; field_simp
    intro a b
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · rw [intervalIntegral.integral_symm, ← hle b a hba]; ring
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x := fun x => by
    have heq : f = fun y => f 0 + ∫ t in (0 : ℝ)..y, f' t := by
      funext y; linear_combination hf_int 0 y
    rw [heq]
    exact ((hf'_c.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
  have hf'_int : ∀ a b : ℝ, f' b - f' a = ∫ t in a..b, f'' t := by
    have hle : ∀ a b : ℝ, a ≤ b → f' b - f' a = ∫ t in a..b, f'' t := by
      intro a b hab
      have h1 := hterm1 a b hab
      have h2 := hterm2 a b hab
      have hi1 : IntervalIntegrable (fun t => -k * Complex.exp (-k * (t : ℂ)) * Im t + g t)
          volume a b :=
        ((by fun_prop : Continuous fun t : ℝ =>
          -k * Complex.exp (-k * (t : ℂ)) * Im t).intervalIntegrable a b).add
          (memLp_two_intervalIntegrable (Lp.memLp g) a b)
      have hi2 : IntervalIntegrable (fun t => k * Complex.exp (k * (t : ℂ)) * Ip t - g t)
          volume a b :=
        ((by fun_prop : Continuous fun t : ℝ =>
          k * Complex.exp (k * (t : ℂ)) * Ip t).intervalIntegrable a b).sub
          (memLp_two_intervalIntegrable (Lp.memLp g) a b)
      have hsub : (Complex.exp (k * (b : ℂ)) * Ip b - Complex.exp (k * (a : ℂ)) * Ip a) -
          (Complex.exp (-k * (b : ℂ)) * Im b - Complex.exp (-k * (a : ℂ)) * Im a) =
          ∫ t in a..b, (k * (Complex.exp (-k * (t : ℂ)) * Im t +
            Complex.exp (k * (t : ℂ)) * Ip t) - 2 * g t) := by
        rw [h2, h1, ← intervalIntegral.integral_sub hi2 hi1]
        refine intervalIntegral.integral_congr fun t _ => ?_; ring
      have := congrArg (fun z => (2 : ℂ)⁻¹ * z) hsub
      rw [← intervalIntegral.integral_const_mul] at this
      calc f' b - f' a = (2 : ℂ)⁻¹ *
            ((Complex.exp (k * (b : ℂ)) * Ip b - Complex.exp (k * (a : ℂ)) * Ip a) -
            (Complex.exp (-k * (b : ℂ)) * Im b - Complex.exp (-k * (a : ℂ)) * Im a)) := by
              simp only [f']; ring
        _ = ∫ t in a..b, (2 : ℂ)⁻¹ * (k * (Complex.exp (-k * (t : ℂ)) * Im t +
              Complex.exp (k * (t : ℂ)) * Ip t) - 2 * g t) := this
        _ = ∫ t in a..b, f'' t := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            simp only [f'', f]; field_simp
    intro a b
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · rw [intervalIntegral.integral_symm, ← hle b a hba]; ring
  have hf_ae : (freeG k hk g : ℝ → ℂ) =ᵐ[volume] f := by
    filter_upwards [freeG_ae hk g] with x hx
    rw [hx, hf_eq]
  have hf_memLp : MemLp f 2 volume := (Lp.memLp (freeG k hk g)).ae_eq hf_ae
  have hf''_memLp : MemLp f'' 2 volume := (hf_memLp.const_mul (k ^ 2)).sub (Lp.memLp g)
  have hrep : IsH2Rep (freeG k hk g) f f' f'' :=
    ⟨hf_ae, hf'_memLp, hf''_memLp, hf_deriv, hf'_int⟩
  have hmem : freeG k hk g ∈ H2Domain := ⟨f, f', f'', hrep⟩
  refine ⟨hmem, ?_⟩
  rw [d2Op_eq_toLp (u := ⟨freeG k hk g, hmem⟩) hrep]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (k ^ 2 • freeG k hk g) (hf''_memLp.toLp f''),
    Lp.coeFn_smul (k ^ 2) (freeG k hk g), hf_ae, hf''_memLp.coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  simp only [f'']; ring

/-- **The free resolvent `G_Ω = (Ω - ∂²)⁻¹`** on `Complex.slitPlane = ℂ \ (-∞, 0]`. -/
noncomputable def GRes (Ω : ℂ) : L2R →L[ℂ] L2R :=
  open Classical in
  if h : Ω ∈ slitPlane then freeG (slitSqrt Ω) (slitSqrt_re_pos h) else 0

lemma GRes_eq_freeG_of_mem {Ω : ℂ} (hΩ : Ω ∈ slitPlane) :
    GRes Ω = freeG (slitSqrt Ω) (slitSqrt_re_pos hΩ) := by
  unfold GRes; simp [hΩ]

lemma GRes_eq_freeG {k : ℂ} (hk : 0 < k.re) : GRes (k ^ 2) = freeG k hk := by
  rw [GRes_eq_freeG_of_mem (sq_mem_slitPlane hk)]
  have heq : slitSqrt (k ^ 2) = k := slitSqrt_sq_cancel hk
  ext1 g; apply Lp.ext
  filter_upwards [freeG_ae (slitSqrt_re_pos (sq_mem_slitPlane hk)) g, freeG_ae hk g] with x h1 h2
  rw [h1, h2, heq]

lemma GRes_norm_le {Ω : ℂ} (hΩ : Ω ∈ slitPlane) :
    ‖GRes Ω‖ ≤ (‖slitSqrt Ω‖ * (slitSqrt Ω).re)⁻¹ := by
  rw [GRes_eq_freeG_of_mem hΩ]; exact norm_freeG_le _

/-- Injectivity of `Ω - ∂²` on `H²(ℝ)` for `Ω ∈ slitPlane`. -/
lemma d2Op_injective_of_slitPlane {Ω : ℂ} (hΩ : Ω ∈ slitPlane) (u : H2Domain)
    (hu : Ω • (u : L2R) - d2Op u = 0) : (u : L2R) = 0 := by
  have h1 : ⟪(u : L2R), Ω • (u : L2R) - d2Op u⟫_ℂ = 0 := by rw [hu, inner_zero_right]
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_d2Op] at h1
  have h2 : Ω * ((‖(u : L2R)‖ ^ 2 : ℝ) : ℂ) + ((‖h2DerivLp u‖ ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast at h1 ⊢; linear_combination h1
  rw [mem_slitPlane_iff] at hΩ
  have hnsq : ‖(u : L2R)‖ ^ 2 = 0 := by
    rcases hΩ with hre | him
    · have h := congrArg Complex.re h2
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.zero_re] at h
      nlinarith [sq_nonneg ‖(u : L2R)‖, sq_nonneg ‖h2DerivLp u‖]
    · have h := congrArg Complex.im h2
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add, add_zero, Complex.zero_im] at h
      exact (mul_eq_zero.mp h).resolve_left him
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)

lemma GRes_mem_H2 {Ω : ℂ} (hΩ : Ω ∈ slitPlane) (g : L2R) : GRes Ω g ∈ H2Domain := by
  rw [GRes_eq_freeG_of_mem hΩ]
  exact (freeG_mem_H2_and_right (slitSqrt_re_pos hΩ) g).1

lemma GRes_right {Ω : ℂ} (hΩ : Ω ∈ slitPlane) (g : L2R) :
    Ω • GRes Ω g - d2Op ⟨GRes Ω g, GRes_mem_H2 hΩ g⟩ = g := by
  have hk : 0 < (slitSqrt Ω).re := slitSqrt_re_pos hΩ
  have h := (freeG_mem_H2_and_right hk g).2
  have hGe : GRes Ω g = freeG (slitSqrt Ω) hk g := congrFun (congrArg DFunLike.coe (GRes_eq_freeG_of_mem hΩ)) g
  have hsub : (⟨GRes Ω g, GRes_mem_H2 hΩ g⟩ : H2Domain) =
      ⟨freeG (slitSqrt Ω) hk g, (freeG_mem_H2_and_right hk g).1⟩ := Subtype.ext hGe
  rw [hsub, hGe]
  have heq : Ω • freeG (slitSqrt Ω) hk g = (slitSqrt Ω) ^ 2 • freeG (slitSqrt Ω) hk g :=
    congrArg (· • freeG (slitSqrt Ω) hk g) (slitSqrt_sq hΩ).symm
  rw [heq]
  exact h

lemma eq_of_d2Op_eq {Ω : ℂ} (hΩ : Ω ∈ slitPlane) (v u : H2Domain)
    (h : Ω • (v : L2R) - d2Op v = Ω • (u : L2R) - d2Op u) : (v : L2R) = u := by
  have h0 : Ω • ((v - u : H2Domain) : L2R) - d2Op (v - u) = 0 := by
    rw [Submodule.coe_sub, map_sub, smul_sub, sub_sub_sub_comm, h, sub_self]
  have := d2Op_injective_of_slitPlane hΩ (v - u) h0
  rw [Submodule.coe_sub, sub_eq_zero] at this
  exact this

lemma GRes_left {Ω : ℂ} (hΩ : Ω ∈ slitPlane) (u : H2Domain) :
    GRes Ω (Ω • (u : L2R) - d2Op u) = u :=
  eq_of_d2Op_eq hΩ ⟨GRes Ω (Ω • (u : L2R) - d2Op u), GRes_mem_H2 hΩ _⟩ u (GRes_right hΩ _)

/-- **`GRes` is the two-sided resolvent of `∂²` on `Complex.slitPlane`**. -/
theorem GRes_isResolventOn : IsResolventOn d2Op slitPlane GRes :=
  ⟨fun _ hΩ g => GRes_mem_H2 hΩ g, fun _ hΩ g => GRes_right hΩ g, fun _ hΩ u => GRes_left hΩ u⟩

/-- Holomorphy of any resolvent family on an open set (via the resolvent identity and Neumann
series). -/
lemma differentiableOn_of_isResolventOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) (hU : IsOpen U) : DifferentiableOn ℂ R U := by
  intro z₀ hz₀
  set R₀ := R z₀ with hR₀
  have hball_open : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have hloc : ∀ᶠ z in 𝓝 z₀, R z = R₀ * Ring.inverse (1 + (z - z₀) • R₀) := by
    have hsmall : {z : ℂ | ‖z - z₀‖ * ‖R₀‖ < 1} ∈ 𝓝 z₀ := by
      have hc : Continuous fun z : ℂ => ‖z - z₀‖ * ‖R₀‖ := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show ‖z₀ - z₀‖ * ‖R₀‖ < 1 by simp))
    filter_upwards [hball_open, hsmall] with z hz hlt
    have hnorm : ‖-((z - z₀) • R₀)‖ < 1 := by
      rw [norm_neg, norm_smul]; exact hlt
    have hu : IsUnit (1 + (z - z₀) • R₀) := by
      have : 1 + (z - z₀) • R₀ = (Units.oneSub (-((z - z₀) • R₀)) hnorm : E →L[ℂ] E) := by
        simp [Units.val_oneSub]
      rw [this]; exact Units.isUnit _
    have hid : R z * (1 + (z - z₀) • R₀) = R₀ := by
      rw [mul_add, mul_one, mul_smul_comm, H.comm hz hz₀]
      have h := H.identity hz₀ hz
      linear_combination (norm := module) (-1 : ℂ) • h
    calc R z = R z * ((1 + (z - z₀) • R₀) * Ring.inverse (1 + (z - z₀) • R₀)) := by
          rw [Ring.mul_inverse_cancel _ hu, mul_one]
      _ = (R z * (1 + (z - z₀) • R₀)) * Ring.inverse (1 + (z - z₀) • R₀) := by rw [mul_assoc]
      _ = R₀ * Ring.inverse (1 + (z - z₀) • R₀) := by rw [hid]
  have hd : DifferentiableAt ℂ (fun z => R₀ * Ring.inverse (1 + (z - z₀) • R₀)) z₀ := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 : E →L[ℂ] E) + (z - z₀) • R₀) z₀ :=
      (differentiableAt_const _).add ((differentiableAt_id.sub (differentiableAt_const z₀)).smul
        (differentiableAt_const R₀))
    have h1u : IsUnit ((1 : E →L[ℂ] E) + (z₀ - z₀) • R₀) := by simp
    exact (differentiableAt_const R₀).mul (h1.inverse h1u)
  exact (hd.congr_of_eventuallyEq hloc).differentiableWithinAt

theorem GRes_differentiableOn : DifferentiableOn ℂ GRes slitPlane :=
  differentiableOn_of_isResolventOn GRes_isResolventOn isOpen_slitPlane

/-! ### The perturbed scalar resolvent `R_z = (z - ∂² + q)⁻¹` -/

/-- **Rotated coercivity for `ℓ² - ∂² + q`** (`Re ℓ > 0`):
`‖ℓ‖ * ℓ.re * ‖u‖ ≤ ‖(ℓ² - ∂² + q) u‖`. -/
theorem d2SubQ_coercive {ℓ : ℂ} (hℓ : 0 < ℓ.re) (u : H2Domain) :
    ‖ℓ‖ * ℓ.re * ‖(u : L2R)‖ ≤ ‖ℓ ^ 2 • (u : L2R) - d2SubQ u‖ := by
  obtain ⟨rq, hrq0, hrq⟩ := inner_self_qMult (u : L2R)
  have hpair : ⟪(u : L2R), ℓ ^ 2 • (u : L2R) - d2SubQ u⟫_ℂ =
      ℓ ^ 2 * ((‖(u : L2R)‖ ^ 2 : ℝ) : ℂ) + ((‖h2DerivLp u‖ ^ 2 + rq : ℝ) : ℂ) := by
    have hself : ⟪(u : L2R), (u : L2R)⟫_ℂ = ((‖(u : L2R)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    simp only [d2SubQ, LinearMap.coe_mk, AddHom.coe_mk, sub_sub_eq_add_sub,
      inner_sub_right, inner_add_right, inner_smul_right, hself, inner_self_d2Op, hrq,
      Complex.ofReal_add]
    ring
  have hrot : (conj ℓ * ⟪(u : L2R), ℓ ^ 2 • (u : L2R) - d2SubQ u⟫_ℂ).re =
      ℓ.re * (‖ℓ‖ ^ 2 * ‖(u : L2R)‖ ^ 2 + (‖h2DerivLp u‖ ^ 2 + rq)) := by
    rw [hpair, mul_add]
    have e1 : conj ℓ * (ℓ ^ 2 * ((‖(u : L2R)‖ ^ 2 : ℝ) : ℂ)) =
        ℓ * ((‖ℓ‖ ^ 2 * ‖(u : L2R)‖ ^ 2 : ℝ) : ℂ) := by
      have hcc : conj ℓ * ℓ = ((‖ℓ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; norm_cast
      calc conj ℓ * (ℓ ^ 2 * ((‖(u : L2R)‖ ^ 2 : ℝ) : ℂ)) =
          (conj ℓ * ℓ) * ℓ * ((‖(u : L2R)‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = ℓ * ((‖ℓ‖ ^ 2 * ‖(u : L2R)‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]; push_cast; ring
    rw [e1, Complex.add_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, mul_zero, sub_zero]
    ring
  have hle : ℓ.re * (‖ℓ‖ ^ 2 * ‖(u : L2R)‖ ^ 2) ≤
      ‖ℓ‖ * (‖(u : L2R)‖ * ‖ℓ ^ 2 • (u : L2R) - d2SubQ u‖) := by
    have hE0 : 0 ≤ ‖h2DerivLp u‖ ^ 2 + rq := add_nonneg (sq_nonneg _) hrq0
    calc ℓ.re * (‖ℓ‖ ^ 2 * ‖(u : L2R)‖ ^ 2) ≤
        ℓ.re * (‖ℓ‖ ^ 2 * ‖(u : L2R)‖ ^ 2 + (‖h2DerivLp u‖ ^ 2 + rq)) := by nlinarith
      _ = (conj ℓ * ⟪(u : L2R), ℓ ^ 2 • (u : L2R) - d2SubQ u⟫_ℂ).re := hrot.symm
      _ ≤ ‖conj ℓ * ⟪(u : L2R), ℓ ^ 2 • (u : L2R) - d2SubQ u⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖ℓ‖ * ‖⟪(u : L2R), ℓ ^ 2 • (u : L2R) - d2SubQ u⟫_ℂ‖ := by
          rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖ℓ‖ * (‖(u : L2R)‖ * ‖ℓ ^ 2 • (u : L2R) - d2SubQ u‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  have hℓn : 0 < ‖ℓ‖ := norm_pos_iff.mpr fun h => by
    rw [h, Complex.zero_re] at hℓ; exact lt_irrefl _ hℓ
  by_cases hu0 : ‖(u : L2R)‖ = 0
  · rw [hu0, mul_zero]; exact norm_nonneg _
  · have hupos : 0 < ‖(u : L2R)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have hprod : 0 < ‖ℓ‖ * ‖(u : L2R)‖ := mul_pos hℓn hupos
    have hfac : (‖ℓ‖ * ‖(u : L2R)‖) * (‖ℓ‖ * ℓ.re * ‖(u : L2R)‖) ≤
        (‖ℓ‖ * ‖(u : L2R)‖) * ‖ℓ ^ 2 • (u : L2R) - d2SubQ u‖ := by
      nlinarith
    exact le_of_mul_le_mul_left hfac hprod

/-- Coercivity in the `z ∈ slitPlane` form. -/
lemma d2SubQ_coercive_slit {z : ℂ} (hz : z ∈ slitPlane) (u : H2Domain) :
    ‖slitSqrt z‖ * (slitSqrt z).re * ‖(u : L2R)‖ ≤ ‖z • (u : L2R) - d2SubQ u‖ := by
  have h := d2SubQ_coercive (slitSqrt_re_pos hz) u
  rwa [slitSqrt_sq hz] at h

/-- Existence of a right inverse of `z - d2SubQ` mapping into `H²(ℝ)`. -/
def HasD2SubQRightInv (z : ℂ) : Prop :=
  ∃ R : L2R →L[ℂ] L2R, ∃ hm : ∀ g, R g ∈ H2Domain,
    ∀ g, z • R g - d2SubQ ⟨R g, hm g⟩ = g

lemma norm_le_of_d2SubQRightInv {z : ℂ} (hz : z ∈ slitPlane) {R : L2R →L[ℂ] L2R}
    (hm : ∀ g, R g ∈ H2Domain) (hr : ∀ g, z • R g - d2SubQ ⟨R g, hm g⟩ = g) :
    ‖R‖ ≤ (‖slitSqrt z‖ * (slitSqrt z).re)⁻¹ := by
  have hpos : 0 < ‖slitSqrt z‖ * (slitSqrt z).re :=
    mul_pos (norm_pos_iff.mpr (slitSqrt_ne_zero hz)) (slitSqrt_re_pos hz)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have hc := d2SubQ_coercive_slit hz ⟨R g, hm g⟩
  rw [hr g] at hc
  rw [inv_mul_eq_div, le_div_iff₀' hpos]
  exact hc

lemma hasD2SubQRightInv_one : HasD2SubQRightInv 1 := by
  have h54 : ((5 / 4 : ℝ) : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; left; norm_num
  set G0 : L2R →L[ℂ] L2R := GRes ((5 / 4 : ℝ) : ℂ) with hG0
  have hG0n : ‖G0‖ ≤ 4 / 5 := by
    have h := GRes_norm_le h54
    rw [slitSqrt_ofReal (by norm_num)] at h
    have hsq : ‖((Real.sqrt (5 / 4) : ℝ) : ℂ)‖ * ((Real.sqrt (5 / 4) : ℝ) : ℂ).re = 5 / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Complex.ofReal_re, Real.mul_self_sqrt (by norm_num)]
    rw [hsq] at h
    rw [hG0]
    exact h.trans (by norm_num)
  set Q0 : L2R →L[ℂ] L2R := qMult - ((1 / 4 : ℝ) : ℂ) • (1 : L2R →L[ℂ] L2R) with hQ0
  have hQ0n : ‖Q0‖ ≤ 1 / 4 := by
    have hsub : Q0 = multOp (fun x => innerQ x - 1 / 4)
        (continuous_innerQ.sub continuous_const).measurable (1 / 4) (by norm_num) (fun x => by
          rw [abs_le]; have := innerQ_pos' x; have := innerQ_le_half x; constructor <;> linarith) := by
      ext1 g; apply Lp.ext
      filter_upwards [Lp.coeFn_sub (qMult g) (((1 / 4 : ℝ) : ℂ) • g), qMult_ae g,
        Lp.coeFn_smul (((1 / 4 : ℝ) : ℂ)) g, multOp_ae (m := fun x => innerQ x - 1 / 4) _ _ _ g]
        with x h1 h2 h3 h4
      change ((qMult g - ((1 / 4 : ℝ) : ℂ) • g : L2R) : ℝ → ℂ) x = _
      rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
      push_cast; ring
    rw [hsub]
    exact norm_multOp_le _ _ _
  have hB : ‖-(Q0 * G0)‖ < 1 := by
    rw [norm_neg]
    calc ‖Q0 * G0‖ ≤ ‖Q0‖ * ‖G0‖ := norm_mul_le _ _
      _ ≤ (1 / 4) * (4 / 5) := mul_le_mul hQ0n hG0n (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  set U : (L2R →L[ℂ] L2R)ˣ := Units.oneSub (-(Q0 * G0)) hB with hU
  have hUval : (U : L2R →L[ℂ] L2R) = 1 + Q0 * G0 := by
    rw [hU, Units.val_oneSub, sub_neg_eq_add]
  refine ⟨G0 * (U⁻¹ : (L2R →L[ℂ] L2R)ˣ).val, fun g => GRes_isResolventOn.mem _ h54 _, fun g => ?_⟩
  set y : L2R := (U⁻¹ : (L2R →L[ℂ] L2R)ˣ).val g with hy
  have hGr := GRes_isResolventOn.right _ h54 y
  change (1 : ℂ) • G0 y - (d2Op ⟨G0 y, GRes_isResolventOn.mem _ h54 y⟩ - qMult (G0 y)) = g
  have h1 : (1 : ℂ) • G0 y - (d2Op ⟨G0 y, GRes_isResolventOn.mem _ h54 y⟩ - qMult (G0 y)) =
      (((5 / 4 : ℝ) : ℂ) • G0 y - d2Op ⟨G0 y, GRes_isResolventOn.mem _ h54 y⟩) + Q0 (G0 y) := by
    rw [one_smul, hQ0]
    change G0 y - (d2Op ⟨G0 y, GRes_isResolventOn.mem _ h54 y⟩ - qMult (G0 y)) =
      (((5 / 4 : ℝ) : ℂ) • G0 y - d2Op ⟨G0 y, GRes_isResolventOn.mem _ h54 y⟩) +
        (qMult (G0 y) - ((1 / 4 : ℝ) : ℂ) • G0 y)
    have e : (((5 / 4 : ℝ) : ℂ) - ((1 / 4 : ℝ) : ℂ)) • G0 y = G0 y := by
      rw [← Complex.ofReal_sub]; norm_num
    rw [sub_smul] at e
    linear_combination (norm := module) (-1 : ℂ) • e
  rw [h1, hGr]
  have h2 : y + Q0 (G0 y) = (U : L2R →L[ℂ] L2R) y := by
    rw [hUval]; rfl
  rw [h2, hy]
  change ((U : L2R →L[ℂ] L2R) * (U⁻¹ : (L2R →L[ℂ] L2R)ˣ).val) g = g
  rw [U.mul_inv]; rfl

lemma hasD2SubQRightInv_near {z₀ z : ℂ} (hz₀ : z₀ ∈ slitPlane)
    (h0 : HasD2SubQRightInv z₀) (hnear : ‖z - z₀‖ < ‖slitSqrt z₀‖ * (slitSqrt z₀).re) :
    HasD2SubQRightInv z := by
  obtain ⟨R₀, hm₀, hr₀⟩ := h0
  have hR₀n := norm_le_of_d2SubQRightInv hz₀ hm₀ hr₀
  have hpos : 0 < ‖slitSqrt z₀‖ * (slitSqrt z₀).re :=
    mul_pos (norm_pos_iff.mpr (slitSqrt_ne_zero hz₀)) (slitSqrt_re_pos hz₀)
  have hlt : ‖-((z - z₀) • R₀)‖ < 1 := by
    rw [norm_neg, norm_smul]
    calc ‖z - z₀‖ * ‖R₀‖ ≤ ‖z - z₀‖ * (‖slitSqrt z₀‖ * (slitSqrt z₀).re)⁻¹ :=
          mul_le_mul_of_nonneg_left hR₀n (norm_nonneg _)
      _ < 1 := by rw [← div_eq_mul_inv, div_lt_one hpos]; exact hnear
  set U : (L2R →L[ℂ] L2R)ˣ := Units.oneSub (-((z - z₀) • R₀)) hlt
  have hUval : (U : L2R →L[ℂ] L2R) = 1 + (z - z₀) • R₀ := by
    simp [U, Units.val_oneSub]
  refine ⟨R₀ * (U⁻¹ : (L2R →L[ℂ] L2R)ˣ).val, fun g => hm₀ _, fun g => ?_⟩
  set y : L2R := (U⁻¹ : (L2R →L[ℂ] L2R)ˣ).val g with hy
  have h1 : z • R₀ y - d2SubQ ⟨R₀ y, hm₀ y⟩ = (z₀ • R₀ y - d2SubQ ⟨R₀ y, hm₀ y⟩) + (z - z₀) • R₀ y := by
    rw [sub_smul]; abel
  change z • R₀ y - d2SubQ ⟨R₀ y, hm₀ y⟩ = g
  rw [h1, hr₀ y]
  have h2 : y + (z - z₀) • R₀ y = (U : L2R →L[ℂ] L2R) y := by
    rw [hUval]; rfl
  rw [h2, hy]
  change ((U : L2R →L[ℂ] L2R) * (U⁻¹ : (L2R →L[ℂ] L2R)ˣ).val) g = g
  rw [U.mul_inv]; rfl

/-- **Existence of `(z - ∂² + q)⁻¹` on all of `Complex.slitPlane`** by connectedness. -/
theorem hasD2SubQRightInv_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : HasD2SubQRightInv z := by
  set S : Set ℂ := {w | w ∈ slitPlane ∧ HasD2SubQRightInv w} with hSdef
  set T : Set ℂ := {w | w ∈ slitPlane ∧ ¬ HasD2SubQRightInv w} with hTdef
  have hSopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro w hw
    have hpos : 0 < ‖slitSqrt w‖ * (slitSqrt w).re :=
      mul_pos (norm_pos_iff.mpr (slitSqrt_ne_zero hw.1)) (slitSqrt_re_pos hw.1)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_slitPlane w hw.1
    refine ⟨min r (‖slitSqrt w‖ * (slitSqrt w).re), lt_min hr hpos, fun w' hw' => ?_⟩
    rw [mem_ball, dist_eq_norm] at hw'
    exact ⟨hball (mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (min_le_left _ _))),
      hasD2SubQRightInv_near hw.1 hw.2 (lt_of_lt_of_le hw' (min_le_right _ _))⟩
  have hTopen : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro w hw
    have hpos : 0 < ‖slitSqrt w‖ * (slitSqrt w).re :=
      mul_pos (norm_pos_iff.mpr (slitSqrt_ne_zero hw.1)) (slitSqrt_re_pos hw.1)
    have hcont : ContinuousAt (fun z => ‖slitSqrt z‖ * (slitSqrt z).re) w := by
      have hc : ContinuousAt slitSqrt w :=
        continuousOn_slitSqrt.continuousAt (isOpen_slitPlane.mem_nhds hw.1)
      exact hc.norm.mul (Complex.continuous_re.continuousAt.comp hc)
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_slitPlane w hw.1
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (lt_mem_nhds (show ‖slitSqrt w‖ * (slitSqrt w).re / 2 <
        ‖slitSqrt w‖ * (slitSqrt w).re by linarith)))
    set ρ := min (min r₁ r₂) (‖slitSqrt w‖ * (slitSqrt w).re / 2)
    have hρ : 0 < ρ := lt_min (lt_min hr₁ hr₂) (half_pos hpos)
    refine ⟨ρ, hρ, fun w' hw' => ?_⟩
    rw [mem_ball] at hw'
    have hw's : w' ∈ slitPlane := hball₁ (mem_ball.mpr (lt_of_lt_of_le hw'
      (le_trans (min_le_left _ _) (min_le_left _ _))))
    refine ⟨hw's, fun hR' => hw.2 ?_⟩
    have hbig : ‖slitSqrt w‖ * (slitSqrt w).re / 2 < ‖slitSqrt w'‖ * (slitSqrt w').re :=
      hball₂ (lt_of_lt_of_le hw' (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hdist : ‖w - w'‖ < ‖slitSqrt w'‖ * (slitSqrt w').re := by
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_lt_of_le hw' (le_trans (min_le_right _ _) hbig.le)
    exact hasD2SubQRightInv_near hw's hR' hdist
  have h1S : (1 : ℂ) ∈ S := ⟨by rw [mem_slitPlane_iff]; simp, hasD2SubQRightInv_one⟩
  have hsub : slitPlane ⊆ S ∪ T := fun w hw => by
    by_cases h : HasD2SubQRightInv w
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have hdisj : (slitPlane ∩ (S ∩ T)).Nonempty → False := fun ⟨w, _, h1, h2⟩ => h2.2 h1.2
  have hTempty : T = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hconn := isConnected_slitPlane'.isPreconnected
    have hcl := hconn S T hSopen hTopen hsub ⟨1, h1S.1, h1S⟩ ⟨w, hw.1, hw⟩
    exact hdisj hcl
  rcases hsub hz with h | h
  · exact h.2
  · rw [hTempty] at h; exact h.elim

/-- **The perturbed scalar resolvent `R_z = (z - ∂² + q)⁻¹`** on `Complex.slitPlane`. -/
noncomputable def RRes (z : ℂ) : L2R →L[ℂ] L2R :=
  open Classical in
  if h : z ∈ slitPlane then Classical.choose (hasD2SubQRightInv_slitPlane h) else 0

lemma RRes_eq_choose {z : ℂ} (hz : z ∈ slitPlane) :
    RRes z = Classical.choose (hasD2SubQRightInv_slitPlane hz) := by
  unfold RRes; simp [hz]

/-- **`RRes` is the two-sided resolvent of `∂² - q` on `Complex.slitPlane`**. -/
theorem RRes_isResolventOn : IsResolventOn d2SubQ slitPlane RRes := by
  have hmem : ∀ z ∈ slitPlane, ∀ g, RRes z g ∈ H2Domain := fun z hz g => by
    rw [RRes_eq_choose hz]
    exact (Classical.choose_spec (hasD2SubQRightInv_slitPlane hz)).1 g
  have hright : ∀ z (hz : z ∈ slitPlane) g,
      z • RRes z g - d2SubQ ⟨RRes z g, hmem z hz g⟩ = g := fun z hz g => by
    set R₀ := Classical.choose (hasD2SubQRightInv_slitPlane hz)
    have hspec : ∃ hm : ∀ g, R₀ g ∈ H2Domain, ∀ g, z • R₀ g - d2SubQ ⟨R₀ g, hm g⟩ = g :=
      Classical.choose_spec (hasD2SubQRightInv_slitPlane hz)
    have hRe : RRes z g = R₀ g := by rw [RRes_eq_choose hz]
    have hsub : (⟨RRes z g, hmem z hz g⟩ : H2Domain) = ⟨R₀ g, hspec.1 g⟩ := Subtype.ext hRe
    rw [hsub, hRe]
    exact hspec.2 g
  refine ⟨hmem, hright, fun z hz u => ?_⟩
  set y := RRes z (z • (u : L2R) - d2SubQ u)
  have hyD : y ∈ H2Domain := hmem z hz _
  have hr := hright z hz (z • (u : L2R) - d2SubQ u)
  have h0 : z • ((⟨y, hyD⟩ - u : H2Domain) : L2R) - d2SubQ (⟨y, hyD⟩ - u) = 0 := by
    rw [Submodule.coe_sub, map_sub, smul_sub]
    linear_combination (norm := module) hr
  have hc := d2SubQ_coercive_slit hz (⟨y, hyD⟩ - u)
  rw [h0, norm_zero] at hc
  have hpos : 0 < ‖slitSqrt z‖ * (slitSqrt z).re :=
    mul_pos (norm_pos_iff.mpr (slitSqrt_ne_zero hz)) (slitSqrt_re_pos hz)
  have hn0 : ‖((⟨y, hyD⟩ - u : H2Domain) : L2R)‖ = 0 :=
    le_antisymm (by nlinarith) (norm_nonneg _)
  have := norm_eq_zero.mp hn0
  rw [Submodule.coe_sub, sub_eq_zero] at this
  exact this

lemma RRes_norm_le {z : ℂ} (hz : z ∈ slitPlane) :
    ‖RRes z‖ ≤ (‖slitSqrt z‖ * (slitSqrt z).re)⁻¹ :=
  norm_le_of_d2SubQRightInv hz (RRes_isResolventOn.mem z hz) (RRes_isResolventOn.right z hz)

theorem RRes_differentiableOn : DifferentiableOn ℂ RRes slitPlane :=
  differentiableOn_of_isResolventOn RRes_isResolventOn isOpen_slitPlane

/-- **Perturbation identity**: `R_z = G_z (I - q R_z)` on `Complex.slitPlane`. -/
theorem RRes_eq_GRes_sub {z : ℂ} (hz : z ∈ slitPlane) :
    RRes z = GRes z * (1 - qMult * RRes z) := by
  ext1 g
  set u : H2Domain := ⟨RRes z g, RRes_isResolventOn.mem z hz g⟩
  have hr := RRes_isResolventOn.right z hz g
  have heq : z • (u : L2R) - d2Op u = g - qMult (RRes z g) := by
    simp only [d2SubQ, LinearMap.coe_mk, AddHom.coe_mk] at hr
    linear_combination (norm := module) hr
  have hl := GRes_isResolventOn.left z hz u
  rw [heq] at hl
  exact hl.symm

/-- The paper's `R_Ω = (LΩ - ∂² + q)⁻¹` as a function of `L` and `Ω`. -/
noncomputable def ROmega (L : ℝ) (Ω : ℂ) : L2R →L[ℂ] L2R := RRes ((L : ℂ) * Ω)

lemma ROmega_mem_H2 {L : ℝ} (hL : 0 < L) {Ω : ℂ} (hΩ : Ω ∈ slitPlane) (g : L2R) :
    ROmega L Ω g ∈ H2Domain :=
  RRes_isResolventOn.mem _ (mul_mem_slitPlane hL hΩ) g

lemma ROmega_right {L : ℝ} (hL : 0 < L) {Ω : ℂ} (hΩ : Ω ∈ slitPlane) (g : L2R) :
    ((L : ℂ) * Ω) • ROmega L Ω g - d2SubQ ⟨ROmega L Ω g, ROmega_mem_H2 hL hΩ g⟩ = g :=
  RRes_isResolventOn.right _ (mul_mem_slitPlane hL hΩ) g

lemma ROmega_left {L : ℝ} (hL : 0 < L) {Ω : ℂ} (hΩ : Ω ∈ slitPlane) (u : H2Domain) :
    ROmega L Ω (((L : ℂ) * Ω) • (u : L2R) - d2SubQ u) = u :=
  RRes_isResolventOn.left _ (mul_mem_slitPlane hL hΩ) u

end ThermoBlowup.InnerCount
