/-
Copyright (c) 2026. All rights reserved.

# Lemma `fuelcommonv4:poincare` in the Gaussian space `X = L²((0, ∞), m dx)`

For `h ∈ X` with `∫ hm ≠ 0`, `M_a = ∫_0^∞ m` and `C_h = M_a∫|h|²m/|∫hm|²`: if `u, u' ∈ X`
(`u` in the form domain, `u'` its weak derivative) and `⟨u, h⟩_X = 0`, then
`‖u‖² ≤ C_h/(2a)‖u'‖²`.
-/
import ThermoBlowup.CPProfileStated
import ThermoBlowup.KernelBracket
import ThermoBlowup.AgmonFrameK3
import ThermoBlowup.FuelNatural
import ThermoBlowup.HilbertLemmas
import ThermoBlowup.HighDeriv

open MeasureTheory Set Filter Topology ComplexConjugate Real

namespace ThermoBlowup

section Abstract

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- **The constrained Poincaré reduction with a quadratic form**: if `Q(u - ce) = Q(u)` and the
mean-zero inequality `‖w‖² ≤ (2a)⁻¹Q(w)` holds for `w = u - ce ⊥ e`, then `⟨u, h⟩ = 0` gives
`‖u‖² ≤ C_h/(2a)·Q(u)`, `C_h = ‖e‖²‖h‖²/|⟨e, h⟩|²`. -/
theorem constrained_poincare_quad {Q : H → ℝ} {e h u : H} {a : ℝ}
    (hQ : ∀ c : 𝕜, Q (u - c • e) = Q u)
    (hP : ∀ c : 𝕜, ⟪e, u - c • e⟫ = 0 → ‖u - c • e‖ ^ 2 ≤ (2 * a)⁻¹ * Q (u - c • e))
    (heh : ⟪e, h⟫ ≠ 0) (hu : ⟪u, h⟫ = 0) :
    ‖u‖ ^ 2 ≤ (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2) / (2 * a) * Q u := by
  have he0 : e ≠ 0 := by
    rintro rfl; exact heh (inner_zero_left _)
  have hE : 0 < ‖e‖ := norm_pos_iff.mpr he0
  have heh' : 0 < ‖⟪e, h⟫‖ := norm_pos_iff.mpr heh
  have hee : ⟪e, e⟫ = ((‖e‖ ^ 2 : ℝ) : 𝕜) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hee0 : ⟪e, e⟫ ≠ 0 := by rw [hee]; exact_mod_cast (by positivity : (‖e‖ ^ 2 : ℝ) ≠ 0)
  set c : 𝕜 := ⟪e, u⟫ / ⟪e, e⟫ with hc
  set w : H := u - c • e with hw
  have hew : ⟪e, w⟫ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hee0, sub_self]
  have hwe : ⟪w, e⟫ = 0 := by rw [← inner_conj_symm, hew, map_zero]
  have hu_split : u = c • e + w := by rw [hw]; abel
  have hpyth : ‖u‖ ^ 2 = ‖c‖ ^ 2 * ‖e‖ ^ 2 + ‖w‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (c • e) w
      (by rw [inner_smul_left, hew, mul_zero])
    rw [← hu_split, norm_smul] at h
    nlinarith [h]
  set β : 𝕜 := ⟪e, h⟫ / ⟪e, e⟫ with hβ
  set h₀ : H := h - β • e with hh₀
  have heh₀ : ⟪e, h₀⟫ = 0 := by
    rw [hh₀, inner_sub_right, inner_smul_right, hβ, div_mul_cancel₀ _ hee0, sub_self]
  have hβn : ‖β‖ = ‖⟪e, h⟫‖ / ‖e‖ ^ 2 := by
    rw [hβ, norm_div, hee, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpyth_h : ‖h‖ ^ 2 = ‖h₀‖ ^ 2 + ‖β‖ ^ 2 * ‖e‖ ^ 2 := by
    have hsplit : h = h₀ + β • e := by rw [hh₀]; abel
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) h₀ (β • e)
      (by rw [inner_smul_right, ← inner_conj_symm, heh₀, map_zero, mul_zero])
    rw [← hsplit, norm_smul] at h1
    nlinarith [h1]
  have hkey : ‖c‖ * ‖⟪e, h⟫‖ ≤ ‖w‖ * ‖h₀‖ := by
    have h1 : ⟪u, h⟫ = (starRingEnd 𝕜) c * ⟪e, h⟫ + ⟪w, h₀⟫ := by
      rw [hu_split, inner_add_left, inner_smul_left]
      congr 1
      rw [hh₀, inner_sub_right, inner_smul_right, hwe, mul_zero, sub_zero]
    rw [hu] at h1
    have h2 : (starRingEnd 𝕜) c * ⟪e, h⟫ = -⟪w, h₀⟫ := by linear_combination (-1 : 𝕜) * h1
    have h3 := congrArg norm h2
    rw [norm_mul, RCLike.norm_conj, norm_neg] at h3
    rw [h3]
    exact norm_inner_le_norm _ _
  have hcE : ‖c‖ ^ 2 * ‖e‖ ^ 2 ≤ ‖w‖ ^ 2 * (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2 - 1) := by
    have hh₀n : ‖h₀‖ ^ 2 = ‖h‖ ^ 2 - ‖⟪e, h⟫‖ ^ 2 / ‖e‖ ^ 2 := by
      rw [hpyth_h, hβn]; field_simp; ring
    have e1 : ‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2 - 1 = ‖e‖ ^ 2 * ‖h₀‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2 := by
      rw [hh₀n]; field_simp
    rw [e1]
    have h4 : ‖c‖ ^ 2 * ‖⟪e, h⟫‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖h₀‖ ^ 2 := by
      have := mul_le_mul hkey hkey (by positivity) (by positivity)
      nlinarith [this]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [h4, sq_nonneg ‖e‖]
  have hPw := hP c hew
  rw [hQ c] at hPw
  have hCh : 1 ≤ ‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2 := by
    rw [one_le_div (by positivity)]
    have := norm_inner_le_norm (𝕜 := 𝕜) e h
    nlinarith [norm_nonneg ⟪e, h⟫]
  calc ‖u‖ ^ 2 = ‖c‖ ^ 2 * ‖e‖ ^ 2 + ‖w‖ ^ 2 := hpyth
    _ ≤ ‖w‖ ^ 2 * (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2) := by nlinarith [hcE]
    _ ≤ (2 * a)⁻¹ * Q u * (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hPw (by positivity)
    _ = (‖e‖ ^ 2 * ‖h‖ ^ 2 / ‖⟪e, h⟫‖ ^ 2) / (2 * a) * Q u := by ring

end Abstract

variable {a : ℝ}

/-- `∫_0^∞ m = h₀²` (the square of the constant Hermite normalization). -/
lemma integral_ouW_Ioi (ha : 0 < a) : ∫ x in Ioi (0 : ℝ), ouW a x = hermC a 0 ^ 2 := by
  have e : (fun x => ouW a x) = fun x => gw a x := by
    funext x; unfold ouW gw; congr 1; ring
  rw [e, integral_gw_Ioi ha, hermC_sq ha 0]
  simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  have h4 : (2 : ℝ) * √a = √(4 * a) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

/-- The constant Hermite function is `h₀⁻¹` a.e. -/
lemma hermiteBasis_zero_ae (ha : 0 < a) :
    ((hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun _ => (((hermC a 0)⁻¹ : ℝ) : ℂ) := by
  have hmem : (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩
  filter_upwards [(ouRep_spec ha hmem).2.1, ae_ouMeasure_of_pos (b := a) (fun x hx => hx)]
    with x e1 hx
  rw [e1, ouRep_hermiteBasis_zero ha hx.le]

/-- `⟨e₀, h⟩_X = h₀⁻¹∫_0^∞ hm`. -/
lemma inner_hermiteBasis_zero (ha : 0 < a) (h : Lp ℂ 2 (ouMeasure a)) :
    inner ℂ (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)) h =
      (((hermC a 0)⁻¹ : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ), h x * (ouW a x : ℂ) := by
  rw [AgmonScalar.inner_eq_of_ae (hermiteBasis_zero_ae ha) (ae_eq_refl _),
    AgmonScalar.integral_ouMeasure_complex,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  rw [Complex.conj_ofReal]
  ring

/-- `‖h‖²_X = ∫_0^∞|h|²m`. -/
lemma norm_sq_eq_integral_ouW (h : Lp ℂ 2 (ouMeasure a)) :
    ‖h‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖h x‖ ^ 2 * ouW a x := by
  have h1 : ‖h‖ ^ 2 = RCLike.re (inner ℂ h h) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : inner ℂ h h = ((∫ x, ‖h x‖ ^ 2 ∂(ouMeasure a) : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, h2, RCLike.re_to_complex, Complex.ofReal_re, integral_ouMeasure_real]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  ring

/-- The Hermite coefficients of `u - ce₀` agree with those of `u` beyond the constant mode. -/
lemma repr_sub_smul_zero (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (c : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ((hermiteBasis ha).repr (u - c • (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a))) : ℕ → ℂ) n =
      ((hermiteBasis ha).repr u : ℕ → ℂ) n := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_sub_right,
    inner_smul_right, (hermiteBasis ha).orthonormal.2 hn, mul_zero, sub_zero]

/-- **Lemma `fuelcommonv4:poincare` (constrained Gaussian Poincaré inequality) in `X`.**
Let `h ∈ X` with `∫_0^∞ hm ≠ 0`, `M_a = ∫_0^∞ m` and `C_h = M_a∫_0^∞|h|²m/|∫_0^∞ hm|²`.
If `u, u' ∈ X` (`u` in the form domain, with weak derivative `u'`) and `⟨u, h⟩_X = 0`, then
`‖u‖² ≤ C_h/(2a)‖u'‖²`. -/
theorem fuelcommonv4_poincare_X (ha : 0 < a) {h u : Lp ℂ 2 (ouMeasure a)}
    (hh : ∫ x in Ioi (0 : ℝ), h x * (ouW a x : ℂ) ≠ 0)
    (hu : u ∈ formDomain ha) (horth : inner ℂ u h = 0) :
    ‖u‖ ^ 2 ≤ ((∫ x in Ioi (0 : ℝ), ouW a x) * (∫ x in Ioi (0 : ℝ), ‖h x‖ ^ 2 * ouW a x) /
      ‖∫ x in Ioi (0 : ℝ), h x * (ouW a x : ℂ)‖ ^ 2) / (2 * a) * ‖AgmonScalar.wDer ha u‖ ^ 2 := by
  set e : Lp ℂ 2 (ouMeasure a) := hermiteBasis ha 0 with he_def
  set I : ℂ := ∫ x in Ioi (0 : ℝ), h x * (ouW a x : ℂ) with hI
  have hC0 := hermC_pos ha 0
  have hκ : (((hermC a 0)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.mpr hC0).ne'
  have heh : inner ℂ e h = (((hermC a 0)⁻¹ : ℝ) : ℂ) * I := inner_hermiteBasis_zero ha h
  have heh0 : inner ℂ e h ≠ 0 := by rw [heh]; exact mul_ne_zero hκ hh
  have hen : ‖e‖ = 1 := (hermiteBasis ha).orthonormal.1 0
  -- the quadratic form `Q = ‖u'‖²` in Hermite coordinates
  have hQ : ∀ c : ℂ, formNormSq ha (u - c • e) = formNormSq ha u := by
    intro c
    unfold formNormSq
    congr 1
    funext n
    rcases eq_or_ne n 0 with hn | hn
    · subst hn; simp
    · rw [he_def, repr_sub_smul_zero ha u c hn]
  have hP : ∀ c : ℂ, inner ℂ e (u - c • e) = 0 →
      ‖u - c • e‖ ^ 2 ≤ (2 * a)⁻¹ * formNormSq ha (u - c • e) := by
    intro c h0
    have hfun : (fun n : ℕ => 2 * a * n *
        ‖((hermiteBasis ha).repr (u - c • e) : ℕ → ℂ) n‖ ^ 2) =
        fun n : ℕ => 2 * a * n * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := by
      funext n
      rcases eq_or_ne n 0 with hn | hn
      · subst hn; simp
      · rw [he_def, repr_sub_smul_zero ha u c hn]
    have hsum : Summable fun n : ℕ => 2 * a * n *
        ‖((hermiteBasis ha).repr (u - c • e) : ℕ → ℂ) n‖ ^ 2 := by
      rw [hfun]; exact hu
    rw [norm_sq_eq_tsum_repr ha, formNormSq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_repr_sq ha _) (hsum.mul_left _)
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      have : ((hermiteBasis ha).repr (u - c • e) : ℕ → ℂ) 0 = 0 := by
        rw [HilbertBasis.repr_apply_apply]; exact h0
      rw [this]; simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hx : 0 ≤ ‖((hermiteBasis ha).repr (u - c • e) : ℕ → ℂ) n‖ ^ 2 := sq_nonneg _
      have e1 : (2 * a)⁻¹ * (2 * a * n * ‖((hermiteBasis ha).repr (u - c • e) : ℕ → ℂ) n‖ ^ 2) =
          n * ‖((hermiteBasis ha).repr (u - c • e) : ℕ → ℂ) n‖ ^ 2 := by
        field_simp
      rw [e1]
      nlinarith
  have hmain := constrained_poincare_quad (𝕜 := ℂ) hQ hP heh0 horth
  rw [AgmonScalar.norm_wDer_sq ha hu]
  refine hmain.trans (le_of_eq ?_)
  congr 2
  rw [hen, heh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC0),
    integral_ouW_Ioi ha, ← norm_sq_eq_integral_ouW h]
  have hI0 : ‖I‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  field_simp

end ThermoBlowup
