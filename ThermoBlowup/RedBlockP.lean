/-
Copyright (c) 2026. All rights reserved.

# The block estimate of `lowv4:reduction` with the error `N(a)/P`

The thermal source of the block, `F = √r f` with `f` supported in the window `J`, is supported in
`[x_c, x_Z]`, an interval of length `2Z/P`. Its `L¹` size against `√m` is therefore
`∫√m|F| ≤ √(2Z/P)‖F‖` (`l1_window_le`), a factor `√(Z/P)` below its `L²` norm. The thermal
solution `φ = Γ_{z̄}F` has point values `√m|φ| ≤ (29M²/√a)∫√m|F|` (the column representer of the
thermal kernel, `therm_point_L1`) and derivative `√m|φ'| ≤ (2|z|/(ax))·sup√m|φ| + ∫√m|F|` (the
flux, `therm_deriv_L1`). With these the hot remainder of the block is `O(M³a²√Z(Z/P)(W + D) +
M³a²√Z(R_Z + D))`, so the block error `blockErrP` is a fixed polynomial over `P` (no `√P` loss,
`red_block_core_P`).
-/
import ThermoBlowup.RedBlockFinal

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup


section HotL1

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma expq_mul_self (t : ℝ) :
    Real.exp (-(a * t ^ 2) / 4) * Real.exp (-(a * t ^ 2) / 4) = ouW a t := by
  unfold ouW; rw [← Real.exp_add]; ring_nf

lemma ae_restrict_Ioi_of_ouMeasure {p : ℝ → Prop} (h : ∀ᵐ x ∂(ouMeasure a), p x) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), p x := by
  have h' : ∀ᵐ x ∂((volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (ouW a x))),
      p x := h
  rw [ae_withDensity_iff (measurable_ouDensity a)] at h'
  filter_upwards [h'] with x hx
  exact hx (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ouW_pos a x)

/-- **The `L¹` size of a source supported in a window** `[p, q] ⊆ (0, ∞)`:
`∫_0^∞ √m|F| ≤ √(q - p)‖F‖` (Cauchy–Schwarz on the window). -/
lemma l1_window_le (F : 𝓗) {Fr : ℝ → ℂ} (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hFc : Continuous Fr) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hout : ∀ x, 0 < x → x ∉ Icc p q → Fr x = 0) :
    IntegrableOn (fun t => Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) (Ioi 0) ∧
    ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ ≤ Real.sqrt (q - p) * ‖F‖ := by
  set g : ℝ → ℝ := fun t => Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ with hg
  have hgc : Continuous g := by
    simp only [hg]
    exact (Real.continuous_exp.comp (by fun_prop)).mul (continuous_norm.comp hFc)
  have hsub : Icc p q ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hp ht.1
  have hdiff : ∀ t ∈ Ioi 0 \ Icc p q, g t = 0 := fun t ht => by
    simp only [hg]; rw [hout t ht.1 ht.2, norm_zero, mul_zero]
  have hIcc : IntegrableOn g (Icc p q) := hgc.integrableOn_Icc
  have hint : IntegrableOn g (Ioi 0) := hIcc.of_forall_sdiff_eq_zero measurableSet_Ioi hdiff
  refine ⟨hint, ?_⟩
  have heq : ∫ t in Ioi 0, g t = ∫ t in Icc p q, g t :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hdiff
  rw [heq]
  -- Cauchy–Schwarz
  have hg0 : ∀ t, 0 ≤ g t := fun t => by simp only [hg]; positivity
  have hg2c : Continuous fun t => g t ^ 2 := hgc.pow 2
  have hCS := integral_mul_le_sqrt_measure (μ := volume.restrict (Icc p q)) (k := fun _ => (1 : ℝ))
    (F := g) (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ hg0)
    (by simp only [one_pow]; exact integrableOn_const (by simp))
    (hg2c.integrableOn_Icc) (by simp only [one_mul]; exact hIcc)
  simp only [one_mul, one_pow] at hCS
  have hvol : ∫ _ in Icc p q, (1 : ℝ) = q - p := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hpq]
  rw [hvol] at hCS
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  -- `∫_{[p,q]} m|Fr|² ≤ ‖F‖²`
  have hnF := norm_sq_eq_setIntegral F hFF
  have hsq : ∀ t, g t ^ 2 = ouW a t * ‖Fr t‖ ^ 2 := fun t => by
    simp only [hg]; rw [mul_pow, sq (Real.exp _), expq_mul_self]
  simp only [hsq]
  have hF2 : IntegrableOn (fun t => ouW a t * ‖Fr t‖ ^ 2) (Ioi 0) :=
    memLp_ouW_sq ((Lp.memLp F).ae_eq hFF)
  have hmono : ∫ t in Icc p q, ouW a t * ‖Fr t‖ ^ 2 ≤ ∫ t in Ioi 0, ouW a t * ‖Fr t‖ ^ 2 :=
    setIntegral_mono_set hF2 (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
      mul_nonneg (ouW_pos a t).le (sq_nonneg _)) (Eventually.of_forall hsub)
  rw [← hnF] at hmono
  calc Real.sqrt (∫ t in Icc p q, ouW a t * ‖Fr t‖ ^ 2) ≤ Real.sqrt (‖F‖ ^ 2) :=
        Real.sqrt_le_sqrt hmono
    _ = ‖F‖ := Real.sqrt_sq (norm_nonneg _)

/-- The uniform constant of the thermal kernel on `a/M ≤ |z| ≤ Ma`:
`A + (8a + |z|)BC ≤ 29M²/√a` when `A⁸ ≤ 2⁷/a⁴`, `B⁴ ≤ 1/a³`, `C⁴ ≤ 16/|z|³ + 32a/|z|⁴`. -/
lemma kernel_const_le {A B C R M : ℝ} (ha : 0 < a) (hM : 1 ≤ M) (hR : a ≤ M * R) (hRM : R ≤ M * a)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hA : A ^ 8 ≤ 2 ^ 7 / a ^ 4) (hB : B ^ 4 ≤ 1 / a ^ 3)
    (hC : C ^ 4 ≤ 16 / R ^ 3 + 32 * a / R ^ 4) :
    A + (8 * a + R) * B * C ≤ 29 * M ^ 2 / Real.sqrt a := by
  have hs := Real.sqrt_pos.mpr ha
  set s := Real.sqrt a with hsd
  have hss : s * s = a := Real.mul_self_sqrt ha.le
  have hR0 : 0 < R := by
    by_contra h; push_neg at h
    have : M * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hM0 : 0 < M := by linarith
  -- `A s < 2`
  have hAs : A * s ≤ 2 := by
    by_contra h; push_neg at h
    have h8 : (2 : ℝ) ^ 8 < (A * s) ^ 8 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    have e : (A * s) ^ 8 = A ^ 8 * a ^ 4 := by
      rw [mul_pow, show s ^ 8 = (s * s) ^ 4 by ring, hss]
    have h2 : A ^ 8 * a ^ 4 ≤ 2 ^ 7 := by
      rw [le_div_iff₀ (by positivity)] at hA; linarith
    rw [e] at h8; linarith
  -- `C⁴ ≤ 48M⁴/a³`
  have hinv : 1 / R ≤ M / a := by rw [div_le_div_iff₀ hR0 ha]; linarith
  have hC' : C ^ 4 ≤ 48 * M ^ 4 / a ^ 3 := by
    have h1 : 16 / R ^ 3 ≤ 16 * M ^ 4 / a ^ 3 := by
      have : (1 / R) ^ 3 ≤ (M / a) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
      have hM3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
      calc 16 / R ^ 3 = 16 * (1 / R) ^ 3 := by ring
        _ ≤ 16 * (M / a) ^ 3 := by gcongr
        _ = 16 * M ^ 3 / a ^ 3 := by ring
        _ ≤ 16 * M ^ 4 / a ^ 3 := by gcongr
    have h2 : 32 * a / R ^ 4 ≤ 32 * M ^ 4 / a ^ 3 := by
      have : (1 / R) ^ 4 ≤ (M / a) ^ 4 := pow_le_pow_left₀ (by positivity) hinv 4
      calc 32 * a / R ^ 4 = 32 * a * (1 / R) ^ 4 := by ring
        _ ≤ 32 * a * (M / a) ^ 4 := by gcongr
        _ = 32 * M ^ 4 / a ^ 3 := by field_simp
    calc C ^ 4 ≤ 16 / R ^ 3 + 32 * a / R ^ 4 := hC
      _ ≤ 16 * M ^ 4 / a ^ 3 + 32 * M ^ 4 / a ^ 3 := add_le_add h1 h2
      _ = 48 * M ^ 4 / a ^ 3 := by ring
  -- `BC a s ≤ 3M`
  have hBC : B * C * (a * s) ≤ 3 * M := by
    by_contra h; push_neg at h
    have h4 : (3 * M) ^ 4 < (B * C * (a * s)) ^ 4 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have e : (B * C * (a * s)) ^ 4 = B ^ 4 * C ^ 4 * a ^ 6 := by
      rw [mul_pow, mul_pow, mul_pow, show s ^ 4 = (s * s) ^ 2 by ring, hss]; ring
    have hBC4 : B ^ 4 * C ^ 4 ≤ 1 / a ^ 3 * (48 * M ^ 4 / a ^ 3) :=
      mul_le_mul hB hC' (by positivity) (by positivity)
    have h3 : B ^ 4 * C ^ 4 * a ^ 6 ≤ 48 * M ^ 4 := by
      have := mul_le_mul_of_nonneg_right hBC4 (by positivity : (0 : ℝ) ≤ a ^ 6)
      calc B ^ 4 * C ^ 4 * a ^ 6 ≤ 1 / a ^ 3 * (48 * M ^ 4 / a ^ 3) * a ^ 6 := this
        _ = 48 * M ^ 4 := by field_simp
    rw [e] at h4
    nlinarith [pow_pos hM0 4]
  -- assemble
  rw [le_div_iff₀ hs]
  have h8R : 8 * a + R ≤ (8 + M) * a := by linarith
  have hkey : (8 * a + R) * B * C * s ≤ 3 * M * (8 + M) := by
    have h1 : (8 * a + R) * B * C * s ≤ (8 + M) * a * B * C * s := by
      have := mul_le_mul_of_nonneg_right h8R (by positivity : (0 : ℝ) ≤ B * C * s)
      nlinarith
    have h2 : (8 + M) * a * B * C * s = (8 + M) * (B * C * (a * s)) := by ring
    have h3 : (8 + M) * (B * C * (a * s)) ≤ (8 + M) * (3 * M) :=
      mul_le_mul_of_nonneg_left hBC (by linarith)
    linarith
  nlinarith

/-- **The thermal point bound against the `L¹` norm of the source**: for `wφ - 𝒜₁φ = F` with
`Re w ≥ -a/8`, `a/M ≤ |w| ≤ Ma`, every `x ≥ 0` has
`√m(x)|φ(x)| ≤ (29M²/√a)∫_0^∞√m|F|` (the column representer of the thermal kernel lies in the form
domain with point values `≤ 29M²/√a`, `thermal_point_kernel`). -/
theorem therm_point_L1 (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗} {Fr : ℝ → ℂ}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0) {M : ℝ} (hM : 1 ≤ M) (hwM : a ≤ M * ‖w‖)
    (hwM' : ‖w‖ ≤ M * a)
    (hint : IntegrableOn (fun t => Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) (Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha (φ : 𝓗) x‖ ≤
      29 * M ^ 2 / Real.sqrt a * ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ := by
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, w = conj z := ⟨conj w, (Complex.conj_conj w).symm⟩
  have hz : -(a / 8) ≤ z.re := by rwa [Complex.conj_re] at hw
  have hz0 : z ≠ 0 := fun h => hw0 (by rw [h, map_zero])
  have hzn : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  rw [hzn] at hwM hwM'
  have hφeq : (φ : 𝓗) = ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) F := by
    rw [adjoint_freeResolvent ha hz hz0, ← hφ]
    exact (resolvent_left_inverse ha _ _ φ).symm
  obtain ⟨j, hjf, hjg, hjb⟩ := thermal_point_kernel ha hz hz0 hx
  rw [hφeq, hjg F, inner_eq_integral_conjRep ha hjf F]
  set K := 29 * M ^ 2 / Real.sqrt a with hK
  have hKb : ∀ t, 0 ≤ t → ‖conjRep ha j t‖ ≤ K := by
    intro t ht
    obtain ⟨A, B, C, hA0, hB0, hC0, hA, hB, hC, hle⟩ := hjb t ht
    exact hle.trans (kernel_const_le ha hM hwM hwM' hA0 hB0 hC0 hA hB hC)
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), (F : ℝ → ℂ) t = Fr t :=
    ae_restrict_Ioi_of_ouMeasure (a := a) hFF
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul K) ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht htpos
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ht]
  have := hKb t (le_of_lt htpos)
  calc ‖conjRep ha j t‖ * (Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) ≤
      K * (Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := rfl

/-- **The thermal derivative bound from the flux** `m(x)φ'(x) = -∫_x^∞ m(wφ - F)`: with
`√m|φ| ≤ K` on `(0, ∞)` and `∫_0^∞ √m|F| ≤ L`, `√m(x)|φ'(x)| ≤ 2|w|K/(ax) + L` for `x > 0`. -/
theorem therm_deriv_L1 (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗} {Fr : ℝ → ℂ}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hFc : ContinuousOn Fr (Ioi 0))
    (hint : IntegrableOn (fun t => Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) (Ioi 0))
    {K L : ℝ} (hK : ∀ t, 0 < t → Real.exp (-(a * t ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) t‖ ≤ K)
    (hL : ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ ≤ L) {x : ℝ} (hx : 0 < x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 2 * ‖w‖ / (a * x) * K + L := by
  have hflux := therm_flux ha φ hφ hFF hx.le
  set e : ℝ → ℝ := fun t => Real.exp (-(a * t ^ 2) / 4) with hed
  have he0 : ∀ t, 0 < e t := fun t => Real.exp_pos _
  have hK0 : 0 ≤ K := (mul_nonneg (he0 x).le (norm_nonneg _)).trans (hK x hx)
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx.le
  have hrep := ouRep_spec ha (mem_formDomain_of_ouDomain ha φ)
  have hφc : ContinuousOn (ouRep ha (φ : 𝓗)) (Ioi 0) := hrep.1.mono Ioi_subset_Ici_self
  -- the dominating function
  have heint : IntegrableOn e (Ioi x) := by
    have := (integrable_exp_neg_mul_sq (b := a / 4) (by positivity)).integrableOn (s := Ioi x)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [hed]; ring_nf
  have he1 : ∀ t, e t ≤ 1 := fun t => Real.exp_le_one_iff.mpr (by
    have := sq_nonneg t; have : 0 ≤ a * t ^ 2 := by positivity
    linarith)
  have hg2 : IntegrableOn (fun t => e t * (e t * ‖Fr t‖)) (Ioi x) := by
    refine Integrable.mono' (hint.mono_set hsub) ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
          (continuous_norm.comp_continuousOn (hFc.mono hsub)))).aestronglyMeasurable
          measurableSet_Ioi
    · refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := he1 t
      have h0 : 0 ≤ e t * ‖Fr t‖ := by positivity
      nlinarith
  have hdom : IntegrableOn (fun t => ‖w‖ * K * e t + e t * (e t * ‖Fr t‖)) (Ioi x) :=
    (heint.const_mul _).add hg2
  have hnorm : ‖∫ t in Ioi x, (ouW a t : ℂ) * (w * ouRep ha (φ : 𝓗) t - Fr t)‖ ≤
      ∫ t in Ioi x, (‖w‖ * K * e t + e t * (e t * ‖Fr t‖)) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hx ht
    have hm : ouW a t = e t * e t := (expq_mul_self t).symm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a t), hm]
    have h1 := norm_sub_le (w * ouRep ha (φ : 𝓗) t) (Fr t)
    rw [norm_mul] at h1
    have h2 := hK t htpos
    have h3 : e t * e t * (‖w‖ * ‖ouRep ha (φ : 𝓗) t‖) ≤ ‖w‖ * K * e t := by
      have : e t * (‖w‖ * (e t * ‖ouRep ha (φ : 𝓗) t‖)) ≤ e t * (‖w‖ * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (he0 t).le
      nlinarith
    have hee : 0 ≤ e t * e t := by positivity
    calc e t * e t * ‖w * ouRep ha (φ : 𝓗) t - Fr t‖ ≤
        e t * e t * (‖w‖ * ‖ouRep ha (φ : 𝓗) t‖ + ‖Fr t‖) := mul_le_mul_of_nonneg_left h1 hee
      _ = e t * e t * (‖w‖ * ‖ouRep ha (φ : 𝓗) t‖) + e t * (e t * ‖Fr t‖) := by ring
      _ ≤ ‖w‖ * K * e t + e t * (e t * ‖Fr t‖) := by linarith
  -- the two integrals
  have hmills : ∫ t in Ioi x, e t ≤ e x / (a / 2 * x) := by
    have h := mills_ratio (c := a / 4) (by positivity) hx
    have e1 : ∫ t in Ioi x, e t = ∫ t in Ioi x, Real.exp (-(a / 4) * t ^ 2) := by
      congr 1; funext t; simp only [hed]; ring_nf
    have e2 : Real.exp (-(a / 4) * x ^ 2) / (2 * (a / 4) * x) = e x / (a / 2 * x) := by
      simp only [hed]; ring_nf
    rw [e1, ← e2]; exact h
  have hsec : ∫ t in Ioi x, e t * (e t * ‖Fr t‖) ≤ e x * L := by
    have h1 : ∫ t in Ioi x, e t * (e t * ‖Fr t‖) ≤ ∫ t in Ioi x, e x * (e t * ‖Fr t‖) := by
      refine setIntegral_mono_on hg2 ((hint.mono_set hsub).const_mul _) measurableSet_Ioi
        fun t ht => ?_
      have hext : e t ≤ e x := by
        simp only [hed]
        apply Real.exp_le_exp.mpr
        have : x ^ 2 ≤ t ^ 2 := by nlinarith [mem_Ioi.mp ht]
        have : a * x ^ 2 ≤ a * t ^ 2 := mul_le_mul_of_nonneg_left this ha.le
        linarith
      exact mul_le_mul_of_nonneg_right hext (by positivity)
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Ioi x, e t * ‖Fr t‖ ≤ ∫ t in Ioi 0, e t * ‖Fr t‖ :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
        positivity) (Eventually.of_forall hsub)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans hL) (he0 x).le
    linarith
  have htot : ∫ t in Ioi x, (‖w‖ * K * e t + e t * (e t * ‖Fr t‖)) ≤
      e x * (2 * ‖w‖ / (a * x) * K + L) := by
    rw [integral_add (heint.const_mul _) hg2, integral_const_mul]
    have h1 : ‖w‖ * K * ∫ t in Ioi x, e t ≤ ‖w‖ * K * (e x / (a / 2 * x)) :=
      mul_le_mul_of_nonneg_left hmills (by positivity)
    have e1 : ‖w‖ * K * (e x / (a / 2 * x)) = e x * (2 * ‖w‖ / (a * x) * K) := by
      field_simp
    nlinarith
  -- conclude
  have hlhs : ‖(ouW a x : ℂ) * ouRepD ha φ x‖ = e x * (e x * ‖ouRepD ha φ x‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x),
      ← expq_mul_self]; ring
  rw [hflux, norm_neg] at hlhs
  have hfin : e x * (e x * ‖ouRepD ha φ x‖) ≤ e x * (2 * ‖w‖ / (a * x) * K + L) := by
    rw [← hlhs]; exact hnorm.trans htot
  exact le_of_mul_le_mul_left hfin (he0 x)


variable {ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}

/-- **The hot remainder of the block with a general thermal size** `NF`: if
`√m|φ| ≤ 3NF` and `√m|φ'| ≤ 9NF` on `x ≥ x_c`, then the hot integral is at most
`4a²NF(91Z·W_DH/(6P√P) + 28R_DH/((a - 3/2)√P))`. -/
theorem hot_term_NF (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) (ha : 0 < a)
    (φ : ouDomain ha) {NF : ℝ} (hNF0 : 0 ≤ NF)
    (hφ1 : ∀ x, xof P c₀ (-Z) ≤ x →
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * NF)
    (hφ2 : ∀ x, xof P c₀ (-Z) ≤ x →
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 9 * NF)
    {Hn WD RD : ℝ} (hHn : 0 ≤ Hn) (hWD : 0 ≤ WD) (hRD : 0 ≤ RD)
    {ur : ℝ → ℂ} (huc : ContinuousOn ur (Ici (xof P c₀ (-Z))))
    (hmono : ∀ x, xof P c₀ Z ≤ x → Real.exp (-(x ^ 2 / 8)) * ‖ur x‖ ≤
      Real.exp (-(xof P c₀ Z ^ 2 / 8)) * ‖ur (xof P c₀ Z)‖)
    (hfW : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η‖ ≤ WD * Hn)
    (hfWZ : ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur Z‖ ≤ RD * Hn) :
    ‖∫ x in Ioi (xof P c₀ (-Z)), (ouW a x : ℂ) * (ur x *
        ((((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (ouRep ha (φ : 𝓗) x) -
          ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (ouRepD ha φ x) -
            (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x))))‖ ≤
      4 * a ^ 2 * NF * (91 / 6 * Z * WD * Hn / (P * Real.sqrt P) +
        28 / (a - 3 / 2) * RD * Hn / Real.sqrt P) := by
  have hP := B.hP0
  have hsP := Real.sqrt_pos.mpr hP
  have ha64 := B.ha
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  have hxc0 := B.xc_pos; have hxc12 := B.xc_ge; have hxZ1 := B.xZ_ge; have hxZ32 := B.xZ_le
  have hxcZ : xof P c₀ (-Z) ≤ xof P c₀ Z := by linarith [B.xc_le]
  have hrep := ouRep_spec ha (mem_formDomain_of_ouDomain ha φ)
  have hdom := ouRep_domain ha φ
  have hktc : ContinuousOn (fun x : ℝ => (((1 - ν : ℝ) : ℂ) * (z - a) - μ) *
      conj (ouRep ha (φ : 𝓗) x) - ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) *
        (conj (ouRepD ha φ x) - (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x)))
      (Ici (xof P c₀ (-Z))) := by
    have h1 : ContinuousOn (ouRep ha (φ : 𝓗)) (Ici (xof P c₀ (-Z))) :=
      hrep.1.mono (Ici_subset_Ici.mpr hxc0.le)
    have h2 : ContinuousOn (ouRepD ha φ) (Ici (xof P c₀ (-Z))) :=
      hdom.1.mono (Ici_subset_Ici.mpr hxc0.le)
    have hc1 := Complex.continuous_conj.comp_continuousOn h1
    have hc2 := Complex.continuous_conj.comp_continuousOn h2
    have hx : ContinuousOn (fun x : ℝ => (x : ℂ)) (Ici (xof P c₀ (-Z))) :=
      Complex.continuous_ofReal.continuousOn
    exact (continuousOn_const.mul hc1).sub ((continuousOn_const.mul hx).mul
      (hc2.sub ((continuousOn_const.mul hx).mul hc1)))
  have hk : ∀ x, xof P c₀ (-Z) ≤ x → Real.exp (-(a * x ^ 2) / 4) *
      ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (ouRep ha (φ : 𝓗) x) -
        ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (ouRepD ha φ x) -
          (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x))‖ ≤
            (4 * a ^ 2 * NF) * (1 + x ^ 2) := by
    intro x hx
    have hx12 : 1 / 2 ≤ x := by linarith
    exact kt_bound ha64 B.hν1 B.hν2.le B.hμ0 B.hμ1 B.hM B.haM B.hz hx12 (hφ1 x hx) (hφ2 x hx)
  have hhot := block_hot_gen (a := a) (by linarith) hxc0 hxcZ hxZ1 huc hktc hk hmono
  rw [show a - 1 / 2 - 1 = a - 3 / 2 by ring] at hhot
  refine hhot.trans ?_
  set Kk := 4 * a ^ 2 * NF with hKkd
  have hKk0 : 0 ≤ Kk := by positivity
  -- the bounded part
  have hb : ∀ x ∈ Icc (xof P c₀ (-Z)) (xof P c₀ Z), Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤
      7 / 3 * (WD * Hn) / Real.sqrt P := by
    intro x hx
    obtain ⟨hη, hxη⟩ := B.eta_mem hx
    have h1 := B.u_by_fW ur hη
    rw [hxη] at h1
    refine h1.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hfW _ hη) (by norm_num)) hsP.le
  set I := ∫ x in (xof P c₀ (-Z))..(xof P c₀ Z), Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ with hId
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hxcZ fun x _ => by positivity
  have hIb : I ≤ (2 * Z / P) * (7 / 3 * (WD * Hn) / Real.sqrt P) := by
    have hc : ContinuousOn (fun x => Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖)
        (Icc (xof P c₀ (-Z)) (xof P c₀ Z)) :=
      (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (continuous_norm.comp_continuousOn (huc.mono Icc_subset_Ici_self))
    have := intervalIntegral.integral_mono_on (μ := volume) hxcZ (hc.intervalIntegrable_of_Icc hxcZ)
      (continuousOn_const.intervalIntegrable_of_Icc hxcZ) hb
    rw [intervalIntegral.integral_const, smul_eq_mul, B.xZ_sub_xc] at this
    exact this
  -- the far part
  set Q := ‖ur (xof P c₀ Z)‖ * Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2) with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hQb : Q ≤ 7 * (RD * Hn) / Real.sqrt P := by
    have h1 := B.u_by_fW ur (η := Z) ⟨hZZ, le_rfl⟩
    have e : Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2) =
        Real.exp (-(a * xof P c₀ Z ^ 2) / 4) * Real.exp (3 * xof P c₀ Z ^ 2 / 8) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (3 * xof P c₀ Z ^ 2 / 8) ≤ 3 := by
      have : 3 * xof P c₀ Z ^ 2 / 8 ≤ 1 := by nlinarith
      calc Real.exp (3 * xof P c₀ Z ^ 2 / 8) ≤ Real.exp 1 := Real.exp_le_exp.mpr this
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    rw [hQd, e]
    calc ‖ur (xof P c₀ Z)‖ * (Real.exp (-(a * xof P c₀ Z ^ 2) / 4) *
          Real.exp (3 * xof P c₀ Z ^ 2 / 8))
        = (Real.exp (-(a * xof P c₀ Z ^ 2) / 4) * ‖ur (xof P c₀ Z)‖) *
            Real.exp (3 * xof P c₀ Z ^ 2 / 8) := by ring
      _ ≤ (7 / 3 * ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur Z‖ / Real.sqrt P) * 3 :=
          mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
      _ ≤ (7 / 3 * (RD * Hn) / Real.sqrt P) * 3 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfWZ (by norm_num)) hsP.le) (by norm_num)
      _ = 7 * (RD * Hn) / Real.sqrt P := by ring
  have ha1 : 0 < a - 3 / 2 := by linarith
  have hfrac : 4 / ((a - 3 / 2) * xof P c₀ Z) ≤ 4 / (a - 3 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) ha1 (by nlinarith)
  have hxZsq : 1 + xof P c₀ Z ^ 2 ≤ 13 / 4 := by nlinarith
  have hfrac0 : 0 ≤ 4 / ((a - 3 / 2) * xof P c₀ Z) := by positivity
  have hP0' : P ≠ 0 := hP.ne'
  have hsP0 : Real.sqrt P ≠ 0 := hsP.ne'
  have ha10 : a - 3 / 2 ≠ 0 := ha1.ne'
  calc Kk * (1 + xof P c₀ Z ^ 2) * I + Kk * ‖ur (xof P c₀ Z)‖ *
        (4 / ((a - 3 / 2) * xof P c₀ Z) * Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2))
      = Kk * (1 + xof P c₀ Z ^ 2) * I + Kk * (4 / ((a - 3 / 2) * xof P c₀ Z)) * Q := by
        rw [hQd]; ring
    _ ≤ Kk * (13 / 4) * ((2 * Z / P) * (7 / 3 * (WD * Hn) / Real.sqrt P)) +
          Kk * (4 / (a - 3 / 2)) * (7 * (RD * Hn) / Real.sqrt P) := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hxZsq hKk0) hIb hI0 (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac hKk0) hQb hQ0 (by positivity)
    _ = Kk * (91 / 6 * Z * WD * Hn / (P * Real.sqrt P) +
          28 / (a - 3 / 2) * RD * Hn / Real.sqrt P) := by
        field_simp
        ring

end HotL1


section BlockP

/-- **The block error with the `L¹` hot remainder**: as `blockErrG`, with the hot remainder
`105M³a²√(2Z)(91Z(W + D)/(6P) + 28(R_Z + D)/(a - 3/2))`. -/
noncomputable def blockErrP (a P c₀ Z δ M Qinf ch εE L₁ Cc : ℝ) : ℝ :=
  let D := fuelD a P c₀ Z δ M Qinf ch εE
  let s := 9 * a * Z / (2 * P) + δ
  let W := 6 * (1 + Z) * Real.sqrt Crho
  -- main term
  (2 * Real.sqrt (2 * Z) * D + 9 * s * Crho) +
  -- rank one
  (L₁ * (W + D) * 3 +
    Cc * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (M + a) * Z / P + δ))) +
  -- the cold Robin defect
  (5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D)) +
  -- the cold integral
  (M * εE * P ^ 3) +
  -- the hot remainder
  (105 * M ^ 3 * a ^ 2 * Real.sqrt (2 * Z) * (91 / 6 * Z * (W + D) / P +
    28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
      Real.sqrt (2 * Z) + D)))

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 8000000 in
/-- **The block estimate with the error `N(a)/P`**: as `red_block_core`, with the hot remainder
estimated through the `L¹` size of the source on the window (`l1_window_le`), the point values of the
thermal kernel (`therm_point_L1`) and the flux (`therm_derivative_L1`), on `a ≤ M|z|`. -/
theorem red_block_core_P (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hz0 : z ≠ 0) (hzM : a ≤ M * ‖z‖)
    (hTS : ∀ (φ : ouDomain ha) (Fv : 𝓗) (Fr : ℝ → ℂ), conj z • (φ : 𝓗) - ouGenLin ha φ = Fv →
      (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr → Continuous Fr → (∀ x, x ≤ xof P c₀ (-Z) → Fr x = 0) →
      (∀ x, xof P c₀ Z ≤ x → Fr x = 0) → ∀ x, xof P c₀ (-Z) ≤ x →
        Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * (M * ‖Fv‖))
    (hEz : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ ‖z‖ * (M / a) * εE)
    {L₁ Cc : ℝ}
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    (hVU : evenV 1 a (z - a) (xof P c₀ (-Z)) - gm1 (xof P c₀ (-Z)) / gm (xof P c₀ (-Z)) ≠ 0)
    (hĉ : ‖chatC a ν Pr.μ z gm gm1 (xof P c₀ (-Z)) - cOut a ν Pr.μ z‖ ≤ L₁)
    (hc1 : ‖cOut a ν Pr.μ z‖ ≤ Cc)
    {f h : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0)
    (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0) :
    ‖⟪toL2 hf hfs, conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm
        (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ -
      ⟪toL2 hf hfs, thresholdOp (toL2 hh hhs)⟫_ℂ -
      cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf hfs, uL⟫_ℂ)‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  have ha64 := B.ha
  have hεE := B.hεE
  have hM1 := B.hM
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  set μ := Pr.μ with hμd
  set Sr := Pr.Sr hν with hSrd
  set U := gaugeU (a := a) (c₀ := c₀) hP0 with hUd
  set fL := toL2 hf hfs with hfLd
  set hL := toL2 hh hhs with hhLd
  set Fv := Sr.op (U.symm fL) with hFvd
  set Gv := Sr.op (U.symm hL) with hGvd
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set Fr : ℝ → ℂ := gaugeSrc a ν P c₀ Pr.F f with hFrd
  set Gr : ℝ → ℂ := gaugeSrc a ν P c₀ Pr.F h with hGrd
  have hZP' : c₀ - P / 2 < -Z := by linarith [B.hZP, B.hc₀, le_abs_self c₀]
  have hFF : (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr := sr_gauge_ae (a := a) hP0 Sr hf hfs hZP'
  have hGG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] Gr := sr_gauge_ae (a := a) hP0 Sr hh hhs hZP'
  have hxc12 : 1 / 2 ≤ xc := B.xc_ge
  have hxc0 : 0 < xc := B.xc_pos
  have hxc1 : xc ≤ 1 := B.xc_le
  have hfv : ∀ t, t ∉ Ioo (-Z) Z → f t = 0 := fun t ht => vanish_closed hf hfs ht
  have hhv : ∀ t, t ∉ Ioo (-Z) Z → h t = 0 := fun t ht => vanish_closed hh hhs ht
  have hFr0 : ∀ x ∈ Icc 0 xc, Fr x = 0 := fun x hx => gaugeSrc_zero_out B hfv (Or.inl hx.2)
  have hGr0 : ∀ x ∈ Icc 0 xc, Gr x = 0 := fun x hx => gaugeSrc_zero_out B hhv (Or.inl hx.2)
  have hFrZ : ∀ x, xZ ≤ x → Fr x = 0 := fun x hx => gaugeSrc_zero_out B hfv (Or.inr hx)
  have hGrZ : ∀ x, xZ ≤ x → Gr x = 0 := fun x hx => gaugeSrc_zero_out B hhv (Or.inr hx)
  have hFrc : Continuous Fr := continuous_gaugeSrc B.hFc hf
  have hGrc : Continuous Gr := continuous_gaugeSrc B.hFc hh
  -- the transfer and the zone identity
  have htr := inner_conjU_schur U Sr Pr.ME (Γ z) (Φ z) fL hL
  have hVE : ∀ x, Pr.Vm.f x = μ - Pr.ME.f x := fun x => rfl
  have hVm' : ∀ x, Pr.Vm.f x = μ - Pr.E x := fun x => rfl
  have hVc : Continuous Pr.Vm.f := continuous_const.sub B.hEc
  have hzone := zone_identity ha hν1 hν2.le hVE hVc B.hEc HΓ HΦ hzΓ hzΓ' hzΦ (G := Gv) (F := Fv)
    hGrc.continuousOn hGG hFrc.continuousOn hFF hxc0 hGr0 hFr0
  -- the domain elements
  set u : ouDomain ha := ⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩ with hud
  set φ : ouDomain ha := ⟨Γ (conj z) Fv, HΓ.mem _ hzΓ' Fv⟩ with hφd
  have huG : z • (u : 𝓗) - commonLin ha hν1 hν2.le Pr.Vm u = Gv := HΦ.right z hzΦ Gv
  have hφF : conj z • (φ : 𝓗) - ouGenLin ha φ = Fv := HΓ.right _ hzΓ' Fv
  set ur : ℝ → ℂ := ouRep ha (Φ z Gv) with hurd
  set ud : ℝ → ℂ := ouRepD ha (Φ z Gv) with hudd
  set φr : ℝ → ℂ := ouRep ha (Γ (conj z) Fv) with hφrd
  set φd : ℝ → ℂ := ouRepD ha (Γ (conj z) Fv) with hφdd
  have hrepu := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  have hdomu := ouRep_domain ha u
  have hurc : ContinuousOn ur (Ici 0) := hrepu.1
  have hurae : ((Φ z Gv : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] ur := hrepu.2.1
  have hurd' : ∀ x, 0 < x → HasDerivAt ur (ud x) x := hdomu.2.2.1
  have hsq := domain_sq_facts ha u hxc0.le
  have hu2 : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi xc) := hsq.1
  have hu12 : IntegrableOn (fun x => ouW a x * ‖ud x‖ ^ 2) (Ioi xc) := hsq.2.1
  have hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ur x‖ ^ 2) (Ioi xc) := hsq.2.2
  -- the fuel equation and the cold Robin condition
  have hu₁ : ∀ x, 0 < x → HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      (z - μ + Pr.E x) * ur x - Gr x)) x :=
    fun x hx => fuel_sol_classical ha hν1 hν2.le hVm' hVc u huG hGrc.continuousOn hGG hx
  have hVx := B.hV xc ⟨le_rfl, hxc1⟩
  have hser : serSol ν a 0 (z - μ - a) xc ≠ 0 := by
    rw [sub_right_comm z (μ : ℂ) (a : ℂ)]; exact hVx.1
  set Hν := freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc with hHνd
  have hHν : Hν = evenV ν a (z - a - μ) xc + ((a * xc / ν : ℝ) : ℂ) := by
    rw [hHνd, freeH1_div_freeH hν hser, sub_right_comm z (μ : ℂ) (a : ℂ)]; rfl
  have hHc : 2 * Real.exp a * εE + a * xc / (2 * ν) ≤ Hν.re := by
    rw [hHν, Complex.add_re, Complex.ofReal_re]
    have h1 : -M ≤ (evenV ν a (z - a - μ) xc).re := by
      have := Complex.abs_re_le_norm (evenV ν a (z - a - μ) xc)
      have := neg_abs_le (evenV ν a (z - a - μ) xc).re
      linarith [hVx.2.2]
    have h2 : a / 4 ≤ a * xc / (2 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [B.hν2]
    have h3 : a * xc / ν = 2 * (a * xc / (2 * ν)) := by field_simp
    rw [h3]
    linarith [B.hεEa, B.haM]
  have hHcn : ‖Hν‖ ≤ M + 2 * a := by
    rw [hHν]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : a * xc / ν ≤ 2 * a := by rw [div_le_iff₀ hν]; nlinarith
    linarith [hVx.2.2]
  -- the cold Robin condition for every `z` (`fuel_cold_robin_gen`)
  have hHne : freeH ν a (z - μ - a) xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hzμ : ‖z - (μ : ℂ)‖ ≤ M * a + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg B.hμ0]; linarith [B.hz, B.hμ1]
  have hR0 : 0 < 1 + M + 2 * a := by linarith
  have hR0' : 1 + M + 2 * a ≠ 0 := hR0.ne'
  set εc := εE * Real.exp (-((4 * M + 5) * a + 13)) / (2 * (1 + M + 2 * a) ^ 2) with hεcd
  have hεc0 : 0 ≤ εc := div_nonneg (mul_nonneg hεE (Real.exp_pos _).le) (by positivity)
  have hεce : 2 * (1 + M + 2 * a) ^ 2 * εc = εE * Real.exp (-((4 * M + 5) * a + 13)) := by
    rw [hεcd]; field_simp
  have hεE1 : εE ≤ 1 / 2 := by
    have h1 : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
    nlinarith [B.hεEa, mul_le_mul_of_nonneg_right h1 hεE]
  have hεc1 : εc ≤ 1 / 4 := by
    have he1 : Real.exp (-((4 * M + 5) * a + 13)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 2 ≤ 2 * (1 + M + 2 * a) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he1 hεE, mul_le_mul_of_nonneg_right h2 hεc0]
  have hAb := cold_defect_le (ν := ν) (εc := εc) (xc := xc) (L := M * a + 1) (h := ‖Hν‖) ha.le
    (by linarith) hν1 hxc0.le hxc1 hεE hεc0 hεc1 hεce.le le_rfl (norm_nonneg _) hHcn
  have hA : ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + (M * a + 1) + εc))) * (1 + ‖Hν‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    refine hAb.trans ?_
    rw [div_le_iff₀ hR0]
    nlinarith [hεE1]
  have hrob0 := fuel_cold_robin_gen ha hν1 hν2.le hVm' hVc B.hEc u huG hGrc.continuousOn hGG
    (ε := εc) (L := M * a + 1) hxc0.le hxc1 hGr0 (fun x _ => B.hE0 x) (fun x hx => B.hcold x hx)
    hzμ hHne hA
  have hrob : ‖ud xc - Hν * ur xc‖ ≤ 2 * Real.exp a * εE * ‖ur xc‖ := by
    refine hrob0.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hR1 : 1 + ‖Hν‖ ≤ 1 + M + 2 * a := by linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hAb (by norm_num)) hR1 (by positivity)
      (mul_nonneg (by norm_num) (div_nonneg hεE hR0.le))).trans ?_
    have e : 2 * (εE / (1 + M + 2 * a)) * (1 + M + 2 * a) = 2 * εE := by field_simp
    rw [e]
    have h1 : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
    nlinarith
  -- the fuel comparison
  have hfuel : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η -
      idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ ≤
      fuelD a P c₀ Z δ M Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) :=
    block_fuel B hh hhs hurd' hu₁ hu2 hu12 hxu2 hrob hHc hHcn
  set Fn := Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) with hFnd
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hHnd
  have hFn0 : 0 ≤ Fn := Real.sqrt_nonneg _
  have hHn0 : 0 ≤ Hn := Real.sqrt_nonneg _
  set D := fuelD a P c₀ Z δ M Qinf ch εE with hDd
  have hD0 : 0 ≤ D := fuelD_nonneg B
  set W := 6 * (1 + Z) * Real.sqrt Crho with hWd
  have hW0 : 0 ≤ W := by positivity
  set s := 9 * a * Z / (2 * P) + δ with hsd
  set Rz := 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) with hRzd
  have hRz0 : 0 ≤ Rz := by positivity
  -- the main term
  have hinner : ⟪Fv, Φ z Gv⟫_ℂ = ∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x) :=
    inner_eq_setIntegral Fv (Φ z Gv) hFF hurae
  have hmainb : ‖(ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) -
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t‖ ≤
      (2 * Real.sqrt (2 * Z) * D + 9 * s * Crho) * Fn * Hn :=
    block_main B hurc hf hfs hh hhs hfuel
  have hthr : ⟪fL, thresholdOp hL⟫_ℂ =
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t :=
    inner_toL2_threshold hZZ hf hfs hh hhs
  have hvh : ⟪vL, hL⟫_ℂ = ∫ t in (-Z)..Z, (vVec t : ℂ) * h t := inner_vL_toL2 hZZ hh hhs
  have huf : ⟪fL, uL⟫_ℂ = ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ) := inner_toL2_uL hZZ hf hfs
  have hFnL : ‖fL‖ = Fn := norm_toL2 hZZ hf hfs
  have hHnL : ‖hL‖ = Hn := norm_toL2 hZZ hh hhs
  -- the source norms
  have hsrc : Continuous fun x => Real.sqrt (ν⁻¹ * Pr.F x) := (continuous_const.mul B.hFc).sqrt
  have hNF : ‖Fv‖ ≤ 5 / 4 * P * Fn :=
    gauge_src_norm hP0 hZ0 hxc0 (sr := fun x => Real.sqrt (ν⁻¹ * Pr.F x)) (f := f) hFF
      (fun x hx => src_arg_out B hfs hx) hf hsrc (fun η hη => B.sr_le hη)
  have hNG : ‖Gv‖ ≤ 5 / 4 * P * Hn :=
    gauge_src_norm hP0 hZ0 hxc0 (sr := fun x => Real.sqrt (ν⁻¹ * Pr.F x)) (f := h) hGG
      (fun x hx => src_arg_out B hhs hx) hh hsrc (fun η hη => B.sr_le hη)
  -- the recessive thermal solution and the thermal rank data
  obtain ⟨hY, hY₁, hYnz, hYY, -, hY2, hY12⟩ := recY_facts (z := z) ha (by linarith : (0 : ℝ) ≤ M)
    hm hm1 hgode hgnz hgU hxc12
  have htrd := thermal_rank_data ha φ hφF hFrc.continuousOn hFF hxc0 hFr0 (X₀ := xZ)
    (fun x hx => hFrZ x hx.le) hxc1 hVx.2.1
    (Y := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * gm x)
    (Y₁ := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * (gm1 x + ((a * x : ℝ) : ℂ) * gm x))
    (fun x _ => hY x) (fun x hx => hY₁ x (le_trans hxc12 hx)) hY2 hY12
  obtain ⟨-, hφdc, hIYe⟩ := htrd
  set Yc : ℂ := (Real.exp (a * xc ^ 2 / 2) : ℂ) * gm xc with hYcd
  set Y₁c : ℂ := (Real.exp (a * xc ^ 2 / 2) : ℂ) * (gm1 xc + ((a * xc : ℝ) : ℂ) * gm xc) with hY₁cd
  set IY : ℂ := ∫ x in Ioi xc, (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x *
    conj (Fr x)) with hIYd
  set AfI : ℂ := ∫ η in (-Z)..Z, (rG ν P c₀ Pr.F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))
    with hAfId
  have hφdc' : conj (φd xc) = freeH1 1 a (z - a) xc / freeH 1 a (z - a) xc * conj (φr xc) := hφdc
  have hIY : IY = (ouW a xc : ℂ) * (Yc * conj (φd xc) - conj (φr xc) * Y₁c) := hIYe
  have hIYcov : IY = (Real.sqrt P : ℂ) * AfI := B.IY_cov hf hfs gm
  have hY₁c : Y₁c = Yc * (gm1 xc / gm xc + ((a * xc : ℝ) : ℂ)) := hYY xc
  have hYc : Yc ≠ 0 := hYnz xc
  have hρ : freeH1 1 a (z - a) xc / freeH 1 a (z - a) xc =
      evenV 1 a (z - a) xc + ((a * xc : ℝ) : ℂ) := by
    rw [freeH1_div_freeH one_pos hVx.2.1, div_one]; rfl
  have hH : (ν : ℂ) * Hν = (ν : ℂ) * evenV ν a (z - a - μ) xc + ((a * xc : ℝ) : ℂ) := by
    rw [hHν]; push_cast; field_simp
  have hrank := rank_algebra (ν' := (ν : ℂ)) (m := (ouW a xc : ℂ)) (φc := conj (φr xc))
    (φdc := conj (φd xc)) (uc := ur xc) (udc := ud xc) (Hν := Hν)
    (Vν := evenV ν a (z - a - μ) xc) (V₁ := evenV 1 a (z - a) xc) (U := gm1 xc / gm xc)
    (Yc := Yc) (Y₁c := Y₁c) (IY := IY) (du := ud xc - Hν * ur xc) (axc := ((a * xc : ℝ) : ℂ))
    hφdc' (by ring) hρ hH hY₁c hIY hYc hVU
  have hRW : (ν : ℂ) * ur xc * (IY / Yc) =
      ((ν * Real.sqrt P * Real.exp (-(a * xc ^ 2) / 4) : ℝ) : ℂ) * ur xc *
        (AfI / gY a gm xc) := rank_W (hgnz xc) hIYcov
  have hWl : fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) =
      ((ν * Real.sqrt P * Real.exp (-(a * xc ^ 2) / 4) : ℝ) : ℂ) * ur xc := B.fW_left ur
  set ĉ := chatC a ν μ z gm gm1 xc with hĉd
  set Wl := fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) with hWld
  set Af := AfI / gY a gm xc with hAfd
  set κt := (ν : ℂ) * ((ouW a xc : ℂ) * conj (φr xc) * (ud xc - Hν * ur xc)) with hκtd
  have hT : (ν : ℂ) * ((ouW a xc : ℂ) * (conj (φr xc) * ud xc - ur xc * conj (φd xc))) -
      (1 - (ν : ℂ)) * ((a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (φr xc) * ur xc =
      ĉ * Wl * Af + κt := by
    rw [hrank, hκtd]
    have e1 : (ν : ℂ) * ur xc * ((evenV ν a (z - a - μ) xc - evenV 1 a (z - a) xc) /
        (evenV 1 a (z - a) xc - gm1 xc / gm xc)) * (IY / Yc) =
        ĉ * ((ν : ℂ) * ur xc * (IY / Yc)) := by rw [hĉd]; unfold chatC; ring
    rw [e1, hRW, hWl]
    ring
  have hcast : (((1 - ν) * a * xc : ℝ) : ℂ) = (1 - (ν : ℂ)) * ((a * xc : ℝ) : ℂ) := by
    push_cast; ring
  -- the decomposition
  set Vh := ∫ t in (-Z)..Z, (vVec t : ℂ) * h t with hVhd
  set Uf := ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ) with hUfd
  set Cd := ∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (φr x) * ((Pr.ME.f x : ℂ) * ur x)) with hCdd
  set Ht := ∫ x in Ioi xc, (ouW a x : ℂ) * (ur x *
      ((((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
        ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) -
          (a : ℂ) * (x : ℂ) * conj (φr x)))) with hHtd
  set Mn := (ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) -
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t with hMnd
  set Rk := ĉ * Wl * Af - cOut a ν μ z * (Vh * Uf) with hRkd
  rw [htr, hzone, hinner, hthr, hvh, huf, hFnL, hHnL]
  have hdecomp : (ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) +
      (ν : ℂ) * ((ouW a xc : ℂ) * (conj (φr xc) * ud xc - ur xc * conj (φd xc))) -
      (((1 - ν) * a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (φr xc) * ur xc - Cd + Ht -
      (∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t) -
      cOut a ν μ z * (Vh * Uf) = Mn + Rk + κt - Cd + Ht := by
    rw [hMnd, hRkd]
    linear_combination hT - ((ouW a xc : ℂ) * conj (φr xc) * ur xc) * hcast
  rw [hdecomp]
  refine (norm_five _ _ _ _ _).trans ?_
  -- the rank-one bound
  have hCc : 0 ≤ Cc := (norm_nonneg _).trans hc1
  obtain ⟨hWall, hWV, hWZ⟩ := B.fW_ends (u := ur) hh hhs hfuel
  have hWl' : ‖Wl‖ ≤ (W + D) * Hn := hWall (-Z) ⟨le_rfl, hZZ⟩
  have hVh : ‖Vh‖ ≤ Real.sqrt Cvv * Hn := norm_vh_le hZ0 hh
  obtain ⟨hA, hAU⟩ := B.Af_bounds hm hgnz hgU hf
  have hA' : ‖Af‖ ≤ 3 * Fn := by
    have : ‖Af‖ ≤ 2 * Fn := hA
    linarith
  have hAU' : ‖Af - Uf‖ ≤ (6 * (M + a) * Z / P + δ) * Fn := hAU
  have hrkb : ‖Rk‖ ≤ (L₁ * (W + D) * 3 +
      Cc * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
        Real.sqrt Cvv * (6 * (M + a) * Z / P + δ))) * Fn * Hn :=
    rank_bound_G hĉ hc1 hCc hWl' hWV hVh hA' hAU' hFn0 hHn0 (Real.sqrt_nonneg _)
  -- the cold Robin defect
  have hMpos : 0 < M := by linarith
  have hφc : Real.exp (-(a * xc ^ 2) / 4) * ‖φr xc‖ ≤ 3 * (M * ‖Fv‖) :=
    hTS φ Fv Fr hφF hFF hFrc (fun x hx => gaugeSrc_zero_out B hfv (Or.inl hx))
      (fun x hx => hFrZ x hx) xc le_rfl
  have hNFM : M * ‖Fv‖ ≤ 5 / 4 * P * (M * Fn) := by
    have := mul_le_mul_of_nonneg_left hNF hMpos.le; linarith
  have hκb : ‖κt‖ ≤ 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) * Fn * Hn := by
    have := block_kappa_bound hν hP0 hφc hNFM hrob (by positivity) hWl hWl' (by positivity)
    linarith
  -- the cold integral
  have hun : ‖(u : 𝓗)‖ ≤ P * ‖Gv‖ :=
    ((Φ z).le_opNorm Gv).trans (mul_le_mul_of_nonneg_right hΦP (norm_nonneg _))
  have hcoldb : ‖Cd‖ ≤ M * εE * P ^ 3 * Fn * Hn :=
    cold_term_bound B ha φ u hφF hz0 hEz hun hFn0 hHn0 hNF hNG
  -- the hot remainder, through the `L¹` size of the source on the window
  have hmono := fuel_far_gauge B hurd' hu₁ hGrZ hu2 hu12 hxu2
  have hxcZ : xc ≤ xZ := le_trans hxc1 B.xZ_ge
  obtain ⟨hFint, hL1⟩ := l1_window_le Fv hFF hFrc hxc0 hxcZ (fun x hx hxn => by
    rcases not_and_or.mp hxn with h | h
    · exact hFr0 x ⟨hx.le, (lt_of_not_ge h).le⟩
    · exact hFrZ x (lt_of_not_ge h).le)
  rw [B.xZ_sub_xc] at hL1
  set L1 := ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ with hL1d
  have hL10 : 0 ≤ L1 := setIntegral_nonneg measurableSet_Ioi (fun t _ => by positivity)
  have hw8 : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hw0 : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hwM : a ≤ M * ‖conj z‖ := by rw [Complex.norm_conj]; exact hzM
  have hwM' : ‖conj z‖ ≤ M * a := by rw [Complex.norm_conj]; exact B.hz
  set Kp := 29 * M ^ 2 / Real.sqrt a with hKpd
  have hKp0 : 0 ≤ Kp := by positivity
  have hpt : ∀ x, 0 ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖φr x‖ ≤ Kp * L1 := fun x hx => by
    have hn : ‖conjRep ha (φ : 𝓗) x‖ = Real.exp (-(a * x ^ 2) / 4) * ‖φr x‖ := by
      unfold conjRep
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← hn]
    exact therm_point_L1 ha φ hφF hFF hw8 hw0 B.hM hwM hwM' hFint hx
  have hder : ∀ x, 1 / 2 ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖φd x‖ ≤ (4 * M * Kp + 1) * L1 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h := therm_deriv_L1 ha φ hφF hFF hFrc.continuousOn hFint (K := Kp * L1) (L := L1)
      (fun t ht => hpt t ht.le) le_rfl hx0
    refine h.trans ?_
    have h2 : 2 * ‖conj z‖ / (a * x) ≤ 4 * M := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 4 * M * a)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hKp0 hL10)]
  set NF := ((4 * M + 1) * Kp + 1) * L1 with hNFd
  have hNF0 : 0 ≤ NF := by positivity
  have hφ1 : ∀ x, xc ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * NF :=
    fun x hx => by
      refine (hpt x (le_trans hxc0.le hx)).trans ?_
      rw [hNFd]; nlinarith [mul_nonneg hKp0 hL10]
  have hφ2 : ∀ x, xc ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 9 * NF :=
    fun x hx => by
      refine (hder x (le_trans hxc12 hx)).trans ?_
      rw [hNFd]; nlinarith [mul_nonneg hKp0 hL10, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M) hKp0) hL10]
  have hhot0 := hot_term_NF B ha φ hNF0 hφ1 hφ2 hHn0 (by positivity : (0 : ℝ) ≤ W + D)
    (by positivity : (0 : ℝ) ≤ Rz + D) (hurc.mono (Ici_subset_Ici.mpr hxc0.le)) hmono
    (fun η hη => hWall η hη) hWZ
  -- the size of `N_F`
  have hsa : 8 ≤ Real.sqrt a := by
    have := Real.sqrt_le_sqrt (show (8 : ℝ) ^ 2 ≤ a by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hKp : Kp ≤ 29 * M ^ 2 / 8 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsa
  have hcoef : (4 * M + 1) * Kp + 1 ≤ 21 * M ^ 3 := by
    have h1 : (4 * M + 1) * Kp ≤ (4 * M + 1) * (29 * M ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left hKp (by linarith)
    have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
    have e : (4 * M + 1) * (29 * M ^ 2 / 8) = 29 / 2 * M ^ 3 + 29 / 8 * M ^ 2 := by ring
    linarith
  have hsP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hsPP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP0.le
  have hL1' : L1 ≤ Real.sqrt (2 * Z) / Real.sqrt P * (5 / 4 * P * Fn) := by
    refine hL1.trans ?_
    rw [Real.sqrt_div' _ hP0.le]
    exact mul_le_mul_of_nonneg_left hNF (by positivity)
  have hNFb : NF ≤ 105 / 4 * M ^ 3 * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by
    have e : Real.sqrt (2 * Z) / Real.sqrt P * (5 / 4 * P * Fn) =
        5 / 4 * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by
      rw [show Real.sqrt (2 * Z) / Real.sqrt P * (5 / 4 * P * Fn) =
          5 / 4 * Real.sqrt (2 * Z) * Fn * (P / Real.sqrt P) by ring, Real.div_sqrt]
      ring
    rw [e] at hL1'
    calc NF = ((4 * M + 1) * Kp + 1) * L1 := rfl
      _ ≤ (21 * M ^ 3) * (5 / 4 * Real.sqrt (2 * Z) * Real.sqrt P * Fn) :=
          mul_le_mul hcoef hL1' hL10 (by positivity)
      _ = 105 / 4 * M ^ 3 * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by ring
  have ha32 : 0 < a - 3 / 2 := by linarith
  have hT0 : 0 ≤ 91 / 6 * Z * (W + D) * Hn / (P * Real.sqrt P) +
      28 / (a - 3 / 2) * (Rz + D) * Hn / Real.sqrt P := by positivity
  have hhotb : ‖Ht‖ ≤ 105 * M ^ 3 * a ^ 2 * Real.sqrt (2 * Z) * (91 / 6 * Z * (W + D) / P +
      28 / (a - 3 / 2) * (Rz + D)) * Fn * Hn := by
    refine hhot0.trans ?_
    calc 4 * a ^ 2 * NF * (91 / 6 * Z * (W + D) * Hn / (P * Real.sqrt P) +
          28 / (a - 3 / 2) * (Rz + D) * Hn / Real.sqrt P) ≤
        4 * a ^ 2 * (105 / 4 * M ^ 3 * Real.sqrt (2 * Z) * Real.sqrt P * Fn) *
          (91 / 6 * Z * (W + D) * Hn / (P * Real.sqrt P) +
            28 / (a - 3 / 2) * (Rz + D) * Hn / Real.sqrt P) := by
          gcongr
      _ = 105 * M ^ 3 * a ^ 2 * Real.sqrt (2 * Z) * (91 / 6 * Z * (W + D) / P +
          28 / (a - 3 / 2) * (Rz + D)) * Fn * Hn := by
          field_simp
  refine (add_le_add (add_le_add (add_le_add (add_le_add hmainb hrkb) hκb) hcoldb) hhotb).trans
    (le_of_eq ?_)
  simp only [blockErrP]
  ring

end BlockP

end ThermoBlowup
