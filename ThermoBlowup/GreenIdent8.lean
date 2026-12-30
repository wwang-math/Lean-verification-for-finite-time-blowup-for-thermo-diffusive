/-
# Task N (self-assigned), part 2: the cold side of the sector rows

* `norm_le_of_logDeriv`: `|g(y)| ≤ |g(b)|e^{K(b−y)}` when `Re(g'/g) ≥ −K` on `[y, b]`.
* `cold_ratio_bound`: the even cold solution `g` of `dg'' + axg' − Eg = (z − a − μ)g` on `[0, X]`
  (`X ≤ 1`, `0 ≤ E ≤ ε ≤ 1` there, `g(0) = 1`, `g'(0) = 0`) has no zero and
  `|g(y)| ≤ e^{768}|g(X)|` for `0 ≤ y ≤ X`, on the sector `Re z ≥ −σ|z|` (`σ ≤ 1/96`),
  `|z| ≥ 196a²`, `a ≥ 4`. This is the boundedness part of the cold estimate
  `|H_E(y)/H_E(x_c)| ≤ Ce^{−c√R(x_c−y)}` of the proof of `nativesectorv4:robin`, from the
  Riccati size and growth bounds (`riccati_even_size`, `riccati_even_growth`).
* `cold_rows`: the local scalar rows extend to the cold side: for `x ∈ [0, x_c]`,
  `|√m(x)(Φ_zg)(x)| ≤ e^{768}|√m(x_c)(Φ_zg)(x_c)| + (1 + e^{768})·128R^{−1/2}√ε_c‖h‖`
  (the cold row identity `Φ̂(x, s)ρ(x_c) = Φ̂(x_c, s)ρ(x)` of Task J).
-/
import ThermoBlowup.GreenIdent7
import ThermoBlowup.ColdRiccati
import ThermoBlowup.CutDecomp

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar CutDecomp

/-! ### Norm growth from the logarithmic derivative -/

/-- **`|g(y)| ≤ |g(b)|e^{K(b−y)}`** when `Re(g'/g) ≥ −K` and `g ≠ 0` on `[y, b]`. -/
lemma norm_le_of_logDeriv {g g1 : ℝ → ℂ} (hg : ∀ x, HasDerivAt g (g1 x) x) {y b K : ℝ}
    (hyb : y ≤ b) (hnz : ∀ x ∈ Icc y b, g x ≠ 0)
    (hK : ∀ x ∈ Icc y b, -K ≤ (g1 x / g x).re) :
    ‖g y‖ ≤ ‖g b‖ * Real.exp (K * (b - y)) := by
  set ψ : ℝ → ℝ := fun x => ‖g x‖ ^ 2 * Real.exp (2 * K * x) with hψ
  have hd : ∀ x ∈ Icc y b, HasDerivAt ψ (2 * ((g1 x / g x).re + K) * (‖g x‖ ^ 2 *
      Real.exp (2 * K * x))) x := by
    intro x hx
    have hgx : HasDerivAt g ((g1 x / g x) * g x) x := by
      rw [div_mul_cancel₀ _ (hnz x hx)]; exact hg x
    have h1 := normSq_hasDerivAt_of_linear hgx
    have h2 : HasDerivAt (fun x => Real.exp (2 * K * x)) (Real.exp (2 * K * x) * (2 * K)) x :=
      ((hasDerivAt_id' x).const_mul (2 * K)).exp.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hmono : MonotoneOn ψ (Icc y b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc y b) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
      have := hK x (Ioo_subset_Icc_self hx)
      have : 0 ≤ ‖g x‖ ^ 2 * Real.exp (2 * K * x) := by positivity
      nlinarith
  have h := hmono (left_mem_Icc.mpr hyb) (right_mem_Icc.mpr hyb) hyb
  simp only [hψ] at h
  -- `‖g y‖² ≤ ‖g b‖²e^{2K(b−y)}`
  have h2 : ‖g y‖ ^ 2 ≤ (‖g b‖ * Real.exp (K * (b - y))) ^ 2 := by
    have e : (‖g b‖ * Real.exp (K * (b - y))) ^ 2 =
        ‖g b‖ ^ 2 * Real.exp (2 * K * b) / Real.exp (2 * K * y) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]
      congr 2; push_cast; ring
    rw [e, le_div_iff₀ (Real.exp_pos _)]
    exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2

/-! ### The cold ratio bound -/

/-- **The cold ratio bound**: the even cold solution has no zero on `[0, X]` and
`|g(y)| ≤ e^{768}|g(X)|` there. -/
theorem cold_ratio_bound {z : ℂ} {a μ σ d ε X : ℝ} {g g1 g2 : ℝ → ℂ} {E : ℝ → ℝ}
    (ha : 4 ≤ a) (hσ : σ ≤ 1 / 96) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hd1 : 1 / 2 ≤ d)
    (hε1 : ε ≤ 1) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1) (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hEc : ContinuousOn E (Icc 0 X)) (hE0 : ∀ x ∈ Icc 0 X, 0 ≤ E x)
    (hEε : ∀ x ∈ Icc 0 X, E x ≤ ε)
    (hode : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E x : ℂ) * g x =
      (z - ((a + μ : ℝ) : ℂ)) * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    (∀ x ∈ Icc 0 X, g x ≠ 0) ∧ ∀ y ∈ Icc 0 X, ‖g y‖ ≤ Real.exp 768 * ‖g X‖ := by
  have hd : 0 < d := by linarith
  have ha0 : 0 ≤ a := by linarith
  -- the clipped profile
  set cl : ℝ → ℝ := fun x => max 0 (min x X) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclI : ∀ x, cl x ∈ Icc 0 X := fun x =>
    ⟨le_max_left _ _, max_le hX0 (min_le_right _ _)⟩
  have hclid : ∀ x ∈ Icc 0 X, cl x = x := fun x hx => by
    simp only [hcl]; rw [min_eq_left hx.2, max_eq_right hx.1]
  set E' : ℝ → ℝ := fun x => E (cl x) with hE'
  have hE'c : Continuous E' := hEc.comp_continuous hclc hclI
  have hE'0 : ∀ x, 0 ≤ E' x := fun x => hE0 _ (hclI x)
  have hE'ε : ∀ x, E' x ≤ ε := fun x => hEε _ (hclI x)
  have hode' : ∀ x ∈ Icc 0 X, (d : ℂ) * g2 x + (a * x : ℝ) * g1 x - (E' x : ℂ) * g x =
      (z - ((a + μ : ℝ) : ℂ)) * g x := fun x hx => by
    simp only [hE', hclid x hx]; exact hode x hx
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.mpr fun x => (hg1 x).continuousAt
  -- the spectral parameter
  obtain ⟨hl0, hsec, hlz, hlz2⟩ := fixed_lambda_sector (by linarith) hσ hμ0 hμ1 hre hR
  set lam := z - ((a + μ : ℝ) : ℂ) with hlam
  have hε0 : 0 ≤ ε := (hE0 0 ⟨le_rfl, hX0⟩).trans (hEε 0 ⟨le_rfl, hX0⟩)
  have hl98 : 98 * a ^ 2 ≤ ‖lam‖ := by linarith
  have hlam8 : 8 * a + 4 * ε ≤ ‖lam‖ := by nlinarith
  have hlam128 : 128 * (2 * a + ε) ≤ ‖lam‖ := by nlinarith
  have hroot := riccati_even_root hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam8 hg hg1 hgc
    hg1c hE'c hE'0 hE'ε hode' hneu hg0
  have hsize := riccati_even_size hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam8 hg hg1 hgc
    hg1c hE'c hE'0 hE'ε hode' hneu hg0
  have hgrow := riccati_even_growth hd ha0 (by norm_num) (by norm_num) hsec hl0 hlam128 hg hg1
    hgc hg1c hE'c hE'0 hE'ε hode' hneu hg0
  have hnz : ∀ x ∈ Icc 0 X, g x ≠ 0 := fun x hx => (hroot x hx).1
  refine ⟨hnz, ?_⟩
  -- the scales `r = √(2d|λ|)`, `x₀ = 64d/r`, `K₁ = 12r/d`
  set r := √(2 * d * ‖lam‖) with hr
  have hr2 : r ^ 2 = 2 * d * ‖lam‖ := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by have := norm_nonneg lam; nlinarith)
  have h4a : 4 * a ≤ r := by
    have : (4 * a) ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hrpos.le this
  set x₀ := 64 * d / r with hx₀
  have hx₀0 : 0 ≤ x₀ := by positivity
  -- the size bound `|g'/g| ≤ 12r/d`
  have hK1 : ∀ x ∈ Icc 0 X, ‖g1 x / g x‖ ≤ 12 * r / d := by
    intro x hx
    refine (hsize x hx).trans ?_
    have hax : (a * x) ^ 2 ≤ a ^ 2 := by
      have h1 : a * x ≤ a := by nlinarith [hx.1, hx.2]
      have h0 : 0 ≤ a * x := mul_nonneg ha0 hx.1
      nlinarith
    have hs : √((a * x) ^ 2 + 4 * d * ‖lam‖) ≤ 2 * r := by
      have : (a * x) ^ 2 + 4 * d * ‖lam‖ ≤ (2 * r) ^ 2 := by
        have h1 : (2 * r) ^ 2 = 8 * d * ‖lam‖ := by rw [mul_pow, hr2]; ring
        rw [h1]; nlinarith
      calc √((a * x) ^ 2 + 4 * d * ‖lam‖) ≤ √((2 * r) ^ 2) := Real.sqrt_le_sqrt this
        _ = 2 * r := Real.sqrt_sq (by positivity)
    calc 6 * √((a * x) ^ 2 + 4 * d * ‖lam‖) / d ≤ 6 * (2 * r) / d := by gcongr
      _ = 12 * r / d := by ring
  -- monotone beyond `x₀`
  have hpos : ∀ x ∈ Icc 0 X, x₀ ≤ x → 0 ≤ (g1 x / g x).re := by
    intro x hx hxx
    have h8 : 8 ≤ r / (8 * d) * x := by
      have e : r / (8 * d) * x₀ = 8 := by rw [hx₀]; field_simp; ring
      have : r / (8 * d) * x₀ ≤ r / (8 * d) * x := mul_le_mul_of_nonneg_left hxx (by positivity)
      linarith
    have hax : 4 * (a * x) ≤ r := by nlinarith [hx.2, hx.1]
    have := (hgrow x hx h8 hax).2
    have : 0 ≤ r / (16 * d) := by positivity
    linarith
  have hmonoX : ∀ y ∈ Icc 0 X, x₀ ≤ y → ‖g y‖ ≤ ‖g X‖ := by
    intro y hy hyx
    have h := norm_le_of_logDeriv hg hy.2 (fun x hx => hnz x ⟨hy.1.trans hx.1, hx.2⟩)
      (K := 0) (fun x hx => by
        have := hpos x ⟨hy.1.trans hx.1, hx.2⟩ (hyx.trans hx.1); linarith)
    simpa using h
  have hshort : ∀ y b : ℝ, 0 ≤ y → y ≤ b → b ≤ X → b ≤ x₀ →
      ‖g y‖ ≤ ‖g b‖ * Real.exp 768 := by
    intro y b hy hyb hbX hbx
    have h := norm_le_of_logDeriv hg hyb (fun x hx => hnz x ⟨hy.trans hx.1, hx.2.trans hbX⟩)
      (K := 12 * r / d) (fun x hx => by
        have h1 := hK1 x ⟨hy.trans hx.1, hx.2.trans hbX⟩
        have h2 := Complex.abs_re_le_norm (g1 x / g x)
        have h3 := neg_abs_le (g1 x / g x).re
        linarith)
    have hK : 12 * r / d * (b - y) ≤ 768 := by
      have : b - y ≤ x₀ := by linarith
      calc 12 * r / d * (b - y) ≤ 12 * r / d * x₀ :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 768 := by rw [hx₀]; field_simp; ring
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hK) (norm_nonneg _))
  intro y hy
  have hE1 : 1 ≤ Real.exp 768 := Real.one_le_exp (by norm_num)
  rcases le_total x₀ y with hyx | hyx
  · have := hmonoX y hy hyx
    have := norm_nonneg (g X)
    nlinarith
  · rcases le_total X x₀ with hXx | hXx
    · have := hshort y X hy.1 hy.2 le_rfl hXx
      linarith
    · have h1 := hshort y x₀ hy.1 hyx hXx le_rfl
      have h2 := hmonoX x₀ ⟨hx₀0, hXx⟩ le_rfl
      calc ‖g y‖ ≤ ‖g x₀‖ * Real.exp 768 := h1
        _ ≤ ‖g X‖ * Real.exp 768 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp 768 * ‖g X‖ := by ring

/-! ### The cold rows -/

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **A cold piece**: `|∫_0^b Φ̂_z(x, y)√m(y)g(y)dy| ≤ 128R^{−1/2}√ε_c‖h‖` when `|g| ≤ s|h|` and
`∫_0^b s² ≤ ε_c`. -/
lemma cold_piece (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {x b : ℝ} (hx : 0 ≤ x)
    {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {εc : ℝ}
    (hscold : IntegrableOn (fun y => s y ^ 2) (Ioc 0 b)) (hεc : ∫ y in Ioc 0 b, s y ^ 2 ≤ εc)
    {g h : 𝓗} (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖) :
    ‖∫ y in Ioc 0 b, D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖ ≤
      128 / √‖z‖ * √εc * ‖h‖ := by
  have ha := D.ha
  have hR := hgood.pos
  set k : ℝ → ℂ := fun y => D.kernel z x y with hkd
  set hh : ℝ → ℂ := fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) * (h : ℝ → ℂ) y with hhd
  have hsub : Ioc 0 b ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hmeas_k : AEStronglyMeasurable k (volume.restrict (Ioc 0 b)) :=
    (ScalarData.aesm_kernel_row hgood hx).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hhm : AEStronglyMeasurable (h : ℝ → ℂ) (volume.restrict (Ioc 0 b)) :=
    ((Lp.aestronglyMeasurable h).mono_ac (ouMeasure_ac a)).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hmeas_hh : AEStronglyMeasurable hh (volume.restrict (Ioc 0 b)) :=
    (by fun_prop : Continuous fun y : ℝ => ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ)
      ).aestronglyMeasurable.mul hhm
  have hhsq : ∀ y, ‖hh y‖ ^ 2 = ouW a y * ‖(h : ℝ → ℂ) y‖ ^ 2 := by
    intro y
    simp only [hhd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow]
    rw [← Real.exp_nat_mul]; unfold ouW; congr 1; congr 1; ring
  have hhint0 : IntegrableOn (fun y => ‖hh y‖ ^ 2) (Ioi 0) :=
    (integrableOn_sq_of_memLp ha (Lp.memLp h)).congr_fun (fun y _ => (hhsq y).symm)
      measurableSet_Ioi
  have hhint : IntegrableOn (fun y => ‖hh y‖ ^ 2) (Ioc 0 b) := hhint0.mono_set hsub
  have hhle : ∫ y in Ioc 0 b, ‖hh y‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    have e : ∫ y in Ioi 0, ‖hh y‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [norm_sq_eq_integral, integral_ouMeasure_real]
      exact setIntegral_congr_fun measurableSet_Ioi (fun y _ => hhsq y)
    rw [← e]
    exact setIntegral_mono_set hhint0 (ae_of_all _ fun y => by positivity) (Eventually.of_forall hsub)
  have hk128 : ∀ y, 0 ≤ y → ‖k y‖ ≤ 128 / √‖z‖ := by
    intro y hy
    have h := ScalarData.kernel_bound' hgood hx hy
    have : Real.exp (-(√‖z‖ / 65 * |x - y|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := Real.sqrt_nonneg ‖z‖; have := abs_nonneg (x - y); nlinarith)
    have h0 : 0 ≤ 128 / √‖z‖ := by positivity
    calc ‖k y‖ ≤ 128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) := h
      _ ≤ 128 / √‖z‖ * 1 := mul_le_mul_of_nonneg_left this h0
      _ = 128 / √‖z‖ := mul_one _
  -- the majorant `|k|s|ĥ|` and Cauchy–Schwarz
  have hu : AEStronglyMeasurable (fun y => ‖k y‖ * s y) (volume.restrict (Ioc 0 b)) :=
    hmeas_k.norm.mul hsm.aestronglyMeasurable
  have hu2 : Integrable (fun y => (‖k y‖ * s y) ^ 2) (volume.restrict (Ioc 0 b)) := by
    refine Integrable.mono' (hscold.const_mul ((128 / √‖z‖) ^ 2)) (hu.pow 2)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hk128 y (le_of_lt hy.1)) 2)
      (sq_nonneg _)
  have hmaj : IntegrableOn (fun y => ‖k y‖ * s y * ‖hh y‖) (Ioc 0 b) :=
    ((memLp_two_iff_integrable_sq hu).mpr hu2).integrable_mul
      ((memLp_two_iff_integrable_sq hmeas_hh.norm).mpr hhint)
  have hdom : ∀ᵐ y ∂(volume.restrict (Ioc 0 b)),
      ‖k y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖ ≤ ‖k y‖ * s y * ‖hh y‖ := by
    have hgs' := ae_restrict_of_ae_restrict_of_subset hsub hgs
    filter_upwards [hgs'] with y hy
    simp only [hhd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := norm_nonneg (k y); have := Real.exp_pos (-(a * y ^ 2) / 4)
    calc ‖k y‖ * (Real.exp (-(a * y ^ 2) / 4) * ‖(g : ℝ → ℂ) y‖)
        ≤ ‖k y‖ * (Real.exp (-(a * y ^ 2) / 4) * (s y * ‖(h : ℝ → ℂ) y‖)) := by gcongr
      _ = ‖k y‖ * s y * (Real.exp (-(a * y ^ 2) / 4) * ‖(h : ℝ → ℂ) y‖) := by ring
  have hcs := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict (Ioc 0 b))
    (fun y => mul_nonneg (norm_nonneg _) (hs0 y)) (fun y => norm_nonneg (hh y)) hu
    hmeas_hh.norm hu2 hhint
  have hsq1 : √(∫ y in Ioc 0 b, (‖k y‖ * s y) ^ 2) ≤ 128 / √‖z‖ * √εc := by
    have hε0 : 0 ≤ εc := le_trans (setIntegral_nonneg measurableSet_Ioc
      (fun y _ => sq_nonneg (s y))) hεc
    have h1 : ∫ y in Ioc 0 b, (‖k y‖ * s y) ^ 2 ≤ (128 / √‖z‖) ^ 2 * εc := by
      calc ∫ y in Ioc 0 b, (‖k y‖ * s y) ^ 2 ≤ ∫ y in Ioc 0 b, (128 / √‖z‖) ^ 2 * s y ^ 2 :=
            setIntegral_mono_on hu2 (hscold.const_mul _) measurableSet_Ioc (fun y hy => by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
                (hk128 y (le_of_lt hy.1)) 2) (sq_nonneg _))
        _ = (128 / √‖z‖) ^ 2 * ∫ y in Ioc 0 b, s y ^ 2 := integral_const_mul _ _
        _ ≤ (128 / √‖z‖) ^ 2 * εc := mul_le_mul_of_nonneg_left hεc (sq_nonneg _)
    calc √(∫ y in Ioc 0 b, (‖k y‖ * s y) ^ 2) ≤ √((128 / √‖z‖) ^ 2 * εc) := Real.sqrt_le_sqrt h1
      _ = 128 / √‖z‖ * √εc := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsq2 : √(∫ y in Ioc 0 b, ‖hh y‖ ^ 2) ≤ ‖h‖ := by
    calc √(∫ y in Ioc 0 b, ‖hh y‖ ^ 2) ≤ √(‖h‖ ^ 2) := Real.sqrt_le_sqrt hhle
      _ = ‖h‖ := Real.sqrt_sq (norm_nonneg _)
  calc ‖∫ y in Ioc 0 b, k y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖
      ≤ ∫ y in Ioc 0 b, ‖k y‖ * s y * ‖hh y‖ := norm_integral_le_of_norm_le hmaj hdom
    _ ≤ √(∫ y in Ioc 0 b, (‖k y‖ * s y) ^ 2) * √(∫ y in Ioc 0 b, ‖hh y‖ ^ 2) := hcs
    _ ≤ 128 / √‖z‖ * √εc * ‖h‖ :=
        mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)

/-- **The cold rows**: for `x ∈ [0, x_c]`,
`|√m(x)(Φ_zg)(x)| ≤ e^{768}|√m(x_c)(Φ_zg)(x_c)| + (1 + e^{768})·128R^{−1/2}√ε_c‖h‖`. -/
theorem cold_rows (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re) (ha4 : 4 ≤ a) (hR : 196 * a ^ 2 ≤ ‖z‖)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {εE : ℝ} (hεE : εE ≤ 1) (hVc : ContinuousOn (fun x => μ - D.V x) (Icc 0 b))
    (hV0 : ∀ x ∈ Icc 0 b, 0 ≤ μ - D.V x) (hVε : ∀ x ∈ Icc 0 b, μ - D.V x ≤ εE)
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 b, (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((μ - D.V x : ℝ) : ℂ) * gc x = (z - ((a + μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hg0 : gc 0 = 1)
    {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {εc : ℝ}
    (hscold : IntegrableOn (fun y => s y ^ 2) (Ioc 0 b)) (hεc : ∫ y in Ioc 0 b, s y ^ 2 ≤ εc)
    {g h : 𝓗} (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {x : ℝ} (hx : x ∈ Icc 0 b) :
    ‖conjRep D.ha (D.inv z g) x‖ ≤
      Real.exp 768 * ‖conjRep D.ha (D.inv z g) b‖ +
        (1 + Real.exp 768) * (128 / √‖z‖ * √εc * ‖h‖) := by
  have ha := D.ha
  -- the cold solution: no zero, and the ratio bound
  have hode' : ∀ x ∈ Icc 0 b, (D.ν : ℂ) * gc2 x + (a * x : ℝ) * gc1 x -
      ((μ - D.V x : ℝ) : ℂ) * gc x = (z - ((a + μ : ℝ) : ℂ)) * gc x := fun x hx => by
    have := hode x hx; push_cast at this ⊢; linear_combination this
  obtain ⟨hnz, hratio⟩ := cold_ratio_bound (E := fun x => μ - D.V x) ha4 hσ hμ0 hμ1 D.hν1 hεE
    hre hR hb0 hb1 hgc hgc1 hVc hV0 hVε hode' hneu hg0
  -- the split of both rows at `b`
  have hrep : ∀ x', 0 ≤ x' → conjRep D.ha (D.inv z g) x' =
      (∫ y in Ioc 0 b, D.kernel z x' y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)) +
        ∫ y in Ioi b, D.kernel z x' y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y) := by
    intro x' hx'
    rw [ScalarData.kernel_integral_repr hgood hx' g, ← Ioc_union_Ioi_eq_Ioi hb0]
    have hI := ScalarData.integrableOn_kernel_mul hgood hx' g
    rw [← Ioc_union_Ioi_eq_Ioi hb0] at hI
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hI.mono_set subset_union_left) (hI.mono_set subset_union_right)
  -- the hot parts are proportional: `∫_b^∞ Φ̂(x, ·)ĝ = (ρ(x)/ρ(b))∫_b^∞ Φ̂(b, ·)ĝ`
  have hρb : coldRho a D.ν gc b ≠ 0 := by
    unfold coldRho
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hnz b ⟨hb0, le_rfl⟩)
  have hcold := fun (y : ℝ) (hy : b < y) => cold_row_identity D hgood hσ0 (by linarith) hre hb0
    hgc hgc1 hode hneu (fun x hx => hnz x hx) hx (le_of_lt hy)
  have hprop : ∫ y in Ioi b, D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) *
      (g : ℝ → ℂ) y) = (coldRho a D.ν gc x / coldRho a D.ν gc b) *
        ∫ y in Ioi b, D.kernel z b y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have h1 := hcold y hy
    have h2 : D.kernel z x y = D.kernel z b y * coldRho a D.ν gc x / coldRho a D.ν gc b := by
      rw [eq_div_iff hρb, h1]
    rw [h2]
    ring
  -- the ratio `|ρ(x)/ρ(b)| ≤ e^{768}`
  have hρ : ‖coldRho a D.ν gc x / coldRho a D.ν gc b‖ ≤ Real.exp 768 := by
    unfold coldRho
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hgb : 0 < ‖gc b‖ := norm_pos_iff.mpr (hnz b ⟨hb0, le_rfl⟩)
    have hgx := hratio x hx
    have hex : Real.exp ((gb₀ a D.ν + gβ a D.ν) * x ^ 2) ≤
        Real.exp ((gb₀ a D.ν + gβ a D.ν) * b ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h0 : 0 ≤ gb₀ a D.ν + gβ a D.ν := by
        have := gb₀_nonneg (ν := D.ν) ha (by linarith [D.hν1]) D.hν2
        unfold gβ; have := D.hν1; positivity
      have hx2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      exact mul_le_mul_of_nonneg_left hx2 h0
    rw [div_le_iff₀ (by positivity)]
    calc Real.exp ((gb₀ a D.ν + gβ a D.ν) * x ^ 2) * ‖gc x‖
        ≤ Real.exp ((gb₀ a D.ν + gβ a D.ν) * b ^ 2) * (Real.exp 768 * ‖gc b‖) :=
          mul_le_mul hex hgx (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp 768 * (Real.exp ((gb₀ a D.ν + gβ a D.ν) * b ^ 2) * ‖gc b‖) := by ring
  -- assemble
  have hcx := cold_piece D hgood hx.1 hsm hs0 hscold hεc hgs
  have hcb := cold_piece D hgood hb0 hsm hs0 hscold hεc hgs
  rw [hrep x hx.1, hprop]
  have hhot : ∫ y in Ioi b, D.kernel z b y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) *
      (g : ℝ → ℂ) y) = conjRep D.ha (D.inv z g) b -
        ∫ y in Ioc 0 b, D.kernel z b y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y) := by
    rw [hrep b hb0]; ring
  rw [hhot]
  set C := 128 / √‖z‖ * √εc * ‖h‖ with hC
  have hC0 : 0 ≤ C := by positivity
  calc ‖(∫ y in Ioc 0 b, D.kernel z x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)) +
        coldRho a D.ν gc x / coldRho a D.ν gc b * (conjRep D.ha (D.inv z g) b -
          ∫ y in Ioc 0 b, D.kernel z b y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) *
            (g : ℝ → ℂ) y))‖
      ≤ C + Real.exp 768 * (‖conjRep D.ha (D.inv z g) b‖ + C) := by
        refine (norm_add_le _ _).trans (add_le_add hcx ?_)
        rw [norm_mul]
        exact mul_le_mul hρ ((norm_sub_le _ _).trans (add_le_add le_rfl hcb)) (norm_nonneg _)
          (Real.exp_pos _).le
    _ = Real.exp 768 * ‖conjRep D.ha (D.inv z g) b‖ + (1 + Real.exp 768) * C := by ring

end ThermoBlowup.GreenIdent
