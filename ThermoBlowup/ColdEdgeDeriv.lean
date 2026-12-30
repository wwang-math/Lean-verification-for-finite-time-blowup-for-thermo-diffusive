/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `coldregv3:theorem`, Step 5: parameter derivatives of the edge problem

"Differentiating this exact linear IVP in its three coefficients gives zero initial data with
respective forcings `-y'`, `ty'`, and `-y`. Applying the same integral estimate gives
`|∂_{κ₁}y| ≤ Ct²`, `|∂_{κ₁}y'| ≤ Ct`, `|∂_{κ₂}y| + |∂_δy| ≤ Ct³`, `|∂_{κ₂}y'| + |∂_δy'| ≤ Ct²`."

For a family of coefficients `r ↦ (κ₁, κ₂, δ)(r)` of the scaled edge problem
`y'' = -(κ₁ - κ₂t)y' - δy`, `y(0) = 0`, `y'(0) = 1`, this file proves that the solution is
differentiable in `r`, with
`|∂_ry'(t)| ≤ 3(|κ₁'|t + |κ₂'|t² + |δ'|t²)` and `|∂_ry(t)| ≤ 3(|κ₁'|t² + |κ₂'|t³ + |δ'|t³)`,
and bounds the derivatives of the edge errors `e₁⁰ = log(y(h)/h)` and
`e₂⁰ = hy'(h)/y(h) - 1` when the matching point `h = h(r)` moves as well.
-/
import ThermoBlowup.ColdRegion
import ThermoBlowup.ZoneDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Real Set Filter Topology Metric Asymptotics

namespace ThermoBlowup

/-- **The forced edge problem.** If `Y'' = -(κ₁ - κ₂t)Y' - δY + F` on `[0, T]`,
`Y(0) = Y'(0) = 0`, `|F| ≤ m` and `κ₁T + κ₂T² + δT² ≤ 1/4`, then `|Y'(T)| ≤ 2mT` and
`|Y(T)| ≤ 2mT²`. -/
theorem forced_edge_bound {κ₁ κ₂ δ T m : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hδ : 0 ≤ δ)
    (hT : 0 ≤ T) {Y Y' F : ℝ → ℝ} (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ∈ Icc 0 T, HasDerivAt Y' (-(κ₁ - κ₂ * t) * Y' t - δ * Y t + F t) t)
    (hY0 : Y 0 = 0) (hY0' : Y' 0 = 0) (hsmall : κ₁ * T + κ₂ * T ^ 2 + δ * T ^ 2 ≤ 1 / 4)
    (hF : ∀ t ∈ Icc 0 T, |F t| ≤ m) :
    |Y' T| ≤ 2 * m * T ∧ |Y T| ≤ 2 * m * T ^ 2 := by
  have hT0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hm : 0 ≤ m := (abs_nonneg _).trans (hF 0 hT0)
  have hcont : ContinuousOn (fun t => |Y' t|) (Icc 0 T) := fun t ht =>
    (hY' t ht).continuousAt.continuousWithinAt.abs
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hT0⟩ hcont
  set M := |Y' s₀| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  have hle : ∀ t ∈ Icc 0 T, |Y' t| ≤ M := fun t ht => hmax ht
  have hYb : ∀ t ∈ Icc 0 T, |Y t| ≤ M * t := by
    intro t ht
    have h := abs_sub_le_of_hasDerivAt (φ := Y) (φ' := Y') (M := M) ht.1
      (fun s hs => hY s ⟨hs.1, hs.2.trans ht.2⟩) (fun s hs => hle s ⟨hs.1, hs.2.trans ht.2⟩)
    rwa [hY0, sub_zero, sub_zero] at h
  have hY'b : ∀ t ∈ Icc 0 T, |Y' t| ≤ (κ₁ * T + κ₂ * T ^ 2 + δ * T ^ 2) * M + m * T := by
    intro t ht
    have hb : ∀ s ∈ Icc 0 t, |-(κ₁ - κ₂ * s) * Y' s - δ * Y s + F s| ≤
        (κ₁ + κ₂ * T + δ * T) * M + m := by
      intro s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 : |κ₁ - κ₂ * s| ≤ κ₁ + κ₂ * T := by
        rw [abs_le]; constructor <;> nlinarith [hs'.1, hs'.2]
      have h2 : |Y s| ≤ M * T := (hYb s hs').trans (mul_le_mul_of_nonneg_left hs'.2 hM0)
      have h3 := hle s hs'
      have h4 := hF s hs'
      have h5 : |-(κ₁ - κ₂ * s) * Y' s| ≤ (κ₁ + κ₂ * T) * M := by
        rw [abs_mul, abs_neg]; exact mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      have h6 : |δ * Y s| ≤ δ * (M * T) := by
        rw [abs_mul, abs_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left h2 hδ
      have h7 := abs_add_le (-(κ₁ - κ₂ * s) * Y' s - δ * Y s) (F s)
      have h8 := abs_sub (-(κ₁ - κ₂ * s) * Y' s) (δ * Y s)
      nlinarith
    have h := abs_sub_le_of_hasDerivAt (φ := Y') (φ' := fun s => -(κ₁ - κ₂ * s) * Y' s -
      δ * Y s + F s) ht.1 (fun s hs => hY' s ⟨hs.1, hs.2.trans ht.2⟩) hb
    rw [hY0', sub_zero, sub_zero] at h
    have h2 : ((κ₁ + κ₂ * T + δ * T) * M + m) * t ≤ ((κ₁ + κ₂ * T + δ * T) * M + m) * T :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have e : ((κ₁ + κ₂ * T + δ * T) * M + m) * T =
        (κ₁ * T + κ₂ * T ^ 2 + δ * T ^ 2) * M + m * T := by ring
    linarith
  have hMle : M ≤ 2 * m * T := by
    have h := hY'b s₀ hs₀
    have h2 := mul_le_mul_of_nonneg_right hsmall hM0
    have h3 : 0 ≤ m * T := mul_nonneg hm hT
    linarith
  refine ⟨(hle T ⟨hT, le_rfl⟩).trans hMle, ?_⟩
  have h := hYb T ⟨hT, le_rfl⟩
  have h2 := mul_le_mul_of_nonneg_right hMle hT
  have e : 2 * m * T * T = 2 * m * T ^ 2 := by ring
  linarith

/-! ### The edge problem with its coefficients as state -/

/-- The state `(y, y', (κ₁, κ₂, δ))`. -/
abbrev EState := ℝ × ℝ × (ℝ × ℝ × ℝ)

/-- The edge field with the coefficients carried as constant state. -/
noncomputable def edgeAug (t : ℝ) (Y : EState) : EState :=
  (Y.2.1, -(Y.2.2.1 - Y.2.2.2.1 * t) * Y.2.1 - Y.2.2.2.2 * Y.1, (0, 0, 0))

/-- Its linearization. -/
noncomputable def edgeLin (t : ℝ) (Y V : EState) : EState :=
  (V.2.1, -(Y.2.2.1 - Y.2.2.2.1 * t) * V.2.1 - (V.2.2.1 - V.2.2.2.1 * t) * Y.2.1 -
    Y.2.2.2.2 * V.1 - V.2.2.2.2 * Y.1, (0, 0, 0))

lemma hasDerivAt_edgeAug_line (t : ℝ) (Y V : EState) :
    HasDerivAt (fun s : ℝ => edgeAug t (Y + s • V)) (edgeLin t Y V) 0 := by
  obtain ⟨y, y', κ₁, κ₂, δ⟩ := Y
  obtain ⟨φ, φ', β₁, β₂, β₃⟩ := V
  simp only [edgeAug, edgeLin, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  have L : ∀ u w : ℝ, HasDerivAt (fun s : ℝ => u + s * w) w 0 := fun u w => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add u
  have h2 : HasDerivAt (fun s : ℝ => -((κ₁ + s * β₁) - (κ₂ + s * β₂) * t) * (y' + s * φ') -
      (δ + s * β₃) * (y + s * φ))
      (-(κ₁ - κ₂ * t) * φ' - (β₁ - β₂ * t) * y' - δ * φ - β₃ * y) 0 := by
    have k1 := (((L κ₁ β₁).sub ((L κ₂ β₂).mul_const t)).neg).mul (L y' φ')
    have k2 := (L δ β₃).mul (L y φ)
    refine (k1.sub k2).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.sub_apply, zero_mul, add_zero]
    ring
  have h0 : HasDerivAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
    hasDerivAt_const _ _
  exact (L y' φ').prodMk (h2.prodMk h0)

lemma contDiff_edgeAug : ContDiff ℝ 1 (fun p : ℝ × EState => edgeAug p.1 p.2) := by
  unfold edgeAug
  fun_prop

/-- The partial derivative of the edge field in the state. -/
noncomputable def edgeD (t : ℝ) (Y : EState) : EState →L[ℝ] EState :=
  (fderiv ℝ (fun p : ℝ × EState => edgeAug p.1 p.2) (t, Y)).comp
    (ContinuousLinearMap.inr ℝ ℝ EState)

lemma hasFDerivAt_edgeAug (t : ℝ) (Y : EState) : HasFDerivAt (edgeAug t) (edgeD t Y) Y := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × EState => edgeAug p.1 p.2) (t, Y) :=
    (contDiff_edgeAug.differentiable one_ne_zero) _
  exact hd.hasFDerivAt.comp Y (hasFDerivAt_prodMk_right t Y)

lemma continuous_edgeD : Continuous fun p : ℝ × EState => edgeD p.1 p.2 := by
  unfold edgeD
  exact (contDiff_edgeAug.continuous_fderiv one_ne_zero).clm_comp continuous_const

lemma edgeD_apply (t : ℝ) (Y V : EState) : edgeD t Y V = edgeLin t Y V :=
  fderiv_inr_apply_eq ((contDiff_edgeAug.differentiable one_ne_zero) _)
    (hasDerivAt_edgeAug_line t Y V)

/-- The box containing the edge solutions with nearby coefficients. -/
noncomputable def eBox (T k₁ k₂ k₃ : ℝ) : Set EState :=
  Icc 0 (2 * T) ×ˢ Icc 0 2 ×ˢ (Icc (k₁ - 1) (k₁ + 1) ×ˢ Icc (k₂ - 1) (k₂ + 1) ×ˢ Icc (k₃ - 1) (k₃ + 1))

lemma convex_eBox (T k₁ k₂ k₃ : ℝ) : Convex ℝ (eBox T k₁ k₂ k₃) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    (convex_Icc _ _))))

lemma isCompact_eBox (T k₁ k₂ k₃ : ℝ) : IsCompact (eBox T k₁ k₂ k₃) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

/-- **Differentiability of the edge solution in its coefficients.** For a family of
coefficients `r ↦ (κ₁, κ₂, δ)(r)`, differentiable at `r₀`, in the regime of `edge_ivp` near
`r₀`, the solutions are differentiable in `r` at `r₀`, uniformly on `[0, T]`, and the
derivatives `(Y, Y')` solve the forced edge problem with forcing
`(-κ₁' + κ₂'t)y' - δ'y` and zero initial data. -/
theorem edge_param_deriv {T r₀ ρ₀ : ℝ} {κ₁ κ₂ δ : ℝ → ℝ} {κ₁' κ₂' δ' : ℝ}
    {y y₁ : ℝ → ℝ → ℝ} (hT : 0 ≤ T) (hρ₀ : 0 < ρ₀)
    (hcoef : ∀ r ∈ ball r₀ ρ₀, 0 ≤ κ₁ r ∧ 0 ≤ κ₂ r ∧ 0 ≤ δ r ∧
      κ₁ r * T + κ₂ r * T ^ 2 + δ r * T ^ 2 ≤ 1 / 4)
    (hsol : ∀ r ∈ ball r₀ ρ₀, ∀ t ∈ Icc 0 T, HasDerivAt (fun t => y t r) (y₁ t r) t ∧
      HasDerivAt (fun t => y₁ t r) (-(κ₁ r - κ₂ r * t) * y₁ t r - δ r * y t r) t)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y 0 r = 0) (hy10 : ∀ r ∈ ball r₀ ρ₀, y₁ 0 r = 1)
    (hκ₁ : HasDerivAt κ₁ κ₁' r₀) (hκ₂ : HasDerivAt κ₂ κ₂' r₀) (hδ : HasDerivAt δ δ' r₀) :
    ∃ Y Y₁ : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, HasDerivAt (fun r => y t r) (Y t) r₀ ∧
        HasDerivAt (fun r => y₁ t r) (Y₁ t) r₀) ∧
      (∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ t ∈ Icc 0 T,
        |y t r - y t r₀ - (r - r₀) * Y t| ≤ c * |r - r₀| ∧
        |y₁ t r - y₁ t r₀ - (r - r₀) * Y₁ t| ≤ c * |r - r₀|) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt Y (Y₁ t) t ∧
        HasDerivAt Y₁ (-(κ₁ r₀ - κ₂ r₀ * t) * Y₁ t - δ r₀ * Y t +
          ((-κ₁' + κ₂' * t) * y₁ t r₀ - δ' * y t r₀)) t) ∧
      Y 0 = 0 ∧ Y₁ 0 = 0 := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  -- shrink the ball so that the coefficients stay within `1` of their values at `r₀`
  have hc1 := hκ₁.continuousAt
  have hc2 := hκ₂.continuousAt
  have hc3 := hδ.continuousAt
  rw [Metric.continuousAt_iff] at hc1 hc2 hc3
  obtain ⟨d₁, hd₁, hd₁'⟩ := hc1 1 one_pos
  obtain ⟨d₂, hd₂, hd₂'⟩ := hc2 1 one_pos
  obtain ⟨d₃, hd₃, hd₃'⟩ := hc3 1 one_pos
  set ρ₁ := min ρ₀ (min d₁ (min d₂ d₃)) with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min hρ₀ (lt_min hd₁ (lt_min hd₂ hd₃))
  have hball : ∀ r ∈ ball r₀ ρ₁, r ∈ ball r₀ ρ₀ ∧ |κ₁ r - κ₁ r₀| < 1 ∧ |κ₂ r - κ₂ r₀| < 1 ∧
      |δ r - δ r₀| < 1 := by
    intro r hr
    rw [mem_ball] at hr
    refine ⟨mem_ball.mpr (lt_of_lt_of_le hr (min_le_left _ _)), ?_, ?_, ?_⟩
    · have := hd₁' (lt_of_lt_of_le hr ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [Real.dist_eq] at this
    · have := hd₂' (lt_of_lt_of_le hr ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
      rwa [Real.dist_eq] at this
    · have := hd₃' (lt_of_lt_of_le hr ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
      rwa [Real.dist_eq] at this
  set Yf : ℝ → ℝ → EState := fun t r => (y t r, y₁ t r, (κ₁ r, κ₂ r, δ r)) with hYf
  have hYd : ∀ r ∈ ball r₀ ρ₁, ∀ t ∈ Icc 0 T, HasDerivAt (fun t => Yf t r) (edgeAug t (Yf t r)) t := by
    intro r hr t ht
    obtain ⟨h1, h2⟩ := hsol r (hball r hr).1 t ht
    have hc : HasDerivAt (fun _ : ℝ => (κ₁ r, κ₂ r, δ r)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) t :=
      hasDerivAt_const _ _
    exact h1.prodMk (h2.prodMk hc)
  have hYS : ∀ r ∈ ball r₀ ρ₁, ∀ t ∈ Icc 0 T, Yf t r ∈ eBox T (κ₁ r₀) (κ₂ r₀) (δ r₀) := by
    intro r hr t ht
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hball r hr
    obtain ⟨c1, c2, c3, c4⟩ := hcoef r hb0
    have hiv := edge_ivp c1 c2 c3 hT (fun t ht => (hsol r hb0 t ht).1)
      (fun t ht => (hsol r hb0 t ht).2) (hy0 r hb0) (hy10 r hb0) c4 t ht
    obtain ⟨e1, e2, -⟩ := hiv
    have hsm : κ₁ r * t + κ₂ r * t ^ 2 + δ r * t ^ 2 ≤ 1 / 4 := by
      have h1 : κ₁ r * t ≤ κ₁ r * T := mul_le_mul_of_nonneg_left ht.2 c1
      have h2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      have h3 := mul_le_mul_of_nonneg_left h2 c2
      have h4 := mul_le_mul_of_nonneg_left h2 c3
      linarith
    have e1' := abs_le.mp e1
    have e2' := abs_le.mp e2
    have ht0 := ht.1
    have hy_lo : 0 ≤ y t r := by nlinarith
    have hy_hi : y t r ≤ 2 * T := by nlinarith [ht.2]
    rw [abs_lt] at hb1 hb2 hb3
    simp only [eBox, hYf, mem_prod, mem_Icc]
    refine ⟨⟨hy_lo, hy_hi⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hy0d : HasDerivAt (fun r => ((0 : ℝ), (1 : ℝ), (κ₁ r, κ₂ r, δ r)) : ℝ → EState)
      ((0 : ℝ), (0 : ℝ), (κ₁', κ₂', δ')) r₀ :=
    (hasDerivAt_const r₀ (0 : ℝ)).prodMk ((hasDerivAt_const r₀ (1 : ℝ)).prodMk
      (hκ₁.prodMk (hκ₂.prodMk hδ)))
  have hcont : ∀ r ∈ ball r₀ ρ₁, ContinuousOn (fun t => Yf t r) (Icc 0 T) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => Yf t r) (edgeAug t (Yf t r)) (Ici t) t :=
    fun r hr => ⟨fun t ht => (hYd r hr t ht).continuousAt.continuousWithinAt,
      fun t ht => (hYd r hr t (Ico_subset_Icc_self ht)).hasDerivWithinAt⟩
  have hinit : ∀ r ∈ ball r₀ ρ₁, Yf 0 r = ((0 : ℝ), (1 : ℝ), (κ₁ r, κ₂ r, δ r)) := by
    intro r hr
    simp only [hYf, hy0 r (hball r hr).1, hy10 r (hball r hr).1]
  obtain ⟨J, hJ0, hJ, hJd⟩ := ode_initial_deriv (G := edgeAug) (DG := edgeD)
    (S := eBox T (κ₁ r₀) (κ₂ r₀) (δ r₀)) (y := Yf) hT hρ₁0 (convex_eBox _ _ _ _)
    (isCompact_eBox _ _ _ _) hasFDerivAt_edgeAug continuous_edgeD hcont hYS hinit hy0d
  -- the uniform remainder
  have hr₀₁ : r₀ ∈ ball r₀ ρ₁ := mem_ball_self hρ₁0
  obtain ⟨L, hL⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_eBox T (κ₁ r₀) (κ₂ r₀) (δ r₀))).exists_bound_of_continuousOn
    (f := fun p : ℝ × EState => edgeD p.1 p.2) continuous_edgeD.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (0, Yf 0 r₀)
    ⟨left_mem_Icc.mpr hT, hYS r₀ hr₀₁ 0 (left_mem_Icc.mpr hT)⟩)
  have hunif := ode_initial_uniform (G := edgeAug) (DG := edgeD) (y := Yf) (J := J) hT hρ₁0 hL0
    (convex_eBox _ _ _ _) hasFDerivAt_edgeAug continuous_edgeD
    (fun t ht z hz => hL (t, z) ⟨ht, hz⟩) hcont hYS hinit hy0d
    (fun t ht => (hJ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hJ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hJ0
  -- the coefficient components of `J` are constant
  have hJeq : ∀ t ∈ Icc 0 T, HasDerivAt J (edgeLin t (Yf t r₀) (J t)) t := by
    intro t ht; rw [← edgeD_apply]; exact hJ t ht
  have hconst : ∀ t ∈ Icc 0 T, (J t).2.2 = (κ₁', κ₂', δ') := by
    intro t ht
    have hc : ∀ (pr : EState → ℝ) (hpr : ∀ w : EState, ∀ s, ∀ g : ℝ → EState,
        HasDerivAt g w s → HasDerivAt (fun x => pr (g x)) (pr w) s),
        (∀ s, pr (edgeLin s (Yf s r₀) (J s)) = 0) → pr (J t) = pr (J 0) := by
      intro pr hpr h0
      have hmv := abs_sub_le_of_hasDerivAt (φ := fun s => pr (J s))
        (φ' := fun s => pr (edgeLin s (Yf s r₀) (J s))) (M := 0) ht.1
        (fun s hs => hpr _ s J (hJeq s ⟨hs.1, hs.2.trans ht.2⟩))
        (fun s _ => by rw [h0]; simp)
      have h : pr (J t) - pr (J 0) = 0 := by simpa using hmv
      linarith
    have p1 := hc (fun w => w.2.2.1) (fun w s g hg => hasDerivAt_fst' (hasDerivAt_snd'
      (hasDerivAt_snd' hg))) (fun s => by simp [edgeLin])
    have p2 := hc (fun w => w.2.2.2.1) (fun w s g hg => hasDerivAt_fst' (hasDerivAt_snd'
      (hasDerivAt_snd' (hasDerivAt_snd' hg)))) (fun s => by simp [edgeLin])
    have p3 := hc (fun w => w.2.2.2.2) (fun w s g hg => hasDerivAt_snd' (hasDerivAt_snd'
      (hasDerivAt_snd' (hasDerivAt_snd' hg)))) (fun s => by simp [edgeLin])
    rw [hJ0] at p1 p2 p3
    exact Prod.ext p1 (Prod.ext p2 p3)
  refine ⟨fun t => (J t).1, fun t => (J t).2.1, fun t ht => ?_, fun c hc => ?_,
    fun t ht => ?_, by simp [hJ0], by simp [hJ0]⟩
  · have h := hJd t ht
    exact ⟨hasDerivAt_fst' h, hasDerivAt_fst' (hasDerivAt_snd' h)⟩
  · filter_upwards [hunif c hc] with r hr t ht
    have h := hr t ht
    have e : Yf t r - Yf t r₀ - (r - r₀) • J t = (y t r - y t r₀ - (r - r₀) * (J t).1,
        y₁ t r - y₁ t r₀ - (r - r₀) * (J t).2.1, (κ₁ r, κ₂ r, δ r) - (κ₁ r₀, κ₂ r₀, δ r₀) -
          (r - r₀) • (J t).2.2) := by
      simp only [hYf, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul]
      rfl
    rw [e] at h
    have h1 := (norm_fst_le _).trans h
    have h2 := (norm_fst_le _).trans ((norm_snd_le _).trans h)
    simp only [Real.norm_eq_abs] at h1 h2
    exact ⟨h1, h2⟩
  · have h := hJeq t ht
    have hJt : J t = ((J t).1, (J t).2.1, (κ₁', κ₂', δ')) := by
      rw [← hconst t ht]
    rw [hJt] at h
    simp only [edgeLin, hYf] at h
    refine ⟨hasDerivAt_fst' h, ?_⟩
    have h2 := hasDerivAt_fst' (hasDerivAt_snd' h)
    refine h2.congr_deriv ?_
    simp only
    ring

/-- **The derivative bounds of Step 5**: `|∂_ry'(t)| ≤ 3(|κ₁'|t + |κ₂'|t² + |δ'|t²)` and
`|∂_ry(t)| ≤ 3(|κ₁'|t² + |κ₂'|t³ + |δ'|t³)`. -/
theorem edge_deriv_bounds {κ₁ κ₂ δ κ₁' κ₂' δ' T : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hδ : 0 ≤ δ)
    (hT : 0 ≤ T) (hsmall : κ₁ * T + κ₂ * T ^ 2 + δ * T ^ 2 ≤ 1 / 4) {y y₁ Y Y₁ : ℝ → ℝ}
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (y₁ t) t)
    (hy₁ : ∀ t ∈ Icc 0 T, HasDerivAt y₁ (-(κ₁ - κ₂ * t) * y₁ t - δ * y t) t)
    (hy0 : y 0 = 0) (hy10 : y₁ 0 = 1)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (Y₁ t) t)
    (hY₁ : ∀ t ∈ Icc 0 T, HasDerivAt Y₁ (-(κ₁ - κ₂ * t) * Y₁ t - δ * Y t +
      ((-κ₁' + κ₂' * t) * y₁ t - δ' * y t)) t)
    (hY0 : Y 0 = 0) (hY10 : Y₁ 0 = 0) :
    ∀ t ∈ Icc 0 T, |Y₁ t| ≤ 3 * (|κ₁'| * t + |κ₂'| * t ^ 2 + |δ'| * t ^ 2) ∧
      |Y t| ≤ 3 * (|κ₁'| * t ^ 2 + |κ₂'| * t ^ 3 + |δ'| * t ^ 3) := by
  have hiv := edge_ivp hκ₁ hκ₂ hδ hT hy hy₁ hy0 hy10 hsmall
  intro t ht
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hsm : κ₁ * t + κ₂ * t ^ 2 + δ * t ^ 2 ≤ 1 / 4 := by
    have h1 : κ₁ * t ≤ κ₁ * T := mul_le_mul_of_nonneg_left ht.2 hκ₁
    have h2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    have h3 := mul_le_mul_of_nonneg_left h2 hκ₂
    have h4 := mul_le_mul_of_nonneg_left h2 hδ
    linarith
  have hF : ∀ s ∈ Icc 0 t, |(-κ₁' + κ₂' * s) * y₁ s - δ' * y s| ≤
      3 / 2 * (|κ₁'| + |κ₂'| * t + |δ'| * t) := by
    intro s hs
    obtain ⟨e1, e2, -⟩ := hiv s (hsub s hs)
    have hsmT : κ₁ * T + κ₂ * T ^ 2 + δ * T ^ 2 ≥ κ₁ * s + κ₂ * s ^ 2 + δ * s ^ 2 := by
      have h1 : κ₁ * s ≤ κ₁ * T := mul_le_mul_of_nonneg_left (hsub s hs).2 hκ₁
      have h2 : s ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hs.1 (hsub s hs).2 2
      have h3 := mul_le_mul_of_nonneg_left h2 hκ₂
      have h4 := mul_le_mul_of_nonneg_left h2 hδ
      linarith
    have hy1b : |y₁ s| ≤ 3 / 2 := by
      have := abs_le.mp e1; rw [abs_le]; constructor <;> linarith
    have hyb : |y s| ≤ 3 / 2 * t := by
      have := abs_le.mp e2
      have hs0 := hs.1
      have h5 : 2 * s * (κ₁ * s + κ₂ * s ^ 2 + δ * s ^ 2) ≤ 2 * s * (1 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [abs_le]; constructor <;> nlinarith [hs.2]
    have k1 : |(-κ₁' + κ₂' * s) * y₁ s| ≤ (|κ₁'| + |κ₂'| * t) * (3 / 2) := by
      rw [abs_mul]
      have h6 : |-κ₁' + κ₂' * s| ≤ |κ₁'| + |κ₂'| * t := by
        calc |-κ₁' + κ₂' * s| ≤ |-κ₁'| + |κ₂' * s| := abs_add_le _ _
          _ = |κ₁'| + |κ₂'| * s := by rw [abs_neg, abs_mul, abs_of_nonneg hs.1]
          _ ≤ |κ₁'| + |κ₂'| * t := by
              have := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg κ₂')
              linarith
      exact mul_le_mul h6 hy1b (abs_nonneg _) (add_nonneg (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (ht.1.trans (le_of_eq rfl) |>.trans le_rfl)))
    have k2 : |δ' * y s| ≤ |δ'| * (3 / 2 * t) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyb (abs_nonneg _)
    have k3 := abs_sub ((-κ₁' + κ₂' * s) * y₁ s) (δ' * y s)
    linarith
  obtain ⟨b1, b2⟩ := forced_edge_bound hκ₁ hκ₂ hδ ht.1 (fun s hs => hY s (hsub s hs))
    (fun s hs => hY₁ s (hsub s hs)) hY0 hY10 hsm hF
  constructor
  · have e : 2 * (3 / 2 * (|κ₁'| + |κ₂'| * t + |δ'| * t)) * t =
        3 * (|κ₁'| * t + |κ₂'| * t ^ 2 + |δ'| * t ^ 2) := by ring
    linarith
  · have e : 2 * (3 / 2 * (|κ₁'| + |κ₂'| * t + |δ'| * t)) * t ^ 2 =
        3 * (|κ₁'| * t ^ 2 + |κ₂'| * t ^ 3 + |δ'| * t ^ 3) := by ring
    linarith

/-- **Differentiation at a moving point.** If `y(t, r)` is differentiable in `r` at `r₀`
uniformly in `t ∈ [a, b]`, with a continuous derivative `Y`, and `t ↦ y(t, r₀)` is
differentiable at `h(r₀)`, then `r ↦ y(h(r), r)` has derivative `y'h' + Y(h(r₀))`. -/
theorem hasDerivAt_moving {y : ℝ → ℝ → ℝ} {Y h : ℝ → ℝ} {y' h' r₀ a b : ℝ}
    (hunif : ∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ t ∈ Icc a b,
      |y t r - y t r₀ - (r - r₀) * Y t| ≤ c * |r - r₀|)
    (hYc : ContinuousOn Y (Icc a b)) (hyd : HasDerivAt (fun t => y t r₀) y' (h r₀))
    (hh : HasDerivAt h h' r₀) (hmem : ∀ᶠ r in 𝓝 r₀, h r ∈ Icc a b) (hh0 : h r₀ ∈ Icc a b) :
    HasDerivAt (fun r => y (h r) r) (y' * h' + Y (h r₀)) r₀ := by
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have hc3 : 0 < c / 3 := by positivity
  -- the chain rule at fixed `r₀`
  have hC := (hasDerivAt_iff_isLittleO.mp (hyd.comp r₀ hh))
  rw [isLittleO_iff] at hC
  -- continuity of `Y ∘ h`
  have hYh : Tendsto (fun r => Y (h r)) (𝓝 r₀) (𝓝 (Y (h r₀))) := by
    have h1 : Tendsto h (𝓝 r₀) (𝓝[Icc a b] (h r₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hh.continuousAt.tendsto, hmem⟩
    exact (hYc (h r₀) hh0).tendsto.comp h1
  have hB : ∀ᶠ r in 𝓝 r₀, |Y (h r) - Y (h r₀)| ≤ c / 3 := by
    have := (Metric.tendsto_nhds.mp hYh) (c / 3) hc3
    filter_upwards [this] with r hr
    rw [Real.dist_eq] at hr; exact hr.le
  filter_upwards [hunif (c / 3) hc3, hC hc3, hB, hmem] with r hA hCr hBr hm
  have hAr := hA (h r) hm
  simp only [Function.comp_apply, Real.norm_eq_abs, smul_eq_mul] at hCr ⊢
  have e : y (h r) r - y (h r₀) r₀ - (r - r₀) * (y' * h' + Y (h r₀)) =
      (y (h r) r - y (h r) r₀ - (r - r₀) * Y (h r)) + (r - r₀) * (Y (h r) - Y (h r₀)) +
      (y (h r) r₀ - y (h r₀) r₀ - (r - r₀) * (y' * h')) := by ring
  rw [e]
  have k2 : |(r - r₀) * (Y (h r) - Y (h r₀))| ≤ c / 3 * |r - r₀| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hBr (abs_nonneg _)
  have k3 : |y (h r) r₀ - y (h r₀) r₀ - (r - r₀) * (y' * h')| ≤ c / 3 * |r - r₀| := by
    exact hCr
  have k4 := abs_add_le ((y (h r) r - y (h r) r₀ - (r - r₀) * Y (h r)) +
    (r - r₀) * (Y (h r) - Y (h r₀))) (y (h r) r₀ - y (h r₀) r₀ - (r - r₀) * (y' * h'))
  have k5 := abs_add_le (y (h r) r - y (h r) r₀ - (r - r₀) * Y (h r))
    ((r - r₀) * (Y (h r) - Y (h r₀)))
  linarith

set_option maxHeartbeats 1000000 in
/-- **Step 5, the derivatives of `e₁⁰ = log(y(h)/h)` and `e₂⁰ = hy'(h)/y(h) - 1`** along a family
in which the coefficients and the matching point `h` move: with
`S = |κ₁'|h + |κ₂'|h² + |δ'|h²` and `K = κ₁ + κ₂h + δh`, `|∂e₁⁰| ≤ 6S + 4|h'|K` and
`|∂e₂⁰| ≤ 36S + 21|h'|K`. With the paper's inputs `|∂κ₁| ≤ Ca/P`, `|∂κ₂| ≤ Ca/P²`,
`|∂δ_μ| ≤ Cδ_μ`, `|h'| ≤ 1` and `h ≍ Z`, both are `O(aZ/P)`. -/
theorem edge_errors_deriv {T r₀ ρ₀ : ℝ} {κ₁ κ₂ δ h : ℝ → ℝ} {κ₁' κ₂' δ' h' : ℝ}
    {y y₁ : ℝ → ℝ → ℝ} (hT : 0 ≤ T) (hρ₀ : 0 < ρ₀)
    (hcoef : ∀ r ∈ ball r₀ ρ₀, 0 ≤ κ₁ r ∧ 0 ≤ κ₂ r ∧ 0 ≤ δ r ∧
      κ₁ r * T + κ₂ r * T ^ 2 + δ r * T ^ 2 ≤ 1 / 4)
    (hsol : ∀ r ∈ ball r₀ ρ₀, ∀ t ∈ Icc 0 T, HasDerivAt (fun t => y t r) (y₁ t r) t ∧
      HasDerivAt (fun t => y₁ t r) (-(κ₁ r - κ₂ r * t) * y₁ t r - δ r * y t r) t)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y 0 r = 0) (hy10 : ∀ r ∈ ball r₀ ρ₀, y₁ 0 r = 1)
    (hκ₁ : HasDerivAt κ₁ κ₁' r₀) (hκ₂ : HasDerivAt κ₂ κ₂' r₀) (hδ : HasDerivAt δ δ' r₀)
    (hh : HasDerivAt h h' r₀) (hhT : ∀ r ∈ ball r₀ ρ₀, h r ∈ Ioc 0 T) :
    ∃ D₁ D₂ : ℝ, HasDerivAt (fun r => log (y (h r) r / h r)) D₁ r₀ ∧
      |D₁| ≤ 6 * (|κ₁'| * h r₀ + |κ₂'| * h r₀ ^ 2 + |δ'| * h r₀ ^ 2) +
        4 * |h'| * (κ₁ r₀ + κ₂ r₀ * h r₀ + δ r₀ * h r₀) ∧
      HasDerivAt (fun r => h r * y₁ (h r) r / y (h r) r - 1) D₂ r₀ ∧
      |D₂| ≤ 36 * (|κ₁'| * h r₀ + |κ₂'| * h r₀ ^ 2 + |δ'| * h r₀ ^ 2) +
        21 * |h'| * (κ₁ r₀ + κ₂ r₀ * h r₀ + δ r₀ * h r₀) := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  obtain ⟨Y, Y₁, hYd, hunif, hvar, hY0, hY10⟩ :=
    edge_param_deriv hT hρ₀ hcoef hsol hy0 hy10 hκ₁ hκ₂ hδ
  obtain ⟨c1, c2, c3, c4⟩ := hcoef r₀ hr₀
  have hh0 := hhT r₀ hr₀
  set h₀ := h r₀ with hh₀
  have hh0I : h₀ ∈ Icc 0 T := ⟨hh0.1.le, hh0.2⟩
  have hmem : ∀ᶠ r in 𝓝 r₀, h r ∈ Icc 0 T := by
    filter_upwards [ball_mem_nhds r₀ hρ₀] with r hr
    exact ⟨(hhT r hr).1.le, (hhT r hr).2⟩
  have hiv := edge_ivp c1 c2 c3 hT (fun t ht => (hsol r₀ hr₀ t ht).1)
    (fun t ht => (hsol r₀ hr₀ t ht).2) (hy0 r₀ hr₀) (hy10 r₀ hr₀) c4
  have hdb := edge_deriv_bounds c1 c2 c3 hT c4 (fun t ht => (hsol r₀ hr₀ t ht).1)
    (fun t ht => (hsol r₀ hr₀ t ht).2) (hy0 r₀ hr₀) (hy10 r₀ hr₀)
    (fun t ht => (hvar t ht).1) (fun t ht => (hvar t ht).2) hY0 hY10
  -- moving derivatives
  have hYc : ContinuousOn Y (Icc 0 T) := fun t ht => (hvar t ht).1.continuousAt.continuousWithinAt
  have hY₁c : ContinuousOn Y₁ (Icc 0 T) := fun t ht =>
    (hvar t ht).2.continuousAt.continuousWithinAt
  have hmy := hasDerivAt_moving (y := y) (Y := Y) (h := h) (a := 0) (b := T)
    (fun c hc => by filter_upwards [hunif c hc] with r hr t ht; exact (hr t ht).1) hYc
    (hsol r₀ hr₀ h₀ hh0I).1 hh hmem hh0I
  have hmy₁ := hasDerivAt_moving (y := y₁) (Y := Y₁) (h := h) (a := 0) (b := T)
    (fun c hc => by filter_upwards [hunif c hc] with r hr t ht; exact (hr t ht).2) hY₁c
    (hsol r₀ hr₀ h₀ hh0I).2 hh hmem hh0I
  -- the bounds at `h₀`
  obtain ⟨e1, e2, e3⟩ := hiv h₀ hh0I
  obtain ⟨b1, b2⟩ := hdb h₀ hh0I
  set y0 := y h₀ r₀ with hy0'
  set y10 := y₁ h₀ r₀ with hy10'
  set S := |κ₁'| * h₀ + |κ₂'| * h₀ ^ 2 + |δ'| * h₀ ^ 2 with hS
  set K := κ₁ r₀ + κ₂ r₀ * h₀ + δ r₀ * h₀ with hK
  have hh0p : 0 < h₀ := hh0.1
  have hS0 : 0 ≤ S := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hεh : κ₁ r₀ * h₀ + κ₂ r₀ * h₀ ^ 2 + δ r₀ * h₀ ^ 2 = h₀ * K := by rw [hK]; ring
  have hsmh : h₀ * K ≤ 1 / 4 := by
    rw [← hεh]
    have h1 : κ₁ r₀ * h₀ ≤ κ₁ r₀ * T := mul_le_mul_of_nonneg_left hh0.2 c1
    have h2 : h₀ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hh0p.le hh0.2 2
    have h3 := mul_le_mul_of_nonneg_left h2 c2
    have h4 := mul_le_mul_of_nonneg_left h2 c3
    linarith
  rw [hεh] at e1 e2
  have e3' : |h₀ * y10 - y0| ≤ 2 * h₀ ^ 2 * K := by
    have : 2 * (κ₁ r₀ * h₀ ^ 2 + κ₂ r₀ * h₀ ^ 3 + δ r₀ * h₀ ^ 3) = 2 * h₀ ^ 2 * K := by
      rw [hK]; ring
    linarith
  have e1' := abs_le.mp e1
  have e2' := abs_le.mp e2
  have hy0lo : h₀ / 2 ≤ y0 := by nlinarith
  have hy0hi : y0 ≤ 3 / 2 * h₀ := by nlinarith
  have hy0p : 0 < y0 := by linarith
  have hy10b : |y10| ≤ 3 / 2 := by rw [abs_le]; constructor <;> nlinarith
  have hY₁b : |Y₁ h₀| ≤ 3 * S := b1
  have hYb : |Y h₀| ≤ 3 * h₀ * S := by
    have : 3 * (|κ₁'| * h₀ ^ 2 + |κ₂'| * h₀ ^ 3 + |δ'| * h₀ ^ 3) = 3 * h₀ * S := by rw [hS]; ring
    linarith
  set y10' := -(κ₁ r₀ - κ₂ r₀ * h₀) * y10 - δ r₀ * y0 with hy10''
  have hy10'b : |y10'| ≤ 3 / 2 * K := by
    have k1 : |κ₁ r₀ - κ₂ r₀ * h₀| ≤ κ₁ r₀ + κ₂ r₀ * h₀ := by
      rw [abs_le]; constructor <;> nlinarith
    have k2 : |-(κ₁ r₀ - κ₂ r₀ * h₀) * y10| ≤ (κ₁ r₀ + κ₂ r₀ * h₀) * (3 / 2) := by
      rw [abs_mul, abs_neg]; exact mul_le_mul k1 hy10b (abs_nonneg _) (by positivity)
    have k3 : |δ r₀ * y0| ≤ δ r₀ * (3 / 2 * h₀) := by
      rw [abs_mul, abs_of_nonneg c3, abs_of_pos hy0p]
      exact mul_le_mul_of_nonneg_left hy0hi c3
    have k4 := abs_sub (-(κ₁ r₀ - κ₂ r₀ * h₀) * y10) (δ r₀ * y0)
    rw [hK]; nlinarith
  -- `e₁⁰`
  have hq := hmy.div hh hh0p.ne'
  have hlog := hq.log (div_pos hy0p hh0p).ne'
  refine ⟨_, _, hlog, ?_, (((hh.mul hmy₁).div hmy hy0p.ne').sub_const 1), ?_⟩
  · simp only [Pi.div_apply, ← hh₀, ← hy0']
    have e : ((y10 * h' + Y h₀) * h₀ - y0 * h') / h₀ ^ 2 / (y0 / h₀) =
        (Y h₀ * h₀ + h' * (h₀ * y10 - y0)) / (h₀ * y0) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos hh0p hy0p), div_le_iff₀ (mul_pos hh0p hy0p)]
    have k1 := abs_add_le (Y h₀ * h₀) (h' * (h₀ * y10 - y0))
    have k2 : |Y h₀ * h₀| ≤ 3 * h₀ * S * h₀ := by
      rw [abs_mul, abs_of_pos hh0p]; exact mul_le_mul_of_nonneg_right hYb hh0p.le
    have k3 : |h' * (h₀ * y10 - y0)| ≤ |h'| * (2 * h₀ ^ 2 * K) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left e3' (abs_nonneg _)
    have k4 : (6 * S + 4 * |h'| * K) * (h₀ * (h₀ / 2)) ≤
        (6 * S + 4 * |h'| * K) * (h₀ * y0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy0lo hh0p.le) (by positivity)
    have e2 : (6 * S + 4 * |h'| * K) * (h₀ * (h₀ / 2)) =
        3 * h₀ * S * h₀ + |h'| * (2 * h₀ ^ 2 * K) := by ring
    linarith
  · simp only [Pi.mul_apply, ← hh₀, ← hy0', ← hy10']
    have e : ((h' * y10 + h₀ * (y10' * h' + Y₁ h₀)) * y0 - h₀ * y10 * (y10 * h' + Y h₀)) / y0 ^ 2 =
        (h' * (y10 * (y0 - h₀ * y10) + h₀ * y10' * y0) + h₀ * Y₁ h₀ * y0 -
          h₀ * y10 * Y h₀) / y0 ^ 2 := by ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < y0 ^ 2), div_le_iff₀ (by positivity)]
    have k1 : |h' * (y10 * (y0 - h₀ * y10) + h₀ * y10' * y0)| ≤
        |h'| * (3 / 2 * (2 * h₀ ^ 2 * K) + h₀ * (3 / 2 * K) * (3 / 2 * h₀)) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have k5 : |y10 * (y0 - h₀ * y10)| ≤ 3 / 2 * (2 * h₀ ^ 2 * K) := by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul hy10b e3' (abs_nonneg _) (by norm_num)
      have k6 : |h₀ * y10' * y0| ≤ h₀ * (3 / 2 * K) * (3 / 2 * h₀) := by
        rw [abs_mul, abs_mul, abs_of_pos hh0p, abs_of_pos hy0p]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hy10'b hh0p.le) hy0hi hy0p.le
          (by positivity)
      exact (abs_add_le _ _).trans (add_le_add k5 k6)
    have k2 : |h₀ * Y₁ h₀ * y0| ≤ h₀ * (3 * S) * (3 / 2 * h₀) := by
      rw [abs_mul, abs_mul, abs_of_pos hh0p, abs_of_pos hy0p]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hY₁b hh0p.le) hy0hi hy0p.le (by positivity)
    have k3 : |h₀ * y10 * Y h₀| ≤ h₀ * (3 / 2) * (3 * h₀ * S) := by
      rw [abs_mul, abs_mul, abs_of_pos hh0p]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hy10b hh0p.le) hYb (abs_nonneg _)
        (by positivity)
    have k4 := abs_sub (h' * (y10 * (y0 - h₀ * y10) + h₀ * y10' * y0) + h₀ * Y₁ h₀ * y0)
      (h₀ * y10 * Y h₀)
    have k5 := abs_add_le (h' * (y10 * (y0 - h₀ * y10) + h₀ * y10' * y0)) (h₀ * Y₁ h₀ * y0)
    have k6 : (36 * S + 21 * |h'| * K) * (h₀ / 2) ^ 2 ≤ (36 * S + 21 * |h'| * K) * y0 ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hy0lo 2
    have e2 : (36 * S + 21 * |h'| * K) * (h₀ / 2) ^ 2 = 9 * h₀ ^ 2 * S + 21 / 4 * |h'| * h₀ ^ 2 * K := by
      ring
    nlinarith

/-! ### The edge error `e₃⁰ = W'(ℓ)/P - 1`

"Use the exact formula `W'(ξ) = 2aξJ(aξ²)`, where `J(c) = ∫₀¹ e^{c(1-t²)/2} dt`. The logarithmic
derivative `J'/J` is a mean of a number in `[0, 1/2]`, and its derivative is the corresponding
variance, bounded by `1/4`." -/

/-- `J_k(c) = ∫₀¹ ((1 - t²)/2)^k e^{c(1-t²)/2} dt`; `J = J₀`, `J' = J₁`, `J'' = J₂`. -/
noncomputable def jPow (k : ℕ) (c : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((1 - t ^ 2) / 2) ^ k * exp (c * ((1 - t ^ 2) / 2))

lemma hasDerivAt_jPow (k : ℕ) (c : ℝ) : HasDerivAt (jPow k) (jPow (k + 1) c) c := by
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ∀ x ∈ ball c 1,
      ‖((1 - t ^ 2) / 2) ^ (k + 1) * exp (x * ((1 - t ^ 2) / 2))‖ ≤ exp (|c| + 1) := by
    intro t ht x hx
    rw [uIoc_of_le zero_le_one] at ht
    have h0 : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith [ht.1, ht.2]
    have h1 : (1 - t ^ 2) / 2 ≤ 1 := by nlinarith [ht.1]
    have hp : ((1 - t ^ 2) / 2) ^ (k + 1) ≤ 1 := pow_le_one₀ h0 h1
    have hx' : |x| ≤ |c| + 1 := by
      rw [mem_ball, Real.dist_eq] at hx
      have := abs_sub_abs_le_abs_sub x c
      linarith
    have he : exp (x * ((1 - t ^ 2) / 2)) ≤ exp (|c| + 1) := by
      apply exp_le_exp.mpr
      have : x * ((1 - t ^ 2) / 2) ≤ |x| * 1 := by
        calc x * ((1 - t ^ 2) / 2) ≤ |x| * ((1 - t ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right (le_abs_self x) h0
          _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _), abs_of_pos (exp_pos _)]
    calc ((1 - t ^ 2) / 2) ^ (k + 1) * exp (x * ((1 - t ^ 2) / 2)) ≤
        1 * exp (|c| + 1) := mul_le_mul hp he (exp_pos _).le zero_le_one
      _ = exp (|c| + 1) := one_mul _
  have hdiff : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ∀ x ∈ ball c 1,
      HasDerivAt (fun x => ((1 - t ^ 2) / 2) ^ k * exp (x * ((1 - t ^ 2) / 2)))
        (((1 - t ^ 2) / 2) ^ (k + 1) * exp (x * ((1 - t ^ 2) / 2))) x := by
    intro t _ x _
    have h := (((hasDerivAt_id x).mul_const ((1 - t ^ 2) / 2)).exp).const_mul
      (((1 - t ^ 2) / 2) ^ k)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hcont : ∀ x : ℝ, Continuous fun t : ℝ => ((1 - t ^ 2) / 2) ^ k * exp (x * ((1 - t ^ 2) / 2)) :=
    fun x => by fun_prop
  have hcont' : Continuous fun t : ℝ => ((1 - t ^ 2) / 2) ^ (k + 1) * exp (c * ((1 - t ^ 2) / 2)) := by
    fun_prop
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (F := fun x t => ((1 - t ^ 2) / 2) ^ k * exp (x * ((1 - t ^ 2) / 2)))
    (F' := fun x t => ((1 - t ^ 2) / 2) ^ (k + 1) * exp (x * ((1 - t ^ 2) / 2)))
    (x₀ := c) (bound := fun _ => exp (|c| + 1)) (ball_mem_nhds c one_pos)
    (Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont c).intervalIntegrable _ _) hcont'.aestronglyMeasurable
    (Eventually.of_forall fun t ht x hx => hbd t ht x hx)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht x hx => hdiff t ht x hx)
  exact this.2

lemma jPow_pos (k : ℕ) (c : ℝ) : 0 < jPow k c := by
  unfold jPow
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (by fun_prop : Continuous fun t : ℝ => ((1 - t ^ 2) / 2) ^ k *
      exp (c * ((1 - t ^ 2) / 2))).intervalIntegrable _ _
  · intro t ht
    have h0 : 0 < (1 - t ^ 2) / 2 := by nlinarith [ht.1, ht.2]
    positivity
  · norm_num

lemma jPow_succ_le (k : ℕ) (c : ℝ) : jPow (k + 1) c ≤ jPow k c / 2 := by
  unfold jPow
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (by fun_prop : Continuous fun t : ℝ => ((1 - t ^ 2) / 2) ^ (k + 1) *
      exp (c * ((1 - t ^ 2) / 2))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ => ((1 - t ^ 2) / 2) ^ k *
      exp (c * ((1 - t ^ 2) / 2)) / 2).intervalIntegrable _ _
  · intro t ht
    have h0 : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith [ht.1, ht.2]
    have h1 : (1 - t ^ 2) / 2 ≤ 1 / 2 := by nlinarith [ht.1]
    have he := (exp_pos (c * ((1 - t ^ 2) / 2))).le
    have hp := pow_nonneg h0 k
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp he)
    nlinarith

lemma jPow_nonneg (k : ℕ) (c : ℝ) : 0 ≤ jPow k c := (jPow_pos k c).le

/-- `0 ≤ J'/J ≤ 1/2`. -/
lemma jRatio_bounds (c : ℝ) : 0 ≤ jPow 1 c / jPow 0 c ∧ jPow 1 c / jPow 0 c ≤ 1 / 2 := by
  have h0 := jPow_pos 0 c
  refine ⟨div_nonneg (jPow_nonneg 1 c) h0.le, ?_⟩
  rw [div_le_iff₀ h0]
  have := jPow_succ_le 0 c
  linarith

/-- `(J'/J)' = J''/J - (J'/J)²`, and it lies in `[-1/4, 1/4]`. -/
lemma hasDerivAt_jRatio (c : ℝ) :
    HasDerivAt (fun c => jPow 1 c / jPow 0 c)
      (jPow 2 c / jPow 0 c - (jPow 1 c / jPow 0 c) ^ 2) c ∧
      |jPow 2 c / jPow 0 c - (jPow 1 c / jPow 0 c) ^ 2| ≤ 1 / 4 := by
  have h0 := jPow_pos 0 c
  refine ⟨((hasDerivAt_jPow 1 c).div (hasDerivAt_jPow 0 c) h0.ne').congr_deriv ?_, ?_⟩
  · field_simp
  · have h1 := jRatio_bounds c
    have h2 : 0 ≤ jPow 2 c / jPow 0 c := div_nonneg (jPow_nonneg 2 c) h0.le
    have h3 : jPow 2 c / jPow 0 c ≤ 1 / 4 := by
      rw [div_le_iff₀ h0]
      have := jPow_succ_le 1 c
      have := jPow_succ_le 0 c
      linarith
    have h4 : (jPow 1 c / jPow 0 c) ^ 2 ≤ 1 / 4 := by nlinarith [h1.1, h1.2]
    have h5 : 0 ≤ (jPow 1 c / jPow 0 c) ^ 2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith

/-- `J'/J` is `1/4`-Lipschitz. -/
lemma jRatio_lip {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    |jPow 1 c₂ / jPow 0 c₂ - jPow 1 c₁ / jPow 0 c₁| ≤ 1 / 4 * (c₂ - c₁) :=
  abs_sub_le_of_hasDerivAt (φ := fun c => jPow 1 c / jPow 0 c)
    (φ' := fun c => jPow 2 c / jPow 0 c - (jPow 1 c / jPow 0 c) ^ 2) (M := 1 / 4) h
    (fun c _ => (hasDerivAt_jRatio c).1) (fun c _ => (hasDerivAt_jRatio c).2)

/-- `log J` is `1/2`-Lipschitz. -/
lemma logJ_lip {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    |log (jPow 0 c₂) - log (jPow 0 c₁)| ≤ 1 / 2 * (c₂ - c₁) :=
  abs_sub_le_of_hasDerivAt (φ := fun c => log (jPow 0 c))
    (φ' := fun c => jPow 1 c / jPow 0 c) (M := 1 / 2) h
    (fun c _ => (hasDerivAt_jPow 0 c).log (jPow_pos 0 c).ne')
    (fun c _ => by rw [abs_of_nonneg (jRatio_bounds c).1]; exact (jRatio_bounds c).2)

/-- **`W'(ξ) = 2aξJ(aξ²)`.** -/
lemma Wd_eq_jPow (a ξ : ℝ) : Wd a ξ = 2 * a * ξ * jPow 0 (a * ξ ^ 2) := by
  rcases eq_or_ne ξ 0 with h | h
  · simp [Wd, h]
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => exp (-(a * t ^ 2) / 2)) h
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  -- `∫₀¹ e^{-a(ξs)²/2} ds = ξ⁻¹ ∫₀^ξ e^{-at²/2}`
  have key : ∫ t in (0 : ℝ)..ξ, exp (-(a * t ^ 2) / 2) =
      ξ * ∫ s in (0 : ℝ)..1, exp (-(a * (ξ * s) ^ 2) / 2) := by
    rw [hsub]; field_simp
  unfold Wd jPow
  rw [key]
  simp only [pow_zero, one_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [show a * ξ ^ 2 * ((1 - s ^ 2) / 2) = a * ξ ^ 2 / 2 + -(a * (ξ * s) ^ 2) / 2 by ring,
    exp_add]
  ring

/-- `P_*(a) = 2aJ(a)`. -/
lemma Pstar_eq_jPow (a : ℝ) : Pstar a = 2 * a * jPow 0 a := by
  have h := Wd_eq_jPow a 1
  simp only [one_pow, mul_one] at h
  rw [← h]
  simp [Pstar, Wd]

/-- The arithmetic of the `e₃⁰` derivative bound. -/
lemma e3_bound_aux {l a ℓ' R₀ R₁ : ℝ} (hl1 : 1 / 2 ≤ l) (hl2 : l ≤ 1) (ha : 0 < a)
    (q1 : 0 ≤ R₁) (q2 : R₁ ≤ 1 / 2) (q3 : 0 ≤ R₀) (q4 : R₀ ≤ 1 / 2)
    (hmv : |R₁ - R₀| ≤ 1 / 4 * (a * (1 - l ^ 2))) :
    |ℓ' / l + (R₁ - R₀) * l ^ 2 + R₀ * (l ^ 2 - 1) + R₁ * (a * (2 * l * ℓ'))| ≤
      2 * |ℓ'| + a * |ℓ'| + (a / 4 + 1 / 2) * (1 - l ^ 2) := by
  have hl0 : 0 < l := by linarith
  have k1 : |ℓ' / l| ≤ 2 * |ℓ'| := by
    rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    have := mul_le_mul_of_nonneg_left hl1 (abs_nonneg ℓ')
    linarith
  have hl2' : l ^ 2 ≤ 1 := pow_le_one₀ hl0.le hl2
  have hl20 : 0 ≤ 1 - l ^ 2 := sub_nonneg.mpr hl2'
  have k2 : |(R₁ - R₀) * l ^ 2| ≤ 1 / 4 * (a * (1 - l ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg l)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hl2').trans hmv
  have k3 : |R₀ * (l ^ 2 - 1)| ≤ 1 / 2 * (1 - l ^ 2) := by
    have e1 : |l ^ 2 - 1| = 1 - l ^ 2 := by
      rw [abs_sub_comm]; exact abs_of_nonneg hl20
    rw [abs_mul, abs_of_nonneg q3, e1]
    exact mul_le_mul_of_nonneg_right q4 hl20
  have k4 : |R₁ * (a * (2 * l * ℓ'))| ≤ a * |ℓ'| := by
    rw [abs_mul, abs_of_nonneg q1, abs_mul, abs_of_pos ha, abs_mul, abs_mul, abs_two,
      abs_of_pos hl0]
    have h1 : 2 * l * |ℓ'| ≤ 2 * |ℓ'| := by
      have := mul_le_mul_of_nonneg_right hl2 (abs_nonneg ℓ'); linarith
    have h2 : a * (2 * l * |ℓ'|) ≤ a * (2 * |ℓ'|) := mul_le_mul_of_nonneg_left h1 ha.le
    have h0 : 0 ≤ a * (2 * l * |ℓ'|) := by positivity
    have h3 := mul_le_mul_of_nonneg_right q2 h0
    linarith
  have k5 := abs_add_le (ℓ' / l + (R₁ - R₀) * l ^ 2 + R₀ * (l ^ 2 - 1)) (R₁ * (a * (2 * l * ℓ')))
  have k6 := abs_add_le (ℓ' / l + (R₁ - R₀) * l ^ 2) (R₀ * (l ^ 2 - 1))
  have k7 := abs_add_le (ℓ' / l) ((R₁ - R₀) * l ^ 2)
  have e8 : (a / 4 + 1 / 2) * (1 - l ^ 2) = 1 / 4 * (a * (1 - l ^ 2)) + 1 / 2 * (1 - l ^ 2) := by
    ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **The edge error `e₃⁰` and its derivative.** For `ℓ = ℓ(a)` differentiable, with
`1/2 ≤ ℓ ≤ 1` and `a > 0`: `log(W'(ℓ)/P) = log ℓ + log J(aℓ²) - log J(a)` satisfies
`|log(W'(ℓ)/P)| ≤ |log ℓ| + (a/2)(1 - ℓ²)`, and its `a`-derivative is bounded by
`2|ℓ'| + a|ℓ'| + (a/4 + 1/2)(1 - ℓ²)`. -/
theorem e3_log_deriv {ℓ : ℝ → ℝ} {a₀ ℓ' : ℝ} (ha₀ : 0 < a₀) (hℓ : HasDerivAt ℓ ℓ' a₀)
    (hℓ1 : 1 / 2 ≤ ℓ a₀) (hℓ2 : ℓ a₀ ≤ 1) :
    ∃ D : ℝ, HasDerivAt (fun a => log (Wd a (ℓ a) / Pstar a)) D a₀ ∧
      |D| ≤ 2 * |ℓ'| + a₀ * |ℓ'| + (a₀ / 4 + 1 / 2) * (1 - ℓ a₀ ^ 2) ∧
      |log (Wd a₀ (ℓ a₀) / Pstar a₀)| ≤ |log (ℓ a₀)| + a₀ / 2 * (1 - ℓ a₀ ^ 2) := by
  obtain ⟨l₀, hl₀⟩ : ∃ x, x = ℓ a₀ := ⟨_, rfl⟩
  rw [← hl₀] at hℓ1 hℓ2 ⊢
  have hl0 : 0 < l₀ := by linarith
  -- the closed form near `a₀`
  have hform : ∀ᶠ a in 𝓝 a₀, log (Wd a (ℓ a) / Pstar a) =
      log (ℓ a) + log (jPow 0 (a * ℓ a ^ 2)) - log (jPow 0 a) := by
    have hpos : ∀ᶠ a in 𝓝 a₀, 0 < a ∧ 0 < ℓ a := by
      have h1 : ∀ᶠ a in 𝓝 a₀, 0 < a := lt_mem_nhds ha₀
      have h2 : ∀ᶠ a in 𝓝 a₀, 0 < ℓ a :=
        hℓ.continuousAt.eventually (lt_mem_nhds (by rw [← hl₀]; exact hl0))
      filter_upwards [h1, h2] with a h1 h2 using ⟨h1, h2⟩
    filter_upwards [hpos] with a ⟨ha, hla⟩
    rw [Wd_eq_jPow, Pstar_eq_jPow]
    have hJ1 := jPow_pos 0 (a * ℓ a ^ 2)
    have hJ2 := jPow_pos 0 a
    rw [show 2 * a * ℓ a * jPow 0 (a * ℓ a ^ 2) / (2 * a * jPow 0 a) =
      ℓ a * (jPow 0 (a * ℓ a ^ 2) / jPow 0 a) by field_simp]
    rw [log_mul hla.ne' (div_pos hJ1 hJ2).ne', log_div hJ1.ne' hJ2.ne']
    ring
  -- the derivative of the closed form
  have hu : HasDerivAt (fun a => a * ℓ a ^ 2) (l₀ ^ 2 + a₀ * (2 * l₀ * ℓ')) a₀ := by
    have := (hasDerivAt_id' a₀).mul (hℓ.pow 2)
    refine this.congr_deriv ?_
    rw [hl₀]; norm_num
  have hJ1 := jPow_pos 0 (a₀ * l₀ ^ 2)
  have hJ2 := jPow_pos 0 a₀
  have hd1'' := (hasDerivAt_jPow 0 (a₀ * ℓ a₀ ^ 2)).comp a₀ hu
  rw [← hl₀] at hd1''
  have hd1' : HasDerivAt (fun a => jPow 0 (a * ℓ a ^ 2))
      (jPow 1 (a₀ * l₀ ^ 2) * (l₀ ^ 2 + a₀ * (2 * l₀ * ℓ'))) a₀ := hd1''
  have hd1 := hd1'.log (by rw [← hl₀]; exact hJ1.ne')
  have hd2 := (hasDerivAt_jPow 0 a₀).log hJ2.ne'
  have hd0 : HasDerivAt (fun a => log (ℓ a)) (ℓ' / l₀) a₀ := by
    have := hℓ.log (by rw [← hl₀]; exact hl0.ne')
    rwa [← hl₀] at this
  set R₁ := jPow 1 (a₀ * l₀ ^ 2) / jPow 0 (a₀ * l₀ ^ 2) with hR₁
  set R₀ := jPow 1 a₀ / jPow 0 a₀ with hR₀
  have hd : HasDerivAt (fun a => log (ℓ a) + log (jPow 0 (a * ℓ a ^ 2)) - log (jPow 0 a))
      (ℓ' / l₀ + (R₁ - R₀) * l₀ ^ 2 + R₀ * (l₀ ^ 2 - 1) + R₁ * (a₀ * (2 * l₀ * ℓ'))) a₀ := by
    refine ((hd0.add hd1).sub hd2).congr_deriv ?_
    rw [hR₁, hR₀]
    simp only [← hl₀]
    field_simp
    ring
  refine ⟨_, hd.congr_of_eventuallyEq hform, ?_, ?_⟩
  · -- the bound on the derivative
    obtain ⟨q1, q2⟩ := jRatio_bounds (a₀ * l₀ ^ 2)
    obtain ⟨q3, q4⟩ := jRatio_bounds a₀
    have hmv : |R₁ - R₀| ≤ 1 / 4 * (a₀ * (1 - l₀ ^ 2)) := by
      have hle : a₀ * l₀ ^ 2 ≤ a₀ := by
        have : l₀ ^ 2 ≤ 1 := pow_le_one₀ hl0.le hℓ2
        have := mul_le_mul_of_nonneg_left this ha₀.le
        linarith only [this]
      have h := jRatio_lip hle
      rw [← hR₁, ← hR₀, abs_sub_comm] at h
      have e : a₀ - a₀ * l₀ ^ 2 = a₀ * (1 - l₀ ^ 2) := by ring
      rw [e] at h; exact h
    exact e3_bound_aux hℓ1 hℓ2 ha₀ q1 q2 q3 q4 hmv
  · -- the bound on the value
    have hv := hform.self_of_nhds
    rw [← hl₀] at hv
    rw [hv]
    have hle : a₀ * l₀ ^ 2 ≤ a₀ := by
      have : l₀ ^ 2 ≤ 1 := pow_le_one₀ hl0.le hℓ2
      have := mul_le_mul_of_nonneg_left this ha₀.le
      linarith only [this]
    have h := logJ_lip hle
    have e : a₀ - a₀ * l₀ ^ 2 = a₀ * (1 - l₀ ^ 2) := by ring
    rw [e] at h
    have k := abs_add_le (log l₀) (log (jPow 0 (a₀ * l₀ ^ 2)) - log (jPow 0 a₀))
    have e2 : log l₀ + log (jPow 0 (a₀ * l₀ ^ 2)) - log (jPow 0 a₀) =
        log l₀ + (log (jPow 0 (a₀ * l₀ ^ 2)) - log (jPow 0 a₀)) := by ring
    rw [e2]
    have e3 : 1 / 2 * (a₀ * (1 - l₀ ^ 2)) = a₀ / 2 * (1 - l₀ ^ 2) := by ring
    have h' : |log (jPow 0 (a₀ * l₀ ^ 2)) - log (jPow 0 a₀)| ≤ a₀ / 2 * (1 - l₀ ^ 2) := by
      rw [abs_sub_comm]; linarith only [h, e3]
    exact k.trans (add_le_add le_rfl h')

lemma hasDerivAt_Pstar_jPow (a : ℝ) :
    HasDerivAt Pstar (2 * jPow 0 a + 2 * a * jPow 1 a) a := by
  have e : Pstar = fun a => 2 * a * jPow 0 a := funext Pstar_eq_jPow
  rw [e]
  have := ((hasDerivAt_id' a).const_mul 2).mul (hasDerivAt_jPow 0 a)
  refine this.congr_deriv ?_
  ring

/-- **`e₃⁰` in the cold regime.** With `ℓ = 1 - m/P_*(a)` (`m = Z + c₀`), `a ≥ 1` and
`0 ≤ m ≤ P_*(a)/2`: `|log(W'(ℓ)/P)| ≤ 3a·m/P` and its `a`-derivative is at most `6a·m/P`,
which is the paper's `|e₃⁰| + |∂_ae₃⁰| ≤ CaZ/P`. -/
theorem e3_regime {a₀ m : ℝ} (ha₀ : 1 ≤ a₀) (hm : 0 ≤ m) (hmP : m ≤ Pstar a₀ / 2) :
    ∃ D : ℝ, HasDerivAt (fun a => log (Wd a (1 - m / Pstar a) / Pstar a)) D a₀ ∧
      |D| ≤ 6 * a₀ * (m / Pstar a₀) ∧
      |log (Wd a₀ (1 - m / Pstar a₀) / Pstar a₀)| ≤ 3 * a₀ * (m / Pstar a₀) := by
  have ha0 : 0 < a₀ := by linarith
  have hJ0 := jPow_pos 0 a₀
  have hJ0ne := hJ0.ne'
  have ha0ne := ha0.ne'
  have hP : 0 < Pstar a₀ := by rw [Pstar_eq_jPow]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ x, x = m / Pstar a₀ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ div_nonneg hm hP.le
  have hρ1 : ρ ≤ 1 / 2 := by rw [hρ, div_le_iff₀ hP]; linarith
  obtain ⟨q1, q2⟩ := jRatio_bounds a₀
  have hℓd : HasDerivAt (fun a => 1 - m / Pstar a) (ρ * (1 / a₀ + jPow 1 a₀ / jPow 0 a₀)) a₀ := by
    have h1 := (hasDerivAt_Pstar_jPow a₀).inv hP.ne'
    have h2 := (h1.const_mul m).const_sub 1
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)).congr_deriv ?_
    · show 1 - m / Pstar a = 1 - m * (Pstar a)⁻¹
      rw [div_eq_mul_inv]
    · rw [hρ, Pstar_eq_jPow]
      field_simp
  have hl1 : 1 / 2 ≤ 1 - m / Pstar a₀ := by rw [← hρ]; linarith
  have hl2 : 1 - m / Pstar a₀ ≤ 1 := by rw [← hρ]; linarith
  obtain ⟨D, hD, hDb, hval⟩ := e3_log_deriv ha0 hℓd hl1 hl2
  rw [← hρ] at hDb hval ⊢
  refine ⟨D, hD, ?_, ?_⟩
  · have hinv : 1 / a₀ ≤ 1 := by rw [div_le_one ha0]; exact ha₀
    have hr : 0 ≤ 1 / a₀ + jPow 1 a₀ / jPow 0 a₀ := by positivity
    have hr2 : 1 / a₀ + jPow 1 a₀ / jPow 0 a₀ ≤ 3 / 2 := by linarith
    have habs : |ρ * (1 / a₀ + jPow 1 a₀ / jPow 0 a₀)| ≤ ρ * (3 / 2) := by
      rw [abs_of_nonneg (mul_nonneg hρ0 hr)]; exact mul_le_mul_of_nonneg_left hr2 hρ0
    have hl2' : 1 - (1 - ρ) ^ 2 ≤ 2 * ρ := by nlinarith
    have k1 : (a₀ / 4 + 1 / 2) * (1 - (1 - ρ) ^ 2) ≤ (a₀ / 4 + 1 / 2) * (2 * ρ) :=
      mul_le_mul_of_nonneg_left hl2' (by positivity)
    have k2 : 2 * |ρ * (1 / a₀ + jPow 1 a₀ / jPow 0 a₀)| + a₀ * |ρ * (1 / a₀ + jPow 1 a₀ /
        jPow 0 a₀)| ≤ (2 + a₀) * (ρ * (3 / 2)) := by
      have := mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ 2 + a₀)
      linarith
    have k3 : (2 + a₀) * (ρ * (3 / 2)) + (a₀ / 4 + 1 / 2) * (2 * ρ) ≤ 6 * a₀ * ρ := by
      nlinarith
    linarith
  · have hlog : |log (1 - ρ)| ≤ 2 * ρ := by
      have h1 : log (1 - ρ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have h2 : -(2 * ρ) ≤ log (1 - ρ) := by
        have h3 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 - ρ)
        have h4 : -(2 * ρ) ≤ 1 - (1 - ρ)⁻¹ := by
          have h5 : (1 - ρ)⁻¹ ≤ 1 + 2 * ρ := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]
            nlinarith
          linarith
        linarith
      rw [abs_of_nonpos h1]; linarith
    have hl2' : 1 - (1 - ρ) ^ 2 ≤ 2 * ρ := by nlinarith
    have k1 : a₀ / 2 * (1 - (1 - ρ) ^ 2) ≤ a₀ / 2 * (2 * ρ) :=
      mul_le_mul_of_nonneg_left hl2' (by positivity)
    have : 2 * ρ ≤ 2 * a₀ * ρ := by nlinarith
    linarith

end ThermoBlowup
