/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `zonev3:C1`, first part: the parameter derivatives exist

"Finite-interval smooth dependence follows from the ordinary differential equation." For a
one-parameter family of zone data `r ↦ (a, P, μ, λ, s, u₊, p₊)(r)`, differentiable at `r₀`, the
zone solutions `(f, f', d, d')(η, r)` are differentiable in `r` at `r₀`, for every
`η ∈ [-Z, Z]`, and the derivatives `(Φ, Φ', Θ, Θ')` solve the differentiated zone equations
with the differentiated edge data at `η = Z`.

The coefficients `(a/P, a/P², μ/P²)` are carried as constant components of the state, so that
the parameter enters only through the value at `η = Z` (`ode_initial_deriv_back`).
-/
import ThermoBlowup.ZoneTransfer
import ThermoBlowup.ODEParam

open Real Set Filter Topology Metric

namespace ThermoBlowup

lemma hasDerivAt_fst' {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {f' : F × G} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun x => (f x).1) f'.1 x :=
  (ContinuousLinearMap.fst ℝ F G).hasFDerivAt.comp_hasDerivAt x h

lemma hasDerivAt_snd' {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {f' : F × G} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun x => (f x).2) f'.2 x :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivAt x h

/-- The partial derivative in the second variable is the derivative along lines. -/
lemma fderiv_inr_apply_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × E → F} {x : ℝ} {z v : E} {w : F}
    (hG : DifferentiableAt ℝ G (x, z)) (h : HasDerivAt (fun t : ℝ => G (x, z + t • v)) w 0) :
    ((fderiv ℝ G (x, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) v = w := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hline : HasDerivAt (fun t : ℝ => ((x, z + t • v) : ℝ × E)) ((0 : ℝ), v) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk h1
  have hG' : HasFDerivAt G (fderiv ℝ G (x, z)) (x, z + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hG.hasFDerivAt
  have h2 : HasDerivAt (G ∘ fun t : ℝ => ((x, z + t • v) : ℝ × E))
      (fderiv ℝ G (x, z) ((0 : ℝ), v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := G) (f := fun t : ℝ => ((x, z + t • v) : ℝ × E)) 0 hG' hline
  have h3 := h2.unique h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact h3

/-- The state space: `(f, f', d, d')` and the coefficients `(a/P, a/P², μ/P²)`. -/
abbrev ZState := (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

/-- The zone field with the coefficients carried as constant state. -/
noncomputable def zoneAug (ν c η : ℝ) (Y : ZState) : ZState :=
  ((Y.1.2.1,
    exp (Y.1.2.2.1 - Y.1.1) / 2 * Y.1.1 + (Y.2.1 + Y.2.2.1 * (η - c)) / ν * Y.1.2.1 -
      Y.2.2.2 / ν * Y.1.1,
    Y.1.2.2.2,
    (Y.2.1 + Y.2.2.1 * (η - c)) * Y.1.2.2.2 +
      ((Y.2.1 + Y.2.2.1 * (η - c)) / ν - (Y.2.1 + Y.2.2.1 * (η - c))) * Y.1.2.1 -
      Y.2.2.2 / ν * Y.1.1 + 2 * Y.2.2.1), (0, 0, 0))

/-- Its linearization. -/
noncomputable def zoneLin (ν c η : ℝ) (Y V : ZState) : ZState :=
  ((V.1.2.1,
    exp (Y.1.2.2.1 - Y.1.1) / 2 * ((V.1.2.2.1 - V.1.1) * Y.1.1 + V.1.1) +
      (V.2.1 + V.2.2.1 * (η - c)) / ν * Y.1.2.1 + (Y.2.1 + Y.2.2.1 * (η - c)) / ν * V.1.2.1 -
      V.2.2.2 / ν * Y.1.1 - Y.2.2.2 / ν * V.1.1,
    V.1.2.2.2,
    (V.2.1 + V.2.2.1 * (η - c)) * Y.1.2.2.2 + (Y.2.1 + Y.2.2.1 * (η - c)) * V.1.2.2.2 +
      ((V.2.1 + V.2.2.1 * (η - c)) / ν - (V.2.1 + V.2.2.1 * (η - c))) * Y.1.2.1 +
      ((Y.2.1 + Y.2.2.1 * (η - c)) / ν - (Y.2.1 + Y.2.2.1 * (η - c))) * V.1.2.1 -
      V.2.2.2 / ν * Y.1.1 - Y.2.2.2 / ν * V.1.1 + 2 * V.2.2.1), (0, 0, 0))

lemma hasDerivAt_zoneAug_line (ν c η : ℝ) (Y V : ZState) :
    HasDerivAt (fun t : ℝ => zoneAug ν c η (Y + t • V)) (zoneLin ν c η Y V) 0 := by
  obtain ⟨⟨f, g, d, h⟩, ⟨α₁, α₂, α₃⟩⟩ := Y
  obtain ⟨⟨φ, φ', θ, θ'⟩, ⟨β₁, β₂, β₃⟩⟩ := V
  simp only [zoneAug, zoneLin, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  have L : ∀ u w : ℝ, HasDerivAt (fun t : ℝ => u + t * w) w 0 := fun u w => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add u
  have hE : HasDerivAt (fun t : ℝ => (α₁ + t * β₁) + (α₂ + t * β₂) * (η - c))
      (β₁ + β₂ * (η - c)) 0 := (L α₁ β₁).add ((L α₂ β₂).mul_const (η - c))
  have h2 : HasDerivAt (fun t : ℝ => exp ((d + t * θ) - (f + t * φ)) / 2 * (f + t * φ) +
      ((α₁ + t * β₁) + (α₂ + t * β₂) * (η - c)) / ν * (g + t * φ') -
      (α₃ + t * β₃) / ν * (f + t * φ))
      (exp (d - f) / 2 * ((θ - φ) * f + φ) + (β₁ + β₂ * (η - c)) / ν * g +
        (α₁ + α₂ * (η - c)) / ν * φ' - β₃ / ν * f - α₃ / ν * φ) 0 := by
    have k1 := (((L d θ).sub (L f φ)).exp.div_const 2).mul (L f φ)
    have k2 := (hE.div_const ν).mul (L g φ')
    have k3 := ((L α₃ β₃).div_const ν).mul (L f φ)
    refine ((k1.add k2).sub k3).congr_deriv ?_
    simp only [Pi.sub_apply, zero_mul, add_zero]
    ring
  have h4 : HasDerivAt (fun t : ℝ => ((α₁ + t * β₁) + (α₂ + t * β₂) * (η - c)) * (h + t * θ') +
      (((α₁ + t * β₁) + (α₂ + t * β₂) * (η - c)) / ν -
        ((α₁ + t * β₁) + (α₂ + t * β₂) * (η - c))) * (g + t * φ') -
      (α₃ + t * β₃) / ν * (f + t * φ) + 2 * (α₂ + t * β₂))
      ((β₁ + β₂ * (η - c)) * h + (α₁ + α₂ * (η - c)) * θ' +
        ((β₁ + β₂ * (η - c)) / ν - (β₁ + β₂ * (η - c))) * g +
        ((α₁ + α₂ * (η - c)) / ν - (α₁ + α₂ * (η - c))) * φ' -
        β₃ / ν * f - α₃ / ν * φ + 2 * β₂) 0 := by
    have k1 := hE.mul (L h θ')
    have k2 := ((hE.div_const ν).sub hE).mul (L g φ')
    have k3 := ((L α₃ β₃).div_const ν).mul (L f φ)
    have k4 := (L α₂ β₂).const_mul 2
    refine (((k1.add k2).sub k3).add k4).congr_deriv ?_
    simp only [Pi.sub_apply, zero_mul, add_zero]
    ring
  have h0 : HasDerivAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
    hasDerivAt_const _ _
  exact ((L g φ').prodMk (h2.prodMk ((L h θ').prodMk h4))).prodMk h0

lemma contDiff_zoneAug (ν c : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ZState => zoneAug ν c p.1 p.2) := by
  unfold zoneAug
  fun_prop

/-- The partial derivative of the field in the state. -/
noncomputable def zoneD (ν c η : ℝ) (Y : ZState) : ZState →L[ℝ] ZState :=
  (fderiv ℝ (fun p : ℝ × ZState => zoneAug ν c p.1 p.2) (η, Y)).comp
    (ContinuousLinearMap.inr ℝ ℝ ZState)

lemma hasFDerivAt_zoneAug (ν c η : ℝ) (Y : ZState) :
    HasFDerivAt (zoneAug ν c η) (zoneD ν c η Y) Y := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ZState => zoneAug ν c p.1 p.2) (η, Y) :=
    ((contDiff_zoneAug ν c).differentiable one_ne_zero) _
  exact hd.hasFDerivAt.comp Y (hasFDerivAt_prodMk_right η Y)

lemma continuous_zoneD (ν c : ℝ) : Continuous fun p : ℝ × ZState => zoneD ν c p.1 p.2 := by
  unfold zoneD
  exact ((contDiff_zoneAug ν c).continuous_fderiv one_ne_zero).clm_comp continuous_const

lemma zoneD_apply (ν c η : ℝ) (Y V : ZState) : zoneD ν c η Y V = zoneLin ν c η Y V :=
  fderiv_inr_apply_eq (((contDiff_zoneAug ν c).differentiable one_ne_zero) _)
    (hasDerivAt_zoneAug_line ν c η Y V)

/-! ### The zone family -/

/-- The coefficient vector `(a/P, a/P², μ/P²)`. -/
noncomputable def zPar (a P μ : ℝ) : ℝ × ℝ × ℝ := (a / P, a / P ^ 2, μ / P ^ 2)

/-- Its derivative along a family with derivatives `a'`, `P'`, `μ'`. -/
noncomputable def zParD (a P μ a' P' μ' : ℝ) : ℝ × ℝ × ℝ :=
  ((a' * P - a * P') / P ^ 2, (a' * P - 2 * a * P') / P ^ 3, (μ' * P - 2 * μ * P') / P ^ 3)

/-- The derivative of the edge value `A = ϑ(λ(Z - s))`. -/
noncomputable def zAD (lam Z s lam' s' : ℝ) : ℝ :=
  -√(innerF (zA lam Z s)) * (lam' * (Z - s) - lam * s')

/-- Right side of the differentiated `f` equation: `Φ'' = q(1 - f)Φ + qfΘ + ε_νΦ' - δ_μΦ + h₁`,
`h₁ = (∂ε_ν)f' - (∂δ_μ)f`, with `∂ε_ν = (β₁ + β₂(η - c))/ν` and `∂δ_μ = β₃/ν`. -/
noncomputable def zVarF (ν a P μ c η f g d β₁ β₂ β₃ φ φ' θ : ℝ) : ℝ :=
  exp (d - f) / 2 * ((θ - φ) * f + φ) + zEpsN ν a P c η * φ' - zDel ν μ P * φ +
    ((β₁ + β₂ * (η - c)) / ν * g - β₃ / ν * f)

/-- Right side of the differentiated `d` equation:
`Θ'' = ε₁Θ' + (ε_ν - ε₁)Φ' - δ_μΦ + h₂`,
`h₂ = (∂ε₁)d' + ∂(ε_ν - ε₁)f' - (∂δ_μ)f + ∂γ`, with `∂ε₁ = β₁ + β₂(η - c)`, `∂γ = 2β₂`. -/
noncomputable def zVarD (ν a P μ c η f g h β₁ β₂ β₃ φ φ' θ' : ℝ) : ℝ :=
  zEps1 a P c η * θ' + (zEpsN ν a P c η - zEps1 a P c η) * φ' - zDel ν μ P * φ +
    ((β₁ + β₂ * (η - c)) * h + ((β₁ + β₂ * (η - c)) / ν - (β₁ + β₂ * (η - c))) * g -
      β₃ / ν * f + 2 * β₂)

lemma zoneAug_zPar {ν a P μ c η : ℝ} (hP : P ≠ 0) (f g d h : ℝ) :
    zoneAug ν c η ((f, g, d, h), zPar a P μ) =
      ((g, zRhsF ν a P μ c η f g d, h, zRhsD ν a P μ c η f g h), (0, 0, 0)) := by
  simp only [zoneAug, zPar, zRhsF, zRhsD, zEpsN, zEps1, zDel, zGam, zXi, Prod.mk.injEq]
  refine ⟨⟨trivial, ?_, trivial, ?_⟩, trivial⟩ <;> field_simp <;> ring

lemma zoneLin_zPar {ν a P μ c η : ℝ} (hP : P ≠ 0) (f g d h φ φ' θ θ' β₁ β₂ β₃ : ℝ) :
    zoneLin ν c η ((f, g, d, h), zPar a P μ) ((φ, φ', θ, θ'), (β₁, β₂, β₃)) =
      ((φ', zVarF ν a P μ c η f g d β₁ β₂ β₃ φ φ' θ, θ',
        zVarD ν a P μ c η f g h β₁ β₂ β₃ φ φ' θ'), (0, 0, 0)) := by
  simp only [zoneLin, zPar, zVarF, zVarD, zEpsN, zEps1, zDel, zXi, Prod.mk.injEq]
  refine ⟨⟨trivial, ?_, trivial, ?_⟩, trivial⟩ <;> field_simp <;> ring

/-- The box that contains every zone solution of the regime. -/
noncomputable def zBox (Z : ℝ) : Set ZState :=
  (Icc 0 (1 + 4 * Z) ×ˢ Icc (-2) 2 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ
    (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1)

lemma convex_zBox (Z : ℝ) : Convex ℝ (zBox Z) :=
  ((convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))).prod
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))

lemma isCompact_zBox (Z : ℝ) : IsCompact (zBox Z) :=
  (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

lemma exp_half_le_two : exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have e : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
  nlinarith [exp_pos (1 / 2 : ℝ)]

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

/-- Every solution of the zone problem lies in `zBox Z`. -/
theorem mem_zBox (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {f f' d d' : ℝ → ℝ}
    (hsol : ZoneSol ν a P μ c (Icc (-Z) Z) f f' d d')
    (hf0 : f Z = zA lam Z s) (hf'0 : f' Z = -(u * zA lam Z s)) (hd0 : d Z = 2 * log lam)
    (hd'0 : d' Z = p - u * zA lam Z s) :
    ∀ η ∈ Icc (-Z) Z, (((f η, f' η, d η, d' η), zPar a P μ) : ZState) ∈ zBox Z := by
  obtain ⟨g₀, g₁, e₀, e₁, -, hg0, hg10, he0, he10, hest, -, -, huniq⟩ := zone_nonlinear H
  have heq := huniq f f' d d' hsol hf0 hf'0 hd0 hd'0
  have hZ := H.hZ
  have hε := H.hε
  have hε0 := H.eps_pos
  have hC := H.hC₀
  have hlog := abs_le.mp (abs_two_log_le H.hlam1 H.hlam2)
  have hA1 := H.A_le_one
  -- pointwise bounds
  have hb : ∀ η ∈ Icc (-Z) Z, 0 < f η ∧ |f' η| < 2 ∧ |d η| ≤ 1 ∧ |d' η| ≤ 1 := by
    intro η hη
    obtain ⟨e1, e2, e3, e4⟩ := heq η hη
    obtain ⟨h1, -, h3, h4, h5, -⟩ := hest η hη
    rw [e1, e2, e3, e4]
    have hd3 := abs_le.mp h3
    have hdle : e₀ η ≤ 1 / 2 := by linarith
    refine ⟨h1, ?_, ?_, ?_⟩
    · have hF := innerF_le_one h1.le
      have hF0 := (innerF_pos h1).le
      have hex : exp (e₀ η) ≤ 2 := (exp_le_exp.mpr hdle).trans exp_half_le_two
      have hG : exp (e₀ η) * innerF (g₀ η) ≤ 2 :=
        (mul_le_mul hex hF hF0 (by norm_num)).trans (by norm_num)
      have hG0 : 0 ≤ exp (e₀ η) * innerF (g₀ η) := by positivity
      have h5' := (abs_le.mp h5).2
      have hk : 25 * (C₀ + 4) * zEps a P Z ≤ 1 / 40 := by linarith
      have hk' := mul_le_mul_of_nonneg_right hk hG0
      have hsq : g₁ η ^ 2 < 2 ^ 2 := by linarith
      exact abs_lt_of_sq_lt_sq hsq (by norm_num)
    · rw [abs_le]; constructor <;> linarith
    · have : (C₀ + 13) * zEps a P Z / Z ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
  intro η hη
  obtain ⟨h1, h2, h3, h4⟩ := hb η hη
  -- `f ≤ 1 + 4Z` from `|f'| ≤ 2`
  have hfle : f η ≤ 1 + 4 * Z := by
    have hmv := abs_sub_le_of_hasDerivAt (φ := f) (φ' := f') (M := 2) hη.2
      (fun t ht => (hsol t ⟨hη.1.trans ht.1, ht.2⟩).1)
      (fun t ht => (hb t ⟨hη.1.trans ht.1, ht.2⟩).2.1.le)
    rw [hf0] at hmv
    have := (abs_le.mp hmv).1
    nlinarith [hη.1]
  have hρ := H.C₀rho_small
  have hρ0 := H.rho_pos
  have hP := H.P_ge
  have hP0 := H.P_pos
  have hα1 : a / P ≤ 1 := by
    have := mul_nonneg hC hρ0.le
    linarith
  have hα2 : a / P ^ 2 ≤ a / P := by
    rw [div_le_div_iff₀ (by positivity) hP0]
    have ha0 : 0 ≤ a := by linarith [H.ha]
    have hPP : P ≤ P ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hPP ha0
  have hα3 : μ / P ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [H.hμ2]
  have hα3' : 0 ≤ μ / P ^ 2 := div_nonneg H.hμ1 (by positivity)
  have h2' := abs_lt.mp h2
  have h3' := abs_le.mp h3
  have h4' := abs_le.mp h4
  have hα2' : 0 ≤ a / P ^ 2 := div_nonneg (by linarith [H.ha]) (by positivity)
  simp only [zBox, zPar, mem_prod, mem_Icc]
  exact ⟨⟨⟨h1.le, hfle⟩, ⟨h2'.1.le, h2'.2.le⟩, ⟨h3'.1, h3'.2⟩, ⟨h4'.1, h4'.2⟩⟩,
    ⟨hρ0.le, hα1⟩, ⟨hα2', hα2.trans hα1⟩, ⟨hα3', hα3⟩⟩

end ZoneHyp

/-- **Lemma `zonev3:C1`, existence of the parameter derivatives.** For a family of zone data
`r ↦ (a, P, μ, λ, s, u₊, p₊)(r)` in the regime of `ZoneHyp` near `r₀` and differentiable at
`r₀`, the zone solutions are differentiable in `r` at `r₀` at every `η ∈ [-Z, Z]`; the
derivatives `(Φ, Φ', Θ, Θ')` solve the differentiated equations, with
`(β₁, β₂, β₃) = ∂(a/P, a/P², μ/P²)`, and take the differentiated edge values at `η = Z`. -/
theorem zone_param_deriv {ν c Z C₀ r₀ ρ₀ : ℝ} {a P μ lam s u p : ℝ → ℝ}
    {a' P' μ' lam' s' u' p' : ℝ} {f f₁ d d₁ : ℝ → ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hH : ∀ r ∈ ball r₀ ρ₀, ZoneHyp ν (a r) (P r) (μ r) c Z (s r) (lam r) C₀ (u r) (p r))
    (hsol : ∀ r ∈ ball r₀ ρ₀, ZoneSol ν (a r) (P r) (μ r) c (Icc (-Z) Z) (fun η => f η r)
      (fun η => f₁ η r) (fun η => d η r) (fun η => d₁ η r))
    (hf0 : ∀ r ∈ ball r₀ ρ₀, f Z r = zA (lam r) Z (s r))
    (hf₁0 : ∀ r ∈ ball r₀ ρ₀, f₁ Z r = -(u r * zA (lam r) Z (s r)))
    (hd0 : ∀ r ∈ ball r₀ ρ₀, d Z r = 2 * log (lam r))
    (hd₁0 : ∀ r ∈ ball r₀ ρ₀, d₁ Z r = p r - u r * zA (lam r) Z (s r))
    (ha : HasDerivAt a a' r₀) (hP : HasDerivAt P P' r₀) (hμ : HasDerivAt μ μ' r₀)
    (hlam : HasDerivAt lam lam' r₀) (hs : HasDerivAt s s' r₀) (hu : HasDerivAt u u' r₀)
    (hp : HasDerivAt p p' r₀) :
    ∃ Φ Φ₁ Θ Θ₁ : ℝ → ℝ,
      (∀ η ∈ Icc (-Z) Z, HasDerivAt (fun r => f η r) (Φ η) r₀ ∧
        HasDerivAt (fun r => f₁ η r) (Φ₁ η) r₀ ∧ HasDerivAt (fun r => d η r) (Θ η) r₀ ∧
        HasDerivAt (fun r => d₁ η r) (Θ₁ η) r₀) ∧
      (∀ η ∈ Icc (-Z) Z, HasDerivAt Φ (Φ₁ η) η ∧
        HasDerivAt Φ₁ (zVarF ν (a r₀) (P r₀) (μ r₀) c η (f η r₀) (f₁ η r₀) (d η r₀)
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').1 (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.1
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.2 (Φ η) (Φ₁ η) (Θ η)) η ∧
        HasDerivAt Θ (Θ₁ η) η ∧
        HasDerivAt Θ₁ (zVarD ν (a r₀) (P r₀) (μ r₀) c η (f η r₀) (f₁ η r₀) (d₁ η r₀)
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').1 (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.1
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.2 (Φ η) (Φ₁ η) (Θ₁ η)) η) ∧
      Φ Z = zAD (lam r₀) Z (s r₀) lam' s' ∧
      Φ₁ Z = -(u' * zA (lam r₀) Z (s r₀) + u r₀ * zAD (lam r₀) Z (s r₀) lam' s') ∧
      Θ Z = 2 * (lam' / lam r₀) ∧
      Θ₁ Z = p' - (u' * zA (lam r₀) Z (s r₀) + u r₀ * zAD (lam r₀) Z (s r₀) lam' s') := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  have H₀ := hH r₀ hr₀
  have hZ0 : 0 < Z := H₀.Z_pos
  have hP0 : P r₀ ≠ 0 := H₀.P_pos.ne'
  have hlam0 : lam r₀ ≠ 0 := H₀.lam_pos.ne'
  -- the augmented solutions
  set y : ℝ → ℝ → ZState := fun η r =>
    ((f η r, f₁ η r, d η r, d₁ η r), zPar (a r) (P r) (μ r)) with hy
  have hyd : ∀ r ∈ ball r₀ ρ₀, ∀ η ∈ Icc (-Z) Z,
      HasDerivAt (fun η => y η r) (zoneAug ν c η (y η r)) η := by
    intro r hr η hη
    obtain ⟨h1, h2, h3, h4⟩ := hsol r hr η hη
    have hc : HasDerivAt (fun _ : ℝ => zPar (a r) (P r) (μ r)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) η :=
      hasDerivAt_const _ _
    have := (h1.prodMk (h2.prodMk (h3.prodMk h4))).prodMk hc
    rw [hy]
    simp only
    rw [zoneAug_zPar (hH r hr).P_pos.ne']
    exact this
  -- the edge data
  set A' := zAD (lam r₀) Z (s r₀) lam' s' with hA'
  set A₀ := zA (lam r₀) Z (s r₀) with hA₀
  set y0 : ℝ → ZState := fun r => ((zA (lam r) Z (s r), -(u r * zA (lam r) Z (s r)),
    2 * log (lam r), p r - u r * zA (lam r) Z (s r)), zPar (a r) (P r) (μ r)) with hy0
  have hAd : HasDerivAt (fun r => zA (lam r) Z (s r)) A' r₀ := by
    have h1 : HasDerivAt (fun r => lam r * (Z - s r)) (lam' * (Z - s r₀) - lam r₀ * s') r₀ := by
      have := hlam.mul (hs.const_sub Z)
      convert this using 1; ring
    have h2 := (hasDerivAt_innerTheta (lam r₀ * (Z - s r₀))).comp r₀ h1
    simpa [zA, hA', zAD, Function.comp_def] using h2
  have hlogd : HasDerivAt (fun r => 2 * log (lam r)) (2 * (lam' / lam r₀)) r₀ :=
    (hlam.log hlam0).const_mul 2
  have huA : HasDerivAt (fun r => u r * zA (lam r) Z (s r)) (u' * A₀ + u r₀ * A') r₀ :=
    hu.mul hAd
  have hparD : HasDerivAt (fun r => zPar (a r) (P r) (μ r)) (zParD (a r₀) (P r₀) (μ r₀) a' P' μ')
      r₀ := by
    have k1 : HasDerivAt (fun r => a r / P r) ((a' * P r₀ - a r₀ * P') / P r₀ ^ 2) r₀ :=
      ha.div hP hP0
    have k2 : HasDerivAt (fun r => a r / P r ^ 2) ((a' * P r₀ - 2 * a r₀ * P') / P r₀ ^ 3) r₀ := by
      have := ha.div (hP.pow 2) (pow_ne_zero 2 hP0)
      convert this using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
    have k3 : HasDerivAt (fun r => μ r / P r ^ 2) ((μ' * P r₀ - 2 * μ r₀ * P') / P r₀ ^ 3) r₀ := by
      have := hμ.div (hP.pow 2) (pow_ne_zero 2 hP0)
      convert this using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
    exact k1.prodMk (k2.prodMk k3)
  have hy0d : HasDerivAt y0 ((A', -(u' * A₀ + u r₀ * A'), 2 * (lam' / lam r₀),
      p' - (u' * A₀ + u r₀ * A')), zParD (a r₀) (P r₀) (μ r₀) a' P' μ') r₀ :=
    (hAd.prodMk (huA.neg.prodMk (hlogd.prodMk (hp.sub huA)))).prodMk hparD
  obtain ⟨J, hJZ, hJ, hJd⟩ := ode_initial_deriv_back (G := zoneAug ν c) (DG := zoneD ν c)
    (S := zBox Z) (y := y) (y0 := y0) (by linarith : -Z ≤ Z) hρ₀ (convex_zBox Z)
    (isCompact_zBox Z) (hasFDerivAt_zoneAug ν c) (continuous_zoneD ν c) hyd
    (fun r hr η hη => (hH r hr).mem_zBox (hsol r hr) (hf0 r hr) (hf₁0 r hr) (hd0 r hr)
      (hd₁0 r hr) η hη)
    (fun r hr => by
      rw [hy, hy0]
      simp only [hf0 r hr, hf₁0 r hr, hd0 r hr, hd₁0 r hr]) hy0d
  -- the parameter components of `J` are constant
  have hJeq : ∀ η ∈ Icc (-Z) Z, HasDerivAt J (zoneLin ν c η (y η r₀) (J η)) η := by
    intro η hη
    rw [← zoneD_apply]
    exact hJ η hη
  have hconst : ∀ η ∈ Icc (-Z) Z, (J η).2 = zParD (a r₀) (P r₀) (μ r₀) a' P' μ' := by
    intro η hη
    have hsub : ∀ t ∈ Icc η Z, t ∈ Icc (-Z) Z := fun t ht => ⟨hη.1.trans ht.1, ht.2⟩
    have hc : ∀ (pr : ZState → ℝ) (hpr : ∀ w : ZState, ∀ t, ∀ g : ℝ → ZState,
        HasDerivAt g w t → HasDerivAt (fun x => pr (g x)) (pr w) t),
        (∀ t, pr (zoneLin ν c t (y t r₀) (J t)) = 0) → pr (J η) = pr (J Z) := by
      intro pr hpr h0
      have hmv := abs_sub_le_of_hasDerivAt (φ := fun t => pr (J t))
        (φ' := fun t => pr (zoneLin ν c t (y t r₀) (J t))) (M := 0) hη.2
        (fun t ht => hpr _ t J (hJeq t (hsub t ht)))
        (fun t _ => by rw [h0]; simp)
      have h : pr (J Z) - pr (J η) = 0 := by simpa using hmv
      linarith
    have p1 := hc (fun w => w.2.1) (fun w t g hg => hasDerivAt_fst' (hasDerivAt_snd' hg))
      (fun t => by simp [zoneLin])
    have p2 := hc (fun w => w.2.2.1)
      (fun w t g hg => hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' hg)))
      (fun t => by simp [zoneLin])
    have p3 := hc (fun w => w.2.2.2)
      (fun w t g hg => hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' hg)))
      (fun t => by simp [zoneLin])
    rw [hJZ] at p1 p2 p3
    exact Prod.ext p1 (Prod.ext p2 p3)
  refine ⟨fun η => (J η).1.1, fun η => (J η).1.2.1, fun η => (J η).1.2.2.1,
    fun η => (J η).1.2.2.2, fun η hη => ?_, fun η hη => ?_, ?_⟩
  · have h := hJd η hη
    exact ⟨hasDerivAt_fst' (hasDerivAt_fst' h),
      hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_fst' h)),
      hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_fst' h))),
      hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_fst' h)))⟩
  · have h := hJeq η hη
    have hJη : J η = (((J η).1.1, (J η).1.2.1, (J η).1.2.2.1, (J η).1.2.2.2),
        ((zParD (a r₀) (P r₀) (μ r₀) a' P' μ').1, (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.1,
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.2)) := by
      rw [← hconst η hη]
    rw [hJη, hy] at h
    simp only at h
    rw [zoneLin_zPar hP0] at h
    exact ⟨hasDerivAt_fst' (hasDerivAt_fst' h),
      hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_fst' h)),
      hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_fst' h))),
      hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_fst' h)))⟩
  · simp only [hJZ, and_self]

end ThermoBlowup
