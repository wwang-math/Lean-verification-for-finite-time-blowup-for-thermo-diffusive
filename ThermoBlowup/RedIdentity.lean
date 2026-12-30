/-
Copyright (c) 2026. All rights reserved.

# The exact bracket identity behind the low-annulus reduction (`lowv4:reduction`)

For `u = Φ_zG` (`(z - T)u = G`, `T = ν∂² - ax∂ + μ - E`) the bracket `K_zG = Γ_z(G - Eu)` is
`νu + Γ_zχ` with `χ = (1 - ν)(zu + ax∂u) - μu` (`bracket_identity`, the operator form of
`K_z = νΦ_z + (1 - ν)k_zΦ_z` in Step 4 of Theorem `transv4:theorem`), and
`⟨F, Γ_zχ⟩ = ⟨Γ_{z̄}F, χ⟩` (`therm_resolvent_adjoint`). Writing `φ = Γ_{z̄}F` and splitting
`∫_0^∞ m φ̄ χ` at the cold cut `x_c`:
* on the cold side, where the sources vanish, the two equations give the exact antiderivative
  `-ν(m(uφ̄' - φ̄u'))' = mφ̄(χ + Eu)` (`cold_part`);
* on the hot side one integration by parts of `axu'` gives
  `∫_{x_c}^∞ mφ̄χ = -(1 - ν)ax_c m φ̄u|_{x_c} + ∫_{x_c}^∞ m u k(φ)`,
  `k(φ) = ((1 - ν)(z - a) - μ)φ̄ - (1 - ν)ax(φ̄' - axφ̄)` (`hot_part`).
-/
import ThermoBlowup.RedFuelSol

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section Bracket

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The thermal resolvent is symmetric**: `⟨Γ_{z̄}F, y⟩ = ⟨F, Γ_zy⟩`. -/
theorem therm_resolvent_adjoint (ha : 0 < a) {Γ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ) {z : ℂ}
    (hz : z ∈ nonEig (ouGenLin ha)) (hz' : conj z ∈ nonEig (ouGenLin ha)) (F y : 𝓗) :
    ⟪Γ (conj z) F, y⟫_ℂ = ⟪F, Γ z y⟫_ℂ := by
  set p : ouDomain ha := ⟨Γ (conj z) F, HΓ.mem _ hz' F⟩ with hp
  set q : ouDomain ha := ⟨Γ z y, HΓ.mem _ hz y⟩ with hq
  have hF : conj z • (p : 𝓗) - ouGen ha p = F := HΓ.right _ hz' F
  have hy : z • (q : 𝓗) - ouGen ha q = y := HΓ.right _ hz y
  calc ⟪Γ (conj z) F, y⟫_ℂ = ⟪(p : 𝓗), z • (q : 𝓗) - ouGen ha q⟫_ℂ := by rw [hy]
    _ = z * ⟪(p : 𝓗), (q : 𝓗)⟫_ℂ - ⟪(p : 𝓗), ouGen ha q⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right]
    _ = z * ⟪(p : 𝓗), (q : 𝓗)⟫_ℂ - ⟪ouGen ha p, (q : 𝓗)⟫_ℂ := by rw [inner_ouGen]
    _ = ⟪conj z • (p : 𝓗) - ouGen ha p, (q : 𝓗)⟫_ℂ := by
        rw [inner_sub_left, inner_smul_left, Complex.conj_conj]
    _ = ⟪F, Γ z y⟫_ℂ := by rw [hF]

/-- The multiplier of `V = μ - E` is `μ - M_E`. -/
lemma mult_op_sub {Vm ME : Mult} {μ : ℝ} (hVE : ∀ x, Vm.f x = μ - ME.f x) (w : 𝓗) :
    Vm.op w = (μ : ℂ) • w - ME.op w := by
  apply Lp.ext
  filter_upwards [Mult.op_ae Vm w, Mult.op_ae ME w, Lp.coeFn_sub ((μ : ℂ) • w) (ME.op w),
    Lp.coeFn_smul (μ : ℂ) w] with x h1 h2 h3 h4
  rw [h1, h3, Pi.sub_apply, h4, Pi.smul_apply, h2, hVE x, smul_eq_mul]
  push_cast
  ring

/-- **The bracket identity** `Γ_z(G - Eu) = νu + Γ_zχ`, `χ = (1 - ν)(zu + a·x∂u) - μu`. -/
theorem bracket_identity (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm ME : Mult} {μ : ℝ}
    (hVE : ∀ x, Vm.f x = μ - ME.f x) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Vm))
    (G : 𝓗) :
    Γ z (G - ME.op (Φ z G)) = (ν : ℂ) • Φ z G +
      Γ z ((((1 - ν : ℝ) : ℂ)) • (z • Φ z G + (a : ℂ) • dilOp ha ⟨Φ z G, HΦ.mem z hzΦ G⟩) -
        (μ : ℂ) • Φ z G) := by
  set u : ouDomain ha := ⟨Φ z G, HΦ.mem z hzΦ G⟩ with hu
  have hG : z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = G :=
    HΦ.right z hzΦ G
  have hdec := commonOp_eq_dil ha hν1 hν2 Vm.meas Vm.K0 Vm.bound u
  have hV : mulOp Vm.f Vm.meas Vm.K0 Vm.bound (u : 𝓗) = (μ : ℂ) • (u : 𝓗) - ME.op u :=
    mult_op_sub hVE (u : 𝓗)
  have hkey : G - ME.op (u : 𝓗) = (ν : ℂ) • (z • (u : 𝓗) - ouGen ha u) +
      ((((1 - ν : ℝ) : ℂ)) • (z • (u : 𝓗) + (a : ℂ) • dilOp ha u) - (μ : ℂ) • (u : 𝓗)) := by
    rw [← hG, hdec, hV]
    simp only [smul_sub, smul_add, smul_smul]
    push_cast
    module
  have hleft : Γ z (z • (u : 𝓗) - ouGen ha u) = u := HΓ.left z hzΓ u
  show Γ z (G - ME.op (u : 𝓗)) = _
  rw [hkey, map_add, map_smul, hleft]

end Bracket

section Integrals

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `⟨p, q⟩ = ∫_0^∞ m p̄q` through representatives. -/
theorem inner_eq_setIntegral (p q : 𝓗) {pr qr : ℝ → ℂ} (hp : (p : ℝ → ℂ) =ᵐ[ouMeasure a] pr)
    (hq : (q : ℝ → ℂ) =ᵐ[ouMeasure a] qr) :
    ⟪p, q⟫_ℂ = ∫ x in Ioi 0, (ouW a x : ℂ) * (conj (pr x) * qr x) := by
  rw [MeasureTheory.L2.inner_def]
  have : ∫ x, ⟪p x, q x⟫_ℂ ∂(ouMeasure a) = ∫ x, conj (pr x) * qr x ∂(ouMeasure a) := by
    refine integral_congr_ae ?_
    filter_upwards [hp, hq] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [this, integral_ouMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [Complex.real_smul]

/-- Products of two `L²(m)` functions are integrable against `m`. -/
lemma integrableOn_ouW_mul_mul {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℂ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hf2 : IntegrableOn (fun x => ouW a x * ‖f x‖ ^ 2) s)
    (hg2 : IntegrableOn (fun x => ouW a x * ‖g x‖ ^ 2) s) :
    IntegrableOn (fun x => (ouW a x : ℂ) * (f x * g x)) s := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    ((((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      (hf.mul hg)).aestronglyMeasurable hs) ?_
  refine (ae_restrict_mem hs).mono fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x), norm_mul]
  have h := ouW_pos a x
  have : ‖f x‖ * ‖g x‖ ≤ (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
  calc ouW a x * (‖f x‖ * ‖g x‖) ≤ ouW a x * ((‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left this h.le
    _ = _ := by simp only [Pi.add_apply]; ring

lemma hasDerivAt_ouW_complex (x : ℝ) :
    HasDerivAt (fun t => (ouW a t : ℂ)) ((ouW a x * (-(a * x)) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / 2)) (-(a * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul a).div_const 2 |>.neg
    convert this using 1
    ring
  exact h1.exp.ofReal_comp

/-- **The cold part**: with `νu'' = axu' + (z - μ + E)u` and `φ'' = axφ' + z̄φ` on `(0, x_c)`
and Neumann conditions at `0`, `∫_0^{x_c} mφ̄(χ + Eu) = -νm(x_c)(uφ̄' - φ̄u')(x_c)`. -/
theorem cold_part {u u₁ φ φ₁ : ℝ → ℂ} {E : ℝ → ℝ} {z : ℂ} {μ xc : ℝ} (hν : 0 < ν) (hxc : 0 ≤ xc)
    (hu : ∀ x ∈ Ioo 0 xc, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x ∈ Ioo 0 xc,
      HasDerivAt u₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u₁ x + (z - μ + E x) * u x)) x)
    (hφ : ∀ x ∈ Ioo 0 xc, HasDerivAt φ (φ₁ x) x)
    (hφ₁ : ∀ x ∈ Ioo 0 xc, HasDerivAt φ₁ (((a * x : ℝ) : ℂ) * φ₁ x + conj z * φ x) x)
    (huc : ContinuousOn u (Icc 0 xc)) (hu₁c : ContinuousOn u₁ (Icc 0 xc))
    (hφc : ContinuousOn φ (Icc 0 xc)) (hφ₁c : ContinuousOn φ₁ (Icc 0 xc))
    (hEc : ContinuousOn E (Icc 0 xc)) (hu0 : u₁ 0 = 0) (hφ0 : φ₁ 0 = 0) :
    ∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (φ x) *
        ((((1 - ν : ℝ) : ℂ)) * (z * u x + (a : ℂ) * ((x : ℂ) * u₁ x)) - (μ : ℂ) * u x +
          (E x : ℂ) * u x)) =
      -(ν : ℂ) * ((ouW a xc : ℂ) * (u xc * conj (φ₁ xc) - conj (φ xc) * u₁ xc)) := by
  set Λ : ℝ → ℂ := fun x => (ouW a x : ℂ) * (u x * conj (φ₁ x) - conj (φ x) * u₁ x) with hΛ
  have hΛd : ∀ x ∈ Ioo 0 xc, HasDerivAt (fun x => -(ν : ℂ) * Λ x)
      ((ouW a x : ℂ) * (conj (φ x) *
        ((((1 - ν : ℝ) : ℂ)) * (z * u x + (a : ℂ) * ((x : ℂ) * u₁ x)) - (μ : ℂ) * u x +
          (E x : ℂ) * u x))) x := by
    intro x hx
    have h := (hasDerivAt_ouW_complex (a := a) x).mul
      (((hu x hx).mul (hφ₁ x hx).star).sub ((hφ x hx).star.mul (hu₁ x hx)))
    have h2 := h.const_mul (-(ν : ℂ))
    refine h2.congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    simp only [Pi.mul_apply, Pi.sub_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_conj]
    push_cast
    field_simp
    ring
  have hΛc : ContinuousOn (fun x => -(ν : ℂ) * Λ x) (Icc 0 xc) := by
    refine continuousOn_const.mul ?_
    exact ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      ((huc.mul (Complex.continuous_conj.comp_continuousOn hφ₁c)).sub
        ((Complex.continuous_conj.comp_continuousOn hφc).mul hu₁c))
  have hint : IntervalIntegrable (fun x => (ouW a x : ℂ) * (conj (φ x) *
      ((((1 - ν : ℝ) : ℂ)) * (z * u x + (a : ℂ) * ((x : ℂ) * u₁ x)) - (μ : ℂ) * u x +
        (E x : ℂ) * u x))) volume 0 xc := by
    refine ContinuousOn.intervalIntegrable_of_Icc hxc ?_
    refine ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      ((Complex.continuous_conj.comp_continuousOn hφc).mul ?_)
    refine ((continuousOn_const.mul ((continuousOn_const.mul huc).add (continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn).mul hu₁c)))).sub (continuousOn_const.mul huc)).add
      ((Complex.continuous_ofReal.comp_continuousOn hEc).mul huc)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxc hΛc
    (fun x hx => (hΛd x hx).hasDerivWithinAt) hint]
  simp only [hΛ, hu0, hφ0, map_zero, mul_zero, sub_zero]

lemma integral_lin3 {s : Set ℝ} {f g h : ℝ → ℂ} (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hh : IntegrableOn h s) (A B C : ℂ) :
    ∫ x in s, (A * f x + B * g x - C * h x) =
      A * (∫ x in s, f x) + B * (∫ x in s, g x) - C * (∫ x in s, h x) := by
  have h1 : IntegrableOn (fun x => A * f x + B * g x) s :=
    (Integrable.const_mul hf A).add (Integrable.const_mul hg B)
  have h2 : IntegrableOn (fun x => C * h x) s := Integrable.const_mul hh C
  rw [integral_sub (f := fun x => A * f x + B * g x) (g := fun x => C * h x) h1 h2,
    integral_add (f := fun x => A * f x) (g := fun x => B * g x) (Integrable.const_mul hf A)
      (Integrable.const_mul hg B), integral_const_mul, integral_const_mul, integral_const_mul]

lemma integral_lin2 {s : Set ℝ} {f g : ℝ → ℂ} (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (A : ℂ) : ∫ x in s, (A * f x + g x) = A * (∫ x in s, f x) + ∫ x in s, g x := by
  rw [integral_add (f := fun x => A * f x) (g := g) (Integrable.const_mul hf A) hg,
    integral_const_mul]

/-- **The hot part**: one integration by parts of `axu'` on `(x_c, ∞)`. -/
theorem hot_part {u u₁ φ φ₁ : ℝ → ℂ} {z : ℂ} {μ xc : ℝ} (hxc : 0 ≤ xc)
    (hu : ∀ x ∈ Ici xc, HasDerivAt u (u₁ x) x) (hφ : ∀ x ∈ Ici xc, HasDerivAt φ (φ₁ x) x)
    (hu₁c : ContinuousOn u₁ (Ici xc)) (hφ₁c : ContinuousOn φ₁ (Ici xc))
    (hu2 : IntegrableOn (fun x => ouW a x * ‖u x‖ ^ 2) (Ioi xc))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖u₁ x‖ ^ 2) (Ioi xc))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * u x‖ ^ 2) (Ioi xc))
    (hφ2 : IntegrableOn (fun x => ouW a x * ‖φ x‖ ^ 2) (Ioi xc))
    (hφ12 : IntegrableOn (fun x => ouW a x * ‖φ₁ x‖ ^ 2) (Ioi xc))
    (hxφ2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * φ x‖ ^ 2) (Ioi xc)) :
    ∫ x in Ioi xc, (ouW a x : ℂ) * (conj (φ x) *
        ((((1 - ν : ℝ) : ℂ)) * (z * u x + (a : ℂ) * ((x : ℂ) * u₁ x)) - (μ : ℂ) * u x)) =
      -((((1 - ν) * a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (φ xc) * u xc) +
        ∫ x in Ioi xc, (ouW a x : ℂ) * (u x * (((((1 - ν : ℝ) : ℂ)) * (z - a) - μ) * conj (φ x) -
          (((1 - ν : ℝ) : ℂ)) * (a : ℂ) * (x : ℂ) * (conj (φ₁ x) - (a : ℂ) * (x : ℂ) * conj (φ x)))) := by
  have huc : ContinuousOn u (Ici xc) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Ici xc) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hsub : Ioi xc ⊆ Ici xc := Ioi_subset_Ici_self
  set c₁ : ℂ := ((1 - ν : ℝ) : ℂ) with hc₁
  -- the integration by parts of `V·u'` with `V = (1 - ν) a m x φ̄`
  set V : ℝ → ℂ := fun x => c₁ * (a : ℂ) * ((ouW a x : ℂ) * ((x : ℂ) * conj (φ x))) with hV
  set V' : ℝ → ℂ := fun x => c₁ * (a : ℂ) * ((ouW a x : ℂ) * (conj (φ x) + (x : ℂ) * conj (φ₁ x) -
    (a : ℂ) * (x : ℂ) ^ 2 * conj (φ x))) with hV'
  have hVd : ∀ x ∈ Ioi xc, HasDerivAt V (V' x) x := by
    intro x hx
    have h := ((hasDerivAt_ouW_complex (a := a) x).mul
      ((hasDerivAt_id x).ofReal_comp.mul (hφ x (hsub hx)).star)).const_mul (c₁ * (a : ℂ))
    refine h.congr_deriv ?_
    simp only [hV', id, Pi.mul_apply, Complex.star_def]
    push_cast
    ring
  have hcx : ContinuousOn (fun x : ℝ => (x : ℂ)) (Ici xc) := Complex.continuous_ofReal.continuousOn
  have hcφ : ContinuousOn (fun x => conj (φ x)) (Ici xc) := Complex.continuous_conj.comp_continuousOn hφc
  have hcφ₁ : ContinuousOn (fun x => conj (φ₁ x)) (Ici xc) :=
    Complex.continuous_conj.comp_continuousOn hφ₁c
  have hφ2c : IntegrableOn (fun x => ouW a x * ‖conj (φ x)‖ ^ 2) (Ioi xc) := by
    simpa only [Complex.norm_conj] using hφ2
  have hφ12c : IntegrableOn (fun x => ouW a x * ‖conj (φ₁ x)‖ ^ 2) (Ioi xc) := by
    simpa only [Complex.norm_conj] using hφ12
  have hxφ2c : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * conj (φ x)‖ ^ 2) (Ioi xc) := by
    simpa only [norm_mul, Complex.norm_conj] using hxφ2
  have hxφ₁ : ContinuousOn (fun x : ℝ => (x : ℂ) * conj (φ x)) (Ici xc) := hcx.mul hcφ
  have hxu : ContinuousOn (fun x : ℝ => (x : ℂ) * u x) (Ici xc) := hcx.mul huc
  -- integrability of the pieces
  have i1 : IntegrableOn (fun x => (ouW a x : ℂ) * (conj (φ x) * u x)) (Ioi xc) :=
    integrableOn_ouW_mul_mul measurableSet_Ioi (hcφ.mono hsub) (huc.mono hsub) hφ2c hu2
  have i2 : IntegrableOn (fun x => (ouW a x : ℂ) * (((x : ℂ) * conj (φ x)) * u₁ x)) (Ioi xc) :=
    integrableOn_ouW_mul_mul measurableSet_Ioi (hxφ₁.mono hsub) (hu₁c.mono hsub) hxφ2c hu12
  have i3 : IntegrableOn (fun x => (ouW a x : ℂ) * (conj (φ₁ x) * ((x : ℂ) * u x))) (Ioi xc) :=
    integrableOn_ouW_mul_mul measurableSet_Ioi (hcφ₁.mono hsub) (hxu.mono hsub) hφ12c hxu2
  have i4 : IntegrableOn (fun x => (ouW a x : ℂ) * (((x : ℂ) * conj (φ x)) * ((x : ℂ) * u x)))
      (Ioi xc) :=
    integrableOn_ouW_mul_mul measurableSet_Ioi (hxφ₁.mono hsub) (hxu.mono hsub) hxφ2c hxu2
  have i5 : IntegrableOn (fun x => (ouW a x : ℂ) * (((x : ℂ) * conj (φ x)) * u x)) (Ioi xc) :=
    integrableOn_ouW_mul_mul measurableSet_Ioi (hxφ₁.mono hsub) (huc.mono hsub) hxφ2c hu2
  -- `V u' ` and `V' u` are integrable
  have hVu' : IntegrableOn (fun x => V x * u₁ x) (Ioi xc) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul i2 (c₁ * (a : ℂ))) (fun x _ => ?_)
      measurableSet_Ioi
    simp only [hV]; ring
  have hV'u : IntegrableOn (fun x => V' x * u x) (Ioi xc) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul ((i1.add i3).sub
      (Integrable.const_mul i4 (a : ℂ))) (c₁ * (a : ℂ))) (fun x _ => ?_) measurableSet_Ioi
    simp only [hV', Pi.add_apply, Pi.sub_apply]; ring
  -- `Vu → 0` at infinity
  have hVu : IntegrableOn (fun x => V x * u x) (Ioi xc) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul i5 (c₁ * (a : ℂ))) (fun x _ => ?_)
      measurableSet_Ioi
    simp only [hV]; ring
  have hlim : Tendsto (fun x => V x * u x) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := xc)
      (fun x hx => (hVd x hx).mul (hu x (hsub hx))) (hV'u.add hVu') hVu
  have hVc : ContinuousWithinAt (fun x => V x * u x) (Ici xc) xc := by
    have : ContinuousOn V (Ici xc) := by
      refine continuousOn_const.mul ?_
      exact ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul hxφ₁
    exact (this.mul huc) xc self_mem_Ici
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := xc) (fun x hx => hVd x hx)
    (fun x hx => hu x (hsub hx)) hVu' hV'u
    (hVc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) hlim
  -- assemble
  set I1 := ∫ x in Ioi xc, (ouW a x : ℂ) * (conj (φ x) * u x) with hI1
  set I3 := ∫ x in Ioi xc, (ouW a x : ℂ) * (conj (φ₁ x) * ((x : ℂ) * u x)) with hI3
  set I4 := ∫ x in Ioi xc, (ouW a x : ℂ) * (((x : ℂ) * conj (φ x)) * ((x : ℂ) * u x)) with hI4
  have e1 : ∫ x in Ioi xc, (ouW a x : ℂ) * (conj (φ x) *
      (c₁ * (z * u x + (a : ℂ) * ((x : ℂ) * u₁ x)) - (μ : ℂ) * u x)) =
      (c₁ * z - μ) * I1 + ∫ x in Ioi xc, V x * u₁ x := by
    rw [← integral_lin2 i1 hVu' (c₁ * z - μ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hV]; ring
  have e2 : ∫ x in Ioi xc, V' x * u x = c₁ * a * I1 + c₁ * a * I3 - c₁ * a * a * I4 := by
    rw [← integral_lin3 i1 i3 i4]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hV']; ring
  have e3 : ∫ x in Ioi xc, (ouW a x : ℂ) * (u x * ((c₁ * (z - a) - μ) * conj (φ x) -
      c₁ * (a : ℂ) * (x : ℂ) * (conj (φ₁ x) - (a : ℂ) * (x : ℂ) * conj (φ x)))) =
      (c₁ * (z - a) - μ) * I1 + (-(c₁ * a)) * I3 - (-(c₁ * a * a)) * I4 := by
    rw [← integral_lin3 i1 i3 i4]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    ring
  rw [e1, hibp, e2, e3]
  simp only [hV, hc₁]
  push_cast
  ring

end Integrals

end ThermoBlowup
