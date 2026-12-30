/-
Copyright (c) 2026. All rights reserved.

# The thermal adjoint solution in the low-annulus reduction (`lowv4:reduction`)

For `φ = Γ_wF` (`(w - 𝒜₁)φ = F`, `Re w > 0`):
* `‖φ‖ ≤ ‖F‖/Re w` and `‖φ'‖²_m ≤ ‖F‖²/Re w` (`therm_resolvent_norm`), from
  `Re⟨φ, F⟩ = Re w‖φ‖² + ‖φ'‖²_m`;
* the backward flux `m(x)φ'(x) = -∫_x^∞ m(wφ - F)` (`therm_flux`);
* the **Green identity with a recessive solution** `Y` (`Y'' - axY' = wY` on `[x_c, ∞)`, of
  polynomial growth): `∫_{x_c}^∞ mYF = m(x_c)(Yφ' - φY')(x_c)` (`recessive_green`), which gives the
  value `φ(x_c)` as an explicit functional of `F` once `φ'(x_c)/φ(x_c)` is known from the cold side;
* the **monotonicity beyond the sources**: for a solution of `dy'' - axy' = c(x)y` on `[X, ∞)`
  with `Re c ≥ 0`, square integrable against `e^{-ax²/(2d)}` with its derivative, `|y|` is
  nonincreasing (`far_norm_antitone`), from `(e^{-ax²/(2d)}y'ȳ)' = e^{-ax²/(2d)}(|y'|² + c|y|²/d)`.
-/
import ThermoBlowup.RedIdentity
import ThermoBlowup.KernelPoints

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section ThermalBounds

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The thermal resolvent bounds** `‖φ‖ ≤ ‖F‖/Re w`, `‖φ'‖²_m ≤ ‖F‖²/Re w`. -/
theorem therm_resolvent_norm (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : 0 < w.re) :
    ‖(φ : 𝓗)‖ ≤ ‖F‖ / w.re ∧ formNormSq ha (φ : 𝓗) ≤ ‖F‖ ^ 2 / w.re := by
  have hA : ouGenLin ha φ = ouGen ha φ := rfl
  have hfs : formNormSq ha (φ : 𝓗) =
      ∑' n : ℕ, 2 * a * n * ‖((hermiteBasis ha).repr (φ : 𝓗) : ℕ → ℂ) n‖ ^ 2 := rfl
  have hre : -(⟪(φ : 𝓗), ouGen ha φ⟫_ℂ).re = formNormSq ha (φ : 𝓗) := by
    rw [re_inner_ouGen ha φ, hfs]
  have hinner : ⟪(φ : 𝓗), F⟫_ℂ = w * ⟪(φ : 𝓗), (φ : 𝓗)⟫_ℂ - ⟪(φ : 𝓗), ouGen ha φ⟫_ℂ := by
    rw [← hφ, hA, inner_sub_right, inner_smul_right]
  have hself : ⟪(φ : 𝓗), (φ : 𝓗)⟫_ℂ = ((‖(φ : 𝓗)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hkey : w.re * ‖(φ : 𝓗)‖ ^ 2 + formNormSq ha (φ : 𝓗) = (⟪(φ : 𝓗), F⟫_ℂ).re := by
    rw [hinner, hself, Complex.sub_re, Complex.re_mul_ofReal, ← hre]; ring
  have hcs : (⟪(φ : 𝓗), F⟫_ℂ).re ≤ ‖(φ : 𝓗)‖ * ‖F‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hfs0 : 0 ≤ formNormSq ha (φ : 𝓗) := by
    unfold formNormSq
    refine tsum_nonneg fun n => ?_
    have := ha.le
    positivity
  have hn0 := norm_nonneg (φ : 𝓗)
  have hF0 := norm_nonneg F
  have h1 : ‖(φ : 𝓗)‖ ≤ ‖F‖ / w.re := by
    rw [le_div_iff₀ hw]
    rcases eq_or_lt_of_le hn0 with h | h
    · rw [← h, zero_mul]; exact hF0
    · have : w.re * ‖(φ : 𝓗)‖ ^ 2 ≤ ‖(φ : 𝓗)‖ * ‖F‖ := by linarith
      nlinarith
  refine ⟨h1, ?_⟩
  have : formNormSq ha (φ : 𝓗) ≤ ‖(φ : 𝓗)‖ * ‖F‖ := by nlinarith [mul_nonneg hw.le (sq_nonneg ‖(φ : 𝓗)‖)]
  calc formNormSq ha (φ : 𝓗) ≤ ‖(φ : 𝓗)‖ * ‖F‖ := this
    _ ≤ ‖F‖ / w.re * ‖F‖ := mul_le_mul_of_nonneg_right h1 hF0
    _ = ‖F‖ ^ 2 / w.re := by ring

/-- **The sup bound of the conjugated thermal solution** `|√m φ|⁴ ≤ 4‖φ‖²(‖φ'‖² + (a/2)‖φ‖²)`
in terms of `F`. -/
theorem therm_conjRep_bound (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha (φ : 𝓗) x‖ ^ 4 ≤
      4 * (‖F‖ / w.re) ^ 2 * (‖F‖ ^ 2 / w.re + a / 2 * (‖F‖ / w.re) ^ 2) := by
  obtain ⟨h1, h2⟩ := therm_resolvent_norm ha φ hφ hw
  refine (conjRep_pow_four_le_form ha (mem_formDomain_of_ouDomain ha φ) hx).trans ?_
  have hn0 := norm_nonneg (φ : 𝓗)
  have h1' : ‖(φ : 𝓗)‖ ^ 2 ≤ (‖F‖ / w.re) ^ 2 := pow_le_pow_left₀ hn0 h1 2
  have hfs0 : 0 ≤ formNormSq ha (φ : 𝓗) := by
    unfold formNormSq
    refine tsum_nonneg fun n => ?_
    have := ha.le
    positivity
  gcongr

/-- **The thermal backward flux** `m(x)φ'(x) = -∫_x^∞ m(wφ - F)`. -/
theorem therm_flux (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗} {f : ℝ → ℂ}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFf : (F : ℝ → ℂ) =ᵐ[ouMeasure a] f) {x : ℝ}
    (hx : 0 ≤ x) :
    (ouW a x : ℂ) * ouRepD ha φ x =
      -∫ t in Ioi x, (ouW a t : ℂ) * (w * ouRep ha (φ : 𝓗) t - f t) := by
  rw [ouRep_backward_flux ha φ hx]
  congr 1
  have hA : ouGen ha φ = w • (φ : 𝓗) - F := by rw [← hφ]; simp [ouGenLin]
  have hrep := (ouRep_spec ha (mem_formDomain_of_ouDomain ha φ)).2.1
  have hae : (ouGen ha φ : ℝ → ℂ) =ᵐ[ouMeasure a] fun t => w * ouRep ha (φ : 𝓗) t - f t := by
    rw [hA]
    filter_upwards [Lp.coeFn_sub (w • (φ : 𝓗)) F, Lp.coeFn_smul w (φ : 𝓗), hrep, hFf]
      with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  -- transfer the a.e. equality to Lebesgue measure on `(x, ∞) ⊆ (0, ∞)`
  have hae' : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      (ouW a t : ℂ) * (ouGen ha φ : ℝ → ℂ) t = (ouW a t : ℂ) * (w * ouRep ha (φ : 𝓗) t - f t) := by
    have h0 : ∀ᵐ t ∂(volume.restrict (Ioi 0)), (ouGen ha φ : ℝ → ℂ) t =
        w * ouRep ha (φ : 𝓗) t - f t := (ouMeasure_ac a).ae_le hae
    have hsub : volume.restrict (Ioi x) ≤ volume.restrict (Ioi 0) := by
      rcases eq_or_lt_of_le hx with h | h
      · rw [← h]
      · exact Measure.restrict_mono (Ioi_subset_Ioi h.le) le_rfl
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioi x)), (ouGen ha φ : ℝ → ℂ) t =
        w * ouRep ha (φ : 𝓗) t - f t := ae_mono hsub h0
    exact h1.mono fun t ht => by rw [ht]
  exact integral_congr_ae hae'

end ThermalBounds

section Recessive

variable {a : ℝ}

/-- **The Green identity with a recessive solution**: if `φ'' = axφ' + wφ - F` and
`Y'' = axY' + wY` on `[x_c, ∞)`, `F` vanishes beyond `X₀`, and `Y, Y', φ, φ'` are square
integrable against `m`, then `∫_{x_c}^∞ mYF = m(x_c)(Yφ' - φY')(x_c)`. -/
theorem recessive_green {φ φ₁ Y Y₁ f : ℝ → ℂ} {w : ℂ} {xc X₀ : ℝ}
    (hφ : ∀ x ∈ Ici xc, HasDerivAt φ (φ₁ x) x)
    (hφ₁ : ∀ x ∈ Ici xc, HasDerivAt φ₁ (((a * x : ℝ) : ℂ) * φ₁ x + (w * φ x - f x)) x)
    (hY : ∀ x ∈ Ici xc, HasDerivAt Y (Y₁ x) x)
    (hY₁ : ∀ x ∈ Ici xc, HasDerivAt Y₁ (((a * x : ℝ) : ℂ) * Y₁ x + w * Y x) x)
    (hfc : ContinuousOn f (Ici xc)) (hf0 : ∀ x, X₀ < x → f x = 0)
    (hY2 : IntegrableOn (fun x => ouW a x * ‖Y x‖ ^ 2) (Ioi xc))
    (hY12 : IntegrableOn (fun x => ouW a x * ‖Y₁ x‖ ^ 2) (Ioi xc))
    (hφ2 : IntegrableOn (fun x => ouW a x * ‖φ x‖ ^ 2) (Ioi xc))
    (hφ12 : IntegrableOn (fun x => ouW a x * ‖φ₁ x‖ ^ 2) (Ioi xc)) :
    ∫ x in Ioi xc, (ouW a x : ℂ) * (Y x * f x) =
      (ouW a xc : ℂ) * (Y xc * φ₁ xc - φ xc * Y₁ xc) := by
  have hsub : Ioi xc ⊆ Ici xc := Ioi_subset_Ici_self
  have hφc : ContinuousOn φ (Ici xc) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hφ₁c : ContinuousOn φ₁ (Ici xc) := fun x hx => (hφ₁ x hx).continuousAt.continuousWithinAt
  have hYc : ContinuousOn Y (Ici xc) := fun x hx => (hY x hx).continuousAt.continuousWithinAt
  have hY₁c : ContinuousOn Y₁ (Ici xc) := fun x hx => (hY₁ x hx).continuousAt.continuousWithinAt
  set Λ : ℝ → ℂ := fun x => (ouW a x : ℂ) * (Y x * φ₁ x - φ x * Y₁ x) with hΛ
  have hΛd : ∀ x ∈ Ici xc, HasDerivAt Λ (-((ouW a x : ℂ) * (Y x * f x))) x := by
    intro x hx
    have h := (hasDerivAt_ouW_complex (a := a) x).mul
      (((hY x hx).mul (hφ₁ x hx)).sub ((hφ x hx).mul (hY₁ x hx)))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    push_cast
    ring
  have hint : IntegrableOn (fun x => (ouW a x : ℂ) * (Y x * f x)) (Ioi xc) := by
    -- compact support in `[x_c, X₀]`
    have hc : ContinuousOn (fun x => (ouW a x : ℂ) * (Y x * f x)) (Icc xc X₀) :=
      ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
        ((hYc.mono Icc_subset_Ici_self).mul (hfc.mono Icc_subset_Ici_self))
    have h1 : IntegrableOn (fun x => (ouW a x : ℂ) * (Y x * f x)) (Icc xc X₀) :=
      hc.integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun x => (ouW a x : ℂ) * (Y x * f x)) (Ioi X₀) := by
      refine (integrableOn_zero).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp [hf0 x hx]
    refine (h1.union h2).mono_set fun x hx => ?_
    rcases le_or_gt x X₀ with h | h
    · exact Or.inl ⟨le_of_lt hx, h⟩
    · exact Or.inr h
  have hΛi : IntegrableOn Λ (Ioi xc) := by
    have i1 := integrableOn_ouW_mul_mul measurableSet_Ioi (hYc.mono hsub) (hφ₁c.mono hsub) hY2 hφ12
    have i2 := integrableOn_ouW_mul_mul measurableSet_Ioi (hφc.mono hsub) (hY₁c.mono hsub) hφ2 hY12
    refine (i1.sub i2).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hΛ, Pi.sub_apply]; ring
  have hlim : Tendsto Λ atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := xc) (fun x hx => hΛd x (hsub hx))
      hint.neg hΛi
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hΛd hint.neg hlim
  rw [integral_neg, zero_sub] at hI
  rw [← neg_neg (∫ x in Ioi xc, (ouW a x : ℂ) * (Y x * f x)), hI, neg_neg]

end Recessive

section Monotone

variable {a : ℝ}

/-- **Monotonicity beyond the sources**: for `y'' = (ax/d)y' + (c(x)/d)y` on `[X, ∞)` with
`Re c ≥ 0` and `y, y', c y` square integrable against `e^{-ax²/(2d)}`, `|y|` is nonincreasing. -/
theorem far_norm_antitone {y y₁ : ℝ → ℂ} {c : ℝ → ℂ} {d X : ℝ} (hd : 0 < d)
    (hy : ∀ x ∈ Ici X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ici X, HasDerivAt y₁ ((d : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + c x * y x)) x)
    (hcre : ∀ x ∈ Ici X, 0 ≤ (c x).re) (hcc : ContinuousOn c (Ici X))
    (hy2 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * d))) * ‖y x‖ ^ 2) (Ioi X))
    (hy12 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * d))) * ‖y₁ x‖ ^ 2) (Ioi X))
    (hcy2 : IntegrableOn (fun x => Real.exp (-(a * x ^ 2 / (2 * d))) * ‖c x * y x‖ ^ 2) (Ioi X)) :
    AntitoneOn (fun x => ‖y x‖) (Ici X) := by
  have hsub : Ioi X ⊆ Ici X := Ioi_subset_Ici_self
  have hyc : ContinuousOn y (Ici X) := fun x hx => (hy x hx).continuousAt.continuousWithinAt
  have hy₁c : ContinuousOn y₁ (Ici X) := fun x hx => (hy₁ x hx).continuousAt.continuousWithinAt
  set W : ℝ → ℝ := fun x => Real.exp (-(a * x ^ 2 / (2 * d))) with hW
  have hWd : ∀ x, HasDerivAt (fun t => (W t : ℂ)) ((W x * (-(a * x / d)) : ℝ) : ℂ) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * d))) (-(a * x / d)) x := by
      have := ((hasDerivAt_pow 2 x).const_mul a).div_const (2 * d) |>.neg
      convert this using 1
      field_simp
      ring
    exact h1.exp.ofReal_comp
  set Λ : ℝ → ℂ := fun x => (W x : ℂ) * (y₁ x * conj (y x)) with hΛ
  set Λ' : ℝ → ℂ := fun x => (W x : ℂ) * (y₁ x * conj (y₁ x) + (d : ℂ)⁻¹ * (c x * (y x * conj (y x))))
    with hΛ'
  have hΛd : ∀ x ∈ Ici X, HasDerivAt Λ (Λ' x) x := by
    intro x hx
    have h := (hWd x).mul ((hy₁ x hx).mul (hy x hx).star)
    refine h.congr_deriv ?_
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    simp only [hΛ', Complex.star_def, Pi.mul_apply]
    push_cast
    field_simp
    ring
  -- integrability of `Λ` and `Λ'` on `(X, ∞)`
  have hWc : Continuous fun x => (W x : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
  have prod_int : ∀ {f g : ℝ → ℂ}, ContinuousOn f (Ioi X) → ContinuousOn g (Ioi X) →
      IntegrableOn (fun x => W x * ‖f x‖ ^ 2) (Ioi X) →
      IntegrableOn (fun x => W x * ‖g x‖ ^ 2) (Ioi X) →
      IntegrableOn (fun x => (W x : ℂ) * (f x * g x)) (Ioi X) := by
    intro f g hf hg hf2 hg2
    refine Integrable.mono' ((hf2.add hg2).div_const 2)
      ((hWc.continuousOn.mul (hf.mul hg)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_mul]
    have h := Real.exp_pos (-(a * x ^ 2 / (2 * d)))
    have : ‖f x‖ * ‖g x‖ ≤ (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
    calc W x * (‖f x‖ * ‖g x‖) ≤ W x * ((‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left this h.le
      _ = _ := by simp only [Pi.add_apply]; ring
  have hcj : ContinuousOn (fun x => conj (y x)) (Ioi X) :=
    (Complex.continuous_conj.comp_continuousOn hyc).mono hsub
  have hcj₁ : ContinuousOn (fun x => conj (y₁ x)) (Ioi X) :=
    (Complex.continuous_conj.comp_continuousOn hy₁c).mono hsub
  have hy2c : IntegrableOn (fun x => W x * ‖conj (y x)‖ ^ 2) (Ioi X) := by
    simpa only [Complex.norm_conj] using hy2
  have hy12c : IntegrableOn (fun x => W x * ‖conj (y₁ x)‖ ^ 2) (Ioi X) := by
    simpa only [Complex.norm_conj] using hy12
  have hΛi : IntegrableOn Λ (Ioi X) :=
    prod_int (hy₁c.mono hsub) hcj hy12 hy2c
  have hΛ'i : IntegrableOn Λ' (Ioi X) := by
    have i1 := prod_int (hy₁c.mono hsub) hcj₁ hy12 hy12c
    have i2 := prod_int ((hcc.mul hyc).mono hsub) hcj hcy2 hy2c
    refine (i1.add (Integrable.const_mul i2 ((d : ℂ)⁻¹))).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    simp only [hΛ', Pi.add_apply, Pi.mul_apply]; ring
  have hlim : Tendsto Λ atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := X) (fun x hx => hΛd x (hsub hx))
      hΛ'i hΛi
  -- `Re Λ(x) ≤ 0` for `x ≥ X`
  have hreΛ : ∀ x ∈ Ici X, (y₁ x * conj (y x)).re ≤ 0 := by
    intro x hx
    have hsubx : Ioi x ⊆ Ioi X := Ioi_subset_Ioi hx
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hΛd t (Ici_subset_Ici.mpr hx ht))
      (hΛ'i.mono_set hsubx) hlim
    have hre : 0 ≤ (∫ t in Ioi x, Λ' t).re := by
      have := integral_re (hΛ'i.mono_set hsubx)
      simp only [RCLike.re_to_complex] at this
      rw [← this]
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht' : t ∈ Ici X := hsub (hsubx ht)
      simp only [hΛ']
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      have key : ∀ (W A B d : ℝ) (c : ℂ), ((W : ℂ) * ((A : ℂ) + (d : ℂ)⁻¹ * (c * (B : ℂ)))).re =
          W * (A + d⁻¹ * (c.re * B)) := by
        intro W A B d c
        rw [← Complex.ofReal_inv]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.mul_im]
        ring
      rw [key]
      have h1 := hcre t ht'
      have h2 : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
      have h3 := Real.exp_pos (-(a * t ^ 2 / (2 * d)))
      positivity
    rw [hI, zero_sub, Complex.neg_re] at hre
    have hΛx : (Λ x).re = W x * (y₁ x * conj (y x)).re := by
      simp only [hΛ]; rw [Complex.re_ofReal_mul]
    have hWx : 0 < W x := Real.exp_pos _
    nlinarith
  -- `|y|²` is antitone
  have hsq : AntitoneOn (fun x => ‖y x‖ ^ 2) (Ici X) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici X) (hyc.norm.pow 2)
    · intro x hx
      rw [interior_Ici] at hx
      have hn : HasDerivAt (fun t => y t * conj (y t)) (y₁ x * conj (y x) + y x * conj (y₁ x)) x :=
        (hy x (hsub hx)).mul (hy x (hsub hx)).star
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hn
      simp only [Function.comp_def, Complex.reCLM_apply] at hre
      refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).hasDerivWithinAt
      simp only [Pi.pow_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    · intro x hx
      rw [interior_Ici] at hx
      have h := hreΛ x (hsub hx)
      have : (y₁ x * conj (y x) + y x * conj (y₁ x)).re = 2 * (y₁ x * conj (y x)).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [this]; linarith
  intro x hx x' hx' hxx'
  have := hsq hx hx' hxx'
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

end Monotone

end ThermoBlowup
