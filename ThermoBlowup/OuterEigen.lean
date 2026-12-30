/-
# Lemma `outerrowsv4:C1`: the eigenvectors of `𝓛` are bounded beyond the reaction zone

For a real eigenvalue `λ` of the realized coupled operator `𝓛` with continuous coefficients, if
beyond a point `R > 0` with `aR² ≥ 4` the row sums are positive
(`|β| < λ - V` and `|γ| < λ - ρ`: the conditions `λ - μ + E - Ef ≥ c_J`, `λ - r - LE ≥ c_J` of the
paper), then the representatives of every eigenvector are bounded on `[R, ∞)`. The proof is the
paper's: the real and imaginary parts are real classical solutions of the cooperative system
(`coupled_fuel_classical`, `coupled_thermal_classical`); `(1, 1)` is a strict supersolution and
`(g, g)`, `g = e^{3ax²/8}`, a supersolution beyond `R`; membership in `L²(m)` gives points
`Rₙ ∈ [n, n + 1]` where `(|u|² + |v|²)m` is at most its integral there, so `(|u| + |v|)/g → 0`
along `Rₙ`; and `outer_bounded` concludes. Bounded functions lie in every Gaussian space.
-/
import ThermoBlowup.FuelClassical

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

section RealSystem

/-- From `y' = z`, `z' = w` on `(0, ∞)`: the `deriv` form used by the comparison principle. -/
lemma deriv_deriv_of_hasDerivAt {y z w : ℝ → ℝ} (hy : ∀ x, 0 < x → HasDerivAt y (z x) x)
    (hz : ∀ x, 0 < x → HasDerivAt z (w x) x) {x : ℝ} (hx : 0 < x) :
    deriv y x = z x ∧ DifferentiableAt ℝ (deriv y) x ∧ deriv (deriv y) x = w x := by
  have hev : deriv y =ᶠ[𝓝 x] z := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using (hy t ht).deriv
  have hd : HasDerivAt (deriv y) (w x) x := (hz x hx).congr_of_eventuallyEq hev
  exact ⟨(hy x hx).deriv, hd.differentiableAt, hd.deriv⟩

end RealSystem

section Assembly

variable {a ν : ℝ}

/-- The Gaussian barrier `g = e^{3ax²/8}`: `g' = (3a/4)xg`, `g'' = (3a/4 + 9a²x²/16)g`. -/
lemma expSq_derivs (a x : ℝ) :
    deriv (expSq (3 * a / 8)) x = 3 * a / 4 * x * expSq (3 * a / 8) x ∧
      deriv (deriv (expSq (3 * a / 8))) x =
        (3 * a / 4 + 9 * a ^ 2 / 16 * x ^ 2) * expSq (3 * a / 8) x := by
  have h1 : ∀ t, deriv (expSq (3 * a / 8)) t = 3 * a / 4 * t * expSq (3 * a / 8) t := fun t => by
    rw [(hasDerivAt_expSq _ t).deriv]; ring
  refine ⟨h1 x, ?_⟩
  have hf : deriv (expSq (3 * a / 8)) = fun t => 3 * a / 4 * t * expSq (3 * a / 8) t := funext h1
  rw [hf]
  have h : HasDerivAt (fun t => 3 * a / 4 * t * expSq (3 * a / 8) t)
      (3 * a / 4 * 1 * expSq (3 * a / 8) x + 3 * a / 4 * x * (2 * (3 * a / 8) * x * expSq (3 * a / 8) x)) x :=
    ((hasDerivAt_id x).const_mul (3 * a / 4)).mul (hasDerivAt_expSq (3 * a / 8) x)
  rw [h.deriv]
  ring

/-- **Lemma `outerrowsv4:C1` for the realized `𝓛`: eigenvectors are bounded beyond the reaction
zone.** -/
theorem coupled_eigen_bounded (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (hVc : Continuous Vm.f) (hβc : Continuous β.f) (hγc : Continuous γ.f) (hρc : Continuous ρ.f)
    (w : (ouDomain ha).prod (ouDomain ha)) (lam : ℝ)
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w =
      (lam : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    {R : ℝ} (hR : 0 < R) (hRa : 4 ≤ a * R ^ 2)
    (hrow₁ : ∀ x, R < x → |β.f x| < lam - Vm.f x) (hrow₂ : ∀ x, R < x → |γ.f x| < lam - ρ.f x) :
    ∃ A : ℝ, ∀ x, R ≤ x →
      ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ A ∧
        ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ A := by
  set W := (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) with hW
  have hν0 : 0 < ν := by linarith
  set u₁ : ouDomain ha := ⟨W.1, (Submodule.mem_prod.mp w.2).1⟩
  set u₂ : ouDomain ha := ⟨W.2, (Submodule.mem_prod.mp w.2).2⟩
  have hf1 := mem_formDomain_of_ouDomain ha u₁
  have hf2 := mem_formDomain_of_ouDomain ha u₂
  have hU1 : ∀ x, 0 < x → HasDerivAt (ouRep ha W.1) (ouRepD ha W.1 x) x :=
    (ouRep_domain ha u₁).2.2.1
  have hU2 : ∀ x, 0 < x → HasDerivAt (ouRep ha W.2) (ouRepD ha W.2 x) x :=
    (ouRep_domain ha u₂).2.2.1
  have hD1 := fun x (hx : 0 < x) => coupled_fuel_classical ha hν1 hν2 Vm β γ ρ hVc hβc w hw hx
  have hD2 := fun x (hx : 0 < x) => coupled_thermal_classical ha hν1 hν2 Vm β γ ρ hγc hρc w hw hx
  -- the barrier
  set g : ℝ → ℝ := expSq (3 * a / 8) with hg
  have hgpos : ∀ x, 0 < g x := fun x => expSq_pos _ x
  -- the sequence `Rₙ`
  set F : ℝ → ℝ := fun x => (‖ouRep ha W.1 (max x 0)‖ ^ 2 + ‖ouRep ha W.2 (max x 0)‖ ^ 2) *
    ouW a (max x 0) with hF
  have hFc : Continuous F := by
    have hm : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
    have hmI : ∀ x : ℝ, max x 0 ∈ Ici (0 : ℝ) := fun x => le_max_right x 0
    have c1 := (ouRep_spec ha hf1).1.comp_continuous hm hmI
    have c2 := (ouRep_spec ha hf2).1.comp_continuous hm hmI
    exact ((c1.norm.pow 2).add (c2.norm.pow 2)).mul ((continuous_ouW a).comp hm)
  have hint : Integrable (fun x => ‖ouRep ha W.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2) (ouMeasure a) := by
    have i1 := (Lp.memLp W.1).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have i2 := (Lp.memLp W.2).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at i1 i2
    refine (i1.add i2).congr ?_
    filter_upwards [(ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1] with x h1 h2
    simp only [Pi.add_apply]
    rw [h1, h2]
  have hFI : IntegrableOn F (Ioi 0) := by
    refine ((integrableOn_ouW_mul ha hint).congr_fun (fun x hx => ?_) measurableSet_Ioi)
    simp only [hF, max_eq_left (le_of_lt (mem_Ioi.mp hx))]; ring
  have hεt : Tendsto (fun n : ℕ => ∫ x in (n : ℝ)..(n + 1 : ℝ), F x) atTop (𝓝 0) := by
    have t1 := intervalIntegral_tendsto_integral_Ioi 0 hFI
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    have t0 := intervalIntegral_tendsto_integral_Ioi 0 hFI tendsto_natCast_atTop_atTop
    have := t1.sub t0
    rw [sub_self] at this
    refine this.congr fun n => ?_
    rw [intervalIntegral.integral_interval_sub_left
      (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)]
  choose xs hxs hFx using fun n : ℕ => exists_le_interval_integral (α := (n : ℝ)) hFc
  have hxs0 : ∀ n, 0 ≤ xs n := fun n => le_trans (Nat.cast_nonneg n) (hxs n).1
  have hxsT : Tendsto xs atTop atTop :=
    tendsto_atTop_mono (fun n => (hxs n).1) tendsto_natCast_atTop_atTop
  have hratio : ∀ x, 0 ≤ x → (‖ouRep ha W.1 x‖ + ‖ouRep ha W.2 x‖) / g x ≤ √(2 * F x) := by
    intro x hx
    rw [Real.le_sqrt (div_nonneg (by positivity) (hgpos x).le) (by
      simp only [hF]; have := ouW_pos a (max x 0); positivity)]
    simp only [hF, max_eq_left hx]
    have hg2 : (ouW a x) * g x ^ 2 ≥ 1 := by
      rw [show g x ^ 2 = g x * g x from sq (g x), hg, ouW_eq_exp]
      unfold expSq
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [sq_nonneg x, ha.le])
    have hS : (‖ouRep ha W.1 x‖ + ‖ouRep ha W.2 x‖) ^ 2 ≤
        2 * (‖ouRep ha W.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ouRep ha W.1 x‖ - ‖ouRep ha W.2 x‖)]
    rw [div_pow, div_le_iff₀ (by have := hgpos x; positivity)]
    have hQ : 0 ≤ ‖ouRep ha W.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2 := by positivity
    nlinarith
  have hlimN : Tendsto (fun n => (‖ouRep ha W.1 (xs n)‖ + ‖ouRep ha W.2 (xs n)‖) / g (xs n)) atTop
      (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => √(2 * ∫ x in (n : ℝ)..(n + 1 : ℝ), F x)) atTop (𝓝 0) := by
      have h2 := hεt.const_mul 2
      rw [mul_zero] at h2
      have := (Real.continuous_sqrt.tendsto 0).comp h2
      rwa [Real.sqrt_zero] at this
    refine squeeze_zero (fun n => div_nonneg (by positivity) (hgpos _).le) (fun n => ?_) hs
    exact (hratio (xs n) (hxs0 n)).trans (Real.sqrt_le_sqrt (by linarith [hFx n]))
  -- the real systems for `L = Re, Im`
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) →
      (∀ z, |L z| ≤ ‖z‖) → ∃ A : ℝ, ∀ x, R ≤ x →
        |L (ouRep ha W.1 x)| ≤ A ∧ |L (ouRep ha W.2 x)| ≤ A := by
    intro L hL hL1
    set y₁ := fun x => L (ouRep ha W.1 x)
    set y₂ := fun x => L (ouRep ha W.2 x)
    set z₁ := fun x => L (ouRepD ha W.1 x)
    set z₂ := fun x => L (ouRepD ha W.2 x)
    have hy₁ : ∀ x, 0 < x → HasDerivAt y₁ (z₁ x) x := fun x hx => comp_hasDerivAt L (hU1 x hx)
    have hy₂ : ∀ x, 0 < x → HasDerivAt y₂ (z₂ x) x := fun x hx => comp_hasDerivAt L (hU2 x hx)
    have hz₁ : ∀ x, 0 < x → HasDerivAt z₁ (ν⁻¹ * (a * x * z₁ x + lam * y₁ x - β.f x * y₂ x -
        Vm.f x * y₁ x)) x := by
      intro x hx
      refine (comp_hasDerivAt L (hD1 x hx)).congr_deriv ?_
      have e : (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha W.1 x + ((lam : ℂ) * ouRep ha W.1 x -
          (β.f x : ℂ) * ouRep ha W.2 x) - (Vm.f x : ℂ) * ouRep ha W.1 x) =
          ((ν⁻¹ : ℝ) : ℂ) * (((a * x : ℝ) : ℂ) * ouRepD ha W.1 x + (lam : ℂ) * ouRep ha W.1 x +
            ((-β.f x : ℝ) : ℂ) * ouRep ha W.2 x + ((-Vm.f x : ℝ) : ℂ) * ouRep ha W.1 x) := by
        push_cast; ring
      rw [e, hL, map_add, map_add, map_add, hL, hL, hL, hL]
      simp only [y₁, y₂, z₁]
      ring
    have hz₂ : ∀ x, 0 < x → HasDerivAt z₂ (a * x * z₂ x + lam * y₂ x - γ.f x * y₁ x -
        ρ.f x * y₂ x) x := by
      intro x hx
      refine (comp_hasDerivAt L (hD2 x hx)).congr_deriv ?_
      have e : ((a * x : ℝ) : ℂ) * ouRepD ha W.2 x + ((lam : ℂ) * ouRep ha W.2 x -
          (γ.f x : ℂ) * ouRep ha W.1 x - (ρ.f x : ℂ) * ouRep ha W.2 x) =
          ((a * x : ℝ) : ℂ) * ouRepD ha W.2 x + (lam : ℂ) * ouRep ha W.2 x +
            ((-γ.f x : ℝ) : ℂ) * ouRep ha W.1 x + ((-ρ.f x : ℝ) : ℂ) * ouRep ha W.2 x := by
        push_cast; ring
      rw [e, map_add, map_add, map_add, hL, hL, hL, hL]
      simp only [y₁, y₂, z₂]
      ring
    have hR2 : 0 < R / 2 := by linarith
    have hsubU : Ici R ⊆ Ioi (R / 2) := fun x hx => by
      rw [mem_Ici] at hx; rw [mem_Ioi]; linarith
    have hpos : ∀ x ∈ Ioi (R / 2), 0 < x := fun x hx => by rw [mem_Ioi] at hx; linarith
    have hposR : ∀ x ∈ Ioi R, 0 < x := fun x hx => by rw [mem_Ioi] at hx; linarith
    obtain hgd := expSq_derivs a
    refine ⟨|y₁ R| + |y₂ R|, fun x hx => ?_⟩
    have hb := outer_bounded (R := R) (A := |y₁ R| + |y₂ R|) (y₁ := y₁) (y₂ := y₂)
      (b₁ := fun x => -(a * x) / ν) (b₂ := fun x => -(a * x))
      (c₁ := fun x => (lam - Vm.f x) / ν) (c₂ := fun x => lam - ρ.f x)
      (e₁ := fun x => β.f x / ν) (e₂ := fun x => γ.f x)
      (d₁ := fun x => |β.f x| / ν) (d₂ := fun x => |γ.f x|) (g := g) (U := Ioi (R / 2))
      (by positivity) isOpen_Ioi hsubU
      (fun x hx => (hy₁ x (hpos x hx)).differentiableAt)
      (fun x hx => (deriv_deriv_of_hasDerivAt hy₁ hz₁ (hposR x hx)).2.1)
      (fun x hx => (hy₂ x (hpos x hx)).differentiableAt)
      (fun x hx => (deriv_deriv_of_hasDerivAt hy₂ hz₂ (hposR x hx)).2.1)
      (fun x _ => (hasDerivAt_expSq _ x).differentiableAt)
      (fun x _ => by
        have hf : deriv g = fun t => 3 * a / 4 * t * expSq (3 * a / 8) t :=
          funext fun t => (hgd t).1
        rw [hf]; exact ((differentiableAt_id.const_mul _).mul (hasDerivAt_expSq _ x).differentiableAt))
      (fun x hx => by
        obtain ⟨d1, -, d2⟩ := deriv_deriv_of_hasDerivAt hy₁ hz₁ (hposR x hx)
        rw [d1, d2]; field_simp; ring)
      (fun x hx => by
        obtain ⟨d1, -, d2⟩ := deriv_deriv_of_hasDerivAt hy₂ hz₂ (hposR x hx)
        rw [d1, d2]; ring)
      (fun x _ => by rw [abs_div, abs_of_pos hν0])
      (fun x _ => le_refl _)
      (fun x hx => div_lt_div_of_pos_right (hrow₁ x hx) hν0)
      (fun x hx => hrow₂ x hx)
      (fun x _ => hgpos x)
      (fun x hx => by
        obtain ⟨g1, g2⟩ := hgd x
        rw [g1, g2]
        have hxR : R < x := hx
        have hax : 4 ≤ a * x ^ 2 := le_trans hRa
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hxR.le 2) ha.le)
        have hr := hrow₁ x hxR
        have hβ0 := abs_nonneg (β.f x)
        have hgx := hgpos x
        have hνinv : 1 ≤ ν⁻¹ := one_le_inv₀ hν0 |>.mpr hν2
        have e : (3 * a / 4 + 9 * a ^ 2 / 16 * x ^ 2) * g x + -(a * x) / ν * (3 * a / 4 * x * g x) -
            (lam - Vm.f x) / ν * g x + |β.f x| / ν * g x =
            g x * ((3 * a / 4 + 9 * a ^ 2 / 16 * x ^ 2) - 3 * a ^ 2 * x ^ 2 / 4 * ν⁻¹ -
              (lam - Vm.f x - |β.f x|) * ν⁻¹) := by
          field_simp; ring
        rw [e]
        refine mul_nonpos_of_nonneg_of_nonpos hgx.le ?_
        have h1 : 3 * a ^ 2 * x ^ 2 / 4 ≤ 3 * a ^ 2 * x ^ 2 / 4 * ν⁻¹ :=
          le_mul_of_one_le_right (by positivity) hνinv
        have h2 : 0 ≤ (lam - Vm.f x - |β.f x|) * ν⁻¹ := mul_nonneg (by linarith) (by positivity)
        nlinarith)
      (fun x hx => by
        obtain ⟨g1, g2⟩ := hgd x
        rw [g1, g2]
        have hxR : R < x := hx
        have hax : 4 ≤ a * x ^ 2 := le_trans hRa
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hxR.le 2) ha.le)
        have hr := hrow₂ x hxR
        have hgx := hgpos x
        have e : (3 * a / 4 + 9 * a ^ 2 / 16 * x ^ 2) * g x + -(a * x) * (3 * a / 4 * x * g x) -
            (lam - ρ.f x) * g x + |γ.f x| * g x =
            g x * ((3 * a / 4 - 3 * a ^ 2 / 16 * x ^ 2) - (lam - ρ.f x - |γ.f x|)) := by ring
        rw [e]
        refine mul_nonpos_of_nonneg_of_nonpos hgx.le ?_
        nlinarith)
      (by linarith [abs_nonneg (y₂ R)]) (by linarith [abs_nonneg (y₁ R)])
      hxsT (squeeze_zero (fun n => div_nonneg (by positivity) (hgpos _).le)
        (fun n => div_le_div_of_nonneg_right (add_le_add (hL1 _) (hL1 _)) (hgpos _).le) hlimN)
      x hx
    exact hb
  obtain ⟨A₁, hA₁⟩ := key Complex.reCLM reCLM_ofReal_mul (fun z => by
    rw [Complex.reCLM_apply]; exact Complex.abs_re_le_norm z)
  obtain ⟨A₂, hA₂⟩ := key Complex.imCLM imCLM_ofReal_mul (fun z => by
    rw [Complex.imCLM_apply]; exact Complex.abs_im_le_norm z)
  refine ⟨A₁ + A₂, fun x hx => ⟨?_, ?_⟩⟩
  · have h1 := (hA₁ x hx).1
    have h2 := (hA₂ x hx).1
    rw [Complex.reCLM_apply] at h1
    rw [Complex.imCLM_apply] at h2
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h1 h2)
  · have h1 := (hA₁ x hx).2
    have h2 := (hA₂ x hx).2
    rw [Complex.reCLM_apply] at h1
    rw [Complex.imCLM_apply] at h2
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h1 h2)

/-- **Membership in every Gaussian space**: under the hypotheses of `coupled_eigen_bounded`, the
representatives of the eigenvector lie in `L²(m_b)` for every `b > 0` (the identification of the
eigenmodes in the nearby Gaussian realizations). -/
theorem coupled_eigen_memLp (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (hVc : Continuous Vm.f) (hβc : Continuous β.f) (hγc : Continuous γ.f) (hρc : Continuous ρ.f)
    (w : (ouDomain ha).prod (ouDomain ha)) (lam : ℝ)
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w =
      (lam : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    {R : ℝ} (hR : 0 < R) (hRa : 4 ≤ a * R ^ 2)
    (hrow₁ : ∀ x, R < x → |β.f x| < lam - Vm.f x) (hrow₂ : ∀ x, R < x → |γ.f x| < lam - ρ.f x)
    {b : ℝ} (hb : 0 < b) :
    MemLp (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1) 2 (ouMeasure b) ∧
      MemLp (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2) 2 (ouMeasure b) := by
  obtain ⟨A, hA⟩ := coupled_eigen_bounded ha hν1 hν2 Vm β γ ρ hVc hβc hγc hρc w lam hw hR hRa
    hrow₁ hrow₂
  have := isFiniteMeasure_ouMeasure hb
  have hmem : ∀ (y : Lp ℂ 2 (ouMeasure a)), y ∈ formDomain ha →
      (∀ x, R ≤ x → ‖ouRep ha y x‖ ≤ A) → MemLp (ouRep ha y) 2 (ouMeasure b) := by
    intro y hy hyA
    have hc := (ouRep_spec ha hy).1
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
      (hc.mono Icc_subset_Ici_self)
    have hmeas : AEStronglyMeasurable (ouRep ha y) (ouMeasure b) :=
      ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
        (ouMeasure_ac' b)
    refine MemLp.of_bound hmeas (max A C) (ae_ouMeasure_of_pos fun x hx => ?_)
    rcases le_total x R with h | h
    · exact (hC x ⟨hx.le, h⟩).trans (le_max_right _ _)
    · exact (hyA x h).trans (le_max_left _ _)
  exact ⟨hmem _ (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp w.2).1⟩)
      fun x hx => (hA x hx).1,
    hmem _ (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩)
      fun x hx => (hA x hx).2⟩

end Assembly

end ThermoBlowup
