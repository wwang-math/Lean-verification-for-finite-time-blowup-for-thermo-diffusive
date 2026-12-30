/-
# Theorem `ampv4:theorem`: the core trace estimate `ampv4:coretrace`

On the core `0 ≤ x ≤ X` (`aX² ≤ 1/2`), Gaussian weights are comparable to one. For a classical
Neumann solution of `νy'' - axy' = g` (`y'(0) = 0`) the flux identity
`m_ν(x)y'(x) = ν⁻¹∫₀^x m_νg` (`m_ν = e^{-ax²/(2ν)}`) bounds `y'` on the core by `∫₀^X|g|`, and a point
`x_*` of the core where `|y|²` is at most its average gives
`|y(0)| ≤ (X⁻¹∫₀^X|y|²)^{1/2} + Xe^{aX²/(2ν)}ν⁻¹(X∫₀^X|g|²)^{1/2}` (`trace_scalar`).

For the coupled operator `𝓛`, if `(𝓛 - λ)U = H` with `U ∈ D(𝓛)`, `H_u` in the form domain, and
the potential `V` and the coupling `B` bounded by `1` on the core, the continuous representative
of `U_u` is a classical solution with `g = λÛ_u + Ĥ_u - BÛ_v - VÛ_u` (`coupled_fuel_classical_forced`),
and the estimate becomes `|Û_u(0)| ≤ N(a)(1 + |λ|)(‖U‖ + ‖H‖)` (`coupled_trace`): equation
`ampv4:coretrace`, with no point evaluation on arbitrary `X²` vectors.

`eq_at_zero_of_ae`: the continuous representative takes the limiting value of any a.e. version
that converges at `0` (used for `G_u(0) = βν`).
-/
import ThermoBlowup.AmpScale

open MeasureTheory Set Filter Topology Complex Metric

namespace ThermoBlowup

/-! ### Elementary interval estimates -/

/-- Cauchy–Schwarz on an interval: `(∫₀^X|f|)² ≤ X∫₀^X|f|²`. -/
lemma interval_cs_norm {f : ℝ → ℂ} {X : ℝ} (hX : 0 ≤ X) (hf : ContinuousOn f (Icc 0 X)) :
    (∫ x in (0 : ℝ)..X, ‖f x‖) ^ 2 ≤ X * ∫ x in (0 : ℝ)..X, ‖f x‖ ^ 2 := by
  have h1 : IntervalIntegrable (fun x => ‖f x‖) volume 0 X :=
    hf.norm.intervalIntegrable_of_Icc hX
  have h2 : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume 0 X :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc hX
  have key : ∀ t : ℝ, 0 ≤ X * (t * t) + (-2 * ∫ x in (0 : ℝ)..X, ‖f x‖) * t +
      ∫ x in (0 : ℝ)..X, ‖f x‖ ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..X, (‖f x‖ - t) ^ 2 :=
      intervalIntegral.integral_nonneg hX fun x _ => sq_nonneg _
    have e1 : (fun x => (‖f x‖ - t) ^ 2) = fun x => (‖f x‖ ^ 2 - 2 * t * ‖f x‖) + t ^ 2 := by
      funext x; ring
    rw [e1, intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn
    nlinarith [hnn]
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

/-- A point of `[0, X]` where `|y|²` is at most its average. -/
lemma exists_sq_le_avg {y : ℝ → ℂ} {X : ℝ} (hX : 0 < X) (hy : ContinuousOn y (Icc 0 X)) :
    ∃ x ∈ Icc 0 X, X * ‖y x‖ ^ 2 ≤ ∫ t in (0 : ℝ)..X, ‖y t‖ ^ 2 := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hX.le) (hy.norm.pow 2)
  refine ⟨x, hx, ?_⟩
  have h : ∫ t in (0 : ℝ)..X, ‖y x‖ ^ 2 ≤ ∫ t in (0 : ℝ)..X, ‖y t‖ ^ 2 :=
    intervalIntegral.integral_mono_on hX.le intervalIntegrable_const
      ((hy.norm.pow 2).intervalIntegrable_of_Icc hX.le) fun t ht => hmin ht
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  exact h

/-- **The flux identity on the core**: for a classical Neumann solution of `νy'' - axy' = g`,
`m_ν(x)y'(x) = ν⁻¹∫₀^x m_νg`, `m_ν = e^{-ax²/(2ν)}`. -/
lemma core_flux {a ν X : ℝ} (hν : 0 < ν) {y' g : ℝ → ℂ} (hy' : ContinuousOn y' (Icc 0 X))
    (hg : ContinuousOn g (Icc 0 X)) (h0 : y' 0 = 0)
    (hd' : ∀ x ∈ Ioo 0 X, HasDerivAt y' ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y' x + g x)) x)
    {x : ℝ} (hx : x ∈ Icc 0 X) :
    ((Real.exp (-(a * x ^ 2 / (2 * ν))) : ℝ) : ℂ) * y' x =
      (ν : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, ((Real.exp (-(a * t ^ 2 / (2 * ν))) : ℝ) : ℂ) * g t := by
  have hsub : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc_right hx.2
  have hmc : Continuous (fun t : ℝ => ((Real.exp (-(a * t ^ 2 / (2 * ν))) : ℝ) : ℂ)) := by
    fun_prop
  have hFc : ContinuousOn (fun t => ((Real.exp (-(a * t ^ 2 / (2 * ν))) : ℝ) : ℂ) * y' t)
      (Icc 0 x) := hmc.continuousOn.mul (hy'.mono hsub)
  have hfi : IntervalIntegrable (fun t => (ν : ℂ)⁻¹ *
      (((Real.exp (-(a * t ^ 2 / (2 * ν))) : ℝ) : ℂ) * g t)) volume 0 x :=
    (continuousOn_const.mul (hmc.continuousOn.mul (hg.mono hsub))).intervalIntegrable_of_Icc hx.1
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt
      (fun t => ((Real.exp (-(a * t ^ 2 / (2 * ν))) : ℝ) : ℂ) * y' t)
      ((ν : ℂ)⁻¹ * (((Real.exp (-(a * t ^ 2 / (2 * ν))) : ℝ) : ℂ) * g t)) t := by
    intro t ht
    have hq : HasDerivAt (fun s : ℝ => -(a * s ^ 2 / (2 * ν))) (-(a * t / ν)) t := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert ((h2.const_mul a).div_const (2 * ν)).neg using 1
      field_simp
    have hm : HasDerivAt (fun s : ℝ => ((Real.exp (-(a * s ^ 2 / (2 * ν))) : ℝ) : ℂ))
        ((Real.exp (-(a * t ^ 2 / (2 * ν))) * (-(a * t / ν)) : ℝ) : ℂ) t := hq.exp.ofReal_comp
    have hy := hd' t ⟨ht.1, ht.2.trans_le hx.2⟩
    refine (hm.mul hy).congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    push_cast
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hFc hderiv hfi
  rw [intervalIntegral.integral_const_mul] at h
  rw [h, h0, mul_zero, sub_zero]

/-- **The scalar core trace estimate**: for a classical Neumann solution of `νy'' - axy' = g` on
`[0, X]`, `|y(0)| ≤ (X⁻¹∫₀^X|y|²)^{1/2} + Xe^{aX²/(2ν)}ν⁻¹(X∫₀^X|g|²)^{1/2}`. -/
theorem trace_scalar {a ν X : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) (hX : 0 < X)
    {y y' g : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 X)) (hy' : ContinuousOn y' (Icc 0 X))
    (hg : ContinuousOn g (Icc 0 X)) (h0 : y' 0 = 0)
    (hd : ∀ x ∈ Ioo 0 X, HasDerivAt y (y' x) x)
    (hd' : ∀ x ∈ Ioo 0 X, HasDerivAt y' ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y' x + g x)) x) :
    ‖y 0‖ ≤ Real.sqrt ((∫ x in (0 : ℝ)..X, ‖y x‖ ^ 2) / X) +
      X * Real.exp (a * X ^ 2 / (2 * ν)) / ν *
        Real.sqrt (X * ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2) := by
  set Ig := ∫ x in (0 : ℝ)..X, ‖g x‖ with hIg
  have hIg0 : 0 ≤ Ig := intervalIntegral.integral_nonneg hX.le fun x _ => norm_nonneg _
  set K := Real.exp (a * X ^ 2 / (2 * ν)) / ν with hK
  have hK0 : 0 ≤ K := by positivity
  -- `|y'| ≤ K∫|g|` on the core
  have hy'b : ∀ x ∈ Icc 0 X, ‖y' x‖ ≤ K * Ig := by
    intro x hx
    have h := core_flux hν hy' hg h0 hd' hx
    have hm0 : 0 < Real.exp (-(a * x ^ 2 / (2 * ν))) := Real.exp_pos _
    have hn := congrArg norm h
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν] at hn
    have hI : ‖∫ t in (0 : ℝ)..x, ((Real.exp (-(a * t ^ 2 / (2 * ν))) : ℝ) : ℂ) * g t‖ ≤ Ig := by
      refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
      have hsub : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc_right hx.2
      calc ∫ t in (0 : ℝ)..x, ‖((Real.exp (-(a * t ^ 2 / (2 * ν))) : ℝ) : ℂ) * g t‖
          ≤ ∫ t in (0 : ℝ)..x, ‖g t‖ := by
            refine intervalIntegral.integral_mono_on hx.1
              (((Continuous.continuousOn (by fun_prop)).mul (hg.mono hsub)).norm.intervalIntegrable_of_Icc hx.1)
              ((hg.mono hsub).norm.intervalIntegrable_of_Icc hx.1) fun t _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            have : Real.exp (-(a * t ^ 2 / (2 * ν))) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ a * t ^ 2 / (2 * ν) := by positivity
              linarith
            exact mul_le_of_le_one_left (norm_nonneg _) this
        _ ≤ Ig := by
            rw [hIg]
            refine intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
              (Eventually.of_forall fun t => norm_nonneg _)
              (hg.norm.intervalIntegrable_of_Icc hX.le)
    have hexp : Real.exp (-(a * x ^ 2 / (2 * ν))) * Real.exp (a * X ^ 2 / (2 * ν)) ≥ 1 := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have : a * x ^ 2 ≤ a * X ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1 hx.2 2) ha
      have h2 : a * x ^ 2 / (2 * ν) ≤ a * X ^ 2 / (2 * ν) :=
        div_le_div_of_nonneg_right this (by positivity)
      linarith
    have h1 : Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y' x‖ ≤ ν⁻¹ * Ig := by
      rw [hn]; exact mul_le_mul_of_nonneg_left hI (by positivity)
    have h2 : ‖y' x‖ ≤ Real.exp (a * X ^ 2 / (2 * ν)) *
        (Real.exp (-(a * x ^ 2 / (2 * ν))) * ‖y' x‖) := by
      calc ‖y' x‖ = 1 * ‖y' x‖ := (one_mul _).symm
        _ ≤ (Real.exp (-(a * x ^ 2 / (2 * ν))) * Real.exp (a * X ^ 2 / (2 * ν))) * ‖y' x‖ :=
            mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ = _ := by ring
    calc ‖y' x‖ ≤ Real.exp (a * X ^ 2 / (2 * ν)) * (ν⁻¹ * Ig) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      _ = K * Ig := by rw [hK]; ring
  -- the average point
  obtain ⟨xs, hxs, hxsb⟩ := exists_sq_le_avg hX hy
  have hys : ‖y xs‖ ≤ Real.sqrt ((∫ x in (0 : ℝ)..X, ‖y x‖ ^ 2) / X) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hX]; linarith
  -- `y(0) = y(x*) - ∫₀^{x*} y'`
  have hsub : Icc 0 xs ⊆ Icc 0 X := Icc_subset_Icc_right hxs.2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxs.1 (hy.mono hsub)
    (fun t ht => hd t ⟨ht.1, ht.2.trans_le hxs.2⟩)
    ((hy'.mono hsub).intervalIntegrable_of_Icc hxs.1)
  have hint : ‖∫ t in (0 : ℝ)..xs, y' t‖ ≤ X * (K * Ig) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := xs)
      (C := K * Ig) (f := y') fun t ht => by
        rw [uIoc_of_le hxs.1] at ht
        exact hy'b t ⟨ht.1.le, ht.2.trans hxs.2⟩
    rw [sub_zero, abs_of_nonneg hxs.1] at h
    have hKI : 0 ≤ K * Ig := by positivity
    calc ‖∫ t in (0 : ℝ)..xs, y' t‖ ≤ K * Ig * xs := h
      _ ≤ K * Ig * X := mul_le_mul_of_nonneg_left hxs.2 hKI
      _ = X * (K * Ig) := by ring
  have hy0 : ‖y 0‖ ≤ ‖y xs‖ + X * (K * Ig) := by
    have e : y 0 = y xs - ∫ t in (0 : ℝ)..xs, y' t := by rw [hFTC]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hint)
  -- Cauchy–Schwarz for `∫|g|`
  have hcs : Ig ≤ Real.sqrt (X * ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    exact interval_cs_norm hX.le hg
  calc ‖y 0‖ ≤ ‖y xs‖ + X * (K * Ig) := hy0
    _ ≤ Real.sqrt ((∫ x in (0 : ℝ)..X, ‖y x‖ ^ 2) / X) +
        X * (K * Real.sqrt (X * ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2)) := by
        gcongr
    _ = _ := by rw [hK]; ring

/-! ### Continuous representatives -/

section Rep

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The value at `0` of the continuous representative**: if `F` is continuous on `[0, ∞)`, agrees
a.e. with `g` on `(0, ∞)`, and `|g(x) - L| ≤ Cx²` near `0`, then `F(0) = L`. -/
lemma eq_at_zero_of_ae {F g : ℝ → ℂ} {L : ℂ} {C δ : ℝ} (hF : ContinuousOn F (Ici 0))
    (hδ : 0 < δ) (hae : F =ᵐ[volume.restrict (Ioi 0)] g)
    (hg : ∀ x ∈ Ioo 0 δ, ‖g x - L‖ ≤ C * x ^ 2) : F 0 = L := by
  by_contra hne
  have hε : 0 < ‖F 0 - L‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hc := hF 0 (mem_Ici.mpr le_rfl)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ₁, hδ₁, hc⟩ := hc (‖F 0 - L‖ / 2) (by linarith)
  have hC1 : 0 < |C| + 1 := by positivity
  set r := min (min δ δ₁) (min 1 (‖F 0 - L‖ / (2 * (|C| + 1)))) with hr
  have hr0 : 0 < r := lt_min (lt_min hδ hδ₁) (lt_min one_pos (by positivity))
  have hpos : volume (Ioo (0 : ℝ) r) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr hr0).ne'
  have h1 : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) r)), F x = g x :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae
  have h2 : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) r)), x ∈ Ioo (0 : ℝ) r :=
    ae_restrict_mem measurableSet_Ioo
  have : (ae (volume.restrict (Ioo (0 : ℝ) r))).NeBot := ae_restrict_neBot.mpr hpos
  obtain ⟨x, hFx, hx⟩ := (h1.and h2).exists
  have hxr : x < r := hx.2
  have hxδ : x < δ := lt_of_lt_of_le hxr ((min_le_left _ _).trans (min_le_left _ _))
  have hxδ₁ : x < δ₁ := lt_of_lt_of_le hxr ((min_le_left _ _).trans (min_le_right _ _))
  have hx1 : x < 1 := lt_of_lt_of_le hxr ((min_le_right _ _).trans (min_le_left _ _))
  have hxε : x < ‖F 0 - L‖ / (2 * (|C| + 1)) :=
    lt_of_lt_of_le hxr ((min_le_right _ _).trans (min_le_right _ _))
  have hd : dist (F x) (F 0) < ‖F 0 - L‖ / 2 := by
    refine hc (mem_Ici.mpr hx.1.le) ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hxδ₁
  have hgx := hg x ⟨hx.1, hxδ⟩
  have hCx : C * x ^ 2 ≤ |C| * x := by
    have h1 : C * x ^ 2 ≤ |C| * x ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg x)
    have h2 : |C| * x ^ 2 ≤ |C| * x := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
      nlinarith [hx.1]
    linarith
  have hCx2 : |C| * x < ‖F 0 - L‖ / 2 := by
    have : (|C| + 1) * x < ‖F 0 - L‖ / 2 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|C| + 1))] at hxε
      linarith
    nlinarith [hx.1]
  have htri : ‖F 0 - L‖ ≤ dist (F x) (F 0) + ‖g x - L‖ := by
    rw [dist_comm, dist_eq_norm, ← hFx]
    calc ‖F 0 - L‖ = ‖(F 0 - F x) + (F x - L)‖ := by congr 1; ring
      _ ≤ ‖F 0 - F x‖ + ‖F x - L‖ := norm_add_le _ _
  linarith

/-- `∫₀^X|ŷ|² ≤ e^{aX²/2}‖u‖²` for the continuous representative of a form-domain element. -/
lemma interval_sq_ouRep_le (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) {X : ℝ} (hX : 0 ≤ X) :
    ∫ x in (0 : ℝ)..X, ‖ouRep ha u x‖ ^ 2 ≤ Real.exp (a * X ^ 2 / 2) * ‖u‖ ^ 2 := by
  obtain ⟨hc, hae, -, -⟩ := ouRep_spec ha hu
  have hint : Integrable (fun x => ‖ouRep ha u x‖ ^ 2) (ouMeasure a) := by
    have hm : MemLp (ouRep ha u) 2 (ouMeasure a) := (Lp.memLp u).ae_eq hae
    have := hm.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.rpow_two] using this
  have hI : IntegrableOn (fun x => ouW a x * ‖ouRep ha u x‖ ^ 2) (Ioi 0) :=
    integrableOn_ouW_mul ha hint
  rw [norm_sq_eq_integral_ouRep ha hu, integral_ouMeasure_real a (fun x => ‖ouRep ha u x‖ ^ 2),
    intervalIntegral.integral_of_le hX]
  have h1 : ∫ x in Ioc 0 X, ‖ouRep ha u x‖ ^ 2 ≤
      ∫ x in Ioc 0 X, Real.exp (a * X ^ 2 / 2) * (ouW a x * ‖ouRep ha u x‖ ^ 2) := by
    refine setIntegral_mono_on ?_ ((hI.mono_set Ioc_subset_Ioi_self).const_mul _)
      measurableSet_Ioc fun x hx => ?_
    · exact (((hc.mono Icc_subset_Ici_self).norm.pow 2).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    · have hw : 1 ≤ Real.exp (a * X ^ 2 / 2) * ouW a x := by
        unfold ouW; rw [← Real.exp_add]; apply Real.one_le_exp
        have : a * x ^ 2 ≤ a * X ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 2) ha.le
        linarith
      calc ‖ouRep ha u x‖ ^ 2 = 1 * ‖ouRep ha u x‖ ^ 2 := (one_mul _).symm
        _ ≤ (Real.exp (a * X ^ 2 / 2) * ouW a x) * ‖ouRep ha u x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = _ := by ring
  have h2 : ∫ x in Ioc 0 X, ouW a x * ‖ouRep ha u x‖ ^ 2 ≤
      ∫ x in Ioi 0, ouW a x * ‖ouRep ha u x‖ ^ 2 :=
    setIntegral_mono_set hI (ae_of_all _ fun x => mul_nonneg (ouW_pos _ _).le (sq_nonneg _))
      (ae_of_all _ fun x hx => hx.1)
  rw [MeasureTheory.integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

end Rep

/-! ### The coupled operator -/

section Coupled

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The fuel component of a solution of `(𝓛 - λ)U = H` is classical**: if `H_u` is in the form
domain and `V, B` are continuous, then `νÛ_u'' - axÛ_u' + VÛ_u = λÛ_u + Ĥ_u - BÛ_v` on `(0, ∞)`. -/
theorem coupled_fuel_classical_forced (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) (hVc : Continuous Vm.f) (hβc : Continuous β.f)
    (w : (ouDomain ha).prod (ouDomain ha)) {lam : ℂ} {H : 𝓗 × 𝓗} (hH : H.1 ∈ formDomain ha)
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w = lam • (w : 𝓗 × 𝓗) + H) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ouRepD ha (w : 𝓗 × 𝓗).1)
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha (w : 𝓗 × 𝓗).1 x +
        (lam * ouRep ha (w : 𝓗 × 𝓗).1 x + ouRep ha H.1 x -
          (β.f x : ℂ) * ouRep ha (w : 𝓗 × 𝓗).2 x) -
        (Vm.f x : ℂ) * ouRep ha (w : 𝓗 × 𝓗).1 x)) x := by
  set W := (w : 𝓗 × 𝓗) with hW
  set u : ouDomain ha := ⟨W.1, (Submodule.mem_prod.mp w.2).1⟩ with hu
  have h1 := congrArg Prod.fst hw
  simp only [coupledOp, blockOp, Prod.fst_add, couplingOp_apply, Prod.smul_fst] at h1
  have hT : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = lam • W.1 + H.1 - β.op W.2 := by
    rw [← h1]; abel
  have hf1 := mem_formDomain_of_ouDomain ha u
  have hf2 := mem_formDomain_of_ouDomain ha ⟨W.2, (Submodule.mem_prod.mp w.2).2⟩
  have hae : (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun t => lam * ouRep ha W.1 t + ouRep ha H.1 t - (β.f t : ℂ) * ouRep ha W.2 t := by
    rw [hT]
    filter_upwards [Lp.coeFn_sub (lam • W.1 + H.1) (β.op W.2), Lp.coeFn_add (lam • W.1) H.1,
      Lp.coeFn_smul lam W.1, β.op_ae W.2, (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1,
      (ouRep_spec ha hH).2.1] with t e1 e2 e3 e4 e5 e6 e7
    rw [e1, Pi.sub_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, smul_eq_mul, e5, e6, e7]
  have hfc : ContinuousOn (fun t => lam * ouRep ha W.1 t + ouRep ha H.1 t -
      (β.f t : ℂ) * ouRep ha W.2 t) (Ici 0) :=
    ((continuousOn_const.mul (ouRep_spec ha hf1).1).add (ouRep_spec ha hH).1).sub
      ((Complex.continuous_ofReal.comp hβc).continuousOn.mul (ouRep_spec ha hf2).1)
  exact commonOp_classical_ae ha hν1 hν2 Vm.meas Vm.K0 Vm.bound hVc u hfc hae hx

/-- `e^t ≤ 2` for `t ≤ 1/2`. -/
lemma exp_le_two_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : Real.exp t ≤ 2 := by
  have h1 : Real.exp t ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr ht
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos (1 / 2)
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **The core trace estimate `ampv4:coretrace` for the coupled operator**: if `(𝓛 - λ)U = H` with
`U ∈ D(𝓛)`, `H_u` in the form domain, and `|V|, |B| ≤ 1` on the core `[0, 1/(a + 1)]`, then
`|Û_u(0)| ≤ 14(a + 1)(|λ| + 2)(‖U‖ + ‖H‖)`. -/
theorem coupled_trace (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) (hVc : Continuous Vm.f) (hβc : Continuous β.f)
    (hVb : ∀ x ∈ Icc (0 : ℝ) (1 / (a + 1)), |Vm.f x| ≤ 1)
    (hβb : ∀ x ∈ Icc (0 : ℝ) (1 / (a + 1)), |β.f x| ≤ 1)
    (w : (ouDomain ha).prod (ouDomain ha)) {lam : ℂ} {H : 𝓗 × 𝓗} (hH : H.1 ∈ formDomain ha)
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w = lam • (w : 𝓗 × 𝓗) + H) :
    ‖ouRep ha (w : 𝓗 × 𝓗).1 0‖ ≤ 14 * (a + 1) * (‖lam‖ + 2) * (‖(w : 𝓗 × 𝓗)‖ + ‖H‖) := by
  have hν : 0 < ν := by linarith
  set W := (w : 𝓗 × 𝓗) with hWdef
  set X := 1 / (a + 1) with hXdef
  have ha1 : 0 < a + 1 := by linarith
  have hX : 0 < X := by positivity
  have hX1 : X ≤ 1 := by rw [hXdef, div_le_one ha1]; linarith
  have haX : a * X ^ 2 ≤ 1 / 4 := by
    rw [hXdef, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - 1)]
  set u : ouDomain ha := ⟨W.1, (Submodule.mem_prod.mp w.2).1⟩ with hu
  have hf1 : W.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha u
  have hf2 : W.2 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨W.2, (Submodule.mem_prod.mp w.2).2⟩
  have hc1 := (ouRep_spec ha hf1).1
  have hc2 := (ouRep_spec ha hf2).1
  have hch := (ouRep_spec ha hH).1
  obtain ⟨hcd, hd0, hder, -⟩ := ouRep_domain ha u
  set g : ℝ → ℂ := fun t => lam * ouRep ha W.1 t + ouRep ha H.1 t -
    (β.f t : ℂ) * ouRep ha W.2 t - (Vm.f t : ℂ) * ouRep ha W.1 t with hg
  have hgc' : ContinuousOn g (Ici 0) :=
    (((continuousOn_const.mul hc1).add hch).sub
      ((Complex.continuous_ofReal.comp hβc).continuousOn.mul hc2)).sub
      ((Complex.continuous_ofReal.comp hVc).continuousOn.mul hc1)
  have hgc : ContinuousOn g (Icc 0 X) := hgc'.mono Icc_subset_Ici_self
  have htr := trace_scalar ha.le hν hX (y := ouRep ha W.1) (y' := ouRepD ha u) (g := g)
    (hc1.mono Icc_subset_Ici_self) (hcd.mono Icc_subset_Ici_self) hgc hd0
    (fun x hx => hder x hx.1)
    (fun x hx => (coupled_fuel_classical_forced ha hν1 hν2 Vm β γ ρ hVc hβc w hH hw
      hx.1).congr_deriv (by simp only [hg]; ring))
  -- the integrals
  set n := ‖W‖ with hn
  set h := ‖H‖ with hh
  have hn1 : ‖W.1‖ ≤ n := norm_fst_le W
  have hn2 : ‖W.2‖ ≤ n := norm_snd_le W
  have hh1 : ‖H.1‖ ≤ h := norm_fst_le H
  have hn0 : 0 ≤ n := norm_nonneg _
  have hh0 : 0 ≤ h := norm_nonneg _
  have hE : Real.exp (a * X ^ 2 / 2) ≤ 2 := exp_le_two_of_le_half (by linarith)
  have hE0 := Real.exp_pos (a * X ^ 2 / 2)
  have hIy : ∫ x in (0 : ℝ)..X, ‖ouRep ha W.1 x‖ ^ 2 ≤ 2 * n ^ 2 := by
    refine (interval_sq_ouRep_le ha hf1 hX.le).trans ?_
    have : ‖W.1‖ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
    nlinarith
  have hIv : ∫ x in (0 : ℝ)..X, ‖ouRep ha W.2 x‖ ^ 2 ≤ 2 * n ^ 2 := by
    refine (interval_sq_ouRep_le ha hf2 hX.le).trans ?_
    have : ‖W.2‖ ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
    nlinarith
  have hIh : ∫ x in (0 : ℝ)..X, ‖ouRep ha H.1 x‖ ^ 2 ≤ 2 * h ^ 2 := by
    refine (interval_sq_ouRep_le ha hH hX.le).trans ?_
    have : ‖H.1‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh1 2
    nlinarith
  set L := ‖lam‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  have hpt : ∀ x ∈ Icc (0 : ℝ) X, ‖g x‖ ^ 2 ≤ 3 * ((L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 +
      ‖ouRep ha H.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2) := by
    intro x hx
    have hb := hβb x hx
    have hv := hVb x hx
    have e1 : ‖g x‖ ≤ (L + 1) * ‖ouRep ha W.1 x‖ + ‖ouRep ha H.1 x‖ + ‖ouRep ha W.2 x‖ := by
      simp only [hg]
      have t1 := norm_sub_le (lam * ouRep ha W.1 x + ouRep ha H.1 x -
        (β.f x : ℂ) * ouRep ha W.2 x) ((Vm.f x : ℂ) * ouRep ha W.1 x)
      have t2 := norm_sub_le (lam * ouRep ha W.1 x + ouRep ha H.1 x)
        ((β.f x : ℂ) * ouRep ha W.2 x)
      have t3 := norm_add_le (lam * ouRep ha W.1 x) (ouRep ha H.1 x)
      rw [norm_mul] at t1 t2 t3
      rw [Complex.norm_real, Real.norm_eq_abs] at t1 t2
      have t4 : |β.f x| * ‖ouRep ha W.2 x‖ ≤ ‖ouRep ha W.2 x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hb
      have t5 : |Vm.f x| * ‖ouRep ha W.1 x‖ ≤ ‖ouRep ha W.1 x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hv
      nlinarith
    have hp : 0 ≤ (L + 1) * ‖ouRep ha W.1 x‖ := by positivity
    have e2 : ((L + 1) * ‖ouRep ha W.1 x‖ + ‖ouRep ha H.1 x‖ + ‖ouRep ha W.2 x‖) ^ 2 ≤
        3 * ((L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 + ‖ouRep ha H.1 x‖ ^ 2 +
          ‖ouRep ha W.2 x‖ ^ 2) := by
      nlinarith [sq_nonneg ((L + 1) * ‖ouRep ha W.1 x‖ - ‖ouRep ha H.1 x‖),
        sq_nonneg ((L + 1) * ‖ouRep ha W.1 x‖ - ‖ouRep ha W.2 x‖),
        sq_nonneg (‖ouRep ha H.1 x‖ - ‖ouRep ha W.2 x‖)]
    calc ‖g x‖ ^ 2 ≤ ((L + 1) * ‖ouRep ha W.1 x‖ + ‖ouRep ha H.1 x‖ + ‖ouRep ha W.2 x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) e1 2
      _ ≤ _ := e2
  have i1 : IntervalIntegrable (fun x => ‖ouRep ha W.1 x‖ ^ 2) volume 0 X :=
    ((hc1.mono Icc_subset_Ici_self).norm.pow 2).intervalIntegrable_of_Icc hX.le
  have i2 : IntervalIntegrable (fun x => ‖ouRep ha W.2 x‖ ^ 2) volume 0 X :=
    ((hc2.mono Icc_subset_Ici_self).norm.pow 2).intervalIntegrable_of_Icc hX.le
  have i3 : IntervalIntegrable (fun x => ‖ouRep ha H.1 x‖ ^ 2) volume 0 X :=
    ((hch.mono Icc_subset_Ici_self).norm.pow 2).intervalIntegrable_of_Icc hX.le
  have hIg : ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2 ≤ 6 * (((L + 2) * n + h) ^ 2) := by
    have hR : ∫ x in (0 : ℝ)..X, 3 * ((L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 +
        ‖ouRep ha H.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2) =
        3 * ((L + 1) ^ 2 * ∫ x in (0 : ℝ)..X, ‖ouRep ha W.1 x‖ ^ 2) +
          3 * (∫ x in (0 : ℝ)..X, ‖ouRep ha H.1 x‖ ^ 2) +
          3 * ∫ x in (0 : ℝ)..X, ‖ouRep ha W.2 x‖ ^ 2 := by
      have e1 : ∫ x in (0 : ℝ)..X, 3 * ((L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 +
          ‖ouRep ha H.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2) =
          3 * ∫ x in (0 : ℝ)..X, ((L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 +
          ‖ouRep ha H.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      have e2 : ∫ x in (0 : ℝ)..X, ((L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 +
          ‖ouRep ha H.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2) =
          (∫ x in (0 : ℝ)..X, ((L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 + ‖ouRep ha H.1 x‖ ^ 2)) +
          ∫ x in (0 : ℝ)..X, ‖ouRep ha W.2 x‖ ^ 2 :=
        intervalIntegral.integral_add ((i1.const_mul ((L + 1) ^ 2)).add i3) i2
      have e3 : ∫ x in (0 : ℝ)..X, ((L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 + ‖ouRep ha H.1 x‖ ^ 2) =
          (∫ x in (0 : ℝ)..X, (L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2) +
          ∫ x in (0 : ℝ)..X, ‖ouRep ha H.1 x‖ ^ 2 :=
        intervalIntegral.integral_add (i1.const_mul ((L + 1) ^ 2)) i3
      have e4 : ∫ x in (0 : ℝ)..X, (L + 1) ^ 2 * ‖ouRep ha W.1 x‖ ^ 2 =
          (L + 1) ^ 2 * ∫ x in (0 : ℝ)..X, ‖ouRep ha W.1 x‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      rw [e1, e2, e3, e4]; ring
    have hmono : ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..X, 3 * ((L + 1) ^ 2 *
        ‖ouRep ha W.1 x‖ ^ 2 + ‖ouRep ha H.1 x‖ ^ 2 + ‖ouRep ha W.2 x‖ ^ 2) :=
      intervalIntegral.integral_mono_on hX.le ((hgc.norm.pow 2).intervalIntegrable_of_Icc hX.le)
        ((((i1.const_mul ((L + 1) ^ 2)).add i3).add i2).const_mul 3) hpt
    rw [hR] at hmono
    have hL1 : 0 ≤ (L + 1) ^ 2 := sq_nonneg _
    have k1 : (L + 1) ^ 2 * ∫ x in (0 : ℝ)..X, ‖ouRep ha W.1 x‖ ^ 2 ≤ (L + 1) ^ 2 * (2 * n ^ 2) :=
      mul_le_mul_of_nonneg_left hIy hL1
    have k2 : ((L + 1) ^ 2 + 1) * n ^ 2 + h ^ 2 ≤ ((L + 2) * n + h) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hn0 hh0) (by linarith : (0 : ℝ) ≤ L + 2),
        mul_nonneg hL0 (sq_nonneg n)]
    have k3 : 3 * ((L + 1) ^ 2 * (2 * n ^ 2) + 2 * h ^ 2 + 2 * n ^ 2) =
        6 * (((L + 1) ^ 2 + 1) * n ^ 2 + h ^ 2) := by ring
    calc ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2 ≤
        3 * ((L + 1) ^ 2 * ∫ x in (0 : ℝ)..X, ‖ouRep ha W.1 x‖ ^ 2) +
          3 * (∫ x in (0 : ℝ)..X, ‖ouRep ha H.1 x‖ ^ 2) +
          3 * ∫ x in (0 : ℝ)..X, ‖ouRep ha W.2 x‖ ^ 2 := hmono
      _ ≤ 3 * ((L + 1) ^ 2 * (2 * n ^ 2)) + 3 * (2 * h ^ 2) + 3 * (2 * n ^ 2) := by
          gcongr
      _ = 3 * ((L + 1) ^ 2 * (2 * n ^ 2) + 2 * h ^ 2 + 2 * n ^ 2) := by ring
      _ = 6 * (((L + 1) ^ 2 + 1) * n ^ 2 + h ^ 2) := k3
      _ ≤ 6 * (((L + 2) * n + h) ^ 2) := by gcongr
  -- assembling
  have hEν : X * Real.exp (a * X ^ 2 / (2 * ν)) / ν ≤ 4 := by
    have h1 : a * X ^ 2 / (2 * ν) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : Real.exp (a * X ^ 2 / (2 * ν)) ≤ 2 := exp_le_two_of_le_half (by linarith)
    rw [div_le_iff₀ hν]
    have : X * Real.exp (a * X ^ 2 / (2 * ν)) ≤ 1 * 2 :=
      mul_le_mul hX1 h2 (Real.exp_pos _).le (by norm_num)
    linarith
  have hs1 : Real.sqrt ((∫ x in (0 : ℝ)..X, ‖ouRep ha W.1 x‖ ^ 2) / X) ≤ 2 * (a + 1) * n := by
    have hX' : 1 / X = a + 1 := by rw [hXdef, one_div_one_div]
    have h1 : (∫ x in (0 : ℝ)..X, ‖ouRep ha W.1 x‖ ^ 2) / X ≤ (2 * (a + 1) * n) ^ 2 := by
      rw [div_eq_mul_one_div, hX']
      have : 2 * n ^ 2 * (a + 1) ≤ (2 * (a + 1) * n) ^ 2 := by nlinarith [sq_nonneg n]
      nlinarith
    calc _ ≤ Real.sqrt ((2 * (a + 1) * n) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * (a + 1) * n := Real.sqrt_sq (by positivity)
  have hs2 : Real.sqrt (X * ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2) ≤ 3 * ((L + 2) * n + h) := by
    have hIg0 : 0 ≤ ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hX.le fun x _ => sq_nonneg _
    have h1 : X * ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2 ≤ (3 * ((L + 2) * n + h)) ^ 2 := by
      have : X * ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2 ≤ 1 * ∫ x in (0 : ℝ)..X, ‖g x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hX1 hIg0
      nlinarith
    calc _ ≤ Real.sqrt ((3 * ((L + 2) * n + h)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 * ((L + 2) * n + h) := Real.sqrt_sq (by positivity)
  have hfin : ‖ouRep ha W.1 0‖ ≤ 2 * (a + 1) * n + 4 * (3 * ((L + 2) * n + h)) := by
    refine htr.trans (add_le_add hs1 ?_)
    exact mul_le_mul hEν hs2 (Real.sqrt_nonneg _) (by norm_num)
  have hfin2 : 2 * (a + 1) * n + 4 * (3 * ((L + 2) * n + h)) ≤
      14 * (a + 1) * (L + 2) * (n + h) := by
    have p1 : 2 * (a + 1) * n ≤ 2 * (a + 1) * (L + 2) * (n + h) := by
      have : n ≤ (L + 2) * (n + h) := by nlinarith
      nlinarith
    have p2 : 12 * ((L + 2) * n + h) ≤ 12 * (a + 1) * (L + 2) * (n + h) := by
      have : (L + 2) * n + h ≤ (L + 2) * (n + h) := by nlinarith
      have h3 : (L + 2) * (n + h) ≤ (a + 1) * (L + 2) * (n + h) := by
        have : 0 ≤ (L + 2) * (n + h) := by positivity
        nlinarith
      linarith
    linarith
  exact hfin.trans hfin2

end Coupled

end ThermoBlowup
