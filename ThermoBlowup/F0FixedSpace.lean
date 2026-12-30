/-
# Lemma `pinmodesv4:F0` for the constructed family: differentiability in the fixed space

At every sufficiently large base parameter `β₀` the fuel column `β ↦ f_β` of the constructed
family is differentiable, at every `β` near `β₀`, as a map into the fixed Gaussian space
`L²((0, ∞), e^{-a(β₀)x²/2}dx)`, with derivative the pointwise parameter derivative. This is the
dominated-convergence step of the paper (`lp_hasDerivAt_of_dominated`), fed with the pointwise
bounds `0 < f ≤ 4P(1 + x)²`, `|βḟ| ≤ 80000(2 + Ẑ₁)P(1 + x)²` of the family (`param_fuel_sharp`,
`AsmFacts.f_envelope`) at every parameter of a compact neighbourhood, and the continuity of
`P(β)` (`fixedCut_C1`).
-/
import ThermoBlowup.F0Family
import ThermoBlowup.LpDeriv
import ThermoBlowup.FixedCutVelocity

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **Pointwise bounds of the constructed fuel and of its parameter derivative** at every
sufficiently large parameter: `f` is continuous on `[0, ∞)`, `0 < f ≤ 4P(1 + x)²`, and
`β ↦ f_β(x)` has a derivative `ḟ` with `|βḟ| ≤ 80000(2 + Ẑ₁)P(1 + x)²`. -/
theorem F0_pointwise_bounds (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ContinuousOn (fun x => asmF K K' β ν (mZero K K' β ν) x) (Ici 0) ∧
      ∀ x, 0 ≤ x → 0 < asmF K K' β ν (mZero K K' β ν) x ∧
        asmF K K' β ν (mZero K K' β ν) x ≤ 4 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x) ^ 2 ∧
        ∃ fd, HasDerivAt (fun b => asmF K K' b ν (mZero K K' b ν) x) fd β ∧
          |β * fd| ≤ 80000 * (2 + cutZ (β * exp (1 / 24))) * Pstar (mZero K K' β ν).2.2.2.1 *
            (1 + x) ^ 2 := by
  obtain ⟨βS, hS⟩ := param_fuel_sharp hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max βS (max βZ βA), fun β hβ ν hν => ?_⟩
  have hβS : βS ≤ β := le_trans (le_max_left _ _) hβ
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have F : AsmFacts K K' β ν (mZero K K' β ν) := by
    obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
    exact hA β hβA ν hν _ hy hy0
  have hb0 : 0 < β := F.hβ
  have hP1 : 1 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by linarith [F.hPb]
  have hc := innerC0_bounds
  have hZ0 : 0 ≤ cutZ (β * exp (1 / 24)) := by
    have e : cutZ (β * exp (1 / 24)) = cutZ β + 1 / 4 := by
      unfold cutZ; rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp]; ring
    rw [e]; linarith [F.Z_ge]
  set P := Pstar (mZero K K' β ν).2.2.2.1 with hP
  set Z₁ := cutZ (β * exp (1 / 24)) with hZ₁
  refine ⟨fun x hx => ((F.ode x hx).1.continuousAt).continuousWithinAt, fun x hx => ?_⟩
  have hf0 := F.fpos x hx
  obtain ⟨e1, e2⟩ := F.f_envelope hx
  have e1' : x ≤ 1 → asmF K K' β ν (mZero K K' β ν) x ≤ P := e1
  clear e1
  have hfP : asmF K K' β ν (mZero K K' β ν) x ≤ 4 * P * (1 + x) ^ 2 := by
    rcases le_total x 1 with h | h
    · have := e1' h
      have h2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    · have h3 := e2 h
      have h4 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h4
      have h5 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
      nlinarith
  refine ⟨hf0, hfP, ?_⟩
  obtain ⟨fd, hfd, hfdb⟩ := hS β hβS ν hν x hx
  refine ⟨fd, hfd, ?_⟩
  have hfdb' : |β * fd| ≤ 10000 * (1 + Z₁ + max 0 (innerC0 + P * (x - 1))) *
      asmF K K' β ν (mZero K K' β ν) x := hfdb
  rcases le_total x 1 with h | h
  · have hm : max 0 (innerC0 + P * (x - 1)) ≤ 1 := by
      refine max_le zero_le_one ?_
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ P) (by linarith : x - 1 ≤ 0)
      linarith
    have hf := e1' h
    have h1 : 10000 * (1 + Z₁ + max 0 (innerC0 + P * (x - 1))) ≤ 10000 * (2 + Z₁) := by
      linarith
    have h2 : 10000 * (1 + Z₁ + max 0 (innerC0 + P * (x - 1))) *
        asmF K K' β ν (mZero K K' β ν) x ≤ 10000 * (2 + Z₁) * P :=
      mul_le_mul h1 hf hf0.le (by positivity)
    have h3 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
    have h4 : 0 ≤ (2 + Z₁) * P := by positivity
    nlinarith
  · have hm : max 0 (innerC0 + P * (x - 1)) ≤ P * (1 + x) := by
      refine max_le (by positivity) ?_
      nlinarith
    have h3 := e2 h
    have h4 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h4
    have hf : asmF K K' β ν (mZero K K' β ν) x ≤ 4 * (1 + x) := by linarith
    have h5 : 1 + Z₁ + max 0 (innerC0 + P * (x - 1)) ≤ 2 * (2 + Z₁) * P * (1 + x) := by
      have h6 : 1 + Z₁ ≤ (2 + Z₁) * P * (1 + x) := by
        have : (2 + Z₁) * 1 ≤ (2 + Z₁) * (P * (1 + x)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        linarith
      have h7 : P * (1 + x) ≤ (2 + Z₁) * P * (1 + x) := by
        have : 1 * (P * (1 + x)) ≤ (2 + Z₁) * (P * (1 + x)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      linarith
    have h8 : 10000 * (1 + Z₁ + max 0 (innerC0 + P * (x - 1))) *
        asmF K K' β ν (mZero K K' β ν) x ≤
        10000 * (2 * (2 + Z₁) * P * (1 + x)) * (4 * (1 + x)) :=
      mul_le_mul (by linarith) hf hf0.le (by positivity)
    have e : 10000 * (2 * (2 + Z₁) * P * (1 + x)) * (4 * (1 + x)) =
        80000 * (2 + Z₁) * P * (1 + x) ^ 2 := by ring
    linarith

/-- Integrability against the Gaussian weight from a weighted integrability on `(0, ∞)`. -/
lemma integrable_ouMeasure_of_integrableOn {b : ℝ} {h : ℝ → ℝ}
    (hi : IntegrableOn (fun x => ouW b x * h x) (Ioi 0)) : Integrable h (ouMeasure b) := by
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity b)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine hi.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (ouW_pos b x).le]
  ring

/-- Polynomial envelopes are integrable against `e^{-ax²/2}`, `a ≥ 1`. -/
lemma integrable_poly4_ouMeasure {b : ℝ} (hb : 1 ≤ b) (C : ℝ) :
    Integrable (fun x : ℝ => C * (1 + x) ^ 4) (ouMeasure b) := by
  refine integrable_ouMeasure_of_integrableOn ?_
  have hM := integrableOn_poly4_gw.const_mul |C|
  refine Integrable.mono' hM ?_ ?_
  · exact ((continuous_ouW b).mul (continuous_const.mul
      ((continuous_const.add continuous_id).pow 4))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hw : ouW b x ≤ gw 1 x := by
      unfold ouW gw; apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hb (sq_nonneg x)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ouW_pos b x), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + x) ^ 4)]
    calc ouW b x * (|C| * (1 + x) ^ 4) ≤ gw 1 x * (|C| * (1 + x) ^ 4) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = |C| * ((1 + x) ^ 4 * gw 1 x) := by ring

/-- **Fixed-space differentiability of a real family with polynomial envelopes** (abstract form
of the dominated-convergence step of Lemma `pinmodesv4:F0`): if on `[β₀ - 1/2, β₀ + 1/2]` the
functions `f_β` are continuous on `[0, ∞)` with `|f_β| ≤ A(1 + x)²`, and `β ↦ f_β(x)` is
differentiable with `|∂_βf_β(x)| ≤ B(1 + x)²`, then in `L²((0, ∞), e^{-bx²/2})` (`b ≥ 1`) the map
`β ↦ f_β` is represented near `β₀` and differentiable at every `β` with `|β - β₀| < 1/4`, with the
pointwise derivative. -/
theorem fixed_space_deriv_abstract {b : ℝ} (hb : 1 ≤ b) {f : ℝ → ℝ → ℝ} {β₀ A B : ℝ}
    (hcont : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), ContinuousOn (f β) (Ici 0))
    (hbd : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), ∀ x, 0 ≤ x → |f β x| ≤ A * (1 + x) ^ 2)
    (hder : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), ∀ x, 0 ≤ x →
      HasDerivAt (fun t => f t x) (deriv (fun t => f t x) β) β ∧
        |deriv (fun t => f t x) β| ≤ B * (1 + x) ^ 2) :
    ∃ Fβ : ℝ → Lp ℂ 2 (ouMeasure b),
      (∀ β ∈ ball β₀ (1 / 2), (Fβ β : ℝ → ℂ) =ᵐ[ouMeasure b] fun x => ((f β x : ℝ) : ℂ)) ∧
      ∀ β ∈ ball β₀ (1 / 4), ∃ Fd : Lp ℂ 2 (ouMeasure b),
        (Fd : ℝ → ℂ) =ᵐ[ouMeasure b] (fun x => ((deriv (fun t => f t x) β : ℝ) : ℂ)) ∧
        HasDerivAt Fβ Fd β := by
  have hJ0 : β₀ ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) := ⟨by linarith, by linarith⟩
  have hA0 : 0 ≤ A := by
    have := hbd β₀ hJ0 0 le_rfl
    have h1 : (0 : ℝ) ≤ |f β₀ 0| := abs_nonneg _
    nlinarith
  have hB0 : 0 ≤ B := by
    have := (hder β₀ hJ0 0 le_rfl).2
    have h1 : (0 : ℝ) ≤ |deriv (fun t => f t 0) β₀| := abs_nonneg _
    nlinarith
  -- the clamp and the two families
  let c : ℝ → ℝ := fun β => max (β₀ - 1 / 2) (min β (β₀ + 1 / 2))
  have hcJ : ∀ β, c β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) := fun β =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hc_id : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), c β = β := fun β hβ => by
    simp only [c, min_eq_left hβ.2, max_eq_right hβ.1]
  let Fc : ℝ → ℝ → ℂ := fun β x => if 0 ≤ x then ((f (c β) x : ℝ) : ℂ) else 0
  let F' : ℝ → ℝ → ℂ := fun β x => if 0 ≤ x then ((deriv (fun t => f t x) β : ℝ) : ℂ) else 0
  have hFc_pos : ∀ β x, 0 ≤ x → Fc β x = ((f (c β) x : ℝ) : ℂ) := fun β x hx => if_pos hx
  have hFc_neg : ∀ β x, ¬ 0 ≤ x → Fc β x = 0 := fun β x hx => if_neg hx
  have hF'_pos : ∀ β x, 0 ≤ x → F' β x = ((deriv (fun t => f t x) β : ℝ) : ℂ) :=
    fun β x hx => if_pos hx
  have hF'_neg : ∀ β x, ¬ 0 ≤ x → F' β x = 0 := fun β x hx => if_neg hx
  have hpos : ∀ᵐ x ∂(ouMeasure b), 0 < x := ae_ouMeasure_of_pos (b := b) (fun x hx => hx)
  -- membership of `F_β`
  have hFcm : ∀ β, MemLp (Fc β) 2 (ouMeasure b) := by
    intro β
    have hmeas : AEStronglyMeasurable (Fc β) (ouMeasure b) := by
      have h1 : ContinuousOn (Fc β) (Ioi 0) := by
        have h3 : ContinuousOn (fun x => ((f (c β) x : ℝ) : ℂ)) (Ioi 0) :=
          Complex.continuous_ofReal.comp_continuousOn ((hcont _ (hcJ β)).mono Ioi_subset_Ici_self)
        exact h3.congr fun x hx => hFc_pos β x (le_of_lt (mem_Ioi.mp hx))
      exact (h1.aestronglyMeasurable measurableSet_Ioi).mono_ac (ouMeasure_ac' b)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine Integrable.mono' (integrable_poly4_ouMeasure hb (A ^ 2)) (hmeas.norm.pow 2) ?_
    filter_upwards [hpos] with x hx
    have hr := hbd (c β) (hcJ β) x hx.le
    rw [hFc_pos β x hx.le, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_abs]
    calc |f (c β) x| ^ 2 ≤ (A * (1 + x) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr 2
      _ = A ^ 2 * (1 + x) ^ 4 := by ring
  have hg2 : Integrable (fun x => (B * (1 + x) ^ 2) ^ 2) (ouMeasure b) := by
    refine (integrable_poly4_ouMeasure hb (B ^ 2)).congr (ae_of_all _ fun x => ?_)
    ring
  have hbound : ∀ x, ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), ‖F' β x‖ ≤ B * (1 + x) ^ 2 := by
    intro x β hβ
    by_cases hx : 0 ≤ x
    · rw [hF'_pos β x hx, Complex.norm_real, Real.norm_eq_abs]
      exact (hder β hβ x hx).2
    · rw [hF'_neg β x hx, norm_zero]
      positivity
  -- membership of `F'_β`
  have hF'm : ∀ β ∈ ball β₀ (1 / 4), MemLp (F' β) 2 (ouMeasure b) := by
    intro β hβ
    rw [mem_ball, Real.dist_eq] at hβ
    have hβJ : β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
      ⟨by linarith [(abs_lt.mp hβ).1], by linarith [(abs_lt.mp hβ).2]⟩
    have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => by
          simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
    have hlim : ∀ x, Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))⁻¹ •
        (Fc (β + 1 / ((n : ℝ) + 1)) x - Fc β x)) atTop (𝓝 (F' β x)) := by
      intro x
      by_cases hx : 0 ≤ x
      · have hd := (hder β hβJ x hx).1.ofReal_comp
        have h1 := hd.tendsto_slope_zero.comp hseq
        rw [hF'_pos β x hx]
        refine h1.congr' (eventually_atTop.mpr ⟨4, fun n hn => ?_⟩)
        have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have hsmall : 1 / ((n : ℝ) + 1) ≤ 1 / 5 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have hJ' : β + 1 / ((n : ℝ) + 1) ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
          ⟨by linarith [(abs_lt.mp hβ).1], by linarith [(abs_lt.mp hβ).2]⟩
        beta_reduce
        rw [Function.comp_apply, hFc_pos _ x hx, hFc_pos _ x hx, hc_id _ hJ', hc_id _ hβJ]
      · rw [hF'_neg β x hx]
        have e : ∀ n : ℕ, (1 / ((n : ℝ) + 1))⁻¹ • (Fc (β + 1 / ((n : ℝ) + 1)) x - Fc β x) = 0 :=
          fun n => by rw [hFc_neg _ x hx, hFc_neg _ x hx, sub_self, smul_zero]
        simp only [e]
        exact tendsto_const_nhds
    have hqm : ∀ n : ℕ, AEStronglyMeasurable
        (fun x => (1 / ((n : ℝ) + 1))⁻¹ • (Fc (β + 1 / ((n : ℝ) + 1)) x - Fc β x))
        (ouMeasure b) := fun n =>
      ((hFcm (β + 1 / ((n : ℝ) + 1))).aestronglyMeasurable.sub
        (hFcm β).aestronglyMeasurable).const_smul ((1 / ((n : ℝ) + 1))⁻¹)
    have hmeas : AEStronglyMeasurable (F' β) (ouMeasure b) :=
      aestronglyMeasurable_of_tendsto_ae (u := atTop) hqm (ae_of_all _ hlim)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine Integrable.mono' hg2 (hmeas.norm.pow 2) (ae_of_all _ fun x => ?_)
    have h1 := hbound x β hβJ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine ⟨fun β => (hFcm β).toLp (Fc β), fun β hβ => ?_, fun β hβ => ?_⟩
  · rw [mem_ball, Real.dist_eq] at hβ
    have hβJ : β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
      ⟨by linarith [(abs_lt.mp hβ).1], by linarith [(abs_lt.mp hβ).2]⟩
    filter_upwards [(hFcm β).coeFn_toLp, hpos] with x hx hx0
    rw [hx, hFc_pos β x hx0.le, hc_id β hβJ]
  · refine ⟨(hF'm β hβ).toLp (F' β), ?_, ?_⟩
    · filter_upwards [(hF'm β hβ).coeFn_toLp, hpos] with x hx hx0
      rw [hx, hF'_pos β x hx0.le]
    · have hβ' := hβ
      rw [mem_ball, Real.dist_eq] at hβ'
      have hderiv : ∀ x, ∀ t ∈ ball β (1 / 4), HasDerivAt (fun s => Fc s x) (F' t x) t := by
        intro x t ht
        rw [mem_ball, Real.dist_eq] at ht
        have htJ : t ∈ Ioo (β₀ - 1 / 2) (β₀ + 1 / 2) :=
          ⟨by linarith [(abs_lt.mp ht).1, (abs_lt.mp hβ').1],
            by linarith [(abs_lt.mp ht).2, (abs_lt.mp hβ').2]⟩
        by_cases hx : 0 ≤ x
        · have hd := (hder t (Ioo_subset_Icc_self htJ) x hx).1.ofReal_comp
          have hev : (fun s => Fc s x) =ᶠ[𝓝 t] fun s => ((f s x : ℝ) : ℂ) := by
            filter_upwards [isOpen_Ioo.mem_nhds htJ] with s hs
            rw [hFc_pos s x hx, hc_id s (Ioo_subset_Icc_self hs)]
          rw [hF'_pos t x hx]
          exact hd.congr_of_eventuallyEq hev
        · have e : (fun s => Fc s x) = fun _ => (0 : ℂ) := by
            funext s; exact hFc_neg s x hx
          rw [e, hF'_neg t x hx]
          exact hasDerivAt_const t 0
      have hbnd : ∀ x, ∀ t ∈ ball β (1 / 4), ‖F' t x‖ ≤ B * (1 + x) ^ 2 := by
        intro x t ht
        rw [mem_ball, Real.dist_eq] at ht
        exact hbound x t ⟨by linarith [(abs_lt.mp ht).1, (abs_lt.mp hβ').1],
          by linarith [(abs_lt.mp ht).2, (abs_lt.mp hβ').2]⟩
      exact lp_hasDerivAt_of_dominated (by norm_num) hFcm (hF'm β hβ) hderiv hbnd hg2

/-- **Lemma `pinmodesv4:F0` for the constructed family: differentiability in the fixed space.**
For every sufficiently large `β₀`, uniformly in `ν ∈ [1/2, 1]`, there is a map
`β ↦ F_β ∈ L²((0, ∞), e^{-a(β₀)x²/2}dx)` representing the fuel `f_β` for `|β - β₀| < 1/2`,
differentiable at every `β` with `|β - β₀| < 1/4`, its derivative being represented by the
pointwise parameter derivative `x ↦ ∂_βf_β(x)`. -/
theorem F0_fixed_space_deriv (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∃ Fβ : ℝ → Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1),
        (∀ β ∈ ball β₀ (1 / 2), (Fβ β : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β₀ ν).2.2.2.1]
          fun x => ((asmF K K' β ν (mZero K K' β ν) x : ℝ) : ℂ)) ∧
        ∀ β ∈ ball β₀ (1 / 4), ∃ Fd : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1),
          (Fd : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β₀ ν).2.2.2.1]
            (fun x => ((deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β : ℝ) : ℂ)) ∧
          HasDerivAt Fβ Fd β := by
  obtain ⟨β₂, hB⟩ := F0_pointwise_bounds hF
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max β₂ βC) (max βZ βA) + 1, fun β₀ hβ₀ ν hν => ?_⟩
  have hgood : ∀ β, β₀ - 1 / 2 ≤ β → β₂ ≤ β ∧ βC ≤ β ∧
      AsmFacts K K' β ν (mZero K K' β ν) := by
    intro β hβ
    have hL : max (max β₂ βC) (max βZ βA) ≤ β := by linarith
    have h2 : β₂ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
    have hC' : βC ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    have hZ' : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hA' : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    obtain ⟨hy, hy0⟩ := hZ β hZ' ν hν
    exact ⟨h2, hC', hA β hA' ν hν _ hy hy0⟩
  have hlow : 0 < β₀ - 1 / 2 := (hgood (β₀ - 1 / 2) le_rfl).2.2.hβ
  have F₀ := (hgood β₀ (by linarith)).2.2
  have ha1 : 1 ≤ (mZero K K' β₀ ν).2.2.2.1 := by linarith [F₀.ha]
  have hPc : ContinuousOn (fun β => Pstar (mZero K K' β ν).2.2.2.1)
      (Icc (β₀ - 1 / 2) (β₀ + 1 / 2)) := by
    intro β hβ
    obtain ⟨-, h2, -⟩ := hgood β hβ.1
    obtain ⟨a', z', μ', P', -, -, -, -, -, -, -, -, hPd, -, -⟩ := hC β h2 ν hν
    exact hPd.continuousAt.continuousWithinAt
  obtain ⟨Pm, hPm⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  have hZc : ContinuousOn (fun β => cutZ (β * exp (1 / 24)))
      (Icc (β₀ - 1 / 2) (β₀ + 1 / 2)) := by
    intro β hβ
    have hb : β * exp (1 / 24) ≠ 0 := by
      have : 0 < β := by linarith [hβ.1]
      positivity
    unfold cutZ
    exact (continuousAt_const.mul
      ((continuousAt_id.mul continuousAt_const).log hb)).continuousWithinAt
  obtain ⟨Zm, hZm⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  have hPle : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), Pstar (mZero K K' β ν).2.2.2.1 ≤ Pm :=
    fun β hβ => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hPm β hβ)
  have hZle : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), cutZ (β * exp (1 / 24)) ≤ Zm :=
    fun β hβ => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hZm β hβ)
  have hJ0 : β₀ ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) := ⟨by linarith, by linarith⟩
  have hZm0 : 0 ≤ Zm := (norm_nonneg _).trans (hZm β₀ hJ0)
  have hPm0 : 0 ≤ Pm := (norm_nonneg _).trans (hPm β₀ hJ0)
  refine fixed_space_deriv_abstract ha1 (f := fun β x => asmF K K' β ν (mZero K K' β ν) x)
    (β₀ := β₀) (A := 4 * Pm) (B := 80000 * (2 + Zm) * Pm / (β₀ - 1 / 2)) ?_ ?_ ?_
  · intro β hβ
    obtain ⟨h2, -, -⟩ := hgood β hβ.1
    exact (hB β h2 ν hν).1
  · intro β hβ x hx
    obtain ⟨h2, -, -⟩ := hgood β hβ.1
    obtain ⟨hf0, hfP, -⟩ := (hB β h2 ν hν).2 x hx
    rw [abs_of_pos hf0]
    exact hfP.trans (by have := hPle β hβ; gcongr)
  · intro β hβ x hx
    obtain ⟨h2, -, Fb⟩ := hgood β hβ.1
    obtain ⟨-, -, fd, hfd, hfdb⟩ := (hB β h2 ν hν).2 x hx
    rw [hfd.deriv]
    refine ⟨hfd, ?_⟩
    have hb : 0 < β := by linarith [hβ.1]
    have hP0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by linarith [Fb.hPb]
    have hP := hPle β hβ
    have hZ := hZle β hβ
    have hk : 80000 * (2 + cutZ (β * exp (1 / 24))) * Pstar (mZero K K' β ν).2.2.2.1 ≤
        80000 * (2 + Zm) * Pm :=
      mul_le_mul (by linarith) hP hP0 (by positivity)
    have h1 : |fd| * β ≤ 80000 * (2 + Zm) * Pm * (1 + x) ^ 2 := by
      have e : |fd| * β = |β * fd| := by rw [abs_mul, abs_of_pos hb]; ring
      rw [e]
      exact hfdb.trans (mul_le_mul_of_nonneg_right hk (by positivity))
    have h2' : |fd| * (β₀ - 1 / 2) ≤ |fd| * β :=
      mul_le_mul_of_nonneg_left (by linarith [hβ.1]) (abs_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlow]
    linarith

end ThermoBlowup
