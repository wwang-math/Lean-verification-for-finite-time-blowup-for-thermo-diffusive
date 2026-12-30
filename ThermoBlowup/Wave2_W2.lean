/-
Copyright (c) 2026. All rights reserved.

# Track W, File 2: Lemmas `pinmodesv4:F0` and `pinparamv4:row` for the constructed family

Formalizes two self-contained differentiation lemmas in a fixed Gaussian realization
`𝓗₀ = L²((0, ∞), e^{-a₀ x² / 2} dx)` (`a₀ = a(β₀)`):

1. **Lemma `pinmodesv4:F0`** ("Differentiating the reference fuel column", paper lines 16614–16647):
   * `pinmodesv4_F0_family`: at every sufficiently large base parameter `β₀`, uniformly in
     `ν ∈ [1/2, 1]`, the physical fuel column `F₀(β) = (f_β, 0)` is represented in `𝓗₀ × 𝓗₀` on
     `ball β₀ (1/2)`, is Fréchet differentiable at every `β ∈ ball β₀ (1/4)` with derivative
     `F₀'(β) = (∂_β f_β, 0)`, and obeys `‖F₀(β₀)‖ + ‖β₀ • F₀'(β₀)‖ ≤ C (1 + a₀) P_*(a₀)` on the
     full half-line `(0, ∞)`.
   * `pinmodesv4_F0_C1_of_deriv_cont`: upgrades local differentiability to `C¹` in `𝓗₀ × 𝓗₀` once
     pointwise continuity of `β ↦ ∂_β f_β(x)` on `ball β₀ (1/4)` (Track P) is supplied.

2. **Lemma `pinparamv4:row`** ("Differentiating the pin as a physical functional", paper lines
   16102–16196):
   * `pinparamv4_row_family`: for any `C¹` pin kernel `ω` supported in `[-1, 1]` with
     `d₀ = ∫ ω ϑ' ≠ 0`, at every sufficiently large `β₀`, uniformly in `ν ∈ [1/2, 1]`, both
     `ℓ_raw(β) = R10.pinRawCLM a₀ ω (P_b β)` and `ℓ(β) = R10.pinCLM a₀ ω (P_b β) w'_β` are locally
     differentiable in the operator norm of `(𝓗₀ × 𝓗₀) →L[ℂ] ℂ`, with logarithmic derivatives
     `ℓ̇_raw = β₀ • ℓ_raw'` and `ℓ̇ = β₀ • ℓ'` obeying the exact identities `(pinparamv4:exact)`
     and `(pinparamv4:normalized)`, the normalization derivative bound `|β₀ j'_β| ≤ C`, the
     local support estimate `(pinparamv4:localrow)`, and bounded (hence polynomial in `a₀`) dual
     norms `‖ℓ‖ + ‖ℓ̇‖ ≤ C`.
   * `pinparamv4_row_C1_of_deriv_cont`: upgrades local differentiability of `ℓ_raw` and `ℓ` to
     `C¹` in the dual norm `(𝓗₀ × 𝓗₀) →L[ℂ] ℂ` once continuity of `P_b'` and `j'` at `β₀`
     (Track P) is supplied.
-/
import ThermoBlowup.R10Defs
import ThermoBlowup.F0FixedSpace
import ThermoBlowup.ParamMid

open Real Set Filter Topology MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Wave2

/-! ### Section 1: Lemma `pinmodesv4:F0` -/

section PinModesF0

variable {K K' : ℝ → ℝ → ℝ}

/-- Norm of an `Lp ℂ 2 (ouMeasure a)` element represented a.e. by a real function `g` equals
`√(∫ x in Ioi 0, g x ^ 2 * gw a x)`. -/
private lemma norm_toLp_ofReal_ouMeasure {a : ℝ} {F : Lp ℂ 2 (ouMeasure a)} {g : ℝ → ℝ}
    (hae : (F : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (g x : ℂ)) :
    ‖F‖ = Real.sqrt (∫ x in Ioi (0 : ℝ), g x ^ 2 * gw a x) := by
  rw [← Real.sqrt_sq (norm_nonneg F), norm_sq_eq_integral]
  congr 1
  have h1 : (fun x => ‖(F : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a] fun x => g x ^ 2 := by
    filter_upwards [hae] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae h1, integral_ouMeasure a]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  unfold ouW gw
  rw [smul_eq_mul, neg_div]
  ring

set_option maxHeartbeats 800000 in
/-- **Lemma `pinmodesv4:F0` (constructed family, differentiability and norm bound)**:
at every sufficiently large base parameter `β₀`, uniformly in `ν ∈ [1/2, 1]`, the physical fuel
column `F₀(β) = (f_β, 0)` lies in the fixed Gaussian space `𝓗₀ × 𝓗₀` (`a₀ = a(β₀)`) for
`β ∈ ball β₀ (1/2)`, is Fréchet differentiable at every `β ∈ ball β₀ (1/4)` with derivative
`F₀'(β) = (∂_β f_β, 0)`, and obeys equation `(pinmodesv4:F0bound)` on the full half-line `(0, ∞)`:
`‖F₀(β₀)‖ + ‖β₀ • F₀'(β₀)‖ ≤ C (1 + a₀) P_*(a₀)`. -/
theorem pinmodesv4_F0_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a₀ := (mZero K K' β₀ ν).2.2.2.1
      ∃ F₀ : ℝ → Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀),
        (∀ β ∈ ball β₀ (1 / 2),
          ((F₀ β).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
            (fun x => ((asmF K K' β ν (mZero K K' β ν) x : ℝ) : ℂ)) ∧
          (F₀ β).2 = 0) ∧
        (∀ β ∈ ball β₀ (1 / 4),
          ∃ F₀' : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀),
            ((F₀'.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
              (fun x => ((deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β : ℝ) : ℂ)) ∧
            F₀'.2 = 0 ∧
            HasDerivAt F₀ F₀' β) ∧
        ∃ F₀'₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀),
          HasDerivAt F₀ F₀'₀ β₀ ∧
          ‖F₀ β₀‖ + ‖(β₀ : ℝ) • F₀'₀‖ ≤ C * (1 + a₀) * Pstar a₀ := by
  obtain ⟨C, hC0, βF, hF0⟩ := F0_family hF
  obtain ⟨βD, hD⟩ := F0_fixed_space_deriv hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨C, hC0, max (max βF βD) (max βZ βA), fun β₀ hβ₀ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβF, hβD⟩, hβZ, hβA⟩ := hβ₀
  obtain ⟨Fβ, hFrep, hFder⟩ := hD β₀ hβD ν hν
  obtain ⟨-, -, hFbd⟩ := hF0 β₀ hβF ν hν
  obtain ⟨hy, hy0⟩ := hZ β₀ hβZ ν hν
  have F := hA β₀ hβA ν hν _ hy hy0
  have hb0 : 0 < β₀ := F.hβ
  dsimp only
  refine ⟨fun β => (Fβ β, 0), ?_, ?_, ?_⟩
  · intro β hβ
    exact ⟨hFrep β hβ, rfl⟩
  · intro β hβ
    obtain ⟨Fd, hFd_ae, hFd_d⟩ := hFder β hβ
    exact ⟨(Fd, 0), hFd_ae, rfl, hFd_d.prodMk (hasDerivAt_const β 0)⟩
  · obtain ⟨Fd₀, hFd₀_ae, hFd₀_d⟩ := hFder β₀ (mem_ball_self (by norm_num))
    refine ⟨(Fd₀, 0), hFd₀_d.prodMk (hasDerivAt_const β₀ 0), ?_⟩
    have hnorm0 : ‖(Fβ β₀, (0 : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))‖ =
        Real.sqrt (∫ x in Ioi (0 : ℝ),
          asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw (mZero K K' β₀ ν).2.2.2.1 x) := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact norm_toLp_ofReal_ouMeasure (hFrep β₀ (mem_ball_self (by norm_num)))
    have hnorm1 : ‖(β₀ : ℝ) • (Fd₀, (0 : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))‖ =
        Real.sqrt (∫ x in Ioi (0 : ℝ),
          (β₀ * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β₀) ^ 2 *
            gw (mZero K K' β₀ ν).2.2.2.1 x) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0,
        Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        norm_toLp_ofReal_ouMeasure hFd₀_ae]
      have hsq : (fun x => (β₀ * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β₀) ^ 2 *
          gw (mZero K K' β₀ ν).2.2.2.1 x) =
          fun x => β₀ ^ 2 * (deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β₀ ^ 2 *
            gw (mZero K K' β₀ ν).2.2.2.1 x) := funext fun x => by ring
      rw [hsq, integral_const_mul, Real.sqrt_mul (sq_nonneg β₀), Real.sqrt_sq hb0.le]
    rw [hnorm0, hnorm1]
    exact hFbd

set_option maxHeartbeats 1200000 in
/-- **`C¹` upgrade for Lemma `pinmodesv4:F0`**: once pointwise continuity of
`β ↦ ∂_β f_β(x)` on `ball β₀ (1/4)` (from Track P) is available, the fixed-space fuel column
`F₀ : ℝ → 𝓗₀ × 𝓗₀` has a continuous Fréchet derivative on `ball β₀ (1/4)` by dominated
convergence (`lp_continuousAt_of_dominated`). -/
theorem pinmodesv4_F0_C1_of_deriv_cont (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a₀ := (mZero K K' β₀ ν).2.2.2.1
      (∀ x ≥ 0, ∀ β ∈ ball β₀ (1 / 4),
        ContinuousAt (fun b => deriv (fun t => asmF K K' t ν (mZero K K' t ν) x) b) β) →
      ∃ F₀ F₀' : ℝ → Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀),
        (∀ β ∈ ball β₀ (1 / 2),
          ((F₀ β).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
            (fun x => ((asmF K K' β ν (mZero K K' β ν) x : ℝ) : ℂ)) ∧
          (F₀ β).2 = 0) ∧
        ∀ β ∈ ball β₀ (1 / 4),
          ((F₀' β).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
            (fun x => ((deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β : ℝ) : ℂ)) ∧
          (F₀' β).2 = 0 ∧
          HasDerivAt F₀ (F₀' β) β ∧
          ContinuousAt F₀' β := by
  obtain ⟨β₂, hB⟩ := F0_pointwise_bounds hF
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max β₂ βC) (max βZ βA) + 1, fun β₀ hβ₀ ν hν hcont_d => ?_⟩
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
  have F₀_asm := (hgood β₀ (by linarith)).2.2
  set a₀ := (mZero K K' β₀ ν).2.2.2.1 with ha₀_def
  have ha1 : 1 ≤ a₀ := by linarith [F₀_asm.ha]
  -- Compact bounds for `P_*` and `cutZ` on `[β₀ - 1/2, β₀ + 1/2]`
  have hPc : ContinuousOn (fun β => Pstar (mZero K K' β ν).2.2.2.1)
      (Icc (β₀ - 1 / 2) (β₀ + 1 / 2)) := by
    intro β hβ
    obtain ⟨_, h2, _⟩ := hgood β hβ.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPd, _, _⟩ := hC β h2 ν hν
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
  set A := 4 * Pm with hA_def
  set B := 80000 * (2 + Zm) * Pm / (β₀ - 1 / 2) with hB_def
  have hB0 : 0 ≤ B := by positivity
  -- Build clamped families `Fc` and `Fd_c` so `lp_C1_of_dominated` applies directly
  let cl : ℝ → ℝ := fun β => max (β₀ - 1 / 2) (min β (β₀ + 1 / 2))
  have hclJ : ∀ β, cl β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) := fun β =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcl_id : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), cl β = β := fun β hβ => by
    simp only [cl, min_eq_left hβ.2, max_eq_right hβ.1]
  let f : ℝ → ℝ → ℝ := fun β x => asmF K K' β ν (mZero K K' β ν) x
  let Fc : ℝ → ℝ → ℂ := fun β x => if 0 ≤ x then ((f (cl β) x : ℝ) : ℂ) else 0
  let F'c : ℝ → ℝ → ℂ := fun β x =>
    if 0 ≤ x then ((deriv (fun t => f t x) (cl β) : ℝ) : ℂ) else 0
  have hpos : ∀ᵐ x ∂(ouMeasure a₀), 0 < x := ae_ouMeasure_of_pos (b := a₀) (fun x hx => hx)
  have hder_J : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), ∀ x ≥ 0,
      HasDerivAt (fun t => f t x) (deriv (fun t => f t x) β) β ∧
      |deriv (fun t => f t x) β| ≤ B * (1 + x) ^ 2 := by
    intro β hβ x hx
    obtain ⟨h2, -, Fb⟩ := hgood β hβ.1
    obtain ⟨-, -, fd, hfd, hfdb⟩ := (hB β h2 ν hν).2 x hx
    rw [hfd.deriv]
    refine ⟨hfd, ?_⟩
    have hb : 0 < β := by linarith [hβ.1]
    have hP0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by linarith [Fb.hPb]
    have hk : 80000 * (2 + cutZ (β * exp (1 / 24))) * Pstar (mZero K K' β ν).2.2.2.1 ≤
        80000 * (2 + Zm) * Pm :=
      mul_le_mul (by linarith [hZle β hβ]) (hPle β hβ) hP0 (by positivity)
    have h1 : |fd| * β ≤ 80000 * (2 + Zm) * Pm * (1 + x) ^ 2 := by
      have e : |fd| * β = |β * fd| := by rw [abs_mul, abs_of_pos hb]; ring
      rw [e]
      exact hfdb.trans (mul_le_mul_of_nonneg_right hk (by positivity))
    have h2' : |fd| * (β₀ - 1 / 2) ≤ |fd| * β :=
      mul_le_mul_of_nonneg_left (by linarith [hβ.1]) (abs_nonneg _)
    rw [hB_def, div_mul_eq_mul_div, le_div_iff₀ hlow]
    linarith
  have hFcm : ∀ β, MemLp (Fc β) 2 (ouMeasure a₀) := by
    intro β
    have hmeas : AEStronglyMeasurable (Fc β) (ouMeasure a₀) := by
      have h1 : ContinuousOn (Fc β) (Ioi 0) := by
        have h3 : ContinuousOn (fun x => ((f (cl β) x : ℝ) : ℂ)) (Ioi 0) :=
          Complex.continuous_ofReal.comp_continuousOn
            (((hB _ (hgood _ (hclJ β).1).1 ν hν).1).mono Ioi_subset_Ici_self)
        exact h3.congr fun x hx => by simp only [Fc, le_of_lt (mem_Ioi.mp hx), ↓reduceIte]
      exact (h1.aestronglyMeasurable measurableSet_Ioi).mono_ac (ouMeasure_ac' a₀)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine Integrable.mono' (integrable_poly4_ouMeasure ha1 (A ^ 2)) (hmeas.norm.pow 2) ?_
    filter_upwards [hpos] with x hx
    obtain ⟨hf0, hfP, -⟩ := (hB _ (hgood _ (hclJ β).1).1 ν hν).2 x hx.le
    have hr : |f (cl β) x| ≤ A * (1 + x) ^ 2 := by
      rw [abs_of_pos hf0, hA_def]
      exact hfP.trans (by have := hPle (cl β) (hclJ β); gcongr)
    simp only [Fc, hx.le, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_abs]
    calc |f (cl β) x| ^ 2 ≤ (A * (1 + x) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr 2
      _ = A ^ 2 * (1 + x) ^ 4 := by ring
  have hg2 : Integrable (fun x => (B * (1 + x) ^ 2) ^ 2) (ouMeasure a₀) := by
    refine (integrable_poly4_ouMeasure ha1 (B ^ 2)).congr (ae_of_all _ fun x => ?_)
    ring
  have hF'cm : ∀ β, MemLp (F'c β) 2 (ouMeasure a₀) := by
    intro β
    set β' := cl β with hβ'_def
    have hβ'J : β' ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) := hclJ β
    have hmeas : AEStronglyMeasurable (F'c β) (ouMeasure a₀) := by
      have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n => by
            simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
      have hlim : ∀ x, Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))⁻¹ •
          ((if 0 ≤ x then ((f (β' + 1 / ((n : ℝ) + 1)) x : ℝ) : ℂ) else 0) -
            (if 0 ≤ x then ((f β' x : ℝ) : ℂ) else 0))) atTop (𝓝 (F'c β x)) := by
        intro x
        by_cases hx : 0 ≤ x
        · simp only [F'c, hx, ↓reduceIte, ← hβ'_def]
          have hd := (hder_J β' hβ'J x hx).1.ofReal_comp
          exact hd.tendsto_slope_zero.comp hseq
        · simp only [F'c, hx, ↓reduceIte, sub_self, smul_zero]
          exact tendsto_const_nhds
      have hqm : ∀ n : ℕ, AEStronglyMeasurable (fun x => (1 / ((n : ℝ) + 1))⁻¹ •
          ((if 0 ≤ x then ((f (β' + 1 / ((n : ℝ) + 1)) x : ℝ) : ℂ) else 0) -
            (if 0 ≤ x then ((f β' x : ℝ) : ℂ) else 0))) (ouMeasure a₀) := by
        intro n
        have hposn : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have h1 : ContinuousOn (fun x => if 0 ≤ x then
            ((f (β' + 1 / ((n : ℝ) + 1)) x : ℝ) : ℂ) else 0) (Ioi 0) := by
          have hc := (hB (β' + 1 / ((n : ℝ) + 1))
            (hgood (β' + 1 / ((n : ℝ) + 1)) (by linarith [hβ'J.1])).1 ν hν).1
          exact (Complex.continuous_ofReal.comp_continuousOn (hc.mono Ioi_subset_Ici_self)).congr
            fun x hx => by simp only [f, Function.comp_apply, le_of_lt (mem_Ioi.mp hx), ↓reduceIte]
        have h0 : ContinuousOn (fun x => if 0 ≤ x then ((f β' x : ℝ) : ℂ) else 0) (Ioi 0) := by
          have hc := (hB β' (hgood β' hβ'J.1).1 ν hν).1
          exact (Complex.continuous_ofReal.comp_continuousOn (hc.mono Ioi_subset_Ici_self)).congr
            fun x hx => by simp only [f, Function.comp_apply, le_of_lt (mem_Ioi.mp hx), ↓reduceIte]
        have hsub : AEStronglyMeasurable
            (fun x => (if 0 ≤ x then ((f (β' + 1 / ((n : ℝ) + 1)) x : ℝ) : ℂ) else 0) -
              (if 0 ≤ x then ((f β' x : ℝ) : ℂ) else 0)) (ouMeasure a₀) :=
          ((h1.aestronglyMeasurable measurableSet_Ioi).mono_ac (ouMeasure_ac' a₀)).sub
            ((h0.aestronglyMeasurable measurableSet_Ioi).mono_ac (ouMeasure_ac' a₀))
        exact hsub.const_smul ((1 / ((n : ℝ) + 1))⁻¹)
      exact aestronglyMeasurable_of_tendsto_ae (u := atTop) hqm (ae_of_all _ hlim)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine Integrable.mono' hg2 (hmeas.norm.pow 2) (ae_of_all _ fun x => ?_)
    have hbd : ‖F'c β x‖ ≤ B * (1 + x) ^ 2 := by
      by_cases hx : 0 ≤ x
      · simp only [F'c, hx, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        exact (hder_J (cl β) (hclJ β) x hx).2
      · simp only [F'c, hx, ↓reduceIte, norm_zero]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hC1 := lp_C1_of_dominated (μ := ouMeasure a₀) (F := Fc) (F' := F'c)
    (g := fun x => B * (1 + x) ^ 2) (β₀ := β₀) (δ := 1 / 4) hFcm hF'cm
    (fun x β hβ => by
      rw [mem_ball, Real.dist_eq] at hβ
      have hβJ : β ∈ Ioo (β₀ - 1 / 2) (β₀ + 1 / 2) :=
        ⟨by linarith [(abs_lt.mp hβ).1], by linarith [(abs_lt.mp hβ).2]⟩
      by_cases hx : 0 ≤ x
      · have hd := (hder_J β (Ioo_subset_Icc_self hβJ) x hx).1.ofReal_comp
        have hev : (fun s => Fc s x) =ᶠ[𝓝 β] fun s => ((f s x : ℝ) : ℂ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hβJ] with s hs
          simp only [Fc, hx, ↓reduceIte, hcl_id s (Ioo_subset_Icc_self hs)]
        have hF'eq : F'c β x = ((deriv (fun t => f t x) β : ℝ) : ℂ) := by
          simp only [F'c, hx, ↓reduceIte, hcl_id β (Ioo_subset_Icc_self hβJ)]
        rw [hF'eq]
        exact hd.congr_of_eventuallyEq hev
      · have e : (fun s => Fc s x) = fun _ => (0 : ℂ) := funext fun s => by simp only [Fc, hx, ↓reduceIte]
        have hF'eq : F'c β x = 0 := by simp only [F'c, hx, ↓reduceIte]
        rw [e, hF'eq]
        exact hasDerivAt_const β 0)
    (fun x β hβ => by
      have hβ_mem := hβ
      rw [mem_ball, Real.dist_eq] at hβ
      have hβJ : β ∈ Ioo (β₀ - 1 / 2) (β₀ + 1 / 2) :=
        ⟨by linarith [(abs_lt.mp hβ).1], by linarith [(abs_lt.mp hβ).2]⟩
      by_cases hx : 0 ≤ x
      · have hc := Complex.continuous_ofReal.continuousAt.comp (hcont_d x hx β hβ_mem)
        have hev : (fun b => F'c b x) =ᶠ[𝓝 β]
            fun b => ((deriv (fun t => f t x) b : ℝ) : ℂ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hβJ] with b hb
          simp only [F'c, hx, ↓reduceIte, hcl_id b (Ioo_subset_Icc_self hb)]
        exact hc.congr hev.symm
      · have e : (fun b => F'c b x) = fun _ => (0 : ℂ) := funext fun b => by simp only [F'c, hx, ↓reduceIte]
        rw [e]
        exact continuousAt_const)
    (fun x β _ => by
      by_cases hx : 0 ≤ x
      · simp only [F'c, hx, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        exact (hder_J (cl β) (hclJ β) x hx).2
      · simp only [F'c, hx, ↓reduceIte, norm_zero]; positivity)
    hg2
  refine ⟨fun β => ((hFcm β).toLp (Fc β), 0), fun β => ((hF'cm β).toLp (F'c β), 0), ?_, ?_⟩
  · intro β hβ
    rw [mem_ball, Real.dist_eq] at hβ
    have hβJ : β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
      ⟨by linarith [(abs_lt.mp hβ).1], by linarith [(abs_lt.mp hβ).2]⟩
    refine ⟨?_, rfl⟩
    filter_upwards [(hFcm β).coeFn_toLp, hpos] with x hx hx0
    rw [hx]
    simp only [Fc, hx0.le, ↓reduceIte, hcl_id β hβJ, f]
  · intro β hβ
    obtain ⟨hd, hc⟩ := hC1 β hβ
    rw [mem_ball, Real.dist_eq] at hβ
    have hβJ : β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
      ⟨by linarith [(abs_lt.mp hβ).1], by linarith [(abs_lt.mp hβ).2]⟩
    refine ⟨?_, rfl, hd.prodMk (hasDerivAt_const β 0), hc.prodMk continuousAt_const⟩
    filter_upwards [(hF'cm β).coeFn_toLp, hpos] with x hx hx0
    rw [hx]
    simp only [F'c, hx0.le, ↓reduceIte, hcl_id β hβJ, f]

end PinModesF0

/-! ### Section 2: Helper lemmas for Lemma `pinparamv4:row` -/

section PinRowHelpers

/-- If `ω : ℝ → ℝ` is `C¹` and vanishes for `|η| ≥ 1`, then `ω'` also vanishes for `|η| ≥ 1`. -/
private lemma deriv_eq_zero_of_support {ω ω' : ℝ → ℝ} (hω'c : Continuous ω')
    (hωd : ∀ η, HasDerivAt ω (ω' η) η) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    ∀ η, 1 ≤ |η| → ω' η = 0 := by
  have hgt : ∀ η, 1 < |η| → ω' η = 0 := by
    intro η hη
    have hopen : IsOpen {t : ℝ | 1 < |t|} := isOpen_lt continuous_const continuous_abs
    have hev : ω =ᶠ[𝓝 η] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hη] with t ht
      exact hωs t (le_of_lt ht)
    exact (hωd η).unique ((hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq hev)
  intro η hη
  rcases eq_or_lt_of_le hη with heq | hlt
  · have hpos_or_neg : η = 1 ∨ η = -1 := by
      rcases le_total 0 η with h0 | h0
      · left; rw [abs_of_nonneg h0] at heq; exact heq.symm
      · right; rw [abs_of_nonpos h0] at heq; linarith
    rcases hpos_or_neg with rfl | rfl
    · have hseq : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => ω' (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (ω' 1)) :=
        hω'c.continuousAt.tendsto.comp hseq
      have h2 : (fun n : ℕ => ω' (1 + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
        funext n
        apply hgt
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        rw [abs_of_pos (by linarith)]; linarith
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · have hseq : Tendsto (fun n : ℕ => -(1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1)) := by
        simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => ω' (-1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (ω' (-1))) :=
        hω'c.continuousAt.tendsto.comp hseq
      have h2 : (fun n : ℕ => ω' (-1 - 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
        funext n
        apply hgt
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        rw [abs_of_neg (by linarith)]; linarith
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
  · exact hgt η hlt

/-- The real-linear continuous map `w ↦ (c : ℂ) • (innerSL ℂ w).comp (snd ℂ 𝓗 𝓗)` from `𝓗` to the
complex dual `(𝓗 × 𝓗) →L[ℂ] ℂ`, with operator norm bounded by `|c|`. -/
private noncomputable def pinEvalMap (a : ℝ) (c : ℝ) :
    Lp ℂ 2 (ouMeasure a) →L[ℝ] ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun w => ((c : ℂ) •
        (innerSL ℂ w).comp (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))))
      map_add' := fun w₁ w₂ => by
        refine ContinuousLinearMap.ext fun U => ?_
        simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', innerSL_apply_apply, inner_add_left, smul_eq_mul, mul_add]
      map_smul' := fun r w => by
        refine ContinuousLinearMap.ext fun U => ?_
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          innerSL_apply_apply, RingHom.id_apply, smul_eq_mul]
        have h1 : inner ℂ (r • w) U.2 = (r : ℂ) * inner ℂ w U.2 := by
          rw [show r • w = ((r : ℂ) • w) from (Complex.coe_smul r w).symm, inner_smul_left,
            Complex.conj_ofReal]
        rw [h1, Complex.real_smul]; ring }
    |c|
    (fun w => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcs : ‖inner ℂ w U.2‖ ≤ ‖w‖ * ‖U.2‖ := norm_inner_le_norm w U.2
      have hU2 : ‖U.2‖ ≤ ‖U‖ := norm_snd_le U
      have h1 : ‖inner ℂ w U.2‖ ≤ ‖w‖ * ‖U‖ :=
        hcs.trans (mul_le_mul_of_nonneg_left hU2 (norm_nonneg w))
      calc |c| * ‖inner ℂ w U.2‖ ≤ |c| * (‖w‖ * ‖U‖) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
        _ = |c| * ‖w‖ * ‖U‖ := by ring)

private lemma norm_pinEvalMap_apply_le (a c : ℝ) (w : Lp ℂ 2 (ouMeasure a)) :
    ‖pinEvalMap a c w‖ ≤ |c| * ‖w‖ :=
  ((pinEvalMap a c).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (abs_nonneg c) _) (norm_nonneg w))

private lemma pinRawCLM_congr_P {a : ℝ} {ω : ℝ → ℝ} {P₁ P₂ : ℝ} (hP : P₁ = P₂)
    (h1 : 0 < P₁) (h2 : 0 < P₂) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    R10.pinRawCLM a ω P₁ h1 hω hωs = R10.pinRawCLM a ω P₂ h2 hω hωs := by
  subst hP; rfl

/-- Gaussian weight lower bound on the pin support: if `|c₀ + P(x - 1)| ≤ 1`, `P ≥ 4(1 + |c₀|) a`,
and `a ≥ 1`, then `ouW a x ≥ exp (-2) * exp (-a / 2)`. -/
private lemma ouW_pin_lower {a P x : ℝ} (ha : 1 ≤ a) (hP : 4 * (1 + |innerC0|) * a ≤ P)
    (hx : |innerC0 + P * (x - 1)| ≤ 1) :
    exp (-2 : ℝ) * exp (-(a / 2)) ≤ ouW a x := by
  have hP0 : 0 < P := by nlinarith [abs_nonneg innerC0]
  have hdx : |x - 1| ≤ (1 + |innerC0|) / P := by
    have h1 : |P * (x - 1)| ≤ 1 + |innerC0| := by
      have e : P * (x - 1) = (innerC0 + P * (x - 1)) - innerC0 := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hP0] at h1
    rwa [le_div_iff₀ hP0, mul_comm]
  have hdx1 : |x - 1| ≤ 1 / (4 * a) := by
    refine hdx.trans ?_
    rw [div_le_div_iff₀ hP0 (by positivity)]
    have : 4 * a * (1 + |innerC0|) = 4 * (1 + |innerC0|) * a := by ring
    linarith
  have hdx_le_half : |x - 1| ≤ 1 / 4 := hdx1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hx2 : x ^ 2 ≤ 1 + 3 * |x - 1| := by
    have h1 : x ≤ 1 + |x - 1| := by linarith [(abs_le.mp (le_refl |x - 1|)).2, le_abs_self (x - 1)]
    have h2 : 0 ≤ x := by linarith [(abs_le.mp hdx_le_half).1]
    have h3 : x ^ 2 ≤ (1 + |x - 1|) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : |x - 1| ^ 2 ≤ |x - 1| := by nlinarith [abs_nonneg (x - 1)]
    nlinarith
  have hax2 : a * x ^ 2 / 2 ≤ a / 2 + 2 := by
    have h1 : a * |x - 1| ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hdx1 (by linarith : 0 ≤ a)
      have e : a * (1 / (4 * a)) = 1 / 4 := by field_simp
      linarith
    nlinarith
  unfold ouW
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

/-- `L²(ouMeasure a)` norm bound for a pin-supported weighted kernel `x ↦ g(c₀ + P(x - 1)) / ouW a x`. -/
private lemma norm_toLp_pin_kernel_le {a P : ℝ} {g : ℝ → ℝ} (ha : 1 ≤ a) (hP0 : 0 < P)
    (hPa : 4 * (1 + |innerC0|) * a ≤ P) (hPexp : exp (a / 2) ≤ P)
    (hg : Continuous g) (hgs : ∀ η, 1 ≤ |η| → g η = 0)
    (hmem : MemLp (fun x => ((g (innerC0 + P * (x - 1)) / ouW a x : ℝ) : ℂ)) 2 (ouMeasure a)) :
    ‖hmem.toLp (fun x => ((g (innerC0 + P * (x - 1)) / ouW a x : ℝ) : ℂ))‖ ≤
      Real.sqrt (exp 2 * ∫ η, g η ^ 2) := by
  rw [norm_toLp_ofReal_ouMeasure hmem.coeFn_toLp]
  apply Real.sqrt_le_sqrt
  have hpos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x := by
    intro x hx
    have h1 : |P * (x - 1)| ≤ 1 + |innerC0| := by
      have e : P * (x - 1) = (innerC0 + P * (x - 1)) - innerC0 := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hP0] at h1
    have h2 : P * (1 - x) ≤ 1 + |innerC0| := by
      have : 1 - x ≤ |x - 1| := by linarith [neg_abs_le (x - 1)]
      nlinarith
    have h3 : 1 - x ≤ 1 / 4 := by
      have : P * (1 - x) ≤ P * (1 / 4) := by nlinarith [abs_nonneg innerC0]
      exact le_of_mul_le_mul_left this hP0
    linarith
  have hint_rhs : Integrable (fun x => (exp 2 * P) * g (innerC0 + P * (x - 1)) ^ 2) := by
    have h1 := pin_prod_integrable (ω := fun η => g η ^ 2) (V := fun _ => exp 2 * P) (c := innerC0)
      hP0 (hg.pow 2) (fun η hη => by simp [hgs η hη]) (fun _ _ => continuousAt_const)
    exact h1.congr (Eventually.of_forall fun x => by ring)
  have hint_lhs : IntegrableOn (fun x => (g (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x)
      (Ioi 0) := by
    have h1 : Continuous (fun x => (g (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x) :=
      (((hg.comp (by fun_prop)).div (continuous_ouW a) fun x => (ouW_pos a x).ne').pow 2).mul
        (continuous_gw a)
    have hsupp : HasCompactSupport
        (fun x => (g (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x) := by
      have hc := pin_prod_hasCompactSupport (ω := g) (V := fun _ => (1 : ℝ)) (c := innerC0) hP0 hgs
      refine HasCompactSupport.of_support_subset_isCompact hc fun x hx => subset_tsupport _ ?_
      simp only [Function.mem_support, ne_eq, mul_one] at hx ⊢
      intro h0; apply hx; simp [h0]
    exact (h1.integrable_of_hasCompactSupport hsupp).integrableOn
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      (g (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x ≤
        (exp 2 * P) * g (innerC0 + P * (x - 1)) ^ 2 := by
    intro x _
    by_cases hx : |innerC0 + P * (x - 1)| ≤ 1
    · have hlow := ouW_pin_lower ha hPa hx
      have hgw : ouW a x = gw a x := by unfold ouW gw; rw [neg_div]
      have hposw : 0 < ouW a x := ouW_pos a x
      have e : (g (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x =
          (ouW a x)⁻¹ * g (innerC0 + P * (x - 1)) ^ 2 := by
        rw [hgw]; field_simp
      rw [e]
      have hinv : (ouW a x)⁻¹ ≤ exp 2 * P := by
        have h1 : (ouW a x)⁻¹ ≤ (exp (-2 : ℝ) * exp (-(a / 2)))⁻¹ :=
          inv_anti₀ (by positivity) hlow
        have h2 : (exp (-2 : ℝ) * exp (-(a / 2)))⁻¹ = exp 2 * exp (a / 2) := by
          rw [mul_inv, exp_neg, exp_neg, inv_inv, inv_inv]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hPexp (exp_pos 2).le)
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    · push Not at hx
      rw [hgs _ hx.le]
      simp
  calc ∫ x in Ioi (0 : ℝ), (g (innerC0 + P * (x - 1)) / ouW a x) ^ 2 * gw a x
      ≤ ∫ x in Ioi (0 : ℝ), (exp 2 * P) * g (innerC0 + P * (x - 1)) ^ 2 :=
        setIntegral_mono_on hint_lhs hint_rhs.integrableOn measurableSet_Ioi hpt
    _ = (exp 2 * P) * ∫ x in Ioi (0 : ℝ), g (innerC0 + P * (x - 1)) ^ 2 :=
        integral_const_mul _ _
    _ = (exp 2 * P) * ∫ x, g (innerC0 + P * (x - 1)) ^ 2 := by
        congr 1
        have h1 := pin_setIntegral_eq (ω := fun η => g η ^ 2) (V := fun _ => (1 : ℝ)) (c := innerC0)
          (P := P) (fun η hη => by simp [hgs η hη]) hpos
        simpa using h1
    _ = exp 2 * ∫ η, g η ^ 2 := by
        rw [integral_comp_pin (fun η => g η ^ 2) innerC0 hP0]
        field_simp

set_option maxHeartbeats 1500000 in
/-- Abstract fixed-space differentiation of the raw pin functional `ℓ_raw(β) = pinRawCLM a₀ ω (P β)`
in the operator norm of `(𝓗₀ × 𝓗₀) →L[ℂ] ℂ`, yielding exact equation `(pinparamv4:exact)`,
the local support bound, the dual norm bound, and (when `P'` is continuous) `C¹` continuity. -/
private theorem pinRaw_deriv_abstract {a₀ : ℝ} (ha₀ : 1 ≤ a₀) {ω ω' : ℝ → ℝ}
    (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {P : ℝ → ℝ} {β₀ P' : ℝ}
    (_hPcont : ContinuousOn P (Icc (β₀ - 1 / 2) (β₀ + 1 / 2)))
    (hPpos : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), 4 * (1 + |innerC0|) * a₀ ≤ P β)
    (hPder : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), ∃ D, HasDerivAt P D β ∧ |D| ≤ P')
    (hP'0 : 0 ≤ P') :
    let Pcl : ℝ → ℝ := fun β => max (P (max (β₀ - 1 / 2) (min β (β₀ + 1 / 2)))) 1
    let hPcl : ∀ β, 0 < Pcl β := fun _ => lt_of_lt_of_le one_pos (le_max_right _ _)
    let ℓ_raw : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ :=
      fun β => R10.pinRawCLM a₀ ω (Pcl β) (hPcl β) hω hωs
    let d₀ := ∫ η, ω η * deriv innerTheta η
    ∀ β ∈ ball β₀ (1 / 4),
      Pcl β = P β ∧
      ∃ ℓ_raw' : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ,
        HasDerivAt ℓ_raw ℓ_raw' β ∧
        (∀ (U : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)),
          U.2 ∈ formDomain (lt_of_lt_of_le one_pos ha₀) →
          ℓ_raw' U = ((deriv P β / (P β * d₀) : ℝ) : ℂ) *
            ∫ x in Ioi (0 : ℝ),
              ((((innerC0 + P β * (x - 1) - innerC0) *
                  ω' (innerC0 + P β * (x - 1)) : ℝ) : ℂ) *
                ouRep (lt_of_lt_of_le one_pos ha₀) U.2 x)) ∧
        (∀ (U : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) (S : ℝ),
          U.2 ∈ formDomain (lt_of_lt_of_le one_pos ha₀) →
          (∀ x, |innerC0 + P β * (x - 1)| ≤ 1 →
            ‖ouRep (lt_of_lt_of_le one_pos ha₀) U.2 x‖ ≤ S) →
          ‖ℓ_raw' U‖ ≤ |d₀|⁻¹ * |deriv P β / P β| * (1 + |innerC0|) * (∫ η, |ω' η|) * S / P β) ∧
        (exp (a₀ / 2) ≤ P β →
          ‖ℓ_raw β‖ ≤ |d₀|⁻¹ * Real.sqrt (exp 2 * ∫ η, ω η ^ 2) ∧
          ‖ℓ_raw'‖ ≤ |d₀|⁻¹ * |deriv P β / P β| * (1 + |innerC0|) *
            Real.sqrt (exp 2 * ∫ η, ω' η ^ 2)) := by
  intro Pcl hPcl ℓ_raw d₀
  have ha0 : 0 < a₀ := lt_of_lt_of_le one_pos ha₀
  have hω's : ∀ η, 1 ≤ |η| → ω' η = 0 := deriv_eq_zero_of_support hω' hωd hωs
  let cl : ℝ → ℝ := fun β => max (β₀ - 1 / 2) (min β (β₀ + 1 / 2))
  have hclJ : ∀ β, cl β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) := fun β =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcl_id : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), cl β = β := fun β hβ => by
    simp only [cl, min_eq_left hβ.2, max_eq_right hβ.1]
  have hPcl_eq : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), Pcl β = P β := fun β hβ => by
    have hcl := hcl_id β hβ
    dsimp only [cl] at hcl
    dsimp only [Pcl]
    rw [hcl]
    have h4 : 1 ≤ P β := by
      have := hPpos β hβ
      nlinarith [abs_nonneg innerC0]
    exact max_eq_left h4
  have hPcl_ge : ∀ β, 4 * (1 + |innerC0|) * a₀ ≤ Pcl β := fun β => by
    dsimp only [Pcl]
    exact (hPpos (cl β) (hclJ β)).trans (le_max_left _ _)
  -- Common compact physical support `[1/2, 2]` for all `β`
  have hsupp_all : ∀ β x, |innerC0 + Pcl β * (x - 1)| ≤ 1 → x ∈ Icc (1 / 2 : ℝ) 2 := by
    intro β x hx
    have hP4 := hPcl_ge β
    have hP0 := hPcl β
    have h1 : |Pcl β * (x - 1)| ≤ 1 + |innerC0| := by
      have e : Pcl β * (x - 1) = (innerC0 + Pcl β * (x - 1)) - innerC0 := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hP0] at h1
    have h2 : |x - 1| ≤ 1 / 4 := by
      have : Pcl β * |x - 1| ≤ Pcl β * (1 / 4) := by nlinarith [abs_nonneg innerC0]
      exact le_of_mul_le_mul_left this hP0
    constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
  -- Define kernel family `W(β, x) = pinWeight a₀ ω (Pcl β) x` and derivative `W'(β, x)`
  let W : ℝ → ℝ → ℂ := fun β x => R10.pinWeight a₀ ω (Pcl β) x
  let W' : ℝ → ℝ → ℂ := fun β x =>
    ((deriv P β * (x - 1) * ω' (innerC0 + Pcl β * (x - 1)) / ouW a₀ x : ℝ) : ℂ)
  have hWm : ∀ β, MemLp (W β) 2 (ouMeasure a₀) := fun β =>
    R10.memLp_pinWeight a₀ (hPcl β) hω hωs
  have hW'm : ∀ β, MemLp (W' β) 2 (ouMeasure a₀) := by
    intro β
    have hcont : Continuous (W' β) :=
      Complex.continuous_ofReal.comp
        ((((continuous_const.mul (continuous_id.sub continuous_const)).mul
          (hω'.comp (by fun_prop))).div (continuous_ouW a₀) fun x => (ouW_pos a₀ x).ne'))
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    have hsq : Continuous (fun x => ouW a₀ x * ‖W' β x‖ ^ 2) :=
      (continuous_ouW a₀).mul (hcont.norm.pow 2)
    have hsupp : HasCompactSupport (fun x => ouW a₀ x * ‖W' β x‖ ^ 2) := by
      have hc := pin_prod_hasCompactSupport (ω := ω') (V := fun _ => (1 : ℝ)) (c := innerC0)
        (hPcl β) hω's
      refine HasCompactSupport.of_support_subset_isCompact hc fun x hx => subset_tsupport _ ?_
      simp only [Function.mem_support, ne_eq, mul_one] at hx ⊢
      intro h0; apply hx; simp [W', h0]
    have hint : IntegrableOn (fun x => ouW a₀ x * ‖W' β x‖ ^ 2) (Ioi 0) :=
      (hsq.integrable_of_hasCompactSupport hsupp).integrableOn
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a₀)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (ouW_pos a₀ x).le, mul_comm]
  -- Uniform compactly supported envelope `g` for `‖W' t x‖`
  obtain ⟨Mω', hMω'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hω'.continuousOn : ContinuousOn ω' (Icc (-1 : ℝ) 1))
  have hMω'0 : 0 ≤ Mω' := (norm_nonneg _).trans (hMω' 0 ⟨by norm_num, by norm_num⟩)
  set Cenv : ℝ := P' * Mω' / ouW a₀ 2 with hCenv_def
  have hCenv0 : 0 ≤ Cenv := by positivity [ouW_pos a₀ 2]
  let g : ℝ → ℝ := fun x => if x ∈ Icc (1 / 2 : ℝ) 2 then Cenv else 0
  have hg2 : Integrable (fun x => g x ^ 2) (ouMeasure a₀) := by
    have h1 : Integrable (fun x : ℝ => Cenv ^ 2 * (1 + x) ^ 4) (ouMeasure a₀) :=
      integrable_poly4_ouMeasure ha₀ (Cenv ^ 2)
    have hmeas : AEStronglyMeasurable (fun x => g x ^ 2) (ouMeasure a₀) := by
      have hm : Measurable (fun x => g x ^ 2) :=
        (measurable_const.ite measurableSet_Icc measurable_const).pow_const 2
      exact hm.aestronglyMeasurable
    refine Integrable.mono' h1 hmeas ?_
    filter_upwards [ae_ouMeasure_of_pos (b := a₀) (fun x hx => hx)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hxI : x ∈ Icc (1 / 2 : ℝ) 2
    · simp only [g, hxI, ↓reduceIte]
      have h14 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
      exact le_mul_of_one_le_right (sq_nonneg Cenv) h14
    · simp only [g, hxI, ↓reduceIte, sq, mul_zero]; positivity
  -- Now prove the claim for every `β ∈ ball β₀ (1/4)`
  intro β hβ
  have hβ' := hβ
  rw [mem_ball, Real.dist_eq] at hβ'
  have hβJ : β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
    ⟨by linarith [(abs_lt.mp hβ').1], by linarith [(abs_lt.mp hβ').2]⟩
  have hPclβ : Pcl β = P β := hPcl_eq β hβJ
  refine ⟨hPclβ, ?_⟩
  -- Differentiate `b ↦ (hWm b).toLp (W b)` in `L²(ouMeasure a₀)` via `lp_hasDerivAt_of_dominated`
  have hW_deriv : HasDerivAt (fun b => (hWm b).toLp (W b)) ((hW'm β).toLp (W' β)) β := by
    refine lp_hasDerivAt_of_dominated (δ := 1 / 4) (by norm_num) hWm (hW'm β) ?_ ?_ hg2
    · intro x t ht
      rw [mem_ball, Real.dist_eq] at ht
      have htJ : t ∈ Ioo (β₀ - 1 / 2) (β₀ + 1 / 2) :=
        ⟨by linarith [(abs_lt.mp ht).1, (abs_lt.mp hβ').1],
          by linarith [(abs_lt.mp ht).2, (abs_lt.mp hβ').2]⟩
      obtain ⟨Dt, hDt, -⟩ := hPder t (Ioo_subset_Icc_self htJ)
      have hDt' : HasDerivAt P (deriv P t) t := by rwa [← hDt.deriv] at hDt
      have hPcl_d : HasDerivAt Pcl (deriv P t) t := by
        refine hDt'.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds htJ] with s hs
        exact hPcl_eq s (Ioo_subset_Icc_self hs)
      have harg : HasDerivAt (fun s => innerC0 + Pcl s * (x - 1)) (deriv P t * (x - 1)) t :=
        (hPcl_d.mul_const (x - 1)).const_add innerC0
      have hcomp := (hωd (innerC0 + Pcl t * (x - 1))).comp t harg
      have hdiv := (hcomp.div_const (ouW a₀ x)).ofReal_comp
      refine hdiv.congr_deriv ?_
      simp only [W']
      congr 1; ring
    · intro x t ht
      rw [mem_ball, Real.dist_eq] at ht
      have htJ : t ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
        ⟨by linarith [(abs_lt.mp ht).1, (abs_lt.mp hβ').1],
          by linarith [(abs_lt.mp ht).2, (abs_lt.mp hβ').2]⟩
      obtain ⟨Dt, hDt, hDt_le⟩ := hPder t htJ
      have hdP : |deriv P t| ≤ P' := by rwa [hDt.deriv]
      simp only [W', Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : |innerC0 + Pcl t * (x - 1)| ≤ 1
      · have hxI : x ∈ Icc (1 / 2 : ℝ) 2 := hsupp_all t x hx
        simp only [g, hxI, ↓reduceIte, hCenv_def]
        rw [abs_div, abs_of_pos (ouW_pos a₀ x), abs_mul, abs_mul]
        have hx1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
        have hω'b : |ω' (innerC0 + Pcl t * (x - 1))| ≤ Mω' := by
          simpa [Real.norm_eq_abs] using hMω' _ (abs_le.mp hx)
        have hw_le : ouW a₀ 2 ≤ ouW a₀ x := by
          unfold ouW
          apply exp_le_exp.mpr
          have hsq : x ^ 2 ≤ 4 := by nlinarith [hxI.1, hxI.2]
          nlinarith [ha0]
        have hnum : |deriv P t| * |x - 1| * |ω' (innerC0 + Pcl t * (x - 1))| ≤ P' * Mω' := by
          calc |deriv P t| * |x - 1| * |ω' (innerC0 + Pcl t * (x - 1))|
              ≤ P' * 1 * Mω' := by gcongr
            _ = P' * Mω' := by ring
        calc |deriv P t| * |x - 1| * |ω' (innerC0 + Pcl t * (x - 1))| / ouW a₀ x
            ≤ (P' * Mω') / ouW a₀ x := div_le_div_of_nonneg_right hnum (ouW_pos a₀ x).le
          _ ≤ (P' * Mω') / ouW a₀ 2 :=
              div_le_div_of_nonneg_left (by positivity) (ouW_pos a₀ 2) hw_le
      · push Not at hx
        rw [hω's _ hx.le, mul_zero, zero_div, abs_zero]
        by_cases hxI : x ∈ Icc (1 / 2 : ℝ) 2
        · simp only [g, hxI, ↓reduceIte]; exact hCenv0
        · simp only [g, hxI, ↓reduceIte]; exact le_rfl
  -- Transfer via `pinEvalMap a₀ d₀⁻¹`
  have hℓ_eq : ℓ_raw = fun b => pinEvalMap a₀ d₀⁻¹ ((hWm b).toLp (W b)) := by
    funext b; refine ContinuousLinearMap.ext fun U => ?_
    simp [ℓ_raw, R10.pinRawCLM, pinEvalMap, d₀, W]
  set ℓ_raw' := pinEvalMap a₀ d₀⁻¹ ((hW'm β).toLp (W' β)) with hℓ'_def
  have hℓ_d : HasDerivAt ℓ_raw ℓ_raw' β := by
    rw [hℓ_eq]
    exact (pinEvalMap a₀ d₀⁻¹).hasFDerivAt.comp_hasDerivAt β hW_deriv
  refine ⟨ℓ_raw', hℓ_d, ?_, ?_, ?_⟩
  · -- Exact formula `(pinparamv4:exact)`
    intro U hU2
    rw [hℓ'_def]
    simp only [pinEvalMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, smul_eq_mul]
    rw [L2.inner_def]
    have hae : (fun x => inner ℂ (((hW'm β).toLp (W' β) : Lp ℂ 2 (ouMeasure a₀)) x)
        ((U.2 : Lp ℂ 2 (ouMeasure a₀)) x)) =ᵐ[ouMeasure a₀]
        fun x => conj (W' β x) * ouRep ha0 U.2 x := by
      filter_upwards [(hW'm β).coeFn_toLp, (ouRep_spec ha0 hU2).2.1] with x h1 h2
      rw [h1, h2, RCLike.inner_apply']
    rw [integral_congr_ae hae, integral_ouMeasure a₀]
    have hP0 : 0 < P β := by rw [← hPclβ]; exact hPcl β
    have hP0c : (P β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
    have hcongr : ∫ x in Ioi (0 : ℝ), ouW a₀ x • (conj (W' β x) * ouRep ha0 U.2 x) =
        ((deriv P β / P β : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ),
          (((innerC0 + P β * (x - 1) - innerC0) * ω' (innerC0 + P β * (x - 1)) : ℝ) : ℂ) *
            ouRep ha0 U.2 x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [W', hPclβ, Complex.conj_ofReal, Complex.real_smul]
      have hwne : (ouW a₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ x).ne'
      push_cast
      field_simp [hwne, hP0c]; ring
    rw [hcongr, ← mul_assoc]
    congr 1
    push_cast
    ring
  · -- Local support bound
    intro U S hU2 hS
    have hP0 : 0 < P β := by rw [← hPclβ]; exact hPcl β
    have hpos : ∀ x, |innerC0 + P β * (x - 1)| ≤ 1 → 0 < x := fun x hx => by
      have hxI := hsupp_all β x (by rwa [hPclβ])
      linarith [hxI.1]
    have hform : ℓ_raw' U = ((deriv P β / (P β * d₀) : ℝ) : ℂ) *
        ∫ x in Ioi (0 : ℝ),
          (((innerC0 + P β * (x - 1) - innerC0) * ω' (innerC0 + P β * (x - 1)) : ℝ) : ℂ) *
            ouRep ha0 U.2 x := by
      rw [hℓ'_def]
      simp only [pinEvalMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        innerSL_apply_apply, smul_eq_mul]
      rw [L2.inner_def]
      have hae : (fun x => inner ℂ (((hW'm β).toLp (W' β) : Lp ℂ 2 (ouMeasure a₀)) x)
          ((U.2 : Lp ℂ 2 (ouMeasure a₀)) x)) =ᵐ[ouMeasure a₀]
          fun x => conj (W' β x) * ouRep ha0 U.2 x := by
        filter_upwards [(hW'm β).coeFn_toLp, (ouRep_spec ha0 hU2).2.1] with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      rw [integral_congr_ae hae, integral_ouMeasure a₀]
      have hP0c : (P β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
      have hcongr : ∫ x in Ioi (0 : ℝ), ouW a₀ x • (conj (W' β x) * ouRep ha0 U.2 x) =
          ((deriv P β / P β : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ),
            (((innerC0 + P β * (x - 1) - innerC0) * ω' (innerC0 + P β * (x - 1)) : ℝ) : ℂ) *
              ouRep ha0 U.2 x := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        simp only [W', hPclβ, Complex.conj_ofReal, Complex.real_smul]
        have hwne : (ouW a₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ x).ne'
        push_cast
        field_simp [hwne, hP0c]; ring
      rw [hcongr, ← mul_assoc]
      congr 1; push_cast; ring
    rw [hform, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hset : ∫ x in Ioi (0 : ℝ),
        (((innerC0 + P β * (x - 1) - innerC0) * ω' (innerC0 + P β * (x - 1)) : ℝ) : ℂ) *
          ouRep ha0 U.2 x =
        ∫ x, (((innerC0 + P β * (x - 1) - innerC0) * ω' (innerC0 + P β * (x - 1)) : ℝ) : ℂ) *
          ouRep ha0 U.2 x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have h1 : ¬ |innerC0 + P β * (x - 1)| ≤ 1 := fun h => hx (hpos x h)
      push Not at h1
      rw [hω's _ h1.le, mul_zero, Complex.ofReal_zero, zero_mul]
    rw [hset]
    have hg_int : Integrable (fun x => |ω' (innerC0 + P β * (x - 1))| * ((1 + |innerC0|) * S)) :=
      pin_prod_integrable (ω := fun η => |ω' η|) (V := fun _ => (1 + |innerC0|) * S) hP0
        (continuous_abs.comp hω') (fun η h => by simp [hω's η h]) (fun _ _ => continuousAt_const)
    have hpt : ∀ x, ‖(((innerC0 + P β * (x - 1) - innerC0) *
          ω' (innerC0 + P β * (x - 1)) : ℝ) : ℂ) * ouRep ha0 U.2 x‖ ≤
        |ω' (innerC0 + P β * (x - 1))| * ((1 + |innerC0|) * S) := by
      intro x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases hx : |innerC0 + P β * (x - 1)| ≤ 1
      · have h1 : |innerC0 + P β * (x - 1) - innerC0| ≤ 1 + |innerC0| :=
          (abs_sub _ _).trans (by linarith)
        have h2 := hS x hx
        have h3 : |innerC0 + P β * (x - 1) - innerC0| * ‖ouRep ha0 U.2 x‖ ≤
            (1 + |innerC0|) * S :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        calc |innerC0 + P β * (x - 1) - innerC0| * |ω' (innerC0 + P β * (x - 1))| *
              ‖ouRep ha0 U.2 x‖
            = |ω' (innerC0 + P β * (x - 1))| *
                (|innerC0 + P β * (x - 1) - innerC0| * ‖ouRep ha0 U.2 x‖) := by ring
          _ ≤ |ω' (innerC0 + P β * (x - 1))| * ((1 + |innerC0|) * S) :=
              mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      · push Not at hx
        rw [hω's _ hx.le]; simp
    have hint := norm_integral_le_of_norm_le hg_int (Eventually.of_forall hpt)
    rw [integral_mul_const, integral_comp_pin (fun η => |ω' η|) innerC0 hP0] at hint
    have hcoeff : |deriv P β / (P β * d₀)| = |d₀|⁻¹ * |deriv P β / P β| := by
      rw [abs_div, abs_mul, abs_div]; field_simp
    rw [hcoeff]
    calc |d₀|⁻¹ * |deriv P β / P β| *
          ‖∫ x, (((innerC0 + P β * (x - 1) - innerC0) *
              ω' (innerC0 + P β * (x - 1)) : ℝ) : ℂ) * ouRep ha0 U.2 x‖
        ≤ |d₀|⁻¹ * |deriv P β / P β| * ((P β)⁻¹ * (∫ η, |ω' η|) * ((1 + |innerC0|) * S)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = |d₀|⁻¹ * |deriv P β / P β| * (1 + |innerC0|) * (∫ η, |ω' η|) * S / P β := by
          field_simp
  · -- Operator norm bounds in the dual of `𝓗₀ × 𝓗₀`
    intro hPexp
    have hP0 : 0 < P β := by rw [← hPclβ]; exact hPcl β
    have hPa : 4 * (1 + |innerC0|) * a₀ ≤ P β := hPpos β hβJ
    constructor
    · -- `‖ℓ_raw β‖`
      rw [hℓ_eq]
      have h1 : ‖pinEvalMap a₀ d₀⁻¹ ((hWm β).toLp (W β))‖ ≤
          |d₀⁻¹| * ‖(hWm β).toLp (W β)‖ :=
        norm_pinEvalMap_apply_le a₀ d₀⁻¹ _
      rw [abs_inv] at h1
      have hW_eq : W β = fun x => ((ω (innerC0 + P β * (x - 1)) / ouW a₀ x : ℝ) : ℂ) := by
        funext x; simp [W, R10.pinWeight, hPclβ]
      have hmem2 : MemLp (fun x => ((ω (innerC0 + P β * (x - 1)) / ouW a₀ x : ℝ) : ℂ)) 2
          (ouMeasure a₀) := by rw [← hW_eq]; exact hWm β
      have h2 := norm_toLp_pin_kernel_le ha₀ hP0 hPa hPexp hω hωs hmem2
      have h3 : (hWm β).toLp (W β) = hmem2.toLp _ := by
        apply Lp.ext
        filter_upwards [(hWm β).coeFn_toLp, hmem2.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, hW_eq]
      rw [h3] at h1
      dsimp only
      rw [h3]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    · -- `‖ℓ_raw'‖`
      rw [hℓ'_def]
      have h1 : ‖pinEvalMap a₀ d₀⁻¹ ((hW'm β).toLp (W' β))‖ ≤
          |d₀⁻¹| * ‖(hW'm β).toLp (W' β)‖ :=
        norm_pinEvalMap_apply_le a₀ d₀⁻¹ _
      rw [abs_inv] at h1
      -- Bound `‖W' β‖` pointwise by `|deriv P β / P β| * (1 + |c₀|) * |ω'(ζ)| / ouW a₀ x`
      set g' : ℝ → ℝ := fun η => |deriv P β / P β| * (1 + |innerC0|) * ω' η with hg'_def
      have hg'c : Continuous g' := continuous_const.mul hω'
      have hg's : ∀ η, 1 ≤ |η| → g' η = 0 := fun η hη => by simp [g', hω's η hη]
      have hmem' : MemLp (fun x => ((g' (innerC0 + P β * (x - 1)) / ouW a₀ x : ℝ) : ℂ)) 2
          (ouMeasure a₀) := R10.memLp_pinWeight a₀ hP0 hg'c hg's
      have hnorm_le : ‖(hW'm β).toLp (W' β)‖ ≤
          ‖hmem'.toLp (fun x => ((g' (innerC0 + P β * (x - 1)) / ouW a₀ x : ℝ) : ℂ))‖ := by
        rw [norm_toLp_ofReal_ouMeasure (hW'm β).coeFn_toLp,
          norm_toLp_ofReal_ouMeasure hmem'.coeFn_toLp]
        apply Real.sqrt_le_sqrt
        have hI1 : IntegrableOn (fun x =>
            (deriv P β * (x - 1) * ω' (innerC0 + Pcl β * (x - 1)) / ouW a₀ x) ^ 2 * gw a₀ x)
            (Ioi 0) := by
          have h1c : Continuous (fun x =>
              (deriv P β * (x - 1) * ω' (innerC0 + Pcl β * (x - 1)) / ouW a₀ x) ^ 2 * gw a₀ x) :=
            ((((continuous_const.mul (continuous_id.sub continuous_const)).mul
              (hω'.comp (by fun_prop))).div (continuous_ouW a₀) fun x => (ouW_pos a₀ x).ne').pow 2).mul
              (continuous_gw a₀)
          have hs : HasCompactSupport (fun x =>
              (deriv P β * (x - 1) * ω' (innerC0 + Pcl β * (x - 1)) / ouW a₀ x) ^ 2 * gw a₀ x) := by
            have hc := pin_prod_hasCompactSupport (ω := ω') (V := fun _ => (1 : ℝ)) (c := innerC0)
              (hPcl β) hω's
            refine HasCompactSupport.of_support_subset_isCompact hc fun x hx => subset_tsupport _ ?_
            simp only [Function.mem_support, ne_eq, mul_one] at hx ⊢
            intro h0; apply hx; simp [h0]
          exact (h1c.integrable_of_hasCompactSupport hs).integrableOn
        have hI2 : IntegrableOn (fun x =>
            (g' (innerC0 + P β * (x - 1)) / ouW a₀ x) ^ 2 * gw a₀ x) (Ioi 0) := by
          have h2c : Continuous (fun x =>
              (g' (innerC0 + P β * (x - 1)) / ouW a₀ x) ^ 2 * gw a₀ x) :=
            (((hg'c.comp (by fun_prop)).div (continuous_ouW a₀) fun x => (ouW_pos a₀ x).ne').pow 2).mul
              (continuous_gw a₀)
          have hs : HasCompactSupport (fun x =>
              (g' (innerC0 + P β * (x - 1)) / ouW a₀ x) ^ 2 * gw a₀ x) := by
            have hc := pin_prod_hasCompactSupport (ω := g') (V := fun _ => (1 : ℝ)) (c := innerC0)
              hP0 hg's
            refine HasCompactSupport.of_support_subset_isCompact hc fun x hx => subset_tsupport _ ?_
            simp only [Function.mem_support, ne_eq, mul_one] at hx ⊢
            intro h0; apply hx; simp [h0]
          exact (h2c.integrable_of_hasCompactSupport hs).integrableOn
        refine setIntegral_mono_on hI1 hI2 measurableSet_Ioi fun x _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (gw_pos a₀ x).le
        rw [← sq_abs, ← sq_abs (g' _ / _)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [hPclβ, abs_div, abs_div, abs_of_pos (ouW_pos a₀ x)]
        refine div_le_div_of_nonneg_right ?_ (ouW_pos a₀ x).le
        by_cases hx : |innerC0 + P β * (x - 1)| ≤ 1
        · have hdx : |x - 1| ≤ (1 + |innerC0|) / P β := by
            have h1' : |P β * (x - 1)| ≤ 1 + |innerC0| := by
              have e : P β * (x - 1) = (innerC0 + P β * (x - 1)) - innerC0 := by ring
              rw [e]; exact (abs_sub _ _).trans (by linarith)
            rw [abs_mul, abs_of_pos hP0] at h1'
            rwa [le_div_iff₀ hP0, mul_comm]
          simp only [g', abs_mul, abs_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 + |innerC0|)]
          rw [abs_div, abs_of_pos hP0]
          calc |deriv P β| * |x - 1| * |ω' (innerC0 + P β * (x - 1))|
              ≤ |deriv P β| * ((1 + |innerC0|) / P β) * |ω' (innerC0 + P β * (x - 1))| := by gcongr
            _ = |deriv P β| / P β * (1 + |innerC0|) * |ω' (innerC0 + P β * (x - 1))| := by ring
        · push Not at hx
          simp [g', hω's _ hx.le]
      have h2 := norm_toLp_pin_kernel_le ha₀ hP0 hPa hPexp hg'c hg's hmem'
      have h3 : Real.sqrt (exp 2 * ∫ η, g' η ^ 2) =
          |deriv P β / P β| * (1 + |innerC0|) * Real.sqrt (exp 2 * ∫ η, ω' η ^ 2) := by
        have hsq : ∀ η, g' η ^ 2 = (|deriv P β / P β| * (1 + |innerC0|)) ^ 2 * ω' η ^ 2 :=
          fun η => by simp only [g']; ring
        simp_rw [hsq]
        rw [integral_const_mul, ← mul_assoc, mul_comm (exp 2), mul_assoc,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [h3] at h2
      have h4 := hnorm_le.trans h2
      calc ‖pinEvalMap a₀ d₀⁻¹ ((hW'm β).toLp (W' β))‖
          ≤ |d₀|⁻¹ * ‖(hW'm β).toLp (W' β)‖ := h1
        _ ≤ |d₀|⁻¹ * (|deriv P β / P β| * (1 + |innerC0|) *
              Real.sqrt (exp 2 * ∫ η, ω' η ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = |d₀|⁻¹ * |deriv P β / P β| * (1 + |innerC0|) *
              Real.sqrt (exp 2 * ∫ η, ω' η ^ 2) := by ring

set_option maxHeartbeats 1500000 in
/-- Continuity of the raw pin derivative `ℓ_raw'` in operator norm when `deriv P` is continuous at
`β₀` (used for the `C¹` upgrade of Lemma `pinparamv4:row`). -/
private lemma pinRaw_deriv_continuousAt_abstract {a₀ : ℝ} (ha₀ : 1 ≤ a₀) {ω ω' : ℝ → ℝ}
    (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {P : ℝ → ℝ} {β₀ P' : ℝ}
    (hPpos : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), 4 * (1 + |innerC0|) * a₀ ≤ P β)
    (hPder : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), ∃ D, HasDerivAt P D β ∧ |D| ≤ P')
    (hP'0 : 0 ≤ P')
    (hP'cont : ContinuousAt (deriv P) β₀) :
    let Pcl : ℝ → ℝ := fun β => max (P (max (β₀ - 1 / 2) (min β (β₀ + 1 / 2)))) 1
    let hPcl : ∀ β, 0 < Pcl β := fun _ => lt_of_lt_of_le one_pos (le_max_right _ _)
    ContinuousAt (deriv (fun β => R10.pinRawCLM a₀ ω (Pcl β) (hPcl β) hω hωs)) β₀ := by
  intro Pcl hPcl
  set d₀ := ∫ η, ω η * deriv innerTheta η
  have hPcont : ContinuousOn P (Icc (β₀ - 1 / 2) (β₀ + 1 / 2)) := fun β hβ => by
    obtain ⟨D, hD, -⟩ := hPder β hβ
    exact hD.continuousAt.continuousWithinAt
  have hω's : ∀ η, 1 ≤ |η| → ω' η = 0 := deriv_eq_zero_of_support hω' hωd hωs
  let cl : ℝ → ℝ := fun β => max (β₀ - 1 / 2) (min β (β₀ + 1 / 2))
  have hclJ : ∀ β, cl β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) := fun β =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcl_id : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), cl β = β := fun β hβ => by
    simp only [cl, min_eq_left hβ.2, max_eq_right hβ.1]
  have hPcl_eq : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), Pcl β = P β := fun β hβ => by
    have hcl := hcl_id β hβ
    dsimp only [cl] at hcl
    dsimp only [Pcl]; rw [hcl]
    have : 1 ≤ P β := by have := hPpos β hβ; nlinarith [abs_nonneg innerC0]
    exact max_eq_left this
  have hPcl_ge : ∀ β, 4 * (1 + |innerC0|) * a₀ ≤ Pcl β := fun β =>
    (hPpos (cl β) (hclJ β)).trans (le_max_left _ _)
  have hsupp_all : ∀ β x, |innerC0 + Pcl β * (x - 1)| ≤ 1 → x ∈ Icc (1 / 2 : ℝ) 2 := by
    intro β x hx
    have hP4 := hPcl_ge β
    have hP0 := hPcl β
    have h1 : |Pcl β * (x - 1)| ≤ 1 + |innerC0| := by
      have e : Pcl β * (x - 1) = (innerC0 + Pcl β * (x - 1)) - innerC0 := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hP0] at h1
    have h2 : |x - 1| ≤ 1 / 4 := by
      have : Pcl β * |x - 1| ≤ Pcl β * (1 / 4) := by nlinarith [abs_nonneg innerC0]
      exact le_of_mul_le_mul_left this hP0
    constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
  let W' : ℝ → ℝ → ℂ := fun β x =>
    ((deriv P β * (x - 1) * ω' (innerC0 + Pcl β * (x - 1)) / ouW a₀ x : ℝ) : ℂ)
  have hW'm : ∀ β, MemLp (W' β) 2 (ouMeasure a₀) := by
    intro β
    have hcont : Continuous (W' β) :=
      Complex.continuous_ofReal.comp
        ((((continuous_const.mul (continuous_id.sub continuous_const)).mul
          (hω'.comp (by fun_prop))).div (continuous_ouW a₀) fun x => (ouW_pos a₀ x).ne'))
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    have hsq : Continuous (fun x => ouW a₀ x * ‖W' β x‖ ^ 2) :=
      (continuous_ouW a₀).mul (hcont.norm.pow 2)
    have hsupp : HasCompactSupport (fun x => ouW a₀ x * ‖W' β x‖ ^ 2) := by
      have hc := pin_prod_hasCompactSupport (ω := ω') (V := fun _ => (1 : ℝ)) (c := innerC0)
        (hPcl β) hω's
      refine HasCompactSupport.of_support_subset_isCompact hc fun x hx => subset_tsupport _ ?_
      simp only [Function.mem_support, ne_eq, mul_one] at hx ⊢
      intro h0; apply hx; simp [W', h0]
    have hint : IntegrableOn (fun x => ouW a₀ x * ‖W' β x‖ ^ 2) (Ioi 0) :=
      (hsq.integrable_of_hasCompactSupport hsupp).integrableOn
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a₀)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (ouW_pos a₀ x).le, mul_comm]
  obtain ⟨Mω', hMω'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hω'.continuousOn : ContinuousOn ω' (Icc (-1 : ℝ) 1))
  have hMω'0 : 0 ≤ Mω' := (norm_nonneg _).trans (hMω' 0 ⟨by norm_num, by norm_num⟩)
  set Cenv : ℝ := P' * Mω' / ouW a₀ 2 with hCenv_def
  have hCenv0 : 0 ≤ Cenv := by positivity [ouW_pos a₀ 2]
  let g : ℝ → ℝ := fun x => if x ∈ Icc (1 / 2 : ℝ) 2 then Cenv else 0
  have hg2 : Integrable (fun x => g x ^ 2) (ouMeasure a₀) := by
    have h1 := integrable_poly4_ouMeasure ha₀ (Cenv ^ 2)
    have hmeas : AEStronglyMeasurable (fun x => g x ^ 2) (ouMeasure a₀) :=
      ((measurable_const.ite measurableSet_Icc measurable_const).pow_const 2).aestronglyMeasurable
    refine Integrable.mono' h1 hmeas ?_
    filter_upwards [ae_ouMeasure_of_pos (b := a₀) (fun x hx => hx)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hxI : x ∈ Icc (1 / 2 : ℝ) 2
    · simp only [g, hxI, ↓reduceIte]; exact le_mul_of_one_le_right (sq_nonneg Cenv) (one_le_pow₀ (by linarith))
    · simp only [g, hxI, ↓reduceIte, sq, mul_zero]; positivity
  -- Identify `deriv ℓ_raw` on `ball β₀ (1/4)` with `pinEvalMap a₀ d₀⁻¹ ((hW'm β).toLp (W' β))`
  have ha0 : 0 < a₀ := lt_of_lt_of_le one_pos ha₀
  have hMain := pinRaw_deriv_abstract ha₀ hω hω' hωd hωs hPcont hPpos hPder hP'0
  have hev : deriv (fun β => R10.pinRawCLM a₀ ω (Pcl β) (hPcl β) hω hωs) =ᶠ[𝓝 β₀]
      fun β => pinEvalMap a₀ d₀⁻¹ ((hW'm β).toLp (W' β)) := by
    filter_upwards [Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4)] with β hβ
    obtain ⟨hPeq, ℓ', hℓ'd, hℓ'form, -, -⟩ := hMain β hβ
    rw [hℓ'd.deriv]
    -- Both CLMs agree on the dense subspace `formDomain ha₀` (in fact on `U.2 ∈ ouDomain ha₀`),
    -- or directly re-run the unique derivative check: wait, we have `HasDerivAt` for `pinEvalMap`
    -- via `hℓ'd` and directly verify equality on all `U`? Let's just prove `HasDerivAt` for
    -- `pinEvalMap ((hW'm β).toLp (W' β))` directly using `lp_hasDerivAt_of_dominated`!
    have hβ' := hβ
    rw [mem_ball, Real.dist_eq] at hβ'
    have hWm : ∀ b, MemLp (R10.pinWeight a₀ ω (Pcl b)) 2 (ouMeasure a₀) := fun b =>
      R10.memLp_pinWeight a₀ (hPcl b) hω hωs
    have hWd : HasDerivAt (fun b => (hWm b).toLp (R10.pinWeight a₀ ω (Pcl b)))
        ((hW'm β).toLp (W' β)) β := by
      refine lp_hasDerivAt_of_dominated (δ := 1 / 4) (by norm_num) hWm (hW'm β) ?_ ?_ hg2
      · intro x t ht
        rw [mem_ball, Real.dist_eq] at ht
        have htJ : t ∈ Ioo (β₀ - 1 / 2) (β₀ + 1 / 2) :=
          ⟨by linarith [(abs_lt.mp ht).1, (abs_lt.mp hβ').1],
            by linarith [(abs_lt.mp ht).2, (abs_lt.mp hβ').2]⟩
        obtain ⟨Dt, hDt, -⟩ := hPder t (Ioo_subset_Icc_self htJ)
        have hDt' : HasDerivAt P (deriv P t) t := by rwa [← hDt.deriv] at hDt
        have hPcl_d : HasDerivAt Pcl (deriv P t) t := hDt'.congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds htJ] with s hs
          exact hPcl_eq s (Ioo_subset_Icc_self hs))
        have harg : HasDerivAt (fun s => innerC0 + Pcl s * (x - 1)) (deriv P t * (x - 1)) t :=
          (hPcl_d.mul_const (x - 1)).const_add innerC0
        have hdiv := (((hωd (innerC0 + Pcl t * (x - 1))).comp t harg).div_const (ouW a₀ x)).ofReal_comp
        refine hdiv.congr_deriv ?_
        simp only [W']; congr 1; ring
      · intro x t ht
        rw [mem_ball, Real.dist_eq] at ht
        have htJ : t ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
          ⟨by linarith [(abs_lt.mp ht).1, (abs_lt.mp hβ').1],
            by linarith [(abs_lt.mp ht).2, (abs_lt.mp hβ').2]⟩
        obtain ⟨Dt, hDt, hDt_le⟩ := hPder t htJ
        have hdP : |deriv P t| ≤ P' := by rwa [hDt.deriv]
        simp only [W', Complex.norm_real, Real.norm_eq_abs]
        by_cases hx : |innerC0 + Pcl t * (x - 1)| ≤ 1
        · have hxI := hsupp_all t x hx
          simp only [g, hxI, ↓reduceIte, hCenv_def]
          rw [abs_div, abs_of_pos (ouW_pos a₀ x), abs_mul, abs_mul]
          have hx1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
          have hω'b : |ω' (innerC0 + Pcl t * (x - 1))| ≤ Mω' := by
            simpa [Real.norm_eq_abs] using hMω' _ (abs_le.mp hx)
          have hw_le : ouW a₀ 2 ≤ ouW a₀ x := by
            unfold ouW; apply exp_le_exp.mpr
            have : x ^ 2 ≤ 4 := by nlinarith [hxI.1, hxI.2]
            nlinarith [ha0]
          calc |deriv P t| * |x - 1| * |ω' (innerC0 + Pcl t * (x - 1))| / ouW a₀ x
              ≤ (P' * 1 * Mω') / ouW a₀ x :=
                div_le_div_of_nonneg_right (by gcongr) (ouW_pos a₀ x).le
            _ = (P' * Mω') / ouW a₀ x := by ring
            _ ≤ (P' * Mω') / ouW a₀ 2 :=
                div_le_div_of_nonneg_left (by positivity) (ouW_pos a₀ 2) hw_le
        · push Not at hx
          rw [hω's _ hx.le, mul_zero, zero_div, abs_zero]
          by_cases hxI : x ∈ Icc (1 / 2 : ℝ) 2
          · simp only [g, hxI, ↓reduceIte]; exact hCenv0
          · simp only [g, hxI, ↓reduceIte]; exact le_rfl
    have hℓ_eq : (fun b => R10.pinRawCLM a₀ ω (Pcl b) (hPcl b) hω hωs) =
        fun b => pinEvalMap a₀ d₀⁻¹ ((hWm b).toLp (R10.pinWeight a₀ ω (Pcl b))) := by
      funext b; refine ContinuousLinearMap.ext fun U => ?_; simp [R10.pinRawCLM, pinEvalMap, d₀]
    have h2 : HasDerivAt (fun b => R10.pinRawCLM a₀ ω (Pcl b) (hPcl b) hω hωs)
        (pinEvalMap a₀ d₀⁻¹ ((hW'm β).toLp (W' β))) β := by
      rw [hℓ_eq]; exact (pinEvalMap a₀ d₀⁻¹).hasFDerivAt.comp_hasDerivAt β hWd
    exact hℓ'd.unique h2
  have hPcl_cont : ContinuousAt Pcl β₀ := by
    obtain ⟨D, hD, -⟩ := hPder β₀ ⟨by linarith, by linarith⟩
    refine hD.continuousAt.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show β₀ ∈ Ioo (β₀ - 1 / 2) (β₀ + 1 / 2) from
      ⟨by linarith, by linarith⟩)] with s hs
    exact (hPcl_eq s (Ioo_subset_Icc_self hs)).symm
  have hW'_cont : ContinuousAt (fun b => (hW'm b).toLp (W' b)) β₀ := by
    refine lp_continuousAt_of_dominated (δ := 1 / 4) (by norm_num) hW'm ?_ ?_ hg2
    · intro x
      have h1 : ContinuousAt (fun b => deriv P b * (x - 1) * ω' (innerC0 + Pcl b * (x - 1)) /
          ouW a₀ x) β₀ :=
        (((hP'cont.mul continuousAt_const).mul
          (hω'.continuousAt.comp
            (continuousAt_const.add (hPcl_cont.mul continuousAt_const)))).div_const (ouW a₀ x))
      exact Complex.continuous_ofReal.continuousAt.comp h1
    · intro x t ht
      rw [mem_ball, Real.dist_eq] at ht
      have htJ : t ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2) :=
        ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
      obtain ⟨Dt, hDt, hDt_le⟩ := hPder t htJ
      have hdP : |deriv P t| ≤ P' := by rwa [hDt.deriv]
      simp only [W', Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : |innerC0 + Pcl t * (x - 1)| ≤ 1
      · have hxI := hsupp_all t x hx
        simp only [g, hxI, ↓reduceIte, hCenv_def]
        rw [abs_div, abs_of_pos (ouW_pos a₀ x), abs_mul, abs_mul]
        have hx1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
        have hω'b : |ω' (innerC0 + Pcl t * (x - 1))| ≤ Mω' := by
          simpa [Real.norm_eq_abs] using hMω' _ (abs_le.mp hx)
        have hw_le : ouW a₀ 2 ≤ ouW a₀ x := by
          unfold ouW; apply exp_le_exp.mpr
          have : x ^ 2 ≤ 4 := by nlinarith [hxI.1, hxI.2]
          nlinarith [ha0]
        calc |deriv P t| * |x - 1| * |ω' (innerC0 + Pcl t * (x - 1))| / ouW a₀ x
            ≤ (P' * 1 * Mω') / ouW a₀ x :=
              div_le_div_of_nonneg_right (by gcongr) (ouW_pos a₀ x).le
          _ = (P' * Mω') / ouW a₀ x := by ring
          _ ≤ (P' * Mω') / ouW a₀ 2 :=
              div_le_div_of_nonneg_left (by positivity) (ouW_pos a₀ 2) hw_le
      · push Not at hx
        rw [hω's _ hx.le, mul_zero, zero_div, abs_zero]
        by_cases hxI : x ∈ Icc (1 / 2 : ℝ) 2
        · simp only [g, hxI, ↓reduceIte]; exact hCenv0
        · simp only [g, hxI, ↓reduceIte]; exact le_rfl
  exact ((pinEvalMap a₀ d₀⁻¹).continuous.continuousAt.comp hW'_cont).congr hev.symm

end PinRowHelpers

/-! ### Section 3: Normalization derivative `j̇_β` and Lemma `pinparamv4:row` -/

section PinParamRow

variable {K K' : ℝ → ℝ → ℝ}

/-- Bound on `|zPhi01 lam s lam' s' η|` for `η ∈ [-1, 1]`, `lam ∈ [9/10, 11/10]`, `|s| ≤ 1`,
`|lam'| ≤ 1/32`, `|s'| ≤ 1/32`. -/
private lemma abs_zPhi01_le {lam s lam' s' η : ℝ} (hl1 : 9 / 10 ≤ lam) (hl2 : lam ≤ 11 / 10)
    (hs : |s| ≤ 1) (hl' : |lam'| ≤ 1 / 32) (hs' : |s'| ≤ 1 / 32) (hη : η ∈ Icc (-1 : ℝ) 1) :
    |zPhi01 lam s lam' s' η| ≤ 1 := by
  unfold zPhi01
  have hw1 : |thw (lam * (η - s))| ≤ 1 := by
    rw [abs_of_pos (thw_pos _)]; exact thw_le_one _
  have hth2 : |th2 (lam * (η - s))| ≤ 1 := by
    unfold th2
    have h1 : 0 < innerTheta (lam * (η - s)) := innerTheta_pos _
    have h2 : exp (-innerTheta (lam * (η - s))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have h3 : 0 ≤ innerTheta (lam * (η - s)) * exp (-innerTheta (lam * (η - s))) := by positivity
    have h4 : innerTheta (lam * (η - s)) * exp (-innerTheta (lam * (η - s))) ≤ 1 :=
      mul_exp_neg_le_one h1.le
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hηs : |η - s| ≤ 2 := by
    have h1 : |η| ≤ 1 := abs_le.mpr hη
    exact (abs_sub _ _).trans (by linarith)
  have hD : |lam' * (η - s) - lam * s'| ≤ 1 / 8 := by
    calc |lam' * (η - s) - lam * s'|
        ≤ |lam' * (η - s)| + |lam * s'| := abs_sub _ _
      _ = |lam'| * |η - s| + |lam| * |s'| := by rw [abs_mul, abs_mul]
      _ ≤ (1 / 32) * 2 + (11 / 10) * (1 / 32) := by
          rw [abs_of_pos (show 0 < lam by linarith)]
          gcongr
      _ ≤ 1 / 8 := by norm_num
  calc |lam' * -thw (lam * (η - s)) + lam * th2 (lam * (η - s)) * (lam' * (η - s) - lam * s')|
      ≤ |lam' * -thw (lam * (η - s))| +
          |lam * th2 (lam * (η - s)) * (lam' * (η - s) - lam * s')| := abs_add_le _ _
    _ = |lam'| * |thw (lam * (η - s))| +
          |lam| * |th2 (lam * (η - s))| * |lam' * (η - s) - lam * s'| := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul]
    _ ≤ (1 / 32) * 1 + (11 / 10) * 1 * (1 / 8) := by
          rw [abs_of_pos (show 0 < lam by linarith)]
          gcongr
    _ ≤ 1 := by norm_num

set_option maxHeartbeats 4000000 in
/-- **Differentiability and `O(1)` logarithmic derivative bound for the pin normalization
`j(β) = pinNormDenom ω (P_b β) w'_β`**: using `zoneAt_uderiv` (`u2, u4`) and `zoneAt_C1_gen` on
`η ∈ [-1, 1]`, we differentiate `j(β)` directly after the change of variables
`η = c₀ + P_b(β)(x - 1)` without requiring second parameter derivatives. -/
theorem pinNormDenom_hasDerivAt_family (hF : ColdFamily K K') {ω : ℝ → ℝ} (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∃ j' : ℝ,
        HasDerivAt (fun β => R10.pinNormDenom ω (Pstar (mZero K K' β ν).2.2.2.1)
          (asmW' K K' β ν (mZero K K' β ν))) j' β₀ ∧
        |β₀ * j'| ≤ 100 * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) := by
  obtain ⟨βV, hV⟩ := fixedCut_velocityK hF
  obtain ⟨βR, hR⟩ := recut_zero hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βH, hH⟩ := input_all_premisesF hF
  obtain ⟨Aμ, hAμ, hμc⟩ := hF.mu_curve
  set B := max (max (max βV βR) (max βZ βI)) (max βH (exp Aμ)) with hBdef
  refine ⟨B + 3, fun β₀ hβ₀ ν hν => ?_⟩
  have hm1 := le_max_left (max (max βV βR) (max βZ βI)) (max βH (exp Aμ))
  have hm2 := le_max_right (max (max βV βR) (max βZ βI)) (max βH (exp Aμ))
  have hBV : βV ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have hBR : βR ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have hBZ : βZ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have hBI : βI ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have hBH : βH ≤ B := le_trans (le_max_left _ _) hm2
  have hBE : exp Aμ ≤ B := le_trans (le_max_right _ _) hm2
  have hb0 : 0 < β₀ := by linarith [exp_pos Aμ]
  set κc : ℝ := 1 / 24 with hκc_def
  have hκc : κc ∈ Icc (1 / 48 : ℝ) (1 / 24) := ⟨by norm_num, le_rfl⟩
  set βh := β₀ * exp κc with hβh
  have hβh0 : 0 < βh := mul_pos hb0 (exp_pos _)
  have hlogh : log βh = log β₀ + 1 / 24 := by
    simpa [hκc_def, hβh] using log_shiftK (β := β₀) (κ := κc) hb0
  have hlt : β₀ < βh := by
    have : (1 : ℝ) < exp κc := by
      rw [hκc_def]
      linarith [Real.add_one_le_exp (1 / 24 : ℝ)]
    rw [hβh]; exact lt_mul_of_one_lt_right hb0 this
  -- Velocity of the recut branch at `β₀`
  obtain ⟨v, hv, hvb, hEr, hAb, hWb, hZ100⟩ := hV β₀ (by linarith) κc hκc ν hν
  have hβl : β₀ * exp (-(1 / 24)) < β₀ := by
    have : exp (-(1 / 24)) < (1 : ℝ) := by
      have := Real.exp_lt_exp.mpr (show (-(1 / 24) : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this
    exact mul_lt_of_lt_one_right hb0 this
  have hβ3 : 3 ≤ β₀ := by
    have hB0 : 0 ≤ B := le_trans (exp_pos Aμ).le hBE
    linarith
  have hcond : ∀ β, β₀ - 1 < β → β < βh → β₀ * exp (-(1 / 24)) < β →
      B ≤ β ∧ 0 < β ∧ log βh ≤ log β + 1 / 12 ∧ |log βh - log β| ≤ 1 / 12 := by
    intro β h1 h2 h3
    have hb : 0 < β := by linarith
    have hl0 : 0 < β₀ * exp (-(1 / 24)) := mul_pos hb0 (exp_pos _)
    have hl1 : log (β₀ * exp (-(1 / 24))) < log β := Real.log_lt_log hl0 h3
    rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp] at hl1
    have hl2 : log β < log βh := Real.log_lt_log hb h2
    exact ⟨by linarith, hb, by linarith [hlogh],
      abs_le.mpr ⟨by linarith [hlogh], by linarith [hlogh]⟩⟩
  -- Rescaled curve `r ↦ Bc r = β₀ + (β₀ / 4) r` (same scaling as `ParamMid.lean`)
  set Bc : ℝ → ℝ := fun r => β₀ + β₀ / 4 * r with hBcdef
  have hBc : HasDerivAt Bc (β₀ / 4) 0 := by
    simpa [hBcdef] using ((hasDerivAt_id (0 : ℝ)).const_mul (β₀ / 4)).const_add β₀
  have hBc0 : Bc 0 = β₀ := by simp [hBcdef]
  have hBct : Tendsto Bc (𝓝 0) (𝓝 β₀) := by
    have := hBc.continuousAt.tendsto; rwa [hBc0] at this
  set Y : ℝ → V5 := fun r => rcY K K' (Bc r) βh ν (mZero K K' (Bc r) ν) with hYdef
  have hY : HasDerivAt Y ((β₀ / 4) • v) 0 := by
    have hv' : HasDerivAt (fun β => rcY K K' β βh ν (mZero K K' β ν)) v (Bc 0) := by
      rw [hBc0]; exact hv
    exact hv'.scomp 0 hBc
  obtain ⟨dl, ds, dz, da, -⟩ := hasDerivAt_comp5 hY
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at dl ds dz da
  set lc : ℝ → ℝ := fun r => (Y r).1 with hlc
  set sc : ℝ → ℝ := fun r => (Y r).2.1 with hsc
  set zc : ℝ → ℝ := fun r => (Y r).2.2.1 with hzc
  set ac : ℝ → ℝ := fun r => (Y r).2.2.2.1 with hac
  set μc : ℝ → ℝ := fun r => mMu K ν (ac r) (zc r) with hμcdef
  -- Velocity bounds along `Bc`
  obtain ⟨c1, c2, c3, c4, -⟩ := le_dist5 v (fcVaK K K' β₀ κc ν)
  rw [dist_eq_norm] at c1 c2 c3 c4
  have hva1 : (fcVaK K K' β₀ κc ν).1 = 0 := rfl
  have hva2 : (fcVaK K K' β₀ κc ν).2.1 = 0 := rfl
  have hva3 : (fcVaK K K' β₀ κc ν).2.2.1 = 0 := rfl
  have hva4 : (fcVaK K K' β₀ κc ν).2.2.2.1 = -1 / (β₀ * fcAK K K' β₀ κc ν) := rfl
  rw [hva1, sub_zero] at c1; rw [hva2, sub_zero] at c2; rw [hva3, sub_zero] at c3
  have hl' : |β₀ / 4 * v.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (c1.trans hvb) (by positivity : (0 : ℝ) ≤ β₀ / 4)
    linarith
  have hs' : |β₀ / 4 * v.2.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (c2.trans hvb) (by positivity : (0 : ℝ) ≤ β₀ / 4)
    linarith
  have hz' : |β₀ / 4 * v.2.2.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (c3.trans hvb) (by positivity : (0 : ℝ) ≤ β₀ / 4)
    linarith
  set A := fcAK K K' β₀ κc ν with hAdef
  have hA0 : A < 0 := by linarith [(abs_le.mp hAb).2]
  have hA49 : 49 / 100 ≤ -A := by linarith [(abs_le.mp hAb).2]
  have hA51 : -A ≤ 51 / 100 := by linarith [(abs_le.mp hAb).1]
  have ha' : 2 / 5 ≤ β₀ / 4 * v.2.2.2.1 ∧ β₀ / 4 * v.2.2.2.1 ≤ 3 / 5 := by
    have e4 : β₀ * (-1 / (β₀ * A)) = 1 / -A := by field_simp
    have hinv1 : 100 / 51 ≤ 1 / -A := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hinv2 : 1 / -A ≤ 100 / 49 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hd4 : |β₀ * v.2.2.2.1 - 1 / -A| ≤ 1 / 8 := by
      rw [← e4, ← hva4, ← mul_sub, abs_mul, abs_of_pos hb0]
      exact (mul_le_mul_of_nonneg_left (c4.trans hvb) hb0.le).trans hEr
    have := abs_le.mp hd4
    constructor <;> linarith
  -- Neighbourhood of `r = 0`
  have hgood : ∀ᶠ r in 𝓝 (0 : ℝ), β₀ - 1 < Bc r ∧ Bc r < βh ∧ β₀ * exp (-(1 / 24)) < Bc r :=
    hBct.eventually ((eventually_gt_nhds (by linarith : β₀ - 1 < β₀)).and
      ((eventually_lt_nhds hlt).and (eventually_gt_nhds hβl)))
  have hpt : ∀ r, (β₀ - 1 < Bc r ∧ Bc r < βh ∧ β₀ * exp (-(1 / 24)) < Bc r) →
      HotReg 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r) ∧
      (∀ x ≥ 0, asmW' K K' (Bc r) ν (mZero K K' (Bc r) ν) x =
        asmWF' K K' (Bc r) βh ν (Y r) x) ∧
      ac r ∈ Icc (mAc K K' (Bc r) ν - 1) (mAc K K' (Bc r) ν + 1) ∧
      zc r ∈ Icc (innerC0 - 1) (innerC0 + 1) ∧ lc r ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧
      sc r ∈ Icc (-1 : ℝ) 1 ∧ 0 < μc r ∧
      μc r ≤ 410 * (mAc K K' (Bc r) ν + 1) / Bc r ∧ InputFactsF K K' (Bc r) βh ν := by
    rintro r ⟨h1, h2, h3⟩
    obtain ⟨hBβ, hbβ, hlog, habs⟩ := hcond (Bc r) h1 h2 h3
    obtain ⟨hy, hy0⟩ := hZ (Bc r) (hBZ.trans hBβ) ν hν
    obtain ⟨r1, -, r3⟩ := hR (Bc r) (hBR.trans hBβ) βh h2 hlog ν hν _ hy hy0
    have I := hI (Bc r) (hBI.trans hBβ) βh hβh0 habs ν hν
    obtain ⟨b1, b2, b3, b4, -, -⟩ := I.box_mem r1
    have hmu := I.hμ _ b4 _ b3
    refine ⟨I.hotBox.reg b4 hmu.1 hmu.2 b1 b2, fun x hx => ?_, b4, b3, b1, b2, hmu.1, hmu.2, I⟩
    exact (r3 x hx).2.2.2.symm
  have hregEv : ∀ᶠ r in 𝓝 (0 : ℝ), HotReg 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r) :=
    hgood.mono fun r hr => (hpt r hr).1
  obtain ⟨hreg0, -, hb4, hb3, hb1, hb2, hμpos, hμle, I₀⟩ := hpt 0 hgood.self_of_nhds
  rw [hBc0] at hb4 hμle
  have S₀ := I₀.S
  rw [hBc0] at S₀
  have hlogμ : Aμ ≤ log β₀ := by
    rw [← Real.log_exp Aμ]; exact Real.log_le_log (exp_pos _) (by linarith)
  have haμ : Aμ ≤ ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have hzc0 : |zc 0 - innerC0| ≤ 1 := abs_le.mpr ⟨by linarith [hb3.1], by linarith [hb3.2]⟩
  obtain ⟨μ', hμd, hμb⟩ := hμc ν hν innerC0 da dz haμ hzc0
  have hμsmall : μc 0 ≤ 1 / 4 := by
    have h1 := S₀.hac₂
    have h2 := S₀.hbig
    have h3 := S₀.hlogh
    have hZ6 : (10 : ℝ) ^ 6 ≤ cutZ βh := by unfold cutZ; linarith
    have h4 : cutZ βh ≤ cutZ βh ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
    have h5 : 410 * (mAc K K' β₀ ν + 1) ≤ β₀ / 4 := by
      have : mAc K K' β₀ ν + 1 ≤ cutZ βh := by unfold cutZ at *; linarith
      linarith
    calc μc 0 ≤ 410 * (mAc K K' β₀ ν + 1) / β₀ := hμle
      _ ≤ β₀ / 4 / β₀ := div_le_div_of_nonneg_right h5 hb0.le
      _ = 1 / 4 := by field_simp
  have hμeq : muK K ν innerC0 (ac 0) (zc 0) = μc 0 := rfl
  rw [hμeq] at hμb
  have hμ' : |μ'| ≤ 1 := by
    have h1 : |β₀ / 4 * v.2.2.2.1| ≤ 3 / 5 := abs_le.mpr ⟨by linarith [ha'.1], ha'.2⟩
    have : 2 * μc 0 * (|β₀ / 4 * v.2.2.2.1| + |β₀ / 4 * v.2.2.1|) ≤ 2 * (1 / 4) * (3 / 5 + 1 / 32) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith
  have hla' : |β₀ / 4 * v.2.2.2.1| ≤ 1 := abs_le.mpr ⟨by linarith [ha'.1], by linarith [ha'.2]⟩
  -- Uniform derivatives of `F'` (`u2`) and `D'` (`u4`) on `[-cutZ βh, cutZ βh]`
  obtain ⟨Φ, Φ₁, Θ, Θ₁, -, u2, -, u4, -⟩ := zoneAt_uderiv da hμd dl ds hregEv
  have hI1sub : Icc (-1 : ℝ) 1 ⊆ Icc (-cutZ βh) (cutZ βh) := fun η hη =>
    ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have u2_1 := u2.mono hI1sub
  have u4_1 := u4.mono hI1sub
  -- `P_b(Bc r) = Pstar (ac r)`
  have ha00 : 0 < ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have ha00' : 2 ≤ ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have hP0 : 0 < Pstar (ac 0) := Pstar_pos ha00
  have hP4 : 4 ≤ Pstar (ac 0) := by
    have h1 := (S₀.hPwin _ hb4).1
    have h2 := S₀.hPc₁
    have h3 := S₀.hac₁
    have h4 := S₀.hlog
    have h9 : 1 * mAc K K' β₀ ν ≤ β₀ * mAc K K' β₀ ν :=
      mul_le_mul_of_nonneg_right S₀.hβ (by linarith)
    linarith
  have hPc_eq : ∀ r, Pstar (mZero K K' (Bc r) ν).2.2.2.1 = Pstar (ac r) := fun r => by
    simp only [ac, hYdef, rcY]
  have hPd : HasDerivAt (fun r => Pstar (ac r)) (PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) 0 :=
    hasDerivAt_Pstar_curve da ha00
  have hPinv : HasDerivAt (fun r => (Pstar (ac r))⁻¹)
      (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2) 0 := hPd.inv hP0.ne'
  -- Bounds on `Φ₁, Θ₁, F', D'` on `[-1, 1]` at `r = 0`
  have habs0 : |log βh - log β₀| ≤ 1 / 12 :=
    abs_le.mpr ⟨by linarith [hlogh], by linarith [hlogh]⟩
  have H₀ : MatchHyp (matchDataF K K' β₀ βh ν) := hH β₀ (by linarith) βh hβh0 habs0 ν hν
  set ε₀ := zEps (ac 0) (Pstar (ac 0)) (cutZ βh) with hε₀
  have hε₀0 : 0 ≤ ε₀ := by simp only [hε₀, zEps]; positivity
  have hε₀c : ε₀ ≤ 32 * (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) := S₀.zEps_le hb4
  have hεZ4 : ε₀ * cutZ βh ^ 4 ≤ 1 / 10 ^ 26 := by
    have h1 : (10 : ℝ) ^ 25 * (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) *
        cutZ βh ^ 5 ≤ 1 / 1000 := H₀.hsmall
    have hZ1 : 1 ≤ cutZ βh := by linarith
    have hεc0 : 0 ≤ mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν) := H₀.hε
    have h2 : ε₀ * cutZ βh ^ 4 ≤ 32 * (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) *
        cutZ βh ^ 4 := mul_le_mul_of_nonneg_right hε₀c (by positivity)
    have h3 : (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 4 ≤
        (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 5 := by
      have : cutZ βh ^ 4 ≤ cutZ βh ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
      exact mul_le_mul_of_nonneg_left this hεc0
    linarith
  have hZ1 : 1 ≤ cutZ βh := by linarith
  have hε_le : ε₀ ≤ 1 / 10 ^ 26 := by
    have h1 : 1 ≤ cutZ βh ^ 4 := one_le_pow₀ hZ1
    have : ε₀ ≤ ε₀ * cutZ βh ^ 4 := le_mul_of_one_le_right hε₀0 h1
    linarith
  have hΦ₁Θ₁_bd : ∀ η ∈ Icc (-1 : ℝ) 1, |Φ₁ η| ≤ 2 ∧ |Θ₁ η| ≤ 1 := by
    intro η hη
    obtain ⟨Φ', Φ₁', -, Θ₁', -, hΦ₁', -, hΘ₁', -, -, bΦ, -, bΘ⟩ :=
      zoneAt_C1_gen da hμd dl ds hla' hμ' (hl'.trans (by norm_num)) (hs'.trans (by norm_num))
        (hμsmall.trans (by norm_num)) hregEv η (hI1sub hη)
    have e1 : Φ₁ η = Φ₁' := (u2_1.hasDerivAt hη).unique hΦ₁'
    have e2 : Θ₁ η = Θ₁' := (u4_1.hasDerivAt hη).unique hΘ₁'
    rw [e1, e2]
    have h01 := abs_zPhi01_le hb1.1 hb1.2 (abs_le.mpr hb2) hl' hs' hη
    have hw1 : thw (lc 0 * (η - sc 0)) ≤ 1 := thw_le_one _
    have hΦ1_err : |Φ₁' - zPhi01 (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) η| ≤ 1 := by
      have h1 : |Φ₁' - zPhi01 (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) η| ≤
          10000 * (3 * 10 ^ 9 + 13) * ε₀ * cutZ βh ^ 4 * thw (lc 0 * (η - sc 0)) := by
        linarith [abs_nonneg (Φ' - zPhi0 (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) η)]
      have h2 : 10000 * (3 * 10 ^ 9 + 13) * ε₀ * cutZ βh ^ 4 * thw (lc 0 * (η - sc 0)) ≤
          10000 * (3 * 10 ^ 9 + 13) * (ε₀ * cutZ βh ^ 4) * 1 := by
        have hpos : 0 ≤ 10000 * (3 * 10 ^ 9 + 13) * ε₀ * cutZ βh ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left hw1 hpos
        linarith
      linarith
    constructor
    · have := abs_sub_abs_le_abs_sub Φ₁' (zPhi01 (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) η)
      linarith
    · linarith
  -- Bounds on `F'(η)` and `D'(η)` at `r = 0` on `[-1, 1]`
  obtain ⟨hzsol0, -, -, -, -, hzpt0, -, -⟩ := zoneAt_spec hreg0
  have hFD0_bd : ∀ η ∈ Icc (-1 : ℝ) 1,
      |(zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.1 η| ≤ 4 ∧
      |(zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.2 η| ≤ 1 := by
    intro η hη
    obtain ⟨-, -, hDb, hD1b, Δ, hFeq, -⟩ := hzpt0 η (hI1sub hη)
    have hen := zoneAt_energy hreg0 η (hI1sub hη)
    rw [hFeq] at hen
    have hif0 : 0 < innerF (innerTheta (lc 0 * (η + Δ - sc 0))) := innerF_pos (innerTheta_pos _)
    have hD2 : (zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η ≤
        2 * log (lc 0) + 1 := by
      have := (abs_le.mp hDb).2; linarith
    have hexpD : exp ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η) ≤ 7 / 2 := by
      have h1 := Real.exp_le_exp.mpr hD2
      have h2 : exp (2 * log (lc 0) + 1) = lc 0 ^ 2 * exp 1 := by
        rw [Real.exp_add, show 2 * log (lc 0) = log (lc 0) * 2 by ring, Real.exp_mul,
          Real.exp_log (by linarith [hb1.1])]
        norm_cast
      have h4 : lc 0 ^ 2 ≤ 121 / 100 := by
        have := hb1.1; have := hb1.2; nlinarith
      have h5 : lc 0 ^ 2 * exp 1 ≤ 121 / 100 * 2.7182818286 :=
        mul_le_mul h4 Real.exp_one_lt_d9.le (exp_pos 1).le (by norm_num)
      linarith
    have hif1 : innerF (innerTheta (lc 0 * (η + Δ - sc 0))) ≤ 1 := by
      unfold innerF
      have h1 : 0 < innerTheta (lc 0 * (η + Δ - sc 0)) := innerTheta_pos _
      have h2 : 0 ≤ (1 + innerTheta (lc 0 * (η + Δ - sc 0))) *
          exp (-innerTheta (lc 0 * (η + Δ - sc 0))) := by positivity
      linarith
    have hsq : ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.1 η) ^ 2 ≤ 16 := by
      have h1 := (abs_le.mp hen).2
      have h2 : exp ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η) *
          innerF (innerTheta (lc 0 * (η + Δ - sc 0))) ≤ 7 / 2 := by
        have := mul_le_mul hexpD hif1 hif0.le (by norm_num)
        linarith
      have h3 : 25 * (3 * 10 ^ 9 + 4) * ε₀ ≤ 1 / 100 := by linarith
      have h4 : 0 ≤ exp ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η) *
          innerF (innerTheta (lc 0 * (η + Δ - sc 0))) := by positivity
      nlinarith
    have hF1 : |(zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.1 η| ≤ 4 := by
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
      exact h1
    have hD1_le : |(zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.2 η| ≤ 1 := by
      have hdiv : (3 * 10 ^ 9 + 13) * ε₀ / cutZ βh ≤ (3 * 10 ^ 9 + 13) * ε₀ :=
        div_le_self (by positivity) hZ1
      linarith [hD1b, hε_le]
    exact ⟨hF1, hD1_le⟩
  -- Build the integrand `G(η, r) = ω(η) * ((1 + (η - c₀)/P_b(r)) * (F'_r(η) - D'_r(η)) - 2/P_b(r))`
  let F' : ℝ → ℝ → ℝ := fun η r => (zoneAt 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r)).2.1 η
  let D' : ℝ → ℝ → ℝ := fun η r => (zoneAt 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r)).2.2.2 η
  let X : ℝ → ℝ → ℝ := fun η r => 1 + (η - innerC0) * (Pstar (ac r))⁻¹
  let X' : ℝ → ℝ := fun η => (η - innerC0) * (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2)
  have hX_ud : UDeriv (Icc (-1 : ℝ) 1) X X' 0 := by
    have h1 := UDeriv.mul_left (s := Icc (-1 : ℝ) 1) hPinv (g := fun η => η - innerC0)
      (A := 1 + |innerC0|) (fun η hη => (abs_sub _ _).trans (by linarith [(abs_le.mpr hη)]))
    have h2 := (UDeriv.const (s := Icc (-1 : ℝ) 1) (r₀ := (0 : ℝ)) (fun _ : ℝ => (1 : ℝ))).add h1
    refine (h2.congr (Eventually.of_forall fun r η _ => by simp only [X]; ring)).congr_deriv
      fun η _ => by simp only [X']; ring
  have hFD_ud : UDeriv (Icc (-1 : ℝ) 1) (fun η r => F' η r - D' η r) (fun η => Φ₁ η - Θ₁ η) 0 :=
    u2_1.sub u4_1
  -- Uniform bounds on `X, X', F' - D', Φ₁ - Θ₁` on `[-1, 1]`
  have hPD_le : PstarD (ac 0) ≤ Pstar (ac 0) := PstarD_le ha00' hP4
  have hPD0 : 0 < PstarD (ac 0) := PstarD_pos ha00
  have hPinv'_le : |-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2| ≤ 1 / Pstar (ac 0) := by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hPD0, abs_of_pos (by linarith [ha'.1]),
      abs_of_pos (pow_pos hP0 2), div_le_div_iff₀ (pow_pos hP0 2) hP0]
    have : PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1) ≤ Pstar (ac 0) * 1 :=
      mul_le_mul hPD_le (by linarith [ha'.2]) (by linarith [ha'.1]) hP0.le
    nlinarith
  have hηc0_le : ∀ η ∈ Icc (-1 : ℝ) 1, |η - innerC0| ≤ 3 := fun η hη => by
    have hc := innerC0_bounds
    have hη1 : |η| ≤ 1 := abs_le.mpr hη
    have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact (abs_sub _ _).trans (by linarith)
  have hX_bd : ∀ η ∈ Icc (-1 : ℝ) 1, |X η 0| ≤ 2 ∧ |X' η| ≤ 1 := fun η hη => by
    have hηc := hηc0_le η hη
    constructor
    · simp only [X]
      calc |1 + (η - innerC0) * (Pstar (ac 0))⁻¹|
          ≤ 1 + |(η - innerC0) * (Pstar (ac 0))⁻¹| := by
            have := abs_add_le (1 : ℝ) ((η - innerC0) * (Pstar (ac 0))⁻¹)
            rwa [abs_one] at this
        _ = 1 + |η - innerC0| / Pstar (ac 0) := by
            rw [abs_mul, abs_inv, abs_of_pos hP0, div_eq_mul_inv]
        _ ≤ 1 + 3 / 4 := by
            have : |η - innerC0| / Pstar (ac 0) ≤ 3 / 4 := by
              rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
            linarith
        _ ≤ 2 := by norm_num
    · simp only [X', abs_mul]
      calc |η - innerC0| * |-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2|
          ≤ 3 * (1 / Pstar (ac 0)) := mul_le_mul hηc hPinv'_le (abs_nonneg _) (by norm_num)
        _ ≤ 3 * (1 / 4) := by gcongr
        _ ≤ 1 := by norm_num
  have hprod_ud : UDeriv (Icc (-1 : ℝ) 1) (fun η r => X η r * (F' η r - D' η r))
      (fun η => X' η * (F' η 0 - D' η 0) + X η 0 * (Φ₁ η - Θ₁ η)) 0 := by
    refine hX_ud.mul hFD_ud (A := 5) (by norm_num) ?_ ?_ ?_ ?_
    · exact fun η hη => (hX_bd η hη).1.trans (by norm_num)
    · exact fun η hη => (hX_bd η hη).2.trans (by norm_num)
    · intro η hη
      obtain ⟨h1, h2⟩ := hFD0_bd η hη
      exact (abs_sub _ _).trans (by linarith)
    · intro η hη
      obtain ⟨h1, h2⟩ := hΦ₁Θ₁_bd η hη
      exact (abs_sub _ _).trans (by linarith)
  have h2P_ud : UDeriv (Icc (-1 : ℝ) 1) (fun _ r => 2 * (Pstar (ac r))⁻¹)
      (fun _ => 2 * (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2)) 0 :=
    (UDeriv.of_hasDerivAt hPinv).const_mul 2
  have hinner_ud := hprod_ud.sub h2P_ud
  set G : ℝ → ℝ → ℝ := fun η r => ω η * (X η r * (F' η r - D' η r) - 2 * (Pstar (ac r))⁻¹)
  set G' : ℝ → ℝ := fun η => ω η * ((X' η * (F' η 0 - D' η 0) + X η 0 * (Φ₁ η - Θ₁ η)) -
    2 * (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2))
  -- Multiply by `ω η` (bounded on `[-1, 1]`)
  obtain ⟨Mω, hMω⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hω.continuousOn : ContinuousOn ω (Icc (-1 : ℝ) 1))
  have hMω0 : 0 ≤ Mω := (norm_nonneg _).trans (hMω 0 ⟨by norm_num, by norm_num⟩)
  have hG_ud : UDeriv (Icc (-1 : ℝ) 1) G G' 0 := by
    refine ((UDeriv.const (s := Icc (-1 : ℝ) 1) (r₀ := (0 : ℝ)) ω).mul hinner_ud
      (A := max Mω 20) (by positivity) ?_ ?_ ?_ ?_).congr_deriv fun η _ => by
        simp only [G']; ring
    · exact fun η hη => (by simpa [Real.norm_eq_abs] using hMω η hη : |ω η| ≤ Mω).trans (le_max_left _ _)
    · exact fun _ _ => by rw [abs_zero]; positivity
    · intro η hη
      obtain ⟨h1, h2⟩ := hFD0_bd η hη
      have hX := (hX_bd η hη).1
      have hsub : |F' η 0 - D' η 0| ≤ 5 := (abs_sub _ _).trans (by linarith)
      have hp : |X η 0 * (F' η 0 - D' η 0)| ≤ 10 := by
        rw [abs_mul]; exact (mul_le_mul hX hsub (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have h2p : |2 * (Pstar (ac 0))⁻¹| ≤ 1 := by
        rw [abs_mul, abs_two, abs_inv, abs_of_pos hP0, ← div_eq_mul_inv, div_le_one hP0]; linarith
      exact ((abs_sub _ _).trans (by linarith)).trans (le_max_right _ _)
    · intro η hη
      obtain ⟨h1, h2⟩ := hFD0_bd η hη
      obtain ⟨h3, h4⟩ := hΦ₁Θ₁_bd η hη
      obtain ⟨hX, hX'⟩ := hX_bd η hη
      have hFD_sub : |F' η 0 - D' η 0| ≤ 5 := (abs_sub _ _).trans (by linarith)
      have hΦΘ_sub : |Φ₁ η - Θ₁ η| ≤ 3 := (abs_sub _ _).trans (by linarith)
      have hs1 : |X' η * (F' η 0 - D' η 0)| ≤ 5 := by
        rw [abs_mul]; exact (mul_le_mul hX' hFD_sub (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hs2 : |X η 0 * (Φ₁ η - Θ₁ η)| ≤ 6 := by
        rw [abs_mul]; exact (mul_le_mul hX hΦΘ_sub (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hs3 : |2 * (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2)| ≤ 1 := by
        rw [abs_mul, abs_two]
        calc 2 * |-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2|
            ≤ 2 * (1 / Pstar (ac 0)) := mul_le_mul_of_nonneg_left hPinv'_le (by norm_num)
          _ ≤ 2 * (1 / 4) := by gcongr
          _ ≤ 1 := by norm_num
      exact ((abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))).trans
        (le_max_right _ _)
  -- Continuity of `η ↦ G η r` on `[-1, 1]` for `r` near `0`, hence continuity of `G'`
  have hGc : ∀ᶠ r in 𝓝 (0 : ℝ), ContinuousOn (fun η => G η r) (Icc (-1 : ℝ) 1) := by
    filter_upwards [hregEv] with r hr
    obtain ⟨hzsol, -⟩ := zoneAt_spec hr
    have hF'c : ContinuousOn (fun η => F' η r) (Icc (-1 : ℝ) 1) := fun η hη =>
      (hzsol η (hI1sub hη)).2.1.continuousAt.continuousWithinAt
    have hD'c : ContinuousOn (fun η => D' η r) (Icc (-1 : ℝ) 1) := fun η hη =>
      (hzsol η (hI1sub hη)).2.2.2.continuousAt.continuousWithinAt
    have hXc : ContinuousOn (fun η => X η r) (Icc (-1 : ℝ) 1) := by
      unfold X; fun_prop
    exact hω.continuousOn.mul ((hXc.mul (hF'c.sub hD'c)).sub continuousOn_const)
  have hG'c : ContinuousOn G' (Icc (-1 : ℝ) 1) := hG_ud.continuousOn hGc
  -- Differentiate the integral `r ↦ ∫ η in (-1)..1, G η r`
  have hint_ud := hG_ud.integral (by norm_num : (-1 : ℝ) ≤ 1) hGc hG'c
  have hint_d : HasDerivAt (fun r => ∫ η in (-1 : ℝ)..1, G η r) (∫ η in (-1 : ℝ)..1, G' η) 0 :=
    hint_ud.hasDerivAt ⟨by norm_num, le_rfl⟩
  -- Identify `pinNormDenom ω (P_b (Bc r)) w'_(Bc r) = d₀⁻¹ * ∫ η in (-1)..1, G η r` near `r = 0`
  set d₀ := ∫ η, ω η * deriv innerTheta η with hd₀_def
  have hjeq : ∀ᶠ r in 𝓝 (0 : ℝ),
      R10.pinNormDenom ω (Pstar (mZero K K' (Bc r) ν).2.2.2.1)
        (asmW' K K' (Bc r) ν (mZero K K' (Bc r) ν)) =
      d₀⁻¹ * ∫ η in (-1 : ℝ)..1, G η r := by
    filter_upwards [hgood] with r hr
    obtain ⟨hreg_r, hw'_r, hb4_r, -, -, -, -, -, I_r⟩ := hpt r hr
    have S_r := I_r.S
    have ha_r0 : 0 < ac r := by linarith [hb4_r.1, S_r.hac₁, S_r.hlog]
    have hPr : 0 < Pstar (ac r) := Pstar_pos ha_r0
    have hPr_ge : 4 * (1 + |innerC0|) ≤ Pstar (ac r) := by
      have h1 := (S_r.hPwin _ hb4_r).1
      have h2 := S_r.hPc₁
      have h3 := S_r.hac₁
      have h4 := S_r.hlog
      have h5 := S_r.hβ
      have hc := innerC0_bounds
      have h9 : 1 * mAc K K' (Bc r) ν ≤ Bc r * mAc K K' (Bc r) ν :=
        mul_le_mul_of_nonneg_right h5 (by linarith)
      have habs_c0 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
      linarith
    have hZ_r : 2 ≤ cutZ βh := by linarith
    have hpos_r : ∀ x, |innerC0 + Pstar (ac r) * (x - 1)| ≤ 1 → 0 < x := by
      intro x hx
      have h1 : |Pstar (ac r) * (x - 1)| ≤ 1 + |innerC0| := by
        have e : Pstar (ac r) * (x - 1) = (innerC0 + Pstar (ac r) * (x - 1)) - innerC0 := by ring
        rw [e]; exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_of_pos hPr] at h1
      have h1x : 1 - x ≤ |x - 1| := by linarith [neg_abs_le (x - 1)]
      have h2 : Pstar (ac r) * (1 - x) ≤ Pstar (ac r) * (1 / 4) := by
        have : Pstar (ac r) * (1 - x) ≤ Pstar (ac r) * |x - 1| :=
          mul_le_mul_of_nonneg_left h1x hPr.le
        linarith
      have h3 : 1 - x ≤ 1 / 4 := le_of_mul_le_mul_left h2 hPr
      linarith
    unfold R10.pinNormDenom pinRaw
    rw [hPc_eq r, ← hd₀_def]
    congr 1
    rw [pin_setIntegral_eq hωs hpos_r]
    -- Change of variables `η = innerC0 + Pstar (ac r) * (x - 1)`
    have hcv := integral_comp_pin
      (fun η => ω η * (-(X η r * asmW' K K' (Bc r) ν (mZero K K' (Bc r) ν) (X η r)) - 2))
      innerC0 hPr
    have hfun : (fun x => ω (innerC0 + Pstar (ac r) * (x - 1)) *
        (-(x * asmW' K K' (Bc r) ν (mZero K K' (Bc r) ν) x) - 2)) =
        fun x => ω (innerC0 + Pstar (ac r) * (x - 1)) *
          (-(X (innerC0 + Pstar (ac r) * (x - 1)) r *
            asmW' K K' (Bc r) ν (mZero K K' (Bc r) ν)
              (X (innerC0 + Pstar (ac r) * (x - 1)) r)) - 2) := by
      funext x
      have hx : X (innerC0 + Pstar (ac r) * (x - 1)) r = x := by
        simp only [X]; field_simp [hPr.ne']; ring
      rw [hx]
    rw [hfun, hcv]
    -- Rewrite `∫ η, ...` as `∫ η in (-1)..1, ...` and identify `asmW'` on the middle region
    have hsupp_int : ∫ η, ω η * (-(X η r * asmW' K K' (Bc r) ν (mZero K K' (Bc r) ν) (X η r)) - 2) =
        ∫ η in Ioc (-1 : ℝ) 1,
          ω η * (-(X η r * asmW' K K' (Bc r) ν (mZero K K' (Bc r) ν) (X η r)) - 2) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro η hη
      have h1 : 1 ≤ |η| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hη
        rcases hη with h | h
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl h.le)
      rw [hωs η h1, zero_mul]
    rw [hsupp_int, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η hη => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hη
    have hη_abs : |η| ≤ 1 := abs_le.mpr hη
    have hX_pos : 0 < X η r := by
      apply hpos_r
      have e : innerC0 + Pstar (ac r) * (X η r - 1) = η := by
        simp only [X]; field_simp [hPr.ne']; ring
      rwa [e]
    rw [hw'_r (X η r) hX_pos.le]
    have hmid1 : aEll βh (Y r) < X η r := by
      show 1 - (cutZ βh + innerC0) / Pstar (ac r) < 1 + (η - innerC0) * (Pstar (ac r))⁻¹
      rw [← div_eq_mul_inv]
      have : -(cutZ βh + innerC0) / Pstar (ac r) < (η - innerC0) / Pstar (ac r) :=
        div_lt_div_of_pos_right (by linarith [hη.1, hZ100]) hPr
      have : -((cutZ βh + innerC0) / Pstar (ac r)) < (η - innerC0) / Pstar (ac r) := by
        rwa [← neg_div]
      linarith
    have hmid2 : X η r ≤ aR βh (Y r) := by
      show 1 + (η - innerC0) * (Pstar (ac r))⁻¹ ≤ 1 + (cutZ βh - innerC0) / Pstar (ac r)
      rw [← div_eq_mul_inv]
      have : (η - innerC0) / Pstar (ac r) ≤ (cutZ βh - innerC0) / Pstar (ac r) :=
        div_le_div_of_nonneg_right (by linarith [hη.2]) hPr.le
      linarith
    rw [(asmFF_mid hmid1 hmid2).2.2.2]
    have eη : innerC0 + Pstar (ac r) * (X η r - 1) = η := by
      simp only [X]; field_simp [hPr.ne']; ring
    rw [eη]
    have hm1 : (mPiece K βh ν (Y r)).2.1 η = F' η r := rfl
    have hm2 : (mPiece K βh ν (Y r)).2.2.2 η = D' η r := rfl
    have haY : (Y r).2.2.2.1 = ac r := rfl
    rw [haY, hm1, hm2]
    simp only [G]
    field_simp [hPr.ne']
    ring
  -- Pull back derivative from `r = 0` to `β = β₀`
  have hj_r : HasDerivAt
      (fun r => R10.pinNormDenom ω (Pstar (mZero K K' (Bc r) ν).2.2.2.1)
        (asmW' K K' (Bc r) ν (mZero K K' (Bc r) ν)))
      (d₀⁻¹ * ∫ η in (-1 : ℝ)..1, G' η) 0 :=
    (hint_d.const_mul d₀⁻¹).congr_of_eventuallyEq hjeq
  set ρ : ℝ → ℝ := fun β => 4 / β₀ * (β - β₀) with hρdef
  have hρ : HasDerivAt ρ (4 / β₀) β₀ := by
    simpa [hρdef] using ((hasDerivAt_id β₀).sub_const β₀).const_mul (4 / β₀)
  have hρ0 : ρ β₀ = 0 := by simp [hρdef]
  have hBρ : ∀ β, Bc (ρ β) = β := fun β => by simp only [hBcdef, hρdef]; field_simp; ring
  have hj_β : HasDerivAt
      (fun β => R10.pinNormDenom ω (Pstar (mZero K K' β ν).2.2.2.1)
        (asmW' K K' β ν (mZero K K' β ν)))
      ((d₀⁻¹ * ∫ η in (-1 : ℝ)..1, G' η) * (4 / β₀)) β₀ := by
    have h1 := (show HasDerivAt _ _ (ρ β₀) by rwa [hρ0]).comp β₀ hρ
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun β => ?_)
    simp only [Function.comp_apply, hBρ]
  refine ⟨(d₀⁻¹ * ∫ η in (-1 : ℝ)..1, G' η) * (4 / β₀), hj_β, ?_⟩
  -- Bound `|β₀ * j'| ≤ 100 * |d₀|⁻¹ * ∫ |ω|`
  have hcancel : β₀ * ((d₀⁻¹ * ∫ η in (-1 : ℝ)..1, G' η) * (4 / β₀)) =
      4 * d₀⁻¹ * ∫ η in (-1 : ℝ)..1, G' η := by field_simp
  rw [hcancel, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_inv]
  have hG'_pt : ∀ η ∈ Icc (-1 : ℝ) 1, |G' η| ≤ 25 * |ω η| := by
    intro η hη
    obtain ⟨h1, h2⟩ := hFD0_bd η hη
    obtain ⟨h3, h4⟩ := hΦ₁Θ₁_bd η hη
    obtain ⟨hX, hX'⟩ := hX_bd η hη
    have hFD_sub : |F' η 0 - D' η 0| ≤ 5 := (abs_sub _ _).trans (by linarith)
    have hΦΘ_sub : |Φ₁ η - Θ₁ η| ≤ 3 := (abs_sub _ _).trans (by linarith)
    have hs1 : |X' η * (F' η 0 - D' η 0)| ≤ 5 := by
      rw [abs_mul]; exact (mul_le_mul hX' hFD_sub (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hs2 : |X η 0 * (Φ₁ η - Θ₁ η)| ≤ 6 := by
      rw [abs_mul]; exact (mul_le_mul hX hΦΘ_sub (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hs3 : |2 * (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_two]
      calc 2 * |-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2|
          ≤ 2 * (1 / Pstar (ac 0)) := mul_le_mul_of_nonneg_left hPinv'_le (by norm_num)
        _ ≤ 2 * (1 / 4) := by gcongr
        _ ≤ 1 := by norm_num
    have hbr : |X' η * (F' η 0 - D' η 0) + X η 0 * (Φ₁ η - Θ₁ η) -
        2 * (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2)| ≤ 25 := by
      have htri1 := abs_sub (X' η * (F' η 0 - D' η 0) + X η 0 * (Φ₁ η - Θ₁ η))
        (2 * (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2))
      have htri2 := abs_add_le (X' η * (F' η 0 - D' η 0)) (X η 0 * (Φ₁ η - Θ₁ η))
      linarith
    simp only [G', abs_mul]
    calc |ω η| * |X' η * (F' η 0 - D' η 0) + X η 0 * (Φ₁ η - Θ₁ η) -
            2 * (-(PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1)) / Pstar (ac 0) ^ 2)|
        ≤ |ω η| * 25 := mul_le_mul_of_nonneg_left hbr (abs_nonneg _)
      _ = 25 * |ω η| := by ring
  have hint_le : |∫ η in (-1 : ℝ)..1, G' η| ≤ 25 * ∫ η, |ω η| := by
    have h1 : |∫ η in (-1 : ℝ)..1, G' η| ≤ ∫ η in (-1 : ℝ)..1, |G' η| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have h2 : ∫ η in (-1 : ℝ)..1, |G' η| ≤ ∫ η in (-1 : ℝ)..1, 25 * |ω η| := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_abs.comp_continuousOn hG'c).intervalIntegrable_of_Icc (by norm_num))
        ((continuous_const.mul (continuous_abs.comp hω)).intervalIntegrable _ _) hG'_pt
    have h3 : ∫ η in (-1 : ℝ)..1, 25 * |ω η| = 25 * ∫ η, |ω η| := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      congr 1
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro η hη
      have h1' : 1 ≤ |η| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hη
        rcases hη with h | h
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl h.le)
      simp [hωs η h1']
    linarith
  calc 4 * |d₀|⁻¹ * |∫ η in (-1 : ℝ)..1, G' η|
      ≤ 4 * |d₀|⁻¹ * (25 * ∫ η, |ω η|) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 100 * |d₀|⁻¹ * ∫ η, |ω η| := by ring

set_option maxHeartbeats 4000000 in
/-- **Lemma `pinparamv4:row` (Full constructed-family theorem: differentiability, exact formulas,
normalization derivative, local support estimate, and polynomial dual norms)**:
for any `C¹` pin kernel `ω` supported in `[-1, 1]` with `d₀ = ∫ ω ϑ' ≠ 0`, there is a constant
`C > 0` (independent of `β, ν, a`) and `β₁` such that for every base parameter `β₀ ≥ β₁` and
every `ν ∈ [1/2, 1]`, in the fixed Gaussian space `𝓗₀ = L²((0, ∞), e^{-a₀ x² / 2} dx)`
(`a₀ = a(β₀)`):
1. Both `ℓ_raw(β) = R10.pinRawCLM a₀ ω (P_b β)` and `ℓ(β) = R10.pinCLM a₀ ω (P_b β) w'_β` are
   differentiable at every `β ∈ ball β₀ (1/4)` in the operator norm of `(𝓗₀ × 𝓗₀) →L[ℂ] ℂ`.
2. At `β₀`, writing `ℓ̇_raw = β₀ • ℓ_raw'`, `ℓ̇ = β₀ • ℓ'`, `j_β = R10.pinNormDenom ω (P_b β) w'_β`,
   and `j̇_β = β₀ * j'`, we have `1/2 ≤ j_{β₀} ≤ 3/2`, `|j̇_{β₀}| ≤ C`, the exact equations
   `(pinparamv4:exact)` and `(pinparamv4:normalized)`:
   * `ℓ̇_raw U = (Ṗ_b / (P_b d₀)) ∫₀^∞ (ζ - c₀) ω'(ζ) U_v(x) dx` for all `U` with `U.2 ∈ formDomain ha₀`,
   * `ℓ̇ = j_{β₀}⁻¹ • ℓ̇_raw - (j_{β₀}⁻¹ j̇_{β₀}) • ℓ(β₀)` in `(𝓗₀ × 𝓗₀) →L[ℂ] ℂ`.
3. The local support estimate `(pinparamv4:localrow)`: for every `U` with `U.2 ∈ formDomain ha₀`
   and `S ≥ 0` bounding `‖ouRep ha₀ U.2 x‖ ≤ S` on `{x | |c₀ + P_b(x - 1)| ≤ 1}`,
   `‖ℓ(β₀) U‖ + ‖ℓ̇ U‖ ≤ C * S / P_b(β₀)`.
4. Bounded (hence polynomial in `a₀`) dual norms:
   `‖ℓ_raw(β₀)‖ + ‖ℓ̇_raw‖ + ‖ℓ(β₀)‖ + ‖ℓ̇‖ ≤ C`. -/
theorem pinparamv4_row_family (hF : ColdFamily K K') {ω ω' : ℝ → ℝ}
    (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a₀ := (mZero K K' β₀ ν).2.2.2.1
      let P_b : ℝ → ℝ := fun β => Pstar (mZero K K' β ν).2.2.2.1
      let j : ℝ → ℝ := fun β =>
        R10.pinNormDenom ω (P_b β) (asmW' K K' β ν (mZero K K' β ν))
      let d₀ := ∫ η, ω η * deriv innerTheta η
      ∃ (ha₀ : 0 < a₀) (ℓ_raw ℓ : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ)
        (ℓ_raw' ℓ' : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ) (j' : ℝ),
        (∀ β ∈ ball β₀ (1 / 4), ∃ hP : 0 < P_b β,
          ℓ_raw β = R10.pinRawCLM a₀ ω (P_b β) hP hω hωs ∧
          ℓ β = R10.pinCLM a₀ ω (P_b β) (asmW' K K' β ν (mZero K K' β ν)) hP hω hωs ∧
          DifferentiableAt ℝ ℓ_raw β ∧ DifferentiableAt ℝ ℓ β) ∧
        HasDerivAt ℓ_raw ℓ_raw' β₀ ∧
        HasDerivAt ℓ ℓ' β₀ ∧
        HasDerivAt j j' β₀ ∧
        1 / 2 ≤ j β₀ ∧ j β₀ ≤ 3 / 2 ∧
        |β₀ * j'| ≤ C ∧
        -- Equation `(pinparamv4:exact)`
        (∀ U : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀), U.2 ∈ formDomain ha₀ →
          ((β₀ : ℝ) • ℓ_raw') U =
            ((β₀ * deriv P_b β₀ / (P_b β₀ * d₀) : ℝ) : ℂ) *
              ∫ x in Ioi (0 : ℝ),
                ((((innerC0 + P_b β₀ * (x - 1) - innerC0) *
                    ω' (innerC0 + P_b β₀ * (x - 1)) : ℝ) : ℂ) *
                  ouRep ha₀ U.2 x)) ∧
        -- Equation `(pinparamv4:normalized)`
        (β₀ : ℝ) • ℓ' =
          (((j β₀)⁻¹ : ℝ) : ℂ) • ((β₀ : ℝ) • ℓ_raw') -
            ((((j β₀)⁻¹ * (β₀ * j') : ℝ) : ℂ) • ℓ β₀) ∧
        -- Equation `(pinparamv4:localrow)`
        (∀ (U : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) (S : ℝ),
          U.2 ∈ formDomain ha₀ →
          (∀ x, |innerC0 + P_b β₀ * (x - 1)| ≤ 1 → ‖ouRep ha₀ U.2 x‖ ≤ S) →
          ‖ℓ β₀ U‖ + ‖((β₀ : ℝ) • ℓ') U‖ ≤ C * S / P_b β₀) ∧
        -- Polynomial (in fact `O(1)`) dual norms
        ‖ℓ_raw β₀‖ + ‖(β₀ : ℝ) • ℓ_raw'‖ + ‖ℓ β₀‖ + ‖(β₀ : ℝ) • ℓ'‖ ≤ C := by
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨βj, hj⟩ := pinNormDenom_hasDerivAt_family hF hω hωs
  obtain ⟨Ch, -, hHC⟩ := highv4_coefficients_family hF hω hωs hd₀ (M := 1) one_pos
  obtain ⟨βhc, hhc⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set d₀ := ∫ η, ω η * deriv innerTheta η with hd₀_def
  set Kω := |d₀|⁻¹ * (∫ η, |ω η|) with hKω_def
  set Kω' := |d₀|⁻¹ * (1 + |innerC0|) * (∫ η, |ω' η|) with hKω'_def
  set Nω := |d₀|⁻¹ * Real.sqrt (exp 2 * ∫ η, ω η ^ 2) with hNω_def
  set Nω' := |d₀|⁻¹ * (1 + |innerC0|) * Real.sqrt (exp 2 * ∫ η, ω' η ^ 2) with hNω'_def
  set C : ℝ := 1 + 100 * Kω + 6 * Kω' + 6 * Kω * (1 + 200 * Kω) +
    3 * Nω + 9 * Nω' + 600 * Kω * Nω + 200 * Kω * (1 + 2 * Nω) with hC_def
  have hKω0 : 0 ≤ Kω := mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
  have hKω'0 : 0 ≤ Kω' :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (by positivity))
      (integral_nonneg fun _ => abs_nonneg _)
  have hNω0 : 0 ≤ Nω := mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hNω'0 : 0 ≤ Nω' :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (by positivity)) (Real.sqrt_nonneg _)
  have hC0 : 0 < C := by
    rw [hC_def]; positivity
  -- Need `4 * (1 + |c₀|) * a₀ ≤ P_b β` on `[β₀ - 1/2, β₀ + 1/2]`.
  -- From `AsmFacts`, `a₀ ≤ 6 log β₀` and `P_b β ≥ β`, so `24 (1 + |c₀|) log β₀ ≤ β₀ - 1/2` suffices.
  have hlog_small : ∃ βS : ℝ, ∀ β ≥ βS, 48 * (1 + |innerC0|) * log β + 10 ≤ β := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : ∀ᶠ β in atTop, log β / β < 1 / (96 * (1 + |innerC0|)) := by
      have hpos : (0 : ℝ) < 1 / (96 * (1 + |innerC0|)) := by positivity
      simpa using (tendsto_order.1 ht).2 _ hpos
    obtain ⟨βS, hβS⟩ := eventually_atTop.mp (h1.and (eventually_ge_atTop (20 : ℝ)))
    refine ⟨βS, fun β hβ => ?_⟩
    obtain ⟨hl, h20⟩ := hβS β hβ
    have hβ0 : 0 < β := by linarith
    have h2 : 48 * (1 + |innerC0|) * log β ≤ β / 2 := by
      have := (div_lt_iff₀ hβ0).mp hl
      have e : 48 * (1 + |innerC0|) * (1 / (96 * (1 + |innerC0|)) * β) = β / 2 := by
        have hne : 1 + |innerC0| ≠ 0 := by positivity
        field_simp [hne]; ring
      have h3 := mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ 48 * (1 + |innerC0|))
      linarith
    linarith
  obtain ⟨βS, hβS⟩ := hlog_small
  refine ⟨C, hC0, max (max (max βC βj) (max βhc βZ)) (max βA βS) + 1, fun β₀ hβ₀ ν hν => ?_⟩
  have hgood : ∀ β, β₀ - 1 / 2 ≤ β →
      βC ≤ β ∧ βj ≤ β ∧ βhc ≤ β ∧ βZ ≤ β ∧ βA ≤ β ∧ βS ≤ β := by
    intro β hβ
    have hL : max (max (max βC βj) (max βhc βZ)) (max βA βS) ≤ β := by linarith
    have hm1 := le_trans (le_max_left _ _) hL
    have hm2 := le_trans (le_max_right _ _) hL
    exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1,
      le_trans (le_max_left _ _) hm2, le_trans (le_max_right _ _) hm2⟩
  set a₀ := (mZero K K' β₀ ν).2.2.2.1 with ha₀_def
  set P_b : ℝ → ℝ := fun β => Pstar (mZero K K' β ν).2.2.2.1 with hPb_def
  set j : ℝ → ℝ := fun β => R10.pinNormDenom ω (P_b β) (asmW' K K' β ν (mZero K K' β ν)) with hj_def
  have hF0_asm : AsmFacts K K' β₀ ν (mZero K K' β₀ ν) := by
    have hg := hgood β₀ (by linarith)
    obtain ⟨hy, hy0⟩ := hZ β₀ hg.2.2.2.1 ν hν
    exact hA β₀ hg.2.2.2.2.1 ν hν _ hy hy0
  have ha₀_ge1 : 1 ≤ a₀ := by linarith [hF0_asm.ha]
  have ha₀ : 0 < a₀ := by linarith
  have hβ₀_pos : 0 < β₀ := hF0_asm.hβ
  have hlow : 0 < β₀ - 1 / 2 := by
    have hg := hgood (β₀ - 1 / 2) le_rfl
    obtain ⟨hy, hy0⟩ := hZ (β₀ - 1 / 2) hg.2.2.2.1 ν hν
    exact (hA (β₀ - 1 / 2) hg.2.2.2.2.1 ν hν _ hy hy0).hβ
  -- Verify `P_b` hypotheses on `[β₀ - 1/2, β₀ + 1/2]`
  have hPcont : ContinuousOn P_b (Icc (β₀ - 1 / 2) (β₀ + 1 / 2)) := fun β hβ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPd, _, _⟩ := hC β (hgood β hβ.1).1 ν hν
    exact hPd.continuousAt.continuousWithinAt
  obtain ⟨Pm, hPm⟩ := isCompact_Icc.exists_bound_of_continuousOn hPcont
  have hPm0 : 0 ≤ Pm := (norm_nonneg _).trans (hPm β₀ ⟨by linarith, by linarith⟩)
  have hPpos : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), 4 * (1 + |innerC0|) * a₀ ≤ P_b β := by
    intro β hβ
    have hg := hgood β hβ.1
    obtain ⟨hy, hy0⟩ := hZ β hg.2.2.2.1 ν hν
    have Fβ := hA β hg.2.2.2.2.1 ν hν _ hy hy0
    have hPβ : β ≤ P_b β := by
      dsimp only [P_b]
      have h1 := (abs_le.mp Fβ.hPβ).1
      have h2 : β * 50000 ≤ β * (mZero K K' β ν).2.2.2.1 :=
        mul_le_mul_of_nonneg_left Fβ.ha Fβ.hβ.le
      linarith [Fβ.hβ]
    have ha0_le : a₀ ≤ 3 * log β₀ := by
      have h1 := hF0_asm.a_le_half_Z
      unfold cutZ at h1; linarith
    have hβ_big := hβS β₀ (hgood β₀ (by linarith)).2.2.2.2.2
    have h1 : 4 * (1 + |innerC0|) * a₀ ≤ 12 * (1 + |innerC0|) * log β₀ := by
      have := mul_le_mul_of_nonneg_left ha0_le (by positivity : (0 : ℝ) ≤ 4 * (1 + |innerC0|))
      linarith
    have h2 : 12 * (1 + |innerC0|) * log β₀ ≤ β₀ - 1 / 2 := by
      have hlog0 : 0 ≤ log β₀ := by linarith [hF0_asm.hlog]
      nlinarith [abs_nonneg innerC0]
    linarith [hβ.1]
  have hPder : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2),
      ∃ D, HasDerivAt P_b D β ∧ |D| ≤ 3 * Pm / (β₀ - 1 / 2) := by
    intro β hβ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPd, hPb, hP0⟩ := hC β (hgood β hβ.1).1 ν hν
    refine ⟨_, hPd, ?_⟩
    have hβpos : 0 < β := by linarith [hβ.1]
    have hPle : P_b β ≤ Pm := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hPm β hβ)
    rw [abs_mul, abs_of_pos hβpos] at hPb
    rw [le_div_iff₀ hlow]
    calc |_| * (β₀ - 1 / 2) ≤ |_| * β :=
          mul_le_mul_of_nonneg_left hβ.1 (abs_nonneg _)
      _ = β * |_| := mul_comm _ _
      _ ≤ 3 * P_b β := hPb
      _ ≤ 3 * Pm := by linarith
  -- Apply `pinRaw_deriv_abstract`
  let Pcl : ℝ → ℝ := fun β => max (P_b (max (β₀ - 1 / 2) (min β (β₀ + 1 / 2)))) 1
  let hPcl : ∀ β, 0 < Pcl β := fun β => lt_of_lt_of_le one_pos (le_max_right _ _)
  let ℓ_raw : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ :=
    fun β => R10.pinRawCLM a₀ ω (Pcl β) (hPcl β) hω hωs
  let ℓ : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ :=
    fun β => (((j β)⁻¹ : ℝ) : ℂ) • ℓ_raw β
  have hMain := pinRaw_deriv_abstract ha₀_ge1 hω hω' hωd hωs hPcont hPpos hPder (by positivity)
  -- At every `β ∈ ball β₀ (1/4)`: `j β ≠ 0`, `j` is differentiable, hence `ℓ` is differentiable
  have hj_ball : ∀ β ∈ ball β₀ (1 / 4),
      1 / 2 ≤ j β ∧ j β ≤ 3 / 2 ∧
      ∃ j'β, HasDerivAt j j'β β ∧ |β * j'β| ≤ 100 * Kω := by
    intro β hβ
    rw [mem_ball, Real.dist_eq] at hβ
    have hg := hgood β (by linarith [(abs_lt.mp hβ).1])
    obtain ⟨-, -, -, -, hjeps, -, -, -, -⟩ := hhc β hg.2.2.1 ν hν
    obtain ⟨j'β, hj'd, hj'b⟩ := hj β hg.2.1 ν hν
    have hj_abs := abs_le.mp hjeps
    have hj_eq : j β = pinRaw ω (Pstar (mZero K K' β ν).2.2.2.1)
        (fun x => -(x * asmW' K K' β ν (mZero K K' β ν) x) - 2) := rfl
    rw [hj_eq]
    refine ⟨by linarith, by linarith, j'β, hj'd, ?_⟩
    simpa only [Kω, d₀, mul_assoc] using hj'b
  -- Extract data at `β₀`
  have hβ₀_mem : β₀ ∈ ball β₀ (1 / 4) := mem_ball_self (by norm_num)
  obtain ⟨hPcl0, ℓ_raw', hℓ_raw'd, hℓ_raw'ex, hℓ_raw'loc, hℓ_raw'norm⟩ := hMain β₀ hβ₀_mem
  obtain ⟨hj0_lo, hj0_hi, j', hj'd, hj'b⟩ := hj_ball β₀ hβ₀_mem
  have hj0_ne : j β₀ ≠ 0 := by linarith
  have hjinv_d : HasDerivAt (fun β => (((j β)⁻¹ : ℝ) : ℂ))
      (((-(j' / j β₀ ^ 2) : ℝ) : ℂ)) β₀ := by
    have h1 := (hj'd.inv hj0_ne).ofReal_comp
    convert h1 using 1
    rw [neg_div]
  set ℓ' := (((j β₀)⁻¹ : ℝ) : ℂ) • ℓ_raw' + (((-(j' / j β₀ ^ 2) : ℝ) : ℂ)) • ℓ_raw β₀ with hℓ'_def
  have hℓ'd : HasDerivAt ℓ ℓ' β₀ := hjinv_d.smul hℓ_raw'd
  -- `|β₀ * deriv P_b β₀ / P_b β₀| ≤ 3` and `exp(a₀ / 2) ≤ P_b β₀`
  have hPb_rat : |β₀ * deriv P_b β₀ / P_b β₀| ≤ 3 := by
    obtain ⟨_, _, _, P'₀, _, _, _, _, _, _, _, _, hPd, hPb, hP0⟩ :=
      hC β₀ (hgood β₀ (by linarith)).1 ν hν
    have hdeq : deriv P_b β₀ = P'₀ := hPd.deriv
    dsimp only [P_b]
    rw [hdeq, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
    exact hPb
  have hPexp0 : exp (a₀ / 2) ≤ P_b β₀ := by
    have h1 := (Pstar_bounds ha₀_ge1).1
    have hsa : 1 ≤ Real.sqrt a₀ := by rw [Real.one_le_sqrt]; exact ha₀_ge1
    have := mul_le_mul_of_nonneg_right hsa (exp_pos (a₀ / 2)).le
    linarith
  obtain ⟨hnorm_raw, hnorm_raw'⟩ := hℓ_raw'norm hPexp0
  refine ⟨ha₀, ℓ_raw, ℓ, ℓ_raw', ℓ', j', ?_, hℓ_raw'd, hℓ'd, hj'd, hj0_lo, hj0_hi, ?_, ?_, ?_, ?_, ?_⟩
  · -- Agreement and differentiability on `ball β₀ (1/4)`
    intro β hβ
    obtain ⟨hPeq, ℓ'β, hℓ'βd, -, -, -⟩ := hMain β hβ
    obtain ⟨hjβ_lo, -, j'β, hj'βd, -⟩ := hj_ball β hβ
    have hPβpos : 0 < P_b β := by rw [← hPeq]; exact hPcl β
    refine ⟨hPβpos, ?_, ?_, hℓ'βd.differentiableAt, ?_⟩
    · exact pinRawCLM_congr_P hPeq (hPcl β) hPβpos hω hωs
    · show (((j β)⁻¹ : ℝ) : ℂ) • ℓ_raw β =
        (((j β)⁻¹ : ℝ) : ℂ) • R10.pinRawCLM a₀ ω (P_b β) hPβpos hω hωs
      congr 1
      exact pinRawCLM_congr_P hPeq (hPcl β) hPβpos hω hωs
    · have hjβ_ne : j β ≠ 0 := by linarith
      exact ((hj'βd.inv hjβ_ne).ofReal_comp.smul hℓ'βd).differentiableAt
  · -- `|β₀ * j'| ≤ C`
    refine hj'b.trans ?_
    rw [hC_def]
    have : 0 ≤ 1 + 6 * Kω' + 6 * Kω * (1 + 200 * Kω) +
        3 * Nω + 9 * Nω' + 600 * Kω * Nω + 200 * Kω * (1 + 2 * Nω) := by positivity
    linarith
  · -- Exact equation `(pinparamv4:exact)`
    intro U hU2
    have h1 := hℓ_raw'ex U hU2
    simp only [smul_apply, Complex.real_smul]
    rw [h1, ← mul_assoc]
    congr 1
    push_cast; ring
  · -- Exact equation `(pinparamv4:normalized)`
    refine ContinuousLinearMap.ext fun U => ?_
    simp only [hℓ'_def, ℓ, smul_apply, add_apply, sub_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_pow]
    have hjd : R10.pinNormDenom ω (P_b β₀) (asmW' K K' β₀ ν (mZero K K' β₀ ν)) = j β₀ := rfl
    rw [hjd]
    have hjc : (j β₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj0_ne
    field_simp [hjc]
    ring
  · -- Local support estimate `(pinparamv4:localrow)`
    intro U S hU2 hS
    have hP0 : 0 < P_b β₀ := by rw [← hPcl0]; exact hPcl β₀
    have hS0 : 0 ≤ S := by
      have h0 : |innerC0 + P_b β₀ * (1 - innerC0 / P_b β₀ - 1)| ≤ 1 := by
        have e : innerC0 + P_b β₀ * (1 - innerC0 / P_b β₀ - 1) = 0 := by field_simp; ring
        rw [e, abs_zero]; norm_num
      exact (norm_nonneg _).trans (hS _ h0)
    have hpos : ∀ x, |innerC0 + P_b β₀ * (x - 1)| ≤ 1 → 0 < x := by
      intro x hx
      have h1 : |P_b β₀ * (x - 1)| ≤ 1 + |innerC0| := by
        have e : P_b β₀ * (x - 1) = (innerC0 + P_b β₀ * (x - 1)) - innerC0 := by ring
        rw [e]; exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_of_pos hP0] at h1
      have hPa := hPpos β₀ ⟨by linarith, by linarith⟩
      have h1x : 1 - x ≤ |x - 1| := by linarith [neg_abs_le (x - 1)]
      have h2 : P_b β₀ * (1 - x) ≤ P_b β₀ * (1 / 4) := by
        have : P_b β₀ * (1 - x) ≤ P_b β₀ * |x - 1| := mul_le_mul_of_nonneg_left h1x hP0.le
        nlinarith [abs_nonneg innerC0]
      linarith [le_of_mul_le_mul_left h2 hP0]
    have hraw_U : ‖ℓ_raw β₀ U‖ ≤ Kω * S / P_b β₀ := by
      have heq : ℓ_raw β₀ U = R10.pinRawX ha₀ ω (P_b β₀) U := by
        have hcl : ℓ_raw β₀ = R10.pinRawCLM a₀ ω (P_b β₀) hP0 hω hωs :=
          pinRawCLM_congr_P hPcl0 (hPcl β₀) hP0 hω hωs
        rw [hcl]
        exact (R10.pinRawX_eq_pinRawCLM (ha := ha₀) hP0 hω hωs hU2).symm
      rw [heq]
      have hb := R10.pinRawC_bound (ω := ω) (V := ouRep ha₀ U.2) (P := P_b β₀) (S := S)
        hP0 hω hωs hpos hS
      refine hb.trans (le_of_eq ?_)
      simp only [Kω, d₀]; ring
    have hℓ_U : ‖ℓ β₀ U‖ ≤ 2 * Kω * S / P_b β₀ := by
      simp only [ℓ, smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : 0 < j β₀)]
      have hinv : (j β₀)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc (j β₀)⁻¹ * ‖ℓ_raw β₀ U‖ ≤ 2 * (Kω * S / P_b β₀) :=
            mul_le_mul hinv hraw_U (norm_nonneg _) (by norm_num)
        _ = 2 * Kω * S / P_b β₀ := by ring
    have hraw'_U : ‖((β₀ : ℝ) • ℓ_raw') U‖ ≤ 3 * Kω' * S / P_b β₀ := by
      have h1 := hℓ_raw'loc U S hU2 hS
      simp only [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hβ₀_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hβ₀_pos.le
      have e1 : β₀ * ((|d₀|⁻¹ * |deriv P_b β₀ / P_b β₀| * (1 + |innerC0|) *
          (∫ η, |ω' η|)) * S / P_b β₀) =
          |β₀ * deriv P_b β₀ / P_b β₀| * Kω' * S / P_b β₀ := by
        simp only [Kω']
        rw [abs_div, abs_div, abs_mul, abs_of_pos hβ₀_pos, abs_of_pos hP0]; ring
      rw [e1] at h2
      refine h2.trans ?_
      have h3 : |β₀ * deriv P_b β₀ / P_b β₀| * Kω' * S ≤ 3 * Kω' * S := by gcongr
      exact div_le_div_of_nonneg_right h3 hP0.le
    have hℓ'_U : ‖((β₀ : ℝ) • ℓ') U‖ ≤ (6 * Kω' + 400 * Kω * Kω) * S / P_b β₀ := by
      have hnorm_eq : ((β₀ : ℝ) • ℓ') U =
          (((j β₀)⁻¹ : ℝ) : ℂ) * ((β₀ : ℝ) • ℓ_raw') U -
            (((j β₀)⁻¹ * (β₀ * j') : ℝ) : ℂ) * ℓ β₀ U := by
        simp only [hℓ'_def, ℓ, smul_apply, add_apply, smul_eq_mul, Complex.real_smul,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_div,
          Complex.ofReal_pow]
        have hjc : (j β₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj0_ne
        field_simp [hjc]; ring
      rw [hnorm_eq]
      have hinv : (j β₀)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have ht1 : ‖(((j β₀)⁻¹ : ℝ) : ℂ) * ((β₀ : ℝ) • ℓ_raw') U‖ ≤ 6 * Kω' * S / P_b β₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith : 0 < j β₀)]
        calc (j β₀)⁻¹ * ‖((β₀ : ℝ) • ℓ_raw') U‖ ≤ 2 * (3 * Kω' * S / P_b β₀) :=
              mul_le_mul hinv hraw'_U (norm_nonneg _) (by norm_num)
          _ = 6 * Kω' * S / P_b β₀ := by ring
      have ht2 : ‖(((j β₀)⁻¹ * (β₀ * j') : ℝ) : ℂ) * ℓ β₀ U‖ ≤ 400 * Kω * Kω * S / P_b β₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos (by linarith : 0 < j β₀)]
        have hcoef : (j β₀)⁻¹ * |β₀ * j'| ≤ 200 * Kω := by
          calc (j β₀)⁻¹ * |β₀ * j'| ≤ 2 * (100 * Kω) :=
                mul_le_mul hinv hj'b (abs_nonneg _) (by norm_num)
            _ = 200 * Kω := by ring
        calc (j β₀)⁻¹ * |β₀ * j'| * ‖ℓ β₀ U‖ ≤ (200 * Kω) * (2 * Kω * S / P_b β₀) :=
              mul_le_mul hcoef hℓ_U (norm_nonneg _) (by positivity)
          _ = 400 * Kω * Kω * S / P_b β₀ := by ring
      calc ‖(((j β₀)⁻¹ : ℝ) : ℂ) * ((β₀ : ℝ) • ℓ_raw') U -
              (((j β₀)⁻¹ * (β₀ * j') : ℝ) : ℂ) * ℓ β₀ U‖
          ≤ ‖(((j β₀)⁻¹ : ℝ) : ℂ) * ((β₀ : ℝ) • ℓ_raw') U‖ +
              ‖(((j β₀)⁻¹ * (β₀ * j') : ℝ) : ℂ) * ℓ β₀ U‖ := norm_sub_le _ _
        _ ≤ 6 * Kω' * S / P_b β₀ + 400 * Kω * Kω * S / P_b β₀ := add_le_add ht1 ht2
        _ = (6 * Kω' + 400 * Kω * Kω) * S / P_b β₀ := by ring
    have hsum : ‖ℓ β₀ U‖ + ‖((β₀ : ℝ) • ℓ') U‖ ≤ (2 * Kω + 6 * Kω' + 400 * Kω * Kω) * S / P_b β₀ := by
      have e : 2 * Kω * S / P_b β₀ + (6 * Kω' + 400 * Kω * Kω) * S / P_b β₀ =
          (2 * Kω + 6 * Kω' + 400 * Kω * Kω) * S / P_b β₀ := by ring
      linarith
    refine hsum.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS0) hP0.le)
    rw [hC_def]
    have : 0 ≤ 1 + 98 * Kω + 4 * Kω + 800 * Kω * Kω + 3 * Nω + 9 * Nω' + 600 * Kω * Nω +
        200 * Kω * (1 + 2 * Nω) := by positivity
    linarith
  · -- Dual norm bound `‖ℓ_raw β₀‖ + ‖β₀ • ℓ_raw'‖ + ‖ℓ β₀‖ + ‖β₀ • ℓ'‖ ≤ C`
    have hinv : (j β₀)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hn_raw : ‖ℓ_raw β₀‖ ≤ Nω := hnorm_raw
    have hn_raw' : ‖(β₀ : ℝ) • ℓ_raw'‖ ≤ 3 * Nω' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ₀_pos]
      have h1 := mul_le_mul_of_nonneg_left hnorm_raw' hβ₀_pos.le
      have e : β₀ * (|d₀|⁻¹ * |deriv P_b β₀ / P_b β₀| * (1 + |innerC0|) *
          Real.sqrt (exp 2 * ∫ η, ω' η ^ 2)) =
          |β₀ * deriv P_b β₀ / P_b β₀| * Nω' := by
        simp only [Nω', mul_div_assoc, abs_div, abs_mul, abs_of_pos hβ₀_pos]; ring
      rw [e] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hPb_rat hNω'0)
    have hn_ℓ : ‖ℓ β₀‖ ≤ 2 * Nω := by
      simp only [ℓ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (by linarith : 0 < j β₀)]
      exact mul_le_mul hinv hn_raw (norm_nonneg _) (by norm_num)
    have hn_ℓ' : ‖(β₀ : ℝ) • ℓ'‖ ≤ 6 * Nω' + 400 * Kω * Nω := by
      have heq : (β₀ : ℝ) • ℓ' =
          (((j β₀)⁻¹ : ℝ) : ℂ) • ((β₀ : ℝ) • ℓ_raw') -
            (((j β₀)⁻¹ * (β₀ * j') : ℝ) : ℂ) • ℓ β₀ := by
        refine ContinuousLinearMap.ext fun U => ?_
        simp only [hℓ'_def, ℓ, smul_apply, add_apply, sub_apply, smul_eq_mul, Complex.real_smul,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_div,
          Complex.ofReal_pow]
        have hjc : (j β₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj0_ne
        field_simp [hjc]; ring
      rw [heq]
      have ht1 : ‖(((j β₀)⁻¹ : ℝ) : ℂ) • ((β₀ : ℝ) • ℓ_raw')‖ ≤ 6 * Nω' := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith : 0 < j β₀)]
        calc (j β₀)⁻¹ * ‖(β₀ : ℝ) • ℓ_raw'‖ ≤ 2 * (3 * Nω') :=
              mul_le_mul hinv hn_raw' (norm_nonneg _) (by norm_num)
          _ = 6 * Nω' := by ring
      have ht2 : ‖(((j β₀)⁻¹ * (β₀ * j') : ℝ) : ℂ) • ℓ β₀‖ ≤ 400 * Kω * Nω := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos (by linarith : 0 < j β₀)]
        have hcoef : (j β₀)⁻¹ * |β₀ * j'| ≤ 200 * Kω := by
          calc (j β₀)⁻¹ * |β₀ * j'| ≤ 2 * (100 * Kω) :=
                mul_le_mul hinv hj'b (abs_nonneg _) (by norm_num)
            _ = 200 * Kω := by ring
        calc (j β₀)⁻¹ * |β₀ * j'| * ‖ℓ β₀‖ ≤ (200 * Kω) * (2 * Nω) :=
              mul_le_mul hcoef hn_ℓ (norm_nonneg _) (by positivity)
          _ = 400 * Kω * Nω := by ring
      exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
    rw [hC_def]
    have : 0 ≤ 1 + 100 * Kω + 6 * Kω' + 6 * Kω * (1 + 200 * Kω) + 200 * Kω * Nω +
        200 * Kω * (1 + 2 * Nω) := by positivity
    linarith

/-- **`C¹` upgrade for Lemma `pinparamv4:row`**: given continuity of `deriv P_b` and `deriv j`
at `β₀` (from Track P's `C¹` of the parameter branch), the operator-norm derivatives `deriv ℓ_raw`
and `deriv ℓ` are continuous at `β₀` in the dual space `(𝓗₀ × 𝓗₀) →L[ℂ] ℂ`. -/
theorem pinparamv4_row_C1_of_deriv_cont (hF : ColdFamily K K') {ω ω' : ℝ → ℝ}
    (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a₀ := (mZero K K' β₀ ν).2.2.2.1
      let P_b : ℝ → ℝ := fun β => Pstar (mZero K K' β ν).2.2.2.1
      let j : ℝ → ℝ := fun β =>
        R10.pinNormDenom ω (P_b β) (asmW' K K' β ν (mZero K K' β ν))
      ContinuousAt (deriv P_b) β₀ →
      ContinuousAt (deriv j) β₀ →
      ∃ ℓ_raw ℓ : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ,
        (∀ β ∈ ball β₀ (1 / 4), ∃ hP : 0 < P_b β,
          ℓ_raw β = R10.pinRawCLM a₀ ω (P_b β) hP hω hωs ∧
          ℓ β = R10.pinCLM a₀ ω (P_b β) (asmW' K K' β ν (mZero K K' β ν)) hP hω hωs ∧
          DifferentiableAt ℝ ℓ_raw β ∧ DifferentiableAt ℝ ℓ β) ∧
        ContinuousAt (deriv ℓ_raw) β₀ ∧
        ContinuousAt (deriv ℓ) β₀ := by
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨βj, hj⟩ := pinNormDenom_hasDerivAt_family hF hω hωs
  obtain ⟨_, _, hHC⟩ := highv4_coefficients_family hF hω hωs hd₀ (M := 1) one_pos
  obtain ⟨βhc, hhc⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  have hlog_small : ∃ βS : ℝ, ∀ β ≥ βS, 48 * (1 + |innerC0|) * log β + 10 ≤ β := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : ∀ᶠ β in atTop, log β / β < 1 / (96 * (1 + |innerC0|)) := by
      have hpos : (0 : ℝ) < 1 / (96 * (1 + |innerC0|)) := by positivity
      simpa using (tendsto_order.1 ht).2 _ hpos
    obtain ⟨βS, hβS⟩ := eventually_atTop.mp (h1.and (eventually_ge_atTop (20 : ℝ)))
    refine ⟨βS, fun β hβ => ?_⟩
    obtain ⟨hl, h20⟩ := hβS β hβ
    have hβ0 : 0 < β := by linarith
    have h2 : 48 * (1 + |innerC0|) * log β ≤ β / 2 := by
      have := (div_lt_iff₀ hβ0).mp hl
      have e : 48 * (1 + |innerC0|) * (1 / (96 * (1 + |innerC0|)) * β) = β / 2 := by
        have hne : 1 + |innerC0| ≠ 0 := by positivity
        field_simp [hne]; ring
      have h3 := mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ 48 * (1 + |innerC0|))
      linarith
    linarith
  obtain ⟨βS, hβS⟩ := hlog_small
  refine ⟨max (max (max βC βj) (max βhc βZ)) (max βA βS) + 1,
    fun β₀ hβ₀ ν hν hP'cont hj'cont => ?_⟩
  have hgood : ∀ β, β₀ - 1 / 2 ≤ β →
      βC ≤ β ∧ βj ≤ β ∧ βhc ≤ β ∧ βZ ≤ β ∧ βA ≤ β ∧ βS ≤ β := by
    intro β hβ
    have hL : max (max (max βC βj) (max βhc βZ)) (max βA βS) ≤ β := by linarith
    have hm1 := le_trans (le_max_left _ _) hL
    have hm2 := le_trans (le_max_right _ _) hL
    exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1,
      le_trans (le_max_left _ _) hm2, le_trans (le_max_right _ _) hm2⟩
  set a₀ := (mZero K K' β₀ ν).2.2.2.1 with ha₀_def
  set P_b : ℝ → ℝ := fun β => Pstar (mZero K K' β ν).2.2.2.1 with hPb_def
  set j : ℝ → ℝ := fun β => R10.pinNormDenom ω (P_b β) (asmW' K K' β ν (mZero K K' β ν)) with hj_def
  have hF0_asm : AsmFacts K K' β₀ ν (mZero K K' β₀ ν) := by
    have hg := hgood β₀ (by linarith)
    obtain ⟨hy, hy0⟩ := hZ β₀ hg.2.2.2.1 ν hν
    exact hA β₀ hg.2.2.2.2.1 ν hν _ hy hy0
  have ha₀_ge1 : 1 ≤ a₀ := by linarith [hF0_asm.ha]
  have hlow : 0 < β₀ - 1 / 2 := by
    have hg := hgood (β₀ - 1 / 2) le_rfl
    obtain ⟨hy, hy0⟩ := hZ (β₀ - 1 / 2) hg.2.2.2.1 ν hν
    exact (hA (β₀ - 1 / 2) hg.2.2.2.2.1 ν hν _ hy hy0).hβ
  have hPcont : ContinuousOn P_b (Icc (β₀ - 1 / 2) (β₀ + 1 / 2)) := fun β hβ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPd, _, _⟩ := hC β (hgood β hβ.1).1 ν hν
    exact hPd.continuousAt.continuousWithinAt
  obtain ⟨Pm, hPm⟩ := isCompact_Icc.exists_bound_of_continuousOn hPcont
  have hPm0 : 0 ≤ Pm := (norm_nonneg _).trans (hPm β₀ ⟨by linarith, by linarith⟩)
  have hPpos : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2), 4 * (1 + |innerC0|) * a₀ ≤ P_b β := by
    intro β hβ
    have hg := hgood β hβ.1
    obtain ⟨hy, hy0⟩ := hZ β hg.2.2.2.1 ν hν
    have Fβ := hA β hg.2.2.2.2.1 ν hν _ hy hy0
    have hPβ : β ≤ P_b β := by
      dsimp only [P_b]
      have h1 := (abs_le.mp Fβ.hPβ).1
      have h2 : β * 50000 ≤ β * (mZero K K' β ν).2.2.2.1 :=
        mul_le_mul_of_nonneg_left Fβ.ha Fβ.hβ.le
      linarith [Fβ.hβ]
    have ha0_le : a₀ ≤ 3 * log β₀ := by
      have h1 := hF0_asm.a_le_half_Z; unfold cutZ at h1; linarith
    have hβ_big := hβS β₀ (hgood β₀ (by linarith)).2.2.2.2.2
    have h1 : 4 * (1 + |innerC0|) * a₀ ≤ 12 * (1 + |innerC0|) * log β₀ := by
      have := mul_le_mul_of_nonneg_left ha0_le (by positivity : (0 : ℝ) ≤ 4 * (1 + |innerC0|))
      linarith
    have h2 : 12 * (1 + |innerC0|) * log β₀ ≤ β₀ - 1 / 2 := by
      have hlog0 : 0 ≤ log β₀ := by linarith [hF0_asm.hlog]
      nlinarith [abs_nonneg innerC0]
    linarith [hβ.1]
  have hPder : ∀ β ∈ Icc (β₀ - 1 / 2) (β₀ + 1 / 2),
      ∃ D, HasDerivAt P_b D β ∧ |D| ≤ 3 * Pm / (β₀ - 1 / 2) := by
    intro β hβ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPd, hPb, hP0⟩ := hC β (hgood β hβ.1).1 ν hν
    refine ⟨_, hPd, ?_⟩
    have hβpos : 0 < β := by linarith [hβ.1]
    have hPle : P_b β ≤ Pm := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hPm β hβ)
    rw [abs_mul, abs_of_pos hβpos] at hPb
    rw [le_div_iff₀ hlow]
    calc |_| * (β₀ - 1 / 2) ≤ |_| * β := mul_le_mul_of_nonneg_left hβ.1 (abs_nonneg _)
      _ = β * |_| := mul_comm _ _
      _ ≤ 3 * P_b β := hPb
      _ ≤ 3 * Pm := by linarith
  let Pcl : ℝ → ℝ := fun β => max (P_b (max (β₀ - 1 / 2) (min β (β₀ + 1 / 2)))) 1
  let hPcl : ∀ β, 0 < Pcl β := fun β => lt_of_lt_of_le one_pos (le_max_right _ _)
  let ℓ_raw : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ :=
    fun β => R10.pinRawCLM a₀ ω (Pcl β) (hPcl β) hω hωs
  let ℓ : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ :=
    fun β => (((j β)⁻¹ : ℝ) : ℂ) • ℓ_raw β
  have hMain := pinRaw_deriv_abstract ha₀_ge1 hω hω' hωd hωs hPcont hPpos hPder (by positivity)
  have hraw'_cont : ContinuousAt (deriv ℓ_raw) β₀ :=
    pinRaw_deriv_continuousAt_abstract ha₀_ge1 hω hω' hωd hωs hPpos hPder (by positivity) hP'cont
  have hj_ball : ∀ β ∈ ball β₀ (1 / 4), 1 / 2 ≤ j β ∧ ∃ j'β, HasDerivAt j j'β β := by
    intro β hβ
    rw [mem_ball, Real.dist_eq] at hβ
    have hg := hgood β (by linarith [(abs_lt.mp hβ).1])
    obtain ⟨-, -, -, -, hjeps, -, -, -, -⟩ := hhc β hg.2.2.1 ν hν
    obtain ⟨j'β, hj'd, -⟩ := hj β hg.2.1 ν hν
    have hj_eq : j β = pinRaw ω (Pstar (mZero K K' β ν).2.2.2.1)
        (fun x => -(x * asmW' K K' β ν (mZero K K' β ν) x) - 2) := rfl
    rw [hj_eq]
    exact ⟨by linarith [(abs_le.mp hjeps).1], j'β, hj'd⟩
  refine ⟨ℓ_raw, ℓ, ?_, hraw'_cont, ?_⟩
  · intro β hβ
    obtain ⟨hPeq, ℓ'β, hℓ'βd, -, -, -⟩ := hMain β hβ
    obtain ⟨hjβ_lo, j'β, hj'βd⟩ := hj_ball β hβ
    have hPβpos : 0 < P_b β := by rw [← hPeq]; exact hPcl β
    refine ⟨hPβpos, ?_, ?_, hℓ'βd.differentiableAt, ?_⟩
    · exact pinRawCLM_congr_P hPeq (hPcl β) hPβpos hω hωs
    · show (((j β)⁻¹ : ℝ) : ℂ) • ℓ_raw β =
        (((j β)⁻¹ : ℝ) : ℂ) • R10.pinRawCLM a₀ ω (P_b β) hPβpos hω hωs
      congr 1
      exact pinRawCLM_congr_P hPeq (hPcl β) hPβpos hω hωs
    · exact ((hj'βd.inv (by linarith)).ofReal_comp.smul hℓ'βd).differentiableAt
  · -- Continuity of `deriv ℓ` at `β₀` from `deriv ℓ = j⁻¹ • deriv ℓ_raw - (j' / j²) • ℓ_raw`
    have hev : deriv ℓ =ᶠ[𝓝 β₀] fun β =>
        (((j β)⁻¹ : ℝ) : ℂ) • deriv ℓ_raw β +
          (((-(deriv j β / j β ^ 2) : ℝ) : ℂ)) • ℓ_raw β := by
      filter_upwards [Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4)] with β hβ
      obtain ⟨-, ℓ'β, hℓ'βd, -, -, -⟩ := hMain β hβ
      obtain ⟨hjβ_lo, j'β, hj'βd⟩ := hj_ball β hβ
      have hjβ_ne : j β ≠ 0 := by linarith
      have hjinv : HasDerivAt (fun b => (((j b)⁻¹ : ℝ) : ℂ))
          (((-(deriv j β / j β ^ 2) : ℝ) : ℂ)) β := by
        rw [hj'βd.deriv]
        convert (hj'βd.inv hjβ_ne).ofReal_comp using 1
        rw [neg_div]
      have hℓd : HasDerivAt ℓ
          ((((j β)⁻¹ : ℝ) : ℂ) • ℓ'β + (((-(deriv j β / j β ^ 2) : ℝ) : ℂ)) • ℓ_raw β) β :=
        hjinv.smul hℓ'βd
      have hℓ_der : deriv ℓ β =
          (((j β)⁻¹ : ℝ) : ℂ) • ℓ'β + (((-(deriv j β / j β ^ 2) : ℝ) : ℂ)) • ℓ_raw β :=
        hℓd.deriv
      have hraw_der : deriv ℓ_raw β = ℓ'β := hℓ'βd.deriv
      rw [hℓ_der, hraw_der]
    obtain ⟨hj0_lo, j'₀, hj'₀d⟩ := hj_ball β₀ (mem_ball_self (by norm_num))
    obtain ⟨-, ℓ'₀, hℓ'₀d, -, -, -⟩ := hMain β₀ (mem_ball_self (by norm_num))
    have hj_cont : ContinuousAt j β₀ := hj'₀d.continuousAt
    have hraw_cont : ContinuousAt ℓ_raw β₀ := hℓ'₀d.continuousAt
    have hj0_ne : j β₀ ≠ 0 := by linarith
    have hc1 : ContinuousAt (fun β => (((j β)⁻¹ : ℝ) : ℂ)) β₀ :=
      Complex.continuous_ofReal.continuousAt.comp (hj_cont.inv₀ hj0_ne)
    have hc2 : ContinuousAt (fun β => (((-(deriv j β / j β ^ 2) : ℝ) : ℂ))) β₀ :=
      Complex.continuous_ofReal.continuousAt.comp
        ((hj'cont.div (hj_cont.pow 2) (pow_ne_zero 2 hj0_ne)).neg)
    exact ((hc1.smul hraw'_cont).add (hc2.smul hraw_cont)).congr hev.symm

end PinParamRow

end ThermoBlowup.Wave2
