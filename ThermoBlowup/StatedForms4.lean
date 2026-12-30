import ThermoBlowup.AmpOverlap
import ThermoBlowup.AmpGfuel
import ThermoBlowup.AmpOverlapI0
import ThermoBlowup.AmpGamma
import ThermoBlowup.AmpPositive
import ThermoBlowup.ActualB2

/-!
# Lemma `ampoverlapv4:lemma` in one statement

The four assertions `(ampoverlapv4:Gfuel)`, `(ampoverlapv4:column)`, `(ampoverlapv4:overlap)`, `(ampoverlapv4:gamma)` are proved
for the constructed family in `AmpGfuel.lean`, `AmpColumn.lean`, `AmpOverlapI0.lean`, `AmpOverlap.lean` and `AmpGamma.lean`. Here
they are put together, with the errors made smaller than `ε(a + 1)^{−n}` for every fixed `n` (`ampoverlapv4_lemma_family`).
-/

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup.Stated

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 6400000 in
/-- **Lemma `ampoverlapv4:lemma` for the constructed family, as stated.** Fix `ν ∈ [1/2, 1)`. With `f₀ = βν`, `U₀ = f/f₀`,
`c = βa′/(2a)`, `G_u = β∂_βf − cxf′`, `γ = β(μa′/a − μ′)`, `H₀ = (m_ν/m)U₀`, `I₀ = ∫₀^∞m_νU₀²` and the amplitude column `φ_amp`
(`φ_{amp,u}(0) = 1`) of the actual amplitude eigenvalue (the only eigenvalue in `|z| < 2aN₀/ℰ_a`):
`‖G_u/f₀ − U₀‖_X ≤ N(a)P^{−1/2}`, `‖φ_{amp,u} − U₀‖_X ≤ N(a)(P^{−1/2} + μP)`, and `I₀ = √(πν/(2a))(1 + o(1))`,
`⟨H₀, φ_{amp,u}⟩ = I₀(1 + o(1))`, `γ/μ → ν^{−1}`. The errors in the first three formulas stay negligible after multiplication by
every polynomial in `a`: for every `ε > 0` and `n` there is `β₀` such that for `β ≥ β₀` these errors, multiplied by `(a + 1)^n`,
are at most `ε`. -/
theorem ampoverlapv4_lemma_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ ε > 0, ∀ n : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamA : ℝ) (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ)
        (wu wv : ouDomain ha)
        (hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν)))
        (h₀ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
        let a := (mZero K K' β ν).2.2.2.1
        let μ := famMu K K' ν β
        let P := Pstar a
        let U₀ : Lp ℂ 2 (ouMeasure a) := ((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha
        let c := β * deriv (famA K K' ν) β / (2 * a)
        let I₀ := ∫ x in Ioi 0, Real.exp (-(a / (2 * ν)) * x ^ 2) * (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2
        let γ := β * (μ * deriv (famA K K' ν) β / a - deriv (famMu K K' ν) β)
        AmpRowData K K' ν N₀ β hν1 hν2 ha Pr lamA φ ψ wu wv ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (z : ℂ), (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith)) w =
            z • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) → ‖z‖ < 2 * a * N₀ / kumG (a / 2) → z = lamA) ∧
        -- `(ampoverlapv4:Gfuel)`
        √(∫ x in Ioi 0, ((β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β -
            c * (x * asmF' K K' β ν (mZero K K' β ν) x)) / (β * ν) - asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 *
          gw a x) ≤ C * (a + 1) ^ k * P ^ (-(1 / 2) : ℝ) ∧
        -- `(ampoverlapv4:column)`
        ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 - U₀‖ ≤ C * (a + 1) ^ k * (P ^ (-(1 / 2) : ℝ) + μ * P) ∧
        -- the errors are negligible
        (a + 1) ^ n * (C * (a + 1) ^ k * (P ^ (-(1 / 2) : ℝ) + μ * P)) ≤ ε ∧
        -- `(ampoverlapv4:overlap)`
        (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => ((gw (a / ν) x / gw a x * (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) : ℝ) : ℂ)) ∧
        0 < I₀ ∧ (a + 1) ^ n * |I₀ / √(π * ν / (2 * a)) - 1| ≤ ε ∧
        (a + 1) ^ n * ‖inner ℂ h₀ (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 - (I₀ : ℂ)‖ ≤ ε * I₀ ∧
        -- `(ampoverlapv4:gamma)`
        |γ / μ - ν⁻¹| ≤ ε := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨C₁, hC₁, β₁, hβ₁, h1⟩ := gfuel_family hF
  obtain ⟨_, _, _, K₃, K₄, -, -, -, hK₃, hK₄, β₂, h2⟩ := amp_column_family hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, _, -, -, -, -, -, β₃, h2'⟩ := amp_overlap_family hF hν1 hν2 hN₀
  obtain ⟨C₂, hC₂, β₆, h3⟩ := overlap_I0_family hF hνI
  have h4 := famGamma_ratio_tendsto hF hνI
  have h5 := famA_velocity_tendsto hF hνI
  obtain ⟨_, -, β₅, hH⟩ := directHyp_family hF
  obtain ⟨M, hM⟩ : ∃ M, M = √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Real.sqrt_nonneg _
  obtain ⟨C, hC⟩ : ∃ C, C = √C₁ + K₃ + K₄ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C, 23, hC0, fun ε hε n => ?_⟩
  have e1 : Tendsto (fun β => C * ((famA K K' ν β + 1) ^ (n + 23) * (famMu K K' ν β * Pstar (famA K K' ν β) +
      1 / √(Pstar (famA K K' ν β))))) atTop (𝓝 0) := by
    have := (amp_Z_tendsto hF hν1 hν2 (n + 23)).const_mul C
    rwa [mul_zero] at this
  have e2 : Tendsto (fun β => (M * C) * ((famA K K' ν β + 1) ^ (n + 24) * (famMu K K' ν β * Pstar (famA K K' ν β) +
      1 / √(Pstar (famA K K' ν β))))) atTop (𝓝 0) := by
    have := (amp_Z_tendsto hF hν1 hν2 (n + 24)).const_mul (M * C)
    rwa [mul_zero] at this
  have e3 : Tendsto (fun β => (1 + 2 * C₂ ^ 2) * ((famA K K' ν β + 1) ^ (n + 17) * (famMu K K' ν β * Pstar (famA K K' ν β) +
      1 / √(Pstar (famA K K' ν β))))) atTop (𝓝 0) := by
    have := (amp_Z_tendsto hF hν1 hν2 (n + 17)).const_mul (1 + 2 * C₂ ^ 2)
    rwa [mul_zero] at this
  have E1 := (tendsto_order.1 e1).2 ε hε
  have E2 := (tendsto_order.1 e2).2 (ε / 2) (by positivity)
  have E3 := (tendsto_order.1 e3).2 (min ε (1 / 2)) (lt_min hε (by norm_num))
  have E4 := (Metric.tendsto_nhds.mp h4) ε hε
  have E5 := (Metric.tendsto_nhds.mp h5) 1 one_pos
  obtain ⟨β₄, hev⟩ := eventually_atTop.mp (E1.and (E2.and (E3.and (E4.and E5))))
  refine ⟨max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := hβ
  obtain ⟨k1, k2, k3, k4, k5⟩ := hev β b4
  obtain ⟨ha, Pr, lamA, φ, ψ, wu, wv, hD, huniq, -, ha400, -, -, hS, -, -, -, hcol⟩ := h2 β b2
  obtain ⟨ha', -, -, -, -, -, -, -, -, -, -, -, -, hS', -, h₀, -, -, hh1, hh2, -, hh3, -⟩ := h2' β b3
  refine ⟨ha, Pr, lamA, φ, ψ, wu, wv, hS, h₀, ?_⟩
  intro a μ P U₀ c I₀ γ
  have ha0 : 0 < a := ha
  have ha4 : 400 ≤ a := ha400
  have hP0 : 0 < P := Pstar_pos ha0
  have hβ0 : 0 < β := lt_of_lt_of_le hβ₁ b1
  have hPhalf : P ^ (-(1 / 2) : ℝ) = 1 / √P := by rw [Real.rpow_neg hP0.le, ← Real.sqrt_eq_rpow, one_div]
  have hZ0 : 0 ≤ P ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hP0.le _
  have hμ0 : 0 ≤ μ * P := by
    have h7 : 0 ≤ famMu K K' ν β := by
      obtain ⟨Pd, hHd⟩ := hH β b5 ν hν1 hν2
      have hPd := P_large hHd.ha hHd.hPa.1
      have h8 := Real.rpow_pos_of_pos (show (0 : ℝ) < Pd by linarith) (-(1 / ν))
      have h9 := hHd.hμ.1
      have h10 : 0 < Pd ^ (-(1 / ν)) / 10 ^ 5 := by positivity
      linarith
    exact mul_nonneg h7 hP0.le
  have hA1 : 1 ≤ a + 1 := by linarith
  have hZ : 0 ≤ P ^ (-(1 / 2) : ℝ) + μ * P := add_nonneg hZ0 hμ0
  have hKC : K₃ ≤ C ∧ K₄ ≤ C ∧ √C₁ ≤ C := by
    rw [hC]; have := Real.sqrt_nonneg C₁; exact ⟨by linarith, by linarith, by linarith⟩
  -- the column estimate
  have hcol' : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 - U₀‖ ≤
      C * (a + 1) ^ 23 * (P ^ (-(1 / 2) : ℝ) + μ * P) := by
    refine hcol.trans ?_
    have h7 : K₄ * (a + 1) ^ 12 / √P ≤ C * (a + 1) ^ 23 * P ^ (-(1 / 2) : ℝ) := by
      rw [hPhalf, ← mul_one_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul hKC.2.1 (pow_le_pow_right₀ hA1 (by norm_num)) (by positivity) hC0
    have h8 : K₃ * (a + 1) ^ 23 * (μ * P) ≤ C * (a + 1) ^ 23 * (μ * P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC.1 (by positivity)) hμ0
    calc K₃ * (a + 1) ^ 23 * (μ * P) + K₄ * (a + 1) ^ 12 / √P
        ≤ C * (a + 1) ^ 23 * (μ * P) + C * (a + 1) ^ 23 * P ^ (-(1 / 2) : ℝ) := add_le_add h8 h7
      _ = _ := by ring
  have hneg : (a + 1) ^ n * (C * (a + 1) ^ 23 * (P ^ (-(1 / 2) : ℝ) + μ * P)) ≤ ε := by
    refine le_trans (le_of_eq ?_) k1.le
    show _ = C * ((a + 1) ^ (n + 23) * (μ * P + 1 / √P))
    rw [hPhalf, pow_add]; ring
  -- the size of `I₀`
  have hroot : 1 / (a + 1) ≤ √(π * ν / (2 * a)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : 1 ≤ π * ν := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg a]
  have hroot0 : 0 < √(π * ν / (2 * a)) := lt_of_lt_of_le (by positivity) hroot
  have hratio' : |I₀ / √(π * ν / (2 * a)) - 1| ≤ (1 + 2 * C₂ ^ 2) * (a + 1) ^ 17 * (1 / √P) := by
    have h7 : |I₀ - √(π * ν / (2 * a))| ≤ (√(π * ν / (2 * a)) + 2 * C₂ ^ 2 * a ^ 16) / √P := (h3 β b6).2
    have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
    rw [div_sub_one hroot0.ne', abs_div, abs_of_pos hroot0, div_le_iff₀ hroot0]
    refine h7.trans ?_
    rw [div_eq_mul_one_div]
    have h8 : 1 ≤ (a + 1) * √(π * ν / (2 * a)) := by
      rw [div_le_iff₀ (by positivity)] at hroot; linarith
    have h9 : a ^ 16 ≤ (a + 1) ^ 16 := pow_le_pow_left₀ ha0.le (by linarith) _
    have h10 : √(π * ν / (2 * a)) ≤ (a + 1) ^ 17 * √(π * ν / (2 * a)) :=
      le_mul_of_one_le_left hroot0.le (one_le_pow₀ hA1)
    have h11 : a ^ 16 ≤ (a + 1) ^ 17 * √(π * ν / (2 * a)) := by
      calc a ^ 16 ≤ (a + 1) ^ 16 * 1 := by linarith
        _ ≤ (a + 1) ^ 16 * ((a + 1) * √(π * ν / (2 * a))) := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = _ := by ring
    have h12 : √(π * ν / (2 * a)) + 2 * C₂ ^ 2 * a ^ 16 ≤ (1 + 2 * C₂ ^ 2) * (a + 1) ^ 17 * √(π * ν / (2 * a)) := by
      have h13 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ 2 * C₂ ^ 2 by positivity)
      calc _ ≤ (a + 1) ^ 17 * √(π * ν / (2 * a)) + 2 * C₂ ^ 2 * ((a + 1) ^ 17 * √(π * ν / (2 * a))) := add_le_add h10 h13
        _ = _ := by ring
    calc _ ≤ (1 + 2 * C₂ ^ 2) * (a + 1) ^ 17 * √(π * ν / (2 * a)) * (1 / √P) :=
          mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = _ := by ring
  have hrationn : (a + 1) ^ n * |I₀ / √(π * ν / (2 * a)) - 1| < min ε (1 / 2) := by
    have h7 : (1 + 2 * C₂ ^ 2) * ((a + 1) ^ (n + 17) * (μ * P + 1 / √P)) < min ε (1 / 2) := k3
    refine lt_of_le_of_lt ?_ h7
    calc (a + 1) ^ n * |I₀ / √(π * ν / (2 * a)) - 1|
        ≤ (a + 1) ^ n * ((1 + 2 * C₂ ^ 2) * (a + 1) ^ 17 * (1 / √P)) := mul_le_mul_of_nonneg_left hratio' (by positivity)
      _ = (1 + 2 * C₂ ^ 2) * ((a + 1) ^ (n + 17) * (0 + 1 / √P)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hμ0 le_rfl) (by positivity)) (by positivity)
  have hratio : |I₀ / √(π * ν / (2 * a)) - 1| < min ε (1 / 2) :=
    lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hA1)) hrationn
  have hI0 : 1 / (2 * (a + 1)) ≤ I₀ := by
    have h7 := (abs_lt.mp (hratio.trans_le (min_le_right _ _))).1
    have h8 : 1 / 2 ≤ I₀ / √(π * ν / (2 * a)) := by linarith
    rw [le_div_iff₀ hroot0] at h8
    calc 1 / (2 * (a + 1)) = 1 / 2 * (1 / (a + 1)) := by field_simp
      _ ≤ 1 / 2 * √(π * ν / (2 * a)) := mul_le_mul_of_nonneg_left hroot (by norm_num)
      _ ≤ I₀ := h8
  have hI0pos : 0 < I₀ := lt_of_lt_of_le (by positivity) hI0
  refine ⟨hD, huniq, ?_, hcol', hneg, hh1, hI0pos, (hrationn.le.trans (min_le_left _ _)), ?_, ?_⟩
  · -- `(ampoverlapv4:Gfuel)`
    have hv := abs_lt.mp (by rw [← Real.dist_eq]; exact k5 : |β * deriv (famA K K' ν) β - 2| < 1)
    have hc : c ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hv.1]) (by positivity), ?_⟩
      rw [div_le_one (by positivity)]; linarith [hv.2]
    obtain ⟨-, h7⟩ := h1 β b1 ν hνI c hc
    have h8 : ∫ x in Ioi 0, ((β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β -
            c * (x * asmF' K K' β ν (mZero K K' β ν) x)) / (β * ν) - asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 *
          gw a x ≤ C₁ * a ^ 23 / P := by
      refine le_trans (le_of_eq ?_) h7
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring
    refine (Real.sqrt_le_sqrt h8).trans ?_
    have h9 : √(C₁ * a ^ 23 / P) = √C₁ * √(a ^ 23) * (1 / √P) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hC₁, mul_one_div]
    have h10 : √(a ^ 23) ≤ (a + 1) ^ 23 := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul]
      calc a ^ 23 ≤ (a + 1) ^ 23 := pow_le_pow_left₀ ha0.le (by linarith) _
        _ ≤ (a + 1) ^ (23 * 2) := pow_le_pow_right₀ hA1 (by norm_num)
    rw [h9, hPhalf]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hKC.2.2 h10 (Real.sqrt_nonneg _) hC0) (by positivity)
  · -- `(ampoverlapv4:overlap)`
    have h7 : inner ℂ h₀ (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 - (I₀ : ℂ) =
        inner ℂ h₀ ((φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 - U₀) := by
      rw [inner_sub_right]
      congr 1
      exact hh3.symm
    rw [h7]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans ?_
    have hh2' : ‖h₀‖ ≤ M := by rw [hM]; exact hh2
    have h8 : (a + 1) ^ n * (M * (C * (a + 1) ^ 23 * (P ^ (-(1 / 2) : ℝ) + μ * P))) ≤ ε * (1 / (2 * (a + 1))) := by
      have h9 : (M * C) * ((a + 1) ^ (n + 24) * (μ * P + 1 / √P)) < ε / 2 := k2
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      rw [hPhalf]
      calc _ = 2 * ((M * C) * ((a + 1) ^ (n + 24) * (μ * P + 1 / √P))) := by rw [pow_add]; ring
        _ ≤ ε := by linarith
    calc (a + 1) ^ n * (‖h₀‖ * ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 - U₀‖)
        ≤ (a + 1) ^ n * (M * (C * (a + 1) ^ 23 * (P ^ (-(1 / 2) : ℝ) + μ * P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hh2' hcol' (norm_nonneg _) hM0) (by positivity)
      _ ≤ ε * (1 / (2 * (a + 1))) := h8
      _ ≤ ε * I₀ := mul_le_mul_of_nonneg_left hI0 hε.le
  · -- `(ampoverlapv4:gamma)`
    have h7 : dist (γ / μ) (1 / ν) < ε := k4
    rw [Real.dist_eq, one_div] at h7
    exact h7.le

end ThermoBlowup.Stated
