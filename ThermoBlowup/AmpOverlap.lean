/-
Copyright (c) 2026. All rights reserved.

Lemma `ampoverlapv4:lemma`, equation `ampoverlapv4:overlap`, for the constructed family: with
`U₀ = f/(βν)`, `H₀ = (m_ν/m)U₀` (`m_ν = e^{-ax²/(2ν)}`, `m = e^{-ax²/2}`) and
`I₀ = ∫_0^∞ m_νU₀²`: `‖H₀‖_X, ‖U₀‖_X ≤ M₄^{1/2}` (`M₄ = ∫(1 + x)⁴e^{-x²/2}`, from
`0 < U₀ ≤ (1 + x)^{1/4}` and `m_ν ≤ m`), `⟨H₀, U₀⟩_X = I₀` and
`|⟨H₀, φ_amp,u⟩_X - I₀| ≤ ‖H₀‖_X‖φ_amp,u - U₀‖_X ≤ M₄^{1/2}(K₃(a + 1)²³μP + K₄(a + 1)¹²P^{-1/2})`
(equation `ampoverlapv4:column`, `amp_column_family`).
-/
import ThermoBlowup.AmpColumn

open MeasureTheory Set Filter Topology Metric ComplexConjugate Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **Equation `ampoverlapv4:overlap` for the constructed family** (with the data of
`amp_column_family`): the vector `H₀ = (m_ν/m)U₀ ∈ X` satisfies `‖H₀‖ ≤ M₄^{1/2}`,
`⟨H₀, U₀⟩ = I₀` and `|⟨H₀, φ_amp,u⟩ - I₀| ≤ M₄^{1/2}(K₃(a + 1)²³μP + K₄(a + 1)¹²P^{-1/2})`;
also `‖U₀‖_X ≤ M₄^{1/2}`. -/
theorem amp_overlap_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ KA KN K₁ K₃ K₄ : ℝ, 0 ≤ KA ∧ 0 ≤ KN ∧ 0 ≤ K₁ ∧ 0 ≤ K₃ ∧ 0 ≤ K₄ ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ∧
        400 ≤ (mZero K K' β ν).2.2.2.1 ∧
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β ∧
        ∃ (hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
            (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν))) (nG : ℂ)
          (h₀ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
          (lamA : ℂ) * nG = ((β * (famMu K K' ν β * deriv (famA K K' ν) β / famA K K' ν β -
              deriv (famMu K K' ν) β) : ℝ) : ℂ) * ψ (hS.cnF.toH ha, 0) ∧
          ‖nG - ((β * ν : ℝ) : ℂ)‖ ≤
            β * (K₁ * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
              ((mZero K K' β ν).2.2.2.1 + 1) ^ 21)) ∧
          (h₀ : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] (fun x =>
            ((gw ((mZero K K' β ν).2.2.2.1 / ν) x / gw (mZero K K' β ν).2.2.2.1 x *
              (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) : ℝ) : ℂ)) ∧
          ‖h₀‖ ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) ∧
          ‖((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha‖ ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) ∧
          inner ℂ h₀ (((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha) =
            (((∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
              (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) : ℝ) : ℂ) ∧
          ‖inner ℂ h₀ (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 -
            (((∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
              (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) : ℝ) : ℂ)‖ ≤
            √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) *
              (K₃ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 23 *
                (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) +
              K₄ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 12 / √(Pstar (mZero K K' β ν).2.2.2.1)) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KA, KN, K₁, K₃, K₄, hKA, hKN, hK₁, hK₃, hK₄, β₁, hcol⟩ := amp_column_family hF hν1 hν2 hN₀
  obtain ⟨βe, hβe, henv⟩ := core_envelope_family hF
  refine ⟨KA, KN, K₁, K₃, K₄, hKA, hKN, hK₁, hK₃, hK₄, max β₁ βe, fun β hβ => ?_⟩
  have hβ₁ : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβe' : βe ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha, P, lamA, φ, ψ, wu, wv, hD, honly, hφu, ha400, hψn, hlamK, hS, nG, hid, hnb, hcb⟩ :=
    hcol β hβ₁
  obtain ⟨hfc, hU⟩ := henv β hβe' ν hνI
  have hβ0 : 0 < β := lt_of_lt_of_le hβe hβe'
  have hβν : 0 < β * ν := mul_pos hβ0 hν0
  have ha1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by linarith
  -- `0 < U₀ ≤ 1 + x`
  have hUb : ∀ x, 0 < x → |asmF K K' β ν (mZero K K' β ν) x / (β * ν)| ≤ 1 + x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hU x hx.le
    rw [abs_of_pos h0]
    have hq : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    linarith
  have hUc : ContinuousOn (fun x => asmF K K' β ν (mZero K K' β ν) x / (β * ν)) (Ici 0) :=
    hfc.div_const _
  -- `H₀`
  have hh0 := memLp_h0 ha0 hν0 hν2.le hUc hUb
  have hh0n : ‖(memLp_complex hh0).toLp _‖ ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) :=
    norm_toLp_le_M4 ha1 (memLp_complex hh0) fun x hx => h0_bound ha0.le hν0 hν2.le (hUb x hx)
  -- `U₀` in `𝓗`
  have hU0m : MemLp (fun x => asmF K K' β ν (mZero K K' β ν) x / (β * ν)) 2
      (ouMeasure (mZero K K' β ν).2.2.2.1) := (hS.cnF.memLp0 ha).mul_const (β * ν)⁻¹
  have hU0eq : ((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha = (memLp_complex hU0m).toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (((β * ν : ℝ) : ℂ)⁻¹) (hS.cnF.toH ha),
      (memLp_complex (hS.cnF.memLp0 ha)).coeFn_toLp, (memLp_complex hU0m).coeFn_toLp] with
      x e1 e2 e3
    rw [e1, Pi.smul_apply, show hS.cnF.toH ha = (memLp_complex (hS.cnF.memLp0 ha)).toLp _ from rfl,
      e2, e3, smul_eq_mul]
    push_cast
    ring
  have hU0n : ‖((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha‖ ≤
      √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := by
    rw [hU0eq]; exact norm_toLp_le_M4 ha1 (memLp_complex hU0m) hUb
  -- `⟨H₀, U₀⟩ = I₀`
  have hinner : inner ℂ ((memLp_complex hh0).toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
      (((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha) =
      (((∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
        (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) : ℝ) : ℂ) := by
    rw [hU0eq, inner_toLp_real hh0 hU0m]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have hw : ouW (mZero K K' β ν).2.2.2.1 x = gw (mZero K K' β ν).2.2.2.1 x :=
      ouW_eq_exp _ x
    have hg : gw ((mZero K K' β ν).2.2.2.1 / ν) x =
        Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) := by
      unfold gw; congr 1; ring
    have hg0 : gw (mZero K K' β ν).2.2.2.1 x ≠ 0 := (gw_pos _ _).ne'
    rw [hw, hg]
    calc gw (mZero K K' β ν).2.2.2.1 x *
          (Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) /
            gw (mZero K K' β ν).2.2.2.1 x * (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) *
              (asmF K K' β ν (mZero K K' β ν) x / (β * ν))) =
        Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
          (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 *
            (gw (mZero K K' β ν).2.2.2.1 x / gw (mZero K K' β ν).2.2.2.1 x) := by ring
      _ = _ := by rw [div_self hg0, mul_one]
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, hD, honly, hφu, ha400, hψn, hlamK, hS, nG, (memLp_complex hh0).toLp _,
    hid, hnb, (memLp_complex hh0).coeFn_toLp, hh0n, hU0n, hinner, ?_⟩
  -- `|⟨H₀, φ_u⟩ - I₀| ≤ ‖H₀‖‖φ_u - U₀‖`
  have e : inner ℂ ((memLp_complex hh0).toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
      (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 -
      (((∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
        (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) : ℝ) : ℂ) =
      inner ℂ ((memLp_complex hh0).toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        ((φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 -
          ((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha) := by
    rw [inner_sub_right, hinner]
  rw [e]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hh0n hcb (norm_nonneg _) (Real.sqrt_nonneg _))

end ThermoBlowup
