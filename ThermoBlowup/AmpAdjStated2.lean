/-
Copyright (c) 2026. All rights reserved.

# Theorem `ampadjv4:theorem` (norm part with `c = ψ_u(0)`) and Corollary `ampoverlapv4:positive`
for one actual amplitude row
-/
import ThermoBlowup.AmpAdjStated

open MeasureTheory Set Filter Topology Metric ComplexConjugate Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Theorem `ampadjv4:theorem` (norm part, `c = ψ_u(0)`) and Corollary `ampoverlapv4:positive`
for the same actual amplitude row**: for every `ε > 0` and all large `β`, the row of
`amp_overlap_family` satisfies `ψ = c⟨H₀, ·₁⟩ + J` with `c = ψ_u(0)`, `‖J‖ ≤ K_d(a + 1)^kμP_*`,
`|λ_amp/μ - ν⁻¹| ≤ ε`, `λ_amp > 0`, `c > 0` (indeed `c ≥ 1/(2M)`) and `|cI₀ - 1| ≤ ε`. -/
theorem ampadj_overlap_core (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ KA KN Kd : ℝ, ∃ k : ℕ, 0 ≤ KN ∧ ∀ ε > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha)
        (h₀ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (J : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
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
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β ∧
        (h₀ : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] (fun x =>
          ((gw ((mZero K K' β ν).2.2.2.1 / ν) x / gw (mZero K K' β ν).2.2.2.1 x *
            (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) : ℝ) : ℂ)) ∧
        (∀ g, ψ g = (((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re : ℝ) :
          ℂ) * inner ℂ h₀ g.1 + J g) ∧
        (∀ g, J g = inner ℂ ((wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            (((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re : ℝ) : ℂ) • h₀)
            g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2) ∧
        ‖J‖ ≤ Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ k *
          (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) ∧
        |lamA / famMu K K' ν β - ν⁻¹| ≤ ε ∧ 0 < lamA ∧
        0 < (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re ∧
        1 / (2 * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x)) ≤
          (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re ∧
        |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
          (∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
            (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) - 1| ≤ ε := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KA, KN, K₁, K₃, K₄, -, hKN, hK₁, hK₃, hK₄, β₁, hov⟩ := amp_overlap_family hF hν1 hν2 hN₀
  obtain ⟨Kd, k, β₂, hd⟩ := ampAdjDecomp_explicit hF hν1 hν2 KA KN
  obtain ⟨βf, hf0⟩ := mZero_f0 hF
  refine ⟨KA, KN, Kd, k, hKN, fun ε hε => ?_⟩
  obtain ⟨εs, hεs⟩ : ∃ εs, εs = min ε (1 / 2) / 2 := ⟨_, rfl⟩
  have hεs0 : 0 < εs := by rw [hεs]; exact half_pos (lt_min hε (by norm_num))
  have hεsε : εs ≤ ε / 2 := by
    rw [hεs]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεs4 : εs ≤ 1 / 4 := by
    rw [hεs]
    have := min_le_right ε (1 / 2)
    linarith
  obtain ⟨CI, -, βI, hI0⟩ := overlap_I0_family hF hνI
  obtain ⟨βc, hcore⟩ := core_facts hF
  have hM0 : 0 ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := Real.sqrt_nonneg _
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 4 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (K₃ + K₄) *
      (1 + |Kd| * KN) + |Kd| * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) + |Kd| * KN :=
    ⟨_, rfl⟩
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = 1 + 2 * K₁ + (1 + 2 * CI ^ 2) +
      √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (K₃ + K₄) + C₂ := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min εs (1 / 2) := ⟨_, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = ε' / (100 * Ct) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hεs0 (by norm_num)
  have hε'εs : ε' = εs := by rw [hε']; exact min_eq_left (by linarith)
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hCt0 : 0 < Ct := by rw [hCt]; positivity
  have hz₀0 : 0 < z₀ := by rw [hz₀]; positivity
  have hZ := amp_Z_tendsto hF hν1 hν2 (k + 30)
  have hγ := famGamma_ratio_tendsto hF hνI
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop β₁, eventually_ge_atTop β₂, eventually_ge_atTop βI,
    eventually_ge_atTop βc, eventually_ge_atTop βf, hZ.eventually (Iic_mem_nhds hz₀0),
    hγ.eventually (Metric.closedBall_mem_nhds (1 / ν) (by positivity : (0 : ℝ) < ε' / 2))]
    with β hβ₁ hβ₂ hβI hβc hβf hZβ hγβ
  obtain ⟨ha, P, lamA, φ, ψ, wu, wv, hD, honly, hφu, ha400, hψn, hlamK, hS, nG, h₀, hid, hnb, hh0ae,
    hh0n, hU0n, hinner, hovb⟩ := hov β hβ₁
  obtain ⟨J, hψdec0, hJr0, hJ⟩ := hd β hβ₂ ha P lamA φ ψ wu wv hD hψn hlamK h₀ hh0ae
  obtain ⟨-, -, -, h1b, hPl, -, hμ0, -⟩ := hcore β hβc ν hνI
  obtain ⟨-, hIb⟩ := hI0 β hβI
  -- `f(0) = βν`, so the coefficient is `c = ψ_u(0)`
  have hf0β := hf0 β hβf ν hνI
  set u0 := (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re with hu0
  have hβν : β * ν ≠ 0 := (mul_pos (by linarith) hν0).ne'
  have hc : ((u0 * (β * ν) / asmF K K' β ν (mZero K K' β ν) 0 : ℝ) : ℂ) = ((u0 : ℝ) : ℂ) := by
    rw [hf0β, mul_div_assoc, div_self hβν, mul_one]
  set c : ℂ := ((u0 : ℝ) : ℂ) with hcdef
  have hψdec : ∀ g, ψ g = c * inner ℂ h₀ g.1 + J g := fun g => by rw [hψdec0 g, hc]
  have hJr : ∀ g, J g = inner ℂ ((wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) - c • h₀) g.1 +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2 := fun g => by
    rw [hJr0 g, hc]
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, h₀, J, hD, honly, hφu, hψn, hlamK, hh0ae, hψdec, hJr, hJ, ?_⟩
  have hPl' : √((mZero K K' β ν).2.2.2.1) * Real.exp ((mZero K K' β ν).2.2.2.1 / 2) ≤
      Pstar (mZero K K' β ν).2.2.2.1 := hPl
  have hZ' : ((mZero K K' β ν).2.2.2.1 + 1) ^ (k + 30) * (famMu K K' ν β *
      Pstar (mZero K K' β ν).2.2.2.1 + 1 / √(Pstar (mZero K K' β ν).2.2.2.1)) ≤ z₀ := hZβ
  have hγμ : |β * (famMu K K' ν β * deriv (famA K K' ν) β / famA K K' ν β -
      deriv (famMu K K' ν) β) / famMu K K' ν β - ν⁻¹| ≤ ε' / 2 := by
    have h := mem_closedBall.mp hγβ
    rwa [Real.dist_eq, one_div] at h
  have e1 : ((((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
      ((β * ν : ℝ) : ℂ)⁻¹ • ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
    rw [Prod.smul_mk, smul_zero]
  have e2 : ψ (((β * ν : ℝ) : ℂ)⁻¹ • ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) =
      ((β * ν : ℝ) : ℂ)⁻¹ * ψ ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) :=
    (map_smul ψ _ _).trans (smul_eq_mul _ _)
  have hψU : ((β * ν : ℝ) : ℂ)⁻¹ * ψ ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
      c * (((∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
        (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) : ℝ) : ℂ) +
      J ((((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
    rw [← e2, ← e1, hψdec]
    simp only [hinner]
  have h1φ : (1 : ℂ) = c * inner ℂ h₀ (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 +
      J (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) :=
    ((hψdec _).symm.trans hD.hψ1).symm
  have hUn : ‖((((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) :=
    (norm_prod_le_iff.mpr ⟨le_rfl, by simp⟩).trans hU0n
  have hfin1 := amp_positive_final hν1 hν2 h1b ha400 hμ0 hPl' hK₁ hK₃ hK₄ hKN hM0 hεs0 hε' hC₂ hCt hz₀
    hZ' hγμ hid hnb hIb hovb hψU h1φ hJ (norm_nonneg _) (J.le_opNorm _) hφu (norm_nonneg _)
    (J.le_opNorm _) hUn (norm_nonneg _)
  have hfin2 := amp_F0_final hν1 hν2 h1b ha400 hμ0 hPl' hK₁ hK₃ hK₄ hKN hM0 hεs0 hε' hC₂ hCt hz₀
    hZ' hγμ hid hnb hIb hovb hψU h1φ hJ (norm_nonneg _) (J.le_opNorm _) hφu (norm_nonneg _)
    (J.le_opNorm _) hUn (norm_nonneg _)
  -- `|cI₀ - 1| ≤ |ψ(F₀)/f₀ - 1| + ‖J‖‖U₀‖`
  set I₀ : ℝ := ∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
    (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 with hI₀def
  have hJsmall : ‖J‖ * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) ≤ εs / 100 := by
    have h1 : ‖J‖ ≤ |Kd| * z₀ := by
      refine hJ.trans ?_
      have ha1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith
      have hP0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
        lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha) (Real.exp_pos _)) hPl'
      have hX : 0 ≤ famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 :=
        mul_nonneg hμ0.le hP0.le
      have hp : ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β *
          Pstar (mZero K K' β ν).2.2.2.1) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ (k + 30) *
          (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 +
            1 / √(Pstar (mZero K K' β ν).2.2.2.1)) := by
        have hpow : ((mZero K K' β ν).2.2.2.1 + 1) ^ k ≤
            ((mZero K K' β ν).2.2.2.1 + 1) ^ (k + 30) := pow_le_pow_right₀ ha1 (by omega)
        have hY : 0 ≤ 1 / √(Pstar (mZero K K' β ν).2.2.2.1) := by positivity
        exact mul_le_mul hpow (by linarith) hX (pow_nonneg (by linarith) _)
      have hq : 0 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β *
          Pstar (mZero K K' β ν).2.2.2.1) := mul_nonneg (pow_nonneg (by linarith) _) hX
      calc Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β *
            Pstar (mZero K K' β ν).2.2.2.1) = Kd * (((mZero K K' β ν).2.2.2.1 + 1) ^ k *
            (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1)) := by ring
        _ ≤ |Kd| * (((mZero K K' β ν).2.2.2.1 + 1) ^ k *
            (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hq
        _ ≤ |Kd| * z₀ := mul_le_mul_of_nonneg_left (hp.trans hZ') (abs_nonneg _)
    have h2 : |Kd| * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) ≤ Ct := by
      rw [hCt, hC₂]
      have : 0 ≤ 4 * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (K₃ + K₄) *
          (1 + |Kd| * KN) := by positivity
      have : 0 ≤ |Kd| * KN := by positivity
      have : 0 ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * (K₃ + K₄) := by positivity
      have : 0 ≤ CI ^ 2 := sq_nonneg _
      linarith
    have hCz : Ct * z₀ = εs / 100 := by
      rw [hz₀, hε'εs, mul_div_assoc', div_eq_div_iff (mul_pos (by norm_num) hCt0).ne'
        (by norm_num)]
      ring
    calc ‖J‖ * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x)
        ≤ |Kd| * z₀ * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) :=
          mul_le_mul_of_nonneg_right h1 hM0
      _ = |Kd| * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) * z₀ := by ring
      _ ≤ Ct * z₀ := mul_le_mul_of_nonneg_right h2 hz₀0.le
      _ = εs / 100 := hCz
  have hcI : ‖c * (I₀ : ℂ) - 1‖ ≤ εs + εs / 100 := by
    have e : c * (I₀ : ℂ) - 1 = (((β * ν : ℝ) : ℂ)⁻¹ * ψ ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) - 1) -
        J ((((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
          (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
      rw [hψU]; ring
    rw [e]
    have hJU : ‖J ((((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤ εs / 100 :=
      (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hUn (norm_nonneg _)).trans hJsmall)
    have hF0' : ‖((β * ν : ℝ) : ℂ)⁻¹ * ψ ((hS.cnF.toH ha, 0) : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) - 1‖ ≤ εs :=
      hfin2
    exact (norm_sub_le _ _).trans (add_le_add hF0' hJU)
  have hcI' : |u0 * I₀ - 1| ≤ εs + εs / 100 := by
    have e : c * (I₀ : ℂ) - 1 = ((u0 * I₀ - 1 : ℝ) : ℂ) := by rw [hcdef]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hcI
    exact hcI
  -- `0 ≤ I₀ ≤ M²`
  have hI₀0 : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hI₀M : I₀ ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) *
      √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) h₀ (((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha)
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI₀0] at h1
    exact h1.trans (mul_le_mul hh0n hU0n (norm_nonneg _) hM0)
  have hMM : √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) *
      √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x :=
    Real.mul_self_sqrt (setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le)
  rw [hMM] at hI₀M
  have hcI2 := (abs_le.mp hcI').1
  have hprod : 1 / 2 ≤ u0 * I₀ := by linarith
  have hI₀pos : 0 < I₀ := by
    rcases hI₀0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hprod; linarith
  have hu0pos : 0 < u0 := by
    by_contra hneg
    push Not at hneg
    have : u0 * I₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hI₀pos.le
    linarith
  have hMpos : 0 < ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := lt_of_lt_of_le hI₀pos hI₀M
  refine ⟨hfin1.1.trans (by linarith), hfin1.2, hu0pos, ?_, hcI'.trans (by linarith)⟩
  -- `c ≥ 1/(2M)`
  rw [div_le_iff₀ (mul_pos two_pos hMpos)]
  have : u0 * I₀ ≤ u0 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x :=
    mul_le_mul_of_nonneg_left hI₀M hu0pos.le
  nlinarith


end ThermoBlowup
