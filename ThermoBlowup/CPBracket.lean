/-
Copyright (c) 2026. All rights reserved.

# The bracket `𝒦_z = Γ_z(I - EΦ_z)` with its poles kept (Proposition `centralprojv4:resolvent`)

With the frame split `B_z = B_z^{reg} + D/z` (`frameB_split`), the frame factorization
`𝒦_z = B_zΦ_z` (`bracket_frame`) and a pole split `Φ_z = P_f/z + R_f`, the exact identity
`𝒦 = B^{reg}R_f + (B^{reg}P_f + DR_f)/z + DP_f/z²` (equation `centralprojv4:Ksplit`) gives, keeping
every pole (`bracket_bounds`):

* the ordinary bound `‖𝒦_z‖ ≤ 4ρ_f + (4p + dρ_f)/|z| + δ_P/|z|²` (equation
  `centralprojv4:scalarordinary`);
* the row `‖√r𝒦_z‖ ≤ τ_R + (τ_P + σ₀dρ_f)/|z| + σ₀δ_P/|z|²`, where the range of `D` is spanned by
  `h₀` and `‖√rh₀‖ ≤ σ₀` (equation `centralprojv4:rows`);
* the column `‖𝒦_z√r‖ ≤ 4κ_Φ + ((1 - ν)a√2m₁ + μκ_Φ)/|z|` from the column `κ_Φ` and the first
  Hermite moment `m₁` of `Φ_z√r` (equation `centralprojv4:columns`).
-/
import ThermoBlowup.CPResolvent
import ThermoBlowup.CentralTraceScalar
import ThermoBlowup.FrameSplit

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section Bracket

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `‖Dw‖ ≤ (1 - ν)a√2|⟨h₁, w⟩| + μ|⟨h₀, w⟩|`. -/
lemma frameD_norm_le (ha : 0 < a) (hν2 : ν ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) (w : 𝓗) :
    ‖frameD ha ν μ w‖ ≤ (1 - ν) * a * √2 * ‖⟪(hermiteBasis ha 1 : 𝓗), w⟫_ℂ‖ +
      μ * ‖⟪(hermiteBasis ha 0 : 𝓗), w⟫_ℂ‖ := by
  have h1ν : 0 ≤ 1 - ν := by linarith
  have hc : 0 ≤ (1 - ν) * a * √2 := by have := ha.le; positivity
  rw [frameD_apply, norm_smul, (hermiteBasis ha).orthonormal.1 0, mul_one,
    HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hμ, abs_of_nonneg hc]

/-- `‖Dw‖ ≤ ((1 - ν)a√2 + μ)‖w‖`. -/
lemma frameD_norm_le' (ha : 0 < a) (hν2 : ν ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) (w : 𝓗) :
    ‖frameD ha ν μ w‖ ≤ ((1 - ν) * a * √2 + μ) * ‖w‖ := by
  refine (frameD_norm_le ha hν2 hμ w).trans ?_
  have h1 : ‖⟪(hermiteBasis ha 1 : 𝓗), w⟫_ℂ‖ ≤ ‖w‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (hermiteBasis ha 1 : 𝓗) w
    rwa [(hermiteBasis ha).orthonormal.1 1, one_mul] at h
  have h0 : ‖⟪(hermiteBasis ha 0 : 𝓗), w⟫_ℂ‖ ≤ ‖w‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (hermiteBasis ha 0 : 𝓗) w
    rwa [(hermiteBasis ha).orthonormal.1 0, one_mul] at h
  have hc : 0 ≤ (1 - ν) * a * √2 := by
    have := ha.le; have : 0 ≤ 1 - ν := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h0 hμ]

/-- The range of `D` is spanned by `h₀`: `‖√rDw‖ ≤ ‖Dw‖‖√rh₀‖`. -/
lemma sr_frameD_le (ha : 0 < a) (Sr : Mult) (μ : ℝ) (w : 𝓗) :
    ‖(Sr.op (frameD ha ν μ w) : 𝓗)‖ ≤
      ‖frameD ha ν μ w‖ * ‖(Sr.op (hermiteBasis ha 0 : 𝓗) : 𝓗)‖ := by
  rw [frameD_apply, map_smul, norm_smul, norm_smul, (hermiteBasis ha).orthonormal.1 0, mul_one]

/-- **The frame form of the bracket**: `Γ_z(x - EΦ_zx) = B_z^{reg}Φ_zx + z⁻¹DΦ_zx`. -/
theorem bracket_eq (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2) (x : 𝓗) :
    Γ z (x - P.ME.op (Φ z x)) =
      frameBreg ha ν P.μ z (Φ z x) + z⁻¹ • frameD ha ν P.μ (Φ z x) := by
  rw [resolvent_eq_freeResolvent ha HΓ hzΓ hz8 hz0,
    bracket_frame P ha hν1 hν2 hz8 hz0 (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) x,
    frameB_split ha hz8 hz0 hzs ν P.μ]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The bracket with its poles kept** (equations `centralprojv4:Ksplit`,
`centralprojv4:scalarordinary`, `centralprojv4:columns`, `centralprojv4:rows`). -/
theorem bracket_bounds (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hν : 0 < ν) (hμ0 : 0 ≤ P.μ) (hμa : P.μ ≤ a) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2)
    (Pf Rf : 𝓗 →L[ℂ] 𝓗) (hsplit : ∀ x, Φ z x = z⁻¹ • Pf x + Rf x)
    {p ρf δP σ₀ τR τP κΦ m₁ : ℝ} (hp : ‖Pf‖ ≤ p) (hρf : ‖Rf‖ ≤ ρf)
    (hDP : ∀ x, ‖frameD ha ν P.μ (Pf x)‖ ≤ δP * ‖x‖)
    (hσ₀ : ‖((P.Sr hν).op (hermiteBasis ha 0 : 𝓗) : 𝓗)‖ ≤ σ₀)
    (hτR : ∀ x, ‖((P.Sr hν).op (frameBreg ha ν P.μ z (Rf x)) : 𝓗)‖ ≤ τR * ‖x‖)
    (hτP : ∀ x, ‖((P.Sr hν).op (frameBreg ha ν P.μ z (Pf x)) : 𝓗)‖ ≤ τP * ‖x‖)
    (hκΦ : ‖(Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ κΦ)
    (hm₁ : ‖(innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗))‖ ≤
      m₁) :
    (∀ x, ‖Γ z (x - P.ME.op (Φ z x))‖ ≤ (4 * ρf + (4 * p + ((1 - ν) * a * √2 + P.μ) * ρf) /
      ‖z‖ + δP / ‖z‖ ^ 2) * ‖x‖) ∧
    (∀ x, ‖((P.Sr hν).op (Γ z (x - P.ME.op (Φ z x))) : 𝓗)‖ ≤ (τR + (τP + σ₀ *
      (((1 - ν) * a * √2 + P.μ) * ρf)) / ‖z‖ + σ₀ * δP / ‖z‖ ^ 2) * ‖x‖) ∧
    (∀ x, ‖Γ z ((P.Sr hν).op x - P.ME.op (Φ z ((P.Sr hν).op x)))‖ ≤
      (4 * κΦ + ((1 - ν) * a * √2 * m₁ + P.μ * κΦ) / ‖z‖) * ‖x‖) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzi : ‖z⁻¹‖ = 1 / ‖z‖ := by rw [norm_inv, one_div]
  set d := (1 - ν) * a * √2 + P.μ with hdd
  have hd0 : 0 ≤ d := by
    have := ha.le; have : 0 ≤ 1 - ν := by linarith
    rw [hdd]; positivity
  have hB4 : ‖frameBreg ha ν P.μ z‖ ≤ 4 := norm_frameBreg_le_four ha hν1 hν2 hμ0 hμa z
  have hp0 : 0 ≤ p := (norm_nonneg _).trans hp
  have hρf0 : 0 ≤ ρf := (norm_nonneg _).trans hρf
  have hσ0 : 0 ≤ σ₀ := (norm_nonneg _).trans hσ₀
  have hBx : ∀ y, ‖frameBreg ha ν P.μ z y‖ ≤ 4 * ‖y‖ := fun y =>
    ((frameBreg ha ν P.μ z).le_opNorm y).trans (mul_le_mul_of_nonneg_right hB4 (norm_nonneg _))
  have hDx : ∀ y, ‖frameD ha ν P.μ y‖ ≤ d * ‖y‖ := fun y => frameD_norm_le' ha hν2 hμ0 y
  have hPx : ∀ x, ‖Pf x‖ ≤ p * ‖x‖ := fun x =>
    (Pf.le_opNorm x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hRx : ∀ x, ‖Rf x‖ ≤ ρf * ‖x‖ := fun x =>
    (Rf.le_opNorm x).trans (mul_le_mul_of_nonneg_right hρf (norm_nonneg _))
  have heq := bracket_eq P ha hν1 hν2 HΓ HΦ hzΓ hzΦ hz8 hz0 hzs
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [heq, hsplit, map_add, map_smul, map_add, map_smul]
    have hδ0 : 0 ≤ δP * ‖x‖ := (norm_nonneg _).trans (hDP x)
    calc ‖z⁻¹ • frameBreg ha ν P.μ z (Pf x) + frameBreg ha ν P.μ z (Rf x) +
          z⁻¹ • (z⁻¹ • frameD ha ν P.μ (Pf x) + frameD ha ν P.μ (Rf x))‖
        ≤ ‖z⁻¹‖ * ‖frameBreg ha ν P.μ z (Pf x)‖ + ‖frameBreg ha ν P.μ z (Rf x)‖ +
          ‖z⁻¹‖ * (‖z⁻¹‖ * ‖frameD ha ν P.μ (Pf x)‖ + ‖frameD ha ν P.μ (Rf x)‖) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
          · rw [norm_smul]
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_smul]))
              (norm_nonneg _)
      _ ≤ 1 / ‖z‖ * (4 * (p * ‖x‖)) + 4 * (ρf * ‖x‖) +
          1 / ‖z‖ * (1 / ‖z‖ * (δP * ‖x‖) + d * (ρf * ‖x‖)) := by
          rw [hzi]
          gcongr
          · exact (hBx _).trans (mul_le_mul_of_nonneg_left (hPx x) (by norm_num))
          · exact (hBx _).trans (mul_le_mul_of_nonneg_left (hRx x) (by norm_num))
          · exact hDP x
          · exact (hDx _).trans (mul_le_mul_of_nonneg_left (hRx x) hd0)
      _ = (4 * ρf + (4 * p + d * ρf) / ‖z‖ + δP / ‖z‖ ^ 2) * ‖x‖ := by
          field_simp
          try ring
  · rw [heq, hsplit]
    simp only [map_add, map_smul]
    have hsD : ∀ y, ‖((P.Sr hν).op (frameD ha ν P.μ y) : 𝓗)‖ ≤ ‖frameD ha ν P.μ y‖ * σ₀ :=
      fun y => (sr_frameD_le ha (P.Sr hν) P.μ y).trans
        (mul_le_mul_of_nonneg_left hσ₀ (norm_nonneg _))
    calc ‖z⁻¹ • ((P.Sr hν).op (frameBreg ha ν P.μ z (Pf x)) : 𝓗) +
          ((P.Sr hν).op (frameBreg ha ν P.μ z (Rf x)) : 𝓗) +
          z⁻¹ • (z⁻¹ • ((P.Sr hν).op (frameD ha ν P.μ (Pf x)) : 𝓗) +
            ((P.Sr hν).op (frameD ha ν P.μ (Rf x)) : 𝓗))‖
        ≤ ‖z⁻¹‖ * ‖((P.Sr hν).op (frameBreg ha ν P.μ z (Pf x)) : 𝓗)‖ +
          ‖((P.Sr hν).op (frameBreg ha ν P.μ z (Rf x)) : 𝓗)‖ +
          ‖z⁻¹‖ * (‖z⁻¹‖ * ‖((P.Sr hν).op (frameD ha ν P.μ (Pf x)) : 𝓗)‖ +
            ‖((P.Sr hν).op (frameD ha ν P.μ (Rf x)) : 𝓗)‖) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
          · rw [norm_smul]
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_smul]))
              (norm_nonneg _)
      _ ≤ 1 / ‖z‖ * (τP * ‖x‖) + τR * ‖x‖ +
          1 / ‖z‖ * (1 / ‖z‖ * (δP * ‖x‖ * σ₀) + d * (ρf * ‖x‖) * σ₀) := by
          rw [hzi]
          gcongr
          · exact hτP x
          · exact hτR x
          · exact (hsD _).trans (mul_le_mul_of_nonneg_right (hDP x) hσ0)
          · exact (hsD _).trans (mul_le_mul_of_nonneg_right ((hDx _).trans
              (mul_le_mul_of_nonneg_left (hRx x) hd0)) hσ0)
      _ = (τR + (τP + σ₀ * (d * ρf)) / ‖z‖ + σ₀ * δP / ‖z‖ ^ 2) * ‖x‖ := by
          field_simp
          try ring
  · rw [heq]
    have h1 : ‖frameBreg ha ν P.μ z (Φ z ((P.Sr hν).op x))‖ ≤ 4 * (κΦ * ‖x‖) := by
      refine (hBx _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact ((Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right hκΦ (norm_nonneg _))
    have hm : ‖⟪(hermiteBasis ha 1 : 𝓗), Φ z ((P.Sr hν).op x)⟫_ℂ‖ ≤ m₁ * ‖x‖ :=
      ((innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗))).le_opNorm
        x |>.trans (mul_le_mul_of_nonneg_right hm₁ (norm_nonneg _))
    have h0 : ‖⟪(hermiteBasis ha 0 : 𝓗), Φ z ((P.Sr hν).op x)⟫_ℂ‖ ≤ κΦ * ‖x‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) (hermiteBasis ha 0 : 𝓗) (Φ z ((P.Sr hν).op x))
      rw [(hermiteBasis ha).orthonormal.1 0, one_mul] at h
      exact h.trans (((Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right hκΦ (norm_nonneg _)))
    have h2 := frameD_norm_le ha hν2 hμ0 (Φ z ((P.Sr hν).op x))
    have hc : 0 ≤ (1 - ν) * a * √2 := by
      have := ha.le; have : 0 ≤ 1 - ν := by linarith
      positivity
    calc ‖frameBreg ha ν P.μ z (Φ z ((P.Sr hν).op x)) + z⁻¹ • frameD ha ν P.μ
          (Φ z ((P.Sr hν).op x))‖
        ≤ ‖frameBreg ha ν P.μ z (Φ z ((P.Sr hν).op x))‖ +
          ‖z⁻¹‖ * ‖frameD ha ν P.μ (Φ z ((P.Sr hν).op x))‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul]
      _ ≤ 4 * (κΦ * ‖x‖) + 1 / ‖z‖ * ((1 - ν) * a * √2 * (m₁ * ‖x‖) + P.μ * (κΦ * ‖x‖)) := by
          rw [hzi]
          gcongr
          exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left hm hc)
            (mul_le_mul_of_nonneg_left h0 hμ0))
      _ = (4 * κΦ + ((1 - ν) * a * √2 * m₁ + P.μ * κΦ) / ‖z‖) * ‖x‖ := by
          field_simp
          try ring

end Bracket

end ThermoBlowup
