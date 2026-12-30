/-
Copyright (c) 2026. All rights reserved.

# Consequences of the annulus inverse bound for the constructed family

From `lowv4_annulus_inverse_family`:

* on the compact scaled set `𝒦 = {ζ : |Re ζ| ≤ 2γ, ρ/8 ≤ |ζ| ≤ B + 1}` of Corollary
  `burncompactv4:rows` (`0 < ρ ≤ 1/32`, `0 < γ < ρ/16`, `B > 1`), `I - S_{aζ}` is invertible with
  `‖(I - S_{aζ})⁻¹‖ ≤ Ka²` (`lowv4_compact_inverse_family`);
* on the central circle `|z| = ρa` of Theorem `centralv4:two` (`0 < ρ ≤ 1/32`), `I - S_z` is
  invertible with `‖(I - S_z)⁻¹‖ ≤ Ka²`, and the circle lies in the resolvent set of the coupled
  operator `𝓛` (`lowv4_central_circle_family`).
-/
import ThermoBlowup.RedFamilyInverse

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FamilyCor

/-- The compact scaled set inside the low annulus, for an abstract operator family. -/
lemma compact_from_annulus {R : Type*} [NormedRing R] {a ρ B γ Kc : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 32) (hγρ : γ < ρ / 16) (S : ℂ → R)
    (hinv : ∀ b ∈ lowAnnulus (ρ / 8) (B + 1),
      b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
      IsUnit (1 - S (2 * (a : ℂ) * b)) ∧ ‖Ring.inverse (1 - S (2 * (a : ℂ) * b))‖ ≤ Kc * a ^ 2)
    (ζ : ℂ) (hre1 : -(2 * γ) ≤ ζ.re) (hre2 : ζ.re ≤ 2 * γ) (hn1 : ρ / 8 ≤ ‖ζ‖)
    (hn2 : ‖ζ‖ ≤ B + 1) :
    IsUnit (1 - S ((a : ℂ) * ζ)) ∧ ‖Ring.inverse (1 - S ((a : ℂ) * ζ))‖ ≤ Kc * a ^ 2 := by
  set b : ℂ := ((1 / 2 : ℝ) : ℂ) * ζ with hbdef
  have hbre : b.re = ζ.re / 2 := by rw [hbdef, Complex.re_ofReal_mul]; ring
  have hbn : ‖b‖ = ‖ζ‖ / 2 := by
    rw [hbdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
  have hB0 : 0 ≤ B + 1 := le_trans (norm_nonneg ζ) hn2
  have hbΩ : b ∈ lowAnnulus (ρ / 8) (B + 1) := ⟨by rw [hbre]; linarith,
    by rw [hbn]; linarith, by rw [hbn]; linarith⟩
  have hbd : b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) := by
    rintro (hb | hb) <;> rw [mem_ball, dist_eq_norm] at hb
    · have h := Complex.abs_re_le_norm (b - 1)
      rw [Complex.sub_re, hbre, Complex.one_re] at h
      have := (abs_le.mp (h.trans hb.le)).1
      linarith
    · have h := Complex.abs_re_le_norm (b - 1 / 2)
      have e : (b - 1 / 2).re = ζ.re / 2 - 1 / 2 := by
        rw [Complex.sub_re, hbre]; norm_num
      rw [e] at h
      have := (abs_le.mp (h.trans hb.le)).1
      linarith
  have hzb : 2 * (a : ℂ) * b = (a : ℂ) * ζ := by rw [hbdef]; push_cast; ring
  have := hinv b hbΩ hbd
  rw [hzb] at this
  exact this

/-- The central circle inside the low annulus, for an abstract operator family. -/
lemma circle_from_annulus {R : Type*} [NormedRing R] {a ρ Kc : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 32) (S : ℂ → R)
    (hinv : ∀ b ∈ lowAnnulus ρ (3 / 2), b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
      IsUnit (1 - S (2 * (a : ℂ) * b)) ∧ ‖Ring.inverse (1 - S (2 * (a : ℂ) * b))‖ ≤ Kc * a ^ 2)
    (z : ℂ) (hz : ‖z‖ = ρ * a) :
    IsUnit (1 - S z) ∧ ‖Ring.inverse (1 - S z)‖ ≤ Kc * a ^ 2 ∧ -(a / 16) ≤ z.re ∧ z ≠ 0 := by
  have hρa : 0 < ρ * a := mul_pos hρ0 ha
  have ha0' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha2 : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero ha0'
  set b := z / (2 * (a : ℂ)) with hbdef
  have hzb : 2 * (a : ℂ) * b = z := by rw [hbdef]; field_simp
  have hn2a : ‖2 * (a : ℂ)‖ = 2 * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
  have hbn : ‖b‖ = ρ / 2 := by
    rw [hbdef, norm_div, hz, hn2a, mul_div_mul_right _ _ ha.ne']
  have hbre : -(ρ / 2) ≤ b.re := by
    have h1 := Complex.abs_re_le_norm b
    rw [hbn] at h1
    exact (abs_le.mp h1).1
  have hbΩ : b ∈ lowAnnulus ρ (3 / 2) :=
    ⟨by linarith, by rw [hbn]; linarith, by rw [hbn]; linarith⟩
  have hbd : b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) := by
    rintro (hb | hb) <;> rw [mem_ball, dist_eq_norm] at hb
    · have h1 := norm_sub_norm_le (1 : ℂ) b
      rw [norm_sub_rev] at h1
      norm_num at h1
      linarith
    · have h1 := norm_sub_norm_le (1 / 2 : ℂ) b
      rw [norm_sub_rev] at h1
      norm_num at h1
      linarith
  have h := hinv b hbΩ hbd
  rw [hzb] at h
  refine ⟨h.1, h.2, ?_, ?_⟩
  · have h1 := Complex.abs_re_le_norm z
    rw [hz] at h1
    have h2 := (abs_le.mp h1).1
    nlinarith
  · intro h0
    rw [h0, norm_zero] at hz
    linarith

set_option maxHeartbeats 4000000 in
/-- **The fixed-low Birman–Schwinger inverse on the compact scaled set** of Corollary
`burncompactv4:rows`: for `0 < ρ ≤ 1/32`, `0 < γ < ρ/16` and `B > 1`, for all large `β`,
`I - S_{aζ}` is invertible with `‖(I - S_{aζ})⁻¹‖ ≤ Ka²` for `|Re ζ| ≤ 2γ`,
`ρ/8 ≤ |ζ| ≤ B + 1`. -/
theorem lowv4_compact_inverse_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν μ₀ ρ B γ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀)
    (hμ₀s : μ₀ ≤ (1 - ν) / 400) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hB : 1 < B) (hγ0 : 0 < γ)
    (hγρ : γ < ρ / 16) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        ∀ ζ : ℂ, -(2 * γ) ≤ ζ.re → ζ.re ≤ 2 * γ → ρ / 8 ≤ ‖ζ‖ → ‖ζ‖ ≤ B + 1 →
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ ((mZero K K' β ν).2.2.2.1 * ζ)) (Φ ((mZero K K' β ν).2.2.2.1 * ζ))) ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ ((mZero K K' β ν).2.2.2.1 * ζ)) (Φ ((mZero K K' β ν).2.2.2.1 * ζ)))‖ ≤
            Kc * (mZero K K' β ν).2.2.2.1 ^ 2 := by
  obtain ⟨β₀, Kc, hKc, h⟩ := lowv4_annulus_inverse_family hF hν1 hν2 hμ₀ hμ₀s
    (ρ := ρ / 8) (B := B + 1) (by positivity) (by linarith) (by linarith)
  refine ⟨β₀, Kc, hKc, fun β hβ => ?_⟩
  obtain ⟨ha, P, Γ, Φ, h1, h2, h3, hF', h4, h5, hinv, -⟩ := h β hβ
  exact ⟨ha, P, Γ, Φ, h1, h2, h3, hF', h4, h5, fun ζ hre1 hre2 hn1 hn2 =>
    compact_from_annulus (a := (mZero K K' β ν).2.2.2.1) hρ0 hρ1 hγρ
      (fun z => schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) hinv ζ hre1 hre2 hn1 hn2⟩

set_option maxHeartbeats 4000000 in
/-- **The central circle** of Theorem `centralv4:two`: for `0 < ρ ≤ 1/32`, for all large `β`,
on `|z| = ρa` the operator `I - S_z` is invertible with `‖(I - S_z)⁻¹‖ ≤ Ka²`, and `z` is not an
eigenvalue of the coupled operator `𝓛` (so the circle lies in its resolvent set). -/
theorem lowv4_central_circle_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ ρ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        ∀ z ∈ sphere (0 : ℂ) (ρ * (mZero K K' β ν).2.2.2.1),
          z ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith))) ∧
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z))‖ ≤
            Kc * (mZero K K' β ν).2.2.2.1 ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, Kc, hKc, h⟩ := lowv4_annulus_inverse_family hF hν1 hν2 hμ₀ hμ₀s
    (ρ := ρ) (B := 3 / 2) hρ0 (by linarith) le_rfl
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  refine ⟨max β₁ β₃, Kc, hKc, fun β hβ => ?_⟩
  have hβ₁ : β₁ ≤ β := le_of_max_le_left hβ
  have hβ₃ : β₃ ≤ β := le_of_max_le_right hβ
  obtain ⟨ha, P, Γ, Φ, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hinv, -⟩ := h β hβ₁
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, -, -⟩ := hfuel β hβ₃ ν hνI
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [hPE, hPμ]
  refine ⟨ha, P, Γ, Φ, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, fun z hz => ?_⟩
  rw [mem_sphere_zero_iff_norm] at hz
  obtain ⟨hu, hbd', hzre, hz0⟩ := circle_from_annulus (a := (mZero K K' β ν).2.2.2.1) ha hρ0 hρ1
    (fun z => schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) hinv z hz
  refine ⟨?_, hu, hbd'⟩
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha (by linarith) hz0
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le H P.Vm hVm hzre hz0
  intro w hw
  by_contra hw0
  obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
    (P.Sr hν0) P.ME (P.hβ hν0) (P.hγ hν0) (P.hρ hν0) z (Γ z) (Φ z) (HΓ.mem z hzΓ)
    (HΓ.right z hzΓ) (HΓ.left z hzΓ) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) hzΦ).mp ⟨w, hw0, hw⟩
  apply hg0
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hSg, sub_self,
    map_zero]

end FamilyCor

end ThermoBlowup
