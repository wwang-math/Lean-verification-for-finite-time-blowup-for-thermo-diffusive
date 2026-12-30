/-
Copyright (c) 2026. All rights reserved.

# The fixed-low resolvent on the whole circle `|z| = ρa` from pointwise inputs

`fl_circle_core`: given, on the circle `|z| = ρa` (`0 < ρ ≤ 1/32`), the fixed-low column
`‖Φ_z√r‖ ≤ K₁/√P` and the Schur inverse `‖(I - S_z)⁻¹‖ ≤ K_ca²` (for `b = z/2a` in the low annulus
off the frame discs), together with the pocket-side data of `fl_resolvent_core`, every point of
the circle is a regular value of `𝓛` and
`‖R(z)‖ ≤ ((63 + 146C₁) + (5 + 2/ρ)K_ca²K₁((175 + 148C₁)a√(801Z) + 6√a + 2τ₁ + 128√(2a)(1 + C₁)))/|z|`.
This is the small-context core of `fixedlow_resolvent_family`.
-/
import ThermoBlowup.FLResolvent
import ThermoBlowup.FLPoly
import ThermoBlowup.RedFamilyFrame

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FLCircle

/-- A point of the circle `|z| = ρa` in the scaled variable `b = z/(2a)`. -/
lemma fl_circle_point {a ρ : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) {z : ℂ}
    (hzn : ‖z‖ = ρ * a) :
    ∃ b : ℂ, 2 * (a : ℂ) * b = z ∧ ‖b‖ = ρ / 2 ∧ b ∈ lowAnnulus ρ (3 / 2) ∧
      b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) := by
  have ha0' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨z / (2 * (a : ℂ)), by field_simp, ?_⟩
  set b := z / (2 * (a : ℂ)) with hbdef
  have hzb : 2 * (a : ℂ) * b = z := by rw [hbdef]; field_simp
  have hbn : ‖b‖ = ρ / 2 := by
    have h1 := scaled_norm ha.le b
    rw [hzb, hzn] at h1
    have h2 : a * (ρ - 2 * ‖b‖) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h ha.ne'
    · linarith
  have hbre : -(ρ / 2) ≤ b.re := by
    have := (abs_le.mp (Complex.abs_re_le_norm b)).1; linarith
  refine ⟨hbn, ⟨by linarith, by rw [hbn]; linarith, by rw [hbn]; linarith⟩, ?_⟩
  rintro (h | h)
  · rw [mem_ball, dist_eq_norm] at h
    have h3 := norm_sub_norm_le (1 : ℂ) b
    rw [norm_sub_rev, norm_one] at h3
    linarith
  · rw [mem_ball, dist_eq_norm] at h
    have h3 := norm_sub_norm_le (1 / 2 : ℂ) b
    rw [norm_sub_rev] at h3
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith

/-- `32a ≤ (K_N + 96)log P` from `a ≤ 3 log P`. -/
lemma fl_Za {a L KN : ℝ} (hKN0 : 0 < KN) (ha3 : a ≤ 3 * L) (ha : 0 ≤ a) :
    32 * a ≤ (KN + 96) * L := by
  have hL0 : 0 ≤ L := by linarith
  have := mul_nonneg hKN0.le hL0
  linarith

/-- The circle `|z| = ρa` lies above the pocket scale: `a²/P ≤ ρa`. -/
lemma fl_zlow {a Ps Z ρ M : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ) (hMρ : 2 ≤ M * ρ) (haM : 8 * M ≤ a)
    (hτP : 18 * a * Z ≤ Ps) (hZa : 32 * a ≤ Z) (hPs0 : 0 < Ps) : a ^ 2 / Ps ≤ ρ * a := by
  have hPa : 576 * a ^ 2 ≤ Ps := by
    have := mul_le_mul_of_nonneg_left hZa (show 0 ≤ 18 * a by positivity)
    nlinarith
  have hρa : 16 ≤ ρ * a := by
    have := mul_le_mul_of_nonneg_right haM hρ0.le
    nlinarith
  rw [div_le_iff₀ hPs0]
  have h1 : a ^ 2 ≤ Ps := by nlinarith [sq_nonneg a]
  have h2 : 1 * Ps ≤ (ρ * a) * Ps := mul_le_mul_of_nonneg_right (by linarith) hPs0.le
  linarith

set_option maxHeartbeats 4000000 in
/-- **The fixed-low resolvent on the circle `|z| = ρa`** from the column and Schur-inverse bounds
at its points and the pocket-side data (the core of Theorem `fixedlowv4:resolvent`). -/
theorem fl_circle_core (Pr : CoupledProfile) {a ν : ℝ} (ha : 0 < a) (ha400 : 400 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
      Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {Fd : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)} {μc : ℝ}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK μc Fd hvec) (hμc : μc = Pr.μ) (hVm : Pr.Vm.f = V)
    {C₁ : ℝ} (hC₁ : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁)
    {φ φ₁ : ℝ → ℝ}
    (hFd : ((Fd : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (φ x : ℂ))
    (hFform : formNormSq ha (Fd : Lp ℂ 2 (ouMeasure a)) = ∫ x in Ioi 0, ouW a x * φ₁ x ^ 2)
    {β η Cg Ps Z K₁ Kc ρ : ℝ} (hβ0 : 0 < β) (hPs0 : 0 < Ps) (hPβ : Ps ≤ 2 * (a + 4) * β)
    (hcl1 : ∫ x in Ioi 0, ouW a x * (φ x - β * ν) ^ 2 ≤ (β * ν * η) ^ 2)
    (hcl2 : ∫ x in Ioi 0, ouW a x * φ₁ x ^ 2 ≤ (β * ν * η) ^ 2)
    (hη0 : 0 ≤ η) (hη : η ≤ hermC a 0 / 2) (hηP : η ^ 2 * Ps ≤ 2 * Cg ^ 2 * a ^ 16)
    (hEφ : ∫ x in Ioi 0, ouW a x * (Pr.E x * φ x) = ν * (2 * a * hermC a 0 ^ 2))
    (hSi : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2) (Ioi 0))
    (hS : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ 1 + 800 * Z * Ps)
    (hmi : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 * ouW a x = 2 * a * hermC a 0 ^ 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hzlow : a ^ 2 / Ps ≤ ρ * a)
    (hzΦ : ∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 → z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hcol : ∀ b : ℂ, ‖b‖ = ρ / 2 →
      ‖(Φ (2 * a * b)).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
        K₁ / Real.sqrt Ps)
    (hinv : ∀ b ∈ lowAnnulus ρ (3 / 2), b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
      IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ (2 * a * b)) (Φ (2 * a * b))) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ (2 * a * b)) (Φ (2 * a * b)))‖ ≤
        Kc * a ^ 2)
    (hKc : 0 ≤ Kc) (hK₁0 : 0 ≤ K₁) (hPs1 : 1 ≤ Ps) (hZ1 : 1 ≤ Z) :
    ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
      ‖R z‖ ≤ ((63 + 146 * C₁) + (5 + 2 / ρ) * (Kc * a ^ 2) * K₁ *
        ((175 + 148 * C₁) * a * Real.sqrt (801 * Z) + 6 * Real.sqrt a +
          2 * (2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
            Real.sqrt (1 / 4 + 800 * Z * (2 * Cg ^ 2 * a ^ 16) * a))) +
          128 * Real.sqrt (2 * a) * (1 + C₁))) / ‖z‖ := by
  intro z hz
  have hzn : ‖z‖ = ρ * a := by simpa using hz
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hC₁
  obtain ⟨b, hzb, hbn, hbΩ, hbnot⟩ := fl_circle_point ha hρ0 hρ1 hzn
  obtain ⟨hu, hMw⟩ := hinv b hbΩ hbnot
  have hκ := hcol b hbn
  rw [hzb] at hu hMw hκ
  have hρa : 0 < ρ * a := mul_pos hρ0 ha
  have hzpos : 0 < ‖z‖ := by rw [hzn]; exact hρa
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzre16 : -(a / 16) ≤ z.re := by
    have := (abs_le.mp (Complex.abs_re_le_norm z)).1
    rw [hzn] at this
    nlinarith
  have hzs16 : ‖z‖ ≤ a / 16 := by rw [hzn]; nlinarith
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha (by linarith) hz0
  have hzΦ' := hzΦ z hzre16 hz0
  have hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    intro w hw
    by_contra hw0
    obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0)
      (Pr.Rm hν0) (Pr.Sr hν0) Pr.ME (Pr.hβ hν0) (Pr.hγ hν0) (Pr.hρ hν0) z (Γ z) (Φ z)
      (HΓ.mem z hzΓ) (HΓ.right z hzΓ) (HΓ.left z hzΓ) (HΦ.mem z hzΦ') (HΦ.right z hzΦ')
      hzΦ').mp ⟨w, hw0, hw⟩
    apply hg0
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hSg, sub_self,
      map_zero]
  have hbound := fl_resolvent_core Pr ha ha400 hν1 hν2 hν0 hPμ0 hPμ1 HΓ HΦ HR H hμc hVm
    hC₁ hFd hFform hβ0 hPs0 hPβ hcl1 hcl2 hη0 hη hηP hEφ (by linarith) hSi hS hmi hm
    (hzlow.trans hzn.symm.le) hzs16 hzre16 hρ0 hzn.symm.le hzR hzΦ' hu hMw hκ
  have hτ0 : 0 ≤ 2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
      Real.sqrt (1 / 4 + 800 * Z * (2 * Cg ^ 2 * a ^ 16) * a)) := by positivity
  have hMw0 : 0 ≤ Kc * a ^ 2 := by positivity
  have ha1 : 1 ≤ a := by linarith
  have hN1 := fl_cpNres_le ha1 hC₁0 hρ0 hK₁0 hPs1 hZ1 hMw0 hτ0
  exact ⟨hzR, hbound.trans (div_le_div_of_nonneg_right hN1 (norm_nonneg _))⟩

end FLCircle

end ThermoBlowup
