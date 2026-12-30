/-
Copyright (c) 2026. All rights reserved.

# Theorem `lowv4:theorem` for the constructed family, unconditionally on the low annulus

The reduction estimate `lowv4:reduction` is verified for the constructed family on the low
annulus `Ω(ρ, B) = {b : Re b > -1/32, ρ/4 < |b| < B}` in the variable `b = z/(2a)`, for every
fixed `0 < ρ ≤ 1` and `B ≥ 3/2` (`family_reduction_at`: the hypotheses `BlockHyp` of the block
estimate are checked from the profile facts and the scale data, the tails from the profile mass).
In `z = 2ab` this region contains the paper's annulus `A_{ρ,B}` (with `c_strip = 1/32`).
Theorem `lowv4:theorem` with Corollary `lowv4:coupled-spectrum` follows without hypotheses
(`lowv4_annulus_family`); the frame region `B(3/4, 1/2)` is a special case (`lowv4_frame_family`).
-/
import ThermoBlowup.RedFamily

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section Frame

lemma frameBall_center : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring

lemma frameBall_re {b : ℂ} (hb : b ∈ ball (3 / 4 : ℂ) (1 / 2)) : 1 / 4 < b.re := by
  rw [mem_ball, dist_eq_norm, frameBall_center] at hb
  have h := Complex.abs_re_le_norm (b - ((3 / 4 : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at h
  have := (abs_lt.mp (lt_of_le_of_lt h hb)).1
  linarith

lemma frameBall_norm {b : ℂ} (hb : b ∈ ball (3 / 4 : ℂ) (1 / 2)) : ‖b‖ ≤ 5 / 4 := by
  rw [mem_ball, dist_eq_norm] at hb
  have h1 : ‖b‖ ≤ ‖b - 3 / 4‖ + ‖(3 / 4 : ℂ)‖ := by
    calc ‖b‖ = ‖(b - 3 / 4) + 3 / 4‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  linarith

/-- The frame region `Ω = B(3/4, 1/2)`. -/
lemma frameBall_facts :
    IsOpen (ball (3 / 4 : ℂ) (1 / 2)) ∧ IsCompact (closure (ball (3 / 4 : ℂ) (1 / 2))) ∧
      (∀ b ∈ closure (ball (3 / 4 : ℂ) (1 / 2)), b ≠ 0) ∧
      (∀ b ∈ ball (3 / 4 : ℂ) (1 / 2), -(1 / 32) ≤ b.re) ∧
      closedBall (1 : ℂ) (1 / 8) ⊆ ball (3 / 4 : ℂ) (1 / 2) ∧
      closedBall (1 / 2 : ℂ) (1 / 8) ⊆ ball (3 / 4 : ℂ) (1 / 2) := by
  have hcl : closure (ball (3 / 4 : ℂ) (1 / 2)) = closedBall (3 / 4 : ℂ) (1 / 2) :=
    closure_ball _ (by norm_num)
  refine ⟨isOpen_ball, by rw [hcl]; exact isCompact_closedBall _ _, ?_, ?_, ?_, ?_⟩
  · intro b hb h0
    rw [hcl, h0, mem_closedBall, dist_eq_norm] at hb
    norm_num at hb
  · intro b hb
    have := frameBall_re hb
    linarith
  · intro b hb
    rw [mem_closedBall] at hb
    rw [mem_ball]
    have h := dist_triangle b 1 (3 / 4)
    have h1 : dist (1 : ℂ) (3 / 4) = 1 / 4 := by rw [dist_eq_norm]; norm_num
    linarith
  · intro b hb
    rw [mem_closedBall] at hb
    rw [mem_ball]
    have h := dist_triangle b (1 / 2) (3 / 4)
    have h1 : dist (1 / 2 : ℂ) (3 / 4) = 1 / 4 := by rw [dist_eq_norm]; norm_num
    linarith

lemma frameBall_closed_ne {b : ℂ} (hb : b ∈ closedBall (3 / 4 : ℂ) (1 / 2)) :
    b ≠ 0 ∧ -1 < b.re := by
  rw [mem_closedBall, dist_eq_norm] at hb
  refine ⟨fun h0 => by rw [h0] at hb; norm_num at hb, ?_⟩
  rw [frameBall_center] at hb
  have h := Complex.abs_re_le_norm (b - ((3 / 4 : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at h
  have := (abs_le.mp (h.trans hb)).1
  linarith

lemma scaled_re (a : ℝ) (b : ℂ) : (2 * (a : ℂ) * b).re = 2 * a * b.re := by
  simp [Complex.mul_re]

lemma scaled_norm {a : ℝ} (ha : 0 ≤ a) (b : ℂ) : ‖2 * (a : ℂ) * b‖ = 2 * a * ‖b‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  norm_num


/-- The open low annulus in the variable `b = z/(2a)`. -/
def lowAnnulus (ρ B : ℝ) : Set ℂ := {b : ℂ | -(1 / 32) < b.re ∧ ρ / 4 < ‖b‖ ∧ ‖b‖ < B}

/-- The closed low annulus. -/
def lowAnnulusCl (ρ B : ℝ) : Set ℂ := {b : ℂ | -(1 / 32) ≤ b.re ∧ ρ / 4 ≤ ‖b‖ ∧ ‖b‖ ≤ B}

lemma lowAnnulus_subset (ρ B : ℝ) : lowAnnulus ρ B ⊆ lowAnnulusCl ρ B :=
  fun _ hb => ⟨hb.1.le, hb.2.1.le, hb.2.2.le⟩

lemma isOpen_lowAnnulus (ρ B : ℝ) : IsOpen (lowAnnulus ρ B) := by
  show IsOpen ({b : ℂ | -(1 / 32) < b.re} ∩ ({b : ℂ | ρ / 4 < ‖b‖} ∩ {b : ℂ | ‖b‖ < B}))
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

lemma isClosed_lowAnnulusCl (ρ B : ℝ) : IsClosed (lowAnnulusCl ρ B) := by
  show IsClosed ({b : ℂ | -(1 / 32) ≤ b.re} ∩ ({b : ℂ | ρ / 4 ≤ ‖b‖} ∩ {b : ℂ | ‖b‖ ≤ B}))
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))

lemma isCompact_lowAnnulusCl (ρ B : ℝ) : IsCompact (lowAnnulusCl ρ B) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_lowAnnulusCl ρ B)
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := B)).subset fun b hb => by
      rw [mem_closedBall, dist_zero_right]; exact hb.2.2)

lemma lowAnnulusCl_ne {ρ B : ℝ} (hρ : 0 < ρ) {b : ℂ} (hb : b ∈ lowAnnulusCl ρ B) : b ≠ 0 := by
  intro h0
  have := hb.2.1
  rw [h0, norm_zero] at this
  linarith

lemma closedBall_bounds {c b : ℂ} {r : ℝ} (hb : b ∈ closedBall c r) :
    c.re - r ≤ b.re ∧ ‖c‖ - r ≤ ‖b‖ ∧ ‖b‖ ≤ ‖c‖ + r := by
  rw [mem_closedBall, dist_eq_norm] at hb
  have h1 := Complex.abs_re_le_norm (b - c)
  rw [Complex.sub_re] at h1
  have h2 := norm_sub_norm_le b c
  have h3 := norm_sub_norm_le c b
  rw [norm_sub_rev c b] at h3
  exact ⟨by linarith [(abs_le.mp (h1.trans hb)).1], by linarith, by linarith⟩

/-- The low annulus `Ω(ρ, B)` satisfies the region hypotheses of the uniform count. -/
lemma lowAnnulus_facts {ρ B : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B) :
    IsOpen (lowAnnulus ρ B) ∧ IsCompact (closure (lowAnnulus ρ B)) ∧
      (∀ b ∈ closure (lowAnnulus ρ B), b ≠ 0) ∧
      (∀ b ∈ lowAnnulus ρ B, -(1 / 32) ≤ b.re) ∧
      closedBall (1 : ℂ) (1 / 8) ⊆ lowAnnulus ρ B ∧
      closedBall (1 / 2 : ℂ) (1 / 8) ⊆ lowAnnulus ρ B := by
  have hcl : closure (lowAnnulus ρ B) ⊆ lowAnnulusCl ρ B :=
    closure_minimal (lowAnnulus_subset ρ B) (isClosed_lowAnnulusCl ρ B)
  refine ⟨isOpen_lowAnnulus ρ B,
    (isCompact_lowAnnulusCl ρ B).of_isClosed_subset isClosed_closure hcl,
    fun b hb => lowAnnulusCl_ne hρ0 (hcl hb), fun b hb => hb.1.le, ?_, ?_⟩
  · intro b hb
    obtain ⟨h1, h2, h3⟩ := closedBall_bounds hb
    have e1 : (1 : ℂ).re = 1 := by norm_num
    have e2 : ‖(1 : ℂ)‖ = 1 := by norm_num
    rw [e1] at h1
    rw [e2] at h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro b hb
    obtain ⟨h1, h2, h3⟩ := closedBall_bounds hb
    have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have e2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [e1] at h1
    rw [e2] at h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩

lemma frameBall_subset_lowAnnulus {b : ℂ} (hb : b ∈ ball (3 / 4 : ℂ) (1 / 2)) :
    b ∈ lowAnnulus 1 (3 / 2) := by
  have h1 := frameBall_re hb
  have h2 := frameBall_norm hb
  have h3 := Complex.re_le_norm b
  exact ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 8000000 in
/-- **The reduction estimate at a matching zero**: from the profile facts, the resolvent
families, the fuel norm and adjoint point bounds, the local outer estimates on the closed low
annulus, the scale data of the family and the error bounds for the scales, `lowv4:reduction`
holds on the low annulus `Ω(ρ, B)` with error `≤ a⁻³` (`red_opnorm_L1` with the hypotheses
`BlockHyp` checked from the family; `M` bounds the outer data and satisfies `Mρ ≥ 2`, `M ≥ 2B`). -/
theorem family_reduction_at {K K' : ℝ → ℝ → ℝ} {β ν μ₀ ρ B : ℝ} {y : V5} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hμ₀1 : μ₀ ≤ 1) (ha : 0 < y.2.2.2.1) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y) (hPμ0 : Pr.μ ∈ Icc 0 μ₀)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPFb : ∀ x, Pr.F x ≤ 100 * ν * Pstar y.2.2.2.1 ^ 2)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf) {M M₀ : ℝ} (hM₀1 : 1 ≤ M₀) (hM₀M : M₀ ≤ M)
    (haM : 8 * M ≤ y.2.2.2.1) (hMρ : 2 ≤ M * ρ) (hMB : 2 * B ≤ M)
    (hzΦ : ∀ z : ℂ, -(y.2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(y.2.2.2.1 / 16) ≤ z.re → y.2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖)
    {ξm KN C : ℝ}
    (hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(y.2.2.2.1 / 16) ≤ z.re → y.2.2.2.1 ≤ M * ‖z‖ → ‖Φ z‖ ≤ asmP K K' β ν y ξm)
    (hout : ∀ b ∈ lowAnnulusCl ρ B, ∀ μ ∈ Icc 0 μ₀,
      (∀ x, 1 / 2 ≤ x → serSol ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x ≠ 0 ∧
        serSol 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x ≠ 0 ∧
        ‖serSol1 ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x /
          serSol ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x‖ ≤ M₀ ∧
        ‖serSol1 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x /
          serSol 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x‖ ≤ M₀) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((y.2.2.2.1 * x : ℝ) : ℂ) * gm1 x =
          (2 * y.2.2.2.1 * b - y.2.2.2.1) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 y.2.2.2.1 (2 * y.2.2.2.1 * b - y.2.2.2.1) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((y.2.2.2.1 * x : ℝ) : ℂ)‖ ≤ M₀))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (Fa : AsmFacts K K' β ν y) (hPs0 : 0 < asmP K K' β ν y ξm) (ha64 : 64 ≤ y.2.2.2.1)
    (hPstar : Pstar y.2.2.2.1 ≤ 2 * asmP K K' β ν y ξm)
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) →
      |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤
        C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm ∧
      |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤
        C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm)
    (hhot : ∀ η ∈ Icc 0 (asmP K K' β ν y ξm),
      1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η)
    (hc0 : innerC0 - asmP K K' β ν y ξm < -(KN * Real.log (asmP K K' β ν y ξm)))
    (htail : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN *
        Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(13 : ℝ)))
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν y ξm)) - innerC0) /
        asmP K K' β ν y ξm),
      Real.exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-(12 * M + 30)))
    (hKN0 : 0 < KN) (hlog1 : 1 ≤ Real.log (asmP K K' β ν y ξm))
    (hwin : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      4 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      8 * (M + y.2.2.2.1) * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      18 * y.2.2.2.1 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      3 * C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm ≤ 1 / 4 ∧
      2 * Real.exp y.2.2.2.1 * (1 / asmP K K' β ν y ξm ^ 13) ≤ 1 ∧
      (KN + 96) * Real.log (asmP K K' β ν y ξm) + 1 ≤ asmP K K' β ν y ξm ∧
      1 ≤ asmP K K' β ν y ξm ∧ M * Cf ≤ asmP K K' β ν y ξm ∧
      Real.exp (-((12 * M + 30) * Real.log (asmP K K' β ν y ξm))) ≤
        1 / asmP K K' β ν y ξm ^ 13 * Real.exp (-((4 * M + 5) * y.2.2.2.1 + 13)) /
          (2 * (1 + M + 2 * y.2.2.2.1) ^ 2))
    (hfin : blockErr y.2.2.2.1 (asmP K K' β ν y ξm) innerC0
        ((KN + 96) * Real.log (asmP K K' β ν y ξm)) (3 * C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm)
        M (1 / 2) (1 / 9) (1 / asmP K K' β ν y ξm ^ 13) +
      2 * tailErrL1 y.2.2.2.1 M (10 * Pstar y.2.2.2.1) (ν * asmP K K' β ν y ξm ^ 2 * (1 / 2))
        (asmP K K' β ν y ξm) Cf (1 / asmP K K' β ν y ξm ^ 12)
        ((KN + 96) * Real.log (asmP K K' β ν y ξm) - 1) ≤
      1 / y.2.2.2.1 ^ 3) :
    ∀ b ∈ lowAnnulus ρ B,
      ‖conjU (gaugeU (a := y.2.2.2.1) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ (2 * y.2.2.2.1 * b))
            (Φ (2 * y.2.2.2.1 * b))) -
        thresholdOp - cOut y.2.2.2.1 ν Pr.μ (2 * y.2.2.2.1 * b) • (innerSL ℂ vL).smulRight uL‖ ≤
        1 / y.2.2.2.1 ^ 3 := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hZ21, hc0Z, h4Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1, -, hcoldε⟩ := hwin
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  set Ps := asmP K K' β ν y ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  have hPstar0 : 0 ≤ Pstar y.2.2.2.1 := Fa.Pb_pos.le
  -- the window
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := by
    intro η hη
    have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith [hη.1])
        hPs0.le
      linarith
    linarith
  have hε0 : 0 ≤ C * y.2.2.2.1 ^ 6 / Ps := by
    have := hδ14
    have h3 : 3 * C * y.2.2.2.1 ^ 6 / Ps = 3 * (C * y.2.2.2.1 ^ 6 / Ps) := by ring
    by_contra hneg
    push_neg at hneg
    -- if `C a⁶/P < 0` the relative bounds fail at `η = 0`
    have h0 := (hrel 0 (by rw [abs_zero]; positivity)).1
    linarith [abs_nonneg (momQ K K' β ν y Ps 0 / innerQ 0 - 1)]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * y.2.2.2.1 ^ 6 / Ps = 3 * (C * y.2.2.2.1 ^ 6 / Ps) := by ring
  have hε1 : C * y.2.2.2.1 ^ 6 / Ps ≤ 1 := by linarith
  have hεδ : 3 * (C * y.2.2.2.1 ^ 6 / Ps) ≤ 3 * C * y.2.2.2.1 ^ 6 / Ps := le_of_eq h3e.symm
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0
    rw [hPF]
    unfold profE asmR
    rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  intro b hb
  have hbc : b ∈ lowAnnulusCl ρ B := lowAnnulus_subset ρ B hb
  obtain ⟨hbre, hbρ, hbB⟩ := hb
  have hzre : -(y.2.2.2.1 / 16) ≤ (2 * (y.2.2.2.1 : ℂ) * b).re := by
    rw [scaled_re]; nlinarith
  have hzM : y.2.2.2.1 ≤ M * ‖2 * (y.2.2.2.1 : ℂ) * b‖ := by
    rw [scaled_norm ha.le]
    have h1 : M * (ρ / 4) ≤ M * ‖b‖ := mul_le_mul_of_nonneg_left hbρ.le (by linarith)
    nlinarith
  have hzn : ‖2 * (y.2.2.2.1 : ℂ) * b‖ ≤ M * y.2.2.2.1 := by
    rw [scaled_norm ha.le]; nlinarith
  have hzpos : 0 < ‖2 * (y.2.2.2.1 : ℂ) * b‖ := by
    by_contra hneg
    push_neg at hneg
    have : M * ‖2 * (y.2.2.2.1 : ℂ) * b‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    linarith
  have hz0 : 2 * (y.2.2.2.1 : ℂ) * b ≠ 0 := norm_pos_iff.mp hzpos
  have hzΓ : 2 * (y.2.2.2.1 : ℂ) * b ∈ nonEig (ouGenLin ha) :=
    mem_nonEig_ouGenLin ha (by linarith) hz0
  have hzΓ' : (starRingEnd ℂ) (2 * (y.2.2.2.1 : ℂ) * b) ∈ nonEig (ouGenLin ha) := by
    refine mem_nonEig_ouGenLin ha (by rw [Complex.conj_re]; linarith) fun h => ?_
    have := congrArg norm h
    rw [Complex.norm_conj, norm_zero] at this
    linarith
  have hzΦ' := hzΦ _ (by linarith) hz0
  obtain ⟨hV, gm, gm1, gm2, hm, hm1, hgode, hgnz, hrec, hgU⟩ := hout b hbc Pr.μ hPμ0
  have B : BlockHyp y.2.2.2.1 ν Pr.μ Ps innerC0 Z (3 * C * y.2.2.2.1 ^ 6 / Ps) M (1 / 2) (1 / 9)
      (1 / Ps ^ 13) (2 * (y.2.2.2.1 : ℂ) * b) Pr.E Pr.F := by
    refine ⟨ha64, hM1, haM, hν1, hν2, hPμ0.1, hPμ0.2.trans hμ₀1, hzre, hzn, hP1, hZ21, hc0Z,
      h4Z, hLPw, hτP, by rw [h3e]; linarith, hδ14, hPEc, Pr.hE0, by norm_num, ?_, hPFc, Pr.hF0,
      ?_, ?_,
      by norm_num, ?_, by positivity, hεEa, ?_, ?_⟩
    · intro x; rw [hPE]; exact family_hEb hν0 hmax x
    · rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) (by linarith)
    · exact family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
    · rw [hPE]; exact family_hmass hPs0 (by linarith) (by positivity) hZ1P hhot
    · rw [hPE]; exact family_hcold hPs0 (by linarith) hcold hcoldε
    · intro x hx'
      obtain ⟨h1, h2, h3, -⟩ := hV x (le_trans hxc hx'.1)
      exact ⟨h1, h2, h3.trans hM₀M⟩
  have hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ 10 * Pstar y.2.2.2.1 := fun x _ =>
    family_hρ hν0 hPstar0 hPFb x
  have hmainb := red_opnorm_L1 Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ' B (hΦP _ hzΦ' hz0 hzre hzM)
    hzM (fun x hx' => by
      obtain ⟨h1, h2, h3, h4⟩ := hV x hx'.1
      exact ⟨h1, h2, h3.trans hM₀M, h4.trans hM₀M⟩)
    hm hm1 hgode hgnz (fun x hx => (hgU x hx).trans hM₀M) hrec
    (Z₁ := Z - 1) (by linarith) (by linarith) hρ hTi hT hCf0
    (hΦadj _ hzΦ' hz0 hzre hzM)
  exact hmainb.trans hfin

set_option maxHeartbeats 16000000 in
/-- **Theorem `lowv4:theorem` and Corollary `lowv4:coupled-spectrum` for the constructed
family, unconditionally on the low annulus `Ω(ρ, B)`** (`0 < ρ ≤ 1`, `B ≥ 3/2` fixed; in
`z = 2ab` the region `Re z > -a/16`, `ρa/2 < |z| < 2Ba` contains the paper's `A_{ρ,B}`): for a
cold family, fixed
`ν ∈ [1/2, 1)` and `0 < μ₀ ≤ (1 - ν)/400`, for all large `β`, with the coupled profile `P`, the
thermal, fuel and coupled resolvent families `Γ`, `Φ`, `R`, and the inner-scaling unitary
`U : X → L²(ℝ)` of the maximum scale `P_s = (2 max e^w/ν)^{1/2}` about the inner center `c₀`:
the reduction estimate `lowv4:reduction` holds on `Ω` with error `≤ a⁻³`,
`‖US_{2ab}U⁻¹ - S₀ - c_out(2ab)u⟨v,·⟩‖ ≤ a⁻³`, and consequently, about `2ap` (`p = 1, 1/2`), the
circle of radius `a/8` lies in the resolvent set of `𝓛`, the disc contains exactly one eigenvalue
`z_p`, real and positive, `|z_p/(2a) - p| ≤ K(a⁻¹ + μ)`, and the Riesz projection has rank one. -/
theorem lowv4_annulus_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ ρ B : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        (∀ b ∈ lowAnnulus ρ B,
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME
                (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
              (innerSL ℂ vL).smulRight uL‖ ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3) ∧
        ∀ p : ℂ, p = 1 ∨ p = 1 / 2 →
            sphere (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8) ⊆
              nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith))) ∧
            (∃ z₀ ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
              (∃ w : (ouDomain ha).prod (ouDomain ha),
                (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                  (P.Rm (ν := ν) (by linarith)) w = z₀ • (w : Lp ℂ 2 (ouMeasure
                    (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
              (z₀.im = 0 ∧ 0 < z₀.re) ∧
              ‖z₀ / (2 * (mZero K K' β ν).2.2.2.1) - p‖ ≤
                Kc * (1 / (mZero K K' β ν).2.2.2.1 + P.μ) ∧
              ∀ z ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
                (∃ w : (ouDomain ha).prod (ouDomain ha),
                  (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                  coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                    (P.Rm (ν := ν) (by linarith)) w = z • (w : Lp ℂ 2 (ouMeasure
                      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) →
                z = z₀) ∧
            Module.finrank ℂ (LinearMap.range (rieszP R (2 * (mZero K K' β ν).2.2.2.1 * p)
              ((mZero K K' β ν).2.2.2.1 / 8) :
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hμ₀1 : μ₀ ≤ 1 := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1 hB
  obtain ⟨β₁, Kc, hKc, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ B) (isCompact_lowAnnulusCl ρ B)
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M₀ (max (2 / ρ) (2 * B)) := ⟨_, rfl⟩
  have hM₀M : M₀ ≤ M := by rw [hM]; exact le_max_left _ _
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  have hM0 : 0 ≤ M := by linarith
  have hMρ : 2 ≤ M * ρ := by
    have : 2 / ρ ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hρ0] at this; linarith
  have hMB : 2 * B ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * M + 30) (by linarith)
  obtain ⟨C, hC, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 2 + 5 * M ^ 4 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  obtain ⟨L₀, hL₀1, herr⟩ := reduction_error_eventually M innerC0 C Cf (KN + 96) hM1
    (by linarith) hC.le hCf0
  refine ⟨max (max β₁ β₂) (max β₃ (Real.exp (max (max L₀ A₀) (8 * M + 64)))), Kc, hKc,
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max (max L₀ A₀) (8 * M + 64) ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨⟨hlL₀, hlA₀⟩, hlM⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, hrest⟩ :=
    hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, -, -, Fa, hPs0, hβP, ha5, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.log_le_log hβ0 hβP
  have hLP : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans hlL₀ hlogP
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haA : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haM : 8 * M ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  obtain ⟨hwin, hfin⟩ := herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν
    (10 * Pstar (mZero K K' β ν).2.2.2.1) hPs0 hLP ha64 ha3 hνI (by positivity) (by linarith)
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun z hz hz0 =>
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzM g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn' : (mZero K K' β ν).2.2.2.1 / M ≤ ‖z‖ := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hCf]
    exact fuel_const_le (by linarith) hM1 hzn' (norm_nonneg _) hPf' (norm_nonneg _) hr
  have hMCf : M * Cf ≤ asmP K K' β ν (mZero K K' β ν) ξm := hwin.2.2.2.2.2.2.2.2.2.1
  have hP1w : 1 ≤ asmP K K' β ν (mZero K K' β ν) ξm := hwin.2.2.2.2.2.2.2.2.1
  have hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ‖Φ z‖ ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
    intro z hzΦ' hz0 hzre hzM
    have h1 := fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ' hz0 hzre
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnum : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
        12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
          commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 13 * (1 + C₁) := by
      linarith
    have hinv : 1 / ‖z‖ ≤ M / (mZero K K' β ν).2.2.2.1 := by
      rw [div_le_div_iff₀ hzn ha]; linarith
    have hCfge : 1 + C₁ ≤ Cf := by
      have h1' : 1 ≤ 1 + C₁ := by linarith
      have h2' : 1 + C₁ ≤ (1 + C₁) ^ 4 := by
        calc 1 + C₁ = (1 + C₁) ^ 1 := (pow_one _).symm
          _ ≤ (1 + C₁) ^ 4 := pow_le_pow_right₀ h1' (by norm_num)
      have h3' : 0 ≤ 5 * M ^ 4 * C₁ ^ 4 := by positivity
      rw [hCf]; linarith
    have k1 : M * (1 + C₁) ≤ M * Cf := mul_le_mul_of_nonneg_left hCfge hM0
    have k0 : 0 ≤ M * Cf := by positivity
    have k2 : M * Cf * 64 ≤ M * Cf * (mZero K K' β ν).2.2.2.1 :=
      mul_le_mul_of_nonneg_left ha64 k0
    calc ‖Φ z‖ ≤ _ := h1
      _ = (‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
          12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖) * (1 / ‖z‖) := by ring
      _ ≤ (13 * (1 + C₁)) * (M / (mZero K K' β ν).2.2.2.1) :=
          mul_le_mul hnum hinv (by positivity) (by positivity)
      _ ≤ M * Cf := by
          rw [mul_div_assoc', div_le_iff₀ ha]
          nlinarith
      _ ≤ _ := hMCf
  have htail13 := htail.trans
    (Real.rpow_le_rpow_of_exponent_le (z := -(13 : ℝ)) hP1w (by linarith))
  have hred := family_reduction_at hν1 hν2 hμ₀1 ha Pr hPE hPμ0 hPF hPEc hPFc hPFb HΓ HΦ hCf0
    hM₀1 hM₀M haM hMρ hMB hzΦ hΦadj hΦP (hout _ haA) hmax Fa hPs0 ha64 hPstar hrel hhot hc0
    htail13 hcold hKN0 (le_trans hL₀1 hLP) hwin hfin
  exact ⟨ha, Pr, Γ, Φ, R, _, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, rfl⟩, hred,
    hrest _ _ hred le_rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The frame region** `Ω = B(3/4, 1/2)` as the special case `ρ = 1`, `B = 3/2` of
`lowv4_annulus_family`. -/
theorem lowv4_frame_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400) :
    ∃ β₀ Kc : ℝ, 0 < Kc ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧ P.μ ∈ Icc 0 μ₀ ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        (∀ b ∈ ball (3 / 4 : ℂ) (1 / 2),
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME
                (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
              (innerSL ℂ vL).smulRight uL‖ ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3) ∧
        ∀ p : ℂ, p = 1 ∨ p = 1 / 2 →
            sphere (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8) ⊆
              nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith))) ∧
            (∃ z₀ ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
              (∃ w : (ouDomain ha).prod (ouDomain ha),
                (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                  (P.Rm (ν := ν) (by linarith)) w = z₀ • (w : Lp ℂ 2 (ouMeasure
                    (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
              (z₀.im = 0 ∧ 0 < z₀.re) ∧
              ‖z₀ / (2 * (mZero K K' β ν).2.2.2.1) - p‖ ≤
                Kc * (1 / (mZero K K' β ν).2.2.2.1 + P.μ) ∧
              ∀ z ∈ ball (2 * (mZero K K' β ν).2.2.2.1 * p) ((mZero K K' β ν).2.2.2.1 / 8),
                (∃ w : (ouDomain ha).prod (ouDomain ha),
                  (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
                  coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                    (P.Rm (ν := ν) (by linarith)) w = z • (w : Lp ℂ 2 (ouMeasure
                      (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) →
                z = z₀) ∧
            Module.finrank ℂ (LinearMap.range (rieszP R (2 * (mZero K K' β ν).2.2.2.1 * p)
              ((mZero K K' β ν).2.2.2.1 / 8) :
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 := by
  obtain ⟨β₀, Kc, hKc, h⟩ := lowv4_annulus_family hF hν1 hν2 hμ₀ hμ₀s (ρ := 1) (B := 3 / 2)
    one_pos le_rfl (by norm_num)
  refine ⟨β₀, Kc, hKc, fun β hβ => ?_⟩
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, h1, h2, h3, h4, h5, h6, h7, h8, hred, h9⟩ := h β hβ
  exact ⟨ha, P, Γ, Φ, R, Ps, hPs, h1, h2, h3, h4, h5, h6, h7, h8,
    fun b hb => hred b (frameBall_subset_lowAnnulus hb), h9⟩

end Frame

end ThermoBlowup
