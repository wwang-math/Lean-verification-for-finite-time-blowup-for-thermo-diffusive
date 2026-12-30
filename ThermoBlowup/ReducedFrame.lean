/-
Copyright (c) 2026. All rights reserved.

# Proposition `uc8:Sj`: reduced resolvents at the frame roots

* `burn_central_family`: the central part `ΠC_rh` of the burning source;
* `burn_reduced_family`, `prepared_reduced_family`: the burning and the prepared bounds for
  `S_j = (λ_j − 𝓛)⁻¹(1 − Π_j)` and for the residue `Π_j`, `j ∈ {1, 2}`;
* `pinObs`: the pinned observation `‖Q_pV‖_{Y₀} + |ℓV|` and its algebra;
* `art_limit`: `(z − 𝒜)⁻¹ − Π_j/(z − λ_j) → S_jQ + Π/(λ_j + a)`;
* **`uc8_Sj_family`**: Proposition `uc8:Sj` (paper lines 27495–27545).
-/
import ThermoBlowup.BurnFrame
import ThermoBlowup.ExactCentral
import ThermoBlowup.ModesLaplace

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.HalfDisc

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.FimiRed

set_option maxHeartbeats 1000000 in
/-- **The central part of the burning source**: `‖ΠC_rh‖_{X²} + ‖ΠC_rh‖_{Y₀} ≤ N(a)‖h‖_X`,
`|ℓΠC_rh| ≤ N(a)P⁻¹‖h‖_X`, `Π = Π_s + Π_amp`. -/
theorem burn_central_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {M : ℝ}
    (hM : 0 ≤ M) : ∃ C d β₀ : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (h : HSpace (refA ν β)) (V : H2Space (refA ν β)),
        V = rieszP D.res 0 (refA ν β / 32) (R10.burnSource ν D.prof h) →
        ‖V‖ ≤ C * refA ν β ^ d * ‖h‖ ∧ R10.pairFormDomain D.ha V ∧
        R10.y0Norm D.ha D.prof (Dyn.refP ν β) M V ≤ C * refA ν β ^ d * ‖h‖ ∧
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V‖ ≤ C * refA ν β ^ d / Dyn.refP ν β * ‖h‖ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨Ca, Cm, Dm, Cp, _, _, hCa, hCm, hDm, hCp, _, _, β₁, h1⟩ := burnlowv4_theorem_family canonColdFamily
    (ν := ν) (ρ := 1 / 32) (M := M) (ω := ω) hν1 hν2 (by norm_num) le_rfl hM hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨Ca + Cm + Cp, Dm + 1, max β₁ βa, by positivity, by positivity, fun β hβ D h V hV => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨b1, ba⟩ := hβ
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨ha, Pr, R, lS, lA, pS, pA, hE, hμ, hF, HR, hS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, -⟩ :=
    h1 β b1
  have hop : D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 ha Pr hE hμ hF D
  have HR1 : IsResolventOn D.linOp (nonEig D.linOp) R := by rw [hop]; exact HR
  have hrad : 1 / 32 * refA ν β = refA ν β / 32 := by ring
  have hS1 : sphere (0 : ℂ) (refA ν β / 32) ⊆ nonEig D.linOp := by rw [hop, ← hrad]; exact hS
  have hr0 : 0 < refA ν β / 32 := by positivity
  have hbs : R10.burnSource (a := refA ν β) ν D.prof = R10.burnSource ν Pr :=
    burnSource_congr_profile ν (D.hE_eq.trans hE.symm)
  have hw' : ∀ x, 0 < x → profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profW'; simp only [hx.le, ↓reduceIte]
  have hh0 : 0 ≤ ‖h‖ := norm_nonneg h
  have p0 : 0 ≤ refA ν β ^ Dm := Real.rpow_nonneg ha0.le _
  have p1 : 1 ≤ refA ν β ^ Dm := Real.one_le_rpow ha1 hDm
  -- the bounds on the circle
  obtain ⟨k1, k2, k3, k4⟩ := obs_contour D hω (w' := profW' ν β) (P := Dyn.refP ν β) (M := M) (Φ := 1)
    (KN := Ca * ‖h‖) (KY := Cm * refA ν β ^ Dm * ‖h‖) (KP := Cp * refA ν β ^ Dm / Dyn.refP ν β * ‖h‖) hP0 hr0 hS1
    (φ := fun _ => 1) continuousOn_const (fun w _ => by rw [norm_one]) (R10.burnSource ν D.prof h)
    (fun z hz => by
      have hzU := hS1 hz
      have hz' : z ∈ sphere (0 : ℂ) (1 / 32 * refA ν β) := by rw [hrad]; exact hz
      obtain ⟨g1, g2, g3, g4⟩ := hT z hz' h
      have hval : D.res z (R10.burnSource ν D.prof h) = R z (R10.burnSource ν Pr h) := by
        rw [D.hres.eq_of_isResolventOn HR1 hzU, hbs]
        rfl
      rw [hval]
      refine ⟨?_, g2, ?_, ?_⟩
      · refine le_trans (b := Ca * refA ν β ^ (-(1 / 2 : ℝ)) * ‖h‖) g1 ?_
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCa.le
          (Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num))) hh0
      · exact (y0Norm_congr_profile D.ha (D.hE_eq.trans hE.symm) (Dyn.refP ν β) M _).trans_le g3
      · exact (le_of_eq (congrArg norm (pinX_congr D.ha ω (Dyn.refP ν β) hw' _))).trans g4)
  have hVe : ((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res (fun _ => 1) 0 (refA ν β / 32)) (R10.burnSource ν D.prof h) =
      V := by rw [hV]; rfl
  rw [hVe] at k1 k2 k3 k4
  have hpow : refA ν β ^ (Dm + 1) = refA ν β ^ Dm * refA ν β := by
    rw [Real.rpow_add ha0, Real.rpow_one]
  have hX : 0 ≤ refA ν β ^ Dm * refA ν β := mul_nonneg p0 ha0.le
  refine ⟨k1.trans ?_, k2, k3.trans ?_, k4.trans ?_⟩
  · rw [hpow]
    calc refA ν β / 32 * 1 * (Ca * ‖h‖) = Ca * (refA ν β / 32) * ‖h‖ := by ring
      _ ≤ (Ca + Cm + Cp) * (refA ν β ^ Dm * refA ν β) * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ?_ (by positivity) (by positivity)) hh0
          nlinarith
  · rw [hpow]
    calc 2 * (refA ν β / 32 * 1 * (Cm * refA ν β ^ Dm * ‖h‖)) =
          Cm * (refA ν β ^ Dm * refA ν β / 16) * ‖h‖ := by ring
      _ ≤ (Ca + Cm + Cp) * (refA ν β ^ Dm * refA ν β) * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ?_ (by positivity) (by positivity)) hh0
          linarith
  · rw [hpow]
    calc refA ν β / 32 * 1 * (Cp * refA ν β ^ Dm / Dyn.refP ν β * ‖h‖) =
          Cp * (refA ν β ^ Dm * refA ν β / 32) / Dyn.refP ν β * ‖h‖ := by ring
      _ ≤ (Ca + Cm + Cp) * (refA ν β ^ Dm * refA ν β) / Dyn.refP ν β * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul (by linarith) ?_ (by positivity) (by positivity)) hP0.le) hh0
          linarith

/-- The Cauchy kernel at the centre of the circle. -/
lemma kernel_centre {c : ℂ} {r : ℝ} (hr : 0 < r) : ContinuousOn (fun w => (w - c)⁻¹) (sphere c r) ∧
    ∀ w ∈ sphere c r, ‖(w - c)⁻¹‖ ≤ r⁻¹ := by
  constructor
  · refine (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h => ?_
    rw [mem_sphere_iff_norm, show w - c = 0 from h, norm_zero] at hw
    exact hr.ne hw
  · intro w hw
    rw [norm_inv, mem_sphere_iff_norm.mp hw]

set_option maxHeartbeats 1000000 in
/-- **The burning source under the reduced resolvent and the residue at a frame eigenvalue.** With
`S_j = (λ_j − 𝓛)⁻¹(1 − Π_j)` and `g = (1 − Π)C_rh`: `‖S_jg‖_{X²} + ‖S_jg‖_{Y₀} ≤ N(a)‖h‖`,
`|ℓS_jg| ≤ N(a)P⁻¹‖h‖`, and the same bounds for `Π_jg`. -/
theorem burn_reduced_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {lam : ModeIdx → ℝ → ℝ} (hn : NamedEigenvalues ν lam) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C d β₀ : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ∀ (h : HSpace (refA ν β)) (g V : H2Space (refA ν β)),
        g = (1 - rieszP D.res 0 (refA ν β / 32)) (R10.burnSource ν D.prof h) →
        (V = cauchyRes D.res (lam j β : ℂ) (refA ν β / 8) (lam j β : ℂ) g ∨
          V = rieszP D.res (lam j β : ℂ) (refA ν β / 8) g) →
        ‖V‖ ≤ C * refA ν β ^ d * ‖h‖ ∧ R10.pairFormDomain D.ha V ∧
        R10.y0Norm D.ha D.prof (Dyn.refP ν β) M V ≤ C * refA ν β ^ d * ‖h‖ ∧
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V‖ ≤ C * refA ν β ^ d / Dyn.refP ν β * ‖h‖ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C, d, β₁, hC, hd, h1⟩ := burn_circle_family hω hν1 hν2 hn hM
  obtain ⟨β₂, h2⟩ := frame_poles_family hνI hn 1
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨2 * C, d + 1, max (max β₁ β₂) βa, by positivity, by positivity, fun β hβ D j hj h g V hg hV => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ba⟩ := hβ
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hpole := ((h2 β b2).2.2.2.2 D).2 j hj
  have hcirc := (h1 β b1 D).2 j hj
  have hr0 : 0 < refA ν β / 8 := by positivity
  have hh0 : 0 ≤ ‖h‖ := norm_nonneg h
  have p0 : 0 ≤ refA ν β ^ d := Real.rpow_nonneg ha0.le _
  have hpow : refA ν β ^ (d + 1) = refA ν β ^ d * refA ν β := by rw [Real.rpow_add ha0, Real.rpow_one]
  -- a common estimate
  have key : ∀ {φ : ℂ → ℂ} {Φ : ℝ}, ContinuousOn φ (sphere (lam j β : ℂ) (refA ν β / 8)) →
      (∀ w ∈ sphere (lam j β : ℂ) (refA ν β / 8), ‖φ w‖ ≤ Φ) → 0 ≤ Φ → refA ν β / 8 * Φ ≤ refA ν β →
      V = ((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res φ (lam j β : ℂ) (refA ν β / 8)) g →
        ‖V‖ ≤ 2 * C * refA ν β ^ (d + 1) * ‖h‖ ∧ R10.pairFormDomain D.ha V ∧
        R10.y0Norm D.ha D.prof (Dyn.refP ν β) M V ≤ 2 * C * refA ν β ^ (d + 1) * ‖h‖ ∧
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V‖ ≤
          2 * C * refA ν β ^ (d + 1) / Dyn.refP ν β * ‖h‖ := by
    intro φ Φ hφ hΦ hΦ0 hrΦ hVe
    obtain ⟨k1, k2, k3, k4⟩ := obs_contour D hω (w' := profW' ν β) (P := Dyn.refP ν β) (M := M) hP0 hr0
      hpole.sphere_sub hφ hΦ g (fun z hz => (hcirc z hz).2 h _ (by rw [hg]))
    rw [← hVe] at k1 k2 k3 k4
    have hK : 0 ≤ C * refA ν β ^ d * ‖h‖ := mul_nonneg (mul_nonneg hC p0) hh0
    have hK' : 0 ≤ C * refA ν β ^ d / Dyn.refP ν β * ‖h‖ :=
      mul_nonneg (div_nonneg (mul_nonneg hC p0) hP0.le) hh0
    refine ⟨k1.trans ?_, k2, k3.trans ?_, k4.trans ?_⟩
    · refine (mul_le_mul_of_nonneg_right hrΦ hK).trans ?_
      rw [hpow]
      nlinarith [mul_nonneg ha0.le hK]
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrΦ hK) zero_le_two).trans (le_of_eq ?_)
      rw [hpow]; ring
    · refine (mul_le_mul_of_nonneg_right hrΦ hK').trans ?_
      have e : 2 * C * refA ν β ^ (d + 1) / Dyn.refP ν β * ‖h‖ =
          2 * (refA ν β * (C * refA ν β ^ d / Dyn.refP ν β * ‖h‖)) := by rw [hpow]; ring
      rw [e]
      linarith [mul_nonneg ha0.le hK']
  rcases hV with hV | hV
  · obtain ⟨m1, m2⟩ := kernel_centre (c := (lam j β : ℂ)) hr0
    refine key m1 m2 (by positivity) ?_ (by rw [hV, cauchyRes_eq])
    rw [mul_inv_cancel₀ hr0.ne']; exact ha1
  · exact key (φ := fun _ => 1) (Φ := 1) continuousOn_const (fun w _ => by rw [norm_one]) zero_le_one
      (by linarith) (by rw [hV]; rfl)

set_option maxHeartbeats 1000000 in
/-- **The prepared gain and the ambient bound on the circles about the named frame eigenvalues.** -/
theorem prepared_circle_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {lam : ModeIdx → ℝ → ℝ} (hn : NamedEigenvalues ν lam) {M H J Kg : ℝ} (hM : 0 ≤ M) (hH : 6 ≤ H) (hJ : 0 ≤ J)
    (hKg : 0 ≤ Kg) :
    ∃ C d β₀ : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      R10.pairFormDomain D.ha (refColAt ν β (refA ν β)) ∧
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ∀ w ∈ sphere (lam j β : ℂ) (refA ν β / 8),
        ‖D.res w‖ ≤ C * refA ν β ^ d ∧
        ∀ (G : ℝ) (g : H2Space (refA ν β)), R10.PreparedLow (Dyn.refP ν β) H J Kg G g →
          R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β)
              (refColAt ν β (refA ν β)) (D.res w g)) +
            ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (D.res w g)‖ ≤
          C * refA ν β ^ d / Dyn.refP ν β * G := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨δ, C, d, β₁, hδ, hδ64, hC, hd, hlow⟩ := low_observation hω hν1 hν2 hM hH hJ hKg
  have ht1 : Tendsto (fun β => lam .frame1 β / refA ν β) atTop (𝓝 1) := by
    have := hn.frame.asymp 1 (by simp)
    simpa only [frameLam, ↓reduceIte, Nat.cast_one] using this
  have ht2 : Tendsto (fun β => lam .frame2 β / refA ν β) atTop (𝓝 2) := by
    have := hn.frame.asymp 2 (by simp)
    have e : (2 : ℕ) ≠ 1 := by norm_num
    simpa only [frameLam, e, ↓reduceIte, Nat.cast_ofNat] using this
  obtain ⟨β₂, hβ₂⟩ := Metric.tendsto_atTop.mp ht1 δ hδ
  obtain ⟨β₃, hβ₃⟩ := Metric.tendsto_atTop.mp ht2 δ hδ
  refine ⟨C, d, max β₁ (max β₂ β₃), hC, hd, fun β hβ D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨b1, b2, b3⟩ := hβ
  obtain ⟨hFa, hlowD⟩ := hlow β b1 D
  have ha0 : 0 < refA ν β := D.ha
  have q1 : |lam .frame1 β / refA ν β - 1| < δ := by
    have := hβ₂ β b2; rwa [Real.dist_eq] at this
  have q2 : |lam .frame2 β / refA ν β - 2| < δ := by
    have := hβ₃ β b3; rwa [Real.dist_eq] at this
  have hac : (refA ν β : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hna : ‖(refA ν β : ℂ)‖ = refA ν β := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  refine ⟨hFa, fun j hj w hw => ?_⟩
  -- points of the circle in the scaled variable
  have hthick : ∃ ζ ∈ Metric.thickening δ (sphere (1 : ℂ) (1 / 8) ∪ sphere (2 : ℂ) (1 / 8)),
      w = (refA ν β : ℂ) * ζ := by
    rw [mem_sphere, dist_eq_norm] at hw
    have hcircle : ‖(w - (lam j β : ℂ)) / (refA ν β : ℂ)‖ = 1 / 8 := by
      rw [norm_div, hw, hna]
      field_simp
    refine ⟨w / (refA ν β : ℂ), ?_, by field_simp⟩
    rw [Metric.mem_thickening_iff]
    rcases hj with rfl | rfl
    · refine ⟨1 + (w - (lam .frame1 β : ℂ)) / (refA ν β : ℂ), Or.inl ?_, ?_⟩
      · rw [mem_sphere_iff_norm, add_sub_cancel_left]; exact hcircle
      · rw [dist_eq_norm]
        have e : w / (refA ν β : ℂ) - (1 + (w - (lam .frame1 β : ℂ)) / (refA ν β : ℂ)) =
            ((lam .frame1 β / refA ν β - 1 : ℝ) : ℂ) := by
          push_cast
          field_simp
          ring
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        exact q1
    · refine ⟨2 + (w - (lam .frame2 β : ℂ)) / (refA ν β : ℂ), Or.inr ?_, ?_⟩
      · rw [mem_sphere_iff_norm, add_sub_cancel_left]; exact hcircle
      · rw [dist_eq_norm]
        have e : w / (refA ν β : ℂ) - (2 + (w - (lam .frame2 β : ℂ)) / (refA ν β : ℂ)) =
            ((lam .frame2 β / refA ν β - 2 : ℝ) : ℂ) := by
          push_cast
          field_simp
          ring
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        exact q2
  obtain ⟨ζ, hζ, hwζ⟩ := hthick
  obtain ⟨-, h2, h3⟩ := hlowD ζ hζ
  rw [hwζ]
  exact ⟨h2, h3⟩

set_option maxHeartbeats 1000000 in
/-- **The reduced resolvent at a named frame eigenvalue**: `‖S_j‖ ≤ N(a)`,
`‖Q_pS_jg‖_{Y₀} + |ℓS_jg| ≤ N(a)P⁻¹‖g‖_𝒢`, and the same bounds for `Π_j`. -/
theorem prepared_reduced_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {lam : ModeIdx → ℝ → ℝ} (hn : NamedEigenvalues ν lam) {M H J Kg : ℝ} (hM : 0 ≤ M) (hH : 6 ≤ H) (hJ : 0 ≤ J)
    (hKg : 0 ≤ Kg) :
    ∃ C d β₀ : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ∀ L : H2Space (refA ν β) →L[ℂ] H2Space (refA ν β),
        (L = cauchyRes D.res (lam j β : ℂ) (refA ν β / 8) (lam j β : ℂ) ∨
          L = rieszP D.res (lam j β : ℂ) (refA ν β / 8)) →
        ‖L‖ ≤ C * refA ν β ^ d ∧
        ∀ (G : ℝ) (g : H2Space (refA ν β)), R10.PreparedLow (Dyn.refP ν β) H J Kg G g →
          R10.pairFormDomain D.ha (L g) ∧
          R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β)
              (refColAt ν β (refA ν β)) (L g)) +
            ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (L g)‖ ≤
          C * refA ν β ^ d / Dyn.refP ν β * G := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨C, d, β₁, hC, hd, h1⟩ := prepared_circle_family hω hν1 hν2 hn hM hH hJ hKg
  obtain ⟨β₂, h2⟩ := frame_poles_family hνI hn 1
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨3 * C, d + 1, max (max β₁ β₂) βa, by positivity, by positivity, fun β hβ D j hj L hL => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ba⟩ := hβ
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hpole := ((h2 β b2).2.2.2.2 D).2 j hj
  obtain ⟨hFa, h3⟩ := h1 β b1 D
  have hcirc := h3 j hj
  have hr0 : 0 < refA ν β / 8 := by positivity
  have p0 : 0 ≤ refA ν β ^ d := Real.rpow_nonneg ha0.le _
  have hpow : refA ν β ^ (d + 1) = refA ν β ^ d * refA ν β := by rw [Real.rpow_add ha0, Real.rpow_one]
  have hS := hpole.sphere_sub
  have hRc : ContinuousOn D.res (sphere (lam j β : ℂ) (refA ν β / 8)) := D.hres_diff.continuousOn.mono hS
  have key : ∀ {φ : ℂ → ℂ} {Φ : ℝ}, ContinuousOn φ (sphere (lam j β : ℂ) (refA ν β / 8)) →
      (∀ w ∈ sphere (lam j β : ℂ) (refA ν β / 8), ‖φ w‖ ≤ Φ) → 0 ≤ Φ → refA ν β / 8 * Φ ≤ refA ν β →
      L = ((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res φ (lam j β : ℂ) (refA ν β / 8)) →
        ‖L‖ ≤ 3 * C * refA ν β ^ (d + 1) ∧
        ∀ (G : ℝ) (g : H2Space (refA ν β)), R10.PreparedLow (Dyn.refP ν β) H J Kg G g →
          R10.pairFormDomain D.ha (L g) ∧
          R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β)
              (refColAt ν β (refA ν β)) (L g)) +
            ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (L g)‖ ≤
          3 * C * refA ν β ^ (d + 1) / Dyn.refP ν β * G := by
    intro φ Φ hφ hΦ hΦ0 hrΦ hLe
    have hK : 0 ≤ C * refA ν β ^ d := mul_nonneg hC p0
    constructor
    · rw [hLe]
      refine (contour_norm_bound hr0.le (fun w hw => (hcirc w hw).1) hΦ).trans ?_
      calc refA ν β / 8 * (Φ * (C * refA ν β ^ d)) = refA ν β / 8 * Φ * (C * refA ν β ^ d) := by ring
        _ ≤ refA ν β * (C * refA ν β ^ d) := mul_le_mul_of_nonneg_right hrΦ hK
        _ ≤ 3 * C * refA ν β ^ (d + 1) := by rw [hpow]; nlinarith [mul_nonneg ha0.le hK]
    · intro G g hg
      have hG0 : 0 ≤ G := preparedLow_nonneg hP0 hg
      obtain ⟨k1, k2⟩ := pinned_contour D.prof D.ha D.hν1 D.hν2 hν0 (M := M) hP0 hω.1.continuous hω.2.1 hr0
        D.hres hS hRc hφ hΦ hFa (g := g) (B := C * refA ν β ^ d / Dyn.refP ν β * G)
        (fun w hw => (hcirc w hw).2 G g hg)
      rw [hLe]
      refine ⟨k1, k2.trans ?_⟩
      have hK' : 0 ≤ C * refA ν β ^ d / Dyn.refP ν β * G := mul_nonneg (div_nonneg hK hP0.le) hG0
      calc 3 * (refA ν β / 8 * (Φ * (C * refA ν β ^ d / Dyn.refP ν β * G))) =
            3 * (refA ν β / 8 * Φ * (C * refA ν β ^ d / Dyn.refP ν β * G)) := by ring
        _ ≤ 3 * (refA ν β * (C * refA ν β ^ d / Dyn.refP ν β * G)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrΦ hK') (by norm_num)
        _ = 3 * C * refA ν β ^ (d + 1) / Dyn.refP ν β * G := by rw [hpow]; ring
  rcases hL with hL | hL
  · obtain ⟨m1, m2⟩ := kernel_centre (c := (lam j β : ℂ)) hr0
    refine key m1 m2 (by positivity) ?_ (by rw [hL, cauchyRes_eq])
    rw [mul_inv_cancel₀ hr0.ne']; exact ha1
  · exact key (φ := fun _ => 1) (Φ := 1) continuousOn_const (fun w _ => by rw [norm_one]) zero_le_one
      (by linarith) (by rw [hL]; rfl)

/-! ### The algebra of the observations -/

section Obs

variable {ν β a : ℝ} (D : ProfileCoupledData ν β a)

/-- The pinned observation `‖Q_pV‖_{Y₀} + |ℓV|`. -/
noncomputable def pinObs (ω : ℝ → ℝ) (M : ℝ) (V : H2Space a) : ℝ :=
  R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) V) +
    ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V‖

variable {D} {ω : ℝ → ℝ} {M : ℝ}

lemma pinObs_nonneg (V : H2Space a) : 0 ≤ pinObs D ω M V :=
  add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)

lemma pinX_add' (hω : IsPinWeight ω) (hP : 0 < Dyn.refP ν β) {U V : H2Space a}
    (hU : R10.pairFormDomain D.ha U) (hV : R10.pairFormDomain D.ha V) :
    R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (U + V) = R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) U +
      R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V := by
  rw [R10.pinX_eq_pinCLM hP hω.1.continuous hω.2.1 (hU.add hV).2,
    R10.pinX_eq_pinCLM hP hω.1.continuous hω.2.1 hU.2, R10.pinX_eq_pinCLM hP hω.1.continuous hω.2.1 hV.2, map_add]

lemma pinObs_add_le (hω : IsPinWeight ω) (hP : 0 < Dyn.refP ν β) (hFa : R10.pairFormDomain D.ha (refColAt ν β a))
    {U V : H2Space a} (hU : R10.pairFormDomain D.ha U) (hV : R10.pairFormDomain D.ha V) :
    pinObs D ω M (U + V) ≤ pinObs D ω M U + pinObs D ω M V := by
  have h1 := pinX_add' (D := D) hω hP hU hV
  have h2 : R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) (U + V) =
      R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) U +
        R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) V := by
    unfold R10.pinProj
    rw [h1]; module
  unfold pinObs
  rw [h2, h1]
  have h3 := R10.y0Norm_add_le (Pr := D.prof) (M := M) hP
    (hU.sub (hFa.smul (R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) U)))
    (hV.sub (hFa.smul (R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V)))
  have h4 := norm_add_le (R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) U)
    (R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V)
  have h5 : R10.y0Norm D.ha D.prof (Dyn.refP ν β) M
      (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) U +
        R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) V) ≤
      R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) U) +
      R10.y0Norm D.ha D.prof (Dyn.refP ν β) M
        (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) V) := h3
  linarith

lemma pinObs_smul (hω : IsPinWeight ω) (hP : 0 < Dyn.refP ν β) (hFa : R10.pairFormDomain D.ha (refColAt ν β a))
    (t : ℂ) {V : H2Space a} (hV : R10.pairFormDomain D.ha V) :
    pinObs D ω M (t • V) = ‖t‖ * pinObs D ω M V :=
  pinned_smul D.ha D.prof hP hω.1.continuous hω.2.1 hFa t hV

/-- `‖Q_pV‖_{Y₀} ≤ ‖V‖_{Y₀} + |ℓV|‖F_a‖_{Y₀}`. -/
lemma y0_pinProj_le (hP : 0 < Dyn.refP ν β) (hFa : R10.pairFormDomain D.ha (refColAt ν β a))
    {V : H2Space a} (hV : R10.pairFormDomain D.ha V) :
    R10.y0Norm D.ha D.prof (Dyn.refP ν β) M
        (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) V) ≤
      R10.y0Norm D.ha D.prof (Dyn.refP ν β) M V + ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V‖ *
        R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (refColAt ν β a) := by
  have e : R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) V =
      V + (-R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V) • refColAt ν β a := by
    unfold R10.pinProj; module
  rw [e]
  refine (R10.y0Norm_add_le (Pr := D.prof) (M := M) hP hV (hFa.smul _)).trans (add_le_add le_rfl ?_)
  refine (R10.y0Norm_smul_le (Pr := D.prof) (M := M) hP _ hFa).trans (le_of_eq ?_)
  rw [norm_neg]

end Obs

/-! ### Proposition `uc8:Sj` -/

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The Riesz projection and the reduced resolvent of the package at a frame mode are those of the circle of
radius `a/8`. -/
lemma mode_circle {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (j : ModeIdx)
    {r : ℝ} (hp : SimplePole (nonEig D.linOp) D.res (S.eig j : ℂ) r) :
    rieszP D.res (S.eig j : ℂ) (S.rad j) = rieszP D.res (S.eig j : ℂ) r ∧
      cauchyRes D.res (S.eig j : ℂ) (S.rad j) (S.eig j : ℂ) = cauchyRes D.res (S.eig j : ℂ) r (S.eig j : ℂ) :=
  Exact.cauchyRes_indep D.hres D.hres_open D.hres_diff D.hres_cpt (S.hrad_pos j) hp.pos (Exact.sphere_sub S j)
    hp.sphere_sub (Exact.finrank_mode S j) hp.rank (by rw [dist_self]; exact S.hrad_pos j)
    (by rw [dist_self]; exact hp.pos) (fun z hz => Exact.disc_sub S j z hz.le) (fun z hz => hp.disc z hz.le)

/-- `S_jφ_i = (λ_j − λ_i)⁻¹φ_i` for `i ≠ j`. -/
lemma red_phi {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) {i j : ModeIdx}
    (hij : j ≠ i) (hl : S.eig j ≠ S.eig i) :
    cauchyRes D.res (S.eig j : ℂ) (S.rad j) (S.eig j : ℂ) (S.phi i : H2Space a) =
      ((S.eig j - S.eig i : ℝ) : ℂ)⁻¹ • (S.phi i : H2Space a) := by
  have hS := Exact.sphere_sub S j
  have h1 := cauchyRes_T_left D.hres (S.hrad_pos j) hS (D.hres_diff.continuousOn.mono hS)
    (z := (S.eig j : ℂ)) (by rw [dist_self]; exact S.hrad_pos j) (S.phi i)
  rw [S.hphi_eig, map_smul, S.hpsi_riesz, S.hbiorth, ite_eq_right hij, zero_smul, add_zero] at h1
  have h2 : ((S.eig j - S.eig i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hl)
  rw [eq_inv_smul_iff₀ h2, Complex.ofReal_sub, sub_smul, h1]
  abel

/-- The central projection in components. -/
lemma central_apply {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (U : H2Space a) :
    S.projCentral U = S.psi .weak U • (S.phi .weak : H2Space a) + S.psi .amp U • (S.phi .amp : H2Space a) := by
  show rieszP D.res 0 S.centralRad U = _
  rw [S.hcentral_split, add_apply, S.hpsi_riesz, S.hpsi_riesz]

/-- `|C a^d| ≤ Ca^n` for `n ≥ d`. -/
lemma rpow_le_natPow {a C d : ℝ} {C' : ℝ} {n : ℕ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hCC : C ≤ C') (hdn : d ≤ n) :
    C * a ^ d ≤ C' * a ^ n := by
  have h1 : a ^ d ≤ a ^ n := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le ha hdn
  exact mul_le_mul hCC h1 (Real.rpow_nonneg (by linarith) _) (hC.trans hCC)

/-- `Π_jΠ = 0` for a mode `j ∉ {s, amp}`. -/
lemma mode_mul_central {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) {j : ModeIdx}
    (h1 : j ≠ .weak) (h2 : j ≠ .amp) : projMode S j * S.projCentral = 0 := by
  refine ContinuousLinearMap.ext fun U => ?_
  show S.psi j (S.projCentral U) • (S.phi j : H2Space a) = 0
  rw [central_apply, map_add, map_smul, map_smul, S.hbiorth, S.hbiorth, ite_eq_right h1, ite_eq_right h2,
    smul_zero, smul_zero, add_zero, zero_smul]

/-- **The regular part of the artificial resolvent at an unstable mode**:
`(z − 𝒜)⁻¹ − Π_j/(z − λ_j) → S_jQ + Π/(λ_j + a)` as `z → λ_j`. -/
theorem art_limit {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) {j : ModeIdx}
    (h1 : j ≠ .weak) (h2 : j ≠ .amp) (hpos : 0 < S.eig j)
    (hart : ∀ᶠ z in 𝓝[≠] (S.eig j : ℂ), z ∈ nonEig S.artOp) {RA : ℂ → H2Space a →L[ℂ] H2Space a}
    (HA : IsResolventOn S.artOp (nonEig S.artOp) RA) :
    Tendsto (fun z => RA z - (z - (S.eig j : ℂ))⁻¹ • projMode S j) (𝓝[≠] (S.eig j : ℂ))
      (𝓝 (cauchyRes D.res (S.eig j : ℂ) (S.rad j) (S.eig j : ℂ) * S.projComp +
        ((S.eig j + a : ℝ) : ℂ)⁻¹ • S.projCentral)) := by
  have ha := D.ha
  have hS := Exact.sphere_sub S j
  have hr := S.hrad_pos j
  have hdisc := Exact.disc_sub S j
  have hza : (S.eig j : ℂ) + (a : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hev : (fun z => RA z - (z - (S.eig j : ℂ))⁻¹ • projMode S j) =ᶠ[𝓝[≠] (S.eig j : ℂ)] fun z =>
      cauchyRes D.res (S.eig j : ℂ) (S.rad j) z * S.projComp + (z + (a : ℂ))⁻¹ • S.projCentral := by
    have e1 : ∀ᶠ z in 𝓝[≠] (S.eig j : ℂ), dist z (S.eig j : ℂ) < S.rad j :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)
    have e2 : ∀ᶠ z in 𝓝[≠] (S.eig j : ℂ), z + (a : ℂ) ≠ 0 :=
      nhdsWithin_le_nhds ((continuousAt_id.add continuousAt_const).eventually_ne hza)
    filter_upwards [e1, e2, hart, self_mem_nhdsWithin] with z q1 q2 q3 q4
    have hzU := hdisc z q1.le q4
    have k1 := art_resolvent_split D.hres D.hres_open D.hres_diff S.hcentralRad_pos S.hcentralCirc HA hzU q3 q2
    have k2 := resolvent_laurent D.hres D.hres_open D.hres_diff D.hres_cpt hr hS (Exact.finrank_mode S j)
      (only_eigen_of_disc D.hres hdisc) q1 hzU q4
    have k3 : projMode S j * S.projComp = projMode S j := by
      show projMode S j * (1 - S.projCentral) = _
      rw [mul_sub, mul_one, mode_mul_central S h1 h2, sub_zero]
    have k4 : RA z = D.res z * S.projComp + (z + (a : ℂ))⁻¹ • S.projCentral := k1
    rw [k4, k2, ← projMode_eq_rieszP, add_mul, smul_mul_assoc, k3]
    abel
  refine Tendsto.congr' hev.symm ?_
  have c1 : ContinuousAt (cauchyRes D.res (S.eig j : ℂ) (S.rad j)) (S.eig j : ℂ) :=
    (differentiableAt_cauchyRes hr.le (D.hres_diff.continuousOn.mono hS)
      (by rw [mem_sphere, dist_self]; exact hr.ne)).continuousAt
  have c2 : ContinuousAt (fun z => cauchyRes D.res (S.eig j : ℂ) (S.rad j) z * S.projComp +
      (z + (a : ℂ))⁻¹ • S.projCentral) (S.eig j : ℂ) :=
    (c1.mul continuousAt_const).add
      (((continuousAt_id.add continuousAt_const).inv₀ hza).smul continuousAt_const)
  have c3 := c2.tendsto.mono_left (nhdsWithin_le_nhds (s := {(S.eig j : ℂ)}ᶜ))
  rw [Complex.ofReal_add]
  exact c3

set_option maxHeartbeats 1000000 in
/-- The bounds of `uc8:Sj` from the bounds of the constituents. -/
theorem Sj_core {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (hω : IsPinWeight ω)
    {M H J Kg K : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ Dyn.refP ν β) {j : ModeIdx} (h1 : j ≠ .weak) (h2 : j ≠ .amp)
    (hl1 : 1 ≤ S.eig j - S.eig .weak) (hl2 : 1 ≤ S.eig j - S.eig .amp) (hl3 : 1 ≤ S.eig j + a)
    {Sj SA : H2Space a →L[ℂ] H2Space a}
    (hSj : Sj = cauchyRes D.res (S.eig j : ℂ) (S.rad j) (S.eig j : ℂ))
    (hSA : SA = Sj * S.projComp + ((S.eig j + a : ℝ) : ℂ)⁻¹ • S.projCentral)
    (hFa : R10.pairFormDomain D.ha (refColAt ν β a))
    (hFy : R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (refColAt ν β a) ≤ K * Dyn.refP ν β)
    (hbc : ∀ (h : HSpace a) (V : H2Space a), V = S.projCentral (R10.burnSource ν D.prof h) →
      ‖V‖ ≤ K * ‖h‖ ∧ R10.pairFormDomain D.ha V ∧ R10.y0Norm D.ha D.prof (Dyn.refP ν β) M V ≤ K * ‖h‖ ∧
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V‖ ≤ K / Dyn.refP ν β * ‖h‖)
    (hbr : ∀ (h : HSpace a) (V : H2Space a), V = Sj (S.projComp (R10.burnSource ν D.prof h)) →
      ‖V‖ ≤ K * ‖h‖ ∧ R10.pairFormDomain D.ha V ∧ R10.y0Norm D.ha D.prof (Dyn.refP ν β) M V ≤ K * ‖h‖ ∧
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) V‖ ≤ K / Dyn.refP ν β * ‖h‖)
    (hSn : ‖Sj‖ ≤ K)
    (hprep : ∀ (G : ℝ) (g : H2Space a), R10.PreparedLow (Dyn.refP ν β) H J Kg G g →
      R10.pairFormDomain D.ha (Sj g) ∧ pinObs D ω M (Sj g) ≤ K / Dyn.refP ν β * G)
    (hcen : ∀ i, (i = .weak ∨ i = .amp) → ‖S.psi i‖ ≤ K ∧ ‖(S.phi i : H2Space a)‖ ≤ K ∧
      pinObs D ω M (S.phi i : H2Space a) ≤ 2 * K / Dyn.refP ν β) :
    (∀ R, S.projCentral R = 0 → SA R = Sj R) ∧
    (∀ (G : ℝ) (g : H2Space a), R10.PreparedLow (Dyn.refP ν β) H J Kg G g →
      R10.pairFormDomain D.ha (SA g) ∧ pinObs D ω M (SA g) ≤ 20 * K ^ 4 / Dyn.refP ν β * G) ∧
    (∀ h : HSpace a, R10.pairFormDomain D.ha (SA (R10.burnSource ν D.prof h)) ∧
      R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a)
        (SA (R10.burnSource ν D.prof h))) ≤ 20 * K ^ 4 * ‖h‖ ∧
      ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (SA (R10.burnSource ν D.prof h))‖ ≤
        20 * K ^ 4 / Dyn.refP ν β * ‖h‖) ∧
    ‖SA‖ ≤ 20 * K ^ 4 := by
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hK0 : 0 < K := by linarith
  have q2 : K ≤ K ^ 2 := by nlinarith
  have q3 : K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have q4 : K ^ 3 ≤ K ^ 4 := by nlinarith [pow_pos hK0 3]
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = ((S.eig j + a : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  have hinv : ∀ {x : ℝ}, 1 ≤ x → ‖((x : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    intro x hx
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ hx
  have htn : ‖t‖ ≤ 1 := by rw [ht]; exact hinv hl3
  rw [← ht] at hSA
  have hSAa : ∀ U, SA U = Sj (S.projComp U) + t • S.projCentral U := fun U => by rw [hSA]; rfl
  have hQ : ∀ U, S.projComp U = U - S.projCentral U := fun U => rfl
  obtain ⟨w1, w2, w3⟩ := hcen .weak (Or.inl rfl)
  obtain ⟨m1, m2, m3⟩ := hcen .amp (Or.inr rfl)
  have dphi : ∀ i, R10.pairFormDomain D.ha (S.phi i : H2Space a) := fun i =>
    R10.pairFormDomain.of_ouDomain (S.phi i).2
  -- `S_j` on the central columns
  have hs1 := red_phi S h1 (by intro h; rw [h, sub_self] at hl1; linarith)
  have hs2 := red_phi S h2 (by intro h; rw [h, sub_self] at hl2; linarith)
  rw [← hSj] at hs1 hs2
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ : ℂ, κ = t - ((S.eig j - S.eig .weak : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ : ℂ, κ = t - ((S.eig j - S.eig .amp : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  have hκ₁n : ‖κ₁‖ ≤ 2 := by rw [hκ₁]; exact (norm_sub_le _ _).trans (by linarith [hinv hl1])
  have hκ₂n : ‖κ₂‖ ≤ 2 := by rw [hκ₂]; exact (norm_sub_le _ _).trans (by linarith [hinv hl2])
  have hdec : ∀ g, SA g = Sj g + ((κ₁ * S.psi .weak g) • (S.phi .weak : H2Space a) +
      (κ₂ * S.psi .amp g) • (S.phi .amp : H2Space a)) := by
    intro g
    rw [hSAa, hQ, map_sub, central_apply, map_add, map_smul, map_smul, hs1, hs2, hκ₁, hκ₂]
    module
  refine ⟨fun R hR => ?_, fun G g hg => ?_, fun h => ?_, ?_⟩
  · rw [hSAa, hQ, hR, sub_zero, smul_zero, add_zero]
  · -- the prepared bound
    have hG0 : 0 ≤ G := preparedLow_nonneg hP0 hg
    obtain ⟨p1, p2⟩ := hprep G g hg
    have hgn : ‖g‖ ≤ G := by
      have hsq : 1 ≤ Real.sqrt (Dyn.refP ν β) := by rw [Real.one_le_sqrt]; exact hP
      have h5 : G / Real.sqrt (Dyn.refP ν β) ≤ G := div_le_self hG0 hsq
      rw [Prod.norm_def]
      exact max_le (hg.hnorm_fst.trans h5) (hg.hnorm_snd.trans h5)
    rw [hdec]
    have d1 := (dphi .weak).smul (κ₁ * S.psi .weak g)
    have d2 := (dphi .amp).smul (κ₂ * S.psi .amp g)
    refine ⟨p1.add (d1.add d2), ?_⟩
    have e1 := pinObs_add_le (D := D) (M := M) hω hP0 hFa p1 (d1.add d2)
    have e2 := pinObs_add_le (D := D) (M := M) hω hP0 hFa d1 d2
    rw [pinObs_smul hω hP0 hFa _ (dphi .weak), pinObs_smul hω hP0 hFa _ (dphi .amp)] at e2
    have hterm : ∀ {κ : ℂ} {i : ModeIdx}, ‖κ‖ ≤ 2 → ‖S.psi i‖ ≤ K →
        pinObs D ω M (S.phi i : H2Space a) ≤ 2 * K / Dyn.refP ν β →
        ‖κ * S.psi i g‖ * pinObs D ω M (S.phi i : H2Space a) ≤ 4 * K ^ 2 / Dyn.refP ν β * G := by
      intro κ i k1 k2 k3
      have k4 : ‖κ * S.psi i g‖ ≤ 2 * (K * G) := by
        rw [norm_mul]
        refine mul_le_mul k1 ?_ (norm_nonneg _) zero_le_two
        exact ((S.psi i).le_opNorm g).trans (mul_le_mul k2 hgn (norm_nonneg _) hK0.le)
      calc _ ≤ 2 * (K * G) * (2 * K / Dyn.refP ν β) :=
            mul_le_mul k4 k3 (pinObs_nonneg _) (by positivity)
        _ = 4 * K ^ 2 / Dyn.refP ν β * G := by ring
    have e3 := hterm hκ₁n w1 w3
    have e4 := hterm hκ₂n m1 m3
    have e5 : K / Dyn.refP ν β * G + (4 * K ^ 2 / Dyn.refP ν β * G + 4 * K ^ 2 / Dyn.refP ν β * G) =
        (K + 8 * K ^ 2) / Dyn.refP ν β * G := by ring
    have e6 : (K + 8 * K ^ 2) / Dyn.refP ν β * G ≤ 20 * K ^ 4 / Dyn.refP ν β * G := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hP0.le) hG0
      linarith [pow_pos hK0 4]
    linarith
  · -- the burning bound
    have hh0 : 0 ≤ ‖h‖ := norm_nonneg h
    obtain ⟨-, r2, r3, r4⟩ := hbr h _ rfl
    obtain ⟨-, c2, c3, c4⟩ := hbc h _ rfl
    have dt := c2.smul t
    rw [hSAa]
    have hdom := r2.add dt
    have ey : R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (Sj (S.projComp (R10.burnSource ν D.prof h)) +
        t • S.projCentral (R10.burnSource ν D.prof h)) ≤ 2 * K * ‖h‖ := by
      refine (R10.y0Norm_add_le (Pr := D.prof) (M := M) hP0 r2 dt).trans ?_
      have k1 := R10.y0Norm_smul_le (Pr := D.prof) (M := M) hP0 t c2
      have k2 : ‖t‖ * R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (S.projCentral (R10.burnSource ν D.prof h)) ≤
          1 * (K * ‖h‖) := mul_le_mul htn c3 (R10.y0Norm_nonneg _ _ _ _ _) zero_le_one
      linarith
    have ep : ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (Sj (S.projComp (R10.burnSource ν D.prof h)) +
        t • S.projCentral (R10.burnSource ν D.prof h))‖ ≤ 2 * K / Dyn.refP ν β * ‖h‖ := by
      rw [pinX_add' (D := D) hω hP0 r2 dt, R10.pinX_smul hP0 hω.1.continuous hω.2.1 t c2.2]
      refine (norm_add_le _ _).trans ?_
      have k2 : ‖t * R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (S.projCentral (R10.burnSource ν D.prof h))‖ ≤
          1 * (K / Dyn.refP ν β * ‖h‖) := by
        rw [norm_mul]; exact mul_le_mul htn c4 (norm_nonneg _) zero_le_one
      have k3 : 2 * K / Dyn.refP ν β * ‖h‖ = K / Dyn.refP ν β * ‖h‖ + 1 * (K / Dyn.refP ν β * ‖h‖) := by ring
      rw [k3]
      exact add_le_add r4 k2
    refine ⟨hdom, ?_, ep.trans ?_⟩
    · refine (y0_pinProj_le (ω := ω) hP0 hFa hdom).trans ?_
      have k3 : 2 * K / Dyn.refP ν β * ‖h‖ * (K * Dyn.refP ν β) = 2 * K ^ 2 * ‖h‖ := by field_simp
      have k4 := mul_le_mul ep hFy (R10.y0Norm_nonneg _ _ _ _ _) (by positivity)
      rw [k3] at k4
      have k5 : (2 * K + 2 * K ^ 2) * ‖h‖ ≤ 20 * K ^ 4 * ‖h‖ :=
        mul_le_mul_of_nonneg_right (by linarith [pow_pos hK0 4]) hh0
      linarith
    · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hP0.le) hh0
      linarith [pow_pos hK0 4]
  · -- the ambient bound
    have hPn : ‖S.projCentral‖ ≤ 2 * K ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
      rw [central_apply]
      refine (norm_add_le _ _).trans ?_
      have hU := norm_nonneg U
      have k1 : ∀ {i : ModeIdx}, ‖S.psi i‖ ≤ K → ‖(S.phi i : H2Space a)‖ ≤ K →
          ‖S.psi i U • (S.phi i : H2Space a)‖ ≤ K ^ 2 * ‖U‖ := by
        intro i k1 k2
        rw [norm_smul]
        calc _ ≤ K * ‖U‖ * K := mul_le_mul (((S.psi i).le_opNorm U).trans
              (mul_le_mul_of_nonneg_right k1 hU)) k2 (norm_nonneg _) (by positivity)
          _ = K ^ 2 * ‖U‖ := by ring
      linarith [k1 w1 w2, k1 m1 m2]
    have hQn : ‖S.projComp‖ ≤ 1 + 2 * K ^ 2 := by
      show ‖ContinuousLinearMap.id ℂ (H2Space a) - S.projCentral‖ ≤ _
      exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPn)
    rw [hSA]
    refine (norm_add_le _ _).trans ?_
    have k1 : ‖Sj * S.projComp‖ ≤ K * (1 + 2 * K ^ 2) :=
      (norm_mul_le _ _).trans (mul_le_mul hSn hQn (norm_nonneg _) hK0.le)
    have k2 : ‖t • S.projCentral‖ ≤ 1 * (2 * K ^ 2) := by
      rw [norm_smul]; exact mul_le_mul htn hPn (norm_nonneg _) zero_le_one
    have k3 : K * (1 + 2 * K ^ 2) = K + 2 * K ^ 3 := by ring
    linarith

set_option maxHeartbeats 4000000 in
/-- **Proposition `uc8:Sj` (Reduced resolvents at the frame roots)** for the constructed family. Let
`S_j = (λ_j − 𝓛)⁻¹(I − Π_j)`, `j ∈ {1, 2}` (the value at `λ_j` of the regular part of the resolvent). The limit
`S_j^𝒜 = lim_{z→λ_j}[(z − 𝒜)⁻¹ − Π_j/(z − λ_j)]` exists, `S_j^𝒜 = S_jQ + Π/(λ_j + a)`, `S_j^𝒜R = S_jR` for
`R ∈ ran Q`, and with `N = Ca^n`:
`‖Q_pS_j^𝒜g‖_{Y₀} + |ℓS_j^𝒜g| ≤ NP⁻¹‖g‖_𝒢`, `‖Q_pS_j^𝒜C_rh‖_{Y₀} ≤ N‖h‖_X`, `|ℓS_j^𝒜C_rh| ≤ NP⁻¹‖h‖_X`,
`‖S_j^𝒜‖_{X²→X²} ≤ N`. -/
theorem uc8_Sj_family (hN : IsNamed PF lam) {M H J Kg : ℝ} (hM : 0 ≤ M) (hH : 6 ≤ H) (hJ : 0 ≤ J)
    (hKg : 0 ≤ Kg) :
    ∃ (C : ℝ) (n : ℕ) (β₀ : ℝ), 1 ≤ C ∧ ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ∀ N P : ℝ, N = C * refA ν β ^ n → P = Dyn.refP ν β →
      ∀ (Sj SA : H2Space (refA ν β) →L[ℂ] H2Space (refA ν β)),
        Sj = cauchyRes (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ) ((PF.five β hβ).rad j)
          ((PF.five β hβ).eig j : ℂ) →
        SA = Sj * (PF.five β hβ).projComp +
          (((PF.five β hβ).eig j + refA ν β : ℝ) : ℂ)⁻¹ • (PF.five β hβ).projCentral →
        -- `S_j` is the reduced resolvent
        ((∀ g, ∃ hm : Sj g ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
            ((PF.five β hβ).eig j : ℂ) • Sj g - (PF.coupled β hβ).linOp ⟨Sj g, hm⟩ =
              g - projMode (PF.five β hβ) j g) ∧
          Sj * projMode (PF.five β hβ) j = 0 ∧ projMode (PF.five β hβ) j * Sj = 0) ∧
        -- `S_j^𝒜` is the regular part of `(z − 𝒜)⁻¹` at `λ_j`
        (∃ RA : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β),
          IsResolventOn (PF.five β hβ).artOp (nonEig (PF.five β hβ).artOp) RA) ∧
        (∀ RA : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β),
          IsResolventOn (PF.five β hβ).artOp (nonEig (PF.five β hβ).artOp) RA →
          (∀ᶠ z in 𝓝[≠] ((PF.five β hβ).eig j : ℂ), z ∈ nonEig (PF.five β hβ).artOp) ∧
          Tendsto (fun z => RA z - (z - ((PF.five β hβ).eig j : ℂ))⁻¹ • projMode (PF.five β hβ) j)
            (𝓝[≠] ((PF.five β hβ).eig j : ℂ)) (𝓝 SA)) ∧
        (∀ R, (PF.five β hβ).projCentral R = 0 → SA R = Sj R) ∧
        -- `(uc8:Sjprep)`
        (∀ (G : ℝ) (g : H2Space (refA ν β)), R10.PreparedLow P H J Kg G g →
          R10.pairFormDomain (PF.coupled β hβ).ha (SA g) ∧
          R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof P M (R10.pinProj (PF.coupled β hβ).ha ω P
              (profW' ν β) (refColAt ν β (refA ν β)) (SA g)) +
            ‖R10.pinX (PF.coupled β hβ).ha ω P (profW' ν β) (SA g)‖ ≤ N / P * G) ∧
        -- `(uc8:Sjburn)`
        (∀ h : HSpace (refA ν β),
          R10.pairFormDomain (PF.coupled β hβ).ha (SA (R10.burnSource ν (PF.coupled β hβ).prof h)) ∧
          R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof P M (R10.pinProj (PF.coupled β hβ).ha ω P
              (profW' ν β) (refColAt ν β (refA ν β)) (SA (R10.burnSource ν (PF.coupled β hβ).prof h))) ≤
            N * ‖h‖ ∧
          ‖R10.pinX (PF.coupled β hβ).ha ω P (profW' ν β) (SA (R10.burnSource ν (PF.coupled β hβ).prof h))‖ ≤
            N / P * ‖h‖) ∧
        -- `(uc8:SjX)`
        ‖SA‖ ≤ N := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hω := PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hn := hN.named
  obtain ⟨C₁, d₁, β₁, hC₁, hd₁, h1⟩ := burn_central_family hω hν1 hν2 hM
  obtain ⟨C₂, d₂, β₂, hC₂, hd₂, h2⟩ := burn_reduced_family hω hν1 hν2 hn hM
  obtain ⟨C₃, d₃, β₃, hC₃, hd₃, h3⟩ := prepared_reduced_family hω hν1 hν2 hn hM hH hJ hKg
  obtain ⟨C₄, n₄, hC₄, β₄, h4⟩ := filteredprepv6_columns_of hν1 hν2 hn.central hω M
  obtain ⟨C₅, n₅, hC₅, β₅, h5⟩ := Exact.central_common hN
  obtain ⟨β₆, h6⟩ := frame_poles_family hνI hn 1
  obtain ⟨β₇, h7⟩ := hN.art_facts
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  -- one polynomial for all bounds
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₃ + C₄ + C₅ + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = max (max ⌈d₁⌉₊ ⌈d₂⌉₊) (max ⌈d₃⌉₊ (max n₄ n₅)) := ⟨_, rfl⟩
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; linarith
  refine ⟨20 * C₀ ^ 4, 4 * m, max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ βa)),
    by nlinarith [one_le_pow₀ hC₀1 (n := 4)], fun β hβ hβ0 j hj N P hNdef hPdef Sj SA hSj hSA => ?_⟩
  simp only [max_le_iff] at hβ0
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, ba⟩ := hβ0
  subst hPdef
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have he : ∀ i, (PF.five β hβ).eig i = lam i β := hN.eig_eq β hβ
  have hrad := hN.rad_eq β hβ
  obtain ⟨-, r1, r2, r3, h6'⟩ := h6 β b6
  obtain ⟨hSp, hpole⟩ := h6' (PF.coupled β hβ)
  have r1' := abs_le.mp r1
  have r2' := abs_le.mp r2
  have o1 := hSp.weak_neg
  have o2 := hSp.amp_pos
  have o3 := hSp.amp_lt
  have hjs : j ≠ .weak := by rcases hj with rfl | rfl <;> decide
  have hja : j ≠ .amp := by rcases hj with rfl | rfl <;> decide
  have hju : j ∈ unstableModes := by rcases hj with rfl | rfl <;> decide
  have hlj : 63 / 64 * refA ν β ≤ lam j β := by rcases hj with rfl | rfl <;> linarith [r1'.1, r2'.1]
  have hp : SimplePole (nonEig (PF.coupled β hβ).linOp) (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ)
      (refA ν β / 8) := by rw [he]; exact hpole j hj
  obtain ⟨mc1, mc2⟩ := mode_circle (PF.five β hβ) j hp
  -- the common polynomial
  obtain ⟨K, hKdef⟩ : ∃ K, K = C₀ * refA ν β ^ m := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; exact one_le_mul_of_one_le_of_one_le hC₀1 (one_le_pow₀ ha1)
  have hNK : N = 20 * K ^ 4 := by rw [hNdef, hKdef, mul_pow, ← pow_mul, mul_comm m 4]; ring
  have hm1 : d₁ ≤ m := (Nat.le_ceil d₁).trans (by
    exact_mod_cast hm ▸ (le_max_left _ _).trans (le_max_left _ _))
  have hm2 : d₂ ≤ m := (Nat.le_ceil d₂).trans (by
    exact_mod_cast hm ▸ (le_max_right _ _).trans (le_max_left _ _))
  have hm3 : d₃ ≤ m := (Nat.le_ceil d₃).trans (by
    exact_mod_cast hm ▸ (le_max_left _ _).trans (le_max_right _ _))
  have hm4 : n₄ ≤ m := hm ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm5 : n₅ ≤ m := hm ▸ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have K1 : C₁ * refA ν β ^ d₁ ≤ K := by
    rw [hKdef]; exact rpow_le_natPow ha1 hC₁ (by rw [hC₀]; linarith) hm1
  have K2 : C₂ * refA ν β ^ d₂ ≤ K := by
    rw [hKdef]; exact rpow_le_natPow ha1 hC₂ (by rw [hC₀]; linarith) hm2
  have K3 : C₃ * refA ν β ^ d₃ ≤ K := by
    rw [hKdef]; exact rpow_le_natPow ha1 hC₃ (by rw [hC₀]; linarith) hm3
  have K4 : C₄ * refA ν β ^ n₄ ≤ K := by
    rw [hKdef]; exact Exact.pow_dom ha1 (by linarith) (by rw [hC₀]; linarith) hm4
  have K5 : C₅ * refA ν β ^ n₅ ≤ K := by
    rw [hKdef]; exact Exact.pow_dom ha1 (by linarith) (by rw [hC₀]; linarith) hm5
  -- transfer of bounds
  have up : ∀ {x A : ℝ} {t : ℝ}, 0 ≤ t → A ≤ K → x ≤ A * t → x ≤ K * t := fun ht hA hx =>
    hx.trans (mul_le_mul_of_nonneg_right hA ht)
  have upP : ∀ {x A : ℝ} {t : ℝ}, 0 ≤ t → A ≤ K → x ≤ A / Dyn.refP ν β * t → x ≤ K / Dyn.refP ν β * t :=
    fun ht hA hx => hx.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hP0.le) ht)
  have hPc : (PF.five β hβ).projCentral = rieszP (PF.coupled β hβ).res 0 (refA ν β / 32) := by
    rw [← hrad]; rfl
  have hQc : (PF.five β hβ).projComp = 1 - rieszP (PF.coupled β hβ).res 0 (refA ν β / 32) := by
    rw [← hPc]; rfl
  obtain ⟨hF, hφ⟩ := h4 β b4 (PF.coupled β hβ) (Dyn.refP ν β) _ rfl rfl
  obtain ⟨⟨hFd, -⟩, -, -, -, hFy⟩ := hF
  have hFa : R10.pairFormDomain (PF.coupled β hβ).ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain hFd
  obtain ⟨-, -, B1, -, -⟩ := h5 β hβ b5 _ rfl
  have hcp := hN.centralPair β hβ
  have hSje : Sj = cauchyRes (PF.coupled β hβ).res (lam j β : ℂ) (refA ν β / 8) (lam j β : ℂ) := by
    rw [hSj, mc2, he]
  obtain ⟨hprn, hprb⟩ := h3 β b3 (PF.coupled β hβ) j hj Sj (Or.inl hSje)
  have hcore := Sj_core (PF.five β hβ) hω (M := M) (H := H) (J := J) (Kg := Kg) hK1 hP1 hjs hja
    (by rw [he, he]; linarith) (by rw [he, he]; linarith) (by rw [he]; linarith) hSj hSA hFa
    (hFy.trans (mul_le_mul_of_nonneg_right K4 hP0.le))
    (fun h V hV => by
      obtain ⟨g1, g2, g3, g4⟩ := h1 β b1 (PF.coupled β hβ) h V (by rw [hV, hPc])
      exact ⟨up (norm_nonneg h) K1 g1, g2, up (norm_nonneg h) K1 g3, upP (norm_nonneg h) K1 g4⟩)
    (fun h V hV => by
      obtain ⟨g1, g2, g3, g4⟩ := h2 β b2 (PF.coupled β hβ) j hj h _ V rfl (Or.inl (by rw [hV, hQc, hSje]))
      exact ⟨up (norm_nonneg h) K2 g1, g2, up (norm_nonneg h) K2 g3, upP (norm_nonneg h) K2 g4⟩)
    (hprn.trans K3)
    (fun G g hg => by
      obtain ⟨g1, g2⟩ := hprb G g hg
      exact ⟨g1, upP (preparedLow_nonneg hP0 hg) K3 g2⟩)
    (fun i hi => by
      have hph : ∀ (l : ℝ), (PF.coupled β hβ).linOp ((PF.five β hβ).phi i) =
          (l : ℂ) • ((PF.five β hβ).phi i : H2Space (refA ν β)) →
          (l = lam .weak β ∧ ‖((PF.five β hβ).phi i : H2Space (refA ν β))‖ = 1 ∨
            l = lam .amp β ∧ ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 0 = 1) →
          pinObs (PF.coupled β hβ) ω M ((PF.five β hβ).phi i : H2Space (refA ν β)) ≤ 2 * K / Dyn.refP ν β := by
        intro l hl1 hl2
        obtain ⟨k1, -, -, k2⟩ := hφ l _ hl1 hl2 _ _ rfl rfl
        have k3 := div_le_div_of_nonneg_right K4 hP0.le
        have k4 : 2 * K / Dyn.refP ν β = K / Dyn.refP ν β + K / Dyn.refP ν β := by ring
        unfold pinObs
        rw [k4]
        exact add_le_add (k2.trans k3) (k1.trans k3)
      rcases hi with rfl | rfl
      · exact ⟨B1.psi_le.trans K5, B1.phi_le.trans K5, hph _ hcp.eigS (Or.inl ⟨rfl, hcp.normS⟩)⟩
      · exact ⟨B1.psi_le'.trans K5, B1.phi_le'.trans K5, hph _ hcp.eigA (Or.inr ⟨rfl, hcp.normA⟩)⟩)
  obtain ⟨k1, k2, k3, k4⟩ := hcore
  -- the resolvent set of the artificial operator near `λ_j`
  obtain ⟨a1, a2, -, -, -⟩ := h7 β hβ b7
  have hart : ∀ᶠ z in 𝓝[≠] ((PF.five β hβ).eig j : ℂ), z ∈ nonEig (PF.five β hβ).artOp := by
    have e1 : ∀ᶠ z in 𝓝[≠] ((PF.five β hβ).eig j : ℂ), dist z ((PF.five β hβ).eig j : ℂ) < refA ν β / 8 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hp.pos)
    filter_upwards [e1, self_mem_nhdsWithin] with z q1 q2
    have hzU := hp.disc z q1.le q2
    refine a1 z (a2 z ?_ fun i hi h => ?_)
    · have h8 := Complex.abs_re_le_norm (z - ((PF.five β hβ).eig j : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re, he] at h8
      rw [dist_eq_norm, he] at q1
      linarith [(abs_le.mp (h8.trans q1.le)).1]
    · have h8 : (((PF.five β hβ).eig i : ℝ) : ℂ) ∉ nonEig (PF.coupled β hβ).linOp := by
        rw [he]
        refine (hSp.spec _ ?_).mpr ⟨i, rfl⟩
        rw [Complex.ofReal_re]
        cases i
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        all_goals linarith [hSp.frame12, hSp.frame2_fast]
      rw [← h] at h8
      exact h8 hzU
  -- the reduced resolvent
  have hS := Exact.sphere_sub (PF.five β hβ) j
  have hred : (∀ g, ∃ hm : Sj g ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
      ((PF.five β hβ).eig j : ℂ) • Sj g - (PF.coupled β hβ).linOp ⟨Sj g, hm⟩ =
        g - projMode (PF.five β hβ) j g) ∧
      Sj * projMode (PF.five β hβ) j = 0 ∧ projMode (PF.five β hβ) j * Sj = 0 := by
    rw [hSj, projMode_eq_rieszP]
    obtain ⟨z1, z2⟩ := cauchyRes_rieszP_zero (PF.coupled β hβ).hres (PF.coupled β hβ).hres_open
      (PF.coupled β hβ).hres_diff (PF.coupled β hβ).hres_cpt ((PF.five β hβ).hrad_pos j) hS
      (Exact.disc_sub (PF.five β hβ) j)
    exact ⟨fun g => cauchyRes_T (PF.coupled β hβ).hres ((PF.five β hβ).hrad_pos j) hS
      ((PF.coupled β hβ).hres_diff.continuousOn.mono hS) (z := ((PF.five β hβ).eig j : ℂ))
      (by rw [dist_self]; exact (PF.five β hβ).hrad_pos j) g, z1, z2⟩
  refine ⟨hred, ?_, fun RA hRA => ⟨hart, ?_⟩, k1, ?_, ?_, ?_⟩
  · obtain ⟨RA, _, _, _, hRA, -⟩ := art_isSectorial (PF.five β hβ)
    exact ⟨RA, hRA.resolvent⟩
  · rw [hSA, hSj]
    exact art_limit (PF.five β hβ) hjs hja (by rw [he]; linarith) hart hRA
  · rw [hNK]; exact k2
  · rw [hNK]; exact k3
  · rw [hNK]; exact k4

end Family

end ThermoBlowup.HalfDisc
