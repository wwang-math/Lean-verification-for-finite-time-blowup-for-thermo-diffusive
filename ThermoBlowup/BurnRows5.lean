/-
Copyright (c) 2026. All rights reserved.

# Compact low-frequency burning band (Corollary `burncompactv4:rows`, paper lines 13439–13528)

Proves **Corollary `burncompactv4:rows`** for the constructed family (`hF : ColdFamily K K'`):
for fixed `ν ∈ [1/2, 1)`, `B > 1`, `0 < ρ ≤ 1/32`, `0 < γ < ρ/16` (in particular any
`0 < γ < min (ρ/16, c_strip/8)`), fixed width `M > 0`, and admissible pin weight `ω`, for all
large `β`:

1. On the open neighborhood `U_box = {|Re w| < 2γ a, ‖w‖ < (B + 1) a}` of width `c_d a` around
   `{|Re z| ≤ γ a, |Im z| ≤ B a}` (`c_d = min (γ/2) (ρ/16)`), the reduced resolvent
   `R_Q := SpecChain.reducedRes R (ρ * a)` is holomorphic, equals `R w * Q_c` (`Q_c = 1 - Π_s - Π_amp`)
   at every resolvent point `w ∈ U_box ∩ nonEig 𝓛`, and `rieszP R 0 (ρ * a) = projS + projA =
   rieszP R 0 ((ρ / 16) * a)`.
2. For every `z` with `|Re z| ≤ γ a`, `|Im z| ≤ B a`, every `j ∈ {0, 1, 2}`, and every `h ∈ X`:
   * `‖∂_z^j [R_Q(z) C_r h]‖_{X²} ≤ C_N a^{D_N} a^{-j-1/2} ‖h‖`,
   * `∂_z^j [R_Q(z) C_r h] ∈ pairFormDomain ha` and
     `‖∂_z^j [R_Q(z) C_r h]‖_{Y₀} ≤ C_N a^{D_N} a^{-j} ‖h‖`,
   * `‖ℓ ∂_z^j [R_Q(z) C_r h]‖ ≤ C_N a^{D_N} P⁻¹ a^{-j} ‖h‖` and
     `ℓ ∂_z^j [R_Q(z) C_r h] = ∂_z^j [ℓ R_Q(·) C_r h](z)`,
   * the filtered row `(W_z, k_z, v_z)` satisfies `∂_z^j W_z ∈ pairFormDomain ha` and
     `‖∂_z^j W_z‖_{Y₀} + ‖∂_z^j k_z‖ + ‖∂_z^j v_z‖ ≤ C_N a^{D_N} a^{-j} ‖h‖`.

Architecture:
* Section 1 (`CompactStripGeom`): geometry of `compactBoxOpen γ B a`, `compactOutOpen ρ γ B a`,
  two-chart Cauchy disc inclusions (`‖z‖ ≤ ρa/4` vs `‖z‖ > ρa/4`), and `w + P` lower bound.
* Section 2 (`CompactCauchyAt`): standalone two-chart Cauchy derivative transfer
  `burncompact_cauchy_at` (no `ColdFamily`/`mZero`/`Pstar` in scope).
* Section 3 (`CompactAnnulusFamily`): unprojected `j = 0` burning bounds on the compact annulus
  `a • 𝒦 = {|Re z| ≤ 2γ a, (ρ/8) a ≤ ‖z‖ ≤ (B + 1) a}` (`burncompact_annulus_family`).
* Section 4 (`BurnCompactRowsFamily`): **Corollary `burncompactv4:rows`** (`burncompactv4_rows_family`).
-/
import ThermoBlowup.BurnRows5c
import ThermoBlowup.BurnRows4
import ThermoBlowup.BurnRows2
import ThermoBlowup.FLLocalized
import ThermoBlowup.FLAnnulusRatio
import ThermoBlowup.LowKernelsFamily
import ThermoBlowup.RedFamilyCor
import ThermoBlowup.SpecChain10
import ThermoBlowup.HotFuelFamily
import ThermoBlowup.GaussCloseFamily
import ThermoBlowup.RedOuterLocal

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnRows

open ThermoBlowup ThermoBlowup.R10

/-! ### Section 1: Geometry of the compact thin strip and two-chart Cauchy discs -/

section CompactStripGeom

/-- Open neighborhood `U_box = {|Re w| < 2γ a, ‖w‖ < (B + 1) a}` of the thin strip
`{|Re z| ≤ γ a, |Im z| ≤ B a}`. -/
def compactBoxOpen (γ B a : ℝ) : Set ℂ :=
  {w : ℂ | |w.re| < 2 * γ * a ∧ ‖w‖ < (B + 1) * a}

/-- Outer punctured neighborhood `U_out = {|Re w| < 2γ a, (ρ/8) a < ‖w‖ < (B + 1) a}`
contained in `a • 𝒦`. -/
def compactOutOpen (ρ γ B a : ℝ) : Set ℂ :=
  {w : ℂ | |w.re| < 2 * γ * a ∧ (ρ / 8) * a < ‖w‖ ∧ ‖w‖ < (B + 1) * a}

lemma isOpen_compactBoxOpen (γ B a : ℝ) : IsOpen (compactBoxOpen γ B a) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)

lemma isOpen_compactOutOpen (ρ γ B a : ℝ) : IsOpen (compactOutOpen ρ γ B a) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))

/-- Two-chart Cauchy disc inclusions for `c_d = min (γ / 2) (ρ / 16)`. -/
lemma compact_strip_disc_geom {ρ B γ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (_hB : 1 < B) (hγ0 : 0 < γ) (hγρ : γ < ρ / 16) (ha : 0 < a)
    {z : ℂ} (hre : |z.re| ≤ γ * a) (him : |z.im| ≤ B * a) :
    let c_d : ℝ := min (γ / 2) (ρ / 16)
    0 < c_d ∧
    closedBall z (c_d * a) ⊆ compactBoxOpen γ B a ∧
    (‖z‖ ≤ (ρ / 4) * a →
      closedBall z (c_d * a) ⊆ closedBall (0 : ℂ) (ρ * a / 2) ∧
      closedBall z (c_d * a) ⊆ ball (0 : ℂ) (ρ * a)) ∧
    ((ρ / 4) * a < ‖z‖ → closedBall z (c_d * a) ⊆ compactOutOpen ρ γ B a) := by
  intro c_d
  have hcd_pos : 0 < c_d := lt_min (by positivity) (by positivity)
  have hcd_γ : c_d ≤ γ / 2 := min_le_left _ _
  have hcd_ρ : c_d ≤ ρ / 16 := min_le_right _ _
  have hzn : ‖z‖ ≤ (γ + B) * a := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    linarith only [h1, hre, him]
  have hbox : closedBall z (c_d * a) ⊆ compactBoxOpen γ B a := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hwre : |w.re| ≤ |z.re| + ‖w - z‖ := by
      have h1 : w.re = z.re + (w - z).re := by simp
      rw [h1]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Complex.abs_re_le_norm _))
    have hwn : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
      have h1 : w = z + (w - z) := by ring
      conv_lhs => rw [h1]
      exact norm_add_le _ _
    refine ⟨?_, ?_⟩
    · nlinarith only [hwre, hre, hw, hcd_γ, hγ0, ha]
    · nlinarith only [hwn, hzn, hw, hcd_ρ, hγρ, hρ1, ha]
  refine ⟨hcd_pos, hbox, ?_, ?_⟩
  · intro hzle
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_closedBall_zero_iff]
      have hwn : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
        have h1 : w = z + (w - z) := by ring
        conv_lhs => rw [h1]
        exact norm_add_le _ _
      nlinarith only [hwn, hzle, hw, hcd_ρ, hρ0, ha]
    · rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have hwn : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
        have h1 : w = z + (w - z) := by ring
        conv_lhs => rw [h1]
        exact norm_add_le _ _
      nlinarith only [hwn, hzle, hw, hcd_ρ, hρ0, ha]
  · intro hzgt w hw
    have hmem := hbox hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hwn : ‖z‖ - ‖w - z‖ ≤ ‖w‖ := by
      have h1 := norm_sub_norm_le z (z - w)
      rw [sub_sub_cancel, norm_sub_rev] at h1
      exact h1
    refine ⟨hmem.1, ?_, hmem.2⟩
    nlinarith only [hwn, hzgt, hw, hcd_ρ, hρ0, ha]

/-- Uniform denominator bound for the filter `P / (w + P)` on `compactBoxOpen γ B a` when
`2 * (B + 1) * a ≤ P`. -/
lemma compact_box_shift_lower {γ B a P : ℝ} (hP0 : 0 < P)
    (h2BaP : 2 * (B + 1) * a ≤ P) {w : ℂ} (hw : w ∈ compactBoxOpen γ B a) :
    P / 2 ≤ ‖w + (P : ℂ)‖ ∧ w + (P : ℂ) ≠ 0 ∧ ‖(P : ℂ) / (w + (P : ℂ))‖ ≤ 2 := by
  have hden : P / 2 ≤ ‖w + (P : ℂ)‖ := by
    have h1 := norm_sub_norm_le (P : ℂ) (-w)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, add_comm] at h1
    linarith only [h1, hw.2, h2BaP]
  have hne : w + (P : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith only [hden, hP0])
  have hrat : ‖(P : ℂ) / (w + (P : ℂ))‖ ≤ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0,
      div_le_iff₀ (by linarith only [hden, hP0])]
    linarith only [hden]
  exact ⟨hden, hne, hrat⟩

/-- Cauchy derivative factor collapse on discs of radius `c_d * a` for `j ≤ 2`. -/
lemma compact_cauchy_factor_le {c_d a : ℝ} (hcd : 0 < c_d) (ha1 : 1 ≤ a) {j : ℕ} (hj : j ≤ 2) :
    (j.factorial : ℝ) / (c_d * a) ^ j ≤ (2 / min (c_d ^ 2) 1) * a ^ (-(j : ℝ)) := by
  have ha : 0 < a := by linarith only [ha1]
  have hmin_pos : 0 < min (c_d ^ 2) 1 := lt_min (by positivity) one_pos
  have hcd_pow : min (c_d ^ 2) 1 ≤ c_d ^ j := by
    interval_cases j
    · simp only [pow_zero]; exact min_le_right _ _
    · rw [pow_one]
      rcases le_or_gt c_d 1 with h1 | h1
      · exact (min_le_left _ _).trans (by nlinarith only [h1, hcd])
      · exact (min_le_right _ _).trans h1.le
    · exact min_le_left _ _
  have hfac : (j.factorial : ℝ) ≤ 2 := by
    interval_cases j <;> norm_num [Nat.factorial]
  have hrp : a ^ (-(j : ℝ)) = 1 / a ^ j := by
    rw [Real.rpow_neg ha.le, Real.rpow_natCast, one_div]
  rw [hrp, mul_pow]
  calc (j.factorial : ℝ) / (c_d ^ j * a ^ j)
      = ((j.factorial : ℝ) / c_d ^ j) * (1 / a ^ j) := by ring
    _ ≤ (2 / min (c_d ^ 2) 1) * (1 / a ^ j) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div₀ zero_le_two hfac hmin_pos hcd_pow

end CompactStripGeom

/-! ### Section 2: Standalone two-chart Cauchy derivative transfer for `burncompactv4:rows` -/

section CompactCauchyAt

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 2500000 in
/-- **Standalone two-chart Cauchy derivative transfer for Corollary `burncompactv4:rows`**:
combines the interior Cauchy bounds on `|w| ≤ ρa/2`, the exterior central subtraction from the
small circle `|w| = ρa/16`, and the unprojected compact-annulus bounds on `a • 𝒦`, to obtain
holomorphicity of `R_Q := SpecChain.reducedRes R (ρ * a)` on `compactBoxOpen γ B a` and all
`j ≤ 2` bounds on `{|Re z| ≤ γ a, |Im z| ≤ B a}`. -/
theorem burncompact_cauchy_at (Pr : CoupledProfile)
    {ha : 0 < a} (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν)
    {ω w' : ℝ → ℝ} {ρ B γ P M M₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hB : 1 < B) (hγ0 : 0 < γ) (hγρ : γ < ρ / 16)
    (hP0 : 0 < P) (_hM₁_ge1 : 1 ≤ M₁) (hM_le_M₁ : M ≤ M₁)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (h2BaP : 2 * (B + 1) * a ≤ P)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))))
    {Fa : 𝓗 × 𝓗} (hFa_dom : R10.pairFormDomain ha Fa)
    {C_Fa : ℝ} (hCFa0 : 0 ≤ C_Fa) (hFa_y0 : R10.y0Norm ha Pr P M₁ Fa ≤ C_Fa * P)
    (hS_big : sphere (0 : ℂ) (ρ * a) ⊆
      nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hS_small : sphere (0 : ℂ) ((ρ / 16) * a) ⊆
      nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hP_eq : rieszP R 0 (ρ * a) = rieszP R 0 ((ρ / 16) * a))
    (hOut_nonEig : ∀ w : ℂ, |w.re| ≤ 2 * γ * a → (ρ / 8) * a ≤ ‖w‖ → ‖w‖ ≤ (B + 1) * a →
      w ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    {C_in_amb C_in_mix C_in_pin D_in : ℝ}
    (hCinA : 0 ≤ C_in_amb) (hCinM : 0 ≤ C_in_mix) (hCinP : 0 ≤ C_in_pin) (hDin0 : 0 ≤ D_in)
    (hIn_bd : ∀ w ∈ closedBall (0 : ℂ) (ρ * a / 2), ∀ h : 𝓗,
      ‖cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)‖ ≤ C_in_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
      R10.y0Norm ha Pr P M₁ (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)) ≤ C_in_mix * a ^ D_in * ‖h‖ ∧
      ‖R10.pinX ha ω P w' (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h))‖ ≤ C_in_pin * a ^ D_in / P * ‖h‖)
    {C_sm_amb C_sm_mix C_sm_pin D_sm : ℝ}
    (hCsmA : 0 ≤ C_sm_amb) (hCsmM : 0 ≤ C_sm_mix) (hCsmP : 0 ≤ C_sm_pin) (_hDsm0 : 0 ≤ D_sm)
    (hCirc_small : ∀ w ∈ sphere (0 : ℂ) ((ρ / 16) * a), ∀ h : 𝓗,
      ‖R w (R10.burnSource ν Pr h)‖ ≤ C_sm_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
      R10.y0Norm ha Pr P M₁ (R w (R10.burnSource ν Pr h)) ≤ C_sm_mix * a ^ D_sm * ‖h‖ ∧
      ‖R10.pinX ha ω P w' (R w (R10.burnSource ν Pr h))‖ ≤ C_sm_pin * a ^ D_sm / P * ‖h‖)
    {C_an_amb C_an_mix C_an_pin D_an : ℝ}
    (hCanA : 0 ≤ C_an_amb) (hCanM : 0 ≤ C_an_mix) (hCanP : 0 ≤ C_an_pin) (_hDan0 : 0 ≤ D_an)
    (hAnn_bd : ∀ w : ℂ, |w.re| ≤ 2 * γ * a → (ρ / 8) * a ≤ ‖w‖ → ‖w‖ ≤ (B + 1) * a → ∀ h : 𝓗,
      ‖R w (R10.burnSource ν Pr h)‖ ≤ C_an_amb * a ^ D_an * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
      R10.y0Norm ha Pr P M₁ (R w (R10.burnSource ν Pr h)) ≤ C_an_mix * a ^ D_an * ‖h‖ ∧
      ‖R10.pinX ha ω P w' (R w (R10.burnSource ν Pr h))‖ ≤ C_an_pin * a ^ D_an / P * ‖h‖) :
    let c_d : ℝ := min (γ / 2) (ρ / 16)
    let D_tot : ℝ := max D_in (max D_sm D_an) + 1
    let C_0 : ℝ := (C_in_amb + C_sm_amb + C_an_amb) + (C_in_mix + C_sm_mix + C_an_mix) +
        (C_in_pin + C_sm_pin + C_an_pin)
    let C_N : ℝ := (2 / min (c_d ^ 2) 1) * (4 * C_0 + 4 * C_0 * (C_Fa + B + 2))
    let R_Q := SpecChain.reducedRes R (ρ * a)
    let Q_c := (1 : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) - rieszP R 0 (ρ * a)
    DifferentiableOn ℂ R_Q (compactBoxOpen γ B a) ∧
    (∀ w ∈ compactBoxOpen γ B a,
      w ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) →
      R_Q w = R w * Q_c) ∧
    (∀ z : ℂ, |z.re| ≤ γ * a → |z.im| ≤ B * a → ∀ j : ℕ, j ≤ 2 → ∀ h : 𝓗,
      let f : ℂ → 𝓗 × 𝓗 := fun w => R_Q w (R10.burnSource ν Pr h)
      let kf : ℂ → ℂ := fun w => R10.filterK ha ω P w' w (f w)
      let Wf : ℂ → 𝓗 × 𝓗 := fun w => R10.filterW ha ω P w' Fa w (f w)
      let vf : ℂ → ℂ := fun w => R10.filterV ha ω P w' w (f w)
      ‖iteratedDeriv j f z‖ ≤ C_N * a ^ D_tot * a ^ (-(j : ℝ) - 1 / 2) * ‖h‖ ∧
      R10.pairFormDomain ha (iteratedDeriv j f z) ∧
      R10.y0Norm ha Pr P M (iteratedDeriv j f z) ≤ C_N * a ^ D_tot * a ^ (-(j : ℝ)) * ‖h‖ ∧
      ‖R10.pinX ha ω P w' (iteratedDeriv j f z)‖ ≤ C_N * a ^ D_tot / P * a ^ (-(j : ℝ)) * ‖h‖ ∧
      R10.pinX ha ω P w' (iteratedDeriv j f z) =
        iteratedDeriv j (fun w => R10.pinX ha ω P w' (f w)) z ∧
      R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
      R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
        C_N * a ^ D_tot * a ^ (-(j : ℝ)) * ‖h‖) := by
  intro c_d D_tot C_0 C_N R_Q Q_c
  have hcd_pos : 0 < c_d := lt_min (by positivity) (by positivity)
  have hmin_pos : 0 < min (c_d ^ 2) 1 := lt_min (by positivity) one_pos
  have hρa_pos : 0 < ρ * a := mul_pos hρ0 ha
  have hsm_pos : 0 < (ρ / 16) * a := by positivity
  have hRc_big : ContinuousOn R (sphere (0 : ℂ) (ρ * a)) := hRd.continuousOn.mono hS_big
  have hRc_sm : ContinuousOn R (sphere (0 : ℂ) ((ρ / 16) * a)) := hRd.continuousOn.mono hS_small
  have hUout_open : IsOpen (compactOutOpen ρ γ B a) := isOpen_compactOutOpen ρ γ B a
  have hUout_sub : compactOutOpen ρ γ B a ⊆
      nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := fun w hw =>
    hOut_nonEig w hw.1.le hw.2.1.le hw.2.2.le
  -- 1. Formula `R_Q w = R w * Q_c` at every resolvent point
  have hRQ_eq : ∀ w ∈ compactBoxOpen γ B a,
      w ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) →
      R_Q w = R w * Q_c := fun w _ hw =>
    SpecChain.reducedRes_eq_mul_Q HR hρa_pos hS_big hRc_big hw
  -- 2. Holomorphicity of `R_Q` on `compactBoxOpen γ B a`
  have hRQ_diff : DifferentiableOn ℂ R_Q (compactBoxOpen γ B a) := by
    intro w hw
    by_cases hlt : ‖w‖ < ρ * a
    · have hwb : w ∈ ball (0 : ℂ) (ρ * a) := by simpa [mem_ball_zero_iff] using hlt
      have hev : R_Q =ᶠ[𝓝 w] cauchyRes R 0 (ρ * a) := by
        filter_upwards [isOpen_ball.mem_nhds hwb] with u hu
        have hun : ‖u‖ < ρ * a := by simpa [mem_ball_zero_iff] using hu
        simp only [R_Q, SpecChain.reducedRes, hun, ↓reduceIte]
      have hns : w ∉ sphere (0 : ℂ) (ρ * a) := fun h => by
        rw [mem_sphere_zero_iff_norm] at h; linarith only [h, hlt]
      exact ((differentiableAt_cauchyRes hρa_pos.le hRc_big hns).congr_of_eventuallyEq
        hev).differentiableWithinAt
    · have hge : ρ * a ≤ ‖w‖ := not_lt.mp hlt
      have hwout : w ∈ compactOutOpen ρ γ B a := ⟨hw.1, by nlinarith only [hge, hρ0, ha], hw.2⟩
      have hev : R_Q =ᶠ[𝓝 w] fun u => R u * Q_c := by
        filter_upwards [hUout_open.mem_nhds hwout] with u hu
        exact hRQ_eq u ⟨hu.1, hu.2.2⟩ (hUout_sub hu)
      have hRda : DifferentiableAt ℂ R w :=
        (hRd.mono hUout_sub).differentiableAt (hUout_open.mem_nhds hwout)
      exact ((hRda.mul (differentiableAt_const Q_c)).congr_of_eventuallyEq hev).differentiableWithinAt
  refine ⟨hRQ_diff, hRQ_eq, ?_⟩
  -- Monotonicity of `y0Norm` from width `M₁` down to `M`, and `stripSup` / `√E` extraction from `y0Norm`
  have hM_mono : ∀ V : 𝓗 × 𝓗, R10.pairFormDomain ha V →
      R10.y0Norm ha Pr P M V ≤ R10.y0Norm ha Pr P M₁ V := fun V hV => by
    unfold R10.y0Norm
    have hP1 : 1 ≤ P := by nlinarith only [h2BaP, hB, ha1]
    have hs : R10.stripSup ha P M V ≤ R10.stripSup ha P M₁ V :=
      R10.stripSup_le (R10.stripSup_nonneg ha P M₁ V) fun x hx => by
        have hx1 : x ∈ R10.obsStrip P M₁ :=
          ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM_le_M₁ (Real.log_nonneg hP1))⟩
        exact ⟨R10.norm_ouRep_fst_le_stripSup hP0 hV hx1, R10.norm_ouRep_snd_le_stripSup hP0 hV hx1⟩
    linarith only [hs]
  have hstrip_le_y0 : ∀ V : 𝓗 × 𝓗, R10.stripSup ha P M₁ V ≤ R10.y0Norm ha Pr P M₁ V := fun V => by
    unfold R10.y0Norm
    have hnn : 0 ≤ a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ := by positivity
    linarith only [hnn]
  have hE_le_y0 : ∀ V : 𝓗 × 𝓗,
      a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ ≤ R10.y0Norm ha Pr P M₁ V := fun V => by
    unfold R10.y0Norm
    have hnn : 0 ≤ R10.stripSup ha P M₁ V := R10.stripSup_nonneg ha P M₁ V
    linarith only [hnn]
  have hFa_strip : R10.stripSup ha P M₁ Fa ≤ C_Fa * P := (hstrip_le_y0 Fa).trans hFa_y0
  have hFa_E : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Fa.1‖ ≤ C_Fa * P :=
    (hE_le_y0 Fa).trans hFa_y0
  have hC0_nn : 0 ≤ C_0 := by dsimp only [C_0]; linarith only [hCinA, hCsmA, hCanA, hCinM, hCsmM, hCanM, hCinP, hCsmP, hCanP]
  have hD0_eq : max D_in (max D_sm D_an) = D_tot - 1 := by dsimp only [D_tot]; ring
  have ha_in : a ^ D_in ≤ a ^ (D_tot - 1) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp only [D_tot]; linarith only [le_max_left D_in (max D_sm D_an)])
  have ha_sm : a ^ D_sm ≤ a ^ (D_tot - 1) :=
    Real.rpow_le_rpow_of_exponent_le ha1
      (by dsimp only [D_tot]; linarith only [(le_max_left D_sm D_an).trans (le_max_right D_in _)])
  have ha_an : a ^ D_an ≤ a ^ (D_tot - 1) :=
    Real.rpow_le_rpow_of_exponent_le ha1
      (by dsimp only [D_tot]; linarith only [(le_max_right D_sm D_an).trans (le_max_right D_in _)])
  have ha_1 : (1 : ℝ) ≤ a ^ (D_tot - 1) :=
    Real.one_le_rpow ha1 (by dsimp only [D_tot]; linarith only [hDin0, le_max_left D_in (max D_sm D_an)])
  have ha_Dt : a ^ (D_tot - 1) * a = a ^ D_tot := by
    calc a ^ (D_tot - 1) * a = a ^ (D_tot - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ ((D_tot - 1) + 1) := (Real.rpow_add ha _ _).symm
      _ = a ^ D_tot := by congr 1; ring
  have ha_Dt_le : a ^ (D_tot - 1) ≤ a ^ D_tot :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp only [D_tot]; linarith only [])
  -- Exterior reduced bounds on `compactOutOpen ρ γ B a`
  have hOut_bd : ∀ w ∈ compactOutOpen ρ γ B a, ∀ h : 𝓗,
      let V := R w (Q_c (R10.burnSource ν Pr h))
      ‖V‖ ≤ C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
      R10.stripSup ha P M₁ V ≤ C_0 * a ^ (D_tot - 1) * ‖h‖ ∧
      a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ ≤ C_0 * a ^ (D_tot - 1) * ‖h‖ ∧
      ‖R10.pinX ha ω P w' V‖ ≤ C_0 * a ^ (D_tot - 1) / P * ‖h‖ := by
    intro w hw h V
    have hw_out_eq : V = R w (R10.burnSource ν Pr h) +
        cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h) := by
      have hwR := hUout_sub hw
      have hw_gt : (ρ / 16) * a < dist w 0 := by rw [dist_zero_right]; nlinarith only [hw.2.1, hρ0, ha]
      have h1 := resolvent_mul_one_sub_rieszP_out HR hsm_pos hS_small hRc_sm hw_gt hwR
      have h2 := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T (R10.burnSource ν Pr h)) h1
      simpa only [V, Q_c, hP_eq, mul_apply_eq_comp, add_apply] using h2
    have h2r : 2 * ((ρ / 16) * a) ≤ ‖w‖ := by linarith only [hw.2.1]
    have hfac_le1 : 2 * ((ρ / 16) * a) / ‖w‖ ≤ 1 := (div_le_one (by linarith only [h2r, hsm_pos])).mpr h2r
    have hfac_nn : 0 ≤ 2 * ((ρ / 16) * a) / ‖w‖ := by positivity
    obtain ⟨hc1, hcdom, hc2, hc3, _, hc4⟩ := cauchyRes_out_bounds Pr ha hν1 hν2 hν0 hP0 hω hωs
      hsm_pos HR hS_small hRc_sm
      (B_amb := C_sm_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖)
      (B_sup := C_sm_mix * a ^ D_sm * ‖h‖)
      (B_E := C_sm_mix * a ^ D_sm * ‖h‖)
      (B_pin := C_sm_pin * a ^ D_sm / P * ‖h‖)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun u hu => (hCirc_small u hu h).1)
      (fun u hu => (hstrip_le_y0 _).trans (hCirc_small u hu h).2.1)
      (fun u hu => (hE_le_y0 _).trans (hCirc_small u hu h).2.1)
      (fun u hu => (hCirc_small u hu h).2.2) h2r
    obtain ⟨ha1', ha2', ha3'⟩ := hAnn_bd w hw.1.le hw.2.1.le hw.2.2.le h
    have hr_dom : R10.pairFormDomain ha (R w (R10.burnSource ν Pr h)) :=
      R10.pairFormDomain.of_ouDomain (HR.mem w (hUout_sub hw) _)
    have hA_le : C_an_amb * a ^ D_an + C_sm_amb ≤ C_0 * a ^ (D_tot - 1) := by
      have h1 : C_an_amb * a ^ D_an ≤ C_an_amb * a ^ (D_tot - 1) :=
        mul_le_mul_of_nonneg_left ha_an hCanA
      have h2 : C_sm_amb ≤ C_sm_amb * a ^ (D_tot - 1) := le_mul_of_one_le_right hCsmA ha_1
      have h3 : C_an_amb + C_sm_amb ≤ C_0 := by
        dsimp only [C_0]; linarith only [hCinA, hCinM, hCsmM, hCanM, hCinP, hCsmP, hCanP]
      have h4 : (C_an_amb + C_sm_amb) * a ^ (D_tot - 1) ≤ C_0 * a ^ (D_tot - 1) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ha.le _)
      linarith only [h1, h2, h4]
    have hM_le : C_an_mix * a ^ D_an + C_sm_mix * a ^ D_sm ≤ C_0 * a ^ (D_tot - 1) := by
      have h1 : C_an_mix * a ^ D_an ≤ C_an_mix * a ^ (D_tot - 1) :=
        mul_le_mul_of_nonneg_left ha_an hCanM
      have h2 : C_sm_mix * a ^ D_sm ≤ C_sm_mix * a ^ (D_tot - 1) :=
        mul_le_mul_of_nonneg_left ha_sm hCsmM
      have h3 : C_an_mix + C_sm_mix ≤ C_0 := by
        dsimp only [C_0]; linarith only [hCinA, hCsmA, hCanA, hCinM, hCinP, hCsmP, hCanP]
      have h4 : (C_an_mix + C_sm_mix) * a ^ (D_tot - 1) ≤ C_0 * a ^ (D_tot - 1) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ha.le _)
      linarith only [h1, h2, h4]
    have hP_le : C_an_pin * a ^ D_an + C_sm_pin * a ^ D_sm ≤ C_0 * a ^ (D_tot - 1) := by
      have h1 : C_an_pin * a ^ D_an ≤ C_an_pin * a ^ (D_tot - 1) :=
        mul_le_mul_of_nonneg_left ha_an hCanP
      have h2 : C_sm_pin * a ^ D_sm ≤ C_sm_pin * a ^ (D_tot - 1) :=
        mul_le_mul_of_nonneg_left ha_sm hCsmP
      have h3 : C_an_pin + C_sm_pin ≤ C_0 := by
        dsimp only [C_0]; linarith only [hCinA, hCsmA, hCanA, hCinM, hCsmM, hCanM, hCinP]
      have h4 : (C_an_pin + C_sm_pin) * a ^ (D_tot - 1) ≤ C_0 * a ^ (D_tot - 1) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ha.le _)
      linarith only [h1, h2, h4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw_out_eq]
      have hc1' : ‖cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)‖ ≤
          C_sm_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
        hc1.trans (mul_le_of_le_one_left (by positivity) hfac_le1)
      calc ‖R w (R10.burnSource ν Pr h) + cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)‖
          ≤ ‖R w (R10.burnSource ν Pr h)‖ + ‖cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)‖ :=
            norm_add_le _ _
        _ ≤ C_an_amb * a ^ D_an * a ^ (-(1 / 2 : ℝ)) * ‖h‖ + C_sm_amb * a ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
            add_le_add ha1' hc1'
        _ = (C_an_amb * a ^ D_an + C_sm_amb) * (a ^ (-(1 / 2 : ℝ)) * ‖h‖) := by ring
        _ ≤ C_0 * a ^ (D_tot - 1) * (a ^ (-(1 / 2 : ℝ)) * ‖h‖) :=
            mul_le_mul_of_nonneg_right hA_le (by positivity)
        _ = C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖ := by ring
    · rw [hw_out_eq]
      have hc2' : R10.stripSup ha P M₁ (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)) ≤
          C_sm_mix * a ^ D_sm * ‖h‖ :=
        hc2.trans (mul_le_of_le_one_left (by positivity) hfac_le1)
      have ha_s : R10.stripSup ha P M₁ (R w (R10.burnSource ν Pr h)) ≤ C_an_mix * a ^ D_an * ‖h‖ :=
        (hstrip_le_y0 _).trans ha2'
      calc R10.stripSup ha P M₁ (R w (R10.burnSource ν Pr h) +
              cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h))
          ≤ R10.stripSup ha P M₁ (R w (R10.burnSource ν Pr h)) +
            R10.stripSup ha P M₁ (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)) :=
            R10.stripSup_add_le hP0 hr_dom hcdom
        _ ≤ C_an_mix * a ^ D_an * ‖h‖ + C_sm_mix * a ^ D_sm * ‖h‖ := add_le_add ha_s hc2'
        _ = (C_an_mix * a ^ D_an + C_sm_mix * a ^ D_sm) * ‖h‖ := by ring
        _ ≤ C_0 * a ^ (D_tot - 1) * ‖h‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg h)
    · rw [hw_out_eq]
      have hc3' : a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)).1‖ ≤
          C_sm_mix * a ^ D_sm * ‖h‖ :=
        hc3.trans (mul_le_of_le_one_left (by positivity) hfac_le1)
      have ha_e : a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w (R10.burnSource ν Pr h)).1‖ ≤ C_an_mix * a ^ D_an * ‖h‖ :=
        (hE_le_y0 _).trans ha2'
      calc a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w (R10.burnSource ν Pr h) +
              cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)).1‖
          = a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w (R10.burnSource ν Pr h)).1 +
              (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)).1‖ := by
            rw [Prod.fst_add, map_add]
        _ ≤ a ^ (-(1 / 4 : ℝ)) *
            (‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w (R10.burnSource ν Pr h)).1‖ +
              ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)).1‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg ha.le _)
        _ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w (R10.burnSource ν Pr h)).1‖ +
            a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h)).1‖ := by
            ring
        _ ≤ C_an_mix * a ^ D_an * ‖h‖ + C_sm_mix * a ^ D_sm * ‖h‖ := add_le_add ha_e hc3'
        _ = (C_an_mix * a ^ D_an + C_sm_mix * a ^ D_sm) * ‖h‖ := by ring
        _ ≤ C_0 * a ^ (D_tot - 1) * ‖h‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg h)
    · rw [hw_out_eq, R10.pinX_add hP0 hω hωs hr_dom.2 hcdom.2]
      have hc4' : ‖R10.pinX ha ω P w' (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h))‖ ≤
          C_sm_pin * a ^ D_sm / P * ‖h‖ :=
        hc4.trans (mul_le_of_le_one_left (by positivity) hfac_le1)
      calc ‖R10.pinX ha ω P w' (R w (R10.burnSource ν Pr h)) +
            R10.pinX ha ω P w' (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h))‖
          ≤ ‖R10.pinX ha ω P w' (R w (R10.burnSource ν Pr h))‖ +
            ‖R10.pinX ha ω P w' (cauchyRes R 0 ((ρ / 16) * a) w (R10.burnSource ν Pr h))‖ :=
            norm_add_le _ _
        _ ≤ C_an_pin * a ^ D_an / P * ‖h‖ + C_sm_pin * a ^ D_sm / P * ‖h‖ := add_le_add ha3' hc4'
        _ = (C_an_pin * a ^ D_an + C_sm_pin * a ^ D_sm) / P * ‖h‖ := by ring
        _ ≤ C_0 * a ^ (D_tot - 1) / P * ‖h‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hP_le hP0.le) (norm_nonneg h)
  -- Helper: pointwise filtered bounds at any `w ∈ compactBoxOpen γ B a` from `stripSup`, `√E`, `pin`
  have hfilt_at : ∀ (w : ℂ) (V : 𝓗 × 𝓗) (h : 𝓗),
      w ∈ compactBoxOpen γ B a → R10.pairFormDomain ha V →
      R10.stripSup ha P M₁ V ≤ C_0 * a ^ (D_tot - 1) * ‖h‖ →
      a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ ≤ C_0 * a ^ (D_tot - 1) * ‖h‖ →
      ‖R10.pinX ha ω P w' V‖ ≤ C_0 * a ^ (D_tot - 1) / P * ‖h‖ →
      R10.stripSup ha P M₁ (R10.filterW ha ω P w' Fa w V) ≤
          (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ ∧
      a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.filterW ha ω P w' Fa w V).1‖ ≤
          (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ ∧
      ‖R10.filterK ha ω P w' w V‖ ≤ 2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ ∧
      ‖R10.filterV ha ω P w' w V‖ ≤ 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖ := by
    intro w V h hw hV hVs hVE hVp
    obtain ⟨_, _, hPrat⟩ := compact_box_shift_lower hP0 h2BaP hw
    have hk_bd : ‖R10.filterK ha ω P w' w V‖ ≤ 2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ := by
      unfold R10.filterK; rw [norm_mul]
      calc ‖(P : ℂ) / (w + (P : ℂ))‖ * ‖R10.pinX ha ω P w' V‖
          ≤ 2 * (C_0 * a ^ (D_tot - 1) / P * ‖h‖) := mul_le_mul hPrat hVp (norm_nonneg _) zero_le_two
        _ = 2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ := by ring
    have hv_bd : ‖R10.filterV ha ω P w' w V‖ ≤ 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖ := by
      unfold R10.filterV; rw [norm_mul]
      calc ‖w‖ * ‖R10.filterK ha ω P w' w V‖
          ≤ ((B + 1) * a) * (2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖) :=
            mul_le_mul hw.2.le hk_bd (norm_nonneg _) (by positivity)
        _ = 2 * (B + 1) * C_0 * (a ^ (D_tot - 1) * a) / P * ‖h‖ := by ring
        _ = 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖ := by rw [ha_Dt]
    have hWs : R10.stripSup ha P M₁ (R10.filterW ha ω P w' Fa w V) ≤
        (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ := by
      unfold R10.filterW
      have h1 := R10.stripSup_sub_le (M := M₁) hP0 hV (hFa_dom.smul (R10.filterK ha ω P w' w V))
      have h2 := R10.stripSup_smul_le (M := M₁) hP0 (R10.filterK ha ω P w' w V) hFa_dom
      have h3 : ‖R10.filterK ha ω P w' w V‖ * R10.stripSup ha P M₁ Fa ≤
          2 * C_0 * C_Fa * a ^ (D_tot - 1) * ‖h‖ := by
        calc ‖R10.filterK ha ω P w' w V‖ * R10.stripSup ha P M₁ Fa
            ≤ (2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖) * (C_Fa * P) :=
              mul_le_mul hk_bd hFa_strip (R10.stripSup_nonneg _ _ _ _) (by positivity)
          _ = 2 * C_0 * C_Fa * a ^ (D_tot - 1) * ‖h‖ := by field_simp [hP0.ne']
      linarith only [h1, h2, h3, hVs]
    have hWE : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.filterW ha ω P w' Fa w V).1‖ ≤
        (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ := by
      unfold R10.filterW
      have hsub : (V - R10.filterK ha ω P w' w V • Fa).1 = V.1 - R10.filterK ha ω P w' w V • Fa.1 := rfl
      rw [hsub, map_sub, map_smul]
      have htri : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1 - R10.filterK ha ω P w' w V • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Fa.1‖ ≤
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ + ‖R10.filterK ha ω P w' w V‖ * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Fa.1‖ := by
        simpa only [norm_smul] using norm_sub_le ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1)
          (R10.filterK ha ω P w' w V • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Fa.1)
      have h3 : ‖R10.filterK ha ω P w' w V‖ *
          (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Fa.1‖) ≤
          2 * C_0 * C_Fa * a ^ (D_tot - 1) * ‖h‖ := by
        calc _ ≤ (2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖) * (C_Fa * P) :=
              mul_le_mul hk_bd hFa_E (by positivity) (by positivity)
          _ = 2 * C_0 * C_Fa * a ^ (D_tot - 1) * ‖h‖ := by field_simp [hP0.ne']
      have h4 := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))
      linarith only [h4, hVE, h3]
    exact ⟨hWs, hWE, hk_bd, hv_bd⟩
  -- 3. Now prove the `j ≤ 2` bounds at each `z` in `{|Re z| ≤ γ a, |Im z| ≤ B a}`
  intro z hre him j hj h f kf Wf vf
  obtain ⟨_, hball_box, hcase_in, hcase_out⟩ := compact_strip_disc_geom hρ0 hρ1 hB hγ0 hγρ ha hre him
  let rd : ℝ := c_d * a
  have hrd : 0 < rd := mul_pos hcd_pos ha
  have hcau := compact_cauchy_factor_le hcd_pos ha1 hj
  have hP_ge1 : 1 ≤ P := by nlinarith only [h2BaP, hB, ha1]
  have hinvP_le1 : 1 / P ≤ 1 := (div_le_one hP0).mpr hP_ge1
  have hrp_half : a ^ (-(1 / 2 : ℝ)) * a ^ (-(j : ℝ)) = a ^ (-(j : ℝ) - 1 / 2) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have hC0_le_CN : (2 / min (c_d ^ 2) 1) * (2 * C_0) ≤ C_N := by
    dsimp only [C_N]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hC0_nn, hCFa0, hB]) (by positivity)
  have hCf_le_CN : (2 / min (c_d ^ 2) 1) * (2 * C_0 + 4 * C_0 * C_Fa + 2 * C_0 + 2 * (B + 1) * C_0) ≤ C_N := by
    dsimp only [C_N]
    have h1 : 2 * C_0 + 4 * C_0 * C_Fa + 2 * C_0 + 2 * (B + 1) * C_0 ≤
        4 * C_0 + 4 * C_0 * (C_Fa + B + 2) := by nlinarith only [hC0_nn, hCFa0, hB]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have ha_rpj_nn : 0 ≤ a ^ (-(j : ℝ)) := Real.rpow_nonneg ha.le _
  have ha_rpjh_nn : 0 ≤ a ^ (-(j : ℝ) - 1 / 2) := Real.rpow_nonneg ha.le _
  have ha_Dt_nn : 0 ≤ a ^ D_tot := Real.rpow_nonneg ha.le _
  have ha_Dt1_nn : 0 ≤ a ^ (D_tot - 1) := Real.rpow_nonneg ha.le _
  -- Common collapse lemma from Cauchy sphere bounds to the 5 target inequalities
  have hcollapse :
      (‖iteratedDeriv j f z‖ ≤ (j.factorial : ℝ) * (C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖) / rd ^ j ∧
       R10.pairFormDomain ha (iteratedDeriv j f z) ∧
       R10.y0Norm ha Pr P M₁ (iteratedDeriv j f z) ≤ (j.factorial : ℝ) * (2 * C_0 * a ^ (D_tot - 1) * ‖h‖) / rd ^ j ∧
       ‖R10.pinX ha ω P w' (iteratedDeriv j f z)‖ ≤ (j.factorial : ℝ) * (C_0 * a ^ (D_tot - 1) / P * ‖h‖) / rd ^ j ∧
       R10.pinX ha ω P w' (iteratedDeriv j f z) = iteratedDeriv j (fun w => R10.pinX ha ω P w' (f w)) z ∧
       R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
       R10.y0Norm ha Pr P M₁ (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
         (j.factorial : ℝ) * ((2 * C_0 + 4 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ +
           2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ + 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖) / rd ^ j) →
      ‖iteratedDeriv j f z‖ ≤ C_N * a ^ D_tot * a ^ (-(j : ℝ) - 1 / 2) * ‖h‖ ∧
      R10.pairFormDomain ha (iteratedDeriv j f z) ∧
      R10.y0Norm ha Pr P M (iteratedDeriv j f z) ≤ C_N * a ^ D_tot * a ^ (-(j : ℝ)) * ‖h‖ ∧
      ‖R10.pinX ha ω P w' (iteratedDeriv j f z)‖ ≤ C_N * a ^ D_tot / P * a ^ (-(j : ℝ)) * ‖h‖ ∧
      R10.pinX ha ω P w' (iteratedDeriv j f z) = iteratedDeriv j (fun w => R10.pinX ha ω P w' (f w)) z ∧
      R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
      R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
        C_N * a ^ D_tot * a ^ (-(j : ℝ)) * ‖h‖ := by
    rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, h2, ?_, ?_, h5, h6, ?_⟩
    · calc ‖iteratedDeriv j f z‖
          ≤ ((j.factorial : ℝ) / rd ^ j) * (C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖) := by
            linarith only [h1, show (j.factorial : ℝ) * (C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖) / rd ^ j =
              ((j.factorial : ℝ) / rd ^ j) * (C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖) by ring]
        _ ≤ ((2 / min (c_d ^ 2) 1) * a ^ (-(j : ℝ))) * (C_0 * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) * ‖h‖) :=
            mul_le_mul hcau (by gcongr) (by positivity) (by positivity)
        _ = ((2 / min (c_d ^ 2) 1) * C_0) * a ^ D_tot * (a ^ (-(1 / 2 : ℝ)) * a ^ (-(j : ℝ))) * ‖h‖ := by ring
        _ ≤ C_N * a ^ D_tot * a ^ (-(j : ℝ) - 1 / 2) * ‖h‖ := by
            rw [hrp_half]
            have hC1 : (2 / min (c_d ^ 2) 1) * C_0 ≤ C_N :=
              (mul_le_mul_of_nonneg_left (by linarith only [hC0_nn]) (by positivity)).trans hC0_le_CN
            gcongr
    · refine (hM_mono _ h2).trans ?_
      calc R10.y0Norm ha Pr P M₁ (iteratedDeriv j f z)
          ≤ ((j.factorial : ℝ) / rd ^ j) * (2 * C_0 * a ^ (D_tot - 1) * ‖h‖) := by
            linarith only [h3, show (j.factorial : ℝ) * (2 * C_0 * a ^ (D_tot - 1) * ‖h‖) / rd ^ j =
              ((j.factorial : ℝ) / rd ^ j) * (2 * C_0 * a ^ (D_tot - 1) * ‖h‖) by ring]
        _ ≤ ((2 / min (c_d ^ 2) 1) * a ^ (-(j : ℝ))) * (2 * C_0 * a ^ D_tot * ‖h‖) :=
            mul_le_mul hcau (by gcongr) (by positivity) (by positivity)
        _ = ((2 / min (c_d ^ 2) 1) * (2 * C_0)) * a ^ D_tot * a ^ (-(j : ℝ)) * ‖h‖ := by ring
        _ ≤ C_N * a ^ D_tot * a ^ (-(j : ℝ)) * ‖h‖ := by gcongr
    · calc ‖R10.pinX ha ω P w' (iteratedDeriv j f z)‖
          ≤ ((j.factorial : ℝ) / rd ^ j) * (C_0 * a ^ (D_tot - 1) / P * ‖h‖) := by
            linarith only [h4, show (j.factorial : ℝ) * (C_0 * a ^ (D_tot - 1) / P * ‖h‖) / rd ^ j =
              ((j.factorial : ℝ) / rd ^ j) * (C_0 * a ^ (D_tot - 1) / P * ‖h‖) by ring]
        _ ≤ ((2 / min (c_d ^ 2) 1) * a ^ (-(j : ℝ))) * (C_0 * a ^ D_tot / P * ‖h‖) :=
            mul_le_mul hcau (by gcongr) (by positivity) (by positivity)
        _ = ((2 / min (c_d ^ 2) 1) * C_0) * a ^ D_tot / P * a ^ (-(j : ℝ)) * ‖h‖ := by ring
        _ ≤ C_N * a ^ D_tot / P * a ^ (-(j : ℝ)) * ‖h‖ := by
            have hC1 : (2 / min (c_d ^ 2) 1) * C_0 ≤ C_N :=
              (mul_le_mul_of_nonneg_left (by linarith only [hC0_nn]) (by positivity)).trans hC0_le_CN
            gcongr
    · have hmonoW := hM_mono _ h6
      have hsum_le : (2 * C_0 + 4 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ +
          2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ + 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖ ≤
          (2 * C_0 + 4 * C_0 * C_Fa + 2 * C_0 + 2 * (B + 1) * C_0) * a ^ D_tot * ‖h‖ := by
        have ht1 : (2 * C_0 + 4 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ ≤
            (2 * C_0 + 4 * C_0 * C_Fa) * a ^ D_tot * ‖h‖ := by gcongr
        have ht2 : 2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ ≤ 2 * C_0 * a ^ D_tot * ‖h‖ := by
          calc _ = 2 * C_0 * a ^ (D_tot - 1) * (1 / P) * ‖h‖ := by ring
            _ ≤ 2 * C_0 * a ^ D_tot * 1 * ‖h‖ := by gcongr
            _ = _ := by ring
        have ht3 : 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖ ≤ 2 * (B + 1) * C_0 * a ^ D_tot * ‖h‖ := by
          calc _ = 2 * (B + 1) * C_0 * a ^ D_tot * (1 / P) * ‖h‖ := by ring
            _ ≤ 2 * (B + 1) * C_0 * a ^ D_tot * 1 * ‖h‖ := by gcongr
            _ = _ := by ring
        linarith only [ht1, ht2, ht3]
      have hstep : R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
          ((j.factorial : ℝ) / rd ^ j) *
            ((2 * C_0 + 4 * C_0 * C_Fa + 2 * C_0 + 2 * (B + 1) * C_0) * a ^ D_tot * ‖h‖) := by
        have h7' : R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
            ((j.factorial : ℝ) / rd ^ j) * ((2 * C_0 + 4 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ +
              2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ + 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖) := by
          linarith only [hmonoW, h7,
            show (j.factorial : ℝ) * ((2 * C_0 + 4 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ +
                2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ + 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖) / rd ^ j =
              ((j.factorial : ℝ) / rd ^ j) * ((2 * C_0 + 4 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ +
                2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ + 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖) by ring]
        exact h7'.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      calc R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖
          ≤ ((j.factorial : ℝ) / rd ^ j) *
              ((2 * C_0 + 4 * C_0 * C_Fa + 2 * C_0 + 2 * (B + 1) * C_0) * a ^ D_tot * ‖h‖) := hstep
        _ ≤ ((2 / min (c_d ^ 2) 1) * a ^ (-(j : ℝ))) *
              ((2 * C_0 + 4 * C_0 * C_Fa + 2 * C_0 + 2 * (B + 1) * C_0) * a ^ D_tot * ‖h‖) :=
            mul_le_mul_of_nonneg_right hcau (by positivity)
        _ = ((2 / min (c_d ^ 2) 1) * (2 * C_0 + 4 * C_0 * C_Fa + 2 * C_0 + 2 * (B + 1) * C_0)) *
              a ^ D_tot * a ^ (-(j : ℝ)) * ‖h‖ := by ring
        _ ≤ C_N * a ^ D_tot * a ^ (-(j : ℝ)) * ‖h‖ := by gcongr
  apply hcollapse
  by_cases hsmall : ‖z‖ ≤ (ρ / 4) * a
  · -- **Case 1 (Inner chart)**: `closedBall z rd ⊆ closedBall 0 (ρa/2) ⊆ ball 0 (ρa)`
    obtain ⟨hball_half, hball_big⟩ := hcase_in hsmall
    have hz_in : z ∈ ball (0 : ℂ) (ρ * a) := hball_big (mem_closedBall_self hrd.le)
    have hf_ev : f =ᶠ[𝓝 z] fun w => cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h) := by
      filter_upwards [isOpen_ball.mem_nhds hz_in] with w hw
      have hwn : ‖w‖ < ρ * a := by simpa [mem_ball_zero_iff] using hw
      simp only [f, R_Q, SpecChain.reducedRes, hwn, ↓reduceIte]
    have hpin_ev : (fun w => R10.pinX ha ω P w' (f w)) =ᶠ[𝓝 z]
        fun w => R10.pinX ha ω P w' (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)) :=
      hf_ev.mono fun w hw => by dsimp only; rw [hw]
    have hk_ev : kf =ᶠ[𝓝 z] fun w => R10.filterK ha ω P w' w (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)) :=
      hf_ev.mono fun w hw => by dsimp only [kf]; rw [hw]
    have hW_ev : Wf =ᶠ[𝓝 z] fun w => R10.filterW ha ω P w' Fa w (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)) :=
      hf_ev.mono fun w hw => by dsimp only [Wf]; rw [hw]
    have hv_ev : vf =ᶠ[𝓝 z] fun w => R10.filterV ha ω P w' w (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)) :=
      hf_ev.mono fun w hw => by dsimp only [vf]; rw [hw]
    have hIn_C0 : ∀ w ∈ sphere z rd,
        ‖cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)‖ ≤ C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
        R10.stripSup ha P M₁ (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)) ≤ C_0 * a ^ (D_tot - 1) * ‖h‖ ∧
        a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)).1‖ ≤
          C_0 * a ^ (D_tot - 1) * ‖h‖ ∧
        ‖R10.pinX ha ω P w' (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h))‖ ≤
          C_0 * a ^ (D_tot - 1) / P * ‖h‖ := fun w hw => by
      obtain ⟨h1, h2, h3⟩ := hIn_bd w (hball_half (sphere_subset_closedBall hw)) h
      have hCA : C_in_amb ≤ C_0 * a ^ (D_tot - 1) :=
        (show C_in_amb ≤ C_0 by dsimp only [C_0]; linarith only [hCsmA, hCanA, hCinM, hCsmM, hCanM, hCinP, hCsmP, hCanP]).trans
          (le_mul_of_one_le_right hC0_nn ha_1)
      have hCM : C_in_mix * a ^ D_in ≤ C_0 * a ^ (D_tot - 1) :=
        mul_le_mul (by dsimp only [C_0]; linarith only [hCinA, hCsmA, hCanA, hCsmM, hCanM, hCinP, hCsmP, hCanP])
          ha_in (Real.rpow_nonneg ha.le _) hC0_nn
      have hCP : C_in_pin * a ^ D_in ≤ C_0 * a ^ (D_tot - 1) :=
        mul_le_mul (by dsimp only [C_0]; linarith only [hCinA, hCsmA, hCanA, hCinM, hCsmM, hCanM, hCsmP, hCanP])
          ha_in (Real.rpow_nonneg ha.le _) hC0_nn
      refine ⟨h1.trans (by gcongr), ((hstrip_le_y0 _).trans h2).trans (by gcongr),
        ((hE_le_y0 _).trans h2).trans (by gcongr),
        h3.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCP hP0.le) (norm_nonneg h))⟩
    obtain ⟨h1, h2, _, _, h3, h4, h5⟩ := cauchyRes_cauchy_deriv_bounds Pr ha hν1 hν2 hν0 hP0 hω hωs
      hρa_pos hrd HR hS_big hRc_big hball_big
      (B_amb := C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖)
      (B_sup := C_0 * a ^ (D_tot - 1) * ‖h‖)
      (B_E := C_0 * a ^ (D_tot - 1) * ‖h‖)
      (B_pin := C_0 * a ^ (D_tot - 1) / P * ‖h‖)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun w hw => (hIn_C0 w hw).1) (fun w hw => (hIn_C0 w hw).2.1)
      (fun w hw => (hIn_C0 w hw).2.2.1) (fun w hw => (hIn_C0 w hw).2.2.2) j
    have hPne_ball : ∀ w ∈ ball (0 : ℂ) (ρ * a), w + (P : ℂ) ≠ 0 := fun w hw => by
      have hwn : ‖w‖ < ρ * a := by simpa [mem_ball_zero_iff] using hw
      have hden : P / 2 ≤ ‖w + (P : ℂ)‖ := by
        have ht := norm_sub_norm_le (P : ℂ) (-w)
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, add_comm] at ht
        nlinarith only [ht, hwn, hρ1, hB, h2BaP, ha]
      exact norm_pos_iff.mp (by linarith only [hden, hP0])
    have hfilt_sp : ∀ w ∈ sphere z rd,
        R10.stripSup ha P M₁ (R10.filterW ha ω P w' Fa w (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h))) ≤
          (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.filterW ha ω P w' Fa w (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h))).1‖ ≤
          (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ ∧
        ‖R10.filterK ha ω P w' w (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h))‖ ≤
          2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ ∧
        ‖R10.filterV ha ω P w' w (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h))‖ ≤
          2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖ := fun w hw => by
      have hw_dom : R10.pairFormDomain ha (cauchyRes R 0 (ρ * a) w (R10.burnSource ν Pr h)) := by
        obtain ⟨_, hfac, _⟩ := iteratedDeriv_cauchyRes_factor ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
          HR hρa_pos hS_big hRc_big (hball_big (sphere_subset_closedBall hw)) (R10.burnSource ν Pr h) 0
        rw [hfac w (hball_big (sphere_subset_closedBall hw))]
        exact R10.pairFormDomain.of_ouDomain (HR.mem _ (hS_big (circleMap_mem_sphere 0 hρa_pos.le 0)) _)
      obtain ⟨_, hws, hwe, hwp⟩ := hIn_C0 w hw
      exact hfilt_at w _ h (hball_box (sphere_subset_closedBall hw)) hw_dom hws hwe hwp
    obtain ⟨h6, _, _, _, _, _, h7⟩ := cauchyRes_filtered_cauchy_deriv_bounds Pr ha hν1 hν2 hν0 hP0 hω hωs
      hρa_pos hrd HR hS_big hRc_big hPne_ball hFa_dom hball_big
      (B_Wsup := (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖)
      (B_WE := (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖)
      (B_k := 2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖)
      (B_v := 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun w hw => (hfilt_sp w hw).1) (fun w hw => (hfilt_sp w hw).2.1)
      (fun w hw => (hfilt_sp w hw).2.2.1) (fun w hw => (hfilt_sp w hw).2.2.2) j
    rw [hf_ev.iteratedDeriv_eq j, hpin_ev.iteratedDeriv_eq j, hW_ev.iteratedDeriv_eq j,
      hk_ev.iteratedDeriv_eq j, hv_ev.iteratedDeriv_eq j]
    refine ⟨h1, h2, h3.trans (le_of_eq (by ring)), h4, h5, h6, h7.trans (le_of_eq (by ring))⟩
  · -- **Case 2 (Outer chart)**: `closedBall z rd ⊆ compactOutOpen ρ γ B a ⊆ nonEig 𝓛`
    have hball_out : closedBall z rd ⊆ compactOutOpen ρ γ B a := hcase_out (not_le.mp hsmall)
    have hz_out : z ∈ compactOutOpen ρ γ B a := hball_out (mem_closedBall_self hrd.le)
    let gQ : 𝓗 × 𝓗 := Q_c (R10.burnSource ν Pr h)
    have hf_ev : f =ᶠ[𝓝 z] fun w => R w gQ := by
      filter_upwards [hUout_open.mem_nhds hz_out] with w hw
      have heq := hRQ_eq w ⟨hw.1, hw.2.2⟩ (hUout_sub hw)
      dsimp only [f, gQ]; rw [heq]; rfl
    have hpin_ev : (fun w => R10.pinX ha ω P w' (f w)) =ᶠ[𝓝 z] fun w => R10.pinX ha ω P w' (R w gQ) :=
      hf_ev.mono fun w hw => by dsimp only; rw [hw]
    have hk_ev : kf =ᶠ[𝓝 z] fun w => R10.filterK ha ω P w' w (R w gQ) :=
      hf_ev.mono fun w hw => by dsimp only [kf]; rw [hw]
    have hW_ev : Wf =ᶠ[𝓝 z] fun w => R10.filterW ha ω P w' Fa w (R w gQ) :=
      hf_ev.mono fun w hw => by dsimp only [Wf]; rw [hw]
    have hv_ev : vf =ᶠ[𝓝 z] fun w => R10.filterV ha ω P w' w (R w gQ) :=
      hf_ev.mono fun w hw => by dsimp only [vf]; rw [hw]
    obtain ⟨h1, h2, _, _, h3, h4, h5⟩ := resolvent_cauchy_deriv_bounds Pr ha hν1 hν2 hν0 hP0 hω hωs
      hrd HR hUout_open hUout_sub (hRd.mono hUout_sub) hball_out
      (B_amb := C_0 * a ^ (D_tot - 1) * a ^ (-(1 / 2 : ℝ)) * ‖h‖)
      (B_sup := C_0 * a ^ (D_tot - 1) * ‖h‖)
      (B_E := C_0 * a ^ (D_tot - 1) * ‖h‖)
      (B_pin := C_0 * a ^ (D_tot - 1) / P * ‖h‖)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun w hw => (hOut_bd w (hball_out (sphere_subset_closedBall hw)) h).1)
      (fun w hw => (hOut_bd w (hball_out (sphere_subset_closedBall hw)) h).2.1)
      (fun w hw => (hOut_bd w (hball_out (sphere_subset_closedBall hw)) h).2.2.1)
      (fun w hw => (hOut_bd w (hball_out (sphere_subset_closedBall hw)) h).2.2.2) j
    have hPne_out : ∀ w ∈ compactOutOpen ρ γ B a, w + (P : ℂ) ≠ 0 := fun w hw =>
      (compact_box_shift_lower hP0 h2BaP ⟨hw.1, hw.2.2⟩).2.1
    have hfilt_sp : ∀ w ∈ sphere z rd,
        R10.stripSup ha P M₁ (R10.filterW ha ω P w' Fa w (R w gQ)) ≤
          (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ ∧
        a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.filterW ha ω P w' Fa w (R w gQ)).1‖ ≤
          (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖ ∧
        ‖R10.filterK ha ω P w' w (R w gQ)‖ ≤ 2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖ ∧
        ‖R10.filterV ha ω P w' w (R w gQ)‖ ≤ 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖ := fun w hw => by
      have hw_out := hball_out (sphere_subset_closedBall hw)
      obtain ⟨_, hws, hwe, hwp⟩ := hOut_bd w hw_out h
      exact hfilt_at w (R w gQ) h ⟨hw_out.1, hw_out.2.2⟩
        (R10.pairFormDomain.of_ouDomain (HR.mem w (hUout_sub hw_out) gQ)) hws hwe hwp
    obtain ⟨h6, _, _, _, _, _, h7⟩ := filtered_cauchy_deriv_bounds Pr ha hν1 hν2 hν0 hP0 hω hωs
      hrd HR hUout_open hUout_sub (hRd.mono hUout_sub) hPne_out hFa_dom hball_out
      (B_Wsup := (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖)
      (B_WE := (C_0 + 2 * C_0 * C_Fa) * a ^ (D_tot - 1) * ‖h‖)
      (B_k := 2 * C_0 * a ^ (D_tot - 1) / P * ‖h‖)
      (B_v := 2 * (B + 1) * C_0 * a ^ D_tot / P * ‖h‖)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun w hw => (hfilt_sp w hw).1) (fun w hw => (hfilt_sp w hw).2.1)
      (fun w hw => (hfilt_sp w hw).2.2.1) (fun w hw => (hfilt_sp w hw).2.2.2) j
    rw [hf_ev.iteratedDeriv_eq j, hpin_ev.iteratedDeriv_eq j, hW_ev.iteratedDeriv_eq j,
      hk_ev.iteratedDeriv_eq j, hv_ev.iteratedDeriv_eq j]
    refine ⟨h1, h2, h3.trans (le_of_eq (by ring)), h4, h5, h6, h7.trans (le_of_eq (by ring))⟩

end CompactCauchyAt

/-! ### Section 3: Unprojected `j = 0` burning bounds on the compact annulus `a • 𝒦` -/

section CompactAnnulusFamily

set_option maxHeartbeats 1200000 in
/-- Standalone polynomial arithmetic collapse for the compact-annulus frame prefactor, sampling
constant, and burning elimination bounds. -/
lemma burncompact_elim_poly_arith {a Ps P δ CPhi Cker CK DK CE CrCol CrE CL CW Cpin_c : ℝ}
    {N_k : ℕ}
    (ha1 : 1 ≤ a) (hPs1 : 1 ≤ Ps) (hP0 : 0 < P) (hδ0 : 0 < δ)
    (hCPhi0 : 0 ≤ CPhi) (hCker0 : 0 ≤ Cker) (hCK0 : 0 ≤ CK) (hDK0 : 0 ≤ DK)
    (hCE0 : 0 ≤ CE) (hCrCol0 : 0 ≤ CrCol) (hCrE0 : 0 ≤ CrE) (hCL0 : 0 ≤ CL)
    (hCW0 : 0 ≤ CW) (hCpinc0 : 0 ≤ Cpin_c)
    {D_c D_e : ℝ} (hDc0 : 0 ≤ D_c) (hDe0 : 0 ≤ D_e)
    (_hCEY0 : 0 ≤ max CE (CrE * a ^ D_e)) :
    let D_fr : ℝ := (N_k : ℝ) + 4 + DK + D_e + 3
    let CD_m : ℝ := Real.sqrt (2 * (CPhi + 2 * CPhi ^ 2))
    let C_fr : ℝ := 2 * Real.sqrt 2 * ((9 + 6 / δ) * CPhi + 4 * CD_m) +
      (1 + Cker * (CK + 1) + 12 * Cker) * (CL + 2 * Real.sqrt 2 * (CPhi + CD_m)) +
      Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (CE + CrE + CE)
    let C_samp : ℝ := Real.sqrt (4 * C_fr ^ 2 + ((9 + 6 / δ) * CE) ^ 2)
    let D_tot : ℝ := 2 * D_fr + D_c + D_e + 4
    let C_tot : ℝ := (1 + 9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp)) +
      (CL + 2 * C_fr) + (CL + C_fr) * (2 * CW * C_samp) + (CE + CrE * (2 * CW * C_samp)) + 1
    (∀ CEY εS : ℝ, 0 ≤ CEY → CEY ≤ (CE + CrE) * a ^ D_e → 0 ≤ εS → εS ≤ 1 →
      2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a) +
          4 * Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2))) +
        (1 + Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) + 12 * Cker * a) *
          (CL * a + 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2)))) +
        Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps *
          (CEY + CE * Real.sqrt εS) ≤ C_fr * a ^ (D_fr - 1)) ∧
    Real.sqrt ((C_fr * a ^ (D_fr - 1)) ^ 2 * (4 * a ^ 2) + ((9 + 6 / δ) * CE) ^ 2) ≤
      C_samp * a ^ D_fr ∧
    (max (CE / Real.sqrt a + (CrCol * a ^ D_c / Real.sqrt Ps) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
        ((9 + 6 / δ) * (2 * (CE / Real.sqrt a) +
          (CrCol * a ^ D_c / Real.sqrt Ps) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))) ≤
      C_tot * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) ∧
     max (CL * a + CL * a * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
        (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr))) +
      a ^ (-(1 / 4 : ℝ)) * (CE + CrE * a ^ D_e * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr))) ≤
      C_tot * a ^ D_tot ∧
     Cpin_c * (max (CL * a + CL * a * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
        (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))) / P ≤
      (Cpin_c * C_tot) * a ^ D_tot / P) := by
  intro D_fr CD_m C_fr C_samp D_tot C_tot
  have ha : 0 < a := by linarith only [ha1]
  have hPs : 0 < Ps := by linarith only [hPs1]
  have hCDm0 : 0 ≤ CD_m := Real.sqrt_nonneg _
  have hCfr0 : 0 ≤ C_fr := by dsimp only [C_fr]; positivity
  have hCsamp0 : 0 ≤ C_samp := Real.sqrt_nonneg _
  have hCtot0 : 0 ≤ C_tot := by dsimp only [C_tot]; positivity
  have hDfr_ge3 : 3 ≤ D_fr := by dsimp only [D_fr]; linarith only [hDK0, hDe0, Nat.cast_nonneg (α := ℝ) N_k]
  have hDfr1_ge2 : 2 ≤ D_fr - 1 := by linarith only [hDfr_ge3]
  have hrad_le : 2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2) ≤ 2 * (CPhi + 2 * CPhi ^ 2) := by
    have h1 : CPhi / a ≤ CPhi := div_le_self hCPhi0 ha1
    have h2 : (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2 ≤ 2 * CPhi ^ 2 := by
      rw [div_pow, show (a / 16 + a / 4 + 1) * (CPhi ^ 2 / a ^ 2) =
        ((a / 16 + a / 4 + 1) / a ^ 2) * CPhi ^ 2 by ring]
      have h3 : (a / 16 + a / 4 + 1) / a ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [ha1]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg CPhi)
    linarith only [h1, h2]
  have hsqrt_le : Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2)) ≤ CD_m :=
    Real.sqrt_le_sqrt hrad_le
  have hfr_part : ∀ CEY εS : ℝ, 0 ≤ CEY → CEY ≤ (CE + CrE) * a ^ D_e → 0 ≤ εS → εS ≤ 1 →
      2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a) +
          4 * Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2))) +
        (1 + Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) + 12 * Cker * a) *
          (CL * a + 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2)))) +
        Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps *
          (CEY + CE * Real.sqrt εS) ≤ C_fr * a ^ (D_fr - 1) := by
    intro CEY εS hCEY hCEY_le hεS0 hεS1
    have hCPhia : CPhi / a ≤ CPhi := div_le_self hCPhi0 ha1
    have ht1 : 2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a) +
          4 * Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2))) ≤
        2 * Real.sqrt 2 * ((9 + 6 / δ) * CPhi + 4 * CD_m) * a ^ (D_fr - 1) := by
      have h1 : 2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a) +
          4 * Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2))) ≤
          2 * Real.sqrt 2 * ((9 + 6 / δ) * CPhi + 4 * CD_m) := by gcongr
      exact h1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ha1 (by linarith only [hDfr1_ge2])))
    have ht2 : (1 + Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) + 12 * Cker * a) *
          (CL * a + 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2)))) ≤
        (1 + Cker * (CK + 1) + 12 * Cker) * (CL + 2 * Real.sqrt 2 * (CPhi + CD_m)) * a ^ (D_fr - 1) := by
      have he1 : (N_k : ℝ) + 4 + DK ≤ D_fr - 2 := by dsimp only [D_fr]; linarith only [hDe0]
      have ha_pow : a ^ (N_k + 4) * (CK * a ^ DK + 1) ≤ (CK + 1) * a ^ ((N_k : ℝ) + 4 + DK) := by
        have h1 : a ^ (N_k + 4) = a ^ ((N_k : ℝ) + 4) := by rw [← Real.rpow_natCast]; push_cast; rfl
        have h2 : (1 : ℝ) ≤ a ^ DK := Real.one_le_rpow ha1 hDK0
        rw [h1]
        calc a ^ ((N_k : ℝ) + 4) * (CK * a ^ DK + 1)
            ≤ a ^ ((N_k : ℝ) + 4) * (CK * a ^ DK + a ^ DK) := by gcongr
          _ = (CK + 1) * (a ^ ((N_k : ℝ) + 4) * a ^ DK) := by ring
          _ = (CK + 1) * a ^ ((N_k : ℝ) + 4 + DK) := by rw [← Real.rpow_add ha]
      have hfac1 : 1 + Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) + 12 * Cker * a ≤
          (1 + Cker * (CK + 1) + 12 * Cker) * a ^ (D_fr - 2) := by
        have h1 : (1 : ℝ) ≤ a ^ (D_fr - 2) := Real.one_le_rpow ha1 (by linarith only [hDfr1_ge2])
        have h2 : a ≤ a ^ (D_fr - 2) := by
          calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
            _ ≤ a ^ (D_fr - 2) := Real.rpow_le_rpow_of_exponent_le ha1 (by linarith only [hDfr1_ge2])
        have h3 : a ^ ((N_k : ℝ) + 4 + DK) ≤ a ^ (D_fr - 2) :=
          Real.rpow_le_rpow_of_exponent_le ha1 he1
        have h4 : Cker * (a ^ (N_k + 4) * (CK * a ^ DK + 1)) ≤ Cker * (CK + 1) * a ^ (D_fr - 2) := by
          calc _ ≤ Cker * ((CK + 1) * a ^ ((N_k : ℝ) + 4 + DK)) := mul_le_mul_of_nonneg_left ha_pow hCker0
            _ ≤ Cker * ((CK + 1) * a ^ (D_fr - 2)) := by gcongr
            _ = Cker * (CK + 1) * a ^ (D_fr - 2) := by ring
        have h12 : 12 * Cker * a ≤ 12 * Cker * a ^ (D_fr - 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        calc 1 + Cker * a ^ (N_k + 4) * (CK * a ^ DK + 1) + 12 * Cker * a
            = 1 + Cker * (a ^ (N_k + 4) * (CK * a ^ DK + 1)) + 12 * Cker * a := by ring
          _ ≤ 1 * a ^ (D_fr - 2) + Cker * (CK + 1) * a ^ (D_fr - 2) + 12 * Cker * a ^ (D_fr - 2) := by
              linarith only [h1, h4, h12]
          _ = (1 + Cker * (CK + 1) + 12 * Cker) * a ^ (D_fr - 2) := by ring
      have hfac2 : CL * a + 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2))) ≤
          (CL + 2 * Real.sqrt 2 * (CPhi + CD_m)) * a := by
        have h2 : 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (a / 16 + a / 4 + 1) * (CPhi / a) ^ 2))) ≤
            2 * Real.sqrt 2 * (CPhi + CD_m) * a := by
          exact (by gcongr : _ ≤ 2 * Real.sqrt 2 * (CPhi + CD_m)).trans
            (le_mul_of_one_le_right (by positivity) ha1)
        linarith only [h2]
      have hap : a ^ (D_fr - 2) * a = a ^ (D_fr - 1) := by
        calc a ^ (D_fr - 2) * a = a ^ (D_fr - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ ((D_fr - 2) + 1) := (Real.rpow_add ha _ _).symm
          _ = a ^ (D_fr - 1) := by congr 1; ring
      calc _ ≤ ((1 + Cker * (CK + 1) + 12 * Cker) * a ^ (D_fr - 2)) *
              ((CL + 2 * Real.sqrt 2 * (CPhi + CD_m)) * a) :=
            mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
        _ = (1 + Cker * (CK + 1) + 12 * Cker) * (CL + 2 * Real.sqrt 2 * (CPhi + CD_m)) *
              (a ^ (D_fr - 2) * a) := by ring
        _ = _ := by rw [hap]
    have ht3 : Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps *
          (CEY + CE * Real.sqrt εS) ≤
        Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (CE + CrE + CE) * a ^ (D_fr - 1) := by
      have hhc0 : 0 ≤ hotRowConst := hotRowConst_pos.le
      have hsq_eq : Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps =
          Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (a / Real.sqrt Ps) := by
        have hbase0 : 0 ≤ 200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2) := by positivity
        rw [show 200 * hotRowConst * Cker ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps) =
            (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (a ^ 2 * Ps) by ring,
          Real.sqrt_mul hbase0, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
          mul_div_assoc]
        congr 1
        have hsp : Real.sqrt Ps ≠ 0 := (Real.sqrt_pos.mpr hPs).ne'
        rw [div_eq_div_iff hPs.ne' hsp, mul_assoc, Real.mul_self_sqrt hPs.le]
      have hsq_le : a / Real.sqrt Ps ≤ a := div_le_self ha.le (Real.one_le_sqrt.mpr hPs1)
      have hsqε : Real.sqrt εS ≤ 1 := by rw [Real.sqrt_le_one]; exact hεS1
      have hsum : CEY + CE * Real.sqrt εS ≤ (CE + CrE + CE) * a ^ D_e := by
        have h1 : CE * Real.sqrt εS ≤ CE * a ^ D_e :=
          (mul_le_of_le_one_right hCE0 hsqε).trans (le_mul_of_one_le_right hCE0 (Real.one_le_rpow ha1 hDe0))
        linarith only [hCEY_le, h1]
      have hap : a * a ^ D_e ≤ a ^ (D_fr - 1) := by
        calc a * a ^ D_e = a ^ (1 : ℝ) * a ^ D_e := by rw [Real.rpow_one]
          _ = a ^ (1 + D_e) := (Real.rpow_add ha _ _).symm
          _ ≤ a ^ (D_fr - 1) := Real.rpow_le_rpow_of_exponent_le ha1
              (by dsimp only [D_fr]; linarith only [hDK0, Nat.cast_nonneg (α := ℝ) N_k])
      rw [hsq_eq]
      calc Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (a / Real.sqrt Ps) *
              (CEY + CE * Real.sqrt εS)
          ≤ Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * a *
              ((CE + CrE + CE) * a ^ D_e) := by gcongr
        _ = Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (CE + CrE + CE) *
              (a * a ^ D_e) := by ring
        _ ≤ Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (CE + CrE + CE) *
              a ^ (D_fr - 1) := by gcongr
    have hsum : C_fr * a ^ (D_fr - 1) =
        2 * Real.sqrt 2 * ((9 + 6 / δ) * CPhi + 4 * CD_m) * a ^ (D_fr - 1) +
        (1 + Cker * (CK + 1) + 12 * Cker) * (CL + 2 * Real.sqrt 2 * (CPhi + CD_m)) * a ^ (D_fr - 1) +
        Real.sqrt (200 * hotRowConst * Cker ^ 2 * (2 * Real.exp 2)) * (CE + CrE + CE) * a ^ (D_fr - 1) := by
      dsimp only [C_fr]; ring
    linarith only [ht1, ht2, ht3, hsum]
  have hsamp_part : Real.sqrt ((C_fr * a ^ (D_fr - 1)) ^ 2 * (4 * a ^ 2) + ((9 + 6 / δ) * CE) ^ 2) ≤
      C_samp * a ^ D_fr := by
    have haD_sq : (a ^ (D_fr - 1)) ^ 2 * a ^ 2 = (a ^ D_fr) ^ 2 := by
      rw [mul_comm, ← mul_pow]
      have h1 : a * a ^ (D_fr - 1) = a ^ D_fr := by
        calc a * a ^ (D_fr - 1) = a ^ (1 : ℝ) * a ^ (D_fr - 1) := by rw [Real.rpow_one]
          _ = a ^ (1 + (D_fr - 1)) := (Real.rpow_add ha _ _).symm
          _ = a ^ D_fr := by congr 1; ring
      rw [h1]
    have haD_ge1 : 1 ≤ (a ^ D_fr) ^ 2 := one_le_pow₀ (Real.one_le_rpow ha1 (by linarith only [hDfr_ge3]))
    have hrad : (C_fr * a ^ (D_fr - 1)) ^ 2 * (4 * a ^ 2) + ((9 + 6 / δ) * CE) ^ 2 ≤
        (4 * C_fr ^ 2 + ((9 + 6 / δ) * CE) ^ 2) * (a ^ D_fr) ^ 2 := by
      have h1 : (C_fr * a ^ (D_fr - 1)) ^ 2 * (4 * a ^ 2) = 4 * C_fr ^ 2 * (a ^ D_fr) ^ 2 := by
        rw [mul_pow, show C_fr ^ 2 * (a ^ (D_fr - 1)) ^ 2 * (4 * a ^ 2) =
          4 * C_fr ^ 2 * ((a ^ (D_fr - 1)) ^ 2 * a ^ 2) by ring, haD_sq]
      have h2 : ((9 + 6 / δ) * CE) ^ 2 ≤ ((9 + 6 / δ) * CE) ^ 2 * (a ^ D_fr) ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) haD_ge1
      linarith only [h1, h2]
    calc _ ≤ Real.sqrt ((4 * C_fr ^ 2 + ((9 + 6 / δ) * CE) ^ 2) * (a ^ D_fr) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = C_samp * a ^ D_fr := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg ha.le _)]
  have hCp_eq : 2 * (CW * a ^ 2) * (C_samp * a ^ D_fr) = (2 * CW * C_samp) * a ^ (D_fr + 2) := by
    rw [Real.rpow_add ha D_fr 2, Real.rpow_two]; ring
  have hPs_inv : 1 / Real.sqrt Ps ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hPs)).mpr (Real.one_le_sqrt.mpr hPs1)
  have ha_mh : 1 / Real.sqrt a = a ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ha.le, one_div]
  have hDtot_nn : 0 ≤ D_tot := by dsimp only [D_tot]; linarith only [hDfr_ge3, hDc0, hDe0]
  have h1_le_Dt : 1 ≤ a ^ D_tot := Real.one_le_rpow ha1 hDtot_nn
  have hterm_r : (CrCol * a ^ D_c / Real.sqrt Ps) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)) ≤
      (CrCol * (2 * CW * C_samp)) * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by
    rw [hCp_eq]
    have hpow : a ^ D_c * a ^ (D_fr + 2) ≤ a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add ha, ← Real.rpow_add ha]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp only [D_tot]; linarith only [hDfr_ge3, hDe0])
    calc (CrCol * a ^ D_c / Real.sqrt Ps) * ((2 * CW * C_samp) * a ^ (D_fr + 2))
        = (CrCol * (2 * CW * C_samp)) * (1 / Real.sqrt Ps) * (a ^ D_c * a ^ (D_fr + 2)) := by ring
      _ ≤ (CrCol * (2 * CW * C_samp)) * 1 * (a ^ D_tot * a ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = (CrCol * (2 * CW * C_samp)) * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by ring
  have hamb_le : max (CE / Real.sqrt a + (CrCol * a ^ D_c / Real.sqrt Ps) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
        ((9 + 6 / δ) * (2 * (CE / Real.sqrt a) +
          (CrCol * a ^ D_c / Real.sqrt Ps) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))) ≤
      C_tot * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by
    have hCE_t : CE / Real.sqrt a ≤ CE * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_one_div, ha_mh]
      calc CE * a ^ (-(1 / 2 : ℝ)) = CE * 1 * a ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ CE * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by gcongr
    have hA0 : 0 ≤ 2 * CE + CrCol * (2 * CW * C_samp) := by positivity
    have hR0 : 0 ≤ (CL + 2 * C_fr) + (CL + C_fr) * (2 * CW * C_samp) + (CE + CrE * (2 * CW * C_samp)) + 1 := by
      positivity
    have h90 : 0 ≤ (9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp)) := by positivity
    have hsub1 : (2 * CE + CrCol * (2 * CW * C_samp)) ≤ C_tot := by
      dsimp only [C_tot]
      linarith only [hR0, h90,
        show (1 + 9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp)) =
          (2 * CE + CrCol * (2 * CW * C_samp)) + (9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp)) by ring]
    have hsub2 : (9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp)) ≤ C_tot := by
      dsimp only [C_tot]
      linarith only [hA0, hR0,
        show (1 + 9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp)) =
          (2 * CE + CrCol * (2 * CW * C_samp)) + (9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp)) by ring]
    refine max_le ?_ ?_
    · calc _ ≤ CE * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) +
              (CrCol * (2 * CW * C_samp)) * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := add_le_add hCE_t hterm_r
        _ ≤ (2 * CE + CrCol * (2 * CW * C_samp)) * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by
            have : 0 ≤ CE * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by positivity
            linarith only [this]
        _ ≤ C_tot * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by gcongr
    · calc _ ≤ (9 + 6 / δ) * (2 * (CE * a ^ D_tot * a ^ (-(1 / 2 : ℝ))) +
              (CrCol * (2 * CW * C_samp)) * a ^ D_tot * a ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = ((9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp))) * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ C_tot * a ^ D_tot * a ^ (-(1 / 2 : ℝ)) := by gcongr
  have hsup_le : max (CL * a + CL * a * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
        (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr))) ≤
      ((CL + 2 * C_fr) + (CL + C_fr) * (2 * CW * C_samp)) * a ^ D_tot := by
    rw [hCp_eq]
    have ha_1t : a ≤ a ^ D_tot := by
      calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
        _ ≤ a ^ D_tot := Real.rpow_le_rpow_of_exponent_le ha1
            (by dsimp only [D_tot]; linarith only [hDfr_ge3, hDc0, hDe0])
    have ha_fr1 : a ^ (D_fr - 1) ≤ a ^ D_tot :=
      Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp only [D_tot]; linarith only [hDfr_ge3, hDc0, hDe0])
    have ha_fr3 : a * a ^ (D_fr + 2) ≤ a ^ D_tot := by
      calc a * a ^ (D_fr + 2) = a ^ (1 : ℝ) * a ^ (D_fr + 2) := by rw [Real.rpow_one]
        _ = a ^ (1 + (D_fr + 2)) := (Real.rpow_add ha _ _).symm
        _ ≤ a ^ D_tot := Real.rpow_le_rpow_of_exponent_le ha1
            (by dsimp only [D_tot]; linarith only [hDfr_ge3, hDc0, hDe0])
    have ha_2fr : a ^ (D_fr - 1) * a ^ (D_fr + 2) ≤ a ^ D_tot := by
      rw [← Real.rpow_add ha]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp only [D_tot]; linarith only [hDc0, hDe0])
    have hDt_nn : 0 ≤ a ^ D_tot := Real.rpow_nonneg ha.le _
    refine max_le ?_ ?_
    · have h1 := mul_le_mul_of_nonneg_left ha_1t hCL0
      have h2 := mul_le_mul_of_nonneg_left ha_fr3 (show 0 ≤ CL * (2 * CW * C_samp) by positivity)
      have h3 : 0 ≤ 2 * C_fr * a ^ D_tot := by positivity
      have h4 : 0 ≤ C_fr * (2 * CW * C_samp) * a ^ D_tot := by positivity
      linarith only [h1, h2, h3, h4,
        show CL * a + CL * a * ((2 * CW * C_samp) * a ^ (D_fr + 2)) =
          CL * a + (CL * (2 * CW * C_samp)) * (a * a ^ (D_fr + 2)) by ring,
        show ((CL + 2 * C_fr) + (CL + C_fr) * (2 * CW * C_samp)) * a ^ D_tot =
          CL * a ^ D_tot + (CL * (2 * CW * C_samp)) * a ^ D_tot +
          2 * C_fr * a ^ D_tot + C_fr * (2 * CW * C_samp) * a ^ D_tot by ring]
    · have h1 := mul_le_mul_of_nonneg_left ha_fr1 (show 0 ≤ 2 * C_fr by positivity)
      have h2 := mul_le_mul_of_nonneg_left ha_2fr (show 0 ≤ C_fr * (2 * CW * C_samp) by positivity)
      have h3 : 0 ≤ CL * a ^ D_tot := by positivity
      have h4 : 0 ≤ CL * (2 * CW * C_samp) * a ^ D_tot := by positivity
      linarith only [h1, h2, h3, h4,
        show 2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * ((2 * CW * C_samp) * a ^ (D_fr + 2)) =
          (2 * C_fr) * a ^ (D_fr - 1) + (C_fr * (2 * CW * C_samp)) * (a ^ (D_fr - 1) * a ^ (D_fr + 2)) by ring,
        show ((CL + 2 * C_fr) + (CL + C_fr) * (2 * CW * C_samp)) * a ^ D_tot =
          (2 * C_fr) * a ^ D_tot + (C_fr * (2 * CW * C_samp)) * a ^ D_tot +
          CL * a ^ D_tot + CL * (2 * CW * C_samp) * a ^ D_tot by ring]
  have hE_le : a ^ (-(1 / 4 : ℝ)) * (CE + CrE * a ^ D_e * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr))) ≤
      (CE + CrE * (2 * CW * C_samp)) * a ^ D_tot := by
    rw [hCp_eq]
    have ha_q1 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have ha_efr : a ^ D_e * a ^ (D_fr + 2) ≤ a ^ D_tot := by
      rw [← Real.rpow_add ha]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp only [D_tot]; linarith only [hDfr_ge3, hDc0])
    calc a ^ (-(1 / 4 : ℝ)) * (CE + CrE * a ^ D_e * ((2 * CW * C_samp) * a ^ (D_fr + 2)))
        ≤ 1 * (CE + (CrE * (2 * CW * C_samp)) * (a ^ D_e * a ^ (D_fr + 2))) := by
          have : CE + CrE * a ^ D_e * ((2 * CW * C_samp) * a ^ (D_fr + 2)) =
              CE + (CrE * (2 * CW * C_samp)) * (a ^ D_e * a ^ (D_fr + 2)) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right ha_q1 (by positivity)
      _ ≤ CE * a ^ D_tot + (CrE * (2 * CW * C_samp)) * a ^ D_tot := by
          rw [one_mul]
          exact add_le_add (le_mul_of_one_le_right hCE0 h1_le_Dt) (by gcongr)
      _ = (CE + CrE * (2 * CW * C_samp)) * a ^ D_tot := by ring
  have hy0_le : max (CL * a + CL * a * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
        (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr))) +
      a ^ (-(1 / 4 : ℝ)) * (CE + CrE * a ^ D_e * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr))) ≤
      C_tot * a ^ D_tot := by
    have hcoef : ((CL + 2 * C_fr) + (CL + C_fr) * (2 * CW * C_samp)) + (CE + CrE * (2 * CW * C_samp)) ≤ C_tot := by
      have h1 : 0 ≤ (1 + 9 + 6 / δ) * (2 * CE + CrCol * (2 * CW * C_samp)) := by positivity
      dsimp only [C_tot]; linarith only [h1]
    calc _ ≤ ((CL + 2 * C_fr) + (CL + C_fr) * (2 * CW * C_samp)) * a ^ D_tot +
            (CE + CrE * (2 * CW * C_samp)) * a ^ D_tot := add_le_add hsup_le hE_le
      _ = (((CL + 2 * C_fr) + (CL + C_fr) * (2 * CW * C_samp)) + (CE + CrE * (2 * CW * C_samp))) * a ^ D_tot := by
          ring
      _ ≤ C_tot * a ^ D_tot := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ha.le _)
  have hpin_le : Cpin_c * (max (CL * a + CL * a * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
        (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))) / P ≤
      (Cpin_c * C_tot) * a ^ D_tot / P := by
    have hmax_le : max (CL * a + CL * a * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
        (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr))) ≤
        C_tot * a ^ D_tot :=
      (le_add_of_nonneg_right (by positivity)).trans hy0_le
    calc Cpin_c * max (CL * a + CL * a * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr)))
            (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (CW * a ^ 2) * (C_samp * a ^ D_fr))) / P
        ≤ Cpin_c * (C_tot * a ^ D_tot) / P :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le hCpinc0) hP0.le
      _ = (Cpin_c * C_tot) * a ^ D_tot / P := by ring
  exact ⟨hfr_part, hsamp_part, hamb_le, hy0_le, hpin_le⟩

/-- Standalone large-`a` threshold lemma for the cold suppression, Robin, and native window
inequalities on the compact annulus (no `ColdFamily` in scope). -/
lemma compact_cold_small_of_a {B M₀ CK DK MW : ℝ} (hB : 1 < B) (hM₀ : 1 ≤ M₀)
    (hCK : 0 < CK) (_hDK : 0 ≤ DK) (hMW : 1 ≤ MW) :
    let N_cold : ℝ := max 40 (32 * (B + 4))
    ∃ A_cold : ℝ, 800 ≤ A_cold ∧
      ∀ a Ps : ℝ, A_cold ≤ a → 16 ≤ Ps → Real.exp (a / 4) ≤ Ps → a ≤ 3 * Real.log Ps →
        let ε : ℝ := Ps ^ (-N_cold)
        let Z : ℝ := MW * Real.log Ps
        let L : ℝ := (B + 1) * a + 1
        aRecY ((B + 1) / 2) ≤ a ∧
        23 ≤ Z ∧
        Z + 3 + |innerC0| ≤ Ps / 2 ∧
        2 * a * (Z + 1) ≤ Ps ∧
        3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps ∧
        4 * (B + 1) * a ≤ Ps ∧
        Real.sqrt (Ps ^ (-(28 : ℝ))) * Real.exp (2 * a) ≤ 1 ∧
        2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a ≤ 1 / 2 ∧
        (2 * (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) *
            (1 + M₀ + 2 * a) + 2 * ε * (CK * a ^ DK)) *
          Real.exp (1 + 2 * (a + L + 1)) ≤ 1 := by
  intro N_cold
  have hN40 : 40 ≤ N_cold := le_max_left _ _
  have hNB : 32 * (B + 4) ≤ N_cold := le_max_right _ _
  -- Elementary bound `log x ≤ 4 x^{1/4}` for all `x > 0`
  have hlog_q : ∀ x : ℝ, 0 < x → Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := fun x hx => by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
    rw [Real.log_rpow hx] at h1
    linarith only [h1]
  let kD : ℕ := ⌈DK⌉₊ + 2
  let C_poly : ℝ := 4 * (1 + M₀ + 2) ^ 2 + 2 * CK
  let C_win : ℝ := 3000 * (4 * MW + 1) * (2 * M₀ + 86) + 48 * (B + 1) + 8 * MW + 20
  let A_exp : ℝ := max (8 * Real.log (max C_win 1) + 1)
    (Real.log (2 * C_poly * (kD.factorial : ℝ) + 1) + 1)
  let A_cold : ℝ := max (max 800 (aRecY ((B + 1) / 2))) (max A_exp 100)
  refine ⟨A_cold, (le_max_left _ _).trans (le_max_left _ _), fun a Ps ha hPs16 hexp_Ps ha_log => ?_⟩
  intro ε Z L
  have ha800 : 800 ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have haRec : aRecY ((B + 1) / 2) ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have haAexp : A_exp ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha0 : 0 < a := by linarith only [ha800]
  have hPs0 : 0 < Ps := by linarith only [hPs16]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs16]
  have hlog_lo : a / 4 ≤ Real.log Ps := by
    have := Real.log_le_log (Real.exp_pos _) hexp_Ps
    rwa [Real.log_exp] at this
  have hZ23 : 23 ≤ Z := by dsimp only [Z]; nlinarith only [hMW, hlog_lo, ha800]
  have hq_pos : 0 < Ps ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hPs0 _
  have hq_ge1 : 1 ≤ Ps ^ (1 / 4 : ℝ) := Real.one_le_rpow hPs1 (by norm_num)
  have hq_sq : Ps ^ (1 / 4 : ℝ) * Ps ^ (1 / 4 : ℝ) = Real.sqrt Ps := by
    rw [← Real.rpow_add hPs0, Real.sqrt_eq_rpow]; congr 1; norm_num
  have hlog_le_q : Real.log Ps ≤ 4 * Ps ^ (1 / 4 : ℝ) := hlog_q Ps hPs0
  have ha_le_q : a ≤ 12 * Ps ^ (1 / 4 : ℝ) := by linarith only [ha_log, hlog_le_q]
  have hZ1_le_q : Z + 1 ≤ (4 * MW + 1) * Ps ^ (1 / 4 : ℝ) := by
    dsimp only [Z]; nlinarith only [hlog_le_q, hq_ge1, hMW]
  have hCwin0 : 0 ≤ C_win := by dsimp only [C_win]; positivity
  have hsqrtPs_ge : C_win ≤ Real.sqrt Ps := by
    have h1 : Real.exp (a / 8) ≤ Real.sqrt Ps := by
      have hsq : Real.exp (a / 8) ^ 2 = Real.exp (a / 4) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [← Real.sqrt_sq (Real.exp_pos (a / 8)).le, hsq]
      exact Real.sqrt_le_sqrt hexp_Ps
    have h2 : max C_win 1 ≤ Real.exp (a / 8) := by
      have hcw_pos : 0 < max C_win 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      rw [← Real.exp_log hcw_pos]
      exact Real.exp_le_exp.mpr (by
        have : 8 * Real.log (max C_win 1) + 1 ≤ a := (le_max_left _ _).trans haAexp
        linarith only [this])
    exact (le_max_left C_win 1).trans (h2.trans h1)
  have hPs_sq : Real.sqrt Ps * Real.sqrt Ps = Ps := Real.mul_self_sqrt hPs0.le
  have hPs_big_win : C_win * Real.sqrt Ps ≤ Ps := by
    calc C_win * Real.sqrt Ps ≤ Real.sqrt Ps * Real.sqrt Ps :=
          mul_le_mul_of_nonneg_right hsqrtPs_ge (Real.sqrt_nonneg _)
      _ = Ps := hPs_sq
  have hq_le_sqrt : Ps ^ (1 / 4 : ℝ) ≤ Real.sqrt Ps := by
    rw [← hq_sq]; exact le_mul_of_one_le_right hq_pos.le hq_ge1
  have hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps := by
    have h1 : 2 * M₀ + 7 * a + 2 ≤ (2 * M₀ + 86) * Ps ^ (1 / 4 : ℝ) := by
      nlinarith only [ha_le_q, hq_ge1, hM₀]
    have h2 : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤
        3000 * (4 * MW + 1) * (2 * M₀ + 86) * Real.sqrt Ps := by
      calc 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2)
          ≤ 3000 * ((4 * MW + 1) * Ps ^ (1 / 4 : ℝ)) * ((2 * M₀ + 86) * Ps ^ (1 / 4 : ℝ)) := by
            have : 0 ≤ Z + 1 := by linarith only [hZ23]
            have : 0 ≤ 2 * M₀ + 7 * a + 2 := by linarith only [hM₀, ha0]
            gcongr
        _ = 3000 * (4 * MW + 1) * (2 * M₀ + 86) * (Ps ^ (1 / 4 : ℝ) * Ps ^ (1 / 4 : ℝ)) := by ring
        _ = 3000 * (4 * MW + 1) * (2 * M₀ + 86) * Real.sqrt Ps := by rw [hq_sq]
    have h3 : 3000 * (4 * MW + 1) * (2 * M₀ + 86) ≤ C_win := by
      dsimp only [C_win]; nlinarith only [hB, hMW]
    exact h2.trans ((mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)).trans hPs_big_win)
  have haZ : 2 * a * (Z + 1) ≤ Ps := by
    have h1 : 2 * a ≤ 2 * M₀ + 7 * a + 2 := by linarith only [hM₀, ha0]
    have h2 : 2 * a * (Z + 1) ≤ 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) := by
      nlinarith only [h1, hZ23, ha0]
    exact h2.trans hPbig
  have hZP : Z + 3 + |innerC0| ≤ Ps / 2 := by
    have hc0 : |innerC0| ≤ 3 := by
      have := innerC0_bounds; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
    have h1 : 2 * (Z + 3 + |innerC0|) ≤ (8 * MW + 14) * Ps ^ (1 / 4 : ℝ) := by
      dsimp only [Z]; nlinarith only [hlog_le_q, hq_ge1, hMW, hc0]
    have h2 : 8 * MW + 14 ≤ C_win := by dsimp only [C_win]; nlinarith only [hMW, hM₀, hB]
    have h4 : 2 * (Z + 3 + |innerC0|) ≤ C_win * Real.sqrt Ps :=
      h1.trans (mul_le_mul h2 hq_le_sqrt hq_pos.le hCwin0)
    linarith only [h4, hPs_big_win]
  have h4BaP : 4 * (B + 1) * a ≤ Ps := by
    have hB0 : 0 ≤ B + 1 := by linarith only [hB]
    have h1 : 4 * (B + 1) * a ≤ 48 * (B + 1) * Ps ^ (1 / 4 : ℝ) := by nlinarith only [ha_le_q, hB0]
    have h2 : 48 * (B + 1) ≤ C_win := by dsimp only [C_win]; nlinarith only [hMW, hM₀, hB]
    exact h1.trans ((mul_le_mul h2 hq_le_sqrt hq_pos.le hCwin0).trans hPs_big_win)
  have h28 : Real.sqrt (Ps ^ (-(28 : ℝ))) * Real.exp (2 * a) ≤ 1 := by
    have h1 : Ps ^ (-(28 : ℝ)) ≤ Real.exp (-(7 * a)) := by
      calc Ps ^ (-(28 : ℝ)) ≤ (Real.exp (a / 4)) ^ (-(28 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hexp_Ps (by norm_num)
        _ = Real.exp (-(7 * a)) := by rw [← Real.exp_mul]; congr 1; ring
    have h2 : Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ Real.exp (-(7 * a / 2)) := by
      have hsq : Real.exp (-(7 * a / 2)) ^ 2 = Real.exp (-(7 * a)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ Real.sqrt (Real.exp (-(7 * a))) := Real.sqrt_le_sqrt h1
        _ = Real.exp (-(7 * a / 2)) := by
            rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    calc Real.sqrt (Ps ^ (-(28 : ℝ))) * Real.exp (2 * a)
        ≤ Real.exp (-(7 * a / 2)) * Real.exp (2 * a) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-(3 * a / 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [ha0])
      _ = 1 := Real.exp_zero
  -- Exponential crushing for `hε_rob` and `hε_diff`
  have hε_exp : ε ≤ Real.exp (-(8 * B + 32) * a) := by
    dsimp only [ε]
    calc Ps ^ (-N_cold) ≤ (Real.exp (a / 4)) ^ (-N_cold) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hexp_Ps (by linarith only [hN40])
      _ = Real.exp (-(N_cold / 4) * a) := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ Real.exp (-(8 * B + 32) * a) := Real.exp_le_exp.mpr (by nlinarith only [hNB, ha0])
  have hK1_eq : 1 + 2 * (a + L + 1) = 5 + (2 * B + 4) * a := by dsimp only [L]; ring
  have hexp_crush : ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a) ≤ Real.exp (-(2 * a)) := by
    have h1 : -(8 * B + 32) * a + (3 * (1 + 2 * (a + L + 1)) + a) ≤ -(2 * a) := by
      rw [hK1_eq]; nlinarith only [hB, ha800]
    calc ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a)
        ≤ Real.exp (-(8 * B + 32) * a) * Real.exp (3 * (1 + 2 * (a + L + 1)) + a) :=
          mul_le_mul_of_nonneg_right hε_exp (Real.exp_pos _).le
      _ = Real.exp (-(8 * B + 32) * a + (3 * (1 + 2 * (a + L + 1)) + a)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(2 * a)) := Real.exp_le_exp.mpr h1
  have hak_exp : C_poly * a ^ kD * Real.exp (-(2 * a)) ≤ 1 / 2 := by
    have hfac : a ^ kD ≤ (kD.factorial : ℝ) * Real.exp a := by
      have h1 := Real.pow_div_factorial_le_exp a ha0.le kD
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos kD))] at h1
      linarith only [h1]
    have hCp0 : 0 < C_poly := by dsimp only [C_poly]; positivity
    have he_big : 2 * C_poly * (kD.factorial : ℝ) + 1 ≤ Real.exp a := by
      have h1 : Real.log (2 * C_poly * (kD.factorial : ℝ) + 1) + 1 ≤ a := (le_max_right _ _).trans haAexp
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * C_poly * (kD.factorial : ℝ) + 1)]
      exact Real.exp_le_exp.mpr (by linarith only [h1])
    have he_inv : C_poly * (kD.factorial : ℝ) * Real.exp (-a) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos a)]
      linarith only [he_big]
    calc C_poly * a ^ kD * Real.exp (-(2 * a))
        ≤ C_poly * ((kD.factorial : ℝ) * Real.exp a) * Real.exp (-(2 * a)) := by gcongr
      _ = C_poly * (kD.factorial : ℝ) * (Real.exp a * Real.exp (-(2 * a))) := by ring
      _ = C_poly * (kD.factorial : ℝ) * Real.exp (-a) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ 1 / 2 := he_inv
  have ha_dk : a ^ DK ≤ a ^ kD := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha1
      (by dsimp only [kD]; push_cast; linarith only [Nat.le_ceil DK])
  have ha_sq : a ^ 2 ≤ a ^ kD := pow_le_pow_right₀ ha1 (by dsimp only [kD]; omega)
  have hM_le : 1 + M₀ + 2 * a ≤ (1 + M₀ + 2) * a := by nlinarith only [hM₀, ha1]
  have hM_sq : (1 + M₀ + 2 * a) ^ 2 ≤ (1 + M₀ + 2) ^ 2 * a ^ kD := by
    calc (1 + M₀ + 2 * a) ^ 2 ≤ ((1 + M₀ + 2) * a) ^ 2 := pow_le_pow_left₀ (by positivity) hM_le 2
      _ = (1 + M₀ + 2) ^ 2 * a ^ 2 := mul_pow _ _ 2
      _ ≤ (1 + M₀ + 2) ^ 2 * a ^ kD := mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)
  have hK1_pos : 0 ≤ 1 + 2 * (a + L + 1) := by rw [hK1_eq]; positivity
  have hexp_ge1 : 1 ≤ Real.exp (1 + 2 * (a + L + 1)) := Real.one_le_exp hK1_pos
  have hdiff_le : (2 * (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) *
      (1 + M₀ + 2 * a) + 2 * ε * (CK * a ^ DK)) * Real.exp (1 + 2 * (a + L + 1)) ≤ 1 / 2 := by
    have h_alg : (2 * (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) *
        (1 + M₀ + 2 * a) + 2 * ε * (CK * a ^ DK)) * Real.exp (1 + 2 * (a + L + 1)) ≤
        (4 * (1 + M₀ + 2 * a) ^ 2 + 2 * CK * a ^ DK) *
          (ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a)) := by
      have he1 : Real.exp (2 * (1 + 2 * (a + L + 1))) * Real.exp a * Real.exp (1 + 2 * (a + L + 1)) =
          Real.exp (3 * (1 + 2 * (a + L + 1)) + a) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (1 + 2 * (a + L + 1)) ≤ Real.exp (3 * (1 + 2 * (a + L + 1)) + a) :=
        Real.exp_le_exp.mpr (by linarith only [hK1_pos, ha0])
      have hε0 : 0 ≤ ε := Real.rpow_nonneg hPs0.le _
      have hterm2 : 2 * ε * (CK * a ^ DK) * Real.exp (1 + 2 * (a + L + 1)) ≤
          2 * CK * a ^ DK * (ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a)) := by
        calc 2 * ε * (CK * a ^ DK) * Real.exp (1 + 2 * (a + L + 1))
            = 2 * CK * a ^ DK * (ε * Real.exp (1 + 2 * (a + L + 1))) := by ring
          _ ≤ 2 * CK * a ^ DK * (ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a)) := by gcongr
      calc _ = 4 * (1 + M₀ + 2 * a) ^ 2 *
                (ε * (Real.exp (2 * (1 + 2 * (a + L + 1))) * Real.exp a * Real.exp (1 + 2 * (a + L + 1)))) +
              2 * ε * (CK * a ^ DK) * Real.exp (1 + 2 * (a + L + 1)) := by ring
        _ = 4 * (1 + M₀ + 2 * a) ^ 2 * (ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a)) +
              2 * ε * (CK * a ^ DK) * Real.exp (1 + 2 * (a + L + 1)) := by rw [he1]
        _ ≤ 4 * (1 + M₀ + 2 * a) ^ 2 * (ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a)) +
              2 * CK * a ^ DK * (ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a)) := add_le_add le_rfl hterm2
        _ = _ := by ring
    have hpoly : 4 * (1 + M₀ + 2 * a) ^ 2 + 2 * CK * a ^ DK ≤ C_poly * a ^ kD := by
      dsimp only [C_poly]
      have h1 : 4 * (1 + M₀ + 2 * a) ^ 2 ≤ 4 * (1 + M₀ + 2) ^ 2 * a ^ kD := by
        have := mul_le_mul_of_nonneg_left hM_sq (show (0 : ℝ) ≤ 4 by norm_num)
        linarith only [this, show 4 * ((1 + M₀ + 2) ^ 2 * a ^ kD) = 4 * (1 + M₀ + 2) ^ 2 * a ^ kD by ring]
      have h2 : 2 * CK * a ^ DK ≤ 2 * CK * a ^ kD := mul_le_mul_of_nonneg_left ha_dk (by positivity)
      linarith only [h1, h2]
    calc _ ≤ (4 * (1 + M₀ + 2 * a) ^ 2 + 2 * CK * a ^ DK) *
            (ε * Real.exp (3 * (1 + 2 * (a + L + 1)) + a)) := h_alg
      _ ≤ (C_poly * a ^ kD) * Real.exp (-(2 * a)) := by gcongr
      _ ≤ 1 / 2 := hak_exp
  have hrob_le : 2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a ≤ 1 / 2 := by
    have hε0 : 0 ≤ ε := Real.rpow_nonneg hPs0.le _
    have h2M : 1 ≤ 2 * (1 + M₀ + 2 * a) := by linarith only [hM₀, ha0]
    have h1 : 2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a ≤
        (2 * (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) *
          (1 + M₀ + 2 * a) + 2 * ε * (CK * a ^ DK)) * Real.exp (1 + 2 * (a + L + 1)) := by
      have ha : 0 ≤ 2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a := by positivity
      have hb : 0 ≤ 2 * ε * (CK * a ^ DK) := by positivity
      calc _ = (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) * 1 * 1 := by ring
        _ ≤ (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) *
              (2 * (1 + M₀ + 2 * a)) * Real.exp (1 + 2 * (a + L + 1)) := by gcongr
        _ ≤ (2 * (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) *
              (1 + M₀ + 2 * a) + 2 * ε * (CK * a ^ DK)) * Real.exp (1 + 2 * (a + L + 1)) := by
            have h3 : (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) *
                (2 * (1 + M₀ + 2 * a)) =
                2 * (2 * ε * Real.exp (2 * (1 + 2 * (a + L + 1))) * (1 + M₀ + 2 * a) * Real.exp a) *
                  (1 + M₀ + 2 * a) := by ring
            rw [h3]; gcongr; linarith only [hb]
    exact h1.trans hdiff_le
  exact ⟨haRec, hZ23, hZP, haZ, hPbig, h4BaP, h28, hrob_le, hdiff_le.trans (by norm_num)⟩

private lemma mulOp_eq_of_fun_eq {μ : Measure ℝ} {V₁ V₂ : ℝ → ℝ}
    (hV₁ : Measurable V₁) (hV₂ : Measurable V₂)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hb₁ : ∀ x, |V₁ x| ≤ K₁) (hb₂ : ∀ x, |V₂ x| ≤ K₂)
    (heq : V₁ = V₂) (u : Lp ℂ 2 μ) :
    mulOp V₁ hV₁ hK₁ hb₁ u = mulOp V₂ hV₂ hK₂ hb₂ u := by
  apply Lp.ext
  filter_upwards [mulOp_ae V₁ hV₁ hK₁ hb₁ u, mulOp_ae V₂ hV₂ hK₂ hb₂ u] with t h1 h2
  rw [h1, h2, heq]

set_option maxHeartbeats 4000000 in
/-- **Unprojected `j = 0` burning row bounds on the compact scaled annulus
`a • 𝒦 = {|Re z| ≤ 2γ a, (ρ/8) a ≤ ‖z‖ ≤ (B + 1) a}`** for the constructed family (`hF : ColdFamily K K'`). -/
theorem burncompact_annulus_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν ρ B γ M : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hB : 1 < B) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hγ0 : 0 < γ) (hγρ : γ < ρ / 16) (hM0 : 0 < M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C_an D_an β₀ : ℝ, 0 ≤ C_an ∧ 0 ≤ D_an ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let hν0 : 0 < ν := by linarith
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          2 * (B + 1) * a ≤ P ∧
          ∀ z : ℂ, |z.re| ≤ 2 * γ * a → (ρ / 8) * a ≤ ‖z‖ → ‖z‖ ≤ (B + 1) * a →
            z ∈ nonEig 𝓛 ∧
            ∀ h : Lp ℂ 2 (ouMeasure a),
              ‖R z (R10.burnSource ν Pr h)‖ ≤ C_an * a ^ D_an * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
              R10.pairFormDomain ha (R z (R10.burnSource ν Pr h)) ∧
              R10.y0Norm ha Pr P (max M 1) (R z (R10.burnSource ν Pr h)) ≤ C_an * a ^ D_an * ‖h‖ ∧
              ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr h))‖ ≤
                C_an * a ^ D_an / P * ‖h‖ := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hμ₀ : 0 < (1 - ν) / 400 := by linarith only [hν2]
  have hμ₀1 : (1 - ν) / 400 ≤ 1 := by linarith only [hν1]
  let M₁ : ℝ := max M 1
  have hM₁_ge1 : 1 ≤ M₁ := le_max_right M 1
  let ρ₁ : ℝ := ρ / 16
  let B₀ : ℝ := (B + 1) / 2
  let δ : ℝ := ρ / 8
  let N_k : ℕ := ⌈B₀⌉₊
  let N_cold : ℝ := max 40 (32 * (B + 4))
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; positivity
  have hρ₁_le_B₀ : ρ₁ ≤ B₀ := by dsimp only [ρ₁, B₀]; linarith only [hρ1, hB]
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  -- Assemble all precompiled family prerequisites
  obtain ⟨β_inv, Kc, hKc, hinv_fam⟩ :=
    lowv4_compact_inverse_family hF hν1 hν2 hμ₀ le_rfl hρ0 hρ1 hB hγ0 hγρ
  obtain ⟨Kc_fl, Dc_fl, _, Kn_fl, hKc_fl, hDc_fl, _, hKn_fl, β_fl, hfl_fam⟩ :=
    fixedlowv4_localized_family hF hν1 hν2 (ρ := ρ / 8) (B := B + 1)
      (by positivity) (by linarith only [hρ1]) (by linarith only [hB])
  obtain ⟨C_lk, hClk0, β_lk, hlk_fam⟩ :=
    lowv4_kernels_family hF (ρ := ρ / 8) (B := B + 1) (by positivity) (by positivity)
  obtain ⟨a_m3, C_m3, ha_m3, hCm3, hm3⟩ := m3_frameKernel_bounds_compact hρ₁_pos hρ₁_le_B₀
  have hKb_comp : IsCompact (compactKb ρ₁ B₀) := isCompact_compactKb ρ₁ B₀
  have hKb_ne0 : ∀ b ∈ compactKb ρ₁ B₀, b ≠ 0 := fun b hb h0 => by
    have := hb.2.1; rw [h0, norm_zero] at this; linarith only [this, hρ₁_pos]
  have hKb_re : ∀ b ∈ compactKb ρ₁ B₀, -1 < b.re := fun b hb => by
    linarith only [(abs_le.mp hb.1).1]
  obtain ⟨a_m2, cW, _, ha_m2, hcW, _, hm2⟩ := KummerFrame.m2_wronskian_bounds_compact hKb_comp hKb_ne0 hKb_re
  obtain ⟨A_fr, CK, DK, hA_fr, hCK0, hDK0, hKratio⟩ :=
    fl_free_ratio (ν := ν) (ρ := ρ / 8) (B := B + 1) hν0 (by positivity) (by linarith only [hρ1])
  have hCl_comp : IsCompact (lowAnnulusCl (ρ / 8) (B + 1)) := isCompact_lowAnnulusCl (ρ / 8) (B + 1)
  have hCl_ne0 : ∀ b ∈ lowAnnulusCl (ρ / 8) (B + 1), b ≠ 0 := fun b hb h0 => by
    have := hb.2.1; rw [h0, norm_zero] at this; linarith only [this, hρ0]
  have hCl_re : ∀ b ∈ lowAnnulusCl (ρ / 8) (B + 1), -1 < b.re := fun b hb => by
    linarith only [hb.1]
  obtain ⟨A_out, M₀, hA_out, hM₀, hout⟩ :=
    local_outer hν0 hμ₀.le hCl_comp hCl_ne0 hCl_re
  obtain ⟨KN_cold, hKN_cold, hdata_fn⟩ := family_scale_data hF N_cold (by dsimp only [N_cold]; positivity)
  let MW : ℝ := KN_cold + M₁ + 1800
  have hMW_ge1 : 1 ≤ MW := by dsimp only [MW]; linarith only [hKN_cold, hM₁_ge1]
  obtain ⟨C_rel, hCrel0, β_dat, hdat_fam⟩ := hdata_fn (MW + 96) (by dsimp only [MW]; linarith only [hM₁_ge1])
  obtain ⟨β_cp, hcp_fam⟩ := coupledProfile_family hF
  obtain ⟨β_fuel, hfuel_fam⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β_mass, hmass_fam⟩ := reaction_mass_family hF
  obtain ⟨β_hf, hhf_fam⟩ := hot_fuel_profile_family hF (Astar := 40) (by norm_num)
  obtain ⟨_, _, β_H1, hH1_fam⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨_, C_pin_c, β_ref, _, hCpinc0, href_fam⟩ :=
    refCol_y0_pin_family hF hν1 hν2.le hM₁_ge1 hω hωs hd₀
  obtain ⟨A_cold, hAcold800, hcold_arith⟩ :=
    compact_cold_small_of_a hB hM₀ hCK0 hDK0 hMW_ge1
  -- Opaque `β`-independent constants
  let K1_e : ℝ := Kn_fl + 2 * Kn_fl ^ 2
  let CE : ℝ := Real.sqrt K1_e + (1 + 2 * K1_e)
  have hCE0 : 0 ≤ CE := by dsimp only [CE, K1_e]; positivity
  let Rtot : ℝ := 1 + 2 * Crho
  have hRtot0 : 0 ≤ Rtot := by dsimp only [Rtot]; linarith only [Crho_nonneg]
  let CrE : ℝ := Real.sqrt (2016 * Real.exp 1 * (MW + 1) * Rtot + C_lk + 4 * Kc_fl ^ 2 + 1)
  have hCrE0 : 0 ≤ CrE := Real.sqrt_nonneg _
  let De : ℝ := max (2 * Dc_fl) 1
  have hDe0 : 0 ≤ De := le_trans zero_le_one (le_max_right _ _)
  let CL : ℝ := 4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (4 * (MW + 1) / ν) +
    2 * C_lk + 4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (1 / ν) + 1
  have hCL0 : 0 ≤ CL := by dsimp only [CL]; positivity
  let D_fr : ℝ := (N_k : ℝ) + 4 + DK + De + 3
  let CD_m : ℝ := Real.sqrt (2 * (Kn_fl + 2 * Kn_fl ^ 2))
  let C_fr : ℝ := 2 * Real.sqrt 2 * ((9 + 6 / δ) * Kn_fl + 4 * CD_m) +
    (1 + C_m3 * (CK + 1) + 12 * C_m3) * (CL + 2 * Real.sqrt 2 * (Kn_fl + CD_m)) +
    Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (CE + CrE + CE)
  let C_samp : ℝ := Real.sqrt (4 * C_fr ^ 2 + ((9 + 6 / δ) * CE) ^ 2)
  let D_tot : ℝ := 2 * D_fr + Dc_fl + De + 4
  let C_tot : ℝ := (1 + 9 + 6 / δ) * (2 * CE + Kc_fl * (2 * Kc * C_samp)) +
    (CL + 2 * C_fr) + (CL + C_fr) * (2 * Kc * C_samp) + (CE + CrE * (2 * Kc * C_samp)) + 1
  obtain ⟨C_an, hCan_def⟩ : ∃ x : ℝ, x = max C_tot (C_pin_c * C_tot) := ⟨_, rfl⟩
  obtain ⟨D_an, hDan_def⟩ : ∃ x : ℝ, x = D_tot := ⟨_, rfl⟩
  -- Extra `a` thresholds for `rel` (`3 C_rel a^6 / Ps ≤ 1/4`) and `m3`/`m2`/`fl`/`out`
  let A_rel : ℝ := 8 * Real.log (12 * C_rel * (Nat.factorial 6 : ℝ) + 1) + 200
  let A_big : ℝ := max (max (max A_cold A_rel) (max a_m3 a_m2)) (max (max A_fr A_out) 50000)
  let β_all : ℝ := max (max (max (max β_inv β_fl) (max β_lk β_dat))
      (max (max β_cp β_fuel) (max β_mass β_hf)))
    (max (max β_H1 β_ref) (max (Real.exp A_big) 32))
  refine ⟨C_an, D_an, β_all, ?_, ?_, fun β hβ => ?_⟩
  · rw [hCan_def]; exact le_trans (by dsimp only [C_tot]; positivity) (le_max_left _ _)
  · rw [hDan_def]; dsimp only [D_tot, D_fr]; positivity
  -- Extract β-thresholds
  have hβ1 : max (max (max β_inv β_fl) (max β_lk β_dat))
      (max (max β_cp β_fuel) (max β_mass β_hf)) ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : max (max β_H1 β_ref) (max (Real.exp A_big) 32) ≤ β := (le_max_right _ _).trans hβ
  have hβ_inv : β_inv ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ1
  have hβ_fl : β_fl ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ1
  have hβ_lk : β_lk ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ1
  have hβ_dat : β_dat ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ1
  have hβ_cp : β_cp ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ1
  have hβ_fuel : β_fuel ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ1
  have hβ_mass : β_mass ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ1
  have hβ_hf : β_hf ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ1
  have hβ_H1 : β_H1 ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_ref : β_ref ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_exp : Real.exp A_big ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ2
  have hβ32 : 32 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ2
  have hβ0 : 0 < β := by linarith only [hβ32]
  -- Instantiate family data at `β`
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  obtain ⟨ha, Pr, Γ, Φ, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hinv⟩ := hinv_fam β hβ_inv
  obtain ⟨_, Pr_fl, Γ_fl, Φ_fl, Ps_fl, hPs_fl0, hPE_fl, hPμ_fl, hPF_fl, HΓ_fl, HΦ_fl,
    ⟨ξm_fl, hξm_fl, hmax_fl, hPs_fl_eq⟩, hfl⟩ := hfl_fam β hβ_fl
  obtain ⟨_, hEm_lk, KE_lk, hEK_lk, hcn_lk, H_lk, hlk⟩ := hlk_fam β hβ_lk ν hνI
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, h5e4, hla, ha3, hPstar, hrel, hhot_mom, hc0_lt,
    htail, hcold_E⟩ := hdat_fam β hβ_dat ν hνI
  obtain ⟨Pr_cp, hPE_cp, -, hPμ_cp, hPF_cp, hPEc_cp, hPFc_cp, _⟩ := hcp_fam β hβ_cp ν hνI
  obtain ⟨_, _, _, _, _, Hfuel, -, -, -⟩ := hfuel_fam β hβ_fuel ν hνI
  obtain ⟨hmassI, hmassV, _⟩ := hmass_fam β hβ_mass ν hνI
  obtain ⟨hμa0, hμa1, hhotR⟩ := hhf_fam β hβ_hf ν hνI
  obtain ⟨ξ1, hξ1, hmax1, hf0, hβν, hcoldf⟩ := hH1_fam β hβ_H1 ν hνI y hbox hGt
  obtain ⟨_, Ps_ref, hPs_ref0, ⟨ξm_ref, hξm_ref, hmax_ref, hPs_ref_eq⟩, _, hP16, _, hP2Ps_ref, hPs2P_ref,
    _, _, hstrip_sub_ref, _, _, hpin_in, hpin_c_le, _, _⟩ := href_fam β hβ_ref
  let Ps : ℝ := asmP K K' β ν y ξm
  -- Unify all `Ps` values (`Ps_fl = Ps`, `Ps_ref = Ps`)
  have hPs_fl : Ps_fl = Ps := by
    rw [hPs_fl_eq]; unfold Ps asmP
    have h1 : asmW K K' β ν y ξm_fl = asmW K K' β ν y ξm :=
      le_antisymm (hmax ξm_fl hξm_fl) (hmax_fl ξm hξm)
    rw [h1]
  have hPs_ref : Ps_ref = Ps := by
    rw [hPs_ref_eq]; unfold Ps asmP
    have h1 : asmW K K' β ν y ξm_ref = asmW K K' β ν y ξm :=
      le_antisymm (hmax ξm_ref hξm_ref) (hmax_ref ξm hξm)
    rw [h1]
  have hstrip_sub_ref' : R10.obsStrip P M₁ ⊆ R10.obsStrip Ps (M₁ + 1) := by
    simpa only [hPs_ref] using hstrip_sub_ref
  rw [hPs_ref] at hP2Ps_ref hPs2P_ref
  clear hstrip_sub_ref
  have hstrip_sub_ref := hstrip_sub_ref'
  -- Continuity of `Pr.E` and `Pr.F` from `Pr_cp`
  have hPEc : Continuous Pr.E := by rw [hPE, ← hPE_cp]; exact hPEc_cp
  have hPFc : Continuous Pr.F := by
    have : Pr.F = Pr_cp.F := funext fun t => by rw [hPF t, hPF_cp t]
    rw [this]; exact hPFc_cp
  -- Large-`a` inequalities from `A_big ≤ Real.log β ≤ a`
  have ha_Abig : A_big ≤ a := (Real.le_log_iff_exp_le hβ0 |>.mpr hβ_exp).trans hla
  have ha_Acold : A_cold ≤ a := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha_Abig
  have ha_Arel : A_rel ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha_Abig
  have ha_m3' : a_m3 ≤ a := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha_Abig
  have ha_m2' : a_m2 ≤ a := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha_Abig
  have ha_fr' : A_fr ≤ a := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ha_Abig
  have ha_out' : A_out ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ha_Abig
  have ha400 : 400 ≤ a := by linarith only [h5e4]
  have ha1 : 1 ≤ a := by linarith only [h5e4]
  have hP0 : 0 < P := by linarith only [hP16]
  have hPs16 : 16 ≤ Ps := by linarith only [hβP, hβ32]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs16]
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  have hexp_Ps : Real.exp (a / 4) ≤ Ps := by
    obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
    have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    have he4 : 8 ≤ Real.exp (a / 4) := by
      have h1 := Real.add_one_le_exp (a / 4); linarith only [h1, h5e4]
    have hsq : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith only [hPstar, hPlo, hsa, he4, hsq, Real.exp_pos (a / 4)]
  -- Invoke `compact_cold_small_of_a`
  obtain ⟨haRec, hZ23, hZP3, haZ, hPbig, h4BaP, hε28_exp, hε_rob, hε_diff⟩ :=
    hcold_arith a Ps ha_Acold hPs16 hexp_Ps ha3
  have h2BaP : 2 * (B + 1) * a ≤ P := by linarith only [h4BaP, hPs2P_ref]
  let L : ℝ := Real.log Ps
  let Z : ℝ := MW * L
  have hL_lo : a / 4 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hexp_Ps; rwa [Real.log_exp] at this
  have hL26 : 26 ≤ L := by linarith only [hL_lo, h5e4]
  have hL1 : 1 ≤ L := by linarith only [hL26]
  -- Existence of the global coupled resolvent `R`
  let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  obtain ⟨R, HR, -, -, -⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  -- Unify `(Γ_fl, Φ_fl, Pr_fl)` with `(Γ, Φ, Pr)`
  have hVm_Pr : Pr.Vm.f = fun t => mMu K ν a y.2.2.1 - profE K K' β ν y t := by
    funext t; show Pr.μ - Pr.E t = _; rw [hPE, hPμ]
  obtain ⟨_, hΦ_fl_eq⟩ := fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le
    (hPE.trans hPE_fl.symm) (hPμ.trans hPμ_fl.symm) HΦ HΦ_fl
  have hSr_fl : ((Pr_fl.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr.Sr hν0).op :=
    mult_op_eq_of_eq (Pr_fl.Sr hν0) (Pr.Sr hν0) fun t => by
      show Real.sqrt (ν⁻¹ * Pr_fl.F t) = Real.sqrt (ν⁻¹ * Pr.F t); rw [hPF_fl t, hPF t]
  -- Total reaction mass `∫ r ≤ Rtot * Ps` and tail integral `∫_{tail} r ≤ Ps ^ (-20)`
  have hrel_14 : 3 * C_rel * a ^ 6 / Ps ≤ 1 / 4 := by
    have ha6 : a ^ 6 ≤ (Nat.factorial 6 : ℝ) * Real.exp a := by
      have h1 := Real.pow_div_factorial_le_exp a ha.le 6
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 6))] at h1; linarith only [h1]
    have hPs_e : Real.exp (a / 4) ≤ Ps := hexp_Ps
    -- Better: `Pstar a ≤ 2 Ps` gives `Ps ≥ exp(a/2)/8 ≥ exp(a/4) * exp(a/4) / 8`, wait: `a^6` vs `exp(a/4)`:
    -- `a^6 = 4^6 * (a/4)^6 ≤ 4^6 * 6! * exp(a/4)` — NO, `exp(a/2) / 8` beats `exp(a)`? Wait: `a/2 < a`!
    -- Instead use `(a/8)^6 / 6! ≤ exp(a/8)` so `a^6 ≤ 8^6 * 6! * exp(a/8)`, and `Ps ≥ exp(a/4) = exp(a/8) * exp(a/8)`!
    have ha6' : (a / 8) ^ 6 ≤ (Nat.factorial 6 : ℝ) * Real.exp (a / 8) := by
      have h1 := Real.pow_div_factorial_le_exp (a / 8) (by positivity) 6
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 6))] at h1; linarith only [h1]
    have ha6_8 : a ^ 6 ≤ (8 ^ 6 * (Nat.factorial 6 : ℝ)) * Real.exp (a / 8) := by
      calc a ^ 6 = 8 ^ 6 * (a / 8) ^ 6 := by ring
        _ ≤ 8 ^ 6 * ((Nat.factorial 6 : ℝ) * Real.exp (a / 8)) := mul_le_mul_of_nonneg_left ha6' (by positivity)
        _ = (8 ^ 6 * (Nat.factorial 6 : ℝ)) * Real.exp (a / 8) := by ring
    have he8 : 12 * C_rel * (8 ^ 6 * (Nat.factorial 6 : ℝ)) ≤ Real.exp (a / 8) := by
      have h1 : 8 * Real.log (12 * C_rel * (Nat.factorial 6 : ℝ) + 1) + 200 ≤ a := ha_Arel
      have h86 : (8 : ℝ) ^ 6 ≤ Real.exp 18 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc (8 : ℝ) ^ 6 = 2 ^ 18 := by norm_num
          _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ zero_le_two he2 18
          _ = Real.exp 18 := by rw [← Real.exp_nat_mul]; norm_num
      have hpos1 : (0 : ℝ) < 12 * C_rel * (Nat.factorial 6 : ℝ) + 1 := by positivity
      have hmul : 12 * C_rel * (8 ^ 6 * (Nat.factorial 6 : ℝ)) + 1 ≤
          (12 * C_rel * (Nat.factorial 6 : ℝ) + 1) * Real.exp 18 := by
        have he18 : 1 ≤ Real.exp 18 := Real.one_le_exp (by norm_num)
        have h12 : 0 ≤ 12 * C_rel * (Nat.factorial 6 : ℝ) := by positivity
        calc 12 * C_rel * (8 ^ 6 * (Nat.factorial 6 : ℝ)) + 1
            = (12 * C_rel * (Nat.factorial 6 : ℝ)) * (8 : ℝ) ^ 6 + 1 := by ring
          _ ≤ (12 * C_rel * (Nat.factorial 6 : ℝ)) * Real.exp 18 + 1 * Real.exp 18 :=
              add_le_add (mul_le_mul_of_nonneg_left h86 h12) (by linarith only [he18])
          _ = (12 * C_rel * (Nat.factorial 6 : ℝ) + 1) * Real.exp 18 := by ring
      have h2 : Real.log (12 * C_rel * (8 ^ 6 * (Nat.factorial 6 : ℝ)) + 1) ≤
          Real.log (12 * C_rel * (Nat.factorial 6 : ℝ) + 1) + 18 := by
        have hlg := Real.log_le_log (by positivity) hmul
        rw [Real.log_mul hpos1.ne' (Real.exp_pos _).ne', Real.log_exp] at hlg
        exact hlg
      have hpos2 : (0 : ℝ) < 12 * C_rel * (8 ^ 6 * (Nat.factorial 6 : ℝ)) + 1 := by positivity
      have h3 : Real.log (12 * C_rel * (8 ^ 6 * (Nat.factorial 6 : ℝ)) + 1) ≤ a / 8 :=
        h2.trans (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]; linarith only [h1])
      have h4 := Real.exp_le_exp.mpr h3
      rw [Real.exp_log hpos2] at h4
      linarith only [h4]
    rw [div_le_iff₀ hPs0]
    have hsq : Real.exp (a / 4) = Real.exp (a / 8) * Real.exp (a / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : 12 * C_rel * a ^ 6 ≤ Real.exp (a / 4) := by
      rw [hsq]
      calc 12 * C_rel * a ^ 6 ≤ 12 * C_rel * ((8 ^ 6 * (Nat.factorial 6 : ℝ)) * Real.exp (a / 8)) :=
            mul_le_mul_of_nonneg_left ha6_8 (by positivity)
        _ = (12 * C_rel * (8 ^ 6 * (Nat.factorial 6 : ℝ))) * Real.exp (a / 8) := by ring
        _ ≤ Real.exp (a / 8) * Real.exp (a / 8) := mul_le_mul_of_nonneg_right he8 (Real.exp_pos _).le
    linarith only [hprod, hPs_e]
  have htail21 : (∫ η in (innerC0 - Ps)..(-(KN_cold * L)),
        momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
      (∫ η in Ioi (KN_cold * L), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) ≤
      Ps ^ (-(((20 : ℕ) : ℝ) + 1)) := by
    refine htail.trans (Real.rpow_le_rpow_of_exponent_le hPs1 ?_)
    dsimp only [N_cold]; push_cast; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))]
  have hc0_abs : |innerC0| ≤ 3 := by
    have := innerC0_bounds; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hc0_abs2 : |innerC0| ≤ 2 := by
    have := innerC0_bounds; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hL0 : 0 ≤ L := by linarith only [hL1]
  obtain ⟨hRi, hRtot⟩ := fl_total_reaction Fa Pr hν0 hPF hPFc hPs0 hPs1 hKN_cold hL1 hc0_lt htail21
    (fun η hη => hrel η (hη.trans (by dsimp only [MW]; nlinarith only [hM₁_ge1, hL1])))
    hCrel0.le hrel_14
    (by nlinarith only [hc0_abs, hKN_cold, hL26])
    (by
      have h1 : KN_cold + 96 ≤ MW := by dsimp only [MW]; linarith only [hM₁_ge1]
      have h2 : (KN_cold + 96) * Real.log Ps ≤ MW * Real.log Ps := mul_le_mul_of_nonneg_right h1 hL0
      have h3 : 4 * (MW * Real.log Ps) ≤ 3000 * (MW * Real.log Ps + 1) * (2 * M₀ + 7 * a + 2) := by
        have hM : 1 ≤ 2 * M₀ + 7 * a + 2 := by linarith only [hM₀, ha]
        have hmw0 : 0 ≤ MW * Real.log Ps := mul_nonneg (by linarith only [hMW_ge1]) hL0
        nlinarith only [hM, hmw0]
      linarith only [h2, h3, hPbig])
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := fun x hx0 => by
    rw [hPF x]; unfold profE asmR; rw [max_eq_left hx0.le]
  have hKNZ : KN_cold * L ≤ Z := mul_le_mul_of_nonneg_right (by dsimp only [MW]; linarith only [hM₁_ge1]) hL0
  obtain ⟨_, hRtail_raw⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKNZ (by positivity) hc0_lt htail21 hFR
  have hRtail : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z, (Pr.Sr hν0).f x ^ 2 ≤ 1 := by
    have hSf : (fun x => (Pr.Sr hν0).f x ^ 2) = fun x => ν⁻¹ * Pr.F x :=
      funext fun x => Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
    rw [hSf]
    refine hRtail_raw.trans ?_
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hPs1
  -- Cut points `xc = x(-(Z+1))`, `x₁ = x(-Z)`, `x₂ = x(Z)`, `xh = x(0)` and pointwise bounds on `E, r`
  let xc : ℝ := xof Ps innerC0 (-(Z + 1))
  let x₁ : ℝ := xof Ps innerC0 (-Z)
  let x₂ : ℝ := xof Ps innerC0 Z
  let xh : ℝ := xof Ps innerC0 0
  have hxc_lo : 1 / 2 ≤ xc := by
    dsimp only [xc]; unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hZP3, le_abs_self innerC0]
    linarith only [h1]
  have hxc1 : xc ≤ 1 := by
    dsimp only [xc]; unfold xof
    have h1 : -(Z + 1) - innerC0 ≤ 0 := by linarith only [hZ23, innerC0_bounds.1]
    linarith only [div_nonpos_of_nonpos_of_nonneg h1 hPs0.le]
  have hxc_lt : xc < x₁ := by
    dsimp only [xc, x₁]; unfold xof
    linarith only [div_lt_div_of_pos_right (show -(Z + 1) - innerC0 < -Z - innerC0 by linarith) hPs0]
  have hx₁_le_xh : x₁ ≤ xh := by
    dsimp only [x₁, xh]; unfold xof
    linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ 0 - innerC0 by linarith only [hZ23]) hPs0.le]
  have hxh_Icc : xh ∈ Icc (1 / 2 : ℝ) (5 / 4) := by
    dsimp only [xh]; unfold xof
    constructor
    · have : -(1 / 2 : ℝ) ≤ (0 - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; linarith only [hPs16, hc0_abs, le_abs_self innerC0]
      linarith only [this]
    · have : (0 - innerC0) / Ps ≤ 1 / 4 := by
        rw [div_le_iff₀ hPs0]; linarith only [hPs16, innerC0_bounds.1]
      linarith only [this]
  have hx₂_ge1 : 1 ≤ x₂ := by
    dsimp only [x₂]; unfold xof
    linarith only [div_nonneg (show 0 ≤ Z - innerC0 by linarith only [hZ23, innerC0_bounds.2]) hPs0.le]
  have hcoldE : ∀ x ∈ Icc 0 x₁, Pr.E x ≤ Ps ^ (-N_cold) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    refine hcold_E x ⟨hx.1, hx.2.trans ?_⟩
    dsimp only [x₁]; unfold xof
    linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(KN_cold * L) - innerC0 by linarith only [hKNZ]) hPs0.le]
  have hE_hot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := fun η hη => by
    have h1 := hhot_mom η hη
    have hx_nn : 0 ≤ xof Ps innerC0 η := by
      unfold xof
      have : -(1 : ℝ) ≤ (η - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; linarith only [hη.1, hc0_abs, le_abs_self innerC0, hPs16]
      linarith only [this]
    rw [hPE]; unfold profE; rw [max_eq_left hx_nn]; exact h1
  -- Global lower bound `Ps^2 / (200 (1 + y)^2) ≤ Pr.E y` for `y ≥ xh`
  have hPstar1 : 1 ≤ Pstar a := by linarith only [hP16]
  have hPstar_pos : 0 < Pstar a := by linarith only [hPstar1]
  have hlogPstar : Real.log (Pstar a) ≤ L + 1 := by
    dsimp only [L]
    rw [← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
    exact Real.log_le_log hPstar_pos (by have := Real.exp_one_gt_d9; nlinarith only [this, hPstar, hPs0])
  have hthr40 : aR β y + 20 * (40 + 3) * Real.log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) ≤ x₂ := by
    show 1 + (cutZ β - innerC0) / Pstar a + 20 * (40 + 3) * Real.log (Pstar a) / Pstar a ≤ x₂
    dsimp only [x₂]; unfold xof
    have hlP0 : 0 ≤ Real.log (Pstar a) := Real.log_nonneg hPstar1
    have hcz6 : cutZ β ≤ 6 * L := by
      unfold cutZ; dsimp only [L]; linarith only [Real.log_le_log hβ0 hβP]
    have hcz_lo : 6 ≤ cutZ β := by unfold cutZ; linarith only [Fa.hlog]
    have hN0 : 0 ≤ cutZ β - innerC0 + 860 * Real.log (Pstar a) := by
      linarith only [hcz_lo, innerC0_bounds.2, hlP0]
    have e : (cutZ β - innerC0) / Pstar a + 20 * (40 + 3) * Real.log (Pstar a) / Pstar a =
        (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Pstar a := by ring
    rw [add_assoc, e]
    have h1 : (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Pstar a ≤
        2 * (cutZ β - innerC0 + 860 * Real.log (Pstar a)) / Ps := by
      rw [div_le_div_iff₀ hPstar_pos hPs0]; nlinarith only [hPs2P_ref, hN0]
    have h2 : 2 * (cutZ β - innerC0 + 860 * Real.log (Pstar a)) ≤ Z - innerC0 := by
      dsimp only [Z, MW]; nlinarith only [hcz6, hlogPstar, innerC0_bounds.1, innerC0_bounds.2,
        hKN_cold, hM₁_ge1, hL26]
    linarith only [h1, div_le_div_of_nonneg_right h2 hPs0.le]
  have hE_lo : ∀ t : ℝ, xh ≤ t → Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Pr.E t := by
    intro t ht
    by_cases ht2 : t ≤ x₂
    · let ηt : ℝ := innerC0 + Ps * (t - 1)
      have hxt : xof Ps innerC0 ηt = t := by dsimp only [ηt]; unfold xof; field_simp; ring
      have hηt : ηt ∈ Icc 0 Ps := by
        constructor
        · have h1 : (0 - innerC0) / Ps ≤ t - 1 := by
            dsimp only [xh] at ht; unfold xof at ht; linarith only [ht]
          rw [div_le_iff₀ hPs0] at h1; dsimp only [ηt]; linarith only [h1]
        · have h1 : t - 1 ≤ (Z - innerC0) / Ps := by
            dsimp only [x₂] at ht2; unfold xof at ht2; linarith only [ht2]
          rw [le_div_iff₀ hPs0] at h1; dsimp only [ηt]
          linarith only [h1, hZP3, abs_nonneg innerC0, hZ23, hPs0]
      have hhot_t := hE_hot ηt hηt
      rw [hxt] at hhot_t
      have h1t : 1 ≤ (1 + t) ^ 2 := by nlinarith only [hxh_Icc.1, ht]
      rw [le_div_iff₀ (by positivity)] at hhot_t
      rw [div_le_iff₀ (by positivity)]
      have hE0 := Pr.hE0 t
      have h9 : Ps ^ 2 / 18 ≤ Pr.E t := by nlinarith only [hhot_t, hν1, sq_nonneg Ps]
      nlinarith only [h9, h1t, hE0, sq_nonneg Ps]
    · have ht_gt : x₂ ≤ t := le_of_not_ge ht2
      have ht1 : 1 ≤ t := hx₂_ge1.trans ht_gt
      have hE_hf := (hhotR t (hthr40.trans ht_gt)).1
      rw [hPE]; unfold profE; rw [max_eq_left (by linarith only [ht1])]
      refine le_trans ?_ hE_hf
      show Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Pstar a ^ 2 / (50 * t ^ 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4P : Ps ^ 2 ≤ 4 * Pstar a ^ 2 := by
        have h1 : Ps ≤ 2 * Pstar a := hPs2P_ref
        nlinarith only [h1, hPs0, hPstar_pos]
      have ht2_le : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith only [ht1]
      nlinarith only [h4P, ht2_le, sq_nonneg Ps, sq_nonneg (Pstar a), sq_nonneg t]
  -- Pointwise bounds on `r = ν⁻¹ Pr.F` in `[x₁, x₂)`, `[0, x₁)`, and `[x₂, ∞)`
  have hFx : ∀ x, 0 ≤ x → Pr.F x = Pr.E x * asmF K K' β ν y x := fun x hx => by
    rw [hPF x, hPE, max_eq_left hx]
  let Λr : ℝ := 2 * (1 + Z) / ν
  have hΛr0 : 0 ≤ Λr := by dsimp only [Λr]; positivity
  have hFJ : ∀ x, x₁ ≤ x → x < x₂ → ν⁻¹ * Pr.F x ≤ Λr * Pr.E x := fun x hx1 hx2 => by
    have hx0 : 0 ≤ x := by linarith only [hxc_lo, hxc_lt, hx1]
    let ηx := innerC0 + Ps * (x - 1)
    have hxη : xof Ps innerC0 ηx = x := by dsimp only [ηx]; unfold xof; field_simp; ring
    have hηx : |ηx| ≤ Z := by
      rw [abs_le]; constructor
      · have h1 : (-Z - innerC0) / Ps ≤ x - 1 := by
          dsimp only [x₁] at hx1; unfold xof at hx1; linarith only [hx1]
        rw [div_le_iff₀ hPs0] at h1; dsimp only [ηx]; linarith only [h1]
      · have h1 : x - 1 ≤ (Z - innerC0) / Ps := by
          dsimp only [x₂] at hx2; unfold xof at hx2; linarith only [hx2]
        rw [le_div_iff₀ hPs0] at h1; dsimp only [ηx]; linarith only [h1]
    have hrel_x := (hrel ηx (hηx.trans (by dsimp only [Z, MW]; nlinarith only [hL1]))).2
    have hθ := innerTheta_pos ηx
    have hmom : momF K K' β ν y Ps ηx = asmF K K' β ν y x := by rw [← hxη]; rfl
    have hfle : asmF K K' β ν y x ≤ 2 * (1 + Z) := by
      have h0 : 0 ≤ C_rel * a ^ 6 / Ps := by positivity
      have h1 : C_rel * a ^ 6 / Ps ≤ 1 := by
        linarith only [hrel_14, h0, show 3 * C_rel * a ^ 6 / Ps = 3 * (C_rel * a ^ 6 / Ps) by ring]
      have h2 := (abs_le.mp (hrel_x.trans h1)).2
      rw [div_sub_one hθ.ne', div_le_one hθ] at h2; rw [← hmom]
      have h3 := innerTheta_le_one_add_abs ηx
      linarith only [h2, h3, hηx]
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hf0' : 0 ≤ asmF K K' β ν y x := (Fa.fpos x hx0).le
    dsimp only [Λr]
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν y x) ≤ ν⁻¹ * (Pr.E x * (2 * (1 + Z))) := by gcongr
      _ = 2 * (1 + Z) / ν * Pr.E x := by field_simp
  have hPs_ξ1 : asmP K K' β ν y ξ1 = Ps := by
    unfold Ps asmP
    have h1 : asmW K K' β ν y ξ1 = asmW K K' β ν y ξm :=
      le_antisymm (hmax ξ1 hξ1) (hmax1 ξm hξm)
    rw [h1]
  have hcoldF : ∀ x, 0 ≤ x → x ≤ x₁ → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := fun x hx0 hx1 => by
    have hxr : x ∈ Icc 0 (1 + (-(10 * L) - innerC0) / Ps) := by
      refine ⟨hx0, hx1.trans ?_⟩
      dsimp only [x₁]; unfold xof
      have h10 : 10 * L ≤ Z := by dsimp only [Z, MW]; nlinarith only [hKN_cold, hM₁_ge1, hL1]
      linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(10 * L) - innerC0 by linarith only [h10]) hPs0.le]
    obtain ⟨-, -, -, hfx⟩ := hcoldf x (by rw [hPs_ξ1]; exact hxr)
    have hEx : Pr.E x ≤ Ps ^ (-(30 : ℝ)) := (hcoldE x ⟨hx0, hx1⟩).trans
      (Real.rpow_le_rpow_of_exponent_le hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))]))
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hfx' : asmF K K' β ν y x ≤ β * ν := by rw [← hf0]; exact hfx
    have hP30 : Ps ^ (-(30 : ℝ)) = Ps ^ (-(28 : ℝ)) / Ps ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hPs0, show -(30 : ℝ) = -(28 : ℝ) - (2 : ℝ) by norm_num]
    have hP2 : Ps ^ (2 : ℝ) = Ps ^ 2 := by norm_cast
    have hf0'' : 0 ≤ asmF K K' β ν y x := (Fa.fpos x hx0).le
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν y x) ≤ ν⁻¹ * (Ps ^ (-(30 : ℝ)) * (β * ν)) := by gcongr
      _ = Ps ^ (-(28 : ℝ)) * (β / Ps ^ 2) := by rw [hP30, hP2]; field_simp [hν0.ne', hPs0.ne']
      _ ≤ Ps ^ (-(28 : ℝ)) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; nlinarith only [hβP, hPs1]
      _ = Ps ^ (-(28 : ℝ)) := mul_one _
  have hhotF : ∀ x, x₂ ≤ x → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := fun x hx => by
    have hx1 : 1 ≤ x := hx₂_ge1.trans hx
    obtain ⟨-, -, -, -, -, hR, -⟩ := hhotR x (hthr40.trans hx)
    have hr : ν⁻¹ * Pr.F x = profR K K' ν β x := by
      rw [hFx x (by linarith only [hx1]), hPE]; unfold profR profE
      rw [max_eq_left (by linarith only [hx1])]; ring
    rw [hr]; refine hR.trans ?_
    have hxp : x ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hμa1])
    have hP40 : Pstar (famA K K' ν β) ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ)) := by
      show Pstar a ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ))
      rw [Real.rpow_def_of_pos hPstar_pos, Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log Ps ≤ Real.log (Pstar a) + Real.log 2 := by
        rw [← Real.log_mul hPstar_pos.ne' (by norm_num)]
        exact Real.log_le_log hPs0 (by linarith only [hPs2P_ref])
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
      nlinarith only [h1, h2, hL26]
    calc _ ≤ Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hxp (Real.rpow_nonneg hPstar_pos.le _)
      _ ≤ Ps ^ (-(28 : ℝ)) := by rw [mul_one]; exact hP40
  -- Split `√E = SE_in + SE_out` and `√r = Sr_in + Sr_out` for `burncompact_local_at`
  let SE_in : Mult := multRetained Pr.SE x₁
  let SE_out : Mult := multDiscarded Pr.SE x₁ (Ps ^ (-(28 : ℝ))) (fun t ht => by
    show Real.sqrt (Pr.E t) ^ 2 ≤ Ps ^ (-(28 : ℝ))
    rw [Real.sq_sqrt (Pr.hE0 t)]
    exact (hcoldE t ht).trans (Real.rpow_le_rpow_of_exponent_le hPs1
      (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))])))
  let Sr_in : Mult := ⟨Set.indicator (Ico x₁ x₂) (Pr.Sr hν0).f,
    (Pr.Sr hν0).meas.indicator measurableSet_Ico, (Pr.Sr hν0).K, (Pr.Sr hν0).K0, fun t => by
      by_cases ht : t ∈ Ico x₁ x₂
      · rw [Set.indicator_of_mem ht]; exact (Pr.Sr hν0).bound t
      · rw [Set.indicator_of_notMem ht, abs_zero]; exact (Pr.Sr hν0).K0⟩
  let Sr_out : Mult := ⟨Set.indicator (Ico x₁ x₂)ᶜ (Pr.Sr hν0).f,
    (Pr.Sr hν0).meas.indicator measurableSet_Ico.compl, (Pr.Sr hν0).K, (Pr.Sr hν0).K0, fun t => by
      by_cases ht : t ∈ (Ico x₁ x₂)ᶜ
      · rw [Set.indicator_of_mem ht]; exact (Pr.Sr hν0).bound t
      · rw [Set.indicator_of_notMem ht, abs_zero]; exact (Pr.Sr hν0).K0⟩
  have hSr_split : ∀ h : Lp ℂ 2 (ouMeasure a),
      ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h =
        (Sr_in.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h +
        (Sr_out.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h := fun h => by
    apply Lp.ext
    filter_upwards [(Pr.Sr hν0).op_ae h, Sr_in.op_ae h, Sr_out.op_ae h,
      Lp.coeFn_add (Sr_in.op h) (Sr_out.op h)] with t h0 h1 h2 h3
    rw [h3, Pi.add_apply, h0, h1, h2]
    by_cases ht : t ∈ Ico x₁ x₂
    · simp only [Sr_in, Sr_out, Set.indicator_of_mem ht, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht),
        Complex.ofReal_zero, zero_mul, add_zero]
    · simp only [Sr_in, Sr_out, Set.indicator_of_notMem ht, Set.indicator_of_mem (Set.mem_compl ht),
        Complex.ofReal_zero, zero_mul, zero_add]
  -- Reaction mass `∫ r m = 2 a C₀²` and outside `[x₁, x₂]` `r ≤ 1` for `burnlow_sample_at`
  obtain ⟨hmass_int, hmass_eq⟩ := family_mass_Sr Pr hν0 ha hPF hmassI hmassV
  have hr_out : ∀ t : ℝ, 0 < t → t ∉ Icc x₁ x₂ → (Pr.Sr hν0).f t ^ 2 ≤ 1 := fun t ht0 hnot => by
    have hSf : (Pr.Sr hν0).f t ^ 2 = ν⁻¹ * Pr.F t :=
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t))
    rw [hSf]
    have hor : t < x₁ ∨ x₂ < t := by by_contra h; push Not at h; exact hnot ⟨h.1, h.2⟩
    rcases hor with hlt | hgt
    · exact (hcoldF t ht0.le hlt.le).trans (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
    · exact (hhotF t hgt.le).trans (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
  -- Gaussian window upper bound on `Icc (-(Z+1)) (Z+1)`
  have hwin_gauss : 2 * (MW + 1) * L ≤ Ps / 4 ∧ 3 * a * ((MW + 1) * L + 2) ≤ Ps ∧
      (MW + 1) * L ≤ Ps / 4 := by
    have h1 : (MW + 1) * L ≤ Z + L := by dsimp only [Z]; ring_nf; exact le_rfl
    have hL_le : L ≤ Z := by dsimp only [Z]; nlinarith only [hMW_ge1, hL1]
    have hnn : 0 ≤ (MW + 1) * L := by positivity
    have h2 : 3 * a * ((MW + 1) * L + 2) ≤ Ps := by
      have h3 : 3 * a * ((MW + 1) * L + 2) ≤ 3 * a * (2 * Z + 2) := by nlinarith only [h1, hL_le, ha]
      have h4 : 3 * a * (2 * Z + 2) ≤ 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) := by
        nlinarith only [hZ23, hM₀, ha]
      linarith only [h3, h4, hPbig]
    have h3 : 2 * (MW + 1) * L ≤ Ps / 4 := by nlinarith only [h2, h5e4, hnn]
    exact ⟨h3, h2, by linarith only [h3, hPs0, hnn]⟩
  have hexpP : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ≤ 2 * Real.sqrt Ps := fun η hη => by
    have hη_abs : |η| ≤ (MW + 1) * L := by
      rw [abs_le]; dsimp only [Z] at hη
      constructor <;> nlinarith only [hη.1, hη.2, hL1]
    have hg := gauss_window_le ha400 hPs0 hPstar hc0_abs2 hη_abs hwin_gauss.2.1
    have h4a : 4 ≤ Real.sqrt (Real.sqrt a) := by
      have h1 : 16 ≤ Real.sqrt a := by
        rw [Real.le_sqrt (by norm_num) ha.le]; linarith only [h5e4]
      rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg a)]; linarith only [h1]
    have hnum : Real.exp 1 * Real.sqrt 2 / Real.sqrt (Real.sqrt a) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have he1 := Real.exp_one_lt_d9
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith only [he1, hs2, h4a, Real.exp_pos 1]
    calc Real.exp (a * xof Ps innerC0 η ^ 2 / 4)
        ≤ Real.exp 1 * Real.sqrt (2 * Ps) / Real.sqrt (Real.sqrt a) := hg
      _ = (Real.exp 1 * Real.sqrt 2 / Real.sqrt (Real.sqrt a)) * Real.sqrt Ps := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 2 * Real.sqrt Ps := mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg Ps)
  have hBx_strip : ∀ x ∈ Icc x₁ x₂,
      x ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧ Real.exp (a * x ^ 2 / 2) ≤ 2 * Real.exp 2 * Ps := fun x hx => by
    let η := innerC0 + Ps * (x - 1)
    have hη_eq : xof Ps innerC0 η = x := by dsimp only [η]; unfold xof; field_simp; ring
    have hη_abs : |η| ≤ Z := by
      rw [abs_le]; constructor
      · have h1 : (-Z - innerC0) / Ps ≤ x - 1 := by
          dsimp only [x₁] at hx; unfold xof at hx; linarith only [hx.1]
        rw [div_le_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
      · have h1 : x - 1 ≤ (Z - innerC0) / Ps := by
          dsimp only [x₂] at hx; unfold xof at hx; linarith only [hx.2]
        rw [le_div_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
    have hη_Icc : η ∈ Icc (-(Z + 1)) (Z + 1) := by
      have := abs_le.mp hη_abs; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
    refine ⟨?_, ?_⟩
    · rw [← hη_eq]; unfold xof
      have h1 : |η - innerC0| ≤ Ps / 4 := by
        have htri := abs_sub η innerC0
        have hZ4 : Z + 3 ≤ Ps / 4 := by
          have : (MW + 1) * L ≤ Ps / 4 := hwin_gauss.2.2
          dsimp only [Z]; nlinarith only [this, hL26]
        linarith only [htri, hη_abs, hc0_abs, hZ4]
      have h2 := abs_le.mp h1
      constructor
      · have : -(1 / 4 : ℝ) ≤ (η - innerC0) / Ps := by rw [le_div_iff₀ hPs0]; linarith only [h2.1]
        linarith only [this]
      · have : (η - innerC0) / Ps ≤ 1 / 4 := by rw [div_le_iff₀ hPs0]; linarith only [h2.2]
        linarith only [this]
    · have hsq : Real.exp (a * x ^ 2 / 2) = Real.exp (a * x ^ 2 / 4) ^ 2 := by
        rw [pow_two (Real.exp (a * x ^ 2 / 4)), ← Real.exp_add]; congr 1; ring
      rw [hsq, ← hη_eq]
      have hg := hexpP η hη_Icc
      have he2 : 4 ≤ 2 * Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [h1, h2]
      calc Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ^ 2 ≤ (2 * Real.sqrt Ps) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hg 2
        _ = 4 * Ps := by rw [mul_pow, Real.sq_sqrt hPs0.le]; ring
        _ ≤ 2 * Real.exp 2 * Ps := mul_le_mul_of_nonneg_right he2 hPs0.le
  -- Strip inclusion `obsStrip P M₁ ⊆ Icc x₁ x₂`
  have hobs_sub : R10.obsStrip P M₁ ⊆ Icc x₁ x₂ := fun x hx => by
    have hx' := hstrip_sub_ref hx
    obtain ⟨_, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx'
    have hηZ : |η| ≤ Z := hη.trans (by dsimp only [Z, MW]; nlinarith only [hKN_cold, hL1])
    have h2 := abs_le.mp hηZ
    dsimp only [x₁, x₂]; unfold xof
    exact ⟨by linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith only [h2.1]) hPs0.le],
      by linarith only [div_le_div_of_nonneg_right (show η - innerC0 ≤ Z - innerC0 by linarith only [h2.2]) hPs0.le]⟩
  -- Ready to return the family witness!
  refine ⟨ha, Pr, R, hPE, hPμ, hPF, HR, h2BaP, fun z hzre hzlo hzhi => ?_⟩
  have hre_abs : |z.re| ≤ 2 * γ * a := hzre
  have hre_32 : |z.re| ≤ a / 32 := hre_abs.trans (by nlinarith only [hγρ, hρ1, ha])
  have hz8 : -(a / 8) ≤ z.re := by linarith only [(abs_le.mp hre_32).1, ha]
  have hz16 : -(a / 16) ≤ z.re := by linarith only [(abs_le.mp hre_32).1, ha]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hzlo)
  obtain ⟨hzΓ, hΓ_eq⟩ := freeResolvent_eq_of_isResolventOn ha HΓ hz8 hz0
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le Hfuel Pr.Vm hVm_Pr hz16 hz0
  -- Scaled variables `ζ = z / a` and `b = z / (2a)`
  let ζ : ℂ := z / (a : ℂ)
  let b : ℂ := z / (2 * (a : ℂ))
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have haζ : (a : ℂ) * ζ = z := by dsimp only [ζ]; field_simp [haC]
  have h2ab : 2 * (a : ℂ) * b = z := by dsimp only [b]; field_simp [haC]
  have hζre : ζ.re = z.re / a := by dsimp only [ζ]; rw [Complex.div_ofReal_re]
  have hζn : ‖ζ‖ = ‖z‖ / a := by
    dsimp only [ζ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hbre : b.re = z.re / (2 * a) := by
    dsimp only [b]
    rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  have hbn : ‖b‖ = ‖z‖ / (2 * a) := by
    dsimp only [b]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_ofNat]
  have hζ_re_lo : -(2 * γ) ≤ ζ.re := by
    rw [hζre, le_div_iff₀ ha]; linarith only [(abs_le.mp hre_abs).1]
  have hζ_re_hi : ζ.re ≤ 2 * γ := by
    rw [hζre, div_le_iff₀ ha]; linarith only [(abs_le.mp hre_abs).2]
  have hζ_lo : ρ / 8 ≤ ‖ζ‖ := by rw [hζn, le_div_iff₀ ha]; exact hzlo
  have hζ_hi : ‖ζ‖ ≤ B + 1 := by rw [hζn, div_le_iff₀ ha]; exact hzhi
  -- Schur invertibility and `z ∈ nonEig 𝓛`
  obtain ⟨hu_ζ, hW_ζ⟩ := hinv ζ hζ_re_lo hζ_re_hi hζ_lo hζ_hi
  rw [haζ] at hu_ζ hW_ζ
  have hzR : z ∈ nonEig 𝓛 := by
    intro w hw; by_contra hw0
    obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      (Pr.Sr hν0) Pr.ME (Pr.hβ hν0) (Pr.hγ hν0) (Pr.hρ hν0) z (Γ z) (Φ z) (HΓ.mem z hzΓ)
      (HΓ.right z hzΓ) (HΓ.left z hzΓ) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) hzΦ).mp ⟨w, hw0, hw⟩
    apply hg0
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu_ζ).1
    simp only [sub_apply, one_apply_eq_self, hSg, sub_self, map_zero]
  refine ⟨hzR, ?_⟩
  -- Membership of `b` in `compactKb ρ₁ B₀`, `lowAnnulus (ρ/8) (B+1)`, `lowAnnulusCl (ρ/8) (B+1)`
  have hb_re_abs : |b.re| ≤ 1 / 64 := by
    rw [hbre, abs_div, abs_of_pos (mul_pos two_pos ha), div_le_iff₀ (mul_pos two_pos ha)]
    linarith only [hre_32]
  have hb_lo : ρ₁ ≤ ‖b‖ := by rw [hbn, le_div_iff₀ (mul_pos two_pos ha)]; dsimp only [ρ₁]; linarith only [hzlo]
  have hb_hi : ‖b‖ ≤ B₀ := by rw [hbn, div_le_iff₀ (mul_pos two_pos ha)]; dsimp only [B₀]; linarith only [hzhi]
  have hb_Kb : b ∈ compactKb ρ₁ B₀ := ⟨hb_re_abs, hb_lo, hb_hi⟩
  have hb_ann : b ∈ lowAnnulus (ρ / 8) (B + 1) :=
    ⟨by linarith only [(abs_le.mp hb_re_abs).1], by dsimp only [ρ₁] at hb_lo; linarith only [hb_lo, hρ0],
      by dsimp only [B₀] at hb_hi; linarith only [hb_hi, hB]⟩
  have hb_cl : b ∈ lowAnnulusCl (ρ / 8) (B + 1) :=
    ⟨hb_ann.1.le, hb_ann.2.1.le, hb_ann.2.2.le⟩
  -- Extract localized HS, operator norm, kernels, Wronskian, `local_outer`, and free Kummer ratio
  obtain ⟨⟨hcol_hs, hcol_bd⟩, _, _, _, _, hnorms⟩ := hfl b hb_ann
  rw [h2ab, hSr_fl, ← hΦ_fl_eq z hzΦ] at hcol_hs
  rw [h2ab, hPs_fl, hSr_fl, ← hΦ_fl_eq z hzΦ] at hcol_bd
  rw [h2ab, ← hΦ_fl_eq z hzΦ] at hnorms
  have hΦn : ‖Φ z‖ ≤ Kn_fl / a := by
    have h1 : 0 ≤ ‖Γ_fl z‖ := norm_nonneg _
    have h2 : 0 ≤ ‖(Γ_fl z).comp (1 - (Pr_fl.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))‖ :=
      norm_nonneg _
    linarith only [hnorms, h1, h2]
  have hΦr_op : ‖(Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
      Kc_fl * a ^ Dc_fl / Real.sqrt Ps :=
    (BasisTrace.IsHS.norm_le (hermiteBasis ha) hcol_hs).trans hcol_bd
  -- Scalar `√E` energy bounds
  obtain ⟨hSEΦ, hΦSE, hSEΦSE⟩ :=
    compact_fuel_energy_at Pr ha1 hν1 hν2.le hμ1 HΦ hzΦ (by linarith only [hre_32, ha]) hKn_fl hΦn
  -- Global row & column representers of `Φ z` from `lowv4_kernels_family`
  obtain ⟨_, _, _, huniq_lk, _, _, hFrow_lk, hFcol_lk, _⟩ := hlk z hz16 hzlo hzhi
  have hΦ_eq_lk : Φ z = z⁻¹ • commonProj (nullH ha hν1 hν2.le hcn_lk) (hcn_lk.toH ha) + H_lk.regRes z hz16 := by
    ext1 g
    exact huniq_lk g ⟨Φ z g, HΦ.mem z hzΦ g⟩ (by
      have hr : z • Φ z g - commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨Φ z g, HΦ.mem z hzΦ g⟩ = g :=
        HΦ.right z hzΦ g
      refine Eq.trans ?_ hr
      congr 1; unfold commonOp; congr 1
      exact mulOp_eq_of_fun_eq _ _ _ _ _ _ hVm_Pr.symm (Φ z g))
  have hrow_Φ : ∀ x, 0 ≤ x → ∃ k : Lp ℂ 2 (ouMeasure a), ‖k‖ ≤ C_lk * a ^ (-(3 / 4 : ℝ)) ∧
      ∀ g, conjRep ha (Φ z g) x = inner ℂ k g := fun x hx => by
    rw [hΦ_eq_lk]; exact hFrow_lk x hx
  have hcol_Φ : ∀ y, 0 ≤ y → ∃ j : Lp ℂ 2 (ouMeasure a), j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ j g) ∧
      ‖conjRep ha j y‖ ≤ C_lk := fun y hy => by
    rw [hΦ_eq_lk]
    obtain ⟨j, hjf, hjg, _, hjpt⟩ := hFcol_lk y hy
    refine ⟨j, hjf, hjg, (hjpt y hy).trans ?_⟩
    exact mul_le_of_le_one_right hClk0 (Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num))
  -- `local_outer` and free Kummer ratio at `xc`
  obtain ⟨hV_out, _⟩ := hout a ha_out' b hb_cl Pr.μ ⟨hμ0, hPμ0.2⟩
  obtain ⟨hser0, _, hev0, _⟩ := hV_out xc hxc_lo
  have hzb_eq : 2 * (a : ℂ) * b - (a : ℂ) - (Pr.μ : ℂ) = z - (Pr.μ : ℂ) - (a : ℂ) := by rw [h2ab]; ring
  have hzb_eq' : 2 * (a : ℂ) * b - (Pr.μ : ℂ) - (a : ℂ) = z - (Pr.μ : ℂ) - (a : ℂ) := by rw [h2ab]
  rw [hzb_eq] at hser0 hev0
  have hHnz : freeH ν a (z - (Pr.μ : ℂ) - (a : ℂ)) xc ≠ 0 := by
    unfold freeH; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser0
  have hHrat : ∀ t ∈ Icc 0 xc, ‖freeH ν a (z - (Pr.μ : ℂ) - (a : ℂ)) t‖ ≤
      CK * a ^ DK * Real.exp (-(a * (xc ^ 2 - t ^ 2) / (2 * ν))) *
        ‖freeH ν a (z - (Pr.μ : ℂ) - (a : ℂ)) xc‖ := fun t ht => by
    have h1 := hKratio a ha_fr' Pr.μ ⟨hμ0, hμ1⟩ b hb_ann xc ⟨hxc_lo, hxc1⟩ t ht
    rwa [hzb_eq'] at h1
  have hW_nz : KummerFrame.wronskian a b 1 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hm2 a ha_m2' b hb_Kb 1).2.1)
  have hL_bd : ‖z - (Pr.μ : ℂ)‖ ≤ (B + 1) * a + 1 := by
    calc ‖z - (Pr.μ : ℂ)‖ ≤ ‖z‖ + ‖(Pr.μ : ℂ)‖ := norm_sub_le _ _
      _ ≤ (B + 1) * a + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]; linarith only [hzhi, hμ1]
  have hzhi_sq : ‖z‖ ≤ (B + 1) * a ^ 2 := by
    have h1 : ‖z‖ ≤ (B + 1) * a := hzhi
    exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith only [ha1]) (by linarith only [hB]))
  -- Weighted `√r` HS energy bound via `burncompact_renergy_at`
  obtain ⟨hrE_hs, hrE_bd⟩ := burncompact_renergy_at Pr ha ha400 hν1 hν2.le hν0 hμ0 hμ1 hPEc HΦ hzΦ
    (Kz := B + 1) (Lb := B + 1) (by linarith only [hB]) (by linarith only [hz8, ha]) hzhi_sq
    hPs0 hZ23 hZP3 haZ hE_hot (Real.rpow_nonneg hPs0.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))]))
    hcoldE (by linarith only [hM₀]) hser0 hev0 hL_bd hε_rob hPbig hClk0 hcol_Φ
    (by positivity) ⟨hcol_hs, hcol_bd⟩ hRtot0 zero_le_one hRi hRtot hRtail
  have hEΦr_op : ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
      ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ CrE * a ^ De := by
    refine (BasisTrace.IsHS.norm_le (hermiteBasis ha) hrE_hs).trans (hrE_bd.trans ?_)
    have hZ1_le : Z + 1 ≤ (MW + 1) * a := by
      -- wait: `Z = MW * L`, we have `L ≤ Ps`? No, `Z + 1 = MW * L + 1`! Wait: `L = log Ps`, NOT `O(a)`?
      -- CHECK! `L = log Ps` IS `O(a)` because `Pstar a = O(√a e^{a/2})` and `Ps ≤ 2 Pstar a`!
      -- Specifically `L = log Ps ≤ a`! Let's prove `L ≤ a` in 3 lines!
      have hL_le_a : L ≤ a := by
        obtain ⟨-, hPup⟩ := Pstar_bounds ha1
        have h1 : Ps ≤ Real.exp a := by
          have hsa : Real.sqrt a ≤ Real.exp (a / 4) := by
            have h2 := Real.add_one_le_exp (a / 4)
            have h3 : Real.sqrt a ≤ a / 4 + 1 := by
              rw [Real.sqrt_le_left (by positivity)]; nlinarith only [h5e4]
            linarith only [h2, h3]
          have h2 : 8 * Real.exp (a / 4) * Real.exp (a / 2) ≤ Real.exp a := by
            have he4 : 8 ≤ Real.exp (a / 4) := by have := Real.add_one_le_exp (a / 4); linarith only [this, h5e4]
            calc 8 * Real.exp (a / 4) * Real.exp (a / 2)
                ≤ Real.exp (a / 4) * Real.exp (a / 4) * Real.exp (a / 2) := by gcongr
              _ = Real.exp a := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          nlinarith only [hPs2P_ref, hPup, hsa, h2, Real.exp_pos (a / 2)]
        have := Real.log_le_log hPs0 h1
        rwa [Real.log_exp] at this
      dsimp only [Z]; nlinarith only [hL_le_a, ha1, hMW_ge1]
    have hEtot_le : 2016 * Real.exp 1 * (Z + 1) * Rtot + C_lk * 1 +
        (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ((Kc_fl * a ^ Dc_fl) ^ 2 / Ps) ≤
        (2016 * Real.exp 1 * (MW + 1) * Rtot + C_lk + 4 * Kc_fl ^ 2 + 1) * (a ^ De) ^ 2 := by
      have haDe2 : (a ^ De) ^ 2 = a ^ (2 * De) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
      have ha1_De : 1 ≤ (a ^ De) ^ 2 := one_le_pow₀ (Real.one_le_rpow ha1 hDe0)
      have ha_De : a ≤ (a ^ De) ^ 2 := by
        calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
          _ ≤ a ^ (2 * De) := Real.rpow_le_rpow_of_exponent_le ha1 (by
              show (1 : ℝ) ≤ 2 * max (2 * Dc_fl) 1
              linarith only [le_max_right (2 * Dc_fl) (1 : ℝ)])
          _ = (a ^ De) ^ 2 := haDe2.symm
      have hterm1 : 2016 * Real.exp 1 * (Z + 1) * Rtot ≤ 2016 * Real.exp 1 * (MW + 1) * Rtot * (a ^ De) ^ 2 := by
        calc 2016 * Real.exp 1 * (Z + 1) * Rtot
            ≤ 2016 * Real.exp 1 * ((MW + 1) * a) * Rtot := by gcongr
          _ = 2016 * Real.exp 1 * (MW + 1) * Rtot * a := by ring
          _ ≤ 2016 * Real.exp 1 * (MW + 1) * Rtot * (a ^ De) ^ 2 := by gcongr
      have hterm2 : C_lk * 1 ≤ C_lk * (a ^ De) ^ 2 := by rw [mul_one]; exact le_mul_of_one_le_right hClk0 ha1_De
      have hterm3 : (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ((Kc_fl * a ^ Dc_fl) ^ 2 / Ps) ≤
          4 * Kc_fl ^ 2 * (a ^ De) ^ 2 := by
        have hcz : |z.re| + (1 - ν) * a / 2 + Pr.μ ≤ 4 * a := by nlinarith only [hre_32, hν1, hμ1, ha1]
        have haP : a / Ps ≤ 1 := by rw [div_le_one hPs0]; nlinarith only [h4BaP, hB, ha]
        have ha_dc : (a ^ Dc_fl) ^ 2 ≤ (a ^ De) ^ 2 := by
          rw [haDe2, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
          exact Real.rpow_le_rpow_of_exponent_le ha1 (by
            show Dc_fl * ((2 : ℕ) : ℝ) ≤ 2 * max (2 * Dc_fl) 1
            push_cast; linarith only [le_max_left (2 * Dc_fl) (1 : ℝ), hDc_fl])
        calc _ ≤ (4 * a) * ((Kc_fl * a ^ Dc_fl) ^ 2 / Ps) :=
              mul_le_mul_of_nonneg_right hcz (by positivity)
          _ = 4 * Kc_fl ^ 2 * (a / Ps) * (a ^ Dc_fl) ^ 2 := by rw [mul_pow]; ring
          _ ≤ 4 * Kc_fl ^ 2 * 1 * (a ^ De) ^ 2 := by gcongr
          _ = 4 * Kc_fl ^ 2 * (a ^ De) ^ 2 := by ring
      have hnn : 0 ≤ (a ^ De) ^ 2 := sq_nonneg _
      linarith only [hterm1, hterm2, hterm3, hnn]
    calc _ ≤ Real.sqrt ((2016 * Real.exp 1 * (MW + 1) * Rtot + C_lk + 4 * Kc_fl ^ 2 + 1) * (a ^ De) ^ 2) :=
          Real.sqrt_le_sqrt hEtot_le
      _ = CrE * a ^ De := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg ha.le _)]
  -- Also record `L ≤ a` once for local bounds
  have hL_le_a : L ≤ a := by
    obtain ⟨-, hPup⟩ := Pstar_bounds ha1
    have h1 : Ps ≤ Real.exp a := by
      have hsa : Real.sqrt a ≤ Real.exp (a / 4) := by
        have h2 := Real.add_one_le_exp (a / 4)
        have h3 : Real.sqrt a ≤ a / 4 + 1 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith only [h5e4]
        linarith only [h2, h3]
      have h2 : 8 * Real.exp (a / 4) * Real.exp (a / 2) ≤ Real.exp a := by
        have he4 : 8 ≤ Real.exp (a / 4) := by have := Real.add_one_le_exp (a / 4); linarith only [this, h5e4]
        calc 8 * Real.exp (a / 4) * Real.exp (a / 2)
            ≤ Real.exp (a / 4) * Real.exp (a / 4) * Real.exp (a / 2) := by gcongr
          _ = Real.exp a := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      nlinarith only [hPs2P_ref, hPup, hsa, h2, Real.exp_pos (a / 2)]
    have := Real.log_le_log hPs0 h1; rwa [Real.log_exp] at this
  have hZ1_le_a : Z + 1 ≤ (MW + 1) * a := by dsimp only [Z]; nlinarith only [hL_le_a, ha1, hMW_ge1]
  have hΛr_le_a : Λr ≤ 4 * (MW + 1) * a := by
    dsimp only [Λr]; rw [div_le_iff₀ hν0]
    have hmw0 : 0 ≤ (MW + 1) * a := by positivity
    calc 2 * (1 + Z) ≤ 2 * ((MW + 1) * a) := by linarith only [hZ1_le_a]
      _ ≤ 4 * ((MW + 1) * a) * ν := by nlinarith only [hν1, hmw0]
      _ = 4 * (MW + 1) * a * ν := by ring
  have hP14_le : Real.sqrt Ps * (C_lk * a ^ (-(3 / 4 : ℝ))) * Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ C_lk := by
    have h1 : Real.sqrt Ps * Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ 1 := by
      rw [← Real.sqrt_mul hPs0.le, Real.sqrt_le_one]
      calc Ps * Ps ^ (-(28 : ℝ)) = Ps ^ ((1 : ℝ) + (-(28 : ℝ))) := by
            rw [Real.rpow_add hPs0, Real.rpow_one]
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    have h2 : a ^ (-(3 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    calc Real.sqrt Ps * (C_lk * a ^ (-(3 / 4 : ℝ))) * Real.sqrt (Ps ^ (-(28 : ℝ)))
        = C_lk * a ^ (-(3 / 4 : ℝ)) * (Real.sqrt Ps * Real.sqrt (Ps ^ (-(28 : ℝ)))) := by ring
      _ ≤ C_lk * 1 * 1 := by gcongr
      _ = C_lk := by ring
  -- Local scalar bounds on `Icc xc x₂` (which contains BOTH `Icc xc xh` AND `Icc x₁ x₂`!)
  have hloc_E : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ t ∈ Icc xc x₂,
      ‖ouRep ha (Φ z (Pr.SE.op h)) t‖ ≤ CL * a * ‖h‖ := fun h t ht => by
    let η := innerC0 + Ps * (t - 1)
    have hη_eq : xof Ps innerC0 η = t := by dsimp only [η]; unfold xof; field_simp; ring
    have hη_Icc : η ∈ Icc (-(Z + 1)) (Z + 1) := by
      constructor
      · have h1 : (-(Z + 1) - innerC0) / Ps ≤ t - 1 := by
          have ht1 := ht.1; dsimp only [xc] at ht1; unfold xof at ht1; linarith only [ht1]
        rw [div_le_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
      · have h1 : t - 1 ≤ (Z - innerC0) / Ps := by
          have ht2 := ht.2; dsimp only [x₂] at ht2; unfold xof at ht2; linarith only [ht2]
        rw [le_div_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
    have hb := burncompact_local_at Pr Pr.SE ha ha400 hν1 hν2.le hμ0 hμ1 hPEc HΦ hzΦ
      (Kz := B + 1) (Lb := B + 1) (by linarith only [hB]) (by linarith only [hz8, ha]) hzhi_sq
      hPs0 hZ23 hZP3 haZ hE_hot (Real.rpow_nonneg hPs0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))]))
      hcoldE zero_le_one (Real.rpow_nonneg hPs0.le _)
      (S_in := SE_in) (S_out := SE_out) (mult_split_op Pr.SE _)
      (fun u hu => by
        dsimp only [SE_in, multRetained]
        exact ite_eq_left_iff.mpr fun h => (h ⟨hu.1, hu.2⟩).elim)
      (fun u _ => by
        dsimp only [SE_in, multRetained]
        split_ifs
        · rw [zero_pow two_ne_zero, one_mul]; exact Pr.hE0 u
        · rw [one_mul]; show Real.sqrt (Pr.E u) ^ 2 ≤ Pr.E u; rw [Real.sq_sqrt (Pr.hE0 u)])
      (fun u => SE_out.bound u)
      (by positivity) hrow_Φ (by linarith only [hM₀]) hser0 hev0 hL_bd hε_rob hPbig hexpP h hη_Icc
    rw [hη_eq] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
    have hsqZ : Real.sqrt (3024 * (Z + 1)) ≤ Real.sqrt (3024 * (MW + 1)) * a := by
      calc Real.sqrt (3024 * (Z + 1)) ≤ Real.sqrt (3024 * ((MW + 1) * a)) := Real.sqrt_le_sqrt (by gcongr)
        _ = Real.sqrt (3024 * (MW + 1)) * Real.sqrt a := by
            rw [show 3024 * ((MW + 1) * a) = (3024 * (MW + 1)) * a by ring, Real.sqrt_mul (by positivity)]
        _ ≤ Real.sqrt (3024 * (MW + 1)) * a :=
            mul_le_mul_of_nonneg_left ((Real.sqrt_le_left ha.le).mpr (by nlinarith only [ha1])) (Real.sqrt_nonneg _)
    have h2nd : 2 * Real.sqrt Ps * (C_lk * a ^ (-(3 / 4 : ℝ))) * Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ 2 * C_lk * a := by
      calc _ = 2 * (Real.sqrt Ps * (C_lk * a ^ (-(3 / 4 : ℝ))) * Real.sqrt (Ps ^ (-(28 : ℝ)))) := by ring
        _ ≤ 2 * C_lk := by linarith only [hP14_le]
        _ ≤ 2 * C_lk * a := le_mul_of_one_le_right (by positivity) ha1
    have ht1 : 4 * Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (1 / ν) ≤
        4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (1 / ν) * a := by
      calc _ ≤ 4 * Real.exp 1 * (Real.sqrt (3024 * (MW + 1)) * a) * Real.sqrt (1 / ν) := by gcongr
        _ = _ := by ring
    have hCL_split : 4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (1 / ν) * a + 2 * C_lk * a ≤ CL * a := by
      dsimp only [CL]
      have : 0 ≤ (4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (4 * (MW + 1) / ν) + 1) * a := by positivity
      linarith only [this]
    linarith only [ht1, h2nd, hCL_split]
  have hloc_r : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ t ∈ Icc xc x₂,
      ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) t‖ ≤ CL * a * ‖h‖ := fun h t ht => by
    let η := innerC0 + Ps * (t - 1)
    have hη_eq : xof Ps innerC0 η = t := by dsimp only [η]; unfold xof; field_simp; ring
    have hη_Icc : η ∈ Icc (-(Z + 1)) (Z + 1) := by
      constructor
      · have h1 : (-(Z + 1) - innerC0) / Ps ≤ t - 1 := by
          have ht1 := ht.1; dsimp only [xc] at ht1; unfold xof at ht1; linarith only [ht1]
        rw [div_le_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
      · have h1 : t - 1 ≤ (Z - innerC0) / Ps := by
          have ht2 := ht.2; dsimp only [x₂] at ht2; unfold xof at ht2; linarith only [ht2]
        rw [le_div_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
    have hSout_bd : ∀ u, |Sr_out.f u| ≤ Real.sqrt (Ps ^ (-(28 : ℝ))) := fun u => by
      dsimp only [Sr_out]
      by_cases hu : u ∈ (Ico x₁ x₂)ᶜ
      · rw [Set.indicator_of_mem hu]
        show |Real.sqrt (ν⁻¹ * Pr.F u)| ≤ Real.sqrt (Ps ^ (-(28 : ℝ)))
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        apply Real.sqrt_le_sqrt
        rcases lt_or_ge u 0 with hu_neg | hu0
        · rw [hPF u]; unfold profE; rw [max_eq_right hu_neg.le]
          have h0 := hcoldF 0 le_rfl (by linarith only [hxc_lo, hxc_lt])
          rw [hPF 0] at h0; unfold profE at h0; simpa only [max_self] using h0
        · by_cases hu1 : u < x₁
          · exact hcoldF u hu0 hu1.le
          · have hu2 : x₂ ≤ u := by
              by_contra hlt; push Not at hlt; exact hu ⟨not_lt.mp hu1, hlt⟩
            exact hhotF u hu2
      · rw [Set.indicator_of_notMem hu, abs_zero]; exact Real.sqrt_nonneg _
    have hb := burncompact_local_at Pr (Pr.Sr hν0) ha ha400 hν1 hν2.le hμ0 hμ1 hPEc HΦ hzΦ
      (Kz := B + 1) (Lb := B + 1) (by linarith only [hB]) (by linarith only [hz8, ha]) hzhi_sq
      hPs0 hZ23 hZP3 haZ hE_hot (Real.rpow_nonneg hPs0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))]))
      hcoldE hΛr0 (Real.rpow_nonneg hPs0.le _)
      (S_in := Sr_in) (S_out := Sr_out) hSr_split
      (fun u hu => by
        dsimp only [Sr_in]; exact Set.indicator_of_notMem (fun h => by linarith only [h.1, hu.2]) _)
      (fun u _ => by
        dsimp only [Sr_in]
        by_cases hu : u ∈ Ico x₁ x₂
        · rw [Set.indicator_of_mem hu]
          show Real.sqrt (ν⁻¹ * Pr.F u) ^ 2 ≤ Λr * Pr.E u
          rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 u))]
          exact hFJ u hu.1 hu.2
        · rw [Set.indicator_of_notMem hu, zero_pow two_ne_zero]; exact mul_nonneg hΛr0 (Pr.hE0 u))
      hSout_bd (by positivity) hrow_Φ (by linarith only [hM₀]) hser0 hev0 hL_bd hε_rob hPbig hexpP h hη_Icc
    rw [hη_eq] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
    have hsqZ : Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λr / ν) ≤
        Real.sqrt (3024 * (MW + 1)) * Real.sqrt (4 * (MW + 1) / ν) * a := by
      have h1 : Real.sqrt (3024 * (Z + 1)) ≤ Real.sqrt (3024 * (MW + 1)) * Real.sqrt a := by
        calc _ ≤ Real.sqrt (3024 * ((MW + 1) * a)) := Real.sqrt_le_sqrt (by gcongr)
          _ = Real.sqrt (3024 * (MW + 1)) * Real.sqrt a := by
              rw [show 3024 * ((MW + 1) * a) = (3024 * (MW + 1)) * a by ring, Real.sqrt_mul (by positivity)]
      have h2 : Real.sqrt (Λr / ν) ≤ Real.sqrt (4 * (MW + 1) / ν) * Real.sqrt a := by
        calc _ ≤ Real.sqrt (4 * (MW + 1) * a / ν) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hΛr_le_a hν0.le)
          _ = Real.sqrt (4 * (MW + 1) / ν) * Real.sqrt a := by
              rw [show 4 * (MW + 1) * a / ν = (4 * (MW + 1) / ν) * a by ring, Real.sqrt_mul (by positivity)]
      calc Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λr / ν)
          ≤ (Real.sqrt (3024 * (MW + 1)) * Real.sqrt a) * (Real.sqrt (4 * (MW + 1) / ν) * Real.sqrt a) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = Real.sqrt (3024 * (MW + 1)) * Real.sqrt (4 * (MW + 1) / ν) * (Real.sqrt a * Real.sqrt a) := by ring
        _ = Real.sqrt (3024 * (MW + 1)) * Real.sqrt (4 * (MW + 1) / ν) * a := by rw [Real.mul_self_sqrt ha.le]
    have h2nd : 2 * Real.sqrt Ps * (C_lk * a ^ (-(3 / 4 : ℝ))) * Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ 2 * C_lk * a := by
      calc _ = 2 * (Real.sqrt Ps * (C_lk * a ^ (-(3 / 4 : ℝ))) * Real.sqrt (Ps ^ (-(28 : ℝ)))) := by ring
        _ ≤ 2 * C_lk := by linarith only [hP14_le]
        _ ≤ 2 * C_lk * a := le_mul_of_one_le_right (by positivity) ha1
    have ht1 : 4 * Real.exp 1 * Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λr / ν) ≤
        4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (4 * (MW + 1) / ν) * a := by
      calc _ = 4 * Real.exp 1 * (Real.sqrt (3024 * (Z + 1)) * Real.sqrt (Λr / ν)) := by ring
        _ ≤ 4 * Real.exp 1 * (Real.sqrt (3024 * (MW + 1)) * Real.sqrt (4 * (MW + 1) / ν) * a) := by gcongr
        _ = _ := by ring
    have hCL_split : 4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (4 * (MW + 1) / ν) * a +
        2 * C_lk * a ≤ CL * a := by
      dsimp only [CL]
      have : 0 ≤ (4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (1 / ν) + 1) * a := by positivity
      linarith only [this]
    linarith only [ht1, h2nd, hCL_split]
  -- Standalone arithmetic collapse
  obtain ⟨hpref_fr, hsamp_arith, hamb_arith, hy0_arith, hpin_arith⟩ :=
    burncompact_elim_poly_arith (a := a) (Ps := Ps) (P := P) (δ := δ) (CPhi := Kn_fl)
      (Cker := C_m3) (CK := CK) (DK := DK) (CE := CE) (CrCol := Kc_fl) (CrE := CrE) (CL := CL)
      (CW := Kc) (Cpin_c := C_pin_c) (N_k := N_k) (D_c := Dc_fl) (D_e := De)
      ha1 hPs1 hP0 hδ_pos hKn_fl hCm3.le hCK0.le hDK0 hCE0 hKc_fl hCrE0 hCL0 hKc.le hCpinc0
      hDc_fl hDe0 (le_trans hCE0 (le_max_left _ _))
  -- Local frame bounds on `Icc x₁ x₂` via `burncompact_frame_local_at`
  have h2B0_eq : 2 * B₀ * a = (B + 1) * a := by dsimp only [B₀]; ring
  have hSEΦ_1 : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)‖ ≤ CE :=
    hSEΦ.trans (div_le_self hCE0 (Real.one_le_sqrt.mpr ha1))
  have hframe_E : ∀ h : Lp ℂ 2 (ouMeasure a),
      frameB ha hz8 hz0 ν Pr.μ (Φ z (Pr.SE.op h)) ∈ formDomain ha ∧
      ∀ x ∈ Icc x₁ x₂, ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z (Pr.SE.op h))) x‖ ≤
        C_fr * a ^ (D_fr - 1) * ‖h‖ := fun h => by
    refine ⟨(ThermoBlowup.frameB_form_bound ha hz8 hz0 hν1 hν2.le hμ0 (by linarith only [hμ1, ha1])
      (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩)).1, fun x hx => ?_⟩
    obtain ⟨hx_Icc, hBx⟩ := hBx_strip x hx
    have hK := fun t ht => hm3 a ha_m3' z hb_Kb ν hνI Pr.μ ⟨hμ0, hμ1⟩ x hx_Icc t ht
    have hat := burncompact_frame_local_at Pr Pr.SE (B₀ := B₀) (δ := δ) (N_k := N_k)
      (by dsimp only [B₀]; positivity) (by dsimp only [B₀]; exact haRec) hδ_pos
      hν1 hν2.le rfl hμ0 hμ1 hPEc hz8 hz0 hzlo (by rw [h2B0_eq]; exact hzhi) hre_32 hW_nz hCm3
      (fun t ht0 ht1 => (hK t ht0).1 ht1) (fun t ht1 htx => (hK t (by linarith only [ht1])).2.1 ht1 htx)
      (fun t hxt => (hK t (by linarith only [hx_Icc.1, hxt])).2.2 hxt)
      HΦ hzΦ hPs0 hx_Icc hxc_lo hxc_lt hx₁_le_xh hxh_Icc hxc1 hBx hE_lo
      (Real.rpow_nonneg hPs0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))]))
      hcoldE
      (fun t ht => by
        show Real.sqrt (Pr.E t) ^ 2 ≤ Ps ^ (-(28 : ℝ))
        rw [Real.sq_sqrt (Pr.hE0 t)]
        exact (hcoldE t ht).trans (Real.rpow_le_rpow_of_exponent_le hPs1
          (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))])))
      hKn_fl hΦn hCE0 hSEΦ_1
      (fun h' => ((Pr.SE.op.comp ((Φ z).comp Pr.SE.op)).le_opNorm h').trans
        (mul_le_mul_of_nonneg_right hSEΦSE (norm_nonneg h')))
      (by positivity)
      (fun h' => ⟨fun t ht => hloc_E h' t ⟨ht.1, ht.2.trans (by
        dsimp only [xh, x₂]; unfold xof
        linarith only [div_le_div_of_nonneg_right (show 0 - innerC0 ≤ Z - innerC0 by linarith only [hZ23]) hPs0.le])⟩,
        hloc_E h' x ⟨hxc_lt.le.trans hx.1, hx.2⟩⟩)
      (by linarith only [hM₀]) hser0 hev0 hCK0 hDK0 hHnz hHrat
      (by rw [h2B0_eq]; simpa only [add_assoc] using hε_rob)
      (by rw [h2B0_eq]; simpa only [add_assoc] using hε_diff) hε28_exp h
    exact hat.trans (mul_le_mul_of_nonneg_right
      (hpref_fr CE (Ps ^ (-(28 : ℝ))) hCE0
        ((le_add_of_nonneg_right hCrE0).trans (le_mul_of_one_le_right (by linarith only [hCE0, hCrE0]) (Real.one_le_rpow ha1 hDe0)))
        (Real.rpow_nonneg hPs0.le _) (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)))
      (norm_nonneg h))
  have hframe_r : ∀ h : Lp ℂ 2 (ouMeasure a),
      frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.Sr hν0).op h)) ∈ formDomain ha ∧
      ∀ x ∈ Icc x₁ x₂, ‖ouRep ha (frameB ha hz8 hz0 ν Pr.μ (Φ z ((Pr.Sr hν0).op h))) x‖ ≤
        C_fr * a ^ (D_fr - 1) * ‖h‖ := fun h => by
    refine ⟨(ThermoBlowup.frameB_form_bound ha hz8 hz0 hν1 hν2.le hμ0 (by linarith only [hμ1, ha1])
      (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩)).1, fun x hx => ?_⟩
    obtain ⟨hx_Icc, hBx⟩ := hBx_strip x hx
    have hK := fun t ht => hm3 a ha_m3' z hb_Kb ν hνI Pr.μ ⟨hμ0, hμ1⟩ x hx_Icc t ht
    have hat := burncompact_frame_local_at Pr (Pr.Sr hν0) (B₀ := B₀) (δ := δ) (N_k := N_k)
      (by dsimp only [B₀]; positivity) (by dsimp only [B₀]; exact haRec) hδ_pos
      hν1 hν2.le rfl hμ0 hμ1 hPEc hz8 hz0 hzlo (by rw [h2B0_eq]; exact hzhi) hre_32 hW_nz hCm3
      (fun t ht0 ht1 => (hK t ht0).1 ht1) (fun t ht1 htx => (hK t (by linarith only [ht1])).2.1 ht1 htx)
      (fun t hxt => (hK t (by linarith only [hx_Icc.1, hxt])).2.2 hxt)
      HΦ hzΦ hPs0 hx_Icc hxc_lo hxc_lt hx₁_le_xh hxh_Icc hxc1 hBx hE_lo
      (Real.rpow_nonneg hPs0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * (B + 4))]))
      hcoldE
      (fun t ht => by
        show Real.sqrt (ν⁻¹ * Pr.F t) ^ 2 ≤ Ps ^ (-(28 : ℝ))
        rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t))]
        exact hcoldF t ht.1 ht.2)
      hKn_fl hΦn hCE0 hSEΦ_1
      (fun h' => (((Pr.SE.op.comp (Φ z)).comp (Pr.Sr hν0).op).le_opNorm h').trans
        (mul_le_mul_of_nonneg_right hEΦr_op (norm_nonneg h')))
      (by positivity)
      (fun h' => ⟨fun t ht => hloc_r h' t ⟨ht.1, ht.2.trans (by
        dsimp only [xh, x₂]; unfold xof
        linarith only [div_le_div_of_nonneg_right (show 0 - innerC0 ≤ Z - innerC0 by linarith only [hZ23]) hPs0.le])⟩,
        hloc_r h' x ⟨hxc_lt.le.trans hx.1, hx.2⟩⟩)
      (by linarith only [hM₀]) hser0 hev0 hCK0 hDK0 hHnz hHrat
      (by rw [h2B0_eq]; simpa only [add_assoc] using hε_rob)
      (by rw [h2B0_eq]; simpa only [add_assoc] using hε_diff) hε28_exp h
    exact hat.trans (mul_le_mul_of_nonneg_right
      (hpref_fr (CrE * a ^ De) (Ps ^ (-(28 : ℝ))) (by positivity)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCE0) (Real.rpow_nonneg ha.le _))
        (Real.rpow_nonneg hPs0.le _) (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)))
      (norm_nonneg h))
  -- Reaction sampling `‖√r B_z Φ_z √E‖ ≤ C_samp * a ^ D_fr`
  have hsamp : ‖(((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
      ((frameB ha hz8 hz0 ν Pr.μ).comp ((Φ z).comp Pr.SE.op)))‖ ≤ C_samp * a ^ D_fr := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply]
    let V := frameB ha hz8 hz0 ν Pr.μ (Φ z (Pr.SE.op h))
    have hV_norm : ‖V‖ ≤ ((9 + 6 / δ) * CE) * ‖h‖ := by
      have h1 : ‖V‖ ≤ (9 + 6 / δ) * ‖Φ z (Pr.SE.op h)‖ :=
        ((frameB ha hz8 hz0 ν Pr.μ).le_opNorm (Φ z (Pr.SE.op h))).trans
          (mul_le_mul_of_nonneg_right (ThermoBlowup.norm_frameB_le ha hδ_pos hz8 hzlo hz0 hν1 hν2.le hμ0 (by linarith only [hμ1, ha1]))
            (norm_nonneg _))
      have h2 : ‖Φ z (Pr.SE.op h)‖ ≤ CE * ‖h‖ :=
        (((Φ z).comp Pr.SE.op).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right (hΦSE.trans (div_le_self hCE0 (Real.one_le_sqrt.mpr ha1))) (norm_nonneg h))
      exact h1.trans (by
        calc (9 + 6 / δ) * ‖Φ z (Pr.SE.op h)‖ ≤ (9 + 6 / δ) * (CE * ‖h‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (9 + 6 / δ) * CE * ‖h‖ := by ring)
    have hsat := burnlow_sample_at Pr ha hν0 (hframe_E h).1 (norm_nonneg h)
      (hframe_E h).2 hV_norm hr_out hmass_int hmass_eq
    have hmass_le : 2 * a * hermC a 0 ^ 2 ≤ 4 * a ^ 2 := by
      have h1 := two_mul_a_hermC_zero_sq_le ha
      have h2 : Real.sqrt a ≤ a ^ 2 := by
        have hs : Real.sqrt a ≤ a := (Real.sqrt_le_left ha.le).mpr (by nlinarith only [ha1])
        nlinarith only [hs, ha1]
      linarith only [h1, h2]
    refine hsat.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
    exact (Real.sqrt_le_sqrt (by gcongr)).trans hsamp_arith
  -- Frame factorization `Γ z (g - ME (Φ z g)) = frameB (Φ z g)`
  have hbr : ∀ g : Lp ℂ 2 (ouMeasure a),
      Γ z (g - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g)) =
        frameB ha hz8 hz0 ν Pr.μ (Φ z g) := fun g => by
    rw [hΓ_eq]
    exact bracket_frame Pr ha hν1 hν2.le hz8 hz0 (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) g
  -- Invoke `burncompact_elim_at` and collapse all four norms!
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := burncompact_elim_at Pr (ha := ha) ha1 hν1 hν2.le hν0 hδ_pos hP0
    hz8 hz0 hzlo hμ0 hμ1 HΓ HΦ HR hzΓ hzΦ hzR hu_ζ hbr
    (by positivity) hW_ζ (by positivity) hsamp hCE0 hΦSE hSEΦSE
    (by positivity) hΦr_op (by positivity) hEΦr_op
    (by positivity) (fun h' x hx => hloc_E h' x ⟨hxc_lt.le.trans (hobs_sub hx).1, (hobs_sub hx).2⟩)
    (by positivity) (fun h' x hx => hloc_r h' x ⟨hxc_lt.le.trans (hobs_sub hx).1, (hobs_sub hx).2⟩)
    (by positivity) (fun h' => ⟨(hframe_E h').1, fun x hx => (hframe_E h').2 x (hobs_sub hx)⟩)
    (by positivity) (fun h' => ⟨(hframe_r h').1, fun x hx => (hframe_r h').2 x (hobs_sub hx)⟩) h
  have hCtot_le : C_tot ≤ C_an := by rw [hCan_def]; exact le_max_left _ _
  have hCpin_le : C_pin_c * C_tot ≤ C_an := by rw [hCan_def]; exact le_max_right _ _
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (hamb_arith.trans (by rw [hDan_def]; gcongr)) (norm_nonneg h)),
    h2, ?_, ?_⟩
  · unfold R10.y0Norm
    have hsum : R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr h)) +
        a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr h)).1‖ ≤
        (max (CL * a + CL * a * (2 * (Kc * a ^ 2) * (C_samp * a ^ D_fr)))
          (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (Kc * a ^ 2) * (C_samp * a ^ D_fr))) +
        a ^ (-(1 / 4 : ℝ)) * (CE + CrE * a ^ De * (2 * (Kc * a ^ 2) * (C_samp * a ^ D_fr)))) * ‖h‖ := by
      linarith only [h3, h4]
    exact hsum.trans (mul_le_mul_of_nonneg_right (hy0_arith.trans (by rw [hDan_def]; gcongr)) (norm_nonneg h))
  · have hpin_bd := R10.pinX_bound_of_stripSup (w' := asmW' K K' β ν y) hP0 hω hωs
      (fun x hx => (hpin_in x hx).1) (fun x hx => (hpin_in x hx).2) h2
    have hpin1 : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr h))‖ ≤
        C_pin_c * R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr h)) / P := by
      refine hpin_bd.trans ?_
      have hss0 : 0 ≤ R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr h)) := R10.stripSup_nonneg _ _ _ _
      have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpin_c_le hP0.le) hss0
      linarith only [hmul,
        show C_pin_c / P * R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr h)) =
          C_pin_c * R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr h)) / P by ring]
    calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr h))‖
        ≤ C_pin_c * (max (CL * a + CL * a * (2 * (Kc * a ^ 2) * (C_samp * a ^ D_fr)))
            (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (Kc * a ^ 2) * (C_samp * a ^ D_fr))) * ‖h‖) / P :=
          hpin1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCpinc0) hP0.le)
      _ = (C_pin_c * max (CL * a + CL * a * (2 * (Kc * a ^ 2) * (C_samp * a ^ D_fr)))
            (2 * (C_fr * a ^ (D_fr - 1)) + C_fr * a ^ (D_fr - 1) * (2 * (Kc * a ^ 2) * (C_samp * a ^ D_fr))) / P) * ‖h‖ := by
          ring
      _ ≤ ((C_pin_c * C_tot) * a ^ D_tot / P) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hpin_arith (norm_nonneg h)
      _ ≤ (C_an * a ^ D_an / P) * ‖h‖ := by
          rw [hDan_def]; gcongr

end CompactAnnulusFamily

/-! ### Section 4: Corollary `burncompactv4:rows` for the constructed family -/

section BurnCompactRowsFamily

set_option maxHeartbeats 3000000 in
/-- **Corollary `burncompactv4:rows` (paper lines 13439–13528) for the constructed family**:
for fixed `ν ∈ [1/2, 1)`, `B > 1`, `0 < ρ ≤ 1/32`, `0 < γ < ρ/16` (in particular any
`0 < γ < min (ρ/16, c_strip/8)`), width `M > 0`, and admissible pin weight `ω`, there exist
`C_N, D_N, β₀` such that for all `β ≥ β₀`:
1. On the open neighborhood `compactBoxOpen γ B a = {|Re w| < 2γ a, ‖w‖ < (B + 1) a}` of width
   `c_d a = min (γ/2) (ρ/16) * a` around `{|Re z| ≤ γ a, |Im z| ≤ B a}`, the reduced resolvent
   `R_Q := SpecChain.reducedRes R (ρ * a)` is holomorphic, equals `R w * Q_c` (`Q_c = 1 - Π_s - Π_amp`)
   on `compactBoxOpen γ B a ∩ nonEig 𝓛`, and `rieszP R 0 (ρ * a) = projS + projA`.
2. For every `z` with `|Re z| ≤ γ a`, `|Im z| ≤ B a`, every `j ∈ {0, 1, 2}`, and every `h ∈ X`:
   * `‖∂_z^j [R_Q(z) C_r h]‖_{X²} ≤ C_N a^{D_N} a^{-j-1/2} ‖h‖`,
   * `∂_z^j [R_Q(z) C_r h] ∈ pairFormDomain ha` and
     `‖∂_z^j [R_Q(z) C_r h]‖_{Y₀} ≤ C_N a^{D_N} a^{-j} ‖h‖`,
   * `‖ℓ ∂_z^j [R_Q(z) C_r h]‖ ≤ C_N a^{D_N} P⁻¹ a^{-j} ‖h‖` and
     `ℓ ∂_z^j [R_Q(z) C_r h] = ∂_z^j [ℓ R_Q(·) C_r h](z)`,
   * the filtered row `(W_z, k_z, v_z)` satisfies `∂_z^j W_z ∈ pairFormDomain ha` and
     `‖∂_z^j W_z‖_{Y₀} + ‖∂_z^j k_z‖ + ‖∂_z^j v_z‖ ≤ C_N a^{D_N} a^{-j} ‖h‖`. -/
theorem burncompactv4_rows_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν ρ B γ M : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hB : 1 < B) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hγ0 : 0 < γ) (hγρ : γ < ρ / 16) (hM0 : 0 < M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C_N D_N β₀ : ℝ, 0 ≤ C_N ∧ 0 ≤ D_N ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (lamS lamA : ℝ),
          let hν0 : 0 < ν := by linarith
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
          let projC := rieszP R 0 (ρ * a)
          let projS := rieszP R (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)
          let projA := rieszP R 0 (2 * a * pocketN0 / kumG (a / 2))
          let Q_c := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
          let R_Q := SpecChain.reducedRes R (ρ * a)
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          -- 1. Central projection decomposition & holomorphicity on `compactBoxOpen γ B a`
          sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
          lamS ≠ lamA ∧ |lamS| < ρ * a ∧ |lamA| < ρ * a ∧
          projC = projS + projA ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          DifferentiableOn ℂ R_Q (compactBoxOpen γ B a) ∧
          (∀ w ∈ compactBoxOpen γ B a, w ∈ nonEig 𝓛 → R_Q w = R w * Q_c) ∧
          -- 2. `j = 0, 1, 2` reduced burning and filtered bounds on `{|Re z| ≤ γ a, |Im z| ≤ B a}`
          ∀ z : ℂ, |z.re| ≤ γ * a → |z.im| ≤ B * a → ∀ j : ℕ, j ≤ 2 →
            ∀ h : Lp ℂ 2 (ouMeasure a),
              let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R_Q w (R10.burnSource ν Pr h)
              let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (f w)
              let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (f w)
              let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (f w)
              ‖iteratedDeriv j f z‖ ≤ C_N * a ^ D_N * a ^ (-(j : ℝ) - 1 / 2) * ‖h‖ ∧
              R10.pairFormDomain ha (iteratedDeriv j f z) ∧
              R10.y0Norm ha Pr P M (iteratedDeriv j f z) ≤ C_N * a ^ D_N * a ^ (-(j : ℝ)) * ‖h‖ ∧
              ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z)‖ ≤
                C_N * a ^ D_N / P * a ^ (-(j : ℝ)) * ‖h‖ ∧
              R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z) =
                iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (f w)) z ∧
              R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
              R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                C_N * a ^ D_N * a ^ (-(j : ℝ)) * ‖h‖ := by
  have hν0 : 0 < ν := by linarith only [hν1]
  let M₁ : ℝ := max M 1
  have hM₁_ge1 : 1 ≤ M₁ := le_max_right M 1
  have hM₁_pos : 0 < M₁ := by linarith only [hM₁_ge1]
  have hM_le_M₁ : M ≤ M₁ := le_max_left M 1
  -- Assemble the family inputs: big circle `ρ`, small circle `ρ/16`, pocket cluster, annulus `a • 𝒦`, `Fa`
  obtain ⟨C_in_amb, C_in_mix, D_in, C_in_pin, _, _, hCinA, hCinM, hDin0, hCinP, _, _, β_big, hbig⟩ :=
    burnlowv4_theorem_family hF hν1 hν2 hρ0 hρ1 hM₁_pos.le hω hωs hd₀
  obtain ⟨C_sm_amb, C_sm_mix, D_sm, C_sm_pin, _, _, hCsmA, hCsmM, hDsm0, hCsmP, _, _, β_sm, hsm⟩ :=
    burnlowv4_theorem_family hF hν1 hν2 (ρ := ρ / 16) (by positivity) (by linarith only [hρ1]) hM₁_pos.le hω hωs hd₀
  obtain ⟨β_pk, hpk⟩ :=
    pocketv4_two_family hF hν1 hν2 (N₀ := pocketN0) le_rfl (ρ := ρ) hρ0 hρ1 (ε := 1 / 2) (by norm_num)
  obtain ⟨A_geom, _, hgeom⟩ :=
    pocket_cluster_geometry hν1 hν2 (N₀ := pocketN0) (by linarith [four_le_pocketN0]) (show 0 < ρ / 16 by positivity)
  obtain ⟨β_amu, hamu⟩ := family_a_mu_large hF A_geom one_pos
  obtain ⟨C_an, D_an, β_an, hCan0, hDan0, han⟩ :=
    burncompact_annulus_family hF hν1 hν2 hB hρ0 hρ1 hγ0 hγρ hM0 hω hωs hd₀
  obtain ⟨C_Fa, _, β_ref, hCFa0, _, href⟩ :=
    refCol_y0_pin_family hF hν1 hν2.le hM₁_ge1 hω hωs hd₀
  let c_d : ℝ := min (γ / 2) (ρ / 16)
  have hcd_pos : 0 < c_d := lt_min (by positivity) (by positivity)
  have hmin_pos : 0 < min (c_d ^ 2) 1 := lt_min (by positivity) one_pos
  let D_tot : ℝ := max D_in (max D_sm D_an) + 1
  let C_0 : ℝ := (2 * C_in_amb + C_sm_amb + C_an) + (2 * C_in_mix + C_sm_mix + C_an) +
      (2 * C_in_pin + C_sm_pin + C_an)
  obtain ⟨C_N, hCN_def⟩ : ∃ x : ℝ, x = (2 / min (c_d ^ 2) 1) * (4 * C_0 + 4 * C_0 * (C_Fa + B + 2)) :=
    ⟨_, rfl⟩
  obtain ⟨D_N, hDN_def⟩ : ∃ x : ℝ, x = D_tot := ⟨_, rfl⟩
  refine ⟨C_N, D_N, max (max (max β_big β_sm) (max β_pk β_amu)) (max β_an β_ref), ?_, ?_, fun β hβ => ?_⟩
  · rw [hCN_def]
    have hC0_nn : 0 ≤ C_0 := by dsimp only [C_0]; linarith only [hCinA, hCsmA, hCan0, hCinM, hCsmM, hCinP, hCsmP]
    have hB0 : 0 ≤ C_Fa + B + 2 := by linarith only [hCFa0, hB]
    positivity
  · rw [hDN_def]; dsimp only [D_tot]; linarith only [hDin0, le_max_left D_in (max D_sm D_an)]
  have hβ_big : β_big ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_sm : β_sm ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_pk : β_pk ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_amu : β_amu ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ
  have hβ_an : β_an ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ_ref : β_ref ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  obtain ⟨ha, Pr, R, lamS, lamA, _, _, hPE, hPμ, hPF, HR, hS_big, hne_lam, hlamS, hlamA, _,
    _, _, _, _, _, _, _, _, _, hpin_nz, hFa_dom, _, hhalf_big, _, _⟩ := hbig β hβ_big
  obtain ⟨_, Pr_sm, R_sm, _, _, _, _, hPE_sm, hPμ_sm, hPF_sm, HR_sm, hS_sm_raw, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hcirc_sm_raw, _, _, _⟩ := hsm β hβ_sm
  obtain ⟨_, Pr_pk, R_pk, _, _, _, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk, _, _, _, hS_z0_pk, _, hdistS_pk, _,
    _, hlamA_pk, _, hS_amp_pk, _, _, _, _, _, hcluster_pk⟩ := hpk β hβ_pk
  obtain ⟨ha_geom, _, _⟩ := hamu β hβ_amu ν ⟨hν1, hν2.le⟩
  obtain ⟨_, Pr_an, R_an, hPE_an, hPμ_an, hPF_an, HR_an, h2BaP, hann_raw⟩ := han β hβ_an
  obtain ⟨_, _, _, _, h5e4, hP16, _, _, _, _, _, _, _, _, _, _, _, hFa_y0_fn⟩ := href β hβ_ref
  have ha1 : 1 ≤ a := by linarith only [h5e4]
  have hP0 : 0 < P := by linarith only [hP16]
  -- Unify `R_sm`, `R_pk`, and `R_an` with `R` on `nonEig 𝓛` via `coupled_resolvent_eq`
  obtain ⟨hlin_sm, hR_sm_eq_raw⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
    (hPE.trans hPE_sm.symm) (hPμ.trans hPμ_sm.symm) (funext fun t => (hPF t).trans (hPF_sm t).symm) HR HR_sm
  obtain ⟨hlin_pk, _⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
    (hPE.trans hPE_pk.symm) (hPμ.trans hPμ_pk.symm) (funext fun t => (hPF t).trans (hPF_pk t).symm) HR HR_pk
  obtain ⟨hlin_an, hR_an_eq_raw⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0
    (hPE.trans hPE_an.symm) (hPμ.trans hPμ_an.symm) (funext fun t => (hPF t).trans (hPF_an t).symm) HR HR_an
  have hnon_sm : ∀ w, w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ↔
      w ∈ nonEig (coupledLin ha hν1 hν2.le Pr_sm.Vm Pr_sm.Bm (Pr_sm.Cm hν0) (Pr_sm.Rm hν0)) :=
    fun _ => by rw [hlin_sm]
  have hnon_pk : ∀ w, w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ↔
      w ∈ nonEig (coupledLin ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0)) :=
    fun _ => by rw [hlin_pk]
  have hnon_an : ∀ w, w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ↔
      w ∈ nonEig (coupledLin ha hν1 hν2.le Pr_an.Vm Pr_an.Bm (Pr_an.Cm hν0) (Pr_an.Rm hν0)) :=
    fun _ => by rw [hlin_an]
  have hR_sm_eq : ∀ w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)),
      R w = R_sm w := fun w hw => hR_sm_eq_raw w ((hnon_sm w).mp hw)
  have hR_an_eq : ∀ w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)),
      R w = R_an w := fun w hw => hR_an_eq_raw w ((hnon_an w).mp hw)
  have hS_small : sphere (0 : ℂ) ((ρ / 16) * a) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := fun w hw =>
    (hnon_sm w).mpr (hS_sm_raw hw)
  have hOut_nonEig : ∀ w : ℂ, |w.re| ≤ 2 * γ * a → (ρ / 8) * a ≤ ‖w‖ → ‖w‖ ≤ (B + 1) * a →
      w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := fun w h1 h2 h3 =>
    (hnon_an w).mpr (hann_raw w h1 h2 h3).1
  have hburn_sm : ∀ h, R10.burnSource ν Pr_sm h = R10.burnSource ν Pr h := fun h => by
    have hSE : (Pr_sm.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
      mult_op_eq_of_eq Pr_sm.SE Pr.SE fun t => by show Real.sqrt (Pr_sm.E t) = Real.sqrt (Pr.E t); rw [hPE_sm, hPE]
    unfold R10.burnSource; rw [hSE]
  have hburn_an : ∀ h, R10.burnSource ν Pr_an h = R10.burnSource ν Pr h := fun h => by
    have hSE : (Pr_an.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
      mult_op_eq_of_eq Pr_an.SE Pr.SE fun t => by show Real.sqrt (Pr_an.E t) = Real.sqrt (Pr.E t); rw [hPE_an, hPE]
    unfold R10.burnSource; rw [hSE]
  have hy0_sm : ∀ V, R10.y0Norm ha Pr P M₁ V = R10.y0Norm ha Pr_sm P M₁ V := fun V => by
    have hSE : (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr_sm.SE.op :=
      mult_op_eq_of_eq Pr.SE Pr_sm.SE fun t => by show Real.sqrt (Pr.E t) = Real.sqrt (Pr_sm.E t); rw [hPE, hPE_sm]
    unfold R10.y0Norm; rw [hSE]
  have hy0_an : ∀ V, R10.y0Norm ha Pr P M₁ V = R10.y0Norm ha Pr_an P M₁ V := fun V => by
    have hSE : (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr_an.SE.op :=
      mult_op_eq_of_eq Pr.SE Pr_an.SE fun t => by show Real.sqrt (Pr.E t) = Real.sqrt (Pr_an.E t); rw [hPE, hPE_an]
    unfold R10.y0Norm; rw [hSE]
  obtain ⟨R_cr, HR_cr, hRd_cr, hRo, hRc_cr⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  obtain ⟨_, hR_cr_eq⟩ := coupled_resolvent_eq ha hν1 hν2.le hν0 rfl rfl rfl HR HR_cr
  have hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) :=
    hRd_cr.congr hR_cr_eq
  -- Prove BOTH `rieszP R 0 (ρ * a) = projS + projA` and `rieszP R 0 ((ρ / 16) * a) = projS + projA` via `rieszP_split`!
  obtain ⟨hg1, hg2, hg3⟩ := hgeom a ha_geom
  let c₁ : ℂ := pocketZ0 a ν
  let r₁ : ℝ := 1 / 4 * ‖c₁‖
  let r₂ : ℝ := 2 * a * pocketN0 / kumG (a / 2)
  have hr₂_pos : 0 < r₂ := by
    have hN4 : (0 : ℝ) < pocketN0 := by linarith [four_le_pocketN0]
    have hkum : 0 < kumG (a / 2) := kumG_pos (by positivity)
    positivity
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁, c₁]; linarith only [hr₂_pos, hg3]
  have hS1_sub : sphere c₁ r₁ ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
    fun w hw => (hnon_pk w).mpr (hS_z0_pk hw)
  have hS2_sub : sphere (0 : ℂ) r₂ ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
    fun w hw => (hnon_pk w).mpr (hS_amp_pk hw)
  have hriesz_cr : ∀ (c : ℂ) (r : ℝ), 0 ≤ r →
      sphere c r ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) →
      rieszP R c r = rieszP R_cr c r := fun c r hr hSp => by
    unfold rieszP cInt; congr 1
    exact circleIntegral.integral_congr hr fun w hw => by rw [hR_cr_eq w (hSp hw)]
  have hsplit_for : ∀ {r_c : ℝ}, (ρ / 16) * a ≤ r_c → r_c ≤ ρ * a →
      sphere (0 : ℂ) r_c ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) →
      rieszP R 0 r_c = rieszP R c₁ r₁ + rieszP R 0 r₂ := fun {r_c} hrc_lo hrc_hi hSc => by
    have hrc_pos : 0 < r_c := lt_of_lt_of_le (by positivity) hrc_lo
    rw [hriesz_cr 0 r_c hrc_pos.le hSc, hriesz_cr c₁ r₁ hr₁_pos.le hS1_sub,
      hriesz_cr 0 r₂ hr₂_pos.le hS2_sub]
    refine rieszP_split HR_cr hRo hRd_cr hRc_cr hrc_pos hr₁_pos hr₂_pos hSc hS1_sub hS2_sub ?_ ?_ ?_ ?_
    · intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have htri : ‖w‖ ≤ ‖w - c₁‖ + ‖c₁‖ := by
        have := norm_add_le (w - c₁) c₁; simpa only [sub_add_cancel] using this
      dsimp only [r₁, c₁] at hw ⊢
      linarith only [htri, hw, hg1, hrc_lo]
    · intro w hw
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff]; dsimp only [r₂] at hw; linarith only [hw, hg2, hrc_lo]
    · rw [dist_zero_right]; dsimp only [r₁, r₂, c₁]; linarith only [hg3]
    · intro u lam hu hTu hdist
      rw [dist_zero_right] at hdist
      have hTu' : coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) u =
          lam • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
        have h1 := congrArg (fun L => L u) hlin_pk
        exact h1.symm.trans hTu
      rcases hcluster_pk u lam hu hTu' (lt_of_lt_of_le hdist hrc_hi) with rfl | rfl
      · exact Or.inl hdistS_pk
      · exact Or.inr (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_pk)
  have hproj_big : rieszP R 0 (ρ * a) = rieszP R c₁ r₁ + rieszP R 0 r₂ :=
    hsplit_for (by nlinarith only [hρ0, ha]) le_rfl hS_big
  have hP_eq : rieszP R 0 (ρ * a) = rieszP R 0 ((ρ / 16) * a) := by
    rw [hproj_big, hsplit_for le_rfl (by nlinarith only [hρ0, ha]) hS_small]
  obtain ⟨hdiff, heqQ, hbounds⟩ := burncompact_cauchy_at Pr (ha := ha) ha1 hν1 hν2.le hν0
    hρ0 hρ1 hB hγ0 hγρ hP0 hM₁_ge1 hM_le_M₁ hω hωs h2BaP HR hRd hFa_dom hCFa0.le
    (hFa_y0_fn Pr hPE) hS_big hS_small hP_eq hOut_nonEig
    (C_in_amb := 2 * C_in_amb) (C_in_mix := 2 * C_in_mix) (C_in_pin := 2 * C_in_pin) (D_in := D_in)
    (by positivity) (by positivity) (by positivity) hDin0
    (fun w hw h => let t := hhalf_big w hw h; ⟨t.1, t.2.2.1, t.2.2.2⟩)
    (C_sm_amb := C_sm_amb) (C_sm_mix := C_sm_mix) (C_sm_pin := C_sm_pin) (D_sm := D_sm)
    hCsmA.le hCsmM hCsmP hDsm0
    (fun w hw h => by
      have hw' : w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := hS_small hw
      obtain ⟨t1, _, t3, t4⟩ := hcirc_sm_raw w hw h
      rw [← hR_sm_eq w hw', hburn_sm h] at t1 t3 t4
      rw [← hy0_sm] at t3
      exact ⟨t1, t3, t4⟩)
    (C_an_amb := C_an) (C_an_mix := C_an) (C_an_pin := C_an) (D_an := D_an)
    hCan0 hCan0 hCan0 hDan0
    (fun w h1 h2 h3 h => by
      have hw' := hOut_nonEig w h1 h2 h3
      obtain ⟨t1, _, t3, t4⟩ := (hann_raw w h1 h2 h3).2 h
      rw [← hR_an_eq w hw', hburn_an h] at t1 t3 t4
      rw [← hy0_an] at t3
      exact ⟨t1, t3, t4⟩)
  refine ⟨ha, Pr, R, lamS, lamA, hPE, hPμ, hPF, HR, hS_big, hne_lam, hlamS, hlamA, hproj_big,
    hpin_nz, hFa_dom, hdiff, heqQ, fun z hre him j hj h => ?_⟩
  rw [hCN_def, hDN_def]
  exact hbounds z hre him j hj h

end BurnCompactRowsFamily

end ThermoBlowup.BurnRows
