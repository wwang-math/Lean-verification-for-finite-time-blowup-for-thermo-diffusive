/-
Copyright (c) 2026. All rights reserved.

# Track B — Milestone 5b: Transition Burning Rows (`burntransitionv4:rows`)

Proves **Theorem `burntransitionv4:rows`** (paper lines 13381–13434) as a full family theorem
(`hF : ColdFamily K K'`):

* **`burntransitionv4_rows_family`**: for fixed `ν ∈ [1/2, 1)`, `0 < c_strip ≤ 1/32`, `0 < A_*`,
  `0 < ρ ≤ 1/32`, `0 ≤ M`, and pin test function `ω`, there exist `B ≥ 1`, `C_N > 0`, `D_N ≥ 0`,
  and `β₀` such that for all `β ≥ β₀`:
  1. On the wider transition strip `Re z ≥ -c_strip · a`, `M_w · a ≤ |z| ≤ 4 A_* a²`,
     `z ∈ nonEig 𝓛`, `R(z) Q_c = R(z) + cauchyRes R 0 (ρ a) z`, and both `R(z) C_r` and
     `R(z) Q_c C_r` satisfy the ambient `N(a) |z|^{-1/2}`, mixed `Y₀` norm `N(a)`, and
     pin `N(a) / P` bounds, together with the filtered bounds on `(W_z, k_z, v_z)`.
  2. On the target transition band `Re z ≥ -(c_strip / 2) · a`, `B · a ≤ |z| ≤ A_* a²`,
     for all orders `j ∈ {0, 1, 2}` (with ONE single polynomial `C_N a^{D_N}`), Cauchy
     estimates on discs of radius `c_d · a` converted via `a^{-j} ≤ A_*^j a^j |z|^{-j}` give:
     - `‖∂_z^j [R(z) Q_c C_r h]‖_{X²} ≤ C_N a^{D_N} |z|^{-1/2} / |z|^j · ‖h‖`,
     - `‖∂_z^j [R(z) Q_c C_r h]‖_{Y₀} ≤ C_N a^{D_N} / |z|^j · ‖h‖`,
     - `|ℓ ∂_z^j [R(z) Q_c C_r h]| ≤ (C_N a^{D_N} / P) / |z|^j · ‖h‖`,
     - the identical bounds WITHOUT `Q_c`, and
     - `‖∂_z^j W_z‖_{Y₀} + |∂_z^j k_z| + |∂_z^j v_z| ≤ C_N a^{D_N} / |z|^j · ‖h‖`.
-/
import ThermoBlowup.BurnRows5a
import ThermoBlowup.BurnRows4
import ThermoBlowup.TransRedW3

open MeasureTheory Set Filter Topology Complex Metric ThermoBlowup.AgmonScalar
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnRows

/-! ### Section 1: Conjugation inverse norm, shifted strip denominator, and transition disc geometry -/

section TransGeom

/-- Unitary conjugation preserves the norm of `Ring.inverse (1 - S)`. -/
lemma norm_ring_inverse_conjU {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E ≃ₗᵢ[ℂ] F) (S : F →L[ℂ] F) (hU : IsUnit (1 - conjU U S)) :
    ‖Ring.inverse (1 - S)‖ ≤ ‖Ring.inverse (1 - conjU U S)‖ := by
  have h1 : 1 - conjU U S = conjU U (1 - S) := by
    rw [conjU_sub, conjU_one]
  have hL : conjU U.symm (1 - conjU U S) = 1 - S := by
    ext x; simp [h1, conjU_apply]
  have hmul : (1 - S) * conjU U.symm (Ring.inverse (1 - conjU U S)) = 1 := by
    rw [← hL, ← conjU_mul, Ring.mul_inverse_cancel _ hU, conjU_one]
  have hmul' : conjU U.symm (Ring.inverse (1 - conjU U S)) * (1 - S) = 1 := by
    rw [← hL, ← conjU_mul, Ring.inverse_mul_cancel _ hU, conjU_one]
  have huS : IsUnit (1 - S) :=
    ⟨⟨1 - S, conjU U.symm (Ring.inverse (1 - conjU U S)), hmul, hmul'⟩, rfl⟩
  have hinv_eq : Ring.inverse (1 - S) = conjU U.symm (Ring.inverse (1 - conjU U S)) := by
    calc Ring.inverse (1 - S)
        = Ring.inverse (1 - S) * 1 := (mul_one _).symm
      _ = Ring.inverse (1 - S) * ((1 - S) * conjU U.symm (Ring.inverse (1 - conjU U S))) := by
          rw [hmul]
      _ = (Ring.inverse (1 - S) * (1 - S)) * conjU U.symm (Ring.inverse (1 - conjU U S)) := by
          rw [mul_assoc]
      _ = 1 * conjU U.symm (Ring.inverse (1 - conjU U S)) := by
          rw [Ring.inverse_mul_cancel _ huS]
      _ = conjU U.symm (Ring.inverse (1 - conjU U S)) := one_mul _
  rw [hinv_eq]
  exact norm_conjU_le U.symm _

/-- On `Re z ≥ -P / 4` (`P > 0`), `‖z + P‖ ≥ (P + ‖z‖) / 2`. -/
lemma strip_shifted_norm_lower {P : ℝ} {z : ℂ} (hP : 0 < P) (hre : -(P / 4) ≤ z.re) :
    (P + ‖z‖) / 2 ≤ ‖z + (P : ℂ)‖ := by
  have hzP : ‖z + (P : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * P * z.re + P ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    ring
  have hsq : ((P + ‖z‖) / 2) ^ 2 ≤ ‖z + (P : ℂ)‖ ^ 2 := by
    rw [hzP]
    have hcross : 2 * P * z.re ≥ -(P ^ 2 / 2) := by nlinarith only [hP, hre]
    have hP0 : 0 ≤ P := hP.le
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have ham : 2 * P * ‖z‖ ≤ P ^ 2 + 2 * ‖z‖ ^ 2 := by
      have : 0 ≤ (P - ‖z‖) ^ 2 + ‖z‖ ^ 2 := by positivity
      linarith only [this, show (P - ‖z‖) ^ 2 + ‖z‖ ^ 2 = P ^ 2 - 2 * P * ‖z‖ + 2 * ‖z‖ ^ 2 by ring]
    nlinarith only [hcross, ham, sq_nonneg P, sq_nonneg ‖z‖]
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) hsq

/-- Open transition band `{w : -c_s < Re w ∧ r_lo < ‖w‖ ∧ ‖w‖ < r_hi}`. -/
def transOpen (c_s r_lo r_hi : ℝ) : Set ℂ :=
  {w : ℂ | -c_s < w.re ∧ r_lo < ‖w‖ ∧ ‖w‖ < r_hi}

lemma isOpen_transOpen (c_s r_lo r_hi : ℝ) : IsOpen (transOpen c_s r_lo r_hi) := by
  unfold transOpen
  refine (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

/-- Any point `z` in the smaller transition band `Re z ≥ -(c_strip/2) a`, `B a ≤ ‖z‖ ≤ Astar a²`
(with `B = 2 M_w + 4`, `a ≥ 1`, `c_d = min (c_strip / 4) (min 1 Astar)`) has
`closedBall z (c_d * a) ⊆ transOpen (c_strip * a) (M_w * a) (4 * Astar * a²)` and
`‖z‖ / 2 ≤ ‖w‖` on that closed ball. -/
lemma closedBall_subset_transOpen {a c_strip M_w Astar : ℝ}
    (ha1 : 1 ≤ a) (hc_pos : 0 < c_strip) (hMw : 1 ≤ M_w) (hAstar : 0 < Astar)
    {z : ℂ} (hre : -(c_strip / 2 * a) ≤ z.re)
    (hzlo : (2 * M_w + 4) * a ≤ ‖z‖) (hzhi : ‖z‖ ≤ Astar * a ^ 2) :
    let c_d := min (c_strip / 4) (min 1 Astar)
    closedBall z (c_d * a) ⊆ transOpen (c_strip * a) (M_w * a) (4 * Astar * a ^ 2) ∧
    ∀ w ∈ closedBall z (c_d * a), ‖z‖ / 2 ≤ ‖w‖ := by
  intro c_d
  have ha0 : 0 < a := by linarith only [ha1]
  have hcd_c : c_d ≤ c_strip / 4 := min_le_left _ _
  have hcd_1 : c_d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcd_A : c_d ≤ Astar := (min_le_right _ _).trans (min_le_right _ _)
  have hcd_a_le1 : c_d * a ≤ a := by nlinarith only [hcd_1, ha0]
  have hcd_a_leA : c_d * a ≤ Astar * a ^ 2 := by
    have h1 : c_d * a ≤ Astar * a := mul_le_mul_of_nonneg_right hcd_A ha0.le
    have h2 : Astar * a ≤ Astar * a ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [ha1]) hAstar.le
    linarith only [h1, h2]
  have hcd_a_lec : c_d * a ≤ c_strip / 4 * a := mul_le_mul_of_nonneg_right hcd_c ha0.le
  constructor
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre_diff : |w.re - z.re| ≤ c_d * a := by
      have := Complex.abs_re_le_norm (w - z)
      rw [Complex.sub_re] at this
      exact this.trans hw
    have hre_w : -(c_strip * a) < w.re := by
      have h1 := (abs_le.mp hre_diff).1
      nlinarith only [hre, h1, hcd_a_lec, hc_pos, ha0]
    have hnorm_lo : M_w * a < ‖w‖ := by
      have h1 := norm_sub_norm_le z w
      rw [norm_sub_rev] at h1
      nlinarith only [h1, hw, hcd_a_le1, hzlo, hMw, ha0]
    have hnorm_hi : ‖w‖ < 4 * Astar * a ^ 2 := by
      have h1 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
        calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      have hApos : 0 < Astar * a ^ 2 := by positivity
      linarith only [h1, hw, hzhi, hcd_a_leA, hApos]
    exact ⟨hre_w, hnorm_lo, hnorm_hi⟩
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le z w
    rw [norm_sub_rev] at h1
    nlinarith only [h1, hw, hcd_a_le1, hzlo, hMw, ha0]

/-- Polynomial Cauchy conversion on `‖z‖ ≤ Astar · a²`: for `j ≤ 2` and `a ≥ 1`,
`j! / (c_d · a)^j ≤ 2 · (max 1 (Astar / c_d))² · a² / ‖z‖^j`. -/
lemma trans_cauchy_factor_le {a c_d Astar : ℝ} {z : ℂ} (ha1 : 1 ≤ a) (hcd : 0 < c_d)
    (hAstar : 0 < Astar) (hzpos : 0 < ‖z‖) (hzhi : ‖z‖ ≤ Astar * a ^ 2) {j : ℕ} (hj : j ≤ 2) :
    (j.factorial : ℝ) / (c_d * a) ^ j ≤
      2 * (max 1 (Astar / c_d)) ^ 2 * a ^ 2 / ‖z‖ ^ j := by
  have ha0 : 0 < a := by linarith only [ha1]
  have hM1 : 1 ≤ max 1 (Astar / c_d) := le_max_left _ _
  have hMA : Astar / c_d ≤ max 1 (Astar / c_d) := le_max_right _ _
  have hinv_a : 1 / (c_d * a) ≤ (Astar / c_d) * a / ‖z‖ := by
    rw [div_le_div_iff₀ (mul_pos hcd ha0) hzpos, one_mul]
    calc ‖z‖ ≤ Astar * a ^ 2 := hzhi
      _ = Astar / c_d * a * (c_d * a) := by field_simp [hcd.ne']
  have hinv_pow : 1 / (c_d * a) ^ j ≤ (max 1 (Astar / c_d)) ^ j * a ^ j / ‖z‖ ^ j := by
    calc 1 / (c_d * a) ^ j = (1 / (c_d * a)) ^ j := by rw [one_div, one_div, inv_pow]
      _ ≤ ((Astar / c_d) * a / ‖z‖) ^ j := pow_le_pow_left₀ (by positivity) hinv_a j
      _ = (Astar / c_d) ^ j * a ^ j / ‖z‖ ^ j := by rw [div_pow, mul_pow]
      _ ≤ (max 1 (Astar / c_d)) ^ j * a ^ j / ‖z‖ ^ j := by
          gcongr
  have hfac : (j.factorial : ℝ) ≤ 2 := by
    interval_cases j <;> norm_num
  have hMpow : (max 1 (Astar / c_d)) ^ j ≤ (max 1 (Astar / c_d)) ^ 2 :=
    pow_le_pow_right₀ hM1 hj
  have hapow : a ^ j ≤ a ^ 2 := pow_le_pow_right₀ ha1 hj
  calc (j.factorial : ℝ) / (c_d * a) ^ j
      = (j.factorial : ℝ) * (1 / (c_d * a) ^ j) := by ring
    _ ≤ 2 * ((max 1 (Astar / c_d)) ^ j * a ^ j / ‖z‖ ^ j) :=
        mul_le_mul hfac hinv_pow (by positivity) (by norm_num)
    _ = 2 * ((max 1 (Astar / c_d)) ^ j * a ^ j) / ‖z‖ ^ j := by ring
    _ ≤ 2 * ((max 1 (Astar / c_d)) ^ 2 * a ^ 2) / ‖z‖ ^ j := by
        gcongr
    _ = 2 * (max 1 (Astar / c_d)) ^ 2 * a ^ 2 / ‖z‖ ^ j := by ring

end TransGeom

/-! ### Section 2: `burntransitionv4_rows_family` (Theorem `burntransitionv4:rows`) -/

section BurnTransRowsFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Standalone Cauchy derivative step on the transition band (factored out of the family
theorem so elaboration stays fast and avoids unfolding `mZero`/`Pstar`). -/
private lemma burntransition_cauchy_at {a ν P M M₁ c_strip Astar M_w c_d C_cau C_N D_N0 D_N
    C_amb0 C_sup0 C_E0 C_pin0 C_Fa : ℝ} {ω w' : ℝ → ℝ}
    (Pr : CoupledProfile)
    (ha : 0 < a) (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν)
    (hP0 : 0 < P) (hP1 : 1 ≤ P) (ha_le_P : a ≤ P)
    (hc_pos : 0 < c_strip) (hc_le : c_strip ≤ 1 / 32) (hAstar : 0 < Astar)
    (hMw : 576 ≤ M_w) (hcd_eq : c_d = min (c_strip / 4) (min 1 Astar))
    (hCcau_eq : C_cau = 2 * (max 1 (Astar / c_d)) ^ 2)
    (hCamb0 : 0 < C_amb0) (hCsup0 : 0 ≤ C_sup0) (hCE0 : 0 ≤ C_E0)
    (hCpin0 : 0 ≤ C_pin0) (hCFa0 : 0 ≤ C_Fa)
    (h2amb : C_cau * (2 * C_amb0) ≤ C_N)
    (hy0_le : C_cau * (C_sup0 + C_E0) ≤ C_N)
    (hpin_le : C_cau * C_pin0 ≤ C_N)
    (hfilt_sum_le : C_cau * ((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
      2 * C_pin0 + 2 * C_pin0) ≤ C_N)
    (haDN_split : a ^ D_N0 * a ^ 2 = a ^ D_N)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hRd : DifferentiableOn ℂ R
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))))
    (Qc : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    {Fa : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hFa_dom : R10.pairFormDomain ha Fa)
    (hM_mono : ∀ {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)},
      R10.pairFormDomain ha U → R10.y0Norm ha Pr P M U ≤ R10.y0Norm ha Pr P M₁ U)
    (hwider : ∀ w : ℂ, -(c_strip * a) ≤ w.re → M_w * a ≤ ‖w‖ → ‖w‖ ≤ 4 * Astar * a ^ 2 →
      w ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
      ∀ h : Lp ℂ 2 (ouMeasure a),
        let U := R w (R10.burnSource ν Pr h)
        let UQ := R w (Qc (R10.burnSource ν Pr h))
        let kf := R10.filterK ha ω P w' w UQ
        let Wf := R10.filterW ha ω P w' Fa w UQ
        let vf := R10.filterV ha ω P w' w UQ
        (‖U‖ ≤ C_amb0 * a ^ D_N0 * ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
         R10.stripSup ha P M₁ U ≤ C_sup0 * a ^ D_N0 * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖ ≤
           C_E0 * a ^ D_N0 * ‖h‖ ∧
         ‖R10.pinX ha ω P w' U‖ ≤ C_pin0 * a ^ D_N0 / P * ‖h‖) ∧
        (‖UQ‖ ≤ C_amb0 * a ^ D_N0 * ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
         R10.stripSup ha P M₁ UQ ≤ C_sup0 * a ^ D_N0 * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) UQ.1‖ ≤
           C_E0 * a ^ D_N0 * ‖h‖ ∧
         ‖R10.pinX ha ω P w' UQ‖ ≤ C_pin0 * a ^ D_N0 / P * ‖h‖) ∧
        (‖kf‖ ≤ 2 * C_pin0 * a ^ D_N0 / (P + ‖w‖) * ‖h‖ ∧
         ‖vf‖ ≤ 2 * C_pin0 * a ^ D_N0 * ‖w‖ / (P + ‖w‖) * ‖h‖ ∧
         R10.stripSup ha P M₁ Wf ≤ (C_sup0 + 2 * C_pin0 * C_Fa) * a ^ D_N0 * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Wf.1‖ ≤
           (C_E0 + 2 * C_pin0 * C_Fa) * a ^ D_N0 * ‖h‖))
    {z : ℂ} (hre : -(c_strip / 2 * a) ≤ z.re)
    (hzlo : (2 * M_w + 4) * a ≤ ‖z‖) (hzhi : ‖z‖ ≤ Astar * a ^ 2)
    {j : ℕ} (hj : j ≤ 2) (h : Lp ℂ 2 (ouMeasure a)) :
    let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R w (R10.burnSource ν Pr h)
    let fQ : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R w (Qc (R10.burnSource ν Pr h))
    let kf : ℂ → ℂ := fun w => R10.filterK ha ω P w' w (fQ w)
    let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := fun w => R10.filterW ha ω P w' Fa w (fQ w)
    let vf : ℂ → ℂ := fun w => R10.filterV ha ω P w' w (fQ w)
    (‖iteratedDeriv j f z‖ ≤ C_N * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ ∧
     R10.pairFormDomain ha (iteratedDeriv j f z) ∧
     R10.y0Norm ha Pr P M (iteratedDeriv j f z) ≤ C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖ ∧
     ‖R10.pinX ha ω P w' (iteratedDeriv j f z)‖ ≤ (C_N * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ ∧
     R10.pinX ha ω P w' (iteratedDeriv j f z) =
       iteratedDeriv j (fun w => R10.pinX ha ω P w' (f w)) z) ∧
    (‖iteratedDeriv j fQ z‖ ≤ C_N * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ ∧
     R10.pairFormDomain ha (iteratedDeriv j fQ z) ∧
     R10.y0Norm ha Pr P M (iteratedDeriv j fQ z) ≤ C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖ ∧
     ‖R10.pinX ha ω P w' (iteratedDeriv j fQ z)‖ ≤ (C_N * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ ∧
     R10.pinX ha ω P w' (iteratedDeriv j fQ z) =
       iteratedDeriv j (fun w => R10.pinX ha ω P w' (fQ w)) z) ∧
    (R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
     R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
       C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖) := by
  have hz_pos : 0 < ‖z‖ := by nlinarith only [hMw, hzlo, ha1]
  have hcd_pos : 0 < c_d := by rw [hcd_eq]; exact lt_min (by positivity) (lt_min one_pos hAstar)
  let Uopen : Set ℂ := transOpen (c_strip * a) (M_w * a) (4 * Astar * a ^ 2)
  have hUopen : IsOpen Uopen := isOpen_transOpen _ _ _
  have hUn : Uopen ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := fun w hw =>
    (hwider w hw.1.le hw.2.1.le hw.2.2.le).1
  have hPne : ∀ w ∈ Uopen, w + (P : ℂ) ≠ 0 := fun w hw => by
    have hw_pos : 0 < ‖w‖ := by nlinarith only [hMw, hw.2.1, ha]
    have hreP4 : -(P / 4) ≤ w.re := by nlinarith only [hw.1, hc_le, ha_le_P, ha]
    have hden := strip_shifted_norm_lower hP0 hreP4
    exact norm_pos_iff.mp (by linarith only [hden, hP0, hw_pos])
  obtain ⟨hball0, hmod0⟩ := closedBall_subset_transOpen ha1 hc_pos (by linarith only [hMw])
    hAstar hre hzlo hzhi
  let rd : ℝ := c_d * a
  have hrd : 0 < rd := mul_pos hcd_pos ha
  have hball : closedBall z rd ⊆ Uopen := by rwa [← hcd_eq] at hball0
  have hmod : ∀ w ∈ closedBall z rd, ‖z‖ / 2 ≤ ‖w‖ := by rwa [← hcd_eq] at hmod0
  have hw_rpow : ∀ w ∈ sphere z rd, ‖w‖ ^ (-(1 / 2 : ℝ)) ≤ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)) := fun w hw => by
    have hw2 : ‖z‖ / 2 ≤ ‖w‖ := hmod w (sphere_subset_closedBall hw)
    have hw0 : 0 < ‖w‖ := by linarith only [hw2, hz_pos]
    have h1 : ‖w‖ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ‖w‖ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hw0.le, one_div, one_div]
    have h2 : ‖z‖ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hz_pos.le, one_div, one_div]
    rw [h1, h2]
    have hs : Real.sqrt ‖z‖ ≤ 2 * Real.sqrt ‖w‖ := by
      have hsq : (Real.sqrt ‖z‖) ^ 2 ≤ (2 * Real.sqrt ‖w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hz_pos.le, Real.sq_sqrt hw0.le]
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h22]; linarith only [hw2, hw0]
      exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq
    rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hw0) (Real.sqrt_pos.mpr hz_pos), one_mul]
    exact hs
  have hRdU : DifferentiableOn ℂ R Uopen := hRd.mono hUn
  have hball_w : ∀ w ∈ sphere z rd, -(c_strip * a) ≤ w.re ∧
      M_w * a ≤ ‖w‖ ∧ ‖w‖ ≤ 4 * Astar * a ^ 2 := fun w hw => by
    have hmem := hball (sphere_subset_closedBall hw)
    exact ⟨hmem.1.le, hmem.2.1.le, hmem.2.2.le⟩
  have hcau_fac : (j.factorial : ℝ) / rd ^ j ≤ C_cau * a ^ 2 / ‖z‖ ^ j := by
    have h0 := trans_cauchy_factor_le ha1 hcd_pos hAstar hz_pos hzhi hj
    rwa [← hCcau_eq] at h0
  have haDN_nn : 0 ≤ a ^ D_N := Real.rpow_nonneg ha.le _
  have haDN0_nn : 0 ≤ a ^ D_N0 := Real.rpow_nonneg ha.le _
  have hz_rpow_nn : 0 ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hz_pos.le _
  have hh_nn : 0 ≤ ‖h‖ := norm_nonneg h
  have hB1_nn : 0 ≤ 2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCamb0.le) haDN0_nn) hz_rpow_nn) hh_nn
  have hBsup_nn : 0 ≤ C_sup0 * a ^ D_N0 * ‖h‖ := mul_nonneg (mul_nonneg hCsup0 haDN0_nn) hh_nn
  have hBE_nn : 0 ≤ C_E0 * a ^ D_N0 * ‖h‖ := mul_nonneg (mul_nonneg hCE0 haDN0_nn) hh_nn
  have hB3_nn : 0 ≤ C_pin0 * a ^ D_N0 / P * ‖h‖ :=
    mul_nonneg (div_nonneg (mul_nonneg hCpin0 haDN0_nn) hP0.le) hh_nn
  have hBWsup_nn : 0 ≤ (C_sup0 + 2 * C_pin0 * C_Fa) * a ^ D_N0 * ‖h‖ :=
    mul_nonneg (mul_nonneg (by nlinarith only [hCsup0, hCpin0, hCFa0]) haDN0_nn) hh_nn
  have hBWE_nn : 0 ≤ (C_E0 + 2 * C_pin0 * C_Fa) * a ^ D_N0 * ‖h‖ :=
    mul_nonneg (mul_nonneg (by nlinarith only [hCE0, hCpin0, hCFa0]) haDN0_nn) hh_nn
  have hBk_nn : 0 ≤ 2 * C_pin0 * a ^ D_N0 * ‖h‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCpin0) haDN0_nn) hh_nn
  -- 1. Derivatives of `f(w) = R w (C_r h)`
  obtain ⟨hf_amb, hf_dom, _, _, hf_y0, hf_pin, hf_pin_eq⟩ :=
    resolvent_cauchy_deriv_bounds Pr ha hν1 hν2 hν0 hP0 hω hωs hrd HR hUopen hUn hRdU hball
      (B_amb := 2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖)
      (B_sup := C_sup0 * a ^ D_N0 * ‖h‖)
      (B_E := C_E0 * a ^ D_N0 * ‖h‖)
      (B_pin := C_pin0 * a ^ D_N0 / P * ‖h‖)
      hB1_nn hBsup_nn hBE_nn hB3_nn
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw
        have hb := ((hwider w h1 h2 h3).2 h).1.1
        calc ‖R w (R10.burnSource ν Pr h)‖
            ≤ C_amb0 * a ^ D_N0 * ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := hb
          _ ≤ C_amb0 * a ^ D_N0 * (2 * ‖z‖ ^ (-(1 / 2 : ℝ))) * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hw_rpow w hw) (mul_nonneg hCamb0.le haDN0_nn)) hh_nn
          _ = 2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by ring)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider w h1 h2 h3).2 h).1.2.1)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider w h1 h2 h3).2 h).1.2.2.1)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider w h1 h2 h3).2 h).1.2.2.2)
      j
  -- 2. Derivatives of `fQ(w) = R w (Qc (C_r h))`
  obtain ⟨hfQ_amb, hfQ_dom, _, _, hfQ_y0, hfQ_pin, hfQ_pin_eq⟩ :=
    resolvent_cauchy_deriv_bounds Pr ha hν1 hν2 hν0 hP0 hω hωs hrd HR hUopen hUn hRdU hball
      (B_amb := 2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖)
      (B_sup := C_sup0 * a ^ D_N0 * ‖h‖)
      (B_E := C_E0 * a ^ D_N0 * ‖h‖)
      (B_pin := C_pin0 * a ^ D_N0 / P * ‖h‖)
      hB1_nn hBsup_nn hBE_nn hB3_nn
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw
        have hb := ((hwider w h1 h2 h3).2 h).2.1.1
        calc ‖R w (Qc (R10.burnSource ν Pr h))‖
            ≤ C_amb0 * a ^ D_N0 * ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := hb
          _ ≤ C_amb0 * a ^ D_N0 * (2 * ‖z‖ ^ (-(1 / 2 : ℝ))) * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hw_rpow w hw) (mul_nonneg hCamb0.le haDN0_nn)) hh_nn
          _ = 2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by ring)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider w h1 h2 h3).2 h).2.1.2.1)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider w h1 h2 h3).2 h).2.1.2.2.1)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider w h1 h2 h3).2 h).2.1.2.2.2)
      j
  -- 3. Derivatives of filtered outputs `(Wf, kf, vf)`
  obtain ⟨hW_dom, _, _, _, _, _, hW_sum⟩ :=
    filtered_cauchy_deriv_bounds Pr ha hν1 hν2 hν0 hP0 hω hωs hrd HR hUopen hUn hRdU hPne
      hFa_dom hball
      (B_Wsup := (C_sup0 + 2 * C_pin0 * C_Fa) * a ^ D_N0 * ‖h‖)
      (B_WE := (C_E0 + 2 * C_pin0 * C_Fa) * a ^ D_N0 * ‖h‖)
      (B_k := 2 * C_pin0 * a ^ D_N0 * ‖h‖)
      (B_v := 2 * C_pin0 * a ^ D_N0 * ‖h‖)
      hBWsup_nn hBWE_nn hBk_nn hBk_nn
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider w h1 h2 h3).2 h).2.2.2.2.1)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider w h1 h2 h3).2 h).2.2.2.2.2)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw
        have hk0 := ((hwider w h1 h2 h3).2 h).2.2.1
        have hw0 : 0 < ‖w‖ := by nlinarith only [hMw, h2, ha1]
        have hPw : 0 < P + ‖w‖ := by linarith only [hP0, hw0]
        have h1d : 1 / (P + ‖w‖) ≤ 1 := (div_le_one hPw).mpr (by linarith only [hP1, hw0])
        calc _ ≤ 2 * C_pin0 * a ^ D_N0 / (P + ‖w‖) * ‖h‖ := hk0
          _ = 2 * C_pin0 * a ^ D_N0 * (1 / (P + ‖w‖)) * ‖h‖ := by ring
          _ ≤ 2 * C_pin0 * a ^ D_N0 * 1 * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1d (mul_nonneg (mul_nonneg zero_le_two hCpin0) haDN0_nn)) hh_nn
          _ = 2 * C_pin0 * a ^ D_N0 * ‖h‖ := by ring)
      (fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hball_w w hw
        have hv0 := ((hwider w h1 h2 h3).2 h).2.2.2.1
        have hw0 : 0 < ‖w‖ := by nlinarith only [hMw, h2, ha1]
        have hPw : 0 < P + ‖w‖ := by linarith only [hP0, hw0]
        have hwd : ‖w‖ / (P + ‖w‖) ≤ 1 := (div_le_one hPw).mpr (by linarith only [hP0])
        calc _ ≤ 2 * C_pin0 * a ^ D_N0 * ‖w‖ / (P + ‖w‖) * ‖h‖ := hv0
          _ = 2 * C_pin0 * a ^ D_N0 * (‖w‖ / (P + ‖w‖)) * ‖h‖ := by ring
          _ ≤ 2 * C_pin0 * a ^ D_N0 * 1 * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hwd (mul_nonneg (mul_nonneg zero_le_two hCpin0) haDN0_nn)) hh_nn
          _ = 2 * C_pin0 * a ^ D_N0 * ‖h‖ := by ring)
      j
  have hzj_pos : 0 < ‖z‖ ^ j := pow_pos hz_pos j
  have hB2_nn : 0 ≤ (C_sup0 + C_E0) * a ^ D_N0 * ‖h‖ :=
    mul_nonneg (mul_nonneg (add_nonneg hCsup0 hCE0) haDN0_nn) hh_nn
  have hB4_nn : 0 ≤ ((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
      2 * C_pin0 + 2 * C_pin0) * a ^ D_N0 * ‖h‖ :=
    mul_nonneg (mul_nonneg (by nlinarith only [hCsup0, hCE0, hCpin0, hCFa0]) haDN0_nn) hh_nn
  refine ⟨⟨?_, hf_dom, ?_, ?_, hf_pin_eq⟩, ⟨?_, hfQ_dom, ?_, ?_, hfQ_pin_eq⟩, ⟨hW_dom, ?_⟩⟩
  · calc ‖iteratedDeriv j (fun w => R w (R10.burnSource ν Pr h)) z‖
        ≤ (j.factorial : ℝ) / rd ^ j * (2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) := by
          linarith only [hf_amb, show (j.factorial : ℝ) * (2 * C_amb0 * a ^ D_N0 *
            ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) / rd ^ j =
            (j.factorial : ℝ) / rd ^ j * (2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) by ring]
      _ ≤ (C_cau * a ^ 2 / ‖z‖ ^ j) * (2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) :=
          mul_le_mul_of_nonneg_right hcau_fac hB1_nn
      _ = (C_cau * (2 * C_amb0)) * (a ^ D_N0 * a ^ 2) * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ := by
          ring
      _ = (C_cau * (2 * C_amb0)) * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ := by
          rw [haDN_split]
      _ ≤ C_N * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2amb haDN_nn) hz_rpow_nn)
              hzj_pos.le) hh_nn
  · refine (hM_mono hf_dom).trans (hf_y0.trans ?_)
    calc (j.factorial : ℝ) * (C_sup0 * a ^ D_N0 * ‖h‖ + C_E0 * a ^ D_N0 * ‖h‖) / rd ^ j
        = (j.factorial : ℝ) / rd ^ j * ((C_sup0 + C_E0) * a ^ D_N0 * ‖h‖) := by ring
      _ ≤ (C_cau * a ^ 2 / ‖z‖ ^ j) * ((C_sup0 + C_E0) * a ^ D_N0 * ‖h‖) :=
          mul_le_mul_of_nonneg_right hcau_fac hB2_nn
      _ = (C_cau * (C_sup0 + C_E0)) * (a ^ D_N0 * a ^ 2) / ‖z‖ ^ j * ‖h‖ := by ring
      _ = (C_cau * (C_sup0 + C_E0)) * a ^ D_N / ‖z‖ ^ j * ‖h‖ := by rw [haDN_split]
      _ ≤ C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy0_le haDN_nn) hzj_pos.le)
            hh_nn
  · calc ‖R10.pinX ha ω P w'
          (iteratedDeriv j (fun w => R w (R10.burnSource ν Pr h)) z)‖
        ≤ (j.factorial : ℝ) / rd ^ j * (C_pin0 * a ^ D_N0 / P * ‖h‖) := by
          linarith only [hf_pin, show (j.factorial : ℝ) * (C_pin0 * a ^ D_N0 / P * ‖h‖) / rd ^ j =
            (j.factorial : ℝ) / rd ^ j * (C_pin0 * a ^ D_N0 / P * ‖h‖) by ring]
      _ ≤ (C_cau * a ^ 2 / ‖z‖ ^ j) * (C_pin0 * a ^ D_N0 / P * ‖h‖) :=
          mul_le_mul_of_nonneg_right hcau_fac hB3_nn
      _ = ((C_cau * C_pin0) * (a ^ D_N0 * a ^ 2) / P) / ‖z‖ ^ j * ‖h‖ := by ring
      _ = ((C_cau * C_pin0) * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ := by rw [haDN_split]
      _ ≤ (C_N * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpin_le haDN_nn) hP0.le)
              hzj_pos.le) hh_nn
  · calc ‖iteratedDeriv j (fun w => R w (Qc (R10.burnSource ν Pr h))) z‖
        ≤ (j.factorial : ℝ) / rd ^ j * (2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) := by
          linarith only [hfQ_amb, show (j.factorial : ℝ) * (2 * C_amb0 * a ^ D_N0 *
            ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) / rd ^ j =
            (j.factorial : ℝ) / rd ^ j * (2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) by ring]
      _ ≤ (C_cau * a ^ 2 / ‖z‖ ^ j) * (2 * C_amb0 * a ^ D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) :=
          mul_le_mul_of_nonneg_right hcau_fac hB1_nn
      _ = (C_cau * (2 * C_amb0)) * (a ^ D_N0 * a ^ 2) * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ := by
          ring
      _ = (C_cau * (2 * C_amb0)) * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ := by
          rw [haDN_split]
      _ ≤ C_N * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2amb haDN_nn) hz_rpow_nn)
              hzj_pos.le) hh_nn
  · refine (hM_mono hfQ_dom).trans (hfQ_y0.trans ?_)
    calc (j.factorial : ℝ) * (C_sup0 * a ^ D_N0 * ‖h‖ + C_E0 * a ^ D_N0 * ‖h‖) / rd ^ j
        = (j.factorial : ℝ) / rd ^ j * ((C_sup0 + C_E0) * a ^ D_N0 * ‖h‖) := by ring
      _ ≤ (C_cau * a ^ 2 / ‖z‖ ^ j) * ((C_sup0 + C_E0) * a ^ D_N0 * ‖h‖) :=
          mul_le_mul_of_nonneg_right hcau_fac hB2_nn
      _ = (C_cau * (C_sup0 + C_E0)) * (a ^ D_N0 * a ^ 2) / ‖z‖ ^ j * ‖h‖ := by ring
      _ = (C_cau * (C_sup0 + C_E0)) * a ^ D_N / ‖z‖ ^ j * ‖h‖ := by rw [haDN_split]
      _ ≤ C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy0_le haDN_nn) hzj_pos.le)
            hh_nn
  · calc ‖R10.pinX ha ω P w'
          (iteratedDeriv j (fun w => R w (Qc (R10.burnSource ν Pr h))) z)‖
        ≤ (j.factorial : ℝ) / rd ^ j * (C_pin0 * a ^ D_N0 / P * ‖h‖) := by
          linarith only [hfQ_pin, show (j.factorial : ℝ) * (C_pin0 * a ^ D_N0 / P * ‖h‖) / rd ^ j =
            (j.factorial : ℝ) / rd ^ j * (C_pin0 * a ^ D_N0 / P * ‖h‖) by ring]
      _ ≤ (C_cau * a ^ 2 / ‖z‖ ^ j) * (C_pin0 * a ^ D_N0 / P * ‖h‖) :=
          mul_le_mul_of_nonneg_right hcau_fac hB3_nn
      _ = ((C_cau * C_pin0) * (a ^ D_N0 * a ^ 2) / P) / ‖z‖ ^ j * ‖h‖ := by ring
      _ = ((C_cau * C_pin0) * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ := by rw [haDN_split]
      _ ≤ (C_N * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpin_le haDN_nn) hP0.le)
              hzj_pos.le) hh_nn
  · have hM_W : R10.y0Norm ha Pr P M
        (iteratedDeriv j (fun w => R10.filterW ha ω P w' Fa w
          (R w (Qc (R10.burnSource ν Pr h)))) z) ≤
        R10.y0Norm ha Pr P M₁
        (iteratedDeriv j (fun w => R10.filterW ha ω P w' Fa w
          (R w (Qc (R10.burnSource ν Pr h)))) z) := hM_mono hW_dom
    have hW_step : R10.y0Norm ha Pr P M
        (iteratedDeriv j (fun w => R10.filterW ha ω P w' Fa w
          (R w (Qc (R10.burnSource ν Pr h)))) z) +
        ‖iteratedDeriv j (fun w => R10.filterK ha ω P w' w
          (R w (Qc (R10.burnSource ν Pr h)))) z‖ +
        ‖iteratedDeriv j (fun w => R10.filterV ha ω P w' w
          (R w (Qc (R10.burnSource ν Pr h)))) z‖ ≤
        (j.factorial : ℝ) / rd ^ j *
          (((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
            2 * C_pin0 + 2 * C_pin0) * a ^ D_N0 * ‖h‖) := by
      have heq : (j.factorial : ℝ) *
          ((C_sup0 + 2 * C_pin0 * C_Fa) * a ^ D_N0 * ‖h‖ +
            (C_E0 + 2 * C_pin0 * C_Fa) * a ^ D_N0 * ‖h‖ +
            2 * C_pin0 * a ^ D_N0 * ‖h‖ + 2 * C_pin0 * a ^ D_N0 * ‖h‖) / rd ^ j =
          (j.factorial : ℝ) / rd ^ j *
            (((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
              2 * C_pin0 + 2 * C_pin0) * a ^ D_N0 * ‖h‖) := by ring
      linarith only [hM_W, hW_sum, heq]
    refine hW_step.trans ?_
    calc (j.factorial : ℝ) / rd ^ j *
          (((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
            2 * C_pin0 + 2 * C_pin0) * a ^ D_N0 * ‖h‖)
        ≤ (C_cau * a ^ 2 / ‖z‖ ^ j) *
            (((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
              2 * C_pin0 + 2 * C_pin0) * a ^ D_N0 * ‖h‖) :=
          mul_le_mul_of_nonneg_right hcau_fac hB4_nn
      _ = (C_cau * ((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
            2 * C_pin0 + 2 * C_pin0)) * (a ^ D_N0 * a ^ 2) / ‖z‖ ^ j * ‖h‖ := by ring
      _ = (C_cau * ((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
            2 * C_pin0 + 2 * C_pin0)) * a ^ D_N / ‖z‖ ^ j * ‖h‖ := by rw [haDN_split]
      _ ≤ C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfilt_sum_le haDN_nn) hzj_pos.le)
            hh_nn

/-- Opaque bundle of `β`-independent constants for `burntransitionv4_rows_family`. -/
private structure BurnTransRowsConsts where
  M_w : ℝ
  B : ℝ
  c_d : ℝ
  C_cau : ℝ
  C_N0 : ℝ
  C_N : ℝ
  D_N0 : ℝ
  D_N : ℝ

set_option maxHeartbeats 4000000 in
/-- **Theorem `burntransitionv4:rows` (paper lines 13381–13434)** for the constructed family
(`hF : ColdFamily K K'`):
for fixed `ν ∈ [1/2, 1)`, `0 < c_strip ≤ 1/32`, `0 < A_*`, `0 < ρ ≤ 1/32`, `0 ≤ M`, and pin
test function `ω`, there exist `B ≥ 1`, `C_N > 0`, `D_N ≥ 0`, and `β₀` such that for all
`β ≥ β₀`, on the target transition band `Re z ≥ -(c_strip / 2) a`, `B a ≤ |z| ≤ A_* a²`,
for EVERY `j ∈ {0, 1, 2}` (with ONE single polynomial `C_N a^{D_N}`) and every `h ∈ X`:
- BOTH `f(w) = R w (C_r h)` and `fQ(w) = R w (Q_c (C_r h))` obey:
  * `‖∂_z^j f(z)‖_{X²} ≤ C_N a^{D_N} |z|^{-1/2} / |z|^j · ‖h‖`,
  * `∂_z^j f(z) ∈ pairFormDomain ha`,
  * `‖∂_z^j f(z)‖_{Y₀} ≤ C_N a^{D_N} / |z|^j · ‖h‖`,
  * `|ℓ (∂_z^j f(z))| ≤ (C_N a^{D_N} / P) / |z|^j · ‖h‖`, and
  * `ℓ (∂_z^j f(z)) = ∂_z^j (ℓ ∘ f)(z)`;
- and the filtered row `(W_z, k_z, v_z)` (with `Q_c` applied inside `R(z)`) obeys:
  * `∂_z^j W_z ∈ pairFormDomain ha` and
  * `‖∂_z^j W_z‖_{Y₀} + |∂_z^j k_z| + |∂_z^j v_z| ≤ C_N a^{D_N} / |z|^j · ‖h‖`. -/
theorem burntransitionv4_rows_family (hF : ColdFamily K K') {ν c_strip Astar ρ M : ℝ}
    {ω : ℝ → ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hc_pos : 0 < c_strip)
    (hc_le : c_strip ≤ 1 / 32) (hAstar : 0 < Astar) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (_hM : 0 ≤ M) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ B C_N D_N β₀ : ℝ,
      1 ≤ B ∧ 0 < C_N ∧ 0 ≤ D_N ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (Ps : ℝ) (_ : 0 < Ps)
          (projS projA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
          let projC := rieszP R 0 (ρ * a)
          let Qc := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          DifferentiableOn ℂ R (nonEig 𝓛) ∧
          IsOpen (nonEig 𝓛) ∧
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          Ps / 2 ≤ P ∧ P ≤ 2 * Ps ∧
          sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
          projC = projS + projA ∧
          Module.finrank ℂ (LinearMap.range (projS :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          Module.finrank ℂ (LinearMap.range (projA :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          R10.y0Norm ha Pr P M Fa ≤ C_N * a ^ D_N * P ∧
          -- Target transition band `Re z ≥ -(c_strip / 2) a`, `B a ≤ |z| ≤ Astar a²`
          ∀ z : ℂ, -(c_strip / 2 * a) ≤ z.re → B * a ≤ ‖z‖ → ‖z‖ ≤ Astar * a ^ 2 →
            z ∈ nonEig 𝓛 ∧
            R z * Qc = R z + cauchyRes R 0 (ρ * a) z ∧
            ∀ (j : ℕ), j ≤ 2 → ∀ h : Lp ℂ 2 (ouMeasure a),
              let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R w (R10.burnSource ν Pr h)
              let fQ : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R w (Qc (R10.burnSource ν Pr h))
              let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (fQ w)
              let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (fQ w)
              let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (fQ w)
              -- Derivatives of `R(·) C_r h` (without `Q_c`)
              (‖iteratedDeriv j f z‖ ≤
                C_N * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ ∧
               R10.pairFormDomain ha (iteratedDeriv j f z) ∧
               R10.y0Norm ha Pr P M (iteratedDeriv j f z) ≤
                C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖ ∧
               ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z)‖ ≤
                (C_N * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ ∧
               R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z) =
                iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (f w)) z) ∧
              -- Derivatives of `R(·) Q_c C_r h` (with `Q_c`)
              (‖iteratedDeriv j fQ z‖ ≤
                C_N * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ ∧
               R10.pairFormDomain ha (iteratedDeriv j fQ z) ∧
               R10.y0Norm ha Pr P M (iteratedDeriv j fQ z) ≤
                C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖ ∧
               ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j fQ z)‖ ≤
                (C_N * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ ∧
               R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j fQ z) =
                iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (fQ w)) z) ∧
              -- Derivatives of filtered outputs `(W_z, k_z, v_z)`
              (R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
               R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) +
                  ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                C_N * a ^ D_N / ‖z‖ ^ j * ‖h‖) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨M₁, hM₁def⟩ : ∃ x : ℝ, x = max M 1 := ⟨_, rfl⟩
  have hM₁_ge1 : 1 ≤ M₁ := by rw [hM₁def]; exact le_max_right M 1
  have hM_le_M₁ : M ≤ M₁ := by rw [hM₁def]; exact le_max_left M 1
  -- Gather the four upstream family theorems
  obtain ⟨M_sc, β_sc, C_sc, hMsc_576, hC_sc0, hsc_fam⟩ :=
    burntransitionv4_scalar_family hF hν1 hν2 hc_pos hc_le (Astar := 2 * Astar) (M := M₁ + 1)
      (by linarith) (by linarith)
  obtain ⟨M_tr, β_tr, _, C_inv, hMtr_pos, _, hC_inv0, htr_fam⟩ :=
    TransRedW.transv4_family_strip hF hν1 hν2 hc_pos (by linarith) (C₀ := 4 * Astar + 1)
      (by linarith)
  obtain ⟨C_amb_low, C_mix_low, D_mix_low, C_pin_low, _, _,
      hCamb_low0, hCmix_low0, hDmix_low0, hCpin_low0, _, _, β_low, hlow_fam⟩ :=
    burnlowv4_theorem_family hF hν1 hν2 hρ0 hρ1 (M := M₁) (by linarith) hω hωs hd₀
  obtain ⟨C_Fa, C_pin_c, β_ref, hCFa0, hCpinc0, href_fam⟩ :=
    refCol_y0_pin_family hF hν1 hν2.le hM₁_ge1 hω hωs hd₀
  -- Bundle opaque β-independent constants
  obtain ⟨Cp_c, hCp_c⟩ : ∃ x : ℝ, x = 2 * C_inv * C_sc := ⟨_, rfl⟩
  obtain ⟨C_amb0, hCamb0⟩ : ∃ x : ℝ,
      x = max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) + 2 * ρ * C_amb_low := ⟨_, rfl⟩
  obtain ⟨C_sup0, hCsup0⟩ : ∃ x : ℝ,
      x = (2 * C_sc + C_sc * Cp_c) + C_mix_low := ⟨_, rfl⟩
  obtain ⟨C_E0, hCE0⟩ : ∃ x : ℝ,
      x = (16 + C_sc * Cp_c) + C_mix_low := ⟨_, rfl⟩
  obtain ⟨C_pin0, hCpin0⟩ : ∃ x : ℝ,
      x = C_pin_c * (2 * C_sc + C_sc * Cp_c) + C_pin_low := ⟨_, rfl⟩
  obtain ⟨C_filt0, hCfilt0⟩ : ∃ x : ℝ,
      x = (C_sup0 + C_E0) + 2 * C_pin0 * (C_Fa + 2) := ⟨_, rfl⟩
  obtain ⟨cs, hcsMw, hcsB, hcscd, hcscau, hcsN0, hcsN, hcsD0, hcsD⟩ : ∃ cs : BurnTransRowsConsts,
      cs.M_w = max M_sc (M_tr + 2) ∧
      cs.B = 2 * max M_sc (M_tr + 2) + 4 ∧
      cs.c_d = min (c_strip / 4) (min 1 Astar) ∧
      cs.C_cau = 2 * (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2 ∧
      cs.C_N0 = max (max (max C_amb0 (C_sup0 + C_E0)) (max C_pin0 C_filt0)) C_Fa ∧
      cs.C_N = 4 * (2 * (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2) *
        max (max (max C_amb0 (C_sup0 + C_E0)) (max C_pin0 C_filt0)) C_Fa ∧
      cs.D_N0 = max D_mix_low 8 ∧
      cs.D_N = max D_mix_low 8 + 2 :=
    ⟨⟨max M_sc (M_tr + 2),
      2 * max M_sc (M_tr + 2) + 4,
      min (c_strip / 4) (min 1 Astar),
      2 * (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2,
      max (max (max C_amb0 (C_sup0 + C_E0)) (max C_pin0 C_filt0)) C_Fa,
      4 * (2 * (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2) *
        max (max (max C_amb0 (C_sup0 + C_E0)) (max C_pin0 C_filt0)) C_Fa,
      max D_mix_low 8,
      max D_mix_low 8 + 2⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCp_c0 : 0 ≤ Cp_c := by rw [hCp_c]; positivity
  have hCamb0_pos : 0 < C_amb0 := by
    rw [hCamb0]
    have h1 : (16 : ℝ) ≤ max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) :=
      (by nlinarith only [hC_sc0, hCp_c0] : (16 : ℝ) ≤ 16 + C_sc * Cp_c).trans (le_max_left _ _)
    have h2 : 0 ≤ 2 * ρ * C_amb_low := by positivity
    linarith only [h1, h2]
  have hCsup0_nn : 0 ≤ C_sup0 := by rw [hCsup0]; positivity
  have hCE0_nn : 0 ≤ C_E0 := by rw [hCE0]; positivity
  have hCpin0_nn : 0 ≤ C_pin0 := by rw [hCpin0]; positivity
  have hCfilt0_nn : 0 ≤ C_filt0 := by rw [hCfilt0]; positivity
  have hMw_ge576 : 576 ≤ cs.M_w := by rw [hcsMw]; exact hMsc_576.trans (le_max_left _ _)
  have hMw_geMsc : M_sc ≤ cs.M_w := by rw [hcsMw]; exact le_max_left _ _
  have hMw_geMtr : M_tr + 2 ≤ cs.M_w := by rw [hcsMw]; exact le_max_right _ _
  have hB_eq : cs.B = 2 * cs.M_w + 4 := by rw [hcsB, hcsMw]
  have hB_ge1 : 1 ≤ cs.B := by linarith only [hB_eq, hMw_ge576]
  have hcd_pos : 0 < cs.c_d := by
    rw [hcscd]; exact lt_min (by positivity) (lt_min one_pos hAstar)
  have hCcau_ge2 : 2 ≤ cs.C_cau := by
    rw [hcscau]
    have h1 : (1 : ℝ) ≤ (max 1 (Astar / min (c_strip / 4) (min 1 Astar))) ^ 2 :=
      one_le_pow₀ (le_max_left _ _)
    linarith only [h1]
  have hCN0_pos : 0 < cs.C_N0 := by
    rw [hcsN0]
    exact lt_of_lt_of_le hCamb0_pos
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hCN_eq : cs.C_N = 4 * cs.C_cau * cs.C_N0 := by rw [hcsN, hcscau, hcsN0]
  have hCN_pos : 0 < cs.C_N := by rw [hCN_eq]; nlinarith only [hCcau_ge2, hCN0_pos]
  have hDN0_ge8 : 8 ≤ cs.D_N0 := by rw [hcsD0]; exact le_max_right _ _
  have hDN_eq : cs.D_N = cs.D_N0 + 2 := by rw [hcsD, hcsD0]
  have hDN_nn : 0 ≤ cs.D_N := by linarith only [hDN_eq, hDN0_ge8]
  have hCamb0_le : C_amb0 ≤ cs.C_N0 := by
    rw [hcsN0]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCy0_le : C_sup0 + C_E0 ≤ cs.C_N0 := by
    rw [hcsN0]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCpin0_le : C_pin0 ≤ cs.C_N0 := by
    rw [hcsN0]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCfilt0_le : C_filt0 ≤ cs.C_N0 := by
    rw [hcsN0]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCFa_le : C_Fa ≤ cs.C_N0 := by rw [hcsN0]; exact le_max_right _ _
  refine ⟨cs.B, cs.C_N, cs.D_N, max (max β_sc β_tr) (max β_low β_ref),
    hB_ge1, hCN_pos, hDN_nn, fun β hβ => ?_⟩
  have hβ_sc : β_sc ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_tr : β_tr ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_low : β_low ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ_ref : β_ref ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  -- Instantiate all four upstream family results at `β`
  obtain ⟨ha, Pr_sc, Γ_sc, Φ_sc, Ps_sc, hPs_sc0, hPE_sc, hPμ_sc, _, hPF_sc,
    HΓ_sc, HΦ_sc, ⟨ξm_sc, hξm_sc, hmax_sc, hPs_sc_def⟩, hsc_at⟩ := hsc_fam β hβ_sc
  obtain ⟨_, Pr_tr, Γ_tr, Φ_tr, Ps_tr, hPs_tr0, hPE_tr, hPμ_tr, _, hPF_tr,
    HΓ_tr, HΦ_tr, ⟨ξm_tr, hξm_tr, hmax_tr, hPs_tr_def⟩, _, htr_at⟩ := htr_fam β hβ_tr
  obtain ⟨_, Pr_low, R_low, _, _, projS_low, projA_low, hPE_low, hPμ_low, hPF_low, HR_low,
    hS_low, _, _, _, hP_split_low, hrankS_low, hrankA_low, _, _, _, _, _, _, _,
    _, _, hcontour_low, _, _, _⟩ := hlow_fam β hβ_low
  obtain ⟨_, Ps, hPs0, ⟨ξm, hξm, hmax, hPs_def⟩,
    ha5e4, hP16, hPs16, hP_le_2Ps, hPs_le_2P, ha_le_P, _,
    hstrip_sub, hpin_nz, _, hpin_in, hpin_c_le, hFa_dom, hFa_y0_fn⟩ := href_fam β hβ_ref
  -- Unify maximizer scale `Ps_sc = Ps`
  have hPs_sc_eq : Ps_sc = Ps := by
    have heq : asmW K K' β ν y ξm_sc = asmW K K' β ν y ξm :=
      le_antisymm (hmax ξm_sc hξm_sc) (hmax_sc ξm hξm)
    rw [hPs_sc_def, hPs_def]; unfold asmP; rw [heq]
  have hstrip_sub_sc : R10.obsStrip P M₁ ⊆ R10.obsStrip Ps_sc (M₁ + 1) := by
    rw [hPs_sc_eq]; exact hstrip_sub
  -- Canonical coupled operator `𝓛` and resolvent `R` built on `Pr_sc`
  let 𝓛 := coupledLin ha hν1 hν2.le Pr_sc.Vm Pr_sc.Bm (Pr_sc.Cm hν0) (Pr_sc.Rm hν0)
  obtain ⟨R, HR, hRd, hRo, _⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr_sc.Vm Pr_sc.Bm (Pr_sc.Cm hν0) (Pr_sc.Rm hν0)
  have hPμ_sc' : Pr_sc.μ = mMu K ν a y.2.2.1 := hPμ_sc
  have hPE_tr_eq : Pr_tr.E = Pr_sc.E := hPE_tr.trans hPE_sc.symm
  have hPμ_tr_eq : Pr_tr.μ = Pr_sc.μ := hPμ_tr.trans hPμ_sc'.symm
  have hPF_tr_eq : Pr_tr.F = Pr_sc.F := funext fun x => (hPF_tr x).trans (hPF_sc x).symm
  have hV_tr_eq : Pr_tr.Vm.f = Pr_sc.Vm.f := funext fun x => by
    show Pr_tr.μ - Pr_tr.E x = Pr_sc.μ - Pr_sc.E x; rw [hPE_tr_eq, hPμ_tr_eq]
  have hPE_low_eq : Pr_low.E = Pr_sc.E := hPE_low.trans hPE_sc.symm
  have hPμ_low_eq : Pr_low.μ = Pr_sc.μ := hPμ_low.trans hPμ_sc'.symm
  have hPF_low_eq : Pr_low.F = Pr_sc.F := funext fun x => (hPF_low x).trans (hPF_sc x).symm
  obtain ⟨_, hΦ_tr_eq⟩ := common_resolvent_eq ha hν1 hν2.le hV_tr_eq HΦ_tr HΦ_sc
  obtain ⟨h𝓛_low, hR_low_eq⟩ :=
    coupled_resolvent_eq ha hν1 hν2.le hν0 hPE_low_eq hPμ_low_eq hPF_low_eq HR_low HR
  have hS_sub : sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 := fun w hw => by
    have := hS_low hw; rwa [h𝓛_low] at this
  have hρa_pos : 0 < ρ * a := mul_pos hρ0 ha
  let projC := rieszP R 0 (ρ * a)
  let Qc := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
  have hriesz_eq : rieszP R 0 (ρ * a) = rieszP R_low 0 (ρ * a) := by
    unfold rieszP cInt
    congr 1
    refine circleIntegral.integral_congr hρa_pos.le fun w hw => ?_
    rw [hR_low_eq w (hS_sub hw)]
  have hP_split : projC = projS_low + projA_low := hriesz_eq.trans hP_split_low
  -- Elementary scale facts
  have ha1 : 1 ≤ a := by linarith only [ha5e4]
  have hP0 : 0 < P := by linarith only [hP16]
  have hP1 : 1 ≤ P := by linarith only [hP16]
  have hPs_half : Ps / 2 ≤ P := by linarith only [hPs_le_2P]
  -- Powers of `a`
  have ha1_le_aDN0 : (1 : ℝ) ≤ a ^ cs.D_N0 := Real.one_le_rpow ha1 (by linarith only [hDN0_ge8])
  have ha1_le_aDN : (1 : ℝ) ≤ a ^ cs.D_N := Real.one_le_rpow ha1 hDN_nn
  have ha3_le_DN0 : a ^ 3 ≤ a ^ cs.D_N0 := by
    calc a ^ 3 = a ^ (3 : ℝ) := (Real.rpow_natCast a 3).symm
      _ ≤ a ^ cs.D_N0 := Real.rpow_le_rpow_of_exponent_le ha1 (by linarith only [hDN0_ge8])
  have ha8_nat : a ^ 8 = a ^ (8 : ℝ) := (Real.rpow_natCast a 8).symm
  have ha8_le_DN0 : a ^ (8 : ℝ) ≤ a ^ cs.D_N0 :=
    Real.rpow_le_rpow_of_exponent_le ha1 hDN0_ge8
  have haDmix_le_DN0 : a ^ D_mix_low ≤ a ^ cs.D_N0 :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hcsD0]; exact le_max_left _ _)
  have haDN_split : a ^ cs.D_N0 * a ^ 2 = a ^ cs.D_N := by
    rw [hDN_eq, Real.rpow_add ha, Real.rpow_two]
  -- Monotonicity of `y0Norm` from `M` to `M₁`
  have hM_mono : ∀ {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)},
      R10.pairFormDomain ha U → R10.y0Norm ha Pr_sc P M U ≤ R10.y0Norm ha Pr_sc P M₁ U := by
    intro U hU
    unfold R10.y0Norm
    have h1 := R10.stripSup_le (R10.stripSup_nonneg ha P M₁ U) fun x hx =>
      ⟨R10.norm_ouRep_fst_le_stripSup hP0 hU (R10.obsStrip_mono hP1 hM_le_M₁ hx),
       R10.norm_ouRep_snd_le_stripSup hP0 hU (R10.obsStrip_mono hP1 hM_le_M₁ hx)⟩
    linarith only [h1]
  have hFa_y0_M1 : R10.y0Norm ha Pr_sc P M₁ Fa ≤ C_Fa * P := hFa_y0_fn Pr_sc hPE_sc
  have hFa_y0_M : R10.y0Norm ha Pr_sc P M Fa ≤ cs.C_N * a ^ cs.D_N * P := by
    have hCFa_le_CN : C_Fa ≤ cs.C_N := by
      have h1 : cs.C_N0 ≤ cs.C_N := by rw [hCN_eq]; nlinarith only [hCcau_ge2, hCN0_pos]
      exact hCFa_le.trans h1
    calc R10.y0Norm ha Pr_sc P M Fa ≤ R10.y0Norm ha Pr_sc P M₁ Fa := hM_mono hFa_dom
      _ ≤ C_Fa * P := hFa_y0_M1
      _ = C_Fa * 1 * P := by ring
      _ ≤ cs.C_N * a ^ cs.D_N * P :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hCFa_le_CN ha1_le_aDN zero_le_one hCN_pos.le) hP0.le
  -- Transfer low contour bounds to `Pr_sc` and `R`
  have hcontour_M1 : ∀ w ∈ sphere (0 : ℂ) (ρ * a), ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖R w (R10.burnSource ν Pr_sc h)‖ ≤ C_amb_low * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
      R10.stripSup ha P M₁ (R w (R10.burnSource ν Pr_sc h)) ≤ C_mix_low * a ^ D_mix_low * ‖h‖ ∧
      a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R w (R10.burnSource ν Pr_sc h)).1‖ ≤ C_mix_low * a ^ D_mix_low * ‖h‖ ∧
      ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w (R10.burnSource ν Pr_sc h))‖ ≤
        C_pin_low * a ^ D_mix_low / P * ‖h‖ := by
    intro w hw h
    obtain ⟨h1, _, h3, h4⟩ := hcontour_low w hw h
    have hsrc : R10.burnSource ν Pr_low h = R10.burnSource ν Pr_sc h := by
      unfold R10.burnSource; rw [profile_SE_eq hPE_low_eq]
    have hRw : R_low w (R10.burnSource ν Pr_low h) = R w (R10.burnSource ν Pr_sc h) := by
      rw [hsrc, hR_low_eq w (hS_sub hw)]
    rw [hRw] at h1 h3 h4
    have hSE_eq : (Pr_low.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr_sc.SE.op :=
      profile_SE_eq hPE_low_eq
    have hy0_eq : R10.y0Norm ha Pr_low P M₁ (R w (R10.burnSource ν Pr_sc h)) =
        R10.y0Norm ha Pr_sc P M₁ (R w (R10.burnSource ν Pr_sc h)) := by
      unfold R10.y0Norm; rw [hSE_eq]
    rw [hy0_eq] at h3
    unfold R10.y0Norm at h3
    have hs_nn := R10.stripSup_nonneg ha P M₁ (R w (R10.burnSource ν Pr_sc h))
    have hE_nn : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R w (R10.burnSource ν Pr_sc h)).1‖ :=
      mul_nonneg (Real.rpow_nonneg ha.le _) (norm_nonneg _)
    exact ⟨h1, by linarith only [h3, hE_nn], by linarith only [h3, hs_nn], h4⟩
  -- Core pointwise bounds on the wider band `Re z ≥ -c_strip a`, `M_w a ≤ ‖z‖ ≤ 4 Astar a²`
  have hwider_core : ∀ z : ℂ, -(c_strip * a) ≤ z.re → cs.M_w * a ≤ ‖z‖ →
      ‖z‖ ≤ 4 * Astar * a ^ 2 →
      z ∈ nonEig 𝓛 ∧
      R z * Qc = R z + cauchyRes R 0 (ρ * a) z ∧
      ∀ h : Lp ℂ 2 (ouMeasure a),
        let U := R z (R10.burnSource ν Pr_sc h)
        let UQ := R z (Qc (R10.burnSource ν Pr_sc h))
        let kf := R10.filterK ha ω P (asmW' K K' β ν y) z UQ
        let Wf := R10.filterW ha ω P (asmW' K K' β ν y) Fa z UQ
        let vf := R10.filterV ha ω P (asmW' K K' β ν y) z UQ
        (‖U‖ ≤ C_amb0 * a ^ cs.D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
         R10.pairFormDomain ha U ∧
         R10.stripSup ha P M₁ U ≤ C_sup0 * a ^ cs.D_N0 * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) *
           ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖ ≤
             C_E0 * a ^ cs.D_N0 * ‖h‖ ∧
         ‖R10.pinX ha ω P (asmW' K K' β ν y) U‖ ≤ C_pin0 * a ^ cs.D_N0 / P * ‖h‖) ∧
        (‖UQ‖ ≤ C_amb0 * a ^ cs.D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
         R10.pairFormDomain ha UQ ∧
         R10.stripSup ha P M₁ UQ ≤ C_sup0 * a ^ cs.D_N0 * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) *
           ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) UQ.1‖ ≤
             C_E0 * a ^ cs.D_N0 * ‖h‖ ∧
         ‖R10.pinX ha ω P (asmW' K K' β ν y) UQ‖ ≤ C_pin0 * a ^ cs.D_N0 / P * ‖h‖) ∧
        (‖kf‖ ≤ 2 * C_pin0 * a ^ cs.D_N0 / (P + ‖z‖) * ‖h‖ ∧
         ‖vf‖ ≤ 2 * C_pin0 * a ^ cs.D_N0 * ‖z‖ / (P + ‖z‖) * ‖h‖ ∧
         R10.stripSup ha P M₁ Wf ≤ (C_sup0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N0 * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) *
           ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Wf.1‖ ≤
             (C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N0 * ‖h‖) := by
    intro z hre hzlo hzhi
    have hz_ge_Msc : M_sc * a ≤ ‖z‖ :=
      (mul_le_mul_of_nonneg_right hMw_geMsc ha.le).trans hzlo
    have hz_le_2A' : ‖z‖ ≤ 2 * (2 * Astar) * a ^ 2 := by linarith only [hzhi]
    have hz_pos : 0 < ‖z‖ := by nlinarith only [hMw_ge576, hzlo, ha1]
    have ha_le_z : a ≤ ‖z‖ := by nlinarith only [hMw_ge576, hzlo, ha1]
    have h2ρa_le : 2 * (ρ * a) ≤ ‖z‖ := by nlinarith only [hρ1, ha_le_z, ha1]
    have hza_lo : M_tr * a ≤ ‖z - (a : ℂ)‖ := by
      have htri := norm_sub_norm_le z (a : ℂ)
      have haC : ‖(a : ℂ)‖ = a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      rw [haC] at htri
      have h1 : (M_tr + 2) * a ≤ ‖z‖ :=
        (mul_le_mul_of_nonneg_right hMw_geMtr ha.le).trans hzlo
      linarith only [htri, h1, ha]
    have hza_hi : ‖z - (a : ℂ)‖ ≤ (4 * Astar + 1) * a ^ 2 := by
      have htri := norm_sub_le z (a : ℂ)
      have haC : ‖(a : ℂ)‖ = a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      rw [haC] at htri
      have ha_a2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      nlinarith only [htri, hzhi, ha_a2]
    obtain ⟨hΓ, hzΓ, hzΦ, hB_norm, hbr, hΦE, hEΦE, ⟨hHS1, hΦr_hs⟩, ⟨hHS2, hEΦr_hs⟩,
      hlocE, hlocr, hfb⟩ := hsc_at z hre hz_ge_Msc hz_le_2A'
    obtain ⟨_, _, _, huS_conj, huS_tr, hinvS_conj1, hinvS_conj2⟩ :=
      htr_at z hre hza_lo hza_hi
    -- Transfer Schur invertibility & inverse bound from `(Pr_tr, Γ_tr, Φ_tr)` to `(Pr_sc, Γ_sc, Φ_sc)`
    have hΓ_eq : Γ_tr z = Γ_sc z := thermal_resolvent_eq ha HΓ_tr HΓ_sc hzΓ
    have hΦ_eq : Φ_tr z = Φ_sc z := hΦ_tr_eq z hzΦ
    have hschur_eq : schurOp (Pr_tr.Sr hν0) Pr_tr.ME (Γ_tr z) (Φ_tr z) =
        schurOp (Pr_sc.Sr hν0) Pr_sc.ME (Γ_sc z) (Φ_sc z) := by
      have hME_eq : (Pr_tr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr_sc.ME.op :=
        mult_op_eq hPE_tr_eq
      unfold schurOp
      rw [profile_Sr_eq hν0 hPF_tr_eq, hME_eq, hΓ_eq, hΦ_eq]
    have huS : IsUnit (1 - schurOp (Pr_sc.Sr hν0) Pr_sc.ME (Γ_sc z) (Φ_sc z)) := by
      rwa [← hschur_eq]
    have hinvS : ‖Ring.inverse (1 - schurOp (Pr_sc.Sr hν0) Pr_sc.ME (Γ_sc z) (Φ_sc z))‖ ≤
        C_inv * a ^ 2 := by
      rw [← hschur_eq]
      exact (norm_ring_inverse_conjU (gaugeU (a := a) (c₀ := innerC0) hPs_tr0).symm _ huS_conj).trans
        (hinvS_conj1.trans hinvS_conj2)
    -- `z ∈ nonEig 𝓛` from `IsUnit (1 - S_z)`
    have hzL : z ∈ nonEig 𝓛 := by
      intro w hw
      by_contra hw0
      obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2.le Pr_sc.Vm Pr_sc.Bm
        (Pr_sc.Cm hν0) (Pr_sc.Rm hν0) (Pr_sc.Sr hν0) Pr_sc.ME (Pr_sc.hβ hν0) (Pr_sc.hγ hν0)
        (Pr_sc.hρ hν0) z (Γ_sc z) (Φ_sc z) (HΓ_sc.mem z hzΓ) (HΓ_sc.right z hzΓ)
        (HΓ_sc.left z hzΓ) (HΦ_sc.mem z hzΦ) (HΦ_sc.right z hzΦ) hzΦ).mp ⟨w, hw0, hw⟩
      apply hg0
      apply (ContinuousLinearMap.isUnit_iff_bijective.mp huS).1
      simp only [sub_apply, one_apply_eq_self, hSg, sub_self, map_zero]
    have hz_out : ρ * a < dist z 0 := by rw [dist_zero_right]; linarith only [h2ρa_le, hρa_pos]
    have hQc_eq : R z * Qc = R z + cauchyRes R 0 (ρ * a) z :=
      resolvent_mul_one_sub_rieszP_out HR hρa_pos hS_sub (hRd.continuousOn.mono hS_sub) hz_out hzL
    refine ⟨hzL, hQc_eq, fun h => ?_⟩
    -- 1. Unsubtracted burning row via `burninter_point_at`
    have hΦr_op : ‖(Φ_sc z).comp ((Pr_sc.Sr hν0).op :
        Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ C_sc * a ^ 3 / Real.sqrt ‖z‖ :=
      (hHS1.norm_le).trans hΦr_hs
    have hEΦr_op : ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
        ((Φ_sc z).comp ((Pr_sc.Sr hν0).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ C_sc * a ^ 3 :=
      (hHS2.norm_le).trans hEΦr_hs
    have hlocE_P : ∀ h' : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip P M₁,
        ‖ouRep ha (Φ_sc z ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) x‖ +
        ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr_sc.μ
          (Φ_sc z ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h'))) x‖ ≤
          C_sc * a ^ 3 * ‖h'‖ := fun h' x hx => hlocE h' x (hstrip_sub_sc hx)
    have hlocr_P : ∀ h' : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip P M₁,
        ‖ouRep ha (Φ_sc z (((Pr_sc.Sr hν0).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) x‖ +
        ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr_sc.μ
          (Φ_sc z (((Pr_sc.Sr hν0).op :
            Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h'))) x‖ ≤
          C_sc * a ^ 3 * ‖h'‖ := fun h' x hx => hlocr h' x (hstrip_sub_sc hx)
    obtain ⟨hU_amb0, hU_dom, hU_sup0, hU_E0⟩ :=
      burninter_point_at Pr_sc ha1 hν1 hν2.le hν0 hΓ HΓ_sc HΦ_sc HR hzΓ hzΦ hzL huS hbr
        (by norm_num) hB_norm (by positivity) hinvS (by norm_num) hΦE hEΦE
        (by positivity) hΦr_op (by positivity) hEΦr_op
        (by positivity) hlocE_P (by positivity) hlocr_P (by positivity) hfb h
    -- Simplify polynomial powers `a³`, `a⁸` ≤ `a^{D_N0}`
    have hCp_eq : 2 * (C_inv * a ^ 2) * (C_sc * a ^ 3) = Cp_c * a ^ 5 := by rw [hCp_c]; ring
    have ha8_prod : C_sc * a ^ 3 * (Cp_c * a ^ 5) = C_sc * Cp_c * a ^ (8 : ℝ) := by
      rw [← ha8_nat]; ring
    have hU_amb_le : max (16 + C_sc * a ^ 3 * (2 * (C_inv * a ^ 2) * (C_sc * a ^ 3)))
        (7 / 2 * (2 * 16 + C_sc * a ^ 3 * (2 * (C_inv * a ^ 2) * (C_sc * a ^ 3)))) ≤
        max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) * a ^ cs.D_N0 := by
      rw [hCp_eq, ha8_prod]
      have h1 : 16 + C_sc * Cp_c * a ^ (8 : ℝ) ≤ (16 + C_sc * Cp_c) * a ^ cs.D_N0 := by
        have h1a : C_sc * Cp_c * a ^ (8 : ℝ) ≤ C_sc * Cp_c * a ^ cs.D_N0 :=
          mul_le_mul_of_nonneg_left ha8_le_DN0 (by positivity)
        nlinarith only [ha1_le_aDN0, h1a]
      have h2 : 7 / 2 * (2 * 16 + C_sc * Cp_c * a ^ (8 : ℝ)) ≤
          (7 / 2) * (32 + C_sc * Cp_c) * a ^ cs.D_N0 := by
        have h2a : C_sc * Cp_c * a ^ (8 : ℝ) ≤ C_sc * Cp_c * a ^ cs.D_N0 :=
          mul_le_mul_of_nonneg_left ha8_le_DN0 (by positivity)
        nlinarith only [ha1_le_aDN0, h2a]
      exact max_le
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hU_amb : ‖R z (R10.burnSource ν Pr_sc h)‖ ≤
        max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) * a ^ cs.D_N0 *
          ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
      hU_amb0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU_amb_le (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h))
    have hU_sup_c : 2 * (C_sc * a ^ 3) + C_sc * a ^ 3 * (2 * (C_inv * a ^ 2) * (C_sc * a ^ 3)) ≤
        (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N0 := by
      rw [hCp_eq, ha8_prod]
      have h1 : C_sc * a ^ 3 ≤ C_sc * a ^ cs.D_N0 :=
        mul_le_mul_of_nonneg_left ha3_le_DN0 hC_sc0.le
      have h2 : C_sc * Cp_c * a ^ (8 : ℝ) ≤ C_sc * Cp_c * a ^ cs.D_N0 :=
        mul_le_mul_of_nonneg_left ha8_le_DN0 (by positivity)
      linarith only [h1, h2]
    have hU_sup : R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr_sc h)) ≤
        (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N0 * ‖h‖ :=
      hU_sup0.trans (mul_le_mul_of_nonneg_right hU_sup_c (norm_nonneg h))
    have hU_E_c : 16 + C_sc * a ^ 3 * (2 * (C_inv * a ^ 2) * (C_sc * a ^ 3)) ≤
        (16 + C_sc * Cp_c) * a ^ cs.D_N0 := by
      rw [hCp_eq, ha8_prod]
      have h2 : C_sc * Cp_c * a ^ (8 : ℝ) ≤ C_sc * Cp_c * a ^ cs.D_N0 :=
        mul_le_mul_of_nonneg_left ha8_le_DN0 (by positivity)
      nlinarith only [ha1_le_aDN0, h2]
    have hU_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr_sc h)).1‖ ≤ (16 + C_sc * Cp_c) * a ^ cs.D_N0 * ‖h‖ :=
      hU_E0.trans (mul_le_mul_of_nonneg_right hU_E_c (norm_nonneg h))
    have hU_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h))‖ ≤
        C_pin_c * (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N0 / P * ‖h‖ := by
      have hpb := R10.pinX_bound_of_stripSup (ha := ha) (ω := ω) (w' := asmW' K K' β ν y)
        (P := P) (M := M₁) hP0 hω hωs (fun x hx => (hpin_in x hx).1)
        (fun x hx => (hpin_in x hx).2) hU_dom
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h))‖
          ≤ (C_pin_c / P) * ((2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N0 * ‖h‖) :=
            hpb.trans (mul_le_mul (div_le_div_of_nonneg_right hpin_c_le hP0.le) hU_sup
              (R10.stripSup_nonneg _ _ _ _) (by positivity))
        _ = C_pin_c * (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N0 / P * ‖h‖ := by ring
    -- 2. Exterior Cauchy subtraction `cauchyRes R 0 (ρ a) z (C_r h)`
    obtain ⟨hC_amb0, hC_dom, hC_sup0, hC_E0, _, hC_pin0⟩ :=
      cauchyRes_out_bounds Pr_sc ha hν1 hν2.le hν0 hP0 hω hωs hρa_pos HR hS_sub
        (hRd.continuousOn.mono hS_sub)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => (hcontour_M1 w hw h).1)
        (fun w hw => (hcontour_M1 w hw h).2.1)
        (fun w hw => (hcontour_M1 w hw h).2.2.1)
        (fun w hw => (hcontour_M1 w hw h).2.2.2) h2ρa_le
    have hfac_le1 : 2 * (ρ * a) / ‖z‖ ≤ 1 := (div_le_one hz_pos).mpr h2ρa_le
    have hC_amb : ‖cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)‖ ≤
        2 * ρ * C_amb_low * a ^ cs.D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
      have ha_rpow : a * a ^ (-(1 / 2 : ℝ)) = Real.sqrt a := by
        rw [Real.sqrt_eq_rpow]
        have := Real.rpow_add ha (1 : ℝ) (-(1 / 2 : ℝ))
        norm_num at this; exact this.symm
      have hz_rpow : 1 / Real.sqrt ‖z‖ = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hz_pos.le, one_div, one_div]
      have hsub := central_subtraction_small ha ha_le_z
      have h1 : 2 * (ρ * a) / ‖z‖ * (C_amb_low * a ^ (-(1 / 2 : ℝ)) * ‖h‖) =
          2 * ρ * C_amb_low * (Real.sqrt a / ‖z‖) * ‖h‖ := by
        calc 2 * (ρ * a) / ‖z‖ * (C_amb_low * a ^ (-(1 / 2 : ℝ)) * ‖h‖)
            = 2 * ρ * C_amb_low * ((a * a ^ (-(1 / 2 : ℝ))) / ‖z‖) * ‖h‖ := by ring
          _ = 2 * ρ * C_amb_low * (Real.sqrt a / ‖z‖) * ‖h‖ := by rw [ha_rpow]
      have h2 : 2 * ρ * C_amb_low * (Real.sqrt a / ‖z‖) * ‖h‖ ≤
          2 * ρ * C_amb_low * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
        rw [← hz_rpow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsub (by positivity)) (norm_nonneg h)
      have h3 : 2 * ρ * C_amb_low * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ≤
          2 * ρ * C_amb_low * a ^ cs.D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
        have h3a : 2 * ρ * C_amb_low ≤ 2 * ρ * C_amb_low * a ^ cs.D_N0 := by
          calc 2 * ρ * C_amb_low = 2 * ρ * C_amb_low * 1 := (mul_one _).symm
            _ ≤ 2 * ρ * C_amb_low * a ^ cs.D_N0 :=
                mul_le_mul_of_nonneg_left ha1_le_aDN0 (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3a (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h)
      exact hC_amb0.trans ((le_of_eq h1).trans (h2.trans h3))
    have hC_sup : R10.stripSup ha P M₁ (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)) ≤
        C_mix_low * a ^ cs.D_N0 * ‖h‖ := by
      have h1 : (2 * (ρ * a) / ‖z‖) * (C_mix_low * a ^ D_mix_low * ‖h‖) ≤
          1 * (C_mix_low * a ^ cs.D_N0 * ‖h‖) :=
        mul_le_mul hfac_le1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left haDmix_le_DN0 hCmix_low0) (norm_nonneg h))
          (by positivity) zero_le_one
      rw [one_mul] at h1
      exact hC_sup0.trans h1
    have hC_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)).1‖ ≤
        C_mix_low * a ^ cs.D_N0 * ‖h‖ := by
      have h1 : (2 * (ρ * a) / ‖z‖) * (C_mix_low * a ^ D_mix_low * ‖h‖) ≤
          1 * (C_mix_low * a ^ cs.D_N0 * ‖h‖) :=
        mul_le_mul hfac_le1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left haDmix_le_DN0 hCmix_low0) (norm_nonneg h))
          (by positivity) zero_le_one
      rw [one_mul] at h1
      exact hC_E0.trans h1
    have hC_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y)
        (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h))‖ ≤
        C_pin_low * a ^ cs.D_N0 / P * ‖h‖ := by
      have h1 : (2 * (ρ * a) / ‖z‖) * (C_pin_low * a ^ D_mix_low / P * ‖h‖) ≤
          1 * (C_pin_low * a ^ cs.D_N0 / P * ‖h‖) :=
        mul_le_mul hfac_le1 (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left haDmix_le_DN0 hCpin_low0) hP0.le) (norm_nonneg h))
          (by positivity) zero_le_one
      rw [one_mul] at h1
      exact hC_pin0.trans h1
    -- 3. Combine into `UQ = U + cauchyRes R 0 (ρ a) z (C_r h)`
    have hUQ_eq : R z (Qc (R10.burnSource ν Pr_sc h)) =
        R z (R10.burnSource ν Pr_sc h) + cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h) := by
      have := congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T (R10.burnSource ν Pr_sc h)) hQc_eq
      simpa only [mul_apply_eq_comp, add_apply] using this
    have hUQ_dom : R10.pairFormDomain ha (R z (Qc (R10.burnSource ν Pr_sc h))) := by
      rw [hUQ_eq]; exact hU_dom.add hC_dom
    have hUQ_amb : ‖R z (Qc (R10.burnSource ν Pr_sc h))‖ ≤
        C_amb0 * a ^ cs.D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
      rw [hUQ_eq]
      calc ‖R z (R10.burnSource ν Pr_sc h) + cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)‖
          ≤ ‖R z (R10.burnSource ν Pr_sc h)‖ +
            ‖cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)‖ := norm_add_le _ _
        _ ≤ max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) * a ^ cs.D_N0 *
              ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ +
            2 * ρ * C_amb_low * a ^ cs.D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := add_le_add hU_amb hC_amb
        _ = C_amb0 * a ^ cs.D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by rw [hCamb0]; ring
    have hUQ_sup : R10.stripSup ha P M₁ (R z (Qc (R10.burnSource ν Pr_sc h))) ≤
        C_sup0 * a ^ cs.D_N0 * ‖h‖ := by
      rw [hUQ_eq]
      calc R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr_sc h) +
              cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h))
          ≤ R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr_sc h)) +
            R10.stripSup ha P M₁ (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)) :=
            R10.stripSup_add_le hP0 hU_dom hC_dom
        _ ≤ (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N0 * ‖h‖ + C_mix_low * a ^ cs.D_N0 * ‖h‖ :=
            add_le_add hU_sup hC_sup
        _ = C_sup0 * a ^ cs.D_N0 * ‖h‖ := by rw [hCsup0]; ring
    have hUQ_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (Qc (R10.burnSource ν Pr_sc h))).1‖ ≤ C_E0 * a ^ cs.D_N0 * ‖h‖ := by
      rw [hUQ_eq, Prod.fst_add, map_add]
      have htri := norm_add_le
        ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr_sc h)).1)
        ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)).1)
      have ha4_nn : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
      calc a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R z (R10.burnSource ν Pr_sc h)).1 +
            (Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)).1‖
          ≤ a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R z (R10.burnSource ν Pr_sc h)).1‖ +
            a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)).1‖ := by
            have := mul_le_mul_of_nonneg_left htri ha4_nn; linarith only [this]
        _ ≤ (16 + C_sc * Cp_c) * a ^ cs.D_N0 * ‖h‖ + C_mix_low * a ^ cs.D_N0 * ‖h‖ :=
            add_le_add hU_E hC_E
        _ = C_E0 * a ^ cs.D_N0 * ‖h‖ := by rw [hCE0]; ring
    have hUQ_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc (R10.burnSource ν Pr_sc h)))‖ ≤
        C_pin0 * a ^ cs.D_N0 / P * ‖h‖ := by
      rw [hUQ_eq, R10.pinX_add hP0 hω hωs hU_dom.2 hC_dom.2]
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h)) +
            R10.pinX ha ω P (asmW' K K' β ν y)
              (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h))‖
          ≤ ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h))‖ +
            ‖R10.pinX ha ω P (asmW' K K' β ν y)
              (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h))‖ := norm_add_le _ _
        _ ≤ C_pin_c * (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N0 / P * ‖h‖ +
            C_pin_low * a ^ cs.D_N0 / P * ‖h‖ := add_le_add hU_pin hC_pin
        _ = C_pin0 * a ^ cs.D_N0 / P * ‖h‖ := by rw [hCpin0]; ring
    -- Raise `U` bounds cleanly to `C_amb0, C_sup0, C_E0, C_pin0`
    have hU_amb' : ‖R z (R10.burnSource ν Pr_sc h)‖ ≤
        C_amb0 * a ^ cs.D_N0 * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
      have h1 : max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) ≤ C_amb0 := by
        rw [hCamb0]; linarith only [show 0 ≤ 2 * ρ * C_amb_low by positivity]
      exact hU_amb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha.le _))
          (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h))
    have hU_sup' : R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr_sc h)) ≤
        C_sup0 * a ^ cs.D_N0 * ‖h‖ := by
      have h1 : 2 * C_sc + C_sc * Cp_c ≤ C_sup0 := by rw [hCsup0]; linarith only [hCmix_low0]
      exact hU_sup.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha.le _)) (norm_nonneg h))
    have hU_E' : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr_sc h)).1‖ ≤ C_E0 * a ^ cs.D_N0 * ‖h‖ := by
      have h1 : 16 + C_sc * Cp_c ≤ C_E0 := by rw [hCE0]; linarith only [hCmix_low0]
      exact hU_E.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha.le _)) (norm_nonneg h))
    have hU_pin' : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h))‖ ≤
        C_pin0 * a ^ cs.D_N0 / P * ‖h‖ := by
      have h1 : C_pin_c * (2 * C_sc + C_sc * Cp_c) ≤ C_pin0 := by
        rw [hCpin0]; linarith only [hCpin_low0]
      exact hU_pin.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha.le _)) hP0.le) (norm_nonneg h))
    -- 4. Filtered outputs `(W, k, v)` on the wider band
    have hreP4 : -(P / 4) ≤ z.re := by nlinarith only [hre, hc_le, ha_le_P, ha]
    have hden : (P + ‖z‖) / 2 ≤ ‖z + (P : ℂ)‖ := strip_shifted_norm_lower hP0 hreP4
    have hPz_pos : 0 < P + ‖z‖ := by linarith only [hP0, hz_pos]
    have hden_pos : 0 < ‖z + (P : ℂ)‖ := by linarith only [hden, hPz_pos]
    have hrat_P : ‖(P : ℂ) / (z + (P : ℂ))‖ ≤ 2 * P / (P + ‖z‖) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0,
        div_le_div_iff₀ hden_pos hPz_pos]
      nlinarith only [hden, hP0]
    have hk_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) z
        (R z (Qc (R10.burnSource ν Pr_sc h)))‖ ≤
        2 * C_pin0 * a ^ cs.D_N0 / (P + ‖z‖) * ‖h‖ := by
      unfold R10.filterK; rw [norm_mul]
      calc ‖(P : ℂ) / (z + (P : ℂ))‖ *
            ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc (R10.burnSource ν Pr_sc h)))‖
          ≤ (2 * P / (P + ‖z‖)) * (C_pin0 * a ^ cs.D_N0 / P * ‖h‖) :=
            mul_le_mul hrat_P hUQ_pin (norm_nonneg _) (by positivity)
        _ = 2 * C_pin0 * a ^ cs.D_N0 / (P + ‖z‖) * ‖h‖ := by field_simp [hP0.ne', hPz_pos.ne']
    have hv_bd : ‖R10.filterV ha ω P (asmW' K K' β ν y) z
        (R z (Qc (R10.burnSource ν Pr_sc h)))‖ ≤
        2 * C_pin0 * a ^ cs.D_N0 * ‖z‖ / (P + ‖z‖) * ‖h‖ := by
      unfold R10.filterV; rw [norm_mul]
      calc ‖z‖ * ‖R10.filterK ha ω P (asmW' K K' β ν y) z
              (R z (Qc (R10.burnSource ν Pr_sc h)))‖
          ≤ ‖z‖ * (2 * C_pin0 * a ^ cs.D_N0 / (P + ‖z‖) * ‖h‖) :=
            mul_le_mul_of_nonneg_left hk_bd (norm_nonneg z)
        _ = 2 * C_pin0 * a ^ cs.D_N0 * ‖z‖ / (P + ‖z‖) * ‖h‖ := by ring
    have hP_div : P / (P + ‖z‖) ≤ 1 := (div_le_one hPz_pos).mpr (by linarith only [hz_pos])
    have hkP_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) z
        (R z (Qc (R10.burnSource ν Pr_sc h)))‖ * (C_Fa * P) ≤
        2 * C_pin0 * C_Fa * a ^ cs.D_N0 * ‖h‖ := by
      calc _ ≤ (2 * C_pin0 * a ^ cs.D_N0 / (P + ‖z‖) * ‖h‖) * (C_Fa * P) :=
            mul_le_mul_of_nonneg_right hk_bd (by positivity)
        _ = 2 * C_pin0 * C_Fa * a ^ cs.D_N0 * (P / (P + ‖z‖)) * ‖h‖ := by ring
        _ ≤ 2 * C_pin0 * C_Fa * a ^ cs.D_N0 * 1 * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP_div (by positivity)) (norm_nonneg h)
        _ = 2 * C_pin0 * C_Fa * a ^ cs.D_N0 * ‖h‖ := by ring
    have hFa_sup : R10.stripSup ha P M₁ Fa ≤ C_Fa * P := by
      have h0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ := by positivity
      unfold R10.y0Norm at hFa_y0_M1; linarith only [hFa_y0_M1, h0]
    have hFa_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_Fa * P := by
      have h0 := R10.stripSup_nonneg ha P M₁ Fa
      unfold R10.y0Norm at hFa_y0_M1; linarith only [hFa_y0_M1, h0]
    have hW_sup : R10.stripSup ha P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa z
        (R z (Qc (R10.burnSource ν Pr_sc h)))) ≤
        (C_sup0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N0 * ‖h‖ := by
      unfold R10.filterW
      have h1 := R10.stripSup_sub_le (M := M₁) hP0 hUQ_dom
        (hFa_dom.smul (R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))))
      have h2 := R10.stripSup_smul_le (M := M₁) hP0
        (R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))) hFa_dom
      have h3 : ‖R10.filterK ha ω P (asmW' K K' β ν y) z
          (R z (Qc (R10.burnSource ν Pr_sc h)))‖ * R10.stripSup ha P M₁ Fa ≤
          2 * C_pin0 * C_Fa * a ^ cs.D_N0 * ‖h‖ :=
        (mul_le_mul_of_nonneg_left hFa_sup (norm_nonneg _)).trans hkP_bd
      linarith only [h1, h2, hUQ_sup, h3]
    have hW_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa z
            (R z (Qc (R10.burnSource ν Pr_sc h)))).1‖ ≤
        (C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N0 * ‖h‖ := by
      unfold R10.filterW
      rw [Prod.fst_sub, Prod.smul_fst, map_sub, map_smul]
      have htri := norm_sub_le
        ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (Qc (R10.burnSource ν Pr_sc h))).1)
        (R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))) •
          (Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1)
      rw [norm_smul] at htri
      have ha4_nn : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
      have h1 : a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R z (Qc (R10.burnSource ν Pr_sc h))).1 -
            R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))) •
              (Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤
          a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R z (Qc (R10.burnSource ν Pr_sc h))).1‖ +
          ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))‖ *
            (a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) := by
        have := mul_le_mul_of_nonneg_left htri ha4_nn; linarith only [this]
      have h2 : ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))‖ *
          (a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) ≤
          2 * C_pin0 * C_Fa * a ^ cs.D_N0 * ‖h‖ :=
        (mul_le_mul_of_nonneg_left hFa_E (norm_nonneg _)).trans hkP_bd
      linarith only [h1, hUQ_E, h2]
    exact ⟨⟨hU_amb', hU_dom, hU_sup', hU_E', hU_pin'⟩,
      ⟨hUQ_amb, hUQ_dom, hUQ_sup, hUQ_E, hUQ_pin⟩,
      ⟨hk_bd, hv_bd, hW_sup, hW_E⟩⟩
  -- Assemble the theorem witness
  refine ⟨ha, Pr_sc, R, Ps, hPs0, projS_low, projA_low,
    hPE_sc, hPμ_sc', hPF_sc, HR, hRd, hRo, ⟨ξm, hξm, hmax, hPs_def⟩,
    hPs_half, hP_le_2Ps, hS_sub, hP_split, hrankS_low, hrankA_low,
    hpin_nz, hFa_dom, hFa_y0_M, ?_⟩
  intro z hre hzlo hzhi
  have hzlo_2Mw : (2 * cs.M_w + 4) * a ≤ ‖z‖ := by rwa [← hB_eq]
  have hz_pos : 0 < ‖z‖ := by nlinarith only [hMw_ge576, hzlo_2Mw, ha1]
  have hz_wide_re : -(c_strip * a) ≤ z.re := by nlinarith only [hre, hc_pos, ha]
  have hz_wide_lo : cs.M_w * a ≤ ‖z‖ := by nlinarith only [hzlo_2Mw, hMw_ge576, ha]
  have hz_wide_hi : ‖z‖ ≤ 4 * Astar * a ^ 2 := by nlinarith only [hzhi, hAstar, ha]
  obtain ⟨hzL, hQc_eq, _⟩ := hwider_core z hz_wide_re hz_wide_lo hz_wide_hi
  refine ⟨hzL, hQc_eq, fun j hj h => ?_⟩
  have h2amb : cs.C_cau * (2 * C_amb0) ≤ cs.C_N := by
    rw [hCN_eq]; nlinarith only [hCamb0_le, hCcau_ge2, hCN0_pos]
  have hy0_le : cs.C_cau * (C_sup0 + C_E0) ≤ cs.C_N := by
    rw [hCN_eq]; nlinarith only [hCy0_le, hCcau_ge2, hCN0_pos]
  have hpin_le : cs.C_cau * C_pin0 ≤ cs.C_N := by
    rw [hCN_eq]; nlinarith only [hCpin0_le, hCcau_ge2, hCN0_pos]
  have hfilt_sum_le : cs.C_cau * ((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
      2 * C_pin0 + 2 * C_pin0) ≤ cs.C_N := by
    have h1 : (C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
        2 * C_pin0 + 2 * C_pin0 ≤ 2 * C_filt0 := by
      rw [hCfilt0]; nlinarith only [hCsup0_nn, hCE0_nn, hCpin0_nn, hCFa0]
    rw [hCN_eq]
    nlinarith only [h1, hCfilt0_le, hCcau_ge2, hCN0_pos]
  have hCcau_eq : cs.C_cau = 2 * (max 1 (Astar / cs.c_d)) ^ 2 := by rw [hcscau, ← hcscd]
  exact burntransition_cauchy_at Pr_sc ha ha1 hν1 hν2.le hν0 hP0 hP1 ha_le_P hc_pos hc_le hAstar
    hMw_ge576 hcscd hCcau_eq hCamb0_pos hCsup0_nn hCE0_nn hCpin0_nn hCFa0.le
    h2amb hy0_le hpin_le hfilt_sum_le haDN_split hω hωs HR hRd Qc hFa_dom hM_mono
    (fun w hw1 hw2 hw3 =>
      let ⟨hwL, _, hwp⟩ := hwider_core w hw1 hw2 hw3
      ⟨hwL, fun h' =>
        let ⟨⟨a1, _, a3, a4, a5⟩, ⟨b1, _, b3, b4, b5⟩, c⟩ := hwp h'
        ⟨⟨a1, a3, a4, a5⟩, ⟨b1, b3, b4, b5⟩, c⟩⟩)
    hre hzlo_2Mw hzhi hj h

end BurnTransRowsFamily

end ThermoBlowup.BurnRows
