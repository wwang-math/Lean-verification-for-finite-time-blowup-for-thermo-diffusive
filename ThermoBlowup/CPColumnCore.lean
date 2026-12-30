/-
Copyright (c) 2026. All rights reserved.

# The localized fuel columns with explicit polynomial bounds (Lemma `centralprojv4:fuelcolumn`)

Under the block hypotheses at `z` (with `M = 8`, `δ = 3Ca⁶/P`, `Q_∞ = 1/2`, `c_h = 1/9`,
`ε_E = P^{-13}`), the sharp cold bound `E ≤ e^{-42a}` on the cold interval, the cold Kummer data at
the cut, the fuel constant `D ≤ 1`, the scales `√a e^{a/2} ≤ P_* ≤ 2P`, `P ≤ 2P_*`, the tail mass
`P^{-20}` and the adjoint point bound `C_fP⁴`, the operator bounds of `column_full` become
`‖Φ_z√r‖ ≤ 7(W + 1) + C_f` and `‖⟨h₁, Φ_z√r·⟩‖ ≤ (221(W + 1)(a + 1)⁴ + C_f)/P`,
`W = 6(1 + Z)√C_ρ` (`column_core`).
-/
import ThermoBlowup.CPColumnFull

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section ColumnCore

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `C₁⁻¹ ≤ a + 1`. -/
lemma hermC_one_inv_le (ha : 1 ≤ a) : (hermC a 1)⁻¹ ≤ a + 1 := by
  have ha0 : 0 < a := by linarith
  have h := hermC_sq ha0 1
  have hC := hermC_pos ha0 1
  simp only [mul_one, Nat.factorial, Nat.succ_eq_add_one, zero_add, Nat.cast_ofNat] at h
  have hπ : 2 ≤ Real.sqrt (2 * π) := by
    have h : (2 : ℝ) ^ 2 ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * π) := Real.sqrt_le_sqrt h
  have hsa : Real.sqrt a ≤ a := by
    have := Real.sqrt_le_sqrt (show a ≤ a ^ 2 by nlinarith)
    rwa [Real.sqrt_sq ha0.le] at this
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  -- `C₁² = 2√(2π)/(2√a) ≥ 1/a`
  have h1 : 1 / (a + 1) ^ 2 ≤ hermC a 1 ^ 2 := by
    rw [h]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  rw [inv_le_comm₀ hC (by linarith)]
  have h2 : (1 / (a + 1)) ^ 2 ≤ hermC a 1 ^ 2 := by rw [div_pow, one_pow]; exact h1
  have := (pow_le_pow_iff_left₀ (by positivity) hC.le two_ne_zero).mp h2
  rwa [one_div] at this

/-- `e^{1/12} ≤ 11/10`. -/
lemma exp_one_twelfth_le : Real.exp (1 / 12) ≤ 11 / 10 := by
  have h := Real.add_one_le_exp (-(1 / 12 : ℝ))
  have h2 : Real.exp (1 / 12) * Real.exp (-(1 / 12)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (1 / 12 : ℝ)]

/-- The tail term `C_fP⁴√(P^{-20}) ≤ C_f/P`. -/
lemma core_tail_le {Cf0 Ps : ℝ} (hCf00 : 0 ≤ Cf0) (hPs1 : 1 ≤ Ps) :
    Cf0 * Ps ^ 4 * Real.sqrt (1 / Ps ^ 20) ≤ Cf0 / Ps := by
  have hPs0 : 0 < Ps := by linarith
  have e : Real.sqrt (1 / Ps ^ 20) = 1 / Ps ^ 10 := by
    rw [show (1 : ℝ) / Ps ^ 20 = (1 / Ps ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [e]
  have hPs0' : Ps ≠ 0 := hPs0.ne'
  have h1 : Cf0 * Ps ^ 4 * (1 / Ps ^ 10) = Cf0 * (1 / Ps ^ 6) := by
    rw [show Ps ^ 10 = Ps ^ 4 * Ps ^ 6 by ring]
    field_simp
  rw [h1, div_eq_mul_one_div Cf0 Ps]
  apply mul_le_mul_of_nonneg_left _ hCf00
  apply one_div_le_one_div_of_le hPs0
  calc Ps = Ps ^ 1 := (pow_one _).symm
    _ ≤ Ps ^ 6 := pow_le_pow_right₀ hPs1 (by norm_num)

/-- The fuel coefficient with `D ≤ 1`. -/
lemma colQ_one_le {a ν P c₀ Z δ M Qinf ch εE : ℝ} (hν0 : 0 < ν) (hP : 0 < P)
    (hD : fuelD a P c₀ Z δ M Qinf ch εE ≤ 1) :
    colQ a ν P c₀ Z δ M Qinf ch εE 1 ≤
      Real.exp (1 / 12) * (6 * (1 + Z) * Real.sqrt Crho + 1) / (ν * Real.sqrt P) := by
  unfold colQ
  rw [mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- The scales: `1/m_c ≤ 2P`, `m_cP ≤ 25a²`, `P ≤ e^a`. -/
lemma core_scales {a Ps xc : ℝ} (ha : 400 ≤ a) (hPup : Ps ≤ 2 * Pstar a)
    (hPstar : Pstar a ≤ 2 * Ps) (hx2 : 1 - 2 / a ^ 2 ≤ xc ^ 2) (hxc1 : xc ^ 2 ≤ 1) :
    1 / ouW a xc ≤ 2 * Ps ∧ ouW a xc * Ps ≤ 25 * a ^ 2 ∧ Ps ≤ Real.exp a := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hPlo, hPhi⟩ := Pstar_bounds ha1
  have hsa1 : 1 ≤ Real.sqrt a := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
  have hsaa : Real.sqrt a ≤ a := by
    have := Real.sqrt_le_sqrt (show a ≤ a ^ 2 by nlinarith)
    rwa [Real.sqrt_sq ha0.le] at this
  have hPs8 : Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2) := by linarith
  have hPs0 : 0 ≤ Ps := by
    have : 0 < Real.sqrt a * Real.exp (a / 2) := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h2 : Real.exp (a / 2) ≤ Pstar a :=
      le_trans (le_mul_of_one_le_left (Real.exp_pos _).le hsa1) hPlo
    have h1 : 1 / ouW a xc ≤ Real.exp (a / 2) := by
      rw [ouW, one_div, ← Real.exp_neg, neg_neg]
      apply Real.exp_le_exp.mpr
      have : a * xc ^ 2 ≤ a * 1 := mul_le_mul_of_nonneg_left hxc1 ha0.le
      linarith
    linarith
  · have h1 : ouW a xc ≤ Real.exp 1 * Real.exp (-(a / 2)) := by
      rw [ouW, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h3 : a * (1 - 2 / a ^ 2) ≤ a * xc ^ 2 := mul_le_mul_of_nonneg_left hx2 ha0.le
      have ha0' : a ≠ 0 := ha0.ne'
      have h4 : a * (1 - 2 / a ^ 2) = a - 2 / a := by
        field_simp
      have h5 : 2 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
      linarith
    have h2 : Ps * Real.exp (-(a / 2)) ≤ 8 * Real.sqrt a := by
      calc Ps * Real.exp (-(a / 2)) ≤ 8 * Real.sqrt a * Real.exp (a / 2) * Real.exp (-(a / 2)) :=
            mul_le_mul_of_nonneg_right hPs8 (Real.exp_pos _).le
        _ = 8 * Real.sqrt a := by rw [mul_assoc, ← Real.exp_add]; simp
    have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc ouW a xc * Ps ≤ Real.exp 1 * Real.exp (-(a / 2)) * Ps :=
          mul_le_mul_of_nonneg_right h1 hPs0
      _ = Real.exp 1 * (Ps * Real.exp (-(a / 2))) := by ring
      _ ≤ 3 * (8 * a) := by
          apply mul_le_mul he (h2.trans (by linarith)) (by positivity) (by norm_num)
      _ ≤ 25 * a ^ 2 := by nlinarith
  · have hs20 : 20 ≤ Real.sqrt a := by
      have := Real.sqrt_le_sqrt (show (20 : ℝ) ^ 2 ≤ a by norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
    have h8 : 8 * Real.sqrt a ≤ Real.exp (a / 2) := by
      have h := Real.add_one_le_exp (a / 2)
      nlinarith [Real.sqrt_nonneg a]
    calc Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2) := hPs8
      _ ≤ Real.exp (a / 2) * Real.exp (a / 2) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring

/-- The sharp cold error is tiny: `T_c ≤ e^{18 - 33a}`. -/
lemma coldT_core {a ν xc : ℝ} (ha : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1)
    (hsc2 : a * xc ^ 2 / (2 * ν) ≤ a) :
    coldT a 1 (Real.exp (-(42 * a))) (coldDelta a ν 8 1 (Real.exp (-(42 * a))) xc) ≤
      Real.exp (18 - 33 * a) := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  set εc := Real.exp (-(42 * a)) with hεcd
  have hεc0 : 0 ≤ εc := (Real.exp_pos _).le
  have hεc1 : εc ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hexpa : 9 + 2 * a ≤ Real.exp a := by
    have h2 : a ^ 2 / 2 ≤ Real.exp a := by
      have := Real.quadratic_le_exp_of_nonneg ha0.le
      nlinarith
    nlinarith
  have hδ : coldDelta a ν 8 1 εc xc ≤ 4 * εc * (9 + 2 * a) ^ 2 * Real.exp (5 * a + 10) := by
    unfold coldDelta
    have he1 : Real.exp (2 * (1 + 2 * (a + 1 + εc))) ≤ Real.exp (4 * a + 10) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := Real.exp_le_exp.mpr hsc2
    rw [show (1 : ℝ) + (8 + 2 * a) = 9 + 2 * a by ring]
    calc 2 * (ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + 1 + εc))) * (9 + 2 * a) *
            Real.exp (a * xc ^ 2 / (2 * ν))) * (9 + 2 * a)
        ≤ 2 * (2 * εc * 1 * Real.exp (4 * a + 10) * (9 + 2 * a) * Real.exp a) * (9 + 2 * a) := by
          gcongr
      _ = 4 * εc * (9 + 2 * a) ^ 2 * (Real.exp (4 * a + 10) * Real.exp a) := by ring
      _ = 4 * εc * (9 + 2 * a) ^ 2 * Real.exp (5 * a + 10) := by
          rw [← Real.exp_add, show 4 * a + 10 + a = 5 * a + 10 by ring]
  have hK1 : (1 : ℝ) ≤ 1 + 2 * (a + 1 + εc) := by linarith
  have hKe : Real.exp (1 + 2 * (a + 1 + εc)) ≤ Real.exp (2 * a + 5) :=
    Real.exp_le_exp.mpr (by linarith)
  have h10 : 10 * εc / (1 + 2 * (a + 1 + εc)) ≤ 10 * εc := div_le_self (by linarith) hK1
  have hpoly : 1 ≤ (9 + 2 * a) ^ 2 * Real.exp (5 * a + 10) := by
    have h1 : 1 ≤ (9 + 2 * a) ^ 2 := by nlinarith
    have h2 := Real.one_le_exp (show (0 : ℝ) ≤ 5 * a + 10 by linarith)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (9 + 2 * a) ^ 2 * Real.exp (5 * a + 10) := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hsum : coldDelta a ν 8 1 εc xc + 10 * εc / (1 + 2 * (a + 1 + εc)) ≤
      14 * εc * (9 + 2 * a) ^ 2 * Real.exp (5 * a + 10) := by
    have := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 10 * εc by linarith)
    linarith
  have hexp : εc * Real.exp (5 * a + 10) * Real.exp (2 * a + 5) = Real.exp (15 - 35 * a) := by
    rw [hεcd, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h14 : (14 : ℝ) ≤ Real.exp 3 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_gt_d9
    have h3 : (27 / 10 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [h1]; norm_num at h3; linarith
  have hpoly1 : (9 + 2 * a) ^ 2 ≤ Real.exp (2 * a) := by
    calc (9 + 2 * a) ^ 2 ≤ Real.exp a ^ 2 := pow_le_pow_left₀ (by linarith) hexpa 2
      _ = Real.exp (2 * a) := by rw [sq, ← Real.exp_add]; congr 1; ring
  unfold coldT
  calc (coldDelta a ν 8 1 εc xc + 10 * εc / (1 + 2 * (a + 1 + εc))) *
        Real.exp (1 + 2 * (a + 1 + εc))
      ≤ (14 * εc * (9 + 2 * a) ^ 2 * Real.exp (5 * a + 10)) * Real.exp (2 * a + 5) :=
        mul_le_mul hsum hKe (Real.exp_pos _).le (by positivity)
    _ = 14 * (9 + 2 * a) ^ 2 * (εc * Real.exp (5 * a + 10) * Real.exp (2 * a + 5)) := by ring
    _ = 14 * (9 + 2 * a) ^ 2 * Real.exp (15 - 35 * a) := by rw [hexp]
    _ ≤ Real.exp 3 * Real.exp (2 * a) * Real.exp (15 - 35 * a) := by gcongr
    _ = Real.exp (18 - 33 * a) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- `colFac ≤ 10P`. -/
lemma colFac_core {a ν xc xZ Ps T : ℝ} {lam : ℂ} (ha : 400 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hxc0 : 0 < xc) (hxZ1 : 1 ≤ xZ) (hxZc : xZ - xc ≤ 1)
    (hsc2 : a * xc ^ 2 / (2 * ν) ≤ a)
    (hB : 4 ≤ ‖lam / (2 * a)‖ * kumG (a * xc ^ 2 / (2 * ν)))
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hmc : 1 / ouW a xc ≤ 2 * Ps) (hP : 378 * a ≤ Ps) :
    colFac a ν xc xZ lam T ≤ 10 * Ps := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hxZ0 : 0 < xZ := by linarith
  unfold colFac
  have hmc0 : 0 < ouW a xc := ouW_pos a xc
  set mc := ouW a xc with hmcd
  set Bc := ‖lam / (2 * a)‖ * kumG (a * xc ^ 2 / (2 * ν)) with hBcd
  set s := a * xc ^ 2 / (2 * ν) with hsd
  have hs0 : 0 ≤ s := by rw [hsd]; positivity
  have hBc0 : 0 < Bc := by linarith
  have hB4 : 4 / Bc ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hT2 : T ^ 2 ≤ 1 := by nlinarith
  have hpi : 256 / π ≤ 82 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
  have e1 : 3 * (4 / Bc ^ 2 + 256 / π * s * mc + T ^ 2) / mc =
      3 * (4 / Bc ^ 2 + T ^ 2) * (1 / mc) + 3 * (256 / π * s) * (mc / mc) := by ring
  rw [div_self hmc0.ne', mul_one] at e1
  have h1 : 3 * (4 / Bc ^ 2 + T ^ 2) * (1 / mc) ≤ 3 * (1 / 4 + 1) * (2 * Ps) :=
    mul_le_mul (by linarith) hmc (by positivity) (by norm_num)
  have h2 : 3 * (256 / π * s) ≤ 3 * (82 * a) := by
    have := mul_le_mul hpi hsc2 hs0 (by norm_num)
    linarith
  have h3 : 2 / (a * xZ) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  rw [e1]
  linarith

/-- The polynomial factor of the moment bound. -/
lemma momA_le {a ν xc xZ : ℝ} (ha : 400 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hxc0 : 0 < xc) (hxZ1 : 1 ≤ xZ) (hxZ2 : xZ ≤ 3 / 2) (hxZc : xZ - xc ≤ 1)
    (hsc2 : a * xc ^ 2 / (2 * ν) ≤ a) :
    1 / 2 + 16 * (a + 1) * Real.sqrt (a * xc ^ 2 / (2 * ν)) / Real.sqrt π +
      (a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ) ≤ 20 * (a + 1) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hxZ0 : 0 < xZ := by linarith
  have hsq : Real.sqrt (a * xc ^ 2 / (2 * ν)) ≤ a + 1 := by
    have h1 := Real.sqrt_le_sqrt hsc2
    have h2 : Real.sqrt a ≤ a + 1 := by
      have := Real.sqrt_le_sqrt (show a ≤ (a + 1) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    linarith
  have hpi : 16 / Real.sqrt π ≤ 91 / 10 := by
    have h1 : (44 / 25 : ℝ) ≤ Real.sqrt π := by
      have := Real.sqrt_le_sqrt (show (44 / 25 : ℝ) ^ 2 ≤ π by nlinarith [Real.pi_gt_d2])
      rwa [Real.sqrt_sq (by norm_num)] at this
    rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : 16 * (a + 1) * Real.sqrt (a * xc ^ 2 / (2 * ν)) / Real.sqrt π ≤
      91 / 10 * (a + 1) ^ 2 := by
    have e : 16 * (a + 1) * Real.sqrt (a * xc ^ 2 / (2 * ν)) / Real.sqrt π =
        16 / Real.sqrt π * ((a + 1) * Real.sqrt (a * xc ^ 2 / (2 * ν))) := by ring
    rw [e]
    have h2 : (a + 1) * Real.sqrt (a * xc ^ 2 / (2 * ν)) ≤ (a + 1) ^ 2 := by
      rw [show (a + 1) ^ 2 = (a + 1) * (a + 1) from sq _]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    exact mul_le_mul hpi h2 (by positivity) (by norm_num)
  have h3 : (a * xZ ^ 2 + 1) * (xZ - xc) ≤ 3 * (a + 1) := by
    have hxZsq : xZ ^ 2 ≤ 9 / 4 := by nlinarith
    have h5 : a * xZ ^ 2 ≤ a * (9 / 4) := mul_le_mul_of_nonneg_left hxZsq ha0.le
    have h6 : 0 ≤ a * xZ ^ 2 + 1 := by positivity
    calc (a * xZ ^ 2 + 1) * (xZ - xc) ≤ (a * xZ ^ 2 + 1) * 1 :=
          mul_le_mul_of_nonneg_left hxZc h6
      _ ≤ 3 * (a + 1) := by linarith
  have h4 : 8 * (a * xZ ^ 2 + 17) / (a * xZ) ≤ 19 := by
    rw [div_le_iff₀ (by positivity)]
    have hxZsq : xZ ^ 2 ≤ 3 / 2 * xZ := by nlinarith
    have h5 : a * xZ ^ 2 ≤ a * (3 / 2 * xZ) := mul_le_mul_of_nonneg_left hxZsq ha0.le
    have h6 : a ≤ a * xZ := by nlinarith
    linarith
  have h7 : a + 1 ≤ (a + 1) ^ 2 := by nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- The moment factor: `Q·momFac ≤ 221(W + 1)(a + 1)³/P`. -/
lemma momFac_core {a ν xc xZ Ps T Q W : ℝ} (ha : 400 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hxc0 : 0 < xc) (hxc1 : xc ≤ 1) (hxcZ : xc ≤ xZ) (hxZ1 : 1 ≤ xZ) (hxZ2 : xZ ≤ 3 / 2)
    (hxZc : xZ - xc ≤ 1)
    (hsc2 : a * xc ^ 2 / (2 * ν) ≤ a) (hT0 : 0 ≤ T) (hT : T ≤ Real.exp (18 - 33 * a))
    (hPs1 : 1 ≤ Ps) (hPse : Ps ≤ Real.exp a) (hmcP : ouW a xc * Ps ≤ 25 * a ^ 2)
    (hW : 0 ≤ W) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.exp (1 / 12) * (W + 1) / (ν * Real.sqrt Ps)) :
    Q * momFac a ν xc xZ T ≤ 221 * (W + 1) * (a + 1) ^ 3 / Ps := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hsP0 : 0 < Real.sqrt Ps := Real.sqrt_pos.mpr hPs0
  have hxZ0 : 0 < xZ := by linarith
  have he12 := exp_one_twelfth_le
  have hW1 : 0 ≤ W + 1 := by linarith
  -- `e^{-a x_c²/4}`
  have hsm2 : Real.exp (-(a * xc ^ 2) / 4) ^ 2 = ouW a xc := sqrt_ouW a xc
  have hsminv : 1 / Real.exp (-(a * xc ^ 2) / 4) ≤ Real.exp (a / 4) := by
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have : a * xc ^ 2 ≤ a * 1 := mul_le_mul_of_nonneg_left (by nlinarith) ha0.le
    linarith
  set sm := Real.exp (-(a * xc ^ 2) / 4) with hsmd
  have hsm0 : 0 < sm := Real.exp_pos _
  have hsmP : sm * Real.sqrt Ps ≤ 5 * a := by
    have h1 : (sm * Real.sqrt Ps) ^ 2 ≤ (5 * a) ^ 2 := by
      rw [mul_pow, hsm2, Real.sq_sqrt hPs0.le]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have hA₁ := momA_le ha hν1 hxc0 hxZ1 hxZ2 hxZc hsc2
  have hA0 : 0 ≤ 1 / 2 + 16 * (a + 1) * Real.sqrt (a * xc ^ 2 / (2 * ν)) / Real.sqrt π +
      (a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ) := by
    have : 0 ≤ xZ - xc := by linarith
    positivity
  unfold momFac
  rw [← hsmd]
  set A₁ := 1 / 2 + 16 * (a + 1) * Real.sqrt (a * xc ^ 2 / (2 * ν)) / Real.sqrt π +
      (a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ) with hA₁d
  -- `Q√P ≤ 2.2(W + 1)`
  have hQs : Q * Real.sqrt Ps ≤ 11 / 5 * (W + 1) := by
    have h1 : Q * Real.sqrt Ps ≤ Real.exp (1 / 12) * (W + 1) / (ν * Real.sqrt Ps) * Real.sqrt Ps :=
      mul_le_mul_of_nonneg_right hQ hsP0.le
    have h2 : Real.exp (1 / 12) * (W + 1) / (ν * Real.sqrt Ps) * Real.sqrt Ps =
        Real.exp (1 / 12) * (W + 1) / ν := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hsP0.ne']
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ hν0]
    nlinarith [mul_le_mul_of_nonneg_right he12 hW1, mul_nonneg (sub_nonneg.mpr hν1) hW1]
  have hsP1 : 1 ≤ Real.sqrt Ps := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hPs1
  have hQ' : Q ≤ 11 / 5 * (W + 1) := by nlinarith
  -- the main part
  have hm1 : Q * (sm * A₁) ≤ 220 * (W + 1) * a * (a + 1) ^ 2 / Ps := by
    have hsq : Real.sqrt Ps * Real.sqrt Ps = Ps := Real.mul_self_sqrt hPs0.le
    have h1 : Q * sm = (Q * Real.sqrt Ps) * (sm * Real.sqrt Ps) / Ps := by
      rw [mul_mul_mul_comm, hsq, mul_div_assoc, div_self hPs0.ne', mul_one]
    have h2 : (Q * Real.sqrt Ps) * (sm * Real.sqrt Ps) ≤ 11 / 5 * (W + 1) * (5 * a) :=
      mul_le_mul hQs hsmP (by positivity) (by positivity)
    have h3 : Q * sm ≤ 11 / 5 * (W + 1) * (5 * a) / Ps := by
      rw [h1]; exact div_le_div_of_nonneg_right h2 hPs0.le
    calc Q * (sm * A₁) = (Q * sm) * A₁ := by ring
      _ ≤ (11 / 5 * (W + 1) * (5 * a) / Ps) * (20 * (a + 1) ^ 2) :=
          mul_le_mul h3 hA₁ hA0 (by positivity)
      _ = 220 * (W + 1) * a * (a + 1) ^ 2 / Ps := by ring
  -- the cold error part
  have hm2 : Q * ((a + 1) * T / sm) ≤ (W + 1) / Ps := by
    have h1 : (a + 1) * T / sm ≤ (a + 1) * T * Real.exp (a / 4) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hsminv (by positivity)
    have h2 : 11 / 5 * ((a + 1) * T * Real.exp (a / 4)) ≤ 1 / Real.exp a := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      have h3 : a + 1 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      have h4 : (11 / 5 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc 11 / 5 * ((a + 1) * T * Real.exp (a / 4)) * Real.exp a
          ≤ Real.exp 1 * (Real.exp a * Real.exp (18 - 33 * a) * Real.exp (a / 4)) *
              Real.exp a := by
            gcongr
        _ = Real.exp (1 + a + (18 - 33 * a) + a / 4 + a) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hPe : 1 / Real.exp a ≤ 1 / Ps := one_div_le_one_div_of_le hPs0 hPse
    calc Q * ((a + 1) * T / sm) ≤ 11 / 5 * (W + 1) * ((a + 1) * T * Real.exp (a / 4)) :=
          mul_le_mul hQ' h1 (by positivity) (by positivity)
      _ = (W + 1) * (11 / 5 * ((a + 1) * T * Real.exp (a / 4))) := by ring
      _ ≤ (W + 1) * (1 / Ps) := mul_le_mul_of_nonneg_left (h2.trans hPe) hW1
      _ = (W + 1) / Ps := by ring
  calc Q * (sm * A₁ + (a + 1) * T / sm) = Q * (sm * A₁) + Q * ((a + 1) * T / sm) := by ring
    _ ≤ 220 * (W + 1) * a * (a + 1) ^ 2 / Ps + (W + 1) / Ps := add_le_add hm1 hm2
    _ ≤ 221 * (W + 1) * (a + 1) ^ 3 / Ps := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hPs0.le
        have h1 : a * (a + 1) ^ 2 ≤ (a + 1) ^ 3 := by
          have : 0 ≤ (a + 1) ^ 2 := by positivity
          nlinarith
        have h2 : (1 : ℝ) ≤ (a + 1) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left h1 hW1, mul_le_mul_of_nonneg_left h2 hW1]

/-- The column: `Q√colFac ≤ 7(W + 1)`. -/
lemma col_kappa_core {Q F W ν Ps : ℝ} (hν1 : 1 / 2 ≤ ν) (hPs0 : 0 < Ps) (hW : 0 ≤ W)
    (hQ : Q ≤ Real.exp (1 / 12) * (W + 1) / (ν * Real.sqrt Ps))
    (hF : F ≤ 10 * Ps) : Q * Real.sqrt F ≤ 7 * (W + 1) := by
  have hν0 : 0 < ν := by linarith
  have hsP0 : 0 < Real.sqrt Ps := Real.sqrt_pos.mpr hPs0
  have he12 := exp_one_twelfth_le
  have hW1 : 0 ≤ W + 1 := by linarith
  have h1 : Real.sqrt F ≤ Real.sqrt 10 * Real.sqrt Ps := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hF
  have hs10 : Real.sqrt 10 ≤ 19 / 6 := by
    have := Real.sqrt_le_sqrt (show (10 : ℝ) ≤ (19 / 6) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  calc Q * Real.sqrt F ≤ Real.exp (1 / 12) * (W + 1) / (ν * Real.sqrt Ps) *
        (Real.sqrt 10 * Real.sqrt Ps) := mul_le_mul hQ h1 (Real.sqrt_nonneg _) (by positivity)
    _ = Real.exp (1 / 12) * Real.sqrt 10 * (W + 1) / ν := by
        rw [div_mul_eq_mul_div,
          show Real.exp (1 / 12) * (W + 1) * (Real.sqrt 10 * Real.sqrt Ps) =
            Real.exp (1 / 12) * Real.sqrt 10 * (W + 1) * Real.sqrt Ps by ring,
          mul_div_mul_right _ _ hsP0.ne']
    _ ≤ 7 * (W + 1) := by
        rw [div_le_iff₀ hν0]
        have h2 : Real.exp (1 / 12) * Real.sqrt 10 ≤ 11 / 10 * (19 / 6) :=
          mul_le_mul he12 hs10 (Real.sqrt_nonneg _) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right h2 hW1, mul_nonneg (sub_nonneg.mpr hν1) hW1]

/-- `x_c² ≥ 1 - 2/a²` from `x_c ≥ 1 - 1/a²`. -/
lemma xc_sq_lower {a xc : ℝ} (ha1 : 1 ≤ a) (hxcl : 1 - 1 / a ^ 2 ≤ xc) :
    1 - 2 / a ^ 2 ≤ xc ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ 1 - 1 / a ^ 2 := by
    have : 1 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have h1 := pow_le_pow_left₀ h0 hxcl 2
  have h2 : (1 - 1 / a ^ 2) ^ 2 = 1 - 2 / a ^ 2 + (1 / a ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (1 / a ^ 2)]

/-- The cut parameter `s_c = a x_c²/(2ν)` lies in `[a/(2ν) - 2/a, a/(2ν)]`. -/
lemma cut_s_bounds {a ν xc : ℝ} (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1)
    (hx2 : 1 - 2 / a ^ 2 ≤ xc ^ 2) :
    a / (2 * ν) - 2 / a ≤ a * xc ^ 2 / (2 * ν) ∧ a * xc ^ 2 / (2 * ν) ≤ a / (2 * ν) := by
  have ha : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hxc2 : xc ^ 2 ≤ 1 := pow_le_one₀ hxc0 hxc1
  constructor
  · have h1 : a * (1 - 2 / a ^ 2) / (2 * ν) ≤ a * xc ^ 2 / (2 * ν) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 ha.le) (by positivity)
    have ha' : a ≠ 0 := ha.ne'
    have hν' : ν ≠ 0 := hν0.ne'
    have e : a * (1 - 2 / a ^ 2) / (2 * ν) = a / (2 * ν) - 1 / (a * ν) := by
      field_simp
    have h3 : 1 / (a * ν) ≤ 2 / a := by
      rw [div_le_div_iff₀ (by positivity) ha]; nlinarith
    linarith
  · apply div_le_div_of_nonneg_right _ (by positivity)
    calc a * xc ^ 2 ≤ a * 1 := mul_le_mul_of_nonneg_left hxc2 ha.le
      _ = a := mul_one a

/-- The fuel constant is at most one when the block error is at most `a^{-3}`. -/
lemma fuelD_le_one_of {D G T Z a : ℝ} (hD0 : 0 ≤ D) (hZ : 1 ≤ 2 * Z) (ha1 : 1 ≤ a)
    (hT0 : 0 ≤ T) (h1 : 2 * Real.sqrt (2 * Z) * D ≤ G) (h2 : G + 2 * T ≤ 1 / a ^ 3) : D ≤ 1 := by
  have h3 : 1 ≤ 2 * Real.sqrt (2 * Z) := by
    have : (1 : ℝ) ≤ Real.sqrt (2 * Z) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hZ
    linarith
  have h4 : D ≤ 2 * Real.sqrt (2 * Z) * D := le_mul_of_one_le_left hD0 h3
  have h5 : 1 / a ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ ha1
  linarith

set_option maxHeartbeats 8000000 in
/-- **The localized fuel columns with explicit bounds** (Lemma `centralprojv4:fuelcolumn`). -/
theorem column_core (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm)) {Ps Z C Cf0 : ℝ}
    (B : BlockHyp a ν Pr.μ Ps innerC0 Z (3 * C * a ^ 6 / Ps) 8 (1 / 2) (1 / 9) (1 / Ps ^ 13) z
      Pr.E Pr.F)
    (hPs1 : 1 ≤ Ps) (ha400 : 400 ≤ a) (hPup : Ps ≤ 2 * Pstar a) (hPstar : Pstar a ≤ 2 * Ps)
    (hD1 : fuelD a Ps innerC0 Z (3 * C * a ^ 6 / Ps) 8 (1 / 2) (1 / 9) (1 / Ps ^ 13) ≤ 1)
    (hEcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Real.exp (-(42 * a)))
    (hxcl : 1 - 1 / a ^ 2 ≤ xof Ps innerC0 (-Z))
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ 1)
    (hb' : ‖(z - Pr.μ) / (2 * a)‖ ≤ 1 / 4)
    (hw' : 16 * ‖(z - Pr.μ) / (2 * a)‖ *
      kumW ((z - Pr.μ) / (2 * a)) (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)) ≤ 1)
    (hB' : 4 ≤ ‖(z - Pr.μ) / (2 * a)‖ * kumG (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)))
    (hsX' : 12 ≤ a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν))
    (hs3' : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)) ^ 3)
    (h8 : 8 * (‖z‖ + Pr.μ) ≤ a ^ 2)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 (Z - 1)))
    (hT : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 (Z - 1), ν⁻¹ * Pr.F x ≤ 1 / Ps ^ 20)
    (hCf00 : 0 ≤ Cf0)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf0 * Ps ^ 4 * ‖g‖) :
    ‖(Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤
      7 * (6 * (1 + Z) * Real.sqrt Crho + 1) + Cf0 ∧
    ‖(innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗))‖ ≤
      (221 * (6 * (1 + Z) * Real.sqrt Crho + 1) * (a + 1) ^ 4 + Cf0) / Ps := by
  have hν0 : 0 < ν := by linarith
  have hPs0 : 0 < Ps := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hZ21 := B.hZ
  have hxc1 : xof Ps innerC0 (-Z) ≤ 1 := B.xc_le
  have hxc0 : 0 < xof Ps innerC0 (-Z) := B.xc_pos
  have hxZ1 : 1 ≤ xof Ps innerC0 Z := B.xZ_ge
  have hxZ2 : xof Ps innerC0 Z ≤ 3 / 2 := B.xZ_le
  have hxcZ : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 Z := B.xof_mono (by linarith)
  set εc := Real.exp (-(42 * a)) with hεcd
  have hεc0 : 0 ≤ εc := (Real.exp_pos _).le
  have hεc1 : εc ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hx2 : 1 - 2 / a ^ 2 ≤ xof Ps innerC0 (-Z) ^ 2 := by
    have h0 : 0 ≤ 1 - 1 / a ^ 2 := by
      have : 1 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have h1 := pow_le_pow_left₀ h0 hxcl 2
    have h2 : (1 - 1 / a ^ 2) ^ 2 = 1 - 2 / a ^ 2 + (1 / a ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (1 / a ^ 2)]
  have hxc2 : xof Ps innerC0 (-Z) ^ 2 ≤ 1 := by nlinarith
  have hsc2 : a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν) ≤ a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- exponential helpers
  have hexpa : 9 + 2 * a ≤ Real.exp a := by
    have h2 : a ^ 2 / 2 ≤ Real.exp a := by
      have := Real.quadratic_le_exp_of_nonneg ha.le
      nlinarith
    nlinarith
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  -- the Robin smallness
  have hAc : ν⁻¹ * εc * xof Ps innerC0 (-Z) * Real.exp (2 * (1 + 2 * (a + 1 + εc))) *
      (1 + (8 + 2 * a)) * Real.exp (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have he1 : Real.exp (2 * (1 + 2 * (a + 1 + εc))) ≤ Real.exp (4 * a + 10) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have he2 : Real.exp (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)) ≤ Real.exp a :=
      Real.exp_le_exp.mpr hsc2
    have hbig : 2 * (9 + 2 * a) * Real.exp (4 * a + 10) * Real.exp a ≤ Real.exp (42 * a) / 2 := by
      have h1 : 2 * (9 + 2 * a) * Real.exp (4 * a + 10) * Real.exp a ≤
          Real.exp 2 * Real.exp a * Real.exp (4 * a + 10) * Real.exp a / 2 := by
        have := mul_le_mul hexp2 hexpa (by linarith) (Real.exp_pos 2).le
        have h3 : 0 ≤ Real.exp (4 * a + 10) * Real.exp a := by positivity
        nlinarith
      have h2 : Real.exp 2 * Real.exp a * Real.exp (4 * a + 10) * Real.exp a =
          Real.exp (6 * a + 12) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [h2] at h1
      have h3 : Real.exp (6 * a + 12) ≤ Real.exp (42 * a) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hx0 := hxc0.le
    rw [show (1 : ℝ) + (8 + 2 * a) = 9 + 2 * a by ring]
    calc ν⁻¹ * εc * xof Ps innerC0 (-Z) * Real.exp (2 * (1 + 2 * (a + 1 + εc))) *
          (9 + 2 * a) * Real.exp (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν))
        ≤ 2 * εc * 1 * Real.exp (4 * a + 10) * (9 + 2 * a) * Real.exp a := by
          gcongr
      _ = εc * (2 * (9 + 2 * a) * Real.exp (4 * a + 10) * Real.exp a) := by ring
      _ ≤ εc * (Real.exp (42 * a) / 2) := mul_le_mul_of_nonneg_left hbig hεc0
      _ = 1 / 2 := by
          rw [hεcd, mul_div_assoc', ← Real.exp_add]; simp
  -- the hot weight
  set θ := (‖z‖ + Pr.μ) / a with hθd
  have hμ0 := B.hμ0
  have hθ0 : 0 ≤ θ := by positivity
  have haθ : a * θ = ‖z‖ + Pr.μ := by rw [hθd]; field_simp
  have hθa : 8 * θ ≤ a := by nlinarith
  have hre : ∀ x ∈ Ici (xof Ps innerC0 Z),
      0 ≤ (z - Pr.μ).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ) := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hxZ1 hx
    have hre1 : -(a * θ) ≤ (z - Pr.μ).re := by
      have h1 := Complex.abs_re_le_norm (z - Pr.μ)
      have h2 : ‖z - Pr.μ‖ ≤ ‖z‖ + Pr.μ := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
      have := neg_abs_le (z - Pr.μ).re
      linarith
    have hθ2 : 4 * ν * θ ^ 2 ≤ a * θ / 2 := by
      have : 4 * ν * θ ^ 2 ≤ 4 * θ ^ 2 := by nlinarith
      nlinarith
    have hx2' : 1 ≤ x ^ 2 := by nlinarith
    have hc0' : 0 ≤ 2 * a * θ - 4 * ν * θ ^ 2 := by nlinarith
    have h4 : 2 * a * θ - 4 * ν * θ ^ 2 ≤ (2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 := by nlinarith
    have h5 : 2 * ν * θ ≤ a * θ / 2 := by nlinarith
    nlinarith
  -- the column
  have hZ₁ : 0 ≤ Z - 1 := by linarith
  obtain ⟨hκ, hm⟩ := column_full Pr ha hν1 hν2 HΦ hzΦ B hEcold hzL hAc hb' hw' hB' hsX' hs3'
    hθ0 hθa hre hZ₁ (by linarith) hTi hT (by positivity : (0 : ℝ) ≤ Cf0 * Ps ^ 4) hΦadj
  -- the scales
  obtain ⟨hmc_inv, hmcP, hPse⟩ := core_scales ha400 hPup hPstar hx2 hxc2
  have hQ₁ := colQ_one_le hν0 hPs0 hD1
  have hTc : coldT a 1 εc (coldDelta a ν 8 1 εc (xof Ps innerC0 (-Z))) ≤
      Real.exp (18 - 33 * a) := coldT_core ha400 hν1 hxc0.le hxc1 hsc2
  have hTc1 : coldT a 1 εc (coldDelta a ν 8 1 εc (xof Ps innerC0 (-Z))) ≤ 1 :=
    hTc.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hTc0 : 0 ≤ coldT a 1 εc (coldDelta a ν 8 1 εc (xof Ps innerC0 (-Z))) :=
    coldT_nonneg ha.le zero_le_one hεc0 (by unfold coldDelta; have := hxc0.le; positivity)
  have hP378 : 378 * a ≤ Ps := by
    have h6 := B.hτP
    have h7 : 18 * a * 21 ≤ 18 * a * Z := mul_le_mul_of_nonneg_left hZ21 (by positivity)
    linarith
  have hxZc : xof Ps innerC0 Z - xof Ps innerC0 (-Z) ≤ 1 := by
    rw [B.xof_sub, div_le_one hPs0]; linarith [B.hZP]
  have hW0 : 0 ≤ 6 * (1 + Z) * Real.sqrt Crho :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hcF := colFac_core ha400 hν1 hxc0 hxZ1 hxZc hsc2 hB' hTc0 hTc1 hmc_inv hP378
  have hk1 := col_kappa_core hν1 hPs0 hW0 hQ₁ hcF
  have hk2 := core_tail_le hCf00 hPs1
  have hk3 : Cf0 / Ps ≤ Cf0 := div_le_self hCf00 hPs1
  have hm1 := momFac_core ha400 hν1 hxc0 hxc1 hxcZ hxZ1 hxZ2 hxZc hsc2 hTc0 hTc hPs1 hPse hmcP
    hW0 (colQ_nonneg B) hQ₁
  have hC1 := hermC_one_inv_le ha1
  refine ⟨hκ.trans (add_le_add hk1 (hk2.trans hk3)), hm.trans ?_⟩
  refine (add_le_add (mul_le_mul hC1 hm1 (mul_nonneg (colQ_nonneg B)
    (momFac_nonneg ha hxcZ (by linarith) hTc0)) (by linarith)) hk2).trans (le_of_eq ?_)
  ring

end ColumnCore

end ThermoBlowup
