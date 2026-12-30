/-
Copyright (c) 2026. All rights reserved.

# Lemma `centralspacev4:local` (part 4): at-a-point pocket-annulus column energy, local fuel/frame
columns, and coupled resolvent local & derivative bounds

At a single point `z` of the pocket annulus (`a² / Ps ≤ ‖z‖ ≤ a / 32`, `-(a / 16) ≤ z.re`),
assembles:
1. `pocket_columns_local_at`:
   - `centralspacev4:fuelenergy`: `‖√E Φ_z √r‖_HS` and `∑' n, formNormSq (Φ_z √r e_n)` from
     `BurnLowREnergy.burnlow_renergy_at`, plus per-vector `formNormSq ha (Φ_z (Sr h))` via
     `CentralSp1.formNormSq_apply_of_tsum_basis`;
   - `centralspacev4:localfuelcolumn`: `‖ouRep ha (Φ_z (Sr h)) (x(η))‖ ≤ L_Φc * ‖h‖` on
     `η ∈ [-(Z+1), Z+1]` via `GreenIdent.burnlow_local_split_at`;
   - `centralspacev4:localframecolumn`: `‖ouRep ha (𝒦_z (Sr h)) (x(η))‖ ≤ L_Kc * ‖h‖` on
     `η ∈ [-Z, Z]` via `CentralSp2.cold_sup_of_cut_source`, `CentralSp2.frameBreg_split_local_bound`,
     and `frameD_norm_le` + `bracket_eq`.
2. `pocket_resolvent_local_and_form_at`:
   - Combines `pocket_columns_local_at`, `CentralSp3.elimH_circle_bound`,
     `CentralSp2.scalar_local_and_form_bounds`, `CentralSp2.formNormSq_freeResolvent_le_two_div_a`,
     `CentralSp2.ouRep_freeResolvent_local_le`, and `CentralSp2.elimSol_local_and_form_bounds` to
     bound `‖ouRep ha (R z g).i (x(η))‖` and `formNormSq ha (R z g).i` explicitly.
-/
import ThermoBlowup.CentralSp3
import ThermoBlowup.BurnLowREnergy2
import ThermoBlowup.BurnLowLocalR
import ThermoBlowup.CPResolventFamily

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.CentralSp

section ArithHelpers

/-- `e^{a x² / 2} ≤ e² √a Ps` for `x ≤ 1 + (Z + |innerC0|) / Ps` when `a ≥ 800`,
`a * (Z + |innerC0|) ≤ Ps`, `√a e^{a/2} ≤ P_* ≤ 2 Ps`. -/
lemma exp_half_strip_le {a Ps Z x : ℝ} (ha800 : 800 ≤ a) (hPs : 0 < Ps)
    (hZ0 : 0 ≤ Z) (hPstar_lo : Real.sqrt a * Real.exp (a / 2) ≤ 2 * Ps)
    (haZ : a * (Z + |innerC0|) ≤ Ps) (hx0 : 0 ≤ x) (hx : x ≤ 1 + (Z + |innerC0|) / Ps) :
    Real.exp (a * x ^ 2 / 2) ≤ Real.exp 2 * Real.sqrt a * Ps := by
  have ha0 : 0 < a := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hδ0 : 0 ≤ (Z + |innerC0|) / Ps := by positivity
  have haδ : a * ((Z + |innerC0|) / Ps) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hPs]; exact haZ
  have hδ1 : (Z + |innerC0|) / Ps ≤ 1 := by nlinarith
  have hax2 : a * x ^ 2 / 2 ≤ a / 2 + 3 / 2 := by
    have hx2 : x ^ 2 ≤ (1 + (Z + |innerC0|) / Ps) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    have hsq : a * (1 + (Z + |innerC0|) / Ps) ^ 2 =
        a + 2 * (a * ((Z + |innerC0|) / Ps)) +
          (a * ((Z + |innerC0|) / Ps)) * ((Z + |innerC0|) / Ps) := by ring
    have h1 : (a * ((Z + |innerC0|) / Ps)) * ((Z + |innerC0|) / Ps) ≤ 1 * 1 :=
      mul_le_mul haδ hδ1 hδ0 zero_le_one
    have h2 : a * x ^ 2 ≤ a * (1 + (Z + |innerC0|) / Ps) ^ 2 :=
      mul_le_mul_of_nonneg_left hx2 ha0.le
    linarith
  have he_lo : Real.exp (a / 2) ≤ 2 * Ps / Real.sqrt a := by
    rw [le_div_iff₀ hsa, mul_comm]; exact hPstar_lo
  have h2le : 2 * Real.exp (3 / 2) / Real.sqrt a ≤ Real.exp 2 * Real.sqrt a := by
    rw [div_le_iff₀ hsa, mul_assoc, Real.mul_self_sqrt ha0.le]
    have he12 : Real.exp (3 / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    nlinarith [Real.exp_pos 2]
  calc Real.exp (a * x ^ 2 / 2) ≤ Real.exp (a / 2 + 3 / 2) := Real.exp_le_exp.mpr hax2
    _ = Real.exp (a / 2) * Real.exp (3 / 2) := Real.exp_add _ _
    _ ≤ (2 * Ps / Real.sqrt a) * Real.exp (3 / 2) :=
        mul_le_mul_of_nonneg_right he_lo (Real.exp_pos _).le
    _ = (2 * Real.exp (3 / 2) / Real.sqrt a) * Ps := by ring
    _ ≤ (Real.exp 2 * Real.sqrt a) * Ps := mul_le_mul_of_nonneg_right h2le hPs.le
    _ = Real.exp 2 * Real.sqrt a * Ps := by ring

/-- `e^{a x² / 4} ≤ e * a^{1/4} * √Ps` from `e^{a x² / 2} ≤ e² √a Ps`. -/
lemma exp_quarter_strip_le {a Ps x : ℝ} (ha : 0 < a) (_hPs : 0 < Ps)
    (h : Real.exp (a * x ^ 2 / 2) ≤ Real.exp 2 * Real.sqrt a * Ps) :
    Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps := by
  have h1 : Real.exp (a * x ^ 2 / 4) = Real.sqrt (Real.exp (a * x ^ 2 / 2)) := by
    rw [← Real.sqrt_sq (Real.exp_pos (a * x ^ 2 / 4)).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [h1]
  calc Real.sqrt (Real.exp (a * x ^ 2 / 2))
      ≤ Real.sqrt (Real.exp 2 * Real.sqrt a * Ps) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (Real.exp 2) * Real.sqrt (Real.sqrt a) * Real.sqrt Ps := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.exp_pos _).le]
    _ = Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps := by
        rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
          Real.sqrt_sq (Real.exp_pos 1).le]

/-- `a^2 / Ps ≤ ‖z‖`, `‖z‖ ≤ a / 16` gives global fuel point diagonal bound `Cglob ≤ C_pt * Ps`
from `CommonHyp.fuel_point_kernel`. -/
lemma fuel_point_pocket_arith {a Ps C₁ A B D₁ D₂ : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hPs1 : 1 ≤ Ps) (hC₁ : 0 ≤ C₁)
    (hzlo : a ^ 2 / Ps ≤ ‖z‖) (hzhi : ‖z‖ ≤ a / 16)
    (_hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hD₁0 : 0 ≤ D₁) (hD₂0 : 0 ≤ D₂)
    (hA : A ^ 8 ≤ 2 ^ 22 / a ^ 4) (hB : B ^ 4 ≤ 9 / a ^ 3)
    (hD₁ : D₁ ^ 4 ≤ 5 * a * C₁ ^ 4 / ‖z‖ ^ 4)
    (hD₂ : D₂ ^ 4 ≤ 116352 * (1 + C₁) ^ 4 / (a + ‖z‖) ^ 3) :
    A + (8 * a + ‖z‖) * B * (D₁ + D₂) ≤ (16 + 27 * C₁ + 288 * (1 + C₁)) * Ps := by
  have ha0 : 0 < a := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlo
  have hAle : A ≤ 16 := by
    have ha4 : 1 ≤ a ^ 4 := one_le_pow₀ ha1
    have h1 : A ^ 8 ≤ (16 : ℝ) ^ 8 := by
      calc A ^ 8 ≤ 2 ^ 22 / a ^ 4 := hA
        _ ≤ 2 ^ 22 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos ha4
        _ ≤ 16 ^ 8 := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  have hzinv : 1 / ‖z‖ ≤ Ps / a ^ 2 := by
    rw [div_le_div_iff₀ hzn (by positivity)]
    have := mul_le_mul_of_nonneg_left hzlo hPs0.le
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hPs0.ne'] at this
    linarith
  have hBD1 : a * B * D₁ ≤ 3 * C₁ * Ps := by
    have h4 : (a * B * D₁) ^ 4 ≤ (3 * C₁ * Ps) ^ 4 := by
      rw [show (a * B * D₁) ^ 4 = a ^ 4 * B ^ 4 * D₁ ^ 4 by ring]
      have hz4 : 1 / ‖z‖ ^ 4 ≤ (Ps / a ^ 2) ^ 4 := by
        rw [show 1 / ‖z‖ ^ 4 = (1 / ‖z‖) ^ 4 by ring]
        exact pow_le_pow_left₀ (by positivity) hzinv 4
      have hD1' : D₁ ^ 4 ≤ 5 * a * C₁ ^ 4 * (Ps / a ^ 2) ^ 4 := by
        rw [div_eq_mul_one_div] at hD₁
        exact hD₁.trans (mul_le_mul_of_nonneg_left hz4 (by positivity))
      have ha6 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
      calc a ^ 4 * B ^ 4 * D₁ ^ 4
          ≤ a ^ 4 * (9 / a ^ 3) * (5 * a * C₁ ^ 4 * (Ps / a ^ 2) ^ 4) := by gcongr
        _ = 45 * C₁ ^ 4 * Ps ^ 4 / a ^ 6 := by field_simp; ring
        _ ≤ 45 * C₁ ^ 4 * Ps ^ 4 / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos ha6
        _ ≤ (3 * C₁ * Ps) ^ 4 := by
            rw [div_one, mul_pow, mul_pow]
            nlinarith [pow_nonneg hC₁ 4, pow_nonneg hPs0.le 4]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have hBD2 : a * B * D₂ ≤ 32 * (1 + C₁) := by
    have h4 : (a * B * D₂) ^ 4 ≤ (32 * (1 + C₁)) ^ 4 := by
      rw [show (a * B * D₂) ^ 4 = a ^ 4 * B ^ 4 * D₂ ^ 4 by ring]
      have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
      have hD2' : D₂ ^ 4 ≤ 116352 * (1 + C₁) ^ 4 / a ^ 3 :=
        hD₂.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ ha0.le (by linarith [norm_nonneg z]) 3))
      calc a ^ 4 * B ^ 4 * D₂ ^ 4
          ≤ a ^ 4 * (9 / a ^ 3) * (116352 * (1 + C₁) ^ 4 / a ^ 3) := by gcongr
        _ = 1047168 * (1 + C₁) ^ 4 / a ^ 2 := by field_simp; ring
        _ ≤ 1047168 * (1 + C₁) ^ 4 / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos ha2
        _ ≤ (32 * (1 + C₁)) ^ 4 := by
            rw [div_one, mul_pow]
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + C₁) 4]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have h8z : 8 * a + ‖z‖ ≤ 9 * a := by linarith
  have hBsum : (8 * a + ‖z‖) * B * (D₁ + D₂) ≤ 9 * (a * B * D₁ + a * B * D₂) := by
    have : 0 ≤ B * (D₁ + D₂) := by positivity
    nlinarith
  have hA_Ps : A ≤ 16 * Ps := by nlinarith
  have hD2_Ps : 288 * (1 + C₁) ≤ 288 * (1 + C₁) * Ps := by nlinarith
  nlinarith

/-- Polynomial bound on `Mw * (3 * cpRG + 2 * cpRK)` on the pocket annulus:
if `a ≥ 1`, `1/2 ≤ ν < 1`, `‖z‖ ≤ a / 16`, `a² / Ps ≤ ‖z‖`, `Ps * ‖z‖ ≤ 14 a⁴ / (1 - ν)`,
`Rint = 1 + 800 Z Ps`, `Rm = 2 a C₀²`, `ρf ≤ 12 (1+C₁) / a`, `eR ≤ 130 (1+C₁)² / a`,
`δP ≤ 40 C₁ ‖z‖`, then `3 * cpRG + 2 * cpRK ≤ C_H / ‖z‖` with explicit polynomial `C_H`. -/
lemma elimH_row_poly_arith {a ν μ Ps Z C₁ τP : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (_hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (_hPs1 : 1 ≤ Ps) (hZ0 : 0 ≤ Z) (hC₁ : 0 ≤ C₁) (_hτP : 0 ≤ τP)
    (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 16) (hPt : Ps * ‖z‖ ≤ 14 * a ^ 4 / (1 - ν))
    {Rint Rm ρf eR δP : ℝ}
    (hRint : Rint = 1 + 800 * Z * Ps) (hRm : Rm = 2 * a * hermC a 0 ^ 2)
    (hρf : ρf = 12 * (1 + C₁) / a) (heR : eR = 130 * (1 + C₁) ^ 2 / a)
    (_hδP0 : 0 ≤ δP) (hδP : δP ≤ 40 * C₁ * ‖z‖) :
    3 * cpRG a Rint Rm z +
      2 * cpRK a ν μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z ≤
    (3 * Real.sqrt (72 * (a ^ 2 + 700 * Z * a ^ 5 / (1 - ν)) + 4 * a) +
      2 * (80 * (1 + C₁) * Real.sqrt (a ^ 2 + 700 * Z * a ^ 5 / (1 - ν)) +
        τP + Real.sqrt (2 * a) * (36 * (1 + C₁) + 40 * C₁))) / ‖z‖ := by
  have ha0 : 0 < a := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hC₀ : 0 < hermC a 0 := hermC_pos ha0 0
  set R_bd := a ^ 2 + 700 * Z * a ^ 5 / (1 - ν)
  have hR_bd0 : 0 ≤ R_bd := by positivity
  have hRint_z2 : Rint * ‖z‖ ^ 2 ≤ R_bd := by
    rw [hRint]
    exact R_t_le ha0 hν2 (norm_nonneg z) hzs hPt hZ0
  -- 1. `cpRG * ‖z‖ ≤ √(72 * R_bd + 4 * a)`
  have hRG : cpRG a Rint Rm z ≤ Real.sqrt (72 * R_bd + 4 * a) / ‖z‖ := by
    unfold cpRG
    rw [le_div_iff₀ hzn]
    have hmul_sq : Real.sqrt (72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2)) * ‖z‖ =
        Real.sqrt ((72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2) := by
      rw [Real.sqrt_mul (by rw [hRint, hRm]; positivity), Real.sqrt_sq hzn.le]
    rw [hmul_sq]
    apply Real.sqrt_le_sqrt
    have hrm_eq : 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2) * ‖z‖ ^ 2 = 4 * a := by
      rw [hRm]; field_simp; ring
    rw [add_mul, mul_assoc, hrm_eq]
    linarith only [hRint_z2]
  -- 2. `σ₀ = √Rm / C₀ = √(2 a)`
  have hσ₀ : Real.sqrt Rm / hermC a 0 = Real.sqrt (2 * a) := by
    rw [hRm, Real.sqrt_mul (by positivity), Real.sqrt_sq hC₀.le, mul_div_cancel_right₀ _ hC₀.ne']
  -- 3. `cpTR * ‖z‖ ≤ 80 * (1 + C₁) * √R_bd`
  have hTR : cpTR a ρf eR Rint ≤ 80 * (1 + C₁) * Real.sqrt R_bd / ‖z‖ := by
    unfold cpTR
    rw [le_div_iff₀ hzn]
    have h1 : Real.sqrt Rint * ‖z‖ ≤ Real.sqrt R_bd := by
      rw [← Real.sqrt_sq hzn.le, ← Real.sqrt_mul (by rw [hRint]; positivity)]
      exact Real.sqrt_le_sqrt hRint_z2
    have hpre : Real.sqrt (Real.sqrt (4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2))) ≤
        80 * (1 + C₁) := by
      have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha1
      have h4 : 4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2) ≤ (80 * (1 + C₁)) ^ 4 := by
        rw [hρf, heR]
        have heq : 4 * (4 * (12 * (1 + C₁) / a)) ^ 2 *
            (16 * (130 * (1 + C₁) ^ 2 / a) + a / 2 * (4 * (12 * (1 + C₁) / a)) ^ 2) =
            (9216 * 3232 * (1 + C₁) ^ 4) / a ^ 3 := by field_simp; ring
        rw [heq]
        calc 9216 * 3232 * (1 + C₁) ^ 4 / a ^ 3
            ≤ 9216 * 3232 * (1 + C₁) ^ 4 / 1 :=
              div_le_div_of_nonneg_left (by positivity) one_pos ha3
          _ ≤ (80 * (1 + C₁)) ^ 4 := by
              rw [div_one, mul_pow]
              have h4nn : (0 : ℝ) ≤ (1 + C₁) ^ 4 := by positivity
              have hnum : (9216 : ℝ) * 3232 ≤ 80 ^ 4 := by norm_num
              nlinarith only [h4nn, hnum]
      have h2 : Real.sqrt (4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2)) ≤
          (80 * (1 + C₁)) ^ 2 := by
        calc _ ≤ Real.sqrt ((80 * (1 + C₁)) ^ 4) := Real.sqrt_le_sqrt h4
          _ = Real.sqrt (((80 * (1 + C₁)) ^ 2) ^ 2) := by congr 1; ring
          _ = (80 * (1 + C₁)) ^ 2 := Real.sqrt_sq (by positivity)
      calc _ ≤ Real.sqrt ((80 * (1 + C₁)) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 80 * (1 + C₁) := Real.sqrt_sq (by positivity)
    rw [mul_assoc]
    exact mul_le_mul hpre h1 (by positivity) (by positivity)
  -- 4. `((1 - ν) * a * √2 + μ) * ρf ≤ 36 * (1 + C₁)`
  have hdρ : ((1 - ν) * a * Real.sqrt 2 + μ) * ρf ≤ 36 * (1 + C₁) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hcoef : (1 - ν) * a * Real.sqrt 2 + μ ≤ 3 * a := by
      have : (1 - ν) * Real.sqrt 2 ≤ 1 := by nlinarith
      nlinarith
    rw [hρf]
    calc ((1 - ν) * a * Real.sqrt 2 + μ) * (12 * (1 + C₁) / a)
        ≤ (3 * a) * (12 * (1 + C₁) / a) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = 36 * (1 + C₁) := by field_simp; ring
  -- 5. `σ₀ * δP / ‖z‖² ≤ √(2 a) * 40 * C₁ / ‖z‖`
  have hδterm : Real.sqrt (2 * a) * δP / ‖z‖ ^ 2 ≤ Real.sqrt (2 * a) * (40 * C₁) / ‖z‖ := by
    calc Real.sqrt (2 * a) * δP / ‖z‖ ^ 2
        ≤ Real.sqrt (2 * a) * (40 * C₁ * ‖z‖) / ‖z‖ ^ 2 := by gcongr
      _ = Real.sqrt (2 * a) * (40 * C₁) / ‖z‖ := by field_simp
  -- 6. Combine `cpRK`
  have hRK : cpRK a ν μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z ≤
      (80 * (1 + C₁) * Real.sqrt R_bd + τP + Real.sqrt (2 * a) * (36 * (1 + C₁) + 40 * C₁)) /
        ‖z‖ := by
    unfold cpRK
    rw [hσ₀]
    have hmid : (τP + Real.sqrt (2 * a) * (((1 - ν) * a * Real.sqrt 2 + μ) * ρf)) / ‖z‖ ≤
        (τP + Real.sqrt (2 * a) * (36 * (1 + C₁))) / ‖z‖ := by
      apply div_le_div_of_nonneg_right _ hzn.le
      have := mul_le_mul_of_nonneg_left hdρ (Real.sqrt_nonneg (2 * a))
      linarith only [this]
    have hsum : (80 * (1 + C₁) * Real.sqrt R_bd + τP +
          Real.sqrt (2 * a) * (36 * (1 + C₁) + 40 * C₁)) / ‖z‖ =
        80 * (1 + C₁) * Real.sqrt R_bd / ‖z‖ +
          (τP + Real.sqrt (2 * a) * (36 * (1 + C₁))) / ‖z‖ +
          Real.sqrt (2 * a) * (40 * C₁) / ‖z‖ := by ring
    linarith only [hTR, hmid, hδterm, hsum]
  have hcomb : (3 * Real.sqrt (72 * R_bd + 4 * a) +
        2 * (80 * (1 + C₁) * Real.sqrt R_bd + τP +
          Real.sqrt (2 * a) * (36 * (1 + C₁) + 40 * C₁))) / ‖z‖ =
      3 * (Real.sqrt (72 * R_bd + 4 * a) / ‖z‖) +
        2 * ((80 * (1 + C₁) * Real.sqrt R_bd + τP +
          Real.sqrt (2 * a) * (36 * (1 + C₁) + 40 * C₁)) / ‖z‖) := by ring
  linarith only [hRG, hRK, hcomb]

end ArithHelpers

section PocketPointwise

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 2400000 in
/-- **At-a-point localized column energy, local fuel column, and local frame column on the pocket
annulus** (`centralspacev4:fuelenergy`, `centralspacev4:localfuelcolumn`,
`centralspacev4:localframecolumn`). -/
theorem pocket_columns_local_at (Pr : CoupledProfile) {Ps ZW Z96 εW ε96 Cker Λ Crow Cglob Ncol M1
    Rtot Rtail DΦ : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (hPEc : Continuous Pr.E)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hz0 : z ≠ 0) (hzre : -(a / 16) ≤ z.re) (hzs : ‖z‖ ≤ a / 32)
    (hzlo : a ^ 2 / Ps ≤ ‖z‖) (hμP : Pr.μ * Ps ≤ 28 * a)
    (hPs1 : 1 ≤ Ps) (hE_all : ∀ x, Pr.E x ≤ ν * Ps ^ 2)
    (hΦnorm : ‖Φ z‖ ≤ Ps) (hDΦ0 : 0 ≤ DΦ)
    (hΦform : ∀ u, Φ z u ∈ formDomain ha ∧ formNormSq ha (Φ z u) ≤ DΦ * Ps ^ 2 * ‖u‖ ^ 2)
    -- `Z96` window inputs for `burnlow_renergy_at`
    (hZ96 : 23 ≤ Z96) (hZ96P : Z96 + 3 + |innerC0| ≤ Ps / 2)
    (haZ96 : 2 * a * (Z96 + 1) ≤ Ps)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hε96_0 : 0 ≤ ε96) (hcold96 : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z96)), Pr.E x ≤ ε96)
    (hser96 : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z96 + 1))) ≠ 0)
    (hev96 : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z96 + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z96 + 1)))‖ ≤ 8)
    (hεA96 : ε96 * Real.exp (8 + 6 * a) * (1 + 8 + 2 * a) ≤ 1 / 4)
    (hPbig96 : 3000 * (Z96 + 1) * (2 * 8 + 7 * a + 2) ≤ Ps)
    (hCglob0 : 0 ≤ Cglob)
    (hcol : ∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ j g) ∧
      ‖conjRep ha j y‖ ≤ Cglob)
    (hNcol0 : 0 ≤ Ncol) (hM10 : 0 ≤ M1)
    (hHS : BasisTrace.IsHS (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ≤ Ncol)
    (hm₁ : ‖(innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp
        ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗))‖ ≤ M1 / Ps)
    (hRtot0 : 0 ≤ Rtot) (hRtail0 : 0 ≤ Rtail)
    (hRi : IntegrableOn (fun x => (Pr.Sr (ν := ν) (by linarith)).f x ^ 2) (Ioi 0))
    (hRtot : ∫ x in Ioi 0, (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 ≤ Rtot * Ps)
    (hRtail : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z96,
      (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 ≤ Rtail)
    -- `ZW` window inputs for `burnlow_local_split_at` and `frameBreg_split_local_bound`
    (hZW : 23 ≤ ZW) (hZWP : ZW + 3 + |innerC0| ≤ Ps / 2)
    (haZW : 2 * a * (ZW + 1) ≤ Ps)
    (haZW_wide : a * (ZW + 1 + |innerC0|) ≤ Ps)
    (hPstar_lo : Real.sqrt a * Real.exp (a / 2) ≤ 2 * Ps)
    (hZW_loc : ZW + 1 + |innerC0| ≤ Ps / 100)
    (hεW0 : 0 ≤ εW) (hcoldW : ∀ x ∈ Icc 0 (xof Ps innerC0 (-ZW)), Pr.E x ≤ εW)
    (hεW_exp : εW ≤ Real.exp (-(42 * a)))
    (hserW : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(ZW + 1))) ≠ 0)
    (hevW : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(ZW + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(ZW + 1)))‖ ≤ 8)
    (hεAW : εW * Real.exp (8 + 6 * a) * (1 + 8 + 2 * a) ≤ 1 / 4)
    (hPbigW : 3000 * (ZW + 1) * (2 * 8 + 7 * a + 2) ≤ Ps)
    (hCrow0 : 0 ≤ Crow)
    (hrow : ∀ g : 𝓗, ∀ η ∈ Icc (-(ZW + 1)) (ZW + 1),
      ‖conjRep ha (Φ z g) (xof Ps innerC0 η)‖ ≤ Crow * ‖g‖)
    -- Pocket Kummer smallness at `xc = xof Ps innerC0 (-(ZW + 1))`
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ 1)
    (hb : ‖(z - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ ≤ 1 / 4)
    (hw : 16 * ‖(z - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ *
      kumW ((z - (Pr.μ : ℂ)) / (2 * (a : ℂ)))
        (a * xof Ps innerC0 (-(ZW + 1)) ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖(z - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ *
      kumG (a * xof Ps innerC0 (-(ZW + 1)) ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * xof Ps innerC0 (-(ZW + 1)) ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤
      (a * xof Ps innerC0 (-(ZW + 1)) ^ 2 / (2 * ν)) ^ 3)
    -- `Sr = s₁ + s₂` split on `[x(-ZW), x(ZW))`
    (s₁ s₂ : Mult)
    (hS : ∀ x, 0 < x → (Pr.Sr (ν := ν) (by linarith)).f x = s₁.f x + s₂.f x)
    (hΛ0 : 0 ≤ Λ) (hs₁0 : ∀ x, x < xof Ps innerC0 (-ZW) → s₁.f x = 0)
    (hs₁E : ∀ x, xof Ps innerC0 (-ZW) ≤ x → s₁.f x ^ 2 ≤ Λ * Pr.E x)
    (hs₂K : s₂.K ≤ Ps ^ (-(14 : ℝ)))
    -- Frame kernel bounds on `|w| = a / 32`
    (haB : 128 * (2 * (1 / 64 : ℝ) + 1) ≤ a)
    (haC : 2 * (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) ≤ a)
    (hCker0 : 0 ≤ Cker)
    (hW : ∀ w : ℂ, ‖w‖ = a / 32 → KummerFrame.wronskian a (w / (2 * (a : ℂ))) 1 ≠ 0)
    (hker : ∀ w : ℂ, ‖w‖ = a / 32 → ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ y : ℝ, 0 ≤ y →
      (y ≤ 1 / 2 → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤ Cker * a ^ 4) ∧
      (1 / 2 ≤ y → y ≤ x → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤ Cker) ∧
      (x ≤ y → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤
        Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)))) :
    let E_tot := 2016 * Real.exp 1 * (Z96 + 1) * Rtot + Cglob * Rtail +
      (|z.re| + (1 - ν) * a / 2 + Pr.μ) * Ncol ^ 2
    let M_loc := Real.exp 1 * Real.sqrt (Real.sqrt a) *
      (2 * Real.exp 1 * Real.sqrt (3024 * (ZW + 1)) * Real.sqrt (Λ / ν))
    let M_tail := Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps * Crow * Ps ^ (-(14 : ℝ))
    let L_Φc := M_loc + M_tail
    let M_E1 := Real.sqrt E_tot + 1
    let M_Y1 := Ncol + 1
    let M_Y2 := Ps ^ (-(13 : ℝ))
    let E_Y2 := DΦ * Ps ^ (-(26 : ℝ))
    let L_Kc :=
      M_loc +
      Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps * (2 * M_Y2 * (a + 1) + 2 * Real.sqrt E_Y2) +
      64 * Real.sqrt a * (M_Y1 + M_Y2) +
      2 * Cker * a ^ 4 * ((2 + 16 * Real.sqrt a) * M_loc) +
      12 * Cker * a * M_loc +
      16 * Cker * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) * M_E1 +
      10 ^ 5 * Cker * a * M_Y1 +
      Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
        (Real.exp 2 * Real.sqrt a * Ps) * M_Y2 +
      Real.sqrt a * (Real.sqrt 2 * M1 + 28 * Ncol)
    -- 1. `centralspacev4:fuelenergy`
    (BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp
          ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp
          ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ≤ Real.sqrt E_tot) ∧
    (Summable (fun n => formNormSq ha (Φ z (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)
        (hermiteBasis ha n)))) ∧
      ∑' n, formNormSq ha (Φ z (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)
        (hermiteBasis ha n))) ≤ 2 * E_tot) ∧
    (∀ h : 𝓗, Φ z ((Pr.Sr (ν := ν) (by linarith)).op h) ∈ formDomain ha ∧
      formNormSq ha (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)) ≤ 2 * E_tot * ‖h‖ ^ 2) ∧
    -- 2. `centralspacev4:localfuelcolumn`
    (∀ h : 𝓗, ∀ η ∈ Icc (-ZW) ZW,
      ‖ouRep ha (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)) (xof Ps innerC0 η)‖ ≤ L_Φc * ‖h‖) ∧
    -- 3. `centralspacev4:localframecolumn`
    (∀ h : 𝓗, ∀ η ∈ Icc (-ZW) ZW,
      ‖ouRep ha (Γ z ((Pr.Sr (ν := ν) (by linarith)).op h -
        Pr.ME.op (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)))) (xof Ps innerC0 η)‖ ≤ L_Kc * ‖h‖) := by
  intro E_tot M_loc M_tail L_Φc M_E1 M_Y1 M_Y2 E_Y2 L_Kc
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha400 : 400 ≤ a := by linarith only [ha800]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hμa : Pr.μ ≤ a := by linarith only [hμ1, ha1]
  have hz8 : -(a / 8) ≤ z.re := by linarith only [hzre, ha]
  have hzs2 : ‖z‖ ≤ a / 2 := by linarith only [hzs, ha]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set Sr := Pr.Sr hν0 with hSrd
  -- 1. `burnlow_renergy_at` with `N₀ = Ncol * √Ps`
  have hHS_scaled : BasisTrace.IsHS (hermiteBasis ha) ((Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha) ((Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)) ≤
        (Ncol * Real.sqrt Ps) / Real.sqrt Ps := by
    refine ⟨hHS.1, ?_⟩
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hPs0).ne']; exact hHS.2
  obtain ⟨-, hSE_HS, hD_sum⟩ := BurnLowREnergy.burnlow_renergy_at Pr ha ha400 hν1 hν2 hμ0 hμ1 hPEc
    HΦ hzΦ hzs hPs0 hZ96 hZ96P haZ96 hhot hε96_0 hcold96 (by norm_num) hser96 hev96 hεA96 hPbig96
    hCglob0 hcol (by positivity) hHS_scaled hRtot0 hRtail0 hRi hRtot hRtail
  have hEtot_eq : 2016 * Real.exp 1 * (Z96 + 1) * Rtot + Cglob * Rtail +
      (|z.re| + (1 - ν) * a / 2 + Pr.μ) * ((Ncol * Real.sqrt Ps) ^ 2 / Ps) = E_tot := by
    rw [mul_pow, Real.sq_sqrt hPs0.le, mul_div_cancel_right₀ _ hPs0.ne']
  rw [hEtot_eq] at hSE_HS hD_sum
  have hEtot0 : 0 ≤ E_tot := by
    have h1ν : 0 ≤ 1 - ν := by linarith only [hν2]
    have hZ96' : 0 ≤ Z96 + 1 := by linarith only [hZ96]
    dsimp only [E_tot]; positivity
  have hΦc_form : ∀ h : 𝓗, Φ z (Sr.op h) ∈ formDomain ha ∧
      formNormSq ha (Φ z (Sr.op h)) ≤ 2 * E_tot * ‖h‖ ^ 2 := by
    intro h
    exact formNormSq_apply_of_tsum_basis ha ((Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗))
      (by positivity) hD_sum.1 hD_sum.2
      (fun n => mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ (Sr.op (hermiteBasis ha n))⟩) h
  -- Geometry of the `ZW` window `[xc, x₂]`
  set xc : ℝ := xof Ps innerC0 (-(ZW + 1)) with hxcd
  set x₁ : ℝ := xof Ps innerC0 (-ZW) with hx₁d
  set x₂ : ℝ := xof Ps innerC0 ZW with hx₂d
  have hxc_lt : xc < x₁ := by
    simp only [hxcd, hx₁d, xof]
    have h1 := div_lt_div_of_pos_right (show -(ZW + 1) - innerC0 < -ZW - innerC0 by linarith only) hPs0
    linarith only [h1]
  have hx1_lt_x2 : x₁ < x₂ := by
    simp only [hx₁d, hx₂d, xof]
    have h1 := div_lt_div_of_pos_right (show -ZW - innerC0 < ZW - innerC0 by linarith only [hZW]) hPs0
    linarith only [h1]
  have hxc_lo : 3 / 4 ≤ xc := by
    simp only [hxcd, xof]
    have h1 : -(1 / 4 : ℝ) ≤ (-(ZW + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hZW_loc, le_abs_self innerC0, hPs0]
    linarith only [h1]
  have hxc1 : xc ≤ 1 := by
    simp only [hxcd, xof]
    have hc0 := innerC0_bounds
    have h1 : (-(ZW + 1) - innerC0) / Ps ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hZW, hc0.1]) hPs0.le
    linarith only [h1]
  have hx2_hi : x₂ ≤ 1 + 1 / 100 := by
    simp only [hx₂d, xof]
    have h1 : (ZW - innerC0) / Ps ≤ 1 / 100 := by
      rw [div_le_iff₀ hPs0]; linarith only [hZW_loc, neg_abs_le innerC0, hPs0]
    linarith only [h1]
  have hx_bound : ∀ η ∈ Icc (-(ZW + 1)) (ZW + 1),
      0 ≤ xof Ps innerC0 η ∧ xof Ps innerC0 η ≤ 1 + (ZW + 1 + |innerC0|) / Ps := by
    intro η hη
    constructor
    · have h1 : xc ≤ xof Ps innerC0 η := by
        simp only [hxcd, xof]
        have h2 := div_le_div_of_nonneg_right
          (show -(ZW + 1) - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
        linarith only [h2]
      linarith only [hxc_lo, h1]
    · simp only [xof]
      have h2 := div_le_div_of_nonneg_right
        (show η - innerC0 ≤ ZW + 1 + |innerC0| by linarith only [hη.2, neg_abs_le innerC0]) hPs0.le
      linarith only [h2]
  have hexp_half : ∀ η ∈ Icc (-(ZW + 1)) (ZW + 1),
      Real.exp (a * xof Ps innerC0 η ^ 2 / 2) ≤ Real.exp 2 * Real.sqrt a * Ps := fun η hη =>
    exp_half_strip_le ha800 hPs0 (by linarith only [hZW] : (0 : ℝ) ≤ ZW + 1) hPstar_lo haZW_wide
      (hx_bound η hη).1 (hx_bound η hη).2
  have hexp_qtr : ∀ η ∈ Icc (-(ZW + 1)) (ZW + 1),
      Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ≤
        Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps := fun η hη =>
    exp_quarter_strip_le ha hPs0 (hexp_half η hη)
  -- Helper: unconjugate `conjRep ha u x` to `ouRep ha u x`
  have hunconj : ∀ (u : 𝓗) (η : ℝ), η ∈ Icc (-(ZW + 1)) (ZW + 1) →
      ‖ouRep ha u (xof Ps innerC0 η)‖ ≤
        Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
          ‖conjRep ha u (xof Ps innerC0 η)‖ := by
    intro u η hη
    have hEq : ouRep ha u (xof Ps innerC0 η) =
        (Real.exp (a * xof Ps innerC0 η ^ 2 / 4) : ℂ) * conjRep ha u (xof Ps innerC0 η) := by
      unfold conjRep
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have : a * xof Ps innerC0 η ^ 2 / 4 + -(a * xof Ps innerC0 η ^ 2) / 4 = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hexp_qtr η hη) (norm_nonneg _)
  -- 2. Local fuel column for `Sr = s₁ + s₂` AND for `s₁` alone (`s₂ = 0`)
  have hloc_Sr : ∀ h : 𝓗, ∀ η ∈ Icc (-ZW) ZW,
      ‖ouRep ha (Φ z (Sr.op h)) (xof Ps innerC0 η)‖ ≤ L_Φc * ‖h‖ := by
    intro h η hη
    have hη' : η ∈ Icc (-(ZW + 1)) (ZW + 1) := ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
    have hconj := GreenIdent.burnlow_local_split_at Pr ha ha400 hν1 hν2 hμ0 hμ1 hPEc HΦ hzΦ hzs
      hPs0 hZW hZWP haZW hhot hεW0 hcoldW (by norm_num) hserW hevW hεAW hPbigW hCrow0 hrow
      Sr s₁ s₂ hS hΛ0 hs₁0 hs₁E h hη'
    refine (hunconj _ η hη').trans ?_
    have h1 : Real.sqrt (Λ * ‖h‖ ^ 2 / (ν * Ps)) =
        Real.sqrt (Λ / ν) * ‖h‖ / Real.sqrt Ps := by
      rw [show Λ * ‖h‖ ^ 2 / (ν * Ps) = (Λ / ν) * ‖h‖ ^ 2 / Ps by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg h)]
    have h2 : Crow * (s₂.K * ‖h‖) ≤ Crow * Ps ^ (-(14 : ℝ)) * ‖h‖ := by
      calc Crow * (s₂.K * ‖h‖) ≤ Crow * (Ps ^ (-(14 : ℝ)) * ‖h‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs₂K (norm_nonneg h)) hCrow0
        _ = Crow * Ps ^ (-(14 : ℝ)) * ‖h‖ := by ring
    have h3 : Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
          (2 * (Real.exp 1 * Real.sqrt (3024 * (ZW + 1)) * Real.sqrt (Λ * ‖h‖ ^ 2 / (ν * Ps))) +
            Crow * (s₂.K * ‖h‖)) ≤ L_Φc * ‖h‖ := by
      rw [h1]
      have hT1 : Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
          (2 * (Real.exp 1 * Real.sqrt (3024 * (ZW + 1)) *
            (Real.sqrt (Λ / ν) * ‖h‖ / Real.sqrt Ps))) = M_loc * ‖h‖ := by
        dsimp only [M_loc]; field_simp
      have hT2 : Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps * (Crow * (s₂.K * ‖h‖)) ≤
          M_tail * ‖h‖ := by
        dsimp only [M_tail]
        calc Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps * (Crow * (s₂.K * ‖h‖))
            ≤ Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
                (Crow * Ps ^ (-(14 : ℝ)) * ‖h‖) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      dsimp only [L_Φc]
      rw [mul_add, hT1]
      linarith only [hT2]
    exact (mul_le_mul_of_nonneg_left hconj (by positivity)).trans h3
  -- Local bound on `Y₁ = Φ z (s₁.op h)` over `[xc, x₂]`
  let sZero : Mult := ⟨fun _ => 0, measurable_const, 0, le_rfl, fun _ => by simp⟩
  have hloc_s1 : ∀ h : 𝓗, ∀ y ∈ Icc xc x₂, ‖ouRep ha (Φ z (s₁.op h)) y‖ ≤ M_loc * ‖h‖ := by
    intro h y hy
    set η := innerC0 + Ps * (y - 1) with hηd
    have hxy : xof Ps innerC0 η = y := by simp only [hηd, xof]; field_simp; ring
    have hη_lo : -(ZW + 1) ≤ η := by
      have h1 : xc ≤ xof Ps innerC0 η := by rw [hxy]; exact hy.1
      simp only [hxcd, xof] at h1
      have h2 := (div_le_div_iff_of_pos_right hPs0).mp
        (by linarith only [h1] : (-(ZW + 1) - innerC0) / Ps ≤ (η - innerC0) / Ps)
      linarith only [h2]
    have hη_hi : η ≤ ZW := by
      have h1 : xof Ps innerC0 η ≤ x₂ := by rw [hxy]; exact hy.2
      simp only [hx₂d, xof] at h1
      have h2 := (div_le_div_iff_of_pos_right hPs0).mp
        (by linarith only [h1] : (η - innerC0) / Ps ≤ (ZW - innerC0) / Ps)
      linarith only [h2]
    have hη' : η ∈ Icc (-(ZW + 1)) (ZW + 1) := ⟨hη_lo, by linarith only [hη_hi]⟩
    have hconj := GreenIdent.burnlow_local_split_at Pr ha ha400 hν1 hν2 hμ0 hμ1 hPEc HΦ hzΦ hzs
      hPs0 hZW hZWP haZW hhot hεW0 hcoldW (by norm_num) hserW hevW hεAW hPbigW hCrow0 hrow
      s₁ s₁ sZero (fun _ _ => (add_zero _).symm) hΛ0 hs₁0 hs₁E h hη'
    rw [show sZero.K = 0 from rfl, zero_mul, mul_zero, add_zero] at hconj
    rw [← hxy]
    refine (hunconj _ η hη').trans ?_
    have h1 : Real.sqrt (Λ * ‖h‖ ^ 2 / (ν * Ps)) =
        Real.sqrt (Λ / ν) * ‖h‖ / Real.sqrt Ps := by
      rw [show Λ * ‖h‖ ^ 2 / (ν * Ps) = (Λ / ν) * ‖h‖ ^ 2 / Ps by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg h)]
    refine (mul_le_mul_of_nonneg_left hconj (by positivity)).trans (le_of_eq ?_)
    rw [h1]; dsimp only [M_loc]; field_simp
  -- 3. Local frame column `𝒦_z (Sr h)` on `η ∈ [-ZW, ZW]`
  have hhotE : ∀ y ∈ Ioc x₂ (3 / 2), ν * Ps ^ 2 / 9 ≤ Pr.E y := by
    intro y hy
    set ηy := innerC0 + Ps * (y - 1)
    have hxy : xof Ps innerC0 ηy = y := by simp only [ηy, xof]; field_simp; ring
    have hηy0 : 0 ≤ ηy := by
      have h0 : xof Ps innerC0 0 ≤ x₂ := by
        simp only [hx₂d, xof]
        have h1 := div_le_div_of_nonneg_right (show 0 - innerC0 ≤ ZW - innerC0 by linarith only [hZW]) hPs0.le
        linarith only [h1]
      have h1 : xof Ps innerC0 0 ≤ xof Ps innerC0 ηy := by rw [hxy]; linarith only [h0, hy.1]
      simp only [xof] at h1
      have h2 := (div_le_div_iff_of_pos_right hPs0).mp
        (by linarith only [h1] : (0 - innerC0) / Ps ≤ (ηy - innerC0) / Ps)
      linarith only [h2]
    have hηyP : ηy ≤ Ps := by
      have h1 : (3 / 2 : ℝ) ≤ xof Ps innerC0 Ps := by
        simp only [xof]
        have h2 : (1 / 2 : ℝ) ≤ (Ps - innerC0) / Ps := by
          rw [le_div_iff₀ hPs0]; linarith only [hZW_loc, le_abs_self innerC0, hZW, hPs0]
        linarith only [h2]
      have h2 : xof Ps innerC0 ηy ≤ xof Ps innerC0 Ps := by rw [hxy]; exact hy.2.trans h1
      simp only [xof] at h2
      have h3 := (div_le_div_iff_of_pos_right hPs0).mp
        (by linarith only [h2] : (ηy - innerC0) / Ps ≤ (Ps - innerC0) / Ps)
      linarith only [h3]
    have hq := hhot ηy ⟨hηy0, hηyP⟩
    rw [hxy, le_div_iff₀ (by positivity)] at hq
    linarith only [hq]
  have hHlog : ‖freeH1 ν a (z - (Pr.μ : ℂ) - a) xc / freeH ν a (z - (Pr.μ : ℂ) - a) xc‖ ≤ 8 + 2 * a := by
    rw [freeH1_div_freeH hν0 hserW]
    refine (norm_add_le _ _).trans (add_le_add hevW ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hν0]
    have h1 : a * xc ≤ a * 1 := mul_le_mul_of_nonneg_left hxc1 ha.le
    have h2 : a ≤ 2 * a * ν := by linarith only [mul_le_mul_of_nonneg_left hν1 ha.le]
    linarith only [h1, h2]
  have hloc_K : ∀ h : 𝓗, ∀ η ∈ Icc (-ZW) ZW,
      ‖ouRep ha (Γ z (Sr.op h - Pr.ME.op (Φ z (Sr.op h)))) (xof Ps innerC0 η)‖ ≤ L_Kc * ‖h‖ := by
    intro h η hη
    set x := xof Ps innerC0 η with hxd
    have hη' : η ∈ Icc (-(ZW + 1)) (ZW + 1) := ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
    have hxcx : xc ≤ x := by
      simp only [hxcd, hxd, xof]
      have h1 := div_le_div_of_nonneg_right (show -(ZW + 1) - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
      linarith only [h1]
    have hxx2 : x ≤ x₂ := by
      simp only [hx₂d, hxd, xof]
      have h1 := div_le_div_of_nonneg_right (show η - innerC0 ≤ ZW - innerC0 by linarith only [hη.2]) hPs0.le
      linarith only [h1]
    have hx0 : 0 ≤ x := by linarith only [hxc_lo, hxcx]
    have hSsplit : Sr.op h = s₁.op h + s₂.op h := by
      have hpos : ∀ᵐ t ∂(ouMeasure a), 0 < t :=
        (ouMeasure_ac' a).ae_le (ae_restrict_mem measurableSet_Ioi)
      refine Lp.ext ?_
      filter_upwards [Sr.op_ae h, Lp.coeFn_add (s₁.op h) (s₂.op h), s₁.op_ae h, s₂.op_ae h, hpos]
        with t h1 h2 h3 h4 ht
      rw [h1, h2, Pi.add_apply, h3, h4, hS t ht]; push_cast; ring
    set Y₁ : 𝓗 := Φ z (s₁.op h)
    set Y₂ : 𝓗 := Φ z (s₂.op h)
    have hYsum : Φ z (Sr.op h) = Y₁ + Y₂ := by rw [hSsplit, map_add]
    have hY₁m : Y₁ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ (s₁.op h)⟩
    have hY₂m : Y₂ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ (s₂.op h)⟩
    -- Cold supremum bound on `Y₁`
    have hG0 : ∀ᵐ t ∂(ouMeasure a), t < x₁ → ((s₁.op h : 𝓗) : ℝ → ℂ) t = 0 := by
      filter_upwards [s₁.op_ae h] with t ht hlt
      rw [ht, hs₁0 t hlt, Complex.ofReal_zero, zero_mul]
    have hcold_Y1 : ∀ y ∈ Icc 0 xc, ‖ouRep ha Y₁ y‖ ≤ (2 + 16 * Real.sqrt a) * M_loc * ‖h‖ := by
      have hu_eq : z • ((⟨Y₁, HΦ.mem z hzΦ (s₁.op h)⟩ : ouDomain ha) : 𝓗) -
          commonLin ha hν1 hν2 Pr.Vm ⟨Y₁, HΦ.mem z hzΦ (s₁.op h)⟩ = s₁.op h :=
        HΦ.right z hzΦ (s₁.op h)
      have hcs := cold_sup_of_cut_source Pr ha ha1 hν1 hν2 hPEc ⟨Y₁, HΦ.mem z hzΦ (s₁.op h)⟩ hu_eq
        (by linarith only [hxc_lo]) hxc1 hxc_lt hG0 (fun t ht => hcoldW t ⟨ht.1, ht.2.trans hxc_lt.le⟩)
        hzL hb hw hB hsX hs3 hHlog hεW_exp
      intro y hy
      calc ‖ouRep ha Y₁ y‖ ≤ (2 + 16 * Real.sqrt a) * ‖ouRep ha Y₁ xc‖ := hcs y hy
        _ ≤ (2 + 16 * Real.sqrt a) * (M_loc * ‖h‖) :=
            mul_le_mul_of_nonneg_left (hloc_s1 h xc ⟨le_rfl, hxc_lt.le.trans hx1_lt_x2.le⟩) (by positivity)
        _ = (2 + 16 * Real.sqrt a) * M_loc * ‖h‖ := by ring
    -- `‖s₂.op h‖ ≤ Ps^{-14} ‖h‖`
    have hs₂_norm : ‖(s₂.op h : 𝓗)‖ ≤ Ps ^ (-(14 : ℝ)) * ‖h‖ := by
      have h1 := Mult.norm_op_le (μ := ouMeasure a) s₂
      calc ‖(s₂.op h : 𝓗)‖ ≤ ‖(s₂.op : 𝓗 →L[ℂ] 𝓗)‖ * ‖h‖ := (s₂.op : 𝓗 →L[ℂ] 𝓗).le_opNorm h
        _ ≤ s₂.K * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
        _ ≤ Ps ^ (-(14 : ℝ)) * ‖h‖ := mul_le_mul_of_nonneg_right hs₂K (norm_nonneg h)
    -- `‖Y₂‖ ≤ M_Y2 * ‖h‖`, `formNormSq Y₂ ≤ E_Y2 * ‖h‖²`
    have hY2_norm : ‖Y₂‖ ≤ M_Y2 * ‖h‖ := by
      calc ‖Y₂‖ ≤ ‖Φ z‖ * ‖(s₂.op h : 𝓗)‖ := (Φ z).le_opNorm _
        _ ≤ Ps * (Ps ^ (-(14 : ℝ)) * ‖h‖) :=
            mul_le_mul hΦnorm hs₂_norm (norm_nonneg _) hPs0.le
        _ = (Ps ^ (1 : ℝ) * Ps ^ (-(14 : ℝ))) * ‖h‖ := by rw [Real.rpow_one]; ring
        _ = M_Y2 * ‖h‖ := by rw [← Real.rpow_add hPs0]; norm_num [M_Y2]
    have hY2_form : formNormSq ha Y₂ ≤ E_Y2 * ‖h‖ ^ 2 := by
      refine (hΦform (s₂.op h)).2.trans ?_
      have hs2 : ‖(s₂.op h : 𝓗)‖ ^ 2 ≤ (Ps ^ (-(14 : ℝ)) * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hs₂_norm 2
      have hp : Ps ^ 2 * (Ps ^ (-(14 : ℝ))) ^ 2 = Ps ^ (-(26 : ℝ)) := by
        rw [← Real.rpow_natCast Ps 2, ← Real.rpow_natCast (Ps ^ (-(14 : ℝ))) 2,
          ← Real.rpow_mul hPs0.le, ← Real.rpow_add hPs0]
        norm_num
      calc DΦ * Ps ^ 2 * ‖(s₂.op h : 𝓗)‖ ^ 2
          ≤ DΦ * Ps ^ 2 * (Ps ^ (-(14 : ℝ)) * ‖h‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hs2 (by positivity)
        _ = DΦ * (Ps ^ 2 * (Ps ^ (-(14 : ℝ))) ^ 2) * ‖h‖ ^ 2 := by ring
        _ = E_Y2 * ‖h‖ ^ 2 := by rw [hp]
    -- `‖Y₁‖ ≤ M_Y1 * ‖h‖`, `‖SE Y₁‖ ≤ M_E1 * ‖h‖`
    have hΦSr_op : ‖(Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ Ncol :=
      (BasisTrace.IsHS.norm_le (hermiteBasis ha) hHS.1).trans hHS.2
    have hY1_norm : ‖Y₁‖ ≤ M_Y1 * ‖h‖ := by
      have h1 : Y₁ = Φ z (Sr.op h) - Y₂ := by rw [hYsum]; abel
      rw [h1]
      have hM2_le1 : M_Y2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      have hM2h : M_Y2 * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hM2_le1 (norm_nonneg h)
      calc ‖Φ z (Sr.op h) - Y₂‖ ≤ ‖Φ z (Sr.op h)‖ + ‖Y₂‖ := norm_sub_le _ _
        _ ≤ Ncol * ‖h‖ + M_Y2 * ‖h‖ :=
            add_le_add (((Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm h |>.trans
              (mul_le_mul_of_nonneg_right hΦSr_op (norm_nonneg h))) hY2_norm
        _ ≤ Ncol * ‖h‖ + 1 * ‖h‖ := add_le_add le_rfl hM2h
        _ = M_Y1 * ‖h‖ := by dsimp only [M_Y1]; ring
    have hSE_op : ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)‖ ≤
        Real.sqrt E_tot :=
      (BasisTrace.IsHS.norm_le (hermiteBasis ha) hSE_HS.1).trans hSE_HS.2
    have hSE_Y2 : ‖(Pr.SE.op Y₂ : 𝓗)‖ ≤ ‖h‖ := by
      have hSE_le : ∀ t, |Pr.SE.f t| ≤ Ps := fun t => by
        show |Real.sqrt (Pr.E t)| ≤ Ps
        rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq hPs0.le]
        exact Real.sqrt_le_sqrt ((hE_all t).trans (by
          have := mul_le_mul_of_nonneg_right hν2 (sq_nonneg Ps); linarith only [this]))
      have hSE_n : ‖(Pr.SE.op Y₂ : 𝓗)‖ ≤ Ps * ‖Y₂‖ := by
        have h1 : ∀ᵐ t ∂(ouMeasure a),
            ‖((Pr.SE.op Y₂ : 𝓗) : ℝ → ℂ) t‖ ≤ ‖(((Ps : ℂ) • Y₂ : 𝓗) : ℝ → ℂ) t‖ := by
          filter_upwards [Pr.SE.op_ae Y₂, Lp.coeFn_smul (Ps : ℂ) Y₂] with t h1 h2
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hPs0]
          exact mul_le_mul_of_nonneg_right (hSE_le t) (norm_nonneg _)
        have h2 : ‖(Pr.SE.op Y₂ : 𝓗)‖ ≤ ‖(Ps : ℂ) • Y₂‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) h1)
        rwa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0] at h2
      have hPsM2 : Ps * M_Y2 ≤ 1 := by
        calc Ps * M_Y2 = Ps ^ (1 : ℝ) * Ps ^ (-(13 : ℝ)) := by rw [Real.rpow_one]
          _ = Ps ^ ((1 : ℝ) + -(13 : ℝ)) := (Real.rpow_add hPs0 _ _).symm
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      calc ‖(Pr.SE.op Y₂ : 𝓗)‖ ≤ Ps * ‖Y₂‖ := hSE_n
        _ ≤ Ps * (M_Y2 * ‖h‖) := mul_le_mul_of_nonneg_left hY2_norm hPs0.le
        _ = (Ps * M_Y2) * ‖h‖ := by ring
        _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hPsM2 (norm_nonneg h)
        _ = ‖h‖ := one_mul _
    have hSE_Y1 : ‖(Pr.SE.op Y₁ : 𝓗)‖ ≤ M_E1 * ‖h‖ := by
      have h1 : (Pr.SE.op Y₁ : 𝓗) = Pr.SE.op (Φ z (Sr.op h)) - Pr.SE.op Y₂ := by
        rw [← map_sub, show Φ z (Sr.op h) - Y₂ = Y₁ by rw [hYsum]; abel]
      rw [h1]
      calc ‖(Pr.SE.op (Φ z (Sr.op h)) : 𝓗) - Pr.SE.op Y₂‖
          ≤ ‖(Pr.SE.op (Φ z (Sr.op h)) : 𝓗)‖ + ‖(Pr.SE.op Y₂ : 𝓗)‖ := norm_sub_le _ _
        _ ≤ Real.sqrt E_tot * ‖h‖ + ‖h‖ :=
            add_le_add ((((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm h
              |>.trans (mul_le_mul_of_nonneg_right hSE_op (norm_nonneg h))) hSE_Y2
        _ = M_E1 * ‖h‖ := by dsimp only [M_E1]; ring
    -- Apply `frameBreg_split_local_bound`
    have hBreg := frameBreg_split_local_bound Pr ha ha800 haB haC hν1 hν2 hμ0 hμ1 hCker0 hW hker
      hzs hPs0 (by linarith only [hxc_lo]) hxcx hxx2 (by linarith only [hx2_hi])
      (by linarith only [hxc_lo, hxcx]) (hxx2.trans hx2_hi)
      (hexp_half η hη') hhotE hY₁m hY₂m hcold_Y1 (hloc_s1 h) hSE_Y1 hY1_norm hY2_norm hY2_form
    -- Bound residue `z⁻¹ * ouRep (frameD (Φ z (Sr h))) x`
    have hD_norm : ‖frameD ha ν Pr.μ (Φ z (Sr.op h))‖ ≤
        (Real.sqrt 2 * M1 + 28 * Ncol) * ‖z‖ * ‖h‖ := by
      have h1 := frameD_norm_le ha hν2 hμ0 (Φ z (Sr.op h))
      have hm1_h : ‖⟪(hermiteBasis ha 1 : 𝓗), Φ z (Sr.op h)⟫_ℂ‖ ≤ M1 / Ps * ‖h‖ :=
        (((innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hm₁ (norm_nonneg h))
      have hm0_h : ‖⟪(hermiteBasis ha 0 : 𝓗), Φ z (Sr.op h)⟫_ℂ‖ ≤ Ncol * ‖h‖ := by
        have h0 := norm_inner_le_norm (𝕜 := ℂ) (hermiteBasis ha 0 : 𝓗) (Φ z (Sr.op h))
        rw [(hermiteBasis ha).orthonormal.1 0, one_mul] at h0
        exact h0.trans ((((Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hΦSr_op (norm_nonneg h)))
      have ha_le_sq : a ≤ a ^ 2 := by
        calc a = a * 1 := (mul_one a).symm
          _ ≤ a * a := mul_le_mul_of_nonneg_left ha1 ha.le
          _ = a ^ 2 := (sq a).symm
      have ha_Ps_z : a / Ps ≤ ‖z‖ :=
        (div_le_div_of_nonneg_right ha_le_sq hPs0.le).trans hzlo
      have hμ_z : Pr.μ ≤ 28 * ‖z‖ := by
        have hμsq : Pr.μ * a ^ 2 ≤ (28 * ‖z‖) * a ^ 2 := by
          have hzP : a ^ 2 ≤ ‖z‖ * Ps := (div_le_iff₀ hPs0).mp hzlo
          calc Pr.μ * a ^ 2 ≤ Pr.μ * (‖z‖ * Ps) := mul_le_mul_of_nonneg_left hzP hμ0
            _ = (Pr.μ * Ps) * ‖z‖ := by ring
            _ ≤ (28 * a) * ‖z‖ := mul_le_mul_of_nonneg_right hμP (norm_nonneg z)
            _ = (28 * ‖z‖) * a := by ring
            _ ≤ (28 * ‖z‖) * a ^ 2 := mul_le_mul_of_nonneg_left ha_le_sq (by positivity)
        exact le_of_mul_le_mul_right hμsq (sq_pos_of_pos ha)
      have hT1 : (1 - ν) * a * Real.sqrt 2 * ‖⟪(hermiteBasis ha 1 : 𝓗), Φ z (Sr.op h)⟫_ℂ‖ ≤
          Real.sqrt 2 * M1 * ‖z‖ * ‖h‖ := by
        have h1ν : 1 - ν ≤ 1 := by linarith only [hν1]
        have hstep1 : (1 - ν) * a * Real.sqrt 2 ≤ 1 * a * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1ν ha.le) (Real.sqrt_nonneg 2)
        calc (1 - ν) * a * Real.sqrt 2 * ‖⟪(hermiteBasis ha 1 : 𝓗), Φ z (Sr.op h)⟫_ℂ‖
            ≤ (1 * a * Real.sqrt 2) * (M1 / Ps * ‖h‖) :=
              mul_le_mul hstep1 hm1_h (norm_nonneg _) (by positivity)
          _ = Real.sqrt 2 * M1 * (a / Ps) * ‖h‖ := by ring
          _ ≤ Real.sqrt 2 * M1 * ‖z‖ * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha_Ps_z (by positivity)) (norm_nonneg h)
      have hT2 : Pr.μ * ‖⟪(hermiteBasis ha 0 : 𝓗), Φ z (Sr.op h)⟫_ℂ‖ ≤ 28 * Ncol * ‖z‖ * ‖h‖ := by
        calc Pr.μ * ‖⟪(hermiteBasis ha 0 : 𝓗), Φ z (Sr.op h)⟫_ℂ‖
            ≤ (28 * ‖z‖) * (Ncol * ‖h‖) :=
              mul_le_mul hμ_z hm0_h (norm_nonneg _) (by positivity)
          _ = 28 * Ncol * ‖z‖ * ‖h‖ := by ring
      have hsum : Real.sqrt 2 * M1 * ‖z‖ * ‖h‖ + 28 * Ncol * ‖z‖ * ‖h‖ =
          (Real.sqrt 2 * M1 + 28 * Ncol) * ‖z‖ * ‖h‖ := by ring
      linarith only [h1, hT1, hT2, hsum]
    have hD_loc : ‖z⁻¹ * ouRep ha (frameD ha ν Pr.μ (Φ z (Sr.op h))) x‖ ≤
        Real.sqrt a * (Real.sqrt 2 * M1 + 28 * Ncol) * ‖h‖ := by
      rw [norm_mul, norm_inv]
      have h1 := (norm_ouRep_frameD_le ha ha1 ν Pr.μ (Φ z (Sr.op h)) hx0).2
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hD_norm (Real.sqrt_nonneg a))
      calc ‖z‖⁻¹ * ‖ouRep ha (frameD ha ν Pr.μ (Φ z (Sr.op h))) x‖
          ≤ ‖z‖⁻¹ * (Real.sqrt a * ((Real.sqrt 2 * M1 + 28 * Ncol) * ‖z‖ * ‖h‖)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.sqrt a * (Real.sqrt 2 * M1 + 28 * Ncol) * ‖h‖ := by field_simp
    -- Combine `bracket_eq` = `frameBreg (Y₁ + Y₂) + z⁻¹ D (Φ z (Sr h))`
    have hKeq := bracket_eq Pr ha hν1 hν2 HΓ HΦ hzΓ hzΦ hz8 hz0 hzs2 (Sr.op h)
    have hBm := (frameBreg_form_bound ha hν1 hν2 hμ0 hμa z (hΦc_form h).1).1
    have hDm := (norm_ouRep_frameD_le ha ha1 ν Pr.μ (Φ z (Sr.op h)) hx0).1
    have hzDm := smul_mem_formDomain ha z⁻¹ hDm
    have hB_eq : frameBreg ha ν Pr.μ z (Φ z (Sr.op h)) = frameBreg ha ν Pr.μ z (Y₁ + Y₂) := by
      rw [hYsum]
    rw [hKeq, ouRep_add_of_mem ha hBm hzDm (add_mem_formDomain ha hBm hzDm) hx0,
      ouRep_smul_of_mem ha z⁻¹ hDm hzDm hx0, hB_eq]
    refine (norm_add_le _ _).trans ?_
    -- Simplify `hBreg` RHS using `hexp_qtr` and `hexp_half` and pull out `‖h‖`
    have hBreg' : ‖ouRep ha (frameBreg ha ν Pr.μ z (Y₁ + Y₂)) x‖ ≤
        (M_loc +
         Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
           (2 * M_Y2 * (a + 1) + 2 * Real.sqrt E_Y2) +
         64 * Real.sqrt a * (M_Y1 + M_Y2) +
         2 * Cker * a ^ 4 * ((2 + 16 * Real.sqrt a) * M_loc) +
         12 * Cker * a * M_loc +
         16 * Cker * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) * M_E1 +
         10 ^ 5 * Cker * a * M_Y1 +
         Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
           (Real.exp 2 * Real.sqrt a * Ps) * M_Y2) * ‖h‖ := by
      refine hBreg.trans ?_
      have hsq_EY2 : Real.sqrt (E_Y2 * ‖h‖ ^ 2) = Real.sqrt E_Y2 * ‖h‖ := by
        rw [Real.sqrt_mul (by dsimp only [E_Y2]; positivity), Real.sqrt_sq (norm_nonneg h)]
      rw [hsq_EY2]
      have hterm2 : Real.exp (a * x ^ 2 / 4) *
            (2 * (M_Y2 * ‖h‖) * (a + 1) + 2 * (Real.sqrt E_Y2 * ‖h‖)) ≤
          Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
            (2 * M_Y2 * (a + 1) + 2 * Real.sqrt E_Y2) * ‖h‖ := by
        have hfac : 2 * (M_Y2 * ‖h‖) * (a + 1) + 2 * (Real.sqrt E_Y2 * ‖h‖) =
            (2 * M_Y2 * (a + 1) + 2 * Real.sqrt E_Y2) * ‖h‖ := by ring
        rw [hfac, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hexp_qtr η hη') (by dsimp only [M_Y2]; positivity))
          (norm_nonneg h)
      have hterm8 : Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8 * Real.exp (a * x ^ 2)) *
            (M_Y2 * ‖h‖) ≤
          Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
            (Real.exp 2 * Real.sqrt a * Ps) * M_Y2 * ‖h‖ := by
        have hexp_sq : Real.exp (a * x ^ 2) = (Real.exp (a * x ^ 2 / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hsq8 : Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8 * Real.exp (a * x ^ 2)) ≤
            Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
              (Real.exp 2 * Real.sqrt a * Ps) := by
          rw [hexp_sq, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (hexp_half η hη') (Real.sqrt_nonneg _)
        calc Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8 * Real.exp (a * x ^ 2)) *
              (M_Y2 * ‖h‖)
            ≤ (Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
                (Real.exp 2 * Real.sqrt a * Ps)) * (M_Y2 * ‖h‖) :=
              mul_le_mul_of_nonneg_right hsq8 (by dsimp only [M_Y2]; positivity)
          _ = _ := by ring
      have hlin : (M_loc +
           Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
             (2 * M_Y2 * (a + 1) + 2 * Real.sqrt E_Y2) +
           64 * Real.sqrt a * (M_Y1 + M_Y2) +
           2 * Cker * a ^ 4 * ((2 + 16 * Real.sqrt a) * M_loc) +
           12 * Cker * a * M_loc +
           16 * Cker * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) * M_E1 +
           10 ^ 5 * Cker * a * M_Y1 +
           Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
             (Real.exp 2 * Real.sqrt a * Ps) * M_Y2) * ‖h‖ =
          M_loc * ‖h‖ +
          Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
            (2 * M_Y2 * (a + 1) + 2 * Real.sqrt E_Y2) * ‖h‖ +
          64 * Real.sqrt a * (M_Y1 * ‖h‖ + M_Y2 * ‖h‖) +
          2 * Cker * a ^ 4 * ((2 + 16 * Real.sqrt a) * M_loc * ‖h‖) +
          12 * Cker * a * (M_loc * ‖h‖) +
          16 * Cker * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) * (M_E1 * ‖h‖) +
          10 ^ 5 * Cker * a * (M_Y1 * ‖h‖) +
          Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
            (Real.exp 2 * Real.sqrt a * Ps) * M_Y2 * ‖h‖ := by ring
      rw [hlin]
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add le_rfl hterm2) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) hterm8
    have htot := add_le_add hBreg' hD_loc
    rw [← add_mul] at htot
    exact htot
  exact ⟨hSE_HS, hD_sum, hΦc_form, hloc_Sr, hloc_K⟩

/-- For `1 ≤ a`, `hermC a 0 ≤ 2`. -/
lemma hermC0_le_two {a : ℝ} (ha1 : 1 ≤ a) : hermC a 0 ≤ 2 := by
  have ha0 : 0 < a := by linarith
  have hsq : hermC a 0 ^ 2 ≤ 2 ^ 2 := by
    rw [hermC_sq ha0 0]
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hpi : Real.sqrt (2 * Real.pi) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_four]
    have hsa : 1 ≤ Real.sqrt a := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

/-- Pure real-arithmetic collapse of the column constants `E_tot`, `L_Φc`, `L_Kc` from
`pocket_columns_local_at` into explicit polynomials in `a + 1`. -/
lemma pocket_columns_poly_simplify {a ν Ps ZW Z96 Cker Λ Crow Cglob Ncol M1 Rtot Rtail DΦ μ
    KN KW C₁ cN cM1 : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (_hν2 : ν ≤ 1) (hPs1 : 1 ≤ Ps)
    (_hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hzs : ‖z‖ ≤ a / 32)
    (hKN0 : 0 ≤ KN) (hKW0 : 0 ≤ KW) (hC₁0 : 0 ≤ C₁) (hCker0 : 0 ≤ Cker)
    (hcN0 : 0 ≤ cN) (hcM10 : 0 ≤ cM1)
    (hZ96_0 : 0 ≤ Z96) (hZ96 : Z96 ≤ (KN + 96) * (a + 1))
    (hZW_0 : 0 ≤ ZW) (hZW : ZW + 1 ≤ (KW + 1) * (a + 1))
    (_hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * (ZW + 1))
    (hCrow0 : 0 ≤ Crow) (hCrow : Crow ≤ (2 * C₁ + 19 * (1 + C₁)) * (1 + Ps))
    (hCglob_tail : Cglob * Rtail ≤ 16 + 27 * C₁ + 288 * (1 + C₁))
    (hRtot0 : 0 ≤ Rtot) (hRtot : Rtot ≤ (1 + 800 * (KN + 96)) * (a + 1))
    (hNcol0 : 0 ≤ Ncol) (hNcol : Ncol ≤ cN * (a + 1))
    (hM10 : 0 ≤ M1) (hM1 : M1 ≤ cM1 * (a + 1) ^ 5)
    (hDΦ0 : 0 ≤ DΦ) (hDΦ : DΦ ≤ 8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2) :
    let E_tot := 2016 * Real.exp 1 * (Z96 + 1) * Rtot + Cglob * Rtail +
      (|z.re| + (1 - ν) * a / 2 + μ) * Ncol ^ 2
    let M_loc := Real.exp 1 * Real.sqrt (Real.sqrt a) *
      (2 * Real.exp 1 * Real.sqrt (3024 * (ZW + 1)) * Real.sqrt (Λ / ν))
    let M_tail := Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps * Crow * Ps ^ (-(14 : ℝ))
    let L_Φc := M_loc + M_tail
    let M_E1 := Real.sqrt E_tot + 1
    let M_Y1 := Ncol + 1
    let M_Y2 := Ps ^ (-(13 : ℝ))
    let E_Y2 := DΦ * Ps ^ (-(26 : ℝ))
    let L_Kc :=
      M_loc +
      Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps * (2 * M_Y2 * (a + 1) + 2 * Real.sqrt E_Y2) +
      64 * Real.sqrt a * (M_Y1 + M_Y2) +
      2 * Cker * a ^ 4 * ((2 + 16 * Real.sqrt a) * M_loc) +
      12 * Cker * a * M_loc +
      16 * Cker * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) * M_E1 +
      10 ^ 5 * Cker * a * M_Y1 +
      Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
        (Real.exp 2 * Real.sqrt a * Ps) * M_Y2 +
      Real.sqrt a * (Real.sqrt 2 * M1 + 28 * Ncol)
    let cE := 2016 * Real.exp 1 * (KN + 97) * (1 + 800 * (KN + 96)) +
      (16 + 27 * C₁ + 288 * (1 + C₁)) + 2 * cN ^ 2
    let cMloc := 320 * Real.exp 1 ^ 2 * (KW + 1)
    let cMtail := 2 * Real.exp 1 * (2 * C₁ + 19 * (1 + C₁))
    let cLΦc := cMloc + cMtail
    let cLKc := cMloc + 2 * Real.exp 1 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) +
      64 * (cN + 2) + 36 * Cker * cMloc + 12 * Cker * cMloc +
      16 * Cker * Real.sqrt (27 * Real.exp 2) * (Real.sqrt cE + 1) +
      10 ^ 5 * Cker * (cN + 1) +
      Real.sqrt (2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * Real.exp 2 +
      (Real.sqrt 2 * cM1 + 28 * cN)
    E_tot ≤ cE * (a + 1) ^ 3 ∧ L_Φc ≤ cLΦc * (a + 1) ^ 2 ∧ L_Kc ≤ cLKc * (a + 1) ^ 7 := by
  intro E_tot M_loc M_tail L_Φc M_E1 M_Y1 M_Y2 E_Y2 L_Kc cE cMloc cMtail cLΦc cLKc
  have ha0 : 0 < a := by linarith only [ha1]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  set A := a + 1 with hAd
  have hA1 : 1 ≤ A := by linarith only [ha1]
  have haA : a ≤ A := by linarith only
  have hpow : ∀ k m : ℕ, k ≤ m → A ^ k ≤ A ^ m := fun k m h => pow_le_pow_right₀ hA1 h
  have hsa_le : Real.sqrt a ≤ A := by
    calc Real.sqrt a ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1, hAd])
      _ = A := Real.sqrt_sq (by linarith only [hA1])
  have hssa_le : Real.sqrt (Real.sqrt a) ≤ A := by
    have h1 : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    calc Real.sqrt (Real.sqrt a) ≤ Real.sqrt (A ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hsa_le, h1, hA1])
      _ = A := Real.sqrt_sq (by linarith only [hA1])
  have hpow_A : ∀ k : ℕ, 1 ≤ A ^ k := fun k => one_le_pow₀ hA1
  -- 1. `E_tot ≤ cE * A ^ 3`
  have hE_le : E_tot ≤ cE * A ^ 3 := by
    have hZ96_1 : Z96 + 1 ≤ (KN + 97) * A := by nlinarith only [hZ96, hA1]
    have hT1 : 2016 * Real.exp 1 * (Z96 + 1) * Rtot ≤
        2016 * Real.exp 1 * (KN + 97) * (1 + 800 * (KN + 96)) * A ^ 3 := by
      have hA23 : A ^ 2 ≤ A ^ 3 := hpow 2 3 (by norm_num)
      calc 2016 * Real.exp 1 * (Z96 + 1) * Rtot
          ≤ 2016 * Real.exp 1 * ((KN + 97) * A) * ((1 + 800 * (KN + 96)) * A) := by
            have h1 : 0 ≤ 2016 * Real.exp 1 * (Z96 + 1) := by positivity
            have h2 := mul_le_mul hZ96_1 hRtot hRtot0 (by positivity)
            have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2016 * Real.exp 1 by positivity)
            linarith only [h3]
        _ = 2016 * Real.exp 1 * (KN + 97) * (1 + 800 * (KN + 96)) * A ^ 2 := by ring
        _ ≤ 2016 * Real.exp 1 * (KN + 97) * (1 + 800 * (KN + 96)) * A ^ 3 :=
            mul_le_mul_of_nonneg_left hA23 (by positivity)
    have hT2 : Cglob * Rtail ≤ (16 + 27 * C₁ + 288 * (1 + C₁)) * A ^ 3 := by
      calc Cglob * Rtail ≤ (16 + 27 * C₁ + 288 * (1 + C₁)) * 1 := by linarith only [hCglob_tail]
        _ ≤ (16 + 27 * C₁ + 288 * (1 + C₁)) * A ^ 3 :=
            mul_le_mul_of_nonneg_left (hpow_A 3) (by positivity)
    have hT3 : (|z.re| + (1 - ν) * a / 2 + μ) * Ncol ^ 2 ≤ 2 * cN ^ 2 * A ^ 3 := by
      have hre : |z.re| ≤ a / 32 := (Complex.abs_re_le_norm z).trans hzs
      have h1ν : 1 - ν ≤ 1 / 2 := by linarith only [hν1]
      have hcoef : |z.re| + (1 - ν) * a / 2 + μ ≤ 2 * A := by nlinarith only [hre, h1ν, hμ1, ha1, hAd]
      have hN2 : Ncol ^ 2 ≤ (cN * A) ^ 2 := pow_le_pow_left₀ hNcol0 hNcol 2
      calc (|z.re| + (1 - ν) * a / 2 + μ) * Ncol ^ 2
          ≤ (2 * A) * (cN * A) ^ 2 := mul_le_mul hcoef hN2 (sq_nonneg _) (by positivity)
        _ = 2 * cN ^ 2 * A ^ 3 := by ring
    dsimp only [E_tot, cE]
    have hsum : (2016 * Real.exp 1 * (KN + 97) * (1 + 800 * (KN + 96)) +
          (16 + 27 * C₁ + 288 * (1 + C₁)) + 2 * cN ^ 2) * A ^ 3 =
        2016 * Real.exp 1 * (KN + 97) * (1 + 800 * (KN + 96)) * A ^ 3 +
        (16 + 27 * C₁ + 288 * (1 + C₁)) * A ^ 3 + 2 * cN ^ 2 * A ^ 3 := by ring
    rw [hsum]
    exact add_le_add (add_le_add hT1 hT2) hT3
  -- 2. `M_loc ≤ cMloc * A ^ 2` and `M_tail ≤ cMtail * A`
  have hMloc_le : M_loc ≤ cMloc * A ^ 2 := by
    have hΛν : Λ / ν ≤ 8 * (ZW + 1) := by
      rw [div_le_iff₀ hν0]; nlinarith only [hΛ, hν1, hZW_0]
    have hprod : Real.sqrt (3024 * (ZW + 1)) * Real.sqrt (Λ / ν) ≤ 160 * (ZW + 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (3024 * (ZW + 1) * (Λ / ν))
          ≤ Real.sqrt (3024 * (ZW + 1) * (8 * (ZW + 1))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΛν (by positivity))
        _ ≤ Real.sqrt ((160 * (ZW + 1)) ^ 2) := by
            apply Real.sqrt_le_sqrt
            have hsq : (160 * (ZW + 1)) ^ 2 = 25600 * (ZW + 1) ^ 2 := by ring
            have hsq2 : 3024 * (ZW + 1) * (8 * (ZW + 1)) = 24192 * (ZW + 1) ^ 2 := by ring
            rw [hsq, hsq2]; nlinarith only [sq_nonneg (ZW + 1)]
        _ = 160 * (ZW + 1) := Real.sqrt_sq (by positivity)
    dsimp only [M_loc, cMloc]
    calc Real.exp 1 * Real.sqrt (Real.sqrt a) *
          (2 * Real.exp 1 * Real.sqrt (3024 * (ZW + 1)) * Real.sqrt (Λ / ν))
        = 2 * Real.exp 1 ^ 2 * Real.sqrt (Real.sqrt a) *
            (Real.sqrt (3024 * (ZW + 1)) * Real.sqrt (Λ / ν)) := by ring
      _ ≤ 2 * Real.exp 1 ^ 2 * A * (160 * (ZW + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hssa_le (by positivity)) hprod
            (by positivity) (by positivity)
      _ ≤ 2 * Real.exp 1 ^ 2 * A * (160 * ((KW + 1) * A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZW (by norm_num)) (by positivity)
      _ = 320 * Real.exp 1 ^ 2 * (KW + 1) * A ^ 2 := by ring
  have hPs_125 : Real.sqrt Ps * Ps ^ (-(13 : ℝ)) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hPs0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
  have hPs_135 : Real.sqrt Ps * (1 + Ps) * Ps ^ (-(14 : ℝ)) ≤ 2 := by
    have h1 : Real.sqrt Ps * Ps ^ (-(14 : ℝ)) ≤ 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hPs0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    have h2 : Real.sqrt Ps * Ps * Ps ^ (-(14 : ℝ)) ≤ 1 := by
      calc Real.sqrt Ps * Ps * Ps ^ (-(14 : ℝ))
          = Ps ^ (1 / 2 : ℝ) * Ps ^ (1 : ℝ) * Ps ^ (-(14 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = Ps ^ ((1 / 2 : ℝ) + 1 + -(14 : ℝ)) := by
            rw [← Real.rpow_add hPs0, ← Real.rpow_add hPs0]
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    have hexp : Real.sqrt Ps * (1 + Ps) * Ps ^ (-(14 : ℝ)) =
        Real.sqrt Ps * Ps ^ (-(14 : ℝ)) + Real.sqrt Ps * Ps * Ps ^ (-(14 : ℝ)) := by ring
    linarith only [h1, h2, hexp]
  have hMtail_le : M_tail ≤ cMtail * A := by
    dsimp only [M_tail, cMtail]
    calc Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps * Crow * Ps ^ (-(14 : ℝ))
        = Real.exp 1 * Real.sqrt (Real.sqrt a) * (Real.sqrt Ps * Crow * Ps ^ (-(14 : ℝ))) := by ring
      _ ≤ Real.exp 1 * A *
            (Real.sqrt Ps * ((2 * C₁ + 19 * (1 + C₁)) * (1 + Ps)) * Ps ^ (-(14 : ℝ))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hssa_le (Real.exp_pos _).le) _
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCrow (Real.sqrt_nonneg _)) (Real.rpow_nonneg hPs0.le _)
      _ = Real.exp 1 * (2 * C₁ + 19 * (1 + C₁)) * A *
            (Real.sqrt Ps * (1 + Ps) * Ps ^ (-(14 : ℝ))) := by ring
      _ ≤ Real.exp 1 * (2 * C₁ + 19 * (1 + C₁)) * A * 2 :=
          mul_le_mul_of_nonneg_left hPs_135 (by positivity)
      _ = 2 * Real.exp 1 * (2 * C₁ + 19 * (1 + C₁)) * A := by ring
  have hLΦc_le : L_Φc ≤ cLΦc * A ^ 2 := by
    have hMtail2 : M_tail ≤ cMtail * A ^ 2 :=
      hMtail_le.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hA1]) (by dsimp only [cMtail]; positivity))
    dsimp only [L_Φc, cLΦc]; rw [add_mul]; exact add_le_add hMloc_le hMtail2
  -- 3. `L_Kc ≤ cLKc * A ^ 7`
  have hLKc_le : L_Kc ≤ cLKc * A ^ 7 := by
    have hK1 : M_loc ≤ cMloc * A ^ 7 :=
      hMloc_le.trans (mul_le_mul_of_nonneg_left (hpow 2 7 (by norm_num)) (by dsimp only [cMloc]; positivity))
    have hK2 : Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps *
          (2 * M_Y2 * A + 2 * Real.sqrt E_Y2) ≤
        2 * Real.exp 1 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) * A ^ 7 := by
      have hsq_EY2 : Real.sqrt E_Y2 ≤ Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2) * M_Y2 := by
        dsimp only [E_Y2, M_Y2]
        have hp26 : Ps ^ (-(26 : ℝ)) = (Ps ^ (-(13 : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast (Ps ^ (-(13 : ℝ))) 2, ← Real.rpow_mul hPs0.le]; norm_num
        rw [hp26, Real.sqrt_mul hDΦ0, Real.sqrt_sq (Real.rpow_nonneg hPs0.le _)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hDΦ) (Real.rpow_nonneg hPs0.le _)
      have hbr : 2 * M_Y2 * A + 2 * Real.sqrt E_Y2 ≤
          2 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) * A * M_Y2 := by
        have h1 : 2 * Real.sqrt E_Y2 ≤ 2 * (Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2) * M_Y2) :=
          mul_le_mul_of_nonneg_left hsq_EY2 (by norm_num)
        have h2 : 2 * (Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2) * M_Y2) ≤
            2 * (Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2) * M_Y2) * A :=
          le_mul_of_one_le_right (by dsimp only [M_Y2]; positivity) hA1
        linarith only [h1, h2]
      calc Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps * (2 * M_Y2 * A + 2 * Real.sqrt E_Y2)
          ≤ Real.exp 1 * A * Real.sqrt Ps *
              (2 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) * A * M_Y2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hssa_le (Real.exp_pos _).le)
              (Real.sqrt_nonneg _)) hbr (by dsimp only [M_Y2, E_Y2]; positivity) (by positivity)
        _ = 2 * Real.exp 1 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) * A ^ 2 *
              (Real.sqrt Ps * M_Y2) := by ring
        _ ≤ 2 * Real.exp 1 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) * A ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hPs_125 (by positivity)
        _ ≤ 2 * Real.exp 1 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) * A ^ 7 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (hpow 2 7 (by norm_num)) (by positivity)
    have hK3 : 64 * Real.sqrt a * (M_Y1 + M_Y2) ≤ 64 * (cN + 2) * A ^ 7 := by
      have hM2_1 : M_Y2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      have hsum12 : M_Y1 + M_Y2 ≤ (cN + 2) * A := by
        dsimp only [M_Y1]; nlinarith only [hNcol, hM2_1, hA1]
      calc 64 * Real.sqrt a * (M_Y1 + M_Y2)
          ≤ 64 * A * ((cN + 2) * A) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsa_le (by norm_num)) hsum12
              (by dsimp only [M_Y1, M_Y2]; positivity) (by positivity)
        _ = 64 * (cN + 2) * A ^ 2 := by ring
        _ ≤ 64 * (cN + 2) * A ^ 7 := mul_le_mul_of_nonneg_left (hpow 2 7 (by norm_num)) (by positivity)
    have hK4 : 2 * Cker * a ^ 4 * ((2 + 16 * Real.sqrt a) * M_loc) ≤ 36 * Cker * cMloc * A ^ 7 := by
      have ha4 : a ^ 4 ≤ A ^ 4 := pow_le_pow_left₀ ha0.le haA 4
      have h18 : 2 + 16 * Real.sqrt a ≤ 18 * A := by linarith only [hsa_le, hA1]
      calc 2 * Cker * a ^ 4 * ((2 + 16 * Real.sqrt a) * M_loc)
          ≤ 2 * Cker * A ^ 4 * ((18 * A) * (cMloc * A ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha4 (by positivity))
              (mul_le_mul h18 hMloc_le (by dsimp only [M_loc]; positivity) (by positivity))
              (by dsimp only [M_loc]; positivity) (by positivity)
        _ = 36 * Cker * cMloc * A ^ 7 := by ring
    have hK5 : 12 * Cker * a * M_loc ≤ 12 * Cker * cMloc * A ^ 7 := by
      calc 12 * Cker * a * M_loc ≤ 12 * Cker * A * (cMloc * A ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left haA (by positivity)) hMloc_le
              (by dsimp only [M_loc]; positivity) (by positivity)
        _ = 12 * Cker * cMloc * A ^ 3 := by ring
        _ ≤ 12 * Cker * cMloc * A ^ 7 :=
            mul_le_mul_of_nonneg_left (hpow 3 7 (by norm_num)) (by dsimp only [cMloc]; positivity)
    have hK6 : 16 * Cker * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) * M_E1 ≤
        16 * Cker * Real.sqrt (27 * Real.exp 2) * (Real.sqrt cE + 1) * A ^ 7 := by
      have hsq_aP : Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) ≤ Real.sqrt (27 * Real.exp 2) * A := by
        have h1 : 27 * Real.exp 2 * Real.sqrt a / Ps ≤ 27 * Real.exp 2 * A ^ 2 := by
          calc 27 * Real.exp 2 * Real.sqrt a / Ps
              ≤ 27 * Real.exp 2 * Real.sqrt a / 1 :=
                div_le_div_of_nonneg_left (by positivity) one_pos hPs1
            _ = 27 * Real.exp 2 * Real.sqrt a := div_one _
            _ ≤ 27 * Real.exp 2 * A ^ 2 :=
                mul_le_mul_of_nonneg_left (hsa_le.trans (by nlinarith only [hA1])) (by positivity)
        calc Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps)
            ≤ Real.sqrt (27 * Real.exp 2 * A ^ 2) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt (27 * Real.exp 2) * A := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith only [hA1])]
      have hME1 : M_E1 ≤ (Real.sqrt cE + 1) * A ^ 2 := by
        have hsqE : Real.sqrt E_tot ≤ Real.sqrt cE * A ^ 2 := by
          have hcE0 : 0 ≤ cE := by dsimp only [cE]; positivity
          calc Real.sqrt E_tot ≤ Real.sqrt (cE * A ^ 3) := Real.sqrt_le_sqrt hE_le
            _ ≤ Real.sqrt (cE * A ^ 4) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hpow 3 4 (by norm_num)) hcE0)
            _ = Real.sqrt (cE * (A ^ 2) ^ 2) := by congr 1; ring
            _ = Real.sqrt cE * A ^ 2 := by rw [Real.sqrt_mul hcE0, Real.sqrt_sq (sq_nonneg A)]
        dsimp only [M_E1]; nlinarith only [hsqE, hpow_A 2]
      calc 16 * Cker * a * Real.sqrt (27 * Real.exp 2 * Real.sqrt a / Ps) * M_E1
          ≤ 16 * Cker * A * (Real.sqrt (27 * Real.exp 2) * A) * ((Real.sqrt cE + 1) * A ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left haA (by positivity)) hsq_aP
              (Real.sqrt_nonneg _) (by positivity)) hME1 (by dsimp only [M_E1]; positivity) (by positivity)
        _ = 16 * Cker * Real.sqrt (27 * Real.exp 2) * (Real.sqrt cE + 1) * A ^ 4 := by ring
        _ ≤ 16 * Cker * Real.sqrt (27 * Real.exp 2) * (Real.sqrt cE + 1) * A ^ 7 :=
            mul_le_mul_of_nonneg_left (hpow 4 7 (by norm_num)) (by positivity)
    have hK7 : 10 ^ 5 * Cker * a * M_Y1 ≤ 10 ^ 5 * Cker * (cN + 1) * A ^ 7 := by
      have hMY1 : M_Y1 ≤ (cN + 1) * A := by dsimp only [M_Y1]; nlinarith only [hNcol, hA1]
      calc 10 ^ 5 * Cker * a * M_Y1
          ≤ 10 ^ 5 * Cker * A * ((cN + 1) * A) :=
            mul_le_mul (mul_le_mul_of_nonneg_left haA (by positivity)) hMY1
              (by dsimp only [M_Y1]; positivity) (by positivity)
        _ = 10 ^ 5 * Cker * (cN + 1) * A ^ 2 := by ring
        _ ≤ 10 ^ 5 * Cker * (cN + 1) * A ^ 7 :=
            mul_le_mul_of_nonneg_left (hpow 2 7 (by norm_num)) (by positivity)
    have hK8 : Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
          (Real.exp 2 * Real.sqrt a * Ps) * M_Y2 ≤
        Real.sqrt (2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * Real.exp 2 * A ^ 7 := by
      have hsq8 : Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) ≤
          Real.sqrt (2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * A ^ 4 := by
        rw [show a ^ 8 = (a ^ 4) ^ 2 by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le haA 4) (Real.sqrt_nonneg _)
      have hPs12 : Ps * M_Y2 ≤ 1 := by
        calc Ps * M_Y2 = Ps ^ (1 : ℝ) * Ps ^ (-(13 : ℝ)) := by rw [Real.rpow_one]
          _ = Ps ^ ((1 : ℝ) + -(13 : ℝ)) := (Real.rpow_add hPs0 _ _).symm
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      calc Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
            (Real.exp 2 * Real.sqrt a * Ps) * M_Y2
          = Real.sqrt ((2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * a ^ 8) *
              (Real.exp 2 * Real.sqrt a) * (Ps * M_Y2) := by ring
        _ ≤ (Real.sqrt (2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * A ^ 4) *
              (Real.exp 2 * A) * 1 :=
            mul_le_mul (mul_le_mul hsq8 (mul_le_mul_of_nonneg_left hsa_le (Real.exp_pos _).le)
              (by positivity) (by positivity)) hPs12 (by dsimp only [M_Y2]; positivity) (by positivity)
        _ = Real.sqrt (2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * Real.exp 2 * A ^ 5 := by ring
        _ ≤ Real.sqrt (2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * Real.exp 2 * A ^ 7 :=
            mul_le_mul_of_nonneg_left (hpow 5 7 (by norm_num)) (by positivity)
    have hK9 : Real.sqrt a * (Real.sqrt 2 * M1 + 28 * Ncol) ≤
        (Real.sqrt 2 * cM1 + 28 * cN) * A ^ 7 := by
      have hA15 : A ≤ A ^ 5 := by simpa only [pow_one] using hpow 1 5 (by norm_num)
      have hNcol5 : Ncol ≤ cN * A ^ 5 := hNcol.trans (mul_le_mul_of_nonneg_left hA15 hcN0)
      have hbr : Real.sqrt 2 * M1 + 28 * Ncol ≤ (Real.sqrt 2 * cM1 + 28 * cN) * A ^ 5 := by
        have h1 := mul_le_mul_of_nonneg_left hM1 (Real.sqrt_nonneg 2)
        have h2 := mul_le_mul_of_nonneg_left hNcol5 (show (0 : ℝ) ≤ 28 by norm_num)
        linarith only [h1, h2]
      calc Real.sqrt a * (Real.sqrt 2 * M1 + 28 * Ncol)
          ≤ A * ((Real.sqrt 2 * cM1 + 28 * cN) * A ^ 5) :=
            mul_le_mul hsa_le hbr (by positivity) (by positivity)
        _ = (Real.sqrt 2 * cM1 + 28 * cN) * A ^ 6 := by ring
        _ ≤ (Real.sqrt 2 * cM1 + 28 * cN) * A ^ 7 :=
            mul_le_mul_of_nonneg_left (hpow 6 7 (by norm_num)) (by positivity)
    have hsum : cLKc * A ^ 7 =
        cMloc * A ^ 7 +
        2 * Real.exp 1 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) * A ^ 7 +
        64 * (cN + 2) * A ^ 7 +
        36 * Cker * cMloc * A ^ 7 +
        12 * Cker * cMloc * A ^ 7 +
        16 * Cker * Real.sqrt (27 * Real.exp 2) * (Real.sqrt cE + 1) * A ^ 7 +
        10 ^ 5 * Cker * (cN + 1) * A ^ 7 +
        Real.sqrt (2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * Real.exp 2 * A ^ 7 +
        (Real.sqrt 2 * cM1 + 28 * cN) * A ^ 7 := by dsimp only [cLKc]; ring
    dsimp only [L_Kc]; rw [hsum]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add (add_le_add hK1 hK2) hK3) hK4) hK5) hK6) hK7) hK8) hK9
  exact ⟨hE_le, hLΦc_le, hLKc_le⟩

/-- Explicit polynomial constants for the pocket-annulus local and physical-derivative bounds. -/
noncomputable def pocketCR (ν KN : ℝ) : ℝ := 1 + 700 * (KN + 96) / (1 - ν)

noncomputable def pocketCRow (ν KN C₁ cτ : ℝ) : ℝ :=
  3 * Real.sqrt (72 * pocketCR ν KN + 4) +
    2 * (80 * (1 + C₁) * Real.sqrt (pocketCR ν KN) + cτ + 2 * (36 * (1 + C₁) + 40 * C₁))

noncomputable def pocketCH (ν KN C₁ cτ cM : ℝ) : ℝ := cM * pocketCRow ν KN C₁ cτ

noncomputable def pocketKLoc (ν KN C₁ Cg cτ cM cLΦc cLKc : ℝ) : ℝ :=
  let cEexp := 14 * Real.exp 1 / (1 - ν)
  let cCR := 72 * (1 + C₁) * cEexp
  let cCF := 2 * C₁ * (1 + 4 * Real.exp 1 * Real.sqrt 2 * Cg)
  let cCB := 2 * C₁ * (1 + 16 * Real.exp 1 * Real.sqrt 2 * Cg)
  let cLΓ := 1 + 8 * cEexp
  let cLΦ := cCF + cCR
  let cLK := 4 * cCR + cCB + (36 * (1 + C₁) + 40 * C₁)
  let cH := pocketCH ν KN C₁ cτ cM
  cLΦ + cLΦc * cH + 3 * cLΓ + 2 * cLK + cLKc * cH

noncomputable def pocketKD (ν KN C₁ cτ cM cE : ℝ) : ℝ :=
  Real.sqrt (72 + 512 * (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2) +
    64 * cE * pocketCH ν KN C₁ cτ cM ^ 2)

lemma pocketCR_nonneg {ν KN : ℝ} (hν2 : ν < 1) (hKN0 : 0 ≤ KN) : 0 ≤ pocketCR ν KN := by
  unfold pocketCR
  have h1ν : 0 < 1 - ν := by linarith
  positivity

lemma pocketCRow_nonneg {ν KN C₁ cτ : ℝ} (hν2 : ν < 1) (hKN0 : 0 ≤ KN)
    (hC₁0 : 0 ≤ C₁) (hcτ0 : 0 ≤ cτ) : 0 ≤ pocketCRow ν KN C₁ cτ := by
  unfold pocketCRow; have := pocketCR_nonneg hν2 hKN0; positivity

lemma pocketCH_nonneg {ν KN C₁ cτ cM : ℝ} (hν2 : ν < 1) (hKN0 : 0 ≤ KN)
    (hC₁0 : 0 ≤ C₁) (hcτ0 : 0 ≤ cτ) (hcM0 : 0 ≤ cM) : 0 ≤ pocketCH ν KN C₁ cτ cM :=
  mul_nonneg hcM0 (pocketCRow_nonneg hν2 hKN0 hC₁0 hcτ0)

lemma pocketKLoc_nonneg {ν KN C₁ Cg cτ cM cLΦc cLKc : ℝ} (hν2 : ν < 1) (hKN0 : 0 ≤ KN)
    (hC₁0 : 0 ≤ C₁) (hCg0 : 0 ≤ Cg) (hcτ0 : 0 ≤ cτ) (hcM0 : 0 ≤ cM)
    (hcLΦc0 : 0 ≤ cLΦc) (hcLKc0 : 0 ≤ cLKc) :
    0 ≤ pocketKLoc ν KN C₁ Cg cτ cM cLΦc cLKc := by
  unfold pocketKLoc
  have h1ν : 0 < 1 - ν := by linarith
  have hcH : 0 ≤ pocketCH ν KN C₁ cτ cM := pocketCH_nonneg hν2 hKN0 hC₁0 hcτ0 hcM0
  positivity

lemma pocketKD_nonneg (ν KN C₁ cτ cM cE : ℝ) : 0 ≤ pocketKD ν KN C₁ cτ cM cE :=
  Real.sqrt_nonneg _

set_option maxHeartbeats 1600000 in
/-- **At-a-point coupled resolvent local and physical Gaussian derivative bounds on the pocket
annulus**: combines `scalar_local_and_form_bounds`, `formNormSq_freeResolvent_le_two_div_a`,
`ouRep_freeResolvent_local_le`, `elimH_circle_bound`, `elimH_row_poly_arith`, and
`elimSol_local_and_form_bounds` with polynomial column bounds `cE, cLΦc, cLKc` and Schur-inverse
bound `Mw ≤ cM * (a + 1)^3`, yielding `‖ouRep (R z g).i x‖ ≤ pocketKLoc * (a + 1)^20 / ‖z‖ * ‖g‖`
and `formNormSq (R z g).i ≤ (pocketKD * (a + 1)^15 / ‖z‖)^2 * ‖g‖^2`. -/
theorem pocket_resolvent_local_and_form_at (Pr : CoupledProfile) {ν Ps Z96 : ℝ}
    (ha : 0 < a) (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (hPs1 : 1 ≤ Ps)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)))) R)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {Fd : ouDomain ha} {hvec : 𝓗}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK Pr.μ Fd hvec) (hVm : Pr.Vm.f = V)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith))))
    (hz0 : z ≠ 0) (hzre : -(a / 16) ≤ z.re) (hzs : ‖z‖ ≤ a / 32)
    (hPt : Ps * ‖z‖ ≤ 14 * a ^ 4 / (1 - ν))
    (hu : IsUnit (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z)))
    {Mw cM C₁ Cg β η τP cτ KN cE cLΦc cLKc κΦ m₁ : ℝ}
    (hcM0 : 0 ≤ cM) (hMw : ‖Ring.inverse (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z))‖ ≤ Mw)
    (hMw_le : Mw ≤ cM * (a + 1) ^ 3)
    (hC₁ : ‖commonProj hvec (Fd : 𝓗)‖ ≤ C₁) (hCg0 : 0 ≤ Cg)
    (hβ0 : 0 < β) (hη0 : 0 ≤ η) (hη : η ≤ hermC a 0 / 2)
    (hηP : η ^ 2 * Ps ≤ 2 * Cg ^ 2 * a ^ 16)
    (hn₀ : ‖(Fd : 𝓗) - ((β * ν * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)‖ ≤ β * ν * η)
    (hd₀ : formNormSq ha (Fd : 𝓗) ≤ (β * ν * η) ^ 2)
    (hDP : ∀ g, ‖frameD ha ν Pr.μ (commonProj hvec (Fd : 𝓗) g)‖ ≤ 40 * C₁ * ‖z‖ * ‖g‖)
    (hτP0 : 0 ≤ τP) (hcτ0 : 0 ≤ cτ) (hτP_le : τP ≤ cτ * (a + 1) ^ 10)
    (hτP : ∀ g, ‖((Pr.Sr (ν := ν) (by linarith)).op
        (frameBreg ha ν Pr.μ z (commonProj hvec (Fd : 𝓗) g)) : 𝓗)‖ ≤ τP * ‖g‖)
    (hκΦ : ‖(Φ z).comp (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗))‖ ≤ κΦ)
    (hm₁ : ‖(innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp
        (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)))‖ ≤ m₁)
    (hKN0 : 0 ≤ KN) (hZ96_0 : 0 ≤ Z96) (hZ96 : Z96 ≤ (KN + 96) * (a + 1))
    (hSi : IntegrableOn (fun x => (Pr.Sr (ν := ν) (by linarith)).f x ^ 2) (Ioi 0))
    (hS : ∫ x in Ioi 0, (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 ≤ 1 + 800 * Z96 * Ps)
    (hmi : IntegrableOn (fun x => (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 * ouW a x ≤ 2 * a * hermC a 0 ^ 2)
    (hcE0 : 0 ≤ cE) (hcLΦc0 : 0 ≤ cLΦc) (hcLKc0 : 0 ≤ cLKc)
    {x : ℝ} (hx0 : 0 ≤ x)
    (hexp : Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps)
    (hΦcm : ∀ h, Φ z ((Pr.Sr (ν := ν) (by linarith)).op h) ∈ formDomain ha ∧
      formNormSq ha (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)) ≤ 2 * (cE * (a + 1) ^ 3) * ‖h‖ ^ 2 ∧
      ‖ouRep ha (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)) x‖ ≤ cLΦc * (a + 1) ^ 2 * ‖h‖)
    (hKcm : ∀ h, ‖ouRep ha (Γ z ((Pr.Sr (ν := ν) (by linarith)).op h -
        Pr.ME.op (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)))) x‖ ≤ cLKc * (a + 1) ^ 7 * ‖h‖)
    (g : 𝓗 × 𝓗) :
    (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
    ‖ouRep ha (R z g).1 x‖ ≤ pocketKLoc ν KN C₁ Cg cτ cM cLΦc cLKc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
    ‖ouRep ha (R z g).2 x‖ ≤ pocketKLoc ν KN C₁ Cg cτ cM cLΦc cLKc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
    formNormSq ha (R z g).1 ≤ (pocketKD ν KN C₁ cτ cM cE * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
    formNormSq ha (R z g).2 ≤ (pocketKD ν KN C₁ cτ cM cE * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hμa : Pr.μ ≤ a := by linarith only [hμ1, ha1]
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hC₁
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz8 : -(a / 8) ≤ z.re := by linarith only [hzre, ha]
  have hzs16 : ‖z‖ ≤ a / 16 := by linarith only [hzs, ha]
  have hzs2 : ‖z‖ ≤ a / 2 := by linarith only [hzs, ha]
  set A := a + 1 with hAd
  have hA1 : 1 ≤ A := by linarith only [ha1]
  have hA0 : 0 ≤ A := by linarith only [hA1]
  have haA : a ≤ A := by linarith only
  have hpow : ∀ k m : ℕ, k ≤ m → A ^ k ≤ A ^ m := fun k m h => pow_le_pow_right₀ hA1 h
  have hA1_k : ∀ k : ℕ, 1 ≤ k → A ≤ A ^ k := fun k hk => by
    simpa only [pow_one] using hpow 1 k hk
  have hsa_le : Real.sqrt a ≤ A := by
    calc Real.sqrt a ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1, hAd])
      _ = A := Real.sqrt_sq hA0
  have hssa_le : Real.sqrt (Real.sqrt a) ≤ A := by
    have h1 : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    calc Real.sqrt (Real.sqrt a) ≤ Real.sqrt (A ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hsa_le, h1, hA1])
      _ = A := Real.sqrt_sq hA0
  have h2a_le : Real.sqrt (2 * a) ≤ 2 * A := by
    calc Real.sqrt (2 * a) ≤ Real.sqrt ((2 * A) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [ha1, hAd])
      _ = 2 * A := Real.sqrt_sq (by linarith only [hA0])
  set cR := pocketCR ν KN
  set cRow := pocketCRow ν KN C₁ cτ
  set cH := pocketCH ν KN C₁ cτ cM
  have hcR0 : 0 ≤ cR := pocketCR_nonneg hν2 hKN0
  have hcRow0 : 0 ≤ cRow := pocketCRow_nonneg hν2 hKN0 hC₁0 hcτ0
  have hcH0 : 0 ≤ cH := pocketCH_nonneg hν2 hKN0 hC₁0 hcτ0 hcM0
  set cEexp := 14 * Real.exp 1 / (1 - ν)
  set cCR := 72 * (1 + C₁) * cEexp
  set cCF := 2 * C₁ * (1 + 4 * Real.exp 1 * Real.sqrt 2 * Cg)
  set cCB := 2 * C₁ * (1 + 16 * Real.exp 1 * Real.sqrt 2 * Cg)
  set cLΓ := 1 + 8 * cEexp
  set cLΦ := cCF + cCR
  set cLK := 4 * cCR + cCB + (36 * (1 + C₁) + 40 * C₁)
  have hcEexp0 : 0 ≤ cEexp := by positivity
  have hcCR0 : 0 ≤ cCR := by positivity
  have hcCF0 : 0 ≤ cCF := by positivity
  have hcCB0 : 0 ≤ cCB := by positivity
  have hcLΓ0 : 0 ≤ cLΓ := by positivity
  have hcLΦ0 : 0 ≤ cLΦ := by positivity
  have hcLK0 : 0 ≤ cLK := by positivity
  -- 1. `elimH` bound `≤ cH * A ^ 13 / ‖z‖`
  have hH_bd : ∀ w : 𝓗 × 𝓗, ‖elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)
      (Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))) w‖ ≤
      (cH * A ^ 13 / ‖z‖) * ‖w‖ := by
    intro w
    set Pf := commonProj hvec (Fd : 𝓗)
    set Rf := H.regRes z hzre
    have hsplit : ∀ u, Φ z u = z⁻¹ • Pf u + Rf u := fun u => by
      have := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hzre
      rw [this]; rfl
    have hRf_n : ‖Rf‖ ≤ 12 * (1 + C₁) / a := by
      have hid : ‖ContinuousLinearMap.id ℂ 𝓗 - Pf‖ ≤ 1 + C₁ :=
        (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hC₁)
      refine (H.norm_regRes_le z hzre).trans ?_
      calc 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - Pf‖ / (a + ‖z‖)
          ≤ 12 * (1 + C₁) / (a + ‖z‖) := div_le_div_of_nonneg_right (by linarith only [hid]) (by positivity)
        _ ≤ 12 * (1 + C₁) / a := div_le_div_of_nonneg_left (by positivity) ha (by linarith only [norm_nonneg z])
    have hRfE : ∀ u, Rf u ∈ formDomain ha ∧ formNormSq ha (Rf u) ≤ 130 * (1 + C₁) ^ 2 / a * ‖u‖ ^ 2 := by
      intro u
      refine ⟨mem_formDomain_of_ouDomain ha ⟨_, (H.regRes_spec z hzre u).1⟩, (H.regRes_energy z hzre u).trans ?_⟩
      have hPu : ‖Pf u‖ ≤ C₁ * ‖u‖ :=
        (Pf.le_opNorm u).trans (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg u))
      have h1 : ‖u - Pf u‖ ≤ (1 + C₁) * ‖u‖ := by linarith only [norm_sub_le u (Pf u), hPu]
      have h2 : ‖u - Pf u‖ ^ 2 ≤ ((1 + C₁) * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc 130 * ‖u - Pf u‖ ^ 2 / (a + ‖z‖)
          ≤ 130 * ((1 + C₁) * ‖u‖) ^ 2 / a :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by norm_num)) ha
              (by linarith only [norm_nonneg z])
        _ = 130 * (1 + C₁) ^ 2 / a * ‖u‖ ^ 2 := by ring
    have h1 := elimH_circle_bound Pr ha ha1 hν1 hν2.le hν0 hμ0 hμa HΓ HΦ hzΓ hzΦ hz8 hz0 hzs2
      hMw Pf Rf hsplit hC₁ hRf_n hRfE hDP hτP hκΦ hm₁ hSi hS hmi hm w
    have h2 := elimH_row_poly_arith ha1 hν1 hν2 hμ0 hμ1 hPs1 hZ96_0 hC₁0 hτP0 hz0 hzs16 hPt
      rfl rfl rfl rfl (by positivity) le_rfl
    have hRbd_le : a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν) ≤ cR * A ^ 6 := by
      have ha2 : a ^ 2 ≤ A ^ 6 := (pow_le_pow_left₀ ha.le haA 2).trans (hpow 2 6 (by norm_num))
      have ha5 : a ^ 5 ≤ A ^ 5 := pow_le_pow_left₀ ha.le haA 5
      have h2' : 700 * Z96 * a ^ 5 / (1 - ν) ≤ 700 * (KN + 96) / (1 - ν) * A ^ 6 := by
        calc 700 * Z96 * a ^ 5 / (1 - ν)
            ≤ 700 * ((KN + 96) * A) * A ^ 5 / (1 - ν) :=
              div_le_div_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hZ96 (by norm_num)) ha5 (by positivity) (by positivity))
                h1ν.le
          _ = 700 * (KN + 96) / (1 - ν) * A ^ 6 := by ring
      have hcR_eq : cR * A ^ 6 = A ^ 6 + 700 * (KN + 96) / (1 - ν) * A ^ 6 := by
        show pocketCR ν KN * A ^ 6 = _; unfold pocketCR; ring
      linarith only [ha2, h2', hcR_eq]
    have hsqR : Real.sqrt (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν)) ≤ Real.sqrt cR * A ^ 3 := by
      calc Real.sqrt (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν))
          ≤ Real.sqrt (cR * A ^ 6) := Real.sqrt_le_sqrt hRbd_le
        _ = Real.sqrt (cR * (A ^ 3) ^ 2) := by congr 1; ring
        _ = Real.sqrt cR * A ^ 3 := by rw [Real.sqrt_mul hcR0, Real.sqrt_sq (pow_nonneg hA0 3)]
    have hsq72 : Real.sqrt (72 * (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν)) + 4 * a) ≤
        Real.sqrt (72 * cR + 4) * A ^ 3 := by
      have ha6 : a ≤ A ^ 6 := haA.trans (hA1_k 6 (by norm_num))
      have h72 : 72 * (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν)) + 4 * a ≤ (72 * cR + 4) * A ^ 6 := by
        linarith only [hRbd_le, ha6]
      calc Real.sqrt (72 * (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν)) + 4 * a)
          ≤ Real.sqrt ((72 * cR + 4) * A ^ 6) := Real.sqrt_le_sqrt h72
        _ = Real.sqrt ((72 * cR + 4) * (A ^ 3) ^ 2) := by congr 1; ring
        _ = Real.sqrt (72 * cR + 4) * A ^ 3 := by
            rw [Real.sqrt_mul (by linarith only [hcR0]), Real.sqrt_sq (pow_nonneg hA0 3)]
    have hRow_le : 3 * Real.sqrt (72 * (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν)) + 4 * a) +
          2 * (80 * (1 + C₁) * Real.sqrt (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν)) + τP +
            Real.sqrt (2 * a) * (36 * (1 + C₁) + 40 * C₁)) ≤ cRow * A ^ 10 := by
      have hA3_10 : A ^ 3 ≤ A ^ 10 := hpow 3 10 (by norm_num)
      have hA1_10 : A ≤ A ^ 10 := hA1_k 10 (by norm_num)
      have t1 : 3 * Real.sqrt (72 * (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν)) + 4 * a) ≤
          3 * Real.sqrt (72 * cR + 4) * A ^ 10 := by
        calc _ ≤ 3 * (Real.sqrt (72 * cR + 4) * A ^ 3) :=
              mul_le_mul_of_nonneg_left hsq72 (by norm_num)
          _ = 3 * Real.sqrt (72 * cR + 4) * A ^ 3 := by ring
          _ ≤ 3 * Real.sqrt (72 * cR + 4) * A ^ 10 :=
              mul_le_mul_of_nonneg_left hA3_10 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      have t2 : 80 * (1 + C₁) * Real.sqrt (a ^ 2 + 700 * Z96 * a ^ 5 / (1 - ν)) ≤
          80 * (1 + C₁) * Real.sqrt cR * A ^ 10 := by
        calc _ ≤ 80 * (1 + C₁) * (Real.sqrt cR * A ^ 3) :=
              mul_le_mul_of_nonneg_left hsqR (by positivity)
          _ = 80 * (1 + C₁) * Real.sqrt cR * A ^ 3 := by ring
          _ ≤ 80 * (1 + C₁) * Real.sqrt cR * A ^ 10 :=
              mul_le_mul_of_nonneg_left hA3_10 (by positivity)
      have t3 : Real.sqrt (2 * a) * (36 * (1 + C₁) + 40 * C₁) ≤
          2 * (36 * (1 + C₁) + 40 * C₁) * A ^ 10 := by
        calc _ ≤ (2 * A) * (36 * (1 + C₁) + 40 * C₁) :=
              mul_le_mul_of_nonneg_right h2a_le (by positivity)
          _ = 2 * (36 * (1 + C₁) + 40 * C₁) * A := by ring
          _ ≤ 2 * (36 * (1 + C₁) + 40 * C₁) * A ^ 10 :=
              mul_le_mul_of_nonneg_left hA1_10 (by positivity)
      have hcRow_eq : cRow * A ^ 10 = 3 * Real.sqrt (72 * cR + 4) * A ^ 10 +
          2 * (80 * (1 + C₁) * Real.sqrt cR * A ^ 10 + cτ * A ^ 10 +
            2 * (36 * (1 + C₁) + 40 * C₁) * A ^ 10) := by
        show pocketCRow ν KN C₁ cτ * A ^ 10 = _; unfold pocketCRow; ring
      linarith only [t1, t2, hτP_le, t3, hcRow_eq]
    have h32_nonneg : 0 ≤ 3 * cpRG a (1 + 800 * Z96 * Ps) (2 * a * hermC a 0 ^ 2) z +
        2 * cpRK a ν Pr.μ (12 * (1 + C₁) / a) (40 * C₁ * ‖z‖)
          (cpTR a (12 * (1 + C₁) / a) (130 * (1 + C₁) ^ 2 / a) (1 + 800 * Z96 * Ps)) τP
          (Real.sqrt (2 * a * hermC a 0 ^ 2) / hermC a 0) z := by
      have hRG0 : 0 ≤ cpRG a (1 + 800 * Z96 * Ps) (2 * a * hermC a 0 ^ 2) z := Real.sqrt_nonneg _
      have hTR0 : 0 ≤ cpTR a (12 * (1 + C₁) / a) (130 * (1 + C₁) ^ 2 / a) (1 + 800 * Z96 * Ps) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hRK0 : 0 ≤ cpRK a ν Pr.μ (12 * (1 + C₁) / a) (40 * C₁ * ‖z‖)
          (cpTR a (12 * (1 + C₁) / a) (130 * (1 + C₁) ^ 2 / a) (1 + 800 * Z96 * Ps)) τP
          (Real.sqrt (2 * a * hermC a 0 ^ 2) / hermC a 0) z := by
        unfold cpRK
        have hσ0 : 0 ≤ Real.sqrt (2 * a * hermC a 0 ^ 2) / hermC a 0 :=
          div_nonneg (Real.sqrt_nonneg _) (hermC_pos ha 0).le
        have hd0 : 0 ≤ ((1 - ν) * a * Real.sqrt 2 + Pr.μ) * (12 * (1 + C₁) / a) := by
          have : 0 ≤ 1 - ν := h1ν.le
          positivity
        positivity
      linarith only [hRG0, hRK0]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    calc Mw * (3 * cpRG a (1 + 800 * Z96 * Ps) (2 * a * hermC a 0 ^ 2) z +
          2 * cpRK a ν Pr.μ (12 * (1 + C₁) / a) (40 * C₁ * ‖z‖)
            (cpTR a (12 * (1 + C₁) / a) (130 * (1 + C₁) ^ 2 / a) (1 + 800 * Z96 * Ps)) τP
            (Real.sqrt (2 * a * hermC a 0 ^ 2) / hermC a 0) z)
        ≤ (cM * A ^ 3) * (cRow * A ^ 10 / ‖z‖) :=
          mul_le_mul hMw_le (h2.trans (div_le_div_of_nonneg_right hRow_le hzn.le))
            h32_nonneg (mul_nonneg hcM0 (pow_nonneg hA0 3))
      _ = cH * A ^ 13 / ‖z‖ := by
          show (cM * A ^ 3) * (pocketCRow ν KN C₁ cτ * A ^ 10 / ‖z‖) =
            pocketCH ν KN C₁ cτ cM * A ^ 13 / ‖z‖
          unfold pocketCH; ring
  -- 2. Exponential & `η` simplifications
  have hEexp_z : Real.exp (a * x ^ 2 / 4) ≤ cEexp * A ^ 5 / ‖z‖ := by
    have hsqPs : Real.sqrt Ps ≤ Ps := by
      calc Real.sqrt Ps ≤ Real.sqrt (Ps ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hPs1])
        _ = Ps := Real.sqrt_sq hPs0.le
    have hPs_z : Ps ≤ 14 * A ^ 4 / (1 - ν) / ‖z‖ := by
      rw [le_div_iff₀ hzn]
      calc Ps * ‖z‖ ≤ 14 * a ^ 4 / (1 - ν) := hPt
        _ ≤ 14 * A ^ 4 / (1 - ν) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haA 4) (by norm_num)) h1ν.le
    calc Real.exp (a * x ^ 2 / 4)
        ≤ Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps := hexp
      _ ≤ Real.exp 1 * A * (14 * A ^ 4 / (1 - ν) / ‖z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hssa_le (Real.exp_pos _).le)
            (hsqPs.trans hPs_z) (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le hA0)
      _ = cEexp * A ^ 5 / ‖z‖ := by dsimp only [cEexp]; ring
  have hη_le1 : η ≤ 1 := hη.trans (by linarith only [hermC0_le_two ha1])
  have hEexp_η : Real.exp (a * x ^ 2 / 4) * η ≤ Real.exp 1 * Real.sqrt 2 * Cg * A ^ 9 := by
    have hηsq : η * Real.sqrt Ps ≤ Real.sqrt 2 * Cg * A ^ 8 := by
      have h1 : Real.sqrt (η ^ 2 * Ps) ≤ Real.sqrt (2 * Cg ^ 2 * a ^ 16) := Real.sqrt_le_sqrt hηP
      rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη0] at h1
      have h2 : 2 * Cg ^ 2 * a ^ 16 = 2 * (Cg * a ^ 8) ^ 2 := by ring
      rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hCg0 (pow_nonneg ha.le 8))] at h1
      calc η * Real.sqrt Ps ≤ Real.sqrt 2 * (Cg * a ^ 8) := h1
        _ ≤ Real.sqrt 2 * (Cg * A ^ 8) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haA 8) hCg0) (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 * Cg * A ^ 8 := by ring
    calc Real.exp (a * x ^ 2 / 4) * η
        ≤ (Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps) * η :=
          mul_le_mul_of_nonneg_right hexp hη0
      _ = Real.exp 1 * Real.sqrt (Real.sqrt a) * (η * Real.sqrt Ps) := by ring
      _ ≤ Real.exp 1 * A * (Real.sqrt 2 * Cg * A ^ 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hssa_le (Real.exp_pos _).le) hηsq
            (mul_nonneg hη0 (Real.sqrt_nonneg _)) (mul_nonneg (Real.exp_pos _).le hA0)
      _ = Real.exp 1 * Real.sqrt 2 * Cg * A ^ 9 := by ring
  have h1a_z2 : 1 / a ≤ A / ‖z‖ ^ 2 := by
    rw [div_le_div_iff₀ ha (sq_pos_of_pos hzn)]
    have hz_a : ‖z‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (by linarith only [hzs, ha]) 2
    nlinarith only [hz_a, haA, ha]
  -- 3. Thermal resolvent `Γ z` local & form bounds
  have hΓm : ∀ u : 𝓗, Γ z u ∈ formDomain ha ∧
      formNormSq ha (Γ z u) ≤ (2 * A / ‖z‖ ^ 2) * ‖u‖ ^ 2 ∧
      ‖ouRep ha (Γ z u) x‖ ≤ (cLΓ * A ^ 5 / ‖z‖) * ‖u‖ := by
    intro u
    rw [resolvent_eq_freeResolvent ha HΓ hzΓ hz8 hz0]
    have hfm := formNormSq_freeResolvent_le_two_div_a ha hz8 hz0 hzs2 u
    have hloc := ouRep_freeResolvent_local_le ha ha1 hz8 hz0 hzs2 hx0 u
    refine ⟨hfm.1, hfm.2.trans ?_, hloc.trans ?_⟩
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc 2 / a = 2 * (1 / a) := by ring
        _ ≤ 2 * (A / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left h1a_z2 (by norm_num)
        _ = 2 * A / ‖z‖ ^ 2 := by ring
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h1 : Real.sqrt a / ‖z‖ ≤ A ^ 5 / ‖z‖ :=
        div_le_div_of_nonneg_right (hsa_le.trans (hA1_k 5 (by norm_num))) hzn.le
      have h2 : 8 * Real.exp (a * x ^ 2 / 4) ≤ 8 * cEexp * A ^ 5 / ‖z‖ := by
        calc 8 * Real.exp (a * x ^ 2 / 4) ≤ 8 * (cEexp * A ^ 5 / ‖z‖) :=
              mul_le_mul_of_nonneg_left hEexp_z (by norm_num)
          _ = 8 * cEexp * A ^ 5 / ‖z‖ := by ring
      have hcLΓ_eq : cLΓ * A ^ 5 / ‖z‖ = A ^ 5 / ‖z‖ + 8 * cEexp * A ^ 5 / ‖z‖ := by
        dsimp only [cLΓ]; ring
      linarith only [h1, h2, hcLΓ_eq]
  -- 4. Scalar `Φ z` and `𝒦 z` local & form bounds
  set cDΦ := 8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2
  have hcDΦ0 : 0 ≤ cDΦ := by positivity
  have hΦKm : ∀ u : 𝓗,
      (Φ z u ∈ formDomain ha ∧ formNormSq ha (Φ z u) ≤ (cDΦ * A / ‖z‖ ^ 2) * ‖u‖ ^ 2 ∧
        ‖ouRep ha (Φ z u) x‖ ≤ (cLΦ * A ^ 11 / ‖z‖) * ‖u‖) ∧
      (Γ z (u - Pr.ME.op (Φ z u)) ∈ formDomain ha ∧
        formNormSq ha (Γ z (u - Pr.ME.op (Φ z u))) ≤ (16 * cDΦ * A / ‖z‖ ^ 2) * ‖u‖ ^ 2 ∧
        ‖ouRep ha (Γ z (u - Pr.ME.op (Φ z u))) x‖ ≤ (cLK * A ^ 11 / ‖z‖) * ‖u‖) := by
    intro u
    obtain ⟨hΦm, hΦf, hKm, hKf, hΦl, hKl⟩ :=
      scalar_local_and_form_bounds Pr ha ha1 hν1 hν2.le hμ0 hμa HΓ HΦ H hVm hzΓ hzΦ hz0 hzre
        hzs16 hC₁ hβ0 hη0 hη hn₀ hd₀ (by positivity) hDP hx0 u
    have hDΦ_le : 8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a ≤ cDΦ * A / ‖z‖ ^ 2 := by
      have hη2 : η ^ 2 ≤ 1 := by nlinarith only [hη0, hη_le1]
      have t1 : 8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 ≤ 8 * C₁ ^ 2 * A / ‖z‖ ^ 2 := by
        have hnum : 8 * C₁ ^ 2 * a * η ^ 2 ≤ 8 * C₁ ^ 2 * A := by
          calc 8 * C₁ ^ 2 * a * η ^ 2 = (8 * C₁ ^ 2) * (a * η ^ 2) := by ring
            _ ≤ (8 * C₁ ^ 2) * (A * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul haA hη2 (sq_nonneg η) hA0) (by positivity)
            _ = 8 * C₁ ^ 2 * A := by ring
        exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
      have t2 : 260 * (1 + C₁) ^ 2 / a ≤ 260 * (1 + C₁) ^ 2 * A / ‖z‖ ^ 2 := by
        calc 260 * (1 + C₁) ^ 2 / a = 260 * (1 + C₁) ^ 2 * (1 / a) := by ring
          _ ≤ 260 * (1 + C₁) ^ 2 * (A / ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1a_z2 (by positivity)
          _ = 260 * (1 + C₁) ^ 2 * A / ‖z‖ ^ 2 := by ring
      have hcDΦ_eq : cDΦ * A / ‖z‖ ^ 2 =
          8 * C₁ ^ 2 * A / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 * A / ‖z‖ ^ 2 := by dsimp only [cDΦ]; ring
      linarith only [t1, t2, hcDΦ_eq]
    have hCR_le : Real.exp (a * x ^ 2 / 4) *
          (24 * (1 + C₁) * A / a + 24 * (1 + C₁) / Real.sqrt a) ≤ cCR * A ^ 11 / ‖z‖ := by
      have hAa : A / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith only [ha1, hAd]
      have hsa1 : 1 / Real.sqrt a ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr ha), ← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
      have hbr : 24 * (1 + C₁) * A / a + 24 * (1 + C₁) / Real.sqrt a ≤ 72 * (1 + C₁) := by
        have h1 : 24 * (1 + C₁) * A / a = 24 * (1 + C₁) * (A / a) := by ring
        have h2 : 24 * (1 + C₁) / Real.sqrt a = 24 * (1 + C₁) * (1 / Real.sqrt a) := by ring
        rw [h1, h2]
        nlinarith only [hAa, hsa1, hC₁0]
      calc Real.exp (a * x ^ 2 / 4) * (24 * (1 + C₁) * A / a + 24 * (1 + C₁) / Real.sqrt a)
          ≤ (cEexp * A ^ 5 / ‖z‖) * (72 * (1 + C₁)) :=
            mul_le_mul hEexp_z hbr (by positivity) (div_nonneg (mul_nonneg hcEexp0 (pow_nonneg hA0 5)) hzn.le)
        _ = cCR * A ^ 5 / ‖z‖ := by dsimp only [cCR]; ring
        _ ≤ cCR * A ^ 11 / ‖z‖ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow 5 11 (by norm_num)) hcCR0) hzn.le
    have hCF_le : 2 * C₁ * Real.sqrt a * (1 + Real.exp (a * x ^ 2 / 4) * (2 * A + 2) * η) ≤
        cCF * A ^ 11 := by
      have h2A : 2 * A + 2 ≤ 4 * A := by linarith only [hA1]
      have hterm : Real.exp (a * x ^ 2 / 4) * (2 * A + 2) * η ≤
          4 * Real.exp 1 * Real.sqrt 2 * Cg * A ^ 10 := by
        calc Real.exp (a * x ^ 2 / 4) * (2 * A + 2) * η
            = (Real.exp (a * x ^ 2 / 4) * η) * (2 * A + 2) := by ring
          _ ≤ (Real.exp 1 * Real.sqrt 2 * Cg * A ^ 9) * (4 * A) :=
              mul_le_mul hEexp_η h2A (by linarith only [hA0])
                (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg 2)) hCg0)
                  (pow_nonneg hA0 9))
          _ = 4 * Real.exp 1 * Real.sqrt 2 * Cg * A ^ 10 := by ring
      have h1_10 : (1 : ℝ) ≤ A ^ 10 := one_le_pow₀ hA1
      calc 2 * C₁ * Real.sqrt a * (1 + Real.exp (a * x ^ 2 / 4) * (2 * A + 2) * η)
          ≤ 2 * C₁ * A * ((1 + 4 * Real.exp 1 * Real.sqrt 2 * Cg) * A ^ 10) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsa_le (by linarith only [hC₁0]))
              (by linarith only [h1_10, hterm]) (by positivity) (mul_nonneg (by linarith only [hC₁0]) hA0)
        _ = cCF * A ^ 11 := by dsimp only [cCF]; ring
    have hCB_le : 2 * C₁ * Real.sqrt a * (1 + 4 * Real.exp (a * x ^ 2 / 4) * (2 * A + 2) * η) ≤
        cCB * A ^ 11 := by
      have h2A : 2 * A + 2 ≤ 4 * A := by linarith only [hA1]
      have hterm : 4 * Real.exp (a * x ^ 2 / 4) * (2 * A + 2) * η ≤
          16 * Real.exp 1 * Real.sqrt 2 * Cg * A ^ 10 := by
        calc 4 * Real.exp (a * x ^ 2 / 4) * (2 * A + 2) * η
            = 4 * (Real.exp (a * x ^ 2 / 4) * η) * (2 * A + 2) := by ring
          _ ≤ 4 * (Real.exp 1 * Real.sqrt 2 * Cg * A ^ 9) * (4 * A) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hEexp_η (by norm_num)) h2A
                (by linarith only [hA0])
                (mul_nonneg (by norm_num)
                  (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg 2)) hCg0)
                    (pow_nonneg hA0 9)))
          _ = 16 * Real.exp 1 * Real.sqrt 2 * Cg * A ^ 10 := by ring
      have h1_10 : (1 : ℝ) ≤ A ^ 10 := one_le_pow₀ hA1
      calc 2 * C₁ * Real.sqrt a * (1 + 4 * Real.exp (a * x ^ 2 / 4) * (2 * A + 2) * η)
          ≤ 2 * C₁ * A * ((1 + 16 * Real.exp 1 * Real.sqrt 2 * Cg) * A ^ 10) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsa_le (by linarith only [hC₁0]))
              (by linarith only [h1_10, hterm]) (by positivity) (mul_nonneg (by linarith only [hC₁0]) hA0)
        _ = cCB * A ^ 11 := by dsimp only [cCB]; ring
    refine ⟨⟨hΦm, hΦf.trans (mul_le_mul_of_nonneg_right hDΦ_le (sq_nonneg _)),
      hΦl.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩,
      ⟨hKm, hKf.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)),
      hKl.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩⟩
    · have h1 := div_le_div_of_nonneg_right hCF_le hzn.le
      have hcLΦ_eq : cLΦ * A ^ 11 / ‖z‖ = cCF * A ^ 11 / ‖z‖ + cCR * A ^ 11 / ‖z‖ := by
        dsimp only [cLΦ]; ring
      linarith only [h1, hCR_le, hcLΦ_eq]
    · calc 16 * (8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 + 260 * (1 + C₁) ^ 2 / a)
          ≤ 16 * (cDΦ * A / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hDΦ_le (by norm_num)
        _ = 16 * cDΦ * A / ‖z‖ ^ 2 := by ring
    · have hsq_a11 : Real.sqrt a * (36 * (1 + C₁) + 40 * C₁) ≤ (36 * (1 + C₁) + 40 * C₁) * A ^ 11 := by
        calc Real.sqrt a * (36 * (1 + C₁) + 40 * C₁)
            ≤ A ^ 11 * (36 * (1 + C₁) + 40 * C₁) :=
              mul_le_mul_of_nonneg_right (hsa_le.trans (hA1_k 11 (by norm_num)))
                (by linarith only [hC₁0])
          _ = (36 * (1 + C₁) + 40 * C₁) * A ^ 11 := by ring
      have hnum := div_le_div_of_nonneg_right (add_le_add hCB_le hsq_a11) hzn.le
      have h4CR : 4 * (Real.exp (a * x ^ 2 / 4) * (24 * (1 + C₁) * A / a + 24 * (1 + C₁) / Real.sqrt a)) ≤
          4 * cCR * A ^ 11 / ‖z‖ := by
        calc _ ≤ 4 * (cCR * A ^ 11 / ‖z‖) := mul_le_mul_of_nonneg_left hCR_le (by norm_num)
          _ = 4 * cCR * A ^ 11 / ‖z‖ := by ring
      have hcLK_eq : cLK * A ^ 11 / ‖z‖ =
          4 * cCR * A ^ 11 / ‖z‖ + (cCB * A ^ 11 + (36 * (1 + C₁) + 40 * C₁) * A ^ 11) / ‖z‖ := by
        dsimp only [cLK]; ring
      linarith only [h4CR, hnum, hcLK_eq]
  -- 5. Combine via `elimSol_local_and_form_bounds`
  have h1m_nn : 0 ≤ cH * A ^ 13 / ‖z‖ := div_nonneg (mul_nonneg hcH0 (pow_nonneg hA0 13)) hzn.le
  have h2m_nn : 0 ≤ cLΦ * A ^ 11 / ‖z‖ := div_nonneg (mul_nonneg hcLΦ0 (pow_nonneg hA0 11)) hzn.le
  have h3m_nn : 0 ≤ cLΓ * A ^ 5 / ‖z‖ := div_nonneg (mul_nonneg hcLΓ0 (pow_nonneg hA0 5)) hzn.le
  have h4m_nn : 0 ≤ cLK * A ^ 11 / ‖z‖ := div_nonneg (mul_nonneg hcLK0 (pow_nonneg hA0 11)) hzn.le
  have h5m_nn : 0 ≤ cLΦc * A ^ 2 := mul_nonneg hcLΦc0 (pow_nonneg hA0 2)
  have h6m_nn : 0 ≤ cLKc * A ^ 7 := mul_nonneg hcLKc0 (pow_nonneg hA0 7)
  have h7m_nn : 0 ≤ cDΦ * A / ‖z‖ ^ 2 := div_nonneg (mul_nonneg hcDΦ0 hA0) (sq_nonneg _)
  have h8m_nn : 0 ≤ 2 * A / ‖z‖ ^ 2 := div_nonneg (mul_nonneg (by norm_num) hA0) (sq_nonneg _)
  have h9m_nn : 0 ≤ 16 * cDΦ * A / ‖z‖ ^ 2 := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcDΦ0) hA0) (sq_nonneg _)
  have h10m_nn : 0 ≤ 2 * (cE * A ^ 3) := mul_nonneg (by norm_num) (mul_nonneg hcE0 (pow_nonneg hA0 3))
  obtain ⟨h1m, h2m, h1l, h2l, h1f, h2f⟩ :=
    elimSol_local_and_form_bounds Pr ha hν1 hν2.le hν0 hμ0 hμa HΓ HΦ HR hzΓ hzΦ hzR hz8 hz0 hzs2
      hu h1m_nn h2m_nn h3m_nn h4m_nn h5m_nn h6m_nn h7m_nn h8m_nn h9m_nn h10m_nn
      hH_bd hx0 (fun u => (hΦKm u).1) hΓm (fun u => (hΦKm u).2) hΦcm hKcm g
  have hKLoc_eq : pocketKLoc ν KN C₁ Cg cτ cM cLΦc cLKc =
      cLΦ + cLΦc * cH + 3 * cLΓ + 2 * cLK + cLKc * cH := rfl
  have hKD_sq : (pocketKD ν KN C₁ cτ cM cE * A ^ 15 / ‖z‖) ^ 2 =
      (72 + 512 * cDΦ + 64 * cE * cH ^ 2) * A ^ 30 / ‖z‖ ^ 2 := by
    unfold pocketKD
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨h1m, h2m, ?_, ?_, ?_, ?_⟩
  · refine h1l.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
    rw [hKLoc_eq]
    have t1 : cLΦ * A ^ 11 / ‖z‖ ≤ cLΦ * A ^ 20 / ‖z‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow 11 20 (by norm_num)) hcLΦ0) hzn.le
    have t2 : cLΦc * A ^ 2 * (cH * A ^ 13 / ‖z‖) ≤ cLΦc * cH * A ^ 20 / ‖z‖ := by
      calc cLΦc * A ^ 2 * (cH * A ^ 13 / ‖z‖) = cLΦc * cH * A ^ 15 / ‖z‖ := by ring
        _ ≤ cLΦc * cH * A ^ 20 / ‖z‖ :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow 15 20 (by norm_num)) (mul_nonneg hcLΦc0 hcH0)) hzn.le
    have t3 : (cLΦ + cLΦc * cH) * A ^ 20 / ‖z‖ ≤
        (cLΦ + cLΦc * cH + 3 * cLΓ + 2 * cLK + cLKc * cH) * A ^ 20 / ‖z‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hcLΓ0, hcLK0, mul_nonneg hcLKc0 hcH0]) (pow_nonneg hA0 20)) hzn.le
    have hexp1 : (cLΦ + cLΦc * cH) * A ^ 20 / ‖z‖ =
        cLΦ * A ^ 20 / ‖z‖ + cLΦc * cH * A ^ 20 / ‖z‖ := by ring
    linarith only [t1, t2, t3, hexp1]
  · refine h2l.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
    rw [hKLoc_eq]
    have t1 : 3 * (cLΓ * A ^ 5 / ‖z‖) ≤ 3 * cLΓ * A ^ 20 / ‖z‖ := by
      calc 3 * (cLΓ * A ^ 5 / ‖z‖) = 3 * cLΓ * A ^ 5 / ‖z‖ := by ring
        _ ≤ 3 * cLΓ * A ^ 20 / ‖z‖ :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow 5 20 (by norm_num)) (mul_nonneg (by norm_num) hcLΓ0)) hzn.le
    have t2 : 2 * (cLK * A ^ 11 / ‖z‖) ≤ 2 * cLK * A ^ 20 / ‖z‖ := by
      calc 2 * (cLK * A ^ 11 / ‖z‖) = 2 * cLK * A ^ 11 / ‖z‖ := by ring
        _ ≤ 2 * cLK * A ^ 20 / ‖z‖ :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow 11 20 (by norm_num)) (mul_nonneg (by norm_num) hcLK0)) hzn.le
    have t3 : cLKc * A ^ 7 * (cH * A ^ 13 / ‖z‖) = cLKc * cH * A ^ 20 / ‖z‖ := by ring
    have t4 : (3 * cLΓ + 2 * cLK + cLKc * cH) * A ^ 20 / ‖z‖ ≤
        (cLΦ + cLΦc * cH + 3 * cLΓ + 2 * cLK + cLKc * cH) * A ^ 20 / ‖z‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hcLΦ0, mul_nonneg hcLΦc0 hcH0]) (pow_nonneg hA0 20)) hzn.le
    have hexp2 : (3 * cLΓ + 2 * cLK + cLKc * cH) * A ^ 20 / ‖z‖ =
        3 * cLΓ * A ^ 20 / ‖z‖ + 2 * cLK * A ^ 20 / ‖z‖ + cLKc * cH * A ^ 20 / ‖z‖ := by ring
    linarith only [t1, t2, t3, t4, hexp2]
  · refine h1f.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [hKD_sq]
    have hA30 : A ≤ A ^ 30 := hA1_k 30 (by norm_num)
    have hA29 : A ^ 29 ≤ A ^ 30 := hpow 29 30 (by norm_num)
    have t1 : 2 * (cDΦ * A / ‖z‖ ^ 2) ≤ 512 * cDΦ * A ^ 30 / ‖z‖ ^ 2 := by
      calc 2 * (cDΦ * A / ‖z‖ ^ 2) = 2 * cDΦ * A / ‖z‖ ^ 2 := by ring
        _ ≤ 512 * cDΦ * A ^ 30 / ‖z‖ ^ 2 :=
            div_le_div_of_nonneg_right (by nlinarith only [hA30, hcDΦ0, hA1]) (sq_nonneg _)
    have t2 : 2 * (2 * (cE * A ^ 3)) * (cH * A ^ 13 / ‖z‖) ^ 2 ≤ 64 * cE * cH ^ 2 * A ^ 30 / ‖z‖ ^ 2 := by
      have h4_64 : 4 * cE * cH ^ 2 ≤ 64 * cE * cH ^ 2 := by nlinarith only [hcE0, sq_nonneg cH]
      calc 2 * (2 * (cE * A ^ 3)) * (cH * A ^ 13 / ‖z‖) ^ 2
          = (4 * cE * cH ^ 2) * A ^ 29 / ‖z‖ ^ 2 := by rw [div_pow]; ring
        _ ≤ (64 * cE * cH ^ 2) * A ^ 30 / ‖z‖ ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul h4_64 hA29 (pow_nonneg hA0 29) (by positivity)) (sq_nonneg _)
        _ = 64 * cE * cH ^ 2 * A ^ 30 / ‖z‖ ^ 2 := by ring
    have h72 : 0 ≤ 72 * A ^ 30 / ‖z‖ ^ 2 := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hA0 30)) (sq_nonneg _)
    have hexp3 : (72 + 512 * cDΦ + 64 * cE * cH ^ 2) * A ^ 30 / ‖z‖ ^ 2 =
        72 * A ^ 30 / ‖z‖ ^ 2 + 512 * cDΦ * A ^ 30 / ‖z‖ ^ 2 + 64 * cE * cH ^ 2 * A ^ 30 / ‖z‖ ^ 2 := by ring
    linarith only [t1, t2, h72, hexp3]
  · refine h2f.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [hKD_sq]
    have hA30 : A ≤ A ^ 30 := hA1_k 30 (by norm_num)
    have hA29 : A ^ 29 ≤ A ^ 30 := hpow 29 30 (by norm_num)
    have t1 : 36 * (2 * A / ‖z‖ ^ 2) ≤ 72 * A ^ 30 / ‖z‖ ^ 2 := by
      calc 36 * (2 * A / ‖z‖ ^ 2) = 72 * A / ‖z‖ ^ 2 := by ring
        _ ≤ 72 * A ^ 30 / ‖z‖ ^ 2 := div_le_div_of_nonneg_right (by linarith only [hA30]) (sq_nonneg _)
    have t2 : 32 * (16 * cDΦ * A / ‖z‖ ^ 2) ≤ 512 * cDΦ * A ^ 30 / ‖z‖ ^ 2 := by
      calc 32 * (16 * cDΦ * A / ‖z‖ ^ 2) = 512 * cDΦ * A / ‖z‖ ^ 2 := by ring
        _ ≤ 512 * cDΦ * A ^ 30 / ‖z‖ ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA30 (mul_nonneg (by norm_num) hcDΦ0)) (sq_nonneg _)
    have t3 : 32 * (2 * (cE * A ^ 3)) * (cH * A ^ 13 / ‖z‖) ^ 2 ≤ 64 * cE * cH ^ 2 * A ^ 30 / ‖z‖ ^ 2 := by
      calc 32 * (2 * (cE * A ^ 3)) * (cH * A ^ 13 / ‖z‖) ^ 2
          = 64 * cE * cH ^ 2 * A ^ 29 / ‖z‖ ^ 2 := by rw [div_pow]; ring
        _ ≤ 64 * cE * cH ^ 2 * A ^ 30 / ‖z‖ ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hA29 (mul_nonneg (mul_nonneg (by norm_num) hcE0) (sq_nonneg cH))) (sq_nonneg _)
    have hexp4 : (72 + 512 * cDΦ + 64 * cE * cH ^ 2) * A ^ 30 / ‖z‖ ^ 2 =
        72 * A ^ 30 / ‖z‖ ^ 2 + 512 * cDΦ * A ^ 30 / ‖z‖ ^ 2 + 64 * cE * cH ^ 2 * A ^ 30 / ‖z‖ ^ 2 := by ring
    linarith only [t1, t2, t3, hexp4]

end PocketPointwise

end ThermoBlowup.CentralSp
