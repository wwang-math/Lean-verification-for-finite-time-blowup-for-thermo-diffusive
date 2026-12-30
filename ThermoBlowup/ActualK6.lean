/-
Copyright (c) 2026. All rights reserved.

# Track A — Item 3b (`outerrowsv4:static`, `outerrowsv4:derivative`): Outer Own-Pole Inverses, Burning Rows, and Complementary Physical Outer-Row Derivatives

This file proves:
1. **Frame-annulus Kummer, free-frame identity, fuel energy, and local frame row** on the
   positive frame compact set `frameKb = {b : ℂ | 1 / 4 ≤ b.re ∧ ‖b‖ ≤ 3 / 2}`:
   `m3_frameKernel_bounds_frame`, `frameB_identity_frame`, `frame_fuel_energy_at`,
   `burnframe_frame_local_at`.
2. **Shared frame-circle burning bundle** (`frame_circle_burning_bundle`, reused in
   `ActualK7.lean`): on the centered frame circles `sphere (Canon.lam_j) ((3 / 16) * a)` (`j = 1, 2`),
   uniform polynomial bounds on `R ζ`, `P_j`, `H_hol ζ`, `B_sing ζ` (`‖B_sing ζ‖ ≤ N(a) / √Ps`),
   and the exact burning decomposition `(R ζ).comp (Actual.burnOp) = H_hol ζ + B_sing ζ` with
   `H_hol` holomorphic through the closed disc.
3. **Headline Theorem `outerrowsv4_static_actual`** (`outerrowsv4:static`, paper lines 18324–18439):
   - (`outerrowsv4:ownpole`): `‖Actual.Rown1‖ + ‖Actual.Rown2‖ ≤ C * (a + 1) ^ D` and
     `‖Actual.RownF‖ ≤ C * (a + 1) ^ D / P ^ 2`;
   - (`outerrowsv4:burning`): `‖Canon.ell1 ∘ burnOp‖ + ‖Canon.ell2 ∘ burnOp‖ ≤ C * (a + 1) ^ D` and
     `‖Canon.ellF ∘ burnOp‖ ≤ C * (a + 1) ^ D * P ^ 2`;
   - Ordinary row bounds: `‖Canon.ell1‖ + ‖Canon.ell2‖ ≤ C * (a + 1) ^ D * √P` and
     `‖Canon.ellF‖ ≤ C * (a + 1) ^ D * P`.
4. **Headline Theorem `outerrowsv4_derivative_actual`** (`outerrowsv4:derivative`, paper lines
   18441–18512):
   - Adjoint domain membership `Canon.rieszRowU/V (Canon.ell1/2/F) ∈ ouDomain ha₀`,
     dilation row graph bounds `‖Actual.ell1D‖ + ‖Actual.ell2D‖ ≤ C * (a + 1) ^ D * P` and
     `‖Actual.ellFD‖ ≤ C * (a + 1) ^ D * P ^ 3` (with uniqueness characterization on `(ouDomain)²`),
   - Differentiated-operator row bounds `‖Canon.ell_{1,2} (β₀ • LdomDeriv β₀ w)‖ ≤ C(a+1)^D P ‖w‖`
     and `‖Canon.ellF (β₀ • LdomDeriv β₀ w)‖ ≤ C(a+1)^D P³ ‖w‖`,
   - (`outerrowsv4:result`): complementary outer-row derivative bounds
     `‖(β₀ • deriv ell_j_dom β₀).comp (1 - riesz_j)‖ ≤ C * (a + 1) ^ D * P` for all `j = 1, 2, f`.
-/
import ThermoBlowup.ActualK1
import ThermoBlowup.ActualK6a
import ThermoBlowup.BurnRows5
import ThermoBlowup.Wave2_W11

namespace ThermoBlowup.Actual

open MeasureTheory Set Filter Topology Complex Metric
open ThermoBlowup.Canon ThermoBlowup.BurnRows ThermoBlowup.Wave2
open KummerFrame SectorGreen SectorGreen.Robin CutIdent GreenIdent BurnLowREnergy
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat

/-! ### Section 1: Frame-Annulus Kummer, Free-Frame Identity, Fuel Energy, and Local Frame Row -/

section FrameAnnulusKummer

/-- Positive compact parameter region `frameKb = {b : ℂ | 1 / 4 ≤ b.re ∧ ‖b‖ ≤ 3 / 2}` covering
both frame circles `|z - λ_j| ≤ (3 / 16) a` (`j = 1, 2`) once `|λ_j - j a| ≤ a / 32`. -/
def frameKb : Set ℂ := {b : ℂ | 1 / 4 ≤ b.re ∧ ‖b‖ ≤ 3 / 2}

lemma isCompact_frameKb : IsCompact frameKb := by
  refine (isCompact_closedBall (0 : ℂ) (3 / 2)).of_isClosed_subset ?_ (fun b hb => by
    rw [mem_closedBall_zero_iff]; exact hb.2)
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_norm continuous_const)

lemma frameKb_ne_zero {b : ℂ} (hb : b ∈ frameKb) : b ≠ 0 := fun h0 => by
  have h1 := hb.1; rw [h0, Complex.zero_re] at h1; norm_num at h1

lemma frameKb_re_gt_neg_one {b : ℂ} (hb : b ∈ frameKb) : -1 < b.re := by
  linarith only [hb.1]

lemma frameKb_subset_lowAnnulus : frameKb ⊆ lowAnnulus (1 / 4) 2 := fun b hb => by
  have hbn : 1 / 4 ≤ ‖b‖ := hb.1.trans (Complex.re_le_norm b)
  exact ⟨by linarith only [hb.1], by linarith only [hbn], by linarith only [hb.2]⟩

lemma frameKb_subset_lowAnnulusCl : frameKb ⊆ lowAnnulusCl (1 / 4) 2 := fun b hb => by
  have h := frameKb_subset_lowAnnulus hb
  exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩

set_option maxHeartbeats 2500000 in
/-- **Three-region frame kernel bound on `frameKb`**: exact analogue of
`BurnRows5c.m3_frameKernel_bounds_compact` for `b = z / (2a) ∈ frameKb` (`N = 2`, `B₀ = 3/2`). -/
theorem m3_frameKernel_bounds_frame :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a →
      ∀ z : ℂ, z / (2 * (a : ℂ)) ∈ frameKb →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ μ ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ y : ℝ, 0 ≤ y →
        (y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ (2 + 4)) ∧
        (1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C) ∧
        (x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
          C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) := by
  let B₀ : ℝ := 3 / 2
  let N : ℕ := 2
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; norm_num
  have hB₀N : B₀ ≤ (N : ℝ) := by dsimp only [B₀, N]; norm_num
  have hK := isCompact_frameKb
  have hK0 : ∀ b ∈ frameKb, b ≠ 0 := fun _ hb => frameKb_ne_zero hb
  have hKre : ∀ b ∈ frameKb, -1 < b.re := fun _ hb => frameKb_re_gt_neg_one hb
  obtain ⟨a₁, CM, ha₁, hCM, hM1⟩ := m1_logDeriv_asymp_compact hK hK0 hKre
  obtain ⟨a₂, cW, _, ha₂, hcW, _, hM2⟩ := m2_wronskian_bounds_compact hK hK0 hKre
  obtain ⟨a₃, _, CH, ha₃, _, hCH, hMag⟩ := evenHm_magnitude_compact one_pos hK hK0 hKre
  let CU : ℝ := 528 + 4 * (2 * B₀ + 1) ^ 2 + 40 * (2 * B₀ + 1)
  let a₀ : ℝ := max (max (max a₁ a₂) (max a₃ 1)) (max (max 800 (128 * (2 * B₀ + 1))) (2 * CU))
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le one_pos
    ((le_max_right a₃ 1).trans ((le_max_right _ _).trans (le_max_left _ _)))
  let C_S : ℝ := (1 + 4 * (N : ℝ) * tsumPolyConst N) * (3 / 2 : ℝ) ^ (N + 1)
  have hCS0 : 0 < C_S := by have := tsumPolyConst_pos N; positivity
  let C₁ : ℝ := (16 * Real.exp 1 / cW) * ((B₀ + 4) * C_S)
  let C₂ : ℝ := ((B₀ + 3) + 2 * B₀ + 4 * CM) * (32 * CH * Real.exp 1 / cW)
  let C₃ : ℝ := (16 * CH * Real.exp 1 / cW) * (B₀ + 4 + 2 * B₀ + 4 * CM)
  let C : ℝ := max C₁ (max C₂ C₃) + 1
  have hC₁C : C₁ ≤ C := by dsimp only [C]; linarith [le_max_left C₁ (max C₂ C₃)]
  have hC₂C : C₂ ≤ C := by dsimp only [C]; linarith [(le_max_left C₂ C₃).trans (le_max_right C₁ _)]
  have hC₃C : C₃ ≤ C := by dsimp only [C]; linarith [(le_max_right C₂ C₃).trans (le_max_right C₁ _)]
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C₁]; positivity) hC₁C
  refine ⟨a₀, C, ha₀_pos, hC_pos, fun a ha z hzb ν hν μ hμ x hx y hy0 => ?_⟩
  have ha1 : a₁ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ha))
  have ha2 : a₂ ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ha))
  have ha3 : a₃ ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ha))
  have ha_ge1 : (1 : ℝ) ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ha))
  have ha800 : (800 : ℝ) ≤ a :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ha))
  have haB : 128 * (2 * B₀ + 1) ≤ a :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ha))
  have haCU : 2 * CU ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  let b : ℂ := z / (2 * (a : ℂ))
  have hb_mem : b ∈ frameKb := hzb
  have hbre_lo : (1 / 4 : ℝ) ≤ b.re := hb_mem.1
  have hbn_le : ‖b‖ ≤ B₀ := hb_mem.2
  have hbre_hi : b.re ≤ 2 := (Complex.re_le_norm b).trans (hbn_le.trans (by dsimp only [B₀]; norm_num))
  have hbn_N : ‖b‖ ≤ (N : ℝ) := hbn_le.trans hB₀N
  have hzn : ‖z‖ ≤ 2 * B₀ * a := by
    have h1 : ‖b‖ = ‖z‖ / (2 * a) := by
      dsimp only [b]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    rw [h1, div_le_iff₀ (by positivity)] at hbn_le
    linarith
  have h1ν_norm : ‖(1 : ℂ) - (ν : ℂ)‖ = 1 - ν := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hν.2])]
  have h1ν_le : 1 - ν ≤ 1 / 2 := by linarith [hν.1]
  have h1ν_nn : 0 ≤ 1 - ν := by linarith [hν.2]
  have hμ_norm : ‖(μ : ℂ)‖ = μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ.1]
  have hlin_coef : ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ ≤ (B₀ + 1) * a := by
    calc ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖
        ≤ ‖(1 - (ν : ℂ)) * z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ = (1 - ν) * ‖z‖ + μ := by rw [norm_mul, h1ν_norm, hμ_norm]
      _ ≤ (1 / 2) * (2 * B₀ * a) + 1 * a := by
          have : (1 - ν) * ‖z‖ ≤ (1 / 2) * (2 * B₀ * a) :=
            mul_le_mul h1ν_le hzn (norm_nonneg _) (by norm_num)
          nlinarith [hμ.2, ha_ge1]
      _ = (B₀ + 1) * a := by ring
  have hW_lo : cW * Real.sqrt a ≤ ‖wronskian a b 1‖ := (hM2 a ha2 b hb_mem 1).2.1
  have hW_nz : wronskian a b 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hW_lo)
  have hx_half : (1 / 2 : ℝ) ≤ x := by linarith [hx.1]
  have hYx_hi : ‖recY a b x‖ ≤ Real.exp 1 * (a * x ^ 2 / 2) ^ (-b.re) :=
    (recY_magnitude (B := B₀) hbn_le ha800 haB haCU x hx_half).2
  have h2b_le : (2 : ℝ) ^ b.re ≤ 4 := by
    calc (2 : ℝ) ^ b.re ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hbre_hi
      _ = 4 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- Region 1: `0 ≤ y ≤ 1/2`
    intro hyhalf
    have hyx : y < x := by linarith [hx.1]
    have hy1 : y ≤ 1 := by linarith
    have hpow_x : (a * x ^ 2 / 2) ^ (-b.re) ≤ 16 * Real.sqrt a := by
      have hsplit : (a * x ^ 2 / 2) ^ (-b.re) = a ^ (-b.re) * (x ^ 2 / 2) ^ (-b.re) := by
        rw [show a * x ^ 2 / 2 = a * (x ^ 2 / 2) by ring, Real.mul_rpow ha0.le (by positivity)]
      rw [hsplit]
      have ha_pow : a ^ (-b.re) ≤ Real.sqrt a := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le ha_ge1 (by linarith only [hbre_lo])
      have hx2_lo : (1 / 4 : ℝ) ≤ x ^ 2 / 2 := by nlinarith [hx.1]
      have hx_pow : (x ^ 2 / 2) ^ (-b.re) ≤ 16 := by
        have hinv : (x ^ 2 / 2)⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        calc (x ^ 2 / 2) ^ (-b.re) = ((x ^ 2 / 2)⁻¹) ^ b.re := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          _ ≤ (4 : ℝ) ^ b.re := Real.rpow_le_rpow (by positivity) hinv (by linarith only [hbre_lo])
          _ ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hbre_hi
          _ = 16 := by norm_num
      have := mul_le_mul ha_pow hx_pow (Real.rpow_pos_of_pos (by positivity) _).le (Real.sqrt_nonneg a)
      linarith
    have hpref : ‖recY a b x‖ / ‖wronskian a b 1‖ ≤ 16 * Real.exp 1 / cW := by
      have hsqp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
      calc ‖recY a b x‖ / ‖wronskian a b 1‖
          ≤ (Real.exp 1 * (16 * Real.sqrt a)) / (cW * Real.sqrt a) :=
            div_le_div₀ (by positivity)
              (hYx_hi.trans (mul_le_mul_of_nonneg_left hpow_x (Real.exp_pos _).le))
              (by positivity) hW_lo
        _ = 16 * Real.exp 1 / cW := by field_simp
    have hS0 : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ C_S * a ^ (N + 1) := by
      refine (serSol_cold_poly_bound_compact ha_ge1 hbn_N hy0 hy1).trans ?_
      have := tsumPolyConst_pos N; dsimp only [C_S]; gcongr; linarith
    have hS1 : ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ C_S * a ^ (N + 2) :=
      serSol1_cold_poly_bound_compact ha_ge1 hbn_N hy0 hy1
    have hcoef1 : ‖(1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)‖ ≤ (B₀ + 2) * a := by
      calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ + ‖(1 - (ν : ℂ)) * (a : ℂ)‖ := norm_sub_le _ _
        _ ≤ (B₀ + 1) * a + (1 - ν) * a := by
            rw [norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; linarith
        _ ≤ (B₀ + 2) * a := by nlinarith
    have hcoef2 : ‖(1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ)‖ ≤ a := by
      rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ha0, abs_of_nonneg hy0]
      have h1 : (1 - ν) * a * y ≤ (1 / 2) * a * 1 := by gcongr
      linarith only [h1, ha0]
    have ha_pow1 : a ^ (N + 2) ≤ a ^ (N + 4) := pow_le_pow_right₀ ha_ge1 (by omega)
    have ha_pow2 : a ^ (N + 3) ≤ a ^ (N + 4) := pow_le_pow_right₀ ha_ge1 (by omega)
    rw [frameKernel_of_lt a ν μ z hyx, norm_mul, norm_neg, norm_div]
    change ‖recY a b x‖ / ‖wronskian a b 1‖ * _ ≤ _
    have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)) *
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
        (1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
        (B₀ + 4) * C_S * a ^ (N + 4) := by
      calc _ ≤ ‖((1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)) *
                serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ +
              ‖(1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ :=
            norm_sub_le _ _
        _ ≤ ((B₀ + 2) * a) * (C_S * a ^ (N + 1)) + a * (C_S * a ^ (N + 2)) := by
            rw [norm_mul, norm_mul]
            exact add_le_add (mul_le_mul hcoef1 hS0 (norm_nonneg _) (by positivity))
              (mul_le_mul hcoef2 hS1 (norm_nonneg _) ha0.le)
        _ = (B₀ + 2) * C_S * a ^ (N + 2) + C_S * a ^ (N + 3) := by
            rw [show N + 2 = (N + 1) + 1 by omega, show N + 3 = (N + 1) + 2 by omega,
              pow_succ, pow_add]; ring
        _ ≤ (B₀ + 2) * C_S * a ^ (N + 4) + C_S * a ^ (N + 4) := by gcongr
        _ ≤ (B₀ + 4) * C_S * a ^ (N + 4) := by
            have : 0 ≤ C_S * a ^ (N + 4) := by positivity
            nlinarith
    calc ‖recY a b x‖ / ‖wronskian a b 1‖ * _
        ≤ (16 * Real.exp 1 / cW) * ((B₀ + 4) * C_S * a ^ (N + 4)) :=
          mul_le_mul hpref hbr (norm_nonneg _) (by positivity)
      _ = C₁ * a ^ (N + 4) := by dsimp only [C₁]; ring
      _ ≤ C * a ^ (N + 4) := mul_le_mul_of_nonneg_right hC₁C (by positivity)
  · -- Region 2: `1/2 ≤ y ≤ x`
    intro hyhalf hyx
    have hy0' : 0 < y := by linarith
    obtain ⟨hSnz, -, hShi⟩ := hMag a ha3 b hb_mem y hyhalf
    obtain ⟨-, -, hHlog, -⟩ := hM1 a ha1 b hb_mem y hyhalf
    rw [(evenHm_hasDerivAt a b y).deriv, evenH_mul_gaussWeight] at hHlog
    let CΓ : ℝ := 32 * CH * Real.exp 1 / cW
    have hCΓ0 : 0 < CΓ := by positivity
    have hGam : ‖physGamma a z x y‖ ≤ CΓ / a := by
      rw [physGamma_of_le a z hyx, norm_mul, norm_neg, norm_div]
      change ‖recY a b x‖ / ‖wronskian a b 1‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ _
      have hyx_pow : (y / x) ^ (2 * b.re) ≤ 4 := by
        have hle1 : y / x ≤ 1 := (div_le_one hx0).mpr hyx
        exact (Real.rpow_le_rpow (by positivity) hle1 (by linarith only [hbre_lo])).trans
          (by rw [Real.one_rpow]; norm_num)
      have hcancel := rpow_kernel_cancel (r := b.re) ha0 hy0' hx0
      have hnum : ‖recY a b x‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
          (CH * Real.exp 1) * ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re)) := by
        calc _ ≤ (Real.exp 1 * (a * x ^ 2 / 2) ^ (-b.re)) *
              (CH * (Real.sqrt a * y) ^ (2 * b.re - 1)) :=
              mul_le_mul hYx_hi hShi (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc ‖recY a b x‖ / ‖wronskian a b 1‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖
          = (‖recY a b x‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖) / ‖wronskian a b 1‖ := by ring
        _ ≤ ((CH * Real.exp 1) * ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re))) /
              (cW * Real.sqrt a) := div_le_div₀ (by positivity) hnum (by positivity) hW_lo
        _ = (CH * Real.exp 1 / cW) *
              ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re) / Real.sqrt a) := by ring
        _ = (CH * Real.exp 1 / cW) * ((2 : ℝ) ^ b.re * (y / x) ^ (2 * b.re) / (a * y)) := by rw [hcancel]
        _ ≤ (CH * Real.exp 1 / cW) * (4 * 4 / (a * (1 / 2))) := by gcongr
        _ = CΓ / a := by dsimp only [CΓ]; field_simp; ring
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · rw [frameKernel_diag a ν μ z hx0.ne' hW_nz, norm_mul]
      calc ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ * ‖physGamma a z y y‖
          ≤ ((B₀ + 1) * a) * (CΓ / a) := mul_le_mul hlin_coef hGam (norm_nonneg _) (by positivity)
        _ = (B₀ + 1) * CΓ := by field_simp
        _ ≤ C₂ := by dsimp only [C₂, CΓ]; nlinarith [hCΓ0, hB₀_pos, hCM]
        _ ≤ C := hC₂C
    · rw [frameKernel_of_lt_factored a ν μ z hlt hSnz, norm_mul]
      have h1y : ‖(1 : ℂ) + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y)‖ ≤ 2 * B₀ + 4 * CM := by
        have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0'.ne'
        have e : (1 : ℂ) + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
            serSol 1 a 0 (2 * (a : ℂ) * b - a) y) =
            2 * b + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
              serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ)) := by
          field_simp; ring
        rw [e]
        have h2b : ‖2 * b‖ ≤ 2 * B₀ := by rw [norm_mul, Complex.norm_ofNat]; linarith
        have hy_err : ‖(y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
            serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ))‖ ≤ 4 * CM := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0']
          calc y * ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
                serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ)‖
              ≤ y * (CM / (a * y ^ 3)) := mul_le_mul_of_nonneg_left hHlog hy0'.le
            _ = CM / (a * y ^ 2) := by field_simp [hy0'.ne', ha0.ne']
            _ ≤ 4 * CM := by
                rw [div_le_iff₀ (by positivity)]
                have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith only [hyhalf]
                have hay2 : (1 / 4 : ℝ) ≤ a * y ^ 2 := by nlinarith only [hy2, ha_ge1]
                nlinarith only [hay2, hCM]
        exact (norm_add_le _ _).trans (add_le_add h2b hy_err)
      have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ)) - (1 - (ν : ℂ)) * (a : ℂ) *
          (1 + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
            serSol 1 a 0 (2 * (a : ℂ) * b - a) y))‖ ≤ ((B₀ + 3) + 2 * B₀ + 4 * CM) * a := by
        calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ +
              ‖(1 - (ν : ℂ)) * (a : ℂ) * (1 + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
                serSol 1 a 0 (2 * (a : ℂ) * b - a) y))‖ := norm_sub_le _ _
          _ ≤ (B₀ + 1) * a + (1 - ν) * a * (2 * B₀ + 4 * CM) := by
              rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
              exact add_le_add hlin_coef (mul_le_mul_of_nonneg_left h1y (mul_nonneg h1ν_nn ha0.le))
          _ ≤ (B₀ + 1) * a + 1 * a * (2 * B₀ + 4 * CM) := by
              have hnn : 0 ≤ a * (2 * B₀ + 4 * CM) := by positivity
              have hle : 1 - ν ≤ 1 := by linarith only [h1ν_le]
              nlinarith only [hle, hnn]
          _ ≤ ((B₀ + 3) + 2 * B₀ + 4 * CM) * a := by linarith only [ha0]
      calc ‖physGamma a z x y‖ * _
          ≤ (CΓ / a) * (((B₀ + 3) + 2 * B₀ + 4 * CM) * a) :=
            mul_le_mul hGam hbr (norm_nonneg _) (by positivity)
        _ = C₂ := by dsimp only [C₂, CΓ]; field_simp [ha0.ne', hcW.ne']
        _ ≤ C := hC₂C
  · -- Region 3: `x ≤ y`
    intro hxy
    have hy_half : (1 / 2 : ℝ) ≤ y := by linarith [hx.1]
    have hy0' : 0 < y := by linarith
    obtain ⟨-, -, hSxi⟩ := hMag a ha3 b hb_mem x hx_half
    obtain ⟨-, hYnz, -, hYlog⟩ := hM1 a ha1 b hb_mem y hy_half
    have hYy_hi : ‖recY a b y‖ ≤ Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) :=
      (recY_magnitude (B := B₀) hbn_le ha800 haB haCU y hy_half).2
    have hGam : ‖physGamma a z x y‖ ≤
        (16 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
      rw [physGamma_of_ge_exp a z hxy, norm_mul, norm_neg, norm_div, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      change ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ / ‖wronskian a b 1‖ * _ ≤ _
      have hxy_pow : (x / y) ^ (2 * b.re) ≤ 2 * (1 + y) := by
        have hle1 : x / y ≤ 1 := (div_le_one hy0').mpr hxy
        exact (Real.rpow_le_rpow (by positivity) hle1 (by linarith only [hbre_lo])).trans
          (by rw [Real.one_rpow]; linarith)
      have hcancel := rpow_kernel_cancel (r := b.re) ha0 hx0 hy0'
      have hnum : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ ≤
          (CH * Real.exp 1) * ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re)) := by
        calc _ ≤ (CH * (Real.sqrt a * x) ^ (2 * b.re - 1)) *
              (Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re)) :=
              mul_le_mul hSxi hYy_hi (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hax : a * (1 / 2) ≤ a * x := mul_le_mul_of_nonneg_left (by linarith [hx.1]) ha0.le
      have hfrac : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ / ‖wronskian a b 1‖ ≤
          (16 * CH * Real.exp 1 / cW) / a * (1 + y) := by
        calc _ ≤ ((CH * Real.exp 1) *
              ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re))) /
              (cW * Real.sqrt a) := div_le_div₀ (by positivity) hnum (by positivity) hW_lo
          _ = (CH * Real.exp 1 / cW) *
              ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re) / Real.sqrt a) := by ring
          _ = (CH * Real.exp 1 / cW) * ((2 : ℝ) ^ b.re * (x / y) ^ (2 * b.re) / (a * x)) := by
              rw [hcancel]
          _ ≤ (CH * Real.exp 1 / cW) * (4 * (2 * (1 + y)) / (a * (1 / 2))) := by gcongr
          _ = (16 * CH * Real.exp 1 / cW) / a * (1 + y) := by field_simp; ring
      exact mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
    have h1y2 : 1 ≤ (1 + y) ^ 2 := by nlinarith only [hy0']
    have ha_sq : a ≤ a ^ 2 := by nlinarith only [ha_ge1]
    have ha1y2 : a ≤ a ^ 2 * (1 + y) ^ 2 := ha_sq.trans (le_mul_of_one_le_right (sq_nonneg a) h1y2)
    rcases eq_or_lt_of_le hxy with rfl | hgt
    · rw [frameKernel_diag a ν μ z hx0.ne' hW_nz, norm_mul]
      have hcoef : (B₀ + 1) * a ≤ (B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + x) ^ 2 := by
        calc (B₀ + 1) * a ≤ (B₀ + 4 + 2 * B₀ + 4 * CM) * a := by
              nlinarith only [ha0, hB₀_pos, hCM]
          _ ≤ (B₀ + 4 + 2 * B₀ + 4 * CM) * (a ^ 2 * (1 + x) ^ 2) :=
              mul_le_mul_of_nonneg_left ha1y2 (by positivity)
          _ = _ := by ring
      calc ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ * ‖physGamma a z x x‖
          ≤ ((B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + x) ^ 2) *
              ((16 * CH * Real.exp 1 / cW) / a * (1 + x) * Real.exp (-(a * (x ^ 2 - x ^ 2) / 2))) :=
            mul_le_mul (hlin_coef.trans hcoef) hGam (norm_nonneg _) (by positivity)
        _ = C₃ * a * (1 + x) ^ 3 * Real.exp (-(a * (x ^ 2 - x ^ 2) / 2)) := by
            dsimp only [C₃]; field_simp [ha0.ne', hcW.ne']
        _ ≤ C * a * (1 + x) ^ 3 * Real.exp (-(a * (x ^ 2 - x ^ 2) / 2)) := by gcongr
    · rw [frameKernel_of_gt_factored a ν μ z hgt hYnz, norm_mul]
      have h1y : ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y)‖ ≤ 1 + 2 * B₀ + 4 * CM := by
        have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0'.ne'
        have e : (1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y) =
            (1 - 2 * b) + (y : ℂ) * (recY1 a b y / recY a b y + 2 * b / (y : ℂ)) := by
          field_simp; ring
        rw [e]
        have h12b : ‖(1 : ℂ) - 2 * b‖ ≤ 1 + 2 * B₀ := by
          calc ‖(1 : ℂ) - 2 * b‖ ≤ ‖(1 : ℂ)‖ + ‖2 * b‖ := norm_sub_le _ _
            _ ≤ 1 + 2 * B₀ := by rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith only [hbn_le]
        have hy_err : ‖(y : ℂ) * (recY1 a b y / recY a b y + 2 * b / (y : ℂ))‖ ≤ 4 * CM := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0']
          calc y * ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ ≤ y * (CM / (a * y ^ 3)) :=
                mul_le_mul_of_nonneg_left hYlog hy0'.le
            _ = CM / (a * y ^ 2) := by field_simp [hy0'.ne', ha0.ne']
            _ ≤ 4 * CM := by
                rw [div_le_iff₀ (by positivity)]
                have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith only [hy_half]
                have hay2 : (1 / 4 : ℝ) ≤ a * y ^ 2 := by nlinarith only [hy2, ha_ge1]
                nlinarith only [hay2, hCM]
        exact (norm_add_le _ _).trans (add_le_add h12b hy_err)
      have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ)) - (1 - (ν : ℂ)) * (a : ℂ) *
          (1 + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ))‖ ≤
          (B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + y) ^ 2 := by
        have hinner : ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ)‖ ≤
            (1 + 2 * B₀ + 4 * CM) + a * y ^ 2 := by
          calc _ ≤ ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y)‖ + ‖((a * y ^ 2 : ℝ) : ℂ)‖ :=
                norm_sub_le _ _
            _ ≤ (1 + 2 * B₀ + 4 * CM) + a * y ^ 2 := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                linarith only [h1y]
        have hy2 : y ^ 2 ≤ (1 + y) ^ 2 := pow_le_pow_left₀ hy0'.le (by linarith only [hy0']) 2
        calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ +
              ‖(1 - (ν : ℂ)) * (a : ℂ) *
                (1 + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ))‖ :=
              norm_sub_le _ _
          _ ≤ (B₀ + 1) * a + (1 - ν) * a * ((1 + 2 * B₀ + 4 * CM) + a * y ^ 2) := by
              rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
              exact add_le_add hlin_coef (mul_le_mul_of_nonneg_left hinner (mul_nonneg h1ν_nn ha0.le))
          _ ≤ (B₀ + 1) * a + 1 * a * ((1 + 2 * B₀ + 4 * CM) + a * y ^ 2) := by
              have hnn : 0 ≤ a * ((1 + 2 * B₀ + 4 * CM) + a * y ^ 2) := by positivity
              have hle : 1 - ν ≤ 1 := by linarith only [h1ν_le]
              nlinarith only [hle, hnn]
          _ = (B₀ + 2 + 2 * B₀ + 4 * CM) * a + a ^ 2 * y ^ 2 := by ring
          _ ≤ (B₀ + 2 + 2 * B₀ + 4 * CM) * (a ^ 2 * (1 + y) ^ 2) + a ^ 2 * (1 + y) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left ha1y2 (by positivity))
                (mul_le_mul_of_nonneg_left hy2 (sq_nonneg a))
          _ ≤ (B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + y) ^ 2 := by
              have hnn : 0 ≤ a ^ 2 * (1 + y) ^ 2 := by positivity
              nlinarith only [hnn]
      calc ‖physGamma a z x y‖ * _
          ≤ ((16 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) *
              ((B₀ + 4 + 2 * B₀ + 4 * CM) * a ^ 2 * (1 + y) ^ 2) :=
            mul_le_mul hGam hbr (norm_nonneg _) (by positivity)
        _ = C₃ * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
            dsimp only [C₃]; field_simp [ha0.ne', hcW.ne']
        _ ≤ C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by gcongr

end FrameAnnulusKummer

section FrameAnnulusIdentity

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Polynomial bounds on `recY` and `recY1` for `y ≥ 1/2`, `‖b‖ ≤ B₀`, `-(1/2) ≤ b.re`, `a ≥ aRecY B₀`. -/
lemma recY_recY1_poly_bound_frame {B₀ : ℝ} {b : ℂ} (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a)
    (hb : ‖b‖ ≤ B₀) (hbre : -(1 / 2 : ℝ) ≤ b.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 / 2 ≤ y →
      ‖recY a b y‖ ≤ C * (1 + y) ∧ ‖recY1 a b y‖ ≤ C * (1 + y) := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha0 : 0 < a := by linarith
  have ha128 : 128 * (2 * B₀ + 1) ≤ a := ((le_max_right 800 _).trans (le_max_left _ _)).trans haB
  have haCU : 2 * (528 + 4 * (2 * B₀ + 1) ^ 2 + 40 * (2 * B₀ + 1)) ≤ a :=
    (le_max_right _ _).trans haB
  have hlog := recY_logDeriv_asymp hb ha8 ha128
  have hmag := recY_magnitude hb ha8 ha128 haCU
  let CU : ℝ := 528 + 4 * (2 * B₀ + 1) ^ 2 + 40 * (2 * B₀ + 1)
  have hCU0 : 0 ≤ CU := by positivity
  have hbre1 : -b.re ≤ 1 / 2 := by linarith only [hbre]
  let C1 : ℝ := Real.exp 1 * max a 1
  let C2 : ℝ := 4 * B₀ + 8 * CU / a
  refine ⟨max C1 (C1 * C2), by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hay : 1 ≤ a * y ^ 2 / 2 := by
    have : 1 / 4 ≤ y ^ 2 := by nlinarith
    nlinarith
  have hpow : (a * y ^ 2 / 2) ^ (-b.re) ≤ (a * y ^ 2 / 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hay hbre1
  have hsq : (a * y ^ 2 / 2) ^ (1 / 2 : ℝ) ≤ max a 1 * (1 + y) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : a * y ^ 2 / 2 ≤ (max a 1 * (1 + y)) ^ 2 := by
      have ha_le : a ≤ max a 1 := le_max_left a 1
      have h1m : 1 ≤ max a 1 := le_max_right a 1
      have ha_le2 : a ≤ max a 1 ^ 2 := by nlinarith
      have hy2 : y ^ 2 ≤ (1 + y) ^ 2 := by nlinarith
      have hay2 : a * y ^ 2 / 2 ≤ a * y ^ 2 := by nlinarith [sq_nonneg y]
      calc a * y ^ 2 / 2 ≤ a * y ^ 2 := hay2
        _ ≤ max a 1 ^ 2 * (1 + y) ^ 2 := mul_le_mul ha_le2 hy2 (sq_nonneg y) (by positivity)
        _ = (max a 1 * (1 + y)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
  have hY : ‖recY a b y‖ ≤ C1 * (1 + y) := by
    calc ‖recY a b y‖ ≤ Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) := (hmag y hy).2
      _ ≤ Real.exp 1 * (max a 1 * (1 + y)) :=
          mul_le_mul_of_nonneg_left (hpow.trans hsq) (Real.exp_pos 1).le
      _ = C1 * (1 + y) := by ring
  have hratio : ‖recY1 a b y / recY a b y‖ ≤ C2 := by
    have hl := (hlog y hy).2
    have hsplit : recY1 a b y / recY a b y =
        (recY1 a b y / recY a b y + 2 * b / (y : ℂ)) - 2 * b / (y : ℂ) := by ring
    rw [hsplit]
    have h2b : ‖2 * b / (y : ℂ)‖ ≤ 4 * B₀ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0,
        Complex.norm_ofNat, div_le_iff₀ hy0]
      nlinarith
    have hcu : CU / (a * y ^ 3) ≤ 8 * CU / a := by
      have hy3 : (1 / 8 : ℝ) ≤ y ^ 3 := by
        have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith only [hy]
        nlinarith only [hy, hy2]
      rw [div_le_div_iff₀ (by positivity) ha0]
      calc CU * a = 8 * CU * (a * (1 / 8)) := by ring
        _ ≤ 8 * CU * (a * y ^ 3) := by gcongr
    calc ‖(recY1 a b y / recY a b y + 2 * b / (y : ℂ)) - 2 * b / (y : ℂ)‖
        ≤ ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ + ‖2 * b / (y : ℂ)‖ := norm_sub_le _ _
      _ ≤ CU / (a * y ^ 3) + 4 * B₀ := add_le_add hl h2b
      _ ≤ 8 * CU / a + 4 * B₀ := by linarith
      _ = C2 := by dsimp only [C2]; ring
  have hY1 : ‖recY1 a b y‖ ≤ C1 * C2 * (1 + y) := by
    have hnz : recY a b y ≠ 0 := (hlog y hy).1
    have hmul : recY1 a b y = (recY1 a b y / recY a b y) * recY a b y := by field_simp
    rw [hmul, norm_mul]
    calc ‖recY1 a b y / recY a b y‖ * ‖recY a b y‖
        ≤ C2 * (C1 * (1 + y)) := mul_le_mul hratio hY (norm_nonneg _) (by positivity)
      _ = C1 * C2 * (1 + y) := by ring
  exact ⟨hY.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)),
    hY1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))⟩

/-- Integrability of `physGamma a z x y * P(y)` on `Ioc 0 x` and `Ioi x` for `-(a/8) ≤ z.re`. -/
lemma integrableOn_physGamma_mul_poly_frame {B₀ : ℝ} {z : ℂ} (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a)
    (hz : -(a / 8) ≤ z.re) (hzn : ‖z‖ ≤ 2 * B₀ * a)
    {x : ℝ} (hx : 1 / 2 ≤ x) {P : ℝ → ℂ} (hPc : Continuous P) {CP : ℝ} {kP : ℕ}
    (hPbd : ∀ y : ℝ, 0 ≤ y → ‖P y‖ ≤ CP * (1 + y) ^ kP) :
    IntegrableOn (fun y : ℝ => physGamma a z x y * P y) (Ioc 0 x) ∧
    IntegrableOn (fun y : ℝ => physGamma a z x y * P y) (Ioi x) := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  let b : ℂ := z / (2 * (a : ℂ))
  have hb_le : ‖b‖ ≤ B₀ := by
    dsimp only [b]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  have hbre : -(1 / 2 : ℝ) ≤ b.re := by
    have he : b.re = z.re / (2 * a) := by
      dsimp only [b]
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    rw [he, le_div_iff₀ (mul_pos two_pos ha)]; linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound_frame hB₀ haB hb_le hbre
  constructor
  · have hc : Continuous (fun y : ℝ => -(recY a b x / wronskian a b 1) *
        serSol 1 a 0 (2 * (a : ℂ) * b - a) y * P y) := by
      have hS : Continuous (serSol 1 a 0 (2 * (a : ℂ) * b - a)) :=
        continuous_iff_continuousAt.mpr fun y =>
          (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
      exact (continuous_const.mul hS).mul hPc
    exact (hc.integrableOn_Ioc (μ := volume)).congr_fun
      (fun y hy => by rw [physGamma_of_le a z hy.2]) measurableSet_Ioc
  · have hc : Continuous (fun y : ℝ => -(evenH a b x / wronskian a b 1) *
        recG a b y * P y) := by
      have hR : Continuous (recG a b) :=
        continuous_iff_continuousAt.mpr fun y => (recG_hasDerivAt a b y).continuousAt
      exact (continuous_const.mul hR).mul hPc
    let pR : ℝ := ‖evenH a b x / wronskian a b 1‖
    have hdom : IntegrableOn (fun y : ℝ =>
        pR * CY * CP * ((1 + y) ^ (1 + kP) * gaussWeight a y)) (Ioi x) :=
      ((integrableOn_poly_mul_gaussWeight ha (1 + kP)).mono_set
        (Ioi_subset_Ioi hx0.le)).const_mul (pR * CY * CP)
    have h1 : IntegrableOn (fun y : ℝ => -(evenH a b x / wronskian a b 1) *
        recG a b y * P y) (Ioi x) := by
      refine hdom.mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
      have hy0 : 0 ≤ y := by linarith
      have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
      have hG : ‖recG a b y‖ ≤ CY * (1 + y) * gaussWeight a y := by
        rw [← recY_mul_gaussWeight a b y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (gaussWeight_pos a y)]
        exact mul_le_mul_of_nonneg_right (hYbd y hyh).1 hgw0
      rw [norm_mul, norm_mul, norm_neg]
      have hPb := hPbd y hy0
      calc pR * ‖recG a b y‖ * ‖P y‖
          ≤ pR * (CY * (1 + y) * gaussWeight a y) * (CP * (1 + y) ^ kP) := by gcongr
        _ = pR * CY * CP * ((1 + y) ^ (1 + kP) * gaussWeight a y) := by
            rw [pow_add, pow_one]; ring
    exact h1.congr_fun (fun y hy => by rw [physGamma_of_ge a z (le_of_lt hy)]) measurableSet_Ioi

set_option maxHeartbeats 2000000 in
/-- Action of `physGamma` on Hermite functions for `-(a/8) ≤ z.re` and `‖z‖ ≤ 2 B₀ a`. -/
theorem physGamma_hermite_frame {B₀ : ℝ} {z : ℂ} (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a)
    (hz : -(a / 8) ≤ z.re) (hzn : ‖z‖ ≤ 2 * B₀ * a)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0) {x : ℝ} (hx : 1 / 2 ≤ x)
    (n : ℕ) (hzn0 : z + 2 * (a : ℂ) * (n : ℂ) ≠ 0) :
    ∫ y in Ioi (0 : ℝ), physGamma a z x y * (hermFun a n y : ℂ) =
      (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * (hermFun a n x : ℂ) := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  let b : ℂ := z / (2 * (a : ℂ))
  have h2ab : 2 * (a : ℂ) * b = z := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    dsimp only [b]; field_simp
  have hb_le : ‖b‖ ≤ B₀ := by
    dsimp only [b]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  have hbre : -(1 / 2 : ℝ) ≤ b.re := by
    have he : b.re = z.re / (2 * a) := by
      dsimp only [b]
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    rw [he, le_div_iff₀ (mul_pos two_pos ha)]; linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound_frame hB₀ haB hb_le hbre
  obtain ⟨Ch, hCh, kh, hhbd⟩ := hermFun_poly_bound ha n
  obtain ⟨Cd, hCd, kd, hdbd⟩ := hermDeriv_poly_bound ha n
  have hC0 : ∀ y, HasDerivAt (fun t => (hermFun a n t : ℂ)) (hermDeriv a n y : ℂ) y := fun y =>
    (hasDerivAt_hermFun ha.le n y).ofReal_comp
  have hC1 : ∀ y, HasDerivAt (fun t => (hermDeriv a n t : ℂ)) (hermDeriv2 a n y : ℂ) y := fun y =>
    (hasDerivAt_hermDeriv ha.le n y).ofReal_comp
  have hOU : ∀ y : ℝ, (hermDeriv2 a n y : ℂ) - ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) =
      -(2 * (a : ℂ) * (n : ℂ)) * (hermFun a n y : ℂ) := fun y => by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (hermFun_ou ha.le n y)
    push_cast at h ⊢; exact h
  have hch_cont : Continuous (fun y : ℝ => (hermFun a n y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_hermFun a n)
  obtain ⟨hIL_int, hIR_int⟩ := integrableOn_physGamma_mul_poly_frame hB₀ haB hz hzn hx hch_cont
    (CP := Ch) (kP := kh) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hhbd y hy
  let fL : ℝ → ℂ := fun y => (gaussWeight a y : ℂ) *
      (evenH1 a b y * (hermFun a n y : ℂ) - evenH a b y * (hermDeriv a n y : ℂ))
  have hfLd : ∀ y : ℝ, HasDerivAt fL
      ((z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) y := by
    intro y
    have h1 := ((evenH1_hasDerivAt a b y).mul (hC0 y)).sub ((evenH_hasDerivAt a b y).mul (hC1 y))
    have h := (hasDerivAt_gaussWeight a y).mul h1
    refine h.congr_deriv ?_
    have hoH := evenH_ode a b y
    have hH2 : evenH2 a b y = ((a * y : ℝ) : ℂ) * evenH1 a b y + z * evenH a b y := by
      rw [h2ab] at hoH; linear_combination hoH
    have hh2 : (hermDeriv2 a n y : ℂ) = ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) -
        2 * (a : ℂ) * (n : ℂ) * (hermFun a n y : ℂ) := by linear_combination hOU y
    simp only [Pi.sub_apply, Pi.mul_apply]; rw [hH2, hh2]; push_cast; ring
  have hfL0 : fL 0 = 0 := by simp [fL, evenH1_zero, hermDeriv_at_zero]
  have hintL_cont : Continuous (fun y : ℝ =>
      (z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) := by
    have he1 : Continuous (fun y : ℝ => evenH a b y * (gaussWeight a y : ℂ)) := by
      have : (fun y : ℝ => evenH a b y * (gaussWeight a y : ℂ)) =
          serSol 1 a 0 (2 * (a : ℂ) * b - a) := funext (evenH_mul_gaussWeight a b)
      rw [this]
      exact continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    exact (continuous_const.mul he1).mul hch_cont
  have hFTCL : ∫ y in Ioc (0 : ℝ) x,
      (z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ) =
      fL x := by
    rw [← intervalIntegral.integral_of_le hx0.le]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hfLd y)
      (hintL_cont.intervalIntegrable 0 x)
    rw [hfL0, sub_zero] at h; exact h
  have hIL_eq : ∫ y in Ioc (0 : ℝ) x, physGamma a z x y * (hermFun a n y : ℂ) =
      -(recY a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * fL x := by
    have hcongr : ∀ y ∈ Ioc (0 : ℝ) x, physGamma a z x y * (hermFun a n y : ℂ) =
        -(recY a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
          ((z + 2 * (a : ℂ) * (n : ℂ)) * (evenH a b y * (gaussWeight a y : ℂ)) *
            (hermFun a n y : ℂ)) := fun y hy => by
      rw [physGamma_of_le a z hy.2, ← evenH_mul_gaussWeight a b y]
      dsimp only [b]; field_simp [hzn0, hW]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul, hFTCL]
  let fR : ℝ → ℂ := fun y => (gaussWeight a y : ℂ) *
      (recY1 a b y * (hermFun a n y : ℂ) - recY a b y * (hermDeriv a n y : ℂ))
  have hfRd : ∀ y : ℝ, HasDerivAt fR
      ((z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) y := by
    intro y
    have h1 := ((recY1_hasDerivAt a b y).mul (hC0 y)).sub ((recY_hasDerivAt a b y).mul (hC1 y))
    have h := (hasDerivAt_gaussWeight a y).mul h1
    refine h.congr_deriv ?_
    have hoY := recY_ode a b y
    have hY2 : recY2 a b y = ((a * y : ℝ) : ℂ) * recY1 a b y + z * recY a b y := by
      rw [h2ab] at hoY; linear_combination hoY
    have hh2 : (hermDeriv2 a n y : ℂ) = ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) -
        2 * (a : ℂ) * (n : ℂ) * (hermFun a n y : ℂ) := by linear_combination hOU y
    simp only [Pi.sub_apply, Pi.mul_apply]; rw [hY2, hh2]; push_cast; ring
  have hfR_cont : Continuous fR :=
    continuous_iff_continuousAt.mpr fun y => (hfRd y).continuousAt
  have hfR'_cont : Continuous (fun y : ℝ =>
      (z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ)) := by
    have hr : Continuous (recY a b) :=
      continuous_iff_continuousAt.mpr fun y => (recY_hasDerivAt a b y).continuousAt
    exact (continuous_const.mul (hr.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (by fun_prop))))).mul hch_cont
  have hfR'_int : IntegrableOn (fun y : ℝ =>
      (z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ))
      (Ioi x) := by
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (1 + kh)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (‖z + 2 * (a : ℂ) * (n : ℂ)‖ * CY * Ch)
    refine hdom.mono' hfR'_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gaussWeight_pos a y)]
    have hY := (hYbd y hyh).1
    have hh := hhbd y hy0
    calc ‖z + 2 * (a : ℂ) * (n : ℂ)‖ * (‖recY a b y‖ * gaussWeight a y) * |hermFun a n y|
        ≤ ‖z + 2 * (a : ℂ) * (n : ℂ)‖ * ((CY * (1 + y)) * gaussWeight a y) *
            (Ch * (1 + y) ^ kh) := by gcongr
      _ = ‖z + 2 * (a : ℂ) * (n : ℂ)‖ * CY * Ch * ((1 + y) ^ (1 + kh) * gaussWeight a y) := by
          rw [pow_add, pow_one]; ring
  have hfR_int : IntegrableOn fR (Ioi x) := by
    let km := max kh kd
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (1 + km)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (CY * (Ch + Cd))
    refine hdom.mono' hfR_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have h1y : 1 ≤ 1 + y := by linarith
    dsimp only [fR]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussWeight_pos a y)]
    have h1 := (hYbd y hyh).1
    have h2 := (hYbd y hyh).2
    have h3 : |hermFun a n y| ≤ Ch * (1 + y) ^ km :=
      (hhbd y hy0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (le_max_left _ _)) hCh.le)
    have h4 : |hermDeriv a n y| ≤ Cd * (1 + y) ^ km :=
      (hdbd y hy0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (le_max_right _ _)) hCd.le)
    have hsub : ‖recY1 a b y * (hermFun a n y : ℂ) - recY a b y * (hermDeriv a n y : ℂ)‖ ≤
        CY * (Ch + Cd) * (1 + y) ^ (1 + km) := by
      calc _ ≤ ‖recY1 a b y * (hermFun a n y : ℂ)‖ + ‖recY a b y * (hermDeriv a n y : ℂ)‖ :=
            norm_sub_le _ _
        _ = ‖recY1 a b y‖ * |hermFun a n y| + ‖recY a b y‖ * |hermDeriv a n y| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (CY * (1 + y)) * (Ch * (1 + y) ^ km) + (CY * (1 + y)) * (Cd * (1 + y) ^ km) := by
            gcongr
        _ = CY * (Ch + Cd) * (1 + y) ^ (1 + km) := by rw [pow_add, pow_one]; ring
    calc gaussWeight a y * ‖recY1 a b y * (hermFun a n y : ℂ) -
            recY a b y * (hermDeriv a n y : ℂ)‖
        ≤ gaussWeight a y * (CY * (Ch + Cd) * (1 + y) ^ (1 + km)) :=
          mul_le_mul_of_nonneg_left hsub (gaussWeight_pos a y).le
      _ = CY * (Ch + Cd) * ((1 + y) ^ (1 + km) * gaussWeight a y) := by ring
  have hfR_lim : Tendsto fR atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun y _ => hfRd y) hfR'_int hfR_int
  have hFTCR : ∫ y in Ioi x,
      (z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) * (hermFun a n y : ℂ) =
      -fR x := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hfR_cont.continuousWithinAt
      (fun y _ => hfRd y) hfR'_int hfR_lim
  have hIR_eq : ∫ y in Ioi x, physGamma a z x y * (hermFun a n y : ℂ) =
      (evenH a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * fR x := by
    have hcongr : ∀ y ∈ Ioi x, physGamma a z x y * (hermFun a n y : ℂ) =
        -(evenH a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
          ((z + 2 * (a : ℂ) * (n : ℂ)) * (recY a b y * (gaussWeight a y : ℂ)) *
            (hermFun a n y : ℂ)) := fun y hy => by
      rw [physGamma_of_ge a z (le_of_lt hy), ← recY_mul_gaussWeight a b y]
      dsimp only [b]; field_simp [hzn0, hW]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hFTCR]; ring
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIL_int hIR_int,
    hIL_eq, hIR_eq]
  have hW_x : (gaussWeight a x : ℂ) * (evenH a b x * recY1 a b x - evenH1 a b x * recY a b x) =
      wronskian a b 1 := by rw [← wronskian_const a b x]; rfl
  dsimp only [fL, fR]
  have e : -(recY a b x / wronskian a b 1) * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
        ((gaussWeight a x : ℂ) * (evenH1 a b x * (hermFun a n x : ℂ) -
          evenH a b x * (hermDeriv a n x : ℂ))) +
      evenH a b x / wronskian a b 1 * (z + 2 * (a : ℂ) * (n : ℂ))⁻¹ *
        ((gaussWeight a x : ℂ) * (recY1 a b x * (hermFun a n x : ℂ) -
          recY a b x * (hermDeriv a n x : ℂ))) =
      ((gaussWeight a x : ℂ) * (evenH a b x * recY1 a b x - evenH1 a b x * recY a b x)) /
        wronskian a b 1 * ((z + 2 * (a : ℂ) * (n : ℂ))⁻¹ * (hermFun a n x : ℂ)) := by ring
  rw [e, hW_x, div_self hW, one_mul]

set_option maxHeartbeats 2500000 in
/-- Action of `frameKernel` on Hermite functions for `-(a/8) ≤ z.re`, `z ≠ 0`, `‖z‖ ≤ 2 B₀ a`. -/
theorem frameKernel_hermite_frame {B₀ ν μ : ℝ} {z : ℂ} (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzn : ‖z‖ ≤ 2 * B₀ * a)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0) {x : ℝ} (hx : 1 / 2 ≤ x) (n : ℕ) :
    ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a)
        (frameB (by linarith [aRecY_ge_800 B₀] : 0 < a) hz hz0 ν μ
          (hermiteBasis (by linarith [aRecY_ge_800 B₀] : 0 < a) n)) x =
      (ν : ℂ) * (hermFun a n x : ℂ) +
        ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * (hermFun a n y : ℂ) := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  let b : ℂ := z / (2 * (a : ℂ))
  have hb_le : ‖b‖ ≤ B₀ := by
    dsimp only [b]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    linarith
  have hbre : -(1 / 2 : ℝ) ≤ b.re := by
    have he : b.re = z.re / (2 * a) := by
      dsimp only [b]
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    rw [he, le_div_iff₀ (mul_pos two_pos ha)]; linarith
  obtain ⟨CY, hCY, hYbd⟩ := recY_recY1_poly_bound_frame hB₀ haB hb_le hbre
  obtain ⟨Ch, hCh, kh, hhbd⟩ := hermFun_poly_bound ha n
  obtain ⟨Cd, hCd, kd, hdbd⟩ := hermDeriv_poly_bound ha n
  have hzn_ne : ∀ m : ℕ, z + 2 * (a : ℂ) * (m : ℂ) ≠ 0 := fun m hm => by
    have hp := frame_den_pos ha hz hz0 m
    rw [hm, norm_zero] at hp; exact lt_irrefl 0 hp
  have hch_cont : Continuous (fun y : ℝ => (hermFun a n y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_hermFun a n)
  have hcd_cont : Continuous (fun y : ℝ => (((y * hermDeriv a n y : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp (continuous_id.mul (continuous_hermDeriv a n))
  obtain ⟨hPG_L, hPG_R⟩ := integrableOn_physGamma_mul_poly_frame hB₀ haB hz hzn hx hch_cont
    (CP := Ch) (kP := kh) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hhbd y hy
  obtain ⟨hPGy_L, hPGy_R⟩ := integrableOn_physGamma_mul_poly_frame hB₀ haB hz hzn hx hcd_cont
    (CP := Cd) (kP := 1 + kd) fun y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy, pow_add, pow_one]
      have h1 := hdbd y hy
      have hy1 : y ≤ 1 + y := by linarith
      calc y * |hermDeriv a n y| ≤ (1 + y) * (Cd * (1 + y) ^ kd) := by gcongr
        _ = Cd * ((1 + y) * (1 + y) ^ kd) := by ring
  let gL : ℝ → ℂ := fun y => -(recY a b x / wronskian a b 1) *
      ((y : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y * (hermFun a n y : ℂ))
  let gL' : ℝ → ℂ := fun y => -(recY a b x / wronskian a b 1) *
      ((serSol 1 a 0 (2 * (a : ℂ) * b - a) y +
          (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y) * (hermFun a n y : ℂ) +
        (y : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y * (hermDeriv a n y : ℂ))
  have hgLd : ∀ y : ℝ, HasDerivAt gL (gL' y) y := fun y => by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    have hS := serSol_hasDerivAt one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y
    have hh := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    refine (((ht.mul hS).mul hh).const_mul _).congr_deriv ?_
    simp only [gL', Pi.mul_apply]; ring
  have hgL'_cont : Continuous gL' := by
    have hS : Continuous (serSol 1 a 0 (2 * (a : ℂ) * b - a)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    have hS1 : Continuous (serSol1 1 a 0 (2 * (a : ℂ) * b - a)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (serSol1_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    have hd_c : Continuous (fun y : ℝ => (hermDeriv a n y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_hermDeriv a n)
    exact ((((hS.add (Complex.continuous_ofReal.mul hS1)).mul hch_cont).add
      ((Complex.continuous_ofReal.mul hS).mul hd_c))).const_mul _
  have hFTCL : ∫ y in Ioc (0 : ℝ) x, gL' y = gL x := by
    rw [← intervalIntegral.integral_of_le hx0.le]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hgLd y)
      (hgL'_cont.intervalIntegrable 0 x)
    have h0 : gL 0 = 0 := by simp [gL]
    rw [h0, sub_zero] at h; exact h
  let gR : ℝ → ℂ := fun y => -(evenH a b x / wronskian a b 1) *
      ((y : ℂ) * recG a b y * (hermFun a n y : ℂ))
  let gR' : ℝ → ℂ := fun y => -(evenH a b x / wronskian a b 1) *
      ((recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ) +
        (y : ℂ) * recG a b y * (hermDeriv a n y : ℂ))
  have hgRd : ∀ y : ℝ, HasDerivAt gR (gR' y) y := fun y => by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    have hR := recG_hasDerivAt a b y
    have hh := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    refine (((ht.mul hR).mul hh).const_mul _).congr_deriv ?_
    simp only [gR', Pi.mul_apply]; ring
  have hgR_cont : Continuous gR :=
    continuous_iff_continuousAt.mpr fun y => (hgRd y).continuousAt
  have hgR'_cont : Continuous gR' := by
    have hR : Continuous (recG a b) :=
      continuous_iff_continuousAt.mpr fun y => (recG_hasDerivAt a b y).continuousAt
    have hR1 : Continuous (recG1 a b) :=
      continuous_iff_continuousAt.mpr fun y => (recG1_hasDerivAt a b y).continuousAt
    have hd_c : Continuous (fun y : ℝ => (hermDeriv a n y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_hermDeriv a n)
    exact ((((hR.add (Complex.continuous_ofReal.mul hR1)).mul hch_cont).add
      ((Complex.continuous_ofReal.mul hR).mul hd_c))).const_mul _
  have hrecG_bd : ∀ y : ℝ, 1 / 2 ≤ y →
      ‖recG a b y‖ ≤ CY * (1 + y) * gaussWeight a y ∧
      ‖recG1 a b y‖ ≤ (1 + a) * CY * (1 + y) ^ 2 * gaussWeight a y := fun y hy => by
    have h0 : 0 ≤ y := by linarith
    have hG : recG a b y = recY a b y * (gaussWeight a y : ℂ) := (recY_mul_gaussWeight a b y).symm
    have hG1 : recG1 a b y = (recY1 a b y - ((a * y : ℝ) : ℂ) * recY a b y) * (gaussWeight a y : ℂ) := by
      have hd1 := recG_hasDerivAt a b y
      have hd2 := (recY_hasDerivAt a b y).mul (hasDerivAt_gaussWeight a y)
      have heq : recG a b = fun t => recY a b t * (gaussWeight a t : ℂ) :=
        funext fun t => (recY_mul_gaussWeight a b t).symm
      rw [heq] at hd1; rw [hd1.unique hd2]; push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussWeight_pos a y)]
      exact mul_le_mul_of_nonneg_right (hYbd y hy).1 (gaussWeight_pos a y).le
    · rw [hG1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussWeight_pos a y)]
      have hsub : ‖recY1 a b y - ((a * y : ℝ) : ℂ) * recY a b y‖ ≤ (1 + a) * CY * (1 + y) ^ 2 := by
        calc _ ≤ ‖recY1 a b y‖ + ‖((a * y : ℝ) : ℂ) * recY a b y‖ := norm_sub_le _ _
          _ = ‖recY1 a b y‖ + a * y * ‖recY a b y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          _ ≤ CY * (1 + y) + a * y * (CY * (1 + y)) := by
              have := (hYbd y hy).1; have := (hYbd y hy).2; gcongr
          _ ≤ CY * (1 + y) ^ 2 + a * (1 + y) * (CY * (1 + y)) := by
              have h1y : 1 + y ≤ (1 + y) ^ 2 := by nlinarith
              have hy1 : y ≤ 1 + y := by linarith
              have : 0 ≤ CY * (1 + y) := by positivity
              nlinarith
          _ = (1 + a) * CY * (1 + y) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right hsub (gaussWeight_pos a y).le
  let pR : ℝ := ‖evenH a b x / wronskian a b 1‖
  have hgR_int : IntegrableOn gR (Ioi x) := by
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (2 + kh)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (pR * CY * Ch)
    refine hdom.mono' hgR_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
    dsimp only [gR]
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy0]
    have h1 := (hrecG_bd y hyh).1
    have h2 := hhbd y hy0
    have hy1 : y ≤ 1 + y := by linarith
    calc pR * (y * ‖recG a b y‖ * |hermFun a n y|)
        ≤ pR * ((1 + y) * (CY * (1 + y) * gaussWeight a y) * (Ch * (1 + y) ^ kh)) := by gcongr
      _ = pR * CY * Ch * ((1 + y) ^ (2 + kh) * gaussWeight a y) := by rw [pow_add, sq]; ring
  have hgR'_int : IntegrableOn gR' (Ioi x) := by
    let km := max kh kd
    have hdom := ((integrableOn_poly_mul_gaussWeight ha (3 + km)).mono_set
      (Ioi_subset_Ioi hx0.le)).const_mul (pR * ((2 + a) * CY * Ch + CY * Cd))
    refine hdom.mono' hgR'_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyh : 1 / 2 ≤ y := hx.trans (le_of_lt hy)
    have hy0 : 0 ≤ y := by linarith
    have h1y : 1 ≤ 1 + y := by linarith
    have hgw0 : 0 ≤ gaussWeight a y := (gaussWeight_pos a y).le
    dsimp only [gR']; rw [norm_mul, norm_neg]
    have hG := (hrecG_bd y hyh).1
    have hG1 := (hrecG_bd y hyh).2
    have hh : |hermFun a n y| ≤ Ch * (1 + y) ^ km :=
      (hhbd y hy0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (le_max_left _ _)) hCh.le)
    have hd : |hermDeriv a n y| ≤ Cd * (1 + y) ^ km :=
      (hdbd y hy0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (le_max_right _ _)) hCd.le)
    have hbr : ‖(recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ) +
        (y : ℂ) * recG a b y * (hermDeriv a n y : ℂ)‖ ≤
        ((2 + a) * CY * Ch + CY * Cd) * ((1 + y) ^ (3 + km) * gaussWeight a y) := by
      have hy1 : y ≤ 1 + y := by linarith
      have ht1 : ‖recG a b y + (y : ℂ) * recG1 a b y‖ ≤
          (2 + a) * CY * (1 + y) ^ 3 * gaussWeight a y := by
        calc _ ≤ ‖recG a b y‖ + ‖(y : ℂ) * recG1 a b y‖ := norm_add_le _ _
          _ = ‖recG a b y‖ + y * ‖recG1 a b y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
          _ ≤ CY * (1 + y) * gaussWeight a y +
              (1 + y) * ((1 + a) * CY * (1 + y) ^ 2 * gaussWeight a y) := by gcongr
          _ ≤ CY * (1 + y) ^ 3 * gaussWeight a y +
              (1 + a) * CY * (1 + y) ^ 3 * gaussWeight a y := by
              have h13 : 1 + y ≤ (1 + y) ^ 3 := by nlinarith
              have hpos : 0 ≤ CY * gaussWeight a y := by positivity
              nlinarith [show (1 + y) * ((1 + a) * CY * (1 + y) ^ 2 * gaussWeight a y) =
                (1 + a) * CY * (1 + y) ^ 3 * gaussWeight a y by ring]
          _ = (2 + a) * CY * (1 + y) ^ 3 * gaussWeight a y := by ring
      have ht2 : ‖(y : ℂ) * recG a b y‖ ≤ CY * (1 + y) ^ 3 * gaussWeight a y := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
        have h12 : (1 + y) ^ 2 ≤ (1 + y) ^ 3 := by nlinarith
        calc y * ‖recG a b y‖ ≤ (1 + y) * (CY * (1 + y) * gaussWeight a y) := by gcongr
          _ = CY * (1 + y) ^ 2 * gaussWeight a y := by ring
          _ ≤ CY * (1 + y) ^ 3 * gaussWeight a y := by gcongr
      calc _ ≤ ‖(recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ)‖ +
            ‖(y : ℂ) * recG a b y * (hermDeriv a n y : ℂ)‖ := norm_add_le _ _
        _ = ‖recG a b y + (y : ℂ) * recG1 a b y‖ * |hermFun a n y| +
            ‖(y : ℂ) * recG a b y‖ * |hermDeriv a n y| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ((2 + a) * CY * (1 + y) ^ 3 * gaussWeight a y) * (Ch * (1 + y) ^ km) +
            (CY * (1 + y) ^ 3 * gaussWeight a y) * (Cd * (1 + y) ^ km) := by gcongr
        _ = ((2 + a) * CY * Ch + CY * Cd) * ((1 + y) ^ (3 + km) * gaussWeight a y) := by
            rw [pow_add]; ring
    calc pR * ‖(recG a b y + (y : ℂ) * recG1 a b y) * (hermFun a n y : ℂ) +
          (y : ℂ) * recG a b y * (hermDeriv a n y : ℂ)‖
        ≤ pR * (((2 + a) * CY * Ch + CY * Cd) * ((1 + y) ^ (3 + km) * gaussWeight a y)) :=
          mul_le_mul_of_nonneg_left hbr (norm_nonneg _)
      _ = pR * ((2 + a) * CY * Ch + CY * Cd) * ((1 + y) ^ (3 + km) * gaussWeight a y) := by ring
  have hgR_lim : Tendsto gR atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun y _ => hgRd y) hgR'_int hgR_int
  have hFTCR : ∫ y in Ioi x, gR' y = -gR x := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hgR_cont.continuousWithinAt
      (fun y _ => hgRd y) hgR'_int hgR_lim
  have hgL_eq_gR : gL x = gR x := by
    dsimp only [gL, gR]
    rw [← evenH_mul_gaussWeight a b x, ← recY_mul_gaussWeight a b x]; ring
  have hae_L : (fun y => deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ))
      =ᵐ[volume.restrict (Ioc 0 x)]
      (fun y => gL' y - physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy => ?_)
    dsimp only
    rw [(hasDerivAt_mul_physGamma_of_lt a z hy.2).deriv, physGamma_of_le a z hy.2.le]
    dsimp only [gL', b]; push_cast; ring
  have hIBP_L : ∫ y in Ioc (0 : ℝ) x,
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ) =
      gL x - ∫ y in Ioc (0 : ℝ) x, physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := by
    rw [integral_congr_ae hae_L, integral_sub (hgL'_cont.integrableOn_Ioc (μ := volume)) hPGy_L, hFTCL]
  have hIBP_R : ∫ y in Ioi x,
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ) =
      -gR x - ∫ y in Ioi x, physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := by
    have hcongr : ∀ y ∈ Ioi x, deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y *
        (hermFun a n y : ℂ) =
        gR' y - physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ)) := fun y hy => by
      rw [(hasDerivAt_mul_physGamma_of_gt a z hy).deriv, physGamma_of_ge a z (le_of_lt hy)]
      dsimp only [gR', b]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hgR'_int hPGy_R, hFTCR]
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  have hPG_int : IntegrableOn (fun y : ℝ => physGamma a z x y * (hermFun a n y : ℂ)) (Ioi 0) := by
    rw [hunion]; exact hPG_L.union hPG_R
  have hD_int_L : IntegrableOn (fun y : ℝ =>
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ)) (Ioc 0 x) :=
    ((hgL'_cont.integrableOn_Ioc (μ := volume)).sub hPGy_L).congr hae_L.symm
  have hD_int_R : IntegrableOn (fun y : ℝ =>
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ)) (Ioi x) := by
    refine (hgR'_int.sub hPGy_R).congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [(hasDerivAt_mul_physGamma_of_gt a z hy).deriv, physGamma_of_ge a z (le_of_lt hy)]
    dsimp only [gR', b]; push_cast; ring
  have hD_int : IntegrableOn (fun y : ℝ =>
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ)) (Ioi 0) := by
    rw [hunion]; exact hD_int_L.union hD_int_R
  have hIBP : ∫ y in Ioi (0 : ℝ),
      deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ) =
      -(∫ y in Ioi (0 : ℝ), physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ))) := by
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hD_int_L hD_int_R,
      hIBP_L, hIBP_R, hgL_eq_gR,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hPGy_L hPGy_R]
    ring
  have hFK : ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * (hermFun a n y : ℂ) =
      ((1 - (ν : ℂ)) * z - (μ : ℂ)) *
          (∫ y in Ioi (0 : ℝ), physGamma a z x y * (hermFun a n y : ℂ)) +
        (1 - (ν : ℂ)) * (a : ℂ) *
          (∫ y in Ioi (0 : ℝ), physGamma a z x y * (((y * hermDeriv a n y : ℝ) : ℂ))) := by
    have hsplit : (fun y : ℝ => frameKernel a ν μ z x y * (hermFun a n y : ℂ)) =
        fun y => (((1 - (ν : ℂ)) * z - (μ : ℂ)) * (physGamma a z x y * (hermFun a n y : ℂ))) -
          ((1 - (ν : ℂ)) * (a : ℂ) *
            (deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y * (hermFun a n y : ℂ))) := by
      funext y; unfold frameKernel; ring
    rw [hsplit, integral_sub (hPG_int.const_mul _) (hD_int.const_mul _),
      integral_const_mul, integral_const_mul, hIBP]
    ring
  have hB_eval : ∀ m : ℕ, frameB ha hz hz0 ν μ (hermiteBasis ha m) =
      (1 - (μ : ℂ) * resCoeff a z m) • hermiteBasis ha m +
        (match m with
        | 0 => 0
        | k + 1 => ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z k) • hermiteBasis ha k) := fun m => by
    apply (hermiteBasis ha).repr.injective; apply lp.ext; funext j
    rw [repr_frameB, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rcases m with _ | k
    · simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, add_zero, (hermiteBasis ha).repr_self,
        lp.single_apply, Pi.single_apply]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    · simp only [map_smul, (hermiteBasis ha).repr_self, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, lp.single_apply, Pi.single_apply]
      by_cases h1 : j = k + 1
      · subst h1; simp
      · by_cases h2 : j = k
        · subst h2; simp
        · simp [h1, h2]
  change ouRep ha (frameB ha hz hz0 ν μ (hermiteBasis ha n)) x = _
  rw [hFK, physGamma_hermite_frame hB₀ haB hz hzn hW hx n (hzn_ne n)]
  rcases n with _ | k
  · have hzero : (fun y : ℝ => physGamma a z x y * (((y * hermDeriv a 0 y : ℝ) : ℂ))) =
        fun _ => 0 := by funext y; simp [hermDeriv_zero]
    rw [hzero, integral_zero, mul_zero, add_zero, hB_eval 0, add_zero,
      ouRep_smul_of_mem ha _ (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩)
        (mem_formDomain_of_ouDomain ha
          ⟨_, (ouDomain ha).smul_mem _ (hermiteBasis_mem_ouDomain ha 0)⟩) hx0.le,
      ouRep_hermiteBasis ha 0 hx0.le]
    have hr0 : resCoeff a z 0 = z⁻¹ := by simp [resCoeff]
    rw [hr0]; simp only [Nat.cast_zero, mul_zero, add_zero]
    field_simp; ring
  · have hdil : (fun y : ℝ => physGamma a z x y * (((y * hermDeriv a (k + 1) y : ℝ) : ℂ))) =
        fun y => ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) * (physGamma a z x y * (hermFun a (k + 1) y : ℂ)) +
          ((Real.sqrt ((2 * (k : ℝ) + 2) * (2 * k + 1)) : ℝ) : ℂ) *
            (physGamma a z x y * (hermFun a k y : ℂ)) := by
      funext y; rw [hermFun_dilation ha k y]; push_cast; ring
    obtain ⟨Ck, hCk, kk, hkbd⟩ := hermFun_poly_bound ha k
    have hchk_cont : Continuous (fun y : ℝ => (hermFun a k y : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_hermFun a k)
    obtain ⟨hPGk_L, hPGk_R⟩ := integrableOn_physGamma_mul_poly_frame hB₀ haB hz hzn hx hchk_cont
      (CP := Ck) (kP := kk) fun y hy => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hkbd y hy
    have hPG_k : IntegrableOn (fun y : ℝ => physGamma a z x y * (hermFun a k y : ℂ)) (Ioi 0) := by
      rw [hunion]; exact hPGk_L.union hPGk_R
    rw [hdil, integral_add (hPG_int.const_mul _) (hPG_k.const_mul _), integral_const_mul,
      integral_const_mul, physGamma_hermite_frame hB₀ haB hz hzn hW hx (k + 1) (hzn_ne (k + 1)),
      physGamma_hermite_frame hB₀ haB hz hzn hW hx k (hzn_ne k)]
    have hm1 := mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem
      (1 - (μ : ℂ) * resCoeff a z (k + 1)) (hermiteBasis_mem_ouDomain ha (k + 1))⟩
    have hm2 := mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem
      ((((1 - ν) * a : ℝ) : ℂ) * dilShift a z k) (hermiteBasis_mem_ouDomain ha k)⟩
    have hm12 := add_mem_formDomain ha hm1 hm2
    rw [hB_eval (k + 1), ouRep_add_of_mem ha hm1 hm2 hm12 hx0.le,
      ouRep_smul_of_mem ha _ (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha (k + 1)⟩)
        hm1 hx0.le,
      ouRep_smul_of_mem ha _ (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha k⟩)
        hm2 hx0.le,
      ouRep_hermiteBasis ha (k + 1) hx0.le, ouRep_hermiteBasis ha k hx0.le]
    have hr1 : resCoeff a z (k + 1) = (z + 2 * (a : ℂ) * ((k + 1 : ℕ) : ℂ))⁻¹ := by
      simp [resCoeff]
    have hds : dilShift a z k = ((Real.sqrt ((2 * (k : ℝ) + 2) * (2 * k + 1)) : ℝ) : ℂ) *
        (z + 2 * (a : ℂ) * (k : ℂ))⁻¹ := by
      simp [dilShift, resCoeff]
    rw [hr1, hds]
    have hnz1 := hzn_ne (k + 1)
    have hnz0 := hzn_ne k
    push_cast at hnz1 hnz0 ⊢
    field_simp; ring

set_option maxHeartbeats 2000000 in
/-- **Free-frame kernel identity for `-(a/8) ≤ z.re`, `δa ≤ ‖z‖ ≤ 2 B₀ a`**: generalizes
`BurnRows5c.frameB_identity_compact` to arbitrary positive `Re z` (covering `frameKb`). -/
theorem frameB_identity_frame {B₀ δ ν μ C x : ℝ} {N_k : ℕ} {z : ℂ}
    (hB₀ : 0 ≤ B₀) (haB : aRecY B₀ ≤ a) (hδ : 0 < δ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzδ : δ * a ≤ ‖z‖)
    (hzn : ‖z‖ ≤ 2 * B₀ * a)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hC0 : 0 ≤ C)
    (h1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ (N_k + 4))
    (h2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C)
    (h3 : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)))
    {Y : 𝓗} (hY : Y ∈ formDomain (by linarith [aRecY_ge_800 B₀] : 0 < a)) :
    ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a)
        (frameB (by linarith [aRecY_ge_800 B₀] : 0 < a) hz hz0 ν μ Y) x =
      (ν : ℂ) * ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a) Y x +
        ∫ y in Ioi (0 : ℝ),
          frameKernel a ν μ z x y * ouRep (by linarith [aRecY_ge_800 B₀] : 0 < a) Y y := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 B₀).trans haB
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hμa : μ ≤ a := by linarith
  have hxh : 1 / 2 ≤ x := by linarith [hx.1]
  have hx0 : 0 ≤ x := by linarith
  have haNk : 1 ≤ a ^ N_k := one_le_pow₀ ha1
  have h1' : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ (C * a ^ N_k) * a ^ 4 :=
    fun y hy0 hy1 => (h1 y hy0 hy1).trans (le_of_eq (by rw [pow_add]; ring))
  have h2' : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ N_k :=
    fun y hy1 hy2 => (h2 y hy1 hy2).trans (le_mul_of_one_le_right hC0 haNk)
  have h3' : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      (C * a ^ N_k) * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := fun y hxy =>
    (h3 y hxy).trans (by
      have : C ≤ C * a ^ N_k := le_mul_of_one_le_right hC0 haNk
      have hy0' : 0 ≤ 1 + y := by linarith
      gcongr)
  obtain ⟨k, hk⟩ := frameKernel_inner_rep ha hx h1' h2' h3'
  rw [hk Y hY]
  have htrunc_id : ∀ N : ℕ,
      ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x =
        (ν : ℂ) * ouRep ha (hTrunc ha Y N) x + inner ℂ k (hTrunc ha Y N) := by
    intro N
    induction N with
    | zero =>
      have h0 : hTrunc ha Y 0 = 0 := by simp [hTrunc]
      rw [h0, map_zero, inner_zero_right, add_zero]
      have hrep0 : ouRep ha (0 : 𝓗) x = 0 := by
        have h := ouRep_smul_of_mem ha (0 : ℂ)
          (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩)
          (by rw [zero_smul]; exact mem_formDomain_of_ouDomain ha ⟨0, (ouDomain ha).zero_mem⟩) hx0
        rw [zero_smul, zero_mul] at h; exact h
      rw [hrep0, mul_zero]
    | succ N ih =>
      let c := ((hermiteBasis ha).repr Y : ℕ → ℂ) N
      have hsplit : hTrunc ha Y (N + 1) = hTrunc ha Y N + c • hermiteBasis ha N := by
        unfold hTrunc; rw [Finset.sum_range_succ]
      have hN_mem : hTrunc ha Y N ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩
      have hbas_mem : hermiteBasis ha N ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩
      have hc_mem : c • hermiteBasis ha N ∈ formDomain ha := smul_mem_formDomain ha c hbas_mem
      have hN1_mem : hTrunc ha Y (N + 1) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y (N + 1)⟩
      have hBN_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hN_mem).1
      have hBbas_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hbas_mem).1
      have hBc_mem : c • frameB ha hz hz0 ν μ (hermiteBasis ha N) ∈ formDomain ha :=
        smul_mem_formDomain ha c hBbas_mem
      have hBN1_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hN1_mem).1
      have hker_bas : ouRep ha (frameB ha hz hz0 ν μ (hermiteBasis ha N)) x =
          (ν : ℂ) * ouRep ha (hermiteBasis ha N) x + inner ℂ k (hermiteBasis ha N) := by
        rw [← hk (hermiteBasis ha N) hbas_mem, ouRep_hermiteBasis ha N hx0]
        have hcongr_ioi : Set.EqOn
            (fun y : ℝ => frameKernel a ν μ z x y * ouRep ha (hermiteBasis ha N) y)
            (fun y : ℝ => frameKernel a ν μ z x y * (hermFun a N y : ℂ)) (Ioi 0) :=
          fun y hy => by dsimp only; rw [ouRep_hermiteBasis ha N (le_of_lt hy)]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr_ioi]
        exact frameKernel_hermite_frame hB₀ haB hz hz0 hzn hW hxh N
      have hB_add : frameB ha hz hz0 ν μ (hTrunc ha Y (N + 1)) =
          frameB ha hz hz0 ν μ (hTrunc ha Y N) + c • frameB ha hz hz0 ν μ (hermiteBasis ha N) := by
        rw [hsplit, map_add, map_smul]
      rw [hB_add, ouRep_add_of_mem ha hBN_mem hBc_mem (by rw [← hB_add]; exact hBN1_mem) hx0,
        ouRep_smul_of_mem ha c hBbas_mem hBc_mem hx0, ih, hker_bas,
        hsplit, ouRep_add_of_mem ha hN_mem hc_mem (by rw [← hsplit]; exact hN1_mem) hx0,
        ouRep_smul_of_mem ha c hbas_mem hc_mem hx0, inner_add_right, inner_smul_right]
      ring
  obtain ⟨hlim_n, hlim_f⟩ := hTrunc_sub_tendsto ha hY
  have hsub_mem_fn : ∀ u v : 𝓗, u ∈ formDomain ha → v ∈ formDomain ha → u - v ∈ formDomain ha :=
    fun u v hu hv => by
      rw [sub_eq_add_neg]; exact add_mem_formDomain ha hu (by simpa [neg_one_smul] using smul_mem_formDomain ha (-1 : ℂ) hv)
  have hY_lim : Tendsto (fun N => ouRep ha (hTrunc ha Y N) x) atTop (𝓝 (ouRep ha Y x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let E := 2 * Real.sqrt 2 * Real.exp (a * (x + 1) ^ 2 / 4)
    have hEpos : 0 < E := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_n) (ε / (2 * E)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_f) ((ε / (2 * E)) ^ 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsub_mem : Y - hTrunc ha Y N ∈ formDomain ha :=
      hsub_mem_fn Y _ hY (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)
    have hsub_eq : ouRep ha Y x - ouRep ha (hTrunc ha Y N) x =
        ouRep ha (Y - hTrunc ha Y N) x := by
      have h := ouRep_add_of_mem ha hsub_mem (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)
        (by simpa [sub_add_cancel] using hY) hx0
      rw [sub_add_cancel] at h; linear_combination h
    rw [hsub_eq]
    have h1 := norm_ouRep_le ha hsub_mem hx0
    have hn1 : ‖Y - hTrunc ha Y N‖ < ε / (2 * E) := by
      have := hN₁ N (le_trans (le_max_left _ _) hN)
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    have hf1 : Real.sqrt (formNormSq ha (Y - hTrunc ha Y N)) < ε / (2 * E) := by
      have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
      have hnn : 0 ≤ formNormSq ha (Y - hTrunc ha Y N) :=
        tsum_nonneg fun n => by have := ha.le; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
      have := Real.sqrt_lt_sqrt hnn h2
      rwa [Real.sqrt_sq (by positivity)] at this
    calc ‖ouRep ha (Y - hTrunc ha Y N) x‖
        ≤ E * (‖Y - hTrunc ha Y N‖ + Real.sqrt (formNormSq ha (Y - hTrunc ha Y N))) := by
          dsimp only [E]; linarith
      _ < E * (ε / (2 * E) + ε / (2 * E)) := mul_lt_mul_of_pos_left (add_lt_add hn1 hf1) hEpos
      _ = ε := by field_simp; ring
  have hBY_lim : Tendsto (fun N => ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x)
      atTop (𝓝 (ouRep ha (frameB ha hz hz0 ν μ Y) x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let E := 2 * Real.sqrt 2 * Real.exp (a * (x + 1) ^ 2 / 4)
    let M := 9 + 6 / δ
    have hEpos : 0 < E := by positivity
    have hMpos : 0 < M := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_n) (ε / (2 * E * M)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_f) ((ε / (8 * E)) ^ 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsub_mem : Y - hTrunc ha Y N ∈ formDomain ha :=
      hsub_mem_fn Y _ hY (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)
    obtain ⟨hBsub_mem, hBsub_f⟩ :=
      ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hsub_mem
    have hBY_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hY).1
    have hBN_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa
      (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha Y N⟩)).1
    have hsub_eq : ouRep ha (frameB ha hz hz0 ν μ Y) x -
        ouRep ha (frameB ha hz hz0 ν μ (hTrunc ha Y N)) x =
        ouRep ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)) x := by
      have hadd : frameB ha hz hz0 ν μ (Y - hTrunc ha Y N) +
          frameB ha hz hz0 ν μ (hTrunc ha Y N) = frameB ha hz hz0 ν μ Y := by
        rw [← map_add, sub_add_cancel]
      have h := ouRep_add_of_mem ha hBsub_mem hBN_mem (by rw [hadd]; exact hBY_mem) hx0
      rw [hadd] at h; linear_combination h
    rw [hsub_eq]
    have h1 := norm_ouRep_le ha hBsub_mem hx0
    have hBn_op : ‖frameB ha hz hz0 ν μ‖ ≤ M :=
      ThermoBlowup.norm_frameB_le ha hδ hz hzδ hz0 hν1 hν2 hμ0 hμa
    have hBn : ‖frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)‖ < ε / (2 * E) := by
      have hn1 : ‖Y - hTrunc ha Y N‖ < ε / (2 * E * M) := by
        have := hN₁ N (le_trans (le_max_left _ _) hN)
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
      calc ‖frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)‖
          ≤ ‖frameB ha hz hz0 ν μ‖ * ‖Y - hTrunc ha Y N‖ := (frameB ha hz hz0 ν μ).le_opNorm _
        _ ≤ M * ‖Y - hTrunc ha Y N‖ := mul_le_mul_of_nonneg_right hBn_op (norm_nonneg _)
        _ < M * (ε / (2 * E * M)) := mul_lt_mul_of_pos_left hn1 hMpos
        _ = ε / (2 * E) := by field_simp
    have hBf : Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N))) <
        ε / (2 * E) := by
      have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
      have hnn : 0 ≤ formNormSq ha (Y - hTrunc ha Y N) :=
        tsum_nonneg fun n => by have := ha.le; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
      have hsq : Real.sqrt (formNormSq ha (Y - hTrunc ha Y N)) < ε / (8 * E) := by
        have := Real.sqrt_lt_sqrt hnn h2
        rwa [Real.sqrt_sq (by positivity)] at this
      calc Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)))
          ≤ Real.sqrt (16 * formNormSq ha (Y - hTrunc ha Y N)) := Real.sqrt_le_sqrt hBsub_f
        _ = 4 * Real.sqrt (formNormSq ha (Y - hTrunc ha Y N)) := by
            rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ < 4 * (ε / (8 * E)) := mul_lt_mul_of_pos_left hsq (by norm_num)
        _ = ε / (2 * E) := by field_simp; ring
    calc ‖ouRep ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)) x‖
        ≤ E * (‖frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)‖ +
            Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ (Y - hTrunc ha Y N)))) := by
          dsimp only [E]; linarith
      _ < E * (ε / (2 * E) + ε / (2 * E)) := mul_lt_mul_of_pos_left (add_lt_add hBn hBf) hEpos
      _ = ε := by field_simp; ring
  have hinner_lim : Tendsto (fun N => inner ℂ k (hTrunc ha Y N)) atTop (𝓝 (inner ℂ k Y)) := by
    have htr_lim : Tendsto (fun N => hTrunc ha Y N) atTop (𝓝 Y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hlim_n.congr fun N => norm_sub_rev _ _
    exact ((continuous_const.inner continuous_id).tendsto Y).comp htr_lim
  have hrhs_lim : Tendsto (fun N => (ν : ℂ) * ouRep ha (hTrunc ha Y N) x + inner ℂ k (hTrunc ha Y N))
      atTop (𝓝 ((ν : ℂ) * ouRep ha Y x + inner ℂ k Y)) :=
    (tendsto_const_nhds.mul hY_lim).add hinner_lim
  exact tendsto_nhds_unique hBY_lim (hrhs_lim.congr fun N => (htrunc_id N).symm)

/-- Form-domain energy bound for `Φ z g` when `|z.re| ≤ 3 * a`. -/
lemma fuel_formNormSq_le_of_resolvent_frame (Pr : CoupledProfile) {ν CPhi : ℝ} {z : ℂ}
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ1 : Pr.μ ≤ 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) (hzre : |z.re| ≤ 3 * a)
    (hΦn : ‖Φ z‖ ≤ CPhi / a) (g : 𝓗) :
    formNormSq ha (Φ z g) ≤ 2 * (CPhi / a + (3 * a + a / 4 + 1) * (CPhi / a) ^ 2) * ‖g‖ ^ 2 := by
  let u : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
  have hres : z • (u : 𝓗) -
      commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = g := HΦ.right z hzΦ g
  have hre := re_inner_neg_le_of_resolvent hres
  have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u hre
  have hEint : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) :=
    integral_nonneg fun x => by
      show 0 ≤ (Pr.μ - (Pr.μ - Pr.E x)) * ‖ouRep ha (u : 𝓗) x‖ ^ 2
      have := Pr.hE0 x
      have : 0 ≤ Pr.μ - (Pr.μ - Pr.E x) := by linarith
      positivity
  have hD0 : 0 ≤ formNormSq ha (u : 𝓗) := by
    unfold formNormSq; exact tsum_nonneg fun n => by have := ha.le; positivity
  have hu_le : ‖(u : 𝓗)‖ ≤ CPhi / a * ‖g‖ :=
    ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g))
  have h1ν : (1 - ν) * a / 2 ≤ a / 4 := by nlinarith
  have hc : |z.re| + ((1 - ν) * a / 2 + Pr.μ) ≤ 3 * a + a / 4 + 1 := by linarith
  have hstep1 : ν * formNormSq ha (u : 𝓗) ≤
      ‖(u : 𝓗)‖ * ‖g‖ + (3 * a + a / 4 + 1) * ‖(u : 𝓗)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖(u : 𝓗)‖)
    linarith
  have hstep2 : ‖(u : 𝓗)‖ * ‖g‖ + (3 * a + a / 4 + 1) * ‖(u : 𝓗)‖ ^ 2 ≤
      (CPhi / a + (3 * a + a / 4 + 1) * (CPhi / a) ^ 2) * ‖g‖ ^ 2 := by
    have h1 : ‖(u : 𝓗)‖ * ‖g‖ ≤ CPhi / a * ‖g‖ ^ 2 := by
      calc ‖(u : 𝓗)‖ * ‖g‖ ≤ (CPhi / a * ‖g‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_right hu_le (norm_nonneg g)
        _ = CPhi / a * ‖g‖ ^ 2 := by ring
    have h2 : ‖(u : 𝓗)‖ ^ 2 ≤ (CPhi / a) ^ 2 * ‖g‖ ^ 2 := by
      calc ‖(u : 𝓗)‖ ^ 2 ≤ (CPhi / a * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
        _ = (CPhi / a) ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * a + a / 4 + 1)
    linarith
  have hhalf : (1 / 2 : ℝ) * formNormSq ha (u : 𝓗) ≤ ν * formNormSq ha (u : 𝓗) :=
    mul_le_mul_of_nonneg_right hν1 hD0
  linarith

/-- Weighted `√E` energy bounds when `|z.re| ≤ 3 * a` from `‖Φ z‖ ≤ CPhi / a`. -/
theorem frame_fuel_energy_at (Pr : CoupledProfile) {ν CPhi : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ1 : Pr.μ ≤ 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)
      (nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm))
    (hzre : |z.re| ≤ 3 * a) (hCPhi0 : 0 ≤ CPhi) (hΦn : ‖Φ z‖ ≤ CPhi / a) :
    let K1 : ℝ := CPhi + 5 * CPhi ^ 2
    let K2 : ℝ := 5 * K1
    let CE : ℝ := Real.sqrt K1 + (1 + K2)
    ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)‖ ≤ CE / Real.sqrt a ∧
    ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CE / Real.sqrt a ∧
    ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))‖ ≤ CE := by
  intro K1 K2 CE
  have ha : 0 < a := by linarith
  have hSE : ∀ v : 𝓗, v ∈ formDomain ha →
      ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha v x‖ ^ 2 ∂(ouMeasure a) =
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) v‖ ^ 2 := fun v hv => by
    rw [show (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) v = mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound v from rfl,
      norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hv]
    congr 1; funext x
    show (Pr.μ - (Pr.μ - Pr.E x)) * _ = Real.sqrt (Pr.E x) ^ 2 * _
    rw [Real.sq_sqrt (Pr.hE0 x)]; ring
  have hSEadj : ContinuousLinearMap.adjoint (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) = (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) :=
    adjoint_mulOp' Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound
  have hD0 : ∀ v : 𝓗, 0 ≤ formNormSq ha v := fun v => by
    unfold formNormSq; exact tsum_nonneg fun n => by have := ha.le; positivity
  have hcz : |z.re| + ((1 - ν) * a / 2 + Pr.μ) ≤ 5 * a := by
    have : (1 - ν) * a / 2 ≤ a / 4 := by nlinarith
    linarith
  have hSEΦ : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)‖ ≤ Real.sqrt K1 / Real.sqrt a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    let u : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩
    have hre := re_inner_neg_le_of_resolvent (HΦ.right z hzΦ g)
    have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u hre
    rw [hSE (u : 𝓗) (mem_formDomain_of_ouDomain ha u)] at hen
    have hu : ‖(u : 𝓗)‖ ≤ CPhi / a * ‖g‖ :=
      ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg g))
    have hsq : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤ K1 / a * ‖g‖ ^ 2 := by
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤ ‖(u : 𝓗)‖ * ‖g‖ + (5 * a) * ‖(u : 𝓗)‖ ^ 2 := by
        have hD : 0 ≤ ν * formNormSq ha (u : 𝓗) := mul_nonneg (by linarith) (hD0 _)
        have := mul_le_mul_of_nonneg_right hcz (sq_nonneg ‖(u : 𝓗)‖)
        linarith
      have h2 : ‖(u : 𝓗)‖ * ‖g‖ ≤ CPhi / a * ‖g‖ ^ 2 := by
        calc ‖(u : 𝓗)‖ * ‖g‖ ≤ (CPhi / a * ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg g)
          _ = CPhi / a * ‖g‖ ^ 2 := by ring
      have h3 : (5 * a) * ‖(u : 𝓗)‖ ^ 2 ≤ (5 * CPhi ^ 2) / a * ‖g‖ ^ 2 := by
        have hu2 : ‖(u : 𝓗)‖ ^ 2 ≤ (CPhi / a * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
        calc (5 * a) * ‖(u : 𝓗)‖ ^ 2 ≤ (5 * a) * (CPhi / a * ‖g‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hu2 (by positivity)
          _ = (5 * CPhi ^ 2) / a * ‖g‖ ^ 2 := by field_simp
      dsimp only [K1]; linarith [show (CPhi + 5 * CPhi ^ 2) / a * ‖g‖ ^ 2 =
        CPhi / a * ‖g‖ ^ 2 + 5 * CPhi ^ 2 / a * ‖g‖ ^ 2 by ring]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g),
      Real.sqrt_div' _ ha.le] at hrt
    exact hrt
  have hΦSE : ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ Real.sqrt K1 / Real.sqrt a := by
    have hadj : ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ =
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.adjoint (Φ z))‖ := by
      rw [← ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint_comp, hSEadj]
    rw [hadj]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    let w : 𝓗 := ContinuousLinearMap.adjoint (Φ z) g
    have hrel : ∀ u : ouDomain ha, inner ℂ (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0
        Pr.Vm.bound u) w = inner ℂ (u : 𝓗) (conj z • w - g) := by
      intro u
      have hl := HΦ.left z hzΦ u
      have h1 : inner ℂ (u : 𝓗) g =
          inner ℂ (z • (u : 𝓗) - commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u) w := by
        dsimp only [w]; rw [ContinuousLinearMap.adjoint_inner_right]
        exact congrArg (fun v => inner ℂ v g) hl.symm
      rw [inner_sub_left, inner_smul_left] at h1
      rw [inner_sub_right, inner_smul_right]
      linear_combination h1
    have hw_mem : w ∈ ouDomain ha :=
      adjoint_mem_ouDomain (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := Pr.Vm.f)
        (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) w (conj z • w - g) hrel
    let wu : ouDomain ha := ⟨w, hw_mem⟩
    have hform := adjoint_form (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := Pr.Vm.f)
      (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) w (conj z • w - g) hrel hw_mem
    have hre := re_inner_neg_le_of_adjoint hform
    have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ wu hre
    rw [hSE w (mem_formDomain_of_ouDomain ha wu)] at hen
    have hΦadj_n : ‖ContinuousLinearMap.adjoint (Φ z)‖ ≤ CPhi / a := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hΦn
    have hw_le : ‖w‖ ≤ CPhi / a * ‖g‖ :=
      ((ContinuousLinearMap.adjoint (Φ z)).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right hΦadj_n (norm_nonneg g))
    have hsq : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) w‖ ^ 2 ≤ K1 / a * ‖g‖ ^ 2 := by
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) w‖ ^ 2 ≤ ‖w‖ * ‖g‖ + (5 * a) * ‖w‖ ^ 2 := by
        have hD : 0 ≤ ν * formNormSq ha w := mul_nonneg (by linarith) (hD0 _)
        have := mul_le_mul_of_nonneg_right hcz (sq_nonneg ‖w‖)
        linarith
      have h2 : ‖w‖ * ‖g‖ ≤ CPhi / a * ‖g‖ ^ 2 := by
        calc ‖w‖ * ‖g‖ ≤ (CPhi / a * ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg g)
          _ = CPhi / a * ‖g‖ ^ 2 := by ring
      have h3 : (5 * a) * ‖w‖ ^ 2 ≤ (5 * CPhi ^ 2) / a * ‖g‖ ^ 2 := by
        have hw2 : ‖w‖ ^ 2 ≤ (CPhi / a * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
        calc (5 * a) * ‖w‖ ^ 2 ≤ (5 * a) * (CPhi / a * ‖g‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hw2 (by positivity)
          _ = (5 * CPhi ^ 2) / a * ‖g‖ ^ 2 := by field_simp
      dsimp only [K1]; linarith [show (CPhi + 5 * CPhi ^ 2) / a * ‖g‖ ^ 2 =
        CPhi / a * ‖g‖ ^ 2 + 5 * CPhi ^ 2 / a * ‖g‖ ^ 2 by ring]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g),
      Real.sqrt_div' _ ha.le] at hrt
    exact hrt
  have hSEΦSE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))‖ ≤ 1 + K2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    let u : ouDomain ha := ⟨Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h), HΦ.mem z hzΦ _⟩
    have hre' : (inner ℂ (u : 𝓗) (-(commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u))).re ≤
        (inner ℂ (u : 𝓗) ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)).re + |z.re| * ‖(u : 𝓗)‖ ^ 2 :=
      re_inner_neg_le_of_resolvent' (HΦ.right z hzΦ ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h))
    have hinner : (inner ℂ (u : 𝓗) ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)).re ≤
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ * ‖h‖ := by
      have h1 : inner ℂ (u : 𝓗) ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h) =
          inner ℂ ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)) h := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hSEadj]
      rw [h1]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hen := fuel_energy_le ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u
      (by linarith : (inner ℂ (u : 𝓗) (-(commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u))).re ≤
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ * ‖h‖ + |z.re| * ‖(u : 𝓗)‖ ^ 2)
    rw [hSE (u : 𝓗) (mem_formDomain_of_ouDomain ha u)] at hen
    have hu : ‖(u : 𝓗)‖ ≤ Real.sqrt K1 / Real.sqrt a * ‖h‖ :=
      (((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right hΦSE (norm_nonneg h))
    have hu2 : (5 * a) * ‖(u : 𝓗)‖ ^ 2 ≤ K2 * ‖h‖ ^ 2 := by
      have h1 : ‖(u : 𝓗)‖ ^ 2 ≤ (Real.sqrt K1 / Real.sqrt a * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu 2
      have h2 : (Real.sqrt K1 / Real.sqrt a * ‖h‖) ^ 2 = K1 / a * ‖h‖ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha.le]
      calc (5 * a) * ‖(u : 𝓗)‖ ^ 2 ≤ (5 * a) * (K1 / a * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans (le_of_eq h2)) (by positivity)
        _ = K2 * ‖h‖ ^ 2 := by dsimp only [K2]; field_simp
    have hsq : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ ^ 2 ≤
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗)‖ * ‖h‖ + K2 * ‖h‖ ^ 2 := by
      have hD : 0 ≤ ν * formNormSq ha (u : 𝓗) := mul_nonneg (by linarith) (hD0 _)
      have := mul_le_mul_of_nonneg_right hcz (sq_nonneg ‖(u : 𝓗)‖)
      linarith
    exact le_of_sq_le_mul_add (norm_nonneg _) (norm_nonneg h) (by positivity) hsq
  have h1 : Real.sqrt K1 ≤ CE := by dsimp only [CE]; linarith [show (0 : ℝ) ≤ 1 + K2 by positivity]
  have h2 : 1 + K2 ≤ CE := by dsimp only [CE]; linarith [Real.sqrt_nonneg K1]
  exact ⟨hSEΦ.trans (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg a)),
    hΦSE.trans (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg a)),
    hSEΦSE.trans h2⟩

set_option maxHeartbeats 3000000 in
/-- **Point-level local frame row bound on `frameKb`**: exact analogue of
`BurnRows5c.burncompact_frame_local_at` for `-(a/8) ≤ z.re`, `δa ≤ ‖z‖ ≤ 3a` (`B₀ = 3/2`, `N_k = 2`). -/
theorem burnframe_frame_local_at (Pr : CoupledProfile) (S : Mult)
    {δ ν μ CK DK Cker CPhi CEY CEPhi Cloc Ps xc X₁ xh Bx εE εS M₀ x : ℝ} {z : ℂ}
    (haB : aRecY (3 / 2) ≤ a) (hδ : 0 < δ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ : Pr.μ = μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hPEc : Continuous Pr.E)
    (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzδ : δ * a ≤ ‖z‖)
    (hzn : ‖z‖ ≤ 3 * a)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0)
    (hCker : 0 < Cker)
    (hK1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ Cker * a ^ (2 + 4))
    (hK2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ Cker)
    (hK3 : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)))
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin (by linarith [aRecY_ge_800 (3 / 2)] : 0 < a) hν1 hν2 Pr.Vm)
      (nonEig (commonLin (by linarith [aRecY_ge_800 (3 / 2)] : 0 < a) hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin (by linarith [aRecY_ge_800 (3 / 2)] : 0 < a) hν1 hν2 Pr.Vm))
    (hPs : 0 < Ps)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hxc_lo : 1 / 2 ≤ xc) (hxc_lt : xc < X₁) (hX₁_le : X₁ ≤ xh) (hxh : xh ∈ Icc (1 / 2 : ℝ) (5 / 4))
    (hxc1 : xc ≤ 1)
    (hBx : Real.exp (a * x ^ 2 / 2) ≤ Bx)
    (hE_lo : ∀ y : ℝ, xh ≤ y → Ps ^ 2 / (200 * (1 + y) ^ 2) ≤ Pr.E y)
    (hεE0 : 0 ≤ εE) (hεE1 : εE ≤ 1) (hcoldE : ∀ y ∈ Icc 0 X₁, Pr.E y ≤ εE)
    (hcoldS : ∀ y ∈ Icc 0 X₁, S.f y ^ 2 ≤ εS)
    (hCPhi0 : 0 ≤ CPhi) (hΦn : ‖Φ z‖ ≤ CPhi / a)
    (hCEPhi0 : 0 ≤ CEPhi) (hEΦ : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)‖ ≤ CEPhi)
    (hEY : ∀ h : 𝓗, ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h))‖ ≤ CEY * ‖h‖)
    (hCloc0 : 0 ≤ Cloc)
    (hloc : ∀ h : 𝓗, (∀ y ∈ Icc xc xh,
        ‖ouRep (by linarith [aRecY_ge_800 (3 / 2)] : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) y‖ ≤ Cloc * ‖h‖) ∧
      ‖ouRep (by linarith [aRecY_ge_800 (3 / 2)] : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ Cloc * ‖h‖)
    (hM₀0 : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - μ - a) xc ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - μ - a) xc / serSol ν a 0 (z - μ - a) xc‖ ≤ M₀)
    (hCK0 : 0 < CK) (_hDK0 : 0 ≤ DK)
    (hHnz : freeH ν a (z - μ - a) xc ≠ 0)
    (hHrat : ∀ y ∈ Icc 0 xc, ‖freeH ν a (z - μ - a) y‖ ≤
      CK * a ^ DK * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) * ‖freeH ν a (z - μ - a) xc‖)
    (hε_rob : 2 * εE * Real.exp (2 * (1 + 2 * (a + (3 * a + 1) + 1))) *
      (1 + (M₀ + 2 * a)) * Real.exp a ≤ 1 / 2)
    (hε_diff : (2 * (2 * εE * Real.exp (2 * (1 + 2 * (a + (3 * a + 1) + 1))) *
        (1 + (M₀ + 2 * a)) * Real.exp a) * (1 + (M₀ + 2 * a)) +
        2 * εE * (CK * a ^ DK)) * Real.exp (1 + 2 * (a + (3 * a + 1) + 1)) ≤ 1)
    (hεS_exp : Real.sqrt εS * Real.exp (2 * a) ≤ 1)
    (h : 𝓗) :
    ‖ouRep (by linarith [aRecY_ge_800 (3 / 2)] : 0 < a)
        (frameB (by linarith [aRecY_ge_800 (3 / 2)] : 0 < a) hz hz0 ν μ (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤
      (2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a) +
          4 * Real.sqrt (2 * (CPhi / a + (3 * a + a / 4 + 1) * (CPhi / a) ^ 2))) +
        (1 + Cker * a ^ (2 + 4) * (CK * a ^ DK + 1) + 12 * Cker * a) *
          (Cloc + 2 * Real.sqrt 2 * (CPhi / a +
            Real.sqrt (2 * (CPhi / a + (3 * a + a / 4 + 1) * (CPhi / a) ^ 2)))) +
        Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * Bx) / Ps *
          (CEY + CEPhi * Real.sqrt εS)) * ‖h‖ := by
  have ha8 : 800 ≤ a := (aRecY_ge_800 (3 / 2)).trans haB
  have ha : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith
  have hμa : μ ≤ a := by linarith
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxc0 : 0 ≤ xc := by linarith
  have hxh0 : 0 ≤ xh := by linarith [hxh.1]
  have hBx0 : 0 ≤ Bx := (Real.exp_pos _).le.trans hBx
  have hzre3 : |z.re| ≤ 3 * a := (Complex.abs_re_le_norm z).trans hzn
  let S₁ := multRetained S X₁
  let S₂ := multDiscarded S X₁ εS hcoldS
  let Y : 𝓗 := Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)
  let Y₁ : 𝓗 := Φ z ((S₁.op : 𝓗 →L[ℂ] 𝓗) h)
  let Y₂ : 𝓗 := Φ z ((S₂.op : 𝓗 →L[ℂ] 𝓗) h)
  have hY_add : Y = Y₁ + Y₂ := by
    dsimp only [Y, Y₁, Y₂]; rw [← map_add]; congr 1; exact mult_split_op S hcoldS h
  have hY_mem : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y, HΦ.mem z hzΦ _⟩
  have hY₁_mem : Y₁ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₁, HΦ.mem z hzΦ _⟩
  have hY₂_mem : Y₂ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₂, HΦ.mem z hzΦ _⟩
  have hBY_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hY_mem).1
  have hBY₁_mem := (ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hY₁_mem).1
  obtain ⟨hBY₂_mem, hBY₂_form⟩ := ThermoBlowup.frameB_form_bound ha hz hz0 hν1 hν2 hμ0 hμa hY₂_mem
  have hBY_add : frameB ha hz hz0 ν μ Y = frameB ha hz hz0 ν μ Y₁ + frameB ha hz hz0 ν μ Y₂ := by
    rw [hY_add, map_add]
  have hS₂h : ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ≤ Real.sqrt εS * ‖h‖ :=
    ((S₂.op : 𝓗 →L[ℂ] 𝓗).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right S₂.norm_op_le (norm_nonneg h))
  have hY₂_norm : ‖Y₂‖ ≤ CPhi / a * (Real.sqrt εS * ‖h‖) := by
    calc ‖Y₂‖ ≤ ‖Φ z‖ * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ := (Φ z).le_opNorm _
      _ ≤ (CPhi / a) * (Real.sqrt εS * ‖h‖) :=
          mul_le_mul hΦn hS₂h (norm_nonneg _) (by positivity)
  let CD : ℝ := Real.sqrt (2 * (CPhi / a + (3 * a + a / 4 + 1) * (CPhi / a) ^ 2))
  have hCD0 : 0 ≤ CD := Real.sqrt_nonneg _
  have hY₂_form : Real.sqrt (formNormSq ha Y₂) ≤ CD * (Real.sqrt εS * ‖h‖) := by
    have hf := fuel_formNormSq_le_of_resolvent_frame Pr ha hν1 hν2
      (by rw [hμ]; exact hμ1) HΦ hzΦ hzre3 hΦn ((S₂.op : 𝓗 →L[ℂ] 𝓗) h)
    calc Real.sqrt (formNormSq ha Y₂)
        ≤ Real.sqrt (2 * (CPhi / a + (3 * a + a / 4 + 1) * (CPhi / a) ^ 2) *
            ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ^ 2) := Real.sqrt_le_sqrt hf
      _ = CD * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ CD * (Real.sqrt εS * ‖h‖) := mul_le_mul_of_nonneg_left hS₂h hCD0
  have hexp_le_2a : ∀ y ∈ Icc (0 : ℝ) (5 / 4), Real.exp (a * (y + 1) ^ 2 / 4) ≤ Real.exp (2 * a) := by
    intro y hy; apply Real.exp_le_exp.mpr
    have : (y + 1) ^ 2 ≤ 8 := by nlinarith [hy.1, hy.2]
    nlinarith
  let CdiscY : ℝ := 2 * Real.sqrt 2 * (CPhi / a + CD)
  have hCdiscY0 : 0 ≤ CdiscY := by positivity
  have hY₂_pt : ∀ y ∈ Icc (0 : ℝ) (5 / 4), ‖ouRep ha Y₂ y‖ ≤ CdiscY * ‖h‖ := fun y hy => by
    have h1 := norm_ouRep_le ha hY₂_mem hy.1
    have h2 := hexp_le_2a y hy
    calc ‖ouRep ha Y₂ y‖
        ≤ 2 * Real.sqrt 2 * (‖Y₂‖ + Real.sqrt (formNormSq ha Y₂)) * Real.exp (a * (y + 1) ^ 2 / 4) := h1
      _ ≤ 2 * Real.sqrt 2 * (CPhi / a * (Real.sqrt εS * ‖h‖) + CD * (Real.sqrt εS * ‖h‖)) *
            Real.exp (2 * a) := by gcongr
      _ = CdiscY * (Real.sqrt εS * Real.exp (2 * a)) * ‖h‖ := by dsimp only [CdiscY]; ring
      _ ≤ CdiscY * 1 * ‖h‖ := by gcongr
      _ = CdiscY * ‖h‖ := by ring
  let CdiscB : ℝ := 2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a) + 4 * CD)
  have hBY₂_pt : ‖ouRep ha (frameB ha hz hz0 ν μ Y₂) x‖ ≤ CdiscB * ‖h‖ := by
    have h1 := norm_ouRep_le ha hBY₂_mem hx0
    have h2 := hexp_le_2a x ⟨hx0, hx.2⟩
    have hnB_op := ThermoBlowup.norm_frameB_le ha hδ hz hzδ hz0 hν1 hν2 hμ0 hμa
    have hnB : ‖frameB ha hz hz0 ν μ Y₂‖ ≤ (9 + 6 / δ) * (CPhi / a * (Real.sqrt εS * ‖h‖)) :=
      ((frameB ha hz hz0 ν μ).le_opNorm Y₂).trans
        (mul_le_mul hnB_op hY₂_norm (norm_nonneg _) (by positivity))
    have hfB : Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ Y₂)) ≤ 4 * (CD * (Real.sqrt εS * ‖h‖)) := by
      calc Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ Y₂))
          ≤ Real.sqrt (16 * formNormSq ha Y₂) := Real.sqrt_le_sqrt hBY₂_form
        _ = 4 * Real.sqrt (formNormSq ha Y₂) := by
            rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ 4 * (CD * (Real.sqrt εS * ‖h‖)) := mul_le_mul_of_nonneg_left hY₂_form (by norm_num)
    calc ‖ouRep ha (frameB ha hz hz0 ν μ Y₂) x‖
        ≤ 2 * Real.sqrt 2 * (‖frameB ha hz hz0 ν μ Y₂‖ +
            Real.sqrt (formNormSq ha (frameB ha hz hz0 ν μ Y₂))) *
            Real.exp (a * (x + 1) ^ 2 / 4) := h1
      _ ≤ 2 * Real.sqrt 2 * ((9 + 6 / δ) * (CPhi / a * (Real.sqrt εS * ‖h‖)) +
            4 * (CD * (Real.sqrt εS * ‖h‖))) * Real.exp (2 * a) := by gcongr
      _ = CdiscB * (Real.sqrt εS * Real.exp (2 * a)) * ‖h‖ := by dsimp only [CdiscB]; ring
      _ ≤ CdiscB * 1 * ‖h‖ := by gcongr
      _ = CdiscB * ‖h‖ := by ring
  have hY₁_eq_sub : ∀ y : ℝ, 0 ≤ y → ouRep ha Y₁ y = ouRep ha Y y - ouRep ha Y₂ y := fun y hy => by
    have := ouRep_add_of_mem ha hY₁_mem hY₂_mem (by rw [← hY_add]; exact hY_mem) hy
    rw [← hY_add] at this; linear_combination -this
  have hY₁_strip : ∀ y ∈ Icc xc xh, ‖ouRep ha Y₁ y‖ ≤ (Cloc + CdiscY) * ‖h‖ := fun y hy => by
    have hy0 : 0 ≤ y := hxc0.trans hy.1
    rw [hY₁_eq_sub y hy0]
    calc ‖ouRep ha Y y - ouRep ha Y₂ y‖
        ≤ ‖ouRep ha Y y‖ + ‖ouRep ha Y₂ y‖ := norm_sub_le _ _
      _ ≤ Cloc * ‖h‖ + CdiscY * ‖h‖ :=
          add_le_add ((hloc h).1 y hy) (hY₂_pt y ⟨hy0, hy.2.trans hxh.2⟩)
      _ = (Cloc + CdiscY) * ‖h‖ := by ring
  have hY₁_at_x : ‖ouRep ha Y₁ x‖ ≤ (Cloc + CdiscY) * ‖h‖ := by
    rw [hY₁_eq_sub x hx0]
    calc ‖ouRep ha Y x - ouRep ha Y₂ x‖
        ≤ ‖ouRep ha Y x‖ + ‖ouRep ha Y₂ x‖ := norm_sub_le _ _
      _ ≤ Cloc * ‖h‖ + CdiscY * ‖h‖ := add_le_add (hloc h).2 (hY₂_pt x ⟨hx0, hx.2⟩)
      _ = (Cloc + CdiscY) * ‖h‖ := by ring
  have hY₁_cold : ∀ y ∈ Icc 0 xc, ‖ouRep ha Y₁ y‖ ≤ (CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖) := by
    let u₁ : ouDomain ha := ⟨Y₁, HΦ.mem z hzΦ _⟩
    have hu₁_eq : z • (u₁ : 𝓗) - commonLin ha hν1 hν2 Pr.Vm u₁ = ((S₁.op : 𝓗 →L[ℂ] 𝓗) h) :=
      HΦ.right z hzΦ _
    have hVm_eq : ∀ y, Pr.Vm.f y = μ - Pr.E y := fun y => by
      show Pr.μ - Pr.E y = μ - Pr.E y; rw [hμ]
    have hVc : Continuous Pr.Vm.f := by
      have : Pr.Vm.f = fun y => μ - Pr.E y := funext hVm_eq
      rw [this]; exact continuous_const.sub hPEc
    let g₁ : ℝ → ℂ := fun y => (S₁.f y : ℂ) * (h : ℝ → ℂ) y
    have hGg₁ : (((S₁.op : 𝓗 →L[ℂ] 𝓗) h : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] g₁ := S₁.op_ae h
    have hg₁0 : ∀ y ∈ Ico 0 X₁, g₁ y = 0 := fun y hy => by
      simp [g₁, S₁, multRetained, hy.1, hy.2]
    have hL : ‖z - (μ : ℂ)‖ ≤ 3 * a + 1 := by
      calc ‖z - (μ : ℂ)‖ ≤ ‖z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
        _ ≤ 3 * a + 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]; linarith
    have hE0_xc : ∀ y ∈ Icc 0 xc, 0 ≤ Pr.E y := fun y _ => Pr.hE0 y
    have hEε_xc : ∀ y ∈ Icc 0 xc, Pr.E y ≤ εE := fun y hy => hcoldE y ⟨hy.1, hy.2.trans hxc_lt.le⟩
    have hlogH : ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖ ≤ M₀ + 2 * a := by
      rw [freeH1_div_freeH hν0 hser]
      have hax : ‖((a * xc / ν : ℝ) : ℂ)‖ ≤ 2 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hν0]
        nlinarith
      exact (norm_add_le _ _).trans (add_le_add hev hax)
    let L := 3 * a + 1
    let K := 1 + 2 * (a + L + εE)
    let K1 := 1 + 2 * (a + L + 1)
    have hKK1 : K ≤ K1 := by dsimp only [K, K1]; linarith
    have hA_le : ν⁻¹ * εE * xc * Real.exp (2 * K) *
        (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
        Real.exp (a * xc ^ 2 / (2 * ν)) ≤
        2 * εE * Real.exp (2 * K1) * (1 + (M₀ + 2 * a)) * Real.exp a := by
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      have hexp1 : Real.exp (2 * K) ≤ Real.exp (2 * K1) := Real.exp_le_exp.mpr (by linarith)
      have hexp2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
        apply Real.exp_le_exp.mpr; rw [div_le_iff₀ (by positivity)]
        have hxc2 : xc ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hνxc : ν⁻¹ * εE * xc ≤ 2 * εE := by
        calc ν⁻¹ * εE * xc ≤ 2 * εE * 1 := by gcongr
          _ = 2 * εE := mul_one _
      gcongr
    have hrob := fuel_cold_robin_loc ha hν1 hν2 hVm_eq hVc hPEc u₁ hu₁_eq hGg₁ hxc0 hxc1 hxc_lt
      hg₁0 hE0_xc hEε_xc hL hHnz (hA_le.trans hε_rob)
    let δD : ℝ := 2 * (2 * εE * Real.exp (2 * K1) * (1 + (M₀ + 2 * a)) * Real.exp a) *
        (1 + (M₀ + 2 * a))
    have hD_le : ‖ouRepD ha u₁ xc - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
        freeH1 ν a (z - μ - a) xc‖ ≤ δD * ‖ouRep ha Y₁ xc‖ := by
      have heq : ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH1 ν a (z - μ - a) xc =
          freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc * ouRep ha Y₁ xc := by ring
      rw [heq]; refine hrob.trans ?_; dsimp only [δD]; gcongr
    have hdom := ouRep_domain ha u₁
    have hy₁_ode : ∀ y ∈ Ioc 0 xc, HasDerivAt (ouRepD ha u₁)
        ((ν : ℂ)⁻¹ * (((a * y : ℝ) : ℂ) * ouRepD ha u₁ y + (z - μ + Pr.E y) * ouRep ha Y₁ y)) y := by
      intro y hy
      have hgc : ContinuousOn g₁ (Ico 0 X₁) :=
        (continuousOn_const (c := (0 : ℂ))).congr fun t ht => hg₁0 t ht
      have h := fuel_sol_classical_loc ha hν1 hν2 hVm_eq hVc u₁ hu₁_eq hgc hGg₁ hy.1
        (lt_of_le_of_lt hy.2 hxc_lt)
      rw [hg₁0 y ⟨hy.1.le, lt_of_le_of_lt hy.2 hxc_lt⟩, sub_zero] at h
      exact h
    have hS_H : ∀ y ∈ Icc 0 xc, ‖freeH ν a (z - μ - a) y‖ ≤ CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖ := by
      intro y hy
      refine (hHrat y hy).trans ?_
      have hexp1 : Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ xc ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have : 0 ≤ a * (xc ^ 2 - y ^ 2) / (2 * ν) := by positivity
        linarith
      calc CK * a ^ DK * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) * ‖freeH ν a (z - μ - a) xc‖
          ≤ CK * a ^ DK * 1 * ‖freeH ν a (z - μ - a) xc‖ := by gcongr
        _ = CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖ := by ring
    have hdiff := cold_difference_bound hν1 hν2 ha.le hxc0 hxc1 hL
      (fun y hy => hdom.2.2.1 y hy.1) hy₁_ode
      ((ouRep_spec ha hY₁_mem).1.mono Icc_subset_Ici_self) (hdom.1.mono Icc_subset_Ici_self)
      hE0_xc hEε_xc
      (fun y _ => freeH_hasDerivAt hν0 a (z - μ - a) y)
      (fun y _ => freeH_cold_form (a := a) hν0 (z - μ) y)
      (continuous_freeH hν0 a (z - μ - a)).continuousOn
      (continuous_freeH1 hν0 a (z - μ - a)).continuousOn hS_H hHnz
    have hHxc_pos : 0 < ‖freeH ν a (z - μ - a) xc‖ := norm_pos_iff.mpr hHnz
    intro y hy
    have hdy := hdiff y hy
    have hscale : ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖ ≤
        CK * a ^ DK * ‖ouRep ha Y₁ xc‖ := by
      rw [norm_mul, norm_div]
      calc ‖ouRep ha Y₁ xc‖ / ‖freeH ν a (z - μ - a) xc‖ * ‖freeH ν a (z - μ - a) y‖
          ≤ ‖ouRep ha Y₁ xc‖ / ‖freeH ν a (z - μ - a) xc‖ *
              (CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖) :=
            mul_le_mul_of_nonneg_left (hS_H y hy) (by positivity)
        _ = CK * a ^ DK * ‖ouRep ha Y₁ xc‖ := by field_simp [norm_ne_zero_iff.mpr hHnz]
    have hK_ge1 : 1 ≤ K := by
      dsimp only [K, L]; have h0 : 0 ≤ 2 * (a + (3 * a + 1) + εE) := by positivity
      linarith only [h0]
    have h2nd : 2 * εE * ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
        (CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖) / K ≤
        2 * εE * (CK * a ^ DK) * ‖ouRep ha Y₁ xc‖ := by
      have hcancel : ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
          (CK * a ^ DK * ‖freeH ν a (z - μ - a) xc‖) = CK * a ^ DK * ‖ouRep ha Y₁ xc‖ := by
        rw [norm_div]; field_simp [hHxc_pos.ne']
      rw [mul_assoc (2 * εE), hcancel, ← mul_assoc (2 * εE)]
      exact div_le_self (by positivity) hK_ge1
    have hrest : ‖ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
        freeH ν a (z - μ - a) y‖ ≤ ‖ouRep ha Y₁ xc‖ := by
      have hexp : Real.exp K ≤ Real.exp K1 := Real.exp_le_exp.mpr hKK1
      refine hdy.trans ?_
      calc _ ≤ (δD * ‖ouRep ha Y₁ xc‖ + 2 * εE * (CK * a ^ DK) * ‖ouRep ha Y₁ xc‖) * Real.exp K1 := by
              gcongr
        _ = ((δD + 2 * εE * (CK * a ^ DK)) * Real.exp K1) * ‖ouRep ha Y₁ xc‖ := by ring
        _ ≤ 1 * ‖ouRep ha Y₁ xc‖ := mul_le_mul_of_nonneg_right hε_diff (norm_nonneg _)
        _ = ‖ouRep ha Y₁ xc‖ := one_mul _
    have hY₁_y : ‖ouRep ha Y₁ y‖ ≤ (CK * a ^ DK + 1) * ‖ouRep ha Y₁ xc‖ := by
      have htri : ‖ouRep ha Y₁ y‖ ≤
          ‖ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖ +
          ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y)
          (ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y)
      linarith
    have hY₁_xc := hY₁_strip xc ⟨le_rfl, hxc_lt.le.trans hX₁_le⟩
    exact hY₁_y.trans (mul_le_mul_of_nonneg_left hY₁_xc (by positivity))
  have hId := frameB_identity_frame (B₀ := 3 / 2) (N_k := 2) (by norm_num) haB hδ hν1 hν2 hμ0 hμ1
    hz hz0 hzδ (by linarith only [hzn]) hW hx hCker.le hK1 hK2 hK3 hY₁_mem
  have haNk : 1 ≤ a ^ (2 : ℕ) := one_le_pow₀ ha1
  have h1' : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ (Cker * a ^ (2 : ℕ)) * a ^ 4 :=
    fun y hy0 hy1 => (hK1 y hy0 hy1).trans (le_of_eq (by rw [pow_add]; ring))
  have h2' : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ Cker * a ^ (2 : ℕ) :=
    fun y hy1 hy2 => (hK2 y hy1 hy2).trans (le_mul_of_one_le_right hCker.le haNk)
  have h3' : ∀ y : ℝ, x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
      (Cker * a ^ (2 : ℕ)) * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := fun y hxy =>
    (hK3 y hxy).trans (by
      have : Cker ≤ Cker * a ^ (2 : ℕ) := le_mul_of_one_le_right hCker.le haNk
      have hy0' : 0 ≤ 1 + y := by linarith
      gcongr)
  have hint_all : IntegrableOn (fun y : ℝ => frameKernel a ν μ z x y * ouRep ha Y₁ y) (Ioi 0) := by
    obtain ⟨k, hk⟩ := frameKernel_inner_rep ha hx h1' h2' h3'
    have hKmeas : AEStronglyMeasurable (fun y : ℝ => frameKernel a ν μ z x y)
        (volume.restrict (Ioi 0)) := by
      have hpg : Continuous (fun y : ℝ => physGamma a z x y) := by
        unfold physGamma; dsimp only
        have hH : Continuous (evenH a (z / (2 * (a : ℂ)))) :=
          continuous_iff_continuousAt.mpr fun t => (evenH_hasDerivAt a _ t).continuousAt
        have hY : Continuous (recY a (z / (2 * (a : ℂ)))) :=
          continuous_iff_continuousAt.mpr fun t => (recY_hasDerivAt a _ t).continuousAt
        exact (((hH.comp (continuous_const.min continuous_id)).mul
          (hY.comp (continuous_const.max continuous_id))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop)))).div_const _ |>.neg
      exact ((continuous_const.mul hpg).measurable.sub
        (measurable_const.mul (measurable_deriv _))).aestronglyMeasurable
    have hY_cont : ContinuousOn (ouRep ha Y₁) (Ioi 0) := (ouRep_spec ha hY₁_mem).1.mono Ioi_subset_Ici_self
    have hmeas : AEStronglyMeasurable (fun y => frameKernel a ν μ z x y * ouRep ha Y₁ y)
        (volume.restrict (Ioi 0)) :=
      hKmeas.mul (hY_cont.aestronglyMeasurable measurableSet_Ioi)
    have hY2_int : IntegrableOn (fun y => ouW a y * ‖ouRep ha Y₁ y‖ ^ 2) (Ioi 0) := by
      have hmem := Lp.memLp Y₁
      have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
      unfold ouMeasure at hint
      rw [integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun y => ENNReal.ofReal_lt_top)] at hint
      have hint_on : IntegrableOn (fun y : ℝ => ‖(Y₁ : ℝ → ℂ) y‖ ^ 2 *
          (ENNReal.ofReal (ouW a y)).toReal) (Ioi 0) := hint
      have hint' : IntegrableOn (fun y : ℝ => ouW a y * ‖(Y₁ : ℝ → ℂ) y‖ ^ 2) (Ioi 0) :=
        hint_on.congr_fun (fun y _ => by simp only [ENNReal.toReal_ofReal (ouW_pos a y).le, mul_comm])
          measurableSet_Ioi
      have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp (ouRep_spec ha hY₁_mem).2.1
      refine hint'.congr ?_
      filter_upwards [hwd] with y hy; rw [hy (ENNReal.ofReal_pos.mpr (ouW_pos a y)).ne']
    have hK2_int : IntegrableOn (fun y => ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y) (Ioi 0) := by
      have hK2m : AEStronglyMeasurable (fun y => ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y)
          (volume.restrict (Ioi 0)) := by
        have h1 : (fun y => ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y) =
            fun y => ‖frameKernel a ν μ z x y‖ ^ 2 * (ouW a y)⁻¹ := funext fun y => div_eq_mul_inv _ _
        rw [h1]
        exact (hKmeas.norm.pow 2).mul
          ((continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne').aestronglyMeasurable
      have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0).symm
      rw [hunion]; refine IntegrableOn.union ?_ ?_
      · let B : ℝ := (max (Cker * a ^ (2 + 4)) Cker) ^ 2 * Real.exp (a * x ^ 2 / 2)
        refine (continuousOn_const (c := B)).integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.mono'
          (hK2m.mono_set Ioc_subset_Ioi_self) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ouW_pos a y).le)]
        have hKb : ‖frameKernel a ν μ z x y‖ ≤ max (Cker * a ^ (2 + 4)) Cker := by
          rcases le_or_gt y (1 / 2) with h1y | h1y
          · exact (hK1 y hy.1.le h1y).trans (le_max_left _ _)
          · exact (hK2 y h1y.le hy.2).trans (le_max_right _ _)
        have hinv : (ouW a y)⁻¹ ≤ Real.exp (a * x ^ 2 / 2) := by
          unfold ouW; rw [← Real.exp_neg, neg_neg]
          apply Real.exp_le_exp.mpr
          have : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
          nlinarith
        rw [div_eq_mul_inv]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hKb 2) hinv
          (inv_nonneg.mpr (ouW_pos a y).le) (sq_nonneg _)
      · refine (((integrableOn_poly_mul_gaussWeight ha 6).mono_set (Ioi_subset_Ioi hx0)).const_mul
            ((Cker * a) ^ 2 * Real.exp (a * x ^ 2))).mono'
          (hK2m.mono_set (Ioi_subset_Ioi hx0)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ouW_pos a y).le)]
        have hK3y := hK3 y (le_of_lt hy)
        have hsq : ‖frameKernel a ν μ z x y‖ ^ 2 ≤
            (Cker * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
          calc ‖frameKernel a ν μ z x y‖ ^ 2
              ≤ (Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hK3y 2
            _ = (Cker * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
                rw [mul_pow, mul_pow, mul_pow, show Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ^ 2 =
                  Real.exp (-(a * (y ^ 2 - x ^ 2))) by rw [sq, ← Real.exp_add]; congr 1; ring]
                ring
        have hexp : Real.exp (-(a * (y ^ 2 - x ^ 2))) / ouW a y =
            Real.exp (a * x ^ 2) * gaussWeight a y := by
          unfold ouW gaussWeight
          rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y
            ≤ (Cker * a) ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) / ouW a y :=
              div_le_div_of_nonneg_right hsq (ouW_pos a y).le
          _ = (Cker * a) ^ 2 * Real.exp (a * x ^ 2) * ((1 + y) ^ 6 * gaussWeight a y) := by
              rw [mul_div_assoc, hexp]; ring
    refine (hK2_int.add hY2_int).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    have hw := ouW_pos a y
    simp only [Pi.add_apply, norm_mul]
    have hsq := sq_nonneg (‖frameKernel a ν μ z x y‖ / Real.sqrt (ouW a y) -
      Real.sqrt (ouW a y) * ‖ouRep ha Y₁ y‖)
    have hsub_sq : (‖frameKernel a ν μ z x y‖ / Real.sqrt (ouW a y)) ^ 2 =
        ‖frameKernel a ν μ z x y‖ ^ 2 / ouW a y := by
      rw [div_pow, Real.sq_sqrt hw.le]
    have hmul_sq : (Real.sqrt (ouW a y) * ‖ouRep ha Y₁ y‖) ^ 2 = ouW a y * ‖ouRep ha Y₁ y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hw.le]
    have hcross : (‖frameKernel a ν μ z x y‖ / Real.sqrt (ouW a y)) *
        (Real.sqrt (ouW a y) * ‖ouRep ha Y₁ y‖) = ‖frameKernel a ν μ z x y‖ * ‖ouRep ha Y₁ y‖ := by
      field_simp [(Real.sqrt_pos.mpr hw).ne']
    nlinarith
  have hI_split : ∫ y in Ioi (0 : ℝ), frameKernel a ν μ z x y * ouRep ha Y₁ y =
      ((∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y) +
       (∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y)) +
      (∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y) := by
    have hu1 : Ioi (0 : ℝ) = Ioc 0 xh ∪ Ioi xh := (Ioc_union_Ioi_eq_Ioi hxh0).symm
    have hu2 : Ioc (0 : ℝ) xh = Ioc 0 xc ∪ Ioc xc xh :=
      (Ioc_union_Ioc_eq_Ioc hxc0 (hxc_lt.le.trans hX₁_le)).symm
    have hi_le := hint_all.mono_set (Ioc_subset_Ioi_self : Ioc 0 xh ⊆ Ioi 0)
    have hi_gt := hint_all.mono_set (Ioi_subset_Ioi hxh0)
    have hi_c := hi_le.mono_set (Ioc_subset_Ioc_right (hxc_lt.le.trans hX₁_le))
    have hi_m := hi_le.mono_set (Ioc_subset_Ioc_left hxc0)
    rw [hu1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_le hi_gt,
      hu2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi_c hi_m]
  have hI_cold : ‖∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
      Cker * a ^ (2 + 4) * (CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖) := by
    have hpt : ∀ y ∈ Ioc 0 xc, ‖frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
        Cker * a ^ (2 + 4) * ((CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖)) := fun y hy => by
      rw [norm_mul]
      have hK : ‖frameKernel a ν μ z x y‖ ≤ Cker * a ^ (2 + 4) := by
        rcases le_or_gt y (1 / 2) with hy1 | hy1
        · exact hK1 y hy.1.le hy1
        · rcases le_or_gt y x with hyx | hxy
          · exact (hK2 y hy1.le hyx).trans (le_mul_of_one_le_right hCker.le (one_le_pow₀ ha1))
          · refine (hK3 y hxy.le).trans ?_
            have h1y : (1 + y) ^ 3 ≤ 8 := by
              have hle : 1 + y ≤ 2 := by linarith [hy.2]
              have h3 : (1 + y) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hy.1]) hle 3
              linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
            have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith [hx.1, hxy]
              have : 0 ≤ a * (y ^ 2 - x ^ 2) / 2 := by positivity
              linarith
            have ha3 : 8 * a ≤ a ^ (2 + 4) := by
              have h8 : (8 : ℝ) ≤ a ^ (2 + 3) :=
                (by linarith : (8 : ℝ) ≤ a).trans (by
                  calc a = a ^ 1 := (pow_one a).symm
                    _ ≤ a ^ (2 + 3) := pow_le_pow_right₀ ha1 (by omega))
              calc 8 * a ≤ a ^ (2 + 3) * a := mul_le_mul_of_nonneg_right h8 ha.le
                _ = a ^ (2 + 4) := by rw [← pow_succ]
            calc Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))
                ≤ Cker * a * 8 * 1 := by gcongr
              _ = Cker * (8 * a) := by ring
              _ ≤ Cker * a ^ (2 + 4) := mul_le_mul_of_nonneg_left ha3 hCker.le
      exact mul_le_mul hK (hY₁_cold y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (by positivity)
    have hi_c := (hint_all.mono_set Ioc_subset_Ioi_self).mono_set
      (Ioc_subset_Ioc_right (hxc_lt.le.trans hX₁_le))
    have hconst : IntegrableOn
        (fun _ : ℝ => Cker * a ^ (2 + 4) * ((CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖))) (Ioc 0 xc) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hi_c.norm hconst measurableSet_Ioc hpt)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxc0, sub_zero] at h1
    calc _ ≤ xc * (Cker * a ^ (2 + 4) * ((CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖))) := h1
      _ ≤ 1 * (Cker * a ^ (2 + 4) * ((CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖))) :=
          mul_le_mul_of_nonneg_right hxc1 (by positivity)
      _ = Cker * a ^ (2 + 4) * (CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖) := by ring
  have hI_mid : ‖∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
      12 * Cker * a * ((Cloc + CdiscY) * ‖h‖) := by
    have hpt : ∀ y ∈ Ioc xc xh, ‖frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
        12 * Cker * a * ((Cloc + CdiscY) * ‖h‖) := fun y hy => by
      rw [norm_mul]
      have hK : ‖frameKernel a ν μ z x y‖ ≤ 12 * Cker * a := by
        rcases le_or_gt y x with hyx | hxy
        · exact (hK2 y (hxc_lo.trans hy.1.le) hyx).trans (by nlinarith)
        · refine (hK3 y hxy.le).trans ?_
          have h1y : (1 + y) ^ 3 ≤ 12 := by
            have hle : 1 + y ≤ 9 / 4 := by linarith [hy.2, hxh.2]
            have h3 : (1 + y) ^ 3 ≤ (9 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hy.1]) hle 3
            linarith [show (9 / 4 : ℝ) ^ 3 = 729 / 64 by norm_num]
          have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith [hx.1, hxy]
            have : 0 ≤ a * (y ^ 2 - x ^ 2) / 2 := by positivity
            linarith
          calc Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))
              ≤ Cker * a * 12 * 1 := by gcongr
            _ = 12 * Cker * a := by ring
      exact mul_le_mul hK (hY₁_strip y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (by positivity)
    have hi_m := (hint_all.mono_set (Ioc_subset_Ioi_self : Ioc 0 xh ⊆ Ioi 0)).mono_set (Ioc_subset_Ioc_left hxc0)
    have hconst : IntegrableOn
        (fun _ : ℝ => 12 * Cker * a * ((Cloc + CdiscY) * ‖h‖)) (Ioc xc xh) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hi_m.norm hconst measurableSet_Ioc hpt)
    rw [setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (hxc_lt.le.trans hX₁_le)] at h1
    have hlen : xh - xc ≤ 1 := by linarith [hxh.2, hxc_lo]
    calc _ ≤ (xh - xc) * (12 * Cker * a * ((Cloc + CdiscY) * ‖h‖)) := h1
      _ ≤ 1 * (12 * Cker * a * ((Cloc + CdiscY) * ‖h‖)) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 12 * Cker * a * ((Cloc + CdiscY) * ‖h‖) := one_mul _
  have hI_hot : ‖∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ ≤
      Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * Bx) / Ps *
        ((CEY + CEPhi * Real.sqrt εS) * ‖h‖) := by
    obtain ⟨hrow_int, hrow_le⟩ := burnlow_hotrow ha1 hCker hx hxh hBx hK2 hK3
    have hb := BurnRows.hot_integral_bound Pr ha hPs hxh0 hrow_int hrow_le hE_lo hY₁_mem
    have hSEY₁ : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₁‖ ≤ (CEY + CEPhi * Real.sqrt εS) * ‖h‖ := by
      have hsub : Y₁ = Y - Y₂ := by rw [hY_add]; abel
      rw [hsub, map_sub]
      have h2 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₂‖ ≤ CEPhi * Real.sqrt εS * ‖h‖ := by
        have hcomp : (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₂ =
            ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)) ((S₂.op : 𝓗 →L[ℂ] 𝓗) h) := rfl
        rw [hcomp]
        calc ‖((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)) ((S₂.op : 𝓗 →L[ℂ] 𝓗) h)‖
            ≤ ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)‖ * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ CEPhi * (Real.sqrt εS * ‖h‖) := mul_le_mul hEΦ hS₂h (norm_nonneg _) hCEPhi0
          _ = CEPhi * Real.sqrt εS * ‖h‖ := by ring
      calc ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y - (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₂‖
          ≤ ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ + ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y₂‖ := norm_sub_le _ _
        _ ≤ CEY * ‖h‖ + CEPhi * Real.sqrt εS * ‖h‖ := add_le_add (hEY h) h2
        _ = (CEY + CEPhi * Real.sqrt εS) * ‖h‖ := by ring
    exact hb.trans (mul_le_mul_of_nonneg_left hSEY₁ (by positivity))
  have hBY_rep : ouRep ha (frameB ha hz hz0 ν μ Y) x =
      ouRep ha (frameB ha hz hz0 ν μ Y₁) x + ouRep ha (frameB ha hz hz0 ν μ Y₂) x := by
    rw [hBY_add, ouRep_add_of_mem ha hBY₁_mem hBY₂_mem (by rw [← hBY_add]; exact hBY_mem) hx0]
  have hdiag : ‖(ν : ℂ) * ouRep ha Y₁ x‖ ≤ (Cloc + CdiscY) * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    calc ν * ‖ouRep ha Y₁ x‖ ≤ 1 * ((Cloc + CdiscY) * ‖h‖) :=
          mul_le_mul hν2 hY₁_at_x (norm_nonneg _) zero_le_one
      _ = (Cloc + CdiscY) * ‖h‖ := one_mul _
  have hBY₁_bd : ‖ouRep ha (frameB ha hz hz0 ν μ Y₁) x‖ ≤
      (1 + Cker * a ^ (2 + 4) * (CK * a ^ DK + 1) + 12 * Cker * a) * ((Cloc + CdiscY) * ‖h‖) +
      Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * Bx) / Ps *
        ((CEY + CEPhi * Real.sqrt εS) * ‖h‖) := by
    rw [hId, hI_split]
    calc ‖(ν : ℂ) * ouRep ha Y₁ x +
          (((∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y) +
            (∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y)) +
            (∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y))‖
        ≤ ‖(ν : ℂ) * ouRep ha Y₁ x‖ +
          ((‖∫ y in Ioc 0 xc, frameKernel a ν μ z x y * ouRep ha Y₁ y‖ +
            ‖∫ y in Ioc xc xh, frameKernel a ν μ z x y * ouRep ha Y₁ y‖) +
            ‖∫ y in Ioi xh, frameKernel a ν μ z x y * ouRep ha Y₁ y‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))
      _ ≤ (Cloc + CdiscY) * ‖h‖ +
          ((Cker * a ^ (2 + 4) * (CK * a ^ DK + 1) * ((Cloc + CdiscY) * ‖h‖) +
            12 * Cker * a * ((Cloc + CdiscY) * ‖h‖)) +
            Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * Bx) / Ps *
              ((CEY + CEPhi * Real.sqrt εS) * ‖h‖)) :=
          add_le_add hdiag (add_le_add (add_le_add hI_cold hI_mid) hI_hot)
      _ = _ := by ring
  change ‖ouRep ha (frameB ha hz hz0 ν μ Y) x‖ ≤ _
  rw [hBY_rep]
  have htot := (norm_add_le _ _).trans (add_le_add hBY₁_bd hBY₂_pt)
  exact htot.trans (le_of_eq (by dsimp only [CdiscB, CdiscY, CD]; ring))

end FrameAnnulusIdentity

/-! ### Section 2: Shared Frame-Circle Burning Bundle (`frame_circle_burning_bundle`) -/

section FrameCircleBundle

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: `Actual.burnOp K K' ν β = R10.burnSource ν (Canon.prof K K' ν β)` whenever the
canonical profile holds. -/
lemma burnOp_eq_canon_burnSource {ν β : ℝ}
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β)) :
    Actual.burnOp K K' ν β = R10.burnSource ν (Canon.prof K K' ν β) := by
  have hPr_ex : ∃ Pr : CoupledProfile,
      Pr.E = profE K K' β ν (mZero K K' β ν) ∧
      Pr.μ = Actual.famMu K K' ν β ∧
      ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0) :=
    ⟨Canon.prof K K' ν β, hc.1, hc.2.1, congrFun hc.2.2⟩
  have hE1 := (prof_spec hPr_ex).1
  exact burnSource_congr_E (hE1.trans hc.1.symm)

set_option maxHeartbeats 4000000 in
/-- **Shared frame-circle burning bundle** (reused in `outerrowsv4_static_actual` and
`ActualK7.outerdiagv4_inverse_actual`): on the centered frame circles
`sphere (lam_j : ℂ) ((3 / 16) * a)` (`j = 1, 2`), for all sufficiently large `β`:
1. `|lam_j - j * a| < a / 32`, `sphere (lam_j) ((3 / 16) * a) ⊆ nonEig L`, and `lam_j` is the
   unique eigenvalue in `closedBall (lam_j) ((3 / 16) * a)`.
2. Circle independence: `Canon.riesz_j = rieszP R lam_j ((3/16) a)` and
   `Actual.Rown_j = -cauchyRes R lam_j ((3/16) a) lam_j`.
3. Ordinary resolvent & projection bounds: `‖Canon.riesz_j‖ ≤ N` and `∀ ζ ∈ sphere, ‖R ζ‖ ≤ N`.
4. Exact burning decomposition `(R ζ).comp (Actual.burnOp) = H_hol ζ + B_sing ζ` on the sphere
   with `H_hol` holomorphic through `ball (lam_j) ((3/16) a)` and continuous on its closure,
   `‖H_hol ζ‖ ≤ N` on the closed ball, `B_sing` circle-integrable with `‖B_sing ζ‖ ≤ N / √Ps`
   on the sphere (hence `‖(R ζ).comp (Actual.burnOp)‖ ≤ 2 * N` and
   `‖(Canon.riesz_j).comp (Actual.burnOp)‖ ≤ (3/16) * a * N / √Ps`). -/
theorem frame_circle_burning_bundle (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ C_fr D_fr : ℝ, ∃ β_fr : ℝ,
          1 ≤ C_fr ∧ 0 ≤ D_fr ∧
          ∀ β ≥ β_fr,
            0 < Canon.a K K' ν β ∧
            ∀ (ha : 0 < Canon.a K K' ν β),
              let a := Canon.a K K' ν β
              let Ps := Canon.Ps K K' ν β
              let Pb := Canon.Pb K K' ν β
              let L := Canon.L K K' ν β hν1 hν2.le ha
              let R := Canon.res K K' ν β hν1 hν2.le ha
              let Cr := Actual.burnOp K K' ν β
              let r_fr := (3 / 16 : ℝ) * a
              let N := C_fr * (a + 1) ^ D_fr
              let lam_fr : Fin 2 → ℝ := ![Canon.lam1 K K' ν β, Canon.lam2 K K' ν β]
              let P_fr : Fin 2 → H2 a →L[ℂ] H2 a :=
                ![Canon.riesz1 K K' ν β hν1 hν2.le ha, Canon.riesz2 K K' ν β hν1 hν2.le ha]
              let Rown_fr : Fin 2 → H2 a →L[ℂ] H2 a :=
                ![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha]
              800 ≤ a ∧ 1 ≤ Ps ∧ 1 ≤ Pb ∧
              (1 / 2 : ℝ) * Pb ≤ Ps ∧ Ps ≤ 2 * Pb ∧
              IsCanonProf K K' ν β (Canon.prof K K' ν β) ∧
              ∀ j : Fin 2,
                |lam_fr j - ((j.1 + 1 : ℝ) * a)| < a / 32 ∧
                sphere (lam_fr j : ℂ) r_fr ⊆ nonEig L ∧
                (∀ z : ℂ, dist z (lam_fr j : ℂ) ≤ r_fr → z ≠ (lam_fr j : ℂ) → z ∈ nonEig L) ∧
                P_fr j = rieszP R (lam_fr j : ℂ) r_fr ∧
                Rown_fr j = -cauchyRes R (lam_fr j : ℂ) r_fr (lam_fr j : ℂ) ∧
                Module.finrank ℂ (LinearMap.range (P_fr j : H2 a →ₗ[ℂ] H2 a)) = 1 ∧
                ‖P_fr j‖ ≤ N ∧
                (∀ ζ ∈ sphere (lam_fr j : ℂ) r_fr, ‖R ζ‖ ≤ N) ∧
                ∃ H_hol B_sing : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] H2 a,
                  DiffContOnCl ℂ H_hol (ball (lam_fr j : ℂ) r_fr) ∧
                  (∀ ζ ∈ closedBall (lam_fr j : ℂ) r_fr, ‖H_hol ζ‖ ≤ N) ∧
                  CircleIntegrable B_sing (lam_fr j : ℂ) r_fr ∧
                  (∀ ζ ∈ sphere (lam_fr j : ℂ) r_fr, (R ζ).comp Cr = H_hol ζ + B_sing ζ) ∧
                  (∀ ζ ∈ sphere (lam_fr j : ℂ) r_fr, ‖B_sing ζ‖ ≤ N / Real.sqrt Ps) ∧
                  (∀ ζ ∈ sphere (lam_fr j : ℂ) r_fr, ‖(R ζ).comp Cr‖ ≤ 2 * N) ∧
                  (P_fr j).comp Cr = (2 * Real.pi * I : ℂ)⁻¹ •
                    ∮ ζ in C((lam_fr j : ℂ), r_fr), (H_hol ζ + B_sing ζ) ∧
                  ‖(P_fr j).comp Cr‖ ≤ (3 / 16 : ℝ) * a * N / Real.sqrt Ps := by
  obtain ⟨ε₁, hε₁, hfive⟩ := Canon.frozenallv4_five_family' hF
  obtain ⟨ε₂, hε₂, hfast_fam⟩ := Canon.fasttransferv4_theorem_family' hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, ρ_f, C_f, CN_f, KN_5, DN_5, β_5, _, _, _, _, _, hKN5, _,
    _, _, htend1, htend2, hfive_at⟩ := hfive hL1 (by linarith only [hL2, min_le_left ε₁ ε₂])
  obtain ⟨_, _, _, _, _, _, β_fast, _, _, _, _, _, _, _, hfast_at⟩ :=
    hfast_fam hL1 (by linarith only [hL2, min_le_right ε₁ ε₂]) (c_strip := 1 / 32)
      (by norm_num) (by norm_num) (A₀ := 2) le_rfl
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hμ₀ : 0 < (1 - ν) / 400 := by linarith only [hν2]
  have hμ₀1 : (1 - ν) / 400 ≤ 1 := by linarith only [hν1]
  -- Gather all precompiled family theorems on `lowAnnulus (1 / 4) 2`
  obtain ⟨β_low, Kc_low, _, hKc_low, _, _, hlow_fam⟩ :=
    lowv4_theorem_family hF hν1 hν2 (ρ := 1 / 4) (B := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨KR_res, DR_res, hKR_res, hDR_res, β_res, hres_fam⟩ :=
    fixedlowv4_resolvent_annulus_family hF hν1 hν2 (ρ := 1 / 4) (B := 2) (ε := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Kc_fl, Dc_fl, _, Kn_fl, hKc_fl, hDc_fl, _, hKn_fl, β_fl, hfl_fam⟩ :=
    fixedlowv4_localized_family hF hν1 hν2 (ρ := 1 / 4) (B := 2)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_lk, hClk0, β_lk, hlk_fam⟩ :=
    lowv4_kernels_family hF (ρ := 1 / 2) (B := 3) (by norm_num) (by norm_num)
  obtain ⟨a_m3, C_m3, ha_m3, hCm3, hm3⟩ := m3_frameKernel_bounds_frame
  obtain ⟨a_m2, cW, _, ha_m2, hcW, _, hm2⟩ :=
    KummerFrame.m2_wronskian_bounds_compact isCompact_frameKb
      (fun _ hb => frameKb_ne_zero hb) (fun _ hb => frameKb_re_gt_neg_one hb)
  obtain ⟨A_fr, CK, DK, hA_fr, hCK0, hDK0, hKratio⟩ :=
    fl_free_ratio (ν := ν) (ρ := 1 / 4) (B := 2) hν0 (by norm_num) (by norm_num)
  have hCl_comp : IsCompact (lowAnnulusCl (1 / 4) 2) := isCompact_lowAnnulusCl (1 / 4) 2
  have hCl_ne0 : ∀ b ∈ lowAnnulusCl (1 / 4) 2, b ≠ 0 := fun b hb h0 => by
    have := hb.2.1; rw [h0, norm_zero] at this; norm_num at this
  have hCl_re : ∀ b ∈ lowAnnulusCl (1 / 4) 2, -1 < b.re := fun b hb => by linarith only [hb.1]
  obtain ⟨A_out, M₀, hA_out, hM₀, hout⟩ :=
    local_outer hν0 hμ₀.le hCl_comp hCl_ne0 hCl_re
  let N_cold : ℝ := max 40 (32 * ((2 : ℝ) + 4))
  obtain ⟨KN_cold, hKN_cold, hdata_fn⟩ := family_scale_data hF N_cold (by dsimp only [N_cold]; positivity)
  let MW : ℝ := KN_cold + 1801
  have hMW_ge1 : 1 ≤ MW := by dsimp only [MW]; linarith only [hKN_cold]
  obtain ⟨C_rel, hCrel0, β_dat, hdat_fam⟩ := hdata_fn (MW + 96) (by dsimp only [MW]; linarith only [hKN_cold])
  obtain ⟨β_cp, hcp_fam⟩ := coupledProfile_family hF
  obtain ⟨β_fuel, hfuel_fam⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β_mass, hmass_fam⟩ := reaction_mass_family hF
  obtain ⟨β_hf, hhf_fam⟩ := hot_fuel_profile_family hF (Astar := 40) (by norm_num)
  obtain ⟨_, _, β_H1, hH1_fam⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨β_mu, hmu_fam⟩ := family_a_mu_large hF 800 hμ₀
  obtain ⟨_, _, _, _, _, _, β_cs, hcs_fam⟩ := Canon.canon_central_static_family hF hν1 hν2
  obtain ⟨β_st1, hst1⟩ := Metric.tendsto_atTop.mp htend1 (1 / 32) (by norm_num)
  obtain ⟨β_st2, hst2⟩ := Metric.tendsto_atTop.mp htend2 (1 / 32) (by norm_num)
  let β_st : ℝ := max β_st1 β_st2
  obtain ⟨A_cold, hAcold800, hcold_arith⟩ :=
    compact_cold_small_of_a (B := 2) (by norm_num) hM₀ hCK0 hDK0 hMW_ge1
  -- Uniform `β`-independent constants
  let K1_e : ℝ := Kn_fl + 5 * Kn_fl ^ 2
  let CE : ℝ := Real.sqrt K1_e + (1 + 5 * K1_e)
  have hCE0 : 0 ≤ CE := by dsimp only [CE, K1_e]; positivity
  let CL : ℝ := 4 * Real.exp 1 * Real.sqrt (3024 * (MW + 1)) * Real.sqrt (1 / ν) + 2 * C_lk + 1
  have hCL0 : 0 ≤ CL := by dsimp only [CL]; positivity
  let CD_m : ℝ := Real.sqrt (2 * (Kn_fl + 5 * Kn_fl ^ 2))
  have hCDm0 : 0 ≤ CD_m := Real.sqrt_nonneg _
  let C_fr_loc : ℝ := 2 * Real.sqrt 2 * (21 * Kn_fl + 4 * CD_m) +
    (1 + C_m3 * (CK + 1) + 12 * C_m3) * (CL + 2 * Real.sqrt 2 * (Kn_fl + CD_m)) +
    Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (2 * CE)
  have hCfr_loc0 : 0 ≤ C_fr_loc := by dsimp only [C_fr_loc, CD_m]; positivity
  let D_loc : ℝ := (2 : ℝ) + 4 + DK + 2
  have hDloc0 : 0 ≤ D_loc := by dsimp only [D_loc]; positivity
  let C_samp : ℝ := Real.sqrt (4 * C_fr_loc ^ 2 + (21 * CE) ^ 2)
  have hCsamp0 : 0 ≤ C_samp := Real.sqrt_nonneg _
  let C_sing : ℝ := 57 * Kc_fl * (2 * Kc_low * C_samp)
  have hCsing0 : 0 ≤ C_sing := by dsimp only [C_sing]; positivity
  let C_hol : ℝ := 42 * CE + 1
  have hChol0 : 0 ≤ C_hol := by dsimp only [C_hol]; positivity
  let C_fr : ℝ := max (max (max KN_5 KR_res) (max C_hol C_sing)) 1
  let D_fr : ℝ := max (max (DN_5 : ℝ) DR_res) (Dc_fl + 2 + D_loc + 2)
  have hCfr1 : 1 ≤ C_fr := le_max_right _ _
  have hDfr0 : 0 ≤ D_fr := le_trans (Nat.cast_nonneg DN_5) ((le_max_left _ _).trans (le_max_left _ _))
  -- Large-`a` threshold
  let A_big : ℝ := max (max (max A_cold a_m3) (max a_m2 A_fr)) (max A_out 50000)
  let β_fr : ℝ := max (max (max (max β_5 β_low) (max β_res β_fl))
      (max (max β_lk β_dat) (max β_cp β_fuel)))
    (max (max (max β_mass β_hf) (max β_H1 (max β_mu β_cs))) (max (max β_st (max β_fast (Real.exp A_big))) 32))
  refine ⟨hν1, hν2, C_fr, D_fr, β_fr, hCfr1, hDfr0, fun β hβ => ?_⟩
  have hβ1 : max (max (max β_5 β_low) (max β_res β_fl)) (max (max β_lk β_dat) (max β_cp β_fuel)) ≤ β :=
    (le_max_left _ _).trans hβ
  have hβ2 : max (max (max β_mass β_hf) (max β_H1 (max β_mu β_cs))) (max (max β_st (max β_fast (Real.exp A_big))) 32) ≤ β :=
    (le_max_right _ _).trans hβ
  have hβ5 : β_5 ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ1
  have hβ_low : β_low ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ1
  have hβ_res : β_res ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ1
  have hβ_fl : β_fl ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ1
  have hβ_lk : β_lk ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ1
  have hβ_dat : β_dat ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ1
  have hβ_cp : β_cp ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ1
  have hβ_fuel : β_fuel ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ1
  have hβ_mass : β_mass ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ2
  have hβ_hf : β_hf ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ2
  have hβ_H1 : β_H1 ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ2
  have hβ_mu : β_mu ≤ β :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ2
  have hβ_cs : β_cs ≤ β :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ2
  have hβ_st : β_st ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hβ2)
  have hβ_fast : β_fast ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ((le_max_right _ _).trans hβ2)
  have hβ_exp : Real.exp A_big ≤ β :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ((le_max_right _ _).trans hβ2)
  have hβ32 : 32 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ2)
  have hβ0 : 0 < β := by linarith only [hβ32]
  obtain ⟨ha_ex, hfive_β⟩ := hfive_at β hβ5
  refine ⟨ha_ex, fun ha => ?_⟩
  let y := mZero K K' β ν
  let a := Canon.a K K' ν β
  let Ps := Canon.Ps K K' ν β
  let Pb := Canon.Pb K K' ν β
  let Pr := Canon.prof K K' ν β
  let L := Canon.L K K' ν β hν1 hν2.le ha
  let R := Canon.res K K' ν β hν1 hν2.le ha
  let Cr : Lp ℂ 2 (ouMeasure a) →L[ℂ] H2 a := Actual.burnOp K K' ν β
  let r_fr := (3 / 16 : ℝ) * a
  let N := C_fr * (a + 1) ^ D_fr
  -- Unpack all family witnesses at `β`
  obtain ⟨hc_prof, hPs0, ⟨ξm_5, hξm_50, hξm_5_max, hPs_5_eq⟩, _,
    hS_neg, hA_pos, hA1, h12, h2F, hexh,
    _, _, _, _, _, _, _, _,
    hSp1_orig, hd1_orig, _, hrk1_orig,
    hSp2_orig, hd2_orig, _, hrk2_orig,
    _, _, _, _, hsum_P, _⟩ := hfive_β ha
  obtain ⟨_, hcs_β⟩ := hcs_fam β hβ_cs
  obtain ⟨_, _, hPEc, _, _, _, _, _, hPs_hi_Pb, hPb_lo_Ps, _, hlamS_le1, _, hlamA_le1, _⟩ := hcs_β ha
  obtain ⟨_, _, _, _, _, h2a2_lamF, _⟩ := (hfast_at β hβ_fast).2 ha
  obtain ⟨ha_low, Pr_low, Γ_low, Φ_low, Ps_low, hPs_low0, hPE_low, hPμ_low, hPF_low,
    HΓ_low, HΦ_low, ⟨ξm_low, hξm_low0, hξm_low_max, hPs_low_eq⟩, _, _, _, _, _, _, _, hlow_off, _⟩ :=
    hlow_fam β hβ_low
  obtain ⟨ha_res, Pr_res, R_res, hPE_res, hPμ_res, hPF_res, HR_res, hres_bd⟩ := hres_fam β hβ_res
  obtain ⟨ha_fl, Pr_fl, Γ_fl, Φ_fl, Ps_fl, hPs_fl0, hPE_fl, hPμ_fl, hPF_fl, HΓ_fl, HΦ_fl,
    ⟨ξm_fl, hξm_fl0, hξm_fl_max, hPs_fl_eq⟩, hfl_bd⟩ := hfl_fam β hβ_fl
  obtain ⟨_, _, _, _, hcn_lk, H_lk, hlk_bd⟩ := hlk_fam β hβ_lk ν hνI
  obtain ⟨ξm_d, hξm_d0, hξm_d_max, hbox, hGt, Fa, hPs_d0, hβP, h5e4, hla, ha3, hPstar_d,
    _, hhot_mom, _, _, hcold_E⟩ := hdat_fam β hβ_dat ν hνI
  obtain ⟨_, _, _, _, _, Hfuel, -, -, -⟩ := hfuel_fam β hβ_fuel ν hνI
  obtain ⟨hmassI, hmassV, _⟩ := hmass_fam β hβ_mass ν hνI
  obtain ⟨hμa0, hμa1, hhotR⟩ := hhf_fam β hβ_hf ν hνI
  obtain ⟨ξ1, hξ1, hmax1, hf0, _, hcoldf⟩ := hH1_fam β hβ_H1 ν hνI y hbox hGt
  obtain ⟨_, hμpos_m, hμle_m⟩ := hmu_fam β hβ_mu ν hνI
  have hdist_lam1 := hst1 β ((le_max_left β_st1 β_st2).trans hβ_st)
  have hdist_lam2 := hst2 β ((le_max_right β_st1 β_st2).trans hβ_st)
  -- Align `Ps` values and `Pb = Pstar a`
  have hPs_d_eq : asmP K K' β ν y ξm_d = Ps := (Ps_eq_of_maximizer hξm_d0 hξm_d_max).symm
  have hPs_low_eq' : Ps_low = Ps := by rw [hPs_low_eq]; exact (Ps_eq_of_maximizer hξm_low0 hξm_low_max).symm
  have hPs_fl_eq' : Ps_fl = Ps := by rw [hPs_fl_eq]; exact (Ps_eq_of_maximizer hξm_fl0 hξm_fl_max).symm
  have hPs_ξ1 : asmP K K' β ν y ξ1 = Ps := (Ps_eq_of_maximizer hξ1 hmax1).symm
  rw [hPs_d_eq] at hβP ha3 hPstar_d hcold_E hhot_mom
  have h5e4' : 50000 ≤ a := h5e4
  have ha0' : 0 < a := ha
  have ha_Abig : A_big ≤ a := (Real.le_log_iff_exp_le hβ0 |>.mpr hβ_exp).trans hla
  have ha_Acold : A_cold ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans ha_Abig)
  have ha_m3' : a_m3 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans ha_Abig)
  have ha_m2' : a_m2 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans ha_Abig)
  have ha_fr' : A_fr ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans ha_Abig)
  have ha_out' : A_out ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha_Abig)
  have ha800 : 800 ≤ a := by linarith only [h5e4']
  have ha400 : 400 ≤ a := by linarith only [h5e4']
  have ha1 : 1 ≤ a := by linarith only [h5e4']
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have hPs16 : 16 ≤ Ps := by linarith only [hβP, hβ32]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs16]
  have hPb_pos : 0 < Pb := Pstar_pos ha
  have hPs_lo_Pb : (1 / 2 : ℝ) * Pb ≤ Ps := by linarith only [hPb_lo_Ps]
  have hPb1 : 1 ≤ Pb := by linarith only [hPs16, hPs_hi_Pb]
  have hμ0 : 0 ≤ Pr.μ := by rw [hc_prof.2.1]; exact hμpos_m.le
  have hμ_le0 : Pr.μ ≤ (1 - ν) / 400 := by rw [hc_prof.2.1]; exact hμle_m
  have hμ1 : Pr.μ ≤ 1 := hμ_le0.trans hμ₀1
  have hCr_eq : Cr = R10.burnSource ν Pr := burnOp_eq_canon_burnSource hc_prof
  -- Canonical thermal & fuel resolvents `Γ, Φ` and alignment with `low`, `fl`, `res`
  obtain ⟨Γ, HΓ, hΓd, hΓopen, _⟩ := thermal_resolvent_family ha
  let Φ := Canon.fuelRes K K' ν β hν1 hν2.le ha
  obtain ⟨HΦ, hΦd, hΦopen, _⟩ := Canon.fuelRes_spec hν1 hν2.le ha
  obtain ⟨HR, hRd, hRopen, hcpt⟩ := Canon.res_spec hν1 hν2.le ha
  have hVm_Pr : Pr.Vm.f = fun t => mMu K ν a y.2.2.1 - profE K K' β ν y t := by
    funext t; show Pr.μ - Pr.E t = _; rw [hc_prof.1, hc_prof.2.1]; rfl
  have hL_res_eq : coupledLin ha_res hν1 hν2.le Pr_res.Vm Pr_res.Bm (Pr_res.Cm hν0) (Pr_res.Rm hν0) = L :=
    Canon.coupledLin_eq_canonL hν1 hν2.le ha hPE_res hPμ_res hPF_res
  rw [hL_res_eq] at HR_res hres_bd
  have hT_low_eq : commonLin ha_low hν1 hν2.le Pr_low.Vm = commonLin ha hν1 hν2.le Pr.Vm :=
    Canon.commonLin_eq_canon hν1 hν2.le ha hPE_low hPμ_low hPF_low
  have hT_fl_eq : commonLin ha_fl hν1 hν2.le Pr_fl.Vm = commonLin ha hν1 hν2.le Pr.Vm :=
    Canon.commonLin_eq_canon hν1 hν2.le ha hPE_fl hPμ_fl hPF_fl
  rw [hT_low_eq] at HΦ_low
  rw [hT_fl_eq] at HΦ_fl
  have hSr_low : ∀ h : 0 < ν, ((Pr_low.Sr h).op : Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1)) = (Pr.Sr hν0).op := fun h =>
    mult_op_eq_of_eq (Pr_low.Sr h) (Pr.Sr hν0) fun t => by
      show Real.sqrt (ν⁻¹ * Pr_low.F t) = Real.sqrt (ν⁻¹ * Pr.F t); rw [hPF_low t, congrFun hc_prof.2.2 t]
  have hME_low : (Pr_low.ME.op : Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1)) = Pr.ME.op :=
    mult_op_eq_of_eq Pr_low.ME Pr.ME fun t => by
      show Pr_low.E t = Pr.E t; rw [hPE_low, hc_prof.1]
  have hSr_fl : ∀ h : 0 < ν, ((Pr_fl.Sr h).op : Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1)) = (Pr.Sr hν0).op := fun h =>
    mult_op_eq_of_eq (Pr_fl.Sr h) (Pr.Sr hν0) fun t => by
      show Real.sqrt (ν⁻¹ * Pr_fl.F t) = Real.sqrt (ν⁻¹ * Pr.F t); rw [hPF_fl t, congrFun hc_prof.2.2 t]
  have hME_fl : (Pr_fl.ME.op : Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1)) = Pr.ME.op :=
    mult_op_eq_of_eq Pr_fl.ME Pr.ME fun t => by
      show Pr_fl.E t = Pr.E t; rw [hPE_fl, hc_prof.1]
  -- Cold/hot strip setup (identical to `BurnRows5`, specialized to `B = 2`)
  have hexp_Ps : Real.exp (a / 4) ≤ Ps := by
    obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
    have hPlo' : Real.sqrt a * Real.exp (a / 2) ≤ Pb := hPlo
    have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    have he4 : 8 ≤ Real.exp (a / 4) := by
      have h1 := Real.add_one_le_exp (a / 4); linarith only [h1, h5e4']
    have hsq : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith only [hPs_lo_Pb, hPlo', hsa, he4, hsq, Real.exp_pos (a / 4)]
  obtain ⟨haRec, hZ23, hZP3, haZ, hPbig, _, hε28_exp, hε_rob, hε_diff⟩ :=
    hcold_arith a Ps ha_Acold hPs16 hexp_Ps ha3
  let L_log : ℝ := Real.log Ps
  let Z : ℝ := MW * L_log
  have hL_lo : a / 4 ≤ L_log := by
    have := Real.log_le_log (Real.exp_pos _) hexp_Ps; rwa [Real.log_exp] at this
  have hL26 : 26 ≤ L_log := by linarith only [hL_lo, h5e4']
  have hL1 : 1 ≤ L_log := by linarith only [hL26]
  have hL0 : 0 ≤ L_log := by linarith only [hL1]
  have hL_le_a : L_log ≤ a := by
    obtain ⟨-, hPup⟩ := Pstar_bounds ha1
    have hPup' : Pb ≤ 4 * Real.sqrt a * Real.exp (a / 2) := hPup
    have h1 : Ps ≤ Real.exp a := by
      have hsa : Real.sqrt a ≤ Real.exp (a / 4) := by
        have h2 := Real.add_one_le_exp (a / 4)
        have h3 : Real.sqrt a ≤ a / 4 + 1 := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith only [h5e4']
        linarith only [h2, h3]
      have h2 : 8 * Real.exp (a / 4) * Real.exp (a / 2) ≤ Real.exp a := by
        have he4 : 8 ≤ Real.exp (a / 4) := by have := Real.add_one_le_exp (a / 4); linarith only [this, h5e4']
        calc 8 * Real.exp (a / 4) * Real.exp (a / 2)
            ≤ Real.exp (a / 4) * Real.exp (a / 4) * Real.exp (a / 2) := by gcongr
          _ = Real.exp a := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      nlinarith only [hPs_hi_Pb, hPup', hsa, h2, Real.exp_pos (a / 2)]
    have := Real.log_le_log hPs0 h1; rwa [Real.log_exp] at this
  have hZ1_le_a : Z + 1 ≤ (MW + 1) * a := by dsimp only [Z]; nlinarith only [hL_le_a, ha1, hMW_ge1]
  have hc0_abs : |innerC0| ≤ 3 := by
    have := innerC0_bounds; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hc0_abs2 : |innerC0| ≤ 2 := by
    have := innerC0_bounds; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hKNZ : KN_cold * L_log ≤ Z := mul_le_mul_of_nonneg_right (by dsimp only [MW]; linarith) hL0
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
    rw [hc_prof.1]; unfold profE; rw [max_eq_left hx.1]
    refine hcold_E x ⟨hx.1, hx.2.trans ?_⟩
    dsimp only [x₁]; unfold xof
    linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(KN_cold * L_log) - innerC0 by linarith only [hKNZ]) hPs0.le]
  have hE_hot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := fun η hη => by
    have h1 := hhot_mom η hη
    have hx_nn : 0 ≤ xof Ps innerC0 η := by
      unfold xof
      have : -(1 : ℝ) ≤ (η - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; linarith only [hη.1, hc0_abs, le_abs_self innerC0, hPs16]
      linarith only [this]
    rw [hc_prof.1]; unfold profE; rw [max_eq_left hx_nn]; exact h1
  have hlogPstar : Real.log Pb ≤ L_log + 1 := by
    dsimp only [L_log]
    rw [← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
    exact Real.log_le_log hPb_pos (by have := Real.exp_one_gt_d9; change Pb ≤ Ps * Real.exp 1; nlinarith only [this, hPb_lo_Ps, hPs0])
  have hthr40 : aR β y + 20 * (40 + 3) * Real.log Pb / Pb ≤ x₂ := by
    show 1 + (cutZ β - innerC0) / Pb + 20 * (40 + 3) * Real.log Pb / Pb ≤ x₂
    dsimp only [x₂]; unfold xof
    have hlP0 : 0 ≤ Real.log Pb := Real.log_nonneg hPb1
    have hcz6 : cutZ β ≤ 6 * L_log := by
      unfold cutZ; dsimp only [L_log]; linarith only [Real.log_le_log hβ0 hβP]
    have hcz_lo : 6 ≤ cutZ β := by unfold cutZ; linarith only [Fa.hlog]
    have hN0 : 0 ≤ cutZ β - innerC0 + 860 * Real.log Pb := by
      linarith only [hcz_lo, innerC0_bounds.2, hlP0]
    have e : (cutZ β - innerC0) / Pb + 20 * (40 + 3) * Real.log Pb / Pb =
        (cutZ β - innerC0 + 860 * Real.log Pb) / Pb := by ring
    rw [add_assoc, e]
    have h1 : (cutZ β - innerC0 + 860 * Real.log Pb) / Pb ≤
        2 * (cutZ β - innerC0 + 860 * Real.log Pb) / Ps := by
      rw [div_le_div_iff₀ hPb_pos hPs0]; nlinarith only [hPs_hi_Pb, hN0]
    have h2 : 2 * (cutZ β - innerC0 + 860 * Real.log Pb) ≤ Z - innerC0 := by
      dsimp only [Z, MW]; nlinarith only [hcz6, hlogPstar, innerC0_bounds.1, innerC0_bounds.2,
        hKN_cold, hL26]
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
      rw [hc_prof.1]; unfold profE; rw [max_eq_left (by linarith only [ht1])]
      refine le_trans ?_ hE_hf
      show Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Pb ^ 2 / (50 * t ^ 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4P : Ps ^ 2 ≤ 4 * Pb ^ 2 := by nlinarith only [hPs_hi_Pb, hPs0, hPb_pos]
      have ht2_le : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith only [ht1]
      nlinarith only [h4P, ht2_le, sq_nonneg Ps, sq_nonneg Pb, sq_nonneg t]
  have hFx : ∀ x, 0 ≤ x → Pr.F x = Pr.E x * asmF K K' β ν y x := fun x hx => by
    rw [congrFun hc_prof.2.2 x, hc_prof.1, max_eq_left hx]
  have hcoldF : ∀ x, 0 ≤ x → x ≤ x₁ → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := fun x hx0 hx1 => by
    have hxr : x ∈ Icc 0 (1 + (-(10 * L_log) - innerC0) / Ps) := by
      refine ⟨hx0, hx1.trans ?_⟩
      dsimp only [x₁]; unfold xof
      have h10 : 10 * L_log ≤ Z := by dsimp only [Z, MW]; nlinarith only [hKN_cold, hL1]
      linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(10 * L_log) - innerC0 by linarith only [h10]) hPs0.le]
    obtain ⟨-, -, -, hfx⟩ := hcoldf x (by rw [hPs_ξ1]; exact hxr)
    have hEx : Pr.E x ≤ Ps ^ (-(30 : ℝ)) := (hcoldE x ⟨hx0, hx1⟩).trans
      (Real.rpow_le_rpow_of_exponent_le hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * ((2 : ℝ) + 4))]))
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
      rw [hFx x (by linarith only [hx1]), hc_prof.1]; unfold profR profE
      rw [max_eq_left (by linarith only [hx1])]; ring
    rw [hr]; refine hR.trans ?_
    have hxp : x ^ (-2 + ThermoBlowup.famMu K K' ν β / ThermoBlowup.famA K K' ν β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hμa1])
    have hP40 : Pb ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ)) := by
      rw [Real.rpow_def_of_pos hPb_pos, Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log Ps ≤ Real.log Pb + Real.log 2 := by
        rw [← Real.log_mul hPb_pos.ne' (by norm_num)]
        exact Real.log_le_log hPs0 (by linarith only [hPs_hi_Pb])
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
      nlinarith only [h1, h2, hL26]
    calc _ ≤ Pb ^ (-(40 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hxp (Real.rpow_nonneg hPb_pos.le _)
      _ ≤ Ps ^ (-(28 : ℝ)) := by rw [mul_one]; exact hP40
  let SE_in : Mult := multRetained Pr.SE x₁
  let SE_out : Mult := multDiscarded Pr.SE x₁ (Ps ^ (-(28 : ℝ))) (fun t ht => by
    show Real.sqrt (Pr.E t) ^ 2 ≤ Ps ^ (-(28 : ℝ))
    rw [Real.sq_sqrt (Pr.hE0 t)]
    exact (hcoldE t ht).trans (Real.rpow_le_rpow_of_exponent_le hPs1
      (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * ((2 : ℝ) + 4))])))
  obtain ⟨hmass_int, hmass_eq⟩ := family_mass_Sr Pr hν0 ha (fun t => congrFun hc_prof.2.2 t) hmassI hmassV
  have hr_out : ∀ t : ℝ, 0 < t → t ∉ Icc x₁ x₂ → (Pr.Sr hν0).f t ^ 2 ≤ 1 := fun t ht0 hnot => by
    have hSf : (Pr.Sr hν0).f t ^ 2 = ν⁻¹ * Pr.F t :=
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t))
    rw [hSf]
    have hor : t < x₁ ∨ x₂ < t := by by_contra h; push Not at h; exact hnot ⟨h.1, h.2⟩
    rcases hor with hlt | hgt
    · exact (hcoldF t ht0.le hlt.le).trans (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
    · exact (hhotF t hgt.le).trans (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
  have hwin_gauss : 3 * a * ((MW + 1) * L_log + 2) ≤ Ps ∧ (MW + 1) * L_log ≤ Ps / 4 := by
    have h1 : (MW + 1) * L_log ≤ Z + L_log := by dsimp only [Z]; ring_nf; exact le_rfl
    have hL_le : L_log ≤ Z := by dsimp only [Z]; nlinarith only [hMW_ge1, hL1]
    have hnn : 0 ≤ (MW + 1) * L_log := by positivity
    have h2 : 3 * a * ((MW + 1) * L_log + 2) ≤ Ps := by
      have h3 : 3 * a * ((MW + 1) * L_log + 2) ≤ 3 * a * (2 * Z + 2) := by nlinarith only [h1, hL_le, ha]
      have h4 : 3 * a * (2 * Z + 2) ≤ 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) := by
        nlinarith only [hZ23, hM₀, ha]
      linarith only [h3, h4, hPbig]
    exact ⟨h2, by nlinarith only [h2, h5e4', hnn]⟩
  have hexpP : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      Real.exp (a * xof Ps innerC0 η ^ 2 / 4) ≤ 2 * Real.sqrt Ps := fun η hη => by
    have hη_abs : |η| ≤ (MW + 1) * L_log := by
      rw [abs_le]; dsimp only [Z] at hη; constructor <;> nlinarith only [hη.1, hη.2, hL1]
    have hg := gauss_window_le ha400 hPs0 hPstar_d hc0_abs2 hη_abs hwin_gauss.1
    have h4a : 4 ≤ Real.sqrt (Real.sqrt a) := by
      have h1 : 16 ≤ Real.sqrt a := by rw [Real.le_sqrt (by norm_num) ha.le]; linarith only [h5e4']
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
      · have h1 : (-Z - innerC0) / Ps ≤ x - 1 := by dsimp only [x₁] at hx; unfold xof at hx; linarith only [hx.1]
        rw [div_le_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
      · have h1 : x - 1 ≤ (Z - innerC0) / Ps := by dsimp only [x₂] at hx; unfold xof at hx; linarith only [hx.2]
        rw [le_div_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
    have hη_Icc : η ∈ Icc (-(Z + 1)) (Z + 1) := by
      have := abs_le.mp hη_abs; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
    refine ⟨?_, ?_⟩
    · rw [← hη_eq]; unfold xof
      have h1 : |η - innerC0| ≤ Ps / 4 := by
        have htri := abs_sub η innerC0
        have hZ4 : Z + 3 ≤ Ps / 4 := by dsimp only [Z]; nlinarith only [hwin_gauss.2, hL26]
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
  have hP14_le : Real.sqrt Ps * (C_lk * a ^ (-(3 / 4 : ℝ))) * Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ C_lk := by
    have h1 : Real.sqrt Ps * Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ 1 := by
      rw [← Real.sqrt_mul hPs0.le, Real.sqrt_le_one]
      calc Ps * Ps ^ (-(28 : ℝ)) = Ps ^ ((1 : ℝ) + (-(28 : ℝ))) := by rw [Real.rpow_add hPs0, Real.rpow_one]
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    have h2 : a ^ (-(3 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    calc Real.sqrt Ps * (C_lk * a ^ (-(3 / 4 : ℝ))) * Real.sqrt (Ps ^ (-(28 : ℝ)))
        = C_lk * a ^ (-(3 / 4 : ℝ)) * (Real.sqrt Ps * Real.sqrt (Ps ^ (-(28 : ℝ)))) := by ring
      _ ≤ C_lk * 1 * 1 := by gcongr
      _ = C_lk := by ring
  -- Pointwise estimates on `frameKb`: scalar nonEig, `H_hol` norm, and reaction sampling `‖√r B_z Φ_z √E‖`
  let H_hol_all : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] H2 a := fun ζ =>
    (-(Φ ζ).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))).prod
      ((((ν : ℂ)⁻¹) • ((Γ ζ).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ ζ)))).comp
        (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))
  have hH_hol_diff : DifferentiableOn ℂ H_hol_all
      (nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2.le Pr.Vm)) := by
    intro ζ hζ
    have hΓat : DifferentiableAt ℂ Γ ζ := hΓd.differentiableAt (hΓopen.mem_nhds hζ.1)
    have hΦat : DifferentiableAt ℂ Φ ζ := hΦd.differentiableAt (hΦopen.mem_nhds hζ.2)
    have h1 : DifferentiableAt ℂ (fun w => -(Φ w).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ζ :=
      (hΦat.clm_comp (differentiableAt_const _)).neg
    have h2 : DifferentiableAt ℂ (fun w => (((ν : ℂ)⁻¹) • ((Γ w).comp
        (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ w)))).comp
        (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ζ := by
      have hm : DifferentiableAt ℂ (fun w => 1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ w)) ζ :=
        (differentiableAt_const _).sub ((differentiableAt_const _).clm_comp hΦat)
      have h2a : DifferentiableAt ℂ (fun w => ((ν : ℂ)⁻¹) • ((Γ w).comp
          (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ w)))) ζ :=
        (hΓat.clm_comp hm).const_smul ((ν : ℂ)⁻¹)
      exact h2a.clm_comp (differentiableAt_const (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))
    have hprod_eq : H_hol_all = fun w =>
        (ContinuousLinearMap.inl ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))).comp
          (-(Φ w).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) +
        (ContinuousLinearMap.inr ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))).comp
          ((((ν : ℂ)⁻¹) • ((Γ w).comp
            (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ w)))).comp
            (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) := by
      funext w; ext h <;> simp [H_hol_all]
    rw [hprod_eq]
    exact (((differentiableAt_const _).clm_comp h1).add ((differentiableAt_const _).clm_comp h2)).differentiableWithinAt
  have hframe_pt : ∀ z : ℂ, z / (2 * (a : ℂ)) ∈ frameKb →
      z ∈ nonEig (ouGenLin ha) ∧
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
      ‖H_hol_all z‖ ≤ C_hol ∧
      (∀ (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0),
        (∀ g, Γ z (g - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g)) =
          frameB ha hz8 hz0 ν Pr.μ (Φ z g)) ∧
        ‖(((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((frameB ha hz8 hz0 ν Pr.μ).comp ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))))‖ ≤
          C_samp * a ^ D_loc) ∧
      ‖(Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
        Kc_fl * a ^ Dc_fl / Real.sqrt Ps ∧
      ‖((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))).comp
          ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
        57 * Kc_fl * a ^ Dc_fl / Real.sqrt Ps := by
    intro z hzb
    let b : ℂ := z / (2 * (a : ℂ))
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have h2ab : 2 * (a : ℂ) * b = z := by dsimp only [b]; field_simp [haC]
    have h2ab' : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b = z := h2ab
    have hbre : b.re = z.re / (2 * a) := by
      dsimp only [b]
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    have hbn : ‖b‖ = ‖z‖ / (2 * a) := by
      dsimp only [b]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_ofNat]
    have hzre_lo : a / 2 ≤ z.re := by
      have := hzb.1; rw [hbre, le_div_iff₀ (mul_pos two_pos ha)] at this; linarith only [this]
    have hzn_hi : ‖z‖ ≤ 3 * a := by
      have := hzb.2; rw [hbn, div_le_iff₀ (mul_pos two_pos ha)] at this; linarith only [this]
    have hzn_lo : (1 / 2 : ℝ) * a ≤ ‖z‖ := by
      have h1 : a / 2 ≤ ‖z‖ := hzre_lo.trans (Complex.re_le_norm z); linarith only [h1]
    have hz8 : -(a / 8) ≤ z.re := by linarith only [hzre_lo, ha]
    have hz16 : -(a / 16) ≤ z.re := by linarith only [hzre_lo, ha]
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hzn_lo)
    have hzre3 : |z.re| ≤ 3 * a := (Complex.abs_re_le_norm z).trans hzn_hi
    obtain ⟨hzΓ, hΓ_eq⟩ := freeResolvent_eq_of_isResolventOn ha HΓ hz8 hz0
    have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
      mem_nonEig_commonLin ha hν1 hν2.le Hfuel Pr.Vm hVm_Pr hz16 hz0
    have hb_ann : b ∈ lowAnnulus (1 / 4) 2 := frameKb_subset_lowAnnulus hzb
    have hb_cl : b ∈ lowAnnulusCl (1 / 4) 2 := frameKb_subset_lowAnnulusCl hzb
    -- Extract localized HS & norm bounds from `hfl_bd`
    obtain ⟨⟨hcol_hs, hcol_bd⟩, ⟨hKcol_hs, hKcol_bd⟩, _, _, _, hnorms⟩ := hfl_bd b hb_ann
    have hΓ_fl_eq : Γ_fl z = Γ z := HΓ_fl.eq_of_isResolventOn HΓ hzΓ
    have hΦ_fl_eq : Φ_fl z = Φ z := HΦ_fl.eq_of_isResolventOn HΦ hzΦ
    rw [h2ab', hSr_fl _, hΦ_fl_eq] at hcol_hs
    rw [h2ab', hPs_fl_eq', hSr_fl _, hΦ_fl_eq] at hcol_bd
    rw [h2ab', hSr_fl _, hME_fl, hΓ_fl_eq, hΦ_fl_eq] at hKcol_hs
    rw [h2ab', hPs_fl_eq', hSr_fl _, hME_fl, hΓ_fl_eq, hΦ_fl_eq] at hKcol_bd
    rw [h2ab', hME_fl, hΓ_fl_eq, hΦ_fl_eq] at hnorms
    have hΦn : ‖Φ z‖ ≤ Kn_fl / a :=
      (le_add_of_nonneg_right (norm_nonneg (Γ z))).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans hnorms)
    have hΦr_op : ‖(Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
        Kc_fl * a ^ Dc_fl / Real.sqrt Ps :=
      (BasisTrace.IsHS.norm_le (hermiteBasis ha) hcol_hs).trans hcol_bd
    have hKr_op : ‖((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))).comp
          ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
        57 * Kc_fl * a ^ Dc_fl / Real.sqrt Ps := by
      have h1 := (BasisTrace.IsHS.norm_le (hermiteBasis ha_fl) hKcol_hs).trans hKcol_bd
      exact h1.trans (le_of_eq (by change (9 + 12 / (1 / 4 : ℝ)) * (Kc_fl * a ^ Dc_fl / Real.sqrt Ps) = _; ring))
    -- Scalar `√E` energy bounds
    obtain ⟨hSEΦ, hΦSE, hSEΦSE⟩ :=
      frame_fuel_energy_at Pr ha1 hν1 hν2.le hμ1 HΦ hzΦ hzre3 hKn_fl hΦn
    have hbr_z : ∀ (hz8' : -(a / 8) ≤ z.re) (hz0' : z ≠ 0) (g : Lp ℂ 2 (ouMeasure a)),
        Γ z (g - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Φ z g)) =
          frameB ha hz8' hz0' ν Pr.μ (Φ z g) := fun hz8' hz0' g => by
      rw [hΓ_eq]
      exact bracket_frame Pr ha hν1 hν2.le hz8' hz0' (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) g
    -- Bound on `‖H_hol_all z‖`
    have hH_bd : ‖H_hol_all z‖ ≤ C_hol := by
      refine ContinuousLinearMap.opNorm_le_bound _ hChol0 fun h => ?_
      rw [Prod.norm_def]
      have hΦE_h : ‖Φ z (Pr.SE.op h)‖ ≤ CE * ‖h‖ :=
        (((Φ z).comp Pr.SE.op).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right (hΦSE.trans (div_le_self hCE0 (Real.one_le_sqrt.mpr ha1))) (norm_nonneg h))
      refine max_le ?_ ?_
      · change ‖-(Φ z (Pr.SE.op h))‖ ≤ C_hol * ‖h‖
        rw [norm_neg]
        exact hΦE_h.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_hol]; linarith only [hCE0]) (norm_nonneg h))
      · change ‖((ν : ℂ)⁻¹) • Γ z (Pr.SE.op h - Pr.ME.op (Φ z (Pr.SE.op h)))‖ ≤ C_hol * ‖h‖
        rw [hbr_z hz8 hz0 (Pr.SE.op h), norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hν0]
        have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
        have hBop := ThermoBlowup.norm_frameB_le ha (by norm_num : (0 : ℝ) < 1 / 2) hz8 hzn_lo hz0
          hν1 hν2.le hμ0 (by linarith only [hμ1, ha1])
        have h21 : 9 + 6 / (1 / 2 : ℝ) = 21 := by norm_num
        rw [h21] at hBop
        have hB_h : ‖frameB ha hz8 hz0 ν Pr.μ (Φ z (Pr.SE.op h))‖ ≤ 21 * (CE * ‖h‖) :=
          ((frameB ha hz8 hz0 ν Pr.μ).le_opNorm _).trans
            (mul_le_mul hBop hΦE_h (norm_nonneg _) (by norm_num))
        calc ν⁻¹ * ‖frameB ha hz8 hz0 ν Pr.μ (Φ z (Pr.SE.op h))‖
            ≤ 2 * (21 * (CE * ‖h‖)) := mul_le_mul hνi hB_h (norm_nonneg _) zero_le_two
          _ = 42 * CE * ‖h‖ := by ring
          _ ≤ C_hol * ‖h‖ := mul_le_mul_of_nonneg_right (by dsimp only [C_hol]; linarith) (norm_nonneg h)
    -- Global row representer of `Φ z` from `lowv4_kernels_family (ρ := 1/2) (B := 3)`
    obtain ⟨_, _, _, huniq_lk, _, _, hFrow_lk, _, _⟩ := hlk_bd z hz16 hzn_lo hzn_hi
    have ha_lk : 0 < (mZero K K' β ν).2.2.2.1 := ha
    have hΦ_eq_lk : Φ z = z⁻¹ • commonProj (nullH ha_lk hν1 hν2.le hcn_lk) (hcn_lk.toH ha_lk) + H_lk.regRes z hz16 := by
      ext1 g
      exact huniq_lk g ⟨Φ z g, HΦ.mem z hzΦ g⟩ (by
        have hr := HΦ.right z hzΦ g
        refine Eq.trans ?_ hr
        congr 1; unfold commonOp; congr 1
        let M_lk : Mult := ⟨fun t => mMu K ν a y.2.2.1 - profE K K' β ν y t,
          (by rw [← hVm_Pr]; exact Pr.Vm.meas), Pr.Vm.K, Pr.Vm.K0,
          (fun x => by rw [← congrFun hVm_Pr x]; exact Pr.Vm.bound x)⟩
        have hM_eq : (M_lk.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.Vm.op :=
          mult_op_eq_of_eq M_lk Pr.Vm fun t => (congrFun hVm_Pr t).symm
        exact congrArg (fun T : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) => T (Φ z g)) hM_eq)
    have hrow_Φ : ∀ x, 0 ≤ x → ∃ k : Lp ℂ 2 (ouMeasure a), ‖k‖ ≤ C_lk * a ^ (-(3 / 4 : ℝ)) ∧
        ∀ g, conjRep ha (Φ z g) x = inner ℂ k g := fun x hx => by
      rw [hΦ_eq_lk]; exact hFrow_lk x hx
    -- `local_outer`, free Kummer ratio at `xc`, Wronskian nonvanishing
    obtain ⟨hV_out, _⟩ := hout a ha_out' b hb_cl Pr.μ ⟨hμ0, hμ_le0⟩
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
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hm2 a ha_m2' b hzb 1).2.1)
    have hL_bd : ‖z - (Pr.μ : ℂ)‖ ≤ 3 * a + 1 := by
      calc ‖z - (Pr.μ : ℂ)‖ ≤ ‖z‖ + ‖(Pr.μ : ℂ)‖ := norm_sub_le _ _
        _ ≤ 3 * a + 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]; linarith only [hzn_hi, hμ1]
    have hzhi_sq : ‖z‖ ≤ 3 * a ^ 2 := hzn_hi.trans (by nlinarith only [ha1])
    -- Local scalar bound `hloc_E` on `Icc xc x₂` via `BurnRows5c.burncompact_local_at`
    have hloc_E : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ t ∈ Icc xc x₂,
        ‖ouRep ha (Φ z (Pr.SE.op h)) t‖ ≤ CL * a * ‖h‖ := fun h t ht => by
      let η := innerC0 + Ps * (t - 1)
      have hη_eq : xof Ps innerC0 η = t := by dsimp only [η]; unfold xof; field_simp; ring
      have hη_Icc : η ∈ Icc (-(Z + 1)) (Z + 1) := by
        constructor
        · have h1 : (-(Z + 1) - innerC0) / Ps ≤ t - 1 := by dsimp only [xc] at ht; unfold xof at ht; linarith only [ht.1]
          rw [div_le_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
        · have h1 : t - 1 ≤ (Z - innerC0) / Ps := by dsimp only [x₂] at ht; unfold xof at ht; linarith only [ht.2]
          rw [le_div_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
      have hb := burncompact_local_at Pr Pr.SE ha ha400 hν1 hν2.le hμ0 hμ1 hPEc HΦ hzΦ
        (Kz := 3) (Lb := 3) (by norm_num) (by linarith only [hz8, ha]) hzhi_sq
        hPs0 hZ23 hZP3 haZ hE_hot (Real.rpow_nonneg hPs0.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * ((2 : ℝ) + 4))]))
        hcoldE zero_le_one (Real.rpow_nonneg hPs0.le _)
        (S_in := SE_in) (S_out := SE_out) (mult_split_op Pr.SE _)
        (fun u hu => by dsimp only [SE_in, multRetained]; exact ite_eq_left_iff.mpr fun h => (h ⟨hu.1, hu.2⟩).elim)
        (fun u _ => by
          dsimp only [SE_in, multRetained]; split_ifs
          · rw [zero_pow two_ne_zero, one_mul]; exact Pr.hE0 u
          · rw [one_mul]; show Real.sqrt (Pr.E u) ^ 2 ≤ Pr.E u; rw [Real.sq_sqrt (Pr.hE0 u)])
        (fun u => SE_out.bound u)
        (by positivity) hrow_Φ (by linarith only [hM₀]) hser0 hev0 hL_bd
        (by
          have hL3 : (2 + 1 : ℝ) * a + 1 = 3 * a + 1 := by ring
          have hr := hε_rob; rw [hL3] at hr; exact hr)
        hPbig hexpP h hη_Icc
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
      dsimp only [CL]; linarith only [ht1, h2nd, ha1]
    -- Local frame bound `hframe_E` on `Icc x₁ x₂` via `burnframe_frame_local_at`
    have hSEΦ_1 : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)‖ ≤ CE :=
      hSEΦ.trans (div_le_self hCE0 (Real.one_le_sqrt.mpr ha1))
    have hframe_E : ∀ (hz8' : -(a / 8) ≤ z.re) (hz0' : z ≠ 0) (h : Lp ℂ 2 (ouMeasure a)),
        frameB ha hz8' hz0' ν Pr.μ (Φ z (Pr.SE.op h)) ∈ formDomain ha ∧
        ∀ x ∈ Icc x₁ x₂, ‖ouRep ha (frameB ha hz8' hz0' ν Pr.μ (Φ z (Pr.SE.op h))) x‖ ≤
          C_fr_loc * a ^ (D_loc - 1) * ‖h‖ := fun hz8' hz0' h => by
      refine ⟨(ThermoBlowup.frameB_form_bound ha hz8' hz0' hν1 hν2.le hμ0 (by linarith only [hμ1, ha1])
        (mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩)).1, fun x hx => ?_⟩
      obtain ⟨hx_Icc, hBx⟩ := hBx_strip x hx
      have hK := fun t ht => hm3 a ha_m3' z hzb ν hνI Pr.μ ⟨hμ0, hμ1⟩ x hx_Icc t ht
      have haRec' : aRecY (3 / 2) ≤ a := by
        have hB3 : ((2 : ℝ) + 1) / 2 = 3 / 2 := by norm_num
        rw [hB3] at haRec; exact haRec
      have hat := burnframe_frame_local_at Pr Pr.SE (δ := 1 / 2) haRec' (by norm_num)
        hν1 hν2.le rfl hμ0 hμ1 hPEc hz8' hz0' hzn_lo hzn_hi hW_nz hCm3
        (fun t ht0 ht1 => (hK t ht0).1 ht1) (fun t ht1 htx => (hK t (by linarith only [ht1])).2.1 ht1 htx)
        (fun t hxt => (hK t (by linarith only [hx_Icc.1, hxt])).2.2 hxt)
        HΦ hzΦ hPs0 hx_Icc hxc_lo hxc_lt hx₁_le_xh hxh_Icc hxc1 hBx hE_lo
        (Real.rpow_nonneg hPs0.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * ((2 : ℝ) + 4))]))
        hcoldE
        (fun t ht => by
          show Real.sqrt (Pr.E t) ^ 2 ≤ Ps ^ (-(28 : ℝ))
          rw [Real.sq_sqrt (Pr.hE0 t)]
          exact (hcoldE t ht).trans (Real.rpow_le_rpow_of_exponent_le hPs1
            (by dsimp only [N_cold]; linarith only [le_max_left (40 : ℝ) (32 * ((2 : ℝ) + 4))])))
        hKn_fl hΦn hCE0 hSEΦ_1
        (fun h' => ((Pr.SE.op.comp ((Φ z).comp Pr.SE.op)).le_opNorm h').trans
          (mul_le_mul_of_nonneg_right hSEΦSE (norm_nonneg h')))
        (by positivity)
        (fun h' => ⟨fun t ht => hloc_E h' t ⟨ht.1, ht.2.trans (by
          dsimp only [xh, x₂]; unfold xof
          linarith only [div_le_div_of_nonneg_right (show 0 - innerC0 ≤ Z - innerC0 by linarith only [hZ23]) hPs0.le])⟩,
          hloc_E h' x ⟨hxc_lt.le.trans hx.1, hx.2⟩⟩)
        (by linarith only [hM₀]) hser0 hev0 hCK0 hDK0 hHnz hHrat
        (by
          have hL3 : (2 + 1 : ℝ) * a + 1 = 3 * a + 1 := by ring
          have hM3 : 1 + M₀ + 2 * a = 1 + (M₀ + 2 * a) := by ring
          have hr := hε_rob; rw [hL3, hM3] at hr; exact hr)
        (by
          have hL3 : (2 + 1 : ℝ) * a + 1 = 3 * a + 1 := by ring
          have hM3 : 1 + M₀ + 2 * a = 1 + (M₀ + 2 * a) := by ring
          have hd := hε_diff; rw [hL3, hM3] at hd; exact hd)
        hε28_exp h
      refine hat.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      -- Collapse polynomial powers of `a` into `C_fr_loc * a ^ (D_loc - 1)` (`D_loc - 1 = 7 + DK`)
      have haD1 : 1 ≤ a ^ (D_loc - 1) := Real.one_le_rpow ha1 (by dsimp only [D_loc]; linarith only [hDK0])
      have hKn_a : Kn_fl / a ≤ Kn_fl := div_le_self hKn_fl ha1
      have hCD_le : Real.sqrt (2 * (Kn_fl / a + (3 * a + a / 4 + 1) * (Kn_fl / a) ^ 2)) ≤ CD_m := by
        apply Real.sqrt_le_sqrt
        have h1 : (3 * a + a / 4 + 1) * (Kn_fl / a) ^ 2 ≤ 5 * Kn_fl ^ 2 := by
          rw [div_pow, show (3 * a + a / 4 + 1) * (Kn_fl ^ 2 / a ^ 2) =
            ((3 * a + a / 4 + 1) / a ^ 2) * Kn_fl ^ 2 by ring]
          have hq : (3 * a + a / 4 + 1) / a ^ 2 ≤ 5 := by
            rw [div_le_iff₀ (sq_pos_of_pos ha)]; nlinarith only [ha1]
          exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
        linarith only [hKn_a, h1]
      have h96 : (9 : ℝ) + 6 / (1 / 2 : ℝ) = 21 := by norm_num
      have ht1 : 2 * Real.sqrt 2 * ((9 + 6 / (1 / 2 : ℝ)) * (Kn_fl / a) +
            4 * Real.sqrt (2 * (Kn_fl / a + (3 * a + a / 4 + 1) * (Kn_fl / a) ^ 2))) ≤
          2 * Real.sqrt 2 * (21 * Kn_fl + 4 * CD_m) * a ^ (D_loc - 1) := by
        rw [h96]
        have h1 : 2 * Real.sqrt 2 * (21 * (Kn_fl / a) +
            4 * Real.sqrt (2 * (Kn_fl / a + (3 * a + a / 4 + 1) * (Kn_fl / a) ^ 2))) ≤
            2 * Real.sqrt 2 * (21 * Kn_fl + 4 * CD_m) := by gcongr
        exact h1.trans (le_mul_of_one_le_right (by positivity) haD1)
      have ha_pow6 : a ^ (2 + 4 : ℕ) * a ^ DK * a = a ^ (D_loc - 1) := by
        calc a ^ (2 + 4 : ℕ) * a ^ DK * a
            = a ^ ((2 + 4 : ℕ) : ℝ) * a ^ DK * a ^ (1 : ℝ) := by rw [Real.rpow_natCast, Real.rpow_one]
          _ = a ^ (((2 + 4 : ℕ) : ℝ) + DK + 1) := by rw [← Real.rpow_add ha0', ← Real.rpow_add ha0']
          _ = a ^ (D_loc - 1) := by congr 1; show ((2 + 4 : ℕ) : ℝ) + DK + 1 = (2 : ℝ) + 4 + DK + 2 - 1; push_cast; ring
      have ha6_le : a ^ (2 + 4 : ℕ) ≤ a ^ (2 + 4 : ℕ) * a ^ DK :=
        le_mul_of_one_le_right (pow_nonneg ha.le _) (Real.one_le_rpow ha1 hDK0)
      have ha1_le6 : (1 : ℝ) ≤ a ^ (2 + 4 : ℕ) * a ^ DK :=
        (one_le_pow₀ ha1).trans ha6_le
      have ha_le6 : a ≤ a ^ (2 + 4 : ℕ) * a ^ DK :=
        (le_self_pow₀ ha1 (by omega : 2 + 4 ≠ 0)).trans ha6_le
      have hfac1 : 1 + C_m3 * a ^ (2 + 4) * (CK * a ^ DK + 1) + 12 * C_m3 * a ≤
          (1 + C_m3 * (CK + 1) + 12 * C_m3) * (a ^ (2 + 4 : ℕ) * a ^ DK) := by
        have h_mid : C_m3 * a ^ (2 + 4) * (CK * a ^ DK + 1) ≤ C_m3 * (CK + 1) * (a ^ (2 + 4 : ℕ) * a ^ DK) := by
          have : C_m3 * a ^ (2 + 4) * (CK * a ^ DK + 1) =
              C_m3 * CK * (a ^ (2 + 4 : ℕ) * a ^ DK) + C_m3 * a ^ (2 + 4) := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_left ha6_le hCm3.le
          linarith only [this]
        have h_last : 12 * C_m3 * a ≤ 12 * C_m3 * (a ^ (2 + 4 : ℕ) * a ^ DK) :=
          mul_le_mul_of_nonneg_left ha_le6 (by positivity)
        linarith only [ha1_le6, h_mid, h_last]
      have hfac2 : CL * a + 2 * Real.sqrt 2 * (Kn_fl / a +
            Real.sqrt (2 * (Kn_fl / a + (3 * a + a / 4 + 1) * (Kn_fl / a) ^ 2))) ≤
          (CL + 2 * Real.sqrt 2 * (Kn_fl + CD_m)) * a := by
        have h1 : 2 * Real.sqrt 2 * (Kn_fl / a +
            Real.sqrt (2 * (Kn_fl / a + (3 * a + a / 4 + 1) * (Kn_fl / a) ^ 2))) ≤
            2 * Real.sqrt 2 * (Kn_fl + CD_m) * a :=
          (by gcongr : 2 * Real.sqrt 2 * (Kn_fl / a + _) ≤ 2 * Real.sqrt 2 * (Kn_fl + CD_m)).trans
            (le_mul_of_one_le_right (by positivity) ha1)
        linarith only [h1]
      have ht2 : (1 + C_m3 * a ^ (2 + 4) * (CK * a ^ DK + 1) + 12 * C_m3 * a) *
            (CL * a + 2 * Real.sqrt 2 * (Kn_fl / a +
              Real.sqrt (2 * (Kn_fl / a + (3 * a + a / 4 + 1) * (Kn_fl / a) ^ 2)))) ≤
          (1 + C_m3 * (CK + 1) + 12 * C_m3) * (CL + 2 * Real.sqrt 2 * (Kn_fl + CD_m)) * a ^ (D_loc - 1) := by
        calc _ ≤ ((1 + C_m3 * (CK + 1) + 12 * C_m3) * (a ^ (2 + 4 : ℕ) * a ^ DK)) *
              ((CL + 2 * Real.sqrt 2 * (Kn_fl + CD_m)) * a) :=
            mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
          _ = (1 + C_m3 * (CK + 1) + 12 * C_m3) * (CL + 2 * Real.sqrt 2 * (Kn_fl + CD_m)) *
              (a ^ (2 + 4 : ℕ) * a ^ DK * a) := by ring
          _ = _ := by rw [ha_pow6]
      have ht3 : Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps *
            (CE + CE * Real.sqrt (Ps ^ (-(28 : ℝ)))) ≤
          Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (2 * CE) * a ^ (D_loc - 1) := by
        have hrc0 : 0 ≤ hotRowConst := hotRowConst_pos.le
        have hsq_eq : Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps)) / Ps =
            Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (a / Real.sqrt Ps) := by
          have hrw : 200 * hotRowConst * C_m3 ^ 2 * a ^ 2 * (2 * Real.exp 2 * Ps) =
              (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (a ^ 2 * Ps) := by ring
          rw [hrw, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha0'.le]
          have hsp : Real.sqrt Ps ≠ 0 := (Real.sqrt_pos.mpr hPs0).ne'
          calc Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (a * Real.sqrt Ps) / Ps
              = Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (a * Real.sqrt Ps) /
                  (Real.sqrt Ps * Real.sqrt Ps) := by rw [Real.mul_self_sqrt hPs0.le]
            _ = Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (a / Real.sqrt Ps) := by
                  field_simp [hsp]
        rw [hsq_eq]
        have hP28 : Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ 1 :=
          Real.sqrt_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
        have ha_div : a / Real.sqrt Ps ≤ a ^ (D_loc - 1) := by
          have h1 : a / Real.sqrt Ps ≤ a := div_le_self ha.le (Real.one_le_sqrt.mpr hPs1)
          have h2 : a ≤ a ^ (D_loc - 1) := by
            calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
              _ ≤ a ^ (D_loc - 1) := Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp only [D_loc]; linarith only [hDK0])
          exact h1.trans h2
        have hce2 : CE + CE * Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ 2 * CE := by nlinarith only [hCE0, hP28]
        calc Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * (a / Real.sqrt Ps) *
              (CE + CE * Real.sqrt (Ps ^ (-(28 : ℝ))))
            ≤ Real.sqrt (200 * hotRowConst * C_m3 ^ 2 * (2 * Real.exp 2)) * a ^ (D_loc - 1) * (2 * CE) := by gcongr
          _ = _ := by ring
      dsimp only [C_fr_loc]; linarith only [ht1, ht2, ht3]
    -- Reaction sampling `‖√r B_z Φ_z √E‖ ≤ C_samp * a ^ D_loc`
    have hsamp_z : ∀ (hz8' : -(a / 8) ≤ z.re) (hz0' : z ≠ 0),
        ‖(((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((frameB ha hz8' hz0' ν Pr.μ).comp ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))))‖ ≤
          C_samp * a ^ D_loc := fun hz8' hz0' => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      simp only [ContinuousLinearMap.comp_apply]
      let V := frameB ha hz8' hz0' ν Pr.μ (Φ z (Pr.SE.op h))
      have hV_norm : ‖V‖ ≤ (21 * CE) * ‖h‖ := by
        have hBop := ThermoBlowup.norm_frameB_le ha (by norm_num : (0 : ℝ) < 1 / 2) hz8' hzn_lo hz0'
          hν1 hν2.le hμ0 (by linarith only [hμ1, ha1])
        have h21 : (9 : ℝ) + 6 / (1 / 2 : ℝ) = 21 := by norm_num
        rw [h21] at hBop
        have h1 : ‖V‖ ≤ 21 * ‖Φ z (Pr.SE.op h)‖ :=
          ((frameB ha hz8' hz0' ν Pr.μ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hBop (norm_nonneg _))
        have h2 : ‖Φ z (Pr.SE.op h)‖ ≤ CE * ‖h‖ :=
          (((Φ z).comp Pr.SE.op).le_opNorm h).trans
            (mul_le_mul_of_nonneg_right (hΦSE.trans (div_le_self hCE0 (Real.one_le_sqrt.mpr ha1))) (norm_nonneg h))
        exact h1.trans (by nlinarith only [h2])
      have hsat := burnlow_sample_at Pr ha hν0 (hframe_E hz8' hz0' h).1 (norm_nonneg h)
        (hframe_E hz8' hz0' h).2 hV_norm hr_out hmass_int hmass_eq
      have hmass_le : 2 * a * hermC a 0 ^ 2 ≤ 4 * a ^ 2 := by
        have h1 := two_mul_a_hermC_zero_sq_le ha
        have h2 : Real.sqrt a ≤ a ^ 2 := by
          have hs : Real.sqrt a ≤ a := (Real.sqrt_le_left ha.le).mpr (by nlinarith only [ha1])
          nlinarith only [hs, ha1]
        linarith only [h1, h2]
      refine hsat.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      have haD2 : a ^ 2 * (a ^ (D_loc - 1)) ^ 2 = (a ^ D_loc) ^ 2 := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_natCast (a ^ (D_loc - 1)) 2, ← Real.rpow_mul ha.le,
          ← Real.rpow_add ha, ← Real.rpow_natCast (a ^ D_loc) 2, ← Real.rpow_mul ha.le]
        congr 1; push_cast; ring
      have haD_ge1 : 1 ≤ (a ^ D_loc) ^ 2 := one_le_pow₀ (Real.one_le_rpow ha1 hDloc0)
      have hsq_le : 2 * a * hermC a 0 ^ 2 * (C_fr_loc * a ^ (D_loc - 1)) ^ 2 + (21 * CE) ^ 2 ≤
          (4 * C_fr_loc ^ 2 + (21 * CE) ^ 2) * (a ^ D_loc) ^ 2 := by
        have h1 : 2 * a * hermC a 0 ^ 2 * (C_fr_loc * a ^ (D_loc - 1)) ^ 2 ≤ 4 * C_fr_loc ^ 2 * (a ^ D_loc) ^ 2 := by
          calc _ ≤ (4 * a ^ 2) * (C_fr_loc * a ^ (D_loc - 1)) ^ 2 :=
                mul_le_mul_of_nonneg_right hmass_le (sq_nonneg _)
            _ = 4 * C_fr_loc ^ 2 * (a ^ 2 * (a ^ (D_loc - 1)) ^ 2) := by rw [mul_pow]; ring
            _ = 4 * C_fr_loc ^ 2 * (a ^ D_loc) ^ 2 := by rw [haD2]
        have h2 : (21 * CE) ^ 2 ≤ (21 * CE) ^ 2 * (a ^ D_loc) ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg _) haD_ge1
        linarith only [h1, h2]
      rw [mul_comm ((C_fr_loc * a ^ (D_loc - 1)) ^ 2)]
      calc Real.sqrt (2 * a * hermC a 0 ^ 2 * (C_fr_loc * a ^ (D_loc - 1)) ^ 2 + (21 * CE) ^ 2)
          ≤ Real.sqrt ((4 * C_fr_loc ^ 2 + (21 * CE) ^ 2) * (a ^ D_loc) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = C_samp * a ^ D_loc := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg ha.le _)]
    exact ⟨hzΓ, hzΦ, hH_bd, fun hz8' hz0' => ⟨hbr_z hz8' hz0', hsamp_z hz8' hz0'⟩, hΦr_op, hKr_op⟩
  -- Now assemble the conclusion for `j = 0, 1`
  refine ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb, hc_prof, fun j => ?_⟩
  let lam_fr : Fin 2 → ℝ := ![Canon.lam1 K K' ν β, Canon.lam2 K K' ν β]
  let P_fr : Fin 2 → H2 a →L[ℂ] H2 a :=
    ![Canon.riesz1 K K' ν β hν1 hν2.le ha, Canon.riesz2 K K' ν β hν1 hν2.le ha]
  let Rown_fr : Fin 2 → H2 a →L[ℂ] H2 a :=
    ![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha]
  have hlam1_bds_all : 31 * a / 32 < Canon.lam1 K K' ν β ∧ Canon.lam1 K K' ν β < 33 * a / 32 := by
    rw [Real.dist_eq] at hdist_lam1
    have h1 : |Canon.lam1 K K' ν β - a| / a < 1 / 32 := by
      have hdiv : |Canon.lam1 K K' ν β - a| / a = |Canon.lam1 K K' ν β / a - 1| := by
        calc |Canon.lam1 K K' ν β - a| / a
            = |Canon.lam1 K K' ν β - a| / |a| := by rw [abs_of_pos ha0']
          _ = |(Canon.lam1 K K' ν β - a) / a| := (abs_div _ _).symm
          _ = |Canon.lam1 K K' ν β / a - 1| := by congr 1; field_simp [ha0'.ne']
      rw [hdiv]; exact hdist_lam1
    rw [div_lt_iff₀ ha0'] at h1
    have := abs_lt.mp h1; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hlam2_bds_all : 63 * a / 32 < Canon.lam2 K K' ν β ∧ Canon.lam2 K K' ν β < 65 * a / 32 := by
    rw [Real.dist_eq] at hdist_lam2
    have h1 : |Canon.lam2 K K' ν β - 2 * a| / a < 1 / 32 := by
      have hdiv : |Canon.lam2 K K' ν β - 2 * a| / a = |Canon.lam2 K K' ν β / a - 2| := by
        calc |Canon.lam2 K K' ν β - 2 * a| / a
            = |Canon.lam2 K K' ν β - 2 * a| / |a| := by rw [abs_of_pos ha0']
          _ = |(Canon.lam2 K K' ν β - 2 * a) / a| := (abs_div _ _).symm
          _ = |Canon.lam2 K K' ν β / a - 2| := by congr 1; field_simp [ha0'.ne']
      rw [hdiv]; exact hdist_lam2
    rw [div_lt_iff₀ ha0'] at h1
    have := abs_lt.mp h1; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hlam_close : |lam_fr j - ((j.1 + 1 : ℝ) * a)| < a / 32 := by
    fin_cases j
    · change |Canon.lam1 K K' ν β - (0 + 1 : ℝ) * a| < a / 32
      rw [abs_lt]; constructor <;> linarith only [hlam1_bds_all.1, hlam1_bds_all.2]
    · change |Canon.lam2 K K' ν β - (1 + 1 : ℝ) * a| < a / 32
      rw [abs_lt]; constructor <;> linarith only [hlam2_bds_all.1, hlam2_bds_all.2]
  have hlam_bds : ((j.1 + 1 : ℝ) - 1 / 32) * a < lam_fr j ∧ lam_fr j < ((j.1 + 1 : ℝ) + 1 / 32) * a := by
    have := abs_lt.mp hlam_close; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  -- Every `z ∈ closedBall (lam_fr j) r_fr` has `z / (2a) ∈ frameKb` and avoids all other 4 eigenvalues
  have hcb_frameKb : ∀ z ∈ closedBall (lam_fr j : ℂ) r_fr, z / (2 * (a : ℂ)) ∈ frameKb := fun z hz => by
    have hzd : ‖z - (lam_fr j : ℂ)‖ ≤ r_fr := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm _).trans hzd)).1
    rw [Complex.sub_re, Complex.ofReal_re] at hre_diff
    have hj_ge1 : (1 : ℝ) ≤ (j.1 + 1 : ℝ) := by fin_cases j <;> norm_num
    have hj_le2 : (j.1 + 1 : ℝ) ≤ 2 := by fin_cases j <;> norm_num
    have hzre_lo : a / 2 ≤ z.re := by dsimp only [r_fr] at hre_diff; nlinarith only [hre_diff, hlam_bds.1, hj_ge1, ha]
    have hzn_hi : ‖z‖ ≤ 3 * a := by
      have hlam_pos : 0 ≤ lam_fr j := by nlinarith only [hlam_bds.1, hj_ge1, ha]
      calc ‖z‖ ≤ ‖z - (lam_fr j : ℂ)‖ + ‖(lam_fr j : ℂ)‖ := by simpa only [sub_add_cancel] using norm_add_le (z - (lam_fr j : ℂ)) (lam_fr j : ℂ)
        _ ≤ r_fr + lam_fr j := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam_pos]; linarith only [hzd]
        _ ≤ 3 * a := by dsimp only [r_fr]; nlinarith only [hlam_bds.2, hj_le2, ha]
    constructor
    · rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
        le_div_iff₀ (mul_pos two_pos ha)]; linarith only [hzre_lo]
    · rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        div_le_iff₀ (mul_pos two_pos ha)]; linarith only [hzn_hi]
  -- Uniqueness of `lam_fr j` in `closedBall (lam_fr j) r_fr`
  have hdisc_nonEig : ∀ z : ℂ, dist z (lam_fr j : ℂ) ≤ r_fr → z ≠ (lam_fr j : ℂ) → z ∈ nonEig L := by
    intro z hzd hzne
    have hzb := hcb_frameKb z (mem_closedBall.mpr hzd)
    have hzre_lo : a / 2 ≤ z.re := by
      have := hzb.1
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
        le_div_iff₀ (mul_pos two_pos ha)] at this; linarith only [this]
    have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - (lam_fr j : ℂ))).trans (by simpa only [dist_eq_norm] using hzd))
    rw [Complex.sub_re, Complex.ofReal_re] at hre_diff
    by_contra hnot
    have hlam1_bds := hlam1_bds_all
    have hlam2_bds := hlam2_bds_all
    -- Also `Canon.lamF > 3 * a` (since `2a < lam2 < lamF`, wait: use `z ∈ nonEig L` directly from `hres_bd`? No, check `lamF`!)
    -- Actually on `closedBall (lam_fr j) r_fr`, `lamF` could only be there if `lamF ≤ 3a` — let's check `lamF ≥ 2a²`?
    -- Wait: we ALSO have `hlow_off` / `lowv4_theorem_family`: `b ∈ frameKb` has ONLY ONE singularity in `B(1/2, 1/16)` and ONE in `B(1, 1/16)` and NONE ELSEWHERE!
    -- Even better: `z = lamS` impossible (`z.re ≥ a/2 > 0 > lamS`), `z = lamA` impossible (`lamA ≤ 1 < a/2`),
    -- `z = lam1/lam2` (other one) impossible by `r_fr = 3a/16`, and `z = lamF` impossible because `hlow_fam` says
    -- ANY `b ∈ lowAnnulus (1/4) 2` with `b ∉ ball 1 (1/16) ∪ ball (1/2) (1/16)` has `IsUnit (1 - S_z)`, while
    -- `lamF` is NOT in `ball 1 (1/16) ∪ ball (1/2) (1/16)` (Wait: `lamF > lam2` and `lamF` is a pole of `R`, wait:
    -- `hlow_fam` says `∃! b ∈ ball 1 (1/16)` with `¬IsUnit`, which is ALREADY `lam2 / (2a)`!!)!
    -- SO `lamF / (2a)` CANNOT BE IN `lowAnnulus (1/4) 2`, hence `‖lamF / (2a)‖ ≥ 2`, i.e. `lamF ≥ 4a`!!
    -- Let's prove `lamF > 3 * a` in 4 lines from `hlow_fam` (or just check `z = lamF` directly)!
    rcases (hexh z (by linarith only [hzre_lo, ha])).mp hnot with rfl | rfl | rfl | rfl | rfl
    · rw [Complex.ofReal_re] at hzre_lo; linarith only [hzre_lo, hS_neg, ha]
    · rw [Complex.ofReal_re] at hzre_lo; linarith only [hzre_lo, (abs_le.mp hlamA_le1).2, ha800]
    · fin_cases j
      · exact hzne rfl
      · change -r_fr ≤ (Canon.lam1 K K' ν β : ℂ).re - Canon.lam2 K K' ν β ∧ _ at hre_diff
        rw [Complex.ofReal_re] at hre_diff; dsimp only [r_fr] at hre_diff
        linarith only [hre_diff.1, hlam1_bds.2, hlam2_bds.1, ha0']
    · fin_cases j
      · change _ ∧ (Canon.lam2 K K' ν β : ℂ).re - Canon.lam1 K K' ν β ≤ r_fr at hre_diff
        rw [Complex.ofReal_re] at hre_diff; dsimp only [r_fr] at hre_diff
        linarith only [hre_diff.2, hlam1_bds.2, hlam2_bds.1, ha0']
      · exact hzne rfl
    · exfalso
      have hlamF_pos : 0 < Canon.lamF K K' ν β := by linarith only [hA_pos, hA1, h12, h2F]
      have hlamF_le : Canon.lamF K K' ν β ≤ 3 * a := by
        have h1 := hzb.2
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hlamF_pos,
          div_le_iff₀ (mul_pos two_pos ha)] at h1
        linarith only [h1]
      nlinarith only [h2a2_lamF, hlamF_le, ha800]
  have hr_fr_pos : 0 < r_fr := by dsimp only [r_fr]; positivity
  have hSp_fr : sphere (lam_fr j : ℂ) r_fr ⊆ nonEig L := fun ζ hζ =>
    hdisc_nonEig ζ (mem_sphere.mp hζ).le (fun h0 => by
      have := mem_sphere.mp hζ; rw [h0, dist_self] at this; linarith only [hr_fr_pos, this])
  -- Circle independence of `P_fr j` and `Rown_fr j` via `ActualK6a.rown_spec_and_unique`
  have hc_indep :
      P_fr j = rieszP R (lam_fr j : ℂ) r_fr ∧
      Rown_fr j = -cauchyRes R (lam_fr j : ℂ) r_fr (lam_fr j : ℂ) ∧
      Module.finrank ℂ (LinearMap.range (P_fr j : H2 a →ₗ[ℂ] H2 a)) = 1 := by
    have hlam1_bds := hlam1_bds_all
    have hlam2_bds := hlam2_bds_all
    have hrun : ∀ (c0 : ℂ) (lam0 : ℝ) (hSp0 : sphere c0 (a / 8) ⊆ nonEig L)
        (hrk0 : Module.finrank ℂ (LinearMap.range (rieszP R c0 (a / 8) : H2 a →ₗ[ℂ] H2 a)) = 1)
        (hin0 : dist (lam0 : ℂ) c0 < a / 8)
        (honly0 : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (u : H2 a) ≠ 0 → L u = μ • (u : H2 a) → dist μ c0 < a / 8 → μ = (lam0 : ℂ))
        (hSp' : sphere (lam0 : ℂ) r_fr ⊆ nonEig L)
        (hdisc' : ∀ z : ℂ, dist z (lam0 : ℂ) ≤ r_fr → z ≠ (lam0 : ℂ) → z ∈ nonEig L),
        rieszP R c0 (a / 8) = rieszP R (lam0 : ℂ) r_fr ∧
        -cauchyRes R c0 (a / 8) (lam0 : ℂ) = -cauchyRes R (lam0 : ℂ) r_fr (lam0 : ℂ) := by
      intro c0 lam0 hSp0 hrk0 hin0 honly0 hSp' hdisc'
      have hnt : Nontrivial (LinearMap.range (rieszP R c0 (a / 8) : H2 a →ₗ[ℂ] H2 a)) :=
        Module.nontrivial_of_finrank_eq_succ hrk0
      obtain ⟨⟨v, ⟨g, hg⟩⟩, hv0⟩ := exists_ne (0 : LinearMap.range (rieszP R c0 (a / 8) : H2 a →ₗ[ℂ] H2 a))
      have hPg_ne : rieszP R c0 (a / 8) g ≠ 0 := fun h0 => hv0 (Subtype.ext (hg.symm.trans h0))
      obtain ⟨hD, hL⟩ := (rieszP_eigen_range HR hRopen hRd hcpt (by positivity) hSp0 hrk0 honly0 g
        (hSp0 (circleMap_mem_sphere c0 (by positivity) 0))).1
      have hci := (rown_spec_and_unique HR hRopen hRd hcpt (by positivity) hSp0 hrk0 hin0 honly0
        hPg_ne hL).2.2.2.2.2 r_fr hr_fr_pos hSp' hdisc'
      exact ⟨hci.1.symm, hci.2.symm⟩
    fin_cases j
    · dsimp only [lam_fr, P_fr, Rown_fr, Matrix.cons_val_zero]
      have honly1 : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (u : H2 a) ≠ 0 → L u = μ • (u : H2 a) → dist μ (a : ℂ) < a / 8 → μ = (Canon.lam1 K K' ν β : ℂ) := by
        intro u μ hu_ne hu_eig hμd
        have hre := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (μ - (a : ℂ))) (by simpa [dist_eq_norm] using hμd))
        rw [Complex.sub_re, Complex.ofReal_re] at hre
        have hnot : μ ∉ nonEig L := fun hm => hu_ne (hm u hu_eig)
        rcases (hexh μ (by linarith only [hre.1, ha800])).mp hnot with rfl | rfl | rfl | rfl | rfl
        · exfalso; rw [Complex.ofReal_re] at hre; linarith only [hre.1, hS_neg, ha800]
        · exfalso; rw [Complex.ofReal_re] at hre; linarith only [hre.1, (abs_le.mp hlamA_le1).2, ha800]
        · rfl
        · exfalso; rw [Complex.ofReal_re] at hre; linarith only [hre.2, hlam2_bds.1, ha800]
        · exfalso; rw [Complex.ofReal_re] at hre; nlinarith only [hre.2, h2a2_lamF, ha800]
      obtain ⟨h1, h2⟩ := hrun (a : ℂ) (Canon.lam1 K K' ν β) hSp1_orig hrk1_orig hd1_orig honly1 hSp_fr hdisc_nonEig
      exact ⟨h1, h2, hrk1_orig⟩
    · dsimp only [lam_fr, P_fr, Rown_fr, Matrix.cons_val_one, Matrix.cons_val_zero]
      have honly2 : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (u : H2 a) ≠ 0 → L u = μ • (u : H2 a) → dist μ (2 * (a : ℂ)) < a / 8 → μ = (Canon.lam2 K K' ν β : ℂ) := by
        intro u μ hu_ne hu_eig hμd
        have hre := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (μ - 2 * (a : ℂ))) (by simpa [dist_eq_norm] using hμd))
        rw [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
        have hnot : μ ∉ nonEig L := fun hm => hu_ne (hm u hu_eig)
        rcases (hexh μ (by linarith only [hre.1, ha800])).mp hnot with rfl | rfl | rfl | rfl | rfl
        · exfalso; rw [Complex.ofReal_re] at hre; linarith only [hre.1, hS_neg, ha800]
        · exfalso; rw [Complex.ofReal_re] at hre; linarith only [hre.1, (abs_le.mp hlamA_le1).2, ha800]
        · exfalso; rw [Complex.ofReal_re] at hre; linarith only [hre.1, hlam1_bds.2, ha800]
        · rfl
        · exfalso; rw [Complex.ofReal_re] at hre; nlinarith only [hre.2, h2a2_lamF, ha800]
      obtain ⟨h1, h2⟩ := hrun (2 * (a : ℂ)) (Canon.lam2 K K' ν β) hSp2_orig hrk2_orig hd2_orig honly2 hSp_fr hdisc_nonEig
      exact ⟨h1, h2, hrk2_orig⟩
  -- Projection norm bound `‖P_fr j‖ ≤ N`
  have hP_bd : ‖P_fr j‖ ≤ N := by
    have h1 : ‖P_fr j‖ ≤ KN_5 * (a + 1) ^ DN_5 := by
      fin_cases j
      · change ‖Canon.riesz1 K K' ν β hν1 hν2.le ha‖ ≤ KN_5 * (a + 1) ^ DN_5
        linarith only [hsum_P, norm_nonneg (Canon.rieszS K K' ν β hν1 hν2.le ha),
          norm_nonneg (Canon.rieszA K K' ν β hν1 hν2.le ha),
          norm_nonneg (Canon.riesz2 K K' ν β hν1 hν2.le ha)]
      · change ‖Canon.riesz2 K K' ν β hν1 hν2.le ha‖ ≤ KN_5 * (a + 1) ^ DN_5
        linarith only [hsum_P, norm_nonneg (Canon.rieszS K K' ν β hν1 hν2.le ha),
          norm_nonneg (Canon.rieszA K K' ν β hν1 hν2.le ha),
          norm_nonneg (Canon.riesz1 K K' ν β hν1 hν2.le ha)]
    have hC : KN_5 ≤ C_fr :=
      (((le_max_left KN_5 KR_res).trans (le_max_left _ _)).trans (le_max_left _ _))
    have hD : (DN_5 : ℝ) ≤ D_fr := (le_max_left (DN_5 : ℝ) DR_res).trans (le_max_left _ _)
    calc ‖P_fr j‖ ≤ KN_5 * (a + 1) ^ (DN_5 : ℝ) := by rwa [Real.rpow_natCast]
      _ ≤ C_fr * (a + 1) ^ D_fr :=
          mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le ha1_add hD) (by positivity) (by positivity)
  -- Helper: on `sphere (lam_fr j : ℂ) r_fr`, `b = ζ / (2a)` stays `≥ 1/16` away from both `1/2` and `1`
  have hb_far : ∀ ζ ∈ sphere (lam_fr j : ℂ) r_fr,
      1 / 16 ≤ ‖ζ / (2 * (a : ℂ)) - 1 / 2‖ ∧ 1 / 16 ≤ ‖ζ / (2 * (a : ℂ)) - 1‖ := by
    intro ζ hζ
    have hζr : ‖ζ - (lam_fr j : ℂ)‖ = r_fr := by simpa only [mem_sphere, dist_eq_norm] using hζ
    have hsep : ∀ k : ℕ, k = 1 ∨ k = 2 → (5 / 32 : ℝ) * a ≤ ‖ζ - ((k : ℝ) * a : ℂ)‖ := by
      intro k hk
      have hlam_eq : |lam_fr j - (j.1 + 1 : ℝ) * a| < a / 32 := hlam_close
      by_cases hjk : (k : ℝ) = (j.1 + 1 : ℝ)
      · rw [hjk]
        have htri := norm_sub_norm_le (ζ - (lam_fr j : ℂ)) (((j.1 + 1 : ℝ) * a : ℂ) - (lam_fr j : ℂ))
        have hsub : (ζ - (lam_fr j : ℂ)) - (((j.1 + 1 : ℝ) * a : ℂ) - (lam_fr j : ℂ)) =
            ζ - ((j.1 + 1 : ℝ) * a : ℂ) := by ring
        rw [hsub, hζr] at htri
        have hdiff : ‖(((j.1 + 1 : ℝ) * a : ℂ) - (lam_fr j : ℂ))‖ < a / 32 := by
          rw [show (((j.1 + 1 : ℝ) * a : ℂ) - (lam_fr j : ℂ)) =
            (((j.1 + 1 : ℝ) * a - lam_fr j : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact hlam_eq
        dsimp only [r_fr] at htri; linarith only [htri, hdiff, ha]
      · have hgap : a ≤ |(j.1 + 1 : ℝ) * a - (k : ℝ) * a| := by
          rcases hk with rfl | rfl <;> fin_cases j <;> simp at hjk ⊢
          · rw [show (1 + 1 : ℝ) * a - a = a by ring, abs_of_pos ha0']
          · rw [show a - 2 * a = -a by ring, abs_neg, abs_of_pos ha0']
          · exact absurd (by norm_num) hjk
        have htri1 : ‖((lam_fr j : ℂ) - ((k : ℝ) * a : ℂ))‖ ≥ (31 / 32 : ℝ) * a := by
          have h1 : ‖((lam_fr j : ℂ) - ((k : ℝ) * a : ℂ))‖ = |lam_fr j - (k : ℝ) * a| := by
            rw [show (lam_fr j : ℂ) - ((k : ℝ) * a : ℂ) = ((lam_fr j - (k : ℝ) * a : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs]
          rw [h1]
          have h2 := abs_sub_abs_le_abs_sub ((j.1 + 1 : ℝ) * a - (k : ℝ) * a) ((j.1 + 1 : ℝ) * a - lam_fr j)
          rw [show (j.1 + 1 : ℝ) * a - (k : ℝ) * a - ((j.1 + 1 : ℝ) * a - lam_fr j) =
            lam_fr j - (k : ℝ) * a by ring, abs_sub_comm ((j.1 + 1 : ℝ) * a) (lam_fr j)] at h2
          linarith only [hgap, hlam_eq, h2]
        have htri2 := norm_sub_norm_le ((lam_fr j : ℂ) - ((k : ℝ) * a : ℂ)) ((lam_fr j : ℂ) - ζ)
        have hsub2 : ((lam_fr j : ℂ) - ((k : ℝ) * a : ℂ)) - ((lam_fr j : ℂ) - ζ) =
            ζ - ((k : ℝ) * a : ℂ) := by ring
        rw [hsub2, norm_sub_rev (lam_fr j : ℂ) ζ, hζr] at htri2
        dsimp only [r_fr] at htri2; linarith only [htri1, htri2, ha]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    constructor
    · have h1 := hsep 1 (Or.inl rfl)
      have heq : ζ / (2 * (a : ℂ)) - 1 / 2 = (ζ - (((1 : ℕ) : ℝ) * a : ℂ)) / (2 * (a : ℂ)) := by
        push_cast; field_simp [haC]
      rw [heq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0',
        le_div_iff₀ (mul_pos two_pos ha0')]
      linarith only [h1, ha0']
    · have h2 := hsep 2 (Or.inr rfl)
      have heq : ζ / (2 * (a : ℂ)) - 1 = (ζ - (((2 : ℕ) : ℝ) * a : ℂ)) / (2 * (a : ℂ)) := by
        push_cast; field_simp [haC]
      rw [heq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0',
        le_div_iff₀ (mul_pos two_pos ha0')]
      linarith only [h2, ha0']
  -- Resolvent norm bound `‖R ζ‖ ≤ N` on `sphere (lam_fr j : ℂ) r_fr`
  have hR_bd : ∀ ζ ∈ sphere (lam_fr j : ℂ) r_fr, ‖R ζ‖ ≤ N := by
    intro ζ hζ
    let b : ℂ := ζ / (2 * (a : ℂ))
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have h2ab : 2 * (a : ℂ) * b = ζ := by dsimp only [b]; field_simp [haC]
    have h2ab' : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b = ζ := h2ab
    have hzb : b ∈ frameKb := hcb_frameKb ζ (sphere_subset_closedBall hζ)
    have hb_ann : b ∈ lowAnnulus (1 / 4) 2 := frameKb_subset_lowAnnulus hzb
    obtain ⟨hfar1, hfar2⟩ := hb_far ζ hζ
    obtain ⟨hzL, hRres_n⟩ := hres_bd b hb_ann (by norm_num; exact hfar1) (by norm_num; exact hfar2)
    rw [h2ab'] at hzL hRres_n
    have hReq : R_res ζ = R ζ := Canon.res_eq_of_isResolventOn hν1 hν2.le ha HR_res hzL hzL
    rw [hReq] at hRres_n
    have hC : KR_res ≤ C_fr :=
      (((le_max_right KN_5 KR_res).trans (le_max_left _ _)).trans (le_max_left _ _))
    have hD : DR_res ≤ D_fr := (le_max_right (DN_5 : ℝ) DR_res).trans (le_max_left _ _)
    have ha_pow : a ^ DR_res ≤ (a + 1) ^ D_fr :=
      (Real.rpow_le_rpow ha.le (by linarith only) hDR_res).trans
        (Real.rpow_le_rpow_of_exponent_le ha1_add hD)
    exact hRres_n.trans (mul_le_mul hC ha_pow (Real.rpow_nonneg ha.le _) (by positivity))
  -- Burning decomposition `H_hol` and `B_sing` on `sphere (lam_fr j : ℂ) r_fr`
  let B_sing : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] H2 a := fun ζ => (R ζ).comp Cr - H_hol_all ζ
  have hH_sub : closedBall (lam_fr j : ℂ) r_fr ⊆
      nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun ζ hζ =>
    let h := hframe_pt ζ (hcb_frameKb ζ hζ)
    ⟨h.1, h.2.1⟩
  have hH_DC : DiffContOnCl ℂ H_hol_all (ball (lam_fr j : ℂ) r_fr) := by
    refine ⟨hH_hol_diff.mono (ball_subset_closedBall.trans hH_sub), ?_⟩
    rw [closure_ball (lam_fr j : ℂ) hr_fr_pos.ne']
    exact hH_hol_diff.continuousOn.mono hH_sub
  have hH_N : ∀ ζ ∈ closedBall (lam_fr j : ℂ) r_fr, ‖H_hol_all ζ‖ ≤ N := fun ζ hζ => by
    have h1 := (hframe_pt ζ (hcb_frameKb ζ hζ)).2.2.1
    have hC : C_hol ≤ C_fr :=
      (((le_max_left C_hol C_sing).trans (le_max_right _ _)).trans (le_max_left _ _))
    exact h1.trans (hC.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ha1_add hDfr0)))
  have hRcomp_cont : ContinuousOn (fun ζ => (R ζ).comp Cr) (sphere (lam_fr j : ℂ) r_fr) :=
    ((ContinuousLinearMap.compL ℂ (Lp ℂ 2 (ouMeasure a)) (H2 a) (H2 a)).flip Cr).continuous.comp_continuousOn
      (hRd.continuousOn.mono hSp_fr)
  have hB_int : CircleIntegrable B_sing (lam_fr j : ℂ) r_fr :=
    (hRcomp_cont.sub (hH_hol_diff.continuousOn.mono (sphere_subset_closedBall.trans hH_sub))).circleIntegrable
      hr_fr_pos.le
  have hB_bd : ∀ ζ ∈ sphere (lam_fr j : ℂ) r_fr, ‖B_sing ζ‖ ≤ N / Real.sqrt Ps := by
    intro ζ hζ
    let b : ℂ := ζ / (2 * (a : ℂ))
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have h2ab : 2 * (a : ℂ) * b = ζ := by dsimp only [b]; field_simp [haC]
    have h2ab' : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b = ζ := h2ab
    have hzb : b ∈ frameKb := hcb_frameKb ζ (sphere_subset_closedBall hζ)
    have hb_ann : b ∈ lowAnnulus (1 / 4) 2 := frameKb_subset_lowAnnulus hzb
    obtain ⟨hfar1, hfar2⟩ := hb_far ζ hζ
    have hb_notin : b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) := by
      rintro (h1 | h2)
      · rw [mem_ball, dist_eq_norm] at h1; linarith only [h1, hfar2]
      · rw [mem_ball, dist_eq_norm] at h2; linarith only [h2, hfar1]
    obtain ⟨hzΓ, hzΦ, _, hbr_samp, hΦr_op, hKr_op⟩ := hframe_pt ζ hzb
    have hzre_lo : a / 2 ≤ ζ.re := by
      have := hzb.1
      dsimp only [b] at this
      rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
        le_div_iff₀ (mul_pos two_pos ha0')] at this; linarith only [this]
    have hz8 : -(a / 8) ≤ ζ.re := by linarith only [hzre_lo, ha0']
    have hz0 : ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hzre_lo.trans (Complex.re_le_norm ζ)))
    obtain ⟨hbr_ζ, hsamp_ζ⟩ := hbr_samp hz8 hz0
    obtain ⟨hu_low, hW_low⟩ := hlow_off b hb_ann hb_notin
    have hΓ_low_eq : Γ_low ζ = Γ ζ := HΓ_low.eq_of_isResolventOn HΓ hzΓ
    have hΦ_low_eq : Φ_low ζ = Φ ζ := HΦ_low.eq_of_isResolventOn HΦ hzΦ
    have hschur_eq : ∀ h : 0 < ν,
        schurOp (Pr_low.Sr h) Pr_low.ME (Γ_low ζ) (Φ_low ζ) =
        schurOp (Pr.Sr hν0) Pr.ME (Γ ζ) (Φ ζ) := fun h => by
      unfold schurOp; rw [hSr_low h, hME_low, hΓ_low_eq, hΦ_low_eq]; rfl
    rw [h2ab', hschur_eq _] at hu_low hW_low
    set W := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ ζ) (Φ ζ))
    have hW_bd : ‖W‖ ≤ Kc_low * a ^ 2 := hW_low
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by positivity) (Real.sqrt_nonneg Ps)) fun h => ?_
    obtain ⟨hR1, hR2⟩ := burning_elim_eq Pr ha hν1 hν2.le hν0 hz8 hz0 HΓ HΦ HR hzΓ hzΦ (hSp_fr hζ)
      hu_low hbr_ζ h
    let Y := Φ ζ (Pr.SE.op h)
    let p := ((ν : ℂ)⁻¹) • W ((Pr.Sr hν0).op (frameB ha hz8 hz0 ν Pr.μ Y))
    have hB1 : (B_sing ζ h).1 = -((ν : ℂ) • Φ ζ ((Pr.Sr hν0).op p)) := by
      change (R ζ (Cr h)).1 - (-(Φ ζ (Pr.SE.op h))) = _
      rw [hCr_eq, hR1]; abel
    have hB2 : (B_sing ζ h).2 =
        Γ ζ ((Pr.Sr hν0).op p - Pr.ME.op (Φ ζ ((Pr.Sr hν0).op p))) := by
      change (R ζ (Cr h)).2 - ((ν : ℂ)⁻¹ • Γ ζ (Pr.SE.op h - Pr.ME.op (Φ ζ (Pr.SE.op h)))) = _
      rw [hCr_eq, hR2, hbr_ζ (Pr.SE.op h), hbr_ζ ((Pr.Sr hν0).op p)]; abel
    have hp_norm : ‖p‖ ≤ (2 * Kc_low * C_samp) * a ^ (D_loc + 2) * ‖h‖ := by
      have hνi : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0, inv_le_comm₀ hν0 two_pos]
        linarith only [hν1]
      have hsamp_h : ‖(Pr.Sr hν0).op (frameB ha hz8 hz0 ν Pr.μ Y)‖ ≤ C_samp * a ^ D_loc * ‖h‖ :=
        ((((Pr.Sr hν0).op).comp ((frameB ha hz8 hz0 ν Pr.μ).comp ((Φ ζ).comp Pr.SE.op))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hsamp_ζ (norm_nonneg h))
      have hWh : ‖W ((Pr.Sr hν0).op (frameB ha hz8 hz0 ν Pr.μ Y))‖ ≤
          (Kc_low * a ^ 2) * (C_samp * a ^ D_loc * ‖h‖) :=
        (W.le_opNorm _).trans (mul_le_mul hW_bd hsamp_h (norm_nonneg _) (by positivity))
      calc ‖p‖ = ‖((ν : ℂ)⁻¹)‖ * ‖W ((Pr.Sr hν0).op (frameB ha hz8 hz0 ν Pr.μ Y))‖ := norm_smul _ _
        _ ≤ 2 * ((Kc_low * a ^ 2) * (C_samp * a ^ D_loc * ‖h‖)) :=
            mul_le_mul hνi hWh (norm_nonneg _) zero_le_two
        _ = (2 * Kc_low * C_samp) * (a ^ D_loc * a ^ (2 : ℝ)) * ‖h‖ := by
            rw [show a ^ (2 : ℝ) = a ^ 2 by norm_cast]; ring
        _ = (2 * Kc_low * C_samp) * a ^ (D_loc + 2) * ‖h‖ := by rw [← Real.rpow_add ha]
    have ha_sing : C_sing * a ^ (Dc_fl + D_loc + 2) ≤ N := by
      have hC : C_sing ≤ C_fr :=
        (((le_max_right C_hol C_sing).trans (le_max_right _ _)).trans (le_max_left _ _))
      have hD : Dc_fl + D_loc + 2 ≤ D_fr :=
        le_trans (by linarith only) (le_max_right (max (DN_5 : ℝ) DR_res) (Dc_fl + 2 + D_loc + 2))
      have ha_pow : a ^ (Dc_fl + D_loc + 2) ≤ (a + 1) ^ D_fr :=
        (Real.rpow_le_rpow ha.le (by linarith only) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le ha1_add hD)
      exact mul_le_mul hC ha_pow (Real.rpow_nonneg ha.le _) (by positivity)
    have hpow_comb : a ^ Dc_fl * a ^ (D_loc + 2) = a ^ (Dc_fl + D_loc + 2) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [hB1, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      have h1 : ‖Φ ζ ((Pr.Sr hν0).op p)‖ ≤ (Kc_fl * a ^ Dc_fl / Real.sqrt Ps) * ‖p‖ :=
        (((Φ ζ).comp (Pr.Sr hν0).op).le_opNorm p).trans (mul_le_mul_of_nonneg_right hΦr_op (norm_nonneg p))
      calc ν * ‖Φ ζ ((Pr.Sr hν0).op p)‖
          ≤ 1 * ((Kc_fl * a ^ Dc_fl / Real.sqrt Ps) * ((2 * Kc_low * C_samp) * a ^ (D_loc + 2) * ‖h‖)) :=
            mul_le_mul hν2.le (h1.trans (mul_le_mul_of_nonneg_left hp_norm (by positivity)))
              (norm_nonneg _) zero_le_one
        _ = (Kc_fl * (2 * Kc_low * C_samp)) * (a ^ Dc_fl * a ^ (D_loc + 2)) / Real.sqrt Ps * ‖h‖ := by ring
        _ ≤ (57 * Kc_fl * (2 * Kc_low * C_samp)) * a ^ (Dc_fl + D_loc + 2) / Real.sqrt Ps * ‖h‖ := by
            rw [hpow_comb]
            gcongr; nlinarith only [hKc_fl, hKc_low, hCsamp0]
        _ ≤ N / Real.sqrt Ps * ‖h‖ := by
            dsimp only [C_sing] at ha_sing; gcongr
    · rw [hB2]
      have heval : (((Γ ζ).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ ζ))).comp
          ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) p =
          Γ ζ ((Pr.Sr hν0).op p - Pr.ME.op (Φ ζ ((Pr.Sr hν0).op p))) := by
        simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
      have h1 : ‖Γ ζ ((Pr.Sr hν0).op p - Pr.ME.op (Φ ζ ((Pr.Sr hν0).op p)))‖ ≤
          (57 * Kc_fl * a ^ Dc_fl / Real.sqrt Ps) * ‖p‖ := by
        rw [← heval]
        exact ((((Γ ζ).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ ζ))).comp
          ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))).le_opNorm p).trans
          (mul_le_mul_of_nonneg_right hKr_op (norm_nonneg p))
      calc ‖Γ ζ ((Pr.Sr hν0).op p - Pr.ME.op (Φ ζ ((Pr.Sr hν0).op p)))‖
          ≤ (57 * Kc_fl * a ^ Dc_fl / Real.sqrt Ps) * ((2 * Kc_low * C_samp) * a ^ (D_loc + 2) * ‖h‖) :=
            h1.trans (mul_le_mul_of_nonneg_left hp_norm (by positivity))
        _ = C_sing * (a ^ Dc_fl * a ^ (D_loc + 2)) / Real.sqrt Ps * ‖h‖ := by dsimp only [C_sing]; ring
        _ ≤ N / Real.sqrt Ps * ‖h‖ := by rw [hpow_comb]; gcongr
  have hRCr_bd : ∀ ζ ∈ sphere (lam_fr j : ℂ) r_fr, ‖(R ζ).comp Cr‖ ≤ 2 * N := fun ζ hζ => by
    have heq : (R ζ).comp Cr = H_hol_all ζ + B_sing ζ := by dsimp only [B_sing]; abel
    rw [heq]
    have h1 := hH_N ζ (sphere_subset_closedBall hζ)
    have h2 := (hB_bd ζ hζ).trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr hPs1))
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  have hPCr_int : (P_fr j).comp Cr =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C((lam_fr j : ℂ), r_fr), (H_hol_all ζ + B_sing ζ) := by
    rw [hc_indep.1]
    unfold rieszP cInt
    have h1 : (∮ ζ in C((lam_fr j : ℂ), r_fr), (1 : ℂ) • R ζ) = ∮ ζ in C((lam_fr j : ℂ), r_fr), R ζ := by
      simp only [one_smul]
    rw [h1]
    let compR : (H2 a →L[ℂ] H2 a) →L[ℂ] (Lp ℂ 2 (ouMeasure a) →L[ℂ] H2 a) :=
      (ContinuousLinearMap.compL ℂ (Lp ℂ 2 (ouMeasure a)) (H2 a) (H2 a)).flip Cr
    have hintR : CircleIntegrable R (lam_fr j : ℂ) r_fr :=
      (hRd.continuousOn.mono hSp_fr).circleIntegrable hr_fr_pos.le
    change compR ((2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C((lam_fr j : ℂ), r_fr), R ζ) = _
    rw [compR.map_smul, ← clm_circleIntegral compR hintR]
    congr 1
    exact circleIntegral.integral_congr hr_fr_pos.le fun ζ _ => by
      change (R ζ).comp Cr = H_hol_all ζ + B_sing ζ; dsimp only [B_sing]; abel
  have hPCr_bd : ‖(P_fr j).comp Cr‖ ≤ (3 / 16 : ℝ) * a * N / Real.sqrt Ps := by
    have hH_zero : ∮ ζ in C((lam_fr j : ℂ), r_fr), H_hol_all ζ = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr_fr_pos.le countable_empty
        (by rw [← closure_ball (lam_fr j : ℂ) hr_fr_pos.ne']; exact hH_DC.continuousOn)
        (fun z hz => hH_DC.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz.1))
    have hH_int : CircleIntegrable H_hol_all (lam_fr j : ℂ) r_fr :=
      (hH_DC.continuousOn.mono (by rw [closure_ball (lam_fr j : ℂ) hr_fr_pos.ne']; exact sphere_subset_closedBall)).circleIntegrable hr_fr_pos.le
    have hEq_sing : (P_fr j).comp Cr = (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C((lam_fr j : ℂ), r_fr), B_sing ζ := by
      rw [hPCr_int, circleIntegral.integral_add hH_int hB_int, hH_zero, zero_add]
    have hres := reduced_residue hr_fr_pos.le hEq_sing hB_bd
    exact hres.trans (le_of_eq (by dsimp only [r_fr]; ring))
  exact ⟨hlam_close, hSp_fr, hdisc_nonEig, hc_indep.1, hc_indep.2.1, hc_indep.2.2,
    hP_bd, hR_bd, H_hol_all, B_sing, hH_DC, hH_N, hB_int,
    fun ζ _ => by dsimp only [B_sing]; abel, hB_bd, hRCr_bd, hPCr_int, hPCr_bd⟩

end FrameCircleBundle

/-! ### Section 3: Headline Theorem `outerrowsv4_static_actual` (`outerrowsv4:static`) -/

section OuterRowsStaticActual

variable {K K' : ℝ → ℝ → ℝ}

/-- Lower bound `‖U‖ ≥ hilbNorm U / √2` comparing the `Prod` max-norm on `H2 a` with `hilbNorm`. -/
lemma prod_norm_ge_hilbNorm_div_sqrt_two {a : ℝ} (U : H2 a) :
    hilbNorm U / Real.sqrt 2 ≤ ‖U‖ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [div_le_iff₀ hs2]
  have h1 : hilbNormSq U ≤ 2 * ‖U‖ ^ 2 := by
    unfold hilbNormSq
    have h1a : ‖U.1‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le U) 2
    have h1b : ‖U.2‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le U) 2
    linarith only [h1a, h1b]
  calc hilbNorm U = Real.sqrt (hilbNormSq U) := rfl
    _ ≤ Real.sqrt (2 * ‖U‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖U‖ * Real.sqrt 2 := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg U)]; ring

/-- Rank-one division bound: if `Q x = (ℓ x) • Φ` and `‖Q ∘ T‖ ≤ B`, then `‖ℓ ∘ T‖ ≤ B / ‖Φ‖`. -/
lemma rankOne_comp_div_norm {𝒳 U : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Q : 𝒳 →L[ℂ] 𝒳) (ℓ : 𝒳 →L[ℂ] ℂ) (Φ : 𝒳) (T : U →L[ℂ] 𝒳) (B : ℝ)
    (hr1 : ∀ x, Q x = (ℓ x) • Φ) (hΦ0 : 0 < ‖Φ‖) (hB : ‖Q.comp T‖ ≤ B) :
    ‖ℓ.comp T‖ ≤ B / ‖Φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) hB) hΦ0.le) fun u => ?_
  have h1 : ‖Q (T u)‖ ≤ B * ‖u‖ := ((Q.comp T).le_opNorm u).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg u))
  rw [hr1 (T u), norm_smul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hΦ0]
  simpa only [ContinuousLinearMap.comp_apply] using h1

/-- Direct circle-integral bound on `Actual.RownF`: whenever `|lamF - Ps^2 Ω₁| ≤ (ρ_f / 2) Ps^2`
and `‖R ζ‖ ≤ C_f / Ps^2` on `sphere (Ps^2 Ω₁) (ρ_f Ps^2)`, we have `‖Actual.RownF‖ ≤ 2 * C_f / Ps^2`. -/
lemma norm_RownF_le_of_circle {ν β ρ_f C_f : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (hρf : 0 < ρ_f) (_hCf : 0 ≤ C_f)
    (hPs0 : 0 < Canon.Ps K K' ν β)
    (_hSp : sphere (((Canon.Ps K K' ν β ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β ^ 2) ⊆
      nonEig (Canon.L K K' ν β hν1 hν2 ha))
    (hclose : |Canon.lamF K K' ν β / Canon.Ps K K' ν β ^ 2 - innerOmega1 ν| ≤ ρ_f / 2)
    (hbd : ∀ ζ ∈ sphere (((Canon.Ps K K' ν β ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β ^ 2),
      ‖Canon.res K K' ν β hν1 hν2 ha ζ‖ ≤ C_f / Canon.Ps K K' ν β ^ 2) :
    ‖Actual.RownF K K' ν β hν1 hν2 ha ρ_f‖ ≤ 2 * C_f / Canon.Ps K K' ν β ^ 2 := by
  let Ps := Canon.Ps K K' ν β
  let c : ℂ := ((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)
  let r : ℝ := ρ_f * Ps ^ 2
  let R := Canon.res K K' ν β hν1 hν2 ha
  let lam := (Canon.lamF K K' ν β : ℂ)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hP2 : 0 < Ps ^ 2 := sq_pos_of_pos hPs0
  have hdist_c : ‖lam - c‖ ≤ r / 2 := by
    rw [show lam - c = ((Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ) by
        dsimp only [lam, c]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 : |Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν| =
        Ps ^ 2 * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := by
      calc |Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν|
          = |Ps ^ 2 * (Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν)| := by
              congr 1; rw [mul_sub, mul_div_cancel₀ _ hP2.ne']
        _ = |Ps ^ 2| * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := abs_mul _ _
        _ = Ps ^ 2 * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := by rw [abs_of_pos hP2]
    rw [h1]; dsimp only [r]; nlinarith only [hclose, hP2]
  have hnorm_on : ∀ ζ ∈ sphere c r, ‖(ζ - lam)⁻¹ • R ζ‖ ≤ (r / 2)⁻¹ * (C_f / Ps ^ 2) := fun ζ hζ => by
    have hζc : ‖ζ - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hζ
    have hζl : r / 2 ≤ ‖ζ - lam‖ := by
      have htri := norm_sub_norm_le (ζ - c) (lam - c)
      rw [show (ζ - c) - (lam - c) = ζ - lam by ring, hζc] at htri
      linarith only [htri, hdist_c]
    rw [norm_smul, norm_inv]
    exact mul_le_mul (inv_anti₀ (half_pos hr) hζl) (hbd ζ hζ) (norm_nonneg _) (by positivity)
  unfold Actual.RownF cauchyRes
  rw [norm_neg, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hr.le hnorm_on
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(c, r), (ζ - lam)⁻¹ • R ζ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((r / 2)⁻¹ * (C_f / Ps ^ 2))) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * C_f / Ps ^ 2 := by
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        field_simp [hpi, hr.ne', hP2.ne']

/-- Point-level rank-one factorization of `Canon.riesz1/2/F` via `Canon.ell1/2/F` and `Canon.Phi1/2/F`. -/
lemma riesz_factor_Phi_ell {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) {c : ℂ} {r lam scale : ℝ}
    (hr : 0 < r) (hscale : 0 < scale)
    (hSp : sphere c r ⊆ nonEig (Canon.L K K' ν β hν1 hν2 ha))
    (hrk : Module.finrank ℂ (LinearMap.range
      (rieszP (Canon.res K K' ν β hν1 hν2 ha) c r : H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1)
    (hin : dist (lam : ℂ) c < r)
    {phi : (ouDomain ha).prod (ouDomain ha)}
    (hphi_hilb : hilbNormSq (phi : H2 (Canon.a K K' ν β)) = 1)
    (hphi_eig : Canon.L K K' ν β hν1 hν2 ha phi = (lam : ℂ) • (phi : H2 (Canon.a K K' ν β))) :
    let P := rieszP (Canon.res K K' ν β hν1 hν2 ha) c r
    let Phi : H2 (Canon.a K K' ν β) := (scale : ℂ) • (phi : H2 (Canon.a K K' ν β))
    let ell := rankOneDual P Phi
    0 < ‖Phi‖ ∧ scale / Real.sqrt 2 ≤ ‖Phi‖ ∧
    (∀ g, P g = ell g • Phi) ∧ ell Phi = 1 ∧
    (∀ w : (ouDomain ha).prod (ouDomain ha), ell (Canon.L K K' ν β hν1 hν2 ha w) = (lam : ℂ) * ell (w : H2 (Canon.a K K' ν β))) := by
  intro P Phi ell
  obtain ⟨HR, hRd, hRopen, hcpt⟩ := Canon.res_spec hν1 hν2 ha
  obtain ⟨hid, -, -, -, hcomm, hfix, -⟩ := riesz_package HR hRopen hRd hcpt hr hSp
  have hphi_hn : hilbNorm (phi : H2 (Canon.a K K' ν β)) = 1 := by
    unfold hilbNorm; rw [hphi_hilb, Real.sqrt_one]
  have hPhi_ge : scale / Real.sqrt 2 ≤ ‖Phi‖ := by
    have h1 := prod_norm_ge_hilbNorm_div_sqrt_two (phi : H2 (Canon.a K K' ν β))
    rw [hphi_hn] at h1
    dsimp only [Phi]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
    calc scale / Real.sqrt 2 = scale * (1 / Real.sqrt 2) := by ring
      _ ≤ scale * ‖(phi : H2 (Canon.a K K' ν β))‖ := mul_le_mul_of_nonneg_left h1 hscale.le
  have hPhi_pos : 0 < ‖Phi‖ := lt_of_lt_of_le (by positivity) hPhi_ge
  have hPhi_ne : Phi ≠ 0 := norm_pos_iff.mp hPhi_pos
  have hP_Phi : P Phi = Phi := by
    dsimp only [Phi]; rw [map_smul, hfix phi (lam : ℂ) hphi_eig hin]
  have hfac_ex : ∃ ψ : H2 (Canon.a K K' ν β) →L[ℂ] ℂ, ∀ g, P g = ψ g • Phi := by
    let F : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
      (innerSL ℂ (phi : H2 (Canon.a K K' ν β)).1).comp (ContinuousLinearMap.fst ℂ _ _) +
      (innerSL ℂ (phi : H2 (Canon.a K K' ν β)).2).comp (ContinuousLinearMap.snd ℂ _ _)
    have hF_Phi : F Phi = (scale : ℂ) := by
      dsimp only [Phi, F]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd, innerSL_apply_apply,
        inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hsq : ((‖(phi : H2 (Canon.a K K' ν β)).1‖ : ℂ) ^ 2 +
          (‖(phi : H2 (Canon.a K K' ν β)).2‖ : ℂ) ^ 2) = 1 := by
        exact_mod_cast hphi_hilb
      linear_combination (scale : ℂ) * hsq
    have hsc_ne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
    refine ⟨((scale : ℂ)⁻¹) • (F.comp P), fun g => ?_⟩
    have hPhi_V : Phi ∈ LinearMap.range (P : H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β)) := ⟨Phi, hP_Phi⟩
    obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_ne_zero' _
      (show (⟨Phi, hPhi_V⟩ : LinearMap.range (P : H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) ≠ 0 from
        fun h0 => hPhi_ne (congrArg Subtype.val h0))).mp hrk ⟨P g, ⟨g, rfl⟩⟩
    have hPg : P g = α • Phi := (congrArg Subtype.val hα).symm
    have hα_eq : α = ((scale : ℂ)⁻¹) * F (P g) := by
      rw [hPg, F.map_smul, hF_Phi, smul_eq_mul, mul_comm α, inv_mul_cancel_left₀ hsc_ne]
    rw [hPg, hα_eq]; rfl
  have hfac : ∀ g, P g = ell g • Phi := rankOneDual_spec hfac_ex
  have hbi : ell Phi = 1 := rankOneDual_apply_self hPhi_ne hP_Phi hfac_ex
  have hleft : ∀ w : (ouDomain ha).prod (ouDomain ha),
      ell (Canon.L K K' ν β hν1 hν2 ha w) = (lam : ℂ) * ell (w : H2 (Canon.a K K' ν β)) := fun w => by
    obtain ⟨hD, hPw⟩ := hcomm w
    have hL_Pw : Canon.L K K' ν β hν1 hν2 ha ⟨P (w : H2 (Canon.a K K' ν β)), hD⟩ =
        (lam : ℂ) • P (w : H2 (Canon.a K K' ν β)) := by
      have hsub : (⟨P (w : H2 (Canon.a K K' ν β)), hD⟩ : (ouDomain ha).prod (ouDomain ha)) =
          (ell (w : H2 (Canon.a K K' ν β)) * (scale : ℂ)) • phi :=
        Subtype.ext (by change P (w : H2 (Canon.a K K' ν β)) = _; rw [hfac]; dsimp only [Phi]; rw [smul_smul]; rfl)
      rw [hsub, map_smul, hphi_eig, hfac]; dsimp only [Phi]; rw [smul_smul, smul_smul, smul_smul]; ring_nf
    have h1 : P (Canon.L K K' ν β hν1 hν2 ha w) = (lam : ℂ) • P (w : H2 (Canon.a K K' ν β)) := by
      rw [← hPw, hL_Pw]
    have h1' : ell (Canon.L K K' ν β hν1 hν2 ha w) • Phi =
        ((lam : ℂ) * ell (w : H2 (Canon.a K K' ν β))) • Phi := by
      rw [← hfac, h1, hfac, smul_smul]
    have hsub : (ell (Canon.L K K' ν β hν1 hν2 ha w) - (lam : ℂ) * ell (w : H2 (Canon.a K K' ν β))) • Phi = 0 := by
      rw [sub_smul, h1', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hPhi_ne)
  exact ⟨hPhi_pos, hPhi_ge, hfac, hbi, hleft⟩

set_option maxHeartbeats 2800000 in
/-- **Shared outer static bundle** (reused in `outerrowsv4_static_actual`, `outerrowsv4_derivative_actual`,
and `ActualK7`): simultaneously exports the `outerrowsv4:static` bounds on `Rown1/2/F`, `ell1/2/F`,
`ell1/2/F ∘ burnOp`, and `riesz1/2/F ∘ burnOp`, together with `OuterC1At` on the SAME `ρ_f`! -/
theorem outer_static_and_C1_bundle (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_st D_st β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          1 ≤ C_st ∧ 0 ≤ D_st ∧
          ∀ β ≥ β_min,
            0 < Canon.a K K' ν β ∧
            ∀ (ha : 0 < Canon.a K K' ν β),
              let a := Canon.a K K' ν β
              let Ps := Canon.Ps K K' ν β
              let Pb := Canon.Pb K K' ν β
              let Cr := Actual.burnOp K K' ν β
              let N := C_st * (a + 1) ^ D_st
              800 ≤ a ∧ 1 ≤ Ps ∧ 1 ≤ Pb ∧
              (1 / 2 : ℝ) * Pb ≤ Ps ∧ Ps ≤ 2 * Pb ∧
              IsCanonProf K K' ν β (Canon.prof K K' ν β) ∧
              ‖Cr‖ ≤ 4 * Pb ∧
              |Canon.lam1 K K' ν β| ≤ 2 * a ∧
              |Canon.lam2 K K' ν β| ≤ 3 * a ∧
              |Canon.lamF K K' ν β| ≤ 8 * innerOmega1 ν * Pb ^ 2 ∧
              -- (1) `outerrowsv4:ownpole`
              ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ + ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ ≤ N ∧
              ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N / Pb ^ 2 ∧
              -- (2) `outerrowsv4:burning`
              ‖(Canon.ell1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
                ‖(Canon.ell2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N ∧
              ‖(Canon.ellF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖ ≤ N * Pb ^ 2 ∧
              -- (3) Ordinary row bounds
              ‖Canon.ell1 K K' ν β hν1 hν2.le ha‖ + ‖Canon.ell2 K K' ν β hν1 hν2.le ha‖ ≤
                N * Real.sqrt Pb ∧
              ‖Canon.ellF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N * Pb ∧
              -- (4) Frame burning projection bounds
              ‖(Canon.riesz1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
                ‖(Canon.riesz2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N / Real.sqrt Pb ∧
              -- (5) Domain membership of `Actual.Rown1/2/F`
              (∀ g, Actual.Rown1 K K' ν β hν1 hν2.le ha g ∈ (ouDomain ha).prod (ouDomain ha)) ∧
              (∀ g, Actual.Rown2 K K' ν β hν1 hν2.le ha g ∈ (ouDomain ha).prod (ouDomain ha)) ∧
              (∀ g, Actual.RownF K K' ν β hν1 hν2.le ha ρ_f g ∈ (ouDomain ha).prod (ouDomain ha)) ∧
              -- (6) Local `C¹` outer-mode bundle on the SAME `ρ_f`
              (∃ δ : ℝ, OuterC1At K K' (ρ_f := ρ_f) β hν1 hν2 ha δ) := by
  obtain ⟨ε₁, hε₁, hfr_bun⟩ := frame_circle_burning_bundle hF
  obtain ⟨ε₂, hε₂, hc1_bun⟩ := outer_C1_bundle hF
  obtain ⟨ε₃, hε₃, hfast_fam⟩ := Canon.fasttransferv4_theorem_family' hF
  obtain ⟨ε₄, hε₄, hfive_fam⟩ := Canon.frozenallv4_five_family' hF
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), fun {ν} hL1 hL2 => ?_⟩
  have hL_1 : ν⁻¹ < 1 + ε₁ := by
    linarith only [hL2, (min_le_left (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left ε₁ ε₂)]
  have hL_2 : ν⁻¹ < 1 + ε₂ := by
    linarith only [hL2, (min_le_left (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right ε₁ ε₂)]
  have hL_3 : ν⁻¹ < 1 + ε₃ := by
    linarith only [hL2, (min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left ε₃ ε₄)]
  have hL_4 : ν⁻¹ < 1 + ε₄ := by
    linarith only [hL2, (min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right ε₃ ε₄)]
  obtain ⟨hν1, hν2, C_fr, D_fr, β_fr, hCfr1, hDfr0, hfr_at⟩ := hfr_bun hL1 hL_1
  obtain ⟨_, _, ρ_f, β_c1, hΩ₁, hρ_f, hρ_lt, hc1_at⟩ := hc1_bun hL1 hL_2
  obtain ⟨_, _, ρ_f', C_f, CN_f, _, β_fast, _, hρ_f', hρ_lt', hCf, hCNf, _, _, hfast_at⟩ :=
    hfast_fam hL1 hL_3 (c_strip := 1 / 32) (by norm_num) (by norm_num) (A₀ := 6) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, β_5, _, _, _, _, _, _, _, _, _, _, _, hfive_at⟩ := hfive_fam hL1 hL_4
  obtain ⟨Cq_m, hCqm0, β_dm, hdm⟩ := directHyp_family_max hF
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  -- Wait: `ρ_f` from `hc1_bun` and `ρ_f'` from `hfast_at` BOTH enclose ONLY `lamF`, so `rieszF`, `RownF`, `ellF` coincide!
  -- Also ensure `CN_f * a^44 / Ps ≤ min (ρ_f / 2) (ρ_f' / 2)` for large `β`
  let ρ_min : ℝ := min ρ_f ρ_f'
  have hρ_min : 0 < ρ_min := lt_min hρ_f hρ_f'
  obtain ⟨A_thr, hA_thr⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (4 * CN_f / ρ_min + 1) (1 / 4) 44 (by norm_num))
  obtain ⟨β_a, hβ_a⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max A_thr 800))
  -- Uniform polynomial constants `C_st, D_st`
  let C_st : ℝ := max (max (16 * C_fr) (16 * C_f)) 1
  let D_st : ℝ := D_fr + 2
  have hCst1 : 1 ≤ C_st := le_max_right _ _
  have hDst0 : 0 ≤ D_st := by dsimp only [D_st]; linarith only [hDfr0]
  let β_min : ℝ := max (max (max β_fr β_c1) (max β_fast β_5)) (max β_dm β_a)
  refine ⟨hν1, hν2, ρ_f, C_st, D_st, β_min, hΩ₁, hρ_f, hρ_lt, hCst1, hDst0, fun β hβ => ?_⟩
  simp only [β_min, ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_fr, hβ_c1⟩, ⟨hβ_fast, hβ_5⟩⟩, ⟨hβ_dm, hβ_a'⟩⟩ := hβ
  obtain ⟨ha_ex, hfr_β⟩ := hfr_at β hβ_fr
  refine ⟨ha_ex, fun ha => ?_⟩
  let a := Canon.a K K' ν β
  let Pb := Canon.Pb K K' ν β
  let Ps := Canon.Ps K K' ν β
  let Pr := Canon.prof K K' ν β
  let L := Canon.L K K' ν β hν1 hν2.le ha
  let R := Canon.res K K' ν β hν1 hν2.le ha
  let Cr := Actual.burnOp K K' ν β
  let N := C_st * (a + 1) ^ D_st
  obtain ⟨HR, hRd, hRopen, hcpt⟩ := Canon.res_spec hν1 hν2.le ha
  obtain ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb, hc_prof, hfr_j⟩ := hfr_β ha
  obtain ⟨δ, Hc1⟩ := (hc1_at β hβ_c1).2 ha
  obtain ⟨_, _, _, _, hlamF_pos, h6a2_lamF, hlamF_asy, hlamF_lt', hspec_iff,
    hSpF', hsp_bd', hPf'_norm, _, hrkF', hphiF_ne, _, hphiF_hilb, hphiF_eig, _, _, _⟩ :=
    (hfast_at β hβ_fast).2 ha
  obtain ⟨ξm_d, hξm_d0, hξm_d_max, hDir⟩ := hdm β hβ_dm ν hν1 hν2
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPb0 : 0 < Pb := by linarith only [hPb1]
  have hP2 : 0 < Ps ^ 2 := sq_pos_of_pos hPs0
  have hPs_d_eq : asmP K K' β ν (mZero K K' β ν) ξm_d = Ps := (Ps_eq_of_maximizer hξm_d0 hξm_d_max).symm
  -- `‖Cr‖ ≤ 2 * Ps ≤ 4 * Pb` from `ActualK1.directHyp_mult_bounds`
  have hCr_bd : ‖Cr‖ ≤ 4 * Pb := by
    obtain ⟨_, _, _, _, _, hburn_bd, _⟩ :=
      directHyp_mult_bounds hν1 hν2 hCqm0.le hDir hc_prof.1 (congrFun hc_prof.2.2) hc_prof.2.1
    rw [hPs_d_eq] at hburn_bd
    have hCr_eq : Cr = R10.burnSource ν Pr := burnOp_eq_canon_burnSource hc_prof
    rw [hCr_eq]
    exact hburn_bd.trans (by linarith only [hPs_hi_Pb])
  -- Show `CN_f * a ^ 44 / Ps ≤ ρ_min / 2`
  have ha_ge : max A_thr 800 ≤ a := hβ_a β hβ_a'
  have hlamF_close_min : |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| ≤ ρ_min / 2 := by
    have hpoly := hA_thr a ((le_max_left A_thr 800).trans ha_ge)
    have hexp_Ps : Real.exp (a / 4) ≤ Ps := by
      obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
      have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
      have he4 : 8 ≤ Real.exp (a / 4) := by have := Real.add_one_le_exp (a / 4); linarith only [this, ha800]
      have hsq : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith only [hPs_lo_Pb, hPlo, hsa, he4, hsq, Real.exp_pos (a / 4)]
    have h1 : (4 * CN_f / ρ_min) * a ^ 44 ≤ Ps := by
      have ha_pow : a ^ 44 ≤ (a + 1) ^ 44 := pow_le_pow_left₀ ha.le (by linarith only) 44
      have h2 : (4 * CN_f / ρ_min) * a ^ 44 ≤ (4 * CN_f / ρ_min + 1) * (a + 1) ^ 44 :=
        mul_le_mul (by linarith) ha_pow (pow_nonneg ha.le 44) (by positivity)
      have h3 : Real.exp ((1 / 4 : ℝ) * a) = Real.exp (a / 4) := by congr 1; ring
      rw [h3] at hpoly
      exact h2.trans (hpoly.trans hexp_Ps)
    have h2 : CN_f * a ^ 44 / Ps ≤ ρ_min / 2 := by
      rw [div_le_iff₀ hPs0]
      have h3 := mul_le_mul_of_nonneg_left h1 hρ_min.le
      have h4 : ρ_min * ((4 * CN_f / ρ_min) * a ^ 44) = 4 * CN_f * a ^ 44 := by field_simp [hρ_min.ne']
      rw [h4] at h3; nlinarith only [h3, hCNf, pow_nonneg ha.le 44]
    exact hlamF_asy.trans h2
  -- Show `Canon.rieszF ρ_f = Canon.rieszF ρ_f'` and `Actual.RownF ρ_f = Actual.RownF ρ_f'`
  obtain ⟨_, _, _, _, hS_neg5, _, hA1_5, h12_5, _, hexh_5, _, _, _, _, _, _, _, _,
    hSp1_5, hd1_5, _, _, hSp2_5, hd2_5, _, _, _, _, _, _, _, _⟩ :=
    (hfive_at β hβ_5).2 ha
  have hfast_indep :
      Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f = Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f' ∧
      Actual.RownF K K' ν β hν1 hν2.le ha ρ_f = Actual.RownF K K' ν β hν1 hν2.le ha ρ_f' ∧
      Canon.ellF K K' ν β hν1 hν2.le ha ρ_f = Canon.ellF K K' ν β hν1 hν2.le ha ρ_f' ∧
      sphere (((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Ps ^ 2) ⊆ nonEig L ∧
      dist (Canon.lamF K K' ν β : ℂ) (((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)) < ρ_f * Ps ^ 2 := by
    let cF : ℂ := ((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)
    have hdisc_F' : ∀ (r_rad : ℝ), r_rad < (innerOmega1 ν / 4) * Ps ^ 2 →
        ∀ z : ℂ, dist z cF ≤ r_rad → z ≠ (Canon.lamF K K' ν β : ℂ) → z ∈ nonEig L := by
      intro r_rad hr_lt z hzd hzne
      have hre : (3 / 4 : ℝ) * innerOmega1 ν * Ps ^ 2 ≤ z.re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - cF)).trans (by simpa [dist_eq_norm] using hzd))).1
        rw [Complex.sub_re, Complex.ofReal_re] at h1; linarith only [h1, hr_lt]
      have hlam_hi : Canon.lamF K K' ν β ≤ (5 / 4 : ℝ) * innerOmega1 ν * Ps ^ 2 := by
        have h2 := (abs_le.mp hlamF_close_min).2
        have h3 : ρ_min / 2 ≤ innerOmega1 ν / 4 := by
          have hle : ρ_min ≤ ρ_f := min_le_left ρ_f ρ_f'; linarith only [hle, hρ_lt, hΩ₁]
        have h4 : Canon.lamF K K' ν β / Ps ^ 2 ≤ (5 / 4 : ℝ) * innerOmega1 ν := by linarith only [h2, h3]
        rwa [div_le_iff₀ hP2] at h4
      have hzre_big : (18 / 5 : ℝ) * a ^ 2 ≤ z.re := by nlinarith only [hre, hlam_hi, h6a2_lamF]
      have h2_hi : Canon.lam2 K K' ν β < 17 * a / 8 := by
        rw [dist_eq_norm, show (Canon.lam2 K K' ν β : ℂ) - 2 * (a : ℂ) = ((Canon.lam2 K K' ν β - 2 * a : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs] at hd2_5
        linarith only [(abs_lt.mp hd2_5).2]
      by_contra hnot
      rcases (hexh_5 z (by nlinarith only [hzre_big, ha800])).mp hnot with rfl | rfl | rfl | rfl | rfl
      · rw [Complex.ofReal_re] at hzre_big; nlinarith only [hzre_big, hS_neg5, ha800]
      · rw [Complex.ofReal_re] at hzre_big; nlinarith only [hzre_big, hA1_5, h12_5, h2_hi, ha800]
      · rw [Complex.ofReal_re] at hzre_big; nlinarith only [hzre_big, h12_5, h2_hi, ha800]
      · rw [Complex.ofReal_re] at hzre_big; nlinarith only [hzre_big, h2_hi, ha800]
      · exact hzne rfl
    have hdist_lamF : dist (Canon.lamF K K' ν β : ℂ) cF ≤ (ρ_min / 2) * Ps ^ 2 := by
      rw [dist_eq_norm, show (Canon.lamF K K' ν β : ℂ) - cF = ((Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ) by
          dsimp only [cF]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      have h1 : |Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν| =
          Ps ^ 2 * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := by
        calc |Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν|
            = |Ps ^ 2 * (Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν)| := by
                congr 1; field_simp [hP2.ne']
          _ = |Ps ^ 2| * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := abs_mul _ _
          _ = Ps ^ 2 * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := by rw [abs_of_pos hP2]
      rw [h1]; nlinarith only [hlamF_close_min, hP2]
    let r_small : ℝ := (ρ_min / 4) * Ps ^ 2
    have hr_small : 0 < r_small := by dsimp only [r_small]; positivity
    have hdisc_small : ∀ z : ℂ, dist z (Canon.lamF K K' ν β : ℂ) ≤ r_small → z ≠ (Canon.lamF K K' ν β : ℂ) → z ∈ nonEig L :=
      fun z hzd hzne => hdisc_F' ((3 / 4 : ℝ) * ρ_min * Ps ^ 2)
        (by
          have hle : ρ_min ≤ ρ_f := min_le_left ρ_f ρ_f'
          have : ρ_min < innerOmega1 ν / 4 := lt_of_le_of_lt hle hρ_lt
          nlinarith only [this, hP2, hρ_min])
        z (by have := dist_triangle z (Canon.lamF K K' ν β : ℂ) cF; dsimp only [r_small] at hzd; linarith only [this, hzd, hdist_lamF]) hzne
    have hSp_small : sphere (Canon.lamF K K' ν β : ℂ) r_small ⊆ nonEig L := fun z hz =>
      hdisc_small z (mem_sphere.mp hz).le (fun h0 => by have := mem_sphere.mp hz; rw [h0, dist_self] at this; linarith only [hr_small, this])
    have hSpF_ρ : sphere cF (ρ_f * Ps ^ 2) ⊆ nonEig L := fun z hz =>
      hdisc_F' (ρ_f * Ps ^ 2) (mul_lt_mul_of_pos_right hρ_lt hP2) z (mem_sphere.mp hz).le (fun h0 => by
        have := mem_sphere.mp hz; rw [h0] at this
        have hle : ρ_min ≤ ρ_f := min_le_left _ _
        nlinarith only [this, hdist_lamF, hle, hρ_f, hP2])
    have hrkF_ρ : Module.finrank ℂ (LinearMap.range (Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f : H2 a →ₗ[ℂ] H2 a)) = 1 := by
      obtain ⟨_, _, _, _, _, hfac_F, hbi_F, _, _, _, _, _⟩ := Hc1.hmF.hball β (Metric.mem_ball_self Hc1.hδ)
      have hfac : ∀ g : H2 a, Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f g =
          Canon.ellF K K' ν β hν1 hν2.le ha ρ_f g • (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a) := fun g => by
        have h2 := congrArg (fun A : H2 a →L[ℂ] H2 a => A g) Hc1.hmF.hPi_0
        simp only [ContinuousLinearMap.comp_apply] at h2
        change rieszP (Canon.res K K' ν β hν1 hν2.le ha) _ _ g = _
        rw [← h2, hfac_F g, (dom0Incl ha).map_smul, Hc1.hmF.hell_0, Hc1.hmF.hPhi_0, dom0Incl_dom0OfDom]
        rfl
      have hPhiF_ne : (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a) ≠ 0 := by
        intro h0
        have hsc : 0 < outerScaleF a Pb := by unfold outerScaleF; positivity
        have := smul_eq_zero.mp h0
        exact hphiF_ne (this.resolve_left (Complex.ofReal_ne_zero.mpr hsc.ne'))
      have hbi : Canon.ellF K K' ν β hν1 hν2.le ha ρ_f (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a) = 1 := by
        rw [Hc1.hmF.hell_0, Hc1.hmF.hPhi_0, dom0Incl_dom0OfDom] at hbi_F; exact hbi_F
      have hrange : LinearMap.range (Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f : H2 a →ₗ[ℂ] H2 a) =
          Submodule.span ℂ {(Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a)} := by
        apply le_antisymm
        · rintro _ ⟨g, rfl⟩; change Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f g ∈ _
          rw [hfac g]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · rw [Submodule.span_singleton_le_iff_mem]
          exact ⟨(Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a), by change Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f _ = _; rw [hfac, hbi, one_smul]⟩
      rw [hrange, finrank_span_singleton hPhiF_ne]
    have hci1 := (rown_spec_and_unique HR hRopen hRd hcpt (mul_pos hρ_f hP2) hSpF_ρ hrkF_ρ
      (lt_of_le_of_lt hdist_lamF (by have := min_le_left ρ_f ρ_f'; nlinarith only [this, hρ_f, hP2]))
      (fun u μ hu_ne hu_eig hμd => by
        by_contra hne
        exact hu_ne (hdisc_F' (ρ_f * Ps ^ 2) (mul_lt_mul_of_pos_right hρ_lt hP2) μ hμd.le hne u hu_eig))
      hphiF_ne hphiF_eig).2.2.2.2.2 r_small hr_small hSp_small hdisc_small
    have hci2 := (rown_spec_and_unique HR hRopen hRd hcpt (mul_pos hρ_f' hP2) hSpF' hrkF'
      (lt_of_le_of_lt hdist_lamF (by have := min_le_right ρ_f ρ_f'; nlinarith only [this, hρ_f', hP2]))
      (fun u μ hu_ne hu_eig hμd => by
        by_contra hne
        exact hu_ne (hdisc_F' (ρ_f' * Ps ^ 2) (mul_lt_mul_of_pos_right hρ_lt' hP2) μ hμd.le hne u hu_eig))
      hphiF_ne hphiF_eig).2.2.2.2.2 r_small hr_small hSp_small hdisc_small
    have hP_eq : Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f = Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f' :=
      hci1.1.symm.trans hci2.1
    have hR_eq : Actual.RownF K K' ν β hν1 hν2.le ha ρ_f = Actual.RownF K K' ν β hν1 hν2.le ha ρ_f' :=
      hci1.2.symm.trans hci2.2
    have hell_eq : Canon.ellF K K' ν β hν1 hν2.le ha ρ_f = Canon.ellF K K' ν β hν1 hν2.le ha ρ_f' := by
      unfold Canon.ellF; rw [hP_eq]
    have hdist_lt_ρ : dist (Canon.lamF K K' ν β : ℂ) cF < ρ_f * Ps ^ 2 :=
      lt_of_le_of_lt hdist_lamF (by have := min_le_left ρ_f ρ_f'; nlinarith only [this, hρ_f, hP2])
    exact ⟨hP_eq, hR_eq, hell_eq, hSpF_ρ, hdist_lt_ρ⟩
  -- Eigenvalue magnitude bounds
  have hlam1_abs : |Canon.lam1 K K' ν β| ≤ 2 * a := by
    have h1 := (hfr_j 0).1; dsimp only [Matrix.cons_val_zero, Fin.val_zero] at h1
    rw [abs_le]; have := abs_lt.mp h1; constructor <;> linarith only [this.1, this.2, ha800]
  have hlam2_abs : |Canon.lam2 K K' ν β| ≤ 3 * a := by
    have h1 := (hfr_j 1).1; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_one] at h1
    rw [abs_le]; have := abs_lt.mp h1; constructor <;> linarith only [this.1, this.2, ha800]
  have hlamF_abs : |Canon.lamF K K' ν β| ≤ 8 * innerOmega1 ν * Pb ^ 2 := by
    rw [abs_of_pos hlamF_pos]
    have h1 := (abs_le.mp hlamF_close_min).2
    have h2 : ρ_min / 2 ≤ innerOmega1 ν / 4 := by
      have hle : ρ_min ≤ ρ_f := min_le_left ρ_f ρ_f'; linarith only [hle, hρ_lt, hΩ₁]
    have h3 : Canon.lamF K K' ν β / Ps ^ 2 ≤ 2 * innerOmega1 ν := by linarith only [h1, h2, hΩ₁]
    rw [div_le_iff₀ hP2] at h3
    have h4 : Ps ^ 2 ≤ 4 * Pb ^ 2 := by nlinarith only [hPs_hi_Pb, hPs0, hPb0]
    nlinarith only [h3, h4, hΩ₁]
  -- (1a) Frame own-pole bounds `‖Rown1‖ + ‖Rown2‖ ≤ N`
  have hRown_fr : ∀ j : Fin 2,
      ‖(![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j‖ ≤
        (1 + 16 / (3 * a)) * (C_fr * (a + 1) ^ D_fr) := fun j => by
    obtain ⟨_, hSp, hdisc, hPeq, hReq, hrk, hPbd, hRbd, _⟩ := hfr_j j
    set lamj := (![Canon.lam1 K K' ν β, Canon.lam2 K K' ν β] : Fin 2 → ℝ) j
    have hrpos : 0 < (3 / 16 : ℝ) * a := by positivity
    have hrk' : Module.finrank ℂ (LinearMap.range (rieszP R (lamj : ℂ) ((3 / 16 : ℝ) * a) : H2 a →ₗ[ℂ] H2 a)) = 1 := by
      rw [← hPeq]; exact hrk
    have hrb := (regPart_bound HR hRopen hRd hcpt hrpos hSp hrk' hdisc hRbd (mem_closedBall_self hrpos.le)).1
    have hreg_eq : regPart R (lamj : ℂ) ((3 / 16 : ℝ) * a) (lamj : ℂ) =
        -((![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j) := by
      rw [hReq, neg_neg]
      exact (regPart_spec HR hRopen hRd hcpt hrpos hSp hrk' hdisc).2.2
    rw [hreg_eq, norm_neg, ← hPeq] at hrb
    have hdiv : ‖(![Canon.riesz1 K K' ν β hν1 hν2.le ha, Canon.riesz2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j‖ /
        ((3 / 16 : ℝ) * a) ≤ (16 / (3 * a)) * (C_fr * (a + 1) ^ D_fr) := by
      calc _ ≤ (C_fr * (a + 1) ^ D_fr) / ((3 / 16 : ℝ) * a) := div_le_div_of_nonneg_right hPbd hrpos.le
        _ = (16 / (3 * a)) * (C_fr * (a + 1) ^ D_fr) := by field_simp [ha.ne']
    linarith only [hrb, hdiv]
  have hRown12_bd : ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ + ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ ≤ N := by
    have h1 := hRown_fr 0; dsimp only [Matrix.cons_val_zero] at h1
    have h2 := hRown_fr 1; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h2
    have h16 : 1 + 16 / (3 * a) ≤ 2 := by
      have : 16 / (3 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [ha800]
      linarith only [this]
    have hC : 4 * C_fr ≤ C_st := by
      have : 16 * C_fr ≤ C_st := (le_max_left _ _).trans (le_max_left _ _); linarith only [this, hCfr1]
    have hD : (a + 1) ^ D_fr ≤ (a + 1) ^ D_st :=
      Real.rpow_le_rpow_of_exponent_le ha1_add (by dsimp only [D_st]; linarith)
    calc ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ + ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖
        ≤ 2 * ((1 + 16 / (3 * a)) * (C_fr * (a + 1) ^ D_fr)) := by linarith only [h1, h2]
      _ ≤ 2 * (2 * (C_fr * (a + 1) ^ D_fr)) := by gcongr
      _ = (4 * C_fr) * (a + 1) ^ D_fr := by ring
      _ ≤ C_st * (a + 1) ^ D_st := mul_le_mul hC hD (by positivity) (by positivity)
  -- (1b) Fast own-pole bound `‖RownF‖ ≤ N / Pb^2`
  have hRownF_bd : ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N / Pb ^ 2 := by
    rw [hfast_indep.2.1]
    have h1 := norm_RownF_le_of_circle hν1 hν2.le ha hρ_f' hCf.le hPs0 hSpF'
      (hlamF_close_min.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)) hsp_bd'
    have hP2_lo : (1 / 4 : ℝ) * Pb ^ 2 ≤ Ps ^ 2 := by nlinarith only [hPs_lo_Pb, hPb0, hPs0]
    have h2 : 2 * C_f / Ps ^ 2 ≤ 8 * C_f / Pb ^ 2 := by
      rw [div_le_div_iff₀ hP2 (sq_pos_of_pos hPb0)]; nlinarith only [hP2_lo, hCf]
    have hC : 8 * C_f ≤ C_st := by
      have : 16 * C_f ≤ C_st := (le_max_right _ _).trans (le_max_left _ _); linarith only [this, hCf]
    have hD : 1 ≤ (a + 1) ^ D_st := Real.one_le_rpow ha1_add hDst0
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right
      (hC.trans (le_mul_of_one_le_right (by positivity) hD)) (sq_nonneg Pb)))
  -- Rank-one factorizations and `‖Phi_j‖` lower bounds for all 3 modes
  obtain ⟨_, _, _, _, _, hfac1_raw, _, _, hmn1, _, _, _⟩ := Hc1.hm1.hball β (Metric.mem_ball_self Hc1.hδ)
  obtain ⟨_, _, _, _, _, hfac2_raw, _, _, hmn2, _, _, _⟩ := Hc1.hm2.hball β (Metric.mem_ball_self Hc1.hδ)
  obtain ⟨_, _, _, _, _, hfacF_raw, _, _, _, _, _, _⟩ := Hc1.hmF.hball β (Metric.mem_ball_self Hc1.hδ)
  have hfac1 : ∀ g : H2 a, Canon.riesz1 K K' ν β hν1 hν2.le ha g =
      Canon.ell1 K K' ν β hν1 hν2.le ha g • (Canon.Phi1 K K' ν β hν1 hν2.le ha : H2 a) := fun g => by
    have h2 := congrArg (fun A : H2 a →L[ℂ] H2 a => A g) Hc1.hm1.hPi_0
    simp only [ContinuousLinearMap.comp_apply] at h2
    change rieszP (Canon.res K K' ν β hν1 hν2.le ha) _ _ g = _
    rw [← h2, hfac1_raw g, (dom0Incl ha).map_smul, Hc1.hm1.hell_0, Hc1.hm1.hPhi_0, dom0Incl_dom0OfDom]; rfl
  have hfac2 : ∀ g : H2 a, Canon.riesz2 K K' ν β hν1 hν2.le ha g =
      Canon.ell2 K K' ν β hν1 hν2.le ha g • (Canon.Phi2 K K' ν β hν1 hν2.le ha : H2 a) := fun g => by
    have h2 := congrArg (fun A : H2 a →L[ℂ] H2 a => A g) Hc1.hm2.hPi_0
    simp only [ContinuousLinearMap.comp_apply] at h2
    change rieszP (Canon.res K K' ν β hν1 hν2.le ha) _ _ g = _
    rw [← h2, hfac2_raw g, (dom0Incl ha).map_smul, Hc1.hm2.hell_0, Hc1.hm2.hPhi_0, dom0Incl_dom0OfDom]; rfl
  have hfacF : ∀ g : H2 a, Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f g =
      Canon.ellF K K' ν β hν1 hν2.le ha ρ_f g • (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a) := fun g => by
    have h2 := congrArg (fun A : H2 a →L[ℂ] H2 a => A g) Hc1.hmF.hPi_0
    simp only [ContinuousLinearMap.comp_apply] at h2
    change rieszP (Canon.res K K' ν β hν1 hν2.le ha) _ _ g = _
    rw [← h2, hfacF_raw g, (dom0Incl ha).map_smul, Hc1.hmF.hell_0, Hc1.hmF.hPhi_0, dom0Incl_dom0OfDom]; rfl
  have hPhi_lo : ∀ (scale : ℝ) (hscale : 0 < scale) (phi : (ouDomain ha).prod (ouDomain ha)),
      hilbNormSq (phi : H2 a) = 1 →
      0 < ‖((scale : ℂ) • (phi : H2 a))‖ ∧
      (‖((scale : ℂ) • (phi : H2 a))‖)⁻¹ ≤ Real.sqrt 2 / scale := fun scale hscale phi hhn => by
    have hge : scale / Real.sqrt 2 ≤ ‖((scale : ℂ) • (phi : H2 a))‖ := by
      have h1 := prod_norm_ge_hilbNorm_div_sqrt_two (phi : H2 a)
      rw [show hilbNorm (phi : H2 a) = 1 by unfold hilbNorm; rw [hhn, Real.sqrt_one]] at h1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
      calc scale / Real.sqrt 2 = scale * (1 / Real.sqrt 2) := by ring
        _ ≤ scale * ‖(phi : H2 a)‖ := mul_le_mul_of_nonneg_left h1 hscale.le
    have hpos : 0 < ‖((scale : ℂ) • (phi : H2 a))‖ := lt_of_lt_of_le (by positivity) hge
    refine ⟨hpos, ?_⟩
    calc (‖((scale : ℂ) • (phi : H2 a))‖)⁻¹ ≤ (scale / Real.sqrt 2)⁻¹ := inv_anti₀ (by positivity) hge
      _ = Real.sqrt 2 / scale := by rw [inv_div]
  have hhn1 : hilbNormSq (Canon.phi1 K K' ν β hν1 hν2.le ha : H2 a) = 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, hmn, _, _, _⟩ := Hc1.hm1.hball β (Metric.mem_ball_self Hc1.hδ)
    rw [Hc1.hm1.hphi_0, Canon.movingNormSq_self, dom0Incl_dom0OfDom] at hmn
    exact hmn
  have hhn2 : hilbNormSq (Canon.phi2 K K' ν β hν1 hν2.le ha : H2 a) = 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, hmn, _, _, _⟩ := Hc1.hm2.hball β (Metric.mem_ball_self Hc1.hδ)
    rw [Hc1.hm2.hphi_0, Canon.movingNormSq_self, dom0Incl_dom0OfDom] at hmn
    exact hmn
  have hsc1 : 0 < outerScale1 a Pb := by unfold outerScale1; positivity
  have hsc2 : 0 < outerScale2 a Pb := by unfold outerScale2; positivity
  have hscF : 0 < outerScaleF a Pb := by unfold outerScaleF; positivity
  obtain ⟨hPhi1_pos, hPhi1_inv⟩ := hPhi_lo (outerScale1 a Pb) hsc1 (Canon.phi1 K K' ν β hν1 hν2.le ha) hhn1
  obtain ⟨hPhi2_pos, hPhi2_inv⟩ := hPhi_lo (outerScale2 a Pb) hsc2 (Canon.phi2 K K' ν β hν1 hν2.le ha) hhn2
  obtain ⟨hPhiF_pos, hPhiF_inv⟩ := hPhi_lo (outerScaleF a Pb) hscF (Canon.phiF K K' ν β hν1 hν2.le ha) hphiF_hilb
  have hinv_fr : ∀ s : ℝ, s = outerScale1 a Pb ∨ s = outerScale2 a Pb →
      Real.sqrt 2 / s = Real.sqrt 2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb := fun s hs => by
    have hdef : s = a ^ (-(1 : ℝ) / 4) * Pb ^ (-(1 : ℝ) / 2) := by
      rcases hs with rfl | rfl
      · unfold outerScale1; congr 1 <;> congr 1 <;> ring
      · unfold outerScale2; congr 1 <;> congr 1 <;> ring
    rw [hdef, div_eq_mul_inv, mul_inv, ← Real.rpow_neg ha.le, ← Real.rpow_neg hPb0.le]
    have e1 : -(-(1 : ℝ) / 4) = 1 / 4 := by norm_num
    have e2 : -(-(1 : ℝ) / 2) = 1 / 2 := by norm_num
    rw [e1, e2, ← Real.sqrt_eq_rpow]; ring
  have hinv_F : Real.sqrt 2 / outerScaleF a Pb = Real.sqrt 2 * a ^ (-(1 : ℝ) / 4) * Pb := by
    unfold outerScaleF
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg ha.le, ← Real.rpow_neg hPb0.le, neg_neg, Real.rpow_one]
    have e1 : -((1 : ℝ) / 4) = -(1 : ℝ) / 4 := by ring
    rw [e1]; ring
  have hs2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqPb_le_Ps : Real.sqrt Pb / Real.sqrt Ps ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hPs0), ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith only [hPs_lo_Pb])
  have ha_pow_fr : a * a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr ≤ (a + 1) ^ D_st := by
    have h1 : a ≤ a + 1 := by linarith only
    have h2 : a ^ ((1 : ℝ) / 4) ≤ a + 1 :=
      (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans
        (by rw [Real.rpow_one]; linarith only)
    calc a * a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr
        ≤ (a + 1) * (a + 1) * (a + 1) ^ D_fr := by gcongr
      _ = (a + 1) ^ (2 : ℝ) * (a + 1) ^ D_fr := by rw [show (a + 1) ^ (2 : ℝ) = (a + 1) ^ 2 by norm_cast]; ring
      _ = (a + 1) ^ D_st := by rw [← Real.rpow_add (by linarith only [ha1])]; congr 1; dsimp only [D_st]; ring
  -- (4) Frame burning projection bounds
  have hPCr1 : ‖(Canon.riesz1 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤
      (3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr) / Real.sqrt Ps := by
    have := (hfr_j 0).2.2.2.2.2.2.2.2; obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := this; exact h
  have hPCr2 : ‖(Canon.riesz2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤
      (3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr) / Real.sqrt Ps := by
    have := (hfr_j 1).2.2.2.2.2.2.2.2; obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := this; exact h
  have hPCr12 : ‖(Canon.riesz1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
      ‖(Canon.riesz2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N / Real.sqrt Pb := by
    have hPs_ge : Real.sqrt Pb / Real.sqrt 2 ≤ Real.sqrt Ps := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos), ← Real.sqrt_mul hPs0.le]
      exact Real.sqrt_le_sqrt (by linarith only [hPs_lo_Pb])
    have hinv_s : (Real.sqrt Ps)⁻¹ ≤ Real.sqrt 2 / Real.sqrt Pb := by
      calc (Real.sqrt Ps)⁻¹ ≤ (Real.sqrt Pb / Real.sqrt 2)⁻¹ := inv_anti₀ (by positivity) hPs_ge
        _ = Real.sqrt 2 / Real.sqrt Pb := inv_div _ _
    have hC : C_fr ≤ C_st := by have : 16 * C_fr ≤ C_st := (le_max_left _ _).trans (le_max_left _ _); linarith only [this, hCfr1]
    have h1 : a * (a + 1) ^ D_fr ≤ (a + 1) ^ D_st := by
      have : a ≤ a * a ^ ((1 : ℝ) / 4) := le_mul_of_one_le_right ha.le (Real.one_le_rpow ha1 (by norm_num))
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans ha_pow_fr
    calc ‖(Canon.riesz1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
          ‖(Canon.riesz2 K K' ν β hν1 hν2.le ha).comp Cr‖
        ≤ 2 * ((3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr) / Real.sqrt Ps) := by linarith only [hPCr1, hPCr2]
      _ = (3 / 8 : ℝ) * C_fr * (a * (a + 1) ^ D_fr) * (Real.sqrt Ps)⁻¹ := by ring
      _ ≤ (3 / 8 : ℝ) * C_fr * (a + 1) ^ D_st * (Real.sqrt 2 / Real.sqrt Pb) := by gcongr
      _ = ((3 / 8 : ℝ) * Real.sqrt 2 * C_fr) * (a + 1) ^ D_st / Real.sqrt Pb := by ring
      _ ≤ C_st * (a + 1) ^ D_st / Real.sqrt Pb := by gcongr; nlinarith only [hs2_le, hC, hCfr1]
  -- (2a) Frame burning row bounds `‖ell1 ∘ Cr‖ + ‖ell2 ∘ Cr‖ ≤ N`
  have hellCr12 : ‖(Canon.ell1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
      ‖(Canon.ell2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N := by
    have h1 := rankOne_comp_div_norm _ _ _ Cr _ hfac1 hPhi1_pos hPCr1
    have h2 := rankOne_comp_div_norm _ _ _ Cr _ hfac2 hPhi2_pos hPCr2
    have hstep : ∀ B : ℝ, 0 ≤ B →
        (B / Real.sqrt Ps) * (Real.sqrt 2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb) ≤
        2 * B * a ^ ((1 : ℝ) / 4) := fun B hB => by
      have hr : Real.sqrt 2 * (Real.sqrt Pb / Real.sqrt Ps) ≤ 2 := by
        calc Real.sqrt 2 * (Real.sqrt Pb / Real.sqrt Ps) ≤ Real.sqrt 2 * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left hsqPb_le_Ps (Real.sqrt_nonneg 2)
          _ = 2 := Real.mul_self_sqrt zero_le_two
      calc (B / Real.sqrt Ps) * (Real.sqrt 2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb)
          = B * a ^ ((1 : ℝ) / 4) * (Real.sqrt 2 * (Real.sqrt Pb / Real.sqrt Ps)) := by ring
        _ ≤ B * a ^ ((1 : ℝ) / 4) * 2 := by gcongr
        _ = 2 * B * a ^ ((1 : ℝ) / 4) := by ring
    have he1 : ‖(Canon.ell1 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤
        (3 / 8 : ℝ) * C_fr * (a * a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) := by
      calc ‖(Canon.ell1 K K' ν β hν1 hν2.le ha).comp Cr‖
          ≤ ((3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr) / Real.sqrt Ps) *
              (‖(Canon.Phi1 K K' ν β hν1 hν2.le ha : H2 a)‖)⁻¹ := by rwa [div_eq_mul_inv] at h1
        _ ≤ ((3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr) / Real.sqrt Ps) *
              (Real.sqrt 2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb) := by
            rw [← hinv_fr (outerScale1 a Pb) (Or.inl rfl)]
            exact mul_le_mul_of_nonneg_left hPhi1_inv (by positivity)
        _ ≤ 2 * ((3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr)) * a ^ ((1 : ℝ) / 4) := hstep _ (by positivity)
        _ = (3 / 8 : ℝ) * C_fr * (a * a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) := by ring
    have he2 : ‖(Canon.ell2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤
        (3 / 8 : ℝ) * C_fr * (a * a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) := by
      calc ‖(Canon.ell2 K K' ν β hν1 hν2.le ha).comp Cr‖
          ≤ ((3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr) / Real.sqrt Ps) *
              (‖(Canon.Phi2 K K' ν β hν1 hν2.le ha : H2 a)‖)⁻¹ := by rwa [div_eq_mul_inv] at h2
        _ ≤ ((3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr) / Real.sqrt Ps) *
              (Real.sqrt 2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb) := by
            rw [← hinv_fr (outerScale2 a Pb) (Or.inr rfl)]
            exact mul_le_mul_of_nonneg_left hPhi2_inv (by positivity)
        _ ≤ 2 * ((3 / 16 : ℝ) * a * (C_fr * (a + 1) ^ D_fr)) * a ^ ((1 : ℝ) / 4) := hstep _ (by positivity)
        _ = (3 / 8 : ℝ) * C_fr * (a * a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) := by ring
    have hC : (3 / 4 : ℝ) * C_fr ≤ C_st := by
      have : 16 * C_fr ≤ C_st := (le_max_left _ _).trans (le_max_left _ _); linarith only [this, hCfr1]
    calc _ ≤ (3 / 4 : ℝ) * C_fr * (a * a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) := by linarith only [he1, he2]
      _ ≤ C_st * (a + 1) ^ D_st := mul_le_mul hC ha_pow_fr (by positivity) (by positivity)
  -- (2b) Fast burning row bound `‖ellF ∘ Cr‖ ≤ N * Pb ^ 2`
  have hPf_bd : ‖Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ C_f := by
    rw [hfast_indep.1]; exact hPf'_norm
  have ha_m14 : a ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  have hellCrF : ‖(Canon.ellF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖ ≤ N * Pb ^ 2 := by
    have hPCrF : ‖(Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖ ≤ C_f * (4 * Pb) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hPf_bd hCr_bd (norm_nonneg _) hCf.le)
    have h1 := rankOne_comp_div_norm _ _ _ Cr _ hfacF hPhiF_pos hPCrF
    have hC : 8 * C_f ≤ C_st := by
      have : 16 * C_f ≤ C_st := (le_max_right _ _).trans (le_max_left _ _); linarith only [this, hCf]
    have hD : 1 ≤ (a + 1) ^ D_st := Real.one_le_rpow ha1_add hDst0
    calc ‖(Canon.ellF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖
        ≤ (C_f * (4 * Pb)) * (‖(Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a)‖)⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ ≤ (C_f * (4 * Pb)) * (Real.sqrt 2 * a ^ (-(1 : ℝ) / 4) * Pb) := by
          rw [← hinv_F]; exact mul_le_mul_of_nonneg_left hPhiF_inv (by positivity)
      _ ≤ (C_f * (4 * Pb)) * (2 * 1 * Pb) := by gcongr
      _ = (8 * C_f) * Pb ^ 2 := by ring
      _ ≤ (C_st * (a + 1) ^ D_st) * Pb ^ 2 :=
          mul_le_mul_of_nonneg_right (hC.trans (le_mul_of_one_le_right (by positivity) hD)) (sq_nonneg Pb)
  -- (3a) Ordinary frame row bounds `‖ell1‖ + ‖ell2‖ ≤ N * √Pb`
  have hell12 : ‖Canon.ell1 K K' ν β hν1 hν2.le ha‖ + ‖Canon.ell2 K K' ν β hν1 hν2.le ha‖ ≤
      N * Real.sqrt Pb := by
    have hP1 : ‖Canon.riesz1 K K' ν β hν1 hν2.le ha‖ ≤ C_fr * (a + 1) ^ D_fr := (hfr_j 0).2.2.2.2.2.2.1
    have hP2' : ‖Canon.riesz2 K K' ν β hν1 hν2.le ha‖ ≤ C_fr * (a + 1) ^ D_fr := (hfr_j 1).2.2.2.2.2.2.1
    have h1 := rankOne_comp_div_norm _ _ _ (ContinuousLinearMap.id ℂ (H2 a)) _ hfac1 hPhi1_pos
      (by simpa only [ContinuousLinearMap.comp_id] using hP1)
    have h2 := rankOne_comp_div_norm _ _ _ (ContinuousLinearMap.id ℂ (H2 a)) _ hfac2 hPhi2_pos
      (by simpa only [ContinuousLinearMap.comp_id] using hP2')
    simp only [ContinuousLinearMap.comp_id] at h1 h2
    have hC : 4 * C_fr ≤ C_st := by
      have : 16 * C_fr ≤ C_st := (le_max_left _ _).trans (le_max_left _ _); linarith only [this, hCfr1]
    have hD : a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr ≤ (a + 1) ^ D_st := by
      have : a ^ ((1 : ℝ) / 4) ≤ a * a ^ ((1 : ℝ) / 4) := le_mul_of_one_le_left (by positivity) ha1
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans ha_pow_fr
    have he1 : ‖Canon.ell1 K K' ν β hν1 hν2.le ha‖ ≤
        2 * C_fr * (a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) * Real.sqrt Pb := by
      calc ‖Canon.ell1 K K' ν β hν1 hν2.le ha‖
          ≤ (C_fr * (a + 1) ^ D_fr) * (‖(Canon.Phi1 K K' ν β hν1 hν2.le ha : H2 a)‖)⁻¹ := by
            rwa [div_eq_mul_inv] at h1
        _ ≤ (C_fr * (a + 1) ^ D_fr) * (Real.sqrt 2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb) := by
            rw [← hinv_fr (outerScale1 a Pb) (Or.inl rfl)]
            exact mul_le_mul_of_nonneg_left hPhi1_inv (by positivity)
        _ ≤ (C_fr * (a + 1) ^ D_fr) * (2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb) := by gcongr
        _ = 2 * C_fr * (a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) * Real.sqrt Pb := by ring
    have he2 : ‖Canon.ell2 K K' ν β hν1 hν2.le ha‖ ≤
        2 * C_fr * (a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) * Real.sqrt Pb := by
      calc ‖Canon.ell2 K K' ν β hν1 hν2.le ha‖
          ≤ (C_fr * (a + 1) ^ D_fr) * (‖(Canon.Phi2 K K' ν β hν1 hν2.le ha : H2 a)‖)⁻¹ := by
            rwa [div_eq_mul_inv] at h2
        _ ≤ (C_fr * (a + 1) ^ D_fr) * (Real.sqrt 2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb) := by
            rw [← hinv_fr (outerScale2 a Pb) (Or.inr rfl)]
            exact mul_le_mul_of_nonneg_left hPhi2_inv (by positivity)
        _ ≤ (C_fr * (a + 1) ^ D_fr) * (2 * a ^ ((1 : ℝ) / 4) * Real.sqrt Pb) := by gcongr
        _ = 2 * C_fr * (a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) * Real.sqrt Pb := by ring
    calc _ ≤ (4 * C_fr) * (a ^ ((1 : ℝ) / 4) * (a + 1) ^ D_fr) * Real.sqrt Pb := by linarith only [he1, he2]
      _ ≤ C_st * (a + 1) ^ D_st * Real.sqrt Pb :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC hD (by positivity) (by positivity)) (Real.sqrt_nonneg Pb)
  -- (3b) Ordinary fast row bound `‖ellF‖ ≤ N * Pb`
  have hellF : ‖Canon.ellF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N * Pb := by
    have h1 := rankOne_comp_div_norm _ _ _ (ContinuousLinearMap.id ℂ (H2 a)) _ hfacF hPhiF_pos
      (by simpa only [ContinuousLinearMap.comp_id] using hPf_bd)
    simp only [ContinuousLinearMap.comp_id] at h1
    have hC : 2 * C_f ≤ C_st := by
      have : 16 * C_f ≤ C_st := (le_max_right _ _).trans (le_max_left _ _); linarith only [this, hCf]
    have hD : 1 ≤ (a + 1) ^ D_st := Real.one_le_rpow ha1_add hDst0
    calc ‖Canon.ellF K K' ν β hν1 hν2.le ha ρ_f‖
        ≤ C_f * (‖(Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a)‖)⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ ≤ C_f * (Real.sqrt 2 * a ^ (-(1 : ℝ) / 4) * Pb) := by
          rw [← hinv_F]; exact mul_le_mul_of_nonneg_left hPhiF_inv hCf.le
      _ ≤ C_f * (2 * 1 * Pb) := by gcongr
      _ = (2 * C_f) * Pb := by ring
      _ ≤ (C_st * (a + 1) ^ D_st) * Pb :=
          mul_le_mul_of_nonneg_right (hC.trans (le_mul_of_one_le_right (by positivity) hD)) hPb0.le
  have hRown1_mem : ∀ g, Actual.Rown1 K K' ν β hν1 hν2.le ha g ∈ (ouDomain ha).prod (ouDomain ha) := fun g =>
    ((ouDomain ha).prod (ouDomain ha)).neg_mem
      (cauchyRes_T HR (by positivity) hSp1_5 (hRd.continuousOn.mono hSp1_5) hd1_5 g).1
  have hRown2_mem : ∀ g, Actual.Rown2 K K' ν β hν1 hν2.le ha g ∈ (ouDomain ha).prod (ouDomain ha) := fun g =>
    ((ouDomain ha).prod (ouDomain ha)).neg_mem
      (cauchyRes_T HR (by positivity) hSp2_5 (hRd.continuousOn.mono hSp2_5) hd2_5 g).1
  have hRownF_mem : ∀ g, Actual.RownF K K' ν β hν1 hν2.le ha ρ_f g ∈ (ouDomain ha).prod (ouDomain ha) := fun g =>
    ((ouDomain ha).prod (ouDomain ha)).neg_mem
      (cauchyRes_T HR (mul_pos hρ_f hP2) hfast_indep.2.2.2.1 (hRd.continuousOn.mono hfast_indep.2.2.2.1)
        hfast_indep.2.2.2.2 g).1
  exact ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb, hc_prof, hCr_bd,
    hlam1_abs, hlam2_abs, hlamF_abs,
    hRown12_bd, hRownF_bd, hellCr12, hellCrF, hell12, hellF, hPCr12,
    hRown1_mem, hRown2_mem, hRownF_mem, ⟨δ, Hc1⟩⟩

/-- **Track A Item 3b (Part 1) — Lemma `outerrowsv4:static` (`paper.txt` lines 18324–18439)**
instantiated on the constructed `ColdFamily K K'` and named canonical objects `Actual.Rown1/2/F`,
`Actual.burnOp`, `Canon.ell1/2/F`, `Canon.riesz1/2/F`, `Canon.Pb`, `Canon.Ps`, `Canon.a`.

Existential binders: ONLY the real constants `ε_star, ρ_f, C_st, D_st, β_min` and proofs `hν1, hν2`. -/
theorem outerrowsv4_static_actual (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_st D_st β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          1 ≤ C_st ∧ 0 ≤ D_st ∧
          ∀ β ≥ β_min,
            0 < Canon.a K K' ν β ∧
            ∀ (ha : 0 < Canon.a K K' ν β),
              let a := Canon.a K K' ν β
              let Pb := Canon.Pb K K' ν β
              let Cr := Actual.burnOp K K' ν β
              let N := C_st * (a + 1) ^ D_st
              -- (1) `outerrowsv4:ownpole`
              ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ + ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ ≤ N ∧
              ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N / Pb ^ 2 ∧
              -- (2) `outerrowsv4:burning`
              ‖(Canon.ell1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
                ‖(Canon.ell2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N ∧
              ‖(Canon.ellF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖ ≤ N * Pb ^ 2 ∧
              -- (3) Ordinary row bounds
              ‖Canon.ell1 K K' ν β hν1 hν2.le ha‖ + ‖Canon.ell2 K K' ν β hν1 hν2.le ha‖ ≤
                N * Real.sqrt Pb ∧
              ‖Canon.ellF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N * Pb ∧
              -- (4) Frame burning projection bounds
              ‖(Canon.riesz1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
                ‖(Canon.riesz2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N / Real.sqrt Pb := by
  obtain ⟨ε_star, hε, hbun⟩ := outer_static_and_C1_bundle hF
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, ρ_f, C_st, D_st, β_min, hΩ₁, hρ_f, hρ_lt, hCst1, hDst0, hβ_all⟩ := hbun hL1 hL2
  refine ⟨hν1, hν2, ρ_f, C_st, D_st, β_min, hΩ₁, hρ_f, hρ_lt, hCst1, hDst0, fun β hβ => ?_⟩
  obtain ⟨ha_ex, hβ_at⟩ := hβ_all β hβ
  refine ⟨ha_ex, fun ha => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, _, _, _, _⟩ := hβ_at ha
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end OuterRowsStaticActual

/-! ### Section 4: Adjoint Graph Bounds, Left Derivative Action, and Headline Theorem `outerrowsv4_derivative_actual` (`outerrowsv4:derivative`) -/

section OuterRowsDerivativeActual

variable {K K' : ℝ → ℝ → ℝ}

/-- Inner product conjugation identity in `L²(ouMeasure a)`: `⟨star w, u⟩ = conj ⟨w, star u⟩`. -/
lemma inner_star_eq_conj {a : ℝ} (w u : Lp ℂ 2 (ouMeasure a)) :
    inner ℂ (star w) u = conj (inner ℂ w (star u)) := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star w, Lp.coeFn_star u] with x hw hu
  rw [hw, hu]
  simp only [Pi.star_apply, RCLike.inner_apply, Complex.star_def, map_mul, starRingEnd_self_apply]

/-- A real bounded functional `ψ : H2 a →L[ℂ] ℂ` (`ψ (star g) = conj (ψ g)`) has real Riesz
densities `star (rieszRowU ψ) = rieszRowU ψ` and `star (rieszRowV ψ) = rieszRowV ψ`, each of norm
`≤ ‖ψ‖`. -/
lemma rieszRow_star_and_norm {a : ℝ} {ψ : H2 a →L[ℂ] ℂ}
    (hstar : ∀ g : H2 a, ψ (star g) = conj (ψ g)) :
    star (Canon.rieszRowU ψ) = Canon.rieszRowU ψ ∧
    star (Canon.rieszRowV ψ) = Canon.rieszRowV ψ ∧
    ‖Canon.rieszRowU ψ‖ ≤ ‖ψ‖ ∧
    ‖Canon.rieszRowV ψ‖ ≤ ‖ψ‖ := by
  have hst0 : star (0 : Lp ℂ 2 (ouMeasure a)) = 0 := by
    have h := congrArg Prod.fst (Prod_Lp_star_smul (a := a) 0 (0 : H2 a))
    simpa using h
  have h1 : star (Canon.rieszRowU ψ) = Canon.rieszRowU ψ := by
    refine ext_inner_right ℂ fun u => ?_
    rw [inner_star_eq_conj]
    have ha1 := Canon.rieszRow_spec ψ (star u, 0)
    have ha2 := Canon.rieszRow_spec ψ (u, 0)
    simp only [inner_zero_right, add_zero] at ha1 ha2
    rw [← ha1, ← ha2]
    have hst : (star u, (0 : Lp ℂ 2 (ouMeasure a))) = star (u, 0) :=
      Prod.ext rfl hst0.symm
    rw [hst, hstar, starRingEnd_self_apply]
  have h2 : star (Canon.rieszRowV ψ) = Canon.rieszRowV ψ := by
    refine ext_inner_right ℂ fun v => ?_
    rw [inner_star_eq_conj]
    have ha1 := Canon.rieszRow_spec ψ (0, star v)
    have ha2 := Canon.rieszRow_spec ψ (0, v)
    simp only [inner_zero_right, zero_add] at ha1 ha2
    rw [← ha1, ← ha2]
    have hst : ((0 : Lp ℂ 2 (ouMeasure a)), star v) = star (0, v) :=
      Prod.ext hst0.symm rfl
    rw [hst, hstar, starRingEnd_self_apply]
  have hn1 : ‖Canon.rieszRowU ψ‖ ≤ ‖ψ‖ := by
    by_cases h0 : ‖Canon.rieszRowU ψ‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖Canon.rieszRowU ψ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖Canon.rieszRowU ψ‖ ^ 2 ≤ ‖ψ‖ * ‖Canon.rieszRowU ψ‖ := by
        have heq := Canon.rieszRow_spec ψ (Canon.rieszRowU ψ, 0)
        simp only [inner_zero_right, add_zero, inner_self_eq_norm_sq_to_K] at heq
        have hn := congrArg (‖·‖) heq
        simp only [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hn
        rw [← hn]
        exact (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) (norm_nonneg _))
      nlinarith only [hsq, hpos]
  have hn2 : ‖Canon.rieszRowV ψ‖ ≤ ‖ψ‖ := by
    by_cases h0 : ‖Canon.rieszRowV ψ‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖Canon.rieszRowV ψ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖Canon.rieszRowV ψ‖ ^ 2 ≤ ‖ψ‖ * ‖Canon.rieszRowV ψ‖ := by
        have heq := Canon.rieszRow_spec ψ (0, Canon.rieszRowV ψ)
        simp only [inner_zero_right, zero_add, inner_self_eq_norm_sq_to_K] at heq
        have hn := congrArg (‖·‖) heq
        simp only [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hn
        rw [← hn]
        exact (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) (norm_nonneg _))
      nlinarith only [hsq, hpos]
  exact ⟨h1, h2, hn1, hn2⟩

/-- **Exact burning-integral identity for any real bounded functional `ψ` with Riesz densities in
`ouDomain ha`**: `∫₀^∞ m E (-wu + ν⁻¹ wv)² ≤ ‖ψ ∘ R10.burnSource ν Pr‖²` (and the integrand is
integrable on `Ioi 0`). Reused in `ActualK7.lean`. -/
lemma burning_integral_le_opNorm_sq {a ν : ℝ} (ha : 0 < a) (_hν0 : 0 < ν) (Pr : CoupledProfile)
    (ψ : H2 a →L[ℂ] ℂ) (wu wv : ouDomain ha)
    (hrep : ∀ g : H2 a, ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu)
    (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv) :
    let s : ℝ → ℝ := fun x => -(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
      ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re
    IntegrableOn (fun x => gw a x * Pr.E x * s x ^ 2) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), gw a x * Pr.E x * s x ^ 2 ≤ ‖ψ.comp (R10.burnSource ν Pr)‖ ^ 2 := by
  intro s
  let g : Lp ℂ 2 (ouMeasure a) := Pr.SE.op (-(wu : Lp ℂ 2 (ouMeasure a)) + ((ν⁻¹ : ℝ) : ℂ) • (wv : Lp ℂ 2 (ouMeasure a)))
  have hg_ae : (g : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((Real.sqrt (Pr.E x) * s x : ℝ) : ℂ) := by
    filter_upwards [Pr.SE.op_ae (μ := ouMeasure a) (-(wu : Lp ℂ 2 (ouMeasure a)) + ((ν⁻¹ : ℝ) : ℂ) • (wv : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_add (-(wu : Lp ℂ 2 (ouMeasure a))) (((ν⁻¹ : ℝ) : ℂ) • (wv : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_neg (wu : Lp ℂ 2 (ouMeasure a)),
      Lp.coeFn_smul (((ν⁻¹ : ℝ) : ℂ)) (wv : Lp ℂ 2 (ouMeasure a)),
      real_rep ha wu hwu, real_rep ha wv hwv] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, Pi.neg_apply, h4, Pi.smul_apply, h5, h6]
    simp only [CoupledProfile.SE, s, smul_eq_mul]; push_cast; ring
  have hint_g : IntegrableOn (fun x => gw a x * Pr.E x * s x ^ 2) (Ioi 0) := by
    have hmem := Lp.memLp g
    have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    unfold ouMeasure at hint
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
    have hwd := (ae_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal).mp hg_ae
    refine hint.congr ?_
    filter_upwards [hwd] with x hx
    have hgx : (g : ℝ → ℂ) x = ((Real.sqrt (Pr.E x) * s x : ℝ) : ℂ) :=
      hx (ENNReal.ofReal_pos.mpr (ouW_pos a x)).ne'
    change ‖(g : ℝ → ℂ) x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal = gw a x * Pr.E x * s x ^ 2
    rw [hgx, Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.toReal_ofReal (ouW_pos a x).le,
      ouW_eq_gw, mul_pow, Real.sq_sqrt (Pr.hE0 x)]
    ring
  have hnorm_eq : ‖g‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gw a x * Pr.E x * s x ^ 2 := by
    rw [norm_sq_of_real_rep g hg_ae]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (Pr.hE0 x)]; ring
  have hinner : ∀ h : Lp ℂ 2 (ouMeasure a), inner ℂ g h = ψ (R10.burnSource ν Pr h) := fun h => by
    dsimp only [g]
    rw [mult_inner_symm Pr.SE, inner_add_left, inner_neg_left, inner_smul_left,
      Complex.conj_ofReal, hrep (R10.burnSource ν Pr h)]
    change -(inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op h)) +
      ((ν⁻¹ : ℝ) : ℂ) * inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op h) =
      inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) (-Pr.SE.op h) +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) ((ν : ℂ)⁻¹ • Pr.SE.op h)
    rw [inner_neg_right, inner_smul_right, Complex.ofReal_inv]
  have hg_le : ‖g‖ ≤ ‖ψ.comp (R10.burnSource ν Pr)‖ := by
    by_cases h0 : ‖g‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖g‖ ^ 2 ≤ ‖ψ.comp (R10.burnSource ν Pr)‖ * ‖g‖ := by
        have h1 : ‖inner ℂ g g‖ = ‖g‖ ^ 2 := by
          simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
            abs_of_nonneg (norm_nonneg g)]
        rw [← h1, hinner g]
        exact (ψ.comp (R10.burnSource ν Pr)).le_opNorm g
      nlinarith only [hsq, hpos]
  exact ⟨hint_g, hnorm_eq ▸ pow_le_pow_left₀ (norm_nonneg g) hg_le 2⟩

set_option maxHeartbeats 3200000 in
/-- **Shared left-derivative profile bundle** (reused in `outerrowsv4_derivative_actual` and
`ActualK7.outerdiagv4_theorem_actual`): given ANY real bounded functional `ψ : H2 a →L[ℂ] ℂ`
whose Riesz densities `(wu, wv)` lie in `ouDomain ha` with bounds `‖ψ‖ ≤ K_n (a+1)^k_n`,
`‖D* wu‖ + ‖D* wv‖ ≤ K_g (a+1)^k_g`, and burning bound `‖ψ ∘ burnOp‖ ≤ K_b (a+1)^k_b / Ps`,
returns `‖ψ (β₀ • Canon.LdomDeriv β₀ w)‖ ≤ C_left (a+1)^k_left ‖dom0Incl w‖`! -/
theorem left_action_profile_bundle (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ Cq_m : ℝ, 0 < Cq_m ∧ ∃ β_lp : ℝ, ∀ β₀ ≥ β_lp,
      ∀ (ha₀ : 0 < Canon.a K K' ν β₀),
        let a := Canon.a K K' ν β₀
        let Ps := Canon.Ps K K' ν β₀
        let Pr := Canon.prof K K' ν β₀
        800 ≤ a ∧ 100 ≤ Ps ∧
        (∀ x, 0 < x → Pr.E x ≤ Ps ^ 2) ∧
        (∀ x, 0 < x → Pr.F x ^ 2 ≤ (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps) ^ 2 * Pr.E x) ∧
        ∀ {K_g K_n K_b : ℝ} {k_g k_n k_b : ℕ},
          0 ≤ K_g → 0 ≤ K_n → 0 ≤ K_b →
          ∀ {ψ : H2 a →L[ℂ] ℂ},
          (∀ g : H2 a, ψ (star g) = conj (ψ g)) →
          ∀ (hwu : Canon.rieszRowU ψ ∈ ouDomain ha₀)
            (hwv : Canon.rieszRowV ψ ∈ ouDomain ha₀),
          ‖ψ‖ ≤ K_n * (a + 1) ^ k_n →
          ‖DstarOp ha₀ ⟨Canon.rieszRowU ψ, hwu⟩‖ + ‖DstarOp ha₀ ⟨Canon.rieszRowV ψ, hwv⟩‖ ≤
            K_g * (a + 1) ^ k_g →
          ‖ψ.comp (Actual.burnOp K K' ν β₀)‖ ≤ K_b * (a + 1) ^ k_b / Ps →
          ∀ (w : dom0Submodule ha₀),
          ‖ψ (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤
            ((21 / 10) * K_g + 11 * K_n + 3 * 10 ^ 9 * (1 + Cq_m) * K_b) *
              (a + 1) ^ (max (max k_g k_n) (k_b + 9)) * ‖dom0Incl ha₀ w‖ := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨Cq_m, hCqm0, β_dm, hdm⟩ := directHyp_family_max hF
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  obtain ⟨A_thr, hA_thr⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (max (102000 * 10) (10 * Cq_m + 1)) (1 / 4) 1 (by norm_num))
  obtain ⟨β_a, hβ_a⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max A_thr 800))
  refine ⟨Cq_m, hCqm0, max (max (β_asm + 1) β_dm) (max β_st β_a), fun β₀ hβ₀ ha₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβ_asm, hβ_dm⟩, ⟨hβ_st, hβ_a'⟩⟩ := hβ₀
  have hβ_asm_lt : β_asm < β₀ := by linarith only [hβ_asm]
  obtain ⟨ha800, hc_prof, hPEc, _, hμpos, hμle1, hPs0, hPb0, _, hPb_le_2Ps, _⟩ := (hst β₀ hβ_st).2 ha₀
  obtain ⟨ξm_d, hξm_d0, hξm_d_max, hDir_m⟩ := hdm β₀ hβ_dm ν hν1 hν2
  obtain ⟨_, _, _, _, _, _, _, _, hvel, _, _, _, hPmax_asm, _⟩ := hasm β₀ hβ_asm_lt.le
  obtain ⟨ξm_a, hξm_a0, hξm_a_max, _, _, _, _, hWR_deriv, _, _, hF_hot_asm, hEF_far_asm⟩ := hPmax_asm
  let a := Canon.a K K' ν β₀
  let Ps := Canon.Ps K K' ν β₀
  let Pr := Canon.prof K K' ν β₀
  have hPs_d_eq : asmP K K' β₀ ν (mZero K K' β₀ ν) ξm_d = Ps := (Ps_eq_of_maximizer hξm_d0 hξm_d_max).symm
  have hP_eq_Ps : Real.sqrt (2 * Real.exp (ProfileC1.refW K K' ν β₀ ξm_a) / ν) = Ps :=
    (Ps_eq_of_maximizer hξm_a0 hξm_a_max).symm
  have hDir0 : DirectHyp a ν Pr.μ Ps innerC0 Cq_m Pr.E Pr.F (ProfileC1.refF K K' ν β₀)
      (asmF' K K' β₀ ν (mZero K K' β₀ ν)) := by
    rw [← hPs_d_eq, hc_prof.1, hc_prof.2.1, hc_prof.2.2]; exact hDir_m
  have hPs100 : 100 ≤ Ps := by linarith only [P_large hDir0.ha hDir0.hPa.1]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have ha_ge : max A_thr 800 ≤ a := hβ_a β₀ hβ_a'
  have hexp_Ps : Real.exp (a / 4) ≤ Ps := by
    obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
    have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    have he4 : 8 ≤ Real.exp (a / 4) := by have := Real.add_one_le_exp (a / 4); linarith only [this, ha800]
    have hsq : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by rw [← Real.exp_add]; congr 1; ring
    nlinarith only [hPb_le_2Ps, hPlo, hsa, he4, hsq, Real.exp_pos (a / 4)]
  have hCq_Ps : Cq_m ≤ Ps := by
    have h1 := hA_thr a ((le_max_left A_thr 800).trans ha_ge)
    have h2 : Cq_m ≤ (max (102000 * 10) (10 * Cq_m + 1)) * (a + 1) ^ (1 : ℕ) := by
      have : 10 * Cq_m + 1 ≤ max (102000 * 10) (10 * Cq_m + 1) := le_max_right _ _
      rw [pow_one]; nlinarith only [this, ha1, hCqm0]
    rw [show (1 / 4 : ℝ) * a = a / 4 by ring] at h1
    exact h2.trans (h1.trans hexp_Ps)
  have hPs_exp50 : 102000 * Ps * Real.exp (-(Ps / 50)) ≤ 1 := by
    have h1 : Ps ≥ 50 * 20 := by
      have : Real.exp (a / 4) ≥ a / 4 + 1 := Real.add_one_le_exp (a / 4)
      have hsq : Real.exp (a / 4) ≥ (a / 4) ^ 2 / 2 := by
        have := Real.pow_div_factorial_le_exp (a / 4) (by positivity) 2
        norm_num [Nat.factorial] at this; exact this
      nlinarith only [hsq, hexp_Ps, ha800]
    -- Use `(Ps/50)^4 / 24 ≤ exp (Ps/50)` and `Ps ≥ 1000`
    have h4 := Real.pow_div_factorial_le_exp (Ps / 50) (by positivity) 4
    norm_num [Nat.factorial] at h4
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    have hpoly : 102000 * Ps ≤ (Ps / 50) ^ 4 / 24 := by
      have hPs1000 : 1000 ≤ Ps := by linarith only [h1]
      have hcube : (1000 : ℝ) ^ 3 ≤ Ps ^ 3 := pow_le_pow_left₀ (by norm_num) hPs1000 3
      have h4_eq : (Ps / 50) ^ 4 / 24 = Ps * (Ps ^ 3 / 150000000) := by ring
      rw [h4_eq]
      have : 102000 ≤ Ps ^ 3 / 150000000 := by
        -- Wait: `1000^3 / 150000000 = 1000/150 ≈ 6.67` — NOT `102000`! Need `Ps ≥ 40000` (we have `Ps ≥ (a/4)^3 / 6 ≥ 200^3 / 6 > 10^6`!!)!
        have h3 := Real.pow_div_factorial_le_exp (a / 4) (by positivity) 3
        norm_num [Nat.factorial] at h3
        have hPs106 : 10 ^ 6 ≤ Ps := by
          have ha200 : (200 : ℝ) ≤ a / 4 := by linarith only [ha800]
          have h200 : (200 : ℝ) ^ 3 ≤ (a / 4) ^ 3 := pow_le_pow_left₀ (by norm_num) ha200 3
          linarith only [h3, h200, hexp_Ps]
        have hcube' : (10 ^ 6 : ℝ) ^ 3 ≤ Ps ^ 3 := pow_le_pow_left₀ (by positivity) hPs106 3
        linarith only [hcube']
      nlinarith only [this, hPs0]
    exact hpoly.trans h4
  have hE_le : ∀ x, 0 < x → Pr.E x ≤ Ps ^ 2 := fun x hx => by
    have h1 := (hDir0.hE x hx.le).2
    nlinarith only [h1, hν2, sq_nonneg Ps]
  have hF_le : ∀ x, 0 < x → Pr.F x ^ 2 ≤ (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps) ^ 2 * Pr.E x := fun x hx => by
    have hEf2 := hDir0.Ef2_le hCqm0.le hx.le
    have hFx : Pr.F x = Pr.E x * ProfileC1.refF K K' ν β₀ x := by
      rw [congrFun hc_prof.2.2 x, hc_prof.1, max_eq_left hx.le]; rfl
    rw [hFx, mul_pow]
    have h1 : Pr.E x ^ 2 * ProfileC1.refF K K' ν β₀ x ^ 2 =
        (Pr.E x * ProfileC1.refF K K' ν β₀ x ^ 2) * Pr.E x := by ring
    rw [h1]
    have hcoeff : 10 ^ 4 * (1 + Cq_m) ^ 2 * (a + 1) ^ 14 * Ps ^ 2 =
        (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps) ^ 2 := by ring
    rw [← hcoeff]
    exact mul_le_mul_of_nonneg_right hEf2 (Pr.hE0 x)
  have hE_xc0 : ∀ s ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))), Pr.E s ≤ Cq_m * Ps ^ 2 * (Ps ^ 100)⁻¹ := fun s hs => by
    have h := hDir0.hH4 s hs
    rwa [Real.exp_neg, show 100 * Real.log Ps = ((100 : ℕ) : ℝ) * Real.log Ps by norm_num,
      Real.exp_nat_mul, Real.exp_log hPs0] at h
  have hE_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ :=
    fun t ht ξ => (hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ |>.1
  have hR_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ :=
    fun t ht ξ => (hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ |>.2
  have hW_pt_all : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β₀ := fun ξ hξ =>
    (((hFW_pt ξ hξ).2.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds hβ_asm_lt)).differentiableAt one_ne_zero
  have ha_vel0 : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 21 / 10 :=
    abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩
  have hW_deriv0 : ∀ ξ ≥ 0, |β₀ * deriv (fun t => ProfileC1.refW K K' ν t ξ) β₀| ≤
      1000 * (1 + max 0 (-(innerC0 + Ps * (ξ - 1)))) := fun ξ hξ => by
    rw [← hP_eq_Ps]; exact (hWR_deriv ξ hξ).1
  have hR_deriv0 : ∀ ξ ≥ 0, |β₀ * deriv (fun t => ProfileC1.refR K K' ν t ξ) β₀| ≤
      51000 * (1 + |innerC0 + Ps * (ξ - 1)|) * ProfileC1.refR K K' ν β₀ ξ := fun ξ hξ => by
    rw [← hP_eq_Ps]; exact (hWR_deriv ξ hξ).2
  have hF_hot0 : ∀ ξ, 20 ≤ innerC0 + Ps * (ξ - 1) → ξ ≤ 2 →
      ProfileC1.refF K K' ν β₀ ξ ≤ 23 * Real.exp (-((innerC0 + Ps * (ξ - 1) - 20) / 50)) := fun ξ h1 h2 => by
    rw [← hP_eq_Ps] at h1 ⊢; exact hF_hot_asm ξ h1 h2
  have hEF_far0 : ∀ ξ ≥ 2, ProfileC1.refE K K' ν β₀ ξ * ProfileC1.refF K K' ν β₀ ξ ≤
      Real.exp (-(Ps / 50)) / (1 + ξ) := fun ξ hξ => by
    rw [← hP_eq_Ps]; exact hEF_far_asm ξ hξ
  have hPE_ref0 : ∀ x ≥ 0, Pr.E x = ProfileC1.refE K K' ν β₀ x := fun x hx => by
    rw [hc_prof.1]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx]
  refine ⟨ha800, hPs100, hE_le, hF_le, ?_⟩
  intro K_g K_n K_b k_g k_n k_b hKg0 hKn0 hKb0 ψ hstar hwu hwv hψn hDstar hburn w
  obtain ⟨hst_u, hst_v, _, _⟩ := rieszRow_star_and_norm hstar
  obtain ⟨hbi_int, hbi_le⟩ := burning_integral_le_opNorm_sq ha₀ hν0 Pr ψ
    ⟨Canon.rieszRowU ψ, hwu⟩ ⟨Canon.rieszRowV ψ, hwv⟩ (Canon.rieszRow_spec ψ) hst_u hst_v
  have hCr_eq : Actual.burnOp K K' ν β₀ = R10.burnSource ν Pr := burnOp_eq_canon_burnSource hc_prof
  have hcomp_eq : ψ.comp (R10.burnSource ν Pr) = ψ.comp (Actual.burnOp K K' ν β₀) :=
    congrArg ψ.comp hCr_eq.symm
  rw [hcomp_eq] at hbi_le
  have hburn_sq : ∫ x in Ioi (0 : ℝ), gw a x * Pr.E x *
      (-(ouRep ha₀ (Canon.rieszRowU ψ) x).re + ν⁻¹ * (ouRep ha₀ (Canon.rieszRowV ψ) x).re) ^ 2 ≤
      K_b ^ 2 * (a + 1) ^ (2 * k_b) * Ps⁻¹ ^ 2 := by
    refine hbi_le.trans ((pow_le_pow_left₀ (norm_nonneg _) hburn 2).trans (le_of_eq ?_))
    rw [div_eq_mul_inv, mul_pow, mul_pow, ← pow_mul]; ring
  have hBprod : Ps⁻¹ * Ps ≤ (1 : ℝ) * (a + 1) ^ (0 : ℕ) := by
    rw [inv_mul_cancel₀ hPs0.ne', pow_zero, mul_one]
  have hact := central_left_action_at (K := K) (K' := K')
    (a := a) (ν := ν) (β₁ := β_asm) (β := β₀) (Ps := Ps) (Cq := Cq_m)
    (K_g := K_g) (K_n := K_n) (K_b := K_b ^ 2)
    (k_g := k_g) (k_n := k_n) (k_b := 2 * k_b)
    (B_scale := Ps⁻¹) (B_prod := 1) (k_prod := 0)
    (ψ := ψ) (wu := ⟨Canon.rieszRowU ψ, hwu⟩) (wv := ⟨Canon.rieszRowV ψ, hwv⟩)
    ha800 hν1 hν2 hβ_asm_lt hCqm0 hCq_Ps hPs_exp50 hKg0 hKn0 (inv_nonneg.mpr hPs0.le) zero_le_one hBprod
    hE_cd hR_cd hE_val_all hR_val_all hW_pt_all ha_vel0 hvel.2.2.1 hW_deriv0 hR_deriv0 hF_hot0 hEF_far0
    Pr hPEc hPE_ref0 hE_xc0 hc_prof.2.1 (by rw [hc_prof.2.1]; exact hμpos.le) (by rw [hc_prof.2.1]; exact hμle1) hDir0
    hst_u hst_v (Canon.rieszRow_spec ψ) hψn hDstar
    (row_dil_pairing ha₀ ψ ⟨Canon.rieszRowU ψ, hwu⟩ ⟨Canon.rieszRowV ψ, hwv⟩ (Canon.rieszRow_spec ψ))
    hbi_int hburn_sq w
  have hsq : Real.sqrt (max (K_b ^ 2) 0) = K_b := by
    rw [max_eq_left (sq_nonneg K_b), Real.sqrt_sq hKb0]
  have hk_le : (2 * k_b + 1) / 2 + 0 + 8 ≤ k_b + 9 := by omega
  have hpow_le : (a + 1) ^ max (max k_g k_n) ((2 * k_b + 1) / 2 + 0 + 8) ≤
      (a + 1) ^ max (max k_g k_n) (k_b + 9) :=
    pow_le_pow_right₀ ha1_add (max_le_max_left _ hk_le)
  rw [hsq, mul_one] at hact
  change ‖ψ (β₀ • physOpDomDeriv K K' ν (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) β₀ w)‖ ≤ _
  exact hact.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm_nonneg _))

/-- Point-level adjoint domain membership and dilation graph bound for any real eigenrow `ψ` of
`Canon.L` with eigenvalue `lam : ℝ`. -/
lemma eigenrow_adjoint_graph_at {ν β lam Nψ Bψ Cq_m : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha₀ : 0 < Canon.a K K' ν β) (ha800 : 800 ≤ Canon.a K K' ν β)
    (hc_prof : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hPs0 : 0 < Canon.Ps K K' ν β) (hCq0 : 0 ≤ Cq_m)
    (hE_le : ∀ x, 0 < x → (Canon.prof K K' ν β).E x ≤ Canon.Ps K K' ν β ^ 2)
    (hF_le : ∀ x, 0 < x → (Canon.prof K K' ν β).F x ^ 2 ≤
      (100 * (1 + Cq_m) * (Canon.a K K' ν β + 1) ^ 7 * Canon.Ps K K' ν β) ^ 2 * (Canon.prof K K' ν β).E x)
    (hμ1 : |(Canon.prof K K' ν β).μ| ≤ 1)
    {ψ : H2 (Canon.a K K' ν β) →L[ℂ] ℂ}
    (hstar : ∀ g, ψ (star g) = conj (ψ g))
    (hleft : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
      ψ (Canon.L K K' ν β hν1 hν2.le ha₀ U) = (lam : ℂ) * ψ (U : H2 (Canon.a K K' ν β)))
    (hNψ0 : 0 ≤ Nψ) (hBψ0 : 0 ≤ Bψ)
    (hψn : ‖ψ‖ ≤ Nψ) (hψCr : ‖ψ.comp (Actual.burnOp K K' ν β)‖ ≤ Bψ) :
    let a := Canon.a K K' ν β
    let Ps := Canon.Ps K K' ν β
    ∃ (hwu : Canon.rieszRowU ψ ∈ ouDomain ha₀) (hwv : Canon.rieszRowV ψ ∈ ouDomain ha₀),
      ‖DstarOp ha₀ ⟨Canon.rieszRowU ψ, hwu⟩‖ + ‖DstarOp ha₀ ⟨Canon.rieszRowV ψ, hwv⟩‖ ≤
        16 * Nψ + 14 / a * ((|lam| + 1) * Nψ + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Bψ) := by
  intro a Ps
  have hν0 : 0 < ν := by linarith only [hν1]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  let Pr := Canon.prof K K' ν β
  obtain ⟨hst_u, hst_v, hnu, hnv⟩ := rieszRow_star_and_norm hstar
  have hadj_u := row_adjoint_fuel ha₀ hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) ψ
    (Canon.rieszRowU ψ) (Canon.rieszRowV ψ) lam hleft (Canon.rieszRow_spec ψ)
  have hadj_v := row_adjoint_thermal ha₀ hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) ψ
    (Canon.rieszRowU ψ) (Canon.rieszRowV ψ) lam hleft (Canon.rieszRow_spec ψ)
  obtain ⟨hwu, _, _, _⟩ := free_adjoint_graph ha₀ hν1 hν2.le (Canon.rieszRowU ψ) _ hadj_u
  obtain ⟨hwv, _, _, _⟩ := free_adjoint_graph ha₀ (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl
    (Canon.rieszRowV ψ) _ (fun u => by rw [freeOp_one]; exact hadj_v u)
  obtain ⟨hbi_int, hbi_le⟩ := burning_integral_le_opNorm_sq ha₀ hν0 Pr ψ
    ⟨Canon.rieszRowU ψ, hwu⟩ ⟨Canon.rieszRowV ψ, hwv⟩ (Canon.rieszRow_spec ψ) hst_u hst_v
  have hCr_eq : Actual.burnOp K K' ν β = R10.burnSource ν Pr := burnOp_eq_canon_burnSource hc_prof
  have hcomp_eq : ψ.comp (R10.burnSource ν Pr) = ψ.comp (Actual.burnOp K K' ν β) :=
    congrArg ψ.comp hCr_eq.symm
  rw [hcomp_eq] at hbi_le
  have hB2 : ∫ x in Ioi (0 : ℝ), gw a x * Pr.E x *
      (-(ouRep ha₀ (Canon.rieszRowU ψ) x).re + ν⁻¹ * (ouRep ha₀ (Canon.rieszRowV ψ) x).re) ^ 2 ≤ Bψ ^ 2 :=
    hbi_le.trans (pow_le_pow_left₀ (norm_nonneg _) hψCr 2)
  obtain ⟨hDu, _, hDv, _⟩ := row_adjoint_graph ha₀ hν1 hν2 Pr ψ
    ⟨Canon.rieszRowU ψ, hwu⟩ ⟨Canon.rieszRowV ψ, hwv⟩ lam hleft (Canon.rieszRow_spec ψ) hst_u hst_v
    hPs0.le (by positivity) hBψ0 hE_le hF_le hbi_int hB2 (hnu.trans hψn) (hnv.trans hψn)
  refine ⟨hwu, hwv, ?_⟩
  have hcE_le : Ps ≤ 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps := by
    have h1 : (1 : ℝ) ≤ 100 * (1 + Cq_m) * (a + 1) ^ 7 := by
      have : (1 : ℝ) ≤ (a + 1) ^ 7 := one_le_pow₀ ha1_add
      nlinarith only [this, hCq0]
    nlinarith only [h1, hPs0]
  have h1 : (|lam| + |Pr.μ|) * Nψ + Ps * Bψ ≤
      (|lam| + 1) * Nψ + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Bψ := by
    have ha' : (|lam| + |Pr.μ|) * Nψ ≤ (|lam| + 1) * Nψ :=
      mul_le_mul_of_nonneg_right (by linarith only [hμ1]) hNψ0
    have hb' : Ps * Bψ ≤ 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Bψ :=
      mul_le_mul_of_nonneg_right hcE_le hBψ0
    linarith only [ha', hb']
  have h2 : |lam| * Nψ + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Bψ ≤
      (|lam| + 1) * Nψ + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Bψ := by nlinarith only [hNψ0]
  have hdiv0 : 0 ≤ 7 / a := div_nonneg (by norm_num) ha₀.le
  have h3 := mul_le_mul_of_nonneg_left h1 hdiv0
  have h4 := mul_le_mul_of_nonneg_left h2 hdiv0
  have h14 : 14 / a * ((|lam| + 1) * Nψ + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Bψ) =
      7 / a * ((|lam| + 1) * Nψ + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Bψ) +
      7 / a * ((|lam| + 1) * Nψ + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Bψ) := by ring
  linarith only [hDu, hDv, h3, h4, h14]

set_option maxHeartbeats 3200000 in
/-- **Track A Item 3b (Part 2) — Theorem `outerrowsv4:derivative` (`paper.txt` lines 18441–18512)**
instantiated on the constructed `ColdFamily K K'` and named canonical objects `Actual.ell1D/2D/FD`,
`Canon.ell1/2/F`, `Canon.ell1dom/2dom/Fdom`, `Canon.riesz1/2/F`, `Canon.LdomDeriv`, `Canon.Pb`, `Canon.a`.

Proves ALL assertions of Theorem `outerrowsv4:derivative`:
1. Adjoint domain membership `Canon.rieszRowU/V (Canon.ell1/2/F) ∈ ouDomain ha₀`, exact dilation
   characterization `Actual.ell_jD w = Canon.ell_j (-dilProd ha₀ w)` on `(ouDomain ha₀)²`, and
   uniqueness of `Actual.ell1D/2D/FD`;
2. Actual density graph bounds `‖Actual.ell1D‖ + ‖Actual.ell2D‖ ≤ C * (a + 1) ^ D * Pb` and
   `‖Actual.ellFD‖ ≤ C * (a + 1) ^ D * Pb ^ 3`;
3. Differentiated-operator row bounds `‖Canon.ell_{1,2} (β₀ • Canon.LdomDeriv β₀ w)‖ ≤ C(a+1)^D Pb ‖w‖`
   and `‖Canon.ellF (β₀ • Canon.LdomDeriv β₀ w)‖ ≤ C(a+1)^D Pb³ ‖w‖`;
4. (`outerrowsv4:result`): complementary physical outer-row derivative bounds
   `‖(β₀ • deriv ell_j_dom β₀).comp (1 - riesz_j)‖ ≤ C * (a + 1) ^ D * Pb` for all three outer
   modes `j = 1, 2, f`.

Existential binders: ONLY the real constants `ε_star, ρ_f, C_der, D_der, β_min` and proofs `hν1, hν2`. -/
theorem outerrowsv4_derivative_actual (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_der D_der β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          1 ≤ C_der ∧ 0 ≤ D_der ∧
          ∀ β₀ ≥ β_min,
            0 < Canon.a K K' ν β₀ ∧
            ∀ (ha₀ : 0 < Canon.a K K' ν β₀),
              let a := Canon.a K K' ν β₀
              let Pb := Canon.Pb K K' ν β₀
              let N := C_der * (a + 1) ^ D_der
              let e1 := Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀
              let e2 := Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀
              let eF := Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f
              -- (1) Adjoint domain membership & characterization/uniqueness of `Actual.ell1D/2D/FD`
              Canon.rieszRowU e1 ∈ ouDomain ha₀ ∧ Canon.rieszRowV e1 ∈ ouDomain ha₀ ∧
              Canon.rieszRowU e2 ∈ ouDomain ha₀ ∧ Canon.rieszRowV e2 ∈ ouDomain ha₀ ∧
              Canon.rieszRowU eF ∈ ouDomain ha₀ ∧ Canon.rieszRowV eF ∈ ouDomain ha₀ ∧
              (∀ w : (ouDomain ha₀).prod (ouDomain ha₀),
                Actual.ell1D K K' ν β₀ hν1 hν2.le ha₀ (w : H2 a) = e1 (-dilProd ha₀ w) ∧
                Actual.ell2D K K' ν β₀ hν1 hν2.le ha₀ (w : H2 a) = e2 (-dilProd ha₀ w) ∧
                Actual.ellFD K K' ν β₀ hν1 hν2.le ha₀ ρ_f (w : H2 a) = eF (-dilProd ha₀ w)) ∧
              -- (2) Actual density graph bounds
              ‖Actual.ell1D K K' ν β₀ hν1 hν2.le ha₀‖ + ‖Actual.ell2D K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N * Pb ∧
              ‖Actual.ellFD K K' ν β₀ hν1 hν2.le ha₀ ρ_f‖ ≤ N * Pb ^ 3 ∧
              -- (3) Differentiated-operator row bounds
              (∀ w : dom0Submodule ha₀,
                ‖e1 (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤ N * Pb * ‖dom0Incl ha₀ w‖ ∧
                ‖e2 (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤ N * Pb * ‖dom0Incl ha₀ w‖ ∧
                ‖eF (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤ N * Pb ^ 3 * ‖dom0Incl ha₀ w‖) ∧
              -- (4) (`outerrowsv4:result`) Complementary physical outer-row derivative bounds for `j = 1, 2, f`
              ‖(β₀ • deriv (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) β₀).comp
                  (ContinuousLinearMap.id ℂ (H2 a) - Canon.riesz1 K K' ν β₀ hν1 hν2.le ha₀)‖ ≤ N * Pb ∧
              ‖(β₀ • deriv (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) β₀).comp
                  (ContinuousLinearMap.id ℂ (H2 a) - Canon.riesz2 K K' ν β₀ hν1 hν2.le ha₀)‖ ≤ N * Pb ∧
              ‖(β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀).comp
                  (ContinuousLinearMap.id ℂ (H2 a) - Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f)‖ ≤ N * Pb := by
  obtain ⟨ε_star, hε, hst_bun⟩ := outer_static_and_C1_bundle hF
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, ρ_f, C_st, D_st, β_st, hΩ₁, hρ_f, hρ_lt, hCst1, hDst0, hst_all⟩ := hst_bun hL1 hL2
  obtain ⟨Cq_m, hCqm0, β_lp, hlp_all⟩ := left_action_profile_bundle hF hν1 hν2
  obtain ⟨_, _, _, _, _, _, β_cs, hcs_all⟩ := Canon.canon_central_static_family hF hν1 hν2
  -- Natural exponent upper bound `k_st = ⌈D_st⌉₊` so all powers are natural integers for `left_action_profile_bundle`
  let k_st : ℕ := Nat.ceil D_st
  have hDst_le : D_st ≤ (k_st : ℝ) := Nat.le_ceil D_st
  -- Uniform polynomial constants for graph bounds and left actions
  let K_g_fr : ℝ := (16 + 14 * 4 + 14 * 200 * (1 + Cq_m)) * C_st
  let k_g_fr : ℕ := k_st + 8
  let K_g_F : ℝ := (16 + 14 * (8 * innerOmega1 ν + 1) + 14 * 200 * (1 + Cq_m)) * C_st * 8
  let k_g_F : ℕ := k_st + 8
  let K_g_max : ℝ := max K_g_fr K_g_F
  let C_l_raw : ℝ := (21 / 10) * K_g_max + 11 * (8 * C_st) + 3 * 10 ^ 9 * (1 + Cq_m) * (8 * C_st)
  let k_l : ℕ := max (max k_g_fr k_st) (k_st + 9)
  let C_der : ℝ := max (max (16 * K_g_max) (16 * C_l_raw * C_st)) 1
  let D_der : ℝ := (k_l : ℝ) + D_st
  have hCder1 : 1 ≤ C_der := le_max_right _ _
  have hDder0 : 0 ≤ D_der := by dsimp only [D_der]; positivity
  refine ⟨hν1, hν2, ρ_f, C_der, D_der, max (max β_st β_lp) β_cs, hΩ₁, hρ_f, hρ_lt, hCder1, hDder0, fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβ_st, hβ_lp⟩, hβ_cs⟩ := hβ₀
  obtain ⟨ha_ex, hst_β⟩ := hst_all β₀ hβ_st
  refine ⟨ha_ex, fun ha₀ => ?_⟩
  let a := Canon.a K K' ν β₀
  let Pb := Canon.Pb K K' ν β₀
  let Ps := Canon.Ps K K' ν β₀
  let Pr := Canon.prof K K' ν β₀
  let L := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let Cr := Actual.burnOp K K' ν β₀
  let N_st := C_st * (a + 1) ^ D_st
  let N := C_der * (a + 1) ^ D_der
  obtain ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb, hc_prof, _,
    hlam1_abs, hlam2_abs, hlamF_abs,
    hRown12_bd, hRownF_bd, hellCr12, hellCrF, hell12, hellF, _,
    hRown1_mem, hRown2_mem, hRownF_mem, ⟨δ, Hc1⟩⟩ := hst_β ha₀
  obtain ⟨_, _, hE_le, hF_le, hlp_use⟩ := hlp_all β₀ hβ_lp ha₀
  obtain ⟨_, _, _, _, hμpos, hμle1, _⟩ := (hcs_all β₀ hβ_cs).2 ha₀
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPb0 : 0 < Pb := by linarith only [hPb1]
  have hμ_abs : |Pr.μ| ≤ 1 := by rw [hc_prof.2.1, abs_of_pos hμpos]; exact hμle1
  have hNst_le_nat : N_st ≤ C_st * (a + 1) ^ k_st := by
    dsimp only [N_st]; rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1_add hDst_le) (by positivity)
  -- Realness and left eigenrow equations for `ell1, ell2, ellF` from `Hc1`
  obtain ⟨_, _, he1_star_raw, _, _, _, _, he1_left_raw, _, _, _, _⟩ := Hc1.hm1.hball β₀ (Metric.mem_ball_self Hc1.hδ)
  obtain ⟨_, _, he2_star_raw, _, _, _, _, he2_left_raw, _, _, _, _⟩ := Hc1.hm2.hball β₀ (Metric.mem_ball_self Hc1.hδ)
  obtain ⟨_, _, heF_star_raw, _, _, _, _, heF_left_raw, _, _, _, _⟩ := Hc1.hmF.hball β₀ (Metric.mem_ball_self Hc1.hδ)
  have he1_def : Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀ =
      rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8))
        (((outerScale1 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
          (Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))) := rfl
  have he2_def : Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀ =
      rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8))
        (((outerScale2 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
          (Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))) := rfl
  have heF_def : Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f =
      rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀)
          (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2))
        (((outerScaleF (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
          (Canon.phiF K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))) := rfl
  have he1_star : ∀ g, Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀ (star g) =
      conj (Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀ g) := fun g => by
    rw [he1_def, ← Hc1.hm1.hell_0]; exact he1_star_raw g
  have he2_star : ∀ g, Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀ (star g) =
      conj (Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀ g) := fun g => by
    rw [he2_def, ← Hc1.hm2.hell_0]; exact he2_star_raw g
  have heF_star : ∀ g, Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f (star g) =
      conj (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g) := fun g => by
    rw [heF_def, ← Hc1.hmF.hell_0]; exact heF_star_raw g
  have hleft_of_ball : ∀ (e : H2 a →L[ℂ] ℂ) (lam : ℝ)
      (hl : ∀ w : dom0Submodule ha₀, e (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ β₀ w) = (lam : ℂ) * e (dom0Incl ha₀ w)),
      ∀ U : (ouDomain ha₀).prod (ouDomain ha₀), e (L U) = (lam : ℂ) * e (U : H2 a) := fun e lam hl U => by
    have h1 := hl (dom0OfDom ha₀ U)
    rw [Canon.Ldom_self, dom0Incl_dom0OfDom] at h1
    exact h1
  have he1_left := hleft_of_ball (Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀) (Canon.lam1 K K' ν β₀)
    (by rw [he1_def, ← Hc1.hm1.hell_0]; exact he1_left_raw)
  have he2_left := hleft_of_ball (Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀) (Canon.lam2 K K' ν β₀)
    (by rw [he2_def, ← Hc1.hm2.hell_0]; exact he2_left_raw)
  have heF_left := hleft_of_ball (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) (Canon.lamF K K' ν β₀)
    (by rw [heF_def, ← Hc1.hmF.hell_0]; exact heF_left_raw)
  -- Step 1: Adjoint domain membership and `D*` graph bounds via `eigenrow_adjoint_graph_at`
  have he1_n : ‖Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N_st * Real.sqrt Pb := by
    linarith only [hell12, norm_nonneg (Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀)]
  have he2_n : ‖Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N_st * Real.sqrt Pb := by
    linarith only [hell12, norm_nonneg (Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀)]
  have he1_Cr : ‖(Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀).comp Cr‖ ≤ N_st := by
    linarith only [hellCr12, norm_nonneg ((Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀).comp Cr)]
  have he2_Cr : ‖(Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀).comp Cr‖ ≤ N_st := by
    linarith only [hellCr12, norm_nonneg ((Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀).comp Cr)]
  obtain ⟨hwu1, hwv1, hDg1⟩ := eigenrow_adjoint_graph_at hν1 hν2 ha₀ ha800 hc_prof hPs0 hCqm0.le hE_le hF_le
    hμ_abs he1_star he1_left (by positivity) (by positivity) he1_n he1_Cr
  obtain ⟨hwu2, hwv2, hDg2⟩ := eigenrow_adjoint_graph_at hν1 hν2 ha₀ ha800 hc_prof hPs0 hCqm0.le hE_le hF_le
    hμ_abs he2_star he2_left (by positivity) (by positivity) he2_n he2_Cr
  obtain ⟨hwuF, hwvF, hDgF⟩ := eigenrow_adjoint_graph_at hν1 hν2 ha₀ ha800 hc_prof hPs0 hCqm0.le hE_le hF_le
    hμ_abs heF_star heF_left (by positivity) (by positivity) hellF hellCrF
  -- Collapse graph bounds to `K_g_fr * (a + 1)^k_g_fr * Pb` (for `j = 1, 2`) and `K_g_F * (a + 1)^k_g_F * Pb^3` (for `j = f`)
  have hsqPb_le : Real.sqrt Pb ≤ Pb := by rw [Real.sqrt_le_left hPb0.le]; nlinarith only [hPb1]
  have hfr_collapse : ∀ {x lam : ℝ}, |lam| ≤ 3 * a →
      x ≤ 16 * (N_st * Real.sqrt Pb) +
        14 / a * ((|lam| + 1) * (N_st * Real.sqrt Pb) + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * N_st) →
      x ≤ K_g_fr * (a + 1) ^ k_g_fr * Pb := fun {x lam} hlam hx => by
    have ht1 : 16 * (N_st * Real.sqrt Pb) ≤ 16 * (C_st * (a + 1) ^ k_st) * Pb := by
      calc 16 * (N_st * Real.sqrt Pb) ≤ 16 * ((C_st * (a + 1) ^ k_st) * Pb) := by gcongr
        _ = 16 * (C_st * (a + 1) ^ k_st) * Pb := by ring
    have ht2 : 14 / a * ((|lam| + 1) * (N_st * Real.sqrt Pb)) ≤ 14 * 4 * (C_st * (a + 1) ^ k_st) * Pb := by
      have hlam4 : (|lam| + 1) / a ≤ 4 := by rw [div_le_iff₀ ha₀]; linarith only [hlam, ha1]
      calc 14 / a * ((|lam| + 1) * (N_st * Real.sqrt Pb))
          = 14 * ((|lam| + 1) / a) * (N_st * Real.sqrt Pb) := by ring
        _ ≤ 14 * 4 * ((C_st * (a + 1) ^ k_st) * Pb) := by gcongr
        _ = 14 * 4 * (C_st * (a + 1) ^ k_st) * Pb := by ring
    have ht3 : 14 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * N_st) ≤
        14 * 200 * (1 + Cq_m) * (C_st * (a + 1) ^ k_g_fr) * Pb := by
      have hdiv1 : (14 : ℝ) / a ≤ 14 := div_le_self (by norm_num) ha1
      have hpow : (a + 1) ^ 7 * (a + 1) ^ k_st ≤ (a + 1) ^ k_g_fr := by
        rw [← pow_add]; exact pow_le_pow_right₀ ha1_add (by dsimp only [k_g_fr]; omega)
      calc 14 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * N_st)
          ≤ 14 * (100 * (1 + Cq_m) * (a + 1) ^ 7 * (2 * Pb) * (C_st * (a + 1) ^ k_st)) := by gcongr
        _ = 14 * 200 * (1 + Cq_m) * C_st * ((a + 1) ^ 7 * (a + 1) ^ k_st) * Pb := by ring
        _ ≤ 14 * 200 * (1 + Cq_m) * C_st * (a + 1) ^ k_g_fr * Pb := by gcongr
        _ = 14 * 200 * (1 + Cq_m) * (C_st * (a + 1) ^ k_g_fr) * Pb := by ring
    have hk_le : (a + 1) ^ k_st ≤ (a + 1) ^ k_g_fr := pow_le_pow_right₀ ha1_add (by dsimp only [k_g_fr]; omega)
    have h12 : 16 * (C_st * (a + 1) ^ k_st) * Pb + 14 * 4 * (C_st * (a + 1) ^ k_st) * Pb ≤
        (16 + 14 * 4) * C_st * (a + 1) ^ k_g_fr * Pb := by
      have : (16 + 14 * 4) * C_st * (a + 1) ^ k_st * Pb ≤ (16 + 14 * 4) * C_st * (a + 1) ^ k_g_fr * Pb := by gcongr
      linarith only [this]
    have hsum : (16 + 14 * 4) * C_st * (a + 1) ^ k_g_fr * Pb +
        14 * 200 * (1 + Cq_m) * (C_st * (a + 1) ^ k_g_fr) * Pb =
        K_g_fr * (a + 1) ^ k_g_fr * Pb := by dsimp only [K_g_fr]; ring
    linarith only [hx, ht1, ht2, ht3, h12, hsum]
  have hDg1' : ‖DstarOp ha₀ ⟨Canon.rieszRowU (Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀), hwu1⟩‖ +
      ‖DstarOp ha₀ ⟨Canon.rieszRowV (Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀), hwv1⟩‖ ≤
      K_g_fr * (a + 1) ^ k_g_fr * Pb :=
    hfr_collapse (by linarith only [hlam1_abs, ha800]) hDg1
  have hDg2' : ‖DstarOp ha₀ ⟨Canon.rieszRowU (Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀), hwu2⟩‖ +
      ‖DstarOp ha₀ ⟨Canon.rieszRowV (Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀), hwv2⟩‖ ≤
      K_g_fr * (a + 1) ^ k_g_fr * Pb :=
    hfr_collapse hlam2_abs hDg2
  have hDgF' : ‖DstarOp ha₀ ⟨Canon.rieszRowU (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f), hwuF⟩‖ +
      ‖DstarOp ha₀ ⟨Canon.rieszRowV (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f), hwvF⟩‖ ≤
      K_g_F * (a + 1) ^ k_g_F * Pb ^ 3 := by
    have hPb_le3 : Pb ≤ Pb ^ 3 := by nlinarith only [hPb1, sq_nonneg Pb]
    have hPb2_le1 : (1 : ℝ) ≤ Pb ^ 2 := one_le_pow₀ hPb1
    have hdiv1 : (14 : ℝ) / a ≤ 14 := div_le_self (by norm_num) ha1
    have hpow : (a + 1) ^ 7 * (a + 1) ^ k_st ≤ (a + 1) ^ k_g_F := by
      rw [← pow_add]; exact pow_le_pow_right₀ ha1_add (by dsimp only [k_g_F]; omega)
    have hk_le : (a + 1) ^ k_st ≤ (a + 1) ^ k_g_F := pow_le_pow_right₀ ha1_add (by dsimp only [k_g_F]; omega)
    have ht1 : 16 * (N_st * Pb) ≤ 16 * C_st * (a + 1) ^ k_g_F * Pb ^ 3 := by
      calc 16 * (N_st * Pb) ≤ 16 * ((C_st * (a + 1) ^ k_g_F) * Pb ^ 3) := by
            have h1 : N_st ≤ C_st * (a + 1) ^ k_g_F := hNst_le_nat.trans (by gcongr)
            gcongr
        _ = 16 * C_st * (a + 1) ^ k_g_F * Pb ^ 3 := by ring
    have ht2 : 14 / a * ((|Canon.lamF K K' ν β₀| + 1) * (N_st * Pb)) ≤
        14 * (8 * innerOmega1 ν + 1) * C_st * (a + 1) ^ k_g_F * Pb ^ 3 := by
      have hlam_sum : |Canon.lamF K K' ν β₀| + 1 ≤ (8 * innerOmega1 ν + 1) * Pb ^ 2 := by
        nlinarith only [hlamF_abs, hPb2_le1]
      have h1 : N_st ≤ C_st * (a + 1) ^ k_g_F := hNst_le_nat.trans (by gcongr)
      calc 14 / a * ((|Canon.lamF K K' ν β₀| + 1) * (N_st * Pb))
          ≤ 14 * (((8 * innerOmega1 ν + 1) * Pb ^ 2) * ((C_st * (a + 1) ^ k_g_F) * Pb)) := by gcongr
        _ = 14 * (8 * innerOmega1 ν + 1) * C_st * (a + 1) ^ k_g_F * Pb ^ 3 := by ring
    have ht3 : 14 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * (N_st * Pb ^ 2)) ≤
        14 * 200 * (1 + Cq_m) * C_st * (a + 1) ^ k_g_F * Pb ^ 3 := by
      calc 14 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * (N_st * Pb ^ 2))
          ≤ 14 * (100 * (1 + Cq_m) * (a + 1) ^ 7 * (2 * Pb) * ((C_st * (a + 1) ^ k_st) * Pb ^ 2)) := by gcongr
        _ = 14 * 200 * (1 + Cq_m) * C_st * ((a + 1) ^ 7 * (a + 1) ^ k_st) * Pb ^ 3 := by ring
        _ ≤ 14 * 200 * (1 + Cq_m) * C_st * (a + 1) ^ k_g_F * Pb ^ 3 := by gcongr
    have hsum : (16 + 14 * (8 * innerOmega1 ν + 1) + 14 * 200 * (1 + Cq_m)) * C_st * (a + 1) ^ k_g_F * Pb ^ 3 ≤
        K_g_F * (a + 1) ^ k_g_F * Pb ^ 3 := by
      dsimp only [K_g_F]
      have hnn : 0 ≤ (16 + 14 * (8 * innerOmega1 ν + 1) + 14 * 200 * (1 + Cq_m)) * C_st * (a + 1) ^ k_g_F * Pb ^ 3 := by
        positivity
      nlinarith only [hnn]
    linarith only [hDgF, ht1, ht2, ht3, hsum]
  -- Step 2: `Actual.ell1D/2D/FD` characterizations and graph bounds
  obtain ⟨hD1_eq, hD1_n, _⟩ := rowDilCLM_spec_and_unique ha₀ hwu1 hwv1
  obtain ⟨hD2_eq, hD2_n, _⟩ := rowDilCLM_spec_and_unique ha₀ hwu2 hwv2
  obtain ⟨hDF_eq, hDF_n, _⟩ := rowDilCLM_spec_and_unique ha₀ hwuF hwvF
  have hpow_g_der : (a + 1) ^ k_g_fr ≤ (a + 1) ^ D_der := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha1_add (by
      have hk1 : k_g_fr ≤ k_l := (le_max_left k_g_fr k_st).trans (le_max_left _ _)
      have : (k_g_fr : ℝ) ≤ (k_l : ℝ) := by exact_mod_cast hk1
      dsimp only [D_der]; linarith only [this, hDst0])
  have hD12_bd : ‖Actual.ell1D K K' ν β₀ hν1 hν2.le ha₀‖ + ‖Actual.ell2D K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N * Pb := by
    have hC : 2 * K_g_fr ≤ C_der := by
      have h1 : K_g_fr ≤ K_g_max := le_max_left _ _
      have h2 : 16 * K_g_max ≤ C_der := (le_max_left _ _).trans (le_max_left _ _)
      have hnn : 0 ≤ K_g_fr := by dsimp only [K_g_fr]; positivity
      linarith only [h1, h2, hnn]
    calc ‖Actual.ell1D K K' ν β₀ hν1 hν2.le ha₀‖ + ‖Actual.ell2D K K' ν β₀ hν1 hν2.le ha₀‖
        ≤ (2 * K_g_fr) * (a + 1) ^ k_g_fr * Pb := by
            unfold Actual.ell1D Actual.ell2D
            linarith only [hD1_n, hD2_n, hDg1', hDg2']
      _ ≤ C_der * (a + 1) ^ D_der * Pb :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC hpow_g_der (by positivity) (by positivity)) hPb0.le
  have hDF_bd : ‖Actual.ellFD K K' ν β₀ hν1 hν2.le ha₀ ρ_f‖ ≤ N * Pb ^ 3 := by
    have hC : K_g_F ≤ C_der := by
      have h1 : K_g_F ≤ K_g_max := le_max_right _ _
      have h2 : 16 * K_g_max ≤ C_der := (le_max_left _ _).trans (le_max_left _ _)
      have hnn : 0 ≤ K_g_F := by dsimp only [K_g_F]; positivity
      linarith only [h1, h2, hnn]
    calc ‖Actual.ellFD K K' ν β₀ hν1 hν2.le ha₀ ρ_f‖
        ≤ K_g_F * (a + 1) ^ k_g_fr * Pb ^ 3 := hDF_n.trans hDgF'
      _ ≤ C_der * (a + 1) ^ D_der * Pb ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC hpow_g_der (by positivity) (by positivity)) (by positivity)
  -- Step 3: Differentiated-operator row bounds via `left_action_profile_bundle` applied to `scale⁻¹ • e_j`
  have hleft_scaled : ∀ (e : H2 a →L[ℂ] ℂ) (scale : ℝ) (hscale : 0 < scale)
      (hstar : ∀ g, e (star g) = conj (e g))
      (hwu : Canon.rieszRowU e ∈ ouDomain ha₀) (hwv : Canon.rieszRowV e ∈ ouDomain ha₀)
      (hen : ‖e‖ ≤ 8 * C_st * (a + 1) ^ k_st * scale)
      (hDg : ‖DstarOp ha₀ ⟨Canon.rieszRowU e, hwu⟩‖ + ‖DstarOp ha₀ ⟨Canon.rieszRowV e, hwv⟩‖ ≤
        K_g_max * (a + 1) ^ k_g_fr * scale)
      (hCr : ‖e.comp Cr‖ ≤ 8 * C_st * (a + 1) ^ k_st * (scale / Ps)),
      ∀ w : dom0Submodule ha₀,
        ‖e (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤
          C_l_raw * (a + 1) ^ k_l * scale * ‖dom0Incl ha₀ w‖ := by
    intro e scale hscale hstar hwu hwv hen hDg hCr w
    let sc : ℂ := (scale⁻¹ : ℝ)
    let e' : H2 a →L[ℂ] ℂ := sc • e
    have hsc_pos : 0 < scale⁻¹ := inv_pos.mpr hscale
    have hsc_conj : conj sc = sc := Complex.conj_ofReal _
    have hstar' : ∀ g, e' (star g) = conj (e' g) := fun g => by
      change sc * e (star g) = conj (sc * e g)
      rw [hstar g, map_mul, hsc_conj]
    have hwu_eq : Canon.rieszRowU e' = sc • Canon.rieszRowU e := by
      rw [Canon.rieszRowU_smul, hsc_conj]
    have hwv_eq : Canon.rieszRowV e' = sc • Canon.rieszRowV e := by
      rw [Canon.rieszRowV_smul, hsc_conj]
    have hwu' : Canon.rieszRowU e' ∈ ouDomain ha₀ := by rw [hwu_eq]; exact (ouDomain ha₀).smul_mem sc hwu
    have hwv' : Canon.rieszRowV e' ∈ ouDomain ha₀ := by rw [hwv_eq]; exact (ouDomain ha₀).smul_mem sc hwv
    have he'_n : ‖e'‖ ≤ (8 * C_st) * (a + 1) ^ k_st := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
      calc scale⁻¹ * ‖e‖ ≤ scale⁻¹ * (8 * C_st * (a + 1) ^ k_st * scale) :=
            mul_le_mul_of_nonneg_left hen hsc_pos.le
        _ = (8 * C_st) * (a + 1) ^ k_st := by field_simp [hscale.ne']
    have hDg' : ‖DstarOp ha₀ ⟨Canon.rieszRowU e', hwu'⟩‖ + ‖DstarOp ha₀ ⟨Canon.rieszRowV e', hwv'⟩‖ ≤
        K_g_max * (a + 1) ^ k_g_fr := by
      have hDu_eq : DstarOp ha₀ ⟨Canon.rieszRowU e', hwu'⟩ = sc • DstarOp ha₀ ⟨Canon.rieszRowU e, hwu⟩ := by
        have hsub : (⟨Canon.rieszRowU e', hwu'⟩ : ouDomain ha₀) = sc • ⟨Canon.rieszRowU e, hwu⟩ := Subtype.ext hwu_eq
        rw [hsub]; exact DstarOp_smul ha₀ sc ⟨Canon.rieszRowU e, hwu⟩
      have hDv_eq : DstarOp ha₀ ⟨Canon.rieszRowV e', hwv'⟩ = sc • DstarOp ha₀ ⟨Canon.rieszRowV e, hwv⟩ := by
        have hsub : (⟨Canon.rieszRowV e', hwv'⟩ : ouDomain ha₀) = sc • ⟨Canon.rieszRowV e, hwv⟩ := Subtype.ext hwv_eq
        rw [hsub]; exact DstarOp_smul ha₀ sc ⟨Canon.rieszRowV e, hwv⟩
      rw [hDu_eq, hDv_eq, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos, ← mul_add]
      calc scale⁻¹ * (‖DstarOp ha₀ ⟨Canon.rieszRowU e, hwu⟩‖ + ‖DstarOp ha₀ ⟨Canon.rieszRowV e, hwv⟩‖)
          ≤ scale⁻¹ * (K_g_max * (a + 1) ^ k_g_fr * scale) := mul_le_mul_of_nonneg_left hDg hsc_pos.le
        _ = K_g_max * (a + 1) ^ k_g_fr := by field_simp [hscale.ne']
    have hCr' : ‖e'.comp Cr‖ ≤ (8 * C_st) * (a + 1) ^ k_st / Ps := by
      have hcomp : e'.comp Cr = sc • (e.comp Cr) := rfl
      rw [hcomp, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
      calc scale⁻¹ * ‖e.comp Cr‖ ≤ scale⁻¹ * (8 * C_st * (a + 1) ^ k_st * (scale / Ps)) :=
            mul_le_mul_of_nonneg_left hCr hsc_pos.le
        _ = (8 * C_st) * (a + 1) ^ k_st / Ps := by field_simp [hscale.ne', hPs0.ne']
    have hact := hlp_use (K_g := K_g_max) (K_n := 8 * C_st) (K_b := 8 * C_st)
      (k_g := k_g_fr) (k_n := k_st) (k_b := k_st)
      (by dsimp only [K_g_max, K_g_fr]; positivity) (by positivity) (by positivity)
      hstar' hwu' hwv' he'_n hDg' hCr' w
    have hnorm_e' : ‖e' (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ =
        scale⁻¹ * ‖e (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ := by
      change ‖sc * e (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
    rw [hnorm_e'] at hact
    have hmul := mul_le_mul_of_nonneg_left hact hscale.le
    rw [← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul] at hmul
    exact hmul.trans (le_of_eq (by dsimp only [C_l_raw, k_l]; ring))
  have hCst_pow_nn : 0 ≤ C_st * (a + 1) ^ k_st := by positivity
  have h1_act : ∀ w : dom0Submodule ha₀,
      ‖Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀ (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤
        C_l_raw * (a + 1) ^ k_l * Pb * ‖dom0Incl ha₀ w‖ :=
    hleft_scaled _ Pb hPb0 he1_star hwu1 hwv1
      (he1_n.trans (by calc N_st * Real.sqrt Pb ≤ (C_st * (a + 1) ^ k_st) * Pb := by gcongr
        _ ≤ 8 * C_st * (a + 1) ^ k_st * Pb := by nlinarith only [hCst_pow_nn, hPb0]))
      (hDg1'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hPb0.le))
      (he1_Cr.trans (by
        have hPbPs : (1 / 2 : ℝ) ≤ Pb / Ps := by rw [le_div_iff₀ hPs0]; linarith only [hPs_hi_Pb]
        calc N_st ≤ C_st * (a + 1) ^ k_st := hNst_le_nat
          _ ≤ 8 * C_st * (a + 1) ^ k_st * (Pb / Ps) := by nlinarith only [hPbPs, hCst_pow_nn]))
  have h2_act : ∀ w : dom0Submodule ha₀,
      ‖Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀ (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤
        C_l_raw * (a + 1) ^ k_l * Pb * ‖dom0Incl ha₀ w‖ :=
    hleft_scaled _ Pb hPb0 he2_star hwu2 hwv2
      (he2_n.trans (by calc N_st * Real.sqrt Pb ≤ (C_st * (a + 1) ^ k_st) * Pb := by gcongr
        _ ≤ 8 * C_st * (a + 1) ^ k_st * Pb := by nlinarith only [hCst_pow_nn, hPb0]))
      (hDg2'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hPb0.le))
      (he2_Cr.trans (by
        have hPbPs : (1 / 2 : ℝ) ≤ Pb / Ps := by rw [le_div_iff₀ hPs0]; linarith only [hPs_hi_Pb]
        calc N_st ≤ C_st * (a + 1) ^ k_st := hNst_le_nat
          _ ≤ 8 * C_st * (a + 1) ^ k_st * (Pb / Ps) := by nlinarith only [hPbPs, hCst_pow_nn]))
  have hF_act : ∀ w : dom0Submodule ha₀,
      ‖Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤
        C_l_raw * (a + 1) ^ k_l * Pb ^ 3 * ‖dom0Incl ha₀ w‖ :=
    hleft_scaled _ (Pb ^ 3) (by positivity) heF_star hwuF hwvF
      (hellF.trans (by
        have h1 : Pb ≤ Pb ^ 3 := by nlinarith only [hPb1, sq_nonneg Pb]
        calc N_st * Pb ≤ (C_st * (a + 1) ^ k_st) * Pb ^ 3 := by gcongr
          _ ≤ 8 * C_st * (a + 1) ^ k_st * Pb ^ 3 := by nlinarith only [hCst_pow_nn, hPb0, h1]))
      (hDgF'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)))
      (hellCrF.trans (by
        have hPbPs : Pb ^ 2 ≤ 2 * (Pb ^ 3 / Ps) := by
          rw [mul_div_assoc', le_div_iff₀ hPs0]; nlinarith only [hPs_hi_Pb, sq_nonneg Pb, hPb0]
        have hdiv_nn : 0 ≤ Pb ^ 3 / Ps := div_nonneg (pow_nonneg hPb0.le 3) hPs0.le
        calc N_st * Pb ^ 2 ≤ (C_st * (a + 1) ^ k_st) * (2 * (Pb ^ 3 / Ps)) := by gcongr
          _ ≤ 8 * C_st * (a + 1) ^ k_st * (Pb ^ 3 / Ps) := by nlinarith only [hCst_pow_nn, hdiv_nn]))
  have hCl_le_N : C_l_raw * (a + 1) ^ k_l ≤ N := by
    have hC : C_l_raw ≤ C_der := by
      have h1 : 16 * C_l_raw * C_st ≤ C_der := (le_max_right _ _).trans (le_max_left _ _)
      have hnn : 0 ≤ C_l_raw := by dsimp only [C_l_raw, K_g_max, K_g_fr]; positivity
      nlinarith only [h1, hCst1, hnn]
    have hD : (a + 1) ^ k_l ≤ (a + 1) ^ D_der := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ha1_add (by dsimp only [D_der]; linarith only [hDst0])
    exact mul_le_mul hC hD (by positivity) (by positivity)
  have hCl_Nst_le_N : (C_l_raw * (a + 1) ^ k_l) * N_st ≤ N := by
    have hC : C_l_raw * C_st ≤ C_der := by
      have h1 : 16 * C_l_raw * C_st ≤ C_der := (le_max_right _ _).trans (le_max_left _ _)
      have hnn : 0 ≤ C_l_raw * C_st := by dsimp only [C_l_raw, K_g_max, K_g_fr]; positivity
      linarith only [h1, hnn]
    have hpow : (a + 1) ^ k_l * (a + 1) ^ D_st = (a + 1) ^ D_der := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith only [ha1])]
    calc (C_l_raw * (a + 1) ^ k_l) * (C_st * (a + 1) ^ D_st)
        = (C_l_raw * C_st) * ((a + 1) ^ k_l * (a + 1) ^ D_st) := by ring
      _ = (C_l_raw * C_st) * (a + 1) ^ D_der := by rw [hpow]
      _ ≤ C_der * (a + 1) ^ D_der := mul_le_mul_of_nonneg_right hC (by positivity)
  -- Step 4: Complementary outer-row derivative bounds via `Hc1.hm_j.hdiff_row` + `hRown_bd`
  have hRown1_bd : ‖Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N_st := by
    linarith only [hRown12_bd, norm_nonneg (Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀)]
  have hRown2_bd : ‖Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N_st := by
    linarith only [hRown12_bd, norm_nonneg (Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀)]
  have hcomp1 : ‖(β₀ • deriv (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) β₀).comp
      (ContinuousLinearMap.id ℂ (H2 a) - Canon.riesz1 K K' ν β₀ hν1 hν2.le ha₀)‖ ≤ N * Pb := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    change ‖(β₀ • deriv (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) β₀) (g - Canon.riesz1 K K' ν β₀ hν1 hν2.le ha₀ g)‖ ≤ _
    have hid : (β₀ • deriv (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) β₀)
        (g - Canon.riesz1 K K' ν β₀ hν1 hν2.le ha₀ g) =
        -(Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀)
          (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0Lift ha₀ (Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀) hRown1_mem g)) := by
      have h := Hc1.hm1.hdiff_row hRown1_mem g
      dsimp only at h
      rw [Hc1.hm1.hell_0] at h; exact h
    rw [hid, norm_neg]
    have h1 := h1_act (dom0Lift ha₀ (Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀) hRown1_mem g)
    have hinc : dom0Incl ha₀ (dom0Lift ha₀ (Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀) hRown1_mem g) =
        Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀ g := by
      have := congrArg (fun A : H2 a →L[ℂ] H2 a => A g) (dom0Incl_comp_dom0Lift ha₀ _ hRown1_mem)
      exact this
    rw [hinc] at h1
    have hRg : ‖Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀ g‖ ≤ N_st * ‖g‖ :=
      ((Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀).le_opNorm g).trans (mul_le_mul_of_nonneg_right hRown1_bd (norm_nonneg g))
    calc _ ≤ C_l_raw * (a + 1) ^ k_l * Pb * (N_st * ‖g‖) :=
          h1.trans (mul_le_mul_of_nonneg_left hRg (by dsimp only [C_l_raw, K_g_max, K_g_fr]; positivity))
      _ = ((C_l_raw * (a + 1) ^ k_l) * N_st) * Pb * ‖g‖ := by ring
      _ ≤ N * Pb * ‖g‖ := by gcongr
  have hcomp2 : ‖(β₀ • deriv (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) β₀).comp
      (ContinuousLinearMap.id ℂ (H2 a) - Canon.riesz2 K K' ν β₀ hν1 hν2.le ha₀)‖ ≤ N * Pb := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    change ‖(β₀ • deriv (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) β₀) (g - Canon.riesz2 K K' ν β₀ hν1 hν2.le ha₀ g)‖ ≤ _
    have hid : (β₀ • deriv (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) β₀)
        (g - Canon.riesz2 K K' ν β₀ hν1 hν2.le ha₀ g) =
        -(Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀)
          (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0Lift ha₀ (Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀) hRown2_mem g)) := by
      have h := Hc1.hm2.hdiff_row hRown2_mem g
      dsimp only at h
      rw [Hc1.hm2.hell_0] at h; exact h
    rw [hid, norm_neg]
    have h1 := h2_act (dom0Lift ha₀ (Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀) hRown2_mem g)
    have hinc : dom0Incl ha₀ (dom0Lift ha₀ (Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀) hRown2_mem g) =
        Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀ g :=
      congrArg (fun A : H2 a →L[ℂ] H2 a => A g) (dom0Incl_comp_dom0Lift ha₀ _ hRown2_mem)
    rw [hinc] at h1
    have hRg : ‖Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀ g‖ ≤ N_st * ‖g‖ :=
      ((Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀).le_opNorm g).trans (mul_le_mul_of_nonneg_right hRown2_bd (norm_nonneg g))
    calc _ ≤ C_l_raw * (a + 1) ^ k_l * Pb * (N_st * ‖g‖) :=
          h1.trans (mul_le_mul_of_nonneg_left hRg (by dsimp only [C_l_raw, K_g_max, K_g_fr]; positivity))
      _ = ((C_l_raw * (a + 1) ^ k_l) * N_st) * Pb * ‖g‖ := by ring
      _ ≤ N * Pb * ‖g‖ := by gcongr
  have hcompF : ‖(β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀).comp
      (ContinuousLinearMap.id ℂ (H2 a) - Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f)‖ ≤ N * Pb := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    change ‖(β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀)
      (g - Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g)‖ ≤ _
    have hid : (β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀)
        (g - Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g) =
        -(Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f)
          (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g)) := by
      have h := Hc1.hmF.hdiff_row hRownF_mem g
      dsimp only at h
      rw [Hc1.hmF.hell_0] at h; exact h
    rw [hid, norm_neg]
    have h1 := hF_act (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g)
    have hinc : dom0Incl ha₀ (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g) =
        Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g :=
      congrArg (fun A : H2 a →L[ℂ] H2 a => A g) (dom0Incl_comp_dom0Lift ha₀ _ hRownF_mem)
    rw [hinc] at h1
    have hRg : ‖Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g‖ ≤ N_st / Pb ^ 2 * ‖g‖ :=
      ((Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f).le_opNorm g).trans (mul_le_mul_of_nonneg_right hRownF_bd (norm_nonneg g))
    calc _ ≤ C_l_raw * (a + 1) ^ k_l * Pb ^ 3 * (N_st / Pb ^ 2 * ‖g‖) :=
          h1.trans (mul_le_mul_of_nonneg_left hRg (by dsimp only [C_l_raw, K_g_max, K_g_fr]; positivity))
      _ = ((C_l_raw * (a + 1) ^ k_l) * N_st) * Pb * ‖g‖ := by field_simp [hPb0.ne']
      _ ≤ N * Pb * ‖g‖ := by gcongr
  exact ⟨hwu1, hwv1, hwu2, hwv2, hwuF, hwvF,
    fun w => ⟨hD1_eq w, hD2_eq w, hDF_eq w⟩,
    hD12_bd, hDF_bd,
    fun w => ⟨(h1_act w).trans (by gcongr), (h2_act w).trans (by gcongr), (hF_act w).trans (by gcongr)⟩,
    hcomp1, hcomp2, hcompF⟩

end OuterRowsDerivativeActual

end ThermoBlowup.Actual
