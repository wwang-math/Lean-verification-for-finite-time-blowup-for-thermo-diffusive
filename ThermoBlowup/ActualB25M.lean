import ThermoBlowup.ActualB25
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
import ThermoBlowup.ActualB7M
import ThermoBlowup.ActualB8M
import ThermoBlowup.ActualB9M
import ThermoBlowup.ActualB10M
import ThermoBlowup.ActualB11M
import ThermoBlowup.ActualB12M
import ThermoBlowup.ActualB13M
import ThermoBlowup.ActualB14M
import ThermoBlowup.ActualB15M
import ThermoBlowup.ActualB16M
import ThermoBlowup.ActualB17M
import ThermoBlowup.ActualB18M
import ThermoBlowup.ActualB19M
import ThermoBlowup.ActualB24M
/-
Copyright (c) 2026. All rights reserved.

Corollary `directv4:cor:239` for the actual amplitude row, part 2: the hot piece of
`‖C_r^*ψ‖² = ∫_0^∞ mEς²`.

With `(directv4:eq:hot1)`, `(directv4:eq:hot2)` for the actual row and the Gaussian weight
`m = e^{-ax²/2}`, `thmB_hot_piece_scaled` gives
`∫_{ξ₊}^∞ mEς² ≤ (3ν/2(20 + 2·3¹⁰ + 1) + ν)N₀(A₊² + K_h²P)` with
`N₀ = 240a²(1 + M₁₀) + 2`, `M₁₀ = ∫_0^∞(1 + x)¹⁰e^{-x²/2}` (`actual_hot_pieceM`).
-/

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {Mc : ℝ}

section HotPiece
variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}
/-- **The hot piece of `‖C_r^*ψ‖²` for the actual row**:
`∫_{ξ₊}^∞ mEς² ≤ (3ν/2(20 + 2·3¹⁰ + 1) + ν)N₀(A₊² + K_h²P)`, `N₀ = 240a²(1 + M₁₀) + 2`. -/
theorem actual_hot_pieceM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {S Ap Φ : ℝ}
    (hS0 : 0 ≤ S) (hS : ∀ t ≥ stripX P (Mc * log P), |v t| ≤ S * (1 + t))
    (hAp : Ap = |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))|)
    (hΦ : Φ = (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
      (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a))
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2)
    (hPa : 80 * a ≤ 3 * P) (hP40 : 40 * a ≤ P) :
    IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2)
        (Ioi (stripX P (Mc * log P))) ∧
      ∫ x in Ioi (stripX P (Mc * log P)), gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 ≤
        (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) *
          (Ap ^ 2 + (4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
            ν⁻¹ * (ν⁻¹ - 1) * a * Φ)) ^ 2 * P) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  obtain ⟨hξ1, hξ2, hηξ⟩ := xi_plus_factsM (Mc := Mc) H
  have pkg := actual_hot_packageM (Mc := Mc) R H G hS0 hS hAp hΦ hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall
  obtain ⟨hslope, hot1, -⟩ := pkg
  set ξp := stripX P (Mc * log P) with hξp
  set L := ν⁻¹ with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hAp0 : 0 ≤ Ap := by rw [hAp]; exact abs_nonneg _
  have hρ0 : 0 ≤ 575 * ν * P * exp (-((Mc * log P - 20) / 50)) := by positivity
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
  have hl1 := one_le_log_of_large hPl
  have hZ20 : 20 ≤ innerC0 + P * (ξp - 1) := by rw [hηξ]; linarith
  have hfs : 23 * exp (-((innerC0 + P * (ξp - 1) - 20) / 50)) ≤ 1 / 2 := by rw [hηξ]; exact hfsmall
  have hot2 := actual_hot2M (Mc := Mc) R H G hξ1 hξ2 hZ20 hS0 hΦ0 hlam hμ1 hcond hcond3 hcond4 hfs hPa hS
    hslope
  set Kh := 4 / (1 / 400 * P ^ 2) * ((3 * L * (L - 1) / 16 + L * 3) * a ^ 2 * S +
    L * (L - 1) * a * Φ) with hKh
  have hKh0 : 0 ≤ Kh := by
    have : 0 ≤ L - 1 := by linarith
    positivity
  -- the extended functions
  set Et : ℝ → ℝ := fun x => E (max x ξp) with hEt
  set St : ℝ → ℝ := fun x => -u (max x ξp) + L * v (max x ξp) with hSt
  have hmax : ∀ x, max x ξp ∈ Ici (0 : ℝ) := fun x =>
    mem_Ici.mpr (le_trans (by linarith) (le_max_right x ξp))
  have hmaxc : Continuous (fun x : ℝ => max x ξp) := continuous_id.max continuous_const
  have hEtc : Continuous Et := H.hEc.comp_continuous hmaxc hmax
  have hStc : Continuous St :=
    ((R.cu.comp_continuous hmaxc hmax).neg.add
      ((R.cv.comp_continuous hmaxc hmax).const_smul L))
  have hgc : Continuous (gw a) := by unfold gw; fun_prop
  have hEt' : ∀ x, ξp ≤ x → Et x = E x := fun x hx => by
    simp only [hEt, max_eq_left hx]
  have hSt' : ∀ x, ξp ≤ x → St x = -u x + L * v x := fun x hx => by
    simp only [hSt, max_eq_left hx]
  have hE0 : ∀ ξ, ξp ≤ ξ → 0 ≤ Et ξ := fun ξ hξ => by
    rw [hEt' ξ hξ]; exact (H.hE ξ (by linarith)).1
  have hE1 : ∀ ξ, ξp ≤ ξ → Et ξ ≤ ν * P ^ 2 / 2 := fun ξ hξ => by
    rw [hEt' ξ hξ]; exact (H.hE ξ (by linarith)).2
  have hmono : ∀ ξ, ξp ≤ ξ → gw a ξ ≤ gw a ξp := fun ξ hξ =>
    gw_anti_x ha0.le (by linarith) hξ
  have hm2 : ∀ ξ ∈ Icc ξp 2, gw a ξ * exp (-(2 * (1 / 40) * P * (2 - ξ))) ≤ gw a 2 :=
    fun ξ hξ => gw_hot_two ha0.le hP40 (by linarith [hξ.1]) hξ.2
  obtain ⟨hmom, hmomb⟩ := hot_moment_le ha1 hP0.le hξ1
  have hot1' : ∀ ξ, ξp ≤ ξ → |St ξ| ≤ Ap + Kh * (1 + ξ) ^ 5 := fun ξ hξ => by
    rw [hSt' ξ hξ]; exact hot1 ξ hξ
  have hot2' : ∀ ξ ∈ Icc ξp 2, |St ξ| ≤ Ap * exp (-(1 / 40 * P * (ξ - ξp))) +
      (Ap + 3 ^ 5 * Kh) * exp (-(1 / 40 * P * (2 - ξ))) + Kh * (1 + ξ) ^ 5 := fun ξ hξ => by
    rw [hSt' ξ hξ.1, hAp]; exact hot2 ξ hξ
  -- the scale bounds `s₁`–`s₄`
  have hg1 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  have hPg1 : P * gw a 1 ≤ 120 * a ^ 2 := by rw [hg1]; exact H.hm1.2
  have hM10 := clM10_nonneg
  have hN0 : 0 ≤ 240 * a ^ 2 * (1 + clM10) := by positivity
  have s1 : P * gw a ξp ≤ 240 * a ^ 2 * (1 + clM10) + 2 := by
    have h1 : P * gw a ξp ≤ P * gw a 1 :=
      mul_le_mul_of_nonneg_left (gw_anti_x ha0.le zero_le_one hξ1) hP0.le
    have h2 : 120 * a ^ 2 ≤ 240 * a ^ 2 * (1 + clM10) := by
      have h3 : 0 ≤ a ^ 2 := sq_nonneg a
      have h4 : 0 ≤ 240 * a ^ 2 * clM10 := by positivity
      have e : 240 * a ^ 2 * (1 + clM10) = 240 * a ^ 2 + 240 * a ^ 2 * clM10 := by ring
      linarith
    linarith
  have hP2g : P ^ 2 * gw a 2 ≤ 1 := by
    have hg2 : gw a 2 = exp (-(2 * a)) := by unfold gw; congr 1; ring
    have hPe : P ^ 2 ≤ exp a ^ 2 := pow_le_pow_left₀ hP0.le H.hPa.2 2
    have he : exp a ^ 2 * exp (-(2 * a)) = 1 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    rw [hg2]
    have := mul_le_mul_of_nonneg_right hPe (exp_pos (-(2 * a))).le
    linarith
  have s2 : P ^ 2 * gw a 2 * (2 - ξp) ≤ 240 * a ^ 2 * (1 + clM10) + 2 := by
    have h1 : 2 - ξp ≤ 1 := by linarith
    have h0 : 0 ≤ 2 - ξp := by linarith
    have h2 : P ^ 2 * gw a 2 * (2 - ξp) ≤ 1 * 1 :=
      mul_le_mul hP2g h1 h0 zero_le_one
    linarith
  have s3 : P ^ 2 * ∫ ξ in Ioi 2, gw a ξ ≤ 240 * a ^ 2 * (1 + clM10) + 2 := by
    have h1 := gw_tail_two ha0
    have hI0 : 0 ≤ ∫ ξ in Ioi (2 : ℝ), gw a ξ :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => (gw_pos a x).le
    have hg2 : gw a 2 = exp (-(2 * a)) := by unfold gw; congr 1; ring
    have h2 : exp (-(2 * a)) / (2 * a) ≤ exp (-(2 * a)) := by
      rw [div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (exp_pos _).le (by linarith)
    have h3 : P ^ 2 * ∫ ξ in Ioi 2, gw a ξ ≤ P ^ 2 * exp (-(2 * a)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg P)
    rw [← hg2] at h3
    linarith
  have s4 : P * ∫ ξ in Ici ξp, gw a ξ * (1 + ξ) ^ 10 ≤ 240 * a ^ 2 * (1 + clM10) + 2 := by
    have h1 : 2 * (P * gw a 1) * clM10 ≤ 2 * (120 * a ^ 2) * clM10 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPg1 (by norm_num)) hM10
    have h3 : 0 ≤ a ^ 2 := sq_nonneg a
    have e : 240 * a ^ 2 * (1 + clM10) = 240 * a ^ 2 + 2 * (120 * a ^ 2) * clM10 := by ring
    linarith
  obtain ⟨hint, -⟩ := thmB_hot_piece (by linarith) hξ2 hP0 (by norm_num : (0 : ℝ) < 1 / 40)
    hν0.le hAp0 hKh0 hgc hEtc hStc (fun ξ => (gw_pos a ξ).le) hE0 hE1 hmono hm2 hmom hot1' hot2'
  have hb := thmB_hot_piece_scaled (by linarith) hξ2 hP0 (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 40) hν0.le hAp0 hKh0 hgc hEtc hStc (fun ξ => (gw_pos a ξ).le)
    hE0 hE1 hmono hm2 hmom hot1' hot2' s1 s2 s3 s4
  have hcongr : ∀ x ∈ Ioi ξp, gw a x * Et x * St x ^ 2 = gw a x * E x * (-u x + L * v x) ^ 2 :=
    fun x hx => by rw [hEt' x (le_of_lt hx), hSt' x (le_of_lt hx)]
  have hint' : IntegrableOn (fun x => gw a x * E x * (-u x + L * v x) ^ 2) (Ioi ξp) :=
    (hint.mono_set Ioi_subset_Ici_self).congr_fun hcongr measurableSet_Ioi
  refine ⟨hint', ?_⟩
  have e1 : ∫ x in Ioi ξp, gw a x * E x * (-u x + L * v x) ^ 2 =
      ∫ x in Ici ξp, gw a x * Et x * St x ^ 2 := by
    rw [integral_Ici_eq_integral_Ioi]
    exact (setIntegral_congr_fun measurableSet_Ioi hcongr).symm
  rw [e1]
  have e2 : (1 : ℝ) / (2 * (1 / 40)) = 20 := by norm_num
  rw [e2] at hb
  exact hb

end HotPiece

end ThermoBlowup
