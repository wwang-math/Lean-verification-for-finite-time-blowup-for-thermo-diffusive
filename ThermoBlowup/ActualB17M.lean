import ThermoBlowup.ActualB17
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
/-
Copyright (c) 2026. All rights reserved.

Theorem `ampadjv4:theorem` for the actual amplitude row, part 17: the cold fuel, the cold
temperature and the hot fuel row.

* `actual_cold_fuelM` (`ampadjv4:coldfuel`): `D = Ψ - cU₀` (`c = ψ_u(0)`, `U₀ = f/f(0)`) solves
  `D = 𝒱_ν[(E - μ)D + λΨ] - 𝒱_ν[LhEψ_v]`; the weighted absorption (`cold_weighted_absorb`) gives
  `m_ν|D| ≤ 2(|λ|Ψ̄/a + L²E_c(1 + N²))` on `[0, ξ₋]`.
* `actual_cold_tempM` (`ampadjv4:coldtemp`): from `ψ_v = ψ_v(0) + λ𝒱₁ψ_v - 𝒱₁(Fς)`,
  `sup_{[0,ξ₋]}|ψ_v| ≤ 2(V_X + 2ε)` when `|λ|e^{a/2} ≤ ¼`, `V_X ≥ |ψ_v(ξ₋)|`,
  `ε = e^{a/2}E_cP(1 + L)(1 + N²)`.
* `actual_hot_uM`: `|ψ_u| ≤ (10S̄ + Σ̄)(1 + ξ)` for `ξ ≥ ξ₋`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

section ColdFuel
variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}
set_option maxHeartbeats 1000000 in
/-- **`(ampadjv4:coldfuel)`**: `m_ν|Ψ - cU₀| ≤ 2(|λ|Ψ̄/a + L²E_c(1 + N²))` on `[0, ξ₋]`. -/
theorem actual_cold_fuelM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') {Np : ℝ}
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) {Ψm : ℝ}
    (hΨ : ∀ ξ ∈ Icc 0 (stripX P (-(Mc * log P))), |psiT a ν u ξ| ≤ Ψm)
    (hΘ : Cq * P ^ 2 * exp (-(Mc * log P)) + μ ≤ a / 2) :
    ∀ ξ ∈ Icc 0 (stripX P (-(Mc * log P))), gw (a * ν⁻¹) ξ * |adjD a ν u f ξ| ≤
      2 * (|lam| * Ψm / a + ν⁻¹ * ν⁻¹ * (Cq * P ^ 2 * exp (-(Mc * log P))) * (1 + Np ^ 2)) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 ≤ μ := le_trans (by positivity) (H.hμ.1)
  obtain ⟨hX0, -⟩ := xi_minus_factsM (Mc := Mc) H
  obtain ⟨hX1, -⟩ := xi_minus_le_oneM (Mc := Mc) H
  set X := stripX P (-(Mc * log P)) with hXdef
  set Ec := Cq * P ^ 2 * exp (-(Mc * log P)) with hEcdef
  have hEc : ∀ x ∈ Icc 0 X, 0 ≤ E x ∧ E x ≤ Ec := fun x hx =>
    ⟨(H.hE x hx.1).1, H.hH4 x hx⟩
  have hEc0 : 0 ≤ Ec := le_trans (hEc 0 ⟨le_rfl, hX0⟩).1 (hEc 0 ⟨le_rfl, hX0⟩).2
  have hf0 : 0 < f 0 := (H.henv 0 le_rfl).1
  have hΨm0 : 0 ≤ Ψm := le_trans (abs_nonneg _) (hΨ 0 ⟨le_rfl, hX0⟩)
  -- continuity
  have cE : Continuous fun s => E (max s 0) := continuous_ext0 H.hEc
  have cu : Continuous fun s => u (max s 0) := continuous_ext0 R.cu
  have cv : Continuous fun s => v (max s 0) := continuous_ext0 R.cv
  have cf : Continuous fun s => f (max s 0) := continuous_ext0 H.hfc
  have cψ : Continuous (psiT a ν u) := continuous_psiT R.cu
  have cD : Continuous (adjD a ν u f) := cψ.sub (continuous_const.mul (cf.div_const _))
  have hθc : Continuous fun s => E (max s 0) - μ := cE.sub continuous_const
  have hg₀c : Continuous fun s => lam * psiT a ν u s := continuous_const.mul cψ
  have hrc : Continuous fun s => ν⁻¹ * (hRat a ν s * E (max s 0) * v (max s 0)) :=
    continuous_const.mul (((continuous_hRat a ν).mul cE).mul cv)
  -- the Volterra equation of `D`
  have heq : ∀ ξ ∈ Icc 0 X, adjD a ν u f ξ =
      coldK a ν⁻¹ (fun s => (E (max s 0) - μ) * adjD a ν u f s + lam * psiT a ν u s) ξ +
        -coldK a ν⁻¹ (fun s => ν⁻¹ * (hRat a ν s * E (max s 0) * v (max s 0))) ξ := by
    intro ξ hξ
    have h1 := R.psi_volterra hν0 H.hEc hξ.1
    have h2 := fuel_volterraM (Mc := Mc) H hξ.1
    set Φs : ℝ → ℝ := fun s => (lam - μ) * psiT a ν u s -
      hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)) with hΦs
    set Φf : ℝ → ℝ := fun s => (E (max s 0) - μ) * f (max s 0) with hΦf
    have cΦs : Continuous Φs := (continuous_const.mul cψ).sub
      (((continuous_hRat a ν).mul cE).mul (cu.neg.add (continuous_const.mul cv)))
    have cΦf : Continuous Φf := hθc.mul cf
    have hfun : (fun s => Φs s - u 0 / f 0 * Φf s) = fun s =>
        ((E (max s 0) - μ) * adjD a ν u f s + lam * psiT a ν u s) -
          ν⁻¹ * (hRat a ν s * E (max s 0) * v (max s 0)) := by
      funext s
      simp only [hΦs, hΦf, adjD, psiT]
      field_simp
      ring
    have hl1 : coldK a ν⁻¹ (fun s => Φs s - u 0 / f 0 * Φf s) ξ =
        coldK a ν⁻¹ Φs ξ - u 0 / f 0 * coldK a ν⁻¹ Φf ξ := by
      rw [← coldK_const_mul]
      exact coldK_sub (Φ := Φs) (Ψ := fun s => u 0 / f 0 * Φf s) cΦs (continuous_const.mul cΦf) ξ
    have hl2 : coldK a ν⁻¹ (fun s => ((E (max s 0) - μ) * adjD a ν u f s + lam * psiT a ν u s) -
          ν⁻¹ * (hRat a ν s * E (max s 0) * v (max s 0))) ξ =
        coldK a ν⁻¹ (fun s => (E (max s 0) - μ) * adjD a ν u f s + lam * psiT a ν u s) ξ -
          coldK a ν⁻¹ (fun s => ν⁻¹ * (hRat a ν s * E (max s 0) * v (max s 0))) ξ :=
      coldK_sub ((hθc.mul cD).add hg₀c) hrc ξ
    rw [hfun] at hl1
    have hD : adjD a ν u f ξ = psiT a ν u ξ - u 0 * (f ξ / f 0) := by
      unfold adjD; rw [max_eq_left hξ.1]
    rw [hD, h1, psiT_zero, h2]
    have e : u 0 * ((f 0 + coldK a ν⁻¹ Φf ξ) / f 0) = u 0 + u 0 / f 0 * coldK a ν⁻¹ Φf ξ := by
      field_simp
    rw [e]
    linarith
  -- the bounds for the absorption
  have hθb : ∀ s ∈ Icc 0 X, |E (max s 0) - μ| ≤ Ec + μ := by
    intro s hs
    rw [max_eq_left hs.1]
    obtain ⟨h0, h1⟩ := hEc s hs
    rw [abs_le]; constructor <;> linarith
  have hg₀b : ∀ s ∈ Icc 0 X, |lam * psiT a ν u s| ≤ (|lam| * Ψm) * expSq (a * ν⁻¹ / 2) s := by
    intro s hs
    rw [abs_mul]
    have h1 := one_le_expSq (by positivity : (0 : ℝ) ≤ a * ν⁻¹ / 2) s
    have h2 := mul_le_mul_of_nonneg_left (hΨ s hs) (abs_nonneg lam)
    exact h2.trans (le_mul_of_one_le_right (by positivity) h1)
  obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le ha2 R.cv hv hv2
  have hr : ∀ ξ ∈ Icc 0 X, gw (a * ν⁻¹) ξ *
      |-coldK a ν⁻¹ (fun s => ν⁻¹ * (hRat a ν s * E (max s 0) * v (max s 0))) ξ| ≤
        ν⁻¹ * ν⁻¹ * Ec * (1 + Np ^ 2) := by
    intro ξ hξ
    rw [abs_neg]
    have h := coldK_L1 (a := a) (L := ν⁻¹) ha0.le hL0.le hξ.1 hrc
    have hcongr : ∫ s in (0 : ℝ)..ξ, gw (a * ν⁻¹) s *
        |ν⁻¹ * (hRat a ν s * E (max s 0) * v (max s 0))| =
        ∫ s in (0 : ℝ)..ξ, ν⁻¹ * (gw a s * E s * |v s|) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hξ.1] at hs; exact hs.1
      simp only [max_eq_left hs0]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos (hRat_pos a ν s),
        abs_of_nonneg (H.hE s hs0).1, gw_eq_mul_hRat a ν s]
      ring
    rw [hcongr] at h
    have hcv : ContinuousOn (fun s => gw a s * |v s|) (Ici 0) :=
      (continuous_gw a).continuousOn.mul R.cv.abs
    have hcEv : ContinuousOn (fun s => ν⁻¹ * (gw a s * E s * |v s|)) (Ici 0) :=
      continuousOn_const.mul (((continuous_gw a).continuousOn.mul H.hEc).mul R.cv.abs)
    have hI1 : ∫ s in (0 : ℝ)..ξ, ν⁻¹ * (gw a s * E s * |v s|) ≤
        ∫ s in (0 : ℝ)..ξ, ν⁻¹ * Ec * (gw a s * |v s|) := by
      refine intervalIntegral.integral_mono_on hξ.1
        ((hcEv.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ.1)
        (((hcv.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ.1).const_mul _)
        fun s hs => ?_
      obtain ⟨hE0, hE1⟩ := hEc s ⟨hs.1, hs.2.trans hξ.2⟩
      have hg := (gw_pos a s).le
      have : gw a s * E s * |v s| ≤ Ec * (gw a s * |v s|) := by
        have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hg (abs_nonneg (v s)))
        linarith [show gw a s * E s * |v s| = gw a s * |v s| * E s by ring]
      have := mul_le_mul_of_nonneg_left this hL0.le
      linarith [show ν⁻¹ * Ec * (gw a s * |v s|) = ν⁻¹ * (Ec * (gw a s * |v s|)) by ring]
    have hI2 : ∫ s in (0 : ℝ)..ξ, gw a s * |v s| ≤ 1 + Np ^ 2 := by
      rw [intervalIntegral.integral_of_le hξ.1]
      have h4 : ∫ x in Ioc 0 ξ, gw a x * |v x| ≤ ∫ x in Ioi 0, gw a x * |v x| :=
        setIntegral_mono_set hIv (Filter.Eventually.of_forall fun x =>
          mul_nonneg (gw_pos a x).le (abs_nonneg (v x)))
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      nlinarith [sq_nonneg Np]
    have hI1' : ∫ s in (0 : ℝ)..ξ, ν⁻¹ * Ec * (gw a s * |v s|) =
        ν⁻¹ * Ec * ∫ s in (0 : ℝ)..ξ, gw a s * |v s| := intervalIntegral.integral_const_mul _ _
    rw [hI1'] at hI1
    have hξ1 : ξ ≤ 1 := hξ.2.trans hX1
    have hc0 : 0 ≤ ν⁻¹ * Ec := by positivity
    have k1 : ν⁻¹ * Ec * ∫ s in (0 : ℝ)..ξ, gw a s * |v s| ≤ ν⁻¹ * Ec * (1 + Np ^ 2) :=
      mul_le_mul_of_nonneg_left hI2 hc0
    have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..ξ, ν⁻¹ * (gw a s * E s * |v s|) :=
      intervalIntegral.integral_nonneg hξ.1 fun s hs => by
        have := (H.hE s hs.1).1; have := gw_pos a s; positivity
    calc gw (a * ν⁻¹) ξ * |coldK a ν⁻¹ (fun s => ν⁻¹ * (hRat a ν s * E (max s 0) * v (max s 0))) ξ|
        ≤ ξ * ν⁻¹ * ∫ s in (0 : ℝ)..ξ, ν⁻¹ * (gw a s * E s * |v s|) := h
      _ ≤ 1 * ν⁻¹ * (ν⁻¹ * Ec * (1 + Np ^ 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hξ1 hL0.le) (hI1.trans k1) hJ0
          positivity
      _ = ν⁻¹ * ν⁻¹ * Ec * (1 + Np ^ 2) := by ring
  have h := cold_weighted_absorb (a := a) (L := ν⁻¹) (Θ := Ec + μ) (G₀ := |lam| * Ψm)
    (K := ν⁻¹ * ν⁻¹ * Ec * (1 + Np ^ 2)) ha0 hL0.le hX0 cD hθc hg₀c heq hθb hΘ hg₀b hr
  intro ξ hξ
  have := h ξ hξ
  linarith [show |lam| * Ψm / a = |lam| * Ψm / a from rfl]

set_option maxHeartbeats 1000000 in
/-- **`(ampadjv4:coldtemp)`**: `sup_{[0,ξ₋]}|ψ_v| ≤ 2(V_X + 2ε)`. -/
theorem actual_cold_tempM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) {VX : ℝ}
    (hvX : |v (stripX P (-(Mc * log P)))| ≤ VX)
    (hsmall : |lam| * expSq (a * 1 / 2) 1 ≤ 1 / 4) :
    ∀ ξ ∈ Icc 0 (stripX P (-(Mc * log P))), |v ξ| ≤
      2 * (VX + 2 * (expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 * exp (-(Mc * log P)) *
        ((1 + ν⁻¹) * (1 + Np ^ 2)))))) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  obtain ⟨hX0, -⟩ := xi_minus_factsM (Mc := Mc) H
  obtain ⟨hX1, -⟩ := xi_minus_le_oneM (Mc := Mc) H
  set X := stripX P (-(Mc * log P)) with hXdef
  set Ec := Cq * P ^ 2 * exp (-(Mc * log P)) with hEcdef
  have hEc0 : 0 ≤ Ec := le_trans (H.hE 0 le_rfl).1 (H.hH4 0 ⟨le_rfl, hX0⟩)
  set k₁ := expSq (a * 1 / 2) 1 with hk₁
  have hk₁0 : 0 < k₁ := expSq_pos _ _
  set ε := k₁ * (P * (Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)))) with hεdef
  -- continuity and the maximum `V_c`
  have cv : Continuous fun s => v (max s 0) := continuous_ext0 R.cv
  have cu : Continuous fun s => u (max s 0) := continuous_ext0 R.cu
  have cF : Continuous fun s => F (max s 0) := continuous_ext0 H.hFc
  have cς : Continuous fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)) :=
    cF.mul (cu.neg.add (continuous_const.mul cv))
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX0)
    (R.cv.abs.mono (Icc_subset_Ici_self : Icc 0 X ⊆ Ici 0))
  set Vc := |v x₀| with hVc
  have hVcall : ∀ ξ ∈ Icc 0 X, |v ξ| ≤ Vc := fun ξ hξ => hmax hξ
  have hVc0 : 0 ≤ Vc := abs_nonneg _
  -- the two Volterra terms
  have hK1 : ∀ ξ ∈ Icc 0 X, |coldK a 1 (fun s => v (max s 0)) ξ| ≤ Vc * k₁ := by
    intro ξ hξ
    have h1 := abs_coldK_le (a := a) (L := 1) zero_le_one hξ.1 cv
    have h2 := coldK_mono (a := a) (L := 1) (Φ := fun s => |v (max s 0)|) (Ψ := fun _ => Vc * 1)
      zero_le_one hξ.1 (continuous_abs.comp cv) continuous_const fun s hs => by
        show |v (max s 0)| ≤ Vc * 1
        rw [mul_one, max_eq_left hs.1]; exact hVcall s ⟨hs.1, hs.2.trans hξ.2⟩
    have h3 : coldK a 1 (fun _ => Vc * 1) ξ = Vc * coldK a 1 (fun _ => 1) ξ :=
      coldK_const_mul a 1 Vc (fun _ => 1) ξ
    have h4 := coldK_one_le (a := a) (L := 1) ha0.le zero_le_one hξ.1
    have hξ1 : ξ ≤ 1 := hξ.2.trans hX1
    have h5 : ξ ^ 2 * 1 * expSq (a * 1 / 2) ξ ≤ k₁ := by
      have hξ2 : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ.1 hξ1
      have he : expSq (a * 1 / 2) ξ ≤ k₁ := expSq_le_expSq (by positivity) hξ.1 hξ1
      have := expSq_pos (a * 1 / 2) ξ
      calc ξ ^ 2 * 1 * expSq (a * 1 / 2) ξ ≤ 1 * 1 * k₁ := by gcongr
        _ = k₁ := by ring
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) hVc0
    linarith
  have hK2 : ∀ ξ ∈ Icc 0 X, |coldK a 1 (fun s => F (max s 0) *
      (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ| ≤ ε := by
    intro ξ hξ
    have hξ1 : ξ ≤ 1 := hξ.2.trans hX1
    have h := cold_forcing_bound (a := a) (L := 1) ha0.le zero_le_one hξ.1 cς
    have hcongr : ∫ s in (0 : ℝ)..ξ, gw (a * 1) s *
        |F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))| =
        ∫ s in (0 : ℝ)..ξ, gw a s * F s * |-u s + ν⁻¹ * v s| := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hξ.1] at hs; exact hs.1
      have hF0 : 0 ≤ F s := by
        rw [H.hF s hs0]; exact mul_nonneg (H.hE s hs0).1 (H.henv s hs0).1.le
      simp only [max_eq_left hs0, mul_one]
      rw [abs_mul, abs_of_nonneg hF0]; ring
    rw [hcongr] at h
    have hflux := cold_flux_leM (Mc := Mc) R H hu hu2 hv hv2 hξ
    have hc3 : ContinuousOn (fun s => gw a s * E s * |-u s + ν⁻¹ * v s|) (Ici 0) :=
      ((continuous_gw a).continuousOn.mul H.hEc).mul
        (R.cu.neg.add (continuousOn_const.mul R.cv)).abs
    have hc4 : ContinuousOn (fun s => gw a s * F s * |-u s + ν⁻¹ * v s|) (Ici 0) :=
      ((continuous_gw a).continuousOn.mul H.hFc).mul
        (R.cu.neg.add (continuousOn_const.mul R.cv)).abs
    have hmono : ∫ s in (0 : ℝ)..ξ, gw a s * F s * |-u s + ν⁻¹ * v s| ≤
        ∫ s in (0 : ℝ)..ξ, P * (gw a s * E s * |-u s + ν⁻¹ * v s|) := by
      refine intervalIntegral.integral_mono_on hξ.1
        ((hc4.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ.1)
        (((hc3.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ.1).const_mul _)
        fun s hs => ?_
      have hs0 := hs.1
      have hsX : s ∈ Icc 0 (1 + (-(Mc * log P) - innerC0) / P) := ⟨hs0, hs.2.trans hξ.2⟩
      have hf1 : f s ≤ P := (H.hfcold s hsX).trans H.hf0
      have hE0 := (H.hE s hs0).1
      rw [H.hF s hs0]
      have hg := (gw_pos a s).le
      have : E s * f s ≤ E s * P := mul_le_mul_of_nonneg_left hf1 hE0
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hg (abs_nonneg (-u s + ν⁻¹ * v s)))
      nlinarith [abs_nonneg (-u s + ν⁻¹ * v s)]
    rw [intervalIntegral.integral_const_mul] at hmono
    have hI : ∫ s in (0 : ℝ)..ξ, gw a s * F s * |-u s + ν⁻¹ * v s| ≤
        P * (Ec * ((1 + ν⁻¹) * (1 + Np ^ 2))) :=
      hmono.trans (mul_le_mul_of_nonneg_left hflux hP0.le)
    have hI0 : 0 ≤ ∫ s in (0 : ℝ)..ξ, gw a s * F s * |-u s + ν⁻¹ * v s| :=
      intervalIntegral.integral_nonneg hξ.1 fun s hs => by
        have hF0 : 0 ≤ F s := by
          rw [H.hF s hs.1]; exact mul_nonneg (H.hE s hs.1).1 (H.henv s hs.1).1.le
        have := gw_pos a s
        positivity
    have he : expSq (a * 1 / 2) ξ ≤ k₁ := expSq_le_expSq (by positivity) hξ.1 hξ1
    have hk : ξ * (1 * expSq (a * 1 / 2) ξ) ≤ k₁ := by
      have := expSq_pos (a * 1 / 2) ξ
      calc ξ * (1 * expSq (a * 1 / 2) ξ) ≤ 1 * (1 * k₁) := by gcongr
        _ = k₁ := by ring
    calc _ ≤ ξ * (1 * expSq (a * 1 / 2) ξ) *
          ∫ s in (0 : ℝ)..ξ, gw a s * F s * |-u s + ν⁻¹ * v s| := h
      _ ≤ k₁ * (P * (Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)))) :=
          mul_le_mul hk hI hI0 hk₁0.le
  -- the equation at `ξ` and at `X`
  have hrep : ∀ ξ ∈ Icc 0 X, v ξ = v 0 + lam * coldK a 1 (fun s => v (max s 0)) ξ -
      coldK a 1 (fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ := by
    intro ξ hξ
    have h := R.v_volterra H.hFc hξ.1
    rw [← coldK_const_mul]
    rw [h]
    have := coldK_sub (a := a) (L := 1) (Φ := fun s => lam * v (max s 0))
      (Ψ := fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)))
      (continuous_const.mul cv) cς ξ
    rw [this]; ring
  have hbound : ∀ ξ ∈ Icc 0 X, |v ξ| ≤ |v 0| + |lam| * (Vc * k₁) + ε := by
    intro ξ hξ
    have h := hrep ξ hξ
    have h1 := hK1 ξ hξ
    have h2 := hK2 ξ hξ
    have h3 : |lam * coldK a 1 (fun s => v (max s 0)) ξ| ≤ |lam| * (Vc * k₁) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    rw [h]
    calc |v 0 + lam * coldK a 1 (fun s => v (max s 0)) ξ -
          coldK a 1 (fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ| ≤
          |v 0 + lam * coldK a 1 (fun s => v (max s 0)) ξ| +
            |coldK a 1 (fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ| :=
          abs_sub _ _
      _ ≤ |v 0| + |lam * coldK a 1 (fun s => v (max s 0)) ξ| + ε := by
          linarith [abs_add_le (v 0) (lam * coldK a 1 (fun s => v (max s 0)) ξ)]
      _ ≤ |v 0| + |lam| * (Vc * k₁) + ε := by linarith
  have hv0 : |v 0| ≤ VX + |lam| * (Vc * k₁) + ε := by
    have h := hrep X ⟨hX0, le_rfl⟩
    have h1 := hK1 X ⟨hX0, le_rfl⟩
    have h2 := hK2 X ⟨hX0, le_rfl⟩
    have h3 : |lam * coldK a 1 (fun s => v (max s 0)) X| ≤ |lam| * (Vc * k₁) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have e : v 0 = v X - lam * coldK a 1 (fun s => v (max s 0)) X +
        coldK a 1 (fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))) X := by
      linarith
    rw [e]
    have := abs_add_le (v X - lam * coldK a 1 (fun s => v (max s 0)) X)
      (coldK a 1 (fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))) X)
    have := abs_sub (v X) (lam * coldK a 1 (fun s => v (max s 0)) X)
    linarith
  have hlamk : |lam| * (Vc * k₁) ≤ Vc / 4 := by
    have := mul_le_mul_of_nonneg_left hsmall hVc0
    nlinarith
  have hVcb : Vc ≤ 2 * (VX + 2 * ε) := by
    have h := hbound x₀ hx₀
    rw [← hVc] at h
    linarith
  intro ξ hξ
  exact (hVcall ξ hξ).trans hVcb

end ColdFuel

section HotU

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **The fuel row for `ξ ≥ ξ₋`**: `|ψ_u| ≤ (10S̄ + Σ̄)(1 + ξ)`. -/
theorem actual_hot_uM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {SvB SgB : ℝ}
    (hSvB0 : 0 ≤ SvB) (hSv : ∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ SvB * (1 + ξ))
    (hSg : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ SgB)
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2) :
    ∀ x ≥ stripX P (-(Mc * log P)), |u x| ≤ (10 * SvB + SgB) * (1 + x) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  obtain ⟨hm0, hmp⟩ := xi_minus_factsM (Mc := Mc) H
  obtain ⟨hp1, hp2, -⟩ := xi_plus_factsM (Mc := Mc) H
  have hSgx := strip_sigma_xiM (Mc := Mc) H hSg
  have hPl := P_large H.ha H.hPa.1
  have hZ : (Mc * log P) ∈ Icc (-(Mc * log P)) (Mc * log P) := by
    have := one_le_log_of_large hPl
    exact ⟨by linarith, le_rfl⟩
  have hSgB0 : 0 ≤ SgB := le_trans (abs_nonneg _) (hSg _ hZ)
  -- on the strip: `ψ_u = Lψ_v - ς`
  have hstrip : ∀ x ∈ Icc (stripX P (-(Mc * log P))) (stripX P (Mc * log P)),
      |u x| ≤ 2 * SvB * (1 + x) + SgB := by
    intro x hx
    have h1 := hSv x hx.1
    have h2 := hSgx x hx
    have e : u x = ν⁻¹ * v x - (-u x + ν⁻¹ * v x) := by ring
    rw [e]
    have h3 := abs_sub (ν⁻¹ * v x) (-u x + ν⁻¹ * v x)
    rw [abs_mul, abs_of_pos hL0] at h3
    have h4 : ν⁻¹ * |v x| ≤ 2 * (SvB * (1 + x)) :=
      mul_le_mul hL2 h1 (abs_nonneg _) (by norm_num)
    linarith
  -- on the hot side: Lemma `directv4:lem:fuelhot`
  obtain ⟨-, -, hfh⟩ := actual_hot_packageM (Mc := Mc) (S := SvB)
    (Ap := |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))|)
    (Φ := (|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 18 * ν⁻¹ * SvB) *
      (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
      (|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 6 * ν⁻¹ * SvB) *
        exp (-(P / 50)) / (2 * a))
    R H G hSvB0 (fun t ht => hSv t (hmp.trans ht)) rfl rfl hlam hμ1 hcond hcond2 hcond3 hcond4
    hfsmall
  intro x hx
  have hx0 : 0 ≤ x := hm0.trans hx
  rcases le_or_gt x (stripX P (Mc * log P)) with h | h
  · have := hstrip x ⟨hx, h⟩
    have : SgB ≤ SgB * (1 + x) := le_mul_of_one_le_right hSgB0 (by linarith)
    nlinarith
  · have h1 := hfh x h.le
    have h2 := hstrip (stripX P (Mc * log P)) ⟨hmp, le_rfl⟩
    have h3 : 2 * ν⁻¹ * SvB * (1 + x) ≤ 4 * SvB * (1 + x) := by
      have : 2 * ν⁻¹ * SvB ≤ 4 * SvB := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h4 : 2 * SvB * (1 + stripX P (Mc * log P)) ≤ 6 * SvB * (1 + x) := by
      have : 1 + stripX P (Mc * log P) ≤ 3 * (1 + x) := by linarith
      nlinarith
    have h5 : SgB ≤ SgB * (1 + x) := le_mul_of_one_le_right hSgB0 (by linarith)
    nlinarith

end HotU

end ThermoBlowup
