/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track F (File 5a): Algebraic & Analytic Helpers for `rc9:admissible` (F2)

Non-private copy of the pure helper lemmas from `DynVIIC6.lean` (lines 72–1564), split into a
dedicated low-RSS module so that `FinF5.lean` can assemble the SEAMS S12-repaired
`rc9_admissible_of_cols_final` without editing the frozen snapshot `DynVIIC6.lean`.
-/
import ThermoBlowup.DynVIIC5

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.F.AdmHelpers

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIC

lemma abs_sum4_le (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3| ≤
      |a0| * |b0| + |a1| * |b1| + |a2| * |b2| + |a3| * |b3| := by
  calc |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3|
      ≤ |a0 * b0 + a1 * b1 + a2 * b2| + |a3 * b3| := abs_add_le _ _
    _ ≤ |a0 * b0 + a1 * b1| + |a2 * b2| + |a3 * b3| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |a0 * b0| + |a1 * b1| + |a2 * b2| + |a3 * b3| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ = |a0| * |b0| + |a1| * |b1| + |a2| * |b2| + |a3| * |b3| := by simp only [abs_mul]

lemma abs_le_one_of_Icc {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : |t| ≤ 1 :=
  abs_le.mpr ⟨by linarith only [h.1], h.2⟩

lemma etaCoord_mono {P x y : ℝ} (hP : 0 ≤ P) (hxy : x ≤ y) :
    etaCoord P x ≤ etaCoord P y := by
  unfold etaCoord
  have h1 := mul_le_mul_of_nonneg_left (show x - 1 ≤ y - 1 by linarith only [hxy]) hP
  linarith only [h1]

structure NmultBounds (CX Cst Np Nlay Naux Nfc Nrel Nsc Nm : ℝ) : Prop where
  ge1 : 1 ≤ Nm
  lay : Nlay ≤ Nm
  aux : 2 * Naux ≤ Nm
  fc : Nfc ≤ Nm
  rel : Nrel ≤ Nm
  sc : 1 + Nsc + 2 * Naux ≤ Nm
  np3 : 3 * (1 + Np) ^ 3 ≤ Nm
  cst3 : 3 * (3 * Cst + 2) ≤ Nm
  cx3 : 3 * (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) ≤ Nm
  cx3_pure : CX ^ 3 ≤ Nm
  npAdd : 3 * ((1 + Np) ^ 3 + Np) ≤ Nm
  g1 : 25 * CX ^ 3 * (1 + Np) ^ 4 ≤ Nm
  g3 : 64 * CX ^ 4 * (1 + Np) ^ 6 * (1 + Nsc + Naux) ≤ Nm

lemma nmult_scale_bounds {CX Cst Np Nlay Naux Nfc Nrel Nsc Nm : ℝ}
    (hCX : 7 ≤ CX) (hCst : 0 < Cst) (hNp : 0 < Np)
    (hlay : 0 ≤ Nlay) (haux : 0 ≤ Naux) (hfc : 0 ≤ Nfc) (hrel : 0 ≤ Nrel) (hsc : 0 ≤ Nsc)
    (hNm : Nm = 256 * CX ^ 6 * (Cst + 2) * (1 + Np) ^ 6 * (1 + Nlay + Naux + Nfc + Nrel + Nsc)) :
    NmultBounds CX Cst Np Nlay Naux Nfc Nrel Nsc Nm := by
  have hCX1 : 1 ≤ CX := by linarith only [hCX]
  have h1Np : 1 ≤ 1 + Np := by linarith only [hNp]
  have hCX6 : 1 ≤ CX ^ 6 := one_le_pow₀ hCX1
  have hNp6 : 1 ≤ (1 + Np) ^ 6 := one_le_pow₀ h1Np
  have hCst1 : 1 ≤ Cst + 2 := by linarith only [hCst]
  have hS1 : 1 ≤ 1 + Nlay + Naux + Nfc + Nrel + Nsc := by linarith only [hlay, haux, hfc, hrel, hsc]
  have hF_ge : 256 ≤ 256 * CX ^ 6 * (Cst + 2) * (1 + Np) ^ 6 := by
    have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCX6 hCst1) hNp6
    have h2 : 256 * 1 ≤ 256 * (CX ^ 6 * (Cst + 2) * (1 + Np) ^ 6) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    simpa only [mul_one, mul_assoc] using h2
  have hNm_geF : 256 * CX ^ 6 * (Cst + 2) * (1 + Np) ^ 6 ≤ Nm := by
    rw [hNm]; exact le_mul_of_one_le_right (by linarith only [hF_ge]) hS1
  have hNm_geS : 256 * (1 + Nlay + Naux + Nfc + Nrel + Nsc) ≤ Nm := by
    rw [hNm]; exact mul_le_mul_of_nonneg_right hF_ge (by linarith only [hS1])
  have hF_Np6 : 256 * (1 + Np) ^ 6 ≤ 256 * CX ^ 6 * (Cst + 2) * (1 + Np) ^ 6 := by
    have h1 := one_le_mul_of_one_le_of_one_le hCX6 hCst1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 + Np) ^ 6)
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 256)
    simpa only [one_mul, mul_assoc] using h3
  have hF_Cst : 256 * (Cst + 2) ≤ 256 * CX ^ 6 * (Cst + 2) * (1 + Np) ^ 6 := by
    have h1 := one_le_mul_of_one_le_of_one_le hCX6 hNp6
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 256 * (Cst + 2))
    rw [mul_one] at h2
    exact h2.trans (le_of_eq (by ring))
  have hF_CXCst : 256 * CX ^ 6 * (Cst + 2) ≤ 256 * CX ^ 6 * (Cst + 2) * (1 + Np) ^ 6 :=
    le_mul_of_one_le_right (by positivity) hNp6
  have hNp3_6 : (1 + Np) ^ 3 ≤ (1 + Np) ^ 6 := pow_le_pow_right₀ h1Np (by norm_num)
  have hNp_6 : Np ≤ (1 + Np) ^ 6 :=
    (by linarith only : Np ≤ 1 + Np).trans (le_self_pow₀ h1Np (by norm_num))
  have hCX3_6 : CX ^ 3 ≤ CX ^ 6 := pow_le_pow_right₀ hCX1 (by norm_num)
  have hCX2_6 : CX ^ 2 ≤ CX ^ 6 := pow_le_pow_right₀ hCX1 (by norm_num)
  have hCX4_6 : CX ^ 4 ≤ CX ^ 6 := pow_le_pow_right₀ hCX1 (by norm_num)
  have hNp4_6 : (1 + Np) ^ 4 ≤ (1 + Np) ^ 6 := pow_le_pow_right₀ h1Np (by norm_num)
  refine ⟨by linarith only [hS1, hNm_geS],
    by linarith only [hNm_geS, hlay, haux, hfc, hrel, hsc],
    by linarith only [hNm_geS, hlay, haux, hfc, hrel, hsc],
    by linarith only [hNm_geS, hlay, haux, hfc, hrel, hsc],
    by linarith only [hNm_geS, hlay, haux, hfc, hrel, hsc],
    by linarith only [hNm_geS, hlay, haux, hfc, hrel, hsc],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by linarith only [hNp3_6, hNp6] : 3 * (1 + Np) ^ 3 ≤ 256 * (1 + Np) ^ 6).trans (hF_Np6.trans hNm_geF)
  · exact (by linarith only [hCst] : 3 * (3 * Cst + 2) ≤ 256 * (Cst + 2)).trans (hF_Cst.trans hNm_geF)
  · have h1 : Cst * CX ^ 3 ≤ Cst * CX ^ 6 := mul_le_mul_of_nonneg_left hCX3_6 hCst.le
    have h2 : 3 * (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) ≤ 256 * CX ^ 6 * (Cst + 2) := by
      have h3 : 3 * (Cst * CX ^ 6 + 2 * CX ^ 6 + CX ^ 6) = 3 * (Cst + 3) * CX ^ 6 := by ring
      have h4 : 3 * (Cst + 3) ≤ 256 * (Cst + 2) := by linarith only [hCst]
      have h5 := mul_le_mul_of_nonneg_right h4 (by linarith only [hCX6] : (0 : ℝ) ≤ CX ^ 6)
      have h6 : 256 * (Cst + 2) * CX ^ 6 = 256 * CX ^ 6 * (Cst + 2) := by ring
      linarith only [h1, hCX2_6, hCX6, h3, h5, h6]
    exact h2.trans (hF_CXCst.trans hNm_geF)
  · have h1 : CX ^ 3 ≤ 256 * CX ^ 6 * (Cst + 2) := by
      have h2 := mul_le_mul_of_nonneg_left
        (hCX3_6.trans (le_mul_of_one_le_right (by linarith only [hCX6]) hCst1)) (by norm_num : (0 : ℝ) ≤ 256)
      have h3 : CX ^ 3 ≤ 256 * CX ^ 3 := by
        have h0 : 0 ≤ CX ^ 3 := pow_nonneg (by linarith only [hCX1]) 3
        linarith only [h0]
      exact h3.trans (h2.trans (le_of_eq (by ring)))
    exact h1.trans (hF_CXCst.trans hNm_geF)
  · exact (by linarith only [hNp3_6, hNp_6, hNp6] : 3 * ((1 + Np) ^ 3 + Np) ≤ 256 * (1 + Np) ^ 6).trans
      (hF_Np6.trans hNm_geF)
  · have h1 : CX ^ 3 * (1 + Np) ^ 4 ≤ CX ^ 6 * (1 + Np) ^ 6 :=
      mul_le_mul hCX3_6 hNp4_6 (by positivity) (by positivity)
    have h2 : 25 * (CX ^ 3 * (1 + Np) ^ 4) ≤ 256 * (Cst + 2) * (CX ^ 6 * (1 + Np) ^ 6) :=
      mul_le_mul (by linarith only [hCst]) h1 (by positivity) (by positivity)
    exact (le_of_eq (by ring)).trans (h2.trans ((le_of_eq (by ring)).trans hNm_geF))
  · rw [hNm]
    have h1 : CX ^ 4 * (1 + Np) ^ 6 ≤ CX ^ 6 * (1 + Np) ^ 6 :=
      mul_le_mul_of_nonneg_right hCX4_6 (by positivity)
    have h2 : 64 * (CX ^ 4 * (1 + Np) ^ 6) ≤ 256 * (Cst + 2) * (CX ^ 6 * (1 + Np) ^ 6) :=
      mul_le_mul (by linarith only [hCst]) h1 (by positivity) (by positivity)
    have h2' : 64 * CX ^ 4 * (1 + Np) ^ 6 ≤ 256 * CX ^ 6 * (Cst + 2) * (1 + Np) ^ 6 :=
      (le_of_eq (by ring)).trans (h2.trans (le_of_eq (by ring)))
    have hS_le : 1 + Nsc + Naux ≤ 1 + Nlay + Naux + Nfc + Nrel + Nsc := by
      linarith only [hlay, hfc, hrel]
    exact mul_le_mul h2' hS_le (by linarith only [hsc, haux]) (by positivity)

lemma n0_scale_bounds {Np Nfr Nfa Namp N0 : ℝ}
    (hNp : 0 < Np) (hfr : 0 ≤ Nfr) (hfa : 0 ≤ Nfa) (hamp : 0 ≤ Namp)
    (hN0 : N0 = 21 * (1 + Np) * (1 + Nfr + Nfa + Namp)) :
    1 ≤ N0 ∧ Nfr ≤ N0 ∧ 21 * (1 + Np) * Nfr ≤ N0 ∧ Nfa ≤ N0 ∧ Namp ≤ N0 := by
  rw [hN0]
  have hs1 : 1 ≤ 1 + Nfr + Nfa + Namp := by linarith only [hfr, hfa, hamp]
  have h21 : 21 ≤ 21 * (1 + Np) := by linarith only [hNp]
  have hs_le : 21 * (1 + Nfr + Nfa + Namp) ≤ 21 * (1 + Np) * (1 + Nfr + Nfa + Namp) :=
    mul_le_mul_of_nonneg_right h21 (by linarith only [hs1])
  refine ⟨by linarith only [hs1, hs_le],
    by linarith only [hs_le, hfr, hfa, hamp],
    mul_le_mul_of_nonneg_left (by linarith only [hfa, hamp]) (by linarith only [hNp]),
    by linarith only [hs_le, hfr, hfa, hamp],
    by linarith only [hs_le, hfr, hfa, hamp]⟩

lemma adm_cold_part
    {ν Xc K Kf Kbig CbigK a₀ P₀ μ₀ Δ₀ Np_a Namp_a Nfa_a Nm_a S0_sum epsStar
      α0 α1 α2 α3 θ0 θ1 cs0 cs1 cs2 cs3 : ℝ}
    {z1 z2 sumU sumV d0 u0 u1 u2 u3 v0 v1 v2 v3 : ℝ → ℝ}
    (hXc5 : 5 < Xc) (hKf : 0 < Kf) (hP₀0 : 0 < P₀)
    (hμ₀0 : 0 < μ₀) (hNp_pos : 0 < Np_a) (hNamp_nn : 0 ≤ Namp_a) (hNfa_nn : 0 ≤ Nfa_a)
    (hlogP₀_pos : 0 < Real.log P₀) (hKbig_pos : 0 < Kbig) (hCK_pos : 0 < K) (hCbigK_nn : 0 ≤ CbigK)
    (hxc_lt1 : cutPoint (-K) P₀ < 1)
    (hxc_Cbig_le_xcbig : cutPoint (-CbigK) P₀ ≤ cutPoint (-Kbig) P₀)
    (hz1_eq : ∀ t, z1 t = kappa1Cutoff Xc t * kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (t - 1)) * sumU t)
    (hz2_eq : ∀ t, z2 t = kappa1Cutoff Xc t * sumV t)
    (hsumV_eq : ∀ x, sumV x = α0 * v0 x + α1 * v1 x + α2 * v2 x + α3 * v3 x)
    (hderiv_sumU : ∀ x, deriv sumU x = α0 * deriv u0 x + α1 * deriv u1 x + α2 * deriv u2 x + α3 * deriv u3 x)
    (hderiv_sumV : ∀ x, deriv sumV x = α0 * deriv v0 x + α1 * deriv v1 x + α2 * deriv v2 x + α3 * deriv v3 x)
    (hS0_eq : S0_sum = |α0| * cs0 + |α1| * cs1 + |α2| * cs2 + |α3| * cs3)
    (hS0_nn : 0 ≤ S0_sum) (hEps_eq : epsStar * Δ₀ = Nm_a * S0_sum)
    (hNm_ge1 : 1 ≤ Nm_a) (hNm_np3 : 3 * (1 + Np_a) ^ 3 ≤ Nm_a)
    (hsc0 : θ0 ≤ cs0) (hsc1 : θ1 ≤ cs1) (hsc2 : Nfa_a * P₀ ≤ cs2) (hsc3 : Namp_a / P₀ ≤ cs3)
    (hcs0_nn : 0 ≤ cs0) (hcs1_nn : 0 ≤ cs1) (hcs2_nn : 0 ≤ cs2)
    (hd0_nn : ∀ x ≥ 0, 0 ≤ d0 x)
    (hFr1_cold : ∀ x ∈ Icc 0 (cutPoint (-Kbig) P₀),
      |v0 x| ≤ θ0 * (1 + d0 x) ∧ gwNu a₀ ν x * |deriv u0 x| ≤ θ0 * μ₀ * P₀ ∧ gw a₀ x * |deriv v0 x| ≤ θ0)
    (hFr2_cold : ∀ x ∈ Icc 0 (cutPoint (-Kbig) P₀),
      |v1 x| ≤ θ1 * (1 + d0 x) ∧ gwNu a₀ ν x * |deriv u1 x| ≤ θ1 * μ₀ * P₀ ∧ gw a₀ x * |deriv v1 x| ≤ θ1)
    (hFa_cold : ∀ x ∈ Icc 0 (cutPoint (-Kbig) P₀),
      |v2 x| ≤ Nfa_a * P₀ ∧ gwNu a₀ ν x * |deriv u2 x| ≤ Nfa_a * P₀ * μ₀ * P₀ ∧ gw a₀ x * |deriv v2 x| ≤ Nfa_a * P₀)
    (hAmp_cold : ∀ x ∈ Icc 0 (cutPoint (-CbigK) P₀),
      |v3 x| ≤ (Namp_a / P₀) * (1 + d0 x) ∧
      gwNu a₀ ν x * |deriv u3 x| ≤ (Namp_a / P₀) * μ₀ * P₀ ∧
      gw a₀ x * |deriv v3 x| ≤ Namp_a / P₀)
    (hAmp_strip : ∀ x ≥ 0, |etaCoord P₀ x| ≤ CbigK * Real.log P₀ →
      |u3 x| + |v3 x| + P₀⁻¹ * (|deriv u3 x| + |deriv v3 x|) ≤ Namp_a / P₀)
    (hSum_strip : ∀ x ≥ 0, |etaCoord P₀ x| ≤ Kbig * Real.log P₀ →
      |sumU x| + |sumV x| + P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) ≤ S0_sum)
    (hgwNu_edge : ∀ x ≥ cutPoint (-CbigK) P₀, gwNu a₀ ν x ≤ 3 * (1 + Np_a) ^ 3 * μ₀)
    (hgw_edge : ∀ x ≥ cutPoint (-CbigK) P₀, gw a₀ x ≤ 3 * Np_a / P₀) :
    (∀ x ∈ Icc 0 (cutPoint (-K) P₀),
      |z2 x| ≤ S0_sum * (1 + d0 x) ∧
      gwNu a₀ ν x * |deriv z1 x| ≤ 3 * (1 + Np_a) ^ 3 * S0_sum * μ₀ * P₀ ∧
      gw a₀ x * |deriv z2 x| ≤ 3 * (1 + Np_a) ^ 3 * S0_sum) ∧
    (∀ x ∈ Icc 0 (cutPoint (-K) P₀),
      |z2 x| ≤ epsStar * Δ₀ * (1 + d0 x) ∧
      gwNu a₀ ν x * |deriv z1 x| ≤ epsStar * μ₀ * P₀ * Δ₀ ∧
      gw a₀ x * |deriv z2 x| ≤ epsStar * Δ₀) := by
  have hCold_S0 : ∀ x ∈ Icc 0 (cutPoint (-K) P₀),
      |z2 x| ≤ S0_sum * (1 + d0 x) ∧
      gwNu a₀ ν x * |deriv z1 x| ≤ 3 * (1 + Np_a) ^ 3 * S0_sum * μ₀ * P₀ ∧
      gw a₀ x * |deriv z2 x| ≤ 3 * (1 + Np_a) ^ 3 * S0_sum := by
    intro x hx
    have hκ1_ev : ∀ᶠ t in 𝓝 x, kappa1Cutoff Xc t = 1 :=
      Filter.Eventually.mono (Iio_mem_nhds (by linarith only [hx.2, hxc_lt1, hXc5] : x < Xc)) fun t ht =>
        (isKappa1_kappa1Cutoff Xc).2.2.1 t ht.le
    have hη_lt_2Kf : etaCoord P₀ x < 2 * Kf * Real.log P₀ := by
      have h1 : etaCoord P₀ x ≤ -(K * Real.log P₀) := by
        have h2 : etaCoord P₀ x ≤ etaCoord P₀ (cutPoint (-K) P₀) := etaCoord_mono hP₀0.le hx.2
        rwa [etaCoord_cutPoint hP₀0, neg_mul] at h2
      have h2 : 0 < K * Real.log P₀ := mul_pos hCK_pos hlogP₀_pos
      have h3 : 0 ≤ 2 * Kf * Real.log P₀ := mul_nonneg (by linarith only [hKf]) hlogP₀_pos.le
      linarith only [h1, h2, h3]
    have hκ2_ev : ∀ᶠ t in 𝓝 x, kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (t - 1)) = 1 := by
      have hcont : Continuous (fun t => etaCoord P₀ t) := by unfold etaCoord; fun_prop
      exact (hcont.continuousAt.eventually (Iio_mem_nhds hη_lt_2Kf)).mono fun t ht =>
        (isKappa2_kappa2Cutoff (Kf * Real.log P₀)).2.2.1 (innerC0 + P₀ * (t - 1))
          (by unfold etaCoord at ht; linarith only [ht])
    have hz1_ev : z1 =ᶠ[𝓝 x] sumU :=
      (hκ1_ev.and hκ2_ev).mono fun t ⟨h1, h2⟩ => by rw [hz1_eq t, h1, h2, one_mul, one_mul]
    have hz2_ev : z2 =ᶠ[𝓝 x] sumV :=
      hκ1_ev.mono fun t h1 => by rw [hz2_eq t, h1, one_mul]
    rw [hz2_ev.self_of_nhds, hz1_ev.deriv_eq, hz2_ev.deriv_eq]
    have h3Np : 1 ≤ 3 * (1 + Np_a) ^ 3 := by
      have h1' : 1 ≤ (1 + Np_a) ^ 3 := one_le_pow₀ (by linarith only [hNp_pos])
      linarith only [h1']
    rcases le_total x (cutPoint (-Kbig) P₀) with hle | hge
    · have h1 := hFr1_cold x ⟨hx.1, hle⟩
      have h2 := hFr2_cold x ⟨hx.1, hle⟩
      have h3 := hFa_cold x ⟨hx.1, hle⟩
      have h4_amp : |v3 x| ≤ (Namp_a / P₀) * (1 + d0 x) ∧
          gwNu a₀ ν x * |deriv u3 x| ≤ 3 * (1 + Np_a) ^ 3 * (Namp_a / P₀) * μ₀ * P₀ ∧
          gw a₀ x * |deriv v3 x| ≤ 3 * (1 + Np_a) ^ 3 * (Namp_a / P₀) := by
        rcases le_total x (cutPoint (-CbigK) P₀) with ha | hb
        · have hA := hAmp_cold x ⟨hx.1, ha⟩
          exact ⟨hA.1,
            hA.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (div_nonneg hNamp_nn hP₀0.le) h3Np) hμ₀0.le) hP₀0.le),
            hA.2.2.trans (le_mul_of_one_le_left (div_nonneg hNamp_nn hP₀0.le) h3Np)⟩
        · have hstrip_a : |etaCoord P₀ x| ≤ CbigK * Real.log P₀ := by
            refine abs_le.mpr ⟨?_, ?_⟩
            · have h1' := etaCoord_mono hP₀0.le hb
              rwa [etaCoord_cutPoint hP₀0, neg_mul] at h1'
            · have h1' := etaCoord_mono hP₀0.le hx.2
              rw [etaCoord_cutPoint hP₀0, neg_mul] at h1'
              have h2' : 0 ≤ CbigK * Real.log P₀ := mul_nonneg hCbigK_nn hlogP₀_pos.le
              have h3' : 0 ≤ K * Real.log P₀ := mul_nonneg hCK_pos.le hlogP₀_pos.le
              linarith only [h1', h2', h3']
          have hA := hAmp_strip x hx.1 hstrip_a
          have hv_le : |v3 x| ≤ Namp_a / P₀ :=
            le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_trans (le_add_of_nonneg_right (by positivity)) hA)
          have hu'_le : |deriv u3 x| ≤ Namp_a := by
            have h1' : P₀⁻¹ * |deriv u3 x| ≤ Namp_a / P₀ := by
              have ha1 : 0 ≤ |u3 x| + |v3 x| := by positivity
              have ha2 : 0 ≤ P₀⁻¹ * |deriv v3 x| := by positivity
              linarith only [hA, ha1, ha2]
            have h2' := mul_le_mul_of_nonneg_left h1' hP₀0.le
            rw [← mul_assoc, mul_inv_cancel₀ hP₀0.ne', one_mul, mul_div_cancel₀ _ hP₀0.ne'] at h2'; exact h2'
          have hv'_le : |deriv v3 x| ≤ Namp_a := by
            have h1' : P₀⁻¹ * |deriv v3 x| ≤ Namp_a / P₀ := by
              have ha1 : 0 ≤ |u3 x| + |v3 x| := by positivity
              have ha2 : 0 ≤ P₀⁻¹ * |deriv u3 x| := by positivity
              linarith only [hA, ha1, ha2]
            have h2' := mul_le_mul_of_nonneg_left h1' hP₀0.le
            rw [← mul_assoc, mul_inv_cancel₀ hP₀0.ne', one_mul, mul_div_cancel₀ _ hP₀0.ne'] at h2'; exact h2'
          have hgw_nu := hgwNu_edge x hb
          have hgw_x := hgw_edge x hb
          have hNp_le3 : 3 * Np_a ≤ 3 * (1 + Np_a) ^ 3 := by
            have h1' : Np_a ≤ (1 + Np_a) ^ 3 :=
              (by linarith only : Np_a ≤ 1 + Np_a).trans (le_self_pow₀ (by linarith only [hNp_pos]) (by norm_num))
            linarith only [h1']
          refine ⟨hv_le.trans (le_mul_of_one_le_right (div_nonneg hNamp_nn hP₀0.le) (by linarith only [hd0_nn x hx.1])),
            (mul_le_mul hgw_nu hu'_le (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp [hP₀0.ne'])),
            (mul_le_mul hgw_x hv'_le (abs_nonneg _) (by positivity)).trans (by
              have h1' : 3 * Np_a / P₀ * Namp_a = 3 * Np_a * (Namp_a / P₀) := by ring
              rw [h1']; exact mul_le_mul_of_nonneg_right hNp_le3 (div_nonneg hNamp_nn hP₀0.le))⟩
      have htriV : |sumV x| ≤ |α0| * |v0 x| + |α1| * |v1 x| + |α2| * |v2 x| + |α3| * |v3 x| := by
        rw [hsumV_eq x]; exact abs_sum4_le _ _ _ _ _ _ _ _
      have htriU' : |deriv sumU x| ≤ |α0| * |deriv u0 x| + |α1| * |deriv u1 x| + |α2| * |deriv u2 x| + |α3| * |deriv u3 x| := by
        rw [hderiv_sumU x]; exact abs_sum4_le _ _ _ _ _ _ _ _
      have htriV' : |deriv sumV x| ≤ |α0| * |deriv v0 x| + |α1| * |deriv v1 x| + |α2| * |deriv v2 x| + |α3| * |deriv v3 x| := by
        rw [hderiv_sumV x]; exact abs_sum4_le _ _ _ _ _ _ _ _
      have hd1 : 1 ≤ 1 + d0 x := by linarith only [hd0_nn x hx.1]
      have hV_bd : |sumV x| ≤ S0_sum * (1 + d0 x) := by
        have m0 := mul_le_mul_of_nonneg_left (h1.1.trans (mul_le_mul_of_nonneg_right hsc0 (by linarith only [hd1]))) (abs_nonneg α0)
        have m1 := mul_le_mul_of_nonneg_left (h2.1.trans (mul_le_mul_of_nonneg_right hsc1 (by linarith only [hd1]))) (abs_nonneg α1)
        have m2 := mul_le_mul_of_nonneg_left ((h3.1.trans (le_mul_of_one_le_right (mul_nonneg hNfa_nn hP₀0.le) hd1)).trans
          (mul_le_mul_of_nonneg_right hsc2 (by linarith only [hd1]))) (abs_nonneg α2)
        have m3 := mul_le_mul_of_nonneg_left (h4_amp.1.trans (mul_le_mul_of_nonneg_right hsc3 (by linarith only [hd1]))) (abs_nonneg α3)
        exact htriV.trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans (le_of_eq (by rw [hS0_eq]; ring)))
      have hU'_bd : gwNu a₀ ν x * |deriv sumU x| ≤ 3 * (1 + Np_a) ^ 3 * S0_sum * μ₀ * P₀ := by
        have hmul := mul_le_mul_of_nonneg_left htriU' (gwNu_pos a₀ ν x).le
        have h1' : gwNu a₀ ν x * |deriv u0 x| ≤ 3 * (1 + Np_a) ^ 3 * cs0 * μ₀ * P₀ :=
          (h1.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc0 hμ₀0.le) hP₀0.le)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hcs0_nn h3Np) hμ₀0.le) hP₀0.le)
        have h2' : gwNu a₀ ν x * |deriv u1 x| ≤ 3 * (1 + Np_a) ^ 3 * cs1 * μ₀ * P₀ :=
          (h2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc1 hμ₀0.le) hP₀0.le)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hcs1_nn h3Np) hμ₀0.le) hP₀0.le)
        have h3' : gwNu a₀ ν x * |deriv u2 x| ≤ 3 * (1 + Np_a) ^ 3 * cs2 * μ₀ * P₀ :=
          (h3.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc2 hμ₀0.le) hP₀0.le)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hcs2_nn h3Np) hμ₀0.le) hP₀0.le)
        have h4' : gwNu a₀ ν x * |deriv u3 x| ≤ 3 * (1 + Np_a) ^ 3 * cs3 * μ₀ * P₀ :=
          h4_amp.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsc3 (by positivity)) hμ₀0.le) hP₀0.le)
        have m0 := mul_le_mul_of_nonneg_left h1' (abs_nonneg α0)
        have m1 := mul_le_mul_of_nonneg_left h2' (abs_nonneg α1)
        have m2 := mul_le_mul_of_nonneg_left h3' (abs_nonneg α2)
        have m3 := mul_le_mul_of_nonneg_left h4' (abs_nonneg α3)
        have hdist : gwNu a₀ ν x * (|α0| * |deriv u0 x| + |α1| * |deriv u1 x| + |α2| * |deriv u2 x| + |α3| * |deriv u3 x|) =
            |α0| * (gwNu a₀ ν x * |deriv u0 x|) + |α1| * (gwNu a₀ ν x * |deriv u1 x|) +
            |α2| * (gwNu a₀ ν x * |deriv u2 x|) + |α3| * (gwNu a₀ ν x * |deriv u3 x|) := by ring
        rw [hdist] at hmul
        exact hmul.trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans (le_of_eq (by rw [hS0_eq]; ring)))
      have hV'_bd : gw a₀ x * |deriv sumV x| ≤ 3 * (1 + Np_a) ^ 3 * S0_sum := by
        have hmul := mul_le_mul_of_nonneg_left htriV' (gw_pos a₀ x).le
        have h1' := h1.2.2.trans (hsc0.trans (le_mul_of_one_le_left hcs0_nn h3Np))
        have h2' := h2.2.2.trans (hsc1.trans (le_mul_of_one_le_left hcs1_nn h3Np))
        have h3' := h3.2.2.trans (hsc2.trans (le_mul_of_one_le_left hcs2_nn h3Np))
        have h4' := h4_amp.2.2.trans (mul_le_mul_of_nonneg_left hsc3 (by positivity))
        have m0 := mul_le_mul_of_nonneg_left h1' (abs_nonneg α0)
        have m1 := mul_le_mul_of_nonneg_left h2' (abs_nonneg α1)
        have m2 := mul_le_mul_of_nonneg_left h3' (abs_nonneg α2)
        have m3 := mul_le_mul_of_nonneg_left h4' (abs_nonneg α3)
        have hdist : gw a₀ x * (|α0| * |deriv v0 x| + |α1| * |deriv v1 x| + |α2| * |deriv v2 x| + |α3| * |deriv v3 x|) =
            |α0| * (gw a₀ x * |deriv v0 x|) + |α1| * (gw a₀ x * |deriv v1 x|) +
            |α2| * (gw a₀ x * |deriv v2 x|) + |α3| * (gw a₀ x * |deriv v3 x|) := by ring
        rw [hdist] at hmul
        exact hmul.trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans (le_of_eq (by rw [hS0_eq]; ring)))
      exact ⟨hV_bd, hU'_bd, hV'_bd⟩
    · have hη_big : |etaCoord P₀ x| ≤ Kbig * Real.log P₀ := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · have h1' := etaCoord_mono hP₀0.le hge
          rwa [etaCoord_cutPoint hP₀0, neg_mul] at h1'
        · have h1' := etaCoord_mono hP₀0.le hx.2
          rw [etaCoord_cutPoint hP₀0, neg_mul] at h1'
          have h2' : 0 ≤ Kbig * Real.log P₀ := mul_nonneg hKbig_pos.le hlogP₀_pos.le
          have h3' : 0 ≤ K * Real.log P₀ := mul_nonneg hCK_pos.le hlogP₀_pos.le
          linarith only [h1', h2', h3']
      have hst := hSum_strip x hx.1 hη_big
      have hv_le : |sumV x| ≤ S0_sum :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_trans (le_add_of_nonneg_right (by positivity)) hst)
      have hu'_le : |deriv sumU x| ≤ P₀ * S0_sum := by
        have h1' : P₀⁻¹ * |deriv sumU x| ≤ S0_sum := by
          have ha1 : 0 ≤ |sumU x| + |sumV x| := by positivity
          have ha2 : 0 ≤ P₀⁻¹ * |deriv sumV x| := by positivity
          linarith only [hst, ha1, ha2]
        have h2' := mul_le_mul_of_nonneg_left h1' hP₀0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hP₀0.ne', one_mul] at h2'
      have hv'_le : |deriv sumV x| ≤ P₀ * S0_sum := by
        have h1' : P₀⁻¹ * |deriv sumV x| ≤ S0_sum := by
          have ha1 : 0 ≤ |sumU x| + |sumV x| := by positivity
          have ha2 : 0 ≤ P₀⁻¹ * |deriv sumU x| := by positivity
          linarith only [hst, ha1, ha2]
        have h2' := mul_le_mul_of_nonneg_left h1' hP₀0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hP₀0.ne', one_mul] at h2'
      have hgw_nu := hgwNu_edge x (hxc_Cbig_le_xcbig.trans hge)
      have hgw_x := hgw_edge x (hxc_Cbig_le_xcbig.trans hge)
      have hNp_le3 : 3 * Np_a ≤ 3 * (1 + Np_a) ^ 3 := by
        have h1' : Np_a ≤ (1 + Np_a) ^ 3 :=
          (by linarith only : Np_a ≤ 1 + Np_a).trans (le_self_pow₀ (by linarith only [hNp_pos]) (by norm_num))
        linarith only [h1']
      refine ⟨hv_le.trans (le_mul_of_one_le_right hS0_nn (by linarith only [hd0_nn x hx.1])),
        (mul_le_mul hgw_nu hu'_le (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring)),
        (mul_le_mul hgw_x hv'_le (abs_nonneg _) (by positivity)).trans (by
          have h1' : 3 * Np_a / P₀ * (P₀ * S0_sum) = 3 * Np_a * S0_sum := by field_simp [hP₀0.ne']
          rw [h1']; exact mul_le_mul_of_nonneg_right hNp_le3 hS0_nn)⟩
  refine ⟨hCold_S0, fun x hx => ?_⟩
  have hC := hCold_S0 x hx
  refine ⟨hC.1.trans (by
      rw [hEps_eq]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hS0_nn hNm_ge1) (by linarith only [hd0_nn x hx.1])),
    hC.2.1.trans (by
      rw [show epsStar * μ₀ * P₀ * Δ₀ = (epsStar * Δ₀) * μ₀ * P₀ by ring, hEps_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNm_np3 hS0_nn) hμ₀0.le) hP₀0.le),
    hC.2.2.trans (by
      rw [hEps_eq]; exact mul_le_mul_of_nonneg_right hNm_np3 hS0_nn)⟩

lemma adm_strip_part
    {Xc K Kf Kbig P₀ Δ₀ Cst Nm_a Nout_a S0_sum epsStar : ℝ}
    {z1 z2 sumU sumV : ℝ → ℝ}
    (hP₀0 : 0 < P₀) (hP₀1 : 1 < P₀) (hCst_pos : 0 < Cst) (hK_le_Kbig : K ≤ Kbig)
    (hS0_nn : 0 ≤ S0_sum) (hEps_nn : 0 ≤ epsStar) (hΔ₀_pos : 0 < Δ₀)
    (hNm_ge1 : 1 ≤ Nm_a) (hNm_cst3 : 3 * (3 * Cst + 2) ≤ Nm_a) (hNout_ge1 : 1 ≤ Nout_a)
    (hEps_eq : epsStar * Δ₀ = Nm_a * S0_sum)
    (hz1_fn : z1 = (kappa1Cutoff Xc * fun t => kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (t - 1))) * sumU)
    (hz2_fn : z2 = kappa1Cutoff Xc * sumV)
    (hdiff_κ1 : Differentiable ℝ (kappa1Cutoff Xc))
    (hdiff_κ2η : Differentiable ℝ (fun t => kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (t - 1))))
    (hdiff_sumU : Differentiable ℝ sumU) (hdiff_sumV : Differentiable ℝ sumV)
    (hκ1'_bd : ∀ x, |deriv (kappa1Cutoff Xc) x| ≤ Cst)
    (hκ2'_bd : ∀ x, |deriv (fun t => kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (t - 1))) x| ≤ Cst * P₀)
    (hSum_strip : ∀ x ≥ 0, |etaCoord P₀ x| ≤ Kbig * Real.log P₀ →
      |sumU x| + |sumV x| + P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) ≤ S0_sum) :
    (∀ x ≥ 0, |etaCoord P₀ x| ≤ K * Real.log P₀ →
      |z1 x| + |z2 x| ≤ S0_sum ∧
      |deriv z1 x| + |deriv z2 x| ≤ (3 * Cst + 2) * P₀ * S0_sum) ∧
    (∀ x ≥ 0, |etaCoord P₀ x| ≤ K * Real.log P₀ →
      |z1 x| + |z2 x| ≤ epsStar * Δ₀ ∧
      |deriv z1 x| + |deriv z2 x| ≤ Nout_a * epsStar * P₀ * Δ₀) := by
  have hStrip_S0 : ∀ x ≥ 0, |etaCoord P₀ x| ≤ K * Real.log P₀ →
      |z1 x| + |z2 x| ≤ S0_sum ∧
      |deriv z1 x| + |deriv z2 x| ≤ (3 * Cst + 2) * P₀ * S0_sum := by
    intro x hx hη
    have hη_big : |etaCoord P₀ x| ≤ Kbig * Real.log P₀ :=
      hη.trans (mul_le_mul_of_nonneg_right hK_le_Kbig (Real.log_nonneg hP₀1.le))
    have hst := hSum_strip x hx hη_big
    have hκ1_bd : |kappa1Cutoff Xc x| ≤ 1 := abs_le_one_of_Icc ((isKappa1_kappa1Cutoff Xc).2.1 x)
    have hκ2_bd : |kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))| ≤ 1 :=
      abs_le_one_of_Icc ((isKappa2_kappa2Cutoff (Kf * Real.log P₀)).2.1 _)
    have hz1_le : |z1 x| ≤ |sumU x| := by
      rw [hz1_fn]; simp only [Pi.mul_apply, abs_mul]
      calc |kappa1Cutoff Xc x| * |kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))| * |sumU x|
          ≤ 1 * 1 * |sumU x| := mul_le_mul_of_nonneg_right
            (mul_le_mul hκ1_bd hκ2_bd (abs_nonneg _) zero_le_one) (abs_nonneg _)
        _ = |sumU x| := by ring
    have hz2_le : |z2 x| ≤ |sumV x| := by
      rw [hz2_fn]; simp only [Pi.mul_apply, abs_mul]
      exact (mul_le_mul_of_nonneg_right hκ1_bd (abs_nonneg _)).trans (by rw [one_mul])
    have hsum_val : |sumU x| + |sumV x| ≤ S0_sum :=
      le_trans (le_add_of_nonneg_right (by positivity)) hst
    have hsum_der : |deriv sumU x| + |deriv sumV x| ≤ P₀ * S0_sum := by
      have h1' : P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) ≤ S0_sum := by
        have ha1 : 0 ≤ |sumU x| + |sumV x| := by positivity
        linarith only [hst, ha1]
      have h2' := mul_le_mul_of_nonneg_left h1' hP₀0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hP₀0.ne', one_mul] at h2'
    have hdz1 : |deriv z1 x| ≤ (Cst + Cst * P₀) * |sumU x| + |deriv sumU x| := by
      have hdz := (((hdiff_κ1 x).hasDerivAt.mul (hdiff_κ2η x).hasDerivAt).mul (hdiff_sumU x).hasDerivAt).deriv
      rw [hz1_fn, hdz]
      let k1 := kappa1Cutoff Xc x
      let k1' := deriv (kappa1Cutoff Xc) x
      let k2 := kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))
      let k2' := deriv (fun t => kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (t - 1))) x
      have ht1 : |(k1' * k2 + k1 * k2') * sumU x + k1 * k2 * deriv sumU x| ≤
          (|k1'| * |k2| + |k1| * |k2'|) * |sumU x| + |k1| * |k2| * |deriv sumU x| := by
        calc _ ≤ |(k1' * k2 + k1 * k2') * sumU x| + |k1 * k2 * deriv sumU x| := abs_add_le _ _
          _ = |k1' * k2 + k1 * k2'| * |sumU x| + |k1| * |k2| * |deriv sumU x| := by simp only [abs_mul]
          _ ≤ (|k1'| * |k2| + |k1| * |k2'|) * |sumU x| + |k1| * |k2| * |deriv sumU x| := by
              refine add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) le_rfl
              calc |k1' * k2 + k1 * k2'| ≤ |k1' * k2| + |k1 * k2'| := abs_add_le _ _
                _ = |k1'| * |k2| + |k1| * |k2'| := by simp only [abs_mul]
      have hk12 : |k1| * |k2| ≤ 1 := (mul_le_mul hκ1_bd hκ2_bd (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hka : |k1'| * |k2| ≤ Cst := (mul_le_mul (hκ1'_bd x) hκ2_bd (abs_nonneg _) hCst_pos.le).trans (by ring_nf; rfl)
      have hkb : |k1| * |k2'| ≤ Cst * P₀ := (mul_le_mul hκ1_bd (hκ2'_bd x) (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
      exact ht1.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add hka hkb) (abs_nonneg _))
        ((mul_le_mul_of_nonneg_right hk12 (abs_nonneg _)).trans (by rw [one_mul])))
    have hdz2 : |deriv z2 x| ≤ Cst * |sumV x| + |deriv sumV x| := by
      have hdz := ((hdiff_κ1 x).hasDerivAt.mul (hdiff_sumV x).hasDerivAt).deriv
      rw [hz2_fn, hdz]
      calc |deriv (kappa1Cutoff Xc) x * sumV x + kappa1Cutoff Xc x * deriv sumV x|
          ≤ |deriv (kappa1Cutoff Xc) x * sumV x| + |kappa1Cutoff Xc x * deriv sumV x| := abs_add_le _ _
        _ = |deriv (kappa1Cutoff Xc) x| * |sumV x| + |kappa1Cutoff Xc x| * |deriv sumV x| := by simp only [abs_mul]
        _ ≤ Cst * |sumV x| + 1 * |deriv sumV x| :=
            add_le_add (mul_le_mul_of_nonneg_right (hκ1'_bd x) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hκ1_bd (abs_nonneg _))
        _ = Cst * |sumV x| + |deriv sumV x| := by ring
    refine ⟨by linarith only [hz1_le, hz2_le, hsum_val], ?_⟩
    have hCst_P : Cst * |sumU x| ≤ Cst * P₀ * |sumU x| :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCst_pos.le hP₀1.le) (abs_nonneg _)
    have hCst_V : Cst * |sumV x| ≤ Cst * P₀ * |sumV x| :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCst_pos.le hP₀1.le) (abs_nonneg _)
    have htot : (2 * Cst * P₀) * |sumU x| + (Cst * P₀) * |sumV x| ≤ 3 * Cst * P₀ * (|sumU x| + |sumV x|) := by
      have hcP : 0 ≤ Cst * P₀ := mul_nonneg hCst_pos.le hP₀0.le
      nlinarith only [abs_nonneg (sumU x), abs_nonneg (sumV x), hcP]
    have htot2 : 3 * Cst * P₀ * (|sumU x| + |sumV x|) ≤ 3 * Cst * P₀ * S0_sum :=
      mul_le_mul_of_nonneg_left hsum_val (by positivity)
    have h2p : P₀ * S0_sum ≤ 2 * P₀ * S0_sum := by
      have : 0 ≤ P₀ * S0_sum := mul_nonneg hP₀0.le hS0_nn; linarith only [this]
    have h12 : (Cst + Cst * P₀) * |sumU x| + Cst * |sumV x| ≤ 3 * Cst * P₀ * S0_sum := by
      linarith only [hCst_P, hCst_V, htot, htot2]
    linarith only [hdz1, hdz2, h12, hsum_der, h2p]
  refine ⟨hStrip_S0, fun x hx hη => ?_⟩
  have hs := hStrip_S0 x hx hη
  have h3Cst_le : 3 * Cst + 2 ≤ Nm_a := by linarith only [hNm_cst3, hCst_pos]
  refine ⟨hs.1.trans (by rw [hEps_eq]; exact le_mul_of_one_le_left hS0_nn hNm_ge1), ?_⟩
  have h1' : (3 * Cst + 2) * P₀ * S0_sum ≤ epsStar * P₀ * Δ₀ := by
    rw [show epsStar * P₀ * Δ₀ = (epsStar * Δ₀) * P₀ by ring, hEps_eq]
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3Cst_le hS0_nn) hP₀0.le)
  exact hs.2.trans (h1'.trans ((le_mul_of_one_le_left (by positivity) hNout_ge1).trans (le_of_eq (by ring))))

lemma adm_hot_part
    {Xc K Kbig CbigK CX a₀ P₀ Δ₀ Cst c₂ Nfa_a Namp_a Nm_a Nout_a S0_sum epsStar
      α0 α1 α2 α3 θ0 θ1 cs0 cs1 cs2 cs3 : ℝ}
    {z2 sumU sumV u3 v0 v1 v2 v3 : ℝ → ℝ}
    (ha₀0 : 0 < a₀) (hP₀0 : 0 < P₀) (hP₀1 : 1 < P₀) (hCst_pos : 0 < Cst) (hc₂_pos : 0 < c₂)
    (hCX_eq : CX = Xc + 2) (hCX_ge7 : 7 ≤ CX)
    (hNfa_nn : 0 ≤ Nfa_a) (hNamp_nn : 0 ≤ Namp_a)
    (hlogP₀_pos : 0 < Real.log P₀) (hKbig_pos : 0 < Kbig) (hCK_pos : 0 < K) (hCbigK_nn : 0 ≤ CbigK)
    (hxZ_nn : 0 ≤ cutPoint K P₀) (hxZbig_le_xZCbig : cutPoint Kbig P₀ ≤ cutPoint CbigK P₀)
    (hgap_le : cutPoint Kbig P₀ - cutPoint K P₀ ≤ (4 * a₀)⁻¹)
    (hgap_Cbig_le : cutPoint CbigK P₀ - cutPoint K P₀ ≤ (4 * a₀)⁻¹)
    (hc2_decay : Real.log P₀ ≤ c₂ * P₀ * (4 * a₀)⁻¹)
    (hS0_eq : S0_sum = |α0| * cs0 + |α1| * cs1 + |α2| * cs2 + |α3| * cs3)
    (hS0_nn : 0 ≤ S0_sum) (hEps_nn : 0 ≤ epsStar) (hΔ₀_pos : 0 < Δ₀)
    (hEps_eq : epsStar * Δ₀ = Nm_a * S0_sum)
    (hNm_cx3 : 3 * (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) ≤ Nm_a) (hNm_cx3_pure : CX ^ 3 ≤ Nm_a)
    (hNout_ge1 : 1 ≤ Nout_a)
    (hsc0 : θ0 ≤ cs0) (hsc1 : θ1 ≤ cs1) (hsc2 : Nfa_a * P₀ ≤ cs2) (hsc3 : Namp_a / P₀ ≤ cs3)
    (hθ0_nn : 0 ≤ θ0) (hθ1_nn : 0 ≤ θ1)
    (hz2_fn : z2 = kappa1Cutoff Xc * sumV)
    (hfar : ∀ x ≥ Xc + 1, z2 x = 0) (hfar' : ∀ x ≥ Xc + 1, deriv z2 x = 0)
    (hdiff_κ1 : Differentiable ℝ (kappa1Cutoff Xc)) (hdiff_sumV : Differentiable ℝ sumV)
    (hκ1'_bd : ∀ x, |deriv (kappa1Cutoff Xc) x| ≤ Cst)
    (hsumV_eq : ∀ x, sumV x = α0 * v0 x + α1 * v1 x + α2 * v2 x + α3 * v3 x)
    (hderiv_sumV : ∀ x, deriv sumV x = α0 * deriv v0 x + α1 * deriv v1 x + α2 * deriv v2 x + α3 * deriv v3 x)
    (hSum_strip : ∀ x ≥ 0, |etaCoord P₀ x| ≤ Kbig * Real.log P₀ →
      |sumU x| + |sumV x| + P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) ≤ S0_sum)
    (hAmp_strip : ∀ x ≥ 0, |etaCoord P₀ x| ≤ CbigK * Real.log P₀ →
      |u3 x| + |v3 x| + P₀⁻¹ * (|deriv u3 x| + |deriv v3 x|) ≤ Namp_a / P₀)
    (hFr1_hot : ∀ x ≥ cutPoint Kbig P₀, |v0 x| + |deriv v0 x| ≤ θ0 * (1 + x))
    (hFr2_hot : ∀ x ≥ cutPoint Kbig P₀, |v1 x| + |deriv v1 x| ≤ θ1 * (1 + x))
    (hFa_hot : ∀ x ≥ cutPoint Kbig P₀,
      |v2 x| ≤ Nfa_a * P₀ * (1 + x) ∧
      |deriv v2 x| ≤ Nfa_a * P₀ * P₀ * Real.exp (-(c₂ * P₀ * (x - cutPoint Kbig P₀))) + Nfa_a * (1 + x))
    (hAmp_hot : ∀ x ≥ cutPoint CbigK P₀,
      |v3 x| ≤ (Namp_a / P₀) * (1 + x) ^ 3 ∧ |deriv v3 x| ≤ (Namp_a / P₀) * (1 + x) ^ 2) :
    ((∀ x ≥ cutPoint K P₀,
        |z2 x| ≤ CX ^ 3 * S0_sum ∧
        |deriv z2 x| ≤ (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) * P₀ * S0_sum) ∧
      (∀ x ≥ cutPoint K P₀ + (2 * a₀)⁻¹,
        |deriv z2 x| ≤ (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) * S0_sum) ∧
      (∀ x ≥ Xc + 1, z2 x = 0)) ∧
    (∀ x ≥ cutPoint K P₀,
      |z2 x| ≤ Nout_a * epsStar * Δ₀ ∧ |deriv z2 x| ≤ Nout_a * epsStar * P₀ * Δ₀) ∧
    (∀ x ≥ cutPoint K P₀ + (2 * a₀)⁻¹, |deriv z2 x| ≤ Nout_a * epsStar * Δ₀) := by
  have h1_le_CX3 : 1 ≤ CX ^ 3 := one_le_pow₀ (by linarith only [hCX_ge7])
  have h1_le_CX2 : 1 ≤ CX ^ 2 := one_le_pow₀ (by linarith only [hCX_ge7])
  have hdz2_of : ∀ x, |deriv z2 x| ≤ Cst * |sumV x| + |deriv sumV x| := by
    intro x
    have hκ1_bd : |kappa1Cutoff Xc x| ≤ 1 := abs_le_one_of_Icc ((isKappa1_kappa1Cutoff Xc).2.1 x)
    have hdz := ((hdiff_κ1 x).hasDerivAt.mul (hdiff_sumV x).hasDerivAt).deriv
    rw [hz2_fn, hdz]
    calc _ ≤ |deriv (kappa1Cutoff Xc) x * sumV x| + |kappa1Cutoff Xc x * deriv sumV x| := abs_add_le _ _
      _ = |deriv (kappa1Cutoff Xc) x| * |sumV x| + |kappa1Cutoff Xc x| * |deriv sumV x| := by simp only [abs_mul]
      _ ≤ Cst * |sumV x| + 1 * |deriv sumV x| :=
          add_le_add (mul_le_mul_of_nonneg_right (hκ1'_bd x) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hκ1_bd (abs_nonneg _))
      _ = Cst * |sumV x| + |deriv sumV x| := by ring
  have hz2_le_sumV : ∀ x, |z2 x| ≤ |sumV x| := by
    intro x
    have hκ1_bd : |kappa1Cutoff Xc x| ≤ 1 := abs_le_one_of_Icc ((isKappa1_kappa1Cutoff Xc).2.1 x)
    rw [hz2_fn]; simp only [Pi.mul_apply, abs_mul]
    exact (mul_le_mul_of_nonneg_right hκ1_bd (abs_nonneg _)).trans (by rw [one_mul])
  have htriV : ∀ x, |sumV x| ≤ |α0| * |v0 x| + |α1| * |v1 x| + |α2| * |v2 x| + |α3| * |v3 x| := fun x => by
    rw [hsumV_eq x]; exact abs_sum4_le _ _ _ _ _ _ _ _
  have htriV' : ∀ x, |deriv sumV x| ≤ |α0| * |deriv v0 x| + |α1| * |deriv v1 x| + |α2| * |deriv v2 x| + |α3| * |deriv v3 x| := fun x => by
    rw [hderiv_sumV x]; exact abs_sum4_le _ _ _ _ _ _ _ _
  have hHotV_S0 :
      (∀ x ≥ cutPoint K P₀,
        |z2 x| ≤ CX ^ 3 * S0_sum ∧
        |deriv z2 x| ≤ (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) * P₀ * S0_sum) ∧
      (∀ x ≥ cutPoint K P₀ + (2 * a₀)⁻¹,
        |deriv z2 x| ≤ (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) * S0_sum) ∧
      (∀ x ≥ Xc + 1, z2 x = 0) := by
    refine ⟨?_, ?_, hfar⟩
    · intro x hx
      by_cases hfar_x : Xc + 1 ≤ x
      · rw [hfar x hfar_x, hfar' x hfar_x, abs_zero]
        exact ⟨by positivity, by positivity⟩
      · push Not at hfar_x
        have hx0 : 0 ≤ x := by linarith only [hx, hxZ_nn]
        have hx1_CX : 1 + x ≤ CX := by linarith only [hCX_eq, hfar_x]
        have hx1_pos : 0 ≤ 1 + x := by linarith only [hx0]
        have hx1_2 : (1 + x) ^ 2 ≤ CX ^ 2 := pow_le_pow_left₀ hx1_pos hx1_CX 2
        have hx1_3 : (1 + x) ^ 3 ≤ CX ^ 3 := pow_le_pow_left₀ hx1_pos hx1_CX 3
        have hx1_le3 : 1 + x ≤ CX ^ 3 := hx1_CX.trans (le_self_pow₀ (by linarith only [hCX_ge7]) (by norm_num))
        rcases le_total x (cutPoint Kbig P₀) with hle | hge
        · have hη_big : |etaCoord P₀ x| ≤ Kbig * Real.log P₀ := by
            refine abs_le.mpr ⟨?_, ?_⟩
            · have h1' := etaCoord_mono hP₀0.le hx
              rw [etaCoord_cutPoint hP₀0] at h1'
              have h2' : 0 ≤ Kbig * Real.log P₀ := mul_nonneg hKbig_pos.le hlogP₀_pos.le
              have h3' : 0 ≤ K * Real.log P₀ := mul_nonneg hCK_pos.le hlogP₀_pos.le
              linarith only [h1', h2', h3']
            · have h1' := etaCoord_mono hP₀0.le hle
              rwa [etaCoord_cutPoint hP₀0] at h1'
          have hst := hSum_strip x hx0 hη_big
          have hv_le : |sumV x| ≤ S0_sum :=
            le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_trans (le_add_of_nonneg_right (by positivity)) hst)
          have hv'_le : |deriv sumV x| ≤ P₀ * S0_sum := by
            have h1' : P₀⁻¹ * |deriv sumV x| ≤ S0_sum := by
              have ha1 : 0 ≤ |sumU x| + |sumV x| := by positivity
              have ha2 : 0 ≤ P₀⁻¹ * |deriv sumU x| := by positivity
              linarith only [hst, ha1, ha2]
            have h2' := mul_le_mul_of_nonneg_left h1' hP₀0.le
            rwa [← mul_assoc, mul_inv_cancel₀ hP₀0.ne', one_mul] at h2'
          refine ⟨(hz2_le_sumV x).trans (hv_le.trans (le_mul_of_one_le_left hS0_nn h1_le_CX3)), ?_⟩
          have h1' := hdz2_of x
          have h2' : Cst * S0_sum ≤ Cst * CX ^ 3 * P₀ * S0_sum := by
            have h1p : 1 ≤ CX ^ 3 * P₀ := one_le_mul_of_one_le_of_one_le h1_le_CX3 hP₀1.le
            exact (le_mul_of_one_le_left (mul_nonneg hCst_pos.le hS0_nn) h1p).trans (le_of_eq (by ring))
          have h3' : P₀ * S0_sum ≤ (2 * CX ^ 2 + 1) * P₀ * S0_sum := by
            have h1c : (1 : ℝ) ≤ 2 * CX ^ 2 + 1 := by have : 0 ≤ CX ^ 2 := sq_nonneg CX; linarith only [this]
            exact (le_mul_of_one_le_left (mul_nonneg hP₀0.le hS0_nn) h1c).trans (le_of_eq (by ring))
          exact h1'.trans ((add_le_add ((mul_le_mul_of_nonneg_left hv_le hCst_pos.le).trans h2') (hv'_le.trans h3')).trans
            (le_of_eq (by ring)))
        · have h1 := hFr1_hot x hge
          have h2 := hFr2_hot x hge
          have h3 := hFa_hot x hge
          have h4_amp : |v3 x| ≤ (Namp_a / P₀) * CX ^ 3 ∧ |deriv v3 x| ≤ (Namp_a / P₀) * (CX ^ 2 * P₀) := by
            rcases le_total x (cutPoint CbigK P₀) with ha | hb
            · have hη_amp : |etaCoord P₀ x| ≤ CbigK * Real.log P₀ := by
                refine abs_le.mpr ⟨?_, ?_⟩
                · have h1' := etaCoord_mono hP₀0.le hx
                  rw [etaCoord_cutPoint hP₀0] at h1'
                  have h2' : 0 ≤ CbigK * Real.log P₀ := mul_nonneg hCbigK_nn hlogP₀_pos.le
                  have h3' : 0 ≤ K * Real.log P₀ := mul_nonneg hCK_pos.le hlogP₀_pos.le
                  linarith only [h1', h2', h3']
                · have h1' := etaCoord_mono hP₀0.le ha
                  rwa [etaCoord_cutPoint hP₀0] at h1'
              have hA := hAmp_strip x hx0 hη_amp
              have hv_le : |v3 x| ≤ Namp_a / P₀ :=
                le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_trans (le_add_of_nonneg_right (by positivity)) hA)
              have hv'_le : |deriv v3 x| ≤ Namp_a := by
                have h1' : P₀⁻¹ * |deriv v3 x| ≤ Namp_a / P₀ := by
                  have ha1 : 0 ≤ |u3 x| + |v3 x| := by positivity
                  have ha2 : 0 ≤ P₀⁻¹ * |deriv u3 x| := by positivity
                  linarith only [hA, ha1, ha2]
                have h2' := mul_le_mul_of_nonneg_left h1' hP₀0.le
                rw [← mul_assoc, mul_inv_cancel₀ hP₀0.ne', one_mul, mul_div_cancel₀ _ hP₀0.ne'] at h2'; exact h2'
              exact ⟨hv_le.trans (le_mul_of_one_le_right (div_nonneg hNamp_nn hP₀0.le) h1_le_CX3),
                hv'_le.trans (by
                  have e : Namp_a / P₀ * (CX ^ 2 * P₀) = Namp_a * CX ^ 2 := by field_simp [hP₀0.ne']
                  rw [e]; exact le_mul_of_one_le_right hNamp_nn h1_le_CX2)⟩
            · have hA := hAmp_hot x hb
              exact ⟨hA.1.trans (mul_le_mul_of_nonneg_left hx1_3 (div_nonneg hNamp_nn hP₀0.le)),
                hA.2.trans (mul_le_mul_of_nonneg_left (hx1_2.trans (le_mul_of_one_le_right (by positivity) hP₀1.le))
                  (div_nonneg hNamp_nn hP₀0.le))⟩
          have hV_bd : |sumV x| ≤ CX ^ 3 * S0_sum := by
            have h1v := (le_add_of_nonneg_right (abs_nonneg _)).trans h1
            have h2v := (le_add_of_nonneg_right (abs_nonneg _)).trans h2
            have m0 := mul_le_mul_of_nonneg_left ((h1v.trans (mul_le_mul_of_nonneg_left hx1_le3 hθ0_nn)).trans
              (mul_le_mul_of_nonneg_right hsc0 (by positivity))) (abs_nonneg α0)
            have m1 := mul_le_mul_of_nonneg_left ((h2v.trans (mul_le_mul_of_nonneg_left hx1_le3 hθ1_nn)).trans
              (mul_le_mul_of_nonneg_right hsc1 (by positivity))) (abs_nonneg α1)
            have m2 := mul_le_mul_of_nonneg_left ((h3.1.trans (mul_le_mul_of_nonneg_left hx1_le3 (by positivity))).trans
              (mul_le_mul_of_nonneg_right hsc2 (by positivity))) (abs_nonneg α2)
            have m3 := mul_le_mul_of_nonneg_left (h4_amp.1.trans
              (mul_le_mul_of_nonneg_right hsc3 (by positivity))) (abs_nonneg α3)
            exact (htriV x).trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans
              (le_of_eq (by rw [hS0_eq]; ring)))
          have hV'_bd : |deriv sumV x| ≤ (2 * CX ^ 2 + 1) * P₀ * S0_sum := by
            have hx1_le2 : 1 + x ≤ CX ^ 2 := hx1_CX.trans (le_self_pow₀ (by linarith only [hCX_ge7]) (by norm_num))
            have hf'_le : |deriv v2 x| ≤ (Nfa_a * P₀) * ((2 * CX ^ 2 + 1) * P₀) := by
              have hexp1 : Real.exp (-(c₂ * P₀ * (x - cutPoint Kbig P₀))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by have := mul_nonneg (mul_nonneg hc₂_pos.le hP₀0.le) (sub_nonneg.mpr hge); linarith only [this])
              have ht1 : Nfa_a * P₀ * P₀ * Real.exp (-(c₂ * P₀ * (x - cutPoint Kbig P₀))) ≤ Nfa_a * P₀ * P₀ := by
                have := mul_le_mul_of_nonneg_left hexp1 (by positivity : (0 : ℝ) ≤ Nfa_a * P₀ * P₀)
                linarith only [this]
              have ht2 : Nfa_a * (1 + x) ≤ Nfa_a * P₀ * (2 * CX ^ 2 * P₀) := by
                have h1' : 1 + x ≤ 2 * CX ^ 2 * P₀ ^ 2 := by
                  have hle2 : 1 ≤ 2 * P₀ ^ 2 := by nlinarith only [hP₀1]
                  exact hx1_le2.trans ((le_mul_of_one_le_right (by positivity) hle2).trans (le_of_eq (by ring)))
                exact (mul_le_mul_of_nonneg_left h1' hNfa_nn).trans (le_of_eq (by ring))
              exact h3.2.trans ((add_le_add ht1 ht2).trans (le_of_eq (by ring)))
            have hC2_le : CX ^ 2 * P₀ ≤ (2 * CX ^ 2 + 1) * P₀ :=
              mul_le_mul_of_nonneg_right (by have : 0 ≤ CX ^ 2 := sq_nonneg CX; linarith only [this]) hP₀0.le
            have h1v' := (le_add_of_nonneg_left (abs_nonneg _)).trans h1
            have h2v' := (le_add_of_nonneg_left (abs_nonneg _)).trans h2
            have m0 := mul_le_mul_of_nonneg_left ((h1v'.trans (mul_le_mul_of_nonneg_left
              (hx1_le2.trans ((le_mul_of_one_le_right (by positivity) hP₀1.le).trans hC2_le)) hθ0_nn)).trans
              (mul_le_mul_of_nonneg_right hsc0 (by positivity))) (abs_nonneg α0)
            have m1 := mul_le_mul_of_nonneg_left ((h2v'.trans (mul_le_mul_of_nonneg_left
              (hx1_le2.trans ((le_mul_of_one_le_right (by positivity) hP₀1.le).trans hC2_le)) hθ1_nn)).trans
              (mul_le_mul_of_nonneg_right hsc1 (by positivity))) (abs_nonneg α1)
            have m2 := mul_le_mul_of_nonneg_left (hf'_le.trans
              (mul_le_mul_of_nonneg_right hsc2 (by positivity))) (abs_nonneg α2)
            have m3 := mul_le_mul_of_nonneg_left ((h4_amp.2.trans (mul_le_mul_of_nonneg_left hC2_le (by positivity))).trans
              (mul_le_mul_of_nonneg_right hsc3 (by positivity))) (abs_nonneg α3)
            exact (htriV' x).trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans
              (le_of_eq (by rw [hS0_eq]; ring)))
          refine ⟨(hz2_le_sumV x).trans hV_bd, ?_⟩
          have h1' := hdz2_of x
          have h2' : Cst * (CX ^ 3 * S0_sum) ≤ Cst * CX ^ 3 * P₀ * S0_sum :=
            (le_mul_of_one_le_right (mul_nonneg hCst_pos.le (mul_nonneg (by positivity) hS0_nn)) hP₀1.le).trans
              (le_of_eq (by ring))
          have h3' := (mul_le_mul_of_nonneg_left hV_bd hCst_pos.le).trans h2'
          exact h1'.trans ((add_le_add h3' hV'_bd).trans (le_of_eq (by ring)))
    · intro x hx
      by_cases hfar_x : Xc + 1 ≤ x
      · rw [hfar' x hfar_x, abs_zero]; positivity
      · push Not at hfar_x
        have hinv_pos : 0 < (2 * a₀)⁻¹ := inv_pos.mpr (by linarith only [ha₀0])
        have hx1_CX : 1 + x ≤ CX := by linarith only [hCX_eq, hfar_x]
        have hx1_pos : 0 ≤ 1 + x := by linarith only [hx, hxZ_nn, hinv_pos]
        have hx1_2 : (1 + x) ^ 2 ≤ CX ^ 2 := pow_le_pow_left₀ hx1_pos hx1_CX 2
        have hx1_3 : (1 + x) ^ 3 ≤ CX ^ 3 := pow_le_pow_left₀ hx1_pos hx1_CX 3
        have hx1_le2 : 1 + x ≤ CX ^ 2 := hx1_CX.trans (le_self_pow₀ (by linarith only [hCX_ge7]) (by norm_num))
        have hx1_le3 : 1 + x ≤ CX ^ 3 := hx1_CX.trans (le_self_pow₀ (by linarith only [hCX_ge7]) (by norm_num))
        have hinv_half : (4 * a₀)⁻¹ + (4 * a₀)⁻¹ = (2 * a₀)⁻¹ := by field_simp [ha₀0.ne']; ring
        have h4a_nn : 0 ≤ (4 * a₀)⁻¹ := inv_nonneg.mpr (by linarith only [ha₀0])
        have hx_ge_Cbig : cutPoint CbigK P₀ ≤ x := by linarith only [hx, hgap_Cbig_le, hinv_half, h4a_nn]
        have hx_ge_big : cutPoint Kbig P₀ ≤ x := hxZbig_le_xZCbig.trans hx_ge_Cbig
        have hdiff_ge : (4 * a₀)⁻¹ ≤ x - cutPoint Kbig P₀ := by linarith only [hx, hgap_le, hinv_half]
        have hPexp_le1 : P₀ * Real.exp (-(c₂ * P₀ * (x - cutPoint Kbig P₀))) ≤ 1 := by
          have hlog_le : Real.log P₀ ≤ (c₂ * P₀) * (x - cutPoint Kbig P₀) :=
            hc2_decay.trans (mul_le_mul_of_nonneg_left hdiff_ge (by positivity))
          simpa only [mul_assoc] using layer_decay_one hP₀0 hlog_le
        have h1 := hFr1_hot x hx_ge_big
        have h2 := hFr2_hot x hx_ge_big
        have h3 := hFa_hot x hx_ge_big
        have h4 := hAmp_hot x hx_ge_Cbig
        have hV_bd : |sumV x| ≤ CX ^ 3 * S0_sum := by
          have h1v := (le_add_of_nonneg_right (abs_nonneg _)).trans h1
          have h2v := (le_add_of_nonneg_right (abs_nonneg _)).trans h2
          have m0 := mul_le_mul_of_nonneg_left ((h1v.trans (mul_le_mul_of_nonneg_left hx1_le3 hθ0_nn)).trans
            (mul_le_mul_of_nonneg_right hsc0 (by positivity))) (abs_nonneg α0)
          have m1 := mul_le_mul_of_nonneg_left ((h2v.trans (mul_le_mul_of_nonneg_left hx1_le3 hθ1_nn)).trans
            (mul_le_mul_of_nonneg_right hsc1 (by positivity))) (abs_nonneg α1)
          have m2 := mul_le_mul_of_nonneg_left ((h3.1.trans (mul_le_mul_of_nonneg_left hx1_le3 (by positivity))).trans
            (mul_le_mul_of_nonneg_right hsc2 (by positivity))) (abs_nonneg α2)
          have m3 := mul_le_mul_of_nonneg_left ((h4.1.trans (mul_le_mul_of_nonneg_left hx1_3 (by positivity))).trans
            (mul_le_mul_of_nonneg_right hsc3 (by positivity))) (abs_nonneg α3)
          exact (htriV x).trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans
            (le_of_eq (by rw [hS0_eq]; ring)))
        have hV'_bd : |deriv sumV x| ≤ (2 * CX ^ 2 + 1) * S0_sum := by
          have hf'_le : |deriv v2 x| ≤ (Nfa_a * P₀) * (2 * CX ^ 2 + 1) := by
            have ht1 : Nfa_a * P₀ * P₀ * Real.exp (-(c₂ * P₀ * (x - cutPoint Kbig P₀))) ≤ Nfa_a * P₀ := by
              have e : Nfa_a * P₀ * P₀ * Real.exp (-(c₂ * P₀ * (x - cutPoint Kbig P₀))) =
                  (Nfa_a * P₀) * (P₀ * Real.exp (-(c₂ * P₀ * (x - cutPoint Kbig P₀)))) := by ring
              rw [e]; exact mul_le_of_le_one_right (by positivity) hPexp_le1
            have ht2 : Nfa_a * (1 + x) ≤ (Nfa_a * P₀) * (2 * CX ^ 2) := by
              have h1' : Nfa_a ≤ Nfa_a * P₀ := le_mul_of_one_le_right hNfa_nn hP₀1.le
              have h2' : 1 + x ≤ 2 * CX ^ 2 := by have : 0 ≤ CX ^ 2 := sq_nonneg CX; linarith only [hx1_le2, this]
              exact mul_le_mul h1' h2' hx1_pos (by positivity)
            exact h3.2.trans ((add_le_add ht1 ht2).trans (le_of_eq (by ring)))
          have h1v' := (le_add_of_nonneg_left (abs_nonneg _)).trans h1
          have h2v' := (le_add_of_nonneg_left (abs_nonneg _)).trans h2
          have hle_2cx2 : 1 + x ≤ 2 * CX ^ 2 + 1 := by have : 0 ≤ CX ^ 2 := sq_nonneg CX; linarith only [hx1_le2, this]
          have hle_2cx2' : (1 + x) ^ 2 ≤ 2 * CX ^ 2 + 1 := by have : 0 ≤ CX ^ 2 := sq_nonneg CX; linarith only [hx1_2, this]
          have m0 := mul_le_mul_of_nonneg_left ((h1v'.trans (mul_le_mul_of_nonneg_left hle_2cx2 hθ0_nn)).trans
            (mul_le_mul_of_nonneg_right hsc0 (by positivity))) (abs_nonneg α0)
          have m1 := mul_le_mul_of_nonneg_left ((h2v'.trans (mul_le_mul_of_nonneg_left hle_2cx2 hθ1_nn)).trans
            (mul_le_mul_of_nonneg_right hsc1 (by positivity))) (abs_nonneg α1)
          have m2 := mul_le_mul_of_nonneg_left (hf'_le.trans
            (mul_le_mul_of_nonneg_right hsc2 (by positivity))) (abs_nonneg α2)
          have m3 := mul_le_mul_of_nonneg_left ((h4.2.trans (mul_le_mul_of_nonneg_left hle_2cx2' (by positivity))).trans
            (mul_le_mul_of_nonneg_right hsc3 (by positivity))) (abs_nonneg α3)
          exact (htriV' x).trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans
            (le_of_eq (by rw [hS0_eq]; ring)))
        exact (hdz2_of x).trans ((add_le_add (mul_le_mul_of_nonneg_left hV_bd hCst_pos.le) hV'_bd).trans
          (le_of_eq (by ring)))
  have hCstCX_le_Nm : Cst * CX ^ 3 + 2 * CX ^ 2 + 1 ≤ Nm_a := by
    have hnn : 0 ≤ Cst * CX ^ 3 + 2 * CX ^ 2 + 1 := by
      have hCX0 : 0 ≤ CX := by linarith only [hCX_ge7]
      positivity
    linarith only [hNm_cx3, hnn]
  refine ⟨hHotV_S0, fun x hx => ?_, fun x hx => ?_⟩
  · have hH := hHotV_S0.1 x hx
    have h1' : CX ^ 3 * S0_sum ≤ epsStar * Δ₀ := by
      rw [hEps_eq]; exact mul_le_mul_of_nonneg_right hNm_cx3_pure hS0_nn
    have h2' : (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) * P₀ * S0_sum ≤ epsStar * P₀ * Δ₀ := by
      rw [show epsStar * P₀ * Δ₀ = (epsStar * Δ₀) * P₀ by ring, hEps_eq]
      exact (le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCstCX_le_Nm hS0_nn) hP₀0.le)
    have h3' : epsStar * P₀ * Δ₀ ≤ Nout_a * epsStar * P₀ * Δ₀ :=
      (le_mul_of_one_le_left (by positivity) hNout_ge1).trans (le_of_eq (by ring))
    exact ⟨(hH.1.trans h1').trans
        (by rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hEps_nn hΔ₀_pos.le) hNout_ge1),
      (hH.2.trans h2').trans h3'⟩
  · have hH := hHotV_S0.2.1 x hx
    have h1' : (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) * S0_sum ≤ epsStar * Δ₀ := by
      rw [hEps_eq]; exact mul_le_mul_of_nonneg_right hCstCX_le_Nm hS0_nn
    exact (hH.trans h1').trans
      (by rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hEps_nn hΔ₀_pos.le) hNout_ge1)

lemma adm_sign_cap_part
    {ν : ℝ} {ρ : ℕ} {R Xc K Kf Kminus Kplus : ℝ} {χ : ℝ → ℝ}
    {β₀ K₀ h₀ a₀ P₀ Δ₀ Cbd_base Ke η₀_rel Np_a N0_a Nm_a Nout_a Naux_a Nsc_a Nlay_a
      Ndom_a Ndec_a CρK M0_a CX S0_sum epsStar : ℝ}
    {F₀ T₀ z1 z2 sumU f0 d0 : ℝ → ℝ} {y₀ : ChartState}
    (hν0 : 0 < ν) (hρ : 2 ≤ ρ) (hρR : (2 : ℝ) ≤ (ρ : ℝ)) (hp1 : 1 < pExp ρ)
    (hR_pos : 0 < R) (hχ : IsPhysCutoff R χ)
    (hβ₀_pos : 0 < β₀) (hK₀_pos : 0 < K₀) (hKminus_pos : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hKhi : K₀ ≤ Kplus)
    (ha₀0 : 0 < a₀) (hP₀0 : 0 < P₀) (hP₀1 : 1 < P₀) (hΔ₀_pos : 0 < Δ₀)
    (hCbd_base_pos : 0 < Cbd_base) (hKe_pos : 0 < Ke) (hKe_eq : Ke = 2 * Kf + 1)
    (hη₀_nn : 0 ≤ η₀_rel) (hlogP₀_ge3 : 3 ≤ Real.log P₀)
    (hNp_pos : 0 < Np_a) (hM0_nn : 0 ≤ M0_a) (hNaux_nn : 0 ≤ Naux_a) (hNsc_nn : 0 ≤ Nsc_a) (hNlay_nn : 0 ≤ Nlay_a)
    (hN0_ge1 : 1 ≤ N0_a) (hNm_nn : 0 ≤ Nm_a) (hNm_sc : 1 + Nsc_a + 2 * Naux_a ≤ Nm_a)
    (hNm_lay : Nlay_a ≤ Nm_a) (hNm_cx3_pure : CX ^ 3 ≤ Nm_a)
    (hNout_eq : Nout_a = Nm_a * N0_a) (hNout_ge1 : 1 ≤ Nout_a)
    (hNdom_eq : Ndom_a = (1 + Nout_a) ^ 2 * (1 + M0_a) ^ 2 * (1 + Np_a) ^ 2)
    (hCρK_eq : CρK = 1 + 2 * ((ρ : ℝ) * Kplus) ^ pExp ρ) (hCρK_ge1 : 1 ≤ CρK)
    (hNdec_eq : Ndec_a = 64 * (1 + 2 * Ke * a₀ + η₀_rel) * CρK * Ndom_a)
    (hdec_le1 : Ndec_a * β₀ ^ (1 - pExp ρ) ≤ 1)
    (hP₀_le_Nlayβ : P₀ ≤ Nlay_a * β₀)
    (hS0_nn : 0 ≤ S0_sum) (hS0_le_8N : S0_sum ≤ 8 * N0_a * Δ₀)
    (hEps_eq : epsStar * Δ₀ = Nm_a * S0_sum)
    (hNout_Δ_small : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout_a * Δ₀ ≤ 1)
    (hy₀_eq : y₀ = ⟨β₀, K₀, h₀, 0, 0⟩)
    (hd0_eq : ∀ x, d0 x = (sSup (profW ν β₀ '' Ici 0) - y₀.Wh) - y₀.yh ν x)
    (hd0_nn : ∀ x ≥ 0, 0 ≤ d0 x)
    (hAux_fnn : ∀ x ≥ 0, 0 ≤ f0 x)
    (hSc_Wh : |sSup (profW ν β₀ '' Ici 0) - y₀.Wh| ≤ Nsc_a)
    (hAux_yh : ∀ x ∈ Icc 0 (Xc + 1), |y₀.yh ν x| ≤ Naux_a * P₀)
    (hz1_fn : z1 = (kappa1Cutoff Xc * fun t => kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (t - 1))) * sumU)
    (hF₀_eq : ∀ X, F₀ X = (ν⁻¹ / y₀.q) * χ X * (f0 (|X| / y₀.lam ρ) + z1 (|X| / y₀.lam ρ)))
    (hT₀_eq : ∀ X, T₀ X = χ X * (y₀.Theta ρ + (y₀.yh ν (|X| / y₀.lam ρ) + z2 (|X| / y₀.lam ρ)) / y₀.q))
    (hBaseF_eq : ∀ X, baseF0 ν ρ χ β₀ K₀ h₀ X = (ν⁻¹ / y₀.q) * χ X * f0 (|X| / y₀.lam ρ))
    (hBaseT_eq : ∀ X, baseT0Fn ν ρ χ β₀ K₀ h₀ X = χ X * (y₀.Theta ρ + y₀.yh ν (|X| / y₀.lam ρ) / y₀.q))
    (hsm_F : ContDiff ℝ ∞ F₀) (hsm_T : ContDiff ℝ ∞ T₀)
    (hInit_cap : ∀ X, baseF0 ν ρ χ β₀ K₀ h₀ X ≤ Cbd_base ∧ baseT0Fn ν ρ χ β₀ K₀ h₀ X ≤ Cbd_base * y₀.Theta ρ)
    (hInit_T0_nn : ∀ X, 0 ≤ baseT0Fn ν ρ χ β₀ K₀ h₀ X)
    (hSumU_rel : ∀ x ≥ 0, etaCoord P₀ x ≤ Ke * Real.log P₀ →
      |sumU x| ≤ epsStar * Δ₀ * (1 + 2 * Ke * a₀ + η₀_rel) * f0 x)
    (hZu_zero_ηe : ∀ x ≥ 0, 2 * Kf * Real.log P₀ + 1 ≤ etaCoord P₀ x → z1 x = 0)
    (hPart_b1 : ∀ x ∈ Icc 0 (cutPoint (-K) P₀), |z2 x| ≤ epsStar * Δ₀ * (1 + d0 x))
    (hPart_c1 : ∀ x ≥ 0, |etaCoord P₀ x| ≤ K * Real.log P₀ → |z1 x| + |z2 x| ≤ epsStar * Δ₀)
    (hHotV1 : ∀ x ≥ cutPoint K P₀, |z2 x| ≤ CX ^ 3 * S0_sum)
    (hHotFar : ∀ x ≥ Xc + 1, z2 x = 0) :
    (∀ x ≥ 0, etaCoord P₀ x ≤ 2 * Kf * Real.log P₀ + 1 →
      (1 / 2) * f0 x ≤ f0 x + z1 x ∧ f0 x + z1 x ≤ 2 * f0 x) ∧
    (IsAdmissibleDatum F₀ ∧ ∀ X, F₀ X ≤ 2 * Cbd_base + 2) ∧
    (IsAdmissibleDatum T₀ ∧ ∀ X, T₀ X ≤ (2 * Cbd_base + 2) * y₀.Theta ρ) := by
  have hFuel_rel : ∀ x ≥ 0, etaCoord P₀ x ≤ 2 * Kf * Real.log P₀ + 1 →
      (1 / 2) * f0 x ≤ f0 x + z1 x ∧ f0 x + z1 x ≤ 2 * f0 x := by
    intro x hx hη
    have hη_Ke : etaCoord P₀ x ≤ Ke * Real.log P₀ := by
      rw [hKe_eq]; nlinarith only [hη, hlogP₀_ge3]
    have hz1_le_sumU : |z1 x| ≤ |sumU x| := by
      have hκ1_bd := abs_le_one_of_Icc ((isKappa1_kappa1Cutoff Xc).2.1 x)
      have hκ2_bd := abs_le_one_of_Icc ((isKappa2_kappa2Cutoff (Kf * Real.log P₀)).2.1 (innerC0 + P₀ * (x - 1)))
      rw [hz1_fn]; simp only [Pi.mul_apply, abs_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hκ1_bd hκ2_bd (abs_nonneg _) zero_le_one) (abs_nonneg _)).trans (by ring_nf; rfl)
    have hsumU_le := hSumU_rel x hx hη_Ke
    have heps_le : epsStar * Δ₀ * (1 + 2 * Ke * a₀ + η₀_rel) ≤ 1 / 2 := by
      have h1' : epsStar * Δ₀ ≤ 8 * Nout_a * Δ₀ := by
        rw [hEps_eq, hNout_eq]
        exact (mul_le_mul_of_nonneg_left hS0_le_8N hNm_nn).trans (le_of_eq (by ring))
      have hK_nn : 0 ≤ 1 + 2 * Ke * a₀ + η₀_rel := by
        have := mul_nonneg hKe_pos.le ha₀0.le; linarith only [this, hη₀_nn]
      have h2' : epsStar * Δ₀ * (1 + 2 * Ke * a₀ + η₀_rel) ≤
          8 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout_a * Δ₀ :=
        (mul_le_mul_of_nonneg_right h1' hK_nn).trans (le_of_eq (by ring))
      linarith only [h2', hNout_Δ_small]
    have hz1_half : |z1 x| ≤ f0 x / 2 := by
      have h1' := (hz1_le_sumU.trans hsumU_le).trans (mul_le_mul_of_nonneg_right heps_le (hAux_fnn x hx))
      linarith only [h1']
    have hfm := fuel_positivity_margin (hAux_fnn x hx) hz1_half
    exact ⟨by linarith only [hfm.1], hfm.2⟩
  have hq0_pos : 0 < y₀.q := by rw [hy₀_eq]; exact div_pos hβ₀_pos hK₀_pos
  have hlam0_pos : 0 < y₀.lam ρ := Real.exp_pos _
  have hAdmiss_F0 : IsAdmissibleDatum F₀ ∧ ∀ X, F₀ X ≤ 2 * Cbd_base + 2 := by
    have hcs : HasCompactSupport F₀ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * R)) (b := 2 * R))
        fun X hX => by
          by_contra hmem
          have hge : 2 * R ≤ |X| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hmem
            rcases hmem with h1 | h2
            · rw [abs_of_neg (by linarith only [h1, hR_pos])]; linarith only [h1]
            · rw [abs_of_pos (by linarith only [h2, hR_pos])]; linarith only [h2]
          exact hX (by rw [hF₀_eq X, hχ.2.2.2.2 X hge, mul_zero, zero_mul])
    have hev : ∀ X, F₀ (-X) = F₀ X := fun X => by rw [hF₀_eq (-X), hF₀_eq X, hχ.2.1 X, abs_neg]
    have hfz_bounds : ∀ x ≥ 0, 0 ≤ f0 x + z1 x ∧ f0 x + z1 x ≤ 2 * f0 x := fun x hx => by
      rcases le_total (etaCoord P₀ x) (2 * Kf * Real.log P₀ + 1) with hle | hge
      · have h := hFuel_rel x hx hle; exact ⟨by linarith only [h.1, hAux_fnn x hx], h.2⟩
      · rw [hZu_zero_ηe x hx hge, add_zero]; exact ⟨hAux_fnn x hx, by linarith only [hAux_fnn x hx]⟩
    have hnn : ∀ X, 0 ≤ F₀ X := fun X => by
      rw [hF₀_eq X]
      exact mul_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr hν0.le) hq0_pos.le) (hχ.2.2.1 X).1)
        (hfz_bounds _ (div_nonneg (abs_nonneg X) hlam0_pos.le)).1
    have hcap : ∀ X, F₀ X ≤ 2 * Cbd_base + 2 := fun X => by
      have h1' : F₀ X ≤ 2 * baseF0 ν ρ χ β₀ K₀ h₀ X := by
        rw [hF₀_eq X, hBaseF_eq X]
        have hfac : 0 ≤ (ν⁻¹ / y₀.q) * χ X :=
          mul_nonneg (div_nonneg (inv_nonneg.mpr hν0.le) hq0_pos.le) (hχ.2.2.1 X).1
        exact (mul_le_mul_of_nonneg_left (hfz_bounds _ (div_nonneg (abs_nonneg X) hlam0_pos.le)).2 hfac).trans
          (le_of_eq (by ring))
      linarith only [h1', (hInit_cap X).1]
    exact ⟨⟨hsm_F, hcs, hev, hnn⟩, hcap⟩
  have hAdmiss_T0 : IsAdmissibleDatum T₀ ∧ ∀ X, T₀ X ≤ (2 * Cbd_base + 2) * y₀.Theta ρ := by
    have hcs : HasCompactSupport T₀ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * R)) (b := 2 * R))
        fun X hX => by
          by_contra hmem
          have hge : 2 * R ≤ |X| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hmem
            rcases hmem with h1 | h2
            · rw [abs_of_neg (by linarith only [h1, hR_pos])]; linarith only [h1]
            · rw [abs_of_pos (by linarith only [h2, hR_pos])]; linarith only [h2]
          exact hX (by rw [hT₀_eq X, hχ.2.2.2.2 X hge, zero_mul])
    have hev : ∀ X, T₀ (-X) = T₀ X := fun X => by rw [hT₀_eq (-X), hT₀_eq X, hχ.2.1 X, abs_neg]
    have hΘ0_pos : 0 < y₀.Theta ρ := by
      rw [hy₀_eq]; unfold ChartState.Theta
      exact Real.rpow_pos_of_pos (div_pos hβ₀_pos (mul_pos (by linarith only [hρR]) hK₀_pos)) (1 / ((ρ : ℝ) - 1))
    have hM_div : ∀ x ∈ Icc 0 (Xc + 1), |y₀.yh ν x + z2 x| / y₀.q ≤ y₀.Theta ρ / 2 := by
      intro x hx
      have hyh_bd := hAux_yh x hx
      have hd_bd : d0 x ≤ Nsc_a + Naux_a * P₀ := by
        rw [hd0_eq x]; linarith only [(abs_le.mp hSc_Wh).2, (abs_le.mp hyh_bd).1]
      have heps_le1 : epsStar * Δ₀ ≤ 1 := by
        have h1' : epsStar * Δ₀ ≤ 8 * Nout_a * Δ₀ := by
          rw [hEps_eq, hNout_eq]
          exact (mul_le_mul_of_nonneg_left hS0_le_8N hNm_nn).trans (le_of_eq (by ring))
        have h2' : 1 ≤ 1 + 2 * Ke * a₀ + η₀_rel := by
          have := mul_nonneg hKe_pos.le ha₀0.le; linarith only [this, hη₀_nn]
        have h3' : 64 * Nout_a * Δ₀ ≤ 1 := by
          have h4' : 64 * Nout_a * Δ₀ ≤ 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout_a * Δ₀ :=
            (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64)
              (by linarith only [hNout_ge1])) hΔ₀_pos.le) h2').trans (le_of_eq (by ring))
          linarith only [h4', hNout_Δ_small]
        have hnn : 0 ≤ Nout_a * Δ₀ := mul_nonneg (by linarith only [hNout_ge1]) hΔ₀_pos.le
        linarith only [h1', h3', hnn]
      have hz2_bd : |z2 x| ≤ 1 + d0 x := by
        rcases le_total x (cutPoint (-K) P₀) with h1 | h2
        · exact (hPart_b1 x ⟨hx.1, h1⟩).trans (mul_le_of_le_one_left (by linarith only [hd0_nn x hx.1]) heps_le1)
        · rcases le_total x (cutPoint K P₀) with h3 | h4
          · have hη : |etaCoord P₀ x| ≤ K * Real.log P₀ := by
              refine abs_le.mpr ⟨?_, ?_⟩
              · have h1' := etaCoord_mono hP₀0.le h2; rwa [etaCoord_cutPoint hP₀0, neg_mul] at h1'
              · have h1' := etaCoord_mono hP₀0.le h3; rwa [etaCoord_cutPoint hP₀0] at h1'
            have hle : |z2 x| ≤ epsStar * Δ₀ := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hPart_c1 x hx.1 hη)
            linarith only [hle, heps_le1, hd0_nn x hx.1]
          · have hle : |z2 x| ≤ epsStar * Δ₀ :=
              (hHotV1 x h4).trans (by rw [hEps_eq]; exact mul_le_mul_of_nonneg_right hNm_cx3_pure hS0_nn)
            linarith only [hle, heps_le1, hd0_nn x hx.1]
      have hsum_bd : |y₀.yh ν x + z2 x| ≤ (1 + Nsc_a + 2 * Naux_a) * P₀ := by
        have h1' : |y₀.yh ν x + z2 x| ≤ |y₀.yh ν x| + |z2 x| := abs_add_le _ _
        have h2' : 1 + Nsc_a ≤ (1 + Nsc_a) * P₀ := le_mul_of_one_le_right (by linarith only [hNsc_nn]) hP₀1.le
        linarith only [h1', hyh_bd, hz2_bd, hd_bd, h2']
      have hnum_le_β : |y₀.yh ν x + z2 x| ≤ (1 + Nsc_a + 2 * Naux_a) * Nlay_a * β₀ := by
        have hnn : 0 ≤ 1 + Nsc_a + 2 * Naux_a := by linarith only [hNsc_nn, hNaux_nn]
        exact hsum_bd.trans ((mul_le_mul_of_nonneg_left hP₀_le_Nlayβ hnn).trans (le_of_eq (by ring)))
      rw [div_le_div_iff₀ hq0_pos two_pos]
      have hqΘ : y₀.q * y₀.Theta ρ = (ρ : ℝ) * y₀.B ρ :=
        q_mul_Theta_eq_rho_mul_B (y := y₀) hρ (by rw [hy₀_eq]; exact hβ₀_pos) (by rw [hy₀_eq]; exact hK₀_pos)
      rw [mul_comm (y₀.Theta ρ) y₀.q, hqΘ]
      have hB_eq : y₀.B ρ = β₀ ^ pExp ρ / ((ρ : ℝ) * K₀) ^ pExp ρ := by
        rw [hy₀_eq]; unfold ChartState.B chartB
        exact Real.div_rpow hβ₀_pos.le (mul_nonneg (by linarith only [hρR]) hK₀_pos.le) (pExp ρ)
      have hK_le : ((ρ : ℝ) * K₀) ^ pExp ρ ≤ ((ρ : ℝ) * Kplus) ^ pExp ρ :=
        Real.rpow_le_rpow (mul_nonneg (by linarith only [hρR]) hK₀_pos.le)
          (mul_le_mul_of_nonneg_left hKhi (by linarith only [hρR])) (by linarith only [hp1])
      have hNm_le_Nout : Nm_a ≤ Nout_a := by rw [hNout_eq]; exact le_mul_of_one_le_right hNm_nn hN0_ge1
      have hprod_le : (1 + Nsc_a + 2 * Naux_a) * Nlay_a ≤ Ndom_a := by
        have h1' : (1 + Nsc_a + 2 * Naux_a) * Nlay_a ≤ Nout_a ^ 2 :=
          (mul_le_mul (hNm_sc.trans hNm_le_Nout) (hNm_lay.trans hNm_le_Nout) hNlay_nn (by linarith only [hNout_ge1])).trans
            (le_of_eq (sq Nout_a).symm)
        have h2' : Nout_a ^ 2 ≤ (1 + Nout_a) ^ 2 := pow_le_pow_left₀ (by linarith only [hNout_ge1]) (by linarith only) 2
        rw [hNdom_eq]
        have h3' : 1 ≤ (1 + M0_a) ^ 2 * (1 + Np_a) ^ 2 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hM0_nn])) (one_le_pow₀ (by linarith only [hNp_pos]))
        exact (h1'.trans h2').trans
          ((le_mul_of_one_le_right (sq_nonneg (1 + Nout_a)) h3').trans (le_of_eq (by ring)))
      have hdec_use : 2 * ((ρ : ℝ) * Kplus) ^ pExp ρ * ((1 + Nsc_a + 2 * Naux_a) * Nlay_a) * β₀ ^ (1 - pExp ρ) ≤ 1 := by
        have h1' : 2 * ((ρ : ℝ) * Kplus) ^ pExp ρ * ((1 + Nsc_a + 2 * Naux_a) * Nlay_a) ≤ Ndec_a := by
          rw [hNdec_eq]
          have h2' : 2 * ((ρ : ℝ) * Kplus) ^ pExp ρ ≤ CρK := by linarith only [hCρK_eq]
          have h3' : 1 ≤ 64 * (1 + 2 * Ke * a₀ + η₀_rel) := by
            have := mul_nonneg hKe_pos.le ha₀0.le; linarith only [this, hη₀_nn]
          have h4' : 2 * ((ρ : ℝ) * Kplus) ^ pExp ρ ≤ 64 * (1 + 2 * Ke * a₀ + η₀_rel) * CρK :=
            h2'.trans (le_mul_of_one_le_left (by linarith only [hCρK_ge1]) h3')
          exact mul_le_mul h4' hprod_le (mul_nonneg (by linarith only [hNsc_nn, hNaux_nn]) hNlay_nn) (by positivity)
        exact (mul_le_mul_of_nonneg_right h1' (Real.rpow_pos_of_pos hβ₀_pos (1 - pExp ρ)).le).trans hdec_le1
      have hβ_split : β₀ = β₀ ^ (1 - pExp ρ) * β₀ ^ pExp ρ := by rw [← Real.rpow_add hβ₀_pos]; simp
      have hden_pos : 0 < ((ρ : ℝ) * K₀) ^ pExp ρ := Real.rpow_pos_of_pos (mul_pos (by linarith only [hρR]) hK₀_pos) (pExp ρ)
      have hKp_pos : 0 < ((ρ : ℝ) * Kplus) ^ pExp ρ :=
        Real.rpow_pos_of_pos (mul_pos (by linarith only [hρR]) (lt_of_lt_of_le hKminus_pos hKmp)) (pExp ρ)
      calc |y₀.yh ν x + z2 x| * 2
          ≤ 2 * ((1 + Nsc_a + 2 * Naux_a) * Nlay_a) * β₀ := by linarith only [hnum_le_β]
        _ = (2 * ((1 + Nsc_a + 2 * Naux_a) * Nlay_a) * β₀ ^ (1 - pExp ρ)) * β₀ ^ pExp ρ := by
            have hmul : (2 * ((1 + Nsc_a + 2 * Naux_a) * Nlay_a) * β₀ ^ (1 - pExp ρ)) * β₀ ^ pExp ρ =
                2 * ((1 + Nsc_a + 2 * Naux_a) * Nlay_a) * (β₀ ^ (1 - pExp ρ) * β₀ ^ pExp ρ) := by ring
            rw [hmul, ← hβ_split]
        _ ≤ (1 / ((ρ : ℝ) * Kplus) ^ pExp ρ) * β₀ ^ pExp ρ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hβ₀_pos (pExp ρ)).le
            rw [le_div_iff₀ hKp_pos]; exact (le_of_eq (by ring)).trans hdec_use
        _ ≤ (1 / ((ρ : ℝ) * K₀) ^ pExp ρ) * β₀ ^ pExp ρ :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hden_pos hK_le) (Real.rpow_pos_of_pos hβ₀_pos (pExp ρ)).le
        _ = y₀.B ρ := by rw [hB_eq]; ring
        _ ≤ (ρ : ℝ) * y₀.B ρ := le_mul_of_one_le_left (by rw [hB_eq]; positivity) (by linarith only [hρR])
    have hnn_cap : ∀ X, 0 ≤ T₀ X ∧ T₀ X ≤ (2 * Cbd_base + 2) * y₀.Theta ρ := by
      intro X
      let x := |X| / y₀.lam ρ
      have hx0 : 0 ≤ x := div_nonneg (abs_nonneg X) hlam0_pos.le
      rcases le_total x (Xc + 1) with hle | hge
      · have hM := hM_div x ⟨hx0, hle⟩
        have hpos_in := temperature_positivity hq0_pos le_rfl hM
        have hup_in : y₀.Theta ρ + (y₀.yh ν x + z2 x) / y₀.q ≤ (3 / 2) * y₀.Theta ρ := by
          have h1' : (y₀.yh ν x + z2 x) / y₀.q ≤ |y₀.yh ν x + z2 x| / y₀.q :=
            div_le_div_of_nonneg_right (le_abs_self _) hq0_pos.le
          linarith only [h1', hM]
        rw [hT₀_eq X]
        refine ⟨mul_nonneg (hχ.2.2.1 X).1 (by linarith only [hpos_in, hΘ0_pos]), ?_⟩
        have h1' := mul_le_mul (hχ.2.2.1 X).2 hup_in (by linarith only [hpos_in, hΘ0_pos]) zero_le_one
        nlinarith only [h1', hCbd_base_pos, hΘ0_pos]
      · have hTeq : T₀ X = baseT0Fn ν ρ χ β₀ K₀ h₀ X := by
          rw [hT₀_eq X, hBaseT_eq X, hHotFar x hge, add_zero]
        rw [hTeq]
        exact ⟨hInit_T0_nn X, by nlinarith only [(hInit_cap X).2, hCbd_base_pos, hΘ0_pos]⟩
    exact ⟨⟨hsm_T, hcs, hev, fun X => (hnn_cap X).1⟩, fun X => (hnn_cap X).2⟩
  exact ⟨hFuel_rel, hAdmiss_F0, hAdmiss_T0⟩

lemma adm_gauss_g12_part
    {ν Xc K Kf CX Cst a₀ P₀ μ₀ Δ₀ Np_a N0_a Nm_a Nout_a S0_sum epsStar : ℝ}
    {z1 z2 : ℝ → ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 1) (hXc5 : 5 < Xc) (hCX_eq : CX = Xc + 2) (hCX_ge7 : 7 ≤ CX)
    (ha₀50 : 50 ≤ a₀) (ha₀0 : 0 < a₀) (hP₀0 : 0 < P₀) (hP₀1 : 1 < P₀) (hμ₀0 : 0 < μ₀)
    (hCst_pos : 0 < Cst) (hNp_pos : 0 < Np_a) (hΔ₀_pos : 0 < Δ₀)
    (hS0_nn : 0 ≤ S0_sum) (hEps_nn : 0 ≤ epsStar) (hEps_eq : epsStar * Δ₀ = Nm_a * S0_sum)
    (hN0_ge1 : 1 ≤ N0_a) (hNm_nn : 0 ≤ Nm_a) (hNout_eq : Nout_a = Nm_a * N0_a) (hNout_ge1 : 1 ≤ Nout_a)
    (hNm_cst3 : 3 * (3 * Cst + 2) ≤ Nm_a) (hNm_cx3 : 3 * (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) ≤ Nm_a)
    (hNm_npAdd : 3 * ((1 + Np_a) ^ 3 + Np_a) ≤ Nm_a) (hNm_g1 : 25 * CX ^ 3 * (1 + Np_a) ^ 4 ≤ Nm_a)
    (hxc_lt1 : cutPoint (-K) P₀ < 1) (hxZ_le2 : cutPoint K P₀ ≤ 2)
    (hηe_lt_Z₀ : 2 * Kf * Real.log P₀ + 1 < K * Real.log P₀)
    (hH_gw1 : (Np_a)⁻¹ ≤ P₀ * gw a₀ 1) (hH_Pgw1 : P₀ * gw a₀ 1 ≤ Np_a)
    (hmu_div_gwNu1 : μ₀ / gwNu a₀ ν 1 ≤ (1 + Np_a) ^ 3)
    (hgw_edge : ∀ x ≥ cutPoint (-K) P₀, gw a₀ x ≤ 3 * Np_a / P₀)
    (hcont_dz1 : Continuous (deriv z1)) (hcont_dz2 : Continuous (deriv z2))
    (hdz1_hot_zero : ∀ x, 2 * (Kf * Real.log P₀) + 1 ≤ etaCoord P₀ x → deriv z1 x = 0)
    (hdz2_far_zero : ∀ x ≥ Xc + 1, deriv z2 x = 0)
    (hPart_b : ∀ x ∈ Icc 0 (cutPoint (-K) P₀),
      gwNu a₀ ν x * |deriv z1 x| ≤ epsStar * μ₀ * P₀ * Δ₀ ∧ gw a₀ x * |deriv z2 x| ≤ epsStar * Δ₀)
    (hStrip_der : ∀ x ≥ 0, |etaCoord P₀ x| ≤ K * Real.log P₀ →
      |deriv z1 x| + |deriv z2 x| ≤ (3 * Cst + 2) * P₀ * S0_sum)
    (hHot_der1 : ∀ x ≥ cutPoint K P₀, |deriv z2 x| ≤ (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) * P₀ * S0_sum)
    (hHot_der2 : ∀ x ≥ cutPoint K P₀ + (2 * a₀)⁻¹, |deriv z2 x| ≤ (Cst * CX ^ 3 + 2 * CX ^ 2 + 1) * S0_sum) :
    x2Norm a₀ (fun x => (1 + x) * dilOp z1 x) (fun x => (1 + x) * dilOp z2 x) ≤ Nout_a * epsStar * √P₀ * Δ₀ ∧
    (∀ x ∈ Icc 0 3, |dilOp z1 x| + |dilOp z2 x| ≤ Nout_a * epsStar * P₀ * Δ₀) := by
  have hCstCX_le_Nm : Cst * CX ^ 3 + 2 * CX ^ 2 + 1 ≤ Nm_a := by
    have hCX0 : 0 ≤ CX := by linarith only [hCX_ge7]
    have hnn : 0 ≤ Cst * CX ^ 3 + 2 * CX ^ 2 + 1 := by positivity
    linarith only [hNm_cx3, hnn]
  have hdz_cold_unw : ∀ x ∈ Icc 0 (cutPoint (-K) P₀),
      |deriv z1 x| ≤ (1 + Np_a) ^ 3 * epsStar * P₀ * Δ₀ ∧
      |deriv z2 x| ≤ Np_a * epsStar * P₀ * Δ₀ := by
    intro x hx
    have hb := hPart_b x hx
    have hx1 : x ≤ 1 := by linarith only [hx.2, hxc_lt1]
    have hgwNu_ge : gwNu a₀ ν 1 ≤ gwNu a₀ ν x := by
      unfold gwNu; apply Real.exp_le_exp.mpr
      have hsq : x ^ 2 ≤ 1 ^ 2 := by nlinarith only [hx.1, hx1]
      have hpos : 0 ≤ a₀ / ν / 2 := by positivity
      have e1 : -(a₀ / ν * 1 ^ 2) / 2 = -(a₀ / ν / 2 * 1 ^ 2) := by ring
      have e2 : -(a₀ / ν * x ^ 2) / 2 = -(a₀ / ν / 2 * x ^ 2) := by ring
      rw [e1, e2]; nlinarith only [hsq, hpos]
    have hgw_ge : gw a₀ 1 ≤ gw a₀ x := by
      unfold gw; apply Real.exp_le_exp.mpr
      have hsq : x ^ 2 ≤ 1 ^ 2 := by nlinarith only [hx.1, hx1]
      have e1 : -(a₀ * 1 ^ 2) / 2 = -(a₀ / 2 * 1 ^ 2) := by ring
      have e2 : -(a₀ * x ^ 2) / 2 = -(a₀ / 2 * x ^ 2) := by ring
      rw [e1, e2]; nlinarith only [hsq, ha₀0]
    refine ⟨?_, ?_⟩
    · have h1' : |deriv z1 x| ≤ (μ₀ / gwNu a₀ ν 1) * (epsStar * P₀ * Δ₀) := by
        rw [show (μ₀ / gwNu a₀ ν 1) * (epsStar * P₀ * Δ₀) = (epsStar * μ₀ * P₀ * Δ₀) / gwNu a₀ ν 1 by ring,
          le_div_iff₀ (gwNu_pos a₀ ν 1)]
        exact (mul_le_mul_of_nonneg_left hgwNu_ge (abs_nonneg _)).trans ((le_of_eq (by ring)).trans hb.1)
      exact h1'.trans ((mul_le_mul_of_nonneg_right hmu_div_gwNu1
        (show (0 : ℝ) ≤ epsStar * P₀ * Δ₀ by positivity)).trans (le_of_eq (by ring)))
    · have h1' : (Np_a * P₀)⁻¹ ≤ gw a₀ x := by
        have hlo : (Np_a * P₀)⁻¹ ≤ gw a₀ 1 := by
          have hle := (div_le_iff₀ hP₀0).mpr (by linarith only [hH_gw1] : (Np_a)⁻¹ ≤ gw a₀ 1 * P₀)
          rw [div_eq_mul_inv, ← mul_inv] at hle
          simpa only [mul_comm] using hle
        exact hlo.trans hgw_ge
      have h2' : (Np_a * P₀)⁻¹ * |deriv z2 x| ≤ epsStar * Δ₀ :=
        (mul_le_mul_of_nonneg_right h1' (abs_nonneg _)).trans hb.2
      have h3' := mul_le_mul_of_nonneg_left h2' (mul_nonneg hNp_pos.le hP₀0.le)
      rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hNp_pos hP₀0).ne', one_mul] at h3'
      exact h3'.trans (le_of_eq (by ring))
  have hPart_g2 : ∀ x ∈ Icc 0 3, |dilOp z1 x| + |dilOp z2 x| ≤ Nout_a * epsStar * P₀ * Δ₀ := by
    intro x hx
    have hdil_eq : |dilOp z1 x| + |dilOp z2 x| = x * (|deriv z1 x| + |deriv z2 x|) := by
      unfold dilOp; simp only [abs_neg, abs_mul, abs_of_nonneg hx.1]; ring
    rw [hdil_eq]
    have h3le : x * (|deriv z1 x| + |deriv z2 x|) ≤ 3 * (|deriv z1 x| + |deriv z2 x|) :=
      mul_le_mul_of_nonneg_right hx.2 (by positivity)
    rcases le_total x (cutPoint (-K) P₀) with h1 | h2
    · have hc := hdz_cold_unw x ⟨hx.1, h1⟩
      have hcoef : 3 * ((1 + Np_a) ^ 3 + Np_a) ≤ Nout_a := by
        rw [hNout_eq]; exact hNm_npAdd.trans (le_mul_of_one_le_right hNm_nn hN0_ge1)
      have hsum : 3 * (|deriv z1 x| + |deriv z2 x|) ≤ 3 * ((1 + Np_a) ^ 3 + Np_a) * (epsStar * P₀ * Δ₀) :=
        (mul_le_mul_of_nonneg_left (add_le_add hc.1 hc.2) (by norm_num)).trans (le_of_eq (by ring))
      exact (h3le.trans hsum).trans ((mul_le_mul_of_nonneg_right hcoef
        (show (0 : ℝ) ≤ epsStar * P₀ * Δ₀ by positivity)).trans (le_of_eq (by ring)))
    · rcases le_total x (cutPoint K P₀) with h3 | h4
      · have hη : |etaCoord P₀ x| ≤ K * Real.log P₀ := by
          refine abs_le.mpr ⟨?_, ?_⟩
          · have h1' := etaCoord_mono hP₀0.le h2; rwa [etaCoord_cutPoint hP₀0, neg_mul] at h1'
          · have h1' := etaCoord_mono hP₀0.le h3; rwa [etaCoord_cutPoint hP₀0] at h1'
        have hs := hStrip_der x hx.1 hη
        have h1' : 3 * (|deriv z1 x| + |deriv z2 x|) ≤ epsStar * P₀ * Δ₀ := by
          rw [show epsStar * P₀ * Δ₀ = (epsStar * Δ₀) * P₀ by ring, hEps_eq]
          exact ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans (le_of_eq (by ring))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNm_cst3 hS0_nn) hP₀0.le)
        exact (h3le.trans h1').trans ((le_mul_of_one_le_left
          (show (0 : ℝ) ≤ epsStar * P₀ * Δ₀ by positivity) hNout_ge1).trans (le_of_eq (by ring)))
      · have hη_ge : 2 * (Kf * Real.log P₀) + 1 ≤ etaCoord P₀ x := by
          have h1' := etaCoord_mono hP₀0.le h4
          rw [etaCoord_cutPoint hP₀0] at h1'; linarith only [h1', hηe_lt_Z₀]
        rw [hdz1_hot_zero x hη_ge, abs_zero, zero_add] at h3le ⊢
        have hdz2 := hHot_der1 x h4
        have h1' : 3 * |deriv z2 x| ≤ epsStar * P₀ * Δ₀ := by
          rw [show epsStar * P₀ * Δ₀ = (epsStar * Δ₀) * P₀ by ring, hEps_eq]
          exact ((mul_le_mul_of_nonneg_left hdz2 (by norm_num)).trans (le_of_eq (by ring))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNm_cx3 hS0_nn) hP₀0.le)
        have h2' : epsStar * P₀ * Δ₀ ≤ Nout_a * epsStar * P₀ * Δ₀ :=
          (le_mul_of_one_le_left (show (0 : ℝ) ≤ epsStar * P₀ * Δ₀ by positivity) hNout_ge1).trans (le_of_eq (by ring))
        exact (h3le.trans h1').trans h2'
  have hPart_g1 : x2Norm a₀ (fun x => (1 + x) * dilOp z1 x) (fun x => (1 + x) * dilOp z2 x) ≤
      Nout_a * epsStar * √P₀ * Δ₀ := by
    let B := 25 * CX ^ 2 * (1 + Np_a) ^ 4 * epsStar * √P₀ * Δ₀
    have hB_nn : 0 ≤ B := by unfold B; positivity
    have hsupp : ∀ x ≥ Xc + 1, (1 + x) * dilOp z1 x = 0 ∧ (1 + x) * dilOp z2 x = 0 := by
      intro x hx
      have hη_ge : 2 * (Kf * Real.log P₀) + 1 ≤ etaCoord P₀ x := by
        have h1' : etaCoord P₀ (cutPoint K P₀) ≤ etaCoord P₀ x :=
          etaCoord_mono hP₀0.le (by linarith only [hx, hxZ_le2, hXc5])
        rw [etaCoord_cutPoint hP₀0] at h1'; linarith only [h1', hηe_lt_Z₀]
      unfold dilOp; simp [hdz1_hot_zero x hη_ge, hdz2_far_zero x hx]
    have hint : IntegrableOn (fun x => (((1 + x) * dilOp z1 x) ^ 2 + ((1 + x) * dilOp z2 x) ^ 2) * gw a₀ x)
        (Ioc 0 (Xc + 1)) := by
      have hcont : Continuous (fun x => (((1 + x) * dilOp z1 x) ^ 2 + ((1 + x) * dilOp z2 x) ^ 2) * gw a₀ x) := by
        unfold dilOp gw
        exact (((continuous_const.add continuous_id).mul (continuous_id.mul hcont_dz1).neg).pow 2 |>.add
          (((continuous_const.add continuous_id).mul (continuous_id.mul hcont_dz2).neg).pow 2)).mul
          (Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 2))
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hpt : ∀ x ∈ Ioc 0 (Xc + 1),
        (((1 + x) * dilOp z1 x) ^ 2 + ((1 + x) * dilOp z2 x) ^ 2) * gw a₀ x ≤ B ^ 2 := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hdil_sq : (((1 + x) * dilOp z1 x) ^ 2 + ((1 + x) * dilOp z2 x) ^ 2) * gw a₀ x =
          ((1 + x) * x) ^ 2 * ((deriv z1 x ^ 2 + deriv z2 x ^ 2) * gw a₀ x) := by unfold dilOp; ring
      rw [hdil_sq]
      have hB2_ge : (432 + CX ^ 4) * (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 ≤ B ^ 2 := by
        have hB2_eq : B ^ 2 = 625 * CX ^ 4 * (1 + Np_a) ^ 8 * P₀ * (epsStar * Δ₀) ^ 2 := by
          unfold B; rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP₀0.le]; ring
        rw [hB2_eq]
        have h1' : 432 + CX ^ 4 ≤ 625 * CX ^ 4 := by
          have hCX4 : 1 ≤ CX ^ 4 := one_le_pow₀ (by linarith only [hCX_ge7]); linarith only [hCX4]
        have h2' : (1 + Np_a) ^ 7 ≤ (1 + Np_a) ^ 8 := pow_le_pow_right₀ (by linarith only [hNp_pos]) (by norm_num)
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul h1' h2' (by positivity) (by positivity))
          (mul_nonneg hP₀0.le (sq_nonneg (epsStar * Δ₀)))).trans (le_of_eq (by ring)))
      rcases le_total x (cutPoint (-K) P₀) with h1 | h2
      · have hC := hPart_b x ⟨hx0, h1⟩
        have hx_fac : ((1 + x) * x) ^ 2 ≤ 4 := by
          have hle2 : (1 + x) * x ≤ 2 := by nlinarith only [hx0, h1, hxc_lt1]
          have hnn : 0 ≤ (1 + x) * x := mul_nonneg (by linarith only [hx0]) hx0
          nlinarith only [hle2, hnn]
        have ht1 : deriv z1 x ^ 2 * gw a₀ x ≤ (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 := by
          have hgw_rat : gw a₀ x / gwNu a₀ ν x ^ 2 ≤ gw a₀ 1 / gwNu a₀ ν 1 ^ 2 := by
            unfold gw gwNu
            have heq_r : ∀ t : ℝ, Real.exp (-(a₀ * t ^ 2) / 2) / Real.exp (-(a₀ / ν * t ^ 2) / 2) ^ 2 =
                Real.exp (a₀ * (ν⁻¹ - 1 / 2) * t ^ 2) := fun t => by
              rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_sub]; congr 1; field_simp [hν0.ne']; ring
            rw [heq_r x, heq_r 1]; apply Real.exp_le_exp.mpr
            have hcoef : 0 ≤ a₀ * (ν⁻¹ - 1 / 2) := by
              have : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
              exact mul_nonneg ha₀0.le (by linarith only [this])
            have hxsq : x ^ 2 ≤ 1 ^ 2 := by nlinarith only [hx0, h1, hxc_lt1]
            exact mul_le_mul_of_nonneg_left hxsq hcoef
          have hsplit : deriv z1 x ^ 2 * gw a₀ x =
              (gwNu a₀ ν x * |deriv z1 x|) ^ 2 * (gw a₀ x / gwNu a₀ ν x ^ 2) := by
            rw [mul_pow, sq_abs]; field_simp [(gwNu_pos a₀ ν x).ne']
          rw [hsplit]
          have hprod1 := mul_le_mul (pow_le_pow_left₀ (mul_nonneg (gwNu_pos a₀ ν x).le (abs_nonneg _)) hC.1 2)
            hgw_rat (div_nonneg (gw_pos a₀ x).le (sq_nonneg _)) (sq_nonneg _)
          have hrearr : (epsStar * μ₀ * P₀ * Δ₀) ^ 2 * (gw a₀ 1 / gwNu a₀ ν 1 ^ 2) =
              (μ₀ / gwNu a₀ ν 1) ^ 2 * (P₀ * gw a₀ 1) * P₀ * (epsStar * Δ₀) ^ 2 := by
            field_simp [(gwNu_pos a₀ ν 1).ne']
          rw [hrearr] at hprod1
          have hmu2 : (μ₀ / gwNu a₀ ν 1) ^ 2 ≤ (1 + Np_a) ^ 6 :=
            (pow_le_pow_left₀ (div_nonneg hμ₀0.le (gwNu_pos a₀ ν 1).le) hmu_div_gwNu1 2).trans (le_of_eq (by ring))
          have hNp1 : P₀ * gw a₀ 1 ≤ 1 + Np_a := by linarith only [hH_Pgw1]
          have hcomb : (μ₀ / gwNu a₀ ν 1) ^ 2 * (P₀ * gw a₀ 1) ≤ (1 + Np_a) ^ 7 :=
            (mul_le_mul hmu2 hNp1 (mul_nonneg hP₀0.le (gw_pos a₀ 1).le) (by positivity)).trans (le_of_eq (by ring))
          exact hprod1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb hP₀0.le) (sq_nonneg _))
        have ht2 : deriv z2 x ^ 2 * gw a₀ x ≤ (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 := by
          have hsplit : deriv z2 x ^ 2 * gw a₀ x = (gw a₀ x * |deriv z2 x|) ^ 2 / gw a₀ x := by
            rw [mul_pow, sq_abs]; field_simp [(gw_pos a₀ x).ne']
          rw [hsplit]
          have hgw_lo : (Np_a * P₀)⁻¹ ≤ gw a₀ x := by
            have hgw1_lo : (Np_a * P₀)⁻¹ ≤ gw a₀ 1 := by
              have hle := (div_le_iff₀ hP₀0).mpr (by linarith only [hH_gw1] : (Np_a)⁻¹ ≤ gw a₀ 1 * P₀)
              rw [div_eq_mul_inv, ← mul_inv] at hle
              simpa only [mul_comm] using hle
            have hmono : gw a₀ 1 ≤ gw a₀ x := by
              unfold gw; apply Real.exp_le_exp.mpr
              have hxsq : x ^ 2 ≤ 1 ^ 2 := by nlinarith only [hx0, h1, hxc_lt1]
              have e1 : -(a₀ * 1 ^ 2) / 2 = -(a₀ / 2 * 1 ^ 2) := by ring
              have e2 : -(a₀ * x ^ 2) / 2 = -(a₀ / 2 * x ^ 2) := by ring
              rw [e1, e2]; nlinarith only [hxsq, ha₀0]
            exact hgw1_lo.trans hmono
          have hinv : (gw a₀ x)⁻¹ ≤ Np_a * P₀ := by
            have := inv_anti₀ (inv_pos.mpr (mul_pos hNp_pos hP₀0)) hgw_lo; rwa [inv_inv] at this
          rw [div_eq_mul_inv]
          have h1' := mul_le_mul (pow_le_pow_left₀ (mul_nonneg (gw_pos a₀ x).le (abs_nonneg _)) hC.2 2)
            hinv (inv_nonneg.mpr (gw_pos a₀ x).le) (sq_nonneg _)
          have hNp_le7 : Np_a ≤ (1 + Np_a) ^ 7 :=
            (by linarith only : Np_a ≤ 1 + Np_a).trans (le_self_pow₀ (by linarith only [hNp_pos]) (by norm_num))
          exact h1'.trans ((le_of_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNp_le7 hP₀0.le) (sq_nonneg (epsStar * Δ₀))))
        have hcomb : ((1 + x) * x) ^ 2 * ((deriv z1 x ^ 2 + deriv z2 x ^ 2) * gw a₀ x) ≤
            8 * (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 := by
          have hsum : (deriv z1 x ^ 2 + deriv z2 x ^ 2) * gw a₀ x ≤
              2 * (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 :=
            (le_of_eq (by ring)).trans ((add_le_add ht1 ht2).trans (le_of_eq (by ring)))
          exact (mul_le_mul hx_fac hsum (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ x).le)
            (by norm_num)).trans (le_of_eq (by ring))
        have h8_le : 8 ≤ 432 + CX ^ 4 := by
          have h0 : 0 ≤ CX ^ 4 := by positivity
          linarith only [h0]
        have hstep : 8 * (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 ≤
            (432 + CX ^ 4) * (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 :=
          (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h8_le
            (by positivity : (0 : ℝ) ≤ (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2)).trans (le_of_eq (by ring)))
        exact (hcomb.trans hstep).trans hB2_ge
      · rcases le_total x (cutPoint K P₀ + (2 * a₀)⁻¹) with h3 | h4
        · have hx_le3 : x ≤ 3 := by
            have hinv : (2 * a₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [ha₀50])
            linarith only [h3, hinv, hxZ_le2]
          have hx_fac : ((1 + x) * x) ^ 2 ≤ 144 := by
            have hle12 : (1 + x) * x ≤ 12 := by nlinarith only [hx0, hx_le3]
            have hnn : 0 ≤ (1 + x) * x := mul_nonneg (by linarith only [hx0]) hx0
            nlinarith only [hle12, hnn]
          have hder_sum : |deriv z1 x| + |deriv z2 x| ≤ epsStar * P₀ * Δ₀ := by
            rcases le_total x (cutPoint K P₀) with hst | hhot
            · have hη : |etaCoord P₀ x| ≤ K * Real.log P₀ := by
                refine abs_le.mpr ⟨?_, ?_⟩
                · have h1' := etaCoord_mono hP₀0.le h2; rwa [etaCoord_cutPoint hP₀0, neg_mul] at h1'
                · have h1' := etaCoord_mono hP₀0.le hst; rwa [etaCoord_cutPoint hP₀0] at h1'
              have h3Cst_le : 3 * Cst + 2 ≤ Nm_a := by linarith only [hNm_cst3, hCst_pos]
              rw [show epsStar * P₀ * Δ₀ = (epsStar * Δ₀) * P₀ by ring, hEps_eq]
              exact (hStrip_der x hx0 hη).trans ((le_of_eq (by ring)).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3Cst_le hS0_nn) hP₀0.le))
            · have hη_ge : 2 * (Kf * Real.log P₀) + 1 ≤ etaCoord P₀ x := by
                have h1' := etaCoord_mono hP₀0.le hhot
                rw [etaCoord_cutPoint hP₀0] at h1'; linarith only [h1', hηe_lt_Z₀]
              rw [hdz1_hot_zero x hη_ge, abs_zero, zero_add]
              rw [show epsStar * P₀ * Δ₀ = (epsStar * Δ₀) * P₀ by ring, hEps_eq]
              exact (hHot_der1 x hhot).trans ((le_of_eq (by ring)).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCstCX_le_Nm hS0_nn) hP₀0.le))
          have hsq_sum : deriv z1 x ^ 2 + deriv z2 x ^ 2 ≤ (epsStar * P₀ * Δ₀) ^ 2 := by
            have h1' : deriv z1 x ^ 2 + deriv z2 x ^ 2 ≤ (|deriv z1 x| + |deriv z2 x|) ^ 2 := by
              nlinarith only [sq_abs (deriv z1 x), sq_abs (deriv z2 x), abs_nonneg (deriv z1 x), abs_nonneg (deriv z2 x)]
            exact h1'.trans (pow_le_pow_left₀ (by positivity) hder_sum 2)
          have hgw_x := hgw_edge x h2
          have hprod : ((1 + x) * x) ^ 2 * ((deriv z1 x ^ 2 + deriv z2 x ^ 2) * gw a₀ x) ≤
              432 * Np_a * P₀ * (epsStar * Δ₀) ^ 2 := by
            have h1' := mul_le_mul hsq_sum hgw_x (gw_pos a₀ x).le (sq_nonneg _)
            have e : (epsStar * P₀ * Δ₀) ^ 2 * (3 * Np_a / P₀) = 3 * Np_a * P₀ * (epsStar * Δ₀) ^ 2 := by
              field_simp [hP₀0.ne']
            rw [e] at h1'
            exact (mul_le_mul hx_fac h1' (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ x).le)
              (by norm_num)).trans (le_of_eq (by ring))
          have hNp_le7 : Np_a ≤ (1 + Np_a) ^ 7 :=
            (by linarith only : Np_a ≤ 1 + Np_a).trans (le_self_pow₀ (by linarith only [hNp_pos]) (by norm_num))
          have h432_le : 432 * Np_a ≤ (432 + CX ^ 4) * (1 + Np_a) ^ 7 := by
            have hnn : 0 ≤ CX ^ 4 * (1 + Np_a) ^ 7 := by positivity
            have hm := mul_le_mul_of_nonneg_left hNp_le7 (by norm_num : (0 : ℝ) ≤ 432)
            linarith only [hm, hnn]
          have hstep : 432 * Np_a * P₀ * (epsStar * Δ₀) ^ 2 ≤
              (432 + CX ^ 4) * (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 :=
            (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h432_le
              (mul_nonneg hP₀0.le (sq_nonneg (epsStar * Δ₀)))).trans (le_of_eq (by ring)))
          exact (hprod.trans hstep).trans hB2_ge
        · have hη_ge : 2 * (Kf * Real.log P₀) + 1 ≤ etaCoord P₀ x := by
            have hinv_pos : 0 < (2 * a₀)⁻¹ := inv_pos.mpr (by linarith only [ha₀0])
            have h1' : etaCoord P₀ (cutPoint K P₀) ≤ etaCoord P₀ x :=
              etaCoord_mono hP₀0.le (by linarith only [h4, hinv_pos])
            rw [etaCoord_cutPoint hP₀0] at h1'; linarith only [h1', hηe_lt_Z₀]
          rw [hdz1_hot_zero x hη_ge]
          have hdz2 : |deriv z2 x| ≤ epsStar * Δ₀ :=
            (hHot_der2 x h4).trans (by rw [hEps_eq]; exact mul_le_mul_of_nonneg_right hCstCX_le_Nm hS0_nn)
          have hx_fac : ((1 + x) * x) ^ 2 ≤ CX ^ 4 := by
            have h1' : 1 + x ≤ CX := by linarith only [hCX_eq, hx.2]
            have h2' : x ≤ CX := by linarith only [hCX_eq, hx.2]
            have h3' : (1 + x) * x ≤ CX ^ 2 :=
              (mul_le_mul h1' h2' hx0 (by linarith only [hCX_ge7])).trans (le_of_eq (sq CX).symm)
            exact (pow_le_pow_left₀ (mul_nonneg (by linarith only [hx0]) hx0) h3' 2).trans (le_of_eq (by ring))
          have hgw1 : gw a₀ x ≤ 1 := by
            unfold gw
            exact Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ha₀0.le (sq_nonneg x))) zero_le_two)
          have hsq2 : (0 ^ 2 + deriv z2 x ^ 2) * gw a₀ x ≤ P₀ * (epsStar * Δ₀) ^ 2 := by
            rw [zero_pow two_ne_zero, zero_add]
            have h1' : deriv z2 x ^ 2 ≤ (epsStar * Δ₀) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdz2 2
            exact ((mul_le_of_le_one_right (sq_nonneg _) hgw1).trans h1').trans (le_mul_of_one_le_left (sq_nonneg _) hP₀1.le)
          have hprod : ((1 + x) * x) ^ 2 * ((0 ^ 2 + deriv z2 x ^ 2) * gw a₀ x) ≤
              CX ^ 4 * P₀ * (epsStar * Δ₀) ^ 2 :=
            (mul_le_mul hx_fac hsq2 (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a₀ x).le)
              (by positivity)).trans (le_of_eq (by ring))
          have hCX4_le : CX ^ 4 ≤ (432 + CX ^ 4) * (1 + Np_a) ^ 7 := by
            have h1p : 1 ≤ (1 + Np_a) ^ 7 := one_le_pow₀ (by linarith only [hNp_pos])
            have h2p := le_mul_of_one_le_right (show (0 : ℝ) ≤ 432 + CX ^ 4 by positivity) h1p
            linarith only [h2p]
          have hstep : CX ^ 4 * P₀ * (epsStar * Δ₀) ^ 2 ≤
              (432 + CX ^ 4) * (1 + Np_a) ^ 7 * P₀ * (epsStar * Δ₀) ^ 2 :=
            (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hCX4_le
              (mul_nonneg hP₀0.le (sq_nonneg (epsStar * Δ₀)))).trans (le_of_eq (by ring)))
          exact (hprod.trans hstep).trans hB2_ge
    have hres := x2Norm_weighted_compact_le (show (0 : ℝ) ≤ Xc + 1 by linarith only [hXc5]) hB_nn hsupp hpt hint
    have hsqrt_le : √(Xc + 1) ≤ CX := by
      have h1' : Xc + 1 ≤ CX ^ 2 := by nlinarith only [hCX_eq, hXc5]
      exact (Real.sqrt_le_sqrt h1').trans (by rw [Real.sqrt_sq (by linarith only [hCX_ge7])])
    have hcoef : 25 * CX ^ 3 * (1 + Np_a) ^ 4 ≤ Nout_a := by
      rw [hNout_eq]; exact hNm_g1.trans (le_mul_of_one_le_right hNm_nn hN0_ge1)
    have hfin : √(Xc + 1) * B ≤ Nout_a * epsStar * √P₀ * Δ₀ := by
      have h1' := mul_le_mul_of_nonneg_right hsqrt_le hB_nn
      have h2' : CX * B = (25 * CX ^ 3 * (1 + Np_a) ^ 4) * (epsStar * √P₀ * Δ₀) := by unfold B; ring
      rw [h2'] at h1'
      exact h1'.trans ((mul_le_mul_of_nonneg_right hcoef
        (show (0 : ℝ) ≤ epsStar * √P₀ * Δ₀ by positivity)).trans (le_of_eq (by ring)))
    exact hres.trans hfin
  exact ⟨hPart_g1, hPart_g2⟩

lemma adm_gauss_g3_part
    {ν Xc K Kf Kbig CbigK CX a₀ P₀ μ₀ Δ₀ Np_a N0_a Nm_a Nout_a Nsc_a Naux_a S0_sum
      α0 α1 α2 α3 θ0 θ1 θ2 θ3 cs0 cs1 cs2 cs3 : ℝ}
    {z1 z2 sumU f0 d0 u0 u1 u2 u3 : ℝ → ℝ}
    (hν0 : 0 < ν) (hXc5 : 5 < Xc) (hCX_eq : CX = Xc + 2) (hCX_ge7 : 7 ≤ CX)
    (ha₀0 : 0 < a₀) (hP₀0 : 0 < P₀) (hP₀1 : 1 < P₀)
    (hNp_pos : 0 < Np_a) (hNsc_nn : 0 ≤ Nsc_a) (hNaux_nn : 0 ≤ Naux_a)
    (hN0_nn : 0 ≤ N0_a) (hΔ₀_pos : 0 < Δ₀)
    (hKbig_pos : 0 < Kbig) (hK_le_Kbig : K ≤ Kbig)
    (hxc_Cbig_ge12 : 1 / 2 ≤ cutPoint (-CbigK) P₀)
    (hxc_Cbig_le_xcbig : cutPoint (-CbigK) P₀ ≤ cutPoint (-Kbig) P₀)
    (hxc_big_le_xc : cutPoint (-Kbig) P₀ ≤ cutPoint (-K) P₀)
    (hxc_lt1 : cutPoint (-K) P₀ < 1)
    (hηe_lt_Z₀ : 2 * Kf * Real.log P₀ + 1 < K * Real.log P₀)
    (hS0_eq : S0_sum = |α0| * cs0 + |α1| * cs1 + |α2| * cs2 + |α3| * cs3)
    (hS0_nn : 0 ≤ S0_sum) (hS0_le_8N : S0_sum ≤ 8 * N0_a * Δ₀)
    (hNout_eq : Nout_a = Nm_a * N0_a)
    (hNm_g3 : 64 * CX ^ 4 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) ≤ Nm_a)
    (hsc0 : θ0 ≤ cs0) (hsc1 : θ1 ≤ cs1) (hsc2 : θ2 ≤ cs2) (hsc3 : θ3 ≤ cs3)
    (hcs0_nn : 0 ≤ cs0) (hcs1_nn : 0 ≤ cs1) (hcs2_nn : 0 ≤ cs2) (hcs3_nn : 0 ≤ cs3)
    (hmu_div_gwNu1 : μ₀ / gwNu a₀ ν 1 ≤ (1 + Np_a) ^ 3)
    (hz1_fn : z1 = (kappa1Cutoff Xc * fun t => kappa2Cutoff (Kf * Real.log P₀) (innerC0 + P₀ * (t - 1))) * sumU)
    (hsumU_eq : ∀ x, sumU x = α0 * u0 x + α1 * u1 x + α2 * u2 x + α3 * u3 x)
    (hdiff_z1 : Differentiable ℝ z1) (hcont_z1 : Continuous z1) (hcont_z2 : Continuous z2)
    (hsupp : ∀ x ≥ Xc + 1, z1 x = 0 ∧ z2 x = 0)
    (hAux_fnn : ∀ x ≥ 0, 0 ≤ f0 x)
    (hf_le_P : ∀ x ∈ Icc 0 (cutPoint (-CbigK) P₀), f0 x ≤ P₀)
    (hu_cold : ∀ x ∈ Icc 0 (cutPoint (-CbigK) P₀),
      |u0 x| ≤ θ0 * f0 x ∧ |u1 x| ≤ θ1 * f0 x ∧ |u2 x| ≤ θ2 * f0 x ∧ |u3 x| ≤ θ3 * f0 x)
    (hSum_strip : ∀ x ≥ 0, |etaCoord P₀ x| ≤ Kbig * Real.log P₀ →
      |sumU x| + 0 ≤ S0_sum)
    (hZu_zero_ηe : ∀ x ≥ 0, 2 * Kf * Real.log P₀ + 1 ≤ etaCoord P₀ x → z1 x = 0)
    (hCold_S0 : ∀ x ∈ Icc 0 (cutPoint (-K) P₀),
      |z2 x| ≤ S0_sum * (1 + d0 x) ∧ gwNu a₀ ν x * |deriv z1 x| ≤ 3 * (1 + Np_a) ^ 3 * S0_sum * μ₀ * P₀)
    (hStrip_val : ∀ x ≥ 0, |etaCoord P₀ x| ≤ K * Real.log P₀ → |z1 x| + |z2 x| ≤ S0_sum)
    (hHot_val : ∀ x ≥ cutPoint K P₀, |z2 x| ≤ CX ^ 3 * S0_sum)
    (hd0_bd : ∀ x ∈ Icc 0 (Xc + 1), 1 + d0 x ≤ (1 + Nsc_a + Naux_a) * P₀) :
    x2Norm a₀ z1 z2 ≤ Nout_a * P₀ * Δ₀ := by
  let Bz := 4 * CX ^ 3 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) * P₀ * S0_sum
  have h1_sc : 1 ≤ 1 + Nsc_a + Naux_a := by linarith only [hNsc_nn, hNaux_nn]
  have hBz_nn : 0 ≤ Bz := by unfold Bz; positivity
  have hpt : ∀ x ∈ Ioc 0 (Xc + 1), |z1 x| ≤ Bz ∧ |z2 x| ≤ Bz := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have h1_CX3 : 1 ≤ CX ^ 3 := one_le_pow₀ (by linarith only [hCX_ge7])
    have h1_Np6 : 1 ≤ (1 + Np_a) ^ 6 := one_le_pow₀ (by linarith only [hNp_pos])
    have hS0_le_Bz : S0_sum ≤ Bz := by
      unfold Bz
      have h1' : 1 ≤ 4 * CX ^ 3 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) * P₀ := by
        have h1p := one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1_CX3 h1_Np6) h1_sc) hP₀1.le
        have e : 4 * (CX ^ 3 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) * P₀) =
            4 * CX ^ 3 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) * P₀ := by ring
        linarith only [h1p, e]
      exact le_mul_of_one_le_left hS0_nn h1'
    have hz1_le_sumU : ∀ t, |z1 t| ≤ |sumU t| := fun t => by
      have hκ1_bd := abs_le_one_of_Icc ((isKappa1_kappa1Cutoff Xc).2.1 t)
      have hκ2_bd := abs_le_one_of_Icc ((isKappa2_kappa2Cutoff (Kf * Real.log P₀)).2.1 (innerC0 + P₀ * (t - 1)))
      rw [hz1_fn]; simp only [Pi.mul_apply, abs_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hκ1_bd hκ2_bd (abs_nonneg _) zero_le_one) (abs_nonneg _)).trans (by ring_nf; rfl)
    have hz1_le : |z1 x| ≤ Bz := by
      rcases le_total x (cutPoint (-CbigK) P₀) with h1 | h2
      · have hf_le := hf_le_P x ⟨hx0, h1⟩
        have hf_nn := hAux_fnn x hx0
        have hu := hu_cold x ⟨hx0, h1⟩
        have htriU : |sumU x| ≤ |α0| * |u0 x| + |α1| * |u1 x| + |α2| * |u2 x| + |α3| * |u3 x| := by
          rw [hsumU_eq x]; exact abs_sum4_le _ _ _ _ _ _ _ _
        have m0 := mul_le_mul_of_nonneg_left (hu.1.trans (mul_le_mul hsc0 hf_le hf_nn hcs0_nn)) (abs_nonneg α0)
        have m1 := mul_le_mul_of_nonneg_left (hu.2.1.trans (mul_le_mul hsc1 hf_le hf_nn hcs1_nn)) (abs_nonneg α1)
        have m2 := mul_le_mul_of_nonneg_left (hu.2.2.1.trans (mul_le_mul hsc2 hf_le hf_nn hcs2_nn)) (abs_nonneg α2)
        have m3 := mul_le_mul_of_nonneg_left (hu.2.2.2.trans (mul_le_mul hsc3 hf_le hf_nn hcs3_nn)) (abs_nonneg α3)
        have h1' : |z1 x| ≤ P₀ * S0_sum :=
          ((hz1_le_sumU x).trans htriU).trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans
            (le_of_eq (by rw [hS0_eq]; ring)))
        exact h1'.trans (by
          unfold Bz
          have hfac : 1 ≤ 4 * CX ^ 3 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) := by
            have h1p := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1_CX3 h1_Np6) h1_sc
            linarith only [h1p]
          exact (le_mul_of_one_le_left (mul_nonneg hP₀0.le hS0_nn) hfac).trans (le_of_eq (by ring)))
      · rcases le_total x (cutPoint (-Kbig) P₀) with h3 | h4
        · have hη_big : |etaCoord P₀ (cutPoint (-Kbig) P₀)| ≤ Kbig * Real.log P₀ := by
            rw [etaCoord_cutPoint hP₀0, neg_mul, abs_neg,
              abs_of_nonneg (mul_nonneg hKbig_pos.le (Real.log_nonneg hP₀1.le))]
          have hz_end : |z1 (cutPoint (-Kbig) P₀)| ≤ S0_sum := by
            have hst := hSum_strip (cutPoint (-Kbig) P₀) (by linarith only [hxc_Cbig_ge12, hxc_Cbig_le_xcbig]) hη_big
            exact (hz1_le_sumU _).trans (by linarith only [hst])
          have hdiff_bd : |z1 (cutPoint (-Kbig) P₀) - z1 x| ≤ 3 * (1 + Np_a) ^ 6 * P₀ * S0_sum := by
            rcases eq_or_lt_of_le h3 with rfl | hlt
            · simp; positivity
            · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope z1 hlt
                hcont_z1.continuousOn (fun t _ => (hdiff_z1 t).differentiableWithinAt)
              have hc_cold : c ∈ Icc 0 (cutPoint (-K) P₀) :=
                ⟨by linarith only [hx0, hc_mem.1], by linarith only [hc_mem.2, hxc_big_le_xc]⟩
              have hC_c := (hCold_S0 c hc_cold).2
              have hgwNu_ge : gwNu a₀ ν 1 ≤ gwNu a₀ ν c := by
                unfold gwNu; apply Real.exp_le_exp.mpr
                have hsq : c ^ 2 ≤ 1 ^ 2 := by nlinarith only [hc_cold.1, hc_cold.2, hxc_lt1]
                have hpos : 0 ≤ a₀ / ν / 2 := by positivity
                have e1 : -(a₀ / ν * 1 ^ 2) / 2 = -(a₀ / ν / 2 * 1 ^ 2) := by ring
                have e2 : -(a₀ / ν * c ^ 2) / 2 = -(a₀ / ν / 2 * c ^ 2) := by ring
                rw [e1, e2]; nlinarith only [hsq, hpos]
              have hdc_le : |deriv z1 c| ≤ 3 * (1 + Np_a) ^ 6 * P₀ * S0_sum := by
                have h1' : |deriv z1 c| ≤ (μ₀ / gwNu a₀ ν 1) * (3 * (1 + Np_a) ^ 3 * S0_sum * P₀) := by
                  rw [show (μ₀ / gwNu a₀ ν 1) * (3 * (1 + Np_a) ^ 3 * S0_sum * P₀) =
                      (3 * (1 + Np_a) ^ 3 * S0_sum * μ₀ * P₀) / gwNu a₀ ν 1 by ring,
                    le_div_iff₀ (gwNu_pos a₀ ν 1)]
                  exact (mul_le_mul_of_nonneg_left hgwNu_ge (abs_nonneg _)).trans ((le_of_eq (by ring)).trans hC_c)
                have h2' := mul_le_mul_of_nonneg_right hmu_div_gwNu1
                  (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * (1 + Np_a) ^ 3) hS0_nn) hP₀0.le)
                exact h1'.trans (h2'.trans (le_of_eq (by ring)))
              have hsub : z1 (cutPoint (-Kbig) P₀) - z1 x = deriv z1 c * (cutPoint (-Kbig) P₀ - x) := by
                rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
              have hlen : cutPoint (-Kbig) P₀ - x ≤ 1 := by linarith only [h2, hxc_Cbig_ge12, hxc_big_le_xc, hxc_lt1]
              rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
              exact (mul_le_of_le_one_right (abs_nonneg _) hlen).trans hdc_le
          have h1' : |z1 x| ≤ 4 * (1 + Np_a) ^ 6 * P₀ * S0_sum := by
            have htr : |z1 x| ≤ |z1 (cutPoint (-Kbig) P₀)| + |z1 (cutPoint (-Kbig) P₀) - z1 x| := by
              calc |z1 x| = |z1 (cutPoint (-Kbig) P₀) - (z1 (cutPoint (-Kbig) P₀) - z1 x)| := by congr 1; ring
                _ ≤ |z1 (cutPoint (-Kbig) P₀)| + |z1 (cutPoint (-Kbig) P₀) - z1 x| := abs_sub _ _
            have h2' : S0_sum ≤ (1 + Np_a) ^ 6 * P₀ * S0_sum :=
              le_mul_of_one_le_left hS0_nn (one_le_mul_of_one_le_of_one_le h1_Np6 hP₀1.le)
            linarith only [htr, hz_end, h2', hdiff_bd]
          exact h1'.trans (by
            unfold Bz
            have hfac := one_le_mul_of_one_le_of_one_le h1_CX3 h1_sc
            exact (le_mul_of_one_le_left
              (show (0 : ℝ) ≤ 4 * (1 + Np_a) ^ 6 * P₀ * S0_sum by positivity) hfac).trans
              (le_of_eq (by ring)))
        · rcases le_total x (cutPoint K P₀) with h5 | h6
          · have hη_big : |etaCoord P₀ x| ≤ Kbig * Real.log P₀ := by
              refine abs_le.mpr ⟨?_, ?_⟩
              · have h1' := etaCoord_mono hP₀0.le h4; rwa [etaCoord_cutPoint hP₀0, neg_mul] at h1'
              · have h1' := etaCoord_mono hP₀0.le h5
                rw [etaCoord_cutPoint hP₀0] at h1'
                exact h1'.trans (mul_le_mul_of_nonneg_right hK_le_Kbig (Real.log_nonneg hP₀1.le))
            have hst := hSum_strip x hx0 hη_big
            exact ((hz1_le_sumU x).trans (by linarith only [hst])).trans hS0_le_Bz
          · have hη_ge : 2 * Kf * Real.log P₀ + 1 ≤ etaCoord P₀ x := by
              have h1' := etaCoord_mono hP₀0.le h6
              rw [etaCoord_cutPoint hP₀0] at h1'; linarith only [h1', hηe_lt_Z₀]
            rw [hZu_zero_ηe x hx0 hη_ge, abs_zero]; exact hBz_nn
    have hz2_le : |z2 x| ≤ Bz := by
      rcases le_total x (cutPoint (-K) P₀) with h1 | h2
      · have h1' := (hCold_S0 x ⟨hx0, h1⟩).1.trans (mul_le_mul_of_nonneg_left (hd0_bd x ⟨hx0, hx.2⟩) hS0_nn)
        exact h1'.trans (by
          unfold Bz
          have hfac : 1 ≤ 4 * CX ^ 3 * (1 + Np_a) ^ 6 := by
            have h1p := one_le_mul_of_one_le_of_one_le h1_CX3 h1_Np6; linarith only [h1p]
          have hnn : 0 ≤ (1 + Nsc_a + Naux_a) * P₀ * S0_sum :=
            mul_nonneg (mul_nonneg (by linarith only [h1_sc]) hP₀0.le) hS0_nn
          exact ((le_of_eq (by ring)).trans (le_mul_of_one_le_left hnn hfac)).trans (le_of_eq (by ring)))
      · rcases le_total x (cutPoint K P₀) with h3 | h4
        · have hη : |etaCoord P₀ x| ≤ K * Real.log P₀ := by
            refine abs_le.mpr ⟨?_, ?_⟩
            · have h1' := etaCoord_mono hP₀0.le h2; rwa [etaCoord_cutPoint hP₀0, neg_mul] at h1'
            · have h1' := etaCoord_mono hP₀0.le h3; rwa [etaCoord_cutPoint hP₀0] at h1'
          exact (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hStrip_val x hx0 hη)).trans hS0_le_Bz
        · exact (hHot_val x h4).trans (by
            unfold Bz
            have hfac : 1 ≤ 4 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) * P₀ := by
              have h1p := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1_Np6 h1_sc) hP₀1.le
              linarith only [h1p]
            exact (le_mul_of_one_le_left (mul_nonneg (by positivity : (0 : ℝ) ≤ CX ^ 3) hS0_nn) hfac).trans
              (le_of_eq (by ring)))
    exact ⟨hz1_le, hz2_le⟩
  have hint : IntegrableOn (fun x => (z1 x ^ 2 + z2 x ^ 2) * gw a₀ x) (Ioc 0 (Xc + 1)) := by
    have hcont : Continuous (fun x => (z1 x ^ 2 + z2 x ^ 2) * gw a₀ x) := by
      unfold gw
      exact ((hcont_z1.pow 2).add (hcont_z2.pow 2)).mul
        (Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 2))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpt_w : ∀ x ∈ Ioc 0 (Xc + 1), (z1 x ^ 2 + z2 x ^ 2) * gw a₀ x ≤ (√2 * Bz) ^ 2 := by
    intro x hx
    have h1' := hpt x hx
    have hsq1 : z1 x ^ 2 ≤ Bz ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1'.1 2
    have hsq2 : z2 x ^ 2 ≤ Bz ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1'.2 2
    have hgw1 : gw a₀ x ≤ 1 := by
      unfold gw
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ha₀0.le (sq_nonneg x))) zero_le_two)
    have hsq_eq : (√2 * Bz) ^ 2 = 2 * Bz ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq_eq]
    exact (mul_le_of_le_one_right (add_nonneg (sq_nonneg _) (sq_nonneg _)) hgw1).trans (by linarith only [hsq1, hsq2])
  have hres := x2Norm_weighted_compact_le (show (0 : ℝ) ≤ Xc + 1 by linarith only [hXc5])
    (mul_nonneg (Real.sqrt_nonneg 2) hBz_nn) hsupp hpt_w hint
  have hsqrt_le : √(Xc + 1) * √2 ≤ 2 * CX := by
    rw [← Real.sqrt_mul (by linarith only [hXc5])]
    have h1' : (Xc + 1) * 2 ≤ (2 * CX) ^ 2 := by nlinarith only [hCX_eq, hXc5]
    exact (Real.sqrt_le_sqrt h1').trans (by rw [Real.sqrt_sq (by linarith only [hCX_ge7])])
  have hBz_le : 2 * CX * Bz ≤ Nout_a * P₀ * Δ₀ := by
    have h1' : Bz ≤ 4 * CX ^ 3 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) * P₀ * (8 * N0_a * Δ₀) := by
      unfold Bz
      exact mul_le_mul_of_nonneg_left hS0_le_8N (by positivity)
    have h2' := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ 2 * CX by linarith only [hCX_ge7])
    have e : 2 * CX * (4 * CX ^ 3 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a) * P₀ * (8 * N0_a * Δ₀)) =
        (64 * CX ^ 4 * (1 + Np_a) ^ 6 * (1 + Nsc_a + Naux_a)) * (N0_a * P₀ * Δ₀) := by ring
    rw [e] at h2'
    rw [hNout_eq]
    exact h2'.trans ((mul_le_mul_of_nonneg_right hNm_g3
      (show (0 : ℝ) ≤ N0_a * P₀ * Δ₀ by positivity)).trans (le_of_eq (by ring)))
  exact hres.trans (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hsqrt_le hBz_nn).trans hBz_le)

end ThermoBlowup.Dyn.Final.F.AdmHelpers
