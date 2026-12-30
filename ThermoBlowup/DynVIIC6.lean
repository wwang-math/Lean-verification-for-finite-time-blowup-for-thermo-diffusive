/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 6): Proof of `rc9:admissible` (#68)

* `rc9_admissible_of` (`#68`, paper line 29826 — consumed by `theoremA_of_partVII'`): proves
  `rc9_admissible_statement'` chaining `rc9_layer_proved'` (`DynVIIC2`), `rc9_Qfree_of`,
  `rc9_frames_of`, `rc9_amp_of` (`DynVIIC3`), `rc9_fast_of`, `rc9_relfour_of` (`DynVIIC4`),
  `coldtrajv5_scalarcut_statement'`, `hottempv5_initialdata_statement'`, `uc8_fastcol_statement'`,
  `uc8_familylemma_statement'`, `RC9Frames.{fuel_positivity_margin, temperature_positivity,
  layer_decay_one}`, `TubeChains.tube_h_bound`, `isKappa1_kappa1Cutoff`, `isKappa2_kappa2Cutoff`,
  and literal `Need.AdmissibleInputs`.
-/
import ThermoBlowup.DynVIIC5

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIC

/-! ### 68. Theorem `rc9:admissible` (paper line 29826 — consumed by `theoremA_of_partVII'`) -/

namespace Need

/-- Literal Parts III–IV profile & smoothness inputs for **Theorem `rc9:admissible` (#68)**
(paper lines 29826–29910):
1. Standing `(H1)–(H9)` profile bounds at any fixed cut `K` once `β` is large, together with
   `0 ≤ profF ν β x` for all `x ≥ 0`, `S.eig .frame2 ≥ a + μ`,
   `frameVarpi (S.eig .frame1) Np ≤ P^{ω₀/2}`, `|S.pinCoeff .amp| ≤ N(a)/P`,
   and `|y₀.yh ν x| ≤ N(a) * P` on `[0, C.Xc + 1]` for `|h₀| ≤ 1`.
2. Smoothness (`ContDiff ℝ ∞`) of `familyF0` and `familyT0` in `X` and joint continuity of
   `(α, X) ↦ iteratedDeriv k (familyF0/T0 α) X` on `box × [-(2R+1), 2R+1]` for every `k : ℕ`,
   together with `ContDiff ℝ 1` of `S₀.chiU i`, `S₀.chiV i` (`i ∈ selectedModes`) and existence of
   a smooth hot flattening `ell` (`IsHotFlattening C.R ell`) to invoke `hottempv5_initialdata_statement'`. -/
def AdmissibleInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  (∃ ell : ℝ → ℝ, IsHotFlattening C.R ell) ∧
  ∃ (Np : PosPoly) (ch Cf cf ηh : ℝ) (Naux : PosPoly),
    0 < ch ∧ 0 < Cf ∧ 0 < cf ∧
    (∀ Cbig : CutsData, ∃ βH : ℝ, βmin ≤ βH ∧
      ∀ β ≥ βH, ProfileHypH1_H9 ν β Cbig Np ch Cf cf ηh) ∧
    (∃ βaux : ℝ, βmin ≤ βaux ∧
      ∀ β₀ (hβ₀ : βmin ≤ β₀), βaux ≤ β₀ →
        let a₀ := refA ν β₀; let P₀ := refP ν β₀
        let S₀ := PF.five β₀ hβ₀
        (∀ x ≥ 0, 0 ≤ profF ν β₀ x) ∧
        a₀ + refMu ν β₀ ≤ S₀.eig .frame2 ∧
        frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ P₀ ^ (omega0 ρ / 2) ∧
        |S₀.pinCoeff .amp| ≤ Naux.eval a₀ / P₀ ∧
        (∀ i ∈ selectedModes,
          ContDiff ℝ 1 (S₀.chiU i) ∧ ContDiff ℝ 1 (S₀.chiV i)) ∧
        (∀ K₀ ∈ Icc C.Kminus C.Kplus, ∀ h₀ : ℝ, |h₀| ≤ 1 →
          ∀ x ∈ Icc 0 (C.Xc + 1),
            |(ChartState.mk β₀ K₀ h₀ 0 0).yh ν x| ≤ Naux.eval a₀ * P₀) ∧
        (∀ (M₀ Pf Pamp : PosPoly) (K₀ : ℝ),
          1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          let box : Set (Fin 4 → ℝ) := {α | InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α}
          (∀ α ∈ box,
            ContDiff ℝ ∞ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) ∧
            ContDiff ℝ ∞ (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)) ∧
          ∀ k : ℕ,
            ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
              iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
              (box ×ˢ Icc (-(2 * C.R + 1)) (2 * C.R + 1)) ∧
            ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
              iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
              (box ×ˢ Icc (-(2 * C.R + 1)) (2 * C.R + 1))))

end Need

private lemma abs_sum4_le (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3| ≤
      |a0| * |b0| + |a1| * |b1| + |a2| * |b2| + |a3| * |b3| := by
  calc |a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3|
      ≤ |a0 * b0 + a1 * b1 + a2 * b2| + |a3 * b3| := abs_add_le _ _
    _ ≤ |a0 * b0 + a1 * b1| + |a2 * b2| + |a3 * b3| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |a0 * b0| + |a1 * b1| + |a2 * b2| + |a3 * b3| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ = |a0| * |b0| + |a1| * |b1| + |a2| * |b2| + |a3| * |b3| := by simp only [abs_mul]

private lemma abs_le_one_of_Icc {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : |t| ≤ 1 :=
  abs_le.mpr ⟨by linarith only [h.1], h.2⟩

private lemma etaCoord_mono {P x y : ℝ} (hP : 0 ≤ P) (hxy : x ≤ y) :
    etaCoord P x ≤ etaCoord P y := by
  unfold etaCoord
  have h1 := mul_le_mul_of_nonneg_left (show x - 1 ≤ y - 1 by linarith only [hxy]) hP
  linarith only [h1]

private structure NmultBounds (CX Cst Np Nlay Naux Nfc Nrel Nsc Nm : ℝ) : Prop where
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

private lemma nmult_scale_bounds {CX Cst Np Nlay Naux Nfc Nrel Nsc Nm : ℝ}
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

private lemma n0_scale_bounds {Np Nfr Nfa Namp N0 : ℝ}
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

private lemma adm_cold_part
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

private lemma adm_strip_part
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

private lemma adm_hot_part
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

private lemma adm_sign_cap_part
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

private lemma adm_gauss_g12_part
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

private lemma adm_gauss_g3_part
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

set_option maxHeartbeats 3200000 in
/-- Helper: **Theorem `rc9:admissible` (#68)** given within-track `rc9_layer`, `rc9_Qfree`,
`rc9_frames`, `rc9_fast`, `rc9_amp`, `rc9_relfour`, cross-track `coldtrajv5:scalarcut`,
`hottempv5:initialdata`, `uc8:fastcol`, `uc8:familylemma`, and `Need.AdmissibleInputs`. -/
theorem rc9_admissible_of_cols {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hQfree : rc9_Qfree_statement' PF)
    (hFrames : rc9_frames_statement' PF)
    (hFast : rc9_fast_statement' PF)
    (hAmp : ∀ C' : CutsData, rc9_amp_statement' PF C')
    (hRel : rc9_relfour_statement' PF)
    (hScalarCut : coldtrajv5_scalarcut_statement' ν ρ C.Kminus C.Kplus)
    (hInitData : hottempv5_initialdata_statement' ν ρ C.Kminus C.Kplus C.R χ)
    (hFastCol : uc8_fastcol_statement' PF)
    (hFamLemma : uc8_familylemma_statement' PF ρ C χ)
    (hIn : Need.AdmissibleInputs PF ρ C χ) :
    rc9_admissible_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  have hν0 : 0 < ν := by linarith
  have hν_ge23 : 2 / 3 ≤ ν := hν1.le
  have hν_ge12 : 1 / 2 ≤ ν := by linarith
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν_ge12, hν2.le⟩
  have hρR : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp_gt1 : 1 < pExp ρ := by
    unfold pExp; rw [one_lt_div (by linarith : (0 : ℝ) < (ρ : ℝ) - 1)]; linarith
  have hω₀_pos : 0 < omega0 ρ := by unfold omega0; linarith
  -- Extract inputs from `Need.AdmissibleInputs` and all within-/cross-track statements
  obtain ⟨⟨ell, hell⟩, Np, ch, Cf, cf, ηh, Naux, hch, hCf, hcf, hProfAll, ⟨βaux, hβaux_min, hAux⟩⟩ :=
    hIn hν1 hν2 hρ hpL hχ
  obtain ⟨Mstar, _hMstar, hQfM⟩ := hQfree hν_ge23 hν2 Np ch Cf cf ηh hch hCf hcf
  obtain ⟨Kstar_fr, _hKfr, hFrK⟩ := hFrames hν_ge23 hν2 Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨c₂, hc₂_pos, hFast_c⟩ := hFast hν_ge23 hν2
  obtain ⟨Kstar_fa, _hKfa, hFaK⟩ := hFast_c Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨Kf_fc, Kstar_fc, _hKf_fc, _hKstar_fc, hFcC⟩ :=
    hFastCol hν_ge23 hν2 Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  set Ke : ℝ := 2 * C.Kf + 1
  have hKe_pos : 0 < Ke := by unfold Ke; linarith [C.hKf]
  obtain ⟨Kstar_rel, _hKrel, hRelK⟩ := hRel hν_ge23 hν2 Np ch Cf cf ηh Ke hch hCf hcf hKe_pos
  obtain ⟨Nb_fam, Ninit, βfam, hβfam_min, hFam⟩ := hFamLemma hν1 hν2 hρ hpL hχ M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨_N2_lay, _Ne_lay, Nlay, _Clay, βlay, hN2_lay_ge2, _hNe_lay, _hClay, _hβlay, hLay⟩ :=
    rc9_layer_proved' ν C hν_ge12 hν2
  clear _hNe_lay _hClay _hβlay
  obtain ⟨Cst, hCst_pos, hCst⟩ := exists_smoothTransition_deriv_bound
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- Choose a single `Cbig` dominating `C.K`, `Kstar_fr`, `Kstar_fa`, `Kstar_fc`, `Kstar_rel`, `4 * Ke`
  set Kin_b : ℝ := max 146 Kf_fc
  set M_b : ℝ := max (max 149 Mstar) (Kin_b + 3)
  have hMb_ge : max 149 (Kin_b + 3) ≤ M_b :=
    max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  set Kbig : ℝ := max
    (max (max Kstar_fr Kstar_fa) (max (max Kstar_fc Kstar_rel) (max (4 * Ke) (C.K + 2))))
    (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) + 2
  have hKbig_K : max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1) ≤ Kbig + 2 := by
    have h1 := le_max_right
      (max (max Kstar_fr Kstar_fa) (max (max Kstar_fc Kstar_rel) (max (4 * Ke) (C.K + 2))))
      (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1))
    unfold Kbig; linarith
  let Cbig : CutsData := cutsDataWithKKinM (Kbig + 2) Kin_b M_b (le_max_left _ _) hMb_ge hKbig_K
  set M_in1 := max Kstar_fr Kstar_fa
  set M_in2 := max (max Kstar_fc Kstar_rel) (max (4 * Ke) (C.K + 2))
  have hKbig_M1 : M_in1 ≤ Kbig := by
    have h1 : M_in1 ≤ max M_in1 M_in2 := le_max_left _ _
    have h2 : max M_in1 M_in2 ≤
        max (max M_in1 M_in2) (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) :=
      le_max_left _ _
    change _ ≤ max (max M_in1 M_in2) _ + 2
    linarith only [h1, h2]
  have hKbig_M2 : M_in2 ≤ Kbig := by
    have h1 : M_in2 ≤ max M_in1 M_in2 := le_max_right _ _
    have h2 : max M_in1 M_in2 ≤
        max (max M_in1 M_in2) (max (8 * (Kin_b + |innerC0| + 1) + 2) (4 * (M_b + 1) + 3 * |innerC0| + 1)) :=
      le_max_left _ _
    change _ ≤ max (max M_in1 M_in2) _ + 2
    linarith only [h1, h2]
  have hK_le_Kbig : C.K ≤ Kbig := by
    have h1 : C.K + 2 ≤ max (4 * Ke) (C.K + 2) := le_max_right _ _
    have h2 : max (4 * Ke) (C.K + 2) ≤ M_in2 := le_max_right _ _
    linarith only [h1, h2, hKbig_M2]
  have hKbig_pos : 0 < Kbig := by linarith only [hK_le_Kbig, C.hK_ge_Kf, C.hKf]
  obtain ⟨βH, hβH_min, hProf⟩ := hProfAll Cbig
  obtain ⟨_Nqf, βqf, hβqf_min, hQf⟩ :=
    hQfM Cbig (by rw [cutsDataWithKKinM_M]; exact (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Nfc, βfc, hβfc_min, hFc⟩ :=
    hFcC Cbig (by rw [cutsDataWithKKinM_H]) (by rw [cutsDataWithKKinM_Kin]; exact le_max_right _ _)
      (by
        rw [cutsDataWithKKinM_K]
        have h1 : Kstar_fc ≤ max Kstar_fc Kstar_rel := le_max_left _ _
        have h2 : max Kstar_fc Kstar_rel ≤ M_in2 := le_max_left _ _
        linarith only [h1, h2, hKbig_M2])
  obtain ⟨Nfr, βfr, hβfr_min, hFr⟩ := hFrK Cbig Kbig (by rw [cutsDataWithKKinM_H])
    (by
      have h1 : Kstar_fr ≤ M_in1 := le_max_left _ _
      linarith only [h1, hKbig_M1])
    (by rw [cutsDataWithKKinM_K]; linarith)
  obtain ⟨Nfa, βfa, hβfa_min, hFa⟩ := hFaK Cbig Kbig (by rw [cutsDataWithKKinM_H])
    (by
      have h1 : Kstar_fa ≤ M_in1 := le_max_right _ _
      linarith only [h1, hKbig_M1])
    (by rw [cutsDataWithKKinM_K]; linarith)
  obtain ⟨Namp, βamp, hβamp_min, hAmp'⟩ := hAmp Cbig (by linarith) hν2
  obtain ⟨η₀_rel, Nrel, βrel, hη₀_nn, hβrel_min, hRel'⟩ := hRelK Cbig (by
    rw [cutsDataWithKKinM_K]
    refine max_le ?_ ?_
    · have h1 : 4 * Ke ≤ max (4 * Ke) (C.K + 2) := le_max_left _ _
      have h2 : max (4 * Ke) (C.K + 2) ≤ M_in2 := le_max_right _ _
      linarith only [h1, h2, hKbig_M2]
    · have h1 : Kstar_rel ≤ max Kstar_fc Kstar_rel := le_max_right _ _
      have h2 : max Kstar_fc Kstar_rel ≤ M_in2 := le_max_left _ _
      linarith only [h1, h2, hKbig_M2])
  -- Base initial data & scalar cut (with phase bound `|h₀| ≤ Nh(a₀) Δ₀`)
  obtain ⟨Nh_b0, hNh_b0_all⟩ : ∃ Nh_b0 : PosPoly, ∀ x, Nh_b0.eval x = 4 * Naux.eval x + 2 :=
    ⟨((PosPoly.const 4 (by norm_num)).mul Naux).add (PosPoly.const 2 (by norm_num)), fun x => by
      simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]⟩
  obtain ⟨_N0_sc, βsc, _hβsc1, hSc_main, _hSc_rest⟩ :=
    hScalarCut hν_ge12 hν2 hρ hpL C.hKminus_pos C.hKmp M₀ Nh_b0 C.R 2 C.hR_pos (by norm_num)
  clear _hSc_rest
  obtain ⟨Cbd_base, βinit, hCbd_base_pos, _hβinit1, hInit_main⟩ :=
    hInitData hν_ge12 hν2 hρ hpL C.hKminus_pos C.hKmp C.hR_pos hχ M₀ Nh_b0
      (PosPoly.const 1 one_pos) C.Kh 1 (lt_trans (by linarith [C.hKf]) C.hKh) le_rfl
  -- Output `Cbd`, `N0_scale`, and opaque polynomial `Nout`!
  set CX : ℝ := C.Xc + 2
  have hCX_ge7 : 7 ≤ CX := by unfold CX; linarith [C.five_lt_Xc]
  obtain ⟨N0_scale, hN0_scale_all⟩ : ∃ N0_scale : PosPoly, ∀ x,
      N0_scale.eval x =
        21 * (1 + Np.eval x) * (1 + Nfr.eval x + Nfa.eval x + Namp.eval x) := by
    let p1 := (PosPoly.const 21 (by norm_num)).mul ((PosPoly.const 1 one_pos).add Np)
    let p2 := (((PosPoly.const 1 one_pos).add Nfr).add Nfa).add Namp
    exact ⟨p1.mul p2, fun x => by
      simp only [p1, p2, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]⟩
  obtain ⟨Nmult, hNmult_all⟩ : ∃ Nmult : PosPoly, ∀ x,
      Nmult.eval x =
        256 * CX ^ 6 * (Cst + 2) * (1 + Np.eval x) ^ 6 *
          (1 + Nlay.eval x + Naux.eval x + Nfc.eval x + Nrel.eval x + _N0_sc.eval x) := by
    let pC := PosPoly.const (256 * CX ^ 6 * (Cst + 2)) (by positivity)
    let pNp6 := ((PosPoly.const 1 one_pos).add Np).pow 6
    let pS := (((((PosPoly.const 1 one_pos).add Nlay).add Naux).add Nfc).add Nrel).add _N0_sc
    exact ⟨pC.mul (pNp6.mul pS), fun x => by
      simp only [pC, pNp6, pS, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_add, PosPoly.eval_const]; ring⟩
  obtain ⟨Nout, hNout_all⟩ : ∃ Nout : PosPoly, ∀ x,
      Nout.eval x = Nmult.eval x * N0_scale.eval x :=
    ⟨Nmult.mul N0_scale, fun x => by simp only [PosPoly.eval_mul]⟩
  -- Opaque polynomial `Ndom` dominating `Nout`, `M₀`, `Np` for asymptotic thresholds
  obtain ⟨Ndom, hNdom_all⟩ : ∃ Ndom : PosPoly, ∀ x,
      Ndom.eval x = (1 + Nout.eval x) ^ 2 * (1 + M₀.eval x) ^ 2 * (1 + Np.eval x) ^ 2 := by
    let p1 := ((PosPoly.const 1 one_pos).add Nout).pow 2
    let p2 := ((PosPoly.const 1 one_pos).add M₀).pow 2
    let p3 := ((PosPoly.const 1 one_pos).add Np).pow 2
    exact ⟨p1.mul (p2.mul p3), fun x => by
      simp only [p1, p2, p3, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_add, PosPoly.eval_const]; ring⟩
  obtain ⟨A_dom, _hAdom, hA_dom⟩ := exists_poly_le_exp_half Ndom (10 ^ 4 * (1 + CX ^ 6))
  -- Decay of `Ndec(a₀) * β₀^(1 - p)` (for `|z.1| ≤ f/2`, `|2 b₀| ≤ 1/4`, and `|y_h + z.2| / q₀ ≤ Θ₀ / 2`)
  set CρK : ℝ := 1 + 2 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  have hCρK_ge1 : 1 ≤ CρK := by
    unfold CρK
    have h1 : 0 ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ :=
      Real.rpow_nonneg (mul_nonneg (by linarith) (lt_of_lt_of_le C.hKminus_pos C.hKmp).le) _
    linarith
  obtain ⟨Ndec, hNdec_all⟩ : ∃ Ndec : PosPoly, ∀ x,
      Ndec.eval x = 64 * (1 + 2 * Ke * x + η₀_rel) * CρK * Ndom.eval x := by
    let p1 := PosPoly.linear (1 + η₀_rel) (2 * Ke) (by positivity) (by positivity)
    exact ⟨(((PosPoly.const (64 * CρK) (by positivity)).mul p1).mul Ndom), fun x => by
      simp only [p1, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_const]; ring⟩
  obtain ⟨A_dec, hA_dec⟩ :=
    posPoly_mul_exp_neg_eventually_lt_one Ndec (show (0 : ℝ) < (pExp ρ - 1) / 3 by linarith)
  -- Also ensure `_N2_lay.eval a₀ ≤ exp(a₀ / 16)` so `0 ≤ xe` in `rc9_layer` (giving `P₀ ≤ Nlay * β₀`)
  obtain ⟨A_lay, hA_lay⟩ :=
    posPoly_mul_exp_neg_eventually_lt_one _N2_lay (show (0 : ℝ) < 1 / 16 by norm_num)
  set K_gap : ℝ := max (Kbig + 2 - C.K) 1
  set A_cut : ℝ := max
    (max (max A_dom A_dec) (max A_lay (max 200 (2 * Real.log 32 / omega0 ρ + 4))))
    (max (192 * (Kbig + |innerC0| + 3))
      (max (768 * K_gap + 64) (384 * (1 + c₂⁻¹))))
  set βK_cut : ℝ := (4 * (ρ : ℝ) * C.Kplus) ^ pExp ρ + 16
  -- Also ensure `β₀^(1 - p) * (4 * ρ * K_+)^p ≤ 1/2` (for `|z.2| / y₀.q ≤ y₀.Theta / 2`):
  -- since `β₀ ≥ ((4 * ρ * K_+)^p)^(1 / (p - 1))`? Easier: set `βK_cut2 = (2 * (ρ * C.Kplus)^p)^(1 / (pExp ρ - 1)) + 16`!
  set βK_pow : ℝ := (2 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ + 1) ^ (1 / (pExp ρ - 1)) + 16
  set βstar : ℝ :=
    max (max (max (max βaux βH) (max βqf βfc)) (max (max βfr βfa) (max βamp βrel)))
      (max (max (max βfam βlay) (max βsc βinit)) (max βCF (max (Real.exp A_cut) (max βK_cut βK_pow))))
  have hβstar_min : βmin ≤ βstar :=
    hβaux_min.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨2 * Cbd_base + 2, Nout, Ninit, Np, βstar, by linarith, hβstar_min,
    fun β₀ K₀ hβ₀ hβ₀s hKlo hKhi => ?_⟩
  have hβ_aux : βaux ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_H : βH ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_qf : βqf ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fc : βfc ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fr : βfr ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fa : βfa ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_amp : βamp ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_rel : βrel ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ₀s
  have hβ_fam : βfam ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_lay : βlay ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_sc : βsc ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_init : βinit ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ₀s
  have hβ_CF : βCF ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ₀s
  have hβ_Ac : Real.exp A_cut ≤ β₀ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ₀s
  have hβ_Kp : βK_pow ≤ β₀ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hβ₀s
  have CF₀ := hCF β₀ hβ_CF ν hν_mem
  have hH₀ := hProf β₀ hβ_H
  have hAux₀ := hAux β₀ hβ₀ hβ_aux
  have hQf₀ := hQf β₀ hβ₀ hβ_qf hH₀
  have hFc₀ := hFc β₀ hβ₀ hβ_fc hH₀ (hQf₀.1 .fast (by simp [unstableModes]))
  have hFr₀ := hFr β₀ hβ₀ hβ_fr hH₀
  have hFa₀ := hFa β₀ hβ₀ hβ_fa hH₀
  have hAmp₀ := hAmp' β₀ hβ₀ hβ_amp
  have hRel₀ := hRel' β₀ hβ₀ hβ_rel hH₀
  have hLay₀ := hLay β₀ hβ_lay
  have hFam₀ := hFam β₀ K₀ hβ₀ hβ_fam hKlo hKhi
  have hH_gw1 := hH₀.1.1
  have hH_Pgw1 := hH₀.1.2.1
  have hH_mu := hH₀.1.2.2.1
  have hH_mu2 := hH₀.1.2.2.2.1
  have hH_f := hH₀.1.2.2.2.2
  have hAux_fnn := hAux₀.1
  have hAux_eig2 := hAux₀.2.1
  have hAux_ϖ1 := hAux₀.2.2.1
  have hAux_ampPin := hAux₀.2.2.2.1
  have hAux_cd := hAux₀.2.2.2.2.1
  have hAux_yh := hAux₀.2.2.2.2.2.1
  have hAux_box := hAux₀.2.2.2.2.2.2 M₀ Pf Pamp K₀ hPf1 hPamp1 hKlo hKhi
  have hAux_sm := hAux_box.1
  have hAux_cont := hAux_box.2
  have hFc_pin := hFc₀.2.2.2.2.2.1
  have hbox_fam := hFam₀.2.2.2.2.2.1
  have hFr1_hot := (hFr₀ .frame1 (by simp [frameModes])).1
  have hFr1_strip := (hFr₀ .frame1 (by simp [frameModes])).2.1
  have hFr1_cold := (hFr₀ .frame1 (by simp [frameModes])).2.2
  have hFr2_hot := (hFr₀ .frame2 (by simp [frameModes])).1
  have hFr2_strip := (hFr₀ .frame2 (by simp [frameModes])).2.1
  have hFr2_cold := (hFr₀ .frame2 (by simp [frameModes])).2.2
  have hFa_cold := hFa₀.1
  have hFa_strip := hFa₀.2.1
  have hFa_hot := hFa₀.2.2
  have hAmp_cold := hAmp₀.1
  have hAmp_strip := hAmp₀.2.1
  have hAmp_hot := hAmp₀.2.2
  have hLay_U0 := hLay₀.2.1
  have hLay_f0 := hLay₀.2.2.2.2.2.1
  clear hQfree hFrames hFast hAmp hRel hScalarCut hInitData hFastCol hFamLemma hIn
    hProfAll hQfM hFcC hFrK hFaK hRelK hFast_c hCF hProf hAux hQf hFc hFr hFa hAmp' hRel' hLay hFam
    hH₀ hAux₀ hAux_box hQf₀ hFc₀ hFr₀ hFa₀ hAmp₀ hLay₀ hFam₀
    hch hCf hcf _hMstar _hKfr _hKfa _hKf_fc _hKstar_fc _hKrel hβaux_min hβfam_min hβH_min hβqf_min
    hβfc_min hβfr_min hβfa_min hβamp_min hβrel_min hβstar_min _hβsc1 _hβinit1 _hAdom
    hβ_aux hβ_H hβ_qf hβ_fc hβ_fr hβ_fa hβ_amp hβ_rel hβ_fam hβ_lay hβ_CF
    hKbig_M1 hKbig_M2 hβ₀s hK2
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set μ₀ := refMu ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  set Δb₀ := deltaFlat ρ P₀ Δ₀
  set S₀ := PF.five β₀ hβ₀
  set Z₀ := C.K * Real.log P₀
  set xc := cutPoint (-C.K) P₀
  set xZ := cutPoint C.K P₀
  set ηe := 2 * C.Kf * Real.log P₀ + 1
  set d₀ := refDepth ν β₀
  set f₀ := profF ν β₀
  set xc_big := cutPoint (-Kbig) P₀
  set xZ_big := cutPoint Kbig P₀
  have ha₀50 : 50000 ≤ a₀ := CF₀.ha
  have ha₀0 : 0 < a₀ := by linarith
  have hP₀b : 10 ^ 8 ≤ P₀ := CF₀.hPb
  have hP₀1 : 1 < P₀ := by linarith
  have hP₀0 : 0 < P₀ := by linarith
  have hμ₀0 : 0 < μ₀ := CF₀.hmu
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  have hβ₀16 : 16 ≤ β₀ := by
    have hbase_nn : 0 ≤ 2 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ + 1 := by
      have h1 : 0 ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ :=
        Real.rpow_nonneg (mul_nonneg (by linarith only [hρR]) (lt_of_lt_of_le C.hKminus_pos C.hKmp).le) _
      linarith only [h1]
    have : 0 ≤ (2 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ + 1) ^ (1 / (pExp ρ - 1)) :=
      Real.rpow_nonneg hbase_nn _
    unfold βK_pow at hβ_Kp; linarith only [this, hβ_Kp]
  have hβ₀_pos : 0 < β₀ := by linarith
  have hΔ₀_pos : 0 < Δ₀ := mul_pos (M₀.eval_pos ha₀0.le) (Real.rpow_pos_of_pos hβ₀_pos _)
  have hΔ₀_le_M₀ : Δ₀ ≤ M₀.eval a₀ :=
    mul_le_of_le_one_right (M₀.eval_nonneg ha₀0.le)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hPf_rec : Pf.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPf1.trans (PosPoly.eval_ge_const Pf ha₀0.le))
  have hPamp_rec : Pamp.recip a₀ ≤ 1 := by
    unfold PosPoly.recip; exact inv_le_one_of_one_le₀ (hPamp1.trans (PosPoly.eval_ge_const Pamp ha₀0.le))
  have hΔb₀_le : Δb₀ ≤ Δ₀ :=
    mul_le_of_le_one_right hΔ₀_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hP₀1.le (by linarith))
  have hAcut_le : A_cut ≤ a₀ := by
    have h1 : A_cut ≤ Real.log β₀ := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβ_Ac; rwa [Real.log_exp] at this
    exact h1.trans CF₀.hloga
  have hP₀_pow3 : a₀ ^ 3 / 48 ≤ P₀ := by
    have h1 : a₀ ^ 3 / 48 ≤ Real.exp (a₀ / 2) := by
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ a₀ / 2 by linarith) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h2
      have e : (a₀ / 2) ^ 3 / (1 * 2 * 3) = a₀ ^ 3 / 48 := by ring
      have hn1 : 0 ≤ a₀ / 2 := by positivity
      have hn2 : 0 ≤ (a₀ / 2) ^ 2 / (1 * 2) := by positivity
      linarith
    exact h1.trans CF₀.hexpP
  have hlogP₀_le : Real.log P₀ ≤ 2 * a₀ := by
    have h1 : Real.log P₀ ≤ a₀ := CF₀.hlogP
    linarith only [h1, ha₀0]
  have hlogP₀_ge_half_a : a₀ / 2 ≤ Real.log P₀ := by
    have h1 := Real.log_le_log (Real.exp_pos _) CF₀.hexpP; rwa [Real.log_exp] at h1
  have hlogP₀_ge3 : 3 ≤ Real.log P₀ := by linarith only [hlogP₀_ge_half_a, ha₀50]
  have hNdom_le_P₀ : 10 ^ 4 * Ndom.eval a₀ ≤ P₀ := by
    have hraw := (hA_dom a₀ ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le)).trans CF₀.hexpP
    have hCX0 : 0 ≤ CX := by linarith only [hCX_ge7]
    have h1 : 10 ^ 4 ≤ 10 ^ 4 * (1 + CX ^ 6) :=
      le_mul_of_one_le_right (by positivity) (by have := pow_nonneg hCX0 6; linarith only [this])
    exact (mul_le_mul_of_nonneg_right h1 (Ndom.eval_nonneg ha₀0.le)).trans hraw
  have hNp_pos : 0 < Np.eval a₀ := Np.eval_pos ha₀0.le
  have hN0_ge := n0_scale_bounds hNp_pos (Nfr.eval_nonneg ha₀0.le) (Nfa.eval_nonneg ha₀0.le)
    (Namp.eval_nonneg ha₀0.le) (hN0_scale_all a₀)
  have hNm : NmultBounds CX Cst (Np.eval a₀) (Nlay.eval a₀) (Naux.eval a₀) (Nfc.eval a₀)
      (Nrel.eval a₀) (_N0_sc.eval a₀) (Nmult.eval a₀) :=
    nmult_scale_bounds hCX_ge7 hCst_pos hNp_pos (Nlay.eval_nonneg ha₀0.le)
      (Naux.eval_nonneg ha₀0.le) (Nfc.eval_nonneg ha₀0.le) (Nrel.eval_nonneg ha₀0.le)
      (_N0_sc.eval_nonneg ha₀0.le) (hNmult_all a₀)
  have hNout_ge1 : 1 ≤ Nout.eval a₀ := by
    rw [hNout_all a₀]; exact one_le_mul_of_one_le_of_one_le hNm.ge1 hN0_ge.1
  have hNout_le_Ndom : Nout.eval a₀ ≤ Ndom.eval a₀ ∧ Np.eval a₀ ≤ Ndom.eval a₀ ∧ M₀.eval a₀ ≤ Ndom.eval a₀ := by
    rw [hNdom_all a₀]
    have hM0_nn := M₀.eval_nonneg ha₀0.le
    have h1 : 1 ≤ (1 + Nout.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hNout_ge1])
    have h2 : 1 ≤ (1 + M₀.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hM0_nn])
    have h3 : 1 ≤ (1 + Np.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hNp_pos])
    have ha1 : Nout.eval a₀ ≤ (1 + Nout.eval a₀) ^ 2 :=
      (by linarith only : Nout.eval a₀ ≤ 1 + Nout.eval a₀).trans (le_self_pow₀ (by linarith only [hNout_ge1]) (by norm_num))
    have ha2 : M₀.eval a₀ ≤ (1 + M₀.eval a₀) ^ 2 :=
      (by linarith only : M₀.eval a₀ ≤ 1 + M₀.eval a₀).trans (le_self_pow₀ (by linarith only [hM0_nn]) (by norm_num))
    have ha3 : Np.eval a₀ ≤ (1 + Np.eval a₀) ^ 2 :=
      (by linarith only : Np.eval a₀ ≤ 1 + Np.eval a₀).trans (le_self_pow₀ (by linarith only [hNp_pos]) (by norm_num))
    have hNout_nn : 0 ≤ Nout.eval a₀ := by linarith only [hNout_ge1]
    exact ⟨(ha1.trans (le_mul_of_one_le_right (by positivity) h2)).trans (le_mul_of_one_le_right (by positivity) h3),
      ha3.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 h2)),
      (ha2.trans (le_mul_of_one_le_left (by positivity) h1)).trans (le_mul_of_one_le_right (by positivity) h3)⟩
  -- Geometry of `1/2 ≤ xc_Cbig ≤ xc_big ≤ xc < 1 < xZ ≤ xZ_big ≤ xZ_Cbig ≤ 2 < 5 < C.Xc`
  let xc_Cbig := cutPoint (-Cbig.K) P₀
  let xZ_Cbig := cutPoint Cbig.K P₀
  have hCbigK_eq : Cbig.K = Kbig + 2 := cutsDataWithKKinM_K _ _ _ _ _ _
  have hCbigK_nn : 0 ≤ Cbig.K := by rw [hCbigK_eq]; linarith only [hKbig_pos]
  have hCbigK_P₀ : 4 * (Cbig.K * Real.log P₀ + |innerC0|) ≤ P₀ :=
    kp_small_of_a3 ha₀50 hCbigK_nn
      (by
        have h1 : 192 * (Kbig + |innerC0| + 3) ≤ a₀ :=
          (le_max_left _ _).trans ((le_max_right _ _).trans hAcut_le)
        rw [hCbigK_eq]; linarith only [h1])
      hlogP₀_le hP₀_pow3
  have hKbig_P₀ : 4 * (Kbig * Real.log P₀ + |innerC0|) ≤ P₀ := by
    have : Kbig * Real.log P₀ ≤ Cbig.K * Real.log P₀ :=
      mul_le_mul_of_nonneg_right (by rw [hCbigK_eq]; linarith) (Real.log_nonneg hP₀1.le)
    linarith only [this, hCbigK_P₀]
  have hxc_Cbig_ge12 : 1 / 2 ≤ xc_Cbig :=
    (mem_Icc_half_three_of_eta hP₀1 hCbigK_nn hCbigK_P₀
      (by rw [etaCoord_cutPoint hP₀0, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg hCbigK_nn (Real.log_nonneg hP₀1.le))])).1
  have hxc_Cbig_le_xcbig : xc_Cbig ≤ xc_big := cutPoint_mono hP₀1.le (by rw [hCbigK_eq]; linarith)
  have hxc_big_ge12 : 1 / 2 ≤ xc_big := hxc_Cbig_ge12.trans hxc_Cbig_le_xcbig
  have hxc_big_le_xc : xc_big ≤ xc := cutPoint_mono hP₀1.le (by linarith only [hK_le_Kbig])
  have hxc_lt1 : xc < 1 := by
    show cutPoint (-C.K) P₀ < 1; unfold cutPoint
    have hc0 : -innerC0 ≤ 5 / 4 := by linarith only [innerC0_bounds.1]
    have hK8 : 8 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
    have hmul : 24 ≤ C.K * Real.log P₀ := by nlinarith only [hK8, hlogP₀_ge3]
    have hnum : -C.K * Real.log P₀ - innerC0 < 0 := by linarith only [hmul, hc0]
    linarith only [div_neg_of_neg_of_pos hnum hP₀0]
  have h1_lt_xZ : 1 < xZ := by
    show 1 < cutPoint C.K P₀; unfold cutPoint
    have hc0 : innerC0 ≤ 5 / 4 := by linarith only [innerC0_bounds.2]
    have hK8 : 8 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
    have hmul : 24 ≤ C.K * Real.log P₀ := by nlinarith only [hK8, hlogP₀_ge3]
    have hnum : 0 < C.K * Real.log P₀ - innerC0 := by linarith only [hmul, hc0]
    linarith only [div_pos hnum hP₀0]
  have hxZ_le_xZbig : xZ ≤ xZ_big := cutPoint_mono hP₀1.le hK_le_Kbig
  have hxZbig_le_xZCbig : xZ_big ≤ xZ_Cbig := cutPoint_mono hP₀1.le (by rw [hCbigK_eq]; linarith)
  have hxZCbig_le2 : xZ_Cbig ≤ 2 := by
    show cutPoint Cbig.K P₀ ≤ 2; unfold cutPoint
    have hnn := mul_nonneg hCbigK_nn (Real.log_nonneg hP₀1.le)
    have h1 : Cbig.K * Real.log P₀ - innerC0 ≤ P₀ :=
      by linarith only [hCbigK_P₀, neg_abs_le innerC0, le_abs_self innerC0, hnn]
    linarith only [(div_le_one hP₀0).mpr h1]
  have hxZbig_le2 : xZ_big ≤ 2 := hxZbig_le_xZCbig.trans hxZCbig_le2
  have hηe_lt_Z₀ : ηe < Z₀ := by
    unfold ηe Z₀
    have h1 := C.hK_ge_Kf
    nlinarith only [h1, C.hKf, hlogP₀_ge3]
  have hgap_Cbig_le : xZ_Cbig - xZ ≤ (4 * a₀)⁻¹ := by
    have heq : xZ_Cbig - xZ = (Cbig.K - C.K) * Real.log P₀ / P₀ := by unfold xZ_Cbig xZ cutPoint; ring
    rw [heq, div_le_iff₀ hP₀0]
    have hKg_nn : 0 ≤ K_gap := by unfold K_gap; linarith only [le_max_right (Kbig + 2 - C.K) (1 : ℝ)]
    have h1 : 768 * K_gap ≤ a₀ := by
      have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hAcut_le
      linarith only [this]
    have h2 : (Cbig.K - C.K) * Real.log P₀ ≤ 2 * K_gap * a₀ := by
      have h1' : Cbig.K - C.K ≤ K_gap := by rw [hCbigK_eq]; exact le_max_left _ _
      have h2' := mul_le_mul h1' hlogP₀_le (Real.log_nonneg hP₀1.le) hKg_nn
      linarith only [h2']
    have h3 : 8 * K_gap * a₀ ^ 2 ≤ a₀ ^ 3 / 48 := by
      have ha2 : 0 ≤ a₀ ^ 2 := sq_nonneg a₀
      have h4 := mul_le_mul_of_nonneg_right h1 ha2
      have e : a₀ * a₀ ^ 2 = a₀ ^ 3 := by ring
      have hnn := mul_nonneg hKg_nn ha2
      linarith only [h4, e, hnn]
    have h4 : 4 * a₀ * ((Cbig.K - C.K) * Real.log P₀) ≤ P₀ := by
      have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * a₀ by linarith only [ha₀0])
      have e : 4 * a₀ * (2 * K_gap * a₀) = 8 * K_gap * a₀ ^ 2 := by ring
      linarith only [h5, e, h3, hP₀_pow3]
    have h5 : (Cbig.K - C.K) * Real.log P₀ ≤ (4 * a₀)⁻¹ * P₀ := by
      rw [inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < 4 * a₀ by linarith only [ha₀0])]
      linarith only [h4]
    exact h5
  have hgap_le : xZ_big - xZ ≤ (4 * a₀)⁻¹ := by linarith only [hgap_Cbig_le, hxZbig_le_xZCbig]
  have hc2_decay : Real.log P₀ ≤ c₂ * P₀ * (4 * a₀)⁻¹ := by
    have h1 : 384 * c₂⁻¹ ≤ a₀ := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hAcut_le
      linarith only [this, inv_pos.mpr hc₂_pos]
    have h2 : 8 * a₀ ^ 2 ≤ c₂ * (a₀ ^ 3 / 48) := by
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg a₀)) hc₂_pos.le
      have e1 : c₂ * (384 * c₂⁻¹ * a₀ ^ 2) = 384 * a₀ ^ 2 := by field_simp [hc₂_pos.ne']
      have e2 : c₂ * (a₀ * a₀ ^ 2) = c₂ * a₀ ^ 3 := by ring
      linarith only [h3, e1, e2]
    have h3 : c₂ * (a₀ ^ 3 / 48) ≤ c₂ * P₀ := mul_le_mul_of_nonneg_left hP₀_pow3 hc₂_pos.le
    have h4 : 4 * a₀ * Real.log P₀ ≤ c₂ * P₀ := by
      have h5 := mul_le_mul_of_nonneg_left hlogP₀_le (show (0 : ℝ) ≤ 4 * a₀ by linarith only [ha₀0])
      have e : 4 * a₀ * (2 * a₀) = 8 * a₀ ^ 2 := by ring
      linarith only [h5, e, h2, h3]
    rw [← div_eq_mul_inv, le_div_iff₀ (show (0 : ℝ) < 4 * a₀ by linarith only [ha₀0])]
    linarith only [h4]
  have hxc_Cbig_small : a₀ / ν * (1 - xc_Cbig) ≤ 1 :=
    xc_small_of_a3 ha₀50 hν_ge23 hCbigK_nn hP₀0
      (by
        have h1 : 192 * (Kbig + |innerC0| + 3) ≤ a₀ :=
          (le_max_left _ _).trans ((le_max_right _ _).trans hAcut_le)
        rw [hCbigK_eq]; linarith only [h1])
      hlogP₀_le hP₀_pow3 (by linarith only [hxc_Cbig_le_xcbig, hxc_big_le_xc, hxc_lt1]) (by unfold xc_Cbig cutPoint; ring)
  have hgwNu_edge : ∀ x ≥ xc_Cbig, gwNu a₀ ν x ≤ 3 * (1 + Np.eval a₀) ^ 3 * μ₀ := by
    intro x hx
    have hmono : gwNu a₀ ν x ≤ gwNu a₀ ν xc_Cbig := by
      unfold gwNu; apply Real.exp_le_exp.mpr
      have hsq : xc_Cbig ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_Cbig_ge12, hx]
      have hpos : 0 ≤ a₀ / ν / 2 := by positivity
      have e1 : -(a₀ / ν * x ^ 2) / 2 = -(a₀ / ν / 2 * x ^ 2) := by ring
      have e2 : -(a₀ / ν * xc_Cbig ^ 2) / 2 = -(a₀ / ν / 2 * xc_Cbig ^ 2) := by ring
      rw [e1, e2]; nlinarith only [hsq, hpos]
    exact hmono.trans (gwNu_xc_le_3mu ha₀0 hν_ge23 hν2 hP₀1 hNp_pos (by linarith only [hxc_Cbig_ge12])
      (by linarith only [hxc_Cbig_le_xcbig, hxc_big_le_xc, hxc_lt1])
      hxc_Cbig_small hH_Pgw1 hH_mu)
  have hgw_edge : ∀ x ≥ xc_Cbig, gw a₀ x ≤ 3 * Np.eval a₀ / P₀ := by
    intro x hx
    have hmono : gw a₀ x ≤ gw a₀ xc_Cbig := by
      unfold gw; apply Real.exp_le_exp.mpr
      have hsq : xc_Cbig ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_Cbig_ge12, hx]
      have e1 : -(a₀ * x ^ 2) / 2 = -(a₀ / 2 * x ^ 2) := by ring
      have e2 : -(a₀ * xc_Cbig ^ 2) / 2 = -(a₀ / 2 * xc_Cbig ^ 2) := by ring
      rw [e1, e2]; nlinarith only [hsq, ha₀0]
    exact hmono.trans (gw_xc_le_3Np_div_P ha₀0 hν0 hν2.le hP₀0 hNp_pos (by linarith only [hxc_Cbig_ge12])
      (by linarith only [hxc_Cbig_le_xcbig, hxc_big_le_xc, hxc_lt1])
      hxc_Cbig_small hH_Pgw1)
  have hmu_div_gwNu1 : μ₀ / gwNu a₀ ν 1 ≤ (1 + Np.eval a₀) ^ 3 :=
    mu_div_gwNu_one_le hν_ge23 hν2 hP₀0 hNp_pos hH_gw1 hH_mu2
  -- `P₀ ≤ Nlay.eval a₀ * β₀` from `rc9_layer_proved'` (`hLay₀`) at `x = 0`!
  have hP₀_le_Nlayβ : P₀ ≤ Nlay.eval a₀ * β₀ := by
    have ha_lay : A_lay ≤ a₀ :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hAcut_le
    have hN2_lt : _N2_lay.eval a₀ * Real.exp (-(1 / 16 * a₀)) < 1 := hA_lay a₀ ha_lay
    have hN2_le : _N2_lay.eval a₀ ≤ Real.exp (a₀ / 16) := by
      have h1 : _N2_lay.eval a₀ < Real.exp (1 / 16 * a₀) := by
        rw [Real.exp_neg] at hN2_lt
        have h2 := mul_lt_mul_of_pos_right hN2_lt (Real.exp_pos (1 / 16 * a₀))
        rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one, one_mul] at h2
        exact h2
      have e : 1 / 16 * a₀ = a₀ / 16 := by ring
      rw [e] at h1; exact h1.le
    have hlogN2 : Real.log (_N2_lay.eval a₀) ≤ a₀ / 16 := by
      have h1 := Real.log_le_log (_N2_lay.eval_pos ha₀0.le) hN2_le
      rwa [Real.log_exp] at h1
    have hxe_nn : 0 ≤ xc - 4 * (a₀ * ν⁻¹)⁻¹ * Real.log (_N2_lay.eval a₀) := by
      have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
      have haL : a₀ ≤ a₀ * ν⁻¹ := le_mul_of_one_le_right ha₀0.le hL1
      have hinv : (a₀ * ν⁻¹)⁻¹ ≤ a₀⁻¹ := inv_anti₀ ha₀0 haL
      have hle_bd : 4 * (a₀ * ν⁻¹)⁻¹ * Real.log (_N2_lay.eval a₀) ≤ 1 / 4 := by
        have hlog_nn : 0 ≤ Real.log (_N2_lay.eval a₀) := by
          apply Real.log_nonneg
          have h2 : 2 ≤ _N2_lay.eval a₀ := hN2_lay_ge2.trans (PosPoly.eval_ge_const _ ha₀0.le)
          linarith
        calc 4 * (a₀ * ν⁻¹)⁻¹ * Real.log (_N2_lay.eval a₀)
            ≤ 4 * a₀⁻¹ * (a₀ / 16) := mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num)) hlogN2 hlog_nn (by positivity)
          _ = 1 / 4 := by field_simp [ha₀0.ne']; ring
      linarith
    have hU0_le1 : refU0 ν β₀ 0 ≤ 1 := (hLay_U0 0 ⟨le_rfl, hxe_nn⟩).2
    have hf0_ge : P₀ / Nlay.eval a₀ ≤ f₀ 0 := hLay_f0 0 ⟨le_rfl, hxe_nn⟩
    have hf0_leβ : f₀ 0 ≤ β₀ := by
      unfold refU0 at hU0_le1
      have h1 : ν⁻¹ * f₀ 0 ≤ β₀ := by simpa only [one_mul] using (div_le_iff₀ hβ₀_pos).mp hU0_le1
      have h2 : f₀ 0 ≤ ν⁻¹ * f₀ 0 := le_mul_of_one_le_left (hAux_fnn 0 le_rfl) ((one_le_inv₀ hν0).mpr hν2.le)
      linarith only [h1, h2]
    exact (div_le_iff₀ (Nlay.eval_pos ha₀0.le)).mp (hf0_ge.trans hf0_leβ) |>.trans (le_of_eq (mul_comm _ _))
  clear hLay_U0 hLay_f0 hH_mu hH_mu2 hA_lay hA_dom
  -- Common decay bound: `Ndec.eval a₀ * β₀ ^ (1 - pExp ρ) ≤ 1`
  have hdec_le1 : Ndec.eval a₀ * β₀ ^ (1 - pExp ρ) ≤ 1 := by
    have ha_dec : A_dec ≤ a₀ :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le
    have h1 := (hA_dec a₀ ha_dec).le
    have hpow_le : β₀ ^ (1 - pExp ρ) ≤ Real.exp (-((pExp ρ - 1) / 3 * a₀)) := by
      rw [Real.rpow_def_of_pos hβ₀_pos]
      apply Real.exp_le_exp.mpr
      have ha3 : a₀ ≤ 3 * Real.log β₀ := CF₀.halog
      have h2 : (pExp ρ - 1) * (a₀ / 3) ≤ (pExp ρ - 1) * Real.log β₀ :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    exact (mul_le_mul_of_nonneg_left hpow_le (Ndec.eval_nonneg ha₀0.le)).trans h1
  -- Auxiliary `4 * P₀^(-ω₀) ≤ 1/8` and `2 * Nfc / P₀ ≤ 1/8`
  have h4ω : 4 * P₀ ^ (-omega0 ρ) ≤ 1 / 8 := by
    have ha1 : 2 * Real.log 32 / omega0 ρ ≤ a₀ := by
      have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hAcut_le
      linarith
    have h1 : Real.log 32 ≤ omega0 ρ * Real.log P₀ := by
      have e : 2 * Real.log 32 / omega0 ρ = 2 * (Real.log 32 / omega0 ρ) := by ring
      have h2 : Real.log 32 / omega0 ρ ≤ Real.log P₀ := by linarith only [ha1, hlogP₀_ge_half_a, e]
      exact (div_le_iff₀ hω₀_pos).mp h2 |>.trans (le_of_eq (mul_comm _ _))
    have h2 : Real.exp (-(omega0 ρ * Real.log P₀)) ≤ (32 : ℝ)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log (by norm_num : (0 : ℝ) < 32)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr h1)
    have hpow : P₀ ^ (-omega0 ρ) = Real.exp (-(omega0 ρ * Real.log P₀)) := by
      rw [Real.rpow_def_of_pos hP₀0]; congr 1; ring
    rw [hpow]; linarith
  have h2fc : 2 * Nfc.eval a₀ / P₀ ≤ 1 / 8 := by
    rw [div_le_iff₀ hP₀0]
    have h1 : Nfc.eval a₀ ≤ Nout.eval a₀ := by
      rw [hNout_all a₀]; exact hNm.fc.trans (le_mul_of_one_le_right (Nmult.eval_nonneg ha₀0.le) hN0_ge.1)
    linarith only [h1, hNout_le_Ndom.1, hNdom_le_P₀, Nfc.eval_nonneg ha₀0.le]
  -- `ϖ₁ ≤ P₀^(ω₀/2)` and `ϖ₂ ≤ 21 * (1 + Np)`
  have hϖ1_le : frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ P₀ ^ (omega0 ρ / 2) := hAux_ϖ1
  have hϖ2_le : frameVarpi ν β₀ (S₀.eig .frame2) Np ≤ 21 * (1 + Np.eval a₀) :=
    frameVarpi_le_of_eig_ge (Np := Np) hν_ge23 hν2 ha₀0 hP₀1 hlogP₀_ge3 hAux_eig2
  clear hAux_ϖ1 hAux_eig2 hA_dec hAcut_le hβ_Ac hβ_Kp hP₀_pow3 hlogP₀_ge_half_a hCbigK_P₀ hKbig_P₀ hxc_Cbig_small
  -- Now split into Part 1 (`C_b^Kdeg` continuity) and Part 2 (pointwise `α` properties)!
  dsimp only
  refine ⟨?_, ?_⟩
  · -- Part 1: Continuity of `α ↦ (familyF0, familyT0)` into `C_b^Kdeg(ℝ)^2` for EVERY `Kdeg : ℕ`
    intro Kdeg α0 hα0 ε hε
    let box : Set (Fin 4 → ℝ) := {α | InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α}
    let R₀ : ℝ := 2 * C.R + 1
    have hR₀ : 0 < R₀ := by dsimp only [R₀]; linarith only [C.hR_pos]
    have hsuppF : ∀ k : ℕ, ∀ α ∈ box, ∀ X : ℝ, R₀ ≤ |X| →
        iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) X = 0 := fun k α _ X hX =>
      iteratedDeriv_zero_outside (R := 2 * C.R) (fun Y hY => by
        unfold familyF0; dsimp only; rw [hχ.2.2.2.2 Y hY, mul_zero, zero_mul]) k hX
    have hsuppT : ∀ k : ℕ, ∀ α ∈ box, ∀ X : ℝ, R₀ ≤ |X| →
        iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) X = 0 := fun k α _ X hX =>
      iteratedDeriv_zero_outside (R := 2 * C.R) (fun Y hY => by
        unfold familyT0; dsimp only; rw [hχ.2.2.2.2 Y hY, zero_mul]) k hX
    have hper : ∀ k : ℕ, ∃ δ > 0, ∀ α ∈ box, (∀ i : Fin 4, |α i - α0 i| < δ) → ∀ X : ℝ,
        |iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) X -
          iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ α0) X| < ε ∧
        |iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) X -
          iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ α0) X| < ε := by
      intro k
      obtain ⟨δF, hδF, hF⟩ := uniform_cont_of_compact_support hR₀ (hsuppF k) (hAux_cont k).1 hα0 hε
      obtain ⟨δT, hδT, hT⟩ := uniform_cont_of_compact_support hR₀ (hsuppT k) (hAux_cont k).2 hα0 hε
      exact ⟨min δF δT, lt_min hδF hδT, fun α hα hαd X =>
        ⟨hF α hα (fun i => lt_of_lt_of_le (hαd i) (min_le_left _ _)) X,
         hT α hα (fun i => lt_of_lt_of_le (hαd i) (min_le_right _ _)) X⟩⟩
    choose δk hδk_pos hδk using hper
    have hne : (Finset.range (Kdeg + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ Kdeg)⟩
    refine ⟨(Finset.range (Kdeg + 1)).inf' hne δk,
      (Finset.lt_inf'_iff hne).mpr fun k _ => hδk_pos k,
      fun α hα hαd k hk X => ?_⟩
    have hmem : k ∈ Finset.range (Kdeg + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle : (Finset.range (Kdeg + 1)).inf' hne δk ≤ δk k := Finset.inf'_le _ hmem
    exact hδk k α hα (fun i => lt_of_lt_of_le (hαd i) hle) X
  · -- Part 2: Pointwise properties for every `α` in `InAlphaRange`
    intro α hα
    set F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
    set T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
    set y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
    set z := familyZ PF C β₀ hβ₀ α
    set Fconst : ℝ → ℝ → ℝ := fun _ X => F₀ X
    set Tconst : ℝ → ℝ → ℝ := fun _ X => T₀ X
    set k₀ := pinFnAt wPin ν β₀ (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
    set y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
    set epsStar := alphaEpsStar ν β₀ ρ M₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α
    set sumU : ℝ → ℝ := fun x =>
      α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
        α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x
    set sumV : ℝ → ℝ := fun x =>
      α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
        α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x
    -- Define `S0_sum = ∑ |α_i| θ_i(N0_scale)` and relate it to `epsStar * Δ₀`!
    set S0_sum : ℝ :=
      |α 0| * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
      |α 1| * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
      |α 2| * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
      |α 3| * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp
    have hθ_ratio : ∀ i : ModeIdx,
        colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i =
        Nmult.eval a₀ * colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i :=
      fun i => colScale_eq_mul_of_eval (hNout_all a₀)
    have hϖ1_nn : 0 ≤ frameVarpi ν β₀ (S₀.eig .frame1) Np := by
      unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg hNp_pos.le hP₀0.le) _
    have hcs_N0_nn : ∀ i : ModeIdx,
        0 ≤ colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i :=
      fun i => colScale_nonneg (N := N0_scale) (Np := Np) (lam1 := S₀.eig .frame1)
        (c1 := S₀.pinCoeff .frame1) (c2 := S₀.pinCoeff .frame2) (i := i) ha₀0.le hP₀0 hϖ1_nn
    have hcs_Nout_nn : ∀ i : ModeIdx,
        0 ≤ colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i :=
      fun i => colScale_nonneg (N := Nout) (Np := Np) (lam1 := S₀.eig .frame1)
        (c1 := S₀.pinCoeff .frame1) (c2 := S₀.pinCoeff .frame2) (i := i) ha₀0.le hP₀0 hϖ1_nn
    have hEps_eq : epsStar * Δ₀ = Nmult.eval a₀ * S0_sum := by
      unfold epsStar alphaEpsStar S0_sum
      dsimp only
      rw [hθ_ratio .frame1, hθ_ratio .frame2, hθ_ratio .fast, hθ_ratio .amp]
      change Δ₀⁻¹ * _ * Δ₀ = _
      have hne : Δ₀ ≠ 0 := hΔ₀_pos.ne'
      field_simp [hne]
    have hS0_nn : 0 ≤ S0_sum := by
      unfold S0_sum
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (hcs_N0_nn .frame1))
        (mul_nonneg (abs_nonneg _) (hcs_N0_nn .frame2)))
        (mul_nonneg (abs_nonneg _) (hcs_N0_nn .fast))) (mul_nonneg (abs_nonneg _) (hcs_N0_nn .amp))
    have hEps_nn : 0 ≤ epsStar := by
      have h1 : 0 ≤ epsStar * Δ₀ := by rw [hEps_eq]; exact mul_nonneg (by linarith only [hNm.ge1]) hS0_nn
      exact nonneg_of_mul_nonneg_left h1 hΔ₀_pos
    have hS0_le_8N : S0_sum ≤ 8 * N0_scale.eval a₀ * Δ₀ := by
      unfold S0_sum colScale; dsimp only
      have hnorm1 : S₀.pinCoeff .frame1 = 1 := S₀.hnorm_frame1
      have hnorm2 : S₀.pinCoeff .frame2 = 1 := S₀.hnorm_frame2
      rw [hnorm1, hnorm2, abs_one, mul_one, mul_one]
      have h0 : |α 0| * (N0_scale.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np) ≤ 2 * N0_scale.eval a₀ * Δ₀ := by
        have h1 : Δb₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ Δ₀ := by
          unfold Δb₀ deltaFlat
          have h2 : P₀ ^ (-omega0 ρ) * frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ 1 := by
            have h3 := mul_le_mul_of_nonneg_left hϖ1_le (Real.rpow_pos_of_pos hP₀0 (-omega0 ρ)).le
            have h4 : P₀ ^ (-omega0 ρ) * P₀ ^ (omega0 ρ / 2) = P₀ ^ (-(omega0 ρ / 2)) := by
              rw [← Real.rpow_add hP₀0]; congr 1; ring
            have h5 : P₀ ^ (-(omega0 ρ / 2)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hP₀1.le (by linarith only [hω₀_pos])
            linarith only [h3, h4, h5]
          calc Δ₀ * P₀ ^ (-omega0 ρ) * frameVarpi ν β₀ (S₀.eig .frame1) Np
              = Δ₀ * (P₀ ^ (-omega0 ρ) * frameVarpi ν β₀ (S₀.eig .frame1) Np) := by ring
            _ ≤ Δ₀ * 1 := mul_le_mul_of_nonneg_left h2 hΔ₀_pos.le
            _ = Δ₀ := mul_one _
        have h2 := mul_le_mul_of_nonneg_right hα.1 (mul_nonneg (N0_scale.eval_nonneg ha₀0.le) hϖ1_nn)
        have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * N0_scale.eval a₀ by linarith only [hN0_ge.1])
        exact h2.trans ((le_of_eq (by ring)).trans h3)
      have h1 : |α 1| * N0_scale.eval a₀ ≤ 2 * N0_scale.eval a₀ * Δ₀ := by
        have h1a : |α 1| ≤ 2 * Δ₀ := hα.2.1.trans (by unfold Δb₀ at hΔb₀_le; linarith only [hΔb₀_le])
        have h1b := mul_le_mul_of_nonneg_right h1a (N0_scale.eval_nonneg ha₀0.le)
        exact h1b.trans (le_of_eq (by ring))
      have h2 : |α 2| * (N0_scale.eval a₀ * P₀) ≤ 2 * N0_scale.eval a₀ * Δ₀ := by
        have ha2 : |α 2| ≤ 2 * Δ₀ / P₀ := by
          have h2a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPf_rec (by norm_num : (0 : ℝ) ≤ 2)) hΔ₀_pos.le
          exact hα.2.2.1.trans (div_le_div_of_nonneg_right (by linarith only [h2a]) hP₀0.le)
        have h3 := mul_le_mul_of_nonneg_right ha2 (mul_nonneg (N0_scale.eval_nonneg ha₀0.le) hP₀0.le)
        have e : 2 * Δ₀ / P₀ * (N0_scale.eval a₀ * P₀) = 2 * N0_scale.eval a₀ * Δ₀ := by field_simp [hP₀0.ne']
        exact h3.trans (le_of_eq e)
      have h3 : |α 3| * (N0_scale.eval a₀ / P₀) ≤ 2 * N0_scale.eval a₀ * Δ₀ := by
        have ha3 : |α 3| ≤ 2 * P₀ * Δ₀ := by
          have h3a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPamp_rec (by norm_num : (0 : ℝ) ≤ 2)) hP₀0.le) hΔ₀_pos.le
          have h3b := hα.2.2.2
          linarith only [h3a, h3b]
        have h4 := mul_le_mul_of_nonneg_right ha3 (div_nonneg (N0_scale.eval_nonneg ha₀0.le) hP₀0.le)
        have e : 2 * P₀ * Δ₀ * (N0_scale.eval a₀ / P₀) = 2 * N0_scale.eval a₀ * Δ₀ := by field_simp [hP₀0.ne']
        exact h4.trans (le_of_eq e)
      linarith only [h0, h1, h2, h3]
    -- Also `|familyB0| ≤ (Nout * Pamp.recip + 1/4) * Δ₀`, `|h₀| ≤ Nh_b0 * Δ₀`, `|h₀| ≤ 1`!
    have hb0_bd := familyB0_bound_of_alphaRange PF hβ₀ hα hFc_pin hAux_ampPin
      hP₀1 ha₀0.le hΔ₀_pos hPf1 (Nfc.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le) h4ω h2fc
    have h2Naux_le_Nout : 2 * Naux.eval a₀ ≤ Nout.eval a₀ := by
      rw [hNout_all a₀]; exact hNm.aux.trans (le_mul_of_one_le_right (Nmult.eval_nonneg ha₀0.le) hN0_ge.1)
    have hb0_Nout : |familyB0 PF β₀ hβ₀ α| ≤ (Nout.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ := by
      have h1 : 2 * Naux.eval a₀ * Pamp.recip a₀ ≤ Nout.eval a₀ * Pamp.recip a₀ :=
        mul_le_mul_of_nonneg_right h2Naux_le_Nout (inv_nonneg.mpr (Pamp.eval_nonneg ha₀0.le))
      exact hb0_bd.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) hΔ₀_pos.le)
    have hNout_Δ_small : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * Δ₀ ≤ 1 := by
      have hprod : Nout.eval a₀ * M₀.eval a₀ ≤ Ndom.eval a₀ := by
        rw [hNdom_all a₀]
        have hM0_nn := M₀.eval_nonneg ha₀0.le
        have hNout_nn : 0 ≤ Nout.eval a₀ := by linarith only [hNout_ge1]
        have h1' : Nout.eval a₀ ≤ (1 + Nout.eval a₀) ^ 2 :=
          (by linarith only : Nout.eval a₀ ≤ 1 + Nout.eval a₀).trans (le_self_pow₀ (by linarith only [hNout_ge1]) (by norm_num))
        have h2' : M₀.eval a₀ ≤ (1 + M₀.eval a₀) ^ 2 :=
          (by linarith only : M₀.eval a₀ ≤ 1 + M₀.eval a₀).trans (le_self_pow₀ (by linarith only [hM0_nn]) (by norm_num))
        have h3' : 1 ≤ (1 + Np.eval a₀) ^ 2 := one_le_pow₀ (by linarith only [hNp_pos])
        exact (mul_le_mul h1' h2' hM0_nn (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) h3')
      have h1 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) ≤ Ndec.eval a₀ := by
        rw [hNdec_all a₀]
        have hfac_nn : 0 ≤ 64 * (1 + 2 * Ke * a₀ + η₀_rel) := by
          have := mul_nonneg hKe_pos.le ha₀0.le
          linarith only [this, hη₀_nn]
        have hle1 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) ≤
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * Ndom.eval a₀ :=
          mul_le_mul_of_nonneg_left hprod hfac_nn
        have hle2 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Ndom.eval a₀ ≤
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * CρK * Ndom.eval a₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hfac_nn hCρK_ge1)
            (Ndom.eval_nonneg ha₀0.le)
        exact hle1.trans hle2
      unfold Δ₀ deltaScale
      have heq : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * (M₀.eval a₀ * β₀ ^ (1 - pExp ρ)) =
          64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * M₀.eval a₀) * β₀ ^ (1 - pExp ρ) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ₀_pos (1 - pExp ρ)).le).trans hdec_le1
    have hb0_le18 : |familyB0 PF β₀ hβ₀ α| ≤ 1 / 8 := by
      have h1 : (Nout.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ ≤ 2 * Nout.eval a₀ * Δ₀ := by
        have ha : Nout.eval a₀ * Pamp.recip a₀ ≤ Nout.eval a₀ :=
          mul_le_of_le_one_right (by linarith only [hNout_ge1]) hPamp_rec
        exact mul_le_mul_of_nonneg_right (by linarith only [ha, hNout_ge1]) hΔ₀_pos.le
      have h2 : 1 ≤ 1 + 2 * Ke * a₀ + η₀_rel := by
        have := mul_nonneg hKe_pos.le ha₀0.le; linarith only [this, hη₀_nn]
      have h3 : 64 * Nout.eval a₀ * Δ₀ ≤ 1 := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 64))
          (mul_nonneg (by linarith only [hNout_ge1]) hΔ₀_pos.le)
        have e1 : 64 * 1 * (Nout.eval a₀ * Δ₀) = 64 * Nout.eval a₀ * Δ₀ := by ring
        have e2 : 64 * (1 + 2 * Ke * a₀ + η₀_rel) * (Nout.eval a₀ * Δ₀) =
            64 * (1 + 2 * Ke * a₀ + η₀_rel) * Nout.eval a₀ * Δ₀ := by ring
        rw [e1, e2] at ha
        exact ha.trans hNout_Δ_small
      linarith only [hb0_Nout, h1, h3]
    have hh0_bd : |y₀.h| ≤ Nh_b0.eval a₀ * Δ₀ ∧ |y₀.h| ≤ 1 := by
      have h2b : |2 * familyB0 PF β₀ hβ₀ α| ≤ 1 / 4 := by
        rw [abs_mul, abs_two]; linarith only [hb0_le18]
      have hh_eq : y₀.h = 1 / 2 * Real.log (1 + 2 * familyB0 PF β₀ hβ₀ α) := by
        unfold y₀ initStateOfAlpha familyH0; dsimp only; ring
      have htb := tube_h_bound hh_eq (show |familyB0 PF β₀ hβ₀ α| ≤ 3 / 2 * (1 / 12) by linarith only [hb0_le18]) h2b
      have h1 : (4 / 3) * |familyB0 PF β₀ hβ₀ α| ≤ Nh_b0.eval a₀ * Δ₀ := by
        rw [hNh_b0_all a₀]
        have hNaux_nn := Naux.eval_nonneg ha₀0.le
        have h2 : (4 / 3) * (2 * Naux.eval a₀ * Pamp.recip a₀ + 1 / 4) ≤ 4 * Naux.eval a₀ + 2 := by
          have ha : Naux.eval a₀ * Pamp.recip a₀ ≤ Naux.eval a₀ :=
            mul_le_of_le_one_right hNaux_nn hPamp_rec
          linarith only [ha, hNaux_nn]
        have h3 := (mul_le_mul_of_nonneg_left hb0_bd (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h2 hΔ₀_pos.le))
        exact h3
      exact ⟨htb.1.trans h1, by linarith only [htb.2]⟩
    -- Base datum & scalar cut properties at `y₀` (unpack leaves immediately & clear!)
    have hSc₀ := hSc_main y₀ hβ_sc hKlo hKhi hh0_bd.1
    have hInit₀ := hInit_main ell hell β₀ K₀ y₀.h hβ_init hKlo hKhi hh0_bd.1
    have hd₀_nn : ∀ x ≥ 0, 0 ≤ d₀ x := hSc₀.2.1
    have hSc_Wh : |sSup (profW ν β₀ '' Ici 0) - y₀.Wh| ≤ _N0_sc.eval a₀ := hSc₀.2.2
    have hInit_T0_nn : ∀ X, 0 ≤ baseT0Fn ν ρ χ β₀ K₀ y₀.h X := hInit₀.2.1.nonneg
    have hInit_cap := hInit₀.2.2.1
    clear hSc₀ hInit₀ hSc_main hInit_main hAux_cont hell ell hβ_sc hβ_init
    -- Differentiability of `sumU, sumV, z.1, z.2`
    have hdiff_chiU : ∀ i ∈ selectedModes, Differentiable ℝ (S₀.chiU i) := fun i hi =>
      (hAux_cd i hi).1.differentiable one_ne_zero
    have hdiff_chiV : ∀ i ∈ selectedModes, Differentiable ℝ (S₀.chiV i) := fun i hi =>
      (hAux_cd i hi).2.differentiable one_ne_zero
    have hdiff_sumU : Differentiable ℝ sumU :=
      ((((hdiff_chiU .frame1 (by simp [selectedModes])).const_mul (α 0)).add
        ((hdiff_chiU .frame2 (by simp [selectedModes])).const_mul (α 1))).add
        ((hdiff_chiU .fast (by simp [selectedModes])).const_mul (α 2))).add
        ((hdiff_chiU .amp (by simp [selectedModes])).const_mul (α 3))
    have hdiff_sumV : Differentiable ℝ sumV :=
      ((((hdiff_chiV .frame1 (by simp [selectedModes])).const_mul (α 0)).add
        ((hdiff_chiV .frame2 (by simp [selectedModes])).const_mul (α 1))).add
        ((hdiff_chiV .fast (by simp [selectedModes])).const_mul (α 2))).add
        ((hdiff_chiV .amp (by simp [selectedModes])).const_mul (α 3))
    have hderiv_sumU : ∀ x, deriv sumU x =
        α 0 * deriv (S₀.chiU .frame1) x + α 1 * deriv (S₀.chiU .frame2) x +
        α 2 * deriv (S₀.chiU .fast) x + α 3 * deriv (S₀.chiU .amp) x := by
      intro x
      have h1 := ((hdiff_chiU .frame1 (by simp [selectedModes])) x).hasDerivAt.const_mul (α 0)
      have h2 := ((hdiff_chiU .frame2 (by simp [selectedModes])) x).hasDerivAt.const_mul (α 1)
      have h3 := ((hdiff_chiU .fast (by simp [selectedModes])) x).hasDerivAt.const_mul (α 2)
      have h4 := ((hdiff_chiU .amp (by simp [selectedModes])) x).hasDerivAt.const_mul (α 3)
      exact (((h1.add h2).add h3).add h4).deriv
    have hderiv_sumV : ∀ x, deriv sumV x =
        α 0 * deriv (S₀.chiV .frame1) x + α 1 * deriv (S₀.chiV .frame2) x +
        α 2 * deriv (S₀.chiV .fast) x + α 3 * deriv (S₀.chiV .amp) x := by
      intro x
      have h1 := ((hdiff_chiV .frame1 (by simp [selectedModes])) x).hasDerivAt.const_mul (α 0)
      have h2 := ((hdiff_chiV .frame2 (by simp [selectedModes])) x).hasDerivAt.const_mul (α 1)
      have h3 := ((hdiff_chiV .fast (by simp [selectedModes])) x).hasDerivAt.const_mul (α 2)
      have h4 := ((hdiff_chiV .amp (by simp [selectedModes])) x).hasDerivAt.const_mul (α 3)
      exact (((h1.add h2).add h3).add h4).deriv
    have hdiff_κ1 : Differentiable ℝ (kappa1Cutoff C.Xc) :=
      (isKappa1_kappa1Cutoff C.Xc).1.differentiable (by simp)
    have hdiff_κ2η : Differentiable ℝ (fun x => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) :=
      ((isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)).1.differentiable (by simp)).comp
        (((differentiable_id.sub_const 1).const_mul P₀).const_add innerC0)
    have hdiff_z1 : Differentiable ℝ z.1 := by
      have hz1_eq : z.1 = (kappa1Cutoff C.Xc *
          fun x => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) * sumU := rfl
      rw [hz1_eq]; exact (hdiff_κ1.mul hdiff_κ2η).mul hdiff_sumU
    have hdiff_z2 : Differentiable ℝ z.2 := by
      have hz2_eq : z.2 = kappa1Cutoff C.Xc * sumV := rfl
      rw [hz2_eq]; exact hdiff_κ1.mul hdiff_sumV
    -- Derivative bounds for `kappa1Cutoff` and `kappa2Cutoff ∘ etaCoord`
    have hκ1'_bd : ∀ x, |deriv (kappa1Cutoff C.Xc) x| ≤ Cst := by
      intro x
      have hd : HasDerivAt (kappa1Cutoff C.Xc) (deriv smoothTransition (C.Xc + 1 - x) * (-1)) x := by
        unfold kappa1Cutoff
        exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x
          ((hasDerivAt_id x).const_sub (C.Xc + 1))
      rw [hd.deriv, mul_neg_one, abs_neg]; exact hCst _
    have hκ2'_bd : ∀ x, |deriv (fun t => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (t - 1))) x| ≤ Cst * P₀ := by
      intro x
      have hlin : HasDerivAt (fun t => 2 * (C.Kf * Real.log P₀) + 1 - (innerC0 + P₀ * (t - 1))) (-P₀) x := by
        have h1 : HasDerivAt (fun t => innerC0 + P₀ * (t - 1)) P₀ x := by
          have := ((hasDerivAt_id x).sub_const 1).const_mul P₀ |>.const_add innerC0
          simpa using this
        exact h1.const_sub _
      have hd : HasDerivAt (fun t => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (t - 1)))
          (deriv smoothTransition (2 * (C.Kf * Real.log P₀) + 1 - (innerC0 + P₀ * (x - 1))) * (-P₀)) x := by
        unfold kappa2Cutoff
        exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x hlin
      rw [hd.deriv, abs_mul, abs_neg, abs_of_pos hP₀0]
      exact mul_le_mul_of_nonneg_right (hCst _) hP₀0.le
    have hlogP₀_pos : 0 < Real.log P₀ := by linarith only [hlogP₀_ge3]
    have hCK_pos : 0 < C.K := by linarith only [C.hK_ge_Kf, C.hKf]
    -- Strip `|η| ≤ Kbig * log P₀` bounds on `sumU, sumV, deriv sumU, deriv sumV` (using `S0_sum`!)
    have hSum_strip : ∀ x ≥ 0, |etaCoord P₀ x| ≤ Kbig * Real.log P₀ →
        |sumU x| + |sumV x| + P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) ≤ S0_sum := by
      intro x hx hη
      have hη_amp : |etaCoord P₀ x| ≤ Cbig.K * Real.log P₀ := by
        rw [cutsDataWithKKinM_K]
        exact hη.trans (mul_le_mul_of_nonneg_right (by linarith only) (Real.log_nonneg hP₀1.le))
      have hb1 := hFr1_strip x hx hη
      have hb2 := hFr2_strip x hx hη
      have hb3 := hFa_strip x hx hη
      have hb4 := hAmp_strip x hx hη_amp
      have hsc1 : Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1| ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 := by
        unfold colScale; dsimp only
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN0_ge.2.1
          hϖ1_nn) (abs_nonneg _)
      have hsc2 : Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2| ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 := by
        unfold colScale; dsimp only
        have h1 : Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np ≤ N0_scale.eval a₀ :=
          ((mul_le_mul_of_nonneg_left hϖ2_le (Nfr.eval_nonneg ha₀0.le)).trans (le_of_eq (by ring))).trans hN0_ge.2.2.1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have hsc3 : Nfa.eval a₀ * P₀ ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast := by
        unfold colScale; dsimp only; exact mul_le_mul_of_nonneg_right hN0_ge.2.2.2.1 hP₀0.le
      have hsc4 : Namp.eval a₀ / P₀ ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp := by
        unfold colScale; dsimp only; exact div_le_div_of_nonneg_right hN0_ge.2.2.2.2 hP₀0.le
      have htU : |sumU x| ≤ |α 0| * |S₀.chiU .frame1 x| + |α 1| * |S₀.chiU .frame2 x| +
          |α 2| * |S₀.chiU .fast x| + |α 3| * |S₀.chiU .amp x| :=
        abs_sum4_le _ _ _ _ _ _ _ _
      have htV : |sumV x| ≤ |α 0| * |S₀.chiV .frame1 x| + |α 1| * |S₀.chiV .frame2 x| +
          |α 2| * |S₀.chiV .fast x| + |α 3| * |S₀.chiV .amp x| :=
        abs_sum4_le _ _ _ _ _ _ _ _
      have htU' : |deriv sumU x| ≤ |α 0| * |deriv (S₀.chiU .frame1) x| + |α 1| * |deriv (S₀.chiU .frame2) x| +
          |α 2| * |deriv (S₀.chiU .fast) x| + |α 3| * |deriv (S₀.chiU .amp) x| := by
        rw [hderiv_sumU x]; exact abs_sum4_le _ _ _ _ _ _ _ _
      have htV' : |deriv sumV x| ≤ |α 0| * |deriv (S₀.chiV .frame1) x| + |α 1| * |deriv (S₀.chiV .frame2) x| +
          |α 2| * |deriv (S₀.chiV .fast) x| + |α 3| * |deriv (S₀.chiV .amp) x| := by
        rw [hderiv_sumV x]; exact abs_sum4_le _ _ _ _ _ _ _ _
      have hP' := mul_le_mul_of_nonneg_left (add_le_add htU' htV') (inv_nonneg.mpr hP₀0.le)
      have hm1 := mul_le_mul_of_nonneg_left (hb1.trans hsc1) (abs_nonneg (α 0))
      have hm2 := mul_le_mul_of_nonneg_left (hb2.trans hsc2) (abs_nonneg (α 1))
      have hm3 := mul_le_mul_of_nonneg_left (hb3.trans hsc3) (abs_nonneg (α 2))
      have hm4 := mul_le_mul_of_nonneg_left (hb4.trans hsc4) (abs_nonneg (α 3))
      have hL : |sumU x| + |sumV x| + P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) ≤
          |α 0| * (|S₀.chiU .frame1 x| + |S₀.chiV .frame1 x| + P₀⁻¹ * (|deriv (S₀.chiU .frame1) x| + |deriv (S₀.chiV .frame1) x|)) +
          |α 1| * (|S₀.chiU .frame2 x| + |S₀.chiV .frame2 x| + P₀⁻¹ * (|deriv (S₀.chiU .frame2) x| + |deriv (S₀.chiV .frame2) x|)) +
          |α 2| * (|S₀.chiU .fast x| + |S₀.chiV .fast x| + P₀⁻¹ * (|deriv (S₀.chiU .fast) x| + |deriv (S₀.chiV .fast) x|)) +
          |α 3| * (|S₀.chiU .amp x| + |S₀.chiV .amp x| + P₀⁻¹ * (|deriv (S₀.chiU .amp) x| + |deriv (S₀.chiV .amp) x|)) :=
        (add_le_add (add_le_add htU htV) hP').trans (le_of_eq (by ring))
      exact hL.trans (add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4)
    -- Helper `S0_sum` scale comparisons (reused across `(b)`, `(c)`, `(e)`, `(g)`)
    have hsc_N0 :
        Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1| ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 ∧
        Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2| ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 ∧
        Nfa.eval a₀ * P₀ ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast ∧
        Namp.eval a₀ / P₀ ≤
          colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold colScale; dsimp only
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN0_ge.2.1
          hϖ1_nn) (abs_nonneg _)
      · unfold colScale; dsimp only
        have h1 : Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np ≤ N0_scale.eval a₀ :=
          ((mul_le_mul_of_nonneg_left hϖ2_le (Nfr.eval_nonneg ha₀0.le)).trans (le_of_eq (by ring))).trans hN0_ge.2.2.1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · unfold colScale; dsimp only; exact mul_le_mul_of_nonneg_right hN0_ge.2.2.2.1 hP₀0.le
      · unfold colScale; dsimp only; exact div_le_div_of_nonneg_right hN0_ge.2.2.2.2 hP₀0.le
    -- (b) Cold `[0, xc]` bounds via `adm_cold_part`
    obtain ⟨hCold_S0, hPart_b⟩ := adm_cold_part
      (ν := ν) (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (Kbig := Kbig) (CbigK := Cbig.K)
      (a₀ := a₀) (P₀ := P₀) (μ₀ := μ₀) (Δ₀ := Δ₀) (Np_a := Np.eval a₀)
      (Namp_a := Namp.eval a₀) (Nfa_a := Nfa.eval a₀) (Nm_a := Nmult.eval a₀)
      (S0_sum := S0_sum) (epsStar := epsStar)
      (α0 := α 0) (α1 := α 1) (α2 := α 2) (α3 := α 3)
      (θ0 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1|)
      (θ1 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2|)
      (cs0 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1)
      (cs1 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2)
      (cs2 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast)
      (cs3 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp)
      (z1 := z.1) (z2 := z.2) (sumU := sumU) (sumV := sumV) (d0 := d₀)
      (u0 := S₀.chiU .frame1) (u1 := S₀.chiU .frame2) (u2 := S₀.chiU .fast) (u3 := S₀.chiU .amp)
      (v0 := S₀.chiV .frame1) (v1 := S₀.chiV .frame2) (v2 := S₀.chiV .fast) (v3 := S₀.chiV .amp)
      C.five_lt_Xc C.hKf hP₀0 hμ₀0 hNp_pos (Namp.eval_nonneg ha₀0.le) (Nfa.eval_nonneg ha₀0.le)
      hlogP₀_pos hKbig_pos hCK_pos hCbigK_nn hxc_lt1 hxc_Cbig_le_xcbig
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hderiv_sumU hderiv_sumV rfl hS0_nn hEps_eq
      hNm.ge1 hNm.np3 hsc_N0.1 hsc_N0.2.1 hsc_N0.2.2.1 hsc_N0.2.2.2
      (hcs_N0_nn .frame1) (hcs_N0_nn .frame2) (hcs_N0_nn .fast) hd₀_nn
      (fun x hx => (hFr1_cold x hx).2) (fun x hx => (hFr2_cold x hx).2)
      (fun x hx => ⟨(hFa_cold x hx).2.2.1, (hFa_cold x hx).2.2.2.1, (hFa_cold x hx).2.2.2.2⟩)
      (fun x hx => (hAmp_cold x hx).2) hAmp_strip hSum_strip hgwNu_edge hgw_edge
    -- (c) Strip `|η| ≤ Z₀` via `adm_strip_part`
    obtain ⟨hStrip_S0, hPart_c⟩ := adm_strip_part
      (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (Kbig := Kbig) (P₀ := P₀) (Δ₀ := Δ₀)
      (Cst := Cst) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀) (S0_sum := S0_sum) (epsStar := epsStar)
      (z1 := z.1) (z2 := z.2) (sumU := sumU) (sumV := sumV)
      hP₀0 hP₀1 hCst_pos hK_le_Kbig hS0_nn hEps_nn hΔ₀_pos hNm.ge1 hNm.cst3 hNout_ge1 hEps_eq
      rfl rfl hdiff_κ1 hdiff_κ2η hdiff_sumU hdiff_sumV hκ1'_bd hκ2'_bd hSum_strip
    -- (d) Hot fuel and `ηe ≤ η → z.1 x = 0`
    have hZu_zero_ηe : ∀ x ≥ 0, ηe ≤ etaCoord P₀ x → z.1 x = 0 := fun x _ hη =>
      familyZ_hot_fuel_zero PF C β₀ hβ₀ α (by unfold ηe at hη; linarith only [hη])
    have hPart_d : ∀ x ≥ 0, 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ x → z.1 x = 0 :=
      fun x hx hη => hZu_zero_ηe x hx (by unfold ηe; linarith only [hη])
    -- (e) Hot temperature `x ≥ xZ` via `adm_hot_part`
    have hϖ2_nn : 0 ≤ frameVarpi ν β₀ (S₀.eig .frame2) Np := by
      unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg hNp_pos.le hP₀0.le) _
    have hxZ_nn : 0 ≤ xZ := by
      have h1' : xc ≤ xZ := cutPoint_mono hP₀1.le (by linarith only [hCK_pos])
      linarith only [hxc_Cbig_ge12, hxc_Cbig_le_xcbig, hxc_big_le_xc, h1']
    obtain ⟨hHotV_S0, hPart_e1, hPart_e2⟩ := adm_hot_part
      (Xc := C.Xc) (K := C.K) (Kbig := Kbig) (CbigK := Cbig.K) (CX := CX)
      (a₀ := a₀) (P₀ := P₀) (Δ₀ := Δ₀) (Cst := Cst) (c₂ := c₂)
      (Nfa_a := Nfa.eval a₀) (Namp_a := Namp.eval a₀) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀)
      (S0_sum := S0_sum) (epsStar := epsStar)
      (α0 := α 0) (α1 := α 1) (α2 := α 2) (α3 := α 3)
      (θ0 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1|)
      (θ1 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2|)
      (cs0 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1)
      (cs1 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2)
      (cs2 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast)
      (cs3 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp)
      (z2 := z.2) (sumU := sumU) (sumV := sumV) (u3 := S₀.chiU .amp)
      (v0 := S₀.chiV .frame1) (v1 := S₀.chiV .frame2) (v2 := S₀.chiV .fast) (v3 := S₀.chiV .amp)
      ha₀0 hP₀0 hP₀1 hCst_pos hc₂_pos rfl hCX_ge7 (Nfa.eval_nonneg ha₀0.le) (Namp.eval_nonneg ha₀0.le)
      hlogP₀_pos hKbig_pos hCK_pos hCbigK_nn hxZ_nn hxZbig_le_xZCbig hgap_le hgap_Cbig_le hc2_decay
      rfl hS0_nn hEps_nn hΔ₀_pos hEps_eq hNm.cx3 hNm.cx3_pure hNout_ge1
      hsc_N0.1 hsc_N0.2.1 hsc_N0.2.2.1 hsc_N0.2.2.2
      (mul_nonneg (mul_nonneg (Nfr.eval_nonneg ha₀0.le) hϖ1_nn) (abs_nonneg _))
      (mul_nonneg (mul_nonneg (Nfr.eval_nonneg ha₀0.le) hϖ2_nn) (abs_nonneg _))
      rfl (fun x hx => familyZ_far_temp_zero PF C β₀ hβ₀ α hx)
      (fun x hx => familyZ_deriv_far_temp_zero PF C β₀ hβ₀ α hx (hdiff_z2 x))
      hdiff_κ1 hdiff_sumV hκ1'_bd (fun _ => rfl) hderiv_sumV hSum_strip hAmp_strip
      (fun x hx => (hFr1_hot x hx).1) (fun x hx => (hFr2_hot x hx).1)
      (fun x hx => ⟨(hFa_hot x hx).1, (hFa_hot x hx).2.1⟩) hAmp_hot
    -- (a) Relative fuel bound + admissibility & caps via `adm_sign_cap_part`
    have hSumU_rel : ∀ x ≥ 0, etaCoord P₀ x ≤ Ke * Real.log P₀ →
        |sumU x| ≤ epsStar * Δ₀ * (1 + 2 * Ke * a₀ + η₀_rel) * f₀ x := by
      intro x hx hη_Ke
      have h1_le_K : ∀ t : ℝ, t ≤ Ke * Real.log P₀ → 1 + t ≤ 1 + 2 * Ke * a₀ + η₀_rel := fun t ht => by
        have h1' := mul_le_mul_of_nonneg_left hlogP₀_le hKe_pos.le
        have e : Ke * (2 * a₀) = 2 * Ke * a₀ := by ring
        linarith only [ht, h1', e, hη₀_nn]
      have hbound_i : ∀ i ∈ selectedModes,
          |S₀.chiU i x| ≤ colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i *
            (1 + 2 * Ke * a₀ + η₀_rel) * f₀ x := by
        intro i hi
        have hNrel_le_Nout : Nrel.eval a₀ ≤ Nout.eval a₀ := by
          rw [hNout_all a₀]
          exact hNm.rel.trans (le_mul_of_one_le_right (Nmult.eval_nonneg ha₀0.le) hN0_ge.1)
        have hcs_le : colScale ν β₀ Np Nrel (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i ≤
            colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) i := by
          cases i <;> unfold colScale <;> dsimp only
          · exact div_le_div_of_nonneg_right hNrel_le_Nout hP₀0.le
          · exact div_le_div_of_nonneg_right hNrel_le_Nout hP₀0.le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNrel_le_Nout hϖ1_nn) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right hNrel_le_Nout (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right hNrel_le_Nout hP₀0.le
        have hrel := hRel₀ i hi
        rcases le_total (etaCoord P₀ x) η₀_rel with hle | hge
        · have h2' : 1 ≤ 1 + 2 * Ke * a₀ + η₀_rel := by
            have := mul_nonneg hKe_pos.le ha₀0.le; linarith only [this, hη₀_nn]
          exact (hrel.2 x hx hle).trans (mul_le_mul_of_nonneg_right
            (hcs_le.trans (le_mul_of_one_le_right (hcs_Nout_nn i) h2')) (hAux_fnn x hx))
        · exact (hrel.1 x hx hge hη_Ke).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hcs_le (h1_le_K _ hη_Ke) (by linarith only [hge, hη₀_nn]) (hcs_Nout_nn i)) (hAux_fnn x hx))
      have m0 := mul_le_mul_of_nonneg_left (hbound_i .frame1 (by simp [selectedModes])) (abs_nonneg (α 0))
      have m1 := mul_le_mul_of_nonneg_left (hbound_i .frame2 (by simp [selectedModes])) (abs_nonneg (α 1))
      have m2 := mul_le_mul_of_nonneg_left (hbound_i .fast (by simp [selectedModes])) (abs_nonneg (α 2))
      have m3 := mul_le_mul_of_nonneg_left (hbound_i .amp (by simp [selectedModes])) (abs_nonneg (α 3))
      have heq_e : epsStar * Δ₀ =
          |α 0| * colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
          |α 1| * colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
          |α 2| * colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
          |α 3| * colScale ν β₀ Np Nout (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp := by
        rw [hEps_eq, hθ_ratio .frame1, hθ_ratio .frame2, hθ_ratio .fast, hθ_ratio .amp]
        unfold S0_sum; ring
      rw [heq_e]
      exact (abs_sum4_le _ _ _ _ _ _ _ _).trans ((add_le_add (add_le_add (add_le_add m0 m1) m2) m3).trans (le_of_eq (by ring)))
    obtain ⟨hFuel_rel, hAdmiss_F0, hAdmiss_T0⟩ := adm_sign_cap_part
      (ν := ν) (ρ := ρ) (R := C.R) (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (Kminus := C.Kminus) (Kplus := C.Kplus) (χ := χ)
      (β₀ := β₀) (K₀ := K₀) (h₀ := y₀.h) (a₀ := a₀) (P₀ := P₀) (Δ₀ := Δ₀)
      (Cbd_base := Cbd_base) (Ke := Ke) (η₀_rel := η₀_rel)
      (Np_a := Np.eval a₀) (N0_a := N0_scale.eval a₀) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀)
      (Naux_a := Naux.eval a₀) (Nsc_a := _N0_sc.eval a₀) (Nlay_a := Nlay.eval a₀)
      (Ndom_a := Ndom.eval a₀) (Ndec_a := Ndec.eval a₀) (CρK := CρK) (M0_a := M₀.eval a₀)
      (CX := CX) (S0_sum := S0_sum) (epsStar := epsStar)
      (F₀ := F₀) (T₀ := T₀) (z1 := z.1) (z2 := z.2) (sumU := sumU) (f0 := f₀) (d0 := d₀) (y₀ := y₀)
      hν0 hρ hρR hp_gt1 C.hR_pos hχ hβ₀_pos hK₀_pos C.hKminus_pos C.hKmp hKhi
      ha₀0 hP₀0 hP₀1 hΔ₀_pos hCbd_base_pos hKe_pos rfl hη₀_nn hlogP₀_ge3
      hNp_pos (M₀.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le) (_N0_sc.eval_nonneg ha₀0.le) (Nlay.eval_nonneg ha₀0.le)
      hN0_ge.1 (Nmult.eval_nonneg ha₀0.le) hNm.sc hNm.lay hNm.cx3_pure
      (hNout_all a₀) hNout_ge1 (hNdom_all a₀) rfl hCρK_ge1 (hNdec_all a₀) hdec_le1 hP₀_le_Nlayβ
      hS0_nn hS0_le_8N hEps_eq hNout_Δ_small rfl
      (fun x => by unfold d₀ refDepth ChartState.yh; dsimp only [y₀, initStateOfAlpha]; ring) hd₀_nn hAux_fnn hSc_Wh
      (fun x hx => hAux_yh K₀ ⟨hKlo, hKhi⟩ y₀.h hh0_bd.2 x hx)
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (hAux_sm α hα).1 (hAux_sm α hα).2 hInit_cap hInit_T0_nn
      hSumU_rel hZu_zero_ηe (fun x hx => (hPart_b x hx).1) (fun x hx hη => (hPart_c x hx hη).1)
      (fun x hx => (hHotV_S0.1 x hx).1) hHotV_S0.2.2
    -- (f) Augmented form from `uc8_familylemma_statement'` (`hbox_fam`) + `hb0_Nout`
    obtain ⟨_, hpin0, hG0, hNeg_u0, hNeg_Qu0, _, _, _, _, hI0, _⟩ := hbox_fam α hα
    -- (g) Continuity + Gaussian bounds via `adm_gauss_g12_part` & `adm_gauss_g3_part`
    have hcont_z1 : Continuous z.1 := hdiff_z1.continuous
    have hcont_z2 : Continuous z.2 := hdiff_z2.continuous
    have hcont_dz1 : Continuous (deriv z.1) := by
      have hz1_eq : z.1 = fun x => kappa1Cutoff C.Xc x *
          kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1)) * sumU x := rfl
      rw [hz1_eq]
      have hc1 : ContDiff ℝ 1 (kappa1Cutoff C.Xc) := ((isKappa1_kappa1Cutoff C.Xc).1).of_le (by simp)
      have hc2 : ContDiff ℝ 1 (fun x => kappa2Cutoff (C.Kf * Real.log P₀) (innerC0 + P₀ * (x - 1))) :=
        (((isKappa2_kappa2Cutoff (C.Kf * Real.log P₀)).1).of_le (by simp)).comp
          (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      have hcU : ContDiff ℝ 1 sumU := by
        show ContDiff ℝ 1 (fun x => α 0 * S₀.chiU .frame1 x + α 1 * S₀.chiU .frame2 x +
          α 2 * S₀.chiU .fast x + α 3 * S₀.chiU .amp x)
        exact (((contDiff_const.mul (hAux_cd .frame1 (by simp [selectedModes])).1).add
          (contDiff_const.mul (hAux_cd .frame2 (by simp [selectedModes])).1)).add
          (contDiff_const.mul (hAux_cd .fast (by simp [selectedModes])).1)).add
          (contDiff_const.mul (hAux_cd .amp (by simp [selectedModes])).1)
      exact (contDiff_one_iff_deriv.mp ((hc1.mul hc2).mul hcU)).2
    have hcont_dz2 : Continuous (deriv z.2) := by
      have hz2_eq : z.2 = fun x => kappa1Cutoff C.Xc x * sumV x := rfl
      rw [hz2_eq]
      have hc1 : ContDiff ℝ 1 (kappa1Cutoff C.Xc) := ((isKappa1_kappa1Cutoff C.Xc).1).of_le (by simp)
      have hcV : ContDiff ℝ 1 sumV := by
        show ContDiff ℝ 1 (fun x => α 0 * S₀.chiV .frame1 x + α 1 * S₀.chiV .frame2 x +
          α 2 * S₀.chiV .fast x + α 3 * S₀.chiV .amp x)
        exact (((contDiff_const.mul (hAux_cd .frame1 (by simp [selectedModes])).2).add
          (contDiff_const.mul (hAux_cd .frame2 (by simp [selectedModes])).2)).add
          (contDiff_const.mul (hAux_cd .fast (by simp [selectedModes])).2)).add
          (contDiff_const.mul (hAux_cd .amp (by simp [selectedModes])).2)
      exact (contDiff_one_iff_deriv.mp (hc1.mul hcV)).2
    obtain ⟨hPart_g1, hPart_g2⟩ := adm_gauss_g12_part
      (ν := ν) (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (CX := CX) (Cst := Cst)
      (a₀ := a₀) (P₀ := P₀) (μ₀ := μ₀) (Δ₀ := Δ₀) (Np_a := Np.eval a₀)
      (N0_a := N0_scale.eval a₀) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀)
      (S0_sum := S0_sum) (epsStar := epsStar) (z1 := z.1) (z2 := z.2)
      hν0 hν2 C.five_lt_Xc rfl hCX_ge7 (by linarith only [ha₀50]) ha₀0 hP₀0 hP₀1 hμ₀0 hCst_pos hNp_pos hΔ₀_pos
      hS0_nn hEps_nn hEps_eq hN0_ge.1 (Nmult.eval_nonneg ha₀0.le) (hNout_all a₀) hNout_ge1
      hNm.cst3 hNm.cx3 hNm.npAdd hNm.g1 hxc_lt1 (hxZ_le_xZbig.trans hxZbig_le2) hηe_lt_Z₀
      hH_gw1 hH_Pgw1 hmu_div_gwNu1
      (fun x hx => hgw_edge x ((hxc_Cbig_le_xcbig.trans hxc_big_le_xc).trans hx))
      hcont_dz1 hcont_dz2
      (fun x hη => familyZ_deriv_hot_fuel_zero PF C β₀ hβ₀ α hP₀0 (by linarith only [hη]) (hdiff_z1 x))
      (fun x hx => familyZ_deriv_far_temp_zero PF C β₀ hβ₀ α hx (hdiff_z2 x))
      (fun x hx => (hPart_b x hx).2) (fun x hx hη => (hStrip_S0 x hx hη).2)
      (fun x hx => (hHotV_S0.1 x hx).2) hHotV_S0.2.1
    have hPart_g3 : x2Norm a₀ z.1 z.2 ≤ Nout.eval a₀ * P₀ * Δ₀ := adm_gauss_g3_part
      (ν := ν) (Xc := C.Xc) (K := C.K) (Kf := C.Kf) (Kbig := Kbig) (CbigK := Cbig.K) (CX := CX)
      (a₀ := a₀) (P₀ := P₀) (μ₀ := μ₀) (Δ₀ := Δ₀) (Np_a := Np.eval a₀)
      (N0_a := N0_scale.eval a₀) (Nm_a := Nmult.eval a₀) (Nout_a := Nout.eval a₀)
      (Nsc_a := _N0_sc.eval a₀) (Naux_a := Naux.eval a₀) (S0_sum := S0_sum)
      (α0 := α 0) (α1 := α 1) (α2 := α 2) (α3 := α 3)
      (θ0 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame1) Np * |S₀.pinCoeff .frame1|)
      (θ1 := Nfr.eval a₀ * frameVarpi ν β₀ (S₀.eig .frame2) Np * |S₀.pinCoeff .frame2|)
      (θ2 := Nfa.eval a₀ * P₀) (θ3 := Namp.eval a₀ / P₀)
      (cs0 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1)
      (cs1 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2)
      (cs2 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast)
      (cs3 := colScale ν β₀ Np N0_scale (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp)
      (z1 := z.1) (z2 := z.2) (sumU := sumU) (f0 := f₀) (d0 := d₀)
      (u0 := S₀.chiU .frame1) (u1 := S₀.chiU .frame2) (u2 := S₀.chiU .fast) (u3 := S₀.chiU .amp)
      hν0 C.five_lt_Xc rfl hCX_ge7 ha₀0 hP₀0 hP₀1 hNp_pos (_N0_sc.eval_nonneg ha₀0.le) (Naux.eval_nonneg ha₀0.le)
      (N0_scale.eval_nonneg ha₀0.le) hΔ₀_pos hKbig_pos hK_le_Kbig hxc_Cbig_ge12 hxc_Cbig_le_xcbig
      hxc_big_le_xc hxc_lt1 hηe_lt_Z₀ rfl hS0_nn hS0_le_8N (hNout_all a₀) hNm.g3
      hsc_N0.1 hsc_N0.2.1 hsc_N0.2.2.1 hsc_N0.2.2.2
      (hcs_N0_nn .frame1) (hcs_N0_nn .frame2) (hcs_N0_nn .fast) (hcs_N0_nn .amp) hmu_div_gwNu1
      rfl (fun _ => rfl) hdiff_z1 hcont_z1 hcont_z2
      (fun x hx => ⟨familyZ_far_fuel_zero PF C β₀ hβ₀ α hx, familyZ_far_temp_zero PF C β₀ hβ₀ α hx⟩)
      hAux_fnn (fun x hx => (hH_f x hx).2.1.trans (hH_f x hx).2.2)
      (fun x hx => ⟨(hFr1_cold x ⟨hx.1, hx.2.trans hxc_Cbig_le_xcbig⟩).1,
        (hFr2_cold x ⟨hx.1, hx.2.trans hxc_Cbig_le_xcbig⟩).1,
        (hFa_cold x ⟨hx.1, hx.2.trans hxc_Cbig_le_xcbig⟩).2.1, (hAmp_cold x hx).1⟩)
      (fun x hx hη => by
        have hst := hSum_strip x hx hη
        have h1 : 0 ≤ |sumV x| := abs_nonneg _
        have h2 : 0 ≤ P₀⁻¹ * (|deriv sumU x| + |deriv sumV x|) := by positivity
        linarith only [hst, h1, h2])
      hZu_zero_ηe (fun x hx => ⟨(hCold_S0 x hx).1, (hCold_S0 x hx).2.1⟩)
      (fun x hx hη => (hStrip_S0 x hx hη).1) (fun x hx => (hHotV_S0.1 x hx).1)
      (fun x hx => by
        have hyh_bd : |y₀.yh ν x| ≤ Naux.eval a₀ * P₀ := hAux_yh K₀ ⟨hKlo, hKhi⟩ y₀.h hh0_bd.2 x hx
        have heq : d₀ x = (sSup (profW ν β₀ '' Ici 0) - y₀.Wh) - y₀.yh ν x := by
          unfold d₀ refDepth ChartState.yh; dsimp only [y₀, initStateOfAlpha]; ring
        have h2' : 1 + _N0_sc.eval a₀ ≤ (1 + _N0_sc.eval a₀) * P₀ :=
          le_mul_of_one_le_right (by linarith only [_N0_sc.eval_nonneg ha₀0.le]) hP₀1.le
        rw [heq]; linarith only [(abs_le.mp hSc_Wh).2, (abs_le.mp hyh_bd).1, h2'])
    -- Assemble all conjuncts `(a)`–`(g)` of `rc9_admissible_statement'`!
    exact ⟨hAdmiss_F0.1, hAdmiss_T0.1, fun X => ⟨hAdmiss_F0.2 X, hAdmiss_T0.2 X⟩,
      hFuel_rel, hZu_zero_ηe, hPart_b, hPart_c, hPart_d,
      hPart_e1, hPart_e2, hHotV_S0.2.2,
      hpin0, hG0, hb0_Nout, hNeg_u0, hNeg_Qu0, hI0,
      hPart_g1, hPart_g2, hPart_g3⟩

/-- **Theorem `rc9:admissible` (#68, paper line 29826 — consumed by `theoremA_of_partVII'`):**
chains within-track `rc9_layer_proved'` (`DynVIIC2`), `rc9_Qfree_of`, `rc9_frames_of`, `rc9_amp_of`
(`DynVIIC3`), `rc9_fast_of`, `rc9_relfour_of` (`DynVIIC4`), leaving only cross-track statements
`filteredprepv6:pinned`, `filteredprepv6:columns`, `coldtrajv5:scalarcut`,
`hottempv5:initialdata`, `uc8:fastcol`, `uc8:familylemma`, and literal `Need.*` inputs. -/
theorem rc9_admissible_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hPin : ∀ C' : CutsData, filteredprepv6_pinned_statement' PF C')
    (hCols : ∀ C' : CutsData, filteredprepv6_columns_statement' PF C')
    (hScalarCut : coldtrajv5_scalarcut_statement' ν ρ C.Kminus C.Kplus)
    (hInitData : hottempv5_initialdata_statement' ν ρ C.Kminus C.Kplus C.R χ)
    (hFastCol : uc8_fastcol_statement' PF)
    (hFamLemma : uc8_familylemma_statement' PF ρ C χ)
    (hQIn : Need.QfreeInputs PF)
    (hFrAux : Need.FrameAuxInputs PF)
    (hFLIn : Need.FastLocInputs PF)
    (hFaIn : Need.FastFaInputs PF)
    (hAmpIn : ∀ C' : CutsData, Need.AmpColumnInputs PF C')
    (hRelIn : Need.RelFourInputs PF)
    (hAdmIn : Need.AdmissibleInputs PF ρ C χ) :
    rc9_admissible_statement' PF ρ C χ :=
  rc9_admissible_of_cols PF ρ C χ
    (rc9_Qfree_of PF hQIn)
    (rc9_frames_of PF hQIn hFrAux)
    (rc9_fast_of PF hFastCol hQIn hFLIn hFaIn)
    (fun C' => rc9_amp_of PF C' (hPin C') (hCols C') (hAmpIn C'))
    (rc9_relfour_of PF hPin hCols hFastCol hQIn hFrAux hFLIn hFaIn hAmpIn hRelIn)
    hScalarCut hInitData hFastCol hFamLemma hAdmIn

end ThermoBlowup.Dyn.VIIC

