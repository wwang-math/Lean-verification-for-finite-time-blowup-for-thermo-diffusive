/-
Copyright (c) 2026. All rights reserved.

# Track A, File 8c: Canonical Modal Physical Source Columns & `modal_own_envelopes_family`

Helper module for `ThermoBlowup.ActualK8` (`mixedsourcev4:theorem`, `:unnormalized`, `:Mkernel`),
providing:
- Real physical components `srcMS_u/v`, `srcMA_u/v`, `srcDMS_u/v`, `srcDMA_u/v`, `srcDWS_u/v`,
  `srcDWA_u/v`, `srcPhiS_u/v`, `srcPhiA_u/v`, `srcWS_u/v`, `srcWA_u/v`,
- Compact eigenmode `formNormSq` bound (`eigen_formNormSq_of_bundle'`) and modal-column assembly
  (`modal_build_mode`, `modal_strip_at_point`, `modal_own_at_point`),
- `modal_own_envelopes_family`.
-/
import ThermoBlowup.ActualK8b
import ThermoBlowup.Canon6

open Real Complex MeasureTheory Set Filter Topology Metric
open ThermoBlowup.CentralSp ThermoBlowup.Wave2 ThermoBlowup.BurnRows
open scoped ENNReal

namespace ThermoBlowup.Actual

/-! ### Section 0b: Named Modal Physical Source Columns -/

section NamedModalSources

variable (K K' : ℝ → ℝ → ℝ)

/-- Real physical components of `M_s(β) = Q_β φ̇_s(β)` on `[0, ∞)` (zero on `(-∞, 0)`). -/
noncomputable def srcMS_u (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.MS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re
  else 0

noncomputable def srcMS_v (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.MS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re
  else 0

/-- Real physical components of `M_amp(β) = Q_β φ̇_amp(β)` on `[0, ∞)` (zero on `(-∞, 0)`). -/
noncomputable def srcMA_u (ν N₀ β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.MA K K' ν N₀ β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re
  else 0

noncomputable def srcMA_v (ν N₀ β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.MA K K' ν N₀ β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re
  else 0

/-- Real physical components of `D M_s(β) = -x ∂_x M_s(β)` on `[0, ∞)`. -/
noncomputable def srcDMS_u (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    -(x * (ouRepD h.2.2.2 (Canon.MS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re)
  else 0

noncomputable def srcDMS_v (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    -(x * (ouRepD h.2.2.2 (Canon.MS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re)
  else 0

/-- Real physical components of `D M_amp(β) = -x ∂_x M_amp(β)` on `[0, ∞)`. -/
noncomputable def srcDMA_u (ν N₀ β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    -(x * (ouRepD h.2.2.2 (Canon.MA K K' ν N₀ β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re)
  else 0

noncomputable def srcDMA_v (ν N₀ β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    -(x * (ouRepD h.2.2.2 (Canon.MA K K' ν N₀ β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re)
  else 0

/-- Real physical components of `D φ̇_s(β) = -x ∂_x W_s(β)` on `[0, ∞)`. -/
noncomputable def srcDWS_u (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    -(x * (ouRepD h.2.2.2 (Canon.WS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re)
  else 0

noncomputable def srcDWS_v (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    -(x * (ouRepD h.2.2.2 (Canon.WS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re)
  else 0

/-- Real physical components of `D φ̇_amp(β) = -x ∂_x W_amp(β)` on `[0, ∞)`. -/
noncomputable def srcDWA_u (ν N₀ β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    -(x * (ouRepD h.2.2.2 (Canon.WA K K' ν N₀ β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re)
  else 0

noncomputable def srcDWA_v (ν N₀ β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    -(x * (ouRepD h.2.2.2 (Canon.WA K K' ν N₀ β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re)
  else 0

/-- Real physical components of the static central modes `φ_s(β), φ_amp(β)` and their parameter
derivatives `W_s(β) = φ̇_s(β), W_amp(β) = φ̇_amp(β)` on `[0, ∞)` (for local strip & pin bounds). -/
noncomputable def srcPhiS_u (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.phiS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re
  else 0

noncomputable def srcPhiS_v (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.phiS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re
  else 0

noncomputable def srcPhiA_u (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.phiA K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re
  else 0

noncomputable def srcPhiA_v (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.phiA K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re
  else 0

noncomputable def srcWS_u (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.WS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re
  else 0

noncomputable def srcWS_v (ν β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.WS K K' ν β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re
  else 0

noncomputable def srcWA_u (ν N₀ β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.WA K K' ν N₀ β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).1 x).re
  else 0

noncomputable def srcWA_v (ν N₀ β : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ x ∧ 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β then
    (ouRep h.2.2.2 (Canon.WA K K' ν N₀ β h.2.1 h.2.2.1 h.2.2.2 : Canon.H2 (Canon.a K K' ν β)).2 x).re
  else 0

end NamedModalSources

/-! ### Section 2c: Eigenmode Energy & Modal Own-Profile Envelopes -/

section ModalOwnEnvelopes

variable {K K' : ℝ → ℝ → ℝ}

/-- `formNormSq` bound on `Canon.phiS` and `Canon.phiA` directly from `CanonCentralEnvAt`
(via `CentralSp.spatial_energy_and_dil_at` with zero forcing). High-degree powers `(a + 1) ^ 22`
and `M_base` are kept opaque during algebraic normalization so proof terms stay compact. -/
private lemma eigen_formNormSq_of_bundle' {ν N₀ K_strip H : ℝ}
    {K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ}
    {k_ld k_W k_H k_sp : ℕ} {β : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha : 0 < Canon.a K K' ν β} {Ps_dir : ℝ}
    (E : Canon.CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip) (H := H)
      K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp β hν1 hν2 ha Ps_dir)
    (hKs100 : 100 ≤ K_s) (hKH100 : 100 ≤ K_H) (hKH_s : K_s + 200 * (max (H + 5) 9 + 7) ≤ K_H)
    (hKH_50 : 50 * (max (H + 5) 9 + 11) ≤ K_H) (hH6 : 6 ≤ H)
    (hKN0 : 0 ≤ KN) (hNm0 : 0 ≤ N_mode) (hCh0 : 0 ≤ C_h) :
    let a := Canon.a K K' ν β
    let M_base : ℝ := (KN + 1 + N_mode + 3 * C_h + 1) * (a + 1) ^ 22
    let E_eig : ℝ := 500 ^ 2 * (K_H + 100) ^ 2 * (a + 1) ^ 4 * M_base ^ 2
    formNormSq ha (Canon.phiS K K' ν β hν1 hν2.le ha : X2Space a).1 ≤ E_eig ∧
    formNormSq ha (Canon.phiS K K' ν β hν1 hν2.le ha : X2Space a).2 ≤ E_eig ∧
    formNormSq ha (Canon.phiA K K' ν β hν1 hν2.le ha : X2Space a).1 ≤ E_eig ∧
    formNormSq ha (Canon.phiA K K' ν β hν1 hν2.le ha : X2Space a).2 ≤ E_eig := by
  intro a M_base E_eig
  have hPsf100 : 100 ≤ Ps_dir := E.hPs100.trans E.hPs_le_dir
  have hPsf0 : 0 < Ps_dir := by linarith only [hPsf100]
  have hT1 : 1 ≤ a + 1 := by linarith only [E.ha800]
  have hT0 : 0 < a + 1 := by linarith only [E.ha800]
  have hKs_le_KH : K_s ≤ K_H := by
    have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _; linarith only [hKH_s, this]
  have hlogP1 : 1 ≤ Real.log Ps_dir := by
    rw [Real.le_log_iff_exp_le hPsf0]; have := Real.exp_one_lt_d9; linarith only [this, hPsf100]
  have hMbase0 : 0 ≤ M_base := mul_nonneg (by linarith only [hKN0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
  have hfh_hot := CentralSp.directHyp_f_hot_le ha E.ha800 hν1 hν2 E.hDir hPsf100 E.hμ0 E.hμ1
    hKH100 hKH_50 E.hP_xh1 E.hP_xh32
  have hxs_le_xh : xof Ps_dir innerC0 (K_s * Real.log Ps_dir) ≤ xof Ps_dir innerC0 (K_H * Real.log Ps_dir) := by
    unfold xof
    have h1 := mul_le_mul_of_nonneg_right hKs_le_KH (by linarith only [hlogP1] : 0 ≤ Real.log Ps_dir)
    have h2 := div_le_div_of_nonneg_right (show K_s * Real.log Ps_dir - innerC0 ≤ K_H * Real.log Ps_dir - innerC0 by
      linarith only [h1]) hPsf0.le
    linarith only [h2]
  have hP_negH : Ps_dir ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPsf100]) (by linarith only [hH6])
  have hmode : ∀ (lam : ℝ) (φ : (ouDomain ha).prod (ouDomain ha)),
      |lam| ≤ 1 →
      Canon.L K K' ν β hν1 hν2.le ha φ = (lam : ℂ) • (φ : X2Space a) →
      ‖(φ : X2Space a)‖ ≤ (KN + 1) * (a + 1) ^ 2 →
      (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_dir →
        ‖ouRep ha (φ : X2Space a).1 (xof Ps_dir innerC0 η)‖ + ‖ouRep ha (φ : X2Space a).2 (xof Ps_dir innerC0 η)‖ +
        ‖ouRepD ha (φ : X2Space a).1 (xof Ps_dir innerC0 η) / (Ps_dir : ℂ)‖ +
        ‖ouRepD ha (φ : X2Space a).2 (xof Ps_dir innerC0 η) / (Ps_dir : ℂ)‖ ≤ N_mode * (a + 1) ^ 22) →
      (∀ x ≥ xof Ps_dir innerC0 (K_s * Real.log Ps_dir),
        ‖ouRep ha (φ : X2Space a).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRep ha (φ : X2Space a).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRepD ha (φ : X2Space a).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha (φ : X2Space a).2 x‖ ≤ C_h * (a + 1) ^ 22 * (|lam| + Ps_dir ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      formNormSq ha (φ : X2Space a).1 ≤ E_eig ∧ formNormSq ha (φ : X2Space a).2 ≤ E_eig := by
    intro lam φ hlam1 hφ_eig hφ_n hφ_m hφ_h4
    have hφ_norm_M : ‖(φ : X2Space a)‖ ≤ M_base := by
      have hp2 : (a + 1) ^ 2 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ hT1 (by norm_num)
      exact hφ_n.trans (mul_le_mul (by linarith only [hNm0, hCh0]) hp2 (pow_nonneg hT0.le 2)
        (by linarith only [hKN0, hNm0, hCh0]))
    have hφ_strip : ∀ x ∈ Icc (xof Ps_dir innerC0 (-(100 * Real.log Ps_dir)))
        (xof Ps_dir innerC0 (K_H * Real.log Ps_dir)),
        ‖ouRep ha (φ : X2Space a).1 x‖ ≤ M_base ∧ ‖ouRep ha (φ : X2Space a).2 x‖ ≤ M_base := by
      intro x hx
      rcases le_or_gt x (xof Ps_dir innerC0 (K_s * Real.log Ps_dir)) with hle | hgt
      · let η := innerC0 + Ps_dir * (x - 1)
        have hxη : x = xof Ps_dir innerC0 η := by simp only [η, xof]; field_simp [hPsf0.ne']; ring
        have hη_abs : |η| ≤ K_s * Real.log Ps_dir := by
          rw [abs_le]; constructor
          · have h1 := hx.1; unfold xof at h1
            have h3 := (div_le_iff₀ hPsf0).mp (show (-(100 * Real.log Ps_dir) - innerC0) / Ps_dir ≤ x - 1 by linarith only [h1])
            have h4 : 100 * Real.log Ps_dir ≤ K_s * Real.log Ps_dir :=
              mul_le_mul_of_nonneg_right hKs100 (by linarith only [hlogP1])
            simp only [η]; linarith only [h3, h4]
          · unfold xof at hle
            have h3 := (le_div_iff₀ hPsf0).mp (show x - 1 ≤ (K_s * Real.log Ps_dir - innerC0) / Ps_dir by linarith only [hle])
            simp only [η]; linarith only [h3]
        have hm := hφ_m η hη_abs; rw [← hxη] at hm
        have hNm_M : N_mode * (a + 1) ^ 22 ≤ M_base :=
          mul_le_mul_of_nonneg_right (by linarith only [hKN0, hCh0]) (pow_nonneg hT0.le 22)
        exact ⟨by linarith only [hm, hNm_M, norm_nonneg (ouRep ha (φ : X2Space a).2 x),
            norm_nonneg (ouRepD ha (φ : X2Space a).1 x / (Ps_dir : ℂ)),
            norm_nonneg (ouRepD ha (φ : X2Space a).2 x / (Ps_dir : ℂ))],
          by linarith only [hm, hNm_M, norm_nonneg (ouRep ha (φ : X2Space a).1 x),
            norm_nonneg (ouRepD ha (φ : X2Space a).1 x / (Ps_dir : ℂ)),
            norm_nonneg (ouRepD ha (φ : X2Space a).2 x / (Ps_dir : ℂ))]⟩
      · have hh := hφ_h4 x hgt.le
        have hx32 : x ≤ 3 / 2 := hx.2.trans E.hP_xh32
        have hx0 : 0 ≤ x := by linarith only [E.hP_s1, hgt]
        have h1x : 1 ≤ 1 + x := by linarith only [hx0]
        have h1x52 : 1 + x ≤ 3 := by linarith only [hx32]
        have hCh3 : 3 * C_h * (a + 1) ^ 22 ≤ M_base :=
          mul_le_mul_of_nonneg_right (by linarith only [hKN0, hNm0]) (pow_nonneg hT0.le 22)
        refine ⟨?_, ?_⟩
        · have h1 : (1 + x) ^ (1 / 2 : ℝ) ≤ 3 :=
            ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)).trans h1x52
          calc ‖ouRep ha (φ : X2Space a).1 x‖
              ≤ C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := hh.1
            _ ≤ C_h * (a + 1) ^ 22 * 1 * 3 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hP_negH (by positivity)) h1 (by positivity) (by positivity)
            _ = 3 * C_h * (a + 1) ^ 22 := by generalize (a + 1) ^ 22 = T22; ring
            _ ≤ M_base := hCh3
        · have h1 : (1 + x) ^ (1 / 4 : ℝ) ≤ 3 :=
            ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)).trans h1x52
          calc ‖ouRep ha (φ : X2Space a).2 x‖
              ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) := hh.2.1
            _ ≤ C_h * (a + 1) ^ 22 * 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 3 * C_h * (a + 1) ^ 22 := by generalize (a + 1) ^ 22 = T22; ring
            _ ≤ M_base := hCh3
    have hφ_hot : ∀ x ≥ xof Ps_dir innerC0 (K_H * Real.log Ps_dir),
        ‖ouRep ha (φ : X2Space a).1 x‖ ≤ M_base * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
        ‖ouRep ha (φ : X2Space a).2 x‖ ≤ M_base * (1 + x) ∧
        ‖(x : ℂ) * ouRepD ha (φ : X2Space a).1 x‖ ≤ M_base * (1 + x) ^ (5 / 4 : ℝ) ∧
        ‖(x : ℂ) * ouRepD ha (φ : X2Space a).2 x‖ ≤ M_base * (1 + x) := by
      intro x hx
      have hh := hφ_h4 x (hxs_le_xh.trans hx)
      have hx0 : 0 ≤ x := by linarith only [E.hP_xh1, hx]
      have h1x : 1 ≤ 1 + x := by linarith only [hx0]
      have h1x0 : 0 < 1 + x := by linarith only [hx0]
      have hCh_M : C_h * (a + 1) ^ 22 ≤ M_base :=
        mul_le_mul_of_nonneg_right (by linarith only [hKN0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
      have h2Ch_M : 2 * C_h * (a + 1) ^ 22 ≤ M_base :=
        mul_le_mul_of_nonneg_right (by linarith only [hKN0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
      have hx_rpow : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
        have h1 : (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) = (1 + x) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' h1x0.le (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0)]; congr 1; norm_num
        exact (mul_le_mul_of_nonneg_right (by linarith only : x ≤ 1 + x) (Real.rpow_nonneg h1x0.le _)).trans_eq h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hh.1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCh_M (Real.rpow_nonneg hPsf0.le _))
          (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)) (Real.rpow_nonneg h1x0.le _)
          (mul_nonneg hMbase0 (Real.rpow_nonneg hPsf0.le _)))
      · exact hh.2.1.trans (mul_le_mul hCh_M
          ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
          (Real.rpow_nonneg h1x0.le _) hMbase0)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        calc x * ‖ouRepD ha (φ : X2Space a).1 x‖
            ≤ x * (C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hh.2.2.1 hx0
          _ = C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by
              generalize (a + 1) ^ 22 = T22; ring
          _ ≤ M_base * 1 * (1 + x) ^ (5 / 4 : ℝ) :=
              mul_le_mul (mul_le_mul hCh_M hP_negH (Real.rpow_nonneg hPsf0.le _) hMbase0)
                (hx_rpow.trans (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)))
                (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _)) (mul_nonneg hMbase0 zero_le_one)
          _ = M_base * (1 + x) ^ (5 / 4 : ℝ) := by rw [mul_one]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        have hlp : |lam| + Ps_dir ^ (-H) ≤ 2 := by linarith only [hlam1, hP_negH]
        calc x * ‖ouRepD ha (φ : X2Space a).2 x‖
            ≤ x * (C_h * (a + 1) ^ 22 * (|lam| + Ps_dir ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hh.2.2.2 hx0
          _ = (C_h * (a + 1) ^ 22 * (|lam| + Ps_dir ^ (-H))) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by
              generalize (a + 1) ^ 22 = T22; ring
          _ ≤ (2 * C_h * (a + 1) ^ 22) * (1 + x) :=
              mul_le_mul (by
                have := mul_le_mul_of_nonneg_left hlp (mul_nonneg hCh0 (pow_nonneg hT0.le 22))
                linarith only [this])
                (hx_rpow.trans ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
                (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _)) (mul_nonneg (mul_nonneg zero_le_two hCh0) (pow_nonneg hT0.le 22))
          _ ≤ M_base * (1 + x) := mul_le_mul_of_nonneg_right h2Ch_M h1x0.le
    have heq0 : (lam : ℂ) • (φ : X2Space a) -
        coupledOp ha hν1 hν2.le (Canon.prof K K' ν β).Vm (Canon.prof K K' ν β).Bm
          ((Canon.prof K K' ν β).Cm (ν := ν) (by linarith only [hν1]))
          ((Canon.prof K K' ν β).Rm (ν := ν) (by linarith only [hν1])) φ = 0 := by
      change (lam : ℂ) • (φ : X2Space a) - Canon.L K K' ν β hν1 hν2.le ha φ = 0
      rw [hφ_eig, sub_self]
    have hEn := CentralSp.spatial_energy_and_dil_at
      (K_h := K_H) (H := H) (M_W := M_base) (M_h := M_base) (M_ord := 0) (M_φ := M_base)
      (M_Jc := 0) (M_Js := 0) (M_Jh := 0) (J := fun _ => 0)
      (Canon.prof K K' ν β) ha E.ha800 hν1 hν2 E.hDir rfl (fun _ _ => rfl) E.hPr_canon.2.1
      E.hPEc.continuousOn E.hE_pos hPsf100 hKH100 (by linarith only [hH6]) E.hμ0.le E.hμ1 hlam1
      hMbase0 hMbase0 le_rfl hMbase0 le_rfl le_rfl le_rfl
      (by linarith only [E.hP_xc_half]) (E.hP_xc_1.trans E.hP_xh1) E.hP_xh1 E.hP_xh32 E.hlogPs_le E.hP_aT
      E.hCq_strip E.hCq_cold hfh_hot φ φ 0 0
      (by rw [heq0, map_zero, add_zero]) hφ_norm_M hφ_norm_M (by rw [norm_zero])
      (by rw [map_zero]; exact (Lp.coeFn_zero ℂ 2 (ouMeasure a)).mono fun _ h => by rw [h, Pi.zero_apply, Complex.ofReal_zero])
      hφ_strip hφ_hot (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
    have hEtot_le : 2 * ((a + 12) * M_base ^ 2 + 120000 * (K_H + 100) * (a + 1) ^ 4 * M_base ^ 2 +
        4800 * M_base ^ 2 + 2 * M_base * 0 + 6 * 0 * (M_base ^ 2 + M_base ^ 2) +
        540 * (K_H + 100) * (a + 1) ^ 3 * 0 * M_base + 144 * 0 * M_base) ≤ E_eig := by
      dsimp only [E_eig]
      generalize M_base = M
      have hKH1 : 1 ≤ K_H + 100 := by linarith only [hKH100]
      have hKH_sq : K_H + 100 ≤ (K_H + 100) ^ 2 := le_self_pow₀ hKH1 two_ne_zero
      have ha12 : a + 12 + 4800 ≤ 10 * (K_H + 100) ^ 2 * (a + 1) ^ 4 := by
        have h1 : a + 12 + 4800 ≤ 10 * (a + 1) := by linarith only [E.ha800]
        have h2 : (a + 1) ≤ (a + 1) ^ 4 := le_self_pow₀ hT1 (by norm_num)
        have h3 : (1 : ℝ) ≤ (K_H + 100) ^ 2 := one_le_pow₀ hKH1
        calc a + 12 + 4800 ≤ 10 * (a + 1) := h1
          _ ≤ 10 * (a + 1) ^ 4 := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ ≤ 10 * ((K_H + 100) ^ 2 * (a + 1) ^ 4) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hT0.le 4) h3) (by norm_num)
          _ = 10 * (K_H + 100) ^ 2 * (a + 1) ^ 4 := by
              generalize (K_H + 100) ^ 2 = U; generalize (a + 1) ^ 4 = V; ring
      have hmid : 120000 * (K_H + 100) * (a + 1) ^ 4 ≤ 120000 * (K_H + 100) ^ 2 * (a + 1) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKH_sq (by norm_num)) (pow_nonneg hT0.le 4)
      have hcoef : 2 * (a + 12 + 120000 * (K_H + 100) * (a + 1) ^ 4 + 4800) ≤
          500 ^ 2 * (K_H + 100) ^ 2 * (a + 1) ^ 4 := by
        have h0 : 0 ≤ (K_H + 100) ^ 2 * (a + 1) ^ 4 := mul_nonneg (sq_nonneg _) (pow_nonneg hT0.le 4)
        linarith only [ha12, hmid, h0]
      have hfac := mul_le_mul_of_nonneg_right hcoef (sq_nonneg M)
      have hlhs : 2 * ((a + 12) * M ^ 2 + 120000 * (K_H + 100) * (a + 1) ^ 4 * M ^ 2 +
          4800 * M ^ 2 + 2 * M * 0 + 6 * 0 * (M ^ 2 + M ^ 2) +
          540 * (K_H + 100) * (a + 1) ^ 3 * 0 * M + 144 * 0 * M) =
          2 * (a + 12 + 120000 * (K_H + 100) * (a + 1) ^ 4 + 4800) * M ^ 2 := by
        generalize (K_H + 100) = U; generalize (a + 1) ^ 4 = V4; generalize (a + 1) ^ 3 = V3; ring
      exact hlhs.trans_le hfac
    exact ⟨hEn.1.trans hEtot_le, hEn.2.1.trans hEtot_le⟩
  have hS := hmode (Canon.lamS K K' ν β) (Canon.phiS K K' ν β hν1 hν2.le ha)
    E.hlamS_le1 E.hφS_eig E.hφS_n E.hφS_m E.hφS_h4
  have hA := hmode (Canon.lamA K K' ν β) (Canon.phiA K K' ν β hν1 hν2.le ha)
    E.hlamA_le1 E.hφA_eig E.hφA_n E.hφA_m E.hφA_h4
  exact ⟨hS.1, hS.2, hA.1, hA.2⟩

set_option maxHeartbeats 800000 in
/-- Standalone modal-column envelope builder dispatching cleanly to `k8_modal_build_DW`,
`k8_modal_build_DM`, and `k8_modal_build_M`. High-degree powers `(a + 1) ^ 24` and `(a + 1) ^ 22`
are generalized before `ring` so proof terms stay compact. -/
private lemma modal_build_mode {ν N₀ K_strip H J : ℝ}
    {K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq K_g C_pr K_st_in Kin : ℝ}
    {k_ld k_W k_H k_sp k_pr : ℕ} {β₀ Ps_dir : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha₀ : 0 < Canon.a K K' ν β₀}
    (E : Canon.CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip) (H := H)
      K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp β₀ hν1 hν2 ha₀ Ps_dir)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hKs100 : 100 ≤ K_s) (hKH100 : 100 ≤ K_H)
    (hKH_s : K_s + 200 * (max (H + 5) 9 + 7) ≤ K_H) (hKH_50 : 50 * (max (H + 5) 9 + 11) ≤ K_H)
    (hKg100 : 100 ≤ K_g) (hKstin100 : 100 ≤ K_st_in)
    (hCW0 : 0 ≤ C_W) (hCh0 : 0 ≤ C_h) (hCH0 : 0 ≤ C_H) (hCsp0 : 0 ≤ C_sp)
    (hNmode0 : 0 ≤ N_mode) (hND0 : 0 ≤ N_D) (hKN0 : 0 ≤ KN) (hCpr0 : 0 ≤ C_pr)
    (hxg1 : 1 ≤ xof (Canon.Ps K K' ν β₀) innerC0 (K_g * Real.log (Canon.Ps K K' ν β₀)))
    (hxg32 : xof (Canon.Ps K K' ν β₀) innerC0 (K_g * Real.log (Canon.Ps K K' ν β₀)) ≤ 3 / 2)
    (hxg_le_cut : xof (Canon.Ps K K' ν β₀) innerC0 (K_g * Real.log (Canon.Ps K K' ν β₀)) ≤
      cutX innerC0 (Canon.Pb K K' ν β₀) Kin)
    (hxh_le_cut : xof Ps_dir innerC0 (K_H * Real.log Ps_dir) ≤ cutX innerC0 (Canon.Pb K K' ν β₀) Kin)
    (W_col M_col : (ouDomain ha₀).prod (ouDomain ha₀))
    (hM_def : M_col = W_col -
      Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (W_col : X2Space (Canon.a K K' ν β₀)) •
        Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ -
      Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (W_col : X2Space (Canon.a K K' ν β₀)) •
        Canon.phiA K K' ν β₀ hν1 hν2.le ha₀)
    (hW_star : star (W_col : X2Space (Canon.a K K' ν β₀)) = W_col)
    (hM_star : star (M_col : X2Space (Canon.a K K' ν β₀)) = M_col)
    (hW_n : ‖(W_col : X2Space (Canon.a K K' ν β₀))‖ ≤ C_W * (Canon.a K K' ν β₀ + 1) ^ k_W)
    (hW_sp : √(formNormSq ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).1) +
        √(formNormSq ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).2) +
        ‖dilOp ha₀ ⟨(W_col : X2Space (Canon.a K K' ν β₀)).1, (Submodule.mem_prod.mp W_col.2).1⟩‖ +
        ‖dilOp ha₀ ⟨(W_col : X2Space (Canon.a K K' ν β₀)).2, (Submodule.mem_prod.mp W_col.2).2⟩‖ +
        ‖(Canon.prof K K' ν β₀).SE.op (W_col : X2Space (Canon.a K K' ν β₀)).1‖ ≤
        C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp)
    (hW_cpt : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).1 x).re| +
      |x * (ouRepD ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).2 x).re| ≤
        C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp * Ps_dir)
    (hW_hot : ∀ x ≥ xof Ps_dir innerC0 (K_H * Real.log Ps_dir),
      |(ouRep ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).1 x).re| +
      |x * (ouRepD ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).1 x).re| ≤
        C_H * (Canon.a K K' ν β₀ + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRep ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).2 x).re| ≤
        C_H * (Canon.a K K' ν β₀ + 1) ^ k_H * (1 + x) ∧
      |x * (ouRepD ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).2 x).re| ≤
        C_H * (Canon.a K K' ν β₀ + 1) ^ k_H * Ps_dir ^ (-1 : ℝ) * (1 + x))
    (hPrep_sum : preparedNorm (Canon.Ps K K' ν β₀) H J K_g (CentralSp.dilPair ha₀ W_col)
        (fun x => (x : ℂ) * ouRepD ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).1 x)
        (fun x => (x : ℂ) * ouRepD ha₀ (W_col : X2Space (Canon.a K K' ν β₀)).2 x) +
      preparedNorm (Canon.Ps K K' ν β₀) H J K_g (CentralSp.dilPair ha₀ M_col)
        (fun x => (x : ℂ) * ouRepD ha₀ (M_col : X2Space (Canon.a K K' ν β₀)).1 x)
        (fun x => (x : ℂ) * ouRepD ha₀ (M_col : X2Space (Canon.a K K' ν β₀)).2 x) ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * Canon.Ps K K' ν β₀)
    (hM_n : ‖(M_col : X2Space (Canon.a K K' ν β₀))‖ ≤ C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr)
    (hM_strip : ∀ η : ℝ, |η| ≤ K_st_in * Real.log (Canon.Ps K K' ν β₀) →
      ‖ouRep ha₀ (M_col : X2Space (Canon.a K K' ν β₀)).1 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ +
      ‖ouRep ha₀ (M_col : X2Space (Canon.a K K' ν β₀)).2 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr)
    (hM_hot : ∀ x ≥ xof (Canon.Ps K K' ν β₀) innerC0 (K_g * Real.log (Canon.Ps K K' ν β₀)),
      ‖ouRep ha₀ (M_col : X2Space (Canon.a K K' ν β₀)).1 x‖ +
      ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space (Canon.a K K' ν β₀)).1 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * (Canon.Ps K K' ν β₀) ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha₀ (M_col : X2Space (Canon.a K K' ν β₀)).2 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha₀ (M_col : X2Space (Canon.a K K' ν β₀)).2 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * (Canon.Ps K K' ν β₀) ^ (-1 : ℝ) * (1 + x)) :
    let a := Canon.a K K' ν β₀
    let P := Canon.Pb K K' ν β₀
    let M_eig_c : ℝ := 500 * (K_H + 100) * (KN + 1 + N_mode + 3 * C_h + 1)
    let M_dil_c : ℝ := 2 * N_D + 2 * C_h + 1
    let K_extra : ℝ := 100 * (C_sp + 2 * C_W * C_W * M_dil_c + (4 * (K_g + 1) + 1) * C_pr + 1)
    let k_tot : ℕ := max (max (k_pr + 1) k_sp) (max (max k_H k_W) (2 * k_W + 25))
    let K_base : ℝ := 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) +
      100 * (C_sp + 2 * C_W * C_W * M_eig_c + C_pr + 1) + K_extra
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K_base (k_tot : ℝ)
      (fun x => (if 0 ≤ x then -(x * (ouRepD ha₀ (W_col : X2Space a).1 x).re) else 0) / P)
      (fun x => (if 0 ≤ x then -(x * (ouRepD ha₀ (W_col : X2Space a).2 x).re) else 0) / P) ∧
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K_base (k_tot : ℝ)
      (fun x => (if 0 ≤ x then -(x * (ouRepD ha₀ (M_col : X2Space a).1 x).re) else 0) / P)
      (fun x => (if 0 ≤ x then -(x * (ouRepD ha₀ (M_col : X2Space a).2 x).re) else 0) / P) ∧
    OwnSourceEnvelope a P innerC0 H J Kin (1 / 2) 2 K_base (k_tot : ℝ)
      (fun x => (if 0 ≤ x then (ouRep ha₀ (M_col : X2Space a).1 x).re else 0) / √P)
      (fun x => (if 0 ≤ x then (ouRep ha₀ (M_col : X2Space a).2 x).re else 0) / √P) := by
  intro a P M_eig_c M_dil_c K_extra k_tot K_base
  set Ps := Canon.Ps K K' ν β₀
  have hMeig0 : 0 ≤ M_eig_c := by
    dsimp only [M_eig_c]; have : 0 ≤ KN + 1 + N_mode + 3 * C_h + 1 := by linarith only [hKN0, hNmode0, hCh0]
    positivity
  have hMdil0 : 0 ≤ M_dil_c := by dsimp only [M_dil_c]; linarith only [hND0, hCh0]
  have hKextra0 : 0 ≤ K_extra := by
    dsimp only [K_extra]; have : 0 ≤ K_g + 1 := by linarith only [hKg100]
    positivity
  have hP0 : 0 < P := E.hPb0
  have hPs0 : 0 < Ps := by linarith only [E.hPs100]
  have hP1 : 1 ≤ P := by linarith only [E.hPs_le_2Pb, E.hPs100]
  have ha1 : 1 ≤ a := by linarith only [E.ha800]
  have h1a : 1 ≤ 1 + a := by linarith only [ha1]
  have h2H_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ H := Real.one_le_rpow one_le_two (by linarith only [hH])
  have hpart1_nn : 0 ≤ 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by positivity
  have hpart2_nn : 0 ≤ 100 * (C_sp + 2 * C_W * C_W * M_eig_c + C_pr + 1) := by positivity
  have h2H_sum : ∀ X : ℝ, 0 ≤ X → X ≤ C_pr + C_sp + C_H + C_W + N_mode + 1 →
      (2 : ℝ) ^ H * X ≤ K_base := fun X hX0 hXle => by
    have h1 : (2 : ℝ) ^ H * X ≤ 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by
      have : X ≤ 20 * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by linarith only [hX0, hXle]
      calc (2 : ℝ) ^ H * X ≤ (2 : ℝ) ^ H * (20 * (C_pr + C_sp + C_H + C_W + N_mode + 1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by ring
    dsimp only [K_base]; linarith only [h1, hpart2_nn, hKextra0]
  have hKb_Csp : 9 / 2 * C_sp ≤ K_base := by
    have h1 : 9 / 2 * C_sp ≤ 100 * (C_sp + 2 * C_W * C_W * M_eig_c + C_pr + 1) := by
      have : 0 ≤ 2 * C_W * C_W * M_eig_c := by positivity
      linarith only [this, hCsp0, hCpr0]
    dsimp only [K_base]; linarith only [h1, hpart1_nn, hKextra0]
  have hKb_CH : (2 : ℝ) ^ H * C_H ≤ K_base := h2H_sum C_H hCH0 (by linarith only [hCpr0, hCsp0, hCW0, hNmode0])
  have hKb_2CH : 2 * C_H ≤ K_base := by
    have h1 : 2 * C_H ≤ 2 * (2 : ℝ) ^ H * C_H := by
      have := mul_le_mul_of_nonneg_right h2H_ge1 hCH0; linarith only [this]
    have h2 : 2 * (2 : ℝ) ^ H * C_H ≤ 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by
      have : 2 * C_H ≤ 20 * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by linarith only [hCpr0, hCsp0, hCH0, hCW0, hNmode0]
      calc 2 * (2 : ℝ) ^ H * C_H = (2 : ℝ) ^ H * (2 * C_H) := by ring
        _ ≤ (2 : ℝ) ^ H * (20 * (C_pr + C_sp + C_H + C_W + N_mode + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by ring
    dsimp only [K_base]; linarith only [h1, h2, hpart2_nn, hKextra0]
  have hKb_2H_Cpr : (2 : ℝ) ^ H * C_pr ≤ K_base := h2H_sum C_pr hCpr0 (by linarith only [hCsp0, hCH0, hCW0, hNmode0])
  have hKb_20Cpr : 20 * C_pr ≤ K_base := by
    have h1 : 20 * C_pr ≤ 100 * (C_sp + 2 * C_W * C_W * M_eig_c + C_pr + 1) := by
      have : 0 ≤ 2 * C_W * C_W * M_eig_c := by positivity
      linarith only [this, hCsp0, hCpr0]
    dsimp only [K_base]; linarith only [h1, hpart1_nn, hKextra0]
  have hKb_dil : 2 * (C_sp + 2 * C_W * C_W * M_dil_c) ≤ K_base := by
    have h1 : 2 * (C_sp + 2 * C_W * C_W * M_dil_c) ≤ K_extra := by
      dsimp only [K_extra]
      have hKg1 : 0 ≤ K_g + 1 := by linarith only [hKg100]
      have h1' : 0 ≤ (4 * (K_g + 1) + 1) * C_pr := by positivity
      have h2' : 0 ≤ 2 * C_W * C_W * M_dil_c := by positivity
      linarith only [h1', h2', hCsp0]
    dsimp only [K_base]; linarith only [h1, hpart1_nn, hpart2_nn]
  have hKb_form : C_pr + 4 * (C_sp + 2 * C_W * C_W * M_eig_c + 1) ≤ K_base := by
    have h1 : C_pr + 4 * (C_sp + 2 * C_W * C_W * M_eig_c + 1) ≤
        100 * (C_sp + 2 * C_W * C_W * M_eig_c + C_pr + 1) := by
      have : 0 ≤ 2 * C_W * C_W * M_eig_c := by positivity
      linarith only [this, hCsp0, hCpr0]
    dsimp only [K_base]; linarith only [h1, hpart1_nn, hKextra0]
  have hKb_ftc : (4 * (K_g + 1) + 1) * C_pr ≤ K_base := by
    have h1 : (4 * (K_g + 1) + 1) * C_pr ≤ K_extra := by
      dsimp only [K_extra]
      have h1' : 0 ≤ C_sp + 2 * C_W * C_W * M_dil_c := by positivity
      have hKg1 : 0 ≤ K_g + 1 := by linarith only [hKg100]
      have h2' : 0 ≤ (4 * (K_g + 1) + 1) * C_pr := by positivity
      linarith only [h1', h2']
    dsimp only [K_base]; linarith only [h1, hpart1_nn, hpart2_nn]
  have hk_pr1 : k_pr + 1 ≤ k_tot := (le_max_left _ _).trans (le_max_left _ _)
  have hk_sp : k_sp ≤ k_tot := (le_max_right _ _).trans (le_max_left _ _)
  have hk_H : k_H ≤ k_tot := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hpow_le : ∀ k : ℕ, k ≤ k_tot → (a + 1) ^ k ≤ (1 + a) ^ (k_tot : ℝ) := fun k hk => by
    rw [add_comm a 1, Real.rpow_natCast]; exact pow_le_pow_right₀ h1a hk
  have hpow_ksp : (a + 1) ^ k_sp ≤ (1 + a) ^ (k_tot : ℝ) := hpow_le k_sp hk_sp
  have hpow_2kW24 : (a + 1) ^ (2 * k_W + 24) ≤ (1 + a) ^ (k_tot : ℝ) :=
    hpow_le (2 * k_W + 24) (le_trans (by omega) ((le_max_right _ _).trans (le_max_right _ _)))
  have h1a_kt : 1 ≤ (1 + a) ^ (k_tot : ℝ) := by rw [Real.rpow_natCast]; exact one_le_pow₀ h1a
  have hDM_prep_le : preparedNorm Ps H J K_g (CentralSp.dilPair ha₀ M_col)
      (fun x => (x : ℂ) * ouRepD ha₀ (M_col : X2Space a).1 x)
      (fun x => (x : ℂ) * ouRepD ha₀ (M_col : X2Space a).2 x) ≤ C_pr * (a + 1) ^ k_pr * Ps := by
    linarith only [hPrep_sum, (k8_modal_preparedNorm_props H J ha₀ hPs0 hxg1 W_col).1]
  have hW_dil_n : ‖CentralSp.dilPair ha₀ W_col‖ ≤ C_sp * (a + 1) ^ k_sp := by
    rw [Prod.norm_def]
    exact max_le
      (by
        change ‖dilOp ha₀ ⟨(W_col : X2Space a).1, (Submodule.mem_prod.mp W_col.2).1⟩‖ ≤ _
        linarith only [hW_sp, Real.sqrt_nonneg (formNormSq ha₀ (W_col : X2Space a).1),
          Real.sqrt_nonneg (formNormSq ha₀ (W_col : X2Space a).2),
          norm_nonneg (dilOp ha₀ ⟨(W_col : X2Space a).2, (Submodule.mem_prod.mp W_col.2).2⟩),
          norm_nonneg ((Canon.prof K K' ν β₀).SE.op (W_col : X2Space a).1)])
      (by
        change ‖dilOp ha₀ ⟨(W_col : X2Space a).2, (Submodule.mem_prod.mp W_col.2).2⟩‖ ≤ _
        linarith only [hW_sp, Real.sqrt_nonneg (formNormSq ha₀ (W_col : X2Space a).1),
          Real.sqrt_nonneg (formNormSq ha₀ (W_col : X2Space a).2),
          norm_nonneg (dilOp ha₀ ⟨(W_col : X2Space a).1, (Submodule.mem_prod.mp W_col.2).1⟩),
          norm_nonneg ((Canon.prof K K' ν β₀).SE.op (W_col : X2Space a).1)])
  let cS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (W_col : X2Space a)
  let cA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (W_col : X2Space a)
  have hcS_bd : ‖cS‖ ≤ C_W * C_W * (a + 1) ^ (2 * k_W) := by
    calc ‖cS‖ ≤ ‖Canon.psiS K K' ν β₀ hν1 hν2.le ha₀‖ * ‖(W_col : X2Space a)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_W * (a + 1) ^ k_W) * (C_W * (a + 1) ^ k_W) := mul_le_mul E.hψS_n hW_n (norm_nonneg _) (by positivity)
      _ = C_W * C_W * (a + 1) ^ (2 * k_W) := by rw [two_mul, pow_add]; ring
  have hcA_bd : ‖cA‖ ≤ C_W * C_W * (a + 1) ^ (2 * k_W) := by
    calc ‖cA‖ ≤ ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ * ‖(W_col : X2Space a)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_W * (a + 1) ^ k_W) * (C_W * (a + 1) ^ k_W) := mul_le_mul E.hψA_n hW_n (norm_nonneg _) (by positivity)
      _ = C_W * C_W * (a + 1) ^ (2 * k_W) := by rw [two_mul, pow_add]; ring
  have hM_dil_n : ‖CentralSp.dilPair ha₀ M_col‖ ≤ (C_sp + 2 * C_W * C_W * M_dil_c) * (1 + a) ^ (k_tot : ℝ) := by
    have hcomp_d : ∀ (uW uS uA : ouDomain ha₀),
        ‖dilOp ha₀ uW‖ ≤ C_sp * (a + 1) ^ k_sp →
        ‖dilOp ha₀ uS‖ ≤ M_dil_c * (a + 1) ^ 24 →
        ‖dilOp ha₀ uA‖ ≤ M_dil_c * (a + 1) ^ 24 →
        ‖dilOp ha₀ (uW - cS • uS - cA • uA)‖ ≤ (C_sp + 2 * C_W * C_W * M_dil_c) * (1 + a) ^ (k_tot : ℝ) := by
      intro uW uS uA hW1 hS1 hA1
      have hdil_sub : ∀ (u v : ouDomain ha₀), dilOp ha₀ (u - v) = dilOp ha₀ u - dilOp ha₀ v := fun u v => by
        rw [show u - v = u + (-1 : ℂ) • v by rw [sub_eq_add_neg, neg_one_smul ℂ v],
          ThermoBlowup.dilOp_add ha₀, ThermoBlowup.dilOp_smul ha₀, neg_one_smul, sub_eq_add_neg]
      rw [hdil_sub, hdil_sub, ThermoBlowup.dilOp_smul ha₀, ThermoBlowup.dilOp_smul ha₀]
      have htri : ‖dilOp ha₀ uW - cS • dilOp ha₀ uS - cA • dilOp ha₀ uA‖ ≤
          ‖dilOp ha₀ uW‖ + ‖cS‖ * ‖dilOp ha₀ uS‖ + ‖cA‖ * ‖dilOp ha₀ uA‖ := by
        have t1 := norm_sub_le (dilOp ha₀ uW - cS • dilOp ha₀ uS) (cA • dilOp ha₀ uA)
        have t2 := norm_sub_le (dilOp ha₀ uW) (cS • dilOp ha₀ uS)
        rw [norm_smul] at t1
        rw [norm_smul] at t2
        linarith only [t1, t2]
      have h1 : ‖dilOp ha₀ uW‖ ≤ C_sp * (1 + a) ^ (k_tot : ℝ) :=
        hW1.trans (mul_le_mul_of_nonneg_left hpow_ksp hCsp0)
      have h2 : ‖cS‖ * ‖dilOp ha₀ uS‖ ≤ C_W * C_W * M_dil_c * (1 + a) ^ (k_tot : ℝ) :=
        (mul_le_mul hcS_bd hS1 (norm_nonneg _) (by positivity)).trans
          ((by rw [pow_add]; generalize (a + 1) ^ (2 * k_W) = t1; generalize (a + 1) ^ 24 = t2; ring :
              _ = C_W * C_W * M_dil_c * (a + 1) ^ (2 * k_W + 24)).trans_le
            (mul_le_mul_of_nonneg_left hpow_2kW24 (by positivity)))
      have h3 : ‖cA‖ * ‖dilOp ha₀ uA‖ ≤ C_W * C_W * M_dil_c * (1 + a) ^ (k_tot : ℝ) :=
        (mul_le_mul hcA_bd hA1 (norm_nonneg _) (by positivity)).trans
          ((by rw [pow_add]; generalize (a + 1) ^ (2 * k_W) = t1; generalize (a + 1) ^ 24 = t2; ring :
              _ = C_W * C_W * M_dil_c * (a + 1) ^ (2 * k_W + 24)).trans_le
            (mul_le_mul_of_nonneg_left hpow_2kW24 (by positivity)))
      linarith only [htri, h1, h2, h3]
    have hM1_sub : (⟨(M_col : X2Space a).1, (Submodule.mem_prod.mp M_col.2).1⟩ : ouDomain ha₀) =
        ⟨(W_col : X2Space a).1, (Submodule.mem_prod.mp W_col.2).1⟩ -
          cS • ⟨(Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : X2Space a).1,
            (Submodule.mem_prod.mp (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀).2).1⟩ -
          cA • ⟨(Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : X2Space a).1,
            (Submodule.mem_prod.mp (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀).2).1⟩ := by
      apply Subtype.ext; rw [hM_def]; rfl
    have hM2_sub : (⟨(M_col : X2Space a).2, (Submodule.mem_prod.mp M_col.2).2⟩ : ouDomain ha₀) =
        ⟨(W_col : X2Space a).2, (Submodule.mem_prod.mp W_col.2).2⟩ -
          cS • ⟨(Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : X2Space a).2,
            (Submodule.mem_prod.mp (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀).2).2⟩ -
          cA • ⟨(Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : X2Space a).2,
            (Submodule.mem_prod.mp (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀).2).2⟩ := by
      apply Subtype.ext; rw [hM_def]; rfl
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖dilOp ha₀ ⟨(M_col : X2Space a).1, (Submodule.mem_prod.mp M_col.2).1⟩‖ ≤ _
      rw [hM1_sub]
      exact hcomp_d _ _ _ ((norm_fst_le (CentralSp.dilPair ha₀ W_col)).trans hW_dil_n) E.hφS_dil.1 E.hφA_dil.1
    · change ‖dilOp ha₀ ⟨(M_col : X2Space a).2, (Submodule.mem_prod.mp M_col.2).2⟩‖ ≤ _
      rw [hM2_sub]
      exact hcomp_d _ _ _ ((norm_snd_le (CentralSp.dilPair ha₀ W_col)).trans hW_dil_n) E.hφS_dil.2 E.hφA_dil.2
  obtain ⟨hφS_f1, hφS_f2, hφA_f1, hφA_f2⟩ :=
    eigen_formNormSq_of_bundle' E hKs100 hKH100 hKH_s hKH_50 hH hKN0 hNmode0 hCh0
  have hM_form : √(formNormSq ha₀ (M_col : X2Space a).1 + 1) + √(formNormSq ha₀ (M_col : X2Space a).2 + 1) ≤
      4 * (C_sp + 2 * C_W * C_W * M_eig_c + 1) * (1 + a) ^ (k_tot : ℝ) := by
    have hcomp_f : ∀ (uW uS uA : ouDomain ha₀),
        √(formNormSq ha₀ uW.1) ≤ C_sp * (a + 1) ^ k_sp →
        formNormSq ha₀ uS.1 ≤ (M_eig_c * (a + 1) ^ 24) ^ 2 →
        formNormSq ha₀ uA.1 ≤ (M_eig_c * (a + 1) ^ 24) ^ 2 →
        √(formNormSq ha₀ (uW.1 - cS • uS.1 - cA • uA.1) + 1) ≤
          2 * (C_sp + 2 * C_W * C_W * M_eig_c + 1) * (1 + a) ^ (k_tot : ℝ) := by
      intro uW uS uA hW1 hS1 hA1
      have hmW : uW.1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ uW
      have hmS : cS • uS.1 ∈ formDomain ha₀ := smul_mem_formDomain ha₀ cS (mem_formDomain_of_ouDomain ha₀ uS)
      have hmA : cA • uA.1 ∈ formDomain ha₀ := smul_mem_formDomain ha₀ cA (mem_formDomain_of_ouDomain ha₀ uA)
      have h1 := formNormSq_sub_le ha₀ (sub_mem_formDomain ha₀ hmW hmS) hmA
      have h2 := formNormSq_sub_le ha₀ hmW hmS
      rw [formNormSq_smul] at h1
      rw [formNormSq_smul] at h2
      have hW_sq : formNormSq ha₀ uW.1 ≤ (C_sp * (1 + a) ^ (k_tot : ℝ)) ^ 2 := by
        have hnn : 0 ≤ formNormSq ha₀ uW.1 := tsum_nonneg fun n => by positivity
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hW1.trans (mul_le_mul_of_nonneg_left hpow_ksp hCsp0)) 2
      have hcS_S : ‖cS‖ ^ 2 * formNormSq ha₀ uS.1 ≤ (C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ)) ^ 2 := by
        have h3 : ‖cS‖ * (M_eig_c * (a + 1) ^ 24) ≤ C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ) := by
          calc ‖cS‖ * (M_eig_c * (a + 1) ^ 24)
              ≤ (C_W * C_W * (a + 1) ^ (2 * k_W)) * (M_eig_c * (a + 1) ^ 24) :=
                mul_le_mul_of_nonneg_right hcS_bd (by positivity)
            _ = C_W * C_W * M_eig_c * (a + 1) ^ (2 * k_W + 24) := by
                rw [pow_add]; generalize (a + 1) ^ (2 * k_W) = t1; generalize (a + 1) ^ 24 = t2; ring
            _ ≤ C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ) :=
                mul_le_mul_of_nonneg_left hpow_2kW24 (by positivity)
        calc ‖cS‖ ^ 2 * formNormSq ha₀ uS.1
            ≤ ‖cS‖ ^ 2 * (M_eig_c * (a + 1) ^ 24) ^ 2 := mul_le_mul_of_nonneg_left hS1 (sq_nonneg _)
          _ = (‖cS‖ * (M_eig_c * (a + 1) ^ 24)) ^ 2 := (mul_pow _ _ 2).symm
          _ ≤ (C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      have hcA_A : ‖cA‖ ^ 2 * formNormSq ha₀ uA.1 ≤ (C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ)) ^ 2 := by
        have h3 : ‖cA‖ * (M_eig_c * (a + 1) ^ 24) ≤ C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ) := by
          calc ‖cA‖ * (M_eig_c * (a + 1) ^ 24)
              ≤ (C_W * C_W * (a + 1) ^ (2 * k_W)) * (M_eig_c * (a + 1) ^ 24) :=
                mul_le_mul_of_nonneg_right hcA_bd (by positivity)
            _ = C_W * C_W * M_eig_c * (a + 1) ^ (2 * k_W + 24) := by
                rw [pow_add]; generalize (a + 1) ^ (2 * k_W) = t1; generalize (a + 1) ^ 24 = t2; ring
            _ ≤ C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ) :=
                mul_le_mul_of_nonneg_left hpow_2kW24 (by positivity)
        calc ‖cA‖ ^ 2 * formNormSq ha₀ uA.1
            ≤ ‖cA‖ ^ 2 * (M_eig_c * (a + 1) ^ 24) ^ 2 := mul_le_mul_of_nonneg_left hA1 (sq_nonneg _)
          _ = (‖cA‖ * (M_eig_c * (a + 1) ^ 24)) ^ 2 := (mul_pow _ _ 2).symm
          _ ≤ (C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      rw [Real.sqrt_le_left (by positivity)]
      let X : ℝ := C_sp * (1 + a) ^ (k_tot : ℝ)
      let Y : ℝ := C_W * C_W * M_eig_c * (1 + a) ^ (k_tot : ℝ)
      let Z : ℝ := (1 + a) ^ (k_tot : ℝ)
      have hX0 : 0 ≤ X := by positivity
      have hY0 : 0 ≤ Y := by positivity
      have hZ0 : 0 ≤ Z := by positivity
      have h10 : 1 ≤ Z ^ 2 := one_le_pow₀ h1a_kt
      have hsum_le : formNormSq ha₀ (uW.1 - cS • uS.1 - cA • uA.1) + 1 ≤ 4 * X ^ 2 + 6 * Y ^ 2 + Z ^ 2 := by
        linarith only [h1, h2, hW_sq, hcS_S, hcA_A, h10]
      have hquad : 4 * X ^ 2 + 6 * Y ^ 2 + Z ^ 2 ≤ (2 * (X + 2 * Y + Z)) ^ 2 := by
        generalize X = x' at hX0 ⊢; generalize Y = y' at hY0 ⊢; generalize Z = z' at hZ0 ⊢
        nlinarith only [hX0, hY0, hZ0]
      exact hsum_le.trans (hquad.trans_eq (by dsimp only [X, Y, Z]; generalize M_eig_c = m; generalize (1 + a) ^ (k_tot : ℝ) = p; ring))
    have hMeig_sq : 500 ^ 2 * (K_H + 100) ^ 2 * (a + 1) ^ 4 *
        ((KN + 1 + N_mode + 3 * C_h + 1) * (a + 1) ^ 22) ^ 2 = (M_eig_c * (a + 1) ^ 24) ^ 2 := by
      dsimp only [M_eig_c]
      generalize (K_H + 100) = u
      generalize (KN + 1 + N_mode + 3 * C_h + 1) = v
      generalize (a + 1) = w
      have hw : w ^ 4 * (w ^ 22) ^ 2 = (w ^ 24) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      calc 500 ^ 2 * u ^ 2 * w ^ 4 * (v * w ^ 22) ^ 2
          = 500 ^ 2 * u ^ 2 * v ^ 2 * (w ^ 4 * (w ^ 22) ^ 2) := by
              rw [mul_pow]; generalize w ^ 4 = w4; generalize (w ^ 22) ^ 2 = w44; ring
        _ = 500 ^ 2 * u ^ 2 * v ^ 2 * (w ^ 24) ^ 2 := by rw [hw]
        _ = (500 * u * v * w ^ 24) ^ 2 := by rw [mul_pow, mul_pow, mul_pow]
    rw [hMeig_sq] at hφS_f1 hφS_f2 hφA_f1 hφA_f2
    have hM1_eq : (M_col : X2Space a).1 = (W_col : X2Space a).1 -
        cS • (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : X2Space a).1 -
        cA • (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : X2Space a).1 := by rw [hM_def]; rfl
    have hM2_eq : (M_col : X2Space a).2 = (W_col : X2Space a).2 -
        cS • (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : X2Space a).2 -
        cA • (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : X2Space a).2 := by rw [hM_def]; rfl
    have hW_f1 : √(formNormSq ha₀ (W_col : X2Space a).1) ≤ C_sp * (a + 1) ^ k_sp := by
      linarith only [hW_sp, Real.sqrt_nonneg (formNormSq ha₀ (W_col : X2Space a).2),
        norm_nonneg (dilOp ha₀ ⟨(W_col : X2Space a).1, (Submodule.mem_prod.mp W_col.2).1⟩),
        norm_nonneg (dilOp ha₀ ⟨(W_col : X2Space a).2, (Submodule.mem_prod.mp W_col.2).2⟩),
        norm_nonneg ((Canon.prof K K' ν β₀).SE.op (W_col : X2Space a).1)]
    have hW_f2 : √(formNormSq ha₀ (W_col : X2Space a).2) ≤ C_sp * (a + 1) ^ k_sp := by
      linarith only [hW_sp, Real.sqrt_nonneg (formNormSq ha₀ (W_col : X2Space a).1),
        norm_nonneg (dilOp ha₀ ⟨(W_col : X2Space a).1, (Submodule.mem_prod.mp W_col.2).1⟩),
        norm_nonneg (dilOp ha₀ ⟨(W_col : X2Space a).2, (Submodule.mem_prod.mp W_col.2).2⟩),
        norm_nonneg ((Canon.prof K K' ν β₀).SE.op (W_col : X2Space a).1)]
    rw [hM1_eq, hM2_eq]
    have b1 := hcomp_f ⟨_, (Submodule.mem_prod.mp W_col.2).1⟩
      ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀).2).1⟩
      ⟨_, (Submodule.mem_prod.mp (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀).2).1⟩ hW_f1 hφS_f1 hφA_f1
    have b2 := hcomp_f ⟨_, (Submodule.mem_prod.mp W_col.2).2⟩
      ⟨_, (Submodule.mem_prod.mp (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀).2).2⟩
      ⟨_, (Submodule.mem_prod.mp (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀).2).2⟩ hW_f2 hφS_f2 hφA_f2
    linarith only [b1, b2]
  have hlogPs_a : Real.log Ps ≤ 2 * (a + 1) := by
    have h1 := E.hlogPs_le; have h2 := Real.log_le_log hPs0 E.hPs_le_dir; linarith only [h1, h2, ha1]
  exact ⟨k8_modal_build_DW ha₀ ha1 hP0 hP1 hPs0 E.hPs_le_dir E.hPb_le_2Ps E.hdir_le_Pst
      (E.hPs100.trans E.hPs_le_dir) E.hP_xh32 hxh_le_cut hH hJ hCsp0 hCH0 hk_sp hk_H
      hKb_Csp hKb_CH hKb_2CH W_col hW_star hW_dil_n hW_cpt (fun x hx => ⟨(hW_hot x hx).1, (hW_hot x hx).2.2⟩),
    k8_modal_build_DM ha₀ ha1 hP0 hP1 E.hPs100 E.hPb_le_2Ps E.hPs_le_2Pb hxg1 hxg32 hxg_le_cut
      hH hJ hCpr0 (Nat.le_of_succ_le hk_pr1) hKb_dil (by linarith only [hKb_20Cpr, hCpr0]) hKb_2H_Cpr M_col hM_star
      hM_dil_n hDM_prep_le (fun x hx => ⟨(hM_hot x hx).1, (hM_hot x hx).2.2⟩),
    k8_modal_build_M ha₀ ha1 hP0 hP1 E.hPs100 E.hPb_le_2Ps hlogPs_a (Pstar_bounds ha1).1
      hKg100 hKstin100 hxg1 hxg32 hxg_le_cut hH hJ hCpr0 (by positivity) hk_pr1
      hKb_form hKb_ftc hKb_20Cpr hKb_2H_Cpr M_col hM_star hM_n hM_form hDM_prep_le hM_strip
      (fun x hx => ⟨(hM_hot x hx).1, (hM_hot x hx).2.1⟩)⟩

/-- Helper: pointwise logarithmic strip bounds on `{|η_t| ≤ K_strip * log P}` for all six
modal columns `M_s, M_amp, φ_s, φ_amp, W_s, W_amp` at `β₀`. -/
private lemma modal_strip_at_point
    {ν N₀ H K_strip K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      C_pr K_base β₀ Ps_dir : ℝ}
    {k_ld k_W k_H k_sp k_pr k_tot : ℕ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀)
    (hKstrip : 0 ≤ K_strip) (hKs_in : 10 * K_strip + 100 ≤ K_s) (hKH_in : 10 * K_strip + 100 ≤ K_H)
    (hCpr_le : C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr ≤ K_base * (1 + famA K K' ν β₀) ^ (k_tot : ℝ))
    (hNmode_le : N_mode * (Canon.a K K' ν β₀ + 1) ^ 22 ≤ K_base * (1 + famA K K' ν β₀) ^ (k_tot : ℝ))
    (hCW_le : C_W * (Canon.a K K' ν β₀ + 1) ^ k_W ≤ K_base * (1 + famA K K' ν β₀) ^ (k_tot : ℝ))
    (E : Canon.CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := 10 * K_strip + 100) (H := H)
      K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp β₀ hν1 hν2 ha₀ Ps_dir)
    (hlogPs4 : 4 ≤ Real.log (Canon.Ps K K' ν β₀))
    (hlog_P_2Ps : Real.log (famP K K' ν β₀) ≤ 2 * Real.log (Canon.Ps K K' ν β₀))
    (hlog_P_2dir : Real.log (famP K K' ν β₀) ≤ 2 * Real.log Ps_dir)
    (hMS_strip : ∀ η : ℝ, |η| ≤ (10 * K_strip + 100) * Real.log (Canon.Ps K K' ν β₀) →
      ‖ouRep ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ +
      ‖ouRep ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr)
    (hMA_strip : ∀ η : ℝ, |η| ≤ (10 * K_strip + 100) * Real.log (Canon.Ps K K' ν β₀) →
      ‖ouRep ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ +
      ‖ouRep ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr) :
    let a := famA K K' ν β₀
    let P := famP K K' ν β₀
    ∀ x ≥ 0, |etaCoord innerC0 P x| ≤ K_strip * Real.log P →
      |srcMS_u K K' ν β₀ x| + |srcMS_v K K' ν β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcMA_u K K' ν N₀ β₀ x| + |srcMA_v K K' ν N₀ β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcPhiS_u K K' ν β₀ x| + |srcPhiS_v K K' ν β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcPhiA_u K K' ν β₀ x| + |srcPhiA_v K K' ν β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcWS_u K K' ν β₀ x| + |srcWS_v K K' ν β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcWA_u K K' ν N₀ β₀ x| + |srcWA_v K K' ν N₀ β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) := by
  intro a P x hx0 hη
  let K_st_in : ℝ := 10 * K_strip + 100
  let Ps := Canon.Ps K K' ν β₀
  have hP0 : 0 < P := E.hPb0
  have hPs0 : 0 < Ps := by linarith only [E.hPs100]
  have hPsdir0 : 0 < Ps_dir := by linarith only [E.hPs100, E.hPs_le_dir]
  have hc0_2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
  have hcond : 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β₀ := ⟨hν1, hν2.le, ha₀⟩
  have hPx : |P * (x - 1)| ≤ K_strip * Real.log P + 2 := by
    have h1 : P * (x - 1) = etaCoord innerC0 P x - innerC0 := by unfold etaCoord; ring
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add hη hc0_2)
  have hηPs : |innerC0 + Ps * (x - 1)| ≤ K_st_in * Real.log Ps := by
    have h1 : |Ps * (x - 1)| ≤ 2 * |P * (x - 1)| := by
      rw [abs_mul, abs_mul, abs_of_pos hPs0, abs_of_pos hP0]
      calc Ps * |x - 1| ≤ (2 * P) * |x - 1| := mul_le_mul_of_nonneg_right E.hPs_le_2Pb (abs_nonneg _)
        _ = 2 * (P * |x - 1|) := by ring
    have h2 := (abs_add_le innerC0 (Ps * (x - 1))).trans (add_le_add hc0_2 h1)
    have h3 : 2 * (K_strip * Real.log P) ≤ 4 * K_strip * Real.log Ps := by
      have := mul_le_mul_of_nonneg_left hlog_P_2Ps hKstrip; linarith only [this]
    dsimp only [K_st_in]
    nlinarith only [h2, hPx, h3, hlogPs4, hKstrip]
  have hηDir : |innerC0 + Ps_dir * (x - 1)| ≤ K_st_in * Real.log Ps_dir := by
    have h1 : |Ps_dir * (x - 1)| ≤ (9 / 2) * |P * (x - 1)| := by
      rw [abs_mul, abs_mul, abs_of_pos hPsdir0, abs_of_pos hP0]
      calc Ps_dir * |x - 1| ≤ (9 / 2 * P) * |x - 1| := mul_le_mul_of_nonneg_right E.hdir_le_Pst (abs_nonneg _)
        _ = (9 / 2) * (P * |x - 1|) := by ring
    have h2 := (abs_add_le innerC0 (Ps_dir * (x - 1))).trans (add_le_add hc0_2 h1)
    have h3 : (9 / 2) * (K_strip * Real.log P) ≤ 9 * K_strip * Real.log Ps_dir := by
      have := mul_le_mul_of_nonneg_left hlog_P_2dir hKstrip; linarith only [this]
    have hlogdir4 : 4 ≤ Real.log Ps_dir := hlogPs4.trans (Real.log_le_log hPs0 E.hPs_le_dir)
    dsimp only [K_st_in]
    nlinarith only [h2, hPx, h3, hlogdir4, hKstrip]
  have hxPs : xof Ps innerC0 (innerC0 + Ps * (x - 1)) = x := by unfold xof; field_simp [hPs0.ne']; ring
  have hxDir : xof Ps_dir innerC0 (innerC0 + Ps_dir * (x - 1)) = x := by unfold xof; field_simp [hPsdir0.ne']; ring
  have hlogdir0 : 0 ≤ Real.log Ps_dir := le_trans (by norm_num) (hlogPs4.trans (Real.log_le_log hPs0 E.hPs_le_dir))
  have hη_Ks : |innerC0 + Ps_dir * (x - 1)| ≤ K_s * Real.log Ps_dir :=
    hηDir.trans (mul_le_mul_of_nonneg_right hKs_in hlogdir0)
  have hη_KH : |innerC0 + Ps_dir * (x - 1)| ≤ K_H * Real.log Ps_dir :=
    hηDir.trans (mul_le_mul_of_nonneg_right hKH_in hlogdir0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [srcMS_u, srcMS_v]; rw [dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩, dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩]
    have h1 := hMS_strip _ hηPs; rw [hxPs] at h1
    exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans (h1.trans hCpr_le)
  · dsimp only [srcMA_u, srcMA_v]; rw [dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩, dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩]
    have h1 := hMA_strip _ hηPs; rw [hxPs] at h1
    exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans (h1.trans hCpr_le)
  · dsimp only [srcPhiS_u, srcPhiS_v]; rw [dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩, dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩]
    have h1 := E.hφS_m _ hη_Ks; rw [hxDir] at h1
    have h2 : ‖ouRep ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x‖ +
        ‖ouRep ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x‖ ≤ N_mode * (Canon.a K K' ν β₀ + 1) ^ 22 := by
      linarith only [h1, norm_nonneg (ouRepD ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x / (Ps_dir : ℂ)),
        norm_nonneg (ouRepD ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x / (Ps_dir : ℂ))]
    exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans (h2.trans hNmode_le)
  · dsimp only [srcPhiA_u, srcPhiA_v]; rw [dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩, dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩]
    have h1 := E.hφA_m _ hη_Ks; rw [hxDir] at h1
    have h2 : ‖ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x‖ +
        ‖ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x‖ ≤ N_mode * (Canon.a K K' ν β₀ + 1) ^ 22 := by
      linarith only [h1, norm_nonneg (ouRepD ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x / (Ps_dir : ℂ)),
        norm_nonneg (ouRepD ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x / (Ps_dir : ℂ))]
    exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans (h2.trans hNmode_le)
  · dsimp only [srcWS_u, srcWS_v]; rw [dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩, dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩]
    have h1 := E.hWS_strip _ hη_KH; rw [hxDir] at h1
    exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans (h1.trans hCW_le)
  · dsimp only [srcWA_u, srcWA_v]; rw [dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩, dite_eq_left ⟨hx0, hcond.1, hcond.2.1, hcond.2.2⟩]
    have h1 := E.hWA_strip _ hη_KH; rw [hxDir] at h1
    exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans (h1.trans hCW_le)

set_option maxHeartbeats 800000 in
/-- Pointwise assembly of all six modal own-profile envelopes and local strip bounds at a single
parameter `β₀`, kept outside the 42-binder `canon_centralenv_bundle` unpack to keep kernel `whnf`
fast. -/
private lemma modal_own_at_point
    {ν N₀ H J K_strip K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      K_g C_pr β₀ Ps_dir : ℝ}
    {k_ld k_W k_H k_sp k_pr : ℕ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hKstrip : 0 ≤ K_strip)
    (hKs_in : 10 * K_strip + 100 ≤ K_s) (hKs100 : 100 ≤ K_s)
    (hKH_in : 10 * K_strip + 100 ≤ K_H) (hKH100 : 100 ≤ K_H)
    (hKH_s : K_s + 200 * (max (H + 5) 9 + 7) ≤ K_H)
    (hKH_50 : 50 * (max (H + 5) 9 + 11) ≤ K_H)
    (hKg100 : 100 ≤ K_g)
    (hCW0 : 0 ≤ C_W) (hCh0 : 0 ≤ C_h) (hCH0 : 0 ≤ C_H) (hCsp0 : 0 ≤ C_sp)
    (hNmode0 : 0 ≤ N_mode) (hND0 : 0 ≤ N_D) (hKN0 : 0 ≤ KN) (hCpr0 : 0 ≤ C_pr)
    (E : Canon.CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := 10 * K_strip + 100) (H := H)
      K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp β₀ hν1 hν2 ha₀ Ps_dir)
    (hxg1 : 1 ≤ xof (Canon.Ps K K' ν β₀) innerC0 (K_g * Real.log (Canon.Ps K K' ν β₀)))
    (hxg32 : xof (Canon.Ps K K' ν β₀) innerC0 (K_g * Real.log (Canon.Ps K K' ν β₀)) ≤ 3 / 2)
    (hMS_star : star (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)) =
      Canon.MS K K' ν β₀ hν1 hν2.le ha₀)
    (hMS_prep : preparedNorm (Canon.Ps K K' ν β₀) H J K_g
        (CentralSp.dilPair ha₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀))
        (fun x => (x : ℂ) * ouRepD ha₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x)
        (fun x => (x : ℂ) * ouRepD ha₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x) +
      preparedNorm (Canon.Ps K K' ν β₀) H J K_g
        (CentralSp.dilPair ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀))
        (fun x => (x : ℂ) * ouRepD ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x)
        (fun x => (x : ℂ) * ouRepD ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x) ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * Canon.Ps K K' ν β₀)
    (hMS_n : ‖(Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀))‖ ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr)
    (hMS_strip : ∀ η : ℝ, |η| ≤ (10 * K_strip + 100) * Real.log (Canon.Ps K K' ν β₀) →
      ‖ouRep ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ +
      ‖ouRep ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr)
    (hMS_hot : ∀ x ≥ xof (Canon.Ps K K' ν β₀) innerC0 (K_g * Real.log (Canon.Ps K K' ν β₀)),
      (‖ouRep ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x‖ +
        ‖(x : ℂ) * ouRepD ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * Canon.Ps K K' ν β₀ ^ (-H) * (1 + x) ^ ((5 : ℝ) / 4)) ∧
      ‖ouRep ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha₀ (Canon.MS K K' ν β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * Canon.Ps K K' ν β₀ ^ (-(1 : ℝ)) * (1 + x))
    (hMA_star : star (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)) =
      Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀)
    (hMA_prep : preparedNorm (Canon.Ps K K' ν β₀) H J K_g
        (CentralSp.dilPair ha₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀))
        (fun x => (x : ℂ) * ouRepD ha₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x)
        (fun x => (x : ℂ) * ouRepD ha₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x) +
      preparedNorm (Canon.Ps K K' ν β₀) H J K_g
        (CentralSp.dilPair ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀))
        (fun x => (x : ℂ) * ouRepD ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x)
        (fun x => (x : ℂ) * ouRepD ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x) ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * Canon.Ps K K' ν β₀)
    (hMA_n : ‖(Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀))‖ ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr)
    (hMA_strip : ∀ η : ℝ, |η| ≤ (10 * K_strip + 100) * Real.log (Canon.Ps K K' ν β₀) →
      ‖ouRep ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ +
      ‖ouRep ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 (xof (Canon.Ps K K' ν β₀) innerC0 η)‖ ≤
      C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr)
    (hMA_hot : ∀ x ≥ xof (Canon.Ps K K' ν β₀) innerC0 (K_g * Real.log (Canon.Ps K K' ν β₀)),
      (‖ouRep ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x‖ +
        ‖(x : ℂ) * ouRepD ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).1 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * Canon.Ps K K' ν β₀ ^ (-H) * (1 + x) ^ ((5 : ℝ) / 4)) ∧
      ‖ouRep ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha₀ (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀ : X2Space (Canon.a K K' ν β₀)).2 x‖ ≤
        C_pr * (Canon.a K K' ν β₀ + 1) ^ k_pr * Canon.Ps K K' ν β₀ ^ (-(1 : ℝ)) * (1 + x)) :
    let Kin : ℝ := max (4 * K_g + 10) (8 * K_H + 10)
    let M_eig_c : ℝ := 500 * (K_H + 100) * (KN + 1 + N_mode + 3 * C_h + 1)
    let M_dil_c : ℝ := 2 * N_D + 2 * C_h + 1
    let K_extra : ℝ := 100 * (C_sp + 2 * C_W * C_W * M_dil_c + (4 * (K_g + 1) + 1) * C_pr + 1)
    let k_tot : ℕ := max (max (k_pr + 1) k_sp) (max (max k_H k_W) (2 * k_W + 25))
    let K_base : ℝ := 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) +
      100 * (C_sp + 2 * C_W * C_W * M_eig_c + C_pr + 1) + K_extra
    let a := famA K K' ν β₀
    let P := famP K K' ν β₀
    ContinuousOn (srcDMS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDMS_v K K' ν β₀) (Ici 0) ∧
    ContinuousOn (srcDMA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcDMA_v K K' ν N₀ β₀) (Ici 0) ∧
    ContinuousOn (srcDWS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDWS_v K K' ν β₀) (Ici 0) ∧
    ContinuousOn (srcDWA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcDWA_v K K' ν N₀ β₀) (Ici 0) ∧
    ContinuousOn (srcMS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcMS_v K K' ν β₀) (Ici 0) ∧
    ContinuousOn (srcMA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcMA_v K K' ν N₀ β₀) (Ici 0) ∧
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K_base (k_tot : ℝ)
      (fun x => srcDMS_u K K' ν β₀ x / P) (fun x => srcDMS_v K K' ν β₀ x / P) ∧
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K_base (k_tot : ℝ)
      (fun x => srcDMA_u K K' ν N₀ β₀ x / P) (fun x => srcDMA_v K K' ν N₀ β₀ x / P) ∧
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K_base (k_tot : ℝ)
      (fun x => srcDWS_u K K' ν β₀ x / P) (fun x => srcDWS_v K K' ν β₀ x / P) ∧
    OwnSourceEnvelope a P innerC0 H J Kin 1 3 K_base (k_tot : ℝ)
      (fun x => srcDWA_u K K' ν N₀ β₀ x / P) (fun x => srcDWA_v K K' ν N₀ β₀ x / P) ∧
    OwnSourceEnvelope a P innerC0 H J Kin (1 / 2) 2 K_base (k_tot : ℝ)
      (fun x => srcMS_u K K' ν β₀ x / √P) (fun x => srcMS_v K K' ν β₀ x / √P) ∧
    OwnSourceEnvelope a P innerC0 H J Kin (1 / 2) 2 K_base (k_tot : ℝ)
      (fun x => srcMA_u K K' ν N₀ β₀ x / √P) (fun x => srcMA_v K K' ν N₀ β₀ x / √P) ∧
    (∀ x ≥ 0, |etaCoord innerC0 P x| ≤ K_strip * Real.log P →
      |srcMS_u K K' ν β₀ x| + |srcMS_v K K' ν β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcMA_u K K' ν N₀ β₀ x| + |srcMA_v K K' ν N₀ β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcPhiS_u K K' ν β₀ x| + |srcPhiS_v K K' ν β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcPhiA_u K K' ν β₀ x| + |srcPhiA_v K K' ν β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcWS_u K K' ν β₀ x| + |srcWS_v K K' ν β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ) ∧
      |srcWA_u K K' ν N₀ β₀ x| + |srcWA_v K K' ν N₀ β₀ x| ≤ K_base * (1 + a) ^ (k_tot : ℝ)) := by
  intro Kin M_eig_c M_dil_c K_extra k_tot K_base a P
  let K_st_in : ℝ := 10 * K_strip + 100
  have hKstin100 : 100 ≤ K_st_in := by dsimp only [K_st_in]; linarith only [hKstrip]
  have hMeig0 : 0 ≤ M_eig_c := by
    dsimp only [M_eig_c]
    have : 0 ≤ KN + 1 + N_mode + 3 * C_h + 1 := by linarith only [hKN0, hNmode0, hCh0]
    positivity
  have hMdil0 : 0 ≤ M_dil_c := by dsimp only [M_dil_c]; linarith only [hND0, hCh0]
  have hKextra0 : 0 ≤ K_extra := by
    dsimp only [K_extra]
    have : 0 ≤ K_g + 1 := by linarith only [hKg100]
    positivity
  have hKbase0 : 0 ≤ K_base := by positivity
  let Ps := Canon.Ps K K' ν β₀
  have hP0 : 0 < P := E.hPb0
  have hPs_le_2P : Ps ≤ 2 * P := E.hPs_le_2Pb
  have hP_le_2Ps : P ≤ 2 * Ps := E.hPb_le_2Ps
  have hdir_le_P : Ps_dir ≤ (9 / 2) * P := E.hdir_le_Pst
  have hPs100 : 100 ≤ Ps := E.hPs100
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPsdir100 : 100 ≤ Ps_dir := hPs100.trans E.hPs_le_dir
  have hPsdir0 : 0 < Ps_dir := by linarith only [hPsdir100]
  have ha800 : 800 ≤ a := E.ha800
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have h1a : 1 ≤ 1 + a := by linarith only [ha1]
  have ha1_eq : a + 1 = 1 + a := add_comm a 1
  have hlogP4 : 4 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]
    have h1 : Real.exp (a / 2) ≤ P := by
      have hs : 1 ≤ √a := Real.one_le_sqrt.mpr ha1
      calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
        _ ≤ √a * Real.exp (a / 2) := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
        _ ≤ P := (Pstar_bounds ha1).1
    exact (Real.exp_le_exp.mpr (by linarith only [ha800])).trans h1
  have hlogPs4 : 4 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]
    have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 4).trans (by linarith only [hPs100])
  have hlog_Ps_2P : Real.log Ps ≤ 2 * Real.log P := by
    have h1 := Real.log_le_log hPs0 hPs_le_2P
    rw [Real.log_mul two_ne_zero hP0.ne'] at h1
    have hlog2 : Real.log 2 ≤ 4 := by linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
    linarith only [h1, hlog2, hlogP4]
  have hlog_dir_2P : Real.log Ps_dir ≤ 2 * Real.log P := by
    have h1 := Real.log_le_log hPsdir0 hdir_le_P
    rw [Real.log_mul (by norm_num) hP0.ne'] at h1
    have hlog92 : Real.log (9 / 2) ≤ 4 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 2 by norm_num)]
    linarith only [h1, hlog92, hlogP4]
  have hlog_P_2Ps : Real.log P ≤ 2 * Real.log Ps := by
    have h1 := Real.log_le_log hP0 hP_le_2Ps
    rw [Real.log_mul two_ne_zero hPs0.ne'] at h1
    have hlog2 : Real.log 2 ≤ 4 := by linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
    linarith only [h1, hlog2, hlogPs4]
  have hlog_P_2dir : Real.log P ≤ 2 * Real.log Ps_dir := by
    have hP_le_2dir : P ≤ 2 * Ps_dir := by linarith only [hP_le_2Ps, E.hPs_le_dir]
    have h1 := Real.log_le_log hP0 hP_le_2dir
    rw [Real.log_mul two_ne_zero hPsdir0.ne'] at h1
    have hlog2 : Real.log 2 ≤ 4 := by linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
    have hlogdir4 : 4 ≤ Real.log Ps_dir := hlogPs4.trans (Real.log_le_log hPs0 E.hPs_le_dir)
    linarith only [h1, hlog2, hlogdir4]
  have hc0_2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
  have hxg_le_cut : xof Ps innerC0 (K_g * Real.log Ps) ≤ cutX innerC0 P Kin := by
    unfold xof cutX
    have hnum : K_g * Real.log Ps - innerC0 ≤ (2 * K_g + 1) * Real.log P := by
      have h1 := mul_le_mul_of_nonneg_left hlog_Ps_2P (by linarith only [hKg100] : 0 ≤ K_g)
      linarith only [h1, (abs_le.mp hc0_2).1, hlogP4]
    have hdiv1 : (K_g * Real.log Ps - innerC0) / Ps ≤ (2 * K_g + 1) * Real.log P / Ps :=
      div_le_div_of_nonneg_right hnum hPs0.le
    have hinv : 1 / Ps ≤ 2 / P := by rw [div_le_div_iff₀ hPs0 hP0]; linarith only [hP_le_2Ps]
    have hdiv2 : (2 * K_g + 1) * Real.log P / Ps ≤ (4 * K_g + 2) * Real.log P / P := by
      calc (2 * K_g + 1) * Real.log P / Ps = ((2 * K_g + 1) * Real.log P) * (1 / Ps) := by ring
        _ ≤ ((2 * K_g + 1) * Real.log P) * (2 / P) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (4 * K_g + 2) * Real.log P / P := by ring
    have hdiv3 : (4 * K_g + 2) * Real.log P / P ≤ (Kin * Real.log P - innerC0) / P := by
      refine div_le_div_of_nonneg_right ?_ hP0.le
      have hK : 4 * K_g + 10 ≤ Kin := le_max_left _ _
      nlinarith only [hK, hlogP4, (abs_le.mp hc0_2).2]
    linarith only [hdiv1, hdiv2, hdiv3]
  have hxh_le_cut : xof Ps_dir innerC0 (K_H * Real.log Ps_dir) ≤ cutX innerC0 P Kin := by
    unfold xof cutX
    have hnum : K_H * Real.log Ps_dir - innerC0 ≤ (2 * K_H + 1) * Real.log P := by
      have h1 := mul_le_mul_of_nonneg_left hlog_dir_2P (by linarith only [hKH100] : 0 ≤ K_H)
      linarith only [h1, (abs_le.mp hc0_2).1, hlogP4]
    have hdiv1 : (K_H * Real.log Ps_dir - innerC0) / Ps_dir ≤ (2 * K_H + 1) * Real.log P / Ps_dir :=
      div_le_div_of_nonneg_right hnum hPsdir0.le
    have hinv : 1 / Ps_dir ≤ 2 / P := by
      rw [div_le_div_iff₀ hPsdir0 hP0]; linarith only [hP_le_2Ps, E.hPs_le_dir]
    have hdiv2 : (2 * K_H + 1) * Real.log P / Ps_dir ≤ (4 * K_H + 2) * Real.log P / P := by
      calc (2 * K_H + 1) * Real.log P / Ps_dir = ((2 * K_H + 1) * Real.log P) * (1 / Ps_dir) := by ring
        _ ≤ ((2 * K_H + 1) * Real.log P) * (2 / P) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (4 * K_H + 2) * Real.log P / P := by ring
    have hdiv3 : (4 * K_H + 2) * Real.log P / P ≤ (Kin * Real.log P - innerC0) / P := by
      refine div_le_div_of_nonneg_right ?_ hP0.le
      have hK : 8 * K_H + 10 ≤ Kin := le_max_right _ _
      nlinarith only [hK, hlogP4, (abs_le.mp hc0_2).2, hKH100]
    linarith only [hdiv1, hdiv2, hdiv3]
  have hpow_le : ∀ k : ℕ, k ≤ k_tot → (a + 1) ^ k ≤ (1 + a) ^ (k_tot : ℝ) := fun k hk => by
    rw [ha1_eq, Real.rpow_natCast]
    exact pow_le_pow_right₀ h1a hk
  have hpow_kpr : (a + 1) ^ k_pr ≤ (1 + a) ^ (k_tot : ℝ) :=
    hpow_le k_pr (le_trans (Nat.le_succ k_pr) ((le_max_left _ _).trans (le_max_left _ _)))
  have hpow_kW : (a + 1) ^ k_W ≤ (1 + a) ^ (k_tot : ℝ) :=
    hpow_le k_W (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hpow_22 : (a + 1) ^ 22 ≤ (1 + a) ^ (k_tot : ℝ) :=
    hpow_le 22 (le_trans (by omega) ((le_max_right _ _).trans (le_max_right _ _)))
  have hreal_cont : ∀ (U : (ouDomain ha₀).prod (ouDomain ha₀)),
      ContinuousOn (fun x => (ouRep ha₀ (U : X2Space (Canon.a K K' ν β₀)).1 x).re) (Ici 0) ∧
      ContinuousOn (fun x => (ouRep ha₀ (U : X2Space (Canon.a K K' ν β₀)).2 x).re) (Ici 0) ∧
      ContinuousOn (fun x => -(x * (ouRepD ha₀ (U : X2Space (Canon.a K K' ν β₀)).1 x).re)) (Ici 0) ∧
      ContinuousOn (fun x => -(x * (ouRepD ha₀ (U : X2Space (Canon.a K K' ν β₀)).2 x).re)) (Ici 0) := fun U => by
    let U1 : ouDomain ha₀ := ⟨(U : X2Space (Canon.a K K' ν β₀)).1, (Submodule.mem_prod.mp U.2).1⟩
    let U2 : ouDomain ha₀ := ⟨(U : X2Space (Canon.a K K' ν β₀)).2, (Submodule.mem_prod.mp U.2).2⟩
    exact ⟨Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ U1)).1,
      Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ U2)).1,
      (continuousOn_id.mul (Complex.continuous_re.comp_continuousOn (ouRep_domain ha₀ U1).1)).neg,
      (continuousOn_id.mul (Complex.continuous_re.comp_continuousOn (ouRep_domain ha₀ U2).1)).neg⟩
  obtain ⟨hDWS_env0, hDMS_env0, hMS_env0⟩ := modal_build_mode E hH hJ hKs100 hKH100 hKH_s hKH_50
    hKg100 hKstin100 hCW0 hCh0 hCH0 hCsp0 hNmode0 hND0 hKN0 hCpr0 hxg1 hxg32 hxg_le_cut hxh_le_cut
    (Canon.WS K K' ν β₀ hν1 hν2.le ha₀) (Canon.MS K K' ν β₀ hν1 hν2.le ha₀) rfl
    E.hWS_star hMS_star E.hWS_n E.hSpS.1 (fun x hx => (E.hSpS.2.2.1 x hx).2)
    (fun x hx => ⟨(E.hSpS.2.2.2 x hx).1, (E.hSpS.2.2.2 x hx).2.2.1, (E.hSpS.2.2.2 x hx).2.2.2.1⟩)
    hMS_prep hMS_n hMS_strip hMS_hot
  obtain ⟨hDWA_env0, hDMA_env0, hMA_env0⟩ := modal_build_mode E hH hJ hKs100 hKH100 hKH_s hKH_50
    hKg100 hKstin100 hCW0 hCh0 hCH0 hCsp0 hNmode0 hND0 hKN0 hCpr0 hxg1 hxg32 hxg_le_cut hxh_le_cut
    (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀) (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀) rfl
    E.hWA_star hMA_star E.hWA_n E.hSpA.1 (fun x hx => (E.hSpA.2.2.1 x hx).2)
    (fun x hx => ⟨(E.hSpA.2.2.2 x hx).1, (E.hSpA.2.2.2 x hx).2.2.1, (E.hSpA.2.2.2 x hx).2.2.2.1⟩)
    hMA_prep hMA_n hMA_strip hMA_hot
  have hcond : 1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 0 < Canon.a K K' ν β₀ := ⟨hν1, hν2.le, ha₀⟩
  have hWS_c := hreal_cont (Canon.WS K K' ν β₀ hν1 hν2.le ha₀)
  have hWA_c := hreal_cont (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀)
  have hMS_c := hreal_cont (Canon.MS K K' ν β₀ hν1 hν2.le ha₀)
  have hMA_c := hreal_cont (Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀)
  have hP1r : P ^ (1 : ℝ) = P := Real.rpow_one P
  have hPhr : P ^ ((1 : ℝ) / 2) = √P := (Real.sqrt_eq_rpow P).symm
  obtain ⟨hcDMSu, hcDMSv, hDMS_env⟩ := k8_transfer_src_pair (α := 1)
    (g1 := srcDMS_u K K' ν β₀) (g2 := srcDMS_v K K' ν β₀)
    (fun x => by dsimp only [srcDMS_u]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by dsimp only [srcDMS_v]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by rw [hP1r]) (fun x => by rw [hP1r]) hMS_c.2.2.1 hMS_c.2.2.2 (by rw [hP1r]; exact hDMS_env0)
  obtain ⟨hcDMAu, hcDMAv, hDMA_env⟩ := k8_transfer_src_pair (α := 1)
    (g1 := srcDMA_u K K' ν N₀ β₀) (g2 := srcDMA_v K K' ν N₀ β₀)
    (fun x => by dsimp only [srcDMA_u]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by dsimp only [srcDMA_v]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by rw [hP1r]) (fun x => by rw [hP1r]) hMA_c.2.2.1 hMA_c.2.2.2 (by rw [hP1r]; exact hDMA_env0)
  obtain ⟨hcDWSu, hcDWSv, hDWS_env⟩ := k8_transfer_src_pair (α := 1)
    (g1 := srcDWS_u K K' ν β₀) (g2 := srcDWS_v K K' ν β₀)
    (fun x => by dsimp only [srcDWS_u]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by dsimp only [srcDWS_v]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by rw [hP1r]) (fun x => by rw [hP1r]) hWS_c.2.2.1 hWS_c.2.2.2 (by rw [hP1r]; exact hDWS_env0)
  obtain ⟨hcDWAu, hcDWAv, hDWA_env⟩ := k8_transfer_src_pair (α := 1)
    (g1 := srcDWA_u K K' ν N₀ β₀) (g2 := srcDWA_v K K' ν N₀ β₀)
    (fun x => by dsimp only [srcDWA_u]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by dsimp only [srcDWA_v]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by rw [hP1r]) (fun x => by rw [hP1r]) hWA_c.2.2.1 hWA_c.2.2.2 (by rw [hP1r]; exact hDWA_env0)
  obtain ⟨hcMSu, hcMSv, hMS_env⟩ := k8_transfer_src_pair (α := 1 / 2)
    (g1 := srcMS_u K K' ν β₀) (g2 := srcMS_v K K' ν β₀)
    (fun x => by dsimp only [srcMS_u]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by dsimp only [srcMS_v]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by rw [hPhr]) (fun x => by rw [hPhr]) hMS_c.1 hMS_c.2.1 (by rw [hPhr]; exact hMS_env0)
  obtain ⟨hcMAu, hcMAv, hMA_env⟩ := k8_transfer_src_pair (α := 1 / 2)
    (g1 := srcMA_u K K' ν N₀ β₀) (g2 := srcMA_v K K' ν N₀ β₀)
    (fun x => by dsimp only [srcMA_u]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by dsimp only [srcMA_v]; by_cases hx : 0 ≤ x; exact (dite_eq_left ⟨hx, hcond.1, hcond.2.1, hcond.2.2⟩).trans (ite_eq_left hx).symm; exact (dite_eq_right fun h => hx h.1).trans (ite_eq_right hx).symm)
    (fun x => by rw [hPhr]) (fun x => by rw [hPhr]) hMA_c.1 hMA_c.2.1 (by rw [hPhr]; exact hMA_env0)
  have h2H_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ H := by
    rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hH])
  have hpart2_nn : 0 ≤ 100 * (C_sp + 2 * C_W * C_W * M_eig_c + C_pr + 1) := by positivity
  have hCpr_le : C_pr * (a + 1) ^ k_pr ≤ K_base * (1 + a) ^ (k_tot : ℝ) := by
    have hc : C_pr ≤ K_base := by
      dsimp only [K_base]
      have h1 : C_pr ≤ 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by
        have ha' : C_pr ≤ C_pr + C_sp + C_H + C_W + N_mode + 1 := by linarith only [hCsp0, hCH0, hCW0, hNmode0]
        calc C_pr = 1 * C_pr := (one_mul _).symm
          _ ≤ (20 * (2 : ℝ) ^ H) * (C_pr + C_sp + C_H + C_W + N_mode + 1) :=
              mul_le_mul (by linarith only [h2H_ge1]) ha' hCpr0 (by positivity)
      linarith only [h1, hpart2_nn, hKextra0]
    exact mul_le_mul hc hpow_kpr (by positivity) hKbase0
  have hNmode_le : N_mode * (a + 1) ^ 22 ≤ K_base * (1 + a) ^ (k_tot : ℝ) := by
    have hc : N_mode ≤ K_base := by
      dsimp only [K_base]
      have h1 : N_mode ≤ 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by
        have ha' : N_mode ≤ C_pr + C_sp + C_H + C_W + N_mode + 1 := by linarith only [hCpr0, hCsp0, hCH0, hCW0]
        calc N_mode = 1 * N_mode := (one_mul _).symm
          _ ≤ (20 * (2 : ℝ) ^ H) * (C_pr + C_sp + C_H + C_W + N_mode + 1) :=
              mul_le_mul (by linarith only [h2H_ge1]) ha' hNmode0 (by positivity)
      linarith only [h1, hpart2_nn, hKextra0]
    exact mul_le_mul hc hpow_22 (by positivity) hKbase0
  have hCW_le : C_W * (a + 1) ^ k_W ≤ K_base * (1 + a) ^ (k_tot : ℝ) := by
    have hc : C_W ≤ K_base := by
      dsimp only [K_base]
      have h1 : C_W ≤ 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) := by
        have ha' : C_W ≤ C_pr + C_sp + C_H + C_W + N_mode + 1 := by linarith only [hCpr0, hCsp0, hCH0, hNmode0]
        calc C_W = 1 * C_W := (one_mul _).symm
          _ ≤ (20 * (2 : ℝ) ^ H) * (C_pr + C_sp + C_H + C_W + N_mode + 1) :=
              mul_le_mul (by linarith only [h2H_ge1]) ha' hCW0 (by positivity)
      linarith only [h1, hpart2_nn, hKextra0]
    exact mul_le_mul hc hpow_kW (by positivity) hKbase0
  have hstrip_all := modal_strip_at_point hν1 hν2 ha₀ hKstrip hKs_in hKH_in
    hCpr_le hNmode_le hCW_le E hlogPs4 hlog_P_2Ps hlog_P_2dir hMS_strip hMA_strip
  exact ⟨hcDMSu, hcDMSv, hcDMAu, hcDMAv, hcDWSu, hcDWSv, hcDWAu, hcDWAv, hcMSu, hcMSv, hcMAu, hcMAv,
    hDMS_env, hDMA_env, hDWS_env, hDWA_env, hMS_env, hMA_env, hstrip_all⟩

/-- **Own-profile `OwnSourceEnvelope` and `ContinuousOn (Ici 0)` for ALL SIX normalized modal
columns `DM_i / P_b`, `Dφ̇_i / P_b` (`α = 1, q₀ = 3`) and `M_i / √P_b` (`α = 1/2, q₀ = 2`)**
(for both central indices `i ∈ {s, amp}`), together with local logarithmic strip bounds on
`{|η_t| ≤ K_strip log P_b}` for `M_i, φ_i, φ̇_i`. -/
lemma modal_own_envelopes_family (hF : ColdFamily K K') {ν N₀ H J K_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hKstrip : 0 ≤ K_strip) :
    ∃ (Kin K₀ m₀ β₁ : ℝ), 0 < Kin ∧ 0 ≤ K₀ ∧ 0 ≤ m₀ ∧ 0 < β₁ ∧
      ∀ β₀ ≥ β₁,
        let a := famA K K' ν β₀
        let P := famP K K' ν β₀
        ContinuousOn (srcDMS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDMS_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcDMA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcDMA_v K K' ν N₀ β₀) (Ici 0) ∧
        ContinuousOn (srcDWS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcDWS_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcDWA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcDWA_v K K' ν N₀ β₀) (Ici 0) ∧
        ContinuousOn (srcMS_u K K' ν β₀) (Ici 0) ∧ ContinuousOn (srcMS_v K K' ν β₀) (Ici 0) ∧
        ContinuousOn (srcMA_u K K' ν N₀ β₀) (Ici 0) ∧ ContinuousOn (srcMA_v K K' ν N₀ β₀) (Ici 0) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDMS_u K K' ν β₀ x / P) (fun x => srcDMS_v K K' ν β₀ x / P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDMA_u K K' ν N₀ β₀ x / P) (fun x => srcDMA_v K K' ν N₀ β₀ x / P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDWS_u K K' ν β₀ x / P) (fun x => srcDWS_v K K' ν β₀ x / P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin 1 3 K₀ m₀
          (fun x => srcDWA_u K K' ν N₀ β₀ x / P) (fun x => srcDWA_v K K' ν N₀ β₀ x / P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin (1 / 2) 2 K₀ m₀
          (fun x => srcMS_u K K' ν β₀ x / √P) (fun x => srcMS_v K K' ν β₀ x / √P) ∧
        OwnSourceEnvelope a P innerC0 H J Kin (1 / 2) 2 K₀ m₀
          (fun x => srcMA_u K K' ν N₀ β₀ x / √P) (fun x => srcMA_v K K' ν N₀ β₀ x / √P) ∧
        (∀ x ≥ 0, |etaCoord innerC0 P x| ≤ K_strip * Real.log P →
          |srcMS_u K K' ν β₀ x| + |srcMS_v K K' ν β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcMA_u K K' ν N₀ β₀ x| + |srcMA_v K K' ν N₀ β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcPhiS_u K K' ν β₀ x| + |srcPhiS_v K K' ν β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcPhiA_u K K' ν β₀ x| + |srcPhiA_v K K' ν β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcWS_u K K' ν β₀ x| + |srcWS_v K K' ν β₀ x| ≤ K₀ * (1 + a) ^ m₀ ∧
          |srcWA_u K K' ν N₀ β₀ x| + |srcWA_v K K' ν N₀ β₀ x| ≤ K₀ * (1 + a) ^ m₀) := by
  obtain ⟨bump, hbump_cont, hbump_supp, hbump_int⟩ := k8_exists_bump_witness
  let K_st_in : ℝ := 10 * K_strip + 100
  have hKstin0 : 0 ≤ K_st_in := by dsimp only [K_st_in]; linarith only [hKstrip]
  obtain ⟨K_s, K_H, C_ld, C_W, C_B, C_F, C_hot, C_cold, C_str, C_h, C_H, C_sp, N_mode, N_D, KN, Cq,
      k_ld, k_W, k_H, k_sp, hKs_in, hKs100, hKH_in, hKH100, hKH_s, hKH_50,
      _, hCW0, _, _, _, _, _, hCh0, hCH0, hCsp0, hNmode0, hND0, hKN0, _, β_bun, hbun⟩ :=
    Canon.canon_centralenv_bundle hF hν1 hν2 hN₀ hKstin0 hH
  obtain ⟨K_g, C_pr, k_pr, _, hKg100, hCpr0, β_pr, hpr⟩ :=
    Canon.centralenvv4_prepared_canon hF hν1 hν2 hN₀ hKstin0 hH hJ hbump_cont hbump_supp hbump_int
  let Kin : ℝ := max (4 * K_g + 10) (8 * K_H + 10)
  have hKin0 : 0 < Kin := lt_of_lt_of_le (by linarith only [hKg100]) (le_max_left _ _)
  let M_eig_c : ℝ := 500 * (K_H + 100) * (KN + 1 + N_mode + 3 * C_h + 1)
  have hMeig0 : 0 ≤ M_eig_c := by
    dsimp only [M_eig_c]
    have : 0 ≤ KN + 1 + N_mode + 3 * C_h + 1 := by linarith only [hKN0, hNmode0, hCh0]
    positivity
  let M_dil_c : ℝ := 2 * N_D + 2 * C_h + 1
  have hMdil0 : 0 ≤ M_dil_c := by dsimp only [M_dil_c]; linarith only [hND0, hCh0]
  let K_extra : ℝ := 100 * (C_sp + 2 * C_W * C_W * M_dil_c + (4 * (K_g + 1) + 1) * C_pr + 1)
  have hKextra0 : 0 ≤ K_extra := by
    dsimp only [K_extra]
    have : 0 ≤ K_g + 1 := by linarith only [hKg100]
    positivity
  let k_tot : ℕ := max (max (k_pr + 1) k_sp) (max (max k_H k_W) (2 * k_W + 25))
  let K_base : ℝ := 20 * (2 : ℝ) ^ H * (C_pr + C_sp + C_H + C_W + N_mode + 1) +
    100 * (C_sp + 2 * C_W * C_W * M_eig_c + C_pr + 1) + K_extra
  have hKbase0 : 0 ≤ K_base := by positivity
  let β₁ : ℝ := max (max β_bun β_pr) 1
  refine ⟨Kin, K_base, (k_tot : ℝ), β₁, hKin0, hKbase0, Nat.cast_nonneg k_tot,
    lt_of_lt_of_le one_pos (le_max_right _ _), fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, Ps_dir, E⟩ := hbun β₀ ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀))
  obtain ⟨_, _, _, hxg1, hxg32,
      _, _, hMS_star, hMS_prep, _, _, hMS_n, hMS_strip, _, _, _, hMS_hot,
      _, _, hMA_star, hMA_prep, _, _, hMA_n, hMA_strip, _, _, _, hMA_hot⟩ :=
    hpr β₀ ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))
  exact modal_own_at_point hν1 hν2 ha₀ hH hJ hKstrip hKs_in hKs100 hKH_in hKH100 hKH_s hKH_50
    hKg100 hCW0 hCh0 hCH0 hCsp0 hNmode0 hND0 hKN0 hCpr0 E hxg1 hxg32
    hMS_star hMS_prep hMS_n hMS_strip hMS_hot hMA_star hMA_prep hMA_n hMA_strip hMA_hot

end ModalOwnEnvelopes

end ThermoBlowup.Actual
