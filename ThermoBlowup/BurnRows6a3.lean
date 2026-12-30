/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 6a3: Lemma `preinterv4:pin`, Exterior Pinned Cauchy Transfer, and Theorem `preinterv4:sector`

Completes the intermediate-sector prepared source rows of paper Section `preinterv4` for the
constructed cold family (`hF : ColdFamily K K'`):

1. **`cauchyRes_pinProj_out_bounds`**: reusable exterior contour transfer for `Q_p (cauchyRes R 0 r z g)`
   and `ℓ (cauchyRes R 0 r z g)` (without losing `P` on `F_a`), reused verbatim by
   `BurnRows6a.lean` (`preinterv4:transition`) as well.
2. **`preinterv4_unproj_family`** and **`preinterv4_pin_family`** (**Lemma `preinterv4:pin`**,
   paper lines 13674–13681):
   - on the wider sector `Re z ≥ -σ |z|` (`0 ≤ σ ≤ 1/192`), `A₀ a² ≤ |z| ≤ P`, applies
     `BurnRows6a2.preinterv4_ambient_family`, `BurnRows6a2.pre_pin_profile_family`, and
     `BurnRows6a2.pre_pin_core_point` (with `h_end = 1 / (4 √|z|)` on `|z| ≤ min P P_s`, and
     direct ambient + `F_a` bounds on `min P P_s ≤ |z| ≤ P_s² / a¹²`) to establish
     `‖Q_p (R z g)‖_{Y₀} ≤ C_Q a^{D_Q} / P` and `|ℓ (R z g)| ≤ C_pin a^{D_pin} / (P |z|)`.
3. **`preinterv4_sector_family`** (**Theorem `preinterv4:sector`**, paper lines 13862–13883):
   - unprojected and centrally reduced (`Q_c g`) bounds `‖Q_p U‖_{Y₀} ≤ N(a) / P` and
     `|ℓ U| ≤ N(a) / (P |z|)` on the wider sector (`Re z ≥ -σ |z|`, `A₀ a² ≤ |z| ≤ P_s² / a¹²`);
   - filtered outputs `‖W_z‖_{Y₀} + |k_z| + |v_z| ≤ N(a) / P` on the wider sector;
   - spectral derivatives `j : ℕ` (in particular `j = 0, 1, 2`) on the smaller sector
     `Re z ≥ -(1/384) |z|`, `2 A₀ a² ≤ |z| ≤ P_s² / (2 a¹²)` with factor `|z|^{-j}`.
-/
import ThermoBlowup.BurnRows6a2

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Nat

namespace ThermoBlowup.BurnRows

open ThermoBlowup ThermoBlowup.AgmonScalar ThermoBlowup.SectorFrame ThermoBlowup.GreenIdent
  ThermoBlowup.R10 ThermoBlowup.SpecChain

/-! ### Section 1: Exterior contour transfer for `Q_p` and `ℓ` (`cauchyRes_pinProj_out_bounds`) -/

section ExteriorPinProj

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 800000 in
/-- **Exterior contour transfer for `Q_p (cauchyRes R 0 r z g)` and `ℓ (cauchyRes R 0 r z g)`**:
if `Q_p (R w g)` obeys `stripSup ≤ B_Qsup`, `a^{-1/4} ‖SE (Q_p (R w g)).1‖ ≤ B_QE`, and
`‖ℓ (R w g)‖ ≤ B_pin` on `sphere 0 r`, then for every `z` with `2 * r ≤ ‖z‖`,
`cauchyRes R 0 r z g` lies in `pairFormDomain ha` and `Q_p (cauchyRes R 0 r z g)`,
`ℓ (cauchyRes R 0 r z g)` obey the exact same bounds multiplied by `2 * r / ‖z‖` (no `P`-loss
on `F_a`!). -/
theorem cauchyRes_pinProj_out_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hr : 0 < r)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {Fa : 𝓗 × 𝓗} (hFa : R10.pairFormDomain ha Fa)
    {g : 𝓗 × 𝓗} {B_Qsup B_QE B_pin : ℝ}
    (hBQsup0 : 0 ≤ B_Qsup) (hBQE0 : 0 ≤ B_QE) (hBpin0 : 0 ≤ B_pin)
    (hQsup : ∀ w ∈ sphere (0 : ℂ) r,
      R10.stripSup ha P M (R10.pinProj ha ω P w' Fa (R w g)) ≤ B_Qsup)
    (hQE : ∀ w ∈ sphere (0 : ℂ) r,
      a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (R w g)).1‖ ≤ B_QE)
    (hpin : ∀ w ∈ sphere (0 : ℂ) r, ‖R10.pinX ha ω P w' (R w g)‖ ≤ B_pin)
    {z : ℂ} (hz : 2 * r ≤ ‖z‖) :
    R10.pairFormDomain ha (cauchyRes R 0 r z g) ∧
    R10.stripSup ha P M (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)) ≤
      (2 * r / ‖z‖) * B_Qsup ∧
    a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)).1‖ ≤
      (2 * r / ‖z‖) * B_QE ∧
    R10.y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)) ≤
      (2 * r / ‖z‖) * (B_Qsup + B_QE) ∧
    ‖R10.pinX ha ω P w' (cauchyRes R 0 r z g)‖ ≤ (2 * r / ‖z‖) * B_pin := by
  have hz_out : r < dist z 0 := by rw [dist_zero_right]; linarith
  have hz_ns : z ∉ sphere (0 : ℂ) r := by
    intro h; rw [mem_sphere_zero_iff_norm] at h; linarith
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h; rw [sub_eq_zero] at h; subst h; exact hz_ns hw
  have hφ : ContinuousOn (fun w => (w - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hiR : CircleIntegrable (fun w => (w - z)⁻¹ • R w) 0 r := cInt_integrable hr.le hRc hφ
  have hRg : ContinuousOn (fun w => R w g) (sphere (0 : ℂ) r) :=
    (ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc
  have hiRg : CircleIntegrable (fun w => (w - z)⁻¹ • R w g) 0 r :=
    (hφ.smul hRg).circleIntegrable hr.le
  have hdom : R10.pairFormDomain ha (cauchyRes R 0 r z g) :=
    R10.pairFormDomain.of_ouDomain (cauchyRes_T_out HR hr hS hRc hz_out g).1
  have hSq_int : cauchyRes R 0 r z g =
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), (w - z)⁻¹ • R w g := by
    rw [cauchyRes_eq, smul_apply, cInt_apply hiR g]
  -- 1. Pin functional `ℓ (cauchyRes R 0 r z g)` via `R10.pinCLM`
  let Lpin := R10.pinCLM a ω P w' hP0 hω hωs
  have hpin_eq_w : ∀ w ∈ sphere (0 : ℂ) r, R10.pinX ha ω P w' (R w g) = Lpin (R w g) := fun w hw =>
    R10.pinX_eq_pinCLM hP0 hω hωs (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).2
  have hpin_cint : R10.pinX ha ω P w' (cauchyRes R 0 r z g) =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) := by
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hdom.2, hSq_int, map_smul, smul_eq_mul,
      ← clm_circleIntegral Lpin hiRg]
    congr 1
    refine circleIntegral.integral_congr hr.le fun w hw => ?_
    rw [map_smul, smul_eq_mul, hpin_eq_w w hw]
  have hpin_bd : ‖R10.pinX ha ω P w' (cauchyRes R 0 r z g)‖ ≤ (2 * r / ‖z‖) * B_pin := by
    rw [hpin_cint]
    exact cauchy_ext_norm_le_complex hr hBpin0 hz hpin
  -- 2. Weighted fuel energy of `Q_p (cauchyRes R 0 r z g)` via a continuous linear map
  let QCLM : (𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗) :=
    ContinuousLinearMap.id ℂ (𝓗 × 𝓗) - (ContinuousLinearMap.toSpanSingleton ℂ Fa).comp Lpin
  have hQ_eq : ∀ {U : 𝓗 × 𝓗}, U.2 ∈ formDomain ha →
      R10.pinProj ha ω P w' Fa U = QCLM U := fun {U} hU2 => by
    unfold R10.pinProj
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hU2]
    rfl
  let LSE : (𝓗 × 𝓗) →L[ℂ] 𝓗 :=
    ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗)).comp QCLM
  have hSE_bd : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)).1‖ ≤
      (2 * r / ‖z‖) * B_QE := by
    have hSE_cint : (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)).1 =
        (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r),
          (w - z)⁻¹ • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (R w g)).1 := by
      have hL : (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)).1 =
          LSE (cauchyRes R 0 r z g) := by
        rw [hQ_eq hdom.2]; rfl
      rw [hL, hSq_int, map_smul, ← clm_circleIntegral LSE hiRg]
      congr 1
      refine circleIntegral.integral_congr hr.le fun w hw => ?_
      rw [map_smul]; congr 1
      have hRw2 := (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).2
      rw [hQ_eq hRw2]; rfl
    have h1 := cauchy_ext_norm_le hr (by positivity : 0 ≤ a ^ (1 / 4 : ℝ) * B_QE) hz
      (f := fun w => (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (R w g)).1) fun w hw => by
        have hEw := hQE w hw
        have ha14 : 0 < a ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ha _
        have hinv : (a ^ (-(1 / 4 : ℝ)))⁻¹ = a ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_neg ha.le, neg_neg]
        calc ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (R w g)).1‖
            = (a ^ (-(1 / 4 : ℝ)))⁻¹ *
                (a ^ (-(1 / 4 : ℝ)) *
                  ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (R w g)).1‖) := by
              field_simp [ha14.ne']
          _ ≤ (a ^ (-(1 / 4 : ℝ)))⁻¹ * B_QE := mul_le_mul_of_nonneg_left hEw (inv_nonneg.mpr ha14.le)
          _ = a ^ (1 / 4 : ℝ) * B_QE := by rw [hinv]
    rw [hSE_cint]
    have ha_mul : a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    calc a ^ (-(1 / 4 : ℝ)) * ‖(2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r),
            (w - z)⁻¹ • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa (R w g)).1‖
        ≤ a ^ (-(1 / 4 : ℝ)) * ((2 * r / ‖z‖) * (a ^ (1 / 4 : ℝ) * B_QE)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha.le _)
      _ = (a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ)) * ((2 * r / ‖z‖) * B_QE) := by ring
      _ = (2 * r / ‖z‖) * B_QE := by rw [ha_mul, one_mul]
  -- 3. Strip sup bound for `Q_p (cauchyRes R 0 r z g)` via `ouRep_cauchyRes_out_fst/snd` + `hpin_cint`
  have hw₀ : circleMap (0 : ℂ) r 0 ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
    hS (circleMap_mem_sphere 0 hr.le 0)
  let w₀ : ℂ := circleMap (0 : ℂ) r 0
  have hFcont : ContinuousOn (fun w => g + (w₀ - w) • R w g) (sphere (0 : ℂ) r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRg)
  have hfac : ∀ w ∈ sphere (0 : ℂ) r, R w g = R w₀ (g + (w₀ - w) • R w g) := fun w hw => by
    have h1 := congrArg (fun T : (𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗) => T g) (HR.factor hw₀ (hS hw))
    simpa only [add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using h1
  have hpin_cont : ContinuousOn (fun w => R10.pinX ha ω P w' (R w g)) (sphere (0 : ℂ) r) :=
    (Lpin.continuous.comp_continuousOn hRg).congr hpin_eq_w
  have hQsup_bd : R10.stripSup ha P M (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)) ≤
      (2 * r / ‖z‖) * B_Qsup := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    have hsm_z1 : R10.pinX ha ω P w' (cauchyRes R 0 r z g) • Fa.1 ∈ formDomain ha :=
      smul_mem_formDomain ha _ hFa.1
    have hsm_z2 : R10.pinX ha ω P w' (cauchyRes R 0 r z g) • Fa.2 ∈ formDomain ha :=
      smul_mem_formDomain ha _ hFa.2
    constructor
    · -- First component
      let ev₁ := resEvalFst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0
      have hrep1_cont : ContinuousOn (fun w => ouRep ha (R w g).1 x) (sphere (0 : ℂ) r) :=
        (ev₁.continuous.comp_continuousOn hFcont).congr fun w hw => by rw [hfac w hw]; rfl
      have hi1 : CircleIntegrable (fun w => (w - z)⁻¹ * ouRep ha (R w g).1 x) 0 r :=
        (hφ.mul hrep1_cont).circleIntegrable hr.le
      have hi2 : CircleIntegrable (fun w => (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.1 x) 0 r :=
        ((hφ.mul hpin_cont).mul continuousOn_const).circleIntegrable hr.le
      have hQ1_eq : ouRep ha (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)).1 x =
          (2 * π * I : ℂ)⁻¹ *
            ∮ w in C(0, r), (w - z)⁻¹ * ouRep ha (R10.pinProj ha ω P w' Fa (R w g)).1 x := by
        show ouRep ha ((cauchyRes R 0 r z g).1 - R10.pinX ha ω P w' (cauchyRes R 0 r z g) • Fa.1) x = _
        rw [ouRep_sub_of_mem' ha hdom.1 hsm_z1 (sub_mem_formDomain' ha hdom.1 hsm_z1) hx0,
          ouRep_smul_of_mem ha _ hFa.1 hsm_z1 hx0,
          ouRep_cauchyRes_out_fst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hr hS hRc hz_ns hx0 g,
          hpin_cint, mul_assoc ((2 * π * I : ℂ)⁻¹), ← mul_sub]
        congr 1
        have hmul_c : (∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) * ouRep ha Fa.1 x =
            ∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.1 x := by
          rw [mul_comm, ← smul_eq_mul, ← circleIntegral.integral_smul]
          refine circleIntegral.integral_congr hr.le fun w _ => by rw [smul_eq_mul]; ring
        rw [hmul_c, ← circleIntegral.integral_sub hi1 hi2]
        refine circleIntegral.integral_congr hr.le fun w hw => ?_
        have hRw1 := (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).1
        have hsm_w1 : R10.pinX ha ω P w' (R w g) • Fa.1 ∈ formDomain ha := smul_mem_formDomain ha _ hFa.1
        change _ = (w - z)⁻¹ * ouRep ha ((R w g).1 - R10.pinX ha ω P w' (R w g) • Fa.1) x
        rw [ouRep_sub_of_mem' ha hRw1 hsm_w1 (sub_mem_formDomain' ha hRw1 hsm_w1) hx0,
          ouRep_smul_of_mem ha _ hFa.1 hsm_w1 hx0]
        ring
      rw [hQ1_eq]
      exact cauchy_ext_norm_le_complex hr hBQsup0 hz fun w hw =>
        (R10.norm_ouRep_fst_le_stripSup hP0
          ((R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).sub (hFa.smul _)) hx).trans (hQsup w hw)
    · -- Second component
      let ev₂ := resEvalSnd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0
      have hrep2_cont : ContinuousOn (fun w => ouRep ha (R w g).2 x) (sphere (0 : ℂ) r) :=
        (ev₂.continuous.comp_continuousOn hFcont).congr fun w hw => by rw [hfac w hw]; rfl
      have hi1 : CircleIntegrable (fun w => (w - z)⁻¹ * ouRep ha (R w g).2 x) 0 r :=
        (hφ.mul hrep2_cont).circleIntegrable hr.le
      have hi2 : CircleIntegrable (fun w => (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.2 x) 0 r :=
        ((hφ.mul hpin_cont).mul continuousOn_const).circleIntegrable hr.le
      have hQ2_eq : ouRep ha (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)).2 x =
          (2 * π * I : ℂ)⁻¹ *
            ∮ w in C(0, r), (w - z)⁻¹ * ouRep ha (R10.pinProj ha ω P w' Fa (R w g)).2 x := by
        show ouRep ha ((cauchyRes R 0 r z g).2 - R10.pinX ha ω P w' (cauchyRes R 0 r z g) • Fa.2) x = _
        rw [ouRep_sub_of_mem' ha hdom.2 hsm_z2 (sub_mem_formDomain' ha hdom.2 hsm_z2) hx0,
          ouRep_smul_of_mem ha _ hFa.2 hsm_z2 hx0,
          ouRep_cauchyRes_out_snd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hr hS hRc hz_ns hx0 g,
          hpin_cint, mul_assoc ((2 * π * I : ℂ)⁻¹), ← mul_sub]
        congr 1
        have hmul_c : (∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g)) * ouRep ha Fa.2 x =
            ∮ w in C(0, r), (w - z)⁻¹ * R10.pinX ha ω P w' (R w g) * ouRep ha Fa.2 x := by
          rw [mul_comm, ← smul_eq_mul, ← circleIntegral.integral_smul]
          refine circleIntegral.integral_congr hr.le fun w _ => by rw [smul_eq_mul]; ring
        rw [hmul_c, ← circleIntegral.integral_sub hi1 hi2]
        refine circleIntegral.integral_congr hr.le fun w hw => ?_
        have hRw2 := (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).2
        have hsm_w2 : R10.pinX ha ω P w' (R w g) • Fa.2 ∈ formDomain ha := smul_mem_formDomain ha _ hFa.2
        change _ = (w - z)⁻¹ * ouRep ha ((R w g).2 - R10.pinX ha ω P w' (R w g) • Fa.2) x
        rw [ouRep_sub_of_mem' ha hRw2 hsm_w2 (sub_mem_formDomain' ha hRw2 hsm_w2) hx0,
          ouRep_smul_of_mem ha _ hFa.2 hsm_w2 hx0]
        ring
      rw [hQ2_eq]
      exact cauchy_ext_norm_le_complex hr hBQsup0 hz fun w hw =>
        (R10.norm_ouRep_snd_le_stripSup hP0
          ((R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).sub (hFa.smul _)) hx).trans (hQsup w hw)
  have hQy0_bd : R10.y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (cauchyRes R 0 r z g)) ≤
      (2 * r / ‖z‖) * (B_Qsup + B_QE) := by
    unfold R10.y0Norm
    linarith only [hQsup_bd, hSE_bd,
      show (2 * r / ‖z‖) * (B_Qsup + B_QE) = (2 * r / ‖z‖) * B_Qsup + (2 * r / ‖z‖) * B_QE by ring]
  exact ⟨hdom, hQsup_bd, hSE_bd, hQy0_bd, hpin_bd⟩

end ExteriorPinProj

/-! ### Section 2: Unprojected sector pinned gain (`preinterv4_unproj_family`) & Lemma `preinterv4:pin` -/

section PreInterPinFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Unprojected prepared sector gain on the FULL wider sector** (`A₀ a² ≤ ‖z‖ ≤ P_s² / a¹²`):
combines `preinterv4_ambient_family` (`K_w = K_Z`, `c_adj = 1/4`), `pre_pin_profile_family`,
`pre_pin_core_point` (for `‖z‖ ≤ min P P_s`), and direct ambient + `F_a` bounds (for
`min P P_s ≤ ‖z‖ ≤ P_s² / a¹²`), proving:
* `‖Q_p (R z g)‖_{Y₀} ≤ C_Q * a ^ D_Q / P` (with separate `stripSup` and `√E` bounds),
* `‖ℓ (R z g)‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖)`. -/
theorem preinterv4_unproj_family (hF : ColdFamily K K') {ν M H J Kg C_N D_N : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ A₀ C_Qsup C_QE D_Q C_pin D_pin β₀ : ℝ,
      2 ≤ A₀ ∧ 0 < C_Qsup ∧ 0 < C_QE ∧ 0 ≤ D_Q ∧ 0 < C_pin ∧ 0 ≤ D_pin ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (Ps : ℝ) (_ : 0 < Ps),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          R10.pairFormDomain ha Fa ∧
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
            ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
              z ∈ nonEig 𝓛 ∧
              ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
                R10.pairFormDomain ha (R z g) ∧
                R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
                  C_Qsup * a ^ D_Q / P ∧
                a ^ (-(1 / 4 : ℝ)) *
                  ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
                    (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖ ≤
                  C_QE * a ^ D_Q / P ∧
                R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
                  (C_Qsup + C_QE) * a ^ D_Q / P ∧
                ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤
                  C_pin * a ^ D_pin / (P * ‖z‖) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨K_Z, C_rel, C_pin_c, β_prof, hKZ1, hCrel0, hCpinc0, hprof⟩ :=
    pre_pin_profile_family hF hν1 hν2 hM0 hH6 hKg0 hω hωs hd₀
  obtain ⟨A₀, C_amb, D_amb, C_loc, D_loc, C_pin, D_pin, C_SE, D_SE, β_amb,
    hA₀2, hCamb0, hDamb0, hCloc0, hDloc0, hCpin0, hDpin0, hCSE0, hDSE0, hamb⟩ :=
    preinterv4_ambient_family hF hν1 hν2 (K_w := K_Z) (c_adj := 1 / 4)
      (by linarith only [hKZ1]) (by norm_num) hH6 hJ0 hKg0 hCN0 hDN0 hω hωs hd₀
  obtain ⟨C_Fa, _, β_rc, hCFa0, _, hrc⟩ :=
    refCol_y0_pin_family hF (M₁ := max M 1) hν1 hν2.le (le_max_right M 1) hω hωs hd₀
  let pp : PrePinParams :=
    { J := J, C_ord := C_amb, D_ord := D_amb, C_amp := C_loc, D_amp := D_loc,
      C_z := C_loc, D_z := D_loc, C_ep := 4 * C_loc, D_ep := D_loc,
      C_N := C_N, D_N := D_N, K_Z := K_Z, C_rel := C_rel, C_pin_c := C_pin_c,
      hJ0 := hJ0, hCord0 := hCamb0.le, hDord0 := hDamb0, hCamp0 := hCloc0.le, hDamp0 := hDloc0,
      hCz0 := hCloc0.le, hDz0 := hDloc0, hCep0 := by positivity, hDep0 := hDloc0,
      hCN0 := hCN0, hDN0 := hDN0, hKZ1 := hKZ1, hCrel0 := hCrel0.le, hCpinc0 := hCpinc0 }
  obtain ⟨C_Qsup, hCQsup_def⟩ : ∃ x : ℝ,
      x = max (2 * pp.Bst) (2 * C_loc + 2 * C_pin * C_Fa) + 1 := ⟨_, rfl⟩
  obtain ⟨C_QE, hCQE_def⟩ : ∃ x : ℝ,
      x = max pp.BE (4 * C_SE + 2 * C_pin * C_Fa) + 1 := ⟨_, rfl⟩
  obtain ⟨D_Q, hDQ_def⟩ : ∃ x : ℝ,
      x = max pp.Dpin (max D_loc (max D_SE D_pin)) := ⟨_, rfl⟩
  have hCQsup0 : 0 < C_Qsup := by
    rw [hCQsup_def]; have := pp.Bst_nonneg; linarith only [le_max_left (2 * pp.Bst) (2 * C_loc + 2 * C_pin * C_Fa), this]
  have hCQE0 : 0 < C_QE := by
    rw [hCQE_def]; have := pp.BE_nonneg; linarith only [le_max_left pp.BE (4 * C_SE + 2 * C_pin * C_Fa), this]
  have hDQ0 : 0 ≤ D_Q := by rw [hDQ_def]; exact le_trans pp.Dpin_nonneg (le_max_left _ _)
  let β₀ : ℝ := max (max β_prof β_amb) β_rc
  refine ⟨A₀, C_Qsup, C_QE, D_Q, C_pin, D_pin, β₀, hA₀2, hCQsup0, hCQE0, hDQ0, hCpin0, hDpin0,
    fun β hβ => ?_⟩
  have hβ_prof : β_prof ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_amb : β_amb ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_rc : β_rc ≤ β := (le_max_right _ _).trans hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  obtain ⟨ha, Pr, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HR, ⟨ξm, hξm, hmax, hPsdef⟩, hamb_pts⟩ :=
    hamb β hβ_amb
  obtain ⟨_, Ps_p, s, Z, ⟨ξm_p, hξm_p, hmax_p, hPs_p_def⟩, ha1, hP12, hPs12,
    hP_Ps1, hP_Ps2, hP_exp, haP, haPs, hZ10, hZPs, hZ_le, hZdef, hεrel_half,
    hs1, hs_Kg, hs_xh, hxh_74, hxc_lo, hxh_hi, hxc_gauss, hstrip_lo, hstrip_hi,
    hobs_sub, hexp_xh, hexp_end, hrel, hW_den, hcold_Y1', hpin_sub,
    hFa_dom, hFa_rep1, hFa_rep2, hFa_cold, hFa_strip, hpin_half, hCpinc_le, hPr_all⟩ :=
    hprof β hβ_prof
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFa_y0_all⟩ := hrc β hβ_rc
  have hPs_eq : Ps_p = Ps := by
    rw [hPs_p_def, hPsdef]; unfold asmP; rw [le_antisymm (hmax_p ξm hξm) (hmax ξm_p hξm_p)]
  rw [hPs_eq] at hPs12 hP_Ps1 hP_Ps2 haPs hZPs hZdef hεrel_half hs_xh hxh_74 hxc_lo hxh_hi
  rw [hPs_eq] at hxc_gauss hstrip_lo hstrip_hi hobs_sub hexp_xh hrel hcold_Y1' hpin_sub hFa_cold hFa_strip hPr_all
  obtain ⟨hEc, hFc, hE_glob, hF_glob, hE_s3, hF_s3, hF_74, hE_cold, hE_core,
    hcold_EF, hhot_EF, hFa_hot⟩ := hPr_all Pr hPE hPF
  have hP0 : 0 < P := by linarith only [hP12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have hM_le_M1 : M ≤ max M 1 := le_max_left M 1
  have hFa_y0 : R10.y0Norm ha Pr P M Fa ≤ C_Fa * P := by
    refine le_trans ?_ (hFa_y0_all Pr hPE)
    unfold R10.y0Norm
    have hs : R10.stripSup ha P M Fa ≤ R10.stripSup ha P (max M 1) Fa :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 hM_le_M1 hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 hM_le_M1 hx)⟩
    linarith only [hs]
  have hFa_sup : R10.stripSup ha P M Fa ≤ C_Fa * P := by
    have hE0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ := by positivity
    unfold R10.y0Norm at hFa_y0; linarith only [hFa_y0, hE0]
  have hFa_SE : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_Fa * P := by
    have hs0 := R10.stripSup_nonneg ha P M Fa
    unfold R10.y0Norm at hFa_y0; linarith only [hFa_y0, hs0]
  -- Power comparisons into `a ^ D_Q`
  have hpow_pp : a ^ pp.Dpin ≤ a ^ D_Q :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hDQ_def]; exact le_max_left _ _)
  have hpow_loc : a ^ D_loc ≤ a ^ D_Q :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hDQ_def]; exact (le_max_left _ _).trans (le_max_right _ _))
  have hpow_SE : a ^ D_SE ≤ a ^ D_Q :=
    Real.rpow_le_rpow_of_exponent_le ha1
      (by rw [hDQ_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hpow_pin : a ^ D_pin ≤ a ^ D_Q :=
    Real.rpow_le_rpow_of_exponent_le ha1
      (by rw [hDQ_def]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨ha, Pr, R, Ps, hPs0, hPE, hPμ, hPF, HR, ⟨ξm, hξm, hmax, hPsdef⟩, hFa_dom,
    fun σ hσ0 hσ z hre hzlo hzhi => ?_⟩
  obtain ⟨hzR, hpts⟩ := hamb_pts σ hσ0 hσ z hre hzlo hzhi
  refine ⟨hzR, fun g hg => ?_⟩
  obtain ⟨hU_dom, hU_amb, hU_loc, hU_pin, hU_SE⟩ := hpts g hg
  have hR_ge2 : 2 ≤ ‖z‖ := by nlinarith only [hA₀2, hzlo, ha1]
  have hR0 : 0 < ‖z‖ := by linarith only [hR_ge2]
  have hsqR_ge_a : a ≤ √‖z‖ := by
    have h1 : a ^ 2 ≤ ‖z‖ := by nlinarith only [hA₀2, hzlo, sq_nonneg a]
    calc a = √(a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ ≤ √‖z‖ := Real.sqrt_le_sqrt h1
  have hsqR1 : 1 ≤ √‖z‖ := ha1.trans hsqR_ge_a
  -- Split into `‖z‖ ≤ min P Ps` (Steps 2–5 via `pre_pin_core_point`) vs `min P Ps ≤ ‖z‖` (direct ambient!)
  have hQp_bounds :
      R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤ C_Qsup * a ^ D_Q / P ∧
      a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖ ≤ C_QE * a ^ D_Q / P := by
    by_cases hlow : ‖z‖ ≤ min P Ps
    · -- Regime 1: `‖z‖ ≤ min P Ps` → `pre_pin_core_point` with `h_end = 1 / (4 √‖z‖)`
      have hzP : ‖z‖ ≤ P := hlow.trans (min_le_left _ _)
      have hzPs : ‖z‖ ≤ Ps := hlow.trans (min_le_right _ _)
      let h_end : ℝ := 1 / (4 * √‖z‖)
      let N_amp : ℝ := C_loc * a ^ D_loc / ‖z‖
      have hhend0 : 0 < h_end := by dsimp only [h_end]; positivity
      have hhend_a : h_end ≤ 1 / (4 * a) := by
        dsimp only [h_end]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hsqR_ge_a]
      have hNamp0 : 0 ≤ N_amp := by dsimp only [N_amp]; positivity
      have hNamp_le : N_amp ≤ pp.C_amp * a ^ pp.D_amp :=
        div_le_self (by positivity) (by linarith only [hR_ge2])
      have hzN_le : ‖z‖ * N_amp ≤ pp.C_z * a ^ pp.D_z := by
        dsimp only [N_amp]; rw [mul_div_cancel₀ _ hR0.ne']
      have hep_le : N_amp / h_end ≤ pp.C_ep * a ^ pp.D_ep := by
        dsimp only [N_amp, h_end]
        have heq : C_loc * a ^ D_loc / ‖z‖ / (1 / (4 * √‖z‖)) = (4 * C_loc * a ^ D_loc) / √‖z‖ := by
          have hsq0 : √‖z‖ ≠ 0 := (Real.sqrt_pos.mpr hR0).ne'
          calc C_loc * a ^ D_loc / ‖z‖ / (1 / (4 * √‖z‖))
              = C_loc * a ^ D_loc / (√‖z‖ * √‖z‖) / (1 / (4 * √‖z‖)) := by rw [Real.mul_self_sqrt hR0.le]
            _ = (4 * C_loc * a ^ D_loc) / √‖z‖ := by field_simp [hsq0]
        rw [heq]; exact div_le_self (by positivity) hsqR1
      have hU_ord : ‖R z g‖ ≤ pp.C_ord * a ^ pp.D_ord := by
        refine hU_amb.trans (div_le_self (by positivity) ?_)
        have hsqP1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
        nlinarith only [hR_ge2, hsqP1]
      have hxc_h : 1 / 2 ≤ xof Ps innerC0 (-Z) - h_end := by
        have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [ha1]
        linarith only [hstrip_lo, hhend_a, h12a]
      have hxh_h : xof Ps innerC0 Z + h_end ≤ 3 / 2 := by
        have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [ha1]
        linarith only [hstrip_hi, hhend_a, h12a]
      have hU_amp : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - h_end) (xof Ps innerC0 Z + h_end),
          ‖ouRep ha (R z g).1 x‖ ≤ N_amp ∧ ‖ouRep ha (R z g).2 x‖ ≤ N_amp := fun x hx => by
        refine hU_loc x ⟨by linarith only [hxc_h, hx.1], ?_⟩
        have h1 : xof Ps innerC0 Z + h_end = xof Ps innerC0 (K_Z * Real.log Ps) + (1 / 4) / √‖z‖ := by
          rw [hZdef]; dsimp only [h_end]; ring
        linarith only [hx.2, h1]
      have hz10a : 10 * a ≤ ‖z‖ := by
        have ha5 : 5 ≤ a := by
          -- From `P ≥ 10^12` and `a ≥ 1`, actually `a ≥ 5` follows from `2 A₀ a²` or `Z ≤ (K_Z + 1) a`!
          -- Wait: even simpler: `pre_pin_profile_family` gives `1 ≤ a`, wait `ha1` is `1 ≤ a`!
          -- Let's check: we need `10 * a ≤ ‖z‖`! Since `A₀ ≥ 2` and `‖z‖ ≥ A₀ a²`, we only need `a ≥ 5`!
          -- Better: `hP_exp : Real.exp (a / 2) ≤ P` doesn't force `a ≥ 5`, `hP12` does!
          -- Because `P ≤ 4 * √a * exp (a / 2)`! Wait: `a ≥ 5` if `a < 5` then `4 * √a * exp (a / 2) ≤ 4 * 3 * exp 3 ≤ 12 * 27 = 324 < 10^12`!
          by_contra hlt; push Not at hlt
          have hP_up := (Pstar_bounds ha1).2
          have hsa : √a ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hlt]⟩
          have hexp3 : Real.exp (a / 2) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith only [hlt])
          have he3 : Real.exp 3 ≤ 27 := by
            rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            have h1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            calc Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 3
              _ = 27 := by norm_num
          have : P ≤ 324 := by
            show Pstar a ≤ 324
            have h1 : 4 * √a * Real.exp (a / 2) ≤ 4 * 3 * 27 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsa (by norm_num)) (hexp3.trans he3) (Real.exp_pos _).le (by norm_num)
            linarith only [hP_up, h1]
          linarith only [this, hP12]
        nlinarith only [hA₀2, hzlo, ha5, ha]
      have hzsec : -(11 / 20 * ‖z‖) ≤ z.re := by nlinarith only [hre, hσ, hR0]
      have hzre : -(P / 4) ≤ z.re := by nlinarith only [hre, hσ, hzP, hR0]
      obtain ⟨_, hstrip_core, hE_core_bd, _⟩ := pre_pin_core_point pp Pr ha ha1 hν1 hν2 hν0
        hPμ0.1 hPμ0.2 hEc hFc hPE hPF HR hzR rfl hP12 hPs12 hP_Ps1 hP_Ps2 hP_exp haP haPs hH6
        hZ10 hZPs hZ_le hhend0 hhend_a hNamp0 hNamp_le hzN_le hep_le hεrel_half
        hzsec hz10a hzP hzPs hzre hs1 hs_Kg hs_xh hxh_74 hxc_lo hxh_hi hxc_gauss hxc_h hxh_h
        hobs_sub hE_glob hF_glob hE_s3 hF_s3 hF_74 hE_cold hE_core
        (fun x hx => hcold_EF x ⟨by linarith only [hx.1, hhend_a], hx.2⟩)
        (fun x hx => hhot_EF x ⟨hx.1, by linarith only [hx.2, hhend_a]⟩)
        hexp_xh hexp_end hrel hW_den hcold_Y1' hω hωs hpin_sub
        hFa_dom hFa_rep1 hFa_rep2 hFa_cold hFa_strip hFa_hot hpin_half hCpinc_le hg hU_ord hU_amp
      constructor
      · refine hstrip_core.trans (div_le_div_of_nonneg_right ?_ hP0.le)
        have hc : 2 * pp.Bst ≤ C_Qsup := by
          rw [hCQsup_def]; linarith only [le_max_left (2 * pp.Bst) (2 * C_loc + 2 * C_pin * C_Fa)]
        exact mul_le_mul hc hpow_pp (by positivity) hCQsup0.le
      · refine hE_core_bd.trans (div_le_div_of_nonneg_right ?_ hP0.le)
        have hc : pp.BE ≤ C_QE := by
          rw [hCQE_def]; linarith only [le_max_left pp.BE (4 * C_SE + 2 * C_pin * C_Fa)]
        exact mul_le_mul hc hpow_pp (by positivity) hCQE0.le
    · -- Regime 2: `min P Ps < ‖z‖` → `P / 2 ≤ ‖z‖`, direct ambient + `F_a` bounds!
      push Not at hlow
      have hP2_le_R : P / 2 ≤ ‖z‖ := by
        rcases le_or_gt P Ps with hPP | hPP
        · rw [min_eq_left hPP] at hlow; linarith only [hlow, hP0]
        · rw [min_eq_right hPP.le] at hlow; linarith only [hlow, hP_Ps1]
      have hinvR : 1 / ‖z‖ ≤ 2 / P := by
        rw [div_le_div_iff₀ hR0 hP0]; linarith only [hP2_le_R]
      have hinvRP : 1 / √(‖z‖ * P) ≤ 2 / P := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hR0 hP0)) hP0]
        have hsq : P ^ 2 ≤ (2 * √(‖z‖ * P)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hR0.le hP0.le)]
          nlinarith only [hP2_le_R, hP0]
        rw [one_mul]
        exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq
      -- Strip sup of `R z g` on `obsStrip P M ⊆ [0, x(Z) + 1/(4 √R)]`
      have hU_sup : R10.stripSup ha P M (R z g) ≤ C_loc * a ^ D_loc / ‖z‖ := by
        refine R10.stripSup_le (by positivity) fun x hx => ?_
        have hxZ := hobs_sub hx
        refine hU_loc x ⟨by linarith only [hxc_lo, hxZ.1], ?_⟩
        rw [← hZdef]; linarith only [hxZ.2, show (0 : ℝ) ≤ (1 / 4) / √‖z‖ by positivity]
      -- Triangle inequality `Q_p U = U - (ℓ U) • Fa`
      have hpin_Fa_bound : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ * (C_Fa * P) ≤
          2 * C_pin * C_Fa * a ^ D_Q / P := by
        calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ * (C_Fa * P)
            ≤ (C_pin * a ^ D_pin / (P * ‖z‖)) * (C_Fa * P) :=
              mul_le_mul_of_nonneg_right hU_pin (by positivity)
          _ = C_pin * C_Fa * a ^ D_pin * (1 / ‖z‖) := by field_simp [hP0.ne', hR0.ne']
          _ ≤ C_pin * C_Fa * a ^ D_Q * (2 / P) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_pin (by positivity)) hinvR (by positivity) (by positivity)
          _ = 2 * C_pin * C_Fa * a ^ D_Q / P := by ring
      constructor
      · have htri : R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
            R10.stripSup ha P M (R z g) +
              ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ * R10.stripSup ha P M Fa := by
          unfold R10.pinProj
          rw [sub_eq_add_neg, ← neg_smul]
          have h1 := R10.stripSup_add_le (M := M) hP0 hU_dom
            (hFa_dom.smul (-R10.pinX ha ω P (asmW' K K' β ν y) (R z g)))
          have h2 := R10.stripSup_smul_le (M := M) hP0 (-R10.pinX ha ω P (asmW' K K' β ν y) (R z g)) hFa_dom
          rw [norm_neg] at h2
          linarith only [h1, h2]
        have ht1 : R10.stripSup ha P M (R z g) ≤ 2 * C_loc * a ^ D_Q / P := by
          calc R10.stripSup ha P M (R z g) ≤ C_loc * a ^ D_loc * (1 / ‖z‖) := by
                rw [mul_one_div]; exact hU_sup
            _ ≤ C_loc * a ^ D_Q * (2 / P) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow_loc hCloc0.le) hinvR (by positivity) (by positivity)
            _ = 2 * C_loc * a ^ D_Q / P := by ring
        have ht2 : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ * R10.stripSup ha P M Fa ≤
            2 * C_pin * C_Fa * a ^ D_Q / P :=
          (mul_le_mul_of_nonneg_left hFa_sup (norm_nonneg _)).trans hpin_Fa_bound
        refine htri.trans ((add_le_add ht1 ht2).trans ?_)
        rw [← add_div]; apply div_le_div_of_nonneg_right _ hP0.le
        have hc : 2 * C_loc + 2 * C_pin * C_Fa ≤ C_Qsup := by
          rw [hCQsup_def]; linarith only [le_max_right (2 * pp.Bst) (2 * C_loc + 2 * C_pin * C_Fa)]
        have := mul_le_mul_of_nonneg_right hc (show 0 ≤ a ^ D_Q by positivity)
        linarith only [this,
          show (2 * C_loc + 2 * C_pin * C_Fa) * a ^ D_Q =
            2 * C_loc * a ^ D_Q + 2 * C_pin * C_Fa * a ^ D_Q by ring]
      · have htri : a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖ ≤
            a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R z g).1‖ +
            ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ *
              (a ^ (-(1 / 4 : ℝ)) *
                ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) := by
          show a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              ((R z g).1 - R10.pinX ha ω P (asmW' K K' β ν y) (R z g) • Fa.1)‖ ≤ _
          rw [map_sub, map_smul]
          have h1 := norm_sub_le
            ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R z g).1)
            (R10.pinX ha ω P (asmW' K K' β ν y) (R z g) •
              (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1)
          rw [norm_smul] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))
          linarith only [h2,
            show a ^ (-(1 / 4 : ℝ)) * (‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R z g).1‖ +
              ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ *
                ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) =
              a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R z g).1‖ +
              ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ *
                (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) by ring]
        have ht1 : a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R z g).1‖ ≤
            4 * C_SE * a ^ D_Q / P := by
          have ha1' : C_SE * a ^ D_SE / √(‖z‖ * P) ≤ 2 * C_SE * a ^ D_Q / P := by
            calc C_SE * a ^ D_SE / √(‖z‖ * P) = C_SE * a ^ D_SE * (1 / √(‖z‖ * P)) := by ring
              _ ≤ C_SE * a ^ D_Q * (2 / P) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_SE hCSE0.le) hinvRP (by positivity) (by positivity)
              _ = 2 * C_SE * a ^ D_Q / P := by ring
          have ha2' : C_SE * a ^ D_SE / ‖z‖ ≤ 2 * C_SE * a ^ D_Q / P := by
            calc C_SE * a ^ D_SE / ‖z‖ = C_SE * a ^ D_SE * (1 / ‖z‖) := by ring
              _ ≤ C_SE * a ^ D_Q * (2 / P) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_SE hCSE0.le) hinvR (by positivity) (by positivity)
              _ = 2 * C_SE * a ^ D_Q / P := by ring
          linarith only [hU_SE, ha1', ha2',
            show 4 * C_SE * a ^ D_Q / P = 2 * C_SE * a ^ D_Q / P + 2 * C_SE * a ^ D_Q / P by ring]
        have ht2 : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ *
            (a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) ≤
            2 * C_pin * C_Fa * a ^ D_Q / P :=
          (mul_le_mul_of_nonneg_left hFa_SE (norm_nonneg _)).trans hpin_Fa_bound
        refine htri.trans ((add_le_add ht1 ht2).trans ?_)
        rw [← add_div]; apply div_le_div_of_nonneg_right _ hP0.le
        have hc : 4 * C_SE + 2 * C_pin * C_Fa ≤ C_QE := by
          rw [hCQE_def]; linarith only [le_max_right pp.BE (4 * C_SE + 2 * C_pin * C_Fa)]
        have := mul_le_mul_of_nonneg_right hc (show 0 ≤ a ^ D_Q by positivity)
        linarith only [this,
          show (4 * C_SE + 2 * C_pin * C_Fa) * a ^ D_Q =
            4 * C_SE * a ^ D_Q + 2 * C_pin * C_Fa * a ^ D_Q by ring]
  have hQy0 : R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
      (C_Qsup + C_QE) * a ^ D_Q / P := by
    unfold R10.y0Norm
    linarith only [hQp_bounds.1, hQp_bounds.2,
      show (C_Qsup + C_QE) * a ^ D_Q / P = C_Qsup * a ^ D_Q / P + C_QE * a ^ D_Q / P by ring]
  exact ⟨hU_dom, hQp_bounds.1, hQp_bounds.2, hQy0, hU_pin⟩

/-- **Lemma `preinterv4:pin` (The pinned gain below the preparation scale)** for the constructed
family (paper lines 13674–13681): in the sector region `Re z ≥ -σ |z|` (`σ ∈ [0, 1/192]`),
`A₀ a² ≤ |z| ≤ P_s² / a¹²`, if additionally `|z| ≤ P`, then `‖Q_p (R z g)‖_{Y₀} ≤ C_Q a^{D_Q} / P`. -/
theorem preinterv4_pin_family (hF : ColdFamily K K') {ν M H J Kg C_N D_N : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ A₀ C_Q D_Q β₀ : ℝ,
      2 ≤ A₀ ∧ 0 < C_Q ∧ 0 ≤ D_Q ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (Ps : ℝ) (_ : 0 < Ps),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
            ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
              ‖z‖ ≤ P → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
              z ∈ nonEig 𝓛 ∧
              ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
                R10.pairFormDomain ha (R z g) ∧
                R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
                  C_Q * a ^ D_Q / P := by
  obtain ⟨A₀, C_Qsup, C_QE, D_Q, _, _, β₀, hA₀2, hCQsup0, hCQE0, hDQ0, _, _, hunproj⟩ :=
    preinterv4_unproj_family hF hν1 hν2 hM0 hH6 hJ0 hKg0 hCN0 hDN0 hω hωs hd₀
  refine ⟨A₀, C_Qsup + C_QE, D_Q, β₀, hA₀2, by positivity, hDQ0, fun β hβ => ?_⟩
  obtain ⟨ha, Pr, R, Ps, hPs0, hPE, hPμ, hPF, HR, hPs_spec, _, hpts⟩ := hunproj β hβ
  refine ⟨ha, Pr, R, Ps, hPs0, hPE, hPμ, hPF, HR, hPs_spec,
    fun σ hσ0 hσ z hre hzlo _ hzhi => ?_⟩
  obtain ⟨hzR, hg_all⟩ := hpts σ hσ0 hσ z hre hzlo hzhi
  exact ⟨hzR, fun g hg => let h := hg_all g hg; ⟨h.1, h.2.2.2.1⟩⟩

end PreInterPinFamily

/-! ### Section 3: Theorem `preinterv4:sector` for the constructed family -/

section PreInterSectorFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Theorem `preinterv4:sector` (Prepared sector rows, filters, and derivatives)** for the
constructed family (paper lines 13862–13883):
for every fixed `ν ∈ [1/2, 1)`, central contour radius `ρ ∈ (0, 1/32)`, observation width `M ≥ 0`,
prepared parameters `H ≥ 6, J ≥ 0, Kg ≥ 0, C_N ≥ 0, D_N ≥ 0`, and pin weight `ω`:
there exist `A₀ ≥ 2`, `C_Q, D_Q, C_pin, D_pin, C_filt, D_filt, C_d > 0` (`D_* ≥ 0`), and `β₀`
such that for all `β ≥ β₀`:
1. On the wider sector `Re z ≥ -σ |z|` (`0 ≤ σ ≤ 1/192`), `A₀ a² ≤ |z| ≤ P_s² / a¹²`:
   * `z ∈ nonEig 𝓛` and `R z * Q_c = R z + cauchyRes R 0 (ρ a) z` (with `Π_c = Π_s + Π_amp`);
   * for BOTH `U = R z g` and `U = R z (Q_c g)`:
     `U ∈ pairFormDomain`, `‖Q_p U‖_{Y₀} ≤ C_Q a^{D_Q} / P`, and
     `|ℓ U| ≤ C_pin a^{D_pin} / (P |z|)` (`preinterv4:unpinned`);
   * for the filtered outputs `(W_z, k_z, v_z)` of `R z (Q_c g)`:
     `‖(W_z, k_z, v_z)‖_{Y₀ × ℂ²} ≤ C_filt a^{D_filt} / P` (`preinterv4:filtered`).
2. On the smaller sector `Re z ≥ -(1/384) |z|`, `2 A₀ a² ≤ |z| ≤ P_s² / (2 a¹²)`, for EVERY
   `j : ℕ` (in particular `j = 0, 1, 2`) and every prepared `g`:
   * `∂_z^j W_z ∈ pairFormDomain`, and
     `‖∂_z^j W_z‖_{Y₀} + |∂_z^j k_z| + |∂_z^j v_z| ≤ j! C_d^j C_filt a^{D_filt} / (P |z|^j)`. -/
theorem preinterv4_sector_family (hF : ColdFamily K K') {ν ρ M H J Kg C_N D_N : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ A₀ C_Q D_Q C_pin D_pin C_filt D_filt C_d β₀ : ℝ,
      2 ≤ A₀ ∧ 0 < C_Q ∧ 0 ≤ D_Q ∧ 0 < C_pin ∧ 0 ≤ D_pin ∧
      0 < C_filt ∧ 0 ≤ D_filt ∧ 0 < C_d ∧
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
          let Qc : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := 1 - rieszP R 0 (ρ * a)
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
          rieszP R 0 (ρ * a) = projS + projA ∧
          Module.finrank ℂ (LinearMap.range (projS :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          Module.finrank ℂ (LinearMap.range (projA :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          -- 1. Wider sector region: unprojected, centrally reduced, and filtered bounds
          (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
            ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
              z ∈ nonEig 𝓛 ∧
              R z * Qc = R z + cauchyRes R 0 (ρ * a) z ∧
              ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
                let U := R z g
                let UQ := R z (Qc g)
                R10.pairFormDomain ha U ∧
                R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa U) ≤ C_Q * a ^ D_Q / P ∧
                ‖R10.pinX ha ω P (asmW' K K' β ν y) U‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖) ∧
                R10.pairFormDomain ha UQ ∧
                R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa UQ) ≤ C_Q * a ^ D_Q / P ∧
                ‖R10.pinX ha ω P (asmW' K K' β ν y) UQ‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖) ∧
                R10.y0C2Norm ha Pr P M (R10.filterTriple ha ω P (asmW' K K' β ν y) Fa z UQ) ≤
                  C_filt * a ^ D_filt / P) ∧
          -- 2. Smaller sector and radius range: all `j : ℕ` spectral derivatives of filtered outputs
          (∀ z : ℂ, -(1 / 384 * ‖z‖) ≤ z.re →
            2 * A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12) →
              ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
                let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (R w (Qc g))
                let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                  fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (R w (Qc g))
                let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (R w (Qc g))
                ∀ j : ℕ,
                  R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
                  R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) +
                    ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                    (j.factorial : ℝ) * C_d ^ j * (C_filt * a ^ D_filt / P) / ‖z‖ ^ j) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  -- Upstream family calls: unprojected sector + fixed-low prepared on `sphere 0 ρ` + `F_a`
  obtain ⟨A₀, C_Qsup0, C_QE0, D_Q0, C_pin0, D_pin0, β_unp,
    hA₀2, hCQsup0, hCQE0, hDQ0, hCpin0, hDpin0, hunp⟩ :=
    preinterv4_unproj_family hF hν1 hν2 hM0 hH6 hJ0 hKg0 hCN0 hDN0 hω hωs hd₀
  have hSρ_c : IsCompact (sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
  have hSρ_sub : ∀ ζ ∈ sphere (0 : ℂ) ρ, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    intro ζ hζ
    have hn : ‖ζ‖ = ρ := mem_sphere_zero_iff_norm.mp hζ
    have hre : -(1 / 32 : ℝ) < ζ.re := by
      have h1 := neg_abs_le ζ.re
      have h2 := Complex.abs_re_le_norm ζ
      linarith only [h1, h2, hn, hρ32]
    refine ⟨hre, ?_, ?_, ?_⟩
    · intro h; rw [h, norm_zero] at hn; linarith only [hn, hρ0]
    · intro h; rw [h, norm_one] at hn; linarith only [hn, hρ32]
    · intro h; rw [h, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn; linarith only [hn, hρ32]
  obtain ⟨δ_low, C_Q_low, C_pin_low, D_pin_low, _, _, hδ_low, hCQ_low, hCpin_low, hDpin_low, _, _,
    β_low, hlow⟩ :=
    prelowv4_theorem_family hF hν1 hν2 hSρ_c hSρ_sub hρ0 hρ32 hM0 hH6 hJ0 hKg0 hCN0 hDN0 hω hωs hd₀
  obtain ⟨C_Fa, _, β_rc, hCFa0, _, hrc⟩ :=
    refCol_y0_pin_family hF (M₁ := max M 1) hν1 hν2.le (le_max_right M 1) hω hωs hd₀
  -- Combined constants
  let C_low : ℝ := C_Q_low + C_pin_low
  have hClow0 : 0 ≤ C_low := add_nonneg hCQ_low hCpin_low
  let D_Q : ℝ := max D_Q0 (D_pin_low + 1)
  let D_pin : ℝ := max D_pin0 (D_pin_low + 1)
  let D_filt : ℝ := max D_Q D_pin
  let C_Qsup : ℝ := C_Qsup0 + 2 * ρ * C_low
  let C_QE : ℝ := C_QE0 + 2 * ρ * C_low
  let C_Q : ℝ := C_Qsup + C_QE
  let C_pin : ℝ := C_pin0 + 2 * ρ * C_low
  let C_filt : ℝ := C_Q + (4 * C_Fa + 4) * C_pin
  let C_d : ℝ := 1000
  have hDQ_nn : 0 ≤ D_Q := le_trans hDQ0 (le_max_left _ _)
  have hDpin_nn : 0 ≤ D_pin := le_trans hDpin0 (le_max_left _ _)
  have hDfilt_nn : 0 ≤ D_filt := le_trans hDQ_nn (le_max_left _ _)
  have hCQsup_pos : 0 < C_Qsup := by dsimp only [C_Qsup]; positivity
  have hCQE_pos : 0 < C_QE := by dsimp only [C_QE]; positivity
  have hCQ_pos : 0 < C_Q := by dsimp only [C_Q]; positivity
  have hCpin_pos : 0 < C_pin := by dsimp only [C_pin]; positivity
  have hCfilt_pos : 0 < C_filt := by dsimp only [C_filt]; positivity
  let β₀ : ℝ := max (max β_unp β_low) β_rc
  refine ⟨A₀, C_Q, D_Q, C_pin, D_pin, C_filt, D_filt, C_d, β₀,
    hA₀2, hCQ_pos, hDQ_nn, hCpin_pos, hDpin_nn, hCfilt_pos, hDfilt_nn, by positivity, fun β hβ => ?_⟩
  have hβ_unp : β_unp ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_low : β_low ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_rc : β_rc ≤ β := (le_max_right _ _).trans hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  obtain ⟨ha, Pr, R_unp, Ps, hPs0, hPE, hPμ, hPF, HR_unp, ⟨ξm, hξm, hmax, hPsdef⟩, hFa_dom, hunp_pts⟩ :=
    hunp β hβ_unp
  obtain ⟨_, Pr_low, R_low, _, _, projS_low, projA_low, hPE_low, hPμ_low, hPF_low, HR_low,
    hS_low, _, _, _, hP_split_low, hrankS_low, hrankA_low, _, _, hpin_nz, _, hlow_pts⟩ :=
    hlow β hβ_low
  obtain ⟨_, _, _, _, ha5e4, hP16, _, _, _, _, _, _, _, _, _, _, _, hFa_y0_all⟩ := hrc β hβ_rc
  have ha1 : 1 ≤ a := by linarith only [ha5e4]
  have hP0 : 0 < P := by linarith only [hP16]
  have hP1 : 1 ≤ P := by linarith only [hP16]
  -- Canonical holomorphic coupled resolvent `R` for `Pr`
  obtain ⟨R, HR, hRd, _, _⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hR_unp_eq : ∀ w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)),
      R_unp w = R w := fun w hw => HR_unp.eq_of_isResolventOn HR hw
  have hE_low_eq : Pr_low.E = Pr.E := hPE_low.trans hPE.symm
  have hμ_low_eq : Pr_low.μ = Pr.μ := hPμ_low.trans hPμ.symm
  have hF_low_eq : Pr_low.F = Pr.F := funext fun x => (hPF_low x).trans (hPF x).symm
  obtain ⟨h𝓛_low, hR_low_eq⟩ :=
    coupled_resolvent_eq ha hν1 hν2.le hν0 hE_low_eq hμ_low_eq hF_low_eq HR_low HR
  let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  let Qc : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := 1 - rieszP R 0 (ρ * a)
  have hS_sub : sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 := fun w hw => by
    have := hS_low hw; rwa [h𝓛_low] at this
  have hρa_pos : 0 < ρ * a := by positivity
  have hriesz_eq : rieszP R 0 (ρ * a) = rieszP R_low 0 (ρ * a) := by
    unfold rieszP cInt; congr 1
    refine circleIntegral.integral_congr hρa_pos.le fun w hw => ?_
    rw [hR_low_eq w (hS_sub hw)]
  have hP_split : rieszP R 0 (ρ * a) = projS_low + projA_low := hriesz_eq.trans hP_split_low
  -- `F_a` Y₀ component bounds at width `M`
  have hFa_y0 : R10.y0Norm ha Pr P M Fa ≤ C_Fa * P := by
    refine le_trans ?_ (hFa_y0_all Pr hPE)
    unfold R10.y0Norm
    have hs : R10.stripSup ha P M Fa ≤ R10.stripSup ha P (max M 1) Fa :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 (le_max_left M 1) hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 (le_max_left M 1) hx)⟩
    linarith only [hs]
  have hFa_sup : R10.stripSup ha P M Fa ≤ C_Fa * P := by
    have hE0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ := by positivity
    unfold R10.y0Norm at hFa_y0; linarith only [hFa_y0, hE0]
  have hFa_SE : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_Fa * P := by
    have hs0 := R10.stripSup_nonneg ha P M Fa
    unfold R10.y0Norm at hFa_y0; linarith only [hFa_y0, hs0]
  -- Power comparisons
  have hpow_DQ0 : a ^ D_Q0 ≤ a ^ D_Q := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _)
  have hpow_Dpin0 : a ^ D_pin0 ≤ a ^ D_pin := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _)
  have hpow_low_Q : a * a ^ D_pin_low ≤ a ^ D_Q := by
    rw [mul_comm, ← Real.rpow_add_one ha.ne']
    exact Real.rpow_le_rpow_of_exponent_le ha1 (le_max_right _ _)
  have hpow_low_pin : a * a ^ D_pin_low ≤ a ^ D_pin := by
    rw [mul_comm, ← Real.rpow_add_one ha.ne']
    exact Real.rpow_le_rpow_of_exponent_le ha1 (le_max_right _ _)
  have hpow_Q_f : a ^ D_Q ≤ a ^ D_filt := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _)
  have hpow_pin_f : a ^ D_pin ≤ a ^ D_filt := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_right _ _)
  -- Contour bounds on `sphere 0 (ρ * a)` transferred from `prelowv4_theorem_family`
  have hcontour : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
      ∀ w ∈ sphere (0 : ℂ) (ρ * a),
        R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) ≤
          C_low * a ^ D_pin_low / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ ≤
          C_low * a ^ D_pin_low / P ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w g)‖ ≤ C_low * a ^ D_pin_low / P := by
    intro g hg w hw
    let ζ : ℂ := w / (a : ℂ)
    have hζ_mem : ζ ∈ sphere (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [ζ]
      rw [norm_div, mem_sphere_zero_iff_norm.mp hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_div_cancel_right₀ ρ ha.ne'
    have hζ_th : ζ ∈ Metric.thickening δ_low (sphere (0 : ℂ) ρ) :=
      Metric.self_subset_thickening hδ_low _ hζ_mem
    have haζ : (a : ℂ) * ζ = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')
    obtain ⟨_, _, hsum⟩ := (hlow_pts g hg).1 ζ hζ_th
    rw [haζ, hR_low_eq w (hS_sub hw)] at hsum
    have hSE_eq : (Pr_low.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op :=
      profile_SE_eq hE_low_eq
    have hy0_eq : R10.y0Norm ha Pr_low P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) =
        R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)) := by
      unfold R10.y0Norm; rw [hSE_eq]
    rw [hy0_eq] at hsum; unfold R10.y0Norm at hsum
    have hs0 := R10.stripSup_nonneg ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g))
    have hE0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R w g)).1‖ := by positivity
    have hp0 := norm_nonneg (R10.pinX ha ω P (asmW' K K' β ν y) (R w g))
    exact ⟨by linarith only [hsum, hE0, hp0], by linarith only [hsum, hs0, hp0],
      by linarith only [hsum, hs0, hE0]⟩
  -- Core wider-sector estimates (including separate `stripSup` and `√E` bounds for `filterW`)
  have hwider_core : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
      ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
        z ∈ nonEig 𝓛 ∧
        R z * Qc = R z + cauchyRes R 0 (ρ * a) z ∧
        ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
          R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
          let U := R z g
          let UQ := R z (Qc g)
          let kf := R10.filterK ha ω P (asmW' K K' β ν y) z UQ
          let Wf := R10.filterW ha ω P (asmW' K K' β ν y) Fa z UQ
          let vf := R10.filterV ha ω P (asmW' K K' β ν y) z UQ
          (R10.pairFormDomain ha U ∧
           R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa U) ≤ C_Q * a ^ D_Q / P ∧
           ‖R10.pinX ha ω P (asmW' K K' β ν y) U‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖)) ∧
          (R10.pairFormDomain ha UQ ∧
           R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa UQ) ≤ C_Q * a ^ D_Q / P ∧
           ‖R10.pinX ha ω P (asmW' K K' β ν y) UQ‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖)) ∧
          (R10.stripSup ha P M Wf ≤ (C_Qsup + 2 * C_Fa * C_pin) * a ^ D_filt / P ∧
           a ^ (-(1 / 4 : ℝ)) *
             ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Wf.1‖ ≤
             (C_QE + 2 * C_Fa * C_pin) * a ^ D_filt / P ∧
           ‖kf‖ ≤ 2 * C_pin * a ^ D_filt / P ∧
           ‖vf‖ ≤ 2 * C_pin * a ^ D_filt / P ∧
           R10.y0C2Norm ha Pr P M (Wf, kf, vf) ≤ C_filt * a ^ D_filt / P) := by
    intro σ hσ0 hσ z hre hzlo hzhi
    obtain ⟨hzR, hunp_g⟩ := hunp_pts σ hσ0 hσ z hre hzlo hzhi
    have hR_ge2 : 2 ≤ ‖z‖ := by nlinarith only [hA₀2, hzlo, ha1]
    have hR0 : 0 < ‖z‖ := by linarith only [hR_ge2]
    have h2ρa : 2 * (ρ * a) ≤ ‖z‖ := by
      have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      nlinarith only [hA₀2, hzlo, ha2, hρ32, ha]
    have hz_out : ρ * a < dist z 0 := by rw [dist_zero_right]; linarith only [h2ρa, hρa_pos]
    have hQc_eq : R z * Qc = R z + cauchyRes R 0 (ρ * a) z :=
      resolvent_mul_one_sub_rieszP_out HR hρa_pos hS_sub (hRd.continuousOn.mono hS_sub) hz_out hzR
    refine ⟨hzR, hQc_eq, fun g hg => ?_⟩
    obtain ⟨hU_dom, hU_Qsup, hU_QE, hU_Qy0, hU_pin⟩ := hunp_g g hg
    rw [hR_unp_eq z hzR] at hU_dom hU_Qsup hU_QE hU_Qy0 hU_pin
    -- Exterior contour transfer for `cauchyRes R 0 (ρ * a) z g`
    obtain ⟨hC_dom, hC_Qsup, hC_QE, _, hC_pin⟩ :=
      cauchyRes_pinProj_out_bounds Pr ha hν1 hν2.le hν0 hP0 hω hωs hρa_pos HR hS_sub
        (hRd.continuousOn.mono hS_sub) hFa_dom
        (by positivity) (by positivity) (by positivity)
        (fun w hw => (hcontour g hg w hw).1)
        (fun w hw => (hcontour g hg w hw).2.1)
        (fun w hw => (hcontour g hg w hw).2.2) h2ρa
    have hC_Qsup_bd : R10.stripSup ha P M
        (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)) ≤
        (2 * ρ * C_low) * a ^ D_Q / P := by
      refine hC_Qsup.trans ?_
      calc 2 * (ρ * a) / ‖z‖ * (C_low * a ^ D_pin_low / P)
          = (2 * ρ * C_low) * (a * a ^ D_pin_low) / (P * ‖z‖) := by ring
        _ ≤ (2 * ρ * C_low) * a ^ D_Q / P := by
            have h1 : (2 * ρ * C_low) * (a * a ^ D_pin_low) / (P * ‖z‖) =
                ((2 * ρ * C_low) * (a * a ^ D_pin_low) / P) / ‖z‖ := by rw [div_div]
            rw [h1]
            exact (div_le_self (by positivity) (by linarith only [hR_ge2])).trans
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_low_Q (by positivity)) hP0.le)
    have hC_QE_bd : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)).1‖ ≤
        (2 * ρ * C_low) * a ^ D_Q / P := by
      refine hC_QE.trans ?_
      calc 2 * (ρ * a) / ‖z‖ * (C_low * a ^ D_pin_low / P)
          = ((2 * ρ * C_low) * (a * a ^ D_pin_low) / P) / ‖z‖ := by rw [div_div]; ring
        _ ≤ (2 * ρ * C_low) * a ^ D_Q / P :=
            (div_le_self (by positivity) (by linarith only [hR_ge2])).trans
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_low_Q (by positivity)) hP0.le)
    have hC_pin_bd : ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)‖ ≤
        (2 * ρ * C_low) * a ^ D_pin / (P * ‖z‖) := by
      refine hC_pin.trans ?_
      calc 2 * (ρ * a) / ‖z‖ * (C_low * a ^ D_pin_low / P)
          = (2 * ρ * C_low) * (a * a ^ D_pin_low) / (P * ‖z‖) := by ring
        _ ≤ (2 * ρ * C_low) * a ^ D_pin / (P * ‖z‖) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_low_pin (by positivity)) (by positivity)
    -- Unprojected bounds upgraded to `(C_Q, D_Q)` and `(C_pin, D_pin)`
    have hU_Qsup' : R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
        C_Qsup0 * a ^ D_Q / P :=
      hU_Qsup.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_DQ0 hCQsup0.le) hP0.le)
    have hU_QE' : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖ ≤ C_QE0 * a ^ D_Q / P :=
      hU_QE.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_DQ0 hCQE0.le) hP0.le)
    have hU_Qy0' : R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
        C_Q * a ^ D_Q / P := by
      unfold R10.y0Norm
      have h1 : C_Qsup0 + C_QE0 ≤ C_Q := by
        dsimp only [C_Q, C_Qsup, C_QE]; linarith only [show 0 ≤ 2 * ρ * C_low by positivity]
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a ^ D_Q / P by positivity)
      linarith only [hU_Qsup', hU_QE', h2,
        show (C_Qsup0 + C_QE0) * (a ^ D_Q / P) = C_Qsup0 * a ^ D_Q / P + C_QE0 * a ^ D_Q / P by ring,
        show C_Q * (a ^ D_Q / P) = C_Q * a ^ D_Q / P by ring]
    have hU_pin' : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤ C_pin * a ^ D_pin / (P * ‖z‖) := by
      refine hU_pin.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have hc : C_pin0 ≤ C_pin := by dsimp only [C_pin]; linarith only [show 0 ≤ 2 * ρ * C_low by positivity]
      exact mul_le_mul hc hpow_Dpin0 (by positivity) hCpin_pos.le
    -- Centrally reduced `UQ = R z (Qc g) = R z g + cauchyRes R 0 (ρ * a) z g`
    have hUQ_eq : R z (Qc g) = R z g + cauchyRes R 0 (ρ * a) z g := by
      have h1 := congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T g) hQc_eq
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply] using h1
    have hUQ_dom : R10.pairFormDomain ha (R z (Qc g)) := by
      rw [hUQ_eq]; exact hU_dom.add hC_dom
    have hQp_add : R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g)) =
        R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g) +
        R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g) := by
      unfold R10.pinProj
      rw [hUQ_eq, R10.pinX_add hP0 hω hωs hU_dom.2 hC_dom.2, add_smul]
      abel
    have hUQ_Qsup : R10.stripSup ha P M
        (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) ≤ C_Qsup * a ^ D_Q / P := by
      rw [hQp_add]
      have htri : R10.stripSup ha P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g) +
              R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)) ≤
          R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) +
            R10.stripSup ha P M
              (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (cauchyRes R 0 (ρ * a) z g)) :=
        R10.stripSup_add_le (M := M) hP0
          (hU_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (R z g))))
          (hC_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g))))
      dsimp only [C_Qsup]
      linarith only [htri, hU_Qsup', hC_Qsup_bd,
        show (C_Qsup0 + 2 * ρ * C_low) * a ^ D_Q / P =
          C_Qsup0 * a ^ D_Q / P + (2 * ρ * C_low) * a ^ D_Q / P by ring]
    have hUQ_QE : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1‖ ≤ C_QE * a ^ D_Q / P := by
      rw [hQp_add, Prod.fst_add, map_add]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))).trans ?_
      rw [mul_add]
      dsimp only [C_QE]
      linarith only [hU_QE', hC_QE_bd,
        show (C_QE0 + 2 * ρ * C_low) * a ^ D_Q / P =
          C_QE0 * a ^ D_Q / P + (2 * ρ * C_low) * a ^ D_Q / P by ring]
    have hUQ_Qy0 : R10.y0Norm ha Pr P M
        (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) ≤ C_Q * a ^ D_Q / P := by
      unfold R10.y0Norm; dsimp only [C_Q]
      linarith only [hUQ_Qsup, hUQ_QE,
        show (C_Qsup + C_QE) * a ^ D_Q / P = C_Qsup * a ^ D_Q / P + C_QE * a ^ D_Q / P by ring]
    have hUQ_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ ≤
        C_pin * a ^ D_pin / (P * ‖z‖) := by
      rw [hUQ_eq, R10.pinX_add hP0 hω hωs hU_dom.2 hC_dom.2]
      refine (norm_add_le _ _).trans ?_
      have ht1 : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤ C_pin0 * a ^ D_pin / (P * ‖z‖) :=
        hU_pin.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_Dpin0 hCpin0.le) (by positivity))
      dsimp only [C_pin]
      linarith only [ht1, hC_pin_bd,
        show (C_pin0 + 2 * ρ * C_low) * a ^ D_pin / (P * ‖z‖) =
          C_pin0 * a ^ D_pin / (P * ‖z‖) + (2 * ρ * C_low) * a ^ D_pin / (P * ‖z‖) by ring]
    -- Filtered outputs `(Wf, kf, vf)` of `UQ = R z (Qc g)`
    have hre4 : -(1 / 4 * ‖z‖) ≤ z.re := by nlinarith only [hre, hσ, hR0]
    have hzP_lo : (P + ‖z‖) / 2 ≤ ‖z + (P : ℂ)‖ := sector_shifted_norm_lower hP0 hre4
    have hzP_ne : z + (P : ℂ) ≠ 0 := by
      intro h; rw [h, norm_zero] at hzP_lo; linarith only [hzP_lo, hP0, hR0]
    have hinv_zP : ‖z + (P : ℂ)‖⁻¹ ≤ 2 / (P + ‖z‖) := by
      calc ‖z + (P : ℂ)‖⁻¹ ≤ ((P + ‖z‖) / 2)⁻¹ := inv_anti₀ (by positivity) hzP_lo
        _ = 2 / (P + ‖z‖) := by field_simp
    have hPin_P : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ ≤ C_pin * a ^ D_filt / (P * ‖z‖) :=
      hUQ_pin.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_pin_f hCpin_pos.le) (by positivity))
    have hk_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc g))‖ ≤
        2 * C_pin * a ^ D_filt / P := by
      unfold R10.filterK
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, div_eq_mul_inv]
      calc P * ‖z + (P : ℂ)‖⁻¹ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖
          ≤ P * (2 / (P + ‖z‖)) * (C_pin * a ^ D_filt / (P * ‖z‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_zP hP0.le) hPin_P (norm_nonneg _) (by positivity)
        _ = (2 * C_pin * a ^ D_filt / P) * (P / ((P + ‖z‖) * ‖z‖)) := by field_simp [hP0.ne', hR0.ne']
        _ ≤ (2 * C_pin * a ^ D_filt / P) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]; nlinarith only [hP0, hR_ge2]
        _ = 2 * C_pin * a ^ D_filt / P := mul_one _
    have hv_bd : ‖R10.filterV ha ω P (asmW' K K' β ν y) z (R z (Qc g))‖ ≤
        2 * C_pin * a ^ D_filt / P := by
      unfold R10.filterV R10.filterK
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, div_eq_mul_inv]
      calc ‖z‖ * (P * ‖z + (P : ℂ)‖⁻¹ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖)
          ≤ ‖z‖ * (P * (2 / (P + ‖z‖)) * (C_pin * a ^ D_filt / (P * ‖z‖))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hinv_zP hP0.le) hPin_P (norm_nonneg _) (by positivity))
              (norm_nonneg z)
        _ = (2 * C_pin * a ^ D_filt / P) * (P / (P + ‖z‖)) := by field_simp [hP0.ne', hR0.ne']
        _ ≤ (2 * C_pin * a ^ D_filt / P) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]; linarith only [hR0]
        _ = 2 * C_pin * a ^ D_filt / P := mul_one _
    have hcoeff_bd : ‖(z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ * (C_Fa * P) ≤
        2 * C_Fa * C_pin * a ^ D_filt / P := by
      rw [norm_mul, norm_div, div_eq_mul_inv]
      calc ‖z‖ * ‖z + (P : ℂ)‖⁻¹ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ * (C_Fa * P)
          ≤ ‖z‖ * (2 / (P + ‖z‖)) * (C_pin * a ^ D_filt / (P * ‖z‖)) * (C_Fa * P) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hinv_zP (norm_nonneg z)) hPin_P
                (norm_nonneg _) (by positivity)) (by positivity)
        _ = (2 * C_Fa * C_pin * a ^ D_filt / P) * (P / (P + ‖z‖)) := by field_simp [hP0.ne', hR0.ne']
        _ ≤ (2 * C_Fa * C_pin * a ^ D_filt / P) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]; linarith only [hR0]
        _ = 2 * C_Fa * C_pin * a ^ D_filt / P := mul_one _
    have hW_sup : R10.stripSup ha P M
        (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Qc g))) ≤
        (C_Qsup + 2 * C_Fa * C_pin) * a ^ D_filt / P := by
      rw [R10.filterW_eq_pinProj_add hzP_ne]
      have htri : R10.stripSup ha P M
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g)) +
              ((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) • Fa) ≤
          R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) +
            R10.stripSup ha P M
              (((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) • Fa) :=
        R10.stripSup_add_le (M := M) hP0
          (hUQ_dom.sub (hFa_dom.smul (R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g)))))
          (hFa_dom.smul ((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))))
      have hsm := R10.stripSup_smul_le (M := M) hP0
        ((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) hFa_dom
      have ht1 : R10.stripSup ha P M
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))) ≤ C_Qsup * a ^ D_filt / P :=
        hUQ_Qsup.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_Q_f hCQsup_pos.le) hP0.le)
      have ht2 := (mul_le_mul_of_nonneg_left hFa_sup (norm_nonneg _)).trans hcoeff_bd
      linarith only [htri, hsm, ht1, ht2,
        show (C_Qsup + 2 * C_Fa * C_pin) * a ^ D_filt / P =
          C_Qsup * a ^ D_filt / P + 2 * C_Fa * C_pin * a ^ D_filt / P by ring]
    have hW_SE : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Qc g))).1‖ ≤
        (C_QE + 2 * C_Fa * C_pin) * a ^ D_filt / P := by
      rw [R10.filterW_eq_pinProj_add hzP_ne, Prod.fst_add, Prod.smul_fst, map_add, map_smul]
      have h1 := norm_add_le
        ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1)
        (((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))) •
          (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1)
      rw [norm_smul] at h1
      have htri := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha.le (-(1 / 4 : ℝ)))
      have ht1 : a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1‖ ≤ C_QE * a ^ D_filt / P :=
        hUQ_QE.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_Q_f hCQE_pos.le) hP0.le)
      have ht2 := (mul_le_mul_of_nonneg_left hFa_SE (norm_nonneg _)).trans hcoeff_bd
      linarith only [htri, ht1, ht2,
        show a ^ (-(1 / 4 : ℝ)) *
            (‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1‖ +
            ‖(z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) =
          a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z (Qc g))).1‖ +
          ‖(z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc g))‖ *
            (a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) by ring,
        show (C_QE + 2 * C_Fa * C_pin) * a ^ D_filt / P =
          C_QE * a ^ D_filt / P + 2 * C_Fa * C_pin * a ^ D_filt / P by ring]
    have hfilt_sum : R10.y0C2Norm ha Pr P M
        (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Qc g)),
         R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc g)),
         R10.filterV ha ω P (asmW' K K' β ν y) z (R z (Qc g))) ≤
        C_filt * a ^ D_filt / P := by
      unfold R10.y0C2Norm R10.y0Norm; dsimp only [C_filt, C_Q]
      linarith only [hW_sup, hW_SE, hk_bd, hv_bd,
        show ((C_Qsup + C_QE) + (4 * C_Fa + 4) * C_pin) * a ^ D_filt / P =
          (C_Qsup + 2 * C_Fa * C_pin) * a ^ D_filt / P +
          (C_QE + 2 * C_Fa * C_pin) * a ^ D_filt / P +
          2 * C_pin * a ^ D_filt / P + 2 * C_pin * a ^ D_filt / P by ring]
    exact ⟨⟨hU_dom, hU_Qy0', hU_pin'⟩, ⟨hUQ_dom, hUQ_Qy0, hUQ_pin⟩,
      hW_sup, hW_SE, hk_bd, hv_bd, hfilt_sum⟩
  -- Assemble the full theorem (1. wider sector + 2. smaller sector `j`-th derivatives)
  refine ⟨ha, Pr, R, Ps, hPs0, projS_low, projA_low, hPE, hPμ, hPF, HR,
    ⟨ξm, hξm, hmax, hPsdef⟩, hS_sub, hP_split, hrankS_low, hrankA_low, hpin_nz, hFa_dom,
    fun σ hσ0 hσ z hre hzlo hzhi => ?_, fun z hre hzlo hzhi g hg j => ?_⟩
  · obtain ⟨hzR, hQc_eq, hpts⟩ := hwider_core σ hσ0 hσ z hre hzlo hzhi
    refine ⟨hzR, hQc_eq, fun g hg => ?_⟩
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, _, _, _, _, h7⟩ := hpts g hg
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · -- Part 2: spectral derivatives on `closedBall z (‖z‖ / 1000) ⊆ sectorOpen (A₀ a²) (Ps² / a¹²)`
    let U : Set ℂ := sectorOpen (A₀ * a ^ 2) (Ps ^ 2 / a ^ 12)
    have hUopen : IsOpen U := isOpen_sectorOpen _ _
    have hRlo_pos : 0 < A₀ * a ^ 2 := by positivity
    have hz_pos : 0 < ‖z‖ := by nlinarith only [hA₀2, hzlo, ha1]
    have hUn : U ⊆ nonEig 𝓛 := fun w hw =>
      (hwider_core (1 / 192) (by norm_num) le_rfl w hw.1.le hw.2.1.le hw.2.2.le).1
    have hRdU : DifferentiableOn ℂ R U := hRd.mono hUn
    have hPne : ∀ w ∈ U, w + (P : ℂ) ≠ 0 := fun w hw h => by
      have hw0 : 0 < ‖w‖ := hRlo_pos.trans hw.2.1
      have hre4 : -(1 / 4 * ‖w‖) ≤ w.re := by linarith only [hw.1, hw0]
      have hlo := sector_shifted_norm_lower hP0 hre4
      rw [h, norm_zero] at hlo; linarith only [hlo, hP0, hw0]
    have hzhi' : ‖z‖ ≤ (Ps ^ 2 / a ^ 12) / 2 := by
      have e : (Ps ^ 2 / a ^ 12) / 2 = Ps ^ 2 / (2 * a ^ 12) := by ring
      rwa [e]
    obtain ⟨hball, _⟩ := closedBall_subset_sectorOpen hRlo_pos hre (by linarith only [hzlo]) hzhi'
    have hrd : 0 < ‖z‖ / 1000 := by positivity
    obtain ⟨hWdom, _, _, _, _, _, hWsum⟩ :=
      filtered_cauchy_deriv_bounds Pr ha hν1 hν2.le hν0 hP0 hω hωs hrd HR hUopen hUn hRdU hPne
        hFa_dom hball
        (B_Wsup := (C_Qsup + 2 * C_Fa * C_pin) * a ^ D_filt / P)
        (B_WE := (C_QE + 2 * C_Fa * C_pin) * a ^ D_filt / P)
        (B_k := 2 * C_pin * a ^ D_filt / P)
        (B_v := 2 * C_pin * a ^ D_filt / P)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => by
          have hwU := hball (sphere_subset_closedBall hw)
          exact ((hwider_core (1 / 192) (by norm_num) le_rfl w hwU.1.le hwU.2.1.le hwU.2.2.le).2.2 g hg).2.2.1)
        (fun w hw => by
          have hwU := hball (sphere_subset_closedBall hw)
          exact ((hwider_core (1 / 192) (by norm_num) le_rfl w hwU.1.le hwU.2.1.le hwU.2.2.le).2.2 g hg).2.2.2.1)
        (fun w hw => by
          have hwU := hball (sphere_subset_closedBall hw)
          exact ((hwider_core (1 / 192) (by norm_num) le_rfl w hwU.1.le hwU.2.1.le hwU.2.2.le).2.2 g hg).2.2.2.2.1)
        (fun w hw => by
          have hwU := hball (sphere_subset_closedBall hw)
          exact ((hwider_core (1 / 192) (by norm_num) le_rfl w hwU.1.le hwU.2.1.le hwU.2.2.le).2.2 g hg).2.2.2.2.2.1)
        j
    refine ⟨hWdom, hWsum.trans_eq ?_⟩
    have hBsum : (C_Qsup + 2 * C_Fa * C_pin) * a ^ D_filt / P +
        (C_QE + 2 * C_Fa * C_pin) * a ^ D_filt / P +
        2 * C_pin * a ^ D_filt / P + 2 * C_pin * a ^ D_filt / P = C_filt * a ^ D_filt / P := by
      dsimp only [C_filt, C_Q]; ring
    rw [hBsum, div_pow, div_div_eq_mul_div]
    dsimp only [C_d]; ring

end PreInterSectorFamily

end ThermoBlowup.BurnRows
