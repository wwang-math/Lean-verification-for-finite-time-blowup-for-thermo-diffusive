import ThermoBlowup.ActualK8

/-!
# Corollary `mixedsourcev4:unnormalized`: the normalized sources with `P_b(s)`

"Replacing `P_b(t)` in any normalized source by `P_b(s)` leaves the bounds unchanged up to a fixed constant."

* `gPrep_norm_le`: `‖g‖_𝒢 ≤ N` for every pair of functions with the prepared bound `N`;
* `prep_scale`: the prepared, weighted and remote bounds of `c·(g_u, g_v)`, `0 ≤ c ≤ c_m`;
* **`mixedsourcev4_replaced_final`**: the bounds of `mixedsourcev4_theorem_actual` for all nine normalized sources, with
  the normalization by the power of `P_s` in place of the power of `P_t`.
-/

open Real Complex MeasureTheory Set Filter Topology Metric
open ThermoBlowup.CentralSp ThermoBlowup.Wave2 ThermoBlowup.BurnRows
open scoped ENNReal Classical

namespace ThermoBlowup.Actual

lemma gPrep_norm_le {a P H J Kg N : ℝ} {gu gv : ℝ → ℝ} (hN : 0 ≤ N)
    (hpb : PreparedBound a P innerC0 H J Kg N gu gv) : ‖gPrepOfReal a P H J Kg gu gv‖ ≤ N := by
  by_cases h : 0 < a ∧ 0 < P ∧ ContinuousOn gu (Ici 0) ∧ ContinuousOn gv (Ici 0) ∧
      ∃ N : ℝ, 0 ≤ N ∧ PreparedBound a P innerC0 H J Kg N gu gv
  · exact (gPrepOfReal_spec h.1 h.2.1 hN h.2.2.1 h.2.2.2.1 hpb).1
  · have h1 : gPrepOfReal a P H J Kg gu gv = 0 := by
      unfold gPrepOfReal
      exact dite_eq_right h
    rw [h1, norm_zero]; exact hN

lemma prep_scale {a P H J Kg N q r T Tr c cm : ℝ} {gu gv : ℝ → ℝ} (hc : 0 ≤ c) (hcm : c ≤ cm) (hN : 0 ≤ N)
    (hP : 0 ≤ P)
    (h : PreparedBound a P innerC0 H J Kg N gu gv ∧ ‖gPrepOfReal a P H J Kg gu gv‖ ≤ N ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ T ∧
      √(∫ x in Ioi r, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ Tr) :
    PreparedBound a P innerC0 H J Kg (cm * N) (fun x => c * gu x) (fun x => c * gv x) ∧
      ‖gPrepOfReal a P H J Kg (fun x => c * gu x) (fun x => c * gv x)‖ ≤ cm * N ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) ≤ cm * T ∧
      √(∫ x in Ioi r, (1 + x) ^ (2 * q) * ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) ≤ cm * Tr := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -, h5, h6, h7⟩ := h
  have hcm0 : 0 ≤ cm := hc.trans hcm
  have hi : ∀ S : Set ℝ, ∫ x in S, (1 + x) ^ (2 * q) * ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x =
      c ^ 2 * ∫ x in S, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x := fun S => by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); dsimp only; ring
  have hi0 : ∫ x in Ioi 0, ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x =
      c ^ 2 * ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); dsimp only; ring
  have hsq : ∀ t : ℝ, √(c ^ 2 * t) = c * √t := fun t => by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hmul : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → c * u ≤ cm * v := fun hu huv => mul_le_mul hcm huv hu hcm0
  have hpb : PreparedBound a P innerC0 H J Kg (cm * N) (fun x => c * gu x) (fun x => c * gv x) := by
    refine ⟨?_, ?_, fun x hx => ?_, fun x hx hxc => ?_⟩
    · exact IntegrableOn.congr_fun (h1.const_mul (c ^ 2)) (fun x _ => by dsimp only; ring) measurableSet_Ioi
    · rw [hi0, hsq]
      calc √P * (c * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x))
          = c * (√P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x)) := by ring
        _ ≤ cm * N := hmul (by positivity) h2
    · have h8 : (c * gu x) ^ 2 + (c * gv x) ^ 2 = c ^ 2 * (gu x ^ 2 + gv x ^ 2) := by ring
      dsimp only
      rw [h8, hsq]
      exact hmul (Real.sqrt_nonneg _) (h3 x hx)
    · dsimp only
      rw [abs_mul, abs_of_nonneg hc]
      calc P ^ H * ((1 + x) ^ (-J) * (c * |gu x|)) = c * (P ^ H * ((1 + x) ^ (-J) * |gu x|)) := by ring
        _ ≤ cm * N := hmul (by positivity) (h4 x hx hxc)
  refine ⟨hpb, gPrep_norm_le (mul_nonneg hcm0 hN) hpb, ?_, ?_, ?_⟩
  · exact IntegrableOn.congr_fun (h5.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi
  · rw [hi, hsq]; exact hmul (Real.sqrt_nonneg _) h6
  · rw [hi, hsq]; exact hmul (Real.sqrt_nonneg _) h7

lemma prep_scale' {a P H J Kg N q r T Tr c cm N' T' Tr' : ℝ} {gu gv f' g' : ℝ → ℝ} (hc : 0 ≤ c) (hcm : c ≤ cm)
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hf : ∀ x, f' x = c * gu x) (hg : ∀ x, g' x = c * gv x) (hN' : N' = cm * N)
    (hT' : T' = cm * T) (hTr' : Tr' = cm * Tr)
    (h : PreparedBound a P innerC0 H J Kg N gu gv ∧ ‖gPrepOfReal a P H J Kg gu gv‖ ≤ N ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ T ∧
      √(∫ x in Ioi r, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ Tr) :
    PreparedBound a P innerC0 H J Kg N' f' g' ∧ ‖gPrepOfReal a P H J Kg f' g'‖ ≤ N' ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * (f' x ^ 2 + g' x ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (f' x ^ 2 + g' x ^ 2) * gw a x) ≤ T' ∧
      √(∫ x in Ioi r, (1 + x) ^ (2 * q) * (f' x ^ 2 + g' x ^ 2) * gw a x) ≤ Tr' := by
  obtain rfl : f' = fun x => c * gu x := funext hf
  obtain rfl : g' = fun x => c * gv x := funext hg
  subst hN' hT' hTr'
  exact prep_scale hc hcm hN hP h

lemma rep1 {as Ps Pt H J Kg C m q A R : ℝ} {f g : ℝ → ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (has : 1 ≤ as) (hPs0 : 0 < Ps)
    (hPt0 : 0 < Pt) (hr2 : Pt / Ps ≤ R)
    (h : PreparedBound as Ps innerC0 H J Kg (C * (1 + as) ^ m) (fun x => f x / Pt) (fun x => g x / Pt) ∧
      ‖gPrepOfReal as Ps H J Kg (fun x => f x / Pt) (fun x => g x / Pt)‖ ≤ C * (1 + as) ^ m ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * ((f x / Pt) ^ 2 + (g x / Pt) ^ 2) * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((f x / Pt) ^ 2 + (g x / Pt) ^ 2) * gw as x) ≤
        C * (1 + as) ^ m / Ps ∧
      √(∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * ((f x / Pt) ^ 2 + (g x / Pt) ^ 2) * gw as x) ≤
        C * (1 + as) ^ m * Ps ^ (-A)) :
    PreparedBound as Ps innerC0 H J Kg (R ^ 2 * C * (1 + as) ^ m) (fun x => f x / Ps) (fun x => g x / Ps) ∧
      ‖gPrepOfReal as Ps H J Kg (fun x => f x / Ps) (fun x => g x / Ps)‖ ≤ R ^ 2 * C * (1 + as) ^ m ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * ((f x / Ps) ^ 2 + (g x / Ps) ^ 2) * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((f x / Ps) ^ 2 + (g x / Ps) ^ 2) * gw as x) ≤
        R ^ 2 * C * (1 + as) ^ m / Ps ∧
      √(∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * ((f x / Ps) ^ 2 + (g x / Ps) ^ 2) * gw as x) ≤
        R ^ 2 * C * (1 + as) ^ m * Ps ^ (-A) := by
  have hN0 : 0 ≤ C * (1 + as) ^ m := by positivity
  have hsPs : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hsPt : 0 < √Pt := Real.sqrt_pos.mpr hPt0
  have hc : 0 ≤ (Pt / Ps) := by positivity
  have hc' : (Pt / Ps) ≤ R ^ 2 := by
    exact hr2.trans (by nlinarith)
  have k : ∀ y : ℝ, y / Ps = (Pt / Ps) * (y / Pt) := fun y => by field_simp
  exact prep_scale' hc hc' hN0 hPs0.le (fun x => k _) (fun x => k _) (by ring) (by ring) (by ring) h

lemma rep2 {as Ps Pt H J Kg C m q A R : ℝ} {f g : ℝ → ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (has : 1 ≤ as) (hPs0 : 0 < Ps)
    (hPt0 : 0 < Pt) (hr2 : Pt / Ps ≤ R)
    (h : PreparedBound as Ps innerC0 H J Kg (C * (1 + as) ^ m) (fun x => f x / Pt ^ 2) (fun x => g x / Pt ^ 2) ∧
      ‖gPrepOfReal as Ps H J Kg (fun x => f x / Pt ^ 2) (fun x => g x / Pt ^ 2)‖ ≤ C * (1 + as) ^ m ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * ((f x / Pt ^ 2) ^ 2 + (g x / Pt ^ 2) ^ 2) * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((f x / Pt ^ 2) ^ 2 + (g x / Pt ^ 2) ^ 2) * gw as x) ≤
        C * (1 + as) ^ m / Ps ∧
      √(∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * ((f x / Pt ^ 2) ^ 2 + (g x / Pt ^ 2) ^ 2) * gw as x) ≤
        C * (1 + as) ^ m * Ps ^ (-A)) :
    PreparedBound as Ps innerC0 H J Kg (R ^ 2 * C * (1 + as) ^ m) (fun x => f x / Ps ^ 2) (fun x => g x / Ps ^ 2) ∧
      ‖gPrepOfReal as Ps H J Kg (fun x => f x / Ps ^ 2) (fun x => g x / Ps ^ 2)‖ ≤ R ^ 2 * C * (1 + as) ^ m ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * ((f x / Ps ^ 2) ^ 2 + (g x / Ps ^ 2) ^ 2) * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((f x / Ps ^ 2) ^ 2 + (g x / Ps ^ 2) ^ 2) * gw as x) ≤
        R ^ 2 * C * (1 + as) ^ m / Ps ∧
      √(∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * ((f x / Ps ^ 2) ^ 2 + (g x / Ps ^ 2) ^ 2) * gw as x) ≤
        R ^ 2 * C * (1 + as) ^ m * Ps ^ (-A) := by
  have hN0 : 0 ≤ C * (1 + as) ^ m := by positivity
  have hsPs : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hsPt : 0 < √Pt := Real.sqrt_pos.mpr hPt0
  have hc : 0 ≤ (Pt / Ps) ^ 2 := by positivity
  have hc' : (Pt / Ps) ^ 2 ≤ R ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hr2 2
  have k : ∀ y : ℝ, y / Ps ^ 2 = (Pt / Ps) ^ 2 * (y / Pt ^ 2) := fun y => by field_simp
  exact prep_scale' hc hc' hN0 hPs0.le (fun x => k _) (fun x => k _) (by ring) (by ring) (by ring) h

lemma rep3 {as Ps Pt H J Kg C m q A R : ℝ} {f g : ℝ → ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (has : 1 ≤ as) (hPs0 : 0 < Ps)
    (hPt0 : 0 < Pt) (hr2 : Pt / Ps ≤ R)
    (h : PreparedBound as Ps innerC0 H J Kg (C * (1 + as) ^ m) (fun x => f x / √Pt) (fun x => g x / √Pt) ∧
      ‖gPrepOfReal as Ps H J Kg (fun x => f x / √Pt) (fun x => g x / √Pt)‖ ≤ C * (1 + as) ^ m ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * ((f x / √Pt) ^ 2 + (g x / √Pt) ^ 2) * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((f x / √Pt) ^ 2 + (g x / √Pt) ^ 2) * gw as x) ≤
        C * (1 + as) ^ m / √Ps ∧
      √(∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * ((f x / √Pt) ^ 2 + (g x / √Pt) ^ 2) * gw as x) ≤
        C * (1 + as) ^ m * Ps ^ (-A)) :
    PreparedBound as Ps innerC0 H J Kg (R ^ 2 * C * (1 + as) ^ m) (fun x => f x / √Ps) (fun x => g x / √Ps) ∧
      ‖gPrepOfReal as Ps H J Kg (fun x => f x / √Ps) (fun x => g x / √Ps)‖ ≤ R ^ 2 * C * (1 + as) ^ m ∧
      IntegrableOn (fun x => (1 + x) ^ (2 * q) * ((f x / √Ps) ^ 2 + (g x / √Ps) ^ 2) * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((f x / √Ps) ^ 2 + (g x / √Ps) ^ 2) * gw as x) ≤
        R ^ 2 * C * (1 + as) ^ m / √Ps ∧
      √(∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * ((f x / √Ps) ^ 2 + (g x / √Ps) ^ 2) * gw as x) ≤
        R ^ 2 * C * (1 + as) ^ m * Ps ^ (-A) := by
  have hN0 : 0 ≤ C * (1 + as) ^ m := by positivity
  have hsPs : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hsPt : 0 < √Pt := Real.sqrt_pos.mpr hPt0
  have hc : 0 ≤ (√Pt / √Ps) := by positivity
  have hc' : (√Pt / √Ps) ≤ R ^ 2 := by
    rw [← Real.sqrt_div' _ hPs0.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hr2.trans ?_⟩
    have h1 : R ≤ R ^ 2 := by nlinarith
    have h2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
    nlinarith
  have k : ∀ y : ℝ, y / √Ps = (√Pt / √Ps) * (y / √Pt) := fun y => by field_simp
  exact prep_scale' hc hc' hN0 hPs0.le (fun x => k _) (fun x => k _) (by ring) (by ring) (by ring) h

section

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- **Corollary `mixedsourcev4:unnormalized`, the replacement of `P_b(t)` by `P_b(s)`** (paper lines 19875–19877): all
nine normalized sources, normalized by the power of `P_s`. -/
theorem mixedsourcev4_replaced_final (hF : ColdFamily K K')
    {ν N₀ H J R q A : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hH : 6 ≤ H) (hJ : 3 ≤ J) (hR : 1 ≤ R) (hq : 0 ≤ q) (hA : 0 ≤ A) :
    ∃ Kin : ℝ, 0 < Kin ∧
      ∀ {Kout : ℝ}, 4 * R * (Kin + |innerC0| + 1) ≤ Kout →
        ∃ C m β₁ : ℝ, 0 ≤ C ∧ 0 ≤ m ∧ 0 < β₁ ∧
          ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
            let βs := Real.exp s
            let βt := Real.exp t
            let as := famA K K' ν βs
            let at' := famA K K' ν βt
            let Ps := famP K K' ν βs
            let Pt := famP K K' ν βt
            |as - at'| ≤ 1 → Ps / Pt ≤ R → Pt / Ps ≤ R →
            let Norm1Bound (gu gv : ℝ → ℝ) : Prop :=
              PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m) gu gv ∧
              ‖gPrepOfReal as Ps H J Kout gu gv‖ ≤ C * (1 + as) ^ m ∧
              IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
              √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m / Ps ∧
              √(∫ x in Ioi (transferRadius 0 A),
                  (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m * Ps ^ (-A)
            let NormMBound (gu gv : ℝ → ℝ) : Prop :=
              PreparedBound as Ps innerC0 H J Kout (C * (1 + as) ^ m) gu gv ∧
              ‖gPrepOfReal as Ps H J Kout gu gv‖ ≤ C * (1 + as) ^ m ∧
              IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
              √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m / √Ps ∧
              √(∫ x in Ioi (transferRadius 0 A),
                  (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
                C * (1 + as) ^ m * Ps ^ (-A)
            Norm1Bound (fun x => srcDMS_u K K' ν βt x / Ps) (fun x => srcDMS_v K K' ν βt x / Ps) ∧
            Norm1Bound (fun x => srcDMA_u K K' ν N₀ βt x / Ps) (fun x => srcDMA_v K K' ν N₀ βt x / Ps) ∧
            Norm1Bound (fun x => srcDWS_u K K' ν βt x / Ps) (fun x => srcDWS_v K K' ν βt x / Ps) ∧
            Norm1Bound (fun x => srcDWA_u K K' ν N₀ βt x / Ps) (fun x => srcDWA_v K K' ν N₀ βt x / Ps) ∧
            Norm1Bound (fun x => srcDFa_u K K' ν βt x / Ps ^ 2) (fun x => srcDFa_v K K' ν βt x / Ps ^ 2) ∧
            Norm1Bound (fun x => srcDG_u K K' ν βt x / Ps ^ 2) (fun x => srcDG_v K K' ν βt x / Ps ^ 2) ∧
            Norm1Bound (fun x => srcFaDot_u K K' ν βt x / Ps ^ 2) (fun x => srcFaDot_v K K' ν βt x / Ps ^ 2) ∧
            NormMBound (fun x => srcMS_u K K' ν βt x / √Ps) (fun x => srcMS_v K K' ν βt x / √Ps) ∧
            NormMBound (fun x => srcMA_u K K' ν N₀ βt x / √Ps) (fun x => srcMA_v K K' ν N₀ βt x / √Ps) := by
  obtain ⟨Kin, hKin, hall⟩ := mixedsourcev4_theorem_actual hF (R := R) (q := q) (A := A) hν1 hν2 hN₀ hH hJ hR hq hA
  refine ⟨Kin, hKin, fun {Kout} hKout => ?_⟩
  obtain ⟨C, m, β₁, hC, hm, hβ₁, h⟩ := hall hKout
  obtain ⟨β₂, hβ₂⟩ := family_a_mu_large hF 1 (μ₀ := 1) one_pos
  refine ⟨R ^ 2 * C, m, max β₁ β₂, by positivity, hm, lt_of_lt_of_le hβ₁ (le_max_left _ _),
    fun s t hs ht hdiff hr1 hr2 => ?_⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := h s t ((le_max_left _ _).trans hs) ((le_max_left _ _).trans ht)
    hdiff hr1 hr2
  have has1 : 1 ≤ famA K K' ν (Real.exp s) := (hβ₂ _ ((le_max_right _ _).trans hs) ν ⟨hν1, hν2.le⟩).1
  have hat1 : 1 ≤ famA K K' ν (Real.exp t) := (hβ₂ _ ((le_max_right _ _).trans ht) ν ⟨hν1, hν2.le⟩).1
  have hPs0 : 0 < famP K K' ν (Real.exp s) := lt_of_lt_of_le (by positivity) (Pstar_bounds has1).1
  have hPt0 : 0 < famP K K' ν (Real.exp t) := lt_of_lt_of_le (by positivity) (Pstar_bounds hat1).1
  exact ⟨rep1 hR hC has1 hPs0 hPt0 hr2 d1, rep1 hR hC has1 hPs0 hPt0 hr2 d2, rep1 hR hC has1 hPs0 hPt0 hr2 d3,
    rep1 hR hC has1 hPs0 hPt0 hr2 d4, rep2 hR hC has1 hPs0 hPt0 hr2 d5, rep2 hR hC has1 hPs0 hPt0 hr2 d6,
    rep2 hR hC has1 hPs0 hPt0 hr2 d7, rep3 hR hC has1 hPs0 hPt0 hr2 d8, rep3 hR hC has1 hPs0 hPt0 hr2 d9⟩

end

end ThermoBlowup.Actual
