/-
Copyright (c) 2026. All rights reserved.

# Lemma `fimiv7:reduced`: the observed reduced resolvent at the frame eigenvalues

For the constructed reference family (paper lines 26784–26819).

* `contour_observation`, `contour_observation_bound`: a (possibly unbounded) observation of a contour
  integral of the resolvent is the contour integral of the observation; bounds;
* `pinned_contour`: for the coupled operator, `S = (2πi)⁻¹∮φ(w)R(w)g dw` has
  `‖Q_pS‖_{Y₀} + |ℓS| ≤ 3rΦ sup_w(‖Q_pR(w)g‖_{Y₀} + |ℓR(w)g|)` for every circle in the resolvent
  set and every continuous weight;
* `y0Norm_congr_profile`, `pinX_congr`, `refCol_asm`, `preparedLow_mono`, `preparedLow_smul`,
  `y0Norm_smul`, `pinned_smul`: congruence and homogeneity of the norms;
* `low_observation`: Theorems `prelowv4:theorem` and `fixedlowv4:resolvent` for every realization
  of `𝓛_β`, near the circles `|z/a − 1| = 1/8`, `|z/a − 2| = 1/8`, for prepared sources of any
  amplitude;
* `reduced_of_circle`, **`fimiv7_reduced_family`**: Lemma `fimiv7:reduced`.
-/
import ThermoBlowup.FimiSpectralFamily
import ThermoBlowup.BurnRows3
import ThermoBlowup.BurnRows2
import ThermoBlowup.FLResAnnulus
import ThermoBlowup.RieszPerturb

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup.FimiRed

open ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal

/-! ### Observed quantities of contour integrals of a resolvent -/

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **An observation of a contour integral of the resolvent** is the contour integral of the
observation, as soon as `h ↦ Λ(R(w₀)h)` is a bounded linear map for one point `w₀` of the
resolvent set (so `Λ` need only be defined on the operator domain). -/
theorem contour_observation (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (sphere c r)) {w₀ : ℂ} (hw₀ : w₀ ∈ U) (Λ : E → F) (L : E →L[ℂ] F)
    (hL : ∀ h, L h = Λ (R w₀ h)) (g : E) :
    Λ (cInt R φ c r g) = ∮ w in C(c, r), φ w • Λ (R w g) := by
  have hfac := cInt_factor H hr hw₀ hS hRc hφ
  have hRg : ContinuousOn (fun w => R w g) (sphere c r) :=
    (ContinuousLinearMap.apply ℂ E g).continuous.comp_continuousOn hRc
  have hφ2 : ContinuousOn (fun w => φ w * (w₀ - w)) (sphere c r) :=
    hφ.mul (continuousOn_const.sub continuousOn_id)
  have hi2 : CircleIntegrable (fun w => (φ w * (w₀ - w)) • R w) c r := cInt_integrable hr hRc hφ2
  have hi2g : CircleIntegrable (fun w => (φ w * (w₀ - w)) • R w g) c r :=
    (hφ2.smul hRg).circleIntegrable hr
  have e1 : cInt R φ c r g = R w₀ ((∮ w in C(c, r), φ w) • g +
      ∮ w in C(c, r), (φ w * (w₀ - w)) • R w g) := by
    rw [hfac, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, cInt_apply hi2 g]
  have hi1c : CircleIntegrable (fun w => φ w • L g) c r :=
    (hφ.smul continuousOn_const).circleIntegrable hr
  have hi2c : CircleIntegrable (fun w => L ((φ w * (w₀ - w)) • R w g)) c r :=
    (L.continuous.comp_continuousOn (hφ2.smul hRg)).circleIntegrable hr
  rw [e1, ← hL, map_add, map_smul, ← clm_circleIntegral L hi2g,
    ← circleIntegral.integral_smul_const, ← circleIntegral.integral_add hi1c hi2c]
  refine circleIntegral.integral_congr hr fun w hw => ?_
  have hwf := congrArg (fun A : E →L[ℂ] E => A g) (H.factor hw₀ (hS hw))
  have heq : R w g = R w₀ (g + (w₀ - w) • R w g) := by
    simpa only [add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using hwf
  have hev : Λ (R w g) = L g + (w₀ - w) • L (R w g) := by
    rw [← map_smul, ← map_add, hL, ← heq]
  show φ w • L g + L ((φ w * (w₀ - w)) • R w g) = φ w • Λ (R w g)
  rw [hev, map_smul, smul_add, smul_smul]

/-- The bound: `‖Λ((2πi)⁻¹∮φ(w)R(w)g dw)‖ ≤ rΦB` if `|φ| ≤ Φ` and `‖Λ(R(w)g)‖ ≤ B` on the circle. -/
theorem contour_observation_bound (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (sphere c r)) {w₀ : ℂ} (hw₀ : w₀ ∈ U) (Λ : E → F) (L : E →L[ℂ] F)
    (hL : ∀ h, L h = Λ (R w₀ h)) (g : E) {B Φ : ℝ} (hB : ∀ w ∈ sphere c r, ‖Λ (R w g)‖ ≤ B)
    (hΦ : ∀ w ∈ sphere c r, ‖φ w‖ ≤ Φ) :
    ‖Λ (((2 * π * I : ℂ)⁻¹ • cInt R φ c r) g)‖ ≤ r * (Φ * B) := by
  have hφ' : ContinuousOn (fun w => (2 * π * I : ℂ)⁻¹ * φ w) (sphere c r) :=
    continuousOn_const.mul hφ
  have e1 : ((2 * π * I : ℂ)⁻¹ • cInt R φ c r) = cInt R (fun w => (2 * π * I : ℂ)⁻¹ * φ w) c r :=
    (cInt_smul _ _ _ _).symm
  rw [e1, contour_observation H hr hS hRc hφ' hw₀ Λ L hL g]
  have e2 : (∮ w in C(c, r), ((2 * π * I : ℂ)⁻¹ * φ w) • Λ (R w g)) =
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(c, r), φ w • Λ (R w g) := by
    rw [← circleIntegral.integral_smul]
    refine circleIntegral.integral_congr hr fun w _ => ?_
    show ((2 * π * I : ℂ)⁻¹ * φ w) • Λ (R w g) = (2 * π * I : ℂ)⁻¹ • φ w • Λ (R w g)
    rw [smul_smul]
  rw [e2]
  refine riesz_projection_bound hr fun w hw => ?_
  rw [norm_smul]
  exact mul_le_mul (hΦ w hw) (hB w hw) (norm_nonneg _) ((norm_nonneg _).trans (hΦ w hw))

omit [CompleteSpace E] in
/-- The operator norm of a contour integral of the resolvent. -/
lemma contour_norm_bound {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {φ : ℂ → ℂ} {B Φ : ℝ}
    (hB : ∀ w ∈ sphere c r, ‖R w‖ ≤ B) (hΦ : ∀ w ∈ sphere c r, ‖φ w‖ ≤ Φ) :
    ‖(2 * π * I : ℂ)⁻¹ • cInt R φ c r‖ ≤ r * (Φ * B) := by
  unfold cInt
  refine riesz_projection_bound hr fun w hw => ?_
  rw [norm_smul]
  exact mul_le_mul (hΦ w hw) (hB w hw) (norm_nonneg _) ((norm_nonneg _).trans (hΦ w hw))

end Abstract

/-! ### The pinned observation norms of contour integrals -/

section Pinned

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Pinned observation of a contour integral of the coupled resolvent** (any circle in the
resolvent set and any continuous weight): with `S = (2πi)⁻¹∮φ(w)R(w)g dw`, `|φ| ≤ Φ` and
`‖Q_pR(w)g‖_{Y₀} + |ℓR(w)g| ≤ B` on the circle of radius `r`,
`‖Q_pS‖_{Y₀} + |ℓS| ≤ 3rΦB`. -/
theorem pinned_contour (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r : ℝ} (hP0 : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hr : 0 < r) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R) {c : ℂ}
    (hS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRc : ContinuousOn R (sphere c r)) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (sphere c r)) {Φ : ℝ}
    (hΦ : ∀ w ∈ sphere c r, ‖φ w‖ ≤ Φ) {Fa : 𝓗 × 𝓗} (hFa : R10.pairFormDomain ha Fa)
    {g : 𝓗 × 𝓗} {B : ℝ}
    (hB : ∀ w ∈ sphere c r, R10.y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (R w g)) +
      ‖R10.pinX ha ω P w' (R w g)‖ ≤ B) :
    R10.pairFormDomain ha (((2 * π * I : ℂ)⁻¹ • cInt R φ c r) g) ∧
      R10.y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (((2 * π * I : ℂ)⁻¹ • cInt R φ c r) g)) +
        ‖R10.pinX ha ω P w' (((2 * π * I : ℂ)⁻¹ • cInt R φ c r) g)‖ ≤ 3 * (r * (Φ * B)) := by
  have hw₀s : circleMap c r 0 ∈ sphere c r := circleMap_mem_sphere c hr.le 0
  have hw₀ := hS hw₀s
  obtain ⟨w₀, hw₀def⟩ : ∃ w₀ : ℂ, w₀ = circleMap c r 0 := ⟨_, rfl⟩
  rw [← hw₀def] at hw₀s hw₀
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ _ hw₀s)
  have hform : ∀ w ∈ sphere c r, ∀ h, R10.pairFormDomain ha (R w h) := fun w hw h =>
    R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) h)
  have hB0 : 0 ≤ B := le_trans (add_nonneg (R10.y0Norm_nonneg ha Pr P M _) (norm_nonneg _))
    (hB _ hw₀s)
  have hrB : 0 ≤ r * (Φ * B) := mul_nonneg hr.le (mul_nonneg hΦ0 hB0)
  obtain ⟨S, hSdef⟩ : ∃ S : 𝓗 × 𝓗, S = ((2 * π * I : ℂ)⁻¹ • cInt R φ c r) g := ⟨_, rfl⟩
  have hSdom : R10.pairFormDomain ha S := by
    rw [hSdef, smul_apply]
    exact (R10.pairFormDomain.of_ouDomain (cInt_mem_T HR hr.le hw₀ hS hRc hφ g).1).smul _
  -- the pin
  obtain ⟨Lp, hLp⟩ : ∃ Lp : 𝓗 × 𝓗 →L[ℂ] ℂ, Lp = R10.pinCLM a ω P w' hP0 hω hωs := ⟨_, rfl⟩
  have hpinL : ∀ {V : 𝓗 × 𝓗}, R10.pairFormDomain ha V → R10.pinX ha ω P w' V = Lp V := by
    intro V hV
    rw [hLp]
    exact R10.pinX_eq_pinCLM hP0 hω hωs hV.2
  have hpin : ‖R10.pinX ha ω P w' S‖ ≤ r * (Φ * B) := by
    rw [hpinL hSdom, hSdef]
    refine contour_observation_bound HR hr.le hS hRc hφ hw₀ (fun V => Lp V) (Lp.comp (R w₀))
      (fun h => rfl) g (fun w hw => ?_) hΦ
    show ‖Lp (R w g)‖ ≤ B
    rw [← hpinL (hform w hw g)]
    linarith [hB w hw, R10.y0Norm_nonneg ha Pr P M (R10.pinProj ha ω P w' Fa (R w g))]
  -- the pinned projection
  have hQdom : ∀ {V : 𝓗 × 𝓗}, R10.pairFormDomain ha V →
      R10.pairFormDomain ha (R10.pinProj ha ω P w' Fa V) := fun hV => hV.sub (hFa.smul _)
  have hstrip : ∀ x ∈ R10.obsStrip P M,
      ‖ouRep ha (R10.pinProj ha ω P w' Fa S).1 x‖ ≤ r * (Φ * B) ∧
      ‖ouRep ha (R10.pinProj ha ω P w' Fa S).2 x‖ ≤ r * (Φ * B) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hfst : ∀ {V : 𝓗 × 𝓗}, R10.pairFormDomain ha V →
        ouRep ha (R10.pinProj ha ω P w' Fa V).1 x = ouRep ha V.1 x - Lp V * ouRep ha Fa.1 x := by
      intro V hV
      have h1 : (R10.pinX ha ω P w' V • Fa).1 ∈ formDomain ha := (hFa.smul _).1
      have h2 : ouRep ha (R10.pinX ha ω P w' V • Fa).1 x = R10.pinX ha ω P w' V * ouRep ha Fa.1 x :=
        ouRep_smul_of_mem ha _ hFa.1 h1 hx0
      show ouRep ha (V.1 - (R10.pinX ha ω P w' V • Fa).1) x = _
      rw [BurnRows.ouRep_sub_of_mem' ha hV.1 h1 (hQdom hV).1 hx0, h2, hpinL hV]
    have hsnd : ∀ {V : 𝓗 × 𝓗}, R10.pairFormDomain ha V →
        ouRep ha (R10.pinProj ha ω P w' Fa V).2 x = ouRep ha V.2 x - Lp V * ouRep ha Fa.2 x := by
      intro V hV
      have h1 : (R10.pinX ha ω P w' V • Fa).2 ∈ formDomain ha := (hFa.smul _).2
      have h2 : ouRep ha (R10.pinX ha ω P w' V • Fa).2 x = R10.pinX ha ω P w' V * ouRep ha Fa.2 x :=
        ouRep_smul_of_mem ha _ hFa.2 h1 hx0
      show ouRep ha (V.2 - (R10.pinX ha ω P w' V • Fa).2) x = _
      rw [BurnRows.ouRep_sub_of_mem' ha hV.2 h1 (hQdom hV).2 hx0, h2, hpinL hV]
    constructor
    · rw [hfst hSdom, hSdef]
      refine contour_observation_bound HR hr.le hS hRc hφ hw₀
        (fun V => ouRep ha V.1 x - Lp V * ouRep ha Fa.1 x)
        (BurnRows.resEvalFst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0 -
          (ouRep ha Fa.1 x) • (Lp.comp (R w₀))) (fun h => ?_) g (fun w hw => ?_) hΦ
      · show ouRep ha (R w₀ h).1 x - ouRep ha Fa.1 x * Lp (R w₀ h) = _
        ring
      · show ‖ouRep ha (R w g).1 x - Lp (R w g) * ouRep ha Fa.1 x‖ ≤ B
        rw [← hfst (hform w hw g)]
        have h1 := R10.norm_ouRep_fst_le_stripSup hP0 (hQdom (hform w hw g)) hx
        have h2 := R10.stripSup_le_y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (R w g))
        linarith [hB w hw, norm_nonneg (R10.pinX ha ω P w' (R w g))]
    · rw [hsnd hSdom, hSdef]
      refine contour_observation_bound HR hr.le hS hRc hφ hw₀
        (fun V => ouRep ha V.2 x - Lp V * ouRep ha Fa.2 x)
        (BurnRows.resEvalSnd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hw₀ hx0 -
          (ouRep ha Fa.2 x) • (Lp.comp (R w₀))) (fun h => ?_) g (fun w hw => ?_) hΦ
      · show ouRep ha (R w₀ h).2 x - ouRep ha Fa.2 x * Lp (R w₀ h) = _
        ring
      · show ‖ouRep ha (R w g).2 x - Lp (R w g) * ouRep ha Fa.2 x‖ ≤ B
        rw [← hsnd (hform w hw g)]
        have h1 := R10.norm_ouRep_snd_le_stripSup hP0 (hQdom (hform w hw g)) hx
        have h2 := R10.stripSup_le_y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (R w g))
        linarith [hB w hw, norm_nonneg (R10.pinX ha ω P w' (R w g))]
  -- the weighted fuel norm
  have hE : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa S).1‖ ≤ r * (Φ * B) := by
    have ha4 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
    obtain ⟨Lq, hLq⟩ : ∃ Lq : 𝓗 × 𝓗 →L[ℂ] 𝓗, Lq = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((ContinuousLinearMap.fst ℂ 𝓗 𝓗).comp
          (ContinuousLinearMap.id ℂ (𝓗 × 𝓗) - Lp.smulRight Fa))) := ⟨_, rfl⟩
    have hLn : ∀ {V : 𝓗 × 𝓗}, R10.pairFormDomain ha V → ‖Lq V‖ = a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa V).1‖ := by
      intro V hV
      have e : Lq V = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
          (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P w' Fa V).1 := by
        have e1 : (ContinuousLinearMap.id ℂ (𝓗 × 𝓗) - Lp.smulRight Fa) V =
            R10.pinProj ha ω P w' Fa V := by
          show V - Lp V • Fa = V - R10.pinX ha ω P w' V • Fa
          rw [hpinL hV]
        rw [hLq, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1]
        rfl
      rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha4]
    rw [← hLn hSdom, hSdef]
    refine contour_observation_bound HR hr.le hS hRc hφ hw₀ (fun V => Lq V) (Lq.comp (R w₀))
      (fun h => rfl) g (fun w hw => ?_) hΦ
    show ‖Lq (R w g)‖ ≤ B
    rw [hLn (hform w hw g)]
    have h2 := R10.weightedFuel_le_y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (R w g))
    linarith [hB w hw, norm_nonneg (R10.pinX ha ω P w' (R w g))]
  rw [← hSdef]
  refine ⟨hSdom, ?_⟩
  have h3 := R10.stripSup_le hrB hstrip
  have h4 : R10.y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa S) ≤ r * (Φ * B) + r * (Φ * B) :=
    add_le_add h3 hE
  linarith

end Pinned

/-! ### Elementary congruences -/

section Congruence

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The observation norm depends on the profile only through `E`. -/
lemma y0Norm_congr_profile (ha : 0 < a) {Pr Pr' : CoupledProfile} (h : Pr.E = Pr'.E) (P M : ℝ)
    (V : 𝓗 × 𝓗) : R10.y0Norm ha Pr P M V = R10.y0Norm ha Pr' P M V := by
  have h1 : (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) = Pr'.SE.op :=
    BurnRows.mult_op_eq_of_eq Pr.SE Pr'.SE fun x => by
      show Real.sqrt (Pr.E x) = Real.sqrt (Pr'.E x); rw [h]
  unfold R10.y0Norm
  rw [h1]

/-- The normalized pin depends on `w'` only through its values on `(0, ∞)`. -/
lemma pinX_congr (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) {w₁ w₂ : ℝ → ℝ} (h : ∀ x, 0 < x → w₁ x = w₂ x)
    (V : 𝓗 × 𝓗) : R10.pinX ha ω P w₁ V = R10.pinX ha ω P w₂ V := by
  have h1 : R10.pinNormDenom ω P w₁ = R10.pinNormDenom ω P w₂ := by
    unfold R10.pinNormDenom pinRaw
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    show ω (innerC0 + P * (x - 1)) * (-(x * w₁ x) - 2) = ω (innerC0 + P * (x - 1)) * (-(x * w₂ x) - 2)
    rw [h x hx]
  unfold R10.pinX
  rw [h1]

lemma pinProj_congr (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) {w₁ w₂ : ℝ → ℝ}
    (h : ∀ x, 0 < x → w₁ x = w₂ x) (Fa V : 𝓗 × 𝓗) :
    R10.pinProj ha ω P w₁ Fa V = R10.pinProj ha ω P w₂ Fa V := by
  unfold R10.pinProj
  rw [pinX_congr ha ω P h]

lemma toLpOU_congr {f g : ℝ → ℂ} (h : f =ᵐ[ouMeasure a] g) :
    R10.toLpOU a f = R10.toLpOU a g := by
  by_cases hf : MemLp f 2 (ouMeasure a)
  · have hg : MemLp g 2 (ouMeasure a) := (memLp_congr_ae h).mp hf
    rw [R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg]
    exact MemLp.toLp_congr hf hg h
  · have hg : ¬ MemLp g 2 (ouMeasure a) := fun hg => hf ((memLp_congr_ae h).mpr hg)
    unfold R10.toLpOU
    simp only [hf, hg, ↓reduceDIte]

/-- The scaling column computed with the matching-zero functions is `refColAt`. -/
lemma refCol_asm (ν β b : ℝ) :
    R10.refCol b (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) = refColAt ν β b := by
  have hf' : ∀ x, 0 < x → profF' ν β x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profF'; simp only [hx.le, ↓reduceIte]
  have hw' : ∀ x, 0 < x → profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profW'; simp only [hx.le, ↓reduceIte]
  unfold refColAt R10.refCol
  refine Prod.ext ?_ ?_
  · refine toLpOU_congr (ae_ouMeasure_of_pos (b := b) fun x hx => ?_)
    show ((-(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) : ℝ) : ℂ) =
      ((-(x * profF' ν β x) : ℝ) : ℂ)
    rw [hf' x hx]
  · refine toLpOU_congr (ae_ouMeasure_of_pos (b := b) fun x hx => ?_)
    show ((-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 : ℝ) : ℂ) =
      ((-(x * profW' ν β x) - 2 : ℝ) : ℂ)
    rw [hw' x hx]

/-- The prepared class is monotone in the amplitude. -/
lemma preparedLow_mono {P H J Kg N N' : ℝ} (hP : 0 < P) {g : 𝓗 × 𝓗}
    (hg : R10.PreparedLow P H J Kg N g) (hN : N ≤ N') : R10.PreparedLow P H J Kg N' g := by
  have hsq : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  obtain ⟨gu, gv, h1, h2, h3, h4, h5, h6⟩ := hg.exists_rep
  refine ⟨⟨gu, gv, h1, h2, h3, h4, fun x hx => ?_, fun x hx hx' => ?_⟩,
    hg.hnorm_fst.trans (div_le_div_of_nonneg_right hN hsq.le),
    hg.hnorm_snd.trans (div_le_div_of_nonneg_right hN hsq.le)⟩
  · exact ⟨(h5 x hx).1.trans hN, (h5 x hx).2.trans hN⟩
  · refine (h6 x hx hx').trans ?_
    have h7 : 0 ≤ (1 + x) ^ J := Real.rpow_nonneg (by linarith) _
    have h8 : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN h8) h7

/-- The prepared class is homogeneous. -/
lemma preparedLow_smul {P H J Kg N : ℝ} (t : ℂ) {g : 𝓗 × 𝓗}
    (hg : R10.PreparedLow P H J Kg N g) : R10.PreparedLow P H J Kg (‖t‖ * N) (t • g) := by
  obtain ⟨gu, gv, h1, h2, h3, h4, h5, h6⟩ := hg.exists_rep
  refine ⟨⟨fun x => t * gu x, fun x => t * gv x, continuousOn_const.mul h1,
    continuousOn_const.mul h2, ?_, ?_, fun x hx => ?_, fun x hx hx' => ?_⟩, ?_, ?_⟩
  · filter_upwards [h3, Lp.coeFn_smul t g.1] with x e1 e2
    show ((t • g.1 : 𝓗) : ℝ → ℂ) x = t * gu x
    rw [e2, Pi.smul_apply, e1, smul_eq_mul]
  · filter_upwards [h4, Lp.coeFn_smul t g.2] with x e1 e2
    show ((t • g.2 : 𝓗) : ℝ → ℂ) x = t * gv x
    rw [e2, Pi.smul_apply, e1, smul_eq_mul]
  · rw [norm_mul, norm_mul]
    exact ⟨mul_le_mul_of_nonneg_left (h5 x hx).1 (norm_nonneg _),
      mul_le_mul_of_nonneg_left (h5 x hx).2 (norm_nonneg _)⟩
  · rw [norm_mul]
    calc ‖t‖ * ‖gu x‖ ≤ ‖t‖ * (N * P ^ (-H) * (1 + x) ^ J) :=
          mul_le_mul_of_nonneg_left (h6 x hx hx') (norm_nonneg _)
      _ = ‖t‖ * N * P ^ (-H) * (1 + x) ^ J := by ring
  · show ‖t • g.1‖ ≤ _
    rw [norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hg.hnorm_fst (norm_nonneg _)
  · show ‖t • g.2‖ ≤ _
    rw [norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hg.hnorm_snd (norm_nonneg _)

/-- The amplitude of a prepared source is nonnegative. -/
lemma preparedLow_nonneg {P H J Kg N : ℝ} (hP : 0 < P) {g : 𝓗 × 𝓗}
    (hg : R10.PreparedLow P H J Kg N g) : 0 ≤ N := by
  have hsq : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have h1 := (norm_nonneg _).trans hg.hnorm_fst
  rw [le_div_iff₀ hsq, zero_mul] at h1
  exact h1

/-- The observation norm is homogeneous. -/
lemma y0Norm_smul (ha : 0 < a) (Pr : CoupledProfile) {P M : ℝ} (hP : 0 < P) (t : ℂ) {V : 𝓗 × 𝓗}
    (hV : R10.pairFormDomain ha V) :
    R10.y0Norm ha Pr P M (t • V) = ‖t‖ * R10.y0Norm ha Pr P M V := by
  refine le_antisymm (R10.y0Norm_smul_le hP t hV) ?_
  by_cases ht : t = 0
  · rw [ht, norm_zero, zero_mul]
    exact R10.y0Norm_nonneg ha Pr P M _
  · have h1 := R10.y0Norm_smul_le (Pr := Pr) (P := P) (M := M) hP t⁻¹ (hV.smul t)
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul, norm_inv] at h1
    have h2 : 0 < ‖t‖ := norm_pos_iff.mpr ht
    calc ‖t‖ * R10.y0Norm ha Pr P M V ≤ ‖t‖ * (‖t‖⁻¹ * R10.y0Norm ha Pr P M (t • V)) :=
          mul_le_mul_of_nonneg_left h1 h2.le
      _ = R10.y0Norm ha Pr P M (t • V) := by rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]

/-- The pinned observation `‖Q_pV‖_{Y₀} + |ℓV|` is homogeneous. -/
lemma pinned_smul (ha : 0 < a) (Pr : CoupledProfile) {ω w' : ℝ → ℝ} {P M : ℝ} (hP : 0 < P)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {Fa : 𝓗 × 𝓗}
    (hFa : R10.pairFormDomain ha Fa) (t : ℂ) {V : 𝓗 × 𝓗} (hV : R10.pairFormDomain ha V) :
    R10.y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa (t • V)) + ‖R10.pinX ha ω P w' (t • V)‖ =
      ‖t‖ * (R10.y0Norm ha Pr P M (R10.pinProj ha ω P w' Fa V) + ‖R10.pinX ha ω P w' V‖) := by
  have h1 : R10.pinX ha ω P w' (t • V) = t * R10.pinX ha ω P w' V :=
    R10.pinX_smul hP hω hωs t hV.2
  have h2 : R10.pinProj ha ω P w' Fa (t • V) = t • R10.pinProj ha ω P w' Fa V := by
    unfold R10.pinProj
    rw [h1, smul_sub, smul_smul]
  have hQ : R10.pairFormDomain ha (R10.pinProj ha ω P w' Fa V) := hV.sub (hFa.smul _)
  rw [h2, h1, y0Norm_smul ha Pr hP t hQ, norm_mul]
  ring

end Congruence

/-! ### The prepared gain near the frame roots for every realization -/

/-- Theorems `prelowv4:theorem` and `fixedlowv4:resolvent` for every realization of `𝓛_β`, at the
points `z = aζ`, `ζ` in a fixed neighborhood of the circles `|ζ − 1| = 1/8`, `|ζ − 2| = 1/8`, and
for prepared sources of any amplitude `G`. -/
theorem low_observation {ω : ℝ → ℝ} (hω : IsPinWeight ω) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M H J Kg : ℝ} (hM : 0 ≤ M) (hH : 6 ≤ H) (hJ : 0 ≤ J) (hKg : 0 ≤ Kg) :
    ∃ δ C d β₀ : ℝ, 0 < δ ∧ δ ≤ 1 / 64 ∧ 0 ≤ C ∧ 0 ≤ d ∧ ∀ β ≥ β₀,
      ∀ D : ProfileCoupledData ν β (refA ν β),
      R10.pairFormDomain D.ha (refColAt ν β (refA ν β)) ∧
      ∀ ζ ∈ Metric.thickening δ (sphere (1 : ℂ) (1 / 8) ∪ sphere (2 : ℂ) (1 / 8)),
        (refA ν β : ℂ) * ζ ∈ nonEig D.linOp ∧
        ‖D.res ((refA ν β : ℂ) * ζ)‖ ≤ C * refA ν β ^ d ∧
        ∀ (G : ℝ) (g : H2Space (refA ν β)), R10.PreparedLow (Dyn.refP ν β) H J Kg G g →
          R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β)
              (refColAt ν β (refA ν β)) (D.res ((refA ν β : ℂ) * ζ) g)) +
            ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (D.res ((refA ν β : ℂ) * ζ) g)‖ ≤
          C * refA ν β ^ d / Dyn.refP ν β * G := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hZc : IsCompact (sphere (1 : ℂ) (1 / 8) ∪ sphere (2 : ℂ) (1 / 8)) :=
    (isCompact_sphere _ _).union (isCompact_sphere _ _)
  -- geometry of the two circles
  have hgeo : ∀ ζ ∈ sphere (1 : ℂ) (1 / 8) ∪ sphere (2 : ℂ) (1 / 8),
      7 / 8 ≤ ζ.re ∧ ‖ζ‖ ≤ 17 / 8 ∧ 1 / 8 ≤ ‖ζ - 1‖ ∧ 1 / 8 ≤ ‖ζ - 2‖ := by
    have hre : ∀ (ζ p : ℂ), ‖ζ - p‖ = 1 / 8 → |ζ.re - p.re| ≤ 1 / 8 := by
      intro ζ p h
      have := Complex.abs_re_le_norm (ζ - p)
      rw [sub_re, h] at this
      exact this
    have hn : ∀ (ζ p : ℂ), ‖ζ - p‖ = 1 / 8 → ‖ζ‖ ≤ ‖p‖ + 1 / 8 := by
      intro ζ p h
      have := norm_add_le (ζ - p) p
      rw [sub_add_cancel, h] at this
      linarith
    have h12 : ‖(1 : ℂ) - 2‖ = 1 := by norm_num
    have h21 : ‖(2 : ℂ) - 1‖ = 1 := by norm_num
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    intro ζ hζ
    rcases hζ with h | h
    · rw [mem_sphere_iff_norm] at h
      have h1 := abs_le.mp (hre ζ 1 h)
      have h2 := hn ζ 1 h
      rw [one_re] at h1
      rw [norm_one] at h2
      refine ⟨by linarith [h1.1], by linarith, h.ge, ?_⟩
      have h3 := norm_sub_norm_le ((1 : ℂ) - 2) (1 - ζ)
      have h4 : ((1 : ℂ) - 2) - (1 - ζ) = ζ - 2 := by ring
      rw [h4, h12, norm_sub_rev 1 ζ, h] at h3
      linarith
    · rw [mem_sphere_iff_norm] at h
      have h1 := abs_le.mp (hre ζ 2 h)
      have h2 := hn ζ 2 h
      have h2re : (2 : ℂ).re = 2 := by norm_num
      rw [h2re] at h1
      rw [h2n] at h2
      refine ⟨by linarith [h1.1], by linarith, ?_, h.ge⟩
      have h3 := norm_sub_norm_le ((2 : ℂ) - 1) (2 - ζ)
      have h4 : ((2 : ℂ) - 1) - (2 - ζ) = ζ - 1 := by ring
      rw [h4, h21, norm_sub_rev 2 ζ, h] at h3
      linarith
  have hZsub : ∀ ζ ∈ sphere (1 : ℂ) (1 / 8) ∪ sphere (2 : ℂ) (1 / 8),
      -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    intro ζ hζ
    obtain ⟨h1, -, h3, h4⟩ := hgeo ζ hζ
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rintro rfl; rw [zero_re] at h1; linarith
    · rintro rfl; rw [sub_self, norm_zero] at h3; linarith
    · rintro rfl; rw [sub_self, norm_zero] at h4; linarith
  obtain ⟨δ₀, CQ, Cp, Dp, Cf, Df, hδ₀, hCQ, hCp, hDp, -, -, β₁, hpre⟩ :=
    BurnRows.prelowv4_theorem_family canonColdFamily (ρ := 1 / 64) (M := M) (H := H) (J := J) (Kg := Kg)
      (C_N := 1) (D_N := 0) hν1 hν2 hZc hZsub (by norm_num) (by norm_num) hM hH hJ hKg
      zero_le_one le_rfl hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨KR, DR, hKR, hDR, β₂, hfix⟩ := fixedlowv4_resolvent_family_full canonColdFamily
    (ρ := 1) (B := 3) (ε := 1 / 16) hν1 hν2 one_pos le_rfl (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨min δ₀ (1 / 64), CQ + Cp + KR, max Dp DR, max (max β₁ β₂) βa, lt_min hδ₀ (by norm_num),
    min_le_right _ _, by positivity, le_max_of_le_left hDp, fun β hβ D => ?_⟩
  have hb1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hba : βa ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha5, haP⟩ := hβa β hba ν hνI
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hν0 : 0 < ν := by linarith
  -- the prepared gain
  obtain ⟨ha, Pr, R, lS, lA, pS, pA, hPE, hPμ, hPF, HR, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, hFad,
    hg⟩ :=
    hpre β hb1
  have hL1 : D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    BurnRows.coupledLin_eq_of_eq_profile D.ha D.hν1 D.hν2 hν0 (D.hE_eq.trans hPE.symm)
      (D.hμ_eq.trans hPμ.symm) (fun x => (congrFun D.hF_eq x).trans (hPF x).symm)
  have HR1 : IsResolventOn D.linOp (nonEig D.linOp) R := by rw [hL1]; exact HR
  -- the ambient bound
  obtain ⟨ha', Pr', R', hPE', hPμ', hPF', HR', hann, -, -⟩ := hfix β hb2
  have hL2 : D.linOp = coupledLin ha' hν1 hν2.le Pr'.Vm Pr'.Bm (Pr'.Cm hν0) (Pr'.Rm hν0) :=
    BurnRows.coupledLin_eq_of_eq_profile D.ha D.hν1 D.hν2 hν0 (D.hE_eq.trans hPE'.symm)
      (D.hμ_eq.trans hPμ'.symm) (fun x => (congrFun D.hF_eq x).trans (hPF' x).symm)
  have HR2 : IsResolventOn D.linOp (nonEig D.linOp) R' := by rw [hL2]; exact HR'
  have hw' : ∀ x, 0 < x → asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x = profW' ν β x := by
    intro x hx; unfold profW'; simp only [hx.le, ↓reduceIte]
  have hFad' : R10.pairFormDomain D.ha (refColAt ν β (refA ν β)) := by
    rw [← refCol_asm]; exact hFad
  refine ⟨hFad', fun ζ hζ => ?_⟩
  have hap1 : refA ν β ^ Dp ≤ refA ν β ^ max Dp DR :=
    Real.rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _)
  have hap2 : refA ν β ^ DR ≤ refA ν β ^ max Dp DR :=
    Real.rpow_le_rpow_of_exponent_le ha1 (le_max_right _ _)
  have hap0 : 0 ≤ refA ν β ^ max Dp DR := Real.rpow_nonneg ha0.le _
  -- membership
  have hζ1 : ζ ∈ Metric.thickening δ₀ (sphere (1 : ℂ) (1 / 8) ∪ sphere (2 : ℂ) (1 / 8)) :=
    Metric.thickening_mono (min_le_left _ _) _ hζ
  have hzero : R10.PreparedLow (Dyn.refP ν β) H J Kg (1 * refA ν β ^ (0 : ℝ))
      (0 : H2Space (refA ν β)) := by
    refine ⟨⟨fun _ => 0, fun _ => 0, continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact Lp.coeFn_zero ℂ 2 (ouMeasure (refA ν β))
    · exact Lp.coeFn_zero ℂ 2 (ouMeasure (refA ν β))
    · intro x _
      rw [norm_zero, Real.rpow_zero, mul_one]
      exact ⟨zero_le_one, zero_le_one⟩
    · intro x hx _
      rw [norm_zero]
      have h7 : 0 ≤ (1 + x) ^ J := Real.rpow_nonneg (by linarith) _
      have h8 : 0 ≤ Dyn.refP ν β ^ (-H) := Real.rpow_nonneg hP0.le _
      rw [Real.rpow_zero]
      positivity
    · rw [Real.rpow_zero]
      show ‖(0 : HSpace (refA ν β))‖ ≤ _
      rw [norm_zero]; positivity
    · rw [Real.rpow_zero]
      show ‖(0 : HSpace (refA ν β))‖ ≤ _
      rw [norm_zero]; positivity
  have hmem : (refA ν β : ℂ) * ζ ∈ nonEig D.linOp := by
    have h := ((hg 0 hzero).1 ζ hζ1).1
    rw [hL1]; exact h
  have hReq : D.res ((refA ν β : ℂ) * ζ) = R ((refA ν β : ℂ) * ζ) :=
    resolvent_eq_of_isResolventOn D.hres HR1 hmem hmem
  have hReq' : D.res ((refA ν β : ℂ) * ζ) = R' ((refA ν β : ℂ) * ζ) :=
    resolvent_eq_of_isResolventOn D.hres HR2 hmem hmem
  refine ⟨hmem, ?_, fun G g hgG => ?_⟩
  · -- the ambient bound
    obtain ⟨ζ', hζ', hd⟩ := Metric.mem_thickening_iff.mp hζ
    have hd64 : ‖ζ - ζ'‖ < 1 / 64 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hd (min_le_right _ _)
    obtain ⟨g1, g2, g3, g4⟩ := hgeo ζ' hζ'
    have hre : |ζ.re - ζ'.re| ≤ 1 / 64 := by
      have := Complex.abs_re_le_norm (ζ - ζ')
      rw [sub_re] at this
      linarith
    have hre' : 3 / 4 ≤ ζ.re := by linarith [(abs_le.mp hre).1]
    have hn1 : ‖ζ‖ ≤ 5 / 2 := by
      have := norm_add_le (ζ - ζ') ζ'
      rw [sub_add_cancel] at this
      linarith
    have hn2 : 3 / 4 ≤ ‖ζ‖ := hre'.trans ((le_abs_self _).trans (Complex.abs_re_le_norm ζ))
    have hsub : ∀ p : ℂ, 1 / 8 ≤ ‖ζ' - p‖ → 1 / 16 ≤ ‖ζ - p‖ := by
      intro p hp
      have h1 := norm_sub_norm_le (ζ' - p) (ζ' - ζ)
      have h2 : (ζ' - p) - (ζ' - ζ) = ζ - p := by ring
      rw [h2, norm_sub_rev ζ' ζ] at h1
      linarith
    have hb : ∀ p : ℂ, ‖ζ / 2 - p / 2‖ = ‖ζ - p‖ / 2 := by
      intro p
      rw [← sub_div, norm_div]
      norm_num
    have hbΩ : ζ / 2 ∈ lowAnnulus 1 3 := by
      have e1 : (ζ / 2).re = ζ.re / 2 := by
        rw [show ζ / 2 = ζ / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      have e2 : ‖ζ / 2‖ = ‖ζ‖ / 2 := by
        have := hb 0; rw [zero_div, sub_zero, sub_zero] at this; exact this
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [e2]; linarith
    have h3 := hann (ζ / 2) hbΩ
      (by rw [hb 1]; linarith [hsub 1 g3])
      (by
        have h5 := hb 2
        rw [show (2 : ℂ) / 2 = 1 by norm_num] at h5
        rw [h5]; linarith [hsub 2 g4])
    have e : 2 * ((mZero canonK canonK' β ν).2.2.2.1 : ℂ) * (ζ / 2) = (refA ν β : ℂ) * ζ := by
      show 2 * (refA ν β : ℂ) * (ζ / 2) = (refA ν β : ℂ) * ζ
      ring
    have h4 : ‖R' ((refA ν β : ℂ) * ζ)‖ ≤ KR * refA ν β ^ DR := by
      have := h3.2
      rw [e] at this
      exact this
    rw [hReq']
    refine h4.trans ?_
    have h5 : KR * refA ν β ^ DR ≤ KR * refA ν β ^ max Dp DR := mul_le_mul_of_nonneg_left hap2 hKR
    have h6 : 0 ≤ (CQ + Cp) * refA ν β ^ max Dp DR := mul_nonneg (add_nonneg hCQ hCp) hap0
    linarith
  · -- the prepared gain for any amplitude
    have hG0 : 0 ≤ G := preparedLow_nonneg hP0 hgG
    have hK0 : 0 ≤ (CQ + Cp + KR) * refA ν β ^ max Dp DR / Dyn.refP ν β :=
      div_nonneg (mul_nonneg (by positivity) hap0) hP0.le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (CQ + Cp + KR) * refA ν β ^ max Dp DR / Dyn.refP ν β := ⟨_, rfl⟩
    rw [← hK] at hK0 ⊢
    obtain ⟨G', hG'⟩ : ∃ G' : ℝ, G' = G + ε / (K + 1) := ⟨_, rfl⟩
    have hK1 : 0 < K + 1 := by linarith
    have hε' : 0 < ε / (K + 1) := div_pos hε hK1
    have hG'0 : 0 < G' := by rw [hG']; linarith
    have hgG' : R10.PreparedLow (Dyn.refP ν β) H J Kg G' g :=
      preparedLow_mono hP0 hgG (by rw [hG']; linarith)
    have hg1 : R10.PreparedLow (Dyn.refP ν β) H J Kg (1 * refA ν β ^ (0 : ℝ))
        (((G'⁻¹ : ℝ) : ℂ) • g) := by
      have h := preparedLow_smul (((G'⁻¹ : ℝ) : ℂ)) hgG'
      have e : ‖((G'⁻¹ : ℝ) : ℂ)‖ * G' = 1 * refA ν β ^ (0 : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG'0),
          inv_mul_cancel₀ hG'0.ne', Real.rpow_zero, mul_one]
      rw [e] at h
      exact h
    obtain ⟨-, hd1, hb1⟩ := (hg _ hg1).1 ζ hζ1
    have hd1' : R10.pairFormDomain D.ha
        (D.res ((refA ν β : ℂ) * ζ) (((G'⁻¹ : ℝ) : ℂ) • g)) := by rw [hReq]; exact hd1
    have hb1' : R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β)
          (profW' ν β) (refColAt ν β (refA ν β))
          (D.res ((refA ν β : ℂ) * ζ) (((G'⁻¹ : ℝ) : ℂ) • g))) +
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β)
          (D.res ((refA ν β : ℂ) * ζ) (((G'⁻¹ : ℝ) : ℂ) • g))‖ ≤
        (CQ + Cp) * refA ν β ^ Dp / Dyn.refP ν β := by
      rw [hReq, ← pinProj_congr D.ha ω (Dyn.refP ν β) hw', ← pinX_congr D.ha ω (Dyn.refP ν β) hw',
        ← refCol_asm, y0Norm_congr_profile D.ha (D.hE_eq.trans hPE.symm)]
      exact hb1
    have hform : R10.pairFormDomain D.ha (D.res ((refA ν β : ℂ) * ζ) g) :=
      R10.pairFormDomain.of_ouDomain (D.hres.mem _ hmem g)
    have hlin := pinned_smul D.ha D.prof (P := Dyn.refP ν β) (M := M) (ω := ω) (w' := profW' ν β)
      hP0 hω.1.continuous hω.2.1 hFad' (((G'⁻¹ : ℝ) : ℂ)) hform
    rw [map_smul, hlin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG'0),
      inv_mul_le_iff₀ hG'0] at hb1'
    have h5 : (CQ + Cp) * refA ν β ^ Dp / Dyn.refP ν β ≤ K := by
      rw [hK]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      calc (CQ + Cp) * refA ν β ^ Dp ≤ (CQ + Cp) * refA ν β ^ max Dp DR :=
            mul_le_mul_of_nonneg_left hap1 (add_nonneg hCQ hCp)
        _ ≤ (CQ + Cp + KR) * refA ν β ^ max Dp DR :=
            mul_le_mul_of_nonneg_right (by linarith) hap0
    refine hb1'.trans ?_
    have h6 : G' * ((CQ + Cp) * refA ν β ^ Dp / Dyn.refP ν β) ≤ G' * K :=
      mul_le_mul_of_nonneg_left h5 hG'0.le
    have h7 : G' * K = K * G + K * (ε / (K + 1)) := by rw [hG']; ring
    have h8 : K * (ε / (K + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hK1]
      have : K * ε = ε * K := mul_comm _ _
      linarith
    linarith

/-! ### Lemma `fimiv7:reduced` -/

set_option maxHeartbeats 1600000 in
/-- **Lemma `fimiv7:reduced` for one realization**: if `w ∈ ρ(𝓛)`, `‖R(w)‖ ≤ B_R` and
`‖Q_pR(w)g‖_{Y₀} + |ℓR(w)g| ≤ B·G` for prepared `g` of amplitude `G`, on the circle
`|w − λ| = a/8` about an eigenvalue `λ` which is simple and is the only spectrum in the closed disc,
then the reduced resolvent `S(z) = (z − 𝓛)⁻¹(I − Π)`, `|z − λ| ≤ a/16`, obeys the bounds with
constants `2` and `6`, and the residue obeys them with the factor `a`. -/
theorem reduced_of_circle {ν β a : ℝ} (D : ProfileCoupledData ν β a) (hP : 0 < Dyn.refP ν β)
    {ω : ℝ → ℝ} (hω : IsPinWeight ω) {M BR B : ℝ} {lj : ℂ}
    (hdisc : ∀ z, dist z lj ≤ a / 8 → z ≠ lj → z ∈ nonEig D.linOp)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP D.res lj (a / 8) :
      H2Space a →ₗ[ℂ] H2Space a)) = 1)
    (hFa : R10.pairFormDomain D.ha (refColAt ν β a))
    {cls : ℝ → H2Space a → Prop}
    (hR : ∀ w ∈ sphere lj (a / 8), ‖D.res w‖ ≤ BR)
    (hobs : ∀ w ∈ sphere lj (a / 8), ∀ (G : ℝ) (g : H2Space a), cls G g →
      R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β)
          (refColAt ν β a) (D.res w g)) +
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (D.res w g)‖ ≤ B * G) :
    (∀ z, dist z lj < a / 8 → z ≠ lj →
      cauchyRes D.res lj (a / 8) z = D.res z * (1 - rieszP D.res lj (a / 8))) ∧
    (∀ g, ∃ h : cauchyRes D.res lj (a / 8) lj g ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      lj • cauchyRes D.res lj (a / 8) lj g - D.linOp ⟨cauchyRes D.res lj (a / 8) lj g, h⟩ =
        g - rieszP D.res lj (a / 8) g) ∧
    cauchyRes D.res lj (a / 8) lj * rieszP D.res lj (a / 8) = 0 ∧
    rieszP D.res lj (a / 8) * cauchyRes D.res lj (a / 8) lj = 0 ∧
    (∀ z, dist z lj ≤ a / 16 → ‖cauchyRes D.res lj (a / 8) z‖ ≤ 2 * BR) ∧
    ∀ (G : ℝ) (g : H2Space a), cls G g →
      (∀ z, dist z lj ≤ a / 16 →
        R10.pairFormDomain D.ha (cauchyRes D.res lj (a / 8) z g) ∧
        R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β)
            (refColAt ν β a) (cauchyRes D.res lj (a / 8) z g)) +
          ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (cauchyRes D.res lj (a / 8) z g)‖ ≤
            6 * B * G) ∧
      R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β)
          (refColAt ν β a) (rieszP D.res lj (a / 8) g)) +
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (rieszP D.res lj (a / 8) g)‖ ≤ a * B * G ∧
      ∀ (φ : (ouDomain D.ha).prod (ouDomain D.ha)) (ψ : H2Space a →L[ℂ] ℂ),
        D.linOp φ = lj • (φ : H2Space a) → (∀ u, ψ (D.linOp u) = lj * ψ u) → ψ φ = 1 →
          rieszP D.res lj (a / 8) g = ψ g • (φ : H2Space a) ∧
          ‖ψ g‖ * (R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β)
              (profW' ν β) (refColAt ν β a) (φ : H2Space a)) +
            ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space a)‖) ≤ a * B * G := by
  have ha := D.ha
  have hν0 : 0 < ν := by linarith [D.hν1]
  have hr : 0 < a / 8 := by positivity
  have hS : sphere lj (a / 8) ⊆ nonEig D.linOp := by
    intro w hw
    rw [mem_sphere] at hw
    refine hdisc w hw.le ?_
    rintro rfl
    rw [dist_self] at hw
    linarith
  have hRc : ContinuousOn D.res (sphere lj (a / 8)) := D.hres_diff.continuousOn.mono hS
  -- the Cauchy kernel
  have hker : ∀ z, dist z lj ≤ a / 16 → ContinuousOn (fun w => (w - z)⁻¹) (sphere lj (a / 8)) ∧
      ∀ w ∈ sphere lj (a / 8), ‖(w - z)⁻¹‖ ≤ 16 / a := by
    intro z hz
    have hlow : ∀ w ∈ sphere lj (a / 8), a / 16 ≤ ‖w - z‖ := by
      intro w hw
      rw [mem_sphere] at hw
      have h1 := dist_triangle w z lj
      rw [hw, dist_eq_norm w z] at h1
      linarith
    constructor
    · refine (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h => ?_
      have h1 := hlow w hw
      rw [show w - z = 0 from h, norm_zero] at h1
      linarith
    · intro w hw
      rw [norm_inv, inv_le_comm₀ (by linarith [hlow w hw]) (by positivity)]
      have : (16 / a)⁻¹ = a / 16 := by rw [inv_div]
      rw [this]
      exact hlow w hw
  obtain ⟨hz1, hz2⟩ := cauchyRes_rieszP_zero D.hres D.hres_open D.hres_diff D.hres_cpt hr hS hdisc
  refine ⟨fun z hz hzl => ?_, fun g => ?_, hz1, hz2, fun z hz => ?_, fun G g hg => ?_⟩
  · rw [mul_sub, mul_one]
    exact (resolvent_sub_rieszP D.hres hr hS hRc hz (hdisc z hz.le hzl)).symm
  · exact cauchyRes_T D.hres hr hS hRc (by rw [dist_self]; exact hr) g
  · obtain ⟨-, h2⟩ := hker z hz
    rw [cauchyRes_eq]
    refine (contour_norm_bound hr.le hR h2).trans (le_of_eq ?_)
    field_simp
    ring
  · have hBc : ∀ w ∈ sphere lj (a / 8), R10.y0Norm D.ha D.prof (Dyn.refP ν β) M
        (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β a) (D.res w g)) +
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (D.res w g)‖ ≤ B * G := fun w hw =>
      hobs w hw G g hg
    have hBG : 0 ≤ B * G := le_trans (add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _))
      (hBc _ (circleMap_mem_sphere lj hr.le 0))
    have hres : ∀ {φ : ℂ → ℂ} {Φ : ℝ}, ContinuousOn φ (sphere lj (a / 8)) →
        (∀ w ∈ sphere lj (a / 8), ‖φ w‖ ≤ Φ) →
        R10.pairFormDomain D.ha (((2 * π * I : ℂ)⁻¹ • cInt D.res φ lj (a / 8)) g) ∧
          R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β) (profW' ν β)
              (refColAt ν β a) (((2 * π * I : ℂ)⁻¹ • cInt D.res φ lj (a / 8)) g)) +
            ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β)
              (((2 * π * I : ℂ)⁻¹ • cInt D.res φ lj (a / 8)) g)‖ ≤ 3 * (a / 8 * (Φ * (B * G))) :=
      fun hφ hΦ => pinned_contour D.prof D.ha D.hν1 D.hν2 hν0 (M := M) hP hω.1.continuous hω.2.1 hr
        D.hres hS hRc hφ hΦ hFa hBc
    obtain ⟨h3, h4⟩ := hres (φ := fun _ => 1) (Φ := 1) continuousOn_const
      (fun w _ => by rw [norm_one])
    have h5 : R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (R10.pinProj D.ha ω (Dyn.refP ν β)
          (profW' ν β) (refColAt ν β a) (rieszP D.res lj (a / 8) g)) +
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (rieszP D.res lj (a / 8) g)‖ ≤ a * B * G := by
      refine h4.trans ?_
      have : 3 * (a / 8 * (1 * (B * G))) = 3 / 8 * (a * (B * G)) := by ring
      rw [this]
      have h6 : 0 ≤ a * (B * G) := mul_nonneg ha.le hBG
      have h7 : a * B * G = a * (B * G) := by ring
      linarith
    refine ⟨fun z hz => ?_, h5, fun φ ψ hφ hψ hbi => ?_⟩
    · obtain ⟨h1, h2⟩ := hker z hz
      obtain ⟨h6, h7⟩ := hres h1 h2
      refine ⟨h6, h7.trans (le_of_eq ?_)⟩
      field_simp
      ring
    · have hφ0 : (φ : H2Space a) ≠ 0 := by
        intro h
        rw [h, map_zero] at hbi
        exact zero_ne_one hbi
      obtain ⟨ψ₀, -, -, h8, -, h9⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
        D.hres_cpt hr hS (by rw [dist_self]; exact hr) hrank hφ0 hφ
      have h10 : ψ = ψ₀ := h9 ψ hbi hψ
      have h11 : rieszP D.res lj (a / 8) g = ψ g • (φ : H2Space a) := by rw [h10]; exact h8 g
      refine ⟨h11, ?_⟩
      have hform : R10.pairFormDomain D.ha (φ : H2Space a) := R10.pairFormDomain.of_ouDomain φ.2
      rw [← pinned_smul D.ha D.prof hP hω.1.continuous hω.2.1 hFa (ψ g) hform, ← h11]
      exact h5

set_option maxHeartbeats 1600000 in
/-- **Lemma `fimiv7:reduced` for the constructed family** (observed reduced resolvent at
`λ_1, λ_2`).  Fix a diffusivity `1 < ν⁻¹ < 1 + ε_*` (the range of Theorem `frozenallv4:five`), a
pin weight `ω`, the observation width `M` and the parameters `H ≥ 6`, `J`, `K_g` of the prepared
norm.  There are functions `λ_i(β)` (`λ_1 ~ a`, `λ_2 ~ 2a`) and constants `C, d` such that for all
large `β` and every realization `D` of `𝓛_β`, for `j ∈ {1, 2}` and with the fixed radius
`ε = 1/8`: `λ_j` is a simple eigenvalue, the only spectrum in `|z − λ_j| ≤ εa`; with
`Π_j` its Riesz projection and `S_j(z)` the holomorphic extension of `(z − 𝓛)⁻¹(I − Π_j)`
(so `S_j(λ_j)` is the reduced resolvent: `(λ_j − 𝓛)S_j = I − Π_j`, `S_jΠ_j = Π_jS_j = 0`),

* `‖S_j(z)‖ ≤ N(a)` for `|z − λ_j| ≤ εa/2`,
* `‖Q_pS_j(z)g‖_{Y₀} + |ℓS_j(z)g| ≤ N(a)P⁻¹G` for `|z − λ_j| ≤ εa/2` and
  `‖Q_pΠ_jg‖_{Y₀} + |ℓΠ_jg| ≤ N(a)P⁻¹G` for every prepared `g` of prepared norm `≤ G`,
* `Π_jg = ψ_j(g)φ_j` and `|ψ_j(g)|(‖χ_j‖_{Y₀} + |ℓφ_j|) ≤ N(a)P⁻¹G`, `χ_j = φ_j − (ℓφ_j)F_a`, for
  every normalized eigenpair,

with `N(a) = Ca^d`, `P = P_*(a)`. -/
theorem fimiv7_reduced_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ν ∈ Ico (1 / 2 : ℝ) 1 ∧
      ∃ lam : ModeIdx → ℝ → ℝ,
        Tendsto (fun β => lam .frame1 β / refA ν β) atTop (𝓝 1) ∧
        Tendsto (fun β => lam .frame2 β / refA ν β) atTop (𝓝 2) ∧
        ∀ {M H J Kg : ℝ}, 0 ≤ M → 6 ≤ H → 0 ≤ J → 0 ≤ Kg →
        ∃ C d β₀ : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ β ≥ β₀,
          Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
          ∀ D : ProfileCoupledData ν β (refA ν β),
            (∀ z : ℂ, -(refA ν β / 32) ≤ z.re →
              (z ∉ nonEig D.linOp ↔ ∃ i : ModeIdx, z = (lam i β : ℂ))) ∧
            ∀ j : ModeIdx, j = .frame1 ∨ j = .frame2 →
              let a := refA ν β
              let P := Dyn.refP ν β
              let lj : ℂ := (lam j β : ℂ)
              let Pi := rieszP D.res lj (a / 8)
              let S := cauchyRes D.res lj (a / 8)
              let obs := fun V : H2Space a =>
                R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha ω P (profW' ν β) (refColAt ν β a) V) +
                  ‖R10.pinX D.ha ω P (profW' ν β) V‖
              -- `λ_j` is simple and isolated by the radius `a/8`
              lj ∉ nonEig D.linOp ∧ (∀ z, dist z lj ≤ a / 8 → z ≠ lj → z ∈ nonEig D.linOp) ∧
              Module.finrank ℂ (LinearMap.range (Pi : H2Space a →ₗ[ℂ] H2Space a)) = 1 ∧
              -- `S(z)` extends `(z − 𝓛)⁻¹(I − Π_j)`, and `S(λ_j)` is the reduced resolvent
              (∀ z, dist z lj < a / 8 → z ≠ lj → S z = D.res z * (1 - Pi)) ∧
              (∀ g, ∃ h : S lj g ∈ (ouDomain D.ha).prod (ouDomain D.ha),
                lj • S lj g - D.linOp ⟨S lj g, h⟩ = g - Pi g) ∧
              S lj * Pi = 0 ∧ Pi * S lj = 0 ∧
              -- the bounds
              (∀ z, dist z lj ≤ a / 16 → ‖S z‖ ≤ C * a ^ d) ∧
              ∀ (G : ℝ) (g : H2Space a), R10.PreparedLow P H J Kg G g →
                (∀ z, dist z lj ≤ a / 16 →
                  R10.pairFormDomain D.ha (S z g) ∧ obs (S z g) ≤ C * a ^ d / P * G) ∧
                obs (Pi g) ≤ C * a ^ d / P * G ∧
                ∀ (φ : (ouDomain D.ha).prod (ouDomain D.ha)) (ψ : H2Space a →L[ℂ] ℂ),
                  D.linOp φ = lj • (φ : H2Space a) → (∀ u, ψ (D.linOp u) = lj * ψ u) → ψ φ = 1 →
                    Pi g = ψ g • (φ : H2Space a) ∧ ‖ψ g‖ * obs φ ≤ C * a ^ d / P * G := by
  obtain ⟨ε_star, hε, h5⟩ := five_modes_family
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, Ω₁, β₀, lam, hΩ₁, -, ht1, ht2, htF, hall⟩ := h5 hL1 hL2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  refine ⟨hν, lam, ht1, ht2, fun {M H J Kg} hM hH hJ hKg => ?_⟩
  obtain ⟨δ, C, d, β₁, hδ, hδ64, hC, hd, hlow⟩ := low_observation hω hν.1 hν.2 hM hH hJ hKg
  -- the asymptotics
  obtain ⟨β₂, hβ₂⟩ := Metric.tendsto_atTop.mp ht1 δ hδ
  obtain ⟨β₃, hβ₃⟩ := Metric.tendsto_atTop.mp ht2 δ hδ
  obtain ⟨β₄, hβ₄⟩ := Metric.tendsto_atTop.mp htF (Ω₁ / 2) (by positivity)
  obtain ⟨β₅, hβ₅⟩ := Metric.tendsto_atTop.mp (pow_div_scale hνI 1) (Ω₁ / 8) (by positivity)
  refine ⟨6 * C, d + 1, max (max (max β₀ β₁) (max β₂ β₃)) (max (max β₄ β₅) βa), by positivity,
    by positivity, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hb0, hb1⟩, hb2, hb3⟩, ⟨hb4, hb5⟩, hba⟩ := hβ
  obtain ⟨hne, hD⟩ := hall β hb0
  refine ⟨hne, fun D => ?_⟩
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, hspec, hcirc⟩ := hD D
  obtain ⟨hFa, hlowD⟩ := hlow β hb1 D
  obtain ⟨ha5, haP⟩ := hβa β hba ν hνI
  have ha0 : 0 < refA ν β := D.ha
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have q1 : |lam .frame1 β / refA ν β - 1| < δ := by
    have := hβ₂ β hb2; rwa [Real.dist_eq] at this
  have q2 : |lam .frame2 β / refA ν β - 2| < δ := by
    have := hβ₃ β hb3; rwa [Real.dist_eq] at this
  have r1 : |lam .frame1 β - refA ν β| ≤ refA ν β / 64 := by
    have e : lam .frame1 β - refA ν β = (lam .frame1 β / refA ν β - 1) * refA ν β := by
      field_simp
    rw [e, abs_mul, abs_of_pos ha0]
    calc _ ≤ 1 / 64 * refA ν β := mul_le_mul_of_nonneg_right (q1.le.trans hδ64) ha0.le
      _ = refA ν β / 64 := by ring
  have r2 : |lam .frame2 β - 2 * refA ν β| ≤ refA ν β / 64 := by
    have e : lam .frame2 β - 2 * refA ν β = (lam .frame2 β / refA ν β - 2) * refA ν β := by
      field_simp
    rw [e, abs_mul, abs_of_pos ha0]
    calc _ ≤ 1 / 64 * refA ν β := mul_le_mul_of_nonneg_right (q2.le.trans hδ64) ha0.le
      _ = refA ν β / 64 := by ring
  have r1' := abs_le.mp r1
  have r2' := abs_le.mp r2
  -- the fast eigenvalue is far away
  have r3 : 4 * refA ν β ≤ lam .fast β := by
    have h1 := hβ₄ β hb4
    rw [Real.dist_eq] at h1
    have h2 := hβ₅ β hb5
    rw [Real.dist_eq, sub_zero, pow_one, abs_of_pos (div_pos ha0 hP0)] at h2
    have h3 : Ω₁ / 2 ≤ lam .fast β / Dyn.refP ν β ^ 2 := by linarith [(abs_lt.mp h1).1]
    have hP2 : 0 < Dyn.refP ν β ^ 2 := pow_pos hP0 2
    rw [le_div_iff₀ hP2] at h3
    rw [div_lt_iff₀ hP0] at h2
    have h4 : Ω₁ / 8 * Dyn.refP ν β ≤ Ω₁ / 8 * Dyn.refP ν β ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sq]
      exact le_mul_of_one_le_left hP0.le hP1
    linarith
  -- the eigenvalues
  have hre' : ∀ i, -(refA ν β / 32) ≤ ((lam i β : ℂ)).re := by
    intro i
    rw [ofReal_re]
    cases i
    · have := (abs_lt.mp o6).1; linarith
    all_goals linarith
  have hneg : ∀ i, (lam i β : ℂ) ∉ nonEig D.linOp := fun i => (hspec _ (hre' i)).mpr ⟨i, rfl⟩
  obtain ⟨⟨φ, ψ, hM5⟩, hgeo⟩ := modes_of_rank_one D.hres D.hres_open D.hres_diff D.hres_cpt
    (lam := fun i => lam i β) hneg hcirc
  refine ⟨hspec, fun j hj => ?_⟩
  -- the disc of radius `a/8` about `λ_j`
  have hljlo : 63 / 64 * refA ν β ≤ lam j β := by
    rcases hj with rfl | rfl <;> linarith [r1'.1, r2'.1]
  have hdr : ∀ x y : ℝ, dist (x : ℂ) (y : ℂ) = |x - y| := fun x y => by
    rw [Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdisc : ∀ z, dist z (lam j β : ℂ) ≤ refA ν β / 8 → z ≠ (lam j β : ℂ) →
      z ∈ nonEig D.linOp := by
    intro z hz hzl
    by_contra hzn
    have hre : -(refA ν β / 32) ≤ z.re := by
      have h1 := Complex.abs_re_le_norm (z - (lam j β : ℂ))
      rw [sub_re, ofReal_re] at h1
      rw [dist_eq_norm] at hz
      linarith [(abs_le.mp (h1.trans hz)).1]
    obtain ⟨i, hi⟩ := (hspec z hre).mp hzn
    rw [hi, hdr] at hz
    have h2 := abs_le.mp hz
    have h3 : i ≠ j := fun h => hzl (by rw [hi, h])
    have h6 := (abs_lt.mp o6).2
    rcases hj with rfl | rfl
    · cases i <;> first | exact h3 rfl | linarith [h2.1, h2.2, r1'.1, r1'.2, r2'.1, r2'.2]
    · cases i <;> first | exact h3 rfl | linarith [h2.1, h2.2, r1'.1, r1'.2, r2'.1, r2'.2]
  have hr : 0 < refA ν β / 8 := by positivity
  have hS : sphere (lam j β : ℂ) (refA ν β / 8) ⊆ nonEig D.linOp := by
    intro w hw
    rw [mem_sphere] at hw
    refine hdisc w hw.le ?_
    rintro rfl
    rw [dist_self] at hw
    linarith
  have hrank : Module.finrank ℂ (LinearMap.range (rieszP D.res (lam j β : ℂ) (refA ν β / 8) :
      H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 := by
    have h := finrank_rieszP_of_simple D.hres D.hres_open D.hres_diff D.hres_cpt hr hS
      ({()} : Finset Unit) (lam := fun _ => (lam j β : ℂ)) (fun _ _ _ _ _ => rfl)
      (fun _ _ => by rw [dist_self]; exact hr)
      (fun u μ hu0 hu hμ => ⟨(), Finset.mem_singleton_self _, by
        by_contra hne'
        exact hu0 (hdisc μ hμ.le hne' u hu)⟩)
      (Φ := fun _ => φ j) (fun _ _ => hM5.eig j) (fun _ _ => hgeo φ ψ hM5 j)
      (Ψ := fun _ => ψ j) (fun _ _ => hM5.row j) (fun _ _ => hM5.norm j)
    rw [h, Finset.card_singleton]
  -- points of the circle in the scaled variable
  have hthick : ∀ w ∈ sphere (lam j β : ℂ) (refA ν β / 8), ∃ ζ ∈ Metric.thickening δ
      (sphere (1 : ℂ) (1 / 8) ∪ sphere (2 : ℂ) (1 / 8)), w = (refA ν β : ℂ) * ζ := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hac : (refA ν β : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have hna : ‖(refA ν β : ℂ)‖ = refA ν β := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have hcircle : ‖(w - (lam j β : ℂ)) / (refA ν β : ℂ)‖ = 1 / 8 := by
      rw [norm_div, hw, hna]
      field_simp
    refine ⟨w / (refA ν β : ℂ), ?_, by field_simp⟩
    rw [Metric.mem_thickening_iff]
    rcases hj with rfl | rfl
    · refine ⟨1 + (w - (lam .frame1 β : ℂ)) / (refA ν β : ℂ), Or.inl ?_, ?_⟩
      · rw [mem_sphere_iff_norm, add_sub_cancel_left]; exact hcircle
      · rw [dist_eq_norm]
        have e : w / (refA ν β : ℂ) - (1 + (w - (lam .frame1 β : ℂ)) / (refA ν β : ℂ)) =
            ((lam .frame1 β / refA ν β - 1 : ℝ) : ℂ) := by
          push_cast
          field_simp
          ring
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        exact q1
    · refine ⟨2 + (w - (lam .frame2 β : ℂ)) / (refA ν β : ℂ), Or.inr ?_, ?_⟩
      · rw [mem_sphere_iff_norm, add_sub_cancel_left]; exact hcircle
      · rw [dist_eq_norm]
        have e : w / (refA ν β : ℂ) - (2 + (w - (lam .frame2 β : ℂ)) / (refA ν β : ℂ)) =
            ((lam .frame2 β / refA ν β - 2 : ℝ) : ℂ) := by
          push_cast
          field_simp
          ring
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        exact q2
  -- the bounds on the circle
  have hap : 0 ≤ refA ν β ^ d := Real.rpow_nonneg ha0.le _
  have hap1 : refA ν β ^ (d + 1) = refA ν β ^ d * refA ν β := by
    rw [Real.rpow_add ha0, Real.rpow_one]
  have hap2 : refA ν β ^ d ≤ refA ν β ^ (d + 1) := by
    rw [hap1]; exact le_mul_of_one_le_right hap ha1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := reduced_of_circle D hP0 hω (M := M)
    (BR := C * refA ν β ^ d) (B := C * refA ν β ^ d / Dyn.refP ν β)
    (lj := (lam j β : ℂ)) hdisc hrank hFa
    (cls := fun G g => R10.PreparedLow (Dyn.refP ν β) H J Kg G g)
    (fun w hw => by
      obtain ⟨ζ, hζ, hwζ⟩ := hthick w hw
      rw [hwζ]; exact (hlowD ζ hζ).2.1)
    (fun w hw G g hg => by
      obtain ⟨ζ, hζ, hwζ⟩ := hthick w hw
      rw [hwζ]; exact (hlowD ζ hζ).2.2 G g hg)
  refine ⟨hneg j, hdisc, hrank, c1, c2, c3, c4, fun z hz => (c5 z hz).trans ?_, fun G g hg => ?_⟩
  · have h1 : 2 * (C * refA ν β ^ d) ≤ 6 * (C * refA ν β ^ d) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hC hap)
    have h2 : 6 * (C * refA ν β ^ d) ≤ 6 * (C * refA ν β ^ (d + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hap2 hC) (by norm_num)
    linarith
  · have hG0 : 0 ≤ G := preparedLow_nonneg hP0 hg
    obtain ⟨d1, d2, d3⟩ := c6 G g hg
    have hK : 0 ≤ C * refA ν β ^ (d + 1) / Dyn.refP ν β * G :=
      mul_nonneg (div_nonneg (mul_nonneg hC (Real.rpow_nonneg ha0.le _)) hP0.le) hG0
    have e1 : 6 * (C * refA ν β ^ d / Dyn.refP ν β) * G ≤
        6 * C * refA ν β ^ (d + 1) / Dyn.refP ν β * G := by
      refine mul_le_mul_of_nonneg_right ?_ hG0
      rw [mul_div_assoc', ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hap2 (by positivity)) hP0.le
    have e2 : refA ν β * (C * refA ν β ^ d / Dyn.refP ν β) * G ≤
        6 * C * refA ν β ^ (d + 1) / Dyn.refP ν β * G := by
      have e3 : refA ν β * (C * refA ν β ^ d / Dyn.refP ν β) * G =
          C * refA ν β ^ (d + 1) / Dyn.refP ν β * G := by rw [hap1]; ring
      have e4 : 6 * C * refA ν β ^ (d + 1) / Dyn.refP ν β * G =
          6 * (C * refA ν β ^ (d + 1) / Dyn.refP ν β * G) := by ring
      rw [e3, e4]
      linarith
    exact ⟨fun z hz => ⟨(d1 z hz).1, (d1 z hz).2.trans e1⟩, d2.trans e2,
      fun φ' ψ' h1 h2 h3 => ⟨(d3 φ' ψ' h1 h2 h3).1, (d3 φ' ψ' h1 h2 h3).2.trans e2⟩⟩

end ThermoBlowup.FimiRed
