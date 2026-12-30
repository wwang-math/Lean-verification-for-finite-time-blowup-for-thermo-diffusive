/-
Copyright (c) 2026. All rights reserved.

# Task J (Part 2, Milestones M3–M4): Spectral Subspaces and Interface Instantiation

This file builds on `ThermoBlowup.SemigroupReal` (M1–M2) and `ThermoBlowup.Sectorial` (Task D) to
prove Milestones M3 and M4 of Task J:

* **Section 4 (M3) — Spectral subspaces, exponential decay, and extended Laplace transform**:
  - `semigroup_comm_rieszP`: `S t * Π = Π * S t` for any Riesz projection `Π = rieszP R c₀ r₀`.
  - `reducedRes` and `reducedResSub`: holomorphic extension of `z ↦ R z * (1 - Π)` across the open
    disc `ball c₀ r₀` via `(2πi)⁻¹ ∮_{C(c₀, r₀)} (ζ - z)⁻¹ R ζ dζ`, proved to be a two-sided
    resolvent `IsResolventOn` for the restriction `T_Q` of `T` to the closed Banach subspace
    `E_Q = ker Π` on the open set `U ∪ ball c₀ r₀`.
  - `sectorial_subspace` & `norm_semigroup_comp_one_sub_rieszP_le`: if the spectrum outside the
    circle `C(c₀, r₀)` lies in `Re z ≤ -c`, then `T_Q` is sectorial on `sector (-c + δ) θ₁` for
    every `δ > 0`, giving `‖S t * (1 - Π)‖ ≤ C_δ e^{-(c - δ) t}` for all `t ≥ 0` (growth bound =
    spectral bound on the spectral subspace, `paper.txt` Lemma `uc8:laplace`).
  - `laplace_subspace_complex` & `laplace_subspace_real`: the Laplace transform identity on
    `ran (1 - Π)` extends to all `z ∈ ℂ` with `Re z > -c` (`paper.txt` `uc8:laplaceformula`).
  - `coupledLin_spectral_subspace`: concrete specialization to `coupledLin` and `coupled_riesz`.

* **Section 5 (M4) — Discharging `SemigroupVOC` and `FrozenEvolution` interfaces + `𝒜` and `frozenB`**:
  - `semigroup_eigen_of_sectorial` (`SemigroupVOC.semigroup_eigen`),
  - `voc_stable_of_sectorial` & `voc_stable_of_riesz` (`SemigroupVOC.voc_stable`),
  - `representation_full_of_sectorial` (`SemigroupVOC.representation_full`, Proposition
    `fimiv7:representation` / equation `fimiv7:split`),
  - `trick_semigroup_of_riesz` (`FrozenEvolution.trick_semigroup`, Lemma `uc8:trick`, valid for
    all real `lam > -c` including unstable eigenvalues inside the Riesz circle),
  - `causal_A8_of_riesz` (`SemigroupVOC.causal_A8_formula`, Proposition `ct17:causal` (iii)),
  - `artificialOp_isSectorial` (`𝒜 = T(I - Π) - a Π`, Lemma `uc8:laplace`),
  - `frozenBComplex_isSectorial` & `frozenBComplex_exists_analyticSemigroup` (the augmented
    `frozenB`-type operator on `E × ℂ`, Proposition `fimiv7:representation` & Lemma `uc8:laplace`),
  - Concrete coupled realizations (`coupledLin_voc_stable`, `coupledLin_representation_full`,
    `coupledLin_trick_semigroup`, `coupledLin_augmented_exists_analyticSemigroup`).
-/
import ThermoBlowup.SemigroupReal

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup.SemigroupReal

open ThermoBlowup.Sectorial


/-- `ζ ↦ (ζ - z)⁻¹` is continuous on any set avoiding `z`. -/
lemma continuousOn_inv_sub_const {s : Set ℂ} {z : ℂ} (h : ∀ ζ ∈ s, ζ - z ≠ 0) :
    ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) s :=
  ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ => by
    simpa using h ζ hζ

/-- `ζ ↦ (w - ζ)⁻¹` is continuous on any set avoiding `w`. -/
lemma continuousOn_inv_const_sub {s : Set ℂ} {w : ℂ} (h : ∀ ζ ∈ s, w - ζ ≠ 0) :
    ContinuousOn (fun ζ : ℂ => (w - ζ)⁻¹) s :=
  ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun ζ hζ => by
    simpa using h ζ hζ

/-! ## 4. M3 — Spectral subspaces, exponential decay, and extended Laplace transform -/

section SpectralSubspaceM3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- **M3 (Commutation with Riesz projections)**: the Dunford semigroup `S t` commutes with any
Riesz projection `Π = rieszP R c₀ r₀` whose circle lies in `U`. -/
theorem semigroup_comm_rieszP (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ t : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U) (ht : 0 ≤ t) :
    semigroup R ω θ t * rieszP R c₀ r₀ = rieszP R c₀ r₀ * semigroup R ω θ t := by
  unfold rieszP cInt
  simp only [one_smul]
  rw [mul_smul_comm, smul_mul_assoc]
  have hi : CircleIntegrable R c₀ r₀ := (hS.continuousOn.mono hS_circ).circleIntegrable hr₀.le
  have e1 := clm_circleIntegral (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (semigroup R ω θ t)) hi
  have e2 := clm_circleIntegral
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (semigroup R ω θ t)) hi
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at e1 e2
  rw [← e1, ← e2]
  congr 1
  exact circleIntegral.integral_congr hr₀.le fun z hz =>
    semigroup_comm_resolvent hS ht (hS_circ hz)

/-- The complementary projection `1 - rieszP R c₀ r₀` commutes with `semigroup R ω θ t`. -/
lemma semigroup_comm_one_sub_rieszP (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ t : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U) (ht : 0 ≤ t) :
    semigroup R ω θ t * (1 - rieszP R c₀ r₀) = (1 - rieszP R c₀ r₀) * semigroup R ω θ t := by
  rw [mul_sub, sub_mul, mul_one, one_mul, semigroup_comm_rieszP hS hr₀ hS_circ ht]

open Classical in
/-- **Holomorphic extension of `z ↦ R z * (1 - Π)` across `ball c₀ r₀`**: inside the disc it is
given by the Cauchy integral `(2πi)⁻¹ ∮_{C(c₀, r₀)} (ζ - z)⁻¹ R ζ dζ`, and outside by
`R z * (1 - Π)`. -/
noncomputable def reducedRes (R : ℂ → E →L[ℂ] E) (c₀ : ℂ) (r₀ : ℝ) (z : ℂ) : E →L[ℂ] E :=
  if z ∈ ball c₀ r₀ then
    (2 * π * I : ℂ)⁻¹ • cInt R (fun ζ => (ζ - z)⁻¹) c₀ r₀
  else
    R z * (1 - rieszP R c₀ r₀)

/-- On the entire resolvent set `U`, `reducedRes R c₀ r₀ z = R z * (1 - rieszP R c₀ r₀)`. -/
lemma reducedRes_eq_on_U (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    {z : ℂ} (hz : z ∈ U) :
    reducedRes R c₀ r₀ z = R z * (1 - rieszP R c₀ r₀) := by
  unfold reducedRes
  split_ifs with hball
  · have hRc : ContinuousOn R (sphere c₀ r₀) := hS.continuousOn.mono hS_circ
    have hinv_c : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere c₀ r₀) := by
      refine continuousOn_inv_sub_const fun ζ hζ => ?_
      rw [sub_ne_zero]; rintro rfl
      rw [mem_ball] at hball; rw [mem_sphere] at hζ; linarith
    have hpt : ∀ ζ ∈ sphere c₀ r₀, (ζ - z)⁻¹ • R ζ = (ζ - z)⁻¹ • R z - R ζ * R z := by
      intro ζ hζ
      have hne : ζ - z ≠ 0 := by
        rw [sub_ne_zero]; rintro rfl
        rw [mem_ball] at hball; rw [mem_sphere] at hζ; linarith
      have hid := hS.resolvent.identity (hS_circ hζ) hz
      have hmul : (ζ - z)⁻¹ * (z - ζ) = -1 := by
        rw [← neg_sub ζ z, mul_neg, inv_mul_cancel₀ hne]
      have hstep : (ζ - z)⁻¹ • (R ζ - R z) = -(R ζ * R z) := by
        rw [hid, smul_smul, hmul, neg_one_smul]
      rw [smul_sub] at hstep
      linear_combination (norm := module) hstep
    have hi1 : CircleIntegrable (fun ζ : ℂ => (ζ - z)⁻¹ • R z) c₀ r₀ :=
      (hinv_c.smul continuousOn_const).circleIntegrable hr₀.le
    have hi2 : CircleIntegrable (fun ζ : ℂ => R ζ * R z) c₀ r₀ :=
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (R z)).continuous.comp_continuousOn hRc
        |>.circleIntegrable hr₀.le
    have hclm := clm_circleIntegral ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (R z))
      (hRc.circleIntegrable hr₀.le)
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hclm
    unfold cInt
    rw [circleIntegral.integral_congr hr₀.le hpt, circleIntegral.integral_sub hi1 hi2,
      circleIntegral.integral_smul_const, circleIntegral_sub_inv_in (mem_ball.mp hball),
      hclm, smul_sub, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul, ← smul_mul_assoc]
    have hP : (2 * π * I : ℂ)⁻¹ • (∮ ζ in C(c₀, r₀), R ζ) = rieszP R c₀ r₀ := by
      simp [rieszP, cInt]
    rw [hP, rieszP_comm hS.resolvent hr₀.le hS_circ hRc hz, mul_sub, mul_one]
  · rfl

/-- `rieszP R c₀ r₀ * reducedRes R c₀ r₀ z = 0` for every `z ∈ U ∪ ball c₀ r₀`. -/
lemma rieszP_mul_reducedRes (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    {z : ℂ} (hz : z ∈ U ∪ ball c₀ r₀) :
    rieszP R c₀ r₀ * reducedRes R c₀ r₀ z = 0 := by
  rcases hz with hzU | hzB
  · rw [reducedRes_eq_on_U hS hr₀ hS_circ hzU, ← mul_assoc,
      rieszP_comm hS.resolvent hr₀.le hS_circ (hS.continuousOn.mono hS_circ) hzU,
      mul_assoc, mul_sub, mul_one,
      rieszP_idem hS.resolvent hS.open_U hS.differentiableOn hr₀ hS_circ, sub_self, mul_zero]
  · simp only [reducedRes, if_pos hzB]
    obtain ⟨r', hr', hA⟩ := exists_annulus hS.open_U hr₀ hS_circ
    have hr'0 : 0 < r' := lt_trans hr₀ hr'
    have hS' : sphere c₀ r' ⊆ U := fun w hw => hA ⟨sphere_subset_closedBall hw, by
      rw [mem_ball, not_lt]; rw [mem_sphere] at hw; linarith⟩
    have hP_eq : rieszP R c₀ r₀ = (2 * π * I : ℂ)⁻¹ • cInt R (fun _ => 1) c₀ r' := by
      unfold rieszP
      rw [cInt_annulus hr₀ hr'.le hS.open_U hA hS.differentiableOn (differentiableOn_const _)]
    rw [hP_eq, smul_mul_assoc, mul_smul_comm]
    have hdisj : ∀ ζ ∈ sphere c₀ r', ∀ w ∈ sphere c₀ r₀, ζ ≠ w := by
      rintro ζ hζ w hw rfl
      rw [mem_sphere] at hζ hw; linarith
    have hinv0 : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (sphere c₀ r₀) := by
      refine continuousOn_inv_sub_const fun w hw => ?_
      rw [sub_ne_zero]; rintro rfl
      rw [mem_ball] at hzB; rw [mem_sphere] at hw; linarith
    have hinv' : ContinuousOn (fun ζ : ℂ => -(2 * π * I) * (ζ - z)⁻¹) (sphere c₀ r') := by
      refine continuousOn_const.mul (continuousOn_inv_sub_const fun ζ hζ => ?_)
      rw [sub_ne_zero]; rintro rfl
      rw [mem_ball] at hzB; rw [mem_sphere] at hζ; linarith
    have hmul := cInt_mul hS.resolvent hr'0.le hr₀.le hS' hS_circ hdisj
      (hS.continuousOn.mono hS') (hS.continuousOn.mono hS_circ)
      (φ := fun _ => 1) (ψ := fun w => (w - z)⁻¹) continuousOn_const hinv0
      (Ψ := fun ζ => -(2 * π * I) * (ζ - z)⁻¹) (Φ := fun _ => -(2 * π * I))
      (fun ζ hζ => by
        have hζ_out : r₀ < dist ζ c₀ := by rw [mem_sphere.mp hζ]; exact hr'
        have hζz : z - ζ ≠ 0 := by
          rw [sub_ne_zero]; rintro rfl
          rw [mem_ball] at hzB; linarith
        have hpt : ∀ w ∈ sphere c₀ r₀, (w - z)⁻¹ * (w - ζ)⁻¹ =
            (z - ζ)⁻¹ * (w - z)⁻¹ - (z - ζ)⁻¹ * (w - ζ)⁻¹ := by
          intro w hw
          have hwz : w - z ≠ 0 := by
            rw [sub_ne_zero]; rintro rfl
            rw [mem_ball] at hzB; rw [mem_sphere] at hw; linarith
          have hwζ : w - ζ ≠ 0 := sub_ne_zero.mpr (hdisj ζ hζ w hw).symm
          field_simp [hwz, hwζ, hζz]
          ring
        have hinv_ζ : ContinuousOn (fun w : ℂ => (w - ζ)⁻¹) (sphere c₀ r₀) :=
          continuousOn_inv_sub_const fun w hw =>
            sub_ne_zero.mpr (hdisj ζ hζ w hw).symm
        have hi1 : CircleIntegrable (fun w : ℂ => (z - ζ)⁻¹ * (w - z)⁻¹) c₀ r₀ :=
          (continuousOn_const.mul hinv0).circleIntegrable hr₀.le
        have hi2 : CircleIntegrable (fun w : ℂ => (z - ζ)⁻¹ * (w - ζ)⁻¹) c₀ r₀ :=
          (continuousOn_const.mul hinv_ζ).circleIntegrable hr₀.le
        rw [circleIntegral.integral_congr hr₀.le hpt, circleIntegral.integral_sub hi1 hi2,
          circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
          circleIntegral_sub_inv_in (mem_ball.mp hzB), circleIntegral_sub_inv_out hr₀.le hζ_out,
          mul_zero, sub_zero, ← neg_sub ζ z, inv_neg]
        ring)
      (fun w hw => by
        simp only [one_mul]
        exact circleIntegral_inv_sub_in (by rw [mem_sphere.mp hw]; exact hr'))
      hinv'
    have h1 : cInt R (fun ζ => 1 * (-(2 * π * I) * (ζ - z)⁻¹)) c₀ r' =
        (-(2 * π * I)) • cInt R (fun ζ => (ζ - z)⁻¹) c₀ r' := by
      rw [← cInt_smul]; congr 1; funext ζ; ring
    have h2 : cInt R (fun w => (w - z)⁻¹ * -(2 * π * I)) c₀ r₀ =
        (-(2 * π * I)) • cInt R (fun w => (w - z)⁻¹) c₀ r₀ := by
      rw [← cInt_smul]; congr 1; funext w; ring
    -- Apply annulus invariance on `U \ {z}` to `w ↦ (w - z)⁻¹`
    have hV_open : IsOpen (U \ {z}) := hS.open_U.sdiff isClosed_singleton
    have hA_V : closedBall c₀ r' \ ball c₀ r₀ ⊆ U \ {z} := by
      intro w hw
      refine ⟨hA hw, ?_⟩
      rintro rfl
      exact hw.2 hzB
    have hphi_diff : DifferentiableOn ℂ (fun w : ℂ => (w - z)⁻¹) (U \ {z}) := fun w hw =>
      ((differentiableAt_id.sub (differentiableAt_const z)).inv
        (sub_ne_zero.mpr (by simpa using hw.2))).differentiableWithinAt
    have hann : cInt R (fun ζ => (ζ - z)⁻¹) c₀ r' = cInt R (fun w => (w - z)⁻¹) c₀ r₀ :=
      cInt_annulus hr₀ hr'.le hV_open hA_V (hS.differentiableOn.mono diff_subset) hphi_diff
    rw [hmul, h1, h2, hann, sub_self, smul_zero, smul_zero]

/-- `reducedRes R c₀ r₀ z * rieszP R c₀ r₀ = 0` for every `z ∈ U ∪ ball c₀ r₀`. -/
lemma reducedRes_mul_rieszP (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    {z : ℂ} (hz : z ∈ U ∪ ball c₀ r₀) :
    reducedRes R c₀ r₀ z * rieszP R c₀ r₀ = 0 := by
  rcases hz with hzU | hzB
  · rw [reducedRes_eq_on_U hS hr₀ hS_circ hzU, mul_assoc, sub_mul, one_mul,
      rieszP_idem hS.resolvent hS.open_U hS.differentiableOn hr₀ hS_circ, sub_self, mul_zero]
  · have hRc := hS.continuousOn.mono hS_circ
    simp only [reducedRes, if_pos hzB]
    obtain ⟨r', hr', hA⟩ := exists_annulus hS.open_U hr₀ hS_circ
    have hr'0 : 0 < r' := lt_trans hr₀ hr'
    have hS' : sphere c₀ r' ⊆ U := fun w hw => hA ⟨sphere_subset_closedBall hw, by
      rw [mem_ball, not_lt]; rw [mem_sphere] at hw; linarith⟩
    have hP_eq : rieszP R c₀ r₀ = (2 * π * I : ℂ)⁻¹ • cInt R (fun _ => 1) c₀ r' := by
      unfold rieszP
      rw [cInt_annulus hr₀ hr'.le hS.open_U hA hS.differentiableOn (differentiableOn_const _)]
    rw [hP_eq, smul_mul_assoc, mul_smul_comm]
    have hdisj : ∀ ζ ∈ sphere c₀ r₀, ∀ w ∈ sphere c₀ r', ζ ≠ w := by
      rintro ζ hζ w hw rfl
      rw [mem_sphere] at hζ hw; linarith
    have hinv0 : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere c₀ r₀) :=
      continuousOn_inv_sub_const fun ζ hζ => by
        rw [sub_ne_zero]; rintro rfl
        rw [mem_ball] at hzB; rw [mem_sphere] at hζ; linarith
    have hmul := cInt_mul hS.resolvent hr₀.le hr'0.le hS_circ hS' hdisj hRc
      (hS.continuousOn.mono hS') (φ := fun ζ => (ζ - z)⁻¹) (ψ := fun _ => 1)
      hinv0 continuousOn_const (Ψ := fun _ => 2 * π * I)
      (Φ := fun w => 2 * π * I * (w - z)⁻¹)
      (fun ζ hζ => by
        simp only [one_mul]
        exact circleIntegral_sub_inv_in (by rw [mem_sphere.mp hζ]; exact hr'))
      (fun w hw => by
        have hw_out : r₀ < dist w c₀ := by rw [mem_sphere.mp hw]; exact hr'
        have hwz : w - z ≠ 0 := by
          rw [sub_ne_zero]; rintro rfl
          rw [mem_ball] at hzB; linarith
        have hpt : ∀ ζ ∈ sphere c₀ r₀, (ζ - z)⁻¹ * (w - ζ)⁻¹ =
            (w - z)⁻¹ * (ζ - z)⁻¹ + (w - z)⁻¹ * (w - ζ)⁻¹ := by
          intro ζ hζ
          have hζz : ζ - z ≠ 0 := by
            rw [sub_ne_zero]; rintro rfl
            rw [mem_ball] at hzB; rw [mem_sphere] at hζ; linarith
          have hζw : w - ζ ≠ 0 := sub_ne_zero.mpr (hdisj ζ hζ w hw).symm
          field_simp [hζz, hζw, hwz]; ring
        have hinv_w : ContinuousOn (fun ζ : ℂ => (w - ζ)⁻¹) (sphere c₀ r₀) :=
          continuousOn_inv_const_sub fun ζ hζ =>
            sub_ne_zero.mpr (hdisj ζ hζ w hw).symm
        have hi1 : CircleIntegrable (fun ζ : ℂ => (w - z)⁻¹ * (ζ - z)⁻¹) c₀ r₀ :=
          (continuousOn_const.mul hinv0).circleIntegrable hr₀.le
        have hi2 : CircleIntegrable (fun ζ : ℂ => (w - z)⁻¹ * (w - ζ)⁻¹) c₀ r₀ :=
          (continuousOn_const.mul hinv_w).circleIntegrable hr₀.le
        rw [circleIntegral.integral_congr hr₀.le hpt, circleIntegral.integral_add hi1 hi2,
          circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
          circleIntegral_sub_inv_in (mem_ball.mp hzB),
          circleIntegral_inv_sub_out hr₀.le hw_out, mul_zero, add_zero, mul_comm])
      continuousOn_const
    have h1 : cInt R (fun ζ => (ζ - z)⁻¹ * (2 * π * I)) c₀ r₀ =
        (2 * π * I) • cInt R (fun ζ => (ζ - z)⁻¹) c₀ r₀ := by
      rw [← cInt_smul]; congr 1; funext ζ; ring
    have h2 : cInt R (fun w => 1 * (2 * π * I * (w - z)⁻¹)) c₀ r' =
        (2 * π * I) • cInt R (fun w => (w - z)⁻¹) c₀ r' := by
      rw [← cInt_smul]; congr 1; funext w; ring
    have hV_open : IsOpen (U \ {z}) := hS.open_U.sdiff isClosed_singleton
    have hA_V : closedBall c₀ r' \ ball c₀ r₀ ⊆ U \ {z} := fun w hw =>
      ⟨hA hw, by rintro rfl; exact hw.2 hzB⟩
    have hphi_diff : DifferentiableOn ℂ (fun w : ℂ => (w - z)⁻¹) (U \ {z}) := fun w hw =>
      ((differentiableAt_id.sub (differentiableAt_const z)).inv
        (sub_ne_zero.mpr (by simpa using hw.2))).differentiableWithinAt
    have hann : cInt R (fun w => (w - z)⁻¹) c₀ r' = cInt R (fun ζ => (ζ - z)⁻¹) c₀ r₀ :=
      cInt_annulus hr₀ hr'.le hV_open hA_V (hS.differentiableOn.mono diff_subset) hphi_diff
    rw [hmul, h1, h2, hann, sub_self, smul_zero, smul_zero]

/-- The spectral subspace `E_Q = ker Π = ran (1 - Π)` associated with a Riesz projection
`Π = rieszP R c₀ r₀`. -/
noncomputable def rieszKer (R : ℂ → E →L[ℂ] E) (c₀ : ℂ) (r₀ : ℝ) : Submodule ℂ E :=
  LinearMap.ker (rieszP R c₀ r₀).toLinearMap

lemma isClosed_rieszKer (R : ℂ → E →L[ℂ] E) (c₀ : ℂ) (r₀ : ℝ) :
    IsClosed (rieszKer R c₀ r₀ : Set E) :=
  isClosed_singleton.preimage (rieszP R c₀ r₀).continuous

instance completeSpace_rieszKer (R : ℂ → E →L[ℂ] E) (c₀ : ℂ) (r₀ : ℝ) :
    CompleteSpace (rieszKer R c₀ r₀) :=
  (isClosed_rieszKer R c₀ r₀).completeSpace_coe

/-- `(1 - Π) x ∈ ker Π` for every `x : E`. -/
lemma one_sub_rieszP_mem_ker (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U) (x : E) :
    (1 - rieszP R c₀ r₀) x ∈ rieszKer R c₀ r₀ := by
  show rieszP R c₀ r₀ ((1 - rieszP R c₀ r₀) x) = 0
  have hidem := rieszP_idem hS.resolvent hS.open_U hS.differentiableOn hr₀ hS_circ
  have hmul : rieszP R c₀ r₀ * (1 - rieszP R c₀ r₀) = 0 := by
    rw [mul_sub, mul_one, hidem, sub_self]
  exact congrArg (fun L : E →L[ℂ] E => L x) hmul

/-- On `ker Π`, `1 - Π` acts as the identity. -/
lemma one_sub_rieszP_apply_ker {c₀ : ℂ} {r₀ : ℝ} (y : rieszKer R c₀ r₀) :
    (1 - rieszP R c₀ r₀) (y : E) = (y : E) := by
  have hy : rieszP R c₀ r₀ (y : E) = 0 := y.2
  simp only [sub_apply, one_apply_eq_self, hy, sub_zero]

/-- The domain `D_Q = D ∩ ker Π` of the restricted generator on `ker Π`. -/
noncomputable def rieszSubDom (D : Submodule ℂ E) (R : ℂ → E →L[ℂ] E) (c₀ : ℂ) (r₀ : ℝ) :
    Submodule ℂ (rieszKer R c₀ r₀) :=
  D.comap (rieszKer R c₀ r₀).subtype

/-- The restricted operator `T_Q : D_Q →ₗ[ℂ] ker Π`. -/
noncomputable def rieszSubOp (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U) :
    rieszSubDom D R c₀ r₀ →ₗ[ℂ] rieszKer R c₀ r₀ where
  toFun u := ⟨T ⟨((u : rieszKer R c₀ r₀) : E), u.2⟩, by
    show rieszP R c₀ r₀ (T ⟨((u : rieszKer R c₀ r₀) : E), u.2⟩) = 0
    obtain ⟨hD, hcomm⟩ := rieszP_T_comm hS.resolvent hr₀.le hS_circ
      (hS.continuousOn.mono hS_circ) ⟨((u : rieszKer R c₀ r₀) : E), u.2⟩
    rw [← hcomm]
    have h0 : (⟨rieszP R c₀ r₀ ((u : rieszKer R c₀ r₀) : E), hD⟩ : D) = 0 := by
      ext; exact (u : rieszKer R c₀ r₀).2
    rw [h0, map_zero]⟩
  map_add' u v := by
    ext
    change T _ = T _ + T _
    rw [← T.map_add]; rfl
  map_smul' c u := by
    ext
    change T _ = c • T _
    rw [← T.map_smul]; rfl

open Classical in
/-- The restricted reduced resolvent `R_Q : ℂ → ker Π →L[ℂ] ker Π` on `U ∪ ball c₀ r₀`. -/
noncomputable def reducedResSub (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U) (z : ℂ) :
    rieszKer R c₀ r₀ →L[ℂ] rieszKer R c₀ r₀ :=
  if hz : z ∈ U ∪ ball c₀ r₀ then
    ((reducedRes R c₀ r₀ z).domRestrict (rieszKer R c₀ r₀)).codRestrict (rieszKer R c₀ r₀)
      fun y => by
        show rieszP R c₀ r₀ (reducedRes R c₀ r₀ z (y : E)) = 0
        exact congrArg (fun L : E →L[ℂ] E => L (y : E))
          (rieszP_mul_reducedRes hS hr₀ hS_circ hz)
  else 0

lemma coe_reducedResSub_apply (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    {z : ℂ} (hz : z ∈ U ∪ ball c₀ r₀) (y : rieszKer R c₀ r₀) :
    (reducedResSub hS hr₀ hS_circ z y : E) = reducedRes R c₀ r₀ z (y : E) := by
  simp only [reducedResSub, hz, ↓reduceDIte]
  rfl

lemma norm_reducedResSub_le (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    {z : ℂ} (hz : z ∈ U ∪ ball c₀ r₀) :
    ‖reducedResSub hS hr₀ hS_circ z‖ ≤ ‖reducedRes R c₀ r₀ z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  change ‖(reducedResSub hS hr₀ hS_circ z y : E)‖ ≤ _
  rw [coe_reducedResSub_apply hS hr₀ hS_circ hz y]
  exact (reducedRes R c₀ r₀ z).le_opNorm (y : E)

/-- Helper identity on `sphere c₀ r₀`: splitting `(ζ - z)⁻¹ * ζ = 1 + z * (ζ - z)⁻¹` in `cInt`. -/
private lemma cInt_inv_mul_id (hS : IsSectorial T U R ω θ M)
    {c₀ z : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U) (hzB : z ∈ ball c₀ r₀) :
    cInt R (fun ζ => (ζ - z)⁻¹ * ζ) c₀ r₀ =
      cInt R (fun _ => 1) c₀ r₀ + z • cInt R (fun ζ => (ζ - z)⁻¹) c₀ r₀ := by
  have hRc := hS.continuousOn.mono hS_circ
  have hinv : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere c₀ r₀) :=
    continuousOn_inv_sub_const fun ζ hζ => by
      rw [sub_ne_zero]; rintro rfl
      rw [mem_ball] at hzB; rw [mem_sphere] at hζ; linarith
  have hi1 : CircleIntegrable (fun ζ : ℂ => (1 : ℂ) • R ζ) c₀ r₀ :=
    cInt_integrable hr₀.le hRc continuousOn_const
  have hi2 : CircleIntegrable (fun ζ : ℂ => z • ((ζ - z)⁻¹ • R ζ)) c₀ r₀ :=
    (cInt_integrable hr₀.le hRc hinv).const_smul (a := z)
  unfold cInt
  rw [← circleIntegral.integral_smul, ← circleIntegral.integral_add hi1 hi2]
  refine circleIntegral.integral_congr hr₀.le fun ζ hζ => ?_
  have hne : ζ - z ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl
    rw [mem_ball] at hzB; rw [mem_sphere] at hζ; linarith
  have hsc : (ζ - z)⁻¹ * ζ = 1 + z * (ζ - z)⁻¹ := by
    field_simp [hne]; ring
  beta_reduce
  rw [hsc, add_smul, smul_smul]

/-- **M3 (Two-sided resolvent on `ker Π` across `U ∪ ball c₀ r₀`)**: `reducedResSub` is a
two-sided resolvent of `rieszSubOp` on the open set `U ∪ ball c₀ r₀`. -/
theorem reducedResSub_isResolventOn (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U) :
    IsResolventOn (rieszSubOp hS hr₀ hS_circ) (U ∪ ball c₀ r₀)
      (reducedResSub hS hr₀ hS_circ) := by
  have hRc := hS.continuousOn.mono hS_circ
  have hmem : ∀ z ∈ U ∪ ball c₀ r₀, ∀ g : rieszKer R c₀ r₀,
      reducedResSub hS hr₀ hS_circ z g ∈ rieszSubDom D R c₀ r₀ := by
    intro z hz g
    show (reducedResSub hS hr₀ hS_circ z g : E) ∈ D
    rw [coe_reducedResSub_apply hS hr₀ hS_circ hz g]
    rcases hz with hzU | hzB
    · rw [reducedRes_eq_on_U hS hr₀ hS_circ hzU]
      exact hS.resolvent.mem z hzU ((1 - rieszP R c₀ r₀) (g : E))
    · simp only [reducedRes, if_pos hzB, smul_apply]
      have hinv : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere c₀ r₀) :=
        continuousOn_inv_sub_const fun ζ hζ => by
          rw [sub_ne_zero]; rintro rfl
          rw [mem_ball] at hzB; rw [mem_sphere] at hζ; linarith
      obtain ⟨hD, _⟩ := cInt_mem_T hS.resolvent hr₀.le
        (hS_circ (circleMap_mem_sphere c₀ hr₀.le 0)) hS_circ hRc hinv (g : E)
      exact D.smul_mem _ hD
  refine ⟨hmem, fun z hz g => ?_, fun z hz u => ?_⟩
  · apply Subtype.ext
    show z • (reducedResSub hS hr₀ hS_circ z g : E) -
        T ⟨(reducedResSub hS hr₀ hS_circ z g : E), hmem z hz g⟩ = (g : E)
    have hcoe := coe_reducedResSub_apply hS hr₀ hS_circ hz g
    rcases hz with hzU | hzB
    · have heq : (reducedResSub hS hr₀ hS_circ z g : E) = R z (g : E) := by
        rw [hcoe, reducedRes_eq_on_U hS hr₀ hS_circ hzU, mul_apply_eq_comp,
          one_sub_rieszP_apply_ker g]
      have hsub : (⟨(reducedResSub hS hr₀ hS_circ z g : E), hmem z (Or.inl hzU) g⟩ : D) =
          ⟨R z (g : E), hS.resolvent.mem z hzU (g : E)⟩ := Subtype.ext heq
      rw [hsub, heq]
      exact hS.resolvent.right z hzU (g : E)
    · have hinv : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere c₀ r₀) :=
        continuousOn_inv_sub_const fun ζ hζ => by
          rw [sub_ne_zero]; rintro rfl
          rw [mem_ball] at hzB; rw [mem_sphere] at hζ; linarith
      obtain ⟨hD, hT⟩ := cInt_mem_T hS.resolvent hr₀.le
        (hS_circ (circleMap_mem_sphere c₀ hr₀.le 0)) hS_circ hRc hinv (g : E)
      have hval : (reducedResSub hS hr₀ hS_circ z g : E) =
          (2 * π * I : ℂ)⁻¹ • cInt R (fun ζ => (ζ - z)⁻¹) c₀ r₀ (g : E) := by
        rw [hcoe]; simp only [reducedRes, hzB, ↓reduceIte, ContinuousLinearMap.smul_apply]
      have hsub : (⟨(reducedResSub hS hr₀ hS_circ z g : E), hmem z (Or.inr hzB) g⟩ : D) =
          (2 * π * I : ℂ)⁻¹ • ⟨cInt R (fun ζ => (ζ - z)⁻¹) c₀ r₀ (g : E), hD⟩ :=
        Subtype.ext hval
      rw [hsub, map_smul, hT, cInt_inv_mul_id hS hr₀ hS_circ hzB,
        circleIntegral_sub_inv_in (mem_ball.mp hzB)]
      simp only [add_apply, smul_apply, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ two_pi_I_ne, one_smul]
      have hPg : (2 * π * I : ℂ)⁻¹ • cInt R (fun _ => 1) c₀ r₀ (g : E) = 0 := by
        change rieszP R c₀ r₀ (g : E) = 0; exact g.2
      rw [hPg, zero_add, hval, smul_smul, mul_comm z (2 * π * I : ℂ)⁻¹]
      abel
  · apply Subtype.ext
    rw [coe_reducedResSub_apply hS hr₀ hS_circ hz]
    set uE : D := ⟨((u : rieszKer R c₀ r₀) : E), u.2⟩
    have hu_ker : rieszP R c₀ r₀ (uE : E) = 0 := (u : rieszKer R c₀ r₀).2
    show reducedRes R c₀ r₀ z (z • (uE : E) - T uE) = (uE : E)
    rcases hz with hzU | hzB
    · rw [reducedRes_eq_on_U hS hr₀ hS_circ hzU, mul_apply_eq_comp]
      have hT_ker : rieszP R c₀ r₀ (T uE) = 0 := (rieszSubOp hS hr₀ hS_circ u).2
      have hQ : (1 - rieszP R c₀ r₀) (z • (uE : E) - T uE) = z • (uE : E) - T uE := by
        simp only [sub_apply, one_apply_eq_self, map_sub, map_smul, hu_ker, hT_ker,
          smul_zero, sub_self, sub_zero]
      rw [hQ]
      exact hS.resolvent.left z hzU uE
    · have hinv : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere c₀ r₀) :=
        continuousOn_inv_sub_const fun ζ hζ => by
          rw [sub_ne_zero]; rintro rfl
          rw [mem_ball] at hzB; rw [mem_sphere] at hζ; linarith
      have hTu := cInt_T_apply hS.resolvent hr₀.le hS_circ hRc hinv uE
      simp only [reducedRes, if_pos hzB, map_sub, map_smul, smul_apply]
      rw [hTu, cInt_inv_mul_id hS hr₀ hS_circ hzB,
        circleIntegral_sub_inv_in (mem_ball.mp hzB)]
      simp only [add_apply, smul_apply, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ two_pi_I_ne, one_smul]
      have hPu : (2 * π * I : ℂ)⁻¹ • cInt R (fun _ => 1) c₀ r₀ (uE : E) = 0 := by
        change rieszP R c₀ r₀ (uE : E) = 0; exact hu_ker
      rw [hPu, zero_add, mul_comm z (2 * π * I : ℂ)⁻¹]
      abel

/-- **M3 (Sectoriality on the spectral subspace `ker Π`)**: if the spectrum outside `C(c₀, r₀)`
lies in `Re z ≤ -c` (i.e., `∀ z, -c < z.re → r₀ < dist z c₀ → z ∈ U`), then for every `δ > 0`,
`rieszSubOp` is sectorial on `sector (-c + δ) θ₁` for an explicit angle `θ₁ ∈ (π/2, θ]` and
some constant `M_δ ≥ 1`. -/
theorem sectorial_subspace (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c δ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hδ : 0 < δ) :
    ∃ (θ₁ M_δ : ℝ),
      IsSectorial (rieszSubOp hS hr₀ hS_circ) (U ∪ ball c₀ r₀)
        (reducedResSub hS hr₀ hS_circ) (-c + δ) θ₁ M_δ := by
  set ω₁ : ℝ := -c + δ
  set α : ℝ := sectorSlope θ
  have hα : 0 < α := sectorSlope_pos hS.theta_gt hS.theta_lt
  set B : ℝ := max (ω - ω₁) 0 + δ
  have hB : 0 < B := by positivity
  set α₁ : ℝ := α * δ / (2 * B)
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₁_half : α₁ ≤ α / 2 := by
    have hδB : δ ≤ B := by simp only [B]; linarith [le_max_right (ω - ω₁) 0]
    have h1 : α * δ ≤ α * B := mul_le_mul_of_nonneg_left hδB hα.le
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨θ₁, hθ₁_gt, hθ₁_lt, hslope₁⟩ := exists_angle_sectorSlope hα₁_pos
  have hU_open : IsOpen (U ∪ ball c₀ r₀) := hS.open_U.union isOpen_ball
  have hhalf_sub : {z : ℂ | -c < z.re} ⊆ U ∪ ball c₀ r₀ := by
    intro z hz
    rcases lt_trichotomy (dist z c₀) r₀ with hlt | heq | hgt
    · exact Or.inr (mem_ball.mpr hlt)
    · exact Or.inl (hS_circ (mem_sphere.mpr heq))
    · exact Or.inl (hspec z hz hgt)
  -- Every point of `sector ω₁ θ₁` lies in `U ∪ ball c₀ r₀`
  have hsec_sub : sector ω₁ θ₁ ⊆ U ∪ ball c₀ r₀ := by
    intro z hz
    rw [mem_sector_iff hθ₁_gt hθ₁_lt, hslope₁] at hz
    by_cases hre : -c < z.re
    · exact hhalf_sub hre
    · push Not at hre
      have him_ge : 2 * B / α ≤ |z.im| := by
        have h1 : δ ≤ α₁ * |z.im| := by linarith [hz.2]
        have h2 : α₁ * (2 * B / α) = δ := by
          simp only [α₁]; field_simp [hα.ne', hB.ne']
        have h3 : α₁ * (2 * B / α) ≤ α₁ * |z.im| := by linarith
        exact le_of_mul_le_mul_left h3 hα₁_pos
      have hre_ω : -(α * |z.im|) ≤ z.re - ω := by
        have hdiff : ω - ω₁ < (α - α₁) * |z.im| := by
          have h1 : α / 2 ≤ α - α₁ := by linarith
          have h2 : B ≤ (α - α₁) * |z.im| := by
            calc B = (α / 2) * (2 * B / α) := by field_simp [hα.ne']
              _ ≤ (α - α₁) * |z.im| :=
                  mul_le_mul h1 him_ge (by positivity) (by linarith)
          have h3 : ω - ω₁ < B := by
            have := le_max_left (ω - ω₁) 0; linarith
          linarith
        linarith [hz.2]
      have hne_ω : z ≠ (ω : ℂ) := by
        intro h0
        have : |z.im| = 0 := by rw [h0]; simp
        have hpos : 0 < 2 * B / α := by positivity
        linarith
      have hmem_ω : z ∈ sector ω θ :=
        (mem_sector_iff hS.theta_gt hS.theta_lt).mpr ⟨hne_ω, by simpa [α] using hre_ω⟩
      exact Or.inl (hS.sector_sub hmem_ω)
  -- Far-region threshold `R_*`
  set D₀ : ℝ := max (ω - ω₁) 0 + 1
  have hD₀ : 0 < D₀ := by positivity
  set Rstar : ℝ := 2 * |ω - ω₁| + 2 * D₀ / α + (max (ω - ω₁) 0 + D₀) + 1
  have hRstar : 0 < Rstar := by positivity
  have hfar : ∀ z ∈ sector ω₁ θ₁, Rstar ≤ ‖z - (ω₁ : ℂ)‖ →
      z ∈ sector ω θ ∧ ‖z - (ω₁ : ℂ)‖ ≤ 2 * ‖z - (ω : ℂ)‖ := by
    intro z hz hbig
    have hz_lin := (mem_sector_iff hθ₁_gt hθ₁_lt).mp hz
    rw [hslope₁] at hz_lin
    have htri : ‖z - (ω₁ : ℂ)‖ ≤ 2 * ‖z - (ω : ℂ)‖ := by
      have h1 : ‖z - (ω₁ : ℂ)‖ - |ω - ω₁| ≤ ‖z - (ω : ℂ)‖ := by
        have heq : z - (ω₁ : ℂ) = (z - (ω : ℂ)) + ((ω - ω₁ : ℝ) : ℂ) := by push_cast; ring
        have hle := norm_add_le (z - (ω : ℂ)) ((ω - ω₁ : ℝ) : ℂ)
        rw [← heq, Complex.norm_real, Real.norm_eq_abs] at hle
        linarith
      have h2 : 2 * |ω - ω₁| ≤ ‖z - (ω₁ : ℂ)‖ := by
        have : 2 * |ω - ω₁| ≤ Rstar := by
          simp only [Rstar]
          have hnn1 : 0 ≤ 2 * D₀ / α := by positivity
          have hnn2 : 0 ≤ max (ω - ω₁) 0 + D₀ := by positivity
          linarith
        linarith
      linarith
    have hne_ω : z ≠ (ω : ℂ) := by
      intro h0
      rw [h0] at hbig
      rw [h0, sub_self, norm_zero, mul_zero] at htri
      linarith
    have hre_ω : -(α * |z.im|) ≤ z.re - ω := by
      by_cases hge : ω ≤ z.re
      · have : 0 ≤ α * |z.im| := by positivity
        linarith
      · push Not at hge
        by_cases him : 2 * D₀ / α ≤ |z.im|
        · have h1 : α / 2 ≤ α - α₁ := by linarith
          have h2 : D₀ ≤ (α - α₁) * |z.im| := by
            calc D₀ = (α / 2) * (2 * D₀ / α) := by field_simp [hα.ne']
              _ ≤ (α - α₁) * |z.im| :=
                  mul_le_mul h1 him (by positivity) (by linarith)
          have h3 : ω - ω₁ < D₀ := by
            have := le_max_left (ω - ω₁) 0; linarith
          linarith [hz_lin.2]
        · push Not at him
          exfalso
          have hlo : -D₀ ≤ z.re - ω₁ := by
            have h1 : α₁ * |z.im| ≤ D₀ := by
              calc α₁ * |z.im| ≤ (α / 2) * (2 * D₀ / α) :=
                    mul_le_mul hα₁_half him.le (abs_nonneg _) (by positivity)
                _ = D₀ := by field_simp [hα.ne']
            linarith [hz_lin.2]
          have hhi : z.re - ω₁ ≤ max (ω - ω₁) 0 := by
            have := le_max_left (ω - ω₁) 0; linarith
          have habs_re : |z.re - ω₁| ≤ max (ω - ω₁) 0 + D₀ := by
            rw [abs_le]; constructor <;> linarith [le_max_right (ω - ω₁) 0]
          have hnorm_le : ‖z - (ω₁ : ℂ)‖ ≤ |z.re - ω₁| + |z.im| := by
            have h := Complex.norm_le_abs_re_add_abs_im (z - (ω₁ : ℂ))
            simpa only [sub_re, sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] using h
          have : ‖z - (ω₁ : ℂ)‖ < Rstar := by
            simp only [Rstar]
            have : 0 ≤ 2 * |ω - ω₁| := by positivity
            linarith
          linarith
    exact ⟨(mem_sector_iff hS.theta_gt hS.theta_lt).mpr ⟨hne_ω, by simpa [α] using hre_ω⟩, htri⟩
  -- Compact near region `K`
  set K : Set ℂ := {z : ℂ | -(α₁ * |z.im|) ≤ z.re - ω₁} ∩ closedBall (ω₁ : ℂ) Rstar
  have hK_closed : IsClosed {z : ℂ | -(α₁ * |z.im|) ≤ z.re - ω₁} :=
    isClosed_le (continuous_const.mul Complex.continuous_im.abs).neg
      (Complex.continuous_re.sub continuous_const)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (ω₁ : ℂ) Rstar).of_isClosed_subset
      (hK_closed.inter isClosed_closedBall) inter_subset_right
  have hK_sub : K ⊆ U ∪ ball c₀ r₀ := by
    intro z hz
    by_cases h0 : z = (ω₁ : ℂ)
    · rw [h0]; exact hhalf_sub (by simp [ω₁, hδ])
    · exact hsec_sub ((mem_sector_iff hθ₁_gt hθ₁_lt).mpr ⟨h0, by simpa [hslope₁] using hz.1⟩)
  have hres := reducedResSub_isResolventOn hS hr₀ hS_circ
  have hcont : ContinuousOn (reducedResSub hS hr₀ hS_circ) (U ∪ ball c₀ r₀) :=
    continuousOn_resolvent hres hU_open
  obtain ⟨BK, hBK⟩ := hK_compact.exists_bound_of_continuousOn
    (E := rieszKer R c₀ r₀ →L[ℂ] rieszKer R c₀ r₀) (f := reducedResSub hS hr₀ hS_circ)
    (hcont.mono hK_sub)
  set BK0 : ℝ := max BK 0
  have hBK0 : 0 ≤ BK0 := le_max_right _ _
  set M_δ : ℝ := max 1 (max (2 * M * ‖1 - rieszP R c₀ r₀‖) (BK0 * Rstar))
  refine ⟨θ₁, M_δ, hU_open, hres, hθ₁_gt, hθ₁_lt, le_max_left _ _, hsec_sub, fun z hz => ?_⟩
  have hnorm_pos : 0 < ‖z - (ω₁ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.1)
  by_cases hbig : Rstar ≤ ‖z - (ω₁ : ℂ)‖
  · obtain ⟨hz_ω, htri⟩ := hfar z hz hbig
    have hnorm_ω : 0 < ‖z - (ω : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ω.1)
    have hsub_le := norm_reducedResSub_le hS hr₀ hS_circ (hsec_sub hz)
    rw [reducedRes_eq_on_U hS hr₀ hS_circ (hS.sector_sub hz_ω)] at hsub_le
    calc ‖reducedResSub hS hr₀ hS_circ z‖
        ≤ ‖R z * (1 - rieszP R c₀ r₀)‖ := hsub_le
      _ ≤ ‖R z‖ * ‖1 - rieszP R c₀ r₀‖ := norm_mul_le _ _
      _ ≤ (M / ‖z - (ω : ℂ)‖) * ‖1 - rieszP R c₀ r₀‖ :=
          mul_le_mul_of_nonneg_right (hS.bound z hz_ω) (norm_nonneg _)
      _ = (2 * M * ‖1 - rieszP R c₀ r₀‖) / (2 * ‖z - (ω : ℂ)‖) := by
          field_simp [hnorm_ω.ne']
      _ ≤ (2 * M * ‖1 - rieszP R c₀ r₀‖) / ‖z - (ω₁ : ℂ)‖ := by
          gcongr
          exact mul_nonneg (mul_nonneg zero_le_two hS.M_pos.le) (norm_nonneg _)
      _ ≤ M_δ / ‖z - (ω₁ : ℂ)‖ := by
          gcongr
          exact (le_max_left _ _).trans (le_max_right _ _)
  · push Not at hbig
    have hzK : z ∈ K := by
      have hz_lin := (mem_sector_iff hθ₁_gt hθ₁_lt).mp hz
      rw [hslope₁] at hz_lin
      refine ⟨by simpa using hz_lin.2, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      exact hbig.le
    have h1 : ‖reducedResSub hS hr₀ hS_circ z‖ ≤ BK0 := (hBK z hzK).trans (le_max_left _ _)
    calc ‖reducedResSub hS hr₀ hS_circ z‖
        ≤ BK0 := h1
      _ = (BK0 * Rstar) / Rstar := by field_simp [hRstar.ne']
      _ ≤ (BK0 * Rstar) / ‖z - (ω₁ : ℂ)‖ := by gcongr
      _ ≤ M_δ / ‖z - (ω₁ : ℂ)‖ := by
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)

/-- The subspace semigroup `semigroup (reducedResSub ...) ω₁ θ₁ t` agrees with `semigroup R ω θ t`
on `ker Π` for every `t ≥ 0`. -/
theorem semigroup_subspace_eq (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ ω₁ θ₁ M₁ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hSQ : IsSectorial (rieszSubOp hS hr₀ hS_circ) (U ∪ ball c₀ r₀)
      (reducedResSub hS hr₀ hS_circ) ω₁ θ₁ M₁)
    {t : ℝ} (ht : 0 ≤ t) (y : rieszKer R c₀ r₀) :
    (semigroup (reducedResSub hS hr₀ hS_circ) ω₁ θ₁ t y : E) =
      semigroup R ω θ t (y : E) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [semigroup_zero]
  rw [semigroup_of_pos _ _ _ htpos, semigroup_of_pos _ _ _ htpos]
  set a_big : ℝ := max ω ω₁ + 1
  have ha_ω : ω < a_big := by linarith [le_max_left ω ω₁]
  have ha_ω₁ : ω₁ < a_big := by linarith [le_max_right ω ω₁]
  set α_use : ℝ := min (defaultSlope θ) (defaultSlope θ₁)
  have hα0 : 0 < α_use := lt_min (defaultSlope_pos hS.theta_gt hS.theta_lt)
    (defaultSlope_pos hSQ.theta_gt hSQ.theta_lt)
  have hα_θ : α_use ≤ sectorSlope θ :=
    (min_le_left _ _).trans (defaultSlope_le hS.theta_gt hS.theta_lt)
  have hα_θ₁ : α_use ≤ sectorSlope θ₁ :=
    (min_le_right _ _).trans (defaultSlope_le hSQ.theta_gt hSQ.theta_lt)
  rw [dunfordOp_eq_of_admissible hS (a₀ := ω + 1) (a₁ := a_big) (by linarith) ha_ω
      (defaultSlope_pos hS.theta_gt hS.theta_lt) (defaultSlope_le hS.theta_gt hS.theta_lt)
      hα0 hα_θ htpos,
    dunfordOp_eq_of_admissible hSQ (a₀ := ω₁ + 1) (a₁ := a_big) (by linarith) ha_ω₁
      (defaultSlope_pos hSQ.theta_gt hSQ.theta_lt) (defaultSlope_le hSQ.theta_gt hSQ.theta_lt)
      hα0 hα_θ₁ htpos]
  unfold dunfordOp
  simp only [smul_apply]
  rw [Submodule.coe_smul_of_tower]
  congr 1
  -- Commute evaluation at `y` (and coercion `ker Π → E`) with `sectorContourInt`
  let evE : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (y : E)
  let evQ : (rieszKer R c₀ r₀ →L[ℂ] rieszKer R c₀ r₀) →L[ℂ] E :=
    (rieszKer R c₀ r₀).subtypeL.comp (ContinuousLinearMap.apply ℂ (rieszKer R c₀ r₀) y)
  have hIU := integrableOn_dunford_rayUp hS ha_ω hα0 hα_θ htpos
  have hID := integrableOn_dunford_rayDn hS ha_ω hα0 hα_θ htpos
  have hQU := integrableOn_dunford_rayUp hSQ ha_ω₁ hα0 hα_θ₁ htpos
  have hQD := integrableOn_dunford_rayDn hSQ ha_ω₁ hα0 hα_θ₁ htpos
  have hevE := sectorContourInt_clm_comp evE (v := (a_big : ℂ)) (α := α_use)
    (f := fun z => Complex.exp ((t : ℂ) * z) • R z) hIU hID
  have hevQ := sectorContourInt_clm_comp evQ (v := (a_big : ℂ)) (α := α_use)
    (f := fun z => Complex.exp ((t : ℂ) * z) • reducedResSub hS hr₀ hS_circ z) hQU hQD
  change evQ (sectorContourInt (a_big : ℂ) α_use
      (fun z => Complex.exp ((t : ℂ) * z) • reducedResSub hS hr₀ hS_circ z)) =
    evE (sectorContourInt (a_big : ℂ) α_use (fun z => Complex.exp ((t : ℂ) * z) • R z))
  rw [hevQ, hevE]
  unfold sectorContourInt
  refine congrArg₂ (· - ·) ?_ ?_
  · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hzU : (a_big : ℂ) + (u : ℂ) * rayUp α_use ∈ U := by
      simpa [rayUp] using hS.rayPoint_mem_U ha_ω hα_θ hu.out.le (σ := 1) (by simp)
    dsimp only [evQ, evE, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.apply_apply]
    simp only [smul_apply, Submodule.coe_smul_of_tower, map_smul, Submodule.subtypeL_apply]
    rw [coe_reducedResSub_apply hS hr₀ hS_circ (Or.inl hzU) y,
      reducedRes_eq_on_U hS hr₀ hS_circ hzU, mul_apply_eq_comp, one_sub_rieszP_apply_ker y]
  · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hzU : (a_big : ℂ) + (u : ℂ) * rayDn α_use ∈ U := by
      simpa [rayDn, sub_eq_add_neg] using hS.rayPoint_mem_U ha_ω hα_θ hu.out.le (σ := -1) (by simp)
    dsimp only [evQ, evE, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.apply_apply]
    simp only [smul_apply, Submodule.coe_smul_of_tower, map_smul, Submodule.subtypeL_apply]
    rw [coe_reducedResSub_apply hS hr₀ hS_circ (Or.inl hzU) y,
      reducedRes_eq_on_U hS hr₀ hS_circ hzU, mul_apply_eq_comp, one_sub_rieszP_apply_ker y]

/-- **M3 (Growth bound = spectral bound on the Riesz spectral subspace, `paper.txt` `uc8:laplace`)**:
if `Π = rieszP R c₀ r₀` and the spectrum outside `C(c₀, r₀)` lies in `Re z ≤ -c`, then for every
`δ > 0` there exists `C > 0` such that `‖S t * (1 - Π)‖ ≤ C e^{-(c - δ) t}` for all `t ≥ 0`. -/
theorem norm_semigroup_comp_one_sub_rieszP_le (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c δ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖semigroup R ω θ t * (1 - rieszP R c₀ r₀)‖ ≤ C * Real.exp (-(c - δ) * t) := by
  obtain ⟨θ₁, M_δ, hSQ⟩ := sectorial_subspace hS hr₀ hS_circ hspec hδ
  set C : ℝ := semigroupBound θ₁ M_δ * (‖1 - rieszP R c₀ r₀‖ + 1)
  have hC : 0 < C := mul_pos (semigroupBound_pos θ₁ M_δ) (by positivity)
  refine ⟨C, hC, fun t ht => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let y : rieszKer R c₀ r₀ := ⟨(1 - rieszP R c₀ r₀) x, one_sub_rieszP_mem_ker hS hr₀ hS_circ x⟩
  have heq : (semigroup R ω θ t * (1 - rieszP R c₀ r₀)) x =
      (semigroup (reducedResSub hS hr₀ hS_circ) (-c + δ) θ₁ t y : E) :=
    (semigroup_subspace_eq hS hr₀ hS_circ hSQ ht y).symm
  rw [heq]
  have hnorm : ‖(semigroup (reducedResSub hS hr₀ hS_circ) (-c + δ) θ₁ t y : E)‖ ≤
      semigroupBound θ₁ M_δ * Real.exp ((-c + δ) * t) * ‖(1 - rieszP R c₀ r₀) x‖ := by
    change ‖semigroup (reducedResSub hS hr₀ hS_circ) (-c + δ) θ₁ t y‖ ≤ _
    exact ((semigroup (reducedResSub hS hr₀ hS_circ) (-c + δ) θ₁ t).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (norm_semigroup_le hSQ ht) (norm_nonneg _))
  have hQx : ‖(1 - rieszP R c₀ r₀) x‖ ≤ (‖1 - rieszP R c₀ r₀‖ + 1) * ‖x‖ := by
    calc ‖(1 - rieszP R c₀ r₀) x‖ ≤ ‖1 - rieszP R c₀ r₀‖ * ‖x‖ := (1 - rieszP R c₀ r₀).le_opNorm x
      _ ≤ (‖1 - rieszP R c₀ r₀‖ + 1) * ‖x‖ := by gcongr; linarith
  have hexp : (-c + δ) * t = -(c - δ) * t := by ring
  calc ‖(semigroup (reducedResSub hS hr₀ hS_circ) (-c + δ) θ₁ t y : E)‖
      ≤ semigroupBound θ₁ M_δ * Real.exp ((-c + δ) * t) *
          ((‖1 - rieszP R c₀ r₀‖ + 1) * ‖x‖) :=
        hnorm.trans (mul_le_mul_of_nonneg_left hQx
          (mul_nonneg (semigroupBound_pos θ₁ M_δ).le (Real.exp_pos _).le))
    _ = C * Real.exp (-(c - δ) * t) * ‖x‖ := by simp only [C, hexp]; ring

/-- **M3 (Integrability of the extended Laplace integrand on `ran (1 - Π)`)** for every complex
`z` with `Re z > -c`. -/
theorem integrableOn_laplace_subspace (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    {z : ℂ} (hz : -c < z.re) (x : E) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) •
      semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) (Ioi 0) := by
  set δ : ℝ := (z.re + c) / 2
  have hδ : 0 < δ := by show 0 < (z.re + c) / 2; linarith
  obtain ⟨C, hC, hbound⟩ := norm_semigroup_comp_one_sub_rieszP_le hS hr₀ hS_circ hspec hδ
  have hdom : IntegrableOn (fun t : ℝ => (C * ‖x‖) * Real.exp (-δ * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) •
        semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) (Ioi 0) := by
      have h1 : ContinuousOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ)))) (Ioi 0) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) (Ioi 0) :=
        fun t ht => ((ContinuousLinearMap.apply ℂ E _).continuous.continuousAt.comp
          (semigroup_hasDerivAt hS ht).continuousAt).continuousWithinAt
      exact h1.smul h2
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Complex.norm_exp]
    have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
    rw [hre]
    have hSt : ‖semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)‖ ≤
        C * Real.exp (-(c - δ) * t) * ‖x‖ := by
      change ‖(semigroup R ω θ t * (1 - rieszP R c₀ r₀)) x‖ ≤ _
      exact ((semigroup R ω θ t * (1 - rieszP R c₀ r₀)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hbound t ht.out.le) (norm_nonneg x))
    calc Real.exp (-(z.re * t)) * ‖semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)‖
        ≤ Real.exp (-(z.re * t)) * (C * Real.exp (-(c - δ) * t) * ‖x‖) := by gcongr
      _ = (C * ‖x‖) * (Real.exp (-(z.re * t)) * Real.exp (-(c - δ) * t)) := by ring
      _ = (C * ‖x‖) * Real.exp (-δ * t) := by
          rw [← Real.exp_add]; congr 2; simp only [δ]; ring

/-- **M3 (Extended complex Laplace transform identity on `ran (1 - Π)`, `uc8:laplaceformula`)**:
for every `z ∈ ℂ` with `Re z > -c` and every `x : E`,
`∫ t in Ioi 0, Complex.exp (-(z * t)) • S t ((1 - Π) x) = reducedRes R c₀ r₀ z x`. -/
theorem laplace_subspace_complex (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    {z : ℂ} (hz : -c < z.re) (x : E) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
      semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) = reducedRes R c₀ r₀ z x := by
  set δ : ℝ := (z.re + c) / 2
  have hδ : 0 < δ := by show 0 < (z.re + c) / 2; linarith
  set ω₁ : ℝ := -c + δ
  obtain ⟨θ₁, M_δ, hSQ⟩ := sectorial_subspace hS hr₀ hS_circ hspec hδ
  have hz_UQ : z ∈ U ∪ ball c₀ r₀ := by
    rcases lt_trichotomy (dist z c₀) r₀ with hlt | heq | hgt
    · exact Or.inr (mem_ball.mpr hlt)
    · exact Or.inl (hS_circ (mem_sphere.mpr heq))
    · exact Or.inl (hspec z hz hgt)
  let y : rieszKer R c₀ r₀ := ⟨(1 - rieszP R c₀ r₀) x, one_sub_rieszP_mem_ker hS hr₀ hS_circ x⟩
  let u : rieszSubDom D R c₀ r₀ :=
    ⟨reducedResSub hS hr₀ hS_circ z y, hSQ.resolvent.mem z hz_UQ y⟩
  have hright : z • (u : rieszKer R c₀ r₀) - rieszSubOp hS hr₀ hS_circ u = y :=
    hSQ.resolvent.right z hz_UQ y
  let SQ := semigroup (reducedResSub hS hr₀ hS_circ) ω₁ θ₁
  let g : ℝ → rieszKer R c₀ r₀ := fun t => Complex.exp (-(z * (t : ℂ))) • SQ t (u : rieszKer R c₀ r₀)
  have hg_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt g (-(Complex.exp (-(z * (t : ℂ))) • SQ t y)) t := by
    intro t ht
    have h1 : HasDerivAt (fun τ : ℝ => Complex.exp (-(z * (τ : ℂ))))
        ((-z) * Complex.exp (-(z * (t : ℂ)))) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -(z * (τ : ℂ))) (-z) t := by
        have h0 := (hasDerivAt_id' t).ofReal_comp.const_mul (-z)
        refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun τ => by ring)).congr_deriv
          (by simp)
      simpa [mul_comm] using hlin.cexp
    have h2 : HasDerivAt (fun τ : ℝ => SQ τ (u : rieszKer R c₀ r₀))
        (SQ t (rieszSubOp hS hr₀ hS_circ u)) t := semigroup_hasDerivAt_apply hSQ ht u
    refine (h1.smul h2).congr_deriv ?_
    have hTu : rieszSubOp hS hr₀ hS_circ u = z • (u : rieszKer R c₀ r₀) - y := by
      linear_combination (norm := module) (-1 : ℂ) • hright
    rw [hTu, map_sub, map_smul, smul_sub, smul_smul, neg_mul, neg_smul,
      mul_comm (Complex.exp (-(z * (t : ℂ)))) z]
    abel
  have hint_Q : IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • SQ t y) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => (semigroupBound θ₁ M_δ * ‖y‖) * Real.exp (-δ * t))
        (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    refine hdom.mono' ?_ ?_
    · have h1 : ContinuousOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ)))) (Ioi 0) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => SQ t y) (Ioi 0) :=
        fun t ht => ((ContinuousLinearMap.apply ℂ (rieszKer R c₀ r₀) y).continuous.continuousAt.comp
          (semigroup_hasDerivAt hSQ ht).continuousAt).continuousWithinAt
      exact (h1.smul h2).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Complex.norm_exp]
      have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
      rw [hre]
      have h1 := ((SQ t).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (norm_semigroup_le hSQ ht.out.le) (norm_nonneg y))
      calc Real.exp (-(z.re * t)) * ‖SQ t y‖
          ≤ Real.exp (-(z.re * t)) * (semigroupBound θ₁ M_δ * Real.exp (ω₁ * t) * ‖y‖) := by gcongr
        _ = (semigroupBound θ₁ M_δ * ‖y‖) * (Real.exp (-(z.re * t)) * Real.exp (ω₁ * t)) := by ring
        _ = (semigroupBound θ₁ M_δ * ‖y‖) * Real.exp (-δ * t) := by
            rw [← Real.exp_add]; congr 2; simp only [ω₁, δ]; ring
  have htail : ∀ a : ℝ, 0 < a →
      (∫ t in Ioi a, Complex.exp (-(z * (t : ℂ))) • SQ t y) = g a := by
    intro a ha
    have hg_top : Tendsto g atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ => (semigroupBound θ₁ M_δ * ‖(u : rieszKer R c₀ r₀)‖) *
          Real.exp (-δ * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul
          (semigroupBound θ₁ M_δ * ‖(u : rieszKer R c₀ r₀)‖)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [g]
      rw [norm_smul, Complex.norm_exp]
      have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
      rw [hre]
      have h1 := ((SQ t).le_opNorm (u : rieszKer R c₀ r₀)).trans
        (mul_le_mul_of_nonneg_right (norm_semigroup_le hSQ ht) (norm_nonneg _))
      calc Real.exp (-(z.re * t)) * ‖SQ t (u : rieszKer R c₀ r₀)‖
          ≤ Real.exp (-(z.re * t)) * (semigroupBound θ₁ M_δ * Real.exp (ω₁ * t) *
              ‖(u : rieszKer R c₀ r₀)‖) := by gcongr
        _ = (semigroupBound θ₁ M_δ * ‖(u : rieszKer R c₀ r₀)‖) *
              (Real.exp (-(z.re * t)) * Real.exp (ω₁ * t)) := by ring
        _ = (semigroupBound θ₁ M_δ * ‖(u : rieszKer R c₀ r₀)‖) * Real.exp (-δ * t) := by
            rw [← Real.exp_add]; congr 2; simp only [ω₁, δ]; ring
    have hftc : ∀ b : ℝ, a ≤ b →
        (∫ t in a..b, Complex.exp (-(z * (t : ℂ))) • SQ t y) = g a - g b := by
      intro b hab
      have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := a) (b := b) (f := g)
        (f' := fun t => -(Complex.exp (-(z * (t : ℂ))) • SQ t y))
        (fun t ht => by
          rw [uIcc_of_le hab] at ht
          exact hg_deriv t (lt_of_lt_of_le ha ht.1))
        ((hint_Q.mono_set (by
          rw [uIcc_of_le hab]
          exact fun t ht => lt_of_lt_of_le ha ht.1)).intervalIntegrable.neg)
      rw [intervalIntegral.integral_neg] at hneg
      linear_combination (norm := module) (-1 : ℝ) • hneg
    have hlim_int : Tendsto (fun b : ℝ => ∫ t in a..b, Complex.exp (-(z * (t : ℂ))) • SQ t y)
        atTop (𝓝 (∫ t in Ioi a, Complex.exp (-(z * (t : ℂ))) • SQ t y)) :=
      intervalIntegral_tendsto_integral_Ioi a (hint_Q.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hlim_g : Tendsto (fun b : ℝ => g a - g b) atTop (𝓝 (g a)) := by
      simpa using tendsto_const_nhds.sub hg_top
    refine tendsto_nhds_unique hlim_int (hlim_g.congr' ?_)
    filter_upwards [eventually_ge_atTop a] with b hab
    exact (hftc b hab).symm
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 (u : rieszKer R c₀ r₀)) := by
    have h1 : Tendsto (fun a : ℝ => Complex.exp (-(z * (a : ℂ)))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun a : ℝ => Complex.exp (-(z * (a : ℂ)))) :=
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt.tendsto
    have h2 : Tendsto (fun a : ℝ => SQ a (u : rieszKer R c₀ r₀)) (𝓝[>] 0)
        (𝓝 (u : rieszKer R c₀ r₀)) :=
      semigroup_tendsto_zero_dom hSQ u
    simpa [g] using h1.smul h2
  have hint_zero : Tendsto (fun a : ℝ => ∫ t in Ioi a, Complex.exp (-(z * (t : ℂ))) • SQ t y)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • SQ t y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set K : ℝ := semigroupBound θ₁ M_δ * ‖y‖
    have hlim0 : Tendsto (fun a : ℝ => K * a) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.const_mul K
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hsplit : (∫ t in Ioi a, Complex.exp (-(z * (t : ℂ))) • SQ t y) -
        (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • SQ t y) =
        -(∫ t in Ioc (0 : ℝ) a, Complex.exp (-(z * (t : ℂ))) • SQ t y) := by
      have h := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_Q.mono_set Ioc_subset_Ioi_self) (hint_Q.mono_set (Ioi_subset_Ioi ha.out.le))
      rw [Ioc_union_Ioi_eq_Ioi ha.out.le] at h
      linear_combination (norm := module) (-1 : ℝ) • h
    rw [Real.norm_of_nonneg (norm_nonneg _), hsplit, norm_neg,
      ← intervalIntegral.integral_of_le ha.out.le]
    calc ‖∫ t in (0 : ℝ)..a, Complex.exp (-(z * (t : ℂ))) • SQ t y‖
        ≤ K * |a - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
          rw [uIoc_of_le ha.out.le] at ht
          rw [norm_smul, Complex.norm_exp]
          have hre : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
          rw [hre]
          have h1 := ((SQ t).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right (norm_semigroup_le hSQ ht.1.le) (norm_nonneg y))
          have hexp_le : Real.exp (-(z.re * t)) * Real.exp (ω₁ * t) ≤ 1 := by
            rw [← Real.exp_add]
            exact Real.exp_le_one_iff.mpr (by simp only [ω₁, δ]; nlinarith [ht.1])
          calc Real.exp (-(z.re * t)) * ‖SQ t y‖
              ≤ Real.exp (-(z.re * t)) * (semigroupBound θ₁ M_δ * Real.exp (ω₁ * t) * ‖y‖) := by
                gcongr
            _ = K * (Real.exp (-(z.re * t)) * Real.exp (ω₁ * t)) := by simp only [K]; ring
            _ ≤ K * 1 := by
                have hK0 : 0 ≤ K := mul_nonneg (semigroupBound_pos θ₁ M_δ).le (norm_nonneg y)
                gcongr
            _ = K := mul_one _
      _ = K * a := by rw [sub_zero, abs_of_pos ha.out]
  have hQ_eq : (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • SQ t y) =
      (u : rieszKer R c₀ r₀) :=
    tendsto_nhds_unique (hint_zero.congr' (by
      filter_upwards [self_mem_nhdsWithin] with a ha; exact htail a ha)) hg_zero
  -- Push the equality from `ker Π` to `E`
  have hpush := congrArg (fun v : rieszKer R c₀ r₀ => (v : E)) hQ_eq
  have hcomm := ((rieszKer R c₀ r₀).subtypeL.restrictScalars ℝ).integral_comp_comm hint_Q
  have hpush' : (∫ t in Ioi (0 : ℝ),
      ((rieszKer R c₀ r₀).subtypeL.restrictScalars ℝ) (Complex.exp (-(z * (t : ℂ))) • SQ t y)) =
      ((u : rieszKer R c₀ r₀) : E) := by
    rw [hcomm]; exact hpush
  have hsub_u : ((u : rieszKer R c₀ r₀) : E) = reducedRes R c₀ r₀ z x := by
    change (reducedResSub hS hr₀ hS_circ z y : E) = _
    rw [coe_reducedResSub_apply hS hr₀ hS_circ hz_UQ y]
    have h0 := congrArg (fun L : E →L[ℂ] E => L x) (reducedRes_mul_rieszP hS hr₀ hS_circ hz_UQ)
    simp only [mul_apply_eq_comp, ContinuousLinearMap.zero_apply] at h0
    simp only [y, sub_apply, one_apply_eq_self, map_sub, h0, sub_zero]
  rw [← hsub_u, ← hpush']
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change _ = ((Complex.exp (-(z * (t : ℂ))) • SQ t y : rieszKer R c₀ r₀) : E)
  rw [Submodule.coe_smul_of_tower, semigroup_subspace_eq hS hr₀ hS_circ hSQ ht.out.le y]

/-- **M3 (Extended Laplace transform on `ran (1 - Π)` at points of `U`)**: for every `z ∈ U`
with `Re z > -c`, `∫₀^∞ e^{-zt} S t ((1 - Π) x) dt = R z ((1 - Π) x)`. -/
theorem laplace_subspace_complex_on_U (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    {z : ℂ} (hz : -c < z.re) (hzU : z ∈ U) (x : E) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
      semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) = R z ((1 - rieszP R c₀ r₀) x) := by
  rw [laplace_subspace_complex hS hr₀ hS_circ hspec hz x,
    reducedRes_eq_on_U hS hr₀ hS_circ hzU, mul_apply_eq_comp]

/-- **M3 (Real-parameter extended Laplace transform on `ran (1 - Π)`)**: for every real
`lam > -c` (even if `lam` lies inside the Riesz disc `ball c₀ r₀`),
`∫₀^∞ e^{-lam t} S t ((1 - Π) x) dt = reducedRes R c₀ r₀ lam x`. -/
theorem laplace_subspace_real (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c lam : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    (hlam : -c < lam) (x : E) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) •
      semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) = reducedRes R c₀ r₀ (lam : ℂ) x := by
  have hC := laplace_subspace_complex hS hr₀ hS_circ hspec (z := (lam : ℂ)) (by simpa using hlam) x
  rw [← hC]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hexp : Complex.exp (-((lam : ℂ) * (t : ℂ))) = ((Real.exp (-(lam * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [hexp, Complex.coe_smul]

/-- **M3 (Real Laplace integrability on `ran (1 - Π)`)** for all real `lam > -c`. -/
theorem integrableOn_laplace_subspace_real (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c lam : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    (hlam : -c < lam) (x : E) :
    IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) •
      semigroup R ω θ t ((1 - rieszP R c₀ r₀) x)) (Ioi 0) := by
  have hC := integrableOn_laplace_subspace hS hr₀ hS_circ hspec (z := (lam : ℂ))
    (by simpa using hlam) x
  refine hC.congr (ae_of_all _ fun t => ?_)
  have hexp : Complex.exp (-((lam : ℂ) * (t : ℂ))) = ((Real.exp (-(lam * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  beta_reduce
  rw [hexp, Complex.coe_smul]

/-- **M3 (Concrete coupled operator spectral subspace theorem)**: for `coupledLin` with its global
resolvent `R` on `nonEig (coupledLin ...)`, if `sphere c₀ r₀` is eigenvalue-free and every
eigenvalue outside `closedBall c₀ r₀` satisfies `lam.re ≤ -c`, then `S t` commutes with
`Π = rieszP R c₀ r₀`, `‖S t * (1 - Π)‖ ≤ C_δ e^{-(c - δ) t}` for every `δ > 0`, and the Laplace
transform on `ran (1 - Π)` extends to all `z ∈ ℂ` with `Re z > -c`. -/
theorem coupledLin_spectral_subspace {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult)
    {R : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀)
    (hS_circ : sphere c₀ r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (heig : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (lam : ℂ),
      (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
      coupledOp ha hν1 hν2 Vm β γ ρ u = lam • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      r₀ < dist lam c₀ → lam.re ≤ -c) :
    let S := semigroup R (coupledShift a Vm β γ ρ) (3 * π / 4)
    let Pr := rieszP R c₀ r₀
    (∀ t : ℝ, 0 ≤ t → S t * Pr = Pr * S t) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖S t * (1 - Pr)‖ ≤ C * Real.exp (-(c - δ) * t)) ∧
    (∀ z : ℂ, -c < z.re → ∀ x,
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S t ((1 - Pr) x)) =
        reducedRes R c₀ r₀ z x) ∧
    (∀ z : ℂ, -c < z.re → z ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) → ∀ x,
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S t ((1 - Pr) x)) =
        R z ((1 - Pr) x)) := by
  have hS := coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR
  have hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ →
      z ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) := by
    intro z hz hdist u hu
    by_contra hu0
    have hle := heig u z hu0 hu hdist
    linarith
  exact ⟨fun _ ht => semigroup_comm_rieszP hS hr₀ hS_circ ht,
    fun _ hδ => norm_semigroup_comp_one_sub_rieszP_le hS hr₀ hS_circ hspec hδ,
    fun _ hz x => laplace_subspace_complex hS hr₀ hS_circ hspec hz x,
    fun _ hz hzU x => laplace_subspace_complex_on_U hS hr₀ hS_circ hspec hz hzU x⟩

end SpectralSubspaceM3

/-! ## 5. M4 — Discharging `SemigroupVOC`, `FrozenEvolution`, `𝒜`, and `frozenB` -/

section DischargeInterfacesM4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- **M4 (`SemigroupVOC.semigroup_eigen` for a sectorial semigroup)**: if `T u = μ u` (`μ : ℝ`),
then `S t u = e^{μt} u` for all `t ≥ 0`. -/
theorem semigroup_eigen_of_sectorial (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E))
    (u : D) {μ t : ℝ} (ht : 0 ≤ t) (hu : T u = (μ : ℂ) • (u : E)) :
    semigroup R ω θ t (u : E) = Real.exp (μ * t) • (u : E) := by
  let Sℝ : ℝ → E →L[ℝ] E := fun τ => (semigroup R ω θ τ).restrictScalars ℝ
  have hT0 : Sℝ 0 = ContinuousLinearMap.id ℝ E := by ext x; simp [Sℝ, semigroup_zero]
  have hcont : ContinuousOn (fun σ => Sℝ σ (u : E)) (Icc 0 t) :=
    (semigroup_continuousOn hS hD (u : E)).mono Icc_subset_Ici_self
  have hgen : ∀ σ ∈ Ioo 0 t, HasDerivAt (fun σ => Sℝ σ (u : E)) (μ • Sℝ σ (u : E)) σ := by
    intro σ hσ
    have hd := semigroup_hasDerivAt_apply hS hσ.1 u
    rw [hu, map_smul, Complex.coe_smul] at hd
    exact hd
  exact ThermoBlowup.semigroup_eigen ht hT0 hcont hgen

/-- **M4 (`SemigroupVOC.voc_stable` for a sectorial semigroup)** with an arbitrary bounded
operator `Pm : E →L[ℂ] E` preserving `D` and commuting with `T` along the trajectory `x`. -/
theorem voc_stable_of_sectorial (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E))
    (Pm : E →L[ℂ] E) {x F : ℝ → E} {s₀ s : ℝ} (hss : s₀ ≤ s)
    (hxD : ∀ t ∈ Icc s₀ s, x t ∈ D)
    (hPmD : ∀ t ∈ Icc s₀ s, Pm (x t) ∈ D)
    (hx : ∀ t (ht : t ∈ Icc s₀ s), HasDerivAt x (T ⟨x t, hxD t ht⟩ + F t) t)
    (hcomm : ∀ t (ht : t ∈ Icc s₀ s), Pm (T ⟨x t, hxD t ht⟩) = T ⟨Pm (x t), hPmD t ht⟩)
    (hF : ContinuousOn F (Icc s₀ s)) :
    Pm (x s) = semigroup R ω θ (s - s₀) (Pm (x s₀)) +
      ∫ t in s₀..s, semigroup R ω θ (s - t) (Pm (F t)) := by
  classical
  let Sℝ : ℝ → E →L[ℝ] E := fun τ => (semigroup R ω θ τ).restrictScalars ℝ
  let B : E → E := fun y => if hy : y ∈ D then T ⟨y, hy⟩ else 0
  set K : ℝ := semigroupBound θ M * Real.exp (max (ω * (s - s₀)) 0)
  have hT0 : Sℝ 0 = ContinuousLinearMap.id ℝ E := by ext y; simp [Sℝ, semigroup_zero]
  have hM : ∀ τ ∈ Icc (0 : ℝ) (s - s₀), ‖Sℝ τ‖ ≤ K := by
    intro τ hτ
    dsimp only [Sℝ]
    rw [ContinuousLinearMap.norm_restrictScalars]
    refine (norm_semigroup_le hS hτ.1).trans ?_
    have hC := (semigroupBound_pos θ M).le
    dsimp only [K]
    gcongr
    rcases le_or_gt 0 ω with hω0 | hω0
    · exact (mul_le_mul_of_nonneg_left hτ.2 hω0).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hω0.le hτ.1).trans (le_max_right _ _)
  have hstrong : ∀ y : E, ContinuousOn (fun τ => Sℝ τ y) (Icc 0 (s - s₀)) := fun y =>
    (semigroup_continuousOn hS hD y).mono Icc_subset_Ici_self
  have hgen : ∀ t ∈ Ioo s₀ s,
      HasDerivAt (fun τ => Sℝ τ (Pm (x t))) (Sℝ (s - t) (B (Pm (x t)))) (s - t) := by
    intro t ht
    have htIcc := Ioo_subset_Icc_self ht
    have hB : B (Pm (x t)) = T ⟨Pm (x t), hPmD t htIcc⟩ := by simp [B, hPmD t htIcc]
    rw [hB]
    exact semigroup_hasDerivAt_apply hS (sub_pos.mpr ht.2) ⟨Pm (x t), hPmD t htIcc⟩
  have hxB : ∀ t ∈ Icc s₀ s, HasDerivAt x (B (x t) + F t) t := by
    intro t ht
    have hB : B (x t) = T ⟨x t, hxD t ht⟩ := by simp [B, hxD t ht]
    rw [hB]; exact hx t ht
  have hcommB : ∀ t ∈ Icc s₀ s, (Pm.restrictScalars ℝ) (B (x t)) = B ((Pm.restrictScalars ℝ) (x t)) := by
    intro t ht
    have hB1 : B (x t) = T ⟨x t, hxD t ht⟩ := by simp [B, hxD t ht]
    have hB2 : B (Pm (x t)) = T ⟨Pm (x t), hPmD t ht⟩ := by simp [B, hPmD t ht]
    change Pm (B (x t)) = B (Pm (x t))
    rw [hB1, hB2]
    exact hcomm t ht
  exact ThermoBlowup.voc_stable (Pm := Pm.restrictScalars ℝ) hss hT0 hM hstrong hgen hxB hcommB hF

/-- **M4 (`SemigroupVOC.voc_stable` for a Riesz spectral projection `Pm = 1 - rieszP R c₀ r₀`)**:
both `Pm (x t) ∈ D` and `Pm (T (x t)) = T (Pm (x t))` are discharged automatically from `x t ∈ D`
via `RieszProj.rieszP_T_comm`. -/
theorem voc_stable_of_riesz (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E))
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    {x F : ℝ → E} {s₀ s : ℝ} (hss : s₀ ≤ s)
    (hxD : ∀ t ∈ Icc s₀ s, x t ∈ D)
    (hx : ∀ t (ht : t ∈ Icc s₀ s), HasDerivAt x (T ⟨x t, hxD t ht⟩ + F t) t)
    (hF : ContinuousOn F (Icc s₀ s)) :
    (1 - rieszP R c₀ r₀) (x s) =
      semigroup R ω θ (s - s₀) ((1 - rieszP R c₀ r₀) (x s₀)) +
        ∫ t in s₀..s, semigroup R ω θ (s - t) ((1 - rieszP R c₀ r₀) (F t)) := by
  have hRc := hS.continuousOn.mono hS_circ
  have hPmD : ∀ t ∈ Icc s₀ s, (1 - rieszP R c₀ r₀) (x t) ∈ D := fun t ht => by
    obtain ⟨hPD, _⟩ := rieszP_T_comm hS.resolvent hr₀.le hS_circ hRc ⟨x t, hxD t ht⟩
    simpa only [sub_apply, one_apply_eq_self] using D.sub_mem (hxD t ht) hPD
  have hcomm : ∀ t (ht : t ∈ Icc s₀ s),
      (1 - rieszP R c₀ r₀) (T ⟨x t, hxD t ht⟩) =
        T ⟨(1 - rieszP R c₀ r₀) (x t), hPmD t ht⟩ := by
    intro t ht
    obtain ⟨hPD, hPT⟩ := rieszP_T_comm hS.resolvent hr₀.le hS_circ hRc ⟨x t, hxD t ht⟩
    have heq : (⟨(1 - rieszP R c₀ r₀) (x t), hPmD t ht⟩ : D) =
        ⟨x t, hxD t ht⟩ - ⟨rieszP R c₀ r₀ (x t), hPD⟩ := by
      ext; simp [sub_apply]
    rw [heq, map_sub, hPT]
    simp [sub_apply]
  exact voc_stable_of_sectorial hS hD (1 - rieszP R c₀ r₀) hss hxD hPmD hx hcomm hF

/-- **M4 (`SemigroupVOC.representation_full`, Proposition `fimiv7:representation`, equation
`fimiv7:split`)**: discharges the full endpoint-map representation for any densely defined
sectorial generator `T`, finite family of eigenvectors `Φ j ∈ D` with real eigenvalues `lam j`,
and left eigenrows `Ψ j` along `x`. -/
theorem representation_full_of_sectorial (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E))
    {ι : Type*} [Fintype ι] {Φ : ι → D} {Ψ : ι → E →L[ℝ] ℝ} {lam : ι → ℝ}
    {x F : ℝ → E} {s₀ s S : ℝ} (hs₀ : s₀ ≤ s) (hsS : s ≤ S)
    (hΦ : ∀ j, T (Φ j) = (lam j : ℂ) • (Φ j : E))
    (hxD : ∀ t ∈ Icc s₀ S, x t ∈ D)
    (hx : ∀ t (ht : t ∈ Icc s₀ S), HasDerivAt x (T ⟨x t, hxD t ht⟩ + F t) t)
    (hΨ : ∀ j, ∀ t (ht : t ∈ Icc s₀ S), Ψ j (T ⟨x t, hxD t ht⟩) = lam j * Ψ j (x t))
    (hF : ContinuousOn F (Icc s₀ S)) :
    x s = (semigroup R ω θ (s - s₀) (x s₀ - ∑ j, Ψ j (x s₀) • (Φ j : E)) +
        ∫ t in s₀..s, semigroup R ω θ (s - t) (F t - ∑ j, Ψ j (F t) • (Φ j : E))) +
      ∑ j, (Real.exp (-(lam j * (S - s))) * Ψ j (x S) -
        ∫ t in s..S, Real.exp (lam j * (s - t)) * Ψ j (F t)) • (Φ j : E) := by
  classical
  let Sℝ : ℝ → E →L[ℝ] E := fun τ => (semigroup R ω θ τ).restrictScalars ℝ
  let B : E → E := fun y => if hy : y ∈ D then T ⟨y, hy⟩ else 0
  let Pm : E →L[ℝ] E := ContinuousLinearMap.id ℝ E -
    ∑ j, (Ψ j).smulRight (Φ j : E)
  have hPm_apply : ∀ y : E, Pm y = y - ∑ j, Ψ j y • (Φ j : E) := fun y => by
    simp [Pm]
  set K : ℝ := semigroupBound θ M * Real.exp (max (ω * (s - s₀)) 0)
  have hT0 : Sℝ 0 = ContinuousLinearMap.id ℝ E := by ext y; simp [Sℝ, semigroup_zero]
  have hM : ∀ τ ∈ Icc (0 : ℝ) (s - s₀), ‖Sℝ τ‖ ≤ K := by
    intro τ hτ
    dsimp only [Sℝ]
    rw [ContinuousLinearMap.norm_restrictScalars]
    refine (norm_semigroup_le hS hτ.1).trans ?_
    have hC := (semigroupBound_pos θ M).le
    dsimp only [K]
    gcongr
    rcases le_or_gt 0 ω with hω0 | hω0
    · exact (mul_le_mul_of_nonneg_left hτ.2 hω0).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hω0.le hτ.1).trans (le_max_right _ _)
  have hstrong : ∀ y : E, ContinuousOn (fun τ => Sℝ τ y) (Icc 0 (s - s₀)) := fun y =>
    (semigroup_continuousOn hS hD y).mono Icc_subset_Ici_self
  have hIcc : Icc s₀ s ⊆ Icc s₀ S := Icc_subset_Icc le_rfl hsS
  have hPmD : ∀ t ∈ Icc s₀ S, x t - ∑ j, Ψ j (x t) • (Φ j : E) ∈ D := fun t ht => by
    refine D.sub_mem (hxD t ht) (D.sum_mem fun j _ => ?_)
    rw [← Complex.coe_smul]
    exact D.smul_mem ((Ψ j (x t) : ℝ) : ℂ) (Φ j).2
  have hT_Pm : ∀ t (ht : t ∈ Icc s₀ S),
      T ⟨x t - ∑ j, Ψ j (x t) • (Φ j : E), hPmD t ht⟩ =
        T ⟨x t, hxD t ht⟩ - ∑ j, Ψ j (T ⟨x t, hxD t ht⟩) • (Φ j : E) := by
    intro t ht
    have hsub : (⟨x t - ∑ j, Ψ j (x t) • (Φ j : E), hPmD t ht⟩ : D) =
        ⟨x t, hxD t ht⟩ - ∑ j, ((Ψ j (x t) : ℝ) : ℂ) • Φ j := by
      ext
      simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Submodule.coe_smul, Complex.coe_smul]
    rw [hsub, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hΦ j, smul_smul, hΨ j t ht]
    rw [← Complex.coe_smul]; congr 1; push_cast; ring
  have hgen : ∀ t ∈ Ioo s₀ s,
      HasDerivAt (fun τ => Sℝ τ (x t - ∑ j, Ψ j (x t) • (Φ j : E)))
        (Sℝ (s - t) (B (x t - ∑ j, Ψ j (x t) • (Φ j : E)))) (s - t) := by
    intro t ht
    have htS := hIcc (Ioo_subset_Icc_self ht)
    have hB : B (x t - ∑ j, Ψ j (x t) • (Φ j : E)) =
        T ⟨x t - ∑ j, Ψ j (x t) • (Φ j : E), hPmD t htS⟩ := by simp [B, hPmD t htS]
    rw [hB]
    exact semigroup_hasDerivAt_apply hS (sub_pos.mpr ht.2)
      ⟨x t - ∑ j, Ψ j (x t) • (Φ j : E), hPmD t htS⟩
  have hxB : ∀ t ∈ Icc s₀ S, HasDerivAt x (B (x t) + F t) t := fun t ht => by
    have hB : B (x t) = T ⟨x t, hxD t ht⟩ := by simp [B, hxD t ht]
    rw [hB]; exact hx t ht
  have hΨB : ∀ j, ∀ t ∈ Icc s₀ S, Ψ j (B (x t)) = lam j * Ψ j (x t) := fun j t ht => by
    have hB : B (x t) = T ⟨x t, hxD t ht⟩ := by simp [B, hxD t ht]
    rw [hB]; exact hΨ j t ht
  have hcommB : ∀ t ∈ Icc s₀ s,
      B (x t) - ∑ j, Ψ j (B (x t)) • (Φ j : E) = B (x t - ∑ j, Ψ j (x t) • (Φ j : E)) := by
    intro t ht
    have htS := hIcc ht
    have hB1 : B (x t) = T ⟨x t, hxD t htS⟩ := by simp [B, hxD t htS]
    have hB2 : B (x t - ∑ j, Ψ j (x t) • (Φ j : E)) =
        T ⟨x t - ∑ j, Ψ j (x t) • (Φ j : E), hPmD t htS⟩ := by simp [B, hPmD t htS]
    rw [hB1, hB2, hT_Pm t htS]
  exact ThermoBlowup.representation_full (Pm := Pm) hPm_apply hs₀ hsS hT0 hM hstrong hgen
    hxB hΨB hcommB hF

/-- **M4 (`FrozenEvolution.trick_semigroup`, Lemma `uc8:trick`) on the Riesz spectral subspace
for ALL real `lam > -c`** (including unstable eigenvalues inside `ball c₀ r₀`):
`S t ((1 - Π) r) = ∫₀^∞ e^{-lam σ} S (t + σ) ((1 - Π) (lam r - T r)) dσ`. -/
theorem trick_semigroup_of_riesz (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ c lam t : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    (hlam : -c < lam) (ht : 0 ≤ t) (r : D) :
    semigroup R ω θ t ((1 - rieszP R c₀ r₀) (r : E)) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) •
        semigroup R ω θ (t + σ) ((1 - rieszP R c₀ r₀) ((lam : ℂ) • (r : E) - T r)) := by
  set y : E := (lam : ℂ) • (r : E) - T r
  let Sℝ : ℝ → E →L[ℝ] E := fun τ => (semigroup R ω θ τ).restrictScalars ℝ
  let Pmℝ : E →L[ℝ] E := (1 - rieszP R c₀ r₀).restrictScalars ℝ
  have hsemi : ∀ σ : ℝ, 0 < σ → Sℝ (t + σ) = (Sℝ t).comp (Sℝ σ) := by
    intro σ hσ
    ext v
    change semigroup R ω θ (t + σ) v = (semigroup R ω θ t * semigroup R ω θ σ) v
    rw [semigroup_mul hS ht hσ.le]
  have hint : IntegrableOn (fun σ : ℝ => Real.exp (-(lam * σ)) • Sℝ σ (Pmℝ y)) (Ioi 0) :=
    integrableOn_laplace_subspace_real hS hr₀ hS_circ hspec hlam y
  have hres : Pmℝ (r : E) = ∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) • Sℝ σ (Pmℝ y) := by
    change (1 - rieszP R c₀ r₀) (r : E) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) • semigroup R ω θ σ ((1 - rieszP R c₀ r₀) y)
    rw [laplace_subspace_real hS hr₀ hS_circ hspec hlam y]
    -- Show `reducedRes R c₀ r₀ lam y = (1 - Π) r` using `reducedResSub_isResolventOn.left`
    have hlam_UQ : (lam : ℂ) ∈ U ∪ ball c₀ r₀ := by
      rcases lt_trichotomy (dist (lam : ℂ) c₀) r₀ with hlt | heq | hgt
      · exact Or.inr (mem_ball.mpr hlt)
      · exact Or.inl (hS_circ (mem_sphere.mpr heq))
      · exact Or.inl (hspec (lam : ℂ) (by simpa using hlam) hgt)
    have hRc := hS.continuousOn.mono hS_circ
    obtain ⟨hPD, hPT⟩ := rieszP_T_comm hS.resolvent hr₀.le hS_circ hRc r
    have hQrD : (1 - rieszP R c₀ r₀) (r : E) ∈ D := by
      simpa only [sub_apply, one_apply_eq_self] using D.sub_mem r.2 hPD
    let uQ : rieszSubDom D R c₀ r₀ :=
      ⟨⟨(1 - rieszP R c₀ r₀) (r : E), one_sub_rieszP_mem_ker hS hr₀ hS_circ (r : E)⟩, hQrD⟩
    have hT_uQ : (rieszSubOp hS hr₀ hS_circ uQ : E) = (1 - rieszP R c₀ r₀) (T r) := by
      have heq : (⟨(1 - rieszP R c₀ r₀) (r : E), hQrD⟩ : D) = r - ⟨rieszP R c₀ r₀ (r : E), hPD⟩ := by
        ext; simp [sub_apply]
      change T ⟨(1 - rieszP R c₀ r₀) (r : E), hQrD⟩ = _
      rw [heq, map_sub, hPT]
      simp [sub_apply]
    have hleft := (reducedResSub_isResolventOn hS hr₀ hS_circ).left (lam : ℂ) hlam_UQ uQ
    have hleft_E := congrArg (fun v : rieszKer R c₀ r₀ => (v : E)) hleft
    rw [coe_reducedResSub_apply hS hr₀ hS_circ hlam_UQ] at hleft_E
    have harg : (((lam : ℂ) • (uQ : rieszKer R c₀ r₀) - rieszSubOp hS hr₀ hS_circ uQ :
        rieszKer R c₀ r₀) : E) = (1 - rieszP R c₀ r₀) y := by
      change (lam : ℂ) • (1 - rieszP R c₀ r₀) (r : E) - (rieszSubOp hS hr₀ hS_circ uQ : E) = _
      rw [hT_uQ]
      simp only [y, map_sub, map_smul]
    rw [harg] at hleft_E
    have hQred : reducedRes R c₀ r₀ (lam : ℂ) ((1 - rieszP R c₀ r₀) y) =
        reducedRes R c₀ r₀ (lam : ℂ) y := by
      have h0 := congrArg (fun L : E →L[ℂ] E => L y) (reducedRes_mul_rieszP hS hr₀ hS_circ hlam_UQ)
      simp only [mul_apply_eq_comp, ContinuousLinearMap.zero_apply] at h0
      simp only [sub_apply, one_apply_eq_self, map_sub, h0, sub_zero]
    rw [hQred] at hleft_E
    exact hleft_E.symm
  exact ThermoBlowup.trick_semigroup hsemi hint hres

/-- **M4 (`SemigroupVOC.causal_A8_formula`, Proposition `ct17:causal` (iii), equation `ct17:A8`)**:
discharges the impulse decomposition directly from `trick_semigroup_of_riesz` and
`semigroup_eigen_of_sectorial`. -/
theorem causal_A8_of_riesz (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E))
    {c₀ : ℂ} {r₀ c a P j τ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    (h2a : -c < 2 * a) (haP : 0 < 2 * a + P) (hτ : 0 ≤ τ)
    {r w : D} {y₁ : E}
    (hy : ((2 * a : ℝ) : ℂ) • (r : E) - T r = y₁ + (j : ℂ) • (w : E))
    (hw_ker : rieszP R c₀ r₀ (w : E) = 0)
    (hw_eig : T w = ((-P : ℝ) : ℂ) • (w : E)) :
    semigroup R ω θ τ ((1 - rieszP R c₀ r₀) (r : E)) =
      (∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) •
        semigroup R ω θ (τ + σ) ((1 - rieszP R c₀ r₀) y₁)) +
      (j * (Real.exp (-(P * τ)) / (2 * a + P))) • (w : E) := by
  let Sℝ : ℝ → E →L[ℝ] E := fun t => (semigroup R ω θ t).restrictScalars ℝ
  let Pmℝ : E →L[ℝ] E := (1 - rieszP R c₀ r₀).restrictScalars ℝ
  have hrep : Sℝ τ (Pmℝ (r : E)) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • Sℝ (τ + σ) (Pmℝ (y₁ + j • (w : E))) := by
    have h := trick_semigroup_of_riesz hS hr₀ hS_circ hspec h2a hτ r
    rw [hy, Complex.coe_smul] at h
    exact h
  have hw : ∀ σ ∈ Ioi (0 : ℝ),
      Sℝ (τ + σ) (Pmℝ (w : E)) = Real.exp (-(P * (τ + σ))) • (w : E) := by
    intro σ hσ
    have hQw : (1 - rieszP R c₀ r₀) (w : E) = (w : E) := by
      simp [sub_apply, hw_ker]
    change semigroup R ω θ (τ + σ) ((1 - rieszP R c₀ r₀) (w : E)) = _
    rw [hQw, semigroup_eigen_of_sectorial hS hD w (by linarith [hσ.out]) hw_eig]
    congr 1; ring
  have hint₁ : IntegrableOn (fun σ : ℝ =>
      Real.exp (-(2 * a * σ)) • Sℝ (τ + σ) (Pmℝ y₁)) (Ioi 0) := by
    have hbase := integrableOn_laplace_subspace_real hS hr₀ hS_circ hspec h2a y₁
    have hcomp := ((semigroup R ω θ τ).restrictScalars ℝ).integrable_comp hbase
    refine hcomp.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    change ((semigroup R ω θ τ).restrictScalars ℝ)
        (Real.exp (-(2 * a * σ)) • semigroup R ω θ σ ((1 - rieszP R c₀ r₀) y₁)) =
      Real.exp (-(2 * a * σ)) • semigroup R ω θ (τ + σ) ((1 - rieszP R c₀ r₀) y₁)
    rw [((semigroup R ω θ τ).restrictScalars ℝ).map_smul]
    change Real.exp (-(2 * a * σ)) • (semigroup R ω θ τ * semigroup R ω θ σ)
        ((1 - rieszP R c₀ r₀) y₁) = _
    rw [semigroup_mul hS hτ hσ.out.le]
  exact ThermoBlowup.causal_A8_formula haP hrep hw hint₁

/-! ### Artificial operator `𝒜 = T(I - Π) - a Π` and augmented operator `frozenB` (`uc8:laplace`) -/

/-- Bounded finite-rank correction `-(T Π + a Π)` taking `T` to the artificial operator
`𝒜 = T(I - Π) - a Π` (`paper.txt` Lemma `uc8:laplace`, `AugmentedSpectral.lean`). -/
noncomputable def artificialPerturb (R : ℂ → E →L[ℂ] E) (c₀ : ℂ) (r₀ : ℝ) (a : ℂ) :
    E →L[ℂ] E :=
  -((2 * π * I : ℂ)⁻¹ • cInt R (fun z => z) c₀ r₀ + a • rieszP R c₀ r₀)

/-- The artificial operator `𝒜 u = T ((1 - Π) u) - a • Π u = T u - (T Π + a Π) u` on `D`. -/
noncomputable def artificialLin (T : D →ₗ[ℂ] E) (R : ℂ → E →L[ℂ] E) (c₀ : ℂ) (r₀ : ℝ) (a : ℂ) :
    D →ₗ[ℂ] E :=
  T + (artificialPerturb R c₀ r₀ a).toLinearMap.domRestrict D

lemma artificialLin_apply (hS : IsSectorial T U R ω θ M)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS_circ : sphere c₀ r₀ ⊆ U) (a : ℂ) (u : D) :
    ∃ hQ : (1 - rieszP R c₀ r₀) (u : E) ∈ D,
      artificialLin T R c₀ r₀ a u =
        T ⟨(1 - rieszP R c₀ r₀) (u : E), hQ⟩ - a • rieszP R c₀ r₀ (u : E) := by
  have hRc := hS.continuousOn.mono hS_circ
  obtain ⟨hPD, hPT⟩ := rieszP_mem_T hS.resolvent hr₀.le hS_circ hRc (u : E)
  have hQ : (1 - rieszP R c₀ r₀) (u : E) ∈ D := by
    simpa only [sub_apply, one_apply_eq_self] using D.sub_mem u.2 hPD
  refine ⟨hQ, ?_⟩
  have heq : (⟨(1 - rieszP R c₀ r₀) (u : E), hQ⟩ : D) = u - ⟨rieszP R c₀ r₀ (u : E), hPD⟩ := by
    ext; simp [sub_apply]
  rw [heq, map_sub, hPT]
  simp only [artificialLin, artificialPerturb, LinearMap.add_apply, LinearMap.domRestrict_apply,
    ContinuousLinearMap.coe_coe, neg_apply, add_apply, smul_apply]
  abel

/-- **M4 (Sectoriality of the artificial operator `𝒜 = T(I - Π) - a Π`)** via
`IsSectorial.add_bounded`. -/
theorem artificialLin_isSectorial (hS : IsSectorial T U R ω θ M) (c₀ : ℂ) (r₀ : ℝ) (a : ℂ) :
    let K := artificialPerturb R c₀ r₀ a
    IsSectorial (artificialLin T R c₀ r₀ a)
      {z ∈ U | ‖K * R z‖ < 1}
      (fun z => R z * Ring.inverse (1 - K * R z))
      (ω + 2 * M * (1 + sectorSlope θ) * ‖K‖ + 1) θ
      (2 * M * (2 + sectorSlope θ)) :=
  hS.add_bounded (artificialPerturb R c₀ r₀ a)

/-- The bounded rank-2 coupling `(w, κ) ↦ (κ • A F - (P * ℓ w) • F, P * ℓ w)` in the complex
augmented operator `frozenBComplex` on `E × ℂ`. -/
noncomputable def frozenBPerturb (A : D →ₗ[ℂ] E) (ℓ : E →L[ℂ] ℂ) (F : D) (P : ℂ) :
    E × ℂ →L[ℂ] E × ℂ :=
  (((ContinuousLinearMap.snd ℂ E ℂ).smulRight (A F)) -
      ((P • ℓ).comp (ContinuousLinearMap.fst ℂ E ℂ)).smulRight (F : E)).prod
    ((P • ℓ).comp (ContinuousLinearMap.fst ℂ E ℂ))

lemma frozenBPerturb_apply (A : D →ₗ[ℂ] E) (ℓ : E →L[ℂ] ℂ) (F : D) (P : ℂ) (x : E × ℂ) :
    frozenBPerturb A ℓ F P x = (x.2 • A F - (P * ℓ x.1) • (F : E), P * ℓ x.1) := by
  simp [frozenBPerturb]

/-- **The complex frozen augmented operator** `B(w, κ) = (A (w + κ • F) - (P * ℓ w) • F, P * ℓ w)`
on `D × ℂ` (`paper.txt` `fimiv7:Bs`, `FrozenEvolution.frozenB`), for any `F ∈ D`. -/
noncomputable def frozenBComplex (A : D →ₗ[ℂ] E) (ℓ : E →L[ℂ] ℂ) (F : D) (P : ℂ) :
    D.prod (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] E × ℂ :=
  diagLin A (0 : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] ℂ) +
    (frozenBPerturb A ℓ F P).toLinearMap.domRestrict (D.prod (⊤ : Submodule ℂ ℂ))

lemma frozenBComplex_apply (A : D →ₗ[ℂ] E) (ℓ : E →L[ℂ] ℂ) (F : D) (P : ℂ)
    (x : D.prod (⊤ : Submodule ℂ ℂ)) :
    frozenBComplex A ℓ F P x =
      (A (⟨(x : E × ℂ).1, (Submodule.mem_prod.mp x.2).1⟩ + (x : E × ℂ).2 • F) -
          (P * ℓ (x : E × ℂ).1) • (F : E),
        P * ℓ (x : E × ℂ).1) := by
  refine Prod.ext ?_ ?_
  · simp only [frozenBComplex, LinearMap.add_apply, diagLin, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, frozenBPerturb_apply,
      Prod.fst_add, map_add, map_smul]
    abel
  · simp only [frozenBComplex, LinearMap.add_apply, diagLin, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      frozenBPerturb_apply, Prod.snd_add, zero_add]

/-- **M4 (Sectoriality of the augmented `frozenB`-type operator on `E × ℂ`, `paper.txt`
`uc8:laplace`, `fimiv7:representation`)**: if `A` is sectorial on `sector ω θ` with constant `M`,
then `frozenBComplex A ℓ F P` on `D × ℂ` is sectorial on a shifted sector of the same angle `θ`. -/
theorem frozenBComplex_isSectorial (hS : IsSectorial T U R ω θ M)
    (ℓ : E →L[ℂ] ℂ) (F : D) (P : ℂ) :
    let ω₀ := max ω 0
    let M₀ := M * (2 + sectorSlope θ)
    let R₀ : ℂ → E × ℂ →L[ℂ] E × ℂ := fun z => (R z).prodMap (z⁻¹ • (1 : ℂ →L[ℂ] ℂ))
    let K := frozenBPerturb T ℓ F P
    IsSectorial (frozenBComplex T ℓ F P)
      {z ∈ U ∩ {w : ℂ | w ≠ 0} | ‖K * R₀ z‖ < 1}
      (fun z => R₀ z * Ring.inverse (1 - K * R₀ z))
      (ω₀ + 2 * M₀ * (1 + sectorSlope θ) * ‖K‖ + 1) θ
      (2 * M₀ * (2 + sectorSlope θ)) := by
  intro ω₀ M₀ R₀ K
  have hS_shift : IsSectorial T U R ω₀ θ M₀ :=
    isSectorial_shift_vertex hS (le_max_left ω 0)
  have hZ : IsSectorial (0 : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] ℂ) {w : ℂ | w ≠ 0}
      (fun z => z⁻¹ • (1 : ℂ →L[ℂ] ℂ)) ω₀ θ M₀ := by
    have h1 := isSectorial_shift_vertex
      (zeroLin_isSectorial (E := ℂ) hS.theta_gt hS.theta_lt) (le_max_right ω 0)
    refine isSectorial_mono_M h1 ?_
    have hM1 := hS.M_ge_one
    have hα := sectorSlope_pos hS.theta_gt hS.theta_lt
    nlinarith
  have hdiag : IsSectorial (diagLin T (0 : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] ℂ))
      (U ∩ {w : ℂ | w ≠ 0}) R₀ ω₀ θ M₀ := by
    simpa only [max_self] using isSectorial_prod hS_shift hZ
  exact hdiag.add_bounded K

/-- **M4 (Analytic semigroup generation for `frozenBComplex` on `E × ℂ`)**: combines
`frozenBComplex_isSectorial` with `exists_analyticSemigroup`. -/
theorem frozenBComplex_exists_analyticSemigroup (hS : IsSectorial T U R ω θ M)
    (hD : Dense (D : Set E)) (ℓ : E →L[ℂ] ℂ) (F : D) (P : ℂ) :
    let B := frozenBComplex T ℓ F P
    let ω₀ := max ω 0
    let M₀ := M * (2 + sectorSlope θ)
    let R₀ : ℂ → E × ℂ →L[ℂ] E × ℂ := fun z => (R z).prodMap (z⁻¹ • (1 : ℂ →L[ℂ] ℂ))
    let K := frozenBPerturb T ℓ F P
    let ωB := ω₀ + 2 * M₀ * (1 + sectorSlope θ) * ‖K‖ + 1
    let UB := {z ∈ U ∩ {w : ℂ | w ≠ 0} | ‖K * R₀ z‖ < 1}
    let RB := fun z => R₀ z * Ring.inverse (1 - K * R₀ z)
    ∃ (S : ℝ → E × ℂ →L[ℂ] E × ℂ) (C : ℝ),
      0 < C ∧
      S 0 = 1 ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S t * S s = S (t + s)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ C * Real.exp (ωB * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w ∈ UB, S t * RB w = RB w * S t) ∧
      (∀ x : E × ℂ, ContinuousOn (fun t => S t x) (Ici 0)) ∧
      (∀ t : ℝ, 0 < t → ∀ x : E × ℂ, S t x ∈ D.prod (⊤ : Submodule ℂ ℂ)) ∧
      (∀ (u : D.prod (⊤ : Submodule ℂ ℂ)) (t : ℝ), 0 < t →
        HasDerivAt (fun τ => S τ u) (S t (B u)) t) ∧
      (∀ (u : D.prod (⊤ : Submodule ℂ ℂ)) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (fun τ => S τ u) (S t (B u)) (Ici 0) t) ∧
      (∀ (lam : ℝ), ωB < lam → ∀ x : E × ℂ,
        (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S t x) = RB (lam : ℂ) x) := by
  have hD_prod : Dense ((D.prod (⊤ : Submodule ℂ ℂ) : Submodule ℂ (E × ℂ)) : Set (E × ℂ)) :=
    dense_prod_submodule hD dense_univ
  exact exists_analyticSemigroup (frozenBComplex_isSectorial hS ℓ F P) hD_prod

/-! ### Concrete instantiations for the realized coupled operator `coupledLin` -/

section ConcreteCoupledM4

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **M4 (`voc_stable` discharged for the realized coupled operator `coupledLin`)**. -/
theorem coupledLin_voc_stable (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hS_circ : sphere c₀ r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    {x F : ℝ → 𝓗 × 𝓗} {s₀ s : ℝ} (hss : s₀ ≤ s)
    (hxD : ∀ t ∈ Icc s₀ s, x t ∈ (ouDomain ha).prod (ouDomain ha))
    (hx : ∀ t (ht : t ∈ Icc s₀ s),
      HasDerivAt x (coupledOp ha hν1 hν2 Vm β γ ρ ⟨x t, hxD t ht⟩ + F t) t)
    (hF : ContinuousOn F (Icc s₀ s)) :
    let S := semigroup R (coupledShift a Vm β γ ρ) (3 * π / 4)
    (1 - rieszP R c₀ r₀) (x s) =
      S (s - s₀) ((1 - rieszP R c₀ r₀) (x s₀)) +
        ∫ t in s₀..s, S (s - t) ((1 - rieszP R c₀ r₀) (F t)) :=
  voc_stable_of_riesz (coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR)
    (coupledDomain_dense ha) hr₀ hS_circ hss hxD hx hF

/-- **M4 (`representation_full` / Proposition `fimiv7:representation` discharged for `coupledLin`)**. -/
theorem coupledLin_representation_full (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {ι : Type*} [Fintype ι] {Φ : ι → (ouDomain ha).prod (ouDomain ha)}
    {Ψ : ι → (𝓗 × 𝓗) →L[ℝ] ℝ} {lam : ι → ℝ}
    {x F : ℝ → 𝓗 × 𝓗} {s₀ s S : ℝ} (hs₀ : s₀ ≤ s) (hsS : s ≤ S)
    (hΦ : ∀ j, coupledOp ha hν1 hν2 Vm β γ ρ (Φ j) = (lam j : ℂ) • (Φ j : 𝓗 × 𝓗))
    (hxD : ∀ t ∈ Icc s₀ S, x t ∈ (ouDomain ha).prod (ouDomain ha))
    (hx : ∀ t (ht : t ∈ Icc s₀ S),
      HasDerivAt x (coupledOp ha hν1 hν2 Vm β γ ρ ⟨x t, hxD t ht⟩ + F t) t)
    (hΨ : ∀ j, ∀ t (ht : t ∈ Icc s₀ S),
      Ψ j (coupledOp ha hν1 hν2 Vm β γ ρ ⟨x t, hxD t ht⟩) = lam j * Ψ j (x t))
    (hF : ContinuousOn F (Icc s₀ S)) :
    let Tsg := semigroup R (coupledShift a Vm β γ ρ) (3 * π / 4)
    x s = (Tsg (s - s₀) (x s₀ - ∑ j, Ψ j (x s₀) • (Φ j : 𝓗 × 𝓗)) +
        ∫ t in s₀..s, Tsg (s - t) (F t - ∑ j, Ψ j (F t) • (Φ j : 𝓗 × 𝓗))) +
      ∑ j, (Real.exp (-(lam j * (S - s))) * Ψ j (x S) -
        ∫ t in s..S, Real.exp (lam j * (s - t)) * Ψ j (F t)) • (Φ j : 𝓗 × 𝓗) :=
  representation_full_of_sectorial
    (coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR)
    (coupledDomain_dense ha) hs₀ hsS hΦ hxD hx hΨ hF

/-- **M4 (`trick_semigroup` / Lemma `uc8:trick` discharged for `coupledLin` on `ran (1 - Π)` for
all real `lam > -c`)**. -/
theorem coupledLin_trick_semigroup (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c₀ : ℂ} {r₀ c lam t : ℝ} (hr₀ : 0 < r₀)
    (hS_circ : sphere c₀ r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (heig : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (u : 𝓗 × 𝓗) ≠ 0 → coupledOp ha hν1 hν2 Vm β γ ρ u = μ • (u : 𝓗 × 𝓗) →
      r₀ < dist μ c₀ → μ.re ≤ -c)
    (hlam : -c < lam) (ht : 0 ≤ t) (r : (ouDomain ha).prod (ouDomain ha)) :
    let S := semigroup R (coupledShift a Vm β γ ρ) (3 * π / 4)
    S t ((1 - rieszP R c₀ r₀) (r : 𝓗 × 𝓗)) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) •
        S (t + σ) ((1 - rieszP R c₀ r₀)
          ((lam : ℂ) • (r : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Vm β γ ρ r)) := by
  have hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ →
      z ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) := by
    intro z hz hdist u hu
    by_contra hu0
    linarith [heig u z hu0 hu hdist]
  exact trick_semigroup_of_riesz
    (coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR)
    hr₀ hS_circ hspec hlam ht r

/-- **M4 (Analytic semigroup for the frozen augmented operator built from the artificial
perturbation of `coupledLin` on `(𝓗 × 𝓗) × ℂ`, `paper.txt` Lemma `uc8:laplace`)**. -/
theorem coupledLin_augmented_exists_analyticSemigroup (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    (c₀ : ℂ) (r₀ : ℝ) (a_art : ℂ)
    (ℓ : 𝓗 × 𝓗 →L[ℂ] ℂ) (F : (ouDomain ha).prod (ouDomain ha)) (P : ℂ) :
    let A := artificialLin (coupledLin ha hν1 hν2 Vm β γ ρ) R c₀ r₀ a_art
    let B := frozenBComplex A ℓ F P
    ∃ (ωB : ℝ) (UB : Set ℂ) (RB : ℂ → (𝓗 × 𝓗) × ℂ →L[ℂ] (𝓗 × 𝓗) × ℂ)
      (S : ℝ → (𝓗 × 𝓗) × ℂ →L[ℂ] (𝓗 × 𝓗) × ℂ) (C : ℝ),
      IsResolventOn B UB RB ∧
      0 < C ∧
      S 0 = 1 ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S t * S s = S (t + s)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ C * Real.exp (ωB * t)) ∧
      (∀ x : (𝓗 × 𝓗) × ℂ, ContinuousOn (fun t => S t x) (Ici 0)) ∧
      (∀ t : ℝ, 0 < t → ∀ x : (𝓗 × 𝓗) × ℂ,
        S t x ∈ ((ouDomain ha).prod (ouDomain ha)).prod (⊤ : Submodule ℂ ℂ)) ∧
      (∀ (u : ((ouDomain ha).prod (ouDomain ha)).prod (⊤ : Submodule ℂ ℂ)) (t : ℝ), 0 < t →
        HasDerivAt (fun τ => S τ u) (S t (B u)) t) ∧
      (∀ (u : ((ouDomain ha).prod (ouDomain ha)).prod (⊤ : Submodule ℂ ℂ)) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (fun τ => S τ u) (S t (B u)) (Ici 0) t) ∧
      (∀ (lam : ℝ), ωB < lam → ∀ x : (𝓗 × 𝓗) × ℂ,
        (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S t x) = RB (lam : ℂ) x) := by
  have hL := coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR
  have hA := artificialLin_isSectorial hL c₀ r₀ a_art
  have hB := frozenBComplex_isSectorial hA ℓ F P
  obtain ⟨S, C, hC, h0, hmul, hnorm, _, hcont, hdom, hderiv, hderivW, hlap⟩ :=
    exists_analyticSemigroup hB (dense_prod_submodule (coupledDomain_dense ha) dense_univ)
  exact ⟨_, _, _, S, C, hB.resolvent, hC, h0, hmul, hnorm, hcont, hdom, hderiv, hderivW, hlap⟩

end ConcreteCoupledM4

end DischargeInterfacesM4

end ThermoBlowup.SemigroupReal
