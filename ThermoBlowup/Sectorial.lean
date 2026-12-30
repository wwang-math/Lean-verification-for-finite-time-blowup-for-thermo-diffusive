/-
# Analytic semigroups from sectorial resolvent bounds (the Dunford integral)

Given a linear operator `T : D →ₗ[ℂ] E` on a complex Banach space `E` with two-sided resolvent
`R : ℂ → E →L[ℂ] E` (`IsResolventOn T U R` on an open set `U`) satisfying the sectorial bound
`‖R z‖ ≤ M / ‖z - ω‖` on the closed sector `Σ = {z ≠ ω | |arg(z - ω)| ≤ θ}` (`π/2 < θ < π`),
this file constructs the analytic semigroup `S(t) = (2πi)⁻¹ ∫_Γ e^{tz} R(z) dz` and establishes:

* **Resolvent holomorphy** (`IsResolventOn.hasDerivAt_resolvent`,
  `IsResolventOn.differentiableOn_resolvent`): derived directly from `IsResolventOn` on open `U`
  without assuming differentiability of `R`.
* **M1 — Dunford integral** (`dunfordOp`, `semigroup`, `dunfordOp_eq_of_admissible`,
  `norm_semigroup_le`, `norm_semigroup_le_shift`): absolute convergence in operator norm,
  path independence across admissible contours `Γ(a, α)` (`a > ω`, `0 < α ≤ sectorSlope θ`),
  and the sharp exponential bound `‖S t‖ ≤ C * Real.exp (ω * t)` for all `t ≥ 0` (hence
  `‖S t‖ ≤ C * Real.exp ((ω + δ) * t)` for every `δ ≥ 0`).
* **M2 — Semigroup law** (`semigroup_mul`, `semigroup_comm_resolvent`):
  `S t * S s = S (t + s)` for `t, s ≥ 0` and `S t * R w = R w * S t` for `w ∈ U`.
* **M3 — Generator and strong continuity** (`semigroup_hasDerivAt`, `semigroup_mem_dom`,
  `semigroup_apply_T`, `semigroup_comm_T`, `semigroup_hasDerivAt_apply`, `semigroup_tendsto_zero`,
  `semigroup_continuousOn`, `semigroup_hasDerivWithinAt_apply`): for `t > 0`, `S t` maps `E`
  into `D` with `T (S t x) = (2πi)⁻¹ ∫_Γ z e^{tz} R(z) x dz`, `S` is operator-norm differentiable
  on `(0, ∞)` with derivative `T ∘ S t`, `S t (T u) = T (S t u)` on `D`, `S t x → x` as `t → 0⁺`
  for dense `D`, and `HasDerivWithinAt (fun τ => S τ u) (S t (T u)) (Ici 0) t` for all `t ≥ 0`.
* **M4 — Laplace transform** (`integrableOn_laplace_semigroup`, `laplace_semigroup`):
  for real `lam > ω` and `x : E`, `∫ t in Ioi 0, Real.exp (-(lam * t)) • S t x = R lam x`.
* **M5 — Project interface** (`exists_analyticSemigroup`, `voc_of_sectorial`,
  `trick_integral_of_sectorial`): packaged existential theorem matching `SemigroupVOC.lean`
  and `FrozenEvolution.lean`, and direct corollary `voc_of_sectorial` plugging into
  `ThermoBlowup.voc_semigroup` via `ContinuousLinearMap.restrictScalars ℝ`.
* **M6 — Bounded perturbations** (`IsSectorial.add_bounded`,
  `exists_analyticSemigroup_add_bounded`): if `K : E →L[ℂ] E` is bounded, then
  `T + K|_D` is sectorial on a shifted sector with resolvent `R(z) * Ring.inverse (1 - K * R(z))`
  and therefore generates an analytic semigroup.
-/
import ThermoBlowup.SectorialContour
import ThermoBlowup.RieszProj
import ThermoBlowup.SemigroupVOC
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.ParametricIntegral

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup.Sectorial

/-! ## 0. Resolvent holomorphy from `IsResolventOn` -/

section ResolventHolo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

private lemma resolvent_identity_alg (H : IsResolventOn T U R) {z w : ℂ}
    (hz : z ∈ U) (hw : w ∈ U) : R z - R w = (w - z) • (R z * R w) := by
  ext x
  have hmem : R w x ∈ D := H.mem w hw x
  have hright : w • R w x - T ⟨R w x, hmem⟩ = x := H.right w hw x
  have hleft : R z (z • R w x - T ⟨R w x, hmem⟩) = R w x := H.left z hz ⟨R w x, hmem⟩
  have hlin : z • R w x - T ⟨R w x, hmem⟩ = (z - w) • R w x + x := by
    rw [sub_smul]; linear_combination (norm := module) hright
  rw [hlin, map_add, map_smul] at hleft
  simp only [sub_apply, smul_apply, mul_apply_eq_comp, sub_smul]
  linear_combination (norm := module) hleft

/-- **Holomorphy of the resolvent**: any two-sided resolvent `R` on an open set `U` is complex
differentiable on `U` with `R'(z) = -R(z)²`. -/
theorem hasDerivAt_resolvent (H : IsResolventOn T U R) (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) : HasDerivAt R (-(R z * R z)) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
  set r : ℝ := min ε (1 / (2 * (‖R z‖ + 1)))
  have hr : 0 < r := lt_min hε (by positivity)
  have hbound : ∀ w ∈ ball z r, ‖R w‖ ≤ 2 * ‖R z‖ := by
    intro w hw
    have hwU : w ∈ U := hball (Metric.ball_subset_ball (min_le_left _ _) hw)
    have hdist : ‖w - z‖ ≤ 1 / (2 * (‖R z‖ + 1)) := by
      have h1 : dist w z < r := Metric.mem_ball.mp hw
      rw [dist_eq_norm] at h1
      exact h1.le.trans (min_le_right _ _)
    have hhalf : ‖w - z‖ * ‖R z‖ ≤ 1 / 2 := by
      calc ‖w - z‖ * ‖R z‖ ≤ (1 / (2 * (‖R z‖ + 1))) * ‖R z‖ :=
            mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
        _ ≤ (1 / (2 * (‖R z‖ + 1))) * (‖R z‖ + 1) := by gcongr; linarith
        _ = 1 / 2 := by field_simp [show ‖R z‖ + 1 ≠ 0 by positivity]
    have hid : R w = R z - (w - z) • (R z * R w) := by
      have h := resolvent_identity_alg H hz hwU
      linear_combination (norm := module) (-1 : ℂ) • h
    have hle : ‖R w‖ ≤ ‖R z‖ + (1 / 2) * ‖R w‖ := by
      calc ‖R w‖ = ‖R z - (w - z) • (R z * R w)‖ := congrArg norm hid
        _ ≤ ‖R z‖ + ‖(w - z) • (R z * R w)‖ := norm_sub_le _ _
        _ = ‖R z‖ + ‖w - z‖ * ‖R z * R w‖ := by rw [norm_smul]
        _ ≤ ‖R z‖ + ‖w - z‖ * (‖R z‖ * ‖R w‖) := by gcongr; exact norm_mul_le _ _
        _ = ‖R z‖ + (‖w - z‖ * ‖R z‖) * ‖R w‖ := by ring
        _ ≤ ‖R z‖ + (1 / 2) * ‖R w‖ := by gcongr
    linarith
  rw [hasDerivAt_iff_tendsto]
  have hlim : Tendsto (fun w : ℂ => (2 * ‖R z‖ ^ 3) * ‖w - z‖) (𝓝 z) (𝓝 0) := by
    have h0 : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝 z) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ => ‖w - z‖) := (continuous_id.sub continuous_const).norm
      simpa using hc.tendsto z
    simpa using h0.const_mul (2 * ‖R z‖ ^ 3)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  have hwU : w ∈ U := hball (Metric.ball_subset_ball (min_le_left _ _) hw)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hne : w = z
  · subst hne; simp
  have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hrem : R w - R z - (w - z) • (-(R z * R z)) =
      ((w - z) * (w - z)) • (R z * (R z * R w)) := by
    have h1 := resolvent_identity_alg H hz hwU
    have h2 : R w - R z - (w - z) • (-(R z * R z)) = (w - z) • (R z * (R z - R w)) := by
      rw [mul_sub, smul_sub, smul_neg, sub_neg_eq_add]
      linear_combination (norm := module) (-1 : ℂ) • h1
    rw [h2, h1, mul_smul_comm, smul_smul]
  have hnorm_rem : ‖R w - R z - (w - z) • (-(R z * R z))‖ ≤
      (2 * ‖R z‖ ^ 3) * ‖w - z‖ ^ 2 := by
    rw [hrem, norm_smul, norm_mul]
    have hmul : ‖R z * (R z * R w)‖ ≤ 2 * ‖R z‖ ^ 3 := by
      calc ‖R z * (R z * R w)‖ ≤ ‖R z‖ * ‖R z * R w‖ := norm_mul_le _ _
        _ ≤ ‖R z‖ * (‖R z‖ * ‖R w‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖R z‖ * (‖R z‖ * (2 * ‖R z‖)) := by gcongr; exact hbound w hw
        _ = 2 * ‖R z‖ ^ 3 := by ring
    calc ‖w - z‖ * ‖w - z‖ * ‖R z * (R z * R w)‖
        ≤ ‖w - z‖ * ‖w - z‖ * (2 * ‖R z‖ ^ 3) := by gcongr
      _ = (2 * ‖R z‖ ^ 3) * ‖w - z‖ ^ 2 := by ring
  calc ‖w - z‖⁻¹ * ‖R w - R z - (w - z) • (-(R z * R z))‖
      ≤ ‖w - z‖⁻¹ * ((2 * ‖R z‖ ^ 3) * ‖w - z‖ ^ 2) := by gcongr
    _ = (2 * ‖R z‖ ^ 3) * ‖w - z‖ := by field_simp [hpos.ne']

theorem differentiableOn_resolvent (H : IsResolventOn T U R) (hU : IsOpen U) :
    DifferentiableOn ℂ R U :=
  fun _ hz => (hasDerivAt_resolvent H hU hz).differentiableAt.differentiableWithinAt

theorem continuousOn_resolvent (H : IsResolventOn T U R) (hU : IsOpen U) :
    ContinuousOn R U :=
  (differentiableOn_resolvent H hU).continuousOn

end ResolventHolo

/-! ## 1. Sectoriality structure and ray estimates -/

section SectorialDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Sectorial operator**: `T : D →ₗ[ℂ] E` has a two-sided resolvent `R` on an open set `U`
containing the closed sector `sector ω θ = {z ≠ ω | |arg(z - ω)| ≤ θ}` (`π/2 < θ < π`),
with `‖R z‖ ≤ M / ‖z - ω‖` on the sector (`M ≥ 1`). -/
structure IsSectorial {D : Submodule ℂ E} (T : D →ₗ[ℂ] E) (U : Set ℂ)
    (R : ℂ → E →L[ℂ] E) (ω θ M : ℝ) : Prop where
  open_U : IsOpen U
  resolvent : IsResolventOn T U R
  theta_gt : π / 2 < θ
  theta_lt : θ < π
  M_ge_one : 1 ≤ M
  sector_sub : sector ω θ ⊆ U
  bound : ∀ z ∈ sector ω θ, ‖R z‖ ≤ M / ‖z - (ω : ℂ)‖

/-- Default contour ray slope `α₀ = sectorSlope θ / 2 ∈ (0, sectorSlope θ)`. -/
noncomputable def defaultSlope (θ : ℝ) : ℝ := sectorSlope θ / 2

lemma defaultSlope_pos {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) : 0 < defaultSlope θ :=
  half_pos (sectorSlope_pos h1 h2)

lemma defaultSlope_le {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) :
    defaultSlope θ ≤ sectorSlope θ := by
  have h := sectorSlope_pos h1 h2
  unfold defaultSlope; linarith

variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

lemma IsSectorial.M_pos (hS : IsSectorial T U R ω θ M) : 0 < M :=
  lt_of_lt_of_le one_pos hS.M_ge_one

lemma IsSectorial.differentiableOn (hS : IsSectorial T U R ω θ M) : DifferentiableOn ℂ R U :=
  differentiableOn_resolvent hS.resolvent hS.open_U

lemma IsSectorial.continuousOn (hS : IsSectorial T U R ω θ M) : ContinuousOn R U :=
  continuousOn_resolvent hS.resolvent hS.open_U

lemma IsSectorial.real_mem_sector (hS : IsSectorial T U R ω θ M) {x : ℝ} (hx : ω < x) :
    (x : ℂ) ∈ sector ω θ := by
  rw [mem_sector_iff hS.theta_gt hS.theta_lt]
  refine ⟨?_, ?_⟩
  · intro h; exact hx.ne' (Complex.ofReal_injective h)
  · simp; linarith

lemma IsSectorial.real_mem_U (hS : IsSectorial T U R ω θ M) {x : ℝ} (hx : ω < x) :
    (x : ℂ) ∈ U :=
  hS.sector_sub (hS.real_mem_sector hx)

lemma IsSectorial.rayPoint_mem_sector (hS : IsSectorial T U R ω θ M) {a α u σ : ℝ}
    (ha : ω < a) (hα : α ≤ sectorSlope θ) (hu : 0 ≤ u) (hσ : |σ| = 1) :
    ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) ∈ sector ω θ :=
  ThermoBlowup.Sectorial.rayPoint_mem_sector hS.theta_gt hS.theta_lt ha hα hu σ hσ

lemma IsSectorial.rayPoint_mem_U (hS : IsSectorial T U R ω θ M) {a α u σ : ℝ}
    (ha : ω < a) (hα : α ≤ sectorSlope θ) (hu : 0 ≤ u) (hσ : |σ| = 1) :
    ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) ∈ U :=
  hS.sector_sub (hS.rayPoint_mem_sector ha hα hu hσ)

lemma IsSectorial.norm_resolvent_ray_le (hS : IsSectorial T U R ω θ M) {a α u σ : ℝ}
    (ha : ω < a) (hα0 : 0 ≤ α) (hα : α ≤ sectorSlope θ) (hu : 0 ≤ u) (hσ : |σ| = 1) :
    ‖R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))‖ ≤ M * (1 + α) / (a - ω) := by
  have hmem := hS.rayPoint_mem_sector ha hα hu hσ
  have hb := hS.bound _ hmem
  have hdist := rayPoint_norm_sub_ge_shift (ω := ω) (a := a) (α := α) (u := u) hα0 hu σ hσ
  have hpos : 0 < ‖((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hmem.1)
  have haω : 0 < a - ω := sub_pos.mpr ha
  have h1 : (a - ω) / (1 + α) ≤ ‖((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)‖ := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + α), mul_comm]; exact hdist
  calc ‖R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))‖
      ≤ M / ‖((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)‖ := hb
    _ ≤ M / ((a - ω) / (1 + α)) := by
        gcongr
        exact hS.M_pos.le
    _ = M * (1 + α) / (a - ω) := by field_simp [haω.ne', show (1 + α) ≠ 0 by linarith]

lemma IsSectorial.norm_resolvent_ray_le_div_u (hS : IsSectorial T U R ω θ M) {a α u σ : ℝ}
    (ha : ω < a) (hα : α ≤ sectorSlope θ) (hu : 0 < u) (hσ : |σ| = 1) :
    ‖R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))‖ ≤ M / u := by
  have hmem := hS.rayPoint_mem_sector ha hα hu.le hσ
  have hb := hS.bound _ hmem
  have him : u ≤ ‖((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)‖ := by
    have h1 : |(((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)).im| = u := by
      simp [abs_mul, abs_of_pos hu, hσ]
    calc u = |(((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)).im| := h1.symm
      _ ≤ ‖((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)‖ := Complex.abs_im_le_norm _
  calc ‖R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))‖
      ≤ M / ‖((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)‖ := hb
    _ ≤ M / u := by gcongr; exact hS.M_pos.le

/-- Elementary helper: `(A + B u) * exp(-c u)` is integrable on `Ioi 0` for `c > 0`. -/
lemma integrableOn_linear_mul_exp_Ioi {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => (A + B * u) * Real.exp (-c * u)) (Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ => (A + B * (2 / c)) * Real.exp (-(c / 2) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · have hc_cont : Continuous (fun u : ℝ => (A + B * u) * Real.exp (-c * u)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact hc_cont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := hu.out.le
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_u : (c / 2) * u ≤ Real.exp ((c / 2) * u) := by
      linarith [Real.add_one_le_exp ((c / 2) * u)]
    have hu_le : u ≤ (2 / c) * Real.exp ((c / 2) * u) := by
      have := mul_le_mul_of_nonneg_left hexp_u (show (0 : ℝ) ≤ 2 / c by positivity)
      have heq : 2 / c * (c / 2 * u) = u := by field_simp [hc.ne']
      linarith
    have h1 : 1 ≤ Real.exp ((c / 2) * u) := Real.one_le_exp (by positivity)
    have hsplit : Real.exp ((c / 2) * u) * Real.exp (-c * u) = Real.exp (-(c / 2) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (A + B * u) * Real.exp (-c * u)
        ≤ (A * Real.exp ((c / 2) * u) + B * ((2 / c) * Real.exp ((c / 2) * u))) *
            Real.exp (-c * u) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left h1 hA]
      _ = (A + B * (2 / c)) * (Real.exp ((c / 2) * u) * Real.exp (-c * u)) := by ring
      _ = (A + B * (2 / c)) * Real.exp (-(c / 2) * u) := by rw [hsplit]

end SectorialDef

/-! ## 2. M1 — The Dunford integral, path independence, and sharp growth bounds -/

section DunfordM1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- The Dunford contour integral `(2πi)⁻¹ ∫_{Γ(a, α)} e^{tz} R(z) dz` in `E →L[ℂ] E`. -/
noncomputable def dunfordOp (R : ℂ → E →L[ℂ] E) (a α t : ℝ) : E →L[ℂ] E :=
  (2 * π * I)⁻¹ • sectorContourInt (a : ℂ) α (fun z => Complex.exp ((t : ℂ) * z) • R z)

/-- The derivative Dunford contour integral `(2πi)⁻¹ ∫_{Γ(a, α)} z e^{tz} R(z) dz`. -/
noncomputable def dunfordDerivOp (R : ℂ → E →L[ℂ] E) (a α t : ℝ) : E →L[ℂ] E :=
  (2 * π * I)⁻¹ • sectorContourInt (a : ℂ) α (fun z => (z * Complex.exp ((t : ℂ) * z)) • R z)

/-- The analytic semigroup generated by a sectorial resolvent `R`:
`S(t) = dunfordOp R (ω + 1) (defaultSlope θ) t` for `t > 0`, and `S(0) = 1`. -/
noncomputable def semigroup (R : ℂ → E →L[ℂ] E) (ω θ t : ℝ) : E →L[ℂ] E :=
  if 0 < t then dunfordOp R (ω + 1) (defaultSlope θ) t else 1

omit [CompleteSpace E] in
@[simp]
lemma semigroup_zero (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) : semigroup R ω θ 0 = 1 := by
  simp [semigroup]

omit [CompleteSpace E] in
lemma semigroup_of_pos (R : ℂ → E →L[ℂ] E) (ω θ : ℝ) {t : ℝ} (ht : 0 < t) :
    semigroup R ω θ t = dunfordOp R (ω + 1) (defaultSlope θ) t := by
  simp [semigroup, ht]

omit [CompleteSpace E] in
/-- Absolute operator-norm integrability along either ray of `Γ(a, α)` for `e^{tz} R(z)`. -/
lemma integrableOn_dunford_ray (hS : IsSectorial T U R ω θ M) {a α t σ : ℝ}
    (ha : ω < a) (hα0 : 0 < α) (hα : α ≤ sectorSlope θ) (ht : 0 < t) (hσ : |σ| = 1) :
    IntegrableOn (fun u : ℝ =>
      ((-α : ℂ) + (σ : ℂ) * I) •
        (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))) •
          R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))) (Ioi 0) := by
  set d : ℂ := (-α : ℂ) + (σ : ℂ) * I
  have hdom : IntegrableOn (fun u : ℝ =>
      (‖d‖ * (M * (1 + α) / (a - ω)) * Real.exp (t * a)) * Real.exp (-(t * α) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · have hlin : Continuous (fun u : ℝ => (a : ℂ) + (u : ℂ) * d) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hRc : ContinuousOn (fun u : ℝ => R ((a : ℂ) + (u : ℂ) * d)) (Ioi 0) :=
      hS.continuousOn.comp hlin.continuousOn fun u hu => hS.rayPoint_mem_U ha hα hu.out.le hσ
    have hcont : ContinuousOn (fun u : ℝ =>
        d • (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d)) •
          R ((a : ℂ) + (u : ℂ) * d))) (Ioi 0) :=
      ((Complex.continuous_exp.comp (continuous_const.mul hlin)).continuousOn.smul hRc).const_smul d
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_smul, norm_smul, Complex.norm_exp]
    have hre : ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d)).re = t * a + -(t * α) * u := by
      simp [d, Complex.mul_re]; ring
    rw [hre, Real.exp_add]
    have hR := hS.norm_resolvent_ray_le ha hα0.le hα hu.out.le hσ
    calc ‖d‖ * (Real.exp (t * a) * Real.exp (-(t * α) * u) * ‖R ((a : ℂ) + (u : ℂ) * d)‖)
        ≤ ‖d‖ * (Real.exp (t * a) * Real.exp (-(t * α) * u) * (M * (1 + α) / (a - ω))) := by
          gcongr
      _ = ‖d‖ * (M * (1 + α) / (a - ω)) * Real.exp (t * a) * Real.exp (-(t * α) * u) := by ring

omit [CompleteSpace E] in
/-- Absolute operator-norm integrability along either ray of `Γ(a, α)` for `z e^{tz} R(z)`. -/
lemma integrableOn_dunfordDeriv_ray (hS : IsSectorial T U R ω θ M) {a α t σ : ℝ}
    (ha : ω < a) (hα0 : 0 < α) (hα : α ≤ sectorSlope θ) (ht : 0 < t) (hσ : |σ| = 1) :
    IntegrableOn (fun u : ℝ =>
      ((-α : ℂ) + (σ : ℂ) * I) •
        ((((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) *
          Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))) •
          R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))) (Ioi 0) := by
  set d : ℂ := (-α : ℂ) + (σ : ℂ) * I
  set C₀ : ℝ := ‖d‖ * (M * (1 + α) / (a - ω)) * Real.exp (t * a)
  have hC₀ : 0 ≤ C₀ := by have := hS.M_pos; have : 0 < a - ω := sub_pos.mpr ha; positivity
  have hdom : IntegrableOn (fun u : ℝ =>
      ((C₀ * |a|) + (C₀ * ‖d‖) * u) * Real.exp (-(t * α) * u)) (Ioi 0) :=
    integrableOn_linear_mul_exp_Ioi (by positivity) (by positivity) (by positivity)
  refine hdom.mono' ?_ ?_
  · have hlin : Continuous (fun u : ℝ => (a : ℂ) + (u : ℂ) * d) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hRc : ContinuousOn (fun u : ℝ => R ((a : ℂ) + (u : ℂ) * d)) (Ioi 0) :=
      hS.continuousOn.comp hlin.continuousOn fun u hu => hS.rayPoint_mem_U ha hα hu.out.le hσ
    have hsc : Continuous (fun u : ℝ =>
        ((a : ℂ) + (u : ℂ) * d) * Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d))) :=
      hlin.mul (Complex.continuous_exp.comp (continuous_const.mul hlin))
    exact ((hsc.continuousOn.smul hRc).const_smul d).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_smul, norm_smul, norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d)).re = t * a + -(t * α) * u := by
      simp [d, Complex.mul_re]; ring
    rw [hre, Real.exp_add]
    have hz : ‖(a : ℂ) + (u : ℂ) * d‖ ≤ |a| + ‖d‖ * u := by
      calc ‖(a : ℂ) + (u : ℂ) * d‖ ≤ ‖(a : ℂ)‖ + ‖(u : ℂ) * d‖ := norm_add_le _ _
        _ = |a| + ‖d‖ * u := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hu.out, mul_comm]
    have hR := hS.norm_resolvent_ray_le ha hα0.le hα hu.out.le hσ
    have hu0 : 0 ≤ u := hu.out.le
    calc ‖d‖ * (‖(a : ℂ) + (u : ℂ) * d‖ * (Real.exp (t * a) * Real.exp (-(t * α) * u)) *
          ‖R ((a : ℂ) + (u : ℂ) * d)‖)
        ≤ ‖d‖ * ((|a| + ‖d‖ * u) * (Real.exp (t * a) * Real.exp (-(t * α) * u)) *
            (M * (1 + α) / (a - ω))) := by gcongr
      _ = (C₀ * |a| + C₀ * ‖d‖ * u) * Real.exp (-(t * α) * u) := by simp only [C₀]; ring

omit [CompleteSpace E] in
lemma integrableOn_dunford_rayUp (hS : IsSectorial T U R ω θ M) {a α t : ℝ}
    (ha : ω < a) (hα0 : 0 < α) (hα : α ≤ sectorSlope θ) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => rayUp α •
      (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * rayUp α)) •
        R ((a : ℂ) + (u : ℂ) * rayUp α))) (Ioi 0) := by
  simpa [rayUp] using integrableOn_dunford_ray hS ha hα0 hα ht (σ := 1) (by simp)

omit [CompleteSpace E] in
lemma integrableOn_dunford_rayDn (hS : IsSectorial T U R ω θ M) {a α t : ℝ}
    (ha : ω < a) (hα0 : 0 < α) (hα : α ≤ sectorSlope θ) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => rayDn α •
      (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * rayDn α)) •
        R ((a : ℂ) + (u : ℂ) * rayDn α))) (Ioi 0) := by
  simpa [rayDn, sub_eq_add_neg] using integrableOn_dunford_ray hS ha hα0 hα ht (σ := -1) (by simp)

omit [CompleteSpace E] in
lemma integrableOn_dunfordDeriv_rayUp (hS : IsSectorial T U R ω θ M) {a α t : ℝ}
    (ha : ω < a) (hα0 : 0 < α) (hα : α ≤ sectorSlope θ) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => rayUp α •
      ((((a : ℂ) + (u : ℂ) * rayUp α) *
        Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * rayUp α))) •
        R ((a : ℂ) + (u : ℂ) * rayUp α))) (Ioi 0) := by
  simpa [rayUp] using integrableOn_dunfordDeriv_ray hS ha hα0 hα ht (σ := 1) (by simp)

omit [CompleteSpace E] in
lemma integrableOn_dunfordDeriv_rayDn (hS : IsSectorial T U R ω θ M) {a α t : ℝ}
    (ha : ω < a) (hα0 : 0 < α) (hα : α ≤ sectorSlope θ) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => rayDn α •
      ((((a : ℂ) + (u : ℂ) * rayDn α) *
        Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * rayDn α))) •
        R ((a : ℂ) + (u : ℂ) * rayDn α))) (Ioi 0) := by
  simpa [rayDn, sub_eq_add_neg] using
    integrableOn_dunfordDeriv_ray hS ha hα0 hα ht (σ := -1) (by simp)

/-- **M1 (Path independence)**: `dunfordOp R a α t` is independent of the admissible vertex
`a > ω` and ray slope `α ∈ (0, sectorSlope θ]`. -/
theorem dunfordOp_eq_of_admissible (hS : IsSectorial T U R ω θ M)
    {a₀ a₁ α₀ α₁ t : ℝ} (ha₀ : ω < a₀) (ha₁ : ω < a₁)
    (hα₀0 : 0 < α₀) (hα₀ : α₀ ≤ sectorSlope θ)
    (hα₁0 : 0 < α₁) (hα₁ : α₁ ≤ sectorSlope θ) (ht : 0 < t) :
    dunfordOp R a₀ α₀ t = dunfordOp R a₁ α₁ t := by
  unfold dunfordOp
  congr 1
  have hdiff : DifferentiableOn ℂ (fun z => Complex.exp ((t : ℂ) * z) • R z) U :=
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (t : ℂ))).differentiableOn).smul
      hS.differentiableOn
  have hmem : ∀ (σ : ℝ), |σ| = 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, 0 ≤ u →
      ((1 - s : ℝ) : ℂ) * (a₀ : ℂ) + (s : ℂ) * (a₁ : ℂ) +
        (u : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α₀ : ℂ) + (σ : ℂ) * I) +
          (s : ℂ) * ((-α₁ : ℂ) + (σ : ℂ) * I)) ∈ sector ω θ := by
    intro σ hσ s hs u hu
    have hpt : ((1 - s : ℝ) : ℂ) * (a₀ : ℂ) + (s : ℂ) * (a₁ : ℂ) +
        (u : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α₀ : ℂ) + (σ : ℂ) * I) +
          (s : ℂ) * ((-α₁ : ℂ) + (σ : ℂ) * I)) =
        (((1 - s) * a₀ + s * a₁ : ℝ) : ℂ) +
          (u : ℂ) * ((-((1 - s) * α₀ + s * α₁ : ℝ) : ℂ) + (σ : ℂ) * I) := by
      push_cast; ring
    rw [hpt]
    have hmin_a : ω < min a₀ a₁ := lt_min ha₀ ha₁
    have ha_s : ω < (1 - s) * a₀ + s * a₁ := by
      have := min_le_left a₀ a₁; have := min_le_right a₀ a₁; nlinarith [hs.1, hs.2]
    exact hS.rayPoint_mem_sector ha_s (by nlinarith [hs.1, hs.2]) hu hσ
  have hmin : 0 < min α₀ α₁ := lt_min hα₀0 hα₁0
  let B : ℝ → ℝ := fun R_len =>
    ((|a₁ - a₀| + |α₁ - α₀|) * M) * Real.exp (t * (max a₀ a₁ - min α₀ α₁ * R_len))
  have hB : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => t * (max a₀ a₁ - min α₀ α₁ * r)) atTop atBot := by
      have : (fun r : ℝ => t * (max a₀ a₁ - min α₀ α₁ * r)) =
          fun r => t * max a₀ a₁ + (-(t * min α₀ α₁)) * r := by funext r; ring
      rw [this]
      exact tendsto_atBot_add_const_left _ _
        (Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id)
    simpa [B] using (Real.tendsto_exp_atBot.comp h1).const_mul ((|a₁ - a₀| + |α₁ - α₀|) * M)
  have hTail : ∀ (σ : ℝ), |σ| = 1 → ∀ᶠ (r : ℝ) in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(((a₁ : ℂ) - (a₀ : ℂ)) + (r : ℂ) * (((-α₁ : ℂ) + (σ : ℂ) * I) - ((-α₀ : ℂ) + (σ : ℂ) * I))) •
        (Complex.exp ((t : ℂ) * (((1 - s : ℝ) : ℂ) * (a₀ : ℂ) + (s : ℂ) * (a₁ : ℂ) +
          (r : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α₀ : ℂ) + (σ : ℂ) * I) +
            (s : ℂ) * ((-α₁ : ℂ) + (σ : ℂ) * I)))) •
          R (((1 - s : ℝ) : ℂ) * (a₀ : ℂ) + (s : ℂ) * (a₁ : ℂ) +
            (r : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α₀ : ℂ) + (σ : ℂ) * I) +
              (s : ℂ) * ((-α₁ : ℂ) + (σ : ℂ) * I))))‖ ≤ B r := by
    intro σ hσ
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr s hs
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
    set z : ℂ := ((1 - s : ℝ) : ℂ) * (a₀ : ℂ) + (s : ℂ) * (a₁ : ℂ) +
      (r : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α₀ : ℂ) + (σ : ℂ) * I) +
        (s : ℂ) * ((-α₁ : ℂ) + (σ : ℂ) * I))
    have hz_mem : z ∈ sector ω θ := hmem σ hσ s hs r hr0.le
    rw [norm_smul, norm_smul, Complex.norm_exp]
    have hpref : ‖((a₁ : ℂ) - (a₀ : ℂ)) +
        (r : ℂ) * (((-α₁ : ℂ) + (σ : ℂ) * I) - ((-α₀ : ℂ) + (σ : ℂ) * I))‖ ≤
        (|a₁ - a₀| + |α₁ - α₀|) * r := by
      have hd : ((-α₁ : ℂ) + (σ : ℂ) * I) - ((-α₀ : ℂ) + (σ : ℂ) * I) =
          ((α₀ - α₁ : ℝ) : ℂ) := by push_cast; ring
      have ha_diff : (a₁ : ℂ) - (a₀ : ℂ) = ((a₁ - a₀ : ℝ) : ℂ) := by push_cast; ring
      rw [hd, ha_diff]
      calc ‖((a₁ - a₀ : ℝ) : ℂ) + (r : ℂ) * ((α₀ - α₁ : ℝ) : ℂ)‖
          ≤ ‖((a₁ - a₀ : ℝ) : ℂ)‖ + ‖(r : ℂ) * ((α₀ - α₁ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |a₁ - a₀| + r * |α₁ - α₀| := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0,
              abs_sub_comm α₀ α₁]
        _ ≤ |a₁ - a₀| * r + r * |α₁ - α₀| := by nlinarith [abs_nonneg (a₁ - a₀)]
        _ = (|a₁ - a₀| + |α₁ - α₀|) * r := by ring
    have hRz : ‖R z‖ ≤ M / r := by
      have him : |(z - (ω : ℂ)).im| = r := by
        have h1 : (z - (ω : ℂ)).im = r * σ := by
          simp only [z, sub_im, add_im, mul_im, ofReal_re, ofReal_im, neg_im, neg_zero,
            I_re, I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero]
          ring
        rw [h1, abs_mul, abs_of_pos hr0, hσ, mul_one]
      have hlo : r ≤ ‖z - (ω : ℂ)‖ := by
        calc r = |(z - (ω : ℂ)).im| := him.symm
          _ ≤ ‖z - (ω : ℂ)‖ := Complex.abs_im_le_norm _
      exact (hS.bound z hz_mem).trans (by gcongr; exact hS.M_pos.le)
    have hre : ((t : ℂ) * z).re ≤ t * (max a₀ a₁ - min α₀ α₁ * r) := by
      have hzre : z.re = (1 - s) * a₀ + s * a₁ - ((1 - s) * α₀ + s * α₁) * r := by
        simp only [z, add_re, mul_re, ofReal_re, ofReal_im, neg_re, I_re, I_im,
          mul_zero, zero_mul, add_zero, sub_zero, mul_one]; ring
      have : ((t : ℂ) * z).re = t * z.re := by simp [Complex.mul_re]
      rw [this, hzre]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      have ha_le : (1 - s) * a₀ + s * a₁ ≤ max a₀ a₁ := by
        have := le_max_left a₀ a₁; have := le_max_right a₀ a₁; nlinarith [hs.1, hs.2]
      have hα_ge : min α₀ α₁ ≤ (1 - s) * α₀ + s * α₁ := by
        have := min_le_left α₀ α₁; have := min_le_right α₀ α₁; nlinarith [hs.1, hs.2]
      nlinarith
    have hexp : Real.exp ((t : ℂ) * z).re ≤ Real.exp (t * (max a₀ a₁ - min α₀ α₁ * r)) :=
      Real.exp_le_exp.mpr hre
    calc ‖((a₁ : ℂ) - (a₀ : ℂ)) +
            (r : ℂ) * (((-α₁ : ℂ) + (σ : ℂ) * I) - ((-α₀ : ℂ) + (σ : ℂ) * I))‖ *
          (Real.exp ((t : ℂ) * z).re * ‖R z‖)
        ≤ ((|a₁ - a₀| + |α₁ - α₀|) * r) *
          (Real.exp (t * (max a₀ a₁ - min α₀ α₁ * r)) * (M / r)) := by gcongr
      _ = B r := by dsimp only [B]; field_simp [hr0.ne']
  refine sectorContourInt_homotopy_eq hS.open_U hdiff ?_ ?_ ?_ ?_ ?_ ?_ hB ?_ ?_
  · intro s hs u hu; exact hS.sector_sub (by simpa [rayUp] using hmem 1 (by simp) s hs u hu)
  · intro s hs u hu
    exact hS.sector_sub (by simpa [rayDn, sub_eq_add_neg] using hmem (-1) (by simp) s hs u hu)
  · simpa [rayUp] using integrableOn_dunford_ray hS ha₀ hα₀0 hα₀ ht (σ := 1) (by simp)
  · simpa [rayDn, sub_eq_add_neg] using
      integrableOn_dunford_ray hS ha₀ hα₀0 hα₀ ht (σ := -1) (by simp)
  · simpa [rayUp] using integrableOn_dunford_ray hS ha₁ hα₁0 hα₁ ht (σ := 1) (by simp)
  · simpa [rayDn, sub_eq_add_neg] using
      integrableOn_dunford_ray hS ha₁ hα₁0 hα₁ ht (σ := -1) (by simp)
  · simpa [rayUp] using hTail 1 (by simp)
  · simpa [rayDn, sub_eq_add_neg] using hTail (-1) (by simp)

omit [CompleteSpace E] in
/-- Operator-norm bound for `dunfordOp R a α t` at any admissible `(a, α)`. -/
lemma norm_dunfordOp_le (hS : IsSectorial T U R ω θ M) {a α t : ℝ}
    (ha : ω < a) (hα0 : 0 < α) (hα : α ≤ sectorSlope θ) (ht : 0 < t) :
    ‖dunfordOp R a α t‖ ≤
      (Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (π * t * α * (a - ω))) * Real.exp (t * a) := by
  have hray : ∀ (σ : ℝ), |σ| = 1 →
      ‖∫ u in Ioi (0 : ℝ), ((-α : ℂ) + (σ : ℂ) * I) •
        (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))) •
          R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))‖ ≤
        (Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (t * α * (a - ω))) * Real.exp (t * a) := by
    intro σ hσ
    set d : ℂ := (-α : ℂ) + (σ : ℂ) * I
    have hdnorm : ‖d‖ = Real.sqrt (α ^ 2 + 1) := by
      have hsq : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; simp [d]; linear_combination hsq
    have hint := integrableOn_dunford_ray hS ha hα0 hα ht hσ
    have hdom : IntegrableOn (fun u : ℝ =>
        (Real.sqrt (α ^ 2 + 1) * (M * (1 + α) / (a - ω)) * Real.exp (t * a)) *
          Real.exp (-(t * α) * u)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
    calc ‖∫ u in Ioi (0 : ℝ), d •
            (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d)) • R ((a : ℂ) + (u : ℂ) * d))‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖d •
            (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d)) • R ((a : ℂ) + (u : ℂ) * d))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ),
            (Real.sqrt (α ^ 2 + 1) * (M * (1 + α) / (a - ω)) * Real.exp (t * a)) *
              Real.exp (-(t * α) * u) := by
          refine setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun u hu => ?_
          rw [norm_smul, norm_smul, Complex.norm_exp, hdnorm]
          have hre : ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d)).re = t * a + -(t * α) * u := by
            simp [d, Complex.mul_re]; ring
          rw [hre, Real.exp_add]
          have hR := hS.norm_resolvent_ray_le ha hα0.le hα hu.out.le hσ
          calc Real.sqrt (α ^ 2 + 1) *
                (Real.exp (t * a) * Real.exp (-(t * α) * u) * ‖R ((a : ℂ) + (u : ℂ) * d)‖)
              ≤ Real.sqrt (α ^ 2 + 1) *
                (Real.exp (t * a) * Real.exp (-(t * α) * u) * (M * (1 + α) / (a - ω))) := by gcongr
            _ = Real.sqrt (α ^ 2 + 1) * (M * (1 + α) / (a - ω)) * Real.exp (t * a) *
                  Real.exp (-(t * α) * u) := by ring
      _ = (Real.sqrt (α ^ 2 + 1) * (M * (1 + α) / (a - ω)) * Real.exp (t * a)) *
            ∫ u in Ioi (0 : ℝ), Real.exp (-(t * α) * u) := integral_const_mul _ _
      _ = (Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (t * α * (a - ω))) * Real.exp (t * a) := by
          rw [integral_exp_mul_Ioi (by nlinarith) 0]
          simp only [mul_zero, Real.exp_zero]
          have haω : a - ω ≠ 0 := (sub_pos.mpr ha).ne'
          field_simp [ht.ne', hα0.ne', haω]
  unfold dunfordOp sectorContourInt
  rw [norm_smul, norm_inv]
  have h2pi : ‖(2 : ℂ) * (π : ℂ) * I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [h2pi]
  have hU : ‖∫ u in Ioi (0 : ℝ), rayUp α •
      (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * rayUp α)) •
        R ((a : ℂ) + (u : ℂ) * rayUp α))‖ ≤
      (Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (t * α * (a - ω))) * Real.exp (t * a) := by
    simpa [rayUp] using hray 1 (by simp)
  have hD : ‖∫ u in Ioi (0 : ℝ), rayDn α •
      (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * rayDn α)) •
        R ((a : ℂ) + (u : ℂ) * rayDn α))‖ ≤
      (Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (t * α * (a - ω))) * Real.exp (t * a) := by
    have hD' := hray (-1) (by simp)
    have hdir : ((-α : ℂ) + ((-1 : ℝ) : ℂ) * I) = rayDn α := by simp [rayDn, sub_eq_add_neg]
    simpa only [hdir] using hD'
  have hsub := (norm_sub_le _ _).trans (add_le_add hU hD)
  calc (2 * π)⁻¹ * ‖(∫ u in Ioi (0 : ℝ), rayUp α •
          (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * rayUp α)) •
            R ((a : ℂ) + (u : ℂ) * rayUp α))) -
        (∫ u in Ioi (0 : ℝ), rayDn α •
          (Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * rayDn α)) •
            R ((a : ℂ) + (u : ℂ) * rayDn α)))‖
      ≤ (2 * π)⁻¹ * ((Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (t * α * (a - ω))) * Real.exp (t * a) +
          (Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (t * α * (a - ω))) * Real.exp (t * a)) := by
        gcongr
    _ = (Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (π * t * α * (a - ω))) * Real.exp (t * a) := by
        have haω : a - ω ≠ 0 := (sub_pos.mpr ha).ne'
        field_simp [Real.pi_pos.ne', ht.ne', hα0.ne', haω]
        ring

/-- Uniform exponential prefactor for `‖semigroup R ω θ t‖ ≤ semigroupBound θ M * exp (ω * t)`. -/
noncomputable def semigroupBound (θ M : ℝ) : ℝ :=
  max 1 (Real.sqrt ((defaultSlope θ) ^ 2 + 1) * M * (1 + defaultSlope θ) * Real.exp 1 /
    (π * defaultSlope θ))

lemma semigroupBound_pos (θ M : ℝ) : 0 < semigroupBound θ M :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- **M1 (Sharp exponential growth bound)**: `‖S t‖ ≤ C * Real.exp (ω * t)` for all `t ≥ 0`,
obtained by deforming the contour vertex to `a = ω + t⁻¹`. -/
theorem norm_semigroup_le (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖semigroup R ω θ t‖ ≤ semigroupBound θ M * Real.exp (ω * t) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp only [semigroup_zero, mul_zero, Real.exp_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
  · rw [semigroup_of_pos R ω θ htpos]
    set α := defaultSlope θ
    have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
    have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
    have ha : ω < ω + t⁻¹ := by linarith [inv_pos.mpr htpos]
    rw [dunfordOp_eq_of_admissible hS (by linarith) ha hα0 hα hα0 hα htpos]
    have hb := norm_dunfordOp_le hS ha hα0 hα htpos
    have hta : t * (ω + t⁻¹) = ω * t + 1 := by field_simp [htpos.ne']
    have heq : Real.sqrt (α ^ 2 + 1) * M * (1 + α) / (π * t * α * (ω + t⁻¹ - ω)) *
        Real.exp (t * (ω + t⁻¹)) =
        (Real.sqrt (α ^ 2 + 1) * M * (1 + α) * Real.exp 1 / (π * α)) * Real.exp (ω * t) := by
      rw [hta, Real.exp_add, add_sub_cancel_left]
      field_simp [Real.pi_pos.ne', htpos.ne', hα0.ne']
    rw [heq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **M1 (Shifted growth bound)**: `‖S t‖ ≤ C * Real.exp ((ω + δ) * t)` for all `δ ≥ 0`, `t ≥ 0`. -/
theorem norm_semigroup_le_shift (hS : IsSectorial T U R ω θ M) {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    ‖semigroup R ω θ t‖ ≤ semigroupBound θ M * Real.exp ((ω + δ) * t) := by
  refine (norm_semigroup_le hS ht).trans ?_
  have hC := (semigroupBound_pos θ M).le
  gcongr
  nlinarith

end DunfordM1

/-! ## 3. M2 — Semigroup law and commutation with resolvents -/

section SemigroupLawM2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- Pulling a fixed Banach-space vector out of a `ℂ`-valued Bochner integral. -/
private lemma integral_smul_const_C {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : α → ℂ) (c : F) :
    (∫ x, f x • c ∂μ) = (∫ x, f x ∂μ) • c :=
  integral_smul_const f c

/-- **M2 (Commutation with resolvents)**: `S t * R w = R w * S t` for all `t ≥ 0` and `w ∈ U`. -/
theorem semigroup_comm_resolvent (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 ≤ t)
    {w : ℂ} (hw : w ∈ U) :
    semigroup R ω θ t * R w = R w * semigroup R ω θ t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · rw [semigroup_of_pos R ω θ htpos]
    unfold dunfordOp
    set α := defaultSlope θ
    have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
    have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
    have hIU := integrableOn_dunford_rayUp hS (a := ω + 1) (by linarith) hα0 hα htpos
    have hID := integrableOn_dunford_rayDn hS (a := ω + 1) (by linarith) hα0 hα htpos
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    have h1 := sectorContourInt_clm_comp ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (R w))
      (v := ((ω + 1 : ℝ) : ℂ)) (α := α) (f := fun z => Complex.exp ((t : ℂ) * z) • R z) hIU hID
    have h2 := sectorContourInt_clm_comp (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (R w))
      (v := ((ω + 1 : ℝ) : ℂ)) (α := α) (f := fun z => Complex.exp ((t : ℂ) * z) • R z) hIU hID
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h1 h2
    rw [h1, h2]
    unfold sectorContourInt
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hmem : ((ω + 1 : ℝ) : ℂ) + (u : ℂ) * rayUp α ∈ U := by
        simpa [rayUp] using hS.rayPoint_mem_U (a := ω + 1) (by linarith) hα hu.out.le (σ := 1) (by simp)
      dsimp only
      rw [smul_mul_assoc, mul_smul_comm, hS.resolvent.comm hmem hw]
    · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hmem : ((ω + 1 : ℝ) : ℂ) + (u : ℂ) * rayDn α ∈ U := by
        simpa [rayDn, sub_eq_add_neg] using
          hS.rayPoint_mem_U (a := ω + 1) (by linarith) hα hu.out.le (σ := -1) (by simp)
      dsimp only
      rw [smul_mul_assoc, mul_smul_comm, hS.resolvent.comm hmem hw]

private def rayDir (α σ : ℝ) : ℂ := (-α : ℂ) + (σ : ℂ) * I

private def rayPt (a α σ u : ℝ) : ℂ := (a : ℂ) + (u : ℂ) * rayDir α σ

private lemma rayDir_one (α : ℝ) : rayDir α 1 = rayUp α := by
  simp [rayDir, rayUp]

private lemma rayDir_neg_one (α : ℝ) : rayDir α (-1) = rayDn α := by
  simp [rayDir, rayDn, sub_eq_add_neg]

private lemma rayPt_eq (a α σ u : ℝ) : (a : ℂ) + (u : ℂ) * rayDir α σ = rayPt a α σ u := rfl

omit [CompleteSpace E] in
/-- Joint integrability of the separated-contour Fubini kernel for the semigroup law. -/
private lemma semigroup_fubini_integrable (hS : IsSectorial T U R ω θ M)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (σ₁ σ₂ : ℝ) (hσ₁ : |σ₁| = 1) (hσ₂ : |σ₂| = 1) :
    Integrable (fun p : ℝ × ℝ =>
      ((rayDir (defaultSlope θ) σ₁ * rayDir (defaultSlope θ) σ₂) *
        Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) σ₁ p.1) *
        Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) σ₂ p.2) *
        (rayPt (ω + 2) (defaultSlope θ) σ₂ p.2 -
          rayPt (ω + 1) (defaultSlope θ) σ₁ p.1)⁻¹) •
        R (rayPt (ω + 1) (defaultSlope θ) σ₁ p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) ∧
    Integrable (fun p : ℝ × ℝ =>
      ((rayDir (defaultSlope θ) σ₁ * rayDir (defaultSlope θ) σ₂) *
        Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) σ₁ p.1) *
        Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) σ₂ p.2) *
        (rayPt (ω + 2) (defaultSlope θ) σ₂ p.2 -
          rayPt (ω + 1) (defaultSlope θ) σ₁ p.1)⁻¹) •
        R (rayPt (ω + 2) (defaultSlope θ) σ₂ p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set α := defaultSlope θ
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
  have hz_cont : Continuous (rayPt (ω + 1) α σ₁) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hw_cont : Continuous (rayPt (ω + 2) α σ₂) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hsep : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      1 ≤ (1 + α) * ‖rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u‖ := fun u v hu hv => by
    have h1 := rayPoint_sep (a₁ := ω + 1) (a₂ := ω + 2) (α := α) (u := u) (v := v)
      hα0.le hu hv σ₁ σ₂ hσ₁ hσ₂
    have heq : (ω + 2) - (ω + 1) = 1 := by ring
    rw [heq] at h1
    exact h1
  have hne : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      rayPt (ω + 2) α σ₂ p.2 - rayPt (ω + 1) α σ₁ p.1 ≠ 0 := by
    intro p hp h0
    have h1 := hsep p.1 p.2 hp.1.out.le hp.2.out.le
    rw [h0, norm_zero, mul_zero] at h1
    linarith
  have hsc_cont : ContinuousOn (fun p : ℝ × ℝ =>
      (rayDir α σ₁ * rayDir α σ₂) *
        Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ p.1) *
        Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ p.2) *
        (rayPt (ω + 2) α σ₂ p.2 - rayPt (ω + 1) α σ₁ p.1)⁻¹) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    have hc1 : Continuous (fun p : ℝ × ℝ =>
        (rayDir α σ₁ * rayDir α σ₂) *
          Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ p.1) *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ p.2)) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (hz_cont.comp continuous_fst)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (hw_cont.comp continuous_snd)))
    have hc2 : ContinuousOn (fun p : ℝ × ℝ =>
        (rayPt (ω + 2) α σ₂ p.2 - rayPt (ω + 1) α σ₁ p.1)⁻¹) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      ((hw_cont.comp continuous_snd).sub (hz_cont.comp continuous_fst)).continuousOn.inv₀ hne
    exact hc1.continuousOn.mul hc2
  have hdom_prod : ∀ C : ℝ, 0 ≤ C → Integrable (fun p : ℝ × ℝ =>
      (C * Real.exp (-(t * α) * p.1)) * Real.exp (-(s * α) * p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := fun C _ =>
    ((integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul C).mul_prod
      (integrableOn_exp_mul_Ioi (by nlinarith) 0)
  have hmeas_set : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hae_set : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hmeas_set
  have hinv_le : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ‖rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u‖⁻¹ ≤ 1 + α := by
    intro u v hu hv
    have h1 := hsep u v hu hv
    have hpos : 0 < ‖rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u‖ := by
      by_contra hle; push Not at hle
      have h0 : ‖rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u‖ = 0 :=
        le_antisymm hle (norm_nonneg _)
      rw [h0, mul_zero] at h1; linarith
    rw [inv_le_iff_one_le_mul₀' hpos, mul_comm]; exact h1
  set C₁ : ℝ := ‖rayDir α σ₁ * rayDir α σ₂‖ * Real.exp (t * (ω + 1)) * Real.exp (s * (ω + 2)) *
    (1 + α) * (M * (1 + α))
  have hC₁ : 0 ≤ C₁ := by have := hS.M_pos; positivity
  constructor
  · refine (hdom_prod C₁ hC₁).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      have hRz : ContinuousOn (fun p : ℝ × ℝ => R (rayPt (ω + 1) α σ₁ p.1))
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        hS.continuousOn.comp (hz_cont.comp continuous_fst).continuousOn fun p hp =>
          hS.rayPoint_mem_U (a := ω + 1) (by linarith) hα hp.1.out.le hσ₁
      exact (hsc_cont.smul hRz).aestronglyMeasurable hmeas_set
    · filter_upwards [hae_set] with p hp
      rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_exp, Complex.norm_exp]
      have hre1 : ((t : ℂ) * rayPt (ω + 1) α σ₁ p.1).re = t * (ω + 1) + -(t * α) * p.1 := by
        simp [rayPt, rayDir, Complex.mul_re]; ring
      have hre2 : ((s : ℂ) * rayPt (ω + 2) α σ₂ p.2).re = s * (ω + 2) + -(s * α) * p.2 := by
        simp [rayPt, rayDir, Complex.mul_re]; ring
      rw [hre1, hre2, Real.exp_add, Real.exp_add]
      have hR : ‖R (rayPt (ω + 1) α σ₁ p.1)‖ ≤ M * (1 + α) := by
        simpa [rayPt, rayDir] using hS.norm_resolvent_ray_le (a := ω + 1) (by linarith) hα0.le hα
          hp.1.out.le hσ₁
      have hI := hinv_le p.1 p.2 hp.1.out.le hp.2.out.le
      calc ‖rayDir α σ₁ * rayDir α σ₂‖ * (Real.exp (t * (ω + 1)) * Real.exp (-(t * α) * p.1)) *
            (Real.exp (s * (ω + 2)) * Real.exp (-(s * α) * p.2)) *
            ‖rayPt (ω + 2) α σ₂ p.2 - rayPt (ω + 1) α σ₁ p.1‖⁻¹ *
            ‖R (rayPt (ω + 1) α σ₁ p.1)‖
          ≤ ‖rayDir α σ₁ * rayDir α σ₂‖ * (Real.exp (t * (ω + 1)) * Real.exp (-(t * α) * p.1)) *
            (Real.exp (s * (ω + 2)) * Real.exp (-(s * α) * p.2)) * (1 + α) * (M * (1 + α)) := by
            gcongr
        _ = C₁ * Real.exp (-(t * α) * p.1) * Real.exp (-(s * α) * p.2) := by
            simp only [C₁]; ring
  · refine (hdom_prod C₁ hC₁).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      have hRw : ContinuousOn (fun p : ℝ × ℝ => R (rayPt (ω + 2) α σ₂ p.2))
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        hS.continuousOn.comp (hw_cont.comp continuous_snd).continuousOn fun p hp =>
          hS.rayPoint_mem_U (a := ω + 2) (by linarith) hα hp.2.out.le hσ₂
      exact (hsc_cont.smul hRw).aestronglyMeasurable hmeas_set
    · filter_upwards [hae_set] with p hp
      rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_exp, Complex.norm_exp]
      have hre1 : ((t : ℂ) * rayPt (ω + 1) α σ₁ p.1).re = t * (ω + 1) + -(t * α) * p.1 := by
        simp [rayPt, rayDir, Complex.mul_re]; ring
      have hre2 : ((s : ℂ) * rayPt (ω + 2) α σ₂ p.2).re = s * (ω + 2) + -(s * α) * p.2 := by
        simp [rayPt, rayDir, Complex.mul_re]; ring
      rw [hre1, hre2, Real.exp_add, Real.exp_add]
      have hR : ‖R (rayPt (ω + 2) α σ₂ p.2)‖ ≤ M * (1 + α) := by
        have h1 := hS.norm_resolvent_ray_le (a := ω + 2) (by linarith) hα0.le hα hp.2.out.le hσ₂
        have h2 : M * (1 + α) / (ω + 2 - ω) ≤ M * (1 + α) := by
          have : ω + 2 - ω = 2 := by ring
          rw [this]; have := hS.M_pos; nlinarith
        exact h1.trans h2
      have hI := hinv_le p.1 p.2 hp.1.out.le hp.2.out.le
      calc ‖rayDir α σ₁ * rayDir α σ₂‖ * (Real.exp (t * (ω + 1)) * Real.exp (-(t * α) * p.1)) *
            (Real.exp (s * (ω + 2)) * Real.exp (-(s * α) * p.2)) *
            ‖rayPt (ω + 2) α σ₂ p.2 - rayPt (ω + 1) α σ₁ p.1‖⁻¹ *
            ‖R (rayPt (ω + 2) α σ₂ p.2)‖
          ≤ ‖rayDir α σ₁ * rayDir α σ₂‖ * (Real.exp (t * (ω + 1)) * Real.exp (-(t * α) * p.1)) *
            (Real.exp (s * (ω + 2)) * Real.exp (-(s * α) * p.2)) * (1 + α) * (M * (1 + α)) := by
            gcongr
        _ = C₁ * Real.exp (-(t * α) * p.1) * Real.exp (-(s * α) * p.2) := by
            simp only [C₁]; ring

/-- Pairwise ray product decomposition via the resolvent identity and Fubini on `Ioi 0 × Ioi 0`. -/
private lemma semigroup_ray_pair_mul (hS : IsSectorial T U R ω θ M)
    {t s : ℝ} (htpos : 0 < t) (hspos : 0 < s) (σ₁ σ₂ : ℝ) (hσ₁ : |σ₁| = 1) (hσ₂ : |σ₂| = 1) :
    (∫ u in Ioi (0 : ℝ), rayDir (defaultSlope θ) σ₁ •
        (Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) σ₁ u) •
          R (rayPt (ω + 1) (defaultSlope θ) σ₁ u))) *
      (∫ v in Ioi (0 : ℝ), rayDir (defaultSlope θ) σ₂ •
        (Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) σ₂ v) •
          R (rayPt (ω + 2) (defaultSlope θ) σ₂ v))) =
      (∫ u in Ioi (0 : ℝ),
        (∫ v in Ioi (0 : ℝ), rayDir (defaultSlope θ) σ₂ •
          ((rayPt (ω + 2) (defaultSlope θ) σ₂ v - rayPt (ω + 1) (defaultSlope θ) σ₁ u)⁻¹ *
            Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) σ₂ v))) •
          (rayDir (defaultSlope θ) σ₁ •
            (Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) σ₁ u) •
              R (rayPt (ω + 1) (defaultSlope θ) σ₁ u)))) -
      (∫ v in Ioi (0 : ℝ),
        (∫ u in Ioi (0 : ℝ), rayDir (defaultSlope θ) σ₁ •
          ((rayPt (ω + 2) (defaultSlope θ) σ₂ v - rayPt (ω + 1) (defaultSlope θ) σ₁ u)⁻¹ *
            Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) σ₁ u))) •
          (rayDir (defaultSlope θ) σ₂ •
            (Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) σ₂ v) •
              R (rayPt (ω + 2) (defaultSlope θ) σ₂ v)))) := by
  set α := defaultSlope θ
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
  have hI₁ : IntegrableOn (fun u : ℝ => rayDir α σ₁ •
      (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) • R (rayPt (ω + 1) α σ₁ u))) (Ioi 0) :=
    integrableOn_dunford_ray hS (a := ω + 1) (by linarith) hα0 hα htpos hσ₁
  have hI₂ : IntegrableOn (fun v : ℝ => rayDir α σ₂ •
      (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) • R (rayPt (ω + 2) α σ₂ v))) (Ioi 0) :=
    integrableOn_dunford_ray hS (a := ω + 2) (by linarith) hα0 hα hspos hσ₂
  have hfab := semigroup_fubini_integrable hS htpos hspos σ₁ σ₂ hσ₁ hσ₂
  have hA_int := hfab.1
  have hB_int := hfab.2
  have hmul_out : (∫ u in Ioi (0 : ℝ), rayDir α σ₁ •
        (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) • R (rayPt (ω + 1) α σ₁ u))) *
      (∫ v in Ioi (0 : ℝ), rayDir α σ₂ •
        (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) • R (rayPt (ω + 2) α σ₂ v))) =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        (rayDir α σ₁ • (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) •
          R (rayPt (ω + 1) α σ₁ u))) *
        (rayDir α σ₂ • (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) •
          R (rayPt (ω + 2) α σ₂ v))) := by
    have h1 := ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip
      (∫ v in Ioi (0 : ℝ), rayDir α σ₂ •
        (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) •
          R (rayPt (ω + 2) α σ₂ v)))).integral_comp_comm hI₁
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have h2 := (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)
      (rayDir α σ₁ • (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) •
        R (rayPt (ω + 1) α σ₁ u)))).integral_comp_comm hI₂
    simp only [ContinuousLinearMap.mul_apply'] at h2
    exact h2.symm
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ),
      (rayDir α σ₁ • (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) •
          R (rayPt (ω + 1) α σ₁ u))) *
        (rayDir α σ₂ • (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) •
          R (rayPt (ω + 2) α σ₂ v))) =
        (((rayDir α σ₁ * rayDir α σ₂) * Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) *
          (rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u)⁻¹) • R (rayPt (ω + 1) α σ₁ u)) -
        (((rayDir α σ₁ * rayDir α σ₂) * Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) *
          (rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u)⁻¹) • R (rayPt (ω + 2) α σ₂ v)) := by
    intro u hu v hv
    have hzu : rayPt (ω + 1) α σ₁ u ∈ U :=
      hS.rayPoint_mem_U (a := ω + 1) (by linarith) hα hu.out.le hσ₁
    have hwv : rayPt (ω + 2) α σ₂ v ∈ U :=
      hS.rayPoint_mem_U (a := ω + 2) (by linarith) hα hv.out.le hσ₂
    have hne : rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u ≠ 0 := by
      intro h0
      have hsep := rayPoint_sep (a₁ := ω + 1) (a₂ := ω + 2) (α := α) (u := u) (v := v)
        hα0.le hu.out.le hv.out.le σ₁ σ₂ hσ₁ hσ₂
      change (ω + 2) - (ω + 1) ≤ (1 + α) * ‖rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u‖ at hsep
      rw [h0, norm_zero, mul_zero] at hsep; linarith
    have hid : R (rayPt (ω + 1) α σ₁ u) * R (rayPt (ω + 2) α σ₂ v) =
        (rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u)⁻¹ •
          (R (rayPt (ω + 1) α σ₁ u) - R (rayPt (ω + 2) α σ₂ v)) := by
      have h := hS.resolvent.identity hzu hwv
      rw [h, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hcoeff : rayDir α σ₁ * (rayDir α σ₂ * (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) *
        (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) *
          (rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u)⁻¹))) =
        (rayDir α σ₁ * rayDir α σ₂) * Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) *
          (rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u)⁻¹ := by ring
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hid,
      smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
    simp only [smul_smul, hcoeff]
  rw [hmul_out]
  have hsplit : (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        (rayDir α σ₁ • (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) •
          R (rayPt (ω + 1) α σ₁ u))) *
        (rayDir α σ₂ • (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) •
          R (rayPt (ω + 2) α σ₂ v)))) =
      (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        ((rayDir α σ₁ * rayDir α σ₂) * Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) *
          (rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u)⁻¹) • R (rayPt (ω + 1) α σ₁ u)) -
      (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        ((rayDir α σ₁ * rayDir α σ₂) * Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) *
          (rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u)⁻¹) • R (rayPt (ω + 2) α σ₂ v)) := by
    have hA_iter := hA_int.integral_prod_left
    have hB_iter := hB_int.integral_prod_left
    rw [← integral_sub hA_iter hB_iter]
    have hA_ae := hA_int.prod_right_ae
    have hB_ae := hB_int.prod_right_ae
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hA_ae, hB_ae] with u hu hAu hBu
    rw [← integral_sub hAu hBu]
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv => hpt u hu v hv
  rw [hsplit]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [← integral_smul_const_C (F := E →L[ℂ] E)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [smul_smul, smul_eq_mul]
    refine congrArg (· • R (rayPt (ω + 1) α σ₁ u)) ?_
    ring
  · rw [MeasureTheory.integral_integral_swap
      (f := fun u v => ((rayDir α σ₁ * rayDir α σ₂) *
        Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) *
        Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) *
        (rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α σ₁ u)⁻¹) • R (rayPt (ω + 2) α σ₂ v)) hB_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [← integral_smul_const_C (F := E →L[ℂ] E)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [smul_smul, smul_eq_mul]
    refine congrArg (· • R (rayPt (ω + 2) α σ₂ v)) ?_
    ring

/-- Combine the upper and lower `w`-rays inside the `z`-integral via Cauchy's residue formula
`sectorContourInt_exp_div_left`. -/
private lemma semigroup_combine_z (hS : IsSectorial T U R ω θ M)
    {t s : ℝ} (htpos : 0 < t) (hspos : 0 < s) (σ₁ : ℝ) (hσ₁ : |σ₁| = 1) :
    (∫ u in Ioi (0 : ℝ),
      (∫ v in Ioi (0 : ℝ), rayDir (defaultSlope θ) 1 •
        ((rayPt (ω + 2) (defaultSlope θ) 1 v - rayPt (ω + 1) (defaultSlope θ) σ₁ u)⁻¹ *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) 1 v))) •
        (rayDir (defaultSlope θ) σ₁ •
          (Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) σ₁ u) •
            R (rayPt (ω + 1) (defaultSlope θ) σ₁ u)))) -
    (∫ u in Ioi (0 : ℝ),
      (∫ v in Ioi (0 : ℝ), rayDir (defaultSlope θ) (-1) •
        ((rayPt (ω + 2) (defaultSlope θ) (-1) v - rayPt (ω + 1) (defaultSlope θ) σ₁ u)⁻¹ *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) (-1) v))) •
        (rayDir (defaultSlope θ) σ₁ •
          (Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) σ₁ u) •
            R (rayPt (ω + 1) (defaultSlope θ) σ₁ u)))) =
    (2 * π * I) • ∫ u in Ioi (0 : ℝ),
      rayDir (defaultSlope θ) σ₁ •
        (Complex.exp (((t + s : ℝ) : ℂ) * rayPt (ω + 1) (defaultSlope θ) σ₁ u) •
          R (rayPt (ω + 1) (defaultSlope θ) σ₁ u)) := by
  set α := defaultSlope θ
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hfabU := (semigroup_fubini_integrable hS htpos hspos σ₁ 1 hσ₁ (by simp)).1
  have hfabD := (semigroup_fubini_integrable hS htpos hspos σ₁ (-1) hσ₁ (by simp)).1
  have hAU_int : IntegrableOn (fun u : ℝ =>
      (∫ v in Ioi (0 : ℝ), rayDir α 1 •
        ((rayPt (ω + 2) α 1 v - rayPt (ω + 1) α σ₁ u)⁻¹ *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α 1 v))) •
        (rayDir α σ₁ •
          (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) • R (rayPt (ω + 1) α σ₁ u)))) (Ioi 0) := by
    refine hfabU.integral_prod_left.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [← integral_smul_const_C (F := E →L[ℂ] E)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [smul_smul, smul_eq_mul]
    refine congrArg (· • R (rayPt (ω + 1) α σ₁ u)) ?_
    ring
  have hAD_int : IntegrableOn (fun u : ℝ =>
      (∫ v in Ioi (0 : ℝ), rayDir α (-1) •
        ((rayPt (ω + 2) α (-1) v - rayPt (ω + 1) α σ₁ u)⁻¹ *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α (-1) v))) •
        (rayDir α σ₁ •
          (Complex.exp ((t : ℂ) * rayPt (ω + 1) α σ₁ u) • R (rayPt (ω + 1) α σ₁ u)))) (Ioi 0) := by
    refine hfabD.integral_prod_left.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [← integral_smul_const_C (F := E →L[ℂ] E)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [smul_smul, smul_eq_mul]
    refine congrArg (· • R (rayPt (ω + 1) α σ₁ u)) ?_
    ring
  rw [← integral_sub hAU_int hAD_int, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [← sub_smul]
  have hw : (∫ v in Ioi (0 : ℝ), rayDir α 1 •
        ((rayPt (ω + 2) α 1 v - rayPt (ω + 1) α σ₁ u)⁻¹ *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α 1 v))) -
      (∫ v in Ioi (0 : ℝ), rayDir α (-1) •
        ((rayPt (ω + 2) α (-1) v - rayPt (ω + 1) α σ₁ u)⁻¹ *
          Complex.exp ((s : ℂ) * rayPt (ω + 2) α (-1) v))) =
      2 * π * I * Complex.exp ((s : ℂ) * rayPt (ω + 1) α σ₁ u) := by
    have hcont := sectorContourInt_exp_div_left (v := ((ω + 2 : ℝ) : ℂ)) (α := α) (t := s)
      (w := rayPt (ω + 1) α σ₁ u) hα0 hspos (by
        have hzre : (rayPt (ω + 1) α σ₁ u).re = ω + 1 - α * u := by
          simp [rayPt, rayDir]; ring
        have hzim : |(rayPt (ω + 1) α σ₁ u).im - ((ω + 2 : ℝ) : ℂ).im| = u := by
          have : (rayPt (ω + 1) α σ₁ u).im = u * σ₁ := by simp [rayPt, rayDir]
          simp [this, abs_mul, abs_of_pos hu.out, hσ₁]
        simp only [Complex.ofReal_re, hzre, hzim]; linarith)
    simpa only [sectorContourInt, ← rayDir_one, ← rayDir_neg_one, rayPt_eq] using hcont
  rw [hw]
  simp only [smul_smul]
  refine congrArg (· • R (rayPt (ω + 1) α σ₁ u)) ?_
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Combine the upper and lower `z`-rays inside the `w`-integral via `sectorContourInt_exp_div_right`
(which vanishes since `w` lies strictly to the right of the `z`-contour). -/
private lemma semigroup_combine_w (hS : IsSectorial T U R ω θ M)
    {t s : ℝ} (htpos : 0 < t) (hspos : 0 < s) (σ₂ : ℝ) (hσ₂ : |σ₂| = 1) :
    (∫ v in Ioi (0 : ℝ),
      (∫ u in Ioi (0 : ℝ), rayDir (defaultSlope θ) 1 •
        ((rayPt (ω + 2) (defaultSlope θ) σ₂ v - rayPt (ω + 1) (defaultSlope θ) 1 u)⁻¹ *
          Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) 1 u))) •
        (rayDir (defaultSlope θ) σ₂ •
          (Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) σ₂ v) •
            R (rayPt (ω + 2) (defaultSlope θ) σ₂ v)))) -
    (∫ v in Ioi (0 : ℝ),
      (∫ u in Ioi (0 : ℝ), rayDir (defaultSlope θ) (-1) •
        ((rayPt (ω + 2) (defaultSlope θ) σ₂ v - rayPt (ω + 1) (defaultSlope θ) (-1) u)⁻¹ *
          Complex.exp ((t : ℂ) * rayPt (ω + 1) (defaultSlope θ) (-1) u))) •
        (rayDir (defaultSlope θ) σ₂ •
          (Complex.exp ((s : ℂ) * rayPt (ω + 2) (defaultSlope θ) σ₂ v) •
            R (rayPt (ω + 2) (defaultSlope θ) σ₂ v)))) = 0 := by
  set α := defaultSlope θ
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hfabU := (semigroup_fubini_integrable hS htpos hspos 1 σ₂ (by simp) hσ₂).2
  have hfabD := (semigroup_fubini_integrable hS htpos hspos (-1) σ₂ (by simp) hσ₂).2
  have hBU_int : IntegrableOn (fun v : ℝ =>
      (∫ u in Ioi (0 : ℝ), rayDir α 1 •
        ((rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α 1 u)⁻¹ *
          Complex.exp ((t : ℂ) * rayPt (ω + 1) α 1 u))) •
        (rayDir α σ₂ •
          (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) • R (rayPt (ω + 2) α σ₂ v)))) (Ioi 0) := by
    refine hfabU.integral_prod_right.congr (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← integral_smul_const_C (F := E →L[ℂ] E)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [smul_smul, smul_eq_mul]
    refine congrArg (· • R (rayPt (ω + 2) α σ₂ v)) ?_
    ring
  have hBD_int : IntegrableOn (fun v : ℝ =>
      (∫ u in Ioi (0 : ℝ), rayDir α (-1) •
        ((rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α (-1) u)⁻¹ *
          Complex.exp ((t : ℂ) * rayPt (ω + 1) α (-1) u))) •
        (rayDir α σ₂ •
          (Complex.exp ((s : ℂ) * rayPt (ω + 2) α σ₂ v) • R (rayPt (ω + 2) α σ₂ v)))) (Ioi 0) := by
    refine hfabD.integral_prod_right.congr (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← integral_smul_const_C (F := E →L[ℂ] E)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [smul_smul, smul_eq_mul]
    refine congrArg (· • R (rayPt (ω + 2) α σ₂ v)) ?_
    ring
  rw [← integral_sub hBU_int hBD_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  rw [← sub_smul]
  have hz : (∫ u in Ioi (0 : ℝ), rayDir α 1 •
        ((rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α 1 u)⁻¹ *
          Complex.exp ((t : ℂ) * rayPt (ω + 1) α 1 u))) -
      (∫ u in Ioi (0 : ℝ), rayDir α (-1) •
        ((rayPt (ω + 2) α σ₂ v - rayPt (ω + 1) α (-1) u)⁻¹ *
          Complex.exp ((t : ℂ) * rayPt (ω + 1) α (-1) u))) = 0 := by
    set wv := rayPt (ω + 2) α σ₂ v
    have hneg : (fun z : ℂ => (wv - z)⁻¹ * Complex.exp ((t : ℂ) * z)) =
        fun z => (-1 : ℂ) • ((z - wv)⁻¹ * Complex.exp ((t : ℂ) * z)) := by
      funext z; simp only [smul_eq_mul, neg_one_mul]
      rw [← neg_mul, ← inv_neg, neg_sub]
    have hz0 : sectorContourInt ((ω + 1 : ℝ) : ℂ) α
        (fun z => (wv - z)⁻¹ * Complex.exp ((t : ℂ) * z)) = 0 := by
      rw [hneg, sectorContourInt_smul]
      have hright := sectorContourInt_exp_div_right (v := ((ω + 1 : ℝ) : ℂ)) (α := α) (t := t)
        (w := wv) hα0 htpos (by
          have hwre : wv.re = ω + 2 - α * v := by simp [wv, rayPt, rayDir]; ring
          have hwim : |wv.im - ((ω + 1 : ℝ) : ℂ).im| = v := by
            have : wv.im = v * σ₂ := by simp [wv, rayPt, rayDir]
            simp [this, abs_mul, abs_of_pos hv.out, hσ₂]
          simp only [Complex.ofReal_re, hwre, hwim]; linarith)
      rw [hright, smul_zero]
    simpa only [sectorContourInt, ← rayDir_one, ← rayDir_neg_one, rayPt_eq] using hz0
  rw [hz, zero_smul]

/-- **M2 (The semigroup law)**: `S t * S s = S (t + s)` for all `t, s ≥ 0`. -/
theorem semigroup_mul (hS : IsSectorial T U R ω θ M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    semigroup R ω θ t * semigroup R ω θ s = semigroup R ω θ (t + s) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simp
  rw [semigroup_of_pos R ω θ htpos, semigroup_of_pos R ω θ hspos,
    semigroup_of_pos R ω θ (add_pos htpos hspos)]
  set α := defaultSlope θ
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
  -- Shift `S s` to the parallel contour at vertex `ω + 2`
  rw [dunfordOp_eq_of_admissible hS (a₀ := ω + 1) (a₁ := ω + 2) (by linarith) (by linarith)
    hα0 hα hα0 hα hspos]
  unfold dunfordOp
  rw [smul_mul_assoc, mul_smul_comm]
  have hprod_eq :
      sectorContourInt ((ω + 1 : ℝ) : ℂ) α (fun z => Complex.exp ((t : ℂ) * z) • R z) *
      sectorContourInt ((ω + 2 : ℝ) : ℂ) α (fun w => Complex.exp ((s : ℂ) * w) • R w) =
      (2 * π * I) • sectorContourInt ((ω + 1 : ℝ) : ℂ) α
        (fun z => Complex.exp (((t + s : ℝ) : ℂ) * z) • R z) := by
    have hUU := semigroup_ray_pair_mul hS htpos hspos 1 1 (by simp) (by simp)
    have hUD := semigroup_ray_pair_mul hS htpos hspos 1 (-1) (by simp) (by simp)
    have hDU := semigroup_ray_pair_mul hS htpos hspos (-1) 1 (by simp) (by simp)
    have hDD := semigroup_ray_pair_mul hS htpos hspos (-1) (-1) (by simp) (by simp)
    have hzU := semigroup_combine_z hS htpos hspos 1 (by simp)
    have hzD := semigroup_combine_z hS htpos hspos (-1) (by simp)
    have hwU := semigroup_combine_w hS htpos hspos 1 (by simp)
    have hwD := semigroup_combine_w hS htpos hspos (-1) (by simp)
    unfold sectorContourInt
    simp only [← rayDir_one, ← rayDir_neg_one, rayPt_eq]
    rw [sub_mul, mul_sub, mul_sub, hUU, hUD, hDU, hDD, smul_sub]
    linear_combination (norm := module) hzU - hzD - hwU + hwD
  rw [hprod_eq, smul_smul, smul_smul]
  have h2pi_ne : (2 : ℂ) * (π : ℂ) * I ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  refine congrArg (· • sectorContourInt ((ω + 1 : ℝ) : ℂ) α
    (fun z => Complex.exp (((t + s : ℝ) : ℂ) * z) • R z)) ?_
  rw [mul_assoc, inv_mul_cancel₀ h2pi_ne, mul_one]

end SemigroupLawM2

/-! ## 4. M3 — Generator, domain mapping, differentiability, and strong continuity -/

section GeneratorM3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

omit [CompleteSpace E] in
/-- **M3 (Operator-norm differentiability on `(0, ∞)`)**: for `t > 0`, `S` is differentiable in
operator norm at `t` with derivative `dunfordDerivOp R (ω + 1) (defaultSlope θ) t`. -/
theorem semigroup_hasDerivAt (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (semigroup R ω θ) (dunfordDerivOp R (ω + 1) (defaultSlope θ) t) t := by
  set α := defaultSlope θ
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
  have hray : ∀ (σ : ℝ), |σ| = 1 →
      let d : ℂ := (-α : ℂ) + (σ : ℂ) * I
      let z : ℝ → ℂ := fun u => ((ω + 1 : ℝ) : ℂ) + (u : ℂ) * d
      HasDerivAt (fun τ : ℝ => ∫ u in Ioi (0 : ℝ), d • (Complex.exp ((τ : ℂ) * z u) • R (z u)))
        (∫ u in Ioi (0 : ℝ), d • ((z u * Complex.exp ((t : ℂ) * z u)) • R (z u))) t := by
    intro σ hσ d z
    set sset : Set ℝ := Ioo (t / 2) (t + 1)
    have hs_nhds : sset ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    set C₀ : ℝ := ‖d‖ * (M * (1 + α)) * Real.exp ((t + 1) * |ω + 1|)
    have hC₀ : 0 ≤ C₀ := by have := hS.M_pos; positivity
    let bound : ℝ → ℝ := fun u => (C₀ * |ω + 1| + C₀ * ‖d‖ * u) * Real.exp (-(t / 2 * α) * u)
    have hbound_int : IntegrableOn bound (Ioi 0) :=
      integrableOn_linear_mul_exp_Ioi (by positivity) (by positivity) (by positivity)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun (τ : ℝ) (u : ℝ) => d • (Complex.exp ((τ : ℂ) * z u) • R (z u)))
      (F' := fun (τ : ℝ) (u : ℝ) => d • ((z u * Complex.exp ((τ : ℂ) * z u)) • R (z u)))
      hs_nhds
      (by
        filter_upwards [Ioi_mem_nhds ht] with τ hτ
        exact (integrableOn_dunford_ray hS (by linarith) hα0 hα hτ hσ).aestronglyMeasurable)
      (integrableOn_dunford_ray hS (by linarith) hα0 hα ht hσ)
      (integrableOn_dunfordDeriv_ray hS (by linarith) hα0 hα ht hσ).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu τ hτ
        rw [norm_smul, norm_smul, norm_mul, Complex.norm_exp]
        have hre : ((τ : ℂ) * z u).re = τ * (ω + 1) + -(τ * α) * u := by
          simp [z, d, Complex.mul_re]; ring
        rw [hre, Real.exp_add]
        have hτ_pos : 0 < τ := lt_trans (half_pos ht) hτ.1
        have hτ_le1 : τ * (ω + 1) ≤ (t + 1) * |ω + 1| := by
          calc τ * (ω + 1) ≤ τ * |ω + 1| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hτ_pos.le
            _ ≤ (t + 1) * |ω + 1| :=
                mul_le_mul_of_nonneg_right hτ.2.le (abs_nonneg _)
        have hτ_le2 : -(τ * α) * u ≤ -(t / 2 * α) * u := by
          have : t / 2 * α ≤ τ * α := mul_le_mul_of_nonneg_right hτ.1.le hα0.le
          nlinarith [hu.out]
        have hz_le : ‖z u‖ ≤ |ω + 1| + ‖d‖ * u := by
          calc ‖z u‖ ≤ ‖((ω + 1 : ℝ) : ℂ)‖ + ‖(u : ℂ) * d‖ := norm_add_le _ _
            _ = |ω + 1| + ‖d‖ * u := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hu.out, mul_comm]
        have hR : ‖R (z u)‖ ≤ M * (1 + α) := by
          simpa [z, d] using hS.norm_resolvent_ray_le (a := ω + 1) (by linarith) hα0.le hα
            hu.out.le hσ
        have hexp1 : Real.exp (τ * (ω + 1)) ≤ Real.exp ((t + 1) * |ω + 1|) :=
          Real.exp_le_exp.mpr hτ_le1
        have hexp2 : Real.exp (-(τ * α) * u) ≤ Real.exp (-(t / 2 * α) * u) :=
          Real.exp_le_exp.mpr hτ_le2
        have hu0 : 0 ≤ u := hu.out.le
        calc ‖d‖ * (‖z u‖ * (Real.exp (τ * (ω + 1)) * Real.exp (-(τ * α) * u)) * ‖R (z u)‖)
            ≤ ‖d‖ * ((|ω + 1| + ‖d‖ * u) *
                (Real.exp ((t + 1) * |ω + 1|) * Real.exp (-(t / 2 * α) * u)) *
                (M * (1 + α))) := by gcongr
          _ = bound u := by simp only [bound, C₀]; ring)
      hbound_int
      (by
        refine ae_of_all _ fun u τ _ => ?_
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z u) (z u) τ := by
          simpa using (hasDerivAt_id' τ).ofReal_comp.mul_const (z u)
        have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z u))
            (z u * Complex.exp ((τ : ℂ) * z u)) τ := by
          simpa [mul_comm] using h1.cexp
        have h3 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z u) • R (z u))
            ((z u * Complex.exp ((τ : ℂ) * z u)) • R (z u)) τ :=
          h2.smul_const (R (z u))
        exact h3.const_smul d)
    exact hres.2
  have hU := hray 1 (by simp)
  have hD := hray (-1) (by simp)
  have hsub := (hU.sub hD).const_smul (2 * π * I)⁻¹
  have hdun : HasDerivAt (fun τ : ℝ => dunfordOp R (ω + 1) α τ)
      (dunfordDerivOp R (ω + 1) α t) t := by
    refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).congr_deriv ?_
    · simp [dunfordOp, sectorContourInt, rayUp, rayDn, sub_eq_add_neg]
    · simp [dunfordDerivOp, sectorContourInt, rayUp, rayDn, sub_eq_add_neg]
  refine hdun.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact semigroup_of_pos R ω θ hτ

/-- Factorization of `S t` through a fixed resolvent `R (ω + 1)`:
`S t = R (ω + 1) * ((ω + 1) • S t - dunfordDerivOp R (ω + 1) (defaultSlope θ) t)` for `t > 0`. -/
lemma semigroup_factor (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 < t) :
    semigroup R ω θ t =
      R ((ω + 1 : ℝ) : ℂ) *
        (((ω + 1 : ℝ) : ℂ) • semigroup R ω θ t -
          dunfordDerivOp R (ω + 1) (defaultSlope θ) t) := by
  rw [semigroup_of_pos R ω θ ht]
  set α := defaultSlope θ
  set z₀ : ℂ := ((ω + 1 : ℝ) : ℂ)
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
  have hz₀ : z₀ ∈ U := hS.real_mem_U (by linarith)
  have hIU := integrableOn_dunford_rayUp hS (a := ω + 1) (by linarith) hα0 hα ht
  have hID := integrableOn_dunford_rayDn hS (a := ω + 1) (by linarith) hα0 hα ht
  have hDU := integrableOn_dunfordDeriv_rayUp hS (a := ω + 1) (by linarith) hα0 hα ht
  have hDD := integrableOn_dunfordDeriv_rayDn hS (a := ω + 1) (by linarith) hα0 hα ht
  have h1U : IntegrableOn (fun u : ℝ => rayUp α •
      (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α)) • (1 : E →L[ℂ] E))) (Ioi 0) := by
    have hsc : IntegrableOn (fun u : ℝ =>
        Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α))) (Ioi 0) := by
      have ha : ((t : ℂ) * rayUp α).re < 0 := by simp [Complex.mul_re, rayUp]; nlinarith
      have hdom : IntegrableOn (fun u : ℝ => Real.exp (t * z₀.re) * Real.exp (-(t * α) * u))
          (Ioi 0) := (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
      refine hdom.mono' ?_ ?_
      · have hlin : Continuous (fun u : ℝ => z₀ + (u : ℂ) * rayUp α) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (Complex.continuous_exp.comp (continuous_const.mul hlin)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [Complex.norm_exp]
        have hre : ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α)).re = t * z₀.re + -(t * α) * u := by
          simp [Complex.mul_re, rayUp]; ring
        rw [hre, Real.exp_add]
    exact (hsc.smul_const (1 : E →L[ℂ] E)).smul (rayUp α)
  have h1D : IntegrableOn (fun u : ℝ => rayDn α •
      (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α)) • (1 : E →L[ℂ] E))) (Ioi 0) := by
    have hsc : IntegrableOn (fun u : ℝ =>
        Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α))) (Ioi 0) := by
      have hdom : IntegrableOn (fun u : ℝ => Real.exp (t * z₀.re) * Real.exp (-(t * α) * u))
          (Ioi 0) := (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
      refine hdom.mono' ?_ ?_
      · have hlin : Continuous (fun u : ℝ => z₀ + (u : ℂ) * rayDn α) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (Complex.continuous_exp.comp (continuous_const.mul hlin)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [Complex.norm_exp]
        have hre : ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α)).re = t * z₀.re + -(t * α) * u := by
          simp [Complex.mul_re, rayDn]; ring
        rw [hre, Real.exp_add]
    exact (hsc.smul_const (1 : E →L[ℂ] E)).smul (rayDn α)
  -- `∫_Γ e^{tz} • 1 dz = 0`
  have hzero1 : sectorContourInt z₀ α
      (fun z => Complex.exp ((t : ℂ) * z) • (1 : E →L[ℂ] E)) = 0 := by
    unfold sectorContourInt
    have h1 : (∫ u in Ioi (0 : ℝ), rayUp α •
          (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α)) • (1 : E →L[ℂ] E))) =
        (∫ u in Ioi (0 : ℝ), rayUp α • Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α))) •
          (1 : E →L[ℂ] E) := by
      rw [← integral_smul_const_C (F := E →L[ℂ] E)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [smul_smul, smul_eq_mul]
    have h2 : (∫ u in Ioi (0 : ℝ), rayDn α •
          (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α)) • (1 : E →L[ℂ] E))) =
        (∫ u in Ioi (0 : ℝ), rayDn α • Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α))) •
          (1 : E →L[ℂ] E) := by
      rw [← integral_smul_const_C (F := E →L[ℂ] E)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [smul_smul, smul_eq_mul]
    rw [h1, h2, ← sub_smul]
    change sectorContourInt z₀ α (fun z => Complex.exp ((t : ℂ) * z)) • (1 : E →L[ℂ] E) = 0
    rw [sectorContourInt_exp_zero hα0 ht, zero_smul]
  -- Apply `H.factor hz₀ hz : R z = R z₀ * (1 + (z₀ - z) • R z)` inside `sectorContourInt`
  have hcore : sectorContourInt z₀ α (fun z => Complex.exp ((t : ℂ) * z) • R z) =
      R z₀ * (z₀ • sectorContourInt z₀ α (fun z => Complex.exp ((t : ℂ) * z) • R z) -
        sectorContourInt z₀ α (fun z => (z * Complex.exp ((t : ℂ) * z)) • R z)) := by
    have h2U : IntegrableOn (fun u : ℝ => rayUp α •
        (z₀ • (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α)) • R (z₀ + (u : ℂ) * rayUp α))))
        (Ioi 0) :=
      (hIU.smul z₀).congr (ae_of_all _ fun u => by simp only [Pi.smul_apply, z₀]; rw [smul_comm])
    have h2D : IntegrableOn (fun u : ℝ => rayDn α •
        (z₀ • (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α)) • R (z₀ + (u : ℂ) * rayDn α))))
        (Ioi 0) :=
      (hID.smul z₀).congr (ae_of_all _ fun u => by simp only [Pi.smul_apply, z₀]; rw [smul_comm])
    have hsubU : IntegrableOn (fun u : ℝ => rayUp α •
        (z₀ • (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α)) • R (z₀ + (u : ℂ) * rayUp α)) -
          ((z₀ + (u : ℂ) * rayUp α) * Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α))) •
            R (z₀ + (u : ℂ) * rayUp α))) (Ioi 0) :=
      (h2U.sub hDU).congr (ae_of_all _ fun u => by simp only [Pi.sub_apply, z₀]; rw [smul_sub])
    have hsubD : IntegrableOn (fun u : ℝ => rayDn α •
        (z₀ • (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α)) • R (z₀ + (u : ℂ) * rayDn α)) -
          ((z₀ + (u : ℂ) * rayDn α) * Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α))) •
            R (z₀ + (u : ℂ) * rayDn α))) (Ioi 0) :=
      (h2D.sub hDD).congr (ae_of_all _ fun u => by simp only [Pi.sub_apply, z₀]; rw [smul_sub])
    have hadd_intU : IntegrableOn (fun u : ℝ => rayUp α •
        (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α)) • (1 : E →L[ℂ] E) +
          (z₀ • (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α)) • R (z₀ + (u : ℂ) * rayUp α)) -
            ((z₀ + (u : ℂ) * rayUp α) * Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayUp α))) •
              R (z₀ + (u : ℂ) * rayUp α)))) (Ioi 0) :=
      (h1U.add hsubU).congr (ae_of_all _ fun u => by simp only [Pi.add_apply, z₀]; rw [smul_add])
    have hadd_intD : IntegrableOn (fun u : ℝ => rayDn α •
        (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α)) • (1 : E →L[ℂ] E) +
          (z₀ • (Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α)) • R (z₀ + (u : ℂ) * rayDn α)) -
            ((z₀ + (u : ℂ) * rayDn α) * Complex.exp ((t : ℂ) * (z₀ + (u : ℂ) * rayDn α))) •
              R (z₀ + (u : ℂ) * rayDn α)))) (Ioi 0) :=
      (h1D.add hsubD).congr (ae_of_all _ fun u => by simp only [Pi.add_apply, z₀]; rw [smul_add])
    have hclm := sectorContourInt_clm_comp (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (R z₀))
      (v := z₀) (α := α)
      (f := fun z => Complex.exp ((t : ℂ) * z) • (1 : E →L[ℂ] E) +
        (z₀ • (Complex.exp ((t : ℂ) * z) • R z) - (z * Complex.exp ((t : ℂ) * z)) • R z))
      hadd_intU hadd_intD
    simp only [ContinuousLinearMap.mul_apply'] at hclm
    have hlhs : sectorContourInt z₀ α (fun z => Complex.exp ((t : ℂ) * z) • R z) =
        sectorContourInt z₀ α (fun z => R z₀ * (Complex.exp ((t : ℂ) * z) • (1 : E →L[ℂ] E) +
          (z₀ • (Complex.exp ((t : ℂ) * z) • R z) - (z * Complex.exp ((t : ℂ) * z)) • R z))) := by
      unfold sectorContourInt
      refine congrArg₂ (· - ·) ?_ ?_
      · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hz : z₀ + (u : ℂ) * rayUp α ∈ U := by
          simpa [rayUp, z₀] using
            hS.rayPoint_mem_U (a := ω + 1) (by linarith) hα hu.out.le (σ := 1) (by simp)
        dsimp only
        refine congrArg (rayUp α • ·) ?_
        set z : ℂ := z₀ + (u : ℂ) * rayUp α
        set e : ℂ := Complex.exp ((t : ℂ) * z)
        have hf := hS.resolvent.factor hz₀ hz
        rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
        conv_lhs => rw [hf]
        rw [smul_add, smul_smul, smul_smul, ← sub_smul]
        refine congrArg (e • R z₀ + ·) (congrArg (· • (R z₀ * R z)) (by ring))
      · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hz : z₀ + (u : ℂ) * rayDn α ∈ U := by
          simpa [rayDn, sub_eq_add_neg, z₀] using
            hS.rayPoint_mem_U (a := ω + 1) (by linarith) hα hu.out.le (σ := -1) (by simp)
        dsimp only
        refine congrArg (rayDn α • ·) ?_
        set z : ℂ := z₀ + (u : ℂ) * rayDn α
        set e : ℂ := Complex.exp ((t : ℂ) * z)
        have hf := hS.resolvent.factor hz₀ hz
        rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
        conv_lhs => rw [hf]
        rw [smul_add, smul_smul, smul_smul, ← sub_smul]
        refine congrArg (e • R z₀ + ·) (congrArg (· • (R z₀ * R z)) (by ring))
    conv_lhs => rw [hlhs, ← hclm]
    refine congrArg (R z₀ * ·) ?_
    rw [sectorContourInt_add
      (f := fun z => Complex.exp ((t : ℂ) * z) • (1 : E →L[ℂ] E))
      (g := fun z => z₀ • (Complex.exp ((t : ℂ) * z) • R z) - (z * Complex.exp ((t : ℂ) * z)) • R z)
      h1U h1D hsubU hsubD, hzero1, zero_add,
      sectorContourInt_sub
        (f := fun z => z₀ • (Complex.exp ((t : ℂ) * z) • R z))
        (g := fun z => (z * Complex.exp ((t : ℂ) * z)) • R z)
        h2U h2D hDU hDD,
      sectorContourInt_smul]
  unfold dunfordOp dunfordDerivOp
  conv_lhs => rw [hcore]
  rw [← mul_smul_comm, smul_sub, smul_comm]

/-- **M3 (Domain mapping)**: for every `t > 0` and `x : E`, `S t x ∈ D`. -/
theorem semigroup_mem_dom (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 < t) (x : E) :
    semigroup R ω θ t x ∈ D := by
  have hfac := semigroup_factor hS ht
  have heq : semigroup R ω θ t x =
      R ((ω + 1 : ℝ) : ℂ) ((((ω + 1 : ℝ) : ℂ) • semigroup R ω θ t -
        dunfordDerivOp R (ω + 1) (defaultSlope θ) t) x) :=
    congrArg (fun L : E →L[ℂ] E => L x) hfac
  rw [heq]
  exact hS.resolvent.mem _ (hS.real_mem_U (by linarith)) _

/-- **M3 (`T` on `S t x`)**: for `t > 0` and `x : E`,
`T ⟨S t x, _⟩ = dunfordDerivOp R (ω + 1) (defaultSlope θ) t x`. -/
theorem semigroup_apply_T (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 < t) (x : E) :
    T ⟨semigroup R ω θ t x, semigroup_mem_dom hS ht x⟩ =
      dunfordDerivOp R (ω + 1) (defaultSlope θ) t x := by
  set z₀ : ℂ := ((ω + 1 : ℝ) : ℂ)
  set B : E →L[ℂ] E := z₀ • semigroup R ω θ t - dunfordDerivOp R (ω + 1) (defaultSlope θ) t
  have hfac := semigroup_factor hS ht
  have heq : semigroup R ω θ t x = R z₀ (B x) := by rw [hfac]; rfl
  have hz₀ : z₀ ∈ U := hS.real_mem_U (by linarith)
  have hright := hS.resolvent.right z₀ hz₀ (B x)
  have hsub_eq : T ⟨semigroup R ω θ t x, semigroup_mem_dom hS ht x⟩ =
      T ⟨R z₀ (B x), hS.resolvent.mem z₀ hz₀ (B x)⟩ := by
    congr 1; exact Subtype.ext heq
  rw [hsub_eq]
  have hBx : B x = z₀ • semigroup R ω θ t x - dunfordDerivOp R (ω + 1) (defaultSlope θ) t x := by
    simp [B]
  rw [heq] at hBx
  linear_combination (norm := module) (-1 : ℂ) • hright + (-1 : ℂ) • hBx

/-- **M3 (Commutation with `T` on `D`)**: for `t > 0` and `u : D`,
`S t (T u) = dunfordDerivOp R (ω + 1) (defaultSlope θ) t u = T ⟨S t u, _⟩`. -/
theorem semigroup_comm_T_deriv (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 < t) (u : D) :
    semigroup R ω θ t (T u) = dunfordDerivOp R (ω + 1) (defaultSlope θ) t u := by
  rw [semigroup_of_pos R ω θ ht]
  set α := defaultSlope θ
  set z₀ : ℂ := ((ω + 1 : ℝ) : ℂ)
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
  have hIU := integrableOn_dunford_rayUp hS (a := ω + 1) (by linarith) hα0 hα ht
  have hID := integrableOn_dunford_rayDn hS (a := ω + 1) (by linarith) hα0 hα ht
  have hDU := integrableOn_dunfordDeriv_rayUp hS (a := ω + 1) (by linarith) hα0 hα ht
  have hDD := integrableOn_dunfordDeriv_rayDn hS (a := ω + 1) (by linarith) hα0 hα ht
  unfold dunfordOp dunfordDerivOp
  simp only [smul_apply]
  congr 1
  have hL := sectorContourInt_clm_comp (ContinuousLinearMap.apply ℂ E (T u))
    (v := z₀) (α := α) (f := fun z => Complex.exp ((t : ℂ) * z) • R z) hIU hID
  have hR := sectorContourInt_clm_comp (ContinuousLinearMap.apply ℂ E (u : E))
    (v := z₀) (α := α) (f := fun z => (z * Complex.exp ((t : ℂ) * z)) • R z) hDU hDD
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at hL hR
  rw [hL, hR]
  have hDu_U : IntegrableOn (fun v : ℝ => rayUp α •
      (((z₀ + (v : ℂ) * rayUp α) * Complex.exp ((t : ℂ) * (z₀ + (v : ℂ) * rayUp α))) •
        R (z₀ + (v : ℂ) * rayUp α) (u : E))) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ E (u : E)).integrable_comp hDU).congr (ae_of_all _ fun v => by
      dsimp only [z₀]; simp only [ContinuousLinearMap.apply_apply, smul_apply])
  have hDu_D : IntegrableOn (fun v : ℝ => rayDn α •
      (((z₀ + (v : ℂ) * rayDn α) * Complex.exp ((t : ℂ) * (z₀ + (v : ℂ) * rayDn α))) •
        R (z₀ + (v : ℂ) * rayDn α) (u : E))) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ E (u : E)).integrable_comp hDD).congr (ae_of_all _ fun v => by
      dsimp only [z₀]; simp only [ContinuousLinearMap.apply_apply, smul_apply])
  have hcu_int : ∀ d : ℂ, d.re = -α →
      IntegrableOn (fun v : ℝ => d • (Complex.exp ((t : ℂ) * (z₀ + (v : ℂ) * d)) • (u : E)))
        (Ioi 0) := by
    intro d hdre
    have hdom : IntegrableOn (fun v : ℝ =>
        (‖d‖ * Real.exp (t * z₀.re) * ‖(u : E)‖) * Real.exp (-(t * α) * v)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
    refine hdom.mono' ?_ ?_
    · have hlin : Continuous (fun v : ℝ => z₀ + (v : ℂ) * d) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (((Complex.continuous_exp.comp (continuous_const.mul hlin)).smul
        continuous_const).const_smul d).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      rw [norm_smul, norm_smul, Complex.norm_exp]
      have hre : ((t : ℂ) * (z₀ + (v : ℂ) * d)).re = t * z₀.re + -(t * α) * v := by
        simp [Complex.mul_re, hdre]; ring
      rw [hre, Real.exp_add]; ring_nf; exact le_rfl
  have hcu_U := hcu_int (rayUp α) (rayUp_re α)
  have hcu_D := hcu_int (rayDn α) (rayDn_re α)
  have hzero_u : sectorContourInt z₀ α (fun z => Complex.exp ((t : ℂ) * z) • (u : E)) = 0 := by
    unfold sectorContourInt
    have h1 : (∫ v in Ioi (0 : ℝ), rayUp α •
          (Complex.exp ((t : ℂ) * (z₀ + (v : ℂ) * rayUp α)) • (u : E))) =
        (∫ v in Ioi (0 : ℝ), rayUp α • Complex.exp ((t : ℂ) * (z₀ + (v : ℂ) * rayUp α))) •
          (u : E) := by
      rw [← integral_smul_const_C]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [smul_smul, smul_eq_mul]
    have h2 : (∫ v in Ioi (0 : ℝ), rayDn α •
          (Complex.exp ((t : ℂ) * (z₀ + (v : ℂ) * rayDn α)) • (u : E))) =
        (∫ v in Ioi (0 : ℝ), rayDn α • Complex.exp ((t : ℂ) * (z₀ + (v : ℂ) * rayDn α))) •
          (u : E) := by
      rw [← integral_smul_const_C]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [smul_smul, smul_eq_mul]
    rw [h1, h2, ← sub_smul]
    change sectorContourInt z₀ α (fun z => Complex.exp ((t : ℂ) * z)) • (u : E) = 0
    rw [sectorContourInt_exp_zero hα0 ht, zero_smul]
  have hcongr : sectorContourInt z₀ α (fun z => Complex.exp ((t : ℂ) * z) • R z (T u)) =
      sectorContourInt z₀ α (fun z =>
        (z * Complex.exp ((t : ℂ) * z)) • R z (u : E) - Complex.exp ((t : ℂ) * z) • (u : E)) := by
    unfold sectorContourInt
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hz : z₀ + (v : ℂ) * rayUp α ∈ U := by
        simpa [rayUp, z₀] using
          hS.rayPoint_mem_U (a := ω + 1) (by linarith) hα hv.out.le (σ := 1) (by simp)
      dsimp only
      rw [hS.resolvent.apply_T hz u, smul_sub, smul_smul, mul_comm (Complex.exp _)]
    · refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hz : z₀ + (v : ℂ) * rayDn α ∈ U := by
        simpa [rayDn, sub_eq_add_neg, z₀] using
          hS.rayPoint_mem_U (a := ω + 1) (by linarith) hα hv.out.le (σ := -1) (by simp)
      dsimp only
      rw [hS.resolvent.apply_T hz u, smul_sub, smul_smul, mul_comm (Complex.exp _)]
  rw [hcongr,
    sectorContourInt_sub
      (f := fun z => (z * Complex.exp ((t : ℂ) * z)) • R z (u : E))
      (g := fun z => Complex.exp ((t : ℂ) * z) • (u : E))
      hDu_U hDu_D hcu_U hcu_D,
    hzero_u, sub_zero]

theorem semigroup_comm_T (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 < t) (u : D) :
    semigroup R ω θ t (T u) = T ⟨semigroup R ω θ t u, semigroup_mem_dom hS ht u⟩ := by
  rw [semigroup_comm_T_deriv hS ht u, semigroup_apply_T hS ht u]

/-- **M3 (Two-sided derivative along `x : E`)**: for `t > 0`,
`HasDerivAt (fun τ => S τ x) (T ⟨S t x, _⟩) t`. -/
theorem semigroup_hasDerivAt_apply_general (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 < t)
    (x : E) :
    HasDerivAt (fun τ => semigroup R ω θ τ x)
      (T ⟨semigroup R ω θ t x, semigroup_mem_dom hS ht x⟩) t := by
  rw [semigroup_apply_T hS ht x]
  exact ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (semigroup_hasDerivAt hS ht)

/-- **M3 (Two-sided derivative along `u : D`)**: for `t > 0`,
`HasDerivAt (fun τ => S τ u) (S t (T u)) t`. -/
theorem semigroup_hasDerivAt_apply (hS : IsSectorial T U R ω θ M) {t : ℝ} (ht : 0 < t) (u : D) :
    HasDerivAt (fun τ => semigroup R ω θ τ u) (semigroup R ω θ t (T u)) t := by
  rw [semigroup_comm_T hS ht u]
  exact semigroup_hasDerivAt_apply_general hS ht u

/-- Elementary integral `∫₀^∞ ((c + v)^2)⁻¹ dv = c⁻¹` for `c > 0`. -/
private lemma integral_Ioi_inv_add_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun v : ℝ => ((c + v) ^ 2)⁻¹) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), ((c + v) ^ 2)⁻¹) = c⁻¹ := by
  have hdom : IntegrableOn (fun v : ℝ => (max 1 (c⁻¹ ^ 2)) * (1 + v ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  have hint : IntegrableOn (fun v : ℝ => ((c + v) ^ 2)⁻¹) (Ioi 0) := by
    refine hdom.mono' ?_ ?_
    · have hc_cont : ContinuousOn (fun v : ℝ => ((c + v) ^ 2)⁻¹) (Ioi 0) :=
        ((continuous_const.add continuous_id).pow 2).continuousOn.inv₀
          fun v hv => pow_ne_zero 2 (by dsimp; linarith [hv.out])
      exact hc_cont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv.out
      rw [Real.norm_of_nonneg (by positivity)]
      have hge : min 1 (c ^ 2) * (1 + v ^ 2) ≤ (c + v) ^ 2 := by
        have h1 : min 1 (c ^ 2) ≤ 1 := min_le_left _ _
        have h2 : min 1 (c ^ 2) ≤ c ^ 2 := min_le_right _ _
        have h3 : (c + v) ^ 2 = c ^ 2 + 2 * c * v + v ^ 2 := by ring
        nlinarith [sq_nonneg v]
      have hpos : 0 < min 1 (c ^ 2) * (1 + v ^ 2) := by
        have : 0 < min 1 (c ^ 2) := lt_min one_pos (sq_pos_of_pos hc)
        positivity
      have hinv := inv_anti₀ hpos hge
      have hmin_inv : (min 1 (c ^ 2))⁻¹ = max 1 (c⁻¹ ^ 2) := by
        rcases le_or_gt 1 (c ^ 2) with h | h
        · rw [min_eq_left h, inv_one, max_eq_left]
          rw [inv_pow]
          exact inv_le_one_of_one_le₀ h
        · rw [min_eq_right h.le, ← inv_pow, max_eq_right]
          have : 1 ≤ (c ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hc)).mpr h.le
          rwa [← inv_pow] at this
      rw [mul_inv, hmin_inv] at hinv
      exact hinv
  refine ⟨hint, ?_⟩
  have hderiv : ∀ v ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(c + x)⁻¹) (((c + v) ^ 2)⁻¹) v := by
    intro v hv
    have hne : c + v ≠ 0 := by linarith [hv.out]
    have h1 : HasDerivAt (fun x : ℝ => c + x) 1 v := (hasDerivAt_id' v).const_add c
    have h2 := (h1.inv hne).neg
    refine h2.congr_deriv ?_; ring
  have htop : Tendsto (fun v : ℝ => -(c + v)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => c + v) atTop atTop :=
      tendsto_atTop_add_const_left _ c tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]
  simp

/-- Helper for M3 strong continuity: `∫_{Γ(ω+2, α₀)} (z - (ω+1))⁻¹ R(z) y dz = 0`. -/
private lemma sectorContourInt_inv_resolvent_zero (hS : IsSectorial T U R ω θ M) (y : E) :
    sectorContourInt ((ω + 2 : ℝ) : ℂ) (defaultSlope θ)
      (fun z => (z - ((ω + 1 : ℝ) : ℂ))⁻¹ • R z y) = 0 := by
  set α := defaultSlope θ
  set z₀ : ℂ := ((ω + 1 : ℝ) : ℂ)
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
  -- Uniform lower bound on `‖b + v d - z₀‖` and `‖b + v d - ω‖` for `b ≥ ω + 2`
  have hdist_both : ∀ (b v σ : ℝ), ω + 2 ≤ b → 0 ≤ v → |σ| = 1 →
      let z : ℂ := (b : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)
      (b - ω - 1) + v ≤ 2 * (1 + α) * ‖z - z₀‖ ∧
        (b - ω - 1) + v ≤ 2 * (1 + α) * ‖z - (ω : ℂ)‖ := by
    intro b v σ hb hv hσ z
    have h1 : b - ω - 1 ≤ (1 + α) * ‖z - z₀‖ := by
      have := rayPoint_norm_sub_ge_shift (ω := ω + 1) (a := b) (α := α) (u := v) hα0.le hv σ hσ
      have heq : b - (ω + 1) = b - ω - 1 := by ring
      simpa [z, z₀, heq] using this
    have h2 : v ≤ ‖z - z₀‖ := by
      have him : |(z - z₀).im| = v := by simp [z, z₀, abs_mul, abs_of_nonneg hv, hσ]
      calc v = |(z - z₀).im| := him.symm
        _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
    have h3 : b - ω ≤ (1 + α) * ‖z - (ω : ℂ)‖ :=
      rayPoint_norm_sub_ge_shift (ω := ω) (a := b) (α := α) (u := v) hα0.le hv σ hσ
    have h4 : v ≤ ‖z - (ω : ℂ)‖ := by
      have him : |(z - (ω : ℂ)).im| = v := by simp [z, abs_mul, abs_of_nonneg hv, hσ]
      calc v = |(z - (ω : ℂ)).im| := him.symm
        _ ≤ ‖z - (ω : ℂ)‖ := Complex.abs_im_le_norm _
    constructor <;> nlinarith
  -- Ray integrability and bound `O((b - ω - 1)⁻¹)` for any `b ≥ ω + 2`
  have hray_int_bound : ∀ (b σ : ℝ), ω + 2 ≤ b → |σ| = 1 →
      let d : ℂ := (-α : ℂ) + (σ : ℂ) * I
      IntegrableOn (fun v : ℝ => d • (((b : ℂ) + (v : ℂ) * d - z₀)⁻¹ •
          R ((b : ℂ) + (v : ℂ) * d) y)) (Ioi 0) ∧
      ‖∫ v in Ioi (0 : ℝ), d • (((b : ℂ) + (v : ℂ) * d - z₀)⁻¹ •
          R ((b : ℂ) + (v : ℂ) * d) y)‖ ≤
        (Real.sqrt (α ^ 2 + 1) * (4 * (1 + α) ^ 2 * M * ‖y‖)) * (b - ω - 1)⁻¹ := by
    intro b σ hb hσ d
    have hbw : 0 < b - ω - 1 := by linarith
    have hinv_int := integral_Ioi_inv_add_sq hbw
    have hdnorm : ‖d‖ = Real.sqrt (α ^ 2 + 1) := by
      have hsq : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; simp [d]; linear_combination hsq
    set K : ℝ := Real.sqrt (α ^ 2 + 1) * (4 * (1 + α) ^ 2 * M * ‖y‖)
    have hpt : ∀ v ∈ Ioi (0 : ℝ),
        ‖d • (((b : ℂ) + (v : ℂ) * d - z₀)⁻¹ • R ((b : ℂ) + (v : ℂ) * d) y)‖ ≤
          K * (((b - ω - 1) + v) ^ 2)⁻¹ := by
      intro v hv
      have hboth := hdist_both b v σ hb hv.out.le hσ
      have hpos : 0 < (b - ω - 1) + v := by linarith [hv.out]
      have hmem := hS.rayPoint_mem_sector (a := b) (by linarith) hα hv.out.le hσ
      have h1 : ‖(b : ℂ) + (v : ℂ) * d - z₀‖⁻¹ ≤ 2 * (1 + α) / ((b - ω - 1) + v) := by
        have hlo : ((b - ω - 1) + v) / (2 * (1 + α)) ≤ ‖(b : ℂ) + (v : ℂ) * d - z₀‖ := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + α)), mul_comm]; exact hboth.1
        have hinv := inv_anti₀ (by positivity) hlo
        simpa [inv_div] using hinv
      have h2 : ‖R ((b : ℂ) + (v : ℂ) * d)‖ ≤ M * (2 * (1 + α)) / ((b - ω - 1) + v) := by
        have hlo : ((b - ω - 1) + v) / (2 * (1 + α)) ≤ ‖(b : ℂ) + (v : ℂ) * d - (ω : ℂ)‖ := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + α)), mul_comm]; exact hboth.2
        calc ‖R ((b : ℂ) + (v : ℂ) * d)‖
            ≤ M / ‖(b : ℂ) + (v : ℂ) * d - (ω : ℂ)‖ := hS.bound _ hmem
          _ ≤ M / (((b - ω - 1) + v) / (2 * (1 + α))) := by gcongr; exact hS.M_pos.le
          _ = M * (2 * (1 + α)) / ((b - ω - 1) + v) := by
              field_simp [hpos.ne', show (2 * (1 + α)) ≠ 0 by linarith]
      rw [norm_smul, norm_smul, norm_inv, hdnorm]
      calc Real.sqrt (α ^ 2 + 1) * (‖(b : ℂ) + (v : ℂ) * d - z₀‖⁻¹ *
            ‖R ((b : ℂ) + (v : ℂ) * d) y‖)
          ≤ Real.sqrt (α ^ 2 + 1) * (‖(b : ℂ) + (v : ℂ) * d - z₀‖⁻¹ *
            (‖R ((b : ℂ) + (v : ℂ) * d)‖ * ‖y‖)) := by
            gcongr; exact (R _).le_opNorm y
        _ ≤ Real.sqrt (α ^ 2 + 1) * ((2 * (1 + α) / ((b - ω - 1) + v)) *
            ((M * (2 * (1 + α)) / ((b - ω - 1) + v)) * ‖y‖)) := by gcongr
        _ = K * (((b - ω - 1) + v) ^ 2)⁻¹ := by
            simp only [K]; field_simp [hpos.ne']; ring
    have hdom : IntegrableOn (fun v : ℝ => K * (((b - ω - 1) + v) ^ 2)⁻¹) (Ioi 0) :=
      hinv_int.1.const_mul K
    have hint : IntegrableOn (fun v : ℝ => d • (((b : ℂ) + (v : ℂ) * d - z₀)⁻¹ •
        R ((b : ℂ) + (v : ℂ) * d) y)) (Ioi 0) := by
      refine hdom.mono' ?_ ?_
      · have hlin : Continuous (fun v : ℝ => (b : ℂ) + (v : ℂ) * d) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hne : ∀ v ∈ Ioi (0 : ℝ), (b : ℂ) + (v : ℂ) * d - z₀ ≠ 0 := fun v hv h0 => by
          have h1 := (hdist_both b v σ hb hv.out.le hσ).1
          rw [h0, norm_zero, mul_zero] at h1; linarith [hv.out]
        have hRy : ContinuousOn (fun v : ℝ => R ((b : ℂ) + (v : ℂ) * d) y) (Ioi 0) :=
          ((ContinuousLinearMap.apply ℂ E y).continuous.comp_continuousOn hS.continuousOn).comp
            hlin.continuousOn fun v hv => hS.rayPoint_mem_U (by linarith) hα hv.out.le hσ
        exact ((((hlin.sub continuous_const).continuousOn.inv₀ hne).smul hRy).const_smul
          d).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        exact hpt v hv
    refine ⟨hint, ?_⟩
    calc ‖∫ v in Ioi (0 : ℝ), d • (((b : ℂ) + (v : ℂ) * d - z₀)⁻¹ •
            R ((b : ℂ) + (v : ℂ) * d) y)‖
        ≤ ∫ v in Ioi (0 : ℝ), ‖d • (((b : ℂ) + (v : ℂ) * d - z₀)⁻¹ •
            R ((b : ℂ) + (v : ℂ) * d) y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in Ioi (0 : ℝ), K * (((b - ω - 1) + v) ^ 2)⁻¹ :=
          setIntegral_mono_on hint.norm hdom measurableSet_Ioi hpt
      _ = K * ∫ v in Ioi (0 : ℝ), (((b - ω - 1) + v) ^ 2)⁻¹ := integral_const_mul _ _
      _ = K * (b - ω - 1)⁻¹ := by rw [hinv_int.2]
  -- Homotopy invariance from `ω + 2` to any `b ≥ ω + 2`
  have hshift : ∀ b : ℝ, ω + 2 ≤ b →
      sectorContourInt ((ω + 2 : ℝ) : ℂ) α (fun z => (z - z₀)⁻¹ • R z y) =
        sectorContourInt (b : ℂ) α (fun z => (z - z₀)⁻¹ • R z y) := by
    intro b hb
    set U' : Set ℂ := U \ {z₀}
    have hU' : IsOpen U' := hS.open_U.sdiff isClosed_singleton
    have hdiff : DifferentiableOn ℂ (fun z => (z - z₀)⁻¹ • R z y) U' := by
      intro z hz
      have h1 : DifferentiableAt ℂ (fun w => (w - z₀)⁻¹) z :=
        (differentiableAt_id.sub (differentiableAt_const z₀)).inv (sub_ne_zero.mpr hz.2)
      have h2 : DifferentiableAt ℂ (fun w => R w y) z :=
        (ContinuousLinearMap.apply ℂ E y).differentiableAt.comp z
          (hS.differentiableOn.differentiableAt (hS.open_U.mem_nhds hz.1))
      exact (h1.smul h2).differentiableWithinAt
    have hmem : ∀ (σ : ℝ), |σ| = 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, 0 ≤ v →
        ((1 - s : ℝ) : ℂ) * ((ω + 2 : ℝ) : ℂ) + (s : ℂ) * (b : ℂ) +
          (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) ∈ U' := by
      intro σ hσ s hs v hv
      have hpt : ((1 - s : ℝ) : ℂ) * ((ω + 2 : ℝ) : ℂ) + (s : ℂ) * (b : ℂ) +
          (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) =
          (((1 - s) * (ω + 2) + s * b : ℝ) : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) := by
        push_cast; ring
      rw [hpt]
      have hbs : ω + 2 ≤ (1 - s) * (ω + 2) + s * b := by nlinarith [hs.1, hs.2]
      refine ⟨hS.rayPoint_mem_U (by linarith) hα hv hσ, ?_⟩
      intro heq
      have h1 := (hdist_both ((1 - s) * (ω + 2) + s * b) v σ hbs hv hσ).1
      rw [heq, sub_self, norm_zero, mul_zero] at h1; linarith
    let B : ℝ → ℝ := fun r => (|b - (ω + 2)| * M * ‖y‖) / r ^ 2
    have hB : Tendsto B atTop (𝓝 0) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa [B] using tendsto_const_nhds.div_atTop hsq
    have hTail : ∀ (σ : ℝ), |σ| = 1 → ∀ᶠ (r : ℝ) in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(((b : ℂ) - ((ω + 2 : ℝ) : ℂ)) +
          (r : ℂ) * (((-α : ℂ) + (σ : ℂ) * I) - ((-α : ℂ) + (σ : ℂ) * I))) •
          ((((1 - s : ℝ) : ℂ) * ((ω + 2 : ℝ) : ℂ) + (s : ℂ) * (b : ℂ) +
            (r : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
              (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - z₀)⁻¹ •
            R (((1 - s : ℝ) : ℂ) * ((ω + 2 : ℝ) : ℂ) + (s : ℂ) * (b : ℂ) +
              (r : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
                (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))) y)‖ ≤ B r := by
      intro σ hσ
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr s hs
      have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
      have hdir : ((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
          (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) = (-α : ℂ) + (σ : ℂ) * I := by push_cast; ring
      rw [sub_self, mul_zero, add_zero, hdir, norm_smul, norm_smul, norm_inv]
      have hdiff_b : ‖(b : ℂ) - ((ω + 2 : ℝ) : ℂ)‖ = |b - (ω + 2)| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hdiff_b]
      set z : ℂ := ((1 - s : ℝ) : ℂ) * ((ω + 2 : ℝ) : ℂ) + (s : ℂ) * (b : ℂ) +
        (r : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)
      have hz_pt : z = (((1 - s) * (ω + 2) + s * b : ℝ) : ℂ) +
          (r : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) := by simp only [z]; push_cast; ring
      have h1 : r ≤ ‖z - z₀‖ := by
        have him : |(z - z₀).im| = r := by
          rw [hz_pt]; simp [z₀, abs_mul, abs_of_pos hr0, hσ]
        calc r = |(z - z₀).im| := him.symm
          _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
      have h2 : ‖R z‖ ≤ M / r := by
        rw [hz_pt]
        exact hS.norm_resolvent_ray_le_div_u (by nlinarith [hs.1, hs.2]) hα hr0 hσ
      have hinv : ‖z - z₀‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 h1
      calc |b - (ω + 2)| * (‖z - z₀‖⁻¹ * ‖R z y‖)
          ≤ |b - (ω + 2)| * (‖z - z₀‖⁻¹ * (‖R z‖ * ‖y‖)) := by gcongr; exact (R z).le_opNorm y
        _ ≤ |b - (ω + 2)| * (r⁻¹ * ((M / r) * ‖y‖)) := by gcongr
        _ = B r := by simp only [B]; field_simp [hr0.ne']
    refine sectorContourInt_homotopy_eq hU' hdiff ?_ ?_ ?_ ?_ ?_ ?_ hB ?_ ?_
    · intro s hs v hv
      have hdir : ((1 - s : ℝ) : ℂ) * rayUp α + (s : ℂ) * rayUp α = (-α : ℂ) + (1 : ℝ) * I := by
        simp only [rayUp]; push_cast; ring
      rw [hdir]; exact hmem 1 (by simp) s hs v hv
    · intro s hs v hv
      have hdir : ((1 - s : ℝ) : ℂ) * rayDn α + (s : ℂ) * rayDn α = (-α : ℂ) + (-1 : ℝ) * I := by
        simp only [rayDn]; push_cast; ring
      rw [hdir]; exact hmem (-1) (by simp) s hs v hv
    · simpa [rayUp] using (hray_int_bound (ω + 2) 1 le_rfl (by simp)).1
    · simpa [rayDn, sub_eq_add_neg] using (hray_int_bound (ω + 2) (-1) le_rfl (by simp)).1
    · simpa [rayUp] using (hray_int_bound b 1 hb (by simp)).1
    · simpa [rayDn, sub_eq_add_neg] using (hray_int_bound b (-1) hb (by simp)).1
    · simpa [rayUp] using hTail 1 (by simp)
    · simpa [rayDn, sub_eq_add_neg] using hTail (-1) (by simp)
  -- Send `b → +∞`
  set C_all : ℝ := 2 * (Real.sqrt (α ^ 2 + 1) * (4 * (1 + α) ^ 2 * M * ‖y‖))
  have hlim : Tendsto (fun b : ℝ => C_all * (b - ω - 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ => b - ω - 1) atTop atTop := by
      have : (fun b : ℝ => b - ω - 1) = fun b => b + (-(ω + 1)) := by funext b; ring
      rw [this]; exact tendsto_atTop_add_const_right _ _ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul C_all
  have hle0 : ‖sectorContourInt ((ω + 2 : ℝ) : ℂ) α (fun z => (z - z₀)⁻¹ • R z y)‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (ω + 2)] with b hb
    rw [hshift b hb]
    unfold sectorContourInt
    have hU : ‖∫ v in Ioi (0 : ℝ), rayUp α •
        (((b : ℂ) + (v : ℂ) * rayUp α - z₀)⁻¹ • R ((b : ℂ) + (v : ℂ) * rayUp α) y)‖ ≤
        (Real.sqrt (α ^ 2 + 1) * (4 * (1 + α) ^ 2 * M * ‖y‖)) * (b - ω - 1)⁻¹ := by
      simpa [rayUp] using (hray_int_bound b 1 hb (by simp)).2
    have hD : ‖∫ v in Ioi (0 : ℝ), rayDn α •
        (((b : ℂ) + (v : ℂ) * rayDn α - z₀)⁻¹ • R ((b : ℂ) + (v : ℂ) * rayDn α) y)‖ ≤
        (Real.sqrt (α ^ 2 + 1) * (4 * (1 + α) ^ 2 * M * ‖y‖)) * (b - ω - 1)⁻¹ := by
      have hD' := (hray_int_bound b (-1) hb (by simp)).2
      have hdir : ((-α : ℂ) + ((-1 : ℝ) : ℂ) * I) = rayDn α := by simp [rayDn, sub_eq_add_neg]
      simpa only [hdir] using hD'
    calc ‖(∫ v in Ioi (0 : ℝ), rayUp α •
            (((b : ℂ) + (v : ℂ) * rayUp α - z₀)⁻¹ • R ((b : ℂ) + (v : ℂ) * rayUp α) y)) -
          (∫ v in Ioi (0 : ℝ), rayDn α •
            (((b : ℂ) + (v : ℂ) * rayDn α - z₀)⁻¹ • R ((b : ℂ) + (v : ℂ) * rayDn α) y))‖
        ≤ ‖∫ v in Ioi (0 : ℝ), rayUp α •
            (((b : ℂ) + (v : ℂ) * rayUp α - z₀)⁻¹ • R ((b : ℂ) + (v : ℂ) * rayUp α) y)‖ +
          ‖∫ v in Ioi (0 : ℝ), rayDn α •
            (((b : ℂ) + (v : ℂ) * rayDn α - z₀)⁻¹ • R ((b : ℂ) + (v : ℂ) * rayDn α) y)‖ :=
          norm_sub_le _ _
      _ ≤ _ + _ := add_le_add hU hD
      _ = C_all * (b - ω - 1)⁻¹ := by simp only [C_all]; ring
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- **M3 (Strong continuity at `0⁺` on `D`)**: `S t u → u` as `t → 0⁺` for every `u : D`. -/
theorem semigroup_tendsto_zero_dom (hS : IsSectorial T U R ω θ M) (u : D) :
    Tendsto (fun t : ℝ => semigroup R ω θ t u) (𝓝[>] 0) (𝓝 (u : E)) := by
  set α := defaultSlope θ
  set z₀ : ℂ := ((ω + 1 : ℝ) : ℂ)
  set y : E := T u - z₀ • (u : E)
  have hα0 : 0 < α := defaultSlope_pos hS.theta_gt hS.theta_lt
  have hα : α ≤ sectorSlope θ := defaultSlope_le hS.theta_gt hS.theta_lt
  -- Step 1: Decompose `S t u = exp(t z₀) • u + (2πi)⁻¹ ∫_{Γ(ω+2, α)} (z - z₀)⁻¹ e^{tz} R(z) y dz`
  have hdecomp : ∀ t : ℝ, 0 < t →
      semigroup R ω θ t u =
        Complex.exp ((t : ℂ) * z₀) • (u : E) +
          (2 * π * I)⁻¹ • sectorContourInt ((ω + 2 : ℝ) : ℂ) α
            (fun z => ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • R z y) := by
    intro t ht
    rw [semigroup_of_pos R ω θ ht,
      dunfordOp_eq_of_admissible hS (a₀ := ω + 1) (a₁ := ω + 2) (by linarith) (by linarith)
        hα0 hα hα0 hα ht]
    unfold dunfordOp
    simp only [smul_apply]
    have hIU := integrableOn_dunford_rayUp hS (a := ω + 2) (by linarith) hα0 hα ht
    have hID := integrableOn_dunford_rayDn hS (a := ω + 2) (by linarith) hα0 hα ht
    have happ := sectorContourInt_clm_comp (ContinuousLinearMap.apply ℂ E (u : E))
      (v := ((ω + 2 : ℝ) : ℂ)) (α := α) (f := fun z => Complex.exp ((t : ℂ) * z) • R z) hIU hID
    simp only [ContinuousLinearMap.apply_apply, smul_apply] at happ
    rw [happ]
    have hne : ∀ (σ : ℝ), |σ| = 1 → ∀ v : ℝ, 0 ≤ v →
        ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) ≠ z₀ := by
      intro σ hσ v hv h0
      have hsep := rayPoint_norm_sub_ge_shift (ω := ω + 1) (a := ω + 2) (α := α) (u := v)
        hα0.le hv σ hσ
      have heq : ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) - ((ω + 1 : ℝ) : ℂ) = 0 :=
        sub_eq_zero.mpr h0
      rw [heq, norm_zero, mul_zero] at hsep; linarith
    have hsplit_pt : ∀ z ∈ U, z ≠ z₀ →
        Complex.exp ((t : ℂ) * z) • R z (u : E) =
          ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • (u : E) +
            ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • R z y := by
      intro z hz hzne
      have hne0 : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
      have hR_id : (z - z₀) • R z (u : E) = (u : E) + R z y := by
        have h1 := hS.resolvent.apply_T hz u
        simp only [y, map_sub, map_smul]
        rw [h1, sub_smul]; abel
      have hRu : R z (u : E) = (z - z₀)⁻¹ • (u : E) + (z - z₀)⁻¹ • R z y := by
        rw [← smul_add, ← hR_id, smul_smul, inv_mul_cancel₀ hne0, one_smul]
      rw [hRu, smul_add, smul_smul, smul_smul, mul_comm (Complex.exp _)]
    have h1_int : ∀ (σ : ℝ), |σ| = 1 →
        IntegrableOn (fun v : ℝ => ((-α : ℂ) + (σ : ℂ) * I) •
          (((((ω + 2 : ℝ) : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) - z₀)⁻¹ *
            Complex.exp ((t : ℂ) * (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))) •
            (u : E))) (Ioi 0) := by
      intro σ hσ
      have hsc := integrableOn_ray_exp_div (v := ((ω + 2 : ℝ) : ℂ)) (w := z₀)
        (d := (-α : ℂ) + (σ : ℂ) * I) ht (by simp [hα0]) (hne σ hσ)
      refine (hsc.smul_const (u : E)).congr (ae_of_all _ fun v => ?_)
      dsimp only
      rw [smul_smul, smul_eq_mul]
    have h2_int : ∀ (σ : ℝ), |σ| = 1 →
        IntegrableOn (fun v : ℝ => ((-α : ℂ) + (σ : ℂ) * I) •
          (((((ω + 2 : ℝ) : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) - z₀)⁻¹ *
            Complex.exp ((t : ℂ) * (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))) •
            R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) y)) (Ioi 0) := by
      intro σ hσ
      set d : ℂ := (-α : ℂ) + (σ : ℂ) * I
      have hdom : IntegrableOn (fun v : ℝ =>
          (‖d‖ * (1 + α) * Real.exp (t * (ω + 2)) * (M * (1 + α) * ‖y‖)) *
            Real.exp (-(t * α) * v)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
      refine hdom.mono' ?_ ?_
      · have hlin : Continuous (fun v : ℝ => ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hRy : ContinuousOn (fun v : ℝ => R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d) y) (Ioi 0) :=
          ((ContinuousLinearMap.apply ℂ E y).continuous.comp_continuousOn hS.continuousOn).comp
            hlin.continuousOn fun v hv => hS.rayPoint_mem_U (by linarith) hα hv.out.le hσ
        have hsc : ContinuousOn (fun v : ℝ =>
            (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀)⁻¹ *
              Complex.exp ((t : ℂ) * (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d))) (Ioi 0) :=
          ((hlin.sub continuous_const).continuousOn.inv₀
            fun v hv => sub_ne_zero.mpr (hne σ hσ v hv.out.le)).mul
            (Complex.continuous_exp.comp (continuous_const.mul hlin)).continuousOn
        exact ((hsc.smul hRy).const_smul d).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        rw [norm_smul, norm_smul, norm_mul, norm_inv, Complex.norm_exp]
        have hsep : 1 ≤ (1 + α) * ‖((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀‖ := by
          have := rayPoint_norm_sub_ge_shift (ω := ω + 1) (a := ω + 2) (α := α) (u := v)
            hα0.le hv.out.le σ hσ
          have heq : ω + 2 - (ω + 1) = 1 := by ring
          simpa [d, z₀, heq] using this
        have hinv : ‖((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀‖⁻¹ ≤ 1 + α := by
          rw [inv_le_iff_one_le_mul₀' (norm_pos_iff.mpr (sub_ne_zero.mpr (hne σ hσ v hv.out.le))),
            mul_comm]
          exact hsep
        have hre : ((t : ℂ) * (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d)).re =
            t * (ω + 2) + -(t * α) * v := by simp [d, Complex.mul_re]; ring
        rw [hre, Real.exp_add]
        have hR : ‖R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d)‖ ≤ M * (1 + α) := by
          have h1 := hS.norm_resolvent_ray_le (a := ω + 2) (by linarith) hα0.le hα hv.out.le hσ
          have h2 : M * (1 + α) / (ω + 2 - ω) ≤ M * (1 + α) := by
            have : ω + 2 - ω = 2 := by ring
            rw [this]; have := hS.M_pos; nlinarith
          exact h1.trans h2
        calc ‖d‖ * (‖((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀‖⁻¹ *
              (Real.exp (t * (ω + 2)) * Real.exp (-(t * α) * v)) *
              ‖R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d) y‖)
            ≤ ‖d‖ * (‖((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀‖⁻¹ *
              (Real.exp (t * (ω + 2)) * Real.exp (-(t * α) * v)) *
              (‖R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d)‖ * ‖y‖)) := by
              gcongr; exact (R _).le_opNorm y
          _ ≤ ‖d‖ * ((1 + α) * (Real.exp (t * (ω + 2)) * Real.exp (-(t * α) * v)) *
              (M * (1 + α) * ‖y‖)) := by gcongr
          _ = ‖d‖ * (1 + α) * Real.exp (t * (ω + 2)) * (M * (1 + α) * ‖y‖) *
                Real.exp (-(t * α) * v) := by ring
    have hcongr : sectorContourInt ((ω + 2 : ℝ) : ℂ) α
        (fun z => Complex.exp ((t : ℂ) * z) • R z (u : E)) =
        sectorContourInt ((ω + 2 : ℝ) : ℂ) α
          (fun z => ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • (u : E) +
            ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • R z y) := by
      unfold sectorContourInt
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hmem : ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * rayUp α ∈ U := by
          simpa [rayUp] using
            hS.rayPoint_mem_U (a := ω + 2) (by linarith) hα hv.out.le (σ := 1) (by simp)
        have hne' : ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * rayUp α ≠ z₀ := by
          simpa [rayUp] using hne 1 (by simp) v hv.out.le
        dsimp only
        rw [hsplit_pt _ hmem hne']
      · refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hmem : ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * rayDn α ∈ U := by
          simpa [rayDn, sub_eq_add_neg] using
            hS.rayPoint_mem_U (a := ω + 2) (by linarith) hα hv.out.le (σ := -1) (by simp)
        have hne' : ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * rayDn α ≠ z₀ := by
          simpa [rayDn, sub_eq_add_neg] using hne (-1) (by simp) v hv.out.le
        dsimp only
        rw [hsplit_pt _ hmem hne']
    rw [hcongr,
      sectorContourInt_add
        (f := fun z => ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • (u : E))
        (g := fun z => ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • R z y)
        (by simpa [rayUp] using h1_int 1 (by simp))
        (by simpa [rayDn, sub_eq_add_neg] using h1_int (-1) (by simp))
        (by simpa [rayUp] using h2_int 1 (by simp))
        (by simpa [rayDn, sub_eq_add_neg] using h2_int (-1) (by simp)),
      smul_add]
    congr 1
    -- Evaluate first term via `sectorContourInt_exp_div_left`
    have hfirst : sectorContourInt ((ω + 2 : ℝ) : ℂ) α
        (fun z => ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • (u : E)) =
        (sectorContourInt ((ω + 2 : ℝ) : ℂ) α
          (fun z => (z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z))) • (u : E) := by
      unfold sectorContourInt
      rw [sub_smul]
      congr 1
      · rw [← integral_smul_const_C]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        rw [smul_smul, smul_eq_mul]
      · rw [← integral_smul_const_C]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        rw [smul_smul, smul_eq_mul]
    rw [hfirst, sectorContourInt_exp_div_left hα0 ht (by simp [z₀]), smul_smul]
    have h2pi_ne : (2 : ℂ) * (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
  -- Step 2: Send `t → 0⁺` in the remainder term via dominated convergence
  have hrem_ray : ∀ (σ : ℝ), |σ| = 1 →
      let d : ℂ := (-α : ℂ) + (σ : ℂ) * I
      Tendsto (fun t : ℝ =>
        ∫ v in Ioi (0 : ℝ), d •
          (((((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀)⁻¹ *
            Complex.exp ((t : ℂ) * (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d))) •
            R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d) y))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ v in Ioi (0 : ℝ), d •
          ((((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀)⁻¹ •
            R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d) y))) := by
    intro σ hσ d
    have hbound_inv := integral_Ioi_inv_add_sq (c := 1) one_pos
    set K : ℝ := ‖d‖ * (4 * (1 + α) ^ 2 * Real.exp |ω + 2| * M * ‖y‖)
    let bound : ℝ → ℝ := fun v => K * ((1 + v) ^ 2)⁻¹
    have hbound_int : IntegrableOn bound (Ioi 0) := hbound_inv.1.const_mul K
    have hne : ∀ v : ℝ, 0 ≤ v → ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d ≠ z₀ := by
      intro v hv h0
      have hsep := rayPoint_norm_sub_ge_shift (ω := ω + 1) (a := ω + 2) (α := α) (u := v)
        hα0.le hv σ hσ
      have heq : ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - ((ω + 1 : ℝ) : ℂ) = 0 := sub_eq_zero.mpr h0
      rw [heq, norm_zero, mul_zero] at hsep; linarith
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      have hlin : Continuous (fun v : ℝ => ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hRy : ContinuousOn (fun v : ℝ => R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d) y) (Ioi 0) :=
        ((ContinuousLinearMap.apply ℂ E y).continuous.comp_continuousOn hS.continuousOn).comp
          hlin.continuousOn fun v hv => hS.rayPoint_mem_U (by linarith) hα hv.out.le hσ
      have hsc : ContinuousOn (fun v : ℝ =>
          (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀)⁻¹ *
            Complex.exp ((t : ℂ) * (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d))) (Ioi 0) :=
        ((hlin.sub continuous_const).continuousOn.inv₀
          fun v hv => sub_ne_zero.mpr (hne v hv.out.le)).mul
          (Complex.continuous_exp.comp (continuous_const.mul hlin)).continuousOn
      exact ((hsc.smul hRy).const_smul d).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv.out
      rw [norm_smul, norm_smul, norm_mul, norm_inv, Complex.norm_exp]
      set z : ℂ := ((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d
      have h1_lo : 1 + v ≤ 2 * (1 + α) * ‖z - z₀‖ := by
        have ha : 1 ≤ (1 + α) * ‖z - z₀‖ := by
          have := rayPoint_norm_sub_ge_shift (ω := ω + 1) (a := ω + 2) (α := α) (u := v)
            hα0.le hv0.le σ hσ
          have heq : ω + 2 - (ω + 1) = 1 := by ring
          simpa [z, d, z₀, heq] using this
        have hb : v ≤ ‖z - z₀‖ := by
          have him : |(z - z₀).im| = v := by simp [z, d, z₀, abs_mul, abs_of_pos hv0, hσ]
          calc v = |(z - z₀).im| := him.symm
            _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
        nlinarith
      have h2_lo : 1 + v ≤ 2 * (1 + α) * ‖z - (ω : ℂ)‖ := by
        have ha : 2 ≤ (1 + α) * ‖z - (ω : ℂ)‖ := by
          have := rayPoint_norm_sub_ge_shift (ω := ω) (a := ω + 2) (α := α) (u := v)
            hα0.le hv0.le σ hσ
          have heq : ω + 2 - ω = 2 := by ring
          simpa [z, d, heq] using this
        have hb : v ≤ ‖z - (ω : ℂ)‖ := by
          have him : |(z - (ω : ℂ)).im| = v := by simp [z, d, abs_mul, abs_of_pos hv0, hσ]
          calc v = |(z - (ω : ℂ)).im| := him.symm
            _ ≤ ‖z - (ω : ℂ)‖ := Complex.abs_im_le_norm _
        nlinarith
      have hpos : 0 < 1 + v := by linarith
      have hinv1 : ‖z - z₀‖⁻¹ ≤ 2 * (1 + α) / (1 + v) := by
        have hlo : (1 + v) / (2 * (1 + α)) ≤ ‖z - z₀‖ := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + α)), mul_comm]; exact h1_lo
        simpa [inv_div] using inv_anti₀ (by positivity) hlo
      have hR : ‖R z‖ ≤ M * (2 * (1 + α)) / (1 + v) := by
        have hmem := hS.rayPoint_mem_sector (a := ω + 2) (by linarith) hα hv0.le hσ
        have hlo : (1 + v) / (2 * (1 + α)) ≤ ‖z - (ω : ℂ)‖ := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + α)), mul_comm]; exact h2_lo
        calc ‖R z‖ ≤ M / ‖z - (ω : ℂ)‖ := hS.bound z hmem
          _ ≤ M / ((1 + v) / (2 * (1 + α))) := by gcongr; exact hS.M_pos.le
          _ = M * (2 * (1 + α)) / (1 + v) := by
              field_simp [hpos.ne', show (2 * (1 + α)) ≠ 0 by linarith]
      have hexp : Real.exp ((t : ℂ) * z).re ≤ Real.exp |ω + 2| := by
        apply Real.exp_le_exp.mpr
        have hre : ((t : ℂ) * z).re = t * (ω + 2) - t * α * v := by
          simp [z, d, Complex.mul_re]; ring
        rw [hre]
        have h1 : t * (ω + 2) ≤ |ω + 2| := by
          calc t * (ω + 2) ≤ t * |ω + 2| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
            _ ≤ 1 * |ω + 2| := mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
            _ = |ω + 2| := one_mul _
        have hpos_tav : 0 ≤ t * α * v := by have := ht.1; positivity
        linarith
      calc ‖d‖ * (‖z - z₀‖⁻¹ * Real.exp ((t : ℂ) * z).re * ‖R z y‖)
          ≤ ‖d‖ * (‖z - z₀‖⁻¹ * Real.exp ((t : ℂ) * z).re * (‖R z‖ * ‖y‖)) := by
            gcongr; exact (R z).le_opNorm y
        _ ≤ ‖d‖ * ((2 * (1 + α) / (1 + v)) * Real.exp |ω + 2| *
            ((M * (2 * (1 + α)) / (1 + v)) * ‖y‖)) := by gcongr
        _ = bound v := by simp only [bound, K]; field_simp [hpos.ne']; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      have hc : ContinuousAt (fun t : ℝ => d •
          (((((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d - z₀)⁻¹ *
            Complex.exp ((t : ℂ) * (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d))) •
            R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d) y)) 0 := by
        have hexp_c : Continuous (fun t : ℝ =>
            Complex.exp ((t : ℂ) * (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * d))) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        exact (((continuous_const.mul hexp_c).smul continuous_const).const_smul d).continuousAt
      simpa using hc.continuousWithinAt.tendsto
  have hrem_lim : Tendsto (fun t : ℝ =>
      (2 * π * I)⁻¹ • sectorContourInt ((ω + 2 : ℝ) : ℂ) α
        (fun z => ((z - z₀)⁻¹ * Complex.exp ((t : ℂ) * z)) • R z y))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hU := hrem_ray 1 (by simp)
    have hD := hrem_ray (-1) (by simp)
    have hsub := (hU.sub hD).const_smul (2 * π * I)⁻¹
    have h0 := sectorContourInt_inv_resolvent_zero hS y
    have hdirU : ((-α : ℂ) + ((1 : ℝ) : ℂ) * I) = rayUp α := by simp [rayUp]
    have hdirD : ((-α : ℂ) + ((-1 : ℝ) : ℂ) * I) = rayDn α := by simp [rayDn, sub_eq_add_neg]
    simp only [hdirU, hdirD] at hsub
    have heq0 : (2 * π * I)⁻¹ •
        ((∫ v in Ioi (0 : ℝ), rayUp α •
            ((((ω + 2 : ℝ) : ℂ) + (v : ℂ) * rayUp α - z₀)⁻¹ •
              R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * rayUp α) y)) -
         (∫ v in Ioi (0 : ℝ), rayDn α •
            ((((ω + 2 : ℝ) : ℂ) + (v : ℂ) * rayDn α - z₀)⁻¹ •
              R (((ω + 2 : ℝ) : ℂ) + (v : ℂ) * rayDn α) y))) = 0 := by
      change (2 * π * I)⁻¹ • sectorContourInt ((ω + 2 : ℝ) : ℂ) α
        (fun z => (z - z₀)⁻¹ • R z y) = 0
      rw [h0, smul_zero]
    rw [heq0] at hsub
    exact hsub
  have hexp_lim : Tendsto (fun t : ℝ => Complex.exp ((t : ℂ) * z₀) • (u : E))
      (𝓝[>] (0 : ℝ)) (𝓝 (u : E)) := by
    have hc : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * z₀) • (u : E)) :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).smul
        continuous_const
    simpa using hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt.tendsto
  have hsum := hexp_lim.add hrem_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hdecomp t ht).symm

/-- **M3 (Strong continuity at `0⁺` on all of `E`)**: for dense `D`, `S t x → x` as `t → 0⁺`
for every `x : E`. -/
theorem semigroup_tendsto_zero (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E)) (x : E) :
    Tendsto (fun t : ℝ => semigroup R ω θ t x) (𝓝[>] 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := semigroupBound θ M * Real.exp |ω|
  have hK : 0 < K := mul_pos (semigroupBound_pos θ M) (Real.exp_pos _)
  have hK_le : ∀ t ∈ Ioo (0 : ℝ) 1, ‖semigroup R ω θ t‖ ≤ K := by
    intro t ht
    refine (norm_semigroup_le hS ht.1.le).trans ?_
    have hC := (semigroupBound_pos θ M).le
    dsimp only [K]
    gcongr
    calc ω * t ≤ |ω| * t := mul_le_mul_of_nonneg_right (le_abs_self ω) ht.1.le
      _ ≤ |ω| * 1 := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)
      _ = |ω| := mul_one _
  obtain ⟨u, hu_ball, huD⟩ := Metric.dense_iff.mp hD x (ε / (2 * (K + 1))) (by positivity)
  have hxu : ‖x - u‖ < ε / (2 * (K + 1)) := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hu_ball
  have htu := Metric.tendsto_nhds.mp (semigroup_tendsto_zero_dom hS ⟨u, huD⟩) (ε / 2) (half_pos hε)
  filter_upwards [htu, Ioo_mem_nhdsGT one_pos] with t ht_u ht01
  rw [dist_eq_norm] at ht_u ⊢
  have h1 : ‖semigroup R ω θ t x - x‖ ≤
      ‖semigroup R ω θ t (x - u)‖ + ‖semigroup R ω θ t u - u‖ + ‖u - x‖ := by
    have heq : semigroup R ω θ t x - x =
        semigroup R ω θ t (x - u) + (semigroup R ω θ t u - u) + (u - x) := by
      rw [map_sub]; abel
    rw [heq]
    calc ‖semigroup R ω θ t (x - u) + (semigroup R ω θ t u - u) + (u - x)‖
        ≤ ‖semigroup R ω θ t (x - u) + (semigroup R ω θ t u - u)‖ + ‖u - x‖ := norm_add_le _ _
      _ ≤ ‖semigroup R ω θ t (x - u)‖ + ‖semigroup R ω θ t u - u‖ + ‖u - x‖ := by
          gcongr; exact norm_add_le _ _
  have h2 : ‖semigroup R ω θ t (x - u)‖ ≤ K * ‖x - u‖ :=
    ((semigroup R ω θ t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK_le t ht01) (norm_nonneg _))
  have h3 : ‖u - x‖ = ‖x - u‖ := norm_sub_rev u x
  have h4 : (K + 1) * ‖x - u‖ < ε / 2 := by
    have hpos : (0 : ℝ) < K + 1 := by linarith
    calc (K + 1) * ‖x - u‖ < (K + 1) * (ε / (2 * (K + 1))) :=
          mul_lt_mul_of_pos_left hxu hpos
      _ = ε / 2 := by field_simp [hpos.ne']
  linarith

/-- **M3 (Strong continuity on `[0, ∞)`)**: `t ↦ S t x` is continuous on `Ici 0` for every `x : E`. -/
theorem semigroup_continuousOn (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E)) (x : E) :
    ContinuousOn (fun t : ℝ => semigroup R ω θ t x) (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htpos
  · -- Continuity at `0` within `Ici 0`
    rw [ContinuousWithinAt, semigroup_zero]
    simp only [one_apply_eq_self]
    have hgt := semigroup_tendsto_zero hS hD x
    rw [Metric.tendsto_nhds] at hgt ⊢
    intro ε hε
    have hmem := hgt ε hε
    rw [eventually_nhdsWithin_iff] at hmem ⊢
    filter_upwards [hmem] with s hs hs0
    rcases eq_or_lt_of_le (mem_Ici.mp hs0) with rfl | hspos
    · simpa [semigroup_zero] using hε
    · exact hs hspos
  · exact (semigroup_hasDerivAt_apply_general hS htpos x).continuousAt.continuousWithinAt

/-- **M3 (FTC integral identity along `u : D`)**: for `h ≥ 0`,
`S h u - u = ∫ τ in (0 : ℝ)..h, S τ (T u)`. -/
lemma semigroup_sub_eq_integral (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E))
    (u : D) {h : ℝ} (hh : 0 ≤ h) :
    semigroup R ω θ h u - (u : E) = ∫ τ in (0 : ℝ)..h, semigroup R ω θ τ (T u) := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  have hcont : ContinuousOn (fun τ : ℝ => semigroup R ω θ τ (T u)) (Icc 0 h) :=
    (semigroup_continuousOn hS hD (T u)).mono Icc_subset_Ici_self
  have hstep : ∀ a ∈ Ioo (0 : ℝ) h,
      semigroup R ω θ h u - semigroup R ω θ a u = ∫ τ in a..h, semigroup R ω θ τ (T u) := by
    intro a ha
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ => semigroup R ω θ τ (u : E)) ?_ ?_).symm
    · intro τ hτ
      rw [uIcc_of_le ha.2.le] at hτ
      exact semigroup_hasDerivAt_apply hS (lt_of_lt_of_le ha.1 hτ.1) u
    · exact (hcont.mono (by
        rw [uIcc_of_le ha.2.le]
        exact fun τ hτ => ⟨le_trans ha.1.le hτ.1, hτ.2⟩)).intervalIntegrable
  -- Send `a → 0⁺`
  have hlhs : Tendsto (fun a : ℝ => semigroup R ω θ h u - semigroup R ω θ a u)
      (𝓝[>] 0) (𝓝 (semigroup R ω θ h u - (u : E))) :=
    tendsto_const_nhds.sub (semigroup_tendsto_zero_dom hS u)
  have hrhs : Tendsto (fun a : ℝ => ∫ τ in a..h, semigroup R ω θ τ (T u))
      (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..h, semigroup R ω θ τ (T u))) := by
    set K : ℝ := semigroupBound θ M * Real.exp (max (ω * h) 0) * ‖T u‖
    have hK_le : ∀ τ ∈ Icc (0 : ℝ) h, ‖semigroup R ω θ τ (T u)‖ ≤ K := by
      intro τ hτ
      have h1 := ((semigroup R ω θ τ).le_opNorm (T u)).trans
        (mul_le_mul_of_nonneg_right (norm_semigroup_le hS hτ.1) (norm_nonneg _))
      have hω : ω * τ ≤ max (ω * h) 0 := by
        rcases le_or_gt 0 ω with hω0 | hω0
        · exact (mul_le_mul_of_nonneg_left hτ.2 hω0).trans (le_max_left _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg hω0.le hτ.1).trans (le_max_right _ _)
      have hC := (semigroupBound_pos θ M).le
      calc ‖semigroup R ω θ τ (T u)‖
          ≤ semigroupBound θ M * Real.exp (ω * τ) * ‖T u‖ := h1
        _ ≤ semigroupBound θ M * Real.exp (max (ω * h) 0) * ‖T u‖ := by gcongr
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun a : ℝ => K * a) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.const_mul K
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [Ioo_mem_nhdsGT hhpos] with a ha
    have hi1 : IntervalIntegrable (fun τ => semigroup R ω θ τ (T u)) volume 0 a :=
      (hcont.mono (by rw [uIcc_of_le ha.1.le]; exact Icc_subset_Icc_right ha.2.le)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun τ => semigroup R ω θ τ (T u)) volume a h :=
      (hcont.mono (by rw [uIcc_of_le ha.2.le]; exact Icc_subset_Icc_left ha.1.le)).intervalIntegrable
    have hsplit : (∫ τ in a..h, semigroup R ω θ τ (T u)) -
        (∫ τ in (0 : ℝ)..h, semigroup R ω θ τ (T u)) =
        -(∫ τ in (0 : ℝ)..a, semigroup R ω θ τ (T u)) := by
      have := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      linear_combination (norm := module) (1 : ℝ) • this
    rw [Real.norm_of_nonneg (norm_nonneg _), hsplit, norm_neg]
    calc ‖∫ τ in (0 : ℝ)..a, semigroup R ω θ τ (T u)‖
        ≤ K * |a - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
          rw [uIoc_of_le ha.1.le] at hτ
          exact hK_le τ ⟨hτ.1.le, hτ.2.trans ha.2.le⟩
      _ = K * a := by rw [sub_zero, abs_of_pos ha.1]
  have heq : (fun a : ℝ => semigroup R ω θ h u - semigroup R ω θ a u) =ᶠ[𝓝[>] 0]
      (fun a : ℝ => ∫ τ in a..h, semigroup R ω θ τ (T u)) := by
    filter_upwards [Ioo_mem_nhdsGT hhpos] with a ha
    exact hstep a ha
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

/-- **M3 (Right/one-sided derivative on `[0, ∞)`)**: for every `u : D` and `t ≥ 0`,
`HasDerivWithinAt (fun τ => S τ u) (S t (T u)) (Ici 0) t`. -/
theorem semigroup_hasDerivWithinAt_apply (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E))
    (u : D) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => semigroup R ω θ τ u) (semigroup R ω θ t (T u)) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
    intro ε hε
    have hcont0 : ContinuousWithinAt (fun τ : ℝ => semigroup R ω θ τ (T u)) (Ici 0) 0 :=
      semigroup_continuousOn hS hD (T u) 0 (Set.mem_Ici.mpr le_rfl)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp hcont0 (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh hh0
    simp only [dist_zero_right, sub_zero]
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le (mem_Ici.mp hh0) with rfl | hhpos
    · simpa using hε
    have hrem : semigroup R ω θ h u - semigroup R ω θ 0 u - h • semigroup R ω θ 0 (T u) =
        ∫ τ in (0 : ℝ)..h, (semigroup R ω θ τ (T u) - semigroup R ω θ 0 (T u)) := by
      have hint1 : IntervalIntegrable (fun τ => semigroup R ω θ τ (T u)) volume 0 h :=
        ((semigroup_continuousOn hS hD (T u)).mono
          (by rw [uIcc_of_le hhpos.le]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun _ : ℝ => semigroup R ω θ 0 (T u)) volume 0 h :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
        sub_zero, ← semigroup_sub_eq_integral hS hD u hhpos.le]
      simp [semigroup_zero]
    rw [hrem]
    have hbound : ‖∫ τ in (0 : ℝ)..h, (semigroup R ω θ τ (T u) - semigroup R ω θ 0 (T u))‖ ≤
        (ε / 2) * h := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
        (C := ε / 2) (f := fun τ => semigroup R ω θ τ (T u) - semigroup R ω θ 0 (T u))
        fun τ hτ => by
          rw [uIoc_of_le hhpos.le] at hτ
          have hdist : dist τ 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
            have hh_lt : h < δ := by
              have := Metric.mem_ball.mp hh
              rwa [Real.dist_eq, sub_zero, abs_of_pos hhpos] at this
            exact lt_of_le_of_lt hτ.2 hh_lt
          have hlt := hδ_lt (Set.mem_Ici.mpr hτ.1.le) hdist
          rw [dist_eq_norm] at hlt
          exact hlt.le
      simpa [sub_zero, abs_of_pos hhpos] using h1
    have hnh : ‖h‖ = h := by rw [Real.norm_eq_abs, abs_of_pos hhpos]
    rw [hnh]
    calc h⁻¹ * ‖∫ τ in (0 : ℝ)..h, (semigroup R ω θ τ (T u) - semigroup R ω θ 0 (T u))‖
        ≤ h⁻¹ * ((ε / 2) * h) := by gcongr
      _ = ε / 2 := by field_simp [hhpos.ne']
      _ < ε := half_lt_self hε
  · exact (semigroup_hasDerivAt_apply hS htpos u).hasDerivWithinAt

end GeneratorM3

/-! ## 5. M4 — The Laplace transform identity -/

section LaplaceM4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- **M4 (Integrability of the Laplace integrand)**: for real `lam > ω` and `x : E`,
`t ↦ e^{-lam * t} • S t x` is Bochner integrable on `Ioi 0`. -/
theorem integrableOn_laplace_semigroup (hS : IsSectorial T U R ω θ M)
    {lam : ℝ} (hlam : ω < lam) (x : E) :
    IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) • semigroup R ω θ t x) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ =>
      (semigroupBound θ M * ‖x‖) * Real.exp (-(lam - ω) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ =>
        Real.exp (-(lam * t)) • semigroup R ω θ t x) (Ioi 0) := by
      intro t ht
      have h1 : ContinuousAt (fun τ : ℝ => Real.exp (-(lam * τ))) t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
      have h2 : ContinuousAt (fun τ : ℝ => semigroup R ω θ τ x) t :=
        (semigroup_hasDerivAt_apply_general hS ht x).continuousAt
      exact (h1.smul h2).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := ((semigroup R ω θ t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_semigroup_le hS ht.out.le) (norm_nonneg x))
    calc Real.exp (-(lam * t)) * ‖semigroup R ω θ t x‖
        ≤ Real.exp (-(lam * t)) * (semigroupBound θ M * Real.exp (ω * t) * ‖x‖) := by gcongr
      _ = (semigroupBound θ M * ‖x‖) * (Real.exp (-(lam * t)) * Real.exp (ω * t)) := by ring
      _ = (semigroupBound θ M * ‖x‖) * Real.exp (-(lam - ω) * t) := by
          rw [← Real.exp_add]; congr 2; ring

/-- **M4 (The Laplace transform identity, `uc8:laplace`)**: for every real `lam > ω` and `x : E`,
`∫ t in Ioi 0, Real.exp (-(lam * t)) • S t x = R lam x`. -/
theorem laplace_semigroup (hS : IsSectorial T U R ω θ M)
    {lam : ℝ} (hlam : ω < lam) (x : E) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • semigroup R ω θ t x) = R (lam : ℂ) x := by
  have hlamU : (lam : ℂ) ∈ U := hS.real_mem_U hlam
  set u : D := ⟨R (lam : ℂ) x, hS.resolvent.mem _ hlamU x⟩
  have hright : (lam : ℂ) • (u : E) - T u = x := hS.resolvent.right _ hlamU x
  let g : ℝ → E := fun t => Real.exp (-(lam * t)) • semigroup R ω θ t (u : E)
  have hg_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt g (-(Real.exp (-(lam * t)) • semigroup R ω θ t x)) t := by
    intro t ht
    have h1 : HasDerivAt (fun τ : ℝ => Real.exp (-(lam * τ)))
        ((-lam) * Real.exp (-(lam * t))) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -(lam * τ)) (-lam) t := by
        have h0 := (hasDerivAt_id' t).const_mul (-lam)
        refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun τ => by ring)).congr_deriv (by ring)
      simpa [mul_comm] using hlin.exp
    have h2 : HasDerivAt (fun τ : ℝ => semigroup R ω θ τ (u : E))
        (semigroup R ω θ t (T u)) t := semigroup_hasDerivAt_apply hS ht u
    refine (h1.smul h2).congr_deriv ?_
    have hTu : T u = (lam : ℂ) • (u : E) - x := by
      linear_combination (norm := module) (-1 : ℂ) • hright
    rw [hTu, map_sub, map_smul, Complex.coe_smul, smul_sub, smul_smul,
      show (-lam) * Real.exp (-(lam * t)) = -(Real.exp (-(lam * t)) * lam) by ring, neg_smul]
    abel
  have hint := integrableOn_laplace_semigroup hS hlam x
  -- For any `a > 0`, `∫_{Ioi a} e^{-lam t} S t x dt = g a`
  have htail : ∀ a : ℝ, 0 < a →
      (∫ t in Ioi a, Real.exp (-(lam * t)) • semigroup R ω θ t x) = g a := by
    intro a ha
    have hg_top : Tendsto g atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ => (semigroupBound θ M * ‖(u : E)‖) *
          Real.exp (-(lam - ω) * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => -(lam - ω) * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (semigroupBound θ M * ‖(u : E)‖)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [g]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := ((semigroup R ω θ t).le_opNorm (u : E)).trans
        (mul_le_mul_of_nonneg_right (norm_semigroup_le hS ht) (norm_nonneg _))
      calc Real.exp (-(lam * t)) * ‖semigroup R ω θ t (u : E)‖
          ≤ Real.exp (-(lam * t)) * (semigroupBound θ M * Real.exp (ω * t) * ‖(u : E)‖) := by gcongr
        _ = (semigroupBound θ M * ‖(u : E)‖) * (Real.exp (-(lam * t)) * Real.exp (ω * t)) := by ring
        _ = (semigroupBound θ M * ‖(u : E)‖) * Real.exp (-(lam - ω) * t) := by
            rw [← Real.exp_add]; congr 2; ring
    have hftc : ∀ b : ℝ, a ≤ b →
        (∫ t in a..b, Real.exp (-(lam * t)) • semigroup R ω θ t x) = g a - g b := by
      intro b hab
      have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := a) (b := b) (f := g)
        (f' := fun t => -(Real.exp (-(lam * t)) • semigroup R ω θ t x))
        (fun t ht => by
          rw [uIcc_of_le hab] at ht
          exact hg_deriv t (lt_of_lt_of_le ha ht.1))
        ((hint.mono_set (by
          rw [uIcc_of_le hab]
          exact fun t ht => lt_of_lt_of_le ha ht.1)).intervalIntegrable.neg)
      rw [intervalIntegral.integral_neg] at hneg
      linear_combination (norm := module) (-1 : ℝ) • hneg
    have hlim_int : Tendsto (fun b : ℝ => ∫ t in a..b, Real.exp (-(lam * t)) • semigroup R ω θ t x)
        atTop (𝓝 (∫ t in Ioi a, Real.exp (-(lam * t)) • semigroup R ω θ t x)) :=
      intervalIntegral_tendsto_integral_Ioi a (hint.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hlim_g : Tendsto (fun b : ℝ => g a - g b) atTop (𝓝 (g a)) := by
      simpa using tendsto_const_nhds.sub hg_top
    refine tendsto_nhds_unique hlim_int (hlim_g.congr' ?_)
    filter_upwards [eventually_ge_atTop a] with b hab
    exact (hftc b hab).symm
  -- Send `a → 0⁺`
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 (R (lam : ℂ) x)) := by
    have h1 : Tendsto (fun a : ℝ => Real.exp (-(lam * a))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun a : ℝ => Real.exp (-(lam * a))) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt.tendsto
    have h2 : Tendsto (fun a : ℝ => semigroup R ω θ a (u : E)) (𝓝[>] 0) (𝓝 (u : E)) :=
      semigroup_tendsto_zero_dom hS u
    simpa [g, u] using h1.smul h2
  have hint_zero : Tendsto (fun a : ℝ => ∫ t in Ioi a, Real.exp (-(lam * t)) • semigroup R ω θ t x)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • semigroup R ω θ t x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set K : ℝ := semigroupBound θ M * ‖x‖
    have hlim0 : Tendsto (fun a : ℝ => K * a) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.const_mul K
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := Ioc_disjoint_Ioi_same
    have hunion : Ioc (0 : ℝ) a ∪ Ioi a = Ioi 0 := Ioc_union_Ioi_eq_Ioi ha.out.le
    have hsplit : (∫ t in Ioi a, Real.exp (-(lam * t)) • semigroup R ω θ t x) -
        (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • semigroup R ω θ t x) =
        -(∫ t in Ioc (0 : ℝ) a, Real.exp (-(lam * t)) • semigroup R ω θ t x) := by
      have h := setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha.out.le))
      rw [hunion] at h
      linear_combination (norm := module) (-1 : ℝ) • h
    rw [Real.norm_of_nonneg (norm_nonneg _), hsplit, norm_neg,
      ← intervalIntegral.integral_of_le ha.out.le]
    calc ‖∫ t in (0 : ℝ)..a, Real.exp (-(lam * t)) • semigroup R ω θ t x‖
        ≤ K * |a - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
          rw [uIoc_of_le ha.out.le] at ht
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 := ((semigroup R ω θ t).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (norm_semigroup_le hS ht.1.le) (norm_nonneg x))
          have hexp_le : Real.exp (-(lam * t)) * Real.exp (ω * t) ≤ 1 := by
            rw [← Real.exp_add]
            exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
          calc Real.exp (-(lam * t)) * ‖semigroup R ω θ t x‖
              ≤ Real.exp (-(lam * t)) * (semigroupBound θ M * Real.exp (ω * t) * ‖x‖) := by gcongr
            _ = K * (Real.exp (-(lam * t)) * Real.exp (ω * t)) := by simp only [K]; ring
            _ ≤ K * 1 := by
                have hK0 : 0 ≤ K := mul_nonneg (semigroupBound_pos θ M).le (norm_nonneg x)
                gcongr
            _ = K := mul_one _
      _ = K * a := by rw [sub_zero, abs_of_pos ha.out]
  exact tendsto_nhds_unique (hint_zero.congr' (by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact htail a ha)) hg_zero

end LaplaceM4

/-! ## 6. M5 — Project interface: `exists_analyticSemigroup`, `voc_of_sectorial`, `trick_integral_of_sectorial` -/

section ProjectInterfaceM5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- **M5 (Packaged analytic semigroup theorem)**: a densely defined sectorial operator generates
an analytic `C₀`-semigroup `S : ℝ → E →L[ℂ] E` satisfying `S 0 = 1`, the semigroup law,
exponential growth `‖S t‖ ≤ C e^{ω t}`, resolvent commutation, strong continuity on `[0, ∞)`,
domain mapping `S t E ⊆ D` for `t > 0`, two-sided differentiability on `(0, ∞)`, one-sided
differentiability on `[0, ∞)` along `D`, and the Laplace transform identity for all `lam > ω`. -/
theorem exists_analyticSemigroup (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E)) :
    ∃ (S : ℝ → E →L[ℂ] E) (C : ℝ),
      0 < C ∧
      S 0 = 1 ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S t * S s = S (t + s)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ C * Real.exp (ω * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w ∈ U, S t * R w = R w * S t) ∧
      (∀ x : E, ContinuousOn (fun t => S t x) (Ici 0)) ∧
      (∀ t : ℝ, 0 < t → ∀ x : E, S t x ∈ D) ∧
      (∀ (u : D) (t : ℝ), 0 < t → HasDerivAt (fun τ => S τ u) (S t (T u)) t) ∧
      (∀ (u : D) (t : ℝ), 0 ≤ t → HasDerivWithinAt (fun τ => S τ u) (S t (T u)) (Ici 0) t) ∧
      (∀ (lam : ℝ), ω < lam → ∀ x : E,
        (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S t x) = R (lam : ℂ) x) :=
  ⟨semigroup R ω θ, semigroupBound θ M,
    semigroupBound_pos θ M,
    semigroup_zero R ω θ,
    fun _ _ ht hs => semigroup_mul hS ht hs,
    fun _ ht => norm_semigroup_le hS ht,
    fun _ ht _ hw => semigroup_comm_resolvent hS ht hw,
    fun x => semigroup_continuousOn hS hD x,
    fun _ ht x => semigroup_mem_dom hS ht x,
    fun u _ ht => semigroup_hasDerivAt_apply hS ht u,
    fun u _ ht => semigroup_hasDerivWithinAt_apply hS hD u ht,
    fun _ hlam x => laplace_semigroup hS hlam x⟩

/-- **M5 (Variation of constants for a sectorial generator, `fimiv7:representation`)**:
plugs the sectorial semigroup directly into `ThermoBlowup.voc_semigroup` in `SemigroupVOC.lean`
via `ContinuousLinearMap.restrictScalars ℝ`. Any classical solution of `u' = Tu + f` on `(s₀, s)`
satisfies `u(s) = S(s - s₀) u(s₀) + ∫_{s₀}^s S(s - t) f(t) dt`. -/
theorem voc_of_sectorial (hS : IsSectorial T U R ω θ M) (hD : Dense (D : Set E))
    {u f : ℝ → E} {s₀ s : ℝ} (hss : s₀ ≤ s)
    (huD : ∀ t ∈ Ioo s₀ s, u t ∈ D)
    (hu : ∀ t (ht : t ∈ Ioo s₀ s), HasDerivAt u (T ⟨u t, huD t ht⟩ + f t) t)
    (hucont : ContinuousOn u (Icc s₀ s))
    (hf : ContinuousOn f (Icc s₀ s)) :
    u s = semigroup R ω θ (s - s₀) (u s₀) +
      ∫ t in s₀..s, semigroup R ω θ (s - t) (f t) := by
  classical
  let Sℝ : ℝ → E →L[ℝ] E := fun τ => (semigroup R ω θ τ).restrictScalars ℝ
  let B : E → E := fun x => if hx : x ∈ D then T ⟨x, hx⟩ else 0
  set K : ℝ := semigroupBound θ M * Real.exp (max (ω * (s - s₀)) 0)
  have hT0 : Sℝ 0 = ContinuousLinearMap.id ℝ E := by
    ext x; simp [Sℝ, semigroup_zero]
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
  have hstrong : ∀ x : E, ContinuousOn (fun τ => Sℝ τ x) (Icc 0 (s - s₀)) := fun x =>
    (semigroup_continuousOn hS hD x).mono Icc_subset_Ici_self
  have hgen : ∀ t ∈ Ioo s₀ s,
      HasDerivAt (fun τ => Sℝ τ (u t)) (Sℝ (s - t) (B (u t))) (s - t) := by
    intro t ht
    have hB : B (u t) = T ⟨u t, huD t ht⟩ := by simp [B, huD t ht]
    rw [hB]
    exact semigroup_hasDerivAt_apply hS (sub_pos.mpr ht.2) ⟨u t, huD t ht⟩
  have huB : ∀ t ∈ Ioo s₀ s, HasDerivAt u (B (u t) + f t) t := by
    intro t ht
    have hB : B (u t) = T ⟨u t, huD t ht⟩ := by simp [B, huD t ht]
    rw [hB]
    exact hu t ht
  exact ThermoBlowup.voc_semigroup hss hT0 hM hstrong hgen huB hucont hf

/-- **M5 (Integral form of Lemma `uc8:trick` for a sectorial semigroup)**:
for any bounded operator `Pm : E →L[ℂ] E` commuting with `R lam` (`lam > ω`), `r : D`, and `t ≥ 0`,
`S t (Pm r) = ∫ σ in Ioi 0, Real.exp (-(lam * σ)) • S (t + σ) (Pm (lam • r - T r))`. -/
theorem trick_integral_of_sectorial (hS : IsSectorial T U R ω θ M)
    {Pm : E →L[ℂ] E} {lam t : ℝ} (hlam : ω < lam) (ht : 0 ≤ t)
    (hcomm : Pm * R (lam : ℂ) = R (lam : ℂ) * Pm) (r : D) :
    semigroup R ω θ t (Pm r) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) •
        semigroup R ω θ (t + σ) (Pm ((lam : ℂ) • (r : E) - T r)) := by
  have hlamU : (lam : ℂ) ∈ U := hS.real_mem_U hlam
  set y : E := (lam : ℂ) • (r : E) - T r
  have hR_y : R (lam : ℂ) y = (r : E) := hS.resolvent.left (lam : ℂ) hlamU r
  have hPm_r : Pm (r : E) = R (lam : ℂ) (Pm y) := by
    rw [← hR_y]
    exact congrArg (fun L : E →L[ℂ] E => L y) hcomm
  have hlap : Pm (r : E) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) • semigroup R ω θ σ (Pm y) := by
    rw [hPm_r, laplace_semigroup hS hlam (Pm y)]
  have hint : IntegrableOn (fun σ : ℝ =>
      Real.exp (-(lam * σ)) • semigroup R ω θ σ (Pm y)) (Ioi 0) :=
    integrableOn_laplace_semigroup hS hlam (Pm y)
  rw [hlap]
  change ((semigroup R ω θ t).restrictScalars ℝ)
    (∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) • semigroup R ω θ σ (Pm y)) = _
  rw [← ((semigroup R ω θ t).restrictScalars ℝ).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
  have hsm := semigroup_mul hS ht hσ.out.le
  change ((semigroup R ω θ t).restrictScalars ℝ)
    (Real.exp (-(lam * σ)) • semigroup R ω θ σ (Pm y)) = _
  rw [((semigroup R ω θ t).restrictScalars ℝ).map_smul]
  change Real.exp (-(lam * σ)) • (semigroup R ω θ t * semigroup R ω θ σ) (Pm y) = _
  rw [hsm]

end ProjectInterfaceM5

/-! ## 7. M6 — Bounded perturbations -/

section BoundedPerturbationM6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- Norm bound for the Neumann inverse: if `‖A‖ ≤ 1 / 2` in `E →L[ℂ] E`, then
`‖Ring.inverse (1 - A)‖ ≤ 2`. -/
private lemma norm_inverse_one_sub_le_two {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1 / 2) :
    ‖Ring.inverse (1 - A)‖ ≤ 2 := by
  have hlt : ‖A‖ < 1 := lt_of_le_of_lt hA (by norm_num)
  set u := Units.oneSub A hlt
  have hinv : Ring.inverse (1 - A) = ↑u⁻¹ := NormedRing.inverse_one_sub A hlt
  have hmul : (1 - A) * Ring.inverse (1 - A) = 1 := by
    rw [hinv, ← Units.val_oneSub A hlt, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have heq : Ring.inverse (1 - A) = 1 + A * Ring.inverse (1 - A) := by
    linear_combination (norm := noncomm_ring) hmul
  have hle : ‖Ring.inverse (1 - A)‖ ≤ 1 + (1 / 2) * ‖Ring.inverse (1 - A)‖ := by
    calc ‖Ring.inverse (1 - A)‖ = ‖1 + A * Ring.inverse (1 - A)‖ := congrArg norm heq
      _ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖A * Ring.inverse (1 - A)‖ := norm_add_le _ _
      _ ≤ 1 + ‖A‖ * ‖Ring.inverse (1 - A)‖ :=
          add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
      _ ≤ 1 + (1 / 2) * ‖Ring.inverse (1 - A)‖ := by gcongr
  linarith

/-- **M6 (Bounded perturbation of a sectorial operator)**: if `T` is sectorial on `sector ω θ`
with constant `M` and `K : E →L[ℂ] E` is bounded, then `T + K|_D` is sectorial on the shifted
sector `sector ω' θ` (`ω' = ω + 2 * M * (1 + sectorSlope θ) * ‖K‖ + 1`) with open resolvent set
`U' = {z ∈ U | ‖K * R z‖ < 1}`, resolvent `R'(z) = R(z) * Ring.inverse (1 - K * R(z))`, and
constant `M' = 2 * M * (2 + sectorSlope θ)`. -/
theorem IsSectorial.add_bounded (hS : IsSectorial T U R ω θ M) (K : E →L[ℂ] E) :
    IsSectorial (T + K.toLinearMap.domRestrict D)
      {z ∈ U | ‖K * R z‖ < 1}
      (fun z => R z * Ring.inverse (1 - K * R z))
      (ω + 2 * M * (1 + sectorSlope θ) * ‖K‖ + 1) θ
      (2 * M * (2 + sectorSlope θ)) := by
  set α := sectorSlope θ
  have hα : 0 < α := sectorSlope_pos hS.theta_gt hS.theta_lt
  set ω' : ℝ := ω + 2 * M * (1 + α) * ‖K‖ + 1
  set U' : Set ℂ := {z ∈ U | ‖K * R z‖ < 1}
  set R' : ℂ → E →L[ℂ] E := fun z => R z * Ring.inverse (1 - K * R z)
  have hopen : IsOpen U' := by
    rw [Metric.isOpen_iff]
    intro z hz
    have hc : ContinuousAt (fun w => ‖K * R w‖) z :=
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E) K).continuous.continuousAt.comp
        (hS.continuousOn.continuousAt (hS.open_U.mem_nhds hz.1))).norm
    have hlt_ev : ∀ᶠ w in 𝓝 z, ‖K * R w‖ < 1 := hc.eventually (gt_mem_nhds hz.2)
    have hboth := Filter.inter_mem (hS.open_U.mem_nhds hz.1) hlt_ev
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hboth
    exact ⟨ε, hε, hball⟩
  have hres : IsResolventOn (T + K.toLinearMap.domRestrict D) U' R' := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz g
      exact hS.resolvent.mem z hz.1 (Ring.inverse (1 - K * R z) g)
    · intro z hz g
      set u := Units.oneSub (K * R z) hz.2
      have hinv : Ring.inverse (1 - K * R z) = ↑u⁻¹ := NormedRing.inverse_one_sub _ hz.2
      have hmul : (1 - K * R z) * Ring.inverse (1 - K * R z) = 1 := by
        rw [hinv, ← Units.val_oneSub _ hz.2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      set y : E := Ring.inverse (1 - K * R z) g
      have hright := hS.resolvent.right z hz.1 y
      have hmul_g : y - K (R z y) = g := by
        have := congrArg (fun L : E →L[ℂ] E => L g) hmul
        simpa [y] using this
      change z • R z y - (T ⟨R z y, hS.resolvent.mem z hz.1 y⟩ + K (R z y)) = g
      linear_combination (norm := module) hright + hmul_g
    · intro z hz u
      set v := Units.oneSub (K * R z) hz.2
      have hinv : Ring.inverse (1 - K * R z) = ↑v⁻¹ := NormedRing.inverse_one_sub _ hz.2
      have hmul : Ring.inverse (1 - K * R z) * (1 - K * R z) = 1 := by
        rw [hinv, ← Units.val_oneSub _ hz.2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      set w : E := z • (u : E) - T u
      have hleft : R z w = (u : E) := hS.resolvent.left z hz.1 u
      have hw : z • (u : E) - (T u + K u) = (1 - K * R z) w := by
        simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp, hleft, w]
        abel
      change R' z (z • (u : E) - (T u + K u)) = (u : E)
      rw [hw]
      change R z ((Ring.inverse (1 - K * R z) * (1 - K * R z)) w) = (u : E)
      rw [hmul, one_apply_eq_self, hleft]
  -- Geometry on the shifted sector `sector ω' θ`
  have hω_lt : ω < ω' := by
    have hM0 := hS.M_pos
    have hnn : 0 ≤ 2 * M * (1 + α) * ‖K‖ := by positivity
    linarith
  have hgeom : ∀ z ∈ sector ω' θ,
      z ∈ sector ω θ ∧ (ω' - ω) ≤ (1 + α) * ‖z - (ω : ℂ)‖ ∧ ‖K * R z‖ ≤ 1 / 2 := by
    intro z hz
    rw [mem_sector_iff hS.theta_gt hS.theta_lt] at hz
    have hre_ge : ω' - ω ≤ (z - (ω : ℂ)).re + α * |(z - (ω : ℂ)).im| := by
      simp only [sub_re, sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      linarith [hz.2]
    have hdist_ge : ω' - ω ≤ (1 + α) * ‖z - (ω : ℂ)‖ := by
      have h1 : (z - (ω : ℂ)).re ≤ ‖z - (ω : ℂ)‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have h2 : |(z - (ω : ℂ)).im| ≤ ‖z - (ω : ℂ)‖ := Complex.abs_im_le_norm _
      nlinarith
    have hne_ω : z ≠ (ω : ℂ) := by
      intro h0
      rw [h0, sub_self, norm_zero, mul_zero] at hdist_ge; linarith
    have hz_mem : z ∈ sector ω θ := by
      rw [mem_sector_iff hS.theta_gt hS.theta_lt]
      exact ⟨hne_ω, by linarith [hz.2]⟩
    have hnorm_pos : 0 < ‖z - (ω : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_ω)
    have h2MK : 2 * M * ‖K‖ ≤ ‖z - (ω : ℂ)‖ := by
      have h1 : (1 + α) * (2 * M * ‖K‖) ≤ (1 + α) * ‖z - (ω : ℂ)‖ := by
        have : ω' - ω = (1 + α) * (2 * M * ‖K‖) + 1 := by simp only [ω']; ring
        linarith
      exact le_of_mul_le_mul_left h1 (by linarith : (0 : ℝ) < 1 + α)
    have hKR : ‖K * R z‖ ≤ 1 / 2 := by
      calc ‖K * R z‖ ≤ ‖K‖ * ‖R z‖ := norm_mul_le _ _
        _ ≤ ‖K‖ * (M / ‖z - (ω : ℂ)‖) := by gcongr; exact hS.bound z hz_mem
        _ = (M * ‖K‖) / ‖z - (ω : ℂ)‖ := by ring
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hnorm_pos two_pos]; linarith
    exact ⟨hz_mem, hdist_ge, hKR⟩
  refine ⟨hopen, hres, hS.theta_gt, hS.theta_lt, ?_, ?_, ?_⟩
  · have := hS.M_ge_one; nlinarith
  · intro z hz
    obtain ⟨hz_mem, _, hKR⟩ := hgeom z hz
    exact ⟨hS.sector_sub hz_mem, lt_of_le_of_lt hKR (by norm_num)⟩
  · intro z hz
    obtain ⟨hz_mem, hdist_ge, hKR⟩ := hgeom z hz
    have hnorm_ω : 0 < ‖z - (ω : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_mem.1)
    have hnorm_ω' : 0 < ‖z - (ω' : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.1)
    have hcomp_dist : ‖z - (ω' : ℂ)‖ ≤ (2 + α) * ‖z - (ω : ℂ)‖ := by
      have heq : z - (ω' : ℂ) = (z - (ω : ℂ)) - ((ω' - ω : ℝ) : ℂ) := by push_cast; ring
      rw [heq]
      calc ‖(z - (ω : ℂ)) - ((ω' - ω : ℝ) : ℂ)‖
          ≤ ‖z - (ω : ℂ)‖ + ‖((ω' - ω : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖z - (ω : ℂ)‖ + (ω' - ω) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hω_lt)]
        _ ≤ ‖z - (ω : ℂ)‖ + (1 + α) * ‖z - (ω : ℂ)‖ := by linarith
        _ = (2 + α) * ‖z - (ω : ℂ)‖ := by ring
    have hinv_le : ‖Ring.inverse (1 - K * R z)‖ ≤ 2 := norm_inverse_one_sub_le_two hKR
    calc ‖R' z‖ ≤ ‖R z‖ * ‖Ring.inverse (1 - K * R z)‖ := norm_mul_le _ _
      _ ≤ (M / ‖z - (ω : ℂ)‖) * 2 :=
          mul_le_mul (hS.bound z hz_mem) hinv_le (norm_nonneg _)
            (div_nonneg hS.M_pos.le (norm_nonneg _))
      _ = (2 * M * (2 + α)) / ((2 + α) * ‖z - (ω : ℂ)‖) := by
          field_simp [hnorm_ω.ne', show (2 + α) ≠ 0 by linarith]
      _ ≤ (2 * M * (2 + α)) / ‖z - (ω' : ℂ)‖ := by
          gcongr; exact mul_nonneg (by have := hS.M_pos; positivity) (by linarith)

/-- **M6 (Semigroup generation for bounded perturbations)**: if `T` is densely defined and
sectorial and `K : E →L[ℂ] E` is bounded, then `T + K|_D` generates an analytic `C₀`-semigroup
with all properties of `exists_analyticSemigroup`. -/
theorem exists_analyticSemigroup_add_bounded (hS : IsSectorial T U R ω θ M)
    (hD : Dense (D : Set E)) (K : E →L[ℂ] E) :
    let ω' := ω + 2 * M * (1 + sectorSlope θ) * ‖K‖ + 1
    let U' := {z ∈ U | ‖K * R z‖ < 1}
    let R' := fun z => R z * Ring.inverse (1 - K * R z)
    ∃ (S : ℝ → E →L[ℂ] E) (C : ℝ),
      0 < C ∧
      S 0 = 1 ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S t * S s = S (t + s)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ C * Real.exp (ω' * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w ∈ U', S t * R' w = R' w * S t) ∧
      (∀ x : E, ContinuousOn (fun t => S t x) (Ici 0)) ∧
      (∀ t : ℝ, 0 < t → ∀ x : E, S t x ∈ D) ∧
      (∀ (u : D) (t : ℝ), 0 < t → HasDerivAt (fun τ => S τ u) (S t (T u + K u)) t) ∧
      (∀ (u : D) (t : ℝ), 0 ≤ t → HasDerivWithinAt (fun τ => S τ u) (S t (T u + K u)) (Ici 0) t) ∧
      (∀ (lam : ℝ), ω' < lam → ∀ x : E,
        (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S t x) = R' (lam : ℂ) x) :=
  exists_analyticSemigroup (hS.add_bounded K) hD

end BoundedPerturbationM6

end ThermoBlowup.Sectorial
