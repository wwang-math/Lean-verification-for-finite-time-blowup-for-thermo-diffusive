/-
# Classical Neumann solutions on `[-R, R]` and their reflection

Proposition `ct20:intervals` concerns the system on a bounded interval `(-R, R)` with
homogeneous Neumann conditions at `X = ±R`. This file defines classical solutions of that
problem (`IsNeumannSolution`) and proves the reflection step of the proof.

The reflection step says that reflecting a function `u` in `X = ±R` produces a twice
differentiable function on `(-3R, 3R)`. Here `u` is `C²` on `[-R, R]` with `u'(±R) = 0`.
The reflected function's second derivative is the reflection of `u''`.

The paper reflects to a periodic function on all of `ℝ`. A single reflection in each
endpoint suffices for the comparison argument in `NeumannIntervals.lean`, which works on
`[-3R, 3R]`.

Derivatives on the closed interval are Mathlib's one-sided `derivWithin _ (Icc (-R) R)`.
-/
import ThermoBlowup.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.Compact

open Set Filter Topology

namespace ThermoBlowup

/-! ### Classical Neumann solutions -/

/-- `(F, T)` is a **classical solution on `[0, τmax) × [-R, R]` with homogeneous Neumann
conditions** of the thermo-diffusive system
`∂τ F = ν ∂XX F - F g(T)`, `∂τ T = ∂XX T + F g(T)`, with data `(F₀, T₀)`.

This is the usual `C([0,τmax) × [-R,R]) ∩ C^{1,2}((0,τmax) × [-R,R])` notion. Spatial
derivatives up to the boundary are the one-sided derivatives `derivWithin _ (Icc (-R) R)`. The
equations hold in the open interval, and `∂X F = ∂X T = 0` at `X = ±R`. Values of `F`, `T`
outside `[-R, R]` play no role. -/
structure IsNeumannSolution (ν : ℝ) (g : ℝ → ℝ) (F₀ T₀ : ℝ → ℝ) (R τmax : ℝ)
    (F T : ℝ → ℝ → ℝ) : Prop where
  pos_R : 0 < R
  pos_time : 0 < τmax
  initial_F : ∀ X ∈ Icc (-R) R, F 0 X = F₀ X
  initial_T : ∀ X ∈ Icc (-R) R, T 0 X = T₀ X
  cont_F : ContinuousOn (Function.uncurry F) (Ico 0 τmax ×ˢ Icc (-R) R)
  cont_T : ContinuousOn (Function.uncurry T) (Ico 0 τmax ×ˢ Icc (-R) R)
  /-- existence of the time derivative, up to the spatial boundary -/
  diffTime_F : ∀ τ ∈ Ioo 0 τmax, ∀ X ∈ Icc (-R) R, DifferentiableAt ℝ (fun t => F t X) τ
  diffTime_T : ∀ τ ∈ Ioo 0 τmax, ∀ X ∈ Icc (-R) R, DifferentiableAt ℝ (fun t => T t X) τ
  /-- `C²` regularity in space up to the boundary -/
  contDiffSpace_F : ∀ τ ∈ Ioo 0 τmax, ContDiffOn ℝ 2 (F τ) (Icc (-R) R)
  contDiffSpace_T : ∀ τ ∈ Ioo 0 τmax, ContDiffOn ℝ 2 (T τ) (Icc (-R) R)
  /-- joint continuity of the derivatives up to the spatial boundary -/
  contDeriv_F : ContinuousOn (Function.uncurry (dTime F)) (Ioo 0 τmax ×ˢ Icc (-R) R) ∧
    ContinuousOn (fun p : ℝ × ℝ => derivWithin (F p.1) (Icc (-R) R) p.2)
      (Ioo 0 τmax ×ˢ Icc (-R) R) ∧
    ContinuousOn (fun p : ℝ × ℝ => derivWithin (derivWithin (F p.1) (Icc (-R) R)) (Icc (-R) R) p.2)
      (Ioo 0 τmax ×ˢ Icc (-R) R)
  contDeriv_T : ContinuousOn (Function.uncurry (dTime T)) (Ioo 0 τmax ×ˢ Icc (-R) R) ∧
    ContinuousOn (fun p : ℝ × ℝ => derivWithin (T p.1) (Icc (-R) R) p.2)
      (Ioo 0 τmax ×ˢ Icc (-R) R) ∧
    ContinuousOn (fun p : ℝ × ℝ => derivWithin (derivWithin (T p.1) (Icc (-R) R)) (Icc (-R) R) p.2)
      (Ioo 0 τmax ×ˢ Icc (-R) R)
  /-- the fuel equation in the open interval -/
  pde_F : ∀ τ ∈ Ioo 0 τmax, ∀ X ∈ Ioo (-R) R,
    dTime F τ X = ν * dSpace2 F τ X - F τ X * g (T τ X)
  /-- the temperature equation in the open interval -/
  pde_T : ∀ τ ∈ Ioo 0 τmax, ∀ X ∈ Ioo (-R) R,
    dTime T τ X = dSpace2 T τ X + F τ X * g (T τ X)
  /-- homogeneous Neumann conditions -/
  neumann_F : ∀ τ ∈ Ioo 0 τmax,
    derivWithin (F τ) (Icc (-R) R) (-R) = 0 ∧ derivWithin (F τ) (Icc (-R) R) R = 0
  neumann_T : ∀ τ ∈ Ioo 0 τmax,
    derivWithin (T τ) (Icc (-R) R) (-R) = 0 ∧ derivWithin (T τ) (Icc (-R) R) R = 0

/-! ### The reflection map -/

/-- The reflection map `[-3R, 3R] → [-R, R]`. It is the identity on `[-R, R]`, the
reflection `X ↦ 2R - X` in `X = R` for `X ≥ R`, and the reflection `X ↦ -2R - X` in
`X = -R` for `X ≤ -R`. -/
noncomputable def refl (R X : ℝ) : ℝ := max (-(2 * R) - X) (min X (2 * R - X))

/-- The derivative of `refl R`, away from the corners: `1` on `[-R, R]` and `-1` outside. -/
noncomputable def reflSign (R X : ℝ) : ℝ := if X < -R then -1 else if X ≤ R then 1 else -1

lemma refl_of_mem {R X : ℝ} (h : X ∈ Icc (-R) R) : refl R X = X := by
  unfold refl
  rw [min_eq_left (by linarith [h.2]), max_eq_right (by linarith [h.1])]

lemma refl_of_ge {R X : ℝ} (hR : 0 ≤ R) (h : R ≤ X) : refl R X = 2 * R - X := by
  unfold refl
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma refl_of_le {R X : ℝ} (hR : 0 ≤ R) (h : X ≤ -R) : refl R X = -(2 * R) - X := by
  unfold refl
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]

lemma refl_mem {R X : ℝ} (hR : 0 ≤ R) (h : X ∈ Icc (-(3 * R)) (3 * R)) :
    refl R X ∈ Icc (-R) R := by
  rcases le_or_gt X (-R) with h1 | h1
  · rw [refl_of_le hR h1]; constructor <;> linarith [h.1]
  · rcases le_or_gt X R with h2 | h2
    · rw [refl_of_mem ⟨h1.le, h2⟩]; exact ⟨h1.le, h2⟩
    · rw [refl_of_ge hR h2.le]; constructor <;> linarith [h.2]

lemma refl_refl {R X : ℝ} (hR : 0 ≤ R) (h : X ∈ Icc (-(3 * R)) (3 * R)) :
    refl R (refl R X) = refl R X :=
  refl_of_mem (refl_mem hR h)

lemma continuous_refl (R : ℝ) : Continuous (refl R) := by
  unfold refl
  exact (continuous_const.sub continuous_id).max
    (continuous_id.min (continuous_const.sub continuous_id))

lemma reflSign_of_mem {R X : ℝ} (h : X ∈ Icc (-R) R) : reflSign R X = 1 := by
  unfold reflSign
  split_ifs with h1 h2
  · exact absurd h1 (not_lt.mpr h.1)
  · rfl
  · exact absurd h.2 h2

lemma reflSign_of_gt {R X : ℝ} (h : R < X) : reflSign R X = -1 := by
  unfold reflSign
  split_ifs with h1 h2
  · rfl
  · exact absurd h2 (not_le.mpr h)
  · rfl

lemma reflSign_of_lt {R X : ℝ} (h : X < -R) : reflSign R X = -1 := by
  unfold reflSign
  simp [h]

/-! ### Derivatives of the reflected functions -/

/-- A two-sided derivative from matching one-sided derivatives. -/
lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ} (hl : HasDerivWithinAt f f' (Iic x) x)
    (hr : HasDerivWithinAt f f' (Ici x) x) : HasDerivAt f f' x := by
  have := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

section Reflection

variable {R : ℝ} {v v' : ℝ → ℝ}

/-- Interior points: the within-derivative on `[-R, R]` is a derivative. -/
lemma hasDerivAt_of_Icc_interior
    (hv : ∀ y ∈ Icc (-R) R, HasDerivWithinAt v (v' y) (Icc (-R) R) y) {y : ℝ}
    (hy : y ∈ Ioo (-R) R) : HasDerivAt v (v' y) y :=
  (hv y ⟨hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2)

/-- The reflection `y ↦ v(c - y)` of `v` has derivative `-v'(c - X)` at interior points. -/
lemma hasDerivAt_reflected
    (hv : ∀ y ∈ Icc (-R) R, HasDerivWithinAt v (v' y) (Icc (-R) R) y) {c X : ℝ}
    (hX : c - X ∈ Ioo (-R) R) : HasDerivAt (fun y => v (c - y)) (-v' (c - X)) X := by
  have h2 : HasDerivAt (fun y : ℝ => c - y) (-1) X := (hasDerivAt_id' X).const_sub c
  have h : HasDerivAt (fun y => v (c - y)) (v' (c - X) * -1) X :=
    (hasDerivAt_of_Icc_interior hv hX).comp X h2
  exact h.congr_deriv (by ring)

/-- The one-sided derivative at the right end `X = R` from the left. -/
lemma hasDerivWithinAt_Iic_right (hR : 0 < R)
    (hv : ∀ y ∈ Icc (-R) R, HasDerivWithinAt v (v' y) (Icc (-R) R) y) :
    HasDerivWithinAt v (v' R) (Iic R) R := by
  have h := hv R ⟨by linarith, le_rfl⟩
  rw [← Ici_inter_Iic, inter_comm] at h
  exact (hasDerivWithinAt_inter (Ici_mem_nhds (by linarith : -R < R))).mp h

/-- The one-sided derivative at the left end `X = -R` from the right. -/
lemma hasDerivWithinAt_Ici_left (hR : 0 < R)
    (hv : ∀ y ∈ Icc (-R) R, HasDerivWithinAt v (v' y) (Icc (-R) R) y) :
    HasDerivWithinAt v (v' (-R)) (Ici (-R)) (-R) := by
  have h := hv (-R) ⟨le_rfl, by linarith⟩
  rw [← Ici_inter_Iic] at h
  exact (hasDerivWithinAt_inter (Iic_mem_nhds (by linarith : -R < R))).mp h

/-- The reflection `y ↦ v(2R - y)` has one-sided derivative `-v'(R)` at `R` from the right. -/
lemma hasDerivWithinAt_Ici_reflR (hR : 0 < R)
    (hv : ∀ y ∈ Icc (-R) R, HasDerivWithinAt v (v' y) (Icc (-R) R) y) :
    HasDerivWithinAt (fun y => v (2 * R - y)) (-v' R) (Ici R) R := by
  have hp : 2 * R - R = R := by ring
  have h1 : HasDerivWithinAt v (v' R) (Icc (-R) R) (2 * R - R) := by
    rw [hp]; exact hv R ⟨by linarith, le_rfl⟩
  have h2 : HasDerivWithinAt (fun y => 2 * R - y) (-1) (Icc R (3 * R)) R :=
    ((hasDerivAt_id' R).const_sub (2 * R)).hasDerivWithinAt
  have hmaps : MapsTo (fun y => 2 * R - y) (Icc R (3 * R)) (Icc (-R) R) := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h3 := h1.comp R h2 hmaps
  rw [← Ici_inter_Iic] at h3
  have h4 : HasDerivWithinAt (fun y => v (2 * R - y)) (v' R * -1) (Ici R) R :=
    (hasDerivWithinAt_inter (Iic_mem_nhds (by linarith : R < 3 * R))).mp h3
  exact h4.congr_deriv (by ring)

/-- The reflection `y ↦ v(-2R - y)` has one-sided derivative `-v'(-R)` at `-R` from the
left. -/
lemma hasDerivWithinAt_Iic_reflL (hR : 0 < R)
    (hv : ∀ y ∈ Icc (-R) R, HasDerivWithinAt v (v' y) (Icc (-R) R) y) :
    HasDerivWithinAt (fun y => v (-(2 * R) - y)) (-v' (-R)) (Iic (-R)) (-R) := by
  have hp : -(2 * R) - -R = -R := by ring
  have h1 : HasDerivWithinAt v (v' (-R)) (Icc (-R) R) (-(2 * R) - -R) := by
    rw [hp]; exact hv (-R) ⟨le_rfl, by linarith⟩
  have h2 : HasDerivWithinAt (fun y => -(2 * R) - y) (-1) (Icc (-(3 * R)) (-R)) (-R) :=
    ((hasDerivAt_id' (-R)).const_sub (-(2 * R))).hasDerivWithinAt
  have hmaps : MapsTo (fun y => -(2 * R) - y) (Icc (-(3 * R)) (-R)) (Icc (-R) R) := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h3 := h1.comp (-R) h2 hmaps
  rw [← Ici_inter_Iic, inter_comm] at h3
  have h4 : HasDerivWithinAt (fun y => v (-(2 * R) - y)) (v' (-R) * -1) (Iic (-R)) (-R) :=
    (hasDerivWithinAt_inter (Ici_mem_nhds (by linarith : -(3 * R) < -R))).mp h3
  exact h4.congr_deriv (by ring)

/-- **Even reflection.** If `v` has within-derivative `v'` on `[-R, R]` and `v'(±R) = 0`, then
`v ∘ refl R` is differentiable on `(-3R, 3R)` with derivative `reflSign · v' ∘ refl`. -/
theorem hasDerivAt_even_refl (hR : 0 < R)
    (hv : ∀ y ∈ Icc (-R) R, HasDerivWithinAt v (v' y) (Icc (-R) R) y)
    (hL : v' (-R) = 0) (hRR : v' R = 0) {X : ℝ} (hX : X ∈ Ioo (-(3 * R)) (3 * R)) :
    HasDerivAt (fun y => v (refl R y)) (reflSign R X * v' (refl R X)) X := by
  obtain ⟨hX1, hX2⟩ := hX
  have hR0 : 0 ≤ R := hR.le
  rcases lt_trichotomy X (-R) with hXL | hXL | hXL
  · -- `X < -R`
    have hd := hasDerivAt_reflected hv (c := -(2 * R)) (X := X) ⟨by linarith, by linarith⟩
    have heq : (fun y => v (refl R y)) =ᶠ[𝓝 X] fun y => v (-(2 * R) - y) := by
      filter_upwards [Iio_mem_nhds hXL] with y hy
      rw [refl_of_le hR0 hy.le]
    rw [reflSign_of_lt hXL, refl_of_le hR0 hXL.le]
    convert hd.congr_of_eventuallyEq heq using 1
    ring
  · -- `X = -R`
    rw [hXL, reflSign_of_mem ⟨le_rfl, by linarith⟩, refl_of_mem ⟨le_rfl, by linarith⟩, one_mul]
    apply hasDerivAt_of_Iic_Ici
    · have h := hasDerivWithinAt_Iic_reflL hR hv
      rw [hL, neg_zero] at h
      rw [hL]
      exact h.congr_of_mem (fun y hy => by rw [refl_of_le hR0 hy]) (Set.mem_Iic.mpr le_rfl)
    · have h := hasDerivWithinAt_Ici_left hR hv
      refine h.congr_of_eventuallyEq ?_ (by rw [refl_of_mem ⟨le_rfl, by linarith⟩])
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : -R < R))] with y hy1 hy2
      rw [refl_of_mem ⟨hy1, hy2.le⟩]
  · rcases lt_trichotomy X R with hXR | hXR | hXR
    · -- interior
      have hd := hasDerivAt_of_Icc_interior hv ⟨hXL, hXR⟩
      have heq : (fun y => v (refl R y)) =ᶠ[𝓝 X] v := by
        filter_upwards [Ioo_mem_nhds hXL hXR] with y hy
        rw [refl_of_mem ⟨hy.1.le, hy.2.le⟩]
      rw [reflSign_of_mem ⟨hXL.le, hXR.le⟩, refl_of_mem ⟨hXL.le, hXR.le⟩, one_mul]
      exact hd.congr_of_eventuallyEq heq
    · -- `X = R`
      rw [hXR, reflSign_of_mem ⟨by linarith, le_rfl⟩, refl_of_mem ⟨by linarith, le_rfl⟩, one_mul]
      apply hasDerivAt_of_Iic_Ici
      · have h := hasDerivWithinAt_Iic_right hR hv
        refine h.congr_of_eventuallyEq ?_ (by rw [refl_of_mem ⟨by linarith, le_rfl⟩])
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : -R < R))] with y hy1 hy2
        rw [refl_of_mem ⟨hy2.le, hy1⟩]
      · have h := hasDerivWithinAt_Ici_reflR hR hv
        rw [hRR, neg_zero] at h
        rw [hRR]
        exact h.congr_of_mem (fun y hy => by rw [refl_of_ge hR0 hy]) (Set.mem_Ici.mpr le_rfl)
    · -- `X > R`
      have hd := hasDerivAt_reflected hv (c := 2 * R) (X := X) ⟨by linarith, by linarith⟩
      have heq : (fun y => v (refl R y)) =ᶠ[𝓝 X] fun y => v (2 * R - y) := by
        filter_upwards [Ioi_mem_nhds hXR] with y hy
        rw [refl_of_ge hR0 hy.le]
      rw [reflSign_of_gt hXR, refl_of_ge hR0 hXR.le]
      convert hd.congr_of_eventuallyEq heq using 1
      ring

/-- **Odd reflection.** If `v` has within-derivative `v'` on `[-R, R]` and `v(±R) = 0`, then
`reflSign · v ∘ refl R` is differentiable on `(-3R, 3R)` with derivative `v' ∘ refl`. -/
theorem hasDerivAt_odd_refl (hR : 0 < R)
    (hv : ∀ y ∈ Icc (-R) R, HasDerivWithinAt v (v' y) (Icc (-R) R) y)
    (hL : v (-R) = 0) (hRR : v R = 0) {X : ℝ} (hX : X ∈ Ioo (-(3 * R)) (3 * R)) :
    HasDerivAt (fun y => reflSign R y * v (refl R y)) (v' (refl R X)) X := by
  obtain ⟨hX1, hX2⟩ := hX
  have hR0 : 0 ≤ R := hR.le
  rcases lt_trichotomy X (-R) with hXL | hXL | hXL
  · -- `X < -R`
    have hd := (hasDerivAt_reflected hv (c := -(2 * R)) (X := X)
      ⟨by linarith, by linarith⟩).fun_neg
    have heq : (fun y => reflSign R y * v (refl R y)) =ᶠ[𝓝 X]
        fun y => -v (-(2 * R) - y) := by
      filter_upwards [Iio_mem_nhds hXL] with y hy
      rw [reflSign_of_lt hy, refl_of_le hR0 hy.le]
      ring
    rw [refl_of_le hR0 hXL.le]
    convert hd.congr_of_eventuallyEq heq using 1
    ring
  · -- `X = -R`
    rw [hXL, refl_of_mem ⟨le_rfl, by linarith⟩]
    apply hasDerivAt_of_Iic_Ici
    · have h := (hasDerivWithinAt_Iic_reflL hR hv).fun_neg
      rw [neg_neg] at h
      refine h.congr_of_mem (fun y hy => ?_) (Set.mem_Iic.mpr le_rfl)
      rcases (Set.mem_Iic.mp hy).lt_or_eq with h1 | h1
      · rw [reflSign_of_lt h1, refl_of_le hR0 h1.le]; ring
      · rw [h1, reflSign_of_mem ⟨le_rfl, by linarith⟩, refl_of_mem ⟨le_rfl, by linarith⟩,
          show -(2 * R) - -R = -R by ring, hL]
        ring
    · have h := hasDerivWithinAt_Ici_left hR hv
      refine h.congr_of_eventuallyEq ?_ (by
        rw [reflSign_of_mem ⟨le_rfl, by linarith⟩, refl_of_mem ⟨le_rfl, by linarith⟩, one_mul])
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : -R < R))] with y hy1 hy2
      rw [reflSign_of_mem ⟨hy1, hy2.le⟩, refl_of_mem ⟨hy1, hy2.le⟩, one_mul]
  · rcases lt_trichotomy X R with hXR | hXR | hXR
    · -- interior
      have hd := hasDerivAt_of_Icc_interior hv ⟨hXL, hXR⟩
      have heq : (fun y => reflSign R y * v (refl R y)) =ᶠ[𝓝 X] v := by
        filter_upwards [Ioo_mem_nhds hXL hXR] with y hy
        rw [reflSign_of_mem ⟨hy.1.le, hy.2.le⟩, refl_of_mem ⟨hy.1.le, hy.2.le⟩, one_mul]
      rw [refl_of_mem ⟨hXL.le, hXR.le⟩]
      exact hd.congr_of_eventuallyEq heq
    · -- `X = R`
      rw [hXR, refl_of_mem ⟨by linarith, le_rfl⟩]
      apply hasDerivAt_of_Iic_Ici
      · have h := hasDerivWithinAt_Iic_right hR hv
        refine h.congr_of_eventuallyEq ?_ (by
          rw [reflSign_of_mem ⟨by linarith, le_rfl⟩, refl_of_mem ⟨by linarith, le_rfl⟩, one_mul])
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : -R < R))] with y hy1 hy2
        rw [reflSign_of_mem ⟨hy2.le, hy1⟩, refl_of_mem ⟨hy2.le, hy1⟩, one_mul]
      · have h := (hasDerivWithinAt_Ici_reflR hR hv).fun_neg
        rw [neg_neg] at h
        refine h.congr_of_mem (fun y hy => ?_) (Set.mem_Ici.mpr le_rfl)
        rcases (Set.mem_Ici.mp hy).lt_or_eq with h1 | h1
        · rw [reflSign_of_gt h1, refl_of_ge hR0 h1.le]; ring
        · rw [← h1, reflSign_of_mem ⟨by linarith, le_rfl⟩, refl_of_mem ⟨by linarith, le_rfl⟩,
            show 2 * R - R = R by ring, hRR]
          ring
    · -- `X > R`
      have hd := (hasDerivAt_reflected hv (c := 2 * R) (X := X)
        ⟨by linarith, by linarith⟩).fun_neg
      have heq : (fun y => reflSign R y * v (refl R y)) =ᶠ[𝓝 X] fun y => -v (2 * R - y) := by
        filter_upwards [Ioi_mem_nhds hXR] with y hy
        rw [reflSign_of_gt hy, refl_of_ge hR0 hy.le]
        ring
      rw [refl_of_ge hR0 hXR.le]
      convert hd.congr_of_eventuallyEq heq using 1
      ring

end Reflection

/-- **Reflection of a `C²` function with homogeneous Neumann data.** If `u` is `C²` on
`[-R, R]` with `u'(±R) = 0`, then `u ∘ refl R` is twice differentiable on `(-3R, 3R)`. Its
second derivative at `X` is the second derivative of `u` at `refl R X` (the one-sided one if
`refl R X = ±R`). -/
theorem reflect_C2 {R : ℝ} {u : ℝ → ℝ} (hR : 0 < R) (hu : ContDiffOn ℝ 2 u (Icc (-R) R))
    (hL : derivWithin u (Icc (-R) R) (-R) = 0) (hRR : derivWithin u (Icc (-R) R) R = 0)
    {X : ℝ} (hX : X ∈ Ioo (-(3 * R)) (3 * R)) :
    (∀ᶠ y in 𝓝 X, DifferentiableAt ℝ (fun y => u (refl R y)) y) ∧
      DifferentiableAt ℝ (deriv (fun y => u (refl R y))) X ∧
      deriv (deriv (fun y => u (refl R y))) X =
        derivWithin (derivWithin u (Icc (-R) R)) (Icc (-R) R) (refl R X) := by
  have hI : UniqueDiffOn ℝ (Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
  have hu1 : ContDiffOn ℝ 1 (derivWithin u (Icc (-R) R)) (Icc (-R) R) :=
    hu.derivWithin hI (by norm_num)
  have hv : ∀ y ∈ Icc (-R) R,
      HasDerivWithinAt u (derivWithin u (Icc (-R) R) y) (Icc (-R) R) y := fun y hy =>
    ((hu.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hv1 : ∀ y ∈ Icc (-R) R, HasDerivWithinAt (derivWithin u (Icc (-R) R))
      (derivWithin (derivWithin u (Icc (-R) R)) (Icc (-R) R) y) (Icc (-R) R) y := fun y hy =>
    ((hu1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hopen : ∀ᶠ y in 𝓝 X, y ∈ Ioo (-(3 * R)) (3 * R) := Ioo_mem_nhds hX.1 hX.2
  have hd1 : ∀ y ∈ Ioo (-(3 * R)) (3 * R), HasDerivAt (fun y => u (refl R y))
      (reflSign R y * derivWithin u (Icc (-R) R) (refl R y)) y :=
    fun y hy => hasDerivAt_even_refl hR hv hL hRR hy
  have hd2 := hasDerivAt_odd_refl hR hv1 hL hRR hX
  have hev : deriv (fun y => u (refl R y)) =ᶠ[𝓝 X]
      fun y => reflSign R y * derivWithin u (Icc (-R) R) (refl R y) := by
    filter_upwards [hopen] with y hy
    exact (hd1 y hy).deriv
  refine ⟨hopen.mono fun y hy => (hd1 y hy).differentiableAt, ?_, ?_⟩
  · exact hd2.differentiableAt.congr_of_eventuallyEq hev
  · rw [hev.deriv_eq]; exact hd2.deriv

/-! ### The equations up to the boundary -/

/-- In the open interval the one-sided second derivative is the usual one. -/
lemma derivWithin2_eq_of_mem_Ioo {f : ℝ → ℝ} {R X : ℝ} (hX : X ∈ Ioo (-R) R) :
    derivWithin (derivWithin f (Icc (-R) R)) (Icc (-R) R) X = deriv (deriv f) X := by
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hX.1 hX.2)]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hX.1 hX.2] with y hy
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)

section NeumannSolution

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {R τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- Continuity of the one-sided second derivative of a `C²` function on `[-R, R]`. -/
lemma continuousOn_derivWithin2 {u : ℝ → ℝ} (hR : 0 < R) (hu : ContDiffOn ℝ 2 u (Icc (-R) R)) :
    ContinuousOn (derivWithin (derivWithin u (Icc (-R) R)) (Icc (-R) R)) (Icc (-R) R) := by
  have hI : UniqueDiffOn ℝ (Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
  have hu1 : ContDiffOn ℝ 1 (derivWithin u (Icc (-R) R)) (Icc (-R) R) :=
    hu.derivWithin hI (by norm_num)
  exact (hu1.derivWithin hI (by norm_num) : ContDiffOn ℝ 0 _ _).continuousOn

/-- **The fuel equation holds up to the boundary**, with one-sided spatial derivatives. -/
theorem IsNeumannSolution.pde_F_Icc (hsol : IsNeumannSolution ν g F₀ T₀ R τmax F T)
    (hg : Continuous g) :
    ∀ τ ∈ Ioo 0 τmax, ∀ X ∈ Icc (-R) R, dTime F τ X =
      ν * derivWithin (derivWithin (F τ) (Icc (-R) R)) (Icc (-R) R) X - F τ X * g (T τ X) := by
  intro τ hτ
  have hR := hsol.pos_R
  have hu2 := continuousOn_derivWithin2 hR (hsol.contDiffSpace_F τ hτ)
  have hF := (hsol.contDiffSpace_F τ hτ).continuousOn
  have hT := (hsol.contDiffSpace_T τ hτ).continuousOn
  have hdt : ContinuousOn (fun X => dTime F τ X) (Icc (-R) R) :=
    hsol.contDeriv_F.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun X hX => ⟨hτ, hX⟩)
  refine Set.EqOn.of_subset_closure (s := Ioo (-R) R) ?_ hdt
    ((continuousOn_const.mul hu2).sub (hF.mul (hg.comp_continuousOn hT)))
    Ioo_subset_Icc_self (by rw [closure_Ioo (by linarith)])
  intro X hX
  simp only
  rw [hsol.pde_F τ hτ X hX, derivWithin2_eq_of_mem_Ioo hX, dSpace2]

/-- **The temperature equation holds up to the boundary**, with one-sided spatial
derivatives. -/
theorem IsNeumannSolution.pde_T_Icc (hsol : IsNeumannSolution ν g F₀ T₀ R τmax F T)
    (hg : Continuous g) :
    ∀ τ ∈ Ioo 0 τmax, ∀ X ∈ Icc (-R) R, dTime T τ X =
      derivWithin (derivWithin (T τ) (Icc (-R) R)) (Icc (-R) R) X + F τ X * g (T τ X) := by
  intro τ hτ
  have hR := hsol.pos_R
  have hu2 := continuousOn_derivWithin2 hR (hsol.contDiffSpace_T τ hτ)
  have hF := (hsol.contDiffSpace_F τ hτ).continuousOn
  have hT := (hsol.contDiffSpace_T τ hτ).continuousOn
  have hdt : ContinuousOn (fun X => dTime T τ X) (Icc (-R) R) :=
    hsol.contDeriv_T.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun X hX => ⟨hτ, hX⟩)
  refine Set.EqOn.of_subset_closure (s := Ioo (-R) R) ?_ hdt
    (hu2.add (hF.mul (hg.comp_continuousOn hT)))
    Ioo_subset_Icc_self (by rw [closure_Ioo (by linarith)])
  intro X hX
  simp only
  rw [hsol.pde_T τ hτ X hX, derivWithin2_eq_of_mem_Ioo hX, dSpace2]

end NeumannSolution

end ThermoBlowup
