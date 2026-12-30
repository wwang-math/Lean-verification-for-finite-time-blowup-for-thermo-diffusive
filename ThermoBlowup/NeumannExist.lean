/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Existence for the Neumann problem and its blowup alternative

For data supported in `[-r, r]` with `r < R`, the Neumann problem on `(-R, R)` has a classical
solution on a maximal interval `[0, τ_R)`, and if `τ_R < ∞` its temperature is unbounded above
(`neumann_exists`). This discharges the blowup-alternative hypothesis of `neumann_intervals`
(`neumann_intervals_exist`, `intervals_of_theoremA_exist`).

The construction is by reflection. The data are folded into `4R`-periodic data on the line that
are symmetric about `±R` (`foldR`, `C1Data.fold`). The maximal solution on the line inherits the
two symmetries by uniqueness (`IsClassicalSolution.reflect`), so its restriction to `[-R, R]`
satisfies the Neumann conditions (`IsClassicalSolution.neumann`). The blowup alternative on the
line, together with `0 ≤ F ≤ max F₀` and `T ≥ 0`, makes the temperature unbounded above, and by
periodicity it is unbounded on `[-R, R]`.
-/
import ThermoBlowup.Maximal
import ThermoBlowup.NeumannIntervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-! ### Reflections of classical solutions -/

/-- `∂ₓ` of a reflected function. -/
lemma dSpace_reflect (u : ℝ → ℝ → ℝ) (c τ x : ℝ) :
    dSpace (fun t x => u t (c - x)) τ x = -dSpace u τ (c - x) := by
  unfold dSpace
  exact deriv_comp_const_sub (u τ) c x

/-- `∂ₓₓ` of a reflected function. -/
lemma dSpace2_reflect (u : ℝ → ℝ → ℝ) (c τ x : ℝ) :
    dSpace2 (fun t x => u t (c - x)) τ x = dSpace2 u τ (c - x) := by
  unfold dSpace2
  have e : deriv (fun x => u τ (c - x)) = fun x => -deriv (u τ) (c - x) :=
    funext fun y => deriv_comp_const_sub (u τ) c y
  rw [e, deriv.fun_neg, deriv_comp_const_sub (deriv (u τ)) c x, neg_neg]

/-- **Reflection** `X ↦ c - X` of a classical solution. -/
theorem IsClassicalSolution.reflect (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (c : ℝ) :
    IsClassicalSolution ν g (fun x => F₀ (c - x)) (fun x => T₀ (c - x)) τmax
      (fun t x => F t (c - x)) (fun t x => T t (c - x)) := by
  have hm : Continuous fun p : ℝ × ℝ => ((p.1, c - p.2) : ℝ × ℝ) := by fun_prop
  have comp : ∀ (s : Set ℝ) (D : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry D) (s ×ˢ univ) →
      ContinuousOn (Function.uncurry fun t x => D t (c - x)) (s ×ˢ univ) := by
    intro s D hD
    have e : (Function.uncurry fun t x => D t (c - x)) =
        Function.uncurry D ∘ fun p : ℝ × ℝ => ((p.1, c - p.2) : ℝ × ℝ) := rfl
    rw [e]
    exact hD.comp hm.continuousOn fun p hp => ⟨hp.1, mem_univ _⟩
  have neg : ∀ (s : Set ℝ) (D : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry D) (s ×ˢ univ) →
      ContinuousOn (Function.uncurry fun t x => -D t (c - x)) (s ×ˢ univ) := by
    intro s D hD
    have e : (Function.uncurry fun t x => -D t (c - x)) =
        fun p => -(Function.uncurry fun t x => D t (c - x)) p := rfl
    rw [e]
    exact (comp s D hD).neg
  have eS : ∀ u : ℝ → ℝ → ℝ, dSpace (fun t x => u t (c - x)) = fun t x => -dSpace u t (c - x) :=
    fun u => funext fun t => funext fun x => dSpace_reflect u c t x
  have eS2 : ∀ u : ℝ → ℝ → ℝ,
      dSpace2 (fun t x => u t (c - x)) = fun t x => dSpace2 u t (c - x) :=
    fun u => funext fun t => funext fun x => dSpace2_reflect u c t x
  have hrefl : ContDiff ℝ 2 fun x : ℝ => c - x := contDiff_const.sub contDiff_id
  refine
    { pos_time := hsol.pos_time
      initial_F := fun X => hsol.initial_F (c - X)
      initial_T := fun X => hsol.initial_T (c - X)
      cont_F := comp _ F hsol.cont_F
      cont_T := comp _ T hsol.cont_T
      diffTime_F := fun τ hτ X => hsol.diffTime_F τ hτ (c - X)
      diffTime_T := fun τ hτ X => hsol.diffTime_T τ hτ (c - X)
      contDiffSpace_F := fun τ hτ => (hsol.contDiffSpace_F τ hτ).comp hrefl
      contDiffSpace_T := fun τ hτ => (hsol.contDiffSpace_T τ hτ).comp hrefl
      contDeriv_F := ⟨comp _ (dTime F) hsol.contDeriv_F.1,
        by rw [eS]; exact neg _ _ hsol.contDeriv_F.2.1,
        by rw [eS2]; exact comp _ _ hsol.contDeriv_F.2.2⟩
      contDeriv_T := ⟨comp _ (dTime T) hsol.contDeriv_T.1,
        by rw [eS]; exact neg _ _ hsol.contDeriv_T.2.1,
        by rw [eS2]; exact comp _ _ hsol.contDeriv_T.2.2⟩
      pde_F := fun τ hτ X => by
        have h := hsol.pde_F τ hτ (c - X)
        rw [← dSpace2_reflect F c τ X] at h
        exact h
      pde_T := fun τ hτ X => by
        have h := hsol.pde_T τ hτ (c - X)
        rw [← dSpace2_reflect T c τ X] at h
        exact h
      bounded := fun τ' hτ' => by
        obtain ⟨M, hM⟩ := hsol.bounded τ' hτ'
        exact ⟨M, fun τ hτ X => hM τ hτ (c - X)⟩ }

/-- Changing the data to pointwise equal data. -/
lemma IsClassicalSolution.congr_data (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    {F₀' T₀' : ℝ → ℝ} (hF : ∀ X, F₀ X = F₀' X) (hT : ∀ X, T₀ X = T₀' X) :
    IsClassicalSolution ν g F₀' T₀' τmax F T :=
  { hsol with
    initial_F := fun X => (hsol.initial_F X).trans (hF X)
    initial_T := fun X => (hsol.initial_T X).trans (hT X) }

/-- Weakening the constants of `C1Data`. -/
lemma C1Data.mono {M₀ M₁ M₀' M₁' : ℝ} {φ φ' : ℝ → ℝ} (h : C1Data M₀ M₁ φ φ')
    (h0 : M₀ ≤ M₀') (h1 : M₁ ≤ M₁') : C1Data M₀' M₁' φ φ' :=
  ⟨h.cont, h.deriv, h.cont', fun y => le_trans (h.bdd y) h0, fun y => le_trans (h.bdd' y) h1⟩

/-! ### The fold of `ℝ` onto `[-R, R]` -/

/-- The triangle wave of period `4R` that is the identity on `[-R, R]` and symmetric about
`±R`. -/
noncomputable def foldR (R X : ℝ) : ℝ := 2 * R / π * arcsin (sin (π / (2 * R) * X))

/-- Its derivative away from the folding points. -/
noncomputable def foldD (R X : ℝ) : ℝ :=
  cos (π / (2 * R) * X) / √(1 - sin (π / (2 * R) * X) ^ 2)

lemma continuous_foldR (R : ℝ) : Continuous (foldR R) := by
  unfold foldR
  exact continuous_const.mul
    (continuous_arcsin.comp (continuous_sin.comp (continuous_const.mul continuous_id)))

lemma foldR_of_mem {R X : ℝ} (hR : 0 < R) (hX : X ∈ Icc (-R) R) : foldR R X = X := by
  have hR' : R ≠ 0 := hR.ne'
  have e : π / (2 * R) * X = π / 2 * (X / R) := by field_simp
  have h1 : -1 ≤ X / R := by rw [le_div_iff₀ hR]; linarith [hX.1]
  have h2 : X / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith [hX.2]
  unfold foldR
  rw [arcsin_sin (by rw [e]; nlinarith [pi_pos]) (by rw [e]; nlinarith [pi_pos])]
  field_simp

lemma abs_foldR_le {R : ℝ} (hR : 0 < R) (X : ℝ) : |foldR R X| ≤ R := by
  unfold foldR
  have hc : 0 < 2 * R / π := by positivity
  rw [abs_mul, abs_of_pos hc]
  have ha : |arcsin (sin (π / (2 * R) * X))| ≤ π / 2 :=
    abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
  calc 2 * R / π * |arcsin (sin (π / (2 * R) * X))| ≤ 2 * R / π * (π / 2) :=
        mul_le_mul_of_nonneg_left ha hc.le
    _ = R := by field_simp

lemma foldR_two_sub {R : ℝ} (hR : 0 < R) (X : ℝ) : foldR R (2 * R - X) = foldR R X := by
  have hR' : R ≠ 0 := hR.ne'
  have e : π / (2 * R) * (2 * R - X) = π - π / (2 * R) * X := by field_simp
  unfold foldR
  rw [e, sin_pi_sub]

lemma foldR_neg_two_sub {R : ℝ} (hR : 0 < R) (X : ℝ) : foldR R (-2 * R - X) = foldR R X := by
  have hR' : R ≠ 0 := hR.ne'
  have e : π / (2 * R) * (-2 * R - X) = -(π / (2 * R) * X + π) := by field_simp; ring
  unfold foldR
  rw [e, sin_neg, sin_add_pi, neg_neg]

/-- At the folding points the fold is `±R`. -/
lemma foldR_of_sin_eq {R X : ℝ} (hR : 0 < R) :
    (sin (π / (2 * R) * X) = 1 → foldR R X = R) ∧ (sin (π / (2 * R) * X) = -1 → foldR R X = -R) := by
  have hpi : π ≠ 0 := pi_pos.ne'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold foldR; rw [h, arcsin_one]; field_simp
  · unfold foldR; rw [h, arcsin_neg_one]; field_simp

lemma abs_foldD_le (R X : ℝ) : |foldD R X| ≤ 1 := by
  unfold foldD
  rw [← cos_sq', sqrt_sq_eq_abs, abs_div, abs_abs]
  exact div_self_le_one _

lemma sqrt_one_sub_sin_sq_pos {y : ℝ} (h1 : sin y ≠ -1) (h2 : sin y ≠ 1) :
    0 < √(1 - sin y ^ 2) := by
  have hb := abs_le.mp (abs_sin_le_one y)
  have hlt1 : sin y < 1 := lt_of_le_of_ne hb.2 h2
  have hlt2 : -1 < sin y := lt_of_le_of_ne hb.1 (Ne.symm h1)
  exact sqrt_pos.mpr (by nlinarith)

lemma hasDerivAt_foldR {R X : ℝ} (hR : 0 < R) (h1 : sin (π / (2 * R) * X) ≠ -1)
    (h2 : sin (π / (2 * R) * X) ≠ 1) : HasDerivAt (foldR R) (foldD R X) X := by
  have hR' : R ≠ 0 := hR.ne'
  have hpi : π ≠ 0 := pi_pos.ne'
  have hlin : HasDerivAt (fun y => π / (2 * R) * y) (π / (2 * R)) X := by
    simpa using (hasDerivAt_id X).const_mul (π / (2 * R))
  have hs : HasDerivAt (fun y => arcsin (sin (π / (2 * R) * y)))
      (1 / √(1 - sin (π / (2 * R) * X) ^ 2) * (cos (π / (2 * R) * X) * (π / (2 * R)))) X :=
    (hasDerivAt_arcsin h1 h2).comp (h := fun y => sin (π / (2 * R) * y)) X hlin.sin
  have h : HasDerivAt (foldR R) (2 * R / π *
      (1 / √(1 - sin (π / (2 * R) * X) ^ 2) * (cos (π / (2 * R) * X) * (π / (2 * R))))) X :=
    hs.const_mul (2 * R / π)
  refine h.congr_deriv ?_
  have hk : 2 * R / π * (π / (2 * R)) = 1 := by field_simp
  unfold foldD
  calc 2 * R / π * (1 / √(1 - sin (π / (2 * R) * X) ^ 2) * (cos (π / (2 * R) * X) * (π / (2 * R))))
      = (2 * R / π * (π / (2 * R))) *
          (cos (π / (2 * R) * X) / √(1 - sin (π / (2 * R) * X) ^ 2)) := by ring
    _ = cos (π / (2 * R) * X) / √(1 - sin (π / (2 * R) * X) ^ 2) := by rw [hk, one_mul]

lemma continuousAt_foldD {R X : ℝ} (h1 : sin (π / (2 * R) * X) ≠ -1)
    (h2 : sin (π / (2 * R) * X) ≠ 1) : ContinuousAt (foldD R) X := by
  have hl : Continuous fun y : ℝ => π / (2 * R) * y := continuous_const.mul continuous_id
  have hc : Continuous fun y : ℝ => cos (π / (2 * R) * y) := continuous_cos.comp hl
  have hs : Continuous fun y : ℝ => √(1 - sin (π / (2 * R) * y) ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub ((continuous_sin.comp hl).pow 2))
  exact hc.continuousAt.div hs.continuousAt (sqrt_one_sub_sin_sq_pos h1 h2).ne'

/-- **Folded data.** Data supported in `[-r, r]` with `r < R`, composed with the fold, are `C¹`
data with the same bounds. -/
theorem C1Data.fold {M₀ M₁ R r : ℝ} {u u' : ℝ → ℝ} (hu : C1Data M₀ M₁ u u') (hR : 0 < R)
    (hrR : r < R) (hsupp : ∀ y, r < |y| → u y = 0) :
    C1Data M₀ M₁ (fun X => u (foldR R X)) (fun X => u' (foldR R X) * foldD R X) := by
  have hcf := continuous_foldR R
  have hM₁ : 0 ≤ M₁ := le_trans (abs_nonneg _) (hu.bdd' 0)
  -- the derivative vanishes off `[-r, r]`
  have hu'0 : ∀ y, r < |y| → u' y = 0 := by
    intro y hy
    have hev : u =ᶠ[𝓝 y] fun _ => 0 :=
      (continuousAt_const.eventually_lt continuous_abs.continuousAt hy).mono fun z hz => hsupp z hz
    exact (hu.deriv y).unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev)
  -- near a point folded outside `[-r, r]` everything vanishes
  have hfar : ∀ X, r < |foldR R X| →
      (fun Y => u (foldR R Y)) =ᶠ[𝓝 X] (fun _ => 0) ∧
      (fun Y => u' (foldR R Y) * foldD R Y) =ᶠ[𝓝 X] (fun _ => 0) := by
    intro X hX
    have hev : ∀ᶠ Y in 𝓝 X, r < |foldR R Y| :=
      continuousAt_const.eventually_lt (continuous_abs.comp hcf).continuousAt hX
    exact ⟨hev.mono fun Y hY => hsupp _ hY, hev.mono fun Y hY => by simp [hu'0 _ hY]⟩
  -- near a point folded inside `[-r, r]` the fold is differentiable
  have hnear : ∀ X, |foldR R X| ≤ r →
      sin (π / (2 * R) * X) ≠ -1 ∧ sin (π / (2 * R) * X) ≠ 1 := by
    intro X hX
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(foldR_of_sin_eq hR).2 h, abs_neg, abs_of_pos hR] at hX; linarith
    · rw [(foldR_of_sin_eq hR).1 h, abs_of_pos hR] at hX; linarith
  refine ⟨hu.cont.comp hcf, fun X => ?_, continuous_iff_continuousAt.mpr fun X => ?_,
    fun X => hu.bdd _, fun X => ?_⟩
  · rcases lt_or_ge r |foldR R X| with h | h
    · have hz := hu'0 _ h
      rw [hz, zero_mul]
      exact (hasDerivAt_const X (0 : ℝ)).congr_of_eventuallyEq (hfar X h).1
    · obtain ⟨h1, h2⟩ := hnear X h
      exact (hu.deriv (foldR R X)).comp X (hasDerivAt_foldR hR h1 h2)
  · rcases lt_or_ge r |foldR R X| with h | h
    · exact continuousAt_const.congr (hfar X h).2.symm
    · obtain ⟨h1, h2⟩ := hnear X h
      exact (hu.cont'.continuousAt.comp hcf.continuousAt).mul (continuousAt_foldD h1 h2)
  · rw [abs_mul]
    calc |u' (foldR R X)| * |foldD R X| ≤ M₁ * 1 :=
          mul_le_mul (hu.bdd' _) (abs_foldD_le R X) (abs_nonneg _) hM₁
      _ = M₁ := mul_one _

/-! ### Restriction to `[-R, R]` -/

/-- **A solution on the line symmetric about `±R` restricts to a Neumann solution.** -/
theorem IsClassicalSolution.neumann {R : ℝ} (hR : 0 < R)
    (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    {u v : ℝ → ℝ} (hu : ∀ X ∈ Icc (-R) R, F₀ X = u X) (hv : ∀ X ∈ Icc (-R) R, T₀ X = v X)
    (hsymF : ∀ t ∈ Ioo 0 τmax, ∀ X, F t (2 * R - X) = F t X ∧ F t (-2 * R - X) = F t X)
    (hsymT : ∀ t ∈ Ioo 0 τmax, ∀ X, T t (2 * R - X) = T t X ∧ T t (-2 * R - X) = T t X) :
    IsNeumannSolution ν g u v R τmax F T := by
  have hRR : -R < R := by linarith
  have hsub : Ioo 0 τmax ×ˢ Icc (-R) R ⊆ Ioo 0 τmax ×ˢ (univ : Set ℝ) :=
    prod_mono subset_rfl (subset_univ _)
  have hsub' : Ico 0 τmax ×ˢ Icc (-R) R ⊆ Ico 0 τmax ×ˢ (univ : Set ℝ) :=
    prod_mono subset_rfl (subset_univ _)
  -- `derivWithin` on `[-R, R]` is the derivative
  have dW : ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → ∀ x ∈ Icc (-R) R,
      derivWithin f (Icc (-R) R) x = deriv f x ∧
      derivWithin (derivWithin f (Icc (-R) R)) (Icc (-R) R) x = deriv (deriv f) x := by
    intro f hf x hx
    have hd := differentiable_and_deriv_of_contDiff_two hf
    have h1 : ∀ y ∈ Icc (-R) R, derivWithin f (Icc (-R) R) y = deriv f y := fun y hy =>
      (hd.1 y).derivWithin (uniqueDiffOn_Icc hRR y hy)
    refine ⟨h1 x hx, ?_⟩
    rw [derivWithin_congr h1 (h1 x hx)]
    exact (hd.2 x).derivWithin (uniqueDiffOn_Icc hRR x hx)
  -- the Neumann conditions from the two reflections
  have nm : ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → (∀ X, f (2 * R - X) = f X) →
      (∀ X, f (-2 * R - X) = f X) →
      derivWithin f (Icc (-R) R) (-R) = 0 ∧ derivWithin f (Icc (-R) R) R = 0 := by
    intro f hf h1 h2
    have e1 : (fun X => f (2 * R - X)) = f := funext h1
    have e2 : (fun X => f (-2 * R - X)) = f := funext h2
    have d1 := deriv_comp_const_sub f (2 * R) R
    have d2 := deriv_comp_const_sub f (-2 * R) (-R)
    rw [e1, show 2 * R - R = R by ring] at d1
    rw [e2, show -2 * R - -R = -R by ring] at d2
    rw [(dW f hf (-R) ⟨le_rfl, hRR.le⟩).1, (dW f hf R ⟨hRR.le, le_rfl⟩).1]
    constructor <;> linarith
  exact
    { pos_R := hR
      pos_time := hsol.pos_time
      initial_F := fun X hX => by rw [hsol.initial_F, hu X hX]
      initial_T := fun X hX => by rw [hsol.initial_T, hv X hX]
      cont_F := hsol.cont_F.mono hsub'
      cont_T := hsol.cont_T.mono hsub'
      diffTime_F := fun τ hτ X _ => hsol.diffTime_F τ hτ X
      diffTime_T := fun τ hτ X _ => hsol.diffTime_T τ hτ X
      contDiffSpace_F := fun τ hτ => (hsol.contDiffSpace_F τ hτ).contDiffOn
      contDiffSpace_T := fun τ hτ => (hsol.contDiffSpace_T τ hτ).contDiffOn
      contDeriv_F := ⟨hsol.contDeriv_F.1.mono hsub,
        (hsol.contDeriv_F.2.1.mono hsub).congr fun p hp =>
          (dW _ (hsol.contDiffSpace_F p.1 hp.1) p.2 hp.2).1,
        (hsol.contDeriv_F.2.2.mono hsub).congr fun p hp =>
          (dW _ (hsol.contDiffSpace_F p.1 hp.1) p.2 hp.2).2⟩
      contDeriv_T := ⟨hsol.contDeriv_T.1.mono hsub,
        (hsol.contDeriv_T.2.1.mono hsub).congr fun p hp =>
          (dW _ (hsol.contDiffSpace_T p.1 hp.1) p.2 hp.2).1,
        (hsol.contDeriv_T.2.2.mono hsub).congr fun p hp =>
          (dW _ (hsol.contDiffSpace_T p.1 hp.1) p.2 hp.2).2⟩
      pde_F := fun τ hτ X _ => hsol.pde_F τ hτ X
      pde_T := fun τ hτ X _ => hsol.pde_T τ hτ X
      neumann_F := fun τ hτ => nm _ (hsol.contDiffSpace_F τ hτ) (fun X => (hsymF τ hτ X).1)
        (fun X => (hsymF τ hτ X).2)
      neumann_T := fun τ hτ => nm _ (hsol.contDiffSpace_T τ hτ) (fun X => (hsymT τ hτ X).1)
        (fun X => (hsymT τ hτ X).2) }

/-- A function symmetric about `±R` takes every value it takes somewhere on `[-R, R]`. -/
lemma exists_mem_Icc_of_symm {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (h1 : ∀ X, f (2 * R - X) = f X)
    (h2 : ∀ X, f (-2 * R - X) = f X) (X : ℝ) : ∃ Y ∈ Icc (-R) R, f Y = f X := by
  have hper : Function.Periodic f (4 * R) := fun X => by
    have := h1 (-2 * R - X)
    rw [show 2 * R - (-2 * R - X) = X + 4 * R by ring, h2] at this
    exact this
  have hp : (0 : ℝ) < 4 * R := by linarith
  have hZmem := toIcoMod_mem_Ico hp (-R) X
  have hfZ : f (toIcoMod hp (-R) X) = f X := by
    rw [← self_sub_toIcoDiv_zsmul]
    exact hper.sub_zsmul_eq _
  by_cases hZR : toIcoMod hp (-R) X ≤ R
  · exact ⟨_, ⟨hZmem.1, hZR⟩, hfZ⟩
  · push Not at hZR
    refine ⟨2 * R - toIcoMod hp (-R) X, ⟨by linarith [hZmem.2], by linarith⟩, ?_⟩
    rw [h1, hfZ]

/-! ### Existence and the blowup alternative -/

/-- **The Neumann problem on `(-R, R)`.** For a nonnegative `C¹` rate and nonnegative `C¹` data
supported in `[-r, r]` with `r < R`, there are `τ_R ∈ (0, ∞]` and one pair `(F, T)` that solves
the Neumann problem on `[0, τ)` for every `τ ≤ τ_R`. If `τ_R < ∞`, the temperature is unbounded
above on `[0, τ_R) × [-R, R]`. -/
theorem neumann_exists (hν : 0 < ν) (hg : ContDiff ℝ 1 g) (hg0 : ∀ y, 0 ≤ g y)
    {M₀ M₁ r R : ℝ} {u u' v v' : ℝ → ℝ} (hu : C1Data M₀ M₁ u u') (hv : C1Data M₀ M₁ v v')
    (hu0 : ∀ X, 0 ≤ u X) (hv0 : ∀ X, 0 ≤ v X) (hrR : r < R) (hR : 0 < R)
    (hus : ∀ X, r < |X| → u X = 0) (hvs : ∀ X, r < |X| → v X = 0) :
    ∃ (τR : EReal) (F T : ℝ → ℝ → ℝ), 0 < τR ∧
      (∀ τ : ℝ, 0 < τ → (τ : EReal) ≤ τR → IsNeumannSolution ν g u v R τ F T) ∧
      (τR ≠ ⊤ → ∀ M : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR ∧ ∃ X ∈ Icc (-R) R, M < T τ X) := by
  have hu' := hu.fold hR hrR hus
  have hv' := hv.fold hR hrR hvs
  obtain ⟨τs, F, T, hpos, hsol, hblow⟩ := exists_maximal_solution hν hg hu' hv'
  -- the two symmetries, by uniqueness
  have hsym : ∀ τ : ℝ, 0 < τ → (τ : EReal) ≤ τs → ∀ t ∈ Ico 0 τ, ∀ X,
      (F t (2 * R - X) = F t X ∧ T t (2 * R - X) = T t X) ∧
      (F t (-2 * R - X) = F t X ∧ T t (-2 * R - X) = T t X) := by
    intro τ hτ hτs t ht X
    have hs := hsol τ hτ hτs
    have h1 := (hs.reflect (2 * R)).congr_data (F₀' := fun X => u (foldR R X))
      (T₀' := fun X => v (foldR R X)) (fun x => by simp only [foldR_two_sub hR])
      (fun x => by simp only [foldR_two_sub hR])
    have h2 := (hs.reflect (-2 * R)).congr_data (F₀' := fun X => u (foldR R X))
      (T₀' := fun X => v (foldR R X)) (fun x => by simp only [foldR_neg_two_sub hR])
      (fun x => by simp only [foldR_neg_two_sub hR])
    exact ⟨IsClassicalSolution.unique h1 hs hν hg ht.1 ht.2 ht.2 X,
      IsClassicalSolution.unique h2 hs hν hg ht.1 ht.2 ht.2 X⟩
  refine ⟨τs, F, T, hpos, fun τ hτ hτs => ?_, fun htop M => ?_⟩
  · have hs := hsol τ hτ hτs
    have hI : ∀ t ∈ Ioo 0 τ, t ∈ Ico 0 τ := fun t ht => ⟨ht.1.le, ht.2⟩
    exact hs.neumann hR (fun X hX => by simp only [foldR_of_mem hR hX])
      (fun X hX => by simp only [foldR_of_mem hR hX])
      (fun t ht X => ⟨(hsym τ hτ hτs t (hI t ht) X).1.1, (hsym τ hτ hτs t (hI t ht) X).2.1⟩)
      (fun t ht X => ⟨(hsym τ hτ hτs t (hI t ht) X).1.2, (hsym τ hτ hτs t (hI t ht) X).2.2⟩)
  · have hbot : τs ≠ ⊥ := ne_bot_of_gt hpos
    have heq : ((τs.toReal : ℝ) : EReal) = τs := EReal.coe_toReal htop hbot
    have hpos' : 0 < τs.toReal := by rw [← heq] at hpos; exact EReal.coe_pos.mp hpos
    have hs := hsol τs.toReal hpos' heq.le
    have hF0 := hs.fuel_nonneg hν.le hg0 (fun X => hu0 _)
    have hF1 := hs.fuel_le hν.le hg0 (fun X => hu0 _) (M := M₀)
      (fun X => le_trans (le_abs_self _) (hu'.bdd X))
    have hT0 := hs.temp_nonneg hν.le hg0 (fun X => hu0 _) (fun X => hv0 _)
    obtain ⟨τ, h0, hτ, X, hX⟩ := hblow htop (max M M₀)
    rw [← heq] at hτ
    have hτ' : τ < τs.toReal := EReal.coe_lt_coe_iff.mp hτ
    have hmemτ : τ ∈ Ico 0 τs.toReal := ⟨h0, hτ'⟩
    have hTbig : M < T τ X := by
      rcases hX with h | h
      · exfalso
        rw [abs_of_nonneg (hF0 τ hmemτ X)] at h
        linarith [hF1 τ hmemτ X, le_max_right M M₀]
      · rw [abs_of_nonneg (hT0 τ hmemτ X)] at h
        linarith [le_max_left M M₀]
    obtain ⟨Y, hY, hYX⟩ := exists_mem_Icc_of_symm hR (f := T τ)
      (fun Z => (hsym τs.toReal hpos' heq.le τ hmemτ Z).1.2)
      (fun Z => (hsym τs.toReal hpos' heq.le τ hmemτ Z).2.2) X
    refine ⟨τ, h0, ?_, Y, hY, by rw [hYX]; exact hTbig⟩
    rw [← heq]
    exact EReal.coe_lt_coe_iff.mpr hτ'

/-- **The family of Neumann problems** `R > r`, each with its blowup alternative. -/
theorem neumann_family (hν : 0 < ν) (hg : ContDiff ℝ 1 g) (hg0 : ∀ y, 0 ≤ g y)
    {M₀ M₁ r : ℝ} {u u' v v' : ℝ → ℝ} (hu : C1Data M₀ M₁ u u') (hv : C1Data M₀ M₁ v v')
    (hu0 : ∀ X, 0 ≤ u X) (hv0 : ∀ X, 0 ≤ v X) (hr : 0 ≤ r)
    (hus : ∀ X, r < |X| → u X = 0) (hvs : ∀ X, r < |X| → v X = 0) :
    ∃ (τR : ℝ → EReal) (FR TR : ℝ → ℝ → ℝ → ℝ),
      (∀ R > r, 0 < τR R ∧ ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) ≤ τR R →
        IsNeumannSolution ν g u v R τ' (FR R) (TR R)) ∧
      (∀ R > r, τR R ≠ ⊤ → ∀ M : ℝ,
        ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, M < TR R τ X) := by
  have hch : ∀ R : ℝ, ∃ τF : EReal × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ), r < R →
      0 < τF.1 ∧ (∀ τ : ℝ, 0 < τ → (τ : EReal) ≤ τF.1 →
        IsNeumannSolution ν g u v R τ τF.2.1 τF.2.2) ∧
      (τF.1 ≠ ⊤ → ∀ M : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τF.1 ∧
        ∃ X ∈ Icc (-R) R, M < τF.2.2 τ X) := by
    intro R
    by_cases hR : r < R
    · obtain ⟨τR, FR, TR, h1, h2, h3⟩ :=
        neumann_exists hν hg hg0 hu hv hu0 hv0 hR (by linarith) hus hvs
      exact ⟨(τR, FR, TR), fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨(0, fun _ _ => 0, fun _ _ => 0), fun h => absurd h hR⟩
  choose τF hτF using hch
  exact ⟨fun R => (τF R).1, fun R => (τF R).2.1, fun R => (τF R).2.2,
    fun R hR => ⟨(hτF R hR).1, (hτF R hR).2.1⟩, fun R hR => (hτF R hR).2.2⟩

/-- **Proposition `ct20:intervals` without the blowup-alternative hypothesis.** The Neumann
solutions exist, satisfy the blowup alternative, and their temperatures become unbounded as
`R → ∞`. -/
theorem neumann_intervals_exist {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {g : ℝ → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgc : ContDiff ℝ 1 g)
    {F₀ T₀ F₀' T₀' : ℝ → ℝ} {r K₁ K₂ M₀ M₁ : ℝ} (hr : 0 ≤ r)
    (hF₀ : ∀ X, 0 ≤ F₀ X ∧ F₀ X ≤ K₁) (hT₀ : ∀ X, 0 ≤ T₀ X ∧ T₀ X ≤ K₂)
    (hF₀s : ∀ X, r < |X| → F₀ X = 0) (hT₀s : ∀ X, r < |X| → T₀ X = 0)
    (hF₀d : C1Data M₀ M₁ F₀ F₀') (hT₀d : C1Data M₀ M₁ T₀ T₀')
    {τinf : ℝ} {F T : ℝ → ℝ → ℝ} (hline : IsClassicalSolution ν g F₀ T₀ τinf F T)
    (hblow : ∀ N : ℝ, ∃ τ ∈ Ico 0 τinf, ∃ X, N ≤ T τ X) :
    ∃ (τR : ℝ → EReal) (FR TR : ℝ → ℝ → ℝ → ℝ),
      (∀ R > r, 0 < τR R ∧ ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) ≤ τR R →
        IsNeumannSolution ν g F₀ T₀ R τ' (FR R) (TR R)) ∧
      (∀ R > r, τR R ≠ ⊤ → ∀ M : ℝ,
        ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, M < TR R τ X) ∧
      ∀ N : ℝ, ∃ R₀, ∀ R ≥ R₀,
        ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, N ≤ TR R τ X := by
  obtain ⟨τR, FR, TR, h1, h2⟩ := neumann_family hν0 hgc hg0 hF₀d hT₀d (fun X => (hF₀ X).1)
    (fun X => (hT₀ X).1) hr hF₀s hT₀s
  exact ⟨τR, FR, TR, h1, h2, neumann_intervals hν0 hν1 hg0 hgc hr hF₀ hT₀ hF₀s hT₀s hline hblow
    τR FR TR (fun R hR => (h1 R hR).2) h2⟩

/-- Admissible data are `C¹` data. -/
lemma IsAdmissibleDatum.c1Data {u : ℝ → ℝ} (hu : IsAdmissibleDatum u) :
    ∃ M₀ M₁ : ℝ, C1Data M₀ M₁ u (deriv u) := by
  have hd : Differentiable ℝ u := hu.smooth.differentiable (by simp)
  have hc' : Continuous (deriv u) := hu.smooth.continuous_deriv (by simp)
  obtain ⟨A, hA⟩ := hu.smooth.continuous.bounded_above_of_compact_support hu.compactSupport
  obtain ⟨B, hB⟩ := hc'.bounded_above_of_compact_support hu.compactSupport.deriv
  exact ⟨A, B, hu.smooth.continuous, fun y => (hd y).hasDerivAt, hc',
    fun y => by simpa using hA y, fun y => by simpa using hB y⟩

/-- **Proposition `ct20:intervals` for the data of Theorem A, without the blowup-alternative
hypothesis.** Assuming Theorem A, for admissible `ν` and `ρ` its blowup data are supported in
some `[-r, r]`, the Neumann problems on `(-R, R)`, `R > r`, have maximal solutions with the
blowup alternative, and `sup_{τ < τ_R} ‖T^R(τ)‖_∞ → ∞` as `R → ∞`. -/
theorem intervals_of_theoremA_exist (hA : TheoremA) : ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 1 < ν⁻¹ → ν⁻¹ < min (3 / 2) (1 + εstar) → 1 / (1 - ν) < (ρ : ℝ) →
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ r : ℝ, 0 ≤ r ∧ (∀ X, r < |X| → F₀ X = 0 ∧ T₀ X = 0) ∧
        ∃ (τR : ℝ → EReal) (FR TR : ℝ → ℝ → ℝ → ℝ),
          (∀ R > r, 0 < τR R ∧ ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) ≤ τR R →
            IsNeumannSolution ν (expPow ρ) F₀ T₀ R τ' (FR R) (TR R)) ∧
          (∀ R > r, τR R ≠ ⊤ → ∀ M : ℝ,
            ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, M < TR R τ X) ∧
          ∀ N : ℝ, ∃ R₀, ∀ R ≥ R₀,
            ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, N ≤ TR R τ X := by
  obtain ⟨εstar, hε, h⟩ := intervals_of_theoremA hA
  refine ⟨εstar, hε, fun ν ρ hν hνε hρ => ?_⟩
  obtain ⟨F₀, T₀, hF₀, hT₀, r, hr, hs, hcond⟩ := h ν ρ hν hνε hρ
  have hν0 : 0 < ν := by
    by_contra h
    push Not at h
    have : ν⁻¹ ≤ 0 := inv_nonpos.mpr h
    linarith
  obtain ⟨A₁, B₁, hF₀d⟩ := hF₀.c1Data
  obtain ⟨A₂, B₂, hT₀d⟩ := hT₀.c1Data
  obtain ⟨τR, FR, TR, h1, h2⟩ := neumann_family hν0 (contDiff_expPow ρ)
    (fun y => (expPow_pos ρ y).le) (hF₀d.mono (le_max_left A₁ A₂) (le_max_left B₁ B₂))
    (hT₀d.mono (le_max_right A₁ A₂) (le_max_right B₁ B₂)) hF₀.nonneg hT₀.nonneg hr
    (fun X hX => (hs X hX).1) (fun X hX => (hs X hX).2)
  exact ⟨F₀, T₀, hF₀, hT₀, r, hr, hs, τR, FR, TR, h1, h2,
    hcond τR FR TR (fun R hR => (h1 R hR).2) h2⟩

end ThermoBlowup
