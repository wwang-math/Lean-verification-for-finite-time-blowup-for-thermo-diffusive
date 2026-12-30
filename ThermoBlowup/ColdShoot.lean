/-
# The cold initial-value family (Theorem `coldregv3:theorem`, Step 4: differentiability)

The paper obtains the `C¹` dependence of the cold solution on `a, z, θ, β` from the implicit
function theorem. Here the pulled-back cold system, together with the Kummer equation and with
the coefficients `c = (ℓ², ℓ²a, ℓ²μ, ℓ²β)` carried as constant state, is an initial-value problem
`Y' = coldAug(x, Y)` in `ℝ⁶ × ℝ⁴` (`coldAug`), with a smooth field. This file sets up:
* the field, its derivative and its reflection symmetry `x ↦ -x` (`coldAug_refl`);
* from an augmented solution to the pulled-back system `PBSol` (`pbSol_of_aug`);
* from a physical solution on `[0, ℓ]` to an augmented solution on `[0, 1]` (`aug_of_phys`);
* from an augmented solution, reflected and pushed forward, back to a physical solution with
  two-sided derivatives on `[0, ℓ]` (`phys_of_aug`), so that the uniqueness part of
  `coldregv3:theorem` applies to it.
-/
import ThermoBlowup.ColdC1Bounds

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-- The augmented cold state `((u_K, u_K', u, u', w, w'), (c₀, c₁, c₂, c₃))`. -/
abbrev CS := (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)

/-- The pulled-back cold field, with the coefficients carried as constant state. -/
noncomputable def coldAug (ν x : ℝ) (Y : CS) : CS :=
  ((Y.1.2.1, (Y.2.2.1 * x * Y.1.2.1 - Y.2.2.2.1 * Y.1.1) / ν, Y.1.2.2.2.1,
    (Y.2.2.1 * x * Y.1.2.2.2.1 - Y.2.2.2.1 * Y.1.2.2.1 + Y.2.1 * exp Y.1.2.2.2.2.1 * Y.1.2.2.1) / ν,
    Y.1.2.2.2.2.2,
    Y.2.2.1 * x * Y.1.2.2.2.2.2 - Y.2.2.2.2 * exp Y.1.2.2.2.2.1 * Y.1.2.2.1 + 2 * Y.2.2.1),
   (0, 0, 0, 0))

lemma contDiff_coldAug (ν : ℝ) : ContDiff ℝ 1 (fun p : ℝ × CS => coldAug ν p.1 p.2) := by
  unfold coldAug; fun_prop

lemma continuous_coldAug (ν : ℝ) : Continuous fun p : ℝ × CS => coldAug ν p.1 p.2 :=
  (contDiff_coldAug ν).continuous

/-- The derivative of the field in the state. -/
noncomputable def coldD (ν x : ℝ) (Y : CS) : CS →L[ℝ] CS :=
  (fderiv ℝ (fun p : ℝ × CS => coldAug ν p.1 p.2) (x, Y)).comp (ContinuousLinearMap.inr ℝ ℝ CS)

lemma hasFDerivAt_coldAug (ν x : ℝ) (Y : CS) : HasFDerivAt (coldAug ν x) (coldD ν x Y) Y := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × CS => coldAug ν p.1 p.2) (x, Y) :=
    ((contDiff_coldAug ν).differentiable one_ne_zero) _
  exact hd.hasFDerivAt.comp Y (hasFDerivAt_prodMk_right x Y)

lemma continuous_coldD (ν : ℝ) : Continuous fun p : ℝ × CS => coldD ν p.1 p.2 := by
  unfold coldD
  exact ((contDiff_coldAug ν).continuous_fderiv one_ne_zero).clm_comp continuous_const

/-- The reflection `(u_K, u_K', u, u', w, w') ↦ (u_K, -u_K', u, -u', w, -w')`. -/
noncomputable def coldRefl : CS →L[ℝ] CS := LinearMap.toContinuousLinearMap
  { toFun := fun Y => ((Y.1.1, -Y.1.2.1, Y.1.2.2.1, -Y.1.2.2.2.1, Y.1.2.2.2.2.1, -Y.1.2.2.2.2.2),
      Y.2)
    map_add' := fun Y Z => by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, neg_add_rev] <;> ring
    map_smul' := fun c Y => by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_neg] }

lemma coldRefl_apply (Y : CS) : coldRefl Y =
    ((Y.1.1, -Y.1.2.1, Y.1.2.2.1, -Y.1.2.2.2.1, Y.1.2.2.2.2.1, -Y.1.2.2.2.2.2), Y.2) := rfl

/-- **The reflection symmetry** of the cold field. -/
lemma coldAug_refl (ν x : ℝ) (Y : CS) : coldAug ν (-x) (coldRefl Y) = -coldRefl (coldAug ν x Y) := by
  simp only [coldAug, coldRefl_apply]
  ext <;> simp only [Prod.neg_mk, Prod.fst_neg, Prod.snd_neg, neg_zero] <;> ring

/-! ### Components -/

section Components

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

lemma hasDerivWithinAt_fst' {f : ℝ → F × G} {f' : F × G} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt f f' s x) : HasDerivWithinAt (fun x => (f x).1) f'.1 s x :=
  (ContinuousLinearMap.fst ℝ F G).hasFDerivAt.comp_hasDerivWithinAt x h

lemma hasDerivWithinAt_snd' {f : ℝ → F × G} {f' : F × G} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt f f' s x) : HasDerivWithinAt (fun x => (f x).2) f'.2 s x :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivWithinAt x h

end Components

/-- **From an augmented solution to the pulled-back system.** The coefficients are constant, and
the components solve `PBSol` on `[0, 1]`. -/
lemma pbSol_of_aug {ν X : ℝ} (hX : 1 ≤ X) {Y : ℝ → CS} (hYc : ContinuousOn Y (Icc 0 X))
    (hY : ∀ x ∈ Ico 0 X, HasDerivWithinAt Y (coldAug ν x (Y x)) (Ici x) x)
    (h0 : (Y 0).1.1 = 1 ∧ (Y 0).1.2.1 = 0 ∧ (Y 0).1.2.2.1 = 1 ∧ (Y 0).1.2.2.2.1 = 0 ∧
      (Y 0).1.2.2.2.2.2 = 0) :
    (∀ x ∈ Icc 0 X, (Y x).2 = (Y 0).2) ∧
    PBSol ν (Y 0).2.1 (Y 0).2.2.1 (Y 0).2.2.2.1 (Y 0).2.2.2.2 (fun x => (Y x).1.1)
      (fun x => (Y x).1.2.1) (fun x => (Y x).1.2.2.1) (fun x => (Y x).1.2.2.2.1)
      (fun x => (Y x).1.2.2.2.2.1) (fun x => (Y x).1.2.2.2.2.2) := by
  have hconst : ∀ x ∈ Icc 0 X, (Y x).2 = (Y 0).2 := by
    apply constant_of_has_deriv_right_zero (continuous_snd.comp_continuousOn hYc)
    intro x hx
    exact hasDerivWithinAt_snd' (hY x hx)
  refine ⟨hconst, ?_⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 X := Icc_subset_Icc le_rfl hX
  have hsub' : ∀ x ∈ Ico (0 : ℝ) 1, x ∈ Ico 0 X := fun x hx => ⟨hx.1, hx.2.trans_le hX⟩
  have hc : ∀ x ∈ Ico (0 : ℝ) 1, (Y x).2 = (Y 0).2 := fun x hx =>
    hconst x (hsub (Ico_subset_Icc_self hx))
  have hc1 : ContinuousOn (fun x => (Y x).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (hYc.mono hsub)
  -- the derivative of the first block
  have hd1 : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun x => (Y x).1) (coldAug ν x (Y x)).1
      (Ici x) x := fun x hx => hasDerivWithinAt_fst' (hY x (hsub' x hx))
  obtain ⟨e1, e2, e3, e4, e5⟩ := h0
  refine ⟨continuous_fst.comp_continuousOn hc1,
    (continuous_fst.comp continuous_snd).comp_continuousOn hc1,
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hc1,
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp_continuousOn
      hc1,
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd)))).comp_continuousOn hc1,
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd)))).comp_continuousOn hc1, ?_, ?_, ?_, ?_, ?_, ?_, e1, e2, e3, e4, e5⟩
  · intro x hx
    exact hasDerivWithinAt_fst' (hd1 x hx)
  · intro x hx
    have := hasDerivWithinAt_fst' (hasDerivWithinAt_snd' (hd1 x hx))
    simp only [coldAug] at this
    rw [hc x hx] at this
    exact this
  · intro x hx
    exact hasDerivWithinAt_fst' (hasDerivWithinAt_snd' (hasDerivWithinAt_snd' (hd1 x hx)))
  · intro x hx
    have := hasDerivWithinAt_fst' (hasDerivWithinAt_snd' (hasDerivWithinAt_snd'
      (hasDerivWithinAt_snd' (hd1 x hx))))
    simp only [coldAug] at this
    rw [hc x hx] at this
    exact this
  · intro x hx
    exact hasDerivWithinAt_fst' (hasDerivWithinAt_snd' (hasDerivWithinAt_snd'
      (hasDerivWithinAt_snd' (hasDerivWithinAt_snd' (hd1 x hx)))))
  · intro x hx
    have := hasDerivWithinAt_snd' (hasDerivWithinAt_snd' (hasDerivWithinAt_snd'
      (hasDerivWithinAt_snd' (hasDerivWithinAt_snd' (hd1 x hx)))))
    simp only [coldAug] at this
    rw [hc x hx] at this
    exact this

/-! ### Physical and pulled-back solutions -/

/-- The pulled-back state of physical cold data `(U_K, U_K', U, U', w, w')` on `[0, ℓ]`. -/
noncomputable def pbState (ℓ a μ β : ℝ) (UK UK' U U' w w' : ℝ → ℝ) (x : ℝ) : CS :=
  ((UK (ℓ * x), ℓ * UK' (ℓ * x), U (ℓ * x), ℓ * U' (ℓ * x), w (ℓ * x), ℓ * w' (ℓ * x)),
    (ℓ ^ 2, ℓ ^ 2 * a, ℓ ^ 2 * μ, ℓ ^ 2 * β))

/-- **Pulling back a physical solution** gives an augmented solution on `[0, 1]`. -/
lemma aug_of_phys {ν a μ ℓ β : ℝ} (hν : ν ≠ 0) (hℓ : 0 < ℓ) {UK UK' U U' w w' : ℝ → ℝ}
    (hUK : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt UK (UK' ξ) ξ)
    (hUK' : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt UK' ((a * ξ * UK' ξ - μ * UK ξ) / ν) ξ)
    (hsol : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt U (U' ξ) ξ ∧
      HasDerivAt U' ((a * ξ * U' ξ - (μ - exp (w ξ)) * U ξ) / ν) ξ ∧
      HasDerivAt w (w' ξ) ξ ∧ HasDerivAt w' (a * ξ * w' ξ - β * exp (w ξ) * U ξ + 2 * a) ξ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (pbState ℓ a μ β UK UK' U U' w w')
      (coldAug ν x (pbState ℓ a μ β UK UK' U U' w w' x)) x := by
  have hξ : ℓ * x ∈ Icc 0 ℓ := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hl : HasDerivAt (fun x => ℓ * x) ℓ x := by
    simpa using (hasDerivAt_id x).const_mul ℓ
  obtain ⟨hU, hU', hw, hw'⟩ := hsol (ℓ * x) hξ
  have d1 : HasDerivAt (fun x => UK (ℓ * x)) (ℓ * UK' (ℓ * x)) x := by
    have := HasDerivAt.comp (h := fun x => ℓ * x) x (hUK (ℓ * x) hξ) hl
    exact this.congr_deriv (by ring)
  have d2 : HasDerivAt (fun x => ℓ * UK' (ℓ * x))
      ((ℓ ^ 2 * a * x * (ℓ * UK' (ℓ * x)) - ℓ ^ 2 * μ * UK (ℓ * x)) / ν) x := by
    have := (HasDerivAt.comp (h := fun x => ℓ * x) x (hUK' (ℓ * x) hξ) hl).const_mul ℓ
    exact this.congr_deriv (by field_simp; try ring)
  have d3 : HasDerivAt (fun x => U (ℓ * x)) (ℓ * U' (ℓ * x)) x := by
    have := HasDerivAt.comp (h := fun x => ℓ * x) x hU hl
    exact this.congr_deriv (by ring)
  have d4 : HasDerivAt (fun x => ℓ * U' (ℓ * x))
      ((ℓ ^ 2 * a * x * (ℓ * U' (ℓ * x)) - ℓ ^ 2 * μ * U (ℓ * x) +
        ℓ ^ 2 * exp (w (ℓ * x)) * U (ℓ * x)) / ν) x := by
    have := (HasDerivAt.comp (h := fun x => ℓ * x) x hU' hl).const_mul ℓ
    exact this.congr_deriv (by field_simp; try ring)
  have d5 : HasDerivAt (fun x => w (ℓ * x)) (ℓ * w' (ℓ * x)) x := by
    have := HasDerivAt.comp (h := fun x => ℓ * x) x hw hl
    exact this.congr_deriv (by ring)
  have d6 : HasDerivAt (fun x => ℓ * w' (ℓ * x))
      (ℓ ^ 2 * a * x * (ℓ * w' (ℓ * x)) - ℓ ^ 2 * β * exp (w (ℓ * x)) * U (ℓ * x) +
        2 * (ℓ ^ 2 * a)) x := by
    have := (HasDerivAt.comp (h := fun x => ℓ * x) x hw' hl).const_mul ℓ
    exact this.congr_deriv (by ring)
  have hc : HasDerivAt (fun _ : ℝ => ((ℓ ^ 2, ℓ ^ 2 * a, ℓ ^ 2 * μ, ℓ ^ 2 * β) : ℝ × ℝ × ℝ × ℝ))
      ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) x := hasDerivAt_const x _
  exact (d1.prodMk (d2.prodMk (d3.prodMk (d4.prodMk (d5.prodMk d6))))).prodMk hc

/-- **Pushing an augmented solution forward** (two-sided derivatives on an interval containing
`[0, 1]`, coefficients `(ℓ², ℓ²a, ℓ²μ, ℓ²β)`) gives a physical solution on `[0, ℓ]` with
two-sided derivatives. -/
lemma phys_of_aug {ν a μ ℓ β X : ℝ} (hν : ν ≠ 0) (hℓ : 0 < ℓ) (hX : 1 < X) {Y : ℝ → CS}
    (hY : ∀ x ∈ Ioo (-X) X, HasDerivAt Y (coldAug ν x (Y x)) x)
    (hc : ∀ x ∈ Ioo (-X) X, (Y x).2 = (ℓ ^ 2, ℓ ^ 2 * a, ℓ ^ 2 * μ, ℓ ^ 2 * β)) :
    ∀ ξ ∈ Icc 0 ℓ, HasDerivAt (fun ξ => (Y (ξ / ℓ)).1.2.2.1) ((Y (ξ / ℓ)).1.2.2.2.1 / ℓ) ξ ∧
      HasDerivAt (fun ξ => (Y (ξ / ℓ)).1.2.2.2.1 / ℓ)
        ((a * ξ * ((Y (ξ / ℓ)).1.2.2.2.1 / ℓ) - (μ - exp ((Y (ξ / ℓ)).1.2.2.2.2.1)) *
          (Y (ξ / ℓ)).1.2.2.1) / ν) ξ ∧
      HasDerivAt (fun ξ => (Y (ξ / ℓ)).1.2.2.2.2.1) ((Y (ξ / ℓ)).1.2.2.2.2.2 / ℓ) ξ ∧
      HasDerivAt (fun ξ => (Y (ξ / ℓ)).1.2.2.2.2.2 / ℓ)
        (a * ξ * ((Y (ξ / ℓ)).1.2.2.2.2.2 / ℓ) - β * exp ((Y (ξ / ℓ)).1.2.2.2.2.1) *
          (Y (ξ / ℓ)).1.2.2.1 + 2 * a) ξ := by
  intro ξ hξ
  have hx : ξ / ℓ ∈ Ioo (-X) X := by
    have h1 : 0 ≤ ξ / ℓ := div_nonneg hξ.1 hℓ.le
    have h2 : ξ / ℓ ≤ 1 := (div_le_one hℓ).mpr hξ.2
    exact ⟨by linarith, by linarith⟩
  have hd := hY (ξ / ℓ) hx
  have hcx := hc (ξ / ℓ) hx
  have hl : HasDerivAt (fun ξ => ξ / ℓ) (1 / ℓ) ξ := by
    simpa using (hasDerivAt_id ξ).div_const ℓ
  have hY1 := hasDerivAt_fst' hd
  set Z := Y (ξ / ℓ) with hZ
  -- the four components at `x = ξ/ℓ`
  have c3 := hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' hY1))
  have c4 := hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' hY1)))
  have c5 := hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd'
    (hasDerivAt_snd' hY1))))
  have c6 := hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd'
    (hasDerivAt_snd' hY1))))
  simp only [coldAug] at c3 c4 c5 c6
  simp only [hcx] at c4 c6
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := HasDerivAt.comp (h := fun ξ => ξ / ℓ) ξ c3 hl
    exact this.congr_deriv (by field_simp)
  · have := (HasDerivAt.comp (h := fun ξ => ξ / ℓ) ξ c4 hl).div_const ℓ
    refine this.congr_deriv ?_
    field_simp
    ring
  · have := HasDerivAt.comp (h := fun ξ => ξ / ℓ) ξ c5 hl
    exact this.congr_deriv (by field_simp)
  · have := (HasDerivAt.comp (h := fun ξ => ξ / ℓ) ξ c6 hl).div_const ℓ
    refine this.congr_deriv ?_
    field_simp

/-! ### Class solutions and their uniqueness -/

/-- A solution of the boundary problem `coldregv3:bvp` in the class `0 ≤ φ ≤ 1`. -/
structure ColdClass (ν a μ ℓ β θ : ℝ) (U U' w w' : ℝ → ℝ) : Prop where
  ode : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt U (U' ξ) ξ ∧
    HasDerivAt U' ((a * ξ * U' ξ - (μ - exp (w ξ)) * U ξ) / ν) ξ ∧
    HasDerivAt w (w' ξ) ξ ∧ HasDerivAt w' (a * ξ * w' ξ - β * exp (w ξ) * U ξ + 2 * a) ξ
  U0 : U 0 = 1
  U'0 : U' 0 = 0
  w'0 : w' 0 = 0
  wℓ : w ℓ = θ
  cls : ∀ ξ ∈ Icc 0 ℓ, 0 ≤ w ξ - (θ - depth a ℓ ξ) ∧ w ξ - (θ - depth a ℓ ξ) ≤ 1

/-- **Uniqueness in the class** (from `ColdData.cold_bvp`), including the derivatives. -/
lemma ColdClass.unique {ν a μ ℓ P CB β θ : ℝ} {UK UK' : ℝ → ℝ}
    (hD : ColdData ν a μ ℓ P CB UK UK') (hβ : 0 < β)
    (hS1 : 9 * exp (θ + 1) * CB / (ν * P ^ 2) ≤ 1 / 2)
    (hS2 : 27 * β * exp (θ + 1) * CB / P ^ 2 ≤ 1 / 2) {U₁ U₁' w₁ w₁' U₂ U₂' w₂ w₂' : ℝ → ℝ}
    (h₁ : ColdClass ν a μ ℓ β θ U₁ U₁' w₁ w₁') (h₂ : ColdClass ν a μ ℓ β θ U₂ U₂' w₂ w₂') :
    ∀ ξ ∈ Icc 0 ℓ, U₁ ξ = U₂ ξ ∧ U₁' ξ = U₂' ξ ∧ w₁ ξ = w₂ ξ ∧ w₁' ξ = w₂' ξ := by
  obtain ⟨U, U', w, w', -, -, -, -, -, -, -, -, huniq⟩ := hD.cold_bvp hβ hS1 hS2
  have e₁ := huniq U₁ U₁' w₁ w₁' h₁.ode h₁.U0 h₁.U'0 h₁.w'0 h₁.wℓ h₁.cls
  have e₂ := huniq U₂ U₂' w₂ w₂' h₂.ode h₂.U0 h₂.U'0 h₂.w'0 h₂.wℓ h₂.cls
  have hU : ∀ ξ ∈ Icc 0 ℓ, U₁ ξ = U₂ ξ := fun ξ hξ => by rw [(e₁ ξ hξ).1, (e₂ ξ hξ).1]
  have hw : ∀ ξ ∈ Icc 0 ℓ, w₁ ξ = w₂ ξ := fun ξ hξ => by rw [(e₁ ξ hξ).2, (e₂ ξ hξ).2]
  have hU' : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hD.hℓ
  intro ξ hξ
  refine ⟨hU ξ hξ, ?_, hw ξ hξ, ?_⟩
  · have d₁ := ((h₁.ode ξ hξ).1).hasDerivWithinAt (s := Icc 0 ℓ)
    have d₂ := (((h₂.ode ξ hξ).1).hasDerivWithinAt (s := Icc 0 ℓ)).congr
      (fun z hz => hU z hz) (hU ξ hξ)
    exact (hU' ξ hξ).eq_deriv _ d₁ d₂
  · have d₁ := ((h₁.ode ξ hξ).2.2.1).hasDerivWithinAt (s := Icc 0 ℓ)
    have d₂ := (((h₂.ode ξ hξ).2.2.1).hasDerivWithinAt (s := Icc 0 ℓ)).congr
      (fun z hz => hw z hz) (hw ξ hξ)
    exact (hU' ξ hξ).eq_deriv _ d₁ d₂

/-- **Gronwall between two solutions** in a convex set where the field has a bounded derivative. -/
lemma ode_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → E → E}
    {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E} {L a b : ℝ} (hS : Convex ℝ S) (hL0 : 0 ≤ L)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z) (hL : ∀ x ∈ Icc a b, ∀ z ∈ S, ‖DG x z‖ ≤ L)
    {f g : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (G x (f x)) (Ici x) x) (hfS : ∀ x ∈ Icc a b, f x ∈ S)
    (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ x ∈ Ico a b, HasDerivWithinAt g (G x (g x)) (Ici x) x) (hgS : ∀ x ∈ Icc a b, g x ∈ S) :
    ∀ x ∈ Icc a b, ‖f x - g x‖ ≤ ‖f a - g a‖ * exp (L * (x - a)) := by
  have hlip : ∀ x ∈ Ico a b, LipschitzOnWith (Real.toNNReal L) (G x) S := by
    intro x hx
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [Real.coe_toNNReal _ hL0, dist_eq_norm, dist_eq_norm]
    exact hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ => (hDG x u).hasFDerivWithinAt) (fun u hu => hL x (Ico_subset_Icc_self hx) u hu)
      hw hz
  intro x hx
  have := dist_le_of_trajectories_ODE_of_mem (s := fun _ => S) hlip hf hf'
    (fun x hx => hfS x (Ico_subset_Icc_self hx)) hg hg' (fun x hx => hgS x (Ico_subset_Icc_self hx))
    (le_refl _) x hx
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0] at this

/-! ### Identifying augmented solutions with class solutions -/

/-- The reflected augmented solution. -/
noncomputable def reflSol (Y : ℝ → CS) (x : ℝ) : CS := if 0 ≤ x then Y x else coldRefl (Y (-x))

/-- **An augmented solution near the class is the class solution.** Let `Y` solve the augmented
system on `[0, X]` (`X > 1`) with data `(1, 0, 1, 0, ω, 0)` and coefficients `(ℓ², ℓ²a, ℓ²μ, ℓ²β)`,
with `u > 0` and `φ = w - w(1) + D_c ≤ 1` on `[0, 1]`. If `(U, U', w, w')` is the class solution with
terminal value `θ = w̃(1)`, then `Y` is its pull-back on `[0, 1]`. -/
lemma ident_of_aug {ν a μ ℓ P CB β X : ℝ} {UK UK' : ℝ → ℝ}
    (hD : ColdData ν a μ ℓ P CB UK UK') (hβ : 0 < β) (hX : 1 < X) {Y : ℝ → CS}
    (hYc : ContinuousOn Y (Icc 0 X))
    (hY : ∀ x ∈ Ico 0 X, HasDerivWithinAt Y (coldAug ν x (Y x)) (Ici x) x)
    (h0 : (Y 0).1.1 = 1 ∧ (Y 0).1.2.1 = 0 ∧ (Y 0).1.2.2.1 = 1 ∧ (Y 0).1.2.2.2.1 = 0 ∧
      (Y 0).1.2.2.2.2.2 = 0)
    (hκ : (Y 0).2 = (ℓ ^ 2, ℓ ^ 2 * a, ℓ ^ 2 * μ, ℓ ^ 2 * β))
    (hupos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < (Y x).1.2.2.1)
    (hφ : ∀ x ∈ Icc (0 : ℝ) 1, (Y x).1.2.2.2.2.1 - (Y 1).1.2.2.2.2.1 + pbD (ℓ ^ 2 * a) x ≤ 1)
    (hS1 : 9 * exp ((Y 1).1.2.2.2.2.1 + 1) * CB / (ν * P ^ 2) ≤ 1 / 2)
    (hS2 : 27 * β * exp ((Y 1).1.2.2.2.2.1 + 1) * CB / P ^ 2 ≤ 1 / 2)
    {U U' w w' : ℝ → ℝ} (hcl : ColdClass ν a μ ℓ β ((Y 1).1.2.2.2.2.1) U U' w w') :
    ∀ x ∈ Icc (0 : ℝ) 1, U (ℓ * x) = (Y x).1.2.2.1 ∧ ℓ * U' (ℓ * x) = (Y x).1.2.2.2.1 ∧
      w (ℓ * x) = (Y x).1.2.2.2.2.1 ∧ ℓ * w' (ℓ * x) = (Y x).1.2.2.2.2.2 := by
  have hν := hD.hν
  have hℓ := hD.hℓ
  obtain ⟨hconst, hpb⟩ := pbSol_of_aug hX.le hYc hY h0
  rw [hκ] at hpb
  -- the reflected solution
  have hR0 : coldRefl (Y 0) = Y 0 := by
    obtain ⟨e1, e2, e3, e4, e5⟩ := h0
    rw [coldRefl_apply]
    ext <;> simp [e2, e4, e5]
  have hGc : ContinuousOn (fun x => coldAug ν x (Y x)) (Icc 0 X) :=
    (continuous_coldAug ν).comp_continuousOn (continuousOn_id.prodMk hYc)
  have hŶ : ∀ x ∈ Ioo (-X) X, HasDerivAt (reflSol Y) (coldAug ν x (reflSol Y x)) x :=
    fun x hx => hasDerivAt_reflect (fun x z => coldAug_refl ν x z) hYc hY hGc hR0 hx
  have hŶc : ∀ x ∈ Ioo (-X) X, (reflSol Y x).2 = (ℓ ^ 2, ℓ ^ 2 * a, ℓ ^ 2 * μ, ℓ ^ 2 * β) := by
    intro x hx
    unfold reflSol
    split_ifs with h
    · rw [hconst x ⟨h, hx.2.le⟩, hκ]
    · rw [coldRefl_apply]
      simp only
      rw [hconst (-x) ⟨by linarith [not_le.mp h], by linarith [hx.1]⟩, hκ]
  have hŶY : ∀ x, 0 ≤ x → reflSol Y x = Y x := fun x hx => if_pos hx
  have hphys := phys_of_aug hν.ne' hℓ hX hŶ hŶc
  -- the pushed-forward solution is in the class
  set V := fun ξ => (reflSol Y (ξ / ℓ)).1.2.2.1
  set V' := fun ξ => (reflSol Y (ξ / ℓ)).1.2.2.2.1 / ℓ
  set v := fun ξ => (reflSol Y (ξ / ℓ)).1.2.2.2.2.1
  set v' := fun ξ => (reflSol Y (ξ / ℓ)).1.2.2.2.2.2 / ℓ
  have hY1 : reflSol Y 1 = Y 1 := hŶY 1 zero_le_one
  have hcls : ColdClass ν a μ ℓ β ((Y 1).1.2.2.2.2.1) V V' v v' := by
    refine ⟨hphys, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [V, zero_div, hŶY 0 le_rfl]; exact h0.2.2.1
    · simp only [V', zero_div, hŶY 0 le_rfl, h0.2.2.2.1, zero_div]
    · simp only [v', zero_div, hŶY 0 le_rfl, h0.2.2.2.2, zero_div]
    · simp only [v, div_self hℓ.ne', hY1]
    · intro ξ hξ
      have hx : ξ / ℓ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hξ.1 hℓ.le, (div_le_one hℓ).mpr hξ.2⟩
      have hξe : ξ = ℓ * (ξ / ℓ) := by field_simp
      have hdep : depth a ℓ ξ = pbD (ℓ ^ 2 * a) (ξ / ℓ) := by
        rw [hξe, depth_scale hℓ, pbD_eq_depth, ← hξe]; ring_nf
      have hupos' : ∀ x ∈ Icc (0 : ℝ) 1, 0 < (fun x => (Y x).1.2.2.1) x := hupos
      have hphi := hpb.phi_eq hupos' hx
      have hint : 0 ≤ ℓ ^ 2 * β * ∫ σ in (ξ / ℓ)..1, ∫ s in (0 : ℝ)..σ,
          exp ((ℓ ^ 2 * a) * (σ ^ 2 - s ^ 2) / 2 + (Y s).1.2.2.2.2.1 + log ((Y s).1.2.2.1)) := by
        apply mul_nonneg (by positivity)
        apply intervalIntegral.integral_nonneg hx.2
        intro σ hσ
        exact intervalIntegral.integral_nonneg (hx.1.trans hσ.1) fun s _ => (exp_pos _).le
      simp only [v, hŶY (ξ / ℓ) hx.1, hdep]
      constructor
      · simp only at hphi; linarith
      · linarith [hφ (ξ / ℓ) hx]
  -- uniqueness
  have hu := ColdClass.unique hD hβ hS1 hS2 hcl hcls
  intro x hx
  have hξ : ℓ * x ∈ Icc 0 ℓ := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  obtain ⟨e1, e2, e3, e4⟩ := hu (ℓ * x) hξ
  have hxe : ℓ * x / ℓ = x := by field_simp
  simp only [V, V', v, v', hxe, hŶY x hx.1] at e1 e2 e3 e4
  refine ⟨e1, ?_, e3, ?_⟩
  · rw [e2]; field_simp
  · rw [e4]; field_simp

/-! ### The Kummer block and the depth -/

/-- **The Kummer block is determined by its data**: two augmented solutions with the same
coefficients and the same Kummer data have the same Kummer components. -/
lemma kummer_block_eq {ν X : ℝ} (hν : 0 < ν) (hX : 0 ≤ X) {Y Z : ℝ → CS}
    (hYc : ContinuousOn Y (Icc 0 X))
    (hY : ∀ x ∈ Ico 0 X, HasDerivWithinAt Y (coldAug ν x (Y x)) (Ici x) x)
    (hZc : ContinuousOn Z (Icc 0 X))
    (hZ : ∀ x ∈ Ico 0 X, HasDerivWithinAt Z (coldAug ν x (Z x)) (Ici x) x)
    (hc : (Y 0).2 = (Z 0).2) (h1 : (Y 0).1.1 = (Z 0).1.1) (h2 : (Y 0).1.2.1 = (Z 0).1.2.1) :
    ∀ x ∈ Icc 0 X, (Y x).1.1 = (Z x).1.1 ∧ (Y x).1.2.1 = (Z x).1.2.1 := by
  have hYk : ∀ x ∈ Icc 0 X, (Y x).2 = (Y 0).2 :=
    constant_of_has_deriv_right_zero (continuous_snd.comp_continuousOn hYc)
      fun x hx => hasDerivWithinAt_snd' (hY x hx)
  have hZk : ∀ x ∈ Icc 0 X, (Z x).2 = (Z 0).2 :=
    constant_of_has_deriv_right_zero (continuous_snd.comp_continuousOn hZc)
      fun x hx => hasDerivWithinAt_snd' (hZ x hx)
  set c₁ := (Y 0).2.2.1
  set c₂ := (Y 0).2.2.2.1
  set v : ℝ → ℝ × ℝ → ℝ × ℝ := fun x p => (p.2, (c₁ * x * p.2 - c₂ * p.1) / ν) with hv
  set Kl := 1 + (|c₁| * X + |c₂|) / ν with hKl
  have hKl0 : 0 ≤ Kl := by positivity
  have hlip : ∀ x ∈ Ico 0 X, LipschitzOnWith (Real.toNNReal Kl) (v x) univ := by
    intro x hx
    apply LipschitzOnWith.of_dist_le_mul
    intro p _ q _
    rw [Real.coe_toNNReal _ hKl0]
    simp only [hv, Prod.dist_eq, Real.dist_eq]
    set m := max |p.1 - q.1| |p.2 - q.2|
    have hm1 : |p.1 - q.1| ≤ m := le_max_left _ _
    have hm2 : |p.2 - q.2| ≤ m := le_max_right _ _
    have hm0 : 0 ≤ m := (abs_nonneg _).trans hm1
    apply max_le
    · have : 1 * m ≤ Kl * m := mul_le_mul_of_nonneg_right (by rw [hKl]; have : 0 ≤ (|c₁| * X + |c₂|) / ν := by positivity
                                                              linarith) hm0
      linarith
    · rw [show (c₁ * x * p.2 - c₂ * p.1) / ν - (c₁ * x * q.2 - c₂ * q.1) / ν =
        (c₁ * x * (p.2 - q.2) - c₂ * (p.1 - q.1)) / ν by ring, abs_div, abs_of_pos hν,
        div_le_iff₀ hν]
      have hx0 : |x| ≤ X := by rw [abs_of_nonneg hx.1]; exact hx.2.le
      have t1 : |c₁ * x * (p.2 - q.2)| ≤ |c₁| * X * m := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx0 (abs_nonneg _)) hm2 (abs_nonneg _)
          (by positivity)
      have t2 : |c₂ * (p.1 - q.1)| ≤ |c₂| * m := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)
      have t3 := abs_sub (c₁ * x * (p.2 - q.2)) (c₂ * (p.1 - q.1))
      have e : Kl * m * ν = ν * m + (|c₁| * X + |c₂|) * m := by rw [hKl]; field_simp
      rw [e]
      nlinarith
  have hYv : ∀ x ∈ Ico 0 X, HasDerivWithinAt (fun x => ((Y x).1.1, (Y x).1.2.1))
      (v x ((Y x).1.1, (Y x).1.2.1)) (Ici x) x := by
    intro x hx
    have h := hasDerivWithinAt_fst' (hY x hx)
    have e1 := hasDerivWithinAt_fst' h
    have e2 := hasDerivWithinAt_fst' (hasDerivWithinAt_snd' h)
    simp only [coldAug] at e1 e2
    rw [hYk x (Ico_subset_Icc_self hx)] at e2
    exact e1.prodMk e2
  have hZv : ∀ x ∈ Ico 0 X, HasDerivWithinAt (fun x => ((Z x).1.1, (Z x).1.2.1))
      (v x ((Z x).1.1, (Z x).1.2.1)) (Ici x) x := by
    intro x hx
    have h := hasDerivWithinAt_fst' (hZ x hx)
    have e1 := hasDerivWithinAt_fst' h
    have e2 := hasDerivWithinAt_fst' (hasDerivWithinAt_snd' h)
    simp only [coldAug] at e1 e2
    rw [hZk x (Ico_subset_Icc_self hx), ← hc] at e2
    exact e1.prodMk e2
  have hpc : Continuous fun z : CS => (z.1.1, z.1.2.1) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp (continuous_snd.comp
      continuous_fst))
  have hYc' : ContinuousOn (fun x => ((Y x).1.1, (Y x).1.2.1)) (Icc 0 X) := hpc.comp_continuousOn hYc
  have hZc' : ContinuousOn (fun x => ((Z x).1.1, (Z x).1.2.1)) (Icc 0 X) := hpc.comp_continuousOn hZc
  have h0 : ((Y 0).1.1, (Y 0).1.2.1) = ((Z 0).1.1, (Z 0).1.2.1) := by rw [h1, h2]
  have heq := ODE_solution_unique_of_mem_Icc_right hlip hYc' hYv (fun _ _ => mem_univ _) hZc' hZv
    (fun _ _ => mem_univ _) h0
  intro x hx
  have := heq hx
  simp only [Prod.mk.injEq] at this
  exact this

/-- **Lipschitz dependence of the pulled-back depth on `c`**, uniformly on `[0, 1]`. -/
lemma pbD_lip {c₀ c x : ℝ} (hc₀ : 0 < c₀) (hc : c ∈ Icc (c₀ / 2) (2 * c₀)) (hx : x ∈ Icc (0 : ℝ) 1) :
    |pbD c x - pbD c₀ x| ≤ (2 / c₀ + 1 / 2) * (4 * c₀ * exp (2 * c₀)) * |c - c₀| := by
  rw [pbD_eq_depth, pbD_eq_depth]
  have hI : Icc (c₀ / 2) (2 * c₀) ⊆ Ioi 0 := fun c hc => lt_of_lt_of_le (by positivity) hc.1
  have hbd : ∀ c ∈ Icc (c₀ / 2) (2 * c₀), ‖∫ σ in x..1, WdC c σ‖ ≤
      (2 / c₀ + 1 / 2) * (4 * c₀ * exp (2 * c₀)) := by
    intro c hc
    have hc0 : 0 < c := hI hc
    obtain ⟨h1, h2⟩ := depthC_bounds hc0 hx
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    refine h2.trans (mul_le_mul ?_ ?_ (depth_nonneg hc0.le ⟨hx.1, hx.2⟩) (by positivity))
    · have : 1 / c ≤ 2 / c₀ := by
        rw [div_le_div_iff₀ hc0 hc₀]; linarith [hc.1]
      linarith
    · -- `depth(c, 1, x) ≤ ∫₀^1 W_c ≤ 2c e^{c}`
      have hd : depth c 1 x = ∫ σ in x..1, Wd c σ := by
        unfold depth Wint
        rw [intervalIntegral.integral_interval_sub_left ((continuous_Wd c).intervalIntegrable _ _)
          ((continuous_Wd c).intervalIntegrable _ _)]
      rw [hd]
      have hb : ∀ σ ∈ Set.uIoc x 1, ‖Wd c σ‖ ≤ 2 * c * exp c := by
        intro σ hσ
        rw [uIoc_of_le hx.2] at hσ
        have hσ0 : 0 ≤ σ := hx.1.trans hσ.1.le
        have hj0 := jPow_nonneg 0 (c * σ ^ 2)
        rw [Real.norm_eq_abs, Wd_eq_jPow, abs_of_nonneg (by positivity)]
        have hj := jPow_le_exp_abs 0 (c * σ ^ 2)
        have hs2 : σ ^ 2 ≤ 1 := by nlinarith [hσ.2]
        have he : exp |c * σ ^ 2| ≤ exp c := by
          apply exp_le_exp.mpr
          rw [abs_of_nonneg (by positivity)]; nlinarith
        calc 2 * c * σ * jPow 0 (c * σ ^ 2) ≤ 2 * c * 1 * exp c := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hσ.2 (by positivity)) (hj.trans he)
                (jPow_nonneg 0 _) (by positivity)
          _ = 2 * c * exp c := by ring
      have := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [Real.norm_eq_abs] at this
      have h3 : |1 - x| ≤ 1 := by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
      have h4 : 2 * c * exp c ≤ 4 * c₀ * exp (2 * c₀) := by
        apply mul_le_mul (by linarith [hc.2]) (exp_le_exp.mpr hc.2) (exp_pos _).le (by positivity)
      calc ∫ σ in x..1, Wd c σ ≤ |∫ σ in x..1, Wd c σ| := le_abs_self _
        _ ≤ 2 * c * exp c * |1 - x| := this
        _ ≤ 2 * c * exp c * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ 4 * c₀ * exp (2 * c₀) := by linarith
  have hmvt := (convex_Icc (c₀ / 2) (2 * c₀)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun c => depth c 1 x) (f' := fun c => ∫ σ in x..1, WdC c σ)
    (fun c _ => (hasDerivAt_depth_param c hx).hasDerivWithinAt) hbd
    (⟨by linarith, by linarith⟩ : c₀ ∈ Icc (c₀ / 2) (2 * c₀)) hc
  simpa [Real.norm_eq_abs] using hmvt

/-- **The family of nearby solutions with its Fréchet derivative.** For a `C¹` field and a
solution `y₀` on `[a, b]`, initial values `y0(r)` differentiable at `r₀` with `y0(r₀) = y₀(a)`
give solutions `y(·, r)` on `[a, b]` for `r` near `r₀`, Lipschitz in the initial value, equal to
`y₀` at `r₀`, differentiable at `r₀` with a continuous derivative `J` and a remainder that is
uniform on `[a, b]`. -/
theorem ode_family_frechet {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {a b : ℝ} (hab : a ≤ b)
    (hGc : Continuous fun p : ℝ × E => G p.1 p.2)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z) (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    {y₀ : ℝ → E} (hy₀c : ContinuousOn y₀ (Icc a b))
    (hy₀ : ∀ x ∈ Ico a b, HasDerivWithinAt y₀ (G x (y₀ x)) (Ici x) x)
    {y0 : V → E} {r₀ : V} {y0' : V →L[ℝ] E} (hy0 : HasFDerivAt y0 y0' r₀)
    (hy0r : y0 r₀ = y₀ a) :
    ∃ ρ > 0, ∃ Kc ≥ 0, ∃ y : ℝ → V → E, ∃ J : ℝ → (V →L[ℝ] E),
      (∀ r ∈ ball r₀ ρ, y a r = y0 r ∧ ContinuousOn (fun x => y x r) (Icc a b) ∧
        (∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x)) ∧
      (∀ x ∈ Icc a b, y x r₀ = y₀ x) ∧
      (∀ r ∈ ball r₀ ρ, ∀ r' ∈ ball r₀ ρ, ∀ x ∈ Icc a b,
        ‖y x r - y x r'‖ ≤ Kc * ‖y0 r - y0 r'‖) ∧
      (∀ x ∈ Icc a b, HasFDerivAt (fun r => y x r) (J x) r₀) ∧
      ContinuousOn J (Icc a b) ∧
      (∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ x ∈ Icc a b, ‖y x r - y x r₀ - J x (r - r₀)‖ ≤ c * ‖r - r₀‖) := by
  obtain ⟨ρ₁, hρ₁, K, hK, y, hy⟩ := ode_family_near hab hGc hDG hDGc hy₀c hy₀
    hy0.continuousAt hy0r
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₀c
  set R := |M₀| + 1 with hR
  have hy₀R : ∀ x ∈ Icc a b, ‖y₀ x‖ + 1 ≤ R := fun x hx => by
    have := hM₀ x hx; have := le_abs_self M₀; linarith
  obtain ⟨ρ₂, hρ₂, hρ₂y⟩ := Metric.continuousAt_iff.mp hy0.continuousAt (1 / (K + 1))
    (by positivity)
  set ρ := min ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hρ₂
  have hb1 : ∀ r ∈ ball r₀ ρ, r ∈ ball r₀ ρ₁ := fun r hr => ball_subset_ball (min_le_left _ _) hr
  -- the members stay in a ball
  set S := closedBall (0 : E) R with hS
  have hyS : ∀ r ∈ ball r₀ ρ, ∀ x ∈ Icc a b, y x r ∈ S := by
    intro r hr x hx
    have h1 := (hy r (hb1 r hr)).2.2.2 x hx
    have h2 : dist r r₀ < ρ₂ := lt_of_lt_of_le hr (min_le_right _ _)
    have h3 := hρ₂y h2
    rw [dist_eq_norm, hy0r] at h3
    have h4 : K * ‖y0 r - y₀ a‖ ≤ 1 := by
      have : K * ‖y0 r - y₀ a‖ ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left h3.le hK
      have : K * (1 / (K + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
      linarith
    rw [hS, mem_closedBall, dist_zero_right]
    have := norm_sub_norm_le (y x r) (y₀ x)
    linarith [hy₀R x hx]
  have hcpt : IsCompact (Icc a b ×ˢ S) := isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn hDGc.continuousOn
  set L := |L₀| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  have hDGb : ∀ x ∈ Icc a b, ∀ z ∈ S, ‖DG x z‖ ≤ L :=
    fun x hx z hz => (hL₀ (x, z) ⟨hx, hz⟩).trans (le_abs_self _)
  set Kc := exp (L * (b - a)) with hKc
  have hr₀ : r₀ ∈ ball r₀ ρ := mem_ball_self hρ0
  have hbase : ∀ x ∈ Icc a b, y x r₀ = y₀ x := by
    intro x hx
    have := (hy r₀ (hb1 r₀ hr₀)).2.2.2 x hx
    rw [hy0r, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hlipr : ∀ r ∈ ball r₀ ρ, ∀ r' ∈ ball r₀ ρ, ∀ x ∈ Icc a b,
      ‖y x r - y x r'‖ ≤ Kc * ‖y0 r - y0 r'‖ := by
    intro r hr r' hr' x hx
    obtain ⟨h0, hc, hd, -⟩ := hy r (hb1 r hr)
    obtain ⟨h0', hc', hd', -⟩ := hy r' (hb1 r' hr')
    have := ode_dist_le (convex_closedBall (0 : E) R) hL0 hDG hDGb hc hd (hyS r hr) hc' hd'
      (hyS r' hr') x hx
    rw [h0, h0'] at this
    refine this.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [hx.2]) hL0)) (norm_nonneg (y0 r - y0 r'))
  obtain ⟨J, -, hJd, hJf, hunif⟩ := ode_initial_fderiv hab hρ0 (convex_closedBall (0 : E) R)
    (isCompact_closedBall 0 R) hDG hDGc (fun r hr => ⟨(hy r (hb1 r hr)).2.1, (hy r (hb1 r hr)).2.2.1⟩)
    hyS (fun r hr => (hy r (hb1 r hr)).1) hy0
  refine ⟨ρ, hρ0, Kc, (exp_pos _).le, y, J, fun r hr => ⟨(hy r (hb1 r hr)).1,
    (hy r (hb1 r hr)).2.1, (hy r (hb1 r hr)).2.2.1⟩, hbase, hlipr, hJf,
    fun x hx => (hJd x hx).continuousAt.continuousWithinAt, hunif⟩

end ThermoBlowup
