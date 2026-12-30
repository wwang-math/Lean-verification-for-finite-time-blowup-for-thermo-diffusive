/-
Copyright (c) 2026. All rights reserved.

# Lemma `rc9:reg`(a), (b): the profile objects as `C¹` functions of the parameter

* `toLpOU_C1`: pointwise `C¹` families with polynomial envelopes are `C¹` in every Gaussian `L²` space;
* `JointC1`, **`profile_joint`**: `(β, x) ↦ (f, f', w₀, w₀')` is continuous together with its derivative in
  `β`.
-/
import ThermoBlowup.RegBounds

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-! ### `C¹` families in the Gaussian spaces -/

/-- **Pointwise `C¹` families with polynomial envelopes are `C¹` in `L²(e^{−bx²/2}dx)`**, for every
`b > 0`. -/
theorem toLpOU_C1 {b : ℝ} (hb : 0 < b) {k : ℕ} {f fd : ℝ → ℝ → ℝ} {β₀ δ A : ℝ}
    (hm : ∀ β ∈ ball β₀ δ, ContinuousOn (f β) (Ici 0))
    (hm' : ∀ β ∈ ball β₀ δ, ContinuousOn (fd β) (Ici 0))
    (hb0 : ∀ β ∈ ball β₀ δ, ∀ x, 0 < x → |f β x| ≤ A * (1 + x) ^ k)
    (hb1 : ∀ β ∈ ball β₀ δ, ∀ x, 0 < x → |fd β x| ≤ A * (1 + x) ^ k)
    (hd : ∀ β ∈ ball β₀ δ, ∀ x, 0 < x → HasDerivAt (fun t => f t x) (fd β x) β)
    (hc : ∀ β ∈ ball β₀ δ, ∀ x, 0 < x → ContinuousAt (fun t => fd t x) β) :
    ∀ β ∈ ball β₀ δ,
      HasDerivAt (fun t => R10.toLpOU b (fun x => (f t x : ℂ)))
        (R10.toLpOU b (fun x => (fd β x : ℂ))) β ∧
      ContinuousAt (fun t => R10.toLpOU b (fun x => (fd t x : ℂ))) β := by
  classical
  have := isFiniteMeasure_ouMeasure hb
  intro β hβ
  have hA : 0 ≤ A := by
    have h1 := (abs_nonneg _).trans (hb0 β hβ 1 one_pos)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun t x => if t ∈ ball β₀ δ ∧ 0 < x then (f t x : ℂ) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → ℝ → ℂ,
      F' = fun t x => if t ∈ ball β₀ δ ∧ 0 < x then (fd t x : ℂ) else 0 := ⟨_, rfl⟩
  -- square integrability
  have hmem0 : ∀ {g : ℝ → ℝ → ℝ}, (∀ t ∈ ball β₀ δ, ContinuousOn (g t) (Ici 0)) →
      (∀ t ∈ ball β₀ δ, ∀ x, 0 < x → |g t x| ≤ A * (1 + x) ^ k) → ∀ t ∈ ball β₀ δ,
      MemLp (fun x => (g t x : ℂ)) 2 (ouMeasure b) := fun hg1 hg2 t ht =>
    memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn (hg1 t ht))
      (hg2 t ht))
  have hmem : ∀ {g : ℝ → ℝ → ℝ}, (∀ t ∈ ball β₀ δ, ContinuousOn (g t) (Ici 0)) →
      (∀ t ∈ ball β₀ δ, ∀ x, 0 < x → |g t x| ≤ A * (1 + x) ^ k) → ∀ t,
      MemLp (fun x => if t ∈ ball β₀ δ ∧ 0 < x then (g t x : ℂ) else 0) 2 (ouMeasure b) := by
    intro g hg1 hg2 t
    by_cases ht : t ∈ ball β₀ δ
    · refine (memLp_congr_ae ((ae_pos_ouMeasure b).mono fun x hx => ?_)).mpr (hmem0 hg1 hg2 t ht)
      show (if t ∈ ball β₀ δ ∧ 0 < x then (g t x : ℂ) else 0) = _
      rw [ite_eq_left ⟨ht, hx⟩]
    · have e : (fun x => if t ∈ ball β₀ δ ∧ 0 < x then (g t x : ℂ) else 0) = fun _ => 0 := by
        funext x; rw [ite_eq_right fun h => ht h.1]
      rw [e]; exact MemLp.zero
  have hFm : ∀ t, MemLp (F t) 2 (ouMeasure b) := fun t => by rw [hF]; exact hmem hm hb0 t
  have hFm' : ∀ t, MemLp (F' t) 2 (ouMeasure b) := fun t => by rw [hF']; exact hmem hm' hb1 t
  -- the common envelope
  have hg : Integrable (fun x => (A * (1 + |x|) ^ k) ^ 2) (ouMeasure b) := by
    have h1 : MemLp (fun x : ℝ => A * (1 + |x|) ^ k) 2 (ouMeasure b) :=
      memLp_of_poly_growth hb (by fun_prop) (C := A) (k := k) fun x hx => by
        rw [abs_of_pos hx, abs_of_nonneg (by positivity)]
    exact h1.integrable_sq
  have key := lp_C1_of_dominated (μ := ouMeasure b) (F := F) (F' := F')
    (g := fun x => A * (1 + |x|) ^ k) (β₀ := β₀) (δ := δ) hFm hFm' (fun x t ht => ?_)
    (fun x t ht => ?_) (fun x t ht => ?_) hg β hβ
  · obtain ⟨k1, k2⟩ := key
    have e1 : ∀ t ∈ ball β₀ δ, (hFm t).toLp (F t) = R10.toLpOU b (fun x => (f t x : ℂ)) := by
      intro t ht
      rw [R10.toLpOU_eq_of_memLp (hmem0 hm hb0 t ht)]
      refine (MemLp.toLp_eq_toLp_iff _ _).mpr ((ae_pos_ouMeasure b).mono fun x hx => ?_)
      rw [hF]; exact ite_eq_left ⟨ht, hx⟩
    have e2 : ∀ t ∈ ball β₀ δ, (hFm' t).toLp (F' t) = R10.toLpOU b (fun x => (fd t x : ℂ)) := by
      intro t ht
      rw [R10.toLpOU_eq_of_memLp (hmem0 hm' hb1 t ht)]
      refine (MemLp.toLp_eq_toLp_iff _ _).mpr ((ae_pos_ouMeasure b).mono fun x hx => ?_)
      rw [hF']; exact ite_eq_left ⟨ht, hx⟩
    have hnb : ball β₀ δ ∈ 𝓝 β := isOpen_ball.mem_nhds hβ
    constructor
    · rw [e2 β hβ] at k1
      exact k1.congr_of_eventuallyEq (eventually_of_mem hnb fun t ht => (e1 t ht).symm)
    · exact k2.congr (eventually_of_mem hnb fun t ht => e2 t ht)
  · -- pointwise derivatives
    have hnb : ball β₀ δ ∈ 𝓝 t := isOpen_ball.mem_nhds ht
    rw [hF, hF']
    by_cases hx : 0 < x
    · have h1 : HasDerivAt (fun s => ((f s x : ℝ) : ℂ)) (fd t x : ℂ) t := (hd t ht x hx).ofReal_comp
      show HasDerivAt _ (if t ∈ ball β₀ δ ∧ 0 < x then (fd t x : ℂ) else 0) t
      rw [ite_eq_left ⟨ht, hx⟩]
      exact h1.congr_of_eventuallyEq (eventually_of_mem hnb fun s hs => ite_eq_left ⟨hs, hx⟩)
    · show HasDerivAt _ (if t ∈ ball β₀ δ ∧ 0 < x then (fd t x : ℂ) else 0) t
      rw [ite_eq_right fun h => hx h.2]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ite_eq_right fun h => hx h.2)
  · have hnb : ball β₀ δ ∈ 𝓝 t := isOpen_ball.mem_nhds ht
    rw [hF']
    by_cases hx : 0 < x
    · have h1 : ContinuousAt (fun s => ((fd s x : ℝ) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp (hc t ht x hx)
      exact h1.congr (eventually_of_mem hnb fun s hs => (ite_eq_left ⟨hs, hx⟩).symm)
    · have e : (fun s => (if s ∈ ball β₀ δ ∧ 0 < x then (fd s x : ℂ) else 0)) = fun _ => 0 := by
        funext s; exact ite_eq_right fun h => hx h.2
      show ContinuousAt (fun s => (if s ∈ ball β₀ δ ∧ 0 < x then (fd s x : ℂ) else 0)) t
      rw [e]; exact continuousAt_const
  · rw [hF']
    show ‖(if t ∈ ball β₀ δ ∧ 0 < x then (fd t x : ℂ) else 0)‖ ≤ _
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.2]
      exact hb1 t ht x h.2
    · rw [norm_zero]; positivity

/-! ### Joint continuity of the profile and of its parameter derivative -/

/-- `g(β, x)` is continuous on `(β₁, ∞) × [0, ∞)` together with its derivative in `β`. -/
def JointC1 (β₁ : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ioi β₁ ×ˢ Ici 0) ∧
    (∀ β, β₁ < β → ∀ x, 0 ≤ x → HasDerivAt (fun t => g t x) (deriv (fun t => g t x) β) β) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => g t p.2) p.1) (Ioi β₁ ×ˢ Ici 0)

lemma JointC1.mono {β₁ β₂ : ℝ} {g : ℝ → ℝ → ℝ} (h : JointC1 β₁ g) (hβ : β₁ ≤ β₂) : JointC1 β₂ g :=
  ⟨h.1.mono (prod_mono (Ioi_subset_Ioi hβ) Subset.rfl), fun β h1 => h.2.1 β (lt_of_le_of_lt hβ h1),
    h.2.2.mono (prod_mono (Ioi_subset_Ioi hβ) Subset.rfl)⟩

/-- `C¹` families in `C([0, X])` for every `X` are jointly `C¹`. -/
lemma jointC1_of_bcf {β₁ : ℝ} {g : ℝ → ℝ → ℝ}
    {G : (X : ℝ) → ℝ → BoundedContinuousFunction (Icc (0 : ℝ) X) ℝ}
    (hG : ∀ X, 0 ≤ X → ∀ β, β₁ < β → ContDiffAt ℝ 1 (G X) β)
    (hval : ∀ X, 0 ≤ X → ∀ β, β₁ < β → ∀ x : Icc (0 : ℝ) X, G X β x = g β x) : JointC1 β₁ g := by
  -- the pointwise derivative is the value of the derivative in `C([0, X])`
  have hder : ∀ X, 0 ≤ X → ∀ β, β₁ < β → ∀ x : Icc (0 : ℝ) X,
      HasDerivAt (fun t => g t x) (deriv (G X) β x) β := by
    intro X hX β hβ x
    have h1 : HasDerivAt (G X) (deriv (G X) β) β :=
      ((hG X hX β hβ).differentiableAt one_ne_zero).hasDerivAt
    have h2 := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt β h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hβ] with t ht
    exact (hval X hX t ht x).symm
  have hcd : ∀ X, 0 ≤ X → ∀ β, β₁ < β → ContinuousAt (deriv (G X)) β := fun X hX β hβ =>
    (eventually_of_contDiffAt_one (hG X hX β hβ)).self_of_nhds.2
  -- a joint continuity statement through the projection onto `[0, X]`
  have joint : ∀ (H : (X : ℝ) → ℝ → BoundedContinuousFunction (Icc (0 : ℝ) X) ℝ) (h : ℝ → ℝ → ℝ),
      (∀ X, 0 ≤ X → ∀ β, β₁ < β → ContinuousAt (H X) β) →
      (∀ X, 0 ≤ X → ∀ β, β₁ < β → ∀ x : Icc (0 : ℝ) X, H X β x = h β x) →
      ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Ioi β₁ ×ˢ Ici 0) := by
    intro H h hH hv p hp
    obtain ⟨hp1, hp2⟩ := hp
    have hp1' : β₁ < p.1 := hp1
    have hp2' : 0 ≤ p.2 := hp2
    have hX : 0 ≤ p.2 + 1 := by linarith
    have c1 : ContinuousAt (fun q : ℝ × ℝ => (H (p.2 + 1) q.1, projIcc 0 (p.2 + 1) hX q.2)) p :=
      ((hH (p.2 + 1) hX p.1 hp1').comp continuousAt_fst).prodMk
        (continuous_projIcc.continuousAt.comp continuousAt_snd)
    have c2 : ContinuousAt (fun q : ℝ × ℝ => H (p.2 + 1) q.1 (projIcc 0 (p.2 + 1) hX q.2)) p :=
      (continuous_eval (F := BoundedContinuousFunction (Icc (0 : ℝ) (p.2 + 1)) ℝ)).continuousAt.comp c1
    refine c2.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝[Ioi β₁ ×ˢ Ici 0] p, q.2 < p.2 + 1 :=
        (continuousAt_snd.eventually (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, h3] with q hq hq2
      have hq1 : β₁ < q.1 := hq.1
      have hq3 : 0 ≤ q.2 := hq.2
      rw [projIcc_of_mem hX ⟨hq3, hq2.le⟩, hv (p.2 + 1) hX q.1 hq1]
    · rw [projIcc_of_mem hX ⟨hp2', by linarith⟩, hv (p.2 + 1) hX p.1 hp1']
  refine ⟨joint G g (fun X hX β hβ => (hG X hX β hβ).continuousAt) hval, fun β hβ x hx => ?_,
    joint (fun X => deriv (G X)) (fun β x => deriv (fun t => g t x) β) hcd
      fun X hX β hβ x => (hder X hX β hβ x).deriv.symm⟩
  exact (hder x hx β hβ ⟨x, hx, le_rfl⟩).differentiableAt.hasDerivAt

/-- **Lemma `rc9:reg`(b), first assertion**: `(β, x) ↦ (f, f', w₀, w₀')` is continuous on
`(β₁, ∞) × [0, ∞)` together with its derivative in `β`. -/
theorem profile_joint {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ,
    JointC1 β₁ (Dyn.profF ν) ∧ JointC1 β₁ (Dyn.profF' ν) ∧ JointC1 β₁ (Dyn.profW ν) ∧
      JointC1 β₁ (Dyn.profW' ν) := by
  obtain ⟨β₁, h1⟩ := ProfileC1.refProfile_Icc_contDiffAt canonColdFamily
  obtain ⟨β₂, h2⟩ := steady_profile_family canonColdFamily
  have hS : ∀ β, max β₁ β₂ < β → _ := fun β hβ => h2 β ((le_max_right _ _).trans hβ.le) ν hν
  have hC : ∀ X : ℝ, 0 ≤ X → ∀ β, max β₁ β₂ < β → _ := fun X hX β hβ =>
    h1 β ((le_max_left _ _).trans hβ.le) ν hν X hX
  refine ⟨max β₁ β₂, ?_, ?_, ?_, ?_⟩
  · refine jointC1_of_bcf (G := fun X => ProfileC1.refFBcfIcc canonK canonK' ν X)
      (fun X hX β hβ => (hC X hX β hβ).1) fun X hX β hβ x => ?_
    have hc : ContinuousOn (ProfileC1.refF canonK canonK' ν β) (Icc 0 X) := fun y hy =>
      ((hS β hβ).hasDerivAt_f hy.1).continuousAt.continuousWithinAt
    have e : Dyn.profF ν β x = ProfileC1.refF canonK canonK' ν β x := by
      unfold Dyn.profF; rw [abs_of_nonneg x.2.1]; rfl
    rw [e]; unfold ProfileC1.refFBcfIcc; rw [dite_eq_left hc]; rfl
  · refine jointC1_of_bcf (G := fun X => ProfileC1.refF'BcfIcc canonK canonK' ν X)
      (fun X hX β hβ => (hC X hX β hβ).2.1) fun X hX β hβ x => ?_
    have hc : ContinuousOn (ProfileC1.refF' canonK canonK' ν β) (Icc 0 X) := fun y hy =>
      ((hS β hβ).hasDerivAt_f' hy.1).continuousAt.continuousWithinAt
    have e : Dyn.profF' ν β x = ProfileC1.refF' canonK canonK' ν β x := by
      unfold Dyn.profF'; simp only [show (0 : ℝ) ≤ x from x.2.1, ↓reduceIte]; rfl
    rw [e]; unfold ProfileC1.refF'BcfIcc; rw [dite_eq_left hc]; rfl
  · refine jointC1_of_bcf (G := fun X => ProfileC1.refWBcfIcc canonK canonK' ν X)
      (fun X hX β hβ => (hC X hX β hβ).2.2.1) fun X hX β hβ x => ?_
    have hc : ContinuousOn (ProfileC1.refW canonK canonK' ν β) (Icc 0 X) := fun y hy =>
      ((hS β hβ).hasDerivAt_w hy.1).continuousAt.continuousWithinAt
    have e : Dyn.profW ν β x = ProfileC1.refW canonK canonK' ν β x := by
      unfold Dyn.profW; rw [abs_of_nonneg x.2.1]; rfl
    rw [e]; unfold ProfileC1.refWBcfIcc; rw [dite_eq_left hc]; rfl
  · refine jointC1_of_bcf (G := fun X => ProfileC1.refW'BcfIcc canonK canonK' ν X)
      (fun X hX β hβ => (hC X hX β hβ).2.2.2.1) fun X hX β hβ x => ?_
    have hc : ContinuousOn (ProfileC1.refW' canonK canonK' ν β) (Icc 0 X) := fun y hy =>
      ((hS β hβ).hasDerivAt_w' hy.1).continuousAt.continuousWithinAt
    have e : Dyn.profW' ν β x = ProfileC1.refW' canonK canonK' ν β x := by
      unfold Dyn.profW'; simp only [show (0 : ℝ) ≤ x from x.2.1, ↓reduceIte]; rfl
    rw [e]; unfold ProfileC1.refW'BcfIcc; rw [dite_eq_left hc]; rfl

end ThermoBlowup.Reg
