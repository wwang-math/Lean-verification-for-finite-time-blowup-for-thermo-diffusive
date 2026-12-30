/-
Copyright (c) 2026. All rights reserved.

# The localized field along the chart as a `C¹` curve in the Gaussian spaces

* `JC1`: functions of `(t, x)` that are continuous on `I × [0, ∞)` with their time derivative; closure
  under sums, products, composition with the profile and with the physical solution;
* `JC1.curve`: such a function with locally uniform compact support is a `C¹` curve in `L²(e^{−bx²/2})`;
* `chart_scalars_C1`: the chart scalars `q`, `λ`, `Θ`, `𝒲_h`, `b` have continuous derivatives;
* **`aug_field_curve`**: `U = χ(λx)Z + bF_a` is a differentiable curve in `L²(e^{−a_*x²/2})²` for every
  `a_* > 0`, with the pointwise time derivative.
-/
import ThermoBlowup.ExactModes
import ThermoBlowup.DynInitialScale
import ThermoBlowup.DynCutIdentity

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-! ### Functions of time and space -/

lemma mapsFst (I : Set ℝ) : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (I ×ˢ Ici (0 : ℝ)) I := fun _ hq => hq.1

/-- `g(t, x)` is continuous on `I × [0, ∞)` together with its time derivative `gd`. -/
structure JC1 (I : Set ℝ) (g gd : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (I ×ˢ Ici 0)
  der : ∀ t ∈ I, ∀ x, 0 ≤ x → HasDerivAt (fun r => g r x) (gd t x) t
  contD : ContinuousOn (fun p : ℝ × ℝ => gd p.1 p.2) (I ×ˢ Ici 0)

namespace JC1

variable {I : Set ℝ} {g gd h hd : ℝ → ℝ → ℝ}

lemma add (hg : JC1 I g gd) (hh : JC1 I h hd) :
    JC1 I (fun t x => g t x + h t x) (fun t x => gd t x + hd t x) :=
  ⟨hg.cont.add hh.cont, fun t ht x hx => (hg.der t ht x hx).add (hh.der t ht x hx),
    hg.contD.add hh.contD⟩

lemma sub (hg : JC1 I g gd) (hh : JC1 I h hd) :
    JC1 I (fun t x => g t x - h t x) (fun t x => gd t x - hd t x) :=
  ⟨hg.cont.sub hh.cont, fun t ht x hx => (hg.der t ht x hx).sub (hh.der t ht x hx),
    hg.contD.sub hh.contD⟩

lemma mul (hg : JC1 I g gd) (hh : JC1 I h hd) :
    JC1 I (fun t x => g t x * h t x) (fun t x => gd t x * h t x + g t x * hd t x) :=
  ⟨hg.cont.mul hh.cont, fun t ht x hx => (hg.der t ht x hx).mul (hh.der t ht x hx),
    (hg.contD.mul hh.cont).add (hg.cont.mul hh.contD)⟩

/-- Functions of time only. -/
lemma time {r r' : ℝ → ℝ} (h : ∀ t ∈ I, HasDerivAt r (r' t) t) (hc : ContinuousOn r' I) :
    JC1 I (fun t _ => r t) (fun t _ => r' t) := by
  have hr : ContinuousOn r I := fun t ht => (h t ht).continuousAt.continuousWithinAt
  exact ⟨hr.comp continuousOn_fst (mapsFst I), fun t ht x _ => h t ht,
    hc.comp continuousOn_fst (mapsFst I)⟩

/-- Profile functions along a `C¹` parameter curve. -/
lemma param {β₁ : ℝ} {p : ℝ → ℝ → ℝ} (hp : JointC1 β₁ p) {β β' : ℝ → ℝ}
    (hβ : ∀ t ∈ I, HasDerivAt β (β' t) t) (hβ' : ContinuousOn β' I) (hb : ∀ t ∈ I, β₁ < β t) :
    JC1 I (fun t x => p (β t) x) (fun t x => deriv (fun r => p r x) (β t) * β' t) := by
  have hr : ContinuousOn β I := fun t ht => (hβ t ht).continuousAt.continuousWithinAt
  have hm : MapsTo (fun q : ℝ × ℝ => (β q.1, q.2)) (I ×ˢ Ici 0) (Ioi β₁ ×ˢ Ici 0) :=
    fun q hq => ⟨hb q.1 hq.1, hq.2⟩
  have hc : ContinuousOn (fun q : ℝ × ℝ => (β q.1, q.2)) (I ×ˢ Ici 0) :=
    (hr.comp continuousOn_fst (mapsFst I)).prodMk continuousOn_snd
  refine ⟨hp.1.comp hc hm, fun t ht x hx => ?_, (hp.2.2.comp hc hm).mul
    (hβ'.comp continuousOn_fst (mapsFst I))⟩
  exact HasDerivAt.comp (h₂ := fun r => p r x) t (hp.2.1 (β t) (hb t ht) x hx) (hβ t ht)

/-- The physical solution along the chart: `F(τ(t), λ(t)x)`. -/
lemma phys {F : ℝ → ℝ → ℝ} {τmax : ℝ}
    (hd : ∀ τ ∈ Ioo 0 τmax, ∀ X, DifferentiableAt ℝ (fun t => F t X) τ)
    (hs : ∀ τ ∈ Ioo 0 τmax, ContDiff ℝ 2 (F τ))
    (hc0 : ContinuousOn (Function.uncurry F) (Ico 0 τmax ×ˢ univ))
    (hc1 : ContinuousOn (Function.uncurry (dTime F)) (Ioo 0 τmax ×ˢ univ))
    (hc2 : ContinuousOn (Function.uncurry (dSpace F)) (Ioo 0 τmax ×ˢ univ))
    {τ τ' l l' : ℝ → ℝ} (hτ : ∀ t ∈ I, HasDerivAt τ (τ' t) t) (hτ' : ContinuousOn τ' I)
    (hl : ∀ t ∈ I, HasDerivAt l (l' t) t) (hl' : ContinuousOn l' I)
    (hm : ∀ t ∈ I, τ t ∈ Ioo 0 τmax) :
    JC1 I (fun t x => F (τ t) (l t * x))
      (fun t x => dTime F (τ t) (l t * x) * τ' t + dSpace F (τ t) (l t * x) * (l' t * x)) := by
  have cτ : ContinuousOn τ I := fun t ht => (hτ t ht).continuousAt.continuousWithinAt
  have cl : ContinuousOn l I := fun t ht => (hl t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun q : ℝ × ℝ => (τ q.1, l q.1 * q.2)) (I ×ˢ Ici 0) :=
    (cτ.comp continuousOn_fst (mapsFst I)).prodMk
      ((cl.comp continuousOn_fst (mapsFst I)).mul continuousOn_snd)
  have hm' : MapsTo (fun q : ℝ × ℝ => (τ q.1, l q.1 * q.2)) (I ×ˢ Ici 0) (Ioo 0 τmax ×ˢ univ) :=
    fun q hq => ⟨hm q.1 hq.1, mem_univ _⟩
  have hS : IsOpen (Ioo 0 τmax ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨(hc0.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)).comp hc hm', fun t ht x _ => ?_, ?_⟩
  · exact uncurry_comp_hasDerivAt (U := F) (Ut := dTime F) (Ux := dSpace F) hS
      (fun p hp => (hd p.1 hp.1 p.2).hasDerivAt)
      (fun p hp => ((hs p.1 hp.1).differentiable (by norm_num) p.2).hasDerivAt) hc1 hc2 (hτ t ht)
      ((hl t ht).mul_const x) (hm' (x := (t, x)) ⟨ht, mem_Ici.mpr (by assumption)⟩)
  · exact ((hc1.comp hc hm').mul (hτ'.comp continuousOn_fst (mapsFst I))).add
      ((hc2.comp hc hm').mul ((hl'.comp continuousOn_fst (mapsFst I)).mul continuousOn_snd))

/-- The physical cutoff along the chart: `χ(λ(t)x)`. -/
lemma cut {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {l l' : ℝ → ℝ} (hl : ∀ t ∈ I, HasDerivAt l (l' t) t)
    (hl' : ContinuousOn l' I) :
    JC1 I (fun t x => χ (l t * x)) (fun t x => deriv χ (l t * x) * (l' t * x)) := by
  have cl : ContinuousOn l I := fun t ht => (hl t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun q : ℝ × ℝ => l q.1 * q.2) (I ×ˢ Ici 0) :=
    (cl.comp continuousOn_fst (mapsFst I)).mul continuousOn_snd
  refine ⟨hχ.continuous.comp_continuousOn hc, fun t ht x _ => ?_,
    ((hχ.continuous_deriv le_rfl).comp_continuousOn hc).mul
      ((hl'.comp continuousOn_fst (mapsFst I)).mul continuousOn_snd)⟩
  exact ((hχ.differentiable one_ne_zero _).hasDerivAt).comp t ((hl t ht).mul_const x)

/-- **A `C¹` field with locally uniform compact support is a `C¹` curve in the Gaussian space.** -/
theorem curve (hI : IsOpen I) (hg : JC1 I g gd) {s : ℝ} (hs : s ∈ I) {X₀ : ℝ}
    (hsupp : ∀ᶠ t in 𝓝 s, ∀ x, X₀ < x → g t x = 0 ∧ gd t x = 0) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t => R10.toLpOU b (fun x => (g t x : ℂ))) (R10.toLpOU b (fun x => (gd s x : ℂ))) s ∧
      ContinuousAt (fun t => R10.toLpOU b (fun x => (gd t x : ℂ))) s := by
  obtain ⟨δ₀, hδ₀, h1⟩ := Metric.eventually_nhds_iff.mp (hsupp.and (hI.mem_nhds hs))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = δ₀ / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hsub : ∀ t ∈ closedBall s δ, (∀ x, X₀ < x → g t x = 0 ∧ gd t x = 0) ∧ t ∈ I := fun t ht =>
    h1 (lt_of_le_of_lt (mem_closedBall.mp ht) (by rw [hδ]; linarith))
  have hK : IsCompact (closedBall s δ ×ˢ Icc 0 (max X₀ 0)) := (isCompact_closedBall s δ).prod isCompact_Icc
  have hKs : closedBall s δ ×ˢ Icc 0 (max X₀ 0) ⊆ I ×ˢ Ici 0 := fun p hp => ⟨(hsub p.1 hp.1).2, hp.2.1⟩
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hg.cont.mono hKs)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hg.contD.mono hKs)
  have hsec : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (I ×ˢ Ici 0) →
      ∀ t ∈ I, ContinuousOn (f t) (Ici 0) := fun hf t ht =>
    hf.comp (f := fun x : ℝ => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  have hbd : ∀ {f : ℝ → ℝ → ℝ} {M : ℝ}, (∀ p ∈ closedBall s δ ×ˢ Icc 0 (max X₀ 0), ‖f p.1 p.2‖ ≤ M) →
      (∀ t ∈ closedBall s δ, ∀ x, X₀ < x → f t x = 0) → ∀ t ∈ ball s δ, ∀ x, 0 < x →
        |f t x| ≤ max |A| |B| * (1 + x) ^ 0 ∨ |f t x| ≤ |M| := by
    intro f M hM hz t ht x hx
    right
    rcases le_or_gt x X₀ with h2 | h2
    · exact (hM (t, x) ⟨ball_subset_closedBall ht, hx.le, h2.trans (le_max_left _ _)⟩).trans (le_abs_self M)
    · rw [hz t (ball_subset_closedBall ht) x h2, abs_zero]; exact abs_nonneg _
  have hb0 : ∀ t ∈ ball s δ, ∀ x, 0 < x → |g t x| ≤ max |A| |B| * (1 + x) ^ 0 := by
    intro t ht x hx
    rcases hbd hA (fun t ht x hx => ((hsub t ht).1 x hx).1) t ht x hx with h | h
    · exact h
    · rw [pow_zero, mul_one]; exact h.trans (le_max_left _ _)
  have hb1 : ∀ t ∈ ball s δ, ∀ x, 0 < x → |gd t x| ≤ max |A| |B| * (1 + x) ^ 0 := by
    intro t ht x hx
    rcases hbd hB (fun t ht x hx => ((hsub t ht).1 x hx).2) t ht x hx with h | h
    · exact h
    · rw [pow_zero, mul_one]; exact h.trans (le_max_right _ _)
  have hin : ∀ t ∈ ball s δ, t ∈ I := fun t ht => (hsub t (ball_subset_closedBall ht)).2
  refine toLpOU_C1 hb (β₀ := s) (δ := δ) (fun t ht => hsec hg.cont t (hin t ht))
    (fun t ht => hsec hg.contD t (hin t ht)) hb0 hb1 (fun t ht x hx => hg.der t (hin t ht) x hx.le)
    (fun t ht x hx => ?_) s (mem_ball_self hδ0)
  have h2 : ContinuousOn (fun r => gd r x) I :=
    hg.contD.comp (f := fun r : ℝ => (r, x)) (by fun_prop) fun r hr => ⟨hr, hx.le⟩
  exact h2.continuousAt (hI.mem_nhds (hin t ht))

end JC1

/-! ### The chart scalars -/

/-- The chart scalars of a trajectory with continuous phase velocity: `q`, `λ`, `Θ`, `𝒲_h`, `b` and `β`, `τ`
have continuous derivatives on the open interval. -/
theorem chart_scalars_C1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ContinuousOn (deriv y.h) (Ioo s₀ s₁) →
      (∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ 0 < y.K t ∧
        2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t)) →
      ContinuousOn (fun t => (y.state t).speedE ν ρ) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).eps ν ρ) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => y.cVel ν t) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => (y.state t).lam ρ) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => refA ν (y.β t)) (Ioo s₀ s₁) ∧
      ContinuousOn (fun t => calWdot (y.β t)) (Ioo s₀ s₁) ∧
      ∀ t ∈ Ioo s₀ s₁,
        HasDerivAt (fun r => (y.state r).q) ((y.state t).eps ν ρ * (y.state t).q) t ∧
        HasDerivAt (fun r => (y.state r).lam ρ)
          (-((refA ν (y.β t) + y.cVel ν t) * (y.state t).lam ρ)) t ∧
        HasDerivAt (fun r => (y.state r).Theta ρ)
          (1 / ((ρ : ℝ) - 1) * (y.state t).eps ν ρ * (y.state t).Theta ρ) t ∧
        HasDerivAt (fun r => (y.state r).Wh)
          (calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * deriv y.h t) t ∧
        HasDerivAt (fun r => (y.state r).b) ((y.state t).A * deriv y.h t) t ∧
        HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := by
  obtain ⟨β₁, ⟨hA, hM, -⟩, -⟩ := scale_locally_bounded hν
  refine ⟨max β₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), ?_⟩
  intro F₀ T₀ τmax F T y s₀ s₁ hctx hdh H
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hb : ∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ 1 < y.β t ∧ 0 < y.β t := fun t ht => by
    have h1 := (H t ht).1
    have h2 := (le_max_right β₁ 2).trans_lt h1
    exact ⟨(le_max_left _ _).trans_lt h1, by linarith, by linarith⟩
  have sub := Ioo_subset_Icc_self (a := s₀) (b := s₁)
  have cβ := hctx.cont_β.mono sub
  have cK := hctx.cont_K.mono sub
  have ch := hctx.cont_h.mono sub
  have cA : ContinuousOn (fun s => (y.state s).A) (Ioo s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ch)
  have ca : ContinuousOn (fun s => refA ν (y.β s)) (Ioo s₀ s₁) :=
    hA.continuousOn.comp cβ fun t ht => (hb t ht).1.le
  have cμ : ContinuousOn (fun s => refMu ν (y.β s)) (Ioo s₀ s₁) :=
    hM.continuousOn.comp cβ fun t ht => (hb t ht).1.le
  have cB : ContinuousOn (fun s => (y.state s).B ρ) (Ioo s₀ s₁) := by
    intro s hs
    have hρK : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 (H s hs).2.1
    show ContinuousWithinAt (fun s => (y.β s / (ρ * y.K s)) ^ pExp ρ) (Ioo s₀ s₁) s
    exact ((cβ s hs).div (continuousWithinAt_const.mul (cK s hs)) hρK.ne').rpow_const
      (Or.inl (div_pos (hb s hs).2.2 hρK).ne')
  have cW : ContinuousOn (fun s => calWdot (y.β s)) (Ioo s₀ s₁) := by
    intro s hs
    exact continuousWithinAt_const.add (continuousWithinAt_const.div
      ((cβ s hs).log (hb s hs).2.2.ne') (Real.log_pos (hb s hs).2.1).ne')
  have hden : ∀ s ∈ Ioo s₀ s₁, pExp ρ * (y.state s).B ρ - calWdot (y.β s) ≠ 0 := by
    intro s hs
    have h1 := (H s hs).2.2
    have h2 := calWdot_pos (hb s hs).2.1
    exact ne_of_gt (by show 0 < pExp ρ * chartB ρ (y.β s) (y.K s) - calWdot (y.β s); linarith)
  have cE : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Ioo s₀ s₁) :=
    (cA.mul ((continuousOn_const.mul ca).sub ((continuousOn_const.mul cB).mul cμ))).div
      ((continuousOn_const.mul cB).sub cW) hden
  have cε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Ioo s₀ s₁) := cE.add (cA.mul cμ)
  have cb : ContinuousOn (fun s => (y.state s).b) (Ioo s₀ s₁) := (cA.sub continuousOn_const).div_const 2
  have cc : ContinuousOn (fun t => y.cVel ν t) (Ioo s₀ s₁) := ((continuousOn_const.mul ca).mul cb).sub hdh
  have main : ∀ t ∈ Ioo s₀ s₁,
      HasDerivAt (fun r => (y.state r).q) ((y.state t).eps ν ρ * (y.state t).q) t ∧
      HasDerivAt (fun r => (y.state r).lam ρ)
        (-((refA ν (y.β t) + y.cVel ν t) * (y.state t).lam ρ)) t ∧
      HasDerivAt (fun r => (y.state r).Theta ρ)
        (1 / ((ρ : ℝ) - 1) * (y.state t).eps ν ρ * (y.state t).Theta ρ) t ∧
      HasDerivAt (fun r => (y.state r).Wh)
        (calWdot (y.β t) * (y.state t).speedE ν ρ + 2 * deriv y.h t) t ∧
      HasDerivAt (fun r => (y.state r).b) ((y.state t).A * deriv y.h t) t ∧
      HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := by
    intro t ht
    obtain ⟨-, hK0, hBW⟩ := H t ht
    obtain ⟨-, hβ1, hβ0⟩ := hb t ht
    have hdt : HasDerivAt y.h (deriv y.h t) t := (hctx.dh t ht).hasDerivAt
    have hdβ : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := hctx.dβ t ht
    obtain ⟨hq, hlam, -, -⟩ := chart_derivs (ν := ν) hρ y hβ1 hK0 hBW (hctx.dβ t ht) (hctx.dK t ht) hdt
    refine ⟨hq, hlam, ?_, ?_, ?_, hdβ⟩
    · have hq0 : 0 < y.β t / y.K t := div_pos hβ0 hK0
      have hX0 : 0 < y.β t / ((ρ : ℝ) * y.K t) := div_pos hβ0 (mul_pos hρ0 hK0)
      have hX : HasDerivAt (fun r => y.β r / ((ρ : ℝ) * y.K r))
          ((y.state t).eps ν ρ * (y.β t / ((ρ : ℝ) * y.K t))) t := by
        have e : (fun r => y.β r / ((ρ : ℝ) * y.K r)) = fun r => (y.β r / y.K r) / (ρ : ℝ) := by
          funext r; rw [div_div, mul_comm]
        rw [e]
        exact (hq.div_const (ρ : ℝ)).congr_deriv (by rw [mul_div_assoc, div_div, mul_comm (y.K t)])
      refine (hX.rpow_const (p := 1 / ((ρ : ℝ) - 1)) (Or.inl hX0.ne')).congr_deriv ?_
      show (y.state t).eps ν ρ * (y.β t / ((ρ : ℝ) * y.K t)) * (1 / ((ρ : ℝ) - 1)) *
        (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1) - 1) = 1 / ((ρ : ℝ) - 1) * (y.state t).eps ν ρ *
          (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1))
      rw [Real.rpow_sub_one hX0.ne']
      field_simp
    · have hlog : 0 < Real.log (y.β t) := Real.log_pos hβ1
      have h1 : HasDerivAt (fun r => calW (y.β r)) (calWdot (y.β t) * (y.state t).speedE ν ρ) t := by
        have h2 := hdβ.log hβ0.ne'
        have h3 := h2.log hlog.ne'
        refine ((h2.const_mul 2).add (h3.const_mul 2)).congr_deriv ?_
        unfold calWdot
        field_simp
      exact h1.add (hdt.const_mul 2)
    · have h1 : HasDerivAt (fun r => Real.exp (2 * y.h r))
          (Real.exp (2 * y.h t) * (2 * deriv y.h t)) t := (hdt.const_mul 2).exp
      refine ((h1.sub_const 1).div_const 2).congr_deriv ?_
      show _ = Real.exp (2 * y.h t) * deriv y.h t
      ring
  exact ⟨cE, cε, cc, fun t ht => (main t ht).2.1.continuousAt.continuousWithinAt, ca, cW, main⟩

/-! ### The cut field -/

/-- The derivative of a compactly supported cutoff vanishes outside the support. -/
lemma cutoff_far {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) {X : ℝ} (hX : 2 * |R| < X) :
    χ X = 0 ∧ deriv χ X = 0 := by
  have h1 : ∀ᶠ Y in 𝓝 X, χ Y = 0 := by
    filter_upwards [lt_mem_nhds hX] with Y hY
    refine hχ.2.2.2.2 Y ?_
    have : 2 * R ≤ 2 * |R| := by linarith [le_abs_self R]
    exact this.trans ((le_of_lt hY).trans (le_abs_self Y))
  refine ⟨h1.self_of_nhds, ?_⟩
  have h2 : χ =ᶠ[𝓝 X] fun _ => 0 := h1
  rw [h2.deriv_eq, deriv_const]

/-- **The cut field `V = χ(λx)Z` is `C¹` in time** on the open chart interval, with locally uniform compact
support in `x`. -/
theorem cut_field_JC1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ContinuousOn (deriv y.h) (Ioo s₀ s₁) →
      (∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ 0 < y.K t ∧
        2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t)) →
      ∃ Vu Vv : ℝ → ℝ → ℝ,
        JC1 (Ioo s₀ s₁) (fun t x => (y.state t).cutVu ν ρ χ F x) Vu ∧
        JC1 (Ioo s₀ s₁) (fun t x => (y.state t).cutVv ν ρ χ T x) Vv ∧
        ∀ s ∈ Ioo s₀ s₁, ∃ X₀ : ℝ, ∀ᶠ t in 𝓝 s, ∀ x, X₀ < x →
          ((y.state t).cutVu ν ρ χ F x = 0 ∧ Vu t x = 0) ∧
            (y.state t).cutVv ν ρ χ T x = 0 ∧ Vv t x = 0 := by
  obtain ⟨β₁, hβ₁, h1⟩ := chart_scalars_C1 hν hρ
  obtain ⟨β₂, hf, -, hw, -⟩ := profile_joint hν
  refine ⟨max β₁ β₂, lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx hdh H
  have H1 : ∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ 0 < y.K t ∧
      2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) := fun t ht =>
    ⟨(le_max_left _ _).trans_lt (H t ht).1, (H t ht).2⟩
  have H2 : ∀ t ∈ Ioo s₀ s₁, β₂ < y.β t := fun t ht => (le_max_right _ _).trans_lt (H t ht).1
  obtain ⟨cE, cε, cc, cl, ca, cW, hd⟩ := h1 hctx hdh H1
  have sub := Ioo_subset_Icc_self (a := s₀) (b := s₁)
  have cβ := hctx.cont_β.mono sub
  have cq : ContinuousOn (fun t => (y.state t).q) (Ioo s₀ s₁) := fun t ht =>
    (hd t ht).1.continuousAt.continuousWithinAt
  have cΘ : ContinuousOn (fun t => (y.state t).Theta ρ) (Ioo s₀ s₁) := fun t ht =>
    (hd t ht).2.2.1.continuousAt.continuousWithinAt
  -- `λ'` is continuous: it is `−(a + c)λ`
  have cl' : ContinuousOn (fun t => -((refA ν (y.β t) + y.cVel ν t) * (y.state t).lam ρ)) (Ioo s₀ s₁) :=
    ((ca.add cc).mul cl).neg
  have hτm : ∀ t ∈ Ioo s₀ s₁, y.τ t ∈ Ioo 0 τmax := fun t ht =>
    ⟨tau_pos hctx t ⟨ht.1, ht.2.le⟩, (hctx.τ_mem t (sub ht)).2⟩
  have cτ' : ContinuousOn (fun t => (y.state t).phiTau ρ) (Ioo s₀ s₁) := cl.pow 2
  have sol := hctx.sol
  have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  have jχ := JC1.cut hχ1 (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.1) cl'
  have jF := JC1.phys (I := Ioo s₀ s₁) sol.diffTime_F sol.contDiffSpace_F sol.cont_F sol.contDeriv_F.1
    sol.contDeriv_F.2.1 (hctx.dτ) cτ' (fun t ht => (hd t ht).2.1) cl' hτm
  have jT := JC1.phys (I := Ioo s₀ s₁) sol.diffTime_T sol.contDiffSpace_T sol.cont_T sol.contDeriv_T.1
    sol.contDeriv_T.2.1 (hctx.dτ) cτ' (fun t ht => (hd t ht).2.1) cl' hτm
  have jq := JC1.time (I := Ioo s₀ s₁) (fun t ht => (hd t ht).1) (cε.mul cq)
  have jν := JC1.time (I := Ioo s₀ s₁) (r := fun _ => ν) (r' := fun _ => 0)
    (fun t _ => hasDerivAt_const t ν) continuousOn_const
  have jΘ := JC1.time (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.1)
    ((continuousOn_const.mul cε).mul cΘ)
  have jW := JC1.time (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.1)
    ((cW.mul cE).add (continuousOn_const.mul hdh))
  have cβ' : ContinuousOn (fun t => y.β t * (y.state t).speedE ν ρ) (Ioo s₀ s₁) := cβ.mul cE
  have jf := JC1.param hf (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) cβ' H2
  have jw := JC1.param hw (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) cβ' H2
  refine ⟨_, _, jχ.mul (((jq.mul jν).mul jF).sub jf), jχ.mul (((jq.mul (jT.sub jΘ)).sub jw).add jW),
    fun s hs => ?_⟩
  have hl0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  refine ⟨4 * |R| / (y.state s).lam ρ, ?_⟩
  have hcl : ContinuousAt (fun t => (y.state t).lam ρ) s := (hd s hs).2.1.continuousAt
  filter_upwards [hcl.eventually (lt_mem_nhds (show (y.state s).lam ρ / 2 < (y.state s).lam ρ by linarith))]
    with t ht x hx
  have hx' : 2 * |R| < (y.state t).lam ρ * x := by
    rw [div_lt_iff₀ hl0] at hx
    have hx0 : 0 < x := by
      by_contra h0
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) hl0.le
      linarith [abs_nonneg R]
    have := mul_lt_mul_of_pos_right ht hx0
    linarith
  obtain ⟨z1, z2⟩ := cutoff_far hχ hx'
  have e1 : (y.state t).cutVu ν ρ χ F x = 0 := by
    show χ ((y.state t).lam ρ * x) * _ = 0
    rw [z1, zero_mul]
  have e2 : (y.state t).cutVv ν ρ χ T x = 0 := by
    show χ ((y.state t).lam ρ * x) * _ = 0
    rw [z1, zero_mul]
  refine ⟨⟨e1, ?_⟩, e2, ?_⟩
  · rw [z1, z2]; ring
  · rw [z1, z2]; ring

/-! ### The augmented field -/

/-- Linearity of the embedding of pairs of functions. -/
lemma toX2_add_smul {b : ℝ} {u v u' v' : ℝ → ℝ} (c : ℝ)
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b)) (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b))
    (hu' : MemLp (fun x => (u' x : ℂ)) 2 (ouMeasure b))
    (hv' : MemLp (fun x => (v' x : ℂ)) 2 (ouMeasure b)) :
    toX2 b (fun x => u x + c * u' x) (fun x => v x + c * v' x) =
      toX2 b u v + (c : ℂ) • toX2 b u' v' := by
  have key : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b) →
      R10.toLpOU b (fun x => ((f x + c * g x : ℝ) : ℂ)) =
        R10.toLpOU b (fun x => (f x : ℂ)) + (c : ℂ) • R10.toLpOU b (fun x => (g x : ℂ)) := by
    intro f g hf hg
    have e : (fun x => ((f x + c * g x : ℝ) : ℂ)) =
        (fun x => (f x : ℂ)) + (c : ℂ) • fun x => (g x : ℂ) := by
      funext x; simp
    rw [e, R10.toLpOU_eq_of_memLp (hf.add (hg.const_smul (c : ℂ))), R10.toLpOU_eq_of_memLp hf,
      R10.toLpOU_eq_of_memLp hg]
    rfl
  exact Prod.ext (key hu hu') (key hv hv')

/-- Continuous slices with bounded support are square integrable. -/
lemma memLp_slice {I : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (I ×ˢ Ici 0)) {t : ℝ} (ht : t ∈ I) {X₀ : ℝ}
    (h0 : ∀ x, X₀ < x → g t x = 0) {b : ℝ} (hb : 0 < b) :
    MemLp (fun x => (g t x : ℂ)) 2 (ouMeasure b) := by
  have h1 : ContinuousOn (g t) (Ici 0) :=
    hc.comp (f := fun x : ℝ => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max X₀ 0)).exists_bound_of_continuousOn
    (h1.mono fun x hx => hx.1)
  refine memLp_poly hb (A := |A|) (k := 0) (Complex.continuous_ofReal.comp_continuousOn h1)
    fun x hx => ?_
  rw [Complex.norm_real, pow_zero, mul_one]
  rcases le_or_gt x X₀ with h2 | h2
  · exact (hA x ⟨hx.le, h2.trans (le_max_left _ _)⟩).trans (le_abs_self A)
  · rw [h0 x h2, norm_zero]; exact abs_nonneg _

/-- The slices of a `C¹` field with bounded support, and of its time derivative, are square integrable. -/
lemma JC1.memLp {I : Set ℝ} {g gd : ℝ → ℝ → ℝ} (hg : JC1 I g gd) {t : ℝ} (ht : t ∈ I) {X₀ : ℝ}
    (h0 : ∀ x, X₀ < x → g t x = 0 ∧ gd t x = 0) {b : ℝ} (hb : 0 < b) :
    MemLp (fun x => (g t x : ℂ)) 2 (ouMeasure b) ∧ MemLp (fun x => (gd t x : ℂ)) 2 (ouMeasure b) :=
  ⟨memLp_slice (g := g) hg.cont ht (fun x hx => (h0 x hx).1) hb,
    memLp_slice (g := gd) hg.contD ht (fun x hx => (h0 x hx).2) hb⟩

/-- Differentiable curves of pairs. -/
lemma hasDerivAt_toX2 {b s : ℝ} {f g : ℝ → ℝ → ℝ} {f' g' : ℝ → ℝ}
    (hf : HasDerivAt (fun t => R10.toLpOU b (fun x => (f t x : ℂ))) (R10.toLpOU b (fun x => (f' x : ℂ))) s)
    (hg : HasDerivAt (fun t => R10.toLpOU b (fun x => (g t x : ℂ)))
      (R10.toLpOU b (fun x => (g' x : ℂ))) s) :
    HasDerivAt (fun t => toX2 b (f t) (g t)) (toX2 b f' g') s := hf.prodMk hg

/-- Sums of square integrable real functions. -/
lemma memLp_add_mul {b : ℝ} {f g : ℝ → ℝ} (c : ℝ) (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure b))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b)) :
    MemLp (fun x => ((f x + c * g x : ℝ) : ℂ)) 2 (ouMeasure b) := by
  have e : (fun x => ((f x + c * g x : ℝ) : ℂ)) =
      (fun x => (f x : ℂ)) + (c : ℂ) • fun x => (g x : ℂ) := by
    funext x; simp
  rw [e]; exact hf.add (hg.const_smul (c : ℂ))

/-- The scaling column and its parameter derivative lie in every Gaussian space. -/
lemma refFa_memLp {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β, β₁ < β → ∀ b : ℝ, 0 < b →
    MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure b) ∧
    MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure b) ∧
    MemLp (fun x => (refFaDotU ν β x : ℂ)) 2 (ouMeasure b) ∧
    MemLp (fun x => (refFaDotV ν β x : ℂ)) 2 (ouMeasure b) := by
  obtain ⟨CF, β₃, -, c1, c2, c3, -⟩ := scaling_column_C1 hν
  refine ⟨β₃, fun β hβ b hb => ?_⟩
  have hc : ∀ {g : ℝ → ℝ → ℝ}, JointC1 β₃ g → ContinuousOn (fun x => ((g β x : ℝ) : ℂ)) (Ici 0) :=
    fun hg => Complex.continuous_ofReal.comp_continuousOn
      (hg.1.comp (f := fun x : ℝ => (β, x)) (by fun_prop) fun x hx => ⟨hβ, hx⟩)
  have hd : ∀ {g : ℝ → ℝ → ℝ}, JointC1 β₃ g →
      ContinuousOn (fun x => ((refDot (fun r => g r x) β : ℝ) : ℂ)) (Ici 0) :=
    fun hg => Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (hg.2.2.comp (f := fun x : ℝ => (β, x)) (by fun_prop) fun x hx => ⟨hβ, hx⟩))
  have hbd := fun (x : ℝ) (hx : 0 < x) => c1 β hβ x (le_of_lt hx)
  have key : ∀ {g : ℝ → ℝ}, ContinuousOn (fun x => ((g x : ℝ) : ℂ)) (Ici 0) →
      (∀ x : ℝ, |g x| ≤ |refFaU ν β x| + |refFaV ν β x| + |refFaDotU ν β x| + |refFaDotV ν β x|) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b) := by
    intro g hg h1
    refine memLp_poly hb (A := CF * refA ν β ^ 7 * Dyn.refP ν β ^ 3) (k := 3) hg fun x hx => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (h1 x).trans (hbd x hx)
  have p1 := fun x => abs_nonneg (refFaU ν β x)
  have p2 := fun x => abs_nonneg (refFaV ν β x)
  have p3 := fun x => abs_nonneg (refFaDotU ν β x)
  have p4 := fun x => abs_nonneg (refFaDotV ν β x)
  exact ⟨key (hc c2) fun x => by linarith [p2 x, p3 x, p4 x],
    key (hc c3) fun x => by linarith [p1 x, p3 x, p4 x],
    key (hd c2) fun x => by
      show |refFaDotU ν β x| ≤ _
      linarith [p1 x, p2 x, p4 x],
    key (hd c3) fun x => by
      show |refFaDotV ν β x| ≤ _
      linarith [p1 x, p2 x, p3 x]⟩

set_option maxHeartbeats 1600000 in
/-- **The field `U = χ(λx)Z + bF_a` is a differentiable curve in every Gaussian space** along the chart of
the physical solution, with the pointwise time derivative. -/
theorem aug_field_curve {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ContinuousOn (deriv y.h) (Ioo s₀ s₁) →
      (∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ 0 < y.K t ∧
        2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t)) →
      ∀ s ∈ Ioo s₀ s₁, ∀ b : ℝ, 0 < b →
        HasDerivAt (fun t => toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
          (toX2 b (fun x => deriv (fun t => (y.state t).augUu ν ρ χ F x) s)
            (fun x => deriv (fun t => (y.state t).augUv ν ρ χ T x) s)) s ∧
        (∀ x, 0 ≤ x → DifferentiableAt ℝ (fun t => (y.state t).augUu ν ρ χ F x) s ∧
          DifferentiableAt ℝ (fun t => (y.state t).augUv ν ρ χ T x) s) ∧
        MemLp (fun x => ((deriv (fun t => (y.state t).augUu ν ρ χ F x) s : ℝ) : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => ((deriv (fun t => (y.state t).augUv ν ρ χ T x) s : ℝ) : ℂ)) 2 (ouMeasure b) := by
  obtain ⟨β₁, hβ₁, h1⟩ := cut_field_JC1 hν hρ
  obtain ⟨β₂, -, h2⟩ := chart_scalars_C1 hν hρ
  obtain ⟨CF, β₃, hCF, c1, c2, c3, c4⟩ := scaling_column_C1 hν
  obtain ⟨β₄, h4⟩ := refFa_memLp hν
  refine ⟨max (max β₁ β₂) (max β₃ β₄), lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx hdh H s hs b hb
  have B : ∀ t ∈ Ioo s₀ s₁, (β₁ < y.β t ∧ β₂ < y.β t) ∧ β₃ < y.β t ∧ β₄ < y.β t := fun t ht => by
    have := (H t ht).1
    simp only [max_lt_iff] at this
    exact this
  obtain ⟨Vu, Vv, jU, jV, hsupp⟩ := h1 hχ hctx hdh fun t ht => ⟨(B t ht).1.1, (H t ht).2⟩
  obtain ⟨cE, -, -, -, -, -, hd⟩ := h2 hctx hdh fun t ht => ⟨(B t ht).1.2, (H t ht).2⟩
  have cβ := hctx.cont_β.mono (Ioo_subset_Icc_self (a := s₀) (b := s₁))
  have hnb : Ioo s₀ s₁ ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  obtain ⟨X₀, hX₀⟩ := hsupp s hs
  -- the scaling column along the chart
  have jFU := JC1.param c2 (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) (cβ.mul cE)
    fun t ht => (B t ht).2.1
  have jFV := JC1.param c3 (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) (cβ.mul cE)
    fun t ht => (B t ht).2.1
  have hβ0 : 0 < y.β s := by linarith [(B s hs).1.1]
  -- square integrability
  have mF : ∀ t ∈ Ioo s₀ s₁, _ := fun t ht => h4 (y.β t) (B t ht).2.2 b hb
  have mV : ∀ᶠ t in 𝓝 s, MemLp (fun x => ((y.state t).cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => ((y.state t).cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure b) := by
    filter_upwards [hX₀, hnb] with t ht hI
    exact ⟨(jU.memLp hI (fun x hx => (ht x hx).1) hb).1, (jV.memLp hI (fun x hx => (ht x hx).2) hb).1⟩
  have mVu := (jU.memLp hs (fun x hx => (hX₀.self_of_nhds x hx).1) hb).2
  have mVv := (jV.memLp hs (fun x hx => (hX₀.self_of_nhds x hx).2) hb).2
  -- the two curves
  have dV1 := (jU.curve isOpen_Ioo hs (hX₀.mono fun t ht x hx => (ht x hx).1) hb).1
  have dV2 := (jV.curve isOpen_Ioo hs (hX₀.mono fun t ht x hx => (ht x hx).2) hb).1
  have dV := hasDerivAt_toX2 dV1 dV2
  have db := (hd s hs).2.2.2.2.1
  have dF : HasDerivAt (fun t => toX2 b (refFaU ν (y.β t)) (refFaV ν (y.β t)))
      ((y.β s * (y.state s).speedE ν ρ) • (((y.β s)⁻¹ : ℝ) •
        toX2 b (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)))) s :=
    HasDerivAt.scomp (g₁ := fun t => refColAt ν t b) s (c4 b hb (y.β s) (B s hs).2.1).1
      (hd s hs).2.2.2.2.2
  have dU := dV.add (hasDerivAt_ofReal_smul db dF)
  -- the pointwise derivative
  obtain ⟨e, he⟩ : ∃ e, e = (y.state s).speedE ν ρ := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = (y.state s).A * deriv y.h s := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = (y.state s).b := ⟨_, rfl⟩
  have pU : ∀ x, 0 ≤ x → HasDerivAt (fun t => (y.state t).augUu ν ρ χ F x)
      ((Vu s x + b' * refFaU ν (y.β s) x) + (b₀ * e) * refFaDotU ν (y.β s) x) s := by
    intro x hx
    have h3 := (jU.der s hs x hx).add (db.mul (jFU.der s hs x hx))
    refine h3.congr_deriv ?_
    rw [he, hb', hb₀]
    show _ = (Vu s x + (y.state s).A * deriv y.h s * refFaU ν (y.β s) x) + ((y.state s).b *
      (y.state s).speedE ν ρ) * (y.β s * deriv (fun β' => refFaU ν β' x) (y.β s))
    ring
  have pV : ∀ x, 0 ≤ x → HasDerivAt (fun t => (y.state t).augUv ν ρ χ T x)
      ((Vv s x + b' * refFaV ν (y.β s) x) + (b₀ * e) * refFaDotV ν (y.β s) x) s := by
    intro x hx
    have h3 := (jV.der s hs x hx).add (db.mul (jFV.der s hs x hx))
    refine h3.congr_deriv ?_
    rw [he, hb', hb₀]
    show _ = (Vv s x + (y.state s).A * deriv y.h s * refFaV ν (y.β s) x) + ((y.state s).b *
      (y.state s).speedE ν ρ) * (y.β s * deriv (fun β' => refFaV ν β' x) (y.β s))
    ring
  obtain ⟨m1, m2, m3, m4⟩ := mF s hs
  have mU1 := memLp_add_mul b' mVu m1
  have mU2 := memLp_add_mul b' mVv m2
  have mU3 := memLp_add_mul (b₀ * e) mU1 m3
  have mU4 := memLp_add_mul (b₀ * e) mU2 m4
  have eU : ∀ᵐ x ∂(ouMeasure b), ((((Vu s x + b' * refFaU ν (y.β s) x) +
      (b₀ * e) * refFaDotU ν (y.β s) x : ℝ) : ℂ)) =
      ((deriv (fun t => (y.state t).augUu ν ρ χ F x) s : ℝ) : ℂ) :=
    (ae_pos_ouMeasure b).mono fun x hx => by rw [(pU x (le_of_lt hx)).deriv]
  have eV : ∀ᵐ x ∂(ouMeasure b), ((((Vv s x + b' * refFaV ν (y.β s) x) +
      (b₀ * e) * refFaDotV ν (y.β s) x : ℝ) : ℂ)) =
      ((deriv (fun t => (y.state t).augUv ν ρ χ T x) s : ℝ) : ℂ) :=
    (ae_pos_ouMeasure b).mono fun x hx => by rw [(pV x (le_of_lt hx)).deriv]
  refine ⟨?_, fun x hx => ⟨(pU x hx).differentiableAt, (pV x hx).differentiableAt⟩,
    (memLp_congr_ae eU).mp mU3, (memLp_congr_ae eV).mp mU4⟩
  have eD : toX2 b (fun x => deriv (fun t => (y.state t).augUu ν ρ χ F x) s)
      (fun x => deriv (fun t => (y.state t).augUv ν ρ χ T x) s) =
      toX2 b (fun x => (Vu s x + b' * refFaU ν (y.β s) x) + (b₀ * e) * refFaDotU ν (y.β s) x)
        (fun x => (Vv s x + b' * refFaV ν (y.β s) x) + (b₀ * e) * refFaDotV ν (y.β s) x) :=
    Prod.ext (FimiRed.toLpOU_congr (eU.mono fun x hx => hx.symm))
      (FimiRed.toLpOU_congr (eV.mono fun x hx => hx.symm))
  rw [eD, toX2_add_smul (b₀ * e) mU1 mU2 m3 m4, toX2_add_smul b' mVu mVv m1 m2]
  refine (dU.congr_deriv ?_).congr_of_eventuallyEq ?_
  · -- the derivative
    obtain ⟨X, hX⟩ : ∃ X, X = toX2 b (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) := ⟨_, rfl⟩
    rw [← hX, ← he, ← hb', ← hb₀]
    have e1 : (y.β s * e) • (((y.β s)⁻¹ : ℝ) • X) = (e : ℂ) • X := by
      rw [smul_smul, show y.β s * e * (y.β s)⁻¹ = e by field_simp]
      exact (Complex.coe_smul e X).symm
    rw [e1, smul_smul]
    push_cast
    abel
  · -- the curve
    filter_upwards [mV, hnb] with t ht hI
    obtain ⟨n1, n2, -, -⟩ := mF t hI
    exact toX2_add_smul (y.state t).b ht.1 ht.2 n1 n2

end ThermoBlowup.Exact
