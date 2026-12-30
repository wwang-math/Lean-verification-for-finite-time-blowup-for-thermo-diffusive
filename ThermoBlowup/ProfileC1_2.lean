/-
# Local `C^{1,1}` (continuously Fréchet differentiable with locally Lipschitz derivative) toolkit

Provides the abstract Banach-space regularity machinery shared across Track P
(`hotregv4:Frechet`, `hotv3:construction`, `coldregv3:theorem`, `zonev3:C1`,
`inputv3:all-premises`, `cutv3:global-C1`, `assemblev3:theorem`):

* `IsC1LipAt f x₀`: `f` is Fréchet differentiable on a ball around `x₀` with Lipschitz Fréchet
  derivative on that ball (hence `ContDiffAt ℝ 1 f x₀` and quadratic Taylor remainder
  `‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ L ‖h‖²`).
* Closure properties: `of_contDiffAt_two`, `comp`, `add`, `sub`, `neg`, `prodMk`, `fst`, `snd`,
  `clm`, `congr_of_eventuallyEq`.
* `isInvertible_id_sub_of_norm_lt_one` and `isInvertible_id_sub_of_equiv_lipschitz`: Neumann
  series invertibility for `id - DΦ` when `Φ` is a local contraction (even in an equivalent norm).
* `IsC1LipAt.implicitFunction` and `IsC1LipAt.fixedPoint`: the Banach-space implicit function
  theorem preserving `C^{1,1}` regularity.
* `isC1LipAt_bcf_of_segment_deriv`: reducing `IsC1LipAt` for a map into `Ici (0 : ℝ) →ᵇ ℝ` to
  1D directional derivatives along segments and a pointwise Lipschitz bound on the candidate
  derivative.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open Real Set Filter Topology Metric MeasureTheory intervalIntegral BoundedContinuousFunction
open scoped ContDiff

namespace ThermoBlowup.ProfileC1

section IsC1LipAt

variable {E F G E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- `f` is locally `C^{1,1}` at `x₀`: Fréchet differentiable on a ball around `x₀` with a
Lipschitz Fréchet derivative on that ball. -/
def IsC1LipAt (f : E → F) (x₀ : E) : Prop :=
  ∃ r > 0, ∃ L : NNReal,
    (∀ x ∈ ball x₀ r, DifferentiableAt ℝ f x) ∧
    LipschitzOnWith L (fderiv ℝ f) (ball x₀ r)

lemma IsC1LipAt.of_hasFDeriv_lip {f : E → F} {f' : E → E →L[ℝ] F} {x₀ : E} {r : ℝ} (hr : 0 < r)
    {L : NNReal} (hd : ∀ x ∈ ball x₀ r, HasFDerivAt f (f' x) x)
    (hlip : LipschitzOnWith L f' (ball x₀ r)) : IsC1LipAt f x₀ := by
  refine ⟨r, hr, L, fun x hx => (hd x hx).differentiableAt, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [(hd x hx).fderiv, (hd y hy).fderiv]
  exact hlip.dist_le_mul x hx y hy

lemma IsC1LipAt.differentiableAt {f : E → F} {x₀ : E} (hf : IsC1LipAt f x₀) :
    DifferentiableAt ℝ f x₀ := by
  obtain ⟨r, hr, _, hd, _⟩ := hf
  exact hd x₀ (mem_ball_self hr)

lemma IsC1LipAt.continuousAt {f : E → F} {x₀ : E} (hf : IsC1LipAt f x₀) : ContinuousAt f x₀ :=
  hf.differentiableAt.continuousAt

/-- Every `C^{1,1}` map at `x₀` is `ContDiffAt ℝ 1` at `x₀`. -/
lemma IsC1LipAt.contDiffAt_one {f : E → F} {x₀ : E} (hf : IsC1LipAt f x₀) :
    ContDiffAt ℝ 1 f x₀ := by
  obtain ⟨r, hr, L, hd, hlip⟩ := hf
  have hopen : IsOpen (ball x₀ r) := isOpen_ball
  have hcd : ContDiffOn ℝ 1 f (ball x₀ r) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num,
      Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn]
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    have hcont : ContinuousOn (fderiv ℝ f) (ball x₀ r) := hlip.continuousOn
    refine hcont.congr fun x hx => ?_
    exact fderivWithin_of_isOpen hopen hx
  exact hcd.contDiffAt (hopen.mem_nhds (mem_ball_self hr))

/-- Local Lipschitz continuity of `f` itself when `f` is `C^{1,1}` at `x₀`. -/
lemma IsC1LipAt.exists_lipschitzOn {f : E → F} {x₀ : E} (hf : IsC1LipAt f x₀) :
    ∃ r > 0, ∃ M : NNReal, LipschitzOnWith M f (ball x₀ r) := by
  obtain ⟨r, hr, L, hd, hlip⟩ := hf
  set M : ℝ := ‖fderiv ℝ f x₀‖ + (L : ℝ) * r with hMdef
  have hMnn : 0 ≤ M := by rw [hMdef]; positivity
  refine ⟨r, hr, ⟨M, hMnn⟩, ?_⟩
  refine (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) fun x hx => ?_
  change ‖fderiv ℝ f x‖ ≤ M
  have h1 := hlip.dist_le_mul x hx x₀ (mem_ball_self hr)
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x - fderiv ℝ f x₀‖ + ‖fderiv ℝ f x₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (fderiv ℝ f x - fderiv ℝ f x₀) (fderiv ℝ f x₀)
  have hx' : ‖x - x₀‖ < r := by rwa [mem_ball, dist_eq_norm] at hx
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  nlinarith

/-- Local quadratic Taylor remainder for a `C^{1,1}` map. -/
theorem IsC1LipAt.taylor_remainder {f : E → F} {x₀ : E} (hf : IsC1LipAt f x₀) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ ball x₀ r, ∀ h : E, x + h ∈ ball x₀ r →
        ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨r, hr, L, hd, hlip⟩ := hf
  refine ⟨r, hr, (L : ℝ), L.coe_nonneg, fun x hx h hxh => ?_⟩
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  let g : E → F := fun y => f y - fderiv ℝ f x y
  let S : Set E := segment ℝ x (x + h)
  have hSsub : S ⊆ ball x₀ r := (convex_ball x₀ r).segment_subset hx hxh
  have hgd : ∀ y ∈ S, HasFDerivWithinAt g (fderiv ℝ f y - fderiv ℝ f x) S y := fun y hy =>
    ((hd y (hSsub hy)).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ y ∈ S, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ (L : ℝ) * ‖h‖ := by
    intro y hy
    have h1 := hlip.dist_le_mul y (hSsub hy) x hx
    rw [dist_eq_norm, dist_eq_norm] at h1
    rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
    have hyx : a • x + b • (x + h) - x = b • h := by
      calc a • x + b • (x + h) - x = (a + b) • x + b • h - x := by
            rw [smul_add, add_smul, add_assoc]
        _ = b • h := by rw [hab, one_smul, add_sub_cancel_left]
    rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at h1
    have hb1 : b ≤ 1 := by linarith
    have hbh : b * ‖h‖ ≤ ‖h‖ := mul_le_of_le_one_left (norm_nonneg _) hb1
    exact h1.trans (mul_le_mul_of_nonneg_left hbh L.coe_nonneg)
  have hmv := (convex_segment x (x + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le hgd hbd
    (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
  have heq : g (x + h) - g x = f (x + h) - f x - fderiv ℝ f x h := by
    simp only [g, map_add]; abel
  rw [heq, add_sub_cancel_left] at hmv
  calc ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ (L : ℝ) * ‖h‖ * ‖h‖ := hmv
    _ = (L : ℝ) * ‖h‖ ^ 2 := by ring

lemma IsC1LipAt.congr_of_eventuallyEq {f g : E → F} {x₀ : E} (hf : IsC1LipAt f x₀)
    (hfg : f =ᶠ[𝓝 x₀] g) : IsC1LipAt g x₀ := by
  obtain ⟨r₁, hr₁, L, hd, hlip⟩ := hf
  obtain ⟨r₂, hr₂, heq⟩ := Metric.eventually_nhds_iff.mp hfg
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsub1 : ball x₀ r ⊆ ball x₀ r₁ := ball_subset_ball (min_le_left _ _)
  have hsub2 : ball x₀ r ⊆ ball x₀ r₂ := ball_subset_ball (min_le_right _ _)
  have hball_eq : ∀ x ∈ ball x₀ r, f =ᶠ[𝓝 x] g := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (hsub2 hx)] with y hy
    exact heq (mem_ball.mp hy)
  refine ⟨r, hr, L, fun x hx => (hd x (hsub1 hx)).congr_of_eventuallyEq (hball_eq x hx).symm, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [← (hball_eq x hx).fderiv_eq, ← (hball_eq y hy).fderiv_eq]
  exact hlip.dist_le_mul x (hsub1 hx) y (hsub1 hy)

/-- Any `ContDiffAt ℝ 2` function is `C^{1,1}` at `x₀`. -/
lemma IsC1LipAt.of_contDiffAt_two {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀) :
    IsC1LipAt f x₀ := by
  obtain ⟨u, hu, hcd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hu
  have hcd_ball : ContDiffOn ℝ 2 f (ball x₀ r₁) := hcd.mono hsub₁
  have hcd_fd : ContDiffAt ℝ 1 (fderiv ℝ f) x₀ :=
    (hcd_ball.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  obtain ⟨L, t, ht, hlip⟩ := hcd_fd.exists_lipschitzOnWith
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.mp ht
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨r, hr, L, fun x hx => ?_, hlip.mono ((ball_subset_ball (min_le_right _ _)).trans hsub₂)⟩
  have hx1 : x ∈ ball x₀ r₁ := ball_subset_ball (min_le_left _ _) hx
  exact (hcd_ball.differentiableOn (by simp) x hx1).differentiableAt (isOpen_ball.mem_nhds hx1)

lemma IsC1LipAt.const (c : F) (x₀ : E) : IsC1LipAt (fun _ : E => c) x₀ :=
  IsC1LipAt.of_contDiffAt_two contDiffAt_const

lemma IsC1LipAt.id (x₀ : E) : IsC1LipAt (fun x : E => x) x₀ :=
  IsC1LipAt.of_contDiffAt_two contDiffAt_id

lemma IsC1LipAt.clm (L : E →L[ℝ] F) (x₀ : E) : IsC1LipAt L x₀ :=
  IsC1LipAt.of_contDiffAt_two L.contDiff.contDiffAt

lemma IsC1LipAt.fst (p₀ : E₁ × E₂) : IsC1LipAt (Prod.fst : E₁ × E₂ → E₁) p₀ :=
  IsC1LipAt.clm (ContinuousLinearMap.fst ℝ E₁ E₂) p₀

lemma IsC1LipAt.snd (p₀ : E₁ × E₂) : IsC1LipAt (Prod.snd : E₁ × E₂ → E₂) p₀ :=
  IsC1LipAt.clm (ContinuousLinearMap.snd ℝ E₁ E₂) p₀

lemma IsC1LipAt.add {f g : E → F} {x₀ : E} (hf : IsC1LipAt f x₀) (hg : IsC1LipAt g x₀) :
    IsC1LipAt (fun x => f x + g x) x₀ := by
  obtain ⟨r₁, hr₁, L₁, hd₁, hlip₁⟩ := hf
  obtain ⟨r₂, hr₂, L₂, hd₂, hlip₂⟩ := hg
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hs1 : ball x₀ r ⊆ ball x₀ r₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball x₀ r ⊆ ball x₀ r₂ := ball_subset_ball (min_le_right _ _)
  refine IsC1LipAt.of_hasFDeriv_lip hr (L := L₁ + L₂)
    (f' := fun x => fderiv ℝ f x + fderiv ℝ g x)
    (fun x hx => (hd₁ x (hs1 hx)).hasFDerivAt.add (hd₂ x (hs2 hx)).hasFDerivAt) ?_
  exact (hlip₁.mono hs1).add (hlip₂.mono hs2)

lemma IsC1LipAt.neg {f : E → F} {x₀ : E} (hf : IsC1LipAt f x₀) :
    IsC1LipAt (fun x => -f x) x₀ := by
  obtain ⟨r, hr, L, hd, hlip⟩ := hf
  refine IsC1LipAt.of_hasFDeriv_lip hr (L := L) (f' := fun x => -fderiv ℝ f x)
    (fun x hx => (hd x hx).hasFDerivAt.neg) ?_
  exact hlip.neg

lemma IsC1LipAt.sub {f g : E → F} {x₀ : E} (hf : IsC1LipAt f x₀) (hg : IsC1LipAt g x₀) :
    IsC1LipAt (fun x => f x - g x) x₀ := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsC1LipAt.prodMk {f : E → F} {g : E → G} {x₀ : E} (hf : IsC1LipAt f x₀)
    (hg : IsC1LipAt g x₀) : IsC1LipAt (fun x => (f x, g x)) x₀ := by
  obtain ⟨r₁, hr₁, L₁, hd₁, hlip₁⟩ := hf
  obtain ⟨r₂, hr₂, L₂, hd₂, hlip₂⟩ := hg
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hs1 : ball x₀ r ⊆ ball x₀ r₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball x₀ r ⊆ ball x₀ r₂ := ball_subset_ball (min_le_right _ _)
  refine IsC1LipAt.of_hasFDeriv_lip hr (L := max L₁ L₂)
    (f' := fun x => (fderiv ℝ f x).prod (fderiv ℝ g x))
    (fun x hx => (hd₁ x (hs1 hx)).hasFDerivAt.prodMk (hd₂ x (hs2 hx)).hasFDerivAt) ?_
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h1 := hlip₁.dist_le_mul x (hs1 hx) y (hs1 hy)
  have h2 := hlip₂.dist_le_mul x (hs2 hx) y (hs2 hy)
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖((fderiv ℝ f x - fderiv ℝ f y) v, (fderiv ℝ g x - fderiv ℝ g y) v)‖ ≤ _
  rw [Prod.norm_def, max_le_iff]
  constructor
  · calc ‖(fderiv ℝ f x - fderiv ℝ f y) v‖ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ ≤ ((L₁ : ℝ) * dist x y) * ‖v‖ := by
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (((max L₁ L₂ : NNReal) : ℝ) * dist x y) * ‖v‖ := by
          gcongr; exact_mod_cast le_max_left L₁ L₂
  · calc ‖(fderiv ℝ g x - fderiv ℝ g y) v‖ ≤ ‖fderiv ℝ g x - fderiv ℝ g y‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ ≤ ((L₂ : ℝ) * dist x y) * ‖v‖ := by
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (((max L₁ L₂ : NNReal) : ℝ) * dist x y) * ‖v‖ := by
          gcongr; exact_mod_cast le_max_right L₁ L₂

/-- Composition of `C^{1,1}` maps is `C^{1,1}`. -/
lemma IsC1LipAt.comp {g : F → G} {f : E → F} {x₀ : E} (hg : IsC1LipAt g (f x₀))
    (hf : IsC1LipAt f x₀) : IsC1LipAt (fun x => g (f x)) x₀ := by
  obtain ⟨rg, hrg, Lg, hdg, hlipg⟩ := hg
  obtain ⟨rf, hrf, Lf, hdf, hlipf⟩ := hf
  obtain ⟨rfL, hrfL, Mf, hMf⟩ := (show IsC1LipAt f x₀ from ⟨rf, hrf, Lf, hdf, hlipf⟩).exists_lipschitzOn
  obtain ⟨rc, hrc, hmaps⟩ := Metric.continuousAt_iff.mp
    (hdf x₀ (mem_ball_self hrf)).continuousAt rg hrg
  set r := min (min rf rfL) rc
  have hr : 0 < r := lt_min (lt_min hrf hrfL) hrc
  have hsf : ball x₀ r ⊆ ball x₀ rf := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hsfL : ball x₀ r ⊆ ball x₀ rfL := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hsc : ∀ x ∈ ball x₀ r, f x ∈ ball (f x₀) rg := fun x hx =>
    mem_ball.mpr (hmaps (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)))
  set Bf : ℝ := ‖fderiv ℝ f x₀‖ + (Lf : ℝ) * rf
  set Bg : ℝ := ‖fderiv ℝ g (f x₀)‖ + (Lg : ℝ) * rg
  have hBf : ∀ x ∈ ball x₀ r, ‖fderiv ℝ f x‖ ≤ Bf := by
    intro x hx
    have h1 := hlipf.dist_le_mul x (hsf hx) x₀ (mem_ball_self hrf)
    rw [dist_eq_norm, dist_eq_norm] at h1
    have hx' : ‖x - x₀‖ < rf := by rw [← dist_eq_norm]; exact mem_ball.mp (hsf hx)
    have h2 : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x - fderiv ℝ f x₀‖ + ‖fderiv ℝ f x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (fderiv ℝ f x - fderiv ℝ f x₀) (fderiv ℝ f x₀)
    nlinarith [Lf.coe_nonneg]
  have hBg : ∀ x ∈ ball x₀ r, ‖fderiv ℝ g (f x)‖ ≤ Bg := by
    intro x hx
    have h1 := hlipg.dist_le_mul (f x) (hsc x hx) (f x₀) (mem_ball_self hrg)
    rw [dist_eq_norm, dist_eq_norm] at h1
    have hfx' : ‖f x - f x₀‖ < rg := by rw [← dist_eq_norm]; exact mem_ball.mp (hsc x hx)
    have h2 : ‖fderiv ℝ g (f x)‖ ≤ ‖fderiv ℝ g (f x) - fderiv ℝ g (f x₀)‖ + ‖fderiv ℝ g (f x₀)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (fderiv ℝ g (f x) - fderiv ℝ g (f x₀)) (fderiv ℝ g (f x₀))
    nlinarith [Lg.coe_nonneg]
  set L : ℝ := (Lg : ℝ) * (Mf : ℝ) * Bf + Bg * (Lf : ℝ) with hLdef
  have hLnn : 0 ≤ L := by
    have hBf0 : 0 ≤ Bf := by positivity
    have hBg0 : 0 ≤ Bg := by positivity
    rw [hLdef]; positivity
  refine IsC1LipAt.of_hasFDeriv_lip hr (L := Real.toNNReal L)
    (f' := fun x => fderiv ℝ g (f x) ∘L fderiv ℝ f x)
    (fun x hx => (hdg (f x) (hsc x hx)).hasFDerivAt.comp x (hdf x (hsf hx)).hasFDerivAt) ?_
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.coe_toNNReal L hLnn]
  rw [dist_eq_norm]
  have hsplit : fderiv ℝ g (f x) ∘L fderiv ℝ f x - fderiv ℝ g (f y) ∘L fderiv ℝ f y =
      (fderiv ℝ g (f x) - fderiv ℝ g (f y)) ∘L fderiv ℝ f x +
      fderiv ℝ g (f y) ∘L (fderiv ℝ f x - fderiv ℝ f y) := by
    ext v; simp
  rw [hsplit]
  have h1 : ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)) ∘L fderiv ℝ f x‖ ≤
      (Lg : ℝ) * (Mf : ℝ) * Bf * dist x y := by
    have hdg_d := hlipg.dist_le_mul (f x) (hsc x hx) (f y) (hsc y hy)
    have hf_d := hMf.dist_le_mul x (hsfL hx) y (hsfL hy)
    rw [dist_eq_norm] at hdg_d
    calc ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)) ∘L fderiv ℝ f x‖
        ≤ ‖fderiv ℝ g (f x) - fderiv ℝ g (f y)‖ * ‖fderiv ℝ f x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((Lg : ℝ) * ((Mf : ℝ) * dist x y)) * Bf :=
          mul_le_mul (hdg_d.trans (mul_le_mul_of_nonneg_left hf_d Lg.coe_nonneg))
            (hBf x hx) (norm_nonneg _) (by positivity)
      _ = (Lg : ℝ) * (Mf : ℝ) * Bf * dist x y := by ring
  have h2 : ‖fderiv ℝ g (f y) ∘L (fderiv ℝ f x - fderiv ℝ f y)‖ ≤ Bg * (Lf : ℝ) * dist x y := by
    have hdf_d := hlipf.dist_le_mul x (hsf hx) y (hsf hy)
    rw [dist_eq_norm] at hdf_d
    calc ‖fderiv ℝ g (f y) ∘L (fderiv ℝ f x - fderiv ℝ f y)‖
        ≤ ‖fderiv ℝ g (f y)‖ * ‖fderiv ℝ f x - fderiv ℝ f y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Bg * ((Lf : ℝ) * dist x y) :=
          mul_le_mul (hBg y hy) hdf_d (norm_nonneg _) (by positivity)
      _ = Bg * (Lf : ℝ) * dist x y := by ring
  calc ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)) ∘L fderiv ℝ f x +
          fderiv ℝ g (f y) ∘L (fderiv ℝ f x - fderiv ℝ f y)‖
      ≤ ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)) ∘L fderiv ℝ f x‖ +
          ‖fderiv ℝ g (f y) ∘L (fderiv ℝ f x - fderiv ℝ f y)‖ := norm_add_le _ _
    _ ≤ (Lg : ℝ) * (Mf : ℝ) * Bf * dist x y + Bg * (Lf : ℝ) * dist x y := add_le_add h1 h2
    _ = L * dist x y := by rw [hLdef]; ring

end IsC1LipAt

/-! ### Neumann series invertibility and Banach-space `C^{1,1}` implicit function theorem -/

section BanachIFT

variable {E₁ E₂ E₂' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂'] [CompleteSpace E₂']

/-- If `‖T‖ < 1` on a Banach space `E₂`, then `id - T` is invertible as a continuous linear map. -/
lemma isInvertible_id_sub_of_norm_lt_one {T : E₂ →L[ℝ] E₂} (hT : ‖T‖ < 1) :
    (ContinuousLinearMap.id ℝ E₂ - T).IsInvertible := by
  have hu : IsUnit (1 - T) := isUnit_one_sub_of_norm_lt_one hT
  obtain ⟨u, hu⟩ := hu
  refine ⟨ContinuousLinearEquiv.equivOfInverse (u : E₂ →L[ℝ] E₂)
    ((u⁻¹ : (E₂ →L[ℝ] E₂)ˣ) : E₂ →L[ℝ] E₂)
    (fun x => by
      have h : ((u⁻¹ : (E₂ →L[ℝ] E₂)ˣ) : E₂ →L[ℝ] E₂) (((u : (E₂ →L[ℝ] E₂)ˣ) : E₂ →L[ℝ] E₂) x) =
          (((u⁻¹ * u : (E₂ →L[ℝ] E₂)ˣ) : E₂ →L[ℝ] E₂) x) := rfl
      rw [h, inv_mul_cancel]; rfl)
    (fun x => by
      have h : ((u : (E₂ →L[ℝ] E₂)ˣ) : E₂ →L[ℝ] E₂) (((u⁻¹ : (E₂ →L[ℝ] E₂)ˣ) : E₂ →L[ℝ] E₂) x) =
          (((u * u⁻¹ : (E₂ →L[ℝ] E₂)ˣ) : E₂ →L[ℝ] E₂) x) := rfl
      rw [h, mul_inv_cancel]; rfl), ?_⟩
  ext x
  change ((u : (E₂ →L[ℝ] E₂)ˣ) : E₂ →L[ℝ] E₂) x = (ContinuousLinearMap.id ℝ E₂ - T) x
  rw [hu]
  rfl

/-- Openness of invertible operators on a Banach space: if `A₀` is invertible, every `A` with
`‖A - A₀‖ < (‖A₀.inverse‖ + 1)⁻¹` is invertible. -/
lemma isInvertible_of_norm_sub_lt {A₀ A : E₂ →L[ℝ] E₂} (hA₀ : A₀.IsInvertible)
    (hclose : ‖A - A₀‖ < (‖A₀.inverse‖ + 1)⁻¹) : A.IsInvertible := by
  obtain ⟨e, rfl⟩ := hA₀
  have hinv_eq : (e : E₂ →L[ℝ] E₂).inverse = (e.symm : E₂ →L[ℝ] E₂) :=
    ContinuousLinearMap.inverse_equiv e
  let T : E₂ →L[ℝ] E₂ := (e.symm : E₂ →L[ℝ] E₂) ∘L ((e : E₂ →L[ℝ] E₂) - A)
  have hT : ‖T‖ < 1 := by
    have h1 : ‖T‖ ≤ ‖(e.symm : E₂ →L[ℝ] E₂)‖ * ‖(e : E₂ →L[ℝ] E₂) - A‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    rw [norm_sub_rev, ← hinv_eq] at h1
    have hpos : 0 < ‖(e : E₂ →L[ℝ] E₂).inverse‖ + 1 := by positivity
    have hlt : (‖(e : E₂ →L[ℝ] E₂).inverse‖ + 1) * ‖A - (e : E₂ →L[ℝ] E₂)‖ < 1 := by
      have hdiv : ‖A - (e : E₂ →L[ℝ] E₂)‖ < 1 / (‖(e : E₂ →L[ℝ] E₂).inverse‖ + 1) := by
        simpa [one_div] using hclose
      have h' := (lt_div_iff₀' hpos).mp hdiv
      linarith
    have h2 : ‖(e : E₂ →L[ℝ] E₂).inverse‖ * ‖A - (e : E₂ →L[ℝ] E₂)‖ ≤
        (‖(e : E₂ →L[ℝ] E₂).inverse‖ + 1) * ‖A - (e : E₂ →L[ℝ] E₂)‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  obtain ⟨eT, heT⟩ := isInvertible_id_sub_of_norm_lt_one hT
  refine ⟨eT.trans e, ?_⟩
  ext x
  have h1 : ((eT.trans e : E₂ ≃L[ℝ] E₂) : E₂ →L[ℝ] E₂) x = e ((eT : E₂ →L[ℝ] E₂) x) := rfl
  rw [h1, heT]
  simp [T]

omit [CompleteSpace E₂] in
/-- If `Φ : E₂ → E₂` is Fréchet differentiable at `y₀` and `K`-Lipschitz on a neighborhood of `y₀`
with `K < 1`, then `‖fderiv ℝ Φ y₀‖ ≤ K < 1`, so `id - fderiv ℝ Φ y₀` is invertible. -/
lemma norm_fderiv_le_of_lipschitzOn {Φ : E₂ → E₂} {y₀ : E₂} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hd : DifferentiableAt ℝ Φ y₀)
    (hlip : ∀ y ∈ ball y₀ r, ‖Φ y - Φ y₀‖ ≤ K * ‖y - y₀‖) :
    ‖fderiv ℝ Φ y₀‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hderiv : HasDerivAt (fun t : ℝ => Φ (y₀ + t • v)) (fderiv ℝ Φ y₀ v) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
    have hd0 : HasFDerivAt Φ (fderiv ℝ Φ y₀) (y₀ + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    have hcomp := hd0.comp_hasDerivAt (0 : ℝ) hpath
    simpa [Function.comp_def] using hcomp
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * ‖Φ (y₀ + t • v) - Φ y₀‖) (𝓝[>] 0)
      (𝓝 ‖fderiv ℝ Φ y₀ v‖) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv).norm
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t (ht : 0 < t) => ne_of_gt ht
    have h2 := h1.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope, vsub_eq_sub, norm_smul, abs_of_pos ht]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * ‖Φ (y₀ + t • v) - Φ y₀‖ ≤ K * ‖v‖ := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr hvpos)] with t ht
    have hmem : y₀ + t • v ∈ ball y₀ r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact (lt_div_iff₀ hvpos).mp ht.2
    have hb := hlip (y₀ + t • v) hmem
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hb
    calc t⁻¹ * ‖Φ (y₀ + t • v) - Φ y₀‖ ≤ t⁻¹ * (K * (t * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.1.le)
      _ = K * ‖v‖ := by field_simp [ht.1.ne']
  exact le_of_tendsto hlim hev

omit [CompleteSpace E₂] in
/-- If `J ∘ Φ ∘ J.symm` is a local `K`-contraction (`K < 1`) for a continuous linear equivalence
`J : E₂ ≃L[ℝ] E₂'`, and `Φ` is differentiable at `y₀`, then `id - fderiv ℝ Φ y₀` is invertible. -/
lemma isInvertible_id_sub_of_equiv_contraction {Φ : E₂ → E₂} {y₀ : E₂}
    (J : E₂ ≃L[ℝ] E₂') {r K : ℝ} (hr : 0 < r) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hd : DifferentiableAt ℝ Φ y₀)
    (hlip : ∀ y ∈ ball (J y₀) r, ‖J (Φ (J.symm y)) - J (Φ y₀)‖ ≤ K * ‖y - J y₀‖) :
    (ContinuousLinearMap.id ℝ E₂ - fderiv ℝ Φ y₀).IsInvertible := by
  let Ψ : E₂' → E₂' := fun y => J (Φ (J.symm y))
  have hdΨ : HasFDerivAt Ψ ((J : E₂ →L[ℝ] E₂') ∘L fderiv ℝ Φ y₀ ∘L (J.symm : E₂' →L[ℝ] E₂))
      (J y₀) := by
    have h1 : HasFDerivAt (fun z => J z) (J : E₂ →L[ℝ] E₂') (Φ (J.symm (J y₀))) := J.hasFDerivAt
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ y₀) (J.symm (J y₀)) := by
      rw [J.symm_apply_apply]; exact hd.hasFDerivAt
    have h3 : HasFDerivAt (fun y => J.symm y) (J.symm : E₂' →L[ℝ] E₂) (J y₀) := J.symm.hasFDerivAt
    have hcomp := (h1.comp (J.symm (J y₀)) h2).comp (J y₀) h3
    simpa [Ψ, Function.comp_def, ContinuousLinearMap.comp_assoc] using hcomp
  have hnorm : ‖fderiv ℝ Ψ (J y₀)‖ ≤ K := by
    refine norm_fderiv_le_of_lipschitzOn hr hK0 hdΨ.differentiableAt fun y hy => ?_
    simpa [Ψ] using hlip y hy
  have hinvΨ : (ContinuousLinearMap.id ℝ E₂' - fderiv ℝ Ψ (J y₀)).IsInvertible :=
    isInvertible_id_sub_of_norm_lt_one (lt_of_le_of_lt hnorm hK1)
  rw [hdΨ.fderiv] at hinvΨ
  obtain ⟨e, he⟩ := hinvΨ
  refine ⟨J.trans (e.trans J.symm), ?_⟩
  ext v
  have h1 : (J.trans (e.trans J.symm) : E₂ →L[ℝ] E₂) v = J.symm ((e : E₂' →L[ℝ] E₂') (J v)) := rfl
  rw [h1, he]
  simp

/-- **Banach-space `C^{1,1}` Implicit Function Theorem**: if `F : E₁ × E₂ → E₂` is `C^{1,1}` at
`(x₀, y₀)` with invertible partial derivative `D₂ F(x₀, y₀)`, then the implicit function `ψ`
defined by `F (x, ψ x) = F (x₀, y₀)` is `C^{1,1}` at `x₀`. -/
theorem IsC1LipAt.implicitFunction {F : E₁ × E₂ → E₂} {x₀ : E₁} {y₀ : E₂}
    (hF : IsC1LipAt F (x₀, y₀))
    (hinv : (fderiv ℝ F (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    ∃ ψ : E₁ → E₂,
      ψ x₀ = y₀ ∧
      IsC1LipAt ψ x₀ ∧
      (∀ᶠ v : E₁ × E₂ in 𝓝 (x₀, y₀), F v = F (x₀, y₀) ↔ ψ v.1 = v.2) := by
  have hcd1 : ContDiffAt ℝ 1 F (x₀, y₀) := hF.contDiffAt_one
  have h1 : ((1 : WithTop ℕ∞)) ≠ 0 := by simp
  set ψ := hcd1.implicitFunction h1 hinv with hψdef
  have hψ0 : ψ x₀ = y₀ := hcd1.implicitFunction_apply_self h1 hinv
  have hψcd : ContDiffAt ℝ 1 ψ x₀ := hcd1.contDiffAt_implicitFunction h1 hinv
  have hiff : ∀ᶠ v : E₁ × E₂ in 𝓝 (x₀, y₀), F v = F (x₀, y₀) ↔ ψ v.1 = v.2 :=
    hcd1.eventually_apply_eq_iff_implicitFunction h1 hinv
  have happ : ∀ᶠ x in 𝓝 x₀, F (x, ψ x) = F (x₀, y₀) :=
    hcd1.eventually_apply_implicitFunction h1 hinv
  refine ⟨ψ, hψ0, ?_, hiff⟩
  -- Prove `IsC1LipAt ψ x₀` from the explicit formula `fderiv ψ x = -(D₂ F(x, ψ x))⁻¹ ∘L D₁ F(x, ψ x)`.
  obtain ⟨rF, hrF, LF, hdF, hlipF⟩ := hF
  -- `ψ` is `C¹` near `x₀`, hence locally Lipschitz on a ball around `x₀`.
  obtain ⟨uψ, huψ, hcdψ⟩ := hψcd.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨rψ1, hrψ1, hsubψ⟩ := Metric.mem_nhds_iff.mp huψ
  have hcdψ_ball : ContDiffOn ℝ 1 ψ (ball x₀ rψ1) := hcdψ.mono hsubψ
  have hcont_dψ : ContinuousAt (fderiv ℝ ψ) x₀ :=
    (hcdψ_ball.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hrψ1))).continuousAt_fderiv (by simp)
  obtain ⟨rψ2, hrψ2, hdψbd⟩ := Metric.continuousAt_iff.mp hcont_dψ 1 one_pos
  have hcont_pair : ContinuousAt (fun x => (x, ψ x)) x₀ :=
    continuousAt_id.prodMk (hψcd.continuousAt)
  -- `A ↦ A.inverse` is `C^∞` at `A₀ = D₂ F(x₀, y₀)`, hence `IsC1LipAt` and locally Lipschitz.
  let A₀ : E₂ →L[ℝ] E₂ := fderiv ℝ F (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂
  have hinv_lip : ∃ rI > 0, ∃ LI : NNReal,
      (∀ A ∈ ball A₀ rI, A.IsInvertible) ∧
      LipschitzOnWith LI (ContinuousLinearMap.inverse : (E₂ →L[ℝ] E₂) → (E₂ →L[ℝ] E₂))
        (ball A₀ rI) := by
    have hcdI : ContDiffAt ℝ 2 (ContinuousLinearMap.inverse : (E₂ →L[ℝ] E₂) → (E₂ →L[ℝ] E₂)) A₀ :=
      hinv.contDiffAt_map_inverse
    obtain ⟨rI1, hrI1, LI, hLI⟩ := (IsC1LipAt.of_contDiffAt_two hcdI).exists_lipschitzOn
    set rI2 : ℝ := (‖A₀.inverse‖ + 1)⁻¹
    have hrI2 : 0 < rI2 := by positivity
    refine ⟨min rI1 rI2, lt_min hrI1 hrI2, LI, fun A hA => ?_,
      hLI.mono (ball_subset_ball (min_le_left _ _))⟩
    have hA2 : ‖A - A₀‖ < rI2 := by
      rw [← dist_eq_norm]; exact mem_ball.mp (ball_subset_ball (min_le_right _ _) hA)
    exact isInvertible_of_norm_sub_lt hinv hA2
  obtain ⟨rI, hrI, LI, hinv_ball, hLI⟩ := hinv_lip
  -- Shrink radius `r` so all conditions hold on `ball x₀ r`.
  have hcont_A : ContinuousAt (fun x => fderiv ℝ F (x, ψ x) ∘L ContinuousLinearMap.inr ℝ E₁ E₂) x₀ := by
    have h1 : ContinuousAt (fderiv ℝ F) (x₀, y₀) :=
      hlipF.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hrF))
    have hpair' : ContinuousAt (fun x => (x, ψ x)) x₀ := hcont_pair
    have h2 : ContinuousAt (fun x => fderiv ℝ F (x, ψ x)) x₀ := by
      change ContinuousAt (fderiv ℝ F ∘ fun x => (x, ψ x)) x₀
      exact ContinuousAt.comp (by simpa [hψ0] using h1) hpair'
    let postInr : (E₁ × E₂ →L[ℝ] E₂) →L[ℝ] (E₂ →L[ℝ] E₂) :=
      (ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) E₂).flip (ContinuousLinearMap.inr ℝ E₁ E₂)
    exact postInr.continuous.continuousAt.comp h2
  have hA0_eq : fderiv ℝ F (x₀, ψ x₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂ = A₀ := by
    simp [A₀, hψ0]
  obtain ⟨rA, hrA, hAball⟩ := Metric.continuousAt_iff.mp hcont_A rI hrI
  obtain ⟨rP, hrP, hPball⟩ := Metric.continuousAt_iff.mp hcont_pair rF hrF
  obtain ⟨rE, hrE, hEapp⟩ := Metric.eventually_nhds_iff.mp happ
  set r := min (min (min rψ1 rψ2) (min rA rP)) rE
  have hr : 0 < r := lt_min (lt_min (lt_min hrψ1 hrψ2) (lt_min hrA hrP)) hrE
  have hr_rψ1 : ball x₀ r ⊆ ball x₀ rψ1 :=
    ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hr_rψ2 : ball x₀ r ⊆ ball x₀ rψ2 :=
    ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hr_rA : ball x₀ r ⊆ ball x₀ rA :=
    ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hr_rP : ball x₀ r ⊆ ball x₀ rP :=
    ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hr_rE : ball x₀ r ⊆ ball x₀ rE := ball_subset_ball (min_le_right _ _)
  -- `ψ` is Lipschitz on `ball x₀ r`.
  set Mψ : ℝ := ‖fderiv ℝ ψ x₀‖ + 1 with hMψdef
  have hMψnn : 0 ≤ Mψ := by rw [hMψdef]; positivity
  have hψ_diff : ∀ x ∈ ball x₀ r, DifferentiableAt ℝ ψ x := fun x hx =>
    (hcdψ_ball.differentiableOn (by simp) x (hr_rψ1 hx)).differentiableAt
      (isOpen_ball.mem_nhds (hr_rψ1 hx))
  have hψ_lip : LipschitzOnWith ⟨Mψ, hMψnn⟩ ψ (ball x₀ r) := by
    refine (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx => (hψ_diff x hx).hasFDerivAt.hasFDerivWithinAt) fun x hx => ?_
    change ‖fderiv ℝ ψ x‖ ≤ Mψ
    have h1 := hdψbd (mem_ball.mp (hr_rψ2 hx))
    rw [dist_eq_norm] at h1
    have h2 : ‖fderiv ℝ ψ x‖ ≤ ‖fderiv ℝ ψ x - fderiv ℝ ψ x₀‖ + ‖fderiv ℝ ψ x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (fderiv ℝ ψ x - fderiv ℝ ψ x₀) (fderiv ℝ ψ x₀)
    linarith
  -- Pair map `x ↦ (x, ψ x)` is Lipschitz on `ball x₀ r` and lands in `ball (x₀, y₀) rF`.
  have hpair_mem : ∀ x ∈ ball x₀ r, (x, ψ x) ∈ ball (x₀, y₀) rF := fun x hx => by
    have := hPball (mem_ball.mp (hr_rP hx))
    rwa [hψ0] at this
  have hpair_lip : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      dist (x, ψ x) (y, ψ y) ≤ max 1 Mψ * dist x y := by
    intro x hx y hy
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · exact le_mul_of_one_le_left dist_nonneg (le_max_left 1 Mψ)
    · exact (hψ_lip.dist_le_mul x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 Mψ) dist_nonneg)
  -- At every `x ∈ ball x₀ r`, compute `fderiv ℝ ψ x = -(D₂ F(x, ψ x))⁻¹ ∘L D₁ F(x, ψ x)`.
  let D1 : E₁ → (E₁ →L[ℝ] E₂) := fun x => fderiv ℝ F (x, ψ x) ∘L ContinuousLinearMap.inl ℝ E₁ E₂
  let D2 : E₁ → (E₂ →L[ℝ] E₂) := fun x => fderiv ℝ F (x, ψ x) ∘L ContinuousLinearMap.inr ℝ E₁ E₂
  have hD2_mem : ∀ x ∈ ball x₀ r, D2 x ∈ ball A₀ rI := fun x hx => by
    have := hAball (mem_ball.mp (hr_rA hx))
    rwa [hA0_eq] at this
  have hfdψ_eq : ∀ x ∈ ball x₀ r, fderiv ℝ ψ x = -((D2 x).inverse ∘L D1 x) := by
    intro x hx
    have heq_const : (fun z => F (z, ψ z)) =ᶠ[𝓝 x] fun _ => F (x₀, y₀) := by
      filter_upwards [isOpen_ball.mem_nhds (hr_rE hx)] with z hz
      exact hEapp (mem_ball.mp hz)
    have hcomp : HasFDerivAt (fun z => F (z, ψ z))
        (fderiv ℝ F (x, ψ x) ∘L (ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ ψ x)) x :=
      (hdF (x, ψ x) (hpair_mem x hx)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hψ_diff x hx).hasFDerivAt)
    have hzero : fderiv ℝ F (x, ψ x) ∘L (ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ ψ x) = 0 := by
      have h0 : HasFDerivAt (fun z => F (z, ψ z)) 0 x :=
        (hasFDerivAt_const (𝕜 := ℝ) (F (x₀, y₀)) x).congr_of_eventuallyEq heq_const
      exact hcomp.unique h0
    have hinv_x : (D2 x).IsInvertible := hinv_ball (D2 x) (hD2_mem x hx)
    ext v
    have h0v := congrArg (fun L => L v) hzero
    have hsplit : fderiv ℝ F (x, ψ x) (v, fderiv ℝ ψ x v) = D1 x v + D2 x (fderiv ℝ ψ x v) := by
      have hdecomp : (v, fderiv ℝ ψ x v) =
          ContinuousLinearMap.inl ℝ E₁ E₂ v + ContinuousLinearMap.inr ℝ E₁ E₂ (fderiv ℝ ψ x v) := by
        ext <;> simp
      rw [hdecomp, map_add]
      rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at h0v
    rw [hsplit] at h0v
    have hsolve : D2 x (fderiv ℝ ψ x v) = -D1 x v := eq_neg_of_add_eq_zero_right h0v
    have hleft : (D2 x).inverse (D2 x (fderiv ℝ ψ x v)) = fderiv ℝ ψ x v := by
      obtain ⟨e, he⟩ := hinv_x
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply _
    rw [← hleft, hsolve, map_neg]
    simp
  -- Bound and Lipschitz estimate on `D1` and `(D2 ·).inverse` on `ball x₀ r`.
  set Kpair : ℝ := max 1 Mψ
  have hKpair : 0 ≤ Kpair := by positivity
  have hD1_lip : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖D1 x - D1 y‖ ≤ (LF : ℝ) * Kpair * dist x y := by
    intro x hx y hy
    have h1 := hlipF.dist_le_mul (x, ψ x) (hpair_mem x hx) (y, ψ y) (hpair_mem y hy)
    rw [dist_eq_norm] at h1
    have hinl : ‖ContinuousLinearMap.inl ℝ E₁ E₂‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    calc ‖D1 x - D1 y‖ = ‖(fderiv ℝ F (x, ψ x) - fderiv ℝ F (y, ψ y)) ∘L
            ContinuousLinearMap.inl ℝ E₁ E₂‖ := by congr 1
      _ ≤ ‖fderiv ℝ F (x, ψ x) - fderiv ℝ F (y, ψ y)‖ * ‖ContinuousLinearMap.inl ℝ E₁ E₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ F (x, ψ x) - fderiv ℝ F (y, ψ y)‖ := mul_le_of_le_one_right (norm_nonneg _) hinl
      _ ≤ (LF : ℝ) * (Kpair * dist x y) :=
          h1.trans (mul_le_mul_of_nonneg_left (hpair_lip x hx y hy) LF.coe_nonneg)
      _ = (LF : ℝ) * Kpair * dist x y := by ring
  have hD2_lip : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖D2 x - D2 y‖ ≤ (LF : ℝ) * Kpair * dist x y := by
    intro x hx y hy
    have h1 := hlipF.dist_le_mul (x, ψ x) (hpair_mem x hx) (y, ψ y) (hpair_mem y hy)
    rw [dist_eq_norm] at h1
    have hinr : ‖ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    calc ‖D2 x - D2 y‖ = ‖(fderiv ℝ F (x, ψ x) - fderiv ℝ F (y, ψ y)) ∘L
            ContinuousLinearMap.inr ℝ E₁ E₂‖ := by congr 1
      _ ≤ ‖fderiv ℝ F (x, ψ x) - fderiv ℝ F (y, ψ y)‖ * ‖ContinuousLinearMap.inr ℝ E₁ E₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ F (x, ψ x) - fderiv ℝ F (y, ψ y)‖ := mul_le_of_le_one_right (norm_nonneg _) hinr
      _ ≤ (LF : ℝ) * (Kpair * dist x y) :=
          h1.trans (mul_le_mul_of_nonneg_left (hpair_lip x hx y hy) LF.coe_nonneg)
      _ = (LF : ℝ) * Kpair * dist x y := by ring
  have hD2inv_lip : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖(D2 x).inverse - (D2 y).inverse‖ ≤ (LI : ℝ) * ((LF : ℝ) * Kpair) * dist x y := by
    intro x hx y hy
    have h1 := hLI.dist_le_mul (D2 x) (hD2_mem x hx) (D2 y) (hD2_mem y hy)
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact h1.trans (by
      calc (LI : ℝ) * ‖D2 x - D2 y‖ ≤ (LI : ℝ) * ((LF : ℝ) * Kpair * dist x y) :=
            mul_le_mul_of_nonneg_left (hD2_lip x hx y hy) LI.coe_nonneg
        _ = (LI : ℝ) * ((LF : ℝ) * Kpair) * dist x y := by ring)
  set B1 : ℝ := ‖D1 x₀‖ + (LF : ℝ) * Kpair * r
  set B2 : ℝ := ‖A₀.inverse‖ + (LI : ℝ) * rI
  have hB1 : ∀ x ∈ ball x₀ r, ‖D1 x‖ ≤ B1 := by
    intro x hx
    have h1 := hD1_lip x hx x₀ (mem_ball_self hr)
    have hx' : dist x x₀ < r := mem_ball.mp hx
    have h2 : ‖D1 x‖ ≤ ‖D1 x - D1 x₀‖ + ‖D1 x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (D1 x - D1 x₀) (D1 x₀)
    have hnn : 0 ≤ (LF : ℝ) * Kpair := by positivity
    nlinarith
  have hB2 : ∀ x ∈ ball x₀ r, ‖(D2 x).inverse‖ ≤ B2 := by
    intro x hx
    have h1 := hLI.dist_le_mul (D2 x) (hD2_mem x hx) A₀ (mem_ball_self hrI)
    rw [dist_eq_norm] at h1
    have h2 : ‖(D2 x).inverse‖ ≤ ‖(D2 x).inverse - A₀.inverse‖ + ‖A₀.inverse‖ := by
      simpa [sub_add_cancel] using norm_add_le ((D2 x).inverse - A₀.inverse) A₀.inverse
    have h3 : dist (D2 x) A₀ < rI := mem_ball.mp (hD2_mem x hx)
    nlinarith [LI.coe_nonneg]
  set Lψ : ℝ := (LI : ℝ) * ((LF : ℝ) * Kpair) * B1 + B2 * ((LF : ℝ) * Kpair) with hLψdef
  have hB1nn : 0 ≤ B1 := by positivity
  have hB2nn : 0 ≤ B2 := by positivity
  have hLψnn : 0 ≤ Lψ := by rw [hLψdef]; positivity
  refine ⟨r, hr, Real.toNNReal Lψ, hψ_diff, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.coe_toNNReal Lψ hLψnn]
  rw [hfdψ_eq x hx, hfdψ_eq y hy, dist_eq_norm]
  have hsplit : -((D2 x).inverse ∘L D1 x) - -((D2 y).inverse ∘L D1 y) =
      -((D2 x).inverse - (D2 y).inverse) ∘L D1 x - (D2 y).inverse ∘L (D1 x - D1 y) := by
    ext v; simp; abel
  rw [hsplit]
  have h1 : ‖-((D2 x).inverse - (D2 y).inverse) ∘L D1 x‖ ≤
      (LI : ℝ) * ((LF : ℝ) * Kpair) * B1 * dist x y := by
    rw [norm_neg]
    calc ‖((D2 x).inverse - (D2 y).inverse) ∘L D1 x‖
        ≤ ‖(D2 x).inverse - (D2 y).inverse‖ * ‖D1 x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((LI : ℝ) * ((LF : ℝ) * Kpair) * dist x y) * B1 :=
          mul_le_mul (hD2inv_lip x hx y hy) (hB1 x hx) (norm_nonneg _) (by positivity)
      _ = (LI : ℝ) * ((LF : ℝ) * Kpair) * B1 * dist x y := by ring
  have h2 : ‖(D2 y).inverse ∘L (D1 x - D1 y)‖ ≤ B2 * ((LF : ℝ) * Kpair) * dist x y := by
    calc ‖(D2 y).inverse ∘L (D1 x - D1 y)‖
        ≤ ‖(D2 y).inverse‖ * ‖D1 x - D1 y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B2 * ((LF : ℝ) * Kpair * dist x y) :=
          mul_le_mul (hB2 y hy) (hD1_lip x hx y hy) (norm_nonneg _) hB2nn
      _ = B2 * ((LF : ℝ) * Kpair) * dist x y := by ring
  calc ‖-((D2 x).inverse - (D2 y).inverse) ∘L D1 x - (D2 y).inverse ∘L (D1 x - D1 y)‖
      ≤ ‖-((D2 x).inverse - (D2 y).inverse) ∘L D1 x‖ + ‖(D2 y).inverse ∘L (D1 x - D1 y)‖ :=
        norm_sub_le _ _
    _ ≤ (LI : ℝ) * ((LF : ℝ) * Kpair) * B1 * dist x y + B2 * ((LF : ℝ) * Kpair) * dist x y :=
        add_le_add h1 h2
    _ = Lψ * dist x y := by rw [hLψdef]; ring

/-- **Banach-space `C^{1,1}` Fixed-Point Regularity**: if `Φ : E₁ × E₂ → E₂` is `C^{1,1}` at
`(x₀, y₀)` with `Φ (x₀, y₀) = y₀` and `id - D₂ Φ (x₀, y₀)` invertible (e.g. from a contraction),
then the local fixed point `x ↦ ψ x` solving `Φ (x, ψ x) = ψ x` is `C^{1,1}` at `x₀`. -/
theorem IsC1LipAt.fixedPoint {Φ : E₁ × E₂ → E₂} {x₀ : E₁} {y₀ : E₂}
    (hΦ : IsC1LipAt Φ (x₀, y₀)) (hfix : Φ (x₀, y₀) = y₀)
    (hinv : (ContinuousLinearMap.id ℝ E₂ -
      fderiv ℝ Φ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    ∃ ψ : E₁ → E₂,
      ψ x₀ = y₀ ∧
      IsC1LipAt ψ x₀ ∧
      (∀ᶠ v : E₁ × E₂ in 𝓝 (x₀, y₀), Φ v = v.2 ↔ ψ v.1 = v.2) := by
  let F : E₁ × E₂ → E₂ := fun v => v.2 - Φ v
  have hF : IsC1LipAt F (x₀, y₀) := (IsC1LipAt.snd (x₀, y₀)).sub hΦ
  have hFd : HasFDerivAt F (ContinuousLinearMap.snd ℝ E₁ E₂ - fderiv ℝ Φ (x₀, y₀)) (x₀, y₀) :=
    (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.sub hΦ.differentiableAt.hasFDerivAt
  have hinvF : (fderiv ℝ F (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible := by
    rw [hFd.fderiv]
    have heq : (ContinuousLinearMap.snd ℝ E₁ E₂ - fderiv ℝ Φ (x₀, y₀)) ∘L
        ContinuousLinearMap.inr ℝ E₁ E₂ =
        ContinuousLinearMap.id ℝ E₂ - fderiv ℝ Φ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E₁ E₂ := by
      ext v; simp
    rwa [heq]
  obtain ⟨ψ, hψ0, hψc1, hiff⟩ := hF.implicitFunction hinvF
  refine ⟨ψ, hψ0, hψc1, ?_⟩
  filter_upwards [hiff] with v hv
  have hF0 : F (x₀, y₀) = 0 := by simp [F, hfix]
  rw [hF0] at hv
  constructor
  · intro hΦv
    exact hv.mp (by simp [F, hΦv])
  · intro hψv
    have h0 := hv.mpr hψv
    simp only [F, sub_eq_zero] at h0
    exact h0.symm

end BanachIFT

/-! ### Universal `C^{1,1}` criterion for maps into `Ici (0 : ℝ) →ᵇ ℝ` -/

section BCFCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Universal `C^{1,1}` criterion into `Ici (0 : ℝ) →ᵇ ℝ`**:
to prove `Φ : X → (Ici (0 : ℝ) →ᵇ ℝ)` is `IsC1LipAt` at `p₀` with derivative `DΦ`, it suffices
that on a ball `ball p₀ r`:
1. along every line segment `s ↦ p + s • h` inside `ball p₀ r`, at every fixed `y ≥ 0`,
   the scalar path `s ↦ Φ (p + s • h) y` has derivative `DΦ (p + s • h) h y`;
2. `|DΦ p₁ h y - DΦ p₂ h y| ≤ L * ‖p₁ - p₂‖ * ‖h‖` uniformly for `p₁, p₂ ∈ ball p₀ r`, `h : X`,
   and `y : Ici (0 : ℝ)`. -/
theorem isC1LipAt_bcf_of_segment_deriv {Φ : X → (Ici (0 : ℝ) →ᵇ ℝ)}
    {DΦ : X → (X →L[ℝ] (Ici (0 : ℝ) →ᵇ ℝ))} {p₀ : X} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hseg : ∀ p ∈ ball p₀ r, ∀ h : X, (∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ ball p₀ r) →
      ∀ y : Ici (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Φ (p + t • h) y) (DΦ (p + s • h) h y) s)
    (hlip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ h : X, ∀ y : Ici (0 : ℝ),
      |DΦ p₁ h y - DΦ p₂ h y| ≤ L * ‖p₁ - p₂‖ * ‖h‖) :
    (∀ p ∈ ball p₀ r, HasFDerivAt Φ (DΦ p) p) ∧
    LipschitzOnWith (Real.toNNReal L) DΦ (ball p₀ r) ∧
    IsC1LipAt Φ p₀ := by
  have hDlip : LipschitzOnWith (Real.toNNReal L) DΦ (ball p₀ r) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p₁ hp₁ p₂ hp₂
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun y => ?_
    simpa [Real.norm_eq_abs] using hlip p₁ hp₁ p₂ hp₂ h y
  have hfd : ∀ p ∈ ball p₀ r, HasFDerivAt Φ (DΦ p) p := by
    intro p hp
    have hδ : 0 < r - dist p p₀ := sub_pos.mpr (mem_ball.mp hp)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hε : 0 < min (r - dist p p₀) (c / (L + 1)) := lt_min hδ (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : X) hε] with h hh
    rw [mem_ball_zero_iff] at hh
    have hh1 : ‖h‖ < r - dist p p₀ := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : ‖h‖ < c / (L + 1) := lt_of_lt_of_le hh (min_le_right _ _)
    have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ ball p₀ r := by
      intro s hs
      rw [mem_ball, dist_eq_norm]
      calc ‖p + s • h - p₀‖ = ‖(p - p₀) + s • h‖ := by abel_nf
        _ ≤ ‖p - p₀‖ + ‖s • h‖ := norm_add_le _ _
        _ = dist p p₀ + s * ‖h‖ := by rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        _ ≤ dist p p₀ + 1 * ‖h‖ := by gcongr; exact hs.2
        _ < r := by linarith
    have hnorm : ‖Φ (p + h) - Φ p - DΦ p h‖ ≤ L * ‖h‖ ^ 2 := by
      refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun y => ?_
      change |Φ (p + h) y - Φ p y - DΦ p h y| ≤ L * ‖h‖ ^ 2
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Φ (p + t • h) y) (DΦ (p + s • h) h y) s := by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        exact hseg p hp h hseg_mem y s hs
      have hcont : ContinuousOn (fun s : ℝ => DΦ (p + s • h) h y) (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        intro s hs
        rw [Metric.continuousWithinAt_iff]
        intro ε hε'
        refine ⟨ε / (L * ‖h‖ ^ 2 + 1), by positivity, fun t ht hst => ?_⟩
        rw [Real.dist_eq] at hst ⊢
        have hb := hlip (p + t • h) (hseg_mem t ht) (p + s • h) (hseg_mem s hs) h y
        have heq : (p + t • h) - (p + s • h) = (t - s) • h := by
          rw [sub_smul]; abel
        rw [heq, norm_smul, Real.norm_eq_abs] at hb
        have hb' : |DΦ (p + t • h) h y - DΦ (p + s • h) h y| ≤ (L * ‖h‖ ^ 2) * |t - s| := by
          calc |DΦ (p + t • h) h y - DΦ (p + s • h) h y| ≤ L * (|t - s| * ‖h‖) * ‖h‖ := hb
            _ = (L * ‖h‖ ^ 2) * |t - s| := by ring
        have hlt : (L * ‖h‖ ^ 2) * |t - s| < ε := by
          have h1 : (L * ‖h‖ ^ 2) * |t - s| ≤ (L * ‖h‖ ^ 2 + 1) * |t - s| := by
            nlinarith [abs_nonneg (t - s)]
          have h2 : (L * ‖h‖ ^ 2 + 1) * |t - s| < ε := by
            rwa [lt_div_iff₀' (by positivity)] at hst
          linarith
        exact lt_of_le_of_lt hb' hlt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      simp only [one_smul, zero_smul, add_zero] at hftc
      have hdiff : Φ (p + h) y - Φ p y - DΦ p h y =
          ∫ s in (0 : ℝ)..1, (DΦ (p + s • h) h y - DΦ p h y) := by
        rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
          hftc]
        simp
      rw [hdiff]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := L * ‖h‖ ^ 2) (f := fun s => DΦ (p + s • h) h y - DΦ p h y) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs]
        have hb := hlip (p + s • h) (hseg_mem s ⟨hs.1.le, hs.2⟩) p hp h y
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hb
        calc |DΦ (p + s • h) h y - DΦ p h y| ≤ L * (s * ‖h‖) * ‖h‖ := hb
          _ ≤ L * (1 * ‖h‖) * ‖h‖ := by gcongr; exact hs.2
          _ = L * ‖h‖ ^ 2 := by ring
      simpa [Real.norm_eq_abs] using hbd
    calc ‖Φ (p + h) - Φ p - DΦ p h‖ ≤ L * ‖h‖ ^ 2 := hnorm
      _ = (L * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have h1 : (L + 1) * ‖h‖ < c := (lt_div_iff₀' (by positivity)).mp hh2
          nlinarith [norm_nonneg h]
  exact ⟨hfd, hDlip, IsC1LipAt.of_hasFDeriv_lip hr hfd hDlip⟩

end BCFCriterion

end ThermoBlowup.ProfileC1
