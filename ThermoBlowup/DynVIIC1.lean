/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 1): Lemma `rc9:physical` (#70, full paper statement)

This file proves the full repaired statement `rc9_physical_statement'` in `ThermoBlowup/DynStmtR6.lean`
unconditionally (zero cross-track or uncounted hypotheses), in namespace `ThermoBlowup.Dyn.VIIC`:

* `rc9_physical_proved'` : `rc9_physical_statement'`

Building on `Stability.lean` (`physical_flow`, `IsMaxSol.lsc`) and `StabilityDeriv.lean`
(`stability_dSpace`, `react_deriv_diff`), we prove:
1. All iterated spatial derivatives `∂_X^k F, ∂_X^k T` exist, are jointly continuous, and are
   uniformly bounded on `[0, τ'] × ℝ` for every `τ' < τmax`, via Duhamel differentiation without
   singularity (`duhOpX_eq_duhOp_deriv`, `hasDerivAt_duhOp_x`, `freeEvol_hasDerivAt_x`).
2. The PDE holds up to `τ = 0` via `dTimeOn`, and `(F, T)` are `ContDiffOn ℝ ∞` on
   `[0, τmax) × ℝ` with all `iteratedFDerivWithin ℝ n` uniformly bounded on `[0, τ'] × ℝ`
   (by induction on `n` using the PDE `∂_τ u^{(k)} = d u^{(k+2)} ± r^{(k)}` and
   `contDiffOn_succ_iff_fderivWithin`).
3. For parametric admissible families continuous in `C_b^4`, `dSpace2` satisfies a `t = 0`-uniform
   Lipschitz estimate (`stability_dSpace2_from_zero`), yielding openness of `{(τ, θ) : τ < τmax(θ)}`,
   uniform-in-`X` continuity in `(τ, θ)`, and joint `(τ, X, θ)` continuity on `{0 ≤ τ < τmax(θ)}`
   of `(F, T), ∂_X(F, T), ∂_X²(F, T), ∂_τ(F, T)`.
-/
import ThermoBlowup.DynStmtR6
import ThermoBlowup.StabilityDeriv

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIC

/-! ### 1. Admissible initial data: `C_b^k` bounds and `expPow` smoothness -/

lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma contDiff_iteratedDeriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

lemma admissible_exists_bound {u : ℝ → ℝ} (hu : IsAdmissibleDatum u) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv k u x| ≤ M := by
  have hc : Continuous (iteratedDeriv k u) := (contDiff_iteratedDeriv_of_infty hu.smooth k).continuous
  have hcs : HasCompactSupport (iteratedDeriv k u) := hasCompactSupport_iteratedDeriv hu.compactSupport k
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc
  exact ⟨max C 0, le_max_right _ _, fun x => by
    have := hC x
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)⟩

lemma admissible_c1Data_iter {u : ℝ → ℝ} (hu : IsAdmissibleDatum u) (k : ℕ) :
    ∃ M₀ M₁ : ℝ, C1Data M₀ M₁ (iteratedDeriv k u) (iteratedDeriv (k + 1) u) := by
  obtain ⟨M₀, -, hM₀⟩ := admissible_exists_bound hu k
  obtain ⟨M₁, -, hM₁⟩ := admissible_exists_bound hu (k + 1)
  have hck := contDiff_iteratedDeriv_of_infty hu.smooth k
  have hck1 := contDiff_iteratedDeriv_of_infty hu.smooth (k + 1)
  refine ⟨M₀, M₁, hck.continuous, fun x => ?_, hck1.continuous, hM₀, hM₁⟩
  rw [iteratedDeriv_succ]
  exact ((hck.differentiable (by simp)) x).hasDerivAt

lemma admissible_bddAbove {u : ℝ → ℝ} (hu : IsAdmissibleDatum u) :
    BddAbove (Set.range u) := by
  obtain ⟨M, -, hM⟩ := admissible_exists_bound hu 0
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have := hM x
  rw [iteratedDeriv_zero] at this
  exact le_trans (le_abs_self _) this

lemma contDiff_expPow (ρ : ℕ) : ContDiff ℝ ∞ (expPow ρ) := by
  unfold expPow
  exact Real.contDiff_exp.comp (contDiff_id.pow ρ)

lemma expPow_nonneg (ρ : ℕ) (y : ℝ) : 0 ≤ expPow ρ y := (expPow_pos ρ y).le

/-! ### 2. Spatial `C_b^k` regularity on `[0, τ'] × ℝ` via Duhamel iteration -/

/-- Spatial `C_b^k` regularity on `[0, τ'] × ℝ`: for every `j ≤ k`, `iteratedDeriv j (u t) x` is
jointly continuous and uniformly bounded on `[0, τ'] × ℝ`, and for `j < k` the spatial derivative
exists everywhere. -/
def SpaceCk (τ' : ℝ) (k : ℕ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ j ≤ k, ContinuousOn (Function.uncurry (fun t x => iteratedDeriv j (u t) x))
      (Icc 0 τ' ×ˢ univ) ∧
    ∃ M : ℝ, ∀ t ∈ Icc 0 τ', ∀ x : ℝ, |iteratedDeriv j (u t) x| ≤ M) ∧
  (∀ j < k, ∀ t ∈ Icc 0 τ', ∀ x : ℝ,
    HasDerivAt (fun y => iteratedDeriv j (u t) y) (iteratedDeriv (j + 1) (u t) x) x)

lemma SpaceCk.of_le {τ' : ℝ} {j k : ℕ} {u : ℝ → ℝ → ℝ} (h : SpaceCk τ' k u) (hjk : j ≤ k) :
    SpaceCk τ' j u :=
  ⟨fun i hi => h.1 i (hi.trans hjk), fun i hi => h.2 i (lt_of_lt_of_le hi hjk)⟩

lemma SpaceCk.cont_deriv {τ' : ℝ} {k : ℕ} {u : ℝ → ℝ → ℝ} (h : SpaceCk τ' k u) {j : ℕ}
    (hj : j ≤ k) :
    ContinuousOn (Function.uncurry (fun t x => iteratedDeriv j (u t) x)) (Icc 0 τ' ×ˢ univ) :=
  (h.1 j hj).1

lemma SpaceCk.bdd_deriv {τ' : ℝ} {k : ℕ} {u : ℝ → ℝ → ℝ} (h : SpaceCk τ' k u) {j : ℕ}
    (hj : j ≤ k) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 τ', ∀ x : ℝ, |iteratedDeriv j (u t) x| ≤ M :=
  (h.1 j hj).2

lemma SpaceCk.zero_of {τ' M : ℝ} {u : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 τ', ∀ x : ℝ, |u t x| ≤ M) : SpaceCk τ' 0 u := by
  refine ⟨fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  obtain rfl : j = 0 := Nat.le_zero.mp hj
  refine ⟨by simpa [iteratedDeriv_zero] using hc, M, fun t ht x => ?_⟩
  simpa [iteratedDeriv_zero] using hb t ht x

lemma SpaceCk.deriv_shift {τ' : ℝ} {k : ℕ} {u : ℝ → ℝ → ℝ} (h : SpaceCk τ' (k + 1) u) :
    SpaceCk τ' k (fun t x => deriv (u t) x) := by
  have heq : ∀ j t x, iteratedDeriv j (fun y => deriv (u t) y) x = iteratedDeriv (j + 1) (u t) x :=
    fun j t x => (iteratedDeriv_succ' (f := u t) (n := j)).symm ▸ rfl
  refine ⟨fun j hj => ?_, fun j hj t ht x => ?_⟩
  · obtain ⟨hc, M, hb⟩ := h.1 (j + 1) (Nat.add_le_add_right hj 1)
    refine ⟨hc.congr fun p _ => heq j p.1 p.2, M, fun t ht x => ?_⟩
    rw [heq j t x]; exact hb t ht x
  · have h2 := h.2 (j + 1) (Nat.add_lt_add_right hj 1) t ht x
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => heq j t y)).congr_deriv ?_
    exact (heq (j + 1) t x).symm

lemma SpaceCk.of_deriv {τ' M : ℝ} {k : ℕ} {u : ℝ → ℝ → ℝ}
    (hc0 : ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ))
    (hb0 : ∀ t ∈ Icc 0 τ', ∀ x : ℝ, |u t x| ≤ M)
    (hd0 : ∀ t ∈ Icc 0 τ', ∀ x : ℝ, DifferentiableAt ℝ (u t) x)
    (hder : SpaceCk τ' k (fun t x => deriv (u t) x)) :
    SpaceCk τ' (k + 1) u := by
  have heq : ∀ j t x, iteratedDeriv (j + 1) (u t) x = iteratedDeriv j (fun y => deriv (u t) y) x :=
    fun j t x => by rw [iteratedDeriv_succ']
  refine ⟨fun j hj => ?_, fun j hj t ht x => ?_⟩
  · cases j with
    | zero =>
      refine ⟨by simpa [iteratedDeriv_zero] using hc0, M, fun t ht x => ?_⟩
      simpa [iteratedDeriv_zero] using hb0 t ht x
    | succ m =>
      have hm : m ≤ k := Nat.le_of_succ_le_succ hj
      obtain ⟨hc, Mm, hb⟩ := hder.1 m hm
      refine ⟨hc.congr fun p _ => heq m p.1 p.2, Mm, fun t ht x => ?_⟩
      rw [heq m t x]; exact hb t ht x
  · cases j with
    | zero =>
      rw [iteratedDeriv_zero, iteratedDeriv_one]
      exact (hd0 t ht x).hasDerivAt
    | succ m =>
      have hm : m < k := Nat.lt_of_succ_lt_succ hj
      have h2 := hder.2 m hm t ht x
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => heq m t y)).congr_deriv ?_
      exact (heq (m + 1) t x).symm

lemma SpaceCk.add {τ' : ℝ} {k : ℕ} {u v : ℝ → ℝ → ℝ}
    (hu : SpaceCk τ' k u) (hv : SpaceCk τ' k v) :
    SpaceCk τ' k (fun t x => u t x + v t x) := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨Mu, hMu⟩ := hu.bdd_deriv le_rfl
    obtain ⟨Mv, hMv⟩ := hv.bdd_deriv le_rfl
    have hcu : ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hu.cont_deriv le_rfl
    have hcv : ContinuousOn (Function.uncurry v) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hv.cont_deriv le_rfl
    exact SpaceCk.zero_of (hcu.add hcv)
      (fun t ht x => (abs_add_le _ _).trans (add_le_add
        (by simpa [iteratedDeriv_zero] using hMu t ht x)
        (by simpa [iteratedDeriv_zero] using hMv t ht x)))
  | succ k ih =>
    obtain ⟨Mu, hMu⟩ := hu.bdd_deriv (Nat.zero_le _)
    obtain ⟨Mv, hMv⟩ := hv.bdd_deriv (Nat.zero_le _)
    have hcu : ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hu.cont_deriv (Nat.zero_le _)
    have hcv : ContinuousOn (Function.uncurry v) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hv.cont_deriv (Nat.zero_le _)
    have hdu : ∀ t ∈ Icc 0 τ', ∀ x, DifferentiableAt ℝ (u t) x := fun t ht x => by
      have := hu.2 0 (Nat.succ_pos k) t ht x
      rw [iteratedDeriv_zero] at this
      exact this.differentiableAt
    have hdv : ∀ t ∈ Icc 0 τ', ∀ x, DifferentiableAt ℝ (v t) x := fun t ht x => by
      have := hv.2 0 (Nat.succ_pos k) t ht x
      rw [iteratedDeriv_zero] at this
      exact this.differentiableAt
    have hder_eq : ∀ t ∈ Icc 0 τ', (fun y => deriv (fun z => u t z + v t z) y) =
        (fun y => deriv (u t) y + deriv (v t) y) := fun t ht =>
      funext fun y => deriv_add (hdu t ht y) (hdv t ht y)
    have hder := ih hu.deriv_shift hv.deriv_shift
    refine SpaceCk.of_deriv (hcu.add hcv)
      (fun t ht x => (abs_add_le _ _).trans (add_le_add
        (by simpa [iteratedDeriv_zero] using hMu t ht x)
        (by simpa [iteratedDeriv_zero] using hMv t ht x)))
      (fun t ht x => (hdu t ht x).add (hdv t ht x)) ?_
    refine ⟨fun j hj => ?_, fun j hj t ht x => ?_⟩
    · obtain ⟨hc, M, hb⟩ := hder.1 j hj
      refine ⟨hc.congr fun p hp => ?_, M, fun t ht x => ?_⟩
      · dsimp only [Function.uncurry]
        rw [hder_eq p.1 hp.1]
      · dsimp only
        rw [hder_eq t ht]; exact hb t ht x
    · dsimp only
      rw [hder_eq t ht]; exact hder.2 j hj t ht x

lemma SpaceCk.mul {τ' : ℝ} {k : ℕ} {u v : ℝ → ℝ → ℝ}
    (hu : SpaceCk τ' k u) (hv : SpaceCk τ' k v) :
    SpaceCk τ' k (fun t x => u t x * v t x) := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨Mu, hMu⟩ := hu.bdd_deriv le_rfl
    obtain ⟨Mv, hMv⟩ := hv.bdd_deriv le_rfl
    have hcu : ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hu.cont_deriv le_rfl
    have hcv : ContinuousOn (Function.uncurry v) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hv.cont_deriv le_rfl
    exact SpaceCk.zero_of (hcu.mul hcv)
      (fun t ht x => by
        rw [abs_mul]
        have hu' : |u t x| ≤ Mu := by simpa [iteratedDeriv_zero] using hMu t ht x
        have hv' : |v t x| ≤ Mv := by simpa [iteratedDeriv_zero] using hMv t ht x
        exact mul_le_mul hu' hv' (abs_nonneg _) (le_trans (abs_nonneg _) hu'))
  | succ k ih =>
    obtain ⟨Mu, hMu⟩ := hu.bdd_deriv (Nat.zero_le _)
    obtain ⟨Mv, hMv⟩ := hv.bdd_deriv (Nat.zero_le _)
    have hcu : ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hu.cont_deriv (Nat.zero_le _)
    have hcv : ContinuousOn (Function.uncurry v) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hv.cont_deriv (Nat.zero_le _)
    have hdu : ∀ t ∈ Icc 0 τ', ∀ x, DifferentiableAt ℝ (u t) x := fun t ht x => by
      have := hu.2 0 (Nat.succ_pos k) t ht x
      rw [iteratedDeriv_zero] at this
      exact this.differentiableAt
    have hdv : ∀ t ∈ Icc 0 τ', ∀ x, DifferentiableAt ℝ (v t) x := fun t ht x => by
      have := hv.2 0 (Nat.succ_pos k) t ht x
      rw [iteratedDeriv_zero] at this
      exact this.differentiableAt
    have hder_eq : ∀ t ∈ Icc 0 τ', (fun y => deriv (fun z => u t z * v t z) y) =
        (fun y => deriv (u t) y * v t y + u t y * deriv (v t) y) := fun t ht =>
      funext fun y => deriv_mul (hdu t ht y) (hdv t ht y)
    have hder := (ih hu.deriv_shift (hv.of_le (Nat.le_succ k))).add
      (ih (hu.of_le (Nat.le_succ k)) hv.deriv_shift)
    refine SpaceCk.of_deriv (hcu.mul hcv)
      (fun t ht x => by
        rw [abs_mul]
        have hu' : |u t x| ≤ Mu := by simpa [iteratedDeriv_zero] using hMu t ht x
        have hv' : |v t x| ≤ Mv := by simpa [iteratedDeriv_zero] using hMv t ht x
        exact mul_le_mul hu' hv' (abs_nonneg _) (le_trans (abs_nonneg _) hu'))
      (fun t ht x => (hdu t ht x).mul (hdv t ht x)) ?_
    refine ⟨fun j hj => ?_, fun j hj t ht x => ?_⟩
    · obtain ⟨hc, M, hb⟩ := hder.1 j hj
      refine ⟨hc.congr fun p hp => ?_, M, fun t ht x => ?_⟩
      · dsimp only [Function.uncurry]
        rw [hder_eq p.1 hp.1]
      · dsimp only
        rw [hder_eq t ht]; exact hb t ht x
    · dsimp only
      rw [hder_eq t ht]; exact hder.2 j hj t ht x

lemma SpaceCk.comp_smooth {τ' : ℝ} {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {u : ℝ → ℝ → ℝ} (hu : SpaceCk τ' k u) :
    SpaceCk τ' k (fun t x => g (u t x)) := by
  induction k generalizing g u with
  | zero =>
    obtain ⟨Mu, hMu⟩ := hu.bdd_deriv le_rfl
    obtain ⟨G, -, hG⟩ := exists_bound_on_Icc hg.continuous Mu
    have hcu : ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hu.cont_deriv le_rfl
    exact SpaceCk.zero_of (hg.continuous.comp_continuousOn hcu)
      (fun t ht x => hG _ (by simpa [iteratedDeriv_zero] using hMu t ht x))
  | succ k ih =>
    obtain ⟨Mu, hMu⟩ := hu.bdd_deriv (Nat.zero_le _)
    obtain ⟨G, -, hG⟩ := exists_bound_on_Icc hg.continuous Mu
    have hcu : ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ) := by
      simpa [iteratedDeriv_zero] using hu.cont_deriv (Nat.zero_le _)
    have hdu : ∀ t ∈ Icc 0 τ', ∀ x, DifferentiableAt ℝ (u t) x := fun t ht x => by
      have := hu.2 0 (Nat.succ_pos k) t ht x
      rw [iteratedDeriv_zero] at this
      exact this.differentiableAt
    have hdg : ∀ y, DifferentiableAt ℝ g y := fun y => (hg.differentiable (by simp)) y
    have hder_eq : ∀ t ∈ Icc 0 τ', (fun y => deriv (fun z => g (u t z)) y) =
        (fun y => deriv g (u t y) * deriv (u t) y) := fun t ht =>
      funext fun y => ((hdg (u t y)).hasDerivAt.comp y (hdu t ht y).hasDerivAt).deriv
    have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have hder := (ih hg' (hu.of_le (Nat.le_succ k))).mul hu.deriv_shift
    refine SpaceCk.of_deriv (hg.continuous.comp_continuousOn hcu)
      (fun t ht x => hG _ (by simpa [iteratedDeriv_zero] using hMu t ht x))
      (fun t ht x => (hdg (u t x)).comp x (hdu t ht x)) ?_
    refine ⟨fun j hj => ?_, fun j hj t ht x => ?_⟩
    · obtain ⟨hc, M, hb⟩ := hder.1 j hj
      refine ⟨hc.congr fun p hp => ?_, M, fun t ht x => ?_⟩
      · dsimp only [Function.uncurry]
        rw [hder_eq p.1 hp.1]
      · dsimp only
        rw [hder_eq t ht]; exact hb t ht x
    · dsimp only
      rw [hder_eq t ht]; exact hder.2 j hj t ht x

lemma gsource_of_clamp {τ' M : ℝ} (hτ' : 0 ≤ τ') {h : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry h) (Icc 0 τ' ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 τ', ∀ x : ℝ, |h t x| ≤ M) :
    GSource M (fun t x => h (clampT τ' t) x) := by
  refine ⟨?_, fun s y => hb (clampT τ' s) (clampT_mem hτ' s) y⟩
  exact hc.comp_continuous (clampMap_continuous τ') fun p => ⟨clampT_mem hτ' p.1, mem_univ p.2⟩

lemma duhOp_clamp_eq {d τ' : ℝ} {h : ℝ → ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ τ') (x : ℝ) :
    duhOp d (fun s y => h (clampT τ' s) y) t x = duhOp d h t x := by
  unfold duhOp
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht0] at hs
  dsimp only
  have heq : (fun y => h (clampT τ' s) y) = h s := funext fun y => by rw [clampT_of_mem ⟨hs.1, hs.2.trans ht⟩]
  rw [heq]

lemma duhOpX_clamp_eq {d τ' : ℝ} {h : ℝ → ℝ → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ τ') (x : ℝ) :
    duhOpX d (fun s y => h (clampT τ' s) y) t x = duhOpX d h t x := by
  unfold duhOpX
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht0] at hs
  dsimp only
  have heq : (fun y => h (clampT τ' s) y) = h s := funext fun y => by rw [clampT_of_mem ⟨hs.1, hs.2.trans ht⟩]
  rw [heq]

lemma duhOp_neg_source {d : ℝ} {h : ℝ → ℝ → ℝ} (t x : ℝ) :
    duhOp d (fun s y => -h s y) t x = -duhOp d h t x := by
  unfold duhOp
  have h1 : ∀ s, heatSG (d * (t - s)) (fun y => -h s y) x = -heatSG (d * (t - s)) (h s) x := by
    intro s; unfold heatSG; simp only [mul_neg, integral_neg]
  simp_rw [h1, intervalIntegral.integral_neg]

lemma freeEvol_sub {d M₁ M₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ} (hd : 0 < d) (h₁ : CBData M₁ φ₁)
    (h₂ : CBData M₂ φ₂) (t x : ℝ) :
    freeEvol d φ₁ t x - freeEvol d φ₂ t x = freeEvol d (fun y => φ₁ y - φ₂ y) t x := by
  unfold freeEvol
  split_ifs with h
  · rfl
  · have hT : 0 < d * t := mul_pos hd (not_le.mp h)
    unfold heatSG
    rw [← integral_sub (integrable_heatConv hT h₁.cont.aestronglyMeasurable h₁.bdd x)
      (integrable_heatConv hT h₂.cont.aestronglyMeasurable h₂.bdd x)]
    congr 1; funext y; ring

lemma duhOpX_sub {d t₁ M₁ M₂ : ℝ} {h₁ h₂ : ℝ → ℝ → ℝ} (hd : 0 < d)
    (H₁ : SourceHyp t₁ M₁ h₁) (H₂ : SourceHyp t₁ M₂ h₂) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁)
    (x : ℝ) :
    duhOpX d h₁ t x - duhOpX d h₂ t x = duhOpX d (fun s y => h₁ s y - h₂ s y) t x := by
  have hint : ∀ (M : ℝ) (h : ℝ → ℝ → ℝ) (H : SourceHyp t₁ M h),
      IntervalIntegrable (fun s => heatSGx (d * (t - s)) (h s) x) volume 0 t := by
    intro M h H
    have hM0 : 0 ≤ M := H.M_nonneg (le_trans ht0 ht)
    have hdom := (intervalIntegrable_inv_sqrt (by positivity : 0 < π * d) ht0).const_mul M
    rw [intervalIntegrable_iff] at hdom ⊢
    refine hdom.mono' (aestronglyMeasurable_of_continuousOn_Ioo ht0 (duh_integrandX_continuousOn hd H ht x)) ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_ne_point t] with s hst hs
    rw [uIoc_of_le ht0] at hs
    have hlt : s < t := lt_of_le_of_ne hs.2 hst
    have hs1 : s ∈ Icc 0 t₁ := ⟨hs.1.le, le_trans hlt.le ht⟩
    rw [Real.norm_eq_abs, show π * d * (t - s) = π * (d * (t - s)) by ring]
    exact abs_heatSGx_le (mul_pos hd (by linarith)) (H.bdd s hs1) x
  unfold duhOpX
  rw [← intervalIntegral.integral_sub (hint M₁ h₁ H₁) (hint M₂ h₂ H₂)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht0] at hs
  have hs1 : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans ht⟩
  rcases hs.2.lt_or_eq with hlt | heq
  · have hT : 0 < d * (t - s) := mul_pos hd (by linarith)
    have hI : ∀ (M : ℝ) (h : ℝ → ℝ → ℝ) (H : SourceHyp t₁ M h),
        Integrable (fun y => heatKernelX (d * (t - s)) (x - y) * h s y) := by
      intro M h H
      have hM0 : 0 ≤ M := H.M_nonneg (le_trans ht0 ht)
      refine ((integrable_majX hT x).const_mul M).mono'
        ((heatKernelX_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (H.slice_cont hs1).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      have hx0 : |x - x| ≤ 1 := by rw [sub_self, abs_zero]; exact zero_le_one
      exact mul_le_mul (abs_heatKernelX_le_majX hT hx0) (H.bdd s hs1 y)
        (abs_nonneg _) (le_trans (abs_nonneg _) (abs_heatKernelX_le_majX hT hx0))
    unfold heatSGx
    rw [← integral_sub (hI M₁ h₁ H₁) (hI M₂ h₂ H₂)]
    congr 1; funext y; ring
  · simp [heq, heatSGx_zero]

/-- Duhamel formula for all `t ∈ [0, τ']` (including `t = 0`). -/
lemma classical_duhamel_Icc {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τ₂ τ' : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν g F₀ T₀ τ₂ F T) (hν : 0 < ν) (hg : Continuous g)
    (_hτ'0 : 0 ≤ τ') (hτ' : τ' < τ₂) {t : ℝ} (ht : t ∈ Icc 0 τ') (x : ℝ) :
    F t x = freeEvol ν F₀ t x - duhOp ν (fun s y => F s y * g (T s y)) t x ∧
    T t x = freeEvol 1 T₀ t x + duhOp 1 (fun s y => F s y * g (T s y)) t x := by
  rcases ht.1.lt_or_eq with hpos | rfl
  · obtain ⟨Mf, Mff, HF⟩ := hsol.duhamelHyp_F0 hν hg hpos (lt_of_le_of_lt ht.2 hτ')
    obtain ⟨Mt, Mft, HT⟩ := hsol.duhamelHyp_T0 hg hpos (lt_of_le_of_lt ht.2 hτ')
    have eF := duhamel_representation HF hpos le_rfl x
    have eT := duhamel_representation HT hpos le_rfl x
    have hF0 : F 0 = F₀ := funext hsol.initial_F
    have hT0 : T 0 = T₀ := funext hsol.initial_T
    constructor
    · rw [eF, freeEvol_of_pos hpos, sub_eq_add_neg, ← duhOp_neg_source]
      unfold duhOp heatSG
      rw [hF0]
    · rw [eT, freeEvol_of_pos hpos]
      unfold duhOp heatSG
      rw [hT0]
  · rw [hsol.initial_F, hsol.initial_T, freeEvol_of_nonpos le_rfl, freeEvol_of_nonpos le_rfl,
      duhOp_nonpos hν.le le_rfl, duhOp_nonpos zero_le_one le_rfl, sub_zero, add_zero]
    exact ⟨rfl, rfl⟩

/-- **Spatial `C_b^k` bootstrap for classical solutions with admissible data**: for every `k : ℕ`,
`F, T` have `SpaceCk τ' k`, and their `j`-th spatial derivatives obey the exact differentiated
Duhamel formulas on `[0, τ'] × ℝ`. -/
theorem classical_spaceCk_and_duhamel {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τ₂ τ' : ℝ}
    {F T : ℝ → ℝ → ℝ} (hsol : IsClassicalSolution ν g F₀ T₀ τ₂ F T)
    (hν : 0 < ν) (hg : ContDiff ℝ ∞ g)
    (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀)
    (hτ'0 : 0 ≤ τ') (hτ' : τ' < τ₂) (k : ℕ) :
    let r : ℝ → ℝ → ℝ := fun s y => F s y * g (T s y)
    SpaceCk τ' k F ∧ SpaceCk τ' k T ∧
      ∀ j ≤ k, ∀ t ∈ Icc 0 τ', ∀ x : ℝ,
        iteratedDeriv j (F t) x =
          freeEvol ν (iteratedDeriv j F₀) t x -
            duhOp ν (fun s y => iteratedDeriv j (r s) y) t x ∧
        iteratedDeriv j (T t) x =
          freeEvol 1 (iteratedDeriv j T₀) t x +
            duhOp 1 (fun s y => iteratedDeriv j (r s) y) t x := by
  intro r
  have hsub : Icc 0 τ' ×ˢ (univ : Set ℝ) ⊆ Ico 0 τ₂ ×ˢ univ :=
    prod_mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hτ'⟩) subset_rfl
  obtain ⟨M0, hM0⟩ := hsol.bounded τ' ⟨hτ'0, hτ'⟩
  induction k with
  | zero =>
    refine ⟨SpaceCk.zero_of (hsol.cont_F.mono hsub) (fun t ht x => (hM0 t ht x).1),
      SpaceCk.zero_of (hsol.cont_T.mono hsub) (fun t ht x => (hM0 t ht x).2),
      fun j hj t ht x => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp only [iteratedDeriv_zero]
    exact classical_duhamel_Icc hsol hν hg.continuous hτ'0 hτ' ht x
  | succ k ih =>
    obtain ⟨hFk, hTk, hduh⟩ := ih
    have hrk : SpaceCk τ' k r := hFk.mul (hTk.comp_smooth hg)
    obtain ⟨Mrk, hMrk⟩ := hrk.bdd_deriv le_rfl
    have hcrk := hrk.cont_deriv le_rfl
    have hGrk : GSource Mrk (fun s y => iteratedDeriv k (r (clampT τ' s)) y) :=
      gsource_of_clamp hτ'0 hcrk hMrk
    obtain ⟨MFk, MFk1, hCFk⟩ := admissible_c1Data_iter hF₀ k
    obtain ⟨MTk, MTk1, hCTk⟩ := admissible_c1Data_iter hT₀ k
    have hderiv_k : ∀ t ∈ Icc 0 τ', ∀ x : ℝ,
        HasDerivAt (fun y => iteratedDeriv k (F t) y)
          (freeEvol ν (iteratedDeriv (k + 1) F₀) t x -
            duhOpX ν (fun s y => iteratedDeriv k (r (clampT τ' s)) y) t x) x ∧
        HasDerivAt (fun y => iteratedDeriv k (T t) y)
          (freeEvol 1 (iteratedDeriv (k + 1) T₀) t x +
            duhOpX 1 (fun s y => iteratedDeriv k (r (clampT τ' s)) y) t x) x := by
      intro t ht x
      have heF : (fun y => iteratedDeriv k (F t) y) =
          (fun y => freeEvol ν (iteratedDeriv k F₀) t y -
            duhOp ν (fun s z => iteratedDeriv k (r (clampT τ' s)) z) t y) := by
        funext y
        rw [(hduh k le_rfl t ht y).1,
          duhOp_clamp_eq (h := fun s z => iteratedDeriv k (r s) z) ht.1 ht.2]
      have heT : (fun y => iteratedDeriv k (T t) y) =
          (fun y => freeEvol 1 (iteratedDeriv k T₀) t y +
            duhOp 1 (fun s z => iteratedDeriv k (r (clampT τ' s)) z) t y) := by
        funext y
        rw [(hduh k le_rfl t ht y).2,
          duhOp_clamp_eq (h := fun s z => iteratedDeriv k (r s) z) ht.1 ht.2]
      rw [heF, heT]
      have hfreeF : HasDerivAt (freeEvol ν (iteratedDeriv k F₀) t)
          (freeEvol ν (iteratedDeriv (k + 1) F₀) t x) x := by
        rcases ht.1.lt_or_eq with hp | h0
        · exact freeEvol_hasDerivAt_x hν hCFk hp x
        · exact freeEvol_hasDerivAt_x_nonpos hCFk h0.ge x
      have hfreeT : HasDerivAt (freeEvol 1 (iteratedDeriv k T₀) t)
          (freeEvol 1 (iteratedDeriv (k + 1) T₀) t x) x := by
        rcases ht.1.lt_or_eq with hp | h0
        · exact freeEvol_hasDerivAt_x one_pos hCTk hp x
        · exact freeEvol_hasDerivAt_x_nonpos hCTk h0.ge x
      exact ⟨hfreeF.sub (hasDerivAt_duhOp_x hν (hGrk.toSource τ') ht.1 ht.2 x),
        hfreeT.add (hasDerivAt_duhOp_x one_pos (hGrk.toSource τ') ht.1 ht.2 x)⟩
    have heqF1 : ∀ t ∈ Icc 0 τ', ∀ x : ℝ,
        iteratedDeriv (k + 1) (F t) x =
          freeEvol ν (iteratedDeriv (k + 1) F₀) t x -
            duhOpX ν (fun s y => iteratedDeriv k (r (clampT τ' s)) y) t x := by
      intro t ht x; rw [iteratedDeriv_succ]; exact (hderiv_k t ht x).1.deriv
    have heqT1 : ∀ t ∈ Icc 0 τ', ∀ x : ℝ,
        iteratedDeriv (k + 1) (T t) x =
          freeEvol 1 (iteratedDeriv (k + 1) T₀) t x +
            duhOpX 1 (fun s y => iteratedDeriv k (r (clampT τ' s)) y) t x := by
      intro t ht x; rw [iteratedDeriv_succ]; exact (hderiv_k t ht x).2.deriv
    have hMrk0 : 0 ≤ Mrk := hGrk.M_nonneg
    have hFk1 : SpaceCk τ' (k + 1) F := by
      refine ⟨fun j hj => ?_, fun j hj t ht x => ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact hFk.1 j (Nat.le_of_lt_succ hlt)
        · refine ⟨((freeEvol_continuous hν hCFk.derivCB).sub
              (duhOpX_continuous hν hGrk)).continuousOn.congr (fun p hp => heqF1 p.1 hp.1 p.2),
            MFk1 + Mrk * (2 * √τ' / √(π * ν)), fun t ht x => ?_⟩
          rw [heqF1 t ht x]
          calc |freeEvol ν (iteratedDeriv (k + 1) F₀) t x -
                duhOpX ν (fun s y => iteratedDeriv k (r (clampT τ' s)) y) t x|
              ≤ |freeEvol ν (iteratedDeriv (k + 1) F₀) t x| +
                |duhOpX ν (fun s y => iteratedDeriv k (r (clampT τ' s)) y) t x| := abs_sub _ _
            _ ≤ MFk1 + Mrk * (2 * √t / √(π * ν)) :=
                add_le_add (abs_freeEvol_le_cb hν.le hCFk.derivCB t x)
                  (abs_duhOpX_le hν (hGrk.toSource τ') ht.1 ht.2 x)
            _ ≤ MFk1 + Mrk * (2 * √τ' / √(π * ν)) := by gcongr; exact ht.2
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact hFk.2 j hlt t ht x
        · rw [heqF1 t ht x]; exact (hderiv_k t ht x).1
    have hTk1 : SpaceCk τ' (k + 1) T := by
      refine ⟨fun j hj => ?_, fun j hj t ht x => ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact hTk.1 j (Nat.le_of_lt_succ hlt)
        · refine ⟨((freeEvol_continuous one_pos hCTk.derivCB).add
              (duhOpX_continuous one_pos hGrk)).continuousOn.congr (fun p hp => heqT1 p.1 hp.1 p.2),
            MTk1 + Mrk * (2 * √τ' / √(π * 1)), fun t ht x => ?_⟩
          rw [heqT1 t ht x]
          calc |freeEvol 1 (iteratedDeriv (k + 1) T₀) t x +
                duhOpX 1 (fun s y => iteratedDeriv k (r (clampT τ' s)) y) t x|
              ≤ |freeEvol 1 (iteratedDeriv (k + 1) T₀) t x| +
                |duhOpX 1 (fun s y => iteratedDeriv k (r (clampT τ' s)) y) t x| := abs_add_le _ _
            _ ≤ MTk1 + Mrk * (2 * √t / √(π * 1)) :=
                add_le_add (abs_freeEvol_le_cb zero_le_one hCTk.derivCB t x)
                  (abs_duhOpX_le one_pos (hGrk.toSource τ') ht.1 ht.2 x)
            _ ≤ MTk1 + Mrk * (2 * √τ' / √(π * 1)) := by gcongr; exact ht.2
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact hTk.2 j hlt t ht x
        · rw [heqT1 t ht x]; exact (hderiv_k t ht x).2
    have hrk1 : SpaceCk τ' (k + 1) r := hFk1.mul (hTk1.comp_smooth hg)
    obtain ⟨Mrk1, hMrk1⟩ := hrk1.bdd_deriv le_rfl
    have hcrk1 := hrk1.cont_deriv le_rfl
    have hSrk : SourceHyp τ' Mrk (fun s y => iteratedDeriv k (r s) y) := ⟨hcrk, hMrk⟩
    have hSrk1 : SourceHyp τ' Mrk1 (fun s y => iteratedDeriv (k + 1) (r s) y) := ⟨hcrk1, hMrk1⟩
    have hC1rk : SourceC1 τ' (fun s y => iteratedDeriv k (r s) y)
        (fun s y => iteratedDeriv (k + 1) (r s) y) :=
      ⟨fun s hs y => hrk1.2 k (Nat.lt_succ_self k) s hs y⟩
    refine ⟨hFk1, hTk1, fun j hj t ht x => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact hduh j (Nat.le_of_lt_succ hlt) t ht x
    · rw [heqF1 t ht x, heqT1 t ht x,
        duhOpX_clamp_eq (h := fun s z => iteratedDeriv k (r s) z) ht.1 ht.2,
        duhOpX_clamp_eq (h := fun s z => iteratedDeriv k (r s) z) ht.1 ht.2,
        duhOpX_eq_duhOp_deriv hν hSrk hSrk1 hC1rk ht.1 ht.2 x,
        duhOpX_eq_duhOp_deriv one_pos hSrk hSrk1 hC1rk ht.1 ht.2 x]
      exact ⟨rfl, rfl⟩

/-! ### 3. Time derivative of spatial derivatives and PDE up to `τ = 0` -/

lemma classical_iterDeriv_hasDerivAt_time {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τ₂ τ' : ℝ}
    {F T : ℝ → ℝ → ℝ} (hsol : IsClassicalSolution ν g F₀ T₀ τ₂ F T)
    (hν : 0 < ν) (hg : ContDiff ℝ ∞ g)
    (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀)
    (hτ'0 : 0 < τ') (hτ' : τ' < τ₂) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 τ') (x : ℝ) :
    let r : ℝ → ℝ → ℝ := fun s y => F s y * g (T s y)
    HasDerivAt (fun s => iteratedDeriv k (F s) x)
      (ν * iteratedDeriv (k + 2) (F t) x - iteratedDeriv k (r t) x) t ∧
    HasDerivAt (fun s => iteratedDeriv k (T s) x)
      (iteratedDeriv (k + 2) (T t) x + iteratedDeriv k (r t) x) t := by
  intro r
  obtain ⟨hFk2, hTk2, hduh⟩ := classical_spaceCk_and_duhamel hsol hν hg hF₀ hT₀ hτ'0.le hτ' (k + 2)
  have hrk2 : SpaceCk τ' (k + 2) r := hFk2.mul (hTk2.comp_smooth hg)
  obtain ⟨Mr0, hMr0⟩ := hrk2.bdd_deriv (show k ≤ k + 2 by omega)
  obtain ⟨Mr1, hMr1⟩ := hrk2.bdd_deriv (show k + 1 ≤ k + 2 by omega)
  obtain ⟨Mr2, hMr2⟩ := hrk2.bdd_deriv le_rfl
  have hG0 := gsource_of_clamp hτ'0.le (hrk2.cont_deriv (by omega)) hMr0
  have hG1 := gsource_of_clamp hτ'0.le (hrk2.cont_deriv (by omega)) hMr1
  have hG2 := gsource_of_clamp hτ'0.le (hrk2.cont_deriv le_rfl) hMr2
  have hC01 : ∀ s y, HasDerivAt (fun z => iteratedDeriv k (r (clampT τ' s)) z)
      (iteratedDeriv (k + 1) (r (clampT τ' s)) y) y :=
    fun s y => hrk2.2 k (by omega) (clampT τ' s) (clampT_mem hτ'0.le s) y
  have hC12 : SourceC1 τ' (fun s y => iteratedDeriv (k + 1) (r (clampT τ' s)) y)
      (fun s y => iteratedDeriv (k + 2) (r (clampT τ' s)) y) :=
    ⟨fun s _ y => hrk2.2 (k + 1) (by omega) (clampT τ' s) (clampT_mem hτ'0.le s) y⟩
  obtain ⟨MFk, MFk1, hCFk⟩ := admissible_c1Data_iter hF₀ k
  obtain ⟨MFk1', MFk2, hCFk1⟩ := admissible_c1Data_iter hF₀ (k + 1)
  obtain ⟨MTk, MTk1, hCTk⟩ := admissible_c1Data_iter hT₀ k
  obtain ⟨MTk1', MTk2, hCTk1⟩ := admissible_c1Data_iter hT₀ (k + 1)
  have hIoo_mem : Ioo 0 τ' ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hsgF : heatSGx (ν * t) (iteratedDeriv (k + 1) F₀) x =
      freeEvol ν (iteratedDeriv (k + 2) F₀) t x := by
    rw [freeEvol_of_pos ht.1]
    exact heatSGx_eq_heatSG_deriv (mul_pos hν ht.1) hCFk1.cont hCFk1.deriv hCFk1.cont'.measurable
      hCFk1.bdd hCFk1.bdd' x
  have hsgT : heatSGx (1 * t) (iteratedDeriv (k + 1) T₀) x =
      freeEvol 1 (iteratedDeriv (k + 2) T₀) t x := by
    rw [freeEvol_of_pos ht.1]
    exact heatSGx_eq_heatSG_deriv (mul_pos one_pos ht.1) hCTk1.cont hCTk1.deriv hCTk1.cont'.measurable
      hCTk1.bdd hCTk1.bdd' x
  have hduhF2 : duhOpX ν (fun s y => iteratedDeriv (k + 1) (r (clampT τ' s)) y) t x =
      duhOp ν (fun s y => iteratedDeriv (k + 2) (r s) y) t x := by
    rw [duhOpX_eq_duhOp_deriv hν (hG1.toSource τ') (hG2.toSource τ') hC12 ht.1.le ht.2.le x,
      duhOp_clamp_eq (h := fun s y => iteratedDeriv (k + 2) (r s) y) ht.1.le ht.2.le]
  have hduhT2 : duhOpX 1 (fun s y => iteratedDeriv (k + 1) (r (clampT τ' s)) y) t x =
      duhOp 1 (fun s y => iteratedDeriv (k + 2) (r s) y) t x := by
    rw [duhOpX_eq_duhOp_deriv one_pos (hG1.toSource τ') (hG2.toSource τ') hC12 ht.1.le ht.2.le x,
      duhOp_clamp_eq (h := fun s y => iteratedDeriv (k + 2) (r s) y) ht.1.le ht.2.le]
  constructor
  · have h1 := freeEvol_hasDerivAt_t hν hCFk ht.1 x
    have h2 := duhOp_hasDerivAt_time hν hG0 hG1 hC01 ht.1 x
    have hev : (fun s => iteratedDeriv k (F s) x) =ᶠ[𝓝 t]
        (fun s => freeEvol ν (iteratedDeriv k F₀) s x -
          duhOp ν (fun s' y => iteratedDeriv k (r (clampT τ' s')) y) s x) :=
      Filter.mem_of_superset hIoo_mem fun s hs => by
        simp only [mem_ofPred_eq]
        rw [(hduh k (by omega) s ⟨hs.1.le, hs.2.le⟩ x).1,
          duhOp_clamp_eq (h := fun s' y => iteratedDeriv k (r s') y) hs.1.le hs.2.le]
    have h3 := (h1.sub h2).congr_of_eventuallyEq hev
    refine h3.congr_deriv ?_
    rw [hsgF, hduhF2, clampT_of_mem ⟨ht.1.le, ht.2.le⟩, (hduh (k + 2) le_rfl t ⟨ht.1.le, ht.2.le⟩ x).1]
    ring
  · have h1 := freeEvol_hasDerivAt_t one_pos hCTk ht.1 x
    have h2 := duhOp_hasDerivAt_time one_pos hG0 hG1 hC01 ht.1 x
    have hev : (fun s => iteratedDeriv k (T s) x) =ᶠ[𝓝 t]
        (fun s => freeEvol 1 (iteratedDeriv k T₀) s x +
          duhOp 1 (fun s' y => iteratedDeriv k (r (clampT τ' s')) y) s x) :=
      Filter.mem_of_superset hIoo_mem fun s hs => by
        simp only [mem_ofPred_eq]
        rw [(hduh k (by omega) s ⟨hs.1.le, hs.2.le⟩ x).2,
          duhOp_clamp_eq (h := fun s' y => iteratedDeriv k (r s') y) hs.1.le hs.2.le]
    have h3 := (h1.add h2).congr_of_eventuallyEq hev
    refine h3.congr_deriv ?_
    rw [hsgT, hduhT2, clampT_of_mem ⟨ht.1.le, ht.2.le⟩, (hduh (k + 2) le_rfl t ⟨ht.1.le, ht.2.le⟩ x).2]
    ring

lemma hasDerivWithinAt_Ico_of_interior {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 τ₂)) (hg : ContinuousOn g (Ico 0 τ₂))
    (hd : ∀ t ∈ Ioo 0 τ₂, HasDerivAt f (g t) t) :
    (∀ t ∈ Ico 0 τ₂, f t - f 0 = ∫ s in (0 : ℝ)..t, g s) ∧
    (∀ t ∈ Ico 0 τ₂, HasDerivWithinAt f (g t) (Ico 0 τ₂) t) := by
  have hftc : ∀ t ∈ Ico 0 τ₂, f t - f 0 = ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    rcases ht.1.lt_or_eq with hpos | rfl
    · have hsub : Icc 0 t ⊆ Ico 0 τ₂ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpos.le (hf.mono hsub)
        (fun s hs => hd s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2.le⟩)
        ((hg.mono hsub).intervalIntegrable_of_Icc hpos.le)
      exact h1.symm
    · simp
  refine ⟨hftc, fun t ht => ?_⟩
  set gext : ℝ → ℝ := fun s => g (max s 0)
  have hgext : ContinuousOn gext (Iio τ₂) :=
    hg.comp (continuous_id.max continuous_const).continuousOn fun s hs =>
      ⟨le_max_right _ _, max_lt hs hτ₂⟩
  have ht_mem : Iio τ₂ ∈ 𝓝 t := isOpen_Iio.mem_nhds ht.2
  have hint : IntervalIntegrable gext volume 0 t := by
    apply (hgext.mono (fun s hs => ?_)).intervalIntegrable
    rw [uIcc_of_le ht.1] at hs
    exact lt_of_le_of_lt hs.2 ht.2
  have hsm : StronglyMeasurableAtFilter gext (𝓝 t) volume :=
    hgext.stronglyMeasurableAtFilter isOpen_Iio t ht.2
  have hI := intervalIntegral.integral_hasDerivAt_right hint hsm (hgext.continuousAt ht_mem)
  have hI' : HasDerivAt (fun u => f 0 + ∫ s in (0 : ℝ)..u, gext s) (g t) t := by
    have := hI.const_add (f 0)
    rwa [show gext t = g t by simp [gext, max_eq_left ht.1]] at this
  refine hI'.hasDerivWithinAt.congr (fun u hu => ?_) ?_
  · have h1 := hftc u hu
    have h2 : ∫ s in (0 : ℝ)..u, gext s = ∫ s in (0 : ℝ)..u, g s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hu.1] at hs
      simp [gext, max_eq_left hs.1]
    linarith
  · have h1 := hftc t ht
    have h2 : ∫ s in (0 : ℝ)..t, gext s = ∫ s in (0 : ℝ)..t, g s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      simp [gext, max_eq_left hs.1]
    linarith

/-! ### 4. Joint `C^∞` regularity and uniform derivative bounds on `[0, τ'] × ℝ` -/

lemma uniqueDiffOn_strip (τ₂ : ℝ) :
    UniqueDiffOn ℝ (Ico (0 : ℝ) τ₂ ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Ico 0 τ₂).prod uniqueDiffOn_univ

/-- Total Fréchet differentiability within `S = Ico 0 τ₂ ×ˢ univ` from continuous partials
(including at the boundary `t = 0`). -/
lemma hasFDerivWithinAt_strip_of_partials {τ₂ : ℝ} {u ut ux : ℝ × ℝ → ℝ}
    (ht : ∀ p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ),
      HasDerivWithinAt (fun s => u (s, p.2)) (ut p) (Ico 0 τ₂) p.1)
    (hx : ∀ p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ), HasDerivAt (fun y => u (p.1, y)) (ux p) p.2)
    (hct : ContinuousOn ut (Ico 0 τ₂ ×ˢ univ))
    {p : ℝ × ℝ} (hp : p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ)) :
    HasFDerivWithinAt u
      (ut p • ContinuousLinearMap.fst ℝ ℝ ℝ + ux p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ico 0 τ₂ ×ˢ univ) p := by
  set S : Set (ℝ × ℝ) := Ico 0 τ₂ ×ˢ univ
  set L : ℝ × ℝ →L[ℝ] ℝ :=
    ut p • ContinuousLinearMap.fst ℝ ℝ ℝ + ux p • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousWithinAt_iff.mp (hct p hp) (c / 2) hc2
  have hxo := (hasDerivAt_iff_isLittleO.mp (hx p hp)).bound hc2
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.eventually_nhds_iff.mp hxo
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun q hdist hq => ?_⟩
  have hq1 : |q.1 - p.1| < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    exact lt_of_le_of_lt (le_max_left _ _) hdist
  have hq2 : |q.2 - p.2| < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    exact lt_of_le_of_lt (le_max_right _ _) hdist
  have hsplit : u q - u p - L (q - p) =
      (u (q.1, q.2) - u (p.1, q.2) - ut p * (q.1 - p.1)) +
      (u (p.1, q.2) - u (p.1, p.2) - ux p * (q.2 - p.2)) := by
    simp [L]; ring
  have hterm1 : |u (q.1, q.2) - u (p.1, q.2) - ut p * (q.1 - p.1)| ≤ (c / 2) * |q.1 - p.1| := by
    set g : ℝ → ℝ := fun s => u (s, q.2) - ut p * s
    have hseg : uIcc p.1 q.1 ⊆ Ico 0 τ₂ :=
      (convex_Ico 0 τ₂).ordConnected.uIcc_subset hp.1 hq.1
    have hgd : ∀ s ∈ uIcc p.1 q.1, HasDerivWithinAt g (ut (s, q.2) - ut p) (uIcc p.1 q.1) s := by
      intro s hs
      have hsI : s ∈ Ico 0 τ₂ := hseg hs
      have h1 := (ht (s, q.2) ⟨hsI, mem_univ _⟩).mono hseg
      have h2 := ((hasDerivAt_id' s).const_mul (ut p)).hasDerivWithinAt (s := uIcc p.1 q.1)
      have hsub := h1.fun_sub h2
      simpa [g] using hsub
    have hgb : ∀ s ∈ uIcc p.1 q.1, ‖ut (s, q.2) - ut p‖ ≤ c / 2 := by
      intro s hs
      have hsI : s ∈ Ico 0 τ₂ := hseg hs
      have hsdist : dist (s, q.2) p < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_lt ?_ (lt_of_lt_of_le hq2 (min_le_left _ _))
        have habs : |s - p.1| ≤ |q.1 - p.1| := by
          rw [uIcc] at hs
          rcases le_total p.1 q.1 with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hs
            rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
            linarith [hs.2]
          · rw [min_eq_right hle, max_eq_left hle] at hs
            rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
            linarith [hs.1]
        exact lt_of_le_of_lt habs (lt_of_lt_of_le hq1 (min_le_left _ _))
      have hres := hδ₁_spec (show (s, q.2) ∈ S from ⟨hsI, mem_univ _⟩) hsdist
      rw [Real.dist_eq] at hres
      rw [Real.norm_eq_abs]
      exact hres.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have heq : g q.1 - g p.1 = u (q.1, q.2) - u (p.1, q.2) - ut p * (q.1 - p.1) := by
      simp [g]; ring
    rwa [heq] at hmvt
  have hterm2 : |u (p.1, q.2) - u (p.1, p.2) - ux p * (q.2 - p.2)| ≤ (c / 2) * |q.2 - p.2| := by
    have h2 := hδ₂_spec (show dist q.2 p.2 < δ₂ by
      rw [Real.dist_eq]; exact lt_of_lt_of_le hq2 (min_le_right _ _))
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using h2
  rw [Real.norm_eq_abs, hsplit]
  have hnorm1 : |q.1 - p.1| ≤ ‖q - p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
  have hnorm2 : |q.2 - p.2| ≤ ‖q - p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
  calc |u (q.1, q.2) - u (p.1, q.2) - ut p * (q.1 - p.1) +
        (u (p.1, q.2) - u (p.1, p.2) - ux p * (q.2 - p.2))|
      ≤ |u (q.1, q.2) - u (p.1, q.2) - ut p * (q.1 - p.1)| +
        |u (p.1, q.2) - u (p.1, p.2) - ux p * (q.2 - p.2)| := abs_add_le _ _
    _ ≤ (c / 2) * |q.1 - p.1| + (c / 2) * |q.2 - p.2| := add_le_add hterm1 hterm2
    _ ≤ (c / 2) * ‖q - p‖ + (c / 2) * ‖q - p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm1 hc2.le)
          (mul_le_mul_of_nonneg_left hnorm2 hc2.le)
    _ = c * ‖q - p‖ := by ring

/-- Joint `C^n` regularity on `S = Ico 0 τ₂ ×ˢ univ` with uniformly bounded `iteratedFDerivWithin ℝ m`
(`m ≤ n`) on every compact time sub-strip `[0, τ'] × ℝ` (`τ' < τ₂`). -/
def JointBdd (τ₂ : ℝ) (n : ℕ) (u : ℝ × ℝ → ℝ) : Prop :=
  let S : Set (ℝ × ℝ) := Ico 0 τ₂ ×ˢ univ
  ContDiffOn ℝ n u S ∧
  ∀ τ' : ℝ, 0 ≤ τ' → τ' < τ₂ → ∀ m ≤ n,
    ∃ M : ℝ, ∀ p ∈ Icc 0 τ' ×ˢ (univ : Set ℝ), ‖iteratedFDerivWithin ℝ m u S p‖ ≤ M

lemma JointBdd.of_le {τ₂ : ℝ} {m n : ℕ} {u : ℝ × ℝ → ℝ} (h : JointBdd τ₂ n u) (hmn : m ≤ n) :
    JointBdd τ₂ m u :=
  ⟨h.1.of_le (by exact_mod_cast hmn), fun τ' hτ'0 hτ' j hj => h.2 τ' hτ'0 hτ' j (hj.trans hmn)⟩

lemma JointBdd.zero_of {τ₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hc : ContinuousOn u (Ico 0 τ₂ ×ˢ univ))
    (hb : ∀ τ' : ℝ, 0 ≤ τ' → τ' < τ₂ → ∃ M : ℝ, ∀ p ∈ Icc 0 τ' ×ˢ (univ : Set ℝ), |u p| ≤ M) :
    JointBdd τ₂ 0 u := by
  refine ⟨contDiffOn_zero.mpr hc, fun τ' hτ'0 hτ' m hm => ?_⟩
  obtain rfl : m = 0 := Nat.le_zero.mp hm
  obtain ⟨M, hM⟩ := hb τ' hτ'0 hτ'
  refine ⟨M, fun p hp => ?_⟩
  rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
  exact hM p hp

lemma JointBdd.bdd_val {τ₂ : ℝ} {n : ℕ} {u : ℝ × ℝ → ℝ} (h : JointBdd τ₂ n u)
    {τ' : ℝ} (hτ'0 : 0 ≤ τ') (hτ' : τ' < τ₂) :
    ∃ M : ℝ, ∀ p ∈ Icc 0 τ' ×ˢ (univ : Set ℝ), |u p| ≤ M := by
  obtain ⟨M, hM⟩ := h.2 τ' hτ'0 hτ' 0 (Nat.zero_le n)
  exact ⟨M, fun p hp => by have := hM p hp; rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this⟩

lemma JointBdd.congr {τ₂ : ℝ} {n : ℕ} {u v : ℝ × ℝ → ℝ} (hu : JointBdd τ₂ n u)
    (heq : EqOn v u (Ico 0 τ₂ ×ˢ univ)) : JointBdd τ₂ n v := by
  refine ⟨hu.1.congr heq, fun τ' hτ'0 hτ' m hm => ?_⟩
  obtain ⟨M, hM⟩ := hu.2 τ' hτ'0 hτ' m hm
  refine ⟨M, fun p hp => ?_⟩
  have hpS : p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ) := ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hτ'⟩, mem_univ _⟩
  rw [iteratedFDerivWithin_congr heq hpS m]
  exact hM p hp

lemma JointBdd.const_zero {τ₂ : ℝ} (n : ℕ) :
    JointBdd τ₂ n (fun _ : ℝ × ℝ => (0 : ℝ)) := by
  refine ⟨contDiffOn_const, fun τ' _ _ m _ => ⟨0, fun p _ => ?_⟩⟩
  cases m with
  | zero => simp
  | succ m' =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero m') (0 : ℝ)]
    simp

lemma JointBdd.succ_of_fderiv {τ₂ : ℝ} (_hτ₂ : 0 < τ₂) {n : ℕ} {u ut ux : ℝ × ℝ → ℝ}
    (hb0 : ∀ τ' : ℝ, 0 ≤ τ' → τ' < τ₂ → ∃ M : ℝ, ∀ p ∈ Icc 0 τ' ×ˢ (univ : Set ℝ), |u p| ≤ M)
    (hfd : ∀ p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ),
      HasFDerivWithinAt u
        (ut p • ContinuousLinearMap.fst ℝ ℝ ℝ + ux p • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Ico 0 τ₂ ×ˢ univ) p)
    (hut : JointBdd τ₂ n ut) (hux : JointBdd τ₂ n ux) :
    JointBdd τ₂ (n + 1) u := by
  set S : Set (ℝ × ℝ) := Ico 0 τ₂ ×ˢ univ
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip τ₂
  set fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  set sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfeq : EqOn (fderivWithin ℝ u S) (fun p => ut p • fstL + ux p • sndL) S :=
    fun p hp => (hfd p hp).fderivWithin (hU p hp)
  have hcd_fd : ContDiffOn ℝ n (fderivWithin ℝ u S) S :=
    ((hut.1.smul contDiffOn_const).add (hux.1.smul contDiffOn_const)).congr hfeq
  have hdiff : DifferentiableOn ℝ u S := fun p hp => (hfd p hp).differentiableWithinAt
  have hcd_u : ContDiffOn ℝ (n + 1 : ℕ) u S := by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
    exact ⟨hdiff, fun h => by simp at h, hcd_fd⟩
  refine ⟨hcd_u, fun τ' hτ'0 hτ' m hm => ?_⟩
  cases m with
  | zero =>
    obtain ⟨M, hM⟩ := hb0 τ' hτ'0 hτ'
    exact ⟨M, fun p hp => by rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]; exact hM p hp⟩
  | succ j =>
    have hj : j ≤ n := Nat.le_of_succ_le_succ hm
    obtain ⟨Mt, hMt⟩ := hut.2 τ' hτ'0 hτ' j hj
    obtain ⟨Mx, hMx⟩ := hux.2 τ' hτ'0 hτ' j hj
    set A₁ : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight fstL
    set A₂ : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight sndL
    refine ⟨‖A₁‖ * max Mt 0 + ‖A₂‖ * max Mx 0, fun p hp => ?_⟩
    have hpS : p ∈ S := ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hτ'⟩, mem_univ _⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin hU hpS,
      iteratedFDerivWithin_congr hfeq hpS j]
    have hcd1 : ContDiffWithinAt ℝ j (fun q => ut q • fstL) S p :=
      ((hut.1.of_le (by exact_mod_cast hj)).smul contDiffOn_const) p hpS
    have hcd2 : ContDiffWithinAt ℝ j (fun q => ux q • sndL) S p :=
      ((hux.1.of_le (by exact_mod_cast hj)).smul contDiffOn_const) p hpS
    have hcd_ut : ContDiffWithinAt ℝ j ut S p := (hut.1.of_le (by exact_mod_cast hj)) p hpS
    have hcd_ux : ContDiffWithinAt ℝ j ux S p := (hux.1.of_le (by exact_mod_cast hj)) p hpS
    have hadd := iteratedFDerivWithin_add_apply hcd1 hcd2 hU hpS
    have hsm1 := iteratedFDerivWithin_smul_const_apply (v := fstL) hcd_ut hU hpS
    have hsm2 := iteratedFDerivWithin_smul_const_apply (v := sndL) hcd_ux hU hpS
    show ‖iteratedFDerivWithin ℝ j ((fun q => ut q • fstL) + (fun q => ux q • sndL)) S p‖ ≤ _
    rw [hadd, hsm1, hsm2]
    have hb1 : ‖A₁.compContinuousMultilinearMap (iteratedFDerivWithin ℝ j ut S p)‖ ≤
        ‖A₁‖ * max Mt 0 :=
      (A₁.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left ((hMt p hp).trans (le_max_left _ _)) (norm_nonneg _))
    have hb2 : ‖A₂.compContinuousMultilinearMap (iteratedFDerivWithin ℝ j ux S p)‖ ≤
        ‖A₂‖ * max Mx 0 :=
      (A₂.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left ((hMx p hp).trans (le_max_left _ _)) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)

lemma clm_prod_decomp (L : ℝ × ℝ →L[ℝ] ℝ) :
    L = L (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + L (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
  have hdecomp : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, map_smul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

lemma JointBdd.partials {τ₂ : ℝ} (_hτ₂ : 0 < τ₂) {n : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : JointBdd τ₂ (n + 1) u) :
    let S : Set (ℝ × ℝ) := Ico 0 τ₂ ×ˢ univ
    let ut : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ u S p (1, 0)
    let ux : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ u S p (0, 1)
    (∀ p ∈ S, HasFDerivWithinAt u
      (ut p • ContinuousLinearMap.fst ℝ ℝ ℝ + ux p • ContinuousLinearMap.snd ℝ ℝ ℝ) S p) ∧
    JointBdd τ₂ n ut ∧ JointBdd τ₂ n ux := by
  set S : Set (ℝ × ℝ) := Ico 0 τ₂ ×ˢ univ
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip τ₂
  have hcd_fd : ContDiffOn ℝ n (fderivWithin ℝ u S) S :=
    hu.1.fderivWithin hU (by norm_cast)
  set ev1 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)
  set ev2 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
  refine ⟨fun p hp => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hd := (hu.1.differentiableOn (by simp)) p hp
    have hfd := hd.hasFDerivWithinAt
    rwa [← clm_prod_decomp (fderivWithin ℝ u S p)]
  · exact ev1.contDiff.comp_contDiffOn hcd_fd
  · intro τ' hτ'0 hτ' m hm
    obtain ⟨M, hM⟩ := hu.2 τ' hτ'0 hτ' (m + 1) (Nat.add_le_add_right hm 1)
    refine ⟨‖ev1‖ * max M 0, fun p hp => ?_⟩
    have hpS : p ∈ S := ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hτ'⟩, mem_univ _⟩
    have hcomp := ev1.iteratedFDerivWithin_comp_left (hcd_fd p hpS) hU hpS (i := m)
      (by exact_mod_cast hm)
    change ‖iteratedFDerivWithin ℝ m (ev1 ∘ fderivWithin ℝ u S) S p‖ ≤ _
    rw [hcomp]
    refine (ev1.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [norm_iteratedFDerivWithin_fderivWithin hU hpS]
    exact mul_le_mul_of_nonneg_left ((hM p hp).trans (le_max_left _ _)) (norm_nonneg _)
  · exact ev2.contDiff.comp_contDiffOn hcd_fd
  · intro τ' hτ'0 hτ' m hm
    obtain ⟨M, hM⟩ := hu.2 τ' hτ'0 hτ' (m + 1) (Nat.add_le_add_right hm 1)
    refine ⟨‖ev2‖ * max M 0, fun p hp => ?_⟩
    have hpS : p ∈ S := ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hτ'⟩, mem_univ _⟩
    have hcomp := ev2.iteratedFDerivWithin_comp_left (hcd_fd p hpS) hU hpS (i := m)
      (by exact_mod_cast hm)
    change ‖iteratedFDerivWithin ℝ m (ev2 ∘ fderivWithin ℝ u S) S p‖ ≤ _
    rw [hcomp]
    refine (ev2.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [norm_iteratedFDerivWithin_fderivWithin hU hpS]
    exact mul_le_mul_of_nonneg_left ((hM p hp).trans (le_max_left _ _)) (norm_nonneg _)

lemma JointBdd.add {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {n : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : JointBdd τ₂ n u) (hv : JointBdd τ₂ n v) :
    JointBdd τ₂ n (fun p => u p + v p) := by
  induction n generalizing u v with
  | zero =>
    refine JointBdd.zero_of (hu.1.continuousOn.add hv.1.continuousOn) fun τ' hτ'0 hτ' => ?_
    obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
    obtain ⟨Mv, hMv⟩ := hv.bdd_val hτ'0 hτ'
    exact ⟨Mu + Mv, fun p hp => (abs_add_le _ _).trans (add_le_add (hMu p hp) (hMv p hp))⟩
  | succ n ih =>
    obtain ⟨hfu, hut, hux⟩ := hu.partials hτ₂
    obtain ⟨hfv, hvt, hvx⟩ := hv.partials hτ₂
    refine JointBdd.succ_of_fderiv hτ₂ (fun τ' hτ'0 hτ' => ?_) (fun p hp => ?_)
      (ih hut hvt) (ih hux hvx)
    · obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
      obtain ⟨Mv, hMv⟩ := hv.bdd_val hτ'0 hτ'
      exact ⟨Mu + Mv, fun p hp => (abs_add_le _ _).trans (add_le_add (hMu p hp) (hMv p hp))⟩
    · convert (hfu p hp).add (hfv p hp) using 1
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
      simp [smul_eq_mul]; ring

lemma JointBdd.neg {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {n : ℕ} {u : ℝ × ℝ → ℝ} (hu : JointBdd τ₂ n u) :
    JointBdd τ₂ n (fun p => -u p) := by
  induction n generalizing u with
  | zero =>
    refine JointBdd.zero_of hu.1.continuousOn.neg fun τ' hτ'0 hτ' => ?_
    obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
    exact ⟨Mu, fun p hp => by rw [abs_neg]; exact hMu p hp⟩
  | succ n ih =>
    obtain ⟨hfu, hut, hux⟩ := hu.partials hτ₂
    refine JointBdd.succ_of_fderiv hτ₂ (fun τ' hτ'0 hτ' => ?_) (fun p hp => ?_) (ih hut) (ih hux)
    · obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
      exact ⟨Mu, fun p hp => by rw [abs_neg]; exact hMu p hp⟩
    · convert (hfu p hp).neg using 1
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
      simp [smul_eq_mul]; ring

lemma JointBdd.sub {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {n : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : JointBdd τ₂ n u) (hv : JointBdd τ₂ n v) :
    JointBdd τ₂ n (fun p => u p - v p) := by
  simpa [sub_eq_add_neg] using hu.add hτ₂ (hv.neg hτ₂)

lemma JointBdd.const_mul {τ₂ : ℝ} (hτ₂ : 0 < τ₂) (c : ℝ) {n : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : JointBdd τ₂ n u) : JointBdd τ₂ n (fun p => c * u p) := by
  induction n generalizing u with
  | zero =>
    refine JointBdd.zero_of (continuousOn_const.mul hu.1.continuousOn) fun τ' hτ'0 hτ' => ?_
    obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
    exact ⟨|c| * max Mu 0, fun p hp => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMu p hp).trans (le_max_left _ _)) (abs_nonneg _)⟩
  | succ n ih =>
    obtain ⟨hfu, hut, hux⟩ := hu.partials hτ₂
    refine JointBdd.succ_of_fderiv hτ₂ (fun τ' hτ'0 hτ' => ?_) (fun p hp => ?_) (ih hut) (ih hux)
    · obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
      exact ⟨|c| * max Mu 0, fun p hp => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hMu p hp).trans (le_max_left _ _)) (abs_nonneg _)⟩
    · convert (hfu p hp).const_smul c using 1
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
      simp [smul_eq_mul]; ring

lemma JointBdd.mul {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {n : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : JointBdd τ₂ n u) (hv : JointBdd τ₂ n v) :
    JointBdd τ₂ n (fun p => u p * v p) := by
  induction n generalizing u v with
  | zero =>
    refine JointBdd.zero_of (hu.1.continuousOn.mul hv.1.continuousOn) fun τ' hτ'0 hτ' => ?_
    obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
    obtain ⟨Mv, hMv⟩ := hv.bdd_val hτ'0 hτ'
    exact ⟨max Mu 0 * max Mv 0, fun p hp => by
      rw [abs_mul]
      exact mul_le_mul ((hMu p hp).trans (le_max_left _ _)) ((hMv p hp).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)⟩
  | succ n ih =>
    obtain ⟨hfu, hut, hux⟩ := hu.partials hτ₂
    obtain ⟨hfv, hvt, hvx⟩ := hv.partials hτ₂
    have hu' := hu.of_le (Nat.le_succ n)
    have hv' := hv.of_le (Nat.le_succ n)
    refine JointBdd.succ_of_fderiv hτ₂ (fun τ' hτ'0 hτ' => ?_) (fun p hp => ?_)
      ((ih hut hv').add hτ₂ (ih hu' hvt)) ((ih hux hv').add hτ₂ (ih hu' hvx))
    · obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
      obtain ⟨Mv, hMv⟩ := hv.bdd_val hτ'0 hτ'
      exact ⟨max Mu 0 * max Mv 0, fun p hp => by
        rw [abs_mul]
        exact mul_le_mul ((hMu p hp).trans (le_max_left _ _)) ((hMv p hp).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)⟩
    · convert (hfu p hp).mul (hfv p hp) using 1
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
      simp [smul_eq_mul]; ring

lemma JointBdd.comp_smooth {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {u : ℝ × ℝ → ℝ} (hu : JointBdd τ₂ n u) :
    JointBdd τ₂ n (fun p => g (u p)) := by
  induction n generalizing g u with
  | zero =>
    refine JointBdd.zero_of (hg.continuous.comp_continuousOn hu.1.continuousOn) fun τ' hτ'0 hτ' => ?_
    obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
    obtain ⟨G, -, hG⟩ := exists_bound_on_Icc hg.continuous Mu
    exact ⟨G, fun p hp => hG _ (hMu p hp)⟩
  | succ n ih =>
    obtain ⟨hfu, hut, hux⟩ := hu.partials hτ₂
    have hu' := hu.of_le (Nat.le_succ n)
    have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    refine JointBdd.succ_of_fderiv hτ₂ (fun τ' hτ'0 hτ' => ?_) (fun p hp => ?_)
      ((ih hg' hu').mul hτ₂ hut) ((ih hg' hu').mul hτ₂ hux)
    · obtain ⟨Mu, hMu⟩ := hu.bdd_val hτ'0 hτ'
      obtain ⟨G, -, hG⟩ := exists_bound_on_Icc hg.continuous Mu
      exact ⟨G, fun p hp => hG _ (hMu p hp)⟩
    · have hdg := ((hg.differentiable (by simp)) (u p)).hasDerivAt.hasFDerivAt
      change HasFDerivWithinAt (g ∘ u) _ _ p
      convert hdg.comp_hasFDerivWithinAt p (hfu p hp) using 1
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
      simp [smul_eq_mul]; ring

/-- Uniform-in-`X` Lipschitz continuity in time for any `JointBdd τ₂ 1` function on `[0, τ'] × ℝ`. -/
lemma JointBdd.lipschitz_time {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {u : ℝ × ℝ → ℝ} (hu : JointBdd τ₂ 1 u)
    {τ' : ℝ} (hτ'0 : 0 ≤ τ') (hτ' : τ' < τ₂) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ ∈ Icc 0 τ', ∀ t₂ ∈ Icc 0 τ', ∀ X : ℝ,
      |u (t₁, X) - u (t₂, X)| ≤ L * |t₁ - t₂| := by
  obtain ⟨hfu, hut, -⟩ := hu.partials hτ₂
  obtain ⟨M, hM⟩ := hut.bdd_val hτ'0 hτ'
  refine ⟨max M 0, le_max_right _ _, fun t₁ ht₁ t₂ ht₂ X => ?_⟩
  have hsub : Icc 0 τ' ⊆ Ico 0 τ₂ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hτ'⟩
  have hgd : ∀ s ∈ Icc 0 τ',
      HasDerivWithinAt (fun t => u (t, X)) (fderivWithin ℝ u (Ico 0 τ₂ ×ˢ univ) (s, X) (1, 0))
        (Icc 0 τ') s := by
    intro s hs
    have h1 := hfu (s, X) ⟨hsub hs, mem_univ _⟩
    have h2 : HasDerivWithinAt (fun t => ((t, X) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) (Icc 0 τ') s :=
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s X)).hasDerivWithinAt
    have hmaps : MapsTo (fun t => ((t, X) : ℝ × ℝ)) (Icc 0 τ') (Ico 0 τ₂ ×ˢ univ) :=
      fun t ht => ⟨hsub ht, mem_univ _⟩
    have hc := h1.comp_hasDerivWithinAt s h2 hmaps
    refine hc.congr_deriv ?_
    simp [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hgb : ∀ s ∈ Icc 0 τ', ‖fderivWithin ℝ u (Ico 0 τ₂ ×ˢ univ) (s, X) (1, 0)‖ ≤ max M 0 := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact (hM (s, X) ⟨hs, mem_univ _⟩).trans (le_max_left _ _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb (convex_Icc 0 τ') ht₂ ht₁
  simpa [Real.norm_eq_abs] using hmvt

lemma contDiff_slice_of_spaceCk {τ' : ℝ} {t : ℝ} (ht : t ∈ Icc 0 τ') (k : ℕ) :
    ∀ {u : ℝ → ℝ → ℝ}, SpaceCk τ' k u → ContDiff ℝ k (u t) := by
  induction k with
  | zero =>
    intro u hsp
    rw [Nat.cast_zero, contDiff_zero]
    have hc := hsp.cont_deriv le_rfl
    have h1 := hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
    have heq : (Function.uncurry (fun s x => iteratedDeriv 0 (u s) x)) ∘ (fun x => (t, id x)) = u t :=
      funext fun x => by simp [iteratedDeriv_zero]
    rwa [heq] at h1
  | succ m ihm =>
    intro u hsp
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => ?_, fun h => by simp at h, ihm hsp.deriv_shift⟩
    have hd := hsp.2 0 (Nat.succ_pos m) t ht x
    rw [iteratedDeriv_zero] at hd
    exact hd.differentiableAt

/-- Leibniz rule for `JointBdd`: if `a^{(i)}, b^{(i)}` are `JointBdd τ₂ n` for `i ≤ k`,
then `(a * b)^{(k)}` is `JointBdd τ₂ n`. -/
lemma jointBdd_iterDeriv_mul {τ₂ : ℝ} (hτ₂ : 0 < τ₂) (n k : ℕ) {a b : ℝ → ℝ → ℝ}
    (hcd : ∀ t ∈ Ico 0 τ₂, ContDiff ℝ k (a t) ∧ ContDiff ℝ k (b t))
    (ha : ∀ i ≤ k, JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv i (a t) x)))
    (hb : ∀ i ≤ k, JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv i (b t) x))) :
    JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv k (fun y => a t y * b t y) x)) := by
  have hfin : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ k) →
      JointBdd τ₂ n (fun p : ℝ × ℝ =>
        ∑ i ∈ s, ((k.choose i : ℝ) *
          (iteratedDeriv i (a p.1) p.2 * iteratedDeriv (k - i) (b p.1) p.2))) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simpa using JointBdd.const_zero (τ₂ := τ₂) n
    | @insert i s hi ihs =>
      have hi_le : i ≤ k := hs i (Finset.mem_insert_self i s)
      have hterm : JointBdd τ₂ n (fun p : ℝ × ℝ =>
          (k.choose i : ℝ) *
            (iteratedDeriv i (a p.1) p.2 * iteratedDeriv (k - i) (b p.1) p.2)) :=
        ((ha i hi_le).mul hτ₂ (hb (k - i) (Nat.sub_le k i))).const_mul hτ₂ _
      have hrest := ihs (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      simpa [Finset.sum_insert hi] using hterm.add hτ₂ hrest
  have htot := hfin (Finset.range (k + 1)) (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  refine htot.congr fun p hp => ?_
  dsimp only [Function.uncurry]
  have h1 := iteratedDeriv_mul (x := p.2) (n := k)
    ((hcd p.1 hp.1).1.contDiffAt) ((hcd p.1 hp.1).2.contDiffAt)
  change iteratedDeriv k (a p.1 * b p.1) p.2 = _
  simpa [mul_assoc] using h1

/-- Faà di Bruno for `JointBdd`: if `u^{(i)}` is `JointBdd τ₂ n` for all `i`, then `(g ∘ u)^{(k)}`
is `JointBdd τ₂ n` for all `k` and smooth `g`. -/
lemma jointBdd_iterDeriv_comp {τ₂ : ℝ} (hτ₂ : 0 < τ₂) (n : ℕ) {u : ℝ → ℝ → ℝ}
    (hcd : ∀ t ∈ Ico 0 τ₂, ∀ k : ℕ, ContDiff ℝ k (u t))
    (hu : ∀ k : ℕ, JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv k (u t) x))) :
    ∀ (k : ℕ) (g : ℝ → ℝ), ContDiff ℝ ∞ g →
      JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv k (fun y => g (u t y)) x)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro g hg
    cases k with
    | zero =>
      refine ((hu 0).comp_smooth hτ₂ hg).congr fun p _ => ?_
      simp [Function.uncurry, iteratedDeriv_zero]
    | succ m =>
      have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
      have hprod := jointBdd_iterDeriv_mul hτ₂ n m
        (a := fun t y => deriv g (u t y)) (b := fun t y => deriv (u t) y)
        (fun t ht => ⟨(hg'.of_le (by simp)).comp (hcd t ht m), by
          have h1 : ContDiff ℝ (m + 1 : ℕ) (u t) := hcd t ht (m + 1)
          rw [Nat.cast_succ, contDiff_succ_iff_deriv] at h1
          exact h1.2.2⟩)
        (fun i hi => ih i (Nat.lt_succ_of_le hi) (deriv g) hg')
        (fun i _ => (hu (i + 1)).congr fun p _ => by
          dsimp only [Function.uncurry]; rw [iteratedDeriv_succ'])
      refine hprod.congr fun p hp => ?_
      dsimp only [Function.uncurry]
      rw [iteratedDeriv_succ']
      congr 1; funext y
      exact (((hg.differentiable (by simp)) (u p.1 y)).hasDerivAt.comp y
        (((hcd p.1 hp.1 1).differentiable one_ne_zero) y).hasDerivAt).deriv

set_option maxHeartbeats 800000 in
/-- **Joint `C^∞` bootstrap on `Ico 0 τ₂ ×ˢ univ`**: for every `n : ℕ` and every `k : ℕ`,
`F^{(k)}` and `T^{(k)}` satisfy `JointBdd τ₂ n`. -/
theorem classical_jointBdd {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τ₂ : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν g F₀ T₀ τ₂ F T) (hν : 0 < ν) (hg : ContDiff ℝ ∞ g)
    (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀) (n : ℕ) :
    ∀ k : ℕ,
      JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv k (F t) x)) ∧
      JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv k (T t) x)) := by
  have hτ₂ : 0 < τ₂ := hsol.pos_time
  have hsp : ∀ τ' : ℝ, 0 ≤ τ' → τ' < τ₂ → ∀ k : ℕ, SpaceCk τ' k F ∧ SpaceCk τ' k T :=
    fun τ' hτ'0 hτ' k =>
      let h := classical_spaceCk_and_duhamel hsol hν hg hF₀ hT₀ hτ'0 hτ' k
      ⟨h.1, h.2.1⟩
  have hcdF : ∀ t ∈ Ico 0 τ₂, ∀ k : ℕ, ContDiff ℝ k (F t) := fun t ht k =>
    contDiff_slice_of_spaceCk ⟨ht.1, le_rfl⟩ k (hsp t ht.1 ht.2 k).1
  have hcdT : ∀ t ∈ Ico 0 τ₂, ∀ k : ℕ, ContDiff ℝ k (T t) := fun t ht k =>
    contDiff_slice_of_spaceCk ⟨ht.1, le_rfl⟩ k (hsp t ht.1 ht.2 k).2
  set r : ℝ → ℝ → ℝ := fun s y => F s y * g (T s y)
  have hcont_strip' : ∀ (u : ℝ → ℝ → ℝ),
      (∀ τ' : ℝ, 0 ≤ τ' → τ' < τ₂ →
        ContinuousOn (Function.uncurry u) (Icc 0 τ' ×ˢ univ)) →
      ContinuousOn (Function.uncurry u) (Ico 0 τ₂ ×ˢ univ) := by
    intro u hu p hp
    set τ' := (p.1 + τ₂) / 2 with hτ'_def
    have hτ'0 : 0 ≤ τ' := by rw [hτ'_def]; linarith [hp.1.1, hp.1.2]
    have hτ' : τ' < τ₂ := by rw [hτ'_def]; linarith [hp.1.2]
    have hp' : p.1 < τ' := by rw [hτ'_def]; linarith [hp.1.2]
    have hmem : {q : ℝ × ℝ | q.1 < τ'} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hp'
    have hsub : (Ico 0 τ₂ ×ˢ (univ : Set ℝ)) ∩ {q : ℝ × ℝ | q.1 < τ'} ⊆ Icc 0 τ' ×ˢ univ :=
      fun q hq => ⟨⟨hq.1.1.1, hq.2.le⟩, mem_univ _⟩
    exact (continuousWithinAt_inter hmem).mp
      ((hu τ' hτ'0 hτ' p ⟨⟨hp.1.1, hp'.le⟩, mem_univ _⟩).mono hsub)
  induction n with
  | zero =>
    intro k
    refine ⟨JointBdd.zero_of (hcont_strip' _ fun τ' h0 h1 => (hsp τ' h0 h1 k).1.cont_deriv le_rfl)
        (fun τ' h0 h1 => by
          obtain ⟨M, hM⟩ := (hsp τ' h0 h1 k).1.bdd_deriv le_rfl
          exact ⟨M, fun p hp => hM p.1 hp.1 p.2⟩),
      JointBdd.zero_of (hcont_strip' _ fun τ' h0 h1 => (hsp τ' h0 h1 k).2.cont_deriv le_rfl)
        (fun τ' h0 h1 => by
          obtain ⟨M, hM⟩ := (hsp τ' h0 h1 k).2.bdd_deriv le_rfl
          exact ⟨M, fun p hp => hM p.1 hp.1 p.2⟩)⟩
  | succ n ih =>
    have hF_n : ∀ j : ℕ, JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv j (F t) x)) :=
      fun j => (ih j).1
    have hT_n : ∀ j : ℕ, JointBdd τ₂ n (Function.uncurry (fun t x => iteratedDeriv j (T t) x)) :=
      fun j => (ih j).2
    have hcomp_n : ∀ j : ℕ, JointBdd τ₂ n
        (Function.uncurry (fun t x => iteratedDeriv j (fun y => g (T t y)) x)) :=
      fun j => jointBdd_iterDeriv_comp hτ₂ n hcdT hT_n j g hg
    have hr_n : ∀ j : ℕ, JointBdd τ₂ n
        (Function.uncurry (fun t x => iteratedDeriv j (r t) x)) := fun j =>
      jointBdd_iterDeriv_mul hτ₂ n j
        (fun t ht => ⟨hcdF t ht j, (hg.of_le (by simp)).comp (hcdT t ht j)⟩)
        (fun i _ => hF_n i) (fun i _ => hcomp_n i)
    intro k
    have hFt_jb : JointBdd τ₂ n
        (fun p : ℝ × ℝ => ν * iteratedDeriv (k + 2) (F p.1) p.2 - iteratedDeriv k (r p.1) p.2) :=
      ((hF_n (k + 2)).const_mul hτ₂ ν).sub hτ₂ (hr_n k)
    have hTt_jb : JointBdd τ₂ n
        (fun p : ℝ × ℝ => iteratedDeriv (k + 2) (T p.1) p.2 + iteratedDeriv k (r p.1) p.2) :=
      (hT_n (k + 2)).add hτ₂ (hr_n k)
    -- Verify time and space partial derivatives on `Ico 0 τ₂ ×ˢ univ`
    have ht_F : ∀ p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ),
        HasDerivWithinAt (fun s => iteratedDeriv k (F s) p.2)
          (ν * iteratedDeriv (k + 2) (F p.1) p.2 - iteratedDeriv k (r p.1) p.2) (Ico 0 τ₂) p.1 := by
      intro p hp
      have hslice : ContinuousOn (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (Ico 0 τ₂) :=
        (continuous_id.prodMk (continuous_const (y := p.2))).continuousOn
      have hf_cont : ContinuousOn (fun s => iteratedDeriv k (F s) p.2) (Ico 0 τ₂) :=
        ((hF_n k).1.continuousOn.comp hslice fun s hs => ⟨hs, mem_univ _⟩).congr fun _ _ => rfl
      have hg_cont : ContinuousOn
          (fun s => ν * iteratedDeriv (k + 2) (F s) p.2 - iteratedDeriv k (r s) p.2) (Ico 0 τ₂) :=
        (hFt_jb.1.continuousOn.comp hslice fun s hs => ⟨hs, mem_univ _⟩).congr fun _ _ => rfl
      refine (hasDerivWithinAt_Ico_of_interior hτ₂ hf_cont hg_cont (fun t ht => ?_)).2 p.1 hp.1
      exact (classical_iterDeriv_hasDerivAt_time hsol hν hg hF₀ hT₀
        (by linarith [ht.1, ht.2] : 0 < (t + τ₂) / 2) (by linarith [ht.2] : (t + τ₂) / 2 < τ₂)
        k ⟨ht.1, by linarith [ht.2]⟩ p.2).1
    have ht_T : ∀ p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ),
        HasDerivWithinAt (fun s => iteratedDeriv k (T s) p.2)
          (iteratedDeriv (k + 2) (T p.1) p.2 + iteratedDeriv k (r p.1) p.2) (Ico 0 τ₂) p.1 := by
      intro p hp
      have hslice : ContinuousOn (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (Ico 0 τ₂) :=
        (continuous_id.prodMk (continuous_const (y := p.2))).continuousOn
      have hf_cont : ContinuousOn (fun s => iteratedDeriv k (T s) p.2) (Ico 0 τ₂) :=
        ((hT_n k).1.continuousOn.comp hslice fun s hs => ⟨hs, mem_univ _⟩).congr fun _ _ => rfl
      have hg_cont : ContinuousOn
          (fun s => iteratedDeriv (k + 2) (T s) p.2 + iteratedDeriv k (r s) p.2) (Ico 0 τ₂) :=
        (hTt_jb.1.continuousOn.comp hslice fun s hs => ⟨hs, mem_univ _⟩).congr fun _ _ => rfl
      refine (hasDerivWithinAt_Ico_of_interior hτ₂ hf_cont hg_cont (fun t ht => ?_)).2 p.1 hp.1
      exact (classical_iterDeriv_hasDerivAt_time hsol hν hg hF₀ hT₀
        (by linarith [ht.1, ht.2] : 0 < (t + τ₂) / 2) (by linarith [ht.2] : (t + τ₂) / 2 < τ₂)
        k ⟨ht.1, by linarith [ht.2]⟩ p.2).2
    have hx_F : ∀ p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ),
        HasDerivAt (fun y => iteratedDeriv k (F p.1) y) (iteratedDeriv (k + 1) (F p.1) p.2) p.2 :=
      fun p hp => (hsp p.1 hp.1.1 hp.1.2 (k + 1)).1.2 k (Nat.lt_succ_self k) p.1 ⟨hp.1.1, le_rfl⟩ p.2
    have hx_T : ∀ p ∈ Ico 0 τ₂ ×ˢ (univ : Set ℝ),
        HasDerivAt (fun y => iteratedDeriv k (T p.1) y) (iteratedDeriv (k + 1) (T p.1) p.2) p.2 :=
      fun p hp => (hsp p.1 hp.1.1 hp.1.2 (k + 1)).2.2 k (Nat.lt_succ_self k) p.1 ⟨hp.1.1, le_rfl⟩ p.2
    refine ⟨JointBdd.succ_of_fderiv hτ₂ (fun τ' h0 h1 => (hF_n k).bdd_val h0 h1)
        (fun p hp => hasFDerivWithinAt_strip_of_partials ht_F hx_F hFt_jb.1.continuousOn hp)
        hFt_jb (hF_n (k + 1)),
      JointBdd.succ_of_fderiv hτ₂ (fun τ' h0 h1 => (hT_n k).bdd_val h0 h1)
        (fun p hp => hasFDerivWithinAt_strip_of_partials ht_T hx_T hTt_jb.1.continuousOn hp)
        hTt_jb (hT_n (k + 1))⟩

/-! ### 5. Non-parametric full physical solution (`IsFullPhysicalSol`) -/

lemma fullPhysicalSol_of_maxSol {ν : ℝ} {ρ : ℕ} (hν : 0 < ν) {F₀ T₀ : ℝ → ℝ}
    (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀)
    {τmax : EReal} {F T : ℝ → ℝ → ℝ}
    (hmax : IsMaxSol ν (expPow ρ) F₀ T₀ τmax F T)
    (huniq : ∀ (τ : ℝ) (F' T' : ℝ → ℝ → ℝ), IsClassicalSolution ν (expPow ρ) F₀ T₀ τ F' T' →
      (τ : EReal) ≤ τmax ∧ ∀ t ∈ Ico 0 τ, ∀ X, F' t X = F t X ∧ T' t X = T t X)
    (hblow_raw : τmax ≠ ⊤ → ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ (t : EReal) < τmax ∧ ∃ X, M < T t X)
    (heven : ∀ t : ℝ, 0 ≤ t → (t : EReal) < τmax → ∀ X, F t (-X) = F t X ∧ T t (-X) = T t X) :
    IsFullPhysicalSol ν ρ F₀ T₀ τmax F T := by
  set dom : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ (p.1 : EReal) < τmax}
  have hg : ContDiff ℝ ∞ (expPow ρ) := contDiff_expPow ρ
  have hg0 : ∀ y, 0 ≤ expPow ρ y := expPow_nonneg ρ
  have hsol_lt : ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) < τmax →
      IsClassicalSolution ν (expPow ρ) F₀ T₀ τ' F T :=
    fun τ' hτ'0 hτ'lt => hmax.sol τ' hτ'0 hτ'lt.le
  -- `dom ∩ {p | p.1 < τ₂} = Ico 0 τ₂ ×ˢ univ` when `(τ₂ : EReal) < τmax`
  have hdom_inter : ∀ (τ₂ : ℝ), (τ₂ : EReal) < τmax →
      dom ∩ {p : ℝ × ℝ | p.1 < τ₂} = Ico 0 τ₂ ×ˢ (univ : Set ℝ) := by
    intro τ₂ hτ₂
    ext ⟨t, x⟩
    simp only [dom, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ico, mem_univ, and_true]
    constructor
    · rintro ⟨⟨ht0, _⟩, ht2⟩; exact ⟨ht0, ht2⟩
    · rintro ⟨ht0, ht2⟩; exact ⟨⟨ht0, lt_trans (EReal.coe_lt_coe_iff.mpr ht2) hτ₂⟩, ht2⟩
  -- `ContDiffOn ℝ ∞` on `dom`
  have hcd_FT : ContDiffOn ℝ ∞ (Function.uncurry F) dom ∧
      ContDiffOn ℝ ∞ (Function.uncurry T) dom := by
    constructor <;> rw [contDiffOn_infty] <;> intro n <;> apply contDiffOn_of_locally_contDiffOn <;>
    · intro p hp
      obtain ⟨τ₂, hτ₂_gt, hsol₂⟩ := hmax.exists_gt hp.1 hp.2
      obtain ⟨τ₃, hτ₃_gt, hτ₃_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hp.2
      have hτ₃_gt' : p.1 < τ₃ := EReal.coe_lt_coe_iff.mp hτ₃_gt
      have hsol₃ := hmax.sol τ₃ (by linarith [hp.1]) hτ₃_lt.le
      have hjb := classical_jointBdd hsol₃ hν hg hF₀ hT₀ n 0
      refine ⟨{q : ℝ × ℝ | q.1 < τ₃}, isOpen_lt continuous_fst continuous_const, hτ₃_gt', ?_⟩
      rw [hdom_inter τ₃ hτ₃_lt]
      first | exact by simpa [iteratedDeriv_zero, Function.uncurry] using hjb.1.1
            | exact by simpa [iteratedDeriv_zero, Function.uncurry] using hjb.2.1
  -- Bounded `iteratedFDerivWithin` on `[0, τ'] × ℝ`
  have hbdd_deriv : ∀ τ' : ℝ, 0 ≤ τ' → (τ' : EReal) < τmax → ∀ n : ℕ, ∃ M : ℝ,
      ∀ τ ∈ Icc 0 τ', ∀ X : ℝ,
        ‖iteratedFDerivWithin ℝ n (Function.uncurry F) dom (τ, X)‖ ≤ M ∧
        ‖iteratedFDerivWithin ℝ n (Function.uncurry T) dom (τ, X)‖ ≤ M := by
    intro τ' hτ'0 hτ'lt n
    obtain ⟨τ₂, hτ'lt2, hτ₂lt⟩ := EReal.lt_iff_exists_real_btwn.mp hτ'lt
    have hτ'lt2' : τ' < τ₂ := EReal.coe_lt_coe_iff.mp hτ'lt2
    have hsol₂ := hmax.sol τ₂ (by linarith) hτ₂lt.le
    have hjb := classical_jointBdd hsol₂ hν hg hF₀ hT₀ n 0
    obtain ⟨MF, hMF⟩ := hjb.1.2 τ' hτ'0 hτ'lt2' n le_rfl
    obtain ⟨MT, hMT⟩ := hjb.2.2 τ' hτ'0 hτ'lt2' n le_rfl
    refine ⟨max MF MT, fun τ hτ X => ?_⟩
    have hopen : {q : ℝ × ℝ | q.1 < τ₂} ∈ 𝓝 (τ, X) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (lt_of_le_of_lt hτ.2 hτ'lt2')
    have hset : dom =ᶠ[𝓝 (τ, X)] Ico 0 τ₂ ×ˢ (univ : Set ℝ) := by
      rw [← hdom_inter τ₂ hτ₂lt]
      filter_upwards [hopen] with q hq
      exact ⟨fun h => ⟨h, hq⟩, fun h => h.1⟩
    rw [iteratedFDerivWithin_congr_set hset n, iteratedFDerivWithin_congr_set hset n]
    have hF0eq : Function.uncurry F = Function.uncurry (fun t x => iteratedDeriv 0 (F t) x) := by
      ext ⟨t, x⟩; simp [iteratedDeriv_zero]
    have hT0eq : Function.uncurry T = Function.uncurry (fun t x => iteratedDeriv 0 (T t) x) := by
      ext ⟨t, x⟩; simp [iteratedDeriv_zero]
    rw [hF0eq, hT0eq]
    exact ⟨(hMF (τ, X) ⟨hτ, mem_univ _⟩).trans (le_max_left _ _),
      (hMT (τ, X) ⟨hτ, mem_univ _⟩).trans (le_max_right _ _)⟩
  -- PDE on `[0, τmax) × ℝ` via `dTimeOn`
  have hpde_on : ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax → ∀ X : ℝ,
      dTimeOn F τ X = ν * dSpace2 F τ X - F τ X * expPow ρ (T τ X) ∧
      dTimeOn T τ X = dSpace2 T τ X + F τ X * expPow ρ (T τ X) := by
    intro τ hτ0 hτlt X
    obtain ⟨τ₂, hτ₂_gt, hsol₂⟩ := hmax.exists_gt hτ0 hτlt
    have hτ₂0 : 0 < τ₂ := by linarith
    have hjb0 := classical_jointBdd hsol₂ hν hg hF₀ hT₀ 0 0
    have hjb2 := classical_jointBdd hsol₂ hν hg hF₀ hT₀ 0 2
    have hsliceX : ContinuousOn (fun s : ℝ => ((s, X) : ℝ × ℝ)) (Ico 0 τ₂) :=
      (continuous_id.prodMk (continuous_const (y := X))).continuousOn
    have hF_cont : ContinuousOn (fun s => F s X) (Ico 0 τ₂) :=
      (hsol₂.cont_F.comp hsliceX fun s hs => ⟨hs, mem_univ _⟩).congr fun _ _ => rfl
    have hT_cont : ContinuousOn (fun s => T s X) (Ico 0 τ₂) :=
      (hsol₂.cont_T.comp hsliceX fun s hs => ⟨hs, mem_univ _⟩).congr fun _ _ => rfl
    have hF2_cont : ContinuousOn (fun s => dSpace2 F s X) (Ico 0 τ₂) := by
      have hc := hjb2.1.1.continuousOn.comp hsliceX fun s hs => ⟨hs, mem_univ _⟩
      exact hc.congr fun s _ => by simp [dSpace2, iteratedDeriv_succ]
    have hT2_cont : ContinuousOn (fun s => dSpace2 T s X) (Ico 0 τ₂) := by
      have hc := hjb2.2.1.continuousOn.comp hsliceX fun s hs => ⟨hs, mem_univ _⟩
      exact hc.congr fun s _ => by simp [dSpace2, iteratedDeriv_succ]
    have hr_cont : ContinuousOn (fun s => F s X * expPow ρ (T s X)) (Ico 0 τ₂) :=
      hF_cont.mul (hg.continuous.comp_continuousOn hT_cont)
    have hFrhs_cont : ContinuousOn (fun s => ν * dSpace2 F s X - F s X * expPow ρ (T s X)) (Ico 0 τ₂) :=
      ((continuousOn_const (c := ν)).mul hF2_cont).sub hr_cont
    have hTrhs_cont : ContinuousOn (fun s => dSpace2 T s X + F s X * expPow ρ (T s X)) (Ico 0 τ₂) :=
      hT2_cont.add hr_cont
    have hdF := (hasDerivWithinAt_Ico_of_interior hτ₂0 hF_cont hFrhs_cont fun t ht => by
        rw [← hsol₂.pde_F t ht X]; exact (hsol₂.diffTime_F t ht X).hasDerivAt).2 τ ⟨hτ0, hτ₂_gt⟩
    have hdT := (hasDerivWithinAt_Ico_of_interior hτ₂0 hT_cont hTrhs_cont fun t ht => by
        rw [← hsol₂.pde_T t ht X]; exact (hsol₂.diffTime_T t ht X).hasDerivAt).2 τ ⟨hτ0, hτ₂_gt⟩
    have hmem : Iio τ₂ ∈ 𝓝 τ := isOpen_Iio.mem_nhds hτ₂_gt
    have heqI : Ici (0 : ℝ) ∩ Iio τ₂ = Ico 0 τ₂ := rfl
    have hU : UniqueDiffWithinAt ℝ (Ico 0 τ₂) τ := uniqueDiffOn_Ico 0 τ₂ τ ⟨hτ0, hτ₂_gt⟩
    constructor
    · unfold dTimeOn
      rw [← derivWithin_inter hmem, heqI, hdF.derivWithin hU]
    · unfold dTimeOn
      rw [← derivWithin_inter hmem, heqI, hdT.derivWithin hU]
  -- Initial data
  have hinit : ∀ X, F 0 X = F₀ X ∧ T 0 X = T₀ X := by
    obtain ⟨τ₂, _, hsol₂⟩ := hmax.exists_gt le_rfl hmax.pos
    exact fun X => ⟨hsol₂.initial_F X, hsol₂.initial_T X⟩
  -- Pointwise bounds including exact `⨆ x, F₀ x`
  have hpt : ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax → ∀ X,
      F τ (-X) = F τ X ∧ T τ (-X) = T τ X ∧ 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x ∧ 0 ≤ T τ X := by
    intro τ hτ0 hτlt X
    obtain ⟨τ₂, hτ₂, hsol₂⟩ := hmax.exists_gt hτ0 hτlt
    have hev := heven τ hτ0 hτlt X
    have hbdd := admissible_bddAbove hF₀
    exact ⟨hev.1, hev.2,
      hsol₂.fuel_nonneg hν.le hg0 hF₀.nonneg τ ⟨hτ0, hτ₂⟩ X,
      hsol₂.fuel_le hν.le hg0 hF₀.nonneg (fun x => le_ciSup hbdd x) τ ⟨hτ0, hτ₂⟩ X,
      hsol₂.temp_nonneg hν.le hg0 hF₀.nonneg hT₀.nonneg τ ⟨hτ0, hτ₂⟩ X⟩
  -- Blowup alternative
  have hblow : ∀ τ_fin : ℝ, τmax = (τ_fin : EReal) →
      ∀ M : ℝ, ∃ τ ∈ Ico 0 τ_fin, ∃ X : ℝ, M < T τ X := by
    intro τ_fin hfin M
    obtain ⟨t, ht0, htlt, X, hX⟩ := hblow_raw (by rw [hfin]; exact EReal.coe_ne_top τ_fin) M
    rw [hfin] at htlt
    exact ⟨t, ⟨ht0, EReal.coe_lt_coe_iff.mp htlt⟩, X, hX⟩
  exact ⟨hmax.pos, hsol_lt, fun τ' F' T' _ _ h' => (huniq τ' F' T' h').2,
    hcd_FT.1, hcd_FT.2, hbdd_deriv, hpde_on, hinit, hpt, hblow⟩

theorem exists_fullPhysicalSol {ν : ℝ} {ρ : ℕ} (hν : 0 < ν) {F₀ T₀ : ℝ → ℝ}
    (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀) :
    ∃ (τmax : EReal) (F T : ℝ → ℝ → ℝ),
      IsMaxSol ν (expPow ρ) F₀ T₀ τmax F T ∧ IsFullPhysicalSol ν ρ F₀ T₀ τmax F T := by
  obtain ⟨MF0, MF1, hCF⟩ := admissible_c1Data_iter hF₀ 0
  obtain ⟨MT0, MT1, hCT⟩ := admissible_c1Data_iter hT₀ 0
  change C1Data MF0 MF1 (iteratedDeriv 0 F₀) (iteratedDeriv 1 F₀) at hCF
  change C1Data MT0 MT1 (iteratedDeriv 0 T₀) (iteratedDeriv 1 T₀) at hCT
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hCF hCT
  set M₀ := max MF0 MT0
  set M₁ := max MF1 MT1
  have hCF' : C1Data M₀ M₁ F₀ (deriv F₀) :=
    ⟨hCF.cont, hCF.deriv, hCF.cont', fun y => (hCF.bdd y).trans (le_max_left _ _),
      fun y => (hCF.bdd' y).trans (le_max_left _ _)⟩
  have hCT' : C1Data M₀ M₁ T₀ (deriv T₀) :=
    ⟨hCT.cont, hCT.deriv, hCT.cont', fun y => (hCT.bdd y).trans (le_max_right _ _),
      fun y => (hCT.bdd' y).trans (le_max_right _ _)⟩
  obtain ⟨τs, F, T, hmax, huniq, -, hblow, heven⟩ :=
    physical_flow hν ((contDiff_expPow ρ).of_le (by simp)) (expPow_nonneg ρ) hCF' hCT'
      hF₀.nonneg hT₀.nonneg
  exact ⟨τs, F, T, hmax,
    fullPhysicalSol_of_maxSol hν hF₀ hT₀ hmax huniq hblow (heven hF₀.even hT₀.even)⟩

/-! ### 6. Uniform-to-`τ = 0` second-derivative stability and parametric flow (`IsParamPhysicalFlow`) -/

set_option maxHeartbeats 1200000 in
/-- **Lipschitz dependence of `dSpace2` down to `τ = 0`** for smooth admissible data whose
derivatives up to order 2 differ by at most `δ`. Unlike `StabilityDeriv.stability_dSpace2`, there
is no `1/√t` factor because `dSpace2 u(t) = freeEvol d u₀''(t) ± duhOpX d (reactX)(t)`. -/
theorem stability_dSpace2_from_zero {ν : ℝ} {g : ℝ → ℝ} (hν : 0 < ν) (hg : ContDiff ℝ ∞ g)
    (M B τ' : ℝ) (hτ'0 : 0 ≤ τ') :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ (F₀ T₀ F₀' T₀' : ℝ → ℝ) (τ₁ τ₂ : ℝ) (F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ),
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        IsAdmissibleDatum F₀' → IsAdmissibleDatum T₀' →
        IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁ → IsClassicalSolution ν g F₀' T₀' τ₂ F₂ T₂ →
        τ' < τ₁ → τ' < τ₂ →
        (∀ X, |deriv F₀ X| ≤ B ∧ |deriv T₀ X| ≤ B ∧ |deriv F₀' X| ≤ B ∧ |deriv T₀' X| ≤ B) →
        (∀ s ∈ Icc 0 τ', ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M ∧ |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M) →
        ∀ δ : ℝ,
          (∀ k ≤ 2, ∀ X,
            |iteratedDeriv k F₀ X - iteratedDeriv k F₀' X| ≤ δ ∧
            |iteratedDeriv k T₀ X - iteratedDeriv k T₀' X| ≤ δ) →
          ∀ s ∈ Icc 0 τ', ∀ X,
            |dSpace F₁ s X - dSpace F₂ s X| ≤ C₁ * δ ∧
            |dSpace T₁ s X - dSpace T₂ s X| ≤ C₁ * δ ∧
            |dSpace2 F₁ s X - dSpace2 F₂ s X| ≤ C₂ * δ ∧
            |dSpace2 T₁ s X - dSpace2 T₂ s X| ≤ C₂ * δ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hgc := hg1.continuous
  obtain ⟨C₀, hC₀, hstab⟩ := stability_const hν hg1 M τ'
  obtain ⟨C₁₀, hC₁₀, hstab1⟩ := stability_dSpace hν hg1 M τ'
  set C₁ := max C₁₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := by linarith
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc M
  obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg1 M
  have hg' : ContDiff ℝ 1 (deriv g) := ((contDiff_infty_iff_deriv.mp hg).2).of_le (by simp)
  obtain ⟨G', hG'0, hG'⟩ := exists_bound_on_Icc hg'.continuous M
  obtain ⟨Lg', hLg'0, hLg'⟩ := lipschitz_on_Icc_of_contDiff hg' M
  have hm : 0 < min ν 1 := lt_min hν one_pos
  set W := 2 * √τ' / √(π * min ν 1) with hW
  have hW0 : 0 ≤ W := by positivity
  set D := |B| + |M| * G * W with hD
  set K₂ := C₁ * G + D * (Lg * C₀) + C₀ * G' * D + |M| * (Lg' * C₀) * D + |M| * G' * C₁ with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨C₁, 1 + K₂ * W, hC₁, by linarith [mul_nonneg hK₂0 hW0], ?_⟩
  intro F₀ T₀ F₀' T₀' τ₁ τ₂ F₁ T₁ F₂ T₂ hF₀ hT₀ hF₀' hT₀' h₁ h₂ hτ1 hτ2 hB hM δ hδ
  have hδ0 : 0 ≤ δ := by
    have := (hδ 0 (by norm_num) 0).1
    exact le_trans (abs_nonneg _) this
  -- Build common `C1Data` bounds for `F₀, T₀, F₀', T₀'`
  obtain ⟨AF1, -, hAF1⟩ := admissible_exists_bound hF₀ 0
  obtain ⟨AT1, -, hAT1⟩ := admissible_exists_bound hT₀ 0
  obtain ⟨AF2, -, hAF2⟩ := admissible_exists_bound hF₀' 0
  obtain ⟨AT2, -, hAT2⟩ := admissible_exists_bound hT₀' 0
  set A := max (max AF1 AT1) (max AF2 AT2)
  have mkC1 : ∀ {u : ℝ → ℝ}, IsAdmissibleDatum u → (∀ X, |u X| ≤ A) → (∀ X, |deriv u X| ≤ B) →
      C1Data A B u (deriv u) := fun hu hA hB' =>
    ⟨hu.smooth.continuous, fun x => ((hu.smooth.differentiable (by simp)) x).hasDerivAt,
      ((contDiff_infty_iff_deriv.mp hu.smooth).2).continuous, hA, hB'⟩
  have hCF1 : C1Data A B F₀ (deriv F₀) := mkC1 hF₀
    (fun X => (show |F₀ X| ≤ AF1 by simpa [iteratedDeriv_zero] using hAF1 X).trans
      ((le_max_left _ _).trans (le_max_left _ _))) (fun X => (hB X).1)
  have hCT1 : C1Data A B T₀ (deriv T₀) := mkC1 hT₀
    (fun X => (show |T₀ X| ≤ AT1 by simpa [iteratedDeriv_zero] using hAT1 X).trans
      ((le_max_right _ _).trans (le_max_left _ _))) (fun X => (hB X).2.1)
  have hCF2 : C1Data A B F₀' (deriv F₀') := mkC1 hF₀'
    (fun X => (show |F₀' X| ≤ AF2 by simpa [iteratedDeriv_zero] using hAF2 X).trans
      ((le_max_left _ _).trans (le_max_right _ _))) (fun X => (hB X).2.2.1)
  have hCT2 : C1Data A B T₀' (deriv T₀') := mkC1 hT₀'
    (fun X => (show |T₀' X| ≤ AT2 by simpa [iteratedDeriv_zero] using hAT2 X).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (fun X => (hB X).2.2.2)
  have hδ1 : ∀ X, |F₀ X - F₀' X| ≤ δ ∧ |T₀ X - T₀' X| ≤ δ ∧
      |deriv F₀ X - deriv F₀' X| ≤ δ ∧ |deriv T₀ X - deriv T₀' X| ≤ δ := by
    intro X
    have d0 := hδ 0 (by norm_num) X
    have d1 := hδ 1 (by norm_num) X
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at d0 d1
    exact ⟨d0.1, d0.2, d1.1, d1.2⟩
  -- Values on `[0, τ']`
  have hval : ∀ s ∈ Icc 0 τ', ∀ X, |F₁ s X - F₂ s X| ≤ C₀ * δ ∧ |T₁ s X - T₂ s X| ≤ C₀ * δ :=
    hstab τ' hτ'0 le_rfl F₀ T₀ F₀' T₀' τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ hτ1 hτ2 hM δ
      (fun X => ⟨(hδ1 X).1, (hδ1 X).2.1⟩)
  -- First space derivatives on `[0, τ']` (including `s = 0`)
  have hder : ∀ s ∈ Icc 0 τ', ∀ X,
      |dSpace F₁ s X - dSpace F₂ s X| ≤ C₁ * δ ∧ |dSpace T₁ s X - dSpace T₂ s X| ≤ C₁ * δ := by
    intro s hs X
    rcases hs.1.lt_or_eq with hpos | rfl
    · have h := hstab1 s hpos hs.2 F₀ T₀ F₀' T₀' (deriv F₀) (deriv T₀) (deriv F₀') (deriv T₀')
        A B τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ (lt_of_le_of_lt hs.2 hτ1) (lt_of_le_of_lt hs.2 hτ2)
        hCF1 hCT1 hCF2 hCT2 (fun s' hs' Y => hM s' ⟨hs'.1, hs'.2.trans hs.2⟩ Y) δ hδ1 X
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0),
        h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0)⟩
    · have eF1 : dSpace F₁ 0 X = deriv F₀ X := by
        unfold dSpace; rw [show F₁ 0 = F₀ from funext h₁.initial_F]
      have eF2 : dSpace F₂ 0 X = deriv F₀' X := by
        unfold dSpace; rw [show F₂ 0 = F₀' from funext h₂.initial_F]
      have eT1 : dSpace T₁ 0 X = deriv T₀ X := by
        unfold dSpace; rw [show T₁ 0 = T₀ from funext h₁.initial_T]
      have eT2 : dSpace T₂ 0 X = deriv T₀' X := by
        unfold dSpace; rw [show T₂ 0 = T₀' from funext h₂.initial_T]
      rw [eF1, eF2, eT1, eT2]
      exact ⟨(hδ1 X).2.2.1.trans (le_mul_of_one_le_left hδ0 hC₁),
        (hδ1 X).2.2.2.trans (le_mul_of_one_le_left hδ0 hC₁)⟩
  -- Individual first-derivative bounds on `[0, τ']` (including `s = 0`)
  have hWs : ∀ s d' : ℝ, 0 ≤ s → s ≤ τ' → min ν 1 ≤ d' → 2 * √s / √(π * d') ≤ W := by
    intro s d' hs0 hs hd'
    rw [hW]
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
    exact Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  have dbound : ∀ {F₀ T₀ : ℝ → ℝ} {τ₃ : ℝ} {F T : ℝ → ℝ → ℝ},
      IsClassicalSolution ν g F₀ T₀ τ₃ F T → τ' < τ₃ →
      C1Data A B F₀ (deriv F₀) → C1Data A B T₀ (deriv T₀) →
      (∀ s ∈ Icc 0 τ', ∀ X, |F s X| ≤ M ∧ |T s X| ≤ M) →
      ∀ s ∈ Icc 0 τ', ∀ X, |dSpace F s X| ≤ D ∧ |dSpace T s X| ≤ D := by
    intro F₀ T₀ τ₃ F T hs hτ₃ hFd hTd hMs s hsI X
    rcases hsI.1.lt_or_eq with hs0 | rfl
    · have hsτ₃ : s < τ₃ := lt_of_le_of_lt hsI.2 hτ₃
      obtain ⟨Ma, Mfa, Ha⟩ := hs.duhamelHyp_F0 hν hgc hs0 hsτ₃
      obtain ⟨Mb, Mfb, Hb⟩ := hs.duhamelHyp_T0 hgc hs0 hsτ₃
      have hsrc : ∀ s' ∈ Icc 0 s, ∀ y, |F s' y * g (T s' y)| ≤ M * G := by
        intro s' hs' y
        obtain ⟨m1, m2⟩ := hMs s' ⟨hs'.1, hs'.2.trans hsI.2⟩ y
        rw [abs_mul]
        exact mul_le_mul m1 (hG _ m2) (abs_nonneg _) (le_trans (abs_nonneg _) m1)
      have HsF : SourceHyp s (M * G) (fun s' y => -(F s' y * g (T s' y))) :=
        ⟨(hs.react_cont hgc hsτ₃).neg, fun s' hs' y => by rw [abs_neg]; exact hsrc s' hs' y⟩
      have HsT : SourceHyp s (M * G) (fun s' y => F s' y * g (T s' y)) :=
        ⟨hs.react_cont hgc hsτ₃, hsrc⟩
      have hF0e : F 0 = F₀ := funext hs.initial_F
      have hT0e : T 0 = T₀ := funext hs.initial_T
      have bF := Ha.abs_dSpace_le HsF (hF0e ▸ hFd) hs0 le_rfl X
      have bT := Hb.abs_dSpace_le HsT (hT0e ▸ hTd) hs0 le_rfl X
      have hMG : M * G ≤ |M| * G := mul_le_mul_of_nonneg_right (le_abs_self M) hG0
      have w1 := hWs s ν hs0.le hsI.2 (min_le_left _ _)
      have w2 := hWs s 1 hs0.le hsI.2 (min_le_right _ _)
      have hMG0 : 0 ≤ |M| * G := by positivity
      constructor
      · calc |dSpace F s X| ≤ B + M * G * (2 * √s / √(π * ν)) := bF
          _ ≤ |B| + |M| * G * W := add_le_add (le_abs_self B)
              (le_trans (mul_le_mul_of_nonneg_right hMG (by positivity))
                (mul_le_mul_of_nonneg_left w1 hMG0))
      · calc |dSpace T s X| ≤ B + M * G * (2 * √s / √(π * 1)) := bT
          _ ≤ |B| + |M| * G * W := add_le_add (le_abs_self B)
              (le_trans (mul_le_mul_of_nonneg_right hMG (by positivity))
                (mul_le_mul_of_nonneg_left w2 hMG0))
    · have eF : dSpace F 0 X = deriv F₀ X := by
        unfold dSpace; rw [show F 0 = F₀ from funext hs.initial_F]
      have eT : dSpace T 0 X = deriv T₀ X := by
        unfold dSpace; rw [show T 0 = T₀ from funext hs.initial_T]
      rw [eF, eT]
      have hMGW : 0 ≤ |M| * G * W := by positivity
      exact ⟨(hFd.bdd' X).trans ((le_abs_self B).trans (by linarith)),
        (hTd.bdd' X).trans ((le_abs_self B).trans (by linarith))⟩
  have db₁ := dbound h₁ hτ1 hCF1 hCT1 (fun s hs X => ⟨(hM s hs X).1, (hM s hs X).2.1⟩)
  have db₂ := dbound h₂ hτ2 hCF2 hCT2 (fun s hs X => ⟨(hM s hs X).2.2.1, (hM s hs X).2.2.2⟩)
  -- `reactX` difference bound on ALL of `[0, τ'] × ℝ`
  have hreactX : ∀ s ∈ Icc 0 τ', ∀ Y, |reactX g F₁ T₁ s Y - reactX g F₂ T₂ s Y| ≤ K₂ * δ := by
    intro s hs Y
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs Y
    obtain ⟨v1, v2⟩ := hval s hs Y
    obtain ⟨w1, w2⟩ := hder s hs Y
    have hb := react_deriv_diff (hG _ m2) (hLg _ _ m2 m4) (hG' _ m2) (hG' _ m4)
      (hLg' _ _ m2 m4) (le_trans m3 (le_abs_self M)) (db₂ s hs Y).1 (db₁ s hs Y).2
      v1 v2 w1 w2 hLg0 hLg'0
    unfold reactX
    calc _ ≤ _ := hb
      _ = K₂ * δ := by rw [hK₂]; ring
  -- Express `dSpace2` via `freeEvol d (iteratedDeriv 2 u₀) ± duhOpX d (reactX g F T)` on `[0, τ']`
  have hd2_rep : ∀ {F₀ T₀ : ℝ → ℝ} {τ₃ : ℝ} {F T : ℝ → ℝ → ℝ},
      IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
      IsClassicalSolution ν g F₀ T₀ τ₃ F T → τ' < τ₃ →
      (∃ M', SourceHyp τ' M' (reactX g F T)) ∧
      ∀ s ∈ Icc 0 τ', ∀ X,
        dSpace2 F s X = freeEvol ν (iteratedDeriv 2 F₀) s X - duhOpX ν (reactX g F T) s X ∧
        dSpace2 T s X = freeEvol 1 (iteratedDeriv 2 T₀) s X + duhOpX 1 (reactX g F T) s X := by
    intro F₀ T₀ τ₃ F T hFa hTa hs hτ₃
    obtain ⟨hF2, hT2, hduh⟩ := classical_spaceCk_and_duhamel hs hν hg hFa hTa hτ'0 hτ₃ 2
    set r : ℝ → ℝ → ℝ := fun s y => F s y * g (T s y)
    have hr2 : SpaceCk τ' 2 r := hF2.mul (hT2.comp_smooth hg)
    have hr1_eq : ∀ s ∈ Icc 0 τ', ∀ y, iteratedDeriv 1 (r s) y = reactX g F T s y := by
      intro s hsI y
      rw [iteratedDeriv_one]
      have hFd := hF2.2 0 (by omega) s hsI y
      have hTd := hT2.2 0 (by omega) s hsI y
      change HasDerivAt (fun z => iteratedDeriv 0 (F s) z) (iteratedDeriv 1 (F s) y) y at hFd
      change HasDerivAt (fun z => iteratedDeriv 0 (T s) z) (iteratedDeriv 1 (T s) y) y at hTd
      simp only [iteratedDeriv_zero, iteratedDeriv_one] at hFd hTd
      have hgd := ((hg.differentiable (by simp)) (T s y)).hasDerivAt
      have hm := (hFd.fun_mul (hgd.comp y hTd)).deriv
      simpa [r, reactX, dSpace] using hm
    obtain ⟨Mr1, hMr1⟩ := hr2.bdd_deriv (by omega : 1 ≤ 2)
    obtain ⟨Mr2, hMr2⟩ := hr2.bdd_deriv le_rfl
    have hSr1 : SourceHyp τ' Mr1 (fun s y => iteratedDeriv 1 (r s) y) :=
      ⟨hr2.cont_deriv (by omega), hMr1⟩
    have hSr2 : SourceHyp τ' Mr2 (fun s y => iteratedDeriv 2 (r s) y) :=
      ⟨hr2.cont_deriv le_rfl, hMr2⟩
    have hC1 : SourceC1 τ' (fun s y => iteratedDeriv 1 (r s) y)
        (fun s y => iteratedDeriv 2 (r s) y) :=
      ⟨fun s hsI y => hr2.2 1 (by omega) s hsI y⟩
    have hSrx : SourceHyp τ' Mr1 (reactX g F T) :=
      ⟨hSr1.cont.congr fun p hp => (hr1_eq p.1 hp.1 p.2).symm,
        fun s hsI y => by rw [← hr1_eq s hsI y]; exact hMr1 s hsI y⟩
    refine ⟨⟨Mr1, hSrx⟩, fun s hsI X => ?_⟩
    have hd2_F : dSpace2 F s X = iteratedDeriv 2 (F s) X := by
      simp [dSpace2, iteratedDeriv_succ]
    have hd2_T : dSpace2 T s X = iteratedDeriv 2 (T s) X := by
      simp [dSpace2, iteratedDeriv_succ]
    have hcongr_duh : ∀ d : ℝ, duhOpX d (fun s' y => iteratedDeriv 1 (r s') y) s X =
        duhOpX d (reactX g F T) s X := by
      intro d
      unfold duhOpX
      refine intervalIntegral.integral_congr fun s' hs' => ?_
      rw [uIcc_of_le hsI.1] at hs'
      have hs'I : s' ∈ Icc 0 τ' := ⟨hs'.1, hs'.2.trans hsI.2⟩
      dsimp only
      have heqfn : (fun y => iteratedDeriv 1 (r s') y) = reactX g F T s' :=
        funext (hr1_eq s' hs'I)
      rw [heqfn]
    rw [hd2_F, hd2_T, (hduh 2 le_rfl s hsI X).1, (hduh 2 le_rfl s hsI X).2,
      ← duhOpX_eq_duhOp_deriv hν hSr1 hSr2 hC1 hsI.1 hsI.2 X,
      ← duhOpX_eq_duhOp_deriv one_pos hSr1 hSr2 hC1 hsI.1 hsI.2 X,
      hcongr_duh ν, hcongr_duh 1]
    exact ⟨rfl, rfl⟩
  obtain ⟨⟨Mr1, hSr1⟩, hrep1⟩ := hd2_rep hF₀ hT₀ h₁ hτ1
  obtain ⟨⟨Mr2, hSr2⟩, hrep2⟩ := hd2_rep hF₀' hT₀' h₂ hτ2
  have hSdiff : SourceHyp τ' (K₂ * δ) (fun s y => reactX g F₁ T₁ s y - reactX g F₂ T₂ s y) :=
    ⟨hSr1.cont.sub hSr2.cont, hreactX⟩
  obtain ⟨MF2a, MF2a', hCF2a⟩ := admissible_c1Data_iter hF₀ 2
  obtain ⟨MF2b, MF2b', hCF2b⟩ := admissible_c1Data_iter hF₀' 2
  obtain ⟨MT2a, MT2a', hCT2a⟩ := admissible_c1Data_iter hT₀ 2
  obtain ⟨MT2b, MT2b', hCT2b⟩ := admissible_c1Data_iter hT₀' 2
  have hCB_Fdiff : CBData δ (fun y => iteratedDeriv 2 F₀ y - iteratedDeriv 2 F₀' y) :=
    ⟨hCF2a.cont.sub hCF2b.cont, fun y => (hδ 2 le_rfl y).1⟩
  have hCB_Tdiff : CBData δ (fun y => iteratedDeriv 2 T₀ y - iteratedDeriv 2 T₀' y) :=
    ⟨hCT2a.cont.sub hCT2b.cont, fun y => (hδ 2 le_rfl y).2⟩
  intro s hs X
  refine ⟨(hder s hs X).1, (hder s hs X).2, ?_, ?_⟩
  · rw [(hrep1 s hs X).1, (hrep2 s hs X).1]
    have e : freeEvol ν (iteratedDeriv 2 F₀) s X - duhOpX ν (reactX g F₁ T₁) s X -
        (freeEvol ν (iteratedDeriv 2 F₀') s X - duhOpX ν (reactX g F₂ T₂) s X) =
        (freeEvol ν (iteratedDeriv 2 F₀) s X - freeEvol ν (iteratedDeriv 2 F₀') s X) -
        (duhOpX ν (reactX g F₁ T₁) s X - duhOpX ν (reactX g F₂ T₂) s X) := by ring
    rw [e, freeEvol_sub hν hCF2a.toCB hCF2b.toCB, duhOpX_sub hν hSr1 hSr2 hs.1 hs.2 X]
    have h1 := abs_freeEvol_le_cb hν.le hCB_Fdiff s X
    have h2 := abs_duhOpX_le hν hSdiff hs.1 hs.2 X
    have hw := hWs s ν hs.1 hs.2 (min_le_left _ _)
    calc |freeEvol ν (fun y => iteratedDeriv 2 F₀ y - iteratedDeriv 2 F₀' y) s X -
          duhOpX ν (fun s' y => reactX g F₁ T₁ s' y - reactX g F₂ T₂ s' y) s X|
        ≤ |freeEvol ν (fun y => iteratedDeriv 2 F₀ y - iteratedDeriv 2 F₀' y) s X| +
          |duhOpX ν (fun s' y => reactX g F₁ T₁ s' y - reactX g F₂ T₂ s' y) s X| := abs_sub _ _
      _ ≤ δ + K₂ * δ * (2 * √s / √(π * ν)) := add_le_add h1 h2
      _ ≤ δ + K₂ * δ * W := by
        linarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ K₂ * δ)]
      _ = (1 + K₂ * W) * δ := by ring
  · rw [(hrep1 s hs X).2, (hrep2 s hs X).2]
    have e : freeEvol 1 (iteratedDeriv 2 T₀) s X + duhOpX 1 (reactX g F₁ T₁) s X -
        (freeEvol 1 (iteratedDeriv 2 T₀') s X + duhOpX 1 (reactX g F₂ T₂) s X) =
        (freeEvol 1 (iteratedDeriv 2 T₀) s X - freeEvol 1 (iteratedDeriv 2 T₀') s X) +
        (duhOpX 1 (reactX g F₁ T₁) s X - duhOpX 1 (reactX g F₂ T₂) s X) := by ring
    rw [e, freeEvol_sub one_pos hCT2a.toCB hCT2b.toCB, duhOpX_sub one_pos hSr1 hSr2 hs.1 hs.2 X]
    have h1 := abs_freeEvol_le_cb zero_le_one hCB_Tdiff s X
    have h2 := abs_duhOpX_le one_pos hSdiff hs.1 hs.2 X
    have hw := hWs s 1 hs.1 hs.2 (min_le_right _ _)
    calc |freeEvol 1 (fun y => iteratedDeriv 2 T₀ y - iteratedDeriv 2 T₀' y) s X +
          duhOpX 1 (fun s' y => reactX g F₁ T₁ s' y - reactX g F₂ T₂ s' y) s X|
        ≤ |freeEvol 1 (fun y => iteratedDeriv 2 T₀ y - iteratedDeriv 2 T₀' y) s X| +
          |duhOpX 1 (fun s' y => reactX g F₁ T₁ s' y - reactX g F₂ T₂ s' y) s X| := abs_add_le _ _
      _ ≤ δ + K₂ * δ * (2 * √s / √(π * 1)) := add_le_add h1 h2
      _ ≤ δ + K₂ * δ * W := by
        linarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ K₂ * δ)]
      _ = (1 + K₂ * W) * δ := by ring

/-- Joint continuity on `domTXθ` from uniform-in-`X` continuity in `(τ, θ)` and `X`-continuity
at fixed `(θ0, τ0)`. -/
lemma continuousOn_domTXθ_of_unif {τmax : (Fin 4 → ℝ) → EReal}
    {U : (Fin 4 → ℝ) → ℝ → ℝ → ℝ}
    (hunif : ∀ θ0 ∈ cube 4, ∀ τ0 : ℝ, 0 ≤ τ0 → (τ0 : EReal) < τmax θ0 → ∀ ε > 0,
      ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
        ∀ τ : ℝ, 0 ≤ τ → |τ - τ0| < δ → ∀ X : ℝ, |U θ τ X - U θ0 τ0 X| < ε)
    (hcontX : ∀ θ0 ∈ cube 4, ∀ τ0 : ℝ, 0 ≤ τ0 → (τ0 : EReal) < τmax θ0 →
      Continuous (U θ0 τ0)) :
    ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => U p.2.2 p.1 p.2.1)
      {p | p.2.2 ∈ cube 4 ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2} := by
  rintro ⟨τ0, X0, θ0⟩ ⟨hθ0, hτ0, hτlt⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hunif θ0 hθ0 τ0 hτ0 hτlt (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp
    ((hcontX θ0 hθ0 τ0 hτ0 hτlt).continuousAt (x := X0)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨τ, X, θ⟩ ⟨hθ, hτ, _⟩ hdist => ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  have hτd : |τ - τ0| < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hXd : dist X X0 < δ₂ := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
      (lt_of_lt_of_le hdist (min_le_right _ _))
  have hθd : ∀ i, |θ i - θ0 i| < δ₁ := fun i => by
    have h1 : dist θ θ0 < δ₁ :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
        (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 : dist (θ i) (θ0 i) ≤ dist θ θ0 := dist_le_pi_dist θ θ0 i
    rw [Real.dist_eq] at h2
    exact lt_of_le_of_lt h2 h1
  have h1 := hδ₁_spec θ hθ hθd τ hτ hτd X
  have h2 := hδ₂_spec hXd
  rw [Real.dist_eq] at h2 ⊢
  calc |U θ τ X - U θ0 τ0 X0|
      ≤ |U θ τ X - U θ0 τ0 X| + |U θ0 τ0 X - U θ0 τ0 X0| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### 7. Main theorem: `rc9_physical_proved'` (#70) -/

set_option maxHeartbeats 2000000 in
/-- **Full proof of Lemma `rc9:physical` (`rc9_physical_statement'`, #70, paper line 30085)**,
unconditional (zero cross-track hypotheses, standard axioms only). -/
theorem rc9_physical_proved' : rc9_physical_statement' := by
  intro ν ρ hν _hρ
  have hg : ContDiff ℝ ∞ (expPow ρ) := contDiff_expPow ρ
  have hg1 : ContDiff ℝ 1 (expPow ρ) := hg.of_le (by simp)
  have hgc := hg.continuous
  refine ⟨fun F₀ T₀ hF₀ hT₀ => ?_, fun F₀ T₀ hadm hcont => ?_⟩
  · obtain ⟨τmax, F, T, -, hfull⟩ := exists_fullPhysicalSol (ρ := ρ) hν hF₀ hT₀
    exact ⟨τmax, F, T, hfull⟩
  · -- Choose `(τmax θ, F θ, T θ)` for each `θ`
    have hch : ∀ θ : Fin 4 → ℝ, ∃ p : EReal × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ),
        θ ∈ cube 4 →
          IsMaxSol ν (expPow ρ) (F₀ θ) (T₀ θ) p.1 p.2.1 p.2.2 ∧
          IsFullPhysicalSol ν ρ (F₀ θ) (T₀ θ) p.1 p.2.1 p.2.2 := by
      intro θ
      by_cases hθ : θ ∈ cube 4
      · obtain ⟨τs, F, T, hm, hf⟩ := exists_fullPhysicalSol (ρ := ρ) hν (hadm θ hθ).1 (hadm θ hθ).2
        exact ⟨(τs, F, T), fun _ => ⟨hm, hf⟩⟩
      · exact ⟨(0, fun _ _ => 0, fun _ _ => 0), fun h => absurd h hθ⟩
    choose sol hsol_spec using hch
    set τmax : (Fin 4 → ℝ) → EReal := fun θ => (sol θ).1
    set F : (Fin 4 → ℝ) → ℝ → ℝ → ℝ := fun θ => (sol θ).2.1
    set T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ := fun θ => (sol θ).2.2
    have hmax : ∀ θ ∈ cube 4, IsMaxSol ν (expPow ρ) (F₀ θ) (T₀ θ) (τmax θ) (F θ) (T θ) :=
      fun θ hθ => (hsol_spec θ hθ).1
    have hfull : ∀ θ ∈ cube 4, IsFullPhysicalSol ν ρ (F₀ θ) (T₀ θ) (τmax θ) (F θ) (T θ) :=
      fun θ hθ => (hsol_spec θ hθ).2
    -- Prove openness + uniform-in-`X` continuity in `(τ, θ)` of all 8 functions
    have hunif : ∀ θ0 ∈ cube 4, ∀ τ0 : ℝ, 0 ≤ τ0 → (τ0 : EReal) < τmax θ0 → ∀ ε > 0,
        ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
          ∀ τ : ℝ, 0 ≤ τ → |τ - τ0| < δ →
            (τ : EReal) < τmax θ ∧
            ∀ X : ℝ,
              |F θ τ X - F θ0 τ0 X| < ε ∧ |T θ τ X - T θ0 τ0 X| < ε ∧
              |dSpace (F θ) τ X - dSpace (F θ0) τ0 X| < ε ∧
              |dSpace (T θ) τ X - dSpace (T θ0) τ0 X| < ε ∧
              |dSpace2 (F θ) τ X - dSpace2 (F θ0) τ0 X| < ε ∧
              |dSpace2 (T θ) τ X - dSpace2 (T θ0) τ0 X| < ε ∧
              |dTimeOn (F θ) τ X - dTimeOn (F θ0) τ0 X| < ε ∧
              |dTimeOn (T θ) τ X - dTimeOn (T θ0) τ0 X| < ε := by
      intro θ0 hθ0 τ0 hτ0 hτ0lt ε hε
      -- Choose `τ'` and `τ₂` with `τ0 < τ' < τ₂ < τmax θ0`
      obtain ⟨τ', hτ0_lt, hτ'_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hτ0lt
      have hτ0_lt' : τ0 < τ' := EReal.coe_lt_coe_iff.mp hτ0_lt
      have hτ'0 : 0 ≤ τ' := by linarith
      obtain ⟨τ₂, hτ'_lt2_e, hτ₂_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hτ'_lt
      have hτ'_lt2 : τ' < τ₂ := EReal.coe_lt_coe_iff.mp hτ'_lt2_e
      have hτ₂0 : 0 < τ₂ := by linarith
      have hsol₀ : IsClassicalSolution ν (expPow ρ) (F₀ θ0) (T₀ θ0) τ₂ (F θ0) (T θ0) :=
        (hmax θ0 hθ0).sol τ₂ hτ₂0 hτ₂_lt.le
      -- Uniform-in-`X` time Lipschitz constants for all 8 functions at `θ0` on `[0, τ']`
      have hjb0 := classical_jointBdd hsol₀ hν hg (hadm θ0 hθ0).1 (hadm θ0 hθ0).2 1 0
      have hjb1 := classical_jointBdd hsol₀ hν hg (hadm θ0 hθ0).1 (hadm θ0 hθ0).2 1 1
      have hjb2 := classical_jointBdd hsol₀ hν hg (hadm θ0 hθ0).1 (hadm θ0 hθ0).2 1 2
      have hjbF0 : JointBdd τ₂ 1 (fun p : ℝ × ℝ => F θ0 p.1 p.2) :=
        hjb0.1.congr fun p _ => by simp [Function.uncurry, iteratedDeriv_zero]
      have hjbT0 : JointBdd τ₂ 1 (fun p : ℝ × ℝ => T θ0 p.1 p.2) :=
        hjb0.2.congr fun p _ => by simp [Function.uncurry, iteratedDeriv_zero]
      have hjbF1 : JointBdd τ₂ 1 (fun p : ℝ × ℝ => dSpace (F θ0) p.1 p.2) :=
        hjb1.1.congr fun p _ => by simp [Function.uncurry, dSpace, iteratedDeriv_one]
      have hjbT1 : JointBdd τ₂ 1 (fun p : ℝ × ℝ => dSpace (T θ0) p.1 p.2) :=
        hjb1.2.congr fun p _ => by simp [Function.uncurry, dSpace, iteratedDeriv_one]
      have hjbF2 : JointBdd τ₂ 1 (fun p : ℝ × ℝ => dSpace2 (F θ0) p.1 p.2) :=
        hjb2.1.congr fun p _ => by simp [Function.uncurry, dSpace2, iteratedDeriv_succ]
      have hjbT2 : JointBdd τ₂ 1 (fun p : ℝ × ℝ => dSpace2 (T θ0) p.1 p.2) :=
        hjb2.2.congr fun p _ => by simp [Function.uncurry, dSpace2, iteratedDeriv_succ]
      have hjb_r : JointBdd τ₂ 1 (fun p : ℝ × ℝ => F θ0 p.1 p.2 * expPow ρ (T θ0 p.1 p.2)) :=
        hjbF0.mul hτ₂0 (hjbT0.comp_smooth hτ₂0 hg)
      have hjb_dFt : JointBdd τ₂ 1 (fun p : ℝ × ℝ => dTimeOn (F θ0) p.1 p.2) :=
        ((hjbF2.const_mul hτ₂0 ν).sub hτ₂0 hjb_r).congr fun p hp =>
          ((hfull θ0 hθ0).2.2.2.2.2.2.1 p.1 hp.1.1
            (lt_trans (EReal.coe_lt_coe_iff.mpr hp.1.2) hτ₂_lt) p.2).1
      have hjb_dTt : JointBdd τ₂ 1 (fun p : ℝ × ℝ => dTimeOn (T θ0) p.1 p.2) :=
        (hjbT2.add hτ₂0 hjb_r).congr fun p hp =>
          ((hfull θ0 hθ0).2.2.2.2.2.2.1 p.1 hp.1.1
            (lt_trans (EReal.coe_lt_coe_iff.mpr hp.1.2) hτ₂_lt) p.2).2
      obtain ⟨LF0, hLF0, hLF0_lip⟩ := hjbF0.lipschitz_time hτ₂0 hτ'0 hτ'_lt2
      obtain ⟨LT0, hLT0, hLT0_lip⟩ := hjbT0.lipschitz_time hτ₂0 hτ'0 hτ'_lt2
      obtain ⟨LF1, hLF1, hLF1_lip⟩ := hjbF1.lipschitz_time hτ₂0 hτ'0 hτ'_lt2
      obtain ⟨LT1, hLT1, hLT1_lip⟩ := hjbT1.lipschitz_time hτ₂0 hτ'0 hτ'_lt2
      obtain ⟨LF2, hLF2, hLF2_lip⟩ := hjbF2.lipschitz_time hτ₂0 hτ'0 hτ'_lt2
      obtain ⟨LT2, hLT2, hLT2_lip⟩ := hjbT2.lipschitz_time hτ₂0 hτ'0 hτ'_lt2
      obtain ⟨LFt, hLFt, hLFt_lip⟩ := hjb_dFt.lipschitz_time hτ₂0 hτ'0 hτ'_lt2
      obtain ⟨LTt, hLTt, hLTt_lip⟩ := hjb_dTt.lipschitz_time hτ₂0 hτ'0 hτ'_lt2
      set Lmax := max (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt)) + 1
      have hLmax : 0 < Lmax := by
        have : 0 ≤ max (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt)) :=
          le_trans hLF0 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        linarith
      -- Bounds for `θ0` and stability constants on `[0, τ']`
      obtain ⟨M₁, hM₁⟩ := hsol₀.bounded τ' ⟨hτ'0, hτ'_lt2⟩
      have hM₁0 : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0 ⟨le_rfl, hτ'0⟩ 0).1
      obtain ⟨BF0, hBF0, hBF0_b⟩ := admissible_exists_bound (hadm θ0 hθ0).1 1
      obtain ⟨BT0, hBT0, hBT0_b⟩ := admissible_exists_bound (hadm θ0 hθ0).2 1
      set B := max BF0 BT0 + 1
      obtain ⟨δ₀, hδ₀, C₀, hC₀, hlsc⟩ := (hmax θ0 hθ0).lsc hν hg1 hτ'0 hτ'_lt
      obtain ⟨C₁, C₂, hC₁, hC₂, hstab2⟩ := stability_dSpace2_from_zero hν hg (M₁ + 1) B τ' hτ'0
      obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc (M₁ + 1)
      obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg1 (M₁ + 1)
      set Ktot := C₀ + C₁ + C₂ + ν * C₂ + G * C₀ + (M₁ + 1) * Lg * C₀ + 1
      have hKtot : 0 < Ktot := by positivity
      -- Choose data tolerance `η > 0` and parameter/time tolerance `δ > 0`
      set η := min (min (δ₀ / 2) 1) (min (1 / (2 * C₀)) (ε / (2 * Ktot)))
      have hη : 0 < η := lt_min (lt_min (by positivity) one_pos)
        (lt_min (by positivity) (by positivity))
      obtain ⟨δθ, hδθ, hδθ_spec⟩ := hcont θ0 hθ0 η hη
      set δ := min δθ (min (τ' - τ0) (ε / (2 * Lmax)))
      have hδ : 0 < δ := lt_min hδθ (lt_min (by linarith) (by positivity))
      refine ⟨δ, hδ, fun θ hθ hθd τ hτ hτd => ?_⟩
      have hτle : τ ≤ τ' := by
        have h1 : |τ - τ0| < τ' - τ0 := lt_of_lt_of_le hτd ((min_le_right _ _).trans (min_le_left _ _))
        linarith [(abs_lt.mp h1).2]
      have hτIcc : τ ∈ Icc 0 τ' := ⟨hτ, hτle⟩
      have hτ0Icc : τ0 ∈ Icc 0 τ' := ⟨hτ0, hτ0_lt'.le⟩
      have hθ_data : ∀ k ≤ 4, ∀ X,
          |iteratedDeriv k (F₀ θ) X - iteratedDeriv k (F₀ θ0) X| < η ∧
          |iteratedDeriv k (T₀ θ) X - iteratedDeriv k (T₀ θ0) X| < η :=
        hδθ_spec θ hθ fun i => lt_of_lt_of_le (hθd i) (min_le_left _ _)
      have hη_lt_δ0 : η < δ₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
      obtain ⟨hτ'θ, hclose⟩ := hlsc (F₀ θ) (T₀ θ) (τmax θ) (F θ) (T θ) (hmax θ hθ) η hη_lt_δ0
        (fun X => by
          have d0 := hθ_data 0 (by norm_num) X
          simp only [iteratedDeriv_zero] at d0
          exact ⟨d0.1.le, d0.2.le⟩)
      have hτ_lt_θ : (τ : EReal) < τmax θ := lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hτle) hτ'θ
      refine ⟨hτ_lt_θ, fun X => ?_⟩
      obtain ⟨τ₃, hτ'lt3, hsolθ⟩ := (hmax θ hθ).exists_gt hτ'0 hτ'θ
      have hC₀η : C₀ * η ≤ 1 / 2 := by
        have h1 : η ≤ 1 / (2 * C₀) := (min_le_right _ _).trans (min_le_left _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 hC₀.le
        rwa [show C₀ * (1 / (2 * C₀)) = 1 / 2 by field_simp] at h2
      have hKη : Ktot * η ≤ ε / 2 := by
        have h1 : η ≤ ε / (2 * Ktot) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 hKtot.le
        rwa [show Ktot * (ε / (2 * Ktot)) = ε / 2 by field_simp] at h2
      have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have hMbd : ∀ s ∈ Icc 0 τ', ∀ Y,
          |F θ s Y| ≤ M₁ + 1 ∧ |T θ s Y| ≤ M₁ + 1 ∧
          |F θ0 s Y| ≤ M₁ + 1 ∧ |T θ0 s Y| ≤ M₁ + 1 := by
        intro s hs Y
        obtain ⟨c1, c2⟩ := hclose s hs Y
        obtain ⟨b1, b2⟩ := hM₁ s hs Y
        have e1 := abs_sub_abs_le_abs_sub (F θ s Y) (F θ0 s Y)
        have e2 := abs_sub_abs_le_abs_sub (T θ s Y) (T θ0 s Y)
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hBbd : ∀ Y, |deriv (F₀ θ) Y| ≤ B ∧ |deriv (T₀ θ) Y| ≤ B ∧
          |deriv (F₀ θ0) Y| ≤ B ∧ |deriv (T₀ θ0) Y| ≤ B := by
        intro Y
        have d1 := hθ_data 1 (by norm_num) Y
        simp only [iteratedDeriv_one] at d1
        have bF := hBF0_b Y; have bT := hBT0_b Y
        simp only [iteratedDeriv_one] at bF bT
        have eF := abs_sub_abs_le_abs_sub (deriv (F₀ θ) Y) (deriv (F₀ θ0) Y)
        have eT := abs_sub_abs_le_abs_sub (deriv (T₀ θ) Y) (deriv (T₀ θ0) Y)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [le_max_left BF0 BT0, le_max_right BF0 BT0]
      obtain ⟨dF1, dT1, dF2, dT2⟩ := hstab2 (F₀ θ) (T₀ θ) (F₀ θ0) (T₀ θ0) τ₃ τ₂
        (F θ) (T θ) (F θ0) (T θ0) (hadm θ hθ).1 (hadm θ hθ).2 (hadm θ0 hθ0).1 (hadm θ0 hθ0).2
        hsolθ hsol₀ hτ'lt3 hτ'_lt2 hBbd hMbd η
        (fun k hk Y => ⟨(hθ_data k (by omega) Y).1.le, (hθ_data k (by omega) Y).2.le⟩) τ hτIcc X
      obtain ⟨cF, cT⟩ := hclose τ hτIcc X
      obtain ⟨m1, m2, m3, m4⟩ := hMbd τ hτIcc X
      -- Reaction difference at `(τ, X)`
      have hr : |F θ τ X * expPow ρ (T θ τ X) - F θ0 τ X * expPow ρ (T θ0 τ X)| ≤
          (G * C₀ + (M₁ + 1) * Lg * C₀) * η := by
        have e : F θ τ X * expPow ρ (T θ τ X) - F θ0 τ X * expPow ρ (T θ0 τ X) =
            (F θ τ X - F θ0 τ X) * expPow ρ (T θ τ X) +
            F θ0 τ X * (expPow ρ (T θ τ X) - expPow ρ (T θ0 τ X)) := by ring
        rw [e]
        have k1 : |(F θ τ X - F θ0 τ X) * expPow ρ (T θ τ X)| ≤ C₀ * η * G := by
          rw [abs_mul]; exact mul_le_mul cF (hG _ m2) (abs_nonneg _) (by positivity)
        have k2 : |F θ0 τ X * (expPow ρ (T θ τ X) - expPow ρ (T θ0 τ X))| ≤
            (M₁ + 1) * (Lg * (C₀ * η)) := by
          rw [abs_mul]
          exact mul_le_mul m3 (le_trans (hLg _ _ m2 m4) (mul_le_mul_of_nonneg_left cT hLg0))
            (abs_nonneg _) (by positivity)
        calc _ ≤ |(F θ τ X - F θ0 τ X) * expPow ρ (T θ τ X)| +
              |F θ0 τ X * (expPow ρ (T θ τ X) - expPow ρ (T θ0 τ X))| := abs_add_le _ _
          _ ≤ C₀ * η * G + (M₁ + 1) * (Lg * (C₀ * η)) := add_le_add k1 k2
          _ = (G * C₀ + (M₁ + 1) * Lg * C₀) * η := by ring
      -- `dTimeOn` difference at `(τ, X)` from the PDE on `[0, τmax)`
      have hpdeθ := (hfull θ hθ).2.2.2.2.2.2.1 τ hτ hτ_lt_θ X
      have hpde0 := (hfull θ0 hθ0).2.2.2.2.2.2.1 τ hτ
        (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hτle) hτ'_lt) X
      have dFt : |dTimeOn (F θ) τ X - dTimeOn (F θ0) τ X| ≤
          (ν * C₂ + G * C₀ + (M₁ + 1) * Lg * C₀) * η := by
        rw [hpdeθ.1, hpde0.1]
        have e : ν * dSpace2 (F θ) τ X - F θ τ X * expPow ρ (T θ τ X) -
            (ν * dSpace2 (F θ0) τ X - F θ0 τ X * expPow ρ (T θ0 τ X)) =
            ν * (dSpace2 (F θ) τ X - dSpace2 (F θ0) τ X) -
            (F θ τ X * expPow ρ (T θ τ X) - F θ0 τ X * expPow ρ (T θ0 τ X)) := by ring
        rw [e]
        calc _ ≤ |ν * (dSpace2 (F θ) τ X - dSpace2 (F θ0) τ X)| +
              |F θ τ X * expPow ρ (T θ τ X) - F θ0 τ X * expPow ρ (T θ0 τ X)| := abs_sub _ _
          _ ≤ ν * (C₂ * η) + (G * C₀ + (M₁ + 1) * Lg * C₀) * η := by
              rw [abs_mul, abs_of_pos hν]
              exact add_le_add (mul_le_mul_of_nonneg_left dF2 hν.le) hr
          _ = (ν * C₂ + G * C₀ + (M₁ + 1) * Lg * C₀) * η := by ring
      have dTt : |dTimeOn (T θ) τ X - dTimeOn (T θ0) τ X| ≤
          (C₂ + G * C₀ + (M₁ + 1) * Lg * C₀) * η := by
        rw [hpdeθ.2, hpde0.2]
        have e : dSpace2 (T θ) τ X + F θ τ X * expPow ρ (T θ τ X) -
            (dSpace2 (T θ0) τ X + F θ0 τ X * expPow ρ (T θ0 τ X)) =
            (dSpace2 (T θ) τ X - dSpace2 (T θ0) τ X) +
            (F θ τ X * expPow ρ (T θ τ X) - F θ0 τ X * expPow ρ (T θ0 τ X)) := by ring
        rw [e]
        calc _ ≤ |dSpace2 (T θ) τ X - dSpace2 (T θ0) τ X| +
              |F θ τ X * expPow ρ (T θ τ X) - F θ0 τ X * expPow ρ (T θ0 τ X)| := abs_add_le _ _
          _ ≤ C₂ * η + (G * C₀ + (M₁ + 1) * Lg * C₀) * η := add_le_add dT2 hr
          _ = (C₂ + G * C₀ + (M₁ + 1) * Lg * C₀) * η := by ring
      -- Time shift bound `< ε / 2`
      have hτ_time : Lmax * |τ - τ0| < ε / 2 := by
        have h1 : |τ - τ0| < ε / (2 * Lmax) :=
          lt_of_lt_of_le hτd ((min_le_right _ _).trans (min_le_right _ _))
        have h2 := mul_lt_mul_of_pos_left h1 hLmax
        rwa [show Lmax * (ε / (2 * Lmax)) = ε / 2 by field_simp] at h2
      have hL_le : LF0 ≤ Lmax ∧ LT0 ≤ Lmax ∧ LF1 ≤ Lmax ∧ LT1 ≤ Lmax ∧
          LF2 ≤ Lmax ∧ LT2 ≤ Lmax ∧ LFt ≤ Lmax ∧ LTt ≤ Lmax := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · linarith [le_max_left LF0 LT0, le_max_left (max LF0 LT0) (max LF1 LT1),
            le_max_left (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt))]
        · linarith [le_max_right LF0 LT0, le_max_left (max LF0 LT0) (max LF1 LT1),
            le_max_left (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt))]
        · linarith [le_max_left LF1 LT1, le_max_right (max LF0 LT0) (max LF1 LT1),
            le_max_left (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt))]
        · linarith [le_max_right LF1 LT1, le_max_right (max LF0 LT0) (max LF1 LT1),
            le_max_left (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt))]
        · linarith [le_max_left LF2 LT2, le_max_left (max LF2 LT2) (max LFt LTt),
            le_max_right (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt))]
        · linarith [le_max_right LF2 LT2, le_max_left (max LF2 LT2) (max LFt LTt),
            le_max_right (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt))]
        · linarith [le_max_left LFt LTt, le_max_right (max LF2 LT2) (max LFt LTt),
            le_max_right (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt))]
        · linarith [le_max_right LFt LTt, le_max_right (max LF2 LT2) (max LFt LTt),
            le_max_right (max (max LF0 LT0) (max LF1 LT1)) (max (max LF2 LT2) (max LFt LTt))]
      have hK_le : C₀ ≤ Ktot ∧ C₁ ≤ Ktot ∧ C₂ ≤ Ktot ∧
          ν * C₂ + G * C₀ + (M₁ + 1) * Lg * C₀ ≤ Ktot ∧
          C₂ + G * C₀ + (M₁ + 1) * Lg * C₀ ≤ Ktot := by
        have p1 : 0 ≤ ν * C₂ := by positivity
        have p2 : 0 ≤ G * C₀ := by positivity
        have p3 : 0 ≤ (M₁ + 1) * Lg * C₀ := by positivity
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      -- Triangle inequality for all 8 functions
      have htri : ∀ (a b c K' L' : ℝ), |a - b| ≤ K' * η → |b - c| ≤ L' * |τ - τ0| →
          K' ≤ Ktot → L' ≤ Lmax → |a - c| < ε := fun a b c K' L' h1 h2 hK' hL' => by
        have ha : K' * η ≤ Ktot * η := mul_le_mul_of_nonneg_right hK' hη.le
        have hb : L' * |τ - τ0| ≤ Lmax * |τ - τ0| := mul_le_mul_of_nonneg_right hL' (abs_nonneg _)
        have hc := abs_sub_le a b c
        linarith
      exact ⟨htri _ _ _ C₀ LF0 cF (hLF0_lip τ hτIcc τ0 hτ0Icc X) hK_le.1 hL_le.1,
        htri _ _ _ C₀ LT0 cT (hLT0_lip τ hτIcc τ0 hτ0Icc X) hK_le.1 hL_le.2.1,
        htri _ _ _ C₁ LF1 dF1 (hLF1_lip τ hτIcc τ0 hτ0Icc X) hK_le.2.1 hL_le.2.2.1,
        htri _ _ _ C₁ LT1 dT1 (hLT1_lip τ hτIcc τ0 hτ0Icc X) hK_le.2.1 hL_le.2.2.2.1,
        htri _ _ _ C₂ LF2 dF2 (hLF2_lip τ hτIcc τ0 hτ0Icc X) hK_le.2.2.1 hL_le.2.2.2.2.1,
        htri _ _ _ C₂ LT2 dT2 (hLT2_lip τ hτIcc τ0 hτ0Icc X) hK_le.2.2.1 hL_le.2.2.2.2.2.1,
        htri _ _ _ _ LFt dFt (hLFt_lip τ hτIcc τ0 hτ0Icc X) hK_le.2.2.2.1 hL_le.2.2.2.2.2.2.1,
        htri _ _ _ _ LTt dTt (hLTt_lip τ hτIcc τ0 hτ0Icc X) hK_le.2.2.2.2 hL_le.2.2.2.2.2.2.2⟩
    -- X-continuity at fixed `(θ0, τ0)` for all 8 functions
    have hcontX_all : ∀ θ0 ∈ cube 4, ∀ τ0 : ℝ, 0 ≤ τ0 → (τ0 : EReal) < τmax θ0 →
        Continuous (F θ0 τ0) ∧ Continuous (T θ0 τ0) ∧
        Continuous (dSpace (F θ0) τ0) ∧ Continuous (dSpace (T θ0) τ0) ∧
        Continuous (dSpace2 (F θ0) τ0) ∧ Continuous (dSpace2 (T θ0) τ0) ∧
        Continuous (dTimeOn (F θ0) τ0) ∧ Continuous (dTimeOn (T θ0) τ0) := by
      intro θ0 hθ0 τ0 hτ0 hτ0lt
      obtain ⟨τ₂, hτ0_lt2, hτ₂_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hτ0lt
      have hτ0_lt2' : τ0 < τ₂ := EReal.coe_lt_coe_iff.mp hτ0_lt2
      have hsol₀ := (hmax θ0 hθ0).sol τ₂ (by linarith) hτ₂_lt.le
      obtain ⟨hF2, hT2, -⟩ := classical_spaceCk_and_duhamel hsol₀ hν hg
        (hadm θ0 hθ0).1 (hadm θ0 hθ0).2 hτ0 hτ0_lt2' 2
      have sliceCont : ∀ {u : ℝ → ℝ → ℝ}, SpaceCk τ0 2 u → ∀ j ≤ 2,
          Continuous (fun X => iteratedDeriv j (u τ0) X) := fun hU j hj =>
        (hU.cont_deriv hj).comp_continuous (continuous_const.prodMk continuous_id)
          fun X => ⟨⟨hτ0, le_rfl⟩, mem_univ X⟩
      have cF0 : Continuous (F θ0 τ0) := by simpa [iteratedDeriv_zero] using sliceCont hF2 0 (by omega)
      have cT0 : Continuous (T θ0 τ0) := by simpa [iteratedDeriv_zero] using sliceCont hT2 0 (by omega)
      have cF1 : Continuous (dSpace (F θ0) τ0) := by
        change Continuous (fun X => deriv (F θ0 τ0) X)
        simpa [iteratedDeriv_one] using sliceCont hF2 1 (by omega)
      have cT1 : Continuous (dSpace (T θ0) τ0) := by
        change Continuous (fun X => deriv (T θ0 τ0) X)
        simpa [iteratedDeriv_one] using sliceCont hT2 1 (by omega)
      have cF2 : Continuous (dSpace2 (F θ0) τ0) := by
        change Continuous (fun X => deriv (deriv (F θ0 τ0)) X)
        simpa [iteratedDeriv_succ] using sliceCont hF2 2 le_rfl
      have cT2 : Continuous (dSpace2 (T θ0) τ0) := by
        change Continuous (fun X => deriv (deriv (T θ0 τ0)) X)
        simpa [iteratedDeriv_succ] using sliceCont hT2 2 le_rfl
      have cFt : Continuous (dTimeOn (F θ0) τ0) := by
        have heq : dTimeOn (F θ0) τ0 = fun X => ν * dSpace2 (F θ0) τ0 X -
            F θ0 τ0 X * expPow ρ (T θ0 τ0 X) :=
          funext fun X => ((hfull θ0 hθ0).2.2.2.2.2.2.1 τ0 hτ0 hτ0lt X).1
        rw [heq]; exact (continuous_const.mul cF2).sub (cF0.mul (hgc.comp cT0))
      have cTt : Continuous (dTimeOn (T θ0) τ0) := by
        have heq : dTimeOn (T θ0) τ0 = fun X => dSpace2 (T θ0) τ0 X +
            F θ0 τ0 X * expPow ρ (T θ0 τ0 X) :=
          funext fun X => ((hfull θ0 hθ0).2.2.2.2.2.2.1 τ0 hτ0 hτ0lt X).2
        rw [heq]; exact cT2.add (cF0.mul (hgc.comp cT0))
      exact ⟨cF0, cT0, cF1, cT1, cF2, cT2, cFt, cTt⟩
    refine ⟨τmax, F, T, hfull, hunif, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact continuousOn_domTXθ_of_unif (fun θ0 hθ0 τ0 hτ0 hlt ε hε =>
        let ⟨δ, hδ, hs⟩ := hunif θ0 hθ0 τ0 hτ0 hlt ε hε
        ⟨δ, hδ, fun θ hθ hθd τ hτ hτd X => ((hs θ hθ hθd τ hτ hτd).2 X).1⟩)
        (fun θ0 hθ0 τ0 hτ0 hlt => (hcontX_all θ0 hθ0 τ0 hτ0 hlt).1)
    · exact continuousOn_domTXθ_of_unif (fun θ0 hθ0 τ0 hτ0 hlt ε hε =>
        let ⟨δ, hδ, hs⟩ := hunif θ0 hθ0 τ0 hτ0 hlt ε hε
        ⟨δ, hδ, fun θ hθ hθd τ hτ hτd X => ((hs θ hθ hθd τ hτ hτd).2 X).2.1⟩)
        (fun θ0 hθ0 τ0 hτ0 hlt => (hcontX_all θ0 hθ0 τ0 hτ0 hlt).2.1)
    · exact continuousOn_domTXθ_of_unif (fun θ0 hθ0 τ0 hτ0 hlt ε hε =>
        let ⟨δ, hδ, hs⟩ := hunif θ0 hθ0 τ0 hτ0 hlt ε hε
        ⟨δ, hδ, fun θ hθ hθd τ hτ hτd X => ((hs θ hθ hθd τ hτ hτd).2 X).2.2.1⟩)
        (fun θ0 hθ0 τ0 hτ0 hlt => (hcontX_all θ0 hθ0 τ0 hτ0 hlt).2.2.1)
    · exact continuousOn_domTXθ_of_unif (fun θ0 hθ0 τ0 hτ0 hlt ε hε =>
        let ⟨δ, hδ, hs⟩ := hunif θ0 hθ0 τ0 hτ0 hlt ε hε
        ⟨δ, hδ, fun θ hθ hθd τ hτ hτd X => ((hs θ hθ hθd τ hτ hτd).2 X).2.2.2.1⟩)
        (fun θ0 hθ0 τ0 hτ0 hlt => (hcontX_all θ0 hθ0 τ0 hτ0 hlt).2.2.2.1)
    · exact continuousOn_domTXθ_of_unif (fun θ0 hθ0 τ0 hτ0 hlt ε hε =>
        let ⟨δ, hδ, hs⟩ := hunif θ0 hθ0 τ0 hτ0 hlt ε hε
        ⟨δ, hδ, fun θ hθ hθd τ hτ hτd X => ((hs θ hθ hθd τ hτ hτd).2 X).2.2.2.2.1⟩)
        (fun θ0 hθ0 τ0 hτ0 hlt => (hcontX_all θ0 hθ0 τ0 hτ0 hlt).2.2.2.2.1)
    · exact continuousOn_domTXθ_of_unif (fun θ0 hθ0 τ0 hτ0 hlt ε hε =>
        let ⟨δ, hδ, hs⟩ := hunif θ0 hθ0 τ0 hτ0 hlt ε hε
        ⟨δ, hδ, fun θ hθ hθd τ hτ hτd X => ((hs θ hθ hθd τ hτ hτd).2 X).2.2.2.2.2.1⟩)
        (fun θ0 hθ0 τ0 hτ0 hlt => (hcontX_all θ0 hθ0 τ0 hτ0 hlt).2.2.2.2.2.1)
    · exact continuousOn_domTXθ_of_unif (fun θ0 hθ0 τ0 hτ0 hlt ε hε =>
        let ⟨δ, hδ, hs⟩ := hunif θ0 hθ0 τ0 hτ0 hlt ε hε
        ⟨δ, hδ, fun θ hθ hθd τ hτ hτd X => ((hs θ hθ hθd τ hτ hτd).2 X).2.2.2.2.2.2.1⟩)
        (fun θ0 hθ0 τ0 hτ0 hlt => (hcontX_all θ0 hθ0 τ0 hτ0 hlt).2.2.2.2.2.2.1)
    · exact continuousOn_domTXθ_of_unif (fun θ0 hθ0 τ0 hτ0 hlt ε hε =>
        let ⟨δ, hδ, hs⟩ := hunif θ0 hθ0 τ0 hτ0 hlt ε hε
        ⟨δ, hδ, fun θ hθ hθd τ hτ hτd X => ((hs θ hθ hθd τ hτ hτd).2 X).2.2.2.2.2.2.2⟩)
        (fun θ0 hθ0 τ0 hτ0 hlt => (hcontX_all θ0 hθ0 τ0 hτ0 hlt).2.2.2.2.2.2.2)

end ThermoBlowup.Dyn.VIIC

