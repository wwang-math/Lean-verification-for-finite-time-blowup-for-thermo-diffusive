/-
Copyright (c) 2026. All rights reserved.

# Maximal solutions of locally Lipschitz ODEs (Proposition `rc9:chart` (b), (d))

For an autonomous equation `y' = Φ(y)` with `Φ` locally Lipschitz on an open subset `U` of a
proper real normed space, we prove the statements of Proposition `rc9:chart` (b) and (d) that the
paper takes from the Picard–Lindelöf theorem:

* local existence with an existence time that is uniform over compact subsets of `U`
  (`local_exists_unif`), solutions staying in a prescribed ball (`picard_exists_mem`);
* uniqueness on every interval (`IsSolIcc.unique`: the two curves stay in a compact subset of `U`,
  on which `Φ` is Lipschitz);
* gluing of solutions (`IsSolIcc.glue`);
* **the unique maximal solution** on an interval `J = [s₀, s_max)` that is open on the right, which
  contains every solution (`ode_maximal`);
* **the continuation criterion**: if the maximal solution stays in a compact subset of `U` on
  `[s₀, s₁)` with `[s₀, s₁) ⊆ J`, then `s₁ ∈ J`, i.e. `s_max > s₁` (part of `ode_maximal`).
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open Set Metric Filter Topology
open scoped NNReal

namespace ThermoBlowup

section ODEMax

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Picard–Lindelöf with the solution kept in the ball** `closedBall x₀ a`. -/
lemma picard_exists_mem [CompleteSpace E] {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ x : E} {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ ∀ t ∈ Icc tmin tmax, α t ∈ closedBall x₀ a ∧
      HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht ↦ ⟨α.compProj_mem_closedBall hf.mul_max_le, ?_⟩⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- A `C¹` field on an open set is locally Lipschitz there. -/
lemma locallyLipschitzOn_of_contDiffOn {f : E → E} {V : Set E} (hV : IsOpen V)
    (hf : ContDiffOn ℝ 1 f V) : LocallyLipschitzOn V f := by
  intro x hx
  obtain ⟨K, t, ht, hL⟩ := ((hf x hx).contDiffAt (hV.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩

/-- A solution of the autonomous equation `y' = Φ(y)` on `[s₀, T]` with values in `U`. -/
def IsSolIcc (Φ : E → E) (U : Set E) (s₀ T : ℝ) (α : ℝ → E) : Prop :=
  ∀ s ∈ Icc s₀ T, α s ∈ U ∧ HasDerivWithinAt α (Φ (α s)) (Icc s₀ T) s

variable {Φ : E → E} {U : Set E}

lemma IsSolIcc.continuousOn {s₀ T : ℝ} {α : ℝ → E} (h : IsSolIcc Φ U s₀ T α) :
    ContinuousOn α (Icc s₀ T) :=
  fun s hs => (h s hs).2.continuousWithinAt

lemma IsSolIcc.mono {s₀ T T' : ℝ} {α : ℝ → E} (h : IsSolIcc Φ U s₀ T α) (hT : T' ≤ T) :
    IsSolIcc Φ U s₀ T' α := by
  intro s hs
  have hs' : s ∈ Icc s₀ T := ⟨hs.1, hs.2.trans hT⟩
  exact ⟨(h s hs').1, (h s hs').2.mono (Icc_subset_Icc_right hT)⟩

lemma IsSolIcc.congr {s₀ T : ℝ} {α β : ℝ → E} (h : IsSolIcc Φ U s₀ T α)
    (he : EqOn β α (Icc s₀ T)) : IsSolIcc Φ U s₀ T β := by
  intro s hs
  rw [he hs]
  exact ⟨(h s hs).1, (h s hs).2.congr_of_mem he hs⟩

/-- The right derivative at interior points. -/
lemma IsSolIcc.hasDerivWithinAt_Ici {s₀ T : ℝ} {α : ℝ → E} (h : IsSolIcc Φ U s₀ T α) {t : ℝ}
    (ht : t ∈ Ico s₀ T) : HasDerivWithinAt α (Φ (α t)) (Ici t) t := by
  refine (h t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun y hy => ⟨ht.1.trans hy.2, le_of_lt hy.1⟩⟩

/-- At interior points a solution is differentiable. -/
lemma IsSolIcc.hasDerivAt {s₀ T : ℝ} {α : ℝ → E} (h : IsSolIcc Φ U s₀ T α) {t : ℝ}
    (ht : t ∈ Ioo s₀ T) : HasDerivAt α (Φ (α t)) t :=
  (h t (Ioo_subset_Icc_self ht)).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **Uniqueness on an interval**: two solutions in `U` with the same initial value agree; the
two curves lie in a compact subset of `U`, on which the locally Lipschitz field is Lipschitz. -/
lemma IsSolIcc.unique (hΦ : LocallyLipschitzOn U Φ) {s₀ T : ℝ} {α β : ℝ → E}
    (hα : IsSolIcc Φ U s₀ T α) (hβ : IsSolIcc Φ U s₀ T β) (h0 : α s₀ = β s₀) :
    EqOn α β (Icc s₀ T) := by
  set K := α '' Icc s₀ T ∪ β '' Icc s₀ T with hKdef
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hα.continuousOn).union
    (isCompact_Icc.image_of_continuousOn hβ.continuousOn)
  have hKU : K ⊆ U := by
    rintro y (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact (hα s hs).1
    · exact (hβ s hs).1
  obtain ⟨L, hL⟩ := (hΦ.mono hKU).exists_lipschitzOnWith_of_compact hK
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => Φ) (s := fun _ => K) (K := L)
    (fun _ _ => hL) hα.continuousOn (fun t ht => hα.hasDerivWithinAt_Ici ht)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hβ.continuousOn
    (fun t ht => hβ.hasDerivWithinAt_Ici ht) (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    h0

/-- **Gluing** a solution on `[s₀, T]` with a solution on `[T, T']` starting from its endpoint. -/
lemma IsSolIcc.glue {s₀ T T' : ℝ} {α γ : ℝ → E} (hα : IsSolIcc Φ U s₀ T α)
    (hγ : IsSolIcc Φ U T T' γ) (hT : s₀ ≤ T) (hT' : T ≤ T') (h : γ T = α T) :
    IsSolIcc Φ U s₀ T' (fun t => if t ≤ T then α t else γ t) := by
  set g : ℝ → E := fun t => if t ≤ T then α t else γ t with hg
  have hg1 : EqOn g α (Icc s₀ T) := fun t ht => by simp only [hg, if_pos ht.2]
  have hg2 : EqOn g γ (Icc T T') := fun t ht => by
    by_cases h' : t ≤ T
    · have e : t = T := le_antisymm h' ht.1
      show (if t ≤ T then α t else γ t) = γ t
      rw [if_pos h', e, h]
    · show (if t ≤ T then α t else γ t) = γ t
      rw [if_neg h']
  intro t ht
  rcases le_total t T with htT | htT
  · have hmem : t ∈ Icc s₀ T := ⟨ht.1, htT⟩
    refine ⟨by rw [hg1 hmem]; exact (hα t hmem).1, ?_⟩
    have d1 : HasDerivWithinAt g (Φ (g t)) (Icc s₀ T) t := by
      rw [hg1 hmem]; exact (hα t hmem).2.congr_of_mem hg1 hmem
    rcases lt_or_eq_of_le htT with hlt | heq
    · refine d1.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, ?_⟩)
      exact fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩
    · have hmem2 : t ∈ Icc T T' := ⟨heq.ge, heq ▸ hT'⟩
      have d2 : HasDerivWithinAt g (Φ (g t)) (Icc T T') t := by
        rw [hg2 hmem2]; exact (hγ t hmem2).2.congr_of_mem hg2 hmem2
      have := d1.union d2
      rwa [Icc_union_Icc_eq_Icc hT hT'] at this
  · have hmem : t ∈ Icc T T' := ⟨htT, ht.2⟩
    refine ⟨by rw [hg2 hmem]; exact (hγ t hmem).1, ?_⟩
    have d2 : HasDerivWithinAt g (Φ (g t)) (Icc T T') t := by
      rw [hg2 hmem]; exact (hγ t hmem).2.congr_of_mem hg2 hmem
    rcases lt_or_eq_of_le htT with hlt | heq
    · refine d2.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Ioi T, isOpen_Ioi, hlt, ?_⟩)
      exact fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩
    · have hmem1 : t ∈ Icc s₀ T := ⟨heq ▸ hT, heq.ge⟩
      have d1 : HasDerivWithinAt g (Φ (g t)) (Icc s₀ T) t := by
        rw [hg1 hmem1]; exact (hα t hmem1).2.congr_of_mem hg1 hmem1
      have := d1.union d2
      rwa [Icc_union_Icc_eq_Icc hT hT'] at this

/-- **Local existence with a uniform time on compact sets**: for a compact `K ⊆ U` there is
`δ > 0` such that from every point of `K`, at every initial time `t₁`, a solution in `U` exists
on `[t₁, t₁ + δ]`. -/
lemma local_exists_unif [ProperSpace E] (hU : IsOpen U) (hΦ : LocallyLipschitzOn U Φ)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ > 0, ∀ x ∈ K, ∀ t₁ : ℝ, ∃ γ : ℝ → E, γ t₁ = x ∧ IsSolIcc Φ U t₁ (t₁ + δ) γ := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK' : IsCompact (cthickening r K) := hK.cthickening
  obtain ⟨Lip, hLip⟩ := (hΦ.mono hrU).exists_lipschitzOnWith_of_compact hK'
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn (hΦ.mono hrU).continuousOn
  set L : ℝ := |M| + 1 with hLdef
  have hL : 0 < L := by positivity
  set δ : ℝ := r / L with hδdef
  have hδ : 0 < δ := div_pos hr hL
  refine ⟨δ, hδ, fun x hx t₁ => ?_⟩
  have hball : closedBall x r ⊆ cthickening r K := closedBall_subset_cthickening hx r
  have ht₁ : t₁ ∈ Icc (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fun _ => Φ) (tmin := t₁ - δ) (tmax := t₁ + δ) ⟨t₁, ht₁⟩ x
      ⟨r, hr.le⟩ 0 ⟨L, hL.le⟩ Lip := by
    apply IsPicardLindelof.of_time_independent
    · intro y hy
      have := hM y (hball hy)
      show ‖Φ y‖ ≤ L
      linarith [le_abs_self M]
    · exact hLip.mono hball
    · show L * max (t₁ + δ - t₁) (t₁ - (t₁ - δ)) ≤ r - 0
      have e1 : t₁ + δ - t₁ = δ := by ring
      have e2 : t₁ - (t₁ - δ) = δ := by ring
      rw [e1, e2, max_self, hδdef, mul_div_cancel₀ _ hL.ne', sub_zero]
  obtain ⟨γ, hγ0, hγ⟩ := picard_exists_mem hPL (mem_closedBall_self le_rfl)
  refine ⟨γ, hγ0, fun t ht => ?_⟩
  have ht' : t ∈ Icc (t₁ - δ) (t₁ + δ) := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨hmem, hd⟩ := hγ t ht'
  exact ⟨hrU (hball hmem), hd.mono (Icc_subset_Icc_left (by linarith))⟩

/-- **Proposition `rc9:chart` (b) and (d) for a locally Lipschitz autonomous field: the unique
maximal solution and the continuation criterion.** For `y₀ ∈ U` there are an interval
`J = [s₀, s_max)` (containing `s₀`, closed downwards to `s₀`, with no largest element) and a curve
`α` with `α(s₀) = y₀` solving `y' = Φ(y)` in `U` on `[s₀, s]` for every `s ∈ J`, such that every
solution on some `[s₀, T]` with the same initial value has `T ∈ J` and agrees with `α`
(uniqueness and maximality); and if `[s₀, s₁) ⊆ J` and `α` maps `[s₀, s₁)` into a compact subset of
`U`, then `s₁ ∈ J` (`s_max > s₁`). -/
theorem ode_maximal [ProperSpace E] (hU : IsOpen U) (hΦ : LocallyLipschitzOn U Φ) {y₀ : E}
    (hy₀ : y₀ ∈ U) (s₀ : ℝ) :
    ∃ (J : Set ℝ) (α : ℝ → E),
      s₀ ∈ J ∧ (∀ s ∈ J, s₀ ≤ s) ∧ (∀ s ∈ J, ∀ s', s₀ ≤ s' → s' ≤ s → s' ∈ J) ∧
      (∀ s ∈ J, ∃ s' ∈ J, s < s') ∧
      α s₀ = y₀ ∧ (∀ s ∈ J, IsSolIcc Φ U s₀ s α) ∧
      (∀ (T : ℝ) (β : ℝ → E), s₀ ≤ T → β s₀ = y₀ → IsSolIcc Φ U s₀ T β →
        T ∈ J ∧ EqOn β α (Icc s₀ T)) ∧
      (∀ s₁ : ℝ, s₀ < s₁ → Ico s₀ s₁ ⊆ J → ∀ K : Set E, IsCompact K → K ⊆ U →
        (∀ s ∈ Ico s₀ s₁, α s ∈ K) → s₁ ∈ J) := by
  classical
  set A : Set ℝ := {T | s₀ ≤ T ∧ ∃ β : ℝ → E, β s₀ = y₀ ∧ IsSolIcc Φ U s₀ T β} with hA
  have hAsol : ∀ T ∈ A, ∃ β : ℝ → E, β s₀ = y₀ ∧ IsSolIcc Φ U s₀ T β := fun T hT => hT.2
  choose! sol hsol0 hsol using hAsol
  -- consistency of the chosen solutions
  have hcons : ∀ T ∈ A, ∀ T' ∈ A, ∀ t ∈ Icc s₀ (min T T'), sol T t = sol T' t := by
    intro T hT T' hT' t ht
    exact IsSolIcc.unique hΦ ((hsol T hT).mono (min_le_left _ _))
      ((hsol T' hT').mono (min_le_right _ _)) ((hsol0 T hT).trans (hsol0 T' hT').symm) ht
  have hdown : ∀ T ∈ A, ∀ s, s₀ ≤ s → s ≤ T → s ∈ A :=
    fun T hT s hs1 hs2 => ⟨hs1, sol T, hsol0 T hT, (hsol T hT).mono hs2⟩
  -- every solution extends
  have hext : ∀ T ∈ A, ∃ T' ∈ A, T < T' := by
    intro T hT
    have hmem : sol T T ∈ U := ((hsol T hT) T ⟨hT.1, le_rfl⟩).1
    obtain ⟨δ, hδ, hloc⟩ := local_exists_unif hU hΦ (isCompact_singleton (x := sol T T))
      (singleton_subset_iff.mpr hmem)
    obtain ⟨γ, hγ0, hγ⟩ := hloc _ rfl T
    have hg := (hsol T hT).glue hγ hT.1 (by linarith) hγ0
    refine ⟨T + δ, ⟨by linarith [hT.1], _, ?_, hg⟩, by linarith⟩
    show (if s₀ ≤ T then sol T s₀ else γ s₀) = y₀
    rw [if_pos hT.1]; exact hsol0 T hT
  have hs₀ : s₀ ∈ A := by
    obtain ⟨δ, hδ, hloc⟩ := local_exists_unif hU hΦ (isCompact_singleton (x := y₀))
      (singleton_subset_iff.mpr hy₀)
    obtain ⟨γ, hγ0, hγ⟩ := hloc _ rfl s₀
    exact ⟨le_rfl, γ, hγ0, hγ.mono (by linarith)⟩
  set α : ℝ → E := fun t => sol t t with hαdef
  have hagree : ∀ T ∈ A, EqOn α (sol T) (Icc s₀ T) := by
    intro T hT t ht
    have htA : t ∈ A := hdown T hT t ht.1 ht.2
    show sol t t = sol T t
    exact hcons t htA T hT t ⟨ht.1, le_min le_rfl ht.2⟩
  refine ⟨A, α, hs₀, fun s hs => hs.1, hdown, hext, ?_, ?_, ?_, ?_⟩
  · show sol s₀ s₀ = y₀
    exact hsol0 s₀ hs₀
  · intro s hs
    exact (hsol s hs).congr (hagree s hs)
  · intro T β hT hβ0 hβ
    have hTA : T ∈ A := ⟨hT, β, hβ0, hβ⟩
    refine ⟨hTA, fun t ht => ?_⟩
    rw [hagree T hTA ht]
    exact IsSolIcc.unique hΦ hβ (hsol T hTA) (hβ0.trans (hsol0 T hTA).symm) ht
  · intro s₁ hs₁ hJ K hK hKU hαK
    obtain ⟨δ, hδ, hloc⟩ := local_exists_unif hU hΦ hK hKU
    set t₁ := max s₀ (s₁ - δ / 2) with ht₁
    have ht₁J : t₁ ∈ Ico s₀ s₁ := ⟨le_max_left _ _, max_lt hs₁ (by linarith)⟩
    have ht₁A : t₁ ∈ A := hJ ht₁J
    obtain ⟨γ, hγ0, hγ⟩ := hloc (α t₁) (hαK t₁ ht₁J) t₁
    have hαt : α t₁ = sol t₁ t₁ := rfl
    have hg := (hsol t₁ ht₁A).glue hγ ht₁A.1 (by linarith) (hγ0.trans hαt)
    have hA' : t₁ + δ ∈ A := by
      refine ⟨by linarith [ht₁A.1], _, ?_, hg⟩
      show (if s₀ ≤ t₁ then sol t₁ s₀ else γ s₀) = y₀
      rw [if_pos ht₁A.1]; exact hsol0 t₁ ht₁A
    exact hdown (t₁ + δ) hA' s₁ hs₁.le (by linarith [le_max_right s₀ (s₁ - δ / 2)])

end ODEMax

/-! ### Continuous dependence and the open domain (Proposition `rc9:chart` (e)) -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exists_dist_le_of_mem_cthickening {C : Set E} (hC : IsCompact C) (hne : C.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) {y : E} (hy : y ∈ cthickening r C) : ∃ c ∈ C, dist y c ≤ r := by
  obtain ⟨c, hc, he⟩ := hC.exists_infEDist_eq_edist hne y
  refine ⟨c, hc, ?_⟩
  have h := mem_cthickening_iff.mp hy
  rw [he, edist_dist, ENNReal.ofReal_le_ofReal_iff hr] at h
  exact h

/-- `gronwallBound δ K η x ≤ (δ + ηx)e^{Kx}` for `δ, η, K, x ≥ 0`. -/
lemma gronwallBound_le_exp {δ K η x : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    gronwallBound δ K η x ≤ (δ + η * x) * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with h0 | hpos
  · subst h0
    rw [gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
  · rw [gronwallBound_of_K_ne_0 hpos.ne']
    have he : 0 < Real.exp (K * x) := Real.exp_pos _
    -- `e^{Kx} - 1 ≤ Kx e^{Kx}`
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h2 := Real.add_one_le_exp (-(K * x))
      have h3 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have h4 : η / K * (Real.exp (K * x) - 1) ≤ η * x * Real.exp (K * x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left h1 hη]
    nlinarith

/-- **Stability of a solution under perturbation of the field and of the initial value** (the
Grönwall step of Proposition `rc9:chart` (e)). Let `α` solve `y' = F₀(y)` on `[s₀, T]`, `F₀` be
`K`-Lipschitz on the `r`-thickening `C_r` of its trajectory, and `β` be the maximal solution of
`y' = G(y)` in `U₁ ⊇ C_r` (with interval `J`). If `|α(s₀) - β(s₀)| ≤ δ`, `|G - F₀| ≤ η` on `C_r`
and `gronwallBound δ K η (T - s₀) < r`, then `T ∈ J` and `|α - β| ≤ gronwallBound δ K η (· - s₀)`
on `[s₀, T]`. -/
lemma flow_stability [ProperSpace E] {F₀ G : E → E} {U₀ U₁ : Set E} {s₀ T : ℝ} {α β : ℝ → E}
    {J : Set ℝ} (hα : IsSolIcc F₀ U₀ s₀ T α) (hsT : s₀ ≤ T) {r : ℝ} (hr : 0 < r) {K : ℝ≥0}
    (hK : LipschitzOnWith K F₀ (cthickening r (α '' Icc s₀ T)))
    (hU₁ : cthickening r (α '' Icc s₀ T) ⊆ U₁)
    (hJ0 : s₀ ∈ J) (hJdown : ∀ s ∈ J, ∀ s', s₀ ≤ s' → s' ≤ s → s' ∈ J)
    (hJopen : ∀ s ∈ J, ∃ s' ∈ J, s < s') (hβ : ∀ s ∈ J, IsSolIcc G U₁ s₀ s β)
    (hcont : ∀ s₁ : ℝ, s₀ < s₁ → Ico s₀ s₁ ⊆ J → ∀ K' : Set E, IsCompact K' → K' ⊆ U₁ →
        (∀ s ∈ Ico s₀ s₁, β s ∈ K') → s₁ ∈ J)
    {δ η : ℝ} (hδ : dist (α s₀) (β s₀) ≤ δ)
    (hη : ∀ y ∈ cthickening r (α '' Icc s₀ T), dist (G y) (F₀ y) ≤ η) (hη0 : 0 ≤ η)
    (hgr : gronwallBound δ K η (T - s₀) < r) :
    T ∈ J ∧ ∀ t ∈ Icc s₀ T, dist (α t) (β t) ≤ gronwallBound δ K η (t - s₀) := by
  classical
  set C := α '' Icc s₀ T with hC
  set Cr := cthickening r C with hCr
  have hCc : IsCompact C := isCompact_Icc.image_of_continuousOn hα.continuousOn
  have hCrc : IsCompact Cr := hCc.cthickening
  have hδ0 : 0 ≤ δ := dist_nonneg.trans hδ
  have hgmono : Monotone (gronwallBound δ K η) := gronwallBound_mono hδ0 hη0 K.coe_nonneg
  have hmemC : ∀ t ∈ Icc s₀ T, α t ∈ C := fun t ht => ⟨t, ht, rfl⟩
  have hnear : ∀ t ∈ Icc s₀ T, dist (α t) (β t) ≤ r → β t ∈ Cr := fun t ht h =>
    mem_cthickening_of_dist_le _ (α t) r C (hmemC t ht) (by rw [dist_comm]; exact h)
  -- the Grönwall estimate on any `[s₀, t] ⊆ J` along which `β` stays `r`-close on `[s₀, t)`
  have hgron : ∀ t, s₀ ≤ t → t ≤ T → t ∈ J → (∀ t' ∈ Ico s₀ t, dist (α t') (β t') < r) →
      ∀ t' ∈ Icc s₀ t, dist (α t') (β t') ≤ gronwallBound δ K η (t' - s₀) := by
    intro t ht0 htT htJ hclose
    have hαt := hα.mono htT
    have hβt := hβ t htJ
    have hico : ∀ t' ∈ Ico s₀ t, t' ∈ Icc s₀ T := fun t' ht' => ⟨ht'.1, ht'.2.le.trans htT⟩
    have key := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => F₀) (s := fun _ => Cr)
      (K := K) (f' := fun t => F₀ (α t)) (g' := fun t => G (β t)) (εf := 0) (εg := η)
      (fun _ _ => hK) hαt.continuousOn (fun t' ht' => hαt.hasDerivWithinAt_Ici ht')
      (fun _ _ => by simp) (fun t' ht' => self_subset_cthickening _ (hmemC t' (hico t' ht')))
      hβt.continuousOn (fun t' ht' => hβt.hasDerivWithinAt_Ici ht')
      (fun t' ht' => hη _ (hnear t' (hico t' ht') (hclose t' ht').le))
      (fun t' ht' => hnear t' (hico t' ht') (hclose t' ht').le) hδ
    intro t' ht'
    simpa using key t' ht'
  set S : Set ℝ := {t | t ∈ Icc s₀ T ∧ t ∈ J ∧ ∀ t' ∈ Icc s₀ t, dist (α t') (β t') < r} with hS
  have hbound : ∀ t ∈ Icc s₀ T, gronwallBound δ K η (t - s₀) < r := fun t ht =>
    lt_of_le_of_lt (hgmono (by linarith [ht.2])) hgr
  have hs₀S : s₀ ∈ S := by
    refine ⟨⟨le_rfl, hsT⟩, hJ0, fun t' ht' => ?_⟩
    have e : t' = s₀ := le_antisymm ht'.2 ht'.1
    rw [e]
    have h0 : gronwallBound δ K η 0 = δ := gronwallBound_x0 _ _ _
    calc dist (α s₀) (β s₀) ≤ δ := hδ
      _ = gronwallBound δ K η (s₀ - s₀) := by rw [sub_self, h0]
      _ < r := hbound s₀ ⟨le_rfl, hsT⟩
  have hSbdd : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
  set tstar := sSup S with htstar
  have hts0 : s₀ ≤ tstar := le_csSup hSbdd hs₀S
  have htsT : tstar ≤ T := csSup_le ⟨s₀, hs₀S⟩ (fun t ht => ht.1.2)
  have hSdown : ∀ t ∈ S, ∀ t', s₀ ≤ t' → t' ≤ t → t' ∈ S := fun t ht t' h1 h2 =>
    ⟨⟨h1, h2.trans ht.1.2⟩, hJdown t ht.2.1 t' h1 h2,
      fun t'' ht'' => ht.2.2 t'' ⟨ht''.1, ht''.2.trans h2⟩⟩
  have hbelow : ∀ t, s₀ ≤ t → t < tstar → t ∈ S := by
    intro t h1 h2
    obtain ⟨t'', ht''S, ht''⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀S⟩ h2
    exact hSdown t'' ht''S t h1 ht''.le
  have htsJ : tstar ∈ J := by
    rcases eq_or_lt_of_le hts0 with h | h
    · rw [← h]; exact hJ0
    · refine hcont tstar h (fun t ht => (hbelow t ht.1 ht.2).2.1) Cr hCrc hU₁ (fun t ht => ?_)
      exact hnear t ⟨ht.1, ht.2.le.trans htsT⟩
        ((hbelow t ht.1 ht.2).2.2 t ⟨ht.1, le_rfl⟩).le
  have hgts := hgron tstar hts0 htsT htsJ
    (fun t' ht' => (hbelow t' ht'.1 ht'.2).2.2 t' ⟨ht'.1, le_rfl⟩)
  have htsS : tstar ∈ S := ⟨⟨hts0, htsT⟩, htsJ, fun t' ht' =>
    lt_of_le_of_lt (hgts t' ht') (hbound t' ⟨ht'.1, ht'.2.trans htsT⟩)⟩
  have htsT' : tstar = T := by
    by_contra hne
    have hlt : tstar < T := lt_of_le_of_ne htsT hne
    obtain ⟨t₂, ht₂J, ht₂⟩ := hJopen tstar htsJ
    set t₃ := min t₂ T with ht₃
    have ht₃gt : tstar < t₃ := lt_min ht₂ hlt
    have hβc : ContinuousOn β (Icc s₀ t₃) :=
      (hβ t₂ ht₂J).continuousOn.mono (Icc_subset_Icc_right (min_le_left _ _))
    have hαc : ContinuousOn α (Icc s₀ t₃) :=
      hα.continuousOn.mono (Icc_subset_Icc_right (min_le_right _ _))
    have hdc : ContinuousWithinAt (fun t => dist (α t) (β t)) (Icc s₀ t₃) tstar :=
      (hαc tstar ⟨hts0, ht₃gt.le⟩).dist (hβc tstar ⟨hts0, ht₃gt.le⟩)
    have hgap : 0 < r - gronwallBound δ K η (tstar - s₀) :=
      sub_pos.mpr (hbound tstar ⟨hts0, htsT⟩)
    obtain ⟨κ, hκ, hκd⟩ := Metric.continuousWithinAt_iff.mp hdc _ hgap
    set t₄ := min t₃ (tstar + κ / 2) with ht₄
    have ht₄gt : tstar < t₄ := lt_min ht₃gt (by linarith)
    have ht₄S : t₄ ∈ S := by
      refine ⟨⟨hts0.trans ht₄gt.le, (min_le_left _ _).trans (min_le_right _ _)⟩,
        hJdown t₂ ht₂J t₄ (hts0.trans ht₄gt.le) ((min_le_left _ _).trans (min_le_left _ _)),
        fun t' ht' => ?_⟩
      rcases le_or_gt t' tstar with h1 | h1
      · exact htsS.2.2 t' ⟨ht'.1, h1⟩
      · have hmem : t' ∈ Icc s₀ t₃ := ⟨ht'.1, ht'.2.trans (min_le_left _ _)⟩
        have hdist : dist t' tstar < κ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : t' ≤ tstar + κ / 2 := ht'.2.trans (min_le_right _ _)
          linarith
        have h4 := hκd hmem hdist
        rw [Real.dist_eq] at h4
        have h2 := hgts tstar ⟨hts0, le_rfl⟩
        have h3 := (abs_lt.mp h4).2
        linarith
    have := le_csSup hSbdd ht₄S
    linarith
  rw [htsT'] at htsJ hgts
  exact ⟨htsJ, hgts⟩

end Stability

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {Θ : Type*} [MetricSpace Θ]

/-- **Proposition `rc9:chart` (b), (d), (e) for a parametrized field.** Let `W ⊆ Θ × E` be open, `F`
continuous on `W` and, for every parameter `θ`, locally Lipschitz in `y` on the slice
`W_θ = {y | (θ, y) ∈ W}`, and let `y₀` be a continuous initial value with `(θ, y₀(θ)) ∈ W`. Then
for every `θ` there is the unique maximal solution `sol θ` of `y' = F(θ, y)`, `y(s₀) = y₀(θ)`, on
`J(θ) = [s₀, s_max(θ))` with the continuation criterion (as in `ode_maximal`); moreover the domain
`𝒟 = {(θ, s) : s ∈ J(θ)}` is relatively open in `Θ × [s₀, ∞)`, and `(θ, s) ↦ sol θ s` is continuous
on `𝒟`. -/
theorem ode_param_flow {W : Set (Θ × E)} (hW : IsOpen W) {F : Θ → E → E}
    (hFc : ContinuousOn (fun p : Θ × E => F p.1 p.2) W)
    (hFl : ∀ θ, LocallyLipschitzOn {y | (θ, y) ∈ W} (F θ))
    {y₀ : Θ → E} (hy₀ : ∀ θ, (θ, y₀ θ) ∈ W) (hy₀c : Continuous y₀) (s₀ : ℝ) :
    ∃ (J : Θ → Set ℝ) (sol : Θ → ℝ → E),
      (∀ θ, s₀ ∈ J θ ∧ (∀ s ∈ J θ, s₀ ≤ s) ∧ (∀ s ∈ J θ, ∀ s', s₀ ≤ s' → s' ≤ s → s' ∈ J θ) ∧
        (∀ s ∈ J θ, ∃ s' ∈ J θ, s < s') ∧ sol θ s₀ = y₀ θ ∧
        (∀ s ∈ J θ, IsSolIcc (F θ) {y | (θ, y) ∈ W} s₀ s (sol θ)) ∧
        (∀ (T : ℝ) (β : ℝ → E), s₀ ≤ T → β s₀ = y₀ θ →
          IsSolIcc (F θ) {y | (θ, y) ∈ W} s₀ T β → T ∈ J θ ∧ EqOn β (sol θ) (Icc s₀ T)) ∧
        (∀ s₁ : ℝ, s₀ < s₁ → Ico s₀ s₁ ⊆ J θ → ∀ K : Set E, IsCompact K →
          K ⊆ {y | (θ, y) ∈ W} → (∀ s ∈ Ico s₀ s₁, sol θ s ∈ K) → s₁ ∈ J θ)) ∧
      (∀ p : Θ × ℝ, p.2 ∈ J p.1 → ∃ N ∈ 𝓝 p, ∀ q ∈ N, s₀ ≤ q.2 → q.2 ∈ J q.1) ∧
      ContinuousOn (fun p : Θ × ℝ => sol p.1 p.2) {p | p.2 ∈ J p.1} := by
  classical
  have hUo : ∀ θ, IsOpen {y | (θ, y) ∈ W} := fun θ =>
    hW.preimage (continuous_const.prodMk continuous_id)
  have hmax := fun θ => ode_maximal (hUo θ) (hFl θ) (hy₀ θ) s₀
  choose J sol hJ0 hJlow hJdown hJopen hsol0 hsol huniq hcont using hmax
  -- the local stability statement
  have hloc : ∀ θ₁ : Θ, ∀ T ∈ J θ₁, ∀ ε > 0, ∃ V ∈ 𝓝 θ₁, ∀ θ ∈ V,
      T ∈ J θ ∧ ∀ t ∈ Icc s₀ T, dist (sol θ₁ t) (sol θ t) < ε := by
    intro θ₁ T hT ε hε
    have hsT : s₀ ≤ T := hJlow θ₁ T hT
    have hα := hsol θ₁ T hT
    set C := sol θ₁ '' Icc s₀ T with hCdef
    have hCc : IsCompact C := isCompact_Icc.image_of_continuousOn hα.continuousOn
    have hCne : C.Nonempty := ⟨sol θ₁ s₀, s₀, ⟨le_rfl, hsT⟩, rfl⟩
    have hC'c : IsCompact (({θ₁} : Set Θ) ×ˢ C) := isCompact_singleton.prod hCc
    have hC'W : ({θ₁} : Set Θ) ×ˢ C ⊆ W := by
      rintro ⟨θ, y⟩ ⟨hθ, t, ht, rfl⟩
      have e : θ = θ₁ := hθ
      rw [e]
      exact (hα t ht).1
    obtain ⟨ε₁, hε₁, hthick⟩ := hC'c.exists_thickening_subset_open hW hC'W
    set r := ε₁ / 2 with hrdef
    have hr : 0 < r := half_pos hε₁
    have hslice : ∀ θ, dist θ θ₁ < r → cthickening r C ⊆ {y | (θ, y) ∈ W} := by
      intro θ hθ y hy
      obtain ⟨c, hc, hdc⟩ := exists_dist_le_of_mem_cthickening hCc hCne hr.le hy
      refine hthick (mem_thickening_iff.mpr ⟨(θ₁, c), ⟨rfl, hc⟩, ?_⟩)
      rw [Prod.dist_eq]
      exact max_lt (by linarith) (by linarith)
    have hCr₁ : cthickening r C ⊆ {y | (θ₁, y) ∈ W} := hslice θ₁ (by rw [dist_self]; exact hr)
    have hCrc : IsCompact (cthickening r C) := hCc.cthickening
    obtain ⟨K, hK⟩ := ((hFl θ₁).mono hCr₁).exists_lipschitzOnWith_of_compact hCrc
    -- the size of the admissible perturbations
    set x := T - s₀ with hx
    have hx0 : 0 ≤ x := by linarith
    set m := min r ε with hm
    have hm0 : 0 < m := lt_min hr hε
    set η₀ := m / (2 * (1 + x) * Real.exp (K * x)) with hη₀
    have hη₀pos : 0 < η₀ := by positivity
    have hgr : ∀ δ η, 0 ≤ δ → δ ≤ η₀ → 0 ≤ η → η ≤ η₀ → gronwallBound δ K η x < m := by
      intro δ η hδ0 hδ hη0 hη
      have h1 := gronwallBound_le_exp hδ0 hη0 K.coe_nonneg hx0
      have h2 : (δ + η * x) * Real.exp (K * x) ≤ (η₀ + η₀ * x) * Real.exp (K * x) :=
        mul_le_mul_of_nonneg_right (add_le_add hδ (mul_le_mul_of_nonneg_right hη hx0))
          (Real.exp_pos _).le
      have h3 : (η₀ + η₀ * x) * Real.exp (K * x) = m / 2 := by
        rw [hη₀]; field_simp
      linarith
    -- uniform closeness of the fields on the thickened trajectory
    have hFcK : ContinuousOn (fun p : Θ × E => F p.1 p.2) (ball θ₁ r ×ˢ cthickening r C) :=
      hFc.mono fun p hp => hslice p.1 (mem_ball.mp hp.1) hp.2
    obtain ⟨v, hv, hvF⟩ := hCrc.mem_uniformity_of_prod (f := F) hFcK (mem_ball_self hr)
      (Metric.dist_mem_uniformity hη₀pos)
    have hv' : v ∈ 𝓝 θ₁ := by
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds (mem_ball_self hr))] at hv
    have hy₀n : {θ | dist (y₀ θ₁) (y₀ θ) < η₀} ∈ 𝓝 θ₁ := by
      have : {θ | dist (y₀ θ₁) (y₀ θ) < η₀} = y₀ ⁻¹' ball (y₀ θ₁) η₀ := by
        ext θ; simp [dist_comm]
      rw [this]
      exact hy₀c.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hη₀pos))
    refine ⟨v ∩ ball θ₁ r ∩ {θ | dist (y₀ θ₁) (y₀ θ) < η₀},
      inter_mem (inter_mem hv' (isOpen_ball.mem_nhds (mem_ball_self hr))) hy₀n, ?_⟩
    rintro θ ⟨⟨hθv, hθb⟩, hθy⟩
    have hδ : dist (sol θ₁ s₀) (sol θ s₀) ≤ dist (y₀ θ₁) (y₀ θ) := by
      rw [hsol0 θ₁, hsol0 θ]
    have hη : ∀ y ∈ cthickening r C, dist (F θ y) (F θ₁ y) ≤ η₀ := fun y hy =>
      (hvF θ hθv y hy).le
    have hst := flow_stability hα hsT hr hK (hslice θ (mem_ball.mp hθb)) (hJ0 θ) (hJdown θ)
      (hJopen θ) (hsol θ) (hcont θ) hδ hη hη₀pos.le
      (lt_of_lt_of_le (hgr _ _ dist_nonneg (le_of_lt hθy) hη₀pos.le le_rfl) (min_le_left _ _))
    refine ⟨hst.1, fun t ht => lt_of_le_of_lt (hst.2 t ht) ?_⟩
    have hmono := gronwallBound_mono (dist_nonneg (x := y₀ θ₁) (y := y₀ θ)) hη₀pos.le K.coe_nonneg
      (show t - s₀ ≤ x by rw [hx]; linarith [ht.2])
    exact lt_of_le_of_lt hmono
      (lt_of_lt_of_le (hgr _ _ dist_nonneg (le_of_lt hθy) hη₀pos.le le_rfl) (min_le_right _ _))
  refine ⟨J, sol, fun θ => ⟨hJ0 θ, hJlow θ, hJdown θ, hJopen θ, hsol0 θ, hsol θ, huniq θ, hcont θ⟩,
    ?_, ?_⟩
  · -- relative openness
    rintro ⟨θ₁, s₁⟩ hp
    obtain ⟨T, hTJ, hsT⟩ := hJopen θ₁ s₁ hp
    obtain ⟨V, hV, hVJ⟩ := hloc θ₁ T hTJ 1 one_pos
    refine ⟨V ×ˢ Iio T, prod_mem_nhds hV (isOpen_Iio.mem_nhds hsT), ?_⟩
    rintro ⟨θ, s⟩ ⟨hθ, hs⟩ hs₀
    exact hJdown θ T (hVJ θ hθ).1 s hs₀ (le_of_lt hs)
  · -- continuity
    rintro ⟨θ₁, s₁⟩ hp
    obtain ⟨T, hTJ, hsT⟩ := hJopen θ₁ s₁ hp
    have hs₁0 : s₀ ≤ s₁ := hJlow θ₁ s₁ hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨V, hV, hVJ⟩ := hloc θ₁ T hTJ (ε / 2) (half_pos hε)
    obtain ⟨κ₁, hκ₁, hκ₁V⟩ := Metric.mem_nhds_iff.mp hV
    have hαc : ContinuousWithinAt (sol θ₁) (Icc s₀ T) s₁ :=
      (hsol θ₁ T hTJ).continuousOn s₁ ⟨hs₁0, hsT.le⟩
    obtain ⟨κ₂, hκ₂, hκ₂d⟩ := Metric.continuousWithinAt_iff.mp hαc (ε / 2) (half_pos hε)
    refine ⟨min κ₁ (min κ₂ (T - s₁)), lt_min hκ₁ (lt_min hκ₂ (by linarith)), ?_⟩
    rintro ⟨θ, s⟩ hq' hdist
    have hq : s ∈ J θ := hq'
    rw [Prod.dist_eq] at hdist
    have hθ : dist θ θ₁ < κ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
    have hs : dist s s₁ < min κ₂ (T - s₁) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
    have hs₂ : dist s s₁ < κ₂ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs₃ : s < T := by
      have := lt_of_lt_of_le hs (min_le_right _ _)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    have hs0 : s₀ ≤ s := hJlow θ s hq
    have h1 : dist (sol θ₁ s) (sol θ s) < ε / 2 :=
      (hVJ θ (hκ₁V (mem_ball.mpr hθ))).2 s ⟨hs0, hs₃.le⟩
    have h2 : dist (sol θ₁ s) (sol θ₁ s₁) < ε / 2 := hκ₂d ⟨hs0, hs₃.le⟩ hs₂
    calc dist (sol θ s) (sol θ₁ s₁) ≤ dist (sol θ s) (sol θ₁ s) + dist (sol θ₁ s) (sol θ₁ s₁) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm] at h1; exact add_lt_add h1 h2
      _ = ε := by ring

end Param

end ThermoBlowup
