/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Operations on classical solutions: restriction, time shift, congruence, gluing

* `IsClassicalSolution.mono`: restriction to a shorter time interval;
* `IsClassicalSolution.shift`: `(F(a + ·), T(a + ·))` is a classical solution with data
  `(F(a), T(a))`;
* `IsClassicalSolution.congr`: a pair agreeing with a classical solution on `[0, τmax) × ℝ` is one;
* `IsClassicalSolution.glue`: a solution on `[0, τ₁)` and a solution started at time `a < τ₁`
  from its state, agreeing on the overlap, glue to a solution on `[0, a + τ₂)`.
-/
import ThermoBlowup.LocalClassical

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- **Restriction** to a shorter time interval. -/
theorem IsClassicalSolution.mono (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) {τ' : ℝ}
    (h0 : 0 < τ') (h1 : τ' ≤ τmax) : IsClassicalSolution ν g F₀ T₀ τ' F T := by
  have hIco : Ico 0 τ' ×ˢ (univ : Set ℝ) ⊆ Ico 0 τmax ×ˢ univ :=
    prod_mono (Ico_subset_Ico le_rfl h1) subset_rfl
  have hIoo : Ioo 0 τ' ×ˢ (univ : Set ℝ) ⊆ Ioo 0 τmax ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo le_rfl h1) subset_rfl
  have hI : ∀ τ ∈ Ioo 0 τ', τ ∈ Ioo 0 τmax := fun τ hτ => ⟨hτ.1, lt_of_lt_of_le hτ.2 h1⟩
  exact
    { pos_time := h0
      initial_F := hsol.initial_F
      initial_T := hsol.initial_T
      cont_F := hsol.cont_F.mono hIco
      cont_T := hsol.cont_T.mono hIco
      diffTime_F := fun τ hτ => hsol.diffTime_F τ (hI τ hτ)
      diffTime_T := fun τ hτ => hsol.diffTime_T τ (hI τ hτ)
      contDiffSpace_F := fun τ hτ => hsol.contDiffSpace_F τ (hI τ hτ)
      contDiffSpace_T := fun τ hτ => hsol.contDiffSpace_T τ (hI τ hτ)
      contDeriv_F := ⟨hsol.contDeriv_F.1.mono hIoo, hsol.contDeriv_F.2.1.mono hIoo,
        hsol.contDeriv_F.2.2.mono hIoo⟩
      contDeriv_T := ⟨hsol.contDeriv_T.1.mono hIoo, hsol.contDeriv_T.2.1.mono hIoo,
        hsol.contDeriv_T.2.2.mono hIoo⟩
      pde_F := fun τ hτ => hsol.pde_F τ (hI τ hτ)
      pde_T := fun τ hτ => hsol.pde_T τ (hI τ hτ)
      bounded := fun τ hτ => hsol.bounded τ ⟨hτ.1, lt_of_lt_of_le hτ.2 h1⟩ }

/-- **Time shift**: `(F(a + ·), T(a + ·))` is a classical solution with data `(F(a), T(a))`. -/
theorem IsClassicalSolution.shift (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) {a : ℝ}
    (ha : a ∈ Ico 0 τmax) :
    IsClassicalSolution ν g (F a) (T a) (τmax - a) (fun t x => F (a + t) x)
      (fun t x => T (a + t) x) := by
  have hmap : Continuous fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ) := by fun_prop
  have hIco : MapsTo (fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ)) (Ico 0 (τmax - a) ×ˢ univ)
      (Ico 0 τmax ×ˢ univ) := fun p hp =>
    ⟨⟨by linarith [hp.1.1, ha.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hIoo : MapsTo (fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ)) (Ioo 0 (τmax - a) ×ˢ univ)
      (Ioo 0 τmax ×ˢ univ) := fun p hp =>
    ⟨⟨by linarith [hp.1.1, ha.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hI : ∀ τ ∈ Ioo 0 (τmax - a), a + τ ∈ Ioo 0 τmax := fun τ hτ =>
    ⟨by linarith [hτ.1, ha.1], by linarith [hτ.2]⟩
  have eT : ∀ (u : ℝ → ℝ → ℝ), Function.uncurry (dTime fun r y => u (a + r) y) =
      Function.uncurry (dTime u) ∘ fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ) := by
    intro u
    funext p
    exact dTime_shift u a p.1 p.2
  have eS : ∀ (u : ℝ → ℝ → ℝ), Function.uncurry (dSpace fun r y => u (a + r) y) =
      Function.uncurry (dSpace u) ∘ fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ) := by
    intro u; funext p; rfl
  have eS2 : ∀ (u : ℝ → ℝ → ℝ), Function.uncurry (dSpace2 fun r y => u (a + r) y) =
      Function.uncurry (dSpace2 u) ∘ fun p : ℝ × ℝ => ((a + p.1, p.2) : ℝ × ℝ) := by
    intro u; funext p; rfl
  have hdiff : ∀ (u : ℝ → ℝ → ℝ) (τ x : ℝ), DifferentiableAt ℝ (fun t => u t x) (a + τ) →
      DifferentiableAt ℝ (fun t => u (a + t) x) τ := by
    intro u τ x h
    have h2 := h.hasDerivAt.comp τ ((hasDerivAt_id' τ).const_add a)
    exact (h2.congr_deriv (by ring)).differentiableAt
  refine
    { pos_time := by linarith [ha.2]
      initial_F := fun X => by simp
      initial_T := fun X => by simp
      cont_F := hsol.cont_F.comp hmap.continuousOn hIco
      cont_T := hsol.cont_T.comp hmap.continuousOn hIco
      diffTime_F := fun τ hτ X => hdiff F τ X (hsol.diffTime_F _ (hI τ hτ) X)
      diffTime_T := fun τ hτ X => hdiff T τ X (hsol.diffTime_T _ (hI τ hτ) X)
      contDiffSpace_F := fun τ hτ => hsol.contDiffSpace_F _ (hI τ hτ)
      contDiffSpace_T := fun τ hτ => hsol.contDiffSpace_T _ (hI τ hτ)
      contDeriv_F := ⟨?_, ?_, ?_⟩
      contDeriv_T := ⟨?_, ?_, ?_⟩
      pde_F := fun τ hτ X => ?_
      pde_T := fun τ hτ X => ?_
      bounded := fun τ' hτ' => ?_ }
  · rw [eT]; exact hsol.contDeriv_F.1.comp hmap.continuousOn hIoo
  · rw [eS]; exact hsol.contDeriv_F.2.1.comp hmap.continuousOn hIoo
  · rw [eS2]; exact hsol.contDeriv_F.2.2.comp hmap.continuousOn hIoo
  · rw [eT]; exact hsol.contDeriv_T.1.comp hmap.continuousOn hIoo
  · rw [eS]; exact hsol.contDeriv_T.2.1.comp hmap.continuousOn hIoo
  · rw [eS2]; exact hsol.contDeriv_T.2.2.comp hmap.continuousOn hIoo
  · rw [dTime_shift]
    exact hsol.pde_F _ (hI τ hτ) X
  · rw [dTime_shift]
    exact hsol.pde_T _ (hI τ hτ) X
  · obtain ⟨M, hM⟩ := hsol.bounded (a + τ') ⟨by linarith [hτ'.1, ha.1], by linarith [hτ'.2]⟩
    exact ⟨M, fun τ hτ X => hM (a + τ) ⟨by linarith [hτ.1, ha.1], by linarith [hτ.2]⟩ X⟩

/-- `dTime` depends only on values near the time. -/
lemma dTime_congr {u v : ℝ → ℝ → ℝ} {τ x : ℝ} (h : ∀ᶠ t in 𝓝 τ, u t x = v t x) :
    dTime u τ x = dTime v τ x := by
  unfold dTime
  exact Filter.EventuallyEq.deriv_eq h

/-- **Congruence**: a pair agreeing with a classical solution on `[0, τmax) × ℝ` is one. -/
theorem IsClassicalSolution.congr (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    {F' T' : ℝ → ℝ → ℝ} (h : ∀ t ∈ Ico 0 τmax, ∀ x, F' t x = F t x ∧ T' t x = T t x) :
    IsClassicalSolution ν g F₀ T₀ τmax F' T' := by
  have hIoo : ∀ τ ∈ Ioo 0 τmax, τ ∈ Ico 0 τmax := fun τ hτ => ⟨hτ.1.le, hτ.2⟩
  have hFeq : ∀ τ ∈ Ioo 0 τmax, F' τ = F τ := fun τ hτ => funext fun x => (h τ (hIoo τ hτ) x).1
  have hTeq : ∀ τ ∈ Ioo 0 τmax, T' τ = T τ := fun τ hτ => funext fun x => (h τ (hIoo τ hτ) x).2
  have hev : ∀ τ ∈ Ioo 0 τmax, ∀ x, (∀ᶠ t in 𝓝 τ, F' t x = F t x) ∧
      (∀ᶠ t in 𝓝 τ, T' t x = T t x) := by
    intro τ hτ x
    have hn : ∀ᶠ t in 𝓝 τ, t ∈ Ioo 0 τmax := Ioo_mem_nhds hτ.1 hτ.2
    exact ⟨hn.mono fun t ht => (h t (hIoo t ht) x).1, hn.mono fun t ht => (h t (hIoo t ht) x).2⟩
  have dF : ∀ p ∈ Ioo 0 τmax ×ˢ (univ : Set ℝ), Function.uncurry (dTime F') p =
      Function.uncurry (dTime F) p := fun p hp => dTime_congr (hev p.1 hp.1 p.2).1
  have dT : ∀ p ∈ Ioo 0 τmax ×ˢ (univ : Set ℝ), Function.uncurry (dTime T') p =
      Function.uncurry (dTime T) p := fun p hp => dTime_congr (hev p.1 hp.1 p.2).2
  have sF : ∀ p ∈ Ioo 0 τmax ×ˢ (univ : Set ℝ), Function.uncurry (dSpace F') p =
      Function.uncurry (dSpace F) p := fun p hp => by
    show dSpace F' p.1 p.2 = dSpace F p.1 p.2
    unfold dSpace; rw [hFeq p.1 hp.1]
  have sT : ∀ p ∈ Ioo 0 τmax ×ˢ (univ : Set ℝ), Function.uncurry (dSpace T') p =
      Function.uncurry (dSpace T) p := fun p hp => by
    show dSpace T' p.1 p.2 = dSpace T p.1 p.2
    unfold dSpace; rw [hTeq p.1 hp.1]
  have s2F : ∀ p ∈ Ioo 0 τmax ×ˢ (univ : Set ℝ), Function.uncurry (dSpace2 F') p =
      Function.uncurry (dSpace2 F) p := fun p hp => by
    show dSpace2 F' p.1 p.2 = dSpace2 F p.1 p.2
    unfold dSpace2; rw [hFeq p.1 hp.1]
  have s2T : ∀ p ∈ Ioo 0 τmax ×ˢ (univ : Set ℝ), Function.uncurry (dSpace2 T') p =
      Function.uncurry (dSpace2 T) p := fun p hp => by
    show dSpace2 T' p.1 p.2 = dSpace2 T p.1 p.2
    unfold dSpace2; rw [hTeq p.1 hp.1]
  refine
    { pos_time := hsol.pos_time
      initial_F := fun X => by
        rw [(h 0 ⟨le_rfl, hsol.pos_time⟩ X).1, hsol.initial_F]
      initial_T := fun X => by
        rw [(h 0 ⟨le_rfl, hsol.pos_time⟩ X).2, hsol.initial_T]
      cont_F := hsol.cont_F.congr fun p hp => (h p.1 hp.1 p.2).1
      cont_T := hsol.cont_T.congr fun p hp => (h p.1 hp.1 p.2).2
      diffTime_F := fun τ hτ X =>
        (hsol.diffTime_F τ hτ X).congr_of_eventuallyEq (hev τ hτ X).1
      diffTime_T := fun τ hτ X =>
        (hsol.diffTime_T τ hτ X).congr_of_eventuallyEq (hev τ hτ X).2
      contDiffSpace_F := fun τ hτ => by rw [hFeq τ hτ]; exact hsol.contDiffSpace_F τ hτ
      contDiffSpace_T := fun τ hτ => by rw [hTeq τ hτ]; exact hsol.contDiffSpace_T τ hτ
      contDeriv_F := ⟨hsol.contDeriv_F.1.congr dF, hsol.contDeriv_F.2.1.congr sF,
        hsol.contDeriv_F.2.2.congr s2F⟩
      contDeriv_T := ⟨hsol.contDeriv_T.1.congr dT, hsol.contDeriv_T.2.1.congr sT,
        hsol.contDeriv_T.2.2.congr s2T⟩
      pde_F := fun τ hτ X => by
        have h1 := hsol.pde_F τ hτ X
        have e1 : dTime F' τ X = dTime F τ X := dTime_congr (hev τ hτ X).1
        have e2 : dSpace2 F' τ X = dSpace2 F τ X := by unfold dSpace2; rw [hFeq τ hτ]
        rw [e1, e2, (h τ (hIoo τ hτ) X).1, (h τ (hIoo τ hτ) X).2]
        exact h1
      pde_T := fun τ hτ X => by
        have h1 := hsol.pde_T τ hτ X
        have e1 : dTime T' τ X = dTime T τ X := dTime_congr (hev τ hτ X).2
        have e2 : dSpace2 T' τ X = dSpace2 T τ X := by unfold dSpace2; rw [hTeq τ hτ]
        rw [e1, e2, (h τ (hIoo τ hτ) X).1, (h τ (hIoo τ hτ) X).2]
        exact h1
      bounded := fun τ' hτ' => by
        obtain ⟨M, hM⟩ := hsol.bounded τ' hτ'
        refine ⟨M, fun τ hτ X => ?_⟩
        have hτ'' : τ ∈ Ico 0 τmax := ⟨hτ.1, lt_of_le_of_lt hτ.2 hτ'.2⟩
        rw [(h τ hτ'' X).1, (h τ hτ'' X).2]
        exact hM τ hτ X }

/-- The time derivative of a backward-shifted function. -/
lemma dTime_shift_sub (u : ℝ → ℝ → ℝ) (a s y : ℝ) :
    dTime (fun r y => u (r - a) y) s y = dTime u (s - a) y := by
  unfold dTime
  exact deriv_comp_sub_const (f := fun r => u r y) a s

/-- **Gluing.** A solution on `[0, τ₁)` and a solution started at time `a < τ₁` from its state,
agreeing on `[a, τ₁)`, glue to a solution on `[0, a + τ₂)`. -/
theorem IsClassicalSolution.glue {τ₁ τ₂ a : ℝ} {F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ}
    (h₁ : IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁) (ha : a ∈ Ico 0 τ₁)
    (h₂ : IsClassicalSolution ν g (F₁ a) (T₁ a) τ₂ F₂ T₂) (hext : τ₁ < a + τ₂)
    (hagree : ∀ t ∈ Ico a τ₁, ∀ x, F₂ (t - a) x = F₁ t x ∧ T₂ (t - a) x = T₁ t x) :
    IsClassicalSolution ν g F₀ T₀ (a + τ₂)
      (fun t x => if t < τ₁ then F₁ t x else F₂ (t - a) x)
      (fun t x => if t < τ₁ then T₁ t x else T₂ (t - a) x) := by
  set G : ℝ → ℝ → ℝ := fun t x => if t < τ₁ then F₁ t x else F₂ (t - a) x with hGdef
  set K : ℝ → ℝ → ℝ := fun t x => if t < τ₁ then T₁ t x else T₂ (t - a) x with hKdef
  have hτ₂ := h₂.pos_time
  have hG1 : ∀ t, t < τ₁ → ∀ x, G t x = F₁ t x := fun t ht x => by simp [hGdef, ht]
  have hK1 : ∀ t, t < τ₁ → ∀ x, K t x = T₁ t x := fun t ht x => by simp [hKdef, ht]
  have hG2 : ∀ t, a < t → ∀ x, G t x = F₂ (t - a) x := by
    intro t ht x
    by_cases h : t < τ₁
    · rw [hG1 t h x, (hagree t ⟨ht.le, h⟩ x).1]
    · simp [hGdef, h]
  have hK2 : ∀ t, a < t → ∀ x, K t x = T₂ (t - a) x := by
    intro t ht x
    by_cases h : t < τ₁
    · rw [hK1 t h x, (hagree t ⟨ht.le, h⟩ x).2]
    · simp [hKdef, h]
  -- the two open regions
  have hU1 : IsOpen {q : ℝ × ℝ | q.1 < τ₁} := isOpen_lt continuous_fst continuous_const
  have hU2 : IsOpen {q : ℝ × ℝ | a < q.1} := isOpen_lt continuous_const continuous_fst
  have hcover : ∀ t : ℝ, t < τ₁ ∨ a < t := fun t => by
    rcases lt_or_ge t τ₁ with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_lt_of_le ha.2 h)
  have hmap : Continuous fun q : ℝ × ℝ => ((q.1 - a, q.2) : ℝ × ℝ) := by fun_prop
  -- time derivatives coincide locally
  have dG1 : ∀ t, 0 < t → t < τ₁ → ∀ x, dTime G t x = dTime F₁ t x := fun t _ ht x =>
    dTime_congr ((eventually_lt_nhds ht).mono fun r hr => hG1 r hr x)
  have dK1 : ∀ t, 0 < t → t < τ₁ → ∀ x, dTime K t x = dTime T₁ t x := fun t _ ht x =>
    dTime_congr ((eventually_lt_nhds ht).mono fun r hr => hK1 r hr x)
  have dG2 : ∀ t, a < t → ∀ x, dTime G t x = dTime F₂ (t - a) x := fun t ht x => by
    rw [dTime_congr ((eventually_gt_nhds ht).mono fun r hr => hG2 r hr x)]
    exact dTime_shift_sub F₂ a t x
  have dK2 : ∀ t, a < t → ∀ x, dTime K t x = dTime T₂ (t - a) x := fun t ht x => by
    rw [dTime_congr ((eventually_gt_nhds ht).mono fun r hr => hK2 r hr x)]
    exact dTime_shift_sub T₂ a t x
  have sG1 : ∀ t, t < τ₁ → G t = F₁ t := fun t ht => funext fun x => hG1 t ht x
  have sK1 : ∀ t, t < τ₁ → K t = T₁ t := fun t ht => funext fun x => hK1 t ht x
  have sG2 : ∀ t, a < t → G t = F₂ (t - a) := fun t ht => funext fun x => hG2 t ht x
  have sK2 : ∀ t, a < t → K t = T₂ (t - a) := fun t ht => funext fun x => hK2 t ht x
  have hI2 : ∀ t ∈ Ioo 0 (a + τ₂), a < t → t - a ∈ Ioo 0 τ₂ := fun t ht hat =>
    ⟨by linarith, by linarith [ht.2]⟩
  -- a generic continuity principle on the open strip
  have strip : ∀ (D : ℝ → ℝ → ℝ) (D₁ D₂ : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry D₁) (Ioo 0 τ₁ ×ˢ univ) →
      ContinuousOn (Function.uncurry D₂) (Ioo 0 τ₂ ×ˢ univ) →
      (∀ t, 0 < t → t < τ₁ → ∀ x, D t x = D₁ t x) →
      (∀ t, a < t → t < a + τ₂ → ∀ x, D t x = D₂ (t - a) x) →
      ContinuousOn (Function.uncurry D) (Ioo 0 (a + τ₂) ×ˢ univ) := by
    intro D D₁ D₂ c₁ c₂ e₁ e₂ p hp
    refine ContinuousAt.continuousWithinAt ?_
    rcases hcover p.1 with h | h
    · have hp1 : p ∈ Ioo 0 τ₁ ×ˢ (univ : Set ℝ) := ⟨⟨hp.1.1, h⟩, mem_univ _⟩
      have hc := c₁.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp1)
      refine hc.congr ?_
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp1] with q hq
      exact (e₁ q.1 hq.1.1 hq.1.2 q.2).symm
    · have hp2 : ((p.1 - a, p.2) : ℝ × ℝ) ∈ Ioo 0 τ₂ ×ˢ (univ : Set ℝ) :=
        ⟨hI2 p.1 hp.1 h, mem_univ _⟩
      have hc := (c₂.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp2)).comp
        (f := fun q : ℝ × ℝ => ((q.1 - a, q.2) : ℝ × ℝ)) hmap.continuousAt
      refine hc.congr ?_
      have hnb : {q : ℝ × ℝ | a < q.1 ∧ q.1 < a + τ₂} ∈ 𝓝 p :=
        (hU2.inter (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨h, hp.1.2⟩
      filter_upwards [hnb] with q hq
      exact (e₂ q.1 hq.1 hq.2 q.2).symm
  -- continuity up to time zero
  have contU : ∀ (D D₁ D₂ : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry D₁) (Ico 0 τ₁ ×ˢ univ) →
      ContinuousOn (Function.uncurry D₂) (Ico 0 τ₂ ×ˢ univ) →
      (∀ t, t < τ₁ → ∀ x, D t x = D₁ t x) → (∀ t, a < t → ∀ x, D t x = D₂ (t - a) x) →
      ContinuousOn (Function.uncurry D) (Ico 0 (a + τ₂) ×ˢ univ) := by
    intro D D₁ D₂ c₁ c₂ e₁ e₂ p hp
    rcases hcover p.1 with h | h
    · rw [← continuousWithinAt_inter (hU1.mem_nhds h)]
      have hc : ContinuousWithinAt (Function.uncurry D₁)
          (Ico 0 (a + τ₂) ×ˢ univ ∩ {q : ℝ × ℝ | q.1 < τ₁}) p :=
        (c₁ p ⟨⟨hp.1.1, h⟩, mem_univ _⟩).mono fun q hq => ⟨⟨hq.1.1.1, hq.2⟩, mem_univ _⟩
      exact hc.congr (fun q hq => e₁ q.1 hq.2 q.2) (e₁ p.1 h p.2)
    · rw [← continuousWithinAt_inter (hU2.mem_nhds h)]
      have hmt : MapsTo (fun q : ℝ × ℝ => ((q.1 - a, q.2) : ℝ × ℝ))
          (Ico 0 (a + τ₂) ×ˢ univ ∩ {q : ℝ × ℝ | a < q.1}) (Ico 0 τ₂ ×ˢ univ) :=
        fun q hq => ⟨⟨by linarith [hq.2.out], by linarith [hq.1.1.2]⟩, mem_univ _⟩
      have hc := (c₂.comp hmap.continuousOn hmt) p ⟨hp, h⟩
      exact hc.congr (fun q hq => e₂ q.1 hq.2 q.2) (e₂ p.1 h p.2)
  refine
    { pos_time := by linarith [ha.1]
      initial_F := fun X => by rw [hG1 0 (lt_of_le_of_lt ha.1 ha.2) X, h₁.initial_F]
      initial_T := fun X => by rw [hK1 0 (lt_of_le_of_lt ha.1 ha.2) X, h₁.initial_T]
      cont_F := contU G F₁ F₂ h₁.cont_F h₂.cont_F hG1 hG2
      cont_T := contU K T₁ T₂ h₁.cont_T h₂.cont_T hK1 hK2
      diffTime_F := fun τ hτ X => ?_
      diffTime_T := fun τ hτ X => ?_
      contDiffSpace_F := fun τ hτ => ?_
      contDiffSpace_T := fun τ hτ => ?_
      contDeriv_F := ⟨?_, ?_, ?_⟩
      contDeriv_T := ⟨?_, ?_, ?_⟩
      pde_F := fun τ hτ X => ?_
      pde_T := fun τ hτ X => ?_
      bounded := fun τ' hτ' => ?_ }
  · rcases hcover τ with h | h
    · exact (h₁.diffTime_F τ ⟨hτ.1, h⟩ X).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun r hr => hG1 r hr X)
    · have hd := (h₂.diffTime_F (τ - a) (hI2 τ hτ h) X).hasDerivAt.comp τ
        ((hasDerivAt_id' τ).sub_const a)
      exact hd.differentiableAt.congr_of_eventuallyEq
        ((eventually_gt_nhds h).mono fun r hr => hG2 r hr X)
  · rcases hcover τ with h | h
    · exact (h₁.diffTime_T τ ⟨hτ.1, h⟩ X).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun r hr => hK1 r hr X)
    · have hd := (h₂.diffTime_T (τ - a) (hI2 τ hτ h) X).hasDerivAt.comp τ
        ((hasDerivAt_id' τ).sub_const a)
      exact hd.differentiableAt.congr_of_eventuallyEq
        ((eventually_gt_nhds h).mono fun r hr => hK2 r hr X)
  · rcases hcover τ with h | h
    · rw [sG1 τ h]; exact h₁.contDiffSpace_F τ ⟨hτ.1, h⟩
    · rw [sG2 τ h]; exact h₂.contDiffSpace_F (τ - a) (hI2 τ hτ h)
  · rcases hcover τ with h | h
    · rw [sK1 τ h]; exact h₁.contDiffSpace_T τ ⟨hτ.1, h⟩
    · rw [sK2 τ h]; exact h₂.contDiffSpace_T (τ - a) (hI2 τ hτ h)
  · exact strip (dTime G) (dTime F₁) (dTime F₂) h₁.contDeriv_F.1 h₂.contDeriv_F.1
      (fun t h0 ht x => dG1 t h0 ht x) (fun t ht _ x => dG2 t ht x)
  · exact strip (dSpace G) (dSpace F₁) (dSpace F₂) h₁.contDeriv_F.2.1 h₂.contDeriv_F.2.1
      (fun t _ ht x => by unfold dSpace; rw [sG1 t ht]) (fun t ht _ x => by unfold dSpace; rw [sG2 t ht])
  · exact strip (dSpace2 G) (dSpace2 F₁) (dSpace2 F₂) h₁.contDeriv_F.2.2 h₂.contDeriv_F.2.2
      (fun t _ ht x => by unfold dSpace2; rw [sG1 t ht])
      (fun t ht _ x => by unfold dSpace2; rw [sG2 t ht])
  · exact strip (dTime K) (dTime T₁) (dTime T₂) h₁.contDeriv_T.1 h₂.contDeriv_T.1
      (fun t h0 ht x => dK1 t h0 ht x) (fun t ht _ x => dK2 t ht x)
  · exact strip (dSpace K) (dSpace T₁) (dSpace T₂) h₁.contDeriv_T.2.1 h₂.contDeriv_T.2.1
      (fun t _ ht x => by unfold dSpace; rw [sK1 t ht]) (fun t ht _ x => by unfold dSpace; rw [sK2 t ht])
  · exact strip (dSpace2 K) (dSpace2 T₁) (dSpace2 T₂) h₁.contDeriv_T.2.2 h₂.contDeriv_T.2.2
      (fun t _ ht x => by unfold dSpace2; rw [sK1 t ht])
      (fun t ht _ x => by unfold dSpace2; rw [sK2 t ht])
  · rcases hcover τ with h | h
    · have e : dSpace2 G τ X = dSpace2 F₁ τ X := by unfold dSpace2; rw [sG1 τ h]
      rw [dG1 τ hτ.1 h X, e, hG1 τ h X, hK1 τ h X]
      exact h₁.pde_F τ ⟨hτ.1, h⟩ X
    · have e : dSpace2 G τ X = dSpace2 F₂ (τ - a) X := by unfold dSpace2; rw [sG2 τ h]
      rw [dG2 τ h X, e, hG2 τ h X, hK2 τ h X]
      exact h₂.pde_F (τ - a) (hI2 τ hτ h) X
  · rcases hcover τ with h | h
    · have e : dSpace2 K τ X = dSpace2 T₁ τ X := by unfold dSpace2; rw [sK1 τ h]
      rw [dK1 τ hτ.1 h X, e, hG1 τ h X, hK1 τ h X]
      exact h₁.pde_T τ ⟨hτ.1, h⟩ X
    · have e : dSpace2 K τ X = dSpace2 T₂ (τ - a) X := by unfold dSpace2; rw [sK2 τ h]
      rw [dK2 τ h X, e, hG2 τ h X, hK2 τ h X]
      exact h₂.pde_T (τ - a) (hI2 τ hτ h) X
  · -- bounds: `F₁` up to the midpoint `c` of `[a, τ₁)`, `F₂` afterwards
    set c := (a + τ₁) / 2 with hc
    have hac : a < c := by rw [hc]; linarith [ha.2]
    have hcτ : c < τ₁ := by rw [hc]; linarith [ha.2]
    obtain ⟨M₁, hM₁⟩ := h₁.bounded c ⟨by linarith [ha.1], hcτ⟩
    by_cases hτa : τ' ≤ a
    · refine ⟨M₁, fun τ hτ X => ?_⟩
      have hτc : τ ≤ c := by linarith [hτ.2]
      rw [hG1 τ (by linarith) X, hK1 τ (by linarith) X]
      exact hM₁ τ ⟨hτ.1, hτc⟩ X
    · push Not at hτa
      obtain ⟨M₂, hM₂⟩ := h₂.bounded (τ' - a) ⟨by linarith, by linarith [hτ'.2]⟩
      refine ⟨max M₁ M₂, fun τ hτ X => ?_⟩
      by_cases hτc : τ ≤ c
      · rw [hG1 τ (by linarith) X, hK1 τ (by linarith) X]
        obtain ⟨b1, b2⟩ := hM₁ τ ⟨hτ.1, hτc⟩ X
        exact ⟨le_trans b1 (le_max_left _ _), le_trans b2 (le_max_left _ _)⟩
      · push Not at hτc
        rw [hG2 τ (by linarith) X, hK2 τ (by linarith) X]
        obtain ⟨b1, b2⟩ := hM₂ (τ - a) ⟨by linarith, by linarith [hτ.2]⟩ X
        exact ⟨le_trans b1 (le_max_right _ _), le_trans b2 (le_max_right _ _)⟩

end ThermoBlowup
