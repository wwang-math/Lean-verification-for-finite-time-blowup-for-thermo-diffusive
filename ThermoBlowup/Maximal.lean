/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Maximal classical solutions and the blowup alternative

For a `C¹` rate `g` and `C¹` data with bounded derivatives, the thermo-diffusive system has a
classical solution on a maximal interval `[0, τ*)`, and if `τ* < ∞` the solution is unbounded on
`[0, τ*) × ℝ` (`exists_maximal_solution`).

The proof extends solutions by restarting from a time close to the end (`GoodSol.extend`). The
local existence time depends only on the sup bound of the data (`local_classical_exists`), so a
solution that stays bounded can always be continued. Restarted solutions agree with the old one
on the overlap by uniqueness (`IsClassicalSolution.unique`) and glue
(`IsClassicalSolution.glue`).
-/
import ThermoBlowup.ClassicalOps
import ThermoBlowup.Maximality

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ}

/-- A classical solution on `[0, τ)` that is `C¹` data at every time. -/
def GoodSol (ν : ℝ) (g : ℝ → ℝ) (F₀ T₀ : ℝ → ℝ) (τ : ℝ) (F T : ℝ → ℝ → ℝ) : Prop :=
  IsClassicalSolution ν g F₀ T₀ τ F T ∧
    ∀ t ∈ Ico 0 τ, ∃ M₀' M₁' : ℝ, ∃ Fx Tx : ℝ → ℝ, C1Data M₀' M₁' (F t) Fx ∧
      C1Data M₀' M₁' (T t) Tx

/-- The data bound can be replaced by any bound that holds. -/
lemma C1Data.rebound {M₀ M₁ M : ℝ} {φ φ' : ℝ → ℝ} (h : C1Data M₀ M₁ φ φ')
    (hM : ∀ y, |φ y| ≤ M) : C1Data M M₁ φ φ' :=
  ⟨h.cont, h.deriv, h.cont', hM, h.bdd'⟩

/-- **Extension of a bounded good solution.** If a good solution on `[0, τ)` is bounded by `M`
and `τ₀` is a local existence time for data bounded by `M`, then it extends to a good solution
on `[0, max 0 (τ - τ₀/2) + τ₀)`. -/
theorem GoodSol.extend (hν : 0 < ν) (hg : ContDiff ℝ 1 g) {τ : ℝ} {F T : ℝ → ℝ → ℝ}
    (hs : GoodSol ν g F₀ T₀ τ F T) {M τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hloc : ∀ (M₁ : ℝ) (F₀ F₀' T₀ T₀' : ℝ → ℝ), C1Data M M₁ F₀ F₀' → C1Data M M₁ T₀ T₀' →
      ∃ F T Fx Tx : ℝ → ℝ → ℝ, IsClassicalSolution ν g F₀ T₀ τ₀ F T ∧
        Continuous (Function.uncurry F) ∧ Continuous (Function.uncurry T) ∧
        (∀ t x, |F t x| ≤ M + 1 / 2 ∧ |T t x| ≤ M + 1 / 2) ∧
        ∃ M₁', ∀ t ∈ Icc 0 τ₀, C1Data (M + 1 / 2) M₁' (F t) (Fx t) ∧
          C1Data (M + 1 / 2) M₁' (T t) (Tx t))
    (hbd : ∀ t ∈ Ico 0 τ, ∀ x, |F t x| ≤ M ∧ |T t x| ≤ M) :
    ∃ F' T' : ℝ → ℝ → ℝ, GoodSol ν g F₀ T₀ (max 0 (τ - τ₀ / 2) + τ₀) F' T' ∧
      ∀ t ∈ Ico 0 τ, ∀ x, F' t x = F t x ∧ T' t x = T t x := by
  have hτ := hs.1.pos_time
  set a := max 0 (τ - τ₀ / 2) with ha
  have ha0 : 0 ≤ a := le_max_left _ _
  have haτ : a < τ := max_lt hτ (by linarith)
  have hext : τ < a + τ₀ := by have := le_max_right 0 (τ - τ₀ / 2); linarith
  -- the data at time `a`
  obtain ⟨M₀', M₁', Fx, Tx, hFa, hTa⟩ := hs.2 a ⟨ha0, haτ⟩
  have hFa' := hFa.rebound fun y => (hbd a ⟨ha0, haτ⟩ y).1
  have hTa' := hTa.rebound fun y => (hbd a ⟨ha0, haτ⟩ y).2
  have hTa'' : C1Data M M₁' (T a) Tx := hTa'
  obtain ⟨M₁'', hFa2⟩ : ∃ M₁'', C1Data M M₁'' (F a) Fx ∧ C1Data M M₁'' (T a) Tx :=
    ⟨M₁', hFa', hTa''⟩
  obtain ⟨F₂, T₂, Fx₂, Tx₂, h₂, -, -, -, M₂', hc₂⟩ :=
    hloc M₁'' (F a) Fx (T a) Tx hFa2.1 hFa2.2
  -- uniqueness on the overlap
  have hshift := hs.1.shift ⟨ha0, haτ⟩
  have hagree : ∀ t ∈ Ico a τ, ∀ x, F₂ (t - a) x = F t x ∧ T₂ (t - a) x = T t x := by
    intro t ht x
    have hu := IsClassicalSolution.unique h₂ hshift hν hg (τ := t - a) (by linarith [ht.1])
      (by linarith [ht.2]) (by linarith [ht.2]) x
    simp only [add_sub_cancel] at hu
    exact hu
  have hglue := hs.1.glue ⟨ha0, haτ⟩ h₂ hext hagree
  refine ⟨_, _, ⟨hglue, fun t ht => ?_⟩, fun t ht x => ?_⟩
  · by_cases htτ : t < τ
    · obtain ⟨A, B, Fx', Tx', h1, h2⟩ := hs.2 t ⟨ht.1, htτ⟩
      refine ⟨A, B, Fx', Tx', ?_, ?_⟩
      · have e : (fun x => if t < τ then F t x else F₂ (t - a) x) = F t := by
          funext x; simp [htτ]
        rw [e]; exact h1
      · have e : (fun x => if t < τ then T t x else T₂ (t - a) x) = T t := by
          funext x; simp [htτ]
        rw [e]; exact h2
    · have hta : t - a ∈ Icc 0 τ₀ := ⟨by linarith [haτ, le_of_not_gt htτ], by linarith [ht.2]⟩
      obtain ⟨h1, h2⟩ := hc₂ (t - a) hta
      refine ⟨M + 1 / 2, M₂', Fx₂ (t - a), Tx₂ (t - a), ?_, ?_⟩
      · have e : (fun x => if t < τ then F t x else F₂ (t - a) x) = F₂ (t - a) := by
          funext x; simp [htτ]
        rw [e]; exact h1
      · have e : (fun x => if t < τ then T t x else T₂ (t - a) x) = T₂ (t - a) := by
          funext x; simp [htτ]
        rw [e]; exact h2
  · simp [ht.2]

lemma GoodSol.mono {τ τ' : ℝ} {F T : ℝ → ℝ → ℝ} (hs : GoodSol ν g F₀ T₀ τ F T) (h0 : 0 < τ')
    (h1 : τ' ≤ τ) : GoodSol ν g F₀ T₀ τ' F T :=
  ⟨hs.1.mono h0 h1, fun t ht => hs.2 t ⟨ht.1, lt_of_lt_of_le ht.2 h1⟩⟩

/-- **A maximal solution** with existence time `τ* ∈ (0, ∞]`: a classical solution on `[0, τ)`
for every `τ ≤ τ*`, with `C¹` data at every time, which is unbounded if `τ* < ∞`. -/
structure IsMaxSol (ν : ℝ) (g : ℝ → ℝ) (F₀ T₀ : ℝ → ℝ) (τs : EReal) (F T : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < τs
  sol : ∀ τ : ℝ, 0 < τ → (τ : EReal) ≤ τs → IsClassicalSolution ν g F₀ T₀ τ F T
  c1 : ∀ t : ℝ, 0 ≤ t → (t : EReal) < τs →
    ∃ M₀' M₁' : ℝ, ∃ Fx Tx : ℝ → ℝ, C1Data M₀' M₁' (F t) Fx ∧ C1Data M₀' M₁' (T t) Tx
  blowup : τs ≠ ⊤ → ∀ M : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τs ∧
    ∃ X, M < |F τ X| ∨ M < |T τ X|

/-- **Maximal classical solutions and the blowup alternative.** For a `C¹` rate and `C¹` data
with bounded derivatives there is a maximal solution. -/
theorem exists_maxSol (hν : 0 < ν) (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ}
    {F₀' T₀' : ℝ → ℝ} (hF : C1Data M₀ M₁ F₀ F₀') (hT : C1Data M₀ M₁ T₀ T₀') :
    ∃ (τs : EReal) (F T : ℝ → ℝ → ℝ), IsMaxSol ν g F₀ T₀ τs F T := by
  have hM₀ : 0 ≤ M₀ := le_trans (abs_nonneg _) (hF.bdd 0)
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {τ | 0 < τ ∧ ∃ F T, GoodSol ν g F₀ T₀ τ F T} :=
    ⟨_, rfl⟩
  have hSmem : ∀ τ, τ ∈ S ↔ 0 < τ ∧ ∃ F T, GoodSol ν g F₀ T₀ τ F T := fun τ => by
    rw [hSdef]; rfl
  -- a first solution
  obtain ⟨τ₀, hτ₀, hloc⟩ := local_classical_exists (ν := ν) (g := g) hν hg hM₀
  obtain ⟨F₁, T₁, Fx₁, Tx₁, h₁, -, -, -, M₁', hc₁⟩ := hloc M₁ F₀ F₀' T₀ T₀' hF hT
  have hτ₀S : τ₀ ∈ S := (hSmem τ₀).2 ⟨hτ₀, F₁, T₁, h₁, fun t ht =>
    ⟨M₀ + 1 / 2, M₁', Fx₁ t, Tx₁ t, hc₁ t (Ico_subset_Icc_self ht)⟩⟩
  -- a choice of solutions
  have hch : ∀ τ, ∃ FT : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ), τ ∈ S → GoodSol ν g F₀ T₀ τ FT.1 FT.2 := by
    intro τ
    by_cases hτ : τ ∈ S
    · obtain ⟨_, F, T, h⟩ := (hSmem τ).1 hτ
      exact ⟨(F, T), fun _ => h⟩
    · exact ⟨(fun _ _ => 0, fun _ _ => 0), fun h => absurd h hτ⟩
  choose FT hFT using hch
  have hsel : ∀ t : ℝ, ∃ τ : ℝ, (∃ τ' ∈ S, t < τ') → τ ∈ S ∧ t < τ := by
    intro t
    by_cases h : ∃ τ' ∈ S, t < τ'
    · obtain ⟨τ', h1, h2⟩ := h
      exact ⟨τ', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose σ hσ using hsel
  obtain ⟨Fm, hFm⟩ : ∃ Fm : ℝ → ℝ → ℝ, Fm = fun t x => (FT (σ t)).1 t x := ⟨_, rfl⟩
  obtain ⟨Tm, hTm⟩ : ∃ Tm : ℝ → ℝ → ℝ, Tm = fun t x => (FT (σ t)).2 t x := ⟨_, rfl⟩
  have hagree : ∀ τ ∈ S, ∀ t ∈ Ico 0 τ, ∀ x, Fm t x = (FT τ).1 t x ∧ Tm t x = (FT τ).2 t x := by
    intro τ hτ t ht x
    obtain ⟨hσS, hσt⟩ := hσ t ⟨τ, hτ, ht.2⟩
    rw [hFm, hTm]
    exact IsClassicalSolution.unique (hFT (σ t) hσS).1 (hFT τ hτ).1 hν hg ht.1 hσt ht.2 x
  have hgood : ∀ τ ∈ S, GoodSol ν g F₀ T₀ τ Fm Tm := by
    intro τ hτ
    refine ⟨(hFT τ hτ).1.congr (hagree τ hτ), fun t ht => ?_⟩
    obtain ⟨A, B, Fx, Tx, h1, h2⟩ := (hFT τ hτ).2 t ht
    have e1 : Fm t = (FT τ).1 t := funext fun x => (hagree τ hτ t ht x).1
    have e2 : Tm t = (FT τ).2 t := funext fun x => (hagree τ hτ t ht x).2
    refine ⟨A, B, Fx, Tx, ?_, ?_⟩
    · rw [e1]; exact h1
    · rw [e2]; exact h2
  have hSne : S.Nonempty := ⟨τ₀, hτ₀S⟩
  have hmono : ∀ τ ∈ S, ∀ τ', 0 < τ' → τ' ≤ τ → IsClassicalSolution ν g F₀ T₀ τ' Fm Tm :=
    fun τ hτ τ' h0 h1 => (hgood τ hτ).1.mono h0 h1
  by_cases hbdd : BddAbove S
  · obtain ⟨τs, hτs⟩ : ∃ τs, τs = sSup S := ⟨_, rfl⟩
    have hτ₀s : τ₀ ≤ τs := hτs ▸ le_csSup hbdd hτ₀S
    refine ⟨(τs : EReal), Fm, Tm, EReal.coe_pos.mpr (by linarith), fun τ hτ hτle => ?_,
      fun t ht0 htlt => ?_, fun _ M => ?_⟩
    · have hτle' : τ ≤ τs := EReal.coe_le_coe_iff.mp hτle
      rcases lt_or_eq_of_le hτle' with hlt | heq
      · rw [hτs] at hlt
        obtain ⟨τ', hτ'S, hτ'⟩ := exists_lt_of_lt_csSup hSne hlt
        exact hmono τ' hτ'S τ hτ hτ'.le
      · rw [heq]
        refine IsClassicalSolution.of_forall_lt (by linarith) fun t ht => ?_
        have h2 : t < sSup S := hτs ▸ ht.2
        obtain ⟨τ'', hτ''S, hτ''⟩ := exists_lt_of_lt_csSup hSne h2
        exact ⟨τ'', hτ'', (hgood τ'' hτ''S).1⟩
    · have h2 : t < sSup S := hτs ▸ EReal.coe_lt_coe_iff.mp htlt
      obtain ⟨τ'', hτ''S, hτ''⟩ := exists_lt_of_lt_csSup hSne h2
      exact (hgood τ'' hτ''S).2 t ⟨ht0, hτ''⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨τ₁, hτ₁, hloc₁⟩ := local_classical_exists (ν := ν) (g := g) hν hg (le_max_right M 0)
      have hlt : sSup S - τ₁ / 2 < sSup S := by linarith
      obtain ⟨τ, hτS, hτ⟩ := exists_lt_of_lt_csSup hSne hlt
      have hτle : τ ≤ sSup S := le_csSup hbdd hτS
      have hbd : ∀ t ∈ Ico 0 τ, ∀ x, |Fm t x| ≤ max M 0 ∧ |Tm t x| ≤ max M 0 := by
        intro t ht x
        have htτs : t < τs := by rw [hτs]; exact lt_of_lt_of_le ht.2 hτle
        obtain ⟨b1, b2⟩ := hcon t ht.1 (EReal.coe_lt_coe_iff.mpr htτs) x
        exact ⟨le_trans b1 (le_max_left _ _), le_trans b2 (le_max_left _ _)⟩
      obtain ⟨F', T', hgood', -⟩ := (hgood τ hτS).extend hν hg hτ₁ hloc₁ hbd
      have hm := le_max_left 0 (τ - τ₁ / 2)
      have hm' := le_max_right 0 (τ - τ₁ / 2)
      have hmem : max 0 (τ - τ₁ / 2) + τ₁ ∈ S := (hSmem _).2 ⟨by linarith, F', T', hgood'⟩
      have := le_csSup hbdd hmem
      linarith
  · refine ⟨⊤, Fm, Tm, by simp, fun τ hτ _ => ?_, fun t ht0 _ => ?_, fun h => absurd rfl h⟩
    · obtain ⟨τ', hτ'S, hτ'⟩ := not_bddAbove_iff.mp hbdd τ
      exact hmono τ' hτ'S τ hτ hτ'.le
    · obtain ⟨τ', hτ'S, hτ'⟩ := not_bddAbove_iff.mp hbdd t
      exact (hgood τ' hτ'S).2 t ⟨ht0, hτ'⟩


/-- **Maximal classical solutions and the blowup alternative.** For a `C¹` rate and `C¹` data
with bounded derivatives there are `τ* ∈ (0, ∞]` and one pair `(F, T)` that is a classical
solution on `[0, τ)` for every `τ ≤ τ*`. If `τ* < ∞`, the solution is unbounded on
`[0, τ*) × ℝ`. -/
theorem exists_maximal_solution (hν : 0 < ν) (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ}
    {F₀' T₀' : ℝ → ℝ} (hF : C1Data M₀ M₁ F₀ F₀') (hT : C1Data M₀ M₁ T₀ T₀') :
    ∃ (τs : EReal) (F T : ℝ → ℝ → ℝ), 0 < τs ∧
      (∀ τ : ℝ, 0 < τ → (τ : EReal) ≤ τs → IsClassicalSolution ν g F₀ T₀ τ F T) ∧
      (τs ≠ ⊤ → ∀ M : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τs ∧
        ∃ X, M < |F τ X| ∨ M < |T τ X|) := by
  obtain ⟨τs, F, T, h⟩ := exists_maxSol hν hg hF hT
  exact ⟨τs, F, T, h.pos, h.sol, h.blowup⟩

/-- **A solution that blows up cannot be continued.** -/
theorem IsClassicalSolution.maximal_of_unbounded {τs : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν g F₀ T₀ τs F T)
    (hblow : ∀ M : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ τ < τs ∧ ∃ X, M < |F τ X| ∨ M < |T τ X|) :
    IsMaximalClassicalSolution ν g F₀ T₀ τs F T := by
  refine ⟨hsol, fun τ' hτ' F' T' h' hagree => ?_⟩
  obtain ⟨M, hM⟩ := h'.bounded τs ⟨hsol.pos_time.le, hτ'⟩
  obtain ⟨τ, h0, hτ, X, hX⟩ := hblow M
  have e := hagree τ ⟨h0, hτ⟩ X
  have b := hM τ ⟨h0, hτ.le⟩ X
  rw [e.1, e.2] at b
  rcases hX with h | h <;> linarith [b.1, b.2]

/-- **Global existence or maximal blowup.** For a `C¹` rate and `C¹` data with bounded
derivatives, either there is a classical solution on `[0, τ)` for every `τ > 0` (a global
solution), or there is a maximal classical solution on some `[0, τ*)` which is unbounded there. -/
theorem global_or_maximal (hν : 0 < ν) (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ}
    {F₀' T₀' : ℝ → ℝ} (hF : C1Data M₀ M₁ F₀ F₀') (hT : C1Data M₀ M₁ T₀ T₀') :
    ∃ F T : ℝ → ℝ → ℝ, (∀ τ > 0, IsClassicalSolution ν g F₀ T₀ τ F T) ∨
      ∃ τs > 0, IsMaximalClassicalSolution ν g F₀ T₀ τs F T ∧
        ∀ M : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ τ < τs ∧ ∃ X, M < |F τ X| ∨ M < |T τ X| := by
  obtain ⟨τs, F, T, hpos, hsol, hblow⟩ := exists_maximal_solution hν hg hF hT
  by_cases htop : τs = ⊤
  · exact ⟨F, T, Or.inl fun τ hτ => hsol τ hτ (by rw [htop]; exact le_top)⟩
  · have hbot : τs ≠ ⊥ := ne_bot_of_gt hpos
    have heq : ((τs.toReal : ℝ) : EReal) = τs := EReal.coe_toReal htop hbot
    have hpos' : 0 < τs.toReal := by
      rw [← heq] at hpos; exact EReal.coe_pos.mp hpos
    have hb : ∀ M : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ τ < τs.toReal ∧ ∃ X, M < |F τ X| ∨ M < |T τ X| := by
      intro M
      obtain ⟨τ, h0, hτ, hX⟩ := hblow htop M
      rw [← heq] at hτ
      exact ⟨τ, h0, EReal.coe_lt_coe_iff.mp hτ, hX⟩
    exact ⟨F, T, Or.inr ⟨τs.toReal, hpos',
      (hsol τs.toReal hpos' heq.le).maximal_of_unbounded hb, hb⟩⟩

end ThermoBlowup
