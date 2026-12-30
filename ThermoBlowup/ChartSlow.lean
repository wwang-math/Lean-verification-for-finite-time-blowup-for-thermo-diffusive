/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.HotChartForms

/-!
# The slow quantities of a chart trajectory at one time

For a chart trajectory with large `β(s₀)` which satisfies the gauge `(H1)`, all slowly varying quantities are smaller than any
fixed `η` at every time (`chart_slowAt`): the speed `e = β_s/β`, `|b|`, `|h|`, `|c|` and `ε = e + Aμ`. `strip_right_endpoint` passes a
bound between two moving cuts to the last time of the interval.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-- The slow quantities of the chart at the time `s` are at most `η`; `K` is positive and bounded, `β ≥ 5`, `log β ≥ 1`, the chart is
nonsingular (`2𝒲̇ ≤ pB`), `B ≥ 7β log β`, and the facts about the reference profile at `β(s)` hold. -/
structure SlowAt (ν : ℝ) (ρ : ℕ) (Kplus η : ℝ) (y : ChartTraj) (s : ℝ) : Prop where
  cold : ColdFacts canonK canonK' ν 7 (y.β s)
  β5 : 5 ≤ y.β s
  logβ : 1 ≤ Real.log (y.β s)
  K0 : 0 < y.K s
  K1 : y.K s ≤ Kplus
  e0 : 0 ≤ (y.state s).speedE ν ρ
  e1 : (y.state s).speedE ν ρ ≤ η
  b1 : |(y.state s).b| ≤ η
  h1 : |y.h s| ≤ η
  c1 : |y.cVel ν s| ≤ η
  ε0 : 0 ≤ (y.state s).eps ν ρ
  ε1 : (y.state s).eps ν ρ ≤ η
  BW : 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s)
  B7 : 7 * y.β s * Real.log (y.β s) ≤ chartB ρ (y.β s) (y.K s)

namespace SlowAt

variable {ν : ℝ} {ρ : ℕ} {Kplus η : ℝ} {y : ChartTraj} {s : ℝ}

lemma β0 (h : SlowAt ν ρ Kplus η y s) : 0 < y.β s := by linarith [h.β5]

lemma P8 (h : SlowAt ν ρ Kplus η y s) : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s) := h.cold.hPb

lemma P0 (h : SlowAt ν ρ Kplus η y s) : 0 < Dyn.refP ν (y.β s) := lt_of_lt_of_le (by norm_num) h.P8

lemma Pβ (h : SlowAt ν ρ Kplus η y s) : y.β s ≤ Dyn.refP ν (y.β s) := h.cold.hPβ

lemma a5 (h : SlowAt ν ρ Kplus η y s) : (50000 : ℝ) ≤ refA ν (y.β s) := h.cold.ha

lemma B0 (h : SlowAt ν ρ Kplus η y s) : 0 < chartB ρ (y.β s) (y.K s) := by
  have h1 : 0 < 7 * y.β s * Real.log (y.β s) := mul_pos (mul_pos (by norm_num) h.β0) (by linarith [h.logβ])
  linarith [h.B7]

/-- `a² ≤ P_b`. -/
lemma a2P (h : SlowAt ν ρ Kplus η y s) : refA ν (y.β s) ^ 2 ≤ Dyn.refP ν (y.β s) := by
  have ha := h.a5
  have hP4 : refA ν (y.β s) ^ 4 / 384 ≤ Dyn.refP ν (y.β s) := Pstar_ge_pow4 (by linarith)
  have h2 : 384 ≤ refA ν (y.β s) ^ 2 := by nlinarith
  have e4 : refA ν (y.β s) ^ 4 = refA ν (y.β s) ^ 2 * refA ν (y.β s) ^ 2 := by ring
  nlinarith [sq_nonneg (refA ν (y.β s))]

/-- `|a_eff| ≤ 2√P_b`. -/
lemma aeff_le (h : SlowAt ν ρ Kplus η y s) (hη : η ≤ 1) : |y.aEff ν s| ≤ 2 * √(Dyn.refP ν (y.β s)) := by
  have ha := h.a5
  have h1 : refA ν (y.β s) ≤ √(Dyn.refP ν (y.β s)) := (Real.le_sqrt (by linarith) h.P0.le).mpr h.a2P
  have h2 := h.c1.trans hη
  show |refA ν (y.β s) + y.cVel ν s| ≤ _
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2]

end SlowAt

/-- **The slow quantities along a chart trajectory are small** once `β(s₀)` is large. -/
theorem chart_slowAt {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng : PosPoly) {η : ℝ} (hη : 0 < η) (βmin : ℝ) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧ 5 ≤ βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        βstar ≤ y.β s₀ → ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s ∧ SlowAt ν ρ Kplus η y s := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hη1 : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β5, -, h5⟩ := posPoly_prod_small Ng M₀ 0 1 (by norm_num) (κ := pExp ρ - 1) (η := min η 1) (by linarith) hη1
  obtain ⟨β6, -, h6⟩ := posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 (by norm_num) (κ := pExp ρ) (η := η / 2)
    (by linarith) (by positivity)
  obtain ⟨β7, -, h7⟩ := poly_rpow_small (16 * Real.exp 7) 3 (κ := ν⁻¹) (η := η / 16) (inv_pos.mpr hν0) (by positivity)
  obtain ⟨βB, -, hBB⟩ := chartB_ge_seven hρ hKp
  refine ⟨max (max βmin 5) (max (max βC β5) (max (max β6 β7) (max βB (max (Real.exp 1) (8 * (ρ : ℝ) * Kplus))))),
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 s hs
  have hβ₀ : 0 < y.β s₀ := by
    have : (5 : ℝ) ≤ y.β s₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβs₀
    linarith
  have hmono := beta_mono hctx hβ₀ (fun s hs => (hH1 s hs).2.2.1)
  have hβs := hβs₀.trans (hmono s hs)
  refine ⟨hβs, ?_⟩
  simp only [max_le_iff] at hβs
  obtain ⟨⟨-, b5⟩, ⟨bC, b5'⟩, ⟨b6, b7⟩, bB, bE, b8⟩ := hβs
  obtain ⟨hK1, hK2, he0, he1, hbhc⟩ := hH1 s hs
  have Fc := hC (y.β s) bC ν hνI
  have ha50 : (50000 : ℝ) ≤ refA ν (y.β s) := Fc.ha
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have hβ0 : 0 < y.β s := by linarith
  have hK0 : 0 < y.K s := by linarith
  have hlog1 : 1 ≤ Real.log (y.β s) := by
    have h := Real.log_le_log (Real.exp_pos 1) bE
    rwa [Real.log_exp] at h
  -- the phase quantities
  have hg : |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤ min η 1 := by
    have h := h5 (y.β s) b5' _ ha1 Fc.halog
    have e : Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) =
        Ng.eval (refA ν (y.β s)) * M₀.eval (refA ν (y.β s)) * (1 * refA ν (y.β s) ^ 0) * (y.β s) ^ (-(pExp ρ - 1)) := by
      unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
    exact (hbhc.trans_eq e).trans h
  have hbη : |(y.state s).b| ≤ min η 1 := by linarith [abs_nonneg (y.h s), abs_nonneg (y.cVel ν s)]
  have hhη : |y.h s| ≤ min η 1 := by linarith [abs_nonneg (y.state s).b, abs_nonneg (y.cVel ν s)]
  have hcη : |y.cVel ν s| ≤ min η 1 := by linarith [abs_nonneg (y.state s).b, abs_nonneg (y.h s)]
  -- the speed
  have heη : (y.state s).speedE ν ρ ≤ η / 2 := by
    have h := h6 (y.β s) b6 _ ha1 Fc.halog
    rw [PosPoly.eval_const, pow_zero, mul_one, mul_one, mul_one] at h
    exact he1.trans h
  -- `μ ≤ η/16`
  have hμ0 : 0 < refMu ν (y.β s) := Fc.hmu
  have hμη : refMu ν (y.β s) ≤ η / 16 := by
    have hμP : refMu ν (y.β s) * Dyn.refP ν (y.β s) ≤
        16 * Real.exp 7 * refA ν (y.β s) ^ 3 * (y.β s) ^ (1 - 1 / ν) := Fc.hmuP
    have hPb : y.β s ≤ Dyn.refP ν (y.β s) := Fc.hPβ
    have h1 : refMu ν (y.β s) * y.β s ≤ 16 * Real.exp 7 * refA ν (y.β s) ^ 3 * (y.β s) ^ (1 - 1 / ν) :=
      (mul_le_mul_of_nonneg_left hPb hμ0.le).trans hμP
    have e : (y.β s) ^ (1 - 1 / ν) = y.β s * (y.β s) ^ (-(ν⁻¹)) := by
      rw [show (1 : ℝ) - 1 / ν = 1 + (-(ν⁻¹)) by rw [one_div]; ring, Real.rpow_add hβ0, Real.rpow_one]
    rw [e] at h1
    have h2 : refMu ν (y.β s) ≤ 16 * Real.exp 7 * refA ν (y.β s) ^ 3 * (y.β s) ^ (-(ν⁻¹)) := by
      refine le_of_mul_le_mul_right ?_ hβ0
      linarith
    exact h2.trans (h7 (y.β s) b7 _ (by linarith) Fc.halog)
  have hA8 : Real.exp (2 * y.h s) ≤ 8 :=
    (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hhη.trans (min_le_right _ _))).2])).trans exp_two_le_eight
  have heps : (y.state s).eps ν ρ = (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) := rfl
  have hAμ : Real.exp (2 * y.h s) * refMu ν (y.β s) ≤ 8 * (η / 16) :=
    mul_le_mul hA8 hμη hμ0.le (by norm_num)
  have hAμ0 : 0 ≤ Real.exp (2 * y.h s) * refMu ν (y.β s) := mul_nonneg (Real.exp_pos _).le hμ0.le
  exact
    { cold := Fc, β5 := b5, logβ := hlog1, K0 := hK0, K1 := hK2, e0 := he0, e1 := by linarith
      b1 := hbη.trans (min_le_left _ _), h1 := hhη.trans (min_le_left _ _), c1 := hcη.trans (min_le_left _ _)
      ε0 := by rw [heps]; linarith
      ε1 := by rw [heps]; linarith
      BW := two_calWdot_le hρ bE hK0 hK2 b8
      B7 := hBB (y.β s) bB (y.K s) hK0 hK2 }

/-- The moving cut `x_k = 1 + (k log P − c₀)/P` is nondecreasing in `k`. -/
lemma cutPoint_mono {P k k' : ℝ} (hP : 1 ≤ P) (hk : k ≤ k') : cutPoint k P ≤ cutPoint k' P := by
  unfold cutPoint
  have hl : 0 ≤ Real.log P := Real.log_nonneg hP
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hl) (by linarith : (0 : ℝ) ≤ P)
  rw [sub_div, sub_div]
  linarith

/-- **Passage to the last time.** A bound `f ≤ g` between the two moving cuts `x_{k₁} ≤ x ≤ x_{k₂}` at all times `t ∈ [s₀, s₁)`
holds at `s₁`, when `f`, `g` are continuous. The case `k₁ = k₂` is allowed. -/
lemma strip_right_endpoint {s₀ s₁ k₁ k₂ : ℝ} (hs : s₀ < s₁) {P : ℝ → ℝ} (hPc : ContinuousOn P (Icc s₀ s₁))
    (hP : ∀ t ∈ Icc s₀ s₁, Real.exp 1 ≤ P t) {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁})
    (hg : ContinuousOn (Function.uncurry g) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁})
    (h : ∀ t ∈ Ico s₀ s₁, ∀ x ∈ Icc (cutPoint k₁ (P t)) (cutPoint k₂ (P t)), f t x ≤ g t x) :
    ∀ x ∈ Icc (cutPoint k₁ (P s₁)) (cutPoint k₂ (P s₁)), f s₁ x ≤ g s₁ x := by
  intro x hx
  have h1I : s₁ ∈ Icc s₀ s₁ := right_mem_Icc.mpr hs.le
  have hPpos : ∀ t ∈ Icc s₀ s₁, 0 < P t := fun t ht => (Real.exp_pos 1).trans_le (hP t ht)
  have hP1 : ∀ t ∈ Icc s₀ s₁, 1 ≤ P t := fun t ht =>
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans (hP t ht)
  have hlog : ∀ t ∈ Icc s₀ s₁, 1 ≤ Real.log (P t) := fun t ht => by
    have h := Real.log_le_log (Real.exp_pos 1) (hP t ht)
    rwa [Real.log_exp] at h
  obtain ⟨k, hk⟩ : ∃ k, k = (P s₁ * (x - 1) + innerC0) / Real.log (P s₁) := ⟨_, rfl⟩
  have hP0 := hPpos s₁ h1I
  have hl0 : 0 < Real.log (P s₁) := by linarith [hlog s₁ h1I]
  have hkl : k * Real.log (P s₁) = P s₁ * (x - 1) + innerC0 := by rw [hk]; field_simp
  have hkx : cutPoint k (P s₁) = x := by
    unfold cutPoint; rw [hkl]; field_simp; ring
  have hk1 : k₁ ≤ k := by
    refine le_of_mul_le_mul_right ?_ hl0
    have := hx.1
    unfold cutPoint at this
    have h2 := (div_le_iff₀ hP0).mp (show (k₁ * Real.log (P s₁) - innerC0) / P s₁ ≤ x - 1 by linarith)
    rw [hkl]; linarith
  have hk2 : k ≤ k₂ := by
    refine le_of_mul_le_mul_right ?_ hl0
    have := hx.2
    unfold cutPoint at this
    have h2 := (le_div_iff₀ hP0).mp (show x - 1 ≤ (k₂ * Real.log (P s₁) - innerC0) / P s₁ by linarith)
    rw [hkl]; linarith
  have hγ : ContinuousOn (fun t => (t, cutPoint k (P t))) (Icc s₀ s₁) := by
    refine continuousOn_id.prodMk ?_
    unfold cutPoint
    exact continuousOn_const.add (((continuousOn_const.mul (hPc.log fun t ht => (hPpos t ht).ne')).sub continuousOn_const).div
      hPc fun t ht => (hPpos t ht).ne')
  have hγm : MapsTo (fun t => (t, cutPoint k (P t))) (Icc s₀ s₁) {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁} := fun t ht => ht
  have lf := ((hf.comp hγ hγm) s₁ h1I).tendsto.mono_left (nhdsWithin_mono s₁ Ico_subset_Icc_self)
  have lg := ((hg.comp hγ hγm) s₁ h1I).tendsto.mono_left (nhdsWithin_mono s₁ Ico_subset_Icc_self)
  have ef : (Function.uncurry f ∘ fun t => (t, cutPoint k (P t))) s₁ = f s₁ x := by
    show f s₁ (cutPoint k (P s₁)) = _; rw [hkx]
  have eg : (Function.uncurry g ∘ fun t => (t, cutPoint k (P t))) s₁ = g s₁ x := by
    show g s₁ (cutPoint k (P s₁)) = _; rw [hkx]
  rw [ef] at lf
  rw [eg] at lg
  have hne : (𝓝[Ico s₀ s₁] s₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs.ne]; exact h1I
  exact le_of_tendsto_of_tendsto lf lg (eventually_nhdsWithin_of_forall fun t ht =>
    h t ht _ ⟨cutPoint_mono (hP1 t (Ico_subset_Icc_self ht)) hk1, cutPoint_mono (hP1 t (Ico_subset_Icc_self ht)) hk2⟩)

end ThermoBlowup.DynCold
