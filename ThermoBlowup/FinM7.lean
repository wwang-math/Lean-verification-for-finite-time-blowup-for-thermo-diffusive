/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 7): M6-N5 — Continuity Clauses of `Dyn.VIIA.Need.centralspacev4_Fa_rows`

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this file proves BOTH continuity clauses of
`Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C` (`DynVIIA5.lean:2312`) 100% literally, and provides
the literal assembly theorem `centralspacev4_Fa_rows_of_static` yielding full
`Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C` from Track S's static bounds.
-/
import ThermoBlowup.FinM1
import ThermoBlowup.DynVIIA5
import ThermoBlowup.ExactEnvelope

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol

/-- Literal Track S static bounds of `Dyn.VIIA.Need.centralspacev4_Fa_rows PF C`. -/
def centralspacev4_Fa_rows_static {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      ∀ i ∈ centralModes,
        ‖S.psi i (refColAt ν β a)‖ ≤ N.eval a * μ * P ∧
        |S.pinCoeff i| ≤ N.eval a / P ∧
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => S.phiU i x / √P) (fun x => S.phiV i x / √P) ≤
          N.eval a

section Pack

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)

/-- M6-N5 Continuity Clauses for any `SmoothPack`:
1. `β' ↦ (PF.five β' h).psiFn i (refFaU ν β') (refFaV ν β')` is `ContinuousOn (Ici β₀)` for all `i`.
2. For any fixed `βs ≥ β₀`, `β' ↦ toX2 (refA ν βs) (phiU i) (phiV i)` is `ContinuousOn (Ici β₀)` into
   `H2Space (refA ν βs)`. -/
theorem centralspacev4_Fa_rows_cont_pack :
    ∃ β₀ : ℝ, βmin ≤ β₀ ∧
      ∀ i ∈ centralModes,
        ContinuousOn (fun β' => if h : βmin ≤ β' then
          (Φ.PF.five β' h).psiFn i (refFaU ν β') (refFaV ν β') else 0) (Ici β₀) ∧
        ∀ βs ≥ β₀,
          let as := refA ν βs
          ContinuousOn (fun β' => if h : βmin ≤ β' then
            ((R10.toLpOU as (fun x => ((Φ.PF.five β' h).phiU i x : ℂ)),
              R10.toLpOU as (fun x => ((Φ.PF.five β' h).phiV i x : ℂ))) : H2Space as) else 0)
            (Ici β₀) := by
  have hνI' := hνI Φ
  obtain ⟨β₁, -, hf', -, hw'⟩ := profile_joint hνI'
  obtain ⟨β₂, hFa_env⟩ := Fa_env hνI'
  obtain ⟨Cb, nb, β₃, _, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β₄, -, hscale⟩ := scale_locally_bounded hνI'
  obtain ⟨β₅, hβ₅, hcontM, -⟩ := modes_continuity Φ
  obtain ⟨β₆, hβ₆, hcurv_cont, -, -⟩ := curve_lemma Φ
  let B := max βmin (max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)) + 1)
  have hB_min : βmin ≤ B := le_max_left _ _
  have hB_gt : ∀ β ≥ B, β₁ < β ∧ β₂ < β ∧ β₃ < β ∧ β₄ < β ∧ β₅ < β ∧ β₆ < β ∧ Φ.modes.βs < β := by
    intro β hβ
    have h0 : max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)) < β := by
      have := (le_max_right βmin _).trans hβ; linarith
    simp only [max_lt_iff] at h0
    exact ⟨h0.1.1, h0.1.2, h0.2.1.1, h0.2.1.2, h0.2.2.1, h0.2.2.2, hβ₅.trans_lt h0.2.2.1⟩
  refine ⟨B, hB_min, fun i _ => ⟨?_, ?_⟩⟩
  · -- (1) Continuity of `β' ↦ psiFn i (refFaU ν β') (refFaV ν β')` on `Ici B`
    intro β₀ hβ₀
    obtain ⟨b1, b2, _, _, _, b6, _⟩ := hB_gt β₀ hβ₀
    obtain ⟨C, _, hC⟩ := hFa_env β₀ b2
    -- Pick a closed interval `[β₀ - δ, β₀ + δ]` inside the local envelope neighborhood and `> β₆, β₁`
    have hnb : ∀ᶠ β in 𝓝 β₀, (∃ u₁ u₂ v₁ v₂, ClassicalNeumann (refFaU ν β) u₁ u₂ ∧
        ClassicalNeumann (refFaV ν β) v₁ v₂ ∧ ∀ x ≥ 0,
          (|refFaU ν β x| ≤ C * (1 + x) ^ 4 ∧ |u₁ x| ≤ C * (1 + x) ^ 4 ∧ |u₂ x| ≤ C * (1 + x) ^ 4) ∧
          (|refFaV ν β x| ≤ C * (1 + x) ^ 4 ∧ |v₁ x| ≤ C * (1 + x) ^ 4 ∧ |v₂ x| ≤ C * (1 + x) ^ 4) ∧
          (|refFaDotU ν β x| ≤ C * (1 + x) ^ 4 ∧ |refFaDotV ν β x| ≤ C * (1 + x) ^ 4) ∧
          |refF0U ν β x| ≤ C * (1 + x) ^ 4) ∧ β₁ < β ∧ β₆ < β :=
      (hC.and (Ioi_mem_nhds b1)).and (Ioi_mem_nhds b6) |>.mono fun _ ⟨⟨q1, q2⟩, q3⟩ => ⟨q1, q2, q3⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnb
    let s₀ := β₀ - δ / 2
    let S := β₀ + δ / 2
    have hlt : s₀ < S := by dsimp only [s₀, S]; linarith
    have hsub_ball : ∀ t ∈ Icc s₀ S, dist t β₀ < δ := fun t ht => by
      dsimp only [s₀, S] at ht
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hmeas : ∀ t ∈ Icc s₀ S, Measurable (refFaU ν t) ∧ Measurable (refFaV ν t) := fun t ht => by
      have ht1 : β₁ < t := (hball (hsub_ball t ht)).2.1
      have hcu : Continuous (refFaU ν t) := by
        have hc1 : ContinuousOn (fun x => refFaU ν t x) (Ici 0) := by
          have hfp := (hf'.1.comp (continuousOn_const.prodMk continuousOn_id)
            (fun x hx => ⟨ht1, hx⟩))
          exact (continuousOn_id.mul hfp).neg
        have hc2 : ContinuousOn (fun x => refFaU ν t x) (Iic 0) := by
          have hcomp := hc1.comp continuous_neg.continuousOn
            (fun x hx => Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hx)))
          refine hcomp.congr fun x hx => ?_
          unfold refFaU Dyn.profF'
          have hxle : x ≤ 0 := Set.mem_Iic.mp hx
          by_cases hx0 : x = 0
          · subst hx0; simp
          · have hneg : ¬ (0 ≤ x) := not_le.mpr (lt_of_le_of_ne hxle hx0)
            have hpos : 0 ≤ -x := neg_nonneg.mpr hxle
            simp only [Function.comp_apply, hpos, hneg, ↓reduceIte]; ring
        rw [← continuousOn_univ, ← Iic_union_Ici]
        exact hc2.union_of_isClosed hc1 isClosed_Iic isClosed_Ici
      have hcv : Continuous (refFaV ν t) := by
        have hc1 : ContinuousOn (fun x => refFaV ν t x) (Ici 0) := by
          have hwp := (hw'.1.comp (continuousOn_const.prodMk continuousOn_id)
            (fun x hx => ⟨ht1, hx⟩))
          exact ((continuousOn_id.mul hwp).neg).sub continuousOn_const
        have hc2 : ContinuousOn (fun x => refFaV ν t x) (Iic 0) := by
          have hcomp := hc1.comp continuous_neg.continuousOn
            (fun x hx => Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hx)))
          refine hcomp.congr fun x hx => ?_
          unfold refFaV Dyn.profW'
          have hxle : x ≤ 0 := Set.mem_Iic.mp hx
          by_cases hx0 : x = 0
          · subst hx0; simp
          · have hneg : ¬ (0 ≤ x) := not_le.mpr (lt_of_le_of_ne hxle hx0)
            have hpos : 0 ≤ -x := neg_nonneg.mpr hxle
            simp only [Function.comp_apply, hpos, hneg, ↓reduceIte]; ring
        rw [← continuousOn_univ, ← Iic_union_Ici]
        exact hc2.union_of_isClosed hc1 isClosed_Iic isClosed_Ici
      exact ⟨hcu.measurable, hcv.measurable⟩
    have hpt : ∀ x ≥ 0, ContinuousOn (fun t => refFaU ν t x) (Icc s₀ S) ∧
        ContinuousOn (fun t => refFaV ν t x) (Icc s₀ S) := fun x hx => by
      have hfp : ContinuousOn (fun t => Dyn.profF' ν t x) (Icc s₀ S) :=
        hf'.1.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨(hball (hsub_ball t ht)).2.1, hx⟩)
      have hwp : ContinuousOn (fun t => Dyn.profW' ν t x) (Icc s₀ S) :=
        hw'.1.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨(hball (hsub_ball t ht)).2.1, hx⟩)
      exact ⟨(continuousOn_const.mul hfp).neg, ((continuousOn_const.mul hwp).neg).sub continuousOn_const⟩
    have henv : ∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
        |refFaU ν t x| + |refFaV ν t x| ≤ M * (1 + x) ^ k := by
      refine ⟨2 * C, 4, fun t ht x hx => ?_⟩
      obtain ⟨_, _, _, _, _, _, hbd⟩ := (hball (hsub_ball t ht)).1
      linarith [(hbd x hx).1.1, (hbd x hx).2.1.1]
    have hcont_Icc := (hcurv_cont s₀ S id hlt continuousOn_id
      (fun t ht => (hball (hsub_ball t ht)).2.2) (refFaU ν) (refFaV ν) hmeas hpt henv i).1
    have hmem_nhds : Icc s₀ S ∈ 𝓝 β₀ := Icc_mem_nhds (by dsimp only [s₀]; linarith) (by dsimp only [S]; linarith)
    exact (hcont_Icc.continuousAt hmem_nhds).continuousWithinAt
  · -- (2) Continuity of `β' ↦ toX2 as (phiU i) (phiV i)` in `H2Space as` on `Ici B`
    intro βs hβs
    dsimp only
    intro β₀ hβ₀
    have hβs_min : βmin ≤ βs := hB_min.trans hβs
    have has : 0 < refA ν βs := (Φ.PF.coupled βs hβs_min).ha
    obtain ⟨_, _, b3, b4, b5, _, hbs⟩ := hB_gt β₀ hβ₀
    obtain ⟨A', _, hA'⟩ := hscale β₀ b4 Cb nb 1
    let u : ℝ → ℝ → ℝ := fun β' x => if h : βmin ≤ β' then (Φ.PF.five β' h).phiU i x else 0
    let v : ℝ → ℝ → ℝ := fun β' x => if h : βmin ≤ β' then (Φ.PF.five β' h).phiV i x else 0
    have hβ₀_min : βmin ≤ β₀ := hB_min.trans hβ₀
    have hnear : ∀ᶠ β' in 𝓝 β₀, βmin ≤ β' ∧ β₃ < β' ∧ β₅ < β' := by
      filter_upwards [Ioi_mem_nhds hbs, Ioi_mem_nhds b3, Ioi_mem_nhds b5] with β' q0 q3 q5
      exact ⟨Φ.modes.hβs.trans q0.le, q3, q5⟩
    have hmeas : ∀ᶠ β' in 𝓝 β₀, Measurable (u β') ∧ Measurable (v β') := by
      filter_upwards [hnear] with β' ⟨_, _, q5⟩
      have hcu : Continuous (u β') :=
        (hcontM i).2.2.1.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨q5, trivial⟩
      have hcv : Continuous (v β') :=
        (hcontM i).2.2.2.1.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨q5, trivial⟩
      exact ⟨hcu.measurable, hcv.measurable⟩
    have hpt : ∀ x ≥ 0, Tendsto (fun β' => u β' x) (𝓝 β₀) (𝓝 (u β₀ x)) ∧
        Tendsto (fun β' => v β' x) (𝓝 β₀) (𝓝 (v β₀ x)) := fun x _ => by
      have hcu : ContinuousAt (fun β' => u β' x) β₀ :=
        ((hcontM i).2.2.1.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds (x := (β₀, x)) ⟨b5, trivial⟩)).comp
          (f := fun β' : ℝ => (β', x)) (continuous_id.prodMk continuous_const).continuousAt
      have hcv : ContinuousAt (fun β' => v β' x) β₀ :=
        ((hcontM i).2.2.2.1.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds (x := (β₀, x)) ⟨b5, trivial⟩)).comp
          (f := fun β' : ℝ => (β', x)) (continuous_id.prodMk continuous_const).continuousAt
      exact ⟨hcu.tendsto, hcv.tendsto⟩
    have henv : ∀ᶠ β' in 𝓝 β₀, ∀ x ≥ 0, |u β' x| + |v β' x| ≤ A' * (1 + x) ^ 1 := by
      filter_upwards [hnear, hA'] with β' ⟨q0, q3, _⟩ qA x hx
      dsimp only [u, v]
      rw [dite_eq_left q0, dite_eq_left q0, pow_one]
      rw [pow_one] at qA
      exact ((hmb β' q0 q3.le i x hx).1).trans (mul_le_mul_of_nonneg_right qA (by linarith))
    have hlim := toX2_tendsto_of_poly has 1 hmeas hmeas.self_of_nhds hpt henv henv.self_of_nhds
    have hcontAt : ContinuousAt (fun β' => if h : βmin ≤ β' then
        ((R10.toLpOU (refA ν βs) (fun x => ((Φ.PF.five β' h).phiU i x : ℂ)),
          R10.toLpOU (refA ν βs) (fun x => ((Φ.PF.five β' h).phiV i x : ℂ))) : H2Space (refA ν βs))
        else 0) β₀ := by
      have hval0 : (if h : βmin ≤ β₀ then
          ((R10.toLpOU (refA ν βs) (fun x => ((Φ.PF.five β₀ h).phiU i x : ℂ)),
            R10.toLpOU (refA ν βs) (fun x => ((Φ.PF.five β₀ h).phiV i x : ℂ))) : H2Space (refA ν βs))
          else 0) = toX2 (refA ν βs) (u β₀) (v β₀) := by
        rw [dite_eq_left hβ₀_min]
        have hu' : u β₀ = (Φ.PF.five β₀ hβ₀_min).phiU i := funext fun x => by dsimp only [u]; rw [dite_eq_left hβ₀_min]
        have hv' : v β₀ = (Φ.PF.five β₀ hβ₀_min).phiV i := funext fun x => by dsimp only [v]; rw [dite_eq_left hβ₀_min]
        unfold toX2; rw [hu', hv']
      rw [ContinuousAt, hval0]
      refine hlim.congr' ?_
      filter_upwards [hnear] with β' ⟨q0, _, _⟩
      rw [dite_eq_left q0]
      have hu' : u β' = (Φ.PF.five β' q0).phiU i := funext fun x => by dsimp only [u]; rw [dite_eq_left q0]
      have hv' : v β' = (Φ.PF.five β' q0).phiV i := funext fun x => by dsimp only [v]; rw [dite_eq_left q0]
      unfold toX2; rw [hu', hv']
    exact hcontAt.continuousWithinAt

/-- Full literal assembly of `Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C` for any `SmoothPack`,
given Track S's static bounds. -/
theorem centralspacev4_Fa_rows_of_static_pack (C : CutsData)
    (hS : centralspacev4_Fa_rows_static Φ.PF C) :
    Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C := by
  obtain ⟨N, βS, hβS, hstat⟩ := hS
  obtain ⟨βM, _, hcont⟩ := centralspacev4_Fa_rows_cont_pack Φ
  refine ⟨N, max βS βM, hβS.trans (le_max_left _ _),
    fun β hβ hge => hstat β hβ ((le_max_left _ _).trans hge), fun i hi => ?_⟩
  refine ⟨(hcont i hi).1.mono (Ici_subset_Ici.mpr (le_max_right _ _)), fun βs hβs =>
    ((hcont i hi).2 βs ((le_max_right _ _).trans hβs)).mono (Ici_subset_Ici.mpr (le_max_right _ _))⟩

end Pack

/-! ### `FinalData` Headline Theorems (M6-N5) -/

/-- M6-N5 Continuity clauses for `Φ : FinalData ν wPin`. -/
theorem centralspacev4_Fa_rows_cont_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₀ : ℝ, Φ.β₁ ≤ β₀ ∧
      ∀ i ∈ centralModes,
        ContinuousOn (fun β' => if h : Φ.β₁ ≤ β' then
          (Φ.PF.five β' h).psiFn i (refFaU ν β') (refFaV ν β') else 0) (Ici β₀) ∧
        ∀ βs ≥ β₀,
          let as := refA ν βs
          ContinuousOn (fun β' => if h : Φ.β₁ ≤ β' then
            ((R10.toLpOU as (fun x => ((Φ.PF.five β' h).phiU i x : ℂ)),
              R10.toLpOU as (fun x => ((Φ.PF.five β' h).phiV i x : ℂ))) : H2Space as) else 0)
            (Ici β₀) :=
  centralspacev4_Fa_rows_cont_pack (SmoothPack.ofFinal Φ)

/-- **M6-N5 Full Literal Assembly (`Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C`)**: given Track S's
static bounds, produces the full literal `Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C`. -/
theorem centralspacev4_Fa_rows_of_static {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (C : CutsData) (hS : centralspacev4_Fa_rows_static Φ.PF C) :
    Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C :=
  centralspacev4_Fa_rows_of_static_pack (SmoothPack.ofFinal Φ) C hS

end ThermoBlowup.Dyn.Final.M
