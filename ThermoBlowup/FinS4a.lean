/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 4a): `Need.geomprepv4_Fa_diff` (N10) & `Need.interior_parts34` Split + Parts (1)–(2) (N11)

Provides:
1. Literal split definitions `interior_parts34_part1`, `interior_parts34_part2`,
   `interior_parts34_part3_static`, `interior_parts34_part4`, `interior_parts34_part5` of
   `Dyn.VIIA.Need.interior_parts34`, plus the assembly theorem `interior_parts34_of_parts`
   (taking Track K's `FinStmt1.central_impulse_moments` and Track M's `interior_parts34_part5`).
2. Global quadratic pointwise envelope `refFaDot_quad_envelope`:
   `|refFaDotU ν β x| + |refFaDotV ν β x| ≤ C * (a + 1)^7 * P * (1 + x)^2` for all `x ≥ 0`.
3. Full unconditional proofs (for every `C : CutsData`, zero extra cut hypotheses!) of:
   - `geomprepv4_Fa_diff_final : Dyn.VIIA.Need.geomprepv4_Fa_diff ν C` (N10),
   - `interior_parts34_part1_final : interior_parts34_part1 ν C` (N11 part (1)),
   - `interior_parts34_part2_final : interior_parts34_part2 ν C` (N11 part (2)).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynVIIA5
import ThermoBlowup.DynVIIA9
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynVI_1
import ThermoBlowup.GeomPrepFamily
import ThermoBlowup.PreparedFamily
import ThermoBlowup.CentralCore
import ThermoBlowup.FinS1b0

open Real Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.CentralCol

/-! ### 1. Literal split definitions & assembly for `Dyn.VIIA.Need.interior_parts34` (N11) -/

/-- Literal Track S Part (1) of `Dyn.VIIA.Need.interior_parts34` (`DynVIIA9.lean:105-112`). -/
def interior_parts34_part1 (ν : ℝ) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), 4 < β₀ ∧
    ∀ β ≥ β₀,
      let a := refA ν β
      let P := refP ν β
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => refFaU ν β x / P ^ 2) (fun x => refFaV ν β x / P ^ 2) ≤
        N.eval a ∧
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => refFaDotU ν β x / P ^ 2)
        (fun x => refFaDotV ν β x / P ^ 2) ≤ N.eval a ∧
      (∀ x ≥ 0, |refFaDotU ν β x| + |refFaDotV ν β x| ≤ N.eval a * P ^ 2 * (1 + x) ^ 2)

/-- Literal Track S Part (2) of `Dyn.VIIA.Need.interior_parts34` (`DynVIIA9.lean:114-127`). -/
def interior_parts34_part2 (ν : ℝ) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), 4 < β₀ ∧
    ∀ βs βt : ℝ, β₀ ≤ βs → β₀ ≤ βt → |refA ν βt - refA ν βs| ≤ 1 →
      let as := refA ν βs
      let Ps := refP ν βs
      let at' := refA ν βt
      let μs := refMu ν βs
      let μt := refMu ν βt
      prepFnNorm as Ps C.H C.Jsp C.Kout
        (fun x => 2 * at' * refFaU ν βt x + 2 * μt * refF0U ν βt x -
          2 * as * refFaU ν βs x - 2 * μs * refF0U ν βs x)
        (fun x => 2 * at' * refFaV ν βt x - 2 * as * refFaV ν βs x) ≤
        N.eval as * |Real.log βt - Real.log βs| * Ps ^ 2 ∧
      x2Norm as (fun x => refFaU ν βt x - refFaU ν βs x)
        (fun x => refFaV ν βt x - refFaV ν βs x) ≤
        N.eval as * |Real.log βt - Real.log βs| * Ps ^ (3 / 2 : ℝ)

/-- Literal Track S Part (3) (static clauses without impulse moments) of
`Dyn.VIIA.Need.interior_parts34` (`DynVIIA9.lean:129-142`). -/
def interior_parts34_part3_static {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧ 4 < β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ
      ∀ i ∈ centralModes,
        (∀ x ≥ 0, |S.phiU i x| + |S.phiV i x| ≤ N.eval a * √P * (1 + x) ^ 2) ∧
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => projPhiDotU PF β hβ i x / √P)
          (fun x => projPhiDotV PF β hβ i x / √P) ≤ N.eval a ∧
        (∀ x ≥ 0, |projPhiDotU PF β hβ i x| + |projPhiDotV PF β hβ i x| ≤
          N.eval a * √P * (1 + x) ^ 2) ∧
        (∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |psiDotFn PF β i u v| ≤ N.eval a * x2Norm a u v)

/-- Literal Track S Part (4) of `Dyn.VIIA.Need.interior_parts34` (`DynVIIA9.lean:155-168`). -/
def interior_parts34_part4 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧ 4 < β₀ ∧
    ∀ βs (hβs : βmin ≤ βs) βt (hβt : βmin ≤ βt),
      β₀ ≤ βs → β₀ ≤ βt → |refA ν βt - refA ν βs| ≤ 1 →
      ∀ (i : ModeIdx), i ∈ centralModes →
        ∀ (Ru Rv : ℝ → ℝ) (Xbd Ebd : ℝ),
          0 ≤ Xbd → 0 ≤ Ebd →
          MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure (refA ν βt)) →
          MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure (refA ν βt)) →
          MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure (refA ν βs)) →
          MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure (refA ν βs)) →
          (PF.five βt hβt).psiFn i Ru Rv = 0 →
          x2Norm (refA ν βt) Ru Rv ≤ Xbd →
          (∀ x ≥ 0, |Ru x| + |Rv x| ≤ Ebd * (1 + x) ^ 2) →
          |(PF.five βs hβs).psiFn i Ru Rv| ≤
            N.eval (refA ν βs) * |Real.log βt - Real.log βs| * (Xbd + Ebd)

/-- Literal Track M Part (5) (joint measurability) of `Dyn.VIIA.Need.interior_parts34`
(`DynVIIA9.lean:170-192`). -/
def interior_parts34_part5 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ β₀ : ℝ, βmin ≤ β₀ ∧ 4 < β₀ ∧
    Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaU ν))) ∧
    Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaV ν))) ∧
    Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refF0U ν))) ∧
    Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refSdotU ν))) ∧
    Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refSdotV ν))) ∧
    Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaDotU ν))) ∧
    Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaDotV ν))) ∧
    (∀ i ∈ centralModes,
      Measurable ((Ici β₀ ×ˢ univ).indicator
        (Function.uncurry fun β x => if h : βmin ≤ β then (PF.five β h).phiU i x else 0)) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator
        (Function.uncurry fun β x => if h : βmin ≤ β then (PF.five β h).phiV i x else 0)) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator
        (Function.uncurry fun β x => if h : βmin ≤ β then projPhiDotU PF β h i x else 0)) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator
        (Function.uncurry fun β x => if h : βmin ≤ β then projPhiDotV PF β h i x else 0)) ∧
      (∀ (s₀ S : ℝ) (β : ℝ → ℝ) (Gu Gv : ℝ → ℝ → ℝ) (Menv : ℝ) (m : ℕ),
        s₀ < S → ContinuousOn β (Icc s₀ S) → (∀ t ∈ Icc s₀ S, β₀ ≤ β t) →
        Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
        (∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ Menv * (1 + x) ^ m) →
        Measurable ((Icc s₀ S).indicator fun t =>
          if h : βmin ≤ β t then (PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) ∧
        Measurable ((Icc s₀ S).indicator fun t => psiDotFn PF (β t) i (Gu t) (Gv t))))

private lemma measurable_indicator_Ici_mono {β₁ β₂ : ℝ} (h12 : β₁ ≤ β₂) {f : ℝ × ℝ → ℝ}
    (hm : Measurable ((Ici β₁ ×ˢ (univ : Set ℝ)).indicator f)) :
    Measurable ((Ici β₂ ×ˢ (univ : Set ℝ)).indicator f) := by
  have heq : (Ici β₂ ×ˢ (univ : Set ℝ)).indicator f =
      (Ici β₂ ×ˢ (univ : Set ℝ)).indicator ((Ici β₁ ×ˢ (univ : Set ℝ)).indicator f) := by
    ext p
    by_cases hp : p ∈ Ici β₂ ×ˢ (univ : Set ℝ)
    · have hp1 : p ∈ Ici β₁ ×ˢ (univ : Set ℝ) := ⟨h12.trans hp.1, trivial⟩
      simp [Set.indicator_of_mem, hp, hp1]
    · simp [Set.indicator_of_notMem, hp]
  rw [heq]
  exact hm.indicator (measurableSet_Ici.prod MeasurableSet.univ)

/-- **Assembly lemma for `Dyn.VIIA.Need.interior_parts34` (N11)**: combines Track S parts (1), (2),
(3_static), (4), Track K's `FinStmt1.central_impulse_moments`, and Track M's part (5). -/
theorem interior_parts34_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h1 : interior_parts34_part1 ν C)
    (h2 : interior_parts34_part2 ν C)
    (h3s : interior_parts34_part3_static PF C)
    (h3imp : central_impulse_moments PF C)
    (h4 : interior_parts34_part4 PF)
    (h5 : interior_parts34_part5 PF) :
    Dyn.VIIA.Need.interior_parts34 PF C := by
  obtain ⟨N₁, β₁, hβ₁4, hp1⟩ := h1
  obtain ⟨N₂, β₂, _, hp2⟩ := h2
  obtain ⟨N₃, β₃, hβ₃m, _, hp3s⟩ := h3s
  obtain ⟨σimp, β_imp, Nimp, hσimp, _, _, hp3i⟩ := h3imp
  obtain ⟨N₄, β₄, _, _, hp4⟩ := h4
  obtain ⟨β₅, _, _, m1, m2, m3, m4, m5, m6, m7, m_cent⟩ := h5
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let N : PosPoly := (N₁.add N₂).add (N₃.add N₄)
  let β₀ : ℝ := max (max (max β₁ β₂) (max β₃ β_imp)) (max (max β₄ β₅) β_cf)
  have hβ₁ : β₁ ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hβ₂ : β₂ ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hβ₃ : β₃ ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβi : β_imp ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβ₄ : β₄ ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβ₅ : β₅ ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβcf : β_cf ≤ β₀ := (le_max_right _ _).trans (le_max_right _ _)
  have ha_pos : ∀ β ≥ β₀, 0 < refA ν β ∧ 0 < refP ν β := fun β hβ => by
    have hCF := hcf β (hβcf.trans hβ) ν ⟨PF.hν1, PF.hν2.le⟩
    have ha50 : (50000 : ℝ) ≤ refA ν β := hCF.ha
    have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
    exact ⟨by linarith only [ha50], by linarith only [hP8]⟩
  have hN_ge : ∀ a ≥ 0, N₁.eval a ≤ N.eval a ∧ N₂.eval a ≤ N.eval a ∧
      N₃.eval a ≤ N.eval a ∧ N₄.eval a ≤ N.eval a := fun a ha => by
    simp only [N, PosPoly.eval_add]
    have e1 := N₁.eval_nonneg ha; have e2 := N₂.eval_nonneg ha
    have e3 := N₃.eval_nonneg ha; have e4 := N₄.eval_nonneg ha
    exact ⟨by linarith only [e2, e3, e4], by linarith only [e1, e3, e4],
      by linarith only [e1, e2, e4], by linarith only [e1, e2, e3]⟩
  refine ⟨N, σimp, β₀, Nimp, hσimp, hβ₃m.trans hβ₃, lt_of_lt_of_le hβ₁4 hβ₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨ha0, hP0⟩ := ha_pos β hβ
    have hN1 := (hN_ge _ ha0.le).1
    obtain ⟨q1, q2, q3⟩ := hp1 β (hβ₁.trans hβ)
    exact ⟨q1.trans hN1, q2.trans hN1, fun x hx => (q3 x hx).trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN1 (sq_nonneg _)) (sq_nonneg _))⟩
  · intro βs βt hβs hβt hnear
    obtain ⟨has0, hPs0⟩ := ha_pos βs hβs
    have hN2 := (hN_ge _ has0.le).2.1
    obtain ⟨q1, q2⟩ := hp2 βs βt (hβ₂.trans hβs) (hβ₂.trans hβt) hnear
    exact ⟨q1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 (abs_nonneg _)) (sq_nonneg _)),
      q2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 (abs_nonneg _))
        (Real.rpow_nonneg hPs0.le _))⟩
  · intro β hβ hβ0
    dsimp only
    intro i hi
    obtain ⟨ha0, hP0⟩ := ha_pos β hβ0
    have hN3 := (hN_ge _ ha0.le).2.2.1
    obtain ⟨q1, q2, q3, q4⟩ := hp3s β hβ (hβ₃.trans hβ0) i hi
    have qi := hp3i β hβ (hβi.trans hβ0) i hi
    exact ⟨fun x hx => (q1 x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hN3 (Real.sqrt_nonneg _)) (sq_nonneg _)),
      q2.trans hN3,
      fun x hx => (q3 x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hN3 (Real.sqrt_nonneg _)) (sq_nonneg _)),
      fun u v hu hv => (q4 u v hu hv).trans (mul_le_mul_of_nonneg_right hN3 (x2Norm_nonneg _ _ _)),
      qi⟩
  · intro βs hβs βt hβt hβs0 hβt0 hnear i hi Ru Rv Xbd Ebd hX hE h1' h2' h3' h4' h0 hXbd hEbd
    obtain ⟨has0, _⟩ := ha_pos βs hβs0
    have hN4 := (hN_ge _ has0.le).2.2.2
    have q := hp4 βs hβs βt hβt (hβ₄.trans hβs0) (hβ₄.trans hβt0) hnear i hi Ru Rv Xbd Ebd hX hE
      h1' h2' h3' h4' h0 hXbd hEbd
    exact q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN4 (abs_nonneg _))
      (add_nonneg hX hE))
  · refine ⟨measurable_indicator_Ici_mono hβ₅ m1, measurable_indicator_Ici_mono hβ₅ m2,
      measurable_indicator_Ici_mono hβ₅ m3, measurable_indicator_Ici_mono hβ₅ m4,
      measurable_indicator_Ici_mono hβ₅ m5, measurable_indicator_Ici_mono hβ₅ m6,
      measurable_indicator_Ici_mono hβ₅ m7, fun i hi => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := m_cent i hi
    exact ⟨measurable_indicator_Ici_mono hβ₅ c1, measurable_indicator_Ici_mono hβ₅ c2,
      measurable_indicator_Ici_mono hβ₅ c3, measurable_indicator_Ici_mono hβ₅ c4,
      fun s₀ S β Gu Gv Menv m hs hc hβb hGu hGv hEnv =>
        c5 s₀ S β Gu Gv Menv m hs hc (fun t ht => hβ₅.trans (hβb t ht)) hGu hGv hEnv⟩

/-! ### 2. Analytic helpers: quadratic Mills estimate, log-`β` MVT, nearby scale & cut ratios -/

/-- Quadratic weighted Mills estimate: for `A > 0`, `x > 0`, `A * x ≥ 6`,
`∫_{Ioi x} gw A t * (1 + t)^2 ≤ 2 * gw A x * (1 + x)^2 / (A * x)`. -/
private lemma mills_sq {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (hAx : 6 ≤ A * x) :
    IntegrableOn (fun t => gw A t * (1 + t) ^ 2) (Ioi x) ∧
    ∫ t in Ioi x, gw A t * (1 + t) ^ 2 ≤ 2 * (gw A x * (1 + x) ^ 2) / (A * x) := by
  have ⟨hI3, hM3⟩ := mills_cubic hA hx hAx
  have hI2 : IntegrableOn (fun t => gw A t * (1 + t) ^ 2) (Ioi x) := by
    refine hI3.mono' ((continuous_gw A).continuousOn.mul
      ((continuous_const.add continuous_id).pow 2).continuousOn |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hx ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos A t).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (gw_pos A t).le
  refine ⟨hI2, ?_⟩
  -- Use `(1 + t)^2 ≤ (1 + t)^3 / (1 + x)` on `t > x`!
  have h1x : 0 < 1 + x := by linarith
  have hle : ∫ t in Ioi x, gw A t * (1 + t) ^ 2 ≤
      (1 + x)⁻¹ * ∫ t in Ioi x, gw A t * (1 + t) ^ 3 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hI2 (hI3.const_mul _) measurableSet_Ioi fun t ht => ?_
    have hxt : 1 + x ≤ 1 + t := by linarith [mem_Ioi.mp ht]
    have hg0 := (gw_pos A t).le
    rw [inv_mul_eq_div, le_div_iff₀ h1x]
    calc gw A t * (1 + t) ^ 2 * (1 + x)
        ≤ gw A t * (1 + t) ^ 2 * (1 + t) :=
          mul_le_mul_of_nonneg_left hxt (mul_nonneg hg0 (sq_nonneg _))
      _ = gw A t * (1 + t) ^ 3 := by ring
  refine hle.trans ?_
  calc (1 + x)⁻¹ * ∫ t in Ioi x, gw A t * (1 + t) ^ 3
      ≤ (1 + x)⁻¹ * (2 * (gw A x * (1 + x) ^ 3) / (A * x)) :=
        mul_le_mul_of_nonneg_left hM3 (inv_nonneg.mpr h1x.le)
    _ = 2 * (gw A x * (1 + x) ^ 2) / (A * x) := by
        field_simp [h1x.ne', (mul_pos hA hx).ne']

/-- Log-`β` Mean Value Theorem (ordered and unordered): if `g` is differentiable on `[min β₁ β₂, max β₁ β₂]`
with `0 < β₁, β₂` and `|β * g'(β)| ≤ M` there, then `|g β₂ - g β₁| ≤ M * |log β₂ - log β₁|`. -/
lemma mvt_log_beta {g g' : ℝ → ℝ} {β₁ β₂ M : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (_hM : 0 ≤ M)
    (hd : ∀ β ∈ Icc (min β₁ β₂) (max β₁ β₂), HasDerivAt g (g' β) β)
    (hbd : ∀ β ∈ Icc (min β₁ β₂) (max β₁ β₂), |β * g' β| ≤ M) :
    |g β₂ - g β₁| ≤ M * |Real.log β₂ - Real.log β₁| := by
  have hord : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∀ β ∈ Icc a b, HasDerivAt g (g' β) β) →
      (∀ β ∈ Icc a b, |β * g' β| ≤ M) →
      |g b - g a| ≤ M * (Real.log b - Real.log a) := by
    intro a b ha hab hd' hbd'
    let h : ℝ → ℝ := fun s => g (Real.exp s)
    let h' : ℝ → ℝ := fun s => Real.exp s * g' (Real.exp s)
    have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
    have hhd : ∀ s ∈ Icc (Real.log a) (Real.log b), HasDerivAt h (h' s) s := by
      intro s hs
      have hexp_mem : Real.exp s ∈ Icc a b := by
        constructor
        · calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
            _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
        · calc Real.exp s ≤ Real.exp (Real.log b) := Real.exp_le_exp.mpr hs.2
            _ = b := Real.exp_log (lt_of_lt_of_le ha hab)
      have h1 := (hd' (Real.exp s) hexp_mem).comp s (Real.hasDerivAt_exp s)
      exact h1.congr_deriv (mul_comm _ _)
    have hnorm : ∀ s ∈ Icc (Real.log a) (Real.log b), ‖h' s‖ ≤ M := by
      intro s hs
      have hexp_mem : Real.exp s ∈ Icc a b := by
        constructor
        · calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
            _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
        · calc Real.exp s ≤ Real.exp (Real.log b) := Real.exp_le_exp.mpr hs.2
            _ = b := Real.exp_log (lt_of_lt_of_le ha hab)
      rw [Real.norm_eq_abs]
      exact hbd' (Real.exp s) hexp_mem
    have hmvt := (convex_Icc (Real.log a) (Real.log b)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hhd s hs).hasDerivWithinAt) hnorm
      (⟨le_rfl, hlog_le⟩ : Real.log a ∈ Icc (Real.log a) (Real.log b))
      (⟨hlog_le, le_rfl⟩ : Real.log b ∈ Icc (Real.log a) (Real.log b))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlog_le)] at hmvt
    simpa only [h, Real.exp_log ha, Real.exp_log (lt_of_lt_of_le ha hab)] using hmvt
  rcases le_total β₁ β₂ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hd hbd
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hβ₁ hle))]
    exact hord hβ₁ hle hd hbd
  · rw [min_eq_right hle, max_eq_left hle] at hd hbd
    rw [abs_sub_comm (g β₂) (g β₁), abs_sub_comm (Real.log β₂) (Real.log β₁),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hβ₂ hle))]
    exact hord hβ₂ hle hd hbd

/-- Nearby profile scale bounds when `|refA ν βs - refA ν β| ≤ 1`:
`|log β - log βs| ≤ 10 / 19`, `P_s / 4 ≤ P ≤ 4 * P_s`, `a_s - 1 ≤ a ≤ a_s + 1`, and
`aR β + 20 * (C.H + 1) * log P / P ≤ cutPoint C.Kout P_s`. -/
private lemma nearby_profile_estimates {ν : ℝ} (hνI : ν ∈ Icc (1 / 2 : ℝ) 1) (C : CutsData) :
    ∃ β₁ : ℝ, 4 < β₁ ∧
      (∀ β ≥ β₁, 50000 ≤ refA ν β ∧ 10 ^ 8 ≤ refP ν β ∧ 0 < refMu ν β ∧ refMu ν β ≤ refA ν β / 4 ∧
        Real.log β ≤ refA ν β) ∧
      (∀ β₁' β₂' : ℝ, β₁ ≤ β₁' → β₁ ≤ β₂' →
        (19 / 10 : ℝ) * |Real.log β₂' - Real.log β₁'| ≤ |refA ν β₂' - refA ν β₁'| ∧
        |refA ν β₂' - refA ν β₁'| ≤ (21 / 10 : ℝ) * |Real.log β₂' - Real.log β₁'|) ∧
      (∀ b1 b2 : ℝ, β₁ ≤ b1 → b1 ≤ b2 → refA ν b1 ≤ refA ν b2) ∧
      (∀ βs β : ℝ, β₁ ≤ βs → β₁ ≤ β → |refA ν βs - refA ν β| ≤ 1 →
        |Real.log β - Real.log βs| ≤ 10 / 19 ∧
        refP ν βs / 4 ≤ refP ν β ∧ refP ν β ≤ 4 * refP ν βs ∧
        aR β (mZero canonK canonK' β ν) +
            20 * (C.H + 1) * Real.log (refP ν β) / refP ν β ≤
          cutPoint C.Kout (refP ν βs)) := by
  obtain ⟨β_pc1, hpc1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have hA_cd := (hpc1 ν hνI).1
  have hP_cd := (hpc1 ν hνI).2.2.1
  have hvel := (hpc1 ν hνI).2.2.2.2.2.2.2
  let β₁ : ℝ := max (max (β_pc1 + 1) (max β_Z β_A)) (max β_cf 100)
  have hβ₁4 : 4 < β₁ := lt_of_lt_of_le (by norm_num : (4 : ℝ) < 100)
    ((le_max_right _ _).trans (le_max_right _ _))
  have hprof : ∀ β ≥ β₁, 50000 ≤ refA ν β ∧ 10 ^ 8 ≤ refP ν β ∧ 0 < refMu ν β ∧
      refMu ν β ≤ refA ν β / 4 ∧ 1 ≤ Real.log (refP ν β) ∧
      aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / refP ν β ∧
      Real.log β ≤ Real.log (refP ν β) ∧ Real.log β ≤ refA ν β := by
    intro β hβ
    have hZ' : β_Z ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβ)
    have hA' : β_A ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβ)
    have hcf' : β_cf ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
    obtain ⟨hy, hy0⟩ := hZ β hZ' ν hνI
    have F := hA β hA' ν hνI _ hy hy0
    have hCF := hcf β hcf' ν hνI
    have ha50 : (50000 : ℝ) ≤ refA ν β := F.ha
    have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β := F.hPb
    have hP0 : 0 < refP ν β := by linarith only [hP8]
    have hβ0 : 0 < β := by linarith only [hβ, hβ₁4]
    have hlogP : 1 ≤ Real.log (refP ν β) :=
      (Real.le_log_iff_exp_le hP0).mpr ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hP8)
    have hηR : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / refP ν β := by
      have h1 := F.hηR
      unfold cutZ at h1
      change innerC0 + refP ν β * (aR β (mZero canonK canonK' β ν) - 1) = 6 * Real.log β at h1
      field_simp [hP0.ne']; linarith only [h1]
    have hPβ : β ≤ refP ν β := hCF.hPβ
    have hμ_le : refMu ν β ≤ refA ν β / 4 := by
      have h1 := F.hμ.2; change 4 * refMu ν β ≤ refA ν β at h1; linarith only [h1]
    exact ⟨ha50, hP8, F.hμ.1, hμ_le, hlogP, hηR, Real.log_le_log hβ0 hPβ, hCF.hloga⟩
  have hmono_log : ∀ {a b : ℝ}, β₁ ≤ a → a ≤ b →
      (19 / 10 : ℝ) * (Real.log b - Real.log a) ≤ refA ν b - refA ν a := by
    intro a b ha hab
    have ha0 : 0 < a := by linarith only [ha, hβ₁4]
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    let f : ℝ → ℝ := fun s => refA ν (Real.exp s) - (19 / 10 : ℝ) * s
    have hf_mono : MonotoneOn f (Icc (Real.log a) (Real.log b)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro s hs
        have hexp : β_pc1 < Real.exp s := by
          have h1 : a ≤ Real.exp s := by rw [← Real.exp_log ha0]; exact Real.exp_le_exp.mpr hs.1
          have h2 : β_pc1 + 1 ≤ β₁ := (le_max_left _ _).trans (le_max_left _ _)
          linarith only [h1, ha, h2]
        exact ((hA_cd.contDiffAt (Ici_mem_nhds hexp)).continuousAt.comp
          (Real.continuous_exp.continuousAt)).sub (continuousAt_const.mul continuousAt_id)
          |>.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hexp : β_pc1 < Real.exp s := by
          have h1 : a ≤ Real.exp s := by rw [← Real.exp_log ha0]; exact Real.exp_le_exp.mpr hs.1.le
          have h2 : β_pc1 + 1 ≤ β₁ := (le_max_left _ _).trans (le_max_left _ _)
          linarith only [h1, ha, h2]
        have h1 := ((hA_cd.contDiffAt (Ici_mem_nhds hexp)).differentiableAt one_ne_zero).hasDerivAt.comp s
          (Real.hasDerivAt_exp s)
        exact (h1.sub ((hasDerivAt_id s).const_mul (19 / 10 : ℝ))).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hexp : β_pc1 < Real.exp s := by
          have h1 : a ≤ Real.exp s := by rw [← Real.exp_log ha0]; exact Real.exp_le_exp.mpr hs.1.le
          have h2 : β_pc1 + 1 ≤ β₁ := (le_max_left _ _).trans (le_max_left _ _)
          linarith only [h1, ha, h2]
        have h1 := ((hA_cd.contDiffAt (Ici_mem_nhds hexp)).differentiableAt one_ne_zero).hasDerivAt.comp s
          (Real.hasDerivAt_exp s)
        have hder := (h1.sub ((hasDerivAt_id s).const_mul (19 / 10 : ℝ))).deriv
        change deriv (fun s => refA ν (Real.exp s) - 19 / 10 * s) s = _ at hder
        dsimp only [f]
        rw [hder]
        have hv := (hvel (Real.exp s) hexp.le).2.2.2.2.2.2.2.2.1.1
        have : deriv (refA ν) (Real.exp s) * Real.exp s = Real.exp s * deriv (refA ν) (Real.exp s) :=
          mul_comm _ _
        linarith only [hv, this]
    have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
    have hle := hf_mono ⟨le_rfl, hlog_le⟩ ⟨hlog_le, le_rfl⟩ hlog_le
    dsimp only [f] at hle
    rw [Real.exp_log ha0, Real.exp_log hb0] at hle
    linarith only [hle]
  have ha_mono : ∀ b1 b2 : ℝ, β₁ ≤ b1 → b1 ≤ b2 → refA ν b1 ≤ refA ν b2 := by
    intro b1 b2 hb1 h12
    have h1 := hmono_log hb1 h12
    have h2 : 0 ≤ Real.log b2 - Real.log b1 :=
      sub_nonneg.mpr (Real.log_le_log (by linarith only [hb1, hβ₁4]) h12)
    linarith only [h1, h2]
  have ha_lip : ∀ β₁' β₂' : ℝ, β₁ ≤ β₁' → β₁ ≤ β₂' →
      (19 / 10 : ℝ) * |Real.log β₂' - Real.log β₁'| ≤ |refA ν β₂' - refA ν β₁'| ∧
      |refA ν β₂' - refA ν β₁'| ≤ (21 / 10 : ℝ) * |Real.log β₂' - Real.log β₁'| := by
    intro b1 b2 hb1 hb2
    have hb1_pos : 0 < b1 := by linarith only [hb1, hβ₁4]
    have hb2_pos : 0 < b2 := by linarith only [hb2, hβ₁4]
    have hpc1_mem : ∀ β ∈ Icc (min b1 b2) (max b1 b2), β_pc1 < β := fun β hβ => by
      have hmin : β₁ ≤ min b1 b2 := le_min hb1 hb2
      have : β_pc1 + 1 ≤ β₁ := (le_max_left _ _).trans (le_max_left _ _)
      linarith only [hβ.1, hmin, this]
    have hup : |refA ν b2 - refA ν b1| ≤ (21 / 10 : ℝ) * |Real.log b2 - Real.log b1| := by
      refine mvt_log_beta (g := refA ν) (g' := deriv (refA ν)) hb1_pos hb2_pos (by norm_num) ?_ ?_
      · intro β hβ
        exact (hA_cd.contDiffAt (Ici_mem_nhds (hpc1_mem β hβ))).differentiableAt one_ne_zero |>.hasDerivAt
      · intro β hβ
        have hv := (hvel β (hpc1_mem β hβ).le).2.2.2.2.2.2.2.2.1
        have hlo : 19 / 10 ≤ β * deriv (refA ν) β := hv.1
        have hhi : β * deriv (refA ν) β ≤ 21 / 10 := hv.2.1
        rw [abs_of_nonneg (by linarith only [hlo])]; exact hhi
    have hlo : (19 / 10 : ℝ) * |Real.log b2 - Real.log b1| ≤ |refA ν b2 - refA ν b1| := by
      rcases le_total b1 b2 with hle | hle
      · have h1 := hmono_log hb1 hle
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb1_pos hle))]
        exact h1.trans (le_abs_self _)
      · have h1 := hmono_log hb2 hle
        rw [abs_sub_comm (Real.log b2) (Real.log b1), abs_sub_comm (refA ν b2) (refA ν b1),
          abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb2_pos hle))]
        exact h1.trans (le_abs_self _)
    exact ⟨hlo, hup⟩
  refine ⟨β₁, hβ₁4, fun β hβ => ⟨(hprof β hβ).1, (hprof β hβ).2.1, (hprof β hβ).2.2.1,
    (hprof β hβ).2.2.2.1, (hprof β hβ).2.2.2.2.2.2.2⟩, ha_lip, ha_mono, fun βs β hβs hβ hnear => ?_⟩
  have hlog_bd : |Real.log β - Real.log βs| ≤ 10 / 19 := by
    have h1 := (ha_lip βs β hβs hβ).1
    rw [abs_sub_comm (refA ν β) (refA ν βs)] at h1
    linarith only [h1, hnear]
  -- `P_s / 4 ≤ P ≤ 4 * P_s` from `Dyn.VI.Pstar_div_le_two`!
  have hPs_ge : refP ν βs / 4 ≤ refP ν β := by
    have h1 := Dyn.VI.Pstar_div_le_two (by linarith only [(hprof βs hβs).1]) (by linarith only [(hprof β hβ).1]) hnear
    have hP0 : 0 < refP ν β := by linarith only [(hprof β hβ).2.1]
    have hPs0 : 0 < refP ν βs := by linarith only [(hprof βs hβs).2.1]
    have h2 : refP ν βs / refP ν β ≤ 2 := h1
    have h3 : refP ν βs ≤ 2 * refP ν β := (div_le_iff₀ hP0).mp h2
    linarith only [h3, hP0, hPs0]
  have hP_le : refP ν β ≤ 4 * refP ν βs := by
    have hnear' : |refA ν β - refA ν βs| ≤ 1 := by rwa [abs_sub_comm]
    have h1 := Dyn.VI.Pstar_div_le_two (by linarith only [(hprof β hβ).1]) (by linarith only [(hprof βs hβs).1]) hnear'
    have hPs0 : 0 < refP ν βs := by linarith only [(hprof βs hβs).2.1]
    have h2 : refP ν β ≤ 2 * refP ν βs := (div_le_iff₀ hPs0).mp h1
    linarith only [h2, hPs0]
  -- Cut comparison: `aR + 20 * (C.H + 1) * log P / P ≤ cutPoint C.Kout P_s`
  have hcut : aR β (mZero canonK canonK' β ν) +
      20 * (C.H + 1) * Real.log (refP ν β) / refP ν β ≤ cutPoint C.Kout (refP ν βs) := by
    obtain ⟨_, hP8, _, _, hlogP, hηR, hlogβ, _⟩ := hprof β hβ
    obtain ⟨_, hPs8, _, _, hlogPs, _, _, _⟩ := hprof βs hβs
    have hP0 : 0 < refP ν β := by linarith only [hP8]
    have hPs0 : 0 < refP ν βs := by linarith only [hPs8]
    rw [hηR]
    unfold cutPoint
    have hc0_lo : -2 ≤ innerC0 := by linarith only [innerC0_bounds.1]
    have hc0_hi : innerC0 ≤ 2 := by linarith only [innerC0_bounds.2]
    have hH6 : 6 ≤ C.H := C.hH
    have hKout_ge : 8 * (20 * (C.H + 1) + 6 + |innerC0| + 1) ≤ C.Kout := by
      rw [C.hKout_eq]; linarith only [C.hKin_gt_prof]
    have hnum_l : (6 * Real.log β - innerC0) / refP ν β +
        20 * (C.H + 1) * Real.log (refP ν β) / refP ν β =
        (6 * Real.log β + 20 * (C.H + 1) * Real.log (refP ν β) - innerC0) / refP ν β := by ring
    rw [add_assoc, hnum_l]
    have h1 : 6 * Real.log β + 20 * (C.H + 1) * Real.log (refP ν β) - innerC0 ≤
        (20 * C.H + 26) * Real.log (refP ν β) + 2 := by
      nlinarith only [hlogβ, hc0_lo, hH6]
    have hPs_le2P : refP ν βs ≤ 2 * refP ν β := by
      have h1' := Dyn.VI.Pstar_div_le_two (by linarith only [(hprof βs hβs).1]) (by linarith only [(hprof β hβ).1]) hnear
      exact (div_le_iff₀ hP0).mp h1'
    have hlogP_le2 : Real.log (refP ν β) ≤ 2 * Real.log (refP ν βs) := by
      have hnear' : |refA ν β - refA ν βs| ≤ 1 := by rwa [abs_sub_comm]
      have hP_le2 : refP ν β ≤ 2 * refP ν βs :=
        (div_le_iff₀ hPs0).mp (Dyn.VI.Pstar_div_le_two (by linarith only [(hprof β hβ).1])
          (by linarith only [(hprof βs hβs).1]) hnear')
      have h1' : Real.log (refP ν β) ≤ Real.log (2 * refP ν βs) := Real.log_le_log hP0 hP_le2
      rw [Real.log_mul (by norm_num) hPs0.ne'] at h1'
      have hlog2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        exact (Real.log_le_iff_le_exp two_pos).mpr this
      linarith only [h1', hlog2, hlogPs]
    have h2' : (20 * C.H + 26) * Real.log (refP ν β) + 2 ≤
        (40 * C.H + 54) * Real.log (refP ν βs) := by
      nlinarith only [hlogP_le2, hlogPs, hH6]
    have h3' : ((40 * C.H + 54) * Real.log (refP ν βs)) / refP ν β ≤
        (2 * (40 * C.H + 54) * Real.log (refP ν βs)) / refP ν βs := by
      rw [div_le_div_iff₀ hP0 hPs0]
      have hnn : 0 ≤ (40 * C.H + 54) * Real.log (refP ν βs) := by nlinarith only [hH6, hlogPs]
      have hmul := mul_le_mul_of_nonneg_left hPs_le2P hnn
      linarith only [hmul]
    have h4' : 2 * (40 * C.H + 54) * Real.log (refP ν βs) ≤ C.Kout * Real.log (refP ν βs) - innerC0 := by
      have habs : 0 ≤ |innerC0| := abs_nonneg _
      have hK80 : 2 * (40 * C.H + 54) + 2 ≤ C.Kout := by linarith only [hKout_ge, hH6, habs]
      nlinarith only [hK80, hlogPs, hc0_hi]
    have hfrac : (6 * Real.log β + 20 * (C.H + 1) * Real.log (refP ν β) - innerC0) / refP ν β ≤
        (C.Kout * Real.log (refP ν βs) - innerC0) / refP ν βs :=
      calc (6 * Real.log β + 20 * (C.H + 1) * Real.log (refP ν β) - innerC0) / refP ν β
          ≤ ((40 * C.H + 54) * Real.log (refP ν βs)) / refP ν β :=
            div_le_div_of_nonneg_right (h1.trans h2') hP0.le
        _ ≤ (2 * (40 * C.H + 54) * Real.log (refP ν βs)) / refP ν βs := h3'
        _ ≤ (C.Kout * Real.log (refP ν βs) - innerC0) / refP ν βs :=
            div_le_div_of_nonneg_right h4' hPs0.le
    linarith only [hfrac]
  exact ⟨hlog_bd, hPs_ge, hP_le, hcut⟩

/-! ### 3. Global quadratic pointwise envelope for `refFaDotU` and `refFaDotV` -/

set_option maxHeartbeats 1600000 in
/-- **Global quadratic envelope for `Ḟ_a = (refFaDotU, refFaDotV)`**:
for all `β ≥ β₁`, `ν ∈ [1/2, 1]`, and all `x ≥ 0`,
`|refFaDotU ν β x| + |refFaDotV ν β x| ≤ C * (refA ν β + 1)^7 * refP ν β * (1 + x)^2`. -/
lemma refFaDot_quad_envelope :
    ∃ C : ℝ, 0 < C ∧ ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x ≥ 0,
      |refFaDotU ν β x| + |refFaDotV ν β x| ≤
        C * (refA ν β + 1) ^ 7 * refP ν β * (1 + x) ^ 2 := by
  obtain ⟨C7, hC7, β7, _, hH7⟩ := H7_family canonColdFamily
  obtain ⟨βt, _, hT⟩ := flux_param_deriv_tail canonColdFamily
  obtain ⟨βz, hZ0⟩ := total_flux_zero canonColdFamily
  obtain ⟨βp, _, hP⟩ := fam_point canonColdFamily
  obtain ⟨βh, hhot⟩ := hot_profile_family canonColdFamily (B := 4) (by norm_num)
  obtain ⟨βd, hdot⟩ := hot_fdot_family canonColdFamily (B := 1) one_pos
  obtain ⟨β6, h6⟩ := profile_H6 canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βm, hM⟩ := mZero_spec canonColdFamily
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let C_tot : ℝ := C7 + 10 ^ 8
  let β₁ : ℝ := max (max (max (max β7 βt) (max βz βp)) (max (max βh βd) β6))
    (max (max βA (max βm βcf)) 100)
  refine ⟨C_tot, by positivity, β₁, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 100)
      ((le_max_right _ _).trans (le_max_right _ _)),
    fun β hβ ν hν x hx => ?_⟩
  have hν0 : 0 < ν := by linarith only [hν.1]
  have hν1 : 1 / 2 ≤ ν := hν.1
  have hν2 : ν ≤ 1 := hν.2
  have b7 : β7 ≤ β := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have bt : βt ≤ β := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have bz : βz ≤ β := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have bp : βp ≤ β := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ
  have bh : βh ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβ
  have bd : βd ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβ
  have b6 : β6 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hβ
  have bA : βA ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hβ)
  have bm : βm ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have bcf : βcf ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  obtain ⟨hy, hy0⟩ := hM β bm ν hν
  have F := hA β bA ν hν _ hy hy0
  have hCF := hcf β bcf ν hν
  have ha50 : (50000 : ℝ) ≤ a := F.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := F.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hβ0 : 0 < β := by
    have h100 : (100 : ℝ) ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
    linarith only [h100]
  have hμ0 : 0 < μ := F.hμ.1
  have hμa : μ ≤ a / 4 := by
    have h1 := F.hμ.2; change 4 * μ ≤ a at h1; linarith only [h1]
  -- Pointwise formulas for `refFaDotU` and `refFaDotV` at `x ≥ 0`
  have hFaDotU_eq : refFaDotU ν β x = -(x * (β * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) β)) := by
    have hfun : (fun s => refFaU ν s x) = fun s => -(x * asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) :=
      funext fun s => by unfold refFaU Dyn.profF'; simp only [hx, ↓reduceIte]
    unfold refFaDotU refDot
    rw [hfun, deriv.fun_neg, deriv_const_mul_field]; ring
  have hFaDotV_eq : refFaDotV ν β x = -(x * (β * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) β)) := by
    have hfun : (fun s => refFaV ν s x) = fun s => -(x * asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) - 2 :=
      funext fun s => by unfold refFaV Dyn.profW'; simp only [hx, ↓reduceIte]
    unfold refFaDotV refDot
    rw [hfun, deriv_sub_const, deriv.fun_neg, deriv_const_mul_field]; ring
  -- Split into `x ≤ 3` (`H7_family`) and `3 ≤ x` (backward flux cancellation + `mills_sq`)
  rcases le_total x 3 with hx3 | hx3
  · have hH7_bd := (hH7 β b7 ν hν).1 x ⟨hx, hx3⟩
    rw [hFaDotU_eq, hFaDotV_eq, abs_neg, abs_neg]
    have ha7 : a ^ 7 ≤ (a + 1) ^ 7 := pow_le_pow_left₀ ha0.le (by linarith only [ha1]) 7
    have h1x2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith only [hx])
    have hC7_le : C7 ≤ C_tot := by dsimp only [C_tot]; linarith
    calc |x * (β * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) β)| +
          |x * (β * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) β)|
        ≤ C7 * a ^ 7 * P := hH7_bd
      _ ≤ C_tot * (a + 1) ^ 7 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC7_le ha7 (pow_nonneg ha0.le _) (by positivity)) hP0.le
      _ ≤ C_tot * (a + 1) ^ 7 * P * (1 + x) ^ 2 :=
          le_mul_of_one_le_right (by positivity) h1x2
  · -- Case `3 ≤ x`: both `x ≥ 2` and `x ≥ aR + 80 * log P / P`!
    have hx0 : 0 < x := by linarith only [hx3]
    have hx2 : 2 ≤ x := by linarith only [hx3]
    have hlogP_le : Real.log P ≤ P / 1000 := by
      have hsq : Real.log √P ≤ √P := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hP0)).trans (by linarith)
      have hl2 : Real.log P = 2 * Real.log √P := by rw [Real.log_sqrt hP0.le]; ring
      have hPsq : 2000 * √P ≤ P := by
        have : (2000 : ℝ) ^ 2 ≤ P := by linarith only [hP8]
        have h1' : (2000 : ℝ) ≤ √P := by rw [Real.le_sqrt (by norm_num) hP0.le]; linarith only [this]
        nlinarith only [h1', Real.sq_sqrt hP0.le, Real.sqrt_nonneg P]
      linarith only [hsq, hl2, hPsq]
    have hxh4_le2 : aR β (mZero canonK canonK' β ν) + 20 * 4 * Real.log P / P ≤ 2 := by
      have hR_le : aR β (mZero canonK canonK' β ν) ≤ 3 / 2 := by
        have hηR := F.hηR
        unfold cutZ at hηR
        have hlogβ : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hCF.hPβ
        have hc0 : -2 ≤ innerC0 := by linarith only [innerC0_bounds.1]
        have h1 : innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = 6 * Real.log β := hηR
        have h2 : P * (aR β (mZero canonK canonK' β ν) - 1) ≤ 6 * (P / 1000) + 2 := by
          linarith only [h1, hlogβ, hlogP_le, hc0]
        nlinarith only [h2, hP8]
      have hdiv : 20 * 4 * Real.log P / P ≤ 1 / 2 := by
        rw [div_le_iff₀ hP0]; linarith only [hlogP_le, hP8]
      linarith only [hR_le, hdiv]
    have hxh1_le2 : aR β (mZero canonK canonK' β ν) + 20 * 1 * Real.log P / P ≤ 2 := by
      have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
      have : 20 * 1 * Real.log P / P ≤ 20 * 4 * Real.log P / P :=
        div_le_div_of_nonneg_right (by linarith only [hlogP0]) hP0.le
      linarith only [this, hxh4_le2]
    -- Unpack `flux_param_deriv_tail`, `total_flux_zero`, `fam_point`, `hot_profile_family`, `hot_fdot_family`, `profile_H6`
    obtain ⟨hIw_d, hIf_d, hform_d⟩ := hT β bt ν hν
    obtain ⟨_, _, hIf_0, hf0_int⟩ := hZ0 β bz ν hν
    obtain ⟨_, _, _, hA'1, hA'2, _, hM'5, _, _, _, _, _, _, _, _, _, _, _, hrf⟩ := hP β bp ν hν
    obtain ⟨hμa1, hhot4⟩ := hhot β bh ν hν
    have hdot1 := hdot β bd ν hν
    have hA'_abs : |β * deriv (famA canonK canonK' ν) β| ≤ 3 := by
      rw [abs_of_nonneg (by linarith only [hA'1])]; linarith only [hA'2]
    have hhot_R_F : ∀ t ≥ 2,
        0 ≤ ThermoBlowup.profF canonK canonK' ν β t ∧ ThermoBlowup.profF canonK canonK' ν β t ≤ 1 + t ∧
        0 ≤ profR canonK canonK' ν β t ∧ profR canonK canonK' ν β t ≤ 1 ∧
        |β * deriv (fun s => profR canonK canonK' ν s t) β| ≤ (1 + t) ^ 2 ∧
        |β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β| ≤ 10 ^ 5 * (1 + t) ^ 2 := by
      intro t ht2
      have ht0 : 0 ≤ t := by linarith only [ht2]
      have ht1 : 1 ≤ t := by linarith only [ht2]
      obtain ⟨hf4, _, _, hE4⟩ := hhot4 t (hxh4_le2.trans ht2)
      obtain ⟨fd, hfd_hd, hfd_bd, _⟩ := hdot1 t (hxh1_le2.trans ht2)
      obtain ⟨_, _, rd, _, _, hrd_hd, _, h6_ge1, _⟩ := h6 β b6 ν hν t ht0
      change μ / a ≤ 1 / 4 at hμa1
      have hF0 : 0 ≤ ThermoBlowup.profF canonK canonK' ν β t := (F.fpos t ht0).le
      have h1t_pow : (1 + t) ^ (μ / a) ≤ 1 + t := by
        calc (1 + t) ^ (μ / a) ≤ (1 + t) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [ht0]) (by linarith only [hμa1])
          _ = 1 + t := Real.rpow_one _
      have hP4_le1 : P ^ (-(4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
      have hF_le : ThermoBlowup.profF canonK canonK' ν β t ≤ 1 + t := by
        calc ThermoBlowup.profF canonK canonK' ν β t ≤ P ^ (-(4 : ℝ)) * (1 + t) ^ (μ / a) := hf4
          _ ≤ 1 * (1 + t) := mul_le_mul hP4_le1 h1t_pow (Real.rpow_nonneg (by linarith only [ht0]) _) zero_le_one
          _ = 1 + t := one_mul _
      have hR_nn : 0 ≤ profR canonK canonK' ν β t := by
        unfold profR; exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hF0
      have hR_le_invP2 : profR canonK canonK' ν β t ≤ 12 / P ^ 2 := by
        have hν_inv : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
        have ht2_pos : 0 < t ^ 2 := by positivity
        have h1t_div : (1 + t) / t ^ 2 ≤ 1 := by
          rw [div_le_one ht2_pos]; nlinarith only [ht2]
        have hPmul : P ^ 2 * P ^ (-(4 : ℝ)) = 1 / P ^ 2 := by
          rw [show P ^ (2 : ℕ) = P ^ (2 : ℝ) from (Real.rpow_natCast P 2).symm, ← Real.rpow_add hP0,
            show (2 : ℝ) + -(4 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hP0.le,
            show P ^ (2 : ℝ) = P ^ (2 : ℕ) from Real.rpow_natCast P 2, one_div]
        unfold profR
        calc 1 / ν * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) *
              asmF canonK canonK' β ν (mZero canonK canonK' β ν) t
            ≤ 2 * (6 * P ^ 2 / t ^ 2) * (P ^ (-(4 : ℝ)) * (1 + t)) :=
              mul_le_mul (mul_le_mul hν_inv hE4 (Real.exp_pos _).le zero_le_two)
                (hf4.trans (mul_le_mul_of_nonneg_left h1t_pow (Real.rpow_nonneg hP0.le _))) hF0 (by positivity)
          _ = 12 * (P ^ 2 * P ^ (-(4 : ℝ))) * ((1 + t) / t ^ 2) := by ring
          _ ≤ 12 * (1 / P ^ 2) * 1 := by
              rw [hPmul]; exact mul_le_mul_of_nonneg_left h1t_div (by positivity)
          _ = 12 / P ^ 2 := by ring
      have hR_le1 : profR canonK canonK' ν β t ≤ 1 :=
        hR_le_invP2.trans (by rw [div_le_one (by positivity)]; nlinarith only [hP8])
      have hRd_le : |β * deriv (fun s => profR canonK canonK' ν s t) β| ≤ (1 + t) ^ 2 := by
        have hder_eq : deriv (fun s => profR canonK canonK' ν s t) β = rd := hrd_hd.deriv
        rw [hder_eq]
        have h1 := (h6_ge1 ht1).2
        have h1t_sq : 1 + t ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
        calc |β * rd| ≤ 30600 * P * (1 + t) * profR canonK canonK' ν β t := h1
          _ ≤ 30600 * P * (1 + t) * (12 / P ^ 2) :=
              mul_le_mul_of_nonneg_left hR_le_invP2 (by positivity)
          _ = (367200 / P) * (1 + t) := by field_simp [hP0.ne']; ring
          _ ≤ 1 * (1 + t) := mul_le_mul_of_nonneg_right
              ((div_le_one hP0).mpr (by linarith only [hP8])) (by linarith only [ht0])
          _ ≤ (1 + t) ^ 2 := by linarith only [h1t_sq]
      have hFd_le : |β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β| ≤ 10 ^ 5 * (1 + t) ^ 2 := by
        have hder_eq : deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β = fd := hfd_hd.deriv
        rw [hder_eq]
        change |β * fd| ≤ 100000 * P ^ (1 - (1 : ℝ)) * (1 + t) ^ (1 + μ / a) at hfd_bd
        have hP0_eq : P ^ (1 - (1 : ℝ)) = 1 := by simp
        rw [hP0_eq, mul_one] at hfd_bd
        have hpow : (1 + t) ^ (1 + μ / a) ≤ (1 + t) ^ 2 := by
          calc (1 + t) ^ (1 + μ / a) ≤ (1 + t) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [ht0]) (by linarith only [hμa1])
            _ = (1 + t) ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
        calc |β * fd| ≤ 100000 * (1 + t) ^ (1 + μ / a) := hfd_bd
          _ ≤ 100000 * (1 + t) ^ 2 := mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ = 10 ^ 5 * (1 + t) ^ 2 := by ring
      exact ⟨hF0, hF_le, hR_nn, hR_le1, hRd_le, hFd_le⟩
    -- (a) Bound `|refFaDotV ν β x| = |x * (β * deriv w' β)| ≤ 20 * (1 + x)^2`
    have hV_bd : |refFaDotV ν β x| ≤ 20 * (1 + x) ^ 2 := by
      rw [hFaDotV_eq, abs_neg]
      have hdw_eq := (hform_d x hx).1.deriv
      have hxw' : |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 3 :=
        (hhot4 x (hxh4_le2.trans hx2)).2.2.1
      have hterm1 : |x * (β * deriv (famA canonK canonK' ν) β * x ^ 2 / 2 *
          asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x)| ≤ 5 * (1 + x) ^ 2 := by
        have hre : x * (β * deriv (famA canonK canonK' ν) β * x ^ 2 / 2 *
            asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) =
            (β * deriv (famA canonK canonK' ν) β / 2) * x ^ 2 *
            (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) := by ring
        rw [hre, abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg x)]
        have hx2_le : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith only [hx]
        calc |β * deriv (famA canonK canonK' ν) β| / 2 * x ^ 2 *
              |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x|
            ≤ (3 / 2) * (1 + x) ^ 2 * 3 :=
              mul_le_mul (mul_le_mul (by linarith only [hA'_abs]) hx2_le (sq_nonneg _) (by norm_num))
                hxw' (abs_nonneg _) (by positivity)
          _ ≤ 5 * (1 + x) ^ 2 := by nlinarith only [sq_nonneg (1 + x)]
      have hMills_a := mills_sq ha0 hx0 (by nlinarith only [ha50, hx2])
      have hterm2 : |x * (Real.exp (a * x ^ 2 / 2) *
          ∫ t in Ioi x, gw a t *
            (-(β * deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
              (2 * (β * deriv (famA canonK canonK' ν) β) - β * deriv (fun s => profR canonK canonK' ν s t) β)))| ≤
          15 * (1 + x) ^ 2 := by
        have hint_le : ‖∫ t in Ioi x, gw a t *
            (-(β * deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
              (2 * (β * deriv (famA canonK canonK' ν) β) - β * deriv (fun s => profR canonK canonK' ν s t) β))‖ ≤
            ∫ t in Ioi x, (4 * a) * (gw a t * (1 + t) ^ 2) := by
          refine norm_integral_le_of_norm_le (hMills_a.1.const_mul (4 * a)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht2 : 2 ≤ t := le_trans hx2 (mem_Ioi.mp ht).le
          have ht0 : 0 ≤ t := by linarith only [ht2]
          obtain ⟨_, _, hR0, hR1, hRd, _⟩ := hhot_R_F t ht2
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a t)]
          have h2a_R : |2 * a - profR canonK canonK' ν β t| ≤ 2 * a := by
            rw [abs_of_nonneg (by linarith only [ha50, hR1])]; linarith only [hR0]
          have h1 : |-(β * deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t)| ≤
              3 * a * (1 + t) ^ 2 := by
            rw [abs_mul, abs_neg, abs_div, abs_two, abs_mul, abs_of_nonneg (sq_nonneg t)]
            have ht2_le : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
            calc |β * deriv (famA canonK canonK' ν) β| * t ^ 2 / 2 * |2 * a - profR canonK canonK' ν β t|
                ≤ (3 * (1 + t) ^ 2 / 2) * (2 * a) :=
                  mul_le_mul (div_le_div_of_nonneg_right
                    (mul_le_mul hA'_abs ht2_le (sq_nonneg _) (by norm_num)) zero_le_two)
                    h2a_R (abs_nonneg _) (by positivity)
              _ = 3 * a * (1 + t) ^ 2 := by ring
          have h2 : |2 * (β * deriv (famA canonK canonK' ν) β) -
              β * deriv (fun s => profR canonK canonK' ν s t) β| ≤ a * (1 + t) ^ 2 := by
            have h1t : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith only [ht0])
            have htri := abs_sub (2 * (β * deriv (famA canonK canonK' ν) β))
              (β * deriv (fun s => profR canonK canonK' ν s t) β)
            rw [abs_mul, abs_two] at htri
            nlinarith only [htri, hA'_abs, hRd, h1t, ha50]
          have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
          calc gw a t * |_| ≤ gw a t * (3 * a * (1 + t) ^ 2 + a * (1 + t) ^ 2) :=
                mul_le_mul_of_nonneg_left hsum (gw_pos a t).le
            _ = 4 * a * (gw a t * (1 + t) ^ 2) := by ring
        rw [integral_const_mul] at hint_le
        have hgw_inv : Real.exp (a * x ^ 2 / 2) * gw a x = 1 := by
          unfold gw; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        rw [abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
        calc x * (Real.exp (a * x ^ 2 / 2) * ‖_‖)
            ≤ x * (Real.exp (a * x ^ 2 / 2) * (4 * a * (2 * (gw a x * (1 + x) ^ 2) / (a * x)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hint_le.trans (mul_le_mul_of_nonneg_left hMills_a.2 (by positivity))) (Real.exp_pos _).le) hx0.le
          _ = 8 * (Real.exp (a * x ^ 2 / 2) * gw a x) * (1 + x) ^ 2 := by
              field_simp [ha0.ne', hx0.ne']; ring
          _ = 8 * (1 + x) ^ 2 := by rw [hgw_inv, mul_one]
          _ ≤ 15 * (1 + x) ^ 2 := by nlinarith only [sq_nonneg (1 + x)]
      -- Combine the two terms using `hdw_eq`
      have hcomb : x * (β * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) β) =
          x * (β * deriv (famA canonK canonK' ν) β * x ^ 2 / 2 *
            asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) -
          x * (Real.exp (a * x ^ 2 / 2) *
            ∫ t in Ioi x, gw a t *
              (-(β * deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
                (2 * (β * deriv (famA canonK canonK' ν) β) - β * deriv (fun s => profR canonK canonK' ν s t) β))) := by
        change deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) β =
            deriv (famA canonK canonK' ν) β * x ^ 2 / 2 *
              asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x -
            Real.exp (a * x ^ 2 / 2) *
              ∫ t in Ioi x, gw a t *
                (-(deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
                  (2 * deriv (famA canonK canonK' ν) β - deriv (fun s => profR canonK canonK' ν s t) β)) at hdw_eq
        rw [hdw_eq]
        have hpull : β * ∫ t in Ioi x, gw a t *
            (-(deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
              (2 * deriv (famA canonK canonK' ν) β - deriv (fun s => profR canonK canonK' ν s t) β)) =
            ∫ t in Ioi x, gw a t *
              (-(β * deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
                (2 * (β * deriv (famA canonK canonK' ν) β) - β * deriv (fun s => profR canonK canonK' ν s t) β)) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
        calc x * (β * (deriv (famA canonK canonK' ν) β * x ^ 2 / 2 *
                asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x -
              Real.exp (a * x ^ 2 / 2) * ∫ t in Ioi x, gw a t *
                (-(deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
                  (2 * deriv (famA canonK canonK' ν) β - deriv (fun s => profR canonK canonK' ν s t) β))))
            = x * (β * deriv (famA canonK canonK' ν) β * x ^ 2 / 2 *
                asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) -
              x * (Real.exp (a * x ^ 2 / 2) * (β * ∫ t in Ioi x, gw a t *
                (-(deriv (famA canonK canonK' ν) β * t ^ 2 / 2) * (2 * a - profR canonK canonK' ν β t) +
                  (2 * deriv (famA canonK canonK' ν) β - deriv (fun s => profR canonK canonK' ν s t) β)))) := by ring
          _ = _ := by rw [hpull]
      rw [hcomb]
      exact (abs_sub _ _).trans (by linarith only [hterm1, hterm2])
    -- (b) Bound `|refFaDotU ν β x| = |x * (β * deriv f' β)| ≤ 10^7 * (1 + x)^2` via `(t^2 - x^2)/2` cancellation!
    have hU_bd : |refFaDotU ν β x| ≤ 10 ^ 7 * (1 + x) ^ 2 := by
      rw [hFaDotU_eq, abs_neg]
      have hdf_eq := (hform_d x hx).2.deriv
      let A : ℝ := a / ν
      have hA_ge : a ≤ A := by dsimp only [A]; rw [le_div_iff₀ hν0]; nlinarith only [ha50, hν2]
      have hA0 : 0 < A := by linarith only [ha50, hA_ge]
      change IntegrableOn (fun t => gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν)) (Ioi 0) at hIf_0
      change (∫ t in Ioi (0 : ℝ), gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν)) = 0 at hf0_int
      have hrf_x : gw A x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x =
          ∫ t in (0 : ℝ)..x, gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) := hrf x hx
      -- Express `asmF' x = -exp(A x^2 / 2) * ∫_{Ioi x} gw A t * (profR t - μ * profF t / ν)`
      have hf'_tail : asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x =
          -Real.exp (A * x ^ 2 / 2) *
            ∫ t in Ioi x, gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) := by
        have hsplit := intervalIntegral.integral_interval_add_Ioi hIf_0 (hIf_0.mono_set (Ioi_subset_Ioi hx))
        rw [hf0_int, ← hrf_x] at hsplit
        have hneg : gw A x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x =
            -∫ t in Ioi x, gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) := by
          linarith only [hsplit]
        have hgw_inv : Real.exp (A * x ^ 2 / 2) * gw A x = 1 := by
          unfold gw; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x
            = (Real.exp (A * x ^ 2 / 2) * gw A x) * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
                rw [hgw_inv, one_mul]
          _ = Real.exp (A * x ^ 2 / 2) * (gw A x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) := by ring
          _ = -Real.exp (A * x ^ 2 / 2) *
                ∫ t in Ioi x, gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) := by
                rw [hneg]; ring
      -- Combine `A' x^2 / 2 * f'(x)` with the `-A' t^2 / 2` term inside the integral!
      have hcomb : x * (β * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) β) =
          x * (Real.exp (A * x ^ 2 / 2) *
            ∫ t in Ioi x, gw A t *
              (((β * deriv (famA canonK canonK' ν) β / ν) * (t ^ 2 - x ^ 2) / 2) *
                  (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) -
                (β * deriv (fun s => profR canonK canonK' ν s t) β -
                  (β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                    μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν))) := by
        change deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) β =
            deriv (famA canonK canonK' ν) β / ν * x ^ 2 / 2 *
              asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x -
            Real.exp (A * x ^ 2 / 2) *
              ∫ t in Ioi x, gw A t *
                (-(deriv (famA canonK canonK' ν) β / ν * t ^ 2 / 2) *
                    (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) +
                  (deriv (fun s => profR canonK canonK' ν s t) β -
                    (deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                      μ * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β) / ν)) at hdf_eq
        rw [hdf_eq, hf'_tail]
        have hI1 : IntegrableOn (fun t =>
            (-(β * deriv (famA canonK canonK' ν) β / ν * x ^ 2 / 2)) *
              (gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν))) (Ioi x) :=
          (hIf_0.mono_set (Ioi_subset_Ioi hx)).const_mul _
        have hI2 : IntegrableOn (fun t =>
            β * (gw A t *
              (-(deriv (famA canonK canonK' ν) β / ν * t ^ 2 / 2) *
                  (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) +
                (deriv (fun s => profR canonK canonK' ν s t) β -
                  (deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                    μ * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β) / ν)))) (Ioi x) := by
          change IntegrableOn (fun t => gw A t *
              (-(deriv (famA canonK canonK' ν) β / ν * t ^ 2 / 2) *
                  (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) +
                (deriv (fun s => profR canonK canonK' ν s t) β -
                  (deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                    μ * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β) / ν))) (Ioi 0) at hIf_d
          exact (hIf_d.mono_set (Ioi_subset_Ioi hx)).const_mul β
        have hmerge : -(β * deriv (famA canonK canonK' ν) β / ν * x ^ 2 / 2) *
              (∫ t in Ioi x, gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν)) -
            β * (∫ t in Ioi x, gw A t *
              (-(deriv (famA canonK canonK' ν) β / ν * t ^ 2 / 2) *
                  (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) +
                (deriv (fun s => profR canonK canonK' ν s t) β -
                  (deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                    μ * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β) / ν))) =
            ∫ t in Ioi x, gw A t *
              (((β * deriv (famA canonK canonK' ν) β / ν) * (t ^ 2 - x ^ 2) / 2) *
                  (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) -
                (β * deriv (fun s => profR canonK canonK' ν s t) β -
                  (β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                    μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν)) := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hI1 hI2]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
        calc x * (β * (deriv (famA canonK canonK' ν) β / ν * x ^ 2 / 2 *
                (-Real.exp (A * x ^ 2 / 2) * ∫ t in Ioi x, gw A t *
                  (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν)) -
              Real.exp (A * x ^ 2 / 2) * ∫ t in Ioi x, gw A t *
                (-(deriv (famA canonK canonK' ν) β / ν * t ^ 2 / 2) *
                    (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) +
                  (deriv (fun s => profR canonK canonK' ν s t) β -
                    (deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                      μ * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β) / ν))))
            = x * (Real.exp (A * x ^ 2 / 2) * (-(β * deriv (famA canonK canonK' ν) β / ν * x ^ 2 / 2) *
                (∫ t in Ioi x, gw A t * (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν)) -
              β * (∫ t in Ioi x, gw A t *
                (-(deriv (famA canonK canonK' ν) β / ν * t ^ 2 / 2) *
                    (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) +
                  (deriv (fun s => profR canonK canonK' ν s t) β -
                    (deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                      μ * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β) / ν))))) := by ring
          _ = _ := by rw [hmerge]
      rw [hcomb, abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
      -- Bound the integrand by `10^6 * A * gw (A/2) t * exp((A/2) x^2 / 2) * (1 + t)^2`
      -- Actually keep `exp(-A x^2 / 2)` inside via `gw A t * (A(t^2-x^2)/2) ≤ 2 * exp(-A x^2 / 4) * gw (A/2) t`!
      have hMills_half := mills_sq (half_pos hA0) hx0 (by nlinarith only [ha50, hA_ge, hx2])
      have hM_int : ‖∫ t in Ioi x, gw A t *
          (((β * deriv (famA canonK canonK' ν) β / ν) * (t ^ 2 - x ^ 2) / 2) *
              (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) -
            (β * deriv (fun s => profR canonK canonK' ν s t) β -
              (β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν))‖ ≤
          ∫ t in Ioi x, (10 ^ 6 * A * Real.exp (-(A / 2 * x ^ 2 / 2))) * (gw (A / 2) t * (1 + t) ^ 2) := by
        refine norm_integral_le_of_norm_le (hMills_half.1.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htx : x < t := mem_Ioi.mp ht
        have ht2 : 2 ≤ t := le_trans hx2 htx.le
        have ht0 : 0 ≤ t := by linarith only [ht2]
        obtain ⟨hF0, hF1, hR0, hR1, hRd, hFd⟩ := hhot_R_F t ht2
        have hν_inv : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
        have hu_nn : 0 ≤ A * (t ^ 2 - x ^ 2) / 2 := by
          have : 0 ≤ t ^ 2 - x ^ 2 := by nlinarith only [hx0, htx]
          positivity
        -- Key exponential inequality: `gw A t * (A*(t^2 - x^2)/2) ≤ 2 * exp(-A/2 * x^2 / 2) * gw (A/2) t`
        have hgw_u : gw A t * (A * (t ^ 2 - x ^ 2) / 2) ≤
            2 * Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t := by
          have hu_exp : A * (t ^ 2 - x ^ 2) / 2 ≤ 2 * Real.exp (A * (t ^ 2 - x ^ 2) / 4) := by
            have := Real.add_one_le_exp (A * (t ^ 2 - x ^ 2) / 4); linarith only [this]
          have hexp_eq : gw A t * Real.exp (A * (t ^ 2 - x ^ 2) / 4) =
              Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t := by
            unfold gw; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc gw A t * (A * (t ^ 2 - x ^ 2) / 2)
              ≤ gw A t * (2 * Real.exp (A * (t ^ 2 - x ^ 2) / 4)) :=
                mul_le_mul_of_nonneg_left hu_exp (gw_pos A t).le
            _ = 2 * (gw A t * Real.exp (A * (t ^ 2 - x ^ 2) / 4)) := by ring
            _ = 2 * Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t := by rw [hexp_eq]; ring
        have hgw_plain : gw A t ≤ Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t := by
          unfold gw; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [hu_nn]
        -- Bound factor 1: `|(β a' / ν) / A * (profR - μ f / ν)| ≤ 12 * (1 + t)^2`
        have hfac1 : |profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν| ≤ A * (1 + t) ^ 2 := by
          have hμF : μ * ThermoBlowup.profF canonK canonK' ν β t / ν ≤ (A / 2) * (1 + t) := by
            have h1 : μ / ν ≤ A / 2 := by
              dsimp only [A]; rw [div_right_comm]
              exact div_le_div_of_nonneg_right (by linarith only [hμa, ha0]) hν0.le
            calc μ * ThermoBlowup.profF canonK canonK' ν β t / ν = (μ / ν) * ThermoBlowup.profF canonK canonK' ν β t := by ring
              _ ≤ (A / 2) * (1 + t) := mul_le_mul h1 hF1 hF0 (by positivity)
          have h1t : 1 + t ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
          have h1t2 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith only [ht0])
          have htri := abs_sub (profR canonK canonK' ν β t) (μ * ThermoBlowup.profF canonK canonK' ν β t / ν)
          rw [abs_of_nonneg hR0, abs_of_nonneg (by positivity : 0 ≤ μ * ThermoBlowup.profF canonK canonK' ν β t / ν)] at htri
          nlinarith only [htri, hR1, hμF, h1t, h1t2, hA_ge, ha50]
        have htermA : gw A t * |((β * deriv (famA canonK canonK' ν) β / ν) * (t ^ 2 - x ^ 2) / 2) *
            (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν)| ≤
            12 * Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t * (1 + t) ^ 2 := by
          have hre : ((β * deriv (famA canonK canonK' ν) β / ν) * (t ^ 2 - x ^ 2) / 2) =
              ((β * deriv (famA canonK canonK' ν) β) / (ν * A)) * (A * (t ^ 2 - x ^ 2) / 2) := by
            field_simp [hν0.ne', hA0.ne']
          have hcoefA : |β * deriv (famA canonK canonK' ν) β / (ν * A)| ≤ 6 / A := by
            rw [abs_div, abs_of_pos (mul_pos hν0 hA0)]
            calc |β * deriv (famA canonK canonK' ν) β| / (ν * A)
                ≤ 3 / (ν * A) := div_le_div_of_nonneg_right hA'_abs (mul_pos hν0 hA0).le
              _ = 3 * (1 / ν) / A := by ring
              _ ≤ 3 * 2 / A := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hν_inv (by norm_num)) hA0.le
              _ = 6 / A := by ring
          rw [hre, abs_mul, abs_mul, abs_of_nonneg hu_nn]
          calc gw A t * (|β * deriv (famA canonK canonK' ν) β / (ν * A)| * (A * (t ^ 2 - x ^ 2) / 2) *
                |profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν|)
              = (gw A t * (A * (t ^ 2 - x ^ 2) / 2)) *
                  (|β * deriv (famA canonK canonK' ν) β / (ν * A)| *
                    |profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν|) := by ring
            _ ≤ (2 * Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t) * ((6 / A) * (A * (1 + t) ^ 2)) :=
                mul_le_mul hgw_u (mul_le_mul hcoefA hfac1 (abs_nonneg _) (by positivity))
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (by positivity) (gw_pos _ _).le)
            _ = 12 * Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t * (1 + t) ^ 2 := by
                field_simp [hA0.ne']; ring
        -- Bound factor 2: `|β R' - (β μ' f + μ β f') / ν| ≤ 10^5 * A * (1 + t)^2`
        have htermB : |β * deriv (fun s => profR canonK canonK' ν s t) β -
            (β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
              μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν| ≤
            10 ^ 5 * A * (1 + t) ^ 2 := by
          have h1t : 1 + t ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
          have hnum : |β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
              μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)| ≤
              (5 * μ + 10 ^ 5 * μ) * (1 + t) ^ 2 := by
            have h1 : |β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t| ≤
                5 * μ * (1 + t) ^ 2 := by
              rw [abs_mul, abs_of_nonneg hF0]
              exact mul_le_mul hM'5 (hF1.trans h1t) hF0 (by positivity)
            have h2 : |μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)| ≤
                10 ^ 5 * μ * (1 + t) ^ 2 := by
              rw [abs_mul, abs_of_pos hμ0]
              calc μ * |β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β|
                  ≤ μ * (10 ^ 5 * (1 + t) ^ 2) := mul_le_mul_of_nonneg_left hFd hμ0.le
                _ = 10 ^ 5 * μ * (1 + t) ^ 2 := by ring
            exact (abs_add_le _ _).trans (by linarith only [h1, h2])
          have hdiv : |(β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
              μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν| ≤
              5 * 10 ^ 4 * A * (1 + t) ^ 2 := by
            rw [abs_div, abs_of_pos hν0]
            have hμν : (5 + 10 ^ 5) * μ / ν ≤ 5 * 10 ^ 4 * A := by
              dsimp only [A]
              have : (5 + 10 ^ 5) * μ ≤ 5 * 10 ^ 4 * a := by linarith only [hμa, ha50]
              calc (5 + 10 ^ 5) * μ / ν ≤ (5 * 10 ^ 4 * a) / ν := div_le_div_of_nonneg_right this hν0.le
                _ = 5 * 10 ^ 4 * (a / ν) := by ring
            calc |_| / ν ≤ (5 * μ + 10 ^ 5 * μ) * (1 + t) ^ 2 / ν := div_le_div_of_nonneg_right hnum hν0.le
              _ = ((5 + 10 ^ 5) * μ / ν) * (1 + t) ^ 2 := by ring
              _ ≤ (5 * 10 ^ 4 * A) * (1 + t) ^ 2 := mul_le_mul_of_nonneg_right hμν (sq_nonneg _)
          have htri := abs_sub (β * deriv (fun s => profR canonK canonK' ν s t) β)
            ((β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
              μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν)
          have hsq : 0 ≤ (1 + t) ^ 2 := sq_nonneg _
          nlinarith only [htri, hRd, hdiv, hA_ge, ha50, hsq]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos A t)]
        have htri := abs_sub (((β * deriv (famA canonK canonK' ν) β / ν) * (t ^ 2 - x ^ 2) / 2) *
            (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν))
            (β * deriv (fun s => profR canonK canonK' ν s t) β -
              (β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν)
        have hgw2_nn : 0 ≤ gw (A / 2) t := (gw_pos (A / 2) t).le
        have hB' : gw A t * |β * deriv (fun s => profR canonK canonK' ν s t) β -
            (β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
              μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν| ≤
            10 ^ 5 * A * Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t * (1 + t) ^ 2 := by
          calc gw A t * |_| ≤ (Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t) * (10 ^ 5 * A * (1 + t) ^ 2) :=
                mul_le_mul hgw_plain htermB (abs_nonneg _) (by positivity)
            _ = 10 ^ 5 * A * Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t * (1 + t) ^ 2 := by ring
        have hsum_AB : gw A t * |((β * deriv (famA canonK canonK' ν) β / ν) * (t ^ 2 - x ^ 2) / 2) *
              (profR canonK canonK' ν β t - μ * ThermoBlowup.profF canonK canonK' ν β t / ν) -
            (β * deriv (fun s => profR canonK canonK' ν s t) β -
              (β * deriv (famMu canonK canonK' ν) β * ThermoBlowup.profF canonK canonK' ν β t +
                μ * (β * deriv (fun s => ThermoBlowup.profF canonK canonK' ν s t) β)) / ν)| ≤
            (12 + 10 ^ 5 * A) * (Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t * (1 + t) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left htri (gw_pos A t).le
          rw [mul_add] at h1
          linarith only [h1, htermA, hB']
        have hnn_g : 0 ≤ Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t * (1 + t) ^ 2 := by positivity
        have hA_big : 12 + 10 ^ 5 * A ≤ 10 ^ 6 * A := by linarith only [hA_ge, ha50]
        calc gw A t * |_| ≤ (12 + 10 ^ 5 * A) * (Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t * (1 + t) ^ 2) := hsum_AB
          _ ≤ (10 ^ 6 * A) * (Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) t * (1 + t) ^ 2) :=
              mul_le_mul_of_nonneg_right hA_big hnn_g
          _ = 10 ^ 6 * A * Real.exp (-(A / 2 * x ^ 2 / 2)) * (gw (A / 2) t * (1 + t) ^ 2) := by ring
      rw [integral_const_mul] at hM_int
      have hexp_cancel : Real.exp (A * x ^ 2 / 2) * (Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) x) = 1 := by
        unfold gw; rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc x * (Real.exp (A * x ^ 2 / 2) * ‖_‖)
          ≤ x * (Real.exp (A * x ^ 2 / 2) *
              (10 ^ 6 * A * Real.exp (-(A / 2 * x ^ 2 / 2)) * (2 * (gw (A / 2) x * (1 + x) ^ 2) / (A / 2 * x)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hM_int.trans (mul_le_mul_of_nonneg_left hMills_half.2 (by positivity))) (Real.exp_pos _).le) hx0.le
        _ = 4 * 10 ^ 6 * (Real.exp (A * x ^ 2 / 2) * (Real.exp (-(A / 2 * x ^ 2 / 2)) * gw (A / 2) x)) * (1 + x) ^ 2 := by
            field_simp [hA0.ne', hx0.ne']; ring
        _ = 4 * 10 ^ 6 * (1 + x) ^ 2 := by rw [hexp_cancel, mul_one]
        _ ≤ 10 ^ 7 * (1 + x) ^ 2 := by nlinarith only [sq_nonneg (1 + x)]
    -- Combine `hU_bd` and `hV_bd`
    have h1a7 : 1 ≤ (a + 1) ^ 7 := one_le_pow₀ (by linarith only [ha1])
    have h108 : (10 : ℝ) ^ 8 ≤ C_tot := by dsimp only [C_tot]; linarith only [hC7]
    have h1P : 1 ≤ (a + 1) ^ 7 * P := one_le_mul_of_one_le_of_one_le h1a7 hP1
    have htot_c : 10 ^ 7 + 20 ≤ C_tot * (a + 1) ^ 7 * P := by nlinarith only [h108, h1P]
    calc |refFaDotU ν β x| + |refFaDotV ν β x|
        ≤ (10 ^ 7 + 20) * (1 + x) ^ 2 := by linarith only [hU_bd, hV_bd]
      _ ≤ C_tot * (a + 1) ^ 7 * P * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right htot_c (sq_nonneg _)

/-! ### 4. N10: `geomprepv4_Fa_diff_final` (`Dyn.VIIA.Need.geomprepv4_Fa_diff ν C`) -/

set_option maxHeartbeats 1600000 in
/-- **N10 (`Dyn.VIIA.Need.geomprepv4_Fa_diff ν C`)**: holds unconditionally for every `C : CutsData`
and `ν ∈ [1/2, 1)` (zero extra cut conditions!). Also proves the sharper `X²` estimate
`x2Norm as (refFaU β₂ - refFaU β₁) (refFaV β₂ - refFaV β₁) ≤ N(as) * |log β₂ - log β₁| * Ps^(3/2)`
reused directly by N11 Part (2). -/
lemma geomprepv4_Fa_diff_and_x2 {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData) :
    ∃ (N : PosPoly) (β₀ : ℝ), 4 < β₀ ∧
      ∀ βs β₁ β₂ : ℝ, β₀ ≤ βs → β₀ ≤ β₁ → β₀ ≤ β₂ →
        |refA ν βs - refA ν β₁| ≤ 1 → |refA ν βs - refA ν β₂| ≤ 1 →
        prepFnNorm (refA ν βs) (refP ν βs) C.H C.Jsp C.Kout
            (fun x => refFaU ν β₂ x - refFaU ν β₁ x) (fun x => refFaV ν β₂ x - refFaV ν β₁ x) ≤
          N.eval (refA ν βs) * |Real.log β₂ - Real.log β₁| * (refP ν βs) ^ 2 ∧
        x2Norm (refA ν βs) (fun x => refFaU ν β₂ x - refFaU ν β₁ x)
            (fun x => refFaV ν β₂ x - refFaV ν β₁ x) ≤
          N.eval (refA ν βs) * |Real.log β₂ - Real.log β₁| * (refP ν βs) ^ (3 / 2 : ℝ) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_nb, hβ_nb4, hnb_prof, hnb_lip, hnb_mono, hnb_near⟩ := nearby_profile_estimates hνI C
  obtain ⟨C_env, hC_env0, β_env, _, henv⟩ := refFaDot_quad_envelope
  obtain ⟨β_hd, _, hhd⟩ := Dyn.VI.refFa_param_hasDerivAt
  obtain ⟨β_fh, hfh⟩ := fadot_hot_family canonColdFamily (B := C.H + 1) (by linarith only [C.hH])
  have hI4_gw : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw 1 x) (Ioi 0) :=
    integrableOn_one_add_pow_gw1 4
  let M4 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
  have hM4_nn : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  let C_tot : ℝ := 1000 * C_env * (2 ^ 7) * (√M4 + 1) + 2 * 10 ^ 6 * 4 ^ (C.H + 2) + 1
  have hC_tot0 : 0 < C_tot := by positivity
  let N : PosPoly := (PosPoly.const C_tot hC_tot0).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow 7)
  let β₀ : ℝ := max (max β_nb β_env) (max β_hd β_fh)
  refine ⟨N, β₀, lt_of_lt_of_le hβ_nb4 ((le_max_left _ _).trans (le_max_left _ _)),
    fun βs β₁ β₂ hβs hβ₁ hβ₂ hnear₁ hnear₂ => ?_⟩
  have hβ_nb_le : β_nb ≤ β₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hβ_env_le : β_env ≤ β₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hβ_hd_le : β_hd ≤ β₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hβ_fh_le : β_fh ≤ β₀ := (le_max_right _ _).trans (le_max_right _ _)
  let as := refA ν βs
  let Ps := refP ν βs
  obtain ⟨has50, hPs8, _, _, _⟩ := hnb_prof βs (hβ_nb_le.trans hβs)
  have has0 : 0 < as := by linarith only [has50]
  have has1 : 1 ≤ as := by linarith only [has50]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hβ₁0 : 0 < β₁ := by linarith only [hβ_nb4, hβ_nb_le, hβ₁]
  have hβ₂0 : 0 < β₂ := by linarith only [hβ_nb4, hβ_nb_le, hβ₂]
  have hN_eval : N.eval as = C_tot * (as + 1) ^ 7 := by
    simp only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  -- Every `β ∈ Icc (min β₁ β₂) (max β₁ β₂)` satisfies `β ≥ β₀` and `|as - refA ν β| ≤ 1`!
  have hmid : ∀ β ∈ Icc (min β₁ β₂) (max β₁ β₂), β₀ ≤ β ∧ |as - refA ν β| ≤ 1 := by
    intro β hβ
    have hβ_ge : β₀ ≤ β := (le_min hβ₁ hβ₂).trans hβ.1
    have hlo : min (refA ν β₁) (refA ν β₂) ≤ refA ν β := by
      rcases le_total β₁ β₂ with h12 | h12
      · rw [min_eq_left h12] at hβ
        exact (min_le_left _ _).trans (hnb_mono β₁ β (hβ_nb_le.trans hβ₁) hβ.1)
      · rw [min_eq_right h12] at hβ
        exact (min_le_right _ _).trans (hnb_mono β₂ β (hβ_nb_le.trans hβ₂) hβ.1)
    have hhi : refA ν β ≤ max (refA ν β₁) (refA ν β₂) := by
      rcases le_total β₁ β₂ with h12 | h12
      · rw [max_eq_right h12] at hβ
        exact (hnb_mono β β₂ (hβ_nb_le.trans hβ_ge) hβ.2).trans (le_max_right _ _)
      · rw [max_eq_left h12] at hβ
        exact (hnb_mono β β₁ (hβ_nb_le.trans hβ_ge) hβ.2).trans (le_max_left _ _)
    have h1 := abs_le.mp hnear₁
    have h2 := abs_le.mp hnear₂
    refine ⟨hβ_ge, abs_le.mpr ⟨?_, ?_⟩⟩
    · have : max (refA ν β₁) (refA ν β₂) ≤ as + 1 := max_le (by linarith only [h1.1]) (by linarith only [h2.1])
      linarith only [hhi, this]
    · have : as - 1 ≤ min (refA ν β₁) (refA ν β₂) := le_min (by linarith only [h1.2]) (by linarith only [h2.2])
      linarith only [hlo, this]
  -- Pointwise global quadratic bound via `mvt_log_beta` + `refFaDot_quad_envelope`
  obtain ⟨M_pt, hM_pt_eq⟩ : ∃ x, x = 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * |Real.log β₂ - Real.log β₁| := ⟨_, rfl⟩
  have hM_pt_nn : 0 ≤ M_pt := by rw [hM_pt_eq]; positivity
  have hpt_diff : ∀ x ≥ 0,
      |refFaU ν β₂ x - refFaU ν β₁ x| ≤ M_pt * (1 + x) ^ 2 ∧
      |refFaV ν β₂ x - refFaV ν β₁ x| ≤ M_pt * (1 + x) ^ 2 := by
    intro x hx
    have hbd_dot : ∀ β ∈ Icc (min β₁ β₂) (max β₁ β₂),
        |refFaDotU ν β x| + |refFaDotV ν β x| ≤ 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2 := by
      intro β hβ
      obtain ⟨hβ0, hnear⟩ := hmid β hβ
      obtain ⟨_, _, hP_le, _⟩ := hnb_near βs β (hβ_nb_le.trans hβs) (hβ_nb_le.trans hβ0) hnear
      have ha_le : refA ν β + 1 ≤ 2 * (as + 1) := by
        have := (abs_le.mp hnear).1; linarith only [this, has1]
      have ha_nn : 0 ≤ refA ν β + 1 := by linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).1]
      have ha7 : (refA ν β + 1) ^ 7 ≤ 2 ^ 7 * (as + 1) ^ 7 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ ha_nn ha_le 7
      have henv_β := henv β (hβ_env_le.trans hβ0) ν hνI x hx
      have hP0_β : 0 < refP ν β := by linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).2.1]
      calc |refFaDotU ν β x| + |refFaDotV ν β x|
          ≤ C_env * (refA ν β + 1) ^ 7 * refP ν β * (1 + x) ^ 2 := henv_β
        _ ≤ C_env * (2 ^ 7 * (as + 1) ^ 7) * (4 * Ps) * (1 + x) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine mul_le_mul (mul_le_mul_of_nonneg_left ha7 hC_env0.le) hP_le hP0_β.le (by positivity)
        _ = 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2 := by ring
    constructor
    · have hm := mvt_log_beta (g := fun β => refFaU ν β x)
          (g' := fun β => deriv (fun b => refFaU ν b x) β)
          (M := 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2) hβ₁0 hβ₂0 (by positivity)
          (fun β hβ => (hhd β (hβ_hd_le.trans (hmid β hβ).1) ν hνI x).1)
          (fun β hβ => by
            have h1 := hbd_dot β hβ
            change |refFaDotU ν β x| ≤ _
            linarith only [h1, abs_nonneg (refFaDotV ν β x)])
      refine hm.trans_eq ?_; rw [hM_pt_eq]; ring
    · have hm := mvt_log_beta (g := fun β => refFaV ν β x)
          (g' := fun β => deriv (fun b => refFaV ν b x) β)
          (M := 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2) hβ₁0 hβ₂0 (by positivity)
          (fun β hβ => (hhd β (hβ_hd_le.trans (hmid β hβ).1) ν hνI x).2)
          (fun β hβ => by
            have h1 := hbd_dot β hβ
            change |refFaDotV ν β x| ≤ _
            linarith only [h1, abs_nonneg (refFaDotU ν β x)])
      refine hm.trans_eq ?_; rw [hM_pt_eq]; ring
  -- `X²` norm bound: `x2Norm as Δu Δv ≤ √2 * M_pt * √M4`
  have hx2_bd : x2Norm as (fun x => refFaU ν β₂ x - refFaU ν β₁ x)
      (fun x => refFaV ν β₂ x - refFaV ν β₁ x) ≤ 2 * M_pt * √M4 := by
    unfold x2Norm
    have hint_le : ∫ x in Ioi (0 : ℝ),
        ((refFaU ν β₂ x - refFaU ν β₁ x) ^ 2 + (refFaV ν β₂ x - refFaV ν β₁ x) ^ 2) * gw as x ≤
        (2 * M_pt) ^ 2 * M4 := by
      dsimp only [M4]
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg ?_ (hI4_gw.const_mul _) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have := (gw_pos as x).le; positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        obtain ⟨hu, hv⟩ := hpt_diff x hx0
        have hu2 : (refFaU ν β₂ x - refFaU ν β₁ x) ^ 2 ≤ M_pt ^ 2 * (1 + x) ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hu 2
          rw [sq_abs] at this
          linarith only [this, show (M_pt * (1 + x) ^ 2) ^ 2 = M_pt ^ 2 * (1 + x) ^ 4 by ring]
        have hv2 : (refFaV ν β₂ x - refFaV ν β₁ x) ^ 2 ≤ M_pt ^ 2 * (1 + x) ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hv 2
          rw [sq_abs] at this
          linarith only [this, show (M_pt * (1 + x) ^ 2) ^ 2 = M_pt ^ 2 * (1 + x) ^ 4 by ring]
        have hgw_le : gw as x ≤ gw 1 x := by
          unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [has1, sq_nonneg x]
        calc ((refFaU ν β₂ x - refFaU ν β₁ x) ^ 2 + (refFaV ν β₂ x - refFaV ν β₁ x) ^ 2) * gw as x
            ≤ (2 * M_pt ^ 2 * (1 + x) ^ 4) * gw 1 x :=
              mul_le_mul (by linarith only [hu2, hv2]) hgw_le (gw_pos as x).le (by positivity)
          _ ≤ (2 * M_pt) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
              have hnn : 0 ≤ (1 + x) ^ 4 * gw 1 x := mul_nonneg (pow_nonneg (by linarith only [hx0]) 4) (gw_pos 1 x).le
              nlinarith only [sq_nonneg M_pt, hnn]
    calc √(∫ x in Ioi (0 : ℝ), _) ≤ √((2 * M_pt) ^ 2 * M4) := Real.sqrt_le_sqrt hint_le
      _ = 2 * M_pt * √M4 := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- Hot tail bound on `x ≥ cutPoint C.Kout Ps` via `mvt_log_beta` + `fadot_hot_family (B := C.H + 1)`
  have hhot_bd : ∀ x ≥ 1 + (C.Kout * Real.log Ps - innerC0) / Ps,
      (1 + x) ^ (-C.Jsp) * |refFaU ν β₂ x - refFaU ν β₁ x| ≤
        2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * |Real.log β₂ - Real.log β₁| := by
    intro x hx
    have hx_cut : cutPoint C.Kout Ps ≤ x := hx
    have hlogPs : 1 ≤ Real.log Ps :=
      (Real.le_log_iff_exp_le hPs0).mpr ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hPs8)
    have hx1 : 1 ≤ x := by
      have hK_pos : 0 ≤ C.Kout * Real.log Ps - innerC0 := by
        have hK0 : 10 ≤ C.Kout := by
          have := C.hKout_eq; have := C.hKin_gt_prof; have := C.hH; have := abs_nonneg innerC0
          linarith only [‹C.Kout = _›, ‹20 * (C.H + 1) + 6 ≤ C.Kin›, ‹6 ≤ C.H›, ‹0 ≤ |innerC0|›]
        have hc2 : innerC0 ≤ 2 := by linarith only [innerC0_bounds.2]
        nlinarith only [hK0, hlogPs, hc2]
      have : 0 ≤ (C.Kout * Real.log Ps - innerC0) / Ps := div_nonneg hK_pos hPs0.le
      linarith only [hx, this]
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have hΔu : |refFaU ν β₂ x - refFaU ν β₁ x| ≤
        (2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * (1 + x) ^ 3) * |Real.log β₂ - Real.log β₁| := by
      refine mvt_log_beta (g := fun β => refFaU ν β x)
        (g' := fun β => deriv (fun b => refFaU ν b x) β) hβ₁0 hβ₂0 (by positivity)
        (fun β hβ => (hhd β (hβ_hd_le.trans (hmid β hβ).1) ν hνI x).1) ?_
      intro β hβ
      obtain ⟨hβ0, hnear⟩ := hmid β hβ
      obtain ⟨_, hPs_ge, hP_le, hcut_β⟩ := hnb_near βs β (hβ_nb_le.trans hβs) (hβ_nb_le.trans hβ0) hnear
      have hP0_β : 0 < refP ν β := by linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).2.1]
      have hx_β : aR β (mZero canonK canonK' β ν) + 20 * (C.H + 1) * Real.log (refP ν β) / refP ν β ≤ x :=
        hcut_β.trans hx_cut
      have hfh_β := hfh β (hβ_fh_le.trans hβ0) ν hνI x hx_β
      have hdot_eq : |β * deriv (fun b => refFaU ν b x) β| =
          |x * (β * deriv (fun b => asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x) β)| := by
        have hfn : (fun b => refFaU ν b x) =
            fun b => -(x * asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x) := by
          funext b; unfold refFaU profF'; simp [hx0]
        rw [hfn, deriv.fun_neg, deriv_const_mul_field, mul_neg, abs_neg, mul_left_comm]
      rw [hdot_eq]
      refine hfh_β.trans ?_
      -- Convert `P^3 * P^{-(H+1)} = P^2 * P^{-H} ≤ 4^{H+2} * Ps^2 * Ps^{-H}`
      have hP_pow : refP ν β ^ 3 * refP ν β ^ (-(C.H + 1)) = refP ν β ^ 2 * refP ν β ^ (-C.H) := by
        have h3 : refP ν β ^ (3 : ℕ) = refP ν β ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
        have h2 : refP ν β ^ (2 : ℕ) = refP ν β ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        rw [h3, h2, ← Real.rpow_add hP0_β, ← Real.rpow_add hP0_β]; congr 1; ring
      have hP2_le : refP ν β ^ 2 ≤ 4 ^ (2 : ℝ) * Ps ^ 2 := by
        have : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
        rw [this]; nlinarith only [hP_le, hP0_β, hPs0]
      have hPH_le : refP ν β ^ (-C.H) ≤ 4 ^ C.H * Ps ^ (-C.H) := by
        have hH0 : 0 ≤ C.H := by linarith only [C.hH]
        have h1 : (Ps / 4) ^ C.H ≤ refP ν β ^ C.H := Real.rpow_le_rpow (by positivity) hPs_ge hH0
        rw [Real.div_rpow hPs0.le (by norm_num : (0 : ℝ) ≤ 4)] at h1
        rw [Real.rpow_neg hP0_β.le, Real.rpow_neg hPs0.le]
        have h4H : 0 < (4 : ℝ) ^ C.H := Real.rpow_pos_of_pos (by norm_num) _
        have hPH : 0 < refP ν β ^ C.H := Real.rpow_pos_of_pos hP0_β _
        have hPsH : 0 < Ps ^ C.H := Real.rpow_pos_of_pos hPs0 _
        rw [inv_le_iff_one_le_mul₀' hPH]
        have h2 : Ps ^ C.H ≤ 4 ^ C.H * refP ν β ^ C.H := by rwa [div_le_iff₀ h4H, mul_comm] at h1
        calc 1 = Ps ^ C.H * (Ps ^ C.H)⁻¹ := (mul_inv_cancel₀ hPsH.ne').symm
          _ ≤ (4 ^ C.H * refP ν β ^ C.H) * (Ps ^ C.H)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hPsH.le)
          _ = refP ν β ^ C.H * (4 ^ C.H * (Ps ^ C.H)⁻¹) := by ring
      have h4_add : (4 : ℝ) ^ (2 : ℝ) * (4 : ℝ) ^ C.H = 4 ^ (C.H + 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; congr 1; ring
      change 2000000 * refP ν β ^ 3 * refP ν β ^ (-(C.H + 1)) * (1 + x) ^ 3 ≤ _
      rw [show (2000000 : ℝ) * refP ν β ^ 3 * refP ν β ^ (-(C.H + 1)) * (1 + x) ^ 3 =
          2 * 10 ^ 6 * (refP ν β ^ 3 * refP ν β ^ (-(C.H + 1))) * (1 + x) ^ 3 by ring, hP_pow]
      have hprod : refP ν β ^ 2 * refP ν β ^ (-C.H) ≤ 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) := by
        calc refP ν β ^ 2 * refP ν β ^ (-C.H)
            ≤ (4 ^ (2 : ℝ) * Ps ^ 2) * (4 ^ C.H * Ps ^ (-C.H)) :=
              mul_le_mul hP2_le hPH_le (Real.rpow_nonneg hP0_β.le _) (by positivity)
          _ = (4 ^ (2 : ℝ) * 4 ^ C.H) * Ps ^ 2 * Ps ^ (-C.H) := by ring
          _ = 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) := by rw [h4_add]
      calc 2 * 10 ^ 6 * (refP ν β ^ 2 * refP ν β ^ (-C.H)) * (1 + x) ^ 3
          ≤ 2 * 10 ^ 6 * (4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H)) * (1 + x) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) (by positivity)
        _ = 2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * (1 + x) ^ 3 := by ring
    have h1x_pow : (1 + x) ^ (-C.Jsp) * (1 + x) ^ 3 ≤ 1 := by
      rw [show (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm,
        ← Real.rpow_add (by linarith only [hx0])]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by linarith only [C.hJsp])
    calc (1 + x) ^ (-C.Jsp) * |refFaU ν β₂ x - refFaU ν β₁ x|
        ≤ (1 + x) ^ (-C.Jsp) *
            ((2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * (1 + x) ^ 3) * |Real.log β₂ - Real.log β₁|) :=
          mul_le_mul_of_nonneg_left hΔu (Real.rpow_nonneg (by linarith only [hx0]) _)
      _ = (2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * |Real.log β₂ - Real.log β₁|) *
            ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 3) := by ring
      _ ≤ (2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * |Real.log β₂ - Real.log β₁|) * 1 :=
          mul_le_mul_of_nonneg_left h1x_pow (by positivity)
      _ = 2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * |Real.log β₂ - Real.log β₁| := mul_one _
  -- Assemble both conclusions
  have hsPs_le : √Ps ≤ Ps := by rw [Real.sqrt_le_left hPs0.le]; nlinarith only [hPs1]
  have hPs_le2 : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
  have hPs32 : Ps ^ (3 / 2 : ℝ) = Ps * √Ps := rpow_three_halves_eq hPs0.le
  have h1a7 : 1 ≤ (as + 1) ^ 7 := one_le_pow₀ (by linarith only [has1])
  constructor
  · refine (prepNorm_le hPs0.le hx2_bd (S := 32 * M_pt) (fun x hx => by
        obtain ⟨hu, hv⟩ := hpt_diff x hx.1
        have h16 : (1 + x) ^ 2 ≤ 16 := by nlinarith only [hx.1, hx.2]
        nlinarith only [hu, hv, h16, hM_pt_nn]) hhot_bd).trans ?_
    have ht1 : √Ps * (2 * M_pt * √M4) ≤
        8 * C_env * 2 ^ 7 * √M4 * (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * Ps ^ 2 := by
      have hPs_sq : √Ps * Ps ≤ Ps ^ 2 := by nlinarith only [hsPs_le, hPs0]
      rw [hM_pt_eq]
      have : √Ps * (2 * (4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * |Real.log β₂ - Real.log β₁|) * √M4) =
          (8 * C_env * 2 ^ 7 * √M4 * (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁|) * (√Ps * Ps) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hPs_sq (by positivity)
    have ht2 : 32 * M_pt ≤
        128 * C_env * 2 ^ 7 * (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * Ps ^ 2 := by
      rw [hM_pt_eq]
      have : 32 * (4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * |Real.log β₂ - Real.log β₁|) =
          (128 * C_env * 2 ^ 7 * (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁|) * Ps := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hPs_le2 (by positivity)
    have ht3 : Ps ^ C.H * (2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * |Real.log β₂ - Real.log β₁|) ≤
        2 * 10 ^ 6 * 4 ^ (C.H + 2) * (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * Ps ^ 2 := by
      have hcan : Ps ^ C.H * Ps ^ (-C.H) = 1 := by
        rw [← Real.rpow_add hPs0, add_neg_cancel, Real.rpow_zero]
      rw [show Ps ^ C.H * (2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * |Real.log β₂ - Real.log β₁|) =
          (Ps ^ C.H * Ps ^ (-C.H)) * (2 * 10 ^ 6 * 4 ^ (C.H + 2) * |Real.log β₂ - Real.log β₁| * Ps ^ 2) by ring,
        hcan, one_mul]
      calc 2 * 10 ^ 6 * 4 ^ (C.H + 2) * |Real.log β₂ - Real.log β₁| * Ps ^ 2
          = 1 * (2 * 10 ^ 6 * 4 ^ (C.H + 2) * |Real.log β₂ - Real.log β₁| * Ps ^ 2) := (one_mul _).symm
        _ ≤ (as + 1) ^ 7 * (2 * 10 ^ 6 * 4 ^ (C.H + 2) * |Real.log β₂ - Real.log β₁| * Ps ^ 2) :=
            mul_le_mul_of_nonneg_right h1a7 (by positivity)
        _ = 2 * 10 ^ 6 * 4 ^ (C.H + 2) * (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * Ps ^ 2 := by ring
    rw [hN_eval]
    have hcoeff : 8 * C_env * 2 ^ 7 * √M4 + 128 * C_env * 2 ^ 7 + 2 * 10 ^ 6 * 4 ^ (C.H + 2) ≤ C_tot := by
      dsimp only [C_tot]; nlinarith only [hC_env0, Real.sqrt_nonneg M4]
    have hnn : 0 ≤ (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * Ps ^ 2 := by positivity
    calc √Ps * (2 * M_pt * √M4) + 32 * M_pt +
          Ps ^ C.H * (2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * |Real.log β₂ - Real.log β₁|)
        ≤ (8 * C_env * 2 ^ 7 * √M4 + 128 * C_env * 2 ^ 7 + 2 * 10 ^ 6 * 4 ^ (C.H + 2)) *
            ((as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * Ps ^ 2) := by linarith only [ht1, ht2, ht3]
      _ ≤ C_tot * ((as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * Ps ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff hnn
      _ = C_tot * (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * Ps ^ 2 := by ring
  · -- Second conclusion: `x2Norm as Δu Δv ≤ N(as) * |log β₂ - log β₁| * Ps^(3/2)`
    rw [hN_eval, hPs32]
    refine hx2_bd.trans ?_
    have hsPs1 : 1 ≤ √Ps := by rw [Real.le_sqrt (by norm_num) hPs0.le]; nlinarith only [hPs1]
    have hP_le32 : Ps ≤ Ps * √Ps := le_mul_of_one_le_right hPs0.le hsPs1
    have hcoeff : 8 * C_env * 2 ^ 7 * √M4 ≤ C_tot := by
      dsimp only [C_tot]; nlinarith only [hC_env0, Real.sqrt_nonneg M4, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (C.H + 2)]
    rw [hM_pt_eq]
    calc 2 * (4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * |Real.log β₂ - Real.log β₁|) * √M4
        = (8 * C_env * 2 ^ 7 * √M4) * ((as + 1) ^ 7 * |Real.log β₂ - Real.log β₁|) * Ps := by ring
      _ ≤ C_tot * ((as + 1) ^ 7 * |Real.log β₂ - Real.log β₁|) * (Ps * √Ps) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hP_le32 hPs0.le (by positivity)
      _ = C_tot * (as + 1) ^ 7 * |Real.log β₂ - Real.log β₁| * (Ps * √Ps) := by ring

/-- **N10 (`Dyn.VIIA.Need.geomprepv4_Fa_diff ν C`)**: holds unconditionally for every `C : CutsData`
and `ν ∈ [1/2, 1)`. -/
theorem geomprepv4_Fa_diff_final {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData) :
    Dyn.VIIA.Need.geomprepv4_Fa_diff ν C := by
  obtain ⟨N, β₀, hβ4, h⟩ := geomprepv4_Fa_diff_and_x2 hν1 hν2 C
  exact ⟨N, β₀, by linarith only [hβ4], fun βs β₁ β₂ h1 h2 h3 h4 h5 => (h βs β₁ β₂ h1 h2 h3 h4 h5).1⟩

/-! ### 5. N11 Part (1): `interior_parts34_part1_final` -/

set_option maxHeartbeats 1600000 in
/-- **N11 Part (1) (`interior_parts34_part1 ν C`)**: holds unconditionally for every `C : CutsData`
and `ν ∈ [1/2, 1)` (zero extra cut conditions: `C.hKin_gt_prof : 20*(C.H+1)+6 ≤ C.Kin` already
suffices for BOTH `hot_profile_family (B := C.H + 1)` and `fadot_hot_family (B := C.H + 1)`!). -/
theorem interior_parts34_part1_final {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData) :
    interior_parts34_part1 ν C := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_Fa, hC_Fa, β_Fa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨C_7, hC_7, β_7, _, hH7⟩ := H7_family canonColdFamily
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := C.H + 1) (by linarith only [C.hH])
  obtain ⟨β_fh, hfh⟩ := fadot_hot_family canonColdFamily (B := C.H + 1) (by linarith only [C.hH])
  obtain ⟨C_env, hC_env0, β_env, _, henv⟩ := refFaDot_quad_envelope
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let C_tot : ℝ := C_Fa + 2 * C_7 + C_env + 3 * 10 ^ 6
  have hC_tot0 : 0 < C_tot := by positivity
  let N : PosPoly := (PosPoly.const C_tot hC_tot0).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow 7)
  let β₀ : ℝ := max (max (max β_Fa β_7) (max β_hp β_fh)) (max (max β_env (max β_Z (max β_A β_cf))) 100)
  refine ⟨N, β₀, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 100) ((le_max_right _ _).trans (le_max_right _ _)),
    fun β hβ => ?_⟩
  have h1 := le_of_max_le_left hβ
  have h2 := le_of_max_le_right hβ
  have bFa : β_Fa ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have b7 : β_7 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have bhp : β_hp ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have bfh : β_fh ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have benv : β_env ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans h2)
  have bZ : β_Z ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h2))
  have bA : β_A ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h2)))
  have bcf : β_cf ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h2)))
  have hβ100 : 100 ≤ β := (le_max_right _ _).trans h2
  obtain ⟨hy, hy0⟩ := hZ β bZ ν hνI
  have F := hA β bA ν hνI _ hy hy0
  have hCF := hcf β bcf ν hνI
  obtain ⟨hFa_pt, _, hFa_X⟩ := hFa β bFa ν hνI
  obtain ⟨h7_sup, _, h7_X, _, _⟩ := hH7 β b7 ν hνI
  obtain ⟨hμa, hhp_pt⟩ := hhp β bhp ν hνI
  have hfh_pt := hfh β bfh ν hνI
  let a := refA ν β
  let P := refP ν β
  have ha50 : 50000 ≤ a := F.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP2_pos : 0 < P ^ 2 := by positivity
  have hβ0 : 0 < β := by linarith only [hβ100]
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hlogβP : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hCF.hPβ
  -- Hot cut comparison: `x ≥ cutPoint C.Kin P → x ≥ aR β + 20 * (C.H + 1) * log P / P`
  have hcut : ∀ x ≥ 1 + (C.Kin * Real.log P - innerC0) / P,
      aR β (mZero canonK canonK' β ν) + 20 * (C.H + 1) * Real.log P / P ≤ x ∧ 1 ≤ x := by
    intro x hx
    have hR_eq : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / P := by
      have h1 := F.hηR
      unfold cutZ at h1
      change innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = 6 * Real.log β at h1
      field_simp [hP0.ne']; linarith only [h1]
    have hle : aR β (mZero canonK canonK' β ν) + 20 * (C.H + 1) * Real.log P / P ≤
        1 + (C.Kin * Real.log P - innerC0) / P := by
      rw [hR_eq]
      have hnum : 6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P ≤ C.Kin * Real.log P - innerC0 := by
        have := mul_le_mul_of_nonneg_right C.hKin_gt_prof hlogP
        nlinarith only [this, hlogβP]
      have hdiv := div_le_div_of_nonneg_right hnum hP0.le
      linarith only [hdiv, show (6 * Real.log β - innerC0) / P + 20 * (C.H + 1) * Real.log P / P =
          (6 * Real.log β - innerC0 + 20 * (C.H + 1) * Real.log P) / P by ring]
    have hxh1 : 1 ≤ aR β (mZero canonK canonK' β ν) + 20 * (C.H + 1) * Real.log P / P := by
      have hR1 : 1 ≤ aR β (mZero canonK canonK' β ν) := F.hR1
      have hnn : 0 ≤ 20 * (C.H + 1) * Real.log P / P := by have := C.hH; positivity
      linarith only [hR1, hnn]
    exact ⟨hle.trans hx, hxh1.trans (hle.trans hx)⟩
  have hN_eval : N.eval a = C_tot * (a + 1) ^ 7 := by
    simp only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  have ha7_le : a ^ 7 ≤ (a + 1) ^ 7 := pow_le_pow_left₀ (by linarith only [ha1]) (by linarith) 7
  have h1a7 : 1 ≤ (a + 1) ^ 7 := one_le_pow₀ (by linarith only [ha1])
  -- Pointwise equality on `x ≥ 0` between `refFaU/V`, `refFaDotU/V` and `asmF'/asmW'`
  have hFa_eq : ∀ x ≥ 0,
      refFaU ν β x = -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ∧
      refFaV ν β x = -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := fun x hx => by
    unfold refFaU refFaV profF' profW'
    simp [hx]; ring
  have hFaDot_eq : ∀ x ≥ 0,
      refFaDotU ν β x = -(x * (β * deriv (fun b => asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x) β)) ∧
      refFaDotV ν β x = -(x * (β * deriv (fun b => asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x) β)) := by
    intro x hx
    have hU : (fun b => refFaU ν b x) =
        fun b => -(x * asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x) := by
      funext b; unfold refFaU profF'; simp [hx]
    have hV : (fun b => refFaV ν b x) =
        fun b => -(x * asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x) - 2 := by
      funext b; unfold refFaV profW'; simp [hx]
    constructor
    · unfold refFaDotU refDot; rw [hU, deriv.fun_neg, deriv_const_mul_field]; ring
    · unfold refFaDotV refDot; rw [hV, deriv_sub_const, deriv.fun_neg, deriv_const_mul_field]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- (1a) `prepFnNorm a P C.H C.Jsp C.Kin (refFaU / P^2) (refFaV / P^2) ≤ N(a)`
    have hcol := prepNorm_col_le (a := a) (P := P) (H := C.H) (J := C.Jsp) (Kc := C.Kin)
      (A0 := C_Fa) (S0 := 240) (T0 := 5) hP1 hC_Fa
      (u := refFaU ν β) (v := refFaV ν β) ?_ ?_ ?_
    · refine hcol.trans ?_
      rw [hN_eval]
      have h1 : C_Fa + 240 + 5 ≤ C_tot := by dsimp only [C_tot]; linarith only [hC_7, hC_env0]
      nlinarith only [h1, h1a7, hC_tot0]
    · -- `X²` norm
      have heq : (∫ x in Ioi (0 : ℝ), (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) =
          ∫ x in Ioi (0 : ℝ), ((x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 +
            (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2) * gw a x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        obtain ⟨h1, h2⟩ := hFa_eq x (mem_Ioi.mp hx).le
        rw [h1, h2, neg_sq, neg_sq]
      rw [heq]; exact hFa_X
    · -- Sup on `[0, 3]`
      intro x hx
      obtain ⟨h1, h2⟩ := hFa_eq x hx.1
      rw [h1, h2, abs_neg, abs_neg]
      obtain ⟨hf, hw⟩ := hFa_pt x hx.1
      change |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 30 * P * (1 + x) at hf
      change |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 30 * P * (1 + x) at hw
      have h1x : 1 + x ≤ 4 := by linarith only [hx.2]
      have hP_le : P ≤ P ^ 2 := by nlinarith only [hP1]
      nlinarith only [hf, hw, h1x, hP0, hP_le]
    · -- Hot tail
      intro x hx
      obtain ⟨hxh, hx1⟩ := hcut x hx
      have hx0 : 0 ≤ x := by linarith only [hx1]
      rw [(hFa_eq x hx0).1, abs_neg]
      obtain ⟨hf, hfp, _, _⟩ := hhp_pt x hxh
      change asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
        P ^ (-(C.H + 1)) * (1 + x) ^ (refMu ν β / a) at hf
      change |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
        5 * P * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x at hfp
      change refMu ν β / a ≤ 1 / 4 at hμa
      have h1x : (1 + x) ^ (-C.Jsp) * (1 + x) ^ (refMu ν β / a) ≤ 1 := by
        rw [← Real.rpow_add (by linarith only [hx0])]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by linarith only [C.hJsp, hμa])
      have hPP : P * P ^ (-(C.H + 1)) = P ^ (-C.H) := by
        conv_lhs => arg 1; rw [← Real.rpow_one P]
        rw [← Real.rpow_add hP0]; congr 1; ring
      have h1 : (1 + x) ^ (-C.Jsp) * |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
          5 * P ^ (-C.H) := by
        calc (1 + x) ^ (-C.Jsp) * |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x|
            ≤ (1 + x) ^ (-C.Jsp) * (5 * P * (P ^ (-(C.H + 1)) * (1 + x) ^ (refMu ν β / a))) :=
              mul_le_mul_of_nonneg_left (hfp.trans (mul_le_mul_of_nonneg_left hf (by positivity)))
                (Real.rpow_nonneg (by linarith only [hx0]) _)
          _ = 5 * (P * P ^ (-(C.H + 1))) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (refMu ν β / a)) := by ring
          _ ≤ 5 * P ^ (-C.H) * 1 := by
              rw [hPP]; exact mul_le_mul_of_nonneg_left h1x (by positivity)
          _ = 5 * P ^ (-C.H) := mul_one _
      refine h1.trans ?_
      have h1P2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
      have hnn : 0 ≤ 5 * P ^ (-C.H) := by positivity
      calc 5 * P ^ (-C.H) = 1 * (5 * P ^ (-C.H)) := (one_mul _).symm
        _ ≤ P ^ 2 * (5 * P ^ (-C.H)) := mul_le_mul_of_nonneg_right h1P2 hnn
        _ = 5 * P ^ 2 * P ^ (-C.H) := by ring
  · -- (1b) `prepFnNorm a P C.H C.Jsp C.Kin (refFaDotU / P^2) (refFaDotV / P^2) ≤ N(a)`
    have hcol := prepNorm_col_le (a := a) (P := P) (H := C.H) (J := C.Jsp) (Kc := C.Kin)
      (A0 := C_7 * a ^ 7) (S0 := C_7 * a ^ 7) (T0 := 2 * 10 ^ 6) hP1 (by positivity)
      (u := refFaDotU ν β) (v := refFaDotV ν β) ?_ ?_ ?_
    · refine hcol.trans ?_
      rw [hN_eval]
      have h1 : C_7 * a ^ 7 + C_7 * a ^ 7 + 2 * 10 ^ 6 ≤ (2 * C_7 + 2 * 10 ^ 6) * (a + 1) ^ 7 := by
        nlinarith only [ha7_le, h1a7, hC_7]
      have h2 : 2 * C_7 + 2 * 10 ^ 6 ≤ C_tot := by dsimp only [C_tot]; linarith only [hC_Fa, hC_env0]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    · -- `X²` norm
      have heq : (∫ x in Ioi (0 : ℝ), (refFaDotU ν β x ^ 2 + refFaDotV ν β x ^ 2) * gw a x) =
          ∫ x in Ioi (0 : ℝ),
            ((x * (β * deriv (fun b => asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x) β)) ^ 2 +
              (x * (β * deriv (fun b => asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x) β)) ^ 2) *
              gw a x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        obtain ⟨h1, h2⟩ := hFaDot_eq x (mem_Ioi.mp hx).le
        rw [h1, h2, neg_sq, neg_sq]
      rw [heq]; exact h7_X
    · -- Sup on `[0, 3]`
      intro x hx
      obtain ⟨h1, h2⟩ := hFaDot_eq x hx.1
      rw [h1, h2, abs_neg, abs_neg]
      have hP_le : P ≤ P ^ 2 := by nlinarith only [hP1]
      have h7s := h7_sup x hx
      change |x * (β * deriv (fun b => asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x) β)| +
          |x * (β * deriv (fun b => asmW' canonK canonK' b ν (mZero canonK canonK' b ν) x) β)| ≤
        C_7 * a ^ 7 * P at h7s
      exact h7s.trans (mul_le_mul_of_nonneg_left hP_le (by positivity))
    · -- Hot tail
      intro x hx
      obtain ⟨hxh, hx1⟩ := hcut x hx
      have hx0 : 0 ≤ x := by linarith only [hx1]
      rw [(hFaDot_eq x hx0).1, abs_neg]
      have h1 := hfh_pt x hxh
      have hP_pow : P ^ 3 * P ^ (-(C.H + 1)) = P ^ 2 * P ^ (-C.H) := by
        have h3 : P ^ (3 : ℕ) = P ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
        have h2 : P ^ (2 : ℕ) = P ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        rw [h3, h2, ← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 1; ring
      have h1x : (1 + x) ^ (-C.Jsp) * (1 + x) ^ 3 ≤ 1 := by
        rw [show (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm,
          ← Real.rpow_add (by linarith only [hx0])]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by linarith only [C.hJsp])
      calc (1 + x) ^ (-C.Jsp) * |x * (β * deriv (fun b => asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x) β)|
          ≤ (1 + x) ^ (-C.Jsp) * (2000000 * P ^ 3 * P ^ (-(C.H + 1)) * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith only [hx0]) _)
        _ = (2 * 10 ^ 6 * (P ^ 3 * P ^ (-(C.H + 1)))) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 3) := by ring
        _ ≤ (2 * 10 ^ 6 * (P ^ 2 * P ^ (-C.H))) * 1 := by
            rw [hP_pow]; exact mul_le_mul_of_nonneg_left h1x (by positivity)
        _ = 2 * 10 ^ 6 * P ^ 2 * P ^ (-C.H) := by ring
  · -- (1c) Pointwise quadratic envelope
    intro x hx
    rw [hN_eval]
    have h1 := henv β benv ν hνI x hx
    have hP_le : P ≤ P ^ 2 := by nlinarith only [hP1]
    have hC_le : C_env ≤ C_tot := by dsimp only [C_tot]; linarith only [hC_Fa, hC_7]
    calc |refFaDotU ν β x| + |refFaDotV ν β x|
        ≤ C_env * (a + 1) ^ 7 * P * (1 + x) ^ 2 := h1
      _ ≤ C_tot * (a + 1) ^ 7 * P ^ 2 * (1 + x) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity)) hP_le hP0.le (by positivity)

/-! ### 6. N11 Part (2): `interior_parts34_part2_final` -/

set_option maxHeartbeats 1600000 in
/-- **N11 Part (2) (`interior_parts34_part2 ν C`)**: holds unconditionally for every `C : CutsData`
and `ν ∈ [1/2, 1)` (zero extra cut conditions!). -/
theorem interior_parts34_part2_final {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData) :
    interior_parts34_part2 ν C := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_nb, hβ_nb4, hnb_prof, hnb_lip, hnb_mono, hnb_near⟩ := nearby_profile_estimates hνI C
  obtain ⟨N_diff, β_diff, _, hdiff⟩ := geomprepv4_Fa_diff_and_x2 hν1 hν2 C
  obtain ⟨C_env, hC_env0, β_env, _, henv⟩ := refFaDot_quad_envelope
  obtain ⟨β_hd, _, hhd⟩ := Dyn.VI.refFa_param_hasDerivAt
  obtain ⟨_, _, β_Fa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := C.H + 1) (by linarith only [C.hH])
  obtain ⟨β_fd, hfd_hot⟩ := hot_fdot_family canonColdFamily (B := C.H + 1) (by linarith only [C.hH])
  obtain ⟨β_fh, hfh⟩ := fadot_hot_family canonColdFamily (B := C.H + 1) (by linarith only [C.hH])
  obtain ⟨β_sh, hsh⟩ := param_fuel_sharp canonColdFamily
  obtain ⟨β_pt, _, hpt⟩ := fam_point canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  have hI4_gw : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw 1 x) (Ioi 0) :=
    integrableOn_one_add_pow_gw1 4
  let M4 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
  have hM4_nn : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  -- Uniform envelope constant `K_pt` so `|u x| + |v x| ≤ K_pt * (as+1)^8 * Ps * |log βt - log βs| * (1+x)^2`
  let K_pt : ℝ := 16 * C_env * 2 ^ 7 + 10 ^ 8
  let K_hot : ℝ := 4 * 10 ^ 6 * 4 ^ (C.H + 2) + 10 ^ 6 * 4 ^ C.H
  let C_tot : ℝ := (2 * √M4 + 32) * K_pt + K_hot + 1
  have hC_tot0 : 0 < C_tot := by positivity
  let N_main : PosPoly := (PosPoly.const C_tot hC_tot0).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow 8)
  let N : PosPoly := N_main.add N_diff
  let β₀ : ℝ := max
    (max (max (max β_nb β_diff) (max β_env β_hd)) (max (max β_Fa β_hp) (max β_fd β_fh)))
    (max (max β_sh β_pt) (max β_Z β_A))
  have hβ_nb_le : β_nb ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hβ_diff_le : β_diff ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hβ_env_le : β_env ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hβ_hd_le : β_hd ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hβ_Fa_le : β_Fa ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hβ_hp_le : β_hp ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hβ_fd_le : β_fd ≤ β₀ := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hβ_fh_le : β_fh ≤ β₀ := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hβ_sh_le : β_sh ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hβ_pt_le : β_pt ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hβ_Z_le : β_Z ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hβ_A_le : β_A ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨N, β₀, lt_of_lt_of_le hβ_nb4 hβ_nb_le, fun βs βt hβs hβt hnear => ?_⟩
  have hnear' : |refA ν βs - refA ν βt| ≤ 1 := by rwa [abs_sub_comm]
  let as := refA ν βs
  let Ps := refP ν βs
  let at' := refA ν βt
  let Pt := refP ν βt
  let μs := refMu ν βs
  let μt := refMu ν βt
  obtain ⟨has50, hPs8, hμs0, hμs_le, _⟩ := hnb_prof βs (hβ_nb_le.trans hβs)
  obtain ⟨hat50, hPt8, hμt0, _, _⟩ := hnb_prof βt (hβ_nb_le.trans hβt)
  obtain ⟨_, hPs_ge_t, hPt_le, hcut_t⟩ := hnb_near βs βt (hβ_nb_le.trans hβs) (hβ_nb_le.trans hβt) hnear'
  have has0 : 0 < as := by linarith only [has50]
  have has1 : 1 ≤ as := by linarith only [has50]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPt0 : 0 < Pt := by linarith only [hPt8]
  have hβs0 : 0 < βs := by linarith only [hβ_nb4, hβ_nb_le, hβs]
  have hβt0 : 0 < βt := by linarith only [hβ_nb4, hβ_nb_le, hβt]
  have hd_pair := hdiff βs βs βt (hβ_diff_le.trans hβs) (hβ_diff_le.trans hβs) (hβ_diff_le.trans hβt)
    (by simp) hnear'
  -- Every `β ∈ Icc (min βs βt) (max βs βt)` satisfies `β ≥ β₀` and `|as - refA ν β| ≤ 1`
  have hmid : ∀ β ∈ Icc (min βs βt) (max βs βt), β₀ ≤ β ∧ |as - refA ν β| ≤ 1 := by
    intro β hβ
    have hβ_ge : β₀ ≤ β := (le_min hβs hβt).trans hβ.1
    have hlo : min as at' ≤ refA ν β := by
      rcases le_total βs βt with hst | hst
      · rw [min_eq_left hst] at hβ; exact (min_le_left _ _).trans (hnb_mono βs β (hβ_nb_le.trans hβs) hβ.1)
      · rw [min_eq_right hst] at hβ; exact (min_le_right _ _).trans (hnb_mono βt β (hβ_nb_le.trans hβt) hβ.1)
    have hhi : refA ν β ≤ max as at' := by
      rcases le_total βs βt with hst | hst
      · rw [max_eq_right hst] at hβ; exact (hnb_mono β βt (hβ_nb_le.trans hβ_ge) hβ.2).trans (le_max_right _ _)
      · rw [max_eq_left hst] at hβ; exact (hnb_mono β βs (hβ_nb_le.trans hβ_ge) hβ.2).trans (le_max_left _ _)
    have h1 := abs_le.mp hnear'
    refine ⟨hβ_ge, abs_le.mpr ⟨?_, ?_⟩⟩
    · have : max as at' ≤ as + 1 := max_le (by linarith) (by linarith only [h1.1])
      linarith only [hhi, this]
    · have : as - 1 ≤ min as at' := le_min (by linarith) (by linarith only [h1.2])
      linarith only [hlo, this]
  -- Parameter differences `|at' - as|` and `|μt - μs|`
  have hda : |at' - as| ≤ (21 / 10 : ℝ) * |Real.log βt - Real.log βs| :=
    (hnb_lip βs βt (hβ_nb_le.trans hβs) (hβ_nb_le.trans hβt)).2
  have hdμ : |μt - μs| ≤ 2 * (as + 1) * |Real.log βt - Real.log βs| := by
    refine mvt_log_beta (g := refMu ν) (g' := deriv (refMu ν)) hβs0 hβt0 (by positivity) ?_ ?_
    · intro β hβ
      have hP := hpt β (hβ_pt_le.trans (hmid β hβ).1) ν hνI
      exact hP.2.2.2.2.2.1.differentiableAt.hasDerivAt
    · intro β hβ
      obtain ⟨hβ0, hnear_β⟩ := hmid β hβ
      have hP := hpt β (hβ_pt_le.trans hβ0) ν hνI
      have hμ5 : |β * deriv (refMu ν) β| ≤ 5 * refMu ν β := hP.2.2.2.2.2.2.1
      have hμa_β := (hnb_prof β (hβ_nb_le.trans hβ0)).2.2.2.1
      have ha_le : refA ν β ≤ as + 1 := by linarith only [(abs_le.mp hnear_β).1]
      linarith only [hμ5, hμa_β, ha_le, has1]
  -- `|refF0U βt x| ≤ 4 * Pt * (1 + x)` for all `x ≥ 0`
  have hF0t_pt : ∀ x ≥ 0, 0 ≤ refF0U ν βt x ∧ refF0U ν βt x ≤ 4 * Pt * (1 + x) := by
    intro x hx
    obtain ⟨hy, hy0⟩ := hZ βt (hβ_Z_le.trans hβt) ν hνI
    have Ft := hA βt (hβ_A_le.trans hβt) ν hνI _ hy hy0
    have heq : refF0U ν βt x = asmF canonK canonK' βt ν (mZero canonK canonK' βt ν) x := by
      unfold refF0U Dyn.profF; simp [abs_of_nonneg hx]
    rw [heq]
    refine ⟨(Ft.fpos x hx).le, ?_⟩
    rcases le_total x 1 with h1 | h1
    · have hfPt : asmF canonK canonK' βt ν (mZero canonK canonK' βt ν) x ≤ Pt := (Ft.f_envelope hx).1 h1
      nlinarith only [hfPt, hPt0, hx]
    · have h4 := (Ft.f_envelope hx).2 h1
      have hpow : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num)
      rw [Real.rpow_one] at hpow
      have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
      nlinarith only [h4, hpow, hPt1, hx]
  -- `|refF0U βt x - refF0U βs x| ≤ 8 * 10^6 * (as + 1) * Ps * |log βt - log βs| * (1 + x)^2` for all `x ≥ 0`
  have hF0_diff_pt : ∀ x ≥ 0,
      |refF0U ν βt x - refF0U ν βs x| ≤
        8 * 10 ^ 6 * (as + 1) * Ps * (1 + x) ^ 2 * |Real.log βt - Real.log βs| := by
    intro x hx
    have hfun : ∀ b, refF0U ν b x = asmF canonK canonK' b ν (mZero canonK canonK' b ν) x := fun b => by
      unfold refF0U Dyn.profF; simp [abs_of_nonneg hx]
    rw [hfun βt, hfun βs]
    refine mvt_log_beta (g := fun b => asmF canonK canonK' b ν (mZero canonK canonK' b ν) x)
      (g' := fun b => deriv (fun b' => asmF canonK canonK' b' ν (mZero canonK canonK' b' ν) x) b)
      hβs0 hβt0 (by positivity) ?_ ?_
    · intro β hβ
      obtain ⟨fd, hfd, _⟩ := hsh β (hβ_sh_le.trans (hmid β hβ).1) ν hνI x hx
      rw [hfd.deriv]; exact hfd
    · intro β hβ
      obtain ⟨hβ0, hnear_β⟩ := hmid β hβ
      obtain ⟨ha50_β, hP8_β, _, _, hlogβ_a⟩ := hnb_prof β (hβ_nb_le.trans hβ0)
      obtain ⟨_, _, hP_le_β, _⟩ := hnb_near βs β (hβ_nb_le.trans hβs) (hβ_nb_le.trans hβ0) hnear_β
      obtain ⟨hy, hy0⟩ := hZ β (hβ_Z_le.trans hβ0) ν hνI
      have Fβ := hA β (hβ_A_le.trans hβ0) ν hνI _ hy hy0
      obtain ⟨fd, hfd, hfdb⟩ := hsh β (hβ_sh_le.trans hβ0) ν hνI x hx
      rw [hfd.deriv]
      have hP0_β : 0 < refP ν β := by linarith only [hP8_β]
      have hβ0_β : 0 < β := by linarith only [hβ_nb4, hβ_nb_le, hβ0]
      have hZ1 : cutZ (β * Real.exp (1 / 24)) = 6 * Real.log β + 1 / 4 := by
        unfold cutZ; rw [Real.log_mul hβ0_β.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hc2 : innerC0 ≤ 2 := by linarith only [innerC0_bounds.2]
      have ha_le : refA ν β ≤ as + 1 := by linarith only [(abs_le.mp hnear_β).1]
      have hfx0 := (Fβ.fpos x hx).le
      have hbound_β : |β * fd| ≤ 2 * 10 ^ 6 * refA ν β * refP ν β * (1 + x) ^ 2 := by
        change |β * fd| ≤ 10000 * (1 + cutZ (β * Real.exp (1 / 24)) +
            max 0 (innerC0 + refP ν β * (x - 1))) * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x at hfdb
        refine hfdb.trans ?_
        rw [hZ1]
        rcases le_total x 1 with hx1 | hx1
        · have hm : max 0 (innerC0 + refP ν β * (x - 1)) ≤ 2 := by
            refine max_le (by norm_num) ?_
            have : refP ν β * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0_β.le (by linarith only [hx1])
            linarith only [this, hc2]
          have hfP : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ refP ν β := (Fβ.f_envelope hx).1 hx1
          have h1 : 1 + (6 * Real.log β + 1 / 4) + max 0 (innerC0 + refP ν β * (x - 1)) ≤ 7 * refA ν β := by
            linarith only [hlogβ_a, hm, ha50_β]
          have h1x2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith only [hx])
          calc 10000 * (1 + (6 * Real.log β + 1 / 4) + max 0 (innerC0 + refP ν β * (x - 1))) *
                asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
              ≤ 10000 * (7 * refA ν β) * refP ν β :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hfP hfx0 (by positivity)
            _ ≤ 2 * 10 ^ 6 * refA ν β * refP ν β * (1 + x) ^ 2 := by
                have hnn : 0 ≤ refA ν β * refP ν β := by positivity
                nlinarith only [h1x2, hnn]
        · have hm : max 0 (innerC0 + refP ν β * (x - 1)) ≤ refP ν β * (1 + x) := by
            refine max_le (by positivity) ?_; nlinarith only [hc2, hP8_β, hx1]
          have h1 : 1 + (6 * Real.log β + 1 / 4) + max 0 (innerC0 + refP ν β * (x - 1)) ≤
              2 * refA ν β * refP ν β * (1 + x) := by
            have hA7 : 1 + (6 * Real.log β + 1 / 4) ≤ 7 * refA ν β := by linarith only [hlogβ_a, ha50_β]
            have h1x : 1 ≤ 1 + x := by linarith only [hx]
            have hP1x : 7 ≤ refP ν β * (1 + x) := by nlinarith only [hP8_β, h1x]
            have h1a : 7 * refA ν β ≤ refA ν β * (refP ν β * (1 + x)) := by
              have := mul_le_mul_of_nonneg_left hP1x (by linarith only [ha50_β]); linarith only [this]
            have h1b : refP ν β * (1 + x) ≤ refA ν β * (refP ν β * (1 + x)) :=
              le_mul_of_one_le_left (by nlinarith only [hP8_β, h1x]) (by linarith only [ha50_β])
            linarith only [hA7, hm, h1a, h1b]
          have hf4 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 4 * (1 + x) := by
            have h4 := (Fβ.f_envelope hx).2 hx1
            have hpow : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num)
            rw [Real.rpow_one] at hpow; linarith only [h4, hpow]
          calc 10000 * (1 + (6 * Real.log β + 1 / 4) + max 0 (innerC0 + refP ν β * (x - 1))) *
                asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
              ≤ 10000 * (2 * refA ν β * refP ν β * (1 + x)) * (4 * (1 + x)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hf4 hfx0 (by positivity)
            _ = 80000 * refA ν β * refP ν β * (1 + x) ^ 2 := by ring
            _ ≤ 2 * 10 ^ 6 * refA ν β * refP ν β * (1 + x) ^ 2 := by
                have hnn : 0 ≤ refA ν β * refP ν β * (1 + x) ^ 2 := by positivity
                nlinarith only [hnn]
      refine hbound_β.trans ?_
      have hprod : refA ν β * refP ν β ≤ 4 * (as + 1) * Ps := by
        calc refA ν β * refP ν β ≤ (as + 1) * (4 * Ps) :=
              mul_le_mul ha_le hP_le_β hP0_β.le (by positivity)
          _ = 4 * (as + 1) * Ps := by ring
      nlinarith only [hprod, sq_nonneg (1 + x)]
  -- Global quadratic pointwise bound for `Fa_t - Fa_s`
  have hFa_diff_pt : ∀ x ≥ 0,
      |refFaU ν βt x - refFaU ν βs x| + |refFaV ν βt x - refFaV ν βs x| ≤
        8 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2 * |Real.log βt - Real.log βs| := by
    intro x hx
    have hdot_le : ∀ β ∈ Icc (min βs βt) (max βs βt),
        |refFaDotU ν β x| + |refFaDotV ν β x| ≤ 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2 := by
      intro β hβ
      obtain ⟨hβ0, hnear_β⟩ := hmid β hβ
      obtain ⟨_, _, hP_le_β, _⟩ := hnb_near βs β (hβ_nb_le.trans hβs) (hβ_nb_le.trans hβ0) hnear_β
      have ha_le : refA ν β + 1 ≤ 2 * (as + 1) := by linarith only [(abs_le.mp hnear_β).1, has1]
      have ha7 : (refA ν β + 1) ^ 7 ≤ 2 ^ 7 * (as + 1) ^ 7 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).1]) ha_le 7
      have hP0_β : 0 < refP ν β := by linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).2.1]
      calc |refFaDotU ν β x| + |refFaDotV ν β x|
          ≤ C_env * (refA ν β + 1) ^ 7 * refP ν β * (1 + x) ^ 2 := henv β (hβ_env_le.trans hβ0) ν hνI x hx
        _ ≤ C_env * (2 ^ 7 * (as + 1) ^ 7) * (4 * Ps) * (1 + x) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ha7 hC_env0.le) hP_le_β hP0_β.le (by positivity))
              (sq_nonneg _)
        _ = 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2 := by ring
    have hu := mvt_log_beta (g := fun b => refFaU ν b x) (g' := fun b => deriv (fun b' => refFaU ν b' x) b)
      (M := 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2) hβs0 hβt0 (by positivity)
      (fun β hβ => (hhd β (hβ_hd_le.trans (hmid β hβ).1) ν hνI x).1)
      (fun β hβ => by change |refFaDotU ν β x| ≤ _; linarith only [hdot_le β hβ, abs_nonneg (refFaDotV ν β x)])
    have hv := mvt_log_beta (g := fun b => refFaV ν b x) (g' := fun b => deriv (fun b' => refFaV ν b' x) b)
      (M := 4 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2) hβs0 hβt0 (by positivity)
      (fun β hβ => (hhd β (hβ_hd_le.trans (hmid β hβ).1) ν hνI x).2)
      (fun β hβ => by change |refFaDotV ν β x| ≤ _; linarith only [hdot_le β hβ, abs_nonneg (refFaDotU ν β x)])
    linarith only [hu, hv]
  -- Combine all 4 pieces pointwise on `x ≥ 0`
  let U_fn : ℝ → ℝ := fun x =>
    2 * at' * refFaU ν βt x + 2 * μt * refF0U ν βt x - 2 * as * refFaU ν βs x - 2 * μs * refF0U ν βs x
  let V_fn : ℝ → ℝ := fun x => 2 * at' * refFaV ν βt x - 2 * as * refFaV ν βs x
  obtain ⟨M_all, hM_all_eq⟩ : ∃ x, x = K_pt * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| := ⟨_, rfl⟩
  have hM_all_nn : 0 ≤ M_all := by rw [hM_all_eq]; dsimp only [K_pt]; positivity
  have hUV_pt : ∀ x ≥ 0, |U_fn x| + |V_fn x| ≤ M_all * (1 + x) ^ 2 := by
    intro x hx
    have hsplitU : U_fn x =
        2 * as * (refFaU ν βt x - refFaU ν βs x) + 2 * (at' - as) * refFaU ν βt x +
        2 * (μt - μs) * refF0U ν βt x + 2 * μs * (refF0U ν βt x - refF0U ν βs x) := by
      dsimp only [U_fn]; ring
    have hsplitV : V_fn x =
        2 * as * (refFaV ν βt x - refFaV ν βs x) + 2 * (at' - as) * refFaV ν βt x := by
      dsimp only [V_fn]; ring
    obtain ⟨hFa_t_pt, _, _⟩ := hFa βt (hβ_Fa_le.trans hβt) ν hνI
    obtain ⟨hFa_tu, hFa_tv⟩ := hFa_t_pt x hx
    change |x * asmF' canonK canonK' βt ν (mZero canonK canonK' βt ν) x| ≤ 30 * Pt * (1 + x) at hFa_tu
    change |x * asmW' canonK canonK' βt ν (mZero canonK canonK' βt ν) x + 2| ≤ 30 * Pt * (1 + x) at hFa_tv
    have hFaU_eq : |refFaU ν βt x| = |x * asmF' canonK canonK' βt ν (mZero canonK canonK' βt ν) x| := by
      unfold refFaU profF'; simp [hx]
    have hFaV_eq : |refFaV ν βt x| = |x * asmW' canonK canonK' βt ν (mZero canonK canonK' βt ν) x + 2| := by
      unfold refFaV profW'; simp [hx]; rw [show -(x * asmW' canonK canonK' βt ν (mZero canonK canonK' βt ν) x) - 2 =
        -(x * asmW' canonK canonK' βt ν (mZero canonK canonK' βt ν) x + 2) by ring, abs_neg]
    have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
    have h1a8 : 1 ≤ (as + 1) ^ 8 := one_le_pow₀ (by linarith only [has1])
    have ha_pow8 : (as + 1) ^ 2 ≤ (as + 1) ^ 8 := pow_le_pow_right₀ (by linarith only [has1]) (by norm_num)
    have hD_nn : 0 ≤ |Real.log βt - Real.log βs| := abs_nonneg _
    have hsq_nn : 0 ≤ (1 + x) ^ 2 := sq_nonneg _
    -- Piece 1: `2 as * (|ΔFaU| + |ΔFaV|)`
    have hp1 : |2 * as * (refFaU ν βt x - refFaU ν βs x)| + |2 * as * (refFaV ν βt x - refFaV ν βs x)| ≤
        16 * C_env * 2 ^ 7 * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by
      rw [abs_mul (2 * as), abs_mul (2 * as), abs_of_pos (by positivity : 0 < 2 * as), ← mul_add]
      have h1 := hFa_diff_pt x hx
      calc 2 * as * (|refFaU ν βt x - refFaU ν βs x| + |refFaV ν βt x - refFaV ν βs x|)
          ≤ 2 * (as + 1) * (8 * C_env * 2 ^ 7 * (as + 1) ^ 7 * Ps * (1 + x) ^ 2 * |Real.log βt - Real.log βs|) :=
            mul_le_mul (by linarith only [has1]) h1 (by positivity) (by positivity)
        _ = 16 * C_env * 2 ^ 7 * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by ring
    -- Piece 2: `2 |at' - as| * (|FaU_t| + |FaV_t|)`
    have hp2 : |2 * (at' - as) * refFaU ν βt x| + |2 * (at' - as) * refFaV ν βt x| ≤
        10 ^ 4 * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by
      rw [abs_mul (2 * (at' - as)), abs_mul (2 * (at' - as)), abs_mul 2, abs_of_pos two_pos, ← mul_add, hFaU_eq, hFaV_eq]
      have hsum : |x * asmF' canonK canonK' βt ν (mZero canonK canonK' βt ν) x| +
          |x * asmW' canonK canonK' βt ν (mZero canonK canonK' βt ν) x + 2| ≤ 240 * Ps * (1 + x) ^ 2 := by
        have h1 : 60 * Pt * (1 + x) ≤ 240 * Ps * (1 + x) ^ 2 := by
          have : 60 * Pt ≤ 240 * Ps := by linarith only [hPt_le]
          exact mul_le_mul this h1x (by linarith only [hx]) (by positivity)
        linarith only [hFa_tu, hFa_tv, h1]
      calc 2 * |at' - as| * (_ + _)
          ≤ 2 * ((21 / 10 : ℝ) * |Real.log βt - Real.log βs|) * (240 * Ps * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hda two_pos.le) hsum (by positivity) (by positivity)
        _ = 1008 * (1 * (Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2)) := by ring
        _ ≤ 10 ^ 4 * ((as + 1) ^ 8 * (Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2)) :=
            mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right h1a8 (by positivity)) (by positivity) (by norm_num)
        _ = 10 ^ 4 * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by ring
    -- Piece 3: `2 |μt - μs| * |refF0U βt x|`
    have hp3 : |2 * (μt - μs) * refF0U ν βt x| ≤
        10 ^ 4 * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by
      obtain ⟨hF0nn, hF0le⟩ := hF0t_pt x hx
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hF0nn]
      have hF0_Ps : refF0U ν βt x ≤ 16 * Ps * (1 + x) ^ 2 := by
        have : 4 * Pt ≤ 16 * Ps := by linarith only [hPt_le]
        exact hF0le.trans (mul_le_mul this h1x (by linarith only [hx]) (by positivity))
      have ha18 : as + 1 ≤ (as + 1) ^ 8 := by
        calc as + 1 = (as + 1) ^ 1 := (pow_one _).symm
          _ ≤ (as + 1) ^ 8 := pow_le_pow_right₀ (by linarith only [has1]) (by norm_num)
      calc 2 * |μt - μs| * refF0U ν βt x
          ≤ 2 * (2 * (as + 1) * |Real.log βt - Real.log βs|) * (16 * Ps * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdμ two_pos.le) hF0_Ps hF0nn (by positivity)
        _ = 64 * (as + 1) * (Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2) := by ring
        _ ≤ 10 ^ 4 * (as + 1) ^ 8 * (Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) ha18 (by positivity) (by norm_num)) (by positivity)
        _ = 10 ^ 4 * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by ring
    -- Piece 4: `2 μs * |refF0U βt x - refF0U βs x|`
    have hp4 : |2 * μs * (refF0U ν βt x - refF0U ν βs x)| ≤
        4 * 10 ^ 6 * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * μs)]
      calc 2 * μs * |refF0U ν βt x - refF0U ν βs x|
          ≤ ((as + 1) / 2) * (8 * 10 ^ 6 * (as + 1) * Ps * (1 + x) ^ 2 * |Real.log βt - Real.log βs|) :=
            mul_le_mul (by linarith only [hμs_le]) (hF0_diff_pt x hx) (abs_nonneg _) (by positivity)
        _ = 4 * 10 ^ 6 * (as + 1) ^ 2 * (Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2) := by ring
        _ ≤ 4 * 10 ^ 6 * (as + 1) ^ 8 * (Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pow8 (by positivity)) (by positivity)
        _ = 4 * 10 ^ 6 * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by ring
    have htriU : |U_fn x| ≤ |2 * as * (refFaU ν βt x - refFaU ν βs x)| + |2 * (at' - as) * refFaU ν βt x| +
        |2 * (μt - μs) * refF0U ν βt x| + |2 * μs * (refF0U ν βt x - refF0U ν βs x)| := by
      rw [hsplitU]
      have h1 := abs_add_le (2 * as * (refFaU ν βt x - refFaU ν βs x) + 2 * (at' - as) * refFaU ν βt x +
        2 * (μt - μs) * refF0U ν βt x) (2 * μs * (refF0U ν βt x - refF0U ν βs x))
      have h2 := abs_add_le (2 * as * (refFaU ν βt x - refFaU ν βs x) + 2 * (at' - as) * refFaU ν βt x)
        (2 * (μt - μs) * refF0U ν βt x)
      have h3 := abs_add_le (2 * as * (refFaU ν βt x - refFaU ν βs x)) (2 * (at' - as) * refFaU ν βt x)
      linarith only [h1, h2, h3]
    have htriV : |V_fn x| ≤ |2 * as * (refFaV ν βt x - refFaV ν βs x)| + |2 * (at' - as) * refFaV ν βt x| := by
      rw [hsplitV]; exact abs_add_le _ _
    have hnn_f : 0 ≤ (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2 := by positivity
    have hcoeff_pt : 16 * C_env * 2 ^ 7 + 10 ^ 4 + 10 ^ 4 + 4 * 10 ^ 6 ≤ K_pt := by
      dsimp only [K_pt]; linarith
    have hsum_pt : |U_fn x| + |V_fn x| ≤
        (16 * C_env * 2 ^ 7 + 10 ^ 4 + 10 ^ 4 + 4 * 10 ^ 6) *
          ((as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2) := by
      linarith only [htriU, htriV, hp1, hp2, hp3, hp4]
    refine hsum_pt.trans ?_
    calc (16 * C_env * 2 ^ 7 + 10 ^ 4 + 10 ^ 4 + 4 * 10 ^ 6) *
            ((as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2)
        ≤ K_pt * ((as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs| * (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff_pt hnn_f
      _ = M_all * (1 + x) ^ 2 := by rw [hM_all_eq]; ring
  -- `X²` norm bound from `hUV_pt`
  have hX2_UV : x2Norm as U_fn V_fn ≤ 2 * M_all * √M4 := by
    unfold x2Norm
    have hint : ∫ x in Ioi (0 : ℝ), (U_fn x ^ 2 + V_fn x ^ 2) * gw as x ≤ (2 * M_all) ^ 2 * M4 := by
      dsimp only [M4]; rw [← integral_const_mul]
      refine integral_mono_of_nonneg ?_ (hI4_gw.const_mul _) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have := (gw_pos as x).le; positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
        have h1 := hUV_pt x hx0
        have hsq : U_fn x ^ 2 + V_fn x ^ 2 ≤ M_all ^ 2 * (1 + x) ^ 4 := by
          have h2 : (|U_fn x| + |V_fn x|) ^ 2 ≤ (M_all * (1 + x) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 : U_fn x ^ 2 + V_fn x ^ 2 ≤ (|U_fn x| + |V_fn x|) ^ 2 := by
            rw [add_sq, sq_abs, sq_abs]; nlinarith only [mul_nonneg (abs_nonneg (U_fn x)) (abs_nonneg (V_fn x))]
          linarith only [h2, h3, show (M_all * (1 + x) ^ 2) ^ 2 = M_all ^ 2 * (1 + x) ^ 4 by ring]
        have hgw : gw as x ≤ gw 1 x := by
          unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [has1, sq_nonneg x]
        calc (U_fn x ^ 2 + V_fn x ^ 2) * gw as x
            ≤ (M_all ^ 2 * (1 + x) ^ 4) * gw 1 x := mul_le_mul hsq hgw (gw_pos as x).le (by positivity)
          _ ≤ (2 * M_all) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
              have hnn : 0 ≤ (1 + x) ^ 4 * gw 1 x := mul_nonneg (pow_nonneg (by linarith only [hx0]) 4) (gw_pos 1 x).le
              nlinarith only [sq_nonneg M_all, hnn]
    calc √(∫ x in Ioi (0 : ℝ), _) ≤ √((2 * M_all) ^ 2 * M4) := Real.sqrt_le_sqrt hint
      _ = 2 * M_all * √M4 := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- Hot tail bound for `U_fn` on `x ≥ cutPoint C.Kout Ps`
  have hhot_UV : ∀ x ≥ 1 + (C.Kout * Real.log Ps - innerC0) / Ps,
      (1 + x) ^ (-C.Jsp) * |U_fn x| ≤
        K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| := by
    intro x hx
    have hx_cut : cutPoint C.Kout Ps ≤ x := hx
    have hlogPs : 1 ≤ Real.log Ps :=
      (Real.le_log_iff_exp_le hPs0).mpr ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hPs8)
    have hx1 : 1 ≤ x := by
      have hK0 : 10 ≤ C.Kout := by
        have := C.hKout_eq; have := C.hKin_gt_prof; have := C.hH; have := abs_nonneg innerC0
        linarith only [‹C.Kout = _›, ‹20 * (C.H + 1) + 6 ≤ C.Kin›, ‹6 ≤ C.H›, ‹0 ≤ |innerC0|›]
      have hc2 : innerC0 ≤ 2 := by linarith only [innerC0_bounds.2]
      have hnn : 0 ≤ (C.Kout * Real.log Ps - innerC0) / Ps := div_nonneg (by nlinarith only [hK0, hlogPs, hc2]) hPs0.le
      linarith only [hx, hnn]
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have h1x_3 : (1 + x) ^ (-C.Jsp) * (1 + x) ^ 3 ≤ 1 := by
      rw [show (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm,
        ← Real.rpow_add (by linarith only [hx0])]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by linarith only [C.hJsp])
    -- Helper: for any `β` with `|as - refA β| ≤ 1`, `P_β^{-H} ≤ 4^H * Ps^{-H}`
    have hPH_ratio : ∀ {Pβ : ℝ}, 0 < Pβ → Ps / 4 ≤ Pβ → Pβ ^ (-C.H) ≤ 4 ^ C.H * Ps ^ (-C.H) := by
      intro Pβ hPβ0 hge
      have hH0 : 0 ≤ C.H := by linarith only [C.hH]
      have h1 : (Ps / 4) ^ C.H ≤ Pβ ^ C.H := Real.rpow_le_rpow (by positivity) hge hH0
      rw [Real.div_rpow hPs0.le (by norm_num : (0 : ℝ) ≤ 4)] at h1
      rw [Real.rpow_neg hPβ0.le, Real.rpow_neg hPs0.le]
      have h4H : 0 < (4 : ℝ) ^ C.H := Real.rpow_pos_of_pos (by norm_num) _
      have hPH : 0 < Pβ ^ C.H := Real.rpow_pos_of_pos hPβ0 _
      have hPsH : 0 < Ps ^ C.H := Real.rpow_pos_of_pos hPs0 _
      rw [inv_le_iff_one_le_mul₀' hPH]
      have h2 : Ps ^ C.H ≤ 4 ^ C.H * Pβ ^ C.H := by rwa [div_le_iff₀ h4H, mul_comm] at h1
      calc 1 = Ps ^ C.H * (Ps ^ C.H)⁻¹ := (mul_inv_cancel₀ hPsH.ne').symm
        _ ≤ (4 ^ C.H * Pβ ^ C.H) * (Ps ^ C.H)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hPsH.le)
        _ = Pβ ^ C.H * (4 ^ C.H * (Ps ^ C.H)⁻¹) := by ring
    have hsplitU : U_fn x =
        2 * as * (refFaU ν βt x - refFaU ν βs x) + 2 * (at' - as) * refFaU ν βt x +
        2 * (μt - μs) * refF0U ν βt x + 2 * μs * (refF0U ν βt x - refF0U ν βs x) := by
      dsimp only [U_fn]; ring
    -- Hot piece 1: `|refFaU βt x - refFaU βs x|` via `fadot_hot_family`
    have hh1 : |refFaU ν βt x - refFaU ν βs x| ≤
        2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * (1 + x) ^ 3 * |Real.log βt - Real.log βs| := by
      refine mvt_log_beta (g := fun b => refFaU ν b x) (g' := fun b => deriv (fun b' => refFaU ν b' x) b)
        hβs0 hβt0 (by positivity)
        (fun β hβ => (hhd β (hβ_hd_le.trans (hmid β hβ).1) ν hνI x).1) ?_
      intro β hβ
      obtain ⟨hβ0, hnear_β⟩ := hmid β hβ
      obtain ⟨_, hPs_ge, hP_le, hcut_β⟩ := hnb_near βs β (hβ_nb_le.trans hβs) (hβ_nb_le.trans hβ0) hnear_β
      have hP0_β : 0 < refP ν β := by linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).2.1]
      have hfn : (fun b => refFaU ν b x) = fun b => -(x * asmF' canonK canonK' b ν (mZero canonK canonK' b ν) x) := by
        funext b; unfold refFaU profF'; simp [hx0]
      rw [hfn, deriv.fun_neg, deriv_const_mul_field, mul_neg, abs_neg, mul_left_comm]
      refine (hfh β (hβ_fh_le.trans hβ0) ν hνI x (hcut_β.trans hx_cut)).trans ?_
      have hP_pow : refP ν β ^ 3 * refP ν β ^ (-(C.H + 1)) = refP ν β ^ 2 * refP ν β ^ (-C.H) := by
        have h3 : refP ν β ^ (3 : ℕ) = refP ν β ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
        have h2 : refP ν β ^ (2 : ℕ) = refP ν β ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        rw [h3, h2, ← Real.rpow_add hP0_β, ← Real.rpow_add hP0_β]; congr 1; ring
      have hP2_le : refP ν β ^ 2 ≤ 4 ^ (2 : ℝ) * Ps ^ 2 := by
        have : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
        rw [this]; nlinarith only [hP_le, hP0_β, hPs0]
      have h4_add : (4 : ℝ) ^ (2 : ℝ) * (4 : ℝ) ^ C.H = 4 ^ (C.H + 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; congr 1; ring
      have hprod : refP ν β ^ 2 * refP ν β ^ (-C.H) ≤ 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) := by
        calc refP ν β ^ 2 * refP ν β ^ (-C.H)
            ≤ (4 ^ (2 : ℝ) * Ps ^ 2) * (4 ^ C.H * Ps ^ (-C.H)) :=
              mul_le_mul hP2_le (hPH_ratio hP0_β hPs_ge) (Real.rpow_nonneg hP0_β.le _) (by positivity)
          _ = (4 ^ (2 : ℝ) * 4 ^ C.H) * Ps ^ 2 * Ps ^ (-C.H) := by ring
          _ = 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) := by rw [h4_add]
      change 2000000 * refP ν β ^ 3 * refP ν β ^ (-(C.H + 1)) * (1 + x) ^ 3 ≤ _
      rw [show (2000000 : ℝ) * refP ν β ^ 3 * refP ν β ^ (-(C.H + 1)) * (1 + x) ^ 3 =
          2 * 10 ^ 6 * (refP ν β ^ 3 * refP ν β ^ (-(C.H + 1))) * (1 + x) ^ 3 by ring, hP_pow]
      calc 2 * 10 ^ 6 * (refP ν β ^ 2 * refP ν β ^ (-C.H)) * (1 + x) ^ 3
          ≤ 2 * 10 ^ 6 * (4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H)) * (1 + x) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) (by positivity)
        _ = 2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * (1 + x) ^ 3 := by ring
    -- Hot pieces 2 & 3: `|refFaU βt x|` and `|refF0U βt x|` via `hot_profile_family (B := C.H + 1)`
    obtain ⟨hμat, hhp_t⟩ := hhp βt (hβ_hp_le.trans hβt) ν hνI
    obtain ⟨hft_hot, hfpt_hot, _, _⟩ := hhp_t x (hcut_t.trans hx_cut)
    change μt / at' ≤ 1 / 4 at hμat
    change asmF canonK canonK' βt ν (mZero canonK canonK' βt ν) x ≤ Pt ^ (-(C.H + 1)) * (1 + x) ^ (μt / at') at hft_hot
    change |x * asmF' canonK canonK' βt ν (mZero canonK canonK' βt ν) x| ≤
      5 * Pt * asmF canonK canonK' βt ν (mZero canonK canonK' βt ν) x at hfpt_hot
    have h1x_μ : (1 + x) ^ (μt / at') ≤ (1 + x) ^ 3 := by
      rw [show (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by linarith only [hμat])
    have hPt_can : Pt * Pt ^ (-(C.H + 1)) = Pt ^ (-C.H) := by
      conv_lhs => arg 1; rw [← Real.rpow_one Pt]
      rw [← Real.rpow_add hPt0]; congr 1; ring
    have hh2 : |refFaU ν βt x| ≤ 5 * 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3 := by
      have heq : |refFaU ν βt x| = |x * asmF' canonK canonK' βt ν (mZero canonK canonK' βt ν) x| := by
        unfold refFaU profF'; simp [hx0]
      rw [heq]
      calc |x * asmF' canonK canonK' βt ν (mZero canonK canonK' βt ν) x|
          ≤ 5 * Pt * (Pt ^ (-(C.H + 1)) * (1 + x) ^ (μt / at')) :=
            hfpt_hot.trans (mul_le_mul_of_nonneg_left hft_hot (by positivity))
        _ = 5 * (Pt * Pt ^ (-(C.H + 1))) * (1 + x) ^ (μt / at') := by ring
        _ ≤ 5 * (4 ^ C.H * Ps ^ (-C.H)) * (1 + x) ^ 3 := by
            rw [hPt_can]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hPH_ratio hPt0 hPs_ge_t) (by norm_num)) h1x_μ
              (Real.rpow_nonneg (by linarith only [hx0]) _) (by positivity)
        _ = 5 * 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3 := by ring
    have hh3 : |refF0U ν βt x| ≤ 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3 := by
      have heq : refF0U ν βt x = asmF canonK canonK' βt ν (mZero canonK canonK' βt ν) x := by
        unfold refF0U Dyn.profF; simp [abs_of_nonneg hx0]
      rw [abs_of_nonneg (hF0t_pt x hx0).1, heq]
      have hPt_le_1 : Pt ^ (-(C.H + 1)) ≤ Pt ^ (-C.H) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hPt8]) (by linarith)
      calc asmF canonK canonK' βt ν (mZero canonK canonK' βt ν) x
          ≤ Pt ^ (-(C.H + 1)) * (1 + x) ^ (μt / at') := hft_hot
        _ ≤ (4 ^ C.H * Ps ^ (-C.H)) * (1 + x) ^ 3 :=
            mul_le_mul (hPt_le_1.trans (hPH_ratio hPt0 hPs_ge_t)) h1x_μ
              (Real.rpow_nonneg (by linarith only [hx0]) _) (by positivity)
        _ = 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3 := by ring
    -- Hot piece 4: `|refF0U βt x - refF0U βs x|` via `hot_fdot_family (B := C.H + 1)`
    have hh4 : |refF0U ν βt x - refF0U ν βs x| ≤
        10 ^ 5 * 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3 * |Real.log βt - Real.log βs| := by
      have hfun : ∀ b, refF0U ν b x = asmF canonK canonK' b ν (mZero canonK canonK' b ν) x := fun b => by
        unfold refF0U Dyn.profF; simp [abs_of_nonneg hx0]
      rw [hfun βt, hfun βs]
      refine mvt_log_beta (g := fun b => asmF canonK canonK' b ν (mZero canonK canonK' b ν) x)
        (g' := fun b => deriv (fun b' => asmF canonK canonK' b' ν (mZero canonK canonK' b' ν) x) b)
        hβs0 hβt0 (by positivity)
        (fun β hβ => by
          obtain ⟨fd, hfd, _⟩ := hsh β (hβ_sh_le.trans (hmid β hβ).1) ν hνI x hx0
          rw [hfd.deriv]; exact hfd) ?_
      intro β hβ
      obtain ⟨hβ0, hnear_β⟩ := hmid β hβ
      obtain ⟨_, hPs_ge, _, hcut_β⟩ := hnb_near βs β (hβ_nb_le.trans hβs) (hβ_nb_le.trans hβ0) hnear_β
      have hP0_β : 0 < refP ν β := by linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).2.1]
      have hμa_β : refMu ν β / refA ν β ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).1])]
        linarith only [(hnb_prof β (hβ_nb_le.trans hβ0)).2.2.2.1]
      obtain ⟨fd, hfd, hfdb, _⟩ := hfd_hot β (hβ_fd_le.trans hβ0) ν hνI x (hcut_β.trans hx_cut)
      rw [hfd.deriv]
      change |β * fd| ≤ 100000 * refP ν β ^ (1 - (C.H + 1)) * (1 + x) ^ (1 + refMu ν β / refA ν β) at hfdb
      have hexp : 1 - (C.H + 1) = -C.H := by ring
      rw [hexp] at hfdb
      have h1x_e : (1 + x) ^ (1 + refMu ν β / refA ν β) ≤ (1 + x) ^ 3 := by
        rw [show (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by linarith only [hμa_β])
      refine hfdb.trans ?_
      calc 100000 * refP ν β ^ (-C.H) * (1 + x) ^ (1 + refMu ν β / refA ν β)
          ≤ 100000 * (4 ^ C.H * Ps ^ (-C.H)) * (1 + x) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hPH_ratio hP0_β hPs_ge) (by norm_num)) h1x_e
              (Real.rpow_nonneg (by linarith only [hx0]) _) (by positivity)
        _ = 10 ^ 5 * 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3 := by ring
    -- Sum the 4 hot pieces
    have htriU : |U_fn x| ≤ 2 * as * |refFaU ν βt x - refFaU ν βs x| + 2 * |at' - as| * |refFaU ν βt x| +
        2 * |μt - μs| * |refF0U ν βt x| + 2 * μs * |refF0U ν βt x - refF0U ν βs x| := by
      have h1 := abs_add_le (2 * as * (refFaU ν βt x - refFaU ν βs x) + 2 * (at' - as) * refFaU ν βt x +
        2 * (μt - μs) * refF0U ν βt x) (2 * μs * (refF0U ν βt x - refF0U ν βs x))
      have h2 := abs_add_le (2 * as * (refFaU ν βt x - refFaU ν βs x) + 2 * (at' - as) * refFaU ν βt x)
        (2 * (μt - μs) * refF0U ν βt x)
      have h3 := abs_add_le (2 * as * (refFaU ν βt x - refFaU ν βs x)) (2 * (at' - as) * refFaU ν βt x)
      have h4 : |U_fn x| ≤ |2 * as * (refFaU ν βt x - refFaU ν βs x)| + |2 * (at' - as) * refFaU ν βt x| +
          |2 * (μt - μs) * refF0U ν βt x| + |2 * μs * (refF0U ν βt x - refF0U ν βs x)| := by
        rw [hsplitU]; linarith only [h1, h2, h3]
      have hμs0' : 0 < μs := hμs0
      simp only [abs_mul, abs_two, abs_of_pos has0, abs_of_pos hμs0'] at h4
      exact h4
    have h1a8 : 1 ≤ (as + 1) ^ 8 := one_le_pow₀ (by linarith only [has1])
    have ha18 : as + 1 ≤ (as + 1) ^ 8 := by
      calc as + 1 = (as + 1) ^ 1 := (pow_one _).symm
        _ ≤ (as + 1) ^ 8 := pow_le_pow_right₀ (by linarith only [has1]) (by norm_num)
    have h1Ps2 : 1 ≤ Ps ^ 2 := one_le_pow₀ hPs1
    have hU_hot : |U_fn x| ≤
        K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by
      have hnn_P : 0 ≤ Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by positivity
      have h4H_nn : 0 ≤ (4 : ℝ) ^ C.H := Real.rpow_nonneg (by norm_num) _
      have h4H2_nn : 0 ≤ (4 : ℝ) ^ (C.H + 2) := Real.rpow_nonneg (by norm_num) _
      have ht1 : 2 * as * |refFaU ν βt x - refFaU ν βs x| ≤
          4 * 10 ^ 6 * 4 ^ (C.H + 2) * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by
        calc 2 * as * |refFaU ν βt x - refFaU ν βs x|
            ≤ 2 * (as + 1) ^ 8 * (2 * 10 ^ 6 * 4 ^ (C.H + 2) * Ps ^ 2 * Ps ^ (-C.H) * (1 + x) ^ 3 * |Real.log βt - Real.log βs|) :=
              mul_le_mul (by linarith only [ha18]) hh1 (abs_nonneg _) (by positivity)
          _ = 4 * 10 ^ 6 * 4 ^ (C.H + 2) * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by ring
      have ht2 : 2 * |at' - as| * |refFaU ν βt x| ≤
          30 * 4 ^ C.H * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by
        calc 2 * |at' - as| * |refFaU ν βt x|
            ≤ 2 * ((21 / 10 : ℝ) * |Real.log βt - Real.log βs|) * (5 * 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hda two_pos.le) hh2 (abs_nonneg _) (by positivity)
          _ = 21 * (1 * 1) * (4 ^ C.H * (Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3)) := by ring
          _ ≤ 30 * ((as + 1) ^ 8 * Ps ^ 2) * (4 ^ C.H * (Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (mul_le_mul h1a8 h1Ps2 zero_le_one (by positivity))
                (by norm_num) (by norm_num)) (by positivity)
          _ = 30 * 4 ^ C.H * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by ring
      have ht3 : 2 * |μt - μs| * |refF0U ν βt x| ≤
          10 * 4 ^ C.H * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by
        calc 2 * |μt - μs| * |refF0U ν βt x|
            ≤ 2 * (2 * (as + 1) * |Real.log βt - Real.log βs|) * (4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdμ two_pos.le) hh3 (abs_nonneg _) (by positivity)
          _ = 4 * ((as + 1) * 1) * (4 ^ C.H * (Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3)) := by ring
          _ ≤ 10 * ((as + 1) ^ 8 * Ps ^ 2) * (4 ^ C.H * (Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (mul_le_mul ha18 h1Ps2 zero_le_one (by positivity))
                (by positivity) (by norm_num)) (by positivity)
          _ = 10 * 4 ^ C.H * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by ring
      have ht4 : 2 * μs * |refF0U ν βt x - refF0U ν βs x| ≤
          10 ^ 5 * 4 ^ C.H * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by
        calc 2 * μs * |refF0U ν βt x - refF0U ν βs x|
            ≤ ((as + 1) * 1) * (10 ^ 5 * 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3 * |Real.log βt - Real.log βs|) :=
              mul_le_mul (by linarith only [hμs_le, has0]) hh4 (abs_nonneg _) (by positivity)
          _ ≤ ((as + 1) ^ 8 * Ps ^ 2) * (10 ^ 5 * 4 ^ C.H * Ps ^ (-C.H) * (1 + x) ^ 3 * |Real.log βt - Real.log βs|) :=
              mul_le_mul_of_nonneg_right (mul_le_mul ha18 h1Ps2 zero_le_one (by positivity)) (by positivity)
          _ = 10 ^ 5 * 4 ^ C.H * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by ring
      have hfactor : 0 ≤ (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by
        positivity
      have hcoeff_hot : 4 * 10 ^ 6 * 4 ^ (C.H + 2) + (30 + 10 + 10 ^ 5) * 4 ^ C.H ≤ K_hot := by
        dsimp only [K_hot]; linarith only [h4H_nn]
      have hsum_hot : |U_fn x| ≤ (4 * 10 ^ 6 * 4 ^ (C.H + 2) + (30 + 10 + 10 ^ 5) * 4 ^ C.H) *
          ((as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3) := by
        linarith only [htriU, ht1, ht2, ht3, ht4]
      refine hsum_hot.trans ?_
      calc _ ≤ K_hot * ((as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_right hcoeff_hot hfactor
        _ = K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3 := by ring
    calc (1 + x) ^ (-C.Jsp) * |U_fn x|
        ≤ (1 + x) ^ (-C.Jsp) *
            (K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| * (1 + x) ^ 3) :=
          mul_le_mul_of_nonneg_left hU_hot (Real.rpow_nonneg (by linarith only [hx0]) _)
      _ = (K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs|) *
            ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 3) := by ring
      _ ≤ (K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs|) * 1 :=
          mul_le_mul_of_nonneg_left h1x_3 (by positivity)
      _ = K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs| := mul_one _
  -- Combine both parts of `interior_parts34_part2`
  have hN_main_le : N_main.eval as ≤ N.eval as := by
    simp only [N, PosPoly.eval_add]; linarith only [N_diff.eval_nonneg has0.le]
  have hN_diff_le : N_diff.eval as ≤ N.eval as := by
    simp only [N, PosPoly.eval_add]; linarith only [N_main.eval_nonneg has0.le]
  have hN_main_eval : N_main.eval as = C_tot * (as + 1) ^ 8 := by
    simp only [N_main, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  constructor
  · have hprep := prepNorm_le (H := C.H) hPs0.le hX2_UV (S := 16 * M_all) (fun x hx => by
      have h16 : (1 + x) ^ 2 ≤ 16 := by nlinarith only [hx.1, hx.2]
      exact (hUV_pt x hx.1).trans (by nlinarith only [h16, hM_all_nn])) hhot_UV
    refine hprep.trans ?_
    have hsPs_le : √Ps ≤ Ps := by rw [Real.sqrt_le_left hPs0.le]; nlinarith only [hPs1]
    have hPs_le2 : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
    have hcan : Ps ^ C.H * Ps ^ (-C.H) = 1 := by
      rw [← Real.rpow_add hPs0, add_neg_cancel, Real.rpow_zero]
    have ht1 : √Ps * (2 * M_all * √M4) ≤
        2 * √M4 * K_pt * (as + 1) ^ 8 * |Real.log βt - Real.log βs| * Ps ^ 2 := by
      rw [hM_all_eq]
      have hsq : √Ps * Ps ≤ Ps ^ 2 := by nlinarith only [hsPs_le, hPs0]
      rw [show √Ps * (2 * (K_pt * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs|) * √M4) =
          (2 * √M4 * K_pt * (as + 1) ^ 8 * |Real.log βt - Real.log βs|) * (√Ps * Ps) by ring]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have ht2 : 16 * M_all ≤ 16 * K_pt * (as + 1) ^ 8 * |Real.log βt - Real.log βs| * Ps ^ 2 := by
      rw [hM_all_eq]
      rw [show 16 * (K_pt * (as + 1) ^ 8 * Ps * |Real.log βt - Real.log βs|) =
          (16 * K_pt * (as + 1) ^ 8 * |Real.log βt - Real.log βs|) * Ps by ring]
      exact mul_le_mul_of_nonneg_left hPs_le2 (by positivity)
    have ht3 : Ps ^ C.H * (K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs|) =
        K_hot * (as + 1) ^ 8 * |Real.log βt - Real.log βs| * Ps ^ 2 := by
      rw [show Ps ^ C.H * (K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs|) =
          (Ps ^ C.H * Ps ^ (-C.H)) * (K_hot * (as + 1) ^ 8 * |Real.log βt - Real.log βs| * Ps ^ 2) by ring,
        hcan, one_mul]
    have hcoeff : 2 * √M4 * K_pt + 16 * K_pt + K_hot ≤ C_tot := by
      dsimp only [C_tot]; nlinarith only [show 0 ≤ K_pt by dsimp only [K_pt]; positivity]
    have hbd_main : √Ps * (2 * M_all * √M4) + 16 * M_all +
          Ps ^ C.H * (K_hot * (as + 1) ^ 8 * Ps ^ 2 * Ps ^ (-C.H) * |Real.log βt - Real.log βs|) ≤
        N_main.eval as * |Real.log βt - Real.log βs| * Ps ^ 2 := by
      rw [hN_main_eval, ht3]
      have hnn : 0 ≤ (as + 1) ^ 8 * |Real.log βt - Real.log βs| * Ps ^ 2 := by positivity
      calc _ ≤ (2 * √M4 * K_pt + 16 * K_pt + K_hot) * ((as + 1) ^ 8 * |Real.log βt - Real.log βs| * Ps ^ 2) := by
              linarith only [ht1, ht2]
        _ ≤ C_tot * ((as + 1) ^ 8 * |Real.log βt - Real.log βs| * Ps ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff hnn
        _ = C_tot * (as + 1) ^ 8 * |Real.log βt - Real.log βs| * Ps ^ 2 := by ring
    exact hbd_main.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN_main_le (abs_nonneg _)) (sq_nonneg _))
  · exact hd_pair.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN_diff_le (abs_nonneg _)) (Real.rpow_nonneg hPs0.le _))

end ThermoBlowup.Dyn.Final.S
