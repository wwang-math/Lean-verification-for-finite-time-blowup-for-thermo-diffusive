/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 5): M4 — `Dyn.VIIB.Need.unstableparamv4_rows` (N3)

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this file proves parts (1) and (3) of
`Dyn.VIIB.Need.unstableparamv4_rows Φ.PF` (`DynVIIB3c1.lean:101`) 100% literally, and provides
the exact literal assembly theorem `unstableparamv4_rows_of_part2` yielding full
`Dyn.VIIB.Need.unstableparamv4_rows Φ.PF` from Track S's literal static part (2) hypothesis.
-/
import ThermoBlowup.FinM1
import ThermoBlowup.DynVIIB3c1

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact

/-- Literal Track S part (2) of `Dyn.VIIB.Need.unstableparamv4_rows PF`: static prepared bounds
for `M_i = Q φ̇_i`, `Ḟ_a`, `χ_i`, frame `F_a` pairing, and central column regularity. -/
def unstableparamv4_rows_part2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∀ (C : CutsData), ∃ (N : PosPoly) (βC : ℝ), βmin ≤ βC ∧
    ∀ β (hβ : βmin ≤ β), βC ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ
      (∀ i ∈ centralModes,
        MemLp (fun x => (phiDotU PF β i x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (phiDotV PF β i x : ℂ)) 2 (ouMeasure a) ∧
        Measurable (projPhiDotU PF β hβ i) ∧ Measurable (projPhiDotV PF β hβ i) ∧
        IsPrepFinite P C.Jsp C.Kout (projPhiDotU PF β hβ i) (projPhiDotV PF β hβ i) ∧
        prepFnNorm a P C.H C.Jsp C.Kout (projPhiDotU PF β hβ i) (projPhiDotV PF β hβ i) ≤
          N.eval a * √P ∧
        x2Norm a (phiDotU PF β i) (phiDotV PF β i) ≤ N.eval a ∧
        Measurable (S.chiU i) ∧
        IsPrepFinite P C.Jsp C.Kout (S.chiU i) (fun _ => 0) ∧
        prepFnNorm a P C.H C.Jsp C.Kout (S.chiU i) (fun _ => 0) ≤ N.eval a * √P ∧
        Measurable (dilOp (S.chiU i)) ∧ Measurable (dilOp (S.chiV i)) ∧
        ContDiff ℝ ∞ (S.phiU i) ∧ ContDiff ℝ ∞ (S.phiV i) ∧
        (∀ x ≥ 0, |S.phiU i x| + |S.phiV i x| ≤ N.eval a * P * (1 + x) ^ 2)) ∧
      Measurable (refSdotU ν β) ∧ Measurable (refSdotV ν β) ∧
      Measurable (refFaDotU ν β) ∧ Measurable (refFaDotV ν β) ∧
      IsPrepFinite P C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) ∧
      prepFnNorm a P C.H C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ^ 2 ∧
      (∀ j ∈ frameModes, |S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ N.eval a)

section Pack

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)

/-- M4 Part (1) for any `SmoothPack`: frame normalization `uc8Kappa = -modeGamma`, realness of
central rows, and `λ₁ / a → 1` as `β → ∞`. -/
theorem unstableparamv4_rows_part1_pack :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      (∀ β (hβ : βmin ≤ β), βstar ≤ β →
        (∀ j ∈ frameModes, uc8Kappa Φ.PF β hβ j = -modeGamma Φ.PF β j) ∧
        (∀ i ∈ centralModes, ∀ u v : ℝ → ℝ,
          ((Φ.PF.five β hβ).psi i (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
            R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0)) ∧
      Tendsto (fun β => if h : βmin ≤ β then (Φ.PF.five β h).eig .frame1 / refA ν β else 1)
        atTop (𝓝 1) := by
  obtain ⟨β₁, hβ₁, hkap⟩ := uc8Kappa_eq_neg_modeGamma Φ
  refine ⟨max βmin (β₁ + 1), le_max_left _ _, fun β hβ hge => ?_, ?_⟩
  · have hb1 : β₁ < β := by linarith [(le_max_right βmin (β₁ + 1)).trans hge]
    exact ⟨fun j hj => (hkap β hβ hb1 j hj).2, fun i _ u v => psi_toX2_im_zero Φ hβ i u v⟩
  · have ht1 : Tendsto (fun β => Φ.lam .frame1 β / refA ν β) atTop (𝓝 1) := by
      have h1 := Φ.isNamed.named.frame.asymp 1 (by simp)
      simpa only [frameLam, ↓reduceIte, Nat.cast_one] using h1
    refine ht1.congr' ?_
    filter_upwards [eventually_ge_atTop βmin] with β hβ
    rw [dite_eq_left hβ, Φ.isNamed.eig_eq β hβ .frame1]

/-- M4 Part (3) for any `SmoothPack`: all seven unstable-mode continuity and right-limit clauses. -/
theorem unstableparamv4_rows_part3_pack :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
        (∀ t ∈ Icc s₀ S, βstar ≤ β t) →
        (∀ j ∈ unstableModes,
          ContinuousOn (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).eig j else 0) (Icc s₀ S)) ∧
        (∀ j ∈ frameModes,
          ContinuousOn (fun t => if ht : βmin ≤ β t then uc8Kappa Φ.PF (β t) ht j else 0) (Icc s₀ S)) ∧
        ContinuousOn (fun t => modeGamma Φ.PF (β t) .fast) (Icc s₀ S) ∧
        (∀ j ∈ unstableModes, ∀ i ∈ centralModes,
          ContinuousOn (fun t => if ht : βmin ≤ β t then
            (Φ.PF.five (β t) ht).psiFn j (phiDotU Φ.PF (β t) i) (phiDotV Φ.PF (β t) i) else 0) (Icc s₀ S)) ∧
        (∀ (u v : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t)) →
          (∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧ ContinuousOn (fun t => v t x) (Icc s₀ S)) →
          (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
          ∀ j ∈ unstableModes,
            ContinuousOn (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn j (u t) (v t) else 0)
              (Icc s₀ S)) ∧
        (∀ (gu gv : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ S, Measurable (gu t) ∧ Measurable (gv t)) →
          (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
            Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
          (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
            ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
          ∀ (hβ₀ : βmin ≤ β s₀), ∀ j ∈ unstableModes,
            Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).psiFn j (gu t) (gv t) else 0)
              (𝓝[>] s₀) (𝓝 ((Φ.PF.five (β s₀) hβ₀).psiFn j (gu s₀) (gv s₀)))) ∧
        (∀ (Ru Rv : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ S, Measurable (Ru t) ∧ Measurable (Rv t)) →
          (∀ x ≥ 0, ContinuousOn (fun t => Ru t x) (Icc s₀ S) ∧ ContinuousOn (fun t => Rv t x) (Icc s₀ S)) →
          (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Ru t x| + |Rv t x| ≤ M * (1 + x) ^ k) →
          ∀ (hβ₀ : βmin ≤ β s₀), ∀ j ∈ unstableModes,
            Tendsto (fun t => if ht : βmin ≤ β t then modeLdotSjR Φ.PF (β t) ht j (Ru t) (Rv t) else 0)
              (𝓝[>] s₀) (𝓝 (modeLdotSjR Φ.PF (β s₀) hβ₀ j (Ru s₀) (Rv s₀)))) := by
  obtain ⟨β₁, hβ₁, hcontM, hcontK⟩ := modes_continuity Φ
  obtain ⟨β₂, hβ₂, hcurv_cont, -, hcurv_lim⟩ := curve_lemma Φ
  let B := max βmin (max β₁ β₂ + 1)
  refine ⟨B, le_max_left _ _, fun s₀ S β hlt hβ_cont hβ_ge => ?_⟩
  have hmaps1 : MapsTo β (Icc s₀ S) (Ioi β₁) := fun t ht => by
    have h1 := (le_max_right βmin (max β₁ β₂ + 1)).trans (hβ_ge t ht)
    have h2 := le_max_left β₁ β₂
    show β₁ < β t
    linarith
  have hgt2 : ∀ t ∈ Icc s₀ S, β₂ < β t := fun t ht => by
    have h1 := (le_max_right βmin (max β₁ β₂ + 1)).trans (hβ_ge t ht)
    have h2 := le_max_right β₁ β₂
    linarith
  refine ⟨fun j _ => (hcontM j).1.comp hβ_cont hmaps1,
    fun j hj => (hcontK j hj).comp hβ_cont hmaps1,
    (hcontM .fast).2.1.comp hβ_cont hmaps1,
    fun j _ i _ => ((hcontM i).2.2.2.2.2.2.2.2 j).comp hβ_cont hmaps1,
    fun u v hmeas hpt henv j _ => (hcurv_cont s₀ S β hlt hβ_cont hgt2 u v hmeas hpt henv j).1,
    fun gu gv hmeas hpt henv hβ₀ j _ => (hcurv_lim s₀ S β hlt hβ_cont hgt2 gu gv hmeas hpt henv hβ₀ j).1,
    fun Ru Rv hmeas hpt ⟨M, k, henv⟩ hβ₀ j _ => ?_⟩
  have hpt_gt : ∀ x ≥ 0, Tendsto (fun t => Ru t x) (𝓝[>] s₀) (𝓝 (Ru s₀ x)) ∧
      Tendsto (fun t => Rv t x) (𝓝[>] s₀) (𝓝 (Rv s₀ x)) := fun x hx => by
    have hle : 𝓝[>] s₀ ≤ 𝓝[Icc s₀ S] s₀ :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hlt) fun t ht => ⟨ht.1.le, ht.2.le⟩)
    exact ⟨((hpt x hx).1 s₀ ⟨le_rfl, hlt.le⟩).mono_left hle,
      ((hpt x hx).2 s₀ ⟨le_rfl, hlt.le⟩).mono_left hle⟩
  have henv_δ : ∃ (δ M' : ℝ) (k' : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
      ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |Ru t x| + |Rv t x| ≤ M' * (1 + x) ^ k' :=
    ⟨S - s₀, M, k, sub_pos.mpr hlt, by linarith, fun t ht x hx =>
      henv t ⟨ht.1, by linarith [ht.2]⟩ x hx⟩
  exact (hcurv_lim s₀ S β hlt hβ_cont hgt2 Ru Rv hmeas hpt_gt henv_δ hβ₀ j).2.2

/-- Full literal assembly of `Dyn.VIIB.Need.unstableparamv4_rows Φ.PF` for any `SmoothPack`,
given Track S's literal static part (2) hypothesis. -/
theorem unstableparamv4_rows_of_part2_pack (hS : unstableparamv4_rows_part2 Φ.PF) :
    Dyn.VIIB.Need.unstableparamv4_rows Φ.PF := by
  intro _ _
  obtain ⟨β₁, hβ₁, h1a, h1b⟩ := unstableparamv4_rows_part1_pack Φ
  obtain ⟨β₃, hβ₃, h3⟩ := unstableparamv4_rows_part3_pack Φ
  refine ⟨max β₁ β₃, hβ₁.trans (le_max_left _ _),
    fun β hβ hge => h1a β hβ ((le_max_left _ _).trans hge), h1b, fun C => ?_,
    fun s₀ S β hlt hβ_c hge => h3 s₀ S β hlt hβ_c (fun t ht => (le_max_right _ _).trans (hge t ht))⟩
  obtain ⟨N, βC, _, hC⟩ := hS C
  exact ⟨N, max (max β₁ β₃) βC, le_max_left _ _,
    fun β hβ hge => hC β hβ ((le_max_right _ _).trans hge)⟩

end Pack

/-! ### `FinalData` Headline Theorems (M4) -/

/-- M4 Part (1) for `Φ : FinalData ν wPin`. -/
theorem unstableparamv4_rows_part1_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      (∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        (∀ j ∈ frameModes, uc8Kappa Φ.PF β hβ j = -modeGamma Φ.PF β j) ∧
        (∀ i ∈ centralModes, ∀ u v : ℝ → ℝ,
          ((Φ.PF.five β hβ).psi i (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
            R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0)) ∧
      Tendsto (fun β => if h : Φ.β₁ ≤ β then (Φ.PF.five β h).eig .frame1 / refA ν β else 1)
        atTop (𝓝 1) :=
  unstableparamv4_rows_part1_pack (SmoothPack.ofFinal Φ)

/-- M4 Part (3) for `Φ : FinalData ν wPin`. -/
theorem unstableparamv4_rows_part3_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
        (∀ t ∈ Icc s₀ S, βstar ≤ β t) →
        (∀ j ∈ unstableModes,
          ContinuousOn (fun t => if ht : Φ.β₁ ≤ β t then (Φ.PF.five (β t) ht).eig j else 0) (Icc s₀ S)) ∧
        (∀ j ∈ frameModes,
          ContinuousOn (fun t => if ht : Φ.β₁ ≤ β t then uc8Kappa Φ.PF (β t) ht j else 0) (Icc s₀ S)) ∧
        ContinuousOn (fun t => modeGamma Φ.PF (β t) .fast) (Icc s₀ S) ∧
        (∀ j ∈ unstableModes, ∀ i ∈ centralModes,
          ContinuousOn (fun t => if ht : Φ.β₁ ≤ β t then
            (Φ.PF.five (β t) ht).psiFn j (phiDotU Φ.PF (β t) i) (phiDotV Φ.PF (β t) i) else 0) (Icc s₀ S)) ∧
        (∀ (u v : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t)) →
          (∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧ ContinuousOn (fun t => v t x) (Icc s₀ S)) →
          (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
          ∀ j ∈ unstableModes,
            ContinuousOn (fun t => if ht : Φ.β₁ ≤ β t then (Φ.PF.five (β t) ht).psiFn j (u t) (v t) else 0)
              (Icc s₀ S)) ∧
        (∀ (gu gv : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ S, Measurable (gu t) ∧ Measurable (gv t)) →
          (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
            Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
          (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
            ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
          ∀ (hβ₀ : Φ.β₁ ≤ β s₀), ∀ j ∈ unstableModes,
            Tendsto (fun t => if ht : Φ.β₁ ≤ β t then (Φ.PF.five (β t) ht).psiFn j (gu t) (gv t) else 0)
              (𝓝[>] s₀) (𝓝 ((Φ.PF.five (β s₀) hβ₀).psiFn j (gu s₀) (gv s₀)))) ∧
        (∀ (Ru Rv : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ S, Measurable (Ru t) ∧ Measurable (Rv t)) →
          (∀ x ≥ 0, ContinuousOn (fun t => Ru t x) (Icc s₀ S) ∧ ContinuousOn (fun t => Rv t x) (Icc s₀ S)) →
          (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Ru t x| + |Rv t x| ≤ M * (1 + x) ^ k) →
          ∀ (hβ₀ : Φ.β₁ ≤ β s₀), ∀ j ∈ unstableModes,
            Tendsto (fun t => if ht : Φ.β₁ ≤ β t then modeLdotSjR Φ.PF (β t) ht j (Ru t) (Rv t) else 0)
              (𝓝[>] s₀) (𝓝 (modeLdotSjR Φ.PF (β s₀) hβ₀ j (Ru s₀) (Rv s₀)))) :=
  unstableparamv4_rows_part3_pack (SmoothPack.ofFinal Φ)

/-- **M4 Full Literal Assembly (`Dyn.VIIB.Need.unstableparamv4_rows Φ.PF`)**: given Track S's
literal static part (2), produces the full literal `Dyn.VIIB.Need.unstableparamv4_rows Φ.PF`. -/
theorem unstableparamv4_rows_of_part2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hS : unstableparamv4_rows_part2 Φ.PF) :
    Dyn.VIIB.Need.unstableparamv4_rows Φ.PF :=
  unstableparamv4_rows_of_part2_pack (SmoothPack.ofFinal Φ) hS

end ThermoBlowup.Dyn.Final.M
