/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 5b): Part (2) of `Dyn.VIIB.Need.unstableparamv4_rows` (N3)

Provides:
1. Literal split definitions `unstableparamv4_rows_part1`, `unstableparamv4_rows_part2`, and
   `unstableparamv4_rows_part3` of `Dyn.VIIB.Need.unstableparamv4_rows` (`DynVIIB3c1.lean:101-174`),
   plus the assembly lemma `unstableparamv4_rows_of_parts`.
2. Fixed-`C` repaired definitions `unstableparamv4_rows_part2_at` and `unstableparamv4_rows_at`
   (resolving the SEAMS S10/S12 cut-order obstruction: `CentralCore.central_core_family` and
   `Canon6.centralenvv4_prepared_canon` require `K₀(H) ≤ C.Kin`, whereas literal Part (2)
   quantifies `∀ C : CutsData` without a cut lower bound), plus `unstableparamv4_rows_at_of_parts`.
3. Full proof of `unstableparamv4_rows_part2_at_final` in exact cut-admissibility order
   (`ROUND12_OVERVIEW.md` §3):
     `∀ {H : ℝ}, 6 ≤ H → ∃ K₀ : ℝ, ∀ (C : CutsData), C.H = H → K₀ ≤ C.Kin → unstableparamv4_rows_part2_at Φ.PF C`.
-/
import ThermoBlowup.DynVIIB3c1
import ThermoBlowup.FinS4a
import ThermoBlowup.FinS4b
import ThermoBlowup.FinS5a

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.CentralCol
open ThermoBlowup.FastCol ThermoBlowup.FrameCol

/-! ### 1. Literal split definitions and assembly for `Dyn.VIIB.Need.unstableparamv4_rows` (N3) -/

/-- Literal Track M Part (1) of `Dyn.VIIB.Need.unstableparamv4_rows PF` (`DynVIIB3c1.lean:107-113`). -/
def unstableparamv4_rows_part1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 < ν → ν < 1 →
  ∃ (βstar : ℝ), βmin ≤ βstar ∧
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      (∀ j ∈ frameModes, uc8Kappa PF β hβ j = -modeGamma PF β j) ∧
      (∀ i ∈ centralModes, ∀ u v : ℝ → ℝ,
        ((PF.five β hβ).psi i (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
          R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0)) ∧
    Tendsto (fun β => if h : βmin ≤ β then (PF.five β h).eig .frame1 / refA ν β else 1)
      atTop (𝓝 1)

/-- Literal Track S Part (2) of `Dyn.VIIB.Need.unstableparamv4_rows PF` at a single fixed cut
package `C : CutsData` (`DynVIIB3c1.lean:116-139`). -/
def unstableparamv4_rows_part2_at {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  2 / 3 < ν → ν < 1 →
  ∃ (N : PosPoly) (βC : ℝ), βmin ≤ βC ∧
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

/-- Literal Track S Part (2) of `Dyn.VIIB.Need.unstableparamv4_rows PF` (`DynVIIB3c1.lean:116-139`),
quantifying over all `C : CutsData`. -/
def unstableparamv4_rows_part2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∀ C : CutsData, unstableparamv4_rows_part2_at PF C

/-- Literal Track M Part (3) of `Dyn.VIIB.Need.unstableparamv4_rows PF` (`DynVIIB3c1.lean:141-173`). -/
def unstableparamv4_rows_part3 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 < ν → ν < 1 →
  ∃ (βstar : ℝ), βmin ≤ βstar ∧
    ∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
      (∀ t ∈ Icc s₀ S, βstar ≤ β t) →
      (∀ j ∈ unstableModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).eig j else 0) (Icc s₀ S)) ∧
      (∀ j ∈ frameModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then uc8Kappa PF (β t) ht j else 0) (Icc s₀ S)) ∧
      ContinuousOn (fun t => modeGamma PF (β t) .fast) (Icc s₀ S) ∧
      (∀ j ∈ unstableModes, ∀ i ∈ centralModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then
          (PF.five (β t) ht).psiFn j (phiDotU PF (β t) i) (phiDotV PF (β t) i) else 0) (Icc s₀ S)) ∧
      (∀ (u v : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t)) →
        (∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧ ContinuousOn (fun t => v t x) (Icc s₀ S)) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
        ∀ j ∈ unstableModes,
          ContinuousOn (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn j (u t) (v t) else 0)
            (Icc s₀ S)) ∧
      (∀ (gu gv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (gu t) ∧ Measurable (gv t)) →
        (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
          Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
        (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
          ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ₀ : βmin ≤ β s₀), ∀ j ∈ unstableModes,
          Tendsto (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn j (gu t) (gv t) else 0)
            (𝓝[>] s₀) (𝓝 ((PF.five (β s₀) hβ₀).psiFn j (gu s₀) (gv s₀)))) ∧
      (∀ (Ru Rv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (Ru t) ∧ Measurable (Rv t)) →
        (∀ x ≥ 0, ContinuousOn (fun t => Ru t x) (Icc s₀ S) ∧ ContinuousOn (fun t => Rv t x) (Icc s₀ S)) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Ru t x| + |Rv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ₀ : βmin ≤ β s₀), ∀ j ∈ unstableModes,
          Tendsto (fun t => if ht : βmin ≤ β t then modeLdotSjR PF (β t) ht j (Ru t) (Rv t) else 0)
            (𝓝[>] s₀) (𝓝 (modeLdotSjR PF (β s₀) hβ₀ j (Ru s₀) (Rv s₀))))

/-- Assembly lemma: Parts (1), (2), (3) combine into full `Dyn.VIIB.Need.unstableparamv4_rows PF`. -/
theorem unstableparamv4_rows_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin}
    (h1 : unstableparamv4_rows_part1 PF)
    (h2 : unstableparamv4_rows_part2 PF)
    (h3 : unstableparamv4_rows_part3 PF) :
    Dyn.VIIB.Need.unstableparamv4_rows PF := by
  intro hν1 hν2
  obtain ⟨β₁, hβ₁, hp1, htend⟩ := h1 hν1 hν2
  obtain ⟨β₃, _, hp3⟩ := h3 hν1 hν2
  let βstar := max β₁ β₃
  refine ⟨βstar, hβ₁.trans (le_max_left _ _),
    fun β hβ hβs => hp1 β hβ ((le_max_left _ _).trans hβs),
    htend,
    fun C => ?_,
    fun s₀ S β hlt hcont hge => hp3 s₀ S β hlt hcont fun t ht => (le_max_right _ _).trans (hge t ht)⟩
  obtain ⟨N, βC, _, hp2⟩ := h2 C hν1 hν2
  exact ⟨N, max βstar βC, le_max_left _ _, fun β hβ hβs => hp2 β hβ ((le_max_right _ _).trans hβs)⟩

/-- SEAMS S10/S12 fixed-`C` repaired `unstableparamv4_rows` at one cut package `C : CutsData`. -/
def unstableparamv4_rows_at {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  2 / 3 < ν → ν < 1 →
  ∃ (βstar : ℝ), βmin ≤ βstar ∧
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      (∀ j ∈ frameModes, uc8Kappa PF β hβ j = -modeGamma PF β j) ∧
      (∀ i ∈ centralModes, ∀ u v : ℝ → ℝ,
        ((PF.five β hβ).psi i (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
          R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0)) ∧
    Tendsto (fun β => if h : βmin ≤ β then (PF.five β h).eig .frame1 / refA ν β else 1)
      atTop (𝓝 1) ∧
    (∃ (N : PosPoly) (βC : ℝ), βstar ≤ βC ∧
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
        (∀ j ∈ frameModes, |S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ N.eval a)) ∧
    (∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
      (∀ t ∈ Icc s₀ S, βstar ≤ β t) →
      (∀ j ∈ unstableModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).eig j else 0) (Icc s₀ S)) ∧
      (∀ j ∈ frameModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then uc8Kappa PF (β t) ht j else 0) (Icc s₀ S)) ∧
      ContinuousOn (fun t => modeGamma PF (β t) .fast) (Icc s₀ S) ∧
      (∀ j ∈ unstableModes, ∀ i ∈ centralModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then
          (PF.five (β t) ht).psiFn j (phiDotU PF (β t) i) (phiDotV PF (β t) i) else 0) (Icc s₀ S)) ∧
      (∀ (u v : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t)) →
        (∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧ ContinuousOn (fun t => v t x) (Icc s₀ S)) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
        ∀ j ∈ unstableModes,
          ContinuousOn (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn j (u t) (v t) else 0)
            (Icc s₀ S)) ∧
      (∀ (gu gv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (gu t) ∧ Measurable (gv t)) →
        (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
          Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
        (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
          ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ₀ : βmin ≤ β s₀), ∀ j ∈ unstableModes,
          Tendsto (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn j (gu t) (gv t) else 0)
            (𝓝[>] s₀) (𝓝 ((PF.five (β s₀) hβ₀).psiFn j (gu s₀) (gv s₀)))) ∧
      (∀ (Ru Rv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (Ru t) ∧ Measurable (Rv t)) →
        (∀ x ≥ 0, ContinuousOn (fun t => Ru t x) (Icc s₀ S) ∧ ContinuousOn (fun t => Rv t x) (Icc s₀ S)) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Ru t x| + |Rv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ₀ : βmin ≤ β s₀), ∀ j ∈ unstableModes,
          Tendsto (fun t => if ht : βmin ≤ β t then modeLdotSjR PF (β t) ht j (Ru t) (Rv t) else 0)
            (𝓝[>] s₀) (𝓝 (modeLdotSjR PF (β s₀) hβ₀ j (Ru s₀) (Rv s₀)))))

/-- Fixed-`C` assembly lemma: Parts (1), (2_at C), (3) combine into `unstableparamv4_rows_at PF C`. -/
theorem unstableparamv4_rows_at_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    (h1 : unstableparamv4_rows_part1 PF)
    (h2 : unstableparamv4_rows_part2_at PF C)
    (h3 : unstableparamv4_rows_part3 PF) :
    unstableparamv4_rows_at PF C := by
  intro hν1 hν2
  obtain ⟨β₁, hβ₁, hp1, htend⟩ := h1 hν1 hν2
  obtain ⟨N, βC, _, hp2⟩ := h2 hν1 hν2
  obtain ⟨β₃, _, hp3⟩ := h3 hν1 hν2
  let βstar := max β₁ β₃
  exact ⟨βstar, hβ₁.trans (le_max_left _ _),
    fun β hβ hβs => hp1 β hβ ((le_max_left _ _).trans hβs),
    htend,
    ⟨N, max βstar βC, le_max_left _ _, fun β hβ hβs => hp2 β hβ ((le_max_right _ _).trans hβs)⟩,
    fun s₀ S β hlt hcont hge => hp3 s₀ S β hlt hcont fun t ht => (le_max_right _ _).trans (hge t ht)⟩

/-! ### 2. Positive scaling & cut monotonicity for `prepFnNorm` -/

private lemma prepFnNorm_div_scale_le {a P H J K c : ℝ} {gu gv : ℝ → ℝ}
    (hc : 0 < c) (hP : 0 ≤ P)
    (hf : IsPrepFinite P J K gu gv) :
    prepFnNorm a P H J K gu gv ≤ c * prepFnNorm a P H J K (fun x => gu x / c) (fun x => gv x / c) := by
  have h1 : x2Norm a gu gv = c * x2Norm a (fun x => gu x / c) (fun x => gv x / c) := by
    unfold x2Norm
    have heq : (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) =
        fun x => c ^ 2 * (((gu x / c) ^ 2 + (gv x / c) ^ 2) * gw a x) := by
      funext x; field_simp [hc.ne']
    rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hbdd1 : BddAbove ((fun x => |gu x / c| + |gv x / c|) '' Icc (0 : ℝ) 3) := by
    obtain ⟨M₁, hM₁⟩ := hf.1
    refine ⟨M₁ / c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [abs_div, abs_div, abs_of_pos hc, ← add_div]
    exact div_le_div_of_nonneg_right (hM₁ x hx) hc.le
  have h2 : sSup ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) ≤
      c * sSup ((fun x => |gu x / c| + |gv x / c|) '' Icc (0 : ℝ) 3) := by
    refine csSup_le (nonempty_Icc.mpr (by norm_num) |>.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hmem : |gu x / c| + |gv x / c| ≤ sSup ((fun x => |gu x / c| + |gv x / c|) '' Icc (0 : ℝ) 3) :=
      le_csSup hbdd1 ⟨x, hx, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hmem hc.le
    rw [abs_div, abs_div, abs_of_pos hc, ← add_div, mul_div_cancel₀ _ hc.ne'] at hmul
    exact hmul
  have hbdd2 : BddAbove ((fun x => (1 + x) ^ (-J) * |gu x / c|) '' Ici (cutPoint K P)) := by
    obtain ⟨M₂, hM₂⟩ := hf.2
    refine ⟨M₂ / c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [abs_div, abs_of_pos hc, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hM₂ x hx) hc.le
  have h3 : sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) ≤
      c * sSup ((fun x => (1 + x) ^ (-J) * |gu x / c|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hmem : (1 + x) ^ (-J) * |gu x / c| ≤
        sSup ((fun x => (1 + x) ^ (-J) * |gu x / c|) '' Ici (cutPoint K P)) :=
      le_csSup hbdd2 ⟨x, hx, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hmem hc.le
    rw [abs_div, abs_of_pos hc, mul_div_assoc', mul_div_cancel₀ _ hc.ne'] at hmul
    exact hmul
  unfold prepFnNorm prepNorm
  have hPH : 0 ≤ P ^ H := Real.rpow_nonneg hP H
  have h3' := mul_le_mul_of_nonneg_left h3 hPH
  have hx2_eq : √P * (√(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x)) =
      c * (√P * √(∫ x in Ioi (0 : ℝ), ((gu x / c) ^ 2 + (gv x / c) ^ 2) * gw a x)) := by
    have : √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) =
        c * √(∫ x in Ioi (0 : ℝ), ((gu x / c) ^ 2 + (gv x / c) ^ 2) * gw a x) := h1
    rw [this]; ring
  linarith only [hx2_eq, h2, h3']

/-! ### 3. Main theorem: `unstableparamv4_rows_part2_at_final` -/

set_option maxHeartbeats 1600000 in
/-- **Track S Item S-e (`unstableparamv4_rows_part2_at Φ.PF C`)** in exact cut-admissibility order
`∀ {H : ℝ}, 6 ≤ H → ∃ K₀ : ℝ, ∀ (C : CutsData), C.H = H → K₀ ≤ C.Kin → unstableparamv4_rows_part2_at Φ.PF C`. -/
theorem unstableparamv4_rows_part2_at_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {H : ℝ} (hH6 : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (C : CutsData), C.H = H → K₀ ≤ C.Kin →
      unstableparamv4_rows_part2_at Φ.PF C := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  -- Upstream cut-ordered families (thresholds depend ONLY on `H`, NOT on `C`!)
  obtain ⟨K_pr, _, hproj_all⟩ := projPhiDot_bounds_final Φ hH6
  obtain ⟨K_cc, _, hcc_all⟩ :=
    CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central hω hωs hd₀ (H := H) (by linarith only [hH6])
  -- Cut-independent families
  obtain ⟨N_pd, β_pd, hβ_pd1, hpd⟩ := phiDot_ouRep_and_x2 Φ
  obtain ⟨β_sm, hβ_sm1, hphi_sm⟩ := phi_contDiff_top_final Φ
  obtain ⟨N_psi, β_psi, hβ_psi1, hpsi⟩ := psi_opNorm_bounds_final Φ
  obtain ⟨β_sd, _, hsd_c⟩ := refSdot_refFaDot_continuous hν1 hν2
  obtain ⟨β_pf, _, hpf_sm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- Choose `K₀ := max K_pr K_cc` (depends ONLY on `H`, `ν`, `wPin`)
  refine ⟨max K_pr K_cc, fun C hCH hCKin _ _ => ?_⟩
  have hCKin_pr : K_pr ≤ C.Kin := (le_max_left _ _).trans hCKin
  have hCKout_cc : K_cc ≤ C.Kout := ((le_max_right _ _).trans hCKin).trans C.Kin_le_Kout
  obtain ⟨N_pr, β_pr, hβ_pr1, _, hpr⟩ := hproj_all C hCH hCKin_pr
  obtain ⟨N_fa, β_fa, _, hfa⟩ := interior_parts34_part1_final hν1 hν2 C
  obtain ⟨_, _, C_cc, n_cc, _, _, hCcc1, β_cc, hcc⟩ := hcc_all C.Kout hCKout_cc
  -- Gaussian integral constant `M₁ := ∫_{Ioi 0} (1 + x) * gw 1 x`
  have hI1 : IntegrableOn (fun x => (1 + x) ^ (1 : ℕ) * gw 1 x) (Ioi 0) :=
    integrableOn_one_add_pow_gw1 1
  set M1 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ (1 : ℕ) * gw 1 x
  have hM1_nn : 0 ≤ M1 :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (by linarith [mem_Ioi.mp hx]) (gw_pos 1 x).le
  let N_cc : PosPoly := (PosPoly.const ((√M1 + 3) * C_cc + 1) (by positivity)).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow n_cc)
  let N : PosPoly := ((N_pr.add N_fa).add (N_pd.add N_psi)).add N_cc
  let βC : ℝ := max (max (max Φ.β₁ β_pr) (max β_fa β_cc))
    (max (max (max β_pd β_sm) (max β_psi β_sd)) (max β_pf β_cf))
  refine ⟨N, βC,
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
    fun β hβ hβC => ?_⟩
  simp only [βC, max_le_iff] at hβC
  obtain ⟨⟨⟨_, hβ_pr⟩, hβ_fa, hβ_cc⟩, ⟨⟨hβ_pd, hβ_sm⟩, hβ_psi, hβ_sd⟩, hβ_pf, hβ_cf⟩ := hβC
  have hCF := hcf β hβ_cf ν hνI
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsP1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
  have hN_ge : N_pr.eval a ≤ N.eval a ∧ N_fa.eval a ≤ N.eval a ∧ N_pd.eval a ≤ N.eval a ∧
      N_psi.eval a ≤ N.eval a ∧ N_cc.eval a ≤ N.eval a := by
    simp only [N, PosPoly.eval_add]
    have e1 := N_pr.eval_nonneg ha0.le
    have e2 := N_fa.eval_nonneg ha0.le
    have e3 := N_pd.eval_nonneg ha0.le
    have e4 := N_psi.eval_nonneg ha0.le
    have e5 := N_cc.eval_nonneg ha0.le
    exact ⟨by linarith only [e2, e3, e4, e5], by linarith only [e1, e3, e4, e5],
      by linarith only [e1, e2, e4, e5], by linarith only [e1, e2, e3, e5],
      by linarith only [e1, e2, e3, e4]⟩
  have hNcc_eval : N_cc.eval a = ((√M1 + 3) * C_cc + 1) * (a + 1) ^ n_cc := by
    simp only [N_cc, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  obtain ⟨_, _, _, _, _, hcc₀⟩ := hcc β hβ_cc
  obtain ⟨hSdotU_c, hSdotV_c, hFaDotU_c, hFaDotV_c⟩ := hsd_c β hβ_sd
  obtain ⟨_, hFa_prep, hFa_quad⟩ := hfa β hβ_fa
  obtain ⟨_, _, hfr_Fa⟩ := hpsi β hβ hβ_psi
  obtain ⟨hpf_ode, hpf_Fsm, _⟩ := hpf_sm ν hνI β hβ_pf
  have hrefFaU_c : Continuous (refFaU ν β) := by
    have hF' : Continuous (profF' ν β) := by
      have h1 : Continuous (deriv (profF ν β)) := hpf_Fsm.continuous_deriv (by simp)
      exact h1.congr fun x => (hpf_ode x).1.deriv
    unfold refFaU; exact (continuous_id.mul hF').neg
  -- Unpack `IsPrepFinite` & `prepFnNorm` for `refFaDot`
  have hFaDot_fin_of : ∀ K : ℝ, 0 ≤ cutPoint K P →
      IsPrepFinite P C.Jsp K (refFaDotU ν β) (refFaDotV ν β) := by
    intro K hK0
    refine ⟨⟨16 * N_fa.eval a * P ^ 2, fun x hx => ?_⟩, ⟨N_fa.eval a * P ^ 2, fun x hx => ?_⟩⟩
    · have h16 : (1 + x) ^ 2 ≤ 16 := by nlinarith only [hx.1, hx.2]
      calc |refFaDotU ν β x| + |refFaDotV ν β x|
          ≤ N_fa.eval a * P ^ 2 * (1 + x) ^ 2 := hFa_quad x hx.1
        _ ≤ N_fa.eval a * P ^ 2 * 16 :=
            mul_le_mul_of_nonneg_left h16 (mul_nonneg (N_fa.eval_nonneg ha0.le) (sq_nonneg P))
        _ = 16 * N_fa.eval a * P ^ 2 := by ring
    · have hx0 : 0 ≤ x := hK0.trans hx
      have hJ2 : (1 + x) ^ (-C.Jsp) * (1 + x) ^ 2 ≤ 1 := by
        rw [← Real.rpow_natCast (1 + x) 2, ← Real.rpow_add (by linarith only [hx0])]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by push_cast; linarith only [C.hJsp])
      have hu_le : |refFaDotU ν β x| ≤ N_fa.eval a * P ^ 2 * (1 + x) ^ 2 := by
        linarith only [hFa_quad x hx0, abs_nonneg (refFaDotV ν β x)]
      calc (1 + x) ^ (-C.Jsp) * |refFaDotU ν β x|
          ≤ (1 + x) ^ (-C.Jsp) * (N_fa.eval a * P ^ 2 * (1 + x) ^ 2) :=
            mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg (by linarith only [hx0]) _)
        _ = N_fa.eval a * P ^ 2 * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ 2) := by ring
        _ ≤ N_fa.eval a * P ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hJ2 (mul_nonneg (N_fa.eval_nonneg ha0.le) (sq_nonneg P))
        _ = N_fa.eval a * P ^ 2 := mul_one _
  have hcut_pos : ∀ K : ℝ, 1 ≤ K → 0 ≤ cutPoint K P := fun K hK1 => by
    unfold cutPoint
    have hlogP1 : 1 ≤ Real.log P := by
      rw [Real.le_log_iff_exp_le hP0]; have := Real.exp_one_lt_d9; linarith only [this, hP8]
    have hc0 : innerC0 ≤ 5 / 4 := by linarith [innerC0_bounds.2]
    have hnum : -P ≤ K * Real.log P - innerC0 := by nlinarith only [hK1, hlogP1, hc0, hP8]
    have hdiv : -1 ≤ (K * Real.log P - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith only [hnum]
    linarith only [hdiv]
  have hKin_ge1 : 1 ≤ C.Kin := by linarith [C.hKin_gt_prof, C.hH]
  have hKout_ge1 : 1 ≤ C.Kout := hKin_ge1.trans C.Kin_le_Kout
  have hFaDot_fin_in : IsPrepFinite P C.Jsp C.Kin (refFaDotU ν β) (refFaDotV ν β) :=
    hFaDot_fin_of C.Kin (hcut_pos C.Kin hKin_ge1)
  have hFaDot_fin_out : IsPrepFinite P C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) :=
    hFaDot_fin_of C.Kout (hcut_pos C.Kout hKout_ge1)
  have hFaDot_prep_out : prepFnNorm a P C.H C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) ≤
      N.eval a * P ^ 2 := by
    have hbdd : BddAbove ((fun x => (1 + x) ^ (-C.Jsp) * |refFaDotU ν β x / P ^ 2|) '' Ici (cutPoint C.Kin P)) := by
      obtain ⟨M₂, hM₂⟩ := hFaDot_fin_in.2
      refine ⟨M₂ / P ^ 2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [abs_div, abs_of_pos (sq_pos_of_pos hP0), mul_div_assoc']
      exact div_le_div_of_nonneg_right (hM₂ x hx) (sq_nonneg P)
    have h1 := prepFnNorm_div_scale_le (a := a) (H := C.H) (c := P ^ 2) (sq_pos_of_pos hP0) hP0.le hFaDot_fin_out
    have h2 := prepFnNorm_mono_cut (a := a) (H := C.H) (J := C.Jsp)
      (gv := fun x => refFaDotV ν β x / P ^ 2) hP1 C.Kin_le_Kout hbdd
    calc prepFnNorm a P C.H C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β)
        ≤ P ^ 2 * prepFnNorm a P C.H C.Jsp C.Kout (fun x => refFaDotU ν β x / P ^ 2)
            (fun x => refFaDotV ν β x / P ^ 2) := h1
      _ ≤ P ^ 2 * prepFnNorm a P C.H C.Jsp C.Kin (fun x => refFaDotU ν β x / P ^ 2)
            (fun x => refFaDotV ν β x / P ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg P)
      _ ≤ P ^ 2 * N_fa.eval a := mul_le_mul_of_nonneg_left hFa_prep (sq_nonneg P)
      _ = N_fa.eval a * P ^ 2 := mul_comm _ _
      _ ≤ N.eval a * P ^ 2 := mul_le_mul_of_nonneg_right hN_ge.2.1 (sq_nonneg P)
  -- Assemble all conjuncts
  dsimp only
  refine ⟨fun i hi => ?_, hSdotU_c.measurable, hSdotV_c.measurable, hFaDotU_c.measurable,
    hFaDotV_c.measurable, hFaDot_fin_out, hFaDot_prep_out,
    fun j hj => (hfr_Fa j hj).trans hN_ge.2.2.2.1⟩
  obtain ⟨_, _, hpd_u, hpd_v, hpd_x2, _⟩ := hpd β hβ hβ_pd i hi
  obtain ⟨hpr_cu, hpr_cv, hpr_prep, hpr_quad, hpr_hot⟩ := hpr β hβ hβ_pr i hi
  obtain ⟨hphi_smU, hphi_smV⟩ := hphi_sm β hβ hβ_sm i
  -- `IsPrepFinite` & `prepFnNorm` for `projPhiDot` at `C.Kout`
  have hpr_fin_out : IsPrepFinite P C.Jsp C.Kout (projPhiDotU Φ.PF β hβ i) (projPhiDotV Φ.PF β hβ i) := by
    refine ⟨⟨16 * N_pr.eval a * √P, fun x hx => ?_⟩,
      ⟨N_pr.eval a * P ^ (-C.H), fun x hx => hpr_hot x ((cutPoint_mono hP1 C.Kin_le_Kout).trans hx)⟩⟩
    have h16 : (1 + x) ^ 2 ≤ 16 := by nlinarith only [hx.1, hx.2]
    calc |projPhiDotU Φ.PF β hβ i x| + |projPhiDotV Φ.PF β hβ i x|
        ≤ N_pr.eval a * √P * (1 + x) ^ 2 := hpr_quad x hx.1
      _ ≤ N_pr.eval a * √P * 16 := mul_le_mul_of_nonneg_left h16 (mul_nonneg (N_pr.eval_nonneg ha0.le) hsP0.le)
      _ = 16 * N_pr.eval a * √P := by ring
  have hpr_prep_out : prepFnNorm a P C.H C.Jsp C.Kout
      (projPhiDotU Φ.PF β hβ i) (projPhiDotV Φ.PF β hβ i) ≤ N.eval a * √P := by
    have hbdd : BddAbove ((fun x => (1 + x) ^ (-C.Jsp) * |projPhiDotU Φ.PF β hβ i x / √P|) '' Ici (cutPoint C.Kin P)) := by
      refine ⟨N_pr.eval a * P ^ (-C.H) / √P, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [abs_div, abs_of_pos hsP0, mul_div_assoc']
      exact div_le_div_of_nonneg_right (hpr_hot x hx) hsP0.le
    have h1 := prepFnNorm_div_scale_le (a := a) (H := C.H) (c := √P) hsP0 hP0.le hpr_fin_out
    have h2 := prepFnNorm_mono_cut (a := a) (H := C.H) (J := C.Jsp)
      (gv := fun x => projPhiDotV Φ.PF β hβ i x / √P) hP1 C.Kin_le_Kout hbdd
    calc prepFnNorm a P C.H C.Jsp C.Kout (projPhiDotU Φ.PF β hβ i) (projPhiDotV Φ.PF β hβ i)
        ≤ √P * prepFnNorm a P C.H C.Jsp C.Kout (fun x => projPhiDotU Φ.PF β hβ i x / √P)
            (fun x => projPhiDotV Φ.PF β hβ i x / √P) := h1
      _ ≤ √P * prepFnNorm a P C.H C.Jsp C.Kin (fun x => projPhiDotU Φ.PF β hβ i x / √P)
            (fun x => projPhiDotV Φ.PF β hβ i x / √P) := mul_le_mul_of_nonneg_left h2 hsP0.le
      _ ≤ √P * N_pr.eval a := mul_le_mul_of_nonneg_left hpr_prep hsP0.le
      _ = N_pr.eval a * √P := mul_comm _ _
      _ ≤ N.eval a * √P := mul_le_mul_of_nonneg_right hN_ge.1 hsP0.le
  -- `CentralCore` bounds on `S.phiU/V i` and `S.chiU i` at `K = C.Kout`
  have hcases : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
  have hnorm_or : (S.eig i = Φ.lam .weak β ∧ ‖(S.phi i : H2Space a)‖ = 1) ∨
      (S.eig i = Φ.lam .amp β ∧ ouRep D.ha (S.phi i : H2Space a).1 0 = 1) := by
    rcases hcases with rfl | rfl
    · left; exact ⟨Φ.isNamed.eig_eq β hβ .weak, S.hnorm_weak⟩
    · right; exact ⟨Φ.isNamed.eig_eq β hβ .amp, Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1⟩
  have hcb := (hcc₀ D (S.eig i) (S.phi i) (S.hphi_eig i) hnorm_or _ rfl).2.2.2
  have hchi_re : ∀ x ≥ (0 : ℝ),
      |S.chiU i x| = ‖ouRep D.ha (S.phi i : H2Space a).1 x -
        R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) * (refFaU ν β x : ℂ)‖ := by
    intro x hx
    have h1 : ouRep D.ha (S.phi i : H2Space a).1 x = (S.phiU i x : ℂ) := (ouRep_phi S i hx).1
    have h2 : R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) = (S.pinCoeff i : ℂ) :=
      Complex.ext rfl (by simp [pinX_im_zero_of_real D.ha fun t ht => (S.hphi_real i t ht).2])
    rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rfl
  let T := C_cc * a ^ n_cc
  have hT_pos : 0 < T := mul_pos (by linarith only [hCcc1]) (pow_pos ha0 n_cc)
  have hT_le : T ≤ C_cc * (a + 1) ^ n_cc :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only [ha1]) n_cc) (by linarith only [hCcc1])
  have hchi_c : Continuous (S.chiU i) := by
    unfold FiveModeData.chiU; exact hphi_smU.continuous.sub (continuous_const.mul hrefFaU_c)
  have hchi_val : ∀ x ≥ (0 : ℝ), |S.chiU i x| ≤ T * (1 + x) ^ (1 / 2 : ℝ) := fun x hx => by
    rw [hchi_re x hx]; exact (hcb.chiV x hx).1
  have hchi_hot : ∀ x ≥ cutPoint C.Kout P, (1 + x) ^ (-C.Jsp) * |S.chiU i x| ≤ T * P ^ (-C.H) := by
    intro x hx
    have hx0 : 0 ≤ x := (hcut_pos C.Kout hKout_ge1).trans hx
    have h1 : |S.chiU i x| ≤ T * P ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ) := by
      rw [hchi_re x hx0]; exact (hcb.hot x hx).1.1
    have hJ : (1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add (by linarith only [hx0])]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by linarith only [C.hJsp])
    have hP_dec : P ^ (-(H + 2)) ≤ P ^ (-C.H) := by
      rw [hCH]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    calc (1 + x) ^ (-C.Jsp) * |S.chiU i x|
        ≤ (1 + x) ^ (-C.Jsp) * (T * P ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith only [hx0]) _)
      _ = T * P ^ (-(H + 2)) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ T * P ^ (-C.H) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP_dec hT_pos.le) hJ (by positivity) (by positivity)
      _ = T * P ^ (-C.H) := mul_one _
  have hchi_03 : ∀ x ∈ Icc (0 : ℝ) 3, |S.chiU i x| + |(0 : ℝ)| ≤ 2 * T := fun x hx => by
    rw [abs_zero, add_zero]
    have hsq : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    exact (hchi_val x hx.1).trans (mul_le_mul_of_nonneg_left hsq hT_pos.le) |>.trans_eq (by ring)
  have hchi_fin : IsPrepFinite P C.Jsp C.Kout (S.chiU i) (fun _ => 0) :=
    ⟨⟨2 * T, hchi_03⟩, ⟨T * P ^ (-C.H), hchi_hot⟩⟩
  have hchi_x2 : x2Norm a (S.chiU i) (fun _ => 0) ≤ √M1 * T := by
    have hdom : ∀ x ∈ Ioi (0 : ℝ), (S.chiU i x ^ 2 + (0 : ℝ) ^ 2) * gw a x ≤
        T ^ 2 * ((1 + x) ^ (1 : ℕ) * gw 1 x) := by
      intro x hx
      have hx0 : 0 < x := hx
      have hsq : S.chiU i x ^ 2 ≤ T ^ 2 * (1 + x) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hchi_val x hx0.le) 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast ((1 + x) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by linarith only [hx0])] at h1
        norm_num at h1; exact h1
      have hgw : gw a x ≤ gw 1 x := by
        unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha1, sq_nonneg x])
      rw [zero_pow two_ne_zero, add_zero, pow_one]
      calc S.chiU i x ^ 2 * gw a x ≤ (T ^ 2 * (1 + x)) * gw 1 x :=
            mul_le_mul hsq hgw (gw_pos a x).le (by positivity)
        _ = T ^ 2 * ((1 + x) * gw 1 x) := by ring
    have hint : IntegrableOn (fun x => (S.chiU i x ^ 2 + (0 : ℝ) ^ 2) * gw a x) (Ioi 0) := by
      refine (hI1.const_mul (T ^ 2)).mono'
        (((hchi_c.pow 2).add continuous_const).mul (continuous_gw a)).aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]
      exact hdom x hx
    have hle := setIntegral_mono_on hint (hI1.const_mul (T ^ 2)) measurableSet_Ioi hdom
    rw [integral_const_mul] at hle
    unfold x2Norm
    calc √(∫ x in Ioi (0 : ℝ), (S.chiU i x ^ 2 + 0 ^ 2) * gw a x)
        ≤ √(T ^ 2 * M1) := Real.sqrt_le_sqrt hle
      _ = √M1 * T := by rw [Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT_pos.le, mul_comm]
  have hchi_prep : prepFnNorm a P C.H C.Jsp C.Kout (S.chiU i) (fun _ => 0) ≤ N.eval a * √P := by
    have h1 := prepNorm_le (H := C.H) hP0.le hchi_x2 hchi_03 hchi_hot
    have hcan : P ^ C.H * P ^ (-C.H) = 1 := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
    have h3 : P ^ C.H * (T * P ^ (-C.H)) = T := by
      rw [show P ^ C.H * (T * P ^ (-C.H)) = (P ^ C.H * P ^ (-C.H)) * T by ring, hcan, one_mul]
    rw [h3] at h1
    have h2T : 2 * T ≤ 2 * T * √P := le_mul_of_one_le_right (by positivity) hsP1
    have h1T : T ≤ T * √P := le_mul_of_one_le_right hT_pos.le hsP1
    have hcomb : √P * (√M1 * T) + 2 * T + T ≤ N_cc.eval a * √P := by
      rw [hNcc_eval]
      have h4 : √P * (√M1 * T) + 2 * T + T ≤ ((√M1 + 3) * T) * √P := by linarith only [h2T, h1T]
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ hsP0.le)
      calc (√M1 + 3) * T ≤ (√M1 + 3) * (C_cc * (a + 1) ^ n_cc) :=
            mul_le_mul_of_nonneg_left hT_le (by positivity)
        _ = (√M1 + 3) * C_cc * (a + 1) ^ n_cc := by ring
        _ ≤ ((√M1 + 3) * C_cc + 1) * (a + 1) ^ n_cc :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (h1.trans hcomb).trans (mul_le_mul_of_nonneg_right hN_ge.2.2.2.2 hsP0.le)
  have hphi_quad : ∀ x ≥ (0 : ℝ), |S.phiU i x| + |S.phiV i x| ≤ N.eval a * P * (1 + x) ^ 2 := by
    intro x hx
    obtain ⟨hu, hv⟩ := hcb.val x hx
    have h12 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 2 := by
      calc (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num)
        _ = (1 + x) ^ 2 := Real.rpow_two (1 + x)
    have h2T_le : 2 * T ≤ N_cc.eval a := by
      rw [hNcc_eval]
      have h3 : (2 : ℝ) ≤ √M1 + 3 := by linarith only [Real.sqrt_nonneg M1]
      calc 2 * T ≤ (√M1 + 3) * (C_cc * (a + 1) ^ n_cc) :=
            mul_le_mul h3 hT_le hT_pos.le (by positivity)
        _ = (√M1 + 3) * C_cc * (a + 1) ^ n_cc := by ring
        _ ≤ ((√M1 + 3) * C_cc + 1) * (a + 1) ^ n_cc :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hu' : |S.phiU i x| ≤ T * (1 + x) ^ 2 := by
      rw [phiU_of_nonneg S i hx]
      exact (Complex.abs_re_le_norm _).trans (hu.trans (mul_le_mul_of_nonneg_left h12 hT_pos.le))
    have hv' : |S.phiV i x| ≤ T * (1 + x) ^ 2 := by
      rw [phiV_of_nonneg S i hx]
      exact (Complex.abs_re_le_norm _).trans (hv.trans (mul_le_mul_of_nonneg_left h12 hT_pos.le))
    calc |S.phiU i x| + |S.phiV i x|
        ≤ 2 * T * (1 + x) ^ 2 := by linarith only [hu', hv']
      _ ≤ N.eval a * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right (h2T_le.trans hN_ge.2.2.2.2) (sq_nonneg _)
      _ ≤ N.eval a * P * (1 + x) ^ 2 := by
          have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (N.eval_nonneg ha0.le) hP1) (sq_nonneg (1 + x))
          linarith only [this]
  exact ⟨hpd_u, hpd_v, hpr_cu.measurable, hpr_cv.measurable, hpr_fin_out, hpr_prep_out,
    hpd_x2.trans hN_ge.2.2.1, hchi_c.measurable, hchi_fin, hchi_prep,
    (measurable_id.mul (measurable_deriv _)).neg, (measurable_id.mul (measurable_deriv _)).neg,
    hphi_smU, hphi_smV, hphi_quad⟩

end ThermoBlowup.Dyn.Final.S
