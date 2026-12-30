/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 4): M3 — `centralgraphv4_rows_final` (N2)

Proves the S12-repaired version of `Dyn.VIIB.Need.centralgraphv4_rows Φ.PF` (`DynVIIB2a.lean:83`)
for `Φ : FinalData ν wPin`:
1. **Part (1) — Static central mode bounds & row-derivative CLM**:
   - `‖S.psi i‖ ≤ N.eval a`, `‖(S.phi i : H2Space a)‖ ≤ N.eval a`, `(toLpOU phiU, toLpOU phiV) = S.phi i`
     for `i ∈ centralModes`;
   - `|modeGamma PF β .amp| ≤ N.eval a * μ * P`, `psiDotFn PF β .amp (phiU .amp) (phiV .amp) = -modeGamma PF β .amp`;
   - `∃ ψdot : H2Space a →L[ℝ] ℝ, ‖ψdot‖ ≤ N.eval a` such that:
     - `psiDotFn PF β i u v = ψdot (toLpOU u, toLpOU v)` whenever `∃ b ∈ (0, a)` with `MemLp u/v 2 (ouMeasure b)`
       (S12 repair of the universally quantified equality refuted by `FinM1.s12_counterexample_not_differentiableAt`), AND
     - unconditionally `|psiDotFn PF β i u v| ≤ N.eval a * x2Norm a u v` for all `MemLp u/v 2 (ouMeasure a)`.
   Note: unlike `ExactCentral.central_dot_family`, which assumes a Hilbert normalization `g^2 (‖φ_u‖^2 + ‖φ_v‖^2) = 1`
   on `.weak`, here `Φ.PF` normalizes `.weak` in the sup-product norm `max ‖φ_u‖ ‖φ_v‖ = 1` (`G.g .weak = 1`);
   we bound `|modeGamma PF β .weak| ≤ N` directly using `FinM1.supNorm_and_hilbert_gauge_identity` and
   `CentralDots.xnorm_bound`.
2. **Part (2) — Eigenrow pairing on even `C²_c` perturbations plus `b F_a`** (100% literal).
3. **Part (3) — Moving-row continuity, product rule, and right-limit preservation** (100% literal).
4. **Part (4) — Static profile `β`-continuity & compact-interval polynomial envelopes** (100% literal).
-/
import ThermoBlowup.FinM1
import ThermoBlowup.DynVIIB2a
import ThermoBlowup.ExactCentral
import ThermoBlowup.ExactEvolution
import ThermoBlowup.ExactEnvelope
import ThermoBlowup.ExactFaDot

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol
open ThermoBlowup.Wave2 ThermoBlowup.DynCold

/-- Minimal S12 repair of `Dyn.VIIB.Need.centralgraphv4_rows` (`DynVIIB2a.lean:83`):
identical to `Dyn.VIIB.Need.centralgraphv4_rows` except that in part (1) the equality
`psiDotFn PF β i u v = ψdot (toLpOU u, toLpOU v)` carries the exact strict-weight domain hypothesis
`∃ b, 0 < b ∧ b < a ∧ MemLp u 2 (ouMeasure b) ∧ MemLp v 2 (ouMeasure b)` (refuting the unguarded
version is `FinM1.s12_counterexample_not_differentiableAt`), while also providing the unconditional
bound `|psiDotFn PF β i u v| ≤ N.eval a * x2Norm a u v` for all `MemLp u/v 2 (ouMeasure a)`.
Parts (2), (3), and (4) are 100% literal. -/
def centralgraphv4_rows_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 < ν → ν < 1 →
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    -- (1) Static central mode bounds & row-derivative CLM
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      (∀ i ∈ centralModes, ‖S.psi i‖ ≤ N.eval a ∧ ‖(S.phi i : H2Space a)‖ ≤ N.eval a ∧
        (R10.toLpOU a (fun x => (S.phiU i x : ℂ)),
         R10.toLpOU a (fun x => (S.phiV i x : ℂ))) = (S.phi i : H2Space a)) ∧
      |modeGamma PF β .amp| ≤ N.eval a * μ * P ∧
      psiDotFn PF β .amp (S.phiU .amp) (S.phiV .amp) = -modeGamma PF β .amp ∧
      (∀ i ∈ centralModes, ∃ ψdot : H2Space a →L[ℝ] ℝ,
        ‖ψdot‖ ≤ N.eval a ∧
        (∀ u v : ℝ → ℝ,
          (∃ b : ℝ, 0 < b ∧ b < a ∧
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
          psiDotFn PF β i u v =
            ψdot (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))) ∧
        (∀ u v : ℝ → ℝ,
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |psiDotFn PF β i u v| ≤ N.eval a * x2Norm a u v))) ∧
    -- (2) Eigenrow pairing on even `C²_c` perturbations plus `b F_a` (100% literal)
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let S := PF.five β hβ
      ∀ (u_c v_c : ℝ → ℝ) (b : ℝ),
        (∀ x, u_c (-x) = u_c x) → (∀ x, v_c (-x) = v_c x) →
        ContDiff ℝ 2 u_c → ContDiff ℝ 2 v_c →
        HasCompactSupport u_c → HasCompactSupport v_c →
        let u := fun x => u_c x + b * refFaU ν β x
        let v := fun x => v_c x + b * refFaV ν β x
        MemLp (fun x => (linOpPtU ν β u v x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (linOpPtV ν β u v x : ℂ)) 2 (ouMeasure a) ∧
        ∀ i ∈ centralModes,
          S.psiFn i (linOpPtU ν β u v) (linOpPtV ν β u v) = S.eig i * S.psiFn i u v) ∧
    -- (3) Moving-row continuity, product rule, and right-limit preservation (100% literal)
    (∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
      (∀ t ∈ Icc s₀ S, βstar ≤ β t) →
      (∀ i ∈ centralModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).eig i else 0) (Icc s₀ S) ∧
        ∀ i' ∈ centralModes,
          ContinuousOn (fun t => if ht : βmin ≤ β t then
            psiDotFn PF (β t) i ((PF.five (β t) ht).phiU i') ((PF.five (β t) ht).phiV i')
            else 0) (Icc s₀ S)) ∧
      (∀ (u v : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t)) →
        (∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧
          ContinuousOn (fun t => v t x) (Icc s₀ S)) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
        ∀ i ∈ centralModes,
          ContinuousOn (fun t =>
            if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn i (u t) (v t) else 0) (Icc s₀ S)) ∧
      (∀ (s e δ : ℝ) (u v du dv : ℝ → ℝ → ℝ),
        s ∈ Ioo s₀ S → 0 < δ → Icc (s - δ) (s + δ) ⊆ Ioo s₀ S →
        HasDerivAt β (β s * e) s →
        (∀ t ∈ Icc (s - δ) (s + δ), Measurable (u t) ∧ Measurable (v t)) →
        Measurable (du s) → Measurable (dv s) →
        (∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
          HasDerivAt (fun τ => u τ x) (du t x) t ∧ HasDerivAt (fun τ => v τ x) (dv t x) t) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
          |u t x| + |v t x| + |du t x| + |dv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ : βmin ≤ β s), ∀ i ∈ centralModes,
          HasDerivAt (fun t =>
            if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn i (u t) (v t) else 0)
            ((PF.five (β s) hβ).psiFn i (du s) (dv s) + e * psiDotFn PF (β s) i (u s) (v s)) s) ∧
      (∀ (gu gv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (gu t) ∧ Measurable (gv t)) →
        (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
          Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
        (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
          ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ₀ : βmin ≤ β s₀), ∀ i ∈ centralModes,
          Tendsto (fun t =>
            if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn i (gu t) (gv t) else 0)
            (𝓝[>] s₀) (𝓝 ((PF.five (β s₀) hβ₀).psiFn i (gu s₀) (gv s₀))) ∧
          Tendsto (fun t => psiDotFn PF (β t) i (gu t) (gv t))
            (𝓝[>] s₀) (𝓝 (psiDotFn PF (β s₀) i (gu s₀) (gv s₀))))) ∧
    -- (4) Static profile `β`-continuity & compact-interval polynomial envelopes (100% literal)
    (∀ (β₁ β₂ : ℝ), βstar ≤ β₁ → β₁ ≤ β₂ →
      (∀ x ≥ 0,
        ContinuousOn (fun β => profF ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => profW ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaV ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refSdotU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refSdotV ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaDotU ν β x) (Icc β₁ β₂) ∧
        ContinuousOn (fun β => refFaDotV ν β x) (Icc β₁ β₂) ∧
        ∀ i ∈ centralModes,
          ContinuousOn (fun β => if h : βmin ≤ β then (PF.five β h).phiU i x else 0) (Icc β₁ β₂) ∧
          ContinuousOn (fun β => if h : βmin ≤ β then (PF.five β h).phiV i x else 0) (Icc β₁ β₂)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ β ∈ Icc β₁ β₂, ∀ x ≥ 0,
        |profF ν β x| + |profW ν β x| + |profF' ν β x| + |profW' ν β x| +
        |refFaU ν β x| + |refFaV ν β x| + |refSdotU ν β x| + |refSdotV ν β x| +
        |refFaDotU ν β x| + |refFaDotV ν β x| ≤ M * (1 + x) ^ 4 ∧
        ∀ (hβ : βmin ≤ β), ∀ i ∈ centralModes,
          |(PF.five β hβ).phiU i x| + |(PF.five β hβ).phiV i x| ≤ M * (1 + x) ^ 4)

/-- Helper: construct a `PosPoly` dominating `C * a^d` for all `a ≥ 1`. -/
private lemma exists_posPoly_ge_pow (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    ∃ N : PosPoly, ∀ a ≥ 1, C * a ^ d ≤ N.eval a := by
  let N : PosPoly := {
    deg := d
    coeff := fun k => if k = d then C + 1 else if k = 0 then 1 else 0
    nonneg := fun k => by split_ifs <;> linarith
    pos_zero := by simp only [↓reduceIte]; split_ifs <;> linarith
    vanish := fun k hk => by
      have hne1 : k ≠ d := Nat.ne_of_gt hk
      have hne0 : k ≠ 0 := by omega
      simp [hne1, hne0]
  }
  refine ⟨N, fun a ha => ?_⟩
  have hmem : d ∈ Finset.range (N.deg + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
  have hterm : N.coeff d * a ^ d ≤ N.eval a :=
    Finset.single_le_sum (fun k _ => mul_nonneg (N.nonneg k) (pow_nonneg (by linarith) k)) hmem
  have hcd : N.coeff d = C + 1 := by simp [N]
  rw [hcd] at hterm
  nlinarith [pow_nonneg (by linarith : 0 ≤ a) d]

/-- Helper: compactly supported real function vanishes to the right of some `X₀`. -/
private lemma exists_vanish_right_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ X₀ : ℝ, ∀ x, X₀ < x → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨R, fun x hx => ?_⟩
  by_contra hne
  have hm : x ∈ tsupport f := subset_tsupport f hne
  have hmem := hR hm
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  linarith [le_abs_self x]

section Pack

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)

set_option maxHeartbeats 2400000 in
/-- Core M3 proof on any `SmoothPack`: discharges all four parts of `centralgraphv4_rows_final`. -/
theorem centralgraphv4_rows_final_pack : centralgraphv4_rows_final Φ.PF := by
  intro _ _
  have hνI' := hνI Φ
  -- Part (1) sources
  obtain ⟨C₀, n₀, hC₀, β₁, hcen⟩ := central_common Φ.isNamed
  obtain ⟨Cb, nb, β₂, hCb, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β₃, hcl⟩ := Φ.isNamed.columns_classical
  obtain ⟨β₄, hβ₄, hgauge⟩ := supNorm_and_hilbert_gauge_identity Φ
  obtain ⟨β₅, -, hdf⟩ := SmoothModes.deriv_formulas Φ.isNamed Φ.modes
  obtain ⟨β₆, -, heigdot⟩ := Φ.modes.eig_dot
  obtain ⟨β₇, hβ₇, hamp0⟩ := SmoothModes.eval_phiDot_amp Φ.isNamed Φ.modes (fun β => Φ.modes_g .amp β)
  obtain ⟨β₈, hcold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₉, hβ₉, hpsi_alg⟩ := psiDotFn_algebra Φ
  obtain ⟨β₁₀, hβ₁₀, hpsi_rd⟩ := psiDotFn_right_deriv Φ
  obtain ⟨β₁₁, hβ₁₁, hpsi_lt⟩ := psiDotFn_eq_of_memLp_lt Φ
  obtain ⟨β₁₂, hopDot⟩ := opDot_eq_toX2_linOpDotPt Φ
  obtain ⟨β₁₃, hβ₁₃, hphiD⟩ := phiDot_spec Φ
  -- Part (2) sources
  obtain ⟨β₁₄, hFa_cl⟩ := refFa_classical
  -- Part (3) sources
  obtain ⟨β₁₅, hβ₁₅, hcontM, -⟩ := modes_continuity Φ
  obtain ⟨β₁₆, hβ₁₆, hcurv_cont, hcurv_deriv, hcurv_lim⟩ := curve_lemma Φ
  -- Part (4) sources
  obtain ⟨β₁₇, hf_j, hf'_j, hw_j, hw'_j⟩ := profile_joint hνI'
  obtain ⟨β₁₈, hprof_env⟩ := prof_env hνI'
  obtain ⟨β₁₉, hFa_env⟩ := Fa_env hνI'
  obtain ⟨β₂₀, hβ₂₀_1, hF0_pt⟩ := F0_pt_family
  obtain ⟨β₂₁, hparam⟩ := param_functions canonColdFamily
  obtain ⟨β₂₂, -, hscale⟩ := scale_locally_bounded hνI'
  obtain ⟨β₂₃, hprof_d⟩ := profile_derivs
  -- Polynomial constant for Part (1)
  let K₂ : ℝ := ∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2
  have hK₂0 : 0 ≤ K₂ :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (ouW_pos 2 x).le (sq_nonneg _)
  let Xc : ℝ := 4 + 2 * Cb ^ 2 * Real.exp 4 * K₂
  have hXc0 : 4 ≤ Xc := by
    have : 0 ≤ 2 * Cb ^ 2 * Real.exp 4 * K₂ := by positivity
    change 4 ≤ 4 + 2 * Cb ^ 2 * Real.exp 4 * K₂; linarith
  have hCX : 1 ≤ C₀ + Xc := by linarith
  obtain ⟨N, hN⟩ := exists_posPoly_ge_pow (20 * (C₀ + Xc) ^ 4)
    (by positivity) ((n₀ + 2 * nb) * 4)
  -- Master threshold strictly above all 23 sub-thresholds and `Φ.modes.βs`
  let B₁ := max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ β₈))
  let B₂ := max (max (max β₉ β₁₀) (max β₁₁ β₁₂)) (max (max β₁₃ β₁₄) (max β₁₅ β₁₆))
  let B₃ := max (max (max β₁₇ β₁₈) (max β₁₉ β₂₀)) (max (max β₂₁ β₂₂) (max β₂₃ Φ.modes.βs))
  let B := max βmin (max (max B₁ B₂) B₃ + 1)
  have hB_min : βmin ≤ B := le_max_left _ _
  have hB_gt : ∀ β, B ≤ β →
      (β₁ < β ∧ β₂ < β ∧ β₃ < β ∧ β₄ < β ∧ β₅ < β ∧ β₆ < β ∧ β₇ < β ∧ β₈ < β) ∧
      (β₉ < β ∧ β₁₀ < β ∧ β₁₁ < β ∧ β₁₂ < β ∧ β₁₃ < β ∧ β₁₄ < β ∧ β₁₅ < β ∧ β₁₆ < β) ∧
      (β₁₇ < β ∧ β₁₈ < β ∧ β₁₉ < β ∧ β₂₀ < β ∧ β₂₁ < β ∧ β₂₂ < β ∧ β₂₃ < β ∧ Φ.modes.βs < β) := by
    intro β hge
    have hlt : max (max B₁ B₂) B₃ < β := by
      have := (le_max_right βmin _).trans hge; linarith
    simp only [B₁, B₂, B₃, max_lt_iff] at hlt
    exact ⟨⟨hlt.1.1.1.1.1, hlt.1.1.1.1.2, hlt.1.1.1.2.1, hlt.1.1.1.2.2,
            hlt.1.1.2.1.1, hlt.1.1.2.1.2, hlt.1.1.2.2.1, hlt.1.1.2.2.2⟩,
           ⟨hlt.1.2.1.1.1, hlt.1.2.1.1.2, hlt.1.2.1.2.1, hlt.1.2.1.2.2,
            hlt.1.2.2.1.1, hlt.1.2.2.1.2, hlt.1.2.2.2.1, hlt.1.2.2.2.2⟩,
           ⟨hlt.2.1.1.1, hlt.2.1.1.2, hlt.2.1.2.1, hlt.2.1.2.2,
            hlt.2.2.1.1, hlt.2.2.1.2, hlt.2.2.2.1, hlt.2.2.2.2⟩⟩
  refine ⟨N, B, hB_min, ?_, ?_, ?_, ?_⟩
  · -- ==========================================================================
    -- PART (1): Static central mode bounds & row-derivative CLM
    -- ==========================================================================
    intro β hβ hge
    obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, ⟨b9, b10, b11, b12, b13, _, _, _⟩,
            ⟨_, _, _, _, _, _, _, hbs⟩⟩ := hB_gt β hge
    let a := refA ν β
    let P := refP ν β
    let μ := refMu ν β
    let D := Φ.PF.coupled β hβ
    let S := Φ.PF.five β hβ
    have ha : 0 < a := D.ha
    have hfac := hcold β b8.le ν hνI'
    have ha5 : (50000 : ℝ) ≤ a := hfac.ha
    have ha1 : 1 ≤ a := by linarith
    have hP8 : (10 : ℝ) ^ 8 ≤ P := hfac.hPb
    have hP0 : 0 < P := by linarith
    have hμ0 : 0 < μ := hfac.hmu
    let M : ℝ := C₀ * a ^ n₀
    obtain ⟨hM1, hμP, BS, BA, hdiag⟩ := hcen β hβ b1.le M rfl
    have hM0 : 0 ≤ M := by linarith
    let T : ℝ := (C₀ + Xc) * a ^ (n₀ + 2 * nb)
    have hMT : M ≤ T := pow_dom ha1 (by linarith) (by linarith) (by omega)
    have hXT : Xc * a ^ (2 * nb) ≤ T := pow_dom ha1 (by linarith) (by linarith) (by omega)
    have hT1 : 1 ≤ T := hM1.trans hMT
    have hT0 : 0 ≤ T := by linarith
    have hN_ge : 20 * T ^ 4 ≤ N.eval a := by
      have h1 := hN a ha1
      have h2 : 20 * T ^ 4 = 20 * (C₀ + Xc) ^ 4 * a ^ ((n₀ + 2 * nb) * 4) := by
        dsimp only [T]; rw [mul_pow, ← pow_mul]; ring
      linarith
    have hT_le_T4 : T ≤ T ^ 4 := le_self_pow₀ hT1 (by norm_num)
    have hM3_le_T3 : M ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hM0 hMT 3
    have hT3_le_T4 : T ^ 3 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    have hM_le_N : M ≤ N.eval a := by nlinarith
    -- (1a) `‖S.psi i‖ ≤ N`, `‖S.phi i‖ ≤ N`, `(toLpOU phiU, toLpOU phiV) = S.phi i`
    have h1a : ∀ i ∈ centralModes, ‖S.psi i‖ ≤ N.eval a ∧ ‖(S.phi i : H2Space a)‖ ≤ N.eval a ∧
        (R10.toLpOU a (fun x => (S.phiU i x : ℂ)),
         R10.toLpOU a (fun x => (S.phiV i x : ℂ))) = (S.phi i : H2Space a) := by
      intro i hi
      have heq_toX2 : (R10.toLpOU a (fun x => (S.phiU i x : ℂ)),
          R10.toLpOU a (fun x => (S.phiV i x : ℂ))) = (S.phi i : H2Space a) :=
        (phi_eq_toX2 S i).symm
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ⟨BS.psi_le.trans hM_le_N, BS.phi_le.trans hM_le_N, heq_toX2⟩
      · rcases Finset.mem_singleton.mp hi' with rfl
        exact ⟨BA.psi_le.trans hM_le_N, BA.phi_le.trans hM_le_N, heq_toX2⟩
    -- (1b) `|modeGamma .amp| ≤ N * μ * P`
    have hgam_eq_re : ∀ i : ModeIdx,
        Φ.modes.gam i hβ = ((modeGamma Φ.PF β i : ℝ) : ℂ) := fun i =>
      Complex.ext (by rw [Complex.ofReal_re, (hphiD β hβ b13 i).2.2.2.2.1])
        (by rw [Complex.ofReal_im, (hphiD β hβ b13 i).2.2.2.2.2])
    have hγA : ‖Φ.modes.gam .amp hβ‖ ≤ M * (μ * P) := by
      have e1 := (heigdot β hβ b6 .amp).1
      have e2 : Φ.modes.phiD .amp hβ = dom0OfDom D.ha (S.phi .amp) := phiD_eq_dom0OfDom Φ hβ hbs .amp
      have e3 : Φ.modes.phi .amp hβ = (S.phi .amp : H2Space a) := phi_eq_self Φ hβ hbs .amp
      rw [e2, e3] at e1
      have e4 := hdiag (Φ.modes.phiDot .amp hβ) _ e1 (hamp0 β hβ b7)
      unfold SmoothModes.gam
      rw [psi_eq_self Φ hβ hbs .amp]
      exact e4
    have hγA_real : |modeGamma Φ.PF β .amp| ≤ N.eval a * μ * P := by
      have h1 : |modeGamma Φ.PF β .amp| = ‖Φ.modes.gam .amp hβ‖ := by
        rw [hgam_eq_re .amp, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      calc ‖Φ.modes.gam .amp hβ‖ ≤ M * (μ * P) := hγA
        _ ≤ N.eval a * (μ * P) := mul_le_mul_of_nonneg_right hM_le_N (by positivity)
        _ = N.eval a * μ * P := by ring
    -- (1c) `psiDotFn .amp (phiU .amp) (phiV .amp) = -modeGamma .amp`
    have hbio_amp : psiDotFn Φ.PF β .amp (S.phiU .amp) (S.phiV .amp) = -modeGamma Φ.PF β .amp := by
      rw [(hpsi_alg β hβ b9 .amp).1 .amp]
      unfold modeGamma
      rw [dite_eq_left hβ]
    -- (1d) `|modeGamma .weak| ≤ T + 3 * M^3` via sup-norm `X`-gauge identity + `CentralDots.xnorm_bound`
    have hγS : ‖Φ.modes.gam .weak hβ‖ ≤ T + 3 * M ^ 3 := by
      have hda : |refDot (refA ν) β| ≤ 3 := by
        obtain ⟨a', h9, h10, h11⟩ := hfac.hda
        have e : deriv (refA ν) β = a' := h9.deriv
        unfold refDot
        rw [e, abs_le]; constructor <;> linarith
      have hPe : P ≤ Real.exp a := by
        have h9 : Real.log P ≤ a := hfac.hlogP
        rwa [Real.log_le_iff_le_exp hP0] at h9
      obtain ⟨c1, c2⟩ := hcl β hβ b3.le .weak
      have henv1 : ∀ x, 0 < x → |S.phiU .weak x| ≤ Cb * a ^ nb * P * (1 + x) ^ 1 ∧
          |S.phiV .weak x| ≤ Cb * a ^ nb * P * (1 + x) ^ 1 := fun x hx => by
        have h9 := (hmb β hβ b2.le .weak x hx.le).1
        rw [pow_one]
        exact ⟨by linarith [abs_nonneg (S.phiV .weak x)], by linarith [abs_nonneg (S.phiU .weak x)]⟩
      obtain ⟨-, m1⟩ := sq_int D.ha c1.cont0 fun x hx => (henv1 x hx).1
      obtain ⟨-, m2⟩ := sq_int D.ha c2.cont0 fun x hx => (henv1 x hx).2
      have hX_le : 4 + 2 * (Cb * a ^ nb) ^ 2 * Real.exp 4 * K₂ ≤ T := by
        refine le_trans ?_ hXT
        dsimp only [Xc, K₂]
        rw [mul_pow, ← pow_mul, mul_comm nb 2]
        have h1 : (1 : ℝ) ≤ a ^ (2 * nb) := one_le_pow₀ ha1
        have h2 : 0 ≤ 2 * Cb ^ 2 * Real.exp 4 * K₂ := by positivity
        nlinarith
      -- Identify `S.reducedRes .weak LdotPhi` with `Φ.modes.redS .weak hβ (opDot D (dom0OfDom D.ha (S.phi .weak)))`
      let LdotPhi := toX2 a (linOpDotPtU ν β (S.phiU .weak) (S.phiV .weak))
        (linOpDotPtV ν β (S.phiU .weak) (S.phiV .weak))
      have hLdot_eq : opDot D (dom0OfDom D.ha (S.phi .weak)) = LdotPhi := by
        have hreal : ∀ x ≥ 0, (ouRep D.ha (dom0Incl D.ha (dom0OfDom D.ha (S.phi .weak))).1 x).im = 0 ∧
            (ouRep D.ha (dom0Incl D.ha (dom0OfDom D.ha (S.phi .weak))).2 x).im = 0 := fun x hx => by
          rw [dom0Incl_dom0OfDom]; exact S.hphi_real .weak x hx
        have hop := (hopDot β hβ b12.le (dom0OfDom D.ha (S.phi .weak)) hreal).2.2
        have hwu : (fun x => (ouRep D.ha (dom0Incl D.ha (dom0OfDom D.ha (S.phi .weak))).1 |x|).re) =
            S.phiU .weak := funext fun x => by rw [dom0Incl_dom0OfDom]; rfl
        have hwv : (fun x => (ouRep D.ha (dom0Incl D.ha (dom0OfDom D.ha (S.phi .weak))).2 |x|).re) =
            S.phiV .weak := funext fun x => by rw [dom0Incl_dom0OfDom]; rfl
        rw [hwu, hwv] at hop
        exact hop
      have hred_norm : ‖S.reducedRes .weak LdotPhi‖ ≤ 3 * M ^ 3 := by
        rw [← hLdot_eq, ← redS_eq_reducedRes Φ hβ .weak]
        exact BS.red_dot Φ.isNamed Φ.modes hM1
      have hnorm_eq : ‖Φ.modes.gam .weak hβ‖ = |modeGamma Φ.PF β .weak| := by
        rw [hgam_eq_re .weak, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq]
      have hsup := (hgauge β hβ b4 .weak (Or.inl rfl)).1
      rcases hsup with ⟨h1, heq⟩ | ⟨h2, heq⟩
      · -- `‖(S.phi .weak).1‖ = 1` branch
        have hgam_val : modeGamma Φ.PF β .weak =
            (refDot (refA ν) β / 4) * xNorm a (fun x => x * S.phiU .weak x) ^ 2 -
            (inner ℂ (S.phi .weak : H2Space a).1 (S.reducedRes .weak LdotPhi).1).re := by
          change 2 * ((inner ℂ (S.phi .weak : H2Space a).1 (S.reducedRes .weak LdotPhi).1).re +
            modeGamma Φ.PF β .weak) =
            refDot (refA ν) β / 2 * xNorm a (fun x => x * S.phiU .weak x) ^ 2 at heq
          linarith
        have hxb := xnorm_bound (a := a) (C := Cb * a ^ nb) (P := P)
          (f := S.phiU .weak) (g := fun _ => 0) (by linarith) hP0 hPe
          c1.cont0 continuousOn_const
          (fun x hx => by simpa [pow_one] using (henv1 x hx).1)
          (fun x hx => by
            rw [abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg ha.le _)) hP0.le) (by linarith))
          (by
            have e1 : (S.phi .weak : H2Space a).1 = R10.toLpOU a (fun x => (S.phiU .weak x : ℂ)) := by
              rw [phi_eq_toX2 S .weak]; rfl
            have h0 : ∫ x in Ioi (0 : ℝ), ouW a x * (0 : ℝ) ^ 2 = 0 := by simp
            rw [h0, add_zero, ← m1, ← e1, h1, one_pow])
        have hxU : xNorm a (fun x => x * S.phiU .weak x) ^ 2 ≤ T := by
          have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (x * S.phiU .weak x) ^ 2 * gw a x :=
            setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
          unfold xNorm
          rw [Real.sq_sqrt hnn]
          have heq_int : (∫ x in Ioi (0 : ℝ), (x * S.phiU .weak x) ^ 2 * gw a x) =
              ∫ x in Ioi (0 : ℝ), ouW a x * (x ^ 2 * (S.phiU .weak x ^ 2 + (0 : ℝ) ^ 2)) :=
            setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]; ring
          rw [heq_int]
          exact hxb.2.trans hX_le
        have hin : |(inner ℂ (S.phi .weak : H2Space a).1 (S.reducedRes .weak LdotPhi).1).re| ≤ 3 * M ^ 3 :=
          calc |(inner ℂ (S.phi .weak : H2Space a).1 (S.reducedRes .weak LdotPhi).1).re|
              ≤ ‖inner ℂ (S.phi .weak : H2Space a).1 (S.reducedRes .weak LdotPhi).1‖ := Complex.abs_re_le_norm _
            _ ≤ ‖(S.phi .weak : H2Space a).1‖ * ‖(S.reducedRes .weak LdotPhi).1‖ := norm_inner_le_norm _ _
            _ = ‖(S.reducedRes .weak LdotPhi).1‖ := by rw [h1, one_mul]
            _ ≤ ‖S.reducedRes .weak LdotPhi‖ := norm_fst_le _
            _ ≤ 3 * M ^ 3 := hred_norm
        have hterm : |(refDot (refA ν) β / 4) * xNorm a (fun x => x * S.phiU .weak x) ^ 2| ≤ T := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg (sq_nonneg (xNorm a (fun x => x * S.phiU .weak x)))]
          calc |refDot (refA ν) β| / 4 * xNorm a (fun x => x * S.phiU .weak x) ^ 2
              ≤ 1 * T := mul_le_mul (by linarith) hxU (sq_nonneg _) zero_le_one
            _ = T := one_mul T
        rw [hgam_val]
        linarith [abs_sub ((refDot (refA ν) β / 4) * xNorm a (fun x => x * S.phiU .weak x) ^ 2)
          ((inner ℂ (S.phi .weak : H2Space a).1 (S.reducedRes .weak LdotPhi).1).re)]
      · -- `‖(S.phi .weak).2‖ = 1` branch
        have hgam_val : modeGamma Φ.PF β .weak =
            (refDot (refA ν) β / 4) * xNorm a (fun x => x * S.phiV .weak x) ^ 2 -
            (inner ℂ (S.phi .weak : H2Space a).2 (S.reducedRes .weak LdotPhi).2).re := by
          change 2 * ((inner ℂ (S.phi .weak : H2Space a).2 (S.reducedRes .weak LdotPhi).2).re +
            modeGamma Φ.PF β .weak) =
            refDot (refA ν) β / 2 * xNorm a (fun x => x * S.phiV .weak x) ^ 2 at heq
          linarith
        have hxb := xnorm_bound (a := a) (C := Cb * a ^ nb) (P := P)
          (f := fun _ => 0) (g := S.phiV .weak) (by linarith) hP0 hPe
          continuousOn_const c2.cont0
          (fun x hx => by
            rw [abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg ha.le _)) hP0.le) (by linarith))
          (fun x hx => by simpa [pow_one] using (henv1 x hx).2)
          (by
            have e2 : (S.phi .weak : H2Space a).2 = R10.toLpOU a (fun x => (S.phiV .weak x : ℂ)) := by
              rw [phi_eq_toX2 S .weak]; rfl
            have h0 : ∫ x in Ioi (0 : ℝ), ouW a x * (0 : ℝ) ^ 2 = 0 := by simp
            rw [h0, zero_add, ← m2, ← e2, h2, one_pow])
        have hxV : xNorm a (fun x => x * S.phiV .weak x) ^ 2 ≤ T := by
          have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (x * S.phiV .weak x) ^ 2 * gw a x :=
            setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
          unfold xNorm
          rw [Real.sq_sqrt hnn]
          have heq_int : (∫ x in Ioi (0 : ℝ), (x * S.phiV .weak x) ^ 2 * gw a x) =
              ∫ x in Ioi (0 : ℝ), ouW a x * (x ^ 2 * ((0 : ℝ) ^ 2 + S.phiV .weak x ^ 2)) :=
            setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]; ring
          rw [heq_int]
          exact hxb.2.trans hX_le
        have hin : |(inner ℂ (S.phi .weak : H2Space a).2 (S.reducedRes .weak LdotPhi).2).re| ≤ 3 * M ^ 3 :=
          calc |(inner ℂ (S.phi .weak : H2Space a).2 (S.reducedRes .weak LdotPhi).2).re|
              ≤ ‖inner ℂ (S.phi .weak : H2Space a).2 (S.reducedRes .weak LdotPhi).2‖ := Complex.abs_re_le_norm _
            _ ≤ ‖(S.phi .weak : H2Space a).2‖ * ‖(S.reducedRes .weak LdotPhi).2‖ := norm_inner_le_norm _ _
            _ = ‖(S.reducedRes .weak LdotPhi).2‖ := by rw [h2, one_mul]
            _ ≤ ‖S.reducedRes .weak LdotPhi‖ := norm_snd_le _
            _ ≤ 3 * M ^ 3 := hred_norm
        have hterm : |(refDot (refA ν) β / 4) * xNorm a (fun x => x * S.phiV .weak x) ^ 2| ≤ T := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg (sq_nonneg (xNorm a (fun x => x * S.phiV .weak x)))]
          calc |refDot (refA ν) β| / 4 * xNorm a (fun x => x * S.phiV .weak x) ^ 2
              ≤ 1 * T := mul_le_mul (by linarith) hxV (sq_nonneg _) zero_le_one
            _ = T := one_mul T
        rw [hgam_val]
        linarith [abs_sub ((refDot (refA ν) β / 4) * xNorm a (fun x => x * S.phiV .weak x) ^ 2)
          ((inner ℂ (S.phi .weak : H2Space a).2 (S.reducedRes .weak LdotPhi).2).re)]
    -- (1e) Row-derivative CLM `ψdot` of norm `≤ N.eval a`
    have h1e : ∀ i ∈ centralModes, ∃ ψdot : H2Space a →L[ℝ] ℝ,
        ‖ψdot‖ ≤ N.eval a ∧
        (∀ u v : ℝ → ℝ,
          (∃ b : ℝ, 0 < b ∧ b < a ∧
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
          psiDotFn Φ.PF β i u v =
            ψdot (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))) ∧
        (∀ u v : ℝ → ℝ,
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |psiDotFn Φ.PF β i u v| ≤ N.eval a * x2Norm a u v) := by
      intro i hi
      have hnorm_psiDot : ‖Φ.modes.psiDot i hβ‖ ≤ N.eval a := by
        have hdf_i := (hdf β hβ b5 i).1
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · -- `i = .weak`
          have hbd : ‖Φ.modes.psiDot .weak hβ‖ ≤ 3 * M ^ 3 + (T + 3 * M ^ 3) * M := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
            rw [hdf_i U]
            simp only [psi_eq_self Φ hβ hbs]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
            have q1 := BS.row_red Φ.isNamed Φ.modes hM1 U
            have q2 : ‖Φ.modes.gam .weak hβ‖ * ‖(Φ.PF.five β hβ).psi .weak U‖ ≤ (T + 3 * M ^ 3) * (M * ‖U‖) :=
              mul_le_mul hγS ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right BS.psi_le (norm_nonneg _))) (norm_nonneg _) (by positivity)
            have q3 : (3 * M ^ 3 + (T + 3 * M ^ 3) * M) * ‖U‖ =
                3 * M ^ 3 * ‖U‖ + (T + 3 * M ^ 3) * (M * ‖U‖) := by ring
            linarith
          have hT2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
          have hTM : (T + 3 * M ^ 3) * M ≤ (T + 3 * T ^ 3) * T :=
            mul_le_mul (by linarith) hMT hM0 (by positivity)
          have hT4_eq : (T + 3 * T ^ 3) * T = T ^ 2 + 3 * T ^ 4 := by ring
          linarith
        · rcases Finset.mem_singleton.mp hi' with rfl
          -- `i = .amp`
          have hbd : ‖Φ.modes.psiDot .amp hβ‖ ≤ 4 * M ^ 3 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
            rw [hdf_i U]
            simp only [psi_eq_self Φ hβ hbs]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
            have q1 := BA.row_red Φ.isNamed Φ.modes hM1 U
            have q2 : ‖Φ.modes.gam .amp hβ‖ * ‖(Φ.PF.five β hβ).psi .amp U‖ ≤ (M * M) * (M * ‖U‖) :=
              mul_le_mul (hγA.trans (mul_le_mul_of_nonneg_left hμP hM0))
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right BA.psi_le (norm_nonneg _))) (norm_nonneg _) (by positivity)
            have q3 : (M * M) * (M * ‖U‖) = M ^ 3 * ‖U‖ := by ring
            linarith
          linarith
      let ψdot : H2Space a →L[ℝ] ℝ := Complex.reCLM.comp ((Φ.modes.psiDot i hβ).restrictScalars ℝ)
      have hψdot_norm : ‖ψdot‖ ≤ N.eval a := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [N.eval_pos D.ha.le]) fun U => ?_
        calc ‖ψdot U‖ = |(Φ.modes.psiDot i hβ U).re| := Real.norm_eq_abs _
          _ ≤ ‖Φ.modes.psiDot i hβ U‖ := Complex.abs_re_le_norm _
          _ ≤ ‖Φ.modes.psiDot i hβ‖ * ‖U‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ N.eval a * ‖U‖ := mul_le_mul_of_nonneg_right hnorm_psiDot (norm_nonneg _)
      refine ⟨ψdot, hψdot_norm, fun u v hlt => (hpsi_lt β hβ b11 i u v hlt).2, fun u v hmu hmv => ?_⟩
      have hrd := (hpsi_rd β hβ b10 i u v hmu hmv).2.1
      have htoX := norm_toX2_le_x2Norm D.ha hmu hmv
      calc |psiDotFn Φ.PF β i u v|
          ≤ ‖Φ.modes.psiDot i hβ‖ * ‖toX2 a u v‖ := hrd
        _ ≤ N.eval a * x2Norm a u v :=
            mul_le_mul hnorm_psiDot htoX (norm_nonneg _) (N.eval_pos D.ha.le).le
    exact ⟨h1a, hγA_real, hbio_amp, h1e⟩
  · -- ==========================================================================
    -- PART (2): Eigenrow pairing on even `C²_c` perturbations plus `b F_a` (100% literal)
    -- ==========================================================================
    intro β hβ hge
    dsimp only
    intro u_c v_c b hu_ev hv_ev hu_c2 hv_c2 hu_supp hv_supp
    obtain ⟨_, ⟨_, _, _, _, _, b14, _, _⟩, _⟩ := hB_gt β hge
    let a := refA ν β
    let D := Φ.PF.coupled β hβ
    let S := Φ.PF.five β hβ
    obtain ⟨Xu, hXu⟩ := exists_vanish_right_of_hasCompactSupport hu_supp
    obtain ⟨Xv, hXv⟩ := exists_vanish_right_of_hasCompactSupport hv_supp
    have hcu_c := classicalNeumann_of_even hu_c2 hu_ev hXu
    have hcv_c := classicalNeumann_of_even hv_c2 hv_ev hXv
    obtain ⟨⟨u₁, u₂, hcu_Fa⟩, ⟨v₁, v₂, hcv_Fa⟩⟩ := hFa_cl β b14.le ν hνI'
    have hcu := Exact.ClassicalNeumann.add_mul hcu_c hcu_Fa b
    have hcv := Exact.ClassicalNeumann.add_mul hcv_c hcv_Fa b
    obtain ⟨hmU, hmV, hm, hLin⟩ := linOp_classical D hcu hcv
    refine ⟨hmU, hmV, fun i _ => ?_⟩
    have h1 := congrArg (fun z : ℂ => z.re) (psi_linOp S i ⟨toX2 a _ _, hm⟩)
    rw [hLin, Complex.re_ofReal_mul] at h1
    exact h1
  · -- ==========================================================================
    -- PART (3): Moving-row continuity, product rule, and right-limit preservation (100% literal)
    -- ==========================================================================
    intro s₀ S β hlt hβ_cont hβ_ge
    have hβ_b9 : ∀ t ∈ Icc s₀ S, β₉ < β t := fun t ht => (hB_gt (β t) (hβ_ge t ht)).2.1.1
    have hβ_b15 : ∀ t ∈ Icc s₀ S, β₁₅ < β t := fun t ht => (hB_gt (β t) (hβ_ge t ht)).2.1.2.2.2.2.2.2.1
    have hβ_b16 : ∀ t ∈ Icc s₀ S, β₁₆ < β t := fun t ht => (hB_gt (β t) (hβ_ge t ht)).2.1.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Continuity of `eig i` and `psiDotFn i (phiU i') (phiV i')` on `Icc s₀ S`
      intro i _
      refine ⟨?_, fun i' _ => ?_⟩
      · exact (hcontM i).1.comp hβ_cont fun t ht => hβ_b15 t ht
      · have hcont_neg : ContinuousOn (fun t => -(if ht : βmin ≤ β t then
            (Φ.PF.five (β t) ht).psiFn i (phiDotU Φ.PF (β t) i') (phiDotV Φ.PF (β t) i') else 0)) (Icc s₀ S) :=
          ((hcontM i').2.2.2.2.2.2.2.2 i).neg.comp hβ_cont fun t ht => hβ_b15 t ht
        refine hcont_neg.congr fun t ht => ?_
        have ht_min : βmin ≤ β t := hB_min.trans (hβ_ge t ht)
        dsimp only
        rw [dite_eq_left ht_min, dite_eq_left ht_min]
        exact (hpsi_alg (β t) ht_min (hβ_b9 t ht) i).1 i'
    · -- Continuity of `t ↦ psiFn i (u t) (v t)` on `Icc s₀ S`
      intro u v hmeas hpt henv i _
      exact (hcurv_cont s₀ S β hlt hβ_cont hβ_b16 u v hmeas hpt henv i).1
    · -- Moving-row product rule at interior `s ∈ Ioo s₀ S`
      intro s e δ u v du dv hs hδ hsub hdβ hmeas hmdu hmdv hd henv hβs i _
      exact hcurv_deriv s₀ S s e δ β u v du dv hlt hβ_cont hβ_b16 hs hδ hsub hdβ
        hmeas hmdu hmdv hd henv hβs i
    · -- Right-limit preservation at `s₀`
      intro gu gv hmeas hpt henv hβ₀ i _
      have h := hcurv_lim s₀ S β hlt hβ_cont hβ_b16 gu gv hmeas hpt henv hβ₀ i
      exact ⟨h.1, h.2.1⟩
  · -- ==========================================================================
    -- PART (4): Static profile `β`-continuity & compact-interval polynomial envelopes (100% literal)
    -- ==========================================================================
    intro β₁' β₂' hβ₁_ge hβ_le
    have hgt_Icc : ∀ β ∈ Icc β₁' β₂',
        β₂ < β ∧ β₈ < β ∧ β₁₅ < β ∧ β₁₇ < β ∧ β₁₈ < β ∧ β₁₉ < β ∧ β₂₀ < β ∧ β₂₁ < β ∧ β₂₂ < β ∧ β₂₃ < β := by
      intro β hβ
      have hge := hβ₁_ge.trans hβ.1
      obtain ⟨⟨_, b2, _, _, _, _, _, b8⟩, ⟨_, _, _, _, _, _, b15, _⟩,
              ⟨b17, b18, b19, b20, b21, b22, b23, _⟩⟩ := hB_gt β hge
      exact ⟨b2, b8, b15, b17, b18, b19, b20, b21, b22, b23⟩
    constructor
    · -- (4a) Pointwise `β`-continuity on `Icc β₁' β₂'` for all `x ≥ 0`
      intro x hx
      have hmap_j : MapsTo (fun β : ℝ => (β, x)) (Icc β₁' β₂') (Ioi β₁₇ ×ˢ Ici 0) :=
        fun β hβ => ⟨(hgt_Icc β hβ).2.2.2.1, hx⟩
      have hmap_m : MapsTo (fun β : ℝ => (β, x)) (Icc β₁' β₂') (Ioi β₁₅ ×ˢ univ) :=
        fun β hβ => ⟨(hgt_Icc β hβ).2.2.1, trivial⟩
      have hpair_c : ContinuousOn (fun β : ℝ => (β, x)) (Icc β₁' β₂') :=
        continuousOn_id.prodMk continuousOn_const
      have hcf := hf_j.1.comp hpair_c hmap_j
      have hcw := hw_j.1.comp hpair_c hmap_j
      have hcf' := hf'_j.1.comp hpair_c hmap_j
      have hcw' := hw'_j.1.comp hpair_c hmap_j
      have hcdf := hf_j.2.2.comp hpair_c hmap_j
      have hcdw := hw_j.2.2.comp hpair_c hmap_j
      have hcdf' := hf'_j.2.2.comp hpair_c hmap_j
      have hcdw' := hw'_j.2.2.comp hpair_c hmap_j
      refine ⟨hcf, hcw, ?_, ?_, ?_, ?_, ?_, ?_, fun i _ => ?_⟩
      · -- `refFaU ν β x = -(x * profF' ν β x)`
        exact (continuousOn_const.mul hcf').neg
      · -- `refFaV ν β x = -(x * profW' ν β x) - 2`
        exact (continuousOn_const.mul hcw').neg.sub continuousOn_const
      · -- `refSdotU ν β x = β * deriv (profF ν · x) β`
        exact continuousOn_id.mul hcdf
      · -- `refSdotV ν β x = β * deriv (profW ν · x) β`
        exact continuousOn_id.mul hcdw
      · -- `refFaDotU ν β x = -(β * x * deriv (profF' ν · x) β)`
        have h1 : ContinuousOn (fun β => -(β * x * deriv (fun t => profF' ν t x) β)) (Icc β₁' β₂') :=
          ((continuousOn_id.mul continuousOn_const).mul hcdf').neg
        refine h1.congr fun β hβ => ?_
        unfold refFaDotU refDot refFaU
        have hd : HasDerivAt (fun t => -(x * profF' ν t x)) (-(x * deriv (fun t => profF' ν t x) β)) β :=
          ((hf'_j.2.1 β (hgt_Icc β hβ).2.2.2.1 x hx).const_mul x).neg
        rw [hd.deriv]; ring
      · -- `refFaDotV ν β x = -(β * x * deriv (profW' ν · x) β)`
        have h1 : ContinuousOn (fun β => -(β * x * deriv (fun t => profW' ν t x) β)) (Icc β₁' β₂') :=
          ((continuousOn_id.mul continuousOn_const).mul hcdw').neg
        refine h1.congr fun β hβ => ?_
        unfold refFaDotV refDot refFaV
        have hd : HasDerivAt (fun t => -(x * profW' ν t x) - 2) (-(x * deriv (fun t => profW' ν t x) β)) β :=
          (((hw'_j.2.1 β (hgt_Icc β hβ).2.2.2.1 x hx).const_mul x).neg).sub_const 2
        rw [hd.deriv]; ring
      · -- `phiU i x`, `phiV i x`
        have hcU := (hcontM i).2.2.1.comp hpair_c hmap_m
        have hcV := (hcontM i).2.2.2.1.comp hpair_c hmap_m
        exact ⟨hcU, hcV⟩
    · -- (4b) Uniform quartic envelope on compact `Icc β₁' β₂'`
      have hloc : ∀ β₀ ∈ Icc β₁' β₂', ∃ U ∈ 𝓝 β₀, ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ β ∈ U ∩ Icc β₁' β₂', ∀ x ≥ 0,
          |profF ν β x| + |profW ν β x| + |profF' ν β x| + |profW' ν β x| +
          |refFaU ν β x| + |refFaV ν β x| + |refSdotU ν β x| + |refSdotV ν β x| +
          |refFaDotU ν β x| + |refFaDotV ν β x| ≤ M₀ * (1 + x) ^ 4 ∧
          ∀ (hβ : βmin ≤ β), ∀ i ∈ centralModes,
            |(Φ.PF.five β hβ).phiU i x| + |(Φ.PF.five β hβ).phiV i x| ≤ M₀ * (1 + x) ^ 4 := by
        intro β₀ hβ₀
        obtain ⟨b2, b8, b15, b17, b18, b19, b20, b21, b22, b23⟩ := hgt_Icc β₀ hβ₀
        obtain ⟨Cp, hCp, hCp_ev⟩ := hprof_env β₀ b18
        obtain ⟨CFa, hCFa, hCFa_ev⟩ := hFa_env β₀ b19
        obtain ⟨A₁, hA₁0, hA₁_ev⟩ := hscale β₀ b22 1 1 1
        obtain ⟨A₂, hA₂0, hA₂_ev⟩ := hscale β₀ b22 1 0 1
        obtain ⟨A₃, hA₃0, hA₃_ev⟩ := hscale β₀ b22 Cb nb 1
        have hw0_ev : ∀ᶠ β in 𝓝 β₀, |profW ν β 0| ≤ |profW ν β₀ 0| + 1 := by
          have hc0 : ContinuousOn (fun β : ℝ => (β, (0 : ℝ))) (Ioi β₁₇) :=
            continuousOn_id.prodMk continuousOn_const
          have hm0 : MapsTo (fun β : ℝ => (β, (0 : ℝ))) (Ioi β₁₇) (Ioi β₁₇ ×ˢ Ici 0) :=
            fun β hβ => ⟨hβ, show (0 : ℝ) ≤ 0 from le_rfl⟩
          have hc := hw_j.1.comp hc0 hm0
          have hcat : ContinuousAt (fun β => profW ν β 0) β₀ := hc.continuousAt (Ioi_mem_nhds b17)
          exact hcat.abs.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun _ h => h.le
        let M₀ : ℝ := 5 * Cp + 4 * CFa + |profW ν β₀ 0| + 1 + 720000 * A₁ + 650 * A₂ + A₃
        have hM₀0 : 0 ≤ M₀ := by
          have := abs_nonneg (profW ν β₀ 0)
          dsimp only [M₀]; linarith
        have hev : ∀ᶠ β in 𝓝 β₀,
            (|refA ν β| ≤ Cp ∧ |refMu ν β| ≤ Cp ∧ ∀ x, 0 ≤ x →
              |profF ν β x| ≤ Cp * (1 + x) ^ 2 ∧ |profF' ν β x| ≤ Cp * (1 + x) ∧
              |profW' ν β x| ≤ Cp * (1 + x) ∧ Real.exp (profW ν β x) ≤ Cp) ∧
            (∃ u₁ u₂ v₁ v₂, ClassicalNeumann (refFaU ν β) u₁ u₂ ∧ ClassicalNeumann (refFaV ν β) v₁ v₂ ∧
              ∀ x, 0 ≤ x → (|refFaU ν β x| ≤ CFa * (1 + x) ^ 4 ∧ |u₁ x| ≤ CFa * (1 + x) ^ 4 ∧ |u₂ x| ≤ CFa * (1 + x) ^ 4) ∧
                (|refFaV ν β x| ≤ CFa * (1 + x) ^ 4 ∧ |v₁ x| ≤ CFa * (1 + x) ^ 4 ∧ |v₂ x| ≤ CFa * (1 + x) ^ 4) ∧
                (|refFaDotU ν β x| ≤ CFa * (1 + x) ^ 4 ∧ |refFaDotV ν β x| ≤ CFa * (1 + x) ^ 4) ∧
                |refF0U ν β x| ≤ CFa * (1 + x) ^ 4) ∧
            (1 * refA ν β ^ 1 * refP ν β ^ 1 ≤ A₁) ∧
            (1 * refA ν β ^ 0 * refP ν β ^ 1 ≤ A₂) ∧
            (Cb * refA ν β ^ nb * refP ν β ^ 1 ≤ A₃) ∧
            (|profW ν β 0| ≤ |profW ν β₀ 0| + 1) :=
          hCp_ev.and (hCFa_ev.and (hA₁_ev.and (hA₂_ev.and (hA₃_ev.and hw0_ev))))
        refine ⟨_, hev, M₀, hM₀0, fun β ⟨hU, hIcc⟩ x hx => ?_⟩
        obtain ⟨⟨_, _, hp_bd⟩, ⟨_, _, _, _, _, _, hfa_bd⟩, hA1, hA2, hA3, hw0⟩ := hU
        obtain ⟨b2', b8', _, _, _, _, b20', b21', _, b23'⟩ := hgt_Icc β hIcc
        have hx1 : 1 ≤ 1 + x := by linarith
        have hx_le2 : (1 + x) ^ 1 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
        have hx_le24 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
        have hx_le34 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
        have hx_le04 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ hx1
        rw [pow_one] at hx_le2
        obtain ⟨hf_b, hf'_b, hw'_b, _⟩ := hp_bd x hx
        -- Bound `|profW ν β x|` by MVT on `Icc 0 x`
        have hw_b : |profW ν β x| ≤ (|profW ν β₀ 0| + 1 + Cp) * (1 + x) ^ 4 := by
          have hmvt : ‖profW ν β x - profW ν β 0‖ ≤ (Cp * (1 + x)) * ‖x - 0‖ :=
            Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 x)
              (fun y hy => ((hprof_d β b23'.le ν hνI' y).2.2.1).hasDerivWithinAt)
              (fun y hy => by
                rw [Real.norm_eq_abs]
                exact (hp_bd y hy.1).2.2.1.trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) (by linarith)))
              (convex_Icc 0 x) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] at hmvt
          have hsub : |profW ν β x| ≤ |profW ν β 0| + |profW ν β x - profW ν β 0| := by
            have := abs_add_le (profW ν β 0) (profW ν β x - profW ν β 0)
            simpa [add_sub_cancel] using this
          have hmul : Cp * (1 + x) * x ≤ Cp * (1 + x) ^ 2 := by
            nlinarith [show 0 ≤ Cp * (1 + x) by positivity]
          have h1 : |profW ν β 0| ≤ (|profW ν β₀ 0| + 1) * (1 + x) ^ 4 :=
            hw0.trans (le_mul_of_one_le_right (by positivity) hx_le04)
          have h2 : Cp * (1 + x) ^ 2 ≤ Cp * (1 + x) ^ 4 :=
            mul_le_mul_of_nonneg_left hx_le24 (by linarith)
          linarith
        -- Bound `|refSdotU ν β x|` from `F0_pt_family`
        have hsdu_b : |refSdotU ν β x| ≤ 720000 * A₁ * (1 + x) ^ 4 := by
          have h1 := (hF0_pt β b20'.le ν hνI' x hx).2
          rw [one_mul, pow_one, pow_one] at hA1
          calc |refSdotU ν β x|
              ≤ 720000 * (refA ν β * refP ν β) * (1 + x) ^ 3 := h1
            _ ≤ 720000 * A₁ * (1 + x) ^ 4 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hA1 (by norm_num)) hx_le34 (by positivity) (by positivity)
        -- Bound `|refSdotV ν β x|` from `param_functions`
        have hsdv_b : |refSdotV ν β x| ≤ 650 * A₂ * (1 + x) ^ 4 := by
          obtain ⟨wd, -, -, hwd, -, -, b1_p, -, -⟩ := hparam β b21'.le ν hνI' x hx
          have hP8' : (10 : ℝ) ^ 8 ≤ refP ν β := (hcold β b8'.le ν hνI').hPb
          have hP0' : 0 ≤ refP ν β := by linarith
          have hc0 := innerC0_bounds
          have heq_w : (fun t => profW ν t x) = fun t => asmW canonK canonK' t ν (mZero canonK canonK' t ν) x :=
            funext fun t => by unfold Dyn.profW; rw [abs_of_nonneg hx]
          have hsdv_eq : refSdotV ν β x = β * wd := by
            unfold refSdotV refDot; rw [heq_w, hwd.deriv]
          have hm : max 0 (-(innerC0 + refP ν β * (x - 1))) ≤ 5 / 4 + refP ν β :=
            max_le (by linarith) (by nlinarith)
          have hbd1 : |β * wd| ≤ 650 * refP ν β := by
            have b1' : |β * wd| ≤ 200 * (1 + max 0 (-(innerC0 + refP ν β * (x - 1)))) := b1_p
            linarith
          rw [one_mul, pow_zero, one_mul, pow_one] at hA2
          rw [hsdv_eq]
          calc |β * wd| ≤ 650 * refP ν β := hbd1
            _ ≤ 650 * A₂ := by linarith
            _ ≤ 650 * A₂ * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) hx_le04
        -- Combine profile bounds
        constructor
        · have h1 : |profF ν β x| ≤ Cp * (1 + x) ^ 4 := hf_b.trans (mul_le_mul_of_nonneg_left hx_le24 (by linarith))
          have h2 : |profF' ν β x| ≤ Cp * (1 + x) ^ 4 := hf'_b.trans (mul_le_mul_of_nonneg_left hx_le2 (by linarith))
          have h3 : |profW' ν β x| ≤ Cp * (1 + x) ^ 4 := hw'_b.trans (mul_le_mul_of_nonneg_left hx_le2 (by linarith))
          obtain ⟨⟨h4, _, _⟩, ⟨h5, _, _⟩, ⟨h6, h7⟩, _⟩ := hfa_bd x hx
          have hM₀_sum : (Cp + (|profW ν β₀ 0| + 1 + Cp) + Cp + Cp + CFa + CFa + 720000 * A₁ +
              650 * A₂ + CFa + CFa) * (1 + x) ^ 4 ≤ M₀ * (1 + x) ^ 4 :=
            mul_le_mul_of_nonneg_right (by dsimp only [M₀]; linarith) (by positivity)
          linarith
        · intro hβm i _
          have h1 := (hmb β hβm b2'.le i x hx).1
          rw [pow_one] at hA3
          calc |(Φ.PF.five β hβm).phiU i x| + |(Φ.PF.five β hβm).phiV i x|
              ≤ Cb * refA ν β ^ nb * refP ν β * (1 + x) := h1
            _ ≤ A₃ * (1 + x) ^ 4 := mul_le_mul hA3 hx_le2 (by linarith) hA₃0
            _ ≤ M₀ * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right
                (by dsimp only [M₀]; linarith [abs_nonneg (profW ν β₀ 0)]) (by positivity)
      -- Patch the local envelopes over compact `Icc β₁' β₂'` using finite open subcover
      choose U hU_nhds Mloc hMloc0 hMloc using hloc
      have hopen : ∀ β₀ : ℝ, ∃ V : Set ℝ, IsOpen V ∧ (∀ h : β₀ ∈ Icc β₁' β₂', β₀ ∈ V ∧ V ⊆ U β₀ h) := fun β₀ => by
        by_cases h : β₀ ∈ Icc β₁' β₂'
        · obtain ⟨V, hV_sub, hV_open, hβ₀_V⟩ := _root_.mem_nhds_iff.mp (hU_nhds β₀ h)
          exact ⟨V, hV_open, fun _ => ⟨hβ₀_V, hV_sub⟩⟩
        · exact ⟨∅, isOpen_empty, fun h' => absurd h' h⟩
      choose V hV_open hV_spec using hopen
      have hcov : Icc β₁' β₂' ⊆ ⋃ β₀ ∈ Icc β₁' β₂', V β₀ := fun β hβ =>
        mem_biUnion hβ (hV_spec β hβ).1
      obtain ⟨t_set, ht_sub, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image (fun β _ => hV_open β) hcov
      let t : Finset ℝ := ht_fin.toFinset
      let Mglob : ℝ := t.sup' (by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h1 : β₁' ∈ Icc β₁' β₂' := ⟨le_rfl, hβ_le⟩
        obtain ⟨β₀, hβ₀_t, _⟩ := mem_iUnion₂.mp (ht_cov h1)
        have hmem : β₀ ∈ t := ht_fin.mem_toFinset.mpr hβ₀_t
        rw [hne] at hmem; simp at hmem) (fun β₀ => if h : β₀ ∈ Icc β₁' β₂' then Mloc β₀ h else 0)
      have hMglob0 : 0 ≤ Mglob := by
        obtain ⟨β₀, hβ₀_t, _⟩ := mem_iUnion₂.mp (ht_cov ⟨le_rfl, hβ_le⟩)
        have hmem := ht_sub hβ₀_t
        have h1 : Mloc β₀ hmem ≤ Mglob := by
          have := Finset.le_sup' (f := fun β₀ => if h : β₀ ∈ Icc β₁' β₂' then Mloc β₀ h else 0)
            (ht_fin.mem_toFinset.mpr hβ₀_t)
          rwa [dite_eq_left hmem] at this
        exact (hMloc0 β₀ hmem).trans h1
      refine ⟨Mglob, hMglob0, fun β hβ x hx => ?_⟩
      obtain ⟨β₀, hβ₀_t, hβ_V⟩ := mem_iUnion₂.mp (ht_cov hβ)
      have hβ₀_Icc : β₀ ∈ Icc β₁' β₂' := ht_sub hβ₀_t
      have hMle : Mloc β₀ hβ₀_Icc ≤ Mglob := by
        have := Finset.le_sup' (f := fun β₀ => if h : β₀ ∈ Icc β₁' β₂' then Mloc β₀ h else 0)
          (ht_fin.mem_toFinset.mpr hβ₀_t)
        rwa [dite_eq_left hβ₀_Icc] at this
      have hbd := hMloc β₀ hβ₀_Icc β ⟨(hV_spec β₀ hβ₀_Icc).2 hβ_V, hβ⟩ x hx
      refine ⟨hbd.1.trans (mul_le_mul_of_nonneg_right hMle (by positivity)),
        fun hβm i hi => (hbd.2 hβm i hi).trans (mul_le_mul_of_nonneg_right hMle (by positivity))⟩

end Pack

/-! ### `FinalData` Headline Theorem (M3) -/

/-- **M3 (`centralgraphv4_rows_final Φ.PF`, N2)**: S12-repaired `Dyn.VIIB.Need.centralgraphv4_rows`
for any `Φ : FinalData ν wPin`, with parts (2), (3), (4) 100% literal and part (1) carrying both the
strict-`b < a` `ψdot` representation and the unconditional `|psiDotFn| ≤ N(a) * x2Norm` bound. -/
theorem centralgraphv4_rows_final_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    centralgraphv4_rows_final Φ.PF :=
  centralgraphv4_rows_final_pack (SmoothPack.ofFinal Φ)

end ThermoBlowup.Dyn.Final.M
