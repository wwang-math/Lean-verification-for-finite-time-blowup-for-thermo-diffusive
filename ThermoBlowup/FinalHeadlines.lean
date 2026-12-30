/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.FinalTheoremA
import ThermoBlowup.FinalSuppAmbient
import ThermoBlowup.FinalSuppChart
import ThermoBlowup.FinalSuppTube
import ThermoBlowup.FinalRegional

/-!
# The results of Part VII for the final family, without results among their hypotheses

In the modules of the final assembly some theorems take other results of the paper as hypotheses, in the order of the paper's
proof: `rc9:chart` is proved from `rc9:admissible`, `ct17:causal` from `fimiv7:interior`, and the results on the frozen kernels
from the uniform kernel window (`KernelWindow`). All of these hypotheses are proved (`partVII_final` in `FinalTheoremA.lean` uses
them together). This file states the results once more with nothing assumed except the data: the final profile family `Φ`, the
exponent, the cuts and the cutoff, and the size conditions on the cuts that the paper fixes in Section `rc9`.

For `rc9:admissible` and the results that use it, the window `1 < ν⁻¹ < 1 + ε_*` is the one in which the final family exists
(`final_columns`).
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

section Kernels

variable {ν : ℝ} {wPin : ℝ → ℝ}

/-- **Lemma `fimiv7:identification` for the final family** (both forms of the statement). -/
theorem fimiv7_identification_headline (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar) (C : CutsData) :
    fimiv7_identification_full_final_statement Φ.PF C ∧ fimiv7_identification_final_statement Φ.PF C :=
  ⟨K.fimiv7_identification_full_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν C,
    K.fimiv7_identification_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν C⟩

/-- **Lemma `fimiv7:residues` for the final family.** -/
theorem fimiv7_residues_headline (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar) (C : CutsData) :
    fimiv7_residues_final_statement Φ.PF C :=
  K.fimiv7_residues_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν C

/-- **Lemma `uc8:rawobs` for the final family.** -/
theorem uc8_rawobs_headline (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar) (C : CutsData) :
    uc8_rawobs_statement' Φ.PF C :=
  K.uc8_rawobs_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν C

/-- **Corollary `fimiv7:allpairinterface` for the final family.** -/
theorem fimiv7_allpairinterface_headline (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar) (ρ : ℕ) (C : CutsData)
    (χ : ℝ → ℝ) : fimiv7_allpairinterface_final_statement Φ.PF ρ C χ :=
  K.fimiv7_allpairinterface_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν ρ C χ

/-- **Proposition `ct17:causal` (the causal form of the source table) for the final family**: for every order `H ≥ 6` of the cuts and every inner cut constant above a
fixed `K₀`. The interior forcing estimate `fimiv7:interior`, on which it rests, is proved for the same cuts. -/
theorem ct17_causal_headline (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar) {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, 20 ≤ K₀ ∧ ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
      ct17_causal_final_statement Φ.PF ρ C χ := by
  obtain ⟨K₀, h20, h⟩ := A.fimiv7_interior_final Φ hν hH
  exact ⟨K₀, h20, fun ρ C χ h1 h2 => B.ct17_causal_final_at_kernelEpsStar Φ hν ρ C χ (h ρ C χ h1 h2)⟩

end Kernels

/-- `rc9:admissible` for a final family with the column statements, for all cuts. -/
theorem rc9_admissible_of_columns {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) (ρ : ℕ) (C : CutsData)
    (χ : ℝ → ℝ) : rc9_admissible_statement' Φ.PF ρ C χ := by
  intro h1 h2 h3 h4 h5 hK2
  exact rc9_admissible_final Φ hF ρ C χ (uc8_familylemma_final_imp (B.uc8_familylemma_final_of_cutsK2 Φ ρ C χ hK2))
    h1 h2 h3 h4 h5 hK2

/-- **Theorem `rc9:admissible` (admissibility) for the final family**, in one window for `ν`. -/
theorem rc9_admissible_headline : ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε → ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin →
    Nonempty (FinalData ν wPin) ∧ ∀ (Φ : FinalData ν wPin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      rc9_admissible_statement' Φ.PF ρ C χ := by
  obtain ⟨ε, hε, h⟩ := final_columns
  refine ⟨ε, hε, fun {ν} h1 h2 {wPin} hw => ⟨(h h1 h2 hw).1, fun Φ ρ C χ => ?_⟩⟩
  exact rc9_admissible_of_columns Φ ((h h1 h2 hw).2 Φ) ρ C χ

/-- **Proposition `rc9:chart` (the chart trajectory) for the final family**, in one window for `ν`. -/
theorem rc9_chart_headline : ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε → ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin →
    Nonempty (FinalData ν wPin) ∧ ∀ (Φ : FinalData ν wPin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      rc9_chart_statement' Φ.PF ρ C χ := by
  obtain ⟨ε, hε, h⟩ := rc9_admissible_headline
  refine ⟨ε, hε, fun {ν} h1 h2 {wPin} hw => ⟨(h h1 h2 hw).1, fun Φ ρ C χ => ?_⟩⟩
  exact G.rc9_chart_final Φ ρ C χ ((h h1 h2 hw).2 Φ ρ C χ)

/-- **Proposition `rc9:initialstate` (the tube at the initial time) for the final family**, in one window for `ν`. -/
theorem rc9_initialstate_headline : ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε → ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin →
    Nonempty (FinalData ν wPin) ∧ ∀ (Φ : FinalData ν wPin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      rc9_initialstate_final_statement Φ.PF ρ C χ := by
  obtain ⟨ε, hε, h⟩ := rc9_admissible_headline
  refine ⟨ε, hε, fun {ν} h1 h2 {wPin} hw => ⟨(h h1 h2 hw).1, fun Φ ρ C χ => ?_⟩⟩
  intro k1 k2 k3 k4 k5 hK2
  exact G.rc9_initialstate_final Φ (B.uc8_familylemma_final_of_cutsK2 Φ ρ C χ hK2) ((h h1 h2 hw).2 Φ ρ C χ) k1 k2 k3 k4 k5 hK2

/-- **Theorem `rc9:closure` (regional closure) for the final family**, in one window for `ν`: for every bound `H_max ≥ 6` of the
order of the cuts there is a lower bound `K₀` for the inner cut constant such that the statement holds for all cuts that satisfy
the size conditions of Section `rc9`. -/
theorem rc9_closure_headline : ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε → ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin →
    Nonempty (FinalData ν wPin) ∧ ∀ (Φ : FinalData ν wPin) {Hmax : ℝ}, 6 ≤ Hmax → ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H ≤ Hmax → 21 ≤ C.Kc → 200 * (C.Jf + 7) + 1 ≤ C.Kh → K₀ ≤ C.Kin →
        C.Kh + 200 * (C.Jf + 7) ≤ C.M → Dyn.Final.C.rc9_closure_final_statement' Φ.PF ρ C χ := by
  obtain ⟨ε, hε, h⟩ := rc9_admissible_headline
  refine ⟨ε, hε, fun {ν} h1 h2 {wPin} hw => ⟨(h h1 h2 hw).1, fun Φ Hmax hH => ?_⟩⟩
  obtain ⟨K₀, h20, hK⟩ := Dyn.Final.C.rc9_closure_final_exists_Kin Φ hH
  exact ⟨K₀, h20, fun ρ C χ a1 a2 a3 a4 a5 => hK ρ C χ a1 a2 a3 a4 a5 ((h h1 h2 hw).2 Φ ρ C χ)⟩

/-- **Lemma `rc9:tubeimplies` (what the tube implies) for the final family**, in one window for `ν`, with the same conditions on
the cuts. -/
theorem rc9_tubeimplies_headline : ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε → ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin →
    Nonempty (FinalData ν wPin) ∧ ∀ (Φ : FinalData ν wPin) {Hmax : ℝ}, 6 ≤ Hmax → ∃ K₀ : ℝ, 20 ≤ K₀ ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H ≤ Hmax → 21 ≤ C.Kc → 200 * (C.Jf + 7) + 1 ≤ C.Kh → K₀ ≤ C.Kin →
        C.Kh + 200 * (C.Jf + 7) ≤ C.M → rc9_tubeimplies_final_statement Φ.PF ρ C χ := by
  obtain ⟨ε, hε, h⟩ := rc9_admissible_headline
  refine ⟨ε, hε, fun {ν} h1 h2 {wPin} hw => ⟨(h h1 h2 hw).1, fun Φ Hmax hH => ?_⟩⟩
  obtain ⟨K₀, h20, hK⟩ := Dyn.Final.C.rc9_tubeimplies_final_exists_Kin Φ hH
  exact ⟨K₀, h20, fun ρ C χ a1 a2 a3 a4 a5 => hK ρ C χ a1 a2 a3 a4 a5 ((h h1 h2 hw).2 Φ ρ C χ)
    (S.tubeImpliesInputs_part1_final Φ ρ C χ)⟩

/-! ### The remaining clauses -/

set_option maxHeartbeats 1600000 in
/-- **Theorem `uc8:ambient`, last assertion, for the final family**: the bounds (T2), (T4), (T6) hold with the improved constants
`½C_Z`, `½K`, `½K₁`, `¾X_*`; for every order `H ≥ 6` of the cuts and every inner cut constant above a fixed `K₀`. -/
theorem uc8_ambient_improved_headline {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) : ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K₀ ≤ C.Kin →
      2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∃ (Nf NX : PosPoly),
        ∀ (M₀ Ng Nδ Nn Ncut Ninit : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
          0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
          (∀ a ≥ 0, sp.CZ.eval a = 1 ∧ sp.K.eval a = 1 ∧ sp.K1.eval a = 1) →
          (∀ a ≥ 0, Nf.eval a * sp.Pf.recip a ≤ 1 / 4) →
          (∀ a ≥ 0, sp.Xstar.eval a = 2 * NX.eval a * sp.frakC0 a + 1) →
          ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
            ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ)
              (α₁ α₂ αf : ℝ),
              ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
              ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
              βstar ≤ y.β s₀ →
              ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
              RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
              CutResSmallOn' ν ρ C χ H' Ncut F T y (Icc s₀ s₁) s₀ s₁ →
              ExactGaugeH3On Φ.PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
              SharpTube' Φ.PF ρ C χ M₀ sp F T y s₀ s₁ →
              (∀ hβ₀ : Φ.β₁ ≤ y.β s₀, InitFormI0' Φ.PF ρ C χ Ninit F T (y.state s₀) hβ₀ α₁ α₂ αf) →
              ∀ s ∈ Icc s₀ s₁, ∀ hβ : Φ.β₁ ≤ y.β s,
                let ys := y.state s
                let a := ys.a ν
                let P := ys.P ν
                let Δ := deltaScale M₀ ρ a (y.β s)
                y0FnNorm a P C.M (profEvalE ν (y.β s)) (ys.filtWu Φ.PF ρ χ F T hβ) (ys.filtWv Φ.PF ρ χ F T hβ) ≤
                  (1 / 2) * sp.CZ.eval a * Δ ∧
                |y.k s| ≤ (1 / 2) * sp.K.eval a * Δ ∧
                |derivWithin y.k (Icc s₀ s₁) s| ≤ (1 / 2) * sp.K1.eval a * Δ ∧
                x2Norm a (ys.filtWu Φ.PF ρ χ F T hβ) (ys.filtWv Φ.PF ρ χ F T hβ) +
                    x2Norm a (ys.remRu Φ.PF ρ χ F T hβ) (ys.remRv Φ.PF ρ χ F T hβ) ≤
                  (3 / 4) * sp.Xstar.eval a * ambientS P Δ := by
  obtain ⟨K₀, h⟩ := uc8_ambient_of_tracks Φ hν hH
  exact ⟨K₀, fun ρ C χ h1 h2 a1 a2 a3 a4 a5 => uc8_ambient_improved Φ.PF ρ C χ (h ρ C χ h1 h2) a1 a2 a3 a4 a5⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem `rc9:closure`, the regional conclusions (R1)–(R9), for the final family**, in one window for `ν`. -/
theorem rc9_regional_headline : ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε → ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin →
    Nonempty (FinalData ν wPin) ∧ ∀ (Φ : FinalData ν wPin) {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ},
      2 ≤ ρ → pExp ρ < ν⁻¹ → 70 ≤ C.Kc → 200 * (C.Jf + 7) + 1 ≤ C.Kh → C.Kh + 200 * (C.Jf + 7) ≤ C.M →
      IsPhysCutoff C.R χ → CutsK2 Φ.PF C → ∀ (M₀ Pf Pamp Ng : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
      ∀ {J K₁ K₂ J' : ℝ}, 0 < J → 2 * (J + 1) + 8 ≤ C.Kc → 0 < J' → K₁ ≤ K₂ → 200 * (J' + 2) + 1 ≤ K₁ →
      K₂ + 200 * (J' + 2) ≤ C.M →
  ∃ (rc : Dyn.Final.C.RegionalConsts) (βstar : ℝ), 0 < rc.Ccap ∧ Φ.β₁ ≤ βstar ∧
        ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ),
          βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
            ChartCtx ν ρ (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) τmax F T y s₀ s_ext →
            s₀ < s₁ → s₁ ≤ s_ext → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
            y.h s₀ = familyH0 Φ.PF β₀ hβ₀ α →
            TubeInputsTIOn Φ.PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ →
            Dyn.Final.C.RegionalRows ν ρ C χ M₀ rc J K₁ K₂ J' F T y s₀ s₁ := by
  obtain ⟨ε, hε, h⟩ := rc9_admissible_headline
  refine ⟨ε, hε, fun {ν} h1 h2 {wPin} hw => ⟨(h h1 h2 hw).1, fun Φ ρ C χ a1 a2 a3 a4 a5 a6 a7 M₀ Pf Pamp Ng b1 b2 J K₁ K₂ J'
    c1 c2 c3 c4 c5 c6 => ?_⟩⟩
  exact Dyn.Final.C.rc9_regional_final Φ a1 a2 a3 a4 a5 a6 a7 ((h h1 h2 hw).2 Φ ρ C χ) M₀ Pf Pamp Ng b1 b2 c1 c2 c3 c4 c5 c6

set_option maxHeartbeats 1600000 in
/-- **Lemma `rc9:tubeimplies` (b) for the final family**: at every time at which the constraint `d = 0` and the tube conditions
(P1)–(P5) hold, `sup_{I_M}|V| + a^{−1/4}‖√E V_u‖_X ≤ (3/2)Δ`. -/
theorem tube_strip_headline {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (ρ : ℕ) (χ : ℝ → ℝ) (sc : ShootingConstants)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff sc.cuts.R χ)
    (hK2 : CutsK2 Φ.PF sc.cuts) {Ncent : PosPoly} {βcent : ℝ} (hMain : IsMainsecBound Φ.PF sc.cuts Ncent βcent)
    (hStepI : ∀ a ≥ 0, Ncent.eval a * (sc.Ps.recip a + sc.Pamp.recip a) ≤ 1 / 2) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ) (hβ : Φ.β₁ ≤ y.β s),
        βstar ≤ y.β s → 1 < y.β s → Continuous (F (y.τ s)) → Continuous (T (y.τ s)) →
        (y.state s).gaugeG Φ.PF ρ χ F T hβ = 0 →
        TubeP1_P5On Φ.PF ρ χ sc F T y I s hβ →
        y0FnNorm ((y.state s).a ν) ((y.state s).P ν) sc.cuts.M (profEvalE ν (y.β s))
          ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) ≤
          (3 / 2) * deltaScale sc.M0 ρ ((y.state s).a ν) (y.β s) :=
  tube_strip_bound Φ.PF ρ χ sc (Dyn.Final.C.finalData_tubeImpliesInputs Φ ρ sc.cuts χ
    (S.tubeImpliesInputs_part1_final Φ ρ sc.cuts χ)) hν1 hν2 hρ hpL hχ hK2 hMain hStepI

set_option maxHeartbeats 1600000 in
/-- **Proposition `rc9:chart`, part (a), for the final family**, in one window for `ν`: `G` and the chart field are `C¹`, they and
their first derivatives are continuous in all variables, and `∂_hG` is given by `(rc9:dhG)`. -/
theorem rc9_chart_part_a_headline : ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε → ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin →
    Nonempty (FinalData ν wPin) ∧ ∀ (Φ : FinalData ν wPin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 Φ.PF C →
  ∃ βM : ℝ, max Φ.β₁ 1 ≤ βM ∧
        ∀ {βch K₀ : ℝ} {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ}
          {τmax : (Fin 4 → ℝ) → EReal} {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ},
          βM < βch → 0 < K₀ →
          (∀ β > βch, ∀ K ∈ Ioo (K₀ / 4) (2 * K₀), 2 * calWdot β ≤ pExp ρ * chartB ρ β K) →
          IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T →
          let Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}
          let E := ℝ × ℝ × ℝ × ℝ
          let stOf : E × ℝ → ChartState := fun p => ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩
          let Ω₀ : Set (Θ × (E × ℝ)) :=
            {q | βch < q.2.1.1 ∧ K₀ / 4 < q.2.1.2.1 ∧ q.2.1.2.1 < 2 * K₀ ∧
                 (-1 / 4 : ℝ) < q.2.2 ∧ q.2.2 < (1 / 4 : ℝ) ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1.1}
          ∃ (Gext : Θ → E × ℝ → ℝ) (Φext : Θ → E × ℝ → E),
            IsOpen Ω₀ ∧
            ContinuousOn (fun q : Θ × (E × ℝ) => Gext q.1 q.2) Ω₀ ∧
            ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Gext q.1) q.2) Ω₀ ∧
            (∀ θ : Θ, ContDiffOn ℝ 1 (Gext θ) {p | (θ, p) ∈ Ω₀}) ∧
            ContinuousOn (fun q : Θ × (E × ℝ) => Φext q.1 q.2) Ω₀ ∧
            ContinuousOn (fun q : Θ × (E × ℝ) => fderiv ℝ (Φext q.1) q.2) Ω₀ ∧
            (∀ θ : Θ, ContDiffOn ℝ 1 (Φext θ) {p | (θ, p) ∈ Ω₀}) ∧
            (∀ q ∈ Ω₀, (Φext q.1 q.2).1 = (stOf q.2).phiBeta ν ρ ∧
              (Φext q.1 q.2).2.1 = (stOf q.2).phiK ν ∧
              (Φext q.1 q.2).2.2.2 = (stOf q.2).phiTau ρ) ∧
            (∀ q ∈ Ω₀, 0 ≤ q.2.1.2.2.2 → ∀ hβ : Φ.β₁ ≤ q.2.1.1,
              let ys := stOf q.2
              Gext q.1 q.2 = ys.gaugeG Φ.PF ρ χ (F q.1.1) (T q.1.1) hβ ∧
              dPhase (Gext q.1) q.2 = ys.dPhaseG Φ.PF ρ χ (F q.1.1) (T q.1.1) hβ ∧
              Φext q.1 q.2 = (ys.phiBeta ν ρ, ys.phiK ν, ys.phik Φ.PF ρ χ (F q.1.1) (T q.1.1) hβ,
                ys.phiTau ρ)) ∧
            (∀ (θ : Θ) (y : ChartTraj) (smax : EReal),
              y.IsChartTrajOn' Φ.PF ρ χ βch K₀ (τmax θ.1) (F θ.1) (T θ.1) 0
                {s | 0 ≤ s ∧ (s : EReal) < smax} →
              ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax → ∀ hβ : Φ.β₁ ≤ y.β s,
                let ys := y.state s
                let p : E × ℝ := ((y.β s, y.K s, y.k s, y.τ s), y.h s)
                let Φval : E := (ys.phiBeta ν ρ, ys.phiK ν, ys.phik Φ.PF ρ χ (F θ.1) (T θ.1) hβ,
                  ys.phiTau ρ);
                -(fderiv ℝ (Gext θ) p (Φval, (0 : ℝ))) =
                  chartPhaseRhsH0 Φ.PF ρ χ (F θ.1) (T θ.1) y (Ici 0) s hβ) := by
  obtain ⟨ε, hε, h⟩ := rc9_admissible_headline
  refine ⟨ε, hε, fun {ν} h1 h2 {wPin} hw => ⟨(h h1 h2 hw).1, fun Φ ρ C χ a1 a2 a3 a4 a5 a6 => ?_⟩⟩
  exact rc9_chart_part_a_family Φ ρ C χ a1 a2 a3 a4 a5 a6 ((h h1 h2 hw).2 Φ ρ C χ)

set_option maxHeartbeats 1600000 in
/-- **Proposition `rc9:initialstate`, last sentence, for the final family**, in one window for `ν`: for `β₀` large and every
`θ ∈ 𝒬` the tube conditions (P1)–(P5) hold at the initial time. -/
theorem initial_tube_headline : ∃ ε : ℝ, 0 < ε ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε → ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin →
    Nonempty (FinalData ν wPin) ∧ ∀ (Φ : FinalData ν wPin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
    2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 Φ.PF C →
      ∀ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound Φ.PF C Ncent βcent →
      ∀ (sc : ShootingConstants),
        sc.cuts = C →
        (∀ a ≥ 0, Ncent.eval a * (sc.Ps.recip a + sc.Pamp.recip a) ≤ 1 / 2) →
        (∀ a ≥ 0, Ncent.eval a * sc.Pf.recip a ≤ 1 / 4) →
        (∀ a ≥ 0, 4 * a + 4 ≤ sc.Nc.eval a) →
        1 ≤ sc.Xstar.coeff 0 →
        ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
          ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀),
            βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
            ∀ (αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
              (∀ θ ∈ cube 4, InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ (αOf θ)) →
              (∀ θ ∈ cube 4,
                let Fconst := fun (_ : ℝ) X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
                let Tconst := fun (_ : ℝ) X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
                let y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ (αOf θ)
                let k₀ := pinFnAt wPin ν β₀
                  (y₀.remRu Φ.PF ρ χ Fconst Tconst hβ₀) (y₀.remRv Φ.PF ρ χ Fconst Tconst hβ₀)
                let y₀m : ChartState := ⟨β₀, K₀, familyH0 Φ.PF β₀ hβ₀ (αOf θ), k₀, 0⟩
                shootingY Φ.PF ρ χ sc Fconst Tconst y₀m hβ₀ = θ) →
              ∀ (θ : Fin 4 → ℝ) (_hθ : θ ∈ cube 4) (F T : ℝ → ℝ → ℝ) (τmax : ℝ)
                (y : ChartTraj) (s₁ : ℝ) (hβ0_eq : y.β 0 = β₀),
                let F₀ := familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ (αOf θ)
                let T₀ := familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ (αOf θ)
                ChartCtx ν ρ F₀ T₀ τmax F T y 0 s₁ →
                y.IsChartTrajOn' Φ.PF ρ χ Φ.β₁ K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
                y.K 0 = K₀ → y.h 0 = familyH0 Φ.PF β₀ hβ₀ (αOf θ) → y.τ 0 = 0 →
                y.k 0 = pinFnAt wPin ν β₀
                  ((y.state 0).remRu Φ.PF ρ χ F T (by change Φ.β₁ ≤ y.β 0; rw [hβ0_eq]; exact hβ₀))
                  ((y.state 0).remRv Φ.PF ρ χ F T (by change Φ.β₁ ≤ y.β 0; rw [hβ0_eq]; exact hβ₀)) →
                (∀ hβ : Φ.β₁ ≤ y.β 0, TubeP1_P5On Φ.PF ρ χ sc F T y (Icc 0 s₁) 0 hβ) := by
  obtain ⟨ε, hε, h⟩ := rc9_initialstate_headline
  refine ⟨ε, hε, fun {ν} h1 h2 {wPin} hw => ⟨(h h1 h2 hw).1, fun Φ ρ C χ => ?_⟩⟩
  exact initial_tube_of_initialstate Φ.PF ρ C χ ((h h1 h2 hw).2 Φ ρ C χ)

end ThermoBlowup.Dyn.Final
