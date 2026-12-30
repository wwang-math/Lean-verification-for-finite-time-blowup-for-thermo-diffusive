/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track T (Part 4b): Assembly — T2 (`ct17_norms_final`) & T3 (`uc8_initial_final`)

Combines:
- T1 (`FinT3.ct17_transfer_diff_final`),
- T2 (`FinK5.ct17_norms_final`),
- T3 modular `_of` (`FinT4a.uc8_initial_negligible_C_final_of`, `FinT4a.uc8_initial_uniform_final_of`),
- Track K (`FinK5`, `FinK7`, `FinK8a`),
into:
1. `ct17_norms_final : ct17_norms Φ.PF C` (T2),
2. `uc8_initial_final_of : uc8_initial_final_statement PF ρ` (T3 modular),
3. `uc8_initial_negligible_C_final`, `uc8_initial_uniform_final`,
   `uc8_initial_final : uc8_initial_final_statement Φ.PF ρ` (T3 from `KernelWindow wPin ε` + `hν`),
4. `uc8_initial_negligible_C_final_at_kernelEpsStar`, `uc8_initial_uniform_final_at_kernelEpsStar`,
   `uc8_initial_final_at_kernelEpsStar : uc8_initial_final_statement Φ.PF ρ`
   (T3 specialized at `K.kernelEpsStar` via `K.kernelWindow_at_kernelEpsStar Φ.hwPin`).
-/
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinT3
import ThermoBlowup.FinT4a
import ThermoBlowup.FinK5
import ThermoBlowup.FinK7
import ThermoBlowup.FinK8a

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.T

/-! ### Section 1: T2 — `ct17_norms` for `Φ.PF` -/

/-- **Track T Deliverable T2 (`ct17_norms` for `Φ.PF`, `FinStmt1.lean`, N17 part (1))**:
`‖(-F_a, 1)‖_𝒴 ≤ N P`, `‖F_a‖_{X²} ≤ N √P`, `‖F_a‖_{Y₀} ≤ N P`. Valid on all of `canonEpsStar`. -/
theorem ct17_norms_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData) :
    ct17_norms Φ.PF C :=
  K.ct17_norms_final Φ C

/-! ### Section 2: T3 — Modular `uc8:initial` (`uc8_initial_final_of`) -/

/-- **Modular repaired Lemma `uc8:initial` (`uc8_initial_final_statement PF ρ`, `FinStmt2.lean`,
SEAMS S7/S12, paper line 28453)**:
takes the split & repaired Round 12 inputs (`ct17_norms`, `ct17_moments_final`,
`ct17_transfer_diff` in the paper's cut order, `ct17_negligible_final`, and
`fimiv7_identification_final_statement`) as explicit hypotheses. -/
theorem uc8_initial_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : ∀ C, fimiv7_identification_final_statement PF C)
    (hfive : Dyn.VIIB.Need.frozenallv4_five PF)
    (hnorms : ∀ C, ct17_norms PF C)
    (hmom : ∀ C, ct17_moments_final PF C)
    (htr : ∀ Htarget : ℝ, 0 ≤ Htarget →
      ∃ Ktr : ℝ, 0 < Ktr ∧ ∀ C : CutsData, C.H ≤ Htarget → Ktr ≤ C.Kin → ct17_transfer_diff PF C)
    (hneg : ∀ C, ct17_negligible_final PF C) :
    uc8_initial_final_statement PF ρ := by
  intro hν23 hν1 hρ hpν M₀ Ng Np ch Cf cf ηh Htarget hch hCf hcf hHt
  obtain ⟨Kstar, hKstar, hC⟩ :=
    uc8_initial_uniform_final_of PF ρ hspec hident hfive hnorms hmom htr hneg
      hν23 hν1 hρ hpν Np ch Cf cf ηh Htarget hch hCf hcf hHt
  refine ⟨Kstar, hKstar, fun C hCH hCK => ?_⟩
  obtain ⟨c, N, hc, hMN⟩ := hC C hCH hCK
  obtain ⟨βstar, hβ, hall⟩ := hMN M₀ Ng
  exact ⟨c, N, βstar, hc, hβ, fun y s₀ s₁ hPath hβ₀ hβm hH1 hProf hQ hβ₀m s hs hβs =>
    hall y s₀ s₁ hPath hβ₀ hβm hH1 hProf hQ hβ₀m s hs hβs⟩

/-! ### Section 3: T3 — Fully Instantiated `uc8:initial` for `Φ.PF` from `KernelWindow` -/

/-- **Instantiated negligible initial-field bound for arbitrary `C : CutsData`**
(no `Kstar ≤ C.Kin` needed; for Track B `uc8:ambient`), discharged from `KernelWindow wPin ε`. -/
theorem uc8_initial_negligible_C_final {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (ρ : ℕ) (C : CutsData)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (M₀ Ng : PosPoly) :
    ∃ (c_neg : ℝ) (N_neg : PosPoly) (βneg : ℝ), 0 < c_neg ∧ Φ.β₁ ≤ βneg ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        βneg ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ s₁, Φ.β₁ ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : Φ.β₁ ≤ y.β s,
          ∀ (ρu ρv : ℝ → ℝ), IsNegligible' Φ.PF C (y.β s₀) ρu ρv →
            let a₀ := refA ν (y.β s₀)
            let P₀ := refP ν (y.β s₀)
            let as := refA ν (y.β s)
            let Ss := Φ.PF.five (y.β s) hβs
            let out := Ss.augSemigroup (s - s₀)
              (Ss.projStable ((R10.toLpOU as (fun x => (ρu x : ℂ)),
                R10.toLpOU as (fun x => (ρv x : ℂ))), (0 : ℂ)))
            Ss.augYNorm C.M out + ‖out.1‖ ≤
              N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c_neg * a₀ * (s - s₀))) :=
  uc8_initial_negligible_C_final_of Φ.PF ρ C
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (K.fimiv7_identification_final Φ hker hν C)
    (ct17_norms_final Φ C)
    (hker.ct17Negl hν C)
    hν23 hν1 hρ hpν M₀ Ng

/-- **Instantiated uniform-in-`(M₀, Ng)` Lemma `uc8:initial` for `Φ.PF`** (for Track B `uc8:ambient`),
discharged from `KernelWindow wPin ε` + `hν : ν⁻¹ < 1 + ε`. -/
theorem uc8_initial_uniform_final {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (ρ : ℕ)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ)
    (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget) :
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ C : CutsData, C.H ≤ Htarget → Kstar ≤ C.Kin →
        ∃ (c : ℝ) (N : PosPoly), 0 < c ∧
          ∀ (M₀ Ng : PosPoly), ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
            ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
              ChartPathCtx ν ρ y s₀ s₁ →
              βstar ≤ y.β s₀ →
              (∀ s ∈ Icc s₀ s₁, Φ.β₁ ≤ y.β s) →
              ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
              (∀ s ∈ Icc s₀ s₁, ProfileHypH1_H9 ν (y.β s) C Np ch Cf cf ηh) →
              (∀ s ∈ Icc s₀ s₁, ∀ hβ : Φ.β₁ ≤ y.β s, ∀ j ∈ unstableModes,
                QualHypQ (Φ.PF.five (y.β s) hβ) j) →
              ∀ hβ₀ : Φ.β₁ ≤ y.β s₀, ∀ s ∈ Icc s₀ s₁, ∀ hβs : Φ.β₁ ≤ y.β s,
                let a₀ := refA ν (y.β s₀)
                let P₀ := refP ν (y.β s₀)
                let as := refA ν (y.β s)
                let Ps := refP ν (y.β s)
                let e₀ := (y.state s₀).speedE ν ρ
                let S₀ := Φ.PF.five (y.β s₀) hβ₀
                let Ss := Φ.PF.five (y.β s) hβs
                let t := s - s₀
                let embAug : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → AugSpace as := fun u v k =>
                  ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (k : ℂ))
                (∀ j ∈ frameModes,
                  let Φ0 := embAug
                    (fun x => S₀.phiU j x - S₀.kMode j * refFaU ν (y.β s₀) x)
                    (fun x => S₀.phiV j x - S₀.kMode j * refFaV ν (y.β s₀) x)
                    (S₀.kMode j)
                  let out := Ss.augSemigroup t (Ss.projStable Φ0)
                  let ϖj := frameVarpi ν (y.β s₀) (S₀.eig j) Np
                  Ss.augYNorm C.M out ≤
                    N.eval a₀ * ϖj * e₀ * P₀ * |S₀.pinCoeff j| * Real.exp (-(c * a₀ * t)) ∧
                  ‖out.1‖ ≤
                    N.eval a₀ * ϖj * e₀ * P₀ ^ 2 * |S₀.pinCoeff j| * Real.exp (-(c * a₀ * t))) ∧
                (let Φf := embAug
                    (fun x => S₀.phiU .fast x - S₀.kMode .fast * refFaU ν (y.β s₀) x)
                    (fun x => S₀.phiV .fast x - S₀.kMode .fast * refFaV ν (y.β s₀) x)
                    (S₀.kMode .fast)
                 let out := Ss.augSemigroup t (Ss.projStable Φf)
                 Ss.augYNorm C.M out ≤ N.eval a₀ * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
                 ‖out.1‖ ≤ N.eval a₀ * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t))) ∧
                (let pair0 := embAug (fun x => -(refFaU ν (y.β s₀) x))
                    (fun x => -(refFaV ν (y.β s₀) x)) 1
                 let out := Ss.augSemigroup t (Ss.projStable pair0)
                 Ss.augYNorm C.M out ≤
                   N.eval a₀ * P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) ∧
                 ‖out.1‖ ≤
                   N.eval a₀ * √P₀ *
                     (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t)))) ∧
                (∀ (ρu ρv : ℝ → ℝ), IsNegligible' Φ.PF C (y.β s₀) ρu ρv →
                  let out := Ss.augSemigroup t (Ss.projStable (embAug ρu ρv 0))
                  Ss.augYNorm C.M out + ‖out.1‖ ≤
                    N.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t))) :=
  uc8_initial_uniform_final_of Φ.PF ρ
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (fun C => K.fimiv7_identification_final Φ hker hν C)
    (K.frozenallv4_five_final Φ)
    (fun C => ct17_norms_final Φ C)
    (fun C => hker.ct17Moments hν C)
    (fun H hH => ct17_transfer_diff_final Φ H hH)
    (fun C => hker.ct17Negl hν C)
    hν23 hν1 hρ hpν Np ch Cf cf ηh Htarget hch hCf hcf hHt

/-- **Headline Track T Deliverable T3 (`uc8_initial_final`, `FinStmt2.lean`, paper line 28453)**:
fully instantiated repaired Lemma `uc8:initial` for `Φ.PF`, discharged from any
`hker : KernelWindow wPin ε` and `hν : ν⁻¹ < 1 + ε`. -/
theorem uc8_initial_final {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (ρ : ℕ) :
    uc8_initial_final_statement Φ.PF ρ :=
  uc8_initial_final_of Φ.PF ρ
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (fun C => K.fimiv7_identification_final Φ hker hν C)
    (K.frozenallv4_five_final Φ)
    (fun C => ct17_norms_final Φ C)
    (fun C => hker.ct17Moments hν C)
    (fun H hH => ct17_transfer_diff_final Φ H hH)
    (fun C => hker.ct17Negl hν C)

/-! ### Section 4: Specializations at Track K's concrete `K.kernelEpsStar` -/

/-- `uc8_initial_negligible_C_final` specialized at `K.kernelEpsStar`. -/
theorem uc8_initial_negligible_C_final_at_kernelEpsStar {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    (ρ : ℕ) (C : CutsData)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (M₀ Ng : PosPoly) :
    ∃ (c_neg : ℝ) (N_neg : PosPoly) (βneg : ℝ), 0 < c_neg ∧ Φ.β₁ ≤ βneg ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        βneg ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ s₁, Φ.β₁ ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : Φ.β₁ ≤ y.β s,
          ∀ (ρu ρv : ℝ → ℝ), IsNegligible' Φ.PF C (y.β s₀) ρu ρv →
            let a₀ := refA ν (y.β s₀)
            let P₀ := refP ν (y.β s₀)
            let as := refA ν (y.β s)
            let Ss := Φ.PF.five (y.β s) hβs
            let out := Ss.augSemigroup (s - s₀)
              (Ss.projStable ((R10.toLpOU as (fun x => (ρu x : ℂ)),
                R10.toLpOU as (fun x => (ρv x : ℂ))), (0 : ℂ)))
            Ss.augYNorm C.M out + ‖out.1‖ ≤
              N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c_neg * a₀ * (s - s₀))) :=
  uc8_initial_negligible_C_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν ρ C
    hν23 hν1 hρ hpν M₀ Ng

/-- `uc8_initial_uniform_final` specialized at `K.kernelEpsStar`. -/
theorem uc8_initial_uniform_final_at_kernelEpsStar {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar) (ρ : ℕ)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ)
    (hch : 0 < ch) (hCf : 0 < Cf) (hcf : 0 < cf) (hHt : 0 ≤ Htarget) :
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ C : CutsData, C.H ≤ Htarget → Kstar ≤ C.Kin →
        ∃ (c : ℝ) (N : PosPoly), 0 < c ∧
          ∀ (M₀ Ng : PosPoly), ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
            ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
              ChartPathCtx ν ρ y s₀ s₁ →
              βstar ≤ y.β s₀ →
              (∀ s ∈ Icc s₀ s₁, Φ.β₁ ≤ y.β s) →
              ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
              (∀ s ∈ Icc s₀ s₁, ProfileHypH1_H9 ν (y.β s) C Np ch Cf cf ηh) →
              (∀ s ∈ Icc s₀ s₁, ∀ hβ : Φ.β₁ ≤ y.β s, ∀ j ∈ unstableModes,
                QualHypQ (Φ.PF.five (y.β s) hβ) j) →
              ∀ hβ₀ : Φ.β₁ ≤ y.β s₀, ∀ s ∈ Icc s₀ s₁, ∀ hβs : Φ.β₁ ≤ y.β s,
                let a₀ := refA ν (y.β s₀)
                let P₀ := refP ν (y.β s₀)
                let as := refA ν (y.β s)
                let Ps := refP ν (y.β s)
                let e₀ := (y.state s₀).speedE ν ρ
                let S₀ := Φ.PF.five (y.β s₀) hβ₀
                let Ss := Φ.PF.five (y.β s) hβs
                let t := s - s₀
                let embAug : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → AugSpace as := fun u v k =>
                  ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (k : ℂ))
                (∀ j ∈ frameModes,
                  let Φ0 := embAug
                    (fun x => S₀.phiU j x - S₀.kMode j * refFaU ν (y.β s₀) x)
                    (fun x => S₀.phiV j x - S₀.kMode j * refFaV ν (y.β s₀) x)
                    (S₀.kMode j)
                  let out := Ss.augSemigroup t (Ss.projStable Φ0)
                  let ϖj := frameVarpi ν (y.β s₀) (S₀.eig j) Np
                  Ss.augYNorm C.M out ≤
                    N.eval a₀ * ϖj * e₀ * P₀ * |S₀.pinCoeff j| * Real.exp (-(c * a₀ * t)) ∧
                  ‖out.1‖ ≤
                    N.eval a₀ * ϖj * e₀ * P₀ ^ 2 * |S₀.pinCoeff j| * Real.exp (-(c * a₀ * t))) ∧
                (let Φf := embAug
                    (fun x => S₀.phiU .fast x - S₀.kMode .fast * refFaU ν (y.β s₀) x)
                    (fun x => S₀.phiV .fast x - S₀.kMode .fast * refFaV ν (y.β s₀) x)
                    (S₀.kMode .fast)
                 let out := Ss.augSemigroup t (Ss.projStable Φf)
                 Ss.augYNorm C.M out ≤ N.eval a₀ * e₀ * P₀ * Real.exp (-(c * a₀ * t)) ∧
                 ‖out.1‖ ≤ N.eval a₀ * e₀ * P₀ ^ 2 * Real.exp (-(c * a₀ * t))) ∧
                (let pair0 := embAug (fun x => -(refFaU ν (y.β s₀) x))
                    (fun x => -(refFaV ν (y.β s₀) x)) 1
                 let out := Ss.augSemigroup t (Ss.projStable pair0)
                 Ss.augYNorm C.M out ≤
                   N.eval a₀ * P₀ * (Real.exp (-(Ps * t)) + e₀ * Real.exp (-(c * a₀ * t))) ∧
                 ‖out.1‖ ≤
                   N.eval a₀ * √P₀ *
                     (Real.exp (-(Ps * t)) + e₀ * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c * a₀ * t)))) ∧
                (∀ (ρu ρv : ℝ → ℝ), IsNegligible' Φ.PF C (y.β s₀) ρu ρv →
                  let out := Ss.augSemigroup t (Ss.projStable (embAug ρu ρv 0))
                  Ss.augYNorm C.M out + ‖out.1‖ ≤
                    N.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t))) :=
  uc8_initial_uniform_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν ρ
    hν23 hν1 hρ hpν Np ch Cf cf ηh Htarget hch hCf hcf hHt

/-- `uc8_initial_final` specialized at `K.kernelEpsStar`. -/
theorem uc8_initial_final_at_kernelEpsStar {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar) (ρ : ℕ) :
    uc8_initial_final_statement Φ.PF ρ :=
  uc8_initial_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν ρ

end ThermoBlowup.Dyn.Final.T
