/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 9d): Assembly of D2 Part 1 (`trajsourcev6_sharpX_part1_of`)

Assembles all 17 sharp-`X²` causal rows (`FinD8a`: A1–A4; `FinD8b`: A6–A9, B1–B2;
`FinD9a`: C1–C3; `FinD9b`: C4–C5, D) with the 16-row decomposition & uniform `X²` envelope
(`FinD9c.sharpX_HJ_decomposition`) and `FinD7.causalKernel_eq_splitKernel_of_le` to prove the
complete sharp `X²` causal bound and `pairFormDomain` membership on `Icc s₀ s` for every
`s ∈ Ioo s₀ s₁`.
-/
import ThermoBlowup.FinD8a
import ThermoBlowup.FinD8b
import ThermoBlowup.FinD9a
import ThermoBlowup.FinD9b
import ThermoBlowup.FinD9c

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

private lemma integrableOn_finset_sum_d {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set ℝ} (F : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ F, IntegrableOn (f i) S) :
    IntegrableOn (fun t => ∑ i ∈ F, f i t) S := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_d {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : Set ℝ} (F : Finset ι)
    (f : ι → ℝ → E) (hf : ∀ i ∈ F, IntegrableOn (f i) S) :
    (∫ t in S, ∑ i ∈ F, f i t) = ∑ i ∈ F, ∫ t in S, f i t := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | @insert k s hks ih =>
    have hk := hf k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, IntegrableOn (f i) S := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hks]
    rw [integral_add hk (integrableOn_finset_sum_d s f hs), ih hs]

set_option maxHeartbeats 2400000 in
/-- **D2 Part 1: Sharp `X²` causal integral bound & `pairFormDomain` membership**
for `intOut = ∫ t in Icc s₀ s, Ss.causalKernel (s - t) (frozenForcingF' ...)` at every
`s ∈ Ioo s₀ s₁`, taking ONLY literal true cross-track propositions as hypotheses. -/
theorem trajsourcev6_sharpX_part1_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hDiff : trajsourcev6_difference_final_statement PF ρ C)
    (hBurn : fimiv7_allpairinterface_final_statement PF ρ C χ)
    (hphase : fimiv7_phase_statement' PF ρ C χ)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hP32 : fimiv7_P32_statement' PF ρ C χ)
    (hnorms : ct17_norms PF C)
    (hC1 : Need.mode_classical_C1 PF)
    (hEig : Need.frozenallv4_eig_loc PF)
    (hKer : Dyn.VIIB.Need.frozenallv4_kernel PF)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 PF C) :
    2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
    ∀ (M₀ Ng Nδ Nn Ncut : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
      0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
      ∃ (Nsharp : PosPoly) (βsharp : ℝ), βmin ≤ βsharp ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βsharp ≤ y.β s₀ →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
          CutResSmallOn' ν ρ C χ H' Ncut F T y (Icc s₀ s₁) s₀ s₁ →
          ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
          SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
          ∀ s ∈ Ioo s₀ s₁, ∀ hβs : βmin ≤ y.β s,
            let ys := y.state s
            let as := refA ν (y.β s)
            let Ps := refP ν (y.β s)
            let es := ys.speedE ν ρ
            let μs := ys.mu ν
            let Δs := deltaScale M₀ ρ as (y.β s)
            let calS := ambientS Ps Δs
            let Ds := PF.coupled (y.β s) hβs
            let Ss := PF.five (y.β s) hβs
            let Js := y.factorJ ν ρ s₀ s
            let fCausal : ℝ → AugSpace as := fun t =>
              if ht : βmin ≤ y.β t then
                Ss.causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs ht)
              else 0
            let intOut : AugSpace as := ∫ t in Icc s₀ s, fCausal t
            R10.pairFormDomain Ds.ha intOut.1 ∧
            Js * ‖intOut.1‖ ≤
              Nsharp.eval as *
                (Ps ^ (-(1 / 2 : ℝ)) + Ps ^ (pExp ρ - 2) + (es + μs) * √Ps + μs +
                  Ps ^ (-H') / calS) * sp.frakC as * calS := by
  intro hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  -- Invoke all 15 sharp row theorems + `sharpX_HJ_decomposition`
  obtain ⟨N_A1, β_A1, hβA1_min, hA1⟩ :=
    sharpX_row_A1 PF C hThm hOp hphase hpinned hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_A2a, β_A2a, _, hA2a⟩ :=
    sharpX_row_A2a PF C hThm hBurn hOp hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_A2b, β_A2b, _, hA2b⟩ :=
    sharpX_row_A2b PF C hThm hOp hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_A3, β_A3, _, hA3⟩ :=
    sharpX_row_A3 PF C hThm hOp hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_A4, β_A4, _, hA4⟩ :=
    sharpX_row_A4 PF C hThm hOp hP32 hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_A6, β_A6, _, hA6⟩ :=
    sharpX_row_A6 PF C hThm hOp hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_A7, β_A7, _, hA7⟩ :=
    sharpX_row_A7 PF C hThm hOp hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_A8, β_A8, _, hA8⟩ :=
    sharpX_row_A8 PF C hThm hOp hEig hKer hnorms hphase hcols hraw hcr hFaRows hFaDiff hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_A9, β_A9, _, hA9⟩ :=
    sharpX_row_A9 PF C hThm hOp hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_B, β_B, _, hB⟩ :=
    sharpX_rows_B PF C hThm hOp hcols hraw hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_C1, β_C1, _, hC1_row⟩ :=
    sharpX_row_C1 PF C hDiff hcols hraw hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_C2, β_C2, _, hC2⟩ :=
    sharpX_row_C2 PF C hThm hcols hraw hOp hcr hFaRows hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_C3, β_C3, _, hC3⟩ :=
    sharpX_row_C3 PF C hcols hraw hcr hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_C45, β_C45, _, hC45⟩ :=
    sharpX_rows_C4_C5 PF C hThm hcols hraw hOp hcr hFaRows hFaDiff hP34 hν1 hν2 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  obtain ⟨N_D, β_D, _, hD⟩ :=
    sharpX_row_D PF C hcols hC1 hν1 hν2 hρ hpν hχ M₀ Ng H' sp hH'
  obtain ⟨β_dec, _, hdec⟩ :=
    sharpX_HJ_decomposition PF C hBurn hphase hpinned hcols hraw hcr hP34 hρ hpν hχ M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' sp hCstar hS0 hCcap hH'
  let N_HJ : PosPoly :=
    ((((N_A1.add N_A2a).add (N_A2b.add N_A3)).add ((N_A4.add N_A6).add (N_A7.add N_A8))).add
      ((N_A9.add (N_B.add N_B)).add ((N_C1.add N_C2).add (N_C3.add (N_C45.add N_C45)))))
  let Nsharp : PosPoly := N_HJ.add N_D
  let βsharp : ℝ :=
    max (max (max (max β_A1 β_A2a) (max β_A2b β_A3)) (max (max β_A4 β_A6) (max β_A7 β_A8)))
      (max (max (max β_A9 β_B) (max β_C1 β_C2)) (max (max β_C3 β_C45) (max β_D β_dec)))
  have hβsharp_min : βmin ≤ βsharp :=
    hβA1_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nsharp, βsharp, hβsharp_min, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hcut hH3 hST s hs hβs => ?_⟩
  have hs_cc : s ∈ Icc s₀ s₁ := ⟨hs.1.le, hs.2.le⟩
  have hsub : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2.le
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βsharp ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβsharp_min.trans (hβ_ge t ht)
  let as := refA ν (y.β s); let Ps := refP ν (y.β s)
  let Δs := deltaScale M₀ ρ as (y.β s); let calS := ambientS Ps Δs
  let Ds := PF.coupled (y.β s) hβs; let Ss := PF.five (y.β s) hβs
  let Js := y.factorJ ν ρ s₀ s
  have hJs0 : 0 < Js := Real.exp_pos _
  -- Instantiate all 17 sharp rows + 16-row decomposition at `s ∈ Icc s₀ s₁`
  have rA1 := hA1 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rA2a := hA2a F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rA2b := hA2b F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rA3 := hA3 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rA4 := hA4 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rA6 := hA6 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rA7 := hA7 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rA8 := hA8 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rA9 := hA9 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hcut hH3 hST s hs_cc hβs
  have rB := hB F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rC1 := hC1_row F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rC2 := hC2 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rC3 := hC3 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rC45 := hC45 F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hST s hs_cc hβs
  have rD := hD F₀ T₀ F T τmax y s₀ s₁ hctx ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH3 hST s hs_cc hβs
  obtain ⟨hgHJ_m, ⟨M_HJ, hgHJ_bd⟩, hgHJ_eq⟩ :=
    hdec F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hcut hH3 hST s hs_cc hβs
  -- Bundle the 16 non-pair rows + their sharp `X²` bounds on `Icc s₀ s`
  let rows : Fin 16 → ℝ → AugSpace as := sharpX_HJRows PF ρ χ F T y s₀ s₁ s hβs
  let Nrow : Fin 16 → PosPoly :=
    fin16 N_A1 N_A2a N_A2b N_A3 N_A4 N_A6 N_A7 N_A8 N_A9 N_B N_B N_C1 N_C2 N_C3 N_C45 N_C45
  have hrow_all : ∀ k : Fin 16,
      IntegrableOn (rows k) (Icc s₀ s) ∧
      IntegrableOn (fun t => ‖(rows k t).1‖) (Icc s₀ s) ∧
      (∫ t in Icc s₀ s, ‖(rows k t).1‖) ≤ (Nrow k).eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
    intro k; fin_cases k <;> simp only [rows, Nrow, sharpX_HJRows, fin16]
    · exact rA1
    · exact rA2a
    · exact rA2b
    · exact rA3
    · exact rA4
    · exact rA6
    · exact rA7
    · exact rA8
    · exact rA9
    · exact rB.1
    · exact rB.2
    · exact rC1
    · exact rC2
    · exact rC3
    · exact rC45.1
    · exact rC45.2
  -- Define `fCausal`, `fInt`, `fHJ`, `fHJ_sum`, `fD`
  let gHJ : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ s₁) s₀ t ht x +
        defectJstU PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs ht x
      let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ s₁) s₀ t ht x +
        defectJstV PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs ht x
      ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
    else 0
  let fHJ : ℝ → AugSpace as := fun t => Ss.splitKernel (s - t) (gHJ t)
  let fHJ_sum : ℝ → AugSpace as := fun t => ∑ k : Fin 16, rows k t
  let fD : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let Est := pairDefectE PF ρ χ F T y s₀ s t ht
      Ss.splitKernel (s - t) (-((Est : ℝ) : ℂ) • refColAt ν (y.β s) as, (Est : ℂ))
    else 0
  let fInt : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      Ss.splitKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs ht)
    else 0
  let fCausal : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      Ss.causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs ht)
    else 0
  have hfCausal_eq : ∀ t ∈ Icc s₀ s, fCausal t = fInt t := fun t ht => by
    have hβt := hβ_min t (hsub ht)
    dsimp only [fCausal, fInt]
    rw [dite_eq_left hβt, dite_eq_left hβt]
    exact causalKernel_eq_splitKernel_of_le Ss ht.2 _
  have hfHJ_smul : ∀ t ∈ Icc s₀ s, fHJ t = ((Js⁻¹ : ℝ) : ℂ) • fHJ_sum t := fun t ht => by
    have h1 := hgHJ_eq t (hsub ht)
    have h2 : ((Js⁻¹ : ℝ) : ℂ) • (((Js : ℝ) : ℂ) • fHJ t) = fHJ t := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hJs0.ne', Complex.ofReal_one, one_smul]
    rw [← h2]; exact congrArg (((Js⁻¹ : ℝ) : ℂ) • ·) h1
  have hfInt_eq : ∀ t ∈ Icc s₀ s, fInt t = fHJ t + fD t := fun t ht => by
    have hβt := hβ_min t (hsub ht)
    dsimp only [fInt, fHJ, gHJ, fD]
    rw [dite_eq_left hβt, dite_eq_left hβt, dite_eq_left hβt]
    have hsplit : frozenForcingF' PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs hβt =
        ((R10.toLpOU as (fun x => ((dividedH_u' PF ρ χ F T y (Icc s₀ s₁) s₀ t hβt x + defectJstU PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs hβt x : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((dividedH_v' PF ρ χ F T y (Icc s₀ s₁) s₀ t hβt x + defectJstV PF ρ χ F T y (Icc s₀ s₁) s₀ s t hβs hβt x : ℝ) : ℂ))), 0) +
        (-((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • refColAt ν (y.β s) as, (pairDefectE PF ρ χ F T y s₀ s t hβt : ℂ)) :=
      Prod.ext (by unfold frozenForcingF'; dsimp only; rw [sub_eq_add_neg, neg_smul]; rfl) (by unfold frozenForcingF'; simp)
    rw [hsplit, splitKernel_add]
  -- Integrability on `Icc s₀ s`
  have hfHJ_sum_int : IntegrableOn fHJ_sum (Icc s₀ s) :=
    integrableOn_finset_sum_d Finset.univ rows fun k _ => (hrow_all k).1
  have hfHJ_int : IntegrableOn fHJ (Icc s₀ s) := by
    have hsm : IntegrableOn (fun t => ((Js⁻¹ : ℝ) : ℂ) • fHJ_sum t) (Icc s₀ s) :=
      Integrable.smul (((Js⁻¹ : ℝ)) : ℂ) hfHJ_sum_int
    exact hsm.congr_fun (fun t ht => (hfHJ_smul t ht).symm) measurableSet_Icc
  have hfD_int : IntegrableOn fD (Icc s₀ s) := rD.1
  let intHJ : AugSpace as := ∫ t in Icc s₀ s, fHJ t
  let intHJ_sum : AugSpace as := ∫ t in Icc s₀ s, fHJ_sum t
  let intD : AugSpace as := ∫ t in Icc s₀ s, fD t
  let intOut : AugSpace as := ∫ t in Icc s₀ s, fCausal t
  have hintHJ_dom : R10.pairFormDomain Ds.ha intHJ.1 :=
    splitKernel_integral_mem_pairFormDomain Ss hs.1 ⟨hs.1.le, le_rfl⟩ (hgHJ_m.mono_set hsub)
      (fun t ht => hgHJ_bd t (hsub ht)) hfHJ_int
  have hintHJ_eq_smul : intHJ = ((Js⁻¹ : ℝ) : ℂ) • intHJ_sum := by
    dsimp only [intHJ, intHJ_sum]
    rw [setIntegral_congr_fun measurableSet_Icc hfHJ_smul, integral_smul]
  have hintHJ_sum_eq : intHJ_sum = ((Js : ℝ) : ℂ) • intHJ := by
    rw [hintHJ_eq_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hJs0.ne', Complex.ofReal_one, one_smul]
  have hintOut_eq : intOut = intHJ + intD := by
    dsimp only [intOut, intHJ, intD]
    rw [setIntegral_congr_fun measurableSet_Icc hfCausal_eq,
      setIntegral_congr_fun measurableSet_Icc hfInt_eq, integral_add hfHJ_int hfD_int]
  have hNHJ_eq : (∑ k : Fin 16, (Nrow k).eval as) = N_HJ.eval as := by
    rw [sum_fin16]
    simp only [Nrow, N_HJ, fin16, PosPoly.eval_add]
    ring
  have hintHJ_sum_X : ‖intHJ_sum.1‖ ≤ N_HJ.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
    have hfst : intHJ_sum.1 = ∫ t in Icc s₀ s, (fHJ_sum t).1 :=
      (((ContinuousLinearMap.fst ℂ (H2Space as) ℂ).restrictScalars ℝ).integral_comp_comm hfHJ_sum_int).symm
    have h1 : ‖intHJ_sum.1‖ ≤ ∫ t in Icc s₀ s, ‖(fHJ_sum t).1‖ := by
      rw [hfst]; exact norm_integral_le_integral_norm _
    have hX_int : IntegrableOn (fun t => ‖(fHJ_sum t).1‖) (Icc s₀ s) :=
      (((ContinuousLinearMap.fst ℂ (H2Space as) ℂ).restrictScalars ℝ).integrable_comp hfHJ_sum_int).norm
    have htri : ∀ t, ‖(fHJ_sum t).1‖ ≤ ∑ k : Fin 16, ‖(rows k t).1‖ := fun t => by
      have heq : (fHJ_sum t).1 = ∑ k : Fin 16, (rows k t).1 := by
        dsimp only [fHJ_sum]; rw [Prod.fst_sum]
      rw [heq]; exact norm_sum_le _ _
    have h2 : (∫ t in Icc s₀ s, ‖(fHJ_sum t).1‖) ≤ ∑ k : Fin 16, ∫ t in Icc s₀ s, ‖(rows k t).1‖ := by
      have hA := integral_mono_ae hX_int
        (integrableOn_finset_sum_d Finset.univ (fun k t => ‖(rows k t).1‖) fun k _ => (hrow_all k).2.1)
        (Eventually.of_forall htri)
      rw [setIntegral_finset_sum_d Finset.univ (fun k t => ‖(rows k t).1‖) fun k _ => (hrow_all k).2.1] at hA; exact hA
    have h3 : (∑ k : Fin 16, ∫ t in Icc s₀ s, ‖(rows k t).1‖) ≤
        (∑ k : Fin 16, (Nrow k).eval as) * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => (hrow_all k).2.2
    rw [hNHJ_eq] at h3; exact h1.trans (h2.trans h3)
  have hNsh_eq : Nsharp.eval as = N_HJ.eval as + N_D.eval as := PosPoly.eval_add N_HJ N_D as
  refine ⟨?_, ?_⟩
  · -- (1) `R10.pairFormDomain Ds.ha intOut.1`
    change R10.pairFormDomain Ds.ha intOut.1
    rw [hintOut_eq, Prod.fst_add]
    exact hintHJ_dom.add rD.2.1
  · -- (2) Sharp `X²` bound `Js * ‖intOut.1‖ ≤ Nsharp.eval as * sharpCore * sp.frakC as * calS`
    have h1 : Js * ‖intOut.1‖ ≤ Js * ‖intHJ.1‖ + Js * ‖intD.1‖ := by
      rw [hintOut_eq, Prod.fst_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le intHJ.1 intD.1) hJs0.le
    have hHJ_X : Js * ‖intHJ.1‖ = ‖intHJ_sum.1‖ := by
      rw [hintHJ_sum_eq, Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs0]
    have hrD_X : Js * ‖intD.1‖ ≤ N_D.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS := rD.2.2
    have hcomb : Js * ‖intOut.1‖ ≤ Nsharp.eval as * sharpCore ν ρ M₀ H' (y.state s) * sp.frakC as * calS :=
      (h1.trans (add_le_add (hHJ_X.le.trans hintHJ_sum_X) hrD_X)).trans_eq (by rw [hNsh_eq]; ring)
    simpa only [sharpCore, state_a_eq, state_P_eq, state_mu_eq, state_β_eq] using hcomb

end ThermoBlowup.Dyn.Final.D
