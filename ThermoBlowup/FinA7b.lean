/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 7b): A4 Generic Final Assembly (`fimiv7_interior_final_of`)

Namespace: `ThermoBlowup.Dyn.Final.A`
-/
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinA5a
import ThermoBlowup.FinA5b
import ThermoBlowup.FinA6a
import ThermoBlowup.FinA6b
import ThermoBlowup.FinA7a2

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

private lemma integrableOn_finset_sum' {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set ℝ} (F : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ F, IntegrableOn (f i) S) :
    IntegrableOn (fun t => ∑ i ∈ F, f i t) S := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum' {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : Set ℝ} (F : Finset ι)
    (f : ι → ℝ → E) (hf : ∀ i ∈ F, IntegrableOn (f i) S) :
    (∫ t in S, ∑ i ∈ F, f i t) = ∑ i ∈ F, ∫ t in S, f i t := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | @insert k s hks ih =>
    have hk := hf k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, IntegrableOn (f i) S := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hks]
    rw [integral_add hk (integrableOn_finset_sum' s f hs), ih hs]

/-! ### 3. Final Theorem `#35 fimiv7:interior` (`fimiv7_interior_of`) -/

set_option maxHeartbeats 2400000 in
/-- **Delivered Theorem `#35 fimiv7:interior` (paper line 26625).**
Assembles all 17 rows (Group A: 9 rows, Group B: 2 rows, Group C: 5 rows, Group D: pair-defect
row + `kDeriv` atom) into the complete interior forcing estimate for `frozenForcingF'` on `Icc s₀ S`. -/
theorem fimiv7_interior_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hDiff : trajsourcev6_difference_final_statement PF ρ C)
    (hBurn : fimiv7_allpairinterface_final_statement PF ρ C χ)
    (hphase_stmt : fimiv7_phase_statement' PF ρ C χ)
    (hpair : Dyn.VIIA.fimiv7_pair_statement'' PF ρ C χ)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hnear_prep : filteredprepv6_nearby_statement' ν C)
    (hEig : Need.frozenallv4_eig_loc PF)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hchi_hot : Need.centralspacev4_hot PF C)
    (hcr : M.central_row_bounds_static PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 PF C) :
    fimiv7_interior_final_statement PF ρ C χ := by
  intro hρ hpν hχ M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  -- Invoke all 15 row theorems + `interior_HJ_decomposition` + `refA_facts_eventually`
  obtain ⟨N_A1, β_A1, hβA1_min, hA1⟩ :=
    interior_row_A1_final PF C hThm hpinned hcols hraw hphase_stmt hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A2a, β_A2a, _, hA2a⟩ :=
    interior_row_A2a_final PF C hThm hBurn hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A2b, β_A2b, _, hA2b⟩ :=
    interior_row_A2b_final PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A3, β_A3, _, hA3⟩ :=
    interior_row_A3_final PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A4, β_A4, _, hA4⟩ :=
    interior_row_A4_final PF C hThm hcols hraw hchi_hot hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A6, β_A6, _, hA6⟩ :=
    interior_row_A6_final PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A7, β_A7, _, hA7⟩ :=
    interior_row_A7_final PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A8, β_A8, _, hA8⟩ :=
    interior_row_A8_final PF C hThm hphase_stmt hcols hraw hnear_prep hEig hOp hcr hFaRows hFaDiff hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A9, β_A9, _, hA9⟩ :=
    interior_row_A9_final PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_B, β_B, _, hB⟩ :=
    interior_rows_B_final PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_C1, β_C1, _, hC1_row⟩ :=
    interior_row_C1_final PF C hDiff hcols hraw hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_C2, β_C2, _, hC2⟩ :=
    interior_row_C2_final PF C hThm hcols hraw hOp hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_C3, β_C3, _, hC3⟩ :=
    interior_row_C3_final PF C hcols hraw hcr hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_C45, β_C45, _, hC45⟩ :=
    interior_rows_C4_C5_final PF C hThm hcols hraw hOp hcr hFaRows hFaDiff hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_D, β_D, _, hD⟩ :=
    interior_row_D_final PF C hcols hpair hρ hpν hχ M₀ Ng H' tp hH'
  obtain ⟨β_dec, _, hdec⟩ :=
    interior_HJ_decomposition_final PF C hBurn hphase_stmt hpinned hcols hraw hcr hP34 hρ hpν hχ M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨β_F, _, hF⟩ := refA_facts_eventually
  -- Total `PosPoly` `Nθ = N_HJ + N_D` and threshold `βstar`
  let N_HJ : PosPoly :=
    ((((N_A1.add N_A2a).add (N_A2b.add N_A3)).add ((N_A4.add N_A6).add (N_A7.add N_A8))).add
      ((N_A9.add (N_B.add N_B)).add ((N_C1.add N_C2).add (N_C3.add (N_C45.add N_C45)))))
  let Nθ : PosPoly := N_HJ.add N_D
  set βstar : ℝ :=
    max (max (max (max β_A1 β_A2a) (max β_A2b β_A3)) (max (max β_A4 β_A6) (max β_A7 β_A8)))
      (max (max (max β_A9 β_B) (max β_C1 β_C2)) (max (max β_C3 β_C45) (max (max β_D β_dec) (max β_F 16))))
  have hβstar_min : βmin ≤ βstar :=
    hβA1_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nθ, βstar, hβstar_min, interiorTheta_tendsto_zero PF.hν1 PF.hν2 hρ hpν C.hKminus_pos hH' M₀ Nθ, ?_⟩
  intro F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hβ_min hH1 hH2 hH3 hTube hcut s hs hβs
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  set as := refA ν (y.β s); set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hJs0 : 0 < Js := Real.exp_pos _
  -- Instantiate all 17 row results + decomposition at `s`
  have rA1 := hA1 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA2a := hA2a F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA2b := hA2b F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA3 := hA3 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA4 := hA4 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA6 := hA6 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA7 := hA7 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA8 := hA8 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA9 := hA9 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube hcut s hs hβs
  have rB := hB F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rC1 := hC1_row F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rC2 := hC2 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rC3 := hC3 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rC45 := hC45 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rD := hD F₀ T₀ F T τmax y s₀ S hctx ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))) hH1 hH3 hTube s hs hβs
  obtain ⟨hgHJ_m, ⟨M_HJ, hgHJ_bd⟩, hgHJ_eq⟩ :=
    hdec F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))) hH1 hH2 hH3 hTube (fun t ht => (hcut t ht).2) s hs hβs
  -- Bundle the 16 rows + their polynomial bounds
  let rows : Fin 16 → ℝ → AugSpace as := interiorHJRows PF ρ χ F T y s₀ S s hβs
  let Nrow : Fin 16 → PosPoly :=
    fin16 N_A1 N_A2a N_A2b N_A3 N_A4 N_A6 N_A7 N_A8 N_A9 N_B N_B N_C1 N_C2 N_C3 N_C45 N_C45
  have hrow_all : ∀ k : Fin 16,
      IntegrableOn (rows k) (Icc s₀ S) ∧
      IntegrableOn (fun t => Ss.augYNorm C.M (rows k t)) (Icc s₀ S) ∧
      IntegrableOn (fun t => ‖(rows k t).1‖) (Icc s₀ S) ∧
      (∫ t in Icc s₀ S, Ss.augYNorm C.M (rows k t)) ≤ (Nrow k).eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs ∧
      (∫ t in Icc s₀ S, ‖(rows k t).1‖) ≤ (Nrow k).eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
    intro k; fin_cases k <;> simp only [rows, Nrow, interiorHJRows, fin16]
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
  -- Define `fInt`, `fHJ`, `fHJ_sum`, `fD`
  let gHJ : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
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
      Ss.splitKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
    else 0
  have hfHJ_smul : ∀ t ∈ Icc s₀ S, fHJ t = ((Js⁻¹ : ℝ) : ℂ) • fHJ_sum t := fun t ht => by
    have h1 := hgHJ_eq t ht
    have h2 : ((Js⁻¹ : ℝ) : ℂ) • (((Js : ℝ) : ℂ) • fHJ t) = fHJ t := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hJs0.ne', Complex.ofReal_one, one_smul]
    rw [← h2]; exact congrArg (((Js⁻¹ : ℝ) : ℂ) • ·) h1
  have hfInt_eq : ∀ t ∈ Icc s₀ S, fInt t = fHJ t + fD t := fun t ht => by
    have hβt := hβ_min t ht
    dsimp only [fInt, fHJ, gHJ, fD]
    rw [dite_eq_left hβt, dite_eq_left hβt, dite_eq_left hβt]
    have hsplit : frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt =
        ((R10.toLpOU as (fun x => ((dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x : ℝ) : ℂ))), 0) +
        (-((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • refColAt ν (y.β s) as, (pairDefectE PF ρ χ F T y s₀ s t hβt : ℂ)) :=
      Prod.ext (by unfold frozenForcingF'; dsimp only; rw [sub_eq_add_neg, neg_smul]; rfl) (by unfold frozenForcingF'; simp)
    rw [hsplit, splitKernel_add]
  -- Integrability of `fHJ_sum`, `fHJ`, `fInt`
  have hfHJ_sum_int : IntegrableOn fHJ_sum (Icc s₀ S) :=
    integrableOn_finset_sum' Finset.univ rows fun k _ => (hrow_all k).1
  have hfHJ_int : IntegrableOn fHJ (Icc s₀ S) := by
    have hsm : IntegrableOn (fun t => ((Js⁻¹ : ℝ) : ℂ) • fHJ_sum t) (Icc s₀ S) :=
      Integrable.smul (((Js⁻¹ : ℝ)) : ℂ) hfHJ_sum_int
    exact hsm.congr_fun (fun t ht => (hfHJ_smul t ht).symm) measurableSet_Icc
  have hfD_int : IntegrableOn fD (Icc s₀ S) := rD.1
  have hfInt_int : IntegrableOn fInt (Icc s₀ S) :=
    (hfHJ_int.add hfD_int).congr_fun (fun t ht => (hfInt_eq t ht).symm) measurableSet_Icc
  -- `pairFormDomain` of `intHJ`, `intHJ_sum`, `intD`, and a.e. `rows k t` / `fHJ_sum t`
  set intHJ : AugSpace as := ∫ t in Icc s₀ S, fHJ t
  set intHJ_sum : AugSpace as := ∫ t in Icc s₀ S, fHJ_sum t
  set intD : AugSpace as := ∫ t in Icc s₀ S, fD t
  set intOut : AugSpace as := ∫ t in Icc s₀ S, fInt t
  have hintHJ_dom : R10.pairFormDomain Ds.ha intHJ.1 :=
    splitKernel_integral_mem_pairFormDomain Ss hctx.s₀_lt_s₁ hs hgHJ_m hgHJ_bd hfHJ_int
  have hintHJ_eq_smul : intHJ = ((Js⁻¹ : ℝ) : ℂ) • intHJ_sum := by
    dsimp only [intHJ, intHJ_sum]
    rw [setIntegral_congr_fun measurableSet_Icc hfHJ_smul, integral_smul]
  have hintHJ_sum_eq : intHJ_sum = ((Js : ℝ) : ℂ) • intHJ := by
    rw [hintHJ_eq_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hJs0.ne', Complex.ofReal_one, one_smul]
  have hintHJ_sum_dom : R10.pairFormDomain Ds.ha intHJ_sum.1 := by
    rw [hintHJ_sum_eq]; exact hintHJ_dom.smul _
  have hintOut_eq : intOut = intHJ + intD := by
    dsimp only [intOut, intHJ, intD]
    rw [setIntegral_congr_fun measurableSet_Icc hfInt_eq, integral_add hfHJ_int hfD_int]
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst
    exact ht (by simp [sub_eq_zero.mp hst])
  have hrow_dom_ae : ∀ k : Fin 16, ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (rows k t).1 := fun k => by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    exact interiorHJRows_mem_pairFormDomain PF ρ χ F T y s₀ S s hβs k (hβ_min t ht) hne
  have hfHJ_sum_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      R10.pairFormDomain Ds.ha (fHJ_sum t).1 ∧ Ss.augYNorm C.M (fHJ_sum t) ≤ ∑ k : Fin 16, Ss.augYNorm C.M (rows k t) := by
    have hall : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), ∀ k : Fin 16, R10.pairFormDomain Ds.ha (rows k t).1 :=
      ae_all_iff.mpr hrow_dom_ae
    filter_upwards [hall] with t ht
    exact augYNorm_finset_sum_le Ss C.M Finset.univ (fun k => rows k t) fun k _ => ht k
  -- Bound `Ss.augYNorm C.M intHJ_sum` and `‖intHJ_sum.1‖` by `N_HJ.eval as * thetaCore * tp.frakC as * Δs` (and `× Ps`)
  have hNHJ_eq : (∑ k : Fin 16, (Nrow k).eval as) = N_HJ.eval as := by
    rw [sum_fin16]
    simp only [Nrow, N_HJ, fin16, PosPoly.eval_add]
    ring
  have hY_sum_int : IntegrableOn (fun t => Ss.augYNorm C.M (fHJ_sum t)) (Icc s₀ S) := by
    have hsum_int : IntegrableOn (fun t => ∑ k : Fin 16, Ss.augYNorm C.M (rows k t)) (Icc s₀ S) :=
      integrableOn_finset_sum' Finset.univ (fun k t => Ss.augYNorm C.M (rows k t)) fun k _ => (hrow_all k).2.1
    have hY_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
      (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfHJ_sum_int.aestronglyMeasurable
      (hfHJ_sum_dom_ae.mono fun _ h => h.1)
    refine hsum_int.mono' hY_m ?_
    filter_upwards [hfHJ_sum_dom_ae] with t ht
    rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]
    exact ht.2
  have hintHJ_sum_Y : Ss.augYNorm C.M intHJ_sum ≤ N_HJ.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
    have h1 := augYNorm_integral_le Ss C (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2])
      hfHJ_sum_int (hfHJ_sum_dom_ae.mono fun _ h => h.1) hintHJ_sum_dom hY_sum_int
    have h2 : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fHJ_sum t)) ≤
        ∑ k : Fin 16, ∫ t in Icc s₀ S, Ss.augYNorm C.M (rows k t) := by
      have hA := integral_mono_ae hY_sum_int
        (integrableOn_finset_sum' Finset.univ (fun k t => Ss.augYNorm C.M (rows k t)) fun k _ => (hrow_all k).2.1)
        (hfHJ_sum_dom_ae.mono fun _ h => h.2)
      rw [setIntegral_finset_sum' Finset.univ (fun k t => Ss.augYNorm C.M (rows k t)) fun k _ => (hrow_all k).2.1] at hA; exact hA
    have h3 : (∑ k : Fin 16, ∫ t in Icc s₀ S, Ss.augYNorm C.M (rows k t)) ≤
        (∑ k : Fin 16, (Nrow k).eval as) * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => (hrow_all k).2.2.2.1
    rw [hNHJ_eq] at h3; exact h1.trans (h2.trans h3)
  have hintHJ_sum_X : ‖intHJ_sum.1‖ ≤ N_HJ.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
    have hfst : intHJ_sum.1 = ∫ t in Icc s₀ S, (fHJ_sum t).1 :=
      (((ContinuousLinearMap.fst ℂ (H2Space as) ℂ).restrictScalars ℝ).integral_comp_comm hfHJ_sum_int).symm
    have h1 : ‖intHJ_sum.1‖ ≤ ∫ t in Icc s₀ S, ‖(fHJ_sum t).1‖ := by
      rw [hfst]; exact norm_integral_le_integral_norm _
    have hX_int : IntegrableOn (fun t => ‖(fHJ_sum t).1‖) (Icc s₀ S) :=
      (((ContinuousLinearMap.fst ℂ (H2Space as) ℂ).restrictScalars ℝ).integrable_comp hfHJ_sum_int).norm
    have htri : ∀ t, ‖(fHJ_sum t).1‖ ≤ ∑ k : Fin 16, ‖(rows k t).1‖ := fun t => by
      have heq : (fHJ_sum t).1 = ∑ k : Fin 16, (rows k t).1 := by
        dsimp only [fHJ_sum]; rw [Prod.fst_sum]
      rw [heq]; exact norm_sum_le _ _
    have h2 : (∫ t in Icc s₀ S, ‖(fHJ_sum t).1‖) ≤ ∑ k : Fin 16, ∫ t in Icc s₀ S, ‖(rows k t).1‖ := by
      have hA := integral_mono_ae hX_int
        (integrableOn_finset_sum' Finset.univ (fun k t => ‖(rows k t).1‖) fun k _ => (hrow_all k).2.2.1)
        (Eventually.of_forall htri)
      rw [setIntegral_finset_sum' Finset.univ (fun k t => ‖(rows k t).1‖) fun k _ => (hrow_all k).2.2.1] at hA; exact hA
    have h3 : (∑ k : Fin 16, ∫ t in Icc s₀ S, ‖(rows k t).1‖) ≤
        (∑ k : Fin 16, (Nrow k).eval as) * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => (hrow_all k).2.2.2.2
    rw [hNHJ_eq] at h3; exact h1.trans (h2.trans h3)
  -- Final assembly of `intOut = intHJ + intD` for both `augYNormWithDeriv` and `X²`!
  have hNθ_eq : Nθ.eval as = N_HJ.eval as + N_D.eval as := PosPoly.eval_add N_HJ N_D as
  set atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
  set kDerivD : ℂ := (Ps : ℂ) * Ss.ellCLM intD.1 + atomK'
  have hrD_Y : Js * Ss.augYNormWithDeriv C.M intD kDerivD ≤ N_D.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := rD.2.2.1
  have hrD_X : Js * ‖intD.1‖ ≤ N_D.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := rD.2.2.2
  have hθ_rew : interiorTheta ν ρ M₀ Nθ H' (y.state s) = (N_HJ.eval as + N_D.eval as) * thetaCore ν ρ M₀ H' (y.state s) := by
    rw [interiorTheta_eq_mul_thetaCore, state_a_eq, hNθ_eq]
  refine ⟨hfInt_int, ?_, ?_⟩
  · -- (1) `Js * Ss.augYNormWithDeriv C.M intOut kDeriv ≤ interiorTheta * tp.frakC as * Δs`
    have hkDeriv_eq : (Ps : ℂ) * Ss.ellCLM intOut.1 + atomK' = (Ps : ℂ) * Ss.ellCLM intHJ.1 + kDerivD := by
      rw [hintOut_eq, Prod.fst_add, map_add, mul_add]; dsimp only [kDerivD]; ring
    have hadd : Ss.augYNormWithDeriv C.M intOut ((Ps : ℂ) * Ss.ellCLM intOut.1 + atomK') ≤
        Ss.augYNorm C.M intHJ + Ss.augYNormWithDeriv C.M intD kDerivD := by
      rw [hkDeriv_eq, hintOut_eq]
      exact augYNormWithDeriv_add_le Ss C.M hintHJ_dom rD.2.1
    have hHJ_sc : Js * Ss.augYNorm C.M intHJ ≤ Ss.augYNorm C.M intHJ_sum := by
      have h1 := augYNormWithDeriv_mul_le_smul Ss C.M hJs0 ((Ps : ℂ) * Ss.ellCLM intHJ.1) hintHJ_dom
      have h2 : ((Js : ℝ) : ℂ) * ((Ps : ℂ) * Ss.ellCLM intHJ.1) = (Ps : ℂ) * Ss.ellCLM intHJ_sum.1 := by
        rw [hintHJ_sum_eq, Prod.smul_fst, map_smul, smul_eq_mul]; ring
      rw [← hintHJ_sum_eq, h2] at h1
      exact h1
    have hY_comb : Js * Ss.augYNormWithDeriv C.M intOut ((Ps : ℂ) * Ss.ellCLM intOut.1 + atomK') ≤
        Js * Ss.augYNorm C.M intHJ + Js * Ss.augYNormWithDeriv C.M intD kDerivD := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hadd hJs0.le
    change Js * Ss.augYNormWithDeriv C.M intOut ((Ps : ℂ) * Ss.ellCLM intOut.1 + atomK') ≤
      interiorTheta ν ρ M₀ Nθ H' (y.state s) * tp.frakC as * Δs
    exact (hY_comb.trans (add_le_add (hHJ_sc.trans hintHJ_sum_Y) hrD_Y)).trans_eq (by rw [hθ_rew]; ring)
  · -- (2) `Js * ‖intOut.1‖ ≤ interiorTheta * tp.frakC as * Ps * Δs`
    have h1 : Js * ‖intOut.1‖ ≤ Js * ‖intHJ.1‖ + Js * ‖intD.1‖ := by
      rw [hintOut_eq, Prod.fst_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le intHJ.1 intD.1) hJs0.le
    have hHJ_X : Js * ‖intHJ.1‖ = ‖intHJ_sum.1‖ := by
      rw [hintHJ_sum_eq, Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs0]
    change Js * ‖intOut.1‖ ≤ interiorTheta ν ρ M₀ Nθ H' (y.state s) * tp.frakC as * Ps * Δs
    exact (h1.trans (add_le_add (hHJ_X.le.trans hintHJ_sum_X) hrD_X)).trans_eq (by rw [hθ_rew]; ring)


end ThermoBlowup.Dyn.Final.A
