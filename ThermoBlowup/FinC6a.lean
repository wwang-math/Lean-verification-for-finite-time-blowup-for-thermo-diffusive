/-
  FinC6a.lean — Track C (C4 `rc9:closure` + C5 `TubeImpliesInputs` parts (2) & (3))

  Delivers:
  1. **C4 (`rc9_closure_final_statement'`)**:
     - `rc9_closure_final_statement'`: exact copy of `FinStmt2.rc9_closure_final_statement`
       adding ONLY the SEAM S12 initial-phase hypothesis `y.h s₀ = familyH0 PF β₀ hβ₀ α →`
       (matching `ClosureInputs_final'`).
     - `rc9_closure_final_of_inputs`: adapts `DynVIIC7.rc9_closure_of_adm` to
       `filteredprepv6_theorem_final_statement`, `fimiv7_cutprepared_final_statement`, and
       `ClosureInputs_final'`, yielding `CutResSmallOn'` with explicit `Ncut : PosPoly`.
     - `rc9_closure_final_of_hot` & `rc9_closure_final_exists_Kin`: proves
       `rc9_closure_final_statement' Φ.PF ρ C χ` taking ONLY Track F's
       `rc9_admissible_statement' Φ.PF ρ C χ` and paper-order cut lower bounds.
  2. **C5 Helper 1 (`finalData_tubeImpliesInputs_part2`)**:
     - Proves verbatim part (2) of `Dyn.VIIC.Need.TubeImpliesInputs Φ.PF ρ C χ`:
       `BddAbove` on `stripSet P C.M`, `AEStronglyMeasurable` and `L²(gw a)` integrability of
       `√(profEvalE ν y.β) * Wu` on `Ioi 0` for any continuous `F y.τ, T y.τ`.
  3. **C5 Helper 2 (`finalData_tubeImpliesInputs_part3`)**:
     - Proves verbatim part (3) of `Dyn.VIIC.Need.TubeImpliesInputs Φ.PF ρ C χ`:
       `|S.sigmaFn DVu DVv| ≤ Nσ(a) * (CD(a) + CG(a) + 1) * P^(-1/2) * Δ` directly from `(T9)`,
       and `|S.sigmaFn ((1 - χ(lam ·)) refFaU) ((1 - χ(lam ·)) refFaV)| ≤ P^(-C.H)`.
-/

import ThermoBlowup.FinC5
import ThermoBlowup.EnergyDomain
import ThermoBlowup.HighCoeffFamily

namespace ThermoBlowup.Dyn.Final.C

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final

/-! ### 1. C4: `rc9:closure` (`rc9_closure_final_statement'`, paper line 29981) -/

/-- **SEAM S12 repaired `FinStmt2.rc9_closure_final_statement`** (matching `ClosureInputs_final'`):
exact copy of `FinStmt2.rc9_closure_final_statement` adding ONLY `y.h s₀ = familyH0 PF β₀ hβ₀ α →`
after `y.τ s₀ = 0 →`. Discharged automatically inside `rc9_tubeimplies_final` via
`init_h_eq_familyH0_of_tube` (`FinC6.lean`). -/
def rc9_closure_final_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh →
  22 + 220 * (C.H + 10) ≤ C.Kin →
  IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (M₀ Pf Pamp Ng : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    ∃ (CD CP CG Nδ Nn Ncut : PosPoly) (Cstar S0 Ccap βstar : ℝ),
      0 < Cstar ∧ 4 ≤ S0 ∧ 0 < Ccap ∧ βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
          let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
          let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
          s₀ ≤ s₁ → s₁ ≤ s_ext → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
          y.h s₀ = familyH0 PF β₀ hβ₀ α →
          y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T s₀ (Icc s₀ s_ext) →
          TubeInputsTIOn PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ ∧
          CutResSmallOn' ν ρ C χ C.H Ncut F T y (Icc s₀ s_ext) s₀ s₁ ∧
          ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let Wu := ys.filtWu PF ρ χ F T hβ
            let Wv := ys.filtWv PF ρ χ F T hβ
            let Ru := ys.remRu PF ρ χ F T hβ
            let Rv := ys.remRv PF ρ χ F T hβ
            let DVu := dilOp (ys.cutVu ν ρ χ F)
            let DVv := dilOp (ys.cutVv ν ρ χ T)
            let DWu := dilOp Wu
            let DWv := dilOp Wv
            let xc := cutPoint (-C.K) P
            prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
              CD.eval a ∧
            (∀ x ≥ 0, |DWu x| + |DWv x| ≤ CD.eval a * P * Δ * (1 + x) ^ 4) ∧
            (∀ x ≥ 0, |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ CP.eval a * P * Δ * (1 + x) ^ 2) ∧
            (∀ x ≥ cutPoint C.Kin P,
              P ^ C.H * (1 + x) ^ (-C.Jsp) * (|Wu x| + |Ru x|) ≤ CP.eval a * P * Δ) ∧
            (∀ x ∈ Icc 0 xc,
              |DVu x| ≤ CG.eval a * ys.mu ν * P * Δ / gwNu a ν x ∧
              |DVv x| ≤ CG.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
            (∀ x ≥ xc, |DVu x| + |DVv x| ≤ CG.eval a * P * Δ * (1 + x) ^ 4)

private lemma two_mul_pExp_lt_H_C6 {ν : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 2 / 3 < ν) (hpL : pExp ρ < ν⁻¹) : 2 * pExp ρ < C.H := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hinv : ν⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hν0 (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hν1]
  linarith only [hpL, hinv, C.hH]

private lemma scaled_fuel_cap_C6 {ν Cbd Kminus β K Fval : ℝ}
    (hν : 0 < ν) (hKm : 0 < Kminus) (hβ : 0 < β)
    (hK : Kminus / 2 ≤ K) (hF0 : 0 ≤ Fval) (hF : Fval ≤ Cbd) :
    (β / K) * ν * Fval ≤ (2 * ν * Cbd / Kminus) * β := by
  have hK0 : 0 < K := by linarith only [hKm, hK]
  have hinv : K⁻¹ ≤ 2 / Kminus := by
    rw [le_div_iff₀ hKm]
    have h1 : K⁻¹ * Kminus ≤ K⁻¹ * (2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK]) (inv_nonneg.mpr hK0.le)
    have h2 : K⁻¹ * (2 * K) = 2 := by field_simp [hK0.ne']
    linarith only [h1, h2]
  have hβν : 0 ≤ β * ν := mul_nonneg hβ.le hν.le
  calc (β / K) * ν * Fval = (β * ν) * K⁻¹ * Fval := by ring
    _ ≤ (β * ν) * (2 / Kminus) * Cbd :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv hβν) hF hF0 (mul_nonneg hβν (by positivity))
    _ = (2 * ν * Cbd / Kminus) * β := by ring

private lemma cutResU'_eq_of_cVelOn_eq_C6 {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I J : Set ℝ} {s x : ℝ}
    (hc : y.cVelOn ν I s = y.cVelOn ν J s) :
    y.cutResU' ν ρ χ F T I s x = y.cutResU' ν ρ χ F T J s x := by
  unfold ChartTraj.cutResU'; dsimp only; rw [hc]

private lemma cutResV'_eq_of_cVelOn_eq_C6 {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I J : Set ℝ} {s x : ℝ}
    (hc : y.cVelOn ν I s = y.cVelOn ν J s) :
    y.cutResV' ν ρ χ F T I s x = y.cutResV' ν ρ χ F T J s x := by
  unfold ChartTraj.cutResV'; dsimp only; rw [hc]

private lemma cutResSmallOn'_mono_poly {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {H' : ℝ} {N₁ N₂ : PosPoly} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {I : Set ℝ} {s₀ s₁ : ℝ}
    (h1 : CutResSmallOn' ν ρ C χ H' N₁ F T y I s₀ s₁)
    (hle : ∀ s ∈ Icc s₀ s₁, N₁.eval ((y.state s).a ν) ≤ N₂.eval ((y.state s).a ν)) :
    CutResSmallOn' ν ρ C χ H' N₂ F T y I s₀ s₁ :=
  ⟨h1.1, fun s hs => ⟨(h1.2 s hs).1, fun x hx => ((h1.2 s hs).2 x hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle s hs) (by positivity)) (by positivity))⟩⟩

set_option maxHeartbeats 2500000 in
/-- **C4 (`rc9:closure` abstract wiring)**: adapts `DynVIIC7.rc9_closure_of_adm` to
`filteredprepv6_theorem_final_statement`, `fimiv7_cutprepared_final_statement`, and
`ClosureInputs_final'`. -/
theorem rc9_closure_final_of_inputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hAdm : rc9_admissible_statement' PF ρ C χ)
    (hRes : hottempv5_reserve_statement' ν ρ C.Kminus C.Kplus)
    (hFilt : filteredprepv6_theorem_final_statement PF ρ C χ)
    (hCut : fimiv7_cutprepared_final_statement ν ρ C χ)
    (hIn : ClosureInputs_final' PF ρ C χ) :
    rc9_closure_final_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hKh_s1 hKin hχ hK2 M₀ Pf Pamp Ng hPf1 hPamp1
  have hν_half : 1 / 2 ≤ ν := by linarith only [hν1]
  have hν0 : 0 < ν := by linarith only [hν1]
  obtain ⟨Cbd, _Nadm, _Ninit, _Np, βadm, hCbd, hβadm, hAdm_main⟩ :=
    hAdm hν1 hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨ell, hell, Nδ, Nn, Ngi, Ncut₀, CG, CPr, CD₀, Cstar, S0, βbar,
      hCstar, hS0, hβbar, hBar_main⟩ :=
    hIn hν1 hν2 hρ hpL hKh_s1 hKin hχ hK2 M₀ Pf Pamp Ng hPf1 hPamp1
  have hKh_pos : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
  obtain ⟨Ccap_res, _Nres, _βres0, hCcap_res, _hβres0, hRes_H⟩ :=
    hRes hν_half hν2 hρ hpL C.hKminus_pos C.hKmp M₀ Ng Nδ Nn Nn C.R C.Kc C.Kh 2 Cbd
      C.hR_pos C.hKc hKh_pos (by norm_num) hCbd
  obtain ⟨βres, _hβres_ge, hRes_main⟩ := hRes_H C.H (two_mul_pExp_lt_H_C6 hν1 hpL)
  set Ccap : ℝ := max Ccap_res Cbd
  have hCcap : 0 < Ccap := lt_of_lt_of_le hCcap_res (le_max_left _ _)
  set CF : ℝ := 2 * ν * Cbd / C.Kminus
  have hCF : 0 < CF := div_pos (mul_pos (mul_pos two_pos hν0) hCbd) C.hKminus_pos
  obtain ⟨Nfilt, βfilt, _hβfilt, hFilt_q⟩ :=
    hFilt hpL hKin hχ M₀ Ng Nδ Nn Ngi (PosPoly.const 1 one_pos) Cstar CF S0 Ccap hCstar hCF hS0 hCcap
  obtain ⟨_Nfq, hFilt_main⟩ := hFilt_q 0
  have hH_pos : 0 < C.H := by linarith only [C.hH]
  obtain ⟨Ncut_c, βcut, _hβcut, hCut_main⟩ :=
    hCut hν_half hν2 hρ hpL hKh_s1 hχ M₀ Ng Nδ Nn Ngi Cstar S0 Ccap C.H
      hCstar hS0 hCcap hH_pos
  set CD : PosPoly := (Nfilt.smulPos 2 two_pos).maxPoly CD₀
  set CP : PosPoly := (Nfilt.smulPos 2 two_pos).add (CPr.smulPos 2 two_pos)
  set Ncut : PosPoly := Ncut_c.maxPoly Ncut₀
  set βstar : ℝ := max (max βadm βbar) (max βres (max βfilt βcut))
  have hβstar : βmin ≤ βstar := le_trans hβadm (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨CD, CP, CG, Nδ, Nn, Ncut, Cstar, S0, Ccap, βstar, hCstar, hS0, hCcap, hβstar, ?_⟩
  intro β₀ K₀ hβ₀ α hβ₀s hKlo hKhi hα F T τmax y s₀ s₁ s_ext
  dsimp only
  intro hctx hs01 hs1ext hβ0eq hK0eq hτ0eq hh0eq htraj hTI
  have hsub : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc le_rfl hs1ext
  have hβ₀_adm : βadm ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀s
  have hAdm_pt := (hAdm_main β₀ K₀ hβ₀ hβ₀_adm hKlo hKhi).2 α hα
  have hF0_adm : IsAdmissibleDatum (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) := hAdm_pt.1
  have hT0_adm : IsAdmissibleDatum (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) := hAdm_pt.2.1
  have hF0_le : ∀ X, familyF0 PF ρ C χ β₀ K₀ hβ₀ α X ≤ Cbd := fun X => (hAdm_pt.2.2.1 X).1
  have hT0_le : ∀ X, familyT0 PF ρ C χ β₀ K₀ hβ₀ α X ≤
      Cbd * (ChartState.mk β₀ K₀ (familyH0 PF β₀ hβ₀ α) 0 0).Theta ρ :=
    fun X => (hAdm_pt.2.2.1 X).2
  have hF0_c1 : ContDiff ℝ 1 (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) := hF0_adm.smooth.of_le (by simp)
  have hT0_c1 : ContDiff ℝ 1 (familyT0 PF ρ C χ β₀ K₀ hβ₀ α) := hT0_adm.smooth.of_le (by simp)
  have hF_le_Cbd : ∀ s ∈ Icc s₀ s₁, ∀ X : ℝ, F (y.τ s) X ≤ Cbd := by
    intro s hs X
    have hτs := hctx.τ_mem s (hsub hs)
    exact hctx.sol.fuel_le hν0.le (fun r => by unfold expPow; positivity)
      hF0_adm.nonneg hF0_le (y.τ s) ⟨hτs.1, hτs.2⟩ X
  have hFuel_scaled : ∀ s ∈ Icc s₀ s₁, ∀ X : ℝ,
      (y.state s).q * ν * F (y.τ s) X ≤ CF * y.β s := by
    intro s hs X
    have hG := hTI.1 s hs
    have hβ_gt1 := hctx.β_gt_one s (hsub hs)
    have hτs := hctx.τ_mem s (hsub hs)
    have hFnn := hctx.nonneg_F (y.τ s) ⟨hτs.1, hτs.2⟩ X
    unfold ChartState.q; dsimp only [ChartTraj.state]
    exact scaled_fuel_cap_C6 hν0 C.hKminus_pos (by linarith only [hβ_gt1])
      hG.1 hFnn (hF_le_Cbd s hs X)
  have hβ₀_bar : βbar ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀s
  obtain ⟨hN15, hUpper, hWide, hInitCold, hInitStrip, hInitHot, hTailT9, hDegen⟩ :=
    hBar_main β₀ K₀ hβ₀ α hβ₀_bar hKlo hKhi hα F T τmax y s₀ s₁ s_ext
      hctx hs01 hs1ext hβ0eq hK0eq hτ0eq hh0eq htraj hTI
  have ha_nn_on : ∀ s ∈ Icc s₀ s₁, 0 ≤ (y.state s).a ν := fun s hs =>
    (PF.coupled (y.β s) (htraj.1.2.1 s (hsub hs))).ha.le
  rcases eq_or_lt_of_le hs01 with rfl | hs_lt
  · -- Degenerate single-point interval `s₀ = s₁`
    obtain ⟨hCut0, hT10⟩ := hDegen rfl
    have hH2 : RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₀ := by
      intro s hs
      have hse : s = s₀ := le_antisymm hs.2 hs.1
      subst s
      have hτ0 := hctx.τ_mem s₀ (hsub hs)
      refine ⟨hN15 s₀ hs, fun X => ⟨hctx.nonneg_T (y.τ s₀) ⟨hτ0.1, hτ0.2⟩ X, ?_⟩,
        fun X => hctx.nonneg_F (y.τ s₀) ⟨hτ0.1, hτ0.2⟩ X⟩
      rw [hτ0eq, hctx.sol.initial_T]
      have hTh_eq : (ChartState.mk β₀ K₀ (familyH0 PF β₀ hβ₀ α) 0 0).Theta ρ =
          (y.state s₀).Theta ρ := by
        unfold ChartState.Theta ChartTraj.state; dsimp only; rw [hβ0eq, hK0eq]
      have hTh_nn : 0 ≤ (y.state s₀).Theta ρ := by
        unfold ChartState.Theta; dsimp only [ChartTraj.state]
        have hβ1 := hctx.β_gt_one s₀ (hsub hs)
        have hK := hctx.K_pos (s := s₀) (hsub hs)
        have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (show 0 < ρ by omega)
        exact Real.rpow_nonneg (div_nonneg (by linarith only [hβ1]) (mul_nonneg hρ0.le hK.le)) _
      exact (hT0_le X).trans
        (by rw [hTh_eq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hTh_nn)
    have hCut_out : CutResSmallOn' ν ρ C χ C.H Ncut F T y (Icc s₀ s_ext) s₀ s₀ :=
      cutResSmallOn'_mono_poly hCut0 (fun s hs => PosPoly.eval_le_maxPoly_right Ncut_c Ncut₀ (ha_nn_on s hs))
    refine ⟨hH2, hCut_out, fun s hs hβ => ?_⟩
    have hse : s = s₀ := le_antisymm hs.2 hs.1
    subst s
    have ha_nn : 0 ≤ (y.state s₀).a ν := (PF.coupled (y.β s₀) hβ).ha.le
    have hCD_ge : CD₀.eval ((y.state s₀).a ν) ≤ CD.eval ((y.state s₀).a ν) :=
      PosPoly.eval_le_maxPoly_right _ _ ha_nn
    have hCP_ge2 : 2 * CPr.eval ((y.state s₀).a ν) ≤ CP.eval ((y.state s₀).a ν) := by
      dsimp only [CP]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_smulPos]
      linarith only [Nfilt.eval_nonneg ha_nn]
    have hCP_ge1 : CPr.eval ((y.state s₀).a ν) ≤ CP.eval ((y.state s₀).a ν) := by
      linarith only [hCP_ge2, CPr.eval_nonneg ha_nn]
    obtain ⟨h1a, h1b, h1c⟩ := hT10 hβ
    obtain ⟨hR3, hT3p, hT9a, hT9b⟩ := hTailT9 s₀ hs hβ
    have hP0 : 0 < (y.state s₀).P ν := (PF.five (y.β s₀) hβ).hP_pos
    have hΔ0 : 0 < deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) := by
      unfold deltaScale
      exact mul_pos (M₀.eval_pos ha_nn)
        (Real.rpow_pos_of_pos (by linarith only [hctx.β_gt_one s₀ (hsub hs)]) _)
    refine ⟨h1a.trans hCD_ge, fun x hx => (h1b x hx).trans ?_, fun x hx => ?_,
      fun x hx => (hT3p x hx).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP_ge1 hP0.le) hΔ0.le),
      hT9a, hT9b⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD_ge hP0.le) hΔ0.le)
        (by positivity)
    · have hW := h1c x hx
      have hR := hR3 x hx
      have hfac : 0 ≤ (y.state s₀).P ν * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) * (1 + x) ^ 2 :=
        mul_nonneg (mul_nonneg hP0.le hΔ0.le) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hCP_ge2 hfac
      linarith only [hW, hR, hmul]
  · -- Nondegenerate interval `s₀ < s₁`
    have hctx_sub : ChartCtx ν ρ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
        τmax F T y s₀ s₁ :=
      hctx.mono le_rfl hs_lt hs1ext
    have hcVel_eq : ∀ s ∈ Icc s₀ s₁,
        y.cVelWithin ν s₀ s₁ s = y.cVelWithin ν s₀ s_ext s :=
      fun s hs => hctx.cVelWithin_eq_of_subset le_rfl hs_lt hs1ext hs
    have hG_sub : ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ := by
      intro s hs
      have hG := hTI.1 s hs
      refine ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, ?_⟩
      change |((y.state s).b)| + |y.h s| + |y.cVelWithin ν s₀ s₁ s| ≤ _
      rw [hcVel_eq s hs]; exact hG.2.2.2.2
    have hβ₀_res : βres ≤ y.β s₀ := by
      rw [hβ0eq]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀s
    have hβ₀_filt : βfilt ≤ y.β s₀ := by
      rw [hβ0eq]; exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ₀s
    have hβ₀_cut : βcut ≤ y.β s₀ := by
      rw [hβ0eq]; exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ₀s
    -- (1) `hottempv5:reserve` ⇒ physical temperature cap `0 ≤ T ≤ Ccap * Θ`
    have hRes_out := hRes_main ell (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
      F T τmax y s₀ s₁ hell hctx_sub hβ₀_res hG_sub hF_le_Cbd (fun s hs => by
        have hN := hN15 s hs
        refine ⟨fun x hx => (hN.1.2 x hx).1, fun x hx => ?_, hUpper s hs⟩
        have hst : |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤
            Nn.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := (hN.2.1 x hx).1
        linarith only [hst, abs_nonneg ((y.state s).rawZu ν ρ F x)])
    have hH2 : RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ := by
      intro s hs
      have hτs := hctx.τ_mem s (hsub hs)
      refine ⟨hN15 s hs, fun X => ?_, fun X => hctx.nonneg_F (y.τ s) ⟨hτs.1, hτs.2⟩ X⟩
      have hTcap := (hRes_out s hs).1 X
      have hTh_nn : 0 ≤ (y.state s).Theta ρ := by
        unfold ChartState.Theta; dsimp only [ChartTraj.state]
        have hβ1 := hctx.β_gt_one s (hsub hs)
        have hK := hctx.K_pos (s := s) (hsub hs)
        have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (show 0 < ρ by omega)
        exact Real.rpow_nonneg (div_nonneg (by linarith only [hβ1]) (mul_nonneg hρ0.le hK.le)) _
      exact ⟨hTcap.1, hTcap.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hTh_nn)⟩
    -- (2) `fimiv7:cutprepared` ⇒ `CutResSmallOn'` on `Icc s₀ s_ext`
    have hCut_sub := hCut_main (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
      F T τmax y s₀ s₁ hctx_sub hF0_c1 hT0_c1 hβ₀_cut hG_sub hH2
      (fun s hs => (hWide s hs).2) hInitHot
    have hCut_out : CutResSmallOn' ν ρ C χ C.H Ncut F T y (Icc s₀ s_ext) s₀ s₁ := by
      refine cutResSmallOn'_mono_poly (N₁ := Ncut_c) ?_
        (fun s hs => PosPoly.eval_le_maxPoly_left Ncut_c Ncut₀ (ha_nn_on s hs))
      have hU : ∀ s ∈ Icc s₀ s₁, y.cutResU' ν ρ χ F T (Icc s₀ s_ext) s = y.cutResU' ν ρ χ F T (Icc s₀ s₁) s :=
        fun s hs => funext fun x => cutResU'_eq_of_cVelOn_eq_C6 (hcVel_eq s hs).symm
      have hV : ∀ s ∈ Icc s₀ s₁, y.cutResV' ν ρ χ F T (Icc s₀ s_ext) s = y.cutResV' ν ρ χ F T (Icc s₀ s₁) s :=
        fun s hs => funext fun x => cutResV'_eq_of_cVelOn_eq_C6 (hcVel_eq s hs).symm
      refine ⟨fun s hs => by rw [hU s hs, hV s hs]; exact hCut_sub.1 s hs,
        fun s hs => by rw [hU s hs, hV s hs]; exact hCut_sub.2 s hs⟩
    -- (3) `filteredprepv6:theorem` ⇒ `(T1)` and `|Wu| + |Wv|` in `(T3)`
    have hWide_filt : ∀ s ∈ Icc s₀ s₁,
        let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
        let Δ := deltaScale M₀ ρ a (y.β s); let δ := Nδ.eval a * Δ; let bh := cutPoint C.Kh P
        (∀ x ∈ stripSet P C.M, |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
        (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
          let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
          ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
          -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
          ys.rawZv ν ρ T x ≤ 2 * δ) ∧
        (∀ X : ℝ, ys.q * ν * F (y.τ s) X ≤ CF * y.β s) := fun s hs => by
      refine ⟨(hWide s hs).1, fun x hx => ?_, hFuel_scaled s hs⟩
      obtain ⟨_, h2, h3, h4⟩ := (hWide s hs).2 x hx
      have hδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
        have hβ0 : 0 < y.β s := by linarith only [hctx.β_gt_one s (hsub hs)]
        exact mul_nonneg (Nδ.eval_nonneg (ha_nn_on s hs))
          (mul_nonneg (M₀.eval_nonneg (ha_nn_on s hs)) (Real.rpow_nonneg hβ0.le _))
      exact ⟨h2, h3, h4.trans (by nlinarith only [hδ0, Real.sqrt_nonneg (cutPoint C.Kh ((y.state s).P ν) / x)])⟩
    have hFilt_out := hFilt_main (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
      F T τmax y s₀ s₁ hctx_sub hF0_c1 hT0_c1 hβ₀_filt
      (fun s hs => htraj.1.2.1 s (hsub hs)) hG_sub hH2 hWide_filt hInitCold hInitStrip hInitHot
    refine ⟨hH2, hCut_out, fun s hs hβ => ?_⟩
    have ha_nn : 0 ≤ (y.state s).a ν := (PF.coupled (y.β s) hβ).ha.le
    have hP_pos : 0 < (y.state s).P ν := (PF.five (y.β s) hβ).hP_pos
    have hΔ_pos : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      unfold deltaScale
      exact mul_pos (M₀.eval_pos ha_nn)
        (Real.rpow_pos_of_pos (by linarith only [hctx.β_gt_one s (hsub hs)]) _)
    have hPΔ_pos : 0 < (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_pos hP_pos hΔ_pos
    obtain ⟨_hTI2, hG0, hQ_le⟩ := hTI.2 s hs hβ
    obtain ⟨hF_prep, _hF_x2, hF_guv, _hF_xt, hF_W, _hF_y0, _hF_nu⟩ := hFilt_out s hs hβ
    obtain ⟨hR3, hT3p, hT9a, hT9b⟩ := hTailT9 s hs hβ
    have hfrakB_le2 : 1 + (|(y.state s).modeQ PF ρ χ F T hβ .weak| +
        |(y.state s).modeQ PF ρ χ F T hβ .amp|) /
        ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) +
        (y.state s).P ν * |(y.state s).gaugeG PF ρ χ F T hβ| /
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 2 := by
      rw [hG0, abs_zero, mul_zero, zero_div, add_zero]
      have hdiv : (|(y.state s).modeQ PF ρ χ F T hβ .weak| +
          |(y.state s).modeQ PF ρ χ F T hβ .amp|) /
          ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ≤ 1 :=
        (div_le_one hPΔ_pos).mpr hQ_le
      linarith only [hdiv]
    have hCD_ge : 2 * Nfilt.eval ((y.state s).a ν) ≤ CD.eval ((y.state s).a ν) := by
      have h1 := PosPoly.eval_le_maxPoly_left (Nfilt.smulPos 2 two_pos) CD₀ ha_nn
      rwa [PosPoly.eval_smulPos] at h1
    have hNf_nn : 0 ≤ Nfilt.eval ((y.state s).a ν) := Nfilt.eval_nonneg ha_nn
    have hCP_ge : 2 * Nfilt.eval ((y.state s).a ν) + CPr.eval ((y.state s).a ν) ≤
        CP.eval ((y.state s).a ν) := by
      dsimp only [CP]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_smulPos]
      linarith only [CPr.eval_nonneg ha_nn]
    have hCP_ge_CPr : CPr.eval ((y.state s).a ν) ≤ CP.eval ((y.state s).a ν) := by
      linarith only [hCP_ge, hNf_nn]
    refine ⟨?_, ?_, ?_, ?_, hT9a, hT9b⟩
    · exact hF_prep.trans ((mul_le_mul_of_nonneg_left hfrakB_le2 hNf_nn).trans (by linarith only [hCD_ge]))
    · intro x hx
      have hguv := hF_guv x hx
      have hdiv_eq : |dilOp ((y.state s).filtWu PF ρ χ F T hβ) x /
            ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| +
          |dilOp ((y.state s).filtWv PF ρ χ F T hβ) x /
            ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| =
          (|dilOp ((y.state s).filtWu PF ρ χ F T hβ) x| +
            |dilOp ((y.state s).filtWv PF ρ χ F T hβ) x|) /
            ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
        rw [abs_div, abs_div, abs_of_pos hPΔ_pos, add_div]
      rw [hdiv_eq, div_le_iff₀ hPΔ_pos] at hguv
      have h1 : Nfilt.eval ((y.state s).a ν) *
          (1 + (|(y.state s).modeQ PF ρ χ F T hβ .weak| +
              |(y.state s).modeQ PF ρ χ F T hβ .amp|) /
              ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) +
            (y.state s).P ν * |(y.state s).gaugeG PF ρ χ F T hβ| /
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ≤ CD.eval ((y.state s).a ν) :=
        (mul_le_mul_of_nonneg_left hfrakB_le2 hNf_nn).trans (by linarith only [hCD_ge])
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 + x) ^ 4)) hPΔ_pos.le
      linarith only [hguv, h2]
    · intro x hx
      have hW := hF_W x hx
      rw [hG0, abs_zero, mul_zero, add_zero] at hW
      have hR := hR3 x hx
      have hW' : |(y.state s).filtWu PF ρ χ F T hβ x| + |(y.state s).filtWv PF ρ χ F T hβ x| ≤
          2 * Nfilt.eval ((y.state s).a ν) * (y.state s).P ν *
            deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 2 := by
        have hsum_le : (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
            (|(y.state s).modeQ PF ρ χ F T hβ .weak| + |(y.state s).modeQ PF ρ χ F T hβ .amp|) ≤
            2 * ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
          linarith only [hQ_le]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hNf_nn) (sq_nonneg (1 + x))
        linarith only [hW, hmul]
      have hfac : 0 ≤ (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 2 :=
        mul_nonneg hPΔ_pos.le (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hCP_ge hfac
      linarith only [hW', hR, hmul]
    · intro x hx
      exact (hT3p x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCP_ge_CPr hP_pos.le) hΔ_pos.le)

/-- **C4 (`rc9:closure`, headline theorem for `Φ.PF` from `centralspacev4_hot` + Track F)**: -/
theorem rc9_closure_final_of_hot {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hKc : 21 ≤ C.Kc)
    (hKh : 200 * (C.Jf + 7) + 1 ≤ C.Kh)
    (hM : C.Kh + 200 * (C.Jf + 7) ≤ C.M)
    (hHot : Dyn.VIIA.Need.centralspacev4_hot Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) :
    rc9_closure_final_statement' Φ.PF ρ C χ :=
  rc9_closure_final_of_inputs Φ.PF ρ C χ hAdm
    (Dyn.V.hottempv5_reserve_of ν ρ C.Kminus C.Kplus)
    (filteredprepv6_theorem_final Φ ρ C χ)
    (fimiv7_cutprepared_final ν ρ C χ)
    (closureInputs_final_of_hot Φ ρ C χ hKc hKh hM hHot hAdm)

/-- **C4 (`rc9:closure`, paper-cut-order headline theorem for `Φ.PF`)**: for fixed `Hmax ≥ 6`,
produces `K_hot ≥ 20` (depending only on `Φ, Hmax`) such that for every `ρ, C, χ` in the paper
cut order (`C.H ≤ Hmax`, `21 ≤ C.Kc`, `200 * (C.Jf + 7) + 1 ≤ C.Kh`, `K_hot ≤ C.Kin`,
`C.Kh + 200 * (C.Jf + 7) ≤ C.M`) and Track F's `rc9_admissible_statement' Φ.PF ρ C χ`,
`rc9_closure_final_statement' Φ.PF ρ C χ` holds. -/
theorem rc9_closure_final_exists_Kin {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {Hmax : ℝ} (hHmax : 6 ≤ Hmax) :
    ∃ K_hot : ℝ, 20 ≤ K_hot ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H ≤ Hmax →
        21 ≤ C.Kc →
        200 * (C.Jf + 7) + 1 ≤ C.Kh →
        K_hot ≤ C.Kin →
        C.Kh + 200 * (C.Jf + 7) ≤ C.M →
        rc9_admissible_statement' Φ.PF ρ C χ →
        rc9_closure_final_statement' Φ.PF ρ C χ := by
  obtain ⟨K_hot, hK20, hHot⟩ := finalData_centralspacev4_hot Φ hHmax
  exact ⟨K_hot, hK20, fun ρ C χ hCH hKc hKh hKin hM hAdm =>
    rc9_closure_final_of_hot Φ ρ C χ hKc hKh hM (hHot C hCH hKin) hAdm⟩

/-! ### 2. C5 Helper 1: `Need.TubeImpliesInputs` Part (2) (`Y₀` regularity of `Wu, Wv`) -/

private lemma filtW_eq_cutV_add_gaugeG {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartState} {hβ : βmin ≤ y.β} (x : ℝ) :
    y.filtWu PF ρ χ F T hβ x =
      y.cutVu ν ρ χ F x +
      y.gaugeG PF ρ χ F T hβ * refFaU ν y.β x -
      y.modeQ PF ρ χ F T hβ .weak * (PF.five y.β hβ).chiU .weak x -
      y.modeQ PF ρ χ F T hβ .amp * (PF.five y.β hβ).chiU .amp x ∧
    y.filtWv PF ρ χ F T hβ x =
      y.cutVv ν ρ χ T x +
      y.gaugeG PF ρ χ F T hβ * refFaV ν y.β x -
      y.modeQ PF ρ χ F T hβ .weak * (PF.five y.β hβ).chiV .weak x -
      y.modeQ PF ρ χ F T hβ .amp * (PF.five y.β hβ).chiV .amp x := by
  unfold ChartState.filtWu ChartState.filtWv ChartState.remRu ChartState.remRv
    ChartState.augUu ChartState.augUv ChartState.gaugeG ChartState.modeQ
    FiveModeData.sigmaFn FiveModeData.chiU FiveModeData.chiV
  exact ⟨by ring, by ring⟩

private lemma integrableOn_add_sq_gw_C6 {a : ℝ} {f g : ℝ → ℝ}
    (hmf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hmg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hf : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0))
    (hg : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0)) :
    IntegrableOn (fun x => (f x + g x) ^ 2 * gw a x) (Ioi 0) :=
  ((hf.add hg).const_mul 2).mono' (((hmf.add hmg).pow 2).mul (continuous_gw a).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
      have h1 : (f x + g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2) := by nlinarith only [sq_nonneg (f x - g x)]
      have h2 := mul_le_mul_of_nonneg_right h1 (gw_pos a x).le
      dsimp only [Pi.add_apply]; linarith only [h2]))

private lemma tubeImpliesInputs_part2_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hχ : IsPhysCutoff C.R χ)
    (hCent : Dyn.VI.Need.centralpinv4_theorem_all PF) :
    ∃ βt₂ : ℝ, βmin ≤ βt₂ ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β),
        βt₂ ≤ y.β → Continuous (F y.τ) → Continuous (T y.τ) →
        let a := y.a ν; let P := y.P ν
        let Wu := y.filtWu PF ρ χ F T hβ; let Wv := y.filtWv PF ρ χ F T hβ
        BddAbove ((fun x => max |Wu x| |Wv x|) '' stripSet P C.M) ∧
        AEStronglyMeasurable (fun x => √(profEvalE ν y.β x) * Wu x) (volume.restrict (Ioi 0)) ∧
        IntegrableOn (fun x => (√(profEvalE ν y.β x) * Wu x) ^ 2 * gw a x) (Ioi 0) := by
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βhi, hhi⟩ := high_coefficients_family canonColdFamily
  obtain ⟨βfa, _, hFa_poly⟩ := refFa_poly_bound hν1 hν2
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨Ncol, βcol, _, hCol_all⟩ :=
    Dyn.VI.filteredprepv6_columns_of PF C (hCent C.M (by
      have h1 : 2 < C.Kh := by linarith only [C.hKh, C.hKf]
      have h2 : C.Kh < C.Kin := lt_trans C.hKhg C.hKin_gt_Kg
      linarith only [h1, h2, C.hM_gt_Kin]))
  set βt₂ : ℝ := max (max βmin βode) (max (max βst βhi) (max (max βfa βcf) βcol))
  refine ⟨βt₂, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro F T y hβ hβ_ge hF_cont hT_cont
  have hb_ode : βode ≤ y.β := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ_ge
  have hb_st : βst ≤ y.β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβ_ge
  have hb_hi : βhi ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβ_ge
  have hb_fa : βfa ≤ y.β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβ_ge
  have hb_cf : βcf ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβ_ge
  have hb_col : βcol ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβ_ge
  set a := y.a ν
  set P := y.P ν
  set D := PF.coupled y.β hβ
  set S := PF.five y.β hβ
  set Wu := y.filtWu PF ρ χ F T hβ
  set Wv := y.filtWv PF ρ χ F T hβ
  have hCF := hcf y.β hb_cf ν hνI
  have ha50 : 50000 ≤ a := hCF.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha0 : 0 ≤ a := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hode := hode_all ν hνI y.β hb_ode
  -- 1. Continuity of `cutVu, cutVv, refFaU, refFaV, S.phiU/V, S.chiU/V, Wu, Wv` on `ℝ`
  have hprofF_cont : Continuous (profF ν y.β) := hode.2.1.continuous
  have hprofW_cont : Continuous (profW ν y.β) := hode.2.2.continuous
  have hE_cont : Continuous (profEvalE ν y.β) := Real.continuous_exp.comp hprofW_cont
  have hχ_cont : Continuous (fun x => χ (y.lam ρ * x)) :=
    hχ.1.continuous.comp (continuous_const.mul continuous_id)
  have hcutVu_cont : Continuous (y.cutVu ν ρ χ F) :=
    hχ_cont.mul ((continuous_const.mul (hF_cont.comp (continuous_const.mul continuous_id))).sub hprofF_cont)
  have hcutVv_cont : Continuous (y.cutVv ν ρ χ T) :=
    hχ_cont.mul (((continuous_const.mul ((hT_cont.comp (continuous_const.mul continuous_id)).sub continuous_const)).sub hprofW_cont).add continuous_const)
  have hrefFa_cont : Continuous (refFaU ν y.β) ∧ Continuous (refFaV ν y.β) := by
    have hSteady := hst y.β hb_st ν hνI
    have hν0 : 0 < ν := by linarith only [hν1]
    have hf'_eq : profF' ν y.β = deriv (profF ν y.β) :=
      funext fun x => ((steady_even hSteady hν0 x).1.deriv).symm
    have hw'_eq : profW' ν y.β = deriv (profW ν y.β) :=
      funext fun x => ((steady_even hSteady hν0 x).2.2.1.deriv).symm
    have hcf' : Continuous (profF' ν y.β) := by rw [hf'_eq]; exact hode.2.1.continuous_deriv (by simp)
    have hcw' : Continuous (profW' ν y.β) := by rw [hw'_eq]; exact hode.2.2.continuous_deriv (by simp)
    exact ⟨(continuous_id.mul hcf').neg, (continuous_id.mul hcw').neg.sub continuous_const⟩
  have hphi_cont : ∀ i : ModeIdx, Continuous (S.phiU i) ∧ Continuous (S.phiV i) := fun i => by
    have hmem := Submodule.mem_prod.mp (S.phi i).2
    let w1 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν y.β))).1, hmem.1⟩
    let w2 : ouDomain D.ha := ⟨((S.phi i : H2Space (refA ν y.β))).2, hmem.2⟩
    have hc1 : ContinuousOn (fun t => (ouRep D.ha w1 t).re) (Ici 0) :=
      Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w1)).1
    have hc2 : ContinuousOn (fun t => (ouRep D.ha w2 t).re) (Ici 0) :=
      Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha w2)).1
    exact ⟨hc1.comp_continuous continuous_abs (fun x => abs_nonneg x),
      hc2.comp_continuous continuous_abs (fun x => abs_nonneg x)⟩
  have hchi_cont : ∀ i : ModeIdx, Continuous (S.chiU i) ∧ Continuous (S.chiV i) := fun i =>
    ⟨(hphi_cont i).1.sub (continuous_const.mul hrefFa_cont.1),
     (hphi_cont i).2.sub (continuous_const.mul hrefFa_cont.2)⟩
  have hW_cont : Continuous Wu ∧ Continuous Wv := by
    have hU : Wu = fun x => y.cutVu ν ρ χ F x + y.gaugeG PF ρ χ F T hβ * refFaU ν y.β x -
        y.modeQ PF ρ χ F T hβ .weak * S.chiU .weak x -
        y.modeQ PF ρ χ F T hβ .amp * S.chiU .amp x :=
      funext fun x => (filtW_eq_cutV_add_gaugeG PF (ρ := ρ) (χ := χ) (F := F) (T := T) (y := y) (hβ := hβ) x).1
    have hV : Wv = fun x => y.cutVv ν ρ χ T x + y.gaugeG PF ρ χ F T hβ * refFaV ν y.β x -
        y.modeQ PF ρ χ F T hβ .weak * S.chiV .weak x -
        y.modeQ PF ρ χ F T hβ .amp * S.chiV .amp x :=
      funext fun x => (filtW_eq_cutV_add_gaugeG PF (ρ := ρ) (χ := χ) (F := F) (T := T) (y := y) (hβ := hβ) x).2
    rw [hU, hV]
    exact ⟨(((hcutVu_cont.add (continuous_const.mul hrefFa_cont.1)).sub
        (continuous_const.mul (hchi_cont .weak).1)).sub (continuous_const.mul (hchi_cont .amp).1)),
      (((hcutVv_cont.add (continuous_const.mul hrefFa_cont.2)).sub
        (continuous_const.mul (hchi_cont .weak).2)).sub (continuous_const.mul (hchi_cont .amp).2))⟩
  -- 2. `BddAbove` on compact `stripSet P C.M` and `AEStronglyMeasurable`
  have hBdd : BddAbove ((fun x => max |Wu x| |Wv x|) '' stripSet P C.M) := by
    have hcont : Continuous (fun x => max |Wu x| |Wv x|) := hW_cont.1.abs.max hW_cont.2.abs
    have hsub : stripSet P C.M ⊆ Icc 0 (cutPoint C.M P) := fun x hx => by
      refine ⟨hx.1, ?_⟩
      have h1 : innerC0 + P * (x - 1) ≤ C.M * Real.log P := (abs_le.mp hx.2).2
      unfold cutPoint; rw [← sub_le_iff_le_add', le_div_iff₀ hP0]; linarith only [h1]
    exact (isCompact_Icc.image hcont).bddAbove.mono (Set.image_mono hsub)
  have hMeas : AEStronglyMeasurable (fun x => √(profEvalE ν y.β x) * Wu x) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_sqrt.comp hE_cont).mul hW_cont.1).aestronglyMeasurable
  -- 3. `IntegrableOn ((√E * Wu)^2 * gw a) (Ioi 0)`
  set Emax : ℝ := 2 * P ^ 2
  have hEmax0 : 0 ≤ Emax := by dsimp only [Emax]; positivity
  have hE_bd : ∀ x ≥ 0, profEvalE ν y.β x ≤ Emax := fun x _ => by
    have h1 : profW ν y.β x ≤ refWmax canonK canonK' ν y.β := by
      have h0 := hCF.hd0 x; change 0 ≤ refWmax canonK canonK' ν y.β - profW ν y.β x at h0; linarith only [h0]
    exact (Real.exp_le_exp.mpr h1).trans hCF.hEmax
  have hgw_le : ∀ x, gw a x ≤ gw 1 x := fun x => by
    unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [sq_nonneg x, ha1]
  -- Piece A: `√E * cutVu` has compact support `[0, 2 Ξ]`
  have hInt_cut : IntegrableOn (fun x => (√(profEvalE ν y.β x) * y.cutVu ν ρ χ F x) ^ 2 * gw a x) (Ioi 0) := by
    have hXi_pos : 0 < y.Xi ρ C.R := div_pos C.hR_pos (Real.exp_pos _)
    have hcont : Continuous (fun x => (√(profEvalE ν y.β x) * y.cutVu ν ρ χ F x) ^ 2 * gw a x) :=
      (((Real.continuous_sqrt.comp hE_cont).mul hcutVu_cont).pow 2).mul (continuous_gw a)
    have hIoc : IntegrableOn (fun x => (√(profEvalE ν y.β x) * y.cutVu ν ρ χ F x) ^ 2 * gw a x)
        (Ioc 0 (2 * y.Xi ρ C.R)) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hIoi : IntegrableOn (fun x => (√(profEvalE ν y.β x) * y.cutVu ν ρ χ F x) ^ 2 * gw a x)
        (Ioi (2 * y.Xi ρ C.R)) := by
      have h0 : EqOn (fun x => (√(profEvalE ν y.β x) * y.cutVu ν ρ χ F x) ^ 2 * gw a x) 0 (Ioi (2 * y.Xi ρ C.R)) :=
        fun x hx => by
          have hx' : 2 * y.Xi ρ C.R < x := hx
          have hlam0 : 0 < y.lam ρ := Real.exp_pos _
          have hge : 2 * C.R ≤ |y.lam ρ * x| := by
            rw [abs_of_pos (mul_pos hlam0 (by linarith only [hx', hXi_pos]))]
            have h1 : y.lam ρ * (2 * y.Xi ρ C.R) = 2 * C.R := by unfold ChartState.Xi; field_simp [hlam0.ne']
            nlinarith only [hx', h1, hlam0]
          have hχ0 : χ (y.lam ρ * x) = 0 := hχ.2.2.2.2 _ hge
          dsimp only; unfold ChartState.cutVu; rw [hχ0, zero_mul, mul_zero, zero_pow two_ne_zero, zero_mul]; rfl
      exact integrableOn_zero.congr_fun h0.symm measurableSet_Ioi
    have hunion : Ioi (0 : ℝ) = Ioc 0 (2 * y.Xi ρ C.R) ∪ Ioi (2 * y.Xi ρ C.R) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith only [hXi_pos])).symm
    rw [hunion]; exact hIoc.union hIoi
  -- Piece B: `√E * refFaU`
  have hInt_Fa : IntegrableOn (fun x => (√(profEvalE ν y.β x) * refFaU ν y.β x) ^ 2 * gw a x) (Ioi 0) := by
    have hdom : IntegrableOn (fun x => (Emax * (60 * P) ^ 2) * ((1 + x) ^ (2 : ℝ) * gw 1 x)) (Ioi 0) :=
      (integrableOn_poly_gw' (r := 2) (b := 1) (by norm_num) one_pos).const_mul _
    refine hdom.mono' ((((Real.continuous_sqrt.comp hE_cont).mul hrefFa_cont.1).pow 2).mul (continuous_gw a)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    have hx0 := (mem_Ioi.mp hx).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    have hE := hE_bd x hx0
    have hfa : |refFaU ν y.β x| ≤ 60 * P * (1 + x) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hFa_poly y.β hb_fa x hx0)
    have hsq : (√(profEvalE ν y.β x) * refFaU ν y.β x) ^ 2 ≤ Emax * (60 * P) ^ 2 * (1 + x) ^ (2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ profEvalE ν y.β x from (Real.exp_pos _).le), ← sq_abs (refFaU ν y.β x)]
      have h1 : |refFaU ν y.β x| ^ 2 ≤ (60 * P) ^ 2 * (1 + x) ^ (2 : ℝ) := by
        calc |refFaU ν y.β x| ^ 2 ≤ (60 * P * (1 + x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfa 2
          _ = (60 * P) ^ 2 * (1 + x) ^ (2 : ℕ) := by ring
          _ = (60 * P) ^ 2 * (1 + x) ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc profEvalE ν y.β x * |refFaU ν y.β x| ^ 2
          ≤ Emax * ((60 * P) ^ 2 * (1 + x) ^ (2 : ℝ)) :=
            mul_le_mul hE h1 (sq_nonneg _) hEmax0
        _ = Emax * (60 * P) ^ 2 * (1 + x) ^ (2 : ℝ) := by ring
    calc (√(profEvalE ν y.β x) * refFaU ν y.β x) ^ 2 * gw a x
        ≤ (Emax * (60 * P) ^ 2 * (1 + x) ^ (2 : ℝ)) * gw 1 x :=
          mul_le_mul hsq (hgw_le x) (gw_pos a x).le (by positivity)
      _ = Emax * (60 * P) ^ 2 * ((1 + x) ^ (2 : ℝ) * gw 1 x) := by ring
  -- Piece C: `√E * S.chiU i` for `i ∈ centralModes`
  have hInt_chi : ∀ i ∈ centralModes,
      IntegrableOn (fun x => (√(profEvalE ν y.β x) * S.chiU i x) ^ 2 * gw a x) (Ioi 0) := by
    intro i hi
    obtain ⟨hCol, _, _, _⟩ := hCol_all y.β hβ hb_col
    have hdom : IntegrableOn (fun x => (Emax * Ncol.eval a ^ 2) * ((1 + x) ^ (1 : ℝ) * gw 1 x)) (Ioi 0) :=
      (integrableOn_poly_gw' (r := 1) (b := 1) (by norm_num) one_pos).const_mul _
    refine hdom.mono' ((((Real.continuous_sqrt.comp hE_cont).mul (hchi_cont i).1).pow 2).mul (continuous_gw a)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    have hx0 := (mem_Ioi.mp hx).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    have hE := hE_bd x hx0
    have hci : |S.chiU i x| ≤ Ncol.eval a * √(1 + x) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans ((hCol i hi).1 x hx0)
    have hsq : (√(profEvalE ν y.β x) * S.chiU i x) ^ 2 ≤ Emax * Ncol.eval a ^ 2 * (1 + x) ^ (1 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ profEvalE ν y.β x from (Real.exp_pos _).le), ← sq_abs (S.chiU i x)]
      have h1 : |S.chiU i x| ^ 2 ≤ Ncol.eval a ^ 2 * (1 + x) ^ (1 : ℝ) := by
        calc |S.chiU i x| ^ 2 ≤ (Ncol.eval a * √(1 + x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hci 2
          _ = Ncol.eval a ^ 2 * √(1 + x) ^ 2 := mul_pow _ _ 2
          _ = Ncol.eval a ^ 2 * (1 + x) := by rw [Real.sq_sqrt (by linarith only [hx0])]
          _ = Ncol.eval a ^ 2 * (1 + x) ^ (1 : ℝ) := by rw [Real.rpow_one]
      calc profEvalE ν y.β x * |S.chiU i x| ^ 2
          ≤ Emax * (Ncol.eval a ^ 2 * (1 + x) ^ (1 : ℝ)) :=
            mul_le_mul hE h1 (sq_nonneg _) hEmax0
        _ = Emax * Ncol.eval a ^ 2 * (1 + x) ^ (1 : ℝ) := by ring
    calc (√(profEvalE ν y.β x) * S.chiU i x) ^ 2 * gw a x
        ≤ (Emax * Ncol.eval a ^ 2 * (1 + x) ^ (1 : ℝ)) * gw 1 x :=
          mul_le_mul hsq (hgw_le x) (gw_pos a x).le (by positivity)
      _ = Emax * Ncol.eval a ^ 2 * ((1 + x) ^ (1 : ℝ) * gw 1 x) := by ring
  -- Combine all 4 terms of `√E * Wu`
  have hInt_W : IntegrableOn (fun x => (√(profEvalE ν y.β x) * Wu x) ^ 2 * gw a x) (Ioi 0) := by
    set cG := y.gaugeG PF ρ χ F T hβ
    set qw := y.modeQ PF ρ χ F T hβ .weak
    set qa := y.modeQ PF ρ χ F T hβ .amp
    have hsc : ∀ {c : ℝ} {f : ℝ → ℝ}, IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) →
        IntegrableOn (fun x => (c * f x) ^ 2 * gw a x) (Ioi 0) := fun {c f} hf =>
      IntegrableOn.congr_fun (hf.const_mul (c ^ 2)) (fun x _ => by ring) measurableSet_Ioi
    have hm_cut : AEStronglyMeasurable (fun x => √(profEvalE ν y.β x) * y.cutVu ν ρ χ F x) (volume.restrict (Ioi 0)) :=
      ((Real.continuous_sqrt.comp hE_cont).mul hcutVu_cont).aestronglyMeasurable
    have hm_fa : AEStronglyMeasurable (fun x => cG * (√(profEvalE ν y.β x) * refFaU ν y.β x)) (volume.restrict (Ioi 0)) :=
      (((Real.continuous_sqrt.comp hE_cont).mul hrefFa_cont.1).const_mul cG).aestronglyMeasurable
    have hm_w : AEStronglyMeasurable (fun x => (-qw) * (√(profEvalE ν y.β x) * S.chiU .weak x)) (volume.restrict (Ioi 0)) :=
      (((Real.continuous_sqrt.comp hE_cont).mul (hchi_cont .weak).1).const_mul (-qw)).aestronglyMeasurable
    have hm_a : AEStronglyMeasurable (fun x => (-qa) * (√(profEvalE ν y.β x) * S.chiU .amp x)) (volume.restrict (Ioi 0)) :=
      (((Real.continuous_sqrt.comp hE_cont).mul (hchi_cont .amp).1).const_mul (-qa)).aestronglyMeasurable
    have h12 := integrableOn_add_sq_gw_C6 hm_cut hm_fa hInt_cut (hsc (c := cG) hInt_Fa)
    have h34 := integrableOn_add_sq_gw_C6 hm_w hm_a
      (hsc (c := -qw) (hInt_chi .weak (by simp [centralModes])))
      (hsc (c := -qa) (hInt_chi .amp (by simp [centralModes])))
    have hall := integrableOn_add_sq_gw_C6 (hm_cut.add hm_fa) (hm_w.add hm_a) h12 h34
    refine hall.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply, Wu, S, cG, qw, qa]; rw [(filtW_eq_cutV_add_gaugeG PF x).1]; ring
  exact ⟨hBdd, hMeas, hInt_W⟩

/-- **C5 Helper 1 (`Need.TubeImpliesInputs` part (2), verbatim)**: `Y₀` regularity
(strip-boundedness, measurability, and `L²(gw a)` integrability of `√E * W_u`) for the filtered
field `W` of `Φ.PF` on any continuous `(F y.τ, T y.τ)`. -/
theorem finalData_tubeImpliesInputs_part2 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hχ : IsPhysCutoff C.R χ) :
    ∃ βt₂ : ℝ, Φ.β₁ ≤ βt₂ ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : Φ.β₁ ≤ y.β),
        βt₂ ≤ y.β → Continuous (F y.τ) → Continuous (T y.τ) →
        let a := y.a ν; let P := y.P ν
        let Wu := y.filtWu Φ.PF ρ χ F T hβ; let Wv := y.filtWv Φ.PF ρ χ F T hβ
        BddAbove ((fun x => max |Wu x| |Wv x|) '' stripSet P C.M) ∧
        AEStronglyMeasurable (fun x => √(profEvalE ν y.β x) * Wu x) (volume.restrict (Ioi 0)) ∧
        IntegrableOn (fun x => (√(profEvalE ν y.β x) * Wu x) ^ 2 * gw a x) (Ioi 0) :=
  tubeImpliesInputs_part2_of Φ.PF ρ C χ hχ (finalData_centralpinv4_theorem_all Φ)

/-! ### 3. C5 Helper 2: `Need.TubeImpliesInputs` Part (3) (`σ(DV)` and `σ((1 - χ) F_a)` bounds) -/

/-- Norm bound on `R10.toLpOU a (fun x => (u x : ℂ))` requiring NO measurability of `u`:
if `u` is not `MemLp`, `toLpOU = 0`; if `MemLp`, `EnergyDomain.norm_sq_int` gives
`‖toLpOU‖^2 = ∫_{Ioi 0} u^2 * gw a ≤ ∫_{Ioi 0} g ≤ M^2`. -/
private lemma norm_toLpOU_le_of_dom {a M : ℝ} (hM : 0 ≤ M) {u g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioi 0))
    (hle : ∀ x ∈ Ioi (0 : ℝ), u x ^ 2 * gw a x ≤ g x)
    (hI : ∫ x in Ioi (0 : ℝ), g x ≤ M ^ 2) :
    ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ≤ M := by
  classical
  by_cases hmem : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a)
  · obtain ⟨hu_int, hsq⟩ := EnergyDom.norm_sq_int hmem
    have hnorm_eq : ∀ x, ‖(u x : ℂ)‖ ^ 2 * gw a x = u x ^ 2 * gw a x := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hint_le : ∫ x in Ioi (0 : ℝ), ‖(u x : ℂ)‖ ^ 2 * gw a x ≤ ∫ x in Ioi (0 : ℝ), g x :=
      setIntegral_mono_on hu_int hg_int measurableSet_Ioi fun x hx => by rw [hnorm_eq x]; exact hle x hx
    have hsq_le : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 ≤ M ^ 2 := by linarith only [hsq, hint_le, hI]
    nlinarith only [hsq_le, norm_nonneg (R10.toLpOU a (fun x => (u x : ℂ))), hM]
  · simp [R10.toLpOU, hmem, hM]

/-- Pointwise bound on `|S.sigmaFn u v|` from `|S.pinCoeff i|`, `‖S.psi i‖`, and `‖toLpOU‖`. -/
private lemma abs_sigmaFn_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (u v : ℝ → ℝ) :
    |S.sigmaFn u v| ≤
      (|S.pinCoeff .weak| * ‖S.psi .weak‖ + |S.pinCoeff .amp| * ‖S.psi .amp‖) *
        (‖R10.toLpOU a (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a (fun x => (v x : ℂ))‖) := by
  set U : H2Space a := (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))
  have hU_le : ‖U‖ ≤ ‖R10.toLpOU a (fun x => (u x : ℂ))‖ + ‖R10.toLpOU a (fun x => (v x : ℂ))‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hpsi : ∀ i : ModeIdx, |S.psiFn i u v| ≤ ‖S.psi i‖ * ‖U‖ := fun i => by
    unfold FiveModeData.psiFn
    exact (Complex.abs_re_le_norm _).trans ((S.psi i).le_opNorm U)
  unfold FiveModeData.sigmaFn
  have htri := abs_add_le (S.pinCoeff .weak * S.psiFn .weak u v) (S.pinCoeff .amp * S.psiFn .amp u v)
  rw [abs_mul, abs_mul] at htri
  have h1 := mul_le_mul_of_nonneg_left (hpsi .weak) (abs_nonneg (S.pinCoeff .weak))
  have h2 := mul_le_mul_of_nonneg_left (hpsi .amp) (abs_nonneg (S.pinCoeff .amp))
  have hsum : |S.sigmaFn u v| ≤ (|S.pinCoeff .weak| * ‖S.psi .weak‖ + |S.pinCoeff .amp| * ‖S.psi .amp‖) * ‖U‖ := by
    unfold FiveModeData.sigmaFn; linarith only [htri, h1, h2]
  exact hsum.trans (mul_le_mul_of_nonneg_left hU_le (by positivity))

private lemma abs_h_le_one_of_A_bounds {h : ℝ} (hlo : 1 / 2 ≤ Real.exp (2 * h)) (hhi : Real.exp (2 * h) ≤ 2) :
    |h| ≤ 1 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 := Real.log_le_log two_pos h1; rwa [Real.log_exp] at h2
  have hup : 2 * h ≤ Real.log 2 := by
    have := Real.log_le_log (Real.exp_pos _) hhi; rwa [Real.log_exp] at this
  have hdn : -Real.log 2 ≤ 2 * h := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hlo
    rw [Real.log_exp, one_div, Real.log_inv] at h1; linarith only [h1]
  rw [abs_le]; exact ⟨by linarith only [hdn, hlog2], by linarith only [hup, hlog2]⟩

set_option maxHeartbeats 2500000 in
/-- **C5 Helper 2 (`Need.TubeImpliesInputs` part (3), verbatim)**: proves the `σ(DV)` and
`σ((1 - χ(λ·)) F_a)` bounds of paper lines 30520–30523 for `Φ.PF`. -/
theorem finalData_tubeImpliesInputs_part3 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff C.R χ) :
    ∃ (Nσ : PosPoly) (βt₃ : ℝ), Φ.β₁ ≤ βt₃ ∧
      ∀ (M₀ CD CG : PosPoly) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : Φ.β₁ ≤ y.β),
        βt₃ ≤ y.β →
        1 / 2 ≤ y.A → y.A ≤ 2 → C.Kminus / 2 ≤ y.K → y.K ≤ C.Kplus →
        let a := y.a ν; let P := y.P ν; let Δ := deltaScale M₀ ρ a y.β
        let S := Φ.PF.five y.β hβ
        let Wu := y.filtWu Φ.PF ρ χ F T hβ; let Wv := y.filtWv Φ.PF ρ χ F T hβ
        let DVu := dilOp (y.cutVu ν ρ χ F); let DVv := dilOp (y.cutVv ν ρ χ T)
        let DWu := dilOp Wu; let DWv := dilOp Wv
        let xc := cutPoint (-C.K) P
        y.gaugeG Φ.PF ρ χ F T hβ = 0 →
        |y.modeQ Φ.PF ρ χ F T hβ .weak| + |y.modeQ Φ.PF ρ χ F T hβ .amp| ≤ P * Δ →
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
          CD.eval a →
        (∀ x ∈ Icc 0 xc,
          |DVu x| ≤ CG.eval a * y.mu ν * P * Δ / gwNu a ν x ∧
          |DVv x| ≤ CG.eval a * Δ * (1 + x ^ 2 / gw a x)) →
        (∀ x ≥ xc, |DVu x| + |DVv x| ≤ CG.eval a * P * Δ * (1 + x) ^ 4) →
        |S.sigmaFn DVu DVv| ≤ Nσ.eval a * (CD.eval a + CG.eval a + 1) * P ^ (-(1 / 2 : ℝ)) * Δ ∧
        |S.sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν y.β x)
          (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν y.β x)| ≤ P ^ (-C.H) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hR0 : 0 < C.R := C.hR_pos
  have hKm0 : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm0 C.hKmp
  -- 1. Pin coeff bounds (`Npin`) and dual functional norm bounds (`Kw, KN`)
  obtain ⟨Npin, βpin, _, hPin_bd⟩ := finalData_centralpinv4_theorem_all Φ 1 le_rfl
  obtain ⟨_, _, _, _, _, KN, Kw, _, _, _, _, _, _, _, _, hKN0, hKw0, _, _, βid, _, hId_all⟩ :=
    Dyn.VI.fiveMode_identify_central Φ.PF (K_strip := 1) (Hexp := 1) (q := 0) zero_le_one one_pos le_rfl
  -- 2. Auxiliary profile & asymptotic bounds
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βmu, _, hmu_exp⟩ := refMu_le_exp_nu hν1 hν2
  obtain ⟨βfa, _, hFa_poly⟩ := refFa_poly_bound hν1 hν2
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  -- Gaussian integral constants `M8 = ∫_{Ioi 0} (1 + t)^8 * gw 1 t`, `M2 = ∫_{Ioi 0} (1 + t)^2 * gw 1 t`
  have hM8_int : IntegrableOn (fun t => (1 + t) ^ (8 : ℝ) * gw 1 t) (Ioi 0) :=
    integrableOn_poly_gw' (r := 8) (b := 1) (by norm_num) one_pos
  have hM2_int : IntegrableOn (fun t => (1 + t) ^ (2 : ℝ) * gw 1 t) (Ioi 0) :=
    integrableOn_poly_gw' (r := 2) (b := 1) (by norm_num) one_pos
  set M8 : ℝ := max (∫ t in Ioi (0 : ℝ), (1 + t) ^ (8 : ℝ) * gw 1 t) 1
  have hM8_ge1 : 1 ≤ M8 := le_max_right _ _
  have hM8_pos : 0 < M8 := by linarith only [hM8_ge1]
  set M2 : ℝ := max (∫ t in Ioi (0 : ℝ), (1 + t) ^ (2 : ℝ) * gw 1 t) 1
  have hM2_ge1 : 1 ≤ M2 := le_max_right _ _
  have hM2_pos : 0 < M2 := by linarith only [hM2_ge1]
  -- Fixed PosPolys for `‖S.psi‖`, `|S.pinCoeff| * ‖S.psi‖`, and `Nσ`
  let Kpsi : ℝ := Kw + KN + 1
  have hKpsi0 : 0 < Kpsi := by dsimp only [Kpsi]; linarith only [hKw0, hKN0]
  let Npsi : PosPoly := Npin.mul (PosPoly.oneAddPow Kpsi hKpsi0 19)
  -- `‖toLpOU DVu‖ + ‖toLpOU DVv‖ ≤ N_x2(a) * CG(a) * √P * Δ`
  set C_x2 : ℝ := 4 * (10 ^ 6 + 3 + 64 * √M8)
  have hCx2_pos : 0 < C_x2 := by positivity
  let N_x2 : PosPoly := PosPoly.oneAddPow C_x2 hCx2_pos 7
  let Nσ : PosPoly := Npsi.mul N_x2
  -- Thresholds for `0 < xc < 1`, `a * (1 - xc) ≤ 1`, and huge `Ξ`
  set βA_K : ℝ := Real.exp (192 * (C.K + |innerC0| + 1))
  set cB : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hcB0 : 0 < cB := Real.rpow_pos_of_pos (by positivity) _
  -- Need `Ξ ≥ max 4 (log (120 * √M2 * Npsi(3 log β) * (6 β * 3 log β)^(C.H + 1)))`!
  -- Actually `B / 4 ≥ (cB / 4) * β` and `Ξ ≥ C.R * exp (B / 4 - 2)`!
  -- Even simpler: `exp (-(Ξ)) ≤ (120 * √M2 * Npsi(a) * P^C.H)^(-2)` once
  -- `2 * log (120 * √M2 * Npsi(a) * P^C.H) ≤ Ξ`!
  -- Bound `Npsi(a) ≤ Cpsi * (a + 1)^d` and `P ≤ 6 * β^2`, so `120 * √M2 * Npsi(a) * P^C.H ≤ C_tail * (β + 1)^D`!
  -- And `Ξ ≥ C.R * exp ((cB / 4) * β - 2) ≥ C_tail * (β + 1)^D` for large `β`!
  -- Wait: since `t ≤ exp t` for all `t`, we only need `Ξ ≥ 2 * (120 * √M2 * Npsi(a) * P^C.H) ≤ 2 * C_tail * (β + 1)^D`!!
  -- Even cleaner: `exp(-Ξ) ≤ 1 / Ξ^2` (since `1 + Ξ + Ξ^2/2 ≤ exp Ξ`), NO wait `Ξ^2 / 2 ≤ exp Ξ` for `Ξ ≥ 0`!
  -- So we only need `120 * √M2 * Npsi(a) * P^C.H ≤ Ξ` (Wait: `√2 * 120 * √M2 * Npsi(a) * P^C.H ≤ Ξ` gives
  -- `(120 * √M2 * Npsi(a) * P^C.H)^2 * exp (-Ξ) ≤ Ξ^2 / 2 * exp(-Ξ) ≤ 1`!!)!
  -- AND `Npsi.eval (3 log β) * β^(-1) → 0` (`tendsto_eval_three_log_mul_rpow_neg`), so `Npsi.eval a ≤ β` for `β ≥ β_npsi`!!
  -- AND `P^C.H ≤ (6 * β^2)^(⌈C.H⌉₊)`! Let `kH : ℕ := ⌈C.H⌉₊`!
  -- Then `200 * √M2 * Npsi(a) * P^C.H ≤ 200 * √M2 * 6^kH * (β + 1)^(2 * kH + 1)`!
  -- And `C.R * exp ((cB / 4) * β - 2)` beats `200 * √M2 * 6^kH * (β + 1)^(2 * kH + 1)` by `eventually_poly_le_exp`!!
  obtain ⟨β_npsi, hNpsi_ev⟩ := Filter.eventually_atTop.mp
    ((Npsi.tendsto_eval_three_log_mul_rpow_neg one_pos).eventually (Iic_mem_nhds one_pos))
  set kH : ℕ := Nat.ceil C.H
  set C_tail : ℝ := (200 * √M2 * (6 : ℝ) ^ kH + 10) / C.R * Real.exp 2
  have hCtail0 : 0 < C_tail := by positivity
  obtain ⟨β_Xi, hXi_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp C_tail (cB / 4) (2 * kH + 1) (by positivity))
  set βt₃ : ℝ := max (max (max Φ.β₁ βpin) (max βid βcf))
    (max (max (max βmu βfa) (max βB7 βA_K)) (max (max β_npsi β_Xi) (Real.exp 25)))
  refine ⟨Nσ, βt₃, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro M₀ CD CG F T y hβ hβ_ge hAlo hAhi hKlo hKhi
  dsimp only
  intro _hG0 _hQ_le _hPrep hT9_cold hT9_hot
  -- Unpack thresholds
  have hb_pin : βpin ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ_ge
  have hb_id : βid ≤ y.β := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ_ge
  have hb_cf : βcf ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ_ge
  have hb_mu : βmu ≤ y.β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβ_ge
  have hb_fa : βfa ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβ_ge
  have hb_B7 : βB7 ≤ y.β := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβ_ge
  have hb_AK : βA_K ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβ_ge
  have hb_npsi : β_npsi ≤ y.β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβ_ge
  have hb_Xi : β_Xi ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβ_ge
  have hb_e25 : Real.exp 25 ≤ y.β := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβ_ge
  -- Aliases & basic facts
  set a := y.a ν
  set P := y.P ν
  set μ := y.mu ν
  set Δ := deltaScale M₀ ρ a y.β
  set S := Φ.PF.five y.β hβ
  set xc := cutPoint (-C.K) P
  have hCF := hcf y.β hb_cf ν hνI
  have ha50 : 50000 ≤ a := hCF.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha0 : 0 < a := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hPβ : y.β ≤ P := hCF.hPβ
  have hloga : Real.log y.β ≤ a := hCF.hloga
  have halog : a ≤ 3 * Real.log y.β := hCF.halog
  have hPβa : P ≤ 2 * y.β * a := hCF.hPβa
  have hlogP_a : Real.log P ≤ a := hCF.hlogP
  have hβ_gt2 : 2 ≤ y.β := by linarith only [Real.add_one_le_exp (25 : ℝ), hb_e25]
  have hβ0 : 0 < y.β := by linarith only [hβ_gt2]
  have hK0 : 0 < y.K := by linarith only [hKm0, hKlo]
  have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
  have hCG0 : 0 ≤ CG.eval a := CG.eval_nonneg ha0.le
  have hlogβ25 : 25 ≤ Real.log y.β := by
    have hl := Real.log_le_log (Real.exp_pos 25) hb_e25; rwa [Real.log_exp] at hl
  have hlogP_ge10 : 10 ≤ Real.log P := by
    have hl := Real.log_le_log hβ0 hPβ; linarith only [hl, hlogβ25]
  -- `Pstar` vs `exp(a / 2)`
  obtain ⟨hP_lo_exp, hP_hi_exp⟩ := Pstar_bounds ha1
  have hexp_le_P : Real.exp (a / 2) ≤ P := by
    have h1 : 1 ≤ √a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have h2 : Real.exp (a / 2) ≤ √a * Real.exp (a / 2) := le_mul_of_one_le_left (Real.exp_pos _).le h1
    exact h2.trans hP_lo_exp
  have hexp_neg_le : Real.exp (-(a / 2)) ≤ 4 * a / P := by
    rw [le_div_iff₀ hP0]
    have hsq_le : √a ≤ a := by
      have : √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
      rwa [Real.sqrt_sq ha0.le] at this
    have hP_4a : P ≤ 4 * a * Real.exp (a / 2) :=
      hP_hi_exp.trans (mul_le_mul_of_nonneg_right (by linarith only [hsq_le]) (Real.exp_pos _).le)
    calc Real.exp (-(a / 2)) * P ≤ Real.exp (-(a / 2)) * (4 * a * Real.exp (a / 2)) :=
          mul_le_mul_of_nonneg_left hP_4a (Real.exp_pos _).le
      _ = 4 * a * (Real.exp (-(a / 2)) * Real.exp (a / 2)) := by ring
      _ = 4 * a := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- `|S.pinCoeff .weak| * ‖S.psi .weak‖ + |S.pinCoeff .amp| * ‖S.psi .amp‖ ≤ Npsi.eval a / P`
  have hSigma_coef : |S.pinCoeff .weak| * ‖S.psi .weak‖ + |S.pinCoeff .amp| * ‖S.psi .amp‖ ≤
      Npsi.eval a / P := by
    have hcw : |S.pinCoeff .weak| ≤ Npin.eval a / P := (hPin_bd y.β hβ hb_pin .weak (by simp [centralModes])).1
    have hca : |S.pinCoeff .amp| ≤ Npin.eval a / P := (hPin_bd y.β hβ hb_pin .amp (by simp [centralModes])).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hψw, hψa, _⟩ := hId_all y.β hβ hb_id
    have h1a19 : (a + 1) ^ 18 ≤ (a + 1) ^ 19 := pow_le_pow_right₀ (by linarith only [ha0]) (by norm_num)
    have hsum_ψ : ‖S.psi .weak‖ + ‖S.psi .amp‖ ≤ Kpsi * (1 + a) ^ 19 := by
      have h1 : ‖S.psi .weak‖ ≤ Kw * (a + 1) ^ 19 := hψw.trans (mul_le_mul_of_nonneg_left h1a19 hKw0)
      have h2 : ‖S.psi .amp‖ ≤ KN * (a + 1) ^ 19 := hψa
      have heq : (a + 1) ^ 19 = (1 + a) ^ 19 := by ring
      rw [heq] at h1 h2
      dsimp only [Kpsi]; nlinarith only [h1, h2, pow_nonneg (show 0 ≤ 1 + a by linarith only [ha0]) 19]
    have hNpsi_eq : Npsi.eval a = Npin.eval a * (Kpsi * (1 + a) ^ 19) := by
      simp only [Npsi, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    calc |S.pinCoeff .weak| * ‖S.psi .weak‖ + |S.pinCoeff .amp| * ‖S.psi .amp‖
        ≤ (Npin.eval a / P) * ‖S.psi .weak‖ + (Npin.eval a / P) * ‖S.psi .amp‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hcw (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hca (norm_nonneg _))
      _ = (Npin.eval a / P) * (‖S.psi .weak‖ + ‖S.psi .amp‖) := by ring
      _ ≤ (Npin.eval a / P) * (Kpsi * (1 + a) ^ 19) :=
          mul_le_mul_of_nonneg_left hsum_ψ (div_nonneg (Npin.eval_nonneg ha0.le) hP0.le)
      _ = Npsi.eval a / P := by rw [hNpsi_eq]; ring
  -- Cut-point facts: `0 < xc < 1` and `a * (1 - xc) ≤ 1`
  have hP3 : a ^ 3 / 48 ≤ P := by
    have h1 : a ^ 4 / 384 ≤ P := Pstar_ge_pow4 ha1
    have h2 : a ^ 3 / 48 ≤ a ^ 4 / 384 := by nlinarith only [ha50, pow_nonneg ha0.le 3]
    linarith only [h1, h2]
  have hCK_pos : 0 < C.K := by linarith only [C.hKf, C.hK_ge_Kf]
  have hAK_le : 192 * (C.K + |innerC0| + 1) ≤ a := by
    have hl := Real.log_le_log (Real.exp_pos _) hb_AK; rw [Real.log_exp] at hl; exact hl.trans hloga
  have hkpK : 4 * (C.K * Real.log P + |innerC0|) ≤ P :=
    VIIC.kp_small_of_a3 ha50 hCK_pos.le hAK_le (by linarith only [hlogP_a, ha1]) hP3
  have hxc_pos : 0 < xc := by
    unfold xc cutPoint
    have h1 : (C.K * Real.log P + innerC0) / P ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hkpK, le_abs_self innerC0]
    have e : 1 + (-C.K * Real.log P - innerC0) / P = 1 - (C.K * Real.log P + innerC0) / P := by ring
    linarith only [h1, e]
  have hxc_lt1 : xc < 1 := by
    unfold xc cutPoint
    have hCK8 : 8 ≤ C.K := by linarith only [C.hKf, C.hK_ge_Kf]
    have hnum : 0 < C.K * Real.log P + innerC0 := by nlinarith only [hCK8, hlogP_ge10, innerC0_bounds.1]
    have hdiv : 0 < (C.K * Real.log P + innerC0) / P := div_pos hnum hP0
    have e : 1 + (-C.K * Real.log P - innerC0) / P = 1 - (C.K * Real.log P + innerC0) / P := by ring
    linarith only [hdiv, e]
  have ha_1mxc : a * (1 - xc) ≤ 1 := by
    have h1m : 1 - xc = (C.K * Real.log P + innerC0) / P := by unfold xc cutPoint; ring
    rw [h1m, mul_div_assoc', div_le_one hP0]
    have hnum : C.K * Real.log P + innerC0 ≤ (C.K + |innerC0| + 1) * a := by
      have h1 : C.K * Real.log P ≤ C.K * a := mul_le_mul_of_nonneg_left hlogP_a hCK_pos.le
      have h2 : innerC0 ≤ |innerC0| * a := (le_abs_self innerC0).trans (le_mul_of_one_le_right (abs_nonneg _) ha1)
      nlinarith only [h1, h2, ha1]
    have hmul : a * (C.K * Real.log P + innerC0) ≤ (C.K + |innerC0| + 1) * a ^ 2 := by
      have := mul_le_mul_of_nonneg_left hnum ha0.le; linarith only [this]
    have h2 : (C.K + |innerC0| + 1) * a ^ 2 ≤ a ^ 3 / 48 := by
      have : 48 * (C.K + |innerC0| + 1) ≤ a := by linarith only [hAK_le, abs_nonneg innerC0, hCK_pos]
      nlinarith only [this, sq_nonneg a]
    linarith only [hmul, h2, hP3]
  -- Common hot-tail Gaussian bound for `x ≥ xc`: `gw a x ≤ exp 1 * (4 * a / P) * gw 1 (x - xc)`
  have hgw_hot : ∀ x ≥ xc, gw a x ≤ Real.exp 1 * (4 * a / P) * gw 1 (x - xc) := by
    intro x hx
    have h1 : a / 2 - 1 + (x - xc) ^ 2 / 2 ≤ a * x ^ 2 / 2 := by
      have hsq : xc ^ 2 + (x - xc) ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_pos, hx]
      have hxc2 : 1 - 2 * (1 - xc) ≤ xc ^ 2 := by nlinarith only [sq_nonneg (1 - xc)]
      have ha_xc2 : a * (1 - 2 * (1 - xc)) + a * (x - xc) ^ 2 ≤ a * x ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hxc2.trans (by linarith only [hsq] : xc ^ 2 ≤ x ^ 2 - (x - xc) ^ 2)) ha0.le
        linarith only [this]
      have hax : (x - xc) ^ 2 ≤ a * (x - xc) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ha1
      linarith only [ha_xc2, ha_1mxc, hax]
    have h2 : gw a x ≤ Real.exp 1 * Real.exp (-(a / 2)) * gw 1 (x - xc) := by
      unfold gw
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [h1]
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_neg_le (Real.exp_pos 1).le) (gw_pos 1 (x - xc)).le)
  -- Shifted integral `∫ x in Ioi xc, (1 + (x - xc))^8 * gw 1 (x - xc) ≤ M8`
  have hshift_int : IntegrableOn (fun x => (1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc)) (Ioi xc) ∧
      ∫ x in Ioi xc, (1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc) ≤ M8 := by
    have hEq : (Ioi xc).indicator (fun x => (1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc)) =
        fun x => (Ioi (0 : ℝ)).indicator (fun t => (1 + t) ^ (8 : ℝ) * gw 1 t) (x - xc) := by
      funext x; by_cases hx : xc < x <;> simp [Set.indicator, hx, sub_pos]
    have hint_ind : Integrable ((Ioi (0 : ℝ)).indicator (fun t => (1 + t) ^ (8 : ℝ) * gw 1 t)) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hM8_int
    have hint : IntegrableOn (fun x => (1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc)) (Ioi xc) := by
      rw [← integrable_indicator_iff measurableSet_Ioi, hEq]
      exact hint_ind.comp_sub_right xc
    have heq : ∫ x in Ioi xc, (1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc) =
        ∫ t in Ioi (0 : ℝ), (1 + t) ^ (8 : ℝ) * gw 1 t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, hEq,
        integral_sub_right_eq_self]
    exact ⟨hint, heq.le.trans (le_max_left _ _)⟩
  -- Part 3A: `|S.sigmaFn DVu DVv| ≤ Nσ(a) * (CD(a) + CG(a) + 1) * P^(-1/2) * Δ`
  have hPart3A : |S.sigmaFn (dilOp (y.cutVu ν ρ χ F)) (dilOp (y.cutVv ν ρ χ T))| ≤
      Nσ.eval a * (CD.eval a + CG.eval a + 1) * P ^ (-(1 / 2 : ℝ)) * Δ := by
    set Ku : ℝ := 4 * 10 ^ 12 * a ^ 13 * CG.eval a ^ 2 * P * Δ ^ 2
    set Kv : ℝ := 4 * CG.eval a ^ 2 * P * Δ ^ 2
    set Khot : ℝ := 4 * Real.exp 1 * 2 ^ 8 * a * CG.eval a ^ 2 * P * Δ ^ 2
    have hKu0 : 0 ≤ Ku := by positivity
    have hKv0 : 0 ≤ Kv := by positivity
    have hKhot0 : 0 ≤ Khot := by positivity
    have hhot_pt : ∀ x ≥ xc,
        (dilOp (y.cutVu ν ρ χ F) x ^ 2 + dilOp (y.cutVv ν ρ χ T) x ^ 2) * gw a x ≤
          Khot * ((1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc)) := by
      intro x hx
      have hsum := hT9_hot x hx
      have h1x : 1 + x ≤ 2 * (1 + (x - xc)) := by linarith only [hxc_lt1, hx]
      have h1x_nn : 0 ≤ 1 + x := by linarith only [hxc_pos, hx]
      have hsq : dilOp (y.cutVu ν ρ χ F) x ^ 2 + dilOp (y.cutVv ν ρ χ T) x ^ 2 ≤
          (CG.eval a * P * Δ) ^ 2 * 2 ^ 8 * (1 + (x - xc)) ^ (8 : ℝ) := by
        have h1 : |dilOp (y.cutVu ν ρ χ F) x| ^ 2 + |dilOp (y.cutVv ν ρ χ T) x| ^ 2 ≤
            (|dilOp (y.cutVu ν ρ χ F) x| + |dilOp (y.cutVv ν ρ χ T) x|) ^ 2 := by
          nlinarith only [abs_nonneg (dilOp (y.cutVu ν ρ χ F) x), abs_nonneg (dilOp (y.cutVv ν ρ χ T) x)]
        have h2 : (|dilOp (y.cutVu ν ρ χ F) x| + |dilOp (y.cutVv ν ρ χ T) x|) ^ 2 ≤
            (CG.eval a * P * Δ * (1 + x) ^ 4) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hsum 2
        have h3 : (1 + x) ^ 8 ≤ 2 ^ 8 * (1 + (x - xc)) ^ (8 : ℝ) := by
          calc (1 + x) ^ 8 ≤ (2 * (1 + (x - xc))) ^ 8 := pow_le_pow_left₀ h1x_nn h1x 8
            _ = 2 ^ 8 * (1 + (x - xc)) ^ (8 : ℕ) := mul_pow _ _ 8
            _ = 2 ^ 8 * (1 + (x - xc)) ^ (8 : ℝ) := by rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [← sq_abs (dilOp (y.cutVu ν ρ χ F) x), ← sq_abs (dilOp (y.cutVv ν ρ χ T) x)]
        calc |dilOp (y.cutVu ν ρ χ F) x| ^ 2 + |dilOp (y.cutVv ν ρ χ T) x| ^ 2
            ≤ (CG.eval a * P * Δ * (1 + x) ^ 4) ^ 2 := h1.trans h2
          _ = (CG.eval a * P * Δ) ^ 2 * (1 + x) ^ 8 := by ring
          _ ≤ (CG.eval a * P * Δ) ^ 2 * (2 ^ 8 * (1 + (x - xc)) ^ (8 : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = (CG.eval a * P * Δ) ^ 2 * 2 ^ 8 * (1 + (x - xc)) ^ (8 : ℝ) := by ring
      calc (dilOp (y.cutVu ν ρ χ F) x ^ 2 + dilOp (y.cutVv ν ρ χ T) x ^ 2) * gw a x
          ≤ ((CG.eval a * P * Δ) ^ 2 * 2 ^ 8 * (1 + (x - xc)) ^ (8 : ℝ)) *
              (Real.exp 1 * (4 * a / P) * gw 1 (x - xc)) :=
            mul_le_mul hsq (hgw_hot x hx) (gw_pos a x).le (by positivity)
        _ = Khot * ((1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc)) := by dsimp only [Khot]; field_simp [hP0.ne']
    -- Build piecewise dominator `gU, gV` on `Ioi 0 = Ioc 0 xc ∪ Ioi xc`
    have hpiece : ∀ (K : ℝ), 0 ≤ K →
        let g : ℝ → ℝ := fun x => if x ≤ xc then K else Khot * ((1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc))
        IntegrableOn g (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), g x ≤ K + Khot * M8 := by
      intro K hK
      set g : ℝ → ℝ := fun x => if x ≤ xc then K else Khot * ((1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc))
      have hunion : Ioi (0 : ℝ) = Ioc 0 xc ∪ Ioi xc := (Ioc_union_Ioi_eq_Ioi hxc_pos.le).symm
      have hg_Ioc : IntegrableOn g (Ioc 0 xc) :=
        IntegrableOn.congr_fun (integrableOn_const (C := K) (hs := measure_Ioc_lt_top.ne))
          (fun x hx => by simp [g, hx.2]) measurableSet_Ioc
      have hg_Ioi : IntegrableOn g (Ioi xc) :=
        IntegrableOn.congr_fun (hshift_int.1.const_mul Khot)
          (fun x hx => by simp [g, not_le.mpr (mem_Ioi.mp hx)]) measurableSet_Ioi
      have hg_int : IntegrableOn g (Ioi 0) := by rw [hunion]; exact hg_Ioc.union hg_Ioi
      have hI : ∫ x in Ioi (0 : ℝ), g x ≤ K + Khot * M8 := by
        rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg_Ioc hg_Ioi]
        have hI1 : ∫ x in Ioc 0 xc, g x ≤ K := by
          have heq : ∫ x in Ioc 0 xc, g x = ∫ _ in Ioc 0 xc, K :=
            setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp [g, hx.2]
          rw [heq, setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [hxc_pos]),
            smul_eq_mul, sub_zero]
          nlinarith only [hxc_lt1, hK]
        have hI2 : ∫ x in Ioi xc, g x ≤ Khot * M8 := by
          have heq : ∫ x in Ioi xc, g x = Khot * ∫ x in Ioi xc, (1 + (x - xc)) ^ (8 : ℝ) * gw 1 (x - xc) := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp [g, not_le.mpr (mem_Ioi.mp hx)]
          rw [heq]; exact mul_le_mul_of_nonneg_left hshift_int.2 hKhot0
        linarith only [hI1, hI2]
      exact ⟨hg_int, hI⟩
    -- Bound `‖toLpOU DVu‖`
    have hMu_norm : ‖R10.toLpOU a (fun x => (dilOp (y.cutVu ν ρ χ F) x : ℂ))‖ ≤
        (2 * 10 ^ 6 * a ^ 7 + 64 * √M8 * a) * CG.eval a * √P * Δ := by
      set Mu := (2 * 10 ^ 6 * a ^ 7 + 64 * √M8 * a) * CG.eval a * √P * Δ
      obtain ⟨hg_int, hI⟩ := hpiece Ku hKu0
      refine norm_toLpOU_le_of_dom (by positivity) hg_int (fun x hx => ?_) ?_
      · by_cases hle : x ≤ xc
        · simp only [hle, ↓reduceIte]
          have hdu := (hT9_cold x ⟨(mem_Ioi.mp hx).le, hle⟩).1
          have hμ_exp' : μ ≤ 10 ^ 6 * a ^ 6 * Real.exp (-(a / (2 * ν))) := hmu_exp y.β hb_mu
          have hsq_u : dilOp (y.cutVu ν ρ χ F) x ^ 2 ≤ (CG.eval a * μ * P * Δ) ^ 2 / gwNu a ν x ^ 2 := by
            rw [← sq_abs, ← div_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) hdu 2
          have hexp_ratio : gw a x / gwNu a ν x ^ 2 ≤ Real.exp (a / ν) * Real.exp (-(a / 2)) := by
            unfold gw gwNu
            rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hx2 : x ^ 2 ≤ 1 := by nlinarith only [mem_Ioi.mp hx, hle, hxc_lt1]
            have hcoef : 0 < 1 / ν - 1 / 2 := by
              have : 1 < ν⁻¹ := (one_lt_inv₀ hν0).mpr hν2
              rw [one_div]; linarith only [this]
            have h1 : a * (1 / ν - 1 / 2) * x ^ 2 ≤ a * (1 / ν - 1 / 2) * 1 :=
              mul_le_mul_of_nonneg_left hx2 (mul_nonneg ha0.le hcoef.le)
            have e1 : -(a * x ^ 2) / 2 - ↑(2 : ℕ) * (-(a / ν * x ^ 2) / 2) = a * (1 / ν - 1 / 2) * x ^ 2 := by
              push_cast; ring
            have e2 : a / ν + -(a / 2) = a * (1 / ν - 1 / 2) * 1 := by ring
            linarith only [h1, e1, e2]
          have hμ2_exp : μ ^ 2 * Real.exp (a / ν) ≤ (10 ^ 6 * a ^ 6) ^ 2 := by
            have h1 : μ * Real.exp (a / (2 * ν)) ≤ 10 ^ 6 * a ^ 6 := by
              have := mul_le_mul_of_nonneg_right hμ_exp' (Real.exp_pos (a / (2 * ν))).le
              rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
            have h2 := pow_le_pow_left₀ (mul_nonneg hCF.hmu.le (Real.exp_pos _).le) h1 2
            rw [mul_pow, ← Real.exp_nat_mul] at h2
            have he : (↑(2 : ℕ) : ℝ) * (a / (2 * ν)) = a / ν := by push_cast; field_simp [hν0.ne']
            rwa [he] at h2
          calc dilOp (y.cutVu ν ρ χ F) x ^ 2 * gw a x
              ≤ ((CG.eval a * μ * P * Δ) ^ 2 / gwNu a ν x ^ 2) * gw a x :=
                mul_le_mul_of_nonneg_right hsq_u (gw_pos a x).le
            _ = (CG.eval a * P * Δ) ^ 2 * (μ ^ 2 * (gw a x / gwNu a ν x ^ 2)) := by ring
            _ ≤ (CG.eval a * P * Δ) ^ 2 * (μ ^ 2 * (Real.exp (a / ν) * Real.exp (-(a / 2)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ratio (sq_nonneg μ)) (sq_nonneg _)
            _ = (CG.eval a * P * Δ) ^ 2 * ((μ ^ 2 * Real.exp (a / ν)) * Real.exp (-(a / 2))) := by ring
            _ ≤ (CG.eval a * P * Δ) ^ 2 * ((10 ^ 6 * a ^ 6) ^ 2 * (4 * a / P)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hμ2_exp hexp_neg_le (Real.exp_pos _).le (by positivity)) (sq_nonneg _)
            _ = Ku := by dsimp only [Ku]; field_simp [hP0.ne']
        · simp only [hle, ↓reduceIte]
          exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos a x).le).trans
            (hhot_pt x (le_of_not_ge hle))
      · refine hI.trans ?_
        have hKu_le : Ku ≤ (2 * 10 ^ 6 * a ^ 7 * CG.eval a * √P * Δ) ^ 2 := by
          dsimp only [Ku]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP0.le]
          have ha13 : a ^ 13 ≤ a ^ 14 := by
            have : a ^ 13 * 1 ≤ a ^ 13 * a := mul_le_mul_of_nonneg_left ha1 (pow_nonneg ha0.le 13)
            linarith only [this, show a ^ 13 * a = a ^ 14 by ring]
          have hcoef : 4 * 10 ^ 12 * a ^ 13 ≤ (2 * 10 ^ 6 * a ^ 7) ^ 2 := by
            have : (2 * 10 ^ 6 * a ^ 7) ^ 2 = 4 * 10 ^ 12 * a ^ 14 := by ring
            linarith only [this, ha13]
          have hfac := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ CG.eval a ^ 2 * P * Δ ^ 2 by positivity)
          linarith only [hfac]
        have hKhot_le : Khot * M8 ≤ (64 * √M8 * a * CG.eval a * √P * Δ) ^ 2 := by
          dsimp only [Khot]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM8_pos.le, Real.sq_sqrt hP0.le]
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have ha12 : a ≤ a ^ 2 := by nlinarith only [ha1]
          have h1 : 4 * Real.exp 1 * 2 ^ 8 * a * M8 ≤ 64 ^ 2 * M8 * a ^ 2 := by
            have h1' : 4 * Real.exp 1 * 2 ^ 8 * a ≤ 64 ^ 2 * a ^ 2 := by nlinarith only [he1, ha12, ha0]
            have hm := mul_le_mul_of_nonneg_right h1' hM8_pos.le; linarith only [hm]
          have hfac := mul_le_mul_of_nonneg_right h1 (show 0 ≤ CG.eval a ^ 2 * P * Δ ^ 2 by positivity)
          linarith only [hfac]
        have hcross : (2 * 10 ^ 6 * a ^ 7 * CG.eval a * √P * Δ) ^ 2 + (64 * √M8 * a * CG.eval a * √P * Δ) ^ 2 ≤ Mu ^ 2 := by
          dsimp only [Mu]
          have hA0 : 0 ≤ 2 * 10 ^ 6 * a ^ 7 * CG.eval a * √P * Δ := by positivity
          have hB0 : 0 ≤ 64 * √M8 * a * CG.eval a * √P * Δ := by positivity
          have heq : (2 * 10 ^ 6 * a ^ 7 + 64 * √M8 * a) * CG.eval a * √P * Δ =
              2 * 10 ^ 6 * a ^ 7 * CG.eval a * √P * Δ + 64 * √M8 * a * CG.eval a * √P * Δ := by ring
          rw [heq]; nlinarith only [hA0, hB0]
        linarith only [hKu_le, hKhot_le, hcross]
    -- Bound `‖toLpOU DVv‖`
    have hMv_norm : ‖R10.toLpOU a (fun x => (dilOp (y.cutVv ν ρ χ T) x : ℂ))‖ ≤
        (2 + 64 * √M8 * a) * CG.eval a * √P * Δ := by
      set Mv := (2 + 64 * √M8 * a) * CG.eval a * √P * Δ
      obtain ⟨hg_int, hI⟩ := hpiece Kv hKv0
      refine norm_toLpOU_le_of_dom (by positivity) hg_int (fun x hx => ?_) ?_
      · by_cases hle : x ≤ xc
        · simp only [hle, ↓reduceIte]
          have hdv := (hT9_cold x ⟨(mem_Ioi.mp hx).le, hle⟩).2
          have hx1 : x ≤ 1 := hle.trans hxc_lt1.le
          have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
          have hx4 : x ^ 4 ≤ 1 := by
            have : x ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hx0 hx1 4; simpa using this
          have hgw_inv : 1 / gw a x ≤ Real.exp (a / 2) := by
            unfold gw; rw [one_div, ← Real.exp_neg]; apply Real.exp_le_exp.mpr
            have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
            nlinarith only [hx2, ha0]
          have hgw_le1 : gw a x ≤ 1 := by
            unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg x])
          have hsq : dilOp (y.cutVv ν ρ χ T) x ^ 2 ≤
              2 * (CG.eval a * Δ) ^ 2 * (1 + x ^ 4 / gw a x ^ 2) := by
            rw [← sq_abs]
            have h1 : |dilOp (y.cutVv ν ρ χ T) x| ^ 2 ≤ (CG.eval a * Δ * (1 + x ^ 2 / gw a x)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hdv 2
            have h2 : (1 + x ^ 2 / gw a x) ^ 2 ≤ 2 * (1 + x ^ 4 / gw a x ^ 2) := by
              have : 0 ≤ (1 - x ^ 2 / gw a x) ^ 2 := sq_nonneg _
              have e : (x ^ 2 / gw a x) ^ 2 = x ^ 4 / gw a x ^ 2 := by rw [div_pow]; ring
              linarith only [this, e, show (1 + x ^ 2 / gw a x) ^ 2 + (1 - x ^ 2 / gw a x) ^ 2 =
                2 * (1 + (x ^ 2 / gw a x) ^ 2) by ring]
            calc |dilOp (y.cutVv ν ρ χ T) x| ^ 2
                ≤ (CG.eval a * Δ) ^ 2 * (1 + x ^ 2 / gw a x) ^ 2 := by linarith only [h1, show (CG.eval a * Δ * (1 + x ^ 2 / gw a x)) ^ 2 = (CG.eval a * Δ) ^ 2 * (1 + x ^ 2 / gw a x) ^ 2 by ring]
              _ ≤ (CG.eval a * Δ) ^ 2 * (2 * (1 + x ^ 4 / gw a x ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
              _ = 2 * (CG.eval a * Δ) ^ 2 * (1 + x ^ 4 / gw a x ^ 2) := by ring
          have hprod : (1 + x ^ 4 / gw a x ^ 2) * gw a x ≤ 2 * P := by
            have heq : (1 + x ^ 4 / gw a x ^ 2) * gw a x = gw a x + x ^ 4 * (1 / gw a x) := by
              field_simp [(gw_pos a x).ne']
            rw [heq]
            have h1 : x ^ 4 * (1 / gw a x) ≤ 1 * Real.exp (a / 2) :=
              mul_le_mul hx4 hgw_inv (div_nonneg zero_le_one (gw_pos a x).le) zero_le_one
            linarith only [hgw_le1, h1, hexp_le_P, hP1]
          calc dilOp (y.cutVv ν ρ χ T) x ^ 2 * gw a x
              ≤ (2 * (CG.eval a * Δ) ^ 2 * (1 + x ^ 4 / gw a x ^ 2)) * gw a x :=
                mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
            _ = 2 * (CG.eval a * Δ) ^ 2 * ((1 + x ^ 4 / gw a x ^ 2) * gw a x) := by ring
            _ ≤ 2 * (CG.eval a * Δ) ^ 2 * (2 * P) := mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = Kv := by dsimp only [Kv]; ring
        · simp only [hle, ↓reduceIte]
          exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos a x).le).trans
            (hhot_pt x (le_of_not_ge hle))
      · refine hI.trans ?_
        have hKv_le : Kv = (2 * CG.eval a * √P * Δ) ^ 2 := by
          dsimp only [Kv]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP0.le]; ring
        have hKhot_le : Khot * M8 ≤ (64 * √M8 * a * CG.eval a * √P * Δ) ^ 2 := by
          dsimp only [Khot]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM8_pos.le, Real.sq_sqrt hP0.le]
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have ha12 : a ≤ a ^ 2 := by nlinarith only [ha1]
          have h1 : 4 * Real.exp 1 * 2 ^ 8 * a * M8 ≤ 64 ^ 2 * M8 * a ^ 2 := by
            have h1' : 4 * Real.exp 1 * 2 ^ 8 * a ≤ 64 ^ 2 * a ^ 2 := by nlinarith only [he1, ha12, ha0]
            have hm := mul_le_mul_of_nonneg_right h1' hM8_pos.le; linarith only [hm]
          have hfac := mul_le_mul_of_nonneg_right h1 (show 0 ≤ CG.eval a ^ 2 * P * Δ ^ 2 by positivity)
          linarith only [hfac]
        have hcross : (2 * CG.eval a * √P * Δ) ^ 2 + (64 * √M8 * a * CG.eval a * √P * Δ) ^ 2 ≤ Mv ^ 2 := by
          dsimp only [Mv]
          have hA0 : 0 ≤ 2 * CG.eval a * √P * Δ := by positivity
          have hB0 : 0 ≤ 64 * √M8 * a * CG.eval a * √P * Δ := by positivity
          have heq : (2 + 64 * √M8 * a) * CG.eval a * √P * Δ =
              2 * CG.eval a * √P * Δ + 64 * √M8 * a * CG.eval a * √P * Δ := by ring
          rw [heq]; nlinarith only [hA0, hB0]
        linarith only [hKv_le, hKhot_le, hcross]
    -- Combine `hSigma_coef`, `hMu_norm`, `hMv_norm`
    have hsum_norm : ‖R10.toLpOU a (fun x => (dilOp (y.cutVu ν ρ χ F) x : ℂ))‖ +
        ‖R10.toLpOU a (fun x => (dilOp (y.cutVv ν ρ χ T) x : ℂ))‖ ≤
        N_x2.eval a * CG.eval a * √P * Δ := by
      have hcoef : (2 * 10 ^ 6 * a ^ 7 + 64 * √M8 * a) + (2 + 64 * √M8 * a) ≤ N_x2.eval a := by
        simp only [N_x2, PosPoly.eval_oneAddPow, C_x2]
        have h1 : 1 ≤ (1 + a) ^ 7 := one_le_pow₀ (by linarith only [ha0])
        have ha_le : a ≤ (1 + a) ^ 7 := by
          calc a ≤ 1 + a := by linarith only
            _ = (1 + a) ^ 1 := (pow_one _).symm
            _ ≤ (1 + a) ^ 7 := pow_le_pow_right₀ (by linarith only [ha0]) (by norm_num)
        have ha7_le : a ^ 7 ≤ (1 + a) ^ 7 := pow_le_pow_left₀ ha0.le (by linarith only) 7
        nlinarith only [h1, ha_le, ha7_le, Real.sqrt_nonneg M8]
      have hfac := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ CG.eval a * √P * Δ by positivity)
      linarith only [hMu_norm, hMv_norm, hfac]
    have hPrpow : √P / P = P ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hP0.le, div_eq_mul_inv]
      have : P ^ (1 / 2 : ℝ) * P⁻¹ = (P ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hP0, ← Real.rpow_neg hP0.le]; congr 1; norm_num
      exact this
    have hCG_le : CG.eval a ≤ CD.eval a + CG.eval a + 1 := by linarith only [CD.eval_nonneg ha0.le]
    calc |S.sigmaFn (dilOp (y.cutVu ν ρ χ F)) (dilOp (y.cutVv ν ρ χ T))|
        ≤ (|S.pinCoeff .weak| * ‖S.psi .weak‖ + |S.pinCoeff .amp| * ‖S.psi .amp‖) *
            (‖R10.toLpOU a (fun x => (dilOp (y.cutVu ν ρ χ F) x : ℂ))‖ +
              ‖R10.toLpOU a (fun x => (dilOp (y.cutVv ν ρ χ T) x : ℂ))‖) :=
          abs_sigmaFn_le S _ _
      _ ≤ (Npsi.eval a / P) * (N_x2.eval a * CG.eval a * √P * Δ) :=
          mul_le_mul hSigma_coef hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (div_nonneg (Npsi.eval_nonneg ha0.le) hP0.le)
      _ = (Npsi.eval a * N_x2.eval a) * CG.eval a * (√P / P) * Δ := by ring
      _ = Nσ.eval a * CG.eval a * P ^ (-(1 / 2 : ℝ)) * Δ := by rw [← PosPoly.eval_mul, hPrpow]
      _ ≤ Nσ.eval a * (CD.eval a + CG.eval a + 1) * P ^ (-(1 / 2 : ℝ)) * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCG_le (Nσ.eval_nonneg ha0.le))
            (Real.rpow_nonneg hP0.le _)) hΔ0.le
  -- Part 3B: `|S.sigmaFn ((1 - χ(y.lam ρ ·)) refFaU) ((1 - χ(y.lam ρ ·)) refFaV)| ≤ P^(-C.H)`
  have hPart3B : |S.sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν y.β x)
      (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν y.β x)| ≤ P ^ (-C.H) := by
    have hh_le1 : |y.h| ≤ 1 := abs_h_le_one_of_A_bounds hAlo hAhi
    have hB_lo : cB * y.β ^ pExp ρ ≤ y.B ρ := by
      dsimp only [cB]; unfold ChartState.B chartB
      rw [← Real.mul_rpow (by positivity) hβ0.le]
      apply Real.rpow_le_rpow (by positivity) _ hp0.le
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hKhi hρ0.le)
    have hll : Real.log (Real.log y.β) ≤ Real.log y.β := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ25] : 0 < Real.log y.β)]
    have hW4 : calW y.β ≤ 4 * Real.log y.β := by unfold calW; linarith only [hll]
    have hcalW_halfB : calW y.β ≤ y.B ρ / 2 := by
      have h7 := hB7 y.β hb_B7 y.K hK0 hKhi
      change 7 * y.β * Real.log y.β ≤ y.B ρ at h7
      nlinarith only [h7, hW4, hβ_gt2, hlogβ25]
    have hXi_exp : C.R * Real.exp (y.B ρ / 4 - 2) ≤ y.Xi ρ C.R := by
      show C.R * Real.exp (y.B ρ / 4 - 2) ≤ C.R / Real.exp ((calW y.β - y.B ρ) / 2 + y.h)
      rw [show C.R / Real.exp ((calW y.β - y.B ρ) / 2 + y.h) =
          C.R * Real.exp (-((calW y.β - y.B ρ) / 2 + y.h)) by rw [div_eq_mul_inv, Real.exp_neg]]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR0.le
      linarith only [hcalW_halfB, (abs_le.mp hh_le1).2]
    have hXi_big : (200 * √M2 * (6 : ℝ) ^ kH + 10) * (y.β + 1) ^ (2 * kH + 1) ≤ y.Xi ρ C.R := by
      have hB_exp : cB / 4 * y.β ≤ y.B ρ / 4 := by
        have hβp : y.β ≤ y.β ^ pExp ρ := Real.self_le_rpow_of_one_le (by linarith only [hβ_gt2]) hp1.le
        nlinarith only [hB_lo, hβp, hcB0]
      have h1 := (hXi_ev y.β hb_Xi).trans (Real.exp_le_exp.mpr hB_exp)
      have he2 : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
      have hrew : (200 * √M2 * (6 : ℝ) ^ kH + 10) * (y.β + 1) ^ (2 * kH + 1) =
          C.R * Real.exp (-2) * (C_tail * (y.β + 1) ^ (2 * kH + 1)) := by
        dsimp only [C_tail]
        calc (200 * √M2 * (6 : ℝ) ^ kH + 10) * (y.β + 1) ^ (2 * kH + 1)
            = (200 * √M2 * (6 : ℝ) ^ kH + 10) * (y.β + 1) ^ (2 * kH + 1) * (Real.exp (-2) * Real.exp 2) := by rw [he2, mul_one]
          _ = C.R * Real.exp (-2) * ((200 * √M2 * (6 : ℝ) ^ kH + 10) / C.R * Real.exp 2 * (y.β + 1) ^ (2 * kH + 1)) := by
              field_simp [hR0.ne']
      rw [hrew]
      calc C.R * Real.exp (-2) * (C_tail * (y.β + 1) ^ (2 * kH + 1))
          ≤ C.R * Real.exp (-2) * Real.exp (y.B ρ / 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C.R * Real.exp (y.B ρ / 4 - 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ y.Xi ρ C.R := hXi_exp
    have hXi_ge10 : 10 ≤ y.Xi ρ C.R := by
      have h1 : 1 ≤ (y.β + 1) ^ (2 * kH + 1) := one_le_pow₀ (by linarith only [hβ_gt2])
      have h2 : 10 ≤ 200 * √M2 * (6 : ℝ) ^ kH + 10 := by linarith only [show 0 ≤ 200 * √M2 * (6 : ℝ) ^ kH by positivity]
      nlinarith only [h1, h2, hXi_big]
    -- Compare `200 * √M2 * Npsi(a) * P^C.H ≤ y.Xi ρ C.R`
    have hNpsi_le_β : Npsi.eval a ≤ y.β := by
      have h1 : Npsi.eval (3 * Real.log y.β) * y.β ^ (-1 : ℝ) ≤ 1 := hNpsi_ev y.β hb_npsi
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hβ0] at h1
      exact (Npsi.eval_mono ha0.le halog).trans h1
    have hP_le_6b2 : P ≤ 6 * (y.β + 1) ^ 2 := by
      have h1 : P ≤ 6 * y.β * Real.log y.β := by nlinarith only [hPβa, halog, hβ0]
      have h2 : Real.log y.β ≤ y.β := (Real.log_le_sub_one_of_pos hβ0).trans (by linarith only)
      nlinarith only [h1, h2, hβ_gt2]
    have hPCH_le : P ^ C.H ≤ (6 : ℝ) ^ kH * (y.β + 1) ^ (2 * kH) := by
      have hkH_ge : C.H ≤ (kH : ℝ) := Nat.le_ceil C.H
      calc P ^ C.H ≤ P ^ (kH : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 hkH_ge
        _ = P ^ kH := Real.rpow_natCast P kH
        _ ≤ (6 * (y.β + 1) ^ 2) ^ kH := pow_le_pow_left₀ hP0.le hP_le_6b2 kH
        _ = (6 : ℝ) ^ kH * ((y.β + 1) ^ 2) ^ kH := mul_pow _ _ kH
        _ = (6 : ℝ) ^ kH * (y.β + 1) ^ (2 * kH) := by rw [← pow_mul]
    have hProd_le_Xi : 200 * √M2 * Npsi.eval a * P ^ C.H ≤ y.Xi ρ C.R := by
      have h1 : Npsi.eval a * P ^ C.H ≤ (6 : ℝ) ^ kH * (y.β + 1) ^ (2 * kH + 1) := by
        calc Npsi.eval a * P ^ C.H
            ≤ (y.β + 1) * ((6 : ℝ) ^ kH * (y.β + 1) ^ (2 * kH)) :=
              mul_le_mul (by linarith only [hNpsi_le_β]) hPCH_le (Real.rpow_nonneg hP0.le _) (by linarith only [hβ_gt2])
          _ = (6 : ℝ) ^ kH * ((y.β + 1) ^ (2 * kH) * (y.β + 1)) := by ring
          _ = (6 : ℝ) ^ kH * (y.β + 1) ^ (2 * kH + 1) := by rw [← pow_succ]
      have h2 : 200 * √M2 * (Npsi.eval a * P ^ C.H) ≤
          (200 * √M2 * (6 : ℝ) ^ kH + 10) * (y.β + 1) ^ (2 * kH + 1) := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 200 * √M2)
        have h10 : 0 ≤ 10 * (y.β + 1) ^ (2 * kH + 1) := by positivity
        linarith only [hm, h10]
      linarith only [h2, hXi_big]
    -- `gw a x ≤ Real.exp (-y.Xi ρ C.R) * gw 1 x` for `x ≥ y.Xi ρ C.R` (since `a ≥ 50000` and `Ξ ≥ 10`)
    have hgw_tail : ∀ x ≥ y.Xi ρ C.R, gw a x ≤ Real.exp (-(2 * y.Xi ρ C.R)) * gw 1 x := by
      intro x hx
      unfold gw; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hx2 : y.Xi ρ C.R ≤ x ^ 2 := by nlinarith only [hx, hXi_ge10]
      nlinarith only [hx2, ha50, hXi_ge10]
    -- Common bound `‖toLpOU ((1 - χ) refFaU)‖ ≤ 60 * P * √M2 * exp (-Ξ)` and same for `refFaV`
    have hnorm_tail : ∀ f : ℝ → ℝ, (∀ x ≥ 0, |f x| ≤ 60 * P * (1 + x)) →
        ‖R10.toLpOU a (fun x => (((1 - χ (y.lam ρ * x)) * f x : ℝ) : ℂ))‖ ≤
          60 * P * √M2 * Real.exp (-(y.Xi ρ C.R)) := by
      intro f hf
      set c := (60 * P) ^ 2 * Real.exp (-(2 * y.Xi ρ C.R))
      refine norm_toLpOU_le_of_dom (by positivity) (hM2_int.const_mul c) (fun x hx => ?_) ?_
      · have hx0 := (mem_Ioi.mp hx).le
        rcases le_or_gt x (y.Xi ρ C.R) with hle | hgt
        · have hlam0 : 0 < y.lam ρ := Real.exp_pos _
          have hxR : |y.lam ρ * x| ≤ C.R := by
            rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]
            have := (le_div_iff₀ hlam0).mp hle; linarith only [this]
          have hχ1 : χ (y.lam ρ * x) = 1 := hχ.2.2.2.1 _ hxR
          rw [hχ1, sub_self, zero_mul, zero_pow two_ne_zero, zero_mul]
          exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (by linarith only [hx0]) _) (gw_pos 1 x).le)
        · have h1mχ : |1 - χ (y.lam ρ * x)| ≤ 1 := by
            obtain ⟨h0, h1⟩ := hχ.2.2.1 (y.lam ρ * x)
            exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h0]⟩
          have hfx := hf x hx0
          have hprod : |(1 - χ (y.lam ρ * x)) * f x| ≤ 60 * P * (1 + x) := by
            rw [abs_mul]
            exact (mul_le_mul h1mχ hfx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hsq : ((1 - χ (y.lam ρ * x)) * f x) ^ 2 ≤ (60 * P) ^ 2 * (1 + x) ^ (2 : ℝ) := by
            rw [← sq_abs]
            calc |(1 - χ (y.lam ρ * x)) * f x| ^ 2 ≤ (60 * P * (1 + x)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hprod 2
              _ = (60 * P) ^ 2 * (1 + x) ^ (2 : ℕ) := by ring
              _ = (60 * P) ^ 2 * (1 + x) ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc ((1 - χ (y.lam ρ * x)) * f x) ^ 2 * gw a x
              ≤ ((60 * P) ^ 2 * (1 + x) ^ (2 : ℝ)) * (Real.exp (-(2 * y.Xi ρ C.R)) * gw 1 x) :=
                mul_le_mul hsq (hgw_tail x hgt.le) (gw_pos a x).le (by positivity)
            _ = c * ((1 + x) ^ (2 : ℝ) * gw 1 x) := by dsimp only [c]; ring
      · rw [integral_const_mul]
        have h1 : c * ∫ t in Ioi (0 : ℝ), (1 + t) ^ (2 : ℝ) * gw 1 t ≤ c * M2 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        have h2 : c * M2 = (60 * P * √M2 * Real.exp (-(y.Xi ρ C.R))) ^ 2 := by
          dsimp only [c]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM2_pos.le, ← Real.exp_nat_mul]
          have : (↑(2 : ℕ) : ℝ) * -(y.Xi ρ C.R) = -(2 * y.Xi ρ C.R) := by push_cast; ring
          rw [this]; ring
        linarith only [h1, h2]
    have hnu := hnorm_tail (refFaU ν y.β) (fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (hFa_poly y.β hb_fa x hx))
    have hnv := hnorm_tail (refFaV ν y.β) (fun x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (hFa_poly y.β hb_fa x hx))
    -- Final assembly: `(Npsi(a) / P) * (120 * P * √M2 * exp(-Ξ)) = 120 * √M2 * Npsi(a) * exp(-Ξ) ≤ P^(-C.H)`
    have hXi_exp_le : y.Xi ρ C.R * Real.exp (-(y.Xi ρ C.R)) ≤ 1 := by
      have h1 : y.Xi ρ C.R ≤ Real.exp (y.Xi ρ C.R) := by linarith only [Real.add_one_le_exp (y.Xi ρ C.R)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(y.Xi ρ C.R))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have h120_le : 120 * √M2 * Npsi.eval a * Real.exp (-(y.Xi ρ C.R)) ≤ P ^ (-C.H) := by
      have hmul : 120 * √M2 * Npsi.eval a * Real.exp (-(y.Xi ρ C.R)) * P ^ C.H ≤ 1 := by
        calc 120 * √M2 * Npsi.eval a * Real.exp (-(y.Xi ρ C.R)) * P ^ C.H
            = (120 * √M2 * Npsi.eval a * P ^ C.H) * Real.exp (-(y.Xi ρ C.R)) := by ring
          _ ≤ y.Xi ρ C.R * Real.exp (-(y.Xi ρ C.R)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              have hnn : 0 ≤ √M2 * Npsi.eval a * P ^ C.H := by positivity [Npsi.eval_nonneg ha0.le]
              linarith only [hProd_le_Xi, hnn]
          _ ≤ 1 := hXi_exp_le
      have hinv := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hP0.le (-C.H))
      have hPP : P ^ C.H * P ^ (-C.H) = 1 := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
      have heq : 120 * √M2 * Npsi.eval a * Real.exp (-(y.Xi ρ C.R)) * P ^ C.H * P ^ (-C.H) =
          120 * √M2 * Npsi.eval a * Real.exp (-(y.Xi ρ C.R)) := by
        calc _ = 120 * √M2 * Npsi.eval a * Real.exp (-(y.Xi ρ C.R)) * (P ^ C.H * P ^ (-C.H)) := by ring
          _ = _ := by rw [hPP, mul_one]
      linarith only [hinv, heq]
    calc |S.sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν y.β x)
            (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν y.β x)|
        ≤ (|S.pinCoeff .weak| * ‖S.psi .weak‖ + |S.pinCoeff .amp| * ‖S.psi .amp‖) *
            (‖R10.toLpOU a (fun x => (((1 - χ (y.lam ρ * x)) * refFaU ν y.β x : ℝ) : ℂ))‖ +
              ‖R10.toLpOU a (fun x => (((1 - χ (y.lam ρ * x)) * refFaV ν y.β x : ℝ) : ℂ))‖) :=
          abs_sigmaFn_le S _ _
      _ ≤ (Npsi.eval a / P) * (2 * (60 * P * √M2 * Real.exp (-(y.Xi ρ C.R)))) :=
          mul_le_mul hSigma_coef (by linarith only [hnu, hnv]) (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (div_nonneg (Npsi.eval_nonneg ha0.le) hP0.le)
      _ = 120 * √M2 * Npsi.eval a * Real.exp (-(y.Xi ρ C.R)) := by field_simp [hP0.ne']; ring
      _ ≤ P ^ (-C.H) := h120_le
  exact ⟨hPart3A, hPart3B⟩

end ThermoBlowup.Dyn.Final.C
