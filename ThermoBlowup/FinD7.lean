/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 7): D2 Part 1 Core — SharpTube Bridge, SharpCore Dominance,
# Causal Prepared Transfer, and `prepared_row_sharpX_bound`

Provides the core infrastructure for Part 1 of `trajsourcev6_sharpX_final` (`FinStmt2.lean`, S8):
1. `causalKernel_eq_splitKernel_of_le`: `S.causalKernel (s - t) = S.splitKernel (s - t)` on `t ≤ s`.
2. `sharpTubeToCoarseParams`, `sharpFrakC_bounds`, `coarseFrakC_le_sharpFrakC`,
   `exists_posPoly_sharpFrakC`, and `sharpTube_to_coarseTube`: embeds `SharpTube'` into
   `CoarseTube'` with `(sharpTubeToCoarseParams sp).frakC a ≤ 4 * sp.frakC a`.
3. `sharpCore` and `sharp_scale_dominance`: all scale-dominance inequalities at the sharp
   ambient scale `calS = ambientS P Δ = Δ + P * Δ^2` for `2 / 3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`.
4. `causal_nearby_prepFnNorm_le`: causal transfer of `IsPrepFinite` and `prepFnNorm` from
   `(at', Pt, Kin)` to `(as, Ps, Kout)` on `t ≤ s`, `|at' - as| ≤ 1` with constant `2 ^ C.H`
   and arbitrary polynomial degree `m : ℕ` (no `filteredprepv6_nearby_statement'` required).
5. `prepared_row_sharpX_bound`: sharp `X²` integral bound `≤ Nout(as) exp(c as) / √Ps` on the
   causal interval `Icc s₀ s` for both raw and `Q_t`-projected prepared rows, using ONLY
   `trajsourcev6_theorem_final_statement`, `Need.artificialv4_opnorm_kernel`, and literal
   `NEEDS.md` bounds (`hcr`, `hFaRows`, `hP34`).
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynVIIA10

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-! ### 1. Causal kernel identification & `SharpTube'` ↔ `CoarseTube'` bridge -/

section SharpBridge

lemma causalKernel_eq_splitKernel_of_le {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {s t : ℝ} (hts : t ≤ s) (x : AugSpace a) :
    S.causalKernel (s - t) x = S.splitKernel (s - t) x := by
  unfold FiveModeData.causalKernel FiveModeData.splitKernel
  by_cases hpos : 0 < s - t
  · simp only [ite_eq_left hpos]
  · have hnotlt : ¬ (s - t < 0) := not_lt.mpr (sub_nonneg.mpr hts)
    simp only [ite_eq_right hpos, ite_eq_right hnotlt]

/-- Embed `SharpTubeParams` into `CoarseTubeParams` (`Qstar = 2`, `Xstar = 2 * sp.Xstar`). -/
def sharpTubeToCoarseParams (sp : SharpTubeParams) : CoarseTubeParams where
  CD := sp.CD
  CZ := sp.CZ
  CP := sp.CP
  K := sp.K
  K1 := sp.K1
  Qstar := PosPoly.const 2 two_pos
  Xstar := (PosPoly.const 2 two_pos).mul sp.Xstar

lemma sharpFrakC_bounds (sp : SharpTubeParams) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ sp.frakC a ∧
    sp.CD.eval a ≤ sp.frakC a ∧
    sp.CZ.eval a ≤ sp.frakC a ∧
    sp.CP.eval a ≤ sp.frakC a ∧
    sp.CG.eval a ≤ sp.frakC a ∧
    sp.K.eval a ≤ sp.frakC a ∧
    sp.K1.eval a ≤ sp.frakC a ∧
    sp.Xstar.eval a ≤ sp.frakC a ∧
    (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2 ≤ sp.frakC a := by
  have hCD := sp.CD.eval_nonneg ha
  have hCZ := sp.CZ.eval_nonneg ha
  have hCP := sp.CP.eval_nonneg ha
  have hCG := sp.CG.eval_nonneg ha
  have hK := sp.K.eval_nonneg ha
  have hK1 := sp.K1.eval_nonneg ha
  have hXs := sp.Xstar.eval_nonneg ha
  have hsq : 0 ≤ (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2 := sq_nonneg _
  have hlin : 1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1 ≤
      (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2 := by nlinarith only [hCD, hCZ, hK]
  unfold SharpTubeParams.frakC
  refine ⟨by linarith only [hCP, hCG, hK1, hXs, hsq],
    by linarith only [hCD, hCZ, hCP, hCG, hK, hK1, hXs, hlin],
    by linarith only [hCD, hCZ, hCP, hCG, hK, hK1, hXs, hlin],
    by linarith only [hCG, hK1, hXs, hsq],
    by linarith only [hCP, hK1, hXs, hsq],
    by linarith only [hCD, hCZ, hCP, hCG, hK, hK1, hXs, hlin],
    by linarith only [hCP, hCG, hXs, hsq],
    by linarith only [hCP, hCG, hK1, hsq],
    by linarith only [hCP, hCG, hK1, hXs]⟩

lemma coarseFrakC_le_sharpFrakC (sp : SharpTubeParams) {a : ℝ} (ha : 0 ≤ a) :
    (sharpTubeToCoarseParams sp).frakC a ≤ 4 * sp.frakC a := by
  have hCD := sp.CD.eval_nonneg ha
  have hCZ := sp.CZ.eval_nonneg ha
  have hCP := sp.CP.eval_nonneg ha
  have hCG := sp.CG.eval_nonneg ha
  have hK := sp.K.eval_nonneg ha
  have hK1 := sp.K1.eval_nonneg ha
  have hXs := sp.Xstar.eval_nonneg ha
  unfold CoarseTubeParams.frakC SharpTubeParams.frakC sharpTubeToCoarseParams
  simp only [PosPoly.eval_const, PosPoly.eval_mul]
  set S : ℝ := 1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1
  have hS1 : 1 ≤ S := by dsimp only [S]; linarith only [hCD, hCZ, hK]
  have hsq : (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 2) ^ 2 ≤ 4 * S ^ 2 := by
    have heq : 1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 2 = S + 1 := by dsimp only [S]; ring
    rw [heq]; nlinarith only [hS1]
  nlinarith only [hCP, hCG, hK1, hXs, hsq]

lemma exists_posPoly_sharpFrakC (sp : SharpTubeParams) :
    ∃ N : PosPoly, ∀ a ≥ 0, sp.frakC a ≤ N.eval a := by
  let S : PosPoly := ((((PosPoly.const 2 two_pos).add sp.CD).add sp.CZ).add sp.K)
  let N : PosPoly := ((((((PosPoly.const 1 one_pos).add sp.CP).add sp.CG).add sp.K1).add sp.Xstar).add (S.mul S))
  refine ⟨N, fun a _ => ?_⟩
  unfold SharpTubeParams.frakC
  dsimp only [N, S]
  simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  linarith

lemma recip_le_one_of_coeff0_ge_one (P : PosPoly) (h1 : 1 ≤ P.coeff 0) {a : ℝ} (ha : 0 ≤ a) :
    P.recip a ≤ 1 := by
  unfold PosPoly.recip
  have h0 : 0 ∈ Finset.range (P.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hP1 : 1 ≤ P.eval a := by
    have hle : P.coeff 0 ≤ P.eval a := by
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (P.nonneg j) (pow_nonneg ha j)) h0
    linarith only [h1, hle]
  exact inv_le_one_of_one_le₀ hP1

/-- On large `β`, `SharpTube'` implies `CoarseTube'` with `sharpTubeToCoarseParams sp`. -/
lemma sharpTube_to_coarseTube {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) (χ : ℝ → ℝ)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (M₀ Ng : PosPoly) (sp : SharpTubeParams) :
    ∃ β₀ : ℝ, βmin ≤ β₀ ∧ 4 < β₀ ∧
      ∀ (y : ChartTraj) (F T : ℝ → ℝ → ℝ) (s₀ s₁ : ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        β₀ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        CoarseTube' PF ρ C χ M₀ (sharpTubeToCoarseParams sp) F T y s₀ s₁ := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨_, βsc, _, _, hsc⟩ := interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set β₀ : ℝ := max (max βmin βsc) (max βF 16)
  refine ⟨β₀, (le_max_left _ _).trans (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16) ((le_max_right _ _).trans (le_max_right _ _)),
    fun y F T s₀ s₁ hctx hβ₀ hH1 hST s hs hβs => ?_⟩
  have hβ_ge : β₀ ≤ y.β s := hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 hs)
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge)) ν hν
  have hsc_s := hsc y s₀ s₁ hctx ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)) hH1 s hs
  have hST_s := hST s hs hβs
  have ha0 : 0 ≤ refA ν (y.β s) := by linarith only [hFs.1]
  have hP1 : 1 ≤ refP ν (y.β s) := by linarith only [hFs.2.2.2.1]
  have hΔ_le1 : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 := hsc_s.2.2.2.2.1
  have hΔ_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
    unfold deltaScale
    exact mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg (by linarith only [hβ_ge, le_max_right βF (16 : ℝ), le_max_right (max βmin βsc) (max βF 16)]) _)
  obtain ⟨hT1a, hT1b, hT2, hT3, _, hT4a, hT4b, hT6, hT7w, hT7a, _⟩ := hST_s
  refine ⟨hT1a, hT1b, hT2, hT3, hT4a, hT4b, ?_, ?_⟩
  · dsimp only [sharpTubeToCoarseParams, ChartState.a, ChartState.P, ChartTraj.state] at *
    rw [PosPoly.eval_const]
    have h1 := recip_le_one_of_coeff0_ge_one sp.Ps sp.hPs1 ha0
    have h2 := recip_le_one_of_coeff0_ge_one sp.Pamp sp.hPamp1 ha0
    have hPΔ_nn : 0 ≤ refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
      mul_nonneg (by linarith only [hP1]) hΔ_nn
    nlinarith only [hT7w, hT7a, h1, h2, hPΔ_nn]
  · dsimp only [sharpTubeToCoarseParams, ChartState.a, ChartState.P, ChartTraj.state] at *
    rw [PosPoly.eval_mul, PosPoly.eval_const]
    have hcalS : ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ≤
        2 * (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by
      unfold ambientS
      have h1 : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤
          refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
        le_mul_of_one_le_left hΔ_nn hP1
      have h2 : refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 ≤
          refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
        have hΔ2 : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 ≤ deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
          nlinarith only [hΔ_nn, hΔ_le1]
        exact mul_le_mul_of_nonneg_left hΔ2 (by linarith only [hP1])
      linarith only [h1, h2]
    have hXs_nn := sp.Xstar.eval_nonneg ha0
    calc x2Norm (refA ν (y.β s)) ((y.state s).remRu PF ρ χ F T hβs) ((y.state s).remRv PF ρ χ F T hβs)
        ≤ sp.Xstar.eval (refA ν (y.β s)) * ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := hT6
      _ ≤ sp.Xstar.eval (refA ν (y.β s)) * (2 * (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))) :=
          mul_le_mul_of_nonneg_left hcalS hXs_nn
      _ = 2 * sp.Xstar.eval (refA ν (y.β s)) * refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by ring

end SharpBridge

/-! ### 2. `sharpCore` and universal sharp-scale dominance inequalities -/

section SharpCoreSec

/-- The sharp smallness factor appearing in `trajsourcev6_sharpX_final`:
`Ps^{-1/2} + Ps^{p-2} + (es + μs)√Ps + μs + Ps^{-H'}/calS`. -/
noncomputable def sharpCore (ν : ℝ) (ρ : ℕ) (M₀ : PosPoly) (H' : ℝ) (ys : ChartState) : ℝ :=
  let a := ys.a ν
  let P := ys.P ν
  let e := ys.speedE ν ρ
  let μ := ys.mu ν
  let Δ := deltaScale M₀ ρ a ys.β
  let calS := ambientS P Δ
  P ^ (-(1 / 2 : ℝ)) + P ^ (pExp ρ - 2) + (e + μ) * √P + μ + P ^ (-H') / calS

lemma sharpCore_terms_nonneg {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β)
    (he : 0 ≤ ys.speedE ν ρ) (hμ : 0 ≤ ys.mu ν) :
    let a := ys.a ν
    let P := ys.P ν
    let e := ys.speedE ν ρ
    let μ := ys.mu ν
    let Δ := deltaScale M₀ ρ a ys.β
    let calS := ambientS P Δ
    0 < calS ∧
    0 ≤ P ^ (-(1 / 2 : ℝ)) ∧ 0 ≤ P ^ (pExp ρ - 2) ∧
    0 ≤ (e + μ) * √P ∧ 0 ≤ μ ∧ 0 ≤ P ^ (-H') / calS ∧
    0 ≤ sharpCore ν ρ M₀ H' ys := by
  have hΔ : 0 < deltaScale M₀ ρ (ys.a ν) ys.β := by
    unfold deltaScale; exact mul_pos (PosPoly.eval_pos M₀ ha) (Real.rpow_pos_of_pos hβ _)
  have hcalS : 0 < ambientS (ys.P ν) (deltaScale M₀ ρ (ys.a ν) ys.β) := by
    unfold ambientS; positivity
  have h1 : 0 ≤ (ys.P ν) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hP.le _
  have h2 : 0 ≤ (ys.P ν) ^ (pExp ρ - 2) := Real.rpow_nonneg hP.le _
  have h3 : 0 ≤ (ys.speedE ν ρ + ys.mu ν) * √(ys.P ν) := by positivity
  have h4 : 0 ≤ ys.mu ν := hμ
  have h5 : 0 ≤ (ys.P ν) ^ (-H') / ambientS (ys.P ν) (deltaScale M₀ ρ (ys.a ν) ys.β) :=
    div_nonneg (Real.rpow_nonneg hP.le _) hcalS.le
  refine ⟨hcalS, h1, h2, h3, h4, h5, ?_⟩
  unfold sharpCore; linarith only [h1, h2, h3, h4, h5]

lemma sharpCore_ge_P_neg_half {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β)
    (he : 0 ≤ ys.speedE ν ρ) (hμ : 0 ≤ ys.mu ν) :
    (ys.P ν) ^ (-(1 / 2 : ℝ)) ≤ sharpCore ν ρ M₀ H' ys := by
  have h := sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ
  unfold sharpCore; linarith only [h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]

lemma sharpCore_ge_P_p_sub_two {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β)
    (he : 0 ≤ ys.speedE ν ρ) (hμ : 0 ≤ ys.mu ν) :
    (ys.P ν) ^ (pExp ρ - 2) ≤ sharpCore ν ρ M₀ H' ys := by
  have h := sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ
  unfold sharpCore; linarith only [h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]

lemma sharpCore_ge_e_sqrtP {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β)
    (he : 0 ≤ ys.speedE ν ρ) (hμ : 0 ≤ ys.mu ν) :
    ys.speedE ν ρ * √(ys.P ν) ≤ sharpCore ν ρ M₀ H' ys := by
  have h := sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ
  have h1 : ys.speedE ν ρ * √(ys.P ν) ≤ (ys.speedE ν ρ + ys.mu ν) * √(ys.P ν) :=
    mul_le_mul_of_nonneg_right (by linarith only [hμ]) (Real.sqrt_nonneg _)
  unfold sharpCore; linarith only [h1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]

lemma sharpCore_ge_mu_sqrtP {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β)
    (he : 0 ≤ ys.speedE ν ρ) (hμ : 0 ≤ ys.mu ν) :
    ys.mu ν * √(ys.P ν) ≤ sharpCore ν ρ M₀ H' ys := by
  have h := sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ
  have h1 : ys.mu ν * √(ys.P ν) ≤ (ys.speedE ν ρ + ys.mu ν) * √(ys.P ν) :=
    mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.sqrt_nonneg _)
  unfold sharpCore; linarith only [h1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]

lemma sharpCore_ge_mu {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β)
    (he : 0 ≤ ys.speedE ν ρ) (hμ : 0 ≤ ys.mu ν) :
    ys.mu ν ≤ sharpCore ν ρ M₀ H' ys := by
  have h := sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ
  unfold sharpCore; linarith only [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1]

lemma sharpCore_ge_P_neg_H'_div_calS {ν : ℝ} {ρ : ℕ} {M₀ : PosPoly} {H' : ℝ} {ys : ChartState}
    (ha : 0 ≤ ys.a ν) (hP : 0 < ys.P ν) (hβ : 0 < ys.β)
    (he : 0 ≤ ys.speedE ν ρ) (hμ : 0 ≤ ys.mu ν) :
    (ys.P ν) ^ (-H') / ambientS (ys.P ν) (deltaScale M₀ ρ (ys.a ν) ys.β) ≤ sharpCore ν ρ M₀ H' ys := by
  have h := sharpCore_terms_nonneg (M₀ := M₀) (H' := H') (ys := ys) ha hP hβ he hμ
  unfold sharpCore; linarith only [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]

/-- Universal sharp-scale dominance inequalities for `2 / 3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`,
and large `β`: dominates EVERY row output of the 17-row table by `N(a) * sharpCore * calS`. -/
lemma sharp_scale_dominance {ν : ℝ} (hν1 : 2 / 3 < ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    {Kminus Kplus : ℝ} (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng : PosPoly) :
    ∃ (C_B β₀ : ℝ), 0 < C_B ∧ 4 < β₀ ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        β₀ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ t ∈ Icc s₀ s₁,
          let yt := y.state t
          let β := y.β t
          let a := refA ν β
          let P := refP ν β
          let μ := refMu ν β
          let Δ := deltaScale M₀ ρ a β
          let calS := ambientS P Δ
          let e := yt.speedE ν ρ
          let B := yt.B ρ
          let p := pExp ρ
          0 < calS ∧
          Δ ≤ calS ∧
          P * Δ ^ 2 ≤ calS ∧
          √P * Δ ≤ calS ∧
          Δ ≤ (M₀.coeff 0)⁻¹ * P ^ (p - 2) * calS ∧
          √P * Δ ^ 2 ≤ P ^ (-(1 / 2 : ℝ)) * calS ∧
          B⁻¹ ≤ C_B * P ^ (p - 2) * calS ∧
          P * β ^ (-p) ≤ 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (p - 2) * calS ∧
          μ * P * Δ ≤ (μ * √P) * calS ∧
          P ^ (3 / 2 : ℝ) * β ^ (1 - 2 * p) ≤ 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (-(1 / 2 : ℝ)) * calS ∧
          P ^ (-4 : ℝ) ≤ (M₀.coeff 0)⁻¹ * P ^ (-(1 / 2 : ℝ)) * calS ∧
          Δ * (P ^ (1 - p) + μ * P ^ (2 - p)) ≤ (M₀.coeff 0)⁻¹ * (P ^ (p - 2) + μ * √P) * calS ∧
          e * P ^ (3 / 2 : ℝ) * Δ ≤ 2 * a * Ng.eval a * (M₀.coeff 0)⁻¹ * P ^ (-(1 / 2 : ℝ)) * calS := by
  have hν_half : 1 / 2 ≤ ν := by linarith only [hν1]
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν_half, hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hνinv : ν⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ (by linarith only [hν1]) (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith only [hν1]
  have hp32 : pExp ρ < 3 / 2 := hpν.trans hνinv
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  -- `√(2 * a) * β ^ (p - 3/2) ≤ M₀(0)` for large `β` (gives `√P ≤ P * Δ`!)
  set Qsq : PosPoly := PosPoly.const 2 two_pos |>.mul posOneAdd
  obtain ⟨βsq, _, hsq_small⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Qsq (show 0 < 3 / 2 - pExp ρ by linarith only [hp32])
    (M₀.pos_zero)
  set C_B : ℝ := ((ρ : ℝ) * Kplus) ^ pExp ρ * (M₀.coeff 0)⁻¹ ^ 2
  have hKplus_pos : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hCB_pos : 0 < C_B := by have := M₀.pos_zero; positivity
  set β₀ : ℝ := max (max βF βsq) 16
  refine ⟨C_B, β₀, hCB_pos, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16) (le_max_right _ _),
    fun y s₀ s₁ hctx hβ₀ hH1 t ht => ?_⟩
  have hβ_ge : β₀ ≤ y.β t := hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 ht)
  set β := y.β t
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set Δ := deltaScale M₀ ρ a β
  set calS := ambientS P Δ
  set e := (y.state t).speedE ν ρ
  set B := (y.state t).B ρ
  set p := pExp ρ
  have hFt := hF β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ_ge)) ν hν
  have hsqt := hsq_small ν hν β ((le_max_right _ _).trans ((le_max_left _ _).trans hβ_ge))
  have hβ16 : 16 ≤ β := (le_max_right _ _).trans hβ_ge
  have hβ1 : 1 ≤ β := by linarith only [hβ16]
  have hβ0 : 0 < β := by linarith only [hβ16]
  have ha50 : 50000 ≤ a := hFt.1
  have ha0 : 0 < a := by linarith only [ha50]
  have hP8 : 10 ^ 8 ≤ P := hFt.2.2.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hβ_le_P : β ≤ P := hFt.2.2.2.2.1
  have hP_le_2βa : P ≤ 2 * β * a := hFt.2.2.2.2.2.1
  have hμ0 : 0 < μ := hFt.2.2.2.2.2.2.2.1
  have hM0_pos : 0 < M₀.coeff 0 := M₀.pos_zero
  have hM0_le : M₀.coeff 0 ≤ M₀.eval a := by
    have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg ha0.le j)) h0
  have hΔ_lo : M₀.coeff 0 * β ^ (1 - p) ≤ Δ :=
    mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg hβ0.le _)
  have hβ1p_le_Δ : β ^ (1 - p) ≤ (M₀.coeff 0)⁻¹ * Δ := by
    rw [← div_eq_inv_mul, le_div_iff₀' hM0_pos]; exact hΔ_lo
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (mul_pos hM0_pos (Real.rpow_pos_of_pos hβ0 _)) hΔ_lo
  have hcalS0 : 0 < calS := by unfold calS ambientS; positivity
  have hΔ_le_calS : Δ ≤ calS := by unfold calS ambientS; nlinarith only [hP0, sq_nonneg Δ]
  have hPΔ2_le_calS : P * Δ ^ 2 ≤ calS := by unfold calS ambientS; linarith only [hΔ0]
  -- (A) `√P ≤ P * Δ`, hence `√P * Δ ≤ P * Δ ^ 2 ≤ calS`
  have hsqrtP_le_PΔ : √P ≤ P * Δ := by
    have hsqrt_le : √P ≤ 2 * (1 + a) * β ^ (1 / 2 : ℝ) := by
      have ha_sq : 2 * a ≤ (2 * (1 + a)) ^ 2 := by nlinarith only [ha50]
      have h1 : P ≤ (2 * (1 + a)) ^ 2 * β :=
        hP_le_2βa.trans (by nlinarith only [ha_sq, hβ0])
      calc √P ≤ √((2 * (1 + a)) ^ 2 * β) := Real.sqrt_le_sqrt h1
        _ = √((2 * (1 + a)) ^ 2) * √β := Real.sqrt_mul (sq_nonneg _) β
        _ = 2 * (1 + a) * β ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_sq (by linarith only [ha0]), Real.sqrt_eq_rpow]
    have hQsq : Qsq.eval a = 2 * (1 + a) := by
      dsimp only [Qsq, posOneAdd]; simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear]; ring
    rw [hQsq] at hsqt
    have hPΔ_lo : M₀.coeff 0 * β ^ (2 - p) ≤ P * Δ := by
      calc M₀.coeff 0 * β ^ (2 - p)
          = β * (M₀.coeff 0 * β ^ (1 - p)) := by
              rw [show (2 - p : ℝ) = 1 + (1 - p) by ring, Real.rpow_add hβ0, Real.rpow_one]; ring
        _ ≤ P * Δ := mul_le_mul hβ_le_P hΔ_lo (by positivity) hP0.le
    have hmul := mul_le_mul_of_nonneg_right hsqt (Real.rpow_nonneg hβ0.le (2 - p))
    have hexp : β ^ (-(3 / 2 - p)) * β ^ (2 - p) = β ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hβ0]; congr 1; ring
    calc √P ≤ 2 * (1 + a) * β ^ (1 / 2 : ℝ) := hsqrt_le
      _ = 2 * (1 + a) * β ^ (-(3 / 2 - p)) * β ^ (2 - p) := by rw [← hexp]; ring
      _ ≤ M₀.coeff 0 * β ^ (2 - p) := hmul
      _ ≤ P * Δ := hPΔ_lo
  have hsqrtP_Δ_le_calS : √P * Δ ≤ calS :=
    (mul_le_mul_of_nonneg_right hsqrtP_le_PΔ hΔ0.le).trans (by
      calc P * Δ * Δ = P * Δ ^ 2 := by ring
        _ ≤ calS := hPΔ2_le_calS)
  -- (B) `Δ ≤ (M₀.coeff 0)⁻¹ * P ^ (p - 2) * calS`
  have hΔ_dom : Δ ≤ (M₀.coeff 0)⁻¹ * P ^ (p - 2) * calS := by
    have h1 : M₀.coeff 0 ≤ P ^ (p - 1) * Δ := by
      have hβp : β ^ (p - 1) ≤ P ^ (p - 1) := Real.rpow_le_rpow hβ0.le hβ_le_P (by linarith only [hp1])
      calc M₀.coeff 0 = M₀.coeff 0 * (β ^ (p - 1) * β ^ (1 - p)) := by
              rw [← Real.rpow_add hβ0, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero, mul_one]
        _ = β ^ (p - 1) * (M₀.coeff 0 * β ^ (1 - p)) := by ring
        _ ≤ P ^ (p - 1) * Δ := mul_le_mul hβp hΔ_lo (by positivity) (Real.rpow_nonneg hP0.le _)
    have h2 : M₀.coeff 0 * Δ ≤ P ^ (p - 2) * (P * Δ ^ 2) := by
      have heq : P ^ (p - 2) * (P * Δ ^ 2) = (P ^ (p - 1) * Δ) * Δ := by
        have hPeq : P ^ (p - 2) * P = P ^ (p - 1) := by
          rw [← Real.rpow_add_one hP0.ne']; congr 1; ring
        calc P ^ (p - 2) * (P * Δ ^ 2) = (P ^ (p - 2) * P) * Δ * Δ := by ring
          _ = (P ^ (p - 1) * Δ) * Δ := by rw [hPeq]
      rw [heq]; exact mul_le_mul_of_nonneg_right h1 hΔ0.le
    calc Δ = (M₀.coeff 0)⁻¹ * (M₀.coeff 0 * Δ) := by field_simp [hM0_pos.ne']
      _ ≤ (M₀.coeff 0)⁻¹ * (P ^ (p - 2) * (P * Δ ^ 2)) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hM0_pos.le)
      _ ≤ (M₀.coeff 0)⁻¹ * (P ^ (p - 2) * calS) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPΔ2_le_calS (Real.rpow_nonneg hP0.le _)) (inv_nonneg.mpr hM0_pos.le)
      _ = (M₀.coeff 0)⁻¹ * P ^ (p - 2) * calS := by ring
  -- (C) `√P * Δ ^ 2 ≤ P ^ (-1/2) * calS`
  have hsqrtP_Δ2 : √P * Δ ^ 2 ≤ P ^ (-(1 / 2 : ℝ)) * calS := by
    have heq : √P * Δ ^ 2 = P ^ (-(1 / 2 : ℝ)) * (P * Δ ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      have hPeq : P ^ (-(1 / 2 : ℝ)) * P = P ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hP0.ne']; congr 1; ring
      calc P ^ (1 / 2 : ℝ) * Δ ^ 2 = (P ^ (-(1 / 2 : ℝ)) * P) * Δ ^ 2 := by rw [hPeq]
        _ = P ^ (-(1 / 2 : ℝ)) * (P * Δ ^ 2) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hPΔ2_le_calS (Real.rpow_nonneg hP0.le _)
  -- (D) `B⁻¹ ≤ C_B * P ^ (p - 2) * calS`
  have hBinv : B⁻¹ ≤ C_B * P ^ (p - 2) * calS := by
    have hK_pos : 0 < y.K t := by linarith only [(hH1 t ht).1, hKm]
    have hK_hi : y.K t ≤ Kplus := (hH1 t ht).2.1
    have hB_lo : (β / ((ρ : ℝ) * Kplus)) ^ p ≤ B := by
      unfold B ChartState.B chartB ChartTraj.state
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK_pos) (mul_le_mul_of_nonneg_left hK_hi hρ0.le))
        (by linarith only [hp1])
    have h1 : B⁻¹ ≤ ((ρ : ℝ) * Kplus) ^ p * β ^ (-p) := by
      have hB_lo_pos : 0 < (β / ((ρ : ℝ) * Kplus)) ^ p := Real.rpow_pos_of_pos (by positivity) _
      have hinv := inv_anti₀ hB_lo_pos hB_lo
      have heq : ((β / ((ρ : ℝ) * Kplus)) ^ p)⁻¹ = ((ρ : ℝ) * Kplus) ^ p * β ^ (-p) := by
        rw [Real.div_rpow hβ0.le (by positivity), inv_div, div_eq_mul_inv, Real.rpow_neg hβ0.le]
      exact hinv.trans_eq heq
    have hβp_le : β ^ (-p) ≤ β ^ (1 - p) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp1])
    calc B⁻¹ ≤ ((ρ : ℝ) * Kplus) ^ p * β ^ (-p) := h1
      _ ≤ ((ρ : ℝ) * Kplus) ^ p * β ^ (1 - p) :=
          mul_le_mul_of_nonneg_left hβp_le (Real.rpow_nonneg (by positivity) _)
      _ ≤ ((ρ : ℝ) * Kplus) ^ p * ((M₀.coeff 0)⁻¹ * Δ) :=
          mul_le_mul_of_nonneg_left hβ1p_le_Δ (Real.rpow_nonneg (by positivity) _)
      _ ≤ ((ρ : ℝ) * Kplus) ^ p * ((M₀.coeff 0)⁻¹ * ((M₀.coeff 0)⁻¹ * P ^ (p - 2) * calS)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ_dom (inv_nonneg.mpr hM0_pos.le))
            (Real.rpow_nonneg (by positivity) _)
      _ = C_B * P ^ (p - 2) * calS := by dsimp only [C_B, p]; ring
  -- (E) `P * β ^ (-p) ≤ 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (p - 2) * calS`
  have hPβp : P * β ^ (-p) ≤ 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (p - 2) * calS := by
    have h1 : P * β ^ (-p) ≤ 2 * a * β ^ (1 - p) := by
      have heq : 2 * β * a * β ^ (-p) = 2 * a * β ^ (1 - p) := by
        have hβeq : β * β ^ (-p) = β ^ (1 - p) := by
          rw [mul_comm, ← Real.rpow_add_one hβ0.ne']; congr 1; ring
        calc 2 * β * a * β ^ (-p) = 2 * a * (β * β ^ (-p)) := by ring
          _ = 2 * a * β ^ (1 - p) := by rw [hβeq]
      calc P * β ^ (-p) ≤ 2 * β * a * β ^ (-p) :=
            mul_le_mul_of_nonneg_right hP_le_2βa (Real.rpow_nonneg hβ0.le _)
        _ = 2 * a * β ^ (1 - p) := heq
    calc P * β ^ (-p) ≤ 2 * a * β ^ (1 - p) := h1
      _ ≤ 2 * a * ((M₀.coeff 0)⁻¹ * Δ) := mul_le_mul_of_nonneg_left hβ1p_le_Δ (by positivity)
      _ ≤ 2 * a * ((M₀.coeff 0)⁻¹ * ((M₀.coeff 0)⁻¹ * P ^ (p - 2) * calS)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ_dom (inv_nonneg.mpr hM0_pos.le)) (by positivity)
      _ = 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (p - 2) * calS := by ring
  -- (F) `μ * P * Δ ≤ (μ * √P) * calS`
  have hμPΔ : μ * P * Δ ≤ (μ * √P) * calS := by
    have heq : μ * P * Δ = (μ * √P) * (√P * Δ) := by
      have hsq : √P * √P = P := Real.mul_self_sqrt hP0.le
      calc μ * P * Δ = μ * (√P * √P) * Δ := by rw [hsq]
        _ = (μ * √P) * (√P * Δ) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hsqrtP_Δ_le_calS (by positivity)
  -- (G) `P ^ (3/2) * β ^ (1 - 2p) ≤ 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (-1/2) * calS`
  have hP32β : P ^ (3 / 2 : ℝ) * β ^ (1 - 2 * p) ≤ 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (-(1 / 2 : ℝ)) * calS := by
    have hPeq : P ^ (3 / 2 : ℝ) = P ^ (-(1 / 2 : ℝ)) * P * P := by
      have h1 : P ^ (-(1 / 2 : ℝ)) * P = P ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hP0.ne']; congr 1; ring
      have h2 : P ^ (1 / 2 : ℝ) * P = P ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hP0.ne']; congr 1; ring
      rw [h1, h2]
    have hβeq : β * β ^ (1 - 2 * p) = (β ^ (1 - p)) ^ 2 := by
      have h1 : β * β ^ (1 - 2 * p) = β ^ (2 - 2 * p) := by
        rw [mul_comm, ← Real.rpow_add_one hβ0.ne']; congr 1; ring
      have h2 : (β ^ (1 - p)) ^ 2 = β ^ (2 - 2 * p) := by
        rw [← Real.rpow_natCast (β ^ (1 - p)) 2, ← Real.rpow_mul hβ0.le]; congr 1; push_cast; ring
      rw [h1, h2]
    have hsqΔ : (β ^ (1 - p)) ^ 2 ≤ ((M₀.coeff 0)⁻¹ * Δ) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hβ0.le _) hβ1p_le_Δ 2
    calc P ^ (3 / 2 : ℝ) * β ^ (1 - 2 * p)
        = P ^ (-(1 / 2 : ℝ)) * P * (P * β ^ (1 - 2 * p)) := by rw [hPeq]; ring
      _ ≤ P ^ (-(1 / 2 : ℝ)) * P * (2 * β * a * β ^ (1 - 2 * p)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_le_2βa (Real.rpow_nonneg hβ0.le _)) ?_
          exact mul_nonneg (Real.rpow_nonneg hP0.le _) hP0.le
      _ = 2 * a * P ^ (-(1 / 2 : ℝ)) * P * (β * β ^ (1 - 2 * p)) := by ring
      _ = 2 * a * P ^ (-(1 / 2 : ℝ)) * P * (β ^ (1 - p)) ^ 2 := by rw [hβeq]
      _ ≤ 2 * a * P ^ (-(1 / 2 : ℝ)) * P * ((M₀.coeff 0)⁻¹ * Δ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsqΔ (by positivity)
      _ = 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (-(1 / 2 : ℝ)) * (P * Δ ^ 2) := by ring
      _ ≤ 2 * a * (M₀.coeff 0)⁻¹ ^ 2 * P ^ (-(1 / 2 : ℝ)) * calS :=
          mul_le_mul_of_nonneg_left hPΔ2_le_calS (by positivity)
  -- (H) `P ^ (-4) ≤ (M₀.coeff 0)⁻¹ * P ^ (-1/2) * calS`
  have hP4 : P ^ (-4 : ℝ) ≤ (M₀.coeff 0)⁻¹ * P ^ (-(1 / 2 : ℝ)) * calS := by
    have hPeq : P ^ (-4 : ℝ) = P ^ (-(1 / 2 : ℝ)) * P ^ (-(7 / 2 : ℝ)) := by
      rw [← Real.rpow_add hP0]; congr 1; norm_num
    have h72 : P ^ (-(7 / 2 : ℝ)) ≤ (M₀.coeff 0)⁻¹ * calS := by
      calc P ^ (-(7 / 2 : ℝ)) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        _ = P⁻¹ := Real.rpow_neg_one P
        _ ≤ β⁻¹ := inv_anti₀ hβ0 hβ_le_P
        _ = β ^ (-1 : ℝ) := (Real.rpow_neg_one β).symm
        _ ≤ β ^ (1 - p) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp32])
        _ ≤ (M₀.coeff 0)⁻¹ * Δ := hβ1p_le_Δ
        _ ≤ (M₀.coeff 0)⁻¹ * calS := mul_le_mul_of_nonneg_left hΔ_le_calS (inv_nonneg.mpr hM0_pos.le)
    calc P ^ (-4 : ℝ) = P ^ (-(1 / 2 : ℝ)) * P ^ (-(7 / 2 : ℝ)) := hPeq
      _ ≤ P ^ (-(1 / 2 : ℝ)) * ((M₀.coeff 0)⁻¹ * calS) :=
          mul_le_mul_of_nonneg_left h72 (Real.rpow_nonneg hP0.le _)
      _ = (M₀.coeff 0)⁻¹ * P ^ (-(1 / 2 : ℝ)) * calS := by ring
  -- (I) C1 bound: `Δ * (P ^ (1 - p) + μ * P ^ (2 - p)) ≤ (M₀.coeff 0)⁻¹ * (P ^ (p - 2) + μ * √P) * calS`
  have hC1 : Δ * (P ^ (1 - p) + μ * P ^ (2 - p)) ≤ (M₀.coeff 0)⁻¹ * (P ^ (p - 2) + μ * √P) * calS := by
    have h1 : Δ * P ^ (1 - p) ≤ (M₀.coeff 0)⁻¹ * P ^ (p - 2) * calS := by
      have hP1p : P ^ (1 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hp1])
      exact (mul_le_of_le_one_right hΔ0.le hP1p).trans hΔ_dom
    have h2 : Δ * (μ * P ^ (2 - p)) ≤ (M₀.coeff 0)⁻¹ * (μ * √P) * calS := by
      have hPsplit : P ^ (2 - p) = √P * (P * P ^ (1 / 2 - p)) := by
        rw [Real.sqrt_eq_rpow, mul_comm P (P ^ (1 / 2 - p)), ← Real.rpow_add_one hP0.ne', ← Real.rpow_add hP0]
        congr 1; ring
      have hP12p : P ^ (1 / 2 - p) ≤ (M₀.coeff 0)⁻¹ * Δ := by
        have h1' : P ^ (1 / 2 - p) ≤ β ^ (1 / 2 - p) :=
          Real.rpow_le_rpow_of_nonpos hβ0 hβ_le_P (by linarith only [hp1])
        have h2' : β ^ (1 / 2 - p) ≤ β ^ (1 - p) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        exact (h1'.trans h2').trans hβ1p_le_Δ
      calc Δ * (μ * P ^ (2 - p))
          = (μ * √P) * (P * Δ * P ^ (1 / 2 - p)) := by rw [hPsplit]; ring
        _ ≤ (μ * √P) * (P * Δ * ((M₀.coeff 0)⁻¹ * Δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP12p (by positivity)) (by positivity)
        _ = (M₀.coeff 0)⁻¹ * (μ * √P) * (P * Δ ^ 2) := by ring
        _ ≤ (M₀.coeff 0)⁻¹ * (μ * √P) * calS := mul_le_mul_of_nonneg_left hPΔ2_le_calS (by positivity)
    linarith only [h1, h2]
  -- (J) C2/C3/C5 bound: `e * P ^ (3/2) * Δ ≤ 2 * a * Ng(a) * (M₀.coeff 0)⁻¹ * P ^ (-1/2) * calS`
  have heP32Δ : e * P ^ (3 / 2 : ℝ) * Δ ≤ 2 * a * Ng.eval a * (M₀.coeff 0)⁻¹ * P ^ (-(1 / 2 : ℝ)) * calS := by
    have he_le : e ≤ Ng.eval a * β ^ (-p) := (hH1 t ht).2.2.2.1
    have hPeq : P ^ (3 / 2 : ℝ) = P ^ (-(1 / 2 : ℝ)) * P * P := by
      have h1 : P ^ (-(1 / 2 : ℝ)) * P = P ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hP0.ne']; congr 1; ring
      have h2 : P ^ (1 / 2 : ℝ) * P = P ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hP0.ne']; congr 1; ring
      rw [h1, h2]
    have heP : e * P ≤ 2 * a * Ng.eval a * (M₀.coeff 0)⁻¹ * Δ := by
      have hβeq : β * β ^ (-p) = β ^ (1 - p) := by
        rw [mul_comm, ← Real.rpow_add_one hβ0.ne']; congr 1; ring
      calc e * P ≤ (Ng.eval a * β ^ (-p)) * (2 * β * a) :=
            mul_le_mul he_le hP_le_2βa hP0.le (mul_nonneg (Ng.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
        _ = 2 * a * Ng.eval a * (β * β ^ (-p)) := by ring
        _ = 2 * a * Ng.eval a * β ^ (1 - p) := by rw [hβeq]
        _ ≤ 2 * a * Ng.eval a * ((M₀.coeff 0)⁻¹ * Δ) :=
            mul_le_mul_of_nonneg_left hβ1p_le_Δ (mul_nonneg (by positivity) (Ng.eval_nonneg ha0.le))
        _ = 2 * a * Ng.eval a * (M₀.coeff 0)⁻¹ * Δ := by ring
    calc e * P ^ (3 / 2 : ℝ) * Δ
        = P ^ (-(1 / 2 : ℝ)) * (e * P) * (P * Δ) := by rw [hPeq]; ring
      _ ≤ P ^ (-(1 / 2 : ℝ)) * (2 * a * Ng.eval a * (M₀.coeff 0)⁻¹ * Δ) * (P * Δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heP (Real.rpow_nonneg hP0.le _)) (by positivity)
      _ = 2 * a * Ng.eval a * (M₀.coeff 0)⁻¹ * P ^ (-(1 / 2 : ℝ)) * (P * Δ ^ 2) := by ring
      _ ≤ 2 * a * Ng.eval a * (M₀.coeff 0)⁻¹ * P ^ (-(1 / 2 : ℝ)) * calS :=
          mul_le_mul_of_nonneg_left hPΔ2_le_calS (by have := Ng.eval_nonneg ha0.le; positivity)
  exact ⟨hcalS0, hΔ_le_calS, hPΔ2_le_calS, hsqrtP_Δ_le_calS, hΔ_dom, hsqrtP_Δ2,
    hBinv, hPβp, hμPΔ, hP32β, hP4, hC1, heP32Δ⟩

end SharpCoreSec

/-! ### 3. `IsPrepFinite` algebra and causal nearby `prepFnNorm` transfer -/

section CausalPrepTransfer

lemma posPoly_eval_mono (P : PosPoly) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (hle : a₁ ≤ a₂) :
    P.eval a₁ ≤ P.eval a₂ := by
  unfold PosPoly.eval
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₁ hle j) (P.nonneg j)

lemma isPrepFinite_add {P J K : ℝ} (hK : 0 ≤ cutPoint K P) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : IsPrepFinite P J K u₁ v₁) (h2 : IsPrepFinite P J K u₂ v₂) :
    IsPrepFinite P J K (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) := by
  obtain ⟨⟨M1, hM1⟩, ⟨N1, hN1⟩⟩ := h1
  obtain ⟨⟨M2, hM2⟩, ⟨N2, hN2⟩⟩ := h2
  refine ⟨⟨M1 + M2, fun x hx => ?_⟩, ⟨N1 + N2, fun x hx => ?_⟩⟩
  · have := add_le_add (abs_add_le (u₁ x) (u₂ x)) (abs_add_le (v₁ x) (v₂ x))
    linarith only [this, hM1 x hx, hM2 x hx]
  · have hp : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg (by linarith only [hK, hx]) _
    have := mul_le_mul_of_nonneg_left (abs_add_le (u₁ x) (u₂ x)) hp
    linarith only [this, hN1 x hx, hN2 x hx]

lemma isPrepFinite_neg {P J K : ℝ} {u v : ℝ → ℝ} (h : IsPrepFinite P J K u v) :
    IsPrepFinite P J K (fun x => -u x) (fun x => -v x) := by
  obtain ⟨⟨M, hM⟩, ⟨N, hN⟩⟩ := h
  exact ⟨⟨M, fun x hx => by simpa [abs_neg] using hM x hx⟩,
    ⟨N, fun x hx => by simpa [abs_neg] using hN x hx⟩⟩

lemma isPrepFinite_sub {P J K : ℝ} (hK : 0 ≤ cutPoint K P) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : IsPrepFinite P J K u₁ v₁) (h2 : IsPrepFinite P J K u₂ v₂) :
    IsPrepFinite P J K (fun x => u₁ x - u₂ x) (fun x => v₁ x - v₂ x) := by
  simpa only [sub_eq_add_neg] using isPrepFinite_add hK h1 (isPrepFinite_neg h2)

lemma isPrepFinite_smul {P J K : ℝ} (hK : 0 ≤ cutPoint K P) (c : ℝ) {u v : ℝ → ℝ}
    (h : IsPrepFinite P J K u v) :
    IsPrepFinite P J K (fun x => c * u x) (fun x => c * v x) := by
  obtain ⟨⟨M, hM⟩, ⟨N, hN⟩⟩ := h
  refine ⟨⟨|c| * max 0 M, fun x hx => ?_⟩, ⟨|c| * max 0 N, fun x hx => ?_⟩⟩
  · rw [abs_mul, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_right 0 M)) (abs_nonneg c)
  · have hp : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg (by linarith only [hK, hx]) _
    rw [abs_mul, ← mul_assoc, mul_comm ((1 + x) ^ (-J)) |c|, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hN x hx).trans (le_max_right 0 N)) (abs_nonneg c)

lemma isPrepFinite_congr_nonneg {P J K : ℝ} (hK : 0 ≤ cutPoint K P) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hfg : ∀ x ≥ 0, u₁ x = u₂ x ∧ v₁ x = v₂ x) (h : IsPrepFinite P J K u₁ v₁) :
    IsPrepFinite P J K u₂ v₂ := by
  obtain ⟨⟨M, hM⟩, ⟨N, hN⟩⟩ := h
  refine ⟨⟨M, fun x hx => ?_⟩, ⟨N, fun x hx => ?_⟩⟩
  · rw [← (hfg x hx.1).1, ← (hfg x hx.1).2]; exact hM x hx
  · rw [← (hfg x (hK.trans hx)).1]; exact hN x hx

lemma cutPoint_Kin_le_Kout_of_ratio_le_two (C : CutsData) {Pt Ps : ℝ}
    (hPt1 : 1 < Pt) (hPt_le_Ps : Pt ≤ Ps) (hPs_le_2Pt : Ps ≤ 2 * Pt)
    (hlog : 2 * |innerC0| + 1 ≤ Real.log Pt) :
    0 ≤ cutPoint C.Kin Pt ∧ 0 ≤ cutPoint C.Kout Ps ∧ cutPoint C.Kin Pt ≤ cutPoint C.Kout Ps := by
  have hPt0 : 0 < Pt := by linarith only [hPt1]
  have hPs0 : 0 < Ps := lt_of_lt_of_le hPt0 hPt_le_Ps
  have hlogPt_pos : 0 < Real.log Pt := by linarith only [hlog, abs_nonneg innerC0]
  have hlog_mono : Real.log Pt ≤ Real.log Ps := Real.log_le_log hPt0 hPt_le_Ps
  have hKin_ge : 146 ≤ C.Kin := by linarith only [C.hH, C.hKin_gt_prof]
  have hKout_eq : C.Kout = 8 * (C.Kin + |innerC0| + 1) := C.hKout_eq
  have hnum_in : 0 ≤ C.Kin * Real.log Pt - innerC0 := by
    have h1 := le_abs_self innerC0
    nlinarith only [hKin_ge, hlog, h1, abs_nonneg innerC0]
  have hnum_out : 0 ≤ C.Kout * Real.log Ps - innerC0 := by
    have h1 := le_abs_self innerC0
    nlinarith only [hKout_eq, hKin_ge, hlog, hlog_mono, h1, abs_nonneg innerC0]
  have hKin_nn : 0 ≤ cutPoint C.Kin Pt := by
    unfold cutPoint; linarith only [div_nonneg hnum_in hPt0.le]
  have hKout_nn : 0 ≤ cutPoint C.Kout Ps := by
    unfold cutPoint; linarith only [div_nonneg hnum_out hPs0.le]
  have hle : cutPoint C.Kin Pt ≤ cutPoint C.Kout Ps := by
    unfold cutPoint
    suffices h : (C.Kin * Real.log Pt - innerC0) / Pt ≤ (C.Kout * Real.log Ps - innerC0) / Ps by
      linarith only [h]
    rw [div_le_div_iff₀ hPt0 hPs0]
    have h1 : (C.Kin * Real.log Pt - innerC0) * Ps ≤ (C.Kin * Real.log Pt - innerC0) * (2 * Pt) :=
      mul_le_mul_of_nonneg_left hPs_le_2Pt hnum_in
    have h2 : 2 * (C.Kin * Real.log Pt - innerC0) ≤ C.Kout * Real.log Ps - innerC0 := by
      have habs := neg_abs_le innerC0
      have hK_big : 2 * C.Kin + 1 ≤ C.Kout := by linarith only [hKout_eq, hKin_ge, abs_nonneg innerC0]
      nlinarith only [hK_big, hKin_ge, hlog, hlog_mono, habs, le_abs_self innerC0, abs_nonneg innerC0]
    have h3 := mul_le_mul_of_nonneg_right h2 hPt0.le
    linarith only [h1, h3]
  exact ⟨hKin_nn, hKout_nn, hle⟩

lemma x2Norm_mono_a {a₁ a₂ M : ℝ} (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) (m : ℕ)
    {gu gv : ℝ → ℝ} (hgu : Measurable gu) (hgv : Measurable gv)
    (henv : ∀ x ≥ 0, |gu x| + |gv x| ≤ M * (1 + x) ^ m) :
    x2Norm a₂ gu gv ≤ x2Norm a₁ gu gv := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ hle
  unfold x2Norm
  refine Real.sqrt_le_sqrt ?_
  have hint_a : ∀ a > 0, IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) := fun a ha => by
    have hM0 : 0 ≤ M := by
      have h0 := henv 0 le_rfl
      simp only [add_zero, one_pow, mul_one] at h0
      linarith only [h0, abs_nonneg (gu 0), abs_nonneg (gv 0)]
    have hdom : IntegrableOn (fun x : ℝ => M ^ 2 * (1 + x) ^ (2 * m) * gw a x) (Ioi 0) := by
      have h1 : IntegrableOn (fun x : ℝ => M ^ 2 * ((1 + x) ^ ((2 * m : ℕ) : ℝ) * gw a x)) (Ioi 0) :=
        (integrableOn_poly_gw' (Nat.cast_nonneg (2 * m)) ha).const_mul (M ^ 2)
      refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only; rw [Real.rpow_natCast, mul_assoc]
    have hgw_rm : Measurable (fun x : ℝ => gw a x) :=
      (Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const (2 : ℝ))).measurable
    have haesm : AEStronglyMeasurable (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (volume.restrict (Ioi 0)) :=
      (((hgu.pow_const 2).add (hgv.pow_const 2)).mul hgw_rm).aestronglyMeasurable
    refine hdom.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
    have hsq : gu x ^ 2 + gv x ^ 2 ≤ M ^ 2 * (1 + x) ^ (2 * m) := by
      have h1 : gu x ^ 2 + gv x ^ 2 ≤ (|gu x| + |gv x|) ^ 2 := by
        rw [add_sq, sq_abs, sq_abs]; nlinarith only [abs_nonneg (gu x), abs_nonneg (gv x)]
      have h2 : (|gu x| + |gv x|) ^ 2 ≤ (M * (1 + x) ^ m) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (henv x hx0) 2
      exact (h1.trans h2).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm m 2])
    exact mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
  refine setIntegral_mono_on (hint_a a₂ ha₂) (hint_a a₁ ha₁) measurableSet_Ioi fun x _ => ?_
  have hgw : gw a₂ x ≤ gw a₁ x := by
    unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [hle, sq_nonneg x])
  exact mul_le_mul_of_nonneg_left hgw (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **Causal nearby `prepFnNorm` transfer (arbitrary degree `m : ℕ`)**:
when `100 ≤ at' ≤ as`, `|at' - as| ≤ 1`, and `2 * |innerC0| + 1 ≤ Real.log (Pstar at')`,
any measurable `(gu, gv)` with polynomial envelope and `IsPrepFinite Pt C.Jsp C.Kin`
automatically satisfies `IsPrepFinite Ps C.Jsp C.Kout` and
`prepFnNorm as Ps C.H C.Jsp C.Kout gu gv ≤ 2 ^ C.H * prepFnNorm at' Pt C.H C.Jsp C.Kin gu gv`. -/
lemma causal_nearby_prepFnNorm_le (C : CutsData) {at' as M_env : ℝ} (m : ℕ)
    (hat' : 100 ≤ at') (hle : at' ≤ as) (hdiff : |at' - as| ≤ 1)
    (hlog : 2 * |innerC0| + 1 ≤ Real.log (Pstar at'))
    {gu gv : ℝ → ℝ} (hgu : Measurable gu) (hgv : Measurable gv)
    (henv : ∀ x ≥ 0, |gu x| + |gv x| ≤ M_env * (1 + x) ^ m)
    (hfin : IsPrepFinite (Pstar at') C.Jsp C.Kin gu gv) :
    IsPrepFinite (Pstar as) C.Jsp C.Kout gu gv ∧
    prepFnNorm as (Pstar as) C.H C.Jsp C.Kout gu gv ≤
      (2 : ℝ) ^ C.H * prepFnNorm at' (Pstar at') C.H C.Jsp C.Kin gu gv := by
  set Pt := Pstar at'
  set Ps := Pstar as
  have hat0 : 0 < at' := by linarith only [hat']
  have has100 : 100 ≤ as := hat'.trans hle
  have hPt_gt1 : 1 < Pt := by
    have h0 : 0 < Real.log Pt := by linarith only [hlog, abs_nonneg innerC0]
    exact (Real.log_pos_iff (Pstar_pos hat0).le).mp h0
  have hPt0 : 0 < Pt := by linarith only [hPt_gt1]
  have hPt_le_Ps : Pt ≤ Ps := Dyn.V.Pstar_mono_Ici (by linarith only [hat']) hle
  have hPs0 : 0 < Ps := lt_of_lt_of_le hPt0 hPt_le_Ps
  have hPs_le_2Pt : Ps ≤ 2 * Pt :=
    (Dyn.V.Pstar_near_bounds (by linarith only [hat']) (by linarith only [has100]) (by rwa [abs_sub_comm])).2
  obtain ⟨hKin_nn, hKout_nn, hcut_le⟩ :=
    cutPoint_Kin_le_Kout_of_ratio_le_two C hPt_gt1 hPt_le_Ps hPs_le_2Pt hlog
  have hfin_out : IsPrepFinite Ps C.Jsp C.Kout gu gv :=
    ⟨hfin.1, let ⟨N, hN⟩ := hfin.2; ⟨N, fun x hx => hN x (hcut_le.trans hx)⟩⟩
  refine ⟨hfin_out, ?_⟩
  have hH_nn : 0 ≤ C.H := by linarith only [C.hH]
  have h2H_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ C.H := Real.one_le_rpow (by norm_num) hH_nn
  have h2H_ge_sqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ C.H :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [C.hH])
  -- Component 1: `Ps ^ (1/2) * x2Norm as ≤ 2 ^ C.H * (Pt ^ (1/2) * x2Norm at')`
  have h1 : Ps ^ (1 / 2 : ℝ) * x2Norm as gu gv ≤ (2 : ℝ) ^ C.H * (Pt ^ (1 / 2 : ℝ) * x2Norm at' gu gv) := by
    have hx2 := x2Norm_mono_a hat0 hle m hgu hgv henv
    have hP12 : Ps ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := by
      calc Ps ^ (1 / 2 : ℝ) ≤ (2 * Pt) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hPs0.le hPs_le_2Pt (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hPt0.le
    calc Ps ^ (1 / 2 : ℝ) * x2Norm as gu gv
        ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * Pt ^ (1 / 2 : ℝ)) * x2Norm at' gu gv :=
          mul_le_mul hP12 hx2 (x2Norm_nonneg _ _ _) (by positivity)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (Pt ^ (1 / 2 : ℝ) * x2Norm at' gu gv) := by ring
      _ ≤ (2 : ℝ) ^ C.H * (Pt ^ (1 / 2 : ℝ) * x2Norm at' gu gv) :=
          mul_le_mul_of_nonneg_right h2H_ge_sqrt2 (mul_nonneg (Real.rpow_nonneg hPt0.le _) (x2Norm_nonneg _ _ _))
  -- Component 2: strip `Icc 0 3` supremum is identical and nonnegative
  have h2_nn : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) := by
    obtain ⟨M1, hM1⟩ := hfin.1
    refine le_trans (add_nonneg (abs_nonneg (gu 0)) (abs_nonneg (gv 0))) ?_
    exact le_csSup ⟨M1, by rintro _ ⟨x, hx, rfl⟩; exact hM1 x hx⟩ ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  have h2 : sSup ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) ≤
      (2 : ℝ) ^ C.H * sSup ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) :=
    le_mul_of_one_le_left h2_nn h2H_ge1
  -- Component 3: hot tail supremum over `Ici (cutPoint C.Kout Ps) ⊆ Ici (cutPoint C.Kin Pt)`
  have h3 : Ps ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kout Ps)) ≤
      (2 : ℝ) ^ C.H * (Pt ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kin Pt))) := by
    have hsub : (fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kout Ps) ⊆
        (fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kin Pt) :=
      Set.image_mono (Ici_subset_Ici.mpr hcut_le)
    have hne : ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kout Ps)).Nonempty :=
      ⟨_, ⟨cutPoint C.Kout Ps, mem_Ici.mpr le_rfl, rfl⟩⟩
    have hbdd : BddAbove ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kin Pt)) := by
      obtain ⟨N2, hN2⟩ := hfin.2
      exact ⟨N2, by rintro _ ⟨x, hx, rfl⟩; exact hN2 x hx⟩
    have hsup_le : sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kout Ps)) ≤
        sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kin Pt)) :=
      csSup_le_csSup hbdd hne hsub
    have hsup_nn : 0 ≤ sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kout Ps)) := by
      have hbdd_out : BddAbove ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kout Ps)) :=
        hbdd.mono hsub
      have h0 : 0 ≤ (1 + cutPoint C.Kout Ps) ^ (-C.Jsp) * |gu (cutPoint C.Kout Ps)| :=
        mul_nonneg (Real.rpow_nonneg (by linarith only [hKout_nn]) _) (abs_nonneg _)
      exact h0.trans (le_csSup hbdd_out ⟨cutPoint C.Kout Ps, mem_Ici.mpr le_rfl, rfl⟩)
    have hPH : Ps ^ C.H ≤ (2 : ℝ) ^ C.H * Pt ^ C.H := by
      calc Ps ^ C.H ≤ (2 * Pt) ^ C.H := Real.rpow_le_rpow hPs0.le hPs_le_2Pt hH_nn
        _ = (2 : ℝ) ^ C.H * Pt ^ C.H := Real.mul_rpow (by norm_num) hPt0.le
    calc Ps ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kout Ps))
        ≤ ((2 : ℝ) ^ C.H * Pt ^ C.H) *
            sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kin Pt)) :=
          mul_le_mul hPH hsup_le hsup_nn (by positivity)
      _ = (2 : ℝ) ^ C.H * (Pt ^ C.H *
            sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (cutPoint C.Kin Pt))) := by ring
  unfold prepFnNorm prepNorm
  have heq_in : 1 + (C.Kin * Real.log Pt - innerC0) / Pt = cutPoint C.Kin Pt := rfl
  have heq_out : 1 + (C.Kout * Real.log Ps - innerC0) / Ps = cutPoint C.Kout Ps := rfl
  rw [heq_in, heq_out, Real.sqrt_eq_rpow Ps, Real.sqrt_eq_rpow Pt]
  unfold x2Norm at h1
  linarith only [h1, h2, h3]

end CausalPrepTransfer

/-! ### 4. Sharp `X²` prepared-row causal bound (`prepared_row_sharpX_bound`) -/

section PreparedRowSharpX

set_option maxHeartbeats 1600000 in
/-- **Sharp `X²` prepared-row causal bound on `Icc s₀ s`**:
gains the full `1 / √Ps` factor over `DynVIIA9.prepared_row_bound` for BOTH raw and
`Q_t`-projected prepared rows, using ONLY `trajsourcev6_theorem_final_statement`,
`Need.artificialv4_opnorm_kernel`, `causal_nearby_prepFnNorm_le`, and literal `NEEDS.md`
modal bounds (`hcr`, `hFaRows`, `hP34`). -/
theorem prepared_row_sharpX_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData)
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hCR : Need.central_row_bounds PF)
    (hFaR : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (M₀ Ng : PosPoly)
    (c Mexp : ℝ) (m : ℕ) (N : PosPoly) (J' : ℝ)
    (_hMexp : 0 ≤ Mexp) (_hJ' : 0 < J') :
    ∃ (Nout : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        Measurable (Function.uncurry Gu) →
        Measurable (Function.uncurry Gv) →
        (∀ t ∈ Icc s₀ s₁,
          let at' := refA ν (y.β t)
          let Pt := refP ν (y.β t)
          IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
          prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Real.exp (c * at') ∧
          ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
            N.eval at' * Real.exp (c * at') * Pt ^ Mexp * (1 + x) ^ m) →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let QGu := fun t x =>
            if ht : βmin ≤ y.β t then
              Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
            else 0
          let QGv := fun t x =>
            if ht : βmin ≤ y.β t then
              Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
            else 0
          let fRaw : ℝ → AugSpace as := fun t =>
            let rJ := Js / y.factorJ ν ρ s₀ t
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
            ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
          let fProj : ℝ → AugSpace as := fun t =>
            let rJ := Js / y.factorJ ν ρ s₀ t
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (QGu t x : ℂ)), R10.toLpOU as (fun x => (QGv t x : ℂ)))
            ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
          let farSet := Icc s₀ s ∩ {t | 1 < |refA ν (y.β t) - as|}
          (IntegrableOn fRaw (Icc s₀ s) ∧
            IntegrableOn (fun t => ‖(fRaw t).1‖) (Icc s₀ s) ∧
            (∫ t in Icc s₀ s, ‖(fRaw t).1‖) ≤ Nout.eval as * Real.exp (c * as) / √Ps ∧
            (∫ t in farSet, ‖(fRaw t).1‖) ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J') ∧
          (IntegrableOn fProj (Icc s₀ s) ∧
            IntegrableOn (fun t => ‖(fProj t).1‖) (Icc s₀ s) ∧
            (∫ t in Icc s₀ s, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) / √Ps ∧
            (∫ t in farSet, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J') := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Ncr, βcr, hβcr_min, hcr⟩ := hCR
  obtain ⟨Nfa, βfa, hβfa_min, hfa_bds, _⟩ := hFaR
  obtain ⟨N34, _, β34, _, _, hβ34_min, _, _, _, h34_m, _, h34_meas⟩ := hP34
  obtain ⟨σ_op, βop, NqOp, hσop_pos, hβop_min, hop⟩ := hOp
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  -- Combined prepared polynomial for `Q_t G`
  set N_Q : PosPoly := ((PosPoly.const 2 two_pos).mul N).add
    ((PosPoly.const 8 (by norm_num)).mul ((Ncr.mul (Nfa.add (N34.add (PosPoly.const 1 one_pos)))).mul N))
  set M_Q : ℝ := max Mexp 1
  set m_Q : ℕ := max m 2
  have hMQ_nn : 0 ≤ M_Q := le_max_of_le_right zero_le_one
  set J'' : ℝ := max J' 1
  have hJ''_pos : 0 < J'' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨σ_th, βth, hσth_pos, hβth_min, hth_q⟩ := hThm hρ ((Ng.deg : ℝ) + 4) Cv |c| M_Q m_Q N_Q
    (by positivity) hCv_pos (abs_nonneg c) hMQ_nn
  obtain ⟨Nq, NqJ, hth_spec⟩ := hth_q 0 J'' hJ''_pos
  set σ_min : ℝ := min σ_th σ_op
  have hσmin_pos : 0 < σ_min := lt_min hσth_pos hσop_pos
  obtain ⟨βJ, _, hJ_rat⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng hσmin_pos
  set Cnear : ℝ := (2 : ℝ) ^ C.H * Real.exp |c|
  have hCnear_pos : 0 < Cnear := by positivity
  set Nout : PosPoly := ((PosPoly.const Cnear hCnear_pos).mul (N_Q.mul (NqOp 0))).add (Nq.add NqJ)
  set βlog : ℝ := Real.exp (2 * |innerC0| + 1)
  set βstar : ℝ := max (max (max βcr βfa) (max β34 βsp))
    (max (max βth (max βop βJ)) (max βF (max βC (max βlog 16))))
  have hβstar_min : βmin ≤ βstar :=
    hβcr_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nout, βstar, hβstar_min, fun y s₀ s₁ Gu Gv hctx hβ₀ hH1 hGu_m hGv_m hG_bds s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hsub_s : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs.2
  have hpath := hsp c y s₀ s₁ hctx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1
  have hrat := hJ_rat y s₀ s₁ hctx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 s hs
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Js := y.factorJ ν ρ s₀ s
  have hβF_le : ∀ t ∈ Icc s₀ s₁, βF ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hβC_le : ∀ t ∈ Icc s₀ s₁, βC ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hFs := hF (y.β s) (hβF_le s hs) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has_pos : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hsqPs_pos : 0 < √Ps := Real.sqrt_pos.mpr hPs_pos
  -- Monotonicity of `refA ν` on `Ici βF`, hence `refA ν (y.β t) ≤ as` for `t ∈ Icc s₀ s`
  have hrefA_mono : MonotoneOn (refA ν) (Ici βF) :=
    monotoneOn_refA_of_deriv fun β hβ => by
      obtain ⟨a', ha', hlo, _⟩ := (hF β hβ ν hν).2.2.2.2.2.2.2.2.2.1
      have hβ0 : 0 < β := lt_of_lt_of_le (by linarith only [hβF1]) hβ
      exact ⟨a', ha', by nlinarith only [hlo, hβ0]⟩
  have ha_le_as : ∀ t ∈ Icc s₀ s, refA ν (y.β t) ≤ as := fun t ht => by
    have hβ_le : y.β t ≤ y.β s := chartPathCtx_monotoneOn_beta hctx hH1 (hsub_s ht) hs ht.2
    exact hrefA_mono (hβF_le t (hsub_s ht)) (hβF_le s hs) hβ_le
  -- Continuity of `a, P, eps, J` on `Icc s₀ s₁`
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβC_le t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (chartPathCtx_continuousOn_β hctx t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ s₁) := fun t ht => by
    obtain ⟨P', hPd, _⟩ := (hF (y.β t) (hβF_le t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (chartPathCtx_continuousOn_β hctx t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) :=
    chartPathCtx_continuousOn_eps hctx (fun β hβ' => by
      obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
      exact ⟨da.continuousAt, dμ.continuousAt⟩) hβC_le
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ s₁) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hrJ_aesm : AEStronglyMeasurable (fun t => ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) (volume.restrict (Icc s₀ s)) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').mono hsub_s)).aestronglyMeasurable
      measurableSet_Icc
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  -- Operator-norm kernel at `β = y.β s`
  obtain ⟨kY, kX, hk_nn, hk_mom, hk_op⟩ := hop (y.β s) hβs
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))
  obtain ⟨_, hkX_int, _, hkX_bd⟩ := hk_mom 0
  simp only [pow_zero, one_mul, mul_one] at hkX_int hkX_bd
  -- Measurable near/far partition of `Icc s₀ s`
  set nearSet : Set ℝ := Icc s₀ s ∩ {t | |refA ν (y.β t) - as| ≤ 1}
  set farSet : Set ℝ := Icc s₀ s ∩ {t | 1 < |refA ν (y.β t) - as|}
  have hfar_m : MeasurableSet farSet := by
    let a_ext : ℝ → ℝ := (Icc s₀ s).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 0)
    have ha_ext_m : Measurable a_ext :=
      (((hca.mono hsub_s).sub continuousOn_const).abs).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : farSet = Icc s₀ s ∩ a_ext ⁻¹' Ioi 1 := by
      ext t; by_cases ht : t ∈ Icc s₀ s <;> simp [farSet, a_ext, ht]
    rw [heq]; exact measurableSet_Icc.inter (ha_ext_m measurableSet_Ioi)
  have hnear_m : MeasurableSet nearSet := by
    have heq : nearSet = Icc s₀ s \ farSet := by
      ext t; simp only [nearSet, farSet, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
    rw [heq]; exact measurableSet_Icc.diff hfar_m
  have hunion : nearSet ∪ farSet = Icc s₀ s := by
    ext t; simp only [nearSet, farSet, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_or_gt |refA ν (y.β t) - as| 1 with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  have hdisj : Disjoint nearSet farSet := by
    rw [Set.disjoint_left]; intro t h1 h2
    have h1' : |refA ν (y.β t) - as| ≤ 1 := h1.2
    have h2' : 1 < |refA ν (y.β t) - as| := h2.2
    linarith only [h1', h2']
  -- Core runner: given ANY jointly measurable `(Hu, Hv)` obeying `(N_Q, M_Q, m_Q)` + `IsPrepFinite`, prove all 4 bounds!
  have hrun : ∀ (Hu Hv : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry Hu) → Measurable (Function.uncurry Hv) →
      (∀ t ∈ Icc s₀ s₁,
        let at' := refA ν (y.β t)
        let Pt := refP ν (y.β t)
        IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) ∧
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_Q.eval at' * Real.exp (c * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q) →
      let f : ℝ → AugSpace as := fun t =>
        let rJ := Js / y.factorJ ν ρ s₀ t
        let src : H2Space as :=
          (R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ)))
        ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
      IntegrableOn f (Icc s₀ s) ∧
      IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ s) ∧
      (∫ t in Icc s₀ s, ‖(f t).1‖) ≤ Nout.eval as * Real.exp (c * as) / √Ps ∧
      (∫ t in farSet, ‖(f t).1‖) ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
    intro Hu Hv hHum hHvm hHbds
    have hth := (hth_spec s₀ s₁ y.β (fun a => Real.exp (c * a))
      (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
      hpath).1 Hu Hv hHum hHvm hHbds (Icc s₀ s) measurableSet_Icc hsub_s s hs hβs
    obtain ⟨hintY_th, hintX_th, _, _, hbdFar_th⟩ := hth
    simp only [pow_zero, one_mul, mul_one] at hintY_th hintX_th hbdFar_th
    -- Measurability & integrability on `Icc s₀ s`
    have hcont_env : ContinuousOn (fun t => N_Q.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t)) *
        (refP ν (y.β t)) ^ M_Q) (Icc s₀ s₁) :=
      ((N_Q.continuous_eval.comp_continuousOn hca).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hca))).mul
        (hcP.rpow_const fun t ht => Or.inl (by linarith only [(hF (y.β t) (hβF_le t ht) ν hν).2.2.2.1]))
    obtain ⟨M_unif, hM_unif⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_env
    have hsrc_m : AEStronglyMeasurable (fun t =>
        ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))) : H2Space as))
        (volume.restrict (Icc s₀ s)) :=
      aestronglyMeasurable_toLpOU_pair_of_joint has_pos m_Q hHum hHvm fun t ht x hx => by
        refine (hHbds t (hsub_s ht)).2.2 x hx |>.trans ?_
        have h1 := hM_unif t (hsub_s ht); rw [Real.norm_eq_abs] at h1
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (by positivity)
    have hsk_m : AEStronglyMeasurable (fun t =>
        Ss.splitKernel (s - t) ((R10.toLpOU as (fun x => (Hu t x : ℂ)),
          R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) (volume.restrict (Icc s₀ s)) :=
      aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc (hsrc_m.prodMk aestronglyMeasurable_const)
    have hf_m : AEStronglyMeasurable (fun t =>
        ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0))
        (volume.restrict (Icc s₀ s)) := hrJ_aesm.smul hsk_m
    have hf_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)),
        R10.pairFormDomain Ds.ha ((((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1) := by
      filter_upwards [hne_ae] with t hne
      exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hf_Y_m : AEStronglyMeasurable (fun t => Ss.augYNorm C.M
        (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)))
        (volume.restrict (Icc s₀ s)) :=
      aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
        (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hf_m hf_dom_ae
    have hf_X_m : AEStronglyMeasurable (fun t => ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖)
        (volume.restrict (Icc s₀ s)) :=
      (continuous_fst.comp_aestronglyMeasurable hf_m).norm
    have hrat_th : ∀ t ∈ Icc s₀ s, Js / y.factorJ ν ρ s₀ t ≤ Real.exp (σ_th * as * |s - t|) := fun t ht =>
      (hrat t (hsub_s ht)).2.1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) has_pos.le) (abs_nonneg _)))
    have hrat_op : ∀ t ∈ Icc s₀ s, Js / y.factorJ ν ρ s₀ t ≤ Real.exp (σ_op * as * |s - t|) := fun t ht =>
      (hrat t (hsub_s ht)).2.1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) has_pos.le) (abs_nonneg _)))
    have hpt_Y : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)),
        Ss.augYNorm C.M (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) ≤
        Real.exp (σ_th * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
      have hd := splitKernel_mem_pairFormDomain Ss hPhi_dom hne
        ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)
      have hsc := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) hd
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrat t (hsub_s ht)).1] at hsc
      exact hsc.trans (mul_le_mul_of_nonneg_right (hrat_th t ht) (augYNorm_nonneg_of Ss C.M _))
    have hpt_X : ∀ᵐ t ∂(volume.restrict (Icc s₀ s)),
        ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ ≤
        Real.exp (σ_th * as * |s - t|) * ‖(Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrat t (hsub_s ht)).1]
      exact mul_le_mul_of_nonneg_right (hrat_th t ht) (norm_nonneg _)
    have hY_int : IntegrableOn (fun t => Ss.augYNorm C.M
        (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0))) (Icc s₀ s) :=
      hintY_th.mono' hf_Y_m (hpt_Y.mono fun t ht => by
        rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
    have hX_int : IntegrableOn (fun t => ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) (Icc s₀ s) :=
      hintX_th.mono' hf_X_m (hpt_X.mono fun t ht => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
    have hf_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hf_m hY_int hX_int
    -- Far-set bound (both `/ Ps ^ J''` and `/ Ps ^ J'`)
    have hI_far_J'' : (∫ t in farSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        NqJ.eval as * Real.exp (c * as) / Ps ^ J'' := by
      have hsub_f : farSet ⊆ Icc s₀ s := inter_subset_left
      have hpt_far : ∀ᵐ t ∂(volume.restrict farSet),
          ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ ≤
          Real.exp (σ_th * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) +
          Real.exp (σ_th * as * |s - t|) * ‖(Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_f hpt_X] with t h2
        have hY_nn : 0 ≤ Real.exp (σ_th * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) :=
          mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg_of Ss C.M _)
        linarith only [h2, hY_nn]
      exact (integral_mono_ae (hX_int.mono_set hsub_f) ((hintY_th.add hintX_th).mono_set hsub_f) hpt_far).trans hbdFar_th
    have hNqJ_le : NqJ.eval as ≤ Nout.eval as := by
      dsimp only [Nout]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have := N_Q.eval_nonneg has_pos.le; have := (NqOp 0).eval_nonneg has_pos.le
      have := Nq.eval_nonneg has_pos.le
      have hprod : 0 ≤ Cnear * (N_Q.eval as * (NqOp 0).eval as) := by positivity
      linarith only [this, hprod]
    have hI_far_J' : (∫ t in farSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
      have hP_le : Ps ^ J' ≤ Ps ^ J'' := Real.rpow_le_rpow_of_exponent_le hPs1 (le_max_left _ _)
      calc _ ≤ NqJ.eval as * Real.exp (c * as) / Ps ^ J'' := hI_far_J''
        _ ≤ NqJ.eval as * Real.exp (c * as) / Ps ^ J' :=
            div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) (Real.exp_pos _).le)
              (Real.rpow_pos_of_pos hPs_pos _) hP_le
        _ ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J' :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNqJ_le (Real.exp_pos _).le)
              (Real.rpow_pos_of_pos hPs_pos _).le
    have hI_far_sqrt : (∫ t in farSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        NqJ.eval as * Real.exp (c * as) / √Ps := by
      have hP_le : √Ps ≤ Ps ^ J'' := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hPs1 ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (le_max_right _ _))
      exact hI_far_J''.trans (div_le_div_of_nonneg_left
        (mul_nonneg (NqJ.eval_nonneg has_pos.le) (Real.exp_pos _).le) hsqPs_pos hP_le)
    -- Near-set bound via `causal_nearby_prepFnNorm_le` + `hOp`!
    have hI_near : (∫ t in nearSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        Cnear * (N_Q.eval as * (NqOp 0).eval as) * Real.exp (c * as) / √Ps := by
      set B_near : ℝ := Cnear * N_Q.eval as * Real.exp (c * as)
      have hB_nn : 0 ≤ B_near := mul_nonneg (mul_nonneg hCnear_pos.le (N_Q.eval_nonneg has_pos.le)) (Real.exp_pos _).le
      have hshift_int : Integrable (fun t : ℝ => Real.exp (σ_op * as * |s - t|) * kX (s - t)) :=
        hkX_int.comp_sub_left s
      have hpt_near : ∀ t ∈ nearSet,
          ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ ≤
          B_near * (Real.exp (σ_op * as * |s - t|) * kX (s - t)) := by
        intro t ⟨ht_s, hdiff_t⟩
        have ht_1 : t ∈ Icc s₀ s₁ := hsub_s ht_s
        set at' := refA ν (y.β t)
        set Pt := refP ν (y.β t)
        have hFt := hF (y.β t) (hβF_le t ht_1) ν hν
        have hat'100 : 100 ≤ at' := by linarith only [hFt.1]
        have hat'_le : at' ≤ as := ha_le_as t ht_s
        have hlogPt : 2 * |innerC0| + 1 ≤ Real.log Pt := by
          have hβlog_le : βlog ≤ y.β t :=
            (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht_1)))))
          have h1 : βlog ≤ Pt := hβlog_le.trans hFt.2.2.2.2.1
          have h2 := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at h2
        have hgu_t : Measurable (Hu t) := hHum.comp (measurable_const.prodMk measurable_id)
        have hgv_t : Measurable (Hv t) := hHvm.comp (measurable_const.prodMk measurable_id)
        obtain ⟨hfin_out, hprep_out⟩ := causal_nearby_prepFnNorm_le C m_Q hat'100 hat'_le hdiff_t hlogPt
          hgu_t hgv_t (hHbds t ht_1).2.2 (hHbds t ht_1).1
        -- `toLpOU as` agrees a.e. with `(Hu t, Hv t)` via polynomial envelope
        have hHu_mem : MemLp (fun x => (Hu t x : ℂ)) 2 (ouMeasure as) :=
          memLp_ouMeasure_of_poly_bound (M := N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q) has_pos m_Q hgu_t fun x hx => by
            linarith only [(hHbds t ht_1).2.2 x hx, abs_nonneg (Hv t x)]
        have hHv_mem : MemLp (fun x => (Hv t x : ℂ)) 2 (ouMeasure as) :=
          memLp_ouMeasure_of_poly_bound (M := N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q) has_pos m_Q hgv_t fun x hx => by
            linarith only [(hHbds t ht_1).2.2 x hx, abs_nonneg (Hu t x)]
        have hcoe1 : (R10.toLpOU as (fun x => (Hu t x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (Hu t x : ℂ) := by
          rw [R10.toLpOU_eq_of_memLp hHu_mem]; exact hHu_mem.coeFn_toLp
        have hcoe2 : (R10.toLpOU as (fun x => (Hv t x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (Hv t x : ℂ) := by
          rw [R10.toLpOU_eq_of_memLp hHv_mem]; exact hHv_mem.coeFn_toLp
        have hop_t := (hk_op (s - t) (R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ)))
          (Hu t) (Hv t) hgu_t hgv_t hfin_out hcoe1 hcoe2).2
        have hNQ_mono : N_Q.eval at' ≤ N_Q.eval as := posPoly_eval_mono N_Q (by linarith only [hat'100]) hat'_le
        have hexp_near : Real.exp (c * at') ≤ Real.exp |c| * Real.exp (c * as) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : c * (at' - as) ≤ |c| :=
            (le_abs_self _).trans ((abs_mul c (at' - as)).le.trans (mul_le_of_le_one_right (abs_nonneg c) hdiff_t))
          linarith only [h1]
        have hprep_B : prepFnNorm as Ps C.H C.Jsp C.Kout (Hu t) (Hv t) ≤ B_near := by
          calc prepFnNorm as Ps C.H C.Jsp C.Kout (Hu t) (Hv t)
              ≤ (2 : ℝ) ^ C.H * prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) := hprep_out
            _ ≤ (2 : ℝ) ^ C.H * (N_Q.eval at' * Real.exp (c * at')) :=
                mul_le_mul_of_nonneg_left (hHbds t ht_1).2.1 (by positivity)
            _ ≤ (2 : ℝ) ^ C.H * (N_Q.eval as * (Real.exp |c| * Real.exp (c * as))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hNQ_mono hexp_near (Real.exp_pos _).le (N_Q.eval_nonneg has_pos.le)) (by positivity)
            _ = B_near := by dsimp only [B_near, Cnear]; ring
        rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrat t ht_1).1]
        calc (Js / y.factorJ ν ρ s₀ t) * ‖(Ss.splitKernel (s - t)
                ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖
            ≤ Real.exp (σ_op * as * |s - t|) * (kX (s - t) * prepFnNorm as Ps C.H C.Jsp C.Kout (Hu t) (Hv t)) :=
              mul_le_mul (hrat_op t ht_s) hop_t (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp (σ_op * as * |s - t|) * (kX (s - t) * B_near) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprep_B (hk_nn (s - t)).2) (Real.exp_pos _).le
          _ = B_near * (Real.exp (σ_op * as * |s - t|) * kX (s - t)) := by ring
      have h1 : (∫ t in nearSet, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
          ∫ t in nearSet, B_near * (Real.exp (σ_op * as * |s - t|) * kX (s - t)) :=
        setIntegral_mono_on (hX_int.mono_set inter_subset_left) (hshift_int.const_mul B_near).integrableOn hnear_m hpt_near
      have h2 : (∫ t in nearSet, B_near * (Real.exp (σ_op * as * |s - t|) * kX (s - t))) =
          B_near * ∫ t in nearSet, Real.exp (σ_op * as * |s - t|) * kX (s - t) := integral_const_mul _ _
      have h3 : (∫ t in nearSet, Real.exp (σ_op * as * |s - t|) * kX (s - t)) ≤
          ∫ t : ℝ, Real.exp (σ_op * as * |s - t|) * kX (s - t) :=
        setIntegral_le_integral hshift_int (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (hk_nn (s - t)).2)
      have h4 : (∫ t : ℝ, Real.exp (σ_op * as * |s - t|) * kX (s - t)) =
          ∫ τ : ℝ, Real.exp (σ_op * as * |τ|) * kX τ :=
        MeasureTheory.integral_sub_left_eq_self (fun τ => Real.exp (σ_op * as * |τ|) * kX τ) volume s
      calc _ ≤ B_near * ∫ t in nearSet, Real.exp (σ_op * as * |s - t|) * kX (s - t) := h1.trans_eq h2
        _ ≤ B_near * ∫ τ : ℝ, Real.exp (σ_op * as * |τ|) * kX τ :=
            mul_le_mul_of_nonneg_left (h3.trans_eq h4) hB_nn
        _ ≤ B_near * ((NqOp 0).eval as / √Ps) := mul_le_mul_of_nonneg_left hkX_bd hB_nn
        _ = Cnear * (N_Q.eval as * (NqOp 0).eval as) * Real.exp (c * as) / √Ps := by dsimp only [B_near]; ring
    -- Sum `nearSet` + `farSet`
    have hI_tot : (∫ t in Icc s₀ s, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        Nout.eval as * Real.exp (c * as) / √Ps := by
      rw [← hunion, setIntegral_union hdisj hfar_m (hX_int.mono_set inter_subset_left) (hX_int.mono_set inter_subset_left)]
      have hNout_eq : Nout.eval as = Cnear * (N_Q.eval as * (NqOp 0).eval as) + (Nq.eval as + NqJ.eval as) := by
        dsimp only [Nout]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have hNq_nn : 0 ≤ Nq.eval as * Real.exp (c * as) / √Ps :=
        div_nonneg (mul_nonneg (Nq.eval_nonneg has_pos.le) (Real.exp_pos _).le) hsqPs_pos.le
      rw [hNout_eq, add_mul, add_mul, add_div, add_div]
      linarith only [hI_near, hI_far_sqrt, hNq_nn]
    exact ⟨hf_int, hX_int, hI_tot, hI_far_J'⟩
  -- 1. Raw row
  have hraw_res := hrun Gu Gv hGu_m hGv_m fun t ht => by
    have hFt := hF (y.β t) (hβF_le t ht) ν hν
    have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    have hPt1 : 1 ≤ refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hN_le : N.eval (refA ν (y.β t)) ≤ N_Q.eval (refA ν (y.β t)) := by
      dsimp only [N_Q]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 := Ncr.eval_nonneg hat0.le; have h2 := Nfa.eval_nonneg hat0.le
      have h3 := N34.eval_nonneg hat0.le; have h4 := N.eval_nonneg hat0.le
      have hprod : 0 ≤ 8 * (Ncr.eval (refA ν (y.β t)) * (Nfa.eval (refA ν (y.β t)) + (N34.eval (refA ν (y.β t)) + 1)) * N.eval (refA ν (y.β t))) := by positivity
      linarith only [h4, hprod]
    refine ⟨(hG_bds t ht).1, (hG_bds t ht).2.1.trans (mul_le_mul_of_nonneg_right hN_le (Real.exp_pos _).le), fun x hx => ?_⟩
    refine (hG_bds t ht).2.2 x hx |>.trans ?_
    have hP_le : (refP ν (y.β t)) ^ Mexp ≤ (refP ν (y.β t)) ^ M_Q :=
      Real.rpow_le_rpow_of_exponent_le hPt1 (le_max_left _ _)
    have hx_le : (1 + x) ^ m ≤ (1 + x) ^ m_Q := pow_le_pow_right₀ (by linarith only [hx]) (le_max_left _ _)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hN_le (Real.exp_pos (c * refA ν (y.β t))).le) hP_le
      (Real.rpow_nonneg (by linarith only [hPt1]) _)
      (mul_nonneg (N_Q.eval_nonneg hat0.le) (Real.exp_pos (c * refA ν (y.β t))).le)
    have hNQ_nn := N_Q.eval_nonneg hat0.le
    exact mul_le_mul h1 hx_le (by positivity) (by positivity)
  -- 2. Projected row `Q_t G`
  have hQ_res :
      let QGu := fun t x =>
        if ht : βmin ≤ y.β t then
          Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
        else 0
      let QGv := fun t x =>
        if ht : βmin ≤ y.β t then
          Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
        else 0
      let fProj : ℝ → AugSpace as := fun t =>
        let rJ := Js / y.factorJ ν ρ s₀ t
        let src : H2Space as :=
          (R10.toLpOU as (fun x => (QGu t x : ℂ)), R10.toLpOU as (fun x => (QGv t x : ℂ)))
        ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
      IntegrableOn fProj (Icc s₀ s) ∧
      IntegrableOn (fun t => ‖(fProj t).1‖) (Icc s₀ s) ∧
      (∫ t in Icc s₀ s, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) / √Ps ∧
      (∫ t in farSet, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
    let Hu : ℝ → ℝ → ℝ := fun t x =>
      if t ∈ Icc s₀ s₁ then
        if ht : βmin ≤ y.β t then
          Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
        else 0
      else 0
    let Hv : ℝ → ℝ → ℝ := fun t x =>
      if t ∈ Icc s₀ s₁ then
        if ht : βmin ≤ y.β t then
          Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
        else 0
      else 0
    have hcont_G : ContinuousOn (fun t => N.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t)) *
        (refP ν (y.β t)) ^ Mexp) (Icc s₀ s₁) :=
      ((N.continuous_eval.comp_continuousOn hca).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hca))).mul
        (hcP.rpow_const fun t ht => Or.inl (by linarith only [(hF (y.β t) (hβF_le t ht) ν hν).2.2.2.1]))
    obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_G
    have hβ34_le : ∀ t ∈ Icc s₀ s₁, β34 ≤ y.β t := fun t ht =>
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))
    have hphi_m : ∀ i ∈ centralModes,
        Measurable (Function.uncurry fun t x =>
          if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0 else 0) ∧
        Measurable (Function.uncurry fun t x =>
          if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0 else 0) := by
      intro i hi
      obtain ⟨hφu_m, hφv_m, _, _, _⟩ := h34_meas.2.2.2.2.2.2.2 i hi
      let β_ext : ℝ → ℝ := (Icc s₀ s₁).piecewise y.β (fun _ => β34)
      have hβ_ext_m : Measurable β_ext :=
        (chartPathCtx_continuousOn_β hctx).measurable_piecewise continuousOn_const measurableSet_Icc
      have hcomp_u : Measurable (fun p : ℝ × ℝ =>
          ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
            if h : βmin ≤ β then (PF.five β h).phiU i x else 0)) (β_ext p.1, p.2)) :=
        hφu_m.comp ((hβ_ext_m.comp measurable_fst).prodMk measurable_snd)
      have hcomp_v : Measurable (fun p : ℝ × ℝ =>
          ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
            if h : βmin ≤ β then (PF.five β h).phiV i x else 0)) (β_ext p.1, p.2)) :=
        hφv_m.comp ((hβ_ext_m.comp measurable_fst).prodMk measurable_snd)
      constructor
      · have heq : (Icc s₀ s₁ ×ˢ univ).indicator (fun p : ℝ × ℝ =>
            ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
              if h : βmin ≤ β then (PF.five β h).phiU i x else 0)) (β_ext p.1, p.2)) =
            Function.uncurry fun t x =>
              if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0 else 0 := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
          · have htx : (t, x) ∈ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
            have h34x : (y.β t, x) ∈ Ici β34 ×ˢ (univ : Set ℝ) := ⟨hβ34_le t ht, mem_univ x⟩
            simp only [Set.indicator_of_mem htx, β_ext, Set.piecewise_eq_of_mem _ _ _ ht,
              Set.indicator_of_mem h34x, Function.uncurry, ite_eq_left ht]
          · have htx : (t, x) ∉ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := fun h => ht h.1
            simp only [Set.indicator_of_notMem htx, Function.uncurry, ite_eq_right ht]
        rw [← heq]; exact hcomp_u.indicator (measurableSet_Icc.prod MeasurableSet.univ)
      · have heq : (Icc s₀ s₁ ×ˢ univ).indicator (fun p : ℝ × ℝ =>
            ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
              if h : βmin ≤ β then (PF.five β h).phiV i x else 0)) (β_ext p.1, p.2)) =
            Function.uncurry fun t x =>
              if t ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0 else 0 := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
          · have htx : (t, x) ∈ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
            have h34x : (y.β t, x) ∈ Ici β34 ×ˢ (univ : Set ℝ) := ⟨hβ34_le t ht, mem_univ x⟩
            simp only [Set.indicator_of_mem htx, β_ext, Set.piecewise_eq_of_mem _ _ _ ht,
              Set.indicator_of_mem h34x, Function.uncurry, ite_eq_left ht]
          · have htx : (t, x) ∉ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := fun h => ht h.1
            simp only [Set.indicator_of_notMem htx, Function.uncurry, ite_eq_right ht]
        rw [← heq]; exact hcomp_v.indicator (measurableSet_Icc.prod MeasurableSet.univ)
    have hpsi_m : ∀ i ∈ centralModes,
        Measurable (fun t => if t ∈ Icc s₀ s₁ then
          if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0 else 0) := by
      intro i hi
      have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ s₁ y.β Gu Gv MG m hctx.s₀_lt_s₁
        (chartPathCtx_continuousOn_β hctx) hβ34_le hGu_m hGv_m fun t ht x hx =>
          (hG_bds t ht).2.2 x hx |>.trans (mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMG t ht)) (by positivity))).1
      have heq : (Icc s₀ s₁).indicator (fun t =>
          if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0) =
          fun t => if t ∈ Icc s₀ s₁ then
            if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0 else 0 := by
        ext t; by_cases ht : t ∈ Icc s₀ s₁ <;> simp [ht, Set.indicator]
      rwa [← heq]
    have hHum : Measurable (Function.uncurry Hu) := by
      have heq : Function.uncurry Hu = fun p : ℝ × ℝ =>
          (Icc s₀ s₁ ×ˢ univ).indicator (Function.uncurry Gu) p -
          ∑ i ∈ centralModes,
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (Gu p.1) (Gv p.1) else 0 else 0) *
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiU i p.2 else 0 else 0) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
        · have hβt := hβ_min t ht
          have htx : (t, x) ∈ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
          simp only [Function.uncurry, Hu, ite_eq_left ht, dite_eq_left hβt, Set.indicator_of_mem htx]
        · have htx : (t, x) ∉ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := fun h => ht h.1
          simp only [Function.uncurry, Hu, ite_eq_right ht, Set.indicator_of_notMem htx, zero_mul,
            Finset.sum_const_zero, sub_zero]
      rw [heq]
      exact (hGu_m.indicator (measurableSet_Icc.prod MeasurableSet.univ)).sub
        (Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hphi_m i hi).1)
    have hHvm : Measurable (Function.uncurry Hv) := by
      have heq : Function.uncurry Hv = fun p : ℝ × ℝ =>
          (Icc s₀ s₁ ×ˢ univ).indicator (Function.uncurry Gv) p -
          ∑ i ∈ centralModes,
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (Gu p.1) (Gv p.1) else 0 else 0) *
            (if p.1 ∈ Icc s₀ s₁ then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiV i p.2 else 0 else 0) := by
        ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ s₁
        · have hβt := hβ_min t ht
          have htx : (t, x) ∈ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
          simp only [Function.uncurry, Hv, ite_eq_left ht, dite_eq_left hβt, Set.indicator_of_mem htx]
        · have htx : (t, x) ∉ Icc s₀ s₁ ×ˢ (univ : Set ℝ) := fun h => ht h.1
          simp only [Function.uncurry, Hv, ite_eq_right ht, Set.indicator_of_notMem htx, zero_mul,
            Finset.sum_const_zero, sub_zero]
      rw [heq]
      exact (hGv_m.indicator (measurableSet_Icc.prod MeasurableSet.univ)).sub
        (Finset.measurable_sum centralModes fun i hi => ((hpsi_m i hi).comp measurable_fst).mul (hphi_m i hi).2)
    have hHbds : ∀ t ∈ Icc s₀ s₁,
        let at' := refA ν (y.β t)
        let Pt := refP ν (y.β t)
        IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) ∧
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_Q.eval at' * Real.exp (c * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
      intro t ht
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t); set Pt := refP ν (y.β t)
      set Dt := PF.coupled (y.β t) hβt; set St := PF.five (y.β t) hβt
      have hFt := hF (y.β t) (hβF_le t ht) ν hν
      have hat0 : 0 < at' := by linarith only [hFt.1]
      have hPt8 : 10 ^ 8 ≤ Pt := hFt.2.2.2.1
      have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
      have hPt0 : 0 < Pt := by linarith only [hPt8]
      have hsqPt0 : 0 < √Pt := Real.sqrt_pos.mpr hPt0
      have hcut_nn : 0 ≤ cutPoint C.Kin Pt := by
        unfold cutPoint
        have hlogP8 : 8 ≤ Real.log Pt := by
          have h1' : Real.exp 8 ≤ Pt := by
            have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            have : Real.exp 1 ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
          have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
        have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] : 0 ≤ C.Kin * Real.log Pt - innerC0) hPt0.le]
      have hGu_mem : MemLp (fun x => (Gu t x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := N.eval at' * Real.exp (c * at') * Pt ^ Mexp) hat0 m
          (hGu_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by linarith only [(hG_bds t ht).2.2 x hx, abs_nonneg (Gv t x)]
      have hGv_mem : MemLp (fun x => (Gv t x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := N.eval at' * Real.exp (c * at') * Pt ^ Mexp) hat0 m
          (hGv_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by linarith only [(hG_bds t ht).2.2 x hx, abs_nonneg (Gu t x)]
      have hx2_G : x2Norm at' (Gu t) (Gv t) ≤ N.eval at' * Real.exp (c * at') / √Pt := by
        rw [le_div_iff₀' hsqPt0]
        exact (x2Norm_le_of_prepFnNorm hPt0.le hcut_nn).trans (hG_bds t ht).2.1
      have hpsi_bd : ∀ i ∈ centralModes,
          |St.psiFn i (Gu t) (Gv t)| ≤ Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt := fun i hi => by
        have hcr_i := (hcr (y.β t) hβt ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))).1 i hi
        calc |St.psiFn i (Gu t) (Gv t)|
            ≤ ‖St.psi i‖ * x2Norm at' (Gu t) (Gv t) := abs_psiFn_le_opNorm_mul_x2Norm St i hGu_mem hGv_mem
          _ ≤ Ncr.eval at' * (N.eval at' * Real.exp (c * at') / √Pt) :=
              mul_le_mul hcr_i.2.2.1 hx2_G (x2Norm_nonneg _ _ _) (Ncr.eval_nonneg hat0.le)
          _ = Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt := by ring
      have hfa_t := hfa_bds (y.β t) hβt ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have h34_t := h34_m (y.β t) hβt (hβ34_le t ht)
      have hHu_eq : Hu t = fun x => Gu t x -
          (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) := by
        funext x; dsimp only [Hu, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
      have hHv_eq : Hv t = fun x => Gv t x -
          (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) := by
        funext x; dsimp only [Hv, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
      have hNQ_eval : N_Q.eval at' = 2 * N.eval at' + 8 * (Ncr.eval at' * (Nfa.eval at' + N34.eval at' + 1) * N.eval at') := by
        dsimp only [N_Q]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
      have hfin_phi : ∀ i ∈ centralModes,
          IsPrepFinite Pt C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := fun i hi => by
        refine isPrepFinite_of_poly_bound (k := 2) (N34.eval_nonneg hat0.le)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        have h1 := (h34_t i hi).1 x hx
        rw [abs_div, abs_div, abs_of_pos hsqPt0, ← add_div]
        exact (div_le_div_of_nonneg_right h1 hsqPt0.le).trans_eq (by field_simp [hsqPt0.ne']; ring)
      have hprep_mode : ∀ i ∈ centralModes,
          prepFnNorm at' Pt C.H C.Jsp C.Kin
            (fun x => St.psiFn i (Gu t) (Gv t) * St.phiU i x)
            (fun x => St.psiFn i (Gu t) (Gv t) * St.phiV i x) ≤
            Ncr.eval at' * Nfa.eval at' * N.eval at' * Real.exp (c * at') := fun i hi => by
        set sc : ℝ := St.psiFn i (Gu t) (Gv t) * √Pt
        have hfnU : (fun x => St.psiFn i (Gu t) (Gv t) * St.phiU i x) = fun x => sc * (St.phiU i x / √Pt) := by
          funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
        have hfnV : (fun x => St.psiFn i (Gu t) (Gv t) * St.phiV i x) = fun x => sc * (St.phiV i x / √Pt) := by
          funext x; dsimp only [sc]; field_simp [hsqPt0.ne']
        rw [hfnU, hfnV]
        have hsmul := prepFnNorm_smul_le (a := at') (H := C.H) (c := sc) hPt0.le hcut_nn (hfin_phi i hi)
        have hsc_le : |sc| ≤ Ncr.eval at' * N.eval at' * Real.exp (c * at') := by
          dsimp only [sc]; rw [abs_mul, abs_of_pos hsqPt0]
          calc |St.psiFn i (Gu t) (Gv t)| * √Pt
              ≤ (Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt) * √Pt :=
                mul_le_mul_of_nonneg_right (hpsi_bd i hi) hsqPt0.le
            _ = Ncr.eval at' * N.eval at' * Real.exp (c * at') := div_mul_cancel₀ _ hsqPt0.ne'
        have hNcr_nn := Ncr.eval_nonneg hat0.le; have hN_nn := N.eval_nonneg hat0.le
        calc _ ≤ |sc| * prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := hsmul
          _ ≤ (Ncr.eval at' * N.eval at' * Real.exp (c * at')) * Nfa.eval at' :=
              mul_le_mul hsc_le (hfa_t i hi).2.2 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by positivity)
          _ = Ncr.eval at' * Nfa.eval at' * N.eval at' * Real.exp (c * at') := by ring
      have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0,
          |St.psiFn i (Gu t) (Gv t) * St.phiU i x| + |St.psiFn i (Gu t) (Gv t) * St.phiV i x| ≤
            Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2 := fun i hi x hx => by
        rw [abs_mul, abs_mul, ← mul_add]
        have hNcr_nn := Ncr.eval_nonneg hat0.le; have hN_nn := N.eval_nonneg hat0.le
        calc _ ≤ (Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt) * (N34.eval at' * √Pt * (1 + x) ^ 2) :=
              mul_le_mul (hpsi_bd i hi) ((h34_t i hi).1 x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
          _ = Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2 := by
              field_simp [hsqPt0.ne']
      have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
      have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
      have hphi_mem : ∀ i ∈ centralModes,
          MemLp (fun x => ((St.psiFn i (Gu t) (Gv t) * St.phiU i x : ℝ) : ℂ)) 2 (ouMeasure at') ∧
          MemLp (fun x => ((St.psiFn i (Gu t) (Gv t) * St.phiV i x : ℝ) : ℂ)) 2 (ouMeasure at') := fun i hi => by
        have hcm : ∀ (u : ℝ → ℝ), Continuous u → (∀ x ≥ 0, |u x| ≤ Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2) →
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure at') := fun u hcu hbu =>
          memLp_ouMeasure_of_poly_bound hat0 2 hcu.measurable hbu
        have hcU : Continuous (St.phiU i) := by
          unfold FiveModeData.phiU
          have h1 := (ouRep_spec Dt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).1).1
          exact Complex.continuous_re.comp (continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
        have hcV : Continuous (St.phiV i) := by
          unfold FiveModeData.phiV
          have h1 := (ouRep_spec Dt.ha (R10.pairFormDomain.of_ouDomain (St.phi i).2).2).1
          exact Complex.continuous_re.comp (continuousOn_univ.mp (h1.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))
        exact ⟨hcm _ (continuous_const.mul hcU) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (Gu t) (Gv t) * St.phiV i x)],
          hcm _ (continuous_const.mul hcV) fun x hx => by linarith only [hmode_pt i hi x hx, abs_nonneg (St.psiFn i (Gu t) (Gv t) * St.phiU i x)]⟩
      have hfin_mode : ∀ i ∈ centralModes,
          IsPrepFinite Pt C.Jsp C.Kin
            (fun x => St.psiFn i (Gu t) (Gv t) * St.phiU i x)
            (fun x => St.psiFn i (Gu t) (Gv t) * St.phiV i x) := fun i hi =>
        isPrepFinite_of_poly_bound (k := 2)
          (by have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn (hmode_pt i hi)
      have hfin_sum : IsPrepFinite Pt C.Jsp C.Kin
          (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
          (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) := by
        refine isPrepFinite_of_poly_bound (M := 2 * (Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at')))
          (k := 2)
          (by have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity)
          (by norm_num; linarith only [C.hJsp]) hcut_nn fun x hx => ?_
        rw [abs_neg, abs_neg]
        have h1 := add_le_add (abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x)
            (St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
          (abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x)
            (St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x))
        linarith only [h1, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx]
      have hprep_sum : prepFnNorm at' Pt C.H C.Jsp C.Kin
          (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
          (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) ≤
          4 * Ncr.eval at' * Nfa.eval at' * N.eval at' * Real.exp (c * at') := by
        rw [prepFnNorm_neg_eq]
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
          (hphi_mem .weak hw_mem).1 (hphi_mem .weak hw_mem).2
          (hphi_mem .amp ha_mem).1 (hphi_mem .amp ha_mem).2
          (hfin_mode .weak hw_mem) (hfin_mode .amp ha_mem)
        linarith only [hadd, hprep_mode .weak hw_mem, hprep_mode .amp ha_mem]
      have hfin_Hu : IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) := by
        rw [hHu_eq, hHv_eq]
        simpa only [sub_eq_add_neg] using isPrepFinite_add hcut_nn (hG_bds t ht).1 hfin_sum
      refine ⟨hfin_Hu, ?_, ?_⟩
      · rw [hHu_eq, hHv_eq]
        have hsubU : (fun x => Gu t x - (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)) =
            fun x => Gu t x + (-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)) := by
          funext x; ring
        have hsubV : (fun x => Gv t x - (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) =
            fun x => Gv t x + (-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) := by
          funext x; ring
        rw [hsubU, hsubV]
        have hsumU_m : MemLp (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) : ℝ) : ℂ)) =
              fun x => -((St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x : ℝ) : ℂ) - ((St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x : ℝ) : ℂ) := by
            funext x; push_cast; ring
          rw [heq]; exact (hphi_mem .weak hw_mem).1.neg.sub (hphi_mem .amp ha_mem).1
        have hsumV_m : MemLp (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have heq : (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) : ℝ) : ℂ)) =
              fun x => -((St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x : ℝ) : ℂ) - ((St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x : ℝ) : ℂ) := by
            funext x; push_cast; ring
          rw [heq]; exact (hphi_mem .weak hw_mem).2.neg.sub (hphi_mem .amp ha_mem).2
        have hadd := prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
          hGu_mem hGv_mem hsumU_m hsumV_m (hG_bds t ht).1 hfin_sum
        have hnn : 0 ≤ 8 * (Ncr.eval at' * (N34.eval at' + 1) * N.eval at') * Real.exp (c * at') := by
          have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity
        rw [hNQ_eval]
        linarith only [hadd, (hG_bds t ht).2.1, hprep_sum, hnn]
      · intro x hx
        rw [hHu_eq, hHv_eq]
        have htriU := abs_sub (Gu t x) (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)
        have htriV := abs_sub (Gv t x) (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)
        have hsumU := abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x) (St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)
        have hsumV := abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x) (St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)
        have hP_M : Pt ^ Mexp ≤ Pt ^ M_Q := Real.rpow_le_rpow_of_exponent_le hPt1 (le_max_left _ _)
        have hP_1 : (1 : ℝ) ≤ Pt ^ M_Q := Real.one_le_rpow hPt1 hMQ_nn
        have hx_m : (1 + x) ^ m ≤ (1 + x) ^ m_Q := pow_le_pow_right₀ (by linarith only [hx]) (le_max_left _ _)
        have hx_2 : (1 + x) ^ 2 ≤ (1 + x) ^ m_Q := pow_le_pow_right₀ (by linarith only [hx]) (le_max_right _ _)
        have hG_m := (hG_bds t ht).2.2 x hx
        have h1 : N.eval at' * Real.exp (c * at') * Pt ^ Mexp * (1 + x) ^ m ≤
            N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
          have hN_nn := N.eval_nonneg hat0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hP_M (by positivity)) hx_m (by positivity) (by positivity)
        have h2 : 2 * (Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2) ≤
            2 * (Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q) := by
          have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le
          have hA : Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2 ≤
              Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
            have hstep1 : (1 + x) ^ 2 ≤ Pt ^ M_Q * (1 + x) ^ m_Q :=
              hx_2.trans (le_mul_of_one_le_left (by positivity) hP_1)
            calc _ ≤ (Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at')) * (Pt ^ M_Q * (1 + x) ^ m_Q) :=
                  mul_le_mul_of_nonneg_left hstep1 (by positivity)
              _ = _ := by ring
          linarith only [hA]
        have hcoeff : N.eval at' + 2 * (Ncr.eval at' * N34.eval at' * N.eval at') ≤ N_Q.eval at' := by
          rw [hNQ_eval]
          have h1 := Ncr.eval_nonneg hat0.le; have h2 := Nfa.eval_nonneg hat0.le
          have h3 := N34.eval_nonneg hat0.le; have h4 := N.eval_nonneg hat0.le
          have hA : 0 ≤ Ncr.eval at' * Nfa.eval at' * N.eval at' := by positivity
          have hB : 0 ≤ Ncr.eval at' * N34.eval at' * N.eval at' := by positivity
          have hC : 0 ≤ Ncr.eval at' * N.eval at' := by positivity
          linarith only [h4, hA, hB, hC]
        have hfinal := mul_le_mul_of_nonneg_right hcoeff
          (show 0 ≤ Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q by positivity)
        have htot : |Gu t x - (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)| +
            |Gv t x - (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)| ≤
            (N.eval at' + 2 * (Ncr.eval at' * N34.eval at' * N.eval at')) * (Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q) := by
          linarith only [htriU, htriV, hsumU, hsumV, hG_m, h1, h2, hmode_pt .weak hw_mem x hx, hmode_pt .amp ha_mem x hx]
        exact htot.trans (by linarith only [hfinal])
    obtain ⟨h1, h2, h3, h4⟩ := hrun Hu Hv hHum hHvm hHbds
    have hcongr : ∀ t ∈ Icc s₀ s,
        let rJ := Js / y.factorJ ν ρ s₀ t
        ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0) =
        ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => ((if ht : βmin ≤ y.β t then
              Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x else 0 : ℝ) : ℂ)),
            R10.toLpOU as (fun x => ((if ht : βmin ≤ y.β t then
              Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x else 0 : ℝ) : ℂ))), 0) := by
      intro t ht
      have hU : Hu t = fun x => if ht' : βmin ≤ y.β t then
          Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht').psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht').phiU i x else 0 := by
        funext x; dsimp only [Hu]; rw [ite_eq_left (hsub_s ht)]
      have hV : Hv t = fun x => if ht' : βmin ≤ y.β t then
          Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht').psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht').phiV i x else 0 := by
        funext x; dsimp only [Hv]; rw [ite_eq_left (hsub_s ht)]
      rw [hU, hV]
    have hcongr_norm : ∀ t ∈ Icc s₀ s,
        let rJ := Js / y.factorJ ν ρ s₀ t
        ‖(((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ =
        ‖(((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => ((if ht : βmin ≤ y.β t then
              Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x else 0 : ℝ) : ℂ)),
            R10.toLpOU as (fun x => ((if ht : βmin ≤ y.β t then
              Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x else 0 : ℝ) : ℂ))), 0)).1‖ :=
      fun t ht => congrArg (fun z : AugSpace as => ‖z.1‖) (hcongr t ht)
    refine ⟨h1.congr_fun hcongr measurableSet_Icc,
      h2.congr_fun hcongr_norm measurableSet_Icc, ?_, ?_⟩
    · rw [← setIntegral_congr_fun measurableSet_Icc hcongr_norm]; exact h3
    · rw [← setIntegral_congr_fun hfar_m (fun t ht => hcongr_norm t ht.1)]; exact h4
  exact ⟨hraw_res, hQ_res⟩

end PreparedRowSharpX

end ThermoBlowup.Dyn.Final.D
