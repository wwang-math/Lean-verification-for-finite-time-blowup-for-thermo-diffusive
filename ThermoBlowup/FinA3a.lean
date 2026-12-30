/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 3a): A3 Part (1) — Exact Phase ODEs (`fimiv7_phase_part1_final`)

Namespace: `ThermoBlowup.Dyn.Final.A`

Provides `StrictAugMemLpHalf` and the S12-repaired Part (1) exact phase ODEs `(fimiv7:bs)`
and `(fimiv7:hs)` consuming `M.mode_classical_C1_final PF` and `M.central_row_bounds_final PF`.
-/
import ThermoBlowup.FinM3
import ThermoBlowup.FinM8
import ThermoBlowup.DynVIIA8

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-- Strict Gaussian-slack `MemLp (a / 2)` for the augmented trajectory `(augUu, augUv)`,
used by `fimiv7_phase_part1_final` to discharge `M.central_row_bounds_final`'s strict-slack
`DifferentiableAt` hypothesis on `psiFn`. -/
def StrictAugMemLpHalf {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (_PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ β₀ : ℝ, βmin ≤ β₀ ∧
    ∀ β (_hβ : βmin ≤ β), β₀ ≤ β →
      ∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
        {y : ChartTraj} {s₀ S₁ s : ℝ},
        0 < R → IsPhysCutoff R χ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S₁ →
        s ∈ Icc s₀ S₁ → y.β s = β →
        MemLp (fun x => ((y.state s).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν β / 2)) ∧
        MemLp (fun x => ((y.state s).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (refA ν β / 2))

/-- Part (1) of #26 Lemma `fimiv7:phase`: exact ODEs `(fimiv7:bs)` and `(fimiv7:hs)` on `Ioo s₀ S`. -/
lemma fimiv7_phase_part1_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) {χ : ℝ → ℝ}
    (hχ : IsPhysCutoff C.R χ)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hC1 : M.mode_classical_C1_final PF)
    (hcr : M.central_row_bounds_final PF)
    (hStrict : StrictAugMemLpHalf PF) :
    ∃ β₁ : ℝ, max βmin 4 ≤ β₁ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        (∀ s ∈ Icc s₀ S, β₁ ≤ y.β s) →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let e := ys.speedE ν ρ
          let μ := ys.mu ν
          let ε := ys.eps ν ρ
          let Ss := PF.five (y.β s) hβ
          let hs := derivWithin y.h (Icc s₀ S) s
          let ks := derivWithin y.k (Icc s₀ S) s
          let dsigmaU := sigmaDotFn PF (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T)
          let Vu := ys.cutVu ν ρ χ F
          let Vv := ys.cutVv ν ρ χ T
          HasDerivAt (fun t => (y.state t).b)
            (ks +
              Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
              Ss.sigmaFn (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s)
                (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s) +
              e * dsigmaU) s ∧
          hs * (ys.A + Ss.sigmaFn (dilOp Vu) (dilOp Vv) - 2 * ys.b * (1 - Ss.deltaG)) =
            ks +
              Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
              2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv) +
              Ss.sigmaFn
                (fun x => nonlinExpOnlyU ν (y.β s) Vu Vv x +
                  χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
                  e * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
                  μ * Vu x + y.cutResU' ν ρ χ F T (Icc s₀ S) s x)
                (fun x => nonlinExpOnlyV ν (y.β s) Vu Vv x +
                  χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
                  ε * ys.yh ν x - e * refSdotV ν (y.β s) x +
                  y.cutResV' ν ρ χ F T (Icc s₀ S) s x) +
              ys.b * e * Ss.sigmaFn (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) -
              ys.b * ε * (1 - Ss.deltaG) + e * dsigmaU := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βm, hβm_ge, hm⟩ := hC1
  obtain ⟨Ncr, βcr, hβcr_ge, hcr_all⟩ := hcr
  obtain ⟨βhalf, _, hhalf⟩ := hStrict
  obtain ⟨Ncol, βcol, hβcol_ge, hcol_all⟩ := hcols
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βc, _, hc⟩ := profile_continuousOn_eventually PF.hν1 PF.hν2
  set β₁ : ℝ := max (max (max (max βm βhalf) βcr) (max βcol βF)) (max (max βAs βc) (max βmin 10))
  have hβ₁_ge : max βmin 4 ≤ β₁ :=
    max_le (le_trans (le_max_left βmin 10) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_max_right βmin 10) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨β₁, hβ₁_ge, fun F₀ T₀ F T τmax y s₀ S hctx hβ₁ hH3 s hs hβ => ?_⟩
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβs_ge : β₁ ≤ y.β s := hβ₁ s hs_cc
  have hβm_all : ∀ t ∈ Icc s₀ S, βm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) (hβ₁ t ht)
  have hβhalf_s : βhalf ≤ y.β s :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβs_ge
  have hβcr_s : βcr ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs_ge
  have hβcol_s : βcol ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_ge
  have hβF_s : βF ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_ge
  have hβAs_s : βAs ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_ge
  have hβc_s : βc ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_ge
  set ys := y.state s
  set β := y.β s
  set a := ys.a ν
  set e := ys.speedE ν ρ
  set μ := ys.mu ν
  set ε := ys.eps ν ρ
  set Ss := PF.five β hβ
  set hs_v := derivWithin y.h (Icc s₀ S) s
  set ks_v := derivWithin y.k (Icc s₀ S) s
  set Uu := ys.augUu ν ρ χ F
  set Uv := ys.augUv ν ρ χ T
  set Vu := ys.cutVu ν ρ χ F
  set Vv := ys.cutVv ν ρ χ T
  set gu := y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s
  set gv := y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s
  have ha_pos : 0 < a := by show 0 < refA ν β; linarith only [(hF β hβF_s ν hν).1]
  -- Extract `Need.mode_classical_C1` at `s`
  have hm_s := (hm β hβ (hβm_all s hs_cc)).2.2 hρ C.hR_pos hχ hctx hβm_all hs rfl
  obtain ⟨hUu_mem, hUv_mem, hgu_mem, hgv_mem, hq_deriv, _⟩ := hm_s
  -- Extract `Need.central_row_bounds` at `β`
  obtain ⟨hcr_m, _, hFaDot_bd, hFaDotU_mem, hFaDotV_mem⟩ := hcr_all β hβ hβcr_s
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hcw_d := (hcr_m .weak hw_mem).2.2.2.1
  have hca_d := (hcr_m .amp ha_mem).2.2.2.1
  obtain ⟨hUu_half, hUv_half⟩ := hhalf β hβ hβhalf_s C.hR_pos hχ hctx hs_cc rfl
  have hpw_d := (hcr_m .weak hw_mem).2.2.2.2.1 Uu Uv ⟨a / 2, half_pos ha_pos, half_lt_self ha_pos, hUu_half, hUv_half⟩
  have hpa_d := (hcr_m .amp ha_mem).2.2.2.2.1 Uu Uv ⟨a / 2, half_pos ha_pos, half_lt_self ha_pos, hUu_half, hUv_half⟩
  -- Derivative of `y.β` and `y.k` at `s`
  have hdβ : HasDerivAt y.β (β * e) s := (hctx.deriv_β s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hdk_w : HasDerivWithinAt y.k (ys.phik PF ρ χ F T hβ) (Icc s₀ S) s := hH3.2.2.1 s hs_cc hβ
  have hks_eq : ks_v = ys.phik PF ρ χ F T hβ := hdk_w.derivWithin (hctx.uniqueDiffOn s hs_cc)
  have hdk : HasDerivAt y.k ks_v s := hks_eq ▸ hdk_w.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  -- Expand `sigmaDotFn PF β Uu Uv` via product rule on `c_w * p_w + c_a * p_a`
  let cwFn : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (PF.five β' h).pinCoeff .weak else 0
  let caFn : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (PF.five β' h).pinCoeff .amp else 0
  let pwFn : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn .weak Uu Uv else 0
  let paFn : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn .amp Uu Uv else 0
  have hσ_eq_fn : (fun β' => if h : βmin ≤ β' then (PF.five β' h).sigmaFn Uu Uv else 0) =
      fun β' => cwFn β' * pwFn β' + caFn β' * paFn β' := by
    funext β'; dsimp only [cwFn, caFn, pwFn, paFn]; split_ifs with h
    · rfl
    · ring
  have hσ_deriv : HasDerivAt (fun β' => if h : βmin ≤ β' then (PF.five β' h).sigmaFn Uu Uv else 0)
      (deriv cwFn β * pwFn β + cwFn β * deriv pwFn β + (deriv caFn β * paFn β + caFn β * deriv paFn β)) β := by
    rw [hσ_eq_fn]
    exact (hcw_d.hasDerivAt.mul hpw_d.hasDerivAt).add (hca_d.hasDerivAt.mul hpa_d.hasDerivAt)
  have hdsigma_eq : sigmaDotFn PF β Uu Uv =
      β * deriv cwFn β * ys.modeQ PF ρ χ F T hβ .weak + Ss.pinCoeff .weak * psiDotFn PF β .weak Uu Uv +
      β * deriv caFn β * ys.modeQ PF ρ χ F T hβ .amp + Ss.pinCoeff .amp * psiDotFn PF β .amp Uu Uv := by
    unfold sigmaDotFn psiDotFn refDot
    rw [hσ_deriv.deriv]
    have hcw_at : cwFn β = Ss.pinCoeff .weak := by dsimp only [cwFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hca_at : caFn β = Ss.pinCoeff .amp := by dsimp only [caFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hpw_at : pwFn β = ys.modeQ PF ρ χ F T hβ .weak := by dsimp only [pwFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hpa_at : paFn β = ys.modeQ PF ρ χ F T hβ .amp := by dsimp only [paFn]; simp only [hβ, ↓reduceDIte]; rfl
    rw [hcw_at, hca_at, hpw_at, hpa_at]; ring
  -- **(1a) Proof of `(fimiv7:bs)`**
  let qwFn : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0
  let qaFn : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0
  have hqw_d : HasDerivAt qwFn
      ((Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak + Ss.psiFn .weak gu gv + e * psiDotFn PF β .weak Uu Uv) s :=
    hq_deriv .weak hw_mem
  have hqa_d : HasDerivAt qaFn
      ((Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp + Ss.psiFn .amp gu gv + e * psiDotFn PF β .amp Uu Uv) s :=
    hq_deriv .amp ha_mem
  have hcw_t : HasDerivAt (fun t => cwFn (y.β t)) (deriv cwFn β * (β * e)) s :=
    hcw_d.hasDerivAt.comp s hdβ
  have hca_t : HasDerivAt (fun t => caFn (y.β t)) (deriv caFn β * (β * e)) s :=
    hca_d.hasDerivAt.comp s hdβ
  have hprod_sum : HasDerivAt (fun t => y.k t + (cwFn (y.β t) * qwFn t + caFn (y.β t) * qaFn t))
      (ks_v +
        Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
        Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
        Ss.sigmaFn gu gv + e * sigmaDotFn PF β Uu Uv) s := by
    have h1 := hdk.add ((hcw_t.mul hqw_d).add (hca_t.mul hqa_d))
    refine h1.congr_deriv ?_
    have hcw_at : cwFn β = Ss.pinCoeff .weak := by dsimp only [cwFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hca_at : caFn β = Ss.pinCoeff .amp := by dsimp only [caFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hqw_at : qwFn s = ys.modeQ PF ρ χ F T hβ .weak := by dsimp only [qwFn]; split_ifs; rfl
    have hqa_at : qaFn s = ys.modeQ PF ρ χ F T hβ .amp := by dsimp only [qaFn]; split_ifs; rfl
    rw [hcw_at, hca_at, hqw_at, hqa_at, hdsigma_eq]
    unfold FiveModeData.sigmaFn; ring
  have hb_ev : (fun t => (y.state t).b) =ᶠ[𝓝 s]
      fun t => y.k t + (cwFn (y.β t) * qwFn t + caFn (y.β t) * qaFn t) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    have hβt := hH3.1 t ht
    have hg0 := hH3.2.1 t ht hβt
    unfold ChartState.gaugeG FiveModeData.sigmaFn at hg0
    dsimp only [cwFn, caFn, qwFn, qaFn]
    simp only [hβt, ↓reduceDIte]
    change (y.state t).b = (y.state t).k +
      ((PF.five (y.state t).β hβt).pinCoeff .weak * (y.state t).modeQ PF ρ χ F T hβt .weak +
       (PF.five (y.state t).β hβt).pinCoeff .amp * (y.state t).modeQ PF ρ χ F T hβt .amp)
    unfold ChartState.modeQ; linarith only [hg0]
  have hdb_bs : HasDerivAt (fun t => (y.state t).b)
      (ks_v +
        Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
        Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
        Ss.sigmaFn gu gv + e * sigmaDotFn PF β Uu Uv) s :=
    hprod_sum.congr_of_eventuallyEq hb_ev
  refine ⟨hdb_bs, ?_⟩
  -- **(1b) Proof of `(fimiv7:hs)` via `HasDerivAt.unique` + `sigmaFn` linearity**
  have hdh : HasDerivAt y.h hs_v s := (hctx.hasDerivWithinAt_h hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hdb_A : HasDerivAt (fun t => (y.state t).b) (ys.A * hs_v) s := by
    have heq : (fun t => (y.state t).b) = fun t => (Real.exp (2 * y.h t) - 1) / 2 := rfl
    rw [heq]
    have h1 := (((hdh.const_mul 2).exp).sub_const 1).div_const 2
    refine h1.congr_deriv ?_; dsimp only [ys, ChartTraj.state]; unfold ChartState.A; ring
  have hAhs_eq : ys.A * hs_v =
      ks_v +
        Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
        Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
        Ss.sigmaFn gu gv + e * sigmaDotFn PF β Uu Uv :=
    hdb_A.unique hdb_bs
  -- Establish `MemLp` of the 4 additive pieces of `(gu, gv)`
  have hF_c2 : ContDiff ℝ 2 (F (y.τ s)) := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
  have hT_c2 : ContDiff ℝ 2 (T (y.τ s)) := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
  have hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
    ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.1
  have hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν β) (Ici 0) :=
    ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.2
  have hZu_c1 : ContDiffOn ℝ 1 (ys.rawZu ν ρ F) (Ici 0) := by
    have hf1 : ContDiffOn ℝ 1 (profF ν β) (Ici 0) :=
      (hprofF_c.of_le (by simp)).congr fun x hx => Dyn.V.profF_eq_pc1 hx
    have hF1 : ContDiffOn ℝ 1 (fun x => ys.q * ν * F (y.τ s) (ys.lam ρ * x)) (Ici 0) :=
      (contDiff_const.mul ((hF_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id))).contDiffOn
    exact hF1.sub hf1
  have hZv_c1 : ContDiffOn ℝ 1 (ys.rawZv ν ρ T) (Ici 0) := by
    have hw1 : ContDiffOn ℝ 1 (profW ν β) (Ici 0) :=
      (hprofW_c.of_le (by simp)).congr fun x hx => Dyn.V.profW_eq_pc1 hx
    have hT1 : ContDiffOn ℝ 1 (fun x => ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ)) (Ici 0) :=
      (contDiff_const.mul (((hT_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).contDiffOn
    exact (hT1.sub hw1).add contDiffOn_const
  have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
  set Xi := ys.Xi ρ C.R
  have hXi_pos : 0 < Xi := div_pos C.hR_pos hlam_pos
  have hdilV_mem : ∀ (Z : ℝ → ℝ), ContDiffOn ℝ 1 Z (Ici 0) →
      MemLp (fun x => (dilOp (fun yx => χ (ys.lam ρ * yx) * Z yx) x : ℂ)) 2 (ouMeasure a) := by
    intro Z hZ
    have hχZ_c1 : ContDiffOn ℝ 1 (fun x => χ (ys.lam ρ * x) * Z x) (Ici 0) :=
      (((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn).mul hZ
    have hd_Ici : ContinuousOn (derivWithin (fun yx => χ (ys.lam ρ * yx) * Z yx) (Ici 0)) (Ici 0) :=
      ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hχZ_c1).2
    have hdw_eq : ∀ x > 0, deriv (fun yx => χ (ys.lam ρ * yx) * Z yx) x =
        derivWithin (fun yx => χ (ys.lam ρ * yx) * Z yx) (Ici 0) x := fun x hx =>
      (derivWithin_of_mem_nhds (Ici_mem_nhds hx)).symm
    have hd_cont : ContinuousOn (fun x => dilOp (fun yx => χ (ys.lam ρ * yx) * Z yx) x) (Ioi 0) :=
      (continuousOn_id.mul ((hd_Ici.mono Ioi_subset_Ici_self).congr fun x hx => hdw_eq x hx)).neg
    have hzero_far : ∀ x > 2 * Xi, dilOp (fun yx => χ (ys.lam ρ * yx) * Z yx) x = 0 := fun x hx => by
      have hXi_mul : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
      have hev : (fun yx => χ (ys.lam ρ * yx) * Z yx) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hx] with yx hyx
        have hyx_gt : 2 * Xi < yx := mem_Ioi.mp hyx
        have h2R : 2 * C.R ≤ |ys.lam ρ * yx| := by
          rw [abs_of_pos (mul_pos hlam_pos (by linarith only [hXi_pos, hyx_gt]))]
          have h1 := mul_le_mul_of_nonneg_left hyx_gt.le hlam_pos.le
          nlinarith only [h1, hXi_mul]
        rw [hχ.2.2.2.2 _ h2R, zero_mul]
      unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
    obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_id.mul hd_Ici).neg.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
    refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Md) ha_pos hd_cont fun x hx => ?_
    by_cases hle : x ≤ 2 * Xi
    · have h1 := hMd x ⟨hx.le, hle⟩
      rw [Real.norm_eq_abs] at h1
      have heq : dilOp (fun yx => χ (ys.lam ρ * yx) * Z yx) x =
          -(x * derivWithin (fun yx => χ (ys.lam ρ * yx) * Z yx) (Ici 0) x) := by
        unfold dilOp; rw [hdw_eq x hx]
      rw [heq]; exact h1.trans (le_max_right 0 Md)
    · rw [hzero_far x (lt_of_not_ge hle), abs_zero]; exact le_max_left 0 Md
  have hdVu_mem : MemLp (fun x => (dilOp Vu x : ℂ)) 2 (ouMeasure a) := hdilV_mem _ hZu_c1
  have hdVv_mem : MemLp (fun x => (dilOp Vv x : ℂ)) 2 (ouMeasure a) := hdilV_mem _ hZv_c1
  have hFa_col := (hcol_all β hβ hβcol_s).2.1
  have hP_pos : 0 < refP ν β := by linarith only [(hF β hβF_s ν hν).2.2.2.1]
  have ha_eq : a = refA ν β := rfl
  have hFaU_mem : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Ncol.eval a * refP ν β) ha_pos 1
      ((hc β hβc_s).2.2.1.mono Ioi_subset_Ici_self) fun x hx => by
        have := hFa_col x hx.le; rw [ha_eq, pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
  have hFaV_mem : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Ncol.eval a * refP ν β) ha_pos 1
      ((hc β hβc_s).2.2.2.mono Ioi_subset_Ici_self) fun x hx => by
        have := hFa_col x hx.le; rw [ha_eq, pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
  -- Define the middle `(restU, restV)` matching `(fimiv7:hs)` verbatim and deduce `MemLp` by subtraction!
  set c_v := y.cVelOn ν (Icc s₀ S) s
  let restU : ℝ → ℝ := fun x =>
    nonlinExpOnlyU ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
      e * (refF0U ν β x - refSdotU ν β x) - μ * Vu x + y.cutResU' ν ρ χ F T (Icc s₀ S) s x
  let restV : ℝ → ℝ := fun x =>
    nonlinExpOnlyV ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
      ε * ys.yh ν x - e * refSdotV ν β x + y.cutResV' ν ρ χ F T (Icc s₀ S) s x
  have hgu_split : gu = fun x =>
      ((c_v * dilOp Vu x + restU x) + (ys.b * e) * refFaDotU ν β x) + (ys.b * (2 * hs_v - ε)) * refFaU ν β x := by
    funext x; dsimp only [gu, restU, c_v, hs_v, e, μ, Vu, Vv, ys, β]; unfold ChartTraj.sourceGU_u'; ring
  have hgv_split : gv = fun x =>
      ((c_v * dilOp Vv x + restV x) + (ys.b * e) * refFaDotV ν β x) + (ys.b * (2 * hs_v - ε)) * refFaV ν β x := by
    funext x; dsimp only [gv, restV, c_v, hs_v, e, ε, Vu, Vv, ys, β]; unfold ChartTraj.sourceGU_v'; ring
  have hcmul_mem : ∀ (k : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((k * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun k f hf => by
    have heq : (fun x => ((k * f x : ℝ) : ℂ)) = fun x => (k : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.const_mul (k : ℂ)
  have hadd_mem : ∀ (f g : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f g hf hg => by
    have heq : (fun x => ((f x + g x : ℝ) : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.add hg
  have hrestU_mem : MemLp (fun x => (restU x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (restU x : ℂ)) = fun x =>
        (((gu x : ℂ) - ((c_v : ℂ) * (dilOp Vu x : ℂ))) - ((ys.b * e : ℝ) : ℂ) * (refFaDotU ν β x : ℂ)) -
        ((ys.b * (2 * hs_v - ε) : ℝ) : ℂ) * (refFaU ν β x : ℂ) := by
      funext x; rw [congrFun hgu_split x]; push_cast; ring
    rw [heq]
    exact ((hgu_mem.sub (hdVu_mem.const_mul _)).sub (hFaDotU_mem.const_mul _)).sub (hFaU_mem.const_mul _)
  have hrestV_mem : MemLp (fun x => (restV x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (restV x : ℂ)) = fun x =>
        (((gv x : ℂ) - ((c_v : ℂ) * (dilOp Vv x : ℂ))) - ((ys.b * e : ℝ) : ℂ) * (refFaDotV ν β x : ℂ)) -
        ((ys.b * (2 * hs_v - ε) : ℝ) : ℂ) * (refFaV ν β x : ℂ) := by
      funext x; rw [congrFun hgv_split x]; push_cast; ring
    rw [heq]
    exact ((hgv_mem.sub (hdVv_mem.const_mul _)).sub (hFaDotV_mem.const_mul _)).sub (hFaV_mem.const_mul _)
  have hσ_gu_gv : Ss.sigmaFn gu gv =
      c_v * Ss.sigmaFn (dilOp Vu) (dilOp Vv) + Ss.sigmaFn restU restV +
      ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β) +
      ys.b * (2 * hs_v - ε) * (1 - Ss.deltaG) := by
    rw [hgu_split, hgv_split,
      sigmaFn_add_of_memLp Ss
        (hadd_mem _ _ (hadd_mem _ _ (hcmul_mem _ _ hdVu_mem) hrestU_mem) (hcmul_mem _ _ hFaDotU_mem))
        (hadd_mem _ _ (hadd_mem _ _ (hcmul_mem _ _ hdVv_mem) hrestV_mem) (hcmul_mem _ _ hFaDotV_mem))
        (hcmul_mem _ _ hFaU_mem) (hcmul_mem _ _ hFaV_mem),
      sigmaFn_add_of_memLp Ss
        (hadd_mem _ _ (hcmul_mem _ _ hdVu_mem) hrestU_mem)
        (hadd_mem _ _ (hcmul_mem _ _ hdVv_mem) hrestV_mem)
        (hcmul_mem _ _ hFaDotU_mem) (hcmul_mem _ _ hFaDotV_mem),
      sigmaFn_add_of_memLp Ss (hcmul_mem _ _ hdVu_mem) (hcmul_mem _ _ hdVv_mem) hrestU_mem hrestV_mem,
      sigmaFn_smul_of_memLp Ss c_v hdVu_mem hdVv_mem,
      sigmaFn_smul_of_memLp Ss (ys.b * e) hFaDotU_mem hFaDotV_mem,
      sigmaFn_smul_of_memLp Ss (ys.b * (2 * hs_v - ε)) hFaU_mem hFaV_mem]
    have hdG : Ss.sigmaFn (refFaU ν β) (refFaV ν β) = 1 - Ss.deltaG := by
      unfold FiveModeData.deltaG; ring
    rw [hdG]
  have hc_def : c_v = 2 * a * ys.b - hs_v := rfl
  rw [hσ_gu_gv, hc_def] at hAhs_eq
  linarith only [hAhs_eq]


end ThermoBlowup.Dyn.Final.A
