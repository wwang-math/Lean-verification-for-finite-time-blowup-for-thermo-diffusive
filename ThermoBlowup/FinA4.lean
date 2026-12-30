/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 4): Repaired Prepared-Row Master Engine (`prepared_row_with_proj_bound_final`)

Namespace: `ThermoBlowup.Dyn.Final.A`

Adapts `DynVIIA9.prepared_row_with_proj_bound` to consume:
- `trajsourcev6_theorem_final_statement` (SEAMS S4, with `IsPrepFinite` on both `G` and `Q_t G`),
- `M.central_row_bounds_static PF` (SEAMS S12: only `‖S.psi i‖ ≤ N.eval a` is used),
- literal `Need.centralspacev4_Fa_rows PF C` and `Need.interior_parts34 PF C`.
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.FinM8
import ThermoBlowup.DynVIIA9

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-- Polynomial envelope of degree `m ≤ J` implies `IsPrepFinite`. -/
lemma isPrepFinite_of_poly' {P J K M : ℝ} {m : ℕ} {u v : ℝ → ℝ}
    (hmJ : (m : ℝ) ≤ J) (hcut : 0 ≤ cutPoint K P) (hM : 0 ≤ M)
    (hbd : ∀ x ≥ 0, |u x| + |v x| ≤ M * (1 + x) ^ m) :
    IsPrepFinite P J K u v := by
  refine ⟨⟨M * (1 + 3) ^ m, fun x hx => ?_⟩, ⟨M, fun x hx => ?_⟩⟩
  · have hx0 : 0 ≤ x := hx.1
    have hpow : (1 + x) ^ m ≤ (1 + 3) ^ m :=
      pow_le_pow_left₀ (by linarith only [hx0]) (by linarith only [hx.2]) m
    exact (hbd x hx0).trans (mul_le_mul_of_nonneg_left hpow hM)
  · have hx0 : 0 ≤ x := hcut.trans hx
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x_pos : 0 < 1 + x := by linarith only [hx0]
    have hu : |u x| ≤ M * (1 + x) ^ (m : ℝ) := by
      have h1 := (le_add_of_nonneg_right (abs_nonneg (v x))).trans (hbd x hx0)
      rwa [Real.rpow_natCast]
    have hpow_le : (1 + x) ^ (m : ℝ) * (1 + x) ^ (-J) ≤ 1 := by
      rw [← Real.rpow_add h1x_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [hmJ])
    calc (1 + x) ^ (-J) * |u x|
        ≤ (1 + x) ^ (-J) * (M * (1 + x) ^ (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg h1x_pos.le _)
      _ = M * ((1 + x) ^ (m : ℝ) * (1 + x) ^ (-J)) := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hpow_le hM
      _ = M := mul_one M

/-- Pointwise sum preserves `IsPrepFinite`. -/
lemma isPrepFinite_add {P J K : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hcut : 0 ≤ cutPoint K P)
    (h1 : IsPrepFinite P J K u₁ v₁) (h2 : IsPrepFinite P J K u₂ v₂) :
    IsPrepFinite P J K (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) := by
  obtain ⟨⟨M₁, hM₁⟩, ⟨N₁, hN₁⟩⟩ := h1
  obtain ⟨⟨M₂, hM₂⟩, ⟨N₂, hN₂⟩⟩ := h2
  refine ⟨⟨M₁ + M₂, fun x hx => ?_⟩, ⟨N₁ + N₂, fun x hx => ?_⟩⟩
  · have htri := add_le_add (abs_add_le (u₁ x) (u₂ x)) (abs_add_le (v₁ x) (v₂ x))
    linarith only [htri, hM₁ x hx, hM₂ x hx]
  · have hx0 : 0 ≤ x := hcut.trans hx
    have h1x : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg (by linarith only [hx0]) _
    have htri := mul_le_mul_of_nonneg_left (abs_add_le (u₁ x) (u₂ x)) h1x
    linarith only [htri, hN₁ x hx, hN₂ x hx]

/-- Scalar multiple preserves `IsPrepFinite`. -/
lemma isPrepFinite_smul {P J K : ℝ} (c : ℝ) {u v : ℝ → ℝ}
    (hcut : 0 ≤ cutPoint K P) (h : IsPrepFinite P J K u v) :
    IsPrepFinite P J K (fun x => c * u x) (fun x => c * v x) := by
  obtain ⟨⟨M₁, hM₁⟩, ⟨N₁, hN₁⟩⟩ := h
  refine ⟨⟨|c| * M₁, fun x hx => ?_⟩, ⟨|c| * N₁, fun x hx => ?_⟩⟩
  · rw [abs_mul, abs_mul, ← mul_add]; exact mul_le_mul_of_nonneg_left (hM₁ x hx) (abs_nonneg c)
  · have hx0 : 0 ≤ x := hcut.trans hx
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hN₁ x hx) (abs_nonneg c)
    linarith only [h1]

theorem prepared_row_with_proj_bound_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData)
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hCR : M.central_row_bounds_static PF)
    (hFaR : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (M₀ Ng N : PosPoly) (c Mexp J' : ℝ) (m : ℕ) (_hMexp : 0 ≤ Mexp) (hJ' : 0 < J') :
    ∃ (Nout : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
        ChartPathCtx ν ρ y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        Measurable (Function.uncurry Gu) →
        Measurable (Function.uncurry Gv) →
        (∀ t ∈ Icc s₀ S,
          let at' := refA ν (y.β t)
          let Pt := refP ν (y.β t)
          IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
          prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Real.exp (c * at') ∧
          ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
            N.eval at' * Real.exp (c * at') * Pt ^ Mexp * (1 + x) ^ m) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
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
          let farSet := Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}
          -- Raw row bounds
          (IntegrableOn fRaw (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fRaw t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fRaw t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fRaw t)) ≤ Nout.eval as * Real.exp (c * as) / Ps ∧
            (∫ t in Icc s₀ S, ‖(fRaw t).1‖) ≤ Nout.eval as * Real.exp (c * as) ∧
            (∫ t in farSet, Ss.augYNorm C.M (fRaw t) + ‖(fRaw t).1‖) ≤
              Nout.eval as * Real.exp (c * as) / Ps ^ J') ∧
          -- `Q_t`-projected row bounds
          (IntegrableOn fProj (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fProj t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fProj t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fProj t)) ≤ Nout.eval as * Real.exp (c * as) / Ps ∧
            (∫ t in Icc s₀ S, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) ∧
            (∫ t in farSet, Ss.augYNorm C.M (fProj t) + ‖(fProj t).1‖) ≤
              Nout.eval as * Real.exp (c * as) / Ps ^ J') := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Ncr, βcr, hβcr_min, hcr⟩ := hCR
  obtain ⟨Nfa, βfa, hβfa_min, hfa_bds, _⟩ := hFaR
  obtain ⟨N34, σimp, β34, Nimp, _, hβ34_min, _, _, _, h34_m, _, h34_meas⟩ := hP34
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  -- Combined prepared polynomial for `Q_t G`: `N_Q = 2 * N + 8 * Ncr * (Nfa + N34 + 1) * N`
  set N_Q : PosPoly := ((PosPoly.const 2 two_pos).mul N).add
    ((PosPoly.const 8 (by norm_num)).mul ((Ncr.mul (Nfa.add (N34.add (PosPoly.const 1 one_pos)))).mul N))
  set M_Q : ℝ := max Mexp 1
  set m_Q : ℕ := max m 2
  have hMQ_nn : 0 ≤ M_Q := le_max_of_le_right zero_le_one
  -- Apply `trajsourcev6_theorem_gen_statement` to `(N_Q, M_Q, m_Q)` (which dominates BOTH `G` and `Q_t G`!)
  obtain ⟨σ, βth, hσ_pos, hβth_min, hth_q⟩ := hThm hρ ((Ng.deg : ℝ) + 4) Cv |c| M_Q m_Q N_Q
    (by positivity) hCv_pos (abs_nonneg c) hMQ_nn
  obtain ⟨Nq, NqJ, hth_spec⟩ := hth_q 0 J' hJ'
  obtain ⟨βJ, _, hJ_rat⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng hσ_pos
  set Nout : PosPoly := Nq.add NqJ
  set βstar : ℝ := max (max (max βcr βfa) (max β34 βsp)) (max (max βth βJ) (max βF (max βC 16)))
  have hβstar_min : βmin ≤ βstar :=
    hβcr_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Nout, βstar, hβstar_min, fun y s₀ S Gu Gv hctx hβ₀ hH1 hGu_m hGv_m hG_bds s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hpath := hsp c y s₀ S hctx
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1
  have hrat := hJ_rat y s₀ S hctx
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀))) hH1 s hs
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Js := y.factorJ ν ρ s₀ s
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has_pos : 0 < as := by linarith only [hFs.1]
  have hPs_pos : 0 < Ps := by linarith only [hFs.2.2.2.1]
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx (fun β hβ' => ?_) (fun t ht =>
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))))
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hrJ_aesm : AEStronglyMeasurable (fun t => ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ)) (volume.restrict (Icc s₀ S)) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne')).aestronglyMeasurable
      measurableSet_Icc
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  -- Reusable sub-lemma: given ANY jointly measurable `(Hu, Hv)` obeying `(N_Q, M_Q, m_Q)`, conclude all 6 bounds!
  have hrun : ∀ (Hu Hv : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry Hu) → Measurable (Function.uncurry Hv) →
      (∀ t ∈ Icc s₀ S,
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
      IntegrableOn f (Icc s₀ S) ∧
      IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
      IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
      (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤ Nout.eval as * Real.exp (c * as) / Ps ∧
      (∫ t in Icc s₀ S, ‖(f t).1‖) ≤ Nout.eval as * Real.exp (c * as) ∧
      (∫ t in Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}, Ss.augYNorm C.M (f t) + ‖(f t).1‖) ≤
        Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
    intro Hu Hv hHum hHvm hHbds
    have hth := (hth_spec s₀ S y.β (fun a => Real.exp (c * a))
      (fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
      hpath).1 Hu Hv hHum hHvm hHbds (Icc s₀ S) measurableSet_Icc Subset.rfl s hs hβs
    obtain ⟨hintY_th, hintX_th, hbdY_th, hbdX_th, hbdFar_th⟩ := hth
    simp only [pow_zero, one_mul, div_one, mul_one] at hintY_th hintX_th hbdY_th hbdX_th hbdFar_th
    -- Uniform envelope on `Icc s₀ S` for `AEStronglyMeasurable` of `src`
    have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
      obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
        hC (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      exact da.continuousAt.comp_continuousWithinAt (chartPathCtx_continuousOn_β hctx t ht)
    have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
      obtain ⟨P', hPd, _⟩ := (hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν).2.2.2.2.2.2.2.2.2.2
      exact hPd.continuousAt.comp_continuousWithinAt (chartPathCtx_continuousOn_β hctx t ht)
    have hcont_env : ContinuousOn (fun t => N_Q.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t)) *
        (refP ν (y.β t)) ^ M_Q) (Icc s₀ S) :=
      ((N_Q.continuous_eval.comp_continuousOn hca).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hca))).mul
        (hcP.rpow_const fun t ht => Or.inl (by
          have := (hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν).2.2.2.1
          linarith))
    obtain ⟨M_unif, hM_unif⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_env
    have hsrc_m : AEStronglyMeasurable (fun t =>
        ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))) : H2Space as))
        (volume.restrict (Icc s₀ S)) :=
      aestronglyMeasurable_toLpOU_pair_of_joint has_pos m_Q hHum hHvm fun t ht x hx => by
        refine (hHbds t ht).2.2 x hx |>.trans ?_
        have h1 := hM_unif t ht
        rw [Real.norm_eq_abs] at h1
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (by positivity)
    have hsk_m : AEStronglyMeasurable (fun t =>
        Ss.splitKernel (s - t) ((R10.toLpOU as (fun x => (Hu t x : ℂ)),
          R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) (volume.restrict (Icc s₀ S)) :=
      aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc (hsrc_m.prodMk aestronglyMeasurable_const)
    have hf_m : AEStronglyMeasurable (fun t =>
        ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0))
        (volume.restrict (Icc s₀ S)) :=
      hrJ_aesm.smul hsk_m
    have hf_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
        R10.pairFormDomain Ds.ha ((((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1) := by
      filter_upwards [hne_ae] with t hne
      exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
    have hf_Y_m : AEStronglyMeasurable (fun t => Ss.augYNorm C.M
        (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)))
        (volume.restrict (Icc s₀ S)) :=
      aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
        (by linarith only [hFs.2.2.2.1]) (by linarith only [hFs.2.2.2.1, innerC0_bounds.2]) hf_m hf_dom_ae
    have hf_X_m : AEStronglyMeasurable (fun t => ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖)
        (volume.restrict (Icc s₀ S)) :=
      (continuous_fst.comp_aestronglyMeasurable hf_m).norm
    have hpt_Y : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
        Ss.augYNorm C.M (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) ≤
        Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
      have hd := splitKernel_mem_pairFormDomain Ss hPhi_dom hne
        ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)
      have hsc := augYNorm_smul_le_of Ss C.M ((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) hd
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrat t ht).1] at hsc
      exact hsc.trans (mul_le_mul_of_nonneg_right (hrat t ht).2.1 (augYNorm_nonneg_of Ss C.M _))
    have hpt_X : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
        ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ ≤
        Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrat t ht).1]
      exact mul_le_mul_of_nonneg_right (hrat t ht).2.1 (norm_nonneg _)
    have hY_int : IntegrableOn (fun t => Ss.augYNorm C.M
        (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0))) (Icc s₀ S) :=
      hintY_th.mono' hf_Y_m (hpt_Y.mono fun t ht => by
        rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
    have hX_int : IntegrableOn (fun t => ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) (Icc s₀ S) :=
      hintX_th.mono' hf_X_m (hpt_X.mono fun t ht => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
    have hf_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hf_m hY_int hX_int
    have hNq_le : Nq.eval as ≤ Nout.eval as := by
      dsimp only [Nout]; rw [PosPoly.eval_add]; linarith only [NqJ.eval_nonneg has_pos.le]
    have hNqJ_le : NqJ.eval as ≤ Nout.eval as := by
      dsimp only [Nout]; rw [PosPoly.eval_add]; linarith only [Nq.eval_nonneg has_pos.le]
    have hI_Y : (∫ t in Icc s₀ S, Ss.augYNorm C.M (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0))) ≤
        Nout.eval as * Real.exp (c * as) / Ps :=
      (integral_mono_ae hY_int hintY_th hpt_Y).trans
        (hbdY_th.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNq_le (Real.exp_pos _).le) hPs_pos.le))
    have hI_X : (∫ t in Icc s₀ S, ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        Nout.eval as * Real.exp (c * as) :=
      (integral_mono_ae hX_int hintX_th hpt_X).trans
        (hbdX_th.trans (mul_le_mul_of_nonneg_right hNq_le (Real.exp_pos _).le))
    have hI_far : (∫ t in Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|},
          Ss.augYNorm C.M (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) +
          ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖) ≤
        Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
      set farSet := Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}
      have hsub : farSet ⊆ Icc s₀ S := inter_subset_left
      have hpt_far : ∀ᵐ t ∂(volume.restrict farSet),
          Ss.augYNorm C.M (((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) +
          ‖(((Js / y.factorJ ν ρ s₀ t : ℝ) : ℂ) • Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ ≤
          Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)) +
          Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ))), 0)).1‖ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hpt_Y,
          ae_restrict_of_ae_restrict_of_subset hsub hpt_X] with t h1 h2
        exact add_le_add h1 h2
      exact (integral_mono_ae ((hY_int.add hX_int).mono_set hsub)
        ((hintY_th.add hintX_th).mono_set hsub) hpt_far).trans
        (hbdFar_th.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNqJ_le (Real.exp_pos _).le)
          (Real.rpow_pos_of_pos hPs_pos _).le))
    exact ⟨hf_int, hY_int, hX_int, hI_Y, hI_X, hI_far⟩
  -- 1. Raw row: `(Gu, Gv)` trivially obeys `(N_Q, M_Q, m_Q)`
  have hraw_res := hrun Gu Gv hGu_m hGv_m fun t ht => by
    have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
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
  -- 2. Projected row `Q_t G`: build jointly measurable indicator version agreeing on `Icc s₀ S`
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
      IntegrableOn fProj (Icc s₀ S) ∧
      IntegrableOn (fun t => Ss.augYNorm C.M (fProj t)) (Icc s₀ S) ∧
      IntegrableOn (fun t => ‖(fProj t).1‖) (Icc s₀ S) ∧
      (∫ t in Icc s₀ S, Ss.augYNorm C.M (fProj t)) ≤ Nout.eval as * Real.exp (c * as) / Ps ∧
      (∫ t in Icc s₀ S, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) ∧
      (∫ t in Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}, Ss.augYNorm C.M (fProj t) + ‖(fProj t).1‖) ≤
        Nout.eval as * Real.exp (c * as) / Ps ^ J' := by
    let Hu : ℝ → ℝ → ℝ := fun t x =>
      if t ∈ Icc s₀ S then
        if ht : βmin ≤ y.β t then
          Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
        else 0
      else 0
    let Hv : ℝ → ℝ → ℝ := fun t x =>
      if t ∈ Icc s₀ S then
        if ht : βmin ≤ y.β t then
          Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
        else 0
      else 0
    -- Uniform envelope for `Gu, Gv` on `Icc s₀ S` to invoke `h34_meas`
    have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
      obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
        hC (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))) ν hν
      exact da.continuousAt.comp_continuousWithinAt (chartPathCtx_continuousOn_β hctx t ht)
    have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
      obtain ⟨P', hPd, _⟩ := (hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν).2.2.2.2.2.2.2.2.2.2
      exact hPd.continuousAt.comp_continuousWithinAt (chartPathCtx_continuousOn_β hctx t ht)
    have hcont_G : ContinuousOn (fun t => N.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t)) *
        (refP ν (y.β t)) ^ Mexp) (Icc s₀ S) :=
      ((N.continuous_eval.comp_continuousOn hca).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hca))).mul
        (hcP.rpow_const fun t ht => Or.inl (by
          have := (hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν).2.2.2.1
          linarith))
    obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_G
    have hphi_m : ∀ i ∈ centralModes,
        Measurable (Function.uncurry fun t x =>
          if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0 else 0) ∧
        Measurable (Function.uncurry fun t x =>
          if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0 else 0) := by
      intro i hi
      obtain ⟨hφu_m, hφv_m, _, _, _⟩ := h34_meas.2.2.2.2.2.2.2 i hi
      let β_ext : ℝ → ℝ := (Icc s₀ S).piecewise y.β (fun _ => β34)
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
      · have heq : (Icc s₀ S ×ˢ univ).indicator (fun p : ℝ × ℝ =>
            ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
              if h : βmin ≤ β then (PF.five β h).phiU i x else 0)) (β_ext p.1, p.2)) =
            Function.uncurry fun t x =>
              if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiU i x else 0 else 0 := by
          ext ⟨t, x⟩
          by_cases ht : t ∈ Icc s₀ S
          · have h34t : β34 ≤ y.β t := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))
            have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
            have h34x : (y.β t, x) ∈ Ici β34 ×ˢ (univ : Set ℝ) := ⟨h34t, mem_univ x⟩
            simp only [Set.indicator_of_mem htx, β_ext, Set.piecewise_eq_of_mem _ _ _ ht,
              Set.indicator_of_mem h34x, Function.uncurry, ite_eq_left ht]
          · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
            simp only [Set.indicator_of_notMem htx, Function.uncurry, ite_eq_right ht]
        rw [← heq]
        exact hcomp_u.indicator (measurableSet_Icc.prod MeasurableSet.univ)
      · have heq : (Icc s₀ S ×ˢ univ).indicator (fun p : ℝ × ℝ =>
            ((Ici β34 ×ˢ univ).indicator (Function.uncurry fun β x =>
              if h : βmin ≤ β then (PF.five β h).phiV i x else 0)) (β_ext p.1, p.2)) =
            Function.uncurry fun t x =>
              if t ∈ Icc s₀ S then if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).phiV i x else 0 else 0 := by
          ext ⟨t, x⟩
          by_cases ht : t ∈ Icc s₀ S
          · have h34t : β34 ≤ y.β t := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))
            have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
            have h34x : (y.β t, x) ∈ Ici β34 ×ˢ (univ : Set ℝ) := ⟨h34t, mem_univ x⟩
            simp only [Set.indicator_of_mem htx, β_ext, Set.piecewise_eq_of_mem _ _ _ ht,
              Set.indicator_of_mem h34x, Function.uncurry, ite_eq_left ht]
          · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
            simp only [Set.indicator_of_notMem htx, Function.uncurry, ite_eq_right ht]
        rw [← heq]
        exact hcomp_v.indicator (measurableSet_Icc.prod MeasurableSet.univ)
    have hpsi_m : ∀ i ∈ centralModes,
        Measurable (fun t => if t ∈ Icc s₀ S then
          if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0 else 0) := by
      intro i hi
      have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ S y.β Gu Gv MG m hctx.s₀_lt_s₁
        (chartPathCtx_continuousOn_β hctx) (fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
        hGu_m hGv_m fun t ht x hx => (hG_bds t ht).2.2 x hx |>.trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMG t ht)) (by positivity))).1
      have heq : (Icc s₀ S).indicator (fun t =>
          if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0) =
          fun t => if t ∈ Icc s₀ S then
            if ht : βmin ≤ y.β t then (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) else 0 else 0 := by
        ext t; by_cases ht : t ∈ Icc s₀ S <;> simp [ht, Set.indicator]
      rwa [← heq]
    have hHum : Measurable (Function.uncurry Hu) := by
      have heq : Function.uncurry Hu = fun p : ℝ × ℝ =>
          (Icc s₀ S ×ˢ univ).indicator (Function.uncurry Gu) p -
          ∑ i ∈ centralModes,
            (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (Gu p.1) (Gv p.1) else 0 else 0) *
            (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiU i p.2 else 0 else 0) := by
        ext ⟨t, x⟩
        by_cases ht : t ∈ Icc s₀ S
        · have hβt := hβ_min t ht
          have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
          simp only [Function.uncurry, Hu, ite_eq_left ht, dite_eq_left hβt, Set.indicator_of_mem htx]
        · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
          simp only [Function.uncurry, Hu, ite_eq_right ht, Set.indicator_of_notMem htx, zero_mul,
            Finset.sum_const_zero, sub_zero]
      rw [heq]
      refine (hGu_m.indicator (measurableSet_Icc.prod MeasurableSet.univ)).sub ?_
      exact Finset.measurable_sum centralModes fun i hi =>
        ((hpsi_m i hi).comp measurable_fst).mul (hphi_m i hi).1
    have hHvm : Measurable (Function.uncurry Hv) := by
      have heq : Function.uncurry Hv = fun p : ℝ × ℝ =>
          (Icc s₀ S ×ˢ univ).indicator (Function.uncurry Gv) p -
          ∑ i ∈ centralModes,
            (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).psiFn i (Gu p.1) (Gv p.1) else 0 else 0) *
            (if p.1 ∈ Icc s₀ S then if ht : βmin ≤ y.β p.1 then (PF.five (y.β p.1) ht).phiV i p.2 else 0 else 0) := by
        ext ⟨t, x⟩
        by_cases ht : t ∈ Icc s₀ S
        · have hβt := hβ_min t ht
          have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
          simp only [Function.uncurry, Hv, ite_eq_left ht, dite_eq_left hβt, Set.indicator_of_mem htx]
        · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
          simp only [Function.uncurry, Hv, ite_eq_right ht, Set.indicator_of_notMem htx, zero_mul,
            Finset.sum_const_zero, sub_zero]
      rw [heq]
      refine (hGv_m.indicator (measurableSet_Icc.prod MeasurableSet.univ)).sub ?_
      exact Finset.measurable_sum centralModes fun i hi =>
        ((hpsi_m i hi).comp measurable_fst).mul (hphi_m i hi).2
    -- Prepared & envelope bounds for `(Hu t, Hv t)` at every `t ∈ Icc s₀ S`
    have hHbds : ∀ t ∈ Icc s₀ S,
        let at' := refA ν (y.β t)
        let Pt := refP ν (y.β t)
        IsPrepFinite Pt C.Jsp C.Kin (Hu t) (Hv t) ∧
        prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_Q.eval at' * Real.exp (c * at') ∧
        ∀ x ≥ 0, |Hu t x| + |Hv t x| ≤ N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
      intro t ht
      have hβt := hβ_min t ht
      set at' := refA ν (y.β t)
      set Pt := refP ν (y.β t)
      set Dt := PF.coupled (y.β t) hβt
      set St := PF.five (y.β t) hβt
      have hFt := hF (y.β t) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν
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
      -- Bound `|St.psiFn i (Gu t) (Gv t)| ≤ Ncr(at') * N(at') * exp(c * at') / √Pt`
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
      have h34_t := h34_m (y.β t) hβt ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
      have hHu_eq : Hu t = fun x => Gu t x -
          (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) := by
        funext x; dsimp only [Hu, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
      have hHv_eq : Hv t = fun x => Gv t x -
          (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x + St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) := by
        funext x; dsimp only [Hv, St]; rw [ite_eq_left ht, dite_eq_left hβt]; simp [centralModes]
      have hNQ_eval : N_Q.eval at' = 2 * N.eval at' + 8 * (Ncr.eval at' * (Nfa.eval at' + N34.eval at' + 1) * N.eval at') := by
        dsimp only [N_Q]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
      -- Bound `prepFnNorm` via subadditivity & scaling of `prepNorm`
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
        have hNcr_nn := Ncr.eval_nonneg hat0.le
        have hN_nn := N.eval_nonneg hat0.le
        calc prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => sc * (St.phiU i x / √Pt))
              (fun x => sc * (St.phiV i x / √Pt))
            ≤ |sc| * prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => St.phiU i x / √Pt) (fun x => St.phiV i x / √Pt) := hsmul
          _ ≤ (Ncr.eval at' * N.eval at' * Real.exp (c * at')) * Nfa.eval at' :=
              mul_le_mul hsc_le (hfa_t i hi).2.2 (prepFnNorm_nonneg hPt0.le hcut_nn _ _) (by positivity)
          _ = Ncr.eval at' * Nfa.eval at' * N.eval at' * Real.exp (c * at') := by ring
      have hmode_pt : ∀ i ∈ centralModes, ∀ x ≥ 0,
          |St.psiFn i (Gu t) (Gv t) * St.phiU i x| + |St.psiFn i (Gu t) (Gv t) * St.phiV i x| ≤
            Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2 := fun i hi x hx => by
        rw [abs_mul, abs_mul, ← mul_add]
        have hNcr_nn := Ncr.eval_nonneg hat0.le
        have hN_nn := N.eval_nonneg hat0.le
        calc |St.psiFn i (Gu t) (Gv t)| * (|St.phiU i x| + |St.phiV i x|)
            ≤ (Ncr.eval at' * N.eval at' * Real.exp (c * at') / √Pt) * (N34.eval at' * √Pt * (1 + x) ^ 2) :=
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
      have hH_add_U : Hu t = fun x => Gu t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
          St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) := by rw [hHu_eq]; funext x; ring
      have hH_add_V : Hv t = fun x => Gv t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
          St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) := by rw [hHv_eq]; funext x; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hH_add_U, hH_add_V]
        exact isPrepFinite_add hcut_nn (hG_bds t ht).1 hfin_sum
      · -- `prepFnNorm at' Pt C.H C.Jsp C.Kin (Hu t) (Hv t) ≤ N_Q.eval at' * Real.exp (c * at')`
        have hsum_memU : MemLp (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have h1 : (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
              St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) : ℝ) : ℂ)) =
              fun x => -((St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x : ℝ) : ℂ) +
                -((St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x : ℝ) : ℂ) := by funext x; push_cast; ring
          rw [h1]; exact (hphi_mem .weak hw_mem).1.neg.add (hphi_mem .amp ha_mem).1.neg
        have hsum_memV : MemLp (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) : ℝ) : ℂ)) 2 (ouMeasure at') := by
          have h1 : (fun x => ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
              St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) : ℝ) : ℂ)) =
              fun x => -((St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x : ℝ) : ℂ) +
                -((St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x : ℝ) : ℂ) := by funext x; push_cast; ring
          rw [h1]; exact (hphi_mem .weak hw_mem).2.neg.add (hphi_mem .amp ha_mem).2.neg
        have hbd_tot : 2 * (prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) +
            prepFnNorm at' Pt C.H C.Jsp C.Kin
              (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
              (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x))) ≤ N_Q.eval at' * Real.exp (c * at') := by
          rw [hNQ_eval]
          have hnn : 0 ≤ Ncr.eval at' * (N34.eval at' + 1) * N.eval at' * Real.exp (c * at') := by
            have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity
          linarith only [(hG_bds t ht).2.1, hprep_sum, hnn]
        rw [hH_add_U, hH_add_V]
        exact (prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
            hGu_mem hGv_mem hsum_memU hsum_memV (hG_bds t ht).1 hfin_sum).trans hbd_tot
      · -- Pointwise envelope `|Hu t x| + |Hv t x| ≤ N_Q.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q`
        intro x hx
        rw [hHu_eq, hHv_eq]
        have htriU := (abs_sub (Gu t x) (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)).trans
          (add_le_add le_rfl (abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x)
            (St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)))
        have htriV := (abs_sub (Gv t x) (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)).trans
          (add_le_add le_rfl (abs_add_le (St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x)
            (St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)))
        have hGpt := (hG_bds t ht).2.2 x hx
        have hmw := hmode_pt .weak hw_mem x hx
        have hma := hmode_pt .amp ha_mem x hx
        have hP_le1 : Pt ^ Mexp ≤ Pt ^ M_Q := Real.rpow_le_rpow_of_exponent_le hPt1 (le_max_left _ _)
        have hP_ge1 : 1 ≤ Pt ^ M_Q := Real.one_le_rpow hPt1 hMQ_nn
        have hx_m : (1 + x) ^ m ≤ (1 + x) ^ m_Q := pow_le_pow_right₀ (by linarith only [hx]) (le_max_left _ _)
        have hx_2 : (1 + x) ^ 2 ≤ (1 + x) ^ m_Q := pow_le_pow_right₀ (by linarith only [hx]) (le_max_right _ _)
        have hG' : |Gu t x| + |Gv t x| ≤ N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
          refine hGpt.trans ?_
          have hN_nn := N.eval_nonneg hat0.le
          have h1 := mul_le_mul_of_nonneg_left hP_le1 (mul_nonneg hN_nn (Real.exp_pos (c * at')).le)
          exact mul_le_mul h1 hx_m (by positivity) (by positivity)
        have hm' : Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * (1 + x) ^ 2 ≤
            Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
          have hNcr_nn := Ncr.eval_nonneg hat0.le
          have hN34_nn := N34.eval_nonneg hat0.le
          have hN_nn := N.eval_nonneg hat0.le
          have h1 : Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') ≤
              Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * Pt ^ M_Q :=
            le_mul_of_one_le_right (by positivity) hP_ge1
          exact mul_le_mul h1 hx_2 (by positivity) (by positivity)
        rw [hNQ_eval]
        have hnn1 : 0 ≤ N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
          have := N.eval_nonneg hat0.le; positivity
        have hnn2 : 0 ≤ Ncr.eval at' * (Nfa.eval at' + 1) * N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
          have := Ncr.eval_nonneg hat0.le; have := Nfa.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity
        have hnn3 : 0 ≤ Ncr.eval at' * N34.eval at' * N.eval at' * Real.exp (c * at') * Pt ^ M_Q * (1 + x) ^ m_Q := by
          have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity
        linarith only [htriU, htriV, hG', hmw, hma, hm', hnn1, hnn2, hnn3]
    have hproj_run := hrun Hu Hv hHum hHvm hHbds
    -- Transfer from `(Hu, Hv)` to `(QGu, QGv)` since they agree identically for `t ∈ Icc s₀ S`!
    let QGu : ℝ → ℝ → ℝ := fun t x =>
      if ht : βmin ≤ y.β t then
        Gu t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiU i x
      else 0
    let QGv : ℝ → ℝ → ℝ := fun t x =>
      if ht : βmin ≤ y.β t then
        Gv t x - ∑ i ∈ centralModes, (PF.five (y.β t) ht).psiFn i (Gu t) (Gv t) * (PF.five (y.β t) ht).phiV i x
      else 0
    let fH : ℝ → AugSpace as := fun t =>
      let rJ := Js / y.factorJ ν ρ s₀ t
      let src : H2Space as :=
        (R10.toLpOU as (fun x => (Hu t x : ℂ)), R10.toLpOU as (fun x => (Hv t x : ℂ)))
      ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
    let fQ : ℝ → AugSpace as := fun t =>
      let rJ := Js / y.factorJ ν ρ s₀ t
      let src : H2Space as :=
        (R10.toLpOU as (fun x => (QGu t x : ℂ)), R10.toLpOU as (fun x => (QGv t x : ℂ)))
      ((rJ : ℝ) : ℂ) • Ss.splitKernel (s - t) (src, 0)
    have hcongr_f : Set.EqOn fH fQ (Icc s₀ S) := fun t ht => by
      have h1 : Hu t = QGu t := by funext x; dsimp only [Hu, QGu]; rw [ite_eq_left ht]
      have h2 : Hv t = QGv t := by funext x; dsimp only [Hv, QGv]; rw [ite_eq_left ht]
      dsimp only [fH, fQ]; rw [h1, h2]
    refine ⟨hproj_run.1.congr_fun hcongr_f measurableSet_Icc,
      hproj_run.2.1.congr_fun (fun t ht => congrArg (Ss.augYNorm C.M) (hcongr_f ht)) measurableSet_Icc,
      hproj_run.2.2.1.congr_fun (fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr_f ht)) measurableSet_Icc,
      ?_, ?_, ?_⟩
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (Ss.augYNorm C.M) (hcongr_f ht)]
      exact hproj_run.2.2.2.1
    · rw [← setIntegral_congr_fun measurableSet_Icc fun t ht => congrArg (fun v : AugSpace as => ‖v.1‖) (hcongr_f ht)]
      exact hproj_run.2.2.2.2.1
    · have hsub : Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|} ⊆ Icc s₀ S := inter_subset_left
      have hfar_m : MeasurableSet (Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}) := by
        have hcont : ContinuousOn (fun t => |refA ν (y.β t) - as|) (Icc s₀ S) := (hca.sub continuousOn_const).abs
        let g : ℝ → ℝ := (Icc s₀ S).piecewise (fun t => |refA ν (y.β t) - as|) (fun _ => 0)
        have hg_m : Measurable g := hcont.measurable_piecewise continuousOn_const measurableSet_Icc
        have heq : Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|} = Icc s₀ S ∩ g ⁻¹' Ioi 1 := by
          ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, g]
          exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩,
            fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
        rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Ioi)
      rw [← setIntegral_congr_fun hfar_m fun t ht =>
        congrArg (fun v : AugSpace as => Ss.augYNorm C.M v + ‖v.1‖) (hcongr_f (hsub ht))]
      exact hproj_run.2.2.2.2.2
  exact ⟨hraw_res, hQ_res⟩

/-- Corollary of `prepared_row_with_proj_bound_final` when `m ≤ 4`: since `4 ≤ C.Jsp`,
`IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t)` is discharged automatically from the pointwise
polynomial envelope `|Gu t x| + |Gv t x| ≤ N(at') * exp(c * at') * Pt^Mexp * (1 + x)^m`. -/
theorem prepared_row_with_proj_bound_final_le4 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData)
    (hThm : trajsourcev6_theorem_final_statement PF ρ C)
    (hCR : M.central_row_bounds_static PF)
    (hFaR : Need.centralspacev4_Fa_rows PF C)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (M₀ Ng N : PosPoly) (c Mexp J' : ℝ) (m : ℕ) (hMexp : 0 ≤ Mexp) (hJ' : 0 < J') (hm4 : m ≤ 4) :
    ∃ (Nout : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
        ChartPathCtx ν ρ y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        Measurable (Function.uncurry Gu) →
        Measurable (Function.uncurry Gv) →
        (∀ t ∈ Icc s₀ S,
          let at' := refA ν (y.β t)
          let Pt := refP ν (y.β t)
          prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Real.exp (c * at') ∧
          ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
            N.eval at' * Real.exp (c * at') * Pt ^ Mexp * (1 + x) ^ m) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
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
          let farSet := Icc s₀ S ∩ {t | 1 < |refA ν (y.β t) - as|}
          (IntegrableOn fRaw (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fRaw t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fRaw t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fRaw t)) ≤ Nout.eval as * Real.exp (c * as) / Ps ∧
            (∫ t in Icc s₀ S, ‖(fRaw t).1‖) ≤ Nout.eval as * Real.exp (c * as) ∧
            (∫ t in farSet, Ss.augYNorm C.M (fRaw t) + ‖(fRaw t).1‖) ≤
              Nout.eval as * Real.exp (c * as) / Ps ^ J') ∧
          (IntegrableOn fProj (Icc s₀ S) ∧
            IntegrableOn (fun t => Ss.augYNorm C.M (fProj t)) (Icc s₀ S) ∧
            IntegrableOn (fun t => ‖(fProj t).1‖) (Icc s₀ S) ∧
            (∫ t in Icc s₀ S, Ss.augYNorm C.M (fProj t)) ≤ Nout.eval as * Real.exp (c * as) / Ps ∧
            (∫ t in Icc s₀ S, ‖(fProj t).1‖) ≤ Nout.eval as * Real.exp (c * as) ∧
            (∫ t in farSet, Ss.augYNorm C.M (fProj t) + ‖(fProj t).1‖) ≤
              Nout.eval as * Real.exp (c * as) / Ps ^ J') := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨Nout, β₁, hβ₁, hpr⟩ := prepared_row_with_proj_bound_final PF C hThm hCR hFaR hP34
    hρ hpν M₀ Ng N c Mexp J' m hMexp hJ'
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  refine ⟨Nout, max β₁ βF, hβ₁.trans (le_max_left _ _),
    fun y s₀ S Gu Gv hctx hβ₀ hH1 hGu_m hGv_m hG_bds s hs hβs => ?_⟩
  refine hpr y s₀ S Gu Gv hctx ((le_max_left _ _).trans hβ₀) hH1 hGu_m hGv_m (fun t ht => ?_) s hs hβs
  have hβtF : βF ≤ y.β t := (le_max_right _ _).trans (hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 ht))
  have hFt := hF (y.β t) hβtF ν hν
  have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
  have hPt8 : 10 ^ 8 ≤ refP ν (y.β t) := hFt.2.2.2.1
  have hPt0 : 0 < refP ν (y.β t) := by linarith only [hPt8]
  have hcut_nn : 0 ≤ cutPoint C.Kin (refP ν (y.β t)) := by
    unfold cutPoint
    have hlogP8 : 8 ≤ Real.log (refP ν (y.β t)) := by
      have h1' : Real.exp 8 ≤ refP ν (y.β t) := by
        have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
        have : Real.exp 1 ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hPt8]
      have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
    have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
    linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hKin1, hlogP8] :
      0 ≤ C.Kin * Real.log (refP ν (y.β t)) - innerC0) hPt0.le]
  have hmJ : (m : ℝ) ≤ C.Jsp := by
    have : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    linarith only [this, C.hJsp]
  have hMnn : 0 ≤ N.eval (refA ν (y.β t)) * Real.exp (c * refA ν (y.β t)) * (refP ν (y.β t)) ^ Mexp :=
    mul_nonneg (mul_nonneg (N.eval_nonneg hat0.le) (Real.exp_pos _).le) (Real.rpow_nonneg hPt0.le _)
  exact ⟨isPrepFinite_of_poly' hmJ hcut_nn hMnn (hG_bds t ht).2, (hG_bds t ht).1, (hG_bds t ht).2⟩

end ThermoBlowup.Dyn.Final.A
