/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 3a2): Heavy Sub-Estimates Factored from `fimiv7_phase_of_final`

Namespace: `ThermoBlowup.Dyn.Final.A`

Extracts three self-contained sub-estimates (`phase_sigma_dilOp_bound`, `phase_sigma_1mχFa_bound`,
`phase_psi_comm_ibp_bound`) from `FinA3b.fimiv7_phase_of_final` so that every module in Track A
compiles strictly below the 5.5 GiB peak RSS budget.
-/
import ThermoBlowup.FinA3a

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

set_option maxHeartbeats 1200000 in
/-- Core dilation estimate `|Ss.sigmaFn (dilOp Vu) (dilOp Vv)|` via `Vu = Wu + q_w χ_w + q_a χ_a`. -/
lemma phase_sigma_dilOp_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hχ : IsPhysCutoff C.R χ)
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s : ℝ}
    (hβ : βmin ≤ y.β s)
    {Ncr Npin Npin0 : PosPoly} {tp : CoarseTubeParams} {Δ : ℝ}
    (ha_pos : 0 < refA ν (y.β s)) (hP_pos : 0 < refP ν (y.β s)) (hΔ_pos : 0 < Δ)
    (hcut_Kin : 0 ≤ cutPoint C.Kin (refP ν (y.β s)))
    (hF_c2 : ContDiff ℝ 2 (F (y.τ s))) (hT_c2 : ContDiff ℝ 2 (T (y.τ s)))
    (hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν (y.β s)) (Ici 0))
    (hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν (y.β s)) (Ici 0))
    (hode : ∀ x ≥ 0,
      HasDerivAt (ProfileC1.refF canonK canonK' ν (y.β s)) (ProfileC1.refF' canonK canonK' ν (y.β s) x) x ∧
      HasDerivAt (ProfileC1.refF' canonK canonK' ν (y.β s))
        ((refA ν (y.β s) * x * ProfileC1.refF' canonK canonK' ν (y.β s) x -
          (refMu ν (y.β s) - Real.exp (ProfileC1.refW canonK canonK' ν (y.β s) x)) * ProfileC1.refF canonK canonK' ν (y.β s) x) / ν) x ∧
      HasDerivAt (ProfileC1.refW canonK canonK' ν (y.β s)) (ProfileC1.refW' canonK canonK' ν (y.β s) x) x ∧
      HasDerivAt (ProfileC1.refW' canonK canonK' ν (y.β s))
        (refA ν (y.β s) * x * ProfileC1.refW' canonK canonK' ν (y.β s) x -
          1 / ν * Real.exp (ProfileC1.refW canonK canonK' ν (y.β s) x) * ProfileC1.refF canonK canonK' ν (y.β s) x + 2 * refA ν (y.β s)) x)
    (hpf_c : ContinuousOn (profF ν (y.β s)) (Ioi 0))
    (hpw_c : ContinuousOn (profW ν (y.β s)) (Ioi 0))
    (hq_id : (y.state s).b - y.k s =
      (PF.five (y.β s) hβ).pinCoeff .weak * (y.state s).modeQ PF ρ χ F T hβ .weak +
      (PF.five (y.β s) hβ).pinCoeff .amp * (y.state s).modeQ PF ρ χ F T hβ .amp)
    (hT1_prep : prepFnNorm (refA ν (y.β s)) (refP ν (y.β s)) C.H C.Jsp C.Kin
      (fun x => dilOp ((y.state s).filtWu PF ρ χ F T hβ) x / (refP ν (y.β s) * Δ))
      (fun x => dilOp ((y.state s).filtWv PF ρ χ F T hβ) x / (refP ν (y.β s) * Δ)) ≤
      tp.CD.eval (refA ν (y.β s)))
    (hT1_pt : ∀ x ≥ 0,
      |dilOp ((y.state s).filtWu PF ρ χ F T hβ) x| +
      |dilOp ((y.state s).filtWv PF ρ χ F T hβ) x| ≤
      tp.CD.eval (refA ν (y.β s)) * refP ν (y.β s) * Δ * (1 + x) ^ 4)
    (hT5_Q : |(y.state s).modeQ PF ρ χ F T hβ .weak| +
      |(y.state s).modeQ PF ρ χ F T hβ .amp| ≤
      tp.Qstar.eval (refA ν (y.β s)) * refP ν (y.β s) * Δ)
    (hpin_s : ∀ i ∈ centralModes,
      x2Norm (refA ν (y.β s)) (dilOp ((PF.five (y.β s) hβ).chiU i)) (dilOp ((PF.five (y.β s) hβ).chiV i)) ≤
        Npin0.eval (refA ν (y.β s)) / √(refP ν (y.β s)) ∧
      (∀ x ≥ 0, |dilOp ((PF.five (y.β s) hβ).chiU i) x| + |dilOp ((PF.five (y.β s) hβ).chiV i) x| ≤
        Npin.eval (refA ν (y.β s)) * (1 + x) ^ 3))
    (hσ_op : ∀ f g : ℝ → ℝ, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) →
      |(PF.five (y.β s) hβ).sigmaFn f g| ≤ 2 * Ncr.eval (refA ν (y.β s)) ^ 2 / refP ν (y.β s) * x2Norm (refA ν (y.β s)) f g) :
    |(PF.five (y.β s) hβ).sigmaFn (dilOp ((y.state s).cutVu ν ρ χ F)) (dilOp ((y.state s).cutVv ν ρ χ T))| ≤
      2 * Ncr.eval (refA ν (y.β s)) ^ 2 / √(refP ν (y.β s)) *
        (tp.CD.eval (refA ν (y.β s)) + Npin0.eval (refA ν (y.β s)) * tp.Qstar.eval (refA ν (y.β s))) * Δ := by
  let β := y.β s
  let ys := y.state s
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let Ds := PF.coupled β hβ
  let Ss := PF.five β hβ
  let Vu := ys.cutVu ν ρ χ F
  let Vv := ys.cutVv ν ρ χ T
  let Zu := ys.rawZu ν ρ F
  let Zv := ys.rawZv ν ρ T
  let Wu := ys.filtWu PF ρ χ F T hβ
  let Wv := ys.filtWv PF ρ χ F T hβ
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  -- First prove `dilOp Vu = dilOp Wu + q_w * dilOp χ_w + q_a * dilOp χ_a` on `Ioi 0`
  have hVu_eq : Vu = fun x => Wu x + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak x +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp x := by
    funext x
    have hWu : Wu x = Vu x + ys.b * refFaU ν β x - y.k s * refFaU ν β x -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x := by
      dsimp only [Wu, Vu, Ss, ys]
      unfold ChartState.filtWu ChartState.remRu ChartState.augUu
      simp only [ChartTraj.state]
      ring
    have hcw : Ss.chiU .weak x = Ss.phiU .weak x - Ss.pinCoeff .weak * refFaU ν β x := rfl
    have hca : Ss.chiU .amp x = Ss.phiU .amp x - Ss.pinCoeff .amp * refFaU ν β x := rfl
    rw [hWu, hcw, hca]
    linear_combination -refFaU ν β x * hq_id
  have hVv_eq : Vv = fun x => Wv x + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak x +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp x := by
    funext x
    have hWv : Wv x = Vv x + ys.b * refFaV ν β x - y.k s * refFaV ν β x -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x := by
      dsimp only [Wv, Vv, Ss, ys]
      unfold ChartState.filtWv ChartState.remRv ChartState.augUv
      simp only [ChartTraj.state]
      ring
    have hcw : Ss.chiV .weak x = Ss.phiV .weak x - Ss.pinCoeff .weak * refFaV ν β x := rfl
    have hca : Ss.chiV .amp x = Ss.phiV .amp x - Ss.pinCoeff .amp * refFaV ν β x := rfl
    rw [hWv, hcw, hca]
    linear_combination -refFaV ν β x * hq_id
  have hphi_diff : ∀ i : ModeIdx, ∀ x > 0,
      DifferentiableAt ℝ (Ss.phiU i) x ∧ DifferentiableAt ℝ (Ss.phiV i) x := fun i x hx => by
    have hd1 := (ouRep_domain Ds.ha ⟨(Ss.phi i : H2Space a).1, (Submodule.mem_prod.mp (Ss.phi i).2).1⟩).2.2.1 x hx
    have hd2 := (ouRep_domain Ds.ha ⟨(Ss.phi i : H2Space a).2, (Submodule.mem_prod.mp (Ss.phi i).2).2⟩).2.2.1 x hx
    have hev1 : Ss.phiU i =ᶠ[𝓝 x] fun z => (ouRep Ds.ha (Ss.phi i : H2Space a).1 z).re := by
      filter_upwards [Ioi_mem_nhds hx] with z hz; unfold FiveModeData.phiU; rw [abs_of_pos (mem_Ioi.mp hz)]
    have hev2 : Ss.phiV i =ᶠ[𝓝 x] fun z => (ouRep Ds.ha (Ss.phi i : H2Space a).2 z).re := by
      filter_upwards [Ioi_mem_nhds hx] with z hz; unfold FiveModeData.phiV; rw [abs_of_pos (mem_Ioi.mp hz)]
    exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd1).differentiableAt.congr_of_eventuallyEq hev1,
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd2).differentiableAt.congr_of_eventuallyEq hev2⟩
  have hpf'_hd : ∀ x > 0, HasDerivAt (profF' ν β)
      ((a * x * profF' ν β x - (μ - Real.exp (profW ν β x)) * profF ν β x) / ν) x := fun x hx => by
    have hev : profF' ν β =ᶠ[𝓝 x] ProfileC1.refF' canonK canonK' ν β := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      unfold profF'; split_ifs with h
      · rfl
      · exact absurd (mem_Ioi.mp hz).le h
    have h0 := (hode x hx.le).2.1.congr_of_eventuallyEq hev
    have h1 : ProfileC1.refF canonK canonK' ν β x = profF ν β x := (Dyn.V.profF_eq_pc1 hx.le).symm
    have h2 : ProfileC1.refW canonK canonK' ν β x = profW ν β x := (Dyn.V.profW_eq_pc1 hx.le).symm
    have h3 : ProfileC1.refF' canonK canonK' ν β x = profF' ν β x := (hev.eq_of_nhds).symm
    rw [h1, h2, h3] at h0; exact h0
  have hpw'_hd : ∀ x > 0, HasDerivAt (profW' ν β)
      (a * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * a) x := fun x hx => by
    have hev : profW' ν β =ᶠ[𝓝 x] ProfileC1.refW' canonK canonK' ν β := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      unfold profW'; split_ifs with h
      · rfl
      · exact absurd (mem_Ioi.mp hz).le h
    have h0 := (hode x hx.le).2.2.2.congr_of_eventuallyEq hev
    have h1 : ProfileC1.refF canonK canonK' ν β x = profF ν β x := (Dyn.V.profF_eq_pc1 hx.le).symm
    have h2 : ProfileC1.refW canonK canonK' ν β x = profW ν β x := (Dyn.V.profW_eq_pc1 hx.le).symm
    have h3 : ProfileC1.refW' canonK canonK' ν β x = profW' ν β x := (hev.eq_of_nhds).symm
    rw [h1, h2, h3] at h0; exact h0
  have hFa_diff : ∀ x > 0, DifferentiableAt ℝ (refFaU ν β) x ∧ DifferentiableAt ℝ (refFaV ν β) x := fun x hx =>
    ⟨(differentiableAt_id.mul (hpf'_hd x hx).differentiableAt).neg,
      ((differentiableAt_id.mul (hpw'_hd x hx).differentiableAt).neg).sub (differentiableAt_const 2)⟩
  have hchi_diff : ∀ i : ModeIdx, ∀ x > 0,
      DifferentiableAt ℝ (Ss.chiU i) x ∧ DifferentiableAt ℝ (Ss.chiV i) x := fun i x hx =>
    ⟨(hphi_diff i x hx).1.sub ((hFa_diff x hx).1.const_mul _),
      (hphi_diff i x hx).2.sub ((hFa_diff x hx).2.const_mul _)⟩
  have hV_diff : ∀ x > 0, DifferentiableAt ℝ Vu x ∧ DifferentiableAt ℝ Vv x := fun x hx => by
    have hχd' : DifferentiableAt ℝ (fun z => χ (ys.lam ρ * z)) x :=
      (hχ.1.differentiable (by simp) _).comp x ((differentiableAt_const _).mul differentiableAt_id)
    have hfd : DifferentiableAt ℝ (profF ν β) x :=
      (((hprofF_c.differentiableOn (by simp) x hx.le).differentiableAt (Ici_mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz => Dyn.V.profF_eq_pc1 (le_of_lt hz)))
    have hwd : DifferentiableAt ℝ (profW ν β) x :=
      (((hprofW_c.differentiableOn (by simp) x hx.le).differentiableAt (Ici_mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz => Dyn.V.profW_eq_pc1 (le_of_lt hz)))
    have hZud : DifferentiableAt ℝ Zu x :=
      (((hF_c2.differentiable (by simp) _).comp x ((differentiableAt_const _).mul differentiableAt_id)).const_mul _).sub hfd
    have hZvd : DifferentiableAt ℝ Zv x :=
      (((((hT_c2.differentiable (by simp) _).comp x ((differentiableAt_const _).mul differentiableAt_id)).sub
        (differentiableAt_const _)).const_mul _).sub hwd).add (differentiableAt_const _)
    exact ⟨hχd'.mul hZud, hχd'.mul hZvd⟩
  have hW_diff : ∀ x > 0, DifferentiableAt ℝ Wu x ∧ DifferentiableAt ℝ Wv x := fun x hx => by
    have hu : Wu = fun z => Vu z - ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak z -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp z := funext fun z => by rw [congrFun hVu_eq z]; ring
    have hv : Wv = fun z => Vv z - ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak z -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp z := funext fun z => by rw [congrFun hVv_eq z]; ring
    rw [hu, hv]
    exact ⟨((hV_diff x hx).1.sub ((hchi_diff .weak x hx).1.const_mul _)).sub ((hchi_diff .amp x hx).1.const_mul _),
      ((hV_diff x hx).2.sub ((hchi_diff .weak x hx).2.const_mul _)).sub ((hchi_diff .amp x hx).2.const_mul _)⟩
  have hdVu_eq : ∀ x > 0, dilOp Vu x = dilOp Wu x + ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiU .weak) x +
      ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiU .amp) x := fun x hx => by
    unfold dilOp
    have hd1 : HasDerivAt (fun z => Wu z + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak z +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp z)
        (deriv Wu x + ys.modeQ PF ρ χ F T hβ .weak * deriv (Ss.chiU .weak) x +
          ys.modeQ PF ρ χ F T hβ .amp * deriv (Ss.chiU .amp) x) x :=
      ((hW_diff x hx).1.hasDerivAt.add ((hchi_diff .weak x hx).1.hasDerivAt.const_mul _)).add
        ((hchi_diff .amp x hx).1.hasDerivAt.const_mul _)
    rw [hVu_eq, hd1.deriv]; ring
  have hdVv_eq : ∀ x > 0, dilOp Vv x = dilOp Wv x + ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiV .weak) x +
      ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiV .amp) x := fun x hx => by
    unfold dilOp
    have hd1 : HasDerivAt (fun z => Wv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak z +
        ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp z)
        (deriv Wv x + ys.modeQ PF ρ χ F T hβ .weak * deriv (Ss.chiV .weak) x +
          ys.modeQ PF ρ χ F T hβ .amp * deriv (Ss.chiV .amp) x) x :=
      ((hW_diff x hx).2.hasDerivAt.add ((hchi_diff .weak x hx).2.hasDerivAt.const_mul _)).add
        ((hchi_diff .amp x hx).2.hasDerivAt.const_mul _)
    rw [hVv_eq, hd1.deriv]; ring
  -- `MemLp` of `dilOp Wu/Wv` and `dilOp (chiU/chiV i)` (via `ContinuousOn` + polynomial bounds!)
  have hphiD_cont : ∀ i : ModeIdx, ContinuousOn (deriv (Ss.phiU i)) (Ioi 0) ∧ ContinuousOn (deriv (Ss.phiV i)) (Ioi 0) :=
    fun i => by
      have h1 := (ouRep_domain Ds.ha ⟨(Ss.phi i : H2Space a).1, (Submodule.mem_prod.mp (Ss.phi i).2).1⟩)
      have h2 := (ouRep_domain Ds.ha ⟨(Ss.phi i : H2Space a).2, (Submodule.mem_prod.mp (Ss.phi i).2).2⟩)
      refine ⟨(Complex.reCLM.continuous.comp_continuousOn (h1.1.mono Ioi_subset_Ici_self)).congr fun x hx => ?_,
        (Complex.reCLM.continuous.comp_continuousOn (h2.1.mono Ioi_subset_Ici_self)).congr fun x hx => ?_⟩
      · have hx0 : 0 < x := mem_Ioi.mp hx
        have hev : Ss.phiU i =ᶠ[𝓝 x] fun z => (ouRep Ds.ha (Ss.phi i : H2Space a).1 z).re := by
          filter_upwards [Ioi_mem_nhds hx0] with z hz; unfold FiveModeData.phiU; rw [abs_of_pos (mem_Ioi.mp hz)]
        exact (hev.deriv_eq).trans (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h1.2.2.1 x hx0)).deriv
      · have hx0 : 0 < x := mem_Ioi.mp hx
        have hev : Ss.phiV i =ᶠ[𝓝 x] fun z => (ouRep Ds.ha (Ss.phi i : H2Space a).2 z).re := by
          filter_upwards [Ioi_mem_nhds hx0] with z hz; unfold FiveModeData.phiV; rw [abs_of_pos (mem_Ioi.mp hz)]
        exact (hev.deriv_eq).trans (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h2.2.2.1 x hx0)).deriv
  have hFaD_cont : ContinuousOn (deriv (refFaU ν β)) (Ioi 0) ∧ ContinuousOn (deriv (refFaV ν β)) (Ioi 0) := by
    have hpf'_c : ContinuousOn (profF' ν β) (Ioi 0) := fun x hx => (hpf'_hd x hx).continuousAt.continuousWithinAt
    have hpw'_c : ContinuousOn (profW' ν β) (Ioi 0) := fun x hx => (hpw'_hd x hx).continuousAt.continuousWithinAt
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousOn (fun x => -(profF' ν β x +
          x * ((a * x * profF' ν β x - (μ - Real.exp (profW ν β x)) * profF ν β x) / ν))) (Ioi 0) :=
        (hpf'_c.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hpf'_c).sub
          ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hpw_c)).mul hpf_c)).div_const ν))).neg
      refine hcont.congr fun x hx => ?_
      have hd : HasDerivAt (refFaU ν β)
          (-(profF' ν β x + x * ((a * x * profF' ν β x - (μ - Real.exp (profW ν β x)) * profF ν β x) / ν))) x :=
        (((hasDerivAt_id x).mul (hpf'_hd x (mem_Ioi.mp hx))).neg).congr_deriv (by simp only [id_eq]; ring)
      exact hd.deriv
    · have hcont : ContinuousOn (fun x => -(profW' ν β x +
          x * (a * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * a))) (Ioi 0) :=
        (hpw'_c.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hpw'_c).sub
          ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hpw_c)).mul hpf_c)).add continuousOn_const))).neg
      refine hcont.congr fun x hx => ?_
      have hd : HasDerivAt (refFaV ν β)
          (-(profW' ν β x + x * (a * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * a))) x :=
        ((((hasDerivAt_id x).mul (hpw'_hd x (mem_Ioi.mp hx))).neg).sub_const 2).congr_deriv (by simp only [id_eq]; ring)
      exact hd.deriv
  have hdchi_cont : ∀ i : ModeIdx, ContinuousOn (dilOp (Ss.chiU i)) (Ioi 0) ∧ ContinuousOn (dilOp (Ss.chiV i)) (Ioi 0) :=
    fun i => ⟨by
      refine (continuousOn_id.mul ((hphiD_cont i).1.sub ((continuousOn_const (c := Ss.pinCoeff i)).mul hFaD_cont.1))).neg.congr fun x hx => ?_
      have hd : HasDerivAt (Ss.chiU i) (deriv (Ss.phiU i) x - Ss.pinCoeff i * deriv (refFaU ν β) x) x :=
        (hphi_diff i x (mem_Ioi.mp hx)).1.hasDerivAt.sub ((hFa_diff x (mem_Ioi.mp hx)).1.hasDerivAt.const_mul _)
      dsimp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
      unfold dilOp; rw [hd.deriv],
    by
      refine (continuousOn_id.mul ((hphiD_cont i).2.sub ((continuousOn_const (c := Ss.pinCoeff i)).mul hFaD_cont.2))).neg.congr fun x hx => ?_
      have hd : HasDerivAt (Ss.chiV i) (deriv (Ss.phiV i) x - Ss.pinCoeff i * deriv (refFaV ν β) x) x :=
        (hphi_diff i x (mem_Ioi.mp hx)).2.hasDerivAt.sub ((hFa_diff x (mem_Ioi.mp hx)).2.hasDerivAt.const_mul _)
      dsimp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
      unfold dilOp; rw [hd.deriv]⟩
  have hdchi_mem : ∀ i ∈ centralModes,
      MemLp (fun x => (dilOp (Ss.chiU i) x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (dilOp (Ss.chiV i) x : ℂ)) 2 (ouMeasure a) := fun i hi => by
    have hpt := (hpin_s i hi).2
    exact ⟨memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Npin.eval a) ha_pos 3 (hdchi_cont i).1 fun x hx => by
        have := hpt x hx.le; linarith only [this, abs_nonneg (dilOp (Ss.chiV i) x)],
      memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Npin.eval a) ha_pos 3 (hdchi_cont i).2 fun x hx => by
        have := hpt x hx.le; linarith only [this, abs_nonneg (dilOp (Ss.chiU i) x)]⟩
  have hZu_c1 : ContDiffOn ℝ 1 Zu (Ici 0) :=
    ((contDiff_const.mul ((hF_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id))).contDiffOn).sub
      ((hprofF_c.of_le (by simp)).congr fun x hx => Dyn.V.profF_eq_pc1 hx)
  have hZv_c1 : ContDiffOn ℝ 1 Zv (Ici 0) :=
    (((contDiff_const.mul (((hT_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).contDiffOn).sub
      ((hprofW_c.of_le (by simp)).congr fun x hx => Dyn.V.profW_eq_pc1 hx)).add contDiffOn_const
  have hdVu_cont : ContinuousOn (dilOp Vu) (Ioi 0) := by
    have hc1 : ContDiffOn ℝ 1 Vu (Ioi 0) :=
      (((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn).mul (hZu_c1.mono Ioi_subset_Ici_self)
    exact (continuousOn_id.mul ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hc1).2).congr fun x hx => by
      rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)])).neg
  have hdVv_cont : ContinuousOn (dilOp Vv) (Ioi 0) := by
    have hc1 : ContDiffOn ℝ 1 Vv (Ioi 0) :=
      (((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn).mul (hZv_c1.mono Ioi_subset_Ici_self)
    exact (continuousOn_id.mul ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hc1).2).congr fun x hx => by
      rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)])).neg
  have hdWu_mem : MemLp (fun x => (dilOp Wu x : ℂ)) 2 (ouMeasure a) := by
    have hc : ContinuousOn (dilOp Wu) (Ioi 0) :=
      ((hdVu_cont.sub ((continuousOn_const (c := ys.modeQ PF ρ χ F T hβ .weak)).mul (hdchi_cont .weak).1)).sub
        ((continuousOn_const (c := ys.modeQ PF ρ χ F T hβ .amp)).mul (hdchi_cont .amp).1)).congr fun x hx => by
        dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith only [hdVu_eq x (mem_Ioi.mp hx)]
    exact memLp_ouMeasure_of_continuousOn_Ioi_poly (M := tp.CD.eval a * P * Δ) ha_pos 4 hc fun x hx => by
      have := hT1_pt x hx.le; linarith only [this, abs_nonneg (dilOp Wv x)]
  have hdWv_mem : MemLp (fun x => (dilOp Wv x : ℂ)) 2 (ouMeasure a) := by
    have hc : ContinuousOn (dilOp Wv) (Ioi 0) :=
      ((hdVv_cont.sub ((continuousOn_const (c := ys.modeQ PF ρ χ F T hβ .weak)).mul (hdchi_cont .weak).2)).sub
        ((continuousOn_const (c := ys.modeQ PF ρ χ F T hβ .amp)).mul (hdchi_cont .amp).2)).congr fun x hx => by
        dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith only [hdVv_eq x (mem_Ioi.mp hx)]
    exact memLp_ouMeasure_of_continuousOn_Ioi_poly (M := tp.CD.eval a * P * Δ) ha_pos 4 hc fun x hx => by
      have := hT1_pt x hx.le; linarith only [this, abs_nonneg (dilOp Wu x)]
  have hcmul_m : ∀ (k : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((k * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun k f hf => by
    have heq : (fun x => ((k * f x : ℝ) : ℂ)) = fun x => (k : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.const_mul (k : ℂ)
  have hadd_m : ∀ (f g : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f g hf hg => by
    have heq : (fun x => ((f x + g x : ℝ) : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.add hg
  have hσ_eq : Ss.sigmaFn (dilOp Vu) (dilOp Vv) =
      Ss.sigmaFn (dilOp Wu) (dilOp Wv) +
      ys.modeQ PF ρ χ F T hβ .weak * Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)) +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)) := by
    have h1 := sigmaFn_congr_Ioi Ss
      (hadd_m _ _ (hadd_m _ _ hdWu_mem (hcmul_m _ _ (hdchi_mem .weak hw_mem).1)) (hcmul_m _ _ (hdchi_mem .amp ha_mem).1))
      (hadd_m _ _ (hadd_m _ _ hdWv_mem (hcmul_m _ _ (hdchi_mem .weak hw_mem).2)) (hcmul_m _ _ (hdchi_mem .amp ha_mem).2))
      (fun x hx => (hdVu_eq x hx).symm) (fun x hx => (hdVv_eq x hx).symm)
    rw [← h1,
      sigmaFn_add_of_memLp Ss (hadd_m _ _ hdWu_mem (hcmul_m _ _ (hdchi_mem .weak hw_mem).1))
        (hadd_m _ _ hdWv_mem (hcmul_m _ _ (hdchi_mem .weak hw_mem).2))
        (hcmul_m _ _ (hdchi_mem .amp ha_mem).1) (hcmul_m _ _ (hdchi_mem .amp ha_mem).2),
      sigmaFn_add_of_memLp Ss hdWu_mem hdWv_mem
        (hcmul_m _ _ (hdchi_mem .weak hw_mem).1) (hcmul_m _ _ (hdchi_mem .weak hw_mem).2),
      sigmaFn_smul_of_memLp Ss _ (hdchi_mem .weak hw_mem).1 (hdchi_mem .weak hw_mem).2,
      sigmaFn_smul_of_memLp Ss _ (hdchi_mem .amp ha_mem).1 (hdchi_mem .amp ha_mem).2]
  have hdW_x2 : x2Norm a (dilOp Wu) (dilOp Wv) ≤ tp.CD.eval a * √P * Δ := by
    have h1 := (x2Norm_le_of_prepFnNorm hP_pos.le hcut_Kin).trans hT1_prep
    have hdiv_eq : x2Norm a (fun x => dilOp Wu x / (P * Δ)) (fun x => dilOp Wv x / (P * Δ)) =
        (P * Δ)⁻¹ * x2Norm a (dilOp Wu) (dilOp Wv) := by
      have hfun1 : (fun x => dilOp Wu x / (P * Δ)) = fun x => (P * Δ)⁻¹ * dilOp Wu x := funext fun x => div_eq_inv_mul _ _
      have hfun2 : (fun x => dilOp Wv x / (P * Δ)) = fun x => (P * Δ)⁻¹ * dilOp Wv x := funext fun x => div_eq_inv_mul _ _
      rw [hfun1, hfun2, x2Norm_smul, abs_of_pos (inv_pos.mpr (mul_pos hP_pos hΔ_pos))]
    rw [hdiv_eq] at h1
    have hsqP_pos : 0 < √P := Real.sqrt_pos.mpr hP_pos
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ √P * Δ)
    have hsqP : √P * √P = P := Real.mul_self_sqrt hP_pos.le
    have hlhs : √P * Δ * (√P * ((P * Δ)⁻¹ * x2Norm a (dilOp Wu) (dilOp Wv))) = x2Norm a (dilOp Wu) (dilOp Wv) := by
      have : √P * Δ * (√P * ((P * Δ)⁻¹ * x2Norm a (dilOp Wu) (dilOp Wv))) =
          ((√P * √P) * Δ) * (P * Δ)⁻¹ * x2Norm a (dilOp Wu) (dilOp Wv) := by ring
      rw [this, hsqP, mul_inv_cancel₀ (mul_pos hP_pos hΔ_pos).ne', one_mul]
    linarith only [hmul, hlhs]
  have hdchi_x2 : ∀ i ∈ centralModes, x2Norm a (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) ≤ Npin0.eval a / √P :=
    fun i hi => (hpin_s i hi).1
  rw [hσ_eq]
  have htri : |Ss.sigmaFn (dilOp Wu) (dilOp Wv) +
      ys.modeQ PF ρ χ F T hβ .weak * Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)) +
      ys.modeQ PF ρ χ F T hβ .amp * Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp))| ≤
      |Ss.sigmaFn (dilOp Wu) (dilOp Wv)| +
      |ys.modeQ PF ρ χ F T hβ .weak| * |Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak))| +
      |ys.modeQ PF ρ χ F T hβ .amp| * |Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp))| := by
    have h0 := (abs_add_le
        (Ss.sigmaFn (dilOp Wu) (dilOp Wv) +
          ys.modeQ PF ρ χ F T hβ .weak * Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)))
        (ys.modeQ PF ρ χ F T hβ .amp * Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)))).trans
      (add_le_add (abs_add_le
        (Ss.sigmaFn (dilOp Wu) (dilOp Wv))
        (ys.modeQ PF ρ χ F T hβ .weak * Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)))) le_rfl)
    rwa [abs_mul, abs_mul] at h0
  have h1 : |Ss.sigmaFn (dilOp Wu) (dilOp Wv)| ≤ 2 * Ncr.eval a ^ 2 / √P * tp.CD.eval a * Δ := by
    calc |Ss.sigmaFn (dilOp Wu) (dilOp Wv)|
        ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a (dilOp Wu) (dilOp Wv) := hσ_op _ _ hdWu_mem hdWv_mem
      _ ≤ 2 * Ncr.eval a ^ 2 / P * (tp.CD.eval a * √P * Δ) :=
          mul_le_mul_of_nonneg_left hdW_x2 (by positivity)
      _ = 2 * Ncr.eval a ^ 2 / √P * tp.CD.eval a * Δ := by
          have hP0 : P ≠ 0 := hP_pos.ne'
          have hsqP0 : √P ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
          have hPnn : 0 ≤ P := hP_pos.le
          field_simp [hP0, hsqP0]; rw [Real.sq_sqrt hPnn]; ring
  have h2 : |ys.modeQ PF ρ χ F T hβ .weak| * |Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak))| +
      |ys.modeQ PF ρ χ F T hβ .amp| * |Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp))| ≤
      2 * Ncr.eval a ^ 2 / √P * (Npin0.eval a * tp.Qstar.eval a) * Δ := by
    have hσc : ∀ i ∈ centralModes, |Ss.sigmaFn (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i))| ≤
        2 * Ncr.eval a ^ 2 / P * (Npin0.eval a / √P) := fun i hi =>
      (hσ_op _ _ (hdchi_mem i hi).1 (hdchi_mem i hi).2).trans
        (mul_le_mul_of_nonneg_left (hdchi_x2 i hi) (by positivity))
    have hA := mul_le_mul_of_nonneg_left (hσc .weak hw_mem) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
    have hB := mul_le_mul_of_nonneg_left (hσc .amp ha_mem) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
    have hsum : (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) *
        (2 * Ncr.eval a ^ 2 / P * (Npin0.eval a / √P)) ≤
        (tp.Qstar.eval a * P * Δ) * (2 * Ncr.eval a ^ 2 / P * (Npin0.eval a / √P)) :=
      mul_le_mul_of_nonneg_right hT5_Q (by have := Npin0.eval_nonneg ha_pos.le; positivity)
    have hsimp : (tp.Qstar.eval a * P * Δ) * (2 * Ncr.eval a ^ 2 / P * (Npin0.eval a / √P)) =
        2 * Ncr.eval a ^ 2 / √P * (Npin0.eval a * tp.Qstar.eval a) * Δ := by
      have hP0 : P ≠ 0 := hP_pos.ne'
      have hsqP0 : √P ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
      field_simp [hP0, hsqP0]
    linarith only [hA, hB, hsum, hsimp]
  linarith only [htri, h1, h2]

/-- Far-cutoff `|Ss.sigmaFn ((1 - χ(lam * x)) * Fa)|` tail estimate. -/
lemma phase_sigma_1mχFa_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hχ : IsPhysCutoff C.R χ)
    {ys : ChartState} {β : ℝ} (hβ : βmin ≤ β)
    {Ncr Ncol : PosPoly}
    (ha_pos : 0 < refA ν β) (ha1 : 1 ≤ refA ν β) (ha5 : 5 ≤ refA ν β)
    (hP_pos : 0 < refP ν β) (hβ_pos : 0 < β) (hlogβ_le_a : Real.log β ≤ refA ν β)
    (hlam_pos : 0 < ys.lam ρ) (hXi_mul : ys.lam ρ * ys.Xi ρ C.R = C.R)
    (hXi_ge4 : 4 ≤ ys.Xi ρ C.R)
    (h1mχ_le1 : ∀ x, |1 - χ (ys.lam ρ * x)| ≤ 1)
    (h1mχFa_mem :
      MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * refFaU ν β x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) ∧
      MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * refFaV ν β x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) ∧
      x2Norm (refA ν β) (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
        (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x) ≤
        x2Norm (refA ν β) (refFaU ν β) (refFaV ν β))
    (hFa_pt : ∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ Ncol.eval (refA ν β) * refP ν β * (1 + x))
    (hσ_op : ∀ f g : ℝ → ℝ, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure (refA ν β)) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure (refA ν β)) →
      |(PF.five β hβ).sigmaFn f g| ≤ 2 * Ncr.eval (refA ν β) ^ 2 / refP ν β * x2Norm (refA ν β) f g) :
    |(PF.five β hβ).sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
      (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤
      20000 * Ncr.eval (refA ν β) ^ 2 * Ncol.eval (refA ν β) * β ^ (-2 : ℝ) := by
  let a := refA ν β
  let P := refP ν β
  let Ss := PF.five β hβ
  let Xi := ys.Xi ρ C.R
  -- Integral is supported on `Ioi Xi` since `1 - χ(lam * x) = 0` for `x ≤ Xi`
  have hx2_bd : x2Norm a (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
      (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x) ≤ 10000 * Ncol.eval a * P * β ^ (-2 : ℝ) := by
    unfold x2Norm
    have hint_eq : (∫ x in Ioi (0 : ℝ),
        (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x) =
        ∫ x in Ioi Xi,
          (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
        (f := fun x => (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 +
          ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x)
        measurableSet_Ioi.nullMeasurableSet
        (Ioi_subset_Ioi (by linarith only [hXi_ge4]))
        (Filter.Eventually.of_forall fun x hx => ?_)
      have hxle : x ≤ Xi := le_of_not_gt hx.2
      have hR_le : |ys.lam ρ * x| ≤ C.R := by
        rw [abs_of_pos (mul_pos hlam_pos hx.1)]
        have h1 := mul_le_mul_of_nonneg_left hxle hlam_pos.le
        linarith only [h1, hXi_mul]
      rw [hχ.2.2.2.1 _ hR_le, sub_self, zero_mul, zero_mul, zero_pow two_ne_zero, add_zero, zero_mul]
    rw [hint_eq]
    have htail := gaussian_far_tail_poly ha1 hXi_ge4 2 (by norm_num)
    have hint_l : IntegrableOn (fun x =>
        (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x) (Ioi Xi) := by
      have heq : (fun x => (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 +
            ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x) =
          fun x => ((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 * gw a x +
            ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2 * gw a x := by funext x; ring
      rw [heq]
      exact ((integrableOn_sq_mul_gw_of_memLp h1mχFa_mem.1).add
        (integrableOn_sq_mul_gw_of_memLp h1mχFa_mem.2.1)).mono_set (Ioi_subset_Ioi (by linarith only [hXi_ge4]))
    have hmono : ∫ x in Ioi Xi, (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 +
          ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x ≤
        (Ncol.eval a * P) ^ 2 * ∫ x in Ioi Xi, (1 + x) ^ 2 * gw a x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_l (htail.1.const_mul _) measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 ≤ x := by linarith only [hXi_ge4, mem_Ioi.mp hx]
      have hFa_x := hFa_pt x hx0
      have hsq_m : (1 - χ (ys.lam ρ * x)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith only [h1mχ_le1 x, abs_nonneg (1 - χ (ys.lam ρ * x))]
      have hsq_uv : refFaU ν β x ^ 2 + refFaV ν β x ^ 2 ≤ (Ncol.eval a * P * (1 + x)) ^ 2 := by
        have h1 : refFaU ν β x ^ 2 + refFaV ν β x ^ 2 ≤ (|refFaU ν β x| + |refFaV ν β x|) ^ 2 := by
          rw [← sq_abs (refFaU ν β x), ← sq_abs (refFaV ν β x)]; nlinarith only [abs_nonneg (refFaU ν β x), abs_nonneg (refFaV ν β x)]
        exact h1.trans (pow_le_pow_left₀ (by positivity) hFa_x 2)
      have hsq_tot : ((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2 ≤
          (Ncol.eval a * P) ^ 2 * (1 + x) ^ 2 := by
        have h1 : ((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2 =
            (1 - χ (ys.lam ρ * x)) ^ 2 * (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) := by ring
        rw [h1]
        exact (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsq_m).trans
          (hsq_uv.trans_eq (by ring))
      have := mul_le_mul_of_nonneg_right hsq_tot (gw_pos a x).le
      linarith only [this]
    have hXi_exp : 256 * ((8 : ℕ).factorial : ℝ) * Real.exp (-(a * Xi ^ 2 / 4)) ≤ 10 ^ 8 * β ^ (-4 : ℝ) := by
      have hexp_le : Real.exp (-(a * Xi ^ 2 / 4)) ≤ β ^ (-4 : ℝ) := by
        rw [Real.rpow_def_of_pos hβ_pos]; apply Real.exp_le_exp.mpr
        have hXi2 : 16 ≤ Xi ^ 2 := by nlinarith only [hXi_ge4]
        have h1 : 4 * a ≤ a * Xi ^ 2 / 4 := by nlinarith only [ha5, hXi2]
        linarith only [h1, hlogβ_le_a]
      have hnum : 256 * ((8 : ℕ).factorial : ℝ) ≤ 10 ^ 8 := by norm_num [Nat.factorial]
      exact mul_le_mul hnum hexp_le (Real.exp_pos _).le (by positivity)
    have htot : (Ncol.eval a * P) ^ 2 * ∫ x in Ioi Xi, (1 + x) ^ 2 * gw a x ≤ (10000 * Ncol.eval a * P * β ^ (-2 : ℝ)) ^ 2 := by
      have hβ4_eq : (β ^ (-2 : ℝ)) ^ 2 = β ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast (β ^ (-2 : ℝ)) 2, ← Real.rpow_mul hβ_pos.le]; congr 1; norm_num
      calc (Ncol.eval a * P) ^ 2 * ∫ x in Ioi Xi, (1 + x) ^ 2 * gw a x
          ≤ (Ncol.eval a * P) ^ 2 * (10 ^ 8 * β ^ (-4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (htail.2.trans hXi_exp) (sq_nonneg _)
        _ = (10000 * Ncol.eval a * P * β ^ (-2 : ℝ)) ^ 2 := by rw [← hβ4_eq]; ring
    exact (Real.sqrt_le_sqrt (hmono.trans htot)).trans_eq
      (Real.sqrt_sq (by have := Ncol.eval_nonneg ha_pos.le; positivity))
  calc |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)|
      ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x) := hσ_op _ _ h1mχFa_mem.1 h1mχFa_mem.2.1
    _ ≤ 2 * Ncr.eval a ^ 2 / P * (10000 * Ncol.eval a * P * β ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hx2_bd (by positivity)
    _ = 20000 * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ) := by
        have hP0 : P ≠ 0 := hP_pos.ne'
        field_simp [hP0]; ring

/-- Diffusion commutator modal IBP bound `|Ss.psiFn i (ν * diffCommU) diffCommV|`. -/
lemma phase_psi_comm_ibp_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hR0 : 0 < C.R) (hχ : IsPhysCutoff C.R χ)
    {Cχ : ℝ} (hCχ_pos : 0 < Cχ)
    (hχd : ∀ X : ℝ, |deriv χ X| ≤ Cχ ∧ |deriv (deriv χ) X| ≤ Cχ)
    {ys : ChartState} {β : ℝ} (hβ : βmin ≤ β)
    {Ncr : PosPoly} {MZ : ℝ} {Zu Zv : ℝ → ℝ}
    (ha_pos : 0 < refA ν β) (ha1 : 1 ≤ refA ν β)
    (hlam_pos : 0 < ys.lam ρ) (hXi_mul : ys.lam ρ * ys.Xi ρ C.R = C.R)
    (hXi_ge4 : 4 ≤ ys.Xi ρ C.R) (hMZ_nn : 0 ≤ MZ)
    (hZu_c1 : ContDiffOn ℝ 1 Zu (Ioi 0)) (hZv_c1 : ContDiffOn ℝ 1 Zv (Ioi 0))
    (hZ_bd : ∀ x ∈ Icc (ys.Xi ρ C.R) (2 * ys.Xi ρ C.R), |Zu x| ≤ MZ * (1 + x) ∧ |Zv x| ≤ MZ * (1 + x))
    (hcommU_mem : MemLp (fun x => ((ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zu x +
      2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zu x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)))
    (hcommV_mem : MemLp (fun x => ((ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zv x +
      2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zv x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)))
    {i : ModeIdx}
    (hker : ∃ ψu ψv : ℝ → ℝ,
      ContDiffOn ℝ 1 ψu (Ioi 0) ∧ ContDiffOn ℝ 1 ψv (Ioi 0) ∧
      (∀ u v : ℝ → ℝ, MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β)) →
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β)) →
        (PF.five β hβ).psiFn i u v = ∫ x in Ioi (0 : ℝ), (ψu x * u x + ψv x * v x) * gw (refA ν β) x) ∧
      (∀ x ≥ 4, |ψu x| + |deriv ψu x| + |ψv x| + |deriv ψv x| ≤ Ncr.eval (refA ν β) * (1 + x) ^ 4)) :
    |(PF.five β hβ).psiFn i
      (fun x => ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zu x +
        2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zu x))
      (fun x => ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zv x +
        2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zv x)| ≤
      40 * Ncr.eval (refA ν β) * MZ * Cχ * (C.R ^ 2 + C.R) * refA ν β *
        (1 + 2 * ys.Xi ρ C.R) ^ 7 * Real.exp (-(refA ν β * ys.Xi ρ C.R ^ 2 / 2)) := by
  let a := refA ν β
  let Ss := PF.five β hβ
  let Xi := ys.Xi ρ C.R
  let diffCommU : ℝ → ℝ := fun x =>
    ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zu x +
    2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zu x
  let diffCommV : ℝ → ℝ := fun x =>
    ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zv x +
    2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zv x
  have hcmul_m : ∀ (k : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((k * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun k f hf => by
    have heq : (fun x => ((k * f x : ℝ) : ℂ)) = fun x => (k : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.const_mul (k : ℂ)
  have hcomm_supp : ∀ x > 0, x ∉ Icc Xi (2 * Xi) → diffCommU x = 0 ∧ diffCommV x = 0 := fun x hx hmem => by
    have hzero : deriv χ (ys.lam ρ * x) = 0 ∧ deriv (deriv χ) (ys.lam ρ * x) = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hlt | hgt
      · have hltR : |ys.lam ρ * x| < C.R := by
          rw [abs_of_pos (mul_pos hlam_pos hx)]
          have h1 := mul_lt_mul_of_pos_left hlt hlam_pos
          linarith only [h1, hXi_mul]
        have hev : χ =ᶠ[𝓝 (ys.lam ρ * x)] fun _ => 1 := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hltR] with y hy
          exact hχ.2.2.2.1 y hy.le
        exact ⟨hev.deriv_eq.trans (deriv_const _ _),
          (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
      · have hgt2R : 2 * C.R < |ys.lam ρ * x| := by
          rw [abs_of_pos (mul_pos hlam_pos hx)]
          have h1 := mul_lt_mul_of_pos_left hgt hlam_pos
          linarith only [h1, hXi_mul]
        have hev : χ =ᶠ[𝓝 (ys.lam ρ * x)] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt2R] with y hy
          exact hχ.2.2.2.2 y hy.le
        exact ⟨hev.deriv_eq.trans (deriv_const _ _),
          (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
    dsimp only [diffCommU, diffCommV]; rw [hzero.1, hzero.2]; simp
  obtain ⟨ψu, ψv, hψu_c1, hψv_c1, hrep, hψ_bd⟩ := hker
  rw [hrep _ _ (hcmul_m ν _ hcommU_mem) hcommV_mem]
  have hsub : Icc Xi (2 * Xi) ⊆ Ioi (0 : ℝ) := fun x hx => by show 0 < x; linarith only [hXi_ge4, hx.1]
  have h1 := ibp_cutoff_comm_bound ha1 hR0 hχ hCχ_pos hχd hlam_pos hXi_ge4
    (Mψ := Ncr.eval a) (Ncr.eval_nonneg ha_pos.le) hψu_c1 (fun x hx => by
      have := hψ_bd x hx; linarith only [this, abs_nonneg (ψv x), abs_nonneg (deriv ψv x)])
    hMZ_nn hZu_c1 (fun x hx => (hZ_bd x hx).1)
  have h2 := ibp_cutoff_comm_bound ha1 hR0 hχ hCχ_pos hχd hlam_pos hXi_ge4
    (Mψ := Ncr.eval a) (Ncr.eval_nonneg ha_pos.le) hψv_c1 (fun x hx => by
      have := hψ_bd x hx; linarith only [this, abs_nonneg (ψu x), abs_nonneg (deriv ψu x)])
    hMZ_nn hZv_c1 (fun x hx => (hZ_bd x hx).2)
  have htrunc : ∀ (g : ℝ → ℝ), (∀ x > 0, x ∉ Icc Xi (2 * Xi) → g x = 0) →
      (∫ x in Ioi (0 : ℝ), g x) = ∫ x in Icc Xi (2 * Xi), g x := fun g hg =>
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (f := g)
      measurableSet_Ioi.nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x hx => hg x hx.1 hx.2)
  have hdu_cont : ContinuousOn diffCommU (Icc Xi (2 * Xi)) := by
    have hZc := hZu_c1.continuousOn.mono hsub
    have hZd : ContinuousOn (deriv Zu) (Icc Xi (2 * Xi)) :=
      ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hZu_c1).2).mono hsub).congr fun x hx => by
        rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (hsub hx))]
    have hc1 : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
      (contDiff_infty_deriv hχ.1).continuous.comp (continuous_const.mul continuous_id)
    have hc2 : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) :=
      (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp (continuous_const.mul continuous_id)
    exact ((continuousOn_const.mul hc2.continuousOn).mul hZc).add ((continuousOn_const.mul hc1.continuousOn).mul hZd)
  have hdv_cont : ContinuousOn diffCommV (Icc Xi (2 * Xi)) := by
    have hZc := hZv_c1.continuousOn.mono hsub
    have hZd : ContinuousOn (deriv Zv) (Icc Xi (2 * Xi)) :=
      ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hZv_c1).2).mono hsub).congr fun x hx => by
        rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (hsub hx))]
    have hc1 : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
      (contDiff_infty_deriv hχ.1).continuous.comp (continuous_const.mul continuous_id)
    have hc2 : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) :=
      (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp (continuous_const.mul continuous_id)
    exact ((continuousOn_const.mul hc2.continuousOn).mul hZc).add ((continuousOn_const.mul hc1.continuousOn).mul hZd)
  have hint_u : IntegrableOn (fun x => ψu x * diffCommU x * gw a x) (Icc Xi (2 * Xi)) :=
    (((hψu_c1.continuousOn.mono hsub).mul hdu_cont).mul (continuous_gw a).continuousOn).integrableOn_Icc
  have hint_v : IntegrableOn (fun x => ψv x * diffCommV x * gw a x) (Icc Xi (2 * Xi)) :=
    (((hψv_c1.continuousOn.mono hsub).mul hdv_cont).mul (continuous_gw a).continuousOn).integrableOn_Icc
  have hsplit : (∫ x in Ioi (0 : ℝ), (ψu x * (ν * diffCommU x) + ψv x * diffCommV x) * gw a x) =
      ν * (∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x) +
      (∫ x in Ioi (0 : ℝ), ψv x * diffCommV x * gw a x) := by
    rw [htrunc _ (fun x hx hmem => by rw [(hcomm_supp x hx hmem).1, (hcomm_supp x hx hmem).2]; ring),
      htrunc (fun x => ψu x * diffCommU x * gw a x) (fun x hx hmem => by rw [(hcomm_supp x hx hmem).1]; ring),
      htrunc (fun x => ψv x * diffCommV x * gw a x) (fun x hx hmem => by rw [(hcomm_supp x hx hmem).2]; ring),
      ← integral_const_mul, ← integral_add (hint_u.const_mul ν) hint_v]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_; ring
  rw [hsplit]
  have h1' : |∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x| ≤
      20 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := h1
  have h2' : |∫ x in Ioi (0 : ℝ), ψv x * diffCommV x * gw a x| ≤
      20 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := h2
  have htri : |ν * (∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x) +
      (∫ x in Ioi (0 : ℝ), ψv x * diffCommV x * gw a x)| ≤
      |ν * (∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x)| +
      |∫ x in Ioi (0 : ℝ), ψv x * diffCommV x * gw a x| := abs_add_le _ _
  have hνu : |ν * (∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x)| ≤
      20 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := by
    rw [abs_mul, abs_of_pos (by linarith only [hν1] : 0 < ν)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hν2.le).trans h1'
  linarith only [htri, hνu, h2']


/-- Algebraic 10-piece decomposition of `Ss.sigmaFn restU restV` via `sourceGU_u'/v'_eq_nonlinExp`. -/
lemma phase_rest_split_eq {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {χ : ℝ → ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S s : ℝ}
    (hβ : βmin ≤ y.β s)
    (hnu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hnv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hF0U_mem : MemLp (fun x => (refF0U ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hSdotU_mem : MemLp (fun x => (refSdotU ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hSdotV_mem : MemLp (fun x => (refSdotV ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hyh_mem : MemLp (fun x => ((y.state s).yh ν x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (h0_mem : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hVu_mem : MemLp (fun x => ((y.state s).cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hcommU_mem : MemLp (fun x => (((y.state s).lam ρ ^ 2 * deriv (deriv χ) ((y.state s).lam ρ * x) * (y.state s).rawZu ν ρ F x +
      2 * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) * deriv ((y.state s).rawZu ν ρ F) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hcommV_mem : MemLp (fun x => (((y.state s).lam ρ ^ 2 * deriv (deriv χ) ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x +
      2 * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) * deriv ((y.state s).rawZv ν ρ T) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (h1mχFa_mem :
      MemLp (fun x => (((1 - χ ((y.state s).lam ρ * x)) * refFaU ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (((1 - χ ((y.state s).lam ρ * x)) * refFaV ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      x2Norm (refA ν (y.β s)) (fun x => (1 - χ ((y.state s).lam ρ * x)) * refFaU ν (y.β s) x)
        (fun x => (1 - χ ((y.state s).lam ρ * x)) * refFaV ν (y.β s) x) ≤
        x2Norm (refA ν (y.β s)) (refFaU ν (y.β s)) (refFaV ν (y.β s)))
    (h1mχF0_mem :
      MemLp (fun x => (((1 - χ ((y.state s).lam ρ * x)) * refF0U ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (((1 - χ ((y.state s).lam ρ * x)) * 0 : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      x2Norm (refA ν (y.β s)) (fun x => (1 - χ ((y.state s).lam ρ * x)) * refF0U ν (y.β s) x)
        (fun x => (1 - χ ((y.state s).lam ρ * x)) * 0) ≤
        x2Norm (refA ν (y.β s)) (refF0U ν (y.β s)) (fun _ => 0))
    (h1mχSd_mem :
      MemLp (fun x => (((1 - χ ((y.state s).lam ρ * x)) * refSdotU ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (((1 - χ ((y.state s).lam ρ * x)) * refSdotV ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      x2Norm (refA ν (y.β s)) (fun x => (1 - χ ((y.state s).lam ρ * x)) * refSdotU ν (y.β s) x)
        (fun x => (1 - χ ((y.state s).lam ρ * x)) * refSdotV ν (y.β s) x) ≤
        x2Norm (refA ν (y.β s)) (refSdotU ν (y.β s)) (refSdotV ν (y.β s)))
    (h1mχyh_mem :
      MemLp (fun x => (((1 - χ ((y.state s).lam ρ * x)) * 0 : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (((1 - χ ((y.state s).lam ρ * x)) * (y.state s).yh ν x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      x2Norm (refA ν (y.β s)) (fun x => (1 - χ ((y.state s).lam ρ * x)) * 0)
        (fun x => (1 - χ ((y.state s).lam ρ * x)) * (y.state s).yh ν x) ≤
        x2Norm (refA ν (y.β s)) (fun _ => 0) ((y.state s).yh ν)) :
    let ys := y.state s
    let β := y.β s
    let e := ys.speedE ν ρ
    let μ := refMu ν β
    let ε := ys.eps ν ρ
    let Ss := PF.five β hβ
    let c_v := y.cVelOn ν (Icc s₀ S) s
    let Vu := ys.cutVu ν ρ χ F
    let Vv := ys.cutVv ν ρ χ T
    let Zu := ys.rawZu ν ρ F
    let Zv := ys.rawZv ν ρ T
    let diffCommU : ℝ → ℝ := fun x =>
      ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zu x +
      2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zu x
    let diffCommV : ℝ → ℝ := fun x =>
      ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zv x +
      2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zv x
    let restU : ℝ → ℝ := fun x =>
      nonlinExpOnlyU ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
        e * (refF0U ν β x - refSdotU ν β x) - μ * Vu x + y.cutResU' ν ρ χ F T (Icc s₀ S) s x
    let restV : ℝ → ℝ := fun x =>
      nonlinExpOnlyV ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
        ε * ys.yh ν x - e * refSdotV ν β x + y.cutResV' ν ρ χ F T (Icc s₀ S) s x
    Ss.sigmaFn restU restV =
      Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) +
      e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
      (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
      ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
      (-μ) * Ss.sigmaFn Vu (fun _ => 0) +
      (-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV +
      (-c_v) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
        (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x) +
      (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
      e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
        (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
      (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x) := by
  intro ys β e μ ε Ss c_v Vu Vv Zu Zv diffCommU diffCommV restU restV
  let a := refA ν β
  have hcmul_m : ∀ (k : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((k * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun k f hf => by
    have heq : (fun x => ((k * f x : ℝ) : ℂ)) = fun x => (k : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.const_mul (k : ℂ)
  have hadd_m : ∀ (f g : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f g hf hg => by
    have heq : (fun x => ((f x + g x : ℝ) : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.add hg
  have hrestU_eq : restU = fun x =>
      ((((((((nonlinExpU ν ρ χ F T ys x + e * refF0U ν β x) + (-e) * refSdotU ν β x) +
        ε * 0) + (-μ) * Vu x) + (-1) * (ν * diffCommU x)) +
        (-c_v) * ((1 - χ (ys.lam ρ * x)) * refFaU ν β x)) +
        (-(2 * μ * ys.b + e)) * ((1 - χ (ys.lam ρ * x)) * refF0U ν β x)) +
        e * ((1 - χ (ys.lam ρ * x)) * refSdotU ν β x)) + (-ε) * 0 := by
    funext x
    have h1 := y.sourceGU_u'_eq_nonlinExpU ν ρ χ F T (Icc s₀ S) s x
    unfold ChartTraj.sourceGU_u' at h1
    dsimp only at h1
    have hmu_eq : (y.state s).mu ν = refMu ν (y.β s) := rfl
    rw [hmu_eq] at h1
    dsimp only [restU, diffCommU, c_v, e, μ, ε, Vu, Vv, Zu, ys, β]
    linarith only [h1]
  have hrestV_eq : restV = fun x =>
      ((((((((nonlinExpV ν ρ χ F T ys x + e * 0) + (-e) * refSdotV ν β x) +
        ε * ys.yh ν x) + (-μ) * 0) + (-1) * diffCommV x) +
        (-c_v) * ((1 - χ (ys.lam ρ * x)) * refFaV ν β x)) +
        (-(2 * μ * ys.b + e)) * 0) +
        e * ((1 - χ (ys.lam ρ * x)) * refSdotV ν β x)) +
        (-ε) * ((1 - χ (ys.lam ρ * x)) * ys.yh ν x) := by
    funext x
    have h1 := y.sourceGU_v'_eq_nonlinExpV ν ρ χ F T (Icc s₀ S) s x
    dsimp only at h1; unfold ChartTraj.sourceGU_v' at h1
    dsimp only [restV, diffCommV, c_v, e, μ, ε, Vu, Vv, Zv, ys, β]
    linarith only [h1]
  have hU1 := hadd_m _ _ hnu_mem (hcmul_m e _ hF0U_mem)
  have hV1 := hadd_m _ _ hnv_mem (hcmul_m e _ h0_mem)
  have hU2 := hadd_m _ _ hU1 (hcmul_m (-e) _ hSdotU_mem)
  have hV2 := hadd_m _ _ hV1 (hcmul_m (-e) _ hSdotV_mem)
  have hU3 := hadd_m _ _ hU2 (hcmul_m ε _ h0_mem)
  have hV3 := hadd_m _ _ hV2 (hcmul_m ε _ hyh_mem)
  have hU4 := hadd_m _ _ hU3 (hcmul_m (-μ) _ hVu_mem)
  have hV4 := hadd_m _ _ hV3 (hcmul_m (-μ) _ h0_mem)
  have hU5 := hadd_m _ _ hU4 (hcmul_m (-1) _ (hcmul_m ν _ hcommU_mem))
  have hV5 := hadd_m _ _ hV4 (hcmul_m (-1) _ hcommV_mem)
  have hU6 := hadd_m _ _ hU5 (hcmul_m (-c_v) _ h1mχFa_mem.1)
  have hV6 := hadd_m _ _ hV5 (hcmul_m (-c_v) _ h1mχFa_mem.2.1)
  have hU7 := hadd_m _ _ hU6 (hcmul_m (-(2 * μ * ys.b + e)) _ h1mχF0_mem.1)
  have hV7 := hadd_m _ _ hV6 (hcmul_m (-(2 * μ * ys.b + e)) _ h0_mem)
  have hU8 := hadd_m _ _ hU7 (hcmul_m e _ h1mχSd_mem.1)
  have hV8 := hadd_m _ _ hV7 (hcmul_m e _ h1mχSd_mem.2.1)
  rw [hrestU_eq, hrestV_eq,
    sigmaFn_add_of_memLp Ss hU8 hV8 (hcmul_m (-ε) _ h0_mem) (hcmul_m (-ε) _ h1mχyh_mem.2.1),
    sigmaFn_add_of_memLp Ss hU7 hV7 (hcmul_m e _ h1mχSd_mem.1) (hcmul_m e _ h1mχSd_mem.2.1),
    sigmaFn_add_of_memLp Ss hU6 hV6 (hcmul_m (-(2 * μ * ys.b + e)) _ h1mχF0_mem.1) (hcmul_m (-(2 * μ * ys.b + e)) _ h0_mem),
    sigmaFn_add_of_memLp Ss hU5 hV5 (hcmul_m (-c_v) _ h1mχFa_mem.1) (hcmul_m (-c_v) _ h1mχFa_mem.2.1),
    sigmaFn_add_of_memLp Ss hU4 hV4 (hcmul_m (-1) _ (hcmul_m ν _ hcommU_mem)) (hcmul_m (-1) _ hcommV_mem),
    sigmaFn_add_of_memLp Ss hU3 hV3 (hcmul_m (-μ) _ hVu_mem) (hcmul_m (-μ) _ h0_mem),
    sigmaFn_add_of_memLp Ss hU2 hV2 (hcmul_m ε _ h0_mem) (hcmul_m ε _ hyh_mem),
    sigmaFn_add_of_memLp Ss hU1 hV1 (hcmul_m (-e) _ hSdotU_mem) (hcmul_m (-e) _ hSdotV_mem),
    sigmaFn_add_of_memLp Ss hnu_mem hnv_mem (hcmul_m e _ hF0U_mem) (hcmul_m e _ h0_mem),
    sigmaFn_smul_of_memLp Ss e hF0U_mem h0_mem,
    sigmaFn_smul_of_memLp Ss (-e) hSdotU_mem hSdotV_mem,
    sigmaFn_smul_of_memLp Ss ε h0_mem hyh_mem,
    sigmaFn_smul_of_memLp Ss (-μ) hVu_mem h0_mem,
    sigmaFn_smul_of_memLp Ss (-1) (hcmul_m ν _ hcommU_mem) hcommV_mem,
    sigmaFn_smul_of_memLp Ss (-c_v) h1mχFa_mem.1 h1mχFa_mem.2.1,
    sigmaFn_smul_of_memLp Ss (-(2 * μ * ys.b + e)) h1mχF0_mem.1 h0_mem,
    sigmaFn_smul_of_memLp Ss e h1mχSd_mem.1 h1mχSd_mem.2.1,
    sigmaFn_smul_of_memLp Ss (-ε) h0_mem h1mχyh_mem.2.1]

/-- Extend the `|h'|` bound from `Ioo s₀ S` to `Icc s₀ S` by continuity and derive the
remaining 3 inequalities (`|c|`, `|b|`, `|c| + |h'|`). -/
lemma phase_finish_on_Icc {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hρ0 : (0 : ℝ) < ρ)
    {M₀ Ng Ncr Nh Nem : PosPoly} {tp : CoarseTubeParams}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ S : ℝ}
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S)
    (hH1 : ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S)
    (hH3 : ExactGaugeH3 PF ρ χ F T y s₀ S)
    (hTube : CoarseTube' PF ρ C χ M₀ tp F T y s₀ S)
    {βC βF βcr : ℝ}
    (ha_diff : ∀ β ≥ βC, DifferentiableAt ℝ (refA ν) β)
    (hμ_diff : ∀ β ≥ βC, DifferentiableAt ℝ (refMu ν) β)
    (hF : ∀ β ≥ βF, 0 < refA ν β ∧ 0 < refP ν β ∧ 0 < refMu ν β)
    (hcr_all : ∀ β (hβ : βmin ≤ β), βcr ≤ β →
      (∀ i ∈ centralModes, |(PF.five β hβ).pinCoeff i| ≤ Ncr.eval (refA ν β) / refP ν β))
    (hβC_all : ∀ s ∈ Icc s₀ S, βC ≤ y.β s)
    (hβF_all : ∀ s ∈ Icc s₀ S, βF ≤ y.β s)
    (hβcr_all : ∀ s ∈ Icc s₀ S, βcr ≤ y.β s)
    (hNgΔ_all : ∀ s ∈ Icc s₀ S, Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 / 32)
    (hhs_Ioo : ∀ s ∈ Ioo s₀ S,
      |derivWithin y.h (Icc s₀ S) s| ≤
        Nh.eval ((y.state s).a ν) * tp.CZ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
        (y.β s) ^ (-(1 / 4 : ℝ)) * (tp.CD.eval ((y.state s).a ν) + tp.Qstar.eval ((y.state s).a ν) + tp.K.eval ((y.state s).a ν)) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
        Nem.eval ((y.state s).a ν) * ((y.state s).speedE ν ρ + (y.state s).mu ν)) :
    let Nb : PosPoly := Ncr.add (PosPoly.const 1 one_pos)
    let Nς : PosPoly :=
      (PosPoly.linear 2 2 two_pos two_pos.le).add
        (((PosPoly.const 2 two_pos).mul Nh).add ((PosPoly.const 4 (by norm_num)).mul Nem))
    let ϑh : ℝ → ℝ := fun β => β ^ (-(1 / 4 : ℝ))
    ∀ s ∈ Icc s₀ S, ∀ _hβ : βmin ≤ y.β s,
      let ys := y.state s
      let a := ys.a ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      let e := ys.speedE ν ρ
      let μ := ys.mu ν
      let ε := ys.eps ν ρ
      let hs := derivWithin y.h (Icc s₀ S) s
      let c := y.cVelWithin ν s₀ S s
      |hs| ≤ Nh.eval a * tp.CZ.eval a * Δ +
        ϑh (y.β s) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ +
        Nem.eval a * (e + μ) ∧
      |c| ≤ 2 * a * |ys.b| + |hs| ∧
      |ys.b| ≤ (tp.K.eval a + Nb.eval a * tp.Qstar.eval a) * Δ ∧
      |c| + |hs| ≤ Nς.eval a *
        ((tp.CZ.eval a + (tp.K.eval a + Nb.eval a * tp.Qstar.eval a) + tp.CD.eval a) * Δ + ε) := by
  intro Nb Nς ϑh
  have hcont_a : ContinuousOn (fun s => (y.state s).a ν) (Icc s₀ S) := fun s hs =>
    (ha_diff (y.β s) (hβC_all s hs)).continuousAt.comp_continuousWithinAt (hctx.cont_β s hs)
  have hcont_μ : ContinuousOn (fun s => (y.state s).mu ν) (Icc s₀ S) := fun s hs =>
    (hμ_diff (y.β s) (hβC_all s hs)).continuousAt.comp_continuousWithinAt (hctx.cont_β s hs)
  have hcont_e : ContinuousOn (fun s => (y.state s).speedE ν ρ) (Icc s₀ S) := by
    have hcont_B : ContinuousOn (fun s => (y.state s).B ρ) (Icc s₀ S) := by
      refine ContinuousOn.rpow_const ?_ fun s hs => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one s hs))
        (mul_pos hρ0 (hctx.K_pos s hs))).ne'
      exact hctx.cont_β.div (continuousOn_const.mul hctx.cont_K) fun s hs => (mul_pos hρ0 (hctx.K_pos s hs)).ne'
    have hcont_Wdot : ContinuousOn (fun s => calWdot (y.β s)) (Icc s₀ S) := by
      unfold calWdot
      have hβne : ∀ s ∈ Icc s₀ S, y.β s ≠ 0 := fun s hs => (lt_trans zero_lt_one (hctx.β_gt_one s hs)).ne'
      have hlogne : ∀ s ∈ Icc s₀ S, Real.log (y.β s) ≠ 0 := fun s hs => (Real.log_pos (hctx.β_gt_one s hs)).ne'
      exact continuousOn_const.add (continuousOn_const.div (hctx.cont_β.log hβne) hlogne)
    have hcont_A : ContinuousOn (fun s => (y.state s).A) (Icc s₀ S) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hctx.cont_h)
    unfold ChartState.speedE chartSpeed
    exact (hcont_A.mul ((continuousOn_const.mul hcont_a).sub ((continuousOn_const.mul hcont_B).mul hcont_μ))).div
      ((continuousOn_const.mul hcont_B).sub hcont_Wdot) fun s hs => (sub_pos.mpr (hctx.denom_pos s hs)).ne'
  have hcont_Δ : ContinuousOn (fun s => deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) (Icc s₀ S) := by
    unfold deltaScale
    exact (M₀.continuous_eval.comp_continuousOn hcont_a).mul
      (hctx.cont_β.rpow_const fun s hs => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one s hs)).ne')
  have hcont_ϑ : ContinuousOn (fun s => ϑh (y.β s)) (Icc s₀ S) :=
    hctx.cont_β.rpow_const fun s hs => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one s hs)).ne'
  have hcont_rhs : ContinuousOn (fun s =>
      Nh.eval ((y.state s).a ν) * tp.CZ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
      ϑh (y.β s) * (tp.CD.eval ((y.state s).a ν) + tp.Qstar.eval ((y.state s).a ν) + tp.K.eval ((y.state s).a ν)) *
        deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
      Nem.eval ((y.state s).a ν) * ((y.state s).speedE ν ρ + (y.state s).mu ν)) (Icc s₀ S) :=
    ((((Nh.continuous_eval.comp_continuousOn hcont_a).mul (tp.CZ.continuous_eval.comp_continuousOn hcont_a)).mul hcont_Δ).add
      ((hcont_ϑ.mul (((tp.CD.continuous_eval.comp_continuousOn hcont_a).add
        (tp.Qstar.continuous_eval.comp_continuousOn hcont_a)).add (tp.K.continuous_eval.comp_continuousOn hcont_a))).mul hcont_Δ)).add
      ((Nem.continuous_eval.comp_continuousOn hcont_a).mul (hcont_e.add hcont_μ))
  intro s hs hβ
  have hhs_cc : |derivWithin y.h (Icc s₀ S) s| ≤
      Nh.eval ((y.state s).a ν) * tp.CZ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
      ϑh (y.β s) * (tp.CD.eval ((y.state s).a ν) + tp.Qstar.eval ((y.state s).a ν) + tp.K.eval ((y.state s).a ν)) *
        deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
      Nem.eval ((y.state s).a ν) * ((y.state s).speedE ν ρ + (y.state s).mu ν) := by
    have hs_cl : s ∈ closure (Ioo s₀ S) := by rwa [closure_Ioo hctx.s₀_lt_s₁.ne]
    have : NeBot (𝓝[Ioo s₀ S] s) := mem_closure_iff_nhdsWithin_neBot.mp hs_cl
    have htl : Tendsto (fun t => |derivWithin y.h (Icc s₀ S) t|) (𝓝[Ioo s₀ S] s)
        (𝓝 |derivWithin y.h (Icc s₀ S) s|) :=
      (hctx.continuousOn_hDeriv.abs s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
    have htr : Tendsto (fun t =>
        Nh.eval ((y.state t).a ν) * tp.CZ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) +
        ϑh (y.β t) * (tp.CD.eval ((y.state t).a ν) + tp.Qstar.eval ((y.state t).a ν) + tp.K.eval ((y.state t).a ν)) *
          deltaScale M₀ ρ ((y.state t).a ν) (y.β t) +
        Nem.eval ((y.state t).a ν) * ((y.state t).speedE ν ρ + (y.state t).mu ν)) (𝓝[Ioo s₀ S] s)
        (𝓝 (Nh.eval ((y.state s).a ν) * tp.CZ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
        ϑh (y.β s) * (tp.CD.eval ((y.state s).a ν) + tp.Qstar.eval ((y.state s).a ν) + tp.K.eval ((y.state s).a ν)) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
        Nem.eval ((y.state s).a ν) * ((y.state s).speedE ν ρ + (y.state s).mu ν))) :=
      (hcont_rhs s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
    exact le_of_tendsto_of_tendsto htl htr (eventually_nhdsWithin_of_forall hhs_Ioo)
  -- Local shorthands at `s ∈ Icc s₀ S` for the 3 remaining inequalities
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set e := ys.speedE ν ρ
  set μ := refMu ν β
  set ε := ys.eps ν ρ
  set Δ := deltaScale M₀ ρ a β
  set hs_v := derivWithin y.h (Icc s₀ S) s
  set c_v := y.cVelWithin ν s₀ S s
  have hβF_s : βF ≤ β := hβF_all s hs
  have hβcr_s : βcr ≤ β := hβcr_all s hs
  have hys_β : ys.β = β := rfl
  have hFs := hF β hβF_s
  have ha_pos : 0 < a := hFs.1
  have hP_pos : 0 < P := hFs.2.1
  have hβ_pos : 0 < β := lt_trans zero_lt_one (hctx.β_gt_one s hs)
  have hβ1 : 1 ≤ β := (hctx.β_gt_one s hs).le
  have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos hβ_pos _)
  have hμ_pos : 0 < μ := hFs.2.2
  have he_nn : 0 ≤ e := (hH1 s hs).2.2.1
  have hc_bd : |c_v| ≤ 2 * a * |ys.b| + |hs_v| := by
    have hc_eq : c_v = 2 * a * ys.b - hs_v := rfl
    rw [hc_eq]
    calc |2 * a * ys.b - hs_v| ≤ |2 * a * ys.b| + |hs_v| := abs_sub _ _
      _ = 2 * a * |ys.b| + |hs_v| := by rw [abs_mul, abs_mul, abs_two, abs_of_pos ha_pos]
  have hb_bd : |ys.b| ≤ (tp.K.eval a + Nb.eval a * tp.Qstar.eval a) * Δ := by
    obtain ⟨_, _, _, _, hk_le, _, hQ_le, _⟩ := hTube s hs hβ
    change |y.k s| ≤ tp.K.eval a * Δ at hk_le
    change |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ tp.Qstar.eval a * P * Δ at hQ_le
    have hcw_le : |(PF.five β hβ).pinCoeff .weak| ≤ Ncr.eval a / P := hcr_all β hβ hβcr_s .weak (by simp [centralModes])
    have hca_le : |(PF.five β hβ).pinCoeff .amp| ≤ Ncr.eval a / P := hcr_all β hβ hβcr_s .amp (by simp [centralModes])
    have hg0 := hH3.2.1 s hs hβ
    change ys.b - y.k s - ((PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
        (PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp) = 0 at hg0
    have hbeq : ys.b = y.k s + (PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
        (PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp := by linarith only [hg0]
    rw [hbeq]
    have htri : |y.k s + (PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
        (PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| ≤
        |y.k s| + |(PF.five β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
        |(PF.five β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| := by
      have h1 : |y.k s + (PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
          (PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| ≤
          |y.k s| + |(PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak| +
          |(PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rwa [abs_mul, abs_mul] at h1
    have hmod : |(PF.five β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
        |(PF.five β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| ≤ Ncr.eval a * tp.Qstar.eval a * Δ := by
      have h1 : |(PF.five β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
          |(PF.five β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| ≤
          (Ncr.eval a / P) * (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := by
        have hA := mul_le_mul_of_nonneg_right hcw_le (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
        have hB := mul_le_mul_of_nonneg_right hca_le (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
        linarith only [hA, hB]
      calc |(PF.five β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
            |(PF.five β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp|
          ≤ (Ncr.eval a / P) * (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := h1
        _ ≤ (Ncr.eval a / P) * (tp.Qstar.eval a * P * Δ) :=
            mul_le_mul_of_nonneg_left hQ_le (div_nonneg (Ncr.eval_nonneg ha_pos.le) hP_pos.le)
        _ = Ncr.eval a * tp.Qstar.eval a * Δ := by field_simp [hP_pos.ne']
    have hNb_eval : Nb.eval a = Ncr.eval a + 1 := by dsimp only [Nb]; simp [PosPoly.eval_add, PosPoly.eval_const]
    rw [hNb_eval]
    have hQΔ_nn : 0 ≤ tp.Qstar.eval a * Δ := mul_nonneg (tp.Qstar.eval_nonneg ha_pos.le) hΔ_pos.le
    linarith only [htri, hk_le, hmod, hQΔ_nn]
  have hc_hs_bd : |c_v| + |hs_v| ≤
      Nς.eval a * ((tp.CZ.eval a + (tp.K.eval a + Nb.eval a * tp.Qstar.eval a) + tp.CD.eval a) * Δ + ε) := by
    set Kb := tp.K.eval a + Nb.eval a * tp.Qstar.eval a
    set ς := (tp.CZ.eval a + Kb + tp.CD.eval a) * Δ + ε
    have hNb_ge1 : 1 ≤ Nb.eval a := by dsimp only [Nb]; simp [PosPoly.eval_add, PosPoly.eval_const]; exact Ncr.eval_nonneg ha_pos.le
    have hKb_nn : 0 ≤ Kb := by dsimp only [Kb]; have := tp.K.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; positivity
    have hA_lo : 1 / 2 ≤ ys.A := by
      have hNgΔ : Ng.eval a * Δ ≤ 1 / 32 := hNgΔ_all s hs
      have hh_abs : |y.h s| ≤ 1 / 8 := by
        have h1 := (hH1 s hs).2.2.2.2
        change |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ S) s| ≤ Ng.eval a * Δ at h1
        linarith only [h1, hNgΔ, abs_nonneg ys.b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
      unfold ChartState.A
      have h1 : -(1 / 4 : ℝ) ≤ 2 * y.h s := by linarith only [(abs_le.mp hh_abs).1]
      have h2 : -(1 / 4 : ℝ) + 1 ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
      exact (by norm_num : (1 / 2 : ℝ) ≤ -(1 / 4 : ℝ) + 1).trans (h2.trans (Real.exp_le_exp.mpr h1))
    have hem_2ε : e + μ ≤ 2 * ε := by
      change e + μ ≤ 2 * (e + ys.A * μ); nlinarith only [hA_lo, he_nn, hμ_pos]
    have hε_nn : 0 ≤ ε := by unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ_pos.le)
    have hϑ1 : ϑh β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
    have hsum_le_Kb : tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a ≤ tp.CZ.eval a + Kb + tp.CD.eval a := by
      dsimp only [Kb]; have := tp.CZ.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
      nlinarith only [this, tp.CZ.eval_nonneg ha_pos.le, hNb_ge1]
    have hCZ_le_ς : tp.CZ.eval a * Δ ≤ ς := by
      dsimp only [ς]; have := tp.CD.eval_nonneg ha_pos.le; nlinarith only [hKb_nn, this, hΔ_pos, hε_nn]
    have hKb_le_ς : Kb * Δ ≤ ς := by
      dsimp only [ς]; have := tp.CZ.eval_nonneg ha_pos.le; have := tp.CD.eval_nonneg ha_pos.le
      nlinarith only [this, tp.CZ.eval_nonneg ha_pos.le, hΔ_pos, hε_nn]
    have hϑ_le_ς : ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ ≤ ς := by
      have h1 : ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ ≤
          1 * (tp.CZ.eval a + Kb + tp.CD.eval a) * Δ := by
        have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul hϑ1 hsum_le_Kb (by positivity) zero_le_one) hΔ_pos.le
      dsimp only [ς]; linarith only [h1, hε_nn]
    have hhs_ς : |hs_v| ≤ (Nh.eval a + 2 * Nem.eval a + 1) * ς := by
      change |hs_v| ≤ Nh.eval a * tp.CZ.eval a * Δ +
        ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ + Nem.eval a * (e + μ) at hhs_cc
      have h1 := mul_le_mul_of_nonneg_left hCZ_le_ς (Nh.eval_nonneg ha_pos.le)
      have h2 : Nem.eval a * (e + μ) ≤ 2 * Nem.eval a * ς := by
        have hA : e + μ ≤ 2 * ς := by
          have : ε ≤ ς := by dsimp only [ς]; have := tp.CZ.eval_nonneg ha_pos.le; have := tp.CD.eval_nonneg ha_pos.le; nlinarith only [hKb_nn, this, tp.CZ.eval_nonneg ha_pos.le, hΔ_pos]
          linarith only [hem_2ε, this]
        have := mul_le_mul_of_nonneg_left hA (Nem.eval_nonneg ha_pos.le)
        linarith only [this]
      linarith only [hhs_cc, h1, hϑ_le_ς, h2]
    have hNς_eval : Nς.eval a = 2 + 2 * a + (2 * Nh.eval a + 4 * Nem.eval a) := by
      dsimp only [Nς]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear]
    rw [hNς_eval]
    have h2ab : 2 * a * |ys.b| ≤ 2 * a * ς := by
      have h1 : |ys.b| ≤ ς := hb_bd.trans hKb_le_ς
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [hc_bd, h2ab, hhs_ς]
  exact ⟨hhs_cc, hc_bd, hb_bd, hc_hs_bd⟩


/-- Purely algebraic exponential-tail comparison for Piece 10 (diffusion commutator vs `e + μ`). -/
lemma phase_comm_numeric_bound {a P β Xi Cstar Cχ R C_B p ncr nn : ℝ}
    (ha1 : 1 ≤ a) (ha5 : 5 ≤ a) (hP1 : 1 ≤ P) (hβ_pos : 0 < β) (hβ1 : 1 ≤ β)
    (hlogβ_le_a : Real.log β ≤ a) (hXi_ge4 : 4 ≤ Xi)
    (hCstar : 0 < Cstar) (hCχ_pos : 0 < Cχ) (hR0 : 0 < R) (hCB_pos : 0 < C_B)
    (hp1 : 1 < p) (hp_le2 : p ≤ 2) (hncr : 0 ≤ ncr) (hnn : 0 ≤ nn)
    (hQc : 2 * p * C_B * 10 ^ 16 * Cχ * (R ^ 2 + R) * (Cstar + 1) *
      ((a + 1) ^ 2 * (ncr ^ 2 * (nn + 2))) * β ^ (-2 : ℝ) ≤ 1 / 2) :
    let MZ := 2 * Cstar * a * 10 ^ 4 * (1 + 2 * Xi) + (nn + 2)
    80 * ncr ^ 2 / P * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) ≤
      a / (2 * p * C_B) * β ^ (-p) := by
  intro MZ
  have ha_pos : 0 < a := by linarith only [ha1]
  have hP_pos : 0 < P := by linarith only [hP1]
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hMZ_le : MZ ≤ 2 * 10 ^ 4 * (Cstar + 1) * a * (nn + 2) * (1 + 2 * Xi) := by
    dsimp only [MZ]
    have h1 : 2 * Cstar * a * 10 ^ 4 * (1 + 2 * Xi) ≤ 2 * 10 ^ 4 * (Cstar + 1) * a * (nn + 2) * (1 + 2 * Xi) / 2 := by
      have hA : Cstar ≤ Cstar + 1 := by linarith only []
      have hB : (2 : ℝ) ≤ nn + 2 := by linarith only [hnn]
      have hpos : 0 ≤ 10 ^ 4 * a * (1 + 2 * Xi) := by positivity
      have hAB : 2 * Cstar ≤ (Cstar + 1) * (nn + 2) := by nlinarith only [hA, hB, hCstar]
      have := mul_le_mul_of_nonneg_right hAB hpos
      linarith only [this]
    have h2 : nn + 2 ≤ 10 ^ 4 * (Cstar + 1) * a * (nn + 2) * (1 + 2 * Xi) := by
      have hA : (1 : ℝ) ≤ 10 ^ 4 * (Cstar + 1) * a * (1 + 2 * Xi) := by
        have h1' : (1 : ℝ) ≤ Cstar + 1 := by linarith only [hCstar]
        have h2' : (1 : ℝ) ≤ 1 + 2 * Xi := by linarith only [hXi_ge4]
        have h1a : (1 : ℝ) ≤ (Cstar + 1) * a := by nlinarith only [h1', ha1]
        nlinarith only [h1a, h2']
      have := mul_le_mul_of_nonneg_right hA (by linarith only [hnn] : 0 ≤ nn + 2)
      linarith only [this]
    linarith only [h1, h2]
  have hXi8_exp : (1 + 2 * Xi) ^ 8 * Real.exp (-(a * Xi ^ 2 / 2)) ≤ 3 * 10 ^ 8 * β ^ (-4 : ℝ) := by
    have h1 : (1 + 2 * Xi) ^ 8 ≤ (3 * Xi) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith only [hXi_ge4]) 8
    have hXi8 : Xi ^ 8 ≤ 40320 * Real.exp Xi := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hXi_ge4] : 0 ≤ Xi) 9
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hpos : 0 ≤ 1 + Xi + Xi ^ 2 / 2 + Xi ^ 3 / 6 + Xi ^ 4 / 24 + Xi ^ 5 / 120 + Xi ^ 6 / 720 + Xi ^ 7 / 5040 := by
        have : 0 ≤ Xi := by linarith only [hXi_ge4]
        positivity
      linarith only [hsum, hpos]
    have hexp_split : Real.exp (-(a * Xi ^ 2 / 2)) ≤ Real.exp (-Xi) * Real.exp (-(4 * a)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hXi2 : 16 ≤ Xi ^ 2 := by nlinarith only [hXi_ge4]
      have hA : 4 * Xi ≤ a * Xi ^ 2 / 4 := by
        have hXi_a : 16 * Xi ≤ a * Xi ^ 2 := by
          have h1' : 4 * Xi ≤ Xi ^ 2 := by nlinarith only [hXi_ge4]
          nlinarith only [ha5, h1', hXi_ge4]
        linarith only [hXi_a]
      have hB : 4 * a ≤ a * Xi ^ 2 / 4 := by nlinarith only [ha5, hXi2]
      linarith only [hA, hB, hXi_ge4]
    have hβ4 : Real.exp (-(4 * a)) ≤ β ^ (-4 : ℝ) := by
      rw [Real.rpow_def_of_pos hβ_pos]; apply Real.exp_le_exp.mpr; linarith only [hlogβ_le_a]
    have hcancel : Real.exp Xi * Real.exp (-Xi) = 1 := by rw [← Real.exp_add]; simp
    calc (1 + 2 * Xi) ^ 8 * Real.exp (-(a * Xi ^ 2 / 2))
        ≤ (3 ^ 8 * (40320 * Real.exp Xi)) * (Real.exp (-Xi) * Real.exp (-(4 * a))) := by
          have hA : (1 + 2 * Xi) ^ 8 ≤ 3 ^ 8 * (40320 * Real.exp Xi) :=
            h1.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hXi8 (by positivity))
          exact mul_le_mul hA hexp_split (Real.exp_pos _).le (by positivity)
      _ = (3 ^ 8 * 40320) * (Real.exp Xi * Real.exp (-Xi)) * Real.exp (-(4 * a)) := by ring
      _ = (3 ^ 8 * 40320) * Real.exp (-(4 * a)) := by rw [hcancel, mul_one]
      _ ≤ (3 ^ 8 * 40320) * β ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hβ4 (by norm_num)
      _ ≤ 3 * 10 ^ 8 * β ^ (-4 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hβ_pos.le _)
  have hβ4_split : β ^ (-4 : ℝ) ≤ β ^ (-2 : ℝ) * β ^ (-p) := by
    rw [← Real.rpow_add hβ_pos]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp_le2])
  have h1 : 80 * ncr ^ 2 / P * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) ≤
      (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
        (a ^ 2 * ncr ^ 2 * (nn + 2)) * β ^ (-4 : ℝ) := by
    have hP_inv : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
    have hMZ_nn : 0 ≤ MZ := by dsimp only [MZ]; positivity
    calc 80 * ncr ^ 2 / P * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2))
        ≤ 80 * ncr ^ 2 * 1 * (2 * 10 ^ 4 * (Cstar + 1) * a * (nn + 2) * (1 + 2 * Xi)) *
            Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := by
          rw [div_eq_mul_inv]; gcongr
      _ = (80 * 2 * 10 ^ 4) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
            (a ^ 2 * ncr ^ 2 * (nn + 2)) * ((1 + 2 * Xi) ^ 8 * Real.exp (-(a * Xi ^ 2 / 2))) := by ring
      _ ≤ (80 * 2 * 10 ^ 4) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
            (a ^ 2 * ncr ^ 2 * (nn + 2)) * (3 * 10 ^ 8 * β ^ (-4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hXi8_exp (by positivity)
      _ = (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
            (a ^ 2 * ncr ^ 2 * (nn + 2)) * β ^ (-4 : ℝ) := by ring
  have h2 : (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
      (a ^ 2 * ncr ^ 2 * (nn + 2)) * β ^ (-2 : ℝ) ≤ a / (2 * p * C_B) := by
    rw [le_div_iff₀ (by positivity)]
    have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
    have hnum : (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8 : ℝ) ≤ 10 ^ 16 := by norm_num
    have hprod : ((80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
        (a ^ 2 * ncr ^ 2 * (nn + 2)) * β ^ (-2 : ℝ)) * (2 * p * C_B) ≤
        2 * p * C_B * 10 ^ 16 * Cχ * (R ^ 2 + R) * (Cstar + 1) *
          ((a + 1) ^ 2 * (ncr ^ 2 * (nn + 2))) * β ^ (-2 : ℝ) := by
      have hA : (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * a ^ 2 ≤ 10 ^ 16 * (a + 1) ^ 2 :=
        mul_le_mul hnum ha2 (sq_nonneg a) (by norm_num)
      have hpos : 0 ≤ 2 * p * C_B * Cχ * (R ^ 2 + R) * (Cstar + 1) * (ncr ^ 2 * (nn + 2)) * β ^ (-2 : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right hA hpos
      linarith only [this]
    linarith only [hprod, hQc, ha1]
  calc 80 * ncr ^ 2 / P * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2))
      ≤ (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
          (a ^ 2 * ncr ^ 2 * (nn + 2)) * β ^ (-4 : ℝ) := h1
    _ ≤ (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
          (a ^ 2 * ncr ^ 2 * (nn + 2)) * (β ^ (-2 : ℝ) * β ^ (-p)) :=
        mul_le_mul_of_nonneg_left hβ4_split (by positivity)
    _ = ((80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (R ^ 2 + R) * (Cstar + 1) *
          (a ^ 2 * ncr ^ 2 * (nn + 2)) * β ^ (-2 : ℝ)) * β ^ (-p) := by ring
    _ ≤ (a / (2 * p * C_B)) * β ^ (-p) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hβ_pos.le _)

/-- Purely algebraic 11-term triangle inequality & factor-of-2 absorption for `|hs_v|`. -/
lemma phase_combine_abs11 {hs_v B_eff t1 t2 t3 t4 t5 t6 t7 t8 p1 p2 p3 p4 p5 p6 t10 t11
    Cpin cz ϑ cd qst k Δ ncr nprof e μ : ℝ}
    (hBeff_ge : 1 / 2 ≤ B_eff)
    (hBeff_eq : hs_v * B_eff =
      t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + (p1 + p2 + p3 + p4 + p5 + p6) + t10 + t11)
    (h1 : |t1| ≤ Cpin * cz * Δ)
    (h2 : |t2| ≤ (ϑ / 16) * (cd + qst + k) * Δ)
    (h3 : |t3| ≤ (ϑ / 16) * (cd + qst + k) * Δ)
    (h4 : |t4| ≤ (ϑ / 16) * (cd + qst + k) * Δ)
    (h5 : |t5| ≤ (ϑ / 16) * (cd + qst + k) * Δ)
    (h6 : |t6| ≤ (ϑ / 16) * (cd + qst + k) * Δ)
    (h7 : |t7| ≤ 1 * (e + μ))
    (h8 : |t8| ≤ 1 * (e + μ))
    (h9 : |p1| + |p2| + |p3| + |p4| + |p5| + |p6| ≤ 28 * ncr ^ 2 * nprof * (e + μ))
    (h10 : |t10| ≤ 1 * (e + μ))
    (h11 : |t11| ≤ 1 * (e + μ))
    (hpos1 : 0 ≤ cz * Δ) (hpos2 : 0 ≤ ϑ * (cd + qst + k) * Δ)
    (hpos3 : 0 ≤ ncr ^ 2 * nprof * (e + μ)) (hpos4 : 0 ≤ e + μ) :
    |hs_v| ≤ (2 * Cpin + 1) * cz * Δ + ϑ * (cd + qst + k) * Δ +
      (64 * (ncr ^ 2 * nprof) + 16) * (e + μ) := by
  have htri_p : |p1 + p2 + p3 + p4 + p5 + p6| ≤ |p1| + |p2| + |p3| + |p4| + |p5| + |p6| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl))
      le_rfl)) le_rfl)
  have htri : |t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + (p1 + p2 + p3 + p4 + p5 + p6) + t10 + t11| ≤
      |t1| + |t2| + |t3| + |t4| + |t5| + |t6| + |t7| + |t8| +
      |p1 + p2 + p3 + p4 + p5 + p6| + |t10| + |t11| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl))
      le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  have habs_rhs : |hs_v * B_eff| ≤
      Cpin * cz * Δ + (5 / 16 : ℝ) * ϑ * (cd + qst + k) * Δ + (28 * ncr ^ 2 * nprof + 4) * (e + μ) := by
    rw [hBeff_eq]; linarith only [htri, htri_p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hhs_le2 : |hs_v| ≤ 2 * |hs_v * B_eff| := by
    rw [abs_mul, abs_of_pos (by linarith only [hBeff_ge] : 0 < B_eff)]
    nlinarith only [hBeff_ge, abs_nonneg hs_v]
  linarith only [hhs_le2, habs_rhs, hpos1, hpos2, hpos3, hpos4]

end ThermoBlowup.Dyn.Final.A
