/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 4b1): Forward Closure of Ambient Norms (`#58 uc8:ambient` [D4 PRIORITY])

Delivers:
- `#58` **[D4 PRIORITY]** `uc8_ambient_of` (`DynStmtR5.uc8_ambient_statement'`, UNCHANGED,
  paper line 28759), proving `(uc8:closeY)`, `(uc8:closeX)` with `NX = 1`, and
  `(check:strictfield)` with `(Nf, NX)` strictly independent of `(M₀, Ng, Nδ, Nn, Ninit, Cstar,
  S0, Ccap, H', sp)`, chaining:
  - `#41 uc8_pinned_of`, `#46 uc8_fast_of`, `#47 uc8_exactODE_of`, `#54 uc8_trick_of`,
    `#55 uc8_fastcol_of`, `#56 uc8_initial_uniform`, `#57 ct17_causal_of`,
  - `chart_path_growth_bounds`, `chart_path_absorption`,
  - `fimiv7_spectral_statement'`, `fimiv7_identification_statement'`, `fimiv7_interior_statement'`,
    `fimiv7_unstableODE_statement'`,
  - `Need.frozenallv4_five`, `Need.fasttransferv4_contour`, `Need.profile_H1_H9_Q`,
    `Need.unstableparamv4_rows`, `Need.uc8_pairings_PF`, `Need.ct17_transfer_and_moments`,
  - and the single literal Part IV predicate `Need.trajsourcev6_sharpX PF ρ C χ` (sharp `X²`
    causal source table `trajsourcev6:differenceX` / `ambientkernelv4:rawprep` / `allpairv4:absorption`
    and classical-solution continuity on `[s₀, s₁]`, `rc9:reg`).
-/
import ThermoBlowup.DynVIIB4a2
import ThermoBlowup.DynVIIB4b2

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff Pointwise
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Literal Part IV predicate `Need.trajsourcev6_sharpX` -/

namespace Need

/-- **Parts III–IV sharp `X²` causal interior estimate and classical-solution continuity on `[s₀, s₁]`**
(`trajsourcev6:differenceX`, `ambientkernelv4:rawprep`, `ambientkernelv4:k`, `allpairv4:absorption`,
`rc9:reg`, paper lines 28811–28865).

1. On `s ∈ Ioo s₀ s₁`, the causal Duhamel integral `intOut = ∫_{s₀}^s K_s^-(s - t) F_t dt` lies in
   `R10.pairFormDomain Ds.ha` and satisfies the sharp `X²` causal source table bound at scale
   `calS = Δ + P Δ²`.
2. Along a classical `ChartCtx` trajectory satisfying `(H3)` and `SharpTube'`, the filtered field
   `(Wu, Wv)` is continuous on `[0, ∞)` and lies in `R10.pairFormDomain Ds.ha` with `ouRep = (Wu, Wv)`
   on `Ioo s₀ s₁`, and the ambient norms `y0FnNorm(Wu, Wv)`, `x2Norm(Wu, Wv)`, `x2Norm(Ru, Rv)`,
   and `derivWithin y.k (Icc s₀ s₁)` are continuous on the closed interval `Icc s₀ s₁`. -/
def trajsourcev6_sharpX {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
    ∃ (Nsharp : PosPoly) (βsharp : ℝ), βmin ≤ βsharp ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βsharp ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
        CutResSmallOn ν ρ C χ H' F T y (Icc s₀ s₁) s₀ s₁ →
        ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
        SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
        (∀ s ∈ Ioo s₀ s₁, ∀ hβs : βmin ≤ y.β s,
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
          let Wu := ys.filtWu PF ρ χ F T hβs
          let Wv := ys.filtWv PF ρ χ F T hβs
          let WX : H2Space as :=
            (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
          R10.pairFormDomain Ds.ha intOut.1 ∧
          Js * ‖intOut.1‖ ≤
            Nsharp.eval as *
              (Ps ^ (-(1 / 2 : ℝ)) + Ps ^ (pExp ρ - 2) + (es + μs) * √Ps + μs +
                Ps ^ (-H') / calS) * sp.frakC as * calS ∧
          ContinuousOn Wu (Ici 0) ∧ ContinuousOn Wv (Ici 0) ∧
          R10.pairFormDomain Ds.ha WX ∧
          (∀ x ≥ 0, ouRep Ds.ha WX.1 x = (Wu x : ℂ) ∧ ouRep Ds.ha WX.2 x = (Wv x : ℂ))) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
            ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ)
            ((y.state s).filtWv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ)
            ((y.state s).remRv PF ρ χ F T hβ) else 0) (Icc s₀ s₁) ∧
        ContinuousOn (fun s => derivWithin y.k (Icc s₀ s₁) s) (Icc s₀ s₁)

end Need

/-! ### 2. Functional-Analytic, Negligible-Field, and Algebraic Helpers -/

section AmbientHelpers

/-- Exact identity `S.ellCLM (toLpOU u, toLpOU v) = (pinFnAt wPin ν β u v : ℂ)` when `v ∈ L²(ouMeasure a)`. -/
private lemma ellCLM_toLpOU_eq_pinFnAt {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) {u v : ℝ → ℝ}
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    S.ellCLM (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))) =
      (pinFnAt wPin ν β u v : ℂ) := by
  unfold FiveModeData.ellCLM R10.pinCLM R10.pinRawCLM pinFnAt pinRaw R10.toLpOU
  simp only [dite_eq_left, hv, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  rw [L2.inner_def]
  have h1 : (fun x => inner ℂ (((R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1).toLp
      (R10.pinWeight a wPin (refP ν β)) : HSpace a) x) ((hv.toLp (fun x => (v x : ℂ)) : HSpace a) x))
      =ᵐ[ouMeasure a]
      fun x => starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ) := by
    filter_upwards [(R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1).coeFn_toLp,
      hv.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  rw [integral_congr_ae h1, integral_ouMeasure a]
  have h2 : (∫ x in Ioi (0 : ℝ), ouW a x • (starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ))) =
      ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
    have hfun : (fun x => ouW a x • (starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ))) =
        fun x => ((wPin (innerC0 + refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
      funext x
      simp only [R10.pinWeight, Complex.conj_ofReal, Complex.real_smul]
      have hne : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
      push_cast; field_simp
    rw [hfun]
    exact integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
  rw [h2]; push_cast; ring

/-- Monotonicity of `MemLp f 2 (ouMeasure a)` as `a` increases (`ouW a₂ x ≤ ouW a₁ x`). -/
private lemma memLp_ouMeasure_of_le {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂) {f : ℝ → ℂ}
    (hf : MemLp f 2 (ouMeasure a₁)) : MemLp f 2 (ouMeasure a₂) :=
  hf.mono_measure <| withDensity_mono <| Eventually.of_forall fun x => by
    dsimp only
    rw [ouW_eq_exp, ouW_eq_exp]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hle, sq_nonneg x]))

/-- Polynomial-growth continuous real functions on `[0, ∞)` belong to `L²(ouMeasure a)`. -/
private lemma memLp_of_contOn_poly {a M : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (ha : 0 < a) (_hM : 0 ≤ M) (hcont : ContinuousOn f (Ici 0))
    (hbd : ∀ x ≥ 0, |f x| ≤ M * (1 + x) ^ k) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  have hmeas : AEStronglyMeasurable (fun x => (f x : ℂ)) (ouMeasure a) := by
    unfold ouMeasure
    exact ((Complex.continuous_ofReal.comp_continuousOn (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hpg : PolyGrowth (fun x => (f x) ^ 2) := ⟨M ^ 2, 2 * k, fun x hx => by
    have h1 := hbd x hx
    rw [abs_of_nonneg (sq_nonneg _), pow_mul]
    calc (f x) ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ (M * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 2 * ((1 + x) ^ k) ^ 2 := mul_pow _ _ _
      _ = M ^ 2 * ((1 + x) ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm k 2]⟩
  have hi := hpg.integrableOn ha (hcont.pow 2)
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
  rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_exp]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold gw; ring

/-- `S.phiU j` and `S.phiV j` are continuous on `[0, ∞)` for every mode `j`. -/
private lemma phi_continuousOn {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    ContinuousOn (S.phiU j) (Ici 0) ∧ ContinuousOn (S.phiV j) (Ici 0) := by
  have hfd := R10.pairFormDomain.of_ouDomain (S.phi j).2
  constructor
  · exact (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfd.1).1).congr fun x hx => by
      simp [FiveModeData.phiU, abs_of_nonneg (mem_Ici.mp hx)]
  · exact (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfd.2).1).congr fun x hx => by
      simp [FiveModeData.phiV, abs_of_nonneg (mem_Ici.mp hx)]

/-- Exact identity `(P : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ)` for
`j ∈ unstableModes`. -/
private lemma ellCLM_PhiAug_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j : ModeIdx} (hP_pos : 0 < refP ν β)
    (hlam_pos : 0 < S.eig j) (hFaV : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a)) :
    (refP ν β : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ) := by
  have hphi_eq : (S.phi j : H2Space a) =
      (R10.toLpOU a (fun x => (S.phiU j x : ℂ)), R10.toLpOU a (fun x => (S.phiV j x : ℂ))) :=
    pair_eq_toLpOU_of_real D.ha (R10.pairFormDomain.of_ouDomain (S.phi j).2) (S.hphi_real j)
  have hell_phi : S.ellCLM (S.phi j : H2Space a) = (S.pinCoeff j : ℂ) := by
    rw [hphi_eq, ellCLM_toLpOU_eq_pinFnAt S (phi_memLp_of_five S j).2, ← pinCoeff_eq_pinFnAt S j]
  have hell_Fa : S.ellCLM (refColAt ν β a) = 1 := by
    change S.ellCLM (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)), R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) = 1
    rw [ellCLM_toLpOU_eq_pinFnAt S hFaV, pinFnAt_refFa_eq_one S S.hnorm_frame1, Complex.ofReal_one]
  change (refP ν β : ℂ) * S.ellCLM ((S.phi j : H2Space a) - ((S.kMode j : ℝ) : ℂ) • refColAt ν β a) = _
  rw [map_sub, map_smul, smul_eq_mul, hell_phi, hell_Fa, mul_one]
  have hden : S.eig j + refP ν β ≠ 0 := (add_pos hlam_pos hP_pos).ne'
  have hr : refP ν β * (S.pinCoeff j - S.kMode j) = S.eig j * S.kMode j := by
    unfold FiveModeData.kMode; field_simp [hden]; ring
  exact_mod_cast hr

/-- Six-term triangle inequality for `R10.y0C2Norm` on `W = u_init + u_int + (u1 + u2 + uf)` and
`d_W = d_init + d_int + d_eps + (d1 + d2 + df)`. -/
private lemma ambient_y0C2_split {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile}
    (hP : 0 < P)
    {W u_init u_int u1 u2 uf : AugSpace a} {d_W d_init d_int d_eps d1 d2 df : ℂ}
    (hW : W = u_init + u_int + (u1 + u2 + uf))
    (hd : d_W = d_init + d_int + d_eps + (d1 + d2 + df))
    (hdom_init : R10.pairFormDomain ha u_init.1)
    (hdom_int : R10.pairFormDomain ha u_int.1)
    (hdom1 : R10.pairFormDomain ha u1.1)
    (hdom2 : R10.pairFormDomain ha u2.1)
    (hdomf : R10.pairFormDomain ha uf.1) :
    R10.y0C2Norm ha Pr P M (W.1, W.2, d_W) ≤
      R10.y0C2Norm ha Pr P M (u_init.1, u_init.2, d_init) +
      R10.y0C2Norm ha Pr P M (u_int.1, u_int.2, d_int) +
      ‖d_eps‖ +
      R10.y0C2Norm ha Pr P M (u1.1, u1.2, d1) +
      R10.y0C2Norm ha Pr P M (u2.1, u2.2, d2) +
      R10.y0C2Norm ha Pr P M (uf.1, uf.2, df) := by
  have hdom12 : R10.pairFormDomain ha (u1.1 + u2.1) := hdom1.add hdom2
  have hdom12f : R10.pairFormDomain ha (u1.1 + u2.1 + uf.1) := hdom12.add hdomf
  have hdom_ii : R10.pairFormDomain ha (u_init.1 + u_int.1) := hdom_init.add hdom_int
  have hW1 : W.1 = (u_init.1 + u_int.1) + (u1.1 + u2.1 + uf.1) := by rw [hW]; rfl
  have hW2 : W.2 = (u_init.2 + u_int.2) + (u1.2 + u2.2 + uf.2) := by rw [hW]; rfl
  have hy1 : R10.y0Norm ha Pr P M W.1 ≤
      R10.y0Norm ha Pr P M u_init.1 + R10.y0Norm ha Pr P M u_int.1 +
      R10.y0Norm ha Pr P M u1.1 + R10.y0Norm ha Pr P M u2.1 + R10.y0Norm ha Pr P M uf.1 := by
    rw [hW1]
    have t1 := R10.y0Norm_add_le (Pr := Pr) (M := M) hP hdom_ii hdom12f
    have t2 := R10.y0Norm_add_le (Pr := Pr) (M := M) hP hdom_init hdom_int
    have t3 := R10.y0Norm_add_le (Pr := Pr) (M := M) hP hdom12 hdomf
    have t4 := R10.y0Norm_add_le (Pr := Pr) (M := M) hP hdom1 hdom2
    linarith only [t1, t2, t3, t4]
  have hk : ‖W.2‖ ≤ ‖u_init.2‖ + ‖u_int.2‖ + ‖u1.2‖ + ‖u2.2‖ + ‖uf.2‖ := by
    rw [hW2]
    have t1 := norm_add_le (u_init.2 + u_int.2) (u1.2 + u2.2 + uf.2)
    have t2 := norm_add_le u_init.2 u_int.2
    have t3 := norm_add_le (u1.2 + u2.2) uf.2
    have t4 := norm_add_le u1.2 u2.2
    linarith only [t1, t2, t3, t4]
  have hd_le : ‖d_W‖ ≤ ‖d_init‖ + ‖d_int‖ + ‖d_eps‖ + ‖d1‖ + ‖d2‖ + ‖df‖ := by
    rw [hd]
    have t1 := norm_add_le (d_init + d_int + d_eps) (d1 + d2 + df)
    have t2 := norm_add_le (d_init + d_int) d_eps
    have t3 := norm_add_le d_init d_int
    have t4 := norm_add_le (d1 + d2) df
    have t5 := norm_add_le d1 d2
    linarith only [t1, t2, t3, t4, t5]
  unfold R10.y0C2Norm
  linarith only [hy1, hk, hd_le]

/-- Linearity of a `CLM` on a 5-term linear combination in `AugSpace a`. -/
private lemma clm_lin5 {a : ℝ} (L : AugSpace a →L[ℂ] AugSpace a)
    (c1 c2 cf cκ : ℂ) (x1 x2 xf xp xρ : AugSpace a) :
    L (c1 • x1 + c2 • x2 + cf • xf + cκ • xp + xρ) =
      c1 • L x1 + c2 • L x2 + cf • L xf + cκ • L xp + L xρ := by
  simp only [map_add, map_smul]

/-- Five-term triangle + `M ≤ M'` monotonicity inequality for `FiveModeData.augYNorm`. -/
private lemma augYNorm_lin5_le {ν β a M M' : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (hP1 : 1 ≤ refP ν β) (hMM' : M ≤ M')
    (hne : (R10.obsStrip (refP ν β) M).Nonempty) (α₁ α₂ αf κ₀ : ℝ)
    {o1 o2 of_ op oρ : AugSpace a}
    (h1 : R10.pairFormDomain D.ha o1.1) (h2 : R10.pairFormDomain D.ha o2.1)
    (hf : R10.pairFormDomain D.ha of_.1) (hp : R10.pairFormDomain D.ha op.1)
    (hρ : R10.pairFormDomain D.ha oρ.1) :
    S.augYNorm M ((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2 + (αf : ℂ) • of_ + (κ₀ : ℂ) • op + oρ) ≤
      |α₁| * S.augYNorm M' o1 + |α₂| * S.augYNorm M' o2 +
      |αf| * S.augYNorm M' of_ + |κ₀| * S.augYNorm M' op + S.augYNorm M oρ := by
  have ha1 : R10.pairFormDomain D.ha ((α₁ : ℂ) • o1).1 := by rw [Prod.smul_fst]; exact h1.smul _
  have ha2 : R10.pairFormDomain D.ha ((α₂ : ℂ) • o2).1 := by rw [Prod.smul_fst]; exact h2.smul _
  have haf : R10.pairFormDomain D.ha ((αf : ℂ) • of_).1 := by rw [Prod.smul_fst]; exact hf.smul _
  have hap : R10.pairFormDomain D.ha ((κ₀ : ℂ) • op).1 := by rw [Prod.smul_fst]; exact hp.smul _
  have h12 : R10.pairFormDomain D.ha ((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2).1 := by rw [Prod.fst_add]; exact ha1.add ha2
  have h12f : R10.pairFormDomain D.ha ((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2 + (αf : ℂ) • of_).1 := by rw [Prod.fst_add]; exact h12.add haf
  have h12fp : R10.pairFormDomain D.ha ((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2 + (αf : ℂ) • of_ + (κ₀ : ℂ) • op).1 := by rw [Prod.fst_add]; exact h12f.add hap
  have t1 := augYNorm_add_le S (M := M) h12fp hρ
  have t2 := augYNorm_add_le S (M := M) h12f hap
  have t3 := augYNorm_add_le S (M := M) h12 haf
  have t4 := augYNorm_add_le S (M := M) ha1 ha2
  have hmono : ∀ (o : AugSpace a), R10.pairFormDomain D.ha o.1 → S.augYNorm M o ≤ S.augYNorm M' o := fun o ho =>
    augYNormWithDeriv_mono_M S hP1 hMM' hne o _ ho
  have s1 := (augYNorm_smul_le S (M := M) (α₁ : ℂ) h1).trans
    (mul_le_mul_of_nonneg_left (hmono o1 h1) (norm_nonneg _))
  have s2 := (augYNorm_smul_le S (M := M) (α₂ : ℂ) h2).trans
    (mul_le_mul_of_nonneg_left (hmono o2 h2) (norm_nonneg _))
  have sf := (augYNorm_smul_le S (M := M) (αf : ℂ) hf).trans
    (mul_le_mul_of_nonneg_left (hmono of_ hf) (norm_nonneg _))
  have sp' := (augYNorm_smul_le S (M := M) (κ₀ : ℂ) hp).trans
    (mul_le_mul_of_nonneg_left (hmono op hp) (norm_nonneg _))
  simp only [Complex.norm_real, Real.norm_eq_abs] at s1 s2 sf sp'
  linarith only [t1, t2, t3, t4, s1, s2, sf, sp']

/-- Five-term triangle inequality for the first component norm `‖(·).1‖` in `AugSpace a`. -/
private lemma fst_norm_lin5_le {a : ℝ} (α₁ α₂ αf κ₀ : ℝ) (o1 o2 of_ op oρ : AugSpace a) :
    ‖((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2 + (αf : ℂ) • of_ + (κ₀ : ℂ) • op + oρ).1‖ ≤
      |α₁| * ‖o1.1‖ + |α₂| * ‖o2.1‖ + |αf| * ‖of_.1‖ + |κ₀| * ‖op.1‖ + ‖oρ.1‖ := by
  simp only [Prod.fst_add, Prod.smul_fst]
  have t1 := norm_add_le ((α₁ : ℂ) • o1.1 + (α₂ : ℂ) • o2.1 + (αf : ℂ) • of_.1 + (κ₀ : ℂ) • op.1) oρ.1
  have t2 := norm_add_le ((α₁ : ℂ) • o1.1 + (α₂ : ℂ) • o2.1 + (αf : ℂ) • of_.1) ((κ₀ : ℂ) • op.1)
  have t3 := norm_add_le ((α₁ : ℂ) • o1.1 + (α₂ : ℂ) • o2.1) ((αf : ℂ) • of_.1)
  have t4 := norm_add_le ((α₁ : ℂ) • o1.1) ((α₂ : ℂ) • o2.1)
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs] at t1 t2 t3 t4
  linarith only [t1, t2, t3, t4]

/-- Density transfer of a pointwise inequality from `Ioo s₀ s₁` to `Icc s₀ s₁` for continuous functions. -/
private lemma continuousOn_closure_Ioo_le {s₀ s₁ : ℝ} {f g : ℝ → ℝ}
    (hlt : s₀ < s₁) (hf : ContinuousOn f (Icc s₀ s₁)) (hg : ContinuousOn g (Icc s₀ s₁))
    (hle : ∀ s ∈ Ioo s₀ s₁, f s ≤ g s) : ∀ s ∈ Icc s₀ s₁, f s ≤ g s := by
  intro s hs
  have hmem : s ∈ closure (Ioo s₀ s₁) := by rw [closure_Ioo hlt.ne]; exact hs
  have : (𝓝[Ioo s₀ s₁] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hf' : Tendsto f (𝓝[Ioo s₀ s₁] s) (𝓝 (f s)) :=
    (hf s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
  have hg' : Tendsto g (𝓝[Ioo s₀ s₁] s) (𝓝 (g s)) :=
    (hg s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
  exact le_of_tendsto_of_tendsto hf' hg' (eventually_nhdsWithin_of_forall hle)

/-- `frameVarpi ν β ((PF.five β hβ).eig j) Np₀ ≤ Np₀.eval a * P ^ (ω / 2)` for `j ∈ frameModes`. -/
private lemma frameVarpi_rpow_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    (hfive : Need.frozenallv4_five PF)
    (hrows : Need.unstableparamv4_rows PF)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1)
    (Np₀ : PosPoly) (hNp₀_c0 : 1 ≤ Np₀.coeff 0) {ω_r : ℝ} (hω : 0 < ω_r) (hω2 : ω_r ≤ 2) :
    ∃ βϖ : ℝ, βmin ≤ βϖ ∧
      ∀ β (hβ : βmin ≤ β), βϖ ≤ β →
        ∀ j ∈ frameModes,
          frameVarpi ν β ((PF.five β hβ).eig j) Np₀ ≤ Np₀.eval (refA ν β) * (refP ν β) ^ (ω_r / 2) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨βrows, _, _, hlim1, _, _⟩ := hrows hν23 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  set δ : ℝ := ν * ω_r / 6
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨βlam, hβlam⟩ := (Metric.tendsto_atTop.mp hlim1) δ hδ
  obtain ⟨βμ, hβμ⟩ := eventually_poly_rpow_neg_le hν12 hν1 (show (0 : ℝ) < 1 by norm_num)
    (show 0 < δ / 1024 by positivity) ((PosPoly.linear 1 1 one_pos zero_le_one).pow 2)
  let βlog : ℝ := Real.exp (2 / δ)
  let βϖ : ℝ := max (max (max βmin βfive) (max βrows βsc)) (max (max βlam βμ) βlog)
  refine ⟨βϖ, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβϖ j hj => ?_⟩
  have hβ_five : βfive ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβϖ
  have hβ_sc : βsc ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβϖ
  have hβ_lam : βlam ≤ β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβϖ
  have hβ_μ : βμ ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβϖ
  have hβ_log : βlog ≤ β := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβϖ
  have hsc := hsc_all β hβ_sc
  have hfv := hfive_all β hβ hβ_five
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  have ha5 : 50000 ≤ a := hsc.1
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ P := hsc.2.2.2.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hβP : β ≤ P := hsc.2.2.2.2.2.1
  have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_log
  have hμ0 : 0 < μ := hsc.2.2.2.2.2.2.2.2.2.2.1
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith only [hP8])
  have h2log : 2 / Real.log P ≤ δ := by
    have h1 : 2 / δ ≤ Real.log P := by
      have h0 : 2 / δ ≤ Real.log β := by rw [← Real.log_exp (2 / δ)]; exact Real.log_le_log (Real.exp_pos _) hβ_log
      exact h0.trans (Real.log_le_log hβpos hβP)
    rw [div_le_iff₀ hlogP_pos]
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    have hmul : δ * (2 / δ) = 2 := mul_div_cancel₀ 2 hδ.ne'
    linarith only [this, hmul]
  have hμa : μ / a ≤ δ := by
    have h1 : μ * P ^ (1 / ν) ≤ 1024 * a ^ 3 := hsc.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hP_ge : β ≤ P ^ (1 / ν) := by
      have hνinv : 1 ≤ 1 / ν := by rw [one_le_div hν0]; exact hν1.le
      calc β ≤ P := hβP
        _ = P ^ (1 : ℝ) := (Real.rpow_one P).symm
        _ ≤ P ^ (1 / ν) := Real.rpow_le_rpow_of_exponent_le hP1 hνinv
    have hμβ : μ * β ≤ 1024 * a ^ 3 := (mul_le_mul_of_nonneg_left hP_ge hμ0.le).trans h1
    have hsm := hβμ β hβ_μ
    rw [PosPoly.eval_pow, PosPoly.eval_linear, one_mul] at hsm
    have ha_le : a ≤ 1 + a := by linarith only [ha0]
    have hsq : a ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ ha0.le ha_le 2
    have hsm' : a ^ 2 * β ^ (-1 : ℝ) ≤ δ / 1024 :=
      (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hβpos.le _)).trans hsm
    have hinv : β⁻¹ = β ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    rw [div_le_iff₀ ha0]
    have hμ_le : μ ≤ 1024 * a ^ 3 * β⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hβpos]; exact hμβ
    calc μ ≤ 1024 * a ^ 3 * β ^ (-1 : ℝ) := by rwa [← hinv]
      _ = 1024 * (a ^ 2 * β ^ (-1 : ℝ)) * a := by ring
      _ ≤ 1024 * (δ / 1024) * a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm' (by norm_num)) ha0.le
      _ = δ * a := by ring
  have h1lam : 1 - (PF.five β hβ).eig j / a ≤ δ := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · have hd := hβlam β hβ_lam
      simp only [hβ, ↓reduceDIte, Real.dist_eq] at hd
      linarith only [(abs_lt.mp hd).1]
    · have hge : (18 / 10 : ℝ) * a ≤ (PF.five β hβ).eig .frame2 := hfv.2.2.2.2.2.2.2.2.1
      have hdiv : (18 / 10 : ℝ) ≤ (PF.five β hβ).eig .frame2 / a := (le_div_iff₀ ha0).mpr hge
      linarith only [hdiv, hδ]
  have hfD_le : frameDelta ν β ((PF.five β hβ).eig j) ≤ 3 * δ := by
    unfold frameDelta
    have hsub : 1 - ((PF.five β hβ).eig j - μ) / a = (1 - (PF.five β hβ).eig j / a) + μ / a := by
      field_simp [ha0.ne']; ring
    have hmax : max 0 (1 - ((PF.five β hβ).eig j - μ) / a) ≤ 2 * δ :=
      max_le (by linarith only [hδ]) (by rw [hsub]; linarith only [h1lam, hμa])
    linarith only [hmax, h2log]
  set γ : ℝ := ν⁻¹ * frameDelta ν β ((PF.five β hβ).eig j)
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ, frameDelta]
    exact mul_nonneg (inv_nonneg.mpr hν0.le) (add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) hlogP_pos.le))
  have hγ_le : γ ≤ ω_r / 2 := by
    dsimp only [γ]
    calc ν⁻¹ * frameDelta ν β ((PF.five β hβ).eig j)
        ≤ ν⁻¹ * (3 * δ) := mul_le_mul_of_nonneg_left hfD_le (inv_nonneg.mpr hν0.le)
      _ = ω_r / 2 := by dsimp only [δ]; field_simp [hν0.ne']; ring
  have hγ_le1 : γ ≤ 1 := by linarith only [hγ_le, hω2]
  have hNp1 : 1 ≤ Np₀.eval a := by
    have h0 : 0 ∈ Finset.range (Np₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : Np₀.coeff 0 ≤ Np₀.eval a := by
      unfold PosPoly.eval
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => Np₀.coeff k * a ^ k)
        (fun k _ => mul_nonneg (Np₀.nonneg k) (pow_nonneg ha0.le k)) h0
    exact hNp₀_c0.trans hle
  unfold frameVarpi
  change (Np₀.eval a * P) ^ γ ≤ Np₀.eval a * P ^ (ω_r / 2)
  rw [Real.mul_rpow (by linarith only [hNp1]) hP0.le]
  exact mul_le_mul
    ((Real.rpow_le_rpow_of_exponent_le hNp1 hγ_le1).trans_eq (Real.rpow_one _))
    (Real.rpow_le_rpow_of_exponent_le hP1 hγ_le)
    (Real.rpow_nonneg hP0.le _) (by linarith only [hNp1])

/-- Helper: `fCausal` shift-left integrability and integral identity on `Ioi 0` (local copy for
negligible initial-field bound on arbitrary `C`). -/
private lemma amb_int_Ioi_shift {f : ℝ → ℝ} {t : ℝ} (hf : IntegrableOn f (Ioi t)) :
    IntegrableOn (fun σ => f (t + σ)) (Ioi 0) ∧
    ∫ σ in Ioi (0 : ℝ), f (t + σ) = ∫ τ in Ioi t, f τ := by
  have hpre : (fun σ : ℝ => t + σ) ⁻¹' Ioi t = Ioi 0 := by ext σ; simp
  have h1 := ((measurePreserving_add_left volume t).integrableOn_comp_preimage (measurableEmbedding_addLeft t)).mpr hf
  have h2 := (measurePreserving_add_left volume t).setIntegral_preimage_emb (measurableEmbedding_addLeft t) f (Ioi t)
  rw [hpre] at h1 h2
  exact ⟨h1, h2⟩

set_option maxHeartbeats 1200000 in
/-- **Negligible initial-field bound for ANY `C : CutsData`** (no `Kstar ≤ C.Kin` needed!),
reusing `#54 uc8_trick_of`, `Need.ct17_transfer_and_moments`, and `chart_path_growth_bounds`. -/
private lemma uc8_initial_negligible_C {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : fimiv7_identification_statement' PF C)
    (htr : Need.ct17_transfer_and_moments PF)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (M₀ Ng : PosPoly) :
    ∃ (c_neg : ℝ) (N_neg : PosPoly) (βneg : ℝ), 0 < c_neg ∧ βmin ≤ βneg ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        βneg ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ y.β s,
          ∀ (ρu ρv : ℝ → ℝ), IsNegligible PF C (y.β s₀) ρu ρv →
            let a₀ := refA ν (y.β s₀)
            let P₀ := refP ν (y.β s₀)
            let as := refA ν (y.β s)
            let Ss := PF.five (y.β s) hβs
            let out := Ss.augSemigroup (s - s₀)
              (Ss.projStable ((R10.toLpOU as (fun x => (ρu x : ℂ)),
                R10.toLpOU as (fun x => (ρv x : ℂ))), (0 : ℂ)))
            Ss.augYNorm C.M out + ‖out.1‖ ≤
              N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c_neg * a₀ * (s - s₀))) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  obtain ⟨βtrick, _, htrick1, _⟩ := uc8_trick_of PF hspec
  obtain ⟨_, βid, _, _, hid_all⟩ := hident
  obtain ⟨NFa, βFa, _, hFa_all⟩ := htr.1 C
  obtain ⟨σ_neg, Nneg, βneg0, hσneg_pos, _, hneg_all⟩ := htr.2.2.2 C
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βg, hCe1, _, hg_all⟩ := chart_path_growth_bounds (M₀ := M₀) (Ng := Ng)
    hν12 hν1 hρ hpν C.hKminus_pos C.hKmp
  obtain ⟨_, hce_hi, _, βsp, _, hsp_all⟩ :=
    chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  let Ce : ℝ := chartSpeedCe ρ C.Kminus C.Kplus
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  let c : ℝ := min σ_neg (1 / 4) / 4
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have h3c_pos : 0 < 3 * c := by positivity
  have h3c_le : 3 * c ≤ σ_neg := by
    have : min σ_neg (1 / 4) ≤ σ_neg := min_le_left _ _
    dsimp only [c]; linarith only [this, hσneg_pos]
  have h3c_le1 : 3 * c ≤ 1 := by
    have : min σ_neg (1 / 4) ≤ 1 / 4 := min_le_right _ _
    dsimp only [c]; linarith only [this]
  let sc_fa : PosPoly := PosPoly.mul (PosPoly.const ((2 : ℝ) ^ NFa.deg) (by positivity)) NFa
  let sc_neg : PosPoly := PosPoly.mul (PosPoly.const ((2 : ℝ) ^ Nneg.deg) (by positivity)) Nneg
  let N_neg : PosPoly := PosPoly.mul (PosPoly.const 2 (by norm_num)) (PosPoly.add sc_fa sc_neg)
  let K_abs : ℝ := C.H + 4 + max (NFa.deg : ℝ) (Nneg.deg : ℝ) + 1
  have hK_pos : 0 < K_abs := by dsimp only [K_abs]; linarith only [C.hH, le_max_left (NFa.deg : ℝ) (Nneg.deg : ℝ), (Nat.cast_nonneg NFa.deg : (0 : ℝ) ≤ NFa.deg)]
  obtain ⟨β_abs, hβ_abs⟩ := eventually_poly_rpow_neg_le hν12 hν1 (by linarith only [hp1] : 0 < pExp ρ)
    (show 0 < c / (2 * K_abs * Ce * ce_hi) by positivity) (PosPoly.const 1 one_pos)
  obtain ⟨βneg, hβneg_min, hβ_pack⟩ : ∃ βneg : ℝ, βmin ≤ βneg ∧
      ∀ β, βneg ≤ β → βtrick ≤ β ∧ βid ≤ β ∧ βFa ≤ β ∧ βneg0 ≤ β ∧ βsc ≤ β ∧ βg ≤ β ∧ βsp ≤ β ∧ β_abs ≤ β := by
    refine ⟨max (max (max βmin βtrick) (max βid βFa)) (max (max βneg0 βsc) (max (max βg βsp) β_abs)),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), fun β hβ => ?_⟩
    have hL := (le_max_left _ _).trans hβ; have hR := (le_max_right _ _).trans hβ
    exact ⟨(le_trans (le_max_right _ _) (le_max_left _ _)).trans hL,
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL,
      (le_trans (le_max_left _ _) (le_max_left _ _)).trans hR,
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hR,
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR,
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hR⟩
  refine ⟨c, N_neg, βneg, hc_pos, hβneg_min, fun y s₀ s₁ hPath hβ₀ hβall hH1 s hs hβs ρu ρv hNeg => ?_⟩
  obtain ⟨_, _, _, _, hβ₀_sc, hβ₀_g, hβ₀_sp, hβ₀_abs⟩ := hβ_pack (y.β s₀) hβ₀
  have hgs := hg_all hPath hβ₀_g hH1 s hs
  obtain ⟨hβ0_s, ha0_s, hP0_s, _, _, _, hδ_le, hlogP_le, _, _⟩ := hgs
  obtain ⟨hβs_trick, hβs_id, hβs_Fa, hβs_neg0, hβs_sc, _, _, _⟩ := hβ_pack (y.β s) (hβ₀.trans hβ0_s)
  set β₀ := y.β s₀; set βs := y.β s
  set a₀ := refA ν β₀; set as := refA ν βs
  set P₀ := refP ν β₀; set Ps := refP ν βs
  set t := s - s₀
  set Ds := PF.coupled βs hβs; set Ss := PF.five βs hβs
  have ht0 : 0 ≤ t := sub_nonneg.mpr hs.1
  have hsc₀ := hsc_all β₀ hβ₀_sc; have hscs := hsc_all βs hβs_sc
  have ha₀5 : 50000 ≤ a₀ := hsc₀.1; have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have has5 : 50000 ≤ as := hscs.1; have has0 : 0 < as := by linarith only [has5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc₀.2.2.2.2.1; have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hPs8 : 10 ^ 8 ≤ Ps := hscs.2.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPs_gt1 : 1 < Ps := by linarith only [hPs8]
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
  have hsqPs1 : 1 ≤ √Ps := by have := Real.sqrt_le_sqrt hPs1; rwa [Real.sqrt_one] at this
  have hsqPs_le : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs8]); rwa [Real.sqrt_sq hPs0.le] at this
  have h3c_as_le_Ps : 3 * c * as ≤ Ps := by
    have haP : as ≤ Ps := by
      have h1 : as / 2 ≤ Real.exp (as / 2) := (Real.add_one_le_exp (as / 2)).trans' (by linarith only [has0])
      have h2 : Real.exp (as / 2) ≤ Ps := hscs.2.2.2.2.2.2.2.1
      have h3 : (as / 2) ^ 2 / 2 ≤ Real.exp (as / 2) := by
        have := Real.sum_le_exp_of_nonneg (show 0 ≤ as / 2 by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this, has0]
      nlinarith only [h2, h3, has5]
    nlinarith only [h3c_le1, haP, has0]
  have hci_s : innerC0 < Ps + C.M * Real.log Ps := by
    have hlog1 : 10 ^ 6 ≤ Real.log Ps := hscs.2.2.2.1.trans (Real.log_le_log (lt_trans zero_lt_one (hPath.β_gt_one s hs)) hscs.2.2.2.2.2.1)
    have hMlog : 0 ≤ C.M * Real.log Ps := mul_nonneg C.hM_pos.le (by linarith only [hlog1])
    linarith only [hPs8, hMlog, (abs_le.mp abs_innerC0_le).2]
  have hFa_s := hFa_all βs hβs hβs_Fa
  have hid_s := hid_all βs hβs hβs_id
  -- Unpack `IsNegligible` at `βs` and `uc8_trick_of` with `lamStar = as`
  obtain ⟨hρu_c2, hρv_c2, hNeg_all⟩ := hNeg
  obtain ⟨hρdom, hNeg_lam⟩ := hNeg_all βs hβs hβ0_s
  have hNeg_as := hNeg_lam as ⟨by linarith only [has0], by linarith only [has0]⟩
  set ρX : H2Space as := (R10.toLpOU as (fun x => (ρu x : ℂ)), R10.toLpOU as (fun x => (ρv x : ℂ)))
  set g : H2Space as := (as : ℂ) • ρX - Ss.artOp ⟨ρX, hρdom⟩
  set resU : ℝ → ℝ := fun x => (ouRep Ds.ha g.1 |x|).re
  set resV : ℝ → ℝ := fun x => (ouRep Ds.ha g.2 |x|).re
  let rρ : SemigroupReal.augDom Ds.ha := ⟨(ρX, (0 : ℂ)), Submodule.mem_prod.mpr ⟨hρdom, trivial⟩⟩
  obtain ⟨hT_int, hT_eq⟩ := htrick1 βs hβs hβs_trick rρ as t has0 ht0
  obtain ⟨hnY_int, hnX_int, hnY_le, hnX_le⟩ := hneg_all βs hβs hβs_neg0 ρu ρv hρu_c2 hρv_c2 hρdom
  have hdown : ∀ {f : ℝ → ℝ}, (∀ τ > 0, 0 ≤ f τ) →
      IntegrableOn (fun τ => Real.exp (σ_neg * as * τ) * f τ) (Ioi 0) →
      IntegrableOn (fun τ => Real.exp (3 * c * as * τ) * f τ) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), Real.exp (3 * c * as * τ) * f τ ≤
        ∫ τ in Ioi (0 : ℝ), Real.exp (σ_neg * as * τ) * f τ := fun {f} hf_nn hi => by
    have hle : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (3 * c * as * τ) * f τ ≤ Real.exp (σ_neg * as * τ) * f τ :=
      fun τ hτ => mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3c_le has0.le) hτ.out.le))
        (hf_nn τ hτ.out)
    have hmeas : AEStronglyMeasurable (fun τ => Real.exp (3 * c * as * τ) * f τ) (volume.restrict (Ioi 0)) := by
      have h1 : AEStronglyMeasurable (fun τ => Real.exp (-(σ_neg * as * τ)) * (Real.exp (σ_neg * as * τ) * f τ))
          (volume.restrict (Ioi 0)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable).mul hi.aestronglyMeasurable
      have hf_m : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := h1.congr (Eventually.of_forall fun τ => by
        dsimp only; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul hf_m
    have hi' : IntegrableOn (fun τ => Real.exp (3 * c * as * τ) * f τ) (Ioi 0) :=
      hi.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn τ hτ.out))]
        exact hle τ hτ)
    exact ⟨hi', setIntegral_mono_on hi' hi measurableSet_Ioi hle⟩
  obtain ⟨hY_int, hY_d⟩ := hdown (fun τ _ => augYNorm_nonneg Ss C.M _) hnY_int
  obtain ⟨hX_int, hX_d⟩ := hdown (fun τ _ => norm_nonneg _) hnX_int
  -- Split `(rρ)` integral into filter-pair mode + field mode (abstracting `g`, `j`)
  set j : ℂ := -((Ps : ℂ) * Ss.ellCLM ρX)
  have hsrc_eq : (((as : ℂ) • ((rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as) -
      Ss.artOp ⟨(rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as,
        Submodule.add_mem _ (Submodule.mem_prod.mp rρ.2).1 (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ -
      ((as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1) • refColAt ν βs as,
      (as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1) : AugSpace as) =
      j • (-refColAt ν βs as, (1 : ℂ)) + (g, (0 : ℂ)) := by
    have hρ_eq : (rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as = ρX := by
      change ρX + (0 : ℂ) • refColAt ν βs as = ρX; simp
    have hsub : (⟨(rρ : AugSpace as).1 + (rρ : AugSpace as).2 • refColAt ν βs as,
        Submodule.add_mem _ (Submodule.mem_prod.mp rρ.2).1 (Submodule.smul_mem _ _ Ss.hFa_dom)⟩ :
        (ouDomain Ds.ha).prod (ouDomain Ds.ha)) = ⟨ρX, hρdom⟩ := by ext1; exact hρ_eq
    rw [hsub, hρ_eq]
    have hj_eq : (as : ℂ) * (rρ : AugSpace as).2 - (Ps : ℂ) * Ss.ellCLM (rρ : AugSpace as).1 = j := by
      change (as : ℂ) * (0 : ℂ) - (Ps : ℂ) * Ss.ellCLM ρX = j; simp [j]
    rw [hj_eq]; ext1
    · change g - j • refColAt ν βs as = j • (-refColAt ν βs as) + g; rw [smul_neg]; abel
    · change j = j * 1 + 0; ring
  have hY_tot_le : ∫ τ in Ioi (0 : ℝ), Real.exp (3 * c * as * τ) * Ss.augYNorm C.M (Ss.splitKernel τ (g, (0 : ℂ))) ≤
      Nneg.eval as / Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV := hY_d.trans hnY_le
  have hX_tot_le : ∫ τ in Ioi (0 : ℝ), Real.exp (3 * c * as * τ) * ‖(Ss.splitKernel τ (g, (0 : ℂ))).1‖ ≤
      Nneg.eval as / √Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV := hX_d.trans hnX_le
  -- Bound the split Bochner integral directly
  have hpair_ev : ∀ τ > 0, Ss.splitKernel τ (-refColAt ν βs as, (1 : ℂ)) =
      (Real.exp (-(Ps * τ)) : ℂ) • (-refColAt ν βs as, (1 : ℂ)) :=
    fun τ hτ => by simpa only [hτ, ↓reduceIte] using hid_s.2.2 τ
  let fPair : ℝ → AugSpace as := fun σ =>
    (j * (Real.exp (-(Ps * t)) : ℂ)) • (Real.exp (-((as + Ps) * σ)) • (-refColAt ν βs as, (1 : ℂ)))
  let fField : ℝ → AugSpace as := fun σ => Real.exp (-(as * σ)) • Ss.augSemigroup (t + σ) (Ss.projStable (g, (0 : ℂ)))
  have haP0 : 0 < as + Ps := add_pos has0 hPs0
  have hpair_int : IntegrableOn fPair (Ioi 0) := by
    have h1 : IntegrableOn (fun σ => Real.exp (-((as + Ps) * σ))) (Ioi 0) := by
      have h0 := integrableOn_exp_mul_Ioi (a := -(as + Ps)) (neg_lt_zero.mpr haP0) 0
      convert h0 using 1; ext σ; congr 1; ring
    exact (h1.smul_const ((-refColAt ν βs as, (1 : ℂ)) : AugSpace as)).smul (j * (Real.exp (-(Ps * t)) : ℂ))
  have hpair_val : (∫ σ in Ioi (0 : ℝ), fPair σ) =
      (j / ((as + Ps : ℝ) : ℂ) * (Real.exp (-(Ps * t)) : ℂ)) • (-refColAt ν βs as, (1 : ℂ)) := by
    have h1 : (∫ σ in Ioi (0 : ℝ), Real.exp (-((as + Ps) * σ))) = (as + Ps)⁻¹ := by
      have h0 := integral_exp_mul_Ioi (a := -(as + Ps)) (neg_lt_zero.mpr haP0) 0
      have hf : (fun σ => Real.exp (-((as + Ps) * σ))) = fun σ => Real.exp (-(as + Ps) * σ) := by funext σ; congr 1; ring
      rw [hf, h0]; simp only [mul_zero, Real.exp_zero]; rw [neg_div_neg_eq, one_div]
    change ∫ σ in Ioi 0, (j * (Real.exp (-(Ps * t)) : ℂ)) • (Real.exp (-((as + Ps) * σ)) • (-refColAt ν βs as, (1 : ℂ))) = _
    rw [integral_smul, integral_smul_const, h1, real_smul_aug, smul_smul]
    congr 1; rw [div_eq_mul_inv, Complex.ofReal_inv]; ring
  have hsplit : ∀ σ ∈ Ioi (0 : ℝ),
      Real.exp (-(as * σ)) • Ss.augSemigroup (t + σ) (Ss.projStable (j • (-refColAt ν βs as, (1 : ℂ)) + (g, (0 : ℂ)))) =
      fPair σ + fField σ := fun σ hσ => by
    have htσ : 0 < t + σ := by linarith only [ht0, hσ.out]
    have hsk : Ss.augSemigroup (t + σ) (Ss.projStable (-refColAt ν βs as, (1 : ℂ))) =
        (Real.exp (-(Ps * (t + σ))) : ℂ) • (-refColAt ν βs as, (1 : ℂ)) := by
      have h := hpair_ev (t + σ) htσ; unfold FiveModeData.splitKernel at h; simpa only [htσ, ↓reduceIte] using h
    rw [map_add, map_add, map_smul, map_smul, hsk, smul_add]
    refine congrArg₂ (· + ·) ?_ rfl
    dsimp only [fPair]
    rw [real_smul_aug, real_smul_aug, smul_smul, smul_smul, smul_smul]
    refine congrArg (· • ((-refColAt ν βs as, (1 : ℂ)) : AugSpace as)) ?_
    have hre : Real.exp (-(as * σ)) * Real.exp (-(Ps * (t + σ))) =
        Real.exp (-(Ps * t)) * Real.exp (-((as + Ps) * σ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hce : ((Real.exp (-(as * σ)) : ℝ) : ℂ) * ((Real.exp (-(Ps * (t + σ))) : ℝ) : ℂ) =
        ((Real.exp (-(Ps * t)) : ℝ) : ℂ) * ((Real.exp (-((as + Ps) * σ)) : ℝ) : ℂ) := by exact_mod_cast hre
    linear_combination j * hce
  have hT_int' : IntegrableOn (fun σ => Real.exp (-(as * σ)) • Ss.augSemigroup (t + σ)
      (Ss.projStable (j • (-refColAt ν βs as, (1 : ℂ)) + (g, (0 : ℂ))))) (Ioi 0) := by
    have h1 := hT_int; rw [hsrc_eq] at h1; exact h1
  have hT_eq' : Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as)) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(as * σ)) • Ss.augSemigroup (t + σ)
        (Ss.projStable (j • (-refColAt ν βs as, (1 : ℂ)) + (g, (0 : ℂ)))) := by
    have h1 := hT_eq; rw [hsrc_eq] at h1; exact h1
  have hfield_int : IntegrableOn fField (Ioi 0) :=
    (hT_int'.sub hpair_int).congr_fun (fun σ hσ => by simp only [Pi.sub_apply, hsplit σ hσ, add_sub_cancel_left]) measurableSet_Ioi
  have hdecomp : Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as)) =
      (j / ((as + Ps : ℝ) : ℂ) * (Real.exp (-(Ps * t)) : ℂ)) • (-refColAt ν βs as, (1 : ℂ)) +
      ∫ σ in Ioi (0 : ℝ), fField σ := by
    rw [hT_eq', setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hpair_int hfield_int, hpair_val]
  have hdom_pair : R10.pairFormDomain Ds.ha (((j / ((as + Ps : ℝ) : ℂ) * (Real.exp (-(Ps * t)) : ℂ)) •
      (-refColAt ν βs as, (1 : ℂ)) : AugSpace as).1) :=
    (pairFormDomain_of_ouDomain Ss.hFa_dom).neg.smul _
  have hdom_out : R10.pairFormDomain Ds.ha (Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))).1 := by
    rcases eq_or_lt_of_le ht0 with h0 | ht_pos
    · rw [← h0, FiveModeData.augSemigroup, Sectorial.semigroup_zero, one_apply_eq_self]
      exact pairFormDomain_of_ouDomain (Submodule.mem_prod.mp (projStable_mem_augDom Ss rρ.2)).1
    · exact augSemigroup_mem_pairFormDomain Ss ht_pos _
  have hdom_field : R10.pairFormDomain Ds.ha (∫ σ in Ioi (0 : ℝ), fField σ).1 := by
    have hsub_eq : (∫ σ in Ioi (0 : ℝ), fField σ).1 =
        (Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))).1 -
        ((j / ((as + Ps : ℝ) : ℂ) * (Real.exp (-(Ps * t)) : ℂ)) • (-refColAt ν βs as, (1 : ℂ)) : AugSpace as).1 := by
      rw [hdecomp, Prod.fst_add, add_sub_cancel_left]
    rw [hsub_eq]; exact hdom_out.sub hdom_pair
  have hfField_dom : ∀ σ ∈ Ioi (0 : ℝ), R10.pairFormDomain Ds.ha (fField σ).1 := fun σ hσ => by
    have htσ : 0 < t + σ := by linarith only [ht0, hσ.out]
    dsimp only [fField]; rw [real_smul_aug, Prod.smul_fst]
    exact (augSemigroup_mem_pairFormDomain Ss htσ _).smul _
  have hfField_cont : ContinuousOn fField (Ioi 0) := fun σ hσ => by
    have htσ : 0 < t + σ := by linarith only [ht0, hσ.out]
    have hc1 : ContinuousAt (fun x => Real.exp (-(as * x))) σ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
    have hc2 : ContinuousAt (fun x => Ss.augSemigroup (t + x) (Ss.projStable (g, (0 : ℂ)))) σ :=
      ((ContinuousLinearMap.apply ℂ (AugSpace as) _).continuous.continuousAt.comp
        (Sectorial.semigroup_hasDerivAt Ss.hresB htσ).continuousAt).comp (continuous_const.add continuous_id).continuousAt
    exact (hc1.smul hc2).continuousWithinAt
  have hY_sh := amb_int_Ioi_shift (hY_int.mono_set (Ioi_subset_Ioi ht0))
  have hX_sh := amb_int_Ioi_shift (hX_int.mono_set (Ioi_subset_Ioi ht0))
  have hY_fField_le : ∀ σ ∈ Ioi (0 : ℝ), Ss.augYNorm C.M (fField σ) ≤
      Real.exp (-(3 * c * as * t)) * (Real.exp (3 * c * as * (t + σ)) * Ss.augYNorm C.M (Ss.splitKernel (t + σ) (g, (0 : ℂ)))) := fun σ hσ => by
    have htσ : 0 < t + σ := by linarith only [ht0, hσ.out]
    have hsk : fField σ = ((Real.exp (-(as * σ)) : ℝ) : ℂ) • Ss.splitKernel (t + σ) (g, (0 : ℂ)) := by
      dsimp only [fField]; unfold FiveModeData.splitKernel; simp only [htσ, ↓reduceIte, real_smul_aug]
    rw [hsk]
    have hdom_sk : R10.pairFormDomain Ds.ha (Ss.splitKernel (t + σ) (g, (0 : ℂ))).1 := by
      unfold FiveModeData.splitKernel; simp only [htσ, ↓reduceIte]; exact augSemigroup_mem_pairFormDomain Ss htσ _
    have hsm := augYNorm_smul_le Ss (M := C.M) ((Real.exp (-(as * σ)) : ℝ) : ℂ) hdom_sk
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hsm
    have he1 : Real.exp (-(as * σ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [has0, hσ.out])
    have he2 : 1 ≤ Real.exp (-(3 * c * as * t)) * Real.exp (3 * c * as * (t + σ)) := by
      rw [← Real.exp_add, show -(3 * c * as * t) + 3 * c * as * (t + σ) = 3 * c * as * σ by ring]
      exact Real.one_le_exp (by have := hσ.out; positivity)
    have hnn := augYNorm_nonneg Ss C.M (Ss.splitKernel (t + σ) (g, (0 : ℂ)))
    calc Ss.augYNorm C.M _ ≤ Real.exp (-(as * σ)) * Ss.augYNorm C.M (Ss.splitKernel (t + σ) (g, (0 : ℂ))) := hsm
      _ ≤ 1 * Ss.augYNorm C.M (Ss.splitKernel (t + σ) (g, (0 : ℂ))) := mul_le_mul_of_nonneg_right he1 hnn
      _ ≤ (Real.exp (-(3 * c * as * t)) * Real.exp (3 * c * as * (t + σ))) *
            Ss.augYNorm C.M (Ss.splitKernel (t + σ) (g, (0 : ℂ))) := mul_le_mul_of_nonneg_right he2 hnn
      _ = _ := by ring
  have hY_fField_int : IntegrableOn (fun σ => Ss.augYNorm C.M (fField σ)) (Ioi 0) := by
    have hmeas_strip := stripSup_aestronglyMeasurable_of_continuousOn Ds.ha hPs_gt1 C.hM_pos hci_s
      measurableSet_Ioi (continuous_fst.comp_continuousOn hfField_cont) hfField_dom
    have hmeas_wf : AEStronglyMeasurable (fun σ => as ^ (-(1 / 4 : ℝ)) * ‖(Ds.prof.SE.op : HSpace as →L[ℂ] HSpace as) (fField σ).1.1‖)
        (volume.restrict (Ioi 0)) :=
      (continuousOn_const.mul ((Ds.prof.SE.op.continuous.comp (continuous_fst.comp continuous_fst)).norm.comp_continuousOn hfField_cont)).aestronglyMeasurable measurableSet_Ioi
    have hmeas_k : AEStronglyMeasurable (fun σ => ‖(fField σ).2‖) (volume.restrict (Ioi 0)) :=
      (continuous_snd.norm.comp_continuousOn hfField_cont).aestronglyMeasurable measurableSet_Ioi
    have hmeas_ell : AEStronglyMeasurable (fun σ => ‖(Ps : ℂ) * Ss.ellCLM (fField σ).1‖) (volume.restrict (Ioi 0)) :=
      ((continuous_const.mul (Ss.ellCLM.continuous.comp continuous_fst)).norm.comp_continuousOn hfField_cont).aestronglyMeasurable measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (fun σ => Ss.augYNorm C.M (fField σ)) (volume.restrict (Ioi 0)) := by
      unfold FiveModeData.augYNorm R10.y0C2Norm R10.y0Norm
      exact ((hmeas_strip.add hmeas_wf).add hmeas_k).add hmeas_ell
    exact (hY_sh.1.const_mul _).mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (augYNorm_nonneg Ss C.M _)]; exact hY_fField_le σ hσ)
  have hY_field_bd : Ss.augYNorm C.M (∫ σ in Ioi (0 : ℝ), fField σ) ≤
      Real.exp (-(3 * c * as * t)) * (Nneg.eval as / Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) := by
    have h1 := augYNorm_integral_le Ss hPs_gt1 C.hM_pos hci_s measurableSet_Ioi hfield_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hfField_dom) hdom_field hY_fField_int
    have h2 := setIntegral_mono_on hY_fField_int (hY_sh.1.const_mul _) measurableSet_Ioi hY_fField_le
    rw [integral_const_mul, hY_sh.2] at h2
    have h3 : (∫ τ in Ioi t, Real.exp (3 * c * as * τ) * Ss.augYNorm C.M (Ss.splitKernel τ (g, (0 : ℂ)))) ≤
        Nneg.eval as / Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV :=
      (setIntegral_mono_set hY_int (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ =>
        mul_nonneg (Real.exp_pos _).le (augYNorm_nonneg Ss C.M _)) (Eventually.of_forall (Ioi_subset_Ioi ht0))).trans hY_tot_le
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  have hX_field_bd : ‖(∫ σ in Ioi (0 : ℝ), fField σ).1‖ ≤
      Real.exp (-(3 * c * as * t)) * (Nneg.eval as / √Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) := by
    let Lfst : AugSpace as →L[ℝ] H2Space as := ContinuousLinearMap.fst ℝ (H2Space as) ℂ
    have hfst : (∫ σ in Ioi (0 : ℝ), fField σ).1 = ∫ σ in Ioi (0 : ℝ), (fField σ).1 :=
      (Lfst.integral_comp_comm hfield_int).symm
    have hX_le_pt : ∀ σ ∈ Ioi (0 : ℝ), ‖(fField σ).1‖ ≤
        Real.exp (-(3 * c * as * t)) * (Real.exp (3 * c * as * (t + σ)) * ‖(Ss.splitKernel (t + σ) (g, (0 : ℂ))).1‖) := fun σ hσ => by
      have htσ : 0 < t + σ := by linarith only [ht0, hσ.out]
      have hsk : (fField σ).1 = ((Real.exp (-(as * σ)) : ℝ) : ℂ) • (Ss.splitKernel (t + σ) (g, (0 : ℂ))).1 := by
        dsimp only [fField]; unfold FiveModeData.splitKernel; simp only [htσ, ↓reduceIte, real_smul_aug, Prod.smul_fst]
      rw [hsk, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have he1 : Real.exp (-(as * σ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [has0, hσ.out])
      have he2 : 1 ≤ Real.exp (-(3 * c * as * t)) * Real.exp (3 * c * as * (t + σ)) := by
        rw [← Real.exp_add, show -(3 * c * as * t) + 3 * c * as * (t + σ) = 3 * c * as * σ by ring]
        exact Real.one_le_exp (by have := hσ.out; positivity)
      calc Real.exp (-(as * σ)) * ‖(Ss.splitKernel (t + σ) (g, (0 : ℂ))).1‖
          ≤ 1 * ‖(Ss.splitKernel (t + σ) (g, (0 : ℂ))).1‖ := mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
        _ ≤ (Real.exp (-(3 * c * as * t)) * Real.exp (3 * c * as * (t + σ))) *
              ‖(Ss.splitKernel (t + σ) (g, (0 : ℂ))).1‖ := mul_le_mul_of_nonneg_right he2 (norm_nonneg _)
        _ = _ := by ring
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (fun σ => (fField σ).1)
    have h2 := setIntegral_mono_on (Lfst.integrable_comp hfield_int).norm (hX_sh.1.const_mul _) measurableSet_Ioi hX_le_pt
    rw [integral_const_mul, hX_sh.2] at h2
    have h3 : (∫ τ in Ioi t, Real.exp (3 * c * as * τ) * ‖(Ss.splitKernel τ (g, (0 : ℂ))).1‖) ≤
        Nneg.eval as / √Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV :=
      (setIntegral_mono_set hX_int (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ =>
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Eventually.of_forall (Ioi_subset_Ioi ht0))).trans hX_tot_le
    rw [hfst]; exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  have hY : Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))) ≤
      ‖j‖ / (as + Ps) * Real.exp (-(Ps * t)) * Ss.augYNorm C.M (-refColAt ν βs as, (1 : ℂ)) +
      Real.exp (-(3 * c * as * t)) * (Nneg.eval as / Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) := by
    rw [hdecomp]
    have hdom_negFa : R10.pairFormDomain Ds.ha ((-refColAt ν βs as, (1 : ℂ)) : AugSpace as).1 :=
      (pairFormDomain_of_ouDomain Ss.hFa_dom).neg
    have hadd := augYNorm_add_le Ss (M := C.M) hdom_pair hdom_field
    have hsm := augYNorm_smul_le Ss (M := C.M) (j / ((as + Ps : ℝ) : ℂ) * (Real.exp (-(Ps * t)) : ℂ)) hdom_negFa
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos haP0, abs_of_pos (Real.exp_pos _)] at hsm
    linarith only [hadd, hsm, hY_field_bd]
  have hX : ‖(Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))).1‖ ≤
      ‖j‖ / (as + Ps) * Real.exp (-(Ps * t)) * ‖refColAt ν βs as‖ +
      Real.exp (-(3 * c * as * t)) * (Nneg.eval as / √Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) := by
    rw [hdecomp, Prod.fst_add]
    have hadd := norm_add_le
      (((j / ((as + Ps : ℝ) : ℂ) * (Real.exp (-(Ps * t)) : ℂ)) • (-refColAt ν βs as, (1 : ℂ)) : AugSpace as).1)
      (∫ σ in Ioi (0 : ℝ), fField σ).1
    have hsm : ‖(((j / ((as + Ps : ℝ) : ℂ) * (Real.exp (-(Ps * t)) : ℂ)) • (-refColAt ν βs as, (1 : ℂ)) : AugSpace as).1)‖ =
        ‖j‖ / (as + Ps) * Real.exp (-(Ps * t)) * ‖refColAt ν βs as‖ := by
      rw [Prod.smul_fst, norm_smul, norm_neg, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos haP0, abs_of_pos (Real.exp_pos _)]
    linarith only [hadd, hsm, hX_field_bd]
  -- Now absorb `(Ps / P₀)^(C.H + 4 + deg)` into `exp(-(c * as * t))`
  set B_neg : ℝ := P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)
  have hcut_ge_s : -1 ≤ cutPoint C.Kout Ps := by
    unfold cutPoint
    have hKout_nn : 0 ≤ C.Kout := by
      have h1 := C.hKout_eq
      have h2 : 0 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
      linarith only [h1, h2, abs_nonneg innerC0]
    have hnum : -1 ≤ (C.Kout * Real.log Ps - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; have := mul_nonneg hKout_nn (Real.log_nonneg hPs1)
      linarith only [this, (abs_le.mp abs_innerC0_le).2, hPs8]
    linarith only [hnum]
  have hprep_nn : 0 ≤ prepFnNorm as Ps C.H C.Jsp C.Kout resU resV :=
    prepFnNorm_nonneg hPs0.le hcut_ge_s resU resV
  have hpin_nn : 0 ≤ Ps * |pinFnAt wPin ν βs ρu ρv| := mul_nonneg hPs0.le (abs_nonneg _)
  have hx2_nn : 0 ≤ √Ps * x2Norm as ρu ρv := mul_nonneg hsqPs0.le (x2Norm_nonneg _ _ _)
  change prepFnNorm as Ps C.H C.Jsp C.Kout resU resV + Ps * |pinFnAt wPin ν βs ρu ρv| +
    √Ps * x2Norm as ρu ρv ≤ B_neg at hNeg_as
  have hprep_bd : prepFnNorm as Ps C.H C.Jsp C.Kout resU resV ≤ B_neg := by linarith only [hNeg_as, hpin_nn, hx2_nn]
  have hj_bd : ‖j‖ ≤ B_neg := by
    dsimp only [j]; rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0]
    have h1 := mul_le_mul_of_nonneg_left (norm_ellCLM_toLpOU_le_abs_pinFnAt Ss ρu ρv) hPs0.le
    linarith only [h1, hNeg_as, hprep_nn, hx2_nn]
  have habs_ratio : ∀ {K : ℝ}, 0 ≤ K → K ≤ K_abs → (Ps / P₀) ^ K * Real.exp (-(c * as * t)) ≤ 1 := by
    intro K _ hK
    have hrat_pos : 0 < Ps / P₀ := div_pos hPs0 hP₀0
    rw [Real.rpow_def_of_pos hrat_pos, ← Real.exp_add, Real.exp_le_one_iff]
    have he₀_hi := (hsp_all y (Icc s₀ s₁) s₀ s₁ hH1 s₀ ⟨le_rfl, hPath.s₀_lt_s₁.le⟩ hβ₀_sp).2.2.2.2.2.2.1
    have hrate : 2 * K_abs * Ce * (y.state s₀).speedE ν ρ ≤ c * a₀ := by
      have hsm := hβ_abs β₀ hβ₀_abs
      rw [PosPoly.eval_const, one_mul] at hsm
      have h1 : (y.state s₀).speedE ν ρ ≤ ce_hi * a₀ * β₀ ^ (-pExp ρ) := he₀_hi
      calc 2 * K_abs * Ce * (y.state s₀).speedE ν ρ
          ≤ 2 * K_abs * Ce * (ce_hi * a₀ * β₀ ^ (-pExp ρ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * K_abs * Ce * ce_hi) * β₀ ^ (-pExp ρ) * a₀ := by ring
        _ ≤ (2 * K_abs * Ce * ce_hi) * (c / (2 * K_abs * Ce * ce_hi)) * a₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm (by positivity)) ha₀0.le
        _ = c * a₀ := by rw [mul_div_cancel₀ _ (by positivity)]
    have hlogP_t : Real.log (Ps / P₀) ≤ 2 * Ce * (y.state s₀).speedE ν ρ * t := by
      linarith only [hδ_le, hlogP_le]
    have hnn : 0 ≤ Real.log (Ps / P₀) := Real.log_nonneg ((one_le_div hP₀0).mpr hP0_s)
    have hK_log : K * Real.log (Ps / P₀) ≤ 2 * K_abs * Ce * (y.state s₀).speedE ν ρ * t :=
      (mul_le_mul_of_nonneg_right hK hnn).trans ((mul_le_mul_of_nonneg_left hlogP_t hK_pos.le).trans_eq (by ring))
    have hrt : 2 * K_abs * Ce * (y.state s₀).speedE ν ρ * t ≤ c * a₀ * t := mul_le_mul_of_nonneg_right hrate ht0
    have hca : c * a₀ * t ≤ c * as * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha0_s hc_pos.le) ht0
    linarith only [hK_log, hrt, hca]
  have has_div_a0 : as / a₀ ≤ 2 * (Ps / P₀) := by
    by_cases h2a : as ≤ 2 * a₀
    · have h1 : as / a₀ ≤ 2 := (div_le_iff₀ ha₀0).mpr h2a
      have h2 : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s
      linarith only [h1, h2]
    · push Not at h2a
      have hrat_e : Real.exp ((as - a₀) / 2) / (4 * √a₀) ≤ Ps / P₀ := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr ha₀0)) hP₀0]
        calc Real.exp ((as - a₀) / 2) * P₀
            ≤ Real.exp ((as - a₀) / 2) * (4 * √a₀ * Real.exp (a₀ / 2)) :=
              mul_le_mul_of_nonneg_left hsc₀.2.2.2.2.2.2.2.2.1 (Real.exp_pos _).le
          _ = 4 * √a₀ * (Real.exp ((as - a₀) / 2) * Real.exp (a₀ / 2)) := by ring
          _ = 4 * √a₀ * Real.exp (as / 2) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ 4 * √a₀ * Ps := mul_le_mul_of_nonneg_left hscs.2.2.2.2.2.2.2.1 (by positivity)
          _ = Ps * (4 * √a₀) := by ring
      have hexp_sq : (as / 8) ^ 2 ≤ Real.exp ((as - a₀) / 2) := by
        have hdiff : as / 4 ≤ (as - a₀) / 2 := by linarith only [h2a]
        have h1 : (as / 4) ^ 2 / 2 ≤ Real.exp (as / 4) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ as / 4 by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this, has0]
        have h2 : Real.exp (as / 4) ≤ Real.exp ((as - a₀) / 2) := Real.exp_le_exp.mpr hdiff
        nlinarith only [h1, h2, has0]
      have hfinal : as / a₀ ≤ 2 * (Real.exp ((as - a₀) / 2) / (4 * √a₀)) := by
        rw [show 2 * (Real.exp ((as - a₀) / 2) / (4 * √a₀)) = Real.exp ((as - a₀) / 2) / (2 * √a₀) by ring]
        rw [div_le_div_iff₀ ha₀0 (mul_pos (by norm_num) (Real.sqrt_pos.mpr ha₀0))]
        have hsq : √a₀ ≤ a₀ := by have := Real.sqrt_le_sqrt (show a₀ ≤ a₀ ^ 2 by nlinarith only [ha₀5]); rwa [Real.sqrt_sq ha₀0.le] at this
        have h1 : as * (2 * √a₀) ≤ 2 * as * a₀ := by nlinarith only [hsq, has0]
        have h2 : 2 * as * a₀ ≤ (as / 8) ^ 2 * a₀ := by nlinarith only [h2a, ha₀5]
        nlinarith only [h1, h2, hexp_sq, ha₀0]
      linarith only [hfinal, hrat_e]
  have hpoly_ratio : ∀ (p : PosPoly), p.eval as ≤ (2 : ℝ) ^ p.deg * p.eval a₀ * (Ps / P₀) ^ p.deg := fun p => by
    have hrat1 : 1 ≤ 2 * (Ps / P₀) := by have : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s; linarith only [this]
    have h1 : p.eval as ≤ p.eval (a₀ * (2 * (Ps / P₀))) :=
      p.eval_mono has0.le (by have := (div_le_iff₀ ha₀0).mp has_div_a0; linarith only [this])
    have h2 : p.eval (a₀ * (2 * (Ps / P₀))) ≤ (2 * (Ps / P₀)) ^ p.deg * p.eval a₀ := by
      unfold PosPoly.eval; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_pow]
      have hk_le : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc p.coeff k * (a₀ ^ k * (2 * (Ps / P₀)) ^ k) = (2 * (Ps / P₀)) ^ k * (p.coeff k * a₀ ^ k) := by ring
        _ ≤ (2 * (Ps / P₀)) ^ p.deg * (p.coeff k * a₀ ^ k) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hrat1 hk_le) (mul_nonneg (p.nonneg k) (pow_nonneg ha₀0.le k))
    rw [mul_pow] at h2; linarith only [h1, h2]
  have hexp_P_3c : Real.exp (-(Ps * t)) ≤ Real.exp (-(3 * c * as * t)) :=
    Real.exp_le_exp.mpr (by nlinarith only [h3c_as_le_Ps, ht0])
  have hexp_3c_split : Real.exp (-(3 * c * as * t)) = Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_2c_le : Real.exp (-(2 * c * as * t)) ≤ Real.exp (-(c * a₀ * t)) :=
    Real.exp_le_exp.mpr (by
      have h1 : c * a₀ ≤ 2 * c * as := by nlinarith only [ha0_s, ha₀0, hc_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 ht0
      linarith only [h2])
  have hPs_div : Ps / (as + Ps) ≤ 1 := (div_le_one haP0).mpr (by linarith only [has0])
  have habs_poly : ∀ (p sc_p : PosPoly), C.H + 4 + (p.deg : ℝ) ≤ K_abs →
      (2 : ℝ) ^ p.deg * p.eval a₀ = sc_p.eval a₀ →
      p.eval as * B_neg * Real.exp (-(3 * c * as * t)) ≤ sc_p.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    intro p sc_p hK_le hsc_eq
    have hr := habs_ratio (by linarith only [C.hH, (Nat.cast_nonneg p.deg : (0 : ℝ) ≤ p.deg)]) hK_le
    have hp_r := hpoly_ratio p
    have hpow_add : (Ps / P₀) ^ (p.deg : ℝ) * (Ps / P₀) ^ (C.H + 4) = (Ps / P₀) ^ (C.H + 4 + (p.deg : ℝ)) := by
      rw [← Real.rpow_add (div_pos hPs0 hP₀0)]; congr 1; ring
    rw [show (Ps / P₀) ^ p.deg = (Ps / P₀) ^ (p.deg : ℝ) from (Real.rpow_natCast _ _).symm] at hp_r
    rw [hexp_3c_split]
    calc p.eval as * (P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)) * (Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t)))
        ≤ ((2 : ℝ) ^ p.deg * p.eval a₀ * (Ps / P₀) ^ (p.deg : ℝ)) *
            (P₀ ^ (-C.H0) * (Ps / P₀) ^ (C.H + 4)) * (Real.exp (-(c * as * t)) * Real.exp (-(2 * c * as * t))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_r (by positivity)) (by positivity)
      _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * (((Ps / P₀) ^ (p.deg : ℝ) * (Ps / P₀) ^ (C.H + 4)) * Real.exp (-(c * as * t))) *
            Real.exp (-(2 * c * as * t)) := by rw [← hsc_eq]; ring
      _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * ((Ps / P₀) ^ (C.H + 4 + (p.deg : ℝ)) * Real.exp (-(c * as * t))) *
            Real.exp (-(2 * c * as * t)) := by rw [hpow_add]
      _ ≤ sc_p.eval a₀ * P₀ ^ (-C.H0) * 1 * Real.exp (-(c * a₀ * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr (by have := sc_p.eval_nonneg ha₀0.le; positivity))
            hexp_2c_le (Real.exp_pos _).le (by have := sc_p.eval_nonneg ha₀0.le; positivity)
      _ = sc_p.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by ring
  have hFa_abs := habs_poly NFa sc_fa (by dsimp only [K_abs]; linarith only [le_max_left (NFa.deg : ℝ) (Nneg.deg : ℝ)])
    (by dsimp only [sc_fa]; simp only [PosPoly.eval_mul, PosPoly.eval_const])
  have hNeg_abs := habs_poly Nneg sc_neg (by dsimp only [K_abs]; linarith only [le_max_right (NFa.deg : ℝ) (Nneg.deg : ℝ)])
    (by dsimp only [sc_neg]; simp only [PosPoly.eval_mul, PosPoly.eval_const])
  have hY_p1 : ‖j‖ / (as + Ps) * Real.exp (-(Ps * t)) * Ss.augYNorm C.M (-refColAt ν βs as, (1 : ℂ)) ≤
      sc_fa.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    calc _ ≤ B_neg / (as + Ps) * Real.exp (-(3 * c * as * t)) * (NFa.eval as * Ps) :=
          mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hj_bd haP0.le) hexp_P_3c (Real.exp_pos _).le (by positivity))
            hFa_s.1 (augYNorm_nonneg Ss C.M _) (by positivity)
      _ = (Ps / (as + Ps)) * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) := by ring
      _ ≤ 1 * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) :=
          mul_le_mul_of_nonneg_right hPs_div (by have := NFa.eval_nonneg has0.le; positivity)
      _ ≤ _ := by rw [one_mul]; exact hFa_abs
  have hX_p1 : ‖j‖ / (as + Ps) * Real.exp (-(Ps * t)) * ‖refColAt ν βs as‖ ≤
      sc_fa.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    calc _ ≤ B_neg / (as + Ps) * Real.exp (-(3 * c * as * t)) * (NFa.eval as * Ps) :=
          mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hj_bd haP0.le) hexp_P_3c (Real.exp_pos _).le (by positivity))
            (hFa_s.2.1.trans (mul_le_mul_of_nonneg_left hsqPs_le (NFa.eval_nonneg has0.le))) (norm_nonneg _) (by positivity)
      _ = (Ps / (as + Ps)) * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) := by ring
      _ ≤ 1 * (NFa.eval as * B_neg * Real.exp (-(3 * c * as * t))) :=
          mul_le_mul_of_nonneg_right hPs_div (by have := NFa.eval_nonneg has0.le; positivity)
      _ ≤ _ := by rw [one_mul]; exact hFa_abs
  have hY_p2 : Real.exp (-(3 * c * as * t)) * (Nneg.eval as / Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) ≤
      sc_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    have h1 := mul_le_mul (div_le_self (Nneg.eval_nonneg has0.le) hPs1) hprep_bd hprep_nn (Nneg.eval_nonneg has0.le)
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (by linarith only [hNeg_abs])
  have hX_p2 : Real.exp (-(3 * c * as * t)) * (Nneg.eval as / √Ps * prepFnNorm as Ps C.H C.Jsp C.Kout resU resV) ≤
      sc_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t)) := by
    have h1 := mul_le_mul (div_le_self (Nneg.eval_nonneg has0.le) hsqPs1) hprep_bd hprep_nn (Nneg.eval_nonneg has0.le)
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (by linarith only [hNeg_abs])
  have hN_eq : N_neg.eval a₀ = 2 * (sc_fa.eval a₀ + sc_neg.eval a₀) := by
    dsimp only [N_neg]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  change Ss.augYNorm C.M (Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))) +
    ‖(Ss.augSemigroup t (Ss.projStable (rρ : AugSpace as))).1‖ ≤
      N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c * a₀ * t))
  rw [hN_eq]
  linarith only [hY, hX, hY_p1, hX_p1, hY_p2, hX_p2]

/-- Extract `MemLp ρ₀u, ρ₀v`, `|α₁|, |α₂|, |αf|`, and the **`Ninit`-independent** bound on `|κ₀|`
directly from `InitFormI0`, `ExactGaugeH3On`, and `(T3), (T8)` at `s₀`. -/
private lemma init_coords_and_kappa0_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {M₀ Nfc Npin Np₀ : PosPoly} {sp : SharpTubeParams} {C0 : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ : ℝ} {α₁ α₂ αf κ₀ : ℝ} {ρ₀u ρ₀v : ℝ → ℝ}
    (hβ₀ : βmin ≤ y.β s₀)
    (ha₀5 : 50000 ≤ refA ν (y.β s₀)) (hP₀8 : 10 ^ 8 ≤ refP ν (y.β s₀))
    (hC0 : 0 < C0) (hΔ₀_pos : 0 < deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀))
    (hH3_k0 : y.k s₀ = pinFnAt wPin ν (y.β s₀)
      ((y.state s₀).remRu PF ρ χ F T hβ₀) ((y.state s₀).remRv PF ρ χ F T hβ₀))
    (hT3_0 : ∀ x ≥ 0, |(y.state s₀).filtWu PF ρ χ F T hβ₀ x| + |(y.state s₀).filtWv PF ρ χ F T hβ₀ x| +
      |(y.state s₀).remRu PF ρ χ F T hβ₀ x| + |(y.state s₀).remRv PF ρ χ F T hβ₀ x| ≤
      sp.CP.eval (refA ν (y.β s₀)) * refP ν (y.β s₀) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) * (1 + x) ^ 2)
    (hT8_0 : |(y.state s₀).frameA PF ρ χ F T hβ₀ .frame1| ≤ sp.eps1 * deltaFlat ρ (refP ν (y.β s₀)) (deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) ∧
      |(y.state s₀).frameA PF ρ χ F T hβ₀ .frame2| ≤ sp.eps2 * deltaFlat ρ (refP ν (y.β s₀)) (deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) ∧
      |(y.state s₀).fastZf PF ρ χ F T hβ₀| ≤ sp.Pf.recip (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) / refP ν (y.β s₀))
    (hNeg : IsNegligible PF C (y.β s₀) ρ₀u ρ₀v)
    (hWu : ∀ x, (y.state s₀).filtWu PF ρ χ F T hβ₀ x =
      α₁ * ((PF.five (y.β s₀) hβ₀).phiU .frame1 x - (PF.five (y.β s₀) hβ₀).kMode .frame1 * refFaU ν (y.β s₀) x) +
      α₂ * ((PF.five (y.β s₀) hβ₀).phiU .frame2 x - (PF.five (y.β s₀) hβ₀).kMode .frame2 * refFaU ν (y.β s₀) x) +
      αf * ((PF.five (y.β s₀) hβ₀).phiU .fast x - (PF.five (y.β s₀) hβ₀).kMode .fast * refFaU ν (y.β s₀) x) -
      κ₀ * refFaU ν (y.β s₀) x + ρ₀u x)
    (hWv : ∀ x, (y.state s₀).filtWv PF ρ χ F T hβ₀ x =
      α₁ * ((PF.five (y.β s₀) hβ₀).phiV .frame1 x - (PF.five (y.β s₀) hβ₀).kMode .frame1 * refFaV ν (y.β s₀) x) +
      α₂ * ((PF.five (y.β s₀) hβ₀).phiV .frame2 x - (PF.five (y.β s₀) hβ₀).kMode .frame2 * refFaV ν (y.β s₀) x) +
      αf * ((PF.five (y.β s₀) hβ₀).phiV .fast x - (PF.five (y.β s₀) hβ₀).kMode .fast * refFaV ν (y.β s₀) x) -
      κ₀ * refFaV ν (y.β s₀) x + ρ₀v x)
    (hk0 : y.k s₀ = α₁ * (PF.five (y.β s₀) hβ₀).kMode .frame1 +
      α₂ * (PF.five (y.β s₀) hβ₀).kMode .frame2 + αf * (PF.five (y.β s₀) hβ₀).kMode .fast + κ₀)
    (hlam1 : (9 / 10) * refA ν (y.β s₀) ≤ (PF.five (y.β s₀) hβ₀).eig .frame1 ∧
      (PF.five (y.β s₀) hβ₀).eig .frame1 ≤ (11 / 10) * refA ν (y.β s₀))
    (hlam2 : (18 / 10) * refA ν (y.β s₀) ≤ (PF.five (y.β s₀) hβ₀).eig .frame2 ∧
      (PF.five (y.β s₀) hβ₀).eig .frame2 ≤ (22 / 10) * refA ν (y.β s₀))
    (hcf_bd : |(PF.five (y.β s₀) hβ₀).pinCoeff .fast| ≤ Nfc.eval (refA ν (y.β s₀)))
    (hkf_bd : |(PF.five (y.β s₀) hβ₀).kMode .fast| ≤ Nfc.eval (refA ν (y.β s₀)) / refP ν (y.β s₀))
    (hpsi_fr : ∀ j ∈ frameModes, ‖(PF.five (y.β s₀) hβ₀).psi j‖ ≤
      2 * Npin.eval (refA ν (y.β s₀)) * Np₀.eval (refA ν (y.β s₀)) * refA ν (y.β s₀) * refP ν (y.β s₀))
    (hpsi_fa : ‖(PF.five (y.β s₀) hβ₀).psi .fast‖ ≤ C0) :
    let a₀ := refA ν (y.β s₀)
    let P₀ := refP ν (y.β s₀)
    let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
    let Δb₀ := deltaFlat ρ P₀ Δ₀
    MemLp (fun x => (ρ₀u x : ℂ)) 2 (ouMeasure a₀) ∧
    MemLp (fun x => (ρ₀v x : ℂ)) 2 (ouMeasure a₀) ∧
    |α₁| ≤ sp.eps1 * Δb₀ + 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) ∧
    |α₂| ≤ sp.eps2 * Δb₀ + 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) ∧
    |αf| ≤ sp.Pf.recip a₀ * Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ) ∧
    |κ₀| ≤ 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * Nfc.eval a₀ * |αf| + P₀ ^ (-C.H0) := by
  set β₀ := y.β s₀; set a₀ := refA ν β₀; set P₀ := refP ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀; set Δb₀ := deltaFlat ρ P₀ Δ₀
  set S₀ := PF.five β₀ hβ₀
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  -- Exact decomposition of `R₀ = (Ru₀, Rv₀)`: all `Fa₀` terms cancel!
  set Ru₀ := (y.state s₀).remRu PF ρ χ F T hβ₀
  set Rv₀ := (y.state s₀).remRv PF ρ χ F T hβ₀
  have hRu_eq : ∀ x, Ru₀ x = α₁ * S₀.phiU .frame1 x + α₂ * S₀.phiU .frame2 x + αf * S₀.phiU .fast x + ρ₀u x := fun x => by
    have hw : (y.state s₀).filtWu PF ρ χ F T hβ₀ x = Ru₀ x - y.k s₀ * refFaU ν β₀ x := rfl
    have h1 := hWu x; rw [hw, hk0] at h1; linarith only [h1]
  have hRv_eq : ∀ x, Rv₀ x = α₁ * S₀.phiV .frame1 x + α₂ * S₀.phiV .frame2 x + αf * S₀.phiV .fast x + ρ₀v x := fun x => by
    have hw : (y.state s₀).filtWv PF ρ χ F T hβ₀ x = Rv₀ x - y.k s₀ * refFaV ν β₀ x := rfl
    have h1 := hWv x; rw [hw, hk0] at h1; linarith only [h1]
  -- Continuity and `MemLp` of `Ru₀, Rv₀`, hence `ρ₀u, ρ₀v`!
  have hRu_cont : ContinuousOn Ru₀ (Ici 0) := by
    have h1 := (phi_continuousOn S₀ .frame1).1; have h2 := (phi_continuousOn S₀ .frame2).1
    have hf := (phi_continuousOn S₀ .fast).1
    have hρc : ContinuousOn ρ₀u (Ici 0) := hNeg.1.continuous.continuousOn
    exact (((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).add (continuousOn_const.mul hf)).add hρc |>.congr
      fun x _ => hRu_eq x
  have hRv_cont : ContinuousOn Rv₀ (Ici 0) := by
    have h1 := (phi_continuousOn S₀ .frame1).2; have h2 := (phi_continuousOn S₀ .frame2).2
    have hf := (phi_continuousOn S₀ .fast).2
    have hρc : ContinuousOn ρ₀v (Ici 0) := hNeg.2.1.continuous.continuousOn
    exact (((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).add (continuousOn_const.mul hf)).add hρc |>.congr
      fun x _ => hRv_eq x
  have hM_nn : 0 ≤ sp.CP.eval a₀ * P₀ * Δ₀ := mul_nonneg (mul_nonneg (sp.CP.eval_nonneg ha₀0.le) hP₀0.le) hΔ₀_pos.le
  have hRu_mem : MemLp (fun x => (Ru₀ x : ℂ)) 2 (ouMeasure a₀) :=
    memLp_of_contOn_poly (k := 2) ha₀0 hM_nn hRu_cont fun x hx => by
      have h := hT3_0 x hx; linarith only [h, abs_nonneg ((y.state s₀).filtWu PF ρ χ F T hβ₀ x),
        abs_nonneg ((y.state s₀).filtWv PF ρ χ F T hβ₀ x), abs_nonneg (Rv₀ x)]
  have hRv_mem : MemLp (fun x => (Rv₀ x : ℂ)) 2 (ouMeasure a₀) :=
    memLp_of_contOn_poly (k := 2) ha₀0 hM_nn hRv_cont fun x hx => by
      have h := hT3_0 x hx; linarith only [h, abs_nonneg ((y.state s₀).filtWu PF ρ χ F T hβ₀ x),
        abs_nonneg ((y.state s₀).filtWv PF ρ χ F T hβ₀ x), abs_nonneg (Ru₀ x)]
  have hφ1_m := phi_memLp_of_five S₀ .frame1
  have hφ2_m := phi_memLp_of_five S₀ .frame2
  have hφf_m := phi_memLp_of_five S₀ .fast
  have hρu_mem : MemLp (fun x => (ρ₀u x : ℂ)) 2 (ouMeasure a₀) := by
    have hfun : (fun x => (ρ₀u x : ℂ)) = fun x =>
        (Ru₀ x : ℂ) - (((α₁ : ℂ) * (S₀.phiU .frame1 x : ℂ) + (α₂ : ℂ) * (S₀.phiU .frame2 x : ℂ)) +
          (αf : ℂ) * (S₀.phiU .fast x : ℂ)) := by
      funext x; have h := hRu_eq x; have h' : ρ₀u x = Ru₀ x - ((α₁ * S₀.phiU .frame1 x + α₂ * S₀.phiU .frame2 x) + αf * S₀.phiU .fast x) := by linarith only [h]
      rw [h']; push_cast; ring
    rw [hfun]
    exact hRu_mem.sub (((hφ1_m.1.const_mul _).add (hφ2_m.1.const_mul _)).add (hφf_m.1.const_mul _))
  have hρv_mem : MemLp (fun x => (ρ₀v x : ℂ)) 2 (ouMeasure a₀) := by
    have hfun : (fun x => (ρ₀v x : ℂ)) = fun x =>
        (Rv₀ x : ℂ) - (((α₁ : ℂ) * (S₀.phiV .frame1 x : ℂ) + (α₂ : ℂ) * (S₀.phiV .frame2 x : ℂ)) +
          (αf : ℂ) * (S₀.phiV .fast x : ℂ)) := by
      funext x; have h := hRv_eq x; have h' : ρ₀v x = Rv₀ x - ((α₁ * S₀.phiV .frame1 x + α₂ * S₀.phiV .frame2 x) + αf * S₀.phiV .fast x) := by linarith only [h]
      rw [h']; push_cast; ring
    rw [hfun]
    exact hRv_mem.sub (((hφ1_m.2.const_mul _).add (hφ2_m.2.const_mul _)).add (hφf_m.2.const_mul _))
  -- Exact `H2Space a₀` identity `R₀X = α₁ • φ₁ + α₂ • φ₂ + αf • φf + ρ₀X`
  set R₀X : H2Space a₀ := (R10.toLpOU a₀ (fun x => (Ru₀ x : ℂ)), R10.toLpOU a₀ (fun x => (Rv₀ x : ℂ)))
  set ρ₀X : H2Space a₀ := (R10.toLpOU a₀ (fun x => (ρ₀u x : ℂ)), R10.toLpOU a₀ (fun x => (ρ₀v x : ℂ)))
  have hφ_toLp : ∀ j, (S₀.phi j : H2Space a₀) =
      (R10.toLpOU a₀ (fun x => (S₀.phiU j x : ℂ)), R10.toLpOU a₀ (fun x => (S₀.phiV j x : ℂ))) := fun j =>
    pair_eq_toLpOU_of_real (PF.coupled β₀ hβ₀).ha (R10.pairFormDomain.of_ouDomain (S₀.phi j).2) (S₀.hphi_real j)
  have hR₀X_eq : R₀X = (α₁ : ℂ) • (S₀.phi .frame1 : H2Space a₀) + (α₂ : ℂ) • (S₀.phi .frame2 : H2Space a₀) +
      (αf : ℂ) • (S₀.phi .fast : H2Space a₀) + ρ₀X := by
    ext1
    · change R10.toLpOU a₀ (fun x => (Ru₀ x : ℂ)) =
        (α₁ : ℂ) • (S₀.phi .frame1 : H2Space a₀).1 + (α₂ : ℂ) • (S₀.phi .frame2 : H2Space a₀).1 +
        (αf : ℂ) • (S₀.phi .fast : H2Space a₀).1 + R10.toLpOU a₀ (fun x => (ρ₀u x : ℂ))
      rw [hφ_toLp .frame1, hφ_toLp .frame2, hφ_toLp .fast]; dsimp only
      rw [R10.toLpOU_eq_of_memLp hRu_mem, R10.toLpOU_eq_of_memLp (a := a₀) hφ1_m.1,
        R10.toLpOU_eq_of_memLp (a := a₀) hφ2_m.1, R10.toLpOU_eq_of_memLp (a := a₀) hφf_m.1,
        R10.toLpOU_eq_of_memLp hρu_mem]
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
        ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
      congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRu_eq x]; push_cast; ring
    · change R10.toLpOU a₀ (fun x => (Rv₀ x : ℂ)) =
        (α₁ : ℂ) • (S₀.phi .frame1 : H2Space a₀).2 + (α₂ : ℂ) • (S₀.phi .frame2 : H2Space a₀).2 +
        (αf : ℂ) • (S₀.phi .fast : H2Space a₀).2 + R10.toLpOU a₀ (fun x => (ρ₀v x : ℂ))
      rw [hφ_toLp .frame1, hφ_toLp .frame2, hφ_toLp .fast]; dsimp only
      rw [R10.toLpOU_eq_of_memLp hRv_mem, R10.toLpOU_eq_of_memLp (a := a₀) hφ1_m.2,
        R10.toLpOU_eq_of_memLp (a := a₀) hφ2_m.2, R10.toLpOU_eq_of_memLp (a := a₀) hφf_m.2,
        R10.toLpOU_eq_of_memLp hρv_mem]
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
        ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
      congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRv_eq x]; push_cast; ring
  -- Negligible bounds at `β = β₀`: `|pinFnAt ρ₀| ≤ P₀^{-C.H0}` and `‖ρ₀X‖ ≤ P₀^{-C.H0}`
  have hNeg0 : |pinFnAt wPin ν β₀ ρ₀u ρ₀v| ≤ P₀ ^ (-C.H0) ∧ ‖ρ₀X‖ ≤ P₀ ^ (-C.H0) := by
    obtain ⟨hdom_ρ, hlam_ρ⟩ := hNeg.2.2 β₀ hβ₀ le_rfl
    have h := hlam_ρ a₀ ⟨by linarith only [ha₀0], by linarith only [ha₀0]⟩
    rw [div_self hP₀0.ne', Real.one_rpow, mul_one] at h
    have hcut_ge : -1 ≤ cutPoint C.Kout P₀ := by
      unfold cutPoint
      have hKout_nn : 0 ≤ C.Kout := by
        have h1 := C.hKout_eq
        have h2 : 0 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        linarith only [h1, h2, abs_nonneg innerC0]
      have hnum : -1 ≤ (C.Kout * Real.log P₀ - innerC0) / P₀ := by
        rw [le_div_iff₀ hP₀0]; have := mul_nonneg hKout_nn (Real.log_nonneg hP₀1)
        linarith only [this, (abs_le.mp abs_innerC0_le).2, hP₀8]
      linarith only [hnum]
    let res := (a₀ : ℂ) • ρ₀X - S₀.artOp ⟨ρ₀X, hdom_ρ⟩
    have hpnn : 0 ≤ prepFnNorm a₀ P₀ C.H C.Jsp C.Kout
        (fun x => (ouRep (PF.coupled β₀ hβ₀).ha res.1 |x|).re)
        (fun x => (ouRep (PF.coupled β₀ hβ₀).ha res.2 |x|).re) :=
      prepFnNorm_nonneg hP₀0.le hcut_ge _ _
    have hxnn : 0 ≤ √P₀ * x2Norm a₀ ρ₀u ρ₀v := mul_nonneg (Real.sqrt_nonneg _) (x2Norm_nonneg _ _ _)
    have hpinn : 0 ≤ P₀ * |pinFnAt wPin ν β₀ ρ₀u ρ₀v| := mul_nonneg hP₀0.le (abs_nonneg _)
    have hsq1 : 1 ≤ √P₀ := by have := Real.sqrt_le_sqrt hP₀1; rwa [Real.sqrt_one] at this
    refine ⟨(le_mul_of_one_le_left (abs_nonneg _) hP₀1).trans (by linarith only [h, hpnn, hxnn]), ?_⟩
    have hnorm := norm_pair_toLpOU_le_x2Norm hρu_mem hρv_mem
    have hx2_le : x2Norm a₀ ρ₀u ρ₀v ≤ P₀ ^ (-C.H0) :=
      (le_mul_of_one_le_left (x2Norm_nonneg _ _ _) hsq1).trans (by linarith only [h, hpnn, hpinn])
    exact hnorm.trans hx2_le
  -- Bound `|α₁|, |α₂|, |αf|` via biorthogonality `S₀.hbiorth` and `(T8)`
  have hP0_H0_8 : P₀ ^ (-C.H0) ≤ P₀ ^ (-8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [C.hH0])
  have hP0_1_8 : P₀ * P₀ ^ (-8 : ℝ) = P₀ ^ (-7 : ℝ) := by
    calc P₀ * P₀ ^ (-8 : ℝ) = P₀ ^ (1 : ℝ) * P₀ ^ (-8 : ℝ) := by rw [Real.rpow_one]
      _ = P₀ ^ (1 + (-8 : ℝ)) := (Real.rpow_add hP₀0 1 (-8)).symm
      _ = P₀ ^ (-7 : ℝ) := by norm_num
  have hpsi_apply : ∀ j ∈ unstableModes,
      S₀.psiFn j Ru₀ Rv₀ = (if j = .frame1 then α₁ else if j = .frame2 then α₂ else αf) + S₀.psiFn j ρ₀u ρ₀v := fun j hj => by
    unfold FiveModeData.psiFn
    change (S₀.psi j R₀X).re = _
    rw [hR₀X_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      S₀.hbiorth j .frame1, S₀.hbiorth j .frame2, S₀.hbiorth j .fast]
    simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;>
      (simp [smul_eq_mul, Complex.add_re, Complex.ofReal_re]; rfl)
  have hα1 : |α₁| ≤ sp.eps1 * Δb₀ + 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by
    have h1 := hpsi_apply .frame1 (by simp [unstableModes]); simp only [↓reduceIte] at h1
    have hfr : (y.state s₀).frameA PF ρ χ F T hβ₀ .frame1 = S₀.psiFn .frame1 Ru₀ Rv₀ := by
      unfold ChartState.frameA; change S₀.pinCoeff .frame1 * S₀.psiFn .frame1 Ru₀ Rv₀ = _
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), one_mul]
    have hρ : |S₀.psiFn .frame1 ρ₀u ρ₀v| ≤ 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by
      have hb : |S₀.psiFn .frame1 ρ₀u ρ₀v| ≤ ‖S₀.psi .frame1‖ * ‖ρ₀X‖ :=
        (Complex.abs_re_le_norm _).trans ((S₀.psi .frame1).le_opNorm ρ₀X)
      have hps := hpsi_fr .frame1 (by simp [frameModes])
      calc |S₀.psiFn .frame1 ρ₀u ρ₀v| ≤ (2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀) * P₀ ^ (-8 : ℝ) :=
            hb.trans (mul_le_mul hps (hNeg0.2.trans hP0_H0_8) (norm_nonneg _)
              (by have := Npin.eval_nonneg ha₀0.le; have := Np₀.eval_nonneg ha₀0.le; positivity))
        _ = 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * (P₀ * P₀ ^ (-8 : ℝ)) := by ring
        _ = 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by rw [hP0_1_8]
    have htri : |α₁| ≤ |S₀.psiFn .frame1 Ru₀ Rv₀| + |S₀.psiFn .frame1 ρ₀u ρ₀v| := by
      rw [show α₁ = S₀.psiFn .frame1 Ru₀ Rv₀ - S₀.psiFn .frame1 ρ₀u ρ₀v by linarith only [h1]]
      exact abs_sub _ _
    rw [hfr] at hT8_0
    linarith only [htri, hT8_0.1, hρ]
  have hα2 : |α₂| ≤ sp.eps2 * Δb₀ + 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by
    have h1 := hpsi_apply .frame2 (by simp [unstableModes]); simp only [show ModeIdx.frame2 ≠ .frame1 by decide, ↓reduceIte] at h1
    have hfr : (y.state s₀).frameA PF ρ χ F T hβ₀ .frame2 = S₀.psiFn .frame2 Ru₀ Rv₀ := by
      unfold ChartState.frameA; change S₀.pinCoeff .frame2 * S₀.psiFn .frame2 Ru₀ Rv₀ = _
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), one_mul]
    have hρ : |S₀.psiFn .frame2 ρ₀u ρ₀v| ≤ 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by
      have hb : |S₀.psiFn .frame2 ρ₀u ρ₀v| ≤ ‖S₀.psi .frame2‖ * ‖ρ₀X‖ :=
        (Complex.abs_re_le_norm _).trans ((S₀.psi .frame2).le_opNorm ρ₀X)
      have hps := hpsi_fr .frame2 (by simp [frameModes])
      calc |S₀.psiFn .frame2 ρ₀u ρ₀v| ≤ (2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀) * P₀ ^ (-8 : ℝ) :=
            hb.trans (mul_le_mul hps (hNeg0.2.trans hP0_H0_8) (norm_nonneg _)
              (by have := Npin.eval_nonneg ha₀0.le; have := Np₀.eval_nonneg ha₀0.le; positivity))
        _ = 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * (P₀ * P₀ ^ (-8 : ℝ)) := by ring
        _ = 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by rw [hP0_1_8]
    have htri : |α₂| ≤ |S₀.psiFn .frame2 Ru₀ Rv₀| + |S₀.psiFn .frame2 ρ₀u ρ₀v| := by
      rw [show α₂ = S₀.psiFn .frame2 Ru₀ Rv₀ - S₀.psiFn .frame2 ρ₀u ρ₀v by linarith only [h1]]
      exact abs_sub _ _
    rw [hfr] at hT8_0
    linarith only [htri, hT8_0.2.1, hρ]
  have hαf : |αf| ≤ sp.Pf.recip a₀ * Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ) := by
    have h1 := hpsi_apply .fast (by simp [unstableModes])
    simp only [show ModeIdx.fast ≠ .frame1 by decide, show ModeIdx.fast ≠ .frame2 by decide, ↓reduceIte] at h1
    have hρ : |S₀.psiFn .fast ρ₀u ρ₀v| ≤ C0 * P₀ ^ (-8 : ℝ) := by
      have hb : |S₀.psiFn .fast ρ₀u ρ₀v| ≤ ‖S₀.psi .fast‖ * ‖ρ₀X‖ :=
        (Complex.abs_re_le_norm _).trans ((S₀.psi .fast).le_opNorm ρ₀X)
      exact hb.trans (mul_le_mul hpsi_fa (hNeg0.2.trans hP0_H0_8) (norm_nonneg _) hC0.le)
    have htri : |αf| ≤ |S₀.psiFn .fast Ru₀ Rv₀| + |S₀.psiFn .fast ρ₀u ρ₀v| := by
      rw [show αf = S₀.psiFn .fast Ru₀ Rv₀ - S₀.psiFn .fast ρ₀u ρ₀v by linarith only [h1]]
      exact abs_sub _ _
    have hfa : (y.state s₀).fastZf PF ρ χ F T hβ₀ = S₀.psiFn .fast Ru₀ Rv₀ := rfl
    rw [hfa] at hT8_0
    linarith only [htri, hT8_0.2.2, hρ]
  -- Exact formula for `κ₀` via `S₀.ellCLM R₀X` → `Ninit`-independent bound!
  have hκ₀_eq : κ₀ = α₁ * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
      α₂ * (S₀.pinCoeff .frame2 - S₀.kMode .frame2) +
      αf * (S₀.pinCoeff .fast - S₀.kMode .fast) + pinFnAt wPin ν β₀ ρ₀u ρ₀v := by
    have hell := congrArg (fun u => (S₀.ellCLM u).re) hR₀X_eq
    have hL : (S₀.ellCLM R₀X).re = y.k s₀ := by
      rw [ellCLM_toLpOU_eq_pinFnAt S₀ hRv_mem, Complex.ofReal_re, ← hH3_k0]
    have hφc : ∀ j, S₀.ellCLM (S₀.phi j : H2Space a₀) = (S₀.pinCoeff j : ℂ) := fun j => by
      rw [hφ_toLp j, ellCLM_toLpOU_eq_pinFnAt S₀ (phi_memLp_of_five S₀ j).2, ← pinCoeff_eq_pinFnAt S₀ j]
    rw [hL, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      hφc .frame1, hφc .frame2, hφc .fast, ellCLM_toLpOU_eq_pinFnAt S₀ hρv_mem] at hell
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hell
    linarith only [hell, hk0]
  have hframe_diff : ∀ j ∈ frameModes, |S₀.pinCoeff j - S₀.kMode j| ≤ 3 * a₀ * P₀⁻¹ := fun j hj => by
    have hlam : 9 / 10 * a₀ ≤ S₀.eig j ∧ S₀.eig j ≤ 22 / 10 * a₀ := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨hlam1.1, by linarith only [hlam1.2, ha₀0]⟩
      · exact ⟨by linarith only [hlam2.1, ha₀0], hlam2.2⟩
    have hcj : S₀.pinCoeff j = 1 := pinCoeff_frame_eq_one S₀ hj
    have hpos : 0 < S₀.eig j + P₀ := by linarith only [hlam.1, ha₀5, hP₀8]
    have hle : |S₀.eig j| ≤ 3 * a₀ := by rw [abs_le]; constructor <;> linarith only [hlam.1, hlam.2, ha₀5]
    have heq : S₀.pinCoeff j - S₀.kMode j = S₀.eig j / (S₀.eig j + P₀) := by
      unfold FiveModeData.kMode; change S₀.pinCoeff j - P₀ * S₀.pinCoeff j / (S₀.eig j + P₀) = _
      rw [hcj]; field_simp [hpos.ne']; ring
    rw [heq, abs_div, abs_of_pos hpos, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) hle hP₀0 (by linarith only [hlam.1, ha₀5])
  have hfast_diff : |S₀.pinCoeff .fast - S₀.kMode .fast| ≤ 2 * Nfc.eval a₀ := by
    have h1 := abs_sub (S₀.pinCoeff .fast) (S₀.kMode .fast)
    have h2 : |S₀.kMode .fast| ≤ Nfc.eval a₀ := hkf_bd.trans (div_le_self (Nfc.eval_nonneg ha₀0.le) hP₀1)
    linarith only [h1, hcf_bd, h2]
  have hκ₀_bd : |κ₀| ≤ 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * Nfc.eval a₀ * |αf| + P₀ ^ (-C.H0) := by
    rw [hκ₀_eq]
    have t1 := abs_add_le (α₁ * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
      α₂ * (S₀.pinCoeff .frame2 - S₀.kMode .frame2) + αf * (S₀.pinCoeff .fast - S₀.kMode .fast)) (pinFnAt wPin ν β₀ ρ₀u ρ₀v)
    have t2 := abs_add_le (α₁ * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
      α₂ * (S₀.pinCoeff .frame2 - S₀.kMode .frame2)) (αf * (S₀.pinCoeff .fast - S₀.kMode .fast))
    have t3 := abs_add_le (α₁ * (S₀.pinCoeff .frame1 - S₀.kMode .frame1))
      (α₂ * (S₀.pinCoeff .frame2 - S₀.kMode .frame2))
    rw [abs_mul] at t2; rw [abs_mul, abs_mul] at t3
    have d1 := mul_le_mul_of_nonneg_left (hframe_diff .frame1 (by simp [frameModes])) (abs_nonneg α₁)
    have d2 := mul_le_mul_of_nonneg_left (hframe_diff .frame2 (by simp [frameModes])) (abs_nonneg α₂)
    have df := mul_le_mul_of_nonneg_left hfast_diff (abs_nonneg αf)
    linarith only [t1, t2, t3, d1, d2, df, hNeg0.1]
  exact ⟨hρu_mem, hρv_mem, hα1, hα2, hαf, hκ₀_bd⟩

/-- `Tendsto (fun β => (refP ν β) ^ (-ξ₀) * sp.frakC (refA ν β)) atTop (𝓝 0)` for any `ξ₀ > 0`. -/
private lemma tendsto_vartheta_frakC {ν ξ₀ : ℝ} (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hξ₀ : 0 < ξ₀)
    (sp : SharpTubeParams) :
    Tendsto (fun β => (refP ν β) ^ (-ξ₀) * sp.frakC (refA ν β)) atTop (𝓝 0) := by
  let Pfrak : PosPoly := PosPoly.add (PosPoly.const 1 one_pos)
    (PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.add sp.CP sp.CG) sp.K1) sp.Xstar)
      ((PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.const 1 one_pos) sp.CD) sp.CZ)
        (PosPoly.add sp.K (PosPoly.const 1 one_pos))).pow 2))
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨βsm, hβsm⟩ := eventually_poly_rpow_neg_le hν12 hν1 hξ₀ (half_pos hε) Pfrak
  refine ⟨max (max βsc βsm) 1, fun β hβ => ?_⟩
  have hsc := hsc_all β ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hβ)
  have hsm := hβsm β ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ)
  have ha0 : 0 < refA ν β := by linarith only [hsc.1]
  have hP0 : 0 < refP ν β := by linarith only [hsc.2.2.2.2.1]
  have hβP : β ≤ refP ν β := hsc.2.2.2.2.2.1
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hβ)
  have hfrak_nn : 0 ≤ sp.frakC (refA ν β) := by
    unfold SharpTubeParams.frakC
    have := sp.CP.eval_nonneg ha0.le; have := sp.CG.eval_nonneg ha0.le
    have := sp.K1.eval_nonneg ha0.le; have := sp.Xstar.eval_nonneg ha0.le; positivity
  have hfrak_le : sp.frakC (refA ν β) ≤ Pfrak.eval (refA ν β) := by
    unfold SharpTubeParams.frakC; dsimp only [Pfrak]
    simp only [PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; linarith only []
  have hrp : (refP ν β) ^ (-ξ₀) ≤ β ^ (-ξ₀) :=
    Real.rpow_le_rpow_of_nonpos hβpos hβP (by linarith only [hξ₀])
  have hval_nn : 0 ≤ (refP ν β) ^ (-ξ₀) * sp.frakC (refA ν β) :=
    mul_nonneg (Real.rpow_nonneg hP0.le _) hfrak_nn
  have hval_le : (refP ν β) ^ (-ξ₀) * sp.frakC (refA ν β) ≤ ε / 2 :=
    (mul_le_mul hrp hfrak_le hfrak_nn (Real.rpow_nonneg hβpos.le _)).trans (by linarith only [hsm])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
  linarith only [hval_le, hε]

/-- Opaque smallness threshold lemma hiding all composite `PosPoly` constructions from `uc8_ambient_of`. -/
private lemma ambient_decay_thresholds {ν : ℝ} {ρ : ℕ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hp1 : 1 < pExp ρ)
    (M₀ Np₀ N_ode N_init N_neg Nfc Npin NFa Nθ Nsharp : PosPoly) (sp : SharpTubeParams)
    {ξ₀ ce_hi cM0 cBlo C0 : ℝ}
    (hξ₀ : 0 < ξ₀) (hce : 0 < ce_hi) (hcM0 : 0 < cM0) (hcBlo : 0 < cBlo) (hC0 : 0 < C0) :
    ∃ βsm : ℝ, ∀ β ≥ βsm,
      let a := refA ν β
      let spC := sp.frakC a
      -- (0) `Δ ≤ 1 / 2` and `ce_hi * a * β ^ (-pExp ρ) ≤ 1`
      M₀.eval a * β ^ (-(pExp ρ - 1)) ≤ 1 / 2 ∧
      ce_hi * (1 + a) * β ^ (-pExp ρ) ≤ 1 ∧
      -- (Y1) Unstable frame modes
      (sp.eps1 + sp.eps2) * N_ode.eval a * Np₀.eval a * (1 + a) * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (Y2) Causal interior `4 * interiorTheta`
      4 * Nθ.eval a * (M₀.eval a + 2 * (ce_hi + 1024) / cM0 * (1 + a) ^ 4 + 1024 * (1 + a) ^ 3 +
        2 * ce_hi * (1 + a) ^ 2 + 1 + 1024 * (1 + a) ^ 3 + (cBlo * cM0)⁻¹ + 1) *
        (2 * (1 + a)) * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (Y3) Pair atom `|εs * y.k s|`
      4 * (ce_hi + 1024) * (1 + a) ^ 4 * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (Y4) Initial `Y` pieces (frame, fast, filter non-leading, negligible)
      2 * ce_hi * (1 + a) ^ 2 * N_init.eval a * Np₀.eval a *
        ((sp.eps1 + sp.eps2) + 4 * Npin.eval a * Np₀.eval a * (1 + a) * cM0⁻¹) * β ^ (-ξ₀) ≤ 1 / 16 ∧
      N_init.eval a * (ce_hi * (1 + a) * (2 * (1 + a)) + C0 * ce_hi * (1 + a) * cM0⁻¹) * β ^ (-ξ₀) ≤ 1 / 16 ∧
      (2 * N_init.eval a * Nfc.eval a * ce_hi * (1 + a) * (2 * (1 + a)) +
        2 * N_init.eval a * (3 * (1 + a) * (sp.eps1 + sp.eps2) +
          (12 * (1 + a) ^ 2 * Npin.eval a * Np₀.eval a + 2 * Nfc.eval a * C0 + 1) * cM0⁻¹)) *
        β ^ (-ξ₀) ≤ 1 / 16 ∧
      N_neg.eval a * cM0⁻¹ * β ^ (-ξ₀) ≤ 1 / 16 ∧
      -- (X1) `|k| ‖Fa‖` + unstable `X²`
      (2 * sp.K.eval a * NFa.eval a * cM0⁻¹ +
        4 * (sp.eps1 + sp.eps2) * (Npin.eval a + NFa.eval a) * cM0⁻¹ +
        4 * (1 + Nfc.eval a * NFa.eval a)) * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (X2) Sharp `X²` causal interior
      4 * Nsharp.eval a * (1 + 1 + 2 * (ce_hi + 1024) * (1 + a) ^ 4 * (2 * (1 + a)) +
        1024 * (1 + a) ^ 3 + cM0 ^ (-2 : ℝ)) * spC * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (X3) Initial `X²` pieces (frame, fast, filter, negligible)
      4 * N_init.eval a * Np₀.eval a *
        ((sp.eps1 + sp.eps2) * (2 * ce_hi * (1 + a) ^ 2 / cM0) +
          4 * Npin.eval a * Np₀.eval a * (1 + a) * (2 * ce_hi * (1 + a) ^ 2) * cM0 ^ (-2 : ℝ)) *
        β ^ (-ξ₀) ≤ 1 / 16 ∧
      4 * N_init.eval a * (2 * ce_hi * (1 + a) ^ 2 / cM0 +
        2 * ce_hi * (1 + a) ^ 2 * C0 * cM0 ^ (-2 : ℝ)) * β ^ (-ξ₀) ≤ 1 / 16 ∧
      4 * N_init.eval a * ((3 * (1 + a) * (sp.eps1 + sp.eps2) + 2 * Nfc.eval a) *
          (1 + 2 * ce_hi * (1 + a) ^ 2 / cM0) +
        (12 * (1 + a) ^ 2 * Npin.eval a * Np₀.eval a + 2 * Nfc.eval a * C0 + 1) *
          (1 + 2 * ce_hi * (1 + a) ^ 2) * cM0 ^ (-2 : ℝ)) * β ^ (-ξ₀) ≤ 1 / 8 ∧
      4 * N_neg.eval a * cM0 ^ (-2 : ℝ) * β ^ (-ξ₀) ≤ 1 / 4 := by
  let A1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  let A2 : PosPoly := A1.pow 2
  let A3 : PosPoly := A1.pow 3
  let A4 : PosPoly := A1.pow 4
  let Pfrak : PosPoly := PosPoly.add (PosPoly.const 1 one_pos)
    (PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.add sp.CP sp.CG) sp.K1) sp.Xstar)
      ((PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.const 1 one_pos) sp.CD) sp.CZ)
        (PosPoly.add sp.K (PosPoly.const 1 one_pos))).pow 2))
  let epsSum : ℝ := sp.eps1 + sp.eps2
  have hepsS : 0 < epsSum := add_pos sp.heps1 sp.heps2
  -- Build one dominating `PosPoly` for each `β ^ (-ξ₀)` clause, plus 2 for `(0)`
  let P0b : PosPoly := PosPoly.mul (PosPoly.const ce_hi hce) A1
  let PY1 : PosPoly := PosPoly.mul (PosPoly.const epsSum hepsS) (PosPoly.mul N_ode (PosPoly.mul Np₀ A1))
  let PY2_in : PosPoly := PosPoly.add M₀ (PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * (ce_hi + 1024) / cM0) (by positivity)) A4) (PosPoly.add
    (PosPoly.mul (PosPoly.const 1024 (by norm_num)) A3) (PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) A2) (PosPoly.add
    (PosPoly.const 1 one_pos) (PosPoly.add
    (PosPoly.mul (PosPoly.const 1024 (by norm_num)) A3) (PosPoly.add
    (PosPoly.const (cBlo * cM0)⁻¹ (by positivity)) (PosPoly.const 1 one_pos)))))))
  let PY2 : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num))
    (PosPoly.mul Nθ (PosPoly.mul PY2_in (PosPoly.mul (PosPoly.const 2 (by norm_num)) A1)))
  let PY3 : PosPoly := PosPoly.mul (PosPoly.const (4 * (ce_hi + 1024)) (by positivity)) A4
  let PpinA : PosPoly := PosPoly.mul Npin (PosPoly.mul Np₀ A1)
  let PY4a : PosPoly := PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity))
    (PosPoly.mul A2 (PosPoly.mul N_init (PosPoly.mul Np₀
      (PosPoly.add (PosPoly.const epsSum hepsS)
        (PosPoly.mul (PosPoly.const (4 * cM0⁻¹) (by positivity)) PpinA)))))
  let PY4b : PosPoly := PosPoly.mul N_init (PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) A2)
    (PosPoly.mul (PosPoly.const (C0 * ce_hi * cM0⁻¹) (by positivity)) A1))
  let PRk : PosPoly := PosPoly.add
    (PosPoly.mul (PosPoly.const (12 : ℝ) (by norm_num)) (PosPoly.mul A2 (PosPoly.mul Npin Np₀)))
    (PosPoly.add (PosPoly.mul (PosPoly.const (2 * C0) (by positivity)) Nfc) (PosPoly.const 1 one_pos))
  let PY4c : PosPoly := PosPoly.add
    (PosPoly.mul (PosPoly.const (4 * ce_hi) (by positivity)) (PosPoly.mul N_init (PosPoly.mul Nfc A2)))
    (PosPoly.mul (PosPoly.const 2 (by norm_num)) (PosPoly.mul N_init (PosPoly.add
      (PosPoly.mul (PosPoly.const (3 * epsSum) (by positivity)) A1)
      (PosPoly.mul (PosPoly.const cM0⁻¹ (by positivity)) PRk))))
  let PY4d : PosPoly := PosPoly.mul (PosPoly.const cM0⁻¹ (by positivity)) N_neg
  let PX1 : PosPoly := PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * cM0⁻¹) (by positivity)) (PosPoly.mul sp.K NFa)) (PosPoly.add
    (PosPoly.mul (PosPoly.const (4 * epsSum * cM0⁻¹) (by positivity)) (PosPoly.add Npin NFa))
    (PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.add (PosPoly.const 1 one_pos) (PosPoly.mul Nfc NFa))))
  let PX2_in : PosPoly := PosPoly.add (PosPoly.const 2 (by norm_num)) (PosPoly.add
    (PosPoly.mul (PosPoly.const (4 * (ce_hi + 1024)) (by positivity)) (PosPoly.mul A4 A1)) (PosPoly.add
    (PosPoly.mul (PosPoly.const 1024 (by norm_num)) A3) (PosPoly.const (cM0 ^ (-2 : ℝ)) (by positivity))))
  let PX2 : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.mul Nsharp (PosPoly.mul PX2_in Pfrak))
  let PX3a : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.mul N_init (PosPoly.mul Np₀
    (PosPoly.add
      (PosPoly.mul (PosPoly.const (epsSum * (2 * ce_hi / cM0)) (by positivity)) A2)
      (PosPoly.mul (PosPoly.const (8 * ce_hi * cM0 ^ (-2 : ℝ)) (by positivity)) (PosPoly.mul PpinA A2)))))
  let PX3b : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.mul N_init
    (PosPoly.mul (PosPoly.const (2 * ce_hi / cM0 + 2 * ce_hi * C0 * cM0 ^ (-2 : ℝ)) (by positivity)) A2))
  let PX3c : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.mul N_init (PosPoly.add
    (PosPoly.mul (PosPoly.add (PosPoly.mul (PosPoly.const (3 * epsSum) (by positivity)) A1)
      (PosPoly.mul (PosPoly.const 2 (by norm_num)) Nfc))
      (PosPoly.add (PosPoly.const 1 one_pos) (PosPoly.mul (PosPoly.const (2 * ce_hi / cM0) (by positivity)) A2)))
    (PosPoly.mul PRk (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos)
      (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) A2))
      (PosPoly.const (cM0 ^ (-2 : ℝ)) (by positivity))))))
  let PX3d : PosPoly := PosPoly.mul (PosPoly.const (4 * cM0 ^ (-2 : ℝ)) (by positivity)) N_neg
  -- Combine ALL `β ^ (-ξ₀)` polynomials into ONE sum `P_all`, requiring `P_all.eval a * β ^ (-ξ₀) ≤ 1 / 16`!
  let P_all : PosPoly := PosPoly.add (PosPoly.add (PosPoly.add PY1 PY2) (PosPoly.add PY3 PY4a))
    (PosPoly.add (PosPoly.add (PosPoly.add PY4b PY4c) (PosPoly.add PY4d PX1))
      (PosPoly.add (PosPoly.add PX2 PX3a) (PosPoly.add (PosPoly.add PX3b PX3c) PX3d)))
  obtain ⟨β0a, hβ0a⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) (by norm_num : (0 : ℝ) < 1 / 2) M₀
  obtain ⟨β0b, hβ0b⟩ := eventually_poly_rpow_neg_le hν12 hν1 (by linarith only [hp1] : 0 < pExp ρ) one_pos P0b
  obtain ⟨βall, hβall⟩ := eventually_poly_rpow_neg_le hν12 hν1 hξ₀ (by norm_num : (0 : ℝ) < 1 / 16) P_all
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  refine ⟨max (max β0a β0b) (max βall βsc), fun β hβ => ?_⟩
  have h0a := hβ0a β ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hβ)
  have h0b := hβ0b β ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ)
  have hall := hβall β ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hβ)
  have hsc := hsc_all β ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ)
  set a := refA ν β
  have ha0 : 0 < a := by linarith only [hsc.1]
  have hβpos : 0 < β := by
    have := hsc.2.2.2.1
    by_contra hle; push Not at hle
    have h1 : Real.log β ≤ 0 := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · exfalso; have h2 := hsc.2.2.2.2.1; have h3 := hsc.2.2.2.2.2.2.1; nlinarith only [h2, h3, ha0, hlt]
    linarith only [this, h1]
  have hA1 : A1.eval a = 1 + a := by dsimp only [A1]; rw [PosPoly.eval_linear]; ring
  have hA2 : A2.eval a = (1 + a) ^ 2 := by dsimp only [A2]; rw [PosPoly.eval_pow, hA1]
  have hA3 : A3.eval a = (1 + a) ^ 3 := by dsimp only [A3]; rw [PosPoly.eval_pow, hA1]
  have hA4 : A4.eval a = (1 + a) ^ 4 := by dsimp only [A4]; rw [PosPoly.eval_pow, hA1]
  have hPfrak : sp.frakC a ≤ Pfrak.eval a := by
    unfold SharpTubeParams.frakC; dsimp only [Pfrak]
    simp only [PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; linarith only []
  have hrp_nn : 0 ≤ β ^ (-ξ₀) := Real.rpow_nonneg hβpos.le _
  have hle_of : ∀ P : PosPoly, P.eval a ≤ P_all.eval a → P.eval a * β ^ (-ξ₀) ≤ 1 / 16 := fun P hP =>
    (mul_le_mul_of_nonneg_right hP hrp_nn).trans hall
  -- Every summand of `P_all` is nonnegative, so `P.eval a ≤ P_all.eval a`
  have hnn : ∀ P : PosPoly, 0 ≤ P.eval a := fun P => P.eval_nonneg ha0.le
  have hPall_eq : P_all.eval a = PY1.eval a + PY2.eval a + PY3.eval a + PY4a.eval a +
      PY4b.eval a + PY4c.eval a + PY4d.eval a + PX1.eval a + PX2.eval a + PX3a.eval a +
      PX3b.eval a + PX3c.eval a + PX3d.eval a := by
    dsimp only [P_all]; simp only [PosPoly.eval_add]; ring
  have hbound : ∀ (P : PosPoly) (rhs : ℝ), P.eval a ≤ P_all.eval a → (1 / 16 : ℝ) ≤ rhs →
      P.eval a * β ^ (-ξ₀) ≤ rhs := fun P rhs hP hrhs => (hle_of P hP).trans hrhs
  refine ⟨h0a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [P0b] at h0b; rw [PosPoly.eval_mul, PosPoly.eval_const, hA1] at h0b; exact h0b
  · have h1 := hbound PY1 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    dsimp only [PY1, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const, hA1] at h1; linarith only [h1]
  · have h1 := hbound PY2 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    dsimp only [PY2, PY2_in] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2, hA3, hA4] at h1; linarith only [h1]
  · have h1 := hbound PY3 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    dsimp only [PY3] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const, hA4] at h1; linarith only [h1]
  · have h1 := hbound PY4a (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PY4a, PpinA, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1; linarith only [h1]
  · have h1 := hbound PY4b (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PY4b] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1; linarith only [h1]
  · have h1 := hbound PY4c (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PY4c, PRk, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1; linarith only [h1]
  · have h1 := hbound PY4d (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PY4d] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const] at h1; linarith only [h1]
  · have h1 := hbound PX1 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    dsimp only [PX1, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const] at h1; linarith only [h1]
  · have h1 := hbound PX2 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    have hcoeff_nn : 0 ≤ 4 * Nsharp.eval a * (1 + 1 + 2 * (ce_hi + 1024) * (1 + a) ^ 4 * (2 * (1 + a)) +
        1024 * (1 + a) ^ 3 + cM0 ^ (-2 : ℝ)) := by have := Nsharp.eval_nonneg ha0.le; positivity
    have h2 : 4 * Nsharp.eval a * (1 + 1 + 2 * (ce_hi + 1024) * (1 + a) ^ 4 * (2 * (1 + a)) +
        1024 * (1 + a) ^ 3 + cM0 ^ (-2 : ℝ)) * sp.frakC a ≤ PX2.eval a := by
      have hm := mul_le_mul_of_nonneg_left hPfrak hcoeff_nn
      dsimp only [PX2, PX2_in]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA3, hA4]
      linarith only [hm]
    exact (mul_le_mul_of_nonneg_right h2 hrp_nn).trans h1
  · have h1 := hbound PX3a (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PX3a, PpinA, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1
    exact (le_of_eq (by ring)).trans h1
  · have h1 := hbound PX3b (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PX3b] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const, hA2] at h1
    exact (le_of_eq (by ring)).trans h1
  · have h1 := hbound PX3c (1 / 8) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3d]) (by norm_num)
    dsimp only [PX3c, PRk, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1
    exact (le_of_eq (by ring)).trans h1
  · have h1 := hbound PX3d (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c]) (by norm_num)
    dsimp only [PX3d] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const] at h1; linarith only [h1]

/-- Pure-`ℝ` initial-layer `Y` bound (Part A4 of `#58 uc8:ambient`): combines the 4 initial-layer
pieces (`frame 1+2`, `fast`, `filter pair`, `negligible`) without any `AugSpace`/`FiveModeData` terms. -/
private lemma ambient_initial_Y
    {a₀ P₀ Ps β₀ Δ₀ Δs Js t e0 c_init c_neg c_comb ξ₀ ω0 pE H0 ce_hi cM0 C0 : ℝ}
    {α₁ α₂ αf κ₀ y_init y_o1 y_o2 y_of y_op y_oρ ϖ1 ϖ2 : ℝ}
    {nInit0 nInitS nNeg0 nfc0 nfcS npin0 np0_0 pf0 pfs eps1 eps2 frakCs : ℝ}
    (ha₀0 : 0 < a₀) (hP₀1 : 1 ≤ P₀) (hP₀0 : 0 < P₀) (hPs0 : 0 < Ps)
    (hβ01 : 1 ≤ β₀) (hβ₀_pos : 0 < β₀) (hΔ₀_pos : 0 < Δ₀) (hΔs_pos : 0 < Δs)
    (hJs_pos : 0 < Js) (he0nn : 0 ≤ e0) (he0_le1 : e0 ≤ 1)
    (hcM0 : 0 < cM0) (hce_hi : 0 < ce_hi) (hC0 : 0 < C0) (hpf_pos : 0 < pfs)
    (hpf0_le1 : pf0 ≤ 1) (hpf0_nn : 0 ≤ pf0)
    (heps1 : 0 < eps1) (heps2 : 0 < eps2) (hfrak1 : 1 ≤ frakCs)
    (hnInit0 : 0 ≤ nInit0) (hnInitS : 0 ≤ nInitS) (hnInit_m : nInit0 ≤ nInitS)
    (hnNeg0 : 0 ≤ nNeg0) (hnfc0 : 0 ≤ nfc0) (hnfcS : 0 ≤ nfcS) (hnfc_m : nfc0 ≤ nfcS)
    (hnpin0 : 0 ≤ npin0) (hnp0_0 : 0 ≤ np0_0) (hy_op_nn : 0 ≤ y_op)
    (hξ₀_pos : 0 < ξ₀) (h4ξ_ω0 : 4 * ξ₀ ≤ ω0) (hω0_le2 : ω0 ≤ 2) (h2ξ_half : 2 * ξ₀ ≤ 1 / 2) (hp1 : 1 < pE)
    (hP0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → P₀ ^ (-r) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀))
    (hβ0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → β₀ ^ (-r) ≤ 2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀))
    (hP0_m7_Δ0 : P₀ ^ (-7 : ℝ) ≤ cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀)
    (hP0_m8_Δ0 : P₀ ^ (-8 : ℝ) ≤ cM0⁻¹ * P₀ ^ (-7 : ℝ) * Δ₀)
    (hP0_mH0_8 : P₀ ^ (-H0) ≤ P₀ ^ (-8 : ℝ))
    (hexp_ci : Real.exp (-(c_init * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (hexp_cn : Real.exp (-(c_neg * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (hexp_Ps_c : Real.exp (-(Ps * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (he0_ub : e0 ≤ ce_hi * a₀ * β₀ ^ (-pE))
    (he0_P0 : e0 * P₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2)
    (habs_Δ : Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t)) ≤ Ps ^ (-ξ₀) * Δs)
    (habs_lead : Js * (pf0 / pfs) * (Δ₀ / Δs) * Real.exp (-(Ps * t)) ≤ 1)
    (hinit_Y_tri : y_init ≤ |α₁| * y_o1 + |α₂| * y_o2 + |αf| * y_of + |κ₀| * y_op + y_oρ)
    (hϖ1 : ϖ1 ≤ np0_0 * P₀ ^ (ω0 / 2)) (hϖ2 : ϖ2 ≤ np0_0 * P₀ ^ (ω0 / 2))
    (ho1 : y_o1 ≤ nInit0 * ϖ1 * e0 * P₀ * Real.exp (-(c_init * a₀ * t)))
    (ho2 : y_o2 ≤ nInit0 * ϖ2 * e0 * P₀ * Real.exp (-(c_init * a₀ * t)))
    (hof : y_of ≤ nInit0 * e0 * P₀ * Real.exp (-(c_init * a₀ * t)))
    (hop : y_op ≤ nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t))))
    (hoρ : y_oρ ≤ nNeg0 * P₀ ^ (-H0) * Real.exp (-(c_neg * a₀ * t)))
    (hα1_bd : |α₁| ≤ eps1 * (Δ₀ * P₀ ^ (-ω0)) + 2 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ))
    (hα2_bd : |α₂| ≤ eps2 * (Δ₀ * P₀ ^ (-ω0)) + 2 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ))
    (hαf_bd : |αf| ≤ pf0 * Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ))
    (hκ₀_bd : |κ₀| ≤ 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * nfc0 * |αf| + P₀ ^ (-H0))
    (hsm4a : 2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
      ((eps1 + eps2) + 4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm4b : nInit0 * (ce_hi * (1 + a₀) * (2 * (1 + a₀)) + C0 * ce_hi * (1 + a₀) * cM0⁻¹) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm4c : (2 * nInit0 * nfc0 * ce_hi * (1 + a₀) * (2 * (1 + a₀)) +
      2 * nInit0 * (3 * (1 + a₀) * (eps1 + eps2) +
        (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹)) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm4d : nNeg0 * cM0⁻¹ * β₀ ^ (-ξ₀) ≤ 1 / 16) :
    Js * y_init ≤ 2 * nInitS * nfcS * pfs * Δs + (1 / 4) * Ps ^ (-ξ₀) * frakCs * Δs := by
  have hP_m8 : P₀ * P₀ ^ (-8 : ℝ) = P₀ ^ (-7 : ℝ) := by
    calc P₀ * P₀ ^ (-8 : ℝ) = P₀ ^ (1 : ℝ) * P₀ ^ (-8 : ℝ) := by rw [Real.rpow_one]
      _ = P₀ ^ (1 + (-8 : ℝ)) := (Real.rpow_add hP₀0 1 (-8)).symm
      _ = P₀ ^ (-7 : ℝ) := by norm_num
  have h4a : Js * (|α₁| * y_o1 + |α₂| * y_o2) ≤ (1 / 16) * Ps ^ (-ξ₀) * Δs := by
    have hbound_j : ∀ (ϖj y_oj : ℝ), ϖj ≤ np0_0 * P₀ ^ (ω0 / 2) →
        y_oj ≤ nInit0 * ϖj * e0 * P₀ * Real.exp (-(c_init * a₀ * t)) →
        y_oj ≤ 2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
          P₀ ^ (ω0 / 2) * Real.exp (-(c_comb * a₀ * t)) := fun ϖj y_oj hϖle hoj => by
      calc y_oj
          ≤ nInit0 * (np0_0 * P₀ ^ (ω0 / 2)) * (e0 * P₀) * Real.exp (-(c_comb * a₀ * t)) :=
            hoj.trans (by
              have h1 : nInit0 * ϖj * e0 * P₀ * Real.exp (-(c_init * a₀ * t)) =
                  nInit0 * ϖj * (e0 * P₀) * Real.exp (-(c_init * a₀ * t)) := by ring
              rw [h1]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖle hnInit0)
                (mul_nonneg he0nn hP₀0.le)) hexp_ci (Real.exp_pos _).le (by positivity))
        _ ≤ nInit0 * (np0_0 * P₀ ^ (ω0 / 2)) * (2 * ce_hi * (1 + a₀) ^ 2) * Real.exp (-(c_comb * a₀ * t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he0_P0 (by positivity)) (Real.exp_pos _).le
        _ = _ := by ring
    have h1 := hbound_j ϖ1 y_o1 hϖ1 ho1
    have h2 := hbound_j ϖ2 y_o2 hϖ2 ho2
    have hαsum : (|α₁| + |α₂|) * P₀ ^ (ω0 / 2) ≤
        ((eps1 + eps2) + 4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
      have hp1' : P₀ ^ (-ω0) * P₀ ^ (ω0 / 2) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by
        rw [← Real.rpow_add hP₀0, show -ω0 + ω0 / 2 = -(ω0 / 2) by ring]
        exact hP0_2ξ (by linarith only [h4ξ_ω0])
      have hp2' : P₀ ^ (-6 : ℝ) * P₀ ^ (ω0 / 2) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by
        rw [← Real.rpow_add hP₀0, show (-6 : ℝ) + ω0 / 2 = -(6 - ω0 / 2) by ring]
        exact hP0_2ξ (by linarith only [h2ξ_half, hω0_le2])
      have h12 : |α₁| + |α₂| ≤ (eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) +
          4 * npin0 * np0_0 * (1 + a₀) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
        have ht := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀)
          (by positivity : 0 ≤ 4 * npin0 * np0_0)) hP0_m7_Δ0 (Real.rpow_nonneg hP₀0.le _) (by positivity)
        linarith only [hα1_bd, hα2_bd, ht]
      calc (|α₁| + |α₂|) * P₀ ^ (ω0 / 2)
          ≤ ((eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) +
              4 * npin0 * np0_0 * (1 + a₀) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀)) * P₀ ^ (ω0 / 2) :=
            mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hP₀0.le _)
        _ = (eps1 + eps2) * (P₀ ^ (-ω0) * P₀ ^ (ω0 / 2)) * Δ₀ +
            4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹ * (P₀ ^ (-6 : ℝ) * P₀ ^ (ω0 / 2)) * Δ₀ := by ring
        _ ≤ (eps1 + eps2) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ +
            4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹ * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ :=
            add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1' (by linarith only [heps1, heps2])) hΔ₀_pos.le)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2' (by positivity)) hΔ₀_pos.le)
        _ = _ := by ring
    calc Js * (|α₁| * y_o1 + |α₂| * y_o2)
        ≤ Js * ((|α₁| + |α₂|) * (2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
            P₀ ^ (ω0 / 2) * Real.exp (-(c_comb * a₀ * t)))) := by
          have ha : |α₁| * y_o1 + |α₂| * y_o2 ≤
              (|α₁| + |α₂|) * (2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
                P₀ ^ (ω0 / 2) * Real.exp (-(c_comb * a₀ * t))) := by
            have h := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg α₁)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg α₂))
            exact h.trans (le_of_eq (by ring))
          exact mul_le_mul_of_nonneg_left ha hJs_pos.le
      _ = 2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
            ((|α₁| + |α₂|) * P₀ ^ (ω0 / 2)) * (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
            ((eps1 + eps2) + 4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_left hαsum (by positivity : 0 ≤ 2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0)
          have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm2 (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * Δs) :=
          mul_le_mul hsm4a habs_Δ (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * Δs := by ring
  have h4b : Js * (|αf| * y_of) ≤ (1 / 16) * Ps ^ (-ξ₀) * Δs := by
    have hαf_eP : |αf| * (e0 * P₀) ≤
        (ce_hi * (1 + a₀) * (2 * (1 + a₀)) + C0 * ce_hi * (1 + a₀) * cM0⁻¹) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
      have h1 : pf0 * Δ₀ / P₀ * (e0 * P₀) ≤
          ce_hi * (1 + a₀) * (2 * (1 + a₀)) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
        have heq : pf0 * Δ₀ / P₀ * (e0 * P₀) = pf0 * e0 * Δ₀ := by field_simp [hP₀0.ne']
        rw [heq]
        have hβp := hβ0_2ξ (show 2 * ξ₀ ≤ pE by linarith only [h2ξ_half, hp1])
        calc pf0 * e0 * Δ₀
            ≤ 1 * (ce_hi * (1 + a₀) * (2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀))) * Δ₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hpf0_le1
                (he0_ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0]) hce_hi.le) hβp (Real.rpow_nonneg hβ₀_pos.le _) (by positivity)))
                he0nn zero_le_one) hΔ₀_pos.le
          _ = _ := by ring
      have h2 : C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀) ≤
          C0 * ce_hi * (1 + a₀) * cM0⁻¹ * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
        have heβ : e0 ≤ ce_hi * (1 + a₀) :=
          he0_ub.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha₀0]) hce_hi.le) (Real.rpow_nonneg hβ₀_pos.le _)).trans
            (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hβ01 (by linarith only [hp1]))))
        have hp6 : P₀ ^ (-6 : ℝ) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := hP0_2ξ (by linarith only [h2ξ_half])
        calc C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀)
            = C0 * e0 * (P₀ * P₀ ^ (-8 : ℝ)) := by ring
          _ ≤ C0 * (ce_hi * (1 + a₀)) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
              rw [hP_m8]; exact mul_le_mul (mul_le_mul_of_nonneg_left heβ hC0.le) hP0_m7_Δ0 (Real.rpow_nonneg hP₀0.le _) (by positivity)
          _ = C0 * ce_hi * (1 + a₀) * cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀ := by ring
          _ ≤ C0 * ce_hi * (1 + a₀) * cM0⁻¹ * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp6 (by positivity)) hΔ₀_pos.le
      have hm := mul_le_mul_of_nonneg_right hαf_bd (mul_nonneg he0nn hP₀0.le)
      linarith only [hm, h1, h2]
    calc Js * (|αf| * y_of)
        ≤ Js * (|αf| * (nInit0 * (e0 * P₀) * Real.exp (-(c_comb * a₀ * t)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hof.trans (by
              have heq : nInit0 * e0 * P₀ * Real.exp (-(c_init * a₀ * t)) =
                  nInit0 * (e0 * P₀) * Real.exp (-(c_init * a₀ * t)) := by ring
              rw [heq]; exact mul_le_mul_of_nonneg_left hexp_ci (by positivity)))
            (abs_nonneg _)) hJs_pos.le
      _ = nInit0 * (|αf| * (e0 * P₀)) * (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (nInit0 * (ce_hi * (1 + a₀) * (2 * (1 + a₀)) + C0 * ce_hi * (1 + a₀) * cM0⁻¹) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_left hαf_eP hnInit0
          have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm2 (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * Δs) := mul_le_mul hsm4b habs_Δ (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * Δs := by ring
  have h4c : Js * (|κ₀| * y_op) ≤ 2 * nInitS * nfcS * pfs * Δs + (1 / 16) * Ps ^ (-ξ₀) * Δs := by
    set R_κ : ℝ := 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0)
    have hRκ_nn : 0 ≤ R_κ := by dsimp only [R_κ]; positivity
    have hκ_split : |κ₀| ≤ 2 * nfc0 * (pf0 * Δ₀ / P₀) + R_κ := by
      have h1 := mul_le_mul_of_nonneg_left hαf_bd (by positivity : (0 : ℝ) ≤ 2 * nfc0)
      dsimp only [R_κ]; linarith only [hκ₀_bd, h1]
    have hlead : Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) * (nInit0 * P₀ * Real.exp (-(Ps * t))) ≤
        2 * nInitS * nfcS * pfs * Δs := by
      calc Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) * (nInit0 * P₀ * Real.exp (-(Ps * t)))
          = (2 * nInit0 * nfc0) *
              (Js * (pf0 / pfs) * (Δ₀ / Δs) * Real.exp (-(Ps * t))) *
              (pfs * Δs) := by field_simp [hP₀0.ne', hpf_pos.ne', hΔs_pos.ne']
        _ ≤ (2 * nInitS * nfcS) * 1 * (pfs * Δs) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hnInit_m (by norm_num)) hnfc_m hnfc0 (by positivity))
                habs_lead (by positivity) (by positivity))
              (mul_nonneg hpf_pos.le hΔs_pos.le)
        _ = 2 * nInitS * nfcS * pfs * Δs := by ring
    have hrem1 : Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) *
        (nInit0 * P₀ * (e0 * Real.exp (-(c_init * a₀ * t)))) ≤
        (2 * nInit0 * nfc0 * ce_hi * (1 + a₀) * (2 * (1 + a₀)) * β₀ ^ (-ξ₀)) *
          (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by
      have heq : Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) *
          (nInit0 * P₀ * (e0 * Real.exp (-(c_init * a₀ * t)))) =
          2 * nInit0 * nfc0 * (pf0 * e0) *
            (Js * Δ₀ * Real.exp (-(c_init * a₀ * t))) := by field_simp [hP₀0.ne']
      rw [heq]
      have hβp := hβ0_2ξ (show 2 * ξ₀ ≤ pE by linarith only [h2ξ_half, hp1])
      have h1 : pf0 * e0 ≤ ce_hi * (1 + a₀) * (2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) :=
        (mul_le_of_le_one_left he0nn hpf0_le1).trans
          (he0_ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0]) hce_hi.le) hβp (Real.rpow_nonneg hβ₀_pos.le _) (by positivity)))
      have h2 : Js * Δ₀ * Real.exp (-(c_init * a₀ * t)) ≤ Js * Δ₀ * Real.exp (-(c_comb * a₀ * t)) :=
        mul_le_mul_of_nonneg_left hexp_ci (mul_nonneg hJs_pos.le hΔ₀_pos.le)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * nInit0 * nfc0))
        h2 (by positivity) (by positivity)
      linarith only [h3]
    have hrem2 : Js * R_κ * (nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t)))) ≤
        (2 * nInit0 * (3 * (1 + a₀) * (eps1 + eps2) +
          (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹) * β₀ ^ (-ξ₀)) *
          (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by
      have hexp2 : Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t)) ≤
          2 * Real.exp (-(c_comb * a₀ * t)) := by
        have h1 : e0 * Real.exp (-(c_init * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)) :=
          (mul_le_of_le_one_left (Real.exp_pos _).le he0_le1).trans hexp_ci
        linarith only [hexp_Ps_c, h1]
      have hPR : P₀ * R_κ ≤ (3 * (1 + a₀) * (eps1 + eps2) +
          (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹) *
          (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
        have hP_inv : P₀ * (3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|)) = 3 * a₀ * (|α₁| + |α₂|) := by field_simp [hP₀0.ne']
        have h12 : 3 * a₀ * (|α₁| + |α₂|) ≤ 3 * (1 + a₀) * (eps1 + eps2) * (P₀ ^ (-ω0) * Δ₀) +
            12 * (1 + a₀) ^ 2 * npin0 * np0_0 * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
          have hsum : |α₁| + |α₂| ≤ (eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) +
              4 * npin0 * np0_0 * (1 + a₀) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
            have ht := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀)
              (by positivity : 0 ≤ 4 * npin0 * np0_0)) hP0_m7_Δ0 (Real.rpow_nonneg hP₀0.le _) (by positivity)
            linarith only [hα1_bd, hα2_bd, ht]
          have hm := mul_le_mul (show 3 * a₀ ≤ 3 * (1 + a₀) by linarith only [ha₀0]) hsum (by positivity) (by positivity)
          linarith only [hm]
        have h34 : P₀ * (2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0)) ≤
            (2 * nfc0 * C0 + 1) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
          have hle : 2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0) ≤ (2 * nfc0 * C0 + 1) * P₀ ^ (-8 : ℝ) := by
            linarith only [hP0_mH0_8]
          calc P₀ * (2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0))
              ≤ P₀ * ((2 * nfc0 * C0 + 1) * P₀ ^ (-8 : ℝ)) := mul_le_mul_of_nonneg_left hle hP₀0.le
            _ = (2 * nfc0 * C0 + 1) * (P₀ * P₀ ^ (-8 : ℝ)) := by ring
            _ ≤ (2 * nfc0 * C0 + 1) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
                rw [hP_m8]; exact mul_le_mul_of_nonneg_left hP0_m7_Δ0 (by positivity)
        have hpω := hP0_2ξ (show 2 * ξ₀ ≤ ω0 by linarith only [h4ξ_ω0, hξ₀_pos])
        have hp6 := hP0_2ξ (show 2 * ξ₀ ≤ 6 by linarith only [h2ξ_half])
        have hPR1 : P₀ * R_κ ≤ 3 * (1 + a₀) * (eps1 + eps2) * (P₀ ^ (-ω0) * Δ₀) +
            (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀ := by
          have hexp_R : P₀ * R_κ = P₀ * (3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|)) +
              P₀ * (2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0)) := by dsimp only [R_κ]; ring
          rw [hexp_R, hP_inv]; linarith only [h12, h34]
        have hA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpω hΔ₀_pos.le) (by positivity : 0 ≤ 3 * (1 + a₀) * (eps1 + eps2))
        have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp6
          (by positivity : 0 ≤ (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹)) hΔ₀_pos.le
        linarith only [hPR1, hA, hB]
      calc Js * R_κ * (nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t))))
          ≤ Js * R_κ * (nInit0 * P₀ * (2 * Real.exp (-(c_comb * a₀ * t)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hnInit0 hP₀0.le)) (mul_nonneg hJs_pos.le hRκ_nn)
        _ = 2 * nInit0 * (P₀ * R_κ) * (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
        _ ≤ _ := by
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPR (by positivity : 0 ≤ 2 * nInit0))
              (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
            refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_)) <;> ring
    have hrem_tot : Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) *
          (nInit0 * P₀ * (e0 * Real.exp (-(c_init * a₀ * t)))) +
        Js * R_κ * (nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t)))) ≤
        (1 / 16) * Ps ^ (-ξ₀) * Δs := by
      have hsum := add_le_add hrem1 hrem2
      have hcomb := mul_le_mul hsm4c habs_Δ (by positivity) (by norm_num)
      linarith only [hsum, hcomb]
    have hstep1 : Js * (|κ₀| * y_op) ≤
        Js * (2 * nfc0 * (pf0 * Δ₀ / P₀) + R_κ) *
          (nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t)))) := by
      have h1 := mul_le_mul hκ_split hop hy_op_nn (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 hJs_pos.le).trans_eq (by ring)
    linarith only [hstep1, hlead, hrem_tot]
  have h4d : Js * y_oρ ≤ (1 / 16) * Ps ^ (-ξ₀) * Δs := by
    have hp7 := hP0_2ξ (show 2 * ξ₀ ≤ 7 by linarith only [h2ξ_half])
    calc Js * y_oρ
        ≤ Js * (nNeg0 * (cM0⁻¹ * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀) * Real.exp (-(c_comb * a₀ * t))) :=
          mul_le_mul_of_nonneg_left (hoρ.trans (mul_le_mul (mul_le_mul_of_nonneg_left
            ((hP0_mH0_8.trans hP0_m8_Δ0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp7 (inv_nonneg.mpr hcM0.le)) hΔ₀_pos.le))
            hnNeg0) hexp_cn (Real.exp_pos _).le (by positivity))) hJs_pos.le
      _ = (nNeg0 * cM0⁻¹ * β₀ ^ (-ξ₀)) * (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * Δs) := mul_le_mul hsm4d habs_Δ (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * Δs := by ring
  have htot := mul_le_mul_of_nonneg_left hinit_Y_tri hJs_pos.le
  have h4sum : (1 / 4 : ℝ) * Ps ^ (-ξ₀) * Δs ≤ (1 / 4) * Ps ^ (-ξ₀) * frakCs * Δs := by
    have := mul_le_mul_of_nonneg_left hfrak1 (show 0 ≤ (1 / 4) * Ps ^ (-ξ₀) * Δs by positivity)
    linarith only [this]
  linarith only [htot, h4a, h4b, h4c, h4d, h4sum]

/-- Pure-`ℝ` initial-layer `X²` bound (Part B3 of `#58 uc8:ambient`): combines the 4 initial-layer
`X²` pieces (`frame 1+2`, `fast`, `filter pair`, `negligible`) without any `AugSpace`/`FiveModeData` terms. -/
private lemma ambient_initial_X
    {a₀ P₀ Ps β₀ Δ₀ S₀_sc calS Js t e0 c_init c_neg c_comb ξ₀ ω0 H0 ce_hi cM0 C0 : ℝ}
    {α₁ α₂ αf κ₀ x_init x_o1 x_o2 x_of x_op x_oρ ϖ1 ϖ2 : ℝ}
    {nInit0 nNeg0 nfc0 npin0 np0_0 pf0 eps1 eps2 : ℝ}
    (ha₀0 : 0 < a₀) (hP₀8 : 10 ^ 8 ≤ P₀) (hP₀1 : 1 ≤ P₀) (hP₀0 : 0 < P₀)
    (hβ₀_pos : 0 < β₀) (hΔ₀_pos : 0 < Δ₀) (hS0_pos : 0 < S₀_sc)
    (hJs_pos : 0 < Js) (he0nn : 0 ≤ e0)
    (hcM0 : 0 < cM0) (hce_hi : 0 < ce_hi) (hC0 : 0 < C0) (hpf0_le1 : pf0 ≤ 1)
    (heps1 : 0 < eps1) (heps2 : 0 < eps2)
    (hnInit0 : 0 ≤ nInit0) (hnNeg0 : 0 ≤ nNeg0) (hnfc0 : 0 ≤ nfc0)
    (hnpin0 : 0 ≤ npin0) (hnp0_0 : 0 ≤ np0_0)
    (hω0_pos : 0 < ω0) (h4ξ_ω0 : 4 * ξ₀ ≤ ω0) (hω0_le2 : ω0 ≤ 2) (h2ξ_half : 2 * ξ₀ ≤ 1 / 2)
    (hS0_lo : cM0 ^ 2 ≤ S₀_sc) (hΔS0 : Δ₀ ≤ S₀_sc) (hPΔ2_S0 : P₀ * Δ₀ ^ 2 ≤ S₀_sc)
    (hP0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → P₀ ^ (-r) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀))
    (hP0_mH0_8 : P₀ ^ (-H0) ≤ P₀ ^ (-8 : ℝ))
    (hexp_ci : Real.exp (-(c_init * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (hexp_cn : Real.exp (-(c_neg * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (hexp_Ps_c : Real.exp (-(Ps * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (he0_P0 : e0 * P₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2)
    (he0_div_Δ0 : e0 / Δ₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2 / cM0 * P₀ ^ (-1 : ℝ))
    (habs_S : Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t)) ≤ Ps ^ (-ξ₀) * calS)
    (hinit_X_tri : x_init ≤ |α₁| * x_o1 + |α₂| * x_o2 + |αf| * x_of + |κ₀| * x_op + x_oρ)
    (hϖ1 : ϖ1 ≤ np0_0 * P₀ ^ (ω0 / 2)) (hϖ2 : ϖ2 ≤ np0_0 * P₀ ^ (ω0 / 2))
    (ho1 : x_o1 ≤ nInit0 * ϖ1 * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)))
    (ho2 : x_o2 ≤ nInit0 * ϖ2 * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)))
    (hof : x_of ≤ nInit0 * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)))
    (hop : x_op ≤ nInit0 * √P₀ * (Real.exp (-(Ps * t)) + e0 * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c_init * a₀ * t))))
    (hoρ : x_oρ ≤ nNeg0 * P₀ ^ (-H0) * Real.exp (-(c_neg * a₀ * t)))
    (hα1_bd : |α₁| ≤ eps1 * (Δ₀ * P₀ ^ (-ω0)) + 2 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ))
    (hα2_bd : |α₂| ≤ eps2 * (Δ₀ * P₀ ^ (-ω0)) + 2 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ))
    (hαf_bd : |αf| ≤ pf0 * Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ))
    (hκ₀_bd : |κ₀| ≤ 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * nfc0 * |αf| + P₀ ^ (-H0))
    (hsm3a : 4 * nInit0 * np0_0 *
      ((eps1 + eps2) * (2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
        4 * npin0 * np0_0 * (1 + a₀) * (2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm3b : 4 * nInit0 * (2 * ce_hi * (1 + a₀) ^ 2 / cM0 +
      2 * ce_hi * (1 + a₀) ^ 2 * C0 * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm3c : 4 * nInit0 * ((3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0) *
        (1 + 2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
      (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) *
        (1 + 2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀) ≤ 1 / 8)
    (hsm3d : 4 * nNeg0 * cM0 ^ (-2 : ℝ) * β₀ ^ (-ξ₀) ≤ 1 / 4) :
    4 * (Js * x_init) ≤ (1 / 2) * Ps ^ (-ξ₀) * calS := by
  have hP_m8 : P₀ ^ (-8 : ℝ) * P₀ = P₀ ^ (-7 : ℝ) := by
    calc P₀ ^ (-8 : ℝ) * P₀ = P₀ ^ (-8 : ℝ) * P₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = P₀ ^ ((-8 : ℝ) + 1) := (Real.rpow_add hP₀0 (-8) 1).symm
      _ = P₀ ^ (-7 : ℝ) := by norm_num
  have hP0_1_S0 : (1 : ℝ) ≤ cM0 ^ (-2 : ℝ) * S₀_sc := by
    have h1 : (cM0 ^ 2)⁻¹ * cM0 ^ 2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hcM0).ne'
    have h2 : cM0 ^ (-2 : ℝ) = (cM0 ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hcM0.le, Real.rpow_natCast]
    rw [h2, ← h1]; exact mul_le_mul_of_nonneg_left hS0_lo (inv_nonneg.mpr (sq_nonneg _))
  have hP0_eP2_Δ0 : e0 * P₀ ^ 2 * Δ₀ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * S₀_sc := by
    have h2 : e0 * P₀ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * Δ₀ := by
      have heq : e0 / Δ₀ * P₀ = e0 * P₀ / Δ₀ := by ring
      have hm := mul_le_mul_of_nonneg_right he0_div_Δ0 hP₀0.le
      rw [heq, mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ hP₀0.ne', mul_one, div_le_iff₀ hΔ₀_pos] at hm
      exact hm
    calc e0 * P₀ ^ 2 * Δ₀ = (e0 * P₀) * (P₀ * Δ₀) := by ring
      _ ≤ ((2 * ce_hi * (1 + a₀) ^ 2 / cM0) * Δ₀) * (P₀ * Δ₀) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg hP₀0.le hΔ₀_pos.le)
      _ = (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (P₀ * Δ₀ ^ 2) := by ring
      _ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * S₀_sc := mul_le_mul_of_nonneg_left hPΔ2_S0 (by positivity)
  have he0_P0_Δ0 : e0 * P₀ * Δ₀ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * S₀_sc := by
    have h2 : e0 ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * Δ₀ :=
      (div_le_iff₀ hΔ₀_pos).mp he0_div_Δ0
    calc e0 * P₀ * Δ₀ ≤ ((2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * Δ₀) * P₀ * Δ₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hP₀0.le) hΔ₀_pos.le
      _ = (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * (P₀ * Δ₀ ^ 2) := by ring
      _ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * S₀_sc := mul_le_mul_of_nonneg_left hPΔ2_S0 (by positivity)
  have hX3a : 4 * Js * (|α₁| * x_o1 + |α₂| * x_o2) ≤ (1 / 16) * Ps ^ (-ξ₀) * calS := by
    have hbd : ∀ x_oj ϖj : ℝ, ϖj ≤ np0_0 * P₀ ^ (ω0 / 2) →
        x_oj ≤ nInit0 * ϖj * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)) →
        x_oj ≤ nInit0 * np0_0 * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)) := fun x_oj ϖj hϖle hoj => by
      have h1 : nInit0 * ϖj * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)) =
          nInit0 * ϖj * (e0 * P₀ ^ 2) * Real.exp (-(c_init * a₀ * t)) := by ring
      rw [h1] at hoj
      exact hoj.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖle hnInit0)
        (by positivity)) hexp_ci (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
    have h1 := hbd x_o1 ϖ1 hϖ1 ho1
    have h2 := hbd x_o2 ϖ2 hϖ2 ho2
    have hα_prod : (|α₁| + |α₂|) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) ≤
        ((eps1 + eps2) * (2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
          4 * npin0 * np0_0 * (1 + a₀) * (2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) *
          (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
      have hpω : P₀ ^ (-ω0) * P₀ ^ (ω0 / 2) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by
        rw [← Real.rpow_add hP₀0, show -ω0 + ω0 / 2 = -(ω0 / 2) by ring]
        exact hP0_2ξ (by linarith only [h4ξ_ω0])
      have hp5 : P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀ ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by
        have heq : P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀ = P₀ ^ (-(6 - ω0 / 2)) := by
          calc P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀ = P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = P₀ ^ ((-7 : ℝ) + ω0 / 2 + 1) := by rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
            _ = P₀ ^ (-(6 - ω0 / 2)) := by congr 1; ring
        rw [heq]; exact hP0_2ξ (by linarith only [h2ξ_half, hω0_le2])
      have hA : (eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) ≤
          (eps1 + eps2) * (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        calc (eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2)
            = (eps1 + eps2) * (P₀ ^ (-ω0) * P₀ ^ (ω0 / 2)) * (e0 * P₀ ^ 2 * Δ₀) := by ring
          _ ≤ (eps1 + eps2) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * ((2 * ce_hi * (1 + a₀) ^ 2 / cM0) * S₀_sc) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpω (by linarith only [heps1, heps2])) hP0_eP2_Δ0 (by positivity) (by positivity)
          _ = _ := by ring
      have hB : 4 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) ≤
          4 * npin0 * np0_0 * (1 + a₀) * (2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        have h1' : 4 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) =
            4 * npin0 * np0_0 * a₀ * (e0 * P₀) * (P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀) * 1 := by ring
        rw [h1']
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀) (by positivity : 0 ≤ 4 * npin0 * np0_0)) he0_P0 (by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 hp5 (by positivity) (by positivity)
        have hm3 := mul_le_mul hm2 hP0_1_S0 zero_le_one (by positivity)
        linarith only [hm3]
      have hsum := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add hα1_bd hα2_bd) (Real.rpow_nonneg hP₀0.le (ω0 / 2)))
        (by positivity : 0 ≤ e0 * P₀ ^ 2)
      linarith only [hsum, hA, hB]
    calc 4 * Js * (|α₁| * x_o1 + |α₂| * x_o2)
        ≤ 4 * Js * ((|α₁| + |α₂|) * (nInit0 * np0_0 * P₀ ^ (ω0 / 2) *
            (e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)))) := by
          have ha : |α₁| * x_o1 + |α₂| * x_o2 ≤
              (|α₁| + |α₂|) * (nInit0 * np0_0 * P₀ ^ (ω0 / 2) *
                (e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t))) := by
            have h := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg α₁)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg α₂))
            exact h.trans (le_of_eq (by ring))
          exact mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 4 * nInit0 * np0_0 * ((|α₁| + |α₂|) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2)) *
            (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (4 * nInit0 * np0_0 * ((eps1 + eps2) * (2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
            4 * npin0 * np0_0 * (1 + a₀) * (2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_prod (by positivity : 0 ≤ 4 * nInit0 * np0_0))
            (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * calS) := mul_le_mul hsm3a habs_S (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * calS := by ring
  have hX3b : 4 * Js * (|αf| * x_of) ≤ (1 / 16) * Ps ^ (-ξ₀) * calS := by
    have hαf_eP2 : |αf| * (e0 * P₀ ^ 2) ≤
        (2 * ce_hi * (1 + a₀) ^ 2 / cM0 + 2 * ce_hi * (1 + a₀) ^ 2 * C0 * cM0 ^ (-2 : ℝ)) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
      have hp1' := hP0_2ξ (show 2 * ξ₀ ≤ 1 by linarith only [h2ξ_half])
      have hp7' := hP0_2ξ (show 2 * ξ₀ ≤ 7 by linarith only [h2ξ_half])
      have h1 : pf0 * Δ₀ / P₀ * (e0 * P₀ ^ 2) ≤
          (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        have heq : pf0 * Δ₀ / P₀ * (e0 * P₀ ^ 2) = pf0 * (e0 * P₀ * Δ₀) := by field_simp [hP₀0.ne']
        rw [heq]
        calc pf0 * (e0 * P₀ * Δ₀)
            ≤ 1 * ((2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * S₀_sc) :=
              mul_le_mul hpf0_le1 he0_P0_Δ0 (by positivity) zero_le_one
          _ = (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * S₀_sc := one_mul _
          _ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1' (by positivity)) hS0_pos.le
      have h2 : C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀ ^ 2) ≤
          2 * ce_hi * (1 + a₀) ^ 2 * C0 * cM0 ^ (-2 : ℝ) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        calc C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀ ^ 2)
            = (e0 * P₀) * C0 * (P₀ ^ (-8 : ℝ) * P₀) * 1 := by ring
          _ ≤ (2 * ce_hi * (1 + a₀) ^ 2) * C0 * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * (cM0 ^ (-2 : ℝ) * S₀_sc) := by
              rw [hP_m8]
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right he0_P0 hC0.le) hp7' (Real.rpow_nonneg hP₀0.le _) (by positivity))
                hP0_1_S0 zero_le_one (by positivity)
          _ = _ := by ring
      have hm : |αf| * (e0 * P₀ ^ 2) ≤ pf0 * Δ₀ / P₀ * (e0 * P₀ ^ 2) + C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀ ^ 2) :=
        (mul_le_mul_of_nonneg_right hαf_bd (by positivity)).trans (le_of_eq (by ring))
      linarith only [hm, h1, h2]
    calc 4 * Js * (|αf| * x_of)
        ≤ 4 * Js * (|αf| * (nInit0 * (e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hof.trans (by
            have heq : nInit0 * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)) =
                nInit0 * (e0 * P₀ ^ 2) * Real.exp (-(c_init * a₀ * t)) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_left hexp_ci (by positivity))) (abs_nonneg _)) (by positivity)
      _ = 4 * nInit0 * (|αf| * (e0 * P₀ ^ 2)) * (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (4 * nInit0 * (2 * ce_hi * (1 + a₀) ^ 2 / cM0 + 2 * ce_hi * (1 + a₀) ^ 2 * C0 * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαf_eP2 (by positivity : 0 ≤ 4 * nInit0))
            (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * calS) := mul_le_mul hsm3b habs_S (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * calS := by ring
  have hX3c : 4 * Js * (|κ₀| * x_op) ≤ (1 / 8) * Ps ^ (-ξ₀) * calS := by
    have hsqP32 : √P₀ * P₀ ^ (3 / 2 : ℝ) = P₀ ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP₀0]; norm_num
    have hκ_simple : |κ₀| ≤ (3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0) * (Δ₀ / P₀) +
        (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * P₀ ^ (-8 : ℝ) := by
      have hΔb0 : Δ₀ * P₀ ^ (-ω0) ≤ Δ₀ := mul_le_of_le_one_right hΔ₀_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hP₀1 (by linarith only [hω0_pos]))
      have hP78 : P₀⁻¹ * P₀ ^ (-7 : ℝ) = P₀ ^ (-8 : ℝ) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hP₀0]; norm_num
      have h12 : 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) ≤ 3 * (1 + a₀) * (eps1 + eps2) * (Δ₀ / P₀) +
          12 * (1 + a₀) ^ 2 * npin0 * np0_0 * P₀ ^ (-8 : ℝ) := by
        have hsum : |α₁| + |α₂| ≤ (eps1 + eps2) * Δ₀ + 4 * npin0 * np0_0 * (1 + a₀) * P₀ ^ (-7 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hΔb0 (by linarith only [heps1, heps2] : 0 ≤ eps1 + eps2)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀)
            (by positivity : 0 ≤ 4 * npin0 * np0_0)) (Real.rpow_nonneg hP₀0.le (-7 : ℝ))
          linarith only [hα1_bd, hα2_bd, h1, h2]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [ha₀0] : 3 * a₀ ≤ 3 * (1 + a₀)) (inv_nonneg.mpr hP₀0.le))
          hsum (by positivity) (by positivity)
        have heq : 3 * (1 + a₀) * P₀⁻¹ * ((eps1 + eps2) * Δ₀ + 4 * npin0 * np0_0 * (1 + a₀) * P₀ ^ (-7 : ℝ)) =
            3 * (1 + a₀) * (eps1 + eps2) * (Δ₀ / P₀) + 12 * (1 + a₀) ^ 2 * npin0 * np0_0 * (P₀⁻¹ * P₀ ^ (-7 : ℝ)) := by ring
        rw [heq, hP78] at hm; exact hm
      have hf1 : 2 * nfc0 * |αf| ≤ 2 * nfc0 * (Δ₀ / P₀) + 2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) := by
        have h1 : |αf| ≤ Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ) := by
          have := div_le_div_of_nonneg_right (mul_le_of_le_one_left hΔ₀_pos.le hpf0_le1) hP₀0.le
          linarith only [hαf_bd, this]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * nfc0)
        linarith only [this]
      linarith only [hκ₀_bd, h12, hf1, hP0_mH0_8]
    have hfac : |κ₀| * (√P₀ + e0 * P₀ ^ 2) ≤
        ((3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0) * (1 + 2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
          (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) *
            (1 + 2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
      have hp_half := hP0_2ξ h2ξ_half
      have hp1' := hP0_2ξ (show 2 * ξ₀ ≤ 1 by linarith only [h2ξ_half])
      have hp7' := hP0_2ξ (show 2 * ξ₀ ≤ 7 by linarith only [h2ξ_half])
      have h1 : (Δ₀ / P₀) * (√P₀ + e0 * P₀ ^ 2) ≤
          (1 + 2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        have hA : (Δ₀ / P₀) * √P₀ ≤ (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
          have hr : √P₀ / P₀ = P₀ ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP₀0]; norm_num
          calc (Δ₀ / P₀) * √P₀ = (√P₀ / P₀) * Δ₀ := by ring
            _ ≤ (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by rw [hr]; exact mul_le_mul hp_half hΔS0 hΔ₀_pos.le (by positivity)
        have hB : (Δ₀ / P₀) * (e0 * P₀ ^ 2) ≤
            (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
          have heq : (Δ₀ / P₀) * (e0 * P₀ ^ 2) = e0 * P₀ * Δ₀ := by field_simp [hP₀0.ne']
          rw [heq]; exact he0_P0_Δ0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1' (by positivity)) hS0_pos.le)
        linarith only [hA, hB, show (Δ₀ / P₀) * (√P₀ + e0 * P₀ ^ 2) = (Δ₀ / P₀) * √P₀ + (Δ₀ / P₀) * (e0 * P₀ ^ 2) by ring]
      have h2 : P₀ ^ (-8 : ℝ) * (√P₀ + e0 * P₀ ^ 2) ≤
          (1 + 2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        have hsq : √P₀ ≤ P₀ := by have := Real.sqrt_le_sqrt (show P₀ ≤ P₀ ^ 2 by nlinarith only [hP₀8]); rwa [Real.sqrt_sq hP₀0.le] at this
        have hbr : √P₀ + e0 * P₀ ^ 2 ≤ (1 + 2 * ce_hi * (1 + a₀) ^ 2) * P₀ := by
          have hP2 : e0 * P₀ ^ 2 ≤ (2 * ce_hi * (1 + a₀) ^ 2) * P₀ := by
            have := mul_le_mul_of_nonneg_right he0_P0 hP₀0.le; linarith only [this]
          linarith only [hsq, hP2]
        calc P₀ ^ (-8 : ℝ) * (√P₀ + e0 * P₀ ^ 2)
            ≤ P₀ ^ (-8 : ℝ) * ((1 + 2 * ce_hi * (1 + a₀) ^ 2) * P₀) := mul_le_mul_of_nonneg_left hbr (Real.rpow_nonneg hP₀0.le _)
          _ = (1 + 2 * ce_hi * (1 + a₀) ^ 2) * (P₀ ^ (-8 : ℝ) * P₀) * 1 := by ring
          _ ≤ (1 + 2 * ce_hi * (1 + a₀) ^ 2) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * (cM0 ^ (-2 : ℝ) * S₀_sc) := by
              rw [hP_m8]; exact mul_le_mul (mul_le_mul_of_nonneg_left hp7' (by positivity)) hP0_1_S0 zero_le_one (by positivity)
          _ = _ := by ring
      have hm := mul_le_mul_of_nonneg_right hκ_simple (by positivity : 0 ≤ √P₀ + e0 * P₀ ^ 2)
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0)
      have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1)
      linarith only [hm, hm1, hm2]
    have hop' : x_op ≤ nInit0 * (√P₀ + e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)) := by
      have h1 : √P₀ * (Real.exp (-(Ps * t)) + e0 * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c_init * a₀ * t))) ≤
          (√P₀ + e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)) := by
        have hA := mul_le_mul_of_nonneg_left hexp_Ps_c (Real.sqrt_nonneg P₀)
        have hB := mul_le_mul_of_nonneg_left hexp_ci (by positivity : 0 ≤ e0 * P₀ ^ 2)
        have heq : √P₀ * (Real.exp (-(Ps * t)) + e0 * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c_init * a₀ * t))) =
            √P₀ * Real.exp (-(Ps * t)) + e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)) := by
          calc _ = √P₀ * Real.exp (-(Ps * t)) + e0 * (√P₀ * P₀ ^ (3 / 2 : ℝ)) * Real.exp (-(c_init * a₀ * t)) := by ring
            _ = _ := by rw [hsqP32]
        rw [heq]; linarith only [hA, hB]
      have hm := mul_le_mul_of_nonneg_left h1 hnInit0
      exact hop.trans ((le_of_eq (by ring)).trans (hm.trans (le_of_eq (by ring))))
    calc 4 * Js * (|κ₀| * x_op)
        ≤ 4 * nInit0 * (|κ₀| * (√P₀ + e0 * P₀ ^ 2)) * (Js * Real.exp (-(c_comb * a₀ * t))) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hop' (abs_nonneg _)) (by positivity)).trans_eq (by ring)
      _ ≤ (4 * nInit0 * ((3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0) * (1 + 2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
            (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) *
              (1 + 2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 4 * nInit0))
            (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 8) * (Ps ^ (-ξ₀) * calS) := mul_le_mul hsm3c habs_S (by positivity) (by norm_num)
      _ = (1 / 8) * Ps ^ (-ξ₀) * calS := by ring
  have hX3d : 4 * Js * x_oρ ≤ (1 / 4) * Ps ^ (-ξ₀) * calS := by
    have hp8 := hP0_2ξ (show 2 * ξ₀ ≤ 8 by linarith only [h2ξ_half])
    calc 4 * Js * x_oρ
        ≤ 4 * Js * (nNeg0 * ((β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * (cM0 ^ (-2 : ℝ) * S₀_sc)) * Real.exp (-(c_comb * a₀ * t))) := by
          have hP8 : P₀ ^ (-H0) ≤ (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * (cM0 ^ (-2 : ℝ) * S₀_sc) :=
            (hP0_mH0_8.trans hp8).trans (le_mul_of_one_le_right (by positivity) hP0_1_S0)
          exact mul_le_mul_of_nonneg_left (hoρ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hP8 hnNeg0)
            hexp_cn (Real.exp_pos _).le (by positivity))) (by positivity)
      _ = (4 * nNeg0 * cM0 ^ (-2 : ℝ) * β₀ ^ (-ξ₀)) * (Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (1 / 4) * (Ps ^ (-ξ₀) * calS) := mul_le_mul hsm3d habs_S (by positivity) (by norm_num)
      _ = (1 / 4) * Ps ^ (-ξ₀) * calS := by ring
  have htot := mul_le_mul_of_nonneg_left hinit_X_tri (show 0 ≤ 4 * Js by positivity)
  linarith only [htot, hX3a, hX3b, hX3c, hX3d]

end AmbientHelpers

/-! ### 3. Main Theorem `#58 uc8:ambient` (`uc8_ambient_of`, D4 PRIORITY, UNCHANGED) -/

section AmbientClosure

set_option maxHeartbeats 4000000 in
/-- **#58 Theorem `uc8:ambient` (`DynStmtR5.uc8_ambient_statement'`, UNCHANGED, D4 PRIORITY,
paper line 28759)** chaining `#41 uc8_pinned_of`, `#46 uc8_fast_of`, `#47 uc8_exactODE_of`,
`#54 uc8_trick_of`, `#55 uc8_fastcol_of`, `#56 uc8_initial_uniform`, `#57 ct17_causal_of`,
`chart_path_growth_bounds`, `chart_path_absorption`, `fimiv7_spectral_statement'`,
`fimiv7_identification_statement'`, `fimiv7_interior_statement'`, `fimiv7_unstableODE_statement'`,
and the literal Parts III–IV `Need.*` predicates (`Need.trajsourcev6_sharpX`). -/
theorem uc8_ambient_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : ∀ C', fimiv7_identification_statement' PF C')
    (hInt : fimiv7_interior_statement' PF ρ C χ)
    (hUnst : fimiv7_unstableODE_statement' PF ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hfast : Need.fasttransferv4_contour PF)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows : Need.unstableparamv4_rows PF)
    (hpair : Need.uc8_pairings_PF PF C)
    (htr : Need.ct17_transfer_and_moments PF)
    (hsharpX : Need.trajsourcev6_sharpX PF ρ C χ) :
    uc8_ambient_statement' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hνinv_lt : ν⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hν0 (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [hν23]
  have hνinv_gt1 : 1 < ν⁻¹ := by rw [one_lt_inv₀ hν0]; exact hν1
  have hp32 : pExp ρ < 3 / 2 := lt_trans hpν hνinv_lt
  have hω0_pos : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  have hω0_le2 : omega0 ρ ≤ 2 := by unfold omega0; linarith only [hp32]
  -- Extract tube-independent profile constants & polynomials `(N_ode, N_init, Nfc)` BEFORE `(M₀, ..., sp)`!
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch₀, hCf₀, hcf₀, hNp₀_c0, hprof_C⟩ := hprof hν23le hν1
  have hCH0 : (0 : ℝ) ≤ C.H := by linarith only [C.hH]
  obtain ⟨N_ode, βode, _, hode_all⟩ :=
    uc8_exactODE_of PF ρ C χ hUnst hfive hfast hpair hprof hrows hν23 hν1 hρ hpν hχ Np₀
  obtain ⟨Kstar_i, _, hInit_K⟩ :=
    uc8_initial_uniform PF ρ hspec hident hfive htr hν23 hν1 hρ hpν Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ hCH0
  obtain ⟨Kf_fc, Kstar_fc, _, _, hfc_K⟩ :=
    uc8_fastcol_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ hCH0
  obtain ⟨Kstar_p, _, hpin_K⟩ :=
    uc8_pinned_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ hCH0
  let Kmax : ℝ := max Kstar_i (max (max Kf_fc Kstar_fc) Kstar_p)
  let C' : CutsData := enlargeCuts C Kmax
  have hK_i : Kstar_i ≤ C'.Kin := (le_max_left _ _).trans (enlargeCuts_Kin_ge_star C Kmax)
  have hK_fc1 : Kf_fc ≤ C'.Kin :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (enlargeCuts_Kin_ge_star C Kmax)
  have hK_fc2 : Kstar_fc ≤ C'.K :=
    (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans (enlargeCuts_Kin_ge_star C Kmax)).trans
      (C'.Kin_le_Kout.trans (by linarith only [C'.hK_ge_out]))
  have hK_p : Kstar_p ≤ C'.Kin := ((le_max_right _ _).trans (le_max_right _ _)).trans (enlargeCuts_Kin_ge_star C Kmax)
  obtain ⟨c_init, N_init, hc_init, hInit_MN⟩ := hInit_K C' le_rfl hK_i
  obtain ⟨Nfc, βfc, _, hfc_all⟩ := hfc_K C' le_rfl hK_fc1 hK_fc2
  obtain ⟨Npin, βpin, _, hpin_all⟩ := hpin_K C' le_rfl hK_p
  obtain ⟨C0, _, βfast_u, hC0, _, hfast_u_all⟩ :=
    uc8_fast_of PF C hfive hfast hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ hch₀ hCf₀ hcf₀
  obtain ⟨NFa, βFa, _, hFa_all⟩ := htr.1 C
  obtain ⟨βϖ, _, hϖ_all⟩ := frameVarpi_rpow_bound PF hfive hrows hν23 hν1 Np₀ hNp₀_c0 hω0_pos hω0_le2
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨βunst, _, hunst_all⟩ := hUnst hρ C.hR_pos hχ
  obtain ⟨βprofC, _, hprofC_all⟩ := hprof_C C
  obtain ⟨βprofC', _, hprofC'_all⟩ := hprof_C C'
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  -- Deliver tube-independent `(Nf, NX)`!
  let Nf : PosPoly := PosPoly.add N_ode (PosPoly.mul (PosPoly.const 2 (by norm_num)) (PosPoly.mul N_init Nfc))
  let NX : PosPoly := PosPoly.const 1 one_pos
  refine ⟨Nf, NX, fun M₀ Ng Nδ Nn Ninit Cstar S0 Ccap H' sp hCs hS0 hCc hH' => ?_⟩
  -- Build exponent `η`, `ξ₀ = η / 2`, `ϑo(β) = P(β)^{-ξ₀}`, `Ntube = 1`
  let m5 : ℝ := min (ν⁻¹ - 1) (1 / 2)
  let m4 : ℝ := min (pExp ρ - 1) m5
  let m3 : ℝ := min (ν⁻¹ - pExp ρ) m4
  let m2 : ℝ := min (3 / 2 - pExp ρ) m3
  let m1 : ℝ := min (omega0 ρ) m2
  let η : ℝ := (1 / 2) * m1
  have hm5_pos : 0 < m5 := lt_min (sub_pos.mpr hνinv_gt1) (by norm_num)
  have hm4_pos : 0 < m4 := lt_min (sub_pos.mpr hp1) hm5_pos
  have hm3_pos : 0 < m3 := lt_min (sub_pos.mpr hpν) hm4_pos
  have hm2_pos : 0 < m2 := lt_min (sub_pos.mpr hp32) hm3_pos
  have hη_pos : 0 < η := mul_pos (by norm_num) (lt_min hω0_pos hm2_pos)
  let ξ₀ : ℝ := η / 2
  have hξ₀_pos : 0 < ξ₀ := half_pos hη_pos
  have h2η_ω0 : 2 * η ≤ omega0 ρ := by dsimp only [η, m1]; linarith only [min_le_left (omega0 ρ) m2]
  have h2η_32 : 2 * η ≤ 3 / 2 - pExp ρ := by dsimp only [η, m1, m2]; linarith only [min_le_right (omega0 ρ) m2, min_le_left (3 / 2 - pExp ρ) m3]
  have h2η_νp : 2 * η ≤ ν⁻¹ - pExp ρ := by
    dsimp only [η, m1, m2, m3]
    linarith only [min_le_right (omega0 ρ) m2, min_le_right (3 / 2 - pExp ρ) m3, min_le_left (ν⁻¹ - pExp ρ) m4]
  have h2η_p1 : 2 * η ≤ pExp ρ - 1 := by
    dsimp only [η, m1, m2, m3, m4]
    linarith only [min_le_right (omega0 ρ) m2, min_le_right (3 / 2 - pExp ρ) m3, min_le_right (ν⁻¹ - pExp ρ) m4, min_le_left (pExp ρ - 1) m5]
  have h2η_ν1 : 2 * η ≤ ν⁻¹ - 1 := by
    dsimp only [η, m1, m2, m3, m4, m5]
    linarith only [min_le_right (omega0 ρ) m2, min_le_right (3 / 2 - pExp ρ) m3, min_le_right (ν⁻¹ - pExp ρ) m4,
      min_le_right (pExp ρ - 1) m5, min_le_left (ν⁻¹ - 1) (1 / 2 : ℝ)]
  have h2η_half : 2 * η ≤ 1 / 2 := by
    dsimp only [η, m1, m2, m3, m4, m5]
    linarith only [min_le_right (omega0 ρ) m2, min_le_right (3 / 2 - pExp ρ) m3, min_le_right (ν⁻¹ - pExp ρ) m4,
      min_le_right (pExp ρ - 1) m5, min_le_right (ν⁻¹ - 1) (1 / 2 : ℝ)]
  have hξ₀_le1 : ξ₀ ≤ 1 := by dsimp only [ξ₀]; linarith only [h2η_half]
  -- Coarse tube parameters `tp` induced by `sp`
  let tp : CoarseTubeParams :=
    { CD := sp.CD, CZ := sp.CZ, CP := sp.CP, K := sp.K, K1 := sp.K1,
      Qstar := PosPoly.const 2 (by norm_num), Xstar := sp.Xstar }
  -- Instantiate all tube-dependent theorems
  obtain ⟨βinit, _, hInit_all⟩ := hInit_MN M₀ Ng
  obtain ⟨c_neg, N_neg, βneg, hc_neg, _, hNeg_all⟩ :=
    uc8_initial_negligible_C PF ρ C hspec (hident C) htr hν23 hν1 hρ hpν M₀ Ng
  let c_comb : ℝ := min (min c_init c_neg) 1
  have hc_comb : 0 < c_comb := lt_min (lt_min hc_init hc_neg) one_pos
  have hc_comb_init : c_comb ≤ c_init := (min_le_left _ _).trans (min_le_left _ _)
  have hc_comb_neg : c_comb ≤ c_neg := (min_le_left _ _).trans (min_le_right _ _)
  have hc_comb_le1 : c_comb ≤ 1 := min_le_right _ _
  obtain ⟨_, hct17_part2⟩ := ct17_causal_of PF ρ C χ hspec (hident C) hInt hfast hpair hν23 hν1 hρ hpν hχ
  obtain ⟨Nθ, βct, _, hct_all⟩ := hct17_part2 M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCs hS0 hCc (by linarith only [hH'])
  obtain ⟨Nsharp, βshX, _, hshX_all⟩ := hsharpX hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  obtain ⟨βg, _, _, hg_all⟩ := chart_path_growth_bounds (M₀ := M₀) (Ng := Ng) hν12 hν1 hρ hpν C.hKminus_pos C.hKmp
  obtain ⟨βabs, _, habs_all⟩ := chart_path_absorption (M₀ := M₀) (Ng := Ng) (Q := sp.Pf)
    hν12 hν1 hρ hpν C.hKminus_pos C.hKmp hc_comb (by norm_num : (0 : ℝ) ≤ 7)
  obtain ⟨_, hce_hi_pos, _, βsp, _, hsp_all⟩ :=
    chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨_, _, _, _, βtrC, _, htrC_all⟩ := htr.2.2.1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C hch₀ hCf₀ hcf₀
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  have hce_hi : 0 < ce_hi := hce_hi_pos
  let cM0 : ℝ := M₀.coeff 0
  have hcM0 : 0 < cM0 := M₀.pos_zero
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  let cBlo : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcBlo : 0 < cBlo := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  obtain ⟨βsm, hβsm⟩ := ambient_decay_thresholds hν12 hν1 hp1 M₀ Np₀ N_ode N_init N_neg Nfc Npin NFa Nθ Nsharp sp
    hξ₀_pos hce_hi hcM0 hcBlo hC0
  -- Pack all thresholds into one opaque `βstar`
  obtain ⟨βstar, hβstar_min, hβ_pack⟩ : ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β, βstar ≤ β →
        (βode ≤ β ∧ βfc ≤ β ∧ βpin ≤ β ∧ βfast_u ≤ β ∧ βFa ≤ β ∧ βfive ≤ β ∧ βunst ≤ β) ∧
        (βprofC ≤ β ∧ βprofC' ≤ β ∧ βsc ≤ β ∧ βϖ ≤ β ∧ βinit ≤ β ∧ βneg ≤ β ∧ βct ≤ β) ∧
        (βshX ≤ β ∧ βg ≤ β ∧ βabs ≤ β ∧ βsp ≤ β ∧ βtrC ≤ β ∧ βsm ≤ β) := by
    let b1 := max (max (max βmin βode) (max βfc βpin)) (max (max βfast_u βFa) (max βfive βunst))
    let b2 := max (max (max βprofC βprofC') (max βsc βϖ)) (max (max βinit βneg) βct)
    let b3 := max (max (max βshX βg) (max βabs βsp)) (max βtrC βsm)
    refine ⟨max b1 (max b2 b3), le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _),
      fun β hβ => ?_⟩
    have hb1 : b1 ≤ β := (le_max_left _ _).trans hβ
    have hb2 : b2 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
    have hb3 : b3 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb1
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb1
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb1
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb1
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb1
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb1
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb1
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb2
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb2
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb2
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb2
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb2
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb2
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hb2
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb3
    · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb3
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb3
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hb3
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hb3
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hb3
  let ϑo : ℝ → ℝ := fun β => (refP ν β) ^ (-ξ₀)
  let Ntube : PosPoly := PosPoly.const 1 one_pos
  refine ⟨ϑo, ξ₀, Ntube, βstar, tendsto_vartheta_frakC hν12 hν1 hξ₀_pos sp, hξ₀_pos, hβstar_min,
    fun F₀ T₀ F T τmax y s₀ s₁ α₁ α₂ αf hCtx hF₀ hT₀ hβ₀ hH1 hH2 hCut hH3 hST hInit => ?_⟩
  have hs₀_mem : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩
  have hβ_mono : MonotoneOn y.β (Icc s₀ s₁) := beta_monoOn_of_pathCtx hCtx.toChartPathCtx hH1
  have hβ_ge_star : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβ₀.trans (hβ_mono hs₀_mem hs hs.1)
  have hβ_min_all : ∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s := fun s hs => hβstar_min.trans (hβ_ge_star s hs)
  have hβ₀_min : βmin ≤ y.β s₀ := hβ_min_all s₀ hs₀_mem
  obtain ⟨⟨hβ₀_ode, hβ₀_fc, hβ₀_pin, hβ₀_fu, hβ₀_Fa, hβ₀_five, hβ₀_unst⟩,
    ⟨hβ₀_pC, hβ₀_pC', hβ₀_sc, hβ₀_ϖ, hβ₀_init, hβ₀_neg, hβ₀_ct⟩,
    ⟨hβ₀_shX, hβ₀_g, hβ₀_abs, hβ₀_sp, hβ₀_trC, hβ₀_sm⟩⟩ := hβ_pack (y.β s₀) hβ₀
  -- Convert `SharpTube'` to `CoarseTube'` for `#57 ct17_causal_of`
  have hCoarse : CoarseTube' PF ρ C χ M₀ tp F T y s₀ s₁ := fun s hs hβs => by
    have hst := hST s hs hβs
    have hp := hβ_pack (y.β s) (hβ_ge_star s hs)
    have hsc := hsc_all (y.β s) hp.2.1.2.2.1
    have hsm := hβsm (y.β s) hp.2.2.2.2.2.2.2
    have ha0 : 0 < refA ν (y.β s) := by linarith only [hsc.1]
    have hP8 : 10 ^ 8 ≤ refP ν (y.β s) := hsc.2.2.2.2.1
    have hΔ_half : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 / 2 := by
      unfold deltaScale; rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]; exact hsm.1
    have hPs_le1 : sp.Ps.recip (refA ν (y.β s)) ≤ 1 := by
      unfold PosPoly.recip
      have h1 : 1 ≤ sp.Ps.eval (refA ν (y.β s)) := by
        have h0 : 0 ∈ Finset.range (sp.Ps.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        have hle : sp.Ps.coeff 0 ≤ sp.Ps.eval (refA ν (y.β s)) := by
          unfold PosPoly.eval
          simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Ps.coeff k * (refA ν (y.β s)) ^ k)
            (fun k _ => mul_nonneg (sp.Ps.nonneg k) (pow_nonneg ha0.le k)) h0
        exact sp.hPs1.trans hle
      exact inv_le_one_of_one_le₀ h1
    have hPamp_le1 : sp.Pamp.recip (refA ν (y.β s)) ≤ 1 := by
      unfold PosPoly.recip
      have h1 : 1 ≤ sp.Pamp.eval (refA ν (y.β s)) := by
        have h0 : 0 ∈ Finset.range (sp.Pamp.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        have hle : sp.Pamp.coeff 0 ≤ sp.Pamp.eval (refA ν (y.β s)) := by
          unfold PosPoly.eval
          simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Pamp.coeff k * (refA ν (y.β s)) ^ k)
            (fun k _ => mul_nonneg (sp.Pamp.nonneg k) (pow_nonneg ha0.le k)) h0
        exact sp.hPamp1.trans hle
      exact inv_le_one_of_one_le₀ h1
    have hβpos : 0 < y.β s := lt_trans zero_lt_one (hCtx.β_gt_one s hs)
    have hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
      mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
    have hS_le : ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) ≤
        refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
      unfold ambientS
      have hPΔ : 0 ≤ refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
        mul_nonneg (by linarith only [hP8]) hΔpos.le
      have h1 : refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 ≤
          (1 / 2) * (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by
        nlinarith only [hΔ_half, hPΔ]
      nlinarith only [hP8, hΔpos, h1]
    refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, ?_, ?_⟩
    · have hq := add_le_add hst.2.2.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.2.2.1
      dsimp only [ChartTraj.state, ChartState.a, ChartState.P, ChartState.β] at hq ⊢
      have hsum : sp.Ps.recip (refA ν (y.β s)) + sp.Pamp.recip (refA ν (y.β s)) ≤ tp.Qstar.eval (refA ν (y.β s)) := by
        dsimp only [tp]; rw [PosPoly.eval_const]; linarith only [hPs_le1, hPamp_le1]
      have hPΔ_nn : 0 ≤ refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
        mul_nonneg (by linarith only [hP8]) hΔpos.le
      calc _ ≤ (sp.Ps.recip (refA ν (y.β s)) + sp.Pamp.recip (refA ν (y.β s))) *
              (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by linarith only [hq]
        _ ≤ tp.Qstar.eval (refA ν (y.β s)) * (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) :=
            mul_le_mul_of_nonneg_right hsum hPΔ_nn
        _ = _ := by ring
    · dsimp only [ChartTraj.state, ChartState.a, ChartState.P, ChartState.β, tp]
      exact hst.2.2.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hS_le (sp.Xstar.eval_nonneg ha0.le)).trans_eq (by ring))
  -- Unpack `InitFormI0` at `s₀` and get `Ninit`-independent `|α₁|, |α₂|, |αf|, |κ₀|` bounds
  obtain ⟨κ₀, ρ₀u, ρ₀v, hNeg₀, _, hWu₀, hWv₀, hk₀_eq⟩ := hInit hβ₀_min
  set β₀ := y.β s₀; set a₀ := refA ν β₀; set P₀ := refP ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀; set Δb₀ := deltaFlat ρ P₀ Δ₀; set S₀_sc := ambientS P₀ Δ₀
  set S₀ := PF.five β₀ hβ₀_min
  have hsc₀ := hsc_all β₀ hβ₀_sc
  have ha₀5 : 50000 ≤ a₀ := hsc₀.1
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc₀.2.2.2.2.1
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hβ₀_pos : 0 < β₀ := lt_trans zero_lt_one (hCtx.β_gt_one s₀ hs₀_mem)
  have hΔ₀_pos : 0 < Δ₀ := mul_pos (M₀.eval_pos ha₀0.le) (Real.rpow_pos_of_pos hβ₀_pos _)
  have hfive₀ := hfive_all β₀ hβ₀_min hβ₀_five
  have hprofC'₀ := hprofC'_all β₀ hβ₀_min hβ₀_pC'
  have hprofC₀ := hprofC_all β₀ hβ₀_min hβ₀_pC
  have hfc₀ := hfc_all β₀ hβ₀_min hβ₀_fc hprofC'₀.1 (hprofC'₀.2.2 .fast (by simp [unstableModes]))
  have hfu₀ := hfast_u_all β₀ hβ₀_min hβ₀_fu hprofC₀.1 hprofC₀.2.1.toQualHypQ'
  have hpsi_fr₀ : ∀ j ∈ frameModes, ‖S₀.psi j‖ ≤ 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ := fun j hj => by
    have hj_u : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢; rcases hj with rfl | rfl <;> simp
    have hp := hpin_all β₀ hβ₀_min hβ₀_pin hprofC'₀.1 j hj (hprofC'₀.2.2 j hj_u)
    have hcj : S₀.pinCoeff j = 1 := pinCoeff_frame_eq_one S₀ hj
    have hϖ := hϖ_all β₀ hβ₀_min hβ₀_ϖ j hj
    have hϖ_P : frameVarpi ν β₀ (S₀.eig j) Np₀ ≤ Np₀.eval a₀ * P₀ :=
      hϖ.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hω0_le2])).trans_eq (Real.rpow_one _))
        (Np₀.eval_nonneg ha₀0.le))
    have hn1 : (1 / 2 : ℝ) ≤ S₀.augYNormWithDeriv C'.M (S₀.PhiAug j) (((S₀.eig j * S₀.kMode j : ℝ) : ℂ)) := by
      have h := hp.2.2.2.2.2.2.2.2.2.1; rw [hcj, abs_one] at h; linarith only [h]
    have hprod := hp.2.2.2.2.2.2.2.2.2.2.2
    have hsq1 : 1 ≤ √P₀ := by have := Real.sqrt_le_sqrt hP₀1; rwa [Real.sqrt_one] at this
    have hϖ_nn : 0 ≤ frameVarpi ν β₀ (S₀.eig j) Np₀ :=
      Real.rpow_nonneg (mul_nonneg (Np₀.eval_nonneg ha₀0.le) hP₀0.le) _
    have hdiv_le : Npin.eval a₀ * frameVarpi ν β₀ (S₀.eig j) Np₀ * a₀ / √P₀ ≤ Npin.eval a₀ * (Np₀.eval a₀ * P₀) * a₀ :=
      (div_le_self (mul_nonneg (mul_nonneg (Npin.eval_nonneg ha₀0.le) hϖ_nn) ha₀0.le) hsq1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖ_P (Npin.eval_nonneg ha₀0.le)) ha₀0.le)
    nlinarith only [hn1, hprod, hdiv_le, norm_nonneg (S₀.psi j)]
  have hST₀ := hST s₀ hs₀_mem hβ₀_min
  obtain ⟨hρu_m0, hρv_m0, hα1_bd, hα2_bd, hαf_bd, hκ₀_bd⟩ :=
    init_coords_and_kappa0_bound (M₀ := M₀) (Nfc := Nfc) (Npin := Npin) (Np₀ := Np₀)
      (sp := sp) (C0 := C0) hβ₀_min ha₀5 hP₀8 hC0 hΔ₀_pos (hH3.2.2.2 hβ₀_min)
      hST₀.2.2.2.1 ⟨hST₀.2.2.2.2.2.2.2.2.2.2.1, hST₀.2.2.2.2.2.2.2.2.2.2.2.1, hST₀.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hNeg₀ hWu₀ hWv₀ hk₀_eq
      ⟨hfive₀.2.2.2.2.2.2.1, hfive₀.2.2.2.2.2.2.2.1⟩
      ⟨hfive₀.2.2.2.2.2.2.2.2.1, hfive₀.2.2.2.2.2.2.2.2.2.1⟩
      hfc₀.2.2.2.2.2.1 hfc₀.2.2.2.2.2.2 hpsi_fr₀ hfu₀.1
  -- Unpack `Need.trajsourcev6_sharpX` on `[s₀, s₁]`
  obtain ⟨hshX_int, hcont_y0, hcont_x2W, hcont_x2R, hcont_dk⟩ :=
    hshX_all F₀ T₀ F T τmax y s₀ s₁ hCtx hF₀ hT₀ hβ₀_shX hH1 hH2 hCut hH3 hST
  -- Prove all three bounds on the open interior `s ∈ Ioo s₀ s₁` first!
  have hIoo_all : ∀ s ∈ Ioo s₀ s₁, ∀ hβs : βmin ≤ y.β s,
      let ys := y.state s
      let a := ys.a ν
      let P := ys.P ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      let calS := ambientS P Δ
      y0FnNorm a P C.M (profEvalE ν (y.β s)) (ys.filtWu PF ρ χ F T hβs) (ys.filtWv PF ρ χ F T hβs) +
          |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤
        (Nf.eval a * sp.Pf.recip a + ϑo (y.β s) * sp.frakC a) * Δ ∧
      x2Norm a (ys.filtWu PF ρ χ F T hβs) (ys.filtWv PF ρ χ F T hβs) +
          x2Norm a (ys.remRu PF ρ χ F T hβs) (ys.remRv PF ρ χ F T hβs) ≤
        Ntube.eval a * P ^ (-ξ₀) * calS := by
    intro s hs hβs
    have hs_cc : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
    obtain ⟨⟨hβs_ode, hβs_fc, hβs_pin, hβs_fu, hβs_Fa, hβs_five, hβs_unst⟩,
      ⟨hβs_pC, hβs_pC', hβs_sc, hβs_ϖ, _, _, _⟩,
      ⟨_, _, _, hβs_sp, hβs_trC, hβs_sm⟩⟩ := hβ_pack (y.β s) (hβ_ge_star s hs_cc)
    set ys := y.state s; set βs := y.β s; set as := refA ν βs; set Ps := refP ν βs; set μs := refMu ν βs
    set es := ys.speedE ν ρ; set εs := ys.eps ν ρ; set Bs := ys.B ρ
    set Δs := deltaScale M₀ ρ as βs; set calS := ambientS Ps Δs; set Δbs := deltaFlat ρ Ps Δs
    set Ds := PF.coupled βs hβs; set Ss := PF.five βs hβs; set Js := y.factorJ ν ρ s₀ s; set t := s - s₀
    have ht_pos : 0 < t := sub_pos.mpr hs.1
    have hgs := hg_all hCtx.toChartPathCtx hβ₀_g hH1 s hs_cc
    have hβ0_s : β₀ ≤ βs := hgs.1; have ha0_s : a₀ ≤ as := hgs.2.1; have hP0_s : P₀ ≤ Ps := hgs.2.2.1
    have habs_s := habs_all hCtx.toChartPathCtx hβ₀_abs hH1 s hs_cc
    have hscs := hsc_all βs hβs_sc
    have has5 : 50000 ≤ as := hscs.1; have has0 : 0 < as := by linarith only [has5]
    have hPs8 : 10 ^ 8 ≤ Ps := hscs.2.2.2.2.1
    have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
    have hPs0 : 0 < Ps := by linarith only [hPs8]
    have hsqPs0 : 0 < √Ps := Real.sqrt_pos.mpr hPs0
    have hβs_pos : 0 < βs := lt_trans zero_lt_one (hCtx.β_gt_one s hs_cc)
    have hβs1 : 1 ≤ βs := (hCtx.β_gt_one s hs_cc).le
    have hβ01 : 1 ≤ β₀ := (hCtx.β_gt_one s₀ hs₀_mem).le
    have hβsP : βs ≤ Ps := hscs.2.2.2.2.2.1
    have hβ0P : β₀ ≤ P₀ := hsc₀.2.2.2.2.2.1
    have hPs_ub : Ps ≤ 2 * βs * as := hscs.2.2.2.2.2.2.1
    have hP0_ub : P₀ ≤ 2 * β₀ * a₀ := hsc₀.2.2.2.2.2.2.1
    have hμs0 : 0 < μs := hscs.2.2.2.2.2.2.2.2.2.2.1
    have hes_nn : 0 ≤ es := (hH1 s hs_cc).2.2.1
    have hΔs_pos : 0 < Δs := mul_pos (M₀.eval_pos has0.le) (Real.rpow_pos_of_pos hβs_pos _)
    have hcalS_pos : 0 < calS := by dsimp only [calS, ambientS]; positivity
    have hS0_pos : 0 < S₀_sc := by dsimp only [S₀_sc, ambientS]; positivity
    have hJs_pos : 0 < Js := Real.exp_pos _
    have hST_s := hST s hs_cc hβs
    have hsp_s := hsp_all y (Icc s₀ s₁) s₀ s₁ hH1 s hs_cc hβs_sp
    have hsp_0 := hsp_all y (Icc s₀ s₁) s₀ s₁ hH1 s₀ hs₀_mem hβ₀_sp
    have hfive_s := hfive_all βs hβs hβs_five
    have hprofC_s := hprofC_all βs hβs hβs_pC
    have hprofC'_s := hprofC'_all βs hβs hβs_pC'
    have hFa_s := hFa_all βs hβs hβs_Fa
    have hfc_s := hfc_all βs hβs hβs_fc hprofC'_s.1 (hprofC'_s.2.2 .fast (by simp [unstableModes]))
    -- Unpack `fimiv7_unstableODE_statement'`, `ct17_causal_of`, `uc8_exactODE_of`, `Need.trajsourcev6_sharpX`
    have hUnst_s := hunst_all F₀ T₀ F T τmax y s₀ s₁ hCtx (fun r hr => (hβ_pack (y.β r) (hβ_ge_star r hr)).1.2.2.2.2.2.2) hH3 s hs hβs
    have hct_s := hct_all F₀ T₀ F T τmax y s₀ s₁ hCtx hF₀ hT₀ hβ₀_ct hH1 hH2 hCut hH3 hCoarse s hs_cc hβs
    have hode_s := hode_all F₀ T₀ F T τmax y s₀ s₁ hCtx
      (fun r hr => ⟨(hβ_pack (y.β r) (hβ_ge_star r hr)).1.1,
        (hprofC_all (y.β r) (hβ_min_all r hr) (hβ_pack (y.β r) (hβ_ge_star r hr)).2.1.1).1.1.1⟩)
      hH3 s hs hβs
    obtain ⟨hdom_intOut, hsharp_intOut, hWu_cont, hWv_cont, hdom_WX, houRep_WX⟩ := hshX_int s hs hβs
    -- `MemLp` of `refFa` at `βs` and `β₀ → βs`, and `Wu, Wv, Ru, Rv` at `βs`
    have htr_ss := htrC_all βs βs hβs hβs hβs_trC le_rfl hprofC_s.1 hprofC_s.1 hprofC_s.2.2
    have htr_0s := htrC_all β₀ βs hβ₀_min hβs hβ₀_trC hβ0_s hprofC₀.1 hprofC_s.1 hprofC₀.2.2
    have hFaU_m : MemLp (fun x => (refFaU ν βs x : ℂ)) 2 (ouMeasure as) := htr_ss.1.1
    have hFaV_m : MemLp (fun x => (refFaV ν βs x : ℂ)) 2 (ouMeasure as) := htr_ss.1.2.1
    set Wu := ys.filtWu PF ρ χ F T hβs; set Wv := ys.filtWv PF ρ χ F T hβs
    set Ru := ys.remRu PF ρ χ F T hβs; set Rv := ys.remRv PF ρ χ F T hβs
    set WX : H2Space as := (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
    have hMs_nn : 0 ≤ sp.CP.eval as * Ps * Δs := mul_nonneg (mul_nonneg (sp.CP.eval_nonneg has0.le) hPs0.le) hΔs_pos.le
    have hWu_m : MemLp (fun x => (Wu x : ℂ)) 2 (ouMeasure as) :=
      memLp_of_contOn_poly (k := 2) has0 hMs_nn hWu_cont fun x hx => by
        have h : |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ sp.CP.eval as * Ps * Δs * (1 + x) ^ 2 := hST_s.2.2.2.1 x hx
        linarith only [h, abs_nonneg (Wv x), abs_nonneg (Ru x), abs_nonneg (Rv x)]
    have hWv_m : MemLp (fun x => (Wv x : ℂ)) 2 (ouMeasure as) :=
      memLp_of_contOn_poly (k := 2) has0 hMs_nn hWv_cont fun x hx => by
        have h : |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ sp.CP.eval as * Ps * Δs * (1 + x) ^ 2 := hST_s.2.2.2.1 x hx
        linarith only [h, abs_nonneg (Wu x), abs_nonneg (Ru x), abs_nonneg (Rv x)]
    have hRu_m : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure as) := by
      have hfun : (fun x => (Ru x : ℂ)) = fun x => (Wu x : ℂ) + (y.k s : ℂ) * (refFaU ν βs x : ℂ) := by
        funext x; have h : Wu x = Ru x - y.k s * refFaU ν βs x := rfl; push_cast [show Ru x = Wu x + y.k s * refFaU ν βs x by linarith only [h]]; ring
      rw [hfun]; exact hWu_m.add (hFaU_m.const_mul _)
    have hRv_m : MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure as) := by
      have hfun : (fun x => (Rv x : ℂ)) = fun x => (Wv x : ℂ) + (y.k s : ℂ) * (refFaV ν βs x : ℂ) := by
        funext x; have h : Wv x = Rv x - y.k s * refFaV ν βs x := rfl; push_cast [show Rv x = Wv x + y.k s * refFaV ν βs x by linarith only [h]]; ring
      rw [hfun]; exact hWv_m.add (hFaV_m.const_mul _)
    -- Key decomposition of `(WX, y.k s)` and `(Ps : ℂ) * Ss.ellCLM WX = (derivWithin y.k : ℂ)`
    let fCausal : ℝ → AugSpace as := fun r =>
      if hr : βmin ≤ y.β r then
        Ss.causalKernel (s - r) (frozenForcingF' PF ρ χ F T y (Icc s₀ s₁) s₀ s r hβs hr)
      else 0
    let intOut : AugSpace as := ∫ r in Icc s₀ s, fCausal r
    let barState0 : AugSpace as :=
      ((R10.toLpOU as (fun x => ((y.state s₀).filtWu PF ρ χ F T hβ₀_min x : ℂ)),
        R10.toLpOU as (fun x => ((y.state s₀).filtWv PF ρ χ F T hβ₀_min x : ℂ))), (y.k s₀ : ℂ))
    let init : AugSpace as := Ss.augSemigroup t (Ss.projStable barState0)
    let u1 : AugSpace as := (((ys.frameA PF ρ χ F T hβs .frame1 / Ss.pinCoeff .frame1 : ℝ) : ℂ)) • Ss.PhiAug .frame1
    let u2 : AugSpace as := (((ys.frameA PF ρ χ F T hβs .frame2 / Ss.pinCoeff .frame2 : ℝ) : ℂ)) • Ss.PhiAug .frame2
    let uf : AugSpace as := ((ys.fastZf PF ρ χ F T hβs : ℝ) : ℂ) • Ss.PhiAug .fast
    let d1 : ℂ := ((Ss.eig .frame1 * ys.frameA PF ρ χ F T hβs .frame1 / Ss.pinCoeff .frame1 * Ss.kMode .frame1 : ℝ) : ℂ)
    let d2 : ℂ := ((Ss.eig .frame2 * ys.frameA PF ρ χ F T hβs .frame2 / Ss.pinCoeff .frame2 * Ss.kMode .frame2 : ℝ) : ℂ)
    let df : ℂ := ((Ss.eig .fast * ys.fastZf PF ρ χ F T hβs * Ss.kMode .fast : ℝ) : ℂ)
    let kDeriv_int : ℂ := (Ps : ℂ) * Ss.ellCLM intOut.1 + ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
    have hsplit_W : (WX, (y.k s : ℂ)) = ((Js : ℝ) : ℂ) • init + ((Js : ℝ) : ℂ) • intOut + (u1 + u2 + uf) := by
      have hu := hUnst_s.2.2
      have hbar_s : (if ht : βmin ≤ y.β s then
          ((R10.toLpOU as (fun x => ((y.state s).filtWu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s : ℂ)),
            R10.toLpOU as (fun x => ((y.state s).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s : ℂ))),
           ((y.k s / y.factorJ ν ρ s₀ s : ℝ) : ℂ)) else (0, 0)) =
          ((Js⁻¹ : ℝ) : ℂ) • (WX, (y.k s : ℂ)) := by
        rw [dite_eq_left_of_eq_true (eq_true hβs)]
        have h1 : (fun x => (((y.state s).filtWu PF ρ χ F T hβs x : ℂ) / (y.factorJ ν ρ s₀ s : ℂ))) =
            fun x => ((Js⁻¹ * Wu x : ℝ) : ℂ) := by
          funext x; rw [← Complex.ofReal_div, div_eq_inv_mul]
        have h2 : (fun x => (((y.state s).filtWv PF ρ χ F T hβs x : ℂ) / (y.factorJ ν ρ s₀ s : ℂ))) =
            fun x => ((Js⁻¹ * Wv x : ℝ) : ℂ) := by
          funext x; rw [← Complex.ofReal_div, div_eq_inv_mul]
        rw [h1, h2, toLpOU_smul_ne_zero (inv_ne_zero hJs_pos.ne'), toLpOU_smul_ne_zero (inv_ne_zero hJs_pos.ne')]
        ext1; · rfl
        · change ((y.k s / Js : ℝ) : ℂ) = ((Js⁻¹ : ℝ) : ℂ) * (y.k s : ℂ)
          rw [div_eq_inv_mul, Complex.ofReal_mul]
      have hbar_0 : (if ht : βmin ≤ y.β s₀ then
          ((R10.toLpOU as (fun x => ((y.state s₀).filtWu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s₀ : ℂ)),
            R10.toLpOU as (fun x => ((y.state s₀).filtWv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s₀ : ℂ))),
           ((y.k s₀ / y.factorJ ν ρ s₀ s₀ : ℝ) : ℂ)) else (0, 0)) = barState0 := by
        have hJ0 : y.factorJ ν ρ s₀ s₀ = 1 := by unfold ChartTraj.factorJ; simp
        rw [dite_eq_left_of_eq_true (eq_true hβ₀_min)]
        simp only [hJ0, Complex.ofReal_one, div_one]; rfl
      have hzeta : ∀ j ∈ unstableModes,
          Js * (if ht : βmin ≤ y.β s then
            (PF.five (y.β s) ht).psiFn j
              (fun x => (y.state s).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
              (fun x => (y.state s).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
          else 0) = Ss.psiFn j Ru Rv := fun j _ => by
        rw [dite_eq_left_of_eq_true (eq_true hβs)]
        have h1 : (fun x => (y.state s).remRu PF ρ χ F T hβs x / y.factorJ ν ρ s₀ s) = fun x => Js⁻¹ * Ru x := by
          funext x; rw [div_eq_inv_mul]
        have h2 : (fun x => (y.state s).remRv PF ρ χ F T hβs x / y.factorJ ν ρ s₀ s) = fun x => Js⁻¹ * Rv x := by
          funext x; rw [div_eq_inv_mul]
        rw [h1, h2, psiFn_smul_ne_zero Ss j (inv_ne_zero hJs_pos.ne'), ← mul_assoc, mul_inv_cancel₀ hJs_pos.ne', one_mul]
      dsimp only at hu
      rw [hbar_s, hbar_0] at hu
      have hmul := congrArg (((Js : ℝ) : ℂ) • ·) hu
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hJs_pos.ne', Complex.ofReal_one, one_smul,
        smul_add, smul_add, Finset.smul_sum] at hmul
      rw [hmul]
      congr 1
      unfold unstableModes
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hc1 : Ss.pinCoeff .frame1 = 1 := pinCoeff_frame_eq_one Ss (by simp [frameModes])
      have hc2 : Ss.pinCoeff .frame2 = 1 := pinCoeff_frame_eq_one Ss (by simp [frameModes])
      have ht1 : ((Js : ℝ) : ℂ) • ((if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn .frame1
          (fun x => (y.state s).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
          (fun x => (y.state s).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s) else 0 : ℝ) : ℂ) • Ss.PhiAug .frame1 = u1 := by
        rw [smul_smul, ← Complex.ofReal_mul, hzeta .frame1 (by simp [unstableModes])]
        dsimp only [u1]; unfold ChartState.frameA; change _ = ((Ss.pinCoeff .frame1 * Ss.psiFn .frame1 Ru Rv / Ss.pinCoeff .frame1 : ℝ) : ℂ) • _
        rw [hc1, one_mul, div_one]
      have ht2 : ((Js : ℝ) : ℂ) • ((if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn .frame2
          (fun x => (y.state s).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
          (fun x => (y.state s).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s) else 0 : ℝ) : ℂ) • Ss.PhiAug .frame2 = u2 := by
        rw [smul_smul, ← Complex.ofReal_mul, hzeta .frame2 (by simp [unstableModes])]
        dsimp only [u2]; unfold ChartState.frameA; change _ = ((Ss.pinCoeff .frame2 * Ss.psiFn .frame2 Ru Rv / Ss.pinCoeff .frame2 : ℝ) : ℂ) • _
        rw [hc2, one_mul, div_one]
      have htf : ((Js : ℝ) : ℂ) • ((if ht : βmin ≤ y.β s then (PF.five (y.β s) ht).psiFn .fast
          (fun x => (y.state s).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ s)
          (fun x => (y.state s).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ s) else 0 : ℝ) : ℂ) • Ss.PhiAug .fast = uf := by
        rw [smul_smul, ← Complex.ofReal_mul, hzeta .fast (by simp [unstableModes])]; rfl
      rw [ht1, ht2, htf]; abel
    have hdk_eq : (Ps : ℂ) * Ss.ellCLM WX = ((derivWithin y.k (Icc s₀ s₁) s : ℝ) : ℂ) := by
      have hd1 : derivWithin y.k (Icc s₀ s₁) s = ys.phik PF ρ χ F T hβs :=
        (hH3.2.2.1 s hs_cc hβs).derivWithin (hCtx.uniqueDiffOn s hs_cc)
      have hW_eq_R : WX = (R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ))) -
          ((y.k s : ℝ) : ℂ) • refColAt ν βs as := by
        ext1
        · change R10.toLpOU as (fun x => (Wu x : ℂ)) = R10.toLpOU as (fun x => (Ru x : ℂ)) - ((y.k s : ℝ) : ℂ) • R10.toLpOU as (fun x => (refFaU ν βs x : ℂ))
          rw [R10.toLpOU_eq_of_memLp hWu_m, R10.toLpOU_eq_of_memLp hRu_m, R10.toLpOU_eq_of_memLp hFaU_m,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; congr 1; funext x
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          change ((Ru x - y.k s * refFaU ν βs x : ℝ) : ℂ) = _; push_cast; ring
        · change R10.toLpOU as (fun x => (Wv x : ℂ)) = R10.toLpOU as (fun x => (Rv x : ℂ)) - ((y.k s : ℝ) : ℂ) • R10.toLpOU as (fun x => (refFaV ν βs x : ℂ))
          rw [R10.toLpOU_eq_of_memLp hWv_m, R10.toLpOU_eq_of_memLp hRv_m, R10.toLpOU_eq_of_memLp hFaV_m,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; congr 1; funext x
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          change ((Rv x - y.k s * refFaV ν βs x : ℝ) : ℂ) = _; push_cast; ring
      rw [hd1, hW_eq_R, map_sub, map_smul, smul_eq_mul, ellCLM_toLpOU_eq_pinFnAt Ss hRv_m]
      have hell_Fa : Ss.ellCLM (refColAt ν βs as) = 1 := by
        change Ss.ellCLM (R10.toLpOU as (fun x => (refFaU ν βs x : ℂ)), R10.toLpOU as (fun x => (refFaV ν βs x : ℂ))) = 1
        rw [ellCLM_toLpOU_eq_pinFnAt Ss hFaV_m, pinFnAt_refFa_eq_one Ss Ss.hnorm_frame1, Complex.ofReal_one]
      rw [hell_Fa, mul_one]; unfold ChartState.phik; push_cast; rfl
    have hd_split : (Ps : ℂ) * Ss.ellCLM WX =
        (Ps : ℂ) * Ss.ellCLM (((Js : ℝ) : ℂ) • init).1 + ((Js : ℝ) : ℂ) * kDeriv_int +
        ((εs * y.k s : ℝ) : ℂ) + (d1 + d2 + df) := by
      have hW1 : WX = (((Js : ℝ) : ℂ) • init).1 + (((Js : ℝ) : ℂ) • intOut).1 + (u1.1 + u2.1 + uf.1) :=
        congrArg Prod.fst hsplit_W
      have he1 := ellCLM_PhiAug_eq Ss hPs0 (Ss.heig_pos .frame1 (by simp [unstableModes])) hFaV_m
      have he2 := ellCLM_PhiAug_eq Ss hPs0 (Ss.heig_pos .frame2 (by simp [unstableModes])) hFaV_m
      have hef := ellCLM_PhiAug_eq Ss hPs0 (Ss.heig_pos .fast (by simp [unstableModes])) hFaV_m
      have hatom : ((Js : ℝ) : ℂ) * ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ) = -((εs * y.k s : ℝ) : ℂ) := by
        have hr : Js * pairDefectE PF ρ χ F T y s₀ s s hβs = -(εs * y.k s) := by
          unfold pairDefectE; dsimp only [Js, εs, ys]; rw [sub_self, zero_sub]
          have hJne : y.factorJ ν ρ s₀ s ≠ 0 := hJs_pos.ne'
          field_simp [hJne]
        rw [← Complex.ofReal_mul, hr, Complex.ofReal_neg]
      rw [hW1, map_add, map_add, map_add, map_add, mul_add, mul_add, mul_add, mul_add]
      have hu1_e : (Ps : ℂ) * Ss.ellCLM u1.1 = d1 := by
        dsimp only [u1, d1]; rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_left_comm, he1]; push_cast; ring
      have hu2_e : (Ps : ℂ) * Ss.ellCLM u2.1 = d2 := by
        dsimp only [u2, d2]; rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_left_comm, he2]; push_cast; ring
      have huf_e : (Ps : ℂ) * Ss.ellCLM uf.1 = df := by
        dsimp only [uf, df]; rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_left_comm, hef]; push_cast; ring
      have hint_e : (Ps : ℂ) * Ss.ellCLM (((Js : ℝ) : ℂ) • intOut).1 =
          ((Js : ℝ) : ℂ) * kDeriv_int + ((εs * y.k s : ℝ) : ℂ) := by
        dsimp only [kDeriv_int]; rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_add, hatom]; ring
      rw [hu1_e, hu2_e, huf_e, hint_e]; ring
    -- Apply `ambient_y0C2_split` to get the 6-term `Y` inequality!
    have hdom_init : R10.pairFormDomain Ds.ha init.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_Jinit : R10.pairFormDomain Ds.ha (((Js : ℝ) : ℂ) • init).1 := by
      rw [Prod.smul_fst]; exact hdom_init.smul _
    have hdom_Jint : R10.pairFormDomain Ds.ha (((Js : ℝ) : ℂ) • intOut).1 := by
      rw [Prod.smul_fst]; exact hdom_intOut.smul _
    have hdom_Phi : ∀ j, R10.pairFormDomain Ds.ha (Ss.PhiAug j).1 := fun j =>
      pairFormDomain_of_ouDomain (Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom))
    have hdom_u1 : R10.pairFormDomain Ds.ha u1.1 := by dsimp only [u1]; rw [Prod.smul_fst]; exact (hdom_Phi .frame1).smul _
    have hdom_u2 : R10.pairFormDomain Ds.ha u2.1 := by dsimp only [u2]; rw [Prod.smul_fst]; exact (hdom_Phi .frame2).smul _
    have hdom_uf : R10.pairFormDomain Ds.ha uf.1 := by dsimp only [uf]; rw [Prod.smul_fst]; exact (hdom_Phi .fast).smul _
    have hy0_LHS : y0FnNorm as Ps C.M (profEvalE ν βs) Wu Wv + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| =
        R10.y0C2Norm Ds.ha Ds.prof Ps C.M (WX, (y.k s : ℂ), (Ps : ℂ) * Ss.ellCLM WX) := by
      unfold R10.y0C2Norm
      rw [y0Norm_eq_y0FnNorm_of_real hdom_WX (fun x hx => (houRep_WX x hx).1) (fun x hx => (houRep_WX x hx).2),
        hdk_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hY_6 := ambient_y0C2_split (Pr := Ds.prof) (M := C.M) hPs0 hsplit_W hd_split
      hdom_Jinit hdom_Jint hdom_u1 hdom_u2 hdom_uf
    have hstrip_ne_C : (R10.obsStrip Ps C.M).Nonempty := ⟨1, zero_le_one, by
      have h1 : 10 ^ 6 ≤ Real.log Ps := hscs.2.2.2.1.trans (Real.log_le_log hβs_pos hβsP)
      have hM1 : 1 ≤ C.M := by linarith only [C.hH, C.hKin_gt_prof, C.hM_gt_Kin]
      rw [sub_self, mul_zero, add_zero]
      nlinarith only [abs_innerC0_le, h1, hM1]⟩
    have hJinit_Y : R10.y0C2Norm Ds.ha Ds.prof Ps C.M ((((Js : ℝ) : ℂ) • init).1, (((Js : ℝ) : ℂ) • init).2,
        (Ps : ℂ) * Ss.ellCLM (((Js : ℝ) : ℂ) • init).1) ≤ Js * Ss.augYNorm C.M init := by
      have h1 := augYNorm_smul_le Ss (M := C.M) ((Js : ℝ) : ℂ) hdom_init
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs_pos] at h1
    have hJint_Y : R10.y0C2Norm Ds.ha Ds.prof Ps C.M ((((Js : ℝ) : ℂ) • intOut).1, (((Js : ℝ) : ℂ) • intOut).2,
        ((Js : ℝ) : ℂ) * kDeriv_int) = Js * Ss.augYNormWithDeriv C.M intOut kDeriv_int := by
      have h1 := augYNormWithDeriv_smul Ss hPs0 hstrip_ne_C ((Js : ℝ) : ℂ) intOut kDeriv_int hdom_intOut
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs_pos] at h1
    -- Common scale comparisons at `βs` and `β₀`
    obtain ⟨_, _, hsmY1, hsmY2, hsmY3, _, _, _, _, hsmX1, hsmX2, _, _, _, _⟩ := hβsm βs hβs_sm
    obtain ⟨_, hsm0_e1, _, _, _, hsmY4a, hsmY4b, hsmY4c, hsmY4d, _, _, hsmX3a, hsmX3b, hsmX3c, hsmX3d⟩ := hβsm β₀ hβ₀_sm
    have hfrakC_s_ge : 1 ≤ sp.frakC as ∧ sp.K.eval as ≤ sp.frakC as := by
      unfold SharpTubeParams.frakC
      have h1 := sp.CP.eval_nonneg has0.le; have h2 := sp.CG.eval_nonneg has0.le
      have h3 := sp.K1.eval_nonneg has0.le; have h4 := sp.Xstar.eval_nonneg has0.le
      have h5 := sp.CD.eval_nonneg has0.le; have h6 := sp.CZ.eval_nonneg has0.le; have h7 := sp.K.eval_nonneg has0.le
      have hsq : 1 + sp.K.eval as ≤ (1 + sp.CD.eval as + sp.CZ.eval as + sp.K.eval as + 1) ^ 2 := by nlinarith only [h5, h6, h7]
      exact ⟨by nlinarith only [h1, h2, h3, h4, hsq], by nlinarith only [h1, h2, h3, h4, hsq]⟩
    have htp_le_4sp : tp.frakC as ≤ 4 * sp.frakC as := by
      unfold CoarseTubeParams.frakC SharpTubeParams.frakC; dsimp only [tp]; rw [PosPoly.eval_const]
      have h1 := sp.CP.eval_nonneg has0.le; have h2 := sp.CG.eval_nonneg has0.le
      have h3 := sp.K1.eval_nonneg has0.le; have h4 := sp.Xstar.eval_nonneg has0.le
      have h5 := sp.CD.eval_nonneg has0.le; have h6 := sp.CZ.eval_nonneg has0.le; have h7 := sp.K.eval_nonneg has0.le
      nlinarith only [h1, h2, h3, h4, h5, h6, h7]
    have hβ_P_rpow : ∀ {β P a : ℝ}, 1 ≤ β → β ≤ P → P ≤ 2 * β * a → 1 ≤ a →
        P ^ (-ξ₀) ≤ β ^ (-ξ₀) ∧ β ^ (-ξ₀) ≤ 2 * (1 + a) * P ^ (-ξ₀) := fun {β P a} hβ1' hβP' hPub' ha1' => by
      have hβp : 0 < β := by linarith only [hβ1']
      have hPp : 0 < P := lt_of_lt_of_le hβp hβP'
      refine ⟨Real.rpow_le_rpow_of_nonpos hβp hβP' (by linarith only [hξ₀_pos]), ?_⟩
      have h1 : P ^ ξ₀ ≤ (2 * (1 + a)) * β ^ ξ₀ := by
        have h2a1 : 1 ≤ 2 * (1 + a) := by linarith only [ha1']
        have hP2 : P ≤ (2 * (1 + a)) * β := by nlinarith only [hPub', hβ1']
        calc P ^ ξ₀ ≤ ((2 * (1 + a)) * β) ^ ξ₀ := Real.rpow_le_rpow hPp.le hP2 hξ₀_pos.le
          _ = (2 * (1 + a)) ^ ξ₀ * β ^ ξ₀ := Real.mul_rpow (by linarith only [h2a1]) hβp.le
          _ ≤ (2 * (1 + a)) * β ^ ξ₀ := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le h2a1 hξ₀_le1).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg hβp.le _)
      rw [Real.rpow_neg hβp.le, Real.rpow_neg hPp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hPp _)]
      calc (β ^ ξ₀)⁻¹ * P ^ ξ₀
          ≤ (β ^ ξ₀)⁻¹ * (2 * (1 + a) * β ^ ξ₀) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.rpow_nonneg hβp.le _))
        _ = 2 * (1 + a) * ((β ^ ξ₀)⁻¹ * β ^ ξ₀) := by ring
        _ = 2 * (1 + a) := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hβp _).ne', mul_one]
    have hβs_P := hβ_P_rpow hβs1 hβsP hPs_ub (by linarith only [has5])
    have hβ0_P := hβ_P_rpow hβ01 hβ0P hP0_ub (by linarith only [ha₀5])
    have hΔs_lo : cM0 * βs ^ (1 - pExp ρ) ≤ Δs ∧ cM0 * Ps ^ (1 - pExp ρ) ≤ Δs := by
      have hM : cM0 ≤ M₀.eval as := by
        dsimp only [cM0]; unfold PosPoly.eval
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => M₀.coeff k * as ^ k)
          (fun k _ => mul_nonneg (M₀.nonneg k) (pow_nonneg has0.le k)) (Finset.mem_range.mpr (Nat.succ_pos _))
      have h1 : cM0 * βs ^ (1 - pExp ρ) ≤ Δs := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hβs_pos.le _)
      have h2 : Ps ^ (1 - pExp ρ) ≤ βs ^ (1 - pExp ρ) := Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hp1])
      exact ⟨h1, (mul_le_mul_of_nonneg_left h2 hcM0.le).trans h1⟩
    have hΔ0_lo : cM0 * β₀ ^ (1 - pExp ρ) ≤ Δ₀ ∧ cM0 * P₀ ^ (1 - pExp ρ) ≤ Δ₀ := by
      have hM : cM0 ≤ M₀.eval a₀ := by
        dsimp only [cM0]; unfold PosPoly.eval
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => M₀.coeff k * a₀ ^ k)
          (fun k _ => mul_nonneg (M₀.nonneg k) (pow_nonneg ha₀0.le k)) (Finset.mem_range.mpr (Nat.succ_pos _))
      have h1 : cM0 * β₀ ^ (1 - pExp ρ) ≤ Δ₀ := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hβ₀_pos.le _)
      have h2 : P₀ ^ (1 - pExp ρ) ≤ β₀ ^ (1 - pExp ρ) := Real.rpow_le_rpow_of_nonpos hβ₀_pos hβ0P (by linarith only [hp1])
      exact ⟨h1, (mul_le_mul_of_nonneg_left h2 hcM0.le).trans h1⟩
    have hcalS_lo : cM0 ^ 2 ≤ calS := by
      have h1 : cM0 ^ 2 * Ps ^ (3 - 2 * pExp ρ) ≤ Ps * Δs ^ 2 := by
        have hsq : (cM0 * Ps ^ (1 - pExp ρ)) ^ 2 ≤ Δs ^ 2 := pow_le_pow_left₀ (by positivity) hΔs_lo.2 2
        have hp_e : Ps * (Ps ^ (1 - pExp ρ)) ^ 2 = Ps ^ (3 - 2 * pExp ρ) := by
          calc Ps * (Ps ^ (1 - pExp ρ)) ^ 2
              = Ps ^ (1 : ℝ) * (Ps ^ (1 - pExp ρ) * Ps ^ (1 - pExp ρ)) := by rw [Real.rpow_one, sq]
            _ = Ps ^ (1 + ((1 - pExp ρ) + (1 - pExp ρ))) := by rw [← Real.rpow_add hPs0, ← Real.rpow_add hPs0]
            _ = Ps ^ (3 - 2 * pExp ρ) := by congr 1; ring
        calc cM0 ^ 2 * Ps ^ (3 - 2 * pExp ρ) = cM0 ^ 2 * (Ps * (Ps ^ (1 - pExp ρ)) ^ 2) := by rw [hp_e]
          _ = Ps * (cM0 * Ps ^ (1 - pExp ρ)) ^ 2 := by ring
          _ ≤ Ps * Δs ^ 2 := mul_le_mul_of_nonneg_left hsq hPs0.le
      have h2 : 1 ≤ Ps ^ (3 - 2 * pExp ρ) := Real.one_le_rpow hPs1 (by linarith only [hp32])
      have h3 : cM0 ^ 2 ≤ cM0 ^ 2 * Ps ^ (3 - 2 * pExp ρ) := le_mul_of_one_le_right (sq_nonneg _) h2
      have h4 : Ps * Δs ^ 2 ≤ calS := by dsimp only [calS, ambientS]; linarith only [hΔs_pos]
      linarith only [h1, h3, h4]
    have hS0_lo : cM0 ^ 2 ≤ S₀_sc := by
      have h1 : cM0 ^ 2 * P₀ ^ (3 - 2 * pExp ρ) ≤ P₀ * Δ₀ ^ 2 := by
        have hsq : (cM0 * P₀ ^ (1 - pExp ρ)) ^ 2 ≤ Δ₀ ^ 2 := pow_le_pow_left₀ (by positivity) hΔ0_lo.2 2
        have hp_e : P₀ * (P₀ ^ (1 - pExp ρ)) ^ 2 = P₀ ^ (3 - 2 * pExp ρ) := by
          calc P₀ * (P₀ ^ (1 - pExp ρ)) ^ 2
              = P₀ ^ (1 : ℝ) * (P₀ ^ (1 - pExp ρ) * P₀ ^ (1 - pExp ρ)) := by rw [Real.rpow_one, sq]
            _ = P₀ ^ (1 + ((1 - pExp ρ) + (1 - pExp ρ))) := by rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
            _ = P₀ ^ (3 - 2 * pExp ρ) := by congr 1; ring
        calc cM0 ^ 2 * P₀ ^ (3 - 2 * pExp ρ) = cM0 ^ 2 * (P₀ * (P₀ ^ (1 - pExp ρ)) ^ 2) := by rw [hp_e]
          _ = P₀ * (cM0 * P₀ ^ (1 - pExp ρ)) ^ 2 := by ring
          _ ≤ P₀ * Δ₀ ^ 2 := mul_le_mul_of_nonneg_left hsq hP₀0.le
      have h2 : 1 ≤ P₀ ^ (3 - 2 * pExp ρ) := Real.one_le_rpow hP₀1 (by linarith only [hp32])
      have h3 : cM0 ^ 2 ≤ cM0 ^ 2 * P₀ ^ (3 - 2 * pExp ρ) := le_mul_of_one_le_right (sq_nonneg _) h2
      have h4 : P₀ * Δ₀ ^ 2 ≤ S₀_sc := by dsimp only [S₀_sc, ambientS]; linarith only [hΔ₀_pos]
      linarith only [h1, h3, h4]
    have hμs_P : μs ≤ 1024 * as ^ 3 * Ps ^ (-ν⁻¹) ∧ μs ≤ 1024 * as ^ 3 * βs ^ (-pExp ρ) := by
      have h1 : μs * Ps ^ (1 / ν) ≤ 1024 * as ^ 3 := hscs.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [one_div] at h1
      have hA : μs ≤ 1024 * as ^ 3 * Ps ^ (-ν⁻¹) := by
        rw [Real.rpow_neg hPs0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hPs0 _)]; exact h1
      have hB : μs ≤ 1024 * as ^ 3 * βs ^ (-pExp ρ) := by
        have hP_ge : βs ^ (pExp ρ) ≤ Ps ^ ν⁻¹ :=
          (Real.rpow_le_rpow hβs_pos.le hβsP (by linarith only [hp1])).trans (Real.rpow_le_rpow_of_exponent_le hPs1 hpν.le)
        rw [Real.rpow_neg hβs_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hβs_pos _)]
        exact (mul_le_mul_of_nonneg_left hP_ge hμs0.le).trans h1
      exact ⟨hA, hB⟩
    have hes_ub : es ≤ ce_hi * as * βs ^ (-pExp ρ) := hsp_s.2.2.2.2.2.2.1
    have he0_ub : (y.state s₀).speedE ν ρ ≤ ce_hi * a₀ * β₀ ^ (-pExp ρ) := hsp_0.2.2.2.2.2.2.1
    have he0_le1 : (y.state s₀).speedE ν ρ ≤ 1 :=
      he0_ub.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀) hce_hi.le)
        (Real.rpow_nonneg hβ₀_pos.le _)).trans hsm0_e1)
    have hPf0_le1 : sp.Pf.recip a₀ ≤ 1 := by
      unfold PosPoly.recip
      have hle : sp.Pf.coeff 0 ≤ sp.Pf.eval a₀ := by
        unfold PosPoly.eval
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Pf.coeff k * a₀ ^ k)
          (fun k _ => mul_nonneg (sp.Pf.nonneg k) (pow_nonneg ha₀0.le k)) (Finset.mem_range.mpr (Nat.succ_pos _))
      exact inv_le_one_of_one_le₀ (sp.hPf1.trans hle)
    have hPfs_le1 : sp.Pf.recip as ≤ 1 := by
      unfold PosPoly.recip
      have hle : sp.Pf.coeff 0 ≤ sp.Pf.eval as := by
        unfold PosPoly.eval
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => sp.Pf.coeff k * as ^ k)
          (fun k _ => mul_nonneg (sp.Pf.nonneg k) (pow_nonneg has0.le k)) (Finset.mem_range.mpr (Nat.succ_pos _))
      exact inv_le_one_of_one_le₀ (sp.hPf1.trans hle)
    -- Absorption helpers from `chart_path_absorption` (`0 ≤ ξ₀ ≤ 7`)
    have habs_Δ : Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t)) ≤ Ps ^ (-ξ₀) * Δs := by
      have hrat1 : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s
      have hpow : (Ps / P₀) ^ ξ₀ ≤ (Ps / P₀) ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hrat1 (by linarith only [hξ₀_le1])
      have h1 : Js * (Ps / P₀) ^ ξ₀ * (Δ₀ / Δs) * Real.exp (-(c_comb * a₀ * t)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hJs_pos.le)
          (div_nonneg hΔ₀_pos.le hΔs_pos.le)) (Real.exp_pos _).le).trans habs_s.1
      have hrp : P₀ ^ (-ξ₀) = (Ps / P₀) ^ ξ₀ * Ps ^ (-ξ₀) := by
        rw [Real.div_rpow hPs0.le hP₀0.le, Real.rpow_neg hP₀0.le, Real.rpow_neg hPs0.le]
        have hne : Ps ^ ξ₀ ≠ 0 := (Real.rpow_pos_of_pos hPs0 _).ne'
        field_simp [hne]
      calc Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))
          = (Js * (Ps / P₀) ^ ξ₀ * (Δ₀ / Δs) * Real.exp (-(c_comb * a₀ * t))) * (Ps ^ (-ξ₀) * Δs) := by
            rw [hrp]; field_simp [hΔs_pos.ne']
        _ ≤ 1 * (Ps ^ (-ξ₀) * Δs) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Ps ^ (-ξ₀) * Δs := one_mul _
    have habs_S : Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t)) ≤ Ps ^ (-ξ₀) * calS := by
      have hrat1 : 1 ≤ Ps / P₀ := (one_le_div hP₀0).mpr hP0_s
      have hpow : (Ps / P₀) ^ ξ₀ ≤ (Ps / P₀) ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hrat1 (by linarith only [hξ₀_le1])
      have h1 : Js * (Ps / P₀) ^ ξ₀ * (S₀_sc / calS) * Real.exp (-(c_comb * a₀ * t)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hJs_pos.le)
          (div_nonneg hS0_pos.le hcalS_pos.le)) (Real.exp_pos _).le).trans habs_s.2.1
      have hrp : P₀ ^ (-ξ₀) = (Ps / P₀) ^ ξ₀ * Ps ^ (-ξ₀) := by
        rw [Real.div_rpow hPs0.le hP₀0.le, Real.rpow_neg hP₀0.le, Real.rpow_neg hPs0.le]
        have hne : Ps ^ ξ₀ ≠ 0 := (Real.rpow_pos_of_pos hPs0 _).ne'
        field_simp [hne]
      calc Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))
          = (Js * (Ps / P₀) ^ ξ₀ * (S₀_sc / calS) * Real.exp (-(c_comb * a₀ * t))) * (Ps ^ (-ξ₀) * calS) := by
            rw [hrp]; field_simp [hcalS_pos.ne']
        _ ≤ 1 * (Ps ^ (-ξ₀) * calS) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Ps ^ (-ξ₀) * calS := one_mul _
    have hexp_Ps_c : Real.exp (-(Ps * t)) ≤ Real.exp (-(c_comb * a₀ * t)) := by
      apply Real.exp_le_exp.mpr
      have haP₀ : a₀ ≤ P₀ := by
        have h1 : (a₀ / 2) ^ 2 / 2 ≤ Real.exp (a₀ / 2) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ a₀ / 2 by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this, ha₀0]
        nlinarith only [h1, hsc₀.2.2.2.2.2.2.2.1, ha₀5]
      have h1 : c_comb * a₀ ≤ Ps := by nlinarith only [hc_comb_le1, haP₀, hP0_s, ha₀0]
      have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
      linarith only [h2]
    -- Unpack `uc8_initial_uniform` on `C'` and `uc8_initial_negligible_C` on `C`
    have hInit_s := hInit_all y s₀ s₁ hCtx.toChartPathCtx hβ₀_init hβ_min_all hH1
      (fun r hr => (hprofC'_all (y.β r) (hβ_min_all r hr) (hβ_pack (y.β r) (hβ_ge_star r hr)).2.1.2.1).1)
      (fun r hr hβr j hj => (hprofC'_all (y.β r) hβr (hβ_pack (y.β r) (hβ_ge_star r hr)).2.1.2.1).2.2 j hj)
      hβ₀_min s hs_cc hβs
    have hNeg_s := hNeg_all y s₀ s₁ hCtx.toChartPathCtx hβ₀_neg hβ_min_all hH1 s hs_cc hβs ρ₀u ρ₀v hNeg₀
    -- Decompose `barState0` into the 5 pieces of `InitFormI0` in `AugSpace as`!
    let embAug : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → AugSpace as := fun u v k =>
      ((R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ))), (k : ℂ))
    let Φ0_1 := embAug (fun x => S₀.phiU .frame1 x - S₀.kMode .frame1 * refFaU ν β₀ x)
      (fun x => S₀.phiV .frame1 x - S₀.kMode .frame1 * refFaV ν β₀ x) (S₀.kMode .frame1)
    let Φ0_2 := embAug (fun x => S₀.phiU .frame2 x - S₀.kMode .frame2 * refFaU ν β₀ x)
      (fun x => S₀.phiV .frame2 x - S₀.kMode .frame2 * refFaV ν β₀ x) (S₀.kMode .frame2)
    let Φ0_f := embAug (fun x => S₀.phiU .fast x - S₀.kMode .fast * refFaU ν β₀ x)
      (fun x => S₀.phiV .fast x - S₀.kMode .fast * refFaV ν β₀ x) (S₀.kMode .fast)
    let pair0 := embAug (fun x => -(refFaU ν β₀ x)) (fun x => -(refFaV ν β₀ x)) 1
    let ρ0_aug := embAug ρ₀u ρ₀v 0
    have hbar0_eq : barState0 = (α₁ : ℂ) • Φ0_1 + (α₂ : ℂ) • Φ0_2 + (αf : ℂ) • Φ0_f + (κ₀ : ℂ) • pair0 + ρ0_aug := by
      have hFaU0_m : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure as) := htr_0s.1.1
      have hFaV0_m : MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure as) := htr_0s.1.2.1
      have hφ1_0 := htr_0s.1.2.2.2 .frame1 (by simp [unstableModes])
      have hφ2_0 := htr_0s.1.2.2.2 .frame2 (by simp [unstableModes])
      have hφf_0 := htr_0s.1.2.2.2 .fast (by simp [unstableModes])
      have hρu_ms : MemLp (fun x => (ρ₀u x : ℂ)) 2 (ouMeasure as) := memLp_ouMeasure_of_le ha0_s hρu_m0
      have hρv_ms : MemLp (fun x => (ρ₀v x : ℂ)) 2 (ouMeasure as) := memLp_ouMeasure_of_le ha0_s hρv_m0
      have hm_sub : ∀ {f g : ℝ → ℝ} (c : ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => (g x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => ((f x - c * g x : ℝ) : ℂ)) 2 (ouMeasure as) := fun c hf hg => by
        convert hf.sub (hg.const_mul (c : ℂ)) using 1; ext x; simp [Pi.sub_apply]
      have hm_neg : ∀ {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
          MemLp (fun x => ((-(f x) : ℝ) : ℂ)) 2 (ouMeasure as) := fun hf => by
        convert hf.neg using 1; ext x; simp
      have hm1u := hm_sub (S₀.kMode .frame1) hφ1_0.1 hFaU0_m
      have hm2u := hm_sub (S₀.kMode .frame2) hφ2_0.1 hFaU0_m
      have hmfu := hm_sub (S₀.kMode .fast) hφf_0.1 hFaU0_m
      have hmpu := hm_neg hFaU0_m
      have hm1v := hm_sub (S₀.kMode .frame1) hφ1_0.2.1 hFaV0_m
      have hm2v := hm_sub (S₀.kMode .frame2) hφ2_0.2.1 hFaV0_m
      have hmfv := hm_sub (S₀.kMode .fast) hφf_0.2.1 hFaV0_m
      have hmpv := hm_neg hFaV0_m
      have hWu0_ms : MemLp (fun x => ((y.state s₀).filtWu PF ρ χ F T hβ₀_min x : ℂ)) 2 (ouMeasure as) := by
        convert ((((hm1u.const_mul (α₁ : ℂ)).add (hm2u.const_mul (α₂ : ℂ))).add (hmfu.const_mul (αf : ℂ))).add
          (hmpu.const_mul (κ₀ : ℂ))).add hρu_ms using 1
        ext x; simp only [Pi.add_apply, hWu₀ x]; dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
      have hWv0_ms : MemLp (fun x => ((y.state s₀).filtWv PF ρ χ F T hβ₀_min x : ℂ)) 2 (ouMeasure as) := by
        convert ((((hm1v.const_mul (α₁ : ℂ)).add (hm2v.const_mul (α₂ : ℂ))).add (hmfv.const_mul (αf : ℂ))).add
          (hmpv.const_mul (κ₀ : ℂ))).add hρv_ms using 1
        ext x; simp only [Pi.add_apply, hWv₀ x]; dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
      ext1
      · ext1
        · change R10.toLpOU as (fun x => ((y.state s₀).filtWu PF ρ χ F T hβ₀_min x : ℂ)) =
            (α₁ : ℂ) • R10.toLpOU as _ + (α₂ : ℂ) • R10.toLpOU as _ + (αf : ℂ) • R10.toLpOU as _ +
            (κ₀ : ℂ) • R10.toLpOU as _ + R10.toLpOU as _
          rw [R10.toLpOU_eq_of_memLp hWu0_ms, R10.toLpOU_eq_of_memLp (a := as) hm1u,
            R10.toLpOU_eq_of_memLp (a := as) hm2u, R10.toLpOU_eq_of_memLp (a := as) hmfu,
            R10.toLpOU_eq_of_memLp (a := as) hmpu, R10.toLpOU_eq_of_memLp hρu_ms]
          rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
            ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
          congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWu₀ x]
          dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
        · change R10.toLpOU as (fun x => ((y.state s₀).filtWv PF ρ χ F T hβ₀_min x : ℂ)) =
            (α₁ : ℂ) • R10.toLpOU as _ + (α₂ : ℂ) • R10.toLpOU as _ + (αf : ℂ) • R10.toLpOU as _ +
            (κ₀ : ℂ) • R10.toLpOU as _ + R10.toLpOU as _
          rw [R10.toLpOU_eq_of_memLp hWv0_ms, R10.toLpOU_eq_of_memLp (a := as) hm1v,
            R10.toLpOU_eq_of_memLp (a := as) hm2v, R10.toLpOU_eq_of_memLp (a := as) hmfv,
            R10.toLpOU_eq_of_memLp (a := as) hmpv, R10.toLpOU_eq_of_memLp hρv_ms]
          rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
            ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
          congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWv₀ x]
          dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
      · change ((y.state s₀).k : ℂ) = (α₁ : ℂ) * (S₀.kMode .frame1 : ℂ) + (α₂ : ℂ) * (S₀.kMode .frame2 : ℂ) +
          (αf : ℂ) * (S₀.kMode .fast : ℂ) + (κ₀ : ℂ) * (1 : ℂ) + (0 : ℂ)
        rw [hk₀_eq]; dsimp only [S₀, β₀, ChartTraj.state, ChartState.β]; push_cast; ring
    let out1 : AugSpace as := Ss.augSemigroup t (Ss.projStable Φ0_1)
    let out2 : AugSpace as := Ss.augSemigroup t (Ss.projStable Φ0_2)
    let outf : AugSpace as := Ss.augSemigroup t (Ss.projStable Φ0_f)
    let outp : AugSpace as := Ss.augSemigroup t (Ss.projStable pair0)
    let outρ : AugSpace as := Ss.augSemigroup t (Ss.projStable ρ0_aug)
    have hinit_eq : init = (α₁ : ℂ) • out1 + (α₂ : ℂ) • out2 + (αf : ℂ) • outf + (κ₀ : ℂ) • outp + outρ := by
      dsimp only [init, out1, out2, outf, outp, outρ]
      rw [hbar0_eq]
      exact clm_lin5 ((Ss.augSemigroup t).comp Ss.projStable) (α₁ : ℂ) (α₂ : ℂ) (αf : ℂ) (κ₀ : ℂ)
        Φ0_1 Φ0_2 Φ0_f pair0 ρ0_aug
    have hdom_o1 : R10.pairFormDomain Ds.ha out1.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_o2 : R10.pairFormDomain Ds.ha out2.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_of : R10.pairFormDomain Ds.ha outf.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_op : R10.pairFormDomain Ds.ha outp.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hdom_oρ : R10.pairFormDomain Ds.ha outρ.1 := augSemigroup_mem_pairFormDomain Ss ht_pos _
    have hinit_Y_tri : Ss.augYNorm C.M init ≤
        |α₁| * Ss.augYNorm C'.M out1 + |α₂| * Ss.augYNorm C'.M out2 +
        |αf| * Ss.augYNorm C'.M outf + |κ₀| * Ss.augYNorm C'.M outp + Ss.augYNorm C.M outρ := by
      rw [hinit_eq]
      exact augYNorm_lin5_le Ss hPs1 (enlargeCuts_M_ge_self C Kmax) hstrip_ne_C α₁ α₂ αf κ₀
        hdom_o1 hdom_o2 hdom_of hdom_op hdom_oρ
    have hinit_X_tri : ‖init.1‖ ≤
        |α₁| * ‖out1.1‖ + |α₂| * ‖out2.1‖ + |αf| * ‖outf.1‖ + |κ₀| * ‖outp.1‖ + ‖outρ.1‖ := by
      rw [hinit_eq]
      exact fst_norm_lin5_le α₁ α₂ αf κ₀ out1 out2 outf outp outρ
    -- Exponential rate comparisons `c_comb ≤ c_init, c_neg`
    have hexp_ci : Real.exp (-(c_init * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)) :=
      Real.exp_le_exp.mpr (by have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_comb_init ha₀0.le) ht_pos.le; linarith only [h])
    have hexp_cn : Real.exp (-(c_neg * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)) :=
      Real.exp_le_exp.mpr (by have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_comb_neg ha₀0.le) ht_pos.le; linarith only [h])
    -- Convenient `e₀ * P₀` and `P₀` power helpers at `β₀`
    have he0_P0 : (y.state s₀).speedE ν ρ * P₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2 := by
      have hβp : β₀ ^ (-pExp ρ) * β₀ ≤ 1 := by
        have h1 : β₀ ^ (-pExp ρ) * β₀ = β₀ ^ (-(pExp ρ - 1)) := by
          calc β₀ ^ (-pExp ρ) * β₀ = β₀ ^ (-pExp ρ) * β₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = β₀ ^ (-pExp ρ + 1) := (Real.rpow_add hβ₀_pos (-pExp ρ) 1).symm
            _ = β₀ ^ (-(pExp ρ - 1)) := by congr 1; ring
        rw [h1]; exact Real.rpow_le_one_of_one_le_of_nonpos hβ01 (by linarith only [hp1])
      calc (y.state s₀).speedE ν ρ * P₀ ≤ (ce_hi * a₀ * β₀ ^ (-pExp ρ)) * (2 * β₀ * a₀) :=
            mul_le_mul he0_ub hP0_ub hP₀0.le (by positivity)
        _ = 2 * ce_hi * a₀ ^ 2 * (β₀ ^ (-pExp ρ) * β₀) := by ring
        _ ≤ 2 * ce_hi * (1 + a₀) ^ 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₀0.le (by linarith only [ha₀0]) 2) (by positivity)) hβp (by positivity) (by positivity)
        _ = 2 * ce_hi * (1 + a₀) ^ 2 := mul_one _
    have he0_div_Δ0 : (y.state s₀).speedE ν ρ / Δ₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2 / cM0 * P₀ ^ (-1 : ℝ) := by
      have h1 : (y.state s₀).speedE ν ρ / Δ₀ ≤ (ce_hi * a₀ / cM0) * β₀⁻¹ := by
        rw [div_le_iff₀ hΔ₀_pos]
        have hr : β₀ ^ (-pExp ρ) = β₀⁻¹ * β₀ ^ (1 - pExp ρ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hβ₀_pos]; congr 1; ring
        calc (y.state s₀).speedE ν ρ ≤ ce_hi * a₀ * β₀ ^ (-pExp ρ) := he0_ub
          _ = (ce_hi * a₀ / cM0) * β₀⁻¹ * (cM0 * β₀ ^ (1 - pExp ρ)) := by rw [hr]; field_simp [hcM0.ne']
          _ ≤ (ce_hi * a₀ / cM0) * β₀⁻¹ * Δ₀ := mul_le_mul_of_nonneg_left hΔ0_lo.1 (by positivity)
      have hβinv : β₀⁻¹ ≤ 2 * (1 + a₀) * P₀ ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hβ₀_pos hP₀0, one_mul]
        nlinarith only [hP0_ub, hβ₀_pos]
      calc (y.state s₀).speedE ν ρ / Δ₀ ≤ (ce_hi * a₀ / cM0) * (2 * (1 + a₀) * P₀ ^ (-1 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hβinv (by positivity))
        _ ≤ 2 * ce_hi * (1 + a₀) ^ 2 / cM0 * P₀ ^ (-1 : ℝ) := by
            have hle : a₀ * (1 + a₀) ≤ (1 + a₀) ^ 2 := by nlinarith only [ha₀0]
            have h2 : ce_hi * a₀ / cM0 * (2 * (1 + a₀)) ≤ 2 * ce_hi * (1 + a₀) ^ 2 / cM0 := by
              have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * ce_hi / cM0 by positivity)
              exact (le_of_eq (by ring)).trans (hm.trans (le_of_eq (by ring)))
            exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP₀0.le (-1 : ℝ)))
    have hP0_m7_Δ0 : P₀ ^ (-7 : ℝ) ≤ cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀ := by
      have h1 : cM0 * P₀ ^ (-1 : ℝ) ≤ Δ₀ :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hp32])) hcM0.le).trans hΔ0_lo.2
      have hp : P₀ ^ (-7 : ℝ) = P₀ ^ (-6 : ℝ) * P₀ ^ (-1 : ℝ) := by rw [← Real.rpow_add hP₀0]; norm_num
      calc P₀ ^ (-7 : ℝ) = cM0⁻¹ * P₀ ^ (-6 : ℝ) * (cM0 * P₀ ^ (-1 : ℝ)) := by rw [hp]; field_simp [hcM0.ne']
        _ ≤ cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hP0_m8_Δ0 : P₀ ^ (-8 : ℝ) ≤ cM0⁻¹ * P₀ ^ (-7 : ℝ) * Δ₀ := by
      have h1 : cM0 * P₀ ^ (-1 : ℝ) ≤ Δ₀ :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hp32])) hcM0.le).trans hΔ0_lo.2
      have hp : P₀ ^ (-8 : ℝ) = P₀ ^ (-7 : ℝ) * P₀ ^ (-1 : ℝ) := by rw [← Real.rpow_add hP₀0]; norm_num
      calc P₀ ^ (-8 : ℝ) = cM0⁻¹ * P₀ ^ (-7 : ℝ) * (cM0 * P₀ ^ (-1 : ℝ)) := by rw [hp]; field_simp [hcM0.ne']
        _ ≤ cM0⁻¹ * P₀ ^ (-7 : ℝ) * Δ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hP0_mH0_8 : P₀ ^ (-C.H0) ≤ P₀ ^ (-8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [C.hH0])
    have hP0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → P₀ ^ (-r) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := fun {r} hr => by
      have h1 : P₀ ^ (-r) ≤ P₀ ^ (-(2 * ξ₀)) := Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [hr])
      have h2 : P₀ ^ (-(2 * ξ₀)) = P₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by rw [← Real.rpow_add hP₀0]; congr 1; ring
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_right hβ0_P.1 (Real.rpow_nonneg hP₀0.le _))
    have hPs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → Ps ^ (-r) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := fun {r} hr => by
      have h1 : Ps ^ (-r) ≤ Ps ^ (-(2 * ξ₀)) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hr])
      have h2 : Ps ^ (-(2 * ξ₀)) = Ps ^ (-ξ₀) * Ps ^ (-ξ₀) := by rw [← Real.rpow_add hPs0]; congr 1; ring
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_right hβs_P.1 (Real.rpow_nonneg hPs0.le _))
    have hβs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → βs ^ (-r) ≤ 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) := fun {r} hr => by
      have h1 : βs ^ (-r) ≤ βs ^ (-(2 * ξ₀)) := Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [hr])
      have h2 : βs ^ (-(2 * ξ₀)) = βs ^ (-ξ₀) * βs ^ (-ξ₀) := by rw [← Real.rpow_add hβs_pos]; congr 1; ring
      calc βs ^ (-r) ≤ βs ^ (-ξ₀) * βs ^ (-ξ₀) := h1.trans_eq h2
        _ ≤ βs ^ (-ξ₀) * (2 * (1 + as) * Ps ^ (-ξ₀)) := mul_le_mul_of_nonneg_left hβs_P.2 (Real.rpow_nonneg hβs_pos.le _)
        _ = 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by ring
    have hβ0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → β₀ ^ (-r) ≤ 2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := fun {r} hr => by
      have h1 : β₀ ^ (-r) ≤ β₀ ^ (-(2 * ξ₀)) := Real.rpow_le_rpow_of_exponent_le hβ01 (by linarith only [hr])
      have h2 : β₀ ^ (-(2 * ξ₀)) = β₀ ^ (-ξ₀) * β₀ ^ (-ξ₀) := by rw [← Real.rpow_add hβ₀_pos]; congr 1; ring
      calc β₀ ^ (-r) ≤ β₀ ^ (-ξ₀) * β₀ ^ (-ξ₀) := h1.trans_eq h2
        _ ≤ β₀ ^ (-ξ₀) * (2 * (1 + a₀) * P₀ ^ (-ξ₀)) := mul_le_mul_of_nonneg_left hβ0_P.2 (Real.rpow_nonneg hβ₀_pos.le _)
        _ = 2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by ring
    -- =========================================================================
    -- PART A: `(uc8:closeY)` on `s ∈ Ioo s₀ s₁`
    -- =========================================================================
    -- (A0) Leading fast unstable term `u_f`
    have hY_uf : Ss.augYNormWithDeriv C.M uf df ≤ N_ode.eval as * sp.Pf.recip as * Δs := by
      have h1 := hode_s.2.2.2.2.1
      have h2 := hST_s.2.2.2.2.2.2.2.2.2.2.2.2.1
      calc Ss.augYNormWithDeriv C.M uf df ≤ N_ode.eval as * Ps * |ys.fastZf PF ρ χ F T hβs| := h1
        _ ≤ N_ode.eval as * Ps * (sp.Pf.recip as * Δs / Ps) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (N_ode.eval_nonneg has0.le) hPs0.le)
        _ = N_ode.eval as * sp.Pf.recip as * Δs := by field_simp [hPs0.ne']
    -- (A1) Unstable frame modes `u1 + u2 ≤ (1/4) P_s^{-ξ₀} Δ_s`
    have hY_u12 : Ss.augYNormWithDeriv C.M u1 d1 + Ss.augYNormWithDeriv C.M u2 d2 ≤
        (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
      have hfr : ∀ j ∈ frameModes,
          Ss.augYNormWithDeriv C.M
            ((((ys.frameA PF ρ χ F T hβs j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j)
            (((Ss.eig j * ys.frameA PF ρ χ F T hβs j / Ss.pinCoeff j * Ss.kMode j : ℝ) : ℂ)) ≤
          (if j = .frame1 then sp.eps1 else sp.eps2) *
            N_ode.eval as * Np₀.eval as * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) * Δs := fun j hj => by
        have ho := (hode_s.2.2.2.1 j hj).1
        have hϖ := hϖ_all βs hβs hβs_ϖ j hj
        have hT8j : |ys.frameA PF ρ χ F T hβs j| ≤ (if j = .frame1 then sp.eps1 else sp.eps2) * (Δs * Ps ^ (-omega0 ρ)) := by
          simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp only [↓reduceIte]; exact hST_s.2.2.2.2.2.2.2.2.2.2.1
          · simp only [show ModeIdx.frame2 ≠ .frame1 by decide, ↓reduceIte]; exact hST_s.2.2.2.2.2.2.2.2.2.2.2.1
        have hpow : Ps ^ (omega0 ρ / 2) * Ps ^ (-omega0 ρ) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
          rw [← Real.rpow_add hPs0, show omega0 ρ / 2 + -omega0 ρ = -(omega0 ρ / 2) by ring]
          exact hPs_2ξ (by dsimp only [ξ₀]; linarith only [h2η_ω0])
        have heps_nn : 0 ≤ (if j = .frame1 then sp.eps1 else sp.eps2) := by split_ifs <;> linarith only [sp.heps1, sp.heps2]
        calc _ ≤ N_ode.eval as * (Np₀.eval as * Ps ^ (omega0 ρ / 2)) * (1 + as) *
                ((if j = .frame1 then sp.eps1 else sp.eps2) * (Δs * Ps ^ (-omega0 ρ))) :=
              ho.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hϖ (N_ode.eval_nonneg has0.le))
                (by linarith only [has0] : as ≤ 1 + as) has0.le (by have := N_ode.eval_nonneg has0.le; have := Np₀.eval_nonneg has0.le; positivity))
                hT8j (abs_nonneg _) (by have := N_ode.eval_nonneg has0.le; have := Np₀.eval_nonneg has0.le; positivity))
          _ = (if j = .frame1 then sp.eps1 else sp.eps2) * N_ode.eval as * Np₀.eval as * (1 + as) *
                (Ps ^ (omega0 ρ / 2) * Ps ^ (-omega0 ρ)) * Δs := by ring
          _ ≤ (if j = .frame1 then sp.eps1 else sp.eps2) * N_ode.eval as * Np₀.eval as * (1 + as) *
                (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * Δs :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
                (by have := N_ode.eval_nonneg has0.le; have := Np₀.eval_nonneg has0.le; positivity)) hΔs_pos.le
          _ = _ := by ring
      have h1 := hfr .frame1 (by simp [frameModes]); simp only [↓reduceIte] at h1
      have h2 := hfr .frame2 (by simp [frameModes]); simp only [show ModeIdx.frame2 ≠ .frame1 by decide, ↓reduceIte] at h2
      have hsum : Ss.augYNormWithDeriv C.M u1 d1 + Ss.augYNormWithDeriv C.M u2 d2 ≤
          ((sp.eps1 + sp.eps2) * N_ode.eval as * Np₀.eval as * (1 + as) * βs ^ (-ξ₀)) * (Ps ^ (-ξ₀) * Δs) := by
        linarith only [h1, h2]
      have h3 : ((sp.eps1 + sp.eps2) * N_ode.eval as * Np₀.eval as * (1 + as) * βs ^ (-ξ₀)) * (Ps ^ (-ξ₀) * Δs) ≤
          (1 / 4) * (Ps ^ (-ξ₀) * Δs) := mul_le_mul_of_nonneg_right hsmY1 (by positivity)
      have h4 : (1 / 4 : ℝ) * (Ps ^ (-ξ₀) * Δs) ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
        have := mul_le_mul_of_nonneg_left hfrakC_s_ge.1 (show 0 ≤ (1 / 4) * Ps ^ (-ξ₀) * Δs by positivity)
        linarith only [this]
      linarith only [hsum, h3, h4]
    -- (A2) Causal interior `Js * augYNormWithDeriv intOut kDeriv ≤ (1/4) P_s^{-ξ₀} sp.frakC Δ_s`
    have hY_int : Js * Ss.augYNormWithDeriv C.M intOut kDeriv_int ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
      have hct := hct_s.2.1
      have hbr : interiorTheta ν ρ M₀ Nθ H' ys ≤
          Nθ.eval as * (M₀.eval as + 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 + 1024 * (1 + as) ^ 3 +
            2 * ce_hi * (1 + as) ^ 2 + 1 + 1024 * (1 + as) ^ 3 + (cBlo * cM0)⁻¹ + 1) *
            (2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
        unfold interiorTheta
        have ha_st : ys.a ν = as := rfl; have hP_st : ys.P ν = Ps := rfl
        rw [ha_st, hP_st]
        have hβ2η : βs ^ (-2 * η) ≤ 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
          have : -(2 * η) = -2 * η := by ring
          rw [← this]; exact hβs_2ξ (by dsimp only [ξ₀]; linarith only [hη_pos])
        have ht1 : Δs ≤ M₀.eval as * βs ^ (-2 * η) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_p1])) (M₀.eval_nonneg has0.le)
        have ht2 : (es + μs) * √Ps / Δs ≤ 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 * βs ^ (-2 * η) := by
          have heμ : es + μs ≤ (ce_hi + 1024) * (1 + as) ^ 3 * βs ^ (-pExp ρ) := by
            have ha13 : as ≤ (1 + as) ^ 3 := by
              have hsq : 1 ≤ (1 + as) ^ 2 := by nlinarith only [has0]
              nlinarith only [hsq, has0]
            have ha33 : as ^ 3 ≤ (1 + as) ^ 3 := pow_le_pow_left₀ has0.le (by linarith only [has0]) 3
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha13 hce_hi.le) (Real.rpow_nonneg hβs_pos.le (-pExp ρ))
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha33 (by norm_num : (0 : ℝ) ≤ 1024)) (Real.rpow_nonneg hβs_pos.le (-pExp ρ))
            linarith only [hes_ub, hμs_P.2, h1, h2]
          have hsq : √Ps ≤ 2 * (1 + as) * βs ^ (1 / 2 : ℝ) := by
            have h1 : Ps ≤ (2 * (1 + as) * βs ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, ← Real.rpow_natCast (βs ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hβs_pos.le]
              norm_num
              have h2a : 2 * as ≤ 4 * (1 + as) ^ 2 := by nlinarith only [has0]
              have hm := mul_le_mul_of_nonneg_right h2a hβs_pos.le
              linarith only [hPs_ub, hm]
            exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
          have hβp : βs ^ (-pExp ρ) * βs ^ (1 / 2 : ℝ) = βs ^ (-1 / 2 : ℝ) * βs ^ (1 - pExp ρ) := by
            rw [← Real.rpow_add hβs_pos, ← Real.rpow_add hβs_pos]; congr 1; ring
          have hβhalf : βs ^ (-1 / 2 : ℝ) ≤ βs ^ (-2 * η) := Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_half])
          rw [div_le_iff₀ hΔs_pos]
          calc (es + μs) * √Ps ≤ ((ce_hi + 1024) * (1 + as) ^ 3 * βs ^ (-pExp ρ)) * (2 * (1 + as) * βs ^ (1 / 2 : ℝ)) :=
                mul_le_mul heμ hsq hsqPs0.le (by positivity)
            _ = 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (βs ^ (-pExp ρ) * βs ^ (1 / 2 : ℝ)) := by ring
            _ = 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (βs ^ (-1 / 2 : ℝ) * βs ^ (1 - pExp ρ)) := by rw [hβp]
            _ = 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 * βs ^ (-1 / 2 : ℝ) * (cM0 * βs ^ (1 - pExp ρ)) := by
                field_simp [hcM0.ne']
            _ ≤ 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 * βs ^ (-2 * η) * Δs :=
                mul_le_mul (mul_le_mul_of_nonneg_left hβhalf (by positivity)) hΔs_lo.1 (by positivity) (by positivity)
        have ht3 : μs * √Ps ≤ 1024 * (1 + as) ^ 3 * βs ^ (-2 * η) := by
          have hsq : √Ps = Ps ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Ps
          have h1 : Ps ^ (-ν⁻¹) * Ps ^ (1 / 2 : ℝ) ≤ βs ^ (-2 * η) := by
            rw [← Real.rpow_add hPs0]
            exact (Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hνinv_gt1, h2η_half])).trans
              (Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hη_pos]))
          calc μs * √Ps ≤ (1024 * as ^ 3 * Ps ^ (-ν⁻¹)) * Ps ^ (1 / 2 : ℝ) := by rw [hsq]; exact mul_le_mul_of_nonneg_right hμs_P.1 (by positivity)
            _ = 1024 * as ^ 3 * (Ps ^ (-ν⁻¹) * Ps ^ (1 / 2 : ℝ)) := by ring
            _ ≤ 1024 * (1 + as) ^ 3 * βs ^ (-2 * η) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has0.le (by linarith only [has0]) 3) (by norm_num)) h1 (by positivity) (by positivity)
        have ht4 : es * Ps ≤ 2 * ce_hi * (1 + as) ^ 2 * βs ^ (-2 * η) := by
          have hp : βs ^ (-pExp ρ) * βs = βs ^ (1 - pExp ρ) := by
            calc βs ^ (-pExp ρ) * βs = βs ^ (-pExp ρ) * βs ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = βs ^ (-pExp ρ + 1) := (Real.rpow_add hβs_pos (-pExp ρ) 1).symm
              _ = βs ^ (1 - pExp ρ) := by congr 1; ring
          calc es * Ps ≤ (ce_hi * as * βs ^ (-pExp ρ)) * (2 * βs * as) := mul_le_mul hes_ub hPs_ub hPs0.le (by positivity)
            _ = 2 * ce_hi * as ^ 2 * (βs ^ (-pExp ρ) * βs) := by ring
            _ ≤ 2 * ce_hi * (1 + as) ^ 2 * βs ^ (-2 * η) := by
                rw [hp]; exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has0.le (by linarith only [has0]) 2) (by positivity))
                  (Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_p1])) (Real.rpow_nonneg hβs_pos.le _) (by positivity)
        have ht5 : Ps ^ (-pExp ρ) ≤ 1 * βs ^ (-2 * η) := by
          rw [one_mul]
          exact (Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hp1])).trans
            (Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_half, hp1]))
        have ht6 : μs * Ps ^ (2 - pExp ρ) ≤ 1024 * (1 + as) ^ 3 * βs ^ (-2 * η) := by
          have h1 : Ps ^ (-ν⁻¹) * Ps ^ (2 - pExp ρ) ≤ βs ^ (-2 * η) := by
            rw [← Real.rpow_add hPs0]
            exact (Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [h2η_p1, h2η_ν1, hη_pos])).trans
              (Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hη_pos]))
          calc μs * Ps ^ (2 - pExp ρ) ≤ (1024 * as ^ 3 * Ps ^ (-ν⁻¹)) * Ps ^ (2 - pExp ρ) :=
                mul_le_mul_of_nonneg_right hμs_P.1 (Real.rpow_nonneg hPs0.le _)
            _ = 1024 * as ^ 3 * (Ps ^ (-ν⁻¹) * Ps ^ (2 - pExp ρ)) := by ring
            _ ≤ 1024 * (1 + as) ^ 3 * βs ^ (-2 * η) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has0.le (by linarith only [has0]) 3) (by norm_num)) h1 (by positivity) (by positivity)
        have ht7 : (Bs * Δs)⁻¹ ≤ (cBlo * cM0)⁻¹ * βs ^ (-2 * η) := by
          have hBlo : cBlo * βs ^ pExp ρ ≤ Bs := by
            refine le_trans (le_of_eq ?_) hsp_s.2.2.2.1
            dsimp only [cBlo]; rw [div_eq_mul_inv, Real.mul_rpow hβs_pos.le (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
          have hprod : cBlo * cM0 * βs ≤ Bs * Δs := by
            have hp : βs ^ pExp ρ * βs ^ (1 - pExp ρ) = βs := by rw [← Real.rpow_add hβs_pos]; norm_num
            have hBs_nn : 0 ≤ Bs := le_trans (by positivity) hBlo
            calc cBlo * cM0 * βs = cBlo * cM0 * (βs ^ pExp ρ * βs ^ (1 - pExp ρ)) := by rw [hp]
              _ = (cBlo * βs ^ pExp ρ) * (cM0 * βs ^ (1 - pExp ρ)) := by ring
              _ ≤ Bs * Δs := mul_le_mul hBlo hΔs_lo.1 (by positivity) hBs_nn
          have h1 : (Bs * Δs)⁻¹ ≤ (cBlo * cM0)⁻¹ * βs⁻¹ := by
            rw [← mul_inv]; exact inv_anti₀ (by positivity) hprod
          have h2 : βs⁻¹ ≤ βs ^ (-2 * η) := by
            rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_half])
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have ht8 : Ps ^ (-H') ≤ 1 * βs ^ (-2 * η) := by
          rw [one_mul]
          exact (Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hH'])).trans
            (Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [hH', h2η_half]))
        have hsum_br : Δs + (es + μs) * √Ps / Δs + μs * √Ps + es * Ps + Ps ^ (-pExp ρ) +
            μs * Ps ^ (2 - pExp ρ) + (Bs * Δs)⁻¹ + Ps ^ (-H') ≤
            (M₀.eval as + 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 + 1024 * (1 + as) ^ 3 +
              2 * ce_hi * (1 + as) ^ 2 + 1 + 1024 * (1 + as) ^ 3 + (cBlo * cM0)⁻¹ + 1) * βs ^ (-2 * η) := by
          linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
        calc Nθ.eval as * (Δs + (es + μs) * √Ps / Δs + μs * √Ps + es * Ps + Ps ^ (-pExp ρ) +
                μs * Ps ^ (2 - pExp ρ) + (Bs * Δs)⁻¹ + Ps ^ (-H'))
            ≤ Nθ.eval as * ((M₀.eval as + 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 + 1024 * (1 + as) ^ 3 +
                2 * ce_hi * (1 + as) ^ 2 + 1 + 1024 * (1 + as) ^ 3 + (cBlo * cM0)⁻¹ + 1) * βs ^ (-2 * η)) :=
              mul_le_mul_of_nonneg_left hsum_br (Nθ.eval_nonneg has0.le)
          _ ≤ _ := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left hβ2η (by have := Nθ.eval_nonneg has0.le; have := M₀.eval_nonneg has0.le; positivity)
      have h4θ : 4 * interiorTheta ν ρ M₀ Nθ H' ys ≤ (1 / 4) * Ps ^ (-ξ₀) := by
        have h1 := mul_le_mul_of_nonneg_left hbr (by norm_num : (0 : ℝ) ≤ 4)
        have h2 := mul_le_mul_of_nonneg_right hsmY2 (Real.rpow_nonneg hPs0.le (-ξ₀))
        linarith only [h1, h2]
      have hθ_nn : 0 ≤ interiorTheta ν ρ M₀ Nθ H' ys := by
        unfold interiorTheta; have := Nθ.eval_nonneg has0.le
        have hBs0 : 0 < Bs := lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hβs_pos (mul_pos hρ0 hKp0)) _) hsp_s.2.2.2.1
        change 0 ≤ Nθ.eval as * (Δs + (es + μs) * √Ps / Δs + μs * √Ps + es * Ps + Ps ^ (-pExp ρ) +
          μs * Ps ^ (2 - pExp ρ) + (Bs * Δs)⁻¹ + Ps ^ (-H'))
        positivity
      calc Js * Ss.augYNormWithDeriv C.M intOut kDeriv_int
          ≤ interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs := hct
        _ ≤ interiorTheta ν ρ M₀ Nθ H' ys * (4 * sp.frakC as) * Δs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htp_le_4sp hθ_nn) hΔs_pos.le
        _ = (4 * interiorTheta ν ρ M₀ Nθ H' ys) * (sp.frakC as * Δs) := by ring
        _ ≤ ((1 / 4) * Ps ^ (-ξ₀)) * (sp.frakC as * Δs) :=
            mul_le_mul_of_nonneg_right h4θ (mul_nonneg (by linarith only [hfrakC_s_ge.1]) hΔs_pos.le)
        _ = (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by ring
    -- (A3) Pair atom `‖((εs * y.k s : ℝ) : ℂ)‖ ≤ (1/4) P_s^{-ξ₀} sp.frakC Δ_s`
    have hY_eps : ‖((εs * y.k s : ℝ) : ℂ)‖ ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hA2 : ys.A ≤ 2 := hsp_s.2.2.1
      have hε_nn : 0 ≤ εs := add_nonneg hes_nn (mul_nonneg (Real.exp_pos _).le hμs0.le)
      have hε_le : |εs| ≤ 2 * (ce_hi + 1024) * (1 + as) ^ 3 * βs ^ (-pExp ρ) := by
        rw [abs_of_nonneg hε_nn]
        have ha13 : as ≤ (1 + as) ^ 3 := by
          have hsq : 1 ≤ (1 + as) ^ 2 := by nlinarith only [has0]
          nlinarith only [hsq, has0]
        have ha33 : as ^ 3 ≤ (1 + as) ^ 3 := pow_le_pow_left₀ has0.le (by linarith only [has0]) 3
        have h1 : es ≤ ce_hi * (1 + as) ^ 3 * βs ^ (-pExp ρ) :=
          hes_ub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha13 hce_hi.le) (Real.rpow_nonneg hβs_pos.le _))
        have h2 : μs ≤ 1024 * (1 + as) ^ 3 * βs ^ (-pExp ρ) :=
          hμs_P.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha33 (by norm_num)) (Real.rpow_nonneg hβs_pos.le _))
        change es + ys.A * μs ≤ _; nlinarith only [hA2, h1, h2, hes_nn, hμs0]
      have hε_P : |εs| ≤ (1 / 4) * Ps ^ (-ξ₀) := by
        have hβp := hβs_2ξ (show 2 * ξ₀ ≤ pExp ρ by dsimp only [ξ₀]; linarith only [h2η_half, hp1])
        calc |εs| ≤ 2 * (ce_hi + 1024) * (1 + as) ^ 3 * (2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀)) :=
              hε_le.trans (mul_le_mul_of_nonneg_left hβp (by positivity))
          _ = (4 * (ce_hi + 1024) * (1 + as) ^ 4 * βs ^ (-ξ₀)) * Ps ^ (-ξ₀) := by ring
          _ ≤ (1 / 4) * Ps ^ (-ξ₀) := mul_le_mul_of_nonneg_right hsmY3 (Real.rpow_nonneg hPs0.le _)
      have hk_le : |y.k s| ≤ sp.frakC as * Δs := hST_s.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hfrakC_s_ge.2 hΔs_pos.le)
      exact (mul_le_mul hε_P hk_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    -- (A4) Initial `Js * Ss.augYNorm C.M init ≤ (2 * N_init * Nfc * sp.Pf.recip + (1/4) P_s^{-ξ₀}) Δ_s`
    have hNeg_s' : Ss.augYNorm C.M outρ + ‖outρ.1‖ ≤ N_neg.eval a₀ * P₀ ^ (-C.H0) * Real.exp (-(c_neg * a₀ * t)) := hNeg_s
    have hY_init : Js * Ss.augYNorm C.M init ≤
        2 * N_init.eval as * Nfc.eval as * sp.Pf.recip as * Δs + (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
      have ho1 := (hInit_s.1 .frame1 (by simp [frameModes])).1
      have ho2 := (hInit_s.1 .frame2 (by simp [frameModes])).1
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), abs_one, mul_one] at ho1
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), abs_one, mul_one] at ho2
      exact ambient_initial_Y
        ha₀0 hP₀1 hP₀0 hPs0 hβ01 hβ₀_pos hΔ₀_pos hΔs_pos hJs_pos (hH1 s₀ hs₀_mem).2.2.1 he0_le1
        hcM0 hce_hi hC0 (inv_pos.mpr (sp.Pf.eval_pos has0.le)) hPf0_le1 (inv_nonneg.mpr (sp.Pf.eval_nonneg ha₀0.le))
        sp.heps1 sp.heps2 hfrakC_s_ge.1
        (N_init.eval_nonneg ha₀0.le) (N_init.eval_nonneg has0.le) (N_init.eval_mono ha₀0.le ha0_s)
        (N_neg.eval_nonneg ha₀0.le) (Nfc.eval_nonneg ha₀0.le) (Nfc.eval_nonneg has0.le) (Nfc.eval_mono ha₀0.le ha0_s)
        (Npin.eval_nonneg ha₀0.le) (Np₀.eval_nonneg ha₀0.le) (augYNorm_nonneg Ss C'.M outp)
        hξ₀_pos (by dsimp only [ξ₀]; linarith only [h2η_ω0]) hω0_le2 (by dsimp only [ξ₀]; linarith only [h2η_half]) hp1
        hP0_2ξ hβ0_2ξ hP0_m7_Δ0 hP0_m8_Δ0 hP0_mH0_8 hexp_ci hexp_cn hexp_Ps_c he0_ub he0_P0
        habs_Δ habs_s.2.2 hinit_Y_tri
        (hϖ_all β₀ hβ₀_min hβ₀_ϖ .frame1 (by simp [frameModes]))
        (hϖ_all β₀ hβ₀_min hβ₀_ϖ .frame2 (by simp [frameModes]))
        ho1 ho2 hInit_s.2.1.1 hInit_s.2.2.1.1 (by linarith only [hNeg_s', norm_nonneg outρ.1])
        hα1_bd hα2_bd hαf_bd hκ₀_bd hsmY4a hsmY4b hsmY4c hsmY4d
    -- Combine (A0)–(A4) into `(uc8:closeY)`!
    have hCloseY : y0FnNorm as Ps C.M (profEvalE ν βs) Wu Wv + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤
        (Nf.eval as * sp.Pf.recip as + ϑo βs * sp.frakC as) * Δs := by
      have hNf_eq : Nf.eval as = N_ode.eval as + 2 * N_init.eval as * Nfc.eval as := by
        dsimp only [Nf]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
      rw [hy0_LHS, hNf_eq]
      dsimp only [ϑo]
      have hy_u12 : R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u1.1, u1.2, d1) +
          R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u2.1, u2.2, d2) ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := hY_u12
      have hy_uf : R10.y0C2Norm Ds.ha Ds.prof Ps C.M (uf.1, uf.2, df) ≤ N_ode.eval as * sp.Pf.recip as * Δs := hY_uf
      calc R10.y0C2Norm Ds.ha Ds.prof Ps C.M (WX, (y.k s : ℂ), (Ps : ℂ) * Ss.ellCLM WX)
          ≤ R10.y0C2Norm Ds.ha Ds.prof Ps C.M ((((Js : ℝ) : ℂ) • init).1, (((Js : ℝ) : ℂ) • init).2, (Ps : ℂ) * Ss.ellCLM (((Js : ℝ) : ℂ) • init).1) +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M ((((Js : ℝ) : ℂ) • intOut).1, (((Js : ℝ) : ℂ) • intOut).2, ((Js : ℝ) : ℂ) * kDeriv_int) +
            ‖((εs * y.k s : ℝ) : ℂ)‖ +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u1.1, u1.2, d1) +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u2.1, u2.2, d2) +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M (uf.1, uf.2, df) := hY_6
        _ ≤ (Js * Ss.augYNorm C.M init) + (Js * Ss.augYNormWithDeriv C.M intOut kDeriv_int) +
            ‖((εs * y.k s : ℝ) : ℂ)‖ +
            (R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u1.1, u1.2, d1) + R10.y0C2Norm Ds.ha Ds.prof Ps C.M (u2.1, u2.2, d2)) +
            R10.y0C2Norm Ds.ha Ds.prof Ps C.M (uf.1, uf.2, df) := by
              rw [hJint_Y]; linarith only [hJinit_Y]
        _ ≤ (2 * N_init.eval as * Nfc.eval as * sp.Pf.recip as * Δs + (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs) +
            ((1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs) +
            ((1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs) +
            ((1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs) +
            (N_ode.eval as * sp.Pf.recip as * Δs) :=
              add_le_add (add_le_add (add_le_add (add_le_add hY_init hY_int) hY_eps) hy_u12) hy_uf
        _ = ((N_ode.eval as + 2 * N_init.eval as * Nfc.eval as) * sp.Pf.recip as + Ps ^ (-ξ₀) * sp.frakC as) * Δs := by ring
    -- =========================================================================
    -- PART B: `(check:strictfield)` on `s ∈ Ioo s₀ s₁` (`Ntube = 1`)
    -- =========================================================================
    have hx2_sum : x2Norm as Wu Wv + x2Norm as Ru Rv ≤ 4 * ‖WX‖ + 2 * |y.k s| * ‖refColAt ν βs as‖ := by
      have hW_x2 : x2Norm as Wu Wv ≤ 2 * ‖WX‖ := x2Norm_le_two_mul_norm_pair hWu_m hWv_m
      have hR_x2 : x2Norm as Ru Rv ≤ 2 * ‖(R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ)))‖ :=
        x2Norm_le_two_mul_norm_pair hRu_m hRv_m
      have hR_eq : (R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ))) =
          WX + ((y.k s : ℝ) : ℂ) • refColAt ν βs as := by
        ext1
        · change R10.toLpOU as (fun x => (Ru x : ℂ)) = R10.toLpOU as (fun x => (Wu x : ℂ)) + ((y.k s : ℝ) : ℂ) • R10.toLpOU as (fun x => (refFaU ν βs x : ℂ))
          rw [R10.toLpOU_eq_of_memLp hRu_m, R10.toLpOU_eq_of_memLp hWu_m, R10.toLpOU_eq_of_memLp hFaU_m,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_add]; congr 1; funext x; have h : Wu x = Ru x - y.k s * refFaU ν βs x := rfl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast [show Ru x = Wu x + y.k s * refFaU ν βs x by linarith only [h]]; ring
        · change R10.toLpOU as (fun x => (Rv x : ℂ)) = R10.toLpOU as (fun x => (Wv x : ℂ)) + ((y.k s : ℝ) : ℂ) • R10.toLpOU as (fun x => (refFaV ν βs x : ℂ))
          rw [R10.toLpOU_eq_of_memLp hRv_m, R10.toLpOU_eq_of_memLp hWv_m, R10.toLpOU_eq_of_memLp hFaV_m,
            ← MemLp.toLp_const_smul, ← MemLp.toLp_add]; congr 1; funext x; have h : Wv x = Rv x - y.k s * refFaV ν βs x := rfl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast [show Rv x = Wv x + y.k s * refFaV ν βs x by linarith only [h]]; ring
      have hR_n : ‖(R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ)))‖ ≤
          ‖WX‖ + |y.k s| * ‖refColAt ν βs as‖ := by
        rw [hR_eq]
        exact (norm_add_le _ _).trans (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])
      linarith only [hW_x2, hR_x2, hR_n]
    have hWX_tri : ‖WX‖ ≤ Js * ‖init.1‖ + Js * ‖intOut.1‖ + ‖u1.1‖ + ‖u2.1‖ + ‖uf.1‖ := by
      have hW1 : WX = (((Js : ℝ) : ℂ) • init).1 + (((Js : ℝ) : ℂ) • intOut).1 + (u1.1 + u2.1 + uf.1) :=
        congrArg Prod.fst hsplit_W
      rw [hW1]
      have t1 := norm_add_le ((((Js : ℝ) : ℂ) • init).1 + (((Js : ℝ) : ℂ) • intOut).1) (u1.1 + u2.1 + uf.1)
      have t2 := norm_add_le (((Js : ℝ) : ℂ) • init).1 (((Js : ℝ) : ℂ) • intOut).1
      have t3 := norm_add_le (u1.1 + u2.1) uf.1
      have t4 := norm_add_le u1.1 u2.1
      simp only [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs_pos] at t1 t2 ⊢
      linarith only [t1, t2, t3, t4]
    -- (B1) `2 * |k| * ‖Fa‖ + 4 * (‖u1.1‖ + ‖u2.1‖ + ‖uf.1‖) ≤ (1/4) P_s^{-ξ₀} calS`
    have hsqP_Δ : √Ps * Δs ≤ cM0⁻¹ * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS := by
      have h1 : √Ps * Δs = (√Ps * Δs)⁻¹ * (Ps * Δs ^ 2) := by
        rw [mul_inv, ← mul_assoc, mul_comm (√Ps)⁻¹ Δs⁻¹]; field_simp [hsqPs0.ne', hΔs_pos.ne']
        exact Real.sq_sqrt hPs0.le
      have h2 : (√Ps * Δs)⁻¹ ≤ cM0⁻¹ * Ps ^ (pExp ρ - 3 / 2) := by
        have hlo : cM0 * Ps ^ (3 / 2 - pExp ρ) ≤ √Ps * Δs := by
          have hp : Ps ^ (1 / 2 : ℝ) * Ps ^ (1 - pExp ρ) = Ps ^ (3 / 2 - pExp ρ) := by
            rw [← Real.rpow_add hPs0]; congr 1; ring
          calc cM0 * Ps ^ (3 / 2 - pExp ρ) = √Ps * (cM0 * Ps ^ (1 - pExp ρ)) := by rw [Real.sqrt_eq_rpow, ← hp]; ring
            _ ≤ √Ps * Δs := mul_le_mul_of_nonneg_left hΔs_lo.2 hsqPs0.le
        calc (√Ps * Δs)⁻¹ ≤ (cM0 * Ps ^ (3 / 2 - pExp ρ))⁻¹ := inv_anti₀ (by positivity) hlo
          _ = cM0⁻¹ * (Ps ^ (3 / 2 - pExp ρ))⁻¹ := mul_inv _ _
          _ = cM0⁻¹ * Ps ^ (pExp ρ - 3 / 2) := by rw [← Real.rpow_neg hPs0.le]; congr 2; ring
      have h3 : Ps ^ (pExp ρ - 3 / 2) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
        rw [show pExp ρ - 3 / 2 = -(3 / 2 - pExp ρ) by ring]
        exact hPs_2ξ (by dsimp only [ξ₀]; linarith only [h2η_32, hη_pos])
      have hPΔ2 : Ps * Δs ^ 2 ≤ calS := by dsimp only [calS, ambientS]; linarith only [hΔs_pos]
      rw [h1]
      exact mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hcM0.le))) hPΔ2 (by positivity) (by positivity)
    have hX_B1 : 2 * |y.k s| * ‖refColAt ν βs as‖ + 4 * (‖u1.1‖ + ‖u2.1‖ + ‖uf.1‖) ≤ (1 / 4) * Ps ^ (-ξ₀) * calS := by
      have hkFa : 2 * |y.k s| * ‖refColAt ν βs as‖ ≤ 2 * sp.K.eval as * NFa.eval as * (√Ps * Δs) := by
        have hk_s : |y.k s| ≤ sp.K.eval as * Δs := hST_s.2.2.2.2.2.1
        have h1 := mul_le_mul hk_s hFa_s.2.1 (norm_nonneg _) (mul_nonneg (sp.K.eval_nonneg has0.le) hΔs_pos.le)
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring)))
      have hPhi_fr : ∀ j ∈ frameModes, ‖(Ss.PhiAug j).1‖ ≤ (Npin.eval as + NFa.eval as) * √Ps := fun j hj => by
        have hj_u : j ∈ unstableModes := by
          simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢; rcases hj with rfl | rfl <;> simp
        have hpin := hpin_all βs hβs hβs_pin hprofC'_s.1 j hj (hprofC'_s.2.2 j hj_u)
        have hcj : Ss.pinCoeff j = 1 := pinCoeff_frame_eq_one Ss hj
        have hphi_n : ‖(Ss.phi j : H2Space as)‖ ≤ Npin.eval as * √Ps := by
          have htoLp := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi j).2) (Ss.hphi_real j)).symm
          have h1 : ‖(Ss.phi j : H2Space as)‖ ≤ x2Norm as (Ss.phiU j) (Ss.phiV j) := by
            rw [← htoLp]; exact norm_pair_toLpOU_le_x2Norm (phi_memLp_of_five Ss j).1 (phi_memLp_of_five Ss j).2
          have h2 := hpin.2.2.2.2.1; rw [hcj, abs_one, mul_one] at h2; exact h1.trans h2
        have hkj : |Ss.kMode j| ≤ 1 := by
          unfold FiveModeData.kMode; rw [hcj, mul_one, abs_div, abs_of_pos hPs0]
          have hlam : 0 < Ss.eig j := Ss.heig_pos j hj_u
          rw [abs_of_pos (add_pos hlam hPs0), div_le_one (add_pos hlam hPs0)]; linarith only [hlam]
        change ‖(Ss.phi j : H2Space as) - ((Ss.kMode j : ℝ) : ℂ) • refColAt ν βs as‖ ≤ _
        have htri := norm_sub_le (Ss.phi j : H2Space as) (((Ss.kMode j : ℝ) : ℂ) • refColAt ν βs as)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at htri
        have h2 := (mul_le_mul hkj hFa_s.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith only [htri, hphi_n, h2]
      have hu1_n : ‖u1.1‖ ≤ sp.eps1 * (Npin.eval as + NFa.eval as) * (√Ps * Δs) := by
        dsimp only [u1]; rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, pinCoeff_frame_eq_one Ss (by simp [frameModes]), div_one]
        have hΔb : Δbs ≤ Δs := mul_le_of_le_one_right hΔs_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hω0_pos]))
        have h1 : |ys.frameA PF ρ χ F T hβs .frame1| ≤ sp.eps1 * Δs :=
          hST_s.2.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hΔb sp.heps1.le)
        exact (mul_le_mul h1 (hPhi_fr .frame1 (by simp [frameModes])) (norm_nonneg _) (mul_nonneg sp.heps1.le hΔs_pos.le)).trans_eq (by ring)
      have hu2_n : ‖u2.1‖ ≤ sp.eps2 * (Npin.eval as + NFa.eval as) * (√Ps * Δs) := by
        dsimp only [u2]; rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, pinCoeff_frame_eq_one Ss (by simp [frameModes]), div_one]
        have hΔb : Δbs ≤ Δs := mul_le_of_le_one_right hΔs_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hω0_pos]))
        have h1 : |ys.frameA PF ρ χ F T hβs .frame2| ≤ sp.eps2 * Δs :=
          hST_s.2.2.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hΔb sp.heps2.le)
        exact (mul_le_mul h1 (hPhi_fr .frame2 (by simp [frameModes])) (norm_nonneg _) (mul_nonneg sp.heps2.le hΔs_pos.le)).trans_eq (by ring)
      have huf_n : ‖uf.1‖ ≤ (1 + Nfc.eval as * NFa.eval as) * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS := by
        dsimp only [uf]; rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hPhi_f : ‖(Ss.PhiAug .fast).1‖ ≤ 1 + Nfc.eval as * NFa.eval as := by
          change ‖(Ss.phi .fast : H2Space as) - ((Ss.kMode .fast : ℝ) : ℂ) • refColAt ν βs as‖ ≤ _
          have htri := norm_sub_le (Ss.phi .fast : H2Space as) (((Ss.kMode .fast : ℝ) : ℂ) • refColAt ν βs as)
          rw [Ss.hnorm_fast, norm_smul, Complex.norm_real, Real.norm_eq_abs] at htri
          have hsq : √Ps ≤ Ps := by have := Real.sqrt_le_sqrt (show Ps ≤ Ps ^ 2 by nlinarith only [hPs8]); rwa [Real.sqrt_sq hPs0.le] at this
          have h2 : |Ss.kMode .fast| * ‖refColAt ν βs as‖ ≤ Nfc.eval as * NFa.eval as := by
            calc |Ss.kMode .fast| * ‖refColAt ν βs as‖ ≤ (Nfc.eval as / Ps) * (NFa.eval as * Ps) :=
                  mul_le_mul hfc_s.2.2.2.2.2.2 (hFa_s.2.1.trans (mul_le_mul_of_nonneg_left hsq (NFa.eval_nonneg has0.le)))
                    (norm_nonneg _) (div_nonneg (Nfc.eval_nonneg has0.le) hPs0.le)
              _ = Nfc.eval as * NFa.eval as := by field_simp [hPs0.ne']
          linarith only [htri, h2]
        have hzf : |ys.fastZf PF ρ χ F T hβs| ≤ (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS := by
          have hΔS : Δs ≤ calS := by dsimp only [calS, ambientS]; linarith only [mul_nonneg hPs0.le (sq_nonneg Δs)]
          have hPinv : Ps⁻¹ ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
            rw [← Real.rpow_neg_one]; exact hPs_2ξ (by dsimp only [ξ₀]; linarith only [h2η_half])
          calc |ys.fastZf PF ρ χ F T hβs| ≤ sp.Pf.recip as * Δs / Ps := hST_s.2.2.2.2.2.2.2.2.2.2.2.2.1
            _ ≤ 1 * Δs / Ps := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPfs_le1 hΔs_pos.le) hPs0.le
            _ = Ps⁻¹ * Δs := by ring
            _ ≤ (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS := mul_le_mul hPinv hΔS hΔs_pos.le (by positivity)
        exact (mul_le_mul hzf hPhi_f (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hcomb1 : 2 * |y.k s| * ‖refColAt ν βs as‖ + 4 * (‖u1.1‖ + ‖u2.1‖ + ‖uf.1‖) ≤
          ((2 * sp.K.eval as * NFa.eval as * cM0⁻¹ + 4 * (sp.eps1 + sp.eps2) * (Npin.eval as + NFa.eval as) * cM0⁻¹ +
            4 * (1 + Nfc.eval as * NFa.eval as)) * βs ^ (-ξ₀)) * (Ps ^ (-ξ₀) * calS) := by
        have h12 := mul_le_mul_of_nonneg_left hsqP_Δ
          (show 0 ≤ 2 * sp.K.eval as * NFa.eval as + 4 * (sp.eps1 + sp.eps2) * (Npin.eval as + NFa.eval as) by
            have := sp.K.eval_nonneg has0.le; have := NFa.eval_nonneg has0.le; have := Npin.eval_nonneg has0.le; have := sp.heps1; have := sp.heps2; positivity)
        linarith only [hkFa, hu1_n, hu2_n, huf_n, h12]
      exact hcomb1.trans ((mul_le_mul_of_nonneg_right hsmX1 (by positivity)).trans_eq (by ring))
    -- (B2) `4 * Js * ‖intOut.1‖ ≤ (1/4) P_s^{-ξ₀} calS` from `Need.trajsourcev6_sharpX`
    have hX_B2 : 4 * (Js * ‖intOut.1‖) ≤ (1 / 4) * Ps ^ (-ξ₀) * calS := by
      have ht1 : Ps ^ (-(1 / 2 : ℝ)) ≤ 1 * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
        rw [one_mul]; exact hPs_2ξ (by dsimp only [ξ₀]; linarith only [h2η_half])
      have ht2 : Ps ^ (pExp ρ - 2) ≤ 1 * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
        rw [one_mul, show pExp ρ - 2 = -(2 - pExp ρ) by ring]
        exact hPs_2ξ (by dsimp only [ξ₀]; linarith only [h2η_32, hη_pos])
      have ht3 : (es + μs) * √Ps ≤ 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as)) * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
        have heμ : es + μs ≤ (ce_hi + 1024) * (1 + as) ^ 3 * βs ^ (-pExp ρ) := by
          have ha13 : as ≤ (1 + as) ^ 3 := by
            have hsq : 1 ≤ (1 + as) ^ 2 := by nlinarith only [has0]
            nlinarith only [hsq, has0]
          have ha33 : as ^ 3 ≤ (1 + as) ^ 3 := pow_le_pow_left₀ has0.le (by linarith only [has0]) 3
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha13 hce_hi.le) (Real.rpow_nonneg hβs_pos.le (-pExp ρ))
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha33 (by norm_num : (0 : ℝ) ≤ 1024)) (Real.rpow_nonneg hβs_pos.le (-pExp ρ))
          linarith only [hes_ub, hμs_P.2, h1, h2]
        have hsq : √Ps ≤ 2 * (1 + as) * βs ^ (1 / 2 : ℝ) := by
          have h1 : Ps ≤ (2 * (1 + as) * βs ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (βs ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hβs_pos.le]
            norm_num
            have h2a : 2 * as ≤ 4 * (1 + as) ^ 2 := by nlinarith only [has0]
            have hm := mul_le_mul_of_nonneg_right h2a hβs_pos.le
            linarith only [hPs_ub, hm]
          exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
        have hp : βs ^ (-pExp ρ) * βs ^ (1 / 2 : ℝ) ≤ 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
          rw [← Real.rpow_add hβs_pos, show -pExp ρ + 1 / 2 = -(pExp ρ - 1 / 2) by ring]
          exact hβs_2ξ (by dsimp only [ξ₀]; linarith only [hp1, h2η_half])
        calc (es + μs) * √Ps ≤ ((ce_hi + 1024) * (1 + as) ^ 3 * βs ^ (-pExp ρ)) * (2 * (1 + as) * βs ^ (1 / 2 : ℝ)) :=
              mul_le_mul heμ hsq hsqPs0.le (by positivity)
          _ = 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (βs ^ (-pExp ρ) * βs ^ (1 / 2 : ℝ)) := by ring
          _ ≤ 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀)) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = _ := by ring
      have ht4 : μs ≤ 1024 * (1 + as) ^ 3 * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
        have h1 : Ps ^ (-ν⁻¹) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := hPs_2ξ (by dsimp only [ξ₀]; linarith only [hνinv_gt1, h2η_half])
        exact hμs_P.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has0.le (by linarith only [has0]) 3) (by norm_num)) h1 (Real.rpow_nonneg hPs0.le _) (by positivity))
      have ht5 : Ps ^ (-H') / calS ≤ cM0 ^ (-2 : ℝ) * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
        have h1 : Ps ^ (-H') ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := hPs_2ξ (by dsimp only [ξ₀]; linarith only [hH', h2η_half])
        have h2 : (calS)⁻¹ ≤ cM0 ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hcM0.le, Real.rpow_natCast]
          exact inv_anti₀ (sq_pos_of_pos hcM0) hcalS_lo
        rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul h2 h1 (Real.rpow_nonneg hPs0.le _) (Real.rpow_nonneg hcM0.le _)
      have hbr : Ps ^ (-(1 / 2 : ℝ)) + Ps ^ (pExp ρ - 2) + (es + μs) * √Ps + μs + Ps ^ (-H') / calS ≤
          (1 + 1 + 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as)) + 1024 * (1 + as) ^ 3 + cM0 ^ (-2 : ℝ)) *
            (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by linarith only [ht1, ht2, ht3, ht4, ht5]
      calc 4 * (Js * ‖intOut.1‖)
          ≤ 4 * (Nsharp.eval as * (Ps ^ (-(1 / 2 : ℝ)) + Ps ^ (pExp ρ - 2) + (es + μs) * √Ps + μs + Ps ^ (-H') / calS) *
              sp.frakC as * calS) := mul_le_mul_of_nonneg_left hsharp_intOut (by norm_num)
        _ ≤ (4 * Nsharp.eval as * (1 + 1 + 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as)) +
              1024 * (1 + as) ^ 3 + cM0 ^ (-2 : ℝ)) * sp.frakC as * βs ^ (-ξ₀)) * (Ps ^ (-ξ₀) * calS) := by
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nsharp.eval_nonneg has0.le)))
              (by linarith only [hfrakC_s_ge.1])) hcalS_pos.le
            linarith only [hm]
        _ ≤ (1 / 4) * (Ps ^ (-ξ₀) * calS) := mul_le_mul_of_nonneg_right hsmX2 (by positivity)
        _ = (1 / 4) * Ps ^ (-ξ₀) * calS := by ring
    -- (B3) `4 * Js * ‖init.1‖ ≤ (1/2) P_s^{-ξ₀} calS`
    have hX_B3 : 4 * (Js * ‖init.1‖) ≤ (1 / 2) * Ps ^ (-ξ₀) * calS := by
      have ho1 := (hInit_s.1 .frame1 (by simp [frameModes])).2
      have ho2 := (hInit_s.1 .frame2 (by simp [frameModes])).2
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), abs_one, mul_one] at ho1
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), abs_one, mul_one] at ho2
      exact ambient_initial_X
        ha₀0 hP₀8 hP₀1 hP₀0 hβ₀_pos hΔ₀_pos hS0_pos hJs_pos (hH1 s₀ hs₀_mem).2.2.1
        hcM0 hce_hi hC0 hPf0_le1 sp.heps1 sp.heps2
        (N_init.eval_nonneg ha₀0.le) (N_neg.eval_nonneg ha₀0.le) (Nfc.eval_nonneg ha₀0.le)
        (Npin.eval_nonneg ha₀0.le) (Np₀.eval_nonneg ha₀0.le)
        hω0_pos (by dsimp only [ξ₀]; linarith only [h2η_ω0]) hω0_le2 (by dsimp only [ξ₀]; linarith only [h2η_half])
        hS0_lo (by dsimp only [S₀_sc, ambientS]; linarith only [mul_nonneg hP₀0.le (sq_nonneg Δ₀)]) (by dsimp only [S₀_sc, ambientS]; linarith only [hΔ₀_pos])
        hP0_2ξ hP0_mH0_8 hexp_ci hexp_cn hexp_Ps_c he0_P0 he0_div_Δ0 habs_S hinit_X_tri
        (hϖ_all β₀ hβ₀_min hβ₀_ϖ .frame1 (by simp [frameModes]))
        (hϖ_all β₀ hβ₀_min hβ₀_ϖ .frame2 (by simp [frameModes]))
        ho1 ho2 hInit_s.2.1.2 hInit_s.2.2.1.2 (by linarith only [hNeg_s', augYNorm_nonneg Ss C.M outρ])
        hα1_bd hα2_bd hαf_bd hκ₀_bd hsmX3a hsmX3b hsmX3c hsmX3d
    have hStrict : x2Norm as Wu Wv + x2Norm as Ru Rv ≤ Ntube.eval as * Ps ^ (-ξ₀) * calS := by
      dsimp only [Ntube]; rw [PosPoly.eval_const]
      linarith only [hx2_sum, hWX_tri, hX_B1, hX_B2, hX_B3]
    exact ⟨hCloseY, hStrict⟩
  -- =========================================================================
  -- PART C: Density transfer from `Ioo s₀ s₁` to `Icc s₀ s₁` & `(uc8:closeX)`
  -- =========================================================================
  have hcont_β : ContinuousOn y.β (Icc s₀ s₁) := fun s hs => (hCtx.deriv_β s hs).continuousWithinAt
  have hcont_a : ContinuousOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) := fun s hs => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ :=
      hsc_all (y.β s) (hβ_pack (y.β s) (hβ_ge_star s hs)).2.1.2.2.1
    exact ha'.continuousAt.comp_continuousWithinAt (hcont_β s hs)
  have hcont_P : ContinuousOn (fun s => refP ν (y.β s)) (Icc s₀ s₁) := fun s hs => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨P', hP', _, _⟩⟩ :=
      hsc_all (y.β s) (hβ_pack (y.β s) (hβ_ge_star s hs)).2.1.2.2.1
    exact hP'.continuousAt.comp_continuousWithinAt (hcont_β s hs)
  have hcont_poly : ∀ (p : PosPoly), ContinuousOn (fun s => p.eval (refA ν (y.β s))) (Icc s₀ s₁) := fun p => by
    unfold PosPoly.eval
    induction Finset.range (p.deg + 1) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | @insert k S hk ih =>
        simp only [Finset.sum_insert hk]
        exact (continuousOn_const.mul (hcont_a.pow k)).add ih
  have hcont_Δ : ContinuousOn (fun s => deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) (Icc s₀ s₁) := by
    unfold deltaScale
    exact (hcont_poly M₀).mul (hcont_β.rpow_const fun s hs => Or.inl (lt_trans zero_lt_one (hCtx.β_gt_one s hs)).ne')
  have hcont_S : ContinuousOn (fun s => ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))) (Icc s₀ s₁) := by
    unfold ambientS; exact hcont_Δ.add (hcont_P.mul (hcont_Δ.pow 2))
  have hcont_ϑ : ContinuousOn (fun s => ϑo (y.β s)) (Icc s₀ s₁) := by
    dsimp only [ϑo]
    exact hcont_P.rpow_const fun s hs => Or.inl (by
      have := (hsc_all (y.β s) (hβ_pack (y.β s) (hβ_ge_star s hs)).2.1.2.2.1).2.2.2.2.1; linarith only [this])
  have hcont_frakC : ContinuousOn (fun s => sp.frakC (refA ν (y.β s))) (Icc s₀ s₁) := by
    unfold SharpTubeParams.frakC
    exact (((((continuousOn_const.add (hcont_poly sp.CP)).add (hcont_poly sp.CG)).add (hcont_poly sp.K1)).add
      (hcont_poly sp.Xstar)).add (((((continuousOn_const.add (hcont_poly sp.CD)).add (hcont_poly sp.CZ)).add
      (hcont_poly sp.K)).add continuousOn_const).pow 2))
  have hcont_Pf_recip : ContinuousOn (fun s => sp.Pf.recip (refA ν (y.β s))) (Icc s₀ s₁) := by
    unfold PosPoly.recip
    exact (hcont_poly sp.Pf).inv₀ fun s hs => (sp.Pf.eval_pos (by
      have := (hsc_all (y.β s) (hβ_pack (y.β s) (hβ_ge_star s hs)).2.1.2.2.1).1; linarith only [this])).ne'
  have hcont_k : ContinuousOn y.k (Icc s₀ s₁) := fun s hs => (hH3.2.2.1 s hs (hβ_min_all s hs)).continuousWithinAt
  have hY_Icc := continuousOn_closure_Ioo_le hCtx.s₀_lt_s₁
    ((hcont_y0.add hcont_k.abs).add hcont_dk.abs)
    ((((hcont_poly Nf).mul hcont_Pf_recip).add (hcont_ϑ.mul hcont_frakC)).mul hcont_Δ)
    (fun s hs => by
      have hβs := hβ_min_all s (Ioo_subset_Icc_self hs)
      change (if hβ : βmin ≤ y.β s then
          y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
            ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
        else 0) + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤ _
      rw [dite_eq_left_of_eq_true (eq_true hβs)]
      exact (hIoo_all s hs hβs).1)
  have hX_Icc := continuousOn_closure_Ioo_le hCtx.s₀_lt_s₁
    (hcont_x2W.add hcont_x2R)
    (((hcont_poly Ntube).mul hcont_ϑ).mul hcont_S)
    (fun s hs => by
      have hβs := hβ_min_all s (Ioo_subset_Icc_self hs)
      change (if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
        else 0) + (if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ)
        else 0) ≤ _
      rw [dite_eq_left_of_eq_true (eq_true hβs), dite_eq_left_of_eq_true (eq_true hβs)]
      exact (hIoo_all s hs hβs).2)
  intro s hs hβs
  have hY_s : y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
        ((y.state s).filtWu PF ρ χ F T hβs) ((y.state s).filtWv PF ρ χ F T hβs) +
      |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤
      (Nf.eval ((y.state s).a ν) * sp.Pf.recip ((y.state s).a ν) + ϑo (y.β s) * sp.frakC ((y.state s).a ν)) *
        deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
    have h := hY_Icc s hs
    change (if hβ : βmin ≤ y.β s then
        y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
          ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
      else 0) + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤ _ at h
    rw [dite_eq_left_of_eq_true (eq_true hβs)] at h
    exact h
  have hX_s : x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβs) ((y.state s).filtWv PF ρ χ F T hβs) +
      x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβs) ((y.state s).remRv PF ρ χ F T hβs) ≤
      Ntube.eval ((y.state s).a ν) * ((y.state s).P ν) ^ (-ξ₀) *
        ambientS ((y.state s).P ν) (deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
    have h := hX_Icc s hs
    change (if hβ : βmin ≤ y.β s then
        x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
      else 0) + (if hβ : βmin ≤ y.β s then
        x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ)
      else 0) ≤ _ at h
    rw [dite_eq_left_of_eq_true (eq_true hβs), dite_eq_left_of_eq_true (eq_true hβs)] at h
    exact h
  have hsc := hsc_all (y.β s) (hβ_pack (y.β s) (hβ_ge_star s hs)).2.1.2.2.1
  have ha0 : 0 < refA ν (y.β s) := by linarith only [hsc.1]
  have hP1 : 1 ≤ refP ν (y.β s) := by linarith only [hsc.2.2.2.2.1]
  have hP0 : 0 < refP ν (y.β s) := by linarith only [hsc.2.2.2.2.1]
  have hβpos : 0 < y.β s := lt_trans zero_lt_one (hCtx.β_gt_one s hs)
  have hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hSpos : 0 < ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by
    unfold ambientS; positivity
  have hcloseX : x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβs) ((y.state s).filtWv PF ρ χ F T hβs) +
      x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβs) ((y.state s).remRv PF ρ χ F T hβs) ≤
      (NX.eval ((y.state s).a ν) * sp.frakC0 ((y.state s).a ν) + ϑo (y.β s) * sp.frakC ((y.state s).a ν)) *
        ambientS ((y.state s).P ν) (deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
    have hC0_ge1 : 1 ≤ sp.frakC0 (refA ν (y.β s)) := by
      unfold SharpTubeParams.frakC0
      have h1 := sp.CZ.eval_nonneg ha0.le; have h2 := sp.K.eval_nonneg ha0.le
      have h3 := sp.CD.eval_nonneg ha0.le; have h4 := sp.K1.eval_nonneg ha0.le
      nlinarith only [h1, h2, h3, h4]
    have hfrak_nn : 0 ≤ sp.frakC (refA ν (y.β s)) := by
      unfold SharpTubeParams.frakC
      have h1 := sp.CP.eval_nonneg ha0.le; have h2 := sp.CG.eval_nonneg ha0.le
      have h3 := sp.K1.eval_nonneg ha0.le; have h4 := sp.Xstar.eval_nonneg ha0.le
      positivity
    have hϑ_le1 : ϑo (y.β s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hξ₀_pos])
    have hϑ_nn : 0 ≤ ϑo (y.β s) := Real.rpow_nonneg hP0.le _
    have hle : Ntube.eval (refA ν (y.β s)) * ϑo (y.β s) ≤
        NX.eval (refA ν (y.β s)) * sp.frakC0 (refA ν (y.β s)) + ϑo (y.β s) * sp.frakC (refA ν (y.β s)) := by
      dsimp only [Ntube, NX]; simp only [PosPoly.eval_const, one_mul]
      have hmul := mul_nonneg hϑ_nn hfrak_nn; linarith only [hϑ_le1, hC0_ge1, hmul]
    exact hX_s.trans (mul_le_mul_of_nonneg_right hle hSpos.le)
  exact ⟨hY_s, hcloseX, hX_s⟩

end AmbientClosure

end ThermoBlowup.Dyn.VIIB

