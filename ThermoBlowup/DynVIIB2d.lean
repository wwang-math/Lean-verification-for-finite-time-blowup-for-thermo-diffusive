/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 2d): Central Barriers Prep & Unified Central Forcing Budget

Proves `pExp_le_two` .. `modeQ_continuousOn` and `central_forcing_terms_bound`
(decomposed into `MemLp`/split, `.weak` forcing assembly, and `.amp` forcing assembly
with flat pre-evaluated tail bounds).
-/
import ThermoBlowup.DynVIIB2c

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

section CentralBarriers

lemma pExp_le_two {ρ : ℕ} (hρ : 2 ≤ ρ) : pExp ρ ≤ 2 := by
  unfold pExp
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Explicit `PosPoly` whose evaluation equals `sp.frakC a`. -/
def frakCPoly (sp : SharpTubeParams) : PosPoly :=
  (((((PosPoly.const 1 one_pos).add sp.CP).add sp.CG).add sp.K1).add sp.Xstar).add
    (((((PosPoly.const 2 two_pos).add sp.CD).add sp.CZ).add sp.K).pow 2)

lemma frakCPoly_eval (sp : SharpTubeParams) (a : ℝ) :
    (frakCPoly sp).eval a = sp.frakC a := by
  simp only [frakCPoly, SharpTubeParams.frakC, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]
  ring

lemma one_le_frakC (sp : SharpTubeParams) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ sp.frakC a := by
  unfold SharpTubeParams.frakC
  have h1 := sp.CP.eval_nonneg ha
  have h2 := sp.CG.eval_nonneg ha
  have h3 := sp.K1.eval_nonneg ha
  have h4 := sp.Xstar.eval_nonneg ha
  have h5 : 0 ≤ (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2 := sq_nonneg _
  linarith

lemma CG_le_frakC (sp : SharpTubeParams) {a : ℝ} (ha : 0 ≤ a) : sp.CG.eval a ≤ sp.frakC a := by
  unfold SharpTubeParams.frakC
  have h1 := sp.CP.eval_nonneg ha
  have h3 := sp.K1.eval_nonneg ha
  have h4 := sp.Xstar.eval_nonneg ha
  have h5 : 0 ≤ (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2 := sq_nonneg _
  linarith

lemma Xstar_le_frakC (sp : SharpTubeParams) {a : ℝ} (ha : 0 ≤ a) : sp.Xstar.eval a ≤ sp.frakC a := by
  unfold SharpTubeParams.frakC
  have h1 := sp.CP.eval_nonneg ha
  have h2 := sp.CG.eval_nonneg ha
  have h3 := sp.K1.eval_nonneg ha
  have h5 : 0 ≤ (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2 := sq_nonneg _
  linarith

lemma recip_le_one_of_coeff0 {p : PosPoly} (hp : 1 ≤ p.coeff 0) {a : ℝ} (ha : 0 ≤ a) :
    p.recip a ≤ 1 := by
  unfold PosPoly.recip
  have h1 : 1 ≤ p.eval a := by
    have hge : p.coeff 0 ≤ p.eval a := by
      unfold PosPoly.eval
      have h0 : 0 ∈ Finset.range (p.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hle := Finset.single_le_sum (f := fun k => p.coeff k * a ^ k)
        (fun k _ => mul_nonneg (p.nonneg k) (pow_nonneg ha k)) h0
      simpa only [pow_zero, mul_one] using hle
    linarith
  exact inv_le_one_of_one_le₀ h1

lemma tendsto_rpow_neg_mul_frakC {ν α : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hα : 0 < α) (sp : SharpTubeParams) :
    Tendsto (fun β => β ^ (-α) * sp.frakC (refA ν β)) atTop (𝓝 0) := by
  refine (poly_rpow_neg_tendsto hν1 hν2 hα (frakCPoly sp)).congr fun β => ?_
  rw [frakCPoly_eval]; ring

/-- Every eigenfunction component `phiU i, phiV i` of `FiveModeData` is `MemLp 2 (ouMeasure a)`. -/
lemma phi_memLp_of_five {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure a) := by
  have hdom := (S.phi i).2
  have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
    rw [ouMeasure, ae_withDensity_iff (measurable_ouDensity a)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx _
    exact hx
  constructor
  · have hcu : Continuous (S.phiU i) := by
      unfold FiveModeData.phiU
      exact Complex.continuous_re.comp
        ((continuousOn_ouRep _ (mem_formDomain_of_ouDomain _ ⟨_, hdom.1⟩)).comp_continuous
          continuous_abs fun x => abs_nonneg x)
    have hae : (fun x => (S.phiU i x : ℂ)) =ᵐ[ouMeasure a] (fun x => (((S.phi i : H2Space a).1 x).re : ℂ)) := by
      filter_upwards [(ouRep_spec D.ha (mem_formDomain_of_ouDomain _ ⟨_, hdom.1⟩)).2.1, hae_pos] with x hx hx0
      unfold FiveModeData.phiU
      rw [abs_of_pos hx0, ← hx]
    have hnorm : ∀ᵐ x ∂(ouMeasure a), ‖(S.phiU i x : ℂ)‖ ≤ ‖(S.phi i : H2Space a).1 x‖ := by
      filter_upwards [hae] with x hx
      rw [hx, Complex.norm_real]
      exact Complex.abs_re_le_norm _
    exact (Lp.memLp (S.phi i : H2Space a).1).mono
      (Complex.continuous_ofReal.comp hcu).aestronglyMeasurable hnorm
  · have hcv : Continuous (S.phiV i) := by
      unfold FiveModeData.phiV
      exact Complex.continuous_re.comp
        ((continuousOn_ouRep _ (mem_formDomain_of_ouDomain _ ⟨_, hdom.2⟩)).comp_continuous
          continuous_abs fun x => abs_nonneg x)
    have hae : (fun x => (S.phiV i x : ℂ)) =ᵐ[ouMeasure a] (fun x => (((S.phi i : H2Space a).2 x).re : ℂ)) := by
      filter_upwards [(ouRep_spec D.ha (mem_formDomain_of_ouDomain _ ⟨_, hdom.2⟩)).2.1, hae_pos] with x hx hx0
      unfold FiveModeData.phiV
      rw [abs_of_pos hx0, ← hx]
    have hnorm : ∀ᵐ x ∂(ouMeasure a), ‖(S.phiV i x : ℂ)‖ ≤ ‖(S.phi i : H2Space a).2 x‖ := by
      filter_upwards [hae] with x hx
      rw [hx, Complex.norm_real]
      exact Complex.abs_re_le_norm _
    exact (Lp.memLp (S.phi i : H2Space a).2).mono
      (Complex.continuous_ofReal.comp hcv).aestronglyMeasurable hnorm

/-- Continuity & `MemLp` of `cutVu, cutVv, dilOp cutVu, dilOp cutVv` and the diffusion cutoff
commutator at any single time `s ∈ [s₀, s₁]` under `ChartCtx` and `ContDiff ℝ 1 F₀, T₀`. -/
lemma cut_fields_c1_memLp {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s s₁ : ℝ}
    (hν0 : 0 < ν) (hχ : IsPhysCutoff C.R χ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hF₀ : ContDiff ℝ 1 F₀) (hT₀ : ContDiff ℝ 1 T₀) (hs : s ∈ Icc s₀ s₁)
    (hSP : SteadyProfile (refA ν (y.β s)) (refMu ν (y.β s)) ν
      (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)))
    (ha0 : 0 < refA ν (y.β s)) :
    let ys := y.state s
    let a := ys.a ν
    let lam := ys.lam ρ
    let Zu := ys.rawZu ν ρ F
    let Zv := ys.rawZv ν ρ T
    let Vu := ys.cutVu ν ρ χ F
    let Vv := ys.cutVv ν ρ χ T
    ContDiff ℝ 1 Zu ∧ ContDiff ℝ 1 Zv ∧
    Measurable (dilOp Vu) ∧ Measurable (dilOp Vv) ∧
    MemLp (fun x => (Vu x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (Vv x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (dilOp Vu x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (dilOp Vv x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => ((-(ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * Zu x +
      2 * lam * deriv χ (lam * x) * deriv Zu x)) : ℝ) : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => ((-(lam ^ 2 * deriv (deriv χ) (lam * x) * Zv x +
      2 * lam * deriv χ (lam * x) * deriv Zv x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
  dsimp only
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set lam := ys.lam ρ
  have hβ_ys : ys.β = β := rfl
  have ha_ys : ys.a ν = a := rfl
  have hτ_ys : ys.τ = y.τ s := rfl
  have hlam0 : 0 < lam := Real.exp_pos _
  -- `F (y.τ s)` and `T (y.τ s)` are `ContDiff ℝ 1` (both at `τ = 0` and for `0 < τ < τmax`)
  have hF_c1 : ContDiff ℝ 1 (F (y.τ s)) := by
    have hτ := hCtx.τ_mem s hs
    rcases eq_or_lt_of_le hτ.1 with h0 | hpos
    · have heq : F (y.τ s) = F₀ := funext fun x => by rw [← h0]; exact hCtx.sol.initial_F x
      rwa [heq]
    · exact (hCtx.sol.contDiffSpace_F (y.τ s) ⟨hpos, hτ.2⟩).of_le (by norm_num)
  have hT_c1 : ContDiff ℝ 1 (T (y.τ s)) := by
    have hτ := hCtx.τ_mem s hs
    rcases eq_or_lt_of_le hτ.1 with h0 | hpos
    · have heq : T (y.τ s) = T₀ := funext fun x => by rw [← h0]; exact hCtx.sol.initial_T x
      rwa [heq]
    · exact (hCtx.sol.contDiffSpace_T (y.τ s) ⟨hpos, hτ.2⟩).of_le (by norm_num)
  have hf_c1 : ContDiff ℝ 1 (profF ν β) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (steady_even hSP hν0 x).1.differentiableAt, ?_⟩
    have heq : deriv (profF ν β) = profF' ν β := funext fun x => (steady_even hSP hν0 x).1.deriv
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.1.continuousAt
  have hw_c1 : ContDiff ℝ 1 (profW ν β) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (steady_even hSP hν0 x).2.2.1.differentiableAt, ?_⟩
    have heq : deriv (profW ν β) = profW' ν β := funext fun x => (steady_even hSP hν0 x).2.2.1.deriv
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.2.1.continuousAt
  have hZu_c1 : ContDiff ℝ 1 (ys.rawZu ν ρ F) := by
    unfold ChartState.rawZu; rw [hτ_ys, hβ_ys]
    exact (contDiff_const.mul (hF_c1.comp (contDiff_const.mul contDiff_id))).sub hf_c1
  have hZv_c1 : ContDiff ℝ 1 (ys.rawZv ν ρ T) := by
    unfold ChartState.rawZv; rw [hτ_ys, hβ_ys]
    exact ((contDiff_const.mul ((hT_c1.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).sub hw_c1).add contDiff_const
  have hχ_c1 : ContDiff ℝ 1 (fun x => χ (lam * x)) :=
    (hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)
  have hVu_c1 : ContDiff ℝ 1 (ys.cutVu ν ρ χ F) := hχ_c1.mul hZu_c1
  have hVv_c1 : ContDiff ℝ 1 (ys.cutVv ν ρ χ T) := hχ_c1.mul hZv_c1
  have hmem_bdd_supp : ∀ g : ℝ → ℝ, Continuous g → (∀ x, 2 * C.R / lam < x → g x = 0) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := by
    intro g hg hzero
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * C.R / lam)).exists_bound_of_continuousOn
      hg.continuousOn
    refine memLp_of_poly_bound (M := max M 0) (k := 0) ha0 (le_max_right _ _) hg.measurable fun x hx => ?_
    simp only [pow_zero, mul_one]
    rcases le_or_gt x (2 * C.R / lam) with hle | hgt
    · have := hM x ⟨hx, hle⟩; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
    · rw [hzero x hgt, abs_zero]; exact le_max_right _ _
  have hχ_zero : ∀ x, 2 * C.R / lam < x → χ (lam * x) = 0 := fun x hx => by
    apply hχ.2.2.2.2
    have hx0 : 0 < x := lt_trans (by positivity [C.hR_pos]) hx
    rw [abs_of_nonneg (mul_nonneg hlam0.le hx0.le)]
    have := (div_lt_iff₀ hlam0).mp hx
    linarith
  have hχ_ev_zero : ∀ x, 2 * C.R / lam < x → (fun z => χ (lam * z)) =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [eventually_gt_nhds hx] with z hz
    exact hχ_zero z hz
  have hχ'_zero : ∀ x, 2 * C.R / lam < x → deriv χ (lam * x) = 0 := fun x hx => by
    have h1 : deriv (fun z => χ (lam * z)) x = 0 := by rw [(hχ_ev_zero x hx).deriv_eq, deriv_const]
    have h2 : deriv (fun z => χ (lam * z)) x = lam * deriv χ (lam * x) := by
      have hc := ((hχ.1.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul lam)).deriv
      change deriv (fun z => χ (lam * z)) x = deriv χ (lam * x) * (lam * 1) at hc; linarith
    exact (mul_eq_zero.mp (by linarith : lam * deriv χ (lam * x) = 0)).resolve_left hlam0.ne'
  have hχ_c2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  have hχ1_c1 : ContDiff ℝ 1 (deriv χ) := ((contDiff_succ_iff_deriv (n := 1)).mp hχ_c2).2.2
  have hχ''_zero : ∀ x, 2 * C.R / lam < x → deriv (deriv χ) (lam * x) = 0 := fun x hx => by
    have hev : (fun z => deriv χ (lam * z)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds hx] with z hz; exact hχ'_zero z hz
    have h1 : deriv (fun z => deriv χ (lam * z)) x = 0 := by rw [hev.deriv_eq, deriv_const]
    have h2 : deriv (fun z => deriv χ (lam * z)) x = lam * deriv (deriv χ) (lam * x) := by
      have hc := ((hχ1_c1.differentiable one_ne_zero _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul lam)).deriv
      change deriv (fun z => deriv χ (lam * z)) x = deriv (deriv χ) (lam * x) * (lam * 1) at hc; linarith
    exact (mul_eq_zero.mp (by linarith : lam * deriv (deriv χ) (lam * x) = 0)).resolve_left hlam0.ne'
  have hdilVu_cont : Continuous (dilOp (ys.cutVu ν ρ χ F)) :=
    (continuous_id.mul (hVu_c1.continuous_deriv le_rfl)).neg
  have hdilVv_cont : Continuous (dilOp (ys.cutVv ν ρ χ T)) :=
    (continuous_id.mul (hVv_c1.continuous_deriv le_rfl)).neg
  have hχ'_cont : Continuous (fun x => deriv χ (lam * x)) :=
    (hχ.1.continuous_deriv (by simp)).comp (continuous_const.mul continuous_id)
  have hχ''_cont : Continuous (fun x => deriv (deriv χ) (lam * x)) :=
    (hχ1_c1.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)
  have hcommU_cont : Continuous (fun x => -(ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
      2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x))) := by
    have c1 := hZu_c1.continuous; have c2 := hZu_c1.continuous_deriv le_rfl
    fun_prop
  have hcommV_cont : Continuous (fun x => -(lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
      2 * lam * deriv χ (lam * x) * deriv (ys.rawZv ν ρ T) x)) := by
    have c1 := hZv_c1.continuous; have c2 := hZv_c1.continuous_deriv le_rfl
    fun_prop
  refine ⟨hZu_c1, hZv_c1, hdilVu_cont.measurable, hdilVv_cont.measurable, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmem_bdd_supp _ hVu_c1.continuous fun x hx => by unfold ChartState.cutVu; rw [hχ_zero x hx, zero_mul]
  · exact hmem_bdd_supp _ hVv_c1.continuous fun x hx => by unfold ChartState.cutVv; rw [hχ_zero x hx, zero_mul]
  · exact hmem_bdd_supp _ hdilVu_cont fun x hx => by
      have hev : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hχ_ev_zero x hx] with z hz; unfold ChartState.cutVu; rw [hz, zero_mul]
      unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
  · exact hmem_bdd_supp _ hdilVv_cont fun x hx => by
      have hev : ys.cutVv ν ρ χ T =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hχ_ev_zero x hx] with z hz; unfold ChartState.cutVv; rw [hz, zero_mul]
      unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
  · exact hmem_bdd_supp _ hcommU_cont fun x hx => by rw [hχ'_zero x hx, hχ''_zero x hx]; ring
  · exact hmem_bdd_supp _ hcommV_cont fun x hx => by rw [hχ'_zero x hx, hχ''_zero x hx]; ring

/-- Continuity of `t ↦ (y.state t).modeQ PF ρ χ F T ht i` on `Icc s₀ S` for `i ∈ centralModes`
(with threshold `β₁` independent of `y, F, T, s₀, S`). -/
lemma modeQ_continuousOn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff R χ)
    (hrows : Need.centralgraphv4_rows PF) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        (∀ t ∈ Icc s₀ S, β₁ ≤ y.β t) →
        ∀ i ∈ centralModes,
          ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0)
            (Icc s₀ S) := by
  have hν12 : 1 / 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  obtain ⟨Nrow, βrow, hβrow_min, _, _, hcont_rows, hprof_reg⟩ := hrows hν23 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  refine ⟨max βrow (max βst 2), le_trans hβrow_min (le_max_left _ _),
    fun {F₀ T₀ τmax F T y s₀ S} hCtx hβall i hi => ?_⟩
  have hβ_row_all : ∀ t ∈ Icc s₀ S, βrow ≤ y.β t := fun t ht =>
    le_trans (le_max_left _ _) (hβall t ht)
  have hβ_st_all : ∀ t ∈ Icc s₀ S, βst ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβall t ht)
  obtain ⟨_, hq_cont, _, _⟩ := hcont_rows s₀ S y.β hCtx.s₀_lt_s₁ hCtx.cont_β hβ_row_all
  -- Compact bounds on `y.β, y.K, y.h, y.τ`, `F`, `T`, and static profiles on `Icc s₀ S`
  have hne : (Icc s₀ S).Nonempty := nonempty_Icc.mpr hCtx.s₀_lt_s₁.le
  obtain ⟨t_βmin, ht_βmin, hβmin_is⟩ := isCompact_Icc.exists_isMinOn hne hCtx.cont_β
  obtain ⟨t_βmax, ht_βmax, hβmax_is⟩ := isCompact_Icc.exists_isMaxOn hne hCtx.cont_β
  obtain ⟨t_Kmin, ht_Kmin, hKmin_is⟩ := isCompact_Icc.exists_isMinOn hne hCtx.cont_K
  obtain ⟨t_τmax, ht_τmax, hτmax_is⟩ := isCompact_Icc.exists_isMaxOn hne hCtx.cont_τ
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hCtx.cont_h
  set β₁ := y.β t_βmin
  set β₂ := y.β t_βmax
  have hβ₁_row : βrow ≤ β₁ := hβ_row_all t_βmin ht_βmin
  have hβ₁₂ : β₁ ≤ β₂ := hβmax_is ht_βmin
  have hβ_sub : ∀ t ∈ Icc s₀ S, y.β t ∈ Icc β₁ β₂ := fun t ht => ⟨hβmin_is ht, hβmax_is ht⟩
  obtain ⟨hprof_cont, Mprof, hMprof0, hMprof⟩ := hprof_reg β₁ β₂ hβ₁_row hβ₁₂
  obtain ⟨Mb, hMb⟩ := hCtx.sol.bounded (y.τ t_τmax) (hCtx.τ_mem t_τmax ht_τmax)
  have hMb0 : 0 ≤ Mb := by
    have h0 := (hMb (y.τ t_τmax) ⟨(hCtx.τ_mem t_τmax ht_τmax).1, le_rfl⟩ 0).1
    exact le_trans (abs_nonneg _) h0
  have hKmin0 : 0 < y.K t_Kmin := hCtx.K_pos t_Kmin ht_Kmin
  have hβ₂0 : 0 < β₂ := lt_trans zero_lt_one (hCtx.β_gt_one t_βmax ht_βmax)
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  set u : ℝ → ℝ → ℝ := fun t => (y.state t).augUu ν ρ χ F
  set v : ℝ → ℝ → ℝ := fun t => (y.state t).augUv ν ρ χ T
  have hmeas : ∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t) := by
    intro t ht
    have hSP := hst (y.β t) (hβ_st_all t ht) ν ⟨hν12, hν1.le⟩
    have hF_m : Measurable (F (y.τ t)) :=
      (hCtx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hCtx.τ_mem t ht, mem_univ _⟩)).measurable
    have hT_m : Measurable (T (y.τ t)) :=
      (hCtx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hCtx.τ_mem t ht, mem_univ _⟩)).measurable
    have hf_m : Measurable (profF ν (y.β t)) :=
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt).measurable
    have hw_m : Measurable (profW ν (y.β t)) :=
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).measurable
    have hFaU_m : Measurable (refFaU ν (y.β t)) :=
      (measurable_id.mul (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.1.continuousAt).measurable).neg
    have hFaV_m : Measurable (refFaV ν (y.β t)) :=
      ((measurable_id.mul (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.2.1.continuousAt).measurable).neg).sub_const 2
    have hχ_m : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
    constructor
    · unfold u ChartState.augUu ChartState.cutVu ChartState.rawZu
      exact (hχ_m.mul (((hF_m.comp (measurable_const.mul measurable_id)).const_mul _).sub hf_m)).add (hFaU_m.const_mul _)
    · unfold v ChartState.augUv ChartState.cutVv ChartState.rawZv
      exact (hχ_m.mul (((((hT_m.comp (measurable_const.mul measurable_id)).sub_const _).const_mul _).sub hw_m).add_const _)).add (hFaV_m.const_mul _)
  have hcont_pt : ∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧ ContinuousOn (fun t => v t x) (Icc s₀ S) := by
    intro x hx
    have hc_q : ContinuousOn (fun t => (y.state t).q) (Icc s₀ S) :=
      hCtx.cont_β.div hCtx.cont_K fun t ht => (hCtx.K_pos t ht).ne'
    have hc_b : ContinuousOn (fun t => (y.state t).b) (Icc s₀ S) := by
      unfold ChartState.b
      exact ((Real.continuous_exp.comp_continuousOn (hCtx.cont_h.const_mul 2)).sub continuousOn_const).div_const 2
    have hc_lam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ S) := by
      unfold ChartState.lam chartB calW
      have hlogβ : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ S) :=
        hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
      have hloglog : ContinuousOn (fun t => Real.log (Real.log (y.β t))) (Icc s₀ S) :=
        hlogβ.log fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne'
      have hB : ContinuousOn (fun t => (y.β t / ((ρ : ℝ) * y.K t)) ^ pExp ρ) (Icc s₀ S) :=
        (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
          fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
      exact Real.continuous_exp.comp_continuousOn
        ((((((hlogβ.const_mul 2).add (hloglog.const_mul 2)).sub hB).div_const 2).add hCtx.cont_h))
    have hc_Wh : ContinuousOn (fun t => (y.state t).Wh) (Icc s₀ S) := by
      unfold ChartState.Wh calW
      have hlogβ : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ S) :=
        hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
      have hloglog : ContinuousOn (fun t => Real.log (Real.log (y.β t))) (Icc s₀ S) :=
        hlogβ.log fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne'
      exact ((hlogβ.const_mul 2).add (hloglog.const_mul 2)).add (hCtx.cont_h.const_mul 2)
    have hc_Θ : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ S) := by
      unfold ChartState.Theta
      exact (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
        fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
    have hc_χ : ContinuousOn (fun t => χ ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hχ.1.continuous.comp_continuousOn (hc_lam.mul continuousOn_const)
    have hc_F : ContinuousOn (fun t => F (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hCtx.sol.cont_F.comp (hCtx.cont_τ.prodMk (hc_lam.mul continuousOn_const))
        fun t ht => ⟨hCtx.τ_mem t ht, mem_univ _⟩
    have hc_T : ContinuousOn (fun t => T (y.τ t) ((y.state t).lam ρ * x)) (Icc s₀ S) :=
      hCtx.sol.cont_T.comp (hCtx.cont_τ.prodMk (hc_lam.mul continuousOn_const))
        fun t ht => ⟨hCtx.τ_mem t ht, mem_univ _⟩
    have hp := hprof_cont x hx
    have hc_f : ContinuousOn (fun t => profF ν (y.β t) x) (Icc s₀ S) := hp.1.comp hCtx.cont_β hβ_sub
    have hc_w : ContinuousOn (fun t => profW ν (y.β t) x) (Icc s₀ S) := hp.2.1.comp hCtx.cont_β hβ_sub
    have hc_FaU : ContinuousOn (fun t => refFaU ν (y.β t) x) (Icc s₀ S) := hp.2.2.1.comp hCtx.cont_β hβ_sub
    have hc_FaV : ContinuousOn (fun t => refFaV ν (y.β t) x) (Icc s₀ S) := hp.2.2.2.1.comp hCtx.cont_β hβ_sub
    constructor
    · unfold u ChartState.augUu ChartState.cutVu ChartState.rawZu
      exact (hc_χ.mul (((hc_q.mul continuousOn_const).mul hc_F).sub hc_f)).add (hc_b.mul hc_FaU)
    · unfold v ChartState.augUv ChartState.cutVv ChartState.rawZv
      exact (hc_χ.mul (((hc_q.mul (hc_T.sub hc_Θ)).sub hc_w).add hc_Wh)).add (hc_b.mul hc_FaV)
  have henv : ∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k := by
    have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMh s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩)
    set Mq : ℝ := β₂ / y.K t_Kmin
    set Mb_sc : ℝ := (Real.exp (2 * Mh) + 1) / 2
    set MΘ : ℝ := (β₂ / ((ρ : ℝ) * y.K t_Kmin)) ^ (1 / ((ρ : ℝ) - 1)) + 1
    set MWh : ℝ := 2 * Real.log (β₂ + 2) + 2 * Real.log (Real.log (β₂ + 2) + 2) + 2 * Mh + 10
    have hMq0 : 0 ≤ Mq := by positivity
    have hMb_sc0 : 0 ≤ Mb_sc := by positivity
    have hMΘ0 : 0 ≤ MΘ := by positivity
    have hMWh0 : 0 ≤ MWh := by
      have l1 : 0 ≤ Real.log (β₂ + 2) := Real.log_nonneg (by linarith)
      have l2 : 0 ≤ Real.log (Real.log (β₂ + 2) + 2) := Real.log_nonneg (by linarith)
      linarith
    refine ⟨Mq * ν * Mb + Mq * (Mb + MΘ) + MWh + 2 * (1 + Mb_sc) * Mprof, 4, fun t ht x hx => ?_⟩
    have h1x : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
    have hχ1 : |χ ((y.state t).lam ρ * x)| ≤ 1 := by
      rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
    have hβt_le : y.β t ≤ β₂ := hβmax_is ht
    have hβt1 : 1 < y.β t := hCtx.β_gt_one t ht
    have hKt_ge : y.K t_Kmin ≤ y.K t := hKmin_is ht
    have hqt : 0 < (y.state t).q ∧ (y.state t).q ≤ Mq :=
      ⟨hCtx.q_pos ht, div_le_div₀ hβ₂0.le hβt_le hKmin0 hKt_ge⟩
    have hht : |y.h t| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh t ht
    have hbt : |(y.state t).b| ≤ Mb_sc := by
      unfold ChartState.b
      have hA : Real.exp (2 * y.h t) ≤ Real.exp (2 * Mh) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hht).2])
      rw [abs_div, abs_two]
      change |Real.exp (2 * y.h t) - 1| / 2 ≤ (Real.exp (2 * Mh) + 1) / 2
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)) two_pos.le
    have hΘt : 0 < (y.state t).Theta ρ ∧ (y.state t).Theta ρ ≤ MΘ := by
      refine ⟨hCtx.Theta_pos hρ ht, ?_⟩
      unfold ChartState.Theta
      have h1 : y.β t / ((ρ : ℝ) * y.K t) ≤ β₂ / ((ρ : ℝ) * y.K t_Kmin) :=
        div_le_div₀ hβ₂0.le hβt_le (mul_pos hρ0 hKmin0) (mul_le_mul_of_nonneg_left hKt_ge hρ0.le)
      have hρ1 : (0 : ℝ) < (ρ : ℝ) - 1 := by linarith
      have h2 := Real.rpow_le_rpow (div_nonneg (by linarith) (mul_pos hρ0 (hCtx.K_pos t ht)).le) h1
        (show (0 : ℝ) ≤ 1 / ((ρ : ℝ) - 1) by positivity)
      change (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1)) ≤ _; linarith
    have hWht : |(y.state t).Wh| ≤ MWh := by
      unfold ChartState.Wh calW
      have hβ2 : 2 ≤ y.β t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hβall t ht)
      have hl1 : 0 ≤ Real.log (y.β t) := Real.log_nonneg (by linarith)
      have hl2 : Real.log (y.β t) ≤ Real.log (β₂ + 2) := Real.log_le_log (by linarith) (by linarith)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log (y.β t) := by
        have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have := Real.exp_one_lt_d9; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have := Real.log_le_log (Real.exp_pos _) (h1.trans hβ2); rwa [Real.log_exp] at this
      have hl3 : -1 ≤ Real.log (Real.log (y.β t)) := by
        have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          have := Real.exp_one_gt_d9; linarith
        have := Real.log_le_log (Real.exp_pos _) (h1.trans hlog2); rwa [Real.log_exp] at this
      have hl4 : Real.log (Real.log (y.β t)) ≤ Real.log (Real.log (β₂ + 2) + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hht' := abs_le.mp hht
      change |2 * Real.log (y.β t) + 2 * Real.log (Real.log (y.β t)) + 2 * y.h t| ≤ _
      rw [abs_le]; constructor <;> linarith
    have hFT := hMb (y.τ t) ⟨(hCtx.τ_mem t ht).1, hτmax_is ht⟩ ((y.state t).lam ρ * x)
    have hpr := (hMprof (y.β t) (hβ_sub t ht) x hx).1
    have hf : |profF ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
        abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hw : |profW ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
        abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hFaU : |refFaU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hFaV : |refFaV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hu_bd : |u t x| ≤ (Mq * ν * Mb + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 := by
      unfold u ChartState.augUu ChartState.cutVu ChartState.rawZu
      have hτt : (y.state t).τ = y.τ t := rfl
      have hβt : (y.state t).β = y.β t := rfl
      rw [hτt, hβt]
      have h1 := abs_add_le (χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x))
        ((y.state t).b * refFaU ν (y.β t) x)
      rw [abs_mul, abs_mul] at h1
      have h2 : |(y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x| ≤
          Mq * ν * Mb + Mprof * (1 + x) ^ 4 := by
        have t1 := abs_sub ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x)) (profF ν (y.β t) x)
        rw [abs_mul, abs_mul, abs_of_pos hqt.1, abs_of_pos hν0] at t1
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right hqt.2 hν0.le) hFT.1 (abs_nonneg _) (by positivity)
        linarith
      have h3 := (mul_le_mul hχ1 h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h4 := mul_le_mul hbt hFaU (abs_nonneg _) hMb_sc0
      have h5 : Mq * ν * Mb ≤ Mq * ν * Mb * (1 + x) ^ 4 := le_mul_of_one_le_right (by positivity) h1x
      linarith
    have hv_bd : |v t x| ≤ (Mq * (Mb + MΘ) + MWh + (1 + Mb_sc) * Mprof) * (1 + x) ^ 4 := by
      unfold v ChartState.augUv ChartState.cutVv ChartState.rawZv
      have hτt : (y.state t).τ = y.τ t := rfl
      have hβt : (y.state t).β = y.β t := rfl
      rw [hτt, hβt]
      have h1 := abs_add_le (χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh))
        ((y.state t).b * refFaV ν (y.β t) x)
      rw [abs_mul, abs_mul] at h1
      have h2 : |(y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh| ≤
          Mq * (Mb + MΘ) + MWh + Mprof * (1 + x) ^ 4 := by
        have t1 := abs_add_le ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x) (y.state t).Wh
        have t2 := abs_sub ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ)) (profW ν (y.β t) x)
        rw [abs_mul, abs_of_pos hqt.1] at t2
        have t3 := abs_sub (T (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).Theta ρ)
        rw [abs_of_pos hΘt.1] at t3
        have hm := mul_le_mul hqt.2 (show |T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ| ≤ Mb + MΘ by linarith) (abs_nonneg _) hMq0
        linarith
      have h3 := (mul_le_mul hχ1 h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h4 := mul_le_mul hbt hFaV (abs_nonneg _) hMb_sc0
      have h5 : Mq * (Mb + MΘ) + MWh ≤ (Mq * (Mb + MΘ) + MWh) * (1 + x) ^ 4 :=
        le_mul_of_one_le_right (by positivity) h1x
      linarith
    linarith
  exact hq_cont u v hmeas hcont_pt henv i hi

set_option maxHeartbeats 800000 in
private lemma central_forcing_memLp_and_split {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {M₀ Ng Nrow Npair : PosPoly} {sp : SharpTubeParams}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s s₁ : ℝ}
    (hχ : IsPhysCutoff C.R χ) (hβ : βmin ≤ y.β s)
    (ha0 : 0 < refA ν (y.β s)) (hP0 : 0 < refP ν (y.β s)) (hP1 : 1 ≤ refP ν (y.β s))
    (hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hΔ_le1 : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1)
    (hPs_le1 : sp.Ps.recip (refA ν (y.β s)) ≤ 1)
    (hPamp_le1 : sp.Pamp.recip (refA ν (y.β s)) ≤ 1)
    (hrow_norm : ∀ i ∈ centralModes,
      ‖(PF.five (y.β s) hβ).psi i‖ ≤ Nrow.eval (refA ν (y.β s)) ∧
      ‖((PF.five (y.β s) hβ).phi i : H2Space (refA ν (y.β s)))‖ ≤ Nrow.eval (refA ν (y.β s)) ∧
      (R10.toLpOU (refA ν (y.β s)) (fun x => (((PF.five (y.β s) hβ).phiU i x : ℝ) : ℂ)),
       R10.toLpOU (refA ν (y.β s)) (fun x => (((PF.five (y.β s) hβ).phiV i x : ℝ) : ℂ))) =
        ((PF.five (y.β s) hβ).phi i : H2Space (refA ν (y.β s))))
    (hprof_mem :
      MemLp (fun x => ((refF0U ν (y.β s) x - refSdotU ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => ((-(refSdotV ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (refFaDotU ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (refFaDotV ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (refF0U ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      x2Norm (refA ν (y.β s)) (fun x => refF0U ν (y.β s) x - refSdotU ν (y.β s) x) (fun x => -(refSdotV ν (y.β s) x)) ≤
        Npair.eval (refA ν (y.β s)) * refP ν (y.β s) ∧
      x2Norm (refA ν (y.β s)) (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) ≤
        Npair.eval (refA ν (y.β s)) * refP ν (y.β s) ∧
      x2Norm (refA ν (y.β s)) (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤
        Npair.eval (refA ν (y.β s)) * √(refP ν (y.β s)))
    (hyh_mem : MemLp (fun x => ((y.state s).yh ν x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hburn_mem : MemLp (fun x => (burnDensity ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hcommU_mem : MemLp (fun x => (nonlinCommU ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hcommV_mem : MemLp (fun x => (nonlinCommV ν ρ χ F T (y.state s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hVu_mem : MemLp (fun x => ((y.state s).cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hVv_mem : MemLp (fun x => ((y.state s).cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hdilVu_mem : MemLp (fun x => (dilOp ((y.state s).cutVu ν ρ χ F) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hdilVv_mem : MemLp (fun x => (dilOp ((y.state s).cutVv ν ρ χ T) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hdiffU_mem : MemLp (fun x => ((-(ν * ((y.state s).lam ρ ^ 2 * deriv (deriv χ) ((y.state s).lam ρ * x) * (y.state s).rawZu ν ρ F x +
        2 * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) * deriv ((y.state s).rawZu ν ρ F) x)) : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hdiffV_mem : MemLp (fun x => ((-((y.state s).lam ρ ^ 2 * deriv (deriv χ) ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x +
        2 * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) * deriv ((y.state s).rawZv ν ρ T) x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hb_le : |(y.state s).b| ≤ Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hT6 : x2Norm (refA ν (y.β s)) ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ) ≤
        sp.Xstar.eval (refA ν (y.β s)) * ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)))
    (hT7w : |(y.state s).modeQ PF ρ χ F T hβ .weak| ≤
        sp.Ps.recip (refA ν (y.β s)) * refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hT7a : |(y.state s).modeQ PF ρ χ F T hβ .amp| ≤
        sp.Pamp.recip (refA ν (y.β s)) * refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) :
    let ys := y.state s
    let β := y.β s
    let a := refA ν β
    let P := refP ν β
    let μ := refMu ν β
    let e := ys.speedE ν ρ
    let ε := ys.eps ν ρ
    let c := y.cVelOn ν (Icc s₀ s₁) s
    let hs_d := derivWithin y.h (Icc s₀ s₁) s
    let Δ := deltaScale M₀ ρ a β
    let S := PF.five β hβ
    MemLp (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
    (R10.toLpOU a (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)),
      R10.toLpOU a (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ))) =
      R10.burnSource ν (PF.coupled β hβ).prof (R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))) ∧
    MemLp (fun x => (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (ys.remRu PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (ys.remRv PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure a) ∧
    ‖R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ))‖ ≤
      (2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * P * Δ ∧
    (∀ i ∈ centralModes,
      S.psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s) =
        c * S.psiFn i (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) +
        S.psiFn i (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
        S.psiFn i (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
        e * S.psiFn i (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) +
        S.psiFn i (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0) +
        S.psiFn i (fun _ => 0) (fun x => ε * ys.yh ν x) +
        (ys.b * e) * S.psiFn i (refFaDotU ν β) (refFaDotV ν β) +
        (ys.b * (2 * hs_d - ε)) * S.psiFn i (refFaU ν β) (refFaV ν β) +
        S.psiFn i (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)) := by
  dsimp only
  let ys := y.state s
  let β := y.β s
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let e := ys.speedE ν ρ
  let ε := ys.eps ν ρ
  let c := y.cVelOn ν (Icc s₀ s₁) s
  let hs_d := derivWithin y.h (Icc s₀ s₁) s
  let Δ := deltaScale M₀ ρ a β
  let S := PF.five β hβ
  have hβ_ys : ys.β = β := rfl
  obtain ⟨hNexpU_mem, hNexpV_mem, hNexp_eq⟩ := toLpOU_nonlinExp_eq_burnSource (D := PF.coupled β hβ) hβ_ys hburn_mem
  have h1χ_m : Measurable (fun x => ((1 - χ (ys.lam ρ * x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable)
  have h1χ_bd : ∀ x, ‖((1 - χ (ys.lam ρ * x) : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    have h01 := hχ.2.2.1 (ys.lam ρ * x)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [h01.2])]
    linarith [h01.1]
  have hmem_mul1χ : ∀ g : ℝ → ℝ, MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun g hg => by
    refine hg.mono (by
      have hm := h1χ_m.aestronglyMeasurable.mul hg.aestronglyMeasurable
      convert hm using 1; ext x; simp [Complex.ofReal_mul]) (ae_of_all _ fun x => ?_)
    rw [Complex.ofReal_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (h1χ_bd x) (norm_nonneg _)).trans (by rw [one_mul])
  have hcutResU_mem : MemLp (fun x => (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) =
        fun x => ((-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)) : ℝ) : ℂ) +
          (nonlinCommU ν ρ χ F T ys x : ℂ) -
          (((1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x) : ℝ) : ℂ) -
          (((1 - χ (ys.lam ρ * x)) * (2 * μ * ys.b * refF0U ν β x) : ℝ) : ℂ) -
          (((1 - χ (ys.lam ρ * x)) * (e * (refF0U ν β x - refSdotU ν β x)) : ℝ) : ℂ) := by
      funext x
      change (((-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          (χ (ys.lam ρ * x) * nonlinExpOnlyU ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χ (ys.lam ρ * x) * (lawRemLhU ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaU ν β x + 2 * μ * ys.b * refF0U ν β x +
            e * (refF0U ν β x - refSdotU ν β x)) : ℝ) : ℂ) = _
      unfold nonlinCommU; rw [hβ_ys]; push_cast; ring
    rw [heq]
    have m1 : MemLp (fun x => ((c * refFaU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.2.2.2.1.const_mul (c : ℂ)
    have m2 : MemLp (fun x => ((2 * μ * ys.b * refF0U ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.2.2.2.2.2.1.const_mul ((2 * μ * ys.b : ℝ) : ℂ)
    have m3 : MemLp (fun x => ((e * (refF0U ν β x - refSdotU ν β x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.1.const_mul (e : ℂ)
    exact (((hdiffU_mem.add hcommU_mem).sub (hmem_mul1χ _ m1)).sub (hmem_mul1χ _ m2)).sub (hmem_mul1χ _ m3)
  have hcutResV_mem : MemLp (fun x => (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x : ℂ)) =
        fun x => ((-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x) : ℝ) : ℂ) +
          (nonlinCommV ν ρ χ F T ys x : ℂ) -
          (((1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x) : ℝ) : ℂ) -
          (((1 - χ (ys.lam ρ * x)) * (ε * ys.yh ν x) : ℝ) : ℂ) -
          (((1 - χ (ys.lam ρ * x)) * (e * (-(refSdotV ν β x))) : ℝ) : ℂ) := by
      funext x
      change (((-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
          2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) +
          (χ (ys.lam ρ * x) * nonlinExpOnlyV ν β (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          χ (ys.lam ρ * x) * (lawRemLhV ν ρ ys (ys.rawZu ν ρ F) (ys.rawZv ν ρ T) x -
            lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaV ν β x + ε * ys.yh ν x - e * refSdotV ν β x) : ℝ) : ℂ) = _
      unfold nonlinCommV; rw [hβ_ys]; push_cast; ring
    rw [heq]
    have m1 : MemLp (fun x => ((c * refFaV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.2.2.2.2.1.const_mul (c : ℂ)
    have m2 : MemLp (fun x => ((ε * ys.yh ν x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hyh_mem.const_mul (ε : ℂ)
    have m3 : MemLp (fun x => ((e * (-(refSdotV ν β x)) : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.1.const_mul (e : ℂ)
    exact (((hdiffV_mem.add hcommV_mem).sub (hmem_mul1χ _ m1)).sub (hmem_mul1χ _ m2)).sub (hmem_mul1χ _ m3)
  have hphi_w := phi_memLp_of_five S .weak
  have hphi_a := phi_memLp_of_five S .amp
  have hRu_mem : MemLp (fun x => (ys.remRu PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (ys.remRu PF ρ χ F T hβ x : ℂ)) =
        fun x => (ys.cutVu ν ρ χ F x : ℂ) + (ys.b : ℂ) * (refFaU ν β x : ℂ) -
          (ys.modeQ PF ρ χ F T hβ .weak : ℂ) * (S.phiU .weak x : ℂ) -
          (ys.modeQ PF ρ χ F T hβ .amp : ℂ) * (S.phiU .amp x : ℂ) := by
      funext x
      change ((ys.cutVu ν ρ χ F x + ys.b * refFaU ν β x -
        ys.modeQ PF ρ χ F T hβ .weak * S.phiU .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * S.phiU .amp x : ℝ) : ℂ) = _
      push_cast; ring
    rw [heq]
    exact ((hVu_mem.add (hprof_mem.2.2.2.2.1.const_mul _)).sub (hphi_w.1.const_mul _)).sub (hphi_a.1.const_mul _)
  have hRv_mem : MemLp (fun x => (ys.remRv PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (ys.remRv PF ρ χ F T hβ x : ℂ)) =
        fun x => (ys.cutVv ν ρ χ T x : ℂ) + (ys.b : ℂ) * (refFaV ν β x : ℂ) -
          (ys.modeQ PF ρ χ F T hβ .weak : ℂ) * (S.phiV .weak x : ℂ) -
          (ys.modeQ PF ρ χ F T hβ .amp : ℂ) * (S.phiV .amp x : ℂ) := by
      funext x
      change ((ys.cutVv ν ρ χ T x + ys.b * refFaV ν β x -
        ys.modeQ PF ρ χ F T hβ .weak * S.phiV .weak x -
        ys.modeQ PF ρ χ F T hβ .amp * S.phiV .amp x : ℝ) : ℂ) = _
      push_cast; ring
    rw [heq]
    exact ((hVv_mem.add (hprof_mem.2.2.2.2.2.1.const_mul _)).sub (hphi_w.2.const_mul _)).sub (hphi_a.2.const_mul _)
  -- Norm bound on `toLpOU (Vu)` via `Vu = Ru + q_s φ_s + q_amp φ_amp - b F_a`
  have hVu_norm : ‖R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ))‖ ≤
      (2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * P * Δ := by
    have hvec : (R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ)),
        R10.toLpOU a (fun x => (ys.cutVv ν ρ χ T x : ℂ))) =
        (R10.toLpOU a (fun x => (ys.remRu PF ρ χ F T hβ x : ℂ)),
         R10.toLpOU a (fun x => (ys.remRv PF ρ χ F T hβ x : ℂ))) +
        (ys.modeQ PF ρ χ F T hβ .weak : ℂ) • (S.phi .weak : H2Space a) +
        (ys.modeQ PF ρ χ F T hβ .amp : ℂ) • (S.phi .amp : H2Space a) -
        (ys.b : ℂ) • (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
          R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) := by
      have hpw := (hrow_norm .weak (by simp [centralModes])).2.2
      have hpa := (hrow_norm .amp (by simp [centralModes])).2.2
      rw [← hpw, ← hpa]
      have hdecU : ys.cutVu ν ρ χ F = fun x =>
          ((ys.remRu PF ρ χ F T hβ x + ys.modeQ PF ρ χ F T hβ .weak * S.phiU .weak x) +
            ys.modeQ PF ρ χ F T hβ .amp * S.phiU .amp x) - ys.b * refFaU ν β x := by
        funext x
        change ys.cutVu ν ρ χ F x =
          (((ys.cutVu ν ρ χ F x + ys.b * refFaU ν β x -
              ys.modeQ PF ρ χ F T hβ .weak * S.phiU .weak x -
              ys.modeQ PF ρ χ F T hβ .amp * S.phiU .amp x) +
            ys.modeQ PF ρ χ F T hβ .weak * S.phiU .weak x) +
            ys.modeQ PF ρ χ F T hβ .amp * S.phiU .amp x) - ys.b * refFaU ν β x
        ring
      have hdecV : ys.cutVv ν ρ χ T = fun x =>
          ((ys.remRv PF ρ χ F T hβ x + ys.modeQ PF ρ χ F T hβ .weak * S.phiV .weak x) +
            ys.modeQ PF ρ χ F T hβ .amp * S.phiV .amp x) - ys.b * refFaV ν β x := by
        funext x
        change ys.cutVv ν ρ χ T x =
          (((ys.cutVv ν ρ χ T x + ys.b * refFaV ν β x -
              ys.modeQ PF ρ χ F T hβ .weak * S.phiV .weak x -
              ys.modeQ PF ρ χ F T hβ .amp * S.phiV .amp x) +
            ys.modeQ PF ρ χ F T hβ .weak * S.phiV .weak x) +
            ys.modeQ PF ρ χ F T hβ .amp * S.phiV .amp x) - ys.b * refFaV ν β x
        ring
      have m_qwU : MemLp (fun x => ((ys.modeQ PF ρ χ F T hβ .weak * S.phiU .weak x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simpa only [Complex.ofReal_mul] using hphi_w.1.const_mul _
      have m_qwV : MemLp (fun x => ((ys.modeQ PF ρ χ F T hβ .weak * S.phiV .weak x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simpa only [Complex.ofReal_mul] using hphi_w.2.const_mul _
      have m_qaU : MemLp (fun x => ((ys.modeQ PF ρ χ F T hβ .amp * S.phiU .amp x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simpa only [Complex.ofReal_mul] using hphi_a.1.const_mul _
      have m_qaV : MemLp (fun x => ((ys.modeQ PF ρ χ F T hβ .amp * S.phiV .amp x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simpa only [Complex.ofReal_mul] using hphi_a.2.const_mul _
      have m_bU : MemLp (fun x => ((ys.b * refFaU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simpa only [Complex.ofReal_mul] using hprof_mem.2.2.2.2.1.const_mul _
      have m_bV : MemLp (fun x => ((ys.b * refFaV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simpa only [Complex.ofReal_mul] using hprof_mem.2.2.2.2.2.1.const_mul _
      have m_s1U : MemLp (fun x => ((ys.remRu PF ρ χ F T hβ x + ys.modeQ PF ρ χ F T hβ .weak * S.phiU .weak x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        convert hRu_mem.add m_qwU using 1; ext x; simp [Pi.add_apply]
      have m_s1V : MemLp (fun x => ((ys.remRv PF ρ χ F T hβ x + ys.modeQ PF ρ χ F T hβ .weak * S.phiV .weak x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        convert hRv_mem.add m_qwV using 1; ext x; simp [Pi.add_apply]
      have m_s2U : MemLp (fun x => (((ys.remRu PF ρ χ F T hβ x + ys.modeQ PF ρ χ F T hβ .weak * S.phiU .weak x) +
          ys.modeQ PF ρ χ F T hβ .amp * S.phiU .amp x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        convert m_s1U.add m_qaU using 1; ext x; simp [Pi.add_apply]
      have m_s2V : MemLp (fun x => (((ys.remRv PF ρ χ F T hβ x + ys.modeQ PF ρ χ F T hβ .weak * S.phiV .weak x) +
          ys.modeQ PF ρ χ F T hβ .amp * S.phiV .amp x : ℝ) : ℂ)) 2 (ouMeasure a) := by
        convert m_s1V.add m_qaV using 1; ext x; simp [Pi.add_apply]
      rw [hdecU, hdecV, toLpOU_sub m_s2U m_bU, toLpOU_sub m_s2V m_bV,
        toLpOU_add m_s1U m_qaU, toLpOU_add m_s1V m_qaV,
        toLpOU_add hRu_mem m_qwU, toLpOU_add hRv_mem m_qwV,
        toLpOU_smul _ hphi_w.1, toLpOU_smul _ hphi_w.2,
        toLpOU_smul _ hphi_a.1, toLpOU_smul _ hphi_a.2,
        toLpOU_smul _ hprof_mem.2.2.2.2.1, toLpOU_smul _ hprof_mem.2.2.2.2.2.1]
      rfl
    have hfst : ‖R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ))‖ ≤
        ‖(R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ)),
          R10.toLpOU a (fun x => (ys.cutVv ν ρ χ T x : ℂ)))‖ := le_max_left _ _
    have htri : ‖(R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ)),
          R10.toLpOU a (fun x => (ys.cutVv ν ρ χ T x : ℂ)))‖ ≤
        x2Norm a (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) +
        |ys.modeQ PF ρ χ F T hβ .weak| * Nrow.eval a +
        |ys.modeQ PF ρ χ F T hβ .amp| * Nrow.eval a +
        |ys.b| * (Npair.eval a * √P) := by
      rw [hvec]
      have h1 := norm_sub_le
        ((R10.toLpOU a (fun x => (ys.remRu PF ρ χ F T hβ x : ℂ)),
          R10.toLpOU a (fun x => (ys.remRv PF ρ χ F T hβ x : ℂ))) +
         (ys.modeQ PF ρ χ F T hβ .weak : ℂ) • (S.phi .weak : H2Space a) +
         (ys.modeQ PF ρ χ F T hβ .amp : ℂ) • (S.phi .amp : H2Space a))
        ((ys.b : ℂ) • (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
          R10.toLpOU a (fun x => (refFaV ν β x : ℂ))))
      have h2 := norm_add_le
        ((R10.toLpOU a (fun x => (ys.remRu PF ρ χ F T hβ x : ℂ)),
          R10.toLpOU a (fun x => (ys.remRv PF ρ χ F T hβ x : ℂ))) +
         (ys.modeQ PF ρ χ F T hβ .weak : ℂ) • (S.phi .weak : H2Space a))
        ((ys.modeQ PF ρ χ F T hβ .amp : ℂ) • (S.phi .amp : H2Space a))
      have h3 := norm_add_le
        (R10.toLpOU a (fun x => (ys.remRu PF ρ χ F T hβ x : ℂ)),
         R10.toLpOU a (fun x => (ys.remRv PF ρ χ F T hβ x : ℂ)))
        ((ys.modeQ PF ρ χ F T hβ .weak : ℂ) • (S.phi .weak : H2Space a))
      have hR_le := norm_pair_toLpOU_le_x2Norm hRu_mem hRv_mem
      have hFa_le := (norm_pair_toLpOU_le_x2Norm hprof_mem.2.2.2.2.1 hprof_mem.2.2.2.2.2.1).trans
        hprof_mem.2.2.2.2.2.2.2.2.2
      have hqw : ‖(ys.modeQ PF ρ χ F T hβ .weak : ℂ) • (S.phi .weak : H2Space a)‖ ≤
          |ys.modeQ PF ρ χ F T hβ .weak| * Nrow.eval a := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hrow_norm .weak (by simp [centralModes])).2.1 (abs_nonneg _)
      have hqa : ‖(ys.modeQ PF ρ χ F T hβ .amp : ℂ) • (S.phi .amp : H2Space a)‖ ≤
          |ys.modeQ PF ρ χ F T hβ .amp| * Nrow.eval a := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hrow_norm .amp (by simp [centralModes])).2.1 (abs_nonneg _)
      have hbFa : ‖(ys.b : ℂ) • (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)),
          R10.toLpOU a (fun x => (refFaV ν β x : ℂ)))‖ ≤ |ys.b| * (Npair.eval a * √P) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hFa_le (abs_nonneg _)
      linarith
    have hsqP : √P ≤ P := by
      have : √P ≤ √(P ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hP0.le hP1)
      rwa [Real.sqrt_sq hP0.le] at this
    have hS_le : sp.Xstar.eval a * ambientS P Δ ≤ 2 * sp.Xstar.eval a * P * Δ := by
      unfold ambientS
      have h1 : Δ ≤ P * Δ := le_mul_of_one_le_left hΔpos.le hP1
      have h2 : P * Δ ^ 2 ≤ P * Δ := by
        have := mul_le_mul_of_nonneg_left hΔ_le1 (mul_pos hP0 hΔpos).le
        linarith [show P * Δ * Δ = P * Δ ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left (by linarith : Δ + P * Δ ^ 2 ≤ 2 * P * Δ) (sp.Xstar.eval_nonneg ha0.le)).trans_eq (by ring)
    have hqw_le : |ys.modeQ PF ρ χ F T hβ .weak| * Nrow.eval a ≤ Nrow.eval a * P * Δ := by
      have h1 : |ys.modeQ PF ρ χ F T hβ .weak| ≤ P * Δ :=
        hT7w.trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hPs_le1 (mul_pos hP0 hΔpos).le).trans_eq (one_mul _))
      exact (mul_le_mul_of_nonneg_right h1 (Nrow.eval_nonneg ha0.le)).trans_eq (by ring)
    have hqa_le : |ys.modeQ PF ρ χ F T hβ .amp| * Nrow.eval a ≤ Nrow.eval a * P * Δ := by
      have h1 : |ys.modeQ PF ρ χ F T hβ .amp| ≤ P * Δ :=
        hT7a.trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hPamp_le1 (mul_pos hP0 hΔpos).le).trans_eq (one_mul _))
      exact (mul_le_mul_of_nonneg_right h1 (Nrow.eval_nonneg ha0.le)).trans_eq (by ring)
    have hb_Fa : |ys.b| * (Npair.eval a * √P) ≤ Ng.eval a * Npair.eval a * P * Δ := by
      have h1 := mul_le_mul hb_le (mul_le_mul_of_nonneg_left hsqP (Npair.eval_nonneg ha0.le))
        (by positivity [Npair.eval_nonneg ha0.le]) (by positivity [Ng.eval_nonneg ha0.le])
      exact h1.trans_eq (by ring)
    linarith
  -- Decompose `S.psiFn i (sourceGU_u') (sourceGU_v')` into the 8 explicit linear pieces for any `i ∈ centralModes`
  have hpsi_split : ∀ i ∈ centralModes,
      S.psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s) =
        c * S.psiFn i (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) +
        S.psiFn i (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
        S.psiFn i (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
        e * S.psiFn i (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) +
        S.psiFn i (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0) +
        S.psiFn i (fun _ => 0) (fun x => ε * ys.yh ν x) +
        (ys.b * e) * S.psiFn i (refFaDotU ν β) (refFaDotV ν β) +
        (ys.b * (2 * hs_d - ε)) * S.psiFn i (refFaU ν β) (refFaV ν β) +
        S.psiFn i (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) := by
    intro i _
    have h0_mem : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) :=
      (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a)).ae_eq (Eventually.of_forall fun _ => by simp)
    have m1u : MemLp (fun x => ((c * dilOp (ys.cutVu ν ρ χ F) x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hdilVu_mem.const_mul (c : ℂ)
    have m1v : MemLp (fun x => ((c * dilOp (ys.cutVv ν ρ χ T) x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hdilVv_mem.const_mul (c : ℂ)
    have m2u : MemLp (fun x => ((nonlinExpU ν ρ χ F T ys x - nonlinCommU ν ρ χ F T ys x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have hsub : MemLp _ 2 (ouMeasure a) := hNexpU_mem.sub hcommU_mem
      convert hsub using 1; ext x; simp [Pi.sub_apply]; rfl
    have m2v : MemLp (fun x => ((nonlinExpV ν ρ χ F T ys x - nonlinCommV ν ρ χ F T ys x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have hsub : MemLp _ 2 (ouMeasure a) := hNexpV_mem.sub hcommV_mem
      convert hsub using 1; ext x; simp [Pi.sub_apply]; rfl
    have m3u : MemLp (fun x => ((e * (refF0U ν β x - refSdotU ν β x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.1.const_mul (e : ℂ)
    have m3v : MemLp (fun x => ((e * (-(refSdotV ν β x)) : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.1.const_mul (e : ℂ)
    have m4u : MemLp (fun x => ((-(μ * ys.cutVu ν ρ χ F x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have hneg : MemLp _ 2 (ouMeasure a) := (hVu_mem.const_mul (μ : ℂ)).neg
      convert hneg using 1
      ext x; simp [Pi.neg_apply, Complex.ofReal_mul]; exact Or.inl rfl
    have m5v : MemLp (fun x => ((ε * ys.yh ν x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hyh_mem.const_mul (ε : ℂ)
    have m6u : MemLp (fun x => (((ys.b * e) * refFaDotU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.2.1.const_mul ((ys.b * e : ℝ) : ℂ)
    have m6v : MemLp (fun x => (((ys.b * e) * refFaDotV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.2.2.1.const_mul ((ys.b * e : ℝ) : ℂ)
    have m7u : MemLp (fun x => (((ys.b * (2 * hs_d - ε)) * refFaU ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.2.2.2.1.const_mul ((ys.b * (2 * hs_d - ε) : ℝ) : ℂ)
    have m7v : MemLp (fun x => (((ys.b * (2 * hs_d - ε)) * refFaV ν β x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      simpa only [Complex.ofReal_mul] using hprof_mem.2.2.2.2.2.1.const_mul ((ys.b * (2 * hs_d - ε) : ℝ) : ℂ)
    have hadd_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
        MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
        MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun hf hg => by
      convert hf.add hg using 1; ext x; simp [Pi.add_apply]
    have hU_eq : y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
        (((((((c * dilOp (ys.cutVu ν ρ χ F) x + (nonlinExpU ν ρ χ F T ys x - nonlinCommU ν ρ χ F T ys x)) +
          e * (refF0U ν β x - refSdotU ν β x)) + (-(μ * ys.cutVu ν ρ χ F x))) + 0) +
          (ys.b * e) * refFaDotU ν β x) + (ys.b * (2 * hs_d - ε)) * refFaU ν β x) +
          y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x) := by
      funext x
      change c * dilOp (ys.cutVu ν ρ χ F) x +
          (nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
            χ (ys.lam ρ * x) * lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          e * (refF0U ν β x - refSdotU ν β x) - μ * ys.cutVu ν ρ χ F x +
          ys.b * e * refFaDotU ν β x + ys.b * (2 * hs_d - ε) * refFaU ν β x +
          y.cutResU' ν ρ χ F T (Icc s₀ s₁) s x = _
      have hnl : nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
            χ (ys.lam ρ * x) * lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x =
          nonlinExpU ν ρ χ F T ys x - nonlinCommU ν ρ χ F T ys x :=
        nonlin_V_eq_burn_sub_comm_U ν ρ χ F T ys x
      rw [hnl]; ring
    have hV_eq : y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s = fun x =>
        (((((((c * dilOp (ys.cutVv ν ρ χ T) x + (nonlinExpV ν ρ χ F T ys x - nonlinCommV ν ρ χ F T ys x)) +
          e * (-(refSdotV ν β x))) + 0) + ε * ys.yh ν x) +
          (ys.b * e) * refFaDotV ν β x) + (ys.b * (2 * hs_d - ε)) * refFaV ν β x) +
          y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x) := by
      funext x
      change c * dilOp (ys.cutVv ν ρ χ T) x +
          (nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
            χ (ys.lam ρ * x) * lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x) +
          ε * ys.yh ν x - e * refSdotV ν β x +
          ys.b * e * refFaDotV ν β x + ys.b * (2 * hs_d - ε) * refFaV ν β x +
          y.cutResV' ν ρ χ F T (Icc s₀ s₁) s x = _
      have hnl : nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
            χ (ys.lam ρ * x) * lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x =
          nonlinExpV ν ρ χ F T ys x - nonlinCommV ν ρ χ F T ys x :=
        nonlin_V_eq_burn_sub_comm_V ν ρ χ F T ys x
      rw [hnl]; ring
    have s12u := hadd_m m1u m2u; have s12v := hadd_m m1v m2v
    have s13u := hadd_m s12u m3u; have s13v := hadd_m s12v m3v
    have s14u := hadd_m s13u m4u; have s14v := hadd_m s13v h0_mem
    have s15u := hadd_m s14u h0_mem; have s15v := hadd_m s14v m5v
    have s16u := hadd_m s15u m6u; have s16v := hadd_m s15v m6v
    have s17u := hadd_m s16u m7u; have s17v := hadd_m s16v m7v
    rw [hU_eq, hV_eq, psiFn_add S i s17u s17v hcutResU_mem hcutResV_mem,
      psiFn_add S i s16u s16v m7u m7v, psiFn_add S i s15u s15v m6u m6v,
      psiFn_add S i s14u s14v h0_mem m5v, psiFn_add S i s13u s13v m4u h0_mem,
      psiFn_add S i s12u s12v m3u m3v, psiFn_add S i m1u m1v m2u m2v,
      psiFn_smul S i c hdilVu_mem hdilVv_mem,
      psiFn_sub S i hNexpU_mem hNexpV_mem hcommU_mem hcommV_mem,
      psiFn_smul S i e hprof_mem.1 hprof_mem.2.1,
      psiFn_smul S i (ys.b * e) hprof_mem.2.2.1 hprof_mem.2.2.2.1,
      psiFn_smul S i (ys.b * (2 * hs_d - ε)) hprof_mem.2.2.2.2.1 hprof_mem.2.2.2.2.2.1]
    ring
  exact ⟨hNexpU_mem, hNexpV_mem, hNexp_eq, hcutResU_mem, hcutResV_mem, hRu_mem, hRv_mem, hVu_norm, hpsi_split⟩

set_option maxHeartbeats 800000 in
private lemma central_forcing_weak_part {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {M₀ Ng Nrow Npair Nburn Ns A3 : PosPoly} {sp : SharpTubeParams}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s s₁ α cB Kμ Cy C_eP : ℝ}
    (hp2 : pExp ρ ≤ 2) (hα0 : 0 < α)
    (h2α_p : 2 * α ≤ pExp ρ - 1) (h2α_ν : 2 * α ≤ 1 / ν - pExp ρ) (h2α_half : 2 * α ≤ 1 / 2)
    (hcB : 0 < cB) (hKμ : 0 < Kμ) (hCy0 : 0 < Cy) (hC_eP : 0 < C_eP)
    (hβ : βmin ≤ y.β s) (hβpos : 0 < y.β s) (hβ1 : 1 ≤ y.β s)
    (ha0 : 0 < refA ν (y.β s)) (hP0 : 0 < refP ν (y.β s)) (hP1 : 1 ≤ refP ν (y.β s))
    (hPβ : y.β s ≤ refP ν (y.β s)) (hμ0 : 0 < refMu ν (y.β s))
    (hμP : refMu ν (y.β s) * refP ν (y.β s) ≤ 16 * Real.exp 7 * refA ν (y.β s) ^ 3 * (y.β s) ^ (1 - 1 / ν))
    (hKμ_eq : Kμ = 16 * Real.exp 7)
    (hM0_c0 : 0 < M₀.eval 0) (hM0_pos : 0 < M₀.eval (refA ν (y.β s)))
    (hM0_ge : M₀.eval 0 ≤ M₀.eval (refA ν (y.β s)))
    (hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hΔ_le1 : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 ∧
      Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 ∧
      (2 * refA ν (y.β s) + 1) * Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1)
    (hfrak1 : 1 ≤ sp.frakC (refA ν (y.β s)))
    (hCG_le : sp.CG.eval (refA ν (y.β s)) ≤ sp.frakC (refA ν (y.β s)))
    (hXstar_le : sp.Xstar.eval (refA ν (y.β s)) ≤ sp.frakC (refA ν (y.β s)))
    (hPs_le1 : sp.Ps.recip (refA ν (y.β s)) ≤ 1)
    (hPamp_le1 : sp.Pamp.recip (refA ν (y.β s)) ≤ 1)
    (he0 : 0 < (y.state s).speedE ν ρ) (hBpos : 0 < (y.state s).B ρ)
    (heP_le : (y.state s).speedE ν ρ * refP ν (y.β s) ≤
      C_eP * refA ν (y.β s) ^ 2 * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) / M₀.eval (refA ν (y.β s)))
    (he_ng : (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ))
    (he12 : (y.state s).speedE ν ρ ≤ 1 / 2)
    (hBΔ_inv : ((y.state s).B ρ * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))⁻¹ ≤ (cB⁻¹ / M₀.eval 0) * (y.β s) ^ (-1 : ℝ))
    (ha3_le : refA ν (y.β s) ^ 3 ≤ A3.eval (refA ν (y.β s)))
    (ha2_le : refA ν (y.β s) ^ 2 ≤ A3.eval (refA ν (y.β s)))
    (h2μ_le_e : 2 * refMu ν (y.β s) ≤ (y.state s).speedE ν ρ)
    (hb_le : |(y.state s).b| ≤ Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hc_le : |y.cVelOn ν (Icc s₀ s₁) s| ≤ Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hε_le : |(y.state s).eps ν ρ| ≤ (y.state s).speedE ν ρ + 2 * refMu ν (y.β s))
    (hhs_le : |derivWithin y.h (Icc s₀ s₁) s| ≤
      (2 * refA ν (y.β s) + 1) * Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hT7w : |(y.state s).modeQ PF ρ χ F T hβ .weak| ≤
      sp.Ps.recip (refA ν (y.β s)) * refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hT7a : |(y.state s).modeQ PF ρ χ F T hβ .amp| ≤
      sp.Pamp.recip (refA ν (y.β s)) * refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hNs_eq : Ns.eval (refA ν (y.β s)) * refA ν (y.β s) ^ 2 / M₀.eval (refA ν (y.β s)) =
      C_eP * Nrow.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s)) * refA ν (y.β s) ^ 2 / M₀.eval (refA ν (y.β s)) +
      C_eP * Nrow.eval (refA ν (y.β s)) * Cy * refA ν (y.β s) ^ 2 / M₀.eval (refA ν (y.β s)))
    (hrow_w : ‖(PF.five (y.β s) hβ).psi .weak‖ ≤ Nrow.eval (refA ν (y.β s)))
    (hyh_mem : MemLp (fun x => ((y.state s).yh ν x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hyh_xnorm : xNorm (refA ν (y.β s)) ((y.state s).yh ν) ≤ Cy * refP ν (y.β s))
    (hprof_m1 : MemLp (fun x => ((refF0U ν (y.β s) x - refSdotU ν (y.β s) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hprof_m2 : MemLp (fun x => ((-(refSdotV ν (y.β s) x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hprof_m3 : MemLp (fun x => (refFaDotU ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hprof_m4 : MemLp (fun x => (refFaDotV ν (y.β s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hprof_n1 : x2Norm (refA ν (y.β s)) (fun x => refF0U ν (y.β s) x - refSdotU ν (y.β s) x) (fun x => -(refSdotV ν (y.β s) x)) ≤
      Npair.eval (refA ν (y.β s)) * refP ν (y.β s))
    (hprof_n2 : x2Norm (refA ν (y.β s)) (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) ≤
      Npair.eval (refA ν (y.β s)) * refP ν (y.β s))
    (hpsi_split_w :
      (PF.five (y.β s) hβ).psiFn .weak (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s) =
        y.cVelOn ν (Icc s₀ s₁) s * (PF.five (y.β s) hβ).psiFn .weak (dilOp ((y.state s).cutVu ν ρ χ F)) (dilOp ((y.state s).cutVv ν ρ χ T)) +
        (PF.five (y.β s) hβ).psiFn .weak (nonlinExpU ν ρ χ F T (y.state s)) (nonlinExpV ν ρ χ F T (y.state s)) -
        (PF.five (y.β s) hβ).psiFn .weak (nonlinCommU ν ρ χ F T (y.state s)) (nonlinCommV ν ρ χ F T (y.state s)) +
        (y.state s).speedE ν ρ * (PF.five (y.β s) hβ).psiFn .weak (fun x => refF0U ν (y.β s) x - refSdotU ν (y.β s) x) (fun x => -(refSdotV ν (y.β s) x)) +
        (PF.five (y.β s) hβ).psiFn .weak (fun x => -(refMu ν (y.β s) * (y.state s).cutVu ν ρ χ F x)) (fun _ => 0) +
        (PF.five (y.β s) hβ).psiFn .weak (fun _ => 0) (fun x => (y.state s).eps ν ρ * (y.state s).yh ν x) +
        ((y.state s).b * (y.state s).speedE ν ρ) * (PF.five (y.β s) hβ).psiFn .weak (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) +
        ((y.state s).b * (2 * derivWithin y.h (Icc s₀ s₁) s - (y.state s).eps ν ρ)) * (PF.five (y.β s) hβ).psiFn .weak (refFaU ν (y.β s)) (refFaV ν (y.β s)) +
        (PF.five (y.β s) hβ).psiFn .weak (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s))
    (hsum_pair_w :
      ∑ i' ∈ centralModes, (y.state s).modeQ PF ρ χ F T hβ i' *
          psiDotFn PF (y.β s) .weak ((PF.five (y.β s) hβ).phiU i') ((PF.five (y.β s) hβ).phiV i') =
        (y.state s).modeQ PF ρ χ F T hβ .weak *
          psiDotFn PF (y.β s) .weak ((PF.five (y.β s) hβ).phiU .weak) ((PF.five (y.β s) hβ).phiV .weak) +
        (y.state s).modeQ PF ρ χ F T hβ .amp *
          psiDotFn PF (y.β s) .weak ((PF.five (y.β s) hβ).phiU .amp) ((PF.five (y.β s) hβ).phiV .amp))
    (h1_pair_w : |(PF.five (y.β s) hβ).psiFn .weak (dilOp ((y.state s).cutVu ν ρ χ F)) (dilOp ((y.state s).cutVv ν ρ χ T))| ≤
      Npair.eval (refA ν (y.β s)) * (sp.CG.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)))
    (h2_w : |(PF.five (y.β s) hβ).psiFn .weak (nonlinExpU ν ρ χ F T (y.state s)) (nonlinExpV ν ρ χ F T (y.state s))| ≤
      Npair.eval (refA ν (y.β s)) / refP ν (y.β s) *
        (Nburn.eval (refA ν (y.β s)) * (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹)))
    (h3_comm_w : |(PF.five (y.β s) hβ).psiFn .weak (nonlinCommU ν ρ χ F T (y.state s)) (nonlinCommV ν ρ χ F T (y.state s))| ≤
      Nrow.eval (refA ν (y.β s)) * refP ν (y.β s) ^ (-6 : ℝ))
    (h5_Vu_w : |(PF.five (y.β s) hβ).psiFn .weak (fun x => -(refMu ν (y.β s) * (y.state s).cutVu ν ρ χ F x)) (fun _ => 0)| ≤
      refMu ν (y.β s) * Nrow.eval (refA ν (y.β s)) *
        ((2 * sp.Xstar.eval (refA ν (y.β s)) + 2 * Nrow.eval (refA ν (y.β s)) +
          Ng.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s))) * refP ν (y.β s) *
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)))
    (h8_cut_w : |(PF.five (y.β s) hβ).psiFn .weak (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| ≤
      Nrow.eval (refA ν (y.β s)) * refP ν (y.β s) ^ (-(5 / 2 : ℝ)))
    (hpair_Fa_w : |(PF.five (y.β s) hβ).psiFn .weak (refFaU ν (y.β s)) (refFaV ν (y.β s))| ≤
      Npair.eval (refA ν (y.β s)) * refMu ν (y.β s) * refP ν (y.β s))
    (hpsidot_phi_ww : |psiDotFn PF (y.β s) .weak ((PF.five (y.β s) hβ).phiU .weak) ((PF.five (y.β s) hβ).phiV .weak)| ≤
      Nrow.eval (refA ν (y.β s)) ^ 2)
    (hpsidot_phi_wa : |psiDotFn PF (y.β s) .weak ((PF.five (y.β s) hβ).phiU .amp) ((PF.five (y.β s) hβ).phiV .amp)| ≤
      Nrow.eval (refA ν (y.β s)) ^ 2)
    (hpsidot_R_w : |psiDotFn PF (y.β s) .weak ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ)| ≤
      Nrow.eval (refA ν (y.β s)) * (sp.Xstar.eval (refA ν (y.β s)) * ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))))
    (hw1 : Ng.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s)) * M₀.eval (refA ν (y.β s)) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (hw2 : Npair.eval (refA ν (y.β s)) * Nburn.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) + cB⁻¹ / M₀.eval 0) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (hw3 : (M₀.eval 0)⁻¹ * Nrow.eval (refA ν (y.β s)) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (hw4 : Nrow.eval (refA ν (y.β s)) * (2 * Cy * Kμ / M₀.eval 0 * A3.eval (refA ν (y.β s))) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (hw5 : Nrow.eval (refA ν (y.β s)) * (4 * Kμ * A3.eval (refA ν (y.β s))) * (2 + 2 * Nrow.eval (refA ν (y.β s)) + Ng.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s))) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (hw6 : Ng.eval (refA ν (y.β s)) * (Nrow.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s))) * (C_eP / M₀.eval 0 * A3.eval (refA ν (y.β s))) * M₀.eval (refA ν (y.β s)) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (hw7 : Ng.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s)) * (3 * Kμ * A3.eval (refA ν (y.β s))) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (hw8 : Nrow.eval (refA ν (y.β s)) ^ 2 * (2 * C_eP / M₀.eval 0 * A3.eval (refA ν (y.β s))) * M₀.eval (refA ν (y.β s)) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (hw9 : Nrow.eval (refA ν (y.β s)) * (Ng.eval (refA ν (y.β s)) + C_eP / M₀.eval 0 * A3.eval (refA ν (y.β s)) * M₀.eval (refA ν (y.β s))) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α)) :
    |uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) s hβ .weak| ≤
      (Ns.eval (refA ν (y.β s)) * refA ν (y.β s) ^ 2 / M₀.eval (refA ν (y.β s)) +
        (y.β s) ^ (-α) * sp.frakC (refA ν (y.β s))) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
  let ys := y.state s
  let β := y.β s
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let B := ys.B ρ
  let e := ys.speedE ν ρ
  let ε := ys.eps ν ρ
  let c := y.cVelOn ν (Icc s₀ s₁) s
  let hs_d := derivWithin y.h (Icc s₀ s₁) s
  let Δ := deltaScale M₀ ρ a β
  let S := PF.five β hβ
  have hβpos : 0 < β := hβpos
  have ha0 : 0 < a := ha0
  have hP0 : 0 < P := hP0
  have hμ0 : 0 < μ := hμ0
  have he0 : 0 < e := he0
  have hBpos : 0 < B := hBpos
  have hΔpos : 0 < Δ := hΔpos
  have hM0_pos : 0 < M₀.eval a := hM0_pos
  have hβ_rpow_le : ∀ r : ℝ, 2 * α ≤ r → β ^ (-r) ≤ β ^ (-2 * α) := fun r hr =>
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  rw [← hKμ_eq] at hμP
  unfold uc8ForcingCentral
  dsimp only
  rw [hpsi_split_w, hsum_pair_w]
  -- Bound each of the 10 terms
  have t1 : |c * S.psiFn .weak (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T))| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
    rw [abs_mul]
    have h1 : |c| * |S.psiFn .weak (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T))| ≤
        (Ng.eval a * Npair.eval a * M₀.eval a) * β ^ (-(pExp ρ - 1)) * sp.frakC a * Δ := by
      have hm := mul_le_mul hc_le h1_pair_w (abs_nonneg _) (by positivity [Ng.eval_nonneg ha0.le])
      have hΔ' : Δ = M₀.eval a * β ^ (-(pExp ρ - 1)) := by
        unfold Δ deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
      calc |c| * |S.psiFn .weak _ _| ≤ (Ng.eval a * Δ) * (Npair.eval a * (sp.CG.eval a * Δ)) := hm
        _ = Ng.eval a * Npair.eval a * Δ * sp.CG.eval a * Δ := by ring
        _ ≤ Ng.eval a * Npair.eval a * Δ * sp.frakC a * Δ := by
            have hnn' : 0 ≤ Ng.eval a * Npair.eval a * Δ :=
              mul_nonneg (mul_nonneg (Ng.eval_nonneg ha0.le) (Npair.eval_nonneg ha0.le)) hΔpos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCG_le hnn') hΔpos.le
        _ = (Ng.eval a * Npair.eval a * M₀.eval a) * β ^ (-(pExp ρ - 1)) * sp.frakC a * Δ := by rw [hΔ']; ring
    have hsm : (Ng.eval a * Npair.eval a * M₀.eval a) * β ^ (-(pExp ρ - 1)) ≤ (1 / 12) * β ^ (-α) :=
      (mul_le_mul_of_nonneg_left (hβ_rpow_le _ h2α_p)
        (by positivity [Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le])).trans (by linarith [hw1])
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm (by linarith)) hΔpos.le)
  have t2 : |S.psiFn .weak (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
    have h1 : Δ ^ 2 + B⁻¹ ≤ (M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α) * Δ := by
      have hΔ2 : Δ ^ 2 ≤ M₀.eval a * β ^ (-2 * α) * Δ := by
        have hΔ' : Δ = M₀.eval a * β ^ (-(pExp ρ - 1)) := by
          unfold Δ deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
        have hle := mul_le_mul_of_nonneg_left (hβ_rpow_le _ h2α_p) (M₀.eval_nonneg ha0.le)
        rw [← hΔ'] at hle; rw [sq]
        exact mul_le_mul_of_nonneg_right hle hΔpos.le
      have hB' : B⁻¹ ≤ (cB⁻¹ / M₀.eval 0) * β ^ (-2 * α) * Δ := by
        have h1' : B⁻¹ = (B * Δ)⁻¹ * Δ := by rw [mul_inv]; field_simp [hΔpos.ne']
        rw [h1']
        exact mul_le_mul_of_nonneg_right
          (hBΔ_inv.trans (mul_le_mul_of_nonneg_left (hβ_rpow_le 1 (by linarith)) (by positivity))) hΔpos.le
      linarith
    have hP1' : Npair.eval a / P ≤ Npair.eval a := div_le_self (Npair.eval_nonneg ha0.le) hP1
    have hsm := hw2
    calc _ ≤ Npair.eval a * (Nburn.eval a * ((M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α) * Δ)) :=
          h2_w.trans (mul_le_mul hP1' (mul_le_mul_of_nonneg_left h1 (Nburn.eval_nonneg ha0.le)) (by positivity [Nburn.eval_nonneg ha0.le]) (Npair.eval_nonneg ha0.le))
      _ = (Npair.eval a * Nburn.eval a * (M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α)) * Δ := by ring
      _ ≤ ((1 / 12) * β ^ (-α)) * Δ := mul_le_mul_of_nonneg_right hsm hΔpos.le
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
          have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
          linarith [mul_le_mul_of_nonneg_right this hΔpos.le]
  have t3 : |S.psiFn .weak (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| +
      |S.psiFn .weak (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| ≤
      2 * ((1 / 12) * β ^ (-α) * sp.frakC a * Δ) := by
    have hP52 : P ^ (-6 : ℝ) ≤ P ^ (-(5 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have h52_bd : Nrow.eval a * P ^ (-(5 / 2 : ℝ)) ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
      have hPβ' : P ^ (-(5 / 2 : ℝ)) ≤ β ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hβpos hPβ (by norm_num)
      have hΔinv : β ^ (-(5 / 2 : ℝ)) ≤ (M₀.eval 0)⁻¹ * β ^ (-2 * α) * Δ := by
        unfold Δ deltaScale
        have h1 : β ^ (-(5 / 2 : ℝ)) = β ^ (-(5 / 2 : ℝ) - (1 - pExp ρ)) * β ^ (1 - pExp ρ) := by
          rw [← Real.rpow_add hβpos]; congr 1; ring
        rw [h1]
        have h2 : β ^ (-(5 / 2 : ℝ) - (1 - pExp ρ)) ≤ β ^ (-2 * α) := by
          have := hβ_rpow_le (5 / 2 + 1 - pExp ρ) (by linarith)
          refine le_trans (le_of_eq ?_) this; congr 1; ring
        have h3 : 1 ≤ (M₀.eval 0)⁻¹ * M₀.eval a := by
          rw [← div_eq_inv_mul, one_le_div hM0_c0]; exact hM0_ge
        calc β ^ (-(5 / 2 : ℝ) - (1 - pExp ρ)) * β ^ (1 - pExp ρ)
            ≤ β ^ (-2 * α) * β ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hβpos.le _)
          _ ≤ ((M₀.eval 0)⁻¹ * M₀.eval a) * (β ^ (-2 * α) * β ^ (1 - pExp ρ)) :=
              le_mul_of_one_le_left (by positivity) h3
          _ = (M₀.eval 0)⁻¹ * β ^ (-2 * α) * (M₀.eval a * β ^ (1 - pExp ρ)) := by ring
      have hsm := hw3
      calc Nrow.eval a * P ^ (-(5 / 2 : ℝ))
          ≤ Nrow.eval a * ((M₀.eval 0)⁻¹ * β ^ (-2 * α) * Δ) :=
            mul_le_mul_of_nonneg_left (hPβ'.trans hΔinv) (Nrow.eval_nonneg ha0.le)
        _ = ((M₀.eval 0)⁻¹ * Nrow.eval a * β ^ (-2 * α)) * Δ := by ring
        _ ≤ ((1 / 12) * β ^ (-α)) * Δ := mul_le_mul_of_nonneg_right hsm hΔpos.le
        _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
            have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
            linarith [mul_le_mul_of_nonneg_right this hΔpos.le]
    have ha' := (h3_comm_w).trans
      ((mul_le_mul_of_nonneg_left hP52 (Nrow.eval_nonneg ha0.le)).trans h52_bd)
    have hb' := (h8_cut_w).trans h52_bd
    linarith
  have t4_and_t5b : |e * S.psiFn .weak (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
      |S.psiFn .weak (fun _ => 0) (fun x => ε * ys.yh ν x)| ≤
      (Ns.eval a * a ^ 2 / M₀.eval a) * Δ + (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
    have h4 : |e * S.psiFn .weak (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| ≤
        (C_eP * Nrow.eval a * Npair.eval a * a ^ 2 / M₀.eval a) * Δ := by
      rw [abs_mul, abs_of_pos he0]
      have hp := (psiFn_abs_le S .weak hprof_m1 hprof_m2).trans
        (mul_le_mul hrow_w hprof_n1 (x2Norm_nonneg _ _ _) (Nrow.eval_nonneg ha0.le))
      calc e * |S.psiFn .weak _ _| ≤ e * (Nrow.eval a * (Npair.eval a * P)) := mul_le_mul_of_nonneg_left hp he0.le
        _ = Nrow.eval a * Npair.eval a * (e * P) := by ring
        _ ≤ Nrow.eval a * Npair.eval a * (C_eP * a ^ 2 * Δ / M₀.eval a) :=
            mul_le_mul_of_nonneg_left heP_le (by positivity [Nrow.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le])
        _ = (C_eP * Nrow.eval a * Npair.eval a * a ^ 2 / M₀.eval a) * Δ := by ring
    have h5b : |S.psiFn .weak (fun _ => 0) (fun x => ε * ys.yh ν x)| ≤
        (C_eP * Nrow.eval a * Cy * a ^ 2 / M₀.eval a) * Δ + (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
      unfold FiveModeData.psiFn
      have hsm : R10.toLpOU a (fun x => ((ε * ys.yh ν x : ℝ) : ℂ)) =
          (ε : ℂ) • R10.toLpOU a (fun x => (ys.yh ν x : ℂ)) := toLpOU_smul ε hyh_mem
      rw [toLpOU_zero, hsm]
      have hnorm : ‖((0 : HSpace a), (ε : ℂ) • R10.toLpOU a (fun x => (ys.yh ν x : ℂ)))‖ ≤ |ε| * (Cy * P) := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
          Complex.norm_real, Real.norm_eq_abs, norm_toLpOU_eq_xNorm hyh_mem]
        exact mul_le_mul_of_nonneg_left hyh_xnorm (abs_nonneg _)
      have hbd : |(S.psi .weak ((0 : HSpace a), (ε : ℂ) • R10.toLpOU a (fun x => (ys.yh ν x : ℂ)))).re| ≤
          (e + 2 * μ) * (Nrow.eval a * Cy * P) := by
        calc |(S.psi .weak ((0 : HSpace a), (ε : ℂ) • R10.toLpOU a (fun x => (ys.yh ν x : ℂ)))).re|
            ≤ ‖S.psi .weak ((0 : HSpace a), (ε : ℂ) • R10.toLpOU a (fun x => (ys.yh ν x : ℂ)))‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ‖S.psi .weak‖ * ‖((0 : HSpace a), (ε : ℂ) • R10.toLpOU a (fun x => (ys.yh ν x : ℂ)))‖ :=
              (S.psi .weak).le_opNorm _
          _ ≤ Nrow.eval a * (|ε| * (Cy * P)) :=
              mul_le_mul hrow_w hnorm (norm_nonneg _) (Nrow.eval_nonneg ha0.le)
          _ ≤ Nrow.eval a * ((e + 2 * μ) * (Cy * P)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_le (by positivity)) (Nrow.eval_nonneg ha0.le)
          _ = (e + 2 * μ) * (Nrow.eval a * Cy * P) := by ring
      have hp1 : e * (Nrow.eval a * Cy * P) ≤ (C_eP * Nrow.eval a * Cy * a ^ 2 / M₀.eval a) * Δ := by
        calc e * (Nrow.eval a * Cy * P) = Nrow.eval a * Cy * (e * P) := by ring
          _ ≤ Nrow.eval a * Cy * (C_eP * a ^ 2 * Δ / M₀.eval a) :=
              mul_le_mul_of_nonneg_left heP_le (by positivity [Nrow.eval_nonneg ha0.le])
          _ = (C_eP * Nrow.eval a * Cy * a ^ 2 / M₀.eval a) * Δ := by ring
      have hp2 : 2 * μ * (Nrow.eval a * Cy * P) ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
        have hμP_Δ : μ * P ≤ (Kμ / M₀.eval 0) * a ^ 3 * β ^ (-2 * α) * Δ := by
          have h1 : β ^ (1 - 1 / ν) = β ^ (-(1 / ν - pExp ρ)) * β ^ (1 - pExp ρ) := by
            rw [← Real.rpow_add hβpos]; congr 1; ring
          have h2 : 1 ≤ (M₀.eval 0)⁻¹ * M₀.eval a := by rw [← div_eq_inv_mul, one_le_div hM0_c0]; exact hM0_ge
          calc μ * P ≤ Kμ * a ^ 3 * (β ^ (-(1 / ν - pExp ρ)) * β ^ (1 - pExp ρ)) := by rw [← h1]; exact hμP
            _ ≤ Kμ * a ^ 3 * (β ^ (-2 * α) * β ^ (1 - pExp ρ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hβ_rpow_le _ h2α_ν) (Real.rpow_nonneg hβpos.le _)) (by positivity)
            _ ≤ ((M₀.eval 0)⁻¹ * M₀.eval a) * (Kμ * a ^ 3 * (β ^ (-2 * α) * β ^ (1 - pExp ρ))) :=
                le_mul_of_one_le_left (by positivity) h2
            _ = (Kμ / M₀.eval 0) * a ^ 3 * β ^ (-2 * α) * Δ := by unfold Δ deltaScale; ring
        have hsm := hw4
        calc 2 * μ * (Nrow.eval a * Cy * P) = 2 * Cy * Nrow.eval a * (μ * P) := by ring
          _ ≤ 2 * Cy * Nrow.eval a * ((Kμ / M₀.eval 0) * A3.eval a * β ^ (-2 * α) * Δ) :=
              mul_le_mul_of_nonneg_left (hμP_Δ.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3_le (by positivity))
                  (Real.rpow_nonneg hβpos.le _)) hΔpos.le)) (by positivity [Nrow.eval_nonneg ha0.le])
          _ = (Nrow.eval a * (2 * Cy * Kμ / M₀.eval 0 * A3.eval a) * β ^ (-2 * α)) * Δ := by ring
          _ ≤ ((1 / 12) * β ^ (-α)) * Δ := mul_le_mul_of_nonneg_right hsm hΔpos.le
          _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
              have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
              linarith [mul_le_mul_of_nonneg_right this hΔpos.le]
      linarith
    rw [hNs_eq]; linarith
  have t5a : |S.psiFn .weak (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
    have hμP_2α : μ * P ≤ Kμ * A3.eval a * β ^ (-2 * α) := by
      have h1 : 2 * α ≤ 1 / ν - 1 := by linarith
      have h2 : β ^ (1 - 1 / ν) ≤ β ^ (-2 * α) := by
        have := hβ_rpow_le (1 / ν - 1) h1
        refine le_trans (le_of_eq ?_) this; congr 1; ring
      calc μ * P ≤ Kμ * a ^ 3 * β ^ (1 - 1 / ν) := hμP
        _ ≤ Kμ * A3.eval a * β ^ (-2 * α) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha3_le hKμ.le) h2 (Real.rpow_nonneg hβpos.le _) (by positivity [A3.eval_nonneg ha0.le])
    have hfac : 2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a ≤
        (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * sp.frakC a := by
      have h1 : 2 * sp.Xstar.eval a ≤ 2 * sp.frakC a := by linarith
      have h2 : 2 * Nrow.eval a + Ng.eval a * Npair.eval a ≤ (2 * Nrow.eval a + Ng.eval a * Npair.eval a) * sp.frakC a :=
        le_mul_of_one_le_right (by positivity [Nrow.eval_nonneg ha0.le, Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le]) hfrak1
      linarith
    have hsm := hw5
    have hsm' : Nrow.eval a * (Kμ * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * β ^ (-2 * α) ≤
        (1 / 12) * β ^ (-α) := by
      have h1 : Nrow.eval a * (Kμ * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) ≤
          Nrow.eval a * (4 * Kμ * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) := by
        have : 0 ≤ Nrow.eval a * (Kμ * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) :=
          by positivity [Nrow.eval_nonneg ha0.le, A3.eval_nonneg ha0.le, Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le]
        linarith
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβpos.le _)).trans hsm
    calc _ ≤ Nrow.eval a * (μ * P) * (2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * Δ := by
            have h5 := h5_Vu_w; linarith
      _ ≤ Nrow.eval a * (Kμ * A3.eval a * β ^ (-2 * α)) *
            ((2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * sp.frakC a) * Δ := by
            refine mul_le_mul_of_nonneg_right ?_ hΔpos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hμP_2α (Nrow.eval_nonneg ha0.le)) hfac
              (by positivity [sp.Xstar.eval_nonneg ha0.le, Nrow.eval_nonneg ha0.le, Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le])
              (by positivity [Nrow.eval_nonneg ha0.le, A3.eval_nonneg ha0.le])
      _ = (Nrow.eval a * (Kμ * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * β ^ (-2 * α)) *
            sp.frakC a * Δ := by ring
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm' (by linarith)) hΔpos.le
  have t6 : |(ys.b * e) * S.psiFn .weak (refFaDotU ν β) (refFaDotV ν β)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
    rw [abs_mul, abs_mul, abs_of_pos he0]
    have hp := (psiFn_abs_le S .weak hprof_m3 hprof_m4).trans
      (mul_le_mul hrow_w hprof_n2 (x2Norm_nonneg _ _ _) (Nrow.eval_nonneg ha0.le))
    have hsm := hw6
    have heP_bd : e * P ≤ (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) := by
      have hΔ' : Δ ≤ M₀.eval a * β ^ (-2 * α) := by
        unfold Δ deltaScale
        have h1 : β ^ (1 - pExp ρ) ≤ β ^ (-2 * α) := by
          have := hβ_rpow_le (pExp ρ - 1) h2α_p
          refine le_trans (le_of_eq ?_) this; congr 1; ring
        exact mul_le_mul_of_nonneg_left h1 (M₀.eval_nonneg ha0.le)
      calc e * P ≤ C_eP * a ^ 2 * Δ / M₀.eval a := heP_le
        _ ≤ C_eP * A3.eval a * (M₀.eval a * β ^ (-2 * α)) / M₀.eval 0 :=
            div_le_div₀ (by positivity [A3.eval_nonneg ha0.le, M₀.eval_nonneg ha0.le])
              (mul_le_mul (mul_le_mul_of_nonneg_left ha2_le hC_eP.le) hΔ' hΔpos.le (by positivity [A3.eval_nonneg ha0.le]))
              hM0_c0 hM0_ge
        _ = (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) := by ring
    calc |ys.b| * e * |S.psiFn .weak _ _|
        ≤ (Ng.eval a * Δ) * e * (Nrow.eval a * (Npair.eval a * P)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb_le he0.le) hp (abs_nonneg _) (by positivity [Ng.eval_nonneg ha0.le])
      _ = Ng.eval a * (Nrow.eval a * Npair.eval a) * (e * P) * Δ := by ring
      _ ≤ Ng.eval a * (Nrow.eval a * Npair.eval a) * ((C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α)) * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heP_bd
            (by positivity [Ng.eval_nonneg ha0.le, Nrow.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le])) hΔpos.le
      _ = (Ng.eval a * (Nrow.eval a * Npair.eval a) * (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α)) * Δ := by ring
      _ ≤ ((1 / 12) * β ^ (-α)) * Δ := mul_le_mul_of_nonneg_right hsm hΔpos.le
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
          have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
          linarith [mul_le_mul_of_nonneg_right this hΔpos.le]
  have h2hs_ε : |2 * hs_d - ε| ≤ 3 := by
    have he12 : e ≤ 1 / 2 := he12
    have t1 := abs_sub (2 * hs_d) ε
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
    linarith [hΔ_le1.2.2, hhs_le, hε_le, h2μ_le_e]
  have t7 : |(ys.b * (2 * hs_d - ε)) * S.psiFn .weak (refFaU ν β) (refFaV ν β)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
    rw [abs_mul, abs_mul]
    have hFa := hpair_Fa_w
    have hμP_2α : μ * P ≤ Kμ * A3.eval a * β ^ (-2 * α) := by
      have h1 : 2 * α ≤ 1 / ν - 1 := by linarith
      have h2 : β ^ (1 - 1 / ν) ≤ β ^ (-2 * α) := by
        have := hβ_rpow_le (1 / ν - 1) h1
        refine le_trans (le_of_eq ?_) this; congr 1; ring
      calc μ * P ≤ Kμ * a ^ 3 * β ^ (1 - 1 / ν) := hμP
        _ ≤ Kμ * A3.eval a * β ^ (-2 * α) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha3_le hKμ.le) h2 (Real.rpow_nonneg hβpos.le _) (by positivity [A3.eval_nonneg ha0.le])
    have hsm := hw7
    calc |ys.b| * |2 * hs_d - ε| * |S.psiFn .weak _ _|
        ≤ (Ng.eval a * Δ) * 3 * (Npair.eval a * μ * P) :=
          mul_le_mul (mul_le_mul hb_le h2hs_ε (abs_nonneg _) (by positivity [Ng.eval_nonneg ha0.le])) hFa (abs_nonneg _) (by positivity [Ng.eval_nonneg ha0.le])
      _ = 3 * Ng.eval a * Npair.eval a * (μ * P) * Δ := by ring
      _ ≤ 3 * Ng.eval a * Npair.eval a * (Kμ * A3.eval a * β ^ (-2 * α)) * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμP_2α (by positivity [Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le])) hΔpos.le
      _ = (Ng.eval a * Npair.eval a * (3 * Kμ * A3.eval a) * β ^ (-2 * α)) * Δ := by ring
      _ ≤ ((1 / 12) * β ^ (-α)) * Δ := mul_le_mul_of_nonneg_right hsm hΔpos.le
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
          have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
          linarith [mul_le_mul_of_nonneg_right this hΔpos.le]
  have t9 : |e * (ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .weak (S.phiU .weak) (S.phiV .weak) +
      ys.modeQ PF ρ χ F T hβ .amp * psiDotFn PF β .weak (S.phiU .amp) (S.phiV .amp))| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
    rw [abs_mul, abs_of_pos he0]
    have h1 : |ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .weak (S.phiU .weak) (S.phiV .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * psiDotFn PF β .weak (S.phiU .amp) (S.phiV .amp)| ≤
        2 * P * Δ * Nrow.eval a ^ 2 := by
      have htri := abs_add_le
        (ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .weak (S.phiU .weak) (S.phiV .weak))
        (ys.modeQ PF ρ χ F T hβ .amp * psiDotFn PF β .weak (S.phiU .amp) (S.phiV .amp))
      rw [abs_mul, abs_mul] at htri
      have hqw : |ys.modeQ PF ρ χ F T hβ .weak| ≤ P * Δ :=
        hT7w.trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hPs_le1 (mul_pos hP0 hΔpos).le).trans_eq (one_mul _))
      have hqa : |ys.modeQ PF ρ χ F T hβ .amp| ≤ P * Δ :=
        hT7a.trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hPamp_le1 (mul_pos hP0 hΔpos).le).trans_eq (one_mul _))
      have hm1 := mul_le_mul hqw (hpsidot_phi_ww) (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul hqa (hpsidot_phi_wa) (abs_nonneg _) (by positivity)
      linarith
    have hsm := hw8
    have heP_bd : e * P ≤ (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) := by
      have hΔ' : Δ ≤ M₀.eval a * β ^ (-2 * α) := by
        unfold Δ deltaScale
        have h1' : β ^ (1 - pExp ρ) ≤ β ^ (-2 * α) := by
          have := hβ_rpow_le (pExp ρ - 1) h2α_p
          refine le_trans (le_of_eq ?_) this; congr 1; ring
        exact mul_le_mul_of_nonneg_left h1' (M₀.eval_nonneg ha0.le)
      calc e * P ≤ C_eP * a ^ 2 * Δ / M₀.eval a := heP_le
        _ ≤ C_eP * A3.eval a * (M₀.eval a * β ^ (-2 * α)) / M₀.eval 0 :=
            div_le_div₀ (by positivity [A3.eval_nonneg ha0.le, M₀.eval_nonneg ha0.le])
              (mul_le_mul (mul_le_mul_of_nonneg_left ha2_le hC_eP.le) hΔ' hΔpos.le (by positivity [A3.eval_nonneg ha0.le]))
              hM0_c0 hM0_ge
        _ = (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) := by ring
    calc e * |_| ≤ e * (2 * P * Δ * Nrow.eval a ^ 2) := mul_le_mul_of_nonneg_left h1 he0.le
      _ = 2 * Nrow.eval a ^ 2 * (e * P) * Δ := by ring
      _ ≤ 2 * Nrow.eval a ^ 2 * ((C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α)) * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heP_bd (by positivity)) hΔpos.le
      _ = (Nrow.eval a ^ 2 * (2 * C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α)) * Δ := by ring
      _ ≤ ((1 / 12) * β ^ (-α)) * Δ := mul_le_mul_of_nonneg_right hsm hΔpos.le
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
          have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
          linarith [mul_le_mul_of_nonneg_right this hΔpos.le]
  have t10 : |e * psiDotFn PF β .weak (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * Δ := by
    rw [abs_mul, abs_of_pos he0]
    have hsm := hw9
    have he_bd : e + (e * P) * Δ ≤ (Ng.eval a + (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a) * β ^ (-2 * α) := by
      have h1 : e ≤ Ng.eval a * β ^ (-2 * α) :=
        he_ng.trans (mul_le_mul_of_nonneg_left (hβ_rpow_le (pExp ρ) (by linarith)) (Ng.eval_nonneg ha0.le))
      have h2 : (e * P) * Δ ≤ (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) := by
        have hΔ' : Δ ≤ M₀.eval a * β ^ (-2 * α) := by
          unfold Δ deltaScale
          have h1' : β ^ (1 - pExp ρ) ≤ β ^ (-2 * α) := by
            have := hβ_rpow_le (pExp ρ - 1) h2α_p
            refine le_trans (le_of_eq ?_) this; congr 1; ring
          exact mul_le_mul_of_nonneg_left h1' (M₀.eval_nonneg ha0.le)
        have heP_bd : e * P ≤ (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) := by
          calc e * P ≤ C_eP * a ^ 2 * Δ / M₀.eval a := heP_le
            _ ≤ C_eP * A3.eval a * (M₀.eval a * β ^ (-2 * α)) / M₀.eval 0 :=
                div_le_div₀ (by positivity [A3.eval_nonneg ha0.le, M₀.eval_nonneg ha0.le])
                  (mul_le_mul (mul_le_mul_of_nonneg_left ha2_le hC_eP.le) hΔ' hΔpos.le (by positivity [A3.eval_nonneg ha0.le]))
                  hM0_c0 hM0_ge
            _ = (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) := by ring
        exact (mul_le_mul_of_nonneg_left hΔ_le1.1 (by positivity)).trans (by rw [mul_one]; exact heP_bd)
      linarith
    calc e * |psiDotFn PF β .weak _ _|
        ≤ e * (Nrow.eval a * (sp.Xstar.eval a * ambientS P Δ)) :=
          mul_le_mul_of_nonneg_left (hpsidot_R_w) he0.le
      _ = Nrow.eval a * sp.Xstar.eval a * (e + (e * P) * Δ) * Δ := by unfold ambientS; ring
      _ ≤ Nrow.eval a * sp.frakC a * ((Ng.eval a + (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a) * β ^ (-2 * α)) * Δ := by
          refine mul_le_mul_of_nonneg_right ?_ hΔpos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hXstar_le (Nrow.eval_nonneg ha0.le)) he_bd
            (by positivity) (by positivity [Nrow.eval_nonneg ha0.le])
      _ = (Nrow.eval a * (Ng.eval a + (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a) * β ^ (-2 * α)) * sp.frakC a * Δ := by ring
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm (by linarith)) hΔpos.le
  -- Assemble all 10 bounds for `.weak` via triangle inequality
  have h10 :
      |c * S.psiFn .weak (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) +
        S.psiFn .weak (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
        S.psiFn .weak (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
        e * S.psiFn .weak (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) +
        S.psiFn .weak (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0) +
        S.psiFn .weak (fun _ => 0) (fun x => ε * ys.yh ν x) +
        (ys.b * e) * S.psiFn .weak (refFaDotU ν β) (refFaDotV ν β) +
        (ys.b * (2 * hs_d - ε)) * S.psiFn .weak (refFaU ν β) (refFaV ν β) +
        S.psiFn .weak (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) +
        e * (ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .weak (S.phiU .weak) (S.phiV .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * psiDotFn PF β .weak (S.phiU .amp) (S.phiV .amp) +
          psiDotFn PF β .weak (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ))| ≤
      |c * S.psiFn .weak (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T))| +
      |S.psiFn .weak (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| +
      |S.psiFn .weak (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| +
      |e * S.psiFn .weak (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
      |S.psiFn .weak (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0)| +
      |S.psiFn .weak (fun _ => 0) (fun x => ε * ys.yh ν x)| +
      |(ys.b * e) * S.psiFn .weak (refFaDotU ν β) (refFaDotV ν β)| +
      |(ys.b * (2 * hs_d - ε)) * S.psiFn .weak (refFaU ν β) (refFaV ν β)| +
      |S.psiFn .weak (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| +
      |e * (ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .weak (S.phiU .weak) (S.phiV .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * psiDotFn PF β .weak (S.phiU .amp) (S.phiV .amp))| +
      |e * psiDotFn PF β .weak (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ)| := by
    have he : e * (ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .weak (S.phiU .weak) (S.phiV .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * psiDotFn PF β .weak (S.phiU .amp) (S.phiV .amp) +
          psiDotFn PF β .weak (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ)) =
        e * (ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .weak (S.phiU .weak) (S.phiV .weak) +
          ys.modeQ PF ρ χ F T hβ .amp * psiDotFn PF β .weak (S.phiU .amp) (S.phiV .amp)) +
        e * psiDotFn PF β .weak (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) := by ring
    rw [he]
    have hgen : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : ℝ,
        |x₁ + x₂ - x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + (x₁₀ + x₁₁)| ≤
        |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| + |x₉| + |x₁₀| + |x₁₁| := by
      intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁
      have s1 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉) (x₁₀ + x₁₁)
      have s2 := abs_add_le x₁₀ x₁₁
      have s3 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅ + x₆ + x₇ + x₈) x₉
      have s4 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅ + x₆ + x₇) x₈
      have s5 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅ + x₆) x₇
      have s6 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅) x₆
      have s7 := abs_add_le (x₁ + x₂ - x₃ + x₄) x₅
      have s8 := abs_add_le (x₁ + x₂ - x₃) x₄
      have s9 := abs_sub (x₁ + x₂) x₃
      have s10 := abs_add_le x₁ x₂
      linarith
    exact hgen _ _ _ _ _ _ _ _ _ _ _
  have hnn : 0 ≤ β ^ (-α) * sp.frakC a * Δ := by positivity
  have hRHS : (Ns.eval a * a ^ 2 / M₀.eval a + β ^ (-α) * sp.frakC a) * Δ =
      (Ns.eval a * a ^ 2 / M₀.eval a) * Δ + β ^ (-α) * sp.frakC a * Δ := by ring
  change _ ≤ (Ns.eval a * a ^ 2 / M₀.eval a + β ^ (-α) * sp.frakC a) * Δ
  rw [hRHS]; linarith

set_option maxHeartbeats 800000 in
private lemma central_forcing_amp_part {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {M₀ Ng Nrow Npair Nburn Na A3 : PosPoly} {sp : SharpTubeParams}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s s₁ α c_e cB Kμ : ℝ}
    (hp2 : pExp ρ ≤ 2) (hα0 : 0 < α)
    (h2α_p : 2 * α ≤ pExp ρ - 1) (h2α_ν : 2 * α ≤ 1 / ν - pExp ρ) (h2α_half : 2 * α ≤ 1 / 2)
    (hc_e : 0 < c_e) (hcB : 0 < cB) (hKμ : 0 < Kμ)
    (hβ : βmin ≤ y.β s) (hβpos : 0 < y.β s) (hβ1 : 1 ≤ y.β s)
    (ha0 : 0 < refA ν (y.β s)) (ha1 : 1 ≤ refA ν (y.β s))
    (hP0 : 0 < refP ν (y.β s)) (hP1 : 1 ≤ refP ν (y.β s))
    (hPβ : y.β s ≤ refP ν (y.β s)) (hμ0 : 0 < refMu ν (y.β s))
    (hμP : refMu ν (y.β s) * refP ν (y.β s) ≤ 16 * Real.exp 7 * refA ν (y.β s) ^ 3 * (y.β s) ^ (1 - 1 / ν))
    (hKμ_eq : Kμ = 16 * Real.exp 7)
    (hM0_c0 : 0 < M₀.eval 0) (hM0_pos : 0 < M₀.eval (refA ν (y.β s)))
    (hM0_ge : M₀.eval 0 ≤ M₀.eval (refA ν (y.β s)))
    (hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hΔ_le1 : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 ∧
      Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 ∧
      (2 * refA ν (y.β s) + 1) * Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1)
    (hfrak1 : 1 ≤ sp.frakC (refA ν (y.β s)))
    (hCG_le : sp.CG.eval (refA ν (y.β s)) ≤ sp.frakC (refA ν (y.β s)))
    (hXstar_le : sp.Xstar.eval (refA ν (y.β s)) ≤ sp.frakC (refA ν (y.β s)))
    (hh14 : |y.h s| ≤ 1 / 4)
    (he0 : 0 < (y.state s).speedE ν ρ)
    (he_lo : c_e * refA ν (y.β s) * (y.β s) ^ (-pExp ρ) ≤ (y.state s).speedE ν ρ)
    (he12 : (y.state s).speedE ν ρ ≤ 1 / 2)
    (hBΔ_inv : ((y.state s).B ρ * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))⁻¹ ≤ (cB⁻¹ / M₀.eval 0) * (y.β s) ^ (-1 : ℝ))
    (ha3_le : refA ν (y.β s) ^ 3 ≤ A3.eval (refA ν (y.β s)))
    (ha2_le : refA ν (y.β s) ^ 2 ≤ A3.eval (refA ν (y.β s)))
    (hμe_bd : refMu ν (y.β s) / (y.state s).speedE ν ρ ≤ (Kμ / c_e) * refA ν (y.β s) ^ 2 * (y.β s) ^ (-(1 / ν - pExp ρ)))
    (h2μ_le_e : 2 * refMu ν (y.β s) ≤ (y.state s).speedE ν ρ)
    (hb_le : |(y.state s).b| ≤ Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hc_le : |y.cVelOn ν (Icc s₀ s₁) s| ≤ Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hε_le : |(y.state s).eps ν ρ| ≤ (y.state s).speedE ν ρ + 2 * refMu ν (y.β s))
    (hhs_le : |derivWithin y.h (Icc s₀ s₁) s| ≤
      (2 * refA ν (y.β s) + 1) * Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hT7w : |(y.state s).modeQ PF ρ χ F T hβ .weak| ≤
      sp.Ps.recip (refA ν (y.β s)) * refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    (hNa_eq : Na.eval (refA ν (y.β s)) = Nrow.eval (refA ν (y.β s)) ^ 2)
    (hγ_id : psiDotFn PF (y.β s) .amp ((PF.five (y.β s) hβ).phiU .amp) ((PF.five (y.β s) hβ).phiV .amp) =
      -modeGamma PF (y.β s) .amp)
    (hyh_mem : MemLp (fun x => ((y.state s).yh ν x : ℂ)) 2 (ouMeasure (refA ν (y.β s))))
    (hpair_prof1 :
      |(PF.five (y.β s) hβ).psiFn .amp (fun x => refF0U ν (y.β s) x - refSdotU ν (y.β s) x) (fun x => -(refSdotV ν (y.β s) x))| +
      |(PF.five (y.β s) hβ).psiFn .amp (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s))| ≤
        Npair.eval (refA ν (y.β s)) * refMu ν (y.β s) * refP ν (y.β s) ^ 2)
    (hpair_yh : ∀ h : ℝ, |h| ≤ 1 →
      |(PF.five (y.β s) hβ).psiFn .amp (fun _ => 0) (fun x => profW ν (y.β s) x - (calW (y.β s) + 2 * h))| ≤
        Npair.eval (refA ν (y.β s)) * refMu ν (y.β s) * refP ν (y.β s) ^ 2)
    (hpsi_split_a :
      (PF.five (y.β s) hβ).psiFn .amp (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) s) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) s) =
        y.cVelOn ν (Icc s₀ s₁) s * (PF.five (y.β s) hβ).psiFn .amp (dilOp ((y.state s).cutVu ν ρ χ F)) (dilOp ((y.state s).cutVv ν ρ χ T)) +
        (PF.five (y.β s) hβ).psiFn .amp (nonlinExpU ν ρ χ F T (y.state s)) (nonlinExpV ν ρ χ F T (y.state s)) -
        (PF.five (y.β s) hβ).psiFn .amp (nonlinCommU ν ρ χ F T (y.state s)) (nonlinCommV ν ρ χ F T (y.state s)) +
        (y.state s).speedE ν ρ * (PF.five (y.β s) hβ).psiFn .amp (fun x => refF0U ν (y.β s) x - refSdotU ν (y.β s) x) (fun x => -(refSdotV ν (y.β s) x)) +
        (PF.five (y.β s) hβ).psiFn .amp (fun x => -(refMu ν (y.β s) * (y.state s).cutVu ν ρ χ F x)) (fun _ => 0) +
        (PF.five (y.β s) hβ).psiFn .amp (fun _ => 0) (fun x => (y.state s).eps ν ρ * (y.state s).yh ν x) +
        ((y.state s).b * (y.state s).speedE ν ρ) * (PF.five (y.β s) hβ).psiFn .amp (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) +
        ((y.state s).b * (2 * derivWithin y.h (Icc s₀ s₁) s - (y.state s).eps ν ρ)) * (PF.five (y.β s) hβ).psiFn .amp (refFaU ν (y.β s)) (refFaV ν (y.β s)) +
        (PF.five (y.β s) hβ).psiFn .amp (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s))
    (hsum_pair_a :
      ∑ i' ∈ centralModes, (y.state s).modeQ PF ρ χ F T hβ i' *
          psiDotFn PF (y.β s) .amp ((PF.five (y.β s) hβ).phiU i') ((PF.five (y.β s) hβ).phiV i') =
        (y.state s).modeQ PF ρ χ F T hβ .weak *
          psiDotFn PF (y.β s) .amp ((PF.five (y.β s) hβ).phiU .weak) ((PF.five (y.β s) hβ).phiV .weak) +
        (y.state s).modeQ PF ρ χ F T hβ .amp *
          psiDotFn PF (y.β s) .amp ((PF.five (y.β s) hβ).phiU .amp) ((PF.five (y.β s) hβ).phiV .amp))
    (h1_pair_a : |(PF.five (y.β s) hβ).psiFn .amp (dilOp ((y.state s).cutVu ν ρ χ F)) (dilOp ((y.state s).cutVv ν ρ χ T))| ≤
      Npair.eval (refA ν (y.β s)) * refMu ν (y.β s) * refP ν (y.β s) *
        (sp.CG.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)))
    (h2_a : |(PF.five (y.β s) hβ).psiFn .amp (nonlinExpU ν ρ χ F T (y.state s)) (nonlinExpV ν ρ χ F T (y.state s))| ≤
      Npair.eval (refA ν (y.β s)) * refMu ν (y.β s) *
        (Nburn.eval (refA ν (y.β s)) * (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ^ 2 + ((y.state s).B ρ)⁻¹)))
    (h3_comm_a : |(PF.five (y.β s) hβ).psiFn .amp (nonlinCommU ν ρ χ F T (y.state s)) (nonlinCommV ν ρ χ F T (y.state s))| ≤
      Nrow.eval (refA ν (y.β s)) * refP ν (y.β s) ^ (-6 : ℝ))
    (h5_Vu_a : |(PF.five (y.β s) hβ).psiFn .amp (fun x => -(refMu ν (y.β s) * (y.state s).cutVu ν ρ χ F x)) (fun _ => 0)| ≤
      refMu ν (y.β s) * Nrow.eval (refA ν (y.β s)) *
        ((2 * sp.Xstar.eval (refA ν (y.β s)) + 2 * Nrow.eval (refA ν (y.β s)) +
          Ng.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s))) * refP ν (y.β s) *
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)))
    (h8_cut_a : |(PF.five (y.β s) hβ).psiFn .amp (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| ≤
      Nrow.eval (refA ν (y.β s)) * refP ν (y.β s) ^ (-(5 / 2 : ℝ)))
    (hpair_Fa_a : |(PF.five (y.β s) hβ).psiFn .amp (refFaU ν (y.β s)) (refFaV ν (y.β s))| ≤
      Npair.eval (refA ν (y.β s)) * refMu ν (y.β s) * refP ν (y.β s))
    (hpsidot_phi_aw : |psiDotFn PF (y.β s) .amp ((PF.five (y.β s) hβ).phiU .weak) ((PF.five (y.β s) hβ).phiV .weak)| ≤
      Nrow.eval (refA ν (y.β s)) ^ 2)
    (hpsidot_R_a : |psiDotFn PF (y.β s) .amp ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ)| ≤
      Nrow.eval (refA ν (y.β s)) * (sp.Xstar.eval (refA ν (y.β s)) * ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))))
    (ha_sm1 : Ng.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s)) * (Kμ / c_e * A3.eval (refA ν (y.β s))) * M₀.eval (refA ν (y.β s)) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (ha_sm2 : Npair.eval (refA ν (y.β s)) * Nburn.eval (refA ν (y.β s)) * (Kμ / c_e * A3.eval (refA ν (y.β s))) * (M₀.eval (refA ν (y.β s)) + cB⁻¹ / M₀.eval 0) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (ha_sm3 : (c_e * M₀.eval 0)⁻¹ * Nrow.eval (refA ν (y.β s)) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (ha_sm4 : Npair.eval (refA ν (y.β s)) * (4 * Kμ / M₀.eval 0 * A3.eval (refA ν (y.β s))) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (ha_sm5 : Nrow.eval (refA ν (y.β s)) * (2 * Kμ / c_e * A3.eval (refA ν (y.β s))) * (2 + 2 * Nrow.eval (refA ν (y.β s)) + Ng.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s))) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (ha_sm6 : Ng.eval (refA ν (y.β s)) * Npair.eval (refA ν (y.β s)) * (Kμ * (1 + 3 / c_e) * A3.eval (refA ν (y.β s))) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α))
    (ha_sm7 : Nrow.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) + 1) * (y.β s) ^ (-2 * α) ≤ (1 / 12) * (y.β s) ^ (-α)) :
    |uc8ForcingAmpShifted PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤
      (y.state s).speedE ν ρ * refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) *
        (Na.eval (refA ν (y.β s)) * sp.Ps.recip (refA ν (y.β s)) +
          (y.β s) ^ (-α) * sp.frakC (refA ν (y.β s))) := by
  let ys := y.state s
  let β := y.β s
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let B := ys.B ρ
  let e := ys.speedE ν ρ
  let ε := ys.eps ν ρ
  let c := y.cVelOn ν (Icc s₀ s₁) s
  let hs_d := derivWithin y.h (Icc s₀ s₁) s
  let Δ := deltaScale M₀ ρ a β
  let S := PF.five β hβ
  have hβpos : 0 < β := hβpos
  have ha0 : 0 < a := ha0
  have hP0 : 0 < P := hP0
  have hμ0 : 0 < μ := hμ0
  have he0 : 0 < e := he0
  have hΔpos : 0 < Δ := hΔpos
  have hM0_pos : 0 < M₀.eval a := hM0_pos
  have hβ_rpow_le : ∀ r : ℝ, 2 * α ≤ r → β ^ (-r) ≤ β ^ (-2 * α) := fun r hr =>
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  rw [← hKμ_eq] at hμP
  unfold uc8ForcingAmpShifted uc8ForcingCentral
  dsimp only
  rw [hpsi_split_a, hsum_pair_a, hγ_id]
  have hcancel :
      e * (ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .amp (S.phiU .weak) (S.phiV .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * (-modeGamma PF β .amp) +
        psiDotFn PF β .amp (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ)) +
      e * modeGamma PF β .amp * ys.modeQ PF ρ χ F T hβ .amp =
      e * ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .amp (S.phiU .weak) (S.phiV .weak) +
      e * psiDotFn PF β .amp (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) := by ring
  rw [add_assoc, hcancel]
  have hePΔ0 : 0 < e * P * Δ := by positivity
  -- Bound the main term `a9` and the 8 tail pieces
  have a9 : |e * ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .amp (S.phiU .weak) (S.phiV .weak)| ≤
      e * P * Δ * (Na.eval a * sp.Ps.recip a) := by
    rw [abs_mul, abs_mul, abs_of_pos he0]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hT7w he0.le)
      (hpsidot_phi_aw)
      (abs_nonneg _) (mul_nonneg he0.le (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sp.Ps.eval_nonneg ha0.le)) hP0.le) hΔpos.le))
    exact hm.trans_eq (by rw [hNa_eq]; ring)
  have a1 : |c * S.psiFn .amp (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T))| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
    rw [abs_mul]
    have hsm := ha_sm1
    have hμe : μ / e ≤ (Kμ / c_e * A3.eval a) * β ^ (-2 * α) :=
      hμe_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha2_le (by positivity))
        (hβ_rpow_le _ h2α_ν) (Real.rpow_nonneg hβpos.le _) (by positivity [A3.eval_nonneg ha0.le]))
    have hΔM0 : Δ ≤ M₀.eval a := by
      unfold Δ deltaScale
      have h1 : β ^ (1 - pExp ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith)
      exact (mul_le_mul_of_nonneg_left h1 (M₀.eval_nonneg ha0.le)).trans (by rw [mul_one])
    calc |c| * |S.psiFn .amp _ _|
        ≤ (Ng.eval a * Δ) * (Npair.eval a * μ * P * (sp.CG.eval a * Δ)) :=
          mul_le_mul hc_le h1_pair_a (abs_nonneg _) (by positivity [Ng.eval_nonneg ha0.le])
      _ = (Ng.eval a * Npair.eval a * (μ / e) * Δ) * sp.CG.eval a * (e * P * Δ) := by field_simp [he0.ne']
      _ ≤ (Ng.eval a * Npair.eval a * ((Kμ / c_e * A3.eval a) * β ^ (-2 * α)) * M₀.eval a) *
            sp.frakC a * (e * P * Δ) := by
          refine mul_le_mul_of_nonneg_right ?_ hePΔ0.le
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hμe (by positivity [Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le]))
              hΔM0 hΔpos.le (by positivity [Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le, A3.eval_nonneg ha0.le]))
            hCG_le (sp.CG.eval_nonneg ha0.le)
            (by positivity [Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le, A3.eval_nonneg ha0.le, M₀.eval_nonneg ha0.le])
      _ = (Ng.eval a * Npair.eval a * (Kμ / c_e * A3.eval a) * M₀.eval a * β ^ (-2 * α)) *
            sp.frakC a * (e * P * Δ) := by ring
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm (by linarith)) hePΔ0.le
  have a2 : |S.psiFn .amp (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
    have h1 : Δ ^ 2 + B⁻¹ ≤ (M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α) * Δ := by
      have hΔ2 : Δ ^ 2 ≤ M₀.eval a * β ^ (-2 * α) * Δ := by
        have hΔ' : Δ = M₀.eval a * β ^ (-(pExp ρ - 1)) := by
          unfold Δ deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
        have hle := mul_le_mul_of_nonneg_left (hβ_rpow_le _ h2α_p) (M₀.eval_nonneg ha0.le)
        rw [← hΔ'] at hle; rw [sq]
        exact mul_le_mul_of_nonneg_right hle hΔpos.le
      have hB' : B⁻¹ ≤ (cB⁻¹ / M₀.eval 0) * β ^ (-2 * α) * Δ := by
        have h1' : B⁻¹ = (B * Δ)⁻¹ * Δ := by rw [mul_inv]; field_simp [hΔpos.ne']
        rw [h1']
        exact mul_le_mul_of_nonneg_right
          (hBΔ_inv.trans (mul_le_mul_of_nonneg_left (hβ_rpow_le 1 (by linarith)) (by positivity))) hΔpos.le
      linarith
    have hμeP : μ / (e * P) ≤ Kμ / c_e * A3.eval a := by
      have h1' : μ / (e * P) ≤ μ / e := by
        rw [div_mul_eq_div_div]; exact div_le_self (div_nonneg hμ0.le he0.le) hP1
      have h2' : β ^ (-(1 / ν - pExp ρ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith)
      exact h1'.trans (hμe_bd.trans ((mul_le_mul_of_nonneg_left h2' (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left ha2_le (by positivity))))
    have hsm := ha_sm2
    calc _ ≤ Npair.eval a * μ * (Nburn.eval a * ((M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α) * Δ)) :=
          h2_a.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nburn.eval_nonneg ha0.le))
            (by positivity [Npair.eval_nonneg ha0.le]))
      _ = (Npair.eval a * Nburn.eval a * (μ / (e * P)) * (M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α)) * (e * P * Δ) := by
          field_simp [he0.ne', hP0.ne']
      _ ≤ (Npair.eval a * Nburn.eval a * (Kμ / c_e * A3.eval a) * (M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α)) * (e * P * Δ) := by
          refine mul_le_mul_of_nonneg_right ?_ hePΔ0.le
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity [M₀.eval_nonneg ha0.le])) (Real.rpow_nonneg hβpos.le _)
          exact mul_le_mul_of_nonneg_left hμeP (by positivity [Npair.eval_nonneg ha0.le, Nburn.eval_nonneg ha0.le])
      _ ≤ ((1 / 12) * β ^ (-α)) * (e * P * Δ) := mul_le_mul_of_nonneg_right hsm hePΔ0.le
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
          have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
          linarith [mul_le_mul_of_nonneg_right this hePΔ0.le]
  have a3 : |S.psiFn .amp (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| +
      |S.psiFn .amp (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| ≤
      2 * ((1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ)) := by
    have hP52 : P ^ (-6 : ℝ) ≤ P ^ (-(5 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have h52_bd : Nrow.eval a * P ^ (-(5 / 2 : ℝ)) ≤ (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
      have hPβ' : P ^ (-(5 / 2 : ℝ)) ≤ β ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hβpos hPβ (by norm_num)
      have hePΔ_lo : c_e * M₀.eval 0 * β ^ (2 - 2 * pExp ρ) ≤ e * P * Δ := by
        have he' : c_e * β ^ (-pExp ρ) ≤ e :=
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc_e.le ha1) (Real.rpow_nonneg hβpos.le _)).trans he_lo
        have hΔ' : M₀.eval 0 * β ^ (1 - pExp ρ) ≤ Δ :=
          mul_le_mul_of_nonneg_right hM0_ge (Real.rpow_nonneg hβpos.le _)
        have hmul := mul_le_mul (mul_le_mul he' hPβ hβpos.le (by positivity)) hΔ' (by positivity) (by positivity)
        refine le_trans (le_of_eq ?_) hmul
        have hp : β ^ (-pExp ρ) * β * β ^ (1 - pExp ρ) = β ^ (2 - 2 * pExp ρ) := by
          conv_lhs => arg 1; arg 2; rw [show β = β ^ (1 : ℝ) from (Real.rpow_one _).symm]
          rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos]; congr 1; ring
        rw [show c_e * β ^ (-pExp ρ) * β * (M₀.eval 0 * β ^ (1 - pExp ρ)) =
          c_e * M₀.eval 0 * (β ^ (-pExp ρ) * β * β ^ (1 - pExp ρ)) by ring, hp]
      have hratio : β ^ (-(5 / 2 : ℝ)) ≤ (c_e * M₀.eval 0)⁻¹ * β ^ (-2 * α) * (e * P * Δ) := by
        have h1 : β ^ (-(5 / 2 : ℝ)) = β ^ (2 * pExp ρ - 9 / 2) * β ^ (2 - 2 * pExp ρ) := by
          rw [← Real.rpow_add hβpos]; congr 1; ring
        have h2 : β ^ (2 * pExp ρ - 9 / 2) ≤ β ^ (-2 * α) := by
          have := hβ_rpow_le (9 / 2 - 2 * pExp ρ) (by linarith)
          refine le_trans (le_of_eq ?_) this; congr 1; ring
        have h3 : β ^ (2 - 2 * pExp ρ) ≤ (c_e * M₀.eval 0)⁻¹ * (e * P * Δ) := by
          rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]; exact hePΔ_lo
        rw [h1]
        exact (mul_le_mul h2 h3 (Real.rpow_nonneg hβpos.le _) (Real.rpow_nonneg hβpos.le _)).trans_eq (by ring)
      have hsm := ha_sm3
      calc Nrow.eval a * P ^ (-(5 / 2 : ℝ))
          ≤ Nrow.eval a * ((c_e * M₀.eval 0)⁻¹ * β ^ (-2 * α) * (e * P * Δ)) :=
            mul_le_mul_of_nonneg_left (hPβ'.trans hratio) (Nrow.eval_nonneg ha0.le)
        _ = ((c_e * M₀.eval 0)⁻¹ * Nrow.eval a * β ^ (-2 * α)) * (e * P * Δ) := by ring
        _ ≤ ((1 / 12) * β ^ (-α)) * (e * P * Δ) := mul_le_mul_of_nonneg_right hsm hePΔ0.le
        _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
            have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
            linarith [mul_le_mul_of_nonneg_right this hePΔ0.le]
    have ha' := (h3_comm_a).trans
      ((mul_le_mul_of_nonneg_left hP52 (Nrow.eval_nonneg ha0.le)).trans h52_bd)
    have hb' := (h8_cut_a).trans h52_bd
    linarith
  have a4_and_a5b : |e * S.psiFn .amp (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
      |S.psiFn .amp (fun _ => 0) (fun x => ε * ys.yh ν x)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
    have h4 : |e * S.psiFn .amp (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| ≤
        e * (Npair.eval a * μ * P ^ 2) := by
      rw [abs_mul, abs_of_pos he0]
      exact mul_le_mul_of_nonneg_left (by linarith [hpair_prof1, abs_nonneg (S.psiFn .amp (refFaDotU ν β) (refFaDotV ν β))]) he0.le
    have h5b : |S.psiFn .amp (fun _ => 0) (fun x => ε * ys.yh ν x)| ≤
        2 * e * (Npair.eval a * μ * P ^ 2) := by
      have hsm : S.psiFn .amp (fun _ => 0) (fun x => ε * ys.yh ν x) =
          ε * S.psiFn .amp (fun _ => 0) (fun x => profW ν β x - (calW β + 2 * y.h s)) := by
        have h0m : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) :=
          (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a)).ae_eq (Eventually.of_forall fun _ => by simp)
        have h1 := psiFn_smul S .amp ε h0m hyh_mem
        have heq0 : (fun _ : ℝ => ε * (0 : ℝ)) = fun _ => 0 := by funext _; ring
        rw [heq0] at h1; exact h1
      rw [hsm, abs_mul]
      have hε2e : |ε| ≤ 2 * e := by linarith [hε_le, h2μ_le_e]
      exact mul_le_mul hε2e (hpair_yh (y.h s) (hh14.trans (by norm_num))) (abs_nonneg _) (by positivity)
    have hμP_Δ : μ * P / Δ ≤ (Kμ / M₀.eval 0) * A3.eval a * β ^ (-2 * α) := by
      have h1 : β ^ (1 - 1 / ν) = β ^ (-(1 / ν - pExp ρ)) * β ^ (1 - pExp ρ) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      have h2 : μ * P ≤ Kμ * A3.eval a * β ^ (-2 * α) * β ^ (1 - pExp ρ) := by
        calc μ * P ≤ Kμ * a ^ 3 * (β ^ (-(1 / ν - pExp ρ)) * β ^ (1 - pExp ρ)) := by rw [← h1]; exact hμP
          _ ≤ Kμ * A3.eval a * (β ^ (-2 * α) * β ^ (1 - pExp ρ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha3_le hKμ.le)
                (mul_le_mul_of_nonneg_right (hβ_rpow_le _ h2α_ν) (Real.rpow_nonneg hβpos.le _))
                (by positivity) (by positivity [A3.eval_nonneg ha0.le])
          _ = Kμ * A3.eval a * β ^ (-2 * α) * β ^ (1 - pExp ρ) := by ring
      unfold Δ deltaScale
      rw [div_le_iff₀ (mul_pos hM0_pos (Real.rpow_pos_of_pos hβpos _))]
      have h3 : 1 ≤ M₀.eval a / M₀.eval 0 := (one_le_div hM0_c0).mpr hM0_ge
      calc μ * P ≤ Kμ * A3.eval a * β ^ (-2 * α) * β ^ (1 - pExp ρ) := h2
        _ ≤ (Kμ * A3.eval a * β ^ (-2 * α) * β ^ (1 - pExp ρ)) * (M₀.eval a / M₀.eval 0) :=
            le_mul_of_one_le_right (by positivity [A3.eval_nonneg ha0.le]) h3
        _ = Kμ / M₀.eval 0 * A3.eval a * β ^ (-2 * α) * (M₀.eval a * β ^ (1 - pExp ρ)) := by ring
    have hsm := ha_sm4
    calc _ ≤ 4 * e * (Npair.eval a * μ * P ^ 2) := by
            have : 0 ≤ e * (Npair.eval a * μ * P ^ 2) := by positivity [Npair.eval_nonneg ha0.le]
            linarith
      _ = (4 * Npair.eval a * (μ * P / Δ)) * (e * P * Δ) := by field_simp [hΔpos.ne']
      _ ≤ (Npair.eval a * (4 * Kμ / M₀.eval 0 * A3.eval a) * β ^ (-2 * α)) * (e * P * Δ) := by
          refine mul_le_mul_of_nonneg_right ?_ hePΔ0.le
          calc 4 * Npair.eval a * (μ * P / Δ)
              ≤ 4 * Npair.eval a * (Kμ / M₀.eval 0 * A3.eval a * β ^ (-2 * α)) :=
                mul_le_mul_of_nonneg_left hμP_Δ (by positivity [Npair.eval_nonneg ha0.le])
            _ = Npair.eval a * (4 * Kμ / M₀.eval 0 * A3.eval a) * β ^ (-2 * α) := by ring
      _ ≤ ((1 / 12) * β ^ (-α)) * (e * P * Δ) := mul_le_mul_of_nonneg_right hsm hePΔ0.le
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
          have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
          linarith [mul_le_mul_of_nonneg_right this hePΔ0.le]
  have a5a : |S.psiFn .amp (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
    have hμe : μ / e ≤ (Kμ / c_e * A3.eval a) * β ^ (-2 * α) :=
      hμe_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha2_le (by positivity))
        (hβ_rpow_le _ h2α_ν) (Real.rpow_nonneg hβpos.le _) (by positivity [A3.eval_nonneg ha0.le]))
    have hfac : 2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a ≤
        (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * sp.frakC a := by
      have h1 : 2 * sp.Xstar.eval a ≤ 2 * sp.frakC a := by linarith
      have h2 : 2 * Nrow.eval a + Ng.eval a * Npair.eval a ≤ (2 * Nrow.eval a + Ng.eval a * Npair.eval a) * sp.frakC a :=
        le_mul_of_one_le_right (by positivity [Nrow.eval_nonneg ha0.le, Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le]) hfrak1
      linarith
    have hsm := ha_sm5
    have hsm' : Nrow.eval a * (Kμ / c_e * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * β ^ (-2 * α) ≤
        (1 / 12) * β ^ (-α) := by
      have h1 : Nrow.eval a * (Kμ / c_e * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) ≤
          Nrow.eval a * (2 * Kμ / c_e * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) := by
        have : 0 ≤ Nrow.eval a * (Kμ / c_e * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) :=
          by positivity [Nrow.eval_nonneg ha0.le, A3.eval_nonneg ha0.le, Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le]
        have e1 : 2 * Kμ / c_e = 2 * (Kμ / c_e) := by ring
        rw [e1]; linarith
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβpos.le _)).trans hsm
    calc _ ≤ Nrow.eval a * (μ / e) * (2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * (e * P * Δ) := by
            have h5 : |S.psiFn .amp (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0)| ≤
                μ * Nrow.eval a * ((2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * P * Δ) := h5_Vu_a
            refine h5.trans_eq ?_; field_simp [he0.ne']
      _ ≤ Nrow.eval a * ((Kμ / c_e * A3.eval a) * β ^ (-2 * α)) *
            ((2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * sp.frakC a) * (e * P * Δ) := by
          refine mul_le_mul_of_nonneg_right ?_ hePΔ0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hμe (Nrow.eval_nonneg ha0.le)) hfac
            (by positivity [sp.Xstar.eval_nonneg ha0.le, Nrow.eval_nonneg ha0.le, Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le])
            (by positivity [Nrow.eval_nonneg ha0.le, A3.eval_nonneg ha0.le])
      _ = (Nrow.eval a * (Kμ / c_e * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * β ^ (-2 * α)) *
            sp.frakC a * (e * P * Δ) := by ring
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm' (by linarith)) hePΔ0.le
  have a6_and_a7 : |(ys.b * e) * S.psiFn .amp (refFaDotU ν β) (refFaDotV ν β)| +
      |(ys.b * (2 * hs_d - ε)) * S.psiFn .amp (refFaU ν β) (refFaV ν β)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
    have h2hs_ε : |2 * hs_d - ε| ≤ 3 := by
      have he12 : e ≤ 1 / 2 := he12
      have t1 := abs_sub (2 * hs_d) ε
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
      linarith [hΔ_le1.2.2, hhs_le, hε_le, h2μ_le_e]
    have hμP_2α : μ * P ≤ Kμ * A3.eval a * β ^ (-2 * α) := by
      have h1 : 2 * α ≤ 1 / ν - 1 := by linarith
      have h2 : β ^ (1 - 1 / ν) ≤ β ^ (-2 * α) := by
        have := hβ_rpow_le (1 / ν - 1) h1
        refine le_trans (le_of_eq ?_) this; congr 1; ring
      calc μ * P ≤ Kμ * a ^ 3 * β ^ (1 - 1 / ν) := hμP
        _ ≤ Kμ * A3.eval a * β ^ (-2 * α) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha3_le hKμ.le) h2 (Real.rpow_nonneg hβpos.le _) (by positivity [A3.eval_nonneg ha0.le])
    have hμe : μ / e ≤ (Kμ / c_e * A3.eval a) * β ^ (-2 * α) :=
      hμe_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha2_le (by positivity))
        (hβ_rpow_le _ h2α_ν) (Real.rpow_nonneg hβpos.le _) (by positivity [A3.eval_nonneg ha0.le]))
    have h6 : |(ys.b * e) * S.psiFn .amp (refFaDotU ν β) (refFaDotV ν β)| ≤
        (Ng.eval a * Npair.eval a * (Kμ * A3.eval a) * β ^ (-2 * α)) * (e * P * Δ) := by
      rw [abs_mul, abs_mul, abs_of_pos he0]
      have hFd : |S.psiFn .amp (refFaDotU ν β) (refFaDotV ν β)| ≤ Npair.eval a * μ * P ^ 2 := by
        linarith [hpair_prof1, abs_nonneg (S.psiFn .amp (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)))]
      calc |ys.b| * e * |S.psiFn .amp _ _|
          ≤ (Ng.eval a * Δ) * e * (Npair.eval a * μ * P ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hb_le he0.le) hFd (abs_nonneg _) (by positivity [Ng.eval_nonneg ha0.le])
        _ = Ng.eval a * Npair.eval a * (μ * P) * (e * P * Δ) := by ring
        _ ≤ (Ng.eval a * Npair.eval a * (Kμ * A3.eval a) * β ^ (-2 * α)) * (e * P * Δ) :=
            mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hμP_2α
              (by positivity [Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le])).trans_eq (by ring)) hePΔ0.le
    have h7 : |(ys.b * (2 * hs_d - ε)) * S.psiFn .amp (refFaU ν β) (refFaV ν β)| ≤
        (Ng.eval a * Npair.eval a * (3 * (Kμ / c_e) * A3.eval a) * β ^ (-2 * α)) * (e * P * Δ) := by
      rw [abs_mul, abs_mul]
      calc |ys.b| * |2 * hs_d - ε| * |S.psiFn .amp _ _|
          ≤ (Ng.eval a * Δ) * 3 * (Npair.eval a * μ * P) :=
            mul_le_mul (mul_le_mul hb_le h2hs_ε (abs_nonneg _) (by positivity [Ng.eval_nonneg ha0.le]))
              (hpair_Fa_a) (abs_nonneg _) (by positivity [Ng.eval_nonneg ha0.le])
        _ = 3 * Ng.eval a * Npair.eval a * (μ / e) * (e * P * Δ) := by field_simp [he0.ne']
        _ ≤ (Ng.eval a * Npair.eval a * (3 * (Kμ / c_e) * A3.eval a) * β ^ (-2 * α)) * (e * P * Δ) :=
            mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hμe
              (by positivity [Ng.eval_nonneg ha0.le, Npair.eval_nonneg ha0.le])).trans_eq (by ring)) hePΔ0.le
    have hsm := ha_sm6
    have hcomb : Ng.eval a * Npair.eval a * (Kμ * A3.eval a) * β ^ (-2 * α) +
        Ng.eval a * Npair.eval a * (3 * (Kμ / c_e) * A3.eval a) * β ^ (-2 * α) =
        Ng.eval a * Npair.eval a * (Kμ * (1 + 3 / c_e) * A3.eval a) * β ^ (-2 * α) := by ring
    calc _ ≤ (Ng.eval a * Npair.eval a * (Kμ * (1 + 3 / c_e) * A3.eval a) * β ^ (-2 * α)) * (e * P * Δ) := by
            rw [← hcomb]; linarith
      _ ≤ ((1 / 12) * β ^ (-α)) * (e * P * Δ) := mul_le_mul_of_nonneg_right hsm hePΔ0.le
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
          have := mul_le_mul_of_nonneg_left hfrak1 (by positivity : (0 : ℝ) ≤ (1 / 12) * β ^ (-α))
          linarith [mul_le_mul_of_nonneg_right this hePΔ0.le]
  have a10 : |e * psiDotFn PF β .amp (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ)| ≤
      (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) := by
    rw [abs_mul, abs_of_pos he0]
    have h1 : P⁻¹ + Δ ≤ (M₀.eval a + 1) * β ^ (-2 * α) := by
      have hPinv : P⁻¹ ≤ β ^ (-2 * α) :=
        (inv_anti₀ hβpos hPβ).trans ((Real.rpow_neg_one β).symm.le.trans (hβ_rpow_le 1 (by linarith)))
      have hΔ' : Δ ≤ M₀.eval a * β ^ (-2 * α) := by
        unfold Δ deltaScale
        have h1' : β ^ (1 - pExp ρ) ≤ β ^ (-2 * α) := by
          have := hβ_rpow_le (pExp ρ - 1) h2α_p
          refine le_trans (le_of_eq ?_) this; congr 1; ring
        exact mul_le_mul_of_nonneg_left h1' (M₀.eval_nonneg ha0.le)
      linarith
    have hsm := ha_sm7
    calc e * |psiDotFn PF β .amp _ _|
        ≤ e * (Nrow.eval a * (sp.Xstar.eval a * ambientS P Δ)) :=
          mul_le_mul_of_nonneg_left (hpsidot_R_a) he0.le
      _ = Nrow.eval a * sp.Xstar.eval a * (P⁻¹ + Δ) * (e * P * Δ) := by unfold ambientS; field_simp [hP0.ne']
      _ ≤ Nrow.eval a * sp.frakC a * ((M₀.eval a + 1) * β ^ (-2 * α)) * (e * P * Δ) := by
          refine mul_le_mul_of_nonneg_right ?_ hePΔ0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hXstar_le (Nrow.eval_nonneg ha0.le)) h1
            (by positivity) (by positivity [Nrow.eval_nonneg ha0.le])
      _ = (Nrow.eval a * (M₀.eval a + 1) * β ^ (-2 * α)) * sp.frakC a * (e * P * Δ) := by ring
      _ ≤ (1 / 12) * β ^ (-α) * sp.frakC a * (e * P * Δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm (by linarith)) hePΔ0.le
  -- Assemble all terms for `.amp`
  have htri :
      |c * S.psiFn .amp (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) +
        S.psiFn .amp (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) -
        S.psiFn .amp (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) +
        e * S.psiFn .amp (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x)) +
        S.psiFn .amp (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0) +
        S.psiFn .amp (fun _ => 0) (fun x => ε * ys.yh ν x) +
        (ys.b * e) * S.psiFn .amp (refFaDotU ν β) (refFaDotV ν β) +
        (ys.b * (2 * hs_d - ε)) * S.psiFn .amp (refFaU ν β) (refFaV ν β) +
        S.psiFn .amp (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) +
        (e * ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .amp (S.phiU .weak) (S.phiV .weak) +
          e * psiDotFn PF β .amp (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ))| ≤
      |c * S.psiFn .amp (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T))| +
      |S.psiFn .amp (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| +
      |S.psiFn .amp (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| +
      |e * S.psiFn .amp (fun x => refF0U ν β x - refSdotU ν β x) (fun x => -(refSdotV ν β x))| +
      |S.psiFn .amp (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0)| +
      |S.psiFn .amp (fun _ => 0) (fun x => ε * ys.yh ν x)| +
      |(ys.b * e) * S.psiFn .amp (refFaDotU ν β) (refFaDotV ν β)| +
      |(ys.b * (2 * hs_d - ε)) * S.psiFn .amp (refFaU ν β) (refFaV ν β)| +
      |S.psiFn .amp (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| +
      |e * ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β .amp (S.phiU .weak) (S.phiV .weak)| +
      |e * psiDotFn PF β .amp (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ)| := by
    have hgen : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : ℝ,
        |x₁ + x₂ - x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + (x₁₀ + x₁₁)| ≤
        |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| + |x₉| + |x₁₀| + |x₁₁| := by
      intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁
      have s1 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉) (x₁₀ + x₁₁)
      have s2 := abs_add_le x₁₀ x₁₁
      have s3 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅ + x₆ + x₇ + x₈) x₉
      have s4 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅ + x₆ + x₇) x₈
      have s5 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅ + x₆) x₇
      have s6 := abs_add_le (x₁ + x₂ - x₃ + x₄ + x₅) x₆
      have s7 := abs_add_le (x₁ + x₂ - x₃ + x₄) x₅
      have s8 := abs_add_le (x₁ + x₂ - x₃) x₄
      have s9 := abs_sub (x₁ + x₂) x₃
      have s10 := abs_add_le x₁ x₂
      linarith
    exact hgen _ _ _ _ _ _ _ _ _ _ _
  have hnn : 0 ≤ β ^ (-α) * sp.frakC a * (e * P * Δ) := by positivity
  have hRHS : e * P * Δ * (Na.eval a * sp.Ps.recip a + β ^ (-α) * sp.frakC a) =
      e * P * Δ * (Na.eval a * sp.Ps.recip a) + β ^ (-α) * sp.frakC a * (e * P * Δ) := by ring
  change _ ≤ e * P * Δ * (Na.eval a * sp.Ps.recip a + β ^ (-α) * sp.frakC a)
  rw [hRHS]; linarith

set_option maxHeartbeats 1200000 in
/-- **Unified central forcing budget** for both `#52 uc8:weak` and `#53 uc8:amp`:
produces polynomials `Ns` (independent of `M₀, Ng, Nδ, Nn, Cstar, S0, Ccap, H', sp`) and
`Na` (independent of `M₀, ..., sp`) and explicit `ϑ β = β ^ (-α)` bounding
`|uc8ForcingCentral ... .weak|` and `|uc8ForcingAmpShifted ...|` at any single time `s ∈ [s₀, s₁]`. -/
lemma central_forcing_terms_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (hrows : Need.centralgraphv4_rows PF) (hpair : Need.uc8_pairings_PF PF C) :
    let α : ℝ := min (pExp ρ - 1) (min (ν⁻¹ - pExp ρ) (1 / 2)) / 2
    0 < α ∧
    ∃ (Ns Na : PosPoly),
      ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
        0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
        ∃ βstar : ℝ, βmin ≤ βstar ∧ 2 ≤ βstar ∧
          ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s s₁ : ℝ),
            ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
            ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
            s ∈ Icc s₀ s₁ → βstar ≤ y.β s →
            ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s₁) s s →
            RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s s →
            CutResSmallOn ν ρ C χ H' F T y (Icc s₀ s₁) s s →
            SharpTubeOn PF ρ C χ M₀ sp F T y (Icc s₀ s₁) s s →
            ∀ hβ : βmin ≤ y.β s,
              let ys := y.state s
              let a := ys.a ν
              let P := ys.P ν
              let e := ys.speedE ν ρ
              let Δ := deltaScale M₀ ρ a (y.β s)
              |uc8ForcingCentral PF ρ χ F T y (Icc s₀ s₁) s hβ .weak| ≤
                (Ns.eval a * a ^ 2 / M₀.eval a + (y.β s) ^ (-α) * sp.frakC a) * Δ ∧
              |uc8ForcingAmpShifted PF ρ χ F T y (Icc s₀ s₁) s hβ| ≤
                e * P * Δ * (Na.eval a * sp.Ps.recip a + (y.β s) ^ (-α) * sp.frakC a) := by
  have hν12 : 1 / 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp2 : pExp ρ ≤ 2 := pExp_le_two hρ
  have hp0 : 0 < pExp ρ := by linarith
  have hinv_eq : ν⁻¹ = 1 / ν := (one_div ν).symm
  let α : ℝ := min (pExp ρ - 1) (min (ν⁻¹ - pExp ρ) (1 / 2)) / 2
  have hα0 : 0 < α := by
    show 0 < min (pExp ρ - 1) (min (ν⁻¹ - pExp ρ) (1 / 2)) / 2
    have h1 : 0 < pExp ρ - 1 := sub_pos.mpr hp1
    have h2 : 0 < ν⁻¹ - pExp ρ := sub_pos.mpr hpν
    positivity
  have h2α_p : 2 * α ≤ pExp ρ - 1 := by
    have : 2 * α = min (pExp ρ - 1) (min (ν⁻¹ - pExp ρ) (1 / 2)) := by simp only [α]; ring
    rw [this]; exact min_le_left _ _
  have h2α_ν : 2 * α ≤ 1 / ν - pExp ρ := by
    have : 2 * α = min (pExp ρ - 1) (min (ν⁻¹ - pExp ρ) (1 / 2)) := by simp only [α]; ring
    rw [this, ← hinv_eq]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have h2α_half : 2 * α ≤ 1 / 2 := by
    have : 2 * α = min (pExp ρ - 1) (min (ν⁻¹ - pExp ρ) (1 / 2)) := by simp only [α]; ring
    rw [this]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  -- Extract `PF, ρ, C`-only polynomials `Nrow, Npair`, constant `Cy`, and speed constant `C_eP`
  obtain ⟨Nrow, βrow, hβrow_min, hrow_stat, _, _, _⟩ := hrows hν23 hν1
  obtain ⟨Npair, βpair, hβpair_min, hpair_all⟩ := hpair hν23 hν1
  obtain ⟨Cy, βyh, hCy0, _, hyh_all⟩ := yh_xNorm_le hν12 hν1
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  have hKp_pos : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  let c_e : ℝ := (1 / 2) * (pExp ρ)⁻¹ * ((ρ : ℝ) * (C.Kminus / 2)) ^ pExp ρ
  let C_eP : ℝ := 16 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  have hc_e : 0 < c_e := by have := C.hKminus_pos; positivity
  have hC_eP : 0 < C_eP := by positivity
  let Ns : PosPoly := (Nrow.mul (Npair.add (PosPoly.const Cy hCy0))).smulPos C_eP hC_eP
  let Na : PosPoly := Nrow.pow 2
  refine ⟨hα0, Ns, Na, fun M₀ Ng Nδ Nn Cstar S0 Ccap H' sp hCs hS0 hCc hH' => ?_⟩
  obtain ⟨_, _, _, βsp, _, hsp⟩ := chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨Nburn, βburn, _, hburn⟩ := burnDensity_xNorm_single hν12 hν1 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCs hS0 hCc
  obtain ⟨βcomm, _, hcomm⟩ := nonlinComm_x2_small hν12 hν1 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' hCs hS0 hCc (by linarith)
  -- Constants & combined `PosPoly`s for absorbing the `O(poly(a) * β^(-2*α))` tails into `β^(-α) * sp.frakC a`
  let cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp_pos) _
  let Kμ : ℝ := 16 * Real.exp 7
  have hKμ : 0 < Kμ := by positivity
  have hM0_c0 : 0 < M₀.eval 0 := M₀.eval_pos le_rfl
  let A1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one -- `1 + a`
  let A3 : PosPoly := A1.pow 3
  -- Thresholds for auxiliary smallness (`Δ ≤ 1`, `cutPoint C.Kin P ≥ 0`, `M₀ * β^(1-p) ≤ 1`, etc.)
  obtain ⟨β_aux1, hβ_aux1⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) one_pos
    ((Ng.add (PosPoly.const 1 one_pos)).mul (M₀.mul (PosPoly.linear 1 2 one_pos (by norm_num))))
  obtain ⟨β_aux2, hβ_aux2⟩ := eventually_poly_rpow_neg_le hν12 hν1 (show 0 < 1 / ν - pExp ρ by linarith)
    (show 0 < c_e / (2 * Kμ) by positivity) A3
  obtain ⟨β_aux3, hβ_aux3⟩ := eventually_poly_rpow_neg_le hν12 hν1 one_pos
    (show 0 < (1 : ℝ) / (|C.Kin| + 2) by positivity) A1
  obtain ⟨β_aux4, hβ_aux4⟩ := eventually_poly_rpow_neg_le hν12 hν1 hp0 (by norm_num : (0 : ℝ) < 1 / 2) Ng
  -- Master tail polynomial `P_tot = P_weak + P_amp` with named components `pw1..pw9`, `pa1..pa7`
  let pw1 : PosPoly := Ng.mul (Npair.mul M₀)
  let pw2 : PosPoly := (Npair.mul Nburn).mul (M₀.add (PosPoly.const (cB⁻¹ / M₀.eval 0) (by positivity)))
  let pw3 : PosPoly := Nrow.smulPos (M₀.eval 0)⁻¹ (inv_pos.mpr hM0_c0)
  let pw4 : PosPoly := Nrow.mul (A3.smulPos (2 * Cy * Kμ / M₀.eval 0) (by positivity))
  let pw5 : PosPoly := Nrow.mul (A3.smulPos (4 * Kμ) (by positivity)) |>.mul
    ((PosPoly.const 2 two_pos).add (Nrow.smulPos 2 two_pos) |>.add (Ng.mul Npair))
  let pw6 : PosPoly := (Ng.mul (Nrow.mul Npair)).mul (A3.smulPos (C_eP / M₀.eval 0) (by positivity)) |>.mul M₀
  let pw7 : PosPoly := (Ng.mul Npair).mul (A3.smulPos (3 * Kμ) (by positivity))
  let pw8 : PosPoly := (Nrow.pow 2).mul (A3.smulPos (2 * C_eP / M₀.eval 0) (by positivity)) |>.mul M₀
  let pw9 : PosPoly := Nrow.mul (Ng.add ((A3.smulPos (C_eP / M₀.eval 0) (by positivity)).mul M₀))
  let pa1 : PosPoly := (Ng.mul Npair).mul (A3.smulPos (Kμ / c_e) (by positivity)) |>.mul M₀
  let pa2 : PosPoly := (Npair.mul Nburn).mul (A3.smulPos (Kμ / c_e) (by positivity)) |>.mul
    (M₀.add (PosPoly.const (cB⁻¹ / M₀.eval 0) (by positivity)))
  let pa3 : PosPoly := Nrow.smulPos ((c_e * M₀.eval 0)⁻¹) (by positivity)
  let pa4 : PosPoly := Npair.mul (A3.smulPos (4 * Kμ / M₀.eval 0) (by positivity))
  let pa5 : PosPoly := Nrow.mul (A3.smulPos (2 * Kμ / c_e) (by positivity)) |>.mul
    ((PosPoly.const 2 two_pos).add (Nrow.smulPos 2 two_pos) |>.add (Ng.mul Npair))
  let pa6 : PosPoly := (Ng.mul Npair).mul (A3.smulPos (Kμ * (1 + 3 / c_e)) (by positivity))
  let pa7 : PosPoly := Nrow.mul (M₀.add (PosPoly.const 1 one_pos))
  let P_weak : PosPoly := (((((((pw1.add pw2).add pw3).add pw4).add pw5).add pw6).add pw7).add pw8).add pw9
  let P_amp : PosPoly := (((((pa1.add pa2).add pa3).add pa4).add pa5).add pa6).add pa7
  let P_tot : PosPoly := P_weak.add P_amp
  obtain ⟨β_tail, hβ_tail⟩ := eventually_poly_rpow_neg_le hν12 hν1 hα0 (by norm_num : (0 : ℝ) < 1 / 12) P_tot
  -- Choose `βstar` above all thresholds
  let βstar : ℝ := max (max (max βmin 2) (max βrow βpair))
    (max (max (max βyh βsc) (max βst βsp))
      (max (max βburn βcomm) (max (max β_aux1 β_aux2) (max (max β_aux3 β_aux4) β_tail))))
  refine ⟨βstar, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs hβs hH1 hH2 hCut hTube hβ => ?_⟩
  -- Unpack all thresholds at `β := y.β s`
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set B := ys.B ρ
  set e := ys.speedE ν ρ
  set ε := ys.eps ν ρ
  set c := y.cVelOn ν (Icc s₀ s₁) s
  set hs_d := derivWithin y.h (Icc s₀ s₁) s
  set Δ := deltaScale M₀ ρ a β
  set S := PF.five β hβ
  have hβ_ys : ys.β = β := rfl
  have ha_ys : ys.a ν = a := rfl
  have hP_ys : ys.P ν = P := rfl
  have hμ_ys : ys.mu ν = μ := rfl
  have hβ2 : 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs
  have hβpos : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  have hL : max (max βmin 2) (max βrow βpair) ≤ β := le_trans (le_max_left _ _) hβs
  have hR : max (max (max βyh βsc) (max βst βsp))
      (max (max βburn βcomm) (max (max β_aux1 β_aux2) (max (max β_aux3 β_aux4) β_tail))) ≤ β := le_trans (le_max_right _ _) hβs
  have hβrow' : βrow ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hβpair' : βpair ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hRL : max (max βyh βsc) (max βst βsp) ≤ β := le_trans (le_max_left _ _) hR
  have hRR : max (max βburn βcomm) (max (max β_aux1 β_aux2) (max (max β_aux3 β_aux4) β_tail)) ≤ β := le_trans (le_max_right _ _) hR
  have hβyh' : βyh ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRL
  have hβsc' : βsc ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRL
  have hβst' : βst ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRL
  have hβsp' : βsp ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRL
  have hβburn' : βburn ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRR
  have hβcomm' : βcomm ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRR
  have hRRR : max (max β_aux1 β_aux2) (max (max β_aux3 β_aux4) β_tail) ≤ β := le_trans (le_max_right _ _) hRR
  have hβaux1' : β_aux1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRRR
  have hβaux2' : β_aux2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRRR
  have hβaux3' : β_aux3 ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hRRR
  have hβaux4' : β_aux4 ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hRRR
  have hβtail' : β_tail ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRRR
  -- Scalar profile & chart-speed facts at `s`
  obtain ⟨ha50, _, _, _, hP8, hPβ, hP2, _, _, hlogP, hμ0, hμP, _, _, _⟩ := hsc β hβsc'
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hM0_pos : 0 < M₀.eval a := M₀.eval_pos ha0.le
  have hM0_ge : M₀.eval 0 ≤ M₀.eval a := M₀.eval_mono le_rfl ha0.le
  have hΔpos : 0 < Δ := mul_pos hM0_pos (Real.rpow_pos_of_pos hβpos _)
  have hfrak1 : 1 ≤ sp.frakC a := one_le_frakC sp ha0.le
  have hCG_le : sp.CG.eval a ≤ sp.frakC a := CG_le_frakC sp ha0.le
  have hXstar_le : sp.Xstar.eval a ≤ sp.frakC a := Xstar_le_frakC sp ha0.le
  have hPs_le1 : sp.Ps.recip a ≤ 1 := recip_le_one_of_coeff0 sp.hPs1 ha0.le
  have hPamp_le1 : sp.Pamp.recip a ≤ 1 := recip_le_one_of_coeff0 sp.hPamp1 ha0.le
  have hs_ss : s ∈ Icc s s := ⟨le_rfl, le_rfl⟩
  obtain ⟨hh14, hAlo, hAhi, hBlo, _, he_lo, _, heP_le⟩ := hsp y (Icc s₀ s₁) s s hH1 s hs_ss hβsp'
  have he0 : 0 < e := lt_of_lt_of_le (mul_pos (mul_pos hc_e ha0) (Real.rpow_pos_of_pos hβpos _)) he_lo
  have hBfac : cB * β ^ pExp ρ ≤ B := by
    refine le_trans ?_ hBlo
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hBfac
  have hBinv : B⁻¹ ≤ cB⁻¹ * β ^ (-pExp ρ) := by
    have := inv_anti₀ (by positivity) hBfac
    refine this.trans_eq ?_
    rw [mul_inv, Real.rpow_neg hβpos.le]
  have hBΔ_inv : (B * Δ)⁻¹ ≤ (cB⁻¹ / M₀.eval 0) * β ^ (-1 : ℝ) := by
    rw [mul_inv]
    have hΔinv : Δ⁻¹ ≤ (M₀.eval 0)⁻¹ * β ^ (pExp ρ - 1) := by
      unfold Δ deltaScale
      rw [mul_inv, ← Real.rpow_neg hβpos.le, show -(1 - pExp ρ) = pExp ρ - 1 by ring]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hM0_c0 hM0_ge) (Real.rpow_nonneg hβpos.le _)
    have hmul := mul_le_mul hBinv hΔinv (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    have hp : β ^ (-pExp ρ) * β ^ (pExp ρ - 1) = β ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hβpos]; congr 1; ring
    rw [show cB⁻¹ * β ^ (-pExp ρ) * ((M₀.eval 0)⁻¹ * β ^ (pExp ρ - 1)) =
      (cB⁻¹ / M₀.eval 0) * (β ^ (-pExp ρ) * β ^ (pExp ρ - 1)) by ring, hp]
  have ha3_le : a ^ 3 ≤ A3.eval a := by
    simp only [A3, A1, PosPoly.eval_pow, PosPoly.eval_linear, one_mul]
    exact pow_le_pow_left₀ ha0.le (by linarith) 3
  have ha2_le : a ^ 2 ≤ A3.eval a := (pow_le_pow_right₀ ha1 (by norm_num : 2 ≤ 3)).trans ha3_le
  have ha_le_A1 : a ≤ A1.eval a := by simp only [A1, PosPoly.eval_linear, one_mul]; linarith
  -- Auxiliary smallness bounds from `β_aux1, β_aux2, β_aux3`
  have hΔ_le1 : Δ ≤ 1 ∧ Ng.eval a * Δ ≤ 1 ∧ (2 * a + 1) * Ng.eval a * Δ ≤ 1 := by
    have h1 := hβ_aux1 β hβaux1'
    simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_linear] at h1
    have hΔ_eq : M₀.eval a * β ^ (-(pExp ρ - 1)) = Δ := by
      unfold Δ deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
    have h2 : (Ng.eval a + 1) * (2 * a + 1) * Δ ≤ 1 := by
      have e1 : (Ng.eval a + 1) * (M₀.eval a * (1 + 2 * a)) * β ^ (-(pExp ρ - 1)) =
          (Ng.eval a + 1) * (2 * a + 1) * (M₀.eval a * β ^ (-(pExp ρ - 1))) := by ring
      rw [e1, hΔ_eq] at h1; exact h1
    have hNg0 : 0 ≤ Ng.eval a := Ng.eval_nonneg ha0.le
    have h1_le_Ng1 : 1 ≤ Ng.eval a + 1 := by linarith
    have h1_le_2a1 : 1 ≤ 2 * a + 1 := by linarith
    have h3 : (2 * a + 1) * Ng.eval a * Δ ≤ (Ng.eval a + 1) * (2 * a + 1) * Δ := by
      have hle : (2 * a + 1) * Ng.eval a ≤ (Ng.eval a + 1) * (2 * a + 1) := by
        have := mul_le_mul_of_nonneg_right (show Ng.eval a ≤ Ng.eval a + 1 by linarith) (show 0 ≤ 2 * a + 1 by linarith)
        linarith
      exact mul_le_mul_of_nonneg_right hle hΔpos.le
    have h4 : Ng.eval a * Δ ≤ (2 * a + 1) * Ng.eval a * Δ := by
      have hle : Ng.eval a ≤ (2 * a + 1) * Ng.eval a := le_mul_of_one_le_left hNg0 h1_le_2a1
      exact mul_le_mul_of_nonneg_right hle hΔpos.le
    have h5 : Δ ≤ (Ng.eval a + 1) * (2 * a + 1) * Δ :=
      le_mul_of_one_le_left hΔpos.le (one_le_mul_of_one_le_of_one_le h1_le_Ng1 h1_le_2a1)
    exact ⟨h5.trans h2, h4.trans (h3.trans h2), h3.trans h2⟩
  have hμ_le_e : μ ≤ Kμ * a ^ 3 * β ^ (-1 / ν) ∧ μ / e ≤ (Kμ / c_e) * a ^ 2 * β ^ (-(1 / ν - pExp ρ)) ∧ 2 * μ ≤ e := by
    have hμ_bd : μ ≤ Kμ * a ^ 3 * β ^ (-1 / ν) := by
      have h1 : μ ≤ μ * P / β := by rw [le_div_iff₀ hβpos]; exact mul_le_mul_of_nonneg_left hPβ hμ0.le
      have h2 := div_le_div_of_nonneg_right hμP hβpos.le
      have h3 : β ^ (1 - 1 / ν) / β = β ^ (-1 / ν) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hβpos]; congr 1; ring
      calc μ ≤ Kμ * a ^ 3 * β ^ (1 - 1 / ν) / β := h1.trans h2
        _ = Kμ * a ^ 3 * (β ^ (1 - 1 / ν) / β) := by ring
        _ = Kμ * a ^ 3 * β ^ (-1 / ν) := by rw [h3]
    have hμe : μ / e ≤ (Kμ / c_e) * a ^ 2 * β ^ (-(1 / ν - pExp ρ)) := by
      have h1 := div_le_div₀ (by positivity) hμ_bd
        (mul_pos (mul_pos hc_e ha0) (Real.rpow_pos_of_pos hβpos _)) he_lo
      refine h1.trans_eq ?_
      have hp' : β ^ (-1 / ν) = β ^ (-(1 / ν - pExp ρ)) * β ^ (-pExp ρ) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      rw [hp']
      field_simp [hc_e.ne', ha0.ne', (Real.rpow_pos_of_pos hβpos _).ne']
    have h2μ : 2 * μ ≤ e := by
      have h1 := hβ_aux2 β hβaux2'
      have h2 : a ^ 2 * β ^ (-(1 / ν - pExp ρ)) ≤ c_e / (2 * Kμ) :=
        (mul_le_mul_of_nonneg_right ha2_le (Real.rpow_nonneg hβpos.le _)).trans h1
      have h3 : μ / e ≤ 1 / 2 := by
        calc μ / e ≤ (Kμ / c_e) * (a ^ 2 * β ^ (-(1 / ν - pExp ρ))) := by linarith
          _ ≤ (Kμ / c_e) * (c_e / (2 * Kμ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 1 / 2 := by field_simp [hc_e.ne', hKμ.ne']
      rw [div_le_iff₀ he0] at h3; linarith
    exact ⟨hμ_bd, hμe, h2μ⟩
  have hcut_nonneg : 0 ≤ cutPoint C.Kin P := by
    unfold cutPoint
    have h1 := hβ_aux3 β hβaux3'
    have h2 : |C.Kin * Real.log P - innerC0| / P ≤ 1 := by
      have hnum : |C.Kin * Real.log P - innerC0| ≤ (|C.Kin| + 2) * A1.eval a := by
        have t1 := abs_sub (C.Kin * Real.log P) innerC0
        have hc0 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩
        rw [abs_mul, abs_of_nonneg (Real.log_nonneg hP1)] at t1
        have hA1 : A1.eval a = 1 + a := by simp only [A1, PosPoly.eval_linear, one_mul]
        rw [hA1]
        have hK1 : |C.Kin| * Real.log P ≤ |C.Kin| * (1 + a) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        linarith
      have hdiv : |C.Kin * Real.log P - innerC0| / P ≤ (|C.Kin| + 2) * (A1.eval a * β ^ (-1 : ℝ)) := by
        have hPinv : P⁻¹ ≤ β ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; exact inv_anti₀ hβpos hPβ
        calc |C.Kin * Real.log P - innerC0| / P = |C.Kin * Real.log P - innerC0| * P⁻¹ := by rw [div_eq_mul_inv]
          _ ≤ ((|C.Kin| + 2) * A1.eval a) * β ^ (-1 : ℝ) :=
              mul_le_mul hnum hPinv (inv_nonneg.mpr hP0.le) (mul_nonneg (by positivity) (A1.eval_nonneg ha0.le))
          _ = (|C.Kin| + 2) * (A1.eval a * β ^ (-1 : ℝ)) := by ring
      calc |C.Kin * Real.log P - innerC0| / P
          ≤ (|C.Kin| + 2) * (1 / (|C.Kin| + 2)) :=
            hdiv.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ = 1 := by field_simp [(show 0 < |C.Kin| + 2 by positivity).ne']
    have h3 : -(1 : ℝ) ≤ (C.Kin * Real.log P - innerC0) / P := by
      have h2' : |(C.Kin * Real.log P - innerC0) / P| ≤ 1 := by rwa [abs_div, abs_of_pos hP0]
      exact (abs_le.mp h2').1
    linarith
  -- Decay-rate comparison helper: `β ^ (-r) ≤ β ^ (-2 * α)` whenever `2 * α ≤ r`, and `P_tot * β^(-α) ≤ 1/12`
  have hβ_rpow_le : ∀ r : ℝ, 2 * α ≤ r → β ^ (-r) ≤ β ^ (-2 * α) := fun r hr =>
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have hβ_2α_split : β ^ (-2 * α) = β ^ (-α) * β ^ (-α) := by
    rw [← Real.rpow_add hβpos]; congr 1; ring
  have htail_le : ∀ Q : PosPoly, Q.eval a ≤ P_tot.eval a → Q.eval a * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    intro Q hQ
    have h1 := hβ_tail β hβtail'
    have h2 : Q.eval a * β ^ (-α) ≤ 1 / 12 :=
      (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hβpos.le _)).trans h1
    rw [hβ_2α_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hβpos.le _)
  -- Extract row, pairing, `yh`, `burnDensity`, `nonlinComm`, `H1`, `CutRes`, `SharpTube` facts at `s`
  obtain ⟨hrow_norm, _, hγ_id, hpsidot⟩ := hrow_stat β hβ hβrow'
  obtain ⟨hpairD, hpair_prof1, hpair_yh, hpair_Fa, hpair_burn, hprof_mem⟩ := hpair_all β hβ hβpair'
  obtain ⟨_, _, hyh_mem0, hyh_xnorm0⟩ := hyh_all β hβyh' (y.h s) (hh14.trans (by norm_num))
  have hyh_mem : MemLp (fun x => (ys.yh ν x : ℂ)) 2 (ouMeasure a) := hyh_mem0
  have hyh_xnorm : xNorm a (ys.yh ν) ≤ Cy * P := hyh_xnorm0
  obtain ⟨_, hburn_mem0, hburn_xnorm0, _⟩ := hburn F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs hβburn' hH1 hH2
  have hburn_mem : MemLp (fun x => (burnDensity ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) := hburn_mem0
  have hburn_xnorm : xNorm a (burnDensity ν ρ χ F T ys) ≤ Nburn.eval a * (Δ ^ 2 + B⁻¹) := hburn_xnorm0
  obtain ⟨_, _, hcommU_mem0, hcommV_mem0, hcomm_x20⟩ := hcomm F₀ T₀ F T τmax y s₀ s s₁ hCtx hs hβcomm' hH1 hH2
  have hcommU_mem : MemLp (fun x => (nonlinCommU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) := hcommU_mem0
  have hcommV_mem : MemLp (fun x => (nonlinCommV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) := hcommV_mem0
  have hcomm_x2 : x2Norm a (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys) ≤ P ^ (-H' - 4) := hcomm_x20
  have hSP := hst β hβst' ν ⟨hν12, hν1.le⟩
  obtain ⟨_, _, hdilVu_m, hdilVv_m, hVu_mem0, hVv_mem0, hdilVu_mem0, hdilVv_mem0, hdiffU_mem0, hdiffV_mem0⟩ :=
    cut_fields_c1_memLp hν0 hχ hCtx hF₀ hT₀ hs hSP ha0
  have hVu_mem : MemLp (fun x => (ys.cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure a) := hVu_mem0
  have hVv_mem : MemLp (fun x => (ys.cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure a) := hVv_mem0
  have hdilVu_mem : MemLp (fun x => (dilOp (ys.cutVu ν ρ χ F) x : ℂ)) 2 (ouMeasure a) := hdilVu_mem0
  have hdilVv_mem : MemLp (fun x => (dilOp (ys.cutVv ν ρ χ T) x : ℂ)) 2 (ouMeasure a) := hdilVv_mem0
  have hdiffU_mem : MemLp (fun x => ((-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
      2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x)) : ℝ) : ℂ)) 2 (ouMeasure a) := hdiffU_mem0
  have hdiffV_mem : MemLp (fun x => ((-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
      2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x) : ℝ) : ℂ)) 2 (ouMeasure a) := hdiffV_mem0
  have hH1s := hH1 s hs_ss
  have hb_le : |ys.b| ≤ Ng.eval a * Δ := by
    have h1 : |ys.b| + |y.h s| + |c| ≤ Ng.eval a * Δ := hH1s.2.2.2.2
    linarith [abs_nonneg (y.h s), abs_nonneg c]
  have hc_le : |c| ≤ Ng.eval a * Δ := by
    have h1 : |ys.b| + |y.h s| + |c| ≤ Ng.eval a * Δ := hH1s.2.2.2.2
    linarith [abs_nonneg ys.b, abs_nonneg (y.h s)]
  have hε_le : |ε| ≤ e + 2 * μ := by
    show |e + ys.A * μ| ≤ e + 2 * μ
    have hA0 : 0 < ys.A := lt_of_lt_of_le (by norm_num) hAlo
    rw [abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_right hAhi hμ0.le; linarith
  have hhs_le : |hs_d| ≤ (2 * a + 1) * Ng.eval a * Δ := by
    have hc_eq : c = 2 * a * ys.b - hs_d := rfl
    have heq : hs_d = 2 * a * ys.b - c := by linarith
    rw [heq]
    have t1 := abs_sub (2 * a * ys.b) c
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * a)] at t1
    have hm := mul_le_mul_of_nonneg_left hb_le (by linarith : 0 ≤ 2 * a)
    linarith
  have hTubes := hTube s hs_ss hβ
  have hT6 : x2Norm a (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) ≤
      sp.Xstar.eval a * ambientS P Δ := hTubes.2.2.2.2.2.2.2.1
  have hT7w : |ys.modeQ PF ρ χ F T hβ .weak| ≤ sp.Ps.recip a * P * Δ := hTubes.2.2.2.2.2.2.2.2.1
  have hT7a : |ys.modeQ PF ρ χ F T hβ .amp| ≤ sp.Pamp.recip a * P * Δ := hTubes.2.2.2.2.2.2.2.2.2.1
  have hT9a := hTubes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT9b := hTubes.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCut_s : prepFnNorm a P C.H C.Jsp C.Kin (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s)
      (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤ P ^ (-H') := hCut s hs_ss
  -- `MemLp` of `nonlinExpU/V`, `cutResU'/V'`, `remRu/Rv`
  obtain ⟨hNexpU_mem, hNexpV_mem, hNexp_eq, hcutResU_mem, hcutResV_mem, hRu_mem, hRv_mem, hVu_norm, hpsi_split⟩ :=
    central_forcing_memLp_and_split PF hχ hβ ha0 hP0 hP1 hΔpos hΔ_le1.1 hPs_le1 hPamp_le1
      hrow_norm hprof_mem hyh_mem hburn_mem hcommU_mem hcommV_mem hVu_mem hVv_mem
      hdilVu_mem hdilVv_mem hdiffU_mem hdiffV_mem hb_le hT6 hT7w hT7a
  -- Shared individual pairing bounds
  have h1_pair := hpairD (dilOp (ys.cutVu ν ρ χ F)) (dilOp (ys.cutVv ν ρ χ T)) (sp.CG.eval a * Δ)
    (mul_nonneg (sp.CG.eval_nonneg ha0.le) hΔpos.le) hdilVu_m hdilVv_m
    (fun x hx => by
      have h9 : |dilOp (ys.cutVu ν ρ χ F) x| ≤ sp.CG.eval a * μ * P * Δ / gwNu a ν x ∧
          |dilOp (ys.cutVv ν ρ χ T) x| ≤ sp.CG.eval a * Δ * (1 + x ^ 2 / gw a x) := hT9a x hx
      refine ⟨h9.1.trans_eq (by ring), h9.2.trans_eq (by ring)⟩)
    (fun x hx => by
      have h9 : |dilOp (ys.cutVu ν ρ χ F) x| + |dilOp (ys.cutVv ν ρ χ T) x| ≤
          sp.CG.eval a * P * Δ * (1 + x) ^ 4 := hT9b x hx
      exact h9.trans_eq (by ring))
  have h2_pair := hpair_burn (R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ)))
  have h2_norm : ‖R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))‖ ≤ Nburn.eval a * (Δ ^ 2 + B⁻¹) := by
    rw [norm_toLpOU_eq_xNorm hburn_mem]; exact hburn_xnorm
  have h2_w : |S.psiFn .weak (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
      Npair.eval a / P * (Nburn.eval a * (Δ ^ 2 + B⁻¹)) := by
    unfold FiveModeData.psiFn; rw [hNexp_eq]
    exact (Complex.abs_re_le_norm _).trans (h2_pair.1.trans (mul_le_mul_of_nonneg_left h2_norm (by positivity [Npair.eval_nonneg ha0.le])))
  have h2_a : |S.psiFn .amp (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
      Npair.eval a * μ * (Nburn.eval a * (Δ ^ 2 + B⁻¹)) := by
    unfold FiveModeData.psiFn; rw [hNexp_eq]
    exact (Complex.abs_re_le_norm _).trans (h2_pair.2.trans (mul_le_mul_of_nonneg_left h2_norm (by positivity [Npair.eval_nonneg ha0.le])))
  have h3_comm : ∀ i ∈ centralModes,
      |S.psiFn i (nonlinCommU ν ρ χ F T ys) (nonlinCommV ν ρ χ F T ys)| ≤ Nrow.eval a * P ^ (-6 : ℝ) := by
    intro i hi
    refine (psiFn_abs_le S i hcommU_mem hcommV_mem).trans ?_
    have hP6 : P ^ (-H' - 4) ≤ P ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    exact mul_le_mul (hrow_norm i hi).1 (hcomm_x2.trans hP6) (x2Norm_nonneg _ _ _) (Nrow.eval_nonneg ha0.le)
  have h5_Vu : ∀ i ∈ centralModes,
      |S.psiFn i (fun x => -(μ * ys.cutVu ν ρ χ F x)) (fun _ => 0)| ≤
        μ * Nrow.eval a * ((2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * P * Δ) := by
    intro i hi
    unfold FiveModeData.psiFn
    have hneg : R10.toLpOU a (fun x => ((-(μ * ys.cutVu ν ρ χ F x) : ℝ) : ℂ)) =
        ((-(μ) : ℝ) : ℂ) • R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ)) := by
      have heq : (fun x => ((-(μ * ys.cutVu ν ρ χ F x) : ℝ) : ℂ)) =
          fun x => (((-μ) * ys.cutVu ν ρ χ F x : ℝ) : ℂ) := by funext x; ring_nf
      rw [heq]; exact toLpOU_smul (-μ) hVu_mem
    rw [hneg, toLpOU_zero]
    have hnorm : ‖((((-(μ) : ℝ) : ℂ) • R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ)), (0 : HSpace a)))‖ =
        μ * ‖R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ))‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hμ0]
    calc |(S.psi i _).re| ≤ ‖S.psi i _‖ := Complex.abs_re_le_norm _
      _ ≤ ‖S.psi i‖ * ‖((((-(μ) : ℝ) : ℂ) • R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ)), (0 : HSpace a)))‖ :=
          (S.psi i).le_opNorm _
      _ = ‖S.psi i‖ * (μ * ‖R10.toLpOU a (fun x => (ys.cutVu ν ρ χ F x : ℂ))‖) := by rw [hnorm]
      _ ≤ Nrow.eval a * (μ * ((2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * P * Δ)) :=
          mul_le_mul (hrow_norm i hi).1 (mul_le_mul_of_nonneg_left hVu_norm hμ0.le) (by positivity) (Nrow.eval_nonneg ha0.le)
      _ = μ * Nrow.eval a * ((2 * sp.Xstar.eval a + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * P * Δ) := by ring
  have h8_cut : ∀ i ∈ centralModes,
      |S.psiFn i (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s)| ≤
        Nrow.eval a * P ^ (-(5 / 2 : ℝ)) := by
    intro i hi
    have hsq : x2Norm a (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤
        P ^ (-(5 / 2 : ℝ)) := by
      have h1 := (sqrt_mul_x2Norm_le_prepFnNorm hP0 hcut_nonneg _ _).trans hCut_s
      have h2 : x2Norm a (y.cutResU' ν ρ χ F T (Icc s₀ s₁) s) (y.cutResV' ν ρ χ F T (Icc s₀ s₁) s) ≤
          P ^ (-H') / √P := (le_div_iff₀' (Real.sqrt_pos.mpr hP0)).mpr h1
      refine h2.trans ?_
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hP0.le, ← Real.rpow_add hP0]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    exact (psiFn_abs_le S i hcutResU_mem hcutResV_mem).trans
      (mul_le_mul (hrow_norm i hi).1 hsq (x2Norm_nonneg _ _ _) (Nrow.eval_nonneg ha0.le))
  -- Row-derivative bounds `|ψ̇_i(φ_{i'})| ≤ Nrow²` and `|ψ̇_i(R)| ≤ Nrow * x2Norm R`
  have hpsidot_phi : ∀ i ∈ centralModes, ∀ i' ∈ centralModes,
      |psiDotFn PF β i (S.phiU i') (S.phiV i')| ≤ Nrow.eval a ^ 2 := by
    intro i hi i' hi'
    obtain ⟨ψd, hψd_n, hψd_eq⟩ := hpsidot i hi
    rw [hψd_eq, (hrow_norm i' hi').2.2]
    calc |ψd (S.phi i' : H2Space a)| ≤ ‖ψd‖ * ‖(S.phi i' : H2Space a)‖ := ψd.le_opNorm _
      _ ≤ Nrow.eval a * Nrow.eval a := mul_le_mul hψd_n (hrow_norm i' hi').2.1 (norm_nonneg _) (Nrow.eval_nonneg ha0.le)
      _ = Nrow.eval a ^ 2 := (sq _).symm
  have hpsidot_R : ∀ i ∈ centralModes,
      |psiDotFn PF β i (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ)| ≤
        Nrow.eval a * (sp.Xstar.eval a * ambientS P Δ) := by
    intro i hi
    obtain ⟨ψd, hψd_n, hψd_eq⟩ := hpsidot i hi
    rw [hψd_eq]
    calc |ψd _| ≤ ‖ψd‖ * ‖(R10.toLpOU a (fun x => (ys.remRu PF ρ χ F T hβ x : ℂ)),
            R10.toLpOU a (fun x => (ys.remRv PF ρ χ F T hβ x : ℂ)))‖ := ψd.le_opNorm _
      _ ≤ Nrow.eval a * (sp.Xstar.eval a * ambientS P Δ) :=
          mul_le_mul hψd_n ((norm_pair_toLpOU_le_x2Norm hRu_mem hRv_mem).trans hT6)
            (norm_nonneg _) (Nrow.eval_nonneg ha0.le)
  have hsum_pair : ∀ i,
      ∑ i' ∈ centralModes, ys.modeQ PF ρ χ F T hβ i' * psiDotFn PF β i (S.phiU i') (S.phiV i') =
        ys.modeQ PF ρ χ F T hβ .weak * psiDotFn PF β i (S.phiU .weak) (S.phiV .weak) +
        ys.modeQ PF ρ χ F T hβ .amp * psiDotFn PF β i (S.phiU .amp) (S.phiV .amp) := by
    intro i; unfold centralModes; exact Finset.sum_pair (by decide)
  have hle_L : ∀ P Q : PosPoly, P.eval a ≤ (P.add Q).eval a := fun P Q => by
    rw [PosPoly.eval_add]; linarith [Q.eval_nonneg ha0.le]
  have hle_R : ∀ P Q : PosPoly, Q.eval a ≤ (P.add Q).eval a := fun P Q => by
    rw [PosPoly.eval_add]; linarith [P.eval_nonneg ha0.le]
  have hPw_le : P_weak.eval a ≤ P_tot.eval a := hle_L P_weak P_amp
  have hPa_le : P_amp.eval a ≤ P_tot.eval a := hle_R P_weak P_amp
  have hpw9_le : pw9.eval a ≤ P_tot.eval a := (hle_R _ _).trans hPw_le
  have hpw8_le : pw8.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans hPw_le)
  have hpw7_le : pw7.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPw_le))
  have hpw6_le : pw6.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPw_le)))
  have hpw5_le : pw5.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPw_le))))
  have hpw4_le : pw4.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPw_le)))))
  have hpw3_le : pw3.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPw_le))))))
  have hpw2_le : pw2.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPw_le)))))))
  have hpw1_le : pw1.eval a ≤ P_tot.eval a := (hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPw_le)))))))
  have hpa7_le : pa7.eval a ≤ P_tot.eval a := (hle_R _ _).trans hPa_le
  have hpa6_le : pa6.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans hPa_le)
  have hpa5_le : pa5.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPa_le))
  have hpa4_le : pa4.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPa_le)))
  have hpa3_le : pa3.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPa_le))))
  have hpa2_le : pa2.eval a ≤ P_tot.eval a := (hle_R _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPa_le)))))
  have hpa1_le : pa1.eval a ≤ P_tot.eval a := (hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans ((hle_L _ _).trans hPa_le)))))
  have hw1 : Ng.eval a * Npair.eval a * M₀.eval a * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw1 hpw1_le; simp only [pw1, PosPoly.eval_mul] at h; linarith
  have hw2 : Npair.eval a * Nburn.eval a * (M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw2 hpw2_le; simp only [pw2, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const] at h; exact h
  have hw3 : (M₀.eval 0)⁻¹ * Nrow.eval a * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw3 hpw3_le; simp only [pw3, PosPoly.eval_smulPos] at h; exact h
  have hw4 : Nrow.eval a * (2 * Cy * Kμ / M₀.eval 0 * A3.eval a) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw4 hpw4_le; simp only [pw4, PosPoly.eval_mul, PosPoly.eval_smulPos] at h; exact h
  have hw5 : Nrow.eval a * (4 * Kμ * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw5 hpw5_le; simp only [pw5, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const] at h; exact h
  have hw6 : Ng.eval a * (Nrow.eval a * Npair.eval a) * (C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw6 hpw6_le; simp only [pw6, PosPoly.eval_mul, PosPoly.eval_smulPos] at h; exact h
  have hw7 : Ng.eval a * Npair.eval a * (3 * Kμ * A3.eval a) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw7 hpw7_le; simp only [pw7, PosPoly.eval_mul, PosPoly.eval_smulPos] at h; exact h
  have hw8 : Nrow.eval a ^ 2 * (2 * C_eP / M₀.eval 0 * A3.eval a) * M₀.eval a * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw8 hpw8_le; simp only [pw8, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_smulPos] at h; exact h
  have hw9 : Nrow.eval a * (Ng.eval a + C_eP / M₀.eval 0 * A3.eval a * M₀.eval a) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pw9 hpw9_le; simp only [pw9, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_smulPos] at h; exact h
  have ha_sm1 : Ng.eval a * Npair.eval a * (Kμ / c_e * A3.eval a) * M₀.eval a * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pa1 hpa1_le; simp only [pa1, PosPoly.eval_mul, PosPoly.eval_smulPos] at h; exact h
  have ha_sm2 : Npair.eval a * Nburn.eval a * (Kμ / c_e * A3.eval a) * (M₀.eval a + cB⁻¹ / M₀.eval 0) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pa2 hpa2_le; simp only [pa2, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const] at h; exact h
  have ha_sm3 : (c_e * M₀.eval 0)⁻¹ * Nrow.eval a * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pa3 hpa3_le; simp only [pa3, PosPoly.eval_smulPos] at h; exact h
  have ha_sm4 : Npair.eval a * (4 * Kμ / M₀.eval 0 * A3.eval a) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pa4 hpa4_le; simp only [pa4, PosPoly.eval_mul, PosPoly.eval_smulPos] at h; exact h
  have ha_sm5 : Nrow.eval a * (2 * Kμ / c_e * A3.eval a) * (2 + 2 * Nrow.eval a + Ng.eval a * Npair.eval a) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pa5 hpa5_le; simp only [pa5, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const] at h; exact h
  have ha_sm6 : Ng.eval a * Npair.eval a * (Kμ * (1 + 3 / c_e) * A3.eval a) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pa6 hpa6_le; simp only [pa6, PosPoly.eval_mul, PosPoly.eval_smulPos] at h; exact h
  have ha_sm7 : Nrow.eval a * (M₀.eval a + 1) * β ^ (-2 * α) ≤ (1 / 12) * β ^ (-α) := by
    have h := htail_le pa7 hpa7_le; simp only [pa7, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const] at h; exact h
  have he12 : e ≤ 1 / 2 := hH1s.2.2.2.1.trans (hβ_aux4 β hβaux4')
  have hNs_eq : Ns.eval a * a ^ 2 / M₀.eval a =
      C_eP * Nrow.eval a * Npair.eval a * a ^ 2 / M₀.eval a + C_eP * Nrow.eval a * Cy * a ^ 2 / M₀.eval a := by
    simp only [Ns, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]; ring
  have hNa_eq : Na.eval a = Nrow.eval a ^ 2 := by simp only [Na, PosPoly.eval_pow]
  refine ⟨?_, ?_⟩
  · exact central_forcing_weak_part PF hp2 hα0 h2α_p h2α_ν h2α_half hcB hKμ hCy0 hC_eP
      hβ hβpos hβ1 ha0 hP0 hP1 hPβ hμ0 hμP rfl hM0_c0 hM0_pos hM0_ge hΔpos hΔ_le1
      hfrak1 hCG_le hXstar_le hPs_le1 hPamp_le1 he0 hBpos heP_le hH1s.2.2.2.1 he12 hBΔ_inv
      ha3_le ha2_le hμ_le_e.2.2 hb_le hc_le hε_le hhs_le hT7w hT7a hNs_eq
      (hrow_norm .weak (by simp [centralModes])).1 hyh_mem hyh_xnorm
      hprof_mem.1 hprof_mem.2.1 hprof_mem.2.2.1 hprof_mem.2.2.2.1
      hprof_mem.2.2.2.2.2.2.2.1 hprof_mem.2.2.2.2.2.2.2.2.1
      (hpsi_split .weak (by simp [centralModes])) (hsum_pair .weak)
      h1_pair.1 h2_w (h3_comm .weak (by simp [centralModes]))
      (h5_Vu .weak (by simp [centralModes])) (h8_cut .weak (by simp [centralModes]))
      (hpair_Fa .weak (by simp [centralModes]))
      (hpsidot_phi .weak (by simp [centralModes]) .weak (by simp [centralModes]))
      (hpsidot_phi .weak (by simp [centralModes]) .amp (by simp [centralModes]))
      (hpsidot_R .weak (by simp [centralModes]))
      hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9
  · exact central_forcing_amp_part PF hp2 hα0 h2α_p h2α_ν h2α_half hc_e hcB hKμ
      hβ hβpos hβ1 ha0 ha1 hP0 hP1 hPβ hμ0 hμP rfl hM0_c0 hM0_pos hM0_ge hΔpos hΔ_le1
      hfrak1 hCG_le hXstar_le hh14 he0 he_lo he12 hBΔ_inv ha3_le ha2_le
      hμ_le_e.2.1 hμ_le_e.2.2 hb_le hc_le hε_le hhs_le hT7w hNa_eq hγ_id
      hyh_mem hpair_prof1 hpair_yh
      (hpsi_split .amp (by simp [centralModes])) (hsum_pair .amp)
      h1_pair.2 h2_a (h3_comm .amp (by simp [centralModes]))
      (h5_Vu .amp (by simp [centralModes])) (h8_cut .amp (by simp [centralModes]))
      (hpair_Fa .amp (by simp [centralModes]))
      (hpsidot_phi .amp (by simp [centralModes]) .weak (by simp [centralModes]))
      (hpsidot_R .amp (by simp [centralModes]))
      ha_sm1 ha_sm2 ha_sm3 ha_sm4 ha_sm5 ha_sm6 ha_sm7

end CentralBarriers

end ThermoBlowup.Dyn.VIIB
