/-
Copyright (c) 2026. All rights reserved.

# Track R (Item 1): Canonical Fixed-Domain Operator Family (`ampparamv4:domain`)

Establishes:
1. `Canon.xMulOp` and `Canon.reactionDerivOp` — the named bounded reaction-derivative operator
   `ℬ_t : 𝒟₀ →L[ℂ] L²(ouMeasure a₀)` realizing `reactionDerivFactor` on ALL of `𝒟₀`, with
   uniqueness (`reactionDerivOp_eq_of_ae`) and the exact operator derivative formula
   `ampparamv4:Ldot` (`LdomDeriv_eq_Ldot`) for every `U ∈ 𝒟₀`.
2. `canon_domain_pert_bundle` — the shared local `C¹` perturbation bundle on `ball β₀ δ` for all
   named fixed-base canonical objects `Canon.Ldom`, `Canon.LdomDeriv`, `Canon.reactionDerivOp`,
   `Canon.Rdom`, `Canon.PiS`, `Canon.PiA`, `Canon.PiC`, `Canon.lamS`, `Canon.lamA`,
   `Canon.phiAdom`, `Canon.ellAdom`.
3. **Headline Theorem `ampparamv4_domain_canon`** (Track R Item 1, `paper.txt` lines 15002–15028):
   all five assertions of Lemma `ampparamv4:domain` for the named `Canon.*` objects, with
   existential binders restricted strictly to `β_min`, the positivity proof `ha₀`, and ball radius `δ`.
-/
import ThermoBlowup.Canon2
import ThermoBlowup.Wave2_W11
import ThermoBlowup.Wave2_W12

open Real MeasureTheory Set Filter Topology Metric Complex
open ThermoBlowup.CentralSp ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Canon

/-! ### Section 1: Named Bounded Reaction-Derivative Operator `Canon.reactionDerivOp` and `ampparamv4:Ldot` -/

section ReactionDerivOp

variable {K K' : ℝ → ℝ → ℝ}

/-- Bounded linear multiplication-by-`x` operator on the second component `𝒟₀ →L[ℂ] L²(m_{a₀})`:
maps `U = (u, v) ∈ 𝒟₀` to `x ↦ x * ouRep ha₀ v x`, bounded via `moment_sq_le_formNormSq_w12`
and `formNormSq_le_graph_sq`. -/
noncomputable def xMulOp {a₀ : ℝ} (ha₀ : 0 < a₀) :
    dom0Submodule ha₀ →L[ℂ] Lp ℂ 2 (ouMeasure a₀) :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        let v : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
        (ouRep_moment_L2 ha₀ v).1.toLp (fun x => (x : ℂ) * ouRep ha₀ v.1 x)
      map_add' := fun w₁ w₂ => by
        let v₁ : ouDomain ha₀ := ⟨(dom0Incl ha₀ w₁).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₁).2).2⟩
        let v₂ : ouDomain ha₀ := ⟨(dom0Incl ha₀ w₂).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₂).2).2⟩
        let v₁₂ : ouDomain ha₀ := ⟨(dom0Incl ha₀ (w₁ + w₂)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w₁ + w₂)).2).2⟩
        have h12 : v₁₂.1 = v₁.1 + v₂.1 := by simp [v₁₂, v₁, v₂]
        apply Lp.ext
        filter_upwards [(ouRep_moment_L2 ha₀ v₁₂).1.coeFn_toLp,
          (ouRep_moment_L2 ha₀ v₁).1.coeFn_toLp,
          (ouRep_moment_L2 ha₀ v₂).1.coeFn_toLp,
          Lp.coeFn_add ((ouRep_moment_L2 ha₀ v₁).1.toLp _) ((ouRep_moment_L2 ha₀ v₂).1.toLp _),
          ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h0 h1 h2 hadd hpos
        change (((ouRep_moment_L2 ha₀ v₁₂).1.toLp _ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
          ((((ouRep_moment_L2 ha₀ v₁).1.toLp _ + (ouRep_moment_L2 ha₀ v₂).1.toLp _) : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
        rw [h0, hadd, Pi.add_apply, h1, h2, h12,
          ouRep_add_of_mem ha₀ (mem_formDomain_of_ouDomain ha₀ v₁) (mem_formDomain_of_ouDomain ha₀ v₂)
            (add_mem_formDomain ha₀ (mem_formDomain_of_ouDomain ha₀ v₁) (mem_formDomain_of_ouDomain ha₀ v₂)) hpos.le]
        ring
      map_smul' := fun c w => by
        let v : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
        let vc : ouDomain ha₀ := ⟨(dom0Incl ha₀ (c • w)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (c • w)).2).2⟩
        have hvc : vc.1 = c • v.1 := by simp [vc, v]
        apply Lp.ext
        filter_upwards [(ouRep_moment_L2 ha₀ vc).1.coeFn_toLp,
          (ouRep_moment_L2 ha₀ v).1.coeFn_toLp,
          Lp.coeFn_smul c ((ouRep_moment_L2 ha₀ v).1.toLp _),
          ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h0 h1 hsm hpos
        rw [RingHom.id_apply]
        change (((ouRep_moment_L2 ha₀ vc).1.toLp _ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
          (((c • (ouRep_moment_L2 ha₀ v).1.toLp _) : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
        rw [h0, hsm, Pi.smul_apply, h1, hvc,
          ouRep_smul_of_mem ha₀ c (mem_formDomain_of_ouDomain ha₀ v)
            (smul_mem_formDomain ha₀ c (mem_formDomain_of_ouDomain ha₀ v)) hpos.le, smul_eq_mul]
        ring }
    (Real.sqrt (8 / a₀ ^ 2 + 2 / a₀)) fun w => by
      let v : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
      change ‖(ouRep_moment_L2 ha₀ v).1.toLp (fun x : ℝ => (x : ℂ) * ouRep ha₀ v.1 x)‖ ≤
        Real.sqrt (8 / a₀ ^ 2 + 2 / a₀) * ‖w‖
      have hsq_eq : ‖(ouRep_moment_L2 ha₀ v).1.toLp (fun x : ℝ => (x : ℂ) * ouRep ha₀ v.1 x)‖ ^ 2 =
          ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ v.1 x‖ ^ 2 * gw a₀ x := by
        rw [norm_sq_eq_integral, integral_congr_ae (by
          filter_upwards [(ouRep_moment_L2 ha₀ v).1.coeFn_toLp] with x hx; rw [hx]),
          integral_ouMeasure_real]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        rw [ouW_eq_gw, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hmom := (moment_sq_le_formNormSq_w12 ha₀ v).2
      have hgr := formNormSq_le_graph_sq ha₀ v
      have hv1 : ‖v.1‖ ≤ ‖w‖ := (norm_snd_le (dom0Incl ha₀ w)).trans (norm_dom0Incl_le ha₀ w)
      have hv2 : ‖ouGen ha₀ v‖ ≤ ‖w‖ := by
        have hg : ouGen ha₀ v = (dom0Gen ha₀ w).2 := (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ w)).symm
        rw [hg]
        exact (norm_snd_le (dom0Gen ha₀ w)).trans (norm_dom0Gen_le ha₀ w)
      have hsq1 : ‖v.1‖ ^ 2 ≤ ‖w‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).mpr hv1
      have hsq2 : ‖ouGen ha₀ v‖ ^ 2 ≤ ‖w‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).mpr hv2
      have hfm_le : formNormSq ha₀ v.1 ≤ 2 * ‖w‖ ^ 2 := by linarith only [hgr, hsq1, hsq2]
      have hnorm_sq : ‖(ouRep_moment_L2 ha₀ v).1.toLp (fun x : ℝ => (x : ℂ) * ouRep ha₀ v.1 x)‖ ^ 2 ≤
          (Real.sqrt (8 / a₀ ^ 2 + 2 / a₀) * ‖w‖) ^ 2 := by
        rw [hsq_eq, mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : (4 / a₀ ^ 2) * formNormSq ha₀ v.1 ≤ (8 / a₀ ^ 2) * ‖w‖ ^ 2 := by
          calc (4 / a₀ ^ 2) * formNormSq ha₀ v.1 ≤ (4 / a₀ ^ 2) * (2 * ‖w‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hfm_le (by positivity)
            _ = (8 / a₀ ^ 2) * ‖w‖ ^ 2 := by ring
        have h2 : (2 / a₀) * ‖v.1‖ ^ 2 ≤ (2 / a₀) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
        linarith only [hmom, h1, h2,
          show (8 / a₀ ^ 2 + 2 / a₀) * ‖w‖ ^ 2 = (8 / a₀ ^ 2) * ‖w‖ ^ 2 + (2 / a₀) * ‖w‖ ^ 2 by ring]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hnorm_sq

lemma xMulOp_ae {a₀ : ℝ} (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    ((xMulOp ha₀ w : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => (x : ℂ) * ouRep ha₀ (dom0Incl ha₀ w).2 x :=
  (ouRep_moment_L2 ha₀ ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩).1.coeFn_toLp

/-- Predicate characterizing the bounded reaction-derivative operator `ℬ_t : 𝒟₀ →L[ℂ] L²(m_{a₀})`
realizing `reactionDerivFactor` on every `U ∈ 𝒟₀`. -/
def IsReactionDerivOp (K K' : ℝ → ℝ → ℝ) (ν β₀ : ℝ) (ha₀ : 0 < Canon.a K K' ν β₀) (t : ℝ)
    (T : dom0Submodule ha₀ →L[ℂ] Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀))) : Prop :=
  ∀ U : dom0Submodule ha₀,
    ((T U : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀))) : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν β₀)]
      reactionDerivFactor K K' ν t (ouRep ha₀ (dom0Incl ha₀ U).1) (ouRep ha₀ (dom0Incl ha₀ U).2)

/-- Named total bounded reaction-derivative operator
`Canon.reactionDerivOp K K' ν β₀ ha₀ t : 𝒟₀ →L[ℂ] L²(m_{a₀})`:
equals the unique continuous linear operator realizing `reactionDerivFactor` on `𝒟₀` whenever
one exists (and `0` otherwise). -/
noncomputable def reactionDerivOp (K K' : ℝ → ℝ → ℝ) (ν β₀ : ℝ) (ha₀ : 0 < Canon.a K K' ν β₀)
    (t : ℝ) : dom0Submodule ha₀ →L[ℂ] Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀)) := by
  classical
  exact if h : ∃ T, IsReactionDerivOp K K' ν β₀ ha₀ t T then h.choose else 0

/-- Uniqueness of `Canon.reactionDerivOp`: any bounded operator `T : 𝒟₀ →L[ℂ] L²(m_{a₀})`
realizing `reactionDerivFactor` on all of `𝒟₀` equals `Canon.reactionDerivOp`. -/
lemma reactionDerivOp_eq_of_ae {ν β₀ t : ℝ} (ha₀ : 0 < Canon.a K K' ν β₀)
    {T : dom0Submodule ha₀ →L[ℂ] Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀))}
    (hT : IsReactionDerivOp K K' ν β₀ ha₀ t T) :
    Canon.reactionDerivOp K K' ν β₀ ha₀ t = T := by
  classical
  have hex : ∃ S, IsReactionDerivOp K K' ν β₀ ha₀ t S := ⟨T, hT⟩
  simp only [Canon.reactionDerivOp, hex, ↓reduceDIte]
  ext1 U
  exact Lp.ext ((hex.choose_spec U).trans (hT U).symm)

set_option maxHeartbeats 1200000 in
/-- Existence, characterization, and **equation `ampparamv4:Ldot`** for `Canon.reactionDerivOp`
at every `t > β_asm` (uniformly for all `U ∈ 𝒟₀`!):
1. `(Canon.reactionDerivOp K K' ν β₀ ha₀ t U) =ᵐ reactionDerivFactor K K' ν t (ouRep U.1) (ouRep U.2)`.
2. `t • Canon.LdomDeriv K K' ν β₀ ha₀ t U = ȧ (-dom0Dil ha₀ U) + μ̇ ((dom0Incl ha₀ U).1, 0) +
    R10.burnSource ν (Canon.prof K K' ν t) (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)`. -/
lemma reactionDerivOp_spec_and_Ldot {ν β_asm β₀ t : ℝ} (hν1 : 1 / 2 ≤ ν) (_hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (hβ_asm : β_asm < t)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β_asm))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β_asm))
    (hE_val : ∀ s ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν s ξ = ProfileC1.refE K K' ν s ξ)
    (hR_val : ∀ s ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν s ξ = ProfileC1.refR K K' ν s ξ)
    (hF_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν t ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun s => ProfileC1.refW K K' ν s ξ) t)
    {ξm : ℝ} (_hξm0 : 0 ≤ ξm)
    (hξm_max : ∀ ξ ≥ 0, ProfileC1.refW K K' ν t ξ ≤ ProfileC1.refW K K' ν t ξm)
    (hWR_deriv : ∀ ξ ≥ 0,
      let P := Real.sqrt (2 * Real.exp (ProfileC1.refW K K' ν t ξm) / ν)
      |t * deriv (fun s => ProfileC1.refW K K' ν s ξ) t| ≤ 1000 * (1 + max 0 (-(innerC0 + P * (ξ - 1)))) ∧
      |t * deriv (fun s => ProfileC1.refR K K' ν s ξ) t| ≤
        51000 * (1 + |innerC0 + P * (ξ - 1)|) * ProfileC1.refR K K' ν t ξ)
    (hE_far : ∀ ξ ≥ 2,
      let P := Real.sqrt (2 * Real.exp (ProfileC1.refW K K' ν t ξm) / ν)
      P ^ 2 / (400 * (1 + ξ) ^ 2) ≤ ProfileC1.refE K K' ν t ξ)
    (hEF_far : ∀ ξ ≥ 2,
      let P := Real.sqrt (2 * Real.exp (ProfileC1.refW K K' ν t ξm) / ν)
      ProfileC1.refE K K' ν t ξ * ProfileC1.refF K K' ν t ξ ≤ Real.exp (-(P / 50)) / (1 + ξ))
    (hprof_t : IsCanonProf K K' ν t (Canon.prof K K' ν t)) :
    IsReactionDerivOp K K' ν β₀ ha₀ t (Canon.reactionDerivOp K K' ν β₀ ha₀ t) ∧
    ∀ U : dom0Submodule ha₀,
      t • Canon.LdomDeriv K K' ν β₀ ha₀ t U =
        ((t * deriv (Canon.a K K' ν) t : ℝ) : ℂ) • (-dom0Dil ha₀ U) +
        ((t * deriv (Canon.mu K K' ν) t : ℝ) : ℂ) • ((dom0Incl ha₀ U).1, 0) +
        R10.burnSource ν (Canon.prof K K' ν t) (Canon.reactionDerivOp K K' ν β₀ ha₀ t U) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let a₀ : ℝ := Canon.a K K' ν β₀
  let P : ℝ := Real.sqrt (2 * Real.exp (ProfileC1.refW K K' ν t ξm) / ν)
  have hP0 : 0 < P := Real.sqrt_pos.mpr (by positivity)
  have hnhds : Ici β_asm ∈ 𝓝 t := Filter.mem_of_superset (Ioi_mem_nhds hβ_asm) Ioi_subset_Ici_self
  have hEd : HasDerivAt (ProfileC1.refEBcf K K' ν) (deriv (ProfileC1.refEBcf K K' ν) t) t :=
    ((hE_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hRd : HasDerivAt (ProfileC1.refRBcf K K' ν) (deriv (ProfileC1.refRBcf K K' ν) t) t :=
    ((hR_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hE_pt : ∀ x : Ici (0 : ℝ),
      deriv (ProfileC1.refEBcf K K' ν) t x =
        ProfileC1.refE K K' ν t x * deriv (fun s => ProfileC1.refW K K' ν s x) t := fun x => by
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ x
    have h1 : HasDerivAt (fun s => ProfileC1.refEBcf K K' ν s x)
        (deriv (ProfileC1.refEBcf K K' ν) t x) t := ev.hasFDerivAt.comp_hasDerivAt t hEd
    have heq : (fun s => ProfileC1.refEBcf K K' ν s x) =ᶠ[𝓝 t]
        (fun s => ProfileC1.refE K K' ν s x) := by
      filter_upwards [hnhds] with s hs; exact hE_val s hs x
    have h2 : HasDerivAt (fun s => ProfileC1.refE K K' ν s x)
        (ProfileC1.refE K K' ν t x * deriv (fun s => ProfileC1.refW K K' ν s x) t) t := by
      unfold ProfileC1.refE; exact (hW_pt x x.2).hasDerivAt.exp
    exact (h1.congr_of_eventuallyEq heq.symm).unique h2
  have hR_pt : ∀ x : Ici (0 : ℝ),
      deriv (ProfileC1.refRBcf K K' ν) t x = deriv (fun s => ProfileC1.refR K K' ν s x) t := fun x => by
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ x
    have h1 : HasDerivAt (fun s => ProfileC1.refRBcf K K' ν s x)
        (deriv (ProfileC1.refRBcf K K' ν) t x) t := ev.hasFDerivAt.comp_hasDerivAt t hRd
    have heq : (fun s => ProfileC1.refRBcf K K' ν s x) =ᶠ[𝓝 t]
        (fun s => ProfileC1.refR K K' ν s x) := by
      filter_upwards [hnhds] with s hs; exact hR_val s hs x
    exact (h1.congr_of_eventuallyEq heq.symm).deriv.symm
  -- Build continuous bounded multipliers `g₁` and `g₂_0` on `ℝ`
  let ι : ℝ → Ici (0 : ℝ) := fun x => ⟨max x 0, le_max_right x 0⟩
  have hι_c : Continuous ι := (continuous_id.max continuous_const).subtype_mk fun x => le_max_right x 0
  have hE_pos_all : ∀ x : ℝ, 0 < ProfileC1.refEBcf K K' ν t (ι x) := fun x => by
    rw [hE_val t hβ_asm.le (ι x)]; exact Real.exp_pos _
  let g₁ : ℝ → ℝ := fun x =>
    t * deriv (ProfileC1.refEBcf K K' ν) t (ι x) / Real.sqrt (ProfileC1.refEBcf K K' ν t (ι x))
  let g₂ : ℝ → ℝ := fun x =>
    ν * (t * deriv (ProfileC1.refRBcf K K' ν) t (ι x)) / Real.sqrt (ProfileC1.refEBcf K K' ν t (ι x))
  let g₂_0 : ℝ → ℝ := fun x => g₂ x / (1 + max x 0)
  have hg₁_c : Continuous g₁ :=
    (continuous_const.mul ((deriv (ProfileC1.refEBcf K K' ν) t).continuous.comp hι_c)).div
      (Real.continuous_sqrt.comp ((ProfileC1.refEBcf K K' ν t).continuous.comp hι_c))
      fun x => (Real.sqrt_pos.mpr (hE_pos_all x)).ne'
  have hg₂_c : Continuous g₂ :=
    (continuous_const.mul (continuous_const.mul ((deriv (ProfileC1.refRBcf K K' ν) t).continuous.comp hι_c))).div
      (Real.continuous_sqrt.comp ((ProfileC1.refEBcf K K' ν t).continuous.comp hι_c))
      fun x => (Real.sqrt_pos.mpr (hE_pos_all x)).ne'
  have hg₂0_c : Continuous g₂_0 :=
    hg₂_c.div (continuous_const.add (continuous_id.max continuous_const))
      fun x => by have := le_max_right x (0 : ℝ); linarith
  have hg₁_eq : ∀ x ≥ 0,
      g₁ x = Real.sqrt (ProfileC1.refE K K' ν t x) * (t * deriv (fun s => ProfileC1.refW K K' ν s x) t) := by
    intro x hx
    have hιx : ι x = ⟨x, hx⟩ := Subtype.ext (max_eq_left hx)
    simp only [g₁, hιx, hE_val t hβ_asm.le ⟨x, hx⟩, hE_pt ⟨x, hx⟩]
    have hEpos : 0 < ProfileC1.refE K K' ν t x := Real.exp_pos _
    have hsq : Real.sqrt (ProfileC1.refE K K' ν t x) * Real.sqrt (ProfileC1.refE K K' ν t x) =
        ProfileC1.refE K K' ν t x := Real.mul_self_sqrt hEpos.le
    have hsr_ne : Real.sqrt (ProfileC1.refE K K' ν t x) ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
    field_simp [hsr_ne]
    rw [Real.sq_sqrt hEpos.le]; ring
  have hg₂_eq : ∀ x ≥ 0,
      g₂ x = Real.sqrt (ProfileC1.refE K K' ν t x) *
        (ProfileC1.refF K K' ν t x * (t * deriv (fun s => ProfileC1.refR K K' ν s x) t / ProfileC1.refR K K' ν t x)) := by
    intro x hx
    have hιx : ι x = ⟨x, hx⟩ := Subtype.ext (max_eq_left hx)
    simp only [g₂, hιx, hE_val t hβ_asm.le ⟨x, hx⟩, hR_pt ⟨x, hx⟩]
    have hEpos : 0 < ProfileC1.refE K K' ν t x := Real.exp_pos _
    have hFpos : 0 < ProfileC1.refF K K' ν t x := hF_pos x hx
    have hsq : Real.sqrt (ProfileC1.refE K K' ν t x) * Real.sqrt (ProfileC1.refE K K' ν t x) =
        ProfileC1.refE K K' ν t x := Real.mul_self_sqrt hEpos.le
    have hRdef : ProfileC1.refR K K' ν t x = 1 / ν * ProfileC1.refE K K' ν t x * ProfileC1.refF K K' ν t x := rfl
    have hsr_ne : Real.sqrt (ProfileC1.refE K K' ν t x) ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
    rw [hRdef]
    field_simp [hν0.ne', hEpos.ne', hFpos.ne', hsr_ne]
    rw [Real.sq_sqrt hEpos.le]
  -- Uniform bound on `g₁`
  let M₁ : ℝ := Real.sqrt (ν / 2) * P * (1000 * (1 + (|innerC0| + P)))
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hg₁_bd : ∀ x : ℝ, |g₁ x| ≤ M₁ := fun x => by
    have hξ0 : 0 ≤ max x 0 := le_max_right x 0
    have heq : g₁ x = g₁ (max x 0) := by simp only [g₁, ι, max_eq_left hξ0]
    rw [heq, hg₁_eq (max x 0) hξ0, abs_mul,
      abs_of_pos (Real.sqrt_pos.mpr (show 0 < ProfileC1.refE K K' ν t (max x 0) from Real.exp_pos _))]
    have hE_le : ProfileC1.refE K K' ν t (max x 0) ≤ ν / 2 * P ^ 2 := by
      have h1 : ProfileC1.refE K K' ν t (max x 0) ≤ Real.exp (ProfileC1.refW K K' ν t ξm) :=
        Real.exp_le_exp.mpr (hξm_max (max x 0) hξ0)
      have h2 : ν / 2 * P ^ 2 = Real.exp (ProfileC1.refW K K' ν t ξm) := by
        simp only [P, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.exp (ProfileC1.refW K K' ν t ξm) / ν)]
        field_simp [hν0.ne']
      linarith only [h1, h2]
    have hsr_le : Real.sqrt (ProfileC1.refE K K' ν t (max x 0)) ≤ Real.sqrt (ν / 2) * P := by
      calc Real.sqrt (ProfileC1.refE K K' ν t (max x 0))
          ≤ Real.sqrt (ν / 2 * P ^ 2) := Real.sqrt_le_sqrt hE_le
        _ = Real.sqrt (ν / 2) * Real.sqrt (P ^ 2) := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (ν / 2) * P := by rw [Real.sqrt_sq hP0.le]
    have hdw_le : |t * deriv (fun s => ProfileC1.refW K K' ν s (max x 0)) t| ≤
        1000 * (1 + (|innerC0| + P)) := by
      have h1 := (hWR_deriv (max x 0) hξ0).1
      have h2 : max 0 (-(innerC0 + P * (max x 0 - 1))) ≤ |innerC0| + P := by
        refine max_le (by positivity) ?_
        have h3 : -innerC0 ≤ |innerC0| := neg_le_abs innerC0
        have h4 : 0 ≤ P * max x 0 := mul_nonneg hP0.le hξ0
        linarith only [h3, h4]
      exact h1.trans (by linarith only [h2])
    exact mul_le_mul hsr_le hdw_le (abs_nonneg _) (by positivity)
  -- Uniform bound on `g₂_0` (splitting `[0, 2]` by compactness and `[2, ∞)` by Step 7)
  obtain ⟨M₂c, hM₂c⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg₂0_c.continuousOn (s := Icc (0 : ℝ) 2))
  let M₂ : ℝ := max (max M₂c 0) ((20 * Real.exp (-(P / 50)) / P) * (51000 * (1 + |innerC0| + P)))
  have hM₂0 : 0 ≤ M₂ := (le_max_right M₂c 0).trans (le_max_left _ _)
  have hg₂0_bd : ∀ x : ℝ, |g₂_0 x| ≤ M₂ := fun x => by
    have hξ0 : 0 ≤ max x 0 := le_max_right x 0
    have heq : g₂_0 x = g₂_0 (max x 0) := by simp only [g₂_0, g₂, ι, max_eq_left hξ0]
    rw [heq]
    set ξ := max x 0
    by_cases hξ2 : ξ ≤ 2
    · have h1 := hM₂c ξ ⟨hξ0, hξ2⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_left M₂c 0).trans (le_max_left _ _))
    · push Not at hξ2
      have h1ξ : 0 < 1 + ξ := by linarith only [hξ0]
      simp only [g₂_0, max_eq_left hξ0]
      rw [hg₂_eq ξ hξ0, abs_div, abs_of_pos h1ξ, abs_mul, abs_mul, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (show 0 < ProfileC1.refE K K' ν t ξ from Real.exp_pos _)),
        abs_of_pos (hF_pos ξ hξ0)]
      have hRpos : 0 < ProfileC1.refR K K' ν t ξ := by
        unfold ProfileC1.refR; exact mul_pos (mul_pos (one_div_pos.mpr hν0) (Real.exp_pos _)) (hF_pos ξ hξ0)
      rw [abs_of_pos hRpos]
      have hsr_lo : P / (20 * (1 + ξ)) ≤ Real.sqrt (ProfileC1.refE K K' ν t ξ) := by
        have h1 : (P / (20 * (1 + ξ))) ^ 2 ≤ ProfileC1.refE K K' ν t ξ := by
          have h2 := hE_far ξ hξ2.le
          have hsq : (P / (20 * (1 + ξ))) ^ 2 = P ^ 2 / (400 * (1 + ξ) ^ 2) := by
            field_simp [h1ξ.ne']; ring
          rwa [hsq]
        calc P / (20 * (1 + ξ)) = Real.sqrt ((P / (20 * (1 + ξ))) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (ProfileC1.refE K K' ν t ξ) := Real.sqrt_le_sqrt h1
      have hsrF_le : Real.sqrt (ProfileC1.refE K K' ν t ξ) * ProfileC1.refF K K' ν t ξ ≤
          20 * Real.exp (-(P / 50)) / P := by
        have hEpos : 0 < ProfileC1.refE K K' ν t ξ := Real.exp_pos _
        have hsq : Real.sqrt (ProfileC1.refE K K' ν t ξ) * Real.sqrt (ProfileC1.refE K K' ν t ξ) =
            ProfileC1.refE K K' ν t ξ := Real.mul_self_sqrt hEpos.le
        have hsr_pos : 0 < Real.sqrt (ProfileC1.refE K K' ν t ξ) := Real.sqrt_pos.mpr hEpos
        have hrew : Real.sqrt (ProfileC1.refE K K' ν t ξ) * ProfileC1.refF K K' ν t ξ =
            (ProfileC1.refE K K' ν t ξ * ProfileC1.refF K K' ν t ξ) /
              Real.sqrt (ProfileC1.refE K K' ν t ξ) := by
          field_simp [hsr_pos.ne']; rw [Real.sq_sqrt hEpos.le]; ring
        rw [hrew]
        calc (ProfileC1.refE K K' ν t ξ * ProfileC1.refF K K' ν t ξ) /
              Real.sqrt (ProfileC1.refE K K' ν t ξ)
            ≤ (Real.exp (-(P / 50)) / (1 + ξ)) / (P / (20 * (1 + ξ))) :=
              div_le_div₀ (by positivity) (hEF_far ξ hξ2.le) (by positivity) hsr_lo
          _ = 20 * Real.exp (-(P / 50)) / P := by field_simp [hP0.ne', h1ξ.ne']
      have hdr_le : |t * deriv (fun s => ProfileC1.refR K K' ν s ξ) t| / ProfileC1.refR K K' ν t ξ ≤
          51000 * (1 + |innerC0| + P) * (1 + ξ) := by
        rw [div_le_iff₀ hRpos]
        have h1 := (hWR_deriv ξ hξ0).2
        have h2 : 1 + |innerC0 + P * (ξ - 1)| ≤ (1 + |innerC0| + P) * (1 + ξ) := by
          have ha1 : |innerC0 + P * (ξ - 1)| ≤ |innerC0| + P * (1 + ξ) := by
            have ht := abs_add_le innerC0 (P * (ξ - 1))
            have h3 : |P * (ξ - 1)| ≤ P * (1 + ξ) := by
              rw [abs_mul, abs_of_pos hP0]
              have h4 : |ξ - 1| ≤ 1 + ξ := abs_le.mpr ⟨by linarith only [hξ0], by linarith only [hξ0]⟩
              exact mul_le_mul_of_nonneg_left h4 hP0.le
            linarith only [ht, h3]
          nlinarith only [ha1, hξ0, hP0, abs_nonneg innerC0]
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [h2]) hRpos.le)
      have hprod : Real.sqrt (ProfileC1.refE K K' ν t ξ) *
          (ProfileC1.refF K K' ν t ξ *
            (|t * deriv (fun s => ProfileC1.refR K K' ν s ξ) t| / ProfileC1.refR K K' ν t ξ)) / (1 + ξ) ≤
          (20 * Real.exp (-(P / 50)) / P) * (51000 * (1 + |innerC0| + P)) := by
        rw [div_le_iff₀ h1ξ, ← mul_assoc]
        calc (Real.sqrt (ProfileC1.refE K K' ν t ξ) * ProfileC1.refF K K' ν t ξ) *
              (|t * deriv (fun s => ProfileC1.refR K K' ν s ξ) t| / ProfileC1.refR K K' ν t ξ)
            ≤ (20 * Real.exp (-(P / 50)) / P) * (51000 * (1 + |innerC0| + P) * (1 + ξ)) :=
              mul_le_mul hsrF_le hdr_le (by positivity) (by positivity)
          _ = (20 * Real.exp (-(P / 50)) / P) * (51000 * (1 + |innerC0| + P)) * (1 + ξ) := by ring
      exact hprod.trans (le_max_right _ _)
  -- Construct the bounded linear operator `T : 𝒟₀ →L[ℂ] L²(m_{a₀})`
  let M₁_op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀) :=
    mulOp g₁ hg₁_c.measurable hM₁0 hg₁_bd
  let M₂_op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀) :=
    mulOp g₂_0 hg₂0_c.measurable hM₂0 hg₂0_bd
  let T : dom0Submodule ha₀ →L[ℂ] Lp ℂ 2 (ouMeasure a₀) :=
    M₁_op.comp ((ContinuousLinearMap.fst ℂ _ _).comp (dom0Incl ha₀)) +
    M₂_op.comp ((ContinuousLinearMap.snd ℂ _ _).comp (dom0Incl ha₀)) +
    M₂_op.comp (xMulOp ha₀)
  have hT_spec : IsReactionDerivOp K K' ν β₀ ha₀ t T := fun U => by
    have hfm1 : (dom0Incl ha₀ U).1 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ U).2).1⟩
    have hfm2 : (dom0Incl ha₀ U).2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ U).2).2⟩
    let A1 := M₁_op (dom0Incl ha₀ U).1
    let A2 := M₂_op (dom0Incl ha₀ U).2
    let A3 := M₂_op (xMulOp ha₀ U)
    filter_upwards [Lp.coeFn_add (A1 + A2) A3, Lp.coeFn_add A1 A2,
      mulOp_ae g₁ hg₁_c.measurable hM₁0 hg₁_bd (dom0Incl ha₀ U).1,
      mulOp_ae g₂_0 hg₂0_c.measurable hM₂0 hg₂0_bd (dom0Incl ha₀ U).2,
      mulOp_ae g₂_0 hg₂0_c.measurable hM₂0 hg₂0_bd (xMulOp ha₀ U),
      xMulOp_ae ha₀ U, (ouRep_spec ha₀ hfm1).2.1, (ouRep_spec ha₀ hfm2).2.1,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x ha12 ha1 hm1 hm2 hm3 hxm hu1 hu2 hpos
    change (((A1 + A2 + A3 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x) = _
    rw [ha12, Pi.add_apply, ha1, Pi.add_apply, hm1, hm2, hm3, hxm, hu1, hu2]
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith only [hpos]
    have hg2_mul : g₂_0 x * (1 + x) = g₂ x := by
      simp only [g₂_0, max_eq_left hpos.le]; exact div_mul_cancel₀ _ h1x
    have hsum2 : (g₂_0 x : ℂ) * ouRep ha₀ (dom0Incl ha₀ U).2 x +
        (g₂_0 x : ℂ) * ((x : ℂ) * ouRep ha₀ (dom0Incl ha₀ U).2 x) =
        (g₂ x : ℂ) * ouRep ha₀ (dom0Incl ha₀ U).2 x := by
      have h1 : (g₂_0 x : ℂ) * (1 + (x : ℂ)) = (g₂ x : ℂ) := by exact_mod_cast hg2_mul
      calc _ = (g₂_0 x : ℂ) * (1 + (x : ℂ)) * ouRep ha₀ (dom0Incl ha₀ U).2 x := by ring
        _ = (g₂ x : ℂ) * ouRep ha₀ (dom0Incl ha₀ U).2 x := by rw [h1]
    rw [add_assoc, hsum2, hg₁_eq x hpos.le, hg₂_eq x hpos.le]
    unfold reactionDerivFactor
    push_cast; ring
  have hB_eq : Canon.reactionDerivOp K K' ν β₀ ha₀ t = T := reactionDerivOp_eq_of_ae ha₀ hT_spec
  have hB_spec : IsReactionDerivOp K K' ν β₀ ha₀ t (Canon.reactionDerivOp K K' ν β₀ ha₀ t) := by
    rw [hB_eq]; exact hT_spec
  refine ⟨hB_spec, fun U => ?_⟩
  have hCr1 : ((R10.burnSource ν (Canon.prof K K' ν t) (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => -((Real.sqrt (ProfileC1.refE K K' ν t x) : ℝ) : ℂ) *
        (Canon.reactionDerivOp K K' ν β₀ ha₀ t U : ℝ → ℂ) x := by
    change ((-((Canon.prof K K' ν t).SE.op (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)) :
        Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀] _
    filter_upwards [Lp.coeFn_neg ((Canon.prof K K' ν t).SE.op (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)),
      (Canon.prof K K' ν t).SE.op_ae (Canon.reactionDerivOp K K' ν β₀ ha₀ t U),
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hneg hop hpos
    rw [hneg, Pi.neg_apply, hop]
    simp only [CoupledProfile.SE, hprof_t.1]
    unfold profE ProfileC1.refE ProfileC1.refW
    rw [max_eq_left hpos.le, neg_mul]
  have hCr2 : ((R10.burnSource ν (Canon.prof K K' ν t) (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)).2 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν t x) : ℝ) : ℂ) *
        (Canon.reactionDerivOp K K' ν β₀ ha₀ t U : ℝ → ℂ) x := by
    change (((((ν : ℂ)⁻¹) • (Canon.prof K K' ν t).SE.op (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)) :
        Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀] _
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹)
        ((Canon.prof K K' ν t).SE.op (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)),
      (Canon.prof K K' ν t).SE.op_ae (Canon.reactionDerivOp K K' ν β₀ ha₀ t U),
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hsm hop hpos
    rw [hsm, Pi.smul_apply, hop, smul_eq_mul]
    simp only [CoupledProfile.SE, hprof_t.1]
    unfold profE ProfileC1.refE ProfileC1.refW
    rw [max_eq_left hpos.le, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
  exact physOpDom_Ldot_eq ha₀ hν0 hβ_asm hE_cd hR_cd hE_val hR_val hF_pos hW_pt U
    (hB_spec U) hCr1 hCr2

end ReactionDerivOp

/-! ### Section 2: Shared Local `C¹` Perturbation Bundle and **Lemma `ampparamv4:domain`** -/

section DomainPertBundle

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- Uniform local `C¹` operator family and exact derivative formula `(ampparamv4:Ldot)` on `ball β₀ 1`
for all `β₀ ≥ β_Ldot`. -/
theorem canon_Ldot_family (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β_Ldot : ℝ, ∀ β₀ ≥ β_Ldot, ∀ ha₀ : 0 < Canon.a K K' ν β₀,
      ContDiffOn ℝ 1 (Canon.a K K' ν) (ball β₀ 1) ∧
      ContDiffOn ℝ 1 (Canon.mu K K' ν) (ball β₀ 1) ∧
      ContDiffOn ℝ 1 (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ 1) ∧
      ∀ t ∈ ball β₀ 1,
        HasDerivAt (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀)
          (Canon.LdomDeriv K K' ν β₀ ha₀ t) t ∧
        IsReactionDerivOp K K' ν β₀ ha₀ t (Canon.reactionDerivOp K K' ν β₀ ha₀ t) ∧
        ∀ U : dom0Submodule ha₀,
          t • Canon.LdomDeriv K K' ν β₀ ha₀ t U =
            ((t * deriv (Canon.a K K' ν) t : ℝ) : ℂ) • (-dom0Dil ha₀ U) +
            ((t * deriv (Canon.mu K K' ν) t : ℝ) : ℂ) • ((dom0Incl ha₀ U).1, 0) +
            R10.burnSource ν (Canon.prof K K' ν t)
              (Canon.reactionDerivOp K K' ν β₀ ha₀ t U) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨hA_cd, hMu_cd, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  refine ⟨max β_st (β_asm + 1) + 1, fun β₀ hβ₀ ha₀ => ?_⟩
  have hsub_asm : ball β₀ 1 ⊆ Ioi β_asm := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h1 := le_max_right β_st (β_asm + 1)
    show β_asm < t
    linarith only [(abs_lt.mp ht).1, hβ₀, h1]
  have hsub_st : ball β₀ 1 ⊆ Ici β_st := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h1 := le_max_left β_st (β_asm + 1)
    show β_st ≤ t
    linarith only [(abs_lt.mp ht).1, hβ₀, h1]
  let Pr₀ := Canon.prof K K' ν β₀
  obtain ⟨hOp_cd, hOp_d⟩ := physOpDom_C1 ha₀ (β₀ := β₀) hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
    hA_cd hMu_cd hE_cd hR_cd
  refine ⟨hA_cd.mono (hsub_asm.trans Ioi_subset_Ici_self),
    hMu_cd.mono (hsub_asm.trans Ioi_subset_Ici_self),
    hOp_cd.mono hsub_asm, fun t ht => ?_⟩
  have ht_asm : β_asm < t := hsub_asm ht
  have ht_st : β_st ≤ t := hsub_st ht
  obtain ⟨_, _, _, _, hF_pos_t, _, _, _, _, _, _, _, hPmax_t, _⟩ := hasm t ht_asm.le
  obtain ⟨ξm, hξm0, hξm_max, _, _, _, _, hWR_t, _, hE_far_t, _, hEF_far_t⟩ := hPmax_t
  obtain ⟨ha_t_ex, hst_t⟩ := hst t ht_st
  obtain ⟨_, hc_t, _⟩ := hst_t ha_t_ex
  have hW_pt_t : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun s => ProfileC1.refW K K' ν s ξ) t := fun ξ hξ =>
    (((hFW_pt ξ hξ).2.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds ht_asm)).differentiableAt one_ne_zero
  have hE_val_all : ∀ s ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν s ξ = ProfileC1.refE K K' ν s ξ :=
    fun s hs ξ => ((hasm s hs).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1
  have hR_val_all : ∀ s ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν s ξ = ProfileC1.refR K K' ν s ξ :=
    fun s hs ξ => ((hasm s hs).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2
  obtain ⟨hB_spec, hLdot_U⟩ := reactionDerivOp_spec_and_Ldot hν1 hν2.le ha₀ ht_asm hE_cd hR_cd
    hE_val_all hR_val_all hF_pos_t hW_pt_t hξm0 hξm_max hWR_t (fun ξ hξ => (hE_far_t ξ hξ).1) hEF_far_t hc_t
  exact ⟨hOp_d t ht_asm, hB_spec, hLdot_U⟩

set_option maxHeartbeats 1200000 in
/-- Static `AmpRowData` existence aligned with `Canon.phiA t` for all large `t`. -/
private lemma canon_ampRow_exists_at (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β_ar : ℝ, ∀ t ≥ β_ar, ∀ ha_t : 0 < Canon.a K K' ν t,
      ∃ (Pr_a : CoupledProfile) (lamA_a : ℝ)
        (φA_a : (ouDomain ha_t).prod (ouDomain ha_t))
        (ψA_a : H2 (Canon.a K K' ν t) →L[ℂ] ℂ)
        (wu_a wv_a : ouDomain ha_t),
        AmpRowData K K' ν N₀ t hν1 hν2 ha_t Pr_a lamA_a φA_a ψA_a wu_a wv_a ∧
        |lamA_a| < 2 * Canon.a K K' ν t * N₀ / kumG (Canon.a K K' ν t / 2) ∧
        (φA_a : H2 (Canon.a K K' ν t)) = (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨β_eqA, heqA⟩ := actualLamA_and_rieszAN0_eq_family hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, _, _, _, _, hamp⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp1⟩ := hamp (1 / 2) (by norm_num)
  refine ⟨max (max β_st β_eqA) β_amp, fun t ht ha_t => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  obtain ⟨⟨ht_st, ht_eqA⟩, ht_amp⟩ := ht
  obtain ⟨_, Pr_a, lamA_a, φA_raw, ψA_a, wu_a, wv_a, _, _, _, hDa, honlyA_a, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _⟩ := hamp1 t ht_amp
  obtain ⟨_, hst_t⟩ := hst t ht_st
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _,
    _, _, _, _,
    _, habsA_t0, hka_t0, _,
    _, _,
    _, _, _, _, _, _,
    hφA_t_eig, hφA_t_0, _,
    _, _, _, _,
    _, _, _, _, _, _, _⟩ := hst_t ha_t
  obtain ⟨_, hN₀_t⟩ := heqA t ht_eqA
  obtain ⟨hSa_tN, hriesz_tN⟩ := hN₀_t ha_t
  let φA_a : (ouDomain ha_t).prod (ouDomain ha_t) := φA_raw
  have hDa' : AmpRowData K K' ν N₀ t hν1 hν2 ha_t Pr_a lamA_a φA_a ψA_a wu_a wv_a := hDa
  have hL_a : coupledLin ha_t hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0) =
      Canon.L K K' ν t hν1 hν2.le ha_t :=
    coupledLin_eq_canonL hν1 hν2.le ha_t hDa'.hPE hDa'.hPμ hDa'.hPF
  have hlt_N : |Canon.lamA K K' ν t| < 2 * Canon.a K K' ν t * N₀ / kumG (Canon.a K K' ν t / 2) :=
    lt_of_lt_of_le habsA_t0 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀ (by positivity))
      (kumG_pos (half_pos ha_t)).le)
  have hlam_eq : Canon.lamA K K' ν t = lamA_a := by
    have hne_c : (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)) ≠ 0 := by
      intro h0; have := hφA_t_0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha_t le_rfl] at this
      exact zero_ne_one this
    have heig_a : coupledOp ha_t hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0)
        (Canon.phiA K K' ν t hν1 hν2.le ha_t) =
        (Canon.lamA K K' ν t : ℂ) • (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _) := by
      change coupledLin ha_t hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0) _ = _
      rw [hL_a]; exact hφA_t_eig
    exact Complex.ofReal_injective (honlyA_a (Canon.phiA K K' ν t hν1 hν2.le ha_t)
      (Canon.lamA K K' ν t : ℂ) hne_c heig_a
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlt_N))
  have hlamA_a_lt : |lamA_a| < 2 * Canon.a K K' ν t * N₀ / kumG (Canon.a K K' ν t / 2) := by
    rw [← hlam_eq]; exact hlt_N
  have hka_tN : Module.finrank ℂ (LinearMap.range
      ((Canon.rieszAN0 K K' ν N₀ t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t) →L[ℂ] H2 (Canon.a K K' ν t)) :
        H2 (Canon.a K K' ν t) →ₗ[ℂ] H2 (Canon.a K K' ν t))) = 1 := by
    rw [hriesz_tN]; exact hka_t0
  have hφA_t_eq : (φA_a : H2 (Canon.a K K' ν t)) = (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _) :=
    ampparamv4_ampCol_unique ha_t hν1 hν2 (res_isResolventOn hν1 hν2.le ha_t)
      (div_pos (by positivity) (kumG_pos (half_pos ha_t))) hSa_tN hka_tN
      (by change Canon.L K K' ν t hν1 hν2.le ha_t φA_a = _; rw [← hL_a]; exact hDa'.hφe)
      hφA_t_eig hDa'.hφ0 hφA_t_0 hlamA_a_lt hlt_N
  exact ⟨Pr_a, lamA_a, φA_a, ψA_a, wu_a, wv_a, hDa', hlamA_a_lt, hφA_t_eq⟩

set_option maxHeartbeats 800000 in
/-- Static base ranks: `rank(rieszC) = 2` and `rank(rieszAN0) = 1` for all large `β₀`. -/
private lemma canon_base_ranks_at (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β_rk : ℝ, ∀ β₀ ≥ β_rk, ∀ ha₀ : 0 < Canon.a K K' ν β₀,
      sphere (0 : ℂ) (1 / 32 * Canon.a K K' ν β₀) ⊆ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀) →
      sphere (0 : ℂ) (2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2)) ⊆
        nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀) →
      Module.finrank ℂ (LinearMap.range
        ((rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) 0 (1 / 32 * Canon.a K K' ν β₀) :
          H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)) :
          H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 2 ∧
      Module.finrank ℂ (LinearMap.range
        ((rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) 0
          (2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2)) :
          H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)) :
          H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨β_cen, Kc, _, hcen⟩ := central_count_family_data hF hν1 hν2 (μ₀ := (1 - ν) / 400)
    (by linarith only [hν2]) le_rfl (ρ := 1 / 32) (by norm_num) le_rfl
  obtain ⟨β_a, hβ_a⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max (Kc + 1) 800))
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  refine ⟨max (max β_cen β_a) β_pk, fun β₀ hβ₀ ha₀ hS0 hSa => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβ₀_cen, hβ₀_a⟩, hβ₀_pk⟩ := hβ₀
  obtain ⟨_, Pr_c, _, _, R_c, _, _, _, hPE_c, hPμ_c, hPF_c, D_c⟩ := hcen β₀ hβ₀_cen
  obtain ⟨_, Pr_pk, R_pk, _, _, _, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    _, _, _, _, _, _, _, _, _, _, _, hka_pk, _, _, _, _, _⟩ := hpk β₀ hβ₀_pk
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  refine ⟨?_, ?_⟩
  · have hL_c := coupledLin_eq_canonL (K := K) (K' := K') hν1 hν2.le ha₀ hPE_c hPμ_c hPF_c
    have hHR_c : IsResolventOn (Canon.L K K' ν β₀ hν1 hν2.le ha₀)
        (nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀)) R_c := by rw [← hL_c]; exact D_c.HR
    rw [rieszP_congr_res HR₀ hHR_c (by positivity) hS0]
    have ha_Kc : Kc < Canon.a K K' ν β₀ := by
      have h1 : max (Kc + 1) 800 ≤ Canon.a K K' ν β₀ := hβ_a β₀ hβ₀_a
      have h2 := le_max_left (Kc + 1) 800
      linarith only [h1, h2]
    exact central_count_two D_c ha_Kc
  · have hL_pk := coupledLin_eq_canonL (K := K) (K' := K') hν1 hν2.le ha₀ hPE_pk hPμ_pk hPF_pk
    have hHR_pk : IsResolventOn (Canon.L K K' ν β₀ hν1 hν2.le ha₀)
        (nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀)) R_pk := by rw [← hL_pk]; exact HR_pk
    rw [rieszP_congr_res HR₀ hHR_pk (div_pos (by positivity) (kumG_pos (half_pos ha₀))).le hSa]
    exact hka_pk

set_option maxHeartbeats 800000 in
/-- Single-circle `CircleIntegrable` + spectral projection characterization for `Canon.Rdom` and
`rieszDom` at a point `t` (opaque to the kernel). -/
private lemma canon_circle_integrable_at {ν β₀ t : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) {z₀ c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz₀ : z₀ ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀))
    {Kt : H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)}
    (hRc : ContinuousOn (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (sphere c r))
    (hsm : ∀ z ∈ sphere c r, ‖relComp (Canon.res K K' ν β₀ hν1 hν2.le ha₀) Kt z₀ z‖ < 1 / 2)
    (hreq : ∀ z ∈ sphere c r, Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z =
      (dom0Lift ha₀ (Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀)
        ((res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀)).comp
        ((1 + (z₀ - z) • Canon.res K K' ν β₀ hν1 hν2.le ha₀ z) *
          Ring.inverse (1 - relComp (Canon.res K K' ν β₀ hν1 hν2.le ha₀) Kt z₀ z))) :
    CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) c r := by
  let H₀ := H2 (Canon.a K K' ν β₀)
  let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
  let R₀_dom : H₀ →L[ℂ] dom0Submodule ha₀ := dom0Lift ha₀ (R₀ z₀) ((res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀)
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  have hu : ∀ z ∈ sphere c r, IsUnit (1 - relComp R₀ Kt z₀ z) := fun z hz =>
    isUnit_one_sub_of_norm_lt_one ((hsm z hz).trans (by norm_num))
  have hcont : ContinuousOn (fun z =>
      R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ Kt z₀ z))) (sphere c r) :=
    ((ContinuousLinearMap.compL ℂ H₀ H₀ (dom0Submodule ha₀) R₀_dom).continuous.comp_continuousOn
      (hGc.mul (inv_relComp_continuousOn hRc hu)))
  exact (hcont.congr fun z hz => hreq z hz).circleIntegrable hr

set_option maxHeartbeats 1200000 in
/-- Single-`t` rank-1 spectral projection bundle (idempotence, eigen-range, commutation, fixing,
rank 1) for a general `Pi : H₀ →L[ℂ] 𝒟₀` matching `R₀_dom ∘ leftPertInt`. -/
private lemma canon_rank1_proj_at {ν β₀ t lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) {z₀ c : ℂ} {r : ℝ} (hr : 0 < r)
    (hz₀ : z₀ ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀))
    (hS : sphere c r ⊆ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀))
    {T : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀)}
    {Kt : H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)}
    {Pi : H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀}
    (hLdom_T : ∀ w, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w = T (dom0ToDom ha₀ w))
    (hK_eq : ∀ g, Kt g =
      T ⟨Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀ g, (res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀ g⟩ -
      Canon.L K K' ν β₀ hν1 hν2.le ha₀
        ⟨Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀ g, (res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀ g⟩)
    (hsub : sphere c r ⊆ {z | z ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀) ∧
      IsUnit (1 - relComp (Canon.res K K' ν β₀ hν1 hν2.le ha₀) Kt z₀ z)})
    (hfr : Module.finrank ℂ (LinearMap.range
      ((rieszP (pertRes (Canon.res K K' ν β₀ hν1 hν2.le ha₀) Kt z₀) c r :
        H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)) :
        H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1)
    (hlam_in : dist (lam : ℂ) c < r)
    (honly : ∀ (w : (ouDomain ha₀).prod (ouDomain ha₀)) (z : ℂ), (w : H2 (Canon.a K K' ν β₀)) ≠ 0 →
      T w = z • (w : H2 (Canon.a K K' ν β₀)) → dist z c < r → z = (lam : ℂ))
    (hPi_eq : Pi = (dom0Lift ha₀ (Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀)
        ((res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀)).comp
      (leftPertInt (fun z => 1 + (z₀ - z) • Canon.res K K' ν β₀ hν1 hν2.le ha₀ z)
        (Canon.res K K' ν β₀ hν1 hν2.le ha₀) Kt z₀ c r)) :
    (∀ g, Pi (dom0Incl ha₀ (Pi g)) = Pi g) ∧
    (∀ g, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Pi g) = (lam : ℂ) • dom0Incl ha₀ (Pi g)) ∧
    (∀ w : dom0Submodule ha₀, Pi (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
      (lam : ℂ) • Pi (dom0Incl ha₀ w)) ∧
    (∀ w : dom0Submodule ha₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w = (lam : ℂ) • dom0Incl ha₀ w →
      Pi (dom0Incl ha₀ w) = w) ∧
    Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp Pi : H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)) :
        H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1 := by
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hU₀ := nonEig_L_isOpen (K := K) (K' := K') hν1 hν2.le ha₀
  have hR₀d := res_differentiableOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hcpt₀ := res_isCompact (K := K) (K' := K') hν1 hν2.le ha₀
  have hRc : ContinuousOn (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (sphere c r) := hR₀d.continuousOn.mono hS
  have hP_incl : (dom0Incl ha₀).comp Pi =
      rieszP (pertRes (Canon.res K K' ν β₀ hν1 hν2.le ha₀) Kt z₀) c r := by
    rw [hPi_eq, rieszP_pert_rebase HR₀ hr hz₀ hS hRc fun z hz => (hsub hz).2]
    change (dom0Incl ha₀).comp ((dom0Lift ha₀ _ _).comp _) = _
    rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := central_proj_full_props ha₀ hLdom_T
    HR₀ hU₀ hR₀d hcpt₀ hz₀ hr hK_eq hsub hfr hlam_in honly hP_incl
  exact ⟨h1, h2, h3, h4, by rw [hP_incl]; exact hfr⟩

set_option maxHeartbeats 1200000 in
/-- Single-point Neumann resolvent perturbation helper (kept opaque to the kernel so
`canon_domain_pert_bundle` checks fast). -/
private lemma canon_Rdom_pert_at {ν β₀ δ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) {z₀ z : ℂ}
    (hz₀ : z₀ ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀))
    (hz : z ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀))
    {K_op Kd_op : ℝ → H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)}
    (hK_eq : ∀ t g, K_op t g =
      driftFamily ha₀ hν1 hν2.le (Canon.prof K K' ν β₀).Vm (Canon.prof K K' ν β₀).Bm
        ((Canon.prof K K' ν β₀).Cm (lt_of_lt_of_le (by norm_num) hν1))
        ((Canon.prof K K' ν β₀).Rm (lt_of_lt_of_le (by norm_num) hν1))
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) t
        ⟨Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀ g,
          (res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀ g⟩ -
      Canon.L K K' ν β₀ hν1 hν2.le ha₀
        ⟨Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀ g,
          (res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀ g⟩)
    (hKd_eq : ∀ t g, Kd_op t g =
      Canon.LdomDeriv K K' ν β₀ ha₀ t
        (dom0Lift ha₀ (Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀)
          ((res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀) g))
    (hK_ball : ∀ t ∈ ball β₀ δ, HasDerivAt K_op (Kd_op t) t ∧ ContinuousAt Kd_op t)
    (hsm : ∀ t ∈ ball β₀ δ, ‖relComp (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (K_op t) z₀ z‖ < 1 / 2) :
    let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
    let R₀_dom := dom0Lift ha₀ (R₀ z₀) ((res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀)
    let R_z : ℝ → H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀ :=
      fun t => R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op t) z₀ z))
    ContDiffOn ℝ 1 (fun t => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) (ball β₀ δ) ∧
    (∀ t ∈ ball β₀ δ,
      Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z = R_z t ∧
      (∀ g, z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) -
        Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) = g) ∧
      (∀ w : dom0Submodule ha₀, Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z
        (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) = w) ∧
      HasDerivAt (fun s => (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ s z))
        (((dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z)).comp
          ((Canon.LdomDeriv K K' ν β₀ ha₀ t).comp
            (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z))) t) := by
  intro R₀ R₀_dom R_z
  obtain ⟨hcd, hpt⟩ := ampparamv4_contour_res_C1 ha₀ hν1 hν2
    (res_isResolventOn hν1 hν2.le ha₀) hz₀ hz hK_eq hKd_eq hK_ball hsm
  have heq : ∀ t ∈ ball β₀ δ, Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z = R_z t := fun t ht =>
    Rdom_eq_of_two_sided_inv hν1 hν2.le ha₀ (hpt t ht).1 (hpt t ht).2.1
  refine ⟨hcd.congr heq, fun t ht => ?_⟩
  obtain ⟨hr, hl, hd⟩ := hpt t ht
  have hev : (fun s => (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ s z)) =ᶠ[𝓝 t]
      (fun s => (dom0Incl ha₀).comp (R_z s)) := by
    filter_upwards [isOpen_ball.mem_nhds ht] with s hs
    rw [heq s hs]
  refine ⟨heq t ht, ?_, ?_, ?_⟩
  · rw [heq t ht]; exact hr
  · rw [heq t ht]; exact hl
  · rw [heq t ht]; exact hd.congr_of_eventuallyEq hev

/-- Opaque `Prop`-valued bundle packaging all local `C¹` fixed-base canonical perturbation facts
on `ball β₀ δ`. Wrapping the 25+ conjuncts in a `structure : Prop` keeps tactic goals atomic
(instant `obtain` / `whnf` in `Canon3`–`Canon6`) while giving downstream files named field access. -/
structure CanonDomPertAt (K K' : ℝ → ℝ → ℝ) {ν N₀ : ℝ} (β₀ : ℝ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ) : Prop where
  hδ : 0 < δ
  ha800 : 800 ≤ Canon.a K K' ν β₀
  hA_cd : ContDiffOn ℝ 1 (Canon.a K K' ν) (ball β₀ δ)
  hMu_cd : ContDiffOn ℝ 1 (Canon.mu K K' ν) (ball β₀ δ)
  hL_cd : ContDiffOn ℝ 1 (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ)
  hLdot : ∀ t ∈ ball β₀ δ,
    HasDerivAt (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀) (Canon.LdomDeriv K K' ν β₀ ha₀ t) t ∧
    IsReactionDerivOp K K' ν β₀ ha₀ t (Canon.reactionDerivOp K K' ν β₀ ha₀ t) ∧
    ∀ U : dom0Submodule ha₀,
      t • Canon.LdomDeriv K K' ν β₀ ha₀ t U =
        ((t * deriv (Canon.a K K' ν) t : ℝ) : ℂ) • (-dom0Dil ha₀ U) +
        ((t * deriv (Canon.mu K K' ν) t : ℝ) : ℂ) • ((dom0Incl ha₀ U).1, 0) +
        R10.burnSource ν (Canon.prof K K' ν t)
          (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)
  hRdom : ∀ z ∈ sphere (0 : ℂ) ((1 / 32 : ℝ) * Canon.a K K' ν β₀) ∪
      sphere (pocketZ0 (Canon.a K K' ν β₀) ν) ((1 / 4 : ℝ) * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖) ∪
      sphere (0 : ℂ) (2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2)),
    ContDiffOn ℝ 1 (fun t => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) (ball β₀ δ) ∧
    ∀ t ∈ ball β₀ δ,
      (∀ g : H2 (Canon.a K K' ν β₀),
        z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) -
        Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) = g) ∧
      (∀ w : dom0Submodule ha₀, Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z
        (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) = w) ∧
      HasDerivAt (fun s => (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ s z))
        (((dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z)).comp
          ((Canon.LdomDeriv K K' ν β₀ ha₀ t).comp
            (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z))) t
  hPiS_cd : ContDiffOn ℝ 1 (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ)
  hPiA_cd : ContDiffOn ℝ 1 (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ)
  hPiC_cd : ContDiffOn ℝ 1 (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ)
  hball_spec : ∀ t ∈ ball β₀ δ,
    CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) 0 ((1 / 32 : ℝ) * Canon.a K K' ν β₀) ∧
    CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z)
      (pocketZ0 (Canon.a K K' ν β₀) ν) ((1 / 4 : ℝ) * ‖pocketZ0 (Canon.a K K' ν β₀) ν‖) ∧
    CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) 0
      (2 * Canon.a K K' ν β₀ * N₀ / kumG (Canon.a K K' ν β₀ / 2)) ∧
    (∀ g : H2 (Canon.a K K' ν β₀), Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) =
      Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) ∧
    (∀ g : H2 (Canon.a K K' ν β₀), Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t
        (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) =
      (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) ∧
    (∀ w : dom0Submodule ha₀, Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t
        (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
      (Canon.lamS K K' ν t : ℂ) • Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w)) ∧
    (∀ w : dom0Submodule ha₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w =
        (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ w →
      Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w) = w) ∧
    Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) : H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1 ∧
    (∀ g : H2 (Canon.a K K' ν β₀), Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g)) =
      Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g) ∧
    (∀ g : H2 (Canon.a K K' ν β₀), Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t
        (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g) =
      (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g)) ∧
    (∀ w : dom0Submodule ha₀, Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t
        (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
      (Canon.lamA K K' ν t : ℂ) • Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w)) ∧
    (∀ w : dom0Submodule ha₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w =
        (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ w →
      Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w) = w) ∧
    Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) : H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1 ∧
    Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀ t)) : H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 2
  hPiS_0 : (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ β₀) =
    Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀
  hPiA_0 : (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀) =
    Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀
  hPiC_0 : (dom0Incl ha₀).comp (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀ β₀) =
    Canon.rieszC K K' ν β₀ hν1 hν2.le ha₀
  hPiS_fac0 : ∀ g : H2 (Canon.a K K' ν β₀), dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ β₀ g) =
    Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ g • (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))
  hPiA_fac0 : ∀ g : H2 (Canon.a K K' ν β₀), dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ g) =
    Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ g • (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))
  hlamS_cd : ContDiffOn ℝ 1 (Canon.lamS K K' ν) (ball β₀ δ)
  hlamA_cd : ContDiffOn ℝ 1 (Canon.lamA K K' ν) (ball β₀ δ)
  hphiA_cd : ContDiffOn ℝ 1 (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ)
  hellA_cd : ContDiffOn ℝ 1 (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ)
  hphiA_0 : Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ =
    dom0OfDom ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀)
  hellA_0 : Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ =
    Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
  hphiA_ball : ∀ t ∈ ball β₀ δ,
    Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) =
      (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) ∧
    dom0EvalU0 ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) = 1 ∧
    (∀ g : H2 (Canon.a K K' ν β₀), Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g =
      Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t g •
        Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) ∧
    Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t
      (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) = 1 ∧
    (∀ ha_t : 0 < Canon.a K K' ν t,
      (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)).1 x =
        ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _).1 x) ∧
      (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)).2 x =
        ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _).2 x))

set_option maxHeartbeats 1600000 in
/-- **Shared local `C¹` perturbation bundle** on `ball β₀ δ` for all named fixed-base canonical
objects (`Canon.Ldom`, `Canon.LdomDeriv`, `Canon.reactionDerivOp`, `Canon.Rdom`, `Canon.PiS`,
`Canon.PiA`, `Canon.PiC`, `Canon.lamS`, `Canon.lamA`, `Canon.phiAdom`, `Canon.ellAdom`).
Reused across `Canon3`, `Canon4`, `Canon5`, `Canon6` so the Neumann perturbation setup is built
once and exported cleanly. -/
theorem canon_domain_pert_bundle (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
        CanonDomPertAt K K' (N₀ := N₀) β₀ hν1 hν2 ha₀ δ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨β_eqA, heqA⟩ := actualLamA_and_rieszAN0_eq_family hF hν1 hν2 hN₀
  obtain ⟨β_dom, hdom⟩ := ampparamv4_domain_family hF hν1 hν2 hN₀
  obtain ⟨β_Ldot, hLdot_fam⟩ := canon_Ldot_family hF hν1 hν2
  obtain ⟨β_ar, har⟩ := canon_ampRow_exists_at hF hν1 hν2 hN₀
  obtain ⟨β_rk, hrk⟩ := canon_base_ranks_at hF hν1 hν2 hN₀
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨hA_cd, hMu_cd, _, hE_cd, hR_cd, _, _, _⟩ := hasm_all ν hνI
  set β_lo : ℝ := max (max (max β_st β_eqA) (max β_dom (max β_Ldot (β_asm + 1))))
    (max β_ar β_rk)
  refine ⟨β_lo + 1, fun β₀ hβ₀ => ?_⟩
  have hβ_sub : ∀ t ∈ ball β₀ 1, β_lo < t := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq] at ht; linarith only [(abs_lt.mp ht).1, hβ₀]
  have hβ_ge : ∀ t, β_lo < t →
      β_st ≤ t ∧ β_eqA ≤ t ∧ β_dom ≤ t ∧ β_Ldot ≤ t ∧ β_asm < t ∧ β_ar ≤ t ∧ β_rk ≤ t := fun t ht => by
    have hle : β_lo ≤ t := ht.le
    simp only [β_lo, max_le_iff] at hle
    exact ⟨hle.1.1.1, hle.1.1.2, hle.1.2.1, hle.1.2.2.1, by linarith only [hle.1.2.2.2],
      hle.2.1, hle.2.2⟩
  obtain ⟨hβ₀_st, hβ₀_eqA, hβ₀_dom, hβ₀_Ldot, hβ₀_asm, _, hβ₀_rk⟩ :=
    hβ_ge β₀ (by linarith only [hβ₀])
  -- Static canonical package at `β₀`
  obtain ⟨ha₀, hst₀⟩ := hst β₀ hβ₀_st
  obtain ⟨ha800, hc₀, _, _, _, _, _, _, _, _,
    hlamS_neg, _, hlamA_pos, _, _,
    hSs, hdistS₀, hks, _,
    hSa0, habsA₀, _, _,
    hS0, _,
    hφS_eig, _, _, _, _, _,
    hφA_eig, hφA_0, _,
    _, _, _, hψA1,
    hrieszS_fac, hrieszA_fac, _, _, _, _, _⟩ := hst₀ ha₀
  obtain ⟨hactA₀_eq, hN₀_base⟩ := heqA β₀ hβ₀_eqA
  obtain ⟨hSa, hrieszAN0_eq⟩ := hN₀_base ha₀
  obtain ⟨ha_d, Pr_d, δ_d, _, Pi_s_d, _, φ_a_d, hδ_d, hPE_d, hPμ_d, hPF_d,
    _, _, _, _, _, hPi_d_props, _, hlamS_cd_d, hlamA_cd_d, hφa_cd_d, hφa_d_props⟩ := hdom β₀ hβ₀_dom
  let a₀ : ℝ := Canon.a K K' ν β₀
  let H₀ := H2 a₀
  let L₀ := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hU₀ := nonEig_L_isOpen (K := K) (K' := K') hν1 hν2.le ha₀
  have hR₀d := res_differentiableOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hcpt₀ := res_isCompact (K := K) (K' := K') hν1 hν2.le ha₀
  let r_0 : ℝ := (1 / 32 : ℝ) * a₀
  let c_s : ℂ := pocketZ0 a₀ ν
  let r_s : ℝ := (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖
  let r_a : ℝ := 2 * a₀ * N₀ / kumG (a₀ / 2)
  have hr_0 : 0 < r_0 := by positivity
  have hr_s : 0 < r_s := by
    have : 0 < ‖pocketZ0 a₀ ν‖ := by
      rw [norm_pocketZ0 ha₀ hν2]; have := kumG_pos (show 0 < a₀ / 2 by positivity); positivity
    exact mul_pos (by norm_num) this
  have hr_a : 0 < r_a := div_pos (by positivity) (kumG_pos (by positivity))
  obtain ⟨hrank0, hrank_a⟩ := hrk β₀ hβ₀_rk ha₀ hS0 hSa
  have habsA₀_N₀ : |Canon.lamA K K' ν β₀| < r_a := by
    have h1 : 2 * a₀ * pocketN0 / kumG (a₀ / 2) ≤ r_a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀ (by positivity)) (kumG_pos (half_pos ha₀)).le
    exact lt_of_lt_of_le habsA₀ h1
  -- Relative perturbation setup at `z₀ = r_0`
  let z₀ : ℂ := (r_0 : ℂ)
  have hz₀ : z₀ ∈ nonEig L₀ := hS0 (by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_0])
  let R₀_dom : H₀ →L[ℂ] dom0Submodule ha₀ := dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  let Pr₀ := Canon.prof K K' ν β₀
  obtain ⟨Tβ, hTβ_def⟩ : ∃ F : ℝ → ((ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ] H₀),
      F = driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) := ⟨_, rfl⟩
  have hLdom_Tβ : ∀ t w, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w = Tβ t (dom0ToDom ha₀ w) := fun t w => by
    rw [hTβ_def]
    exact physOpDom_apply_eq_driftFamily K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) t w
  obtain ⟨L_dil, hL_dil⟩ := dilProd_comp_bounded ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  obtain ⟨K_op, hK_def⟩ : ∃ F : ℝ → H₀ →L[ℂ] H₀,
      F = fun t => (-(ProfileC1.refA K K' ν t - a₀)) • L_dil + (physMultPert K K' ν β₀ ha₀ t) * R₀ z₀ := ⟨_, rfl⟩
  obtain ⟨Kd_op, hKd_def⟩ : ∃ F : ℝ → H₀ →L[ℂ] H₀,
      F = fun t => (-(deriv (ProfileC1.refA K K' ν) t)) • L_dil + (physMultPertDeriv K K' ν ha₀ t) * R₀ z₀ := ⟨_, rfl⟩
  have hK_eq : ∀ t g, K_op t g = Tβ t ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ -
      L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ := fun t g => by
    rw [hK_def, hTβ_def]
    simp only [driftFamily, L₀, Canon.L, Pr₀, add_apply, smul_apply, hL_dil, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe]
    have hsm : (-(ProfileC1.refA K K' ν t - a₀)) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ =
        -(((ProfileC1.refA K K' ν t - a₀ : ℝ) : ℂ) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩) := by
      rw [neg_smul]; congr 1
    rw [hsm]; change _ + physMultPert K K' ν β₀ ha₀ t (R₀ z₀ g) = _; abel
  have hK0 : K_op β₀ = 0 := by
    rw [hK_def]
    dsimp only
    have h0 : ProfileC1.refA K K' ν β₀ - a₀ = 0 := sub_self a₀
    rw [h0, neg_zero, zero_smul, zero_add]
    have hm0 : physMultPert K K' ν β₀ ha₀ β₀ = 0 := physMultPert_self K K' ν β₀ ha₀
    rw [hm0, zero_mul]
  have hKd_eq : ∀ t g, Kd_op t g = Canon.LdomDeriv K K' ν β₀ ha₀ t (R₀_dom g) := fun t g => by
    rw [hKd_def]
    have hR0_eq : dom0Incl ha₀ (R₀_dom g) = R₀ z₀ g :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T g) (dom0Incl_comp_dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀))
    have hto : dom0ToDom ha₀ (R₀_dom g) = ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ := Subtype.ext hR0_eq
    simp only [Canon.LdomDeriv, physOpDomDeriv, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hL_dil, dom0Dil_apply, hto, hR0_eq]; rfl
  obtain ⟨_, hM_d⟩ := physMultPert_C1 ha₀ (β₀ := β₀) hMu_cd hE_cd hR_cd
  have hK_c1 : ∀ᶠ t in 𝓝 β₀, HasDerivAt K_op (Kd_op t) t ∧ ContinuousAt Kd_op t := by
    rw [hK_def, hKd_def]
    filter_upwards [isOpen_Ioi.mem_nhds hβ₀_asm] with t ht
    have hAO := hA_cd.mono Ioi_subset_Ici_self
    have hdA : HasDerivAt (ProfileC1.refA K K' ν) (deriv (ProfileC1.refA K K' ν) t) t :=
      ((hAO.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    have hcA' : ContinuousAt (deriv (ProfileC1.refA K K' ν)) t :=
      continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hAO ht
    exact ⟨(((hdA.sub_const a₀).neg).smul_const L_dil).add ((hM_d t ht).1.mul_const (R₀ z₀)),
      (hcA'.neg.smul continuousAt_const).add ((hM_d t ht).2.mul continuousAt_const)⟩
  have hKd_ev : ∀ᶠ t in 𝓝 β₀, HasDerivAt K_op (Kd_op t) t := hK_c1.mono fun _ h => h.1
  have hKdc_ev : ∀ᶠ t in 𝓝 β₀, ContinuousAt Kd_op t := hK_c1.mono fun _ h => h.2
  have hRc_0 : ContinuousOn R₀ (sphere 0 r_0) := hR₀d.continuousOn.mono hS0
  have hRc_s : ContinuousOn R₀ (sphere c_s r_s) := hR₀d.continuousOn.mono hSs
  have hRc_a : ContinuousOn R₀ (sphere 0 r_a) := hR₀d.continuousOn.mono hSa
  have hGc_0 : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere 0 r_0) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc_0)
  have hGc_s : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere c_s r_s) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc_s)
  have hGc_a : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere 0 r_a) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc_a)
  have hP0_c1 := leftPertInt_C1 hr_0 hGc_0 hRc_0 z₀ hK0 hKd_ev hKdc_ev
  have hPs_c1 := leftPertInt_C1 hr_s hGc_s hRc_s z₀ hK0 hKd_ev hKdc_ev
  have hPa_c1 := leftPertInt_C1 hr_a hGc_a hRc_a z₀ hK0 hKd_ev hKdc_ev
  have hfr0 := rieszP_pert_eventually_finrank HR₀ hU₀ hR₀d hcpt₀ hr_0 hS0 hz₀ hK_eq
    hKd_ev.self_of_nhds.continuousAt hK0
  have hfrs := rieszP_pert_eventually_finrank HR₀ hU₀ hR₀d hcpt₀ hr_s hSs hz₀ hK_eq
    hKd_ev.self_of_nhds.continuousAt hK0
  have hfra := rieszP_pert_eventually_finrank HR₀ hU₀ hR₀d hcpt₀ hr_a hSa hz₀ hK_eq
    hKd_ev.self_of_nhds.continuousAt hK0
  obtain ⟨δ_s, hδ_s, μ_s, _, hμ_s_spec⟩ :=
    rank_one_eigen_C1 HR₀ hU₀ hR₀d hcpt₀ hr_s hSs hks hz₀ hK_eq hK0 hKd_ev hKdc_ev
  obtain ⟨δ_a, hδ_a, μ_a, _, hμ_a_spec⟩ :=
    rank_one_eigen_C1 HR₀ hU₀ hR₀d hcpt₀ hr_a hSa hrank_a hz₀ hK_eq hK0 hKd_ev hKdc_ev
  -- Eventual membership of `Canon.lamS t`, `Canon.lamA t` inside `ball c_s r_s`, `ball 0 r_a`
  have hlamS_in_ev : ∀ᶠ t in 𝓝 β₀, dist (Canon.lamS K K' ν t : ℂ) c_s < r_s := by
    have hc : ContinuousAt (fun t => dist (Canon.lamS K K' ν t : ℂ) c_s) β₀ :=
      (Complex.continuous_ofReal.continuousAt.comp
        ((hlamS_cd_d.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_d))).continuousAt)).dist
          continuousAt_const
    exact hc.eventually (gt_mem_nhds hdistS₀)
  have hlamA_in_ev : ∀ᶠ t in 𝓝 β₀, dist (Canon.lamA K K' ν t : ℂ) 0 < r_a := by
    have hev_eq : Canon.lamA K K' ν =ᶠ[𝓝 β₀] actualLamA K K' ν N₀ := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)] with t ht
      exact (heqA t (hβ_ge t (hβ_sub t ht)).2.1).1.symm
    have hlamA_c : ContinuousAt (Canon.lamA K K' ν) β₀ :=
      ((hlamA_cd_d.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_d))).continuousAt).congr hev_eq.symm
    have hc : ContinuousAt (fun t => dist (Canon.lamA K K' ν t : ℂ) 0) β₀ :=
      (Complex.continuous_ofReal.continuousAt.comp hlamA_c).dist continuousAt_const
    have h0 : dist (Canon.lamA K K' ν β₀ : ℂ) 0 < r_a := by
      rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hc.eventually (gt_mem_nhds h0)
  -- Eventual nondegeneracy `dom0EvalU0 (R₀_dom (leftPertInt ... c_a r_a) (Canon.phiA β₀)) ≠ 0`
  let Pa_aux : ℝ → H₀ →L[ℂ] dom0Submodule ha₀ := fun t =>
    R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) z₀ 0 r_a)
  have hPa_aux_base : dom0EvalU0 ha₀ (Pa_aux β₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀)) = 1 := by
    have hcomp : (dom0Incl ha₀).comp (Pa_aux β₀) = rieszP R₀ 0 r_a := by
      have h1 : rieszP (pertRes R₀ (K_op β₀) z₀) 0 r_a =
          R₀ z₀ * leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op β₀) z₀ 0 r_a :=
        rieszP_pert_rebase HR₀ hr_a hz₀ hSa hRc_a (fun z _ => by simp [relComp, hK0])
      have h2 : pertRes R₀ (K_op β₀) z₀ = R₀ := by funext z; simp [pertRes, relComp, hK0]
      rw [h2] at h1
      rw [h1]; change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
      rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
    have hev : dom0Incl ha₀ (Pa_aux β₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀)) =
        (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀) := by
      have h1 := congrArg (fun T : H₀ →L[ℂ] H₀ => T (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀)) hcomp
      change dom0Incl ha₀ (Pa_aux β₀ _) = Canon.rieszAN0 K K' ν N₀ β₀ hν1 hν2.le ha₀ _ at h1
      rw [h1, hrieszAN0_eq, hrieszA_fac, hψA1, one_smul]
    rw [dom0EvalU0_apply, hev]; exact hφA_0
  have heval_ne : ∀ᶠ t in 𝓝 β₀,
      dom0EvalU0 ha₀ (Pa_aux t (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀)) ≠ 0 := by
    let evφ : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℂ] ℂ :=
      (dom0EvalU0 ha₀).comp (ContinuousLinearMap.apply ℂ (dom0Submodule ha₀)
        (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀))
    have hc : ContinuousAt (fun t => evφ (Pa_aux t)) β₀ :=
      evφ.continuous.continuousAt.comp (hasDerivAt_comp_left_clm R₀_dom hPa_c1.self_of_nhds.1).continuousAt
    refine hc.eventually_ne ?_
    change dom0EvalU0 ha₀ (Pa_aux β₀ _) ≠ 0
    rw [hPa_aux_base]; exact one_ne_zero
  -- Extract individual neighborhood radii (avoids nested 10-way `And` in kernel)
  obtain ⟨δ_K, hδ_K, hK_b⟩ := Metric.eventually_nhds_iff.mp hK_c1
  obtain ⟨δ_P0, hδ_P0, hP0_b⟩ := Metric.eventually_nhds_iff.mp hP0_c1
  obtain ⟨δ_Ps, hδ_Ps, hPs_b⟩ := Metric.eventually_nhds_iff.mp hPs_c1
  obtain ⟨δ_Pa, hδ_Pa, hPa_b⟩ := Metric.eventually_nhds_iff.mp hPa_c1
  obtain ⟨δ_fr0, hδ_fr0, hfr0_b⟩ := Metric.eventually_nhds_iff.mp hfr0
  obtain ⟨δ_frs, hδ_frs, hfrs_b⟩ := Metric.eventually_nhds_iff.mp hfrs
  obtain ⟨δ_fra, hδ_fra, hfra_b⟩ := Metric.eventually_nhds_iff.mp hfra
  obtain ⟨δ_lS, hδ_lS, hlS_b⟩ := Metric.eventually_nhds_iff.mp hlamS_in_ev
  obtain ⟨δ_lA, hδ_lA, hlA_b⟩ := Metric.eventually_nhds_iff.mp hlamA_in_ev
  obtain ⟨δ_ev, hδ_ev, hev_b⟩ := Metric.eventually_nhds_iff.mp heval_ne
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ =
      min (min (min (min δ_K δ_P0) (min δ_Ps δ_Pa)) (min (min δ_fr0 δ_frs) (min δ_fra δ_lS)))
        (min (min (min δ_lA δ_ev) (min 1 δ_d)) (min δ_s δ_a)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδ_eq]; exact lt_min
      (lt_min (lt_min (lt_min hδ_K hδ_P0) (lt_min hδ_Ps hδ_Pa)) (lt_min (lt_min hδ_fr0 hδ_frs) (lt_min hδ_fra hδ_lS)))
      (lt_min (lt_min (lt_min hδ_lA hδ_ev) (lt_min one_pos hδ_d)) (lt_min hδ_s hδ_a))
  have hsub_K : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_K := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)))
  have hsub_P0 : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_P0 := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)))
  have hsub_Ps : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_Ps := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)))
  have hsub_Pa : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_Pa := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)))
  have hsub_fr0 : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_fr0 := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)))
  have hsub_frs : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_frs := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)))
  have hsub_fra : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_fra := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)))
  have hsub_lS : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_lS := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)))
  have hsub_lA : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_lA := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)))
  have hsub_ev : ∀ {t}, t ∈ ball β₀ δ → dist t β₀ < δ_ev := fun ht => by
    rw [hδ_eq] at ht; exact (mem_ball.mp ht).trans_le (((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)))
  have hsub1 : ball β₀ δ ⊆ ball β₀ 1 := by
    rw [hδ_eq]; exact Metric.ball_subset_ball (((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)))
  have hsub_d : ball β₀ δ ⊆ ball β₀ δ_d := by
    rw [hδ_eq]; exact Metric.ball_subset_ball (((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)))
  have hsub_s : ball β₀ δ ⊆ ball β₀ δ_s := by
    rw [hδ_eq]; exact Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hsub_a : ball β₀ δ ⊆ ball β₀ δ_a := by
    rw [hδ_eq]; exact Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  -- (1) Operator `C¹` and `ampparamv4:Ldot` on `ball β₀ δ`
  obtain ⟨hA_cd1, hMu_cd1, hOp_cd1, hLdot_1⟩ := hLdot_fam β₀ hβ₀_Ldot ha₀
  have hLdot_ball : ∀ t ∈ ball β₀ δ,
      HasDerivAt (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀) (Canon.LdomDeriv K K' ν β₀ ha₀ t) t ∧
      IsReactionDerivOp K K' ν β₀ ha₀ t (Canon.reactionDerivOp K K' ν β₀ ha₀ t) ∧
      ∀ U : dom0Submodule ha₀,
        t • Canon.LdomDeriv K K' ν β₀ ha₀ t U =
          ((t * deriv (Canon.a K K' ν) t : ℝ) : ℂ) • (-dom0Dil ha₀ U) +
          ((t * deriv (Canon.mu K K' ν) t : ℝ) : ℂ) • ((dom0Incl ha₀ U).1, 0) +
          R10.burnSource ν (Canon.prof K K' ν t) (Canon.reactionDerivOp K K' ν β₀ ha₀ t U) :=
    fun t ht => hLdot_1 t (hsub1 ht)
  -- (2) Identify `Canon.Rdom t z` with the Neumann formula on all three circles
  have hK_eq' : ∀ t g, K_op t g =
      driftFamily ha₀ hν1 hν2.le (Canon.prof K K' ν β₀).Vm (Canon.prof K K' ν β₀).Bm
        ((Canon.prof K K' ν β₀).Cm (lt_of_lt_of_le (by norm_num) hν1))
        ((Canon.prof K K' ν β₀).Rm (lt_of_lt_of_le (by norm_num) hν1))
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) t
        ⟨Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀ g,
          (res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀ g⟩ -
      Canon.L K K' ν β₀ hν1 hν2.le ha₀
        ⟨Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀ g,
          (res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀ g⟩ := fun t g => by
    rw [← hTβ_def]; exact hK_eq t g
  have hR_pert_on : ∀ z ∈ sphere (0 : ℂ) r_0 ∪ sphere c_s r_s ∪ sphere (0 : ℂ) r_a,
      ContDiffOn ℝ 1 (fun t => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) (ball β₀ δ) ∧
      ∀ t ∈ ball β₀ δ,
        Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z =
          R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op t) z₀ z)) ∧
        (∀ g : H₀, z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) -
          Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) = g) ∧
        (∀ w : dom0Submodule ha₀, Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z
          (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) = w) ∧
        HasDerivAt (fun s => (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ s z))
          (((dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z)).comp
            ((Canon.LdomDeriv K K' ν β₀ ha₀ t).comp
              (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z))) t := fun z hz => by
    have hz_info : z ∈ nonEig L₀ ∧ ∀ t ∈ ball β₀ δ, ‖relComp R₀ (K_op t) z₀ z‖ < 1 / 2 := by
      rcases hz with (hz0 | hzs) | hza
      · exact ⟨hS0 hz0, fun t ht => (hfr0_b (hsub_fr0 ht)).1 z hz0⟩
      · exact ⟨hSs hzs, fun t ht => (hfrs_b (hsub_frs ht)).1 z hzs⟩
      · exact ⟨hSa hza, fun t ht => (hfra_b (hsub_fra ht)).1 z hza⟩
    exact canon_Rdom_pert_at hν1 hν2 ha₀ hz₀ hz_info.1 hK_eq' hKd_eq
      (fun t ht => hK_b (hsub_K ht)) hz_info.2
  have hRdom_all : ∀ z ∈ sphere (0 : ℂ) r_0 ∪ sphere c_s r_s ∪ sphere (0 : ℂ) r_a,
      ContDiffOn ℝ 1 (fun t => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) (ball β₀ δ) ∧
      ∀ t ∈ ball β₀ δ,
        (∀ g : H₀, z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) -
          Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) = g) ∧
        (∀ w : dom0Submodule ha₀, Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z
          (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) = w) ∧
        HasDerivAt (fun s => (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ s z))
          (((dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z)).comp
            ((Canon.LdomDeriv K K' ν β₀ ha₀ t).comp
              (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z))) t := fun z hz =>
    ⟨(hR_pert_on z hz).1, fun t ht => (hR_pert_on z hz).2 t ht |>.2⟩
  -- (3) Identify `Canon.PiS`, `Canon.PiA`, `Canon.PiC` with `R₀_dom.comp (leftPertInt ...)` on `ball β₀ δ`
  have hPiS_eq : ∀ t ∈ ball β₀ δ,
      Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t =
        R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) z₀ c_s r_s) := fun t ht =>
    rieszDom_eq_leftPertInt hν1 hν2.le ha₀ hr_s.le R₀_dom (K_op t) hRc_s
      (fun z hz => ((hfrs_b (hsub_frs ht)).1 z hz).trans (by norm_num))
      (fun z hz => ((hR_pert_on z (Or.inl (Or.inr hz))).2 t ht).1)
  have hPiA_eq : ∀ t ∈ ball β₀ δ,
      Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t =
        R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) z₀ 0 r_a) := fun t ht =>
    rieszDom_eq_leftPertInt hν1 hν2.le ha₀ hr_a.le R₀_dom (K_op t) hRc_a
      (fun z hz => ((hfra_b (hsub_fra ht)).1 z hz).trans (by norm_num))
      (fun z hz => ((hR_pert_on z (Or.inr hz)).2 t ht).1)
  have hPiC_eq : ∀ t ∈ ball β₀ δ,
      Canon.PiC K K' ν β₀ hν1 hν2.le ha₀ t =
        R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) z₀ 0 r_0) := fun t ht =>
    rieszDom_eq_leftPertInt hν1 hν2.le ha₀ hr_0.le R₀_dom (K_op t) hRc_0
      (fun z hz => ((hfr0_b (hsub_fr0 ht)).1 z hz).trans (by norm_num))
      (fun z hz => ((hR_pert_on z (Or.inl (Or.inl hz))).2 t ht).1)
  have hPiS_cd : ContDiffOn ℝ 1 (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) :=
    (contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun t ht => hasDerivAt_comp_left_clm R₀_dom (hPs_b (hsub_Ps ht)).1)
      (fun t ht => (continuousAt_comp_left_clm R₀_dom (hPs_b (hsub_Ps ht)).2).continuousWithinAt)).congr hPiS_eq
  have hPiA_cd : ContDiffOn ℝ 1 (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ) :=
    (contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun t ht => hasDerivAt_comp_left_clm R₀_dom (hPa_b (hsub_Pa ht)).1)
      (fun t ht => (continuousAt_comp_left_clm R₀_dom (hPa_b (hsub_Pa ht)).2).continuousWithinAt)).congr hPiA_eq
  have hPiC_cd : ContDiffOn ℝ 1 (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) :=
    (contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun t ht => hasDerivAt_comp_left_clm R₀_dom (hP0_b (hsub_P0 ht)).1)
      (fun t ht => (continuousAt_comp_left_clm R₀_dom (hP0_b (hsub_P0 ht)).2).continuousWithinAt)).congr hPiC_eq
  -- `ContDiffOn ℝ 1` of `Canon.lamS`, `Canon.lamA`, `Canon.ellAdom`
  have hlamS_cd : ContDiffOn ℝ 1 (Canon.lamS K K' ν) (ball β₀ δ) := hlamS_cd_d.mono hsub_d
  have hlamA_eq_ball : ∀ t ∈ ball β₀ δ, Canon.lamA K K' ν t = actualLamA K K' ν N₀ t :=
    fun t ht => (heqA t (hβ_ge t (hβ_sub t (hsub1 ht))).2.1).1.symm
  have hlamA_cd : ContDiffOn ℝ 1 (Canon.lamA K K' ν) (ball β₀ δ) :=
    (hlamA_cd_d.mono hsub_d).congr hlamA_eq_ball
  let compEval : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℝ] (H₀ →L[ℂ] ℂ) :=
    ({ toFun := fun T => (dom0EvalU0 ha₀).comp T
       map_add' := fun S T => ContinuousLinearMap.comp_add _ S T
       map_smul' := fun r T => ContinuousLinearMap.ext fun g => by
         change dom0EvalU0 ha₀ (r • T g) = r • dom0EvalU0 ha₀ (T g)
         exact (dom0EvalU0 ha₀).map_smul_of_tower r (T g) } :
      (H₀ →L[ℂ] dom0Submodule ha₀) →ₗ[ℝ] (H₀ →L[ℂ] ℂ)).mkContinuous
      ‖dom0EvalU0 ha₀‖ fun T => ContinuousLinearMap.opNorm_comp_le _ T
  have hellA_cd : ContDiffOn ℝ 1 (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ) := by
    change ContDiffOn ℝ 1 (⇑compEval ∘ Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ)
    exact compEval.contDiff.comp_contDiffOn hPiA_cd
  -- Pointwise spectral properties of `Canon.PiS`, `Canon.PiA`, `Canon.PiC`, `Canon.phiAdom` on `ball β₀ δ`
  have hball_spec : ∀ t ∈ ball β₀ δ,
      CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) 0 r_0 ∧
      CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) c_s r_s ∧
      CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) 0 r_a ∧
      (∀ g : H₀, Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t
          (dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) =
        Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) ∧
      (∀ g : H₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t
          (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) =
        (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) ∧
      (∀ w : dom0Submodule ha₀, Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t
          (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
        (Canon.lamS K K' ν t : ℂ) • Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w)) ∧
      (∀ w : dom0Submodule ha₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w =
          (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ w →
        Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w) = w) ∧
      Module.finrank ℂ (LinearMap.range
        (((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
      (∀ g : H₀, Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t
          (dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g)) =
        Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g) ∧
      (∀ g : H₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t
          (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g) =
        (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g)) ∧
      (∀ w : dom0Submodule ha₀, Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t
          (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
        (Canon.lamA K K' ν t : ℂ) • Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w)) ∧
      (∀ w : dom0Submodule ha₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w =
          (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ w →
        Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w) = w) ∧
      Module.finrank ℂ (LinearMap.range
        (((dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
      Module.finrank ℂ (LinearMap.range
        (((dom0Incl ha₀).comp (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀ t)) : H₀ →ₗ[ℂ] H₀)) = 2 ∧
      Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t = φ_a_d t := fun t ht => by
    obtain ⟨hsm0, hsub0, hfr0_t⟩ := hfr0_b (hsub_fr0 ht)
    obtain ⟨hsms, hsubs, hfrs_t⟩ := hfrs_b (hsub_frs ht)
    obtain ⟨hsma, hsuba, hfra_t⟩ := hfra_b (hsub_fra ht)
    have hlamS_in := hlS_b (hsub_lS ht)
    have hlamA_in := hlA_b (hsub_lA ht)
    have hev_ne := hev_b (hsub_ev ht)
    replace hfr0_t : Module.finrank ℂ (LinearMap.range
        ((rieszP (pertRes R₀ (K_op t) z₀) 0 r_0) : H₀ →ₗ[ℂ] H₀)) = 2 := hfr0_t.trans hrank0
    replace hfrs_t : Module.finrank ℂ (LinearMap.range
        ((rieszP (pertRes R₀ (K_op t) z₀) c_s r_s) : H₀ →ₗ[ℂ] H₀)) = 1 := hfrs_t.trans hks
    replace hfra_t : Module.finrank ℂ (LinearMap.range
        ((rieszP (pertRes R₀ (K_op t) z₀) 0 r_a) : H₀ →ₗ[ℂ] H₀)) = 1 := hfra_t.trans hrank_a
    have hci0 := canon_circle_integrable_at hν1 hν2 ha₀ hr_0.le hz₀ hRc_0 hsm0
      fun z hz => ((hR_pert_on z (Or.inl (Or.inl hz))).2 t ht).1
    have hcis := canon_circle_integrable_at hν1 hν2 ha₀ hr_s.le hz₀ hRc_s hsms
      fun z hz => ((hR_pert_on z (Or.inl (Or.inr hz))).2 t ht).1
    have hcia := canon_circle_integrable_at hν1 hν2 ha₀ hr_a.le hz₀ hRc_a hsma
      fun z hz => ((hR_pert_on z (Or.inr hz)).2 t ht).1
    have hPc_incl : (dom0Incl ha₀).comp (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀ t) =
        rieszP (pertRes R₀ (K_op t) z₀) 0 r_0 := by
      rw [hPiC_eq t ht, rieszP_pert_rebase HR₀ hr_0 hz₀ hS0 hRc_0 fun z hz => (hsub0 hz).2]
      change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
      rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
    have hL_d_eq : ∀ w, physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) t w =
        Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w := fun w => by
      rw [Ldom_eq_physOpDom hν1 hν2.le ha₀ hPE_d hPμ_d hPF_d t]
    -- Identify `μ_s t = Canon.lamS t` and `μ_a t = Canon.lamA t`
    obtain ⟨_, _, _, _, hμs_only⟩ := hμ_s_spec t (hsub_s ht)
    obtain ⟨_, _, _, _, hμa_only⟩ := hμ_a_spec t (hsub_a ht)
    have hμs_eq : (Canon.lamS K K' ν t : ℂ) = μ_s t := by
      let Ps_t : H₀ →L[ℂ] dom0Submodule ha₀ := Pi_s_d t
      have hfr_d : Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp Ps_t) : H₀ →ₗ[ℂ] H₀)) = 1 :=
        (hPi_d_props t (hsub_d ht)).1
      have hne : ∃ g : H₀, dom0Incl ha₀ (Ps_t g) ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : LinearMap.range (((dom0Incl ha₀).comp Ps_t) : H₀ →ₗ[ℂ] H₀) = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨g, rfl⟩; exact hall g
        rw [hbot, finrank_bot] at hfr_d; exact zero_ne_one hfr_d
      obtain ⟨g, hg⟩ := hne
      have heig_g : Tβ t (dom0ToDom ha₀ (Ps_t g)) =
          (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (Ps_t g) := by
        rw [← hLdom_Tβ t (Ps_t g), ← hL_d_eq (Ps_t g)]; exact (hPi_d_props t (hsub_d ht)).2.2.1 g
      exact hμs_only (dom0ToDom ha₀ (Ps_t g)) (Canon.lamS K K' ν t : ℂ) hg heig_g hlamS_in
    let φ_d : dom0Submodule ha₀ := φ_a_d t
    have hφad_eig : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t φ_d =
        (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ φ_d := by
      rw [← hL_d_eq φ_d, hlamA_eq_ball t ht]; exact (hφa_d_props t (hsub_d ht)).1
    have hφad_0 : dom0EvalU0 ha₀ φ_d = 1 := (hφa_d_props t (hsub_d ht)).2.1
    have hμa_eq : (Canon.lamA K K' ν t : ℂ) = μ_a t := by
      have hne : dom0Incl ha₀ φ_d ≠ 0 := by
        intro h0
        have h1 : ouRep ha₀ (dom0Incl ha₀ φ_d).1 0 = 1 := hφad_0
        rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at h1
        exact zero_ne_one h1
      exact hμa_only (dom0ToDom ha₀ φ_d) (Canon.lamA K K' ν t : ℂ) hne
        ((hLdom_Tβ t φ_d).symm.trans hφad_eig) hlamA_in
    obtain ⟨hS_id, hS_rg, hS_cm, hS_fx, hfrS'⟩ := canon_rank1_proj_at hν1 hν2 ha₀ hr_s hz₀ hSs
      (hLdom_Tβ t) (hK_eq t) hsubs hfrs_t hlamS_in
      (fun w z hne hw hd => (hμs_only w z hne hw hd).trans hμs_eq.symm) (hPiS_eq t ht)
    obtain ⟨hA_id, hA_rg, hA_cm, hA_fx, hfrA'⟩ := canon_rank1_proj_at hν1 hν2 ha₀ hr_a hz₀ hSa
      (hLdom_Tβ t) (hK_eq t) hsuba hfra_t hlamA_in
      (fun w z hne hw hd => (hμa_only w z hne hw hd).trans hμa_eq.symm) (hPiA_eq t ht)
    have hfrC' : Module.finrank ℂ (LinearMap.range
        (((dom0Incl ha₀).comp (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀ t)) : H₀ →ₗ[ℂ] H₀)) = 2 := by
      rw [hPc_incl]; exact hfr0_t
    have hφA_eq : Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t = φ_a_d t :=
      phiAdom_unique_at hν1 hν2.le ha₀ hfrA' hA_fx
        (by rw [hPiA_eq t ht]; exact hev_ne) hφad_eig hφad_0
    exact ⟨hci0, hcis, hcia, hS_id, hS_rg, hS_cm, hS_fx, hfrS',
      hA_id, hA_rg, hA_cm, hA_fx, hfrA', hfrC', hφA_eq⟩
  have hphiA_cd : ContDiffOn ℝ 1 (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ) :=
    (hφa_cd_d.mono hsub_d).congr fun t ht => (hball_spec t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Base-point identifications
  have hPiS_0 := PiS_self (K := K) (K' := K') hν1 hν2.le ha₀ hSs
  have hPiA_0 : (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀) =
      Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀ :=
    (PiA_self hν1 hν2.le ha₀ hN₀_pos.le hSa).trans hrieszAN0_eq
  have hPiC_0 := PiC_self (K := K) (K' := K') hν1 hν2.le ha₀ hS0
  have hPiS_fac0 : ∀ g : H₀, dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ β₀ g) =
      Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ g • (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H₀) := fun g => by
    have h1 := congrArg (fun T : H₀ →L[ℂ] H₀ => T g) hPiS_0
    exact h1.trans (hrieszS_fac g)
  have hPiA_fac0 : ∀ g : H₀, dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ g) =
      Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ g • (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀) := fun g => by
    have h1 := congrArg (fun T : H₀ →L[ℂ] H₀ => T g) hPiA_0
    exact h1.trans (hrieszA_fac g)
  have hphiA_0 := phiAdom_self (K := K) (K' := K') hν1 hν2.le ha₀ hN₀_pos hSa habsA₀_N₀ hφA_eig hφA_0
  have hellA_0 := ellAdom_self (K := K) (K' := K') hν1 hν2.le ha₀ hN₀_pos hSa hrieszAN0_eq hφA_0
    ⟨Canon.psiA K K' ν β₀ hν1 hν2.le ha₀, hrieszA_fac⟩
  -- Pointwise properties of `Canon.phiAdom t` and cross-parameter match with `Canon.phiA t`
  have hphiA_ball : ∀ t ∈ ball β₀ δ,
      Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) =
        (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) ∧
      dom0EvalU0 ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) = 1 ∧
      (∀ g : H₀, Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g =
        Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t g •
          Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) ∧
      Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) = 1 ∧
      (∀ ha_t : 0 < Canon.a K K' ν t,
        (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)).1 x =
          ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _).1 x) ∧
        (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)).2 x =
          ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _).2 x)) := fun t ht => by
    have hsp := hball_spec t ht
    have hφeq : Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t = φ_a_d t :=
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hfrA := hsp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hA_fx := hsp.2.2.2.2.2.2.2.2.2.2.2.1
    have hnondeg : dom0EvalU0 ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t
        (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀)) ≠ 0 := by
      rw [hPiA_eq t ht]; exact hev_b (hsub_ev ht)
    have hL_d_eq : physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) t (φ_a_d t) =
        Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (φ_a_d t) := by
      rw [Ldom_eq_physOpDom hν1 hν2.le ha₀ hPE_d hPμ_d hPF_d t]
    have heig : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) =
        (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) := by
      rw [hφeq, ← hL_d_eq, hlamA_eq_ball t ht]; exact (hφa_d_props t (hsub_d ht)).1
    have hu0 : dom0EvalU0 ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) = 1 := by
      rw [hφeq]; exact (hφa_d_props t (hsub_d ht)).2.1
    have hfac := PiA_eq_ellAdom_smul_phiAdom (K := K) (K' := K') hν1 hν2.le ha₀ hfrA hnondeg
    have hell1 : Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) = 1 := by
      change dom0EvalU0 ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t))) = 1
      rw [hA_fx _ heig, hu0]
    refine ⟨heig, hu0, hfac, hell1, fun ha_t => ?_⟩
    obtain ⟨_, _, _, _, _, ht_ar, _⟩ := hβ_ge t (hβ_sub t (hsub1 ht))
    obtain ⟨Pr_a, lamA_a, φA_a, ψA_a, wu_a, wv_a, hDa', hlamA_a_lt, hφA_t_eq⟩ := har t ht_ar ha_t
    have hmatch := (hφa_d_props t (hsub_d ht)).2.2 ha_t Pr_a lamA_a φA_a ψA_a wu_a wv_a hDa' hlamA_a_lt
    rw [hφeq, ← hφA_t_eq]
    exact hmatch
  exact ⟨ha₀, δ,
    { hδ := hδ
      ha800 := ha800
      hA_cd := hA_cd1.mono hsub1
      hMu_cd := hMu_cd1.mono hsub1
      hL_cd := hOp_cd1.mono hsub1
      hLdot := hLdot_ball
      hRdom := hRdom_all
      hPiS_cd := hPiS_cd
      hPiA_cd := hPiA_cd
      hPiC_cd := hPiC_cd
      hball_spec := fun t ht => let s := hball_spec t ht
        ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
          s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1,
          s.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hPiS_0 := hPiS_0
      hPiA_0 := hPiA_0
      hPiC_0 := hPiC_0
      hPiS_fac0 := hPiS_fac0
      hPiA_fac0 := hPiA_fac0
      hlamS_cd := hlamS_cd
      hlamA_cd := hlamA_cd
      hphiA_cd := hphiA_cd
      hellA_cd := hellA_cd
      hphiA_0 := hphiA_0
      hellA_0 := hellA_0
      hphiA_ball := hphiA_ball }⟩

/-- **Headline Theorem `ampparamv4:domain`** (Track R Item 1, `paper.txt` lines 15002–15028)
for the named canonical objects `Canon.Ldom`, `Canon.LdomDeriv`, `Canon.reactionDerivOp`,
`Canon.Rdom`, `Canon.PiS`, `Canon.PiA`, `Canon.PiC`, `Canon.lamS`, `Canon.lamA`, `Canon.phiAdom`.
Existential binders: ONLY `β_min : ℝ`, the positivity proof `ha₀`, and the ball radius `δ : ℝ`. -/
theorem ampparamv4_domain_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
        let a₀ := Canon.a K K' ν β₀
        let H₀ := H2 a₀
        let r_0 := (1 / 32 : ℝ) * a₀
        let c_s := pocketZ0 a₀ ν
        let r_s := (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖
        let r_a := 2 * a₀ * N₀ / kumG (a₀ / 2)
        0 < δ ∧
        -- (1) `C¹` operator family `𝒟₀ → 𝓗₀` and exact derivative formula `(ampparamv4:Ldot)` for EVERY `U ∈ 𝒟₀`
        ContDiffOn ℝ 1 (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
        (∀ t ∈ ball β₀ δ,
          HasDerivAt (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀) (Canon.LdomDeriv K K' ν β₀ ha₀ t) t ∧
          IsReactionDerivOp K K' ν β₀ ha₀ t (Canon.reactionDerivOp K K' ν β₀ ha₀ t) ∧
          ∀ U : dom0Submodule ha₀,
            t • Canon.LdomDeriv K K' ν β₀ ha₀ t U =
              ((t * deriv (Canon.a K K' ν) t : ℝ) : ℂ) • (-dom0Dil ha₀ U) +
              ((t * deriv (Canon.mu K K' ν) t : ℝ) : ℂ) • ((dom0Incl ha₀ U).1, 0) +
              R10.burnSource ν (Canon.prof K K' ν t)
                (Canon.reactionDerivOp K K' ν β₀ ha₀ t U)) ∧
        -- (2) Closedness / resolvent `C¹` into `ℒ(𝓗₀, 𝒟₀)` with `Ṙ(z) = R(z) 𝓛̇ R(z)` on all 3 contours
        (∀ z ∈ sphere (0 : ℂ) r_0 ∪ sphere c_s r_s ∪ sphere (0 : ℂ) r_a,
          ContDiffOn ℝ 1 (fun t => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) (ball β₀ δ) ∧
          ∀ t ∈ ball β₀ δ,
            (∀ g : H₀, z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) -
              Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) = g) ∧
            (∀ w : dom0Submodule ha₀, Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z
              (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) = w) ∧
            HasDerivAt (fun s => (dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ s z))
              (((dom0Incl ha₀).comp (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z)).comp
                ((Canon.LdomDeriv K K' ν β₀ ha₀ t).comp
                  (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z))) t) ∧
        -- (3) `C¹` individual Riesz projections `Canon.PiS`, `Canon.PiA` (and `Canon.PiC`) into `𝒟₀`
        ContDiffOn ℝ 1 (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
        ContDiffOn ℝ 1 (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
        ContDiffOn ℝ 1 (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
        (∀ t ∈ ball β₀ δ,
          Module.finrank ℂ (LinearMap.range
            (((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
          Module.finrank ℂ (LinearMap.range
            (((dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
          Module.finrank ℂ (LinearMap.range
            (((dom0Incl ha₀).comp (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀ t)) : H₀ →ₗ[ℂ] H₀)) = 2 ∧
          (∀ g : H₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) =
            (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) ∧
          (∀ w : dom0Submodule ha₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w =
              (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ w →
            Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w) = w) ∧
          (∀ g : H₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g) =
            (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g)) ∧
          (∀ w : dom0Submodule ha₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w =
              (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ w →
            Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ w) = w)) ∧
        (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ β₀) =
          Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ ∧
        (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀) =
          Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀ ∧
        (dom0Incl ha₀).comp (Canon.PiC K K' ν β₀ hν1 hν2.le ha₀ β₀) =
          Canon.rieszC K K' ν β₀ hν1 hν2.le ha₀ ∧
        -- (4) Both actual central eigenvalues are locally `C¹`
        ContDiffOn ℝ 1 (Canon.lamS K K' ν) (ball β₀ δ) ∧
        ContDiffOn ℝ 1 (Canon.lamA K K' ν) (ball β₀ δ) ∧
        -- (5) Core-normalized actual amplitude column `Canon.phiAdom` is locally `C¹` into `𝒟₀`
        ContDiffOn ℝ 1 (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
        (∀ t ∈ ball β₀ δ,
          Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) =
            (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) ∧
          dom0EvalU0 ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) = 1 ∧
          ∀ ha_t : 0 < Canon.a K K' ν t,
            (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)).1 x =
              ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _).1 x) ∧
            (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)).2 x =
              ouRep ha_t (Canon.phiA K K' ν t hν1 hν2.le ha_t : H2 _).2 x)) := by
  obtain ⟨β_min, hbun⟩ := canon_domain_pert_bundle hF hν1 hν2 hN₀
  refine ⟨β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, δ, P⟩ := hbun β₀ hβ₀
  exact ⟨ha₀, δ, P.hδ, P.hL_cd, P.hLdot, P.hRdom, P.hPiS_cd, P.hPiA_cd, P.hPiC_cd,
    fun t ht => let s := P.hball_spec t ht
      ⟨s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2,
        s.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    P.hPiS_0, P.hPiA_0, P.hPiC_0, P.hlamS_cd, P.hlamA_cd, P.hphiA_cd,
    fun t ht => let p := P.hphiA_ball t ht; ⟨p.1, p.2.1, p.2.2.2.2⟩⟩

end DomainPertBundle

end ThermoBlowup.Canon
