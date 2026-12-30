/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track D (Part 2): Mode `C¹` Curves in Arbitrary `X²_b`, Operator Continuity, and `modeQ`

Delivers for any `Φ : FinalData ν wPin`:
1. **`dom0EvDU` / `dom0EvDV`**: bounded complex-linear point evaluation of `ouRepD` on `dom0Submodule ha₀`.
2. **`phi_pointwise_C1_and_poly_env` & `phi_toX2_C1`**:
   - For EVERY mode `i : ModeIdx` and every `β₀ > βstar`, `β ↦ (phiU i β x, phiV i β x)` is pointwise `C¹`
     with derivative `(β⁻¹ * phiDotU, β⁻¹ * phiDotV)`, and `(phiDotU, phiDotV)` obeys a locally uniform
     polynomial envelope `A * (1 + x)^k` (proved via `commonOp_classical_ae`, `ouGen_classical`, and
     `DynPF4.outer_poly_bounded`, working for ALL 5 modes without any sign restriction on `λ_i`).
   - Consequently `β ↦ colIn (Φ.PF.five β hβ) i b` is `C¹` in **EVERY** Gaussian space `H2Space b` (`b > 0`),
     with derivative `(β⁻¹ : ℝ) • toX2 b (phiDotU Φ.PF β i) (phiDotV Φ.PF β i)` continuous in `β`.
3. **`phi_joint_continuousOn`, `phi1_joint_continuousOn`, and `linOp_phi_continuousAt`**:
   - Joint continuity of `(β, x) ↦ (phiU, phiV, phiU1, phiV1)` on `Ioi βstar ×ˢ Ici 0`.
   - Continuity of `β ↦ Ds.linOp ⟨colIn (Φ.PF.five β hβ) i as, _⟩` in `H2Space as` for any fixed `βs > βstar`.
4. **`psiDotFn_eq_psiDot` and `modeQ_C1_of_chartCtx`**:
   - Identification `psiDotFn Φ.PF β₀ i u v = (Φ.modes.psiDot i h₀ (toX2 a₀ u v)).re` for polynomially
     bounded continuous pairs.
   - Under bare `ChartCtx` (no `2 * calWdot ≤ p * B` needed): `modeQ` is `ContinuousOn` on ALL of `Icc s₀ s₁`
     (including `s₀⁺`!), and on `Ioo s₀ s₁` is `C¹` with exact derivative
     `(λ_i + ε) q_i + ψ_i(𝒢_U) + e ψ̇_i(U)` (with `𝒢_U = sourceGU_u'/v'`).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.FinD1
import ThermoBlowup.DynPF4
import ThermoBlowup.DynVI_1
import ThermoBlowup.DynStmtR4

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ComplexConjugate

namespace ThermoBlowup.Dyn.Final.D

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Exact ThermoBlowup.Reg
open ThermoBlowup.Modes ThermoBlowup.FimiSpec ThermoBlowup.SemigroupReal ThermoBlowup.Wave2
open ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol ThermoBlowup.CentralCol ThermoBlowup.DynCold

/-! ### Section 0: Small local filter helper -/

private lemma bdd_nhds_loc {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) : ∀ᶠ t in 𝓝 t₀, ‖f t‖ ≤ ‖f t₀‖ + 1 := by
  filter_upwards [hf.norm.eventually (gt_mem_nhds (show ‖f t₀‖ < ‖f t₀‖ + 1 by linarith))] with t ht
  exact ht.le

/-! ### Section 1: Continuous linear point evaluations `dom0EvDU`, `dom0EvDV` on `dom0Submodule` -/

section EvalD

variable {a₀ : ℝ}

/-- The `L²(ouMeasure a₀)` norm of the constant function `1`. -/
noncomputable def ouConstOneNorm (ha₀ : 0 < a₀) : ℝ :=
  haveI := isFiniteMeasure_ouMeasure ha₀
  ‖(memLp_const (1 : ℂ) (μ := ouMeasure a₀) (p := 2)).toLp (fun _ : ℝ => (1 : ℂ))‖

/-- Pointwise bound on `ouRepD` from the graph norm on `ouDomain ha₀`. -/
lemma norm_ouRepD_le_graph (ha₀ : 0 < a₀) (u : ouDomain ha₀) {x : ℝ} (hx : 0 ≤ x) :
    ‖ouRepD ha₀ (u : Lp ℂ 2 (ouMeasure a₀)) x‖ ≤
      (ouW a₀ x)⁻¹ * ouConstOneNorm ha₀ * ‖ouGen ha₀ u‖ := by
  have := isFiniteMeasure_ouMeasure ha₀
  have hflux := (ouRep_domain ha₀ u).2.2.2 x hx
  have hwpos : 0 < ouW a₀ x := ouW_pos a₀ x
  set ind : ℝ → ℂ := (Ioc (0 : ℝ) x).indicator (fun _ => (1 : ℂ))
  have hind_mem : MemLp ind 2 (ouMeasure a₀) :=
    (memLp_const (1 : ℂ)).indicator measurableSet_Ioc.nullMeasurableSet
  have h1_mem : MemLp (fun _ : ℝ => (1 : ℂ)) 2 (ouMeasure a₀) := memLp_const (1 : ℂ)
  have hind_le : ‖hind_mem.toLp ind‖ ≤ ouConstOneNorm ha₀ := by
    unfold ouConstOneNorm
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono h1_mem.eLpNorm_lt_top.ne
      (eLpNorm_indicator_le (f := fun _ : ℝ => (1 : ℂ)) measurableSet_Ioc.nullMeasurableSet)
  have hinner : inner ℂ (hind_mem.toLp ind) (ouGen ha₀ u) =
      ∫ t in Ioc 0 x, (ouGen ha₀ u : ℝ → ℂ) t ∂(ouMeasure a₀) := by
    rw [L2.inner_def]
    have h1 : ∫ t, inner ℂ ((hind_mem.toLp ind : ℝ → ℂ) t) ((ouGen ha₀ u : ℝ → ℂ) t) ∂(ouMeasure a₀) =
        ∫ t, (Ioc (0 : ℝ) x).indicator (fun s => (ouGen ha₀ u : ℝ → ℂ) s) t ∂(ouMeasure a₀) := by
      refine integral_congr_ae ?_
      filter_upwards [hind_mem.coeFn_toLp] with t ht
      rw [ht]
      dsimp only [ind]
      by_cases htm : t ∈ Ioc (0 : ℝ) x
      · simp [Set.indicator_of_mem htm]
      · simp [Set.indicator_of_notMem htm]
    rw [h1, integral_indicator measurableSet_Ioc]
  have hnorm_flux : ‖(ouW a₀ x : ℂ) * ouRepD ha₀ (u : Lp ℂ 2 (ouMeasure a₀)) x‖ ≤
      ouConstOneNorm ha₀ * ‖ouGen ha₀ u‖ := by
    rw [hflux, ← hinner]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hind_le (norm_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos] at hnorm_flux
  have := mul_le_mul_of_nonneg_left hnorm_flux (inv_nonneg.mpr hwpos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul, ← mul_assoc] at this

/-- Evaluation of the first spatial derivative component `ouRepD` at `x ≥ 0` on `dom0Submodule ha₀`. -/
noncomputable def dom0EvDU (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) : dom0Submodule ha₀ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ouRepD ha₀ (dom0Incl ha₀ w).1 x
      map_add' := fun w₁ w₂ => by
        rw [map_add, Prod.fst_add]
        let u₁ : ouDomain ha₀ := ⟨(dom0Incl ha₀ w₁).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₁).2).1⟩
        let u₂ : ouDomain ha₀ := ⟨(dom0Incl ha₀ w₂).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₂).2).1⟩
        exact CentralSp.ouRepD_add_of_ouDomain ha₀ u₁ u₂ hx
      map_smul' := fun c w => by
        rw [RingHom.id_apply, map_smul, Prod.smul_fst]
        let u : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
        exact CentralSp.ouRepD_smul_of_ouDomain ha₀ c u hx }
    ((ouW a₀ x)⁻¹ * ouConstOneNorm ha₀) fun w => by
      let u : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
      have h1 := norm_ouRepD_le_graph ha₀ u hx
      have hg : ouGen ha₀ u = (dom0Gen ha₀ w).1 :=
        (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ w)).symm
      rw [hg] at h1
      have h2 : ‖(dom0Gen ha₀ w).1‖ ≤ ‖w‖ :=
        (norm_fst_le (dom0Gen ha₀ w)).trans (norm_dom0Gen_le ha₀ w)
      have hc : 0 ≤ (ouW a₀ x)⁻¹ * ouConstOneNorm ha₀ := by
        unfold ouConstOneNorm; exact mul_nonneg (inv_nonneg.mpr (ouW_pos a₀ x).le) (norm_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)

/-- Evaluation of the second spatial derivative component `ouRepD` at `x ≥ 0` on `dom0Submodule ha₀`. -/
noncomputable def dom0EvDV (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) : dom0Submodule ha₀ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ouRepD ha₀ (dom0Incl ha₀ w).2 x
      map_add' := fun w₁ w₂ => by
        rw [map_add, Prod.snd_add]
        let u₁ : ouDomain ha₀ := ⟨(dom0Incl ha₀ w₁).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₁).2).2⟩
        let u₂ : ouDomain ha₀ := ⟨(dom0Incl ha₀ w₂).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₂).2).2⟩
        exact CentralSp.ouRepD_add_of_ouDomain ha₀ u₁ u₂ hx
      map_smul' := fun c w => by
        rw [RingHom.id_apply, map_smul, Prod.smul_snd]
        let u : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
        exact CentralSp.ouRepD_smul_of_ouDomain ha₀ c u hx }
    ((ouW a₀ x)⁻¹ * ouConstOneNorm ha₀) fun w => by
      let u : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
      have h1 := norm_ouRepD_le_graph ha₀ u hx
      have hg : ouGen ha₀ u = (dom0Gen ha₀ w).2 :=
        (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ w)).symm
      rw [hg] at h1
      have h2 : ‖(dom0Gen ha₀ w).2‖ ≤ ‖w‖ :=
        (norm_snd_le (dom0Gen ha₀ w)).trans (norm_dom0Gen_le ha₀ w)
      have hc : 0 ≤ (ouW a₀ x)⁻¹ * ouConstOneNorm ha₀ := by
        unfold ouConstOneNorm; exact mul_nonneg (inv_nonneg.mpr (ouW_pos a₀ x).le) (norm_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)

lemma dom0EvDU_apply (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) (w : dom0Submodule ha₀) :
    dom0EvDU ha₀ hx w = ouRepD ha₀ (dom0Incl ha₀ w).1 x := rfl

lemma dom0EvDV_apply (ha₀ : 0 < a₀) {x : ℝ} (hx : 0 ≤ x) (w : dom0Submodule ha₀) :
    dom0EvDV ha₀ hx w = ouRepD ha₀ (dom0Incl ha₀ w).2 x := rfl

end EvalD

/-! ### Section 2: General polynomial-envelope ODE engine + `phiDotU/V` polynomial envelope & `C¹` in EVERY `X²_b` -/

section ModePolyEnv

/-- Polynomial barrier derivatives for `(1 + x)^k`. -/
private lemma polyBarrier_derivs (k : ℕ) (x : ℝ) :
    deriv (fun t : ℝ => (1 + t) ^ k) x = (k : ℝ) * (1 + x) ^ (k - 1) ∧
    DifferentiableAt ℝ (deriv (fun t : ℝ => (1 + t) ^ k)) x ∧
    deriv (deriv (fun t : ℝ => (1 + t) ^ k)) x =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 + x) ^ (k - 2) := by
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => (1 + s) ^ k) t = (k : ℝ) * (1 + t) ^ (k - 1) := fun t => by
    have hd : HasDerivAt (fun s : ℝ => (1 + s) ^ k) ((k : ℝ) * (1 + t) ^ (k - 1)) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).const_add 1).fun_pow k
    exact hd.deriv
  refine ⟨h1 x, ?_, ?_⟩
  · rw [show deriv (fun t : ℝ => (1 + t) ^ k) = fun t : ℝ => (k : ℝ) * (1 + t) ^ (k - 1) from funext h1]
    exact (((differentiableAt_id.const_add 1).pow (k - 1)).const_mul (k : ℝ))
  · rw [show deriv (fun t : ℝ => (1 + t) ^ k) = fun t : ℝ => (k : ℝ) * (1 + t) ^ (k - 1) from funext h1]
    have hd2 : HasDerivAt (fun t : ℝ => (k : ℝ) * (1 + t) ^ (k - 1))
        ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + x) ^ (k - 1 - 1))) x := by
      simpa [mul_one] using (((hasDerivAt_id' x).const_add 1).fun_pow (k - 1)).const_mul (k : ℝ)
    rw [hd2.deriv, Nat.sub_sub]
    ring

/-- Gaussian barrier derivatives for `expSq (3 * a₀ / 8)`. -/
private lemma gaussBarrier_derivs (a₀ x : ℝ) :
    deriv (expSq (3 * a₀ / 8)) x = 3 * a₀ / 4 * x * expSq (3 * a₀ / 8) x ∧
    deriv (deriv (expSq (3 * a₀ / 8))) x =
      (3 * a₀ / 4 + 9 * a₀ ^ 2 / 16 * x ^ 2) * expSq (3 * a₀ / 8) x := by
  have h1 : ∀ t, deriv (expSq (3 * a₀ / 8)) t = 3 * a₀ / 4 * t * expSq (3 * a₀ / 8) t := fun t => by
    rw [(hasDerivAt_expSq _ t).deriv]; ring
  refine ⟨h1 x, ?_⟩
  have hf : deriv (expSq (3 * a₀ / 8)) = fun t => 3 * a₀ / 4 * t * expSq (3 * a₀ / 8) t := funext h1
  rw [hf]
  have h : HasDerivAt (fun t => 3 * a₀ / 4 * t * expSq (3 * a₀ / 8) t)
      (3 * a₀ / 4 * 1 * expSq (3 * a₀ / 8) x +
        3 * a₀ / 4 * x * (2 * (3 * a₀ / 8) * x * expSq (3 * a₀ / 8) x)) x :=
    ((hasDerivAt_id x).const_mul (3 * a₀ / 4)).mul (hasDerivAt_expSq (3 * a₀ / 8) x)
  rw [h.deriv]; ring

/-- Sequence `xs n → ∞` with `(|ouRep W.1 (xs n)| + |ouRep W.2 (xs n)|) / expSq (3 a₀ / 8) (xs n) → 0`
for any `W ∈ (ouDomain ha₀)²`. -/
private lemma exists_seq_ouRep_div_expSq_tendsto_zero {a₀ : ℝ} (ha₀ : 0 < a₀)
    (w : dom0Submodule ha₀) :
    ∃ xs : ℕ → ℝ, Tendsto xs atTop atTop ∧
      Tendsto (fun n => (‖ouRep ha₀ (dom0Incl ha₀ w).1 (xs n)‖ +
          ‖ouRep ha₀ (dom0Incl ha₀ w).2 (xs n)‖) / expSq (3 * a₀ / 8) (xs n)) atTop (𝓝 0) := by
  set W := dom0Incl ha₀ w
  have hf1 : W.1 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨W.1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
  have hf2 : W.2 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨W.2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
  set g : ℝ → ℝ := expSq (3 * a₀ / 8)
  have hgpos : ∀ x, 0 < g x := fun x => expSq_pos _ x
  set Fsq : ℝ → ℝ := fun x =>
    (‖ouRep ha₀ W.1 (max x 0)‖ ^ 2 + ‖ouRep ha₀ W.2 (max x 0)‖ ^ 2) * ouW a₀ (max x 0)
  have hFsq_c : Continuous Fsq := by
    have hm : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
    have hmI : ∀ x : ℝ, max x 0 ∈ Ici (0 : ℝ) := fun x => le_max_right x 0
    have c1 := (ouRep_spec ha₀ hf1).1.comp_continuous hm hmI
    have c2 := (ouRep_spec ha₀ hf2).1.comp_continuous hm hmI
    exact ((c1.norm.pow 2).add (c2.norm.pow 2)).mul ((continuous_ouW a₀).comp hm)
  have hint_sq : Integrable (fun x => ‖ouRep ha₀ W.1 x‖ ^ 2 + ‖ouRep ha₀ W.2 x‖ ^ 2) (ouMeasure a₀) := by
    have i1 := (Lp.memLp W.1).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have i2 := (Lp.memLp W.2).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at i1 i2
    refine (i1.add i2).congr ?_
    filter_upwards [(ouRep_spec ha₀ hf1).2.1, (ouRep_spec ha₀ hf2).2.1] with x h1 h2
    simp only [Pi.add_apply]; rw [h1, h2]
  have hFI : IntegrableOn Fsq (Ioi 0) := by
    refine (integrableOn_ouW_mul ha₀ hint_sq).congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only [Fsq]; rw [max_eq_left (le_of_lt (mem_Ioi.mp hx))]; ring
  have hεt : Tendsto (fun n : ℕ => ∫ x in (n : ℝ)..(n + 1 : ℝ), Fsq x) atTop (𝓝 0) := by
    have t1 := intervalIntegral_tendsto_integral_Ioi 0 hFI
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    have t0 := intervalIntegral_tendsto_integral_Ioi 0 hFI tendsto_natCast_atTop_atTop
    have hsub := t1.sub t0
    rw [sub_self] at hsub
    refine hsub.congr fun n => ?_
    rw [intervalIntegral.integral_interval_sub_left
      (hFsq_c.intervalIntegrable _ _) (hFsq_c.intervalIntegrable _ _)]
  choose xs hxs hFx using fun n : ℕ => exists_le_interval_integral (α := (n : ℝ)) hFsq_c
  have hxs0 : ∀ n, 0 ≤ xs n := fun n => le_trans (Nat.cast_nonneg n) (hxs n).1
  refine ⟨xs, tendsto_atTop_mono (fun n => (hxs n).1) tendsto_natCast_atTop_atTop, ?_⟩
  have hratio : ∀ x, 0 ≤ x → (‖ouRep ha₀ W.1 x‖ + ‖ouRep ha₀ W.2 x‖) / g x ≤ √(2 * Fsq x) := by
    intro x hx
    rw [Real.le_sqrt (div_nonneg (by positivity) (hgpos x).le)
      (by dsimp only [Fsq]; have := ouW_pos a₀ (max x 0); positivity)]
    dsimp only [Fsq]; rw [max_eq_left hx]
    have hg2 : ouW a₀ x * g x ^ 2 ≥ 1 := by
      rw [show g x ^ 2 = g x * g x from sq (g x), ouW_eq_exp]
      dsimp only [g]; unfold expSq
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [sq_nonneg x, ha₀.le])
    have hS : (‖ouRep ha₀ W.1 x‖ + ‖ouRep ha₀ W.2 x‖) ^ 2 ≤
        2 * (‖ouRep ha₀ W.1 x‖ ^ 2 + ‖ouRep ha₀ W.2 x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ouRep ha₀ W.1 x‖ - ‖ouRep ha₀ W.2 x‖)]
    rw [div_pow, div_le_iff₀ (by have := hgpos x; positivity)]
    have hQ : 0 ≤ ‖ouRep ha₀ W.1 x‖ ^ 2 + ‖ouRep ha₀ W.2 x‖ ^ 2 := by positivity
    nlinarith
  have hs : Tendsto (fun n : ℕ => √(2 * ∫ x in (n : ℝ)..(n + 1 : ℝ), Fsq x)) atTop (𝓝 0) := by
    have h2 := hεt.const_mul 2; rw [mul_zero] at h2
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero] at h3
  refine squeeze_zero (fun n => div_nonneg (by positivity) (hgpos _).le) (fun n => ?_) hs
  exact (hratio (xs n) (hxs0 n)).trans (Real.sqrt_le_sqrt (by linarith [hFx n]))

set_option maxHeartbeats 800000 in
/-- **General drift-dominated polynomial bound for a real `2 × 2` system in `dom0Submodule ha₀`**
with ANY bounded coefficients (`|c_i|, |e_i| ≤ M₀`) and quadratic forcing (`|f_i| ≤ C_f (1 + x)²`),
provided the drift `a ≥ (7/8) a₀` and `ν ∈ [1/2, 1]`. -/
private lemma poly_bound_of_bounded_system {a₀ a ν M₀ Cf Mw : ℝ}
    (ha₀ : 0 < a₀) (ha : (7 / 8 : ℝ) * a₀ ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hM₀ : 0 ≤ M₀) (hCf : 0 ≤ Cf) (hMw : 0 ≤ Mw)
    (w : dom0Submodule ha₀) (hw_norm : ‖w‖ ≤ Mw)
    {c₁ c₂ e₁ e₂ f₁ f₂ : ℝ → ℝ}
    (hc₁ : ∀ x > 0, |c₁ x| ≤ M₀) (hc₂ : ∀ x > 0, |c₂ x| ≤ M₀)
    (he₁ : ∀ x > 0, |e₁ x| ≤ M₀) (he₂ : ∀ x > 0, |e₂ x| ≤ M₀)
    (hf₁ : ∀ x > 0, |f₁ x| ≤ Cf * (1 + x) ^ 2) (hf₂ : ∀ x > 0, |f₂ x| ≤ Cf * (1 + x) ^ 2)
    (hode1 : ∀ x > 0, HasDerivAt (fun t => (ouRepD ha₀ (dom0Incl ha₀ w).1 t).re)
      ((a * x / ν) * (ouRepD ha₀ (dom0Incl ha₀ w).1 x).re +
        c₁ x * (ouRep ha₀ (dom0Incl ha₀ w).1 x).re -
        e₁ x * (ouRep ha₀ (dom0Incl ha₀ w).2 x).re + f₁ x) x)
    (hode2 : ∀ x > 0, HasDerivAt (fun t => (ouRepD ha₀ (dom0Incl ha₀ w).2 t).re)
      ((a * x) * (ouRepD ha₀ (dom0Incl ha₀ w).2 x).re +
        c₂ x * (ouRep ha₀ (dom0Incl ha₀ w).2 x).re -
        e₂ x * (ouRep ha₀ (dom0Incl ha₀ w).1 x).re + f₂ x) x) :
    let k : ℕ := max 4 (Nat.ceil (16 * (2 * M₀ + 2) / (7 * a₀)) + 1)
    let R : ℝ := max (max 2 (k : ℝ)) (Real.sqrt (32 * (3 * a₀ / 4 + 2 * M₀ + 1) / (3 * a₀ ^ 2)) + 1)
    let A : ℝ := max (9 * Real.exp (a₀ * (R + 1) ^ 2 / 4) * Mw) (Cf + 1)
    ∀ x ≥ 0, |(ouRep ha₀ (dom0Incl ha₀ w).1 x).re| ≤ A * (1 + x) ^ k ∧
      |(ouRep ha₀ (dom0Incl ha₀ w).2 x).re| ≤ A * (1 + x) ^ k := by
  intro k R A
  have ha_pos : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk2 : 2 ≤ k := le_trans (by norm_num) hk4
  have hk_real : 16 * (2 * M₀ + 2) / (7 * a₀) ≤ (k : ℝ) := by
    have h1 : Nat.ceil (16 * (2 * M₀ + 2) / (7 * a₀)) ≤ k :=
      le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hk_drift : 2 * M₀ + 2 ≤ 7 * a₀ / 16 * (k : ℝ) := by
    have h1 : 0 < 7 * a₀ := by positivity
    have h2 := (div_le_iff₀ h1).mp hk_real
    linarith
  have hR2 : 2 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRk : (k : ℝ) ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_gauss : 3 * a₀ / 4 + 2 * M₀ + 1 ≤ 3 * a₀ ^ 2 / 32 * R ^ 2 := by
    have hsq : Real.sqrt (32 * (3 * a₀ / 4 + 2 * M₀ + 1) / (3 * a₀ ^ 2)) ≤ R := by
      linarith [le_max_right (max (2 : ℝ) (k : ℝ))
        (Real.sqrt (32 * (3 * a₀ / 4 + 2 * M₀ + 1) / (3 * a₀ ^ 2)) + 1)]
    have hnn : 0 ≤ 32 * (3 * a₀ / 4 + 2 * M₀ + 1) / (3 * a₀ ^ 2) := by positivity
    have h2 : 32 * (3 * a₀ / 4 + 2 * M₀ + 1) / (3 * a₀ ^ 2) ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rwa [Real.sq_sqrt hnn] at this
    have h3 := (div_le_iff₀ (by positivity : 0 < 3 * a₀ ^ 2)).mp h2
    linarith
  have hR0 : 0 < R := by linarith
  have hA0 : 0 ≤ A := le_trans (by positivity) (le_max_right _ _)
  set y₁ : ℝ → ℝ := fun x => (ouRep ha₀ (dom0Incl ha₀ w).1 x).re
  set y₂ : ℝ → ℝ := fun x => (ouRep ha₀ (dom0Incl ha₀ w).2 x).re
  set z₁ : ℝ → ℝ := fun x => (ouRepD ha₀ (dom0Incl ha₀ w).1 x).re
  set z₂ : ℝ → ℝ := fun x => (ouRepD ha₀ (dom0Incl ha₀ w).2 x).re
  have hbound_le : ∀ x, 0 ≤ x → x ≤ R → |y₁ x| ≤ A ∧ |y₂ x| ≤ A := by
    intro x hx hxR
    have hexp : Real.exp (a₀ * (x + 1) ^ 2 / 4) ≤ Real.exp (a₀ * (R + 1) ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have : (x + 1) ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this ha₀.le
      linarith
    have h1 := norm_ouRep_le_graph ha₀
      ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩ hx
      ((norm_fst_le (dom0Incl ha₀ w)).trans ((norm_dom0Incl_le ha₀ w).trans hw_norm))
      (by
        have hg : ouGen ha₀ ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩ =
            (dom0Gen ha₀ w).1 := (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ w)).symm
        rw [hg]
        exact (norm_fst_le (dom0Gen ha₀ w)).trans ((norm_dom0Gen_le ha₀ w).trans hw_norm))
    have h2 := norm_ouRep_le_graph ha₀
      ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩ hx
      ((norm_snd_le (dom0Incl ha₀ w)).trans ((norm_dom0Incl_le ha₀ w).trans hw_norm))
      (by
        have hg : ouGen ha₀ ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩ =
            (dom0Gen ha₀ w).2 := (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ w)).symm
        rw [hg]
        exact (norm_snd_le (dom0Gen ha₀ w)).trans ((norm_dom0Gen_le ha₀ w).trans hw_norm))
    have hA1 : 9 * Real.exp (a₀ * (R + 1) ^ 2 / 4) * Mw ≤ A := le_max_left _ _
    constructor
    · calc |y₁ x| ≤ ‖ouRep ha₀ (dom0Incl ha₀ w).1 x‖ := Complex.abs_re_le_norm _
        _ ≤ 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * Mw := h1
        _ ≤ 9 * Real.exp (a₀ * (R + 1) ^ 2 / 4) * Mw := by gcongr
        _ ≤ A := hA1
    · calc |y₂ x| ≤ ‖ouRep ha₀ (dom0Incl ha₀ w).2 x‖ := Complex.abs_re_le_norm _
        _ ≤ 9 * Real.exp (a₀ * (x + 1) ^ 2 / 4) * Mw := h2
        _ ≤ 9 * Real.exp (a₀ * (R + 1) ^ 2 / 4) * Mw := by gcongr
        _ ≤ A := hA1
  -- Derivative chains for `y₁, y₂` on `(0, ∞)`
  let hu1 : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
  let hu2 : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
  have hy1 : ∀ x > 0, HasDerivAt y₁ (z₁ x) x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha₀ hu1).2.2.1 x hx)
  have hy2 : ∀ x > 0, HasDerivAt y₂ (z₂ x) x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha₀ hu2).2.2.1 x hx)
  have hdd1 : ∀ x > 0, deriv y₁ x = z₁ x ∧ DifferentiableAt ℝ (deriv y₁) x ∧
      deriv (deriv y₁) x = (a * x / ν) * z₁ x + c₁ x * y₁ x - e₁ x * y₂ x + f₁ x := fun x hx => by
    have hev : deriv y₁ =ᶠ[𝓝 x] z₁ := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using (hy1 t ht).deriv
    have hd := (hode1 x hx).congr_of_eventuallyEq hev
    exact ⟨(hy1 x hx).deriv, hd.differentiableAt, hd.deriv⟩
  have hdd2 : ∀ x > 0, deriv y₂ x = z₂ x ∧ DifferentiableAt ℝ (deriv y₂) x ∧
      deriv (deriv y₂) x = (a * x) * z₂ x + c₂ x * y₂ x - e₂ x * y₁ x + f₂ x := fun x hx => by
    have hev : deriv y₂ =ᶠ[𝓝 x] z₂ := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using (hy2 t ht).deriv
    have hd := (hode2 x hx).congr_of_eventuallyEq hev
    exact ⟨(hy2 x hx).deriv, hd.differentiableAt, hd.deriv⟩
  -- Apply `outer_poly_bounded` on `[R, ∞)`
  set B : ℝ → ℝ := fun x => (1 + x) ^ k
  set g : ℝ → ℝ := expSq (3 * a₀ / 8)
  have hBpos : ∀ x ∈ Ici R, 0 < B x := fun x hx => pow_pos (by linarith [mem_Ici.mp hx]) k
  have hgpos : ∀ x ∈ Ici R, 0 < g x := fun x _ => expSq_pos _ x
  have hνi : 1 ≤ ν⁻¹ := one_le_inv₀ hν0 |>.mpr hν2
  have hMB_common : ∀ t ∈ Ioi R,
      deriv (deriv B) t - a * t * deriv B t + 2 * M₀ * B t ≤ -B t := by
    intro t ht
    have htR : R < t := mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    have htk : (k : ℝ) ≤ t := by linarith
    obtain ⟨hB1, -, hB2⟩ := polyBarrier_derivs k t
    rw [hB1, hB2]
    have hpow2 : (1 + t) ^ k = (1 + t) ^ 2 * (1 + t) ^ (k - 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow1 : (1 + t) ^ k = (1 + t) * (1 + t) ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hterm2 : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 + t) ^ (k - 2) ≤ B t := by
      dsimp only [B]
      rw [hpow2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have : (k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hterm1 : (7 * a₀ / 16 * (k : ℝ)) * B t ≤ a * t * ((k : ℝ) * (1 + t) ^ (k - 1)) := by
      dsimp only [B]
      rw [hpow1]
      have htx : (1 + t) / 2 ≤ t := by linarith
      have hat : 7 * a₀ / 16 * (1 + t) ≤ a * t := by nlinarith
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hp0 : 0 ≤ (1 + t) ^ (k - 1) := by positivity
      calc 7 * a₀ / 16 * (k : ℝ) * ((1 + t) * (1 + t) ^ (k - 1))
          = (7 * a₀ / 16 * (1 + t)) * ((k : ℝ) * (1 + t) ^ (k - 1)) := by ring
        _ ≤ (a * t) * ((k : ℝ) * (1 + t) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right hat (mul_nonneg hk0 hp0)
    have hB0 : 0 ≤ B t := (hBpos t (le_of_lt htR)).le
    have hcoef : (2 * M₀ + 2) * B t ≤ (7 * a₀ / 16 * (k : ℝ)) * B t :=
      mul_le_mul_of_nonneg_right hk_drift hB0
    linarith
  have hMB1 : ∀ t ∈ Ioi R, deriv (deriv B) t + (-(a * t) / ν) * deriv B t -
      c₁ t * B t + M₀ * B t ≤ -B t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hR0 (mem_Ioi.mp ht)
    have hB0 : 0 ≤ B t := (hBpos t (le_of_lt (mem_Ioi.mp ht))).le
    have hBd0 : 0 ≤ deriv B t := by rw [(polyBarrier_derivs k t).1]; positivity
    have hdrift : (-(a * t) / ν) * deriv B t ≤ -(a * t) * deriv B t := by
      rw [div_eq_mul_inv]
      have : a * t * deriv B t ≤ a * t * ν⁻¹ * deriv B t :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hνi) hBd0
      linarith
    have hc : -c₁ t ≤ M₀ := by linarith [(abs_le.mp (hc₁ t ht0)).1]
    have hcB : -c₁ t * B t ≤ M₀ * B t := mul_le_mul_of_nonneg_right hc hB0
    linarith only [hMB_common t ht, hdrift, hcB]
  have hMB2 : ∀ t ∈ Ioi R, deriv (deriv B) t + (-(a * t)) * deriv B t -
      c₂ t * B t + M₀ * B t ≤ -B t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hR0 (mem_Ioi.mp ht)
    have hB0 : 0 ≤ B t := (hBpos t (le_of_lt (mem_Ioi.mp ht))).le
    have hc : -c₂ t ≤ M₀ := by linarith [(abs_le.mp (hc₂ t ht0)).1]
    have hcB : -c₂ t * B t ≤ M₀ * B t := mul_le_mul_of_nonneg_right hc hB0
    linarith only [hMB_common t ht, hcB]
  have hG_common : ∀ t ∈ Ioi R,
      deriv (deriv g) t - a * t * deriv g t + 2 * M₀ * g t ≤ 0 := by
    intro t ht
    have htR : R < t := mem_Ioi.mp ht
    have ht0 : 0 < t := lt_trans hR0 htR
    have hgt : 0 < g t := expSq_pos _ t
    obtain ⟨hg1, hg2⟩ := gaussBarrier_derivs a₀ t
    rw [hg1, hg2]
    have hat : 7 / 8 * a₀ * t * (3 * a₀ / 4 * t * g t) ≤ a * t * (3 * a₀ / 4 * t * g t) := by
      have h1 : 0 ≤ t * (3 * a₀ / 4 * t * g t) := by positivity
      nlinarith
    have hR2t : R ^ 2 ≤ t ^ 2 := by nlinarith
    have hquad : 3 * a₀ / 4 + 2 * M₀ ≤ 3 * a₀ ^ 2 / 32 * t ^ 2 := by
      have : 3 * a₀ ^ 2 / 32 * R ^ 2 ≤ 3 * a₀ ^ 2 / 32 * t ^ 2 :=
        mul_le_mul_of_nonneg_left hR2t (by positivity)
      linarith
    have hfac : (3 * a₀ / 4 + 9 * a₀ ^ 2 / 16 * t ^ 2) * g t -
        7 / 8 * a₀ * t * (3 * a₀ / 4 * t * g t) + 2 * M₀ * g t =
        (3 * a₀ / 4 + 2 * M₀ - 3 * a₀ ^ 2 / 32 * t ^ 2) * g t := by ring
    have hnonpos : (3 * a₀ / 4 + 2 * M₀ - 3 * a₀ ^ 2 / 32 * t ^ 2) * g t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hgt.le
    linarith
  have hG1 : ∀ t ∈ Ioi R, deriv (deriv g) t + (-(a * t) / ν) * deriv g t -
      c₁ t * g t + M₀ * g t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := lt_trans hR0 (mem_Ioi.mp ht)
    have hgt : 0 < g t := expSq_pos _ t
    have hgd0 : 0 ≤ deriv g t := by rw [(gaussBarrier_derivs a₀ t).1]; positivity
    have hdrift : (-(a * t) / ν) * deriv g t ≤ -(a * t) * deriv g t := by
      rw [div_eq_mul_inv]
      have : a * t * deriv g t ≤ a * t * ν⁻¹ * deriv g t :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hνi) hgd0
      linarith
    have hc : -c₁ t ≤ M₀ := by linarith [(abs_le.mp (hc₁ t ht0)).1]
    have hcg : -c₁ t * g t ≤ M₀ * g t := mul_le_mul_of_nonneg_right hc hgt.le
    linarith [hG_common t ht]
  have hG2 : ∀ t ∈ Ioi R, deriv (deriv g) t + (-(a * t)) * deriv g t -
      c₂ t * g t + M₀ * g t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := lt_trans hR0 (mem_Ioi.mp ht)
    have hgt : 0 < g t := expSq_pos _ t
    have hc : -c₂ t ≤ M₀ := by linarith [(abs_le.mp (hc₂ t ht0)).1]
    have hcg : -c₂ t * g t ≤ M₀ * g t := mul_le_mul_of_nonneg_right hc hgt.le
    linarith [hG_common t ht]
  obtain ⟨xs, hxsT, hxsLim⟩ := exists_seq_ouRep_div_expSq_tendsto_zero ha₀ w
  have hlimY : Tendsto (fun n => (|y₁ (xs n)| + |y₂ (xs n)|) / g (xs n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (by positivity) (expSq_pos _ _).le) (fun n => ?_) hxsLim
    exact div_le_div_of_nonneg_right
      (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)) (expSq_pos _ _).le
  have hA_cf : Cf ≤ A := le_trans (by linarith) (le_max_right _ _)
  have hBR1 : 1 ≤ B R := one_le_pow₀ (by linarith)
  have htail : ∀ x, R ≤ x → |y₁ x| ≤ A * B x ∧ |y₂ x| ≤ A * B x :=
    Dyn.PF.outer_poly_bounded (R := R) (A := A) (y₁ := y₁) (y₂ := y₂)
      (b₁ := fun t => -(a * t) / ν) (b₂ := fun t => -(a * t))
      (c₁ := c₁) (c₂ := c₂) (e₁ := e₁) (e₂ := e₂)
      (d₁ := fun _ => M₀) (d₂ := fun _ => M₀)
      (f₁ := f₁) (f₂ := f₂) (h₁ := fun t => Cf * B t) (h₂ := fun t => Cf * B t)
      (B := B) (g := g) (U := Ioi (R / 2))
      hA0 isOpen_Ioi (fun t ht => by rw [mem_Ici] at ht; rw [mem_Ioi]; linarith)
      (fun t ht => (hy1 t (by rw [mem_Ioi] at ht; linarith)).differentiableAt)
      (fun t ht => (hdd1 t (lt_trans hR0 (mem_Ioi.mp ht))).2.1)
      (fun t ht => (hy2 t (by rw [mem_Ioi] at ht; linarith)).differentiableAt)
      (fun t ht => (hdd2 t (lt_trans hR0 (mem_Ioi.mp ht))).2.1)
      (fun t _ => (differentiableAt_id.const_add 1).pow k)
      (fun t _ => (polyBarrier_derivs k t).2.1)
      (fun t _ => (hasDerivAt_expSq _ t).differentiableAt)
      (fun t _ => by
        rw [show deriv g = fun s => 3 * a₀ / 4 * s * expSq (3 * a₀ / 8) s from
          funext fun s => (gaussBarrier_derivs a₀ s).1]
        exact (differentiableAt_id.const_mul _).mul (hasDerivAt_expSq _ t).differentiableAt)
      (fun t ht => by
        obtain ⟨d1, -, d2⟩ := hdd1 t (lt_trans hR0 (mem_Ioi.mp ht))
        rw [d1, d2]; ring)
      (fun t ht => by
        obtain ⟨d1, -, d2⟩ := hdd2 t (lt_trans hR0 (mem_Ioi.mp ht))
        rw [d1, d2]; ring)
      (fun t ht => he₁ t (lt_trans hR0 (mem_Ioi.mp ht)))
      (fun t ht => he₂ t (lt_trans hR0 (mem_Ioi.mp ht)))
      (fun t ht => (hf₁ t (lt_trans hR0 (mem_Ioi.mp ht))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [mem_Ioi.mp ht]) hk2) hCf))
      (fun t ht => (hf₂ t (lt_trans hR0 (mem_Ioi.mp ht))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [mem_Ioi.mp ht]) hk2) hCf))
      hBpos hgpos
      (fun t ht => lt_of_le_of_lt (hMB1 t ht) (neg_lt_zero.mpr (hBpos t (le_of_lt (mem_Ioi.mp ht)))))
      (fun t ht => lt_of_le_of_lt (hMB2 t ht) (neg_lt_zero.mpr (hBpos t (le_of_lt (mem_Ioi.mp ht)))))
      (fun t ht => by
        have h1 := mul_le_mul_of_nonneg_left (hMB1 t ht) hA0
        have h2 := mul_le_mul_of_nonneg_right hA_cf (hBpos t (le_of_lt (mem_Ioi.mp ht))).le
        linarith)
      (fun t ht => by
        have h1 := mul_le_mul_of_nonneg_left (hMB2 t ht) hA0
        have h2 := mul_le_mul_of_nonneg_right hA_cf (hBpos t (le_of_lt (mem_Ioi.mp ht))).le
        linarith)
      hG1 hG2
      ((hbound_le R hR0.le le_rfl).1.trans (le_mul_of_one_le_right hA0 hBR1))
      ((hbound_le R hR0.le le_rfl).2.trans (le_mul_of_one_le_right hA0 hBR1))
      hxsT hlimY
  -- Combine `[0, R]` and `[R, ∞)`
  intro x hx
  rcases le_or_gt x R with hxR | hxR
  · have hBx1 : 1 ≤ B x := one_le_pow₀ (by linarith)
    exact ⟨(hbound_le x hx hxR).1.trans (le_mul_of_one_le_right hA0 hBx1),
      (hbound_le x hx hxR).2.trans (le_mul_of_one_le_right hA0 hBx1)⟩
  · exact htail x hxR.le

/-- Helper: evaluate a `BoundedContinuousFunction (Ici 0) ℝ` on all of `ℝ` via `max x 0`. -/
private noncomputable def evBcf (g : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ) (x : ℝ) : ℝ :=
  g ⟨max x 0, le_max_right x 0⟩

private lemma continuous_evBcf (g : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ) :
    Continuous (evBcf g) :=
  g.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)

private lemma abs_evBcf_le (g : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ) (x : ℝ) :
    |evBcf g x| ≤ ‖g‖ := by
  have h := g.norm_coe_le_norm ⟨max x 0, le_max_right x 0⟩
  rwa [Real.norm_eq_abs] at h

set_option maxHeartbeats 2800000 in
/-- **Pointwise `C¹` regularity and locally uniform polynomial envelope of `phiDotU / phiDotV`**
for ALL five modes `i : ModeIdx` of `Φ : FinalData ν wPin`. -/
private theorem phi_pointwise_C1_and_poly_env_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (hNamed : IsNamed PF lamFn) (G : SmoothModes PF lamFn) (hg : ∀ i β, G.g i β = 1) :
    ∃ βstar : ℝ, max βmin G.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ (β₀ : ℝ) (h₀ : βmin ≤ β₀), βstar < β₀ → ∀ i : ModeIdx,
        ∃ (δ : ℝ) (k : ℕ) (A : ℝ), 0 < δ ∧ 0 ≤ A ∧
          (∀ β ∈ ball β₀ δ, βmin ≤ β ∧ βstar < β) ∧
          (∀ β ∈ ball β₀ δ,
            ContinuousOn (phiDotU PF β i) (Ici 0) ∧
            ContinuousOn (phiDotV PF β i) (Ici 0) ∧
            (∀ x ≥ 0, |phiDotU PF β i x| ≤ A * (1 + x) ^ k ∧
              |phiDotV PF β i x| ≤ A * (1 + x) ^ k) ∧
            (∀ x ≥ 0,
              HasDerivAt (fun t => if ht : βmin ≤ t then (PF.five t ht).phiU i x else 0)
                (β⁻¹ * phiDotU PF β i x) β ∧
              HasDerivAt (fun t => if ht : βmin ≤ t then (PF.five t ht).phiV i x else 0)
                (β⁻¹ * phiDotV PF β i x) β) ∧
            (∀ x ≥ 0,
              ContinuousAt (fun t => phiDotU PF t i x) β ∧
              ContinuousAt (fun t => phiDotV PF t i x) β)) ∧
          dom0Incl (PF.coupled β₀ h₀).ha (G.phiDot i h₀) =
            toX2 (refA ν β₀) (phiDotU PF β₀ i) (phiDotV PF β₀ i) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨βop, hop⟩ := Exact.opDom_C1 hνI
  obtain ⟨βcl, hcl⟩ := hNamed.columns_classical
  obtain ⟨Cm, nm, βmb, hCm, hmb⟩ := hNamed.mode_bounds
  obtain ⟨βfh, hfh⟩ := fuelHyp_family
  obtain ⟨βas, has⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨hA_cd, hMu_cd, hP_cd, hE_cd, hR_cd, -⟩ := has ν hνI
  obtain ⟨βsc, ha_cd, hμ_cd, hP_sc, -, -, -⟩ := scalars_C1 hνI
  set βstar : ℝ := max (max (max βmin G.βs) (max βop βcl))
    (max (max βmb βfh) (max (max βas βsc) 2))
  have hβstar_ge : max βmin G.βs ≤ βstar :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hβstar_gt1 : 1 < βstar :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨βstar, hβstar_ge, hβstar_gt1, fun β₀ h₀ hβ₀ i => ?_⟩
  have hβ₀_fh : βfh < β₀ := lt_of_le_of_lt
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hβ₀
  have hβ₀_as : βas < β₀ := lt_of_le_of_lt
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hβ₀
  have hβ₀_sc : βsc < β₀ := lt_of_le_of_lt
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hβ₀
  have hβ₀_s : G.βs < β₀ := lt_of_le_of_lt ((le_max_right _ _).trans hβstar_ge) hβ₀
  have hβ₀_pos : 0 < β₀ := by linarith
  have ha₀ : 0 < refA ν β₀ := (PF.coupled β₀ h₀).ha
  obtain ⟨hEc₀, hFc₀, -, -, -⟩ := hfh β₀ hβ₀_fh.le ν hνI (PF.coupled β₀ h₀)
  have hΦ_ev := eventually_of_contDiffAt_one (G.Φ_C1 i β₀ h₀ hβ₀_s)
  have hlam_ev := eventually_of_contDiffAt_one (G.lam_C1 i β₀ hβ₀_s)
  have hA_ev := eventually_of_contDiffAt_one (hA_cd.contDiffAt (Ici_mem_nhds hβ₀_as))
  have hMu_ev := eventually_of_contDiffAt_one (hMu_cd.contDiffAt (Ici_mem_nhds hβ₀_as))
  have hE_ev := eventually_of_contDiffAt_one (hE_cd.contDiffAt (Ici_mem_nhds hβ₀_as))
  have hR_ev := eventually_of_contDiffAt_one (hR_cd.contDiffAt (Ici_mem_nhds hβ₀_as))
  have hP_cont : ContinuousAt (Dyn.refP ν) β₀ := (hP_sc.continuousOn).continuousAt (Ioi_mem_nhds hβ₀_sc)
  have hA_near : ∀ᶠ β in 𝓝 β₀, |refA ν β - refA ν β₀| < refA ν β₀ / 8 := by
    have h1 : ContinuousAt (fun β => |refA ν β - refA ν β₀|) β₀ :=
      ((hA_ev.self_of_nhds.1.continuousAt).sub continuousAt_const).abs
    refine h1.eventually (gt_mem_nhds ?_)
    show |refA ν β₀ - refA ν β₀| < refA ν β₀ / 8
    rw [sub_self, abs_zero]; positivity
  have hE_bdd_ev : ∀ᶠ β in 𝓝 β₀,
      ‖ProfileC1.refEBcf canonK canonK' ν β‖ ≤ ‖ProfileC1.refEBcf canonK canonK' ν β₀‖ + 1 ∧
      ‖deriv (ProfileC1.refEBcf canonK canonK' ν) β‖ ≤ ‖deriv (ProfileC1.refEBcf canonK canonK' ν) β₀‖ + 1 :=
    (bdd_nhds_loc hE_ev.self_of_nhds.1.continuousAt).and (bdd_nhds_loc hE_ev.self_of_nhds.2)
  have hR_bdd_ev : ∀ᶠ β in 𝓝 β₀,
      ‖ProfileC1.refRBcf canonK canonK' ν β‖ ≤ ‖ProfileC1.refRBcf canonK canonK' ν β₀‖ + 1 ∧
      ‖deriv (ProfileC1.refRBcf canonK canonK' ν) β‖ ≤ ‖deriv (ProfileC1.refRBcf canonK canonK' ν) β₀‖ + 1 :=
    (bdd_nhds_loc hR_ev.self_of_nhds.1.continuousAt).and (bdd_nhds_loc hR_ev.self_of_nhds.2)
  have hSc_bdd_ev : ∀ᶠ β in 𝓝 β₀,
      |lamFn i β| ≤ |lamFn i β₀| + 1 ∧
      |deriv (lamFn i) β| ≤ |deriv (lamFn i) β₀| + 1 ∧
      |refMu ν β| ≤ |refMu ν β₀| + 1 ∧
      |deriv (refMu ν) β| ≤ |deriv (refMu ν) β₀| + 1 ∧
      |deriv (refA ν) β| ≤ |deriv (refA ν) β₀| + 1 ∧
      |Dyn.refP ν β| ≤ |Dyn.refP ν β₀| + 1 ∧
      ‖deriv (G.Φ i β₀ h₀) β‖ ≤ ‖deriv (G.Φ i β₀ h₀) β₀‖ + 1 := by
    refine (bdd_nhds_loc hlam_ev.self_of_nhds.1.continuousAt).and ?_
    refine (bdd_nhds_loc hlam_ev.self_of_nhds.2).and ?_
    refine (bdd_nhds_loc hMu_ev.self_of_nhds.1.continuousAt).and ?_
    refine (bdd_nhds_loc hMu_ev.self_of_nhds.2).and ?_
    refine (bdd_nhds_loc hA_ev.self_of_nhds.2).and ?_
    refine (bdd_nhds_loc hP_cont).and ?_
    exact bdd_nhds_loc hΦ_ev.self_of_nhds.2
  have hgt_ev : ∀ᶠ β in 𝓝 β₀, βstar < β := Ioi_mem_nhds hβ₀
  have hIoo_ev : ∀ᶠ β in 𝓝 β₀, β₀ / 2 < β ∧ β < 2 * β₀ :=
    Ioo_mem_nhds (show β₀ / 2 < β₀ by linarith) (show β₀ < 2 * β₀ by linarith)
  have hball_ev := (((((hgt_ev.and (G.Φ_rep i β₀ h₀ hβ₀_s)).and
    (G.Φ_eig i β₀ h₀ hβ₀_s)).and ((hΦ_ev.and hlam_ev).and (hA_ev.and hMu_ev))).and
    (((hE_ev.and hR_ev).and hA_near).and (hE_bdd_ev.and (hR_bdd_ev.and hSc_bdd_ev)))).and hIoo_ev)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hball_ev
  have hβ_mem : ∀ β ∈ ball β₀ δ, βmin ≤ β ∧ βstar < β := fun β hβ => by
    have hgt : βstar < β := (hball β hβ).1.1.1.1.1
    exact ⟨((le_max_left _ _).trans hβstar_ge).trans hgt.le, hgt⟩
  -- Pointwise derivative and real-valuedness on `ball β₀ δ`
  have hpt_deriv : ∀ β ∈ ball β₀ δ, ∀ x, 0 ≤ x →
      HasDerivAt (fun t => if ht : βmin ≤ t then (PF.five t ht).phiU i x else 0)
        (ouRep ha₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β)).1 x).re β ∧
      HasDerivAt (fun t => if ht : βmin ≤ t then (PF.five t ht).phiV i x else 0)
        (ouRep ha₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β)).2 x).re β ∧
      (ouRep ha₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β)).1 x).im = 0 ∧
      (ouRep ha₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β)).2 x).im = 0 := by
    intro β hβ x hx
    have hΦd : HasDerivAt (G.Φ i β₀ h₀) (deriv (G.Φ i β₀ h₀) β) β := (hball β hβ).1.1.2.1.1.1
    have hEvU := hasDerivAt_clm_const (T := dom0EvU ha₀ hx) hΦd
    have hEvV := hasDerivAt_clm_const (T := dom0EvV ha₀ hx) hΦd
    have heqU : (fun t => dom0EvU ha₀ hx (G.Φ i β₀ h₀ t)) =ᶠ[𝓝 β]
        fun t => ((if ht : βmin ≤ t then (PF.five t ht).phiU i x else 0 : ℝ) : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hβ] with t ht
      have htm := hβ_mem t ht
      have hrep := (hball t ht).1.1.1.1.2 htm.1
      rw [hg i t, Complex.ofReal_one, one_smul] at hrep
      rw [dom0EvU_apply, hrep, dite_eq_left htm.1]
      have ht_cl : βcl ≤ t := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) htm.2.le
      obtain ⟨c1, c2⟩ := hcl t htm.1 ht_cl i
      exact (ouRep_colIn (PF.five t htm.1) i ha₀ c1 c2 x hx).1
    have heqV : (fun t => dom0EvV ha₀ hx (G.Φ i β₀ h₀ t)) =ᶠ[𝓝 β]
        fun t => ((if ht : βmin ≤ t then (PF.five t ht).phiV i x else 0 : ℝ) : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hβ] with t ht
      have htm := hβ_mem t ht
      have hrep := (hball t ht).1.1.1.1.2 htm.1
      rw [hg i t, Complex.ofReal_one, one_smul] at hrep
      rw [dom0EvV_apply, hrep, dite_eq_left htm.1]
      have ht_cl : βcl ≤ t := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) htm.2.le
      obtain ⟨c1, c2⟩ := hcl t htm.1 ht_cl i
      exact (ouRep_colIn (PF.five t htm.1) i ha₀ c1 c2 x hx).2
    have hEvU' := hEvU.congr_of_eventuallyEq heqU.symm
    have hEvV' := hEvV.congr_of_eventuallyEq heqV.symm
    have hreU := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β hEvU'
    have hreV := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β hEvV'
    have himU := Complex.imCLM.hasFDerivAt.comp_hasDerivAt β hEvU'
    have himV := Complex.imCLM.hasFDerivAt.comp_hasDerivAt β hEvV'
    have himU' : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (Complex.imCLM (dom0EvU ha₀ hx (deriv (G.Φ i β₀ h₀) β))) β := by
      refine himU.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im]
    have himV' : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (Complex.imCLM (dom0EvV ha₀ hx (deriv (G.Φ i β₀ h₀) β))) β := by
      refine himV.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im]
    refine ⟨?_, ?_, (himU'.unique (hasDerivAt_const β (0 : ℝ))), (himV'.unique (hasDerivAt_const β (0 : ℝ)))⟩
    · simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, dom0EvU_apply] using hreU
    · simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, dom0EvV_apply] using hreV
  have hphiDot_eq : ∀ β ∈ ball β₀ δ, ∀ x, 0 ≤ x →
      phiDotU PF β i x = β * (ouRep ha₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β)).1 x).re ∧
      phiDotV PF β i x = β * (ouRep ha₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β)).2 x).re := by
    intro β hβ x hx
    obtain ⟨dU, dV, -, -⟩ := hpt_deriv β hβ x hx
    unfold phiDotU phiDotV refDot
    rw [dU.deriv, dV.deriv]
    exact ⟨rfl, rfl⟩
  -- Uniform constants for the 2×2 ODE on `ball β₀ δ` (opaque `obtain` bindings for fast `whnf`)
  obtain ⟨ME, hME_def⟩ : ∃ x : ℝ, x = ‖ProfileC1.refEBcf canonK canonK' ν β₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨ME', hME'_def⟩ : ∃ x : ℝ, x = ‖deriv (ProfileC1.refEBcf canonK canonK' ν) β₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨MR, hMR_def⟩ : ∃ x : ℝ, x = ‖ProfileC1.refRBcf canonK canonK' ν β₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨MR', hMR'_def⟩ : ∃ x : ℝ, x = ‖deriv (ProfileC1.refRBcf canonK canonK' ν) β₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Ml, hMl_def⟩ : ∃ x : ℝ, x = |lamFn i β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨Ml', hMl'_def⟩ : ∃ x : ℝ, x = |deriv (lamFn i) β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨Mμ, hMμ_def⟩ : ∃ x : ℝ, x = |refMu ν β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨Mμ', hMμ'_def⟩ : ∃ x : ℝ, x = |deriv (refMu ν) β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨Ma', hMa'_def⟩ : ∃ x : ℝ, x = |deriv (refA ν) β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨MP, hMP_def⟩ : ∃ x : ℝ, x = |Dyn.refP ν β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨Mw, hMw_def⟩ : ∃ x : ℝ, x = ‖deriv (G.Φ i β₀ h₀) β₀‖ + 1 := ⟨_, rfl⟩
  have hME0 : 0 ≤ ME := by rw [hME_def]; positivity
  have hME'0 : 0 ≤ ME' := by rw [hME'_def]; positivity
  have hMR0 : 0 ≤ MR := by rw [hMR_def]; positivity
  have hMR'0 : 0 ≤ MR' := by rw [hMR'_def]; positivity
  have hMl0 : 0 ≤ Ml := by rw [hMl_def]; positivity
  have hMl'0 : 0 ≤ Ml' := by rw [hMl'_def]; positivity
  have hMμ0 : 0 ≤ Mμ := by rw [hMμ_def]; positivity
  have hMμ'0 : 0 ≤ Mμ' := by rw [hMμ'_def]; positivity
  have hMa'0 : 0 ≤ Ma' := by rw [hMa'_def]; positivity
  have hMP0 : 0 ≤ MP := by rw [hMP_def]; positivity
  have hMw0 : 0 ≤ Mw := by rw [hMw_def]; positivity
  obtain ⟨M₀, hM₀_def⟩ : ∃ x : ℝ, x = 2 * (Ml + (PF.coupled β₀ h₀).prof.Vm.K + (PF.coupled β₀ h₀).prof.Bm.K +
    ((PF.coupled β₀ h₀).prof.Cm hν0).K + ((PF.coupled β₀ h₀).prof.Rm hν0).K +
    2 * Mμ + 4 * ME + 4 * MR + 1) := ⟨_, rfl⟩
  have hM₀_nn : 0 ≤ M₀ := by
    rw [hM₀_def]
    have := (PF.coupled β₀ h₀).prof.Vm.K0; have := (PF.coupled β₀ h₀).prof.Bm.K0
    have := ((PF.coupled β₀ h₀).prof.Cm hν0).K0; have := ((PF.coupled β₀ h₀).prof.Rm hν0).K0
    positivity
  obtain ⟨Mmode, hMmode_def⟩ : ∃ x : ℝ, x = Cm * (2 * refA ν β₀) ^ nm * (MP ^ 3 + MP) := ⟨_, rfl⟩
  have hMmode_nn : 0 ≤ Mmode := by rw [hMmode_def]; positivity
  obtain ⟨Cf, hCf_def⟩ : ∃ x : ℝ, x = 2 * ((Ml' + Mμ' + 2 * ME' + 2 * MR' + Ma') * Mmode + 1) := ⟨_, rfl⟩
  have hCf_nn : 0 ≤ Cf := by rw [hCf_def]; positivity
  obtain ⟨k, hk_def⟩ : ∃ n : ℕ, n = max 4 (Nat.ceil (16 * (2 * M₀ + 2) / (7 * refA ν β₀)) + 1) := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ x : ℝ, x = max (max 2 (k : ℝ))
    (Real.sqrt (32 * (3 * refA ν β₀ / 4 + 2 * M₀ + 1) / (3 * refA ν β₀ ^ 2)) + 1) := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀_def⟩ : ∃ x : ℝ, x = max (9 * Real.exp (refA ν β₀ * (R + 1) ^ 2 / 4) * Mw) (Cf + 1) := ⟨_, rfl⟩
  have hA₀_nn : 0 ≤ A₀ := by rw [hA₀_def]; exact le_trans (by positivity) (le_max_right _ _)
  -- Uniform polynomial bound on `ouRep (deriv Φ β)` for ALL `β ∈ ball β₀ δ`
  have hpoly_w : ∀ β ∈ ball β₀ δ, ∀ x ≥ 0,
      |(ouRep ha₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β)).1 x).re| ≤ A₀ * (1 + x) ^ k ∧
      |(ouRep ha₀ (dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β)).2 x).re| ≤ A₀ * (1 + x) ^ k := by
    intro β hβ
    have htm := hβ_mem β hβ
    have hβ_op : βop < β := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) htm.2
    have hβ_cl : βcl ≤ β := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) htm.2.le
    have hβ_mb : βmb ≤ β := le_trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) htm.2.le
    have hΦd : HasDerivAt (G.Φ i β₀ h₀) (deriv (G.Φ i β₀ h₀) β) β := (hball β hβ).1.1.2.1.1.1
    have hlamd : HasDerivAt (lamFn i) (deriv (lamFn i) β) β := (hball β hβ).1.1.2.1.2.1
    have hopd := (hop β₀ (PF.coupled β₀ h₀)).2 β hβ_op
    have hLHS := hasDerivAt_clm_apply hopd hΦd
    have hlamC : HasDerivAt (fun t => (lamFn i t : ℂ)) ((deriv (lamFn i) β : ℝ) : ℂ) β :=
      hlamd.ofReal_comp
    have hRHS : HasDerivAt (fun t => (lamFn i t : ℂ) • dom0Incl ha₀ (G.Φ i β₀ h₀ t))
        ((lamFn i β : ℂ) • dom0Incl ha₀ (deriv (G.Φ i β₀ h₀) β) +
          ((deriv (lamFn i) β : ℝ) : ℂ) • dom0Incl ha₀ (G.Φ i β₀ h₀ β)) β :=
      hlamC.smul (hasDerivAt_clm_const (T := dom0Incl ha₀) hΦd)
    have heq_eig : (fun t => opDom (PF.coupled β₀ h₀) t (G.Φ i β₀ h₀ t)) =ᶠ[𝓝 β]
        fun t => (lamFn i t : ℂ) • dom0Incl ha₀ (G.Φ i β₀ h₀ t) := by
      filter_upwards [isOpen_ball.mem_nhds hβ] with t ht
      exact (hball t ht).1.1.1.2
    have hdiff_eq := hLHS.unique (hRHS.congr_of_eventuallyEq heq_eig)
    let D₀ := PF.coupled β₀ h₀
    let a₀ := refA ν β₀
    let Φfn := G.Φ i β₀ h₀
    let w := deriv (G.Φ i β₀ h₀)
    let w1 : ouDomain ha₀ := ⟨(dom0Incl ha₀ (w β)).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w β)).2).1⟩
    let w2 : ouDomain ha₀ := ⟨(dom0Incl ha₀ (w β)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w β)).2).2⟩
    have hfw1 : (w1 : Lp ℂ 2 (ouMeasure a₀)) ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ w1
    have hfw2 : (w2 : Lp ℂ 2 (ouMeasure a₀)) ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ w2
    let Sβ := PF.five β htm.1
    obtain ⟨cΦu, cΦv⟩ := hcl β htm.1 hβ_cl i
    have hΦ_rep : dom0Incl ha₀ (Φfn β) = colIn Sβ i a₀ := by
      have h1 := (hball β hβ).1.1.1.1.2 htm.1
      rwa [hg i β, Complex.ofReal_one, one_smul] at h1
    have hΦu_ae : ((dom0Incl ha₀ (Φfn β)).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (Sβ.phiU i x : ℂ) := by
      rw [hΦ_rep]; exact R10.toLpOU_coeFn_of_memLp (memLp_complex (cΦu.memLp0 ha₀))
    have hΦv_ae : ((dom0Incl ha₀ (Φfn β)).2 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (Sβ.phiV i x : ℂ) := by
      rw [hΦ_rep]; exact R10.toLpOU_coeFn_of_memLp (memLp_complex (cΦv.memLp0 ha₀))
    have hΦdil_u_ae : ((dom0Dil ha₀ (Φfn β)).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        fun x => (x : ℂ) * (phiU1 Sβ i x : ℂ) := by
      have h1 := ThermoBlowup.dilOp_ae ha₀
        ⟨(dom0Incl ha₀ (Φfn β)).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ (Φfn β)).2).1⟩
      filter_upwards [h1, ae_pos_ouMeasure a₀] with x hx1 hx0
      change ((ThermoBlowup.dilOp ha₀ ⟨(dom0Incl ha₀ (Φfn β)).1, _⟩ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = _
      rw [hx1]
      have h2 := (ouRepD_smul_colIn Sβ i ha₀ cΦu cΦv 1 x hx0).1
      rw [one_smul, one_mul] at h2
      rw [hΦ_rep, h2]
    have hΦdil_v_ae : ((dom0Dil ha₀ (Φfn β)).2 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        fun x => (x : ℂ) * (phiV1 Sβ i x : ℂ) := by
      have h1 := ThermoBlowup.dilOp_ae ha₀
        ⟨(dom0Incl ha₀ (Φfn β)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (Φfn β)).2).2⟩
      filter_upwards [h1, ae_pos_ouMeasure a₀] with x hx1 hx0
      change ((ThermoBlowup.dilOp ha₀ ⟨(dom0Incl ha₀ (Φfn β)).2, _⟩ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = _
      rw [hx1]
      have h2 := (ouRepD_smul_colIn Sβ i ha₀ cΦu cΦv 1 x hx0).2
      rw [one_smul, one_mul] at h2
      rw [hΦ_rep, h2]
    -- Bounded continuous functions for `E, R` and their derivatives
    let dE := ProfileC1.refEBcf canonK canonK' ν β - ProfileC1.refEBcf canonK canonK' ν β₀
    let dR := ProfileC1.refRBcf canonK canonK' ν β - ProfileC1.refRBcf canonK canonK' ν β₀
    let E' := deriv (ProfileC1.refEBcf canonK canonK' ν) β
    let R' := deriv (ProfileC1.refRBcf canonK canonK' ν) β
    let dμ : ℝ := refMu ν β - refMu ν β₀
    let da : ℝ := refA ν β - a₀
    let a' : ℝ := deriv (refA ν) β
    let μ' : ℝ := deriv (refMu ν) β
    let lam := lamFn i β
    let lam' := deriv (lamFn i) β
    -- Component 1 equation in `Lp`
    have hOp1 : commonOp ha₀ hν1 hν2 D₀.prof.Vm.f D₀.prof.Vm.meas D₀.prof.Vm.K0 D₀.prof.Vm.bound w1 =
        (lam : ℂ) • (w1 : Lp ℂ 2 (ouMeasure a₀)) +
        (da : ℂ) • ThermoBlowup.dilOp ha₀ w1 -
        D₀.prof.Bm.op (w2 : Lp ℂ 2 (ouMeasure a₀)) -
        ((dμ : ℂ) • (w1 : Lp ℂ 2 (ouMeasure a₀)) - multOfBcf ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀)) +
          ((-ν : ℝ) : ℂ) • multOfBcf ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀))) +
        (lam' : ℂ) • (dom0Incl ha₀ (Φfn β)).1 -
        (((-a' : ℝ) : ℂ) • (dom0Dil ha₀ (Φfn β)).1 +
          ((μ' : ℂ) • (dom0Incl ha₀ (Φfn β)).1 - multOfBcf ha₀ E' (dom0Incl ha₀ (Φfn β)).1 +
            ((-ν : ℝ) : ℂ) • multOfBcf ha₀ R' (dom0Incl ha₀ (Φfn β)).2)) := by
      have hc1 := congrArg Prod.fst hdiff_eq
      have he1 : (opDom D₀ β (w β)).1 =
          (commonOp ha₀ hν1 hν2 D₀.prof.Vm.f D₀.prof.Vm.meas D₀.prof.Vm.K0 D₀.prof.Vm.bound w1 +
            D₀.prof.Bm.op (w2 : Lp ℂ 2 (ouMeasure a₀))) -
          (da : ℂ) • ThermoBlowup.dilOp ha₀ w1 +
          ((dμ : ℂ) • (w1 : Lp ℂ 2 (ouMeasure a₀)) - multOfBcf ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀)) +
            ((-ν : ℝ) : ℂ) • multOfBcf ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀))) := by
        unfold opDom physOpDom
        rw [add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, baseCoupledDom_apply]
        simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, physMultPert, block2x2L_apply,
          sub_apply, smul_apply, one_apply_eq_self,
          real_smul_hspace]
        rfl
      have he2 : (physOpDomDeriv canonK canonK' ν ha₀ β (Φfn β)).1 =
          ((-a' : ℝ) : ℂ) • (dom0Dil ha₀ (Φfn β)).1 +
          ((μ' : ℂ) • (dom0Incl ha₀ (Φfn β)).1 - multOfBcf ha₀ E' (dom0Incl ha₀ (Φfn β)).1 +
            ((-ν : ℝ) : ℂ) • multOfBcf ha₀ R' (dom0Incl ha₀ (Φfn β)).2) := by
        unfold physOpDomDeriv
        rw [add_apply, smul_apply, ContinuousLinearMap.comp_apply]
        simp only [Prod.fst_add, Prod.smul_fst, physMultPertDeriv, block2x2L_apply,
          sub_apply, smul_apply, one_apply_eq_self,
          real_smul_hspace]
        rfl
      simp only [Prod.fst_add, Prod.smul_fst] at hc1
      rw [he1, he2] at hc1
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hc1]; abel)
    -- Component 2 equation in `Lp`
    have hOp2 : ouGen ha₀ w2 =
        (lam : ℂ) • (w2 : Lp ℂ 2 (ouMeasure a₀)) +
        (da : ℂ) • ThermoBlowup.dilOp ha₀ w2 -
        (D₀.prof.Cm hν0).op (w1 : Lp ℂ 2 (ouMeasure a₀)) -
        (D₀.prof.Rm hν0).op (w2 : Lp ℂ 2 (ouMeasure a₀)) -
        (((ν⁻¹ : ℝ) : ℂ) • multOfBcf ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀)) +
          multOfBcf ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀))) +
        (lam' : ℂ) • (dom0Incl ha₀ (Φfn β)).2 -
        (((-a' : ℝ) : ℂ) • (dom0Dil ha₀ (Φfn β)).2 +
          (((ν⁻¹ : ℝ) : ℂ) • multOfBcf ha₀ E' (dom0Incl ha₀ (Φfn β)).1 +
            multOfBcf ha₀ R' (dom0Incl ha₀ (Φfn β)).2)) := by
      have hc2 := congrArg Prod.snd hdiff_eq
      have he1 : (opDom D₀ β (w β)).2 =
          (ouGen ha₀ w2 + ((D₀.prof.Cm hν0).op (w1 : Lp ℂ 2 (ouMeasure a₀)) +
            (D₀.prof.Rm hν0).op (w2 : Lp ℂ 2 (ouMeasure a₀)))) -
          (da : ℂ) • ThermoBlowup.dilOp ha₀ w2 +
          (((ν⁻¹ : ℝ) : ℂ) • multOfBcf ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀)) +
            multOfBcf ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀))) := by
        unfold opDom physOpDom
        rw [add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, baseCoupledDom_apply]
        simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, physMultPert, block2x2L_apply,
          sub_apply, smul_apply, one_apply_eq_self,
          real_smul_hspace]
        rfl
      have he2 : (physOpDomDeriv canonK canonK' ν ha₀ β (Φfn β)).2 =
          ((-a' : ℝ) : ℂ) • (dom0Dil ha₀ (Φfn β)).2 +
          (((ν⁻¹ : ℝ) : ℂ) • multOfBcf ha₀ E' (dom0Incl ha₀ (Φfn β)).1 +
            multOfBcf ha₀ R' (dom0Incl ha₀ (Φfn β)).2) := by
        unfold physOpDomDeriv
        rw [add_apply, smul_apply, ContinuousLinearMap.comp_apply]
        simp only [Prod.snd_add, Prod.smul_snd, physMultPertDeriv, block2x2L_apply,
          sub_apply, smul_apply, one_apply_eq_self,
          real_smul_hspace]
        rfl
      simp only [Prod.snd_add, Prod.smul_snd] at hc2
      rw [he1, he2] at hc2
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hc2]; abel)
    -- Pointwise a.e. formulas for `commonOp w1` and `ouGen w2`
    let rhs1 : ℝ → ℂ := fun x =>
      (lam : ℂ) * ouRep ha₀ (w1 : Lp ℂ 2 (ouMeasure a₀)) x +
      (da : ℂ) * ((x : ℂ) * ouRepD ha₀ (w1 : Lp ℂ 2 (ouMeasure a₀)) x) -
      (D₀.prof.Bm.f x : ℂ) * ouRep ha₀ (w2 : Lp ℂ 2 (ouMeasure a₀)) x -
      ((dμ : ℂ) * ouRep ha₀ (w1 : Lp ℂ 2 (ouMeasure a₀)) x -
        (evBcf dE x : ℂ) * ouRep ha₀ (w1 : Lp ℂ 2 (ouMeasure a₀)) x +
        ((-ν : ℝ) : ℂ) * ((evBcf dR x : ℂ) * ouRep ha₀ (w2 : Lp ℂ 2 (ouMeasure a₀)) x)) +
      (lam' : ℂ) * (Sβ.phiU i x : ℂ) -
      (((-a' : ℝ) : ℂ) * ((x : ℂ) * (phiU1 Sβ i x : ℂ)) +
        ((μ' : ℂ) * (Sβ.phiU i x : ℂ) - (evBcf E' x : ℂ) * (Sβ.phiU i x : ℂ) +
          ((-ν : ℝ) : ℂ) * ((evBcf R' x : ℂ) * (Sβ.phiV i x : ℂ))))
    let rhs2 : ℝ → ℂ := fun x =>
      (lam : ℂ) * ouRep ha₀ (w2 : Lp ℂ 2 (ouMeasure a₀)) x +
      (da : ℂ) * ((x : ℂ) * ouRepD ha₀ (w2 : Lp ℂ 2 (ouMeasure a₀)) x) -
      ((D₀.prof.Cm hν0).f x : ℂ) * ouRep ha₀ (w1 : Lp ℂ 2 (ouMeasure a₀)) x -
      ((D₀.prof.Rm hν0).f x : ℂ) * ouRep ha₀ (w2 : Lp ℂ 2 (ouMeasure a₀)) x -
      (((ν⁻¹ : ℝ) : ℂ) * ((evBcf dE x : ℂ) * ouRep ha₀ (w1 : Lp ℂ 2 (ouMeasure a₀)) x) +
        (evBcf dR x : ℂ) * ouRep ha₀ (w2 : Lp ℂ 2 (ouMeasure a₀)) x) +
      (lam' : ℂ) * (Sβ.phiV i x : ℂ) -
      (((-a' : ℝ) : ℂ) * ((x : ℂ) * (phiV1 Sβ i x : ℂ)) +
        (((ν⁻¹ : ℝ) : ℂ) * ((evBcf E' x : ℂ) * (Sβ.phiU i x : ℂ)) +
          (evBcf R' x : ℂ) * (Sβ.phiV i x : ℂ)))
    have hae1 : (commonOp ha₀ hν1 hν2 D₀.prof.Vm.f D₀.prof.Vm.meas D₀.prof.Vm.K0 D₀.prof.Vm.bound w1 :
        ℝ → ℂ) =ᵐ[ouMeasure a₀] rhs1 := by
      rw [hOp1]
      let p1 : Lp ℂ 2 (ouMeasure a₀) := (lam : ℂ) • (w1 : Lp ℂ 2 (ouMeasure a₀))
      let p2 : Lp ℂ 2 (ouMeasure a₀) := (da : ℂ) • ThermoBlowup.dilOp ha₀ w1
      let p3 : Lp ℂ 2 (ouMeasure a₀) := D₀.prof.Bm.op (w2 : Lp ℂ 2 (ouMeasure a₀))
      let p4a : Lp ℂ 2 (ouMeasure a₀) := (dμ : ℂ) • (w1 : Lp ℂ 2 (ouMeasure a₀))
      let p4b : Lp ℂ 2 (ouMeasure a₀) := multOfBcf ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀))
      let p4c : Lp ℂ 2 (ouMeasure a₀) := ((-ν : ℝ) : ℂ) • multOfBcf ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀))
      let p4 : Lp ℂ 2 (ouMeasure a₀) := p4a - p4b + p4c
      let p5 : Lp ℂ 2 (ouMeasure a₀) := (lam' : ℂ) • (dom0Incl ha₀ (Φfn β)).1
      let p6a : Lp ℂ 2 (ouMeasure a₀) := ((-a' : ℝ) : ℂ) • (dom0Dil ha₀ (Φfn β)).1
      let p6b1 : Lp ℂ 2 (ouMeasure a₀) := (μ' : ℂ) • (dom0Incl ha₀ (Φfn β)).1
      let p6b2 : Lp ℂ 2 (ouMeasure a₀) := multOfBcf ha₀ E' (dom0Incl ha₀ (Φfn β)).1
      let p6b3 : Lp ℂ 2 (ouMeasure a₀) := ((-ν : ℝ) : ℂ) • multOfBcf ha₀ R' (dom0Incl ha₀ (Φfn β)).2
      let p6b : Lp ℂ 2 (ouMeasure a₀) := p6b1 - p6b2 + p6b3
      let p6 : Lp ℂ 2 (ouMeasure a₀) := p6a + p6b
      change ((p1 + p2 - p3 - p4 + p5 - p6 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀] rhs1
      filter_upwards [
        Lp.coeFn_sub (p1 + p2 - p3 - p4 + p5) p6,
        Lp.coeFn_add (p1 + p2 - p3 - p4) p5,
        Lp.coeFn_sub (p1 + p2 - p3) p4,
        Lp.coeFn_sub (p1 + p2) p3,
        Lp.coeFn_add p1 p2,
        Lp.coeFn_add (p4a - p4b) p4c,
        Lp.coeFn_sub p4a p4b,
        Lp.coeFn_add p6a p6b,
        Lp.coeFn_add (p6b1 - p6b2) p6b3,
        Lp.coeFn_sub p6b1 p6b2,
        Lp.coeFn_smul (lam : ℂ) (w1 : Lp ℂ 2 (ouMeasure a₀)),
        Lp.coeFn_smul (da : ℂ) (ThermoBlowup.dilOp ha₀ w1),
        Lp.coeFn_smul (dμ : ℂ) (w1 : Lp ℂ 2 (ouMeasure a₀)),
        Lp.coeFn_smul ((-ν : ℝ) : ℂ) (multOfBcf ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀))),
        Lp.coeFn_smul (lam' : ℂ) (dom0Incl ha₀ (Φfn β)).1,
        Lp.coeFn_smul ((-a' : ℝ) : ℂ) (dom0Dil ha₀ (Φfn β)).1,
        Lp.coeFn_smul (μ' : ℂ) (dom0Incl ha₀ (Φfn β)).1,
        Lp.coeFn_smul ((-ν : ℝ) : ℂ) (multOfBcf ha₀ R' (dom0Incl ha₀ (Φfn β)).2),
        ThermoBlowup.dilOp_ae ha₀ w1, D₀.prof.Bm.op_ae (w2 : Lp ℂ 2 (ouMeasure a₀)),
        multOfBcf_ae ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀)),
        multOfBcf_ae ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀)),
        multOfBcf_ae ha₀ E' (dom0Incl ha₀ (Φfn β)).1,
        multOfBcf_ae ha₀ R' (dom0Incl ha₀ (Φfn β)).2,
        (ouRep_spec ha₀ hfw1).2.1, (ouRep_spec ha₀ hfw2).2.1, hΦu_ae, hΦv_ae, hΦdil_u_ae]
        with x s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 m1 m2 m3 m4 m5 m6 m7 m8 d1 b1 me1 mr1 me2 mr2 r1 r2 fu fv fd
      rw [s1, Pi.sub_apply, s2, Pi.add_apply, s3, Pi.sub_apply, s4, Pi.sub_apply, s5, Pi.add_apply,
        s6, Pi.add_apply, s7, Pi.sub_apply, s8, Pi.add_apply, s9, Pi.add_apply, s10, Pi.sub_apply]
      dsimp only [p1, p2, p3, p4a, p4b, p4c, p5, p6a, p6b1, p6b2, p6b3]
      rw [m1, m2, m3, m4, m5, m6, m7, m8]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [d1, b1, me1, mr1, me2, mr2, r1, r2, fu, fv, fd]
      rfl
    have hae2 : (ouGen ha₀ w2 : ℝ → ℂ) =ᵐ[ouMeasure a₀] rhs2 := by
      rw [hOp2]
      let p1 : Lp ℂ 2 (ouMeasure a₀) := (lam : ℂ) • (w2 : Lp ℂ 2 (ouMeasure a₀))
      let p2 : Lp ℂ 2 (ouMeasure a₀) := (da : ℂ) • ThermoBlowup.dilOp ha₀ w2
      let p3 : Lp ℂ 2 (ouMeasure a₀) := (D₀.prof.Cm hν0).op (w1 : Lp ℂ 2 (ouMeasure a₀))
      let p4 : Lp ℂ 2 (ouMeasure a₀) := (D₀.prof.Rm hν0).op (w2 : Lp ℂ 2 (ouMeasure a₀))
      let p5a : Lp ℂ 2 (ouMeasure a₀) := ((ν⁻¹ : ℝ) : ℂ) • multOfBcf ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀))
      let p5b : Lp ℂ 2 (ouMeasure a₀) := multOfBcf ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀))
      let p5 : Lp ℂ 2 (ouMeasure a₀) := p5a + p5b
      let p6 : Lp ℂ 2 (ouMeasure a₀) := (lam' : ℂ) • (dom0Incl ha₀ (Φfn β)).2
      let p7a : Lp ℂ 2 (ouMeasure a₀) := ((-a' : ℝ) : ℂ) • (dom0Dil ha₀ (Φfn β)).2
      let p7b1 : Lp ℂ 2 (ouMeasure a₀) := ((ν⁻¹ : ℝ) : ℂ) • multOfBcf ha₀ E' (dom0Incl ha₀ (Φfn β)).1
      let p7b2 : Lp ℂ 2 (ouMeasure a₀) := multOfBcf ha₀ R' (dom0Incl ha₀ (Φfn β)).2
      let p7b : Lp ℂ 2 (ouMeasure a₀) := p7b1 + p7b2
      let p7 : Lp ℂ 2 (ouMeasure a₀) := p7a + p7b
      change ((p1 + p2 - p3 - p4 - p5 + p6 - p7 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀] rhs2
      filter_upwards [
        Lp.coeFn_sub (p1 + p2 - p3 - p4 - p5 + p6) p7,
        Lp.coeFn_add (p1 + p2 - p3 - p4 - p5) p6,
        Lp.coeFn_sub (p1 + p2 - p3 - p4) p5,
        Lp.coeFn_sub (p1 + p2 - p3) p4,
        Lp.coeFn_sub (p1 + p2) p3,
        Lp.coeFn_add p1 p2,
        Lp.coeFn_add p5a p5b,
        Lp.coeFn_add p7a p7b,
        Lp.coeFn_add p7b1 p7b2,
        Lp.coeFn_smul (lam : ℂ) (w2 : Lp ℂ 2 (ouMeasure a₀)),
        Lp.coeFn_smul (da : ℂ) (ThermoBlowup.dilOp ha₀ w2),
        Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (multOfBcf ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀))),
        Lp.coeFn_smul (lam' : ℂ) (dom0Incl ha₀ (Φfn β)).2,
        Lp.coeFn_smul ((-a' : ℝ) : ℂ) (dom0Dil ha₀ (Φfn β)).2,
        Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (multOfBcf ha₀ E' (dom0Incl ha₀ (Φfn β)).1),
        ThermoBlowup.dilOp_ae ha₀ w2,
        (D₀.prof.Cm hν0).op_ae (w1 : Lp ℂ 2 (ouMeasure a₀)),
        (D₀.prof.Rm hν0).op_ae (w2 : Lp ℂ 2 (ouMeasure a₀)),
        multOfBcf_ae ha₀ dE (w1 : Lp ℂ 2 (ouMeasure a₀)),
        multOfBcf_ae ha₀ dR (w2 : Lp ℂ 2 (ouMeasure a₀)),
        multOfBcf_ae ha₀ E' (dom0Incl ha₀ (Φfn β)).1,
        multOfBcf_ae ha₀ R' (dom0Incl ha₀ (Φfn β)).2,
        (ouRep_spec ha₀ hfw1).2.1, (ouRep_spec ha₀ hfw2).2.1, hΦu_ae, hΦv_ae, hΦdil_v_ae]
        with x s1 s2 s3 s4 s5 s6 s7 s8 s9 m1 m2 m3 m4 m5 m6 d2 c1 rm1 me1 mr1 me2 mr2 r1 r2 fu fv fd
      rw [s1, Pi.sub_apply, s2, Pi.add_apply, s3, Pi.sub_apply, s4, Pi.sub_apply, s5, Pi.sub_apply,
        s6, Pi.add_apply, s7, Pi.add_apply, s8, Pi.add_apply, s9, Pi.add_apply]
      dsimp only [p1, p2, p3, p4, p5a, p5b, p6, p7a, p7b1, p7b2]
      rw [m1, m2, m3, m4, m5, m6]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [d2, c1, rm1, me1, mr1, me2, mr2, r1, r2, fu, fv, fd]
      rfl
    have hcont1 : ContinuousOn rhs1 (Ici 0) := by
      have c1 := (ouRep_spec ha₀ hfw1).1
      have c2 := (ouRep_spec ha₀ hfw2).1
      have cd1 := (ouRep_domain ha₀ w1).1
      have cBm : Continuous D₀.prof.Bm.f := hFc₀.neg
      have cΦu0 : ContinuousOn (fun x => (Sβ.phiU i x : ℂ)) (Ici 0) := Complex.continuous_ofReal.comp_continuousOn cΦu.cont0
      have cΦv0 : ContinuousOn (fun x => (Sβ.phiV i x : ℂ)) (Ici 0) := Complex.continuous_ofReal.comp_continuousOn cΦv.cont0
      have cΦu1 : ContinuousOn (fun x => (phiU1 Sβ i x : ℂ)) (Ici 0) := Complex.continuous_ofReal.comp_continuousOn cΦu.cont1
      have ce1 : ContinuousOn (fun x => (evBcf dE x : ℂ)) (Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_evBcf dE)).continuousOn
      have cr1 : ContinuousOn (fun x => (evBcf dR x : ℂ)) (Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_evBcf dR)).continuousOn
      have ce2 : ContinuousOn (fun x => (evBcf E' x : ℂ)) (Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_evBcf E')).continuousOn
      have cr2 : ContinuousOn (fun x => (evBcf R' x : ℂ)) (Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_evBcf R')).continuousOn
      dsimp only [rhs1]
      exact (((((continuousOn_const.mul c1).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul cd1))).sub
        ((Complex.continuous_ofReal.comp cBm).continuousOn.mul c2)).sub
        (((continuousOn_const.mul c1).sub (ce1.mul c1)).add
          (continuousOn_const.mul (cr1.mul c2)))).add
        (continuousOn_const.mul cΦu0)).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul cΦu1)).add
          (((continuousOn_const.mul cΦu0).sub (ce2.mul cΦu0)).add
            (continuousOn_const.mul (cr2.mul cΦv0))))
    have hcont2 : ContinuousOn rhs2 (Ici 0) := by
      have c1 := (ouRep_spec ha₀ hfw1).1
      have c2 := (ouRep_spec ha₀ hfw2).1
      have cd2 := (ouRep_domain ha₀ w2).1
      have cCm : Continuous (D₀.prof.Cm hν0).f := continuous_const.mul hEc₀
      have cRm : Continuous (D₀.prof.Rm hν0).f := continuous_const.mul hFc₀
      have cΦu0 : ContinuousOn (fun x => (Sβ.phiU i x : ℂ)) (Ici 0) := Complex.continuous_ofReal.comp_continuousOn cΦu.cont0
      have cΦv0 : ContinuousOn (fun x => (Sβ.phiV i x : ℂ)) (Ici 0) := Complex.continuous_ofReal.comp_continuousOn cΦv.cont0
      have cΦv1 : ContinuousOn (fun x => (phiV1 Sβ i x : ℂ)) (Ici 0) := Complex.continuous_ofReal.comp_continuousOn cΦv.cont1
      have ce1 : ContinuousOn (fun x => (evBcf dE x : ℂ)) (Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_evBcf dE)).continuousOn
      have cr1 : ContinuousOn (fun x => (evBcf dR x : ℂ)) (Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_evBcf dR)).continuousOn
      have ce2 : ContinuousOn (fun x => (evBcf E' x : ℂ)) (Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_evBcf E')).continuousOn
      have cr2 : ContinuousOn (fun x => (evBcf R' x : ℂ)) (Ici 0) :=
        (Complex.continuous_ofReal.comp (continuous_evBcf R')).continuousOn
      dsimp only [rhs2]
      exact ((((((continuousOn_const.mul c2).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul cd2))).sub
        ((Complex.continuous_ofReal.comp cCm).continuousOn.mul c1)).sub
        ((Complex.continuous_ofReal.comp cRm).continuousOn.mul c2)).sub
        ((continuousOn_const.mul (ce1.mul c1)).add (cr1.mul c2))).add
        (continuousOn_const.mul cΦv0)).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul cΦv1)).add
          ((continuousOn_const.mul (ce2.mul cΦu0)).add (cr2.mul cΦv0)))
    have hVm_cont : Continuous D₀.prof.Vm.f := continuous_const.sub hEc₀
    -- Real ODE coefficients
    let c₁ : ℝ → ℝ := fun x => ν⁻¹ * (lam - D₀.prof.Vm.f x - dμ + evBcf dE x)
    let e₁ : ℝ → ℝ := fun x => ν⁻¹ * (D₀.prof.Bm.f x - ν * evBcf dR x)
    let f₁ : ℝ → ℝ := fun x => ν⁻¹ * (lam' * Sβ.phiU i x + a' * (x * phiU1 Sβ i x) -
      (μ' - evBcf E' x) * Sβ.phiU i x + ν * evBcf R' x * Sβ.phiV i x)
    let c₂ : ℝ → ℝ := fun x => lam - (D₀.prof.Rm hν0).f x - evBcf dR x
    let e₂ : ℝ → ℝ := fun x => (D₀.prof.Cm hν0).f x + ν⁻¹ * evBcf dE x
    let f₂ : ℝ → ℝ := fun x => lam' * Sβ.phiV i x + a' * (x * phiV1 Sβ i x) -
      ν⁻¹ * evBcf E' x * Sβ.phiU i x - evBcf R' x * Sβ.phiV i x
    have hode1 : ∀ x > 0, HasDerivAt (fun t => (ouRepD ha₀ (dom0Incl ha₀ (w β)).1 t).re)
        ((refA ν β * x / ν) * (ouRepD ha₀ (dom0Incl ha₀ (w β)).1 x).re +
          c₁ x * (ouRep ha₀ (dom0Incl ha₀ (w β)).1 x).re -
          e₁ x * (ouRep ha₀ (dom0Incl ha₀ (w β)).2 x).re + f₁ x) x := fun x hx => by
      have hd := commonOp_classical_ae ha₀ hν1 hν2 D₀.prof.Vm.meas D₀.prof.Vm.K0 D₀.prof.Vm.bound
        hVm_cont w1 hcont1 hae1 hx
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv ?_
      change ((ν : ℂ)⁻¹ * (((a₀ * x : ℝ) : ℂ) * ouRepD ha₀ (w1 : Lp ℂ 2 (ouMeasure a₀)) x + rhs1 x -
        (D₀.prof.Vm.f x : ℂ) * ouRep ha₀ (w1 : Lp ℂ 2 (ouMeasure a₀)) x)).re = _
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      dsimp only [rhs1, c₁, e₁, f₁, da]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hν' : ν ≠ 0 := hν0.ne'
      field_simp [hν']
      ring
    have hode2 : ∀ x > 0, HasDerivAt (fun t => (ouRepD ha₀ (dom0Incl ha₀ (w β)).2 t).re)
        ((refA ν β * x) * (ouRepD ha₀ (dom0Incl ha₀ (w β)).2 x).re +
          c₂ x * (ouRep ha₀ (dom0Incl ha₀ (w β)).2 x).re -
          e₂ x * (ouRep ha₀ (dom0Incl ha₀ (w β)).1 x).re + f₂ x) x := fun x hx => by
      have hd := ouGen_classical ha₀ w2 hcont2 hae2 hx
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv ?_
      change (((a₀ * x : ℝ) : ℂ) * ouRepD ha₀ (w2 : Lp ℂ 2 (ouMeasure a₀)) x + rhs2 x).re = _
      dsimp only [rhs2, c₂, e₂, f₂, da]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    -- Verify uniform bounds on `c₁, c₂, e₁, e₂, f₁, f₂`
    have ha_near : |refA ν β - a₀| < a₀ / 8 := (hball β hβ).1.2.1.2
    have ha_lo : 7 / 8 * a₀ ≤ refA ν β := by linarith [(abs_lt.mp ha_near).1]
    have ha_hi : refA ν β ≤ 2 * a₀ := by linarith [(abs_lt.mp ha_near).2]
    have hE_bd : ‖ProfileC1.refEBcf canonK canonK' ν β‖ ≤ ME ∧
        ‖deriv (ProfileC1.refEBcf canonK canonK' ν) β‖ ≤ ME' := by
      rw [hME_def, hME'_def]; exact (hball β hβ).1.2.2.1
    have hR_bd : ‖ProfileC1.refRBcf canonK canonK' ν β‖ ≤ MR ∧
        ‖deriv (ProfileC1.refRBcf canonK canonK' ν) β‖ ≤ MR' := by
      rw [hMR_def, hMR'_def]; exact (hball β hβ).1.2.2.2.1
    have hSc : |lamFn i β| ≤ Ml ∧ |deriv (lamFn i) β| ≤ Ml' ∧
        |refMu ν β| ≤ Mμ ∧ |deriv (refMu ν) β| ≤ Mμ' ∧
        |deriv (refA ν) β| ≤ Ma' ∧ |Dyn.refP ν β| ≤ MP ∧
        ‖deriv (G.Φ i β₀ h₀) β‖ ≤ Mw := by
      rw [hMl_def, hMl'_def, hMμ_def, hMμ'_def, hMa'_def, hMP_def, hMw_def]
      exact (hball β hβ).1.2.2.2.2
    have hdE_le : ‖dE‖ ≤ 2 * ME := by
      calc ‖dE‖ ≤ ‖ProfileC1.refEBcf canonK canonK' ν β‖ + ‖ProfileC1.refEBcf canonK canonK' ν β₀‖ :=
            norm_sub_le _ _
        _ ≤ ME + ME := add_le_add hE_bd.1 (by rw [hME_def]; linarith)
        _ = 2 * ME := by ring
    have hdR_le : ‖dR‖ ≤ 2 * MR := by
      calc ‖dR‖ ≤ ‖ProfileC1.refRBcf canonK canonK' ν β‖ + ‖ProfileC1.refRBcf canonK canonK' ν β₀‖ :=
            norm_sub_le _ _
        _ ≤ MR + MR := add_le_add hR_bd.1 (by rw [hMR_def]; linarith)
        _ = 2 * MR := by ring
    have hdμ_le : |dμ| ≤ 2 * Mμ := by
      calc |dμ| ≤ |refMu ν β| + |refMu ν β₀| := abs_sub _ _
        _ ≤ Mμ + Mμ := add_le_add hSc.2.2.1 (by rw [hMμ_def]; linarith)
        _ = 2 * Mμ := by ring
    have hνi2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    have hc₁_bd : ∀ x > 0, |c₁ x| ≤ M₀ := fun x _ => by
      dsimp only [c₁]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have h1 : |lam - D₀.prof.Vm.f x - dμ + evBcf dE x| ≤
          |lam| + |D₀.prof.Vm.f x| + |dμ| + |evBcf dE x| := by
        have := abs_add_le (lam - D₀.prof.Vm.f x - dμ) (evBcf dE x)
        have := abs_sub (lam - D₀.prof.Vm.f x) dμ
        have := abs_sub lam (D₀.prof.Vm.f x)
        linarith
      have h2 := D₀.prof.Vm.bound x
      have h3 := (abs_evBcf_le dE x).trans hdE_le
      have h4 : |lam - D₀.prof.Vm.f x - dμ + evBcf dE x| ≤
          Ml + D₀.prof.Vm.K + D₀.prof.Bm.K + (D₀.prof.Cm hν0).K + (D₀.prof.Rm hν0).K +
          2 * Mμ + 4 * ME + 4 * MR + 1 := by
        have := D₀.prof.Bm.K0; have := (D₀.prof.Cm hν0).K0; have := (D₀.prof.Rm hν0).K0
        linarith [hSc.1]
      calc ν⁻¹ * |lam - D₀.prof.Vm.f x - dμ + evBcf dE x|
          ≤ 2 * (Ml + D₀.prof.Vm.K + D₀.prof.Bm.K + (D₀.prof.Cm hν0).K + (D₀.prof.Rm hν0).K +
              2 * Mμ + 4 * ME + 4 * MR + 1) := mul_le_mul hνi2 h4 (abs_nonneg _) two_pos.le
        _ = M₀ := hM₀_def.symm
    have he₁_bd : ∀ x > 0, |e₁ x| ≤ M₀ := fun x _ => by
      dsimp only [e₁]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have h1 : |D₀.prof.Bm.f x - ν * evBcf dR x| ≤ |D₀.prof.Bm.f x| + ν * |evBcf dR x| := by
        calc _ ≤ |D₀.prof.Bm.f x| + |ν * evBcf dR x| := abs_sub _ _
          _ = |D₀.prof.Bm.f x| + ν * |evBcf dR x| := by rw [abs_mul, abs_of_pos hν0]
      have h2 : ν * |evBcf dR x| ≤ 1 * (2 * MR) :=
        mul_le_mul hν2 ((abs_evBcf_le dR x).trans hdR_le) (abs_nonneg _) zero_le_one
      have h3 := D₀.prof.Bm.bound x
      have h4 : |D₀.prof.Bm.f x - ν * evBcf dR x| ≤
          Ml + D₀.prof.Vm.K + D₀.prof.Bm.K + (D₀.prof.Cm hν0).K + (D₀.prof.Rm hν0).K +
          2 * Mμ + 4 * ME + 4 * MR + 1 := by
        have := D₀.prof.Vm.K0; have := (D₀.prof.Cm hν0).K0; have := (D₀.prof.Rm hν0).K0
        linarith
      exact (mul_le_mul hνi2 h4 (abs_nonneg _) two_pos.le).trans hM₀_def.symm.le
    have hc₂_bd : ∀ x > 0, |c₂ x| ≤ M₀ := fun x _ => by
      dsimp only [c₂]
      have h1 : |lam - (D₀.prof.Rm hν0).f x - evBcf dR x| ≤
          |lam| + |(D₀.prof.Rm hν0).f x| + |evBcf dR x| := by
        have := abs_sub (lam - (D₀.prof.Rm hν0).f x) (evBcf dR x)
        have := abs_sub lam ((D₀.prof.Rm hν0).f x)
        linarith
      have h2 := (D₀.prof.Rm hν0).bound x
      have h3 := (abs_evBcf_le dR x).trans hdR_le
      have := D₀.prof.Vm.K0; have := D₀.prof.Bm.K0; have := (D₀.prof.Cm hν0).K0; have := (D₀.prof.Rm hν0).K0
      rw [hM₀_def]; linarith [hSc.1]
    have he₂_bd : ∀ x > 0, |e₂ x| ≤ M₀ := fun x _ => by
      dsimp only [e₂]
      have h1 : |(D₀.prof.Cm hν0).f x + ν⁻¹ * evBcf dE x| ≤
          |(D₀.prof.Cm hν0).f x| + ν⁻¹ * |evBcf dE x| := by
        calc _ ≤ |(D₀.prof.Cm hν0).f x| + |ν⁻¹ * evBcf dE x| := abs_add_le _ _
          _ = |(D₀.prof.Cm hν0).f x| + ν⁻¹ * |evBcf dE x| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have h2 : ν⁻¹ * |evBcf dE x| ≤ 2 * (2 * ME) :=
        mul_le_mul hνi2 ((abs_evBcf_le dE x).trans hdE_le) (abs_nonneg _) two_pos.le
      have h3 := (D₀.prof.Cm hν0).bound x
      have := D₀.prof.Vm.K0; have := D₀.prof.Bm.K0; have := (D₀.prof.Cm hν0).K0; have := (D₀.prof.Rm hν0).K0
      rw [hM₀_def]; linarith
    -- Forcing bounds via `IsNamed.mode_bounds`
    have hmode_x : ∀ x > 0,
        |Sβ.phiU i x| ≤ Mmode * (1 + x) ^ 2 ∧ |Sβ.phiV i x| ≤ Mmode * (1 + x) ^ 2 ∧
        |x * phiU1 Sβ i x| ≤ Mmode * (1 + x) ^ 2 ∧ |x * phiV1 Sβ i x| ≤ Mmode * (1 + x) ^ 2 := by
      intro x hx
      obtain ⟨hb0, hb1⟩ := hmb β htm.1 hβ_mb i x hx.le
      have ha_pos : 0 ≤ refA ν β := by linarith
      have ha_pow : refA ν β ^ nm ≤ (2 * a₀) ^ nm := pow_le_pow_left₀ ha_pos ha_hi nm
      have hP_pos : 0 ≤ Dyn.refP ν β := by
        have := (abs_nonneg (Sβ.phiU i 0)).trans (le_trans (le_add_of_nonneg_right (abs_nonneg _))
          (hmb β htm.1 hβ_mb i 0 le_rfl).1)
        have hC : 0 < Cm * refA ν β ^ nm := by
          have : 0 < refA ν β := by linarith
          positivity
        rw [add_zero, mul_one] at this
        exact nonneg_of_mul_nonneg_right this hC
      have hP_le : Dyn.refP ν β ≤ MP := (le_abs_self _).trans hSc.2.2.2.2.2.1
      have hP3_le : Dyn.refP ν β ^ 3 ≤ MP ^ 3 := pow_le_pow_left₀ hP_pos hP_le 3
      have h1x_le : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have hx1x_le : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have hB0 : Cm * refA ν β ^ nm * Dyn.refP ν β ≤ Mmode := by
        rw [hMmode_def]
        have h1 : Cm * refA ν β ^ nm ≤ Cm * (2 * a₀) ^ nm :=
          mul_le_mul_of_nonneg_left ha_pow (by linarith)
        have h2 : Dyn.refP ν β ≤ MP ^ 3 + MP := by linarith [pow_nonneg hMP0 3]
        exact mul_le_mul h1 h2 hP_pos (by positivity)
      have hB1 : Cm * refA ν β ^ nm * Dyn.refP ν β ^ 3 ≤ Mmode := by
        rw [hMmode_def]
        have h1 : Cm * refA ν β ^ nm ≤ Cm * (2 * a₀) ^ nm :=
          mul_le_mul_of_nonneg_left ha_pow (by linarith)
        have h2 : Dyn.refP ν β ^ 3 ≤ MP ^ 3 + MP := by linarith
        exact mul_le_mul h1 h2 (pow_nonneg hP_pos 3) (by positivity)
      have h0tot : |Sβ.phiU i x| + |Sβ.phiV i x| ≤ Mmode * (1 + x) ^ 2 :=
        hb0.trans (mul_le_mul hB0 h1x_le (by linarith) hMmode_nn)
      have h1tot : x * (|phiU1 Sβ i x| + |phiV1 Sβ i x|) ≤ Mmode * (1 + x) ^ 2 := by
        calc x * (|phiU1 Sβ i x| + |phiV1 Sβ i x|)
            ≤ x * (Cm * refA ν β ^ nm * Dyn.refP ν β ^ 3 * (1 + x)) :=
              mul_le_mul_of_nonneg_left hb1 hx.le
          _ = (Cm * refA ν β ^ nm * Dyn.refP ν β ^ 3) * (x * (1 + x)) := by ring
          _ ≤ Mmode * (1 + x) ^ 2 := mul_le_mul hB1 hx1x_le (by positivity) hMmode_nn
      refine ⟨by linarith [abs_nonneg (Sβ.phiV i x)], by linarith [abs_nonneg (Sβ.phiU i x)], ?_, ?_⟩
      · rw [abs_mul, abs_of_pos hx]; nlinarith only [h1tot, hx, abs_nonneg (phiV1 Sβ i x)]
      · rw [abs_mul, abs_of_pos hx]; nlinarith only [h1tot, hx, abs_nonneg (phiU1 Sβ i x)]
    have hf₁_bd : ∀ x > 0, |f₁ x| ≤ Cf * (1 + x) ^ 2 := fun x hx => by
      obtain ⟨hu, hv, hdu, -⟩ := hmode_x x hx
      dsimp only [f₁]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have h1 : |lam' * Sβ.phiU i x + a' * (x * phiU1 Sβ i x) -
          (μ' - evBcf E' x) * Sβ.phiU i x + ν * evBcf R' x * Sβ.phiV i x| ≤
          |lam'| * |Sβ.phiU i x| + |a'| * |x * phiU1 Sβ i x| +
          (|μ'| + |evBcf E' x|) * |Sβ.phiU i x| + (ν * |evBcf R' x|) * |Sβ.phiV i x| := by
        have t1 := abs_add_le (lam' * Sβ.phiU i x + a' * (x * phiU1 Sβ i x) -
          (μ' - evBcf E' x) * Sβ.phiU i x) (ν * evBcf R' x * Sβ.phiV i x)
        have t2 := abs_sub (lam' * Sβ.phiU i x + a' * (x * phiU1 Sβ i x))
          ((μ' - evBcf E' x) * Sβ.phiU i x)
        have t3 := abs_add_le (lam' * Sβ.phiU i x) (a' * (x * phiU1 Sβ i x))
        have t4 := abs_sub μ' (evBcf E' x)
        have e1 : |ν * evBcf R' x * Sβ.phiV i x| = ν * |evBcf R' x| * |Sβ.phiV i x| := by
          rw [abs_mul, abs_mul, abs_of_pos hν0]
        have e2 : |(μ' - evBcf E' x) * Sβ.phiU i x| = |μ' - evBcf E' x| * |Sβ.phiU i x| := abs_mul _ _
        have e3 : |lam' * Sβ.phiU i x| = |lam'| * |Sβ.phiU i x| := abs_mul _ _
        have e4 : |a' * (x * phiU1 Sβ i x)| = |a'| * |x * phiU1 Sβ i x| := abs_mul _ _
        have t5 := mul_le_mul_of_nonneg_right t4 (abs_nonneg (Sβ.phiU i x))
        linarith only [t1, t2, t3, t5, e1, e2, e3, e4]
      have hE'x : |evBcf E' x| ≤ ME' := (abs_evBcf_le E' x).trans hE_bd.2
      have hR'x : |evBcf R' x| ≤ MR' := (abs_evBcf_le R' x).trans hR_bd.2
      have h2 : |lam'| * |Sβ.phiU i x| ≤ Ml' * (Mmode * (1 + x) ^ 2) :=
        mul_le_mul hSc.2.1 hu (abs_nonneg _) hMl'0
      have h3 : |a'| * |x * phiU1 Sβ i x| ≤ Ma' * (Mmode * (1 + x) ^ 2) :=
        mul_le_mul hSc.2.2.2.2.1 hdu (abs_nonneg _) hMa'0
      have h4 : (|μ'| + |evBcf E' x|) * |Sβ.phiU i x| ≤ (Mμ' + ME') * (Mmode * (1 + x) ^ 2) :=
        mul_le_mul (add_le_add hSc.2.2.2.1 hE'x) hu (abs_nonneg _) (by positivity)
      have h5 : (ν * |evBcf R' x|) * |Sβ.phiV i x| ≤ MR' * (Mmode * (1 + x) ^ 2) :=
        mul_le_mul ((mul_le_mul hν2 hR'x (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
          hv (abs_nonneg _) hMR'0
      have hsq1 : (1 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have h6 : |lam' * Sβ.phiU i x + a' * (x * phiU1 Sβ i x) -
          (μ' - evBcf E' x) * Sβ.phiU i x + ν * evBcf R' x * Sβ.phiV i x| ≤
          ((Ml' + Mμ' + 2 * ME' + 2 * MR' + Ma') * Mmode + 1) * (1 + x) ^ 2 := by
        have : 0 ≤ (ME' + MR') * (Mmode * (1 + x) ^ 2) := by positivity
        linarith
      calc ν⁻¹ * _ ≤ 2 * (((Ml' + Mμ' + 2 * ME' + 2 * MR' + Ma') * Mmode + 1) * (1 + x) ^ 2) :=
            mul_le_mul hνi2 h6 (abs_nonneg _) two_pos.le
        _ = Cf * (1 + x) ^ 2 := by rw [hCf_def]; ring
    have hf₂_bd : ∀ x > 0, |f₂ x| ≤ Cf * (1 + x) ^ 2 := fun x hx => by
      obtain ⟨hu, hv, -, hdv⟩ := hmode_x x hx
      dsimp only [f₂]
      have h1 : |lam' * Sβ.phiV i x + a' * (x * phiV1 Sβ i x) -
          ν⁻¹ * evBcf E' x * Sβ.phiU i x - evBcf R' x * Sβ.phiV i x| ≤
          |lam'| * |Sβ.phiV i x| + |a'| * |x * phiV1 Sβ i x| +
          (ν⁻¹ * |evBcf E' x|) * |Sβ.phiU i x| + |evBcf R' x| * |Sβ.phiV i x| := by
        have t1 := abs_sub (lam' * Sβ.phiV i x + a' * (x * phiV1 Sβ i x) -
          ν⁻¹ * evBcf E' x * Sβ.phiU i x) (evBcf R' x * Sβ.phiV i x)
        have t2 := abs_sub (lam' * Sβ.phiV i x + a' * (x * phiV1 Sβ i x))
          (ν⁻¹ * evBcf E' x * Sβ.phiU i x)
        have t3 := abs_add_le (lam' * Sβ.phiV i x) (a' * (x * phiV1 Sβ i x))
        have e1 : |evBcf R' x * Sβ.phiV i x| = |evBcf R' x| * |Sβ.phiV i x| := abs_mul _ _
        have e2 : |ν⁻¹ * evBcf E' x * Sβ.phiU i x| = ν⁻¹ * |evBcf E' x| * |Sβ.phiU i x| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        have e3 : |lam' * Sβ.phiV i x| = |lam'| * |Sβ.phiV i x| := abs_mul _ _
        have e4 : |a' * (x * phiV1 Sβ i x)| = |a'| * |x * phiV1 Sβ i x| := abs_mul _ _
        linarith only [t1, t2, t3, e1, e2, e3, e4]
      have hE'x : |evBcf E' x| ≤ ME' := (abs_evBcf_le E' x).trans hE_bd.2
      have hR'x : |evBcf R' x| ≤ MR' := (abs_evBcf_le R' x).trans hR_bd.2
      have h2 : |lam'| * |Sβ.phiV i x| ≤ Ml' * (Mmode * (1 + x) ^ 2) :=
        mul_le_mul hSc.2.1 hv (abs_nonneg _) hMl'0
      have h3 : |a'| * |x * phiV1 Sβ i x| ≤ Ma' * (Mmode * (1 + x) ^ 2) :=
        mul_le_mul hSc.2.2.2.2.1 hdv (abs_nonneg _) hMa'0
      have h4 : (ν⁻¹ * |evBcf E' x|) * |Sβ.phiU i x| ≤ (2 * ME') * (Mmode * (1 + x) ^ 2) :=
        mul_le_mul (mul_le_mul hνi2 hE'x (abs_nonneg _) two_pos.le) hu (abs_nonneg _) (by positivity)
      have h5 : |evBcf R' x| * |Sβ.phiV i x| ≤ MR' * (Mmode * (1 + x) ^ 2) :=
        mul_le_mul hR'x hv (abs_nonneg _) hMR'0
      have hsq1 : (1 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have hpos_m : 0 ≤ (Ml' + 2 * Mμ' + 2 * ME' + 3 * MR' + Ma') * (Mmode * (1 + x) ^ 2) := by positivity
      have hCf_eq : Cf * (1 + x) ^ 2 =
          (2 * Ml' + 2 * Mμ' + 4 * ME' + 4 * MR' + 2 * Ma') * (Mmode * (1 + x) ^ 2) + 2 * (1 + x) ^ 2 := by
        rw [hCf_def]; ring
      linarith only [h1, h2, h3, h4, h5, hsq1, hpos_m, hCf_eq]
    have hpb := poly_bound_of_bounded_system ha₀ ha_lo hν1 hν2 hM₀_nn hCf_nn hMw0 (w β)
      hSc.2.2.2.2.2.2 hc₁_bd hc₂_bd he₁_bd he₂_bd hf₁_bd hf₂_bd hode1 hode2
    intro x hx
    rw [hA₀_def, hR_def, hk_def]
    exact hpb x hx
  -- Package the result on `ball β₀ δ`
  let w := deriv (G.Φ i β₀ h₀)
  let a₀ := refA ν β₀
  refine ⟨δ, k, 2 * β₀ * A₀, hδ, by positivity, hβ_mem, fun β hβ => ?_, ?_⟩
  · have hβ_pos : 0 < β := lt_trans (by linarith) (hball β hβ).2.1
    have hβ_hi : β ≤ 2 * β₀ := (hball β hβ).2.2.le
    have hfw1 : (dom0Incl ha₀ (w β)).1 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨(dom0Incl ha₀ (w β)).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w β)).2).1⟩
    have hfw2 : (dom0Incl ha₀ (w β)).2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨(dom0Incl ha₀ (w β)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w β)).2).2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ hfw1).1)).congr
        fun x hx => (hphiDot_eq β hβ x hx).1
    · exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ hfw2).1)).congr
        fun x hx => (hphiDot_eq β hβ x hx).2
    · intro x hx
      obtain ⟨h1, h2⟩ := hpoly_w β hβ x hx
      rw [(hphiDot_eq β hβ x hx).1, (hphiDot_eq β hβ x hx).2, abs_mul, abs_mul, abs_of_pos hβ_pos]
      exact ⟨(mul_le_mul hβ_hi h1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring)),
        (mul_le_mul hβ_hi h2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))⟩
    · intro x hx
      obtain ⟨dU, dV, -, -⟩ := hpt_deriv β hβ x hx
      rw [(hphiDot_eq β hβ x hx).1, (hphiDot_eq β hβ x hx).2,
        ← mul_assoc, inv_mul_cancel₀ hβ_pos.ne', one_mul,
        ← mul_assoc, inv_mul_cancel₀ hβ_pos.ne', one_mul]
      exact ⟨dU, dV⟩
    · intro x hx
      have hwc : ContinuousAt w β := (hball β hβ).1.1.2.1.1.2
      have hcU : ContinuousAt (fun t => t * (dom0EvU ha₀ hx (w t)).re) β :=
        continuousAt_id.mul (Complex.continuous_re.continuousAt.comp
          ((dom0EvU ha₀ hx).continuous.continuousAt.comp hwc))
      have hcV : ContinuousAt (fun t => t * (dom0EvV ha₀ hx (w t)).re) β :=
        continuousAt_id.mul (Complex.continuous_re.continuousAt.comp
          ((dom0EvV ha₀ hx).continuous.continuousAt.comp hwc))
      refine ⟨hcU.congr ?_, hcV.congr ?_⟩
      · filter_upwards [isOpen_ball.mem_nhds hβ] with t ht
        exact (hphiDot_eq t ht x hx).1.symm
      · filter_upwards [isOpen_ball.mem_nhds hβ] with t ht
        exact (hphiDot_eq t ht x hx).2.symm
  · -- Identification `dom0Incl ha₀ (G.phiDot i h₀) = toX2 a₀ (phiDotU β₀) (phiDotV β₀)`
    have h0b : β₀ ∈ ball β₀ δ := mem_ball_self hδ
    have hdot_mem : MemLp (fun x => (phiDotU PF β₀ i x : ℂ)) 2 (ouMeasure a₀) ∧
        MemLp (fun x => (phiDotV PF β₀ i x : ℂ)) 2 (ouMeasure a₀) := by
      have hfw1 : (dom0Incl ha₀ (w β₀)).1 ∈ formDomain ha₀ :=
        mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w β₀)).2).1⟩
      have hfw2 : (dom0Incl ha₀ (w β₀)).2 ∈ formDomain ha₀ :=
        mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w β₀)).2).2⟩
      constructor
      · refine memLp_complex (memLp_of_poly_growth ha₀ (C := 2 * β₀ * A₀) (k := k)
          (aestronglyMeasurable_ouMeasure_of_continuousOn
            ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ hfw1).1)).congr
              fun x hx => (hphiDot_eq β₀ h0b x hx).1)) fun x hx => ?_)
        rw [(hphiDot_eq β₀ h0b x hx.le).1, abs_mul, abs_of_pos hβ₀_pos]
        exact (mul_le_mul (show β₀ ≤ 2 * β₀ by linarith only [hβ₀_pos])
          (hpoly_w β₀ h0b x hx.le).1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      · refine memLp_complex (memLp_of_poly_growth ha₀ (C := 2 * β₀ * A₀) (k := k)
          (aestronglyMeasurable_ouMeasure_of_continuousOn
            ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ hfw2).1)).congr
              fun x hx => (hphiDot_eq β₀ h0b x hx).2)) fun x hx => ?_)
        rw [(hphiDot_eq β₀ h0b x hx.le).2, abs_mul, abs_of_pos hβ₀_pos]
        exact (mul_le_mul (show β₀ ≤ 2 * β₀ by linarith only [hβ₀_pos])
          (hpoly_w β₀ h0b x hx.le).2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have hfw1 : (dom0Incl ha₀ (w β₀)).1 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w β₀)).2).1⟩
    have hfw2 : (dom0Incl ha₀ (w β₀)).2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w β₀)).2).2⟩
    unfold SmoothModes.phiDot toX2
    rw [map_smul]
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (β₀ : ℂ) (dom0Incl ha₀ (w β₀)).1, (ouRep_spec ha₀ hfw1).2.1,
        R10.toLpOU_coeFn_of_memLp hdot_mem.1, ae_pos_ouMeasure a₀] with x h1 h2 h3 hx
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, (hphiDot_eq β₀ h0b x hx.le).1]
      have him := (hpt_deriv β₀ h0b x hx.le).2.2.1
      apply Complex.ext <;> simp [w, him]
    · rw [Prod.smul_snd]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (β₀ : ℂ) (dom0Incl ha₀ (w β₀)).2, (ouRep_spec ha₀ hfw2).2.1,
        R10.toLpOU_coeFn_of_memLp hdot_mem.2, ae_pos_ouMeasure a₀] with x h1 h2 h3 hx
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, (hphiDot_eq β₀ h0b x hx.le).2]
      have him := (hpt_deriv β₀ h0b x hx.le).2.2.2
      apply Complex.ext <;> simp [w, him]

/-- **Pointwise `C¹` regularity and locally uniform polynomial envelope of `phiDotU / phiDotV`**
for ALL five modes `i : ModeIdx` of `Φ : FinalData ν wPin`. -/
theorem phi_pointwise_C1_and_poly_env {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, max Φ.β₁ Φ.modes.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ (β₀ : ℝ) (h₀ : Φ.β₁ ≤ β₀), βstar < β₀ → ∀ i : ModeIdx,
        ∃ (δ : ℝ) (k : ℕ) (A : ℝ), 0 < δ ∧ 0 ≤ A ∧
          (∀ β ∈ ball β₀ δ, Φ.β₁ ≤ β ∧ βstar < β) ∧
          (∀ β ∈ ball β₀ δ,
            ContinuousOn (phiDotU Φ.PF β i) (Ici 0) ∧
            ContinuousOn (phiDotV Φ.PF β i) (Ici 0) ∧
            (∀ x ≥ 0, |phiDotU Φ.PF β i x| ≤ A * (1 + x) ^ k ∧
              |phiDotV Φ.PF β i x| ≤ A * (1 + x) ^ k) ∧
            (∀ x ≥ 0,
              HasDerivAt (fun t => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiU i x else 0)
                (β⁻¹ * phiDotU Φ.PF β i x) β ∧
              HasDerivAt (fun t => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiV i x else 0)
                (β⁻¹ * phiDotV Φ.PF β i x) β) ∧
            (∀ x ≥ 0,
              ContinuousAt (fun t => phiDotU Φ.PF t i x) β ∧
              ContinuousAt (fun t => phiDotV Φ.PF t i x) β)) ∧
          dom0Incl (Φ.PF.coupled β₀ h₀).ha (Φ.modes.phiDot i h₀) =
            toX2 (refA ν β₀) (phiDotU Φ.PF β₀ i) (phiDotV Φ.PF β₀ i) :=
  phi_pointwise_C1_and_poly_env_gen Φ.hν1 Φ.hν2.le Φ.PF Φ.lam Φ.isNamed Φ.modes Φ.modes_g

/-- **Every mode column `β ↦ colIn (Φ.PF.five β hβ) i b` is `C¹` in EVERY Gaussian space `H2Space b`
(`b > 0`)**, with derivative `(β⁻¹ : ℝ) • toX2 b (phiDotU Φ.PF β i) (phiDotV Φ.PF β i)` continuous in `β`. -/
theorem phi_toX2_C1 {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, max Φ.β₁ Φ.modes.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ (b : ℝ), 0 < b → ∀ (i : ModeIdx) (β : ℝ), βstar < β →
        HasDerivAt (fun t => if ht : Φ.β₁ ≤ t then colIn (Φ.PF.five t ht) i b else 0)
          ((β⁻¹ : ℝ) • toX2 b (phiDotU Φ.PF β i) (phiDotV Φ.PF β i)) β ∧
        ContinuousAt (fun t => toX2 b (phiDotU Φ.PF t i) (phiDotV Φ.PF t i)) β ∧
        MemLp (fun x => (phiDotU Φ.PF β i x : ℂ)) 2 (ouMeasure b) ∧
        MemLp (fun x => (phiDotV Φ.PF β i x : ℂ)) 2 (ouMeasure b) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨β₁, hβ₁_ge, hβ₁_gt1, h1⟩ := phi_pointwise_C1_and_poly_env Φ
  obtain ⟨Cm, nm, β₂, hCm, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β₃, hcl⟩ := Φ.isNamed.columns_classical
  obtain ⟨β₄, ha_cd, -, hP_cd, -, -, -⟩ := scalars_C1 hνI
  set βstar : ℝ := max (max β₁ β₂) (max β₃ β₄)
  have hge : max Φ.β₁ Φ.modes.βs ≤ βstar := hβ₁_ge.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgt1 : 1 < βstar := lt_of_lt_of_le hβ₁_gt1 ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨βstar, hge, hgt1, fun b hb i β₀ hβ₀ => ?_⟩
  have h₀ : Φ.β₁ ≤ β₀ := ((le_max_left _ _).trans hge).trans hβ₀.le
  have hβ₀_pos : 0 < β₀ := lt_trans (lt_trans zero_lt_one hgt1) hβ₀
  have hβ₀_1 : β₁ < β₀ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hβ₀
  have hβ₀_4 : β₄ < β₀ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hβ₀
  obtain ⟨δ₁, k₁, A₁, hδ₁, hA₁, hmem₁, hpt₁, -⟩ := h1 β₀ h₀ hβ₀_1 i
  have ha_cont : ContinuousAt (refA ν) β₀ := ha_cd.continuousOn.continuousAt (Ioi_mem_nhds hβ₀_4)
  have hP_cont : ContinuousAt (Dyn.refP ν) β₀ := hP_cd.continuousOn.continuousAt (Ioi_mem_nhds hβ₀_4)
  have hball1_ev : ∀ᶠ β in 𝓝 β₀, β ∈ ball β₀ δ₁ := ball_mem_nhds β₀ hδ₁
  have hgt_ev : ∀ᶠ β in 𝓝 β₀, βstar < β := Ioi_mem_nhds hβ₀
  have hIoo_ev : ∀ᶠ β in 𝓝 β₀, β₀ / 2 < β ∧ β < 2 * β₀ :=
    Ioo_mem_nhds (show β₀ / 2 < β₀ by linarith) (show β₀ < 2 * β₀ by linarith)
  have hball_ev := ((hball1_ev.and hgt_ev).and
    ((bdd_nhds_loc ha_cont).and (bdd_nhds_loc hP_cont))).and hIoo_ev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hball_ev
  set Ma : ℝ := |refA ν β₀| + 1
  set MP : ℝ := |Dyn.refP ν β₀| + 1
  set A : ℝ := max (Cm * Ma ^ nm * MP) ((β₀ / 2)⁻¹ * A₁)
  set k : ℕ := max 1 k₁
  have hA0 : 0 ≤ A := le_trans (by positivity) (le_max_right _ _)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkk1 : k₁ ≤ k := le_max_right _ _
  have hC1_u := Reg.toLpOU_C1 hb (k := k)
    (f := fun t x => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiU i x else 0)
    (fd := fun t x => t⁻¹ * phiDotU Φ.PF t i x)
    (β₀ := β₀) (δ := δ) (A := A)
    (fun t ht => by
      have hgt : βstar < t := (hball t ht).1.1.2
      have htm : Φ.β₁ ≤ t := ((le_max_left _ _).trans hge).trans hgt.le
      have ht3 : β₃ ≤ t := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hgt.le
      simpa only [dite_eq_left htm] using (hcl t htm ht3 i).1.cont0)
    (fun t ht => continuousOn_const.mul (hpt₁ t (hball t ht).1.1.1).1)
    (fun t ht x hx => by
      have hgt : βstar < t := (hball t ht).1.1.2
      have htm : Φ.β₁ ≤ t := ((le_max_left _ _).trans hge).trans hgt.le
      have ht2 : β₂ ≤ t := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hgt.le
      rw [dite_eq_left htm]
      have hbd := (hmb t htm ht2 i x hx.le).1
      have ha_pos : 0 ≤ refA ν t := (Φ.PF.coupled t htm).ha.le
      have hP_pos : 0 ≤ Dyn.refP ν t := (Φ.PF.five t htm).hP_pos.le
      have ha_le : refA ν t ≤ Ma := (le_abs_self _).trans (hball t ht).1.2.1
      have hP_le : Dyn.refP ν t ≤ MP := (le_abs_self _).trans (hball t ht).1.2.2
      have h1x : 1 + x ≤ (1 + x) ^ k := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + x) hk1
      calc |(Φ.PF.five t htm).phiU i x|
          ≤ Cm * refA ν t ^ nm * Dyn.refP ν t * (1 + x) := by linarith [abs_nonneg ((Φ.PF.five t htm).phiV i x)]
        _ ≤ (Cm * Ma ^ nm * MP) * (1 + x) ^ k :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos ha_le nm) (by linarith))
              hP_le hP_pos (by positivity)) h1x (by linarith) (by positivity)
        _ ≤ A * (1 + x) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (fun t ht x hx => by
      have ht1 := (hball t ht).1.1.1
      have htpos : β₀ / 2 < t := (hball t ht).2.1
      have hti : |t⁻¹| ≤ (β₀ / 2)⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr (by linarith))]
        exact inv_anti₀ (by linarith) htpos.le
      rw [abs_mul]
      calc |t⁻¹| * |phiDotU Φ.PF t i x|
          ≤ (β₀ / 2)⁻¹ * (A₁ * (1 + x) ^ k₁) := mul_le_mul hti ((hpt₁ t ht1).2.2.1 x hx.le).1 (abs_nonneg _) (by positivity)
        _ = ((β₀ / 2)⁻¹ * A₁) * (1 + x) ^ k₁ := by ring
        _ ≤ A * (1 + x) ^ k := mul_le_mul (le_max_right _ _)
            (pow_le_pow_right₀ (by linarith) hkk1) (by positivity) hA0)
    (fun t ht x hx => ((hpt₁ t (hball t ht).1.1.1).2.2.2.1 x hx.le).1)
    (fun t ht x hx => (continuousAt_id.inv₀ (by show t ≠ 0; linarith [(hball t ht).2.1])).mul
      ((hpt₁ t (hball t ht).1.1.1).2.2.2.2 x hx.le).1)
    β₀ (mem_ball_self hδ)
  have hC1_v := Reg.toLpOU_C1 hb (k := k)
    (f := fun t x => if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiV i x else 0)
    (fd := fun t x => t⁻¹ * phiDotV Φ.PF t i x)
    (β₀ := β₀) (δ := δ) (A := A)
    (fun t ht => by
      have hgt : βstar < t := (hball t ht).1.1.2
      have htm : Φ.β₁ ≤ t := ((le_max_left _ _).trans hge).trans hgt.le
      have ht3 : β₃ ≤ t := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hgt.le
      simpa only [dite_eq_left htm] using (hcl t htm ht3 i).2.cont0)
    (fun t ht => continuousOn_const.mul (hpt₁ t (hball t ht).1.1.1).2.1)
    (fun t ht x hx => by
      have hgt : βstar < t := (hball t ht).1.1.2
      have htm : Φ.β₁ ≤ t := ((le_max_left _ _).trans hge).trans hgt.le
      have ht2 : β₂ ≤ t := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hgt.le
      rw [dite_eq_left htm]
      have hbd := (hmb t htm ht2 i x hx.le).1
      have ha_pos : 0 ≤ refA ν t := (Φ.PF.coupled t htm).ha.le
      have hP_pos : 0 ≤ Dyn.refP ν t := (Φ.PF.five t htm).hP_pos.le
      have ha_le : refA ν t ≤ Ma := (le_abs_self _).trans (hball t ht).1.2.1
      have hP_le : Dyn.refP ν t ≤ MP := (le_abs_self _).trans (hball t ht).1.2.2
      have h1x : 1 + x ≤ (1 + x) ^ k := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + x) hk1
      calc |(Φ.PF.five t htm).phiV i x|
          ≤ Cm * refA ν t ^ nm * Dyn.refP ν t * (1 + x) := by linarith [abs_nonneg ((Φ.PF.five t htm).phiU i x)]
        _ ≤ (Cm * Ma ^ nm * MP) * (1 + x) ^ k :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos ha_le nm) (by linarith))
              hP_le hP_pos (by positivity)) h1x (by linarith) (by positivity)
        _ ≤ A * (1 + x) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (fun t ht x hx => by
      have ht1 := (hball t ht).1.1.1
      have htpos : β₀ / 2 < t := (hball t ht).2.1
      have hti : |t⁻¹| ≤ (β₀ / 2)⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr (by linarith))]
        exact inv_anti₀ (by linarith) htpos.le
      rw [abs_mul]
      calc |t⁻¹| * |phiDotV Φ.PF t i x|
          ≤ (β₀ / 2)⁻¹ * (A₁ * (1 + x) ^ k₁) := mul_le_mul hti ((hpt₁ t ht1).2.2.1 x hx.le).2 (abs_nonneg _) (by positivity)
        _ = ((β₀ / 2)⁻¹ * A₁) * (1 + x) ^ k₁ := by ring
        _ ≤ A * (1 + x) ^ k := mul_le_mul (le_max_right _ _)
            (pow_le_pow_right₀ (by linarith) hkk1) (by positivity) hA0)
    (fun t ht x hx => ((hpt₁ t (hball t ht).1.1.1).2.2.2.1 x hx.le).2)
    (fun t ht x hx => (continuousAt_id.inv₀ (by show t ≠ 0; linarith [(hball t ht).2.1])).mul
      ((hpt₁ t (hball t ht).1.1.1).2.2.2.2 x hx.le).2)
    β₀ (mem_ball_self hδ)
  -- MemLp of `phiDotU / phiDotV` at `β₀` and on `ball β₀ δ`
  have hmem_dot : ∀ t ∈ ball β₀ δ,
      MemLp (fun x => (phiDotU Φ.PF t i x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (phiDotV Φ.PF t i x : ℂ)) 2 (ouMeasure b) := fun t ht => by
    have ht1 := (hball t ht).1.1.1
    exact ⟨memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn (hpt₁ t ht1).1)
        fun x hx => ((hpt₁ t ht1).2.2.1 x hx.le).1),
      memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn (hpt₁ t ht1).2.1)
        fun x hx => ((hpt₁ t ht1).2.2.1 x hx.le).2)⟩
  have hsmul_toLp : ∀ (t : ℝ) (g : ℝ → ℝ), MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b) →
      R10.toLpOU b (fun x => ((t * g x : ℝ) : ℂ)) = (t : ℝ) • R10.toLpOU b (fun x => (g x : ℂ)) := by
    intro t g hg
    have htg : MemLp (fun x => ((t * g x : ℝ) : ℂ)) 2 (ouMeasure b) := by
      simpa only [Complex.ofReal_mul] using hg.const_mul (t : ℂ)
    rw [real_smul_hspace, R10.toLpOU_eq_of_memLp htg, R10.toLpOU_eq_of_memLp hg]
    apply Lp.ext
    filter_upwards [htg.coeFn_toLp, Lp.coeFn_smul (t : ℂ) (hg.toLp _), hg.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Complex.ofReal_mul]
  have h0b : β₀ ∈ ball β₀ δ := mem_ball_self hδ
  refine ⟨?_, ?_, (hmem_dot β₀ h0b).1, (hmem_dot β₀ h0b).2⟩
  · have hd := hC1_u.1.prodMk hC1_v.1
    have hev : (fun t => (R10.toLpOU b fun x => ((if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiU i x else 0 : ℝ) : ℂ),
        R10.toLpOU b fun x => ((if ht : Φ.β₁ ≤ t then (Φ.PF.five t ht).phiV i x else 0 : ℝ) : ℂ))) =ᶠ[𝓝 β₀]
        fun t => if ht : Φ.β₁ ≤ t then colIn (Φ.PF.five t ht) i b else 0 := by
      filter_upwards [isOpen_ball.mem_nhds h0b] with t ht
      have htm : Φ.β₁ ≤ t := ((le_max_left _ _).trans hge).trans (hball t ht).1.1.2.le
      simp only [dite_eq_left htm]; rfl
    refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    refine Prod.ext (hsmul_toLp β₀⁻¹ _ (hmem_dot β₀ h0b).1) (hsmul_toLp β₀⁻¹ _ (hmem_dot β₀ h0b).2)
  · have hc := continuousAt_id.smul (hC1_u.2.prodMk hC1_v.2)
    refine hc.congr ?_
    filter_upwards [isOpen_ball.mem_nhds h0b] with t ht
    have ht0 : t ≠ 0 := by linarith [(hball t ht).2.1]
    have e1 := hsmul_toLp t⁻¹ _ (hmem_dot t ht).1
    have e2 := hsmul_toLp t⁻¹ _ (hmem_dot t ht).2
    show t • (R10.toLpOU b fun x => ((t⁻¹ * phiDotU Φ.PF t i x : ℝ) : ℂ),
        R10.toLpOU b fun x => ((t⁻¹ * phiDotV Φ.PF t i x : ℝ) : ℂ)) = _
    rw [e1, e2, ← Prod.smul_mk, smul_smul, mul_inv_cancel₀ ht0, one_smul]
    rfl

end ModePolyEnv

/-! ### Section 3: Joint continuity of `phiU/V`, `phiU1/V1` and continuity of `Ds.linOp (colIn S_β i as)` -/

section ModeCont

/-- **Joint continuity** of `(β, x) ↦ (phiU, phiV, phiU1, phiV1)` on `Ioi βstar ×ˢ Ici 0`. -/
theorem phi_and_deriv_joint_continuousOn {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, max Φ.β₁ Φ.modes.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ i : ModeIdx,
        ContinuousOn (fun p : ℝ × ℝ => if h : Φ.β₁ ≤ p.1 then (Φ.PF.five p.1 h).phiU i p.2 else 0)
          (Ioi βstar ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => if h : Φ.β₁ ≤ p.1 then (Φ.PF.five p.1 h).phiV i p.2 else 0)
          (Ioi βstar ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => if h : Φ.β₁ ≤ p.1 then phiU1 (Φ.PF.five p.1 h) i p.2 else 0)
          (Ioi βstar ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => if h : Φ.β₁ ≤ p.1 then phiV1 (Φ.PF.five p.1 h) i p.2 else 0)
          (Ioi βstar ×ˢ Ici 0) := by
  obtain ⟨βcl, hcl⟩ := Φ.isNamed.columns_classical
  set βstar : ℝ := max (max Φ.β₁ Φ.modes.βs) (max βcl 2)
  have hge : max Φ.β₁ Φ.modes.βs ≤ βstar := le_max_left _ _
  have hgt1 : 1 < βstar := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨βstar, hge, hgt1, fun i => ?_⟩
  -- Helper: given a `dom0Submodule ha₀`-valued `ContinuousAt` curve `Φfn`, `(β, x) ↦ (ouRep (Φfn β) x).re`
  -- and `(β, x) ↦ (ouRepD (Φfn β) x).re` are jointly `ContinuousWithinAt` at `(β₀, x₀) ∈ Ioi βstar ×ˢ Ici 0`.
  have hjoint : ∀ p₀ ∈ Ioi βstar ×ˢ Ici (0 : ℝ),
      ContinuousWithinAt (fun p : ℝ × ℝ => if h : Φ.β₁ ≤ p.1 then (Φ.PF.five p.1 h).phiU i p.2 else 0)
        (Ioi βstar ×ˢ Ici 0) p₀ ∧
      ContinuousWithinAt (fun p : ℝ × ℝ => if h : Φ.β₁ ≤ p.1 then (Φ.PF.five p.1 h).phiV i p.2 else 0)
        (Ioi βstar ×ˢ Ici 0) p₀ ∧
      ContinuousWithinAt (fun p : ℝ × ℝ => if h : Φ.β₁ ≤ p.1 then phiU1 (Φ.PF.five p.1 h) i p.2 else 0)
        (Ioi βstar ×ˢ Ici 0) p₀ ∧
      ContinuousWithinAt (fun p : ℝ × ℝ => if h : Φ.β₁ ≤ p.1 then phiV1 (Φ.PF.five p.1 h) i p.2 else 0)
        (Ioi βstar ×ˢ Ici 0) p₀ := by
    intro p₀ hp₀
    have hβ₀ : βstar < p₀.1 := hp₀.1
    have hx₀ : 0 ≤ p₀.2 := hp₀.2
    have h₀ : Φ.β₁ ≤ p₀.1 := ((le_max_left _ _).trans hge).trans hβ₀.le
    have hβ₀_s : Φ.modes.βs < p₀.1 := lt_of_le_of_lt ((le_max_right _ _).trans hge) hβ₀
    set a₀ := refA ν p₀.1
    have ha₀ : 0 < a₀ := (Φ.PF.coupled p₀.1 h₀).ha
    set Φfn := Φ.modes.Φ i p₀.1 h₀
    have hΦc : ContinuousAt Φfn p₀.1 := (Φ.modes.Φ_C1 i p₀.1 h₀ hβ₀_s).continuousAt
    have hrep := Φ.modes.Φ_rep i p₀.1 h₀ hβ₀_s
    -- Common estimate for any component with `‖ev x (Φfn β - Φfn β₀)‖ ≤ C(x₀) * ‖Φfn β - Φfn β₀‖`
    have hjoint_eval : ∀ (ev : dom0Submodule ha₀ → ℝ → ℂ) (C : ℝ), 0 ≤ C →
        ContinuousOn (ev (Φfn p₀.1)) (Ici 0) →
        (∀ w : dom0Submodule ha₀, ∀ x, 0 ≤ x → x ≤ p₀.2 + 1 →
          ‖ev w x - ev (Φfn p₀.1) x‖ ≤ C * ‖w - Φfn p₀.1‖) →
        ContinuousWithinAt (fun p : ℝ × ℝ => (ev (Φfn p.1) p.2).re) (Ioi βstar ×ˢ Ici 0) p₀ := by
      intro ev C hC hcont0 hlip
      refine Complex.continuous_re.continuousAt.comp_continuousWithinAt ?_
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hcont_x : ContinuousWithinAt (ev (Φfn p₀.1)) (Ici 0) p₀.2 := hcont0 p₀.2 hx₀
      obtain ⟨δ₁, hδ₁, hε1⟩ := Metric.continuousWithinAt_iff.mp hcont_x (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hε2⟩ := Metric.continuousAt_iff.mp hΦc (ε / (2 * (C + 1))) (by positivity)
      refine ⟨min (min δ₁ 1) δ₂, by positivity, fun p hp hdist => ?_⟩
      have hd1 : dist p.1 p₀.1 < δ₂ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      have hd2 : dist p.2 p₀.2 < δ₁ := lt_of_le_of_lt (le_max_right _ _)
        (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
      have hd3 : dist p.2 p₀.2 < 1 := lt_of_le_of_lt (le_max_right _ _)
        (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
      have hpx_le : p.2 ≤ p₀.2 + 1 := by
        rw [Real.dist_eq] at hd3; linarith [(abs_lt.mp hd3).2]
      have ht1 : dist (ev (Φfn p.1) p.2) (ev (Φfn p₀.1) p.2) < ε / 2 := by
        rw [dist_eq_norm]
        have h1 := hlip (Φfn p.1) p.2 hp.2 hpx_le
        have h2 := hε2 hd1
        rw [dist_eq_norm] at h2
        calc ‖ev (Φfn p.1) p.2 - ev (Φfn p₀.1) p.2‖
            ≤ C * ‖Φfn p.1 - Φfn p₀.1‖ := h1
          _ ≤ (C + 1) * ‖Φfn p.1 - Φfn p₀.1‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left h2 (by positivity)
          _ = ε / 2 := by field_simp
      have ht2 : dist (ev (Φfn p₀.1) p.2) (ev (Φfn p₀.1) p₀.2) < ε / 2 := hε1 hp.2 hd2
      exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
    -- Build the 4 `ContinuousWithinAt` conclusions
    have hEv_congr : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioi βstar ×ˢ Ici 0] p₀,
        (∃ h : Φ.β₁ ≤ p.1,
          (if ht : Φ.β₁ ≤ p.1 then (Φ.PF.five p.1 ht).phiU i p.2 else 0) =
            (ouRep ha₀ (dom0Incl ha₀ (Φfn p.1)).1 p.2).re ∧
          (if ht : Φ.β₁ ≤ p.1 then (Φ.PF.five p.1 ht).phiV i p.2 else 0) =
            (ouRep ha₀ (dom0Incl ha₀ (Φfn p.1)).2 p.2).re ∧
          (if ht : Φ.β₁ ≤ p.1 then phiU1 (Φ.PF.five p.1 ht) i p.2 else 0) =
            (ouRepD ha₀ (dom0Incl ha₀ (Φfn p.1)).1 p.2).re ∧
          (if ht : Φ.β₁ ≤ p.1 then phiV1 (Φ.PF.five p.1 ht) i p.2 else 0) =
            (ouRepD ha₀ (dom0Incl ha₀ (Φfn p.1)).2 p.2).re) := by
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioi βstar ×ˢ Ici 0] p₀,
          ∀ hβ : Φ.β₁ ≤ p.1, dom0Incl ha₀ (Φfn p.1) = (Φ.modes.g i p.1 : ℂ) • colIn (Φ.PF.five p.1 hβ) i a₀ :=
        (continuousAt_fst.eventually hrep).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, h1] with p hp hrep_p
      have hgt : βstar < p.1 := hp.1
      have hpm : Φ.β₁ ≤ p.1 := ((le_max_left _ _).trans hge).trans hgt.le
      have hpcl : βcl ≤ p.1 := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hgt.le
      have hrepp := hrep_p hpm
      rw [Φ.modes_g i p.1, Complex.ofReal_one, one_smul] at hrepp
      obtain ⟨cu, cv⟩ := hcl p.1 hpm hpcl i
      obtain ⟨rU, rV⟩ := ouRep_colIn (Φ.PF.five p.1 hpm) i ha₀ cu cv p.2 hp.2
      refine ⟨hpm, ?_, ?_, ?_, ?_⟩
      · rw [dite_eq_left hpm, hrepp, rU, Complex.ofReal_re]
      · rw [dite_eq_left hpm, hrepp, rV, Complex.ofReal_re]
      · rw [dite_eq_left hpm, hrepp]
        rcases eq_or_lt_of_le (mem_Ici.mp hp.2) with hx0 | hxpos
        · rw [← hx0]
          have h1' : phiU1 (Φ.PF.five p.1 hpm) i 0 = 0 := cu.neumann
          have h2' : ouRepD ha₀ (colIn (Φ.PF.five p.1 hpm) i a₀).1 0 = 0 :=
            (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom _ i ha₀ cu cv)).1⟩).2.1
          rw [h1', h2', Complex.zero_re]
        · have h2' := (ouRepD_smul_colIn (Φ.PF.five p.1 hpm) i ha₀ cu cv 1 p.2 hxpos).1
          rw [one_smul, one_mul] at h2'
          rw [h2', Complex.ofReal_re]
      · rw [dite_eq_left hpm, hrepp]
        rcases eq_or_lt_of_le (mem_Ici.mp hp.2) with hx0 | hxpos
        · rw [← hx0]
          have h1' : phiV1 (Φ.PF.five p.1 hpm) i 0 = 0 := cv.neumann
          have h2' : ouRepD ha₀ (colIn (Φ.PF.five p.1 hpm) i a₀).2 0 = 0 :=
            (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom _ i ha₀ cu cv)).2⟩).2.1
          rw [h1', h2', Complex.zero_re]
        · have h2' := (ouRepD_smul_colIn (Φ.PF.five p.1 hpm) i ha₀ cu cv 1 p.2 hxpos).2
          rw [one_smul, one_mul] at h2'
          rw [h2', Complex.ofReal_re]
    have h0eq := hEv_congr.self_of_nhdsWithin hp₀
    have hfu0 : (dom0Incl ha₀ (Φfn p₀.1)).1 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (Φfn p₀.1)).2).1⟩
    have hfv0 : (dom0Incl ha₀ (Φfn p₀.1)).2 ∈ formDomain ha₀ :=
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (Φfn p₀.1)).2).2⟩
    have hdu0 : ContinuousOn (ouRepD ha₀ (dom0Incl ha₀ (Φfn p₀.1)).1) (Ici 0) :=
      (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (Φfn p₀.1)).2).1⟩).1
    have hdv0 : ContinuousOn (ouRepD ha₀ (dom0Incl ha₀ (Φfn p₀.1)).2) (Ici 0) :=
      (ouRep_domain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (Φfn p₀.1)).2).2⟩).1
    have hinv_le : ∀ x, 0 ≤ x → x ≤ p₀.2 + 1 → (ouW a₀ x)⁻¹ ≤ (ouW a₀ (p₀.2 + 1))⁻¹ := by
      intro x hx hle
      rw [inv_le_inv₀ (ouW_pos a₀ x) (ouW_pos a₀ (p₀.2 + 1))]
      unfold ouW
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (show x ^ 2 ≤ (p₀.2 + 1) ^ 2 by nlinarith) ha₀.le])
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hjoint_eval (fun w x => ouRep ha₀ (dom0Incl ha₀ w).1 x)
          (9 * Real.exp (a₀ * (p₀.2 + 1 + 1) ^ 2 / 4)) (by positivity) (ouRep_spec ha₀ hfu0).1
          fun w x hx hle => ?_).congr_of_eventuallyEq
          (hEv_congr.mono fun p hp => hp.choose_spec.1) h0eq.choose_spec.1
      have h1 : ouRep ha₀ (dom0Incl ha₀ w).1 x - ouRep ha₀ (dom0Incl ha₀ (Φfn p₀.1)).1 x =
          dom0EvU ha₀ hx (w - Φfn p₀.1) := by rw [map_sub]; rfl
      rw [h1]
      have h2 := norm_ouRep_le_graph ha₀
        ⟨(dom0Incl ha₀ (w - Φfn p₀.1)).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - Φfn p₀.1)).2).1⟩ hx
        ((norm_fst_le _).trans (norm_dom0Incl_le ha₀ _))
        (by
          have hg : ouGen ha₀ ⟨(dom0Incl ha₀ (w - Φfn p₀.1)).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - Φfn p₀.1)).2).1⟩ =
              (dom0Gen ha₀ (w - Φfn p₀.1)).1 := (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ _)).symm
          rw [hg]; exact (norm_fst_le _).trans (norm_dom0Gen_le ha₀ _))
      have hexp : Real.exp (a₀ * (x + 1) ^ 2 / 4) ≤ Real.exp (a₀ * (p₀.2 + 1 + 1) ^ 2 / 4) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (show (x + 1) ^ 2 ≤ (p₀.2 + 1 + 1) ^ 2 by nlinarith) ha₀.le])
      exact h2.trans (by gcongr)
    · refine (hjoint_eval (fun w x => ouRep ha₀ (dom0Incl ha₀ w).2 x)
          (9 * Real.exp (a₀ * (p₀.2 + 1 + 1) ^ 2 / 4)) (by positivity) (ouRep_spec ha₀ hfv0).1
          fun w x hx hle => ?_).congr_of_eventuallyEq
          (hEv_congr.mono fun p hp => hp.choose_spec.2.1) h0eq.choose_spec.2.1
      have h1 : ouRep ha₀ (dom0Incl ha₀ w).2 x - ouRep ha₀ (dom0Incl ha₀ (Φfn p₀.1)).2 x =
          dom0EvV ha₀ hx (w - Φfn p₀.1) := by rw [map_sub]; rfl
      rw [h1]
      have h2 := norm_ouRep_le_graph ha₀
        ⟨(dom0Incl ha₀ (w - Φfn p₀.1)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - Φfn p₀.1)).2).2⟩ hx
        ((norm_snd_le _).trans (norm_dom0Incl_le ha₀ _))
        (by
          have hg : ouGen ha₀ ⟨(dom0Incl ha₀ (w - Φfn p₀.1)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - Φfn p₀.1)).2).2⟩ =
              (dom0Gen ha₀ (w - Φfn p₀.1)).2 := (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ _)).symm
          rw [hg]; exact (norm_snd_le _).trans (norm_dom0Gen_le ha₀ _))
      have hexp : Real.exp (a₀ * (x + 1) ^ 2 / 4) ≤ Real.exp (a₀ * (p₀.2 + 1 + 1) ^ 2 / 4) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (show (x + 1) ^ 2 ≤ (p₀.2 + 1 + 1) ^ 2 by nlinarith) ha₀.le])
      exact h2.trans (by gcongr)
    · refine (hjoint_eval (fun w x => ouRepD ha₀ (dom0Incl ha₀ w).1 x)
          ((ouW a₀ (p₀.2 + 1))⁻¹ * ouConstOneNorm ha₀)
          (mul_nonneg (inv_nonneg.mpr (ouW_pos a₀ _).le) (by unfold ouConstOneNorm; exact norm_nonneg _))
          hdu0 fun w x hx hle => ?_).congr_of_eventuallyEq
          (hEv_congr.mono fun p hp => hp.choose_spec.2.2.1) h0eq.choose_spec.2.2.1
      have h1 : ouRepD ha₀ (dom0Incl ha₀ w).1 x - ouRepD ha₀ (dom0Incl ha₀ (Φfn p₀.1)).1 x =
          dom0EvDU ha₀ hx (w - Φfn p₀.1) := by rw [map_sub]; rfl
      rw [h1]
      have h2 := norm_ouRepD_le_graph ha₀
        ⟨(dom0Incl ha₀ (w - Φfn p₀.1)).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - Φfn p₀.1)).2).1⟩ hx
      have hg : ouGen ha₀ ⟨(dom0Incl ha₀ (w - Φfn p₀.1)).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - Φfn p₀.1)).2).1⟩ =
          (dom0Gen ha₀ (w - Φfn p₀.1)).1 := (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ _)).symm
      rw [hg] at h2
      have h3 : ‖(dom0Gen ha₀ (w - Φfn p₀.1)).1‖ ≤ ‖w - Φfn p₀.1‖ :=
        (norm_fst_le _).trans (norm_dom0Gen_le ha₀ _)
      have hcn : 0 ≤ ouConstOneNorm ha₀ := by unfold ouConstOneNorm; exact norm_nonneg _
      have hi := hinv_le x hx hle
      exact h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right hi hcn) h3 (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (ouW_pos a₀ _).le) hcn))
    · refine (hjoint_eval (fun w x => ouRepD ha₀ (dom0Incl ha₀ w).2 x)
          ((ouW a₀ (p₀.2 + 1))⁻¹ * ouConstOneNorm ha₀)
          (mul_nonneg (inv_nonneg.mpr (ouW_pos a₀ _).le) (by unfold ouConstOneNorm; exact norm_nonneg _))
          hdv0 fun w x hx hle => ?_).congr_of_eventuallyEq
          (hEv_congr.mono fun p hp => hp.choose_spec.2.2.2) h0eq.choose_spec.2.2.2
      have h1 : ouRepD ha₀ (dom0Incl ha₀ w).2 x - ouRepD ha₀ (dom0Incl ha₀ (Φfn p₀.1)).2 x =
          dom0EvDV ha₀ hx (w - Φfn p₀.1) := by rw [map_sub]; rfl
      rw [h1]
      have h2 := norm_ouRepD_le_graph ha₀
        ⟨(dom0Incl ha₀ (w - Φfn p₀.1)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - Φfn p₀.1)).2).2⟩ hx
      have hg : ouGen ha₀ ⟨(dom0Incl ha₀ (w - Φfn p₀.1)).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ (w - Φfn p₀.1)).2).2⟩ =
          (dom0Gen ha₀ (w - Φfn p₀.1)).2 := (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ _)).symm
      rw [hg] at h2
      have h3 : ‖(dom0Gen ha₀ (w - Φfn p₀.1)).2‖ ≤ ‖w - Φfn p₀.1‖ :=
        (norm_snd_le _).trans (norm_dom0Gen_le ha₀ _)
      have hcn : 0 ≤ ouConstOneNorm ha₀ := by unfold ouConstOneNorm; exact norm_nonneg _
      have hi := hinv_le x hx hle
      exact h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right hi hcn) h3 (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (ouW_pos a₀ _).le) hcn))
  exact ⟨fun p hp => (hjoint p hp).1, fun p hp => (hjoint p hp).2.1,
    fun p hp => (hjoint p hp).2.2.1, fun p hp => (hjoint p hp).2.2.2⟩

/-- Pointwise eigenvalue identity for `(S.phiU i, S.phiV i)` at `x > 0` under `columns_classical`. -/
lemma phi_linOpPt_eq {ν β : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β (refA ν β)}
    (S : FiveModeData ν β (refA ν β) wPin D) (i : ModeIdx)
    (cu : ClassicalNeumann (S.phiU i) (phiU1 S i) (phiU2 S i))
    (cv : ClassicalNeumann (S.phiV i) (phiV1 S i) (phiV2 S i))
    {x : ℝ} (hx : 0 < x) :
    linOpPtU ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiU i x ∧
    linOpPtV ν β (S.phiU i) (S.phiV i) x = S.eig i * S.phiV i x := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) D.hν1
  obtain ⟨du1, du2⟩ := ClassicalNeumann.deriv_eq cu hx
  obtain ⟨dv1, dv2⟩ := ClassicalNeumann.deriv_eq cv hx
  obtain ⟨pE, pF, pμ⟩ := Exact.prof_eval D hx
  constructor
  · unfold linOpPtU; rw [du1, du2]; unfold phiU2; rw [pE, pF, pμ]
    have hν' : ν ≠ 0 := hν0.ne'
    field_simp [hν']; ring
  · unfold linOpPtV; rw [dv1, dv2]; unfold phiV2; rw [pE, pF]
    have hν' : ν ≠ 0 := hν0.ne'
    field_simp [hν']; ring

set_option maxHeartbeats 1600000 in
/-- **Continuity of `β ↦ Ds.linOp ⟨colIn (PF.five β hβ) i as, _⟩`** at every `β₀ > βstar`,
for any fixed base parameter `βs > βstar` (`as = refA ν βs`) and ANY mode `i : ModeIdx`. -/
private theorem linOp_phi_continuousAt_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (hNamed : IsNamed PF lamFn) (G : SmoothModes PF lamFn)
    (β₁ : ℝ) (hβ₁_ge : max βmin G.βs ≤ β₁) (hβ₁_gt1 : 1 < β₁)
    (hjoint : ∀ i : ModeIdx,
      ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then (PF.five p.1 h).phiU i p.2 else 0)
        (Ioi β₁ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then (PF.five p.1 h).phiV i p.2 else 0)
        (Ioi β₁ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then phiU1 (PF.five p.1 h) i p.2 else 0)
        (Ioi β₁ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => if h : βmin ≤ p.1 then phiV1 (PF.five p.1 h) i p.2 else 0)
        (Ioi β₁ ×ˢ Ici 0)) :
    ∃ βstar : ℝ, max βmin G.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ (βs : ℝ) (hβs : βmin ≤ βs), βstar < βs →
        let as := refA ν βs
        let Ds := PF.coupled βs hβs
        ∀ (i : ModeIdx) (β₀ : ℝ), βstar < β₀ →
          ContinuousAt (fun β =>
            if h : βmin ≤ β then
              toX2 as (linOpPtU ν βs ((PF.five β h).phiU i) ((PF.five β h).phiV i))
                (linOpPtV ν βs ((PF.five β h).phiU i) ((PF.five β h).phiV i))
            else 0) β₀ ∧
          ∀ h₀ : βmin ≤ β₀, ∃ hm : colIn (PF.five β₀ h₀) i as ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
            Ds.linOp ⟨colIn (PF.five β₀ h₀) i as, hm⟩ =
              toX2 as (linOpPtU ν βs ((PF.five β₀ h₀).phiU i) ((PF.five β₀ h₀).phiV i))
                (linOpPtV ν βs ((PF.five β₀ h₀).phiU i) ((PF.five β₀ h₀).phiV i)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  have hν0 : 0 < ν := by linarith [hν1]
  obtain ⟨βcl, hcl⟩ := hNamed.columns_classical
  obtain ⟨Cm, nm, βmb, hCm, hmb⟩ := hNamed.mode_bounds
  obtain ⟨βsc, ha_cd, hμ_cd, hP_cd, -, -, -⟩ := scalars_C1 hνI
  obtain ⟨βpr, hf_j, -, hw_j, -⟩ := profile_joint hνI
  obtain ⟨βas, has⟩ := ProfileC1.assemblev3_step8_Linfty_C1 canonColdFamily
  obtain ⟨hE_cd, hR_cd, hER_val⟩ := has ν hνI
  set βstar : ℝ := max (max β₁ βcl) (max (max βmb βsc) (max βpr βas))
  have hge : max βmin G.βs ≤ βstar := hβ₁_ge.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgt1 : 1 < βstar := lt_of_lt_of_le hβ₁_gt1 ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨βstar, hge, hgt1, fun βs hβs hβs_gt i β₀ hβ₀ => ?_⟩
  let as := refA ν βs
  let Ds := PF.coupled βs hβs
  have hβs_as : βas ≤ βs := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hβs_gt.le
  have hβ₀_1 : β₁ < β₀ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hβ₀
  have hβ₀_sc : βsc < β₀ := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hβ₀
  have hβ₀_s : G.βs < β₀ := lt_of_le_of_lt ((le_max_right _ _).trans hge) hβ₀
  have hβ₀_as : βas < β₀ := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hβ₀
  -- Define continuous pointwise expressions agreeing with `linOpPtU/V ν βs` on `Ioi 0`
  let gu : ℝ → ℝ → ℝ := fun β x =>
    if h : βmin ≤ β then
      let S := PF.five β h
      lamFn i β * S.phiU i x + (refA ν β - as) * x * phiU1 S i x +
        (refMu ν βs - refMu ν β) * S.phiU i x -
        (profEvalE ν βs x - profEvalE ν β x) * S.phiU i x -
        (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * S.phiV i x
    else 0
  let gv : ℝ → ℝ → ℝ := fun β x =>
    if h : βmin ≤ β then
      let S := PF.five β h
      lamFn i β * S.phiV i x + (refA ν β - as) * x * phiV1 S i x +
        ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * S.phiU i x +
          (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * S.phiV i x)
    else 0
  have hEq_pos : ∀ β, βstar < β → ∀ h : βmin ≤ β, ∀ x > 0,
      linOpPtU ν βs ((PF.five β h).phiU i) ((PF.five β h).phiV i) x = gu β x ∧
      linOpPtV ν βs ((PF.five β h).phiU i) ((PF.five β h).phiV i) x = gv β x := by
    intro β hβ h x hx
    have hcl_β := hcl β h (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hβ.le) i
    obtain ⟨eU, eV⟩ := phi_linOpPt_eq (PF.five β h) i hcl_β.1 hcl_β.2 hx
    obtain ⟨du1, _⟩ := ClassicalNeumann.deriv_eq hcl_β.1 hx
    obtain ⟨dv1, _⟩ := ClassicalNeumann.deriv_eq hcl_β.2 hx
    have hlam_eq : (PF.five β h).eig i = lamFn i β := hNamed.eig_eq β h i
    rw [hlam_eq] at eU eV
    dsimp only [gu, gv]
    simp only [dite_eq_left h]
    constructor
    · have hsub : linOpPtU ν βs ((PF.five β h).phiU i) ((PF.five β h).phiV i) x -
          linOpPtU ν β ((PF.five β h).phiU i) ((PF.five β h).phiV i) x =
          (refA ν β - as) * x * phiU1 (PF.five β h) i x +
          (refMu ν βs - refMu ν β) * (PF.five β h).phiU i x -
          (profEvalE ν βs x - profEvalE ν β x) * (PF.five β h).phiU i x -
          (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * (PF.five β h).phiV i x := by
        unfold linOpPtU; rw [du1]; dsimp only [as]; ring
      linarith
    · have hsub : linOpPtV ν βs ((PF.five β h).phiU i) ((PF.five β h).phiV i) x -
          linOpPtV ν β ((PF.five β h).phiU i) ((PF.five β h).phiV i) x =
          (refA ν β - as) * x * phiV1 (PF.five β h) i x +
          ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * (PF.five β h).phiU i x +
            (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * (PF.five β h).phiV i x) := by
        unfold linOpPtV; rw [dv1]; dsimp only [as]; ring
      linarith
  have hER_eq : ∀ β ≥ βas, ∀ (x : ℝ) (hx : 0 ≤ x),
      profEvalE ν β x = ProfileC1.refEBcf canonK canonK' ν β ⟨x, hx⟩ ∧
      profEvalE ν β x * Dyn.profF ν β x = ν * ProfileC1.refRBcf canonK canonK' ν β ⟨x, hx⟩ := by
    intro β hβ x hx
    obtain ⟨h1, h2⟩ := hER_val β hβ ⟨x, hx⟩
    rw [h1, h2]
    unfold ProfileC1.refE ProfileC1.refR profEvalE Dyn.profW Dyn.profF
    rw [abs_of_nonneg hx]
    have hν' : ν ≠ 0 := hν0.ne'
    exact ⟨rfl, by field_simp [hν']; rfl⟩
  -- Pick a small ball `ball β₀ δ` inside `Ioi βstar` with uniform bounds
  have hlam_c : ContinuousAt (lamFn i) β₀ := (G.lam_C1 i β₀ hβ₀_s).continuousAt
  have ha_c : ContinuousAt (refA ν) β₀ := ha_cd.continuousOn.continuousAt (Ioi_mem_nhds hβ₀_sc)
  have hμ_c : ContinuousAt (refMu ν) β₀ := hμ_cd.continuousOn.continuousAt (Ioi_mem_nhds hβ₀_sc)
  have hP_c : ContinuousAt (Dyn.refP ν) β₀ := hP_cd.continuousOn.continuousAt (Ioi_mem_nhds hβ₀_sc)
  have hE_c : ContinuousAt (ProfileC1.refEBcf canonK canonK' ν) β₀ :=
    (hE_cd.continuousOn).continuousAt (Ici_mem_nhds hβ₀_as)
  have hR_c : ContinuousAt (ProfileC1.refRBcf canonK canonK' ν) β₀ :=
    (hR_cd.continuousOn).continuousAt (Ici_mem_nhds hβ₀_as)
  have hgt_ev : ∀ᶠ β in 𝓝 β₀, βstar < β := Ioi_mem_nhds hβ₀
  have hball_ev := ((hgt_ev.and ((bdd_nhds_loc hlam_c).and (bdd_nhds_loc ha_c))).and
    (((bdd_nhds_loc hμ_c).and (bdd_nhds_loc hP_c)).and ((bdd_nhds_loc hE_c).and (bdd_nhds_loc hR_c))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hball_ev
  obtain ⟨Ml, hMl_def⟩ : ∃ x : ℝ, x = |lamFn i β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨Ma, hMa_def⟩ : ∃ x : ℝ, x = |refA ν β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨Mμ, hMμ_def⟩ : ∃ x : ℝ, x = |refMu ν β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨MP, hMP_def⟩ : ∃ x : ℝ, x = |Dyn.refP ν β₀| + 1 := ⟨_, rfl⟩
  obtain ⟨ME, hME_def⟩ : ∃ x : ℝ, x = ‖ProfileC1.refEBcf canonK canonK' ν β₀‖ + 1 +
      ‖ProfileC1.refEBcf canonK canonK' ν βs‖ := ⟨_, rfl⟩
  obtain ⟨MR, hMR_def⟩ : ∃ x : ℝ, x = ‖ProfileC1.refRBcf canonK canonK' ν β₀‖ + 1 +
      ‖ProfileC1.refRBcf canonK canonK' ν βs‖ := ⟨_, rfl⟩
  have hMl0 : 0 ≤ Ml := by rw [hMl_def]; positivity
  have hMa0' : 0 ≤ Ma := by rw [hMa_def]; positivity
  have hMμ0' : 0 ≤ Mμ := by rw [hMμ_def]; positivity
  have hMP0 : 0 ≤ MP := by rw [hMP_def]; positivity
  have hME0 : 0 ≤ ME := by rw [hME_def]; positivity
  have hMR0 : 0 ≤ MR := by rw [hMR_def]; positivity
  obtain ⟨Mmode, hMmode_def⟩ : ∃ x : ℝ, x = Cm * Ma ^ nm * (MP ^ 3 + MP) := ⟨_, rfl⟩
  have hMmode0 : 0 ≤ Mmode := by rw [hMmode_def]; positivity
  obtain ⟨Ctot, hCtot_def⟩ : ∃ x : ℝ, x = (Ml + (Ma + |as|) + (|refMu ν βs| + Mμ) + 2 * ME + 2 * MR) *
      2 * Mmode + 1 := ⟨_, rfl⟩
  have hgu_cont : ∀ β ∈ ball β₀ δ, ContinuousOn (gu β) (Ici 0) := fun β hβ => by
    have hgt : βstar < β := (hball β hβ).1.1
    have hm : βmin ≤ β := ((le_max_left _ _).trans hge).trans hgt.le
    have hcl_β := hcl β hm (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hgt.le) i
    have hpr_β : βpr < β := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hgt
    have hpr_s : βpr < βs := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hβs_gt
    have cw_β : ContinuousOn (profEvalE ν β) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn
        (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hpr_β, hx⟩)).congr
        fun _ _ => rfl
    have cw_s : ContinuousOn (profEvalE ν βs) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn
        (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hpr_s, hx⟩)).congr
        fun _ _ => rfl
    have cf_β : ContinuousOn (Dyn.profF ν β) (Ici 0) :=
      (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hpr_β, hx⟩).congr
        fun _ _ => rfl
    have cf_s : ContinuousOn (Dyn.profF ν βs) (Ici 0) :=
      (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hpr_s, hx⟩).congr
        fun _ _ => rfl
    dsimp only [gu]; simp only [dite_eq_left hm]
    exact ((((continuousOn_const.mul hcl_β.1.cont0).add
      ((continuousOn_const.mul continuousOn_id).mul hcl_β.1.cont1)).add
      (continuousOn_const.mul hcl_β.1.cont0)).sub
      ((cw_s.sub cw_β).mul hcl_β.1.cont0)).sub
      (((cw_s.mul cf_s).sub (cw_β.mul cf_β)).mul hcl_β.2.cont0)
  have hgv_cont : ∀ β ∈ ball β₀ δ, ContinuousOn (gv β) (Ici 0) := fun β hβ => by
    have hgt : βstar < β := (hball β hβ).1.1
    have hm : βmin ≤ β := ((le_max_left _ _).trans hge).trans hgt.le
    have hcl_β := hcl β hm (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hgt.le) i
    have hpr_β : βpr < β := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hgt
    have hpr_s : βpr < βs := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hβs_gt
    have cw_β : ContinuousOn (profEvalE ν β) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn
        (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hpr_β, hx⟩)).congr
        fun _ _ => rfl
    have cw_s : ContinuousOn (profEvalE ν βs) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn
        (hw_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hpr_s, hx⟩)).congr
        fun _ _ => rfl
    have cf_β : ContinuousOn (Dyn.profF ν β) (Ici 0) :=
      (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hpr_β, hx⟩).congr
        fun _ _ => rfl
    have cf_s : ContinuousOn (Dyn.profF ν βs) (Ici 0) :=
      (hf_j.1.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hpr_s, hx⟩).congr
        fun _ _ => rfl
    dsimp only [gv]; simp only [dite_eq_left hm]
    exact ((continuousOn_const.mul hcl_β.2.cont0).add
      ((continuousOn_const.mul continuousOn_id).mul hcl_β.2.cont1)).add
      (continuousOn_const.mul (((cw_s.sub cw_β).mul hcl_β.1.cont0).add
        (((cw_s.mul cf_s).sub (cw_β.mul cf_β)).mul hcl_β.2.cont0)))
  have hdom : ∀ β ∈ ball β₀ δ, ∀ x > 0, |gu β x| ≤ Ctot * (1 + x) ^ 2 ∧ |gv β x| ≤ Ctot * (1 + x) ^ 2 := by
    intro β hβ x hx
    have hgt : βstar < β := (hball β hβ).1.1
    have hm : βmin ≤ β := ((le_max_left _ _).trans hge).trans hgt.le
    have hmb_β : βmb ≤ β := le_trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hgt.le
    have has_β : βas ≤ β := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hgt.le
    obtain ⟨hb0, hb1⟩ := hmb β hm hmb_β i x hx.le
    have ha_pos : 0 ≤ refA ν β := (PF.coupled β hm).ha.le
    have hP_pos : 0 ≤ Dyn.refP ν β := (PF.five β hm).hP_pos.le
    have hlam_b : |lamFn i β| ≤ Ml := by rw [hMl_def]; exact (hball β hβ).1.2.1
    have ha_b : |refA ν β| ≤ Ma := by rw [hMa_def]; exact (hball β hβ).1.2.2
    have hμ_b : |refMu ν β| ≤ Mμ := by rw [hMμ_def]; exact (hball β hβ).2.1.1
    have hP_b : |Dyn.refP ν β| ≤ MP := by rw [hMP_def]; exact (hball β hβ).2.1.2
    have ha_le : refA ν β ≤ Ma := (le_abs_self _).trans ha_b
    have hP_le : Dyn.refP ν β ≤ MP := (le_abs_self _).trans hP_b
    have hB0 : Cm * refA ν β ^ nm * Dyn.refP ν β ≤ Mmode := by
      rw [hMmode_def]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos ha_le nm) (by linarith))
        (by linarith [pow_nonneg hMP0 3]) hP_pos (by positivity)
    have hB1 : Cm * refA ν β ^ nm * Dyn.refP ν β ^ 3 ≤ Mmode := by
      rw [hMmode_def]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos ha_le nm) (by linarith))
        (by linarith [pow_le_pow_left₀ hP_pos hP_le 3, hMP0]) (pow_nonneg hP_pos 3) (by positivity)
    have hu_le : |(PF.five β hm).phiU i x| ≤ Mmode * (1 + x) ^ 2 := by
      have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      calc |(PF.five β hm).phiU i x| ≤ Cm * refA ν β ^ nm * Dyn.refP ν β * (1 + x) := by
            linarith [abs_nonneg ((PF.five β hm).phiV i x)]
        _ ≤ Mmode * (1 + x) ^ 2 := mul_le_mul hB0 h1x (by linarith) hMmode0
    have hv_le : |(PF.five β hm).phiV i x| ≤ Mmode * (1 + x) ^ 2 := by
      have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      calc |(PF.five β hm).phiV i x| ≤ Cm * refA ν β ^ nm * Dyn.refP ν β * (1 + x) := by
            linarith [abs_nonneg ((PF.five β hm).phiU i x)]
        _ ≤ Mmode * (1 + x) ^ 2 := mul_le_mul hB0 h1x (by linarith) hMmode0
    have hdu_le : |x * phiU1 (PF.five β hm) i x| ≤ Mmode * (1 + x) ^ 2 := by
      rw [abs_mul, abs_of_pos hx]
      have hx1x : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      calc x * |phiU1 (PF.five β hm) i x|
          ≤ x * (Cm * refA ν β ^ nm * Dyn.refP ν β ^ 3 * (1 + x)) :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (phiV1 (PF.five β hm) i x)]) hx.le
        _ = (Cm * refA ν β ^ nm * Dyn.refP ν β ^ 3) * (x * (1 + x)) := by ring
        _ ≤ Mmode * (1 + x) ^ 2 := mul_le_mul hB1 hx1x (by positivity) hMmode0
    have hdv_le : |x * phiV1 (PF.five β hm) i x| ≤ Mmode * (1 + x) ^ 2 := by
      rw [abs_mul, abs_of_pos hx]
      have hx1x : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      calc x * |phiV1 (PF.five β hm) i x|
          ≤ x * (Cm * refA ν β ^ nm * Dyn.refP ν β ^ 3 * (1 + x)) :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (phiU1 (PF.five β hm) i x)]) hx.le
        _ = (Cm * refA ν β ^ nm * Dyn.refP ν β ^ 3) * (x * (1 + x)) := by ring
        _ ≤ Mmode * (1 + x) ^ 2 := mul_le_mul hB1 hx1x (by positivity) hMmode0
    have hdE_le : |profEvalE ν βs x - profEvalE ν β x| ≤ ME := by
      rw [(hER_eq βs hβs_as x hx.le).1, (hER_eq β has_β x hx.le).1]
      have h1 := (ProfileC1.refEBcf canonK canonK' ν βs).norm_coe_le_norm ⟨x, hx.le⟩
      have h2 := (ProfileC1.refEBcf canonK canonK' ν β).norm_coe_le_norm ⟨x, hx.le⟩
      rw [Real.norm_eq_abs] at h1 h2
      calc _ ≤ |ProfileC1.refEBcf canonK canonK' ν βs ⟨x, hx.le⟩| +
              |ProfileC1.refEBcf canonK canonK' ν β ⟨x, hx.le⟩| := abs_sub _ _
        _ ≤ _ := by rw [hME_def]; linarith only [h1, h2, (hball β hβ).2.2.1]
    have hdF_le : |profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x| ≤ MR := by
      rw [(hER_eq βs hβs_as x hx.le).2, (hER_eq β has_β x hx.le).2, ← mul_sub, abs_mul, abs_of_pos hν0]
      have h1 := (ProfileC1.refRBcf canonK canonK' ν βs).norm_coe_le_norm ⟨x, hx.le⟩
      have h2 := (ProfileC1.refRBcf canonK canonK' ν β).norm_coe_le_norm ⟨x, hx.le⟩
      rw [Real.norm_eq_abs] at h1 h2
      have hsub : |ProfileC1.refRBcf canonK canonK' ν βs ⟨x, hx.le⟩ -
          ProfileC1.refRBcf canonK canonK' ν β ⟨x, hx.le⟩| ≤ MR := by
        calc _ ≤ |ProfileC1.refRBcf canonK canonK' ν βs ⟨x, hx.le⟩| +
                |ProfileC1.refRBcf canonK canonK' ν β ⟨x, hx.le⟩| := abs_sub _ _
          _ ≤ MR := by rw [hMR_def]; linarith only [h1, h2, (hball β hβ).2.2.2]
      exact (mul_le_mul hν2 hsub (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hlam_le : |lamFn i β| ≤ Ml := hlam_b
    have hda_le : |refA ν β - as| ≤ Ma + |as| := (abs_sub _ _).trans (by linarith only [ha_b])
    have hdμ_le : |refMu ν βs - refMu ν β| ≤ |refMu ν βs| + Mμ := (abs_sub _ _).trans (by linarith only [hμ_b])
    have hνi2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have hsq1 : (1 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith only [hx]
    have hMa0 : 0 ≤ Ma + |as| := by linarith only [hMa0', abs_nonneg as]
    have hMμ0 : 0 ≤ |refMu ν βs| + Mμ := by linarith only [hMμ0', abs_nonneg (refMu ν βs)]
    dsimp only [gu, gv]; simp only [dite_eq_left hm]
    constructor
    · have t1 := abs_sub (lamFn i β * (PF.five β hm).phiU i x +
        (refA ν β - as) * x * phiU1 (PF.five β hm) i x +
        (refMu ν βs - refMu ν β) * (PF.five β hm).phiU i x -
        (profEvalE ν βs x - profEvalE ν β x) * (PF.five β hm).phiU i x)
        ((profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * (PF.five β hm).phiV i x)
      have t2 := abs_sub (lamFn i β * (PF.five β hm).phiU i x +
        (refA ν β - as) * x * phiU1 (PF.five β hm) i x +
        (refMu ν βs - refMu ν β) * (PF.five β hm).phiU i x)
        ((profEvalE ν βs x - profEvalE ν β x) * (PF.five β hm).phiU i x)
      have t3 := abs_add_le (lamFn i β * (PF.five β hm).phiU i x +
        (refA ν β - as) * x * phiU1 (PF.five β hm) i x)
        ((refMu ν βs - refMu ν β) * (PF.five β hm).phiU i x)
      have t4 := abs_add_le (lamFn i β * (PF.five β hm).phiU i x)
        ((refA ν β - as) * x * phiU1 (PF.five β hm) i x)
      have m1 : |lamFn i β * (PF.five β hm).phiU i x| ≤ Ml * (Mmode * (1 + x) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hlam_le hu_le (abs_nonneg _) hMl0
      have m2 : |(refA ν β - as) * x * phiU1 (PF.five β hm) i x| ≤ (Ma + |as|) * (Mmode * (1 + x) ^ 2) := by
        rw [mul_assoc, abs_mul]; exact mul_le_mul hda_le hdu_le (abs_nonneg _) hMa0
      have m3 : |(refMu ν βs - refMu ν β) * (PF.five β hm).phiU i x| ≤ (|refMu ν βs| + Mμ) * (Mmode * (1 + x) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hdμ_le hu_le (abs_nonneg _) hMμ0
      have m4 : |(profEvalE ν βs x - profEvalE ν β x) * (PF.five β hm).phiU i x| ≤ ME * (Mmode * (1 + x) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hdE_le hu_le (abs_nonneg _) hME0
      have m5 : |(profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * (PF.five β hm).phiV i x| ≤
          MR * (Mmode * (1 + x) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hdF_le hv_le (abs_nonneg _) hMR0
      have hpos_mm : 0 ≤ Mmode * (1 + x) ^ 2 := by positivity
      have htot_eq : Ctot * (1 + x) ^ 2 =
          (2 * Ml + 2 * (Ma + |as|) + 2 * (|refMu ν βs| + Mμ) + 4 * ME + 4 * MR) * (Mmode * (1 + x) ^ 2) +
          (1 + x) ^ 2 := by rw [hCtot_def]; ring
      have hnn_extra : 0 ≤ (Ml + (Ma + |as|) + (|refMu ν βs| + Mμ) + 3 * ME + 3 * MR) * (Mmode * (1 + x) ^ 2) :=
        mul_nonneg (by linarith only [hMl0, hMa0, hMμ0, hME0, hMR0]) hpos_mm
      linarith only [t1, t2, t3, t4, m1, m2, m3, m4, m5, htot_eq, hnn_extra, hsq1]
    · have t1 := abs_add_le (lamFn i β * (PF.five β hm).phiV i x +
        (refA ν β - as) * x * phiV1 (PF.five β hm) i x)
        (ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * (PF.five β hm).phiU i x +
          (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * (PF.five β hm).phiV i x))
      have t2 := abs_add_le (lamFn i β * (PF.five β hm).phiV i x)
        ((refA ν β - as) * x * phiV1 (PF.five β hm) i x)
      have t3 := abs_add_le ((profEvalE ν βs x - profEvalE ν β x) * (PF.five β hm).phiU i x)
        ((profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * (PF.five β hm).phiV i x)
      have m1 : |lamFn i β * (PF.five β hm).phiV i x| ≤ Ml * (Mmode * (1 + x) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hlam_le hv_le (abs_nonneg _) hMl0
      have m2 : |(refA ν β - as) * x * phiV1 (PF.five β hm) i x| ≤ (Ma + |as|) * (Mmode * (1 + x) ^ 2) := by
        rw [mul_assoc, abs_mul]; exact mul_le_mul hda_le hdv_le (abs_nonneg _) hMa0
      have m4 : |(profEvalE ν βs x - profEvalE ν β x) * (PF.five β hm).phiU i x| ≤ ME * (Mmode * (1 + x) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hdE_le hu_le (abs_nonneg _) hME0
      have m5 : |(profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * (PF.five β hm).phiV i x| ≤
          MR * (Mmode * (1 + x) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hdF_le hv_le (abs_nonneg _) hMR0
      have m6 : |ν⁻¹ * ((profEvalE ν βs x - profEvalE ν β x) * (PF.five β hm).phiU i x +
          (profEvalE ν βs x * Dyn.profF ν βs x - profEvalE ν β x * Dyn.profF ν β x) * (PF.five β hm).phiV i x)| ≤
          2 * ((ME + MR) * (Mmode * (1 + x) ^ 2)) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        exact mul_le_mul hνi2 (by linarith only [t3, m4, m5]) (abs_nonneg _) two_pos.le
      have hpos_mm : 0 ≤ Mmode * (1 + x) ^ 2 := by positivity
      have htot_eq : Ctot * (1 + x) ^ 2 =
          (2 * Ml + 2 * (Ma + |as|) + 2 * (|refMu ν βs| + Mμ) + 4 * ME + 4 * MR) * (Mmode * (1 + x) ^ 2) +
          (1 + x) ^ 2 := by rw [hCtot_def]; ring
      have hnn_extra : 0 ≤ (Ml + (Ma + |as|) + 2 * (|refMu ν βs| + Mμ) + 2 * ME + 2 * MR) * (Mmode * (1 + x) ^ 2) :=
        mul_nonneg (by linarith only [hMl0, hMa0, hMμ0, hME0, hMR0]) hpos_mm
      linarith only [t1, t2, m1, m2, m6, htot_eq, hnn_extra, hsq1]
  -- Pointwise continuity in `β` at `β₀` for fixed `x > 0`
  have hpt_cont : ∀ x > 0, ContinuousAt (fun β => gu β x) β₀ ∧ ContinuousAt (fun β => gv β x) β₀ := by
    intro x hx
    have hpr₀ : βpr < β₀ := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hβ₀
    have hmem0 : (β₀, x) ∈ Ioi β₁ ×ˢ Ici (0 : ℝ) := ⟨hβ₀_1, hx.le⟩
    have hnhds_1 : Ioi β₁ ×ˢ Ici (0 : ℝ) ∈ 𝓝[(Ioi β₁ ×ˢ Ici (0 : ℝ))] (β₀, x) := self_mem_nhdsWithin
    have hmaps : MapsTo (fun β : ℝ => (β, x)) (Ioi β₁) (Ioi β₁ ×ˢ Ici 0) := fun β hβ => ⟨hβ, hx.le⟩
    have hphiU_c : ContinuousAt (fun β => if h : βmin ≤ β then (PF.five β h).phiU i x else 0) β₀ :=
      ((hjoint i).1.comp (continuousOn_id.prodMk continuousOn_const) hmaps).continuousAt (Ioi_mem_nhds hβ₀_1)
    have hphiV_c : ContinuousAt (fun β => if h : βmin ≤ β then (PF.five β h).phiV i x else 0) β₀ :=
      ((hjoint i).2.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps).continuousAt (Ioi_mem_nhds hβ₀_1)
    have hphiU1_c : ContinuousAt (fun β => if h : βmin ≤ β then phiU1 (PF.five β h) i x else 0) β₀ :=
      ((hjoint i).2.2.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps).continuousAt (Ioi_mem_nhds hβ₀_1)
    have hphiV1_c : ContinuousAt (fun β => if h : βmin ≤ β then phiV1 (PF.five β h) i x else 0) β₀ :=
      ((hjoint i).2.2.2.comp (continuousOn_id.prodMk continuousOn_const) hmaps).continuousAt (Ioi_mem_nhds hβ₀_1)
    have hmaps_pr : MapsTo (fun β : ℝ => (β, x)) (Ioi βpr) (Ioi βpr ×ˢ Ici 0) := fun β hβ => ⟨hβ, hx.le⟩
    have hE_pt : ContinuousAt (fun β => profEvalE ν β x) β₀ :=
      (Real.continuous_exp.continuousAt.comp
        ((hw_j.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps_pr).continuousAt (Ioi_mem_nhds hpr₀))).congr
        (Eventually.of_forall fun _ => rfl)
    have hF_pt : ContinuousAt (fun β => Dyn.profF ν β x) β₀ :=
      ((hf_j.1.comp (continuousOn_id.prodMk continuousOn_const) hmaps_pr).continuousAt (Ioi_mem_nhds hpr₀)).congr
        (Eventually.of_forall fun _ => rfl)
    have hev_nhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (mem_ball_self hδ)
    constructor
    · refine (((((hlam_c.mul hphiU_c).add
            (((ha_c.sub (continuousAt_const (y := as))).mul (continuousAt_const (y := x))).mul hphiU1_c)).add
          (((continuousAt_const (y := refMu ν βs)).sub hμ_c).mul hphiU_c)).sub
          (((continuousAt_const (y := profEvalE ν βs x)).sub hE_pt).mul hphiU_c)).sub
          (((continuousAt_const (y := profEvalE ν βs x * Dyn.profF ν βs x)).sub (hE_pt.mul hF_pt)).mul hphiV_c)).congr ?_
      filter_upwards [hev_nhds] with β hβ
      have hm : βmin ≤ β := ((le_max_left _ _).trans hge).trans (hball β hβ).1.1.le
      dsimp only [gu]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, dite_eq_left hm]
    · refine (((hlam_c.mul hphiV_c).add
            (((ha_c.sub (continuousAt_const (y := as))).mul (continuousAt_const (y := x))).mul hphiV1_c)).add
          ((continuousAt_const (y := ν⁻¹)).mul
            ((((continuousAt_const (y := profEvalE ν βs x)).sub hE_pt).mul hphiU_c).add
              (((continuousAt_const (y := profEvalE ν βs x * Dyn.profF ν βs x)).sub (hE_pt.mul hF_pt)).mul hphiV_c)))).congr ?_
      filter_upwards [hev_nhds] with β hβ
      have hm : βmin ≤ β := ((le_max_left _ _).trans hge).trans (hball β hβ).1.1.le
      dsimp only [gv]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, dite_eq_left hm]
  constructor
  · have hcu : ContinuousAt (fun β => R10.toLpOU as (fun x => (gu β x : ℂ))) β₀ :=
      (continuousWithinAt_toLpOU_of_dominated Ds.ha (mem_ball_self hδ) hgu_cont
        (fun β hβ x hx => (hdom β hβ x hx).1) (fun x hx => (hpt_cont x hx).1.continuousWithinAt)).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
    have hcv : ContinuousAt (fun β => R10.toLpOU as (fun x => (gv β x : ℂ))) β₀ :=
      (continuousWithinAt_toLpOU_of_dominated Ds.ha (mem_ball_self hδ) hgv_cont
        (fun β hβ x hx => (hdom β hβ x hx).2) (fun x hx => (hpt_cont x hx).2.continuousWithinAt)).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
    refine (hcu.prodMk hcv).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with β hβ
    have hgt : βstar < β := (hball β hβ).1.1
    have hm : βmin ≤ β := ((le_max_left _ _).trans hge).trans hgt.le
    rw [dite_eq_left hm]
    have hmem_u : MemLp (fun x => (gu β x : ℂ)) 2 (ouMeasure as) :=
      memLp_complex (memLp_of_poly_growth Ds.ha (aestronglyMeasurable_ouMeasure_of_continuousOn (hgu_cont β hβ))
        fun x hx => (hdom β hβ x hx).1)
    have hmem_v : MemLp (fun x => (gv β x : ℂ)) 2 (ouMeasure as) :=
      memLp_complex (memLp_of_poly_growth Ds.ha (aestronglyMeasurable_ouMeasure_of_continuousOn (hgv_cont β hβ))
        fun x hx => (hdom β hβ x hx).2)
    have hcl_β := hcl β hm (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hgt.le) i
    obtain ⟨mU, mV, _, _⟩ := Exact.linOp_classical Ds hcl_β.1 hcl_β.2
    unfold toX2
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [R10.toLpOU_eq_of_memLp hmem_u, R10.toLpOU_eq_of_memLp mU]
      exact MemLp.toLp_congr hmem_u mU ((ae_pos_ouMeasure as).mono fun x hx =>
        congrArg Complex.ofReal (hEq_pos β hgt hm x hx).1.symm)
    · dsimp only
      rw [R10.toLpOU_eq_of_memLp hmem_v, R10.toLpOU_eq_of_memLp mV]
      exact MemLp.toLp_congr hmem_v mV ((ae_pos_ouMeasure as).mono fun x hx =>
        congrArg Complex.ofReal (hEq_pos β hgt hm x hx).2.symm)
  · intro h₀
    have hcl₀ := hcl β₀ h₀ (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hβ₀.le) i
    obtain ⟨_, _, hm, hL⟩ := Exact.linOp_classical Ds hcl₀.1 hcl₀.2
    exact ⟨hm, hL⟩

/-- **Continuity of `β ↦ Ds.linOp ⟨colIn (Φ.PF.five β hβ) i as, _⟩`** at every `β₀ > βstar`,
for any fixed base parameter `βs > βstar` (`as = refA ν βs`) and ANY mode `i : ModeIdx`. -/
theorem linOp_phi_continuousAt {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ βstar : ℝ, max Φ.β₁ Φ.modes.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ (βs : ℝ) (hβs : Φ.β₁ ≤ βs), βstar < βs →
        let as := refA ν βs
        let Ds := Φ.PF.coupled βs hβs
        ∀ (i : ModeIdx) (β₀ : ℝ), βstar < β₀ →
          ContinuousAt (fun β =>
            if h : Φ.β₁ ≤ β then
              toX2 as (linOpPtU ν βs ((Φ.PF.five β h).phiU i) ((Φ.PF.five β h).phiV i))
                (linOpPtV ν βs ((Φ.PF.five β h).phiU i) ((Φ.PF.five β h).phiV i))
            else 0) β₀ ∧
          ∀ h₀ : Φ.β₁ ≤ β₀, ∃ hm : colIn (Φ.PF.five β₀ h₀) i as ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
            Ds.linOp ⟨colIn (Φ.PF.five β₀ h₀) i as, hm⟩ =
              toX2 as (linOpPtU ν βs ((Φ.PF.five β₀ h₀).phiU i) ((Φ.PF.five β₀ h₀).phiV i))
                (linOpPtV ν βs ((Φ.PF.five β₀ h₀).phiU i) ((Φ.PF.five β₀ h₀).phiV i)) := by
  obtain ⟨β₁, hβ₁_ge, hβ₁_gt1, hjoint⟩ := phi_and_deriv_joint_continuousOn Φ
  exact linOp_phi_continuousAt_gen Φ.hν1 Φ.hν2.le Φ.PF Φ.lam Φ.isNamed Φ.modes β₁ hβ₁_ge hβ₁_gt1 hjoint

end ModeCont

/-! ### Section 4: `psiDotFn_eq_psiDot`, `modeQ_continuousOn_Icc`, and `modeQ_C1_of_chartCtx` -/

section ModeQ

/-- **Identification of `psiDotFn` with `G.psiDot`** on any pair `(u, v)` belonging to every
Gaussian space `H2Space b` (`b > 0`). -/
private lemma psiDotFn_eq_psiDot_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (G : SmoothModes PF lamFn) (hg : ∀ i β, G.g i β = 1)
    {β₀ : ℝ} (h₀ : βmin ≤ β₀) (hb : G.βs < β₀) (i : ModeIdx) {u v : ℝ → ℝ}
    (hmem : ∀ b : ℝ, 0 < b → MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) :
    HasDerivAt (fun β => if h : βmin ≤ β then (PF.five β h).psiFn i u v else 0)
      ((deriv (G.Ψ i β₀ h₀) β₀ (toX2 (refA ν β₀) u v)).re) β₀ ∧
    psiDotFn PF β₀ i u v = (G.psiDot i h₀ (toX2 (refA ν β₀) u v)).re := by
  have ha₀ := (PF.coupled β₀ h₀).ha
  obtain ⟨m1, m2⟩ := hmem (refA ν β₀) ha₀
  have hΨd : HasDerivAt (fun β => G.Ψ i β₀ h₀ β (toX2 (refA ν β₀) u v))
      (deriv (G.Ψ i β₀ h₀) β₀ (toX2 (refA ν β₀) u v)) β₀ :=
    hasDerivAt_clm_apply (G.hasDerivAt_Ψ i h₀ hb) (hasDerivAt_const β₀ _) |>.congr_deriv
      (by simp)
  have hev : (fun β => G.Ψ i β₀ h₀ β (toX2 (refA ν β₀) u v)) =ᶠ[𝓝 β₀]
      fun β => ((if h : βmin ≤ β then (PF.five β h).psiFn i u v else 0 : ℝ) : ℂ) := by
    filter_upwards [G.Ψ_rep i β₀ h₀ hb, Ioi_mem_nhds hb] with β hrep hβ
    have hm : βmin ≤ β := G.hβs.trans hβ.le
    obtain ⟨m3, m4⟩ := hmem (refA ν β) (PF.coupled β hm).ha
    rw [hrep hm _ (toX2 (refA ν β) u v) (sameFn_toX2 m1 m2 m3 m4),
      hg i β, Complex.ofReal_one, inv_one, one_mul, dite_eq_left hm, psi_toX2_real]
    rfl
  have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ (hΨd.congr_of_eventuallyEq hev.symm)
  have hd : HasDerivAt (fun β => if h : βmin ≤ β then (PF.five β h).psiFn i u v else 0)
      ((deriv (G.Ψ i β₀ h₀) β₀ (toX2 (refA ν β₀) u v)).re) β₀ := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hd_re
  refine ⟨hd, ?_⟩
  unfold psiDotFn refDot SmoothModes.psiDot
  rw [hd.deriv]
  show β₀ * _ = (((β₀ : ℝ) : ℂ) * deriv (G.Ψ i β₀ h₀) β₀ (toX2 (refA ν β₀) u v)).re
  rw [Complex.re_ofReal_mul]

lemma psiDotFn_eq_psiDot {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {β₀ : ℝ} (h₀ : Φ.β₁ ≤ β₀) (hb : Φ.modes.βs < β₀) (i : ModeIdx) {u v : ℝ → ℝ}
    (hmem : ∀ b : ℝ, 0 < b → MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) :
    HasDerivAt (fun β => if h : Φ.β₁ ≤ β then (Φ.PF.five β h).psiFn i u v else 0)
      ((deriv (Φ.modes.Ψ i β₀ h₀) β₀ (toX2 (refA ν β₀) u v)).re) β₀ ∧
    psiDotFn Φ.PF β₀ i u v = (Φ.modes.psiDot i h₀ (toX2 (refA ν β₀) u v)).re :=
  psiDotFn_eq_psiDot_gen Φ.PF Φ.lam Φ.modes Φ.modes_g h₀ hb i hmem

/-- Bridge from `Dyn.ChartCtx` (`DynStmtR1`) to `DynCold.ChartCtx` (`DynColdDepth`). -/
lemma chartCtx_to_cold {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s₀ s₁ : ℝ} (hctx : Dyn.ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ where
  sol := hctx.sol
  even_F := hctx.even_F
  even_T := hctx.even_T
  nonneg_T := hctx.nonneg_T
  τ_mem := hctx.τ_mem
  cont_β := hctx.cont_β
  cont_K := hctx.cont_K
  cont_h := hctx.cont_h
  cont_τ := hctx.cont_τ
  dβ := fun s hs => (hctx.deriv_β s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dK := fun s hs => (hctx.deriv_K s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dτ := fun s hs => (hctx.deriv_τ s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  dh := fun _ hs => ((hctx.contDiff_h.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero)

/-- Helper: `augUu, augUv` lie in every `ouMeasure b` (`b > 0`) on ALL of `Icc s₀ s₁` under bare
`ChartCtx`, and `t ↦ toX2 b (augUu) (augUv)` is `ContinuousOn` on `Icc s₀ s₁`. -/
theorem aug_continuousOn_Icc {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, β₁ < y.β t) →
      ∀ b : ℝ, 0 < b →
        (∀ t ∈ Icc s₀ s₁,
          MemLp (fun x => (((y.state t).augUu ν ρ χ F x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => (((y.state t).augUv ν ρ χ T x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
        ContinuousOn (fun t => toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
          (Icc s₀ s₁) := by
  obtain ⟨β₁, hβ₁, h1⟩ := cutV_continuousOn_Icc hν hρ
  obtain ⟨β₂, -, h2⟩ := chart_scalars_of_chartCtx hν hρ
  obtain ⟨CF, β₃, -, -, -, -, h3⟩ := scaling_column_C1 hν
  obtain ⟨β₄, h4⟩ := refFa_memLp hν
  refine ⟨max (max β₁ β₂) (max β₃ β₄), lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx Hβ b hb
  have H1 : ∀ t ∈ Icc s₀ s₁, β₁ < y.β t := fun t ht => ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H2 : ∀ t ∈ Icc s₀ s₁, β₂ < y.β t := fun t ht => ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H3 : ∀ t ∈ Icc s₀ s₁, β₃ < y.β t := fun t ht => ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H4 : ∀ t ∈ Icc s₀ s₁, β₄ < y.β t := fun t ht => ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  obtain ⟨cVu, cVv, ⟨X₀, M, hX₀, hM, -, hVb⟩, cV_X2⟩ := h1 hχ hctx H1
  obtain ⟨_, _, _, _, _, _, _, _, _, cb, _, _, _⟩ := h2 hctx H2
  have hmemV : ∀ t ∈ Icc s₀ s₁,
      MemLp (fun x => (((y.state t).cutVu ν ρ χ F x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (((y.state t).cutVv ν ρ χ T x : ℝ) : ℂ)) 2 (ouMeasure b) := fun t ht => by
    have c0u : ContinuousOn (fun x => (y.state t).cutVu ν ρ χ F x) (Ici 0) :=
      (cVu.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht, hx⟩).congr fun _ _ => rfl
    have c0v : ContinuousOn (fun x => (y.state t).cutVv ν ρ χ T x) (Ici 0) :=
      (cVv.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht, hx⟩).congr fun _ _ => rfl
    exact ⟨memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn c0u)
        (C := M) (k := 0) fun x hx => by rw [pow_zero, mul_one]; exact (hVb t ht x hx.le).1),
      memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn c0v)
        (C := M) (k := 0) fun x hx => by rw [pow_zero, mul_one]; exact (hVb t ht x hx.le).2)⟩
  have hmemF : ∀ t ∈ Icc s₀ s₁,
      MemLp (fun x => ((refFaU ν (y.β t) x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => ((refFaV ν (y.β t) x : ℝ) : ℂ)) 2 (ouMeasure b) := fun t ht => by
    have h := h4 (y.β t) (H4 t ht) b hb
    exact ⟨h.1, h.2.1⟩
  have heq : ∀ t ∈ Icc s₀ s₁,
      toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) =
        toX2 b ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) +
          (((y.state t).b : ℝ) : ℂ) • refColAt ν (y.β t) b := fun t ht => by
    exact toX2_add_smul ((y.state t).b) (hmemV t ht).1 (hmemV t ht).2 (hmemF t ht).1 (hmemF t ht).2
  refine ⟨fun t ht => ?_, ?_⟩
  · exact ⟨memLp_add_mul _ (hmemV t ht).1 (hmemF t ht).1, memLp_add_mul _ (hmemV t ht).2 (hmemF t ht).2⟩
  · have cF : ContinuousOn (fun t => refColAt ν (y.β t) b) (Icc s₀ s₁) := fun t ht =>
      ((h3 b hb (y.β t) (H3 t ht)).1.continuousAt).comp_continuousWithinAt (hctx.cont_β t ht)
    exact ((cV_X2 b hb).add ((Complex.continuous_ofReal.comp_continuousOn cb).smul cF)).congr
      fun t ht => heq t ht

set_option maxHeartbeats 1600000 in
/-- **Under bare `ChartCtx`**, for fixed `(R, χ)` (`0 < R`, `IsPhysCutoff R χ`) and every mode `i : ModeIdx`:
1. On `Ioo s₀ s₁`, `sourceGU_u'/v'` lie in `L²(ouMeasure b)` for EVERY `b > 0`, and
   `HasDerivAt (fun t => toX2 a_s (augUu t) (augUv t))` equals `Ds.linOp + ε • U + 𝒢_U` at `t = s`.
2. `modeQ` is `ContinuousOn` on ALL of `Icc s₀ s₁` (including `s₀⁺`!).
3. On `Ioo s₀ s₁`, `modeQ` is `C¹` with exact derivative `(λ_i + ε) q_i + ψ_i(𝒢_U) + e ψ̇_i(U)`
   (with `𝒢_U = sourceGU_u'/v'`) whose derivative is `ContinuousOn (Ioo s₀ s₁)`. -/
private theorem modeQ_C1_of_chartCtx_gen {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (PF : ProfileFamily ν wPin βmin) (lamFn : ModeIdx → ℝ → ℝ)
    (G : SmoothModes PF lamFn) (hg : ∀ i β, G.g i β = 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    ∃ βstar : ℝ, max βmin G.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, βstar < y.β t) →
        (∀ t ∈ Ioo s₀ s₁, ∀ b : ℝ, 0 < b →
          MemLp (fun x => ((y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => ((y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
        ∀ i : ModeIdx,
          ContinuousOn (fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0)
            (Icc s₀ s₁) ∧
          (∀ t ∈ Ioo s₀ s₁, ∀ ht : βmin ≤ y.β t,
            HasDerivAt (fun r => if hr : βmin ≤ y.β r then (y.state r).modeQ PF ρ χ F T hr i else 0)
              ((lamFn i (y.β t) + (y.state t).eps ν ρ) * (y.state t).modeQ PF ρ χ F T ht i +
                (PF.five (y.β t) ht).psiFn i
                  (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t) +
                (y.state t).speedE ν ρ *
                  psiDotFn PF (y.β t) i ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) t) ∧
          ContinuousOn (deriv (fun r => if hr : βmin ≤ y.β r then (y.state r).modeQ PF ρ χ F T hr i else 0))
            (Ioo s₀ s₁) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith [hν1]
  obtain ⟨β₁, hβ₁, h1⟩ := aug_continuousOn_Icc hνI hρ
  obtain ⟨β₂, hβ₂, h2⟩ := aug_field_curve_of_chartCtx hνI hρ
  obtain ⟨β₃, h3⟩ := aug_classical
  obtain ⟨β₄, -, h4⟩ := chart_scalars_of_chartCtx hνI hρ
  obtain ⟨β₅, -, h5⟩ := Dyn.VI.cutresv6_identity_proved ν ρ R χ hν1 hν2 hρ hR hχ
  set βstar : ℝ := max (max (max βmin G.βs) (max β₁ β₂)) (max β₃ (max β₄ β₅))
  have hge : max βmin G.βs ≤ βstar := (le_max_left _ _).trans (le_max_left _ _)
  have hgt1 : 1 < βstar := lt_of_lt_of_le hβ₁ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  refine ⟨βstar, hge, hgt1, ?_⟩
  intro F₀ T₀ τmax F T y s₀ s₁ hctx Hβ
  have H1 : ∀ t ∈ Icc s₀ s₁, β₁ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H2 : ∀ t ∈ Icc s₀ s₁, β₂ < y.β t := fun t ht =>
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt (Hβ t ht)
  have H3 : ∀ t ∈ Icc s₀ s₁, β₃ ≤ y.β t := fun t ht =>
    le_trans ((le_max_left _ _).trans (le_max_right _ _)) (Hβ t ht).le
  have H4 : ∀ t ∈ Icc s₀ s₁, β₄ < y.β t := fun t ht =>
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt (Hβ t ht)
  have H5 : ∀ t ∈ Icc s₀ s₁, β₅ ≤ y.β t := fun t ht =>
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (Hβ t ht).le
  have Hm : ∀ t ∈ Icc s₀ s₁, βmin ≤ y.β t := fun t ht => ((le_max_left _ _).trans hge).trans (Hβ t ht).le
  have Hs : ∀ t ∈ Icc s₀ s₁, G.βs < y.β t := fun t ht =>
    lt_of_le_of_lt ((le_max_right _ _).trans hge) (Hβ t ht)
  obtain ⟨cE, -, -, -, -, -, -, -, -, -, -, -, hd_sc⟩ := h4 hctx H4
  have hmemU_all : ∀ t ∈ Icc s₀ s₁, ∀ b : ℝ, 0 < b →
      MemLp (fun x => (((y.state t).augUu ν ρ χ F x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => (((y.state t).augUv ν ρ χ T x : ℝ) : ℂ)) 2 (ouMeasure b) := fun t ht b hb =>
    (h1 hχ hctx H1 b hb).1 t ht
  -- MemLp of `sourceGU_u'/v'` in EVERY `ouMeasure b` (`b > 0`)
  have hmemGU : ∀ t ∈ Ioo s₀ s₁, ∀ b : ℝ, 0 < b →
      MemLp (fun x => ((y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => ((y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t x : ℝ) : ℂ)) 2 (ouMeasure b) := by
    intro t ht b hb
    have ht_cc := Ioo_subset_Icc_self ht
    obtain ⟨-, -, -, mdU, mdV⟩ := h2 hχ hctx H2 t ht b hb
    obtain ⟨mU, mV⟩ := hmemU_all t ht_cc b hb
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h3 ν hνI hχ (chartCtx_to_cold hctx) t ht (H3 t ht_cc)
    have hpt := h5 _ _ _ _ _ _ _ _ hctx H5 t ht
    let Dt := PF.coupled (y.β t) (Hm t ht_cc)
    have hLU : MemLp (fun x => ((linOpPtU ν (y.β t) ((y.state t).augUu ν ρ χ F)
        ((y.state t).augUv ν ρ χ T) x : ℝ) : ℂ)) 2 (ouMeasure b) := by
      have hraw : MemLp (fun x => ((ν * u₂ x - refA ν (y.β t) * x * u₁ x +
          Dt.prof.Vm.f x * (y.state t).augUu ν ρ χ F x +
          Dt.prof.Bm.f x * (y.state t).augUv ν ρ χ T x : ℝ) : ℂ)) 2 (ouMeasure b) := by
        obtain ⟨Cu, ku, hCu⟩ := cu.growth
        have hCu0 : 0 ≤ Cu := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hCu 1 one_pos).1) (by positivity)
        have h1' : MemLp (fun x => ν * u₂ x) 2 (ouMeasure b) :=
          (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn cu.cont2)
            (C := Cu) (k := ku) fun x hx => (hCu x hx).2.2).const_mul ν
        have h2' : MemLp (fun x => refA ν (y.β t) * x * u₁ x) 2 (ouMeasure b) :=
          memLp_of_poly_growth hb
            (aestronglyMeasurable_ouMeasure_of_continuousOn
              ((continuousOn_const.mul continuousOn_id).mul cu.cont1))
            (C := |refA ν (y.β t)| * Cu) (k := ku + 1) fun x hx => by
              rw [abs_mul, abs_mul, abs_of_pos hx, pow_succ']
              have hle : x * |u₁ x| ≤ (1 + x) * (Cu * (1 + x) ^ ku) :=
                mul_le_mul (by linarith) (hCu x hx).2.1 (abs_nonneg _) (by linarith)
              calc |refA ν (y.β t)| * x * |u₁ x|
                  = |refA ν (y.β t)| * (x * |u₁ x|) := by ring
                _ ≤ |refA ν (y.β t)| * ((1 + x) * (Cu * (1 + x) ^ ku)) :=
                    mul_le_mul_of_nonneg_left hle (abs_nonneg _)
                _ = |refA ν (y.β t)| * Cu * ((1 + x) * (1 + x) ^ ku) := by ring
        have h3' := cu.memLpV hb Dt.prof.Vm.meas Dt.prof.Vm.bound
        have h4' := cv.memLpV hb Dt.prof.Bm.meas Dt.prof.Bm.bound
        exact memLp_complex (((h1'.sub h2').add h3').add h4')
      refine hraw.ae_eq ((ae_pos_ouMeasure b).mono fun x hx => ?_)
      obtain ⟨p1, p2, p3⟩ := Exact.prof_eval Dt hx
      obtain ⟨d1, d2⟩ := ClassicalNeumann.deriv_eq cu hx
      congr 1; unfold linOpPtU; rw [d1, d2]
      show ν * u₂ x - refA ν (y.β t) * x * u₁ x + (Dt.prof.μ - Dt.prof.E x) * _ + (-Dt.prof.F x) * _ = _
      rw [p1, p2, p3]; ring
    have hLV : MemLp (fun x => ((linOpPtV ν (y.β t) ((y.state t).augUu ν ρ χ F)
        ((y.state t).augUv ν ρ χ T) x : ℝ) : ℂ)) 2 (ouMeasure b) := by
      have hraw : MemLp (fun x => ((v₂ x - refA ν (y.β t) * x * v₁ x +
          (Dt.prof.Cm hν0).f x * (y.state t).augUu ν ρ χ F x +
          (Dt.prof.Rm hν0).f x * (y.state t).augUv ν ρ χ T x : ℝ) : ℂ)) 2 (ouMeasure b) := by
        obtain ⟨Cv, kv, hCv⟩ := cv.growth
        have hCv0 : 0 ≤ Cv := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hCv 1 one_pos).1) (by positivity)
        have h1' : MemLp v₂ 2 (ouMeasure b) :=
          memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn cv.cont2)
            (C := Cv) (k := kv) fun x hx => (hCv x hx).2.2
        have h2' : MemLp (fun x => refA ν (y.β t) * x * v₁ x) 2 (ouMeasure b) :=
          memLp_of_poly_growth hb
            (aestronglyMeasurable_ouMeasure_of_continuousOn
              ((continuousOn_const.mul continuousOn_id).mul cv.cont1))
            (C := |refA ν (y.β t)| * Cv) (k := kv + 1) fun x hx => by
              rw [abs_mul, abs_mul, abs_of_pos hx, pow_succ']
              have hle : x * |v₁ x| ≤ (1 + x) * (Cv * (1 + x) ^ kv) :=
                mul_le_mul (by linarith) (hCv x hx).2.1 (abs_nonneg _) (by linarith)
              calc |refA ν (y.β t)| * x * |v₁ x|
                  = |refA ν (y.β t)| * (x * |v₁ x|) := by ring
                _ ≤ |refA ν (y.β t)| * ((1 + x) * (Cv * (1 + x) ^ kv)) :=
                    mul_le_mul_of_nonneg_left hle (abs_nonneg _)
                _ = |refA ν (y.β t)| * Cv * ((1 + x) * (1 + x) ^ kv) := by ring
        have h3' := cu.memLpV hb (Dt.prof.Cm hν0).meas (Dt.prof.Cm hν0).bound
        have h4' := cv.memLpV hb (Dt.prof.Rm hν0).meas (Dt.prof.Rm hν0).bound
        exact memLp_complex (((h1'.sub h2').add h3').add h4')
      refine hraw.ae_eq ((ae_pos_ouMeasure b).mono fun x hx => ?_)
      obtain ⟨p1, p2, -⟩ := Exact.prof_eval Dt hx
      obtain ⟨d1, d2⟩ := ClassicalNeumann.deriv_eq cv hx
      congr 1; unfold linOpPtV; rw [d1, d2]
      show v₂ x - refA ν (y.β t) * x * v₁ x + (ν⁻¹ * Dt.prof.E x) * _ + (ν⁻¹ * Dt.prof.F x) * _ = _
      rw [p1, p2]; ring
    have k1 := memLp_add_mul ((y.state t).eps ν ρ) hLU mU
    have k2 := memLp_add_mul ((y.state t).eps ν ρ) hLV mV
    refine ⟨(memLp_add_mul (-1) mdU k1).ae_eq (ae_of_all _ fun x => ?_),
      (memLp_add_mul (-1) mdV k2).ae_eq (ae_of_all _ fun x => ?_)⟩
    · congr 1; rw [(hpt x).1.deriv]; ring
    · congr 1; rw [(hpt x).2.deriv]; ring
  refine ⟨hmemGU, fun i => ?_⟩
  let qf : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht i else 0
  -- Local representation of `qf` near any `t₀ ∈ Icc s₀ s₁` via `G.Ψ`
  have hrep_Icc : ∀ (t₀ : ℝ) (ht₀ : t₀ ∈ Icc s₀ s₁), ∀ᶠ t in 𝓝[Icc s₀ s₁] t₀,
      ((qf t : ℝ) : ℂ) = G.Ψ i (y.β t₀) (Hm t₀ ht₀) (y.β t)
        (toX2 (refA ν (y.β t₀)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) := by
    intro t₀ ht₀
    have h0 := Hm t₀ ht₀
    have ha₀ := (PF.coupled (y.β t₀) h0).ha
    have hΨ := (hctx.cont_β t₀ ht₀).eventually (G.Ψ_rep i (y.β t₀) h0 (Hs t₀ ht₀))
    filter_upwards [self_mem_nhdsWithin, hΨ] with t ht hrep
    have htm := Hm t ht
    obtain ⟨m1, m2⟩ := hmemU_all t ht (refA ν (y.β t₀)) ha₀
    obtain ⟨m3, m4⟩ := hmemU_all t ht (refA ν (y.β t)) (PF.coupled (y.β t) htm).ha
    rw [hrep htm _ _ (sameFn_toX2 m1 m2 m3 m4), hg i (y.β t),
      Complex.ofReal_one, inv_one, one_mul, psi_toX2_real]
    dsimp only [qf]; rw [dite_eq_left htm]; rfl
  -- (1) Continuity of `qf` on ALL of `Icc s₀ s₁`
  have hq_cont_Icc : ContinuousOn qf (Icc s₀ s₁) := by
    intro t₀ ht₀
    have h0 := Hm t₀ ht₀
    have ha₀ := (PF.coupled (y.β t₀) h0).ha
    have cΨ : ContinuousWithinAt (fun t => G.Ψ i (y.β t₀) h0 (y.β t)) (Icc s₀ s₁) t₀ :=
      (G.Ψ_C1 i (y.β t₀) h0 (Hs t₀ ht₀)).continuousAt.comp_continuousWithinAt (hctx.cont_β t₀ ht₀)
    have cU : ContinuousWithinAt
        (fun t => toX2 (refA ν (y.β t₀)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
        (Icc s₀ s₁) t₀ := (h1 hχ hctx H1 (refA ν (y.β t₀)) ha₀).2 t₀ ht₀
    have cApp : ContinuousWithinAt (fun t => (G.Ψ i (y.β t₀) h0 (y.β t)
        (toX2 (refA ν (y.β t₀)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))).re)
        (Icc s₀ s₁) t₀ :=
      Complex.continuous_re.continuousAt.comp_continuousWithinAt (cΨ.clm_apply cU)
    refine cApp.congr_of_eventuallyEq ((hrep_Icc t₀ ht₀).mono fun t ht => ?_) ?_
    · have := congrArg Complex.re ht; simpa only [Complex.ofReal_re] using this
    · have := congrArg Complex.re ((hrep_Icc t₀ ht₀).self_of_nhdsWithin ht₀)
      simpa only [Complex.ofReal_re] using this
  -- (2) Derivative formula on `Ioo s₀ s₁`
  have hq_deriv : ∀ t ∈ Ioo s₀ s₁, ∀ ht : βmin ≤ y.β t,
      HasDerivAt qf
        ((lamFn i (y.β t) + (y.state t).eps ν ρ) * (y.state t).modeQ PF ρ χ F T ht i +
          (PF.five (y.β t) ht).psiFn i
            (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t) +
          (y.state t).speedE ν ρ *
            psiDotFn PF (y.β t) i ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) t := by
    intro t ht htm
    have ht_cc := Ioo_subset_Icc_self ht
    have hts := Hs t ht_cc
    set Dt := PF.coupled (y.β t) htm
    have hat := Dt.ha
    obtain ⟨dU_raw, -, -, mdU, mdV⟩ := h2 hχ hctx H2 t ht (refA ν (y.β t)) hat
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h3 ν hνI hχ (chartCtx_to_cold hctx) t ht (H3 t ht_cc)
    obtain ⟨mLU, mLV, hmU, hLU_eq⟩ := Exact.linOp_classical Dt cu cv
    obtain ⟨mU, mV⟩ := hmemU_all t ht_cc (refA ν (y.β t)) hat
    obtain ⟨mGU, mGV⟩ := hmemGU t ht (refA ν (y.β t)) hat
    have hpt := h5 _ _ _ _ _ _ _ _ hctx H5 t ht
    -- Identify `∂_t U = Dt.linOp U + ε • U + 𝒢_U`
    have dU : HasDerivAt (fun r => toX2 (refA ν (y.β t)) ((y.state r).augUu ν ρ χ F)
        ((y.state r).augUv ν ρ χ T))
        (Dt.linOp ⟨_, hmU⟩ + (((y.state t).eps ν ρ : ℝ) : ℂ) •
          toX2 (refA ν (y.β t)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) +
          toX2 (refA ν (y.β t)) (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t)) t := by
      refine dU_raw.congr_deriv ?_
      rw [hLU_eq, ← toX2_add_smul ((y.state t).eps ν ρ) mLU mLV mU mV]
      have k1 := memLp_add_mul ((y.state t).eps ν ρ) mLU mU
      have k2 := memLp_add_mul ((y.state t).eps ν ρ) mLV mV
      have key := toX2_add_smul 1 k1 k2 mGU mGV
      rw [Complex.ofReal_one, one_smul] at key
      rw [← key]
      congr 1
      · funext x; rw [(hpt x).1.deriv]; ring
      · funext x; rw [(hpt x).2.deriv]; ring
    have dβ : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := (hd_sc t ht).2.2.2.2.2
    have dΨ : HasDerivAt (fun r => G.Ψ i (y.β t) htm (y.β r))
        ((y.β t * (y.state t).speedE ν ρ) • deriv (G.Ψ i (y.β t) htm) (y.β t)) t :=
      HasDerivAt.scomp t (G.hasDerivAt_Ψ i htm hts) dβ
    have hev : (fun r => ((qf r : ℝ) : ℂ)) =ᶠ[𝓝 t]
        fun r => G.Ψ i (y.β t) htm (y.β r)
          (toX2 (refA ν (y.β t)) ((y.state r).augUu ν ρ χ F) ((y.state r).augUv ν ρ χ T)) := by
      have h1' := nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)
      rw [← h1']
      exact hrep_Icc t ht_cc
    have d1 := (hasDerivAt_clm_apply dΨ dU).congr_of_eventuallyEq hev
    have hdom : (⟨_, hmU⟩ : (ouDomain hat).prod (ouDomain hat)) =
        dom0ToDom hat (dom0OfDom hat ⟨_, hmU⟩) := (dom0ToDom_dom0OfDom hat _).symm
    have e2 : G.psi i htm (Dt.linOp ⟨_, hmU⟩) = (lamFn i (y.β t) : ℂ) *
        G.psi i htm (toX2 (refA ν (y.β t)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) := by
      rw [hdom, G.psi_op i htm hts]; rfl
    have hpsi_eq : ∀ V, G.psi i htm V = (PF.five (y.β t) htm).psi i V := fun V => by
      rw [G.psi_eq i htm hts V, hg i (y.β t), Complex.ofReal_one, inv_one, one_mul]
    have e1 : ∀ V, ((y.β t * (y.state t).speedE ν ρ) • deriv (G.Ψ i (y.β t) htm) (y.β t)) V =
        (((y.state t).speedE ν ρ : ℝ) : ℂ) * G.psiDot i htm V := fun V => by
      unfold SmoothModes.psiDot
      show (y.β t * (y.state t).speedE ν ρ) • (deriv (G.Ψ i (y.β t) htm) (y.β t) V) =
        (((y.state t).speedE ν ρ : ℝ) : ℂ) * (((y.β t : ℝ) : ℂ) * deriv (G.Ψ i (y.β t) htm) (y.β t) V)
      rw [Complex.real_smul]; push_cast; ring
    have hpsiDot := (psiDotFn_eq_psiDot_gen PF lamFn G hg htm hts i (hmemU_all t ht_cc)).2
    have d3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d1
    refine d3.congr_deriv ?_
    show (((y.β t * (y.state t).speedE ν ρ) • deriv (G.Ψ i (y.β t) htm) (y.β t)) _ +
        G.psi i htm (_ + _ + _)).re = _
    rw [e1, map_add, map_add, e2, map_smul, smul_eq_mul, hpsi_eq, hpsi_eq]
    rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← hpsiDot]
    show (y.state t).speedE ν ρ * _ + (lamFn i (y.β t) * (y.state t).modeQ PF ρ χ F T htm i +
      (y.state t).eps ν ρ * (y.state t).modeQ PF ρ χ F T htm i +
      (PF.five (y.β t) htm).psiFn i _ _) = _
    ring
  -- (3) Continuity of `deriv qf` on `Ioo s₀ s₁`
  have hq_deriv_cont : ContinuousOn (deriv qf) (Ioo s₀ s₁) := by
    intro t₀ ht₀
    have ht₀_cc := Ioo_subset_Icc_self ht₀
    have h0 := Hm t₀ ht₀_cc
    have ha₀ := (PF.coupled (y.β t₀) h0).ha
    have hΨ_ev := eventually_of_contDiffAt_one (G.Ψ_C1 i (y.β t₀) h0 (Hs t₀ ht₀_cc))
    have hβ_c : ContinuousAt y.β t₀ := (hctx.cont_β t₀ ht₀_cc).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    have hIoo_ev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo s₀ s₁ := isOpen_Ioo.mem_nhds ht₀
    have hnhds : ∀ᶠ t in 𝓝 t₀,
        t ∈ Ioo s₀ s₁ ∧
        (HasDerivAt (G.Ψ i (y.β t₀) h0) (deriv (G.Ψ i (y.β t₀) h0) (y.β t)) (y.β t) ∧
          ContinuousAt (deriv (G.Ψ i (y.β t₀) h0)) (y.β t)) ∧
        ((qf t : ℝ) : ℂ) = G.Ψ i (y.β t₀) h0 (y.β t)
          (toX2 (refA ν (y.β t₀)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) := by
      have hrep_nhds : ∀ᶠ t in 𝓝 t₀, ((qf t : ℝ) : ℂ) = G.Ψ i (y.β t₀) h0 (y.β t)
          (toX2 (refA ν (y.β t₀)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) := by
        rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht₀.1 ht₀.2)]; exact hrep_Icc t₀ ht₀_cc
      exact hIoo_ev.and ((hβ_c.eventually hΨ_ev).and hrep_nhds)
    have hder_eq : deriv qf =ᶠ[𝓝 t₀] fun t =>
        (((y.β t * (y.state t).speedE ν ρ) • deriv (G.Ψ i (y.β t₀) h0) (y.β t))
          (toX2 (refA ν (y.β t₀)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) +
        G.Ψ i (y.β t₀) h0 (y.β t)
          (toX2 (refA ν (y.β t₀)) (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
            (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t))).re := by
      obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with t ht
      have hBt := hB t ht
      have dβ : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := (hd_sc t hBt.1).2.2.2.2.2
      have dΨ : HasDerivAt (fun r => G.Ψ i (y.β t₀) h0 (y.β r))
          ((y.β t * (y.state t).speedE ν ρ) • deriv (G.Ψ i (y.β t₀) h0) (y.β t)) t :=
        HasDerivAt.scomp t hBt.2.1.1 dβ
      have dU := (h2 hχ hctx H2 t hBt.1 (refA ν (y.β t₀)) ha₀).1
      have hev_t : (fun r => ((qf r : ℝ) : ℂ)) =ᶠ[𝓝 t]
          fun r => G.Ψ i (y.β t₀) h0 (y.β r)
            (toX2 (refA ν (y.β t₀)) ((y.state r).augUu ν ρ χ F) ((y.state r).augUv ν ρ χ T)) := by
        filter_upwards [isOpen_ball.mem_nhds ht] with r hr
        exact (hB r hr).2.2
      have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_clm_apply dΨ dU).congr_of_eventuallyEq hev_t)
      have hd_qf := hd_re.congr_of_eventuallyEq (f₁ := qf) (Eventually.of_forall fun _ => by
        simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re])
      exact hd_qf.deriv
    have c1 : ContinuousAt (fun t => (y.β t * (y.state t).speedE ν ρ) •
        deriv (G.Ψ i (y.β t₀) h0) (y.β t)) t₀ :=
      (hβ_c.mul ((cE t₀ ht₀_cc).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2))).smul
        (hΨ_ev.self_of_nhds.2.comp hβ_c)
    have c2 : ContinuousAt (fun t => toX2 (refA ν (y.β t₀)) ((y.state t).augUu ν ρ χ F)
        ((y.state t).augUv ν ρ χ T)) t₀ :=
      ((h1 hχ hctx H1 (refA ν (y.β t₀)) ha₀).2 t₀ ht₀_cc).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    have c3 : ContinuousAt (fun t => G.Ψ i (y.β t₀) h0 (y.β t)) t₀ :=
      (G.Ψ_C1 i (y.β t₀) h0 (Hs t₀ ht₀_cc)).continuousAt.comp hβ_c
    have c4 : ContinuousAt (fun t => toX2 (refA ν (y.β t₀))
        (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
        (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t)) t₀ :=
      (h2 hχ hctx H2 t₀ ht₀ (refA ν (y.β t₀)) ha₀).2.1
    have cTot : ContinuousAt (fun t =>
        (((y.β t * (y.state t).speedE ν ρ) • deriv (G.Ψ i (y.β t₀) h0) (y.β t))
          (toX2 (refA ν (y.β t₀)) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) +
        G.Ψ i (y.β t₀) h0 (y.β t)
          (toX2 (refA ν (y.β t₀)) (fun x => deriv (fun r => (y.state r).augUu ν ρ χ F x) t)
            (fun x => deriv (fun r => (y.state r).augUv ν ρ χ T x) t))).re) t₀ :=
      Complex.continuous_re.continuousAt.comp ((c1.clm_apply c2).add (c3.clm_apply c4))
    exact (cTot.congr (hder_eq.mono fun t ht => ht.symm)).continuousWithinAt
  exact ⟨hq_cont_Icc, hq_deriv, hq_deriv_cont⟩

theorem modeQ_C1_of_chartCtx {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ)
    {R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hχ : IsPhysCutoff R χ) :
    ∃ βstar : ℝ, max Φ.β₁ Φ.modes.βs ≤ βstar ∧ 1 < βstar ∧
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → (∀ t ∈ Icc s₀ s₁, βstar < y.β t) →
        (∀ t ∈ Ioo s₀ s₁, ∀ b : ℝ, 0 < b →
          MemLp (fun x => ((y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => ((y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t x : ℝ) : ℂ)) 2 (ouMeasure b)) ∧
        ∀ i : ModeIdx,
          ContinuousOn (fun t => if ht : Φ.β₁ ≤ y.β t then (y.state t).modeQ Φ.PF ρ χ F T ht i else 0)
            (Icc s₀ s₁) ∧
          (∀ t ∈ Ioo s₀ s₁, ∀ ht : Φ.β₁ ≤ y.β t,
            HasDerivAt (fun r => if hr : Φ.β₁ ≤ y.β r then (y.state r).modeQ Φ.PF ρ χ F T hr i else 0)
              ((Φ.lam i (y.β t) + (y.state t).eps ν ρ) * (y.state t).modeQ Φ.PF ρ χ F T ht i +
                (Φ.PF.five (y.β t) ht).psiFn i
                  (y.sourceGU_u' ν ρ χ F T (Icc s₀ s₁) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ s₁) t) +
                (y.state t).speedE ν ρ *
                  psiDotFn Φ.PF (y.β t) i ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)) t) ∧
          ContinuousOn (deriv (fun r => if hr : Φ.β₁ ≤ y.β r then (y.state r).modeQ Φ.PF ρ χ F T hr i else 0))
            (Ioo s₀ s₁) :=
  modeQ_C1_of_chartCtx_gen Φ.hν1 Φ.hν2 Φ.PF Φ.lam Φ.modes Φ.modes_g hρ hR hχ

end ModeQ

end ThermoBlowup.Dyn.Final.D
