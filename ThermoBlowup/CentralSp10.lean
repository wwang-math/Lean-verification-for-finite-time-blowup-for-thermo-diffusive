/-
Copyright (c) 2026. All rights reserved.

# Full Hot Envelopes and Spatial First Derivatives of Differentiated Central Columns:
Theorem `centralenvv4:hot` (`paper.txt` lines 17845–18018)

Establishes the complete statement of Theorem `centralenvv4:hot` (`centralenvv4:hotfuel`,
`centralenvv4:hottemp`, including `x → ∞`) for BOTH differentiated central columns
`W_i = (U_i, V_i)` (`i ∈ {s, amp}`) solving the exact differentiated eigen-equation
`(λ_i - 𝓛) W_i = F_i = (𝓛̇ - λ̇_i) φ_i` (`centralenvv4:equation`) on the constructed family
(`hF : ColdFamily K K'`):

For every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, strip width `K_strip ≥ 0`,
hot decay exponent `H > 0`, eigenvalue-derivative polynomial bound `(C_ld, k_ld)`, and column
polynomial bound `(C_W, k_W)`, a fixed hot cut `x_h = x(K_H log P)` (`K_strip ≤ K_H`) can be
chosen so that for all sufficiently large `β`, every real solution
`W_i ∈ (ouDomain ha).prod (ouDomain ha)` of `(λ_i - 𝓛) W_i = F_i` with `‖W_i‖_{X²} ≤ C_W (a + 1)^{k_W}`
and strip values `≤ C_W (a + 1)^{k_W}` on `I_{K_H}` satisfies, for ALL `x ≥ x_h` (including `x → ∞`):
* `|U_i(x)| + |D U_i(x)| ≤ N_H(a) P^{-H} (1 + x)^{5/4}` (`centralenvv4:hotfuel`),
* `|U_i'(x)| ≤ N_H(a) P^{-H} (1 + x)^{1/4}`,
* `|V_i(x)| ≤ N_H(a) (1 + x)` and `|D V_i(x)| ≤ (N_H(a) / P) (1 + x)` (`centralenvv4:hottemp`),
* `|V_i'(x)| ≤ N_H(a) / P`.
-/
import ThermoBlowup.CentralSp9
import ThermoBlowup.HighInverse
import ThermoBlowup.OuterModes

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.CentralSp

section HotForcedEngine

/-! ### Section 1: Classical forced coupled ODE, `Mult` operator norm on `Ioi 0`, preliminary compact bound -/

/-- Operator norm bound for a multiplier `m : Mult` from its pointwise bound on `Ioi 0`. -/
lemma norm_mult_op_le_of_Ioi {a M : ℝ} (_ha : 0 < a) (hM : 0 ≤ M) (m : Mult)
    (hbd : ∀ x > 0, |m.f x| ≤ M) (u : Lp ℂ 2 (ouMeasure a)) :
    ‖m.op u‖ ≤ M * ‖u‖ := by
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  have hsq : ‖m.op u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [norm_sq_eq_integral, mul_pow, norm_sq_eq_integral, ← integral_const_mul]
    have i1 : Integrable (fun x => ‖(m.op u : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (m.op u)).aestronglyMeasurable).mp (Lp.memLp _)
    have i2 : Integrable (fun x => M ^ 2 * ‖(u : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp _)).const_mul _
    refine integral_mono_ae i1 i2 ?_
    filter_upwards [m.op_ae (μ := ouMeasure a) u, hpos] with x h1 hx
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hM (norm_nonneg _)) hsq

/-- Under `DirectHyp`, `0 ≤ F x ≤ P^3` on `[0, ∞)` (assuming `P ≥ 100`). -/
lemma directHyp_F_le_P3 {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (hP1 : 100 ≤ P) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ F x ∧ F x ≤ P ^ 3 := by
  have hP0 : 0 < P := by linarith only [hP1]
  have hF_eq : F x = E x * f x := H.hF x hx
  have hE0 := (H.hE x hx).1
  have hf0 := (H.henv x hx).1
  refine ⟨by rw [hF_eq]; exact mul_nonneg hE0 hf0.le, ?_⟩
  rw [hF_eq]
  rcases le_or_gt x 2 with hx2 | hx2
  · have hE2 : E x ≤ P ^ 2 / 2 := by
      have h1 := (H.hE x hx).2
      nlinarith only [h1, H.hν2, sq_nonneg P]
    have hf14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
      have h1 : (1 + x) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith only [hx]) (by linarith only [hx2]) (by norm_num)
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        have h4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
        rw [← h4, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith only [h1, h16]
    have hf_le : f x ≤ 2 * P := by
      have h1 := (H.henv x hx).2
      have h2 : f 0 * (1 + x) ^ (1 / 4 : ℝ) ≤ P * 2 :=
        mul_le_mul H.hf0 hf14 (Real.rpow_nonneg (by linarith only [hx]) _) hP0.le
      linarith only [h1, h2]
    calc E x * f x ≤ (P ^ 2 / 2) * (2 * P) := mul_le_mul hE2 hf_le hf0.le (by positivity)
      _ = P ^ 3 := by ring
  · have h3 := H.hH3iv x hx2.le
    have he1 : Real.exp (-(P / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hP0])
    have hdiv : Real.exp (-(P / 50)) / (1 + x) ≤ 1 := by
      rw [div_le_one (by linarith only [hx2])]; linarith only [he1, hx2]
    have h1P3 : (1 : ℝ) ≤ P ^ 3 := one_le_pow₀ (by linarith only [hP1])
    linarith only [h3, hdiv, h1P3]

set_option maxHeartbeats 800000 in
/-- Real classical forced coupled ODE on `(0, ∞)` for a real solution `W ∈ (ouDomain ha)²` of
`(lam : ℂ) • W - coupledOp ... W = F` with continuous real forcing `(Fu, Fv)` on `[0, ∞)`. -/
lemma real_coupled_forced_ode {a ν lam : ℝ} (Pr : CoupledProfile) (ha : 0 < a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (W : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (F : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    (Fu Fv : ℝ → ℝ)
    (hFuc : ContinuousOn Fu (Ici 0)) (hFvc : ContinuousOn Fv (Ici 0))
    (hF1_ae : (F.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fu x : ℂ))
    (hF2_ae : (F.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fv x : ℂ))
    (heq : (lam : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
      coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) W = F) :
    let u : ℝ → ℝ := fun x => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let u' : ℝ → ℝ := fun x => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let v' : ℝ → ℝ := fun x => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    (∀ x > 0, HasDerivAt u (u' x) x ∧
      HasDerivAt u' ((a * x * u' x + (Pr.E x + lam - Pr.μ) * u x + Pr.F x * v x - Fu x) / ν) x) ∧
    (∀ x > 0, HasDerivAt v (v' x) x ∧
      HasDerivAt v' (a * x * v' x + (lam - ν⁻¹ * Pr.F x) * v x - ν⁻¹ * Pr.E x * u x - Fv x) x) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp W.2).1⟩
  let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp W.2).2⟩
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha W1 (congrArg Prod.fst hstar)
  obtain ⟨h2_0, h2_d⟩ := ouRep_re_of_star ha W2 (congrArg Prod.snd hstar)
  have hf1 := mem_formDomain_of_ouDomain ha W1
  have hf2 := mem_formDomain_of_ouDomain ha W2
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hPEc
  have hBc : Continuous Pr.Bm.f := hPFc.neg
  have hCc : Continuous (Pr.Cm hν0).f := continuous_const.mul hPEc
  have hRc : Continuous (Pr.Rm hν0).f := continuous_const.mul hPFc
  -- Component identities from `(lam : ℂ) • W - coupledOp W = F`
  have hT : commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1 =
      (lam : ℂ) • (W1 : Lp ℂ 2 (ouMeasure a)) - Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a)) - F.1 := by
    have h1 := congrArg Prod.fst heq
    simp only [Prod.fst_sub, Prod.smul_fst, coupledOp, blockOp, Prod.fst_add, couplingOp_apply] at h1
    change (lam : ℂ) • (W1 : Lp ℂ 2 (ouMeasure a)) -
      (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1 +
        Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a))) = F.1 at h1
    rw [← h1]; abel
  have hG : ouGen ha W2 =
      (lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a)) - (Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)) -
        (Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)) - F.2 := by
    have h2 := congrArg Prod.snd heq
    simp only [Prod.snd_sub, Prod.smul_snd, coupledOp, blockOp, Prod.snd_add, couplingOp_apply] at h2
    change (lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a)) -
      (ouGen ha W2 + ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)) +
        (Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)))) = F.2 at h2
    rw [← h2]; abel
  have hae1 : (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun t => (lam : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t -
        (Pr.Bm.f t : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t - (Fu t : ℂ) := by
    rw [hT]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (W1 : Lp ℂ 2 (ouMeasure a)) - Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a))) F.1,
      Lp.coeFn_sub ((lam : ℂ) • (W1 : Lp ℂ 2 (ouMeasure a))) (Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_smul (lam : ℂ) (W1 : Lp ℂ 2 (ouMeasure a)),
      Pr.Bm.op_ae (W2 : Lp ℂ 2 (ouMeasure a)),
      (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1, hF1_ae] with t c1 c2 c3 c4 c5 c6 c7
    rw [c1, Pi.sub_apply, c2, Pi.sub_apply, c3, Pi.smul_apply, c4, smul_eq_mul, c5, c6, c7]
  have hfc1 : ContinuousOn (fun t => (lam : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t -
      (Pr.Bm.f t : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t - (Fu t : ℂ)) (Ici 0) :=
    ((continuousOn_const.mul (ouRep_spec ha hf1).1).sub
      ((Complex.continuous_ofReal.comp hBc).continuousOn.mul (ouRep_spec ha hf2).1)).sub
      (Complex.continuous_ofReal.comp_continuousOn hFuc)
  have hae2 : (ouGen ha W2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun t => (lam : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t -
        ((Pr.Cm hν0).f t : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t -
        ((Pr.Rm hν0).f t : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t - (Fv t : ℂ) := by
    rw [hG]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a)) -
        (Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)) - (Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a))) F.2,
      Lp.coeFn_sub ((lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a)) -
        (Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a))) ((Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_sub ((lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a))) ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_smul (lam : ℂ) (W2 : Lp ℂ 2 (ouMeasure a)),
      (Pr.Cm hν0).op_ae (W1 : Lp ℂ 2 (ouMeasure a)),
      (Pr.Rm hν0).op_ae (W2 : Lp ℂ 2 (ouMeasure a)),
      (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1, hF2_ae] with t c1 c2 c3 c4 c5 c6 c7 c8 c9
    rw [c1, Pi.sub_apply, c2, Pi.sub_apply, c3, Pi.sub_apply, c4, Pi.smul_apply, c5, c6, smul_eq_mul,
      c7, c8, c9]
  have hfc2 : ContinuousOn (fun t => (lam : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t -
      ((Pr.Cm hν0).f t : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t -
      ((Pr.Rm hν0).f t : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t - (Fv t : ℂ)) (Ici 0) :=
    (((continuousOn_const.mul (ouRep_spec ha hf2).1).sub
      ((Complex.continuous_ofReal.comp hCc).continuousOn.mul (ouRep_spec ha hf1).1)).sub
      ((Complex.continuous_ofReal.comp hRc).continuousOn.mul (ouRep_spec ha hf2).1)).sub
      (Complex.continuous_ofReal.comp_continuousOn hFvc)
  refine ⟨fun x hx => ⟨(h1_d x hx).1, ?_⟩, fun x hx => ⟨(h2_d x hx).1, ?_⟩⟩
  · have hcf := commonOp_classical_ae ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound hVc W1 hfc1 hae1 hx
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcf
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply]
    have hV : Pr.Vm.f x = Pr.μ - Pr.E x := rfl
    have hB : Pr.Bm.f x = -Pr.F x := rfl
    rw [(h1_d x hx).2.1, (h1_0 x hx.le).1, (h2_0 x hx.le).1, hV, hB]
    have hprod : ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * (((ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) +
        ((lam : ℂ) * (((ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) -
          ((-Pr.F x : ℝ) : ℂ) * (((ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) - (Fu x : ℂ)) -
        ((Pr.μ - Pr.E x : ℝ) : ℂ) * (((ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ))) =
        ((((a * x * (ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re +
          (Pr.E x + lam - Pr.μ) * (ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re +
          Pr.F x * (ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re - Fu x) / ν : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hprod, Complex.ofReal_re]
    simp only [Complex.ofReal_re]
  · have hct := ouGen_classical ha W2 hfc2 hae2 hx
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hct
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply]
    have hC : (Pr.Cm hν0).f x = ν⁻¹ * Pr.E x := rfl
    have hR : (Pr.Rm hν0).f x = ν⁻¹ * Pr.F x := rfl
    rw [(h2_d x hx).2.1, (h1_0 x hx.le).1, (h2_0 x hx.le).1, hC, hR]
    have hprod : (((a * x : ℝ) : ℂ) * (((ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) +
        ((lam : ℂ) * (((ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) -
          ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * (((ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) -
          ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * (((ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) - (Fv x : ℂ))) =
        (((a * x * (ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re +
          (lam - ν⁻¹ * Pr.F x) * (ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re -
          ν⁻¹ * Pr.E x * (ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re - Fv x : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hprod, Complex.ofReal_re]
    simp only [Complex.ofReal_re]

set_option maxHeartbeats 800000 in
/-- **Preliminary compact bound (`paper.txt` lines 17860–17872)**: from `(lam - 𝓛) W = F`,
`‖W‖ ≤ M_W`, `‖F‖ ≤ M_F0 * Ps`, and `DirectHyp`, proves `sup_{[0, 3]} |W| ≤ M_pre * Ps^6`
without any pointwise tail assumption. -/
lemma prelim_compact_bound_at {a ν μ Ps Cq lam M_W M_F0 : ℝ} {E Ff f f' : ℝ → ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E Ff f f')
    (hPE : Pr.E = E) (hPF : ∀ x ≥ 0, Pr.F x = Ff x) (hPμ : Pr.μ = μ)
    (hPs100 : 100 ≤ Ps) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam : |lam| ≤ 1)
    (hMW0 : 0 ≤ M_W) (hMF0 : 0 ≤ M_F0)
    (W : (ouDomain ha).prod (ouDomain ha))
    (F : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    (hW_norm : ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_W)
    (hF_norm : ‖F‖ ≤ M_F0 * Ps)
    (heq : (lam : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) W = F) :
    let M_pre : ℝ := 4 * 120 ^ 5 * (M_W + 1) * (M_W + M_F0 + a + 2)
    ∀ x ∈ Icc (0 : ℝ) 3,
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_pre * Ps ^ 6 ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_pre * Ps ^ 6 := by
  intro M_pre
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hPs_le3 : Ps ≤ Ps ^ 3 := by
    have : (1 : ℝ) ≤ Ps ^ 2 := one_le_pow₀ hPs1
    nlinarith only [hPs0, this]
  have hPs2_le3 : Ps ^ 2 ≤ Ps ^ 3 := by nlinarith only [hPs1, sq_nonneg Ps]
  have h1_le3 : (1 : ℝ) ≤ Ps ^ 3 := one_le_pow₀ hPs1
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp W.2).1⟩
  let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp W.2).2⟩
  have hW1_le : ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ≤ M_W := (norm_fst_le _).trans hW_norm
  have hW2_le : ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ≤ M_W := (norm_snd_le _).trans hW_norm
  have hF1_le : ‖F.1‖ ≤ M_F0 * Ps := (norm_fst_le _).trans hF_norm
  have hF2_le : ‖F.2‖ ≤ M_F0 * Ps := (norm_snd_le _).trans hF_norm
  -- Pointwise bounds on `Pr.E`, `Pr.F` on `Ioi 0`
  have hE_bd : ∀ x > 0, |Pr.E x| ≤ Ps ^ 2 / 2 := fun x hx => by
    rw [hPE, abs_of_nonneg (hDir.hE x hx.le).1]
    nlinarith only [(hDir.hE x hx.le).2, hν2, sq_nonneg Ps]
  have hF_bd : ∀ x > 0, |Pr.F x| ≤ Ps ^ 3 := fun x hx => by
    rw [hPF x hx.le]
    have h := directHyp_F_le_P3 hDir hPs100 hx.le
    rw [abs_of_nonneg h.1]; exact h.2
  have hBm_op : ‖Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a))‖ ≤ Ps ^ 3 * M_W := by
    have h1 := norm_mult_op_le_of_Ioi (M := Ps ^ 3) ha (by positivity) Pr.Bm
      (fun x hx => by change |-Pr.F x| ≤ Ps ^ 3; rw [abs_neg]; exact hF_bd x hx) (W2 : Lp ℂ 2 (ouMeasure a))
    exact h1.trans (mul_le_mul_of_nonneg_left hW2_le (by positivity))
  have hCm_op : ‖(Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a))‖ ≤ Ps ^ 2 * M_W := by
    have h1 := norm_mult_op_le_of_Ioi (M := Ps ^ 2) ha (by positivity) (Pr.Cm hν0)
      (fun x hx => by
        change |ν⁻¹ * Pr.E x| ≤ Ps ^ 2
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        have hE := hE_bd x hx
        calc ν⁻¹ * |Pr.E x| ≤ 2 * (Ps ^ 2 / 2) := mul_le_mul hνi_le2 hE (abs_nonneg _) (by norm_num)
          _ = Ps ^ 2 := by ring) (W1 : Lp ℂ 2 (ouMeasure a))
    exact h1.trans (mul_le_mul_of_nonneg_left hW1_le (by positivity))
  have hRm_op : ‖(Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a))‖ ≤ 2 * Ps ^ 3 * M_W := by
    have h1 := norm_mult_op_le_of_Ioi (M := 2 * Ps ^ 3) ha (by positivity) (Pr.Rm hν0)
      (fun x hx => by
        change |ν⁻¹ * Pr.F x| ≤ 2 * Ps ^ 3
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        exact mul_le_mul hνi_le2 (hF_bd x hx) (abs_nonneg _) (by norm_num)) (W2 : Lp ℂ 2 (ouMeasure a))
    exact h1.trans (mul_le_mul_of_nonneg_left hW2_le (by positivity))
  -- Energy bound on `W2` from `inner_neg_ouGen_self`
  have hD2 : formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) ≤ (M_W * M_F0 + 4 * M_W ^ 2) * Ps ^ 3 := by
    have h2 := congrArg Prod.snd heq
    simp only [Prod.snd_sub, Prod.smul_snd, coupledOp, blockOp, Prod.snd_add, couplingOp_apply] at h2
    have hneg : -(ouGen ha W2) =
        F.2 - (lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a)) +
          (Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)) + (Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)) := by
      change (lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a)) -
        (ouGen ha W2 + ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)) +
          (Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)))) = F.2 at h2
      rw [← h2]; abel
    have hin : ((formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) : ℝ) : ℂ) =
        inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F.2 -
          (lam : ℂ) * inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (W2 : Lp ℂ 2 (ouMeasure a)) +
          inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a))) +
          inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a))) := by
      rw [← inner_neg_ouGen_self ha W2, hneg, inner_add_right, inner_add_right, inner_sub_right,
        inner_smul_right]
    have hre := congrArg Complex.re hin
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re, Complex.sub_re] at hre
    have t1 : (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F.2).re ≤ M_W * M_F0 * Ps := by
      calc (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F.2).re
          ≤ ‖inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F.2‖ := Complex.re_le_norm _
        _ ≤ ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ * ‖F.2‖ := norm_inner_le_norm _ _
        _ ≤ M_W * (M_F0 * Ps) := mul_le_mul hW2_le hF2_le (norm_nonneg _) hMW0
        _ = M_W * M_F0 * Ps := by ring
    have t2 : -(((lam : ℂ) * inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (W2 : Lp ℂ 2 (ouMeasure a))).re) ≤ M_W ^ 2 := by
      rw [inner_self_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h1 : -(lam * ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2) ≤ |lam| * ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
        nlinarith only [neg_le_abs lam, sq_nonneg ‖(W2 : Lp ℂ 2 (ouMeasure a))‖]
      have h2 : |lam| * ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ 1 * M_W ^ 2 :=
        mul_le_mul hlam (pow_le_pow_left₀ (norm_nonneg _) hW2_le 2) (sq_nonneg _) zero_le_one
      linarith only [h1, h2]
    have t3 : (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)))).re ≤
        Ps ^ 2 * M_W ^ 2 := by
      calc (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)))).re
          ≤ ‖inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)))‖ := Complex.re_le_norm _
        _ ≤ ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ * ‖(Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a))‖ := norm_inner_le_norm _ _
        _ ≤ M_W * (Ps ^ 2 * M_W) := mul_le_mul hW2_le hCm_op (norm_nonneg _) hMW0
        _ = Ps ^ 2 * M_W ^ 2 := by ring
    have t4 : (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)))).re ≤
        2 * Ps ^ 3 * M_W ^ 2 := by
      calc (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)))).re
          ≤ ‖inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)))‖ := Complex.re_le_norm _
        _ ≤ ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ * ‖(Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a))‖ := norm_inner_le_norm _ _
        _ ≤ M_W * (2 * Ps ^ 3 * M_W) := mul_le_mul hW2_le hRm_op (norm_nonneg _) hMW0
        _ = 2 * Ps ^ 3 * M_W ^ 2 := by ring
    have hP1 := mul_le_mul_of_nonneg_left hPs_le3 (mul_nonneg hMW0 hMF0)
    have hP2 := mul_le_mul_of_nonneg_left h1_le3 (sq_nonneg M_W)
    have hP3 := mul_le_mul_of_nonneg_left hPs2_le3 (sq_nonneg M_W)
    linarith only [hre, t1, t2, t3, t4, hP1, hP2, hP3]
  -- Energy bound on `W1` from `HermiteIdent.commonOp_realform_integral`
  have hD1 : formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) ≤ (2 * M_W * M_F0 + (a + 6) * M_W ^ 2) * Ps ^ 3 := by
    have h1 := congrArg Prod.fst heq
    simp only [Prod.fst_sub, Prod.smul_fst, coupledOp, blockOp, Prod.fst_add, couplingOp_apply] at h1
    have hneg : -(commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1) =
        F.1 - (lam : ℂ) • (W1 : Lp ℂ 2 (ouMeasure a)) + Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a)) := by
      change (lam : ℂ) • (W1 : Lp ℂ 2 (ouMeasure a)) -
        (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1 +
          Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a))) = F.1 at h1
      rw [← h1]; abel
    have hrf := commonOp_realform_integral ha hν1 hν2.le Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ W1
    have hpos_m : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
      (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
    have hE_nonneg : 0 ≤ ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpos_m] with x hx
      have hsub : Pr.μ - Pr.Vm.f x = Pr.E x := by change Pr.μ - (Pr.μ - Pr.E x) = Pr.E x; ring
      rw [hsub, hPE]
      exact mul_nonneg (hDir.hE x hx.le).1 (sq_nonneg _)
    have hx_nonneg : 0 ≤ (1 - ν) * a ^ 2 / 2 *
        ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) :=
      mul_nonneg (by nlinarith only [hν2, sq_nonneg a]) (integral_nonneg fun _ => sq_nonneg _)
    have hW1_int : ∫ x, ‖ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) =
        ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 :=
      (norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha W1)).symm
    have hD1_eq : ∫ x, ‖ouRepD ha W1 x‖ ^ 2 ∂(ouMeasure a) =
        formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) := (ouRepD_L2 ha W1).2
    rw [hW1_int, hD1_eq] at hrf
    have hrhs_le : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a))
        (-(commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1))).re ≤
        M_W * M_F0 * Ps + M_W ^ 2 + Ps ^ 3 * M_W ^ 2 := by
      rw [hneg, inner_add_right, inner_sub_right, inner_smul_right, Complex.add_re, Complex.sub_re]
      have s1 : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F.1).re ≤ M_W * M_F0 * Ps := by
        calc (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F.1).re
            ≤ ‖inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F.1‖ := Complex.re_le_norm _
          _ ≤ ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ * ‖F.1‖ := norm_inner_le_norm _ _
          _ ≤ M_W * (M_F0 * Ps) := mul_le_mul hW1_le hF1_le (norm_nonneg _) hMW0
          _ = M_W * M_F0 * Ps := by ring
      have s2 : -(((lam : ℂ) * inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (W1 : Lp ℂ 2 (ouMeasure a))).re) ≤ M_W ^ 2 := by
        rw [inner_self_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        have h1 : -(lam * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2) ≤ |lam| * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
          nlinarith only [neg_le_abs lam, sq_nonneg ‖(W1 : Lp ℂ 2 (ouMeasure a))‖]
        have h2 : |lam| * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ 1 * M_W ^ 2 :=
          mul_le_mul hlam (pow_le_pow_left₀ (norm_nonneg _) hW1_le 2) (sq_nonneg _) zero_le_one
        linarith only [h1, h2]
      have s3 : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a)))).re ≤
          Ps ^ 3 * M_W ^ 2 := by
        calc (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a)))).re
            ≤ ‖inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a)))‖ := Complex.re_le_norm _
          _ ≤ ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ * ‖Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a))‖ := norm_inner_le_norm _ _
          _ ≤ M_W * (Ps ^ 3 * M_W) := mul_le_mul hW1_le hBm_op (norm_nonneg _) hMW0
          _ = Ps ^ 3 * M_W ^ 2 := by ring
      linarith only [s1, s2, s3]
    have hcoeff : ((1 - ν) * a / 2 + Pr.μ) * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ (a / 2 + 1) * M_W ^ 2 := by
      have hc1 : (1 - ν) * a / 2 + Pr.μ ≤ a / 2 + 1 := by rw [hPμ]; nlinarith only [hν1, ha, hμ1]
      have hc0 : 0 ≤ (1 - ν) * a / 2 + Pr.μ := by rw [hPμ]; nlinarith only [hν2, ha, hμ0]
      exact mul_le_mul hc1 (pow_le_pow_left₀ (norm_nonneg _) hW1_le 2) (sq_nonneg _) (by linarith only [ha])
    have hD1_nonneg : 0 ≤ formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) := formNormSq_nonneg' ha _
    have hνD : (1 / 2 : ℝ) * formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) ≤
        ν * formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) :=
      mul_le_mul_of_nonneg_right hν1 hD1_nonneg
    have hP1 := mul_le_mul_of_nonneg_left hPs_le3 (mul_nonneg hMW0 hMF0)
    have hP2 := mul_le_mul_of_nonneg_left h1_le3 (mul_nonneg (by linarith only [ha] : 0 ≤ a / 2 + 2) (sq_nonneg M_W))
    linarith only [hrf, hE_nonneg, hx_nonneg, hrhs_le, hcoeff, hνD, hP1, hP2]
  -- Apply `HighInverse.conjRep_pow_four_le` on `[0, 3]` to both components
  have hexp94 : Real.exp (9 * a / 4) ≤ 120 ^ 5 * Ps ^ 5 := exp_nine_quarter_le ha.le hDir.hm1.1
  have hcomp : ∀ (y : ouDomain ha), ‖(y : Lp ℂ 2 (ouMeasure a))‖ ≤ M_W →
      formNormSq ha (y : Lp ℂ 2 (ouMeasure a)) ≤ (2 * M_W * M_F0 + (a + 6) * M_W ^ 2) * Ps ^ 3 →
      ∀ x ∈ Icc (0 : ℝ) 3, ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ ≤ M_pre * Ps ^ 6 := by
    intro y hy hyD x hx
    have h4 := conjRep_pow_four_le ha y hx.1
    have hA : formNormSq ha (y : Lp ℂ 2 (ouMeasure a)) + a / 2 * ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤
        (2 * M_W * M_F0 + (2 * a + 6) * M_W ^ 2) * Ps ^ 3 := by
      have ha2 : a / 2 * ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ a * M_W ^ 2 * Ps ^ 3 := by
        have h1 : a / 2 * ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ a * M_W ^ 2 :=
          mul_le_mul (by linarith only [ha]) (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _) ha.le
        exact h1.trans (le_mul_of_one_le_right (by positivity) h1_le3)
      linarith only [hyD, ha2]
    have hS : ‖conjRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ ^ 4 ≤
        (4 * (M_W + 1) * (M_W + M_F0 + a + 2) * Ps) ^ 4 := by
      have h1 : 4 * ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ 4 * M_W ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by norm_num)
      have hA0 : 0 ≤ formNormSq ha (y : Lp ℂ 2 (ouMeasure a)) + a / 2 * ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 :=
        add_nonneg (formNormSq_nonneg' ha _) (by positivity)
      have h2 : ‖conjRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ ^ 4 ≤
          4 * M_W ^ 2 * ((2 * M_W * M_F0 + (2 * a + 6) * M_W ^ 2) * Ps ^ 3) :=
        h4.trans (mul_le_mul h1 hA hA0 (by positivity))
      have h3 : 4 * M_W ^ 2 * (2 * M_W * M_F0 + (2 * a + 6) * M_W ^ 2) ≤
          (4 * (M_W + 1) * (M_W + M_F0 + a + 2)) ^ 4 := by
        have hM1 : M_W ≤ M_W + 1 := by linarith only
        have hM4 : M_W ^ 4 ≤ (M_W + 1) ^ 4 := pow_le_pow_left₀ hMW0 hM1 4
        have hM3 : M_W ^ 3 ≤ (M_W + 1) ^ 4 :=
          (pow_le_pow_left₀ hMW0 hM1 3).trans (pow_le_pow_right₀ (by linarith only [hMW0]) (by norm_num))
        have hS1 : 1 ≤ M_W + M_F0 + a + 2 := by linarith only [hMW0, hMF0, ha]
        have hS4_F : M_F0 ≤ (M_W + M_F0 + a + 2) ^ 4 :=
          (show M_F0 ≤ M_W + M_F0 + a + 2 by linarith only [hMW0, ha]).trans
            (le_self_pow₀ hS1 (by norm_num))
        have hS4_a : 2 * a + 6 ≤ 3 * (M_W + M_F0 + a + 2) ^ 4 := by
          have : 2 * a + 6 ≤ 3 * (M_W + M_F0 + a + 2) := by linarith only [hMW0, hMF0, ha]
          exact this.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hS1 (by norm_num)) (by norm_num))
        have hterm1 : 8 * M_W ^ 3 * M_F0 ≤ 8 * (M_W + 1) ^ 4 * (M_W + M_F0 + a + 2) ^ 4 := by
          have := mul_le_mul hM3 hS4_F hMF0 (by positivity)
          linarith only [this]
        have hterm2 : 4 * (2 * a + 6) * M_W ^ 4 ≤ 12 * (M_W + 1) ^ 4 * (M_W + M_F0 + a + 2) ^ 4 := by
          have := mul_le_mul hS4_a hM4 (by positivity) (by positivity)
          linarith only [this]
        have he1 : 4 * M_W ^ 2 * (2 * M_W * M_F0 + (2 * a + 6) * M_W ^ 2) =
            8 * M_W ^ 3 * M_F0 + 4 * (2 * a + 6) * M_W ^ 4 := by ring
        have he2 : (4 * (M_W + 1) * (M_W + M_F0 + a + 2)) ^ 4 =
            256 * (M_W + 1) ^ 4 * (M_W + M_F0 + a + 2) ^ 4 := by ring
        have hpos : 0 ≤ (M_W + 1) ^ 4 * (M_W + M_F0 + a + 2) ^ 4 := by positivity
        linarith only [hterm1, hterm2, he1, he2, hpos]
      have hPs34 : Ps ^ 3 ≤ Ps ^ 4 := pow_le_pow_right₀ hPs1 (by norm_num)
      calc ‖conjRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ ^ 4
          ≤ (4 * M_W ^ 2 * (2 * M_W * M_F0 + (2 * a + 6) * M_W ^ 2)) * Ps ^ 3 := by linarith only [h2]
        _ ≤ (4 * (M_W + 1) * (M_W + M_F0 + a + 2)) ^ 4 * Ps ^ 4 :=
            mul_le_mul h3 hPs34 (by positivity) (by positivity)
        _ = (4 * (M_W + 1) * (M_W + M_F0 + a + 2) * Ps) ^ 4 := by ring
    have hconj : ‖conjRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ ≤
        4 * (M_W + 1) * (M_W + M_F0 + a + 2) * Ps :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hS
    have hconj_eq : ‖conjRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ =
        Real.exp (-(a * x ^ 2 / 4)) * ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ := by
      unfold conjRep
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      congr 2; ring
    rw [hconj_eq] at hconj
    have hxsq : x ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2]
    have hexp_x : Real.exp (a * x ^ 2 / 4) ≤ 120 ^ 5 * Ps ^ 5 :=
      (Real.exp_le_exp.mpr (by nlinarith only [ha, hxsq])).trans hexp94
    have hmul := mul_le_mul_of_nonneg_left hconj (Real.exp_pos (a * x ^ 2 / 4)).le
    have hcan : Real.exp (a * x ^ 2 / 4) * Real.exp (-(a * x ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, hcan, one_mul] at hmul
    calc ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖
        ≤ Real.exp (a * x ^ 2 / 4) * (4 * (M_W + 1) * (M_W + M_F0 + a + 2) * Ps) := hmul
      _ ≤ (120 ^ 5 * Ps ^ 5) * (4 * (M_W + 1) * (M_W + M_F0 + a + 2) * Ps) :=
          mul_le_mul_of_nonneg_right hexp_x (by positivity)
      _ = M_pre * Ps ^ 6 := by simp only [M_pre]; ring
  have hD2' : formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) ≤ (2 * M_W * M_F0 + (a + 6) * M_W ^ 2) * Ps ^ 3 :=
    hD2.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hMW0, hMF0, ha, sq_nonneg M_W]) (by positivity))
  exact fun x hx => ⟨hcomp W1 hW1_le hD1 x hx, hcomp W2 hW2_le hD2' x hx⟩

/-! ### Section 2: Finite-interval forced Kato barrier on `[s, 3]` (`centralenvv4:cutdata`) -/

set_option maxHeartbeats 800000 in
/-- **Step 2 (`centralenvv4:cutdata`)**: on `[s, 3]` (`s = xof P innerC0 (K_s * log P)`),
applying `ODEComparison.interval_comparison` to the forced fuel equation
`-ν u'' + a x u' + (E + lam - μ) u = Fu - E f v` with barrier
`Ω(x) = M_b (e^{-γ P (x - s)} + e^{-γ P (3 - x)}) + M_c P^{-H₁ - 2}` gives at `x_h = xof P c₀ (K_h log P)`:
`|u(x_h)| ≤ (2 * 10^6 * M_pre + 10^5 * M_Fu) * P^{-H₂}` and `f(x_h) ≤ P^{-(H₂ + 10)}`. -/
lemma hot_forced_barrier_at {a ν μ P Cq lam M_pre M_Fu K_s K_h H₁ H₂ : ℝ}
    {E F f f' u u' v Fu : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (ha : 0 < a) (hP100 : 100 ≤ P) (hlam : |lam| ≤ 1) (hμ1 : μ ≤ 1)
    (hMpre0 : 0 ≤ M_pre) (hMFu0 : 0 ≤ M_Fu) (hH2_0 : 0 < H₂)
    (hH1_ge : H₂ + 2 ≤ H₁)
    (hKs20 : 20 ≤ K_s)
    (hKh_s : K_s + 200 * (H₂ + 7) ≤ K_h)
    (hKh_50 : 50 * (H₂ + 11) ≤ K_h)
    (hP_drift : 10000 * a ≤ P)
    (hP_s1 : 1 ≤ xof P innerC0 (K_s * Real.log P))
    (hP_xh32 : xof P innerC0 (K_h * Real.log P) ≤ 3 / 2)
    (hP_exp3 : (H₂ + 7) * Real.log P ≤ P / 200)
    (hu1 : ∀ x > 0, HasDerivAt u (u' x) x)
    (hu2 : ∀ x > 0, HasDerivAt u' ((a * x * u' x + (E x + lam - μ) * u x + F x * v x - Fu x) / ν) x)
    (huv_bd : ∀ x ∈ Icc (0 : ℝ) 3, |u x| ≤ M_pre * P ^ 6 ∧ |v x| ≤ M_pre * P ^ 6)
    (hFu_bd : ∀ x ≥ xof P innerC0 (K_s * Real.log P), |Fu x| ≤ M_Fu * P ^ (-H₁) * (1 + x) ^ (1 / 2 : ℝ)) :
    let x_h := xof P innerC0 (K_h * Real.log P)
    1 ≤ x_h ∧ x_h ≤ 3 / 2 ∧
    |u x_h| ≤ (2 * 10 ^ 6 * M_pre + 10 ^ 5 * M_Fu) * P ^ (-H₂) ∧
    f x_h ≤ P ^ (-(H₂ + 10)) := by
  intro x_h
  have hP0 : 0 < P := by linarith only [hP100]
  have hP1 : 1 ≤ P := by linarith only [hP100]
  have hν0 : 0 < ν := by linarith only [H.hν1]
  have hν2 : ν ≤ 1 := H.hν2.le
  have hlogP1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]; have := Real.exp_one_lt_d9; linarith only [this, hP100]
  let s : ℝ := xof P innerC0 (K_s * Real.log P)
  have hs_le_xh : s ≤ x_h := by
    unfold s x_h xof
    have : K_s * Real.log P ≤ K_h * Real.log P :=
      mul_le_mul_of_nonneg_right (by linarith only [hKh_s, hH2_0]) (by linarith only [hlogP1])
    have := div_le_div_of_nonneg_right (show K_s * Real.log P - innerC0 ≤ K_h * Real.log P - innerC0 by
      linarith only [this]) hP0.le
    linarith only [this]
  have hxh1 : 1 ≤ x_h := hP_s1.trans hs_le_xh
  have hs32 : s ≤ 3 / 2 := hs_le_xh.trans hP_xh32
  have hs3 : s < 3 := by linarith only [hs32]
  -- Pointwise lower bound `E ≥ P^2 / 6400` and upper bound `E f ≤ 40 P^2 e^{-P(x-s)/200}` on `[s, 3]`
  have hE_lo : ∀ x ∈ Icc s 3, P ^ 2 / 6400 ≤ E x := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hP_s1, hx.1]
    rcases le_or_gt x 2 with hx2 | hx2
    · have hη : 20 ≤ innerC0 + P * (x - 1) := by
        have h1 : innerC0 + P * (s - 1) = K_s * Real.log P := by unfold s xof; field_simp [hP0.ne']; ring
        have h2 : K_s * Real.log P ≤ innerC0 + P * (x - 1) := by
          rw [← h1]; nlinarith only [hx.1, hP0]
        nlinarith only [h2, hKs20, hlogP1]
      have h3i := H.hH3i x hη hx2
      have h1mf : 1 - f x ≤ 1 := by linarith only [(H.henv x hx0).1]
      have hE_ge : E x / (ν * P ^ 2) ≥ 1 / 400 := by
        have hE0 := (H.hE x hx0).1
        nlinarith only [h3i, h1mf, div_nonneg hE0 (show 0 ≤ ν * P ^ 2 by positivity)]
      have h1 : ν * P ^ 2 / 400 ≤ E x := by
        have hden : 0 < ν * P ^ 2 := by positivity
        have h2 : 1 / 400 * (ν * P ^ 2) ≤ E x := (le_div_iff₀ hden).mp hE_ge
        linarith only [h2]
      nlinarith only [h1, H.hν1, sq_nonneg P]
    · have h3ii := (H.hH3ii x hx2.le).1
      have h1x : (1 + x) ^ 2 ≤ 16 := by nlinarith only [hx.2, hx2]
      have h1 : P ^ 2 / (400 * 16) ≤ P ^ 2 / (400 * (1 + x) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by linarith only [h1x])
      linarith only [h1, h3ii]
  have hEF_hi : ∀ x ∈ Icc s 3, E x * f x ≤ 40 * P ^ 2 * Real.exp (-(1 / 200 * P * (x - s))) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hP_s1, hx.1]
    rcases le_or_gt x 2 with hx2 | hx2
    · have hE2 : E x ≤ P ^ 2 / 2 := by nlinarith only [(H.hE x hx0).2, H.hν2, sq_nonneg P]
      have hηs : innerC0 + P * (s - 1) = K_s * Real.log P := by unfold s xof; field_simp [hP0.ne']; ring
      have hη_ge : 20 ≤ innerC0 + P * (x - 1) := by
        have : K_s * Real.log P ≤ innerC0 + P * (x - 1) := by rw [← hηs]; nlinarith only [hx.1, hP0]
        nlinarith only [this, hKs20, hlogP1]
      have hf3 := H.hH3iii x hη_ge hx2
      have hexp_le : Real.exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤
          Real.exp (-(1 / 200 * P * (x - s))) := by
        apply Real.exp_le_exp.mpr
        have hdiff : innerC0 + P * (x - 1) = K_s * Real.log P + P * (x - s) := by rw [← hηs]; ring
        rw [hdiff]
        have h1 : 20 ≤ K_s * Real.log P := by nlinarith only [hKs20, hlogP1]
        have h2 : 0 ≤ P * (x - s) := mul_nonneg hP0.le (sub_nonneg.mpr hx.1)
        linarith only [h1, h2]
      have hf_le : f x ≤ 23 * Real.exp (-(1 / 200 * P * (x - s))) :=
        hf3.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
      have hmul := mul_le_mul hE2 hf_le (H.henv x hx0).1.le (by positivity)
      have hpos : 0 ≤ P ^ 2 * Real.exp (-(1 / 200 * P * (x - s))) := by positivity
      linarith only [hmul, hpos]
    · have h3iv := H.hH3iv x hx2.le
      have h1x : (1 : ℝ) ≤ 1 + x := by linarith only [hx0]
      have hdiv : Real.exp (-(P / 50)) / (1 + x) ≤ Real.exp (-(P / 50)) :=
        div_le_self (Real.exp_pos _).le h1x
      have hexp_le : Real.exp (-(P / 50)) ≤ Real.exp (-(1 / 200 * P * (x - s))) := by
        apply Real.exp_le_exp.mpr
        have : x - s ≤ 2 := by linarith only [hx.2, hP_s1]
        nlinarith only [this, hP0]
      have h40 : (1 : ℝ) ≤ 40 * P ^ 2 := by nlinarith only [hP100]
      calc E x * f x ≤ Real.exp (-(P / 50)) := h3iv.trans hdiv
        _ ≤ Real.exp (-(1 / 200 * P * (x - s))) := hexp_le
        _ ≤ 40 * P ^ 2 * Real.exp (-(1 / 200 * P * (x - s))) :=
            le_mul_of_one_le_left (Real.exp_pos _).le h40
  -- Barrier `Ω(x) = M_b (w₁(x) + w₂(x)) + M_c P^{-H₁ - 2}` on `[s, 3]`
  let γ : ℝ := 1 / 200
  let w₁ : ℝ → ℝ := fun x => Real.exp (-(γ * P * (x - s)))
  let w₂ : ℝ → ℝ := fun x => Real.exp (-(γ * P * (3 - x)))
  let M_b : ℝ := 10 ^ 6 * M_pre * P ^ 6
  let M_c : ℝ := 10 ^ 5 * M_Fu
  let Ω : ℝ → ℝ := fun x => M_b * (w₁ x + w₂ x) + M_c * P ^ (-(H₁ + 2))
  have hMb0 : 0 ≤ M_b := by positivity
  have hMc0 : 0 ≤ M_c := by positivity
  -- Derivatives of `w₁, w₂, Ω`
  have hw1_d1 : ∀ x, HasDerivAt w₁ (-(γ * P) * w₁ x) x := fun x => by
    have h1 : HasDerivAt (fun t => -(γ * P * (t - s))) (-(γ * P)) x :=
      ((((hasDerivAt_id' x).sub_const s).const_mul (γ * P)).neg).congr_deriv (by ring)
    exact (h1.exp).congr_deriv (by simp only [w₁]; ring)
  have hw1_d2 : ∀ x, HasDerivAt (deriv w₁) ((γ * P) ^ 2 * w₁ x) x := fun x => by
    have hev : deriv w₁ = fun t => -(γ * P) * w₁ t := funext fun t => (hw1_d1 t).deriv
    rw [hev]
    exact ((hw1_d1 x).const_mul (-(γ * P))).congr_deriv (by ring)
  have hw2_d1 : ∀ x, HasDerivAt w₂ ((γ * P) * w₂ x) x := fun x => by
    have h1 : HasDerivAt (fun t => -(γ * P * (3 - t))) (γ * P) x := by
      have h0 : HasDerivAt (fun t => 3 - t) (-1) x :=
        ((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      exact ((h0.const_mul (γ * P)).neg).congr_deriv (by ring)
    exact (h1.exp).congr_deriv (by simp only [w₂]; ring)
  have hw2_d2 : ∀ x, HasDerivAt (deriv w₂) ((γ * P) ^ 2 * w₂ x) x := fun x => by
    have hev : deriv w₂ = fun t => (γ * P) * w₂ t := funext fun t => (hw2_d1 t).deriv
    rw [hev]
    exact ((hw2_d1 x).const_mul (γ * P)).congr_deriv (by ring)
  have hΩ_d1 : ∀ x, HasDerivAt Ω (M_b * (-(γ * P) * w₁ x + (γ * P) * w₂ x)) x := fun x =>
    ((((hw1_d1 x).add (hw2_d1 x)).const_mul M_b).add_const _).congr_deriv (by ring)
  have hΩ_d2 : ∀ x, HasDerivAt (deriv Ω) (M_b * ((γ * P) ^ 2 * w₁ x + (γ * P) ^ 2 * w₂ x)) x := fun x => by
    have hev : deriv Ω = fun t => M_b * (-(γ * P) * w₁ t + (γ * P) * w₂ t) :=
      funext fun t => (hΩ_d1 t).deriv
    rw [hev]
    exact ((((hw1_d1 x).const_mul (-(γ * P))).add ((hw2_d1 x).const_mul (γ * P))).const_mul M_b).congr_deriv
      (by ring)
  -- `odeOp` lower bound on `Ω`
  have hP_big : 160801 ≤ P := P_large H.ha H.hPa.1
  have hκ_lo : ∀ x ∈ Ioo s 3, P ^ 2 / 8000 ≤ E x + lam - μ := by
    intro x hx
    have hE := hE_lo x (Ioo_subset_Icc_self hx)
    have hlam_lo : -1 ≤ lam := (abs_le.mp hlam).1
    have hP2 : 2 ≤ P ^ 2 / 32000 := by nlinarith only [hP_big]
    linarith only [hE, hlam_lo, hμ1, hP2]
  have hLΩ : ∀ x ∈ Ioo s 3,
      P ^ 2 / 20000 * Ω x ≤ odeOp ν (fun t => a * t) (fun t => E t + lam - μ) Ω x := by
    intro x hx
    unfold odeOp
    rw [(hΩ_d2 x).deriv, (hΩ_d1 x).deriv]
    have hκ := hκ_lo x hx
    have hνγ : ν * (γ * P) ^ 2 ≤ P ^ 2 / 40000 := by
      have : (γ * P) ^ 2 = P ^ 2 / 40000 := by simp only [γ]; ring
      rw [this]; nlinarith only [hν2, sq_nonneg P]
    have hdrift : a * x * (γ * P) ≤ P ^ 2 / 40000 := by
      have hx3 : x ≤ 3 := hx.2.le
      have hx0 : 0 ≤ x := by linarith only [hP_s1, hx.1]
      have hax : a * x ≤ 3 * a := by nlinarith only [ha, hx3]
      have h1 : a * x * (γ * P) ≤ 3 / 200 * (a * P) := by
        simp only [γ]; nlinarith only [hax, hP0]
      nlinarith only [h1, hP_drift, hP0]
    have hneg_νγ : -ν * (γ * P) ^ 2 = -(ν * (γ * P) ^ 2) := by ring
    have hc1 : P ^ 2 / 20000 ≤ -ν * (γ * P) ^ 2 - a * x * (γ * P) + (E x + lam - μ) := by
      linarith only [hκ, hνγ, hdrift, hneg_νγ, sq_nonneg P]
    have hc2 : P ^ 2 / 20000 ≤ -ν * (γ * P) ^ 2 + a * x * (γ * P) + (E x + lam - μ) := by
      have hax : 0 ≤ a * x * (γ * P) := by
        have hx0 : 0 ≤ x := by linarith only [hP_s1, hx.1]
        positivity
      exact hc1.trans (add_le_add ((sub_le_self _ hax).trans (le_add_of_nonneg_right hax)) le_rfl)
    have h1 := mul_le_mul_of_nonneg_right hc1 (Real.exp_pos (-(γ * P * (x - s)))).le
    have h2 := mul_le_mul_of_nonneg_right hc2 (Real.exp_pos (-(γ * P * (3 - x)))).le
    have h3 : P ^ 2 / 20000 * (M_c * P ^ (-(H₁ + 2))) ≤ (E x + lam - μ) * (M_c * P ^ (-(H₁ + 2))) :=
      mul_le_mul_of_nonneg_right (by linarith only [hκ, sq_nonneg P]) (by positivity)
    have h12 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hMb0
    have halg : -ν * (M_b * ((γ * P) ^ 2 * w₁ x + (γ * P) ^ 2 * w₂ x)) +
        a * x * (M_b * (-(γ * P) * w₁ x + γ * P * w₂ x)) +
        (E x + lam - μ) * (M_b * (w₁ x + w₂ x) + M_c * P ^ (-(H₁ + 2))) =
        M_b * ((-ν * (γ * P) ^ 2 - a * x * (γ * P) + (E x + lam - μ)) * w₁ x +
          (-ν * (γ * P) ^ 2 + a * x * (γ * P) + (E x + lam - μ)) * w₂ x) +
        (E x + lam - μ) * (M_c * P ^ (-(H₁ + 2))) := by ring
    have halg2 : P ^ 2 / 20000 * Ω x =
        M_b * (P ^ 2 / 20000 * w₁ x + P ^ 2 / 20000 * w₂ x) +
        P ^ 2 / 20000 * (M_c * P ^ (-(H₁ + 2))) := by simp only [Ω]; ring
    rw [halg, halg2]; linarith only [h12, h3]
  -- Apply `ODEComparison.interval_comparison` on `[s, 3]`
  have hcmp : ∀ x ∈ Icc s 3, |u x| ≤ Ω x := by
    refine interval_comparison (b := fun t => a * t) (U := Ioi 0) hν0.le isOpen_Ioi
      (fun x hx => lt_of_lt_of_le zero_lt_one (hP_s1.trans hx.1))
      (fun x hx => (hu1 x hx).differentiableAt)
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hP_s1.trans hx.1.le)
        have hev : deriv u =ᶠ[𝓝 x] u' := by
          filter_upwards [lt_mem_nhds hx0] with t ht; exact (hu1 t ht).deriv
        exact (hu2 x hx0).differentiableAt.congr_of_eventuallyEq hev)
      (fun x _ => (hΩ_d1 x).differentiableAt)
      (fun x _ => (hΩ_d2 x).differentiableAt)
      (fun x hx => lt_of_lt_of_le (by positivity : 0 < P ^ 2 / 8000) (hκ_lo x hx))
      (fun x hx => ?_) ?_ ?_
    · have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hP_s1.trans hx.1.le)
      have hdu : deriv u x = u' x := (hu1 x hx0).deriv
      have hddu : deriv (deriv u) x = (a * x * u' x + (E x + lam - μ) * u x + F x * v x - Fu x) / ν := by
        have hev : deriv u =ᶠ[𝓝 x] u' := by
          filter_upwards [lt_mem_nhds hx0] with t ht; exact (hu1 t ht).deriv
        rw [hev.deriv_eq]; exact (hu2 x hx0).deriv
      have hLu : odeOp ν (fun t => a * t) (fun t => E t + lam - μ) u x = Fu x - F x * v x := by
        unfold odeOp; rw [hddu, hdu]; field_simp [hν0.ne']; ring
      rw [hLu]
      have htri : |Fu x - F x * v x| ≤ |Fu x| + |F x * v x| := abs_sub _ _
      have hFu_x : |Fu x| ≤ 2 * M_Fu * P ^ (-H₁) := by
        have h1 := hFu_bd x hx.1.le
        have h1x : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
          have : (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith only [hx0]) (by linarith only [hx.2]) (by norm_num)
          have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith only [this, h4]
        calc |Fu x| ≤ M_Fu * P ^ (-H₁) * (1 + x) ^ (1 / 2 : ℝ) := h1
          _ ≤ M_Fu * P ^ (-H₁) * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
          _ = 2 * M_Fu * P ^ (-H₁) := by ring
      have hFv_x : |F x * v x| ≤ 40 * P ^ 2 * w₁ x * (M_pre * P ^ 6) := by
        rw [H.hF x hx0.le, abs_mul, abs_of_nonneg (mul_nonneg (H.hE x hx0.le).1 (H.henv x hx0.le).1.le)]
        exact mul_le_mul (hEF_hi x (Ioo_subset_Icc_self hx)) (huv_bd x ⟨hx0.le, hx.2.le⟩).2
          (abs_nonneg _) (by positivity)
      have hP2_mul : P ^ 2 * P ^ (-(H₁ + 2)) = P ^ (-H₁) := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; push_cast; ring
      have hterm1 : 40 * P ^ 2 * w₁ x * (M_pre * P ^ 6) ≤ P ^ 2 / 20000 * (M_b * (w₁ x + w₂ x)) := by
        have hw10 : 0 ≤ w₁ x := (Real.exp_pos _).le
        have hw20 : 0 ≤ w₂ x := (Real.exp_pos _).le
        have h1 : 40 * P ^ 2 * w₁ x * (M_pre * P ^ 6) ≤ P ^ 2 / 20000 * (M_b * w₁ x) := by
          simp only [M_b]
          have hpos : 0 ≤ P ^ 2 * w₁ x * (M_pre * P ^ 6) := by positivity
          nlinarith only [hpos]
        have h2 : M_b * w₁ x ≤ M_b * (w₁ x + w₂ x) := by nlinarith only [hMb0, hw20]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hterm2 : 2 * M_Fu * P ^ (-H₁) ≤ P ^ 2 / 20000 * (M_c * P ^ (-(H₁ + 2))) := by
        have he : P ^ 2 / 20000 * (M_c * P ^ (-(H₁ + 2))) = 5 * M_Fu * (P ^ 2 * P ^ (-(H₁ + 2))) := by
          simp only [M_c]; ring
        rw [he, hP2_mul]
        have : 0 ≤ M_Fu * P ^ (-H₁) := by positivity
        linarith only [this]
      have hsum : |Fu x - F x * v x| ≤ P ^ 2 / 20000 * Ω x := by
        have hΩeq : P ^ 2 / 20000 * Ω x =
            P ^ 2 / 20000 * (M_b * (w₁ x + w₂ x)) + P ^ 2 / 20000 * (M_c * P ^ (-(H₁ + 2))) := by
          simp only [Ω]; ring
        linarith only [htri, hFu_x, hFv_x, hterm1, hterm2, hΩeq]
      exact hsum.trans (hLΩ x hx)
    · have hus := (huv_bd s ⟨by linarith only [hP_s1], by linarith only [hs3]⟩).1
      have hw1s : w₁ s = 1 := by simp [w₁]
      have h1 : M_pre * P ^ 6 ≤ M_b := by simp only [M_b]; nlinarith only [hMpre0, pow_nonneg hP0.le 6]
      have h2 : M_b ≤ Ω s := by
        simp only [Ω, hw1s]
        have : 0 ≤ M_b * w₂ s := mul_nonneg hMb0 (Real.exp_pos _).le
        have : 0 ≤ M_c * P ^ (-(H₁ + 2)) := by positivity
        linarith only [‹0 ≤ M_b * w₂ s›, ‹0 ≤ M_c * P ^ (-(H₁ + 2))›]
      exact hus.trans (h1.trans h2)
    · have hu3 := (huv_bd 3 ⟨by norm_num, le_rfl⟩).1
      have hw23 : w₂ 3 = 1 := by simp [w₂]
      have h1 : M_pre * P ^ 6 ≤ M_b := by simp only [M_b]; nlinarith only [hMpre0, pow_nonneg hP0.le 6]
      have h2 : M_b ≤ Ω 3 := by
        simp only [Ω, hw23]
        have : 0 ≤ M_b * w₁ 3 := mul_nonneg hMb0 (Real.exp_pos _).le
        have : 0 ≤ M_c * P ^ (-(H₁ + 2)) := by positivity
        linarith only [‹0 ≤ M_b * w₁ 3›, ‹0 ≤ M_c * P ^ (-(H₁ + 2))›]
      exact hu3.trans (h1.trans h2)
  -- Evaluate at `x_h ∈ [s, 3]`
  have huxh := hcmp x_h ⟨hs_le_xh, by linarith only [hP_xh32]⟩
  have hw1_xh : w₁ x_h ≤ P ^ (-(H₂ + 7)) := by
    rw [← exp_neg_mul_log_eq_rpow hP0]
    simp only [w₁, γ]
    apply Real.exp_le_exp.mpr
    have hdiff : P * (x_h - s) = (K_h - K_s) * Real.log P := by
      simp only [x_h, s, xof]; field_simp [hP0.ne']; ring
    have heq : -(1 / 200 * P * (x_h - s)) = -((K_h - K_s) / 200 * Real.log P) := by
      rw [show 1 / 200 * P * (x_h - s) = 1 / 200 * (P * (x_h - s)) by ring, hdiff]; ring
    rw [heq]; nlinarith only [hKh_s, hlogP1]
  have hw2_xh : w₂ x_h ≤ P ^ (-(H₂ + 7)) := by
    rw [← exp_neg_mul_log_eq_rpow hP0]
    simp only [w₂, γ]
    apply Real.exp_le_exp.mpr
    have : 3 / 2 ≤ 3 - x_h := by linarith only [hP_xh32]
    nlinarith only [this, hP_exp3, hP0]
  have hP6_mul : P ^ 6 * P ^ (-(H₂ + 7)) ≤ P ^ (-H₂) := by
    rw [← Real.rpow_natCast P 6, ← Real.rpow_add hP0]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by push_cast; linarith only)
  have hPH12 : P ^ (-(H₁ + 2)) ≤ P ^ (-H₂) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH1_ge])
  have hu_final : |u x_h| ≤ (2 * 10 ^ 6 * M_pre + 10 ^ 5 * M_Fu) * P ^ (-H₂) := by
    calc |u x_h| ≤ M_b * (w₁ x_h + w₂ x_h) + M_c * P ^ (-(H₁ + 2)) := huxh
      _ ≤ M_b * (2 * P ^ (-(H₂ + 7))) + M_c * P ^ (-H₂) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hw1_xh, hw2_xh]) hMb0)
            (mul_le_mul_of_nonneg_left hPH12 hMc0)
      _ = 2 * 10 ^ 6 * M_pre * (P ^ 6 * P ^ (-(H₂ + 7))) + 10 ^ 5 * M_Fu * P ^ (-H₂) := by
          simp only [M_b, M_c]; ring
      _ ≤ 2 * 10 ^ 6 * M_pre * P ^ (-H₂) + 10 ^ 5 * M_Fu * P ^ (-H₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hP6_mul (by positivity : 0 ≤ 2 * 10 ^ 6 * M_pre)) le_rfl
      _ = (2 * 10 ^ 6 * M_pre + 10 ^ 5 * M_Fu) * P ^ (-H₂) := by ring
  -- `f(x_h) ≤ P^{-(H₂ + 10)}`
  have hf_final : f x_h ≤ P ^ (-(H₂ + 10)) := by
    have hη_eq : innerC0 + P * (x_h - 1) = K_h * Real.log P := by
      simp only [x_h, xof]; field_simp [hP0.ne']; ring
    have hη : 20 ≤ innerC0 + P * (x_h - 1) := by rw [hη_eq]; nlinarith only [hKh_50, hH2_0, hlogP1]
    have hf3 := H.hH3iii x_h hη (by linarith only [hP_xh32])
    rw [hη_eq] at hf3
    have he25 : 23 * Real.exp (20 / 50 : ℝ) ≤ 40 := by
      have h1 := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, pow_one, Nat.cast_one, div_one, zero_add] at h1
      norm_num at h1
      have : Real.exp (20 / 50 : ℝ) = Real.exp (2 / 5 : ℝ) := by norm_num
      rw [this]; linarith only [(abs_le.mp h1).2]
    have hsplit : Real.exp (-((K_h * Real.log P - 20) / 50)) =
        Real.exp (20 / 50) * Real.exp (-(K_h / 50 * Real.log P)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, exp_neg_mul_log_eq_rpow hP0] at hf3
    have hexp_le : P ^ (-(K_h / 50)) ≤ P ^ (-(H₂ + 11)) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hKh_50])
    have h40_le : 40 * P ^ (-(H₂ + 11)) ≤ P ^ (-(H₂ + 10)) := by
      have hP1eq : P ^ (-(H₂ + 11)) = P⁻¹ * P ^ (-(H₂ + 10)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hP0]; congr 1; ring
      rw [hP1eq]
      have h40P : 40 * P⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hP0]; linarith only [hP100]
      calc 40 * (P⁻¹ * P ^ (-(H₂ + 10))) = (40 * P⁻¹) * P ^ (-(H₂ + 10)) := by ring
        _ ≤ 1 * P ^ (-(H₂ + 10)) := mul_le_mul_of_nonneg_right h40P (Real.rpow_pos_of_pos hP0 _).le
        _ = P ^ (-(H₂ + 10)) := one_mul _
    calc f x_h ≤ 23 * Real.exp (20 / 50) * P ^ (-(K_h / 50)) := by linarith only [hf3]
      _ ≤ 40 * P ^ (-(H₂ + 11)) :=
          mul_le_mul he25 hexp_le (Real.rpow_pos_of_pos hP0 _).le (by norm_num)
      _ ≤ P ^ (-(H₂ + 10)) := h40_le
  exact ⟨hxh1, hP_xh32, hu_final, hf_final⟩

/-! ### Section 3: Inhomogeneous cooperative comparison on `[x_h, ∞)` (`centralenvv4:hotvalues`) -/

/-- Inhomogeneous interior-maximum contradiction for a cooperative 2×2 system
`y'' + b y' - c y + e z = f` with `|e| ≤ d`, `|f| ≤ F`, `F ≥ 0`, `𝓜 B + F < 0`, `𝓜 G ≤ 0`. -/
private lemma forced_coop_contra {R T x₀ ε k : ℝ} {y z B G Bz Gz b c e d f F : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hIU : Icc R T ⊆ U) (hx₀ : x₀ ∈ Ioo R T) (hε : 0 ≤ ε) (hk : 0 < k)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : DifferentiableAt ℝ (deriv y) x₀)
    (hB1 : ∀ x ∈ U, DifferentiableAt ℝ B x) (hB2 : DifferentiableAt ℝ (deriv B) x₀)
    (hG1 : ∀ x ∈ U, DifferentiableAt ℝ G x) (hG2 : DifferentiableAt ℝ (deriv G) x₀)
    (heq : deriv (deriv y) x₀ + b x₀ * deriv y x₀ - c x₀ * y x₀ + e x₀ * z x₀ = f x₀)
    (he : |e x₀| ≤ d x₀) (hf : |f x₀| ≤ F x₀)
    (hMB : deriv (deriv B) x₀ + b x₀ * deriv B x₀ - c x₀ * B x₀ + d x₀ * Bz x₀ + F x₀ < 0)
    (hMG : deriv (deriv G) x₀ + b x₀ * deriv G x₀ - c x₀ * G x₀ + d x₀ * Gz x₀ ≤ 0)
    (hz : |z x₀| ≤ (1 + k) * Bz x₀ + ε * Gz x₀)
    (hle : ∀ x ∈ Icc R T, |y x| ≤ (1 + k) * B x + ε * G x)
    (heq0 : |y x₀| = (1 + k) * B x₀ + ε * G x₀) : False := by
  have hx₀U : x₀ ∈ U := hIU (Ioo_subset_Icc_self hx₀)
  obtain ⟨s, hs, hsy⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * y x₀ = |y x₀| := by
    rcases le_total 0 (y x₀) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have hsabs : ∀ t : ℝ, s * t ≤ |t| := fun t => by
    rcases hs with rfl | rfl
    · simpa using le_abs_self t
    · simpa using neg_le_abs t
  let W : ℝ → ℝ := fun x => (1 + k) * B x + ε * G x - s * y x
  have hW0 : ∀ x ∈ Icc R T, 0 ≤ W x := fun x hx => by
    have h1 := hle x hx; have h2 := hsabs (y x); dsimp only [W]; linarith only [h1, h2]
  have hWx₀ : W x₀ = 0 := by dsimp only [W]; linarith only [hsy, heq0]
  have hloc : IsLocalMin W x₀ := by
    filter_upwards [Icc_mem_nhds hx₀.1 hx₀.2] with x hx; rw [hWx₀]; exact hW0 x hx
  have hev : deriv W =ᶠ[𝓝 x₀] fun x => (1 + k) * deriv B x + ε * deriv G x - s * deriv y x := by
    filter_upwards [hU.mem_nhds hx₀U] with x hx
    exact ((((hB1 x hx).hasDerivAt.const_mul (1 + k)).add
      ((hG1 x hx).hasDerivAt.const_mul ε)).sub ((hy1 x hx).hasDerivAt.const_mul s)).deriv
  have hd1 : deriv W x₀ = (1 + k) * deriv B x₀ + ε * deriv G x₀ - s * deriv y x₀ := hev.eq_of_nhds
  have hd2 : deriv (deriv W) x₀ = (1 + k) * deriv (deriv B) x₀ + ε * deriv (deriv G) x₀ -
      s * deriv (deriv y) x₀ := by
    rw [hev.deriv_eq]
    exact (((hB2.hasDerivAt.const_mul (1 + k)).add (hG2.hasDerivAt.const_mul ε)).sub
      (hy2.hasDerivAt.const_mul s)).deriv
  have hcont : ContinuousAt W x₀ :=
    ((((hB1 x₀ hx₀U).const_mul (1 + k)).add ((hG1 x₀ hx₀U).const_mul ε)).sub
      ((hy1 x₀ hx₀U).const_mul s)).continuousAt
  have h1 : deriv W x₀ = 0 := hloc.deriv_eq_zero
  have h2 : 0 ≤ deriv (deriv W) x₀ := deriv_deriv_nonneg_of_isLocalMin hloc hcont
  rw [hd1] at h1; rw [hd2] at h2
  have hez : s * (e x₀ * z x₀) ≤ d x₀ * ((1 + k) * Bz x₀ + ε * Gz x₀) := by
    have h3 : |s * (e x₀ * z x₀)| = |e x₀| * |z x₀| := by
      rw [abs_mul, abs_mul]; rcases hs with rfl | rfl <;> simp
    have h4 := mul_le_mul he hz (abs_nonneg _) (le_trans (abs_nonneg _) he)
    linarith only [le_abs_self (s * (e x₀ * z x₀)), h3, h4]
  have hsf : -(s * f x₀) ≤ F x₀ := by
    have h1 : |-(s * f x₀)| = |f x₀| := by
      rw [abs_neg, abs_mul]; rcases hs with rfl | rfl <;> simp
    linarith only [le_abs_self (-(s * f x₀)), h1, hf]
  have hseq : s * deriv (deriv y) x₀ + b x₀ * (s * deriv y x₀) - c x₀ * (s * y x₀) +
      s * (e x₀ * z x₀) = s * f x₀ := by linear_combination s * heq
  have hsy0 : s * y x₀ = (1 + k) * B x₀ + ε * G x₀ := by rw [hsy, heq0]
  have hsy1 : s * deriv y x₀ = (1 + k) * deriv B x₀ + ε * deriv G x₀ := by linarith only [h1]
  rw [hsy0, hsy1] at hseq
  have hF0 : 0 ≤ F x₀ := le_trans (abs_nonneg _) hf
  have key : 0 ≤ (1 + k) * (deriv (deriv B) x₀ + b x₀ * deriv B x₀ - c x₀ * B x₀ +
      d x₀ * Bz x₀ + F x₀) + ε * (deriv (deriv G) x₀ + b x₀ * deriv G x₀ - c x₀ * G x₀ +
      d x₀ * Gz x₀) - k * F x₀ := by linarith only [h2, hez, hsf, hseq]
  have h5 := mul_neg_of_pos_of_neg (by linarith only [hk] : 0 < 1 + k) hMB
  have h6 := mul_nonpos_of_nonneg_of_nonpos hε hMG
  have h7 : 0 ≤ k * F x₀ := mul_nonneg hk.le hF0
  linarith only [key, h5, h6, h7]

/-- Inhomogeneous cooperative comparison on `[R, T]`. -/
private lemma forced_coop_comparison {R T ε : ℝ}
    {y₁ y₂ b₁ b₂ c₁ c₂ e₁ e₂ d₁ d₂ f₁ f₂ F₁ F₂ B₁ B₂ G₁ G₂ : ℝ → ℝ} {U : Set ℝ}
    (hε : 0 ≤ ε) (hU : IsOpen U) (hIU : Icc R T ⊆ U)
    (hy₁ : ∀ x ∈ U, DifferentiableAt ℝ y₁ x) (hy₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv y₁) x)
    (hy₂ : ∀ x ∈ U, DifferentiableAt ℝ y₂ x) (hy₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv y₂) x)
    (hB₁ : ∀ x ∈ U, DifferentiableAt ℝ B₁ x) (hB₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv B₁) x)
    (hB₂ : ∀ x ∈ U, DifferentiableAt ℝ B₂ x) (hB₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv B₂) x)
    (hG₁ : ∀ x ∈ U, DifferentiableAt ℝ G₁ x) (hG₁' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv G₁) x)
    (hG₂ : ∀ x ∈ U, DifferentiableAt ℝ G₂ x) (hG₂' : ∀ x ∈ Ioo R T, DifferentiableAt ℝ (deriv G₂) x)
    (heq₁ : ∀ x ∈ Ioo R T, deriv (deriv y₁) x + b₁ x * deriv y₁ x - c₁ x * y₁ x + e₁ x * y₂ x = f₁ x)
    (heq₂ : ∀ x ∈ Ioo R T, deriv (deriv y₂) x + b₂ x * deriv y₂ x - c₂ x * y₂ x + e₂ x * y₁ x = f₂ x)
    (he₁ : ∀ x ∈ Ioo R T, |e₁ x| ≤ d₁ x) (he₂ : ∀ x ∈ Ioo R T, |e₂ x| ≤ d₂ x)
    (hf₁ : ∀ x ∈ Ioo R T, |f₁ x| ≤ F₁ x) (hf₂ : ∀ x ∈ Ioo R T, |f₂ x| ≤ F₂ x)
    (hBpos₁ : ∀ x ∈ Icc R T, 0 < B₁ x) (hBpos₂ : ∀ x ∈ Icc R T, 0 < B₂ x)
    (hMB₁ : ∀ x ∈ Ioo R T, deriv (deriv B₁) x + b₁ x * deriv B₁ x - c₁ x * B₁ x + d₁ x * B₂ x + F₁ x < 0)
    (hMB₂ : ∀ x ∈ Ioo R T, deriv (deriv B₂) x + b₂ x * deriv B₂ x - c₂ x * B₂ x + d₂ x * B₁ x + F₂ x < 0)
    (hMG₁ : ∀ x ∈ Ioo R T, deriv (deriv G₁) x + b₁ x * deriv G₁ x - c₁ x * G₁ x + d₁ x * G₂ x ≤ 0)
    (hMG₂ : ∀ x ∈ Ioo R T, deriv (deriv G₂) x + b₂ x * deriv G₂ x - c₂ x * G₂ x + d₂ x * G₁ x ≤ 0)
    (hR₁ : |y₁ R| ≤ B₁ R + ε * G₁ R) (hR₂ : |y₂ R| ≤ B₂ R + ε * G₂ R)
    (hT₁ : |y₁ T| ≤ B₁ T + ε * G₁ T) (hT₂ : |y₂ T| ≤ B₂ T + ε * G₂ T) :
    ∀ x ∈ Icc R T, |y₁ x| ≤ B₁ x + ε * G₁ x ∧ |y₂ x| ≤ B₂ x + ε * G₂ x := by
  intro x hx
  have hRT : R ≤ T := hx.1.trans hx.2
  have hne : (Icc R T).Nonempty := ⟨R, le_rfl, hRT⟩
  have hcont : ∀ {y B G : ℝ → ℝ}, (∀ x ∈ U, DifferentiableAt ℝ y x) →
      (∀ x ∈ U, DifferentiableAt ℝ B x) → (∀ x ∈ U, DifferentiableAt ℝ G x) →
      (∀ x ∈ Icc R T, 0 < B x) →
      ContinuousOn (fun x => (|y x| - B x - ε * G x) / B x) (Icc R T) := fun {y B G} hy hB hG hBp => by
    have hcy : ContinuousOn y (Icc R T) := fun x hx => (hy x (hIU hx)).continuousAt.continuousWithinAt
    have hcB : ContinuousOn B (Icc R T) := fun x hx => (hB x (hIU hx)).continuousAt.continuousWithinAt
    have hcG : ContinuousOn G (Icc R T) := fun x hx => (hG x (hIU hx)).continuousAt.continuousWithinAt
    exact ((hcy.abs.sub hcB).sub (hcG.const_smul ε)).div hcB (fun x hx => (hBp x hx).ne')
  obtain ⟨x₁, hx₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne (hcont hy₁ hB₁ hG₁ hBpos₁)
  obtain ⟨x₂, hx₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne (hcont hy₂ hB₂ hG₂ hBpos₂)
  rw [isMaxOn_iff] at hmax₁ hmax₂
  let k₁ := (|y₁ x₁| - B₁ x₁ - ε * G₁ x₁) / B₁ x₁
  let k₂ := (|y₂ x₂| - B₂ x₂ - ε * G₂ x₂) / B₂ x₂
  have conv : ∀ {y B G : ℝ → ℝ} {t k : ℝ}, 0 < B t →
      (|y t| - B t - ε * G t) / B t ≤ k → |y t| ≤ (1 + k) * B t + ε * G t := by
    intro y B G t k hBt h; rw [div_le_iff₀ hBt] at h; linarith only [h]
  have hk : k₁ ≤ 0 ∧ k₂ ≤ 0 := by
    by_contra hcon; rw [not_and_or] at hcon
    rcases le_total k₂ k₁ with h12 | h21
    · have hk1 : 0 < k₁ := hcon.elim lt_of_not_ge (fun h => lt_of_lt_of_le (lt_of_not_ge h) h12)
      have hR : x₁ ≠ R := fun h => by
        have : k₁ ≤ 0 := by dsimp only [k₁]; rw [h, div_le_iff₀ (hBpos₁ R ⟨le_rfl, hRT⟩)]; linarith only [hR₁]
        linarith only [hk1, this]
      have hT : x₁ ≠ T := fun h => by
        have : k₁ ≤ 0 := by dsimp only [k₁]; rw [h, div_le_iff₀ (hBpos₁ T ⟨hRT, le_rfl⟩)]; linarith only [hT₁]
        linarith only [hk1, this]
      have hx₁o : x₁ ∈ Ioo R T := ⟨lt_of_le_of_ne hx₁.1 (Ne.symm hR), lt_of_le_of_ne hx₁.2 hT⟩
      refine forced_coop_contra hU hIU hx₁o hε hk1 hy₁ (hy₁' x₁ hx₁o) hB₁ (hB₁' x₁ hx₁o) hG₁ (hG₁' x₁ hx₁o)
        (heq₁ x₁ hx₁o) (he₁ x₁ hx₁o) (hf₁ x₁ hx₁o) (hMB₁ x₁ hx₁o) (hMG₁ x₁ hx₁o)
        (conv (hBpos₂ x₁ hx₁) (le_trans (hmax₂ x₁ hx₁) h12))
        (fun t ht => conv (hBpos₁ t ht) (hmax₁ t ht)) ?_
      have e : k₁ * B₁ x₁ = |y₁ x₁| - B₁ x₁ - ε * G₁ x₁ := div_mul_cancel₀ _ (hBpos₁ x₁ hx₁).ne'
      linarith only [e]
    · have hk2 : 0 < k₂ := hcon.elim (fun h => lt_of_lt_of_le (lt_of_not_ge h) h21) lt_of_not_ge
      have hR : x₂ ≠ R := fun h => by
        have : k₂ ≤ 0 := by dsimp only [k₂]; rw [h, div_le_iff₀ (hBpos₂ R ⟨le_rfl, hRT⟩)]; linarith only [hR₂]
        linarith only [hk2, this]
      have hT : x₂ ≠ T := fun h => by
        have : k₂ ≤ 0 := by dsimp only [k₂]; rw [h, div_le_iff₀ (hBpos₂ T ⟨hRT, le_rfl⟩)]; linarith only [hT₂]
        linarith only [hk2, this]
      have hx₂o : x₂ ∈ Ioo R T := ⟨lt_of_le_of_ne hx₂.1 (Ne.symm hR), lt_of_le_of_ne hx₂.2 hT⟩
      refine forced_coop_contra hU hIU hx₂o hε hk2 hy₂ (hy₂' x₂ hx₂o) hB₂ (hB₂' x₂ hx₂o) hG₂ (hG₂' x₂ hx₂o)
        (heq₂ x₂ hx₂o) (he₂ x₂ hx₂o) (hf₂ x₂ hx₂o) (hMB₂ x₂ hx₂o) (hMG₂ x₂ hx₂o)
        (conv (hBpos₁ x₂ hx₂) (le_trans (hmax₁ x₂ hx₂) h21))
        (fun t ht => conv (hBpos₂ t ht) (hmax₂ t ht)) ?_
      have e : k₂ * B₂ x₂ = |y₂ x₂| - B₂ x₂ - ε * G₂ x₂ := div_mul_cancel₀ _ (hBpos₂ x₂ hx₂).ne'
      linarith only [e]
  exact ⟨by have h := conv (hBpos₁ x hx) (le_trans (hmax₁ x hx) hk.1); linarith only [h],
    by have h := conv (hBpos₂ x hx) (le_trans (hmax₂ x hx) hk.2); linarith only [h]⟩

/-- Inhomogeneous cooperative envelope on `[R, ∞)`. -/
private lemma forced_coop_envelope_halfline {R : ℝ}
    {y₁ y₂ b₁ b₂ c₁ c₂ e₁ e₂ d₁ d₂ f₁ f₂ F₁ F₂ B₁ B₂ G₁ G₂ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hRU : Ici R ⊆ U)
    (hy₁ : ∀ x ∈ U, DifferentiableAt ℝ y₁ x) (hy₁' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv y₁) x)
    (hy₂ : ∀ x ∈ U, DifferentiableAt ℝ y₂ x) (hy₂' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv y₂) x)
    (hB₁ : ∀ x ∈ U, DifferentiableAt ℝ B₁ x) (hB₁' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv B₁) x)
    (hB₂ : ∀ x ∈ U, DifferentiableAt ℝ B₂ x) (hB₂' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv B₂) x)
    (hG₁ : ∀ x ∈ U, DifferentiableAt ℝ G₁ x) (hG₁' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv G₁) x)
    (hG₂ : ∀ x ∈ U, DifferentiableAt ℝ G₂ x) (hG₂' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv G₂) x)
    (heq₁ : ∀ x ∈ Ioi R, deriv (deriv y₁) x + b₁ x * deriv y₁ x - c₁ x * y₁ x + e₁ x * y₂ x = f₁ x)
    (heq₂ : ∀ x ∈ Ioi R, deriv (deriv y₂) x + b₂ x * deriv y₂ x - c₂ x * y₂ x + e₂ x * y₁ x = f₂ x)
    (he₁ : ∀ x ∈ Ioi R, |e₁ x| ≤ d₁ x) (he₂ : ∀ x ∈ Ioi R, |e₂ x| ≤ d₂ x)
    (hf₁ : ∀ x ∈ Ioi R, |f₁ x| ≤ F₁ x) (hf₂ : ∀ x ∈ Ioi R, |f₂ x| ≤ F₂ x)
    (hBpos₁ : ∀ x ∈ Ici R, 0 < B₁ x) (hBpos₂ : ∀ x ∈ Ici R, 0 < B₂ x)
    (hGpos₁ : ∀ x ∈ Ici R, 0 < G₁ x) (hGpos₂ : ∀ x ∈ Ici R, 0 < G₂ x)
    (hMB₁ : ∀ x ∈ Ioi R, deriv (deriv B₁) x + b₁ x * deriv B₁ x - c₁ x * B₁ x + d₁ x * B₂ x + F₁ x < 0)
    (hMB₂ : ∀ x ∈ Ioi R, deriv (deriv B₂) x + b₂ x * deriv B₂ x - c₂ x * B₂ x + d₂ x * B₁ x + F₂ x < 0)
    (hMG₁ : ∀ x ∈ Ioi R, deriv (deriv G₁) x + b₁ x * deriv G₁ x - c₁ x * G₁ x + d₁ x * G₂ x ≤ 0)
    (hMG₂ : ∀ x ∈ Ioi R, deriv (deriv G₂) x + b₂ x * deriv G₂ x - c₂ x * G₂ x + d₂ x * G₁ x ≤ 0)
    (hR₁ : |y₁ R| ≤ B₁ R) (hR₂ : |y₂ R| ≤ B₂ R) {Rn : ℕ → ℝ} (hRn : Tendsto Rn atTop atTop)
    (hlim₁ : Tendsto (fun n => |y₁ (Rn n)| / G₁ (Rn n)) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun n => |y₂ (Rn n)| / G₂ (Rn n)) atTop (𝓝 0)) :
    ∀ x ≥ R, |y₁ x| ≤ B₁ x ∧ |y₂ x| ≤ B₂ x := by
  intro x hx
  have key : ∀ ε > 0, |y₁ x| ≤ B₁ x + ε * G₁ x ∧ |y₂ x| ≤ B₂ x + ε * G₂ x := by
    intro ε hε
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hRn.eventually (eventually_ge_atTop (x + 1))).and
      ((hlim₁.eventually (gt_mem_nhds hε)).and (hlim₂.eventually (gt_mem_nhds hε)))).exists
    let T := Rn n
    have hxT : x ≤ T := by linarith only [hn1]
    have hRT : R ≤ T := hx.trans hxT
    have hs₁ : |y₁ T| < ε * G₁ T := (div_lt_iff₀ (hGpos₁ T hRT)).mp hn2
    have hs₂ : |y₂ T| < ε * G₂ T := (div_lt_iff₀ (hGpos₂ T hRT)).mp hn3
    exact forced_coop_comparison (R := R) (T := T) hε.le hU (fun t ht => hRU ht.1)
      hy₁ (fun t ht => hy₁' t ht.1) hy₂ (fun t ht => hy₂' t ht.1)
      hB₁ (fun t ht => hB₁' t ht.1) hB₂ (fun t ht => hB₂' t ht.1)
      hG₁ (fun t ht => hG₁' t ht.1) hG₂ (fun t ht => hG₂' t ht.1)
      (fun t ht => heq₁ t ht.1) (fun t ht => heq₂ t ht.1)
      (fun t ht => he₁ t ht.1) (fun t ht => he₂ t ht.1)
      (fun t ht => hf₁ t ht.1) (fun t ht => hf₂ t ht.1)
      (fun t ht => hBpos₁ t ht.1) (fun t ht => hBpos₂ t ht.1)
      (fun t ht => hMB₁ t ht.1) (fun t ht => hMB₂ t ht.1)
      (fun t ht => hMG₁ t ht.1) (fun t ht => hMG₂ t ht.1)
      (by linarith only [hR₁, mul_nonneg hε.le (hGpos₁ R (mem_Ici.mpr le_rfl)).le])
      (by linarith only [hR₂, mul_nonneg hε.le (hGpos₂ R (mem_Ici.mpr le_rfl)).le])
      (by linarith only [hs₁, hBpos₁ T hRT])
      (by linarith only [hs₂, hBpos₂ T hRT]) x ⟨hx, hxT⟩
  constructor
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hgx := hGpos₁ x hx
    obtain ⟨h1, -⟩ := key (δ / (2 * G₁ x)) (by positivity)
    have : δ / (2 * G₁ x) * G₁ x = δ / 2 := by field_simp [hgx.ne']
    linarith only [h1, this, hδ]
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hgx := hGpos₂ x hx
    obtain ⟨-, h2⟩ := key (δ / (2 * G₂ x)) (by positivity)
    have : δ / (2 * G₂ x) * G₂ x = δ / 2 := by field_simp [hgx.ne']
    linarith only [h2, this, hδ]

/-- Existence of a sequence `R_n → ∞` along which `|u(R_n)|, |v(R_n)| = o(exp (3 a R_n^2 / 8))`
for any `W = (U, V) ∈ (ouDomain ha)²` with real representatives `(u, v)`. -/
private lemma exists_endpoint_seq_of_L2 {a x_h : ℝ} (ha : 0 < a) (hxh0 : 0 < x_h)
    (W : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) :
    let u : ℝ → ℝ := fun x => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    ∃ Rn : ℕ → ℝ, Tendsto Rn atTop atTop ∧
      (∀ n, x_h ≤ Rn n) ∧
      Tendsto (fun n => |u (Rn n)| / expSq (3 * a / 8) (Rn n)) atTop (𝓝 0) ∧
      Tendsto (fun n => |v (Rn n)| / expSq (3 * a / 8) (Rn n)) atTop (𝓝 0) := by
  intro u v
  let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp W.2).1⟩
  let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp W.2).2⟩
  obtain ⟨h1_0, _⟩ := ouRep_re_of_star ha W1 (congrArg Prod.fst hstar)
  obtain ⟨h2_0, _⟩ := ouRep_re_of_star ha W2 (congrArg Prod.snd hstar)
  have huc : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha W1)).1
  have hvc : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha W2)).1
  have hIu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0) := by
    have hm := memLp_ouRep ha W1
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    refine (integrableOn_ouW_mul ha hi).congr_fun (fun x hx => ?_) measurableSet_Ioi
    change ouW a x * ‖ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 = gw a x * u x ^ 2
    rw [ouW_eq_gw a x, (h1_0 x (mem_Ioi.mp hx).le).2, sq_abs]
  have hIv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0) := by
    have hm := memLp_ouRep ha W2
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    refine (integrableOn_ouW_mul ha hi).congr_fun (fun x hx => ?_) measurableSet_Ioi
    change ouW a x * ‖ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 = gw a x * v x ^ 2
    rw [ouW_eq_gw a x, (h2_0 x (mem_Ioi.mp hx).le).2, sq_abs]
  have hIuv : IntegrableOn (fun x => gw a x * (u x ^ 2 + v x ^ 2)) (Ioi 0) :=
    (hIu.add hIv).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  let M : ℝ := ∫ x in Ioi (0 : ℝ), gw a x * (u x ^ 2 + v x ^ 2)
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (gw_pos a x).le (by positivity)
  have hex : ∀ n : ℕ, ∃ r ∈ Icc (x_h + (n : ℝ)) (x_h + (n : ℝ) + 1),
      gw a r * (u r ^ 2 + v r ^ 2) ≤ M := by
    intro n
    let α : ℝ := x_h + (n : ℝ)
    have hα0 : 0 < α := by positivity
    let F : ℝ → ℝ := fun x => gw a (max x 0) * (u (max x 0) ^ 2 + v (max x 0) ^ 2)
    have hFc : Continuous F := by
      have hmax : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
      have hu_m : Continuous (fun x : ℝ => u (max x 0)) :=
        huc.comp_continuous hmax fun x => le_max_right x 0
      have hv_m : Continuous (fun x : ℝ => v (max x 0)) :=
        hvc.comp_continuous hmax fun x => le_max_right x 0
      exact ((continuous_gw a).comp hmax).mul ((hu_m.pow 2).add (hv_m.pow 2))
    obtain ⟨r, hr, hle⟩ := exists_le_interval_integral (α := α) hFc
    refine ⟨r, hr, ?_⟩
    have hr0 : 0 ≤ r := le_trans hα0.le hr.1
    have hFr : F r = gw a r * (u r ^ 2 + v r ^ 2) := by simp only [F, max_eq_left hr0]
    rw [← hFr]
    have hsub : Ioc α (α + 1) ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans hα0 ht.1
    have heqI : ∫ t in α..α + 1, F t = ∫ t in Ioc α (α + 1), gw a t * (u t ^ 2 + v t ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith only)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [F, max_eq_left (lt_trans hα0 ht.1).le]
    rw [heqI] at hle
    exact hle.trans (setIntegral_mono_set hIuv
      (Eventually.of_forall fun t => mul_nonneg (gw_pos a t).le (by positivity)) hsub.eventuallySubset)
  choose Rn hRn_mem hRn_le using hex
  have hRn_top : Tendsto Rn atTop atTop :=
    tendsto_atTop_mono (fun n => (hRn_mem n).1)
      (tendsto_atTop_add_const_left atTop x_h tendsto_natCast_atTop_atTop)
  have hRn_ge : ∀ n, x_h ≤ Rn n := fun n => by
    have h1 := (hRn_mem n).1; linarith only [h1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpt : ∀ n, |u (Rn n)| ≤ √M * expSq (a / 4) (Rn n) ∧ |v (Rn n)| ≤ √M * expSq (a / 4) (Rn n) := by
    intro n
    have h1 := hRn_le n
    have hcan : Real.exp (a * (Rn n) ^ 2 / 2) * gw a (Rn n) = 1 := by
      unfold gw; rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    have h2 : u (Rn n) ^ 2 + v (Rn n) ^ 2 ≤ M * Real.exp (a * (Rn n) ^ 2 / 2) := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a * (Rn n) ^ 2 / 2)).le
      rw [← mul_assoc, hcan, one_mul, mul_comm] at hm; exact hm
    have hsq : Real.exp (a * (Rn n) ^ 2 / 2) = expSq (a / 4) (Rn n) ^ 2 := by
      unfold expSq; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsq] at h2
    have hMsq : M * expSq (a / 4) (Rn n) ^ 2 = (√M * expSq (a / 4) (Rn n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM0]
    rw [hMsq] at h2
    refine ⟨?_, ?_⟩
    · have hu2 : |u (Rn n)| ^ 2 ≤ (√M * expSq (a / 4) (Rn n)) ^ 2 := by
        rw [sq_abs]; linarith only [h2, sq_nonneg (v (Rn n))]
      exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (Real.sqrt_nonneg M) (Real.exp_pos _).le) hu2
    · have hv2 : |v (Rn n)| ^ 2 ≤ (√M * expSq (a / 4) (Rn n)) ^ 2 := by
        rw [sq_abs]; linarith only [h2, sq_nonneg (u (Rn n))]
      exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (Real.sqrt_nonneg M) (Real.exp_pos _).le) hv2
  have hdom : Tendsto (fun n => √M * (expSq (a / 4) (Rn n) / expSq (3 * a / 8) (Rn n))) atTop (𝓝 0) := by
    have h := ((endpoint_ratio_tendsto ha).comp hRn_top).const_mul (√M)
    rwa [mul_zero] at h
  refine ⟨Rn, hRn_top, hRn_ge, ?_, ?_⟩
  · refine squeeze_zero (fun n => div_nonneg (abs_nonneg _) (Real.exp_pos _).le) (fun n => ?_) hdom
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hpt n).1 (Real.exp_pos _).le
  · refine squeeze_zero (fun n => div_nonneg (abs_nonneg _) (Real.exp_pos _).le) (fun n => ?_) hdom
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hpt n).2 (Real.exp_pos _).le

set_option maxHeartbeats 1200000 in
/-- **Step 3 (`centralenvv4:hotvalues`)**: infinite-interval cooperative comparison on `[x_h, ∞)`
with `B₁(x) = A (1 + x)^{5/4}` (`CentralEnv.hot_power_supersolution`) and `B₂(x) = C_v (1 + x)`. -/
lemma hot_forced_coop_at {a ν μ P Cq lam x_h M_Fu M_Fv H₂ : ℝ}
    {E F f f' u u' v v' Fu Fv : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (ha800 : 800 ≤ a) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hlam : |lam| ≤ 1)
    (hxh1 : 1 ≤ x_h) (hMFu0 : 0 ≤ M_Fu) (hMFv0 : 0 ≤ M_Fv)
    (hu1 : ∀ x > 0, HasDerivAt u (u' x) x)
    (hu2 : ∀ x > 0, HasDerivAt u' ((a * x * u' x + (E x + lam - μ) * u x + F x * v x - Fu x) / ν) x)
    (hv1 : ∀ x > 0, HasDerivAt v (v' x) x)
    (hv2 : ∀ x > 0, HasDerivAt v' (a * x * v' x + (lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x - Fv x) x)
    (hFu : ∀ x ≥ x_h, |Fu x| ≤ M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ))
    (hFv : ∀ x ≥ x_h, |Fv x| ≤ M_Fv * P ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ))
    (hr_small : 40 * P ^ 2 * f x_h ≤ 1)
    (hcross : 40 * P ^ 2 * (2 * |u x_h| + 2 * f x_h * (2 * |v x_h| + M_Fv + 1) +
      8 * M_Fu * P ^ (-H₂) / a + P ^ (-H₂)) ≤ 1)
    {Rn : ℕ → ℝ} (hRn : Tendsto Rn atTop atTop) (hRn_ge : ∀ n, x_h ≤ Rn n)
    (hlim_u : Tendsto (fun n => |u (Rn n)| / expSq (3 * a / 8) (Rn n)) atTop (𝓝 0))
    (hlim_v : Tendsto (fun n => |v (Rn n)| / expSq (3 * a / 8) (Rn n)) atTop (𝓝 0)) :
    let Cv : ℝ := 2 * |v x_h| + M_Fv + 1
    let A : ℝ := 2 * |u x_h| + 2 * f x_h * Cv + 8 * M_Fu * P ^ (-H₂) / a + P ^ (-H₂)
    ∀ x ≥ x_h, |u x| ≤ A * (1 + x) ^ (5 / 4 : ℝ) ∧ |v x| ≤ Cv * (1 + x) := by
  intro Cv A
  have ha0 : 0 < a := by linarith only [ha800]
  have hν0 : 0 < ν := by linarith only [H.hν1]
  have hν2 : ν ≤ 1 := H.hν2.le
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [H.hν1]
  have hPl : 160801 ≤ P := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith only [hPl]
  have hP1 : 1 ≤ P := by linarith only [hPl]
  have hfh0 : 0 < f x_h := (H.henv x_h (by linarith only [hxh1])).1
  have hCv1 : 1 ≤ Cv := by simp only [Cv]; linarith only [abs_nonneg (v x_h), hMFv0]
  have hCv0 : 0 < Cv := by linarith only [hCv1]
  have hA0 : 0 < A := by
    simp only [A]
    have : 0 < P ^ (-H₂) := Real.rpow_pos_of_pos hP0 _
    have : 0 ≤ 2 * f x_h * Cv := by positivity
    have : 0 ≤ 8 * M_Fu * P ^ (-H₂) / a := by positivity
    linarith only [abs_nonneg (u x_h), ‹0 < P ^ (-H₂)›, ‹0 ≤ 2 * f x_h * Cv›, ‹0 ≤ 8 * M_Fu * P ^ (-H₂) / a›]
  -- Profile power comparison `f x ≤ f x_h * (1 + x)^{1/4}` on `[x_h, ∞)`
  have htail := htail_comparison ha0 hν0 hμ0 (by linarith only [ha800, hμ1]) (by linarith only [hxh1] : 0 < x_h)
    (f := f) (f' := f') (f'' := fun x => (a * x * f' x - (μ - E x) * f x) / ν)
    (fun x hx => (H.hode x (by linarith only [hxh1, hx])).1)
    (fun x hx => (H.hode x (by linarith only [hxh1, hx])).2)
    (fun x _ => by field_simp [hν0.ne']; ring)
    (fun x hx => (H.hE x (by linarith only [hxh1, hx])).1)
    (fun x hx => (H.henv x (by linarith only [hxh1, hx])).1)
    ⟨f 0, 1, fun x hx => by
      have h1 := (H.henv x (by linarith only [hxh1, hx])).2
      have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hxh1, hx]) (by norm_num)
      rw [Real.rpow_one] at h2
      simpa [pow_one] using h1.trans (mul_le_mul_of_nonneg_left h2 (H.henv 0 le_rfl).1.le)⟩
  have hf_growth : ∀ x ≥ x_h, f x ≤ f x_h * (1 + x) ^ (1 / 4 : ℝ) := fun x hx => by
    have h1 := (htail.2 x hx).2
    have h2 : 1 ≤ x / x_h := (one_le_div (by linarith only [hxh1])).mpr hx
    have h3 : x / x_h ≤ 1 + x := by rw [div_le_iff₀ (by linarith only [hxh1])]; nlinarith only [hxh1, hx]
    have h4 : (x / x_h) ^ (μ / a) ≤ (x / x_h) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2 (by rw [div_le_iff₀ ha0]; linarith only [ha800, hμ1])
    have h5 : (x / x_h) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left (h4.trans h5) hfh0.le)
  -- Barriers `B₁ = A (1 + x)^{5/4}`, `B₂ = Cv (1 + x)`, `G_j = B_j * expSq (3 a / 8)`
  let tu : ℝ → ℝ := fun x => (1 + x) ^ (5 / 4 : ℝ)
  let tv : ℝ → ℝ := fun x => 1 + x
  let g : ℝ → ℝ := expSq (3 * a / 8)
  let B₁ : ℝ → ℝ := fun x => A * tu x
  let B₂ : ℝ → ℝ := fun x => Cv * tv x
  let G₁ : ℝ → ℝ := fun x => B₁ x * g x
  let G₂ : ℝ → ℝ := fun x => B₂ x * g x
  -- Derivatives on `Ioi 0`
  have htu1 : ∀ x > 0, HasDerivAt tu (5 / 4 * (1 + x) ^ (1 / 4 : ℝ)) x := fun x hx => by
    have h1x : 0 < 1 + x := by linarith only [hx]
    have h := ((hasDerivAt_id' x).const_add 1).rpow_const (p := (5 / 4 : ℝ)) (Or.inl h1x.ne')
    refine h.congr_deriv ?_; norm_num
  have htu2 : ∀ x > 0, HasDerivAt (deriv tu) (5 / 16 * (1 + x) ^ (-(3 / 4 : ℝ))) x := fun x hx => by
    have h1x : 0 < 1 + x := by linarith only [hx]
    have hev : deriv tu =ᶠ[𝓝 x] fun y => 5 / 4 * (1 + y) ^ (1 / 4 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy; exact (htu1 y hy).deriv
    have h := (((hasDerivAt_id' x).const_add 1).rpow_const (p := (1 / 4 : ℝ)) (Or.inl h1x.ne')).const_mul (5 / 4)
    refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
    have : (1 : ℝ) / 4 - 1 = -(3 / 4 : ℝ) := by norm_num
    rw [this]; ring
  have hB1_d : ∀ x > 0, HasDerivAt B₁ (A * (5 / 4 * (1 + x) ^ (1 / 4 : ℝ))) x :=
    fun x hx => (htu1 x hx).const_mul A
  have hB1_d2 : ∀ x > 0, HasDerivAt (deriv B₁) (A * (5 / 16 * (1 + x) ^ (-(3 / 4 : ℝ)))) x := fun x hx => by
    have hev : deriv B₁ =ᶠ[𝓝 x] fun y => A * deriv tu y := by
      filter_upwards [lt_mem_nhds hx] with y hy; rw [(hB1_d y hy).deriv, (htu1 y hy).deriv]
    exact ((htu2 x hx).const_mul A).congr_of_eventuallyEq hev
  have hB2_d : ∀ x, HasDerivAt B₂ Cv x := fun x => by
    simpa using ((hasDerivAt_id' x).const_add 1).const_mul Cv
  have hB2_d2 : ∀ x, HasDerivAt (deriv B₂) 0 x := fun x => by
    have hev : deriv B₂ = fun _ => Cv := funext fun y => (hB2_d y).deriv
    rw [hev]; exact hasDerivAt_const x Cv
  have hg1 : ∀ x, HasDerivAt g (3 * a / 4 * x * g x) x := fun x =>
    (hasDerivAt_expSq (3 * a / 8) x).congr_deriv (by ring)
  have hg2 : ∀ x, HasDerivAt (deriv g) ((3 * a / 4 + (3 * a / 4) ^ 2 * x ^ 2) * g x) x := fun x =>
    (hasDerivAt_deriv_expSq (3 * a / 8) x).congr_deriv (by ring)
  have hG1_d : ∀ x > 0, HasDerivAt G₁ (deriv B₁ x * g x + B₁ x * (3 * a / 4 * x * g x)) x := fun x hx => by
    rw [(hB1_d x hx).deriv]; exact (hB1_d x hx).mul (hg1 x)
  have hG1_d2 : ∀ x > 0, HasDerivAt (deriv G₁)
      (deriv (deriv B₁) x * g x + 2 * deriv B₁ x * (3 * a / 4 * x * g x) +
        B₁ x * ((3 * a / 4 + (3 * a / 4) ^ 2 * x ^ 2) * g x)) x := fun x hx => by
    have hev : deriv G₁ =ᶠ[𝓝 x] fun y => deriv B₁ y * g y + B₁ y * deriv g y := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [(hG1_d y hy).deriv, (hg1 y).deriv]
    have hd := ((hB1_d2 x hx).mul (hg1 x)).add ((hB1_d x hx).mul (hg2 x))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [(hB1_d x hx).deriv, (hB1_d2 x hx).deriv, (hg1 x).deriv]; ring
  have hG2_d : ∀ x, HasDerivAt G₂ (Cv * g x + B₂ x * (3 * a / 4 * x * g x)) x :=
    fun x => (hB2_d x).mul (hg1 x)
  have hG2_d2 : ∀ x, HasDerivAt (deriv G₂)
      (2 * Cv * (3 * a / 4 * x * g x) + B₂ x * ((3 * a / 4 + (3 * a / 4) ^ 2 * x ^ 2) * g x)) x := fun x => by
    have hev : deriv G₂ = fun y => Cv * g y + B₂ y * deriv g y :=
      funext fun y => by rw [(hG2_d y).deriv, (hg1 y).deriv]
    rw [hev]
    refine (((hg1 x).const_mul Cv).add ((hB2_d x).mul (hg2 x))).congr_deriv ?_
    rw [(hg1 x).deriv]; ring
  -- Strict supersolution inequalities for `B₁, B₂` on `Ioi x_h`
  have hMB1 : ∀ x ∈ Ioi x_h, deriv (deriv B₁) x + -(a * x / ν) * deriv B₁ x -
      (E x + lam - μ) / ν * B₁ x + E x * f x / ν * B₂ x +
      (M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ)) / ν < 0 := by
    intro x hx
    have hx1 : 1 ≤ x := hxh1.trans hx.le
    have hx0 : 0 < x := by linarith only [hx1]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    rw [(hB1_d2 x hx0).deriv, (hB1_d x hx0).deriv]
    have hsup := hot_power_supersolution hx1 hν2 (by linarith only [ha800] : 2 ≤ a)
    have htu0 : 0 < tu x := Real.rpow_pos_of_pos (by linarith only [hx0]) _
    have h12_54 : (1 + x) ^ (1 / 2 : ℝ) ≤ tu x :=
      Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
    have htu_split : (1 + x) ^ (1 / 4 : ℝ) * (1 + x) = tu x := by
      show (1 + x) ^ (1 / 4 : ℝ) * (1 + x) = (1 + x) ^ (5 / 4 : ℝ)
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add (by linarith only [hx0]), Real.rpow_one]
    have hcross1 : E x * f x * B₂ x ≤ (1 / 2 : ℝ) * E x * B₁ x := by
      have hf1 := hf_growth x hx.le
      have hA_ge : 2 * f x_h * Cv ≤ A := by
        simp only [A]
        have : 0 ≤ 8 * M_Fu * P ^ (-H₂) / a := by positivity
        have : 0 ≤ P ^ (-H₂) := Real.rpow_nonneg hP0.le _
        linarith only [abs_nonneg (u x_h), ‹0 ≤ 8 * M_Fu * P ^ (-H₂) / a›, ‹0 ≤ P ^ (-H₂)›]
      calc E x * f x * B₂ x = E x * f x * (Cv * (1 + x)) := rfl
        _ ≤ E x * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) * (Cv * (1 + x)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf1 (H.hE x hx0.le).1) (by positivity)
        _ = (f x_h * Cv) * E x * ((1 + x) ^ (1 / 4 : ℝ) * (1 + x)) := by ring
        _ = (f x_h * Cv) * E x * tu x := by rw [htu_split]
        _ ≤ (A / 2) * E x * tu x := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hA_ge])
              (H.hE x hx0.le).1) htu0.le
        _ = 1 / 2 * E x * B₁ x := by simp only [B₁]; ring
    have hFu1 : M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ) ≤ (a / 8) * B₁ x := by
      have hA_ge : 8 * M_Fu * P ^ (-H₂) / a ≤ A := by
        simp only [A]
        have : 0 ≤ 2 * f x_h * Cv := by positivity
        have : 0 ≤ P ^ (-H₂) := Real.rpow_nonneg hP0.le _
        linarith only [abs_nonneg (u x_h), ‹0 ≤ 2 * f x_h * Cv›, ‹0 ≤ P ^ (-H₂)›]
      have h1 : M_Fu * P ^ (-H₂) ≤ a / 8 * A := by
        have hm := mul_le_mul_of_nonneg_left hA_ge (by positivity : 0 ≤ a / 8)
        have he : a / 8 * (8 * M_Fu * P ^ (-H₂) / a) = M_Fu * P ^ (-H₂) := by field_simp [ha0.ne']
        linarith only [hm, he]
      calc M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ)
          ≤ (a / 8 * A) * tu x := mul_le_mul h1 h12_54 (Real.rpow_nonneg (by linarith only [hx0]) _) (by positivity)
        _ = a / 8 * B₁ x := by simp only [B₁]; ring
    have hpos : 0 < (-ν) * (A * (5 / 16 * (1 + x) ^ (-(3 / 4 : ℝ))) +
        -(a * x / ν) * (A * (5 / 4 * (1 + x) ^ (1 / 4 : ℝ))) -
        (E x + lam - μ) / ν * B₁ x + E x * f x / ν * B₂ x +
        (M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ)) / ν) := by
      have halg : (-ν) * (A * (5 / 16 * (1 + x) ^ (-(3 / 4 : ℝ))) +
          -(a * x / ν) * (A * (5 / 4 * (1 + x) ^ (1 / 4 : ℝ))) -
          (E x + lam - μ) / ν * B₁ x + E x * f x / ν * B₂ x +
          (M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ)) / ν) =
          A * (-(ν * (5 / 16 * (1 + x) ^ (-(3 / 4 : ℝ)))) + a * x * (5 / 4 * (1 + x) ^ (1 / 4 : ℝ))) +
          (E x + lam - μ) * B₁ x - E x * f x * B₂ x - M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ) := by
        field_simp [hν0.ne']; ring
      rw [halg]
      have h1 : a / 2 * B₁ x ≤ A * (-(ν * (5 / 16 * (1 + x) ^ (-(3 / 4 : ℝ)))) +
          a * x * (5 / 4 * (1 + x) ^ (1 / 4 : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hsup hA0.le
        simp only [B₁, tu]; linarith only [this]
      have hB1p : 0 < B₁ x := mul_pos hA0 htu0
      have hlm : -(a / 4) * B₁ x ≤ (lam - μ) * B₁ x :=
        mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hlam).1, hμ1, ha800]) hB1p.le
      have hE0 : 0 ≤ E x * B₁ x := mul_nonneg (H.hE x hx0.le).1 hB1p.le
      have hrem : 0 < a / 8 * B₁ x := by positivity
      linarith only [h1, hlm, hcross1, hFu1, hE0, hrem]
    nlinarith only [hpos, hν0]
  have hMB2 : ∀ x ∈ Ioi x_h, deriv (deriv B₂) x + -(a * x) * deriv B₂ x -
      (lam - ν⁻¹ * F x) * B₂ x + ν⁻¹ * E x * B₁ x + M_Fv * P ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) < 0 := by
    intro x hx
    have hx1 : 1 ≤ x := hxh1.trans hx.le
    have hx0 : 0 < x := by linarith only [hx1]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    rw [(hB2_d2 x).deriv, (hB2_d x).deriv]
    have hr_le1 : ν⁻¹ * F x ≤ 1 := by
      rw [H.hF x hx0.le]
      have hEx := directHyp_E_tail H hx1
      have hfg := hf_growth x hx.le
      have h14_2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
        calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
          _ = (1 + x) ^ 2 := by exact_mod_cast Real.rpow_natCast (1 + x) 2
      have hEf : E x * f x ≤ 20 * P ^ 2 * f x_h := by
        have h1 : E x * f x ≤ (20 * P ^ 2 / (1 + x) ^ 2) * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hEx hfg (H.henv x hx0.le).1.le (by positivity)
        have h2 : (20 * P ^ 2 / (1 + x) ^ 2) * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) ≤ 20 * P ^ 2 * f x_h := by
          rw [show 20 * P ^ 2 / (1 + x) ^ 2 * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) =
              20 * P ^ 2 * f x_h * ((1 + x) ^ (1 / 4 : ℝ) / (1 + x) ^ 2) by ring]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h14_2)
        exact h1.trans h2
      calc ν⁻¹ * (E x * f x) ≤ 2 * (20 * P ^ 2 * f x_h) :=
            mul_le_mul hνi_le2 hEf (mul_nonneg (H.hE x hx0.le).1 (H.henv x hx0.le).1.le) (by norm_num)
        _ = 40 * P ^ 2 * f x_h := by ring
        _ ≤ 1 := hr_small
    have hcross2 : ν⁻¹ * E x * B₁ x ≤ 1 + x := by
      have hEx := directHyp_E_tail H hx1
      have h54_2 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
        calc (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
          _ = (1 + x) ^ 2 := by exact_mod_cast Real.rpow_natCast (1 + x) 2
      have hE_tu : E x * tu x ≤ 20 * P ^ 2 := by
        calc E x * tu x ≤ (20 * P ^ 2 / (1 + x) ^ 2) * (1 + x) ^ 2 :=
              mul_le_mul hEx h54_2 (Real.rpow_nonneg (by linarith only [hx0]) _) (by positivity)
          _ = 20 * P ^ 2 := div_mul_cancel₀ _ (by positivity)
      have h1 : ν⁻¹ * E x * B₁ x ≤ 40 * P ^ 2 * A := by
        calc ν⁻¹ * E x * B₁ x = ν⁻¹ * (E x * tu x) * A := by simp only [B₁]; ring
          _ ≤ 2 * (20 * P ^ 2) * A :=
              mul_le_mul_of_nonneg_right (mul_le_mul hνi_le2 hE_tu (mul_nonneg (H.hE x hx0.le).1
                (Real.rpow_nonneg (by linarith only [hx0]) _)) (by norm_num)) hA0.le
          _ = 40 * P ^ 2 * A := by ring
      exact h1.trans (hcross.trans h1x)
    have hFv2 : M_Fv * P ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ≤ Cv * (1 + x) := by
      have hP_le1 : P ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
      have h12_1 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hMFv_Cv : M_Fv ≤ Cv := by simp only [Cv]; linarith only [abs_nonneg (v x_h)]
      calc M_Fv * P ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)
          ≤ M_Fv * 1 * (1 + x) := mul_le_mul (mul_le_mul_of_nonneg_left hP_le1 hMFv0) h12_1
              (Real.rpow_nonneg (by linarith only [hx0]) _) (by linarith only [hMFv0])
        _ = M_Fv * (1 + x) := by ring
        _ ≤ Cv * (1 + x) := mul_le_mul_of_nonneg_right hMFv_Cv (by linarith only [hx0])
    have hax : a / 2 * (1 + x) ≤ a * x := by nlinarith only [ha0, hx1]
    have hdrift : a / 2 * (Cv * (1 + x)) ≤ a * x * Cv := by nlinarith only [hax, hCv0]
    have hlm : (-2) * (Cv * (1 + x)) ≤ (lam - ν⁻¹ * F x) * (Cv * (1 + x)) :=
      mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hlam).1, hr_le1]) (by positivity)
    have h1x_Cv : 1 + x ≤ Cv * (1 + x) := le_mul_of_one_le_left (by linarith only [hx0]) hCv1
    have hpos : 0 < (a / 2 - 4) * (Cv * (1 + x)) := mul_pos (by linarith only [ha800]) (by positivity)
    simp only [B₂, tv]
    linarith only [hdrift, hlm, hcross2, hFv2, h1x_Cv, hpos]
  -- Homogeneous growth supersolutions `G₁, G₂` on `Ioi x_h`
  have hextra_gauss : ∀ {d x B B' : ℝ}, 1 / 2 ≤ d → d ≤ 1 → 1 ≤ x → 0 < B → 0 ≤ B' →
      B' ≤ 5 / 8 * B →
      2 * B' * (3 * a / 4 * x) + B * (3 * a / 4 + (3 * a / 4) ^ 2 * x ^ 2) -
        (a * x / d) * (B * (3 * a / 4 * x)) ≤ 0 := by
    intro d x B B' hd1 hd2 hx1 hB0 hB'0 hB'le
    have hd0 : 0 < d := by linarith only [hd1]
    have h1 : 2 * B' * (3 * a / 4 * x) ≤ 15 / 16 * a * x * B := by
      have := mul_le_mul_of_nonneg_right hB'le (by positivity : 0 ≤ 2 * (3 * a / 4 * x))
      linarith only [this]
    have h2 : a * x * (3 * a / 4 * x) ≤ a * x / d * (3 * a / 4 * x) := by
      have hax0 : 0 ≤ a * x := by nlinarith only [ha0, hx1]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hd0).mpr (by nlinarith only [hd2, hax0])) (by positivity)
    have h3 : (a * x * (3 * a / 4 * x)) * B ≤ (a * x / d) * (B * (3 * a / 4 * x)) := by
      have := mul_le_mul_of_nonneg_right h2 hB0.le; linarith only [this]
    have hx_le : x ≤ x ^ 2 := by nlinarith only [hx1]
    have h1_le : 1 ≤ x ^ 2 := by nlinarith only [hx1]
    have hbr : (15 / 16 * a * x + 3 * a / 4 - 3 / 16 * a ^ 2 * x ^ 2) * B ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ hB0.le
      have ha2 : 800 * a * x ^ 2 ≤ a ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [ha800]) (sq_nonneg x)
      have hax : a * x ≤ a * x ^ 2 := mul_le_mul_of_nonneg_left hx_le ha0.le
      have ha1 : a ≤ a * x ^ 2 := le_mul_of_one_le_right ha0.le h1_le
      have hax2 : 0 ≤ a * x ^ 2 := mul_nonneg ha0.le (sq_nonneg x)
      linarith only [ha2, hax, ha1, hax2]
    linarith only [h1, h3, hbr]
  have hMG1 : ∀ x ∈ Ioi x_h, deriv (deriv G₁) x + -(a * x / ν) * deriv G₁ x -
      (E x + lam - μ) / ν * G₁ x + E x * f x / ν * G₂ x ≤ 0 := by
    intro x hx
    have hx1 : 1 ≤ x := hxh1.trans hx.le
    have hx0 : 0 < x := by linarith only [hx1]
    rw [(hG1_d2 x hx0).deriv, (hG1_d x hx0).deriv]
    have hB1_pos : 0 < B₁ x := mul_pos hA0 (Real.rpow_pos_of_pos (by linarith only [hx0]) _)
    have hB1'_le : deriv B₁ x ≤ 5 / 8 * B₁ x := by
      rw [(hB1_d x hx0).deriv]
      have htu_s : (1 + x) ^ (1 / 4 : ℝ) * (1 + x) = tu x := by
        show (1 + x) ^ (1 / 4 : ℝ) * (1 + x) = (1 + x) ^ (5 / 4 : ℝ)
        rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add (by linarith only [hx0]), Real.rpow_one]
      have h2x : 2 ≤ 1 + x := by linarith only [hx1]
      have h1 : 5 / 4 * (1 + x) ^ (1 / 4 : ℝ) * 2 ≤ 5 / 4 * ((1 + x) ^ (1 / 4 : ℝ) * (1 + x)) := by
        have : 0 ≤ (1 + x) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith only [hx0]) _
        nlinarith only [h2x, this]
      rw [htu_s] at h1
      simp only [B₁]; nlinarith only [h1, hA0]
    have hB1'_0 : 0 ≤ deriv B₁ x := by rw [(hB1_d x hx0).deriv]; positivity
    have hex := hextra_gauss H.hν1 hν2 hx1 hB1_pos hB1'_0 hB1'_le
    have hMB := hMB1 x hx
    have hF0 : 0 ≤ M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ) / ν := by positivity
    have hMB' : deriv (deriv B₁) x + -(a * x / ν) * deriv B₁ x -
        (E x + lam - μ) / ν * B₁ x + E x * f x / ν * B₂ x ≤ 0 := by linarith only [hMB, hF0]
    have halg : (deriv (deriv B₁) x * g x + 2 * deriv B₁ x * (3 * a / 4 * x * g x) +
        B₁ x * ((3 * a / 4 + (3 * a / 4) ^ 2 * x ^ 2) * g x)) +
        -(a * x / ν) * (deriv B₁ x * g x + B₁ x * (3 * a / 4 * x * g x)) -
        (E x + lam - μ) / ν * G₁ x + E x * f x / ν * G₂ x =
        g x * ((deriv (deriv B₁) x + -(a * x / ν) * deriv B₁ x - (E x + lam - μ) / ν * B₁ x +
          E x * f x / ν * B₂ x) +
          (2 * deriv B₁ x * (3 * a / 4 * x) + B₁ x * (3 * a / 4 + (3 * a / 4) ^ 2 * x ^ 2) -
            a * x / ν * (B₁ x * (3 * a / 4 * x)))) := by simp only [G₁, G₂]; ring
    rw [halg]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (add_nonpos hMB' hex)
  have hMG2 : ∀ x ∈ Ioi x_h, deriv (deriv G₂) x + -(a * x) * deriv G₂ x -
      (lam - ν⁻¹ * F x) * G₂ x + ν⁻¹ * E x * G₁ x ≤ 0 := by
    intro x hx
    have hx1 : 1 ≤ x := hxh1.trans hx.le
    have hx0 : 0 < x := by linarith only [hx1]
    rw [(hG2_d2 x).deriv, (hG2_d x).deriv]
    have hB2_pos : 0 < B₂ x := mul_pos hCv0 (by linarith only [hx0])
    have hB2'_le : Cv ≤ 5 / 8 * B₂ x := by simp only [B₂, tv]; nlinarith only [hCv0, hx1]
    have hex := hextra_gauss (d := 1) (by norm_num) le_rfl hx1 hB2_pos hCv0.le hB2'_le
    rw [div_one] at hex
    have hMB := hMB2 x hx
    rw [(hB2_d2 x).deriv, (hB2_d x).deriv] at hMB
    have hF0 : 0 ≤ M_Fv * P ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by positivity
    have hMB' : 0 + -(a * x) * Cv - (lam - ν⁻¹ * F x) * B₂ x + ν⁻¹ * E x * B₁ x ≤ 0 := by
      linarith only [hMB, hF0]
    have halg : (2 * Cv * (3 * a / 4 * x * g x) + B₂ x * ((3 * a / 4 + (3 * a / 4) ^ 2 * x ^ 2) * g x)) +
        -(a * x) * (Cv * g x + B₂ x * (3 * a / 4 * x * g x)) -
        (lam - ν⁻¹ * F x) * G₂ x + ν⁻¹ * E x * G₁ x =
        g x * ((0 + -(a * x) * Cv - (lam - ν⁻¹ * F x) * B₂ x + ν⁻¹ * E x * B₁ x) +
          (2 * Cv * (3 * a / 4 * x) + B₂ x * (3 * a / 4 + (3 * a / 4) ^ 2 * x ^ 2) -
            a * x * (B₂ x * (3 * a / 4 * x)))) := by simp only [G₁, G₂]; ring
    rw [halg]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (add_nonpos hMB' hex)
  -- Endpoint limits `|u(Rn)| / G₁(Rn) → 0`, `|v(Rn)| / G₂(Rn) → 0`
  have hlim1 : Tendsto (fun n => |u (Rn n)| / G₁ (Rn n)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n => A⁻¹ * (|u (Rn n)| / g (Rn n))) atTop (𝓝 0) := by
      have := hlim_u.const_mul A⁻¹; rwa [mul_zero] at this
    refine squeeze_zero (fun n => div_nonneg (abs_nonneg _)
      (mul_pos (mul_pos hA0 (Real.rpow_pos_of_pos (by linarith only [hxh1, hRn_ge n]) _)) (Real.exp_pos _)).le)
      (fun n => ?_) hdom
    have htu1 : 1 ≤ tu (Rn n) := Real.one_le_rpow (by linarith only [hxh1, hRn_ge n]) (by norm_num)
    have hAG : A * g (Rn n) ≤ G₁ (Rn n) := by
      simp only [G₁, B₁]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA0.le htu1) (Real.exp_pos _).le
    calc |u (Rn n)| / G₁ (Rn n) ≤ |u (Rn n)| / (A * g (Rn n)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hA0 (Real.exp_pos _)) hAG
      _ = A⁻¹ * (|u (Rn n)| / g (Rn n)) := by rw [div_mul_eq_div_div]; simp only [div_eq_mul_inv]; ring
  have hlim2 : Tendsto (fun n => |v (Rn n)| / G₂ (Rn n)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n => Cv⁻¹ * (|v (Rn n)| / g (Rn n))) atTop (𝓝 0) := by
      have := hlim_v.const_mul Cv⁻¹; rwa [mul_zero] at this
    refine squeeze_zero (fun n => div_nonneg (abs_nonneg _)
      (mul_pos (mul_pos hCv0 (by linarith only [hxh1, hRn_ge n])) (Real.exp_pos _)).le)
      (fun n => ?_) hdom
    have htv1 : 1 ≤ tv (Rn n) := by simp only [tv]; linarith only [hxh1, hRn_ge n]
    have hCG : Cv * g (Rn n) ≤ G₂ (Rn n) := by
      simp only [G₂, B₂]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCv0.le htv1) (Real.exp_pos _).le
    calc |v (Rn n)| / G₂ (Rn n) ≤ |v (Rn n)| / (Cv * g (Rn n)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hCv0 (Real.exp_pos _)) hCG
      _ = Cv⁻¹ * (|v (Rn n)| / g (Rn n)) := by rw [div_mul_eq_div_div]; simp only [div_eq_mul_inv]; ring
  -- Apply `forced_coop_envelope_halfline` on `[x_h, ∞)`
  refine forced_coop_envelope_halfline (R := x_h) (U := Ioi 0)
    (b₁ := fun x => -(a * x / ν)) (b₂ := fun x => -(a * x))
    (c₁ := fun x => (E x + lam - μ) / ν) (c₂ := fun x => lam - ν⁻¹ * F x)
    (e₁ := fun x => -(F x / ν)) (e₂ := fun x => ν⁻¹ * E x)
    (d₁ := fun x => E x * f x / ν) (d₂ := fun x => ν⁻¹ * E x)
    (f₁ := fun x => -(Fu x / ν)) (f₂ := fun x => -(Fv x))
    (F₁ := fun x => M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ) / ν)
    (F₂ := fun x => M_Fv * P ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ))
    (B₁ := B₁) (B₂ := B₂) (G₁ := G₁) (G₂ := G₂)
    isOpen_Ioi (fun x hx => lt_of_lt_of_le zero_lt_one (hxh1.trans hx))
    (fun x hx => (hu1 x hx).differentiableAt)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hxh1.trans hx.le)
      have hev : deriv u =ᶠ[𝓝 x] u' := by filter_upwards [lt_mem_nhds hx0] with t ht; exact (hu1 t ht).deriv
      exact (hu2 x hx0).differentiableAt.congr_of_eventuallyEq hev)
    (fun x hx => (hv1 x hx).differentiableAt)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hxh1.trans hx.le)
      have hev : deriv v =ᶠ[𝓝 x] v' := by filter_upwards [lt_mem_nhds hx0] with t ht; exact (hv1 t ht).deriv
      exact (hv2 x hx0).differentiableAt.congr_of_eventuallyEq hev)
    (fun x hx => (hB1_d x hx).differentiableAt) (fun x hx => (hB1_d2 x (by linarith only [hxh1, mem_Ioi.mp hx])).differentiableAt)
    (fun x _ => (hB2_d x).differentiableAt) (fun x _ => (hB2_d2 x).differentiableAt)
    (fun x hx => (hG1_d x hx).differentiableAt) (fun x hx => (hG1_d2 x (by linarith only [hxh1, mem_Ioi.mp hx])).differentiableAt)
    (fun x _ => (hG2_d x).differentiableAt) (fun x _ => (hG2_d2 x).differentiableAt)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hxh1.trans hx.le)
      have hev : deriv u =ᶠ[𝓝 x] u' := by filter_upwards [lt_mem_nhds hx0] with t ht; exact (hu1 t ht).deriv
      rw [hev.deriv_eq, (hu2 x hx0).deriv, (hu1 x hx0).deriv]; ring)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hxh1.trans hx.le)
      have hev : deriv v =ᶠ[𝓝 x] v' := by filter_upwards [lt_mem_nhds hx0] with t ht; exact (hv1 t ht).deriv
      rw [hev.deriv_eq, (hv2 x hx0).deriv, (hv1 x hx0).deriv]; ring)
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hxh1.trans hx.le)
      rw [abs_neg, H.hF x hx0.le, abs_of_nonneg (div_nonneg (mul_nonneg (H.hE x hx0.le).1 (H.henv x hx0.le).1.le) hν0.le)])
    (fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hxh1.trans hx.le)
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (H.hE x hx0.le).1)])
    (fun x hx => by
      rw [abs_neg, abs_div, abs_of_pos hν0]
      exact div_le_div_of_nonneg_right (hFu x hx.le) hν0.le)
    (fun x hx => by rw [abs_neg]; exact hFv x hx.le)
    (fun x hx => mul_pos hA0 (Real.rpow_pos_of_pos (by linarith only [hxh1, mem_Ici.mp hx]) _))
    (fun x hx => mul_pos hCv0 (by linarith only [hxh1, mem_Ici.mp hx]))
    (fun x hx => mul_pos (mul_pos hA0 (Real.rpow_pos_of_pos (by linarith only [hxh1, mem_Ici.mp hx]) _)) (Real.exp_pos _))
    (fun x hx => mul_pos (mul_pos hCv0 (by linarith only [hxh1, mem_Ici.mp hx])) (Real.exp_pos _))
    hMB1 hMB2 hMG1 hMG2
    (by
      have h1 : 1 ≤ tu x_h := Real.one_le_rpow (by linarith only [hxh1]) (by norm_num)
      have h2 : |u x_h| ≤ A := by
        simp only [A]
        have : 0 ≤ 2 * f x_h * Cv := by positivity
        have : 0 ≤ 8 * M_Fu * P ^ (-H₂) / a := by positivity
        have : 0 ≤ P ^ (-H₂) := Real.rpow_nonneg hP0.le _
        linarith only [abs_nonneg (u x_h), ‹0 ≤ 2 * f x_h * Cv›, ‹0 ≤ 8 * M_Fu * P ^ (-H₂) / a›, ‹0 ≤ P ^ (-H₂)›]
      exact h2.trans (le_mul_of_one_le_right hA0.le h1))
    (by
      have h1 : 1 ≤ tv x_h := by simp only [tv]; linarith only [hxh1]
      have h2 : |v x_h| ≤ Cv := by simp only [Cv]; linarith only [abs_nonneg (v x_h), hMFv0]
      exact h2.trans (le_mul_of_one_le_right hCv0.le h1))
    hRn hlim1 hlim2

/-! ### Section 4: Zero-flux representation for polynomial growth `≤ C (1 + x)^2` and hot derivatives -/

/-- No function with `|w(x)| ≤ C (1 + x)^2` can have `w'(x) ≥ c x^4` (`c > 0`) on `[X, ∞)`. -/
private lemma quartic_vs_quad {w w' : ℝ → ℝ} {X c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hX : 1 ≤ X)
    (hd : ∀ x ≥ X, HasDerivAt w (w' x) x) (hlo : ∀ x ≥ X, c * x ^ 4 ≤ w' x)
    (hbd : ∀ x ≥ X, |w x| ≤ C * (1 + x) ^ 2) : False := by
  let T : ℝ := max (X + 1) (2 * X + 20 * (C + |w X| + 1) / c + 10)
  have hXT : X ≤ T := by
    have : X + 1 ≤ T := le_max_left _ _; linarith only [this]
  have hT_big : 2 * X + 20 * (C + |w X| + 1) / c + 10 ≤ T := le_max_right _ _
  have hT1 : 1 ≤ T := hX.trans hXT
  have hT0 : 0 < T := by linarith only [hT1]
  have hsub := sub_le_sub_of_hasDerivAt_le (φ := fun x => c / 5 * x ^ 5) (φ' := fun x => c * x ^ 4)
    (ψ := w) (ψ' := w') hXT
    (fun x _ => by
      have h := (hasDerivAt_pow 5 x).const_mul (c / 5)
      refine h.congr_deriv ?_; push_cast; ring)
    (fun x hx => hd x hx.1)
    (fun x hx => hlo x hx.1)
  have hT5_lo : T ^ 5 - X ^ 5 ≥ (1 / 2 : ℝ) * T ^ 5 := by
    have h2X : 2 * X ≤ T := by
      have : 0 ≤ 20 * (C + |w X| + 1) / c := by positivity
      linarith only [hT_big, this]
    have hX5 : X ^ 5 ≤ (T / 2) ^ 5 := pow_le_pow_left₀ (by linarith only [hX]) (by linarith only [h2X]) 5
    have h32 : (T / 2) ^ 5 = T ^ 5 / 32 := by ring
    have hT5p : 0 ≤ T ^ 5 := by positivity
    linarith only [hX5, h32, hT5p]
  have hw_lo : c / 10 * T ^ 5 - |w X| ≤ w T := by
    have h1 : c / 5 * (T ^ 5 - X ^ 5) ≤ w T - w X := by linarith only [hsub]
    have h2 : c / 10 * T ^ 5 ≤ c / 5 * (T ^ 5 - X ^ 5) := by nlinarith only [hT5_lo, hc]
    linarith only [h1, h2, neg_abs_le (w X)]
  have hw_hi : w T ≤ 4 * C * T ^ 2 := by
    have h1 := (abs_le.mp (hbd T hXT)).2
    have h1T : (1 + T) ^ 2 ≤ 4 * T ^ 2 := by nlinarith only [hT1]
    have h2 := mul_le_mul_of_nonneg_left h1T hC
    linarith only [h1, h2]
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
  -- Since `T ≥ 10`, `T^3 ≥ 10 * T`, so `c / 10 * T^5 ≥ 20 * (C + |w X| + 1) * T^2`!
  have hT3_10 : 10 * (20 * (C + |w X| + 1) / c) ≤ T ^ 3 := by
    have h1 : 20 * (C + |w X| + 1) / c ≤ T := by linarith only [hT_big, hX]
    have h10 : 10 ≤ T ^ 2 := by
      have : 10 ≤ T := by
        have : 0 ≤ 20 * (C + |w X| + 1) / c := by positivity
        linarith only [hT_big, hX, this]
      nlinarith only [this]
    calc 10 * (20 * (C + |w X| + 1) / c) ≤ T ^ 2 * T :=
          mul_le_mul h10 h1 (by positivity) (by positivity)
      _ = T ^ 3 := by ring
  have hT5_big : 20 * (C + |w X| + 1) * T ^ 2 ≤ c / 10 * T ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hT3_10 (by positivity : 0 ≤ c / 10)
    have he : c / 10 * (10 * (20 * (C + |w X| + 1) / c)) = 20 * (C + |w X| + 1) := by field_simp [hc.ne']
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg T)
    have he2 : c / 10 * T ^ 3 * T ^ 2 = c / 10 * T ^ 5 := by ring
    linarith only [h2, he2]
  nlinarith only [hw_lo, hw_hi, hT5_big, hT2, hC, abs_nonneg (w X)]

/-- **Zero-flux representation for polynomial growth `|w(x)| ≤ C (1 + x)^2`**:
if `w'' - d x w' = g` on `[R, ∞)` (`d > 0`, `R ≥ 1`) with `|w(x)| ≤ C (1 + x)^2` and
`|g(x)| ≤ K (1 + x)^q` (`q ≥ 0`), then `gw d x * w'(x) = -∫_x^∞ gw d y * g(y) dy` for all `x ≥ R`. -/
lemma zero_flux_repr_of_poly2_ode {d R C K q : ℝ} {w w' g : ℝ → ℝ}
    (hd : 0 < d) (hR : 1 ≤ R) (hC : 0 ≤ C) (_hK : 0 ≤ K) (hq : 0 ≤ q)
    (hw1 : ∀ x ≥ R, HasDerivAt w (w' x) x)
    (hw2 : ∀ x ≥ R, HasDerivAt w' (d * x * w' x + g x) x)
    (hgc : ContinuousOn g (Ici R))
    (hwb : ∀ x ≥ R, |w x| ≤ C * (1 + x) ^ 2)
    (hgb : ∀ x ≥ R, |g x| ≤ K * (1 + x) ^ q) :
    Tendsto (fun x => gw d x * w' x) atTop (𝓝 0) ∧
    ∀ x ≥ R, IntegrableOn (fun y => gw d y * g y) (Ioi x) ∧
      gw d x * w' x = -∫ y in Ioi x, gw d y * g y := by
  have hF' : ∀ x ≥ R, HasDerivAt (fun t => gw d t * w' t) (gw d x * g x) x := fun x hx =>
    ((hasDerivAt_gw d x).mul (hw2 x hx)).congr_deriv (by ring)
  have hint_R : IntegrableOn (fun y => gw d y * g y) (Ioi R) := by
    have hI : IntegrableOn (fun y : ℝ => (1 + y) ^ q * gw d y) (Ioi R) :=
      (integrableOn_poly_gw' hq hd).mono_set (Ioi_subset_Ioi (by linarith only [hR]))
    refine Integrable.mono' (hI.const_mul K) ?_ ?_
    · exact ((continuous_gw d).continuousOn.mul (hgc.mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos d y)]
      calc gw d y * |g y| ≤ gw d y * (K * (1 + y) ^ q) :=
            mul_le_mul_of_nonneg_left (hgb y hy.le) (gw_pos d y).le
        _ = K * ((1 + y) ^ q * gw d y) := by ring
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun x hx => hF' x (le_of_lt hx)) hint_R
  let ℓ := limUnder atTop (fun x => gw d x * w' x)
  have hgw_inv : ∀ x, d ^ 2 / 8 * x ^ 4 ≤ (gw d x)⁻¹ := fun x => by
    unfold gw
    rw [← Real.exp_neg, neg_div, neg_neg]
    have h2 := Real.pow_div_factorial_le_exp (d * x ^ 2 / 2) (by positivity) 2
    have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf2] at h2
    have he : (d * x ^ 2 / 2) ^ 2 / 2 = d ^ 2 / 8 * x ^ 4 := by ring
    linarith only [h2, he]
  have hℓ0 : ℓ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by linarith only [hneg] : ℓ < ℓ / 2)))
      let X := max X₀ R
      refine quartic_vs_quad (w := fun x => -w x) (w' := fun x => -w' x) (X := X)
        (c := -(ℓ / 2) * (d ^ 2 / 8)) (C := C) (mul_pos (by linarith only [hneg]) (by positivity)) hC (le_trans hR (le_max_right _ _))
        (fun x hx => (hw1 x (le_trans (le_max_right _ _) hx)).neg) ?_ ?_
      · intro x hx
        have h1 : gw d x * w' x < ℓ / 2 := hX₀ x (le_trans (le_max_left _ _) hx)
        have h2 : -(ℓ / 2) * (gw d x)⁻¹ < -w' x := by
          have hg0 := gw_pos d x
          have hm := mul_lt_mul_of_pos_right (show -(ℓ / 2) < -(gw d x * w' x) by linarith only [h1]) (inv_pos.mpr hg0)
          have he : -(gw d x * w' x) * (gw d x)⁻¹ = -w' x := by field_simp [hg0.ne']
          linarith only [hm, he]
        have h3 : -(ℓ / 2) * (d ^ 2 / 8 * x ^ 4) ≤ -(ℓ / 2) * (gw d x)⁻¹ :=
          mul_le_mul_of_nonneg_left (hgw_inv x) (by linarith only [hneg])
        linarith only [h2, h3]
      · intro x hx; show |-w x| ≤ C * (1 + x) ^ 2; rw [abs_neg]; exact hwb x (le_trans (le_max_right _ _) hx)
    · obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by linarith only [hpos] : ℓ / 2 < ℓ)))
      let X := max X₀ R
      refine quartic_vs_quad (w := w) (w' := w') (X := X)
        (c := (ℓ / 2) * (d ^ 2 / 8)) (C := C) (by positivity) hC (le_trans hR (le_max_right _ _))
        (fun x hx => hw1 x (le_trans (le_max_right _ _) hx)) ?_ ?_
      · intro x hx
        have h1 : ℓ / 2 < gw d x * w' x := hX₀ x (le_trans (le_max_left _ _) hx)
        have h2 : (ℓ / 2) * (gw d x)⁻¹ < w' x := by
          have hg0 := gw_pos d x
          have hm := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hg0)
          have he : gw d x * w' x * (gw d x)⁻¹ = w' x := by field_simp [hg0.ne']
          linarith only [hm, he]
        have h3 : (ℓ / 2) * (d ^ 2 / 8 * x ^ 4) ≤ (ℓ / 2) * (gw d x)⁻¹ :=
          mul_le_mul_of_nonneg_left (hgw_inv x) (by linarith only [hpos])
        linarith only [h2, h3]
      · intro x hx; exact hwb x (le_trans (le_max_right _ _) hx)
  change Tendsto (fun t => gw d t * w' t) atTop (𝓝 ℓ) at hlim
  rw [hℓ0] at hlim
  refine ⟨hlim, fun x hx => ?_⟩
  have hint_x : IntegrableOn (fun y => gw d y * g y) (Ioi x) := hint_R.mono_set (Ioi_subset_Ioi hx)
  refine ⟨hint_x, ?_⟩
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (hF' x hx).continuousAt.continuousWithinAt
    (fun y hy => hF' y (le_trans hx (le_of_lt hy))) hint_x hlim
  linarith only [hFTC]

set_option maxHeartbeats 800000 in
/-- **Step 4 (Hot derivatives `centralenvv4:hotfuel`, `centralenvv4:hottemp`)**:
from the polynomial hot envelopes `|u| ≤ A (1 + x)^{5/4}`, `|v| ≤ Cv (1 + x)` on `[x_h, ∞)` and
zero-flux integration, proves for ALL `x ≥ x_h`:
`|u'(x)|`, `|x u'(x)|`, `|v'(x)|`, `|x v'(x)|`. -/
lemma hot_forced_derivs_at {a ν μ P Cq lam x_h A Cv M_Fu M_Fv H₂ : ℝ}
    {E F f f' u u' v v' Fu Fv : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (ha800 : 800 ≤ a) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hlam1 : |lam| ≤ 1)
    (hxh1 : 1 ≤ x_h) (hA0 : 0 ≤ A) (hCv0 : 0 ≤ Cv) (hMFu0 : 0 ≤ M_Fu) (hMFv0 : 0 ≤ M_Fv)
    (hEc : ContinuousOn E (Ici 0)) (hFc : ContinuousOn F (Ici 0))
    (hFuc : ContinuousOn Fu (Ici 0)) (hFvc : ContinuousOn Fv (Ici 0))
    (hu1 : ∀ x > 0, HasDerivAt u (u' x) x)
    (hu2 : ∀ x > 0, HasDerivAt u' ((a * x * u' x + (E x + lam - μ) * u x + F x * v x - Fu x) / ν) x)
    (hv1 : ∀ x > 0, HasDerivAt v (v' x) x)
    (hv2 : ∀ x > 0, HasDerivAt v' (a * x * v' x + (lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x - Fv x) x)
    (huv_hot : ∀ x ≥ x_h, |u x| ≤ A * (1 + x) ^ (5 / 4 : ℝ) ∧ |v x| ≤ Cv * (1 + x))
    (hFu : ∀ x ≥ x_h, |Fu x| ≤ M_Fu * P ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ))
    (hFv : ∀ x ≥ x_h, |Fv x| ≤ M_Fv * P ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ))
    (hf_gr : ∀ x ≥ x_h, f x ≤ f x_h * (1 + x) ^ (1 / 4 : ℝ)) :
    let K_u : ℝ := 2 * (20 * P ^ 2 * A + 2 * A + 20 * P ^ 2 * f x_h * Cv + M_Fu * P ^ (-H₂))
    let K_v : ℝ := |lam| * Cv + 40 * P ^ 2 * f x_h * Cv + 40 * P ^ 2 * A + M_Fv * P ^ (-1 : ℝ)
    ∀ x ≥ x_h,
      |u' x| ≤ (4 / a) * K_u * (1 + x) ^ (1 / 4 : ℝ) ∧
      |x * u' x| ≤ (2 / a) * K_u * (1 + x) ^ (5 / 4 : ℝ) ∧
      |v' x| ≤ (4 / a) * K_v ∧
      |x * v' x| ≤ (2 / a) * K_v * (1 + x) := by
  intro K_u K_v
  have ha0 : 0 < a := by linarith only [ha800]
  have hν0 : 0 < ν := by linarith only [H.hν1]
  have hν2 : ν ≤ 1 := H.hν2.le
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [H.hν1]
  have hP0 : 0 < P := by linarith only [P_large H.ha H.hPa.1]
  have hfh0 : 0 ≤ f x_h := (H.henv x_h (by linarith only [hxh1])).1.le
  have hKu0 : 0 ≤ K_u := by simp only [K_u]; positivity
  have hKv0 : 0 ≤ K_v := by simp only [K_v]; positivity
  let gu : ℝ → ℝ := fun x => ((E x + lam - μ) * u x + F x * v x - Fu x) / ν
  let gv : ℝ → ℝ := fun x => (lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x - Fv x
  have hgu_bd : ∀ x ≥ x_h, |gu x| ≤ K_u * (1 + x) ^ (5 / 4 : ℝ) := by
    intro x hx
    have hx1 : 1 ≤ x := hxh1.trans hx
    have hx0 : 0 < x := by linarith only [hx1]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have hEx := directHyp_E_tail H hx1
    have hE2 : E x ≤ 20 * P ^ 2 :=
      hEx.trans (div_le_self (by positivity) (one_le_pow₀ h1x))
    have h12_54 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
    have htu_s : (1 + x) ^ (1 / 4 : ℝ) * (1 + x) = (1 + x) ^ (5 / 4 : ℝ) := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add (by linarith only [hx0]), Real.rpow_one]
    have t1 : |E x * u x| ≤ 20 * P ^ 2 * A * (1 + x) ^ (5 / 4 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (H.hE x hx0.le).1]
      exact (mul_le_mul hE2 (huv_hot x hx).1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t2 : |(lam - μ) * u x| ≤ 2 * A * (1 + x) ^ (5 / 4 : ℝ) := by
      rw [abs_mul]
      have hlm : |lam - μ| ≤ 2 := (abs_sub _ _).trans (by rw [abs_of_pos hμ0]; linarith only [hlam1, hμ1])
      exact (mul_le_mul hlm (huv_hot x hx).1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have t3 : |F x * v x| ≤ 20 * P ^ 2 * f x_h * Cv * (1 + x) ^ (5 / 4 : ℝ) := by
      rw [H.hF x hx0.le, abs_mul, abs_of_nonneg (mul_nonneg (H.hE x hx0.le).1 (H.henv x hx0.le).1.le)]
      have h1 := mul_le_mul (mul_le_mul hE2 (hf_gr x hx) (H.henv x hx0.le).1.le (by positivity))
        (huv_hot x hx).2 (abs_nonneg _) (by positivity)
      calc E x * f x * |v x| ≤ 20 * P ^ 2 * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) * (Cv * (1 + x)) := h1
        _ = 20 * P ^ 2 * f x_h * Cv * ((1 + x) ^ (1 / 4 : ℝ) * (1 + x)) := by ring
        _ = 20 * P ^ 2 * f x_h * Cv * (1 + x) ^ (5 / 4 : ℝ) := by rw [htu_s]
    have t4 : |Fu x| ≤ M_Fu * P ^ (-H₂) * (1 + x) ^ (5 / 4 : ℝ) :=
      (hFu x hx).trans (mul_le_mul_of_nonneg_left h12_54 (by positivity))
    unfold gu
    rw [abs_div, abs_of_pos hν0]
    have hnum : |(E x + lam - μ) * u x + F x * v x - Fu x| ≤
        (20 * P ^ 2 * A + 2 * A + 20 * P ^ 2 * f x_h * Cv + M_Fu * P ^ (-H₂)) * (1 + x) ^ (5 / 4 : ℝ) := by
      have he : (E x + lam - μ) * u x + F x * v x - Fu x =
          E x * u x + (lam - μ) * u x + F x * v x - Fu x := by ring
      rw [he]
      have a1 := abs_sub (E x * u x + (lam - μ) * u x + F x * v x) (Fu x)
      have a2 := abs_add_le (E x * u x + (lam - μ) * u x) (F x * v x)
      have a3 := abs_add_le (E x * u x) ((lam - μ) * u x)
      linarith only [a1, a2, a3, t1, t2, t3, t4]
    rw [div_eq_inv_mul]
    calc ν⁻¹ * |(E x + lam - μ) * u x + F x * v x - Fu x|
        ≤ 2 * ((20 * P ^ 2 * A + 2 * A + 20 * P ^ 2 * f x_h * Cv + M_Fu * P ^ (-H₂)) * (1 + x) ^ (5 / 4 : ℝ)) :=
          mul_le_mul hνi_le2 hnum (abs_nonneg _) (by norm_num)
      _ = K_u * (1 + x) ^ (5 / 4 : ℝ) := by simp only [K_u]; ring
  have hgv_bd : ∀ x ≥ x_h, |gv x| ≤ K_v * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := hxh1.trans hx
    have hx0 : 0 < x := by linarith only [hx1]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have hEx := directHyp_E_tail H hx1
    have h14_2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
      calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
        _ = (1 + x) ^ 2 := by exact_mod_cast Real.rpow_natCast (1 + x) 2
    have h54_2 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
      calc (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
        _ = (1 + x) ^ 2 := by exact_mod_cast Real.rpow_natCast (1 + x) 2
    have h12_1 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have t1 : |lam * v x| ≤ |lam| * Cv * (1 + x) := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (huv_hot x hx).2 (abs_nonneg lam)).trans_eq (by ring)
    have t2 : |ν⁻¹ * F x * v x| ≤ 40 * P ^ 2 * f x_h * Cv * (1 + x) := by
      rw [H.hF x hx0.le, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0),
        abs_of_nonneg (mul_nonneg (H.hE x hx0.le).1 (H.henv x hx0.le).1.le)]
      have hEf : E x * f x ≤ 20 * P ^ 2 * f x_h := by
        have h1 := mul_le_mul hEx (hf_gr x hx) (H.henv x hx0.le).1.le (by positivity)
        have h2 : 20 * P ^ 2 / (1 + x) ^ 2 * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) ≤ 20 * P ^ 2 * f x_h := by
          rw [show 20 * P ^ 2 / (1 + x) ^ 2 * (f x_h * (1 + x) ^ (1 / 4 : ℝ)) =
              20 * P ^ 2 * f x_h * ((1 + x) ^ (1 / 4 : ℝ) / (1 + x) ^ 2) by ring]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h14_2)
        exact h1.trans h2
      have hνEf : ν⁻¹ * (E x * f x) ≤ 40 * P ^ 2 * f x_h :=
        (mul_le_mul hνi_le2 hEf (mul_nonneg (H.hE x hx0.le).1 (H.henv x hx0.le).1.le) (by norm_num)).trans_eq (by ring)
      exact (mul_le_mul hνEf (huv_hot x hx).2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t3 : |ν⁻¹ * E x * u x| ≤ 40 * P ^ 2 * A * (1 + x) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg (H.hE x hx0.le).1]
      have hEu : E x * |u x| ≤ 20 * P ^ 2 * A := by
        have h1 := mul_le_mul hEx (huv_hot x hx).1 (abs_nonneg _) (by positivity)
        have h2 : 20 * P ^ 2 / (1 + x) ^ 2 * (A * (1 + x) ^ (5 / 4 : ℝ)) ≤ 20 * P ^ 2 * A := by
          rw [show 20 * P ^ 2 / (1 + x) ^ 2 * (A * (1 + x) ^ (5 / 4 : ℝ)) =
              20 * P ^ 2 * A * ((1 + x) ^ (5 / 4 : ℝ) / (1 + x) ^ 2) by ring]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h54_2)
        exact h1.trans h2
      have hνEu : ν⁻¹ * (E x * |u x|) ≤ 40 * P ^ 2 * A :=
        (mul_le_mul hνi_le2 hEu (mul_nonneg (H.hE x hx0.le).1 (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
      calc ν⁻¹ * E x * |u x| = ν⁻¹ * (E x * |u x|) := by ring
        _ ≤ 40 * P ^ 2 * A := hνEu
        _ ≤ 40 * P ^ 2 * A * (1 + x) := le_mul_of_one_le_right (by positivity) h1x
    have t4 : |Fv x| ≤ M_Fv * P ^ (-1 : ℝ) * (1 + x) :=
      (hFv x hx).trans (mul_le_mul_of_nonneg_left h12_1 (by positivity))
    unfold gv
    have he : (lam - ν⁻¹ * F x) * v x - ν⁻¹ * E x * u x - Fv x =
        lam * v x - ν⁻¹ * F x * v x - ν⁻¹ * E x * u x - Fv x := by ring
    rw [he]
    have a1 := abs_sub (lam * v x - ν⁻¹ * F x * v x - ν⁻¹ * E x * u x) (Fv x)
    have a2 := abs_sub (lam * v x - ν⁻¹ * F x * v x) (ν⁻¹ * E x * u x)
    have a3 := abs_sub (lam * v x) (ν⁻¹ * F x * v x)
    simp only [K_v]; linarith only [a1, a2, a3, t1, t2, t3, t4]
  -- Continuity of `gu, gv` on `Ici x_h`
  have huc : ContinuousOn u (Ici x_h) := fun x hx => (hu1 x (by linarith only [hxh1, mem_Ici.mp hx])).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici x_h) := fun x hx => (hv1 x (by linarith only [hxh1, mem_Ici.mp hx])).continuousAt.continuousWithinAt
  have hsub0 : Ici x_h ⊆ Ici (0 : ℝ) := fun _ hx => mem_Ici.mpr (by linarith only [hxh1, mem_Ici.mp hx])
  have hguc : ContinuousOn gu (Ici x_h) :=
    ((((((hEc.mono hsub0).add continuousOn_const).sub continuousOn_const).mul huc).add
      ((hFc.mono hsub0).mul hvc)).sub (hFuc.mono hsub0)).div_const ν
  have hgvc : ContinuousOn gv (Ici x_h) :=
    ((((continuousOn_const.sub (continuousOn_const.mul (hFc.mono hsub0))).mul hvc).sub
      ((continuousOn_const.mul (hEc.mono hsub0)).mul huc)).sub
      (hFvc.mono hsub0))
  -- Zero-flux representations for `u'` and `v'`
  have hzf_u := (zero_flux_repr_of_poly2_ode (d := a / ν) (R := x_h) (C := A) (K := K_u) (q := 5 / 4)
    (by positivity) hxh1 hA0 hKu0 (by norm_num)
    (fun x hx => hu1 x (by linarith only [hxh1, hx]))
    (fun x hx => (hu2 x (by linarith only [hxh1, hx])).congr_deriv (by unfold gu; ring))
    hguc
    (fun x hx => (huv_hot x hx).1.trans (mul_le_mul_of_nonneg_left
      (by
        calc (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hxh1, hx]) (by norm_num)
          _ = (1 + x) ^ 2 := by exact_mod_cast Real.rpow_natCast (1 + x) 2) hA0))
    hgu_bd).2
  have hzf_v := (zero_flux_repr_of_poly2_ode (d := a) (R := x_h) (C := Cv) (K := K_v) (q := 1)
    ha0 hxh1 hCv0 hKv0 (by norm_num)
    (fun x hx => hv1 x (by linarith only [hxh1, hx]))
    (fun x hx => (hv2 x (by linarith only [hxh1, hx])).congr_deriv (by unfold gv; ring))
    hgvc
    (fun x hx => (huv_hot x hx).2.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [hxh1, hx] : 1 + x ≤ (1 + x) ^ 2) hCv0))
    (fun x hx => by simpa [Real.rpow_one] using hgv_bd x hx)).2
  -- Extract bounds at every `x ≥ x_h`
  intro x hx
  have hx1 : 1 ≤ x := hxh1.trans hx
  have hx0 : 0 < x := by linarith only [hx1]
  -- Fuel derivative bound
  have hu'_bd : |u' x| ≤ (2 / (a * x)) * K_u * (1 + x) ^ (5 / 4 : ℝ) := by
    obtain ⟨hint, hflux⟩ := hzf_u x hx
    have htail_u := gw_poly_tail_le (d := a / ν) (x := x) (q := 5 / 4) (by positivity) hx0
      (by
        have h1 : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith only [hν2, ha0]
        have h800 : 800 ≤ a / ν := by linarith only [ha800, h1]
        have hxx : 1 ≤ x * (1 + x) := by nlinarith only [hx1]
        have hmul : 800 * 1 ≤ a / ν * (x * (1 + x)) := mul_le_mul h800 hxx zero_le_one (by linarith only [h800])
        linarith only [hmul])
    have habs : gw (a / ν) x * |u' x| ≤ K_u * ∫ y in Ioi x, gw (a / ν) y * (1 + y) ^ (5 / 4 : ℝ) := by
      have h1 : gw (a / ν) x * |u' x| = |∫ y in Ioi x, gw (a / ν) y * gu y| := by
        rw [← abs_of_pos (gw_pos (a / ν) x), ← abs_mul, hflux, abs_neg]
      rw [h1, ← integral_const_mul, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hint.norm (htail_u.1.const_mul K_u) measurableSet_Ioi fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos (a / ν) y)]
      calc gw (a / ν) y * |gu y| ≤ gw (a / ν) y * (K_u * (1 + y) ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hgu_bd y (hx.trans hy.le)) (gw_pos _ y).le
        _ = K_u * (gw (a / ν) y * (1 + y) ^ (5 / 4 : ℝ)) := by ring
    have h2 : gw (a / ν) x * |u' x| ≤ gw (a / ν) x * ((2 / (a / ν * x)) * K_u * (1 + x) ^ (5 / 4 : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_left htail_u.2 hKu0
      linarith only [habs, h3]
    have h3 : |u' x| ≤ (2 / (a / ν * x)) * K_u * (1 + x) ^ (5 / 4 : ℝ) :=
      le_of_mul_le_mul_left h2 (gw_pos (a / ν) x)
    have hdiv : 2 / (a / ν * x) ≤ 2 / (a * x) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hν0]; nlinarith only [hν2, ha0]) hx0.le)
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hKu0) (by positivity))
  -- Thermal derivative bound
  have hv'_bd : |v' x| ≤ (2 / (a * x)) * K_v * (1 + x) := by
    obtain ⟨hint, hflux⟩ := hzf_v x hx
    have htail_v := gw_poly_tail_le (d := a) (x := x) (q := 1) ha0 hx0
      (by
        have hxx : 1 ≤ x * (1 + x) := by nlinarith only [hx1]
        have hmul : 800 * 1 ≤ a * (x * (1 + x)) := mul_le_mul ha800 hxx zero_le_one (by linarith only [ha800])
        linarith only [hmul])
    have habs : gw a x * |v' x| ≤ K_v * ∫ y in Ioi x, gw a y * (1 + y) ^ (1 : ℝ) := by
      have h1 : gw a x * |v' x| = |∫ y in Ioi x, gw a y * gv y| := by
        rw [← abs_of_pos (gw_pos a x), ← abs_mul, hflux, abs_neg]
      rw [h1, ← integral_const_mul, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hint.norm (htail_v.1.const_mul K_v) measurableSet_Ioi fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a y), Real.rpow_one]
      calc gw a y * |gv y| ≤ gw a y * (K_v * (1 + y)) :=
            mul_le_mul_of_nonneg_left (hgv_bd y (hx.trans hy.le)) (gw_pos a y).le
        _ = K_v * (gw a y * (1 + y)) := by ring
    have h2 : gw a x * |v' x| ≤ gw a x * ((2 / (a * x)) * K_v * (1 + x)) := by
      have h3 := mul_le_mul_of_nonneg_left htail_v.2 hKv0
      rw [Real.rpow_one] at h3
      linarith only [habs, h3]
    exact le_of_mul_le_mul_left h2 (gw_pos a x)
  have h1x_div_x : (1 + x) / x ≤ 2 := by rw [div_le_iff₀ hx0]; linarith only [hx1]
  have h54_s : (1 + x) ^ (5 / 4 : ℝ) = (1 + x) * (1 + x) ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add (by linarith only [hx0]), Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |u' x| ≤ (2 / (a * x)) * K_u * ((1 + x) * (1 + x) ^ (1 / 4 : ℝ)) := by rwa [← h54_s]
      _ = (2 / a) * K_u * ((1 + x) / x) * (1 + x) ^ (1 / 4 : ℝ) := by field_simp [ha0.ne', hx0.ne']
      _ ≤ (2 / a) * K_u * 2 * (1 + x) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1x_div_x (by positivity)) (by positivity)
      _ = (4 / a) * K_u * (1 + x) ^ (1 / 4 : ℝ) := by ring
  · rw [abs_mul, abs_of_pos hx0]
    calc x * |u' x| ≤ x * ((2 / (a * x)) * K_u * (1 + x) ^ (5 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hu'_bd hx0.le
      _ = (2 / a) * K_u * (1 + x) ^ (5 / 4 : ℝ) := by field_simp [ha0.ne', hx0.ne']
  · calc |v' x| ≤ (2 / (a * x)) * K_v * (1 + x) := hv'_bd
      _ = (2 / a) * K_v * ((1 + x) / x) := by field_simp [ha0.ne', hx0.ne']
      _ ≤ (2 / a) * K_v * 2 := mul_le_mul_of_nonneg_left h1x_div_x (by positivity)
      _ = (4 / a) * K_v := by ring
  · rw [abs_mul, abs_of_pos hx0]
    calc x * |v' x| ≤ x * ((2 / (a * x)) * K_v * (1 + x)) := mul_le_mul_of_nonneg_left hv'_bd hx0.le
      _ = (2 / a) * K_v * (1 + x) := by field_simp [ha0.ne', hx0.ne']

/-! ### Section 5: Combined single-column hot theorem & large-`a` thresholds -/

/-- Large-`a` thresholds for `centralenvv4:hot`. -/
private lemma hot_forced_scale_thresholds {K_s K_H C_aux H : ℝ} {k_aux : ℕ}
    (hKs20 : 20 ≤ K_s) (hKH0 : 0 ≤ K_H) (hCaux0 : 0 ≤ C_aux) (_hH0 : 0 < H) :
    ∃ A₀ : ℝ, 800 ≤ A₀ ∧ ∀ a ≥ A₀, ∀ Ps : ℝ, Real.exp (a / 3) ≤ Ps → Ps ≤ Real.exp a →
      10000 * a ≤ Ps ∧
      1 ≤ xof Ps innerC0 (K_s * Real.log Ps) ∧
      xof Ps innerC0 (K_H * Real.log Ps) ≤ 3 / 2 ∧
      (max (H + 5) 9 + 7) * Real.log Ps ≤ Ps / 200 ∧
      C_aux * (a + 1) ^ k_aux * Ps ^ (-2 : ℝ) ≤ 1 := by
  have h1 := poly_exp_decay (n := 1) (c := 1 / 3) (by norm_num)
  have h2 := poly_exp_decay (n := k_aux) (c := 2 / 3) (by norm_num)
  have h3 : Tendsto (fun a : ℝ => Real.exp (a / 3)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))
  have hc0 := innerC0_bounds
  let M1 : ℝ := max (10000 : ℝ) (max (2 * (K_H + 2)) (200 * (max (H + 5) 9 + 7)))
  have hM1_0 : 0 ≤ M1 := by positivity
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
    (show ∀ᶠ a : ℝ in atTop,
      (800 ≤ a) ∧
      (100 ≤ Real.exp (a / 3)) ∧
      (M1 * (a + 1) ≤ Real.exp (a / 3)) ∧
      (C_aux * (a + 1) ^ k_aux * Real.exp (-(2 / 3 * a)) ≤ 1) by
      have ha1 := (h1.const_mul (2 * M1)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
      have ha2 := (h2.const_mul (C_aux * 2 ^ k_aux)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
      filter_upwards [eventually_ge_atTop (800 : ℝ),
        h3.eventually (eventually_ge_atTop (100 : ℝ)), ha1, ha2] with a ha8 h100 c1 c2
      refine ⟨ha8, h100, ?_, ?_⟩
      · have h1' : 2 * M1 * (a * Real.exp (-(1 / 3 * a))) < 1 := by simpa [pow_one] using c1
        have hm := mul_le_mul_of_nonneg_right h1'.le (Real.exp_pos (a / 3)).le
        have he : Real.exp (-(1 / 3 * a)) * Real.exp (a / 3) = 1 := by
          rw [← Real.exp_add, show -(1 / 3 * a) + a / 3 = 0 by ring, Real.exp_zero]
        have heq : 2 * M1 * (a * Real.exp (-(1 / 3 * a))) * Real.exp (a / 3) = 2 * M1 * a := by
          rw [show 2 * M1 * (a * Real.exp (-(1 / 3 * a))) * Real.exp (a / 3) =
            2 * M1 * a * (Real.exp (-(1 / 3 * a)) * Real.exp (a / 3)) by ring, he, mul_one]
        have ha2 : a + 1 ≤ 2 * a := by linarith only [ha8]
        nlinarith only [hm, heq, ha2, hM1_0]
      · have h2' : C_aux * 2 ^ k_aux * (a ^ k_aux * Real.exp (-(2 / 3 * a))) < 1 := c2
        have ha2 : (a + 1) ^ k_aux ≤ 2 ^ k_aux * a ^ k_aux := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [ha8]) (by linarith only [ha8]) k_aux
        have hmul : C_aux * (a + 1) ^ k_aux * Real.exp (-(2 / 3 * a)) ≤
            C_aux * 2 ^ k_aux * (a ^ k_aux * Real.exp (-(2 / 3 * a))) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 hCaux0) (Real.exp_pos (-(2 / 3 * a))).le
          linarith only [this]
        linarith only [hmul, h2'])
  refine ⟨max A₀ 800, le_max_right _ _, fun a ha Ps hPlo hPhi => ?_⟩
  obtain ⟨ha800, he100, hM1_le, hCaux_le⟩ := hA₀ a (le_trans (le_max_left _ _) ha)
  have hPs100 : 100 ≤ Ps := he100.trans hPlo
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hlogP1 : 1 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
  have hlogP_le : Real.log Ps ≤ a := (Real.log_le_iff_le_exp hPs0).mpr hPhi
  have hM1_Ps : M1 * (a + 1) ≤ Ps := hM1_le.trans hPlo
  have hT0 : 0 ≤ a + 1 := by linarith only [ha800]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 10000 ≤ M1 := le_max_left _ _
    have h2 : 10000 * a ≤ M1 * (a + 1) := by nlinarith only [h1, ha800]
    exact h2.trans hM1_Ps
  · unfold xof
    have hnum : 0 ≤ K_s * Real.log Ps - innerC0 := by
      have : 20 ≤ K_s * Real.log Ps := by nlinarith only [hKs20, hlogP1]
      linarith only [this, hc0.2]
    have : 0 ≤ (K_s * Real.log Ps - innerC0) / Ps := div_nonneg hnum hPs0.le
    linarith only [this]
  · unfold xof
    have h1 : 2 * (K_H + 2) ≤ M1 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnum : K_H * Real.log Ps - innerC0 ≤ (K_H + 2) * (a + 1) := by
      have hk1 : K_H * Real.log Ps ≤ K_H * (a + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlogP_le]) hKH0
      linarith only [hk1, hc0.1, ha800]
    have h2 : (K_H * Real.log Ps - innerC0) / Ps ≤ 1 / 2 := by
      rw [div_le_iff₀ hPs0]
      nlinarith only [h1, hnum, hM1_Ps, hT0]
    linarith only [h2]
  · have h1 : 200 * (max (H + 5) 9 + 7) ≤ M1 := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 200 * (max (H + 5) 9 + 7) * Real.log Ps ≤ M1 * (a + 1) :=
      mul_le_mul h1 (by linarith only [hlogP_le]) (by linarith only [hlogP1]) hM1_0
    linarith only [h2, hM1_Ps]
  · have hP2 : Ps ^ (-2 : ℝ) ≤ Real.exp (-(2 / 3 * a)) := by
      have h1 : Ps ^ (-2 : ℝ) ≤ (Real.exp (a / 3)) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hPlo (by norm_num)
      rw [← Real.exp_mul] at h1
      have he : a / 3 * -2 = -(2 / 3 * a) := by ring
      rwa [he] at h1
    exact (mul_le_mul_of_nonneg_left hP2 (by positivity)).trans hCaux_le

set_option maxHeartbeats 1200000 in
/-- Single-column wrapper combining Steps 1–4 for one real solution `W ∈ (ouDomain ha)²` of
`(lam - 𝓛) W = F`. -/
lemma centralenvv4_hot_column_at
    {a ν μ Ps Cq lam K_s K_H H C_W C_F C_hot C_lam : ℝ} {k_W k_F k_hot : ℕ}
    {E Ff f f' Fu Fv : ℝ → ℝ} (Pr : CoupledProfile)
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E Ff f f')
    (hPE : Pr.E = E) (hPF : ∀ x ≥ 0, Pr.F x = Ff x) (hPμ : Pr.μ = μ)
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPs100 : 100 ≤ Ps) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hlam1 : |lam| ≤ 1) (hlamP : |lam| ≤ C_lam * (a + 1) ^ 4 / Ps)
    (_hH0 : 0 < H) (hCW0 : 0 ≤ C_W) (hCF0 : 0 ≤ C_F) (hChot0 : 0 ≤ C_hot) (hClam0 : 0 ≤ C_lam)
    (hKs20 : 20 ≤ K_s)
    (hKH_s : K_s + 200 * (max (H + 5) 9 + 7) ≤ K_H)
    (hKH_50 : 50 * (max (H + 5) 9 + 11) ≤ K_H)
    (hP_drift : 10000 * a ≤ Ps)
    (hP_s1 : 1 ≤ xof Ps innerC0 (K_s * Real.log Ps))
    (hP_xh32 : xof Ps innerC0 (K_H * Real.log Ps) ≤ 3 / 2)
    (hP_exp3 : (max (H + 5) 9 + 7) * Real.log Ps ≤ Ps / 200)
    (hP_aux : 40 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2) *
      (a + 1) ^ (2 * max (max k_W k_F) k_hot + 4) * Ps ^ (-2 : ℝ) ≤ 1)
    (W : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = W)
    (F : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    (hFuc : ContinuousOn Fu (Ici 0)) (hFvc : ContinuousOn Fv (Ici 0))
    (hF1_ae : (F.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fu x : ℂ))
    (hF2_ae : (F.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fv x : ℂ))
    (heq : (lam : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) W = F)
    (hW_norm : ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ C_W * (a + 1) ^ k_W)
    (hW_strip : ∀ η : ℝ, |η| ≤ K_H * Real.log Ps →
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤
        C_W * (a + 1) ^ k_W)
    (hF_norm : ‖F‖ ≤ C_F * (a + 1) ^ k_F * Ps)
    (hF_hot : ∀ x ≥ xof Ps innerC0 (K_s * Real.log Ps),
      |Fu x| ≤ C_hot * (a + 1) ^ k_hot * Ps ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |Fv x| ≤ C_hot * (a + 1) ^ k_hot * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)) :
    let u : ℝ → ℝ := fun x => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let u' : ℝ → ℝ := fun x => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let v' : ℝ → ℝ := fun x => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let k_out : ℕ := 2 * max (max k_W k_F) k_hot + 8
    let C_out : ℝ := 10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1)
    ∀ x ≥ xof Ps innerC0 (K_H * Real.log Ps),
      |u x| + |x * u' x| ≤ C_out * (a + 1) ^ k_out * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |u' x| ≤ C_out * (a + 1) ^ k_out * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
      |v x| ≤ C_out * (a + 1) ^ k_out * (1 + x) ∧
      |x * v' x| ≤ C_out * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) * (1 + x) ∧
      |v' x| ≤ C_out * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by
  intro u u' v v' k_out C_out
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hT0 : (0 : ℝ) < a + 1 := by linarith only [ha800]
  let H₂ : ℝ := max (H + 5) 9
  let H₁ : ℝ := H₂ + 3
  have hH2_H5 : H + 5 ≤ H₂ := le_max_left _ _
  have hH2_9 : 9 ≤ H₂ := le_max_right _ _
  have hH2_0 : 0 < H₂ := by linarith only [hH2_9]
  let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp W.2).1⟩
  let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp W.2).2⟩
  obtain ⟨h1_0, _⟩ := ouRep_re_of_star ha W1 (congrArg Prod.fst hstar)
  obtain ⟨h2_0, _⟩ := ouRep_re_of_star ha W2 (congrArg Prod.snd hstar)
  -- Step 1: classical ODE
  obtain ⟨hu_ode, hv_ode⟩ := real_coupled_forced_ode Pr ha hν1 hν2.le hPEc hPFc W hstar F Fu Fv
    hFuc hFvc hF1_ae hF2_ae heq
  have hu2' : ∀ x > 0, HasDerivAt u' ((a * x * u' x + (E x + lam - μ) * u x + Ff x * v x - Fu x) / ν) x :=
    fun x hx => by
      have h := (hu_ode x hx).2
      rw [hPE, hPF x hx.le, hPμ] at h; exact h
  have hv2' : ∀ x > 0, HasDerivAt v' (a * x * v' x + (lam - ν⁻¹ * Ff x) * v x - ν⁻¹ * E x * u x - Fv x) x :=
    fun x hx => by
      have h := (hv_ode x hx).2
      rw [hPE, hPF x hx.le] at h; exact h
  -- Step 2: preliminary compact bound
  have hpre_c := prelim_compact_bound_at Pr ha hν1 hν2 hDir hPE hPF hPμ hPs100 hμ0.le hμ1 hlam1
    (by positivity) (by positivity) W F hW_norm hF_norm heq
  let M_W := C_W * (a + 1) ^ k_W
  let M_F0 := C_F * (a + 1) ^ k_F
  let M_Fu := C_hot * (a + 1) ^ k_hot
  let M_pre := 4 * 120 ^ 5 * (M_W + 1) * (M_W + M_F0 + a + 2)
  have huv_pre : ∀ x ∈ Icc (0 : ℝ) 3, |u x| ≤ M_pre * Ps ^ 6 ∧ |v x| ≤ M_pre * Ps ^ 6 := fun x hx => by
    obtain ⟨h1, h2⟩ := hpre_c x hx
    exact ⟨(h1_0 x hx.1).2 ▸ h1, (h2_0 x hx.1).2 ▸ h2⟩
  -- Step 3: finite-interval barrier to `x_h`
  let x_h := xof Ps innerC0 (K_H * Real.log Ps)
  obtain ⟨hxh1, _hxh32, huxh, hfxh⟩ := hot_forced_barrier_at (K_s := K_s) (K_h := K_H) (H₁ := H₁) (H₂ := H₂)
    hDir ha hPs100 hlam1 hμ1 (by positivity) (by positivity) hH2_0 (by simp only [H₁]; linarith only)
    hKs20 hKH_s hKH_50 hP_drift hP_s1 hP_xh32 hP_exp3 (fun x hx => (hu_ode x hx).1) hu2' huv_pre
    (fun x hx => (hF_hot x hx).1)
  have hxs_le_xh : xof Ps innerC0 (K_s * Real.log Ps) ≤ x_h := by
    have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1
    unfold x_h xof
    have h1 : K_s * Real.log Ps ≤ K_H * Real.log Ps :=
      mul_le_mul_of_nonneg_right (by linarith only [hKH_s, hH2_0]) hlog0
    have h2 := div_le_div_of_nonneg_right (show K_s * Real.log Ps - innerC0 ≤ K_H * Real.log Ps - innerC0 by
      linarith only [h1]) hPs0.le
    linarith only [h2]
  have hvxh : |v x_h| ≤ M_W := by
    have hKH0 : 0 ≤ K_H := by linarith only [hKH_50, hH2_0]
    have hη : |K_H * Real.log Ps| ≤ K_H * Real.log Ps := by
      rw [abs_of_nonneg (mul_nonneg hKH0 (Real.log_nonneg hPs1))]
    have h := hW_strip (K_H * Real.log Ps) hη
    have hv_n : |v x_h| = ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x_h‖ :=
      (h2_0 x_h (by linarith only [hxh1])).2.symm
    linarith only [h, hv_n, norm_nonneg (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x_h)]
  -- Polynomial domination of `M_pre, Cv, A`
  let k_m : ℕ := max (max k_W k_F) k_hot
  have hMW_le : M_W ≤ C_W * (a + 1) ^ k_m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (le_trans (le_max_left _ _) (le_max_left _ _))) hCW0
  have hMF0_le : M_F0 ≤ C_F * (a + 1) ^ k_m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (le_trans (le_max_right _ _) (le_max_left _ _))) hCF0
  have hMFu_le : M_Fu ≤ C_hot * (a + 1) ^ k_m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (le_max_right _ _)) hChot0
  have hMpre_le : M_pre ≤ 10 ^ 11 * (C_W + 1) * (C_W + C_F + 2) * (a + 1) ^ (2 * k_m + 1) := by
    have hp1 : (1 : ℝ) ≤ (a + 1) ^ k_m := one_le_pow₀ hT1
    have h1 : M_W + 1 ≤ (C_W + 1) * (a + 1) ^ k_m := by nlinarith only [hMW_le, hp1]
    have h2 : M_W + M_F0 + a + 2 ≤ (C_W + C_F + 2) * (a + 1) ^ (k_m + 1) := by
      have ha2 : a + 2 ≤ 2 * (a + 1) := by linarith only [ha800]
      have hkm1 : (a + 1) ^ k_m ≤ (a + 1) ^ (k_m + 1) := pow_le_pow_right₀ hT1 (by omega)
      have ha_k : a + 1 ≤ (a + 1) ^ (k_m + 1) := le_self_pow₀ hT1 (by omega)
      have h1' : M_W + M_F0 ≤ (C_W + C_F) * (a + 1) ^ (k_m + 1) := by
        have := add_le_add hMW_le hMF0_le
        have hmul := mul_le_mul_of_nonneg_left hkm1 (add_nonneg hCW0 hCF0)
        linarith only [this, hmul]
      linarith only [h1', ha2, ha_k]
    have h4_120 : (4 * 120 ^ 5 : ℝ) ≤ 10 ^ 11 := by norm_num
    calc M_pre = 4 * 120 ^ 5 * ((M_W + 1) * (M_W + M_F0 + a + 2)) := by simp only [M_pre]; ring
      _ ≤ 10 ^ 11 * (((C_W + 1) * (a + 1) ^ k_m) * ((C_W + C_F + 2) * (a + 1) ^ (k_m + 1))) :=
          mul_le_mul h4_120 (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 10 ^ 11 * (C_W + 1) * (C_W + C_F + 2) * (a + 1) ^ (2 * k_m + 1) := by
          rw [show 2 * k_m + 1 = k_m + (k_m + 1) by omega, pow_add]; ring
  let Cv : ℝ := 2 * |v x_h| + M_Fu + 1
  let A : ℝ := 2 * |u x_h| + 2 * f x_h * Cv + 8 * M_Fu * Ps ^ (-H₂) / a + Ps ^ (-H₂)
  have hCv_le : Cv ≤ (2 * C_W + C_hot + 1) * (a + 1) ^ k_m := by
    have hp1 : (1 : ℝ) ≤ (a + 1) ^ k_m := one_le_pow₀ hT1
    simp only [Cv]; nlinarith only [hvxh, hMW_le, hMFu_le, hp1]
  have hA_poly : A ≤ 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 *
      (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂) := by
    have hP_f : f x_h ≤ Ps ^ (-H₂) := hfxh.trans (Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only))
    have hkm_le : (a + 1) ^ k_m ≤ (a + 1) ^ (2 * k_m + 1) := pow_le_pow_right₀ hT1 (by omega)
    have hp1 : (1 : ℝ) ≤ (a + 1) ^ (2 * k_m + 1) := one_le_pow₀ hT1
    have hS0 : 0 ≤ C_W + C_F + C_hot + 1 := by positivity
    have hS1 : 1 ≤ C_W + C_F + C_hot + 1 := by linarith only [hCW0, hCF0, hChot0]
    have hS2_1 : (C_W + 1) * (C_W + C_F + 2) ≤ 2 * (C_W + C_F + C_hot + 1) ^ 2 := by
      have ha1 : C_W + 1 ≤ C_W + C_F + C_hot + 1 := by linarith only [hCF0, hChot0]
      have ha2 : C_W + C_F + 2 ≤ 2 * (C_W + C_F + C_hot + 1) := by linarith only [hCW0, hCF0, hChot0]
      have := mul_le_mul ha1 ha2 (by positivity) hS0
      linarith only [this]
    have hS2_hot : C_hot ≤ (C_W + C_F + C_hot + 1) ^ 2 :=
      (show C_hot ≤ C_W + C_F + C_hot + 1 by linarith only [hCW0, hCF0]).trans (by nlinarith only [hS1])
    have hS2_W : C_W ≤ (C_W + C_F + C_hot + 1) ^ 2 :=
      (show C_W ≤ C_W + C_F + C_hot + 1 by linarith only [hCF0, hChot0]).trans (by nlinarith only [hS1])
    have hS2_one : 1 ≤ (C_W + C_F + C_hot + 1) ^ 2 := one_le_pow₀ hS1
    have h1 : 2 * |u x_h| ≤ (8 * 10 ^ 17 + 2 * 10 ^ 5) * (C_W + C_F + C_hot + 1) ^ 2 *
        (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂) := by
      have ha1 : 2 * (2 * 10 ^ 6 * M_pre + 10 ^ 5 * M_Fu) ≤
          (8 * 10 ^ 17 + 2 * 10 ^ 5) * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) := by
        have hm1 : 4 * 10 ^ 6 * M_pre ≤ 8 * 10 ^ 17 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) := by
          have hb1 := mul_le_mul_of_nonneg_left hMpre_le (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 6)
          have hb2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS2_1 (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 17))
            (pow_nonneg hT0.le (2 * k_m + 1))
          calc 4 * 10 ^ 6 * M_pre
              ≤ (4 * 10 ^ 6 * 10 ^ 11) * ((C_W + 1) * (C_W + C_F + 2)) * (a + 1) ^ (2 * k_m + 1) := by
                have he : 4 * 10 ^ 6 * (10 ^ 11 * (C_W + 1) * (C_W + C_F + 2) * (a + 1) ^ (2 * k_m + 1)) =
                    (4 * 10 ^ 6 * 10 ^ 11) * ((C_W + 1) * (C_W + C_F + 2)) * (a + 1) ^ (2 * k_m + 1) := by ring
                exact hb1.trans_eq he
            _ = (4 * 10 ^ 17) * ((C_W + 1) * (C_W + C_F + 2)) * (a + 1) ^ (2 * k_m + 1) := by
                rw [show (4 * 10 ^ 6 * 10 ^ 11 : ℝ) = 4 * 10 ^ 17 by norm_num]
            _ ≤ (4 * 10 ^ 17) * (2 * (C_W + C_F + C_hot + 1) ^ 2) * (a + 1) ^ (2 * k_m + 1) := hb2
            _ = 8 * 10 ^ 17 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) := by
                rw [show (4 * 10 ^ 17 : ℝ) * (2 * (C_W + C_F + C_hot + 1) ^ 2) =
                  (4 * 10 ^ 17 * 2) * (C_W + C_F + C_hot + 1) ^ 2 by ring,
                  show (4 * 10 ^ 17 * 2 : ℝ) = 8 * 10 ^ 17 by norm_num]
        have hm2 : 2 * 10 ^ 5 * M_Fu ≤ 2 * 10 ^ 5 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) := by
          have hb1 := (mul_le_mul_of_nonneg_left hMFu_le (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5)).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkm_le hChot0) (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5))
          have hb2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS2_hot (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5))
            (pow_nonneg hT0.le (2 * k_m + 1))
          exact (hb1.trans_eq (by ring)).trans hb2
        calc 2 * (2 * 10 ^ 6 * M_pre + 10 ^ 5 * M_Fu) = 4 * 10 ^ 6 * M_pre + 2 * 10 ^ 5 * M_Fu := by ring
          _ ≤ 8 * 10 ^ 17 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) +
              2 * 10 ^ 5 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) := add_le_add hm1 hm2
          _ = (8 * 10 ^ 17 + 2 * 10 ^ 5) * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) := by
              rw [← add_mul, ← add_mul]
      have h2 := mul_le_mul_of_nonneg_left huxh (by norm_num : (0 : ℝ) ≤ 2)
      have h3 := mul_le_mul_of_nonneg_right ha1 (Real.rpow_nonneg hPs0.le (-H₂))
      linarith only [h2, h3]
    have h2 : 2 * f x_h * Cv ≤ 8 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂) := by
      have hCv' : 2 * Cv ≤ 8 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) := by
        have hc1 : 4 * C_W + 2 * C_hot + 2 ≤ 8 * (C_W + C_F + C_hot + 1) ^ 2 := by
          linarith only [hS2_W, hS2_hot, hS2_one]
        have hb1 := mul_le_mul_of_nonneg_left hCv_le (by norm_num : (0 : ℝ) ≤ 2)
        have hb2 := mul_le_mul hc1 hkm_le (by positivity) (by positivity)
        linarith only [hb1, hb2]
      have := mul_le_mul hCv' hP_f (hDir.henv x_h (by linarith only [hxh1])).1.le (by positivity)
      linarith only [this]
    have h3 : 8 * M_Fu * Ps ^ (-H₂) / a ≤ (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂) := by
      have h8a : 8 / a ≤ 1 := by rw [div_le_one ha]; linarith only [ha800]
      have hMF' : M_Fu ≤ (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) :=
        hMFu_le.trans (mul_le_mul hS2_hot hkm_le (by positivity) (by positivity))
      calc 8 * M_Fu * Ps ^ (-H₂) / a = (8 / a) * M_Fu * Ps ^ (-H₂) := by ring
        _ ≤ 1 * ((C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1)) * Ps ^ (-H₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h8a hMF' (by positivity) zero_le_one)
              (Real.rpow_nonneg hPs0.le _)
        _ = (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂) := by ring
    have h4 : Ps ^ (-H₂) ≤ (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hPs0.le _) (one_le_mul_of_one_le_of_one_le hS2_one hp1)
    have hpos : 0 ≤ (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂) := by positivity
    simp only [A]; linarith only [h1, h2, h3, h4, hpos]
  -- Check `hr_small` and `hcross` for `hot_forced_coop_at`
  have hr_small : 40 * Ps ^ 2 * f x_h ≤ 1 := by
    have h1 : Ps ^ 2 * f x_h ≤ Ps ^ (-2 : ℝ) := by
      calc Ps ^ 2 * f x_h ≤ Ps ^ 2 * Ps ^ (-(H₂ + 10)) := mul_le_mul_of_nonneg_left hfxh (sq_nonneg Ps)
        _ = Ps ^ (2 - (H₂ + 10)) := by rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]; simp [sub_eq_add_neg]
        _ ≤ Ps ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hH2_9])
    have h2 : 40 * Ps ^ (-2 : ℝ) ≤ 1 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hPs0.le, Real.rpow_natCast]
      rw [mul_inv_le_iff₀ (sq_pos_of_pos hPs0)]; nlinarith only [hPs100]
    linarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 40), h2]
  have hcross : 40 * Ps ^ 2 * A ≤ 1 := by
    have hP2_H2 : Ps ^ 2 * Ps ^ (-H₂) ≤ Ps ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]
      exact Real.rpow_le_rpow_of_exponent_le hPs1 (by push_cast; linarith only [hH2_9])
    have hp_le : (a + 1) ^ (2 * k_m + 1) ≤ (a + 1) ^ (2 * k_m + 4) := pow_le_pow_right₀ hT1 (by omega)
    calc 40 * Ps ^ 2 * A
        ≤ 40 * Ps ^ 2 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂)) :=
          mul_le_mul_of_nonneg_left hA_poly (by positivity)
      _ = 40 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2) * (a + 1) ^ (2 * k_m + 1) * (Ps ^ 2 * Ps ^ (-H₂)) := by ring
      _ ≤ 40 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2) * (a + 1) ^ (2 * k_m + 4) * Ps ^ (-2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp_le (by positivity)) hP2_H2 (by positivity) (by positivity)
      _ ≤ 1 := hP_aux
  -- Step 4: endpoint sequence from `W ∈ X²` and infinite-interval cooperative comparison
  obtain ⟨Rn, hRn_top, hRn_ge, hlim_u, hlim_v⟩ := exists_endpoint_seq_of_L2 ha (by linarith only [hxh1]) W hstar
  have hMFu0 : 0 ≤ M_Fu := by simp only [M_Fu]; positivity
  have hFu_xh : ∀ x ≥ x_h, |Fu x| ≤ M_Fu * Ps ^ (-H₂) * (1 + x) ^ (1 / 2 : ℝ) := fun x hx => by
    have h1 := (hF_hot x (hxs_le_xh.trans hx)).1
    have hP : Ps ^ (-H₁) ≤ Ps ^ (-H₂) := Real.rpow_le_rpow_of_exponent_le hPs1 (by simp only [H₁]; linarith only)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hMFu0)
      (Real.rpow_nonneg (by linarith only [hxh1, hx]) _))
  have hFv_xh : ∀ x ≥ x_h, |Fv x| ≤ M_Fu * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := fun x hx =>
    (hF_hot x (hxs_le_xh.trans hx)).2
  have huv_hot := hot_forced_coop_at (H₂ := H₂) hDir ha800 hμ0 hμ1 hlam1 hxh1 hMFu0 hMFu0
    (fun x hx => (hu_ode x hx).1) hu2' (fun x hx => (hv_ode x hx).1) hv2'
    hFu_xh hFv_xh hr_small hcross hRn_top hRn_ge hlim_u hlim_v
  -- Profile power growth `f x ≤ f x_h * (1 + x)^{1/4}` for Step 5
  have htail := htail_comparison ha (by linarith only [hν1]) hμ0 (by linarith only [ha800, hμ1])
    (by linarith only [hxh1] : 0 < x_h)
    (f := f) (f' := f') (f'' := fun x => (a * x * f' x - (μ - E x) * f x) / ν)
    (fun x hx => (hDir.hode x (by linarith only [hxh1, hx])).1)
    (fun x hx => (hDir.hode x (by linarith only [hxh1, hx])).2)
    (fun x _ => by
      have hν0 : 0 < ν := by linarith only [hν1]
      field_simp [hν0.ne']
      ring)
    (fun x hx => (hDir.hE x (by linarith only [hxh1, hx])).1)
    (fun x hx => (hDir.henv x (by linarith only [hxh1, hx])).1)
    ⟨f 0, 1, fun x hx => by
      have h1 := (hDir.henv x (by linarith only [hxh1, hx])).2
      have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hxh1, hx]) (by norm_num)
      rw [Real.rpow_one] at h2
      simpa [pow_one] using h1.trans (mul_le_mul_of_nonneg_left h2 (hDir.henv 0 le_rfl).1.le)⟩
  have hf_gr : ∀ x ≥ x_h, f x ≤ f x_h * (1 + x) ^ (1 / 4 : ℝ) := fun x hx => by
    have h1 := (htail.2 x hx).2
    have h2 : 1 ≤ x / x_h := (one_le_div (by linarith only [hxh1])).mpr hx
    have h3 : x / x_h ≤ 1 + x := by rw [div_le_iff₀ (by linarith only [hxh1])]; nlinarith only [hxh1, hx]
    have h4 : (x / x_h) ^ (μ / a) ≤ (x / x_h) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2 (by rw [div_le_iff₀ ha]; linarith only [ha800, hμ1])
    have h5 : (x / x_h) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left (h4.trans h5) (hDir.henv x_h (by linarith only [hxh1])).1.le)
  -- Step 5: zero-flux derivative bounds
  have hA0 : 0 ≤ A := by
    simp only [A]
    have : 0 ≤ 2 * f x_h * Cv := mul_nonneg (mul_nonneg zero_le_two (hDir.henv x_h (by linarith only [hxh1])).1.le)
      (by simp only [Cv]; linarith only [abs_nonneg (v x_h), show 0 ≤ M_Fu by positivity])
    have : 0 ≤ 8 * M_Fu * Ps ^ (-H₂) / a := by positivity
    have : 0 ≤ Ps ^ (-H₂) := Real.rpow_nonneg hPs0.le _
    linarith only [abs_nonneg (u x_h), ‹0 ≤ 2 * f x_h * Cv›, ‹0 ≤ 8 * M_Fu * Ps ^ (-H₂) / a›, ‹0 ≤ Ps ^ (-H₂)›]
  have hCv0 : 0 ≤ Cv := by simp only [Cv]; linarith only [abs_nonneg (v x_h), show 0 ≤ M_Fu by positivity]
  have hderivs := hot_forced_derivs_at (H₂ := H₂) hDir ha800 hμ0 hμ1 hlam1 hxh1 hA0 hCv0
    (by positivity) (by positivity) (hPE ▸ hPEc).continuousOn
    (hPFc.continuousOn.congr fun x hx => (hPF x hx).symm)
    hFuc hFvc (fun x hx => (hu_ode x hx).1) hu2' (fun x hx => (hv_ode x hx).1) hv2'
    huv_hot hFu_xh hFv_xh hf_gr
  -- Assemble all 5 bounds into `C_out * (a + 1) ^ k_out`
  have hS1 : 1 ≤ C_W + C_F + C_hot + 1 := by linarith only [hCW0, hCF0, hChot0]
  have hS2_1 : 1 ≤ (C_W + C_F + C_hot + 1) ^ 2 := one_le_pow₀ hS1
  have hCl1 : 1 ≤ C_lam + 1 := by linarith only [hClam0]
  have hP2_H : Ps ^ 2 * Ps ^ (-H₂) ≤ Ps ^ (-H) := by
    rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]
    exact Real.rpow_le_rpow_of_exponent_le hPs1 (by push_cast; linarith only [hH2_H5])
  have hP_H2_H : Ps ^ (-H₂) ≤ Ps ^ (-H) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hH2_H5])
  have hP2_fH : Ps ^ 2 * f x_h ≤ Ps ^ (-H) := by
    calc Ps ^ 2 * f x_h ≤ Ps ^ 2 * Ps ^ (-(H₂ + 10)) := mul_le_mul_of_nonneg_left hfxh (sq_nonneg Ps)
      _ = Ps ^ (2 - (H₂ + 10)) := by rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]; simp [sub_eq_add_neg]
      _ ≤ Ps ^ (-H) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hH2_H5])
  have hP2_f1 : Ps ^ 2 * f x_h ≤ Ps ^ (-1 : ℝ) := by
    calc Ps ^ 2 * f x_h ≤ Ps ^ 2 * Ps ^ (-(H₂ + 10)) := mul_le_mul_of_nonneg_left hfxh (sq_nonneg Ps)
      _ = Ps ^ (2 - (H₂ + 10)) := by rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]; simp [sub_eq_add_neg]
      _ ≤ Ps ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hH2_9])
  have hP2_A1 : Ps ^ 2 * Ps ^ (-H₂) ≤ Ps ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]
    exact Real.rpow_le_rpow_of_exponent_le hPs1 (by push_cast; linarith only [hH2_9])
  have hkm_kout : (a + 1) ^ k_m ≤ (a + 1) ^ k_out := pow_le_pow_right₀ hT1 (by simp only [k_out, k_m]; omega)
  have h2km_kout : (a + 1) ^ (2 * k_m + 1) ≤ (a + 1) ^ k_out := pow_le_pow_right₀ hT1 (by simp only [k_out, k_m]; omega)
  have hkm4_kout : (a + 1) ^ (k_m + 4) ≤ (a + 1) ^ k_out := pow_le_pow_right₀ hT1 (by simp only [k_out, k_m]; omega)
  have hCv_out : Cv ≤ 3 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_m := by
    have h1 : 2 * C_W + C_hot + 1 ≤ 3 * (C_W + C_F + C_hot + 1) ^ 2 := by
      have : 2 * C_W + C_hot + 1 ≤ 3 * (C_W + C_F + C_hot + 1) := by linarith only [hCW0, hCF0, hChot0]
      nlinarith only [this, hS1]
    exact hCv_le.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hKu_bd : 2 * (20 * Ps ^ 2 * A + 2 * A + 20 * Ps ^ 2 * f x_h * Cv + M_Fu * Ps ^ (-H₂)) ≤
      10 ^ 20 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) := by
    have t1 : 20 * Ps ^ 2 * A ≤ 20 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) := by
      calc 20 * Ps ^ 2 * A
          ≤ 20 * Ps ^ 2 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂)) :=
            mul_le_mul_of_nonneg_left hA_poly (by positivity)
        _ = 20 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * (Ps ^ 2 * Ps ^ (-H₂)) := by ring
        _ ≤ 20 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2km_kout (by positivity)) hP2_H (by positivity) (by positivity)
    have t2 : 2 * A ≤ 2 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) := by
      calc 2 * A ≤ 2 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂)) :=
            mul_le_mul_of_nonneg_left hA_poly zero_le_two
        _ ≤ 2 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) := by
            rw [show 2 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂)) =
              2 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂) by ring]
            exact mul_le_mul (mul_le_mul_of_nonneg_left h2km_kout (by positivity)) hP_H2_H (by positivity) (by positivity)
    have t3 : 20 * Ps ^ 2 * f x_h * Cv ≤ 60 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) := by
      calc 20 * Ps ^ 2 * f x_h * Cv = 20 * (Ps ^ 2 * f x_h) * Cv := by ring
        _ ≤ 20 * Ps ^ (-H) * (3 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP2_fH (by norm_num)) hCv_out hCv0 (by positivity)
        _ = 60 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_m * Ps ^ (-H) := by ring
        _ ≤ 60 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkm_kout (by positivity)) (by positivity)
    have t4 : M_Fu * Ps ^ (-H₂) ≤ (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) := by
      have h1 : C_hot ≤ (C_W + C_F + C_hot + 1) ^ 2 :=
        (show C_hot ≤ C_W + C_F + C_hot + 1 by linarith only [hCW0, hCF0]).trans (by nlinarith only [hS1])
      exact mul_le_mul (hMFu_le.trans (mul_le_mul h1 hkm_kout (by positivity) (by positivity))) hP_H2_H
        (by positivity) (by positivity)
    have hpos : 0 ≤ (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H) := by positivity
    linarith only [t1, t2, t3, t4, hpos]
  have hKv_bd : |lam| * Cv + 40 * Ps ^ 2 * f x_h * Cv + 40 * Ps ^ 2 * A + M_Fu * Ps ^ (-1 : ℝ) ≤
      10 ^ 20 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by
    have hPinv : Ps⁻¹ = Ps ^ (-1 : ℝ) := (Real.rpow_neg_one Ps).symm
    have t1 : |lam| * Cv ≤ 3 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by
      have hlam' : |lam| ≤ (C_lam + 1) * (a + 1) ^ 4 * Ps ^ (-1 : ℝ) := by
        rw [← hPinv, ← div_eq_mul_inv]
        exact hlamP.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only) (by positivity)) hPs0.le)
      calc |lam| * Cv ≤ ((C_lam + 1) * (a + 1) ^ 4 * Ps ^ (-1 : ℝ)) * (3 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_m) :=
            mul_le_mul hlam' hCv_out hCv0 (by positivity)
        _ = 3 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * ((a + 1) ^ k_m * (a + 1) ^ 4) * Ps ^ (-1 : ℝ) := by ring
        _ = 3 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ (k_m + 4) * Ps ^ (-1 : ℝ) := by rw [pow_add]
        _ ≤ 3 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkm4_kout (by positivity)) (by positivity)
    have t2 : 40 * Ps ^ 2 * f x_h * Cv ≤
        120 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by
      calc 40 * Ps ^ 2 * f x_h * Cv = 40 * (Ps ^ 2 * f x_h) * Cv := by ring
        _ ≤ 40 * Ps ^ (-1 : ℝ) * (3 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP2_f1 (by norm_num)) hCv_out hCv0 (by positivity)
        _ = 120 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_m * Ps ^ (-1 : ℝ) := by ring
        _ ≤ 120 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by
            have h1 : 120 * (C_W + C_F + C_hot + 1) ^ 2 ≤ 120 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) :=
              le_mul_of_one_le_right (by positivity) hCl1
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hkm_kout (by positivity) (by positivity)) (by positivity)
    have t3 : 40 * Ps ^ 2 * A ≤
        40 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by
      have h1 : 40 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 ≤
          40 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) :=
        le_mul_of_one_le_right (by positivity) hCl1
      calc 40 * Ps ^ 2 * A
          ≤ 40 * Ps ^ 2 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * Ps ^ (-H₂)) :=
            mul_le_mul_of_nonneg_left hA_poly (by positivity)
        _ = 40 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ (2 * k_m + 1) * (Ps ^ 2 * Ps ^ (-H₂)) := by ring
        _ ≤ 40 * 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) :=
            mul_le_mul (mul_le_mul h1 h2km_kout (by positivity) (by positivity)) hP2_A1 (by positivity) (by positivity)
    have t4 : M_Fu * Ps ^ (-1 : ℝ) ≤
        (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by
      have h1 : C_hot ≤ (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) :=
        ((show C_hot ≤ C_W + C_F + C_hot + 1 by linarith only [hCW0, hCF0]).trans (by nlinarith only [hS1])).trans
          (le_mul_of_one_le_right (by positivity) hCl1)
      exact mul_le_mul_of_nonneg_right (hMFu_le.trans (mul_le_mul h1 hkm_kout (by positivity) (by positivity)))
        (by positivity)
    have hpos : 0 ≤ (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by positivity
    linarith only [t1, t2, t3, t4, hpos]
  -- Combine all 5 conclusions at `x ≥ x_h` (using `4 / a ≤ 1 / 200` from `a ≥ 800`)
  have h4a : 4 / a ≤ 1 / 200 := by rw [div_le_div_iff₀ ha (by norm_num)]; linarith only [ha800]
  have h24 : 2 / a ≤ 4 / a := div_le_div_of_nonneg_right (by norm_num) ha.le
  have hfh0 : 0 ≤ f x_h := (hDir.henv x_h (by linarith only [hxh1])).1.le
  have hKu_nonneg : 0 ≤ 2 * (20 * Ps ^ 2 * A + 2 * A + 20 * Ps ^ 2 * f x_h * Cv + M_Fu * Ps ^ (-H₂)) :=
    mul_nonneg zero_le_two (add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity))
      (mul_nonneg hMFu0 (Real.rpow_nonneg hPs0.le _)))
  have hKv_nonneg : 0 ≤ |lam| * Cv + 40 * Ps ^ 2 * f x_h * Cv + 40 * Ps ^ 2 * A + M_Fu * Ps ^ (-1 : ℝ) :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hCv0) (by positivity)) (by positivity))
      (mul_nonneg hMFu0 (Real.rpow_nonneg hPs0.le _))
  intro x hx
  have h1x0 : 0 ≤ 1 + x := by linarith only [hxh1, hx]
  obtain ⟨hu_x, hv_x⟩ := huv_hot x hx
  obtain ⟨hu'_x, hxu'_x, hv'_x, hxv'_x⟩ := hderivs x hx
  have hKu_a : (4 / a) * (2 * (20 * Ps ^ 2 * A + 2 * A + 20 * Ps ^ 2 * f x_h * Cv + M_Fu * Ps ^ (-H₂))) ≤
      (1 / 2) * C_out * (a + 1) ^ k_out * Ps ^ (-H) := by
    have h1 := mul_le_mul h4a hKu_bd hKu_nonneg (by norm_num)
    have h2 : (1 / 200 : ℝ) * (10 ^ 20 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H)) ≤
        (1 / 2) * C_out * (a + 1) ^ k_out * Ps ^ (-H) := by
      have hc : (1 / 200 : ℝ) * 10 ^ 20 * (C_W + C_F + C_hot + 1) ^ 2 ≤
          (1 / 2) * (10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1)) := by
        have hnum : (1 / 200 : ℝ) * 10 ^ 20 ≤ (1 / 2) * 10 ^ 19 := by norm_num
        have hpos : 0 ≤ (C_W + C_F + C_hot + 1) ^ 2 := sq_nonneg _
        calc (1 / 200 : ℝ) * 10 ^ 20 * (C_W + C_F + C_hot + 1) ^ 2
            ≤ ((1 / 2) * 10 ^ 19) * (C_W + C_F + C_hot + 1) ^ 2 := mul_le_mul_of_nonneg_right hnum hpos
          _ ≤ ((1 / 2) * 10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2) * (C_lam + 1) :=
              le_mul_of_one_le_right (mul_nonneg (by norm_num) hpos) hCl1
          _ = (1 / 2) * (10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1)) := by
              rw [mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hT0.le k_out) (Real.rpow_nonneg hPs0.le (-H)))
      have he1 : (1 / 200 : ℝ) * (10 ^ 20 * (C_W + C_F + C_hot + 1) ^ 2 * (a + 1) ^ k_out * Ps ^ (-H)) =
          (1 / 200 : ℝ) * 10 ^ 20 * (C_W + C_F + C_hot + 1) ^ 2 * ((a + 1) ^ k_out * Ps ^ (-H)) := by
        generalize (10 ^ 20 : ℝ) = c; ring
      have he2 : (1 / 2) * C_out * (a + 1) ^ k_out * Ps ^ (-H) =
          (1 / 2) * (10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1)) * ((a + 1) ^ k_out * Ps ^ (-H)) := by
        simp only [C_out]; generalize (10 ^ 19 : ℝ) = c; ring
      rw [he1, he2]; exact hmul
    exact h1.trans h2
  have hKu_a2 : (2 / a) * (2 * (20 * Ps ^ 2 * A + 2 * A + 20 * Ps ^ 2 * f x_h * Cv + M_Fu * Ps ^ (-H₂))) ≤
      (1 / 2) * C_out * (a + 1) ^ k_out * Ps ^ (-H) :=
    (mul_le_mul_of_nonneg_right h24 hKu_nonneg).trans hKu_a
  have hA_half : A ≤ (1 / 2) * C_out * (a + 1) ^ k_out * Ps ^ (-H) := by
    have hc : 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2 ≤ (1 / 2) * C_out := by
      simp only [C_out]
      have hnum : (10 ^ 18 : ℝ) ≤ (1 / 2) * 10 ^ 19 := by norm_num
      calc 10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2
          ≤ ((1 / 2) * 10 ^ 19) * (C_W + C_F + C_hot + 1) ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ ((1 / 2) * 10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2) * (C_lam + 1) :=
            le_mul_of_one_le_right (mul_nonneg (by norm_num) (sq_nonneg _)) hCl1
        _ = (1 / 2) * (10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1)) := by
            rw [mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ)]
    exact hA_poly.trans (mul_le_mul (mul_le_mul hc h2km_kout (by positivity) (by positivity)) hP_H2_H
      (by positivity) (by positivity))
  have hKv_a : (4 / a) * (|lam| * Cv + 40 * Ps ^ 2 * f x_h * Cv + 40 * Ps ^ 2 * A + M_Fu * Ps ^ (-1 : ℝ)) ≤
      C_out * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by
    have h1 := mul_le_mul h4a hKv_bd hKv_nonneg (by norm_num)
    have h2 : (1 / 200 : ℝ) * 10 ^ 20 ≤ 10 ^ 19 := by norm_num
    have hpos : 0 ≤ (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h2 hpos
    have he1 : (1 / 200 : ℝ) * (10 ^ 20 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ)) =
        ((1 / 200 : ℝ) * 10 ^ 20) * ((C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ)) := by
      generalize (10 ^ 20 : ℝ) = c; ring
    have he2 : C_out * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) =
        10 ^ 19 * ((C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) * (a + 1) ^ k_out * Ps ^ (-1 : ℝ)) := by
      simp only [C_out]; generalize (10 ^ 19 : ℝ) = c; ring
    exact h1.trans (by rw [he1, he2]; exact h3)
  have hKv_a2 : (2 / a) * (|lam| * Cv + 40 * Ps ^ 2 * f x_h * Cv + 40 * Ps ^ 2 * A + M_Fu * Ps ^ (-1 : ℝ)) ≤
      C_out * (a + 1) ^ k_out * Ps ^ (-1 : ℝ) :=
    (mul_le_mul_of_nonneg_right h24 hKv_nonneg).trans hKv_a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hu_x.trans (mul_le_mul_of_nonneg_right hA_half (Real.rpow_nonneg h1x0 _))
    have h2 := hxu'_x.trans (mul_le_mul_of_nonneg_right hKu_a2 (Real.rpow_nonneg h1x0 _))
    linarith only [h1, h2]
  · have h1 := hu'_x.trans (mul_le_mul_of_nonneg_right hKu_a (Real.rpow_nonneg h1x0 _))
    have hpos : 0 ≤ C_out * (a + 1) ^ k_out * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) := by positivity
    linarith only [h1, hpos]
  · have hc : 3 * (C_W + C_F + C_hot + 1) ^ 2 ≤ C_out := by
      simp only [C_out]
      have hnum : (3 : ℝ) ≤ 10 ^ 19 := by norm_num
      exact (mul_le_mul_of_nonneg_right hnum (sq_nonneg _)).trans
        (le_mul_of_one_le_right (mul_nonneg (by norm_num) (sq_nonneg _)) hCl1)
    have h1 := hCv_out.trans (mul_le_mul hc hkm_kout (by positivity) (by positivity))
    exact hv_x.trans (mul_le_mul_of_nonneg_right h1 h1x0)
  · exact hxv'_x.trans (mul_le_mul_of_nonneg_right hKv_a2 h1x0)
  · exact hv'_x.trans hKv_a

/-! ### Section 6: Complete family theorem `centralenvv4_hot_family` (Theorem `centralenvv4:hot`) -/

set_option maxHeartbeats 1600000 in
/-- **Complete Theorem `centralenvv4:hot` for the constructed family** (`paper.txt` lines
17845–18018): for every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, strip width
`K_strip ≥ 0`, hot decay exponent `H > 0`, eigenvalue-derivative polynomial bound `(C_ld, k_ld)`,
and column polynomial bound `(C_W, k_W)`, there exists a fixed hot cut `K_H ≥ K_strip` such that
for all sufficiently large `β`, EVERY real solution `W_i ∈ (ouDomain ha)²` of the differentiated
eigen-equation `(λ_i - 𝓛) W_i = F_i = (𝓛̇ - λ̇_i) φ_i` (`i ∈ {s, amp}`) with
`‖W_i‖_{X²} ≤ C_W (a + 1)^{k_W}` and strip values `≤ C_W (a + 1)^{k_W}` on `I_{K_H}` satisfies,
for ALL `x ≥ x_h = x(K_H log P)` (including `x → ∞`):
* `|U_i(x)| + |D U_i(x)| ≤ C_H (a + 1)^{k_H} P^{-H} (1 + x)^{5/4}` (`centralenvv4:hotfuel`),
* `|U_i'(x)| ≤ C_H (a + 1)^{k_H} P^{-H} (1 + x)^{1/4}`,
* `|V_i(x)| ≤ C_H (a + 1)^{k_H} (1 + x)` (`centralenvv4:hottemp`),
* `|D V_i(x)| ≤ C_H (a + 1)^{k_H} P^{-1} (1 + x)` and `|V_i'(x)| ≤ C_H (a + 1)^{k_H} P^{-1}`. -/
theorem centralenvv4_hot_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ r K_strip H C_ld C_W : ℝ} {k_ld k_W : ℕ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (_hK_strip : 0 ≤ K_strip)
    (hH0 : 0 < H) (hCld0 : 0 ≤ C_ld) (hCW0 : 0 ≤ C_W) :
    ∃ (K_H C_H : ℝ) (k_H : ℕ),
      K_strip ≤ K_H ∧ 100 ≤ K_H ∧ 0 ≤ C_H ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (Ps lamS lamA a' z' μ' : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          let a := (mZero K K' β ν).2.2.2.1
          let aDot := β * a'
          let μDot := β * μ'
          let wD := wDot K K' ν β
          let rD := rDot K K' ν β
          let x_h := xof Ps innerC0 (K_H * Real.log Ps)
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ a ∧ 100 ≤ Ps ∧
          HasDerivAt (fun b => (mZero K K' b ν).2.2.2.1) a' β ∧
          HasDerivAt (fun b => (mZero K K' b ν).2.2.1) z' β ∧
          HasDerivAt (fun b => mMu K ν (mZero K K' b ν).2.2.2.1 (mZero K K' b ν).2.2.1) μ' β ∧
          lamS < 0 ∧ |lamS| ≤ 1 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
            (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
          ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1 ∧
          star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS ∧
          |lamA| ≤ 1 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
            (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
          ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1 ∧
          star (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA ∧
          ψA (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1 ∧
          1 ≤ x_h ∧ x_h ≤ 3 / 2 ∧
          -- Weak differentiated column `W_s`:
          (∀ (lamDotS : ℝ) (W : (ouDomain ha).prod (ouDomain ha)),
            |lamDotS| ≤ C_ld * (a + 1) ^ k_ld / Ps →
            star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = W →
            (lamS : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
              coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
                (Pr.Rm (ν := ν) (by linarith)) W =
              forcingVec ha Pr ν aDot μDot lamDotS wD rD φS →
            ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ C_W * (a + 1) ^ k_W →
            (∀ η : ℝ, |η| ≤ K_H * Real.log Ps →
              ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
              ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤
                C_W * (a + 1) ^ k_W) →
            ∀ x ≥ x_h,
              let U := fun t => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re
              let U' := fun t => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re
              let V := fun t => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re
              let V' := fun t => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re
              |U x| + |x * U' x| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
              |U' x| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
              |V x| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
              |x * V' x| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) * (1 + x) ∧
              |V' x| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ)) ∧
          -- Amplitude differentiated column `W_amp`:
          (∀ (lamDotA : ℝ) (W : (ouDomain ha).prod (ouDomain ha)),
            |lamDotA| ≤ C_ld * (a + 1) ^ k_ld / Ps →
            star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = W →
            (lamA : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
              coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
                (Pr.Rm (ν := ν) (by linarith)) W =
              forcingVec ha Pr ν aDot μDot lamDotA wD rD φA →
            ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ C_W * (a + 1) ^ k_W →
            (∀ η : ℝ, |η| ≤ K_H * Real.log Ps →
              ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
              ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤
                C_W * (a + 1) ^ k_W) →
            ∀ x ≥ x_h,
              let U := fun t => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re
              let U' := fun t => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re
              let V := fun t => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re
              let V' := fun t => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re
              |U x| + |x * U' x| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
              |U' x| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
              |V x| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
              |x * V' x| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) * (1 + x) ∧
              |V' x| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ)) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  let H₂ : ℝ := max (H + 5) 9
  let H₁ : ℝ := H₂ + 3
  have hH1_pos : 0 < H₁ := by simp only [H₁, H₂]; positivity
  obtain ⟨K_s, C_B, C_F, C_hot, C_cold, C_str, C_h, N_mode, N_D, KA, KN, Cq,
      _, hKs100, _, _, hCF0, hChot0, _, _, _, _, _, _, _, _, β_for, hfor⟩ :=
    centralenvv4_forcing_family hF hν1 hν2 hN₀ hr0 hr le_rfl hH1_pos hCld0
  obtain ⟨β_vel, hvel⟩ := fixedCut_sharp hF
  let K_H : ℝ := max (max K_strip (K_s + 200 * (H₂ + 7))) (50 * (H₂ + 11))
  have hKH_strip : K_strip ≤ K_H := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKH_s : K_s + 200 * (H₂ + 7) ≤ K_H := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKH_50 : 50 * (H₂ + 11) ≤ K_H := le_max_right _ _
  have hKH100 : 100 ≤ K_H := le_trans (by linarith only [hKs100, show (0 : ℝ) < H₂ + 7 by simp only [H₂]; positivity]) hKH_s
  let C_lam : ℝ := max (2 / (1 - ν)) (12 * N₀)
  have hClam0 : 0 ≤ C_lam := le_trans (by positivity) (le_max_left _ _)
  let k_F : ℕ := max k_ld 27 + 2
  let k_hot : ℕ := max k_ld 4 + 22
  let k_H : ℕ := 2 * max (max k_W k_F) k_hot + 8
  let C_H : ℝ := 10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1)
  have hCH0 : 0 ≤ C_H := by positivity
  obtain ⟨A_thr, hA_thr800, hA_thr⟩ := hot_forced_scale_thresholds
    (K_s := K_s) (K_H := K_H) (C_aux := 40 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2))
    (k_aux := 2 * max (max k_W k_F) k_hot + 4) (H := H)
    (by linarith only [hKs100]) (by linarith only [hKH100]) (by positivity) hH0
  let β_0 : ℝ := max (max β_for β_vel) (Real.exp A_thr + 2)
  refine ⟨K_H, C_H, k_H, hKH_strip, hKH100, hCH0, β_0, fun β hβ => ?_⟩
  have hβ_for : β_for ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ_vel : β_vel ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ_exp : Real.exp A_thr + 2 ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha, Pr, _R, Ps, lamS, lamA, a', z', μ', φS, φA, ψA,
      hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs100, hDir,
      ha_d, hz_d, hμ_d, _haDot_bd, _hμDot_bd,
      hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star,
      _hlamA_μ, hlamA_le1, hlamA_rad, hrad_le, hφA_eig, hφA0, _hφA_hi, hφA_star, hψA_1, _hψA_norm,
      _hφS_modes, _hφA_modes, _hS_hot4, _hA_hot4, _hS_dil, _hA_dil, hforS, hforA⟩ := hfor β hβ_for
  obtain ⟨_, _, _, _, _, _, hμ_pos, hlogβ_le_a, _, _, _⟩ := hvel β hβ_vel ν ⟨hν1, hν2.le⟩
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have ha_ge_thr : A_thr ≤ (mZero K K' β ν).2.2.2.1 := by
    have h1 : A_thr ≤ Real.log β := by
      rw [Real.le_log_iff_exp_le (by linarith only [Real.exp_pos A_thr, hβ_exp])]; linarith only [hβ_exp]
    exact h1.trans hlogβ_le_a
  obtain ⟨hP_drift, hP_s1, hP_xh32, hP_exp3, hP_aux⟩ :=
    hA_thr _ ha_ge_thr Ps hDir.hPa.1 hDir.hPa.2
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμ_pos
  have hμ1 : Pr.μ ≤ 1 := by
    have h1 := hDir.hμ.2
    have hνi : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
    have hP_le : Ps ^ (-(1 / ν)) ≤ Ps ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs100]) (by linarith only [hνi])
    rw [Real.rpow_neg_one] at hP_le
    have h3 : 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ Ps := by
      have ha8 : 800 ≤ (mZero K K' β ν).2.2.2.1 := ha800
      have h14 := Real.pow_div_factorial_le_exp ((mZero K K' β ν).2.2.2.1 / 3) (by linarith only [ha8]) 14
      have hf14 : (Nat.factorial 14 : ℝ) = 87178291200 := by norm_num [Nat.factorial]
      rw [hf14] at h14
      have ha6 : (266 : ℝ) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 / 3) ^ 14 := by
        have h8 := pow_le_pow_left₀ (by norm_num) (show (266 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 / 3 by linarith only [ha8]) 8
        have he : ((mZero K K' β ν).2.2.2.1 / 3) ^ 14 =
            ((mZero K K' β ν).2.2.2.1 / 3) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 := by ring
        rw [he]; exact mul_le_mul_of_nonneg_right h8 (pow_nonneg (by linarith only [ha8]) 6)
      have hnum : 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 ≤
          (266 : ℝ) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 / 87178291200 := by
        have : (266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200) ≥ 10 ^ 5 := by norm_num
        have he : (266 : ℝ) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 / 87178291200 =
            ((266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200)) * (mZero K K' β ν).2.2.2.1 ^ 6 := by ring
        rw [he]; exact mul_le_mul_of_nonneg_right this (pow_nonneg ha.le 6)
      have hdiv := div_le_div_of_nonneg_right ha6 (by norm_num : (0 : ℝ) ≤ 87178291200)
      exact (show 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ Real.exp ((mZero K K' β ν).2.2.2.1 / 3) by
        linarith only [hnum, hdiv, h14]).trans hDir.hPa.1
    calc Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps ^ (-(1 / ν)) := h1
      _ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps⁻¹ :=
          mul_le_mul_of_nonneg_left hP_le (mul_nonneg (by norm_num) (pow_nonneg ha.le 6))
      _ ≤ Ps * Ps⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hPs0.le)
      _ = 1 := mul_inv_cancel₀ hPs0.ne'
  have hlamS_P : |lamS| ≤ C_lam * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 / Ps := by
    have h1 := (abs_le.mp hlamS_asymp).1
    have h2 : |lamS| * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) ≤ 3 / 2 := by
      rw [abs_of_neg hlamS_neg]; linarith only [h1]
    have h3 : |lamS| ≤ 2 / (1 - ν) * (mZero K K' β ν).2.2.2.1 ^ 4 / Ps := by
      have hpos : 0 < (1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4 := by positivity
      have h4 := (le_div_iff₀ hpos).mpr h2
      have h5 : (3 / 2) / ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) =
          (3 / 2) / (1 - ν) * (mZero K K' β ν).2.2.2.1 ^ 4 / Ps := by
        field_simp [h1mν.ne', hPs0.ne', ha.ne']
      rw [h5] at h4
      exact h4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) h1mν.le) (by positivity)) hPs0.le)
    exact h3.trans (div_le_div_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ ha.le (by linarith only) 4) (by positivity) hClam0) hPs0.le)
  have hlamA_P : |lamA| ≤ C_lam * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 / Ps := by
    have h1 : |lamA| ≤ 12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps := hlamA_rad.le.trans hrad_le
    have ha24 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 :=
      (pow_le_pow_left₀ ha.le (by linarith only) 2).trans (pow_le_pow_right₀ (by linarith only [ha800]) (by norm_num))
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul (le_max_right _ _) ha24 (by positivity) hClam0) hPs0.le)
  have hxh1 : 1 ≤ xof Ps innerC0 (K_H * Real.log Ps) := by
    have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg (by linarith only [hPs100])
    have h1 : xof Ps innerC0 (K_s * Real.log Ps) ≤ xof Ps innerC0 (K_H * Real.log Ps) := by
      unfold xof
      have := mul_le_mul_of_nonneg_right (show K_s ≤ K_H by linarith only [hKH_s, show (0 : ℝ) < H₂ + 7 by simp only [H₂]; positivity]) hlog0
      have := div_le_div_of_nonneg_right (show K_s * Real.log Ps - innerC0 ≤ K_H * Real.log Ps - innerC0 by linarith only [this]) hPs0.le
      linarith only [this]
    exact hP_s1.trans h1
  refine ⟨ha, Pr, Ps, lamS, lamA, a', z', μ', φS, φA, ψA,
    hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs100, ha_d, hz_d, hμ_d,
    hlamS_neg, hlamS_le1, hφS_eig, hφS_norm, hφS_star,
    hlamA_le1, hφA_eig, hφA0, hφA_star, hψA_1, hxh1, hP_xh32, ?_, ?_⟩
  · intro lamDotS W hlamDotS hstar heq hW_norm hW_strip
    obtain ⟨hFuc, hFvc, hF1_ae, hF2_ae, _, hF_norm, hF_hot, _, _, _⟩ := hforS lamDotS hlamDotS
    exact centralenvv4_hot_column_at (k_W := k_W) (k_F := k_F) (k_hot := k_hot)
      Pr ha ha800 hν1 hν2 hDir rfl (fun _ _ => rfl) rfl hPEc hPFc hPs100 hμ0 hμ1 hlamS_le1 hlamS_P
      hH0 hCW0 hCF0 hChot0 hClam0 (by linarith only [hKs100]) hKH_s hKH_50 hP_drift hP_s1 hP_xh32 hP_exp3
      hP_aux W hstar _ hFuc hFvc hF1_ae hF2_ae heq hW_norm hW_strip hF_norm
      (fun x hx => ⟨(hF_hot x hx).1, (hF_hot x hx).2.1⟩)
  · intro lamDotA W hlamDotA hstar heq hW_norm hW_strip
    obtain ⟨hFuc, hFvc, hF1_ae, hF2_ae, _, hF_norm, hF_hot, _, _, _⟩ := hforA lamDotA hlamDotA
    exact centralenvv4_hot_column_at (k_W := k_W) (k_F := k_F) (k_hot := k_hot)
      Pr ha ha800 hν1 hν2 hDir rfl (fun _ _ => rfl) rfl hPEc hPFc hPs100 hμ0 hμ1 hlamA_le1 hlamA_P
      hH0 hCW0 hCF0 hChot0 hClam0 (by linarith only [hKs100]) hKH_s hKH_50 hP_drift hP_s1 hP_xh32 hP_exp3
      hP_aux W hstar _ hFuc hFvc hF1_ae hF2_ae heq hW_norm hW_strip hF_norm
      (fun x hx => ⟨(hF_hot x hx).1, (hF_hot x hx).2.1⟩)

end HotForcedEngine

end ThermoBlowup.CentralSp
