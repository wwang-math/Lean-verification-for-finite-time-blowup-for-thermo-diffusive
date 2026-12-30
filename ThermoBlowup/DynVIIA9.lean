/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 9): Infrastructure & Master Row Lemmas for `#35 fimiv7:interior`

Defines:
- `fimiv7_interior_statement''`: repaired Theorem `#35 fimiv7:interior` (adding `2 ≤ ρ → pExp ρ < ν⁻¹ →`
  and the `(Ncut : PosPoly) (mcut : ℕ)` pointwise polynomial envelope on `cutResU'/V'` per
  `paper.txt` lines 26628 & 25004),
- `Need.interior_parts34`: minimal remaining uncounted Parts III–IV interface (`geomprepv4:prepared`,
  `centralenvv4:prepared`, `mixedsourcev4:Mprepared`, `centralgraphv4:rows`, `mixedsourcev4:gaussian`,
  and `artificialv4:impulse`),
- Unconditional `formDomain` Minkowski inequality + analytic semigroup `O(|s - t|^{-1/2})`
  form-norm smoothing proving `R10.pairFormDomain Ds.ha (∫ t in Icc s₀ S, fInt t).1`,
- Unconditional `interiorTheta_tendsto_zero`, two-sided `exp (c * a)` slow-path comparability,
  `isSlowPathOnPow_exp`, and `factorJ_ratio_bounds`,
- Unconditional joint-measurability derivative helper, `(T1)+(T2)` strip-supremum upgrade
  `stripSup_upgrade_of_T1_T2`, and Row A2b annulus-difference prepared/envelope bound
  `annDiff_prep_and_env`,
- Reusable master row lemmas `prepared_row_with_proj_bound` and `central_impulse_path_bound`.
-/
import ThermoBlowup.DynVIIA8
import ThermoBlowup.DynVI_5
import ThermoBlowup.FimiDensity
import ThermoBlowup.RedThermAnnulus

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.VIIA

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. Repaired statement `fimiv7_interior_statement''` and Parts III–IV interface -/

/-- **Repaired Theorem `#35 fimiv7:interior` (paper line 26625).**
Repairs two genuine missing hypotheses in `fimiv7_interior_statement'` (`DynStmtR4.lean:894–935`):
1. Adds `2 ≤ ρ → pExp ρ < ν⁻¹ →` so that `interiorTheta ν ρ M₀ Nθ H' → 0` as `β → ∞`
   (without `pExp ρ < ν⁻¹`, e.g. `ρ = 2, ν = 3/4`, `μ √P / Δ ~ β^{+1/6} → +∞`).
2. Adds the paper's pointwise polynomial envelope on `cutResU'/V'` (`Ncut : PosPoly`, `mcut : ℕ`,
   `paper.txt` lines 26628 & 25004) needed for `filteredprepv6:nearby` / `trajsourcev6:theorem`
   transfer across `a_t > a_s`. -/
def fimiv7_interior_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 0 < H' →
    ∃ (Nθ : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      (Tendsto (fun β =>
          let y0 : ChartState := ⟨β, C.Kminus, 0, 0, 0⟩
          interiorTheta ν ρ M₀ Nθ H' y0) atTop (𝓝 0)) ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H') ∧
          ∀ x ≥ 0,
            |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤
              Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ mcut) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let fInt : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              Ss.splitKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
            else 0
          let intOut : AugSpace as := ∫ t in Icc s₀ S, fInt t
          let atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
          let kDeriv : ℂ := (Ps : ℂ) * Ss.ellCLM intOut.1 + atomK'
          IntegrableOn fInt (Icc s₀ S) ∧
          Js * Ss.augYNormWithDeriv C.M intOut kDeriv ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs ∧
          Js * ‖intOut.1‖ ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Ps * Δs

namespace Need

/-- **Minimal remaining uncounted Parts III–IV facts for `#35 fimiv7:interior`**:
- `geomprepv4:prepared`: `F_a / P²`, `Ḟ_a / P²`, nearby `C2` profile difference, and joint
  measurability of `refFaDotU/V`, `refSdotU/V`, `refFaU/V`, `refF0U`;
- `centralenvv4:prepared`, `mixedsourcev4:Mprepared`, `centralgraphv4:rows`, `mixedsourcev4:gaussian`:
  envelopes for `φ_i`, `M_i = Q φ̇_i`, operator bound on `ψ̇_i`, nearby Gaussian transfer of `ψ_{i,s}(R_t)`,
  and joint measurability of modal fields/pairings;
- `artificialv4:impulse`: exponential-weighted `𝒴` and `X²` time-moment gains for the frozen central
  impulse `Ss.splitKernel τ (Ss.phi i, 0)`.
(Zero `prepFnNorm` hypotheses appear without `IsPrepFinite`: every `prepFnNorm` here is a conclusion
on concrete profile/mode vectors.) -/
def interior_parts34 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (σimp β₀ : ℝ) (Nimp : ℕ → PosPoly),
    0 < σimp ∧ βmin ≤ β₀ ∧ 4 < β₀ ∧
    -- (1) Geometric profile prepared bounds & pointwise envelopes (`geomprepv4:prepared`)
    (∀ β ≥ β₀,
      let a := refA ν β
      let P := refP ν β
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => refFaU ν β x / P ^ 2) (fun x => refFaV ν β x / P ^ 2) ≤
        N.eval a ∧
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => refFaDotU ν β x / P ^ 2)
        (fun x => refFaDotV ν β x / P ^ 2) ≤ N.eval a ∧
      (∀ x ≥ 0, |refFaDotU ν β x| + |refFaDotV ν β x| ≤ N.eval a * P ^ 2 * (1 + x) ^ 2)) ∧
    -- (2) Nearby `C2` profile difference (`geomprepv4:prepared` + `fimiv7:P32` + `filteredprepv6:nearby`)
    (∀ βs βt : ℝ, β₀ ≤ βs → β₀ ≤ βt → |refA ν βt - refA ν βs| ≤ 1 →
      let as := refA ν βs
      let Ps := refP ν βs
      let at' := refA ν βt
      let μs := refMu ν βs
      let μt := refMu ν βt
      prepFnNorm as Ps C.H C.Jsp C.Kout
        (fun x => 2 * at' * refFaU ν βt x + 2 * μt * refF0U ν βt x -
          2 * as * refFaU ν βs x - 2 * μs * refF0U ν βs x)
        (fun x => 2 * at' * refFaV ν βt x - 2 * as * refFaV ν βs x) ≤
        N.eval as * |Real.log βt - Real.log βs| * Ps ^ 2 ∧
      x2Norm as (fun x => refFaU ν βt x - refFaU ν βs x)
        (fun x => refFaV ν βt x - refFaV ν βs x) ≤
        N.eval as * |Real.log βt - Real.log βs| * Ps ^ (3 / 2 : ℝ)) ∧
    -- (3) Central mode envelopes, `M_i = Q φ̇_i` prepared bounds, `ψ̇_i` norm, and impulse moments
    (∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let S := PF.five β hβ
      ∀ i ∈ centralModes,
        (∀ x ≥ 0, |S.phiU i x| + |S.phiV i x| ≤ N.eval a * √P * (1 + x) ^ 2) ∧
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => projPhiDotU PF β hβ i x / √P)
          (fun x => projPhiDotV PF β hβ i x / √P) ≤ N.eval a ∧
        (∀ x ≥ 0, |projPhiDotU PF β hβ i x| + |projPhiDotV PF β hβ i x| ≤
          N.eval a * √P * (1 + x) ^ 2) ∧
        (∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |psiDotFn PF β i u v| ≤ N.eval a * x2Norm a u v) ∧
        (∀ q : ℕ,
          Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σimp * a * |τ|) *
            S.augYNorm C.M (S.splitKernel τ ((S.phi i : H2Space a), 0))) ∧
          Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (σimp * a * |τ|) *
            ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) ∧
          (∫ τ : ℝ, |τ| ^ q * Real.exp (σimp * a * |τ|) *
            S.augYNorm C.M (S.splitKernel τ ((S.phi i : H2Space a), 0))) ≤
              (Nimp q).eval a / (P * a ^ q) ∧
          (∫ τ : ℝ, |τ| ^ q * Real.exp (σimp * a * |τ|) *
            ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) ≤
              (Nimp q).eval a / a ^ q)) ∧
    -- (4) Nearby Gaussian transfer of `ψ_{i,s}(R_t)` (`mixedsourcev4:gaussian`, paper L26693–26696)
    (∀ βs (hβs : βmin ≤ βs) βt (hβt : βmin ≤ βt),
      β₀ ≤ βs → β₀ ≤ βt → |refA ν βt - refA ν βs| ≤ 1 →
      ∀ (i : ModeIdx), i ∈ centralModes →
        ∀ (Ru Rv : ℝ → ℝ) (Xbd Ebd : ℝ),
          0 ≤ Xbd → 0 ≤ Ebd →
          MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure (refA ν βt)) →
          MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure (refA ν βt)) →
          MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure (refA ν βs)) →
          MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure (refA ν βs)) →
          (PF.five βt hβt).psiFn i Ru Rv = 0 →
          x2Norm (refA ν βt) Ru Rv ≤ Xbd →
          (∀ x ≥ 0, |Ru x| + |Rv x| ≤ Ebd * (1 + x) ^ 2) →
          |(PF.five βs hβs).psiFn i Ru Rv| ≤
            N.eval (refA ν βs) * |Real.log βt - Real.log βs| * (Xbd + Ebd)) ∧
    -- (5) Joint measurability of profile derivatives and central mode fields/pairings on `[β₀, ∞) × ℝ`
    (Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaV ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refF0U ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refSdotU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refSdotV ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaDotU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaDotV ν))) ∧
      (∀ i ∈ centralModes,
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : βmin ≤ β then (PF.five β h).phiU i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : βmin ≤ β then (PF.five β h).phiV i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : βmin ≤ β then projPhiDotU PF β h i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : βmin ≤ β then projPhiDotV PF β h i x else 0)) ∧
        (∀ (s₀ S : ℝ) (β : ℝ → ℝ) (Gu Gv : ℝ → ℝ → ℝ) (Menv : ℝ) (m : ℕ),
          s₀ < S → ContinuousOn β (Icc s₀ S) → (∀ t ∈ Icc s₀ S, β₀ ≤ β t) →
          Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
          (∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ Menv * (1 + x) ^ m) →
          Measurable ((Icc s₀ S).indicator fun t =>
            if h : βmin ≤ β t then (PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) ∧
          Measurable ((Icc s₀ S).indicator fun t => psiDotFn PF (β t) i (Gu t) (Gv t)))))

end Need

/-! ### 2. Unconditional `formDomain` Minkowski inequality & semigroup `O(τ^{-1/2})` smoothing -/

/-- **Minkowski's inequality in `formDomain ha`**: if `f : ℝ → HSpace a` is Bochner integrable on
`E`, `f t ∈ formDomain ha` a.e. on `E`, and `t ↦ √(formNormSq ha (f t))` is integrable on `E`, then
`∫ t in E, f t ∈ formDomain ha`. -/
lemma integral_mem_formDomain_of_integrable_sqrt_formNormSq {a : ℝ} (ha : 0 < a)
    {E : Set ℝ} {f : ℝ → HSpace a}
    (hf_int : IntegrableOn f E)
    (hf_dom : ∀ᵐ t ∂(volume.restrict E), f t ∈ formDomain ha)
    (hsqrt_int : IntegrableOn (fun t => √(formNormSq ha (f t))) E) :
    (∫ t in E, f t) ∈ formDomain ha := by
  set U : HSpace a := ∫ t in E, f t
  set I : ℝ := ∫ t in E, √(formNormSq ha (f t))
  have hI_nn : 0 ≤ I := setIntegral_nonneg_of_ae (ae_of_all _ fun t => Real.sqrt_nonneg _)
  have hc_eq : ∀ n : ℕ, ((hermiteBasis ha).repr U : ℕ → ℂ) n =
      ∫ t in E, ((hermiteBasis ha).repr (f t) : ℕ → ℂ) n := fun n => by
    have hL : ∀ v : HSpace a, ((hermiteBasis ha).repr v : ℕ → ℂ) n =
        innerSL ℂ (hermiteBasis ha n) v := fun v => by
      rw [innerSL_apply_apply, HilbertBasis.repr_apply_apply]
    simp_rw [hL]
    exact ((innerSL ℂ (hermiteBasis ha n)).restrictScalars ℝ).integral_comp_comm hf_int |>.symm
  refine summable_of_sum_le (fun n => by positivity) (c := I ^ 2) fun F => ?_
  set S : ℝ := ∑ n ∈ F, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr U : ℕ → ℂ) n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  by_cases hS0 : S = 0
  · rw [hS0]; exact sq_nonneg I
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  have hsqrtS_pos : 0 < √S := Real.sqrt_pos.mpr hS_pos
  -- Dual test vector `v n = √(2 a n) * c_n(U) / √S`
  let w : ℕ → ℂ := fun n =>
    (((√(2 * a * (n : ℝ)) / √S : ℝ) : ℂ)) * ((hermiteBasis ha).repr U : ℕ → ℂ) n
  have hw_sq : ∑ n ∈ F, ‖w n‖ ^ 2 = 1 := by
    have hterm : ∀ n ∈ F, ‖w n‖ ^ 2 =
        (2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr U : ℕ → ℂ) n‖ ^ 2) / S := fun n _ => by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hsqrtS_pos.le), mul_pow, div_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hS_pos.le, div_mul_eq_mul_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  -- Express `√S` as `‖∫ t in E, ∑_{n ∈ F} conj(w n) * √(2 a n) * c_n(f t)‖`
  let L : HSpace a →L[ℂ] ℂ :=
    ∑ n ∈ F, (conj (w n) * ((√(2 * a * (n : ℝ)) : ℝ) : ℂ)) • innerSL ℂ (hermiteBasis ha n)
  have hLU : L U = ((√S : ℝ) : ℂ) := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, ← HilbertBasis.repr_apply_apply]
    have hterm : ∀ n ∈ F, conj (w n) * ((√(2 * a * (n : ℝ)) : ℝ) : ℂ) *
        ((hermiteBasis ha).repr U : ℕ → ℂ) n =
        (((2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr U : ℕ → ℂ) n‖ ^ 2 / √S : ℝ)) : ℂ) := fun n _ => by
      dsimp only [w]
      rw [map_mul, Complex.conj_ofReal]
      have hcc : conj (((hermiteBasis ha).repr U : ℕ → ℂ) n) *
          ((hermiteBasis ha).repr U : ℕ → ℂ) n =
          ((‖((hermiteBasis ha).repr U : ℕ → ℂ) n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (((√(2 * a * (n : ℝ)) / √S : ℝ) : ℂ) * conj (((hermiteBasis ha).repr U : ℕ → ℂ) n)) *
            ((√(2 * a * (n : ℝ)) : ℝ) : ℂ) * ((hermiteBasis ha).repr U : ℕ → ℂ) n
          = (((√(2 * a * (n : ℝ)) * √(2 * a * (n : ℝ)) / √S : ℝ) : ℂ)) *
              (conj (((hermiteBasis ha).repr U : ℕ → ℂ) n) * ((hermiteBasis ha).repr U : ℕ → ℂ) n) := by
            push_cast; ring
        _ = _ := by
            rw [Real.mul_self_sqrt (by positivity), hcc]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← Finset.sum_div]
    congr 1
    rw [div_eq_iff hsqrtS_pos.ne', Real.mul_self_sqrt hS_pos.le]
  have hLU_int : L U = ∫ t in E, L (f t) :=
    (L.restrictScalars ℝ).integral_comp_comm hf_int |>.symm
  have hL_pt : ∀ᵐ t ∂(volume.restrict E), ‖L (f t)‖ ≤ √(formNormSq ha (f t)) := by
    filter_upwards [hf_dom] with t ht
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, ← HilbertBasis.repr_apply_apply]
    have htri : ‖∑ n ∈ F, conj (w n) * ((√(2 * a * (n : ℝ)) : ℝ) : ℂ) *
        ((hermiteBasis ha).repr (f t) : ℕ → ℂ) n‖ ≤
        ∑ n ∈ F, ‖w n‖ * (√(2 * a * (n : ℝ)) * ‖((hermiteBasis ha).repr (f t) : ℕ → ℂ) n‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt F (fun n => ‖w n‖)
      (fun n => √(2 * a * (n : ℝ)) * ‖((hermiteBasis ha).repr (f t) : ℕ → ℂ) n‖)
    rw [hw_sq, Real.sqrt_one, one_mul] at hcs
    have hsum_le : ∑ n ∈ F, (√(2 * a * (n : ℝ)) * ‖((hermiteBasis ha).repr (f t) : ℕ → ℂ) n‖) ^ 2 ≤
        formNormSq ha (f t) := by
      have hterm : ∀ n ∈ F, (√(2 * a * (n : ℝ)) * ‖((hermiteBasis ha).repr (f t) : ℕ → ℂ) n‖) ^ 2 =
          2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (f t) : ℕ → ℂ) n‖ ^ 2 := fun n _ => by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [Finset.sum_congr rfl hterm]
      exact Summable.sum_le_tsum F (fun n _ => by positivity) ht
    exact htri.trans (hcs.trans (Real.sqrt_le_sqrt hsum_le))
  have hsqrtS_le : √S ≤ I := by
    have h1 : √S = ‖L U‖ := by rw [hLU, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrtS_pos]
    rw [h1, hLU_int]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((L.restrictScalars ℝ).integrable_comp hf_int).norm hsqrt_int hL_pt)
  have hsq := pow_le_pow_left₀ hsqrtS_pos.le hsqrtS_le 2
  rwa [Real.sq_sqrt hS_pos.le] at hsq

/-- **`O(t⁻¹ e^{t a})` operator-norm bound for `Sectorial.dunfordDerivOp`**, matching
`Sectorial.norm_dunfordOp_le` and using `norm_resolvent_ray_le_div_u`. -/
lemma norm_dunfordDerivOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E} {w0 θ M : ℝ}
    (hS : Sectorial.IsSectorial T U R w0 θ M) {a α t : ℝ}
    (ha : w0 < a) (hα0 : 0 < α) (hα : α ≤ Sectorial.sectorSlope θ) (ht : 0 < t) :
    ‖Sectorial.dunfordDerivOp R a α t‖ ≤
      (Real.sqrt (α ^ 2 + 1) * (|a| * (M * (1 + α) / (a - w0)) + Real.sqrt (α ^ 2 + 1) * M) /
        (Real.pi * t * α)) * Real.exp (t * a) := by
  set Kray : ℝ := Real.sqrt (α ^ 2 + 1) *
    (|a| * (M * (1 + α) / (a - w0)) + Real.sqrt (α ^ 2 + 1) * M)
  have hKray_nn : 0 ≤ Kray := by
    have := hS.M_pos; have : 0 < a - w0 := sub_pos.mpr ha; positivity
  have hray : ∀ (σ : ℝ), |σ| = 1 →
      ‖∫ u in Ioi (0 : ℝ), ((-α : ℂ) + (σ : ℂ) * Complex.I) •
        ((((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * Complex.I)) *
          Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * Complex.I)))) •
          R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * Complex.I)))‖ ≤
        (Kray / (t * α)) * Real.exp (t * a) := by
    intro σ hσ
    set d : ℂ := (-α : ℂ) + (σ : ℂ) * Complex.I
    have hdnorm : ‖d‖ = Real.sqrt (α ^ 2 + 1) := by
      have hsq : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; simp [d]; linear_combination hsq
    have hint := Sectorial.integrableOn_dunfordDeriv_ray hS ha hα0 hα ht hσ
    have hdom : IntegrableOn (fun u : ℝ => (Kray * Real.exp (t * a)) * Real.exp (-(t * α) * u)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
    calc ‖∫ u in Ioi (0 : ℝ), d •
            ((((a : ℂ) + (u : ℂ) * d) * Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d))) •
              R ((a : ℂ) + (u : ℂ) * d))‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖d •
            ((((a : ℂ) + (u : ℂ) * d) * Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d))) •
              R ((a : ℂ) + (u : ℂ) * d))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), (Kray * Real.exp (t * a)) * Real.exp (-(t * α) * u) := by
          refine setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun u hu => ?_
          have hu_pos : 0 < u := hu
          rw [norm_smul, norm_smul, norm_mul, Complex.norm_exp, hdnorm]
          have hre : ((t : ℂ) * ((a : ℂ) + (u : ℂ) * d)).re = t * a + -(t * α) * u := by
            simp [d, Complex.mul_re]; ring
          rw [hre, Real.exp_add]
          have hz : ‖(a : ℂ) + (u : ℂ) * d‖ ≤ |a| + Real.sqrt (α ^ 2 + 1) * u := by
            calc ‖(a : ℂ) + (u : ℂ) * d‖ ≤ ‖(a : ℂ)‖ + ‖(u : ℂ) * d‖ := norm_add_le _ _
              _ = |a| + Real.sqrt (α ^ 2 + 1) * u := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hu_pos, hdnorm, mul_comm]
          have hR1 := hS.norm_resolvent_ray_le ha hα0.le hα hu_pos.le hσ
          have hR2 := hS.norm_resolvent_ray_le_div_u ha hα hu_pos hσ
          have hprod : ‖(a : ℂ) + (u : ℂ) * d‖ * ‖R ((a : ℂ) + (u : ℂ) * d)‖ ≤
              |a| * (M * (1 + α) / (a - w0)) + Real.sqrt (α ^ 2 + 1) * M := by
            have h1 := mul_le_mul_of_nonneg_right hz (norm_nonneg (R ((a : ℂ) + (u : ℂ) * d)))
            have hA := mul_le_mul_of_nonneg_left hR1 (abs_nonneg a)
            have hB : Real.sqrt (α ^ 2 + 1) * u * ‖R ((a : ℂ) + (u : ℂ) * d)‖ ≤
                Real.sqrt (α ^ 2 + 1) * M := by
              calc Real.sqrt (α ^ 2 + 1) * u * ‖R ((a : ℂ) + (u : ℂ) * d)‖
                  ≤ Real.sqrt (α ^ 2 + 1) * u * (M / u) :=
                    mul_le_mul_of_nonneg_left hR2 (by positivity)
                _ = Real.sqrt (α ^ 2 + 1) * M := by field_simp [hu_pos.ne']
            linarith only [h1, hA, hB]
          calc Real.sqrt (α ^ 2 + 1) *
                (‖(a : ℂ) + (u : ℂ) * d‖ * (Real.exp (t * a) * Real.exp (-(t * α) * u)) *
                  ‖R ((a : ℂ) + (u : ℂ) * d)‖)
              = Real.sqrt (α ^ 2 + 1) * (‖(a : ℂ) + (u : ℂ) * d‖ * ‖R ((a : ℂ) + (u : ℂ) * d)‖) *
                  Real.exp (t * a) * Real.exp (-(t * α) * u) := by ring
            _ ≤ Kray * Real.exp (t * a) * Real.exp (-(t * α) * u) := by
                have h1 := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg (α ^ 2 + 1))
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (t * a)).le) (Real.exp_pos (-(t * α) * u)).le
      _ = (Kray / (t * α)) * Real.exp (t * a) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by nlinarith) 0]
          simp only [mul_zero, Real.exp_zero]; ring
  unfold Sectorial.dunfordDerivOp Sectorial.sectorContourInt
  rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hup := hray 1 (by norm_num)
  have hdn := hray (-1) (by norm_num)
  have hsub : ‖(∫ u in Ioi (0 : ℝ), ((-α : ℂ) + Complex.I) •
        ((((a : ℂ) + (u : ℂ) * ((-α : ℂ) + Complex.I)) *
          Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + Complex.I)))) •
          R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + Complex.I)))) -
      (∫ u in Ioi (0 : ℝ), ((-α : ℂ) - Complex.I) •
        ((((a : ℂ) + (u : ℂ) * ((-α : ℂ) - Complex.I)) *
          Complex.exp ((t : ℂ) * ((a : ℂ) + (u : ℂ) * ((-α : ℂ) - Complex.I)))) •
          R ((a : ℂ) + (u : ℂ) * ((-α : ℂ) - Complex.I))))‖ ≤
      2 * ((Kray / (t * α)) * Real.exp (t * a)) := by
    have h1 : ((-α : ℂ) + (1 : ℝ) * Complex.I) = (-α : ℂ) + Complex.I := by simp
    have h2 : ((-α : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) = (-α : ℂ) - Complex.I := by push_cast; ring
    simp only [Complex.ofReal_one, one_mul] at hup
    simp only [h2] at hdn
    exact (norm_sub_le _ _).trans (by linarith only [hup, hdn])
  have hinv_nn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (2 * ((Kray / (t * α)) * Real.exp (t * a))) :=
        mul_le_mul_of_nonneg_left hsub hinv_nn
    _ = (Kray / (Real.pi * t * α)) * Real.exp (t * a) := by
        field_simp [Real.pi_pos.ne', ht.ne', hα0.ne']

private lemma sqrt_tsum_weighted_sq_le {w f g h : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n)
    (hle : ∀ n, h n ≤ f n + g n)
    (hsf : Summable fun n => w n * f n ^ 2) (hsg : Summable fun n => w n * g n ^ 2) :
    Summable (fun n => w n * h n ^ 2) ∧
      √(∑' n, w n * h n ^ 2) ≤ √(∑' n, w n * f n ^ 2) + √(∑' n, w n * g n ^ 2) := by
  have hterm : ∀ n : ℕ, w n * h n ^ 2 ≤
      w n * f n ^ 2 + w n * g n ^ 2 + 2 * ((√(w n) * f n) * (√(w n) * g n)) := fun n => by
    have h1 : h n ^ 2 ≤ (f n + g n) ^ 2 := pow_le_pow_left₀ (hh n) (hle n) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (hw n)
    have hsq : √(w n) * √(w n) = w n := Real.mul_self_sqrt (hw n)
    have h3 : w n * (f n + g n) ^ 2 = w n * f n ^ 2 + w n * g n ^ 2 + 2 * ((√(w n) * f n) * (√(w n) * g n)) := by
      calc w n * (f n + g n) ^ 2 = w n * f n ^ 2 + w n * g n ^ 2 + 2 * (w n * f n * g n) := by ring
        _ = w n * f n ^ 2 + w n * g n ^ 2 + 2 * ((√(w n) * √(w n)) * f n * g n) := by rw [hsq]
        _ = w n * f n ^ 2 + w n * g n ^ 2 + 2 * ((√(w n) * f n) * (√(w n) * g n)) := by ring
    linarith only [h2, h3]
  have hcross_sum : Summable fun n : ℕ => (√(w n) * f n) * (√(w n) * g n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hf n))
      (mul_nonneg (Real.sqrt_nonneg _) (hg n))) (fun n => ?_) (hsf.add hsg)
    have hsq : √(w n) * √(w n) = w n := Real.mul_self_sqrt (hw n)
    have h4 : 0 ≤ (√(w n) * f n - √(w n) * g n) ^ 2 := sq_nonneg _
    have hexp : (√(w n) * f n - √(w n) * g n) ^ 2 =
        w n * f n ^ 2 + w n * g n ^ 2 - 2 * ((√(w n) * f n) * (√(w n) * g n)) := by
      calc (√(w n) * f n - √(w n) * g n) ^ 2
          = (√(w n) * √(w n)) * f n ^ 2 + (√(w n) * √(w n)) * g n ^ 2 -
              2 * ((√(w n) * f n) * (√(w n) * g n)) := by ring
        _ = w n * f n ^ 2 + w n * g n ^ 2 - 2 * ((√(w n) * f n) * (√(w n) * g n)) := by rw [hsq]
    have hnn : 0 ≤ w n * f n ^ 2 + w n * g n ^ 2 :=
      add_nonneg (mul_nonneg (hw n) (sq_nonneg _)) (mul_nonneg (hw n) (sq_nonneg _))
    linarith only [h4, hexp, hnn]
  have hsh : Summable fun n => w n * h n ^ 2 :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (sq_nonneg _)) hterm
      ((hsf.add hsg).add (hcross_sum.mul_left 2))
  refine ⟨hsh, ?_⟩
  have hcross_cs : (∑' n, (√(w n) * f n) * (√(w n) * g n)) ≤
      √(∑' n, w n * f n ^ 2) * √(∑' n, w n * g n ^ 2) := by
    refine Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hf n))
      (mul_nonneg (Real.sqrt_nonneg _) (hg n))) fun N => ?_
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun n => √(w n) * f n) (fun n => √(w n) * g n)
    have hsu : ∑ n ∈ Finset.range N, (√(w n) * f n) ^ 2 ≤ ∑' n, w n * f n ^ 2 := by
      have he : ∀ n ∈ Finset.range N, (√(w n) * f n) ^ 2 = w n * f n ^ 2 := fun n _ => by
        rw [mul_pow, Real.sq_sqrt (hw n)]
      rw [Finset.sum_congr rfl he]
      exact Summable.sum_le_tsum _ (fun n _ => mul_nonneg (hw n) (sq_nonneg _)) hsf
    have hsv : ∑ n ∈ Finset.range N, (√(w n) * g n) ^ 2 ≤ ∑' n, w n * g n ^ 2 := by
      have he : ∀ n ∈ Finset.range N, (√(w n) * g n) ^ 2 = w n * g n ^ 2 := fun n _ => by
        rw [mul_pow, Real.sq_sqrt (hw n)]
      rw [Finset.sum_congr rfl he]
      exact Summable.sum_le_tsum _ (fun n _ => mul_nonneg (hw n) (sq_nonneg _)) hsg
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hsu) (Real.sqrt_le_sqrt hsv)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsum_tot := Summable.tsum_le_tsum hterm hsh ((hsf.add hsg).add (hcross_sum.mul_left 2))
  rw [Summable.tsum_add (hsf.add hsg) (hcross_sum.mul_left 2), Summable.tsum_add hsf hsg, tsum_mul_left] at hsum_tot
  have hsf_nn : 0 ≤ ∑' n, w n * f n ^ 2 := tsum_nonneg fun n => mul_nonneg (hw n) (sq_nonneg _)
  have hsg_nn : 0 ≤ ∑' n, w n * g n ^ 2 := tsum_nonneg fun n => mul_nonneg (hw n) (sq_nonneg _)
  have hsq_le : (∑' n, w n * h n ^ 2) ≤ (√(∑' n, w n * f n ^ 2) + √(∑' n, w n * g n ^ 2)) ^ 2 := by
    nlinarith only [hsum_tot, hcross_cs, Real.sq_sqrt hsf_nn, Real.sq_sqrt hsg_nn]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Helper: triangle inequality for `√(formNormSq ha ·)` on `formDomain ha`. -/
lemma sqrt_formNormSq_add_le {a : ℝ} (ha : 0 < a) {u v : HSpace a}
    (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha) :
    u + v ∈ formDomain ha ∧ √(formNormSq ha (u + v)) ≤ √(formNormSq ha u) + √(formNormSq ha v) :=
  sqrt_tsum_weighted_sq_le
    (w := fun n : ℕ => 2 * a * (n : ℝ))
    (f := fun n : ℕ => ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖)
    (g := fun n : ℕ => ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖)
    (h := fun n : ℕ => ‖((hermiteBasis ha).repr (u + v) : ℕ → ℂ) n‖)
    (fun n => by positivity) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun n => by rw [map_add, lp.coeFn_add, Pi.add_apply]; exact norm_add_le _ _) hu hv

lemma sqrt_formNormSq_sum_le {ι : Type*} {a : ℝ} (ha : 0 < a) (F : Finset ι) (g : ι → HSpace a)
    (hg : ∀ j ∈ F, g j ∈ formDomain ha) :
    (∑ j ∈ F, g j) ∈ formDomain ha ∧ √(formNormSq ha (∑ j ∈ F, g j)) ≤ ∑ j ∈ F, √(formNormSq ha (g j)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      refine ⟨by unfold formDomain; simp, ?_⟩
      have h0 : formNormSq ha (0 : HSpace a) = 0 := by unfold formNormSq; simp
      simp [h0]
  | @insert j F' hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      obtain ⟨hdom', hle'⟩ := ih fun k hk => hg k (Finset.mem_insert_of_mem hk)
      obtain ⟨hdom, htri⟩ := sqrt_formNormSq_add_le ha (hg j (Finset.mem_insert_self j F')) hdom'
      exact ⟨hdom, htri.trans (add_le_add le_rfl hle')⟩

set_option maxHeartbeats 800000 in
/-- **Sharp `O(1 + τ^{-1/2})` Dirichlet form-norm smoothing** for `S.splitKernel τ x` on any
bounded time window `|τ| ≤ L`: `√(formNormSq D.ha (S.splitKernel τ x).1.1) + √(formNormSq D.ha (S.splitKernel τ x).1.2) ≤ C * (1 + |τ|^{-1/2}) * ‖x‖`. -/
lemma splitKernel_sqrt_formNormSq_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (L : ℝ) (_hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (τ : ℝ) (x : AugSpace a), τ ≠ 0 → |τ| ≤ L →
        R10.pairFormDomain D.ha (S.splitKernel τ x).1 ∧
        √(formNormSq D.ha (S.splitKernel τ x).1.1) + √(formNormSq D.ha (S.splitKernel τ x).1.2) ≤
          C * (1 + |τ| ^ (-(1 / 2 : ℝ))) * ‖x‖ := by
  set PA := SemigroupReal.artificialPerturb D.res 0 S.centralRad (a : ℂ)
  set PB := SemigroupReal.frozenBPerturb S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩ (refP ν β : ℂ)
  set LamInv : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 := ↑((lamUnit D.hν1 D.hν2)⁻¹)
  set C_lam : ℝ := ‖LamInv‖ + 1
  have hClam_ge1 : 1 ≤ C_lam := by dsimp only [C_lam]; linarith only [norm_nonneg LamInv]
  have hClam_pos : 0 < C_lam := by linarith only [hClam_ge1]
  -- Unpack `ouGen` norm control from `S.augLinOp` on `SemigroupReal.augDom D.ha`
  set C_op : ℝ := C_lam * (D.prof.Vm.K + D.prof.Bm.K +
      (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K + (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K +
      ‖PA‖ + ‖PB‖ + 4) + 1
  have hC_op_pos : 0 < C_op := by
    have hV := D.prof.Vm.K0; have hB := D.prof.Bm.K0
    have hC := (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
    have hR := (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0
    positivity
  have houGen_le : ∀ u : SemigroupReal.augDom D.ha,
      let u1 : ouDomain D.ha := ⟨(u : AugSpace a).1.1, (Submodule.mem_prod.mp (Submodule.mem_prod.mp u.2).1).1⟩
      let u2 : ouDomain D.ha := ⟨(u : AugSpace a).1.2, (Submodule.mem_prod.mp (Submodule.mem_prod.mp u.2).1).2⟩
      ‖ouGen D.ha u1‖ + ‖ouGen D.ha u2‖ ≤ (2 * C_lam) * ‖S.augLinOp u‖ + 2 * C_op * ‖(u : AugSpace a)‖ := by
    intro u
    let w : (ouDomain D.ha).prod (ouDomain D.ha) := ⟨(u : AugSpace a).1, (Submodule.mem_prod.mp u.2).1⟩
    let u1 : ouDomain D.ha := ⟨(w : H2Space a).1, (Submodule.mem_prod.mp w.2).1⟩
    let u2 : ouDomain D.ha := ⟨(w : H2Space a).2, (Submodule.mem_prod.mp w.2).2⟩
    have haug1 : (S.augLinOp u).1 = D.linOp w + PA (w : H2Space a) + (PB (u : AugSpace a)).1 := by
      unfold FiveModeData.augLinOp SemigroupReal.augOp SemigroupReal.frozenBComplex
      simp only [LinearMap.add_apply, SemigroupReal.diagLin, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, Prod.fst_add]
      change S.artOp w + (PB (u : AugSpace a)).1 = _
      unfold FiveModeData.artOp SemigroupReal.artificialLin
      simp only [LinearMap.add_apply, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe]
      rfl
    have hDlin_le : ‖D.linOp w‖ ≤ ‖(S.augLinOp u).1‖ + (‖PA‖ + ‖PB‖) * ‖(u : AugSpace a)‖ := by
      have heq : D.linOp w = (S.augLinOp u).1 - PA (w : H2Space a) - (PB (u : AugSpace a)).1 := by
        rw [haug1]; abel
      rw [heq]
      have hw_le : ‖(w : H2Space a)‖ ≤ ‖(u : AugSpace a)‖ := norm_fst_le _
      have h1 : ‖PA (w : H2Space a)‖ ≤ ‖PA‖ * ‖(u : AugSpace a)‖ :=
        (PA.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg PA))
      have h2 : ‖(PB (u : AugSpace a)).1‖ ≤ ‖PB‖ * ‖(u : AugSpace a)‖ :=
        (norm_fst_le _).trans (PB.le_opNorm _)
      have htri := (norm_sub_le ((S.augLinOp u).1 - PA (w : H2Space a)) (PB (u : AugSpace a)).1).trans
        (add_le_add (norm_sub_le (S.augLinOp u).1 (PA (w : H2Space a))) le_rfl)
      linarith only [htri, h1, h2]
    -- Extract `ouGen D.ha u1` and `ouGen D.ha u2` from `D.linOp w`
    have hu1_eq : hermOp D.ha (↑(lamUnit D.hν1 D.hν2)) (ouGen D.ha u1) =
        (D.linOp w).1 - D.prof.Vm.op (w : H2Space a).1 - D.prof.Bm.op (w : H2Space a).2 := by
      have hlin1 : (D.linOp w).1 =
          (hermOp D.ha (↑(lamUnit D.hν1 D.hν2)) (ouGen D.ha u1) + D.prof.Vm.op (w : H2Space a).1) +
            D.prof.Bm.op (w : H2Space a).2 := rfl
      rw [hlin1]; abel
    have hu2_eq : ouGen D.ha u2 =
        (D.linOp w).2 - (D.prof.Cm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).1 -
          (D.prof.Rm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).2 := by
      have hlin2 : (D.linOp w).2 =
          ouGen D.ha u2 + ((D.prof.Cm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).1 +
            (D.prof.Rm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).2) := rfl
      rw [hlin2]; abel
    have hw_le : ‖(w : H2Space a)‖ ≤ ‖(u : AugSpace a)‖ := norm_fst_le _
    have h1_lam : ‖hermOp D.ha (↑(lamUnit D.hν1 D.hν2)) (ouGen D.ha u1)‖ ≤
        ‖D.linOp w‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : AugSpace a)‖ := by
      rw [hu1_eq]
      have htri := (norm_sub_le ((D.linOp w).1 - D.prof.Vm.op (w : H2Space a).1) (D.prof.Bm.op (w : H2Space a).2)).trans
        (add_le_add (norm_sub_le (D.linOp w).1 (D.prof.Vm.op (w : H2Space a).1)) le_rfl)
      have hV : ‖D.prof.Vm.op (w : H2Space a).1‖ ≤ D.prof.Vm.K * ‖(u : AugSpace a)‖ :=
        (D.prof.Vm.op.le_opNorm _).trans (mul_le_mul (D.prof.Vm.norm_op_le (μ := ouMeasure a))
          ((norm_fst_le _).trans hw_le) (norm_nonneg _) D.prof.Vm.K0)
      have hB : ‖D.prof.Bm.op (w : H2Space a).2‖ ≤ D.prof.Bm.K * ‖(u : AugSpace a)‖ :=
        (D.prof.Bm.op.le_opNorm _).trans (mul_le_mul (D.prof.Bm.norm_op_le (μ := ouMeasure a))
          ((norm_snd_le _).trans hw_le) (norm_nonneg _) D.prof.Bm.K0)
      have hD1 : ‖(D.linOp w).1‖ ≤ ‖D.linOp w‖ := norm_fst_le _
      linarith only [htri, hV, hB, hD1]
    have h1' : ‖ouGen D.ha u1‖ ≤ C_lam * (‖D.linOp w‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : AugSpace a)‖) := by
      have hinv : ouGen D.ha u1 = hermOp D.ha LamInv (hermOp D.ha (↑(lamUnit D.hν1 D.hν2)) (ouGen D.ha u1)) := by
        rw [hermOp_hermOp]
        have hmul : LamInv * (↑(lamUnit D.hν1 D.hν2) : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) = 1 :=
          Units.inv_mul (lamUnit D.hν1 D.hν2)
        rw [hmul, hermOp_one]
      have hnorm_herm : ∀ v : HSpace a, ‖hermOp D.ha LamInv v‖ ≤ C_lam * ‖v‖ := fun v => by
        rw [hermOp_apply, LinearIsometryEquiv.norm_map]
        calc ‖LamInv ((hermiteBasis D.ha).repr v)‖ ≤ ‖LamInv‖ * ‖(hermiteBasis D.ha).repr v‖ := LamInv.le_opNorm _
          _ = ‖LamInv‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ C_lam * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp only [C_lam]; linarith) (norm_nonneg v)
      calc ‖ouGen D.ha u1‖ = ‖hermOp D.ha LamInv (hermOp D.ha (↑(lamUnit D.hν1 D.hν2)) (ouGen D.ha u1))‖ :=
            congrArg norm hinv
        _ ≤ C_lam * ‖hermOp D.ha (↑(lamUnit D.hν1 D.hν2)) (ouGen D.ha u1)‖ := hnorm_herm _
        _ ≤ C_lam * (‖D.linOp w‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : AugSpace a)‖) :=
            mul_le_mul_of_nonneg_left h1_lam hClam_pos.le
    have h2 : ‖ouGen D.ha u2‖ ≤ ‖D.linOp w‖ +
        ((D.prof.Cm (ν := ν) (by linarith [D.hν1])).K + (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K) *
          ‖(u : AugSpace a)‖ := by
      rw [hu2_eq]
      have htri := (norm_sub_le ((D.linOp w).2 - (D.prof.Cm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).1)
          ((D.prof.Rm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).2)).trans
        (add_le_add (norm_sub_le (D.linOp w).2 ((D.prof.Cm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).1)) le_rfl)
      have hC : ‖(D.prof.Cm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).1‖ ≤
          (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K * ‖(u : AugSpace a)‖ :=
        ((D.prof.Cm (ν := ν) (by linarith [D.hν1])).op.le_opNorm _).trans
          (mul_le_mul ((D.prof.Cm (ν := ν) (by linarith [D.hν1])).norm_op_le (μ := ouMeasure a))
            ((norm_fst_le _).trans hw_le) (norm_nonneg _) (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0)
      have hR : ‖(D.prof.Rm (ν := ν) (by linarith [D.hν1])).op (w : H2Space a).2‖ ≤
          (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K * ‖(u : AugSpace a)‖ :=
        ((D.prof.Rm (ν := ν) (by linarith [D.hν1])).op.le_opNorm _).trans
          (mul_le_mul ((D.prof.Rm (ν := ν) (by linarith [D.hν1])).norm_op_le (μ := ouMeasure a))
            ((norm_snd_le _).trans hw_le) (norm_nonneg _) (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0)
      have hD2 : ‖(D.linOp w).2‖ ≤ ‖D.linOp w‖ := norm_snd_le _
      linarith only [htri, hC, hR, hD2]
    have hD_le' : ‖(S.augLinOp u).1‖ ≤ ‖S.augLinOp u‖ := norm_fst_le _
    have hadd : ‖ouGen D.ha u1‖ + ‖ouGen D.ha u2‖ ≤
        (2 * C_lam) * ‖D.linOp w‖ + C_lam * (D.prof.Vm.K + D.prof.Bm.K +
          (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K + (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K) *
          ‖(u : AugSpace a)‖ := by
      have hC_nn := (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
      have hR_nn := (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0
      have h2' : ‖ouGen D.ha u2‖ ≤ C_lam * ‖D.linOp w‖ +
          C_lam * ((D.prof.Cm (ν := ν) (by linarith [D.hν1])).K +
            (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K) * ‖(u : AugSpace a)‖ := by
        have hA := le_mul_of_one_le_left (norm_nonneg (D.linOp w)) hClam_ge1
        have hB := le_mul_of_one_le_left (mul_nonneg (add_nonneg hC_nn hR_nn) (norm_nonneg (u : AugSpace a))) hClam_ge1
        linarith only [h2, hA, hB]
      have hrew : C_lam * (‖D.linOp w‖ + (D.prof.Vm.K + D.prof.Bm.K) * ‖(u : AugSpace a)‖) +
          (C_lam * ‖D.linOp w‖ + C_lam * ((D.prof.Cm (ν := ν) (by linarith [D.hν1])).K +
            (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K) * ‖(u : AugSpace a)‖) =
          (2 * C_lam) * ‖D.linOp w‖ + C_lam * (D.prof.Vm.K + D.prof.Bm.K +
            (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K + (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K) *
            ‖(u : AugSpace a)‖ := by ring
      linarith only [h1', h2', hrew]
    have hDlin_le' : ‖D.linOp w‖ ≤ ‖S.augLinOp u‖ + (‖PA‖ + ‖PB‖) * ‖(u : AugSpace a)‖ :=
      hDlin_le.trans (add_le_add hD_le' le_rfl)
    have hD_mul := mul_le_mul_of_nonneg_left hDlin_le' (show (0 : ℝ) ≤ 2 * C_lam by positivity)
    have hCop_ge : C_lam * (D.prof.Vm.K + D.prof.Bm.K +
          (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K + (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K) +
        (2 * C_lam) * (‖PA‖ + ‖PB‖) ≤ 2 * C_op := by
      dsimp only [C_op]
      have hV := D.prof.Vm.K0; have hB := D.prof.Bm.K0
      have hC := (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
      have hR := (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0
      have hpos : 0 ≤ C_lam * (D.prof.Vm.K + D.prof.Bm.K +
          (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K + (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K) +
          8 * C_lam + 2 := by positivity
      linarith only [hpos]
    have hmul_u := mul_le_mul_of_nonneg_right hCop_ge (norm_nonneg (u : AugSpace a))
    linarith only [hadd, hD_mul, hmul_u]
  -- Bounds for `τ > 0` (`augSemigroup`) and `τ < 0` (3 unstable modes)
  set α := Sectorial.defaultSlope S.θB
  have hα0 : 0 < α := Sectorial.defaultSlope_pos S.hresB.theta_gt S.hresB.theta_lt
  have hα : α ≤ Sectorial.sectorSlope S.θB := Sectorial.defaultSlope_le S.hresB.theta_gt S.hresB.theta_lt
  set M_S : ℝ := Sectorial.semigroupBound S.θB S.MB * Real.exp (max 0 S.ωB * L) * ‖S.projStable‖ + 1
  set M_D : ℝ := (Real.sqrt (α ^ 2 + 1) * (|S.ωB + 1| * (S.MB * (1 + α) / 1) +
      Real.sqrt (α ^ 2 + 1) * S.MB) / (Real.pi * α)) *
      Real.exp (max 0 (S.ωB + 1) * L) * ‖S.projStable‖ + 1
  set M_neg : ℝ := ∑ j ∈ unstableModes,
    Real.exp (|S.eig j| * L) * ‖S.PsiAug j‖ *
      (√(formNormSq D.ha (S.PhiAug j).1.1) + √(formNormSq D.ha (S.PhiAug j).1.2))
  set C_tot : ℝ := 2 * √(M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S)) + M_neg + 1
  have hM_S_pos : 0 < M_S := by
    have := Sectorial.semigroupBound_pos S.θB S.MB; positivity
  have hM_D_pos : 0 < M_D := by
    have := S.hresB.M_pos; positivity
  have hM_neg_nn : 0 ≤ M_neg := Finset.sum_nonneg fun j _ => by positivity
  have hC_tot_pos : 0 < C_tot := by positivity
  have hPhi_dom : ∀ j ∈ unstableModes, S.PhiAug j ∈ SemigroupReal.augDom D.ha := fun j _ => by
    have hmem : (S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a ∈
        (ouDomain D.ha).prod (ouDomain D.ha) :=
      Submodule.sub_mem _ (S.phi j).2 (Submodule.smul_mem _ _ S.hFa_dom)
    exact Submodule.mem_prod.mpr ⟨hmem, Submodule.mem_top⟩
  refine ⟨C_tot, hC_tot_pos, fun τ x hτ hτL => ⟨splitKernel_mem_pairFormDomain S hPhi_dom hτ x, ?_⟩⟩
  unfold FiveModeData.splitKernel
  by_cases hpos : 0 < τ
  · simp only [hpos, ↓reduceIte]
    have hτL' : τ ≤ L := by rwa [abs_of_pos hpos] at hτL
    let y : AugSpace a := S.projStable x
    let u : SemigroupReal.augDom D.ha :=
      ⟨S.augSemigroup τ y, Sectorial.semigroup_mem_dom S.hresB hpos y⟩
    have hu_norm : ‖(u : AugSpace a)‖ ≤ M_S * ‖x‖ := by
      have h1 := ((S.augSemigroup τ).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (Sectorial.norm_semigroup_le S.hresB hpos.le) (norm_nonneg y))
      have hy : ‖y‖ ≤ ‖S.projStable‖ * ‖x‖ := S.projStable.le_opNorm x
      have hexp : Real.exp (S.ωB * τ) ≤ Real.exp (max 0 S.ωB * L) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_right 0 S.ωB) hpos.le).trans
          (mul_le_mul_of_nonneg_left hτL' (le_max_left 0 S.ωB)))
      have hS_pos := Sectorial.semigroupBound_pos S.θB S.MB
      calc ‖(u : AugSpace a)‖
          ≤ Sectorial.semigroupBound S.θB S.MB * Real.exp (S.ωB * τ) * ‖y‖ := h1
        _ ≤ Sectorial.semigroupBound S.θB S.MB * Real.exp (max 0 S.ωB * L) * (‖S.projStable‖ * ‖x‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp hS_pos.le) hy (norm_nonneg y) (by positivity)
        _ ≤ M_S * ‖x‖ := by
            have : Sectorial.semigroupBound S.θB S.MB * Real.exp (max 0 S.ωB * L) * ‖S.projStable‖ ≤ M_S := by
              dsimp only [M_S]; linarith only []
            linarith only [mul_le_mul_of_nonneg_right this (norm_nonneg x)]
    have hT_norm : ‖S.augLinOp u‖ ≤ (M_D / τ) * ‖x‖ := by
      have hT_eq : S.augLinOp u = Sectorial.dunfordDerivOp S.resB (S.ωB + 1) α τ y :=
        Sectorial.semigroup_apply_T S.hresB hpos y
      rw [hT_eq]
      have hnd := norm_dunfordDerivOp_le S.hresB (by linarith : S.ωB < S.ωB + 1) hα0 hα hpos
      have hsub1 : S.ωB + 1 - S.ωB = 1 := by ring
      rw [hsub1] at hnd
      have hy : ‖y‖ ≤ ‖S.projStable‖ * ‖x‖ := S.projStable.le_opNorm x
      have hexp : Real.exp (τ * (S.ωB + 1)) ≤ Real.exp (max 0 (S.ωB + 1) * L) :=
        Real.exp_le_exp.mpr (by
          rw [mul_comm τ]
          exact (mul_le_mul_of_nonneg_right (le_max_right 0 (S.ωB + 1)) hpos.le).trans
            (mul_le_mul_of_nonneg_left hτL' (le_max_left 0 (S.ωB + 1))))
      have hM_nn := S.hresB.M_pos.le
      have hnum_nn : 0 ≤ Real.sqrt (α ^ 2 + 1) *
          (|S.ωB + 1| * (S.MB * (1 + α) / 1) + Real.sqrt (α ^ 2 + 1) * S.MB) / (Real.pi * α) := by positivity
      have hnd' : ‖Sectorial.dunfordDerivOp S.resB (S.ωB + 1) α τ‖ ≤
          (Real.sqrt (α ^ 2 + 1) * (|S.ωB + 1| * (S.MB * (1 + α) / 1) +
            Real.sqrt (α ^ 2 + 1) * S.MB) / (Real.pi * α)) *
            Real.exp (max 0 (S.ωB + 1) * L) / τ := by
        have hrew : Real.sqrt (α ^ 2 + 1) * (|S.ωB + 1| * (S.MB * (1 + α) / 1) +
              Real.sqrt (α ^ 2 + 1) * S.MB) / (Real.pi * τ * α) * Real.exp (τ * (S.ωB + 1)) =
            (Real.sqrt (α ^ 2 + 1) * (|S.ωB + 1| * (S.MB * (1 + α) / 1) +
              Real.sqrt (α ^ 2 + 1) * S.MB) / (Real.pi * α)) * Real.exp (τ * (S.ωB + 1)) / τ := by
          field_simp [Real.pi_pos.ne', hpos.ne', hα0.ne']
        rw [hrew] at hnd
        exact hnd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hnum_nn) hpos.le)
      calc ‖Sectorial.dunfordDerivOp S.resB (S.ωB + 1) α τ y‖
          ≤ ‖Sectorial.dunfordDerivOp S.resB (S.ωB + 1) α τ‖ * ‖y‖ :=
            (Sectorial.dunfordDerivOp S.resB (S.ωB + 1) α τ).le_opNorm y
        _ ≤ ((Real.sqrt (α ^ 2 + 1) * (|S.ωB + 1| * (S.MB * (1 + α) / 1) +
              Real.sqrt (α ^ 2 + 1) * S.MB) / (Real.pi * α)) *
              Real.exp (max 0 (S.ωB + 1) * L) / τ) * (‖S.projStable‖ * ‖x‖) :=
            mul_le_mul hnd' hy (norm_nonneg y) (by positivity)
        _ = ((Real.sqrt (α ^ 2 + 1) * (|S.ωB + 1| * (S.MB * (1 + α) / 1) +
              Real.sqrt (α ^ 2 + 1) * S.MB) / (Real.pi * α)) *
              Real.exp (max 0 (S.ωB + 1) * L) * ‖S.projStable‖ / τ) * ‖x‖ := by ring
        _ ≤ (M_D / τ) * ‖x‖ := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hpos.le) (norm_nonneg x)
            dsimp only [M_D]; linarith only []
    -- Combine `formNormSq u_k ≤ ‖u_k‖ * ‖ouGen u_k‖`
    let u1 : ouDomain D.ha := ⟨(u : AugSpace a).1.1, (Submodule.mem_prod.mp (Submodule.mem_prod.mp u.2).1).1⟩
    let u2 : ouDomain D.ha := ⟨(u : AugSpace a).1.2, (Submodule.mem_prod.mp (Submodule.mem_prod.mp u.2).1).2⟩
    have hf_le : ∀ w : ouDomain D.ha, formNormSq D.ha (w : HSpace a) ≤ ‖(w : HSpace a)‖ * ‖ouGen D.ha w‖ := fun w => by
      have hre : -(⟪(w : HSpace a), ouGen D.ha w⟫_ℂ).re = formNormSq D.ha (w : HSpace a) := by
        rw [re_inner_ouGen D.ha w]; rfl
      rw [← hre]
      calc -(⟪(w : HSpace a), ouGen D.ha w⟫_ℂ).re
          ≤ |-(⟪(w : HSpace a), ouGen D.ha w⟫_ℂ).re| := le_abs_self _
        _ = |(⟪(w : HSpace a), ouGen D.ha w⟫_ℂ).re| := abs_neg _
        _ ≤ ‖⟪(w : HSpace a), ouGen D.ha w⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(w : HSpace a)‖ * ‖ouGen D.ha w‖ := norm_inner_le_norm _ _
    have hou := houGen_le u
    have hG_le : ‖ouGen D.ha u1‖ + ‖ouGen D.ha u2‖ ≤
        ((2 * C_lam) * M_D + 2 * C_op * M_S) * (1 + τ⁻¹) * ‖x‖ := by
      have h1 : (2 * C_lam) * ‖S.augLinOp u‖ ≤ (2 * C_lam) * M_D * τ⁻¹ * ‖x‖ := by
        have := mul_le_mul_of_nonneg_left hT_norm (by positivity : (0 : ℝ) ≤ 2 * C_lam)
        linarith only [this, show (2 * C_lam) * (M_D / τ * ‖x‖) = (2 * C_lam) * M_D * τ⁻¹ * ‖x‖ by ring]
      have h2 : 2 * C_op * ‖(u : AugSpace a)‖ ≤ 2 * C_op * M_S * 1 * ‖x‖ := by
        have := mul_le_mul_of_nonneg_left hu_norm (by positivity : 0 ≤ 2 * C_op)
        linarith only [this]
      have h3 : (2 * C_lam) * M_D * τ⁻¹ * ‖x‖ + 2 * C_op * M_S * 1 * ‖x‖ ≤
          ((2 * C_lam) * M_D + 2 * C_op * M_S) * (1 + τ⁻¹) * ‖x‖ := by
        have hA : 0 ≤ (2 * C_lam) * M_D * ‖x‖ := by positivity
        have hB : 0 ≤ 2 * C_op * M_S * τ⁻¹ * ‖x‖ := by positivity
        linarith only [hA, hB]
      linarith only [hou, h1, h2, h3]
    have hsq_tau : √(1 + τ⁻¹) ≤ 1 + |τ| ^ (-(1 / 2 : ℝ)) := by
      rw [abs_of_pos hpos]
      have h1 : Real.sqrt (1 + τ⁻¹) ≤ 1 + Real.sqrt (τ⁻¹) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          nlinarith [Real.sq_sqrt (inv_nonneg.mpr hpos.le), Real.sqrt_nonneg (τ⁻¹)]⟩
      have h2 : Real.sqrt (τ⁻¹) = τ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
      rwa [h2] at h1
    have hcomp : ∀ w : ouDomain D.ha, ‖(w : HSpace a)‖ ≤ ‖(u : AugSpace a)‖ →
        ‖ouGen D.ha w‖ ≤ ‖ouGen D.ha u1‖ + ‖ouGen D.ha u2‖ →
        √(formNormSq D.ha (w : HSpace a)) ≤
          √(M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S)) * (1 + |τ| ^ (-(1 / 2 : ℝ))) * ‖x‖ := fun w hw1 hw2 => by
      have hbd : formNormSq D.ha (w : HSpace a) ≤
          (M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S)) * (1 + τ⁻¹) * ‖x‖ ^ 2 := by
        calc formNormSq D.ha (w : HSpace a)
            ≤ ‖(w : HSpace a)‖ * ‖ouGen D.ha w‖ := hf_le w
          _ ≤ (M_S * ‖x‖) * (((2 * C_lam) * M_D + 2 * C_op * M_S) * (1 + τ⁻¹) * ‖x‖) :=
              mul_le_mul (hw1.trans hu_norm) (hw2.trans hG_le) (norm_nonneg _) (by positivity)
          _ = (M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S)) * (1 + τ⁻¹) * ‖x‖ ^ 2 := by ring
      calc √(formNormSq D.ha (w : HSpace a))
          ≤ √((M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S)) * (1 + τ⁻¹) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hbd
        _ = √(M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S)) * √(1 + τ⁻¹) * ‖x‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg x)]
        _ ≤ √(M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S)) * (1 + |τ| ^ (-(1 / 2 : ℝ))) * ‖x‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_tau (Real.sqrt_nonneg _)) (norm_nonneg x)
    have hc1 := hcomp u1 ((norm_fst_le _).trans (norm_fst_le _)) (le_add_of_nonneg_right (norm_nonneg _))
    have hc2 := hcomp u2 ((norm_snd_le _).trans (norm_fst_le _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hCge : 2 * √(M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S)) ≤ C_tot := by
      dsimp only [C_tot]; linarith only [hM_neg_nn]
    have hfac : 0 ≤ (1 + |τ| ^ (-(1 / 2 : ℝ))) * ‖x‖ := by positivity
    linarith only [hc1, hc2, mul_le_mul_of_nonneg_right hCge hfac]
  · have hneg : τ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hτ
    simp only [hpos, hneg, ↓reduceIte]
    have hnorm_smul : ∀ (c : ℂ) (v : HSpace a), √(formNormSq D.ha (c • v)) = ‖c‖ * √(formNormSq D.ha v) := by
      intro c v
      have h1 : formNormSq D.ha (c • v) = ‖c‖ ^ 2 * formNormSq D.ha v := by
        unfold formNormSq
        have hterm : ∀ n : ℕ, 2 * a * (n : ℝ) * ‖((hermiteBasis D.ha).repr (c • v) : ℕ → ℂ) n‖ ^ 2 =
            ‖c‖ ^ 2 * (2 * a * (n : ℝ) * ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2) := fun n => by
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
        simp_rw [hterm, tsum_mul_left]
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
    have hsub_add : ∀ (F : Finset ModeIdx) (g : ModeIdx → HSpace a),
        (∀ j ∈ F, g j ∈ formDomain D.ha) →
        √(formNormSq D.ha (∑ j ∈ F, g j)) ≤ ∑ j ∈ F, √(formNormSq D.ha (g j)) :=
      fun F g hg => (sqrt_formNormSq_sum_le D.ha F g hg).2
    have hneg_fn : ∀ v : HSpace a, √(formNormSq D.ha (-v)) = √(formNormSq D.ha v) := fun v => by
      have := hnorm_smul (-1 : ℂ) v; simpa using this
    have hproj1 : (-∑ j ∈ unstableModes,
        (Real.exp (S.eig j * τ) : ℂ) • S.PsiAug j x • S.PhiAug j).1.1 =
        -(∑ j ∈ unstableModes, ((Real.exp (S.eig j * τ) : ℂ) * S.PsiAug j x) • (S.PhiAug j).1.1) := by
      simp [Prod.fst_sum, smul_smul]
    have hproj2 : (-∑ j ∈ unstableModes,
        (Real.exp (S.eig j * τ) : ℂ) • S.PsiAug j x • S.PhiAug j).1.2 =
        -(∑ j ∈ unstableModes, ((Real.exp (S.eig j * τ) : ℂ) * S.PsiAug j x) • (S.PhiAug j).1.2) := by
      simp [Prod.fst_sum, Prod.snd_sum, smul_smul]
    rw [hproj1, hproj2, hneg_fn, hneg_fn]
    have hd1 : ∀ j ∈ unstableModes,
        ((Real.exp (S.eig j * τ) : ℂ) * S.PsiAug j x) • (S.PhiAug j).1.1 ∈ formDomain D.ha := fun j hj =>
      smul_mem_formDomain D.ha _ (R10.pairFormDomain.of_ouDomain (Submodule.mem_prod.mp (hPhi_dom j hj)).1).1
    have hd2 : ∀ j ∈ unstableModes,
        ((Real.exp (S.eig j * τ) : ℂ) * S.PsiAug j x) • (S.PhiAug j).1.2 ∈ formDomain D.ha := fun j hj =>
      smul_mem_formDomain D.ha _ (R10.pairFormDomain.of_ouDomain (Submodule.mem_prod.mp (hPhi_dom j hj)).1).2
    have hs1 := hsub_add unstableModes _ hd1
    have hs2 := hsub_add unstableModes _ hd2
    have hcomb : (∑ j ∈ unstableModes, √(formNormSq D.ha (((Real.exp (S.eig j * τ) : ℂ) * S.PsiAug j x) • (S.PhiAug j).1.1))) +
        (∑ j ∈ unstableModes, √(formNormSq D.ha (((Real.exp (S.eig j * τ) : ℂ) * S.PsiAug j x) • (S.PhiAug j).1.2))) ≤
        M_neg * ‖x‖ := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hnorm_smul, hnorm_smul, ← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (S.eig j * τ) ≤ Real.exp (|S.eig j| * L) := by
        refine Real.exp_le_exp.mpr ?_
        calc S.eig j * τ ≤ |S.eig j * τ| := le_abs_self _
          _ = |S.eig j| * |τ| := abs_mul _ _
          _ ≤ |S.eig j| * L := mul_le_mul_of_nonneg_left hτL (abs_nonneg _)
      have hψ := (S.PsiAug j).le_opNorm x
      calc Real.exp (S.eig j * τ) * ‖S.PsiAug j x‖ *
            (√(formNormSq D.ha (S.PhiAug j).1.1) + √(formNormSq D.ha (S.PhiAug j).1.2))
          ≤ Real.exp (|S.eig j| * L) * (‖S.PsiAug j‖ * ‖x‖) *
            (√(formNormSq D.ha (S.PhiAug j).1.1) + √(formNormSq D.ha (S.PhiAug j).1.2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hexp hψ (norm_nonneg _) (Real.exp_pos _).le) (by positivity)
        _ = Real.exp (|S.eig j| * L) * ‖S.PsiAug j‖ *
            (√(formNormSq D.ha (S.PhiAug j).1.1) + √(formNormSq D.ha (S.PhiAug j).1.2)) * ‖x‖ := by ring
    have hM_le : M_neg ≤ C_tot * (1 + |τ| ^ (-(1 / 2 : ℝ))) := by
      have h1 : M_neg ≤ C_tot := by
        dsimp only [C_tot]; linarith only [Real.sqrt_nonneg (M_S * ((2 * C_lam) * M_D + 2 * C_op * M_S))]
      have h2 : (1 : ℝ) ≤ 1 + |τ| ^ (-(1 / 2 : ℝ)) := by linarith only [Real.rpow_nonneg (abs_nonneg τ) (-(1 / 2 : ℝ))]
      exact h1.trans (le_mul_of_one_le_right hC_tot_pos.le h2)
    linarith only [hs1, hs2, hcomb, mul_le_mul_of_nonneg_right hM_le (norm_nonneg x)]

/-- **Unconditional `pairFormDomain` regularity of `∫ t in Icc s₀ S, S.splitKernel (s - t) (g t)`**
whenever `g : ℝ → AugSpace a` is `AEStronglyMeasurable` and uniformly norm-bounded on `Icc s₀ S`. -/
theorem splitKernel_integral_mem_pairFormDomain {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {s₀ S_end s M_g : ℝ} (hs₀S : s₀ < S_end) (hs : s ∈ Icc s₀ S_end)
    {g : ℝ → AugSpace a}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc s₀ S_end)))
    (hg_bd : ∀ t ∈ Icc s₀ S_end, ‖g t‖ ≤ M_g)
    (hf_int : IntegrableOn (fun t => S.splitKernel (s - t) (g t)) (Icc s₀ S_end)) :
    R10.pairFormDomain D.ha (∫ t in Icc s₀ S_end, S.splitKernel (s - t) (g t)).1 := by
  have hM_nn : 0 ≤ M_g := le_trans (norm_nonneg (g s)) (hg_bd s hs)
  obtain ⟨C_f, hCf_pos, hCf⟩ := splitKernel_sqrt_formNormSq_le S (S_end - s₀) (by linarith only [hs₀S])
  have hf_fst_int : IntegrableOn (fun t => (S.splitKernel (s - t) (g t)).1) (Icc s₀ S_end) :=
    ((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integrable_comp hf_int
  have hf1_int : IntegrableOn (fun t => (S.splitKernel (s - t) (g t)).1.1) (Icc s₀ S_end) :=
    ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).restrictScalars ℝ).integrable_comp hf_fst_int
  have hf2_int : IntegrableOn (fun t => (S.splitKernel (s - t) (g t)).1.2) (Icc s₀ S_end) :=
    ((ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).restrictScalars ℝ).integrable_comp hf_fst_int
  have hU1 : (∫ t in Icc s₀ S_end, S.splitKernel (s - t) (g t)).1.1 =
      ∫ t in Icc s₀ S_end, (S.splitKernel (s - t) (g t)).1.1 := by
    have h1 : ∫ t in Icc s₀ S_end, (S.splitKernel (s - t) (g t)).1 =
        (∫ t in Icc s₀ S_end, S.splitKernel (s - t) (g t)).1 :=
      ((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integral_comp_comm hf_int
    have h2 : ∫ t in Icc s₀ S_end, (S.splitKernel (s - t) (g t)).1.1 =
        (∫ t in Icc s₀ S_end, (S.splitKernel (s - t) (g t)).1).1 :=
      ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).restrictScalars ℝ).integral_comp_comm hf_fst_int
    rw [← h1, ← h2]
  have hU2 : (∫ t in Icc s₀ S_end, S.splitKernel (s - t) (g t)).1.2 =
      ∫ t in Icc s₀ S_end, (S.splitKernel (s - t) (g t)).1.2 := by
    have h1 : ∫ t in Icc s₀ S_end, (S.splitKernel (s - t) (g t)).1 =
        (∫ t in Icc s₀ S_end, S.splitKernel (s - t) (g t)).1 :=
      ((ContinuousLinearMap.fst ℂ (H2Space a) ℂ).restrictScalars ℝ).integral_comp_comm hf_int
    have h2 : ∫ t in Icc s₀ S_end, (S.splitKernel (s - t) (g t)).1.2 =
        (∫ t in Icc s₀ S_end, (S.splitKernel (s - t) (g t)).1).2 :=
      ((ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).restrictScalars ℝ).integral_comp_comm hf_fst_int
    rw [← h1, ← h2]
  -- `|s - t|^{-1/2}` is integrable on `Icc s₀ S_end`
  have hpow_int : IntegrableOn (fun t : ℝ => C_f * M_g * (1 + |s - t| ^ (-(1 / 2 : ℝ)))) (Icc s₀ S_end) := by
    have hleft : IntegrableOn (fun t : ℝ => |s - t| ^ (-(1 / 2 : ℝ))) (Icc s₀ s) := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (s - s₀) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := h1.comp_sub_left s
      have hsub : s - (s - s₀) = s₀ := by ring
      have hsub0 : s - 0 = s := sub_zero s
      rw [hsub0, hsub] at h2
      have h3 := h2.2.congr_set_ae Ioc_ae_eq_Icc.symm
      refine h3.congr_fun (fun t ht => ?_) measurableSet_Icc
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have hright : IntegrableOn (fun t : ℝ => |s - t| ^ (-(1 / 2 : ℝ))) (Icc s S_end) := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (S_end - s) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := h1.comp_sub_right s
      have hsub0 : 0 + s = s := zero_add s
      have hsub' : S_end - s + s = S_end := by ring
      rw [hsub0, hsub'] at h2
      have h3 := h2.1.congr_set_ae Ioc_ae_eq_Icc.symm
      refine h3.congr_fun (fun t ht => ?_) measurableSet_Icc
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hunion : Icc s₀ S_end = Icc s₀ s ∪ Icc s S_end := (Icc_union_Icc_eq_Icc hs.1 hs.2).symm
    have habs_int : IntegrableOn (fun t : ℝ => |s - t| ^ (-(1 / 2 : ℝ))) (Icc s₀ S_end) := by
      rw [hunion]; exact hleft.union hright
    exact ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add habs_int).const_mul (C_f * M_g)
  -- `AEStronglyMeasurable` of `t ↦ √(formNormSq D.ha (v t))` via `iSup` over finite partial sums
  have hsqrt_aesm : ∀ (v : ℝ → HSpace a),
      AEStronglyMeasurable v (volume.restrict (Icc s₀ S_end)) →
      (∀ᵐ t ∂(volume.restrict (Icc s₀ S_end)), v t ∈ formDomain D.ha) →
      AEStronglyMeasurable (fun t => √(formNormSq D.ha (v t))) (volume.restrict (Icc s₀ S_end)) := by
    intro v hv_m hv_dom
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (N : ℕ) t => √(∑ n ∈ Finset.range N, 2 * a * (n : ℝ) * ‖((hermiteBasis D.ha).repr (v t) : ℕ → ℂ) n‖ ^ 2)) ?_ ?_
    · intro N
      have hterm : ∀ n : ℕ, AEStronglyMeasurable
          (fun t => 2 * a * (n : ℝ) * ‖((hermiteBasis D.ha).repr (v t) : ℕ → ℂ) n‖ ^ 2)
          (volume.restrict (Icc s₀ S_end)) := fun n => by
        have hL : AEStronglyMeasurable (fun t => ((hermiteBasis D.ha).repr (v t) : ℕ → ℂ) n)
            (volume.restrict (Icc s₀ S_end)) := by
          have : (fun t => ((hermiteBasis D.ha).repr (v t) : ℕ → ℂ) n) =
              fun t => innerSL ℂ (hermiteBasis D.ha n) (v t) := by
            funext t; rw [innerSL_apply_apply, HilbertBasis.repr_apply_apply]
          rw [this]; exact (innerSL ℂ (hermiteBasis D.ha n)).continuous.comp_aestronglyMeasurable hv_m
        exact aestronglyMeasurable_const.mul (hL.norm.pow 2)
      have hsum : AEStronglyMeasurable
          (fun t => ∑ n ∈ Finset.range N, 2 * a * (n : ℝ) * ‖((hermiteBasis D.ha).repr (v t) : ℕ → ℂ) n‖ ^ 2)
          (volume.restrict (Icc s₀ S_end)) :=
        Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ => hterm n
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum
    · filter_upwards [hv_dom] with t ht
      exact Real.continuous_sqrt.continuousAt.tendsto.comp ht.hasSum.tendsto_sum_nat
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S_end)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by
      rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst
    exact ht (by simp [sub_eq_zero.mp hst])
  have hdom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S_end)),
      R10.pairFormDomain D.ha (S.splitKernel (s - t) (g t)).1 ∧
      √(formNormSq D.ha (S.splitKernel (s - t) (g t)).1.1) +
        √(formNormSq D.ha (S.splitKernel (s - t) (g t)).1.2) ≤
        C_f * M_g * (1 + |s - t| ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    have hstL : |s - t| ≤ S_end - s₀ := by
      rw [abs_le]; constructor <;> linarith only [ht.1, ht.2, hs.1, hs.2]
    obtain ⟨hd, hb⟩ := hCf (s - t) (g t) hne hstL
    refine ⟨hd, hb.trans ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hg_bd t ht) (show 0 ≤ C_f * (1 + |s - t| ^ (-(1 / 2 : ℝ))) by positivity)
    linarith only [hmul]
  have hf_sk_m := aestronglyMeasurable_splitKernel_of S s measurableSet_Icc hg_m
  have h1_int : IntegrableOn (fun t => √(formNormSq D.ha (S.splitKernel (s - t) (g t)).1.1)) (Icc s₀ S_end) := by
    refine hpow_int.mono' (hsqrt_aesm _ (continuous_fst.comp_aestronglyMeasurable
        (continuous_fst.comp_aestronglyMeasurable hf_sk_m)) (hdom_ae.mono fun _ h => h.1.1)) ?_
    filter_upwards [hdom_ae] with t ht
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [ht.2, Real.sqrt_nonneg (formNormSq D.ha (S.splitKernel (s - t) (g t)).1.2)]
  have h2_int : IntegrableOn (fun t => √(formNormSq D.ha (S.splitKernel (s - t) (g t)).1.2)) (Icc s₀ S_end) := by
    refine hpow_int.mono' (hsqrt_aesm _ (continuous_snd.comp_aestronglyMeasurable
        (continuous_fst.comp_aestronglyMeasurable hf_sk_m)) (hdom_ae.mono fun _ h => h.1.2)) ?_
    filter_upwards [hdom_ae] with t ht
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [ht.2, Real.sqrt_nonneg (formNormSq D.ha (S.splitKernel (s - t) (g t)).1.1)]
  exact ⟨hU1 ▸ integral_mem_formDomain_of_integrable_sqrt_formNormSq D.ha hf1_int
      (hdom_ae.mono fun _ h => h.1.1) h1_int,
    hU2 ▸ integral_mem_formDomain_of_integrable_sqrt_formNormSq D.ha hf2_int
      (hdom_ae.mono fun _ h => h.1.2) h2_int⟩

/-! ### 3. `interiorTheta_tendsto_zero`, `exp (c * a)` slow-path majorant, and `factorJ_ratio_bounds` -/

/-- Under `1/2 ≤ ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `0 < Kminus`, `0 < H'`, every term of
`interiorTheta ν ρ M₀ Nθ H' ⟨β, Kminus, 0, 0, 0⟩` tends to `0` as `β → ∞`. -/
lemma interiorTheta_tendsto_zero {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) {Kminus H' : ℝ}
    (hKm : 0 < Kminus) (hH' : 0 < H') (M₀ Nθ : PosPoly) :
    Tendsto (fun β => interiorTheta ν ρ M₀ Nθ H' ⟨β, Kminus, 0, 0, 0⟩) atTop (𝓝 0) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp_le2 : pExp ρ ≤ 2 := by
    unfold pExp
    have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  have hL_gt1 : 1 < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν2⟩
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βB, _, hB⟩ := Dyn.V.chartB_large_bounds hρ hKm (le_refl Kminus) 4 4
  have hpoly_rpow : ∀ (Q : PosPoly) {r : ℝ}, 0 < r →
      Tendsto (fun β => Q.eval (refA ν β) * β ^ (-r)) atTop (𝓝 0) := fun Q {r} hr => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨β1, _, h1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q hr (half_pos hε)
    refine ⟨max β1 (max βF 2), fun β hβ => ?_⟩
    have hFb := hF β ((le_max_left _ _).trans ((le_max_right _ _).trans hβ)) ν hν
    have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
    have hβ_pos : 0 < β := by linarith only [(le_max_right _ _).trans ((le_max_right _ _).trans hβ)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Q.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))]
    exact lt_of_le_of_lt (h1 ν hν β ((le_max_left _ _).trans hβ)) (half_lt_self hε)
  -- Helper: squeeze a nonnegative function below `Q(refA β) * β^(-r)` eventually
  have hsqueeze : ∀ (f : ℝ → ℝ) (Q : PosPoly) (r : ℝ), 0 < r →
      (∀ᶠ β in atTop, 0 ≤ f β ∧ f β ≤ Q.eval (refA ν β) * β ^ (-r)) →
      Tendsto f atTop (𝓝 0) := fun f Q r hr hev =>
    squeeze_zero' (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2) (hpoly_rpow Q hr)
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  set QμB : PosPoly := (PosPoly.const (16 * Real.exp 7 * pExp ρ * ((ρ : ℝ) * Kminus) ^ (-pExp ρ))
    (by positivity)).mul (posOneAdd.pow 3)
  obtain ⟨βμB, _, hμB⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le QμB (sub_pos.mpr hpν) one_pos
  -- Common large-`β` facts for `y0 β = ⟨β, Kminus, 0, 0, 0⟩`
  set β_base : ℝ := max (max βF βB) (max βμB 16)
  have hbase : ∀ β ≥ β_base,
      let y0 : ChartState := ⟨β, Kminus, 0, 0, 0⟩
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let e := y0.speedE ν ρ
      let B := y0.B ρ
      let Δ := deltaScale M₀ ρ a β
      1 < β ∧ 1 ≤ a ∧ β ≤ P ∧ P ≤ 2 * β * a ∧ 0 < μ ∧
        μ * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - ν⁻¹) ∧
        0 ≤ e ∧ e ≤ 8 * (ρ * Kminus) ^ (pExp ρ) * a * β ^ (-pExp ρ) ∧
        ((ρ * Kminus) ^ (-pExp ρ) / 2) * β ^ (pExp ρ) ≤ B ∧
        M₀.coeff 0 * β ^ (1 - pExp ρ) ≤ Δ ∧ Δ = M₀.eval a * β ^ (1 - pExp ρ) := by
    intro β hβ
    have hFb := hF β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ)) ν hν
    have hBb := hB ν hν β ((le_max_right _ _).trans ((le_max_left _ _).trans hβ)) Kminus ⟨by linarith only [hKm], le_rfl⟩
    have hμBb := hμB ν hν β ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
    have hβ16 : 16 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
    have hβ1 : 1 < β := by linarith only [hβ16]
    have hβ0 : 0 < β := by linarith only [hβ16]
    have ha1 : 1 ≤ refA ν β := by linarith only [hFb.1]
    have hB_lo : ((ρ : ℝ) * Kminus) ^ (-pExp ρ) / 2 * β ^ pExp ρ ≤ chartB ρ β Kminus := by
      have h1 : chartB ρ β Kminus = (β / ((ρ : ℝ) * Kminus)) ^ pExp ρ := rfl
      conv_rhs => rw [h1, Real.div_rpow (by linarith only [hβ1]) (by positivity),
        div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_comm]
      have hnn : 0 ≤ ((ρ : ℝ) * Kminus) ^ (-pExp ρ) * β ^ pExp ρ := by positivity
      linarith only [hnn]
    have hμ_le : refMu ν β * refP ν β ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - ν⁻¹) := by
      simpa only [one_div] using hFb.2.2.2.2.2.2.2.2.1
    have he_bd : 0 ≤ (ChartState.mk β Kminus 0 0 0).speedE ν ρ ∧
        (ChartState.mk β Kminus 0 0 0).speedE ν ρ ≤ 8 * (ρ * Kminus) ^ (pExp ρ) * refA ν β * β ^ (-pExp ρ) := by
      unfold ChartState.speedE ChartState.A ChartState.B ChartState.a ChartState.mu
      simp only [mul_zero, Real.exp_zero]
      have hwd : calWdot β ≤ 4 := by
        unfold calWdot
        have hlog : 1 ≤ Real.log β := by
          have : Real.exp 1 ≤ β := (by have := Real.exp_one_lt_d9; linarith only [this, hβ16])
          have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
        have h1 : 2 / Real.log β ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [hlog]
        linarith only [h1]
      have hwd_nn : 0 ≤ calWdot β := by
        unfold calWdot; have : 0 < Real.log β := Real.log_pos hβ1; positivity
      have hB16 : 16 ≤ chartB ρ β Kminus := by linarith only [hBb.1, hβ16]
      have hB_pos : 0 < chartB ρ β Kminus := by linarith only [hB16]
      have hpB_pos : 0 < pExp ρ * chartB ρ β Kminus := by nlinarith only [hp1, hB_pos]
      have h2Wd : 2 * calWdot β ≤ pExp ρ * chartB ρ β Kminus := by nlinarith only [hwd, hp1, hB16]
      have hpBμ_le : pExp ρ * chartB ρ β Kminus * refMu ν β ≤ refA ν β := by
        have hμ1 : refMu ν β ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (-ν⁻¹) := by
          have h1' := (le_div_iff₀ hβ0).mpr ((mul_le_mul_of_nonneg_left hFb.2.2.2.2.1 hFb.2.2.2.2.2.2.2.1.le).trans hμ_le)
          calc refMu ν β ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - ν⁻¹) / β := h1'
            _ = 16 * Real.exp 7 * refA ν β ^ 3 * (β ^ (1 - ν⁻¹) / β ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (-ν⁻¹) := by rw [← Real.rpow_sub hβ0]; congr 2; ring
        have hB_eq : chartB ρ β Kminus = ((ρ : ℝ) * Kminus) ^ (-pExp ρ) * β ^ pExp ρ := by
          unfold chartB
          rw [Real.div_rpow hβ0.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_comm]
        have hQ_eq : QμB.eval (refA ν β) =
            16 * Real.exp 7 * pExp ρ * ((ρ : ℝ) * Kminus) ^ (-pExp ρ) * (1 + refA ν β) ^ 3 := by
          dsimp only [QμB]; simp [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd]
        rw [hQ_eq] at hμBb
        have ha3 : refA ν β ^ 3 ≤ (1 + refA ν β) ^ 3 := pow_le_pow_left₀ (by linarith only [ha1]) (by linarith only []) 3
        have hpow : β ^ pExp ρ * β ^ (-ν⁻¹) = β ^ (-(ν⁻¹ - pExp ρ)) := by rw [← Real.rpow_add hβ0]; congr 1; ring
        calc pExp ρ * chartB ρ β Kminus * refMu ν β
            ≤ pExp ρ * (((ρ : ℝ) * Kminus) ^ (-pExp ρ) * β ^ pExp ρ) * (16 * Real.exp 7 * refA ν β ^ 3 * β ^ (-ν⁻¹)) := by
              rw [hB_eq]; exact mul_le_mul_of_nonneg_left hμ1 (by positivity)
          _ = 16 * Real.exp 7 * pExp ρ * ((ρ : ℝ) * Kminus) ^ (-pExp ρ) * refA ν β ^ 3 * (β ^ pExp ρ * β ^ (-ν⁻¹)) := by ring
          _ ≤ 16 * Real.exp 7 * pExp ρ * ((ρ : ℝ) * Kminus) ^ (-pExp ρ) * (1 + refA ν β) ^ 3 * β ^ (-(ν⁻¹ - pExp ρ)) := by
              rw [hpow]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha3 (by positivity))
                (Real.rpow_nonneg hβ0.le _)
          _ ≤ 1 := hμBb
          _ ≤ refA ν β := ha1
      have hcs := chart_speed_bounds one_pos (by linarith only [ha1]) hpB_pos hFb.2.2.2.2.2.2.2.1.le
        hpBμ_le hwd_nn h2Wd
      refine ⟨(div_nonneg (by linarith only [ha1]) hpB_pos.le).trans hcs.1, hcs.2.trans ?_⟩
      have h1 : chartB ρ β Kminus = (β / ((ρ : ℝ) * Kminus)) ^ pExp ρ := rfl
      calc 4 * 1 * refA ν β / (pExp ρ * chartB ρ β Kminus)
          ≤ 4 * refA ν β / chartB ρ β Kminus := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by linarith only [ha1]) hB_pos (by nlinarith only [hp1, hB_pos])
        _ = 4 * ((ρ : ℝ) * Kminus) ^ pExp ρ * refA ν β * β ^ (-pExp ρ) := by
            rw [h1, Real.div_rpow hβ0.le (by positivity), div_div_eq_mul_div, Real.rpow_neg hβ0.le]; ring
        _ ≤ 8 * ((ρ : ℝ) * Kminus) ^ pExp ρ * refA ν β * β ^ (-pExp ρ) := by
            have : 0 ≤ ((ρ : ℝ) * Kminus) ^ pExp ρ * refA ν β * β ^ (-pExp ρ) := by positivity
            linarith only [this]
    have hM0_le : M₀.coeff 0 ≤ M₀.eval (refA ν β) := by
      have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      simpa [PosPoly.eval] using Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg (by linarith only [ha1]) j)) h0
    exact ⟨hβ1, ha1, hFb.2.2.2.2.1, hFb.2.2.2.2.2.1, hFb.2.2.2.2.2.2.2.1, hμ_le,
      he_bd.1, he_bd.2, hB_lo,
      mul_le_mul_of_nonneg_right hM0_le (Real.rpow_nonneg (by linarith only [hβ1]) _), rfl⟩
  -- Rewrite `interiorTheta` as sum of 8 terms and bound each by `Q_k(a) * β^(-r_k)`
  have hterm1 : Tendsto (fun β => Nθ.eval (refA ν β) * deltaScale M₀ ρ (refA ν β) β) atTop (𝓝 0) := by
    refine hsqueeze _ (Nθ.mul M₀) (pExp ρ - 1) (sub_pos.mpr hp1) ?_
    filter_upwards [eventually_ge_atTop β_base] with β hβ
    obtain ⟨hβ1, ha1, _, _, _, _, _, _, _, _, hΔeq⟩ := hbase β hβ
    rw [hΔeq, PosPoly.eval_mul]
    have hneg : -(pExp ρ - 1) = 1 - pExp ρ := by ring
    rw [hneg]
    exact ⟨mul_nonneg (Nθ.eval_nonneg (by linarith only [ha1])) (mul_nonneg (M₀.eval_nonneg (by linarith only [ha1]))
      (Real.rpow_nonneg (by linarith only [hβ1]) _)), by rw [mul_assoc]⟩
  have hterm2 : Tendsto (fun β =>
      let y0 : ChartState := ⟨β, Kminus, 0, 0, 0⟩
      Nθ.eval (refA ν β) * ((y0.speedE ν ρ + refMu ν β) * √(refP ν β) /
        deltaScale M₀ ρ (refA ν β) β)) atTop (𝓝 0) := by
    set C2 : ℝ := (8 * ((ρ : ℝ) * Kminus) ^ pExp ρ + 16 * Real.exp 7) * 2 / M₀.coeff 0
    have hC2_pos : 0 < C2 := by have := M₀.pos_zero; positivity
    set r2 : ℝ := min (1 / 2) (ν⁻¹ - pExp ρ + 1 / 2)
    have hr2_pos : 0 < r2 := lt_min (by norm_num) (by linarith only [hpν])
    refine hsqueeze _ (Nθ.mul ((PosPoly.const C2 hC2_pos).mul (posOneAdd.pow 4))) r2 hr2_pos ?_
    filter_upwards [eventually_ge_atTop β_base] with β hβ
    obtain ⟨hβ1, ha1, hPge, hPle, hμ0, hμP, he0, he_le, _, hΔ_lo, hΔeq⟩ := hbase β hβ
    have hβ0 : 0 < β := by linarith only [hβ1]
    have hP0 : 0 < refP ν β := lt_of_lt_of_le hβ0 hPge
    have hΔ0 : 0 < deltaScale M₀ ρ (refA ν β) β :=
      lt_of_lt_of_le (mul_pos M₀.pos_zero (Real.rpow_pos_of_pos hβ0 _)) hΔ_lo
    have hsqP : √(refP ν β) ≤ 2 * refA ν β * β ^ (1 / 2 : ℝ) := by
      have ha_sq : 2 * refA ν β ≤ (2 * refA ν β) ^ 2 := by nlinarith only [ha1]
      have h1 : refP ν β ≤ (2 * refA ν β) ^ 2 * β :=
        hPle.trans (by nlinarith only [ha_sq, hβ0])
      calc √(refP ν β) ≤ √((2 * refA ν β) ^ 2 * β) := Real.sqrt_le_sqrt h1
        _ = 2 * refA ν β * β ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [ha1]), Real.sqrt_eq_rpow]
    have hμ_le : refMu ν β ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (-ν⁻¹) := by
      have h1 : refMu ν β * β ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - ν⁻¹) :=
        (mul_le_mul_of_nonneg_left hPge hμ0.le).trans hμP
      have h2 := (le_div_iff₀ hβ0).mpr h1
      calc refMu ν β ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - ν⁻¹) / β := h2
        _ = 16 * Real.exp 7 * refA ν β ^ 3 * (β ^ (1 - ν⁻¹) / β ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (-ν⁻¹) := by
            rw [← Real.rpow_sub hβ0]; congr 2; ring
    have he_pow : β ^ (-pExp ρ) * β ^ (1 / 2 : ℝ) / β ^ (1 - pExp ρ) = β ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hβ0, ← Real.rpow_sub hβ0]; congr 1; ring
    have hμ_pow : β ^ (-ν⁻¹) * β ^ (1 / 2 : ℝ) / β ^ (1 - pExp ρ) = β ^ (-(ν⁻¹ - pExp ρ + 1 / 2)) := by
      rw [← Real.rpow_add hβ0, ← Real.rpow_sub hβ0]; congr 1; ring
    have hr_le1 : β ^ (-(1 / 2 : ℝ)) ≤ β ^ (-r2) :=
      Real.rpow_le_rpow_of_exponent_le hβ1.le (neg_le_neg (min_le_left _ _))
    have hr_le2 : β ^ (-(ν⁻¹ - pExp ρ + 1 / 2)) ≤ β ^ (-r2) :=
      Real.rpow_le_rpow_of_exponent_le hβ1.le (neg_le_neg (min_le_right _ _))
    have ha_pow : refA ν β ^ 3 * refA ν β ≤ (1 + refA ν β) ^ 4 := by
      have h1 : refA ν β ≤ 1 + refA ν β := by linarith only []
      have h2 : refA ν β ^ 4 ≤ (1 + refA ν β) ^ 4 := pow_le_pow_left₀ (by linarith only [ha1]) h1 4
      linarith only [h2]
    have ha_pow2 : refA ν β * refA ν β ≤ (1 + refA ν β) ^ 4 := by
      have : refA ν β ^ 2 ≤ refA ν β ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
      linarith only [this, ha_pow]
    refine ⟨mul_nonneg (Nθ.eval_nonneg (by linarith only [ha1])) (div_nonneg (mul_nonneg (add_nonneg he0 hμ0.le) (Real.sqrt_nonneg (refP ν β))) hΔ0.le), ?_⟩
    rw [PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd]
    rw [mul_assoc (Nθ.eval (refA ν β))]
    refine mul_le_mul_of_nonneg_left ?_ (Nθ.eval_nonneg (by linarith only [ha1]))
    have hnum_le : ((ChartState.mk β Kminus 0 0 0).speedE ν ρ + refMu ν β) * √(refP ν β) /
        deltaScale M₀ ρ (refA ν β) β ≤
        (8 * ((ρ : ℝ) * Kminus) ^ pExp ρ * (refA ν β * refA ν β) * 2 * (β ^ (-pExp ρ) * β ^ (1 / 2 : ℝ) / β ^ (1 - pExp ρ)) +
          16 * Real.exp 7 * (refA ν β ^ 3 * refA ν β) * 2 * (β ^ (-ν⁻¹) * β ^ (1 / 2 : ℝ) / β ^ (1 - pExp ρ))) / M₀.coeff 0 := by
      have hdiv := div_le_div_of_nonneg_left
        (mul_nonneg (add_nonneg he0 hμ0.le) (Real.sqrt_nonneg (refP ν β)))
        (mul_pos M₀.pos_zero (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ))) hΔ_lo
      have hm := mul_le_mul (add_le_add he_le hμ_le) hsqP (Real.sqrt_nonneg (refP ν β))
        (by positivity)
      have hdiv2 := (div_le_div_of_nonneg_right hm (mul_pos M₀.pos_zero (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ))).le)
      refine hdiv.trans (hdiv2.trans_eq ?_)
      have hM0ne := M₀.pos_zero.ne'
      have hbpne := (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).ne'
      field_simp [hM0ne, hbpne]
    rw [he_pow, hμ_pow] at hnum_le
    refine hnum_le.trans ?_
    have hA1 : 8 * ((ρ : ℝ) * Kminus) ^ pExp ρ * (refA ν β * refA ν β) * 2 * β ^ (-(1 / 2 : ℝ)) ≤
        8 * ((ρ : ℝ) * Kminus) ^ pExp ρ * (1 + refA ν β) ^ 4 * 2 * β ^ (-r2) := by
      have := mul_le_mul ha_pow2 hr_le1 (Real.rpow_nonneg hβ0.le _) (by positivity)
      have hm := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 8 * ((ρ : ℝ) * Kminus) ^ pExp ρ * 2)
      linarith only [hm]
    have hA2 : 16 * Real.exp 7 * (refA ν β ^ 3 * refA ν β) * 2 * β ^ (-(ν⁻¹ - pExp ρ + 1 / 2)) ≤
        16 * Real.exp 7 * (1 + refA ν β) ^ 4 * 2 * β ^ (-r2) := by
      have := mul_le_mul ha_pow hr_le2 (Real.rpow_nonneg hβ0.le _) (by positivity)
      have hm := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 16 * Real.exp 7 * 2)
      linarith only [hm]
    have hsum := div_le_div_of_nonneg_right (add_le_add hA1 hA2) M₀.pos_zero.le
    refine hsum.trans_eq ?_
    dsimp only [C2]; ring
  have hterm3 : Tendsto (fun β => Nθ.eval (refA ν β) * (refMu ν β * √(refP ν β))) atTop (𝓝 0) := by
    refine hsqueeze _ (Nθ.mul ((PosPoly.const (16 * Real.exp 7) (by positivity)).mul (posOneAdd.pow 3)))
      (ν⁻¹ - 1 / 2) (by linarith only [hL_gt1]) ?_
    filter_upwards [eventually_ge_atTop β_base] with β hβ
    obtain ⟨hβ1, ha1, hPge, _, hμ0, hμP, _, _, _, _, _⟩ := hbase β hβ
    have hβ0 : 0 < β := by linarith only [hβ1]
    have hP0 : 0 < refP ν β := lt_of_lt_of_le hβ0 hPge
    refine ⟨mul_nonneg (Nθ.eval_nonneg (by linarith only [ha1])) (mul_nonneg hμ0.le (Real.sqrt_nonneg _)), ?_⟩
    rw [PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nθ.eval_nonneg (by linarith only [ha1]))
    have hsq : refMu ν β * √(refP ν β) = refMu ν β * refP ν β / √(refP ν β) := by
      rw [eq_div_iff (Real.sqrt_pos.mpr hP0).ne', mul_assoc, Real.mul_self_sqrt hP0.le]
    rw [hsq]
    have hsq_ge : β ^ (1 / 2 : ℝ) ≤ √(refP ν β) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hPge
    have hdiv := div_le_div₀ (by positivity) hμP (Real.rpow_pos_of_pos hβ0 (1 / 2 : ℝ)) hsq_ge
    have hpow : β ^ (1 - ν⁻¹) / β ^ (1 / 2 : ℝ) = β ^ (-(ν⁻¹ - 1 / 2)) := by
      rw [← Real.rpow_sub hβ0]; congr 1; ring
    have ha3 : refA ν β ^ 3 ≤ (1 + refA ν β) ^ 3 := pow_le_pow_left₀ (by linarith only [ha1]) (by linarith only []) 3
    calc refMu ν β * refP ν β / √(refP ν β)
        ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - ν⁻¹) / β ^ (1 / 2 : ℝ) := hdiv
      _ = 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (-(ν⁻¹ - 1 / 2)) := by rw [← hpow]; ring
      _ ≤ 16 * Real.exp 7 * (1 + refA ν β) ^ 3 * β ^ (-(ν⁻¹ - 1 / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 (by positivity)) (Real.rpow_nonneg hβ0.le _)
  have hterm4 : Tendsto (fun β =>
      let y0 : ChartState := ⟨β, Kminus, 0, 0, 0⟩
      Nθ.eval (refA ν β) * (y0.speedE ν ρ * refP ν β)) atTop (𝓝 0) := by
    refine hsqueeze _ (Nθ.mul ((PosPoly.const (16 * ((ρ : ℝ) * Kminus) ^ pExp ρ) (by positivity)).mul
        (posOneAdd.pow 2))) (pExp ρ - 1) (sub_pos.mpr hp1) ?_
    filter_upwards [eventually_ge_atTop β_base] with β hβ
    obtain ⟨hβ1, ha1, hPge, hPle, _, _, he0, he_le, _, _, _⟩ := hbase β hβ
    have hβ0 : 0 < β := by linarith only [hβ1]
    have hP0 : 0 < refP ν β := lt_of_lt_of_le hβ0 hPge
    refine ⟨mul_nonneg (Nθ.eval_nonneg (by linarith only [ha1])) (mul_nonneg he0 hP0.le), ?_⟩
    rw [PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nθ.eval_nonneg (by linarith only [ha1]))
    have hpow : β ^ (-pExp ρ) * β = β ^ (-(pExp ρ - 1)) := by
      rw [← Real.rpow_add_one hβ0.ne']; congr 1; ring
    have ha2 : refA ν β * refA ν β ≤ (1 + refA ν β) ^ 2 := by nlinarith only [ha1]
    calc (ChartState.mk β Kminus 0 0 0).speedE ν ρ * refP ν β
        ≤ (8 * ((ρ : ℝ) * Kminus) ^ pExp ρ * refA ν β * β ^ (-pExp ρ)) * (2 * β * refA ν β) :=
          mul_le_mul he_le hPle hP0.le (by positivity)
      _ = 16 * ((ρ : ℝ) * Kminus) ^ pExp ρ * (refA ν β * refA ν β) * (β ^ (-pExp ρ) * β) := by ring
      _ ≤ 16 * ((ρ : ℝ) * Kminus) ^ pExp ρ * (1 + refA ν β) ^ 2 * β ^ (-(pExp ρ - 1)) := by
          rw [hpow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by positivity))
            (Real.rpow_nonneg hβ0.le _)
  have hterm5 : Tendsto (fun β => Nθ.eval (refA ν β) * (refP ν β) ^ (-pExp ρ)) atTop (𝓝 0) := by
    refine hsqueeze _ Nθ (pExp ρ) (by linarith only [hp1]) ?_
    filter_upwards [eventually_ge_atTop β_base] with β hβ
    obtain ⟨hβ1, ha1, hPge, _, _, _, _, _, _, _, _⟩ := hbase β hβ
    have hβ0 : 0 < β := by linarith only [hβ1]
    have hP0 : 0 < refP ν β := lt_of_lt_of_le hβ0 hPge
    refine ⟨mul_nonneg (Nθ.eval_nonneg (by linarith only [ha1])) (Real.rpow_nonneg hP0.le _), ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (Nθ.eval_nonneg (by linarith only [ha1]))
    rw [Real.rpow_neg hP0.le, Real.rpow_neg hβ0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hβ0 _) (Real.rpow_le_rpow hβ0.le hPge (by linarith only [hp1]))
  have hterm6 : Tendsto (fun β => Nθ.eval (refA ν β) * (refMu ν β * (refP ν β) ^ (2 - pExp ρ))) atTop (𝓝 0) := by
    refine hsqueeze _ (Nθ.mul ((PosPoly.const (32 * Real.exp 7) (by positivity)).mul (posOneAdd.pow 4)))
      (ν⁻¹ + pExp ρ - 2) (by linarith only [hp1, hL_gt1]) ?_
    filter_upwards [eventually_ge_atTop β_base] with β hβ
    obtain ⟨hβ1, ha1, hPge, hPle, hμ0, hμP, _, _, _, _, _⟩ := hbase β hβ
    have hβ0 : 0 < β := by linarith only [hβ1]
    have hP0 : 0 < refP ν β := lt_of_lt_of_le hβ0 hPge
    refine ⟨mul_nonneg (Nθ.eval_nonneg (by linarith only [ha1])) (mul_nonneg hμ0.le (Real.rpow_nonneg hP0.le _)), ?_⟩
    rw [PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nθ.eval_nonneg (by linarith only [ha1]))
    have hP_split : (refP ν β) ^ (2 - pExp ρ) = refP ν β * (refP ν β) ^ (1 - pExp ρ) := by
      rw [show (2 : ℝ) - pExp ρ = 1 + (1 - pExp ρ) by ring, Real.rpow_add hP0, Real.rpow_one]
    have hP1p : (refP ν β) ^ (1 - pExp ρ) ≤ β ^ (1 - pExp ρ) := by
      rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring, Real.rpow_neg hP0.le, Real.rpow_neg hβ0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hβ0 _) (Real.rpow_le_rpow hβ0.le hPge (by linarith only [hp1]))
    have hpow : β ^ (1 - ν⁻¹) * β ^ (1 - pExp ρ) = β ^ (-(ν⁻¹ + pExp ρ - 2)) := by
      rw [← Real.rpow_add hβ0]; congr 1; ring
    have ha3 : refA ν β ^ 3 ≤ (1 + refA ν β) ^ 4 :=
      (pow_le_pow_left₀ (by linarith only [ha1]) (by linarith only [] : refA ν β ≤ 1 + refA ν β) 3).trans
        (pow_le_pow_right₀ (by linarith only [ha1]) (by norm_num))
    calc refMu ν β * (refP ν β) ^ (2 - pExp ρ)
        = (refMu ν β * refP ν β) * (refP ν β) ^ (1 - pExp ρ) := by rw [hP_split]; ring
      _ ≤ (16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - ν⁻¹)) * β ^ (1 - pExp ρ) :=
          mul_le_mul hμP hP1p (Real.rpow_nonneg hP0.le _) (by positivity)
      _ = 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (-(ν⁻¹ + pExp ρ - 2)) := by rw [← hpow]; ring
      _ ≤ 32 * Real.exp 7 * (1 + refA ν β) ^ 4 * β ^ (-(ν⁻¹ + pExp ρ - 2)) := by
          have h1 := mul_le_mul_of_nonneg_left ha3 (by positivity : 0 ≤ 16 * Real.exp 7)
          have hnn : 0 ≤ Real.exp 7 * (1 + refA ν β) ^ 4 := by positivity
          have h2 : 16 * Real.exp 7 * (1 + refA ν β) ^ 4 ≤ 32 * Real.exp 7 * (1 + refA ν β) ^ 4 := by linarith only [hnn]
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hβ0.le _)
  have hterm7 : Tendsto (fun β =>
      let y0 : ChartState := ⟨β, Kminus, 0, 0, 0⟩
      Nθ.eval (refA ν β) * (y0.B ρ * deltaScale M₀ ρ (refA ν β) β)⁻¹) atTop (𝓝 0) := by
    set C7 : ℝ := 2 * ((ρ : ℝ) * Kminus) ^ pExp ρ / M₀.coeff 0
    have hC7_pos : 0 < C7 := by have := M₀.pos_zero; positivity
    refine hsqueeze _ (Nθ.mul (PosPoly.const C7 hC7_pos)) 1 one_pos ?_
    filter_upwards [eventually_ge_atTop β_base] with β hβ
    obtain ⟨hβ1, ha1, _, _, _, _, _, _, hB_lo, hΔ_lo, _⟩ := hbase β hβ
    have hβ0 : 0 < β := by linarith only [hβ1]
    have hB0 : 0 < (ChartState.mk β Kminus 0 0 0).B ρ := lt_of_lt_of_le (by positivity) hB_lo
    have hΔ0 : 0 < deltaScale M₀ ρ (refA ν β) β :=
      lt_of_lt_of_le (mul_pos M₀.pos_zero (Real.rpow_pos_of_pos hβ0 _)) hΔ_lo
    refine ⟨mul_nonneg (Nθ.eval_nonneg (by linarith only [ha1])) (inv_nonneg.mpr (mul_nonneg hB0.le hΔ0.le)), ?_⟩
    rw [PosPoly.eval_mul, PosPoly.eval_const, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nθ.eval_nonneg (by linarith only [ha1]))
    have hprod_lo : ((ρ : ℝ) * Kminus) ^ (-pExp ρ) / 2 * M₀.coeff 0 * β ≤
        (ChartState.mk β Kminus 0 0 0).B ρ * deltaScale M₀ ρ (refA ν β) β := by
      have h1 := mul_le_mul hB_lo hΔ_lo (mul_pos M₀.pos_zero (Real.rpow_pos_of_pos hβ0 _)).le hB0.le
      refine le_trans ?_ h1
      have hpow : β ^ pExp ρ * β ^ (1 - pExp ρ) = β := by
        rw [← Real.rpow_add hβ0]; ring_nf; exact Real.rpow_one β
      have hrew : ((ρ : ℝ) * Kminus) ^ (-pExp ρ) / 2 * M₀.coeff 0 * β =
          ((ρ : ℝ) * Kminus) ^ (-pExp ρ) / 2 * β ^ pExp ρ * (M₀.coeff 0 * β ^ (1 - pExp ρ)) := by
        calc ((ρ : ℝ) * Kminus) ^ (-pExp ρ) / 2 * M₀.coeff 0 * β
            = ((ρ : ℝ) * Kminus) ^ (-pExp ρ) / 2 * M₀.coeff 0 * (β ^ pExp ρ * β ^ (1 - pExp ρ)) := by rw [hpow]
          _ = ((ρ : ℝ) * Kminus) ^ (-pExp ρ) / 2 * β ^ pExp ρ * (M₀.coeff 0 * β ^ (1 - pExp ρ)) := by ring
      exact hrew.le
    have hinv := inv_anti₀ (by have := M₀.pos_zero; positivity) hprod_lo
    refine hinv.trans_eq ?_
    rw [Real.rpow_neg_one, Real.rpow_neg (by positivity)]
    dsimp only [C7]; field_simp [M₀.pos_zero.ne', hβ0.ne']
  have hterm8 : Tendsto (fun β => Nθ.eval (refA ν β) * (refP ν β) ^ (-H')) atTop (𝓝 0) := by
    refine hsqueeze _ Nθ H' hH' ?_
    filter_upwards [eventually_ge_atTop β_base] with β hβ
    obtain ⟨hβ1, ha1, hPge, _, _, _, _, _, _, _, _⟩ := hbase β hβ
    have hβ0 : 0 < β := by linarith only [hβ1]
    have hP0 : 0 < refP ν β := lt_of_lt_of_le hβ0 hPge
    refine ⟨mul_nonneg (Nθ.eval_nonneg (by linarith only [ha1])) (Real.rpow_nonneg hP0.le _), ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (Nθ.eval_nonneg (by linarith only [ha1]))
    rw [Real.rpow_neg hP0.le, Real.rpow_neg hβ0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hβ0 _) (Real.rpow_le_rpow hβ0.le hPge hH'.le)
  have hsum := ((((((hterm1.add hterm2).add hterm3).add hterm4).add hterm5).add hterm6).add hterm7).add hterm8
  simp only [add_zero] at hsum
  refine hsum.congr fun β => ?_
  unfold interiorTheta ChartState.a ChartState.P ChartState.mu
  dsimp only
  ring

/-- **Two-sided comparability of `β`, `refP ν β`, and `refMu ν β` with `exp (c * refA ν β)`** up to
explicit powers of `refA ν β` (`ProfileC1.assemblev3_theorem` + `refA_facts_eventually` +
`refMu_asymp_canon`). -/
lemma exp_a_comparable_beta_P_mu {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, 4 < β₀ ∧
      ∀ β ≥ β₀,
        let a := refA ν β
        let P := refP ν β
        let μ := refMu ν β
        -- `β` vs `exp (a / 2)`
        Real.exp (-7) * a⁻¹ * Real.exp (a / 2) ≤ β ∧
        β ≤ Real.exp 7 * a * Real.exp (a / 2) ∧
        -- `P` vs `exp (a / 2)`
        Real.exp (-7) * a⁻¹ * Real.exp (a / 2) ≤ P ∧
        P ≤ 2 * Real.exp 7 * a ^ 2 * Real.exp (a / 2) ∧
        -- `μ` vs `exp (-(a / (2 * ν)))`
        (1 / 4) * a * Real.exp (-(a / (2 * ν))) ≤ μ ∧
        μ ≤ 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βμ, _, hμ⟩ := refMu_asymp_canon hν1 hν2
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  set β₀ : ℝ := max (max βF βμ) (max βAs 16)
  refine ⟨β₀, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16) ((le_max_right _ _).trans (le_max_right _ _)), fun β hβ => ?_⟩
  have hFb := hF β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ)) ν hν
  have hμb := hμ β ((le_max_right _ _).trans ((le_max_left _ _).trans hβ))
  have hAsb := (hAs ν hν).2.2.2.2.2.2.2 β ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hβ16 : 16 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hβ1 : 1 < β := by linarith only [hβ16]
  have ha50 : 50000 ≤ refA ν β := hFb.1
  have ha_pos : 0 < refA ν β := by linarith only [ha50]
  have hlog_pos : 0 < Real.log β := Real.log_pos hβ1
  have hlog_le_a : Real.log β ≤ refA ν β := hFb.2.2.1
  -- `|refA ν β - 2 log β| ≤ log (log β) + 7` from `assemblev3_theorem`
  have habs_a : |refA ν β - 2 * Real.log β| ≤ Real.log (Real.log β) + 7 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h1, _, _, _⟩ := hAsb
    exact h1
  have hlog_a : Real.log (Real.log β) ≤ Real.log (refA ν β) :=
    Real.log_le_log hlog_pos hlog_le_a
  have h1 := (abs_le.mp habs_a).1
  have h2 := (abs_le.mp habs_a).2
  have hβ_lo : Real.exp (-7) * (refA ν β)⁻¹ * Real.exp (refA ν β / 2) ≤ β := by
    have hexp : refA ν β / 2 - Real.log (refA ν β) - 7 ≤ Real.log β := by
      have hlog_nn : 0 ≤ Real.log (refA ν β) := Real.log_nonneg (by linarith only [ha50])
      linarith only [h2, hlog_a, hlog_nn]
    have he := Real.exp_le_exp.mpr hexp
    rw [Real.exp_log (by linarith only [hβ1])] at he
    have hrew : Real.exp (refA ν β / 2 - Real.log (refA ν β) - 7) =
        Real.exp (-7) * (refA ν β)⁻¹ * Real.exp (refA ν β / 2) := by
      rw [show refA ν β / 2 - Real.log (refA ν β) - 7 = -7 + (-Real.log (refA ν β) + refA ν β / 2) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg (Real.log (refA ν β)), Real.exp_log ha_pos]; ring
    rwa [hrew] at he
  have hβ_hi : β ≤ Real.exp 7 * refA ν β * Real.exp (refA ν β / 2) := by
    have hexp : Real.log β ≤ refA ν β / 2 + Real.log (refA ν β) + 7 := by
      have hlog_nn : 0 ≤ Real.log (refA ν β) := Real.log_nonneg (by linarith only [ha50])
      linarith only [h1, hlog_a, hlog_nn]
    have he := Real.exp_le_exp.mpr hexp
    rw [Real.exp_log (by linarith only [hβ1])] at he
    refine he.trans_eq ?_
    rw [show refA ν β / 2 + Real.log (refA ν β) + 7 = 7 + Real.log (refA ν β) + refA ν β / 2 by ring,
      Real.exp_add, Real.exp_add, Real.exp_log ha_pos]
  have hP_lo : Real.exp (-7) * (refA ν β)⁻¹ * Real.exp (refA ν β / 2) ≤ refP ν β :=
    hβ_lo.trans hFb.2.2.2.2.1
  have hP_hi : refP ν β ≤ 2 * Real.exp 7 * refA ν β ^ 2 * Real.exp (refA ν β / 2) := by
    calc refP ν β ≤ 2 * β * refA ν β := hFb.2.2.2.2.2.1
      _ ≤ 2 * (Real.exp 7 * refA ν β * Real.exp (refA ν β / 2)) * refA ν β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_hi zero_le_two) ha_pos.le
      _ = 2 * Real.exp 7 * refA ν β ^ 2 * Real.exp (refA ν β / 2) := by ring
  have hμ_lo : (1 / 4) * refA ν β * Real.exp (-(refA ν β / (2 * ν))) ≤ refMu ν β := by
    have hrad : 1 / 2 ≤ √(2 * refA ν β / (Real.pi * ν)) := by
      have hpiν_pos : 0 < Real.pi * ν := mul_pos Real.pi_pos (by linarith only [hν1])
      have hpiν_lt : Real.pi * ν < 4 := by nlinarith only [Real.pi_lt_four, hν2, Real.pi_pos]
      have h1 : (1 / 4 : ℝ) ≤ 2 * refA ν β / (Real.pi * ν) := by
        rw [div_le_div_iff₀ (by norm_num) hpiν_pos]
        nlinarith only [ha50, hpiν_lt]
      have h2 := Real.sqrt_le_sqrt h1
      have h14 : √(1 / 4 : ℝ) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith only [h2, h14]
    have hmul : (1 / 4) * refA ν β * Real.exp (-(refA ν β / (2 * ν))) ≤
        1 / 2 * (refA ν β * √(2 * refA ν β / (Real.pi * ν)) * Real.exp (-(refA ν β / (2 * ν)))) := by
      have := mul_le_mul_of_nonneg_left hrad
        (mul_nonneg (show (0 : ℝ) ≤ 1 / 2 * refA ν β by positivity) (Real.exp_pos (-(refA ν β / (2 * ν)))).le)
      linarith only [this]
    exact hmul.trans hμb.1
  have hμ_hi : refMu ν β ≤ 4 * refA ν β ^ 2 * Real.exp (-(refA ν β / (2 * ν))) := by
    have hrad : √(2 * refA ν β / (Real.pi * ν)) ≤ 2 * refA ν β := by
      have hpiν_ge : 3 / 2 ≤ Real.pi * ν := by nlinarith only [Real.pi_gt_three, hν1]
      have h1 : 2 * refA ν β / (Real.pi * ν) ≤ (2 * refA ν β) ^ 2 := by
        rw [div_le_iff₀ (by linarith only [hpiν_ge])]
        nlinarith only [ha50, hpiν_ge]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith only [ha50]))
    have hmul : 2 * (refA ν β * √(2 * refA ν β / (Real.pi * ν)) * Real.exp (-(refA ν β / (2 * ν)))) ≤
        4 * refA ν β ^ 2 * Real.exp (-(refA ν β / (2 * ν))) := by
      have := mul_le_mul_of_nonneg_left hrad
        (mul_nonneg (show (0 : ℝ) ≤ 2 * refA ν β by positivity) (Real.exp_pos (-(refA ν β / (2 * ν)))).le)
      linarith only [this]
    exact hμb.2.trans hmul
  exact ⟨hβ_lo, hβ_hi, hP_lo, hP_hi, hμ_lo, hμ_hi⟩

lemma chartPathCtx_continuousOn_β {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ S : ℝ}
    (hctx : ChartPathCtx ν ρ y s₀ S) : ContinuousOn y.β (Icc s₀ S) :=
  fun t ht => (hctx.deriv_β t ht).continuousWithinAt

lemma chartPathCtx_continuousOn_K {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ S : ℝ}
    (hctx : ChartPathCtx ν ρ y s₀ S) : ContinuousOn y.K (Icc s₀ S) :=
  fun t ht => (hctx.deriv_K t ht).continuousWithinAt

lemma posPoly_le_const_oneAddPow (P : PosPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → P.eval a ≤ C * (1 + a) ^ P.deg := by
  refine ⟨∑ k ∈ Finset.range (P.deg + 1), P.coeff k, ?_, fun a ha => ?_⟩
  · have h0 : 0 ∈ Finset.range (P.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    exact lt_of_lt_of_le P.pos_zero (Finset.single_le_sum (fun j _ => P.nonneg j) h0)
  · rw [PosPoly.eval, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ P.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ha (by linarith only []) k).trans
      (pow_le_pow_right₀ (by linarith only [ha]) hk_le)) (P.nonneg k)

/-- **Universal `IsSlowPathOnPow` for `Afn(a) = exp (c * a)`** along any `ChartPathCtx` trajectory
satisfying `(H1)` (`ChartGaugeH1'`), for ANY exponent `c : ℝ`. -/
lemma isSlowPathOnPow_exp {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) {Kminus Kplus : ℝ} (_hKm : 0 < Kminus) (_hKmp : Kminus ≤ Kplus)
    (M₀ Ng : PosPoly) :
    ∃ (Cv β₀ : ℝ), 0 < Cv ∧ 4 < β₀ ∧
      ∀ (c : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartPathCtx ν ρ y s₀ S →
        β₀ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ S →
        Dyn.V.IsSlowPathOnPow ν ρ ((Ng.deg : ℝ) + 4) Cv |c| y.β (fun a => Real.exp (c * a)) s₀ S := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp_le2 : pExp ρ ≤ 2 := by
    unfold pExp; have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨CNg, hCNg_pos, hNg_le⟩ := posPoly_le_const_oneAddPow Ng
  set Cv : ℝ := 12 * CNg * (4 : ℝ) ^ (Ng.deg + 4)
  set β₀ : ℝ := max βF (10 ^ 8)
  refine ⟨Cv, β₀, by positivity, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 10 ^ 8) (le_max_right _ _),
    fun c y s₀ S hctx hβ₀ hH1 => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, β₀ ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 ht)
  refine ⟨hctx.s₀_lt_s₁, chartPathCtx_continuousOn_β hctx, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hFb := hF (y.β t) ((le_max_left _ _).trans (hβ_ge t ht)) ν hν
    have hβ8 : (10 ^ 8 : ℝ) ≤ y.β t := (le_max_right _ _).trans (hβ_ge t ht)
    exact ⟨by linarith only [hβ8], by linarith only [hFb.1], Real.exp_pos _⟩
  · intro t ht
    have hFb := hF (y.β t) ((le_max_left _ _).trans (hβ_ge t ht)) ν hν
    obtain ⟨a', ha', _, ha'_hi⟩ := hFb.2.2.2.2.2.2.2.2.2.1
    have hβ_pos : 0 < y.β t := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (hβ_ge t ht))
    have hcomp : HasDerivWithinAt (fun r => refA ν (y.β r))
        (a' * ((y.state t).phiBeta ν ρ)) (Icc s₀ S) t :=
      ha'.comp_hasDerivWithinAt t (hctx.deriv_β t ht)
    refine ⟨hcomp.differentiableWithinAt, ?_⟩
    rw [hcomp.derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁ t ht)]
    have he_bd := (hH1 t ht).2.2.1
    have he_hi := (hH1 t ht).2.2.2.1
    set at' := refA ν (y.β t)
    set Pt := refP ν (y.β t)
    have ha50 : 50000 ≤ at' := hFb.1
    have ha_pos : 0 < at' := by linarith only [ha50]
    have hPt_pos : 0 < Pt := by linarith only [hFb.2.2.2.1]
    have hPle : Pt ≤ 2 * y.β t * at' := hFb.2.2.2.2.2.1
    have hβ_inv : (y.β t) ^ (-pExp ρ) ≤ (2 * at') ^ pExp ρ * Pt ^ (-pExp ρ) := by
      have h1 : Pt ^ pExp ρ ≤ (2 * at') ^ pExp ρ * (y.β t) ^ pExp ρ := by
        rw [← Real.mul_rpow (by positivity) hβ_pos.le]
        exact Real.rpow_le_rpow hPt_pos.le (by linarith only [hPle]) (by linarith only [hp1])
      rw [Real.rpow_neg hβ_pos.le, Real.rpow_neg hPt_pos.le]
      rw [inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hβ_pos (pExp ρ))]
      have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.rpow_pos_of_pos hPt_pos (pExp ρ)).le)
      rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hPt_pos (pExp ρ)).ne'] at this
      linarith only [this, show (y.β t) ^ pExp ρ * ((2 * at') ^ pExp ρ * (Pt ^ pExp ρ)⁻¹) =
        (2 * at') ^ pExp ρ * (y.β t) ^ pExp ρ * (Pt ^ pExp ρ)⁻¹ by ring]
    have hNg_pow : Ng.eval at' ≤ CNg * (2 * at') ^ Ng.deg := by
      have h1 := hNg_le at' ha_pos.le
      have h2 : 1 + at' ≤ 2 * at' := by linarith only [ha50]
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) hCNg_pos.le)
    have h2ap : (2 * at') ^ pExp ρ ≤ (2 * at') ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [ha50]) hp_le2
    have hrew_prod : a' * (y.state t).phiBeta ν ρ = (y.β t * a') * (y.state t).speedE ν ρ := by
      unfold ChartState.phiBeta; change a' * (y.β t * (y.state t).speedE ν ρ) = _; ring
    rw [hrew_prod, abs_mul, abs_of_nonneg he_bd]
    have ha'_abs : |y.β t * a'| ≤ 3 := by
      rw [abs_of_pos (by linarith only [hFb.2.2.2.2.2.2.2.2.2.1.choose_spec.2.1,
        (by
          have h1 := (hFb.2.2.2.2.2.2.2.2.2.1).choose_spec
          have h2 : a' = (hFb.2.2.2.2.2.2.2.2.2.1).choose := ha'.unique h1.1
          rw [h2]; exact h1.2.1 : 9 / 5 ≤ y.β t * a')])]
      linarith only [ha'_hi]
    calc |y.β t * a'| * (y.state t).speedE ν ρ
        ≤ 3 * (Ng.eval at' * (y.β t) ^ (-pExp ρ)) :=
          mul_le_mul ha'_abs he_hi he_bd (by norm_num)
      _ ≤ 3 * ((CNg * (2 * at') ^ Ng.deg) * ((2 * at') ^ (2 : ℝ) * Pt ^ (-pExp ρ))) := by
          gcongr
          exact hβ_inv.trans (mul_le_mul_of_nonneg_right h2ap (Real.rpow_nonneg hPt_pos.le _))
      _ = 3 * CNg * ((2 * at') ^ (Ng.deg : ℝ) * (2 * at') ^ (2 : ℝ)) * Pt ^ (-pExp ρ) := by
          rw [Real.rpow_natCast]; ring
      _ ≤ Cv * at' ^ ((Ng.deg : ℝ) + 4) * Pt ^ (-pExp ρ) := by
          rw [← Real.rpow_add (by positivity : 0 < 2 * at'), Real.mul_rpow zero_le_two ha_pos.le]
          have hpow_a : at' ^ ((Ng.deg : ℝ) + 2) ≤ at' ^ ((Ng.deg : ℝ) + 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [ha50]) (by linarith)
          have hpow_2 : (2 : ℝ) ^ ((Ng.deg : ℝ) + 2) ≤ (4 : ℝ) ^ (Ng.deg + 4) := by
            rw [show ((Ng.deg : ℝ) + 2) = ((Ng.deg + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
            exact (pow_le_pow_left₀ zero_le_two (by norm_num : (2 : ℝ) ≤ 4) _).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          have h1 : 3 * CNg * ((2 : ℝ) ^ ((Ng.deg : ℝ) + 2) * at' ^ ((Ng.deg : ℝ) + 2)) ≤
              Cv * at' ^ ((Ng.deg : ℝ) + 4) := by
            dsimp only [Cv]
            have hm := mul_le_mul hpow_2 hpow_a (Real.rpow_nonneg ha_pos.le _) (by positivity)
            have h3 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3 * CNg)
            have hnn : 0 ≤ CNg * ((4 : ℝ) ^ (Ng.deg + 4) * at' ^ ((Ng.deg : ℝ) + 4)) := by positivity
            linarith only [h3, hnn]
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hPt_pos.le _)
  · exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  · intro a ha
    refine ⟨Real.exp_pos _, ?_⟩
    have hd : HasDerivAt (fun x : ℝ => Real.exp (c * x)) (c * Real.exp (c * a)) a :=
      ((Real.hasDerivAt_exp (c * a)).comp a ((hasDerivAt_id a).const_mul c)).congr_deriv (by ring)
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 a ha),
      mul_div_cancel_right₀ c (Real.exp_pos _).ne']

set_option maxHeartbeats 600000 in
/-- **Universal integrating-factor ratio bounds `Js / Jt`** under `pExp ρ < ν⁻¹`, `ChartPathCtx`,
and `ChartGaugeH1'`: for any `σ > 0`, once `βstar` is large enough:
1. Globally on `Icc s₀ S`: `0 < Js / Jt ≤ exp (σ * as * |s - t|)` (in fact `≤ exp (σ * |s - t|)`),
2. On `nearSet` (`|a_t - a_s| ≤ 1`): `Js / Jt ≤ 8`,
3. For `t ≤ s`: `exp (-(Ps * (s - t))) * (Js / Jt) ≤ exp (-(Ps / 2) * (s - t))`. -/
lemma factorJ_ratio_bounds {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) {Kminus Kplus : ℝ}
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (M₀ Ng : PosPoly)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ βstar : ℝ, 4 < βstar ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ),
        ChartPathCtx ν ρ y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ t ∈ Icc s₀ S,
          let Js := y.factorJ ν ρ s₀ s
          let Jt := y.factorJ ν ρ s₀ t
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          0 < Js / Jt ∧
          Js / Jt ≤ Real.exp (σ * as * |s - t|) ∧
          (|refA ν (y.β t) - as| ≤ 1 → Js / Jt ≤ 8) ∧
          (t ≤ s → Real.exp (-(Ps * (s - t))) * (Js / Jt) ≤ Real.exp (-(Ps / 2) * (s - t))) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨_, _, βsp, _, _, _, hsp⟩ := chart_speed_two_sided_of_gauge hν1 hν2 hKm hKmp M₀ Ng
  set c_e : ℝ := ((ρ : ℝ) * (Kminus / 2)) ^ pExp ρ / (2 * pExp ρ)
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hc_e_pos : 0 < c_e := by positivity
  -- `Ng(a) * β^(-p) ≤ min σ 1 / 4` and `16 e^7 a^3 β^(-1/ν) ≤ min (min σ 1 / 8) (c_e * β^(-p) / 4)`
  obtain ⟨β1, _, h1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Ng (by linarith only [hp1])
    (show (0 : ℝ) < min σ 1 / 4 by positivity)
  set Qμ : PosPoly := (PosPoly.const (32 * Real.exp 7) (by positivity)).mul (posOneAdd.pow 3)
  obtain ⟨β2, _, h2⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Qμ (sub_pos.mpr hpν)
    (show (0 : ℝ) < min (min σ 1 / 4) (c_e / 4) by positivity)
  obtain ⟨β3, _, h3⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (sub_pos.mpr hp1)
    (show (0 : ℝ) < 1 / 8 by norm_num)
  set βstar : ℝ := max (max (max βF βC) (max βsp 16)) (max (max β1 β2) β3)
  refine ⟨βstar, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16)
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
    fun y s₀ S hctx hβ₀ hH1 => ?_⟩
  have hβ_ge : ∀ r ∈ Icc s₀ S, βstar ≤ y.β r := fun r hr =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 hr)
  have hceps : ContinuousOn (fun r => (y.state r).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx (fun β hβ' => ?_) (fun r hr =>
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge r hr))))
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hε_bds : ∀ r ∈ Icc s₀ S,
      0 ≤ (y.state r).eps ν ρ ∧
      (y.state r).eps ν ρ ≤ min σ 1 ∧
      (y.state r).eps ν ρ ≤ 2 * (y.state r).speedE ν ρ := by
    intro r hr
    have hbr := hβ_ge r hr
    have hFr := hF (y.β r) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hbr))) ν hν
    have hspr := (hsp y s₀ S hctx ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀))) hH1).2.2.2.1 r hr
    have h1r := h1 ν hν (y.β r) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hbr)))
    have h2r := h2 ν hν (y.β r) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hbr)))
    have h3r := h3 ν hν (y.β r) ((le_max_right _ _).trans ((le_max_right _ _).trans hbr))
    have hβ16 : 16 ≤ y.β r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hbr))
    have hβ0 : 0 < y.β r := by linarith only [hβ16]
    have ha50 : 50000 ≤ refA ν (y.β r) := hFr.1
    have hA_le2 : (y.state r).A ≤ 2 := by
      have hh : |y.h r| ≤ 1 / 8 := by
        have h1' : |(y.state r).b| + |y.h r| + |y.cVelOn ν (Icc s₀ S) r| ≤
            Ng.eval (refA ν (y.β r)) * deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) := (hH1 r hr).2.2.2.2
        have h3' : Ng.eval (refA ν (y.β r)) * deltaScale M₀ ρ (refA ν (y.β r)) (y.β r) ≤ 1 / 8 := by
          unfold deltaScale
          rw [PosPoly.eval_mul] at h3r
          have hneg : -(pExp ρ - 1) = 1 - pExp ρ := by ring
          rw [hneg] at h3r; linarith only [h3r]
        linarith only [h1', h3', abs_nonneg (y.state r).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) r)]
      unfold ChartState.A
      have h1' : 2 * y.h r ≤ 1 / 4 := by linarith only [(abs_le.mp hh).2]
      refine (Real.exp_le_exp.mpr h1').trans ?_
      by_contra hlt
      push Not at hlt
      have h4 : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt zero_le_two (by norm_num)
      rw [← Real.exp_nat_mul] at h4; norm_num at h4
      linarith only [h4, Real.exp_one_lt_d9]
    have hμ_le : 2 * refMu ν (y.β r) ≤ min (min σ 1 / 4) (c_e / 4) * (y.β r) ^ (-pExp ρ) := by
      have hμ_r : refMu ν (y.β r) ≤ 16 * Real.exp 7 * refA ν (y.β r) ^ 3 * (y.β r) ^ (-ν⁻¹) := by
        have hμP : refMu ν (y.β r) * refP ν (y.β r) ≤ 16 * Real.exp 7 * refA ν (y.β r) ^ 3 * (y.β r) ^ (1 - ν⁻¹) := by
          simpa only [one_div] using hFr.2.2.2.2.2.2.2.2.1
        have h1' := (le_div_iff₀ hβ0).mpr ((mul_le_mul_of_nonneg_left hFr.2.2.2.2.1 hFr.2.2.2.2.2.2.2.1.le).trans hμP)
        calc refMu ν (y.β r) ≤ 16 * Real.exp 7 * refA ν (y.β r) ^ 3 * (y.β r) ^ (1 - ν⁻¹) / y.β r := h1'
          _ = 16 * Real.exp 7 * refA ν (y.β r) ^ 3 * ((y.β r) ^ (1 - ν⁻¹) / (y.β r) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 16 * Real.exp 7 * refA ν (y.β r) ^ 3 * (y.β r) ^ (-ν⁻¹) := by rw [← Real.rpow_sub hβ0]; congr 2; ring
      have hQ_eq : Qμ.eval (refA ν (y.β r)) = 32 * Real.exp 7 * (1 + refA ν (y.β r)) ^ 3 := by
        dsimp only [Qμ]; simp [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, eval_posOneAdd]
      rw [hQ_eq] at h2r
      have ha3 : refA ν (y.β r) ^ 3 ≤ (1 + refA ν (y.β r)) ^ 3 :=
        pow_le_pow_left₀ (by linarith only [ha50]) (by linarith only []) 3
      have hpow : (y.β r) ^ (-ν⁻¹) = (y.β r) ^ (-(ν⁻¹ - pExp ρ)) * (y.β r) ^ (-pExp ρ) := by
        rw [← Real.rpow_add hβ0]; congr 1; ring
      calc 2 * refMu ν (y.β r)
          ≤ 32 * Real.exp 7 * refA ν (y.β r) ^ 3 * (y.β r) ^ (-ν⁻¹) := by linarith only [hμ_r]
        _ ≤ 32 * Real.exp 7 * (1 + refA ν (y.β r)) ^ 3 * (y.β r) ^ (-(ν⁻¹ - pExp ρ)) * (y.β r) ^ (-pExp ρ) := by
            rw [hpow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 (by positivity))
                (Real.rpow_nonneg hβ0.le _)) (Real.rpow_nonneg hβ0.le _)
        _ ≤ min (min σ 1 / 4) (c_e / 4) * (y.β r) ^ (-pExp ρ) :=
            mul_le_mul_of_nonneg_right h2r (Real.rpow_nonneg hβ0.le _)
    have he_le : (y.state r).speedE ν ρ ≤ min σ 1 / 4 := (hH1 r hr).2.2.2.1.trans h1r
    have he_ge : c_e * refA ν (y.β r) * (y.β r) ^ (-pExp ρ) ≤ (y.state r).speedE ν ρ := by
      have hBr_hi : (y.state r).B ρ ≤ (y.β r / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ :=
        Real.rpow_le_rpow (div_nonneg hβ0.le (mul_nonneg hρ0.le (hctx.K_pos r hr).le))
          (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 (half_pos hKm))
            (mul_le_mul_of_nonneg_left (hH1 r hr).1 hρ0.le)) hp0.le
      have hBr_pos : 0 < (y.state r).B ρ := Real.rpow_pos_of_pos (div_pos hβ0 (mul_pos hρ0 (hctx.K_pos r hr))) _
      have h1' : refA ν (y.β r) / (2 * pExp ρ * (y.β r / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ) ≤
          refA ν (y.β r) / (2 * pExp ρ * (y.state r).B ρ) :=
        div_le_div_of_nonneg_left (by linarith only [ha50]) (by positivity)
          (mul_le_mul_of_nonneg_left hBr_hi (by positivity))
      refine le_trans ?_ (h1'.trans hspr.1)
      have hKm0 : 0 < (ρ : ℝ) * (Kminus / 2) := mul_pos hρ0 (half_pos hKm)
      rw [Real.div_rpow hβ0.le hKm0.le, Real.rpow_neg hβ0.le]
      dsimp only [c_e]
      field_simp [hp0.ne', (Real.rpow_pos_of_pos hβ0 (pExp ρ)).ne',
        (Real.rpow_pos_of_pos hKm0 (pExp ρ)).ne']
      exact le_rfl
    have hAμ_le : (y.state r).A * refMu ν (y.β r) ≤ 2 * refMu ν (y.β r) :=
      mul_le_mul_of_nonneg_right hA_le2 hFr.2.2.2.2.2.2.2.1.le
    have hbp1 : (y.β r) ^ (-pExp ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hβ16]) (by linarith only [hp1])
    have hAμ_le_e : (y.state r).A * refMu ν (y.β r) ≤ (y.state r).speedE ν ρ := by
      have h1' : min (min σ 1 / 4) (c_e / 4) * (y.β r) ^ (-pExp ρ) ≤ c_e * refA ν (y.β r) * (y.β r) ^ (-pExp ρ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hβ0.le _)
        have hm := min_le_right (min σ 1 / 4) (c_e / 4)
        nlinarith only [hm, hc_e_pos, ha50]
      exact (hAμ_le.trans hμ_le).trans (h1'.trans he_ge)
    have hAμ_le_σ : (y.state r).A * refMu ν (y.β r) ≤ min σ 1 / 4 := by
      have h1' : min (min σ 1 / 4) (c_e / 4) * (y.β r) ^ (-pExp ρ) ≤ min σ 1 / 4 * 1 :=
        mul_le_mul (min_le_left _ _) hbp1 (Real.rpow_nonneg hβ0.le _) (by positivity)
      exact (hAμ_le.trans hμ_le).trans (by linarith only [h1'])
    unfold ChartState.eps ChartState.mu
    refine ⟨add_nonneg (hH1 r hr).2.2.1 (mul_nonneg (Real.exp_pos _).le hFr.2.2.2.2.2.2.2.1.le),
      by change (y.state r).speedE ν ρ + (y.state r).A * refMu ν (y.β r) ≤ min σ 1; linarith only [he_le, hAμ_le_σ, show (0 : ℝ) < min σ 1 by positivity],
      by change (y.state r).speedE ν ρ + (y.state r).A * refMu ν (y.β r) ≤ 2 * (y.state r).speedE ν ρ; linarith only [hAμ_le_e]⟩
  intro s hs t ht
  set Js := y.factorJ ν ρ s₀ s
  set Jt := y.factorJ ν ρ s₀ t
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs)))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hratio_eq : Js / Jt = Real.exp (∫ r in t..s, (y.state r).eps ν ρ) := by
    unfold Js Jt ChartTraj.factorJ
    rw [← Real.exp_sub]
    congr 1
    have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hceps.mono (uIcc_subset_Icc (left_mem_Icc.mpr hctx.s₀_lt_s₁.le) ht)).intervalIntegrable)
      ((hceps.mono (uIcc_subset_Icc ht hs)).intervalIntegrable)
    linarith only [hsub]
  refine ⟨div_pos (Real.exp_pos _) (Real.exp_pos _), ?_, ?_, ?_⟩
  · -- Global bound `Js / Jt ≤ exp (σ * as * |s - t|)`
    rw [hratio_eq]
    apply Real.exp_le_exp.mpr
    rcases le_or_gt t s with hts | hst
    · have hint_le : (∫ r in t..s, (y.state r).eps ν ρ) ≤ ∫ _ in t..s, min σ 1 :=
        intervalIntegral.integral_mono_on hts
          ((hceps.mono (uIcc_subset_Icc ht hs)).intervalIntegrable (μ := volume))
          intervalIntegrable_const
          fun r hr => (hε_bds r ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩).2.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      have h1 : (s - t) * min σ 1 ≤ σ * as * |s - t| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hts)]
        have hmin : min σ 1 ≤ σ * as := (min_le_left σ 1).trans (le_mul_of_one_le_right hσ.le (by linarith only [has50]))
        nlinarith only [hmin, hts]
      exact hint_le.trans h1
    · have hint_nn : 0 ≤ ∫ r in s..t, (y.state r).eps ν ρ :=
        intervalIntegral.integral_nonneg hst.le fun r hr =>
          (hε_bds r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩).1
      rw [intervalIntegral.integral_symm]
      have hnn : 0 ≤ σ * as * |s - t| := by positivity
      linarith only [hint_nn, hnn]
  · -- Nearby bound `|refA ν (y.β t) - as| ≤ 1 → Js / Jt ≤ 8`
    intro hnear
    rw [hratio_eq]
    rcases le_or_gt t s with hts | hst
    · -- `∫_t^s ε ≤ 2 ∫_t^s (β'/β) = 2 log(β s / β t) ≤ 2`
      have hlog_deriv : ∀ r ∈ Icc t s,
          HasDerivWithinAt (fun u => Real.log (y.β u)) ((y.state r).speedE ν ρ) (Icc t s) r := by
        intro r hr
        have hrI : r ∈ Icc s₀ S := ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩
        have hβ0 : 0 < y.β r := lt_trans zero_lt_one (hctx.β_gt_one r hrI)
        have h1 := ((hctx.deriv_β r hrI).mono (Icc_subset_Icc ht.1 hs.2)).log hβ0.ne'
        refine h1.congr_deriv ?_
        unfold ChartState.phiBeta; change (y.β r * (y.state r).speedE ν ρ) / y.β r = _
        field_simp [hβ0.ne']
      have hc_e : ContinuousOn (fun r => (y.state r).speedE ν ρ) (Icc t s) := by
        have hcβ := chartPathCtx_continuousOn_β hctx
        have hcK := chartPathCtx_continuousOn_K hctx
        have hce' : ContinuousOn (fun r => (y.state r).speedE ν ρ) (Icc s₀ S) := by
          unfold ChartState.speedE chartSpeed ChartState.A ChartState.B ChartState.a ChartState.mu
          have hca : ContinuousOn (fun r => refA ν (y.β r)) (Icc s₀ S) := fun r hr => by
            obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ :=
              hC (y.β r) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge r hr)))) ν hν
            exact da.continuousAt.comp_continuousWithinAt (hcβ r hr)
          have hcμ : ContinuousOn (fun r => refMu ν (y.β r)) (Icc s₀ S) := fun r hr => by
            obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _, _, _⟩ :=
              hC (y.β r) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge r hr)))) ν hν
            exact dμ.continuousAt.comp_continuousWithinAt (hcβ r hr)
          have hcA : ContinuousOn (fun r => Real.exp (2 * y.h r)) (Icc s₀ S) :=
            Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hctx.contDiff_h.continuousOn)
          have hcB : ContinuousOn (fun r => chartB ρ (y.β r) (y.K r)) (Icc s₀ S) := by
            unfold chartB
            exact (hcβ.div (continuousOn_const.mul hcK) fun r hr =>
              mul_ne_zero hρ0.ne' (hctx.K_pos r hr).ne').rpow_const fun r hr =>
              Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one r hr))
                (mul_pos hρ0 (hctx.K_pos r hr))).ne'
          have hcWdot : ContinuousOn (fun r => calWdot (y.β r)) (Icc s₀ S) := by
            unfold calWdot
            exact continuousOn_const.add (continuousOn_const.div
              (Real.continuousOn_log.comp hcβ fun r hr => (lt_trans zero_lt_one (hctx.β_gt_one r hr)).ne')
              fun r hr => (Real.log_pos (hctx.β_gt_one r hr)).ne')
          exact (hcA.mul ((continuousOn_const.mul hca).sub ((continuousOn_const.mul hcB).mul hcμ))).div
            ((continuousOn_const.mul hcB).sub hcWdot) fun r hr => (sub_pos.mpr (hctx.denom_pos r hr)).ne'
        exact hce'.mono (Icc_subset_Icc ht.1 hs.2)
      have hint_e : ∫ r in t..s, (y.state r).speedE ν ρ = Real.log (y.β s) - Real.log (y.β t) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts
          ((Real.continuousOn_log.comp (chartPathCtx_continuousOn_β hctx) fun r hr =>
            (lt_trans zero_lt_one (hctx.β_gt_one r hr)).ne').mono (Icc_subset_Icc ht.1 hs.2))
          (fun r hr => (hlog_deriv r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
          (hc_e.intervalIntegrable_of_Icc hts)
      have hint_le : (∫ r in t..s, (y.state r).eps ν ρ) ≤ 2 * (Real.log (y.β s) - Real.log (y.β t)) := by
        calc ∫ r in t..s, (y.state r).eps ν ρ
            ≤ ∫ r in t..s, 2 * (y.state r).speedE ν ρ :=
              intervalIntegral.integral_mono_on hts
                ((hceps.mono (uIcc_subset_Icc ht hs)).intervalIntegrable (μ := volume))
                ((hc_e.const_mul 2).intervalIntegrable_of_Icc hts)
                fun r hr => (hε_bds r ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩).2.2
          _ = 2 * (Real.log (y.β s) - Real.log (y.β t)) := by
              rw [intervalIntegral.integral_const_mul, hint_e]
      -- Since `9/5 ≤ β * refA' β`, `Real.log (y.β s) - Real.log (y.β t) ≤ |refA ν (y.β s) - refA ν (y.β t)| ≤ 1`
      have hlog_le : Real.log (y.β s) - Real.log (y.β t) ≤ 1 := by
        have hβ_ts : y.β t ≤ y.β s := by
          have hnn : 0 ≤ Real.log (y.β s) - Real.log (y.β t) := by
            rw [← hint_e]
            exact intervalIntegral.integral_nonneg hts fun r hr =>
              (hH1 r ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩).2.2.1
          exact (Real.log_le_log_iff (lt_trans zero_lt_one (hctx.β_gt_one t ht))
            (lt_trans zero_lt_one (hctx.β_gt_one s hs))).mp (by linarith only [hnn])
        rcases eq_or_lt_of_le hβ_ts with heq | hlt
        · rw [heq, sub_self]; exact zero_le_one
        · -- Mean value theorem on `f(x) = refA ν (exp x)` on `[log (β t), log (β s)]`
          have hlog_lt : Real.log (y.β t) < Real.log (y.β s) :=
            Real.log_lt_log (lt_trans zero_lt_one (hctx.β_gt_one t ht)) hlt
          have hhd : ∀ x ∈ Icc (Real.log (y.β t)) (Real.log (y.β s)),
              ∃ d, HasDerivAt (fun z => refA ν (Real.exp z)) d x ∧ 9 / 5 ≤ d := by
            intro x hx
            have hex_ge : βF ≤ Real.exp x := by
              have h1' : y.β t ≤ Real.exp x := by
                rw [← Real.exp_log (lt_trans zero_lt_one (hctx.β_gt_one t ht))]
                exact Real.exp_le_exp.mpr hx.1
              exact ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht)))).trans h1'
            obtain ⟨a', ha', ha'_lo, _⟩ := (hF (Real.exp x) hex_ge ν hν).2.2.2.2.2.2.2.2.2.1
            refine ⟨a' * Real.exp x, ha'.comp x (Real.hasDerivAt_exp x), by linarith only [ha'_lo]⟩
          obtain ⟨c, hc, hderiv_c⟩ := exists_hasDerivAt_eq_slope (fun z => refA ν (Real.exp z))
            (fun x => deriv (fun z => refA ν (Real.exp z)) x) hlog_lt
            (fun x hx => let ⟨_, hd, _⟩ := hhd x hx; hd.continuousAt.continuousWithinAt)
            (fun x hx => let ⟨d, hd, _⟩ := hhd x (Ioo_subset_Icc_self hx); hd.deriv ▸ hd)
          obtain ⟨d, hd, hd_lo⟩ := hhd c (Ioo_subset_Icc_self hc)
          rw [hd.deriv] at hderiv_c
          rw [Real.exp_log (lt_trans zero_lt_one (hctx.β_gt_one s hs)),
            Real.exp_log (lt_trans zero_lt_one (hctx.β_gt_one t ht))] at hderiv_c
          have h1' : (9 / 5 : ℝ) * (Real.log (y.β s) - Real.log (y.β t)) ≤ refA ν (y.β s) - refA ν (y.β t) := by
            have := (eq_div_iff (sub_pos.mpr hlog_lt).ne').mp hderiv_c
            nlinarith only [hd_lo, this, hlog_lt]
          have h2' : refA ν (y.β s) - refA ν (y.β t) ≤ 1 := by
            rw [abs_sub_comm] at hnear; exact (abs_le.mp hnear).2
          linarith only [h1', h2']
      calc Real.exp (∫ r in t..s, (y.state r).eps ν ρ)
          ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith only [hint_le, hlog_le])
        _ ≤ 8 := by
            have he3 : Real.exp 1 < 2.8 := by have := Real.exp_one_lt_d9; linarith only [this]
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [h2]; nlinarith [Real.exp_pos 1]
    · have hint_nn : 0 ≤ ∫ r in s..t, (y.state r).eps ν ρ :=
        intervalIntegral.integral_nonneg hst.le fun r hr =>
          (hε_bds r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩).1
      rw [intervalIntegral.integral_symm]
      exact (Real.exp_le_one_iff.mpr (by linarith only [hint_nn])).trans (by norm_num)
  · -- For `t ≤ s`: `exp (-(Ps * (s - t))) * (Js / Jt) ≤ exp (-(Ps / 2) * (s - t))`
    intro hts
    rw [hratio_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hint_le : (∫ r in t..s, (y.state r).eps ν ρ) ≤ s - t := by
      have h1 : (∫ r in t..s, (y.state r).eps ν ρ) ≤ ∫ _ in t..s, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hts
          ((hceps.mono (uIcc_subset_Icc ht hs)).intervalIntegrable)
          intervalIntegrable_const
          fun r hr => (hε_bds r ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩).2.1.trans (min_le_right σ 1)
      simpa using h1
    nlinarith only [hint_le, hPs8, hts]

/-! ### 4. Joint measurability, `(T1)+(T2)` strip-supremum upgrade, and Row A2b `annDiff` bounds -/

/-- **Joint measurability of spatial derivatives** via limits of measurable difference quotients:
if `g : ℝ → ℝ → ℝ` is jointly measurable and differentiable in `x` on `Icc s₀ S × Ioi 0`, then
`(t, x) ↦ (if t ∈ Icc s₀ S ∧ 0 < x then deriv (g t) x else 0)` is jointly measurable on `ℝ × ℝ`. -/
lemma measurable_deriv_of_joint {s₀ S : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hdiff : ∀ t ∈ Icc s₀ S, ∀ x > 0, DifferentiableAt ℝ (g t) x) :
    Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then deriv (g t) x else 0) := by
  let Sset : Set (ℝ × ℝ) := Icc s₀ S ×ˢ Ioi 0
  have hSset : MeasurableSet Sset := measurableSet_Icc.prod measurableSet_Ioi
  let dq : ℕ → ℝ × ℝ → ℝ := fun n p =>
    Sset.indicator (fun q : ℝ × ℝ => ((n : ℝ) + 1) * (g q.1 (q.2 + 1 / ((n : ℝ) + 1)) - g q.1 q.2)) p
  have hdq_m : ∀ n : ℕ, Measurable (dq n) := fun n => by
    refine Measurable.indicator ?_ hSset
    have hshift : Measurable (fun q : ℝ × ℝ => (q.1, q.2 + 1 / ((n : ℝ) + 1))) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact measurable_const.mul ((hg.comp hshift).sub hg)
  have htend : ∀ p : ℝ × ℝ, Tendsto (fun n => dq n p) atTop
      (𝓝 ((Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then deriv (g t) x else 0) p)) := by
    intro ⟨t, x⟩
    by_cases hp : (t, x) ∈ Sset
    · have htx : t ∈ Icc s₀ S ∧ 0 < x := hp
      simp only [Function.uncurry_apply_pair, htx, and_self, ↓reduceIte, dq,
        Set.indicator_of_mem hp]
      have hhd : HasDerivAt (g t) (deriv (g t) x) x := (hdiff t htx.1 x htx.2).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hhd
      have hseq : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] x) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ne_of_gt (by linarith only [this])⟩
        have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      have hcomp := hhd.comp hseq
      refine hcomp.congr fun n => ?_
      simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    · have hntx : ¬ (t ∈ Icc s₀ S ∧ 0 < x) := hp
      simp only [Function.uncurry_apply_pair, hntx, ↓reduceIte, dq, Set.indicator_of_notMem hp]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hdq_m (tendsto_pi_nhds.mpr htend)

/-- **Unconditional `(T1) + (T2)` strip-supremum upgrade**: for ANY target strip half-width `K > 0`,
once `P` is large enough so `stripSet P K ⊆ Icc (1/2) 2`, FTC on `[x_*, x]` upgrades
`y0FnNorm a P C.M E Wu Wv ≤ CZ * Δ` and `|DWu| + |DWv| ≤ CD * P * Δ * (1+x)^4` to
`stripSupFn P K Wu Wv + xNorm a (√E * Wu) ≤ (1 + 324 * K) * (1 + a) * (CZ + CD) * Δ`. -/
lemma stripSup_upgrade_of_T1_T2 {a P M K CZ CD Δ : ℝ} {E Wu Wv : ℝ → ℝ}
    (ha1 : 1 ≤ a) (hP1 : 1 < P) (hM : 0 < M) (hK : 0 < K)
    (hCZ : 0 ≤ CZ) (hCD : 0 ≤ CD) (hΔ : 0 ≤ Δ)
    (hlogP : Real.log P ≤ 2 * a)
    (hPM : 4 * (1 + |innerC0| + max M K * Real.log P) < P)
    (hW_c1 : ContDiffOn ℝ 1 Wu (Ioi 0) ∧ ContDiffOn ℝ 1 Wv (Ioi 0))
    (hT1 : ∀ x ≥ 0, |dilOp Wu x| + |dilOp Wv x| ≤ CD * P * Δ * (1 + x) ^ 4)
    (hT2 : y0FnNorm a P M E Wu Wv ≤ CZ * Δ) :
    stripSupFn P K Wu Wv + xNorm a (fun x => √(E x) * Wu x) ≤
      (2 + 324 * K) * (1 + a) * (CZ + CD) * Δ := by
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := lt_trans zero_lt_one hP1
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  have hPM_M : 4 * (1 + |innerC0| + M * Real.log P) < P := by
    have : M * Real.log P ≤ max M K * Real.log P := mul_le_mul_of_nonneg_right (le_max_left M K) hlogP_pos.le
    linarith only [hPM, this]
  have hPM_K : 4 * (1 + |innerC0| + K * Real.log P) < P := by
    have : K * Real.log P ≤ max M K * Real.log P := mul_le_mul_of_nonneg_right (le_max_right M K) hlogP_pos.le
    linarith only [hPM, this]
  obtain ⟨hM_ne, hM_sub⟩ := stripSet_nonempty_and_sub_Icc_two hM hPM_M hP1
  obtain ⟨hK_ne, hK_sub⟩ := stripSet_nonempty_and_sub_Icc_two hK hPM_K hP1
  set xstar : ℝ := 1 - innerC0 / P
  have hxstar_M : xstar ∈ stripSet P M := by
    have hMlog : 0 ≤ M * Real.log P := mul_nonneg hM.le hlogP_pos.le
    refine ⟨?_, ?_⟩
    · have : |innerC0| < P / 4 := by linarith only [hPM_M, hMlog]
      have h1 : innerC0 / P ≤ 1 / 4 := by
        rw [div_le_iff₀ hP0]; linarith only [(abs_le.mp this.le).2]
      linarith only [h1]
    · have : etaCoord P xstar = 0 := by unfold etaCoord xstar; field_simp [hP0.ne']; ring
      rw [this, abs_zero]; exact mul_nonneg hM.le hlogP_pos.le
  have hxstar_half : 1 / 2 ≤ xstar ∧ xstar ≤ 2 := by
    have hMlog : 0 ≤ M * Real.log P := mul_nonneg hM.le hlogP_pos.le
    have h1 : |innerC0| < P / 4 := by linarith only [hPM_M, hMlog]
    have h2 : |innerC0 / P| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; linarith only [h1]
    exact ⟨by linarith only [(abs_le.mp h2).2], by linarith only [(abs_le.mp h2).1]⟩
  have hK_half : ∀ x ∈ stripSet P K, 1 / 2 ≤ x ∧ x ≤ 2 := fun x hx => by
    have h1 : |etaCoord P x| ≤ K * Real.log P := hx.2
    have h2 : P * |x - 1| ≤ K * Real.log P + |innerC0| := by
      unfold etaCoord at h1
      have htri : |P * (x - 1)| ≤ |innerC0 + P * (x - 1)| + |innerC0| := by
        have := abs_sub (innerC0 + P * (x - 1)) innerC0
        simpa [add_sub_cancel_left] using this
      rw [abs_mul, abs_of_pos hP0] at htri; linarith only [htri, h1]
    have h3 : |x - 1| ≤ 1 / 2 := by
      rw [le_div_iff₀' two_pos]
      have : K * Real.log P + |innerC0| < P / 4 := by linarith only [hPM_K]
      nlinarith only [h2, this, hP0]
    exact ⟨by linarith only [(abs_le.mp h3).1], by linarith only [(abs_le.mp h3).2]⟩
  -- Extract `|Wu xstar|, |Wv xstar| ≤ CZ * Δ` from `hT2`
  have hbdd_M : BddAbove ((fun x => max |Wu x| |Wv x|) '' stripSet P M) := by
    have hsub_pos : Icc (1 / 2 : ℝ) 2 ⊆ Ioi (0 : ℝ) :=
      fun _ hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1
    have hc1 : ContinuousOn (fun x => max |Wu x| |Wv x|) (Icc (1 / 2 : ℝ) 2) :=
      continuous_max.comp_continuousOn
        (((hW_c1.1.continuousOn.mono hsub_pos).abs).prodMk ((hW_c1.2.continuousOn.mono hsub_pos).abs))
    have hsub : stripSet P M ⊆ Icc (1 / 2 : ℝ) 2 := fun x hx => by
      have h1 : |etaCoord P x| ≤ M * Real.log P := hx.2
      have htri : P * |x - 1| ≤ M * Real.log P + |innerC0| := by
        unfold etaCoord at h1
        have := abs_sub (innerC0 + P * (x - 1)) innerC0
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hP0] at this; linarith only [this, h1]
      have h3 : |x - 1| ≤ 1 / 2 := by
        have : M * Real.log P + |innerC0| < P / 4 := by linarith only [hPM_M]
        nlinarith only [htri, this, hP0]
      exact ⟨by linarith only [(abs_le.mp h3).1], by linarith only [(abs_le.mp h3).2]⟩
    exact (isCompact_Icc.image_of_continuousOn hc1).bddAbove.mono (Set.image_mono hsub)
  have hT2_s : stripSupFn P M Wu Wv ≤ CZ * Δ := by
    unfold y0FnNorm at hT2
    linarith only [hT2, mul_nonneg (Real.rpow_nonneg ha0.le (-(1 / 4 : ℝ)))
      (xNorm_nonneg a (fun x => √(E x) * Wu x))]
  have hT2_x : xNorm a (fun x => √(E x) * Wu x) ≤ (1 + a) * CZ * Δ := by
    unfold y0FnNorm at hT2
    have h1 : a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * Wu x) ≤ CZ * Δ :=
      by linarith only [hT2, stripSupFn_nonneg P M Wu Wv]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha0.le (1 / 4 : ℝ))
    have hcancel : a ^ (1 / 4 : ℝ) * (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * Wu x)) =
        xNorm a (fun x => √(E x) * Wu x) := by
      rw [← mul_assoc, ← Real.rpow_add ha0]; simp
    have ha14 : a ^ (1 / 4 : ℝ) ≤ 1 + a :=
      (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]; linarith)
    calc xNorm a (fun x => √(E x) * Wu x)
        ≤ a ^ (1 / 4 : ℝ) * (CZ * Δ) := hcancel ▸ hmul
      _ ≤ (1 + a) * (CZ * Δ) := mul_le_mul_of_nonneg_right ha14 (mul_nonneg hCZ hΔ)
      _ = (1 + a) * CZ * Δ := by ring
  have hstar_bd : max |Wu xstar| |Wv xstar| ≤ CZ * Δ :=
    (le_csSup hbdd_M ⟨xstar, hxstar_M, rfl⟩).trans hT2_s
  -- FTC bound `|g x - g xstar| ≤ 324 * K * a * CD * Δ` for `g = Wu` and `g = Wv`
  have hftc_bd : ∀ (g : ℝ → ℝ), ContDiffOn ℝ 1 g (Ioi 0) →
      (∀ u ≥ 0, |dilOp g u| ≤ CD * P * Δ * (1 + u) ^ 4) →
      ∀ x ∈ stripSet P K, |g x - g xstar| ≤ 324 * K * a * CD * Δ := by
    intro g hg_c1 hg_bd x hx
    have hx_h := hK_half x hx
    have hlen : |x - xstar| ≤ K * Real.log P / P := by
      have h1 : P * (x - xstar) = etaCoord P x := by unfold etaCoord xstar; field_simp [hP0.ne']; ring
      calc |x - xstar| = |P * (x - xstar)| / P := by
              rw [abs_mul, abs_of_pos hP0, mul_div_cancel_left₀ _ hP0.ne']
        _ = |etaCoord P x| / P := by rw [h1]
        _ ≤ K * Real.log P / P := div_le_div_of_nonneg_right hx.2 hP0.le
    have hderiv_bd : ∀ u ∈ uIcc xstar x, |deriv g u| ≤ 162 * CD * P * Δ := fun u hu => by
      have hu_cc : u ∈ Icc (1 / 2 : ℝ) 2 :=
        uIcc_subset_Icc hxstar_half hx_h hu
      have hu_pos : 0 < u := by linarith only [hu_cc.1]
      have hd := hg_bd u hu_pos.le
      unfold dilOp at hd
      rw [abs_neg, abs_mul, abs_of_pos hu_pos] at hd
      have h1u : (1 + u) ^ 4 ≤ 81 := by
        have : 1 + u ≤ 3 := by linarith only [hu_cc.2]
        exact (pow_le_pow_left₀ (by linarith only [hu_cc.1]) this 4).trans (by norm_num)
      have hprod : CD * P * Δ * (1 + u) ^ 4 ≤ 81 * CD * P * Δ := by
        have := mul_le_mul_of_nonneg_left h1u (by positivity : 0 ≤ CD * P * Δ)
        linarith only [this]
      nlinarith only [hd, hprod, hu_cc.1, abs_nonneg (deriv g u)]
    have hsub_uIcc : uIcc xstar x ⊆ Ioi (0 : ℝ) := fun u hu =>
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (uIcc_subset_Icc hxstar_half hx_h hu).1
    have hcont_d : ContinuousOn (deriv g) (uIcc xstar x) :=
      (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hg_c1).2.congr
        (fun u hu => (derivWithin_of_isOpen isOpen_Ioi hu).symm)).mono hsub_uIcc
    have hftc : g x - g xstar = ∫ u in xstar..x, deriv g u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => ((hg_c1.differentiableOn one_ne_zero u (hsub_uIcc hu)).differentiableAt
          (isOpen_Ioi.mem_nhds (hsub_uIcc hu))).hasDerivAt)
        hcont_d.intervalIntegrable).symm
    rw [hftc]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 162 * CD * P * Δ)
      fun u hu => by
        rw [Real.norm_eq_abs]; exact hderiv_bd u (uIoc_subset_uIcc hu)
    rw [Real.norm_eq_abs] at h1
    calc |∫ u in xstar..x, deriv g u|
        ≤ 162 * CD * P * Δ * |x - xstar| := h1
      _ ≤ 162 * CD * P * Δ * (K * Real.log P / P) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 162 * K * Real.log P * CD * Δ := by field_simp [hP0.ne']
      _ ≤ 162 * K * (2 * a) * CD * Δ := by
          have := mul_le_mul_of_nonneg_left hlogP (by positivity : 0 ≤ 162 * K)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hCD) hΔ
      _ = 324 * K * a * CD * Δ := by ring
  have hstrip_K : stripSupFn P K Wu Wv ≤ CZ * Δ + 324 * K * a * CD * Δ := by
    unfold stripSupFn
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [max_le_iff]
    constructor
    · have h1 := hftc_bd Wu hW_c1.1 (fun u hu => by linarith only [hT1 u hu, abs_nonneg (dilOp Wv u)]) x hx
      have htri : |Wu x| ≤ |Wu xstar| + |Wu x - Wu xstar| := by
        have := abs_add_le (Wu xstar) (Wu x - Wu xstar); simpa using this
      linarith only [htri, h1, le_max_left |Wu xstar| |Wv xstar|, hstar_bd]
    · have h1 := hftc_bd Wv hW_c1.2 (fun u hu => by linarith only [hT1 u hu, abs_nonneg (dilOp Wu u)]) x hx
      have htri : |Wv x| ≤ |Wv xstar| + |Wv x - Wv xstar| := by
        have := abs_add_le (Wv xstar) (Wv x - Wv xstar); simpa using this
      linarith only [htri, h1, le_max_right |Wu xstar| |Wv xstar|, hstar_bd]
  have hcomb : CZ * Δ + 324 * K * a * CD * Δ + (1 + a) * CZ * Δ ≤
      (2 + 324 * K) * (1 + a) * (CZ + CD) * Δ := by
    have h1 : (2 + a) * CZ + 324 * K * a * CD ≤ (2 + 324 * K) * (1 + a) * (CZ + CD) := by
      have hZ : 2 + a ≤ (2 + 324 * K) * (1 + a) := by
        nlinarith only [ha1, hK]
      have hD : 324 * K * a ≤ (2 + 324 * K) * (1 + a) := by
        nlinarith only [ha1, hK]
      nlinarith only [hZ, hD, hCZ, hCD]
    have := mul_le_mul_of_nonneg_right h1 hΔ
    linarith only [this]
  linarith only [hstrip_K, hT2_x, hcomb]

/-- Pointwise annulus-difference nonlinearity `(annDiffU, annDiffV)` splitting
`nonlinExpOnly(V) + χ lawRemLh(V) = nonlinExp(Z) + annDiff` (Row A2b). -/
noncomputable def annDiffU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) : ℝ :=
  let Zu := y.rawZu ν ρ F
  let Zv := y.rawZv ν ρ T
  let Vu := y.cutVu ν ρ χ F
  let Vv := y.cutVv ν ρ χ T
  let chi := χ (y.lam ρ * x)
  (nonlinExpOnlyU ν y.β Vu Vv x - chi * nonlinExpOnlyU ν y.β Zu Zv x) +
    chi * (lawRemLhU ν ρ y Vu Vv x - lawRemLhU ν ρ y Zu Zv x)

noncomputable def annDiffV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) : ℝ :=
  let Zu := y.rawZu ν ρ F
  let Zv := y.rawZv ν ρ T
  let Vu := y.cutVu ν ρ χ F
  let Vv := y.cutVv ν ρ χ T
  let chi := χ (y.lam ρ * x)
  (nonlinExpOnlyV ν y.β Vu Vv x - chi * nonlinExpOnlyV ν y.β Zu Zv x) +
    chi * (lawRemLhV ν ρ y Vu Vv x - lawRemLhV ν ρ y Zu Zv x)

lemma nonlinExpOnly_add_lawRemLh_eq_nonlinExp_add_annDiff (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ)
    (F T : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) :
    nonlinExpOnlyU ν y.β (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) x +
        χ (y.lam ρ * x) * lawRemLhU ν ρ y (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) x =
      nonlinExpU ν ρ χ F T y x + annDiffU ν ρ χ F T y x ∧
    nonlinExpOnlyV ν y.β (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) x +
        χ (y.lam ρ * x) * lawRemLhV ν ρ y (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) x =
      nonlinExpV ν ρ χ F T y x + annDiffV ν ρ χ F T y x := by
  constructor
  · rw [← chi_mul_nonlin_eq_nonlinExpU]; unfold annDiffU; ring
  · rw [← chi_mul_nonlin_eq_nonlinExpV]; unfold annDiffV; ring

set_option maxHeartbeats 1200000 in
/-- **Unconditional prepared norm & pointwise envelope bound for Row A2b (`annDiffU/V`)**:
supported strictly in `[Xi, 2 Xi]` with `Xi ≥ exp (B / 4)`, so for large `β`,
`prepFnNorm a P C.H C.Jsp C.Kin annDiffU annDiffV ≤ P ^ (-H')` and
`|annDiffU x| + |annDiffV x| ≤ P ^ (-H')` for all `x ≥ 0`. -/
lemma annDiff_prep_and_env {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) {Cstar S0 Ccap H' : ℝ}
    (hCstar : 0 < Cstar) (_hS0 : 4 ≤ S0) (_hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ β₀ : ℝ, 4 < β₀ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        β₀ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ∀ s ∈ Icc s₀ S,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          prepFnNorm a P C.H C.Jsp C.Kin (annDiffU ν ρ χ F T ys) (annDiffV ν ρ χ F T ys) ≤
            P ^ (-H') ∧
          (∀ x ≥ 0, |annDiffU ν ρ χ F T ys x| + |annDiffV ν ρ χ F T ys x| ≤ P ^ (-H')) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := sub_pos.mpr hp1
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hR0 : 0 < C.R := C.hR_pos
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βFu, _, hFu⟩ := Dyn.V.profF_global_upper
  obtain ⟨βD, _, hD⟩ := Dyn.V.refDepth_bounds
  obtain ⟨βT, hT_shape⟩ := thermal_shapes canonColdFamily
  obtain ⟨βB, _, hB_big⟩ := Dyn.V.chartB_large_bounds hρ C.hKminus_pos C.hKmp 200
    (16 * |Real.log (2 * C.R)| + 400)
  obtain ⟨βμ, _, hμ_as⟩ := refMu_asymp_canon hν1 hν2
  set cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB_pos : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  -- Smallness thresholds
  obtain ⟨β1, _, h1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le ((Nδ.add (Ng.add Nn)).mul M₀) hpm1
    (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨β2, _, h2⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le
    ((PosPoly.const (Cstar + 100) (by positivity)).mul ((posOneAdd.pow 2).mul (Nn.add (PosPoly.const 2 two_pos))))
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 16 by norm_num)
  -- Exponential crushing: `10^5 * exp 26 * (Cstar + 1) * (ρ + 3) * a * P^(H + H' + 6) * B * exp(-cB * β^p / (16 * ρ)) ≤ 1`
  set m_cr : ℕ := ⌈2 * (C.H + H' + 10)⌉₊
  have hcrush_lim : Tendsto (fun β =>
      10 ^ 5 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * refA ν β * (refP ν β) ^ (C.H + H' + 6) *
        ((β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ) *
        Real.exp (-(cB * β ^ pExp ρ / (16 * (ρ : ℝ))))) atTop (𝓝 0) := by
    set c0 : ℝ := cB / (16 * (ρ : ℝ))
    have hc0 : 0 < c0 := by positivity
    have hpow_lim : Tendsto (fun β : ℝ => β ^ (m_cr + 4) * Real.exp (-(c0 * β))) atTop (𝓝 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m_cr + 4)
      have hsc := (h0.comp (tendsto_id.const_mul_atTop hc0)).const_mul (c0 ^ (m_cr + 4))⁻¹
      simp only [mul_zero] at hsc
      refine hsc.congr fun β => ?_
      simp only [Function.comp_apply, id_eq, mul_pow]
      field_simp [(pow_pos hc0 (m_cr + 4)).ne']
    set Cpref : ℝ := 3 * 10 ^ 5 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * (6 : ℝ) ^ (C.H + H' + 6) *
      (((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ))
    have hCpref_pos : 0 < Cpref := by have := C.hKminus_pos; positivity
    refine squeeze_zero' ?_ ?_ hpow_lim
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β ((le_max_left _ _).trans hβ) ν hν
      have ha0 : 0 < refA ν β := by linarith only [hFb.1]
      have hP0 : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
      have hβ0 : 0 < β := by linarith only [(le_max_right _ _).trans hβ]
      have := C.hKminus_pos; positivity
    · filter_upwards [eventually_ge_atTop (max (max βF 16) (Cpref + 16))] with β hβ
      have hFb := hF β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ)) ν hν
      have hβ16 : 16 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
      have hβ_C : Cpref ≤ β := by linarith only [(le_max_right _ _).trans hβ]
      have hβ1 : 1 ≤ β := by linarith only [hβ16]
      have hβ0 : 0 < β := by linarith only [hβ16]
      have ha_le : refA ν β ≤ 3 * β := by
        have hlog : Real.log β ≤ β := (Real.log_le_sub_one_of_pos hβ0).trans (by linarith)
        linarith only [hFb.2.1, hlog]
      have hP_le : refP ν β ≤ 6 * β ^ 2 := by
        have := hFb.2.2.2.2.2.1; nlinarith only [this, ha_le, hβ16]
      have hP_pow : (refP ν β) ^ (C.H + H' + 6) ≤ (6 : ℝ) ^ (C.H + H' + 6) * β ^ (2 * (C.H + H' + 6)) := by
        have h1' : (refP ν β) ^ (C.H + H' + 6) ≤ (6 * β ^ 2) ^ (C.H + H' + 6) :=
          Real.rpow_le_rpow (by linarith only [hFb.2.2.2.1]) hP_le (by linarith only [C.hH, hH'])
        rw [Real.mul_rpow (by norm_num) (sq_nonneg β), ← Real.rpow_natCast β 2,
          ← Real.rpow_mul hβ0.le] at h1'
        simpa only [Nat.cast_ofNat] using h1'
      have hB_pow : (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ ≤
          ((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ) * β ^ (2 : ℝ) := by
        have hKm0 : 0 < (ρ : ℝ) * (C.Kminus / 2) := mul_pos hρ0 (half_pos C.hKminus_pos)
        rw [Real.div_rpow hβ0.le hKm0.le, div_eq_mul_inv, ← Real.rpow_neg hKm0.le, mul_comm]
        have hp_le2 : pExp ρ ≤ 2 := by
          unfold pExp; have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
          rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 hp_le2) (Real.rpow_nonneg hKm0.le _)
      have hexp_le : Real.exp (-(cB * β ^ pExp ρ / (16 * (ρ : ℝ)))) ≤ Real.exp (-(c0 * β)) := by
        apply Real.exp_le_exp.mpr
        have hbp : β ≤ β ^ pExp ρ := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hβ1 hp1.le
        have hmul := mul_le_mul_of_nonneg_left hbp hc0.le
        have heq : cB * β ^ pExp ρ / (16 * (ρ : ℝ)) = c0 * β ^ pExp ρ := by dsimp only [c0]; ring
        linarith only [hmul, heq]
      have hβ_exp : β * β * β ^ (2 * (C.H + H' + 6)) * β ^ (2 : ℝ) ≤ β ^ (m_cr + 4) := by
        have hm_ge : 2 * (C.H + H' + 10) ≤ (m_cr : ℝ) := Nat.le_ceil _
        have hrew : β * β * β ^ (2 * (C.H + H' + 6)) * β ^ (2 : ℝ) =
            β ^ (2 * (C.H + H' + 6) + 4) := by
          rw [show β * β = β ^ (2 : ℝ) by norm_num; ring]
          rw [← Real.rpow_add hβ0, ← Real.rpow_add hβ0]; congr 1; ring
        rw [hrew, ← Real.rpow_natCast β (m_cr + 4)]
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by push_cast; linarith only [hm_ge])
      have hprod_le : 10 ^ 5 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * refA ν β * (refP ν β) ^ (C.H + H' + 6) *
          (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ ≤ β ^ (m_cr + 4) := by
        have h1' : 10 ^ 5 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * refA ν β * (refP ν β) ^ (C.H + H' + 6) *
            (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ ≤
            Cpref * β * β ^ (2 * (C.H + H' + 6)) * β ^ (2 : ℝ) := by
          have ha0 : 0 < refA ν β := by linarith only [hFb.1]
          have hP0 : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
          have hKm0 : 0 < (ρ : ℝ) * (C.Kminus / 2) := mul_pos hρ0 (half_pos C.hKminus_pos)
          have hA : refA ν β * (refP ν β) ^ (C.H + H' + 6) ≤
              (3 * β) * ((6 : ℝ) ^ (C.H + H' + 6) * β ^ (2 * (C.H + H' + 6))) :=
            mul_le_mul ha_le hP_pow (Real.rpow_nonneg hP0.le _) (by positivity)
          have hB' : refA ν β * (refP ν β) ^ (C.H + H' + 6) * (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ ≤
              ((3 * β) * ((6 : ℝ) ^ (C.H + H' + 6) * β ^ (2 * (C.H + H' + 6)))) *
                (((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ) * β ^ (2 : ℝ)) :=
            mul_le_mul hA hB_pow (Real.rpow_nonneg (div_nonneg hβ0.le hKm0.le) _) (by positivity)
          have hC' := mul_le_mul_of_nonneg_left hB' (by positivity : 0 ≤ 10 ^ 5 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3))
          calc 10 ^ 5 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * refA ν β * (refP ν β) ^ (C.H + H' + 6) *
                (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ
              = 10 ^ 5 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) *
                (refA ν β * (refP ν β) ^ (C.H + H' + 6) * (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ) := by ring
            _ ≤ _ := hC'
            _ = Cpref * β * β ^ (2 * (C.H + H' + 6)) * β ^ (2 : ℝ) := by dsimp only [Cpref]; ring
        refine h1'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hβ_C hβ0.le) (Real.rpow_nonneg hβ0.le _)) (Real.rpow_nonneg hβ0.le _)).trans hβ_exp)
      exact mul_le_mul hprod_le hexp_le (Real.exp_pos _).le (pow_nonneg hβ0.le _)
  obtain ⟨βcr, hβcr⟩ := eventually_atTop.mp (hcrush_lim.eventually (gt_mem_nhds one_pos))
  -- Also ensure `μ / a ≤ 1 / (8 * ρ)` and `calW β ≤ B / 8` and `2 * C.Kh * log P / P ≤ 1 / 2`
  have hμa_lim : Tendsto (fun β => refMu ν β / refA ν β) atTop (𝓝 0) := by
    have h0 := posPoly_refA_mul_exp_neg_tendsto_zero (PosPoly.const 4 (by norm_num) |>.mul posOneAdd)
      hν (show (0 : ℝ) < 1 / (2 * ν) by positivity)
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β ((le_max_left _ _).trans hβ) ν hν
      exact div_nonneg hFb.2.2.2.2.2.2.2.1.le (by linarith only [hFb.1])
    · filter_upwards [eventually_ge_atTop (max βF βμ)] with β hβ
      have hFb := hF β ((le_max_left _ _).trans hβ) ν hν
      have hμb := hμ_as β ((le_max_right _ _).trans hβ)
      have ha50 : 50000 ≤ refA ν β := hFb.1
      have hrad : √(2 * refA ν β / (Real.pi * ν)) ≤ 2 * refA ν β := by
        have hpiν_ge : 3 / 2 ≤ Real.pi * ν := by nlinarith only [Real.pi_gt_three, hν1]
        have h1' : 2 * refA ν β / (Real.pi * ν) ≤ (2 * refA ν β) ^ 2 := by
          rw [div_le_iff₀ (by linarith only [hpiν_ge])]
          nlinarith only [ha50, hpiν_ge]
        exact (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (by linarith only [ha50]))
      have hμ_le : refMu ν β ≤ 4 * refA ν β ^ 2 * Real.exp (-(refA ν β / (2 * ν))) := by
        have hm := mul_le_mul_of_nonneg_left hrad
          (mul_nonneg (show (0 : ℝ) ≤ 2 * refA ν β by linarith only [ha50])
            (Real.exp_pos (-(refA ν β / (2 * ν)))).le)
        exact hμb.2.trans (by linarith only [hm])
      rw [PosPoly.eval_mul, PosPoly.eval_const, eval_posOneAdd]
      rw [div_le_iff₀ (by linarith only [ha50])]
      have h1' : 4 * refA ν β ^ 2 ≤ 4 * (1 + refA ν β) * refA ν β := by nlinarith only [ha50]
      have heq : -(1 / (2 * ν) * refA ν β) = -(refA ν β / (2 * ν)) := by ring
      rw [heq]
      have hm := mul_le_mul_of_nonneg_right h1' (Real.exp_pos (-(refA ν β / (2 * ν)))).le
      linarith only [hμ_le, hm]
  obtain ⟨βμa, hβμa⟩ := eventually_atTop.mp (hμa_lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * (ρ : ℝ)) by positivity)))
  have hcut_lim : Tendsto (fun β => (|innerC0| + C.Kh * (3 * refA ν β)) / refP ν β) atTop (𝓝 0) := by
    have hKh0 : 0 < C.Kh := by linarith only [C.hKc, C.hKf, C.hKh]
    have h0 := posPoly_refA_mul_exp_neg_tendsto_zero
      (PosPoly.linear (|innerC0| + 1) (3 * C.Kh) (by positivity) (by positivity)) hν (show (0 : ℝ) < 1 / 2 by norm_num)
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β ((le_max_left _ _).trans hβ) ν hν
      have ha0 : 0 < refA ν β := by linarith only [hFb.1]
      have hP0 : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
      positivity
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β ((le_max_left _ _).trans hβ) ν hν
      have ha0 : 0 < refA ν β := by linarith only [hFb.1]
      have hP_ge : Real.exp (refA ν β / 2) ≤ refP ν β := hFb.2.2.2.2.2.2.1
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hP_ge), PosPoly.eval_linear]
      have h1' : |innerC0| + C.Kh * (3 * refA ν β) ≤ (|innerC0| + 1) + 3 * C.Kh * refA ν β := by linarith
      have hexp : Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc |innerC0| + C.Kh * (3 * refA ν β)
          ≤ ((|innerC0| + 1) + 3 * C.Kh * refA ν β) * 1 := by linarith only [h1']
        _ = ((|innerC0| + 1) + 3 * C.Kh * refA ν β) * (Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2)) := by rw [hexp]
        _ = (((|innerC0| + 1) + 3 * C.Kh * refA ν β) * Real.exp (-(1 / 2 * refA ν β))) * Real.exp (refA ν β / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP_ge (by positivity)
  obtain ⟨βcut, hβcut⟩ := eventually_atTop.mp (hcut_lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  set β₀ : ℝ := max (max (max βF βFu) (max βD βT))
    (max (max (max βB β1) (max β2 βcr)) (max (max βμa βcut) 16))
  refine ⟨β₀, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 16)
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun F₀ T₀ F T τmax y s₀ S hctx hβ₀ hH1 hH2 s hs => ?_⟩
  have hβ_ge : β₀ ≤ y.β s := hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs)
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set B := ys.B ρ
  set Δ := deltaScale M₀ ρ a β
  set δ := Nδ.eval a * Δ
  set Xi := ys.Xi ρ C.R
  set bh := cutPoint C.Kh P
  have hFs := hF β ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ_ge))) ν hν
  have hFus := hFu ν hν β ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ_ge)))
  have hDs := hD ν hν β ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ_ge)))
  have hTs := hT_shape β ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ_ge))) ν hν
  have hK_cc : y.K s ∈ Icc (C.Kminus / 2) C.Kplus := ⟨(hH1 s hs).1, (hH1 s hs).2.1⟩
  have hBs := hB_big ν hν β ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge))))
    (y.K s) hK_cc
  have h1s := h1 ν hν β ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge))))
  have hcrs := hβcr β ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge))))
  have hμas := hβμa β ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge))))
  have hcuts := hβcut β ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge))))
  have hβ16 : 16 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge))
  have hβ0 : 0 < β := by linarith only [hβ16]
  have ha50 : 50000 ≤ a := hFs.1
  have ha0 : 0 < a := by linarith only [ha50]
  have hP8 : 10 ^ 8 ≤ P := hFs.2.2.2.1
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hys_β : ys.β = β := rfl
  have hys_K : ys.K = y.K s := rfl
  have hys_h : ys.h = y.h s := rfl
  have hB_def : B = chartB ρ β (y.K s) := rfl
  have hBR_le : 16 * |Real.log (2 * C.R)| + 400 ≤ B := by
    have h1' : 200 * β + (16 * |Real.log (2 * C.R)| + 400) ≤ B := hB_def ▸ hBs.1
    linarith only [h1', hβ16]
  have hB200 : 400 ≤ B := by linarith only [hBR_le, abs_nonneg (Real.log (2 * C.R))]
  have hB0 : 0 < B := by linarith only [hB200]
  have hB_lo : cB * β ^ pExp ρ ≤ B := by
    have h1' : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ B :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hβ0.le
        (mul_pos hρ0 (hctx.K_pos s hs)) (mul_le_mul_of_nonneg_left hK_cc.2 hρ0.le)) (by linarith only [hp1])
    refine le_trans ?_ h1'
    rw [Real.div_rpow hβ0.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_comm]
  have hB_hi : B ≤ (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ :=
    Real.rpow_le_rpow (div_nonneg hβ0.le (mul_nonneg hρ0.le (hctx.K_pos s hs).le))
      (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 (half_pos C.hKminus_pos))
        (mul_le_mul_of_nonneg_left hK_cc.1 hρ0.le)) (by linarith only [hp1])
  have hδ_le : δ ≤ 1 / 32 ∧ |y.h s| ≤ 1 / 32 := by
    have h1' : (Nδ.eval a + Ng.eval a + Nn.eval a) * Δ ≤ 1 / 32 := by
      rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_add] at h1s
      have hneg : -(pExp ρ - 1) = 1 - pExp ρ := by ring
      rw [hneg] at h1s; unfold Δ deltaScale; linarith only [h1s]
    have hΔ0 : 0 ≤ Δ := mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)
    have hN1 : δ ≤ (Nδ.eval a + Ng.eval a + Nn.eval a) * Δ := by
      have : 0 ≤ (Ng.eval a + Nn.eval a) * Δ :=
        mul_nonneg (add_nonneg (Ng.eval_nonneg ha0.le) (Nn.eval_nonneg ha0.le)) hΔ0
      dsimp only [δ]; linarith only [this]
    have hH1_h : |y.h s| ≤ Ng.eval a * Δ := by
      have := (hH1 s hs).2.2.2.2; change |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ S) s| ≤ Ng.eval a * Δ at this
      linarith only [this, abs_nonneg ys.b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
    have hN2 : Ng.eval a * Δ ≤ (Nδ.eval a + Ng.eval a + Nn.eval a) * Δ := by
      have : 0 ≤ (Nδ.eval a + Nn.eval a) * Δ :=
        mul_nonneg (add_nonneg (Nδ.eval_nonneg ha0.le) (Nn.eval_nonneg ha0.le)) hΔ0
      linarith only [this]
    exact ⟨hN1.trans h1', hH1_h.trans (hN2.trans h1')⟩
  have hcalW_le : calW β ≤ B / 8 := by
    have hlogβ : Real.log β ≤ β := (Real.log_le_sub_one_of_pos hβ0).trans (by linarith)
    have hloglog : Real.log (Real.log β) ≤ β := by
      have hlp : 0 < Real.log β := Real.log_pos (by linarith only [hβ16])
      exact ((Real.log_le_sub_one_of_pos hlp).trans (by linarith)).trans hlogβ
    have hW_le : calW β ≤ 4 * β := by unfold calW; linarith only [hlogβ, hloglog, hβ16]
    have hB_ge : 200 * β ≤ B := by
      have h1' : 200 * β + (16 * |Real.log (2 * C.R)| + 400) ≤ B := hB_def ▸ hBs.1
      linarith only [h1', abs_nonneg (Real.log (2 * C.R))]
    linarith only [hW_le, hB_ge, hβ0]
  have hXi_ge : Real.exp (B / 4) ≤ Xi := by
    unfold Xi ChartState.Xi ChartState.lam
    simp only [hys_β, hys_K, hys_h, ← hB_def]
    conv_rhs => rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_log hR0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlogR : -|Real.log (2 * C.R)| - Real.log 2 ≤ Real.log C.R := by
      have h2R : Real.log (2 * C.R) = Real.log 2 + Real.log C.R := Real.log_mul two_ne_zero hR0.ne'
      linarith only [neg_abs_le (Real.log (2 * C.R)), h2R]
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    linarith only [hcalW_le, (abs_le.mp hδ_le.2).2, hB200, hBR_le, hlogR, hlog2]
  have hXi4 : 4 ≤ Xi := by
    have h50 : (50 : ℝ) ≤ B / 4 := by linarith only [hB200]
    have h4 : (4 : ℝ) ≤ Real.exp (B / 4) := by linarith only [Real.add_one_le_exp (B / 4), h50]
    exact h4.trans hXi_ge
  have hbh_le2 : 1 ≤ bh ∧ bh ≤ 2 := by
    unfold bh cutPoint
    have hKh0 : 0 < C.Kh := by linarith only [C.hKc, C.hKf, C.hKh]
    have hlogP_le : Real.log P ≤ 3 * a := by
      have hP2 : P ≤ 2 * β * a := hFs.2.2.2.2.2.1
      have h1' : Real.log P ≤ Real.log (2 * β * a) := Real.log_le_log hP0 hP2
      rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul two_ne_zero hβ0.ne'] at h1'
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
      have hloga : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
      linarith only [h1', hlog2, hloga, hFs.2.2.1, ha50]
    have hfrac : (|innerC0| + C.Kh * Real.log P) / P ≤ 1 / 2 := by
      refine le_trans (div_le_div_of_nonneg_right ?_ hP0.le) hcuts.le
      nlinarith only [hKh0, hlogP_le]
    have hnum_pos : 0 ≤ C.Kh * Real.log P - innerC0 := by
      have hlogP8 : 8 ≤ Real.log P := by
        have h1' : Real.exp 8 ≤ P := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have : Real.exp 1 ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hP8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hKh1 : 1 ≤ C.Kh := by linarith only [C.hKc, C.hKf, C.hKh]
      nlinarith only [innerC0_bounds.2, hKh1, hlogP8]
    refine ⟨by linarith only [div_nonneg hnum_pos hP0.le], ?_⟩
    have hnum_le : C.Kh * Real.log P - innerC0 ≤ |innerC0| + C.Kh * Real.log P := by
      linarith only [neg_abs_le innerC0]
    have hdiv := (div_le_div_of_nonneg_right hnum_le hP0.le).trans hfrac
    linarith only [hdiv]
  -- Pointwise bound on `|annDiffU x| + |annDiffV x|` for ALL `x ≥ 0`
  have hann_supp : ∀ x ≥ 0, (x ≤ Xi ∨ 2 * Xi ≤ x) →
      annDiffU ν ρ χ F T ys x = 0 ∧ annDiffV ν ρ χ F T ys x = 0 := by
    intro x hx hside
    unfold annDiffU annDiffV
    rcases hside with hle | hge
    · have hχ1 : χ (ys.lam ρ * x) = 1 := by
        refine hχ.2.2.2.1 (ys.lam ρ * x) ?_
        have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
        rw [abs_of_nonneg (mul_nonneg hlam0.le hx)]
        have : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam0.ne']
        nlinarith only [hle, hlam0, this]
      have hVu : ys.cutVu ν ρ χ F x = ys.rawZu ν ρ F x := by unfold ChartState.cutVu; rw [hχ1, one_mul]
      have hVv : ys.cutVv ν ρ χ T x = ys.rawZv ν ρ T x := by unfold ChartState.cutVv; rw [hχ1, one_mul]
      unfold nonlinExpOnlyU nonlinExpOnlyV lawRemLhU lawRemLhV
      simp only [hχ1, one_mul, hVu, hVv, sub_self, add_zero, mul_zero, and_self]
    · have hχ0 : χ (ys.lam ρ * x) = 0 := by
        refine hχ.2.2.2.2 (ys.lam ρ * x) ?_
        have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
        rw [abs_of_nonneg (mul_nonneg hlam0.le hx)]
        have : ys.lam ρ * (2 * Xi) = 2 * C.R := by unfold Xi ChartState.Xi; field_simp [hlam0.ne']
        nlinarith only [hge, hlam0, this]
      have hVu : ys.cutVu ν ρ χ F x = 0 := by unfold ChartState.cutVu; rw [hχ0, zero_mul]
      have hVv : ys.cutVv ν ρ χ T x = 0 := by unfold ChartState.cutVv; rw [hχ0, zero_mul]
      simp only [hχ0, zero_mul, sub_zero, add_zero]
      unfold nonlinExpOnlyU nonlinExpOnlyV
      simp [hVu, hVv]
  have hann_pt : ∀ x ≥ 0,
      |annDiffU ν ρ χ F T ys x| + |annDiffV ν ρ χ F T ys x| ≤
        10 ^ 4 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (16 * (ρ : ℝ)))) := by
    intro x hx
    by_cases hin : x ∈ Icc Xi (2 * Xi)
    · have hχ_cc : 0 ≤ χ (ys.lam ρ * x) ∧ χ (ys.lam ρ * x) ≤ 1 := hχ.2.2.1 (ys.lam ρ * x)
      have hx1 : 1 ≤ x := by linarith only [hXi4, hin.1]
      have hx2 : 2 ≤ x := by linarith only [hXi4, hin.1]
      have hx_bh : x ∈ Icc bh (2 * Xi) := ⟨by linarith only [hbh_le2.2, hXi4, hin.1], hin.2⟩
      have hR2 := (hH2 s hs).1.2.2.1 x hx_bh
      set E := profEvalE ν β
      set f := profF ν β
      set Zu := ys.rawZu ν ρ F
      set Zv := ys.rawZv ν ρ T
      set Vu := ys.cutVu ν ρ χ F
      set Vv := ys.cutVv ν ρ χ T
      set chi := χ (ys.lam ρ * x)
      -- Bounds on `E x`, `f x`, `yh x`, `Zv x`, `Vv x`, `fullFuel x`
      have hE_le : E x ≤ 24 * P ^ 2 / (1 + x) ^ 2 := by
        dsimp only [E]
        rw [profEvalE_eq_profE hx]; unfold profE; rw [max_eq_left hx]
        have h1' := (hTs.2.2 x hx1).2
        have hPeq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
        rwa [hPeq] at h1'
      have hW_hot := hDs.2.2.2.2.2 x hx1
      have hcalW_P : |calW β - 2 * Real.log P| ≤ 24 := by
        have h1' : |sSup (profW ν β '' Ici 0) - 2 * Real.log P| ≤ 10 := hDs.2.2.1
        have h2' : |sSup (profW ν β '' Ici 0) - calW β| ≤ 14 := hDs.2.2.2.1
        rw [abs_sub_comm] at h2'
        exact (abs_sub_le (calW β) (sSup (profW ν β '' Ici 0)) (2 * Real.log P)).trans (by linarith only [h1', h2'])
      have hyh_approx : |ys.yh ν x + 2 * Real.log (1 + x)| ≤ 35 := by
        unfold ChartState.yh ChartState.Wh
        simp only [hys_β, hys_h]
        have hrew : profW ν β x - (calW β + 2 * y.h s) + 2 * Real.log (1 + x) =
            (profW ν β x - (2 * Real.log P - 2 * Real.log (1 + x))) - (calW β - 2 * Real.log P) - 2 * y.h s := by ring
        rw [hrew]
        have h1' := (abs_sub ((profW ν β x - (2 * Real.log P - 2 * Real.log (1 + x))) - (calW β - 2 * Real.log P))
            (2 * y.h s)).trans
          (add_le_add (abs_sub (profW ν β x - (2 * Real.log P - 2 * Real.log (1 + x))) (calW β - 2 * Real.log P)) le_rfl)
        rw [abs_mul, abs_two] at h1'
        linarith only [h1', hW_hot, hcalW_P, hδ_le.2]
      have hlogx_lo : B - calW β - 2 * |Real.log (2 * C.R)| - 3 ≤ 2 * Real.log (1 + x) := by
        have h1' : 2 * Real.log Xi ≤ 2 * Real.log (1 + x) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hXi4]) (by linarith only [hin.1])) zero_le_two
        have h2' : 2 * Real.log Xi = 2 * Real.log C.R + B - calW β - 2 * y.h s := by
          unfold Xi ChartState.Xi ChartState.lam
          simp only [hys_β, hys_K, hys_h, ← hB_def]
          rw [Real.log_div hR0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        have hlogR : -|Real.log (2 * C.R)| - Real.log 2 ≤ Real.log C.R := by
          have h2R : Real.log (2 * C.R) = Real.log 2 + Real.log C.R := Real.log_mul two_ne_zero hR0.ne'
          linarith only [neg_abs_le (Real.log (2 * C.R)), h2R]
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
        linarith only [h1', h2', hlogR, hlog2, (abs_le.mp hδ_le.2).2]
      have hlogx_hi : 2 * Real.log (1 + x) ≤ B + B / 8 := by
        have h1' : 2 * Real.log (1 + x) ≤ 2 * Real.log (4 * Xi) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith only [hin.2, hXi4])) zero_le_two
        have h2' : 2 * Real.log (4 * Xi) = 2 * Real.log 2 + 2 * Real.log (2 * C.R) + B - calW β - 2 * y.h s := by
          have h4 : 4 * Xi = 2 * (2 * C.R / ys.lam ρ) := by unfold Xi ChartState.Xi; ring
          have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
          rw [h4, Real.log_mul two_ne_zero (div_pos (by positivity) hlam_pos).ne',
            Real.log_div (by positivity) hlam_pos.ne']
          unfold ChartState.lam; simp only [hys_β, hys_K, hys_h, ← hB_def]; rw [Real.log_exp]; ring
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
        have hWnn : 0 ≤ calW β := by
          unfold calW
          have hlogβ : 0 < Real.log β := Real.log_pos (by linarith only [hβ16])
          have hloglog : 0 ≤ Real.log (Real.log β) := Real.log_nonneg (by
            have : Real.exp 1 ≤ β := by have := Real.exp_one_lt_d9; linarith only [this, hβ16]
            have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this)
          linarith only [hlogβ, hloglog]
        linarith only [h1', h2', hlog2, hWnn, (abs_le.mp hδ_le.2).1, hBR_le, le_abs_self (Real.log (2 * C.R))]
      have hyh_cc : -(5 / 4 : ℝ) * B ≤ ys.yh ν x ∧ ys.yh ν x ≤ -(5 / 8 : ℝ) * B := by
        refine ⟨by linarith only [(abs_le.mp hyh_approx).1, hlogx_hi, hB200],
          by linarith only [(abs_le.mp hyh_approx).2, hlogx_lo, hcalW_le, hBR_le, hB200]⟩
      -- Lower bound `yh + Zv ≥ -ρ B` from `T ≥ 0`!
      have hqTheta : ys.q * ys.Theta ρ = (ρ : ℝ) * B := by
        unfold ChartState.q ChartState.Theta
        rw [hB_def]; unfold chartB pExp
        simp only [hys_β, hys_K]
        have hK0 : 0 < y.K s := hctx.K_pos s hs
        have hρm1 : (0 : ℝ) < (ρ : ℝ) - 1 := by
          have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
          linarith only [hρ2]
        have hbase0 : 0 < β / ((ρ : ℝ) * y.K s) := by positivity
        calc β / y.K s * (β / ((ρ : ℝ) * y.K s)) ^ (1 / ((ρ : ℝ) - 1))
            = (ρ : ℝ) * ((β / ((ρ : ℝ) * y.K s)) ^ (1 : ℝ) * (β / ((ρ : ℝ) * y.K s)) ^ (1 / ((ρ : ℝ) - 1))) := by
              rw [Real.rpow_one]; field_simp [hρ0.ne', hK0.ne']
          _ = (ρ : ℝ) * (β / ((ρ : ℝ) * y.K s)) ^ ((ρ : ℝ) / ((ρ : ℝ) - 1)) := by
              rw [← Real.rpow_add hbase0]; congr 2; field_simp [hρm1.ne']; ring
      have hyhZv_lo : -((ρ : ℝ) * B) ≤ ys.yh ν x + Zv x := by
        have hTnn : 0 ≤ T (y.τ s) (ys.lam ρ * x) := hctx.nonneg_T (y.τ s) (hctx.τ_mem s hs) _
        have hq0 : 0 < ys.q := div_pos hβ0 (hctx.K_pos s hs)
        have heq : ys.yh ν x + Zv x = ys.q * T (y.τ s) (ys.lam ρ * x) - (ρ : ℝ) * B := by
          unfold ChartState.yh Zv ChartState.rawZv; change _ = ys.q * T ys.τ (ys.lam ρ * x) - (ρ : ℝ) * B
          rw [← hqTheta]; ring
        rw [heq]; linarith only [mul_nonneg hq0.le hTnn]
      have hZv_hi : Zv x ≤ 2 * δ := hR2.2.2.2.2.1
      have hVv_hi : Vv x ≤ 2 * δ := by
        unfold Vv ChartState.cutVv
        rcases le_or_gt 0 (Zv x) with h | h
        · calc chi * Zv x ≤ 1 * Zv x := mul_le_mul_of_nonneg_right hχ_cc.2 h
            _ = Zv x := one_mul _
            _ ≤ 2 * δ := hZv_hi
        · have hδ0 : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha0.le) (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
          exact (mul_nonpos_of_nonneg_of_nonpos hχ_cc.1 h.le).trans (by linarith only [hδ0])
      have hyhVv_lo : -((ρ : ℝ) * B) ≤ ys.yh ν x + Vv x := by
        have heq : ys.yh ν x + Vv x = (1 - chi) * ys.yh ν x + chi * (ys.yh ν x + Zv x) := by
          unfold Vv ChartState.cutVv; ring
        rw [heq]
        have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
        have h1' : -((ρ : ℝ) * B) ≤ ys.yh ν x := by nlinarith only [hyh_cc.1, hρ2, hB0]
        nlinarith only [h1', hyhZv_lo, hχ_cc.1, hχ_cc.2]
      have hyhZv_hi : ys.yh ν x + Zv x ≤ -(B / 2) := by linarith only [hyh_cc.2, hZv_hi, hδ_le.1, hB200]
      have hyhVv_hi : ys.yh ν x + Vv x ≤ -(B / 2) := by linarith only [hyh_cc.2, hVv_hi, hδ_le.1, hB200]
      have hZv_abs : |Zv x| ≤ ((ρ : ℝ) + 2) * B := by
        rw [abs_le]
        have hρB_pos : 0 ≤ (ρ : ℝ) * B := by positivity
        exact ⟨by linarith only [hyhZv_lo, hyh_cc.2, hB0], by linarith only [hZv_hi, hδ_le.1, hB200, hρB_pos]⟩
      have hVv_abs : |Vv x| ≤ ((ρ : ℝ) + 2) * B := by
        unfold Vv ChartState.cutVv; rw [abs_mul, abs_of_nonneg hχ_cc.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχ_cc.2).trans hZv_abs
      -- Universal exponential crushing for any `w` with `-(ρ B) ≤ yh + w ≤ -B/2` and `w ≤ 2 δ`:
      have hexp_crush : ∀ w : ℝ, -((ρ : ℝ) * B) ≤ ys.yh ν x + w → ys.yh ν x + w ≤ -(B / 2) →
          w ≤ 2 * δ →
          E x * Real.exp (w + lawQB ρ B (ys.yh ν x + w)) ≤
            Real.exp 25 * P ^ 2 * Real.exp (-(B / (2 * (ρ : ℝ)))) ∧
          0 ≤ lawQB ρ B (ys.yh ν x + w) := by
        intro w hlo hhi hw
        have hQBnn : 0 ≤ lawQB ρ B (ys.yh ν x + w) := by
          unfold lawQB
          have h1' := QB_nonneg hB0 hρR1 hlo
          simpa only [Real.rpow_natCast] using h1'
        refine ⟨?_, hQBnn⟩
        have hid : profW ν β x + (w + lawQB ρ B (ys.yh ν x + w)) =
            calW β + 2 * y.h s + B * ((1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)) ^ ρ - 1) := by
          unfold lawQB ChartState.yh ChartState.Wh; simp only [hys_β, hys_h]; ring
        have hbase_cc : 0 ≤ 1 + (ys.yh ν x + w) / ((ρ : ℝ) * B) ∧
            1 + (ys.yh ν x + w) / ((ρ : ℝ) * B) ≤ 1 - 1 / (2 * (ρ : ℝ)) := by
          have hρB0 : 0 < (ρ : ℝ) * B := mul_pos hρ0 hB0
          refine ⟨?_, ?_⟩
          · rw [← neg_le_iff_add_nonneg', le_div_iff₀ hρB0]; linarith only [hlo]
          · have h1' : (ys.yh ν x + w) / ((ρ : ℝ) * B) ≤ -(1 / (2 * (ρ : ℝ))) := by
              rw [div_le_iff₀ hρB0]; have : -(1 / (2 * (ρ : ℝ))) * ((ρ : ℝ) * B) = -(B / 2) := by
                field_simp [hρ0.ne']
              linarith only [hhi, this]
            linarith only [h1']
        have hpow_le : (1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)) ^ ρ ≤ 1 - 1 / (2 * (ρ : ℝ)) := by
          have hinv_pos : 0 ≤ 1 / (2 * (ρ : ℝ)) := by positivity
          have hle1 : 1 + (ys.yh ν x + w) / ((ρ : ℝ) * B) ≤ 1 := by linarith only [hbase_cc.2, hinv_pos]
          have hρ1 : 1 ≤ ρ := by omega
          have hpow1 : (1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)) ^ ρ =
              (1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)) * (1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)) ^ (ρ - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hρ1]
          rw [hpow1]
          exact (mul_le_of_le_one_right hbase_cc.1 (pow_le_one₀ hbase_cc.1 hle1)).trans hbase_cc.2
        have hB_exp : B * ((1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ -(B / (2 * (ρ : ℝ))) := by
          have h1' := mul_le_mul_of_nonneg_left (by linarith only [hpow_le] :
            (1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)) ^ ρ - 1 ≤ -(1 / (2 * (ρ : ℝ)))) hB0.le
          linarith only [h1', show B * -(1 / (2 * (ρ : ℝ))) = -(B / (2 * (ρ : ℝ))) by ring]
        have hcalW_hi : calW β + 2 * y.h s ≤ 2 * Real.log P + 25 := by
          linarith only [(abs_le.mp hcalW_P).2, (abs_le.mp hδ_le.2).2]
        unfold E profEvalE
        rw [← Real.exp_add, hid]
        calc Real.exp (calW β + 2 * y.h s + B * ((1 + (ys.yh ν x + w) / ((ρ : ℝ) * B)) ^ ρ - 1))
            ≤ Real.exp (2 * Real.log P + 25 + -(B / (2 * (ρ : ℝ)))) :=
              Real.exp_le_exp.mpr (add_le_add hcalW_hi hB_exp)
          _ = Real.exp 25 * P ^ 2 * Real.exp (-(B / (2 * (ρ : ℝ)))) := by
              rw [Real.exp_add, Real.exp_add, show 2 * Real.log P = Real.log (P ^ 2) by
                rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos hP0)]; ring
      -- Bound `f x`, `E x * f x`, `E x * fullFuel x`, and `E x * fullFuel x * exp(w + QB(yh + w))`
      have hf_pos : 0 < f x := (hFus.1 x hx).1
      have hf_le : f x ≤ Real.exp (B / (8 * (ρ : ℝ))) := by
        have h1' : f x ≤ (1 + x) ^ (refMu ν β / a) := hFus.2.1 x hx2
        have h2' : (1 + x) ^ (refMu ν β / a) ≤ (1 + x) ^ (1 / (8 * (ρ : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) hμas.le
        have h3' : (1 + x) ^ (1 / (8 * (ρ : ℝ))) ≤ Real.exp (B / (8 * (ρ : ℝ))) := by
          rw [Real.rpow_def_of_pos (by positivity)]
          apply Real.exp_le_exp.mpr
          have : Real.log (1 + x) ≤ B := by linarith only [hlogx_hi, hB0]
          have hm := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / (8 * (ρ : ℝ)) by positivity)
          linarith only [hm, show B * (1 / (8 * (ρ : ℝ))) = B / (8 * (ρ : ℝ)) by ring]
        exact h1'.trans (h2'.trans h3')
      have hEf_le : E x * f x ≤ 24 * P ^ 2 * Real.exp (-(B / (4 * (ρ : ℝ)))) := by
        have h1' : E x ≤ 24 * P ^ 2 * Real.exp (-(B / 2)) := by
          have h1x : Real.exp (B / 4) ≤ 1 + x := hXi_ge.trans (by linarith only [hin.1])
          have hsq : Real.exp (B / 2) ≤ (1 + x) ^ 2 := by
            have := pow_le_pow_left₀ (Real.exp_pos _).le h1x 2
            rwa [← Real.exp_nat_mul, show (2 : ℕ) * (B / 4) = B / 2 by push_cast; ring] at this
          refine hE_le.trans ?_
          rw [div_eq_mul_inv, Real.exp_neg]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hsq) (by positivity)
        calc E x * f x ≤ (24 * P ^ 2 * Real.exp (-(B / 2))) * Real.exp (B / (8 * (ρ : ℝ))) :=
              mul_le_mul h1' hf_le hf_pos.le (by positivity)
          _ = 24 * P ^ 2 * Real.exp (-(B / 2) + B / (8 * (ρ : ℝ))) := by rw [mul_assoc, ← Real.exp_add]
          _ ≤ 24 * P ^ 2 * Real.exp (-(B / (4 * (ρ : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
              have h1 : B / (8 * (ρ : ℝ)) + B / (4 * (ρ : ℝ)) = 3 * B / (8 * (ρ : ℝ)) := by ring
              have h2 : 3 * B / (8 * (ρ : ℝ)) ≤ B / 2 := by
                rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [hρ2, hB0]
              linarith only [h1, h2]
      have hQB_yh_nn : 0 ≤ lawQB ρ B (ys.yh ν x) := by
        unfold lawQB
        have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
        have hlo : -((ρ : ℝ) * B) ≤ ys.yh ν x := by nlinarith only [hyh_cc.1, hρ2, hB0]
        simpa only [Real.rpow_natCast] using QB_nonneg hB0 hρR1 hlo
      have hff_nn : 0 ≤ ys.fullFuel ν ρ F x := by
        unfold ChartState.fullFuel
        have hq0 : 0 < ys.q := div_pos hβ0 (hctx.K_pos s hs)
        exact mul_nonneg (mul_nonneg hq0.le hν0.le) (hctx.nonneg_F (y.τ s) (hctx.τ_mem s hs) _)
      have hff_E0 : E x * Real.exp (lawQB ρ B (ys.yh ν x)) * ys.fullFuel ν ρ F x ≤
          Cstar * a * Real.exp (-(B / 8)) := by
        have hE0_pos : 0 < E x * Real.exp (lawQB ρ B (ys.yh ν x)) :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
        have h1' : (E x * Real.exp (lawQB ρ B (ys.yh ν x))) * ys.fullFuel ν ρ F x ≤
            (E x * Real.exp (lawQB ρ B (ys.yh ν x))) *
              (Cstar * a * δ ^ 2 * P ^ (-C.Jf) * (E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)) :=
          mul_le_mul_of_nonneg_left hR2.2.1 hE0_pos.le
        have hcancel : (E x * Real.exp (lawQB ρ B (ys.yh ν x))) *
            (Cstar * a * δ ^ 2 * P ^ (-C.Jf) * (E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)) =
            Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
          have hEx0 : E x ≠ 0 := (Real.exp_pos (profW ν β x)).ne'
          field_simp [hE0_pos.ne', hEx0]
        rw [hcancel] at h1'
        have hPJ : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hH, C.hJf])
        have hrad : √(bh / x) ≤ 2 * Real.exp (-(B / 8)) := by
          have hdiv : bh / x ≤ 2 * Real.exp (-(B / 4)) := by
            calc bh / x ≤ 2 / Real.exp (B / 4) :=
                  div_le_div₀ zero_le_two hbh_le2.2 (Real.exp_pos _) (hXi_ge.trans hin.1)
              _ = 2 * Real.exp (-(B / 4)) := by rw [div_eq_mul_inv, Real.exp_neg]
          have hsqe : √(Real.exp (-(B / 4))) = Real.exp (-(B / 8)) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
          calc √(bh / x) ≤ √(2 * Real.exp (-(B / 4))) := Real.sqrt_le_sqrt hdiv
            _ = √2 * Real.exp (-(B / 8)) := by rw [Real.sqrt_mul zero_le_two, hsqe]
            _ ≤ 2 * Real.exp (-(B / 8)) := by
                have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
                exact mul_le_mul_of_nonneg_right hsq2 (Real.exp_pos _).le
        have hδ2' : δ ^ 2 * 2 ≤ 1 := by
          have hδ0 : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha0.le) (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
          nlinarith only [hδ_le.1, hδ0]
        have hmul2 : Cstar * a * δ ^ 2 * P ^ (-C.Jf) * (2 * Real.exp (-(B / 8))) ≤
            Cstar * a * Real.exp (-(B / 8)) := by
          have h1 : δ ^ 2 * 2 * P ^ (-C.Jf) ≤ 1 := (mul_le_of_le_one_right (by positivity) hPJ).trans hδ2'
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cstar * a * Real.exp (-(B / 8)))
          linarith only [h2]
        exact h1'.trans ((mul_le_mul_of_nonneg_left hrad (by positivity)).trans hmul2)
      have hEff_le : E x * ys.fullFuel ν ρ F x ≤ Cstar * a * Real.exp (-(B / 8)) := by
        have h1' : 1 ≤ Real.exp (lawQB ρ B (ys.yh ν x)) := Real.one_le_exp hQB_yh_nn
        have hEx_nn : 0 ≤ E x := (Real.exp_pos (profW ν β x)).le
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hEx_nn) hff_nn
        linarith only [hm, hff_E0]
      -- Monotonicity of `z ↦ z + lawQB ρ B z` on `[-ρ B, 0]` (`deriv = (1 + z/(ρ B))^(ρ - 1) ∈ [0, 1]`):
      have hshift_QB : ∀ w : ℝ, -((ρ : ℝ) * B) ≤ ys.yh ν x + w → ys.yh ν x + w ≤ 0 → w ≤ 2 * δ →
          w + lawQB ρ B (ys.yh ν x + w) - lawQB ρ B (ys.yh ν x) ≤ 1 := by
        intro w hlo hhi hw
        set g : ℝ → ℝ := fun z => z + lawQB ρ B z
        have hg_deriv : ∀ z ∈ uIcc (ys.yh ν x) (ys.yh ν x + w),
            HasDerivAt g ((1 + z / ((ρ : ℝ) * B)) ^ (ρ - 1)) z ∧
            0 ≤ (1 + z / ((ρ : ℝ) * B)) ^ (ρ - 1) ∧
            (1 + z / ((ρ : ℝ) * B)) ^ (ρ - 1) ≤ 1 := by
          intro z hz
          have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
          have hyh_lo : -((ρ : ℝ) * B) ≤ ys.yh ν x := by nlinarith only [hyh_cc.1, hρ2, hB0]
          have hz_cc : z ∈ Icc (-((ρ : ℝ) * B)) 0 :=
            uIcc_subset_Icc ⟨hyh_lo, by linarith only [hyh_cc.2, hB0]⟩ ⟨hlo, hhi⟩ hz
          have hd : HasDerivAt g ((1 + z / ((ρ : ℝ) * B)) ^ (ρ - 1)) z := by
            have hqb := QB_hasDerivAt (B := B) (ρ := (ρ : ℝ)) (z := z) hB0 hρR1
            have h1 := (hasDerivAt_id z).add hqb
            have hpow : ∀ t : ℝ, B * ((1 + t / ((ρ : ℝ) * B)) ^ (ρ : ℝ) - 1) - t = lawQB ρ B t := fun t => by
              unfold lawQB; rw [Real.rpow_natCast]
            have hcast : ((ρ : ℝ) - 1) = ((ρ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
              dsimp only [g, Pi.add_apply, id_eq]; rw [hpow t])).congr_deriv ?_
            rw [hcast, Real.rpow_natCast]; ring
          have hbase_nn : 0 ≤ 1 + z / ((ρ : ℝ) * B) := by
            rw [← neg_le_iff_add_nonneg', le_div_iff₀ (mul_pos hρ0 hB0)]; linarith only [hz_cc.1]
          have hbase_le1 : 1 + z / ((ρ : ℝ) * B) ≤ 1 := by
            have : z / ((ρ : ℝ) * B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz_cc.2 (mul_pos hρ0 hB0).le
            linarith only [this]
          exact ⟨hd, pow_nonneg hbase_nn _, pow_le_one₀ hbase_nn hbase_le1⟩
        have hdiff_eq : w + lawQB ρ B (ys.yh ν x + w) - lawQB ρ B (ys.yh ν x) =
            g (ys.yh ν x + w) - g (ys.yh ν x) := by dsimp only [g]; ring
        rw [hdiff_eq]
        rcases le_or_gt 0 w with hw0 | hw0
        · have hftc : g (ys.yh ν x + w) - g (ys.yh ν x) =
              ∫ z in (ys.yh ν x)..(ys.yh ν x + w), (1 + z / ((ρ : ℝ) * B)) ^ (ρ - 1) :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => (hg_deriv z hz).1)
              (((continuous_const.add (continuous_id.div_const ((ρ : ℝ) * B))).pow (ρ - 1)).intervalIntegrable _ _)).symm
          rw [hftc]
          have h1' : (∫ z in (ys.yh ν x)..(ys.yh ν x + w), (1 + z / ((ρ : ℝ) * B)) ^ (ρ - 1)) ≤
              ∫ _ in (ys.yh ν x)..(ys.yh ν x + w), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith only [hw0])
              (((continuous_const.add (continuous_id.div_const ((ρ : ℝ) * B))).pow (ρ - 1)).intervalIntegrable _ _)
              intervalIntegrable_const
              fun z hz => (hg_deriv z (Icc_subset_uIcc hz)).2.2
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left] at h1'
          linarith only [h1', hw, hδ_le.1]
        · have hftc : g (ys.yh ν x) - g (ys.yh ν x + w) =
              ∫ z in (ys.yh ν x + w)..(ys.yh ν x), (1 + z / ((ρ : ℝ) * B)) ^ (ρ - 1) :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun z hz => (hg_deriv z (by rwa [uIcc_comm])).1)
              (((continuous_const.add (continuous_id.div_const ((ρ : ℝ) * B))).pow (ρ - 1)).intervalIntegrable _ _)).symm
          have hnn : 0 ≤ g (ys.yh ν x) - g (ys.yh ν x + w) := by
            rw [hftc]
            exact intervalIntegral.integral_nonneg (by linarith only [hw0]) fun z hz =>
              (hg_deriv z (by rw [uIcc_comm]; exact Icc_subset_uIcc hz)).2.1
          linarith only [hnn]
      -- Combine the 4 pieces!
      have hff_exp : ∀ w : ℝ, -((ρ : ℝ) * B) ≤ ys.yh ν x + w → ys.yh ν x + w ≤ 0 → w ≤ 2 * δ →
          E x * ys.fullFuel ν ρ F x * Real.exp (w + lawQB ρ B (ys.yh ν x + w)) ≤
            3 * Cstar * a * Real.exp (-(B / 8)) := by
        intro w hlo hhi hw
        have hrew : E x * ys.fullFuel ν ρ F x * Real.exp (w + lawQB ρ B (ys.yh ν x + w)) =
            (E x * Real.exp (lawQB ρ B (ys.yh ν x)) * ys.fullFuel ν ρ F x) *
              Real.exp (w + lawQB ρ B (ys.yh ν x + w) - lawQB ρ B (ys.yh ν x)) := by
          have hexp : Real.exp (lawQB ρ B (ys.yh ν x)) *
              Real.exp (w + lawQB ρ B (ys.yh ν x + w) - lawQB ρ B (ys.yh ν x)) =
              Real.exp (w + lawQB ρ B (ys.yh ν x + w)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc E x * ys.fullFuel ν ρ F x * Real.exp (w + lawQB ρ B (ys.yh ν x + w))
              = E x * ys.fullFuel ν ρ F x * (Real.exp (lawQB ρ B (ys.yh ν x)) *
                  Real.exp (w + lawQB ρ B (ys.yh ν x + w) - lawQB ρ B (ys.yh ν x))) := by rw [hexp]
            _ = _ := by ring
        rw [hrew]
        have he3 : Real.exp (w + lawQB ρ B (ys.yh ν x + w) - lawQB ρ B (ys.yh ν x)) ≤ 3 :=
          (Real.exp_le_exp.mpr (hshift_QB w hlo hhi hw)).trans (by have := Real.exp_one_lt_d9; linarith only [this])
        have h1' := mul_le_mul hff_E0 he3 (Real.exp_pos _).le (by positivity)
        linarith only [h1']
      -- Bound `nonlinExpOnly` for `(Vu, Vv)` and `(Zu, Zv)`
      have hNexp_bd : ∀ (uu vv : ℝ), |uu| ≤ ys.fullFuel ν ρ F x + f x →
          vv ≤ 2 * δ → |vv| ≤ ((ρ : ℝ) + 2) * B →
          E x * |f x * (Real.exp vv - 1 - vv) + uu * (Real.exp vv - 1)| ≤
            50 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (8 * (ρ : ℝ)))) := by
        intro uu vv huu hvv hvv_abs
        have hexp_vv : Real.exp vv ≤ 3 :=
          (Real.exp_le_exp.mpr (by linarith only [hvv, hδ_le.1] : vv ≤ 1)).trans
            (by have := Real.exp_one_lt_d9; linarith only [this])
        have h1 : |Real.exp vv - 1| ≤ 3 := by
          rw [abs_le]; exact ⟨by linarith only [Real.exp_pos vv], by linarith only [hexp_vv]⟩
        have h2 : |Real.exp vv - 1 - vv| ≤ 3 + ((ρ : ℝ) + 2) * B := by
          have := abs_sub (Real.exp vv - 1) vv; linarith only [this, h1, hvv_abs]
        have htri : |f x * (Real.exp vv - 1 - vv) + uu * (Real.exp vv - 1)| ≤
            f x * (3 + ((ρ : ℝ) + 2) * B) + (ys.fullFuel ν ρ F x + f x) * 3 := by
          have ht := abs_add_le (f x * (Real.exp vv - 1 - vv)) (uu * (Real.exp vv - 1))
          rw [abs_mul, abs_mul, abs_of_pos hf_pos] at ht
          have hA := mul_le_mul_of_nonneg_left h2 hf_pos.le
          have hB := mul_le_mul huu h1 (abs_nonneg _) (by positivity)
          linarith only [ht, hA, hB]
        have hexp_1 : Real.exp (-(B / (4 * (ρ : ℝ)))) ≤ Real.exp (-(B / (8 * (ρ : ℝ)))) :=
          Real.exp_le_exp.mpr (by
            have h1' : B / (8 * (ρ : ℝ)) ≤ B / (4 * (ρ : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hB0, hρ0]
            linarith only [h1'])
        have hexp_2 : Real.exp (-(B / 8)) ≤ Real.exp (-(B / (8 * (ρ : ℝ)))) :=
          Real.exp_le_exp.mpr (by
            have h1' : B / (8 * (ρ : ℝ)) ≤ B / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hB0, hρR1]
            linarith only [h1'])
        have hEf' : E x * f x ≤ 24 * P ^ 2 * Real.exp (-(B / (8 * (ρ : ℝ)))) :=
          hEf_le.trans (mul_le_mul_of_nonneg_left hexp_1 (by positivity))
        have hEff' : E x * ys.fullFuel ν ρ F x ≤ Cstar * a * Real.exp (-(B / (8 * (ρ : ℝ)))) :=
          hEff_le.trans (mul_le_mul_of_nonneg_left hexp_2 (by positivity))
        have hB1 : 1 ≤ B := by linarith only [hB200]
        have ha1 : 1 ≤ a := by linarith only [ha50]
        have hP2_ge1 : 1 ≤ P ^ 2 := by nlinarith only [hP1]
        have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (profW ν β x)).le
        have hrew : E x * (f x * (3 + ((ρ : ℝ) + 2) * B) + (ys.fullFuel ν ρ F x + f x) * 3) =
            (E x * f x) * (6 + ((ρ : ℝ) + 2) * B) + (E x * ys.fullFuel ν ρ F x) * 3 := by ring
        have h6 : 6 + ((ρ : ℝ) + 2) * B ≤ ((ρ : ℝ) + 3) * B := by nlinarith only [hB200]
        have hA' : (E x * f x) * (6 + ((ρ : ℝ) + 2) * B) ≤
            24 * ((ρ : ℝ) + 3) * P ^ 2 * B * Real.exp (-(B / (8 * (ρ : ℝ)))) := by
          have := mul_le_mul hEf' h6 (by positivity) (by positivity)
          linarith only [this, show 24 * P ^ 2 * Real.exp (-(B / (8 * (ρ : ℝ)))) * (((ρ : ℝ) + 3) * B) =
            24 * ((ρ : ℝ) + 3) * P ^ 2 * B * Real.exp (-(B / (8 * (ρ : ℝ)))) by ring]
        have hA'' : 24 * ((ρ : ℝ) + 3) * P ^ 2 * B ≤ 24 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B := by
          have h1' : (1 : ℝ) ≤ (Cstar + 1) * a := by nlinarith only [hCstar, ha1]
          have := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 24 * ((ρ : ℝ) + 3) * P ^ 2 * B)
          linarith only [this]
        have hB'' : (E x * ys.fullFuel ν ρ F x) * 3 ≤
            3 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (8 * (ρ : ℝ)))) := by
          have h1' : Cstar * a ≤ (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B := by
            have h1'' : (1 : ℝ) ≤ ((ρ : ℝ) + 3) * P ^ 2 * B := by
              have hρ3 : (1 : ℝ) ≤ ((ρ : ℝ) + 3) := by linarith only [hρR1]
              have h1P : (1 : ℝ) ≤ ((ρ : ℝ) + 3) * P ^ 2 := by nlinarith only [hρ3, hP2_ge1]
              nlinarith only [h1P, hB1]
            have h2'' : Cstar * a ≤ (Cstar + 1) * a := by nlinarith only [ha0]
            exact h2''.trans (by
              have := mul_le_mul_of_nonneg_left h1'' (by positivity : 0 ≤ (Cstar + 1) * a)
              linarith only [this])
          have hm1 := mul_le_mul_of_nonneg_right hEff' (by norm_num : (0 : ℝ) ≤ 3)
          have hm2 := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ 3 * Real.exp (-(B / (8 * (ρ : ℝ)))))
          linarith only [hm1, hm2]
        have hA''' := hA'.trans (mul_le_mul_of_nonneg_right hA'' (Real.exp_pos _).le)
        have htot_nn : 0 ≤ (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (8 * (ρ : ℝ)))) := by positivity
        have hcomb : E x * |f x * (Real.exp vv - 1 - vv) + uu * (Real.exp vv - 1)| ≤
            E x * (f x * (3 + ((ρ : ℝ) + 2) * B) + (ys.fullFuel ν ρ F x + f x) * 3) := hmul
        linarith only [hcomb, hrew, hA''', hB'', htot_nn]
      -- Bound `lawRemLh` for `(Vu, Vv)` and `(Zu, Zv)`
      have hLh_bd : ∀ (uu vv : ℝ), 0 ≤ f x + uu → f x + uu ≤ ys.fullFuel ν ρ F x + f x →
          -((ρ : ℝ) * B) ≤ ys.yh ν x + vv → ys.yh ν x + vv ≤ -(B / 2) → vv ≤ 2 * δ →
          E x * (f x + uu) * Real.exp vv * |Real.exp (lawQB ρ B (ys.yh ν x + vv)) - 1| ≤
            100 * Real.exp 25 * (Cstar + 1) * a * P ^ 2 * Real.exp (-(B / (16 * (ρ : ℝ)))) := by
        intro uu vv hfu_nn hfu_le hlo hhi hvv
        obtain ⟨hcr, hQBnn⟩ := hexp_crush vv hlo hhi hvv
        have hE_nn : 0 ≤ E x := (Real.exp_pos _).le
        have hQB_abs : |Real.exp (lawQB ρ B (ys.yh ν x + vv)) - 1| ≤ Real.exp (lawQB ρ B (ys.yh ν x + vv)) := by
          rw [abs_of_nonneg (by linarith only [Real.one_le_exp hQBnn])]; linarith
        have h1' : E x * (f x + uu) * Real.exp vv * |Real.exp (lawQB ρ B (ys.yh ν x + vv)) - 1| ≤
            E x * ys.fullFuel ν ρ F x * Real.exp (vv + lawQB ρ B (ys.yh ν x + vv)) +
            E x * f x * Real.exp (vv + lawQB ρ B (ys.yh ν x + vv)) := by
          have hA := mul_le_mul_of_nonneg_left hQB_abs (by positivity : 0 ≤ E x * (f x + uu) * Real.exp vv)
          have hB : E x * (f x + uu) * Real.exp vv * Real.exp (lawQB ρ B (ys.yh ν x + vv)) =
              E x * (f x + uu) * Real.exp (vv + lawQB ρ B (ys.yh ν x + vv)) := by
            rw [Real.exp_add]; ring
          have hC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfu_le hE_nn)
            (Real.exp_pos (vv + lawQB ρ B (ys.yh ν x + vv))).le
          linarith only [hA, hB, hC]
        have hT1 := hff_exp vv hlo (by linarith only [hhi, hB0]) hvv
        have hT2 : E x * f x * Real.exp (vv + lawQB ρ B (ys.yh ν x + vv)) ≤
            Real.exp 25 * P ^ 2 * Real.exp (-(3 * B / (8 * (ρ : ℝ)))) := by
          calc E x * f x * Real.exp (vv + lawQB ρ B (ys.yh ν x + vv))
              = f x * (E x * Real.exp (vv + lawQB ρ B (ys.yh ν x + vv))) := by ring
            _ ≤ Real.exp (B / (8 * (ρ : ℝ))) * (Real.exp 25 * P ^ 2 * Real.exp (-(B / (2 * (ρ : ℝ))))) :=
                mul_le_mul hf_le hcr (mul_nonneg hE_nn (Real.exp_pos _).le) (Real.exp_pos _).le
            _ = Real.exp 25 * P ^ 2 * Real.exp (-(3 * B / (8 * (ρ : ℝ)))) := by
                rw [mul_comm (Real.exp (B / (8 * (ρ : ℝ)))), mul_assoc, ← Real.exp_add]; congr 2; ring
        have hexp1 : Real.exp (-(B / 8)) ≤ Real.exp (-(B / (16 * (ρ : ℝ)))) :=
          Real.exp_le_exp.mpr (by
            have : B / (16 * (ρ : ℝ)) ≤ B / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hB0, hρR1]
            linarith only [this])
        have hexp2 : Real.exp (-(3 * B / (8 * (ρ : ℝ)))) ≤ Real.exp (-(B / (16 * (ρ : ℝ)))) :=
          Real.exp_le_exp.mpr (by
            have : B / (16 * (ρ : ℝ)) ≤ 3 * B / (8 * (ρ : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hB0, hρ0]
            linarith only [this])
        have ha1 : 1 ≤ a := by linarith only [ha50]
        have hP2_ge1 : 1 ≤ P ^ 2 := by nlinarith only [hP1]
        have he25_ge1 : 1 ≤ Real.exp 25 := Real.one_le_exp (by norm_num)
        have hT1' : 3 * Cstar * a * Real.exp (-(B / 8)) ≤
            3 * Real.exp 25 * (Cstar + 1) * a * P ^ 2 * Real.exp (-(B / (16 * (ρ : ℝ)))) := by
          have hc : 3 * Cstar * a ≤ 3 * Real.exp 25 * (Cstar + 1) * a * P ^ 2 := by
            have h1'' : (1 : ℝ) ≤ Real.exp 25 * P ^ 2 := by nlinarith only [he25_ge1, hP2_ge1]
            have h2'' : 3 * Cstar * a ≤ 3 * (Cstar + 1) * a := by nlinarith only [ha0]
            exact h2''.trans (by
              have := mul_le_mul_of_nonneg_left h1'' (by positivity : 0 ≤ 3 * (Cstar + 1) * a)
              linarith only [this])
          exact mul_le_mul hc hexp1 (Real.exp_pos _).le (by positivity)
        have hT2' : Real.exp 25 * P ^ 2 * Real.exp (-(3 * B / (8 * (ρ : ℝ)))) ≤
            Real.exp 25 * (Cstar + 1) * a * P ^ 2 * Real.exp (-(B / (16 * (ρ : ℝ)))) := by
          have hc : Real.exp 25 * P ^ 2 ≤ Real.exp 25 * (Cstar + 1) * a * P ^ 2 := by
            have h1'' : (1 : ℝ) ≤ (Cstar + 1) * a := by nlinarith only [hCstar, ha1]
            have := mul_le_mul_of_nonneg_left h1'' (by positivity : 0 ≤ Real.exp 25 * P ^ 2)
            linarith only [this]
          exact mul_le_mul hc hexp2 (Real.exp_pos _).le (by positivity)
        have hnn : 0 ≤ Real.exp 25 * (Cstar + 1) * a * P ^ 2 * Real.exp (-(B / (16 * (ρ : ℝ)))) := by positivity
        linarith only [h1', hT1, hT2, hT1', hT2', hnn]
      -- Apply `hNexp_bd` and `hLh_bd` to `(Vu, Vv)` and `(Zu, Zv)`
      have hZu_abs : |Zu x| ≤ ys.fullFuel ν ρ F x + f x := by
        have heq : Zu x = ys.fullFuel ν ρ F x - f x := rfl
        rw [heq]; exact (abs_sub _ _).trans (by rw [abs_of_nonneg hff_nn, abs_of_pos hf_pos])
      have hVu_abs : |Vu x| ≤ ys.fullFuel ν ρ F x + f x := by
        unfold Vu ChartState.cutVu; rw [abs_mul, abs_of_nonneg hχ_cc.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχ_cc.2).trans hZu_abs
      have hfZu_nn : 0 ≤ f x + Zu x := by
        have heq : f x + Zu x = ys.fullFuel ν ρ F x := by
          unfold f Zu ChartState.rawZu ChartState.fullFuel; simp only [hys_β]; ring
        rw [heq]; exact hff_nn
      have hfZu_le : f x + Zu x ≤ ys.fullFuel ν ρ F x + f x := by
        have heq : f x + Zu x = ys.fullFuel ν ρ F x := by
          unfold f Zu ChartState.rawZu ChartState.fullFuel; simp only [hys_β]; ring
        rw [heq]; linarith only [hf_pos]
      have hfVu_nn : 0 ≤ f x + Vu x := by
        have heq : f x + Vu x = (1 - chi) * f x + chi * ys.fullFuel ν ρ F x := by
          unfold Vu ChartState.cutVu f ChartState.rawZu ChartState.fullFuel chi; simp only [hys_β]; ring
        rw [heq]; exact add_nonneg (mul_nonneg (by linarith only [hχ_cc.2]) hf_pos.le) (mul_nonneg hχ_cc.1 hff_nn)
      have hfVu_le : f x + Vu x ≤ ys.fullFuel ν ρ F x + f x := by
        have heq : f x + Vu x = (1 - chi) * f x + chi * ys.fullFuel ν ρ F x := by
          unfold Vu ChartState.cutVu f ChartState.rawZu ChartState.fullFuel chi; simp only [hys_β]; ring
        rw [heq]; nlinarith only [hχ_cc.1, hχ_cc.2, hf_pos, hff_nn]
      have hNV := hNexp_bd (Vu x) (Vv x) hVu_abs hVv_hi hVv_abs
      have hNZ := hNexp_bd (Zu x) (Zv x) hZu_abs hZv_hi hZv_abs
      have hLV := hLh_bd (Vu x) (Vv x) hfVu_nn hfVu_le hyhVv_lo hyhVv_hi hVv_hi
      have hLZ := hLh_bd (Zu x) (Zv x) hfZu_nn hfZu_le hyhZv_lo hyhZv_hi hZv_hi
      have hνinv_le2 : ν⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀' hν0]; linarith only [hν1]
      have htri_U : |annDiffU ν ρ χ F T ys x| ≤
          |nonlinExpOnlyU ν β Vu Vv x| + |nonlinExpOnlyU ν β Zu Zv x| +
            |lawRemLhU ν ρ ys Vu Vv x| + |lawRemLhU ν ρ ys Zu Zv x| := by
        unfold annDiffU; simp only [hys_β]
        have h1' := abs_add_le (nonlinExpOnlyU ν β Vu Vv x - chi * nonlinExpOnlyU ν β Zu Zv x)
          (chi * (lawRemLhU ν ρ ys Vu Vv x - lawRemLhU ν ρ ys Zu Zv x))
        have h2' := abs_sub (nonlinExpOnlyU ν β Vu Vv x) (chi * nonlinExpOnlyU ν β Zu Zv x)
        have h3' := abs_sub (lawRemLhU ν ρ ys Vu Vv x) (lawRemLhU ν ρ ys Zu Zv x)
        rw [abs_mul, abs_of_nonneg hχ_cc.1] at h1' h2'
        have hm1 := mul_le_of_le_one_left (abs_nonneg (nonlinExpOnlyU ν β Zu Zv x)) hχ_cc.2
        have hm2 := mul_le_of_le_one_left (abs_nonneg (lawRemLhU ν ρ ys Vu Vv x - lawRemLhU ν ρ ys Zu Zv x)) hχ_cc.2
        linarith only [h1', h2', h3', hm1, hm2]
      have htri_V : |annDiffV ν ρ χ F T ys x| ≤
          2 * (|nonlinExpOnlyU ν β Vu Vv x| + |nonlinExpOnlyU ν β Zu Zv x| +
            |lawRemLhU ν ρ ys Vu Vv x| + |lawRemLhU ν ρ ys Zu Zv x|) := by
        have hUV_n : ∀ uu vv, |nonlinExpOnlyV ν β uu vv x| = ν⁻¹ * |nonlinExpOnlyU ν β uu vv x| := fun uu vv => by
          unfold nonlinExpOnlyV nonlinExpOnlyU
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), mul_assoc]
        have hUV_l : ∀ uu vv, |lawRemLhV ν ρ ys uu vv x| = ν⁻¹ * |lawRemLhU ν ρ ys uu vv x| := fun uu vv => by
          unfold lawRemLhV lawRemLhU; simp only [hys_β]
          rw [abs_neg]
          have heq : ν⁻¹ * profEvalE ν β x * (profF ν β x + uu x) * Real.exp (vv x) *
              (Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x + vv x)) - 1) =
              ν⁻¹ * (profEvalE ν β x * (profF ν β x + uu x) * Real.exp (vv x) *
                (Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x + vv x)) - 1)) := by ring
          rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        unfold annDiffV; simp only [hys_β]
        have h1' := abs_add_le (nonlinExpOnlyV ν β Vu Vv x - chi * nonlinExpOnlyV ν β Zu Zv x)
          (chi * (lawRemLhV ν ρ ys Vu Vv x - lawRemLhV ν ρ ys Zu Zv x))
        have h2' := abs_sub (nonlinExpOnlyV ν β Vu Vv x) (chi * nonlinExpOnlyV ν β Zu Zv x)
        have h3' := abs_sub (lawRemLhV ν ρ ys Vu Vv x) (lawRemLhV ν ρ ys Zu Zv x)
        rw [abs_mul, abs_of_nonneg hχ_cc.1] at h1' h2'
        have hm1 := mul_le_of_le_one_left (abs_nonneg (nonlinExpOnlyV ν β Zu Zv x)) hχ_cc.2
        have hm2 := mul_le_of_le_one_left (abs_nonneg (lawRemLhV ν ρ ys Vu Vv x - lawRemLhV ν ρ ys Zu Zv x)) hχ_cc.2
        have hsum_V : |annDiffV ν ρ χ F T ys x| ≤
            ν⁻¹ * (|nonlinExpOnlyU ν β Vu Vv x| + |nonlinExpOnlyU ν β Zu Zv x| +
              |lawRemLhU ν ρ ys Vu Vv x| + |lawRemLhU ν ρ ys Zu Zv x|) := by
          change |nonlinExpOnlyV ν β Vu Vv x - chi * nonlinExpOnlyV ν β Zu Zv x +
            chi * (lawRemLhV ν ρ ys Vu Vv x - lawRemLhV ν ρ ys Zu Zv x)| ≤ _
          rw [hUV_n, hUV_n] at h2'
          rw [hUV_n] at hm1
          rw [hUV_l, hUV_l] at h3'
          linarith only [h1', h2', h3', hm1, hm2]
        exact hsum_V.trans (mul_le_mul_of_nonneg_right hνinv_le2 (by positivity))
      have habs_NU : ∀ (uu vv : ℝ → ℝ), |nonlinExpOnlyU ν β uu vv x| =
          E x * |f x * (Real.exp (vv x) - 1 - vv x) + uu x * (Real.exp (vv x) - 1)| := fun uu vv => by
        unfold nonlinExpOnlyU; dsimp only [E, f]
        rw [abs_neg, abs_mul, abs_of_pos (show 0 < profEvalE ν β x from Real.exp_pos _)]
      have habs_LU : ∀ (uu vv : ℝ → ℝ), 0 ≤ f x + uu x → |lawRemLhU ν ρ ys uu vv x| =
          E x * (f x + uu x) * Real.exp (vv x) * |Real.exp (lawQB ρ B (ys.yh ν x + vv x)) - 1| := fun uu vv hfu => by
        unfold lawRemLhU; simp only [hys_β]; dsimp only [E, f, B]
        have hE_nn : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
        rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hE_nn hfu) (Real.exp_pos _).le)]
      have hexp816 : Real.exp (-(B / (8 * (ρ : ℝ)))) ≤ Real.exp (-(B / (16 * (ρ : ℝ)))) :=
        Real.exp_le_exp.mpr (by
          have : B / (16 * (ρ : ℝ)) ≤ B / (8 * (ρ : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hB0, hρ0]
          linarith only [this])
      have he26_ge1 : 1 ≤ Real.exp 26 := Real.one_le_exp (by norm_num)
      have he2526 : Real.exp 25 ≤ Real.exp 26 := Real.exp_le_exp.mpr (by norm_num)
      have hρB_ge1 : (1 : ℝ) ≤ ((ρ : ℝ) + 3) * B := by
        have : (1 : ℝ) ≤ (ρ : ℝ) + 3 := by linarith only [hρR1]
        nlinarith only [this, hB200]
      have hNV' : |nonlinExpOnlyU ν β Vu Vv x| ≤
          50 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (16 * (ρ : ℝ)))) := by
        rw [habs_NU]
        have h1' := hNV.trans (mul_le_mul_of_nonneg_left hexp816 (by positivity))
        have h2' := le_mul_of_one_le_left (by positivity : 0 ≤ 50 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B *
          Real.exp (-(B / (16 * (ρ : ℝ))))) he26_ge1
        linarith only [h1', h2']
      have hNZ' : |nonlinExpOnlyU ν β Zu Zv x| ≤
          50 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (16 * (ρ : ℝ)))) := by
        rw [habs_NU]
        have h1' := hNZ.trans (mul_le_mul_of_nonneg_left hexp816 (by positivity))
        have h2' := le_mul_of_one_le_left (by positivity : 0 ≤ 50 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B *
          Real.exp (-(B / (16 * (ρ : ℝ))))) he26_ge1
        linarith only [h1', h2']
      have hLV' : |lawRemLhU ν ρ ys Vu Vv x| ≤
          100 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (16 * (ρ : ℝ)))) := by
        rw [habs_LU _ _ hfVu_nn]
        have h1' : 100 * Real.exp 25 * (Cstar + 1) * a * P ^ 2 ≤
            100 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B := by
          have hA := mul_le_mul_of_nonneg_left he2526 (by norm_num : (0 : ℝ) ≤ 100)
          have hB := mul_le_mul hA hρB_ge1 zero_le_one (by positivity)
          have hC := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (Cstar + 1) * a * P ^ 2)
          linarith only [hC]
        exact hLV.trans (mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le)
      have hLZ' : |lawRemLhU ν ρ ys Zu Zv x| ≤
          100 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (16 * (ρ : ℝ)))) := by
        rw [habs_LU _ _ hfZu_nn]
        have h1' : 100 * Real.exp 25 * (Cstar + 1) * a * P ^ 2 ≤
            100 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B := by
          have hA := mul_le_mul_of_nonneg_left he2526 (by norm_num : (0 : ℝ) ≤ 100)
          have hB := mul_le_mul hA hρB_ge1 zero_le_one (by positivity)
          have hC := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (Cstar + 1) * a * P ^ 2)
          linarith only [hC]
        exact hLZ.trans (mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le)
      have hbase_nn : 0 ≤ Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B * Real.exp (-(B / (16 * (ρ : ℝ)))) := by positivity
      linarith only [htri_U, htri_V, hNV', hNZ', hLV', hLZ', hbase_nn]
    · have hside : x ≤ Xi ∨ 2 * Xi ≤ x := by
        by_contra h; push Not at h; exact hin ⟨h.1.le, h.2.le⟩
      rw [(hann_supp x hx hside).1, (hann_supp x hx hside).2]
      simp only [abs_zero, add_zero]
      positivity
  -- Now crush the pointwise bound below `P ^ (-C.H - H' - 2) / 4` using `hcrs`!
  set M_pt : ℝ := 10 ^ 4 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ 2 * B *
    Real.exp (-(B / (16 * (ρ : ℝ))))
  have hM_pt_nn : 0 ≤ M_pt := by positivity
  have hM_crush : M_pt * P ^ (C.H + H' + 2) ≤ 1 / 4 := by
    have hexp_B : Real.exp (-(B / (16 * (ρ : ℝ)))) ≤ Real.exp (-(cB * β ^ pExp ρ / (16 * (ρ : ℝ)))) :=
      Real.exp_le_exp.mpr (by
        have := div_le_div_of_nonneg_right hB_lo (by positivity : 0 ≤ 16 * (ρ : ℝ))
        linarith only [this])
    have hPpow : P ^ 2 * P ^ (C.H + H' + 2) ≤ P ^ (C.H + H' + 6) := by
      rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num; linarith)
    have h1' : M_pt * P ^ (C.H + H' + 2) ≤
        10 ^ 4 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a * P ^ (C.H + H' + 6) *
          (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ *
          Real.exp (-(cB * β ^ pExp ρ / (16 * (ρ : ℝ)))) := by
      have hA : P ^ 2 * B * Real.exp (-(B / (16 * (ρ : ℝ)))) * P ^ (C.H + H' + 2) ≤
          P ^ (C.H + H' + 6) * (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ *
            Real.exp (-(cB * β ^ pExp ρ / (16 * (ρ : ℝ)))) := by
        have hmul1 : (P ^ 2 * P ^ (C.H + H' + 2)) * B ≤
            P ^ (C.H + H' + 6) * (β / ((ρ : ℝ) * (C.Kminus / 2))) ^ pExp ρ :=
          mul_le_mul hPpow hB_hi hB0.le (Real.rpow_nonneg hP0.le _)
        have hmul2 := mul_le_mul hmul1 hexp_B (Real.exp_pos _).le
          (mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg (div_nonneg hβ0.le (mul_nonneg hρ0.le (half_pos C.hKminus_pos).le)) _))
        linarith only [hmul2]
      have hB' := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 10 ^ 4 * Real.exp 26 * (Cstar + 1) * ((ρ : ℝ) + 3) * a)
      linarith only [hB']
    linarith only [h1', hcrs]
  have hM_le_PH : M_pt ≤ P ^ (-H') := by
    have h1' : M_pt * P ^ H' ≤ 1 := by
      have hP_le : P ^ H' ≤ P ^ (C.H + H' + 2) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [C.hH])
      have := mul_le_mul_of_nonneg_left hP_le hM_pt_nn
      linarith only [this, hM_crush]
    rw [Real.rpow_neg hP0.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hP0 _)]
    exact h1'
  refine ⟨?_, fun x hx => (hann_pt x hx).trans hM_le_PH⟩
  -- Bound `prepFnNorm a P C.H C.Jsp C.Kin (annDiffU ...) (annDiffV ...) ≤ P ^ (-H')`
  change prepFnNorm a P C.H C.Jsp C.Kin (annDiffU ν ρ χ F T ys) (annDiffV ν ρ χ F T ys) ≤ P ^ (-H')
  unfold prepFnNorm prepNorm
  -- Term 1: `√P * √(∫ (annDiffU^2 + annDiffV^2) gw) ≤ P ^ (-H') / 2`
  have ht1 : √P * √(∫ x in Ioi (0 : ℝ),
      (annDiffU ν ρ χ F T ys x ^ 2 + annDiffV ν ρ χ F T ys x ^ 2) * gw a x) ≤ P ^ (-H') / 2 := by
    have hgw_int : IntegrableOn (fun x => M_pt ^ 2 * gw a x) (Ioi (0 : ℝ)) :=
      (integrableOn_gw ha0).const_mul (M_pt ^ 2)
    have hgw_val : ∫ x in Ioi (0 : ℝ), gw a x ≤ 1 := by
      rw [integral_gw_Ioi ha0, Real.sqrt_le_one, div_le_one (by positivity)]
      have := Real.pi_lt_four; linarith only [this, ha50]
    have hpt_sq : ∀ x ∈ Ioi (0 : ℝ),
        (annDiffU ν ρ χ F T ys x ^ 2 + annDiffV ν ρ χ F T ys x ^ 2) * gw a x ≤ M_pt ^ 2 * gw a x := fun x hx => by
      have h1' := hann_pt x hx.le
      have hsq : annDiffU ν ρ χ F T ys x ^ 2 + annDiffV ν ρ χ F T ys x ^ 2 ≤ M_pt ^ 2 := by
        have ha_nn := abs_nonneg (annDiffU ν ρ χ F T ys x)
        have hb_nn := abs_nonneg (annDiffV ν ρ χ F T ys x)
        nlinarith only [h1', sq_abs (annDiffU ν ρ χ F T ys x), sq_abs (annDiffV ν ρ χ F T ys x), ha_nn, hb_nn]
      exact mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
    have hint_le : ∫ x in Ioi (0 : ℝ),
        (annDiffU ν ρ χ F T ys x ^ 2 + annDiffV ν ρ χ F T ys x ^ 2) * gw a x ≤ M_pt ^ 2 := by
      by_cases hint : IntegrableOn (fun x =>
          (annDiffU ν ρ χ F T ys x ^ 2 + annDiffV ν ρ χ F T ys x ^ 2) * gw a x) (Ioi (0 : ℝ))
      · refine (setIntegral_mono_on hint hgw_int measurableSet_Ioi hpt_sq).trans ?_
        rw [integral_const_mul]
        exact mul_le_of_le_one_right (sq_nonneg _) hgw_val
      · rw [integral_undef hint]; exact sq_nonneg M_pt
    have hsqrt_le : √(∫ x in Ioi (0 : ℝ),
        (annDiffU ν ρ χ F T ys x ^ 2 + annDiffV ν ρ χ F T ys x ^ 2) * gw a x) ≤ M_pt :=
      (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq hM_pt_nn)
    have hsqP_le : √P ≤ P ^ (C.H + 2) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [C.hH])
    calc √P * √(∫ x in Ioi (0 : ℝ), (annDiffU ν ρ χ F T ys x ^ 2 + annDiffV ν ρ χ F T ys x ^ 2) * gw a x)
        ≤ P ^ (C.H + 2) * M_pt := mul_le_mul hsqP_le hsqrt_le (Real.sqrt_nonneg _) (Real.rpow_nonneg hP0.le _)
      _ ≤ P ^ (-H') / 2 := by
          rw [Real.rpow_neg hP0.le, ← one_div, div_div, le_div_iff₀ (by positivity)]
          have hrew : P ^ (C.H + 2) * M_pt * (P ^ H' * 2) = 2 * (M_pt * P ^ (C.H + H' + 2)) := by
            calc P ^ (C.H + 2) * M_pt * (P ^ H' * 2) = 2 * (M_pt * (P ^ (C.H + 2) * P ^ H')) := by ring
              _ = 2 * (M_pt * P ^ (C.H + H' + 2)) := by rw [← Real.rpow_add hP0]; congr 3; ring
          linarith only [hrew, hM_crush]
  -- Term 2: `sSup ((|annDiffU| + |annDiffV|) '' Icc 0 3) = 0` since `Xi ≥ 4 > 3`!
  have ht2 : sSup ((fun x => |annDiffU ν ρ χ F T ys x| + |annDiffV ν ρ χ F T ys x|) '' Icc (0 : ℝ) 3) = 0 := by
    have hzero : (fun x => |annDiffU ν ρ χ F T ys x| + |annDiffV ν ρ χ F T ys x|) '' Icc (0 : ℝ) 3 = {0} := by
      ext y; simp only [mem_image, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h0 := hann_supp x hx.1 (Or.inl (by linarith only [hx.2, hXi4]))
        rw [h0.1, h0.2]; simp
      · rintro rfl
        refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
        have h0 := hann_supp 0 le_rfl (Or.inl (by linarith only [hXi4]))
        rw [h0.1, h0.2]; simp
    rw [hzero, csSup_singleton]
  -- Term 3: `P ^ C.H * sSup (((1 + x)^(-C.Jsp) * |annDiffU x|) '' Ici ...) ≤ P ^ (-H') / 2`
  have ht3 : P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |annDiffU ν ρ χ F T ys x|) ''
      Ici (1 + (C.Kin * Real.log P - innerC0) / P)) ≤ P ^ (-H') / 2 := by
    have hcut_nn : 0 ≤ 1 + (C.Kin * Real.log P - innerC0) / P := by
      have hlogP8 : 8 ≤ Real.log P := by
        have h1' : Real.exp 8 ≤ P := by
          have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
          have : Real.exp 1 ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hP8]
        have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
      have hnum : 0 ≤ C.Kin * Real.log P - innerC0 := by
        have hKin1 : 1 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        nlinarith only [innerC0_bounds.2, hKin1, hlogP8]
      linarith only [div_nonneg hnum hP0.le]
    have hsup_le : sSup ((fun x => (1 + x) ^ (-C.Jsp) * |annDiffU ν ρ χ F T ys x|) ''
        Ici (1 + (C.Kin * Real.log P - innerC0) / P)) ≤ M_pt := by
      refine Real.sSup_le ?_ hM_pt_nn
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := hcut_nn.trans hx
      have h1x : (1 + x) ^ (-C.Jsp) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx0]) (by linarith only [C.hJsp])
      have ha_le : |annDiffU ν ρ χ F T ys x| ≤ M_pt :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans (hann_pt x hx0)
      exact (mul_le_of_le_one_left (abs_nonneg _) h1x).trans ha_le
    calc P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |annDiffU ν ρ χ F T ys x|) ''
            Ici (1 + (C.Kin * Real.log P - innerC0) / P))
        ≤ P ^ C.H * M_pt := mul_le_mul_of_nonneg_left hsup_le (Real.rpow_nonneg hP0.le _)
      _ ≤ P ^ (-H') / 2 := by
          rw [Real.rpow_neg hP0.le, ← one_div, div_div, le_div_iff₀ (by positivity)]
          have hP_le : P ^ C.H * P ^ H' ≤ P ^ (C.H + H' + 2) := by
            rw [← Real.rpow_add hP0]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
          have h1' : P ^ C.H * M_pt * (P ^ H' * 2) = 2 * (M_pt * (P ^ C.H * P ^ H')) := by ring
          have h2' := mul_le_mul_of_nonneg_left hP_le hM_pt_nn
          linarith only [h1', h2', hM_crush]
  linarith only [ht1, ht2, ht3]

/-! ### 5. Reusable Master Row Lemmas (`prepared_row_with_proj_bound` and `central_impulse_path_bound`) -/

/-- Helper: Bochner integrability of a `splitKernel` row from `AEStronglyMeasurable` + integrability
of `S.augYNorm C.M (f t)` and `‖(f t).1‖` (since `‖(W, k)‖ ≤ ‖W‖ + ‖k‖ ≤ ‖W‖ + S.augYNorm`). -/
lemma integrableOn_augSpace_of_augYNorm_and_fst {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (M : ℝ)
    {E : Set ℝ} {f : ℝ → AugSpace a}
    (hf_m : AEStronglyMeasurable f (volume.restrict E))
    (hY : IntegrableOn (fun t => S.augYNorm M (f t)) E)
    (hX : IntegrableOn (fun t => ‖(f t).1‖) E) :
    IntegrableOn f E := by
  refine (hY.add hX).mono' hf_m ?_
  filter_upwards with t
  rw [Prod.norm_def]
  have hk_le : ‖(f t).2‖ ≤ S.augYNorm M (f t) := by
    unfold FiveModeData.augYNorm R10.y0C2Norm
    have h1 := R10.y0Norm_nonneg D.ha D.prof (refP ν β) M (f t).1
    have h2 := norm_nonneg ((refP ν β : ℂ) * S.ellCLM (f t).1)
    linarith only [h1, h2]
  have hY_nn : 0 ≤ S.augYNorm M (f t) := le_trans (norm_nonneg (f t).2) hk_le
  exact max_le (le_add_of_nonneg_left hY_nn) (hk_le.trans (le_add_of_nonneg_right (norm_nonneg (f t).1)))

lemma augYNorm_nonneg_of {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (x : AugSpace a) : 0 ≤ S.augYNorm M x :=
  R10.y0C2Norm_nonneg D.ha D.prof (refP ν β) M _

lemma augYNorm_smul_le_of {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (c : ℂ) {x : AugSpace a}
    (hx : R10.pairFormDomain D.ha x.1) :
    S.augYNorm M (c • x) ≤ ‖c‖ * S.augYNorm M x := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos c hx
  rw [← Prod.smul_fst] at h1
  have h2 : ‖(c • x).2‖ = ‖c‖ * ‖x.2‖ := by rw [Prod.smul_snd, norm_smul]
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM (c • x).1‖ = ‖c‖ * ‖(refP ν β : ℂ) * S.ellCLM x.1‖ := by
    rw [Prod.smul_fst, map_smul, smul_eq_mul, mul_left_comm, norm_mul]
  linarith only [h1, h2, h3]

lemma isPrepFinite_bddAbove_1 {P J K : ℝ} {gu gv : ℝ → ℝ} (h : IsPrepFinite P J K gu gv) :
    BddAbove ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) := by
  obtain ⟨M₁, hM₁⟩ := h.1
  exact ⟨M₁, fun _ ⟨x, hx, heq⟩ => heq ▸ hM₁ x hx⟩

lemma isPrepFinite_bddAbove_2 {P J K : ℝ} {gu gv : ℝ → ℝ} (h : IsPrepFinite P J K gu gv) :
    BddAbove ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K P)) := by
  obtain ⟨M₂, hM₂⟩ := h.2
  exact ⟨M₂, fun _ ⟨x, hx, heq⟩ => heq ▸ hM₂ x hx⟩

/-- Helper: `t ↦ (R10.toLpOU as (Gu t), R10.toLpOU as (Gv t))` is `AEStronglyMeasurable` on `Icc s₀ S`
whenever `Gu, Gv` are jointly measurable with a uniform polynomial envelope `|Gu| + |Gv| ≤ M (1 + x)^m`. -/
lemma aestronglyMeasurable_toLpOU_pair_of_joint {as s₀ S M : ℝ} (has : 0 < as) (m : ℕ)
    {Gu Gv : ℝ → ℝ → ℝ}
    (hGu_m : Measurable (Function.uncurry Gu)) (hGv_m : Measurable (Function.uncurry Gv))
    (hbd : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ M * (1 + x) ^ m) :
    AEStronglyMeasurable (fun t =>
      ((R10.toLpOU as (fun x => (Gu t x : ℂ)),
        R10.toLpOU as (fun x => (Gv t x : ℂ))) : H2Space as)) (volume.restrict (Icc s₀ S)) := by
  have hcomp : ∀ (G : ℝ → ℝ → ℝ), Measurable (Function.uncurry G) →
      (∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |G t x| ≤ M * (1 + x) ^ m) →
      AEStronglyMeasurable (fun t => R10.toLpOU as (fun x => (G t x : ℂ))) (volume.restrict (Icc s₀ S)) := by
    intro G hGm hGb
    -- Expand in `hermiteBasis has`: each coordinate `t ↦ ⟨h_n, toLpOU as (G t)⟩` is measurable by Tonelli!
    have hcoord : ∀ n : ℕ, AEStronglyMeasurable
        (fun t => ((hermiteBasis has).repr (R10.toLpOU as (fun x => (G t x : ℂ))) : ℕ → ℂ) n)
        (volume.restrict (Icc s₀ S)) := fun n => by
      have hmeas_n : Measurable (fun t => ∫ x in Ioi (0 : ℝ),
          ouW as x • (conj ((hermiteBasis has n : ℝ → ℂ) x) * (G t x : ℂ))) := by
        have hhn : Measurable (hermiteBasis has n : ℝ → ℂ) := (Lp.stronglyMeasurable _).measurable
        have hprod : Measurable (fun p : ℝ × ℝ =>
            ouW as p.2 • (conj ((hermiteBasis has n : ℝ → ℂ) p.2) * (G p.1 p.2 : ℂ))) :=
          ((continuous_ouW as).measurable.comp measurable_snd).smul
            (((Complex.continuous_conj.measurable.comp (hhn.comp measurable_snd)).mul
              (Complex.continuous_ofReal.measurable.comp hGm)))
        exact (hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
      refine hmeas_n.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hGt_m : Measurable (G t) := hGm.comp (measurable_const.prodMk measurable_id)
      have hmem : MemLp (fun x => (G t x : ℂ)) 2 (ouMeasure as) :=
        memLp_ouMeasure_of_poly_bound has m hGt_m (hGb t ht)
      rw [HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def, integral_ouMeasure as]
      have hae : (R10.toLpOU as (fun x => (G t x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure as] fun x => (G t x : ℂ) := by
        rw [R10.toLpOU_eq_of_memLp hmem]; exact hmem.coeFn_toLp
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac as hae)] with x hx hxi
      rw [hx hxi, RCLike.inner_apply, mul_comm]
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (N : ℕ) t => ∑ n ∈ Finset.range N,
        ((hermiteBasis has).repr (R10.toLpOU as (fun x => (G t x : ℂ))) : ℕ → ℂ) n • hermiteBasis has n) ?_ ?_
    · intro N
      exact Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ =>
        (hcoord n).smul aestronglyMeasurable_const
    · filter_upwards with t
      have hsum := (hermiteBasis has).hasSum_repr (R10.toLpOU as (fun x => (G t x : ℂ)))
      exact hsum.tendsto_sum_nat
  exact (hcomp Gu hGu_m fun t ht x hx => by linarith only [hbd t ht x hx, abs_nonneg (Gv t x)]).prodMk
    (hcomp Gv hGv_m fun t ht x hx => by linarith only [hbd t ht x hx, abs_nonneg (Gu t x)])

/-- Scaling of `prepFnNorm` under `(c * gu, c * gv)` for `IsPrepFinite` pairs. -/
lemma prepFnNorm_smul_le {a P H J K c : ℝ} {gu gv : ℝ → ℝ}
    (hP : 0 ≤ P) (_hcut : 0 ≤ cutPoint K P) (hfin : IsPrepFinite P J K gu gv) :
    prepFnNorm a P H J K (fun x => c * gu x) (fun x => c * gv x) ≤
      |c| * prepFnNorm a P H J K gu gv := by
  unfold prepFnNorm prepNorm
  have ht1 : √P * √(∫ x in Ioi (0 : ℝ), ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
      |c| * (√P * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x)) := by
    have hfun : (fun x => ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
        fun x => c ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := by funext x; ring
    rw [hfun, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]; ring
  have ht2 : sSup ((fun x => |c * gu x| + |c * gv x|) '' Icc (0 : ℝ) 3) ≤
      |c| * sSup ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) := by
    refine csSup_le ((nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 3)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [abs_mul, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (le_csSup (isPrepFinite_bddAbove_1 hfin) ⟨x, hx, rfl⟩) (abs_nonneg c)
  have ht3 : P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |c * gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) ≤
      |c| * (P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P))) := by
    have hne : (Ici (1 + (K * Real.log P - innerC0) / P)).Nonempty := nonempty_Ici
    have hsup : sSup ((fun x => (1 + x) ^ (-J) * |c * gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) ≤
        |c| * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_csSup (isPrepFinite_bddAbove_2 hfin) ⟨x, hx, rfl⟩) (abs_nonneg c)
    have hmul := mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hP H)
    linarith only [hmul]
  linarith only [ht1, ht2, ht3]

/-- Subadditivity of `prepFnNorm` (with factor `2` from `x2Norm_add_le_two`) for `IsPrepFinite` `MemLp` pairs. -/
lemma prepFnNorm_add_le_two {a P H J K : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hP : 0 ≤ P) (hcut : 0 ≤ cutPoint K P)
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a))
    (hfin₁ : IsPrepFinite P J K u₁ v₁) (hfin₂ : IsPrepFinite P J K u₂ v₂) :
    prepFnNorm a P H J K (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      2 * (prepFnNorm a P H J K u₁ v₁ + prepFnNorm a P H J K u₂ v₂) := by
  have hx2 := x2Norm_add_le_two hu₁ hv₁ hu₂ hv₂
  unfold x2Norm at hx2
  unfold prepFnNorm prepNorm
  have ht1 : √P * √(∫ x in Ioi (0 : ℝ), ((u₁ x + u₂ x) ^ 2 + (v₁ x + v₂ x) ^ 2) * gw a x) ≤
      2 * (√P * √(∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
        √P * √(∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x)) := by
    have := mul_le_mul_of_nonneg_left hx2 (Real.sqrt_nonneg P)
    linarith only [this]
  have ht2 : sSup ((fun x => |u₁ x + u₂ x| + |v₁ x + v₂ x|) '' Icc (0 : ℝ) 3) ≤
      sSup ((fun x => |u₁ x| + |v₁ x|) '' Icc (0 : ℝ) 3) +
      sSup ((fun x => |u₂ x| + |v₂ x|) '' Icc (0 : ℝ) 3) := by
    refine csSup_le ((nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 3)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have htri := add_le_add (abs_add_le (u₁ x) (u₂ x)) (abs_add_le (v₁ x) (v₂ x))
    have h1 := le_csSup (isPrepFinite_bddAbove_1 hfin₁) ⟨x, hx, rfl⟩
    have h2 := le_csSup (isPrepFinite_bddAbove_1 hfin₂) ⟨x, hx, rfl⟩
    linarith only [htri, h1, h2]
  have ht3 : P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u₁ x + u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) ≤
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u₁ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
    have hsup : sSup ((fun x => (1 + x) ^ (-J) * |u₁ x + u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) ≤
        sSup ((fun x => (1 + x) ^ (-J) * |u₁ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) +
        sSup ((fun x => (1 + x) ^ (-J) * |u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
      refine csSup_le (nonempty_Ici.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hx0 : 0 ≤ x := hcut.trans hx
      have h1x : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg (by linarith only [hx0]) _
      have htri := mul_le_mul_of_nonneg_left (abs_add_le (u₁ x) (u₂ x)) h1x
      have h1 := le_csSup (isPrepFinite_bddAbove_2 hfin₁) ⟨x, hx, rfl⟩
      have h2 := le_csSup (isPrepFinite_bddAbove_2 hfin₂) ⟨x, hx, rfl⟩
      unfold cutPoint at h1 h2
      linarith only [htri, h1, h2]
    have := mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hP H)
    linarith only [this]
  have h2nn1 : 0 ≤ sSup ((fun x => |u₁ x| + |v₁ x|) '' Icc (0 : ℝ) 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h2nn2 : 0 ≤ sSup ((fun x => |u₂ x| + |v₂ x|) '' Icc (0 : ℝ) 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h3nn1 : 0 ≤ P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u₁ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) :=
    mul_nonneg (Real.rpow_nonneg hP H) (Real.sSup_nonneg fun _ ⟨x, hx, h⟩ =>
      h ▸ mul_nonneg (Real.rpow_nonneg (by linarith only [hcut.trans hx]) _) (abs_nonneg _))
  have h3nn2 : 0 ≤ P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u₂ x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) :=
    mul_nonneg (Real.rpow_nonneg hP H) (Real.sSup_nonneg fun _ ⟨x, hx, h⟩ =>
      h ▸ mul_nonneg (Real.rpow_nonneg (by linarith only [hcut.trans hx]) _) (abs_nonneg _))
  linarith only [ht1, ht2, ht3, h2nn1, h2nn2, h3nn1, h3nn2]

lemma prepFnNorm_neg_eq {a P H J K : ℝ} {gu gv : ℝ → ℝ} :
    prepFnNorm a P H J K (fun x => -gu x) (fun x => -gv x) = prepFnNorm a P H J K gu gv := by
  unfold prepFnNorm prepNorm
  simp only [neg_sq, abs_neg]

set_option maxHeartbeats 1200000 in
/-- **Master Lemma 1 (`prepared_row_with_proj_bound`)**: for ANY jointly measurable prepared source
`(Gu, Gv)` with `prepFnNorm ≤ N(a) * exp (c * a)` and polynomial envelope `Pt^Mexp * (1 + x)^m`,
BOTH the raw row `(Js / Jt) • Ss.splitKernel (s - t) (G_t, 0)` AND its `Q_t`-projected row
`(Js / Jt) • Ss.splitKernel (s - t) (Q_t G_t, 0)` are Bochner integrable on `Icc s₀ S` with
`𝒴`-integral `≤ Nout(as) * exp(c * as) / Ps`, `X²`-integral `≤ Nout(as) * exp(c * as)`, and
`farSet` integral `≤ Nout(as) * exp(c * as) / Ps ^ J'`. -/
theorem prepared_row_with_proj_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData)
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hCR : Need.central_row_bounds PF)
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
        refine (hHbds t ht).2 x hx |>.trans ?_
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
    refine ⟨(hG_bds t ht).1.trans (mul_le_mul_of_nonneg_right hN_le (Real.exp_pos _).le), fun x hx => ?_⟩
    refine (hG_bds t ht).2 x hx |>.trans ?_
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
        hGu_m hGv_m fun t ht x hx => (hG_bds t ht).2 x hx |>.trans (mul_le_mul_of_nonneg_right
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
          fun x hx => by linarith only [(hG_bds t ht).2 x hx, abs_nonneg (Gv t x)]
      have hGv_mem : MemLp (fun x => (Gv t x : ℂ)) 2 (ouMeasure at') :=
        memLp_ouMeasure_of_poly_bound (M := N.eval at' * Real.exp (c * at') * Pt ^ Mexp) hat0 m
          (hGv_m.comp (measurable_const.prodMk measurable_id))
          fun x hx => by linarith only [(hG_bds t ht).2 x hx, abs_nonneg (Gu t x)]
      have hx2_G : x2Norm at' (Gu t) (Gv t) ≤ N.eval at' * Real.exp (c * at') / √Pt := by
        rw [le_div_iff₀' hsqPt0]
        exact (x2Norm_le_of_prepFnNorm hPt0.le hcut_nn).trans (hG_bds t ht).1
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
      constructor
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
        have hH_add_U : Hu t = fun x => Gu t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x) := by rw [hHu_eq]; funext x; ring
        have hH_add_V : Hv t = fun x => Gv t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
            St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x) := by rw [hHv_eq]; funext x; ring
        have hfin_G1 : ∃ M₁ : ℝ, ∀ x ∈ Icc (0 : ℝ) 3, |Gu t x| + |Gv t x| ≤ M₁ := by
          have hN_nn := N.eval_nonneg hat0.le
          refine ⟨N.eval at' * Real.exp (c * at') * Pt ^ Mexp * 4 ^ m, fun x hx => ?_⟩
          exact (hG_bds t ht).2 x hx.1 |>.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) m) (by positivity))
        have hfin_G1_bdd : BddAbove ((fun x => |Gu t x| + |Gv t x|) '' Icc (0 : ℝ) 3) := by
          obtain ⟨M₁, hM₁⟩ := hfin_G1
          exact ⟨M₁, fun _ ⟨x, hx, heq⟩ => heq ▸ hM₁ x hx⟩
        have hbd_tot : 2 * (prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) +
            prepFnNorm at' Pt C.H C.Jsp C.Kin
              (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
              (fun x => -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x))) ≤ N_Q.eval at' * Real.exp (c * at') := by
          rw [hNQ_eval]
          have hnn : 0 ≤ Ncr.eval at' * (N34.eval at' + 1) * N.eval at' * Real.exp (c * at') := by
            have := Ncr.eval_nonneg hat0.le; have := N34.eval_nonneg hat0.le; have := N.eval_nonneg hat0.le; positivity
          linarith only [(hG_bds t ht).1, hprep_sum, hnn]
        rw [hH_add_U, hH_add_V]
        by_cases hbdd : ∃ M₂ : ℝ, ∀ x ≥ cutPoint C.Kin Pt, (1 + x) ^ (-C.Jsp) * |Gu t x| ≤ M₂
        · exact (prepFnNorm_add_le_two (a := at') (H := C.H) hPt0.le hcut_nn
            hGu_mem hGv_mem hsum_memU hsum_memV ⟨hfin_G1, hbdd⟩ hfin_sum).trans hbd_tot
        · -- `Gu t` unbounded on `Ici (cutPoint C.Kin Pt)` ⇒ `Hu t` also unbounded, so term 3 is `0`!
          have hnot : ¬ BddAbove ((fun x => (1 + x) ^ (-C.Jsp) *
              |Gu t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)|) '' Ici (cutPoint C.Kin Pt)) := by
            intro ⟨B1, hB1⟩
            obtain ⟨B2, hB2⟩ := hfin_sum.2
            apply hbdd
            refine ⟨B1 + B2, fun x hx => ?_⟩
            have h1 := hB1 ⟨x, hx, rfl⟩
            have h2 := hB2 x hx
            have hx0 : 0 ≤ x := hcut_nn.trans hx
            have h1x : 0 ≤ (1 + x) ^ (-C.Jsp) := Real.rpow_nonneg (by linarith only [hx0]) _
            have htri : |Gu t x| ≤
                |Gu t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                  St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)| +
                |-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                  St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)| := by
              have := abs_sub (Gu t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                  St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
                (-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                  St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x))
              simpa [add_sub_cancel_right] using this
            have hm := mul_le_mul_of_nonneg_left htri h1x
            linarith only [hm, h1, h2]
          refine le_trans ?_ hbd_tot
          unfold prepFnNorm prepNorm
          have hs3_zero : sSup ((fun x => (1 + x) ^ (-C.Jsp) *
              |Gu t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)|) ''
              Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt)) = 0 :=
            Real.sSup_of_not_bddAbove hnot
          rw [hs3_zero, mul_zero, add_zero]
          have hx2 := x2Norm_add_le_two hGu_mem hGv_mem hsum_memU hsum_memV
          unfold x2Norm at hx2
          have ht1 : √Pt * √(∫ x in Ioi (0 : ℝ),
              ((Gu t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)) ^ 2 +
               (Gv t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) ^ 2) * gw at' x) ≤
              2 * (√Pt * √(∫ x in Ioi (0 : ℝ), (Gu t x ^ 2 + Gv t x ^ 2) * gw at' x) +
                √Pt * √(∫ x in Ioi (0 : ℝ),
                  ((-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                    St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)) ^ 2 +
                   (-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
                    St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)) ^ 2) * gw at' x)) := by
            have := mul_le_mul_of_nonneg_left hx2 (Real.sqrt_nonneg Pt)
            linarith only [this]
          have ht2 : sSup ((fun x =>
              |Gu t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)| +
              |Gv t x + -(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)|) '' Icc (0 : ℝ) 3) ≤
              sSup ((fun x => |Gu t x| + |Gv t x|) '' Icc (0 : ℝ) 3) +
              sSup ((fun x => |-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)| +
                |-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)|) '' Icc (0 : ℝ) 3) := by
            refine csSup_le ((nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 3)).image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            dsimp only
            have htri := add_le_add
              (abs_add_le (Gu t x) (-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)))
              (abs_add_le (Gv t x) (-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)))
            have h1 := le_csSup hfin_G1_bdd ⟨x, hx, rfl⟩
            have h2 := le_csSup (isPrepFinite_bddAbove_1 hfin_sum) ⟨x, hx, rfl⟩
            linarith only [htri, h1, h2]
          have h2nn1 : 0 ≤ sSup ((fun x => |Gu t x| + |Gv t x|) '' Icc (0 : ℝ) 3) :=
            Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
          have h2nn2 : 0 ≤ sSup ((fun x => |-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
              St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)| +
              |-(St.psiFn .weak (Gu t) (Gv t) * St.phiV .weak x +
              St.psiFn .amp (Gu t) (Gv t) * St.phiV .amp x)|) '' Icc (0 : ℝ) 3) :=
            Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
          have h3nn1 : 0 ≤ Pt ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |Gu t x|) ''
              Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt)) :=
            mul_nonneg (Real.rpow_nonneg hPt0.le _) (Real.sSup_nonneg fun _ ⟨x, hx, h⟩ =>
              h ▸ mul_nonneg (Real.rpow_nonneg (by linarith only [hcut_nn.trans hx]) _) (abs_nonneg _))
          have h3nn2 : 0 ≤ Pt ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) *
              |-(St.psiFn .weak (Gu t) (Gv t) * St.phiU .weak x +
                St.psiFn .amp (Gu t) (Gv t) * St.phiU .amp x)|) ''
              Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt)) :=
            mul_nonneg (Real.rpow_nonneg hPt0.le _) (Real.sSup_nonneg fun _ ⟨x, hx, h⟩ =>
              h ▸ mul_nonneg (Real.rpow_nonneg (by linarith only [hcut_nn.trans hx]) _) (abs_nonneg _))
          linarith only [ht1, ht2, h2nn1, h2nn2, h3nn1, h3nn2]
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
        have hGpt := (hG_bds t ht).2 x hx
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

set_option maxHeartbeats 1000000 in
/-- **Master Lemma 2 (`central_impulse_path_bound`)**: for `i ∈ centralModes` and any measurable
scalar `α : ℝ → ℝ` with nearby bound `|α t| ≤ Anear * |s - t| ^ q` and global bound
`|α t| ≤ Cglob * (1 + max as at') ^ d * exp (D * max as at')`, the frozen central impulse row
`t ↦ ((Js / Jt * α t : ℝ) : ℂ) • Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)` is Bochner
integrable on `Icc s₀ S` with `𝒴`-integral `≤ Nout(as) * (Anear / (Ps * as^q) + Cglob / Ps^J')`
and `X²`-integral `≤ Nout(as) * (Anear / as^q + Cglob / Ps^J')`. -/
theorem central_impulse_path_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (M₀ Ng : PosPoly) (q d : ℕ) (D J' : ℝ) (hD : 0 ≤ D) (hJ' : 0 < J') :
    ∃ (Nout : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ) (s : ℝ) (hs : s ∈ Icc s₀ S) (hβs : βmin ≤ y.β s)
        (i : ModeIdx) (_hi : i ∈ centralModes) (α : ℝ → ℝ) (Anear Cglob : ℝ),
        ChartPathCtx ν ρ y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        Measurable α →
        0 ≤ Anear → 0 ≤ Cglob →
        (∀ t ∈ Icc s₀ S, |refA ν (y.β t) - refA ν (y.β s)| ≤ 1 → |α t| ≤ Anear * |s - t| ^ q) →
        (∀ t ∈ Icc s₀ S,
          let M := max (refA ν (y.β s)) (refA ν (y.β t))
          |α t| ≤ Cglob * (1 + M) ^ d * Real.exp (D * M)) →
        let as := refA ν (y.β s)
        let Ps := refP ν (y.β s)
        let Ss := PF.five (y.β s) hβs
        let Js := y.factorJ ν ρ s₀ s
        let f : ℝ → AugSpace as := fun t =>
          (((Js / y.factorJ ν ρ s₀ t * α t : ℝ)) : ℂ) •
            Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)
        IntegrableOn f (Icc s₀ S) ∧
        IntegrableOn (fun t => Ss.augYNorm C.M (f t)) (Icc s₀ S) ∧
        IntegrableOn (fun t => ‖(f t).1‖) (Icc s₀ S) ∧
        (∫ t in Icc s₀ S, Ss.augYNorm C.M (f t)) ≤
          Nout.eval as * (Anear / (Ps * as ^ q) + Cglob / Ps ^ J') ∧
        (∫ t in Icc s₀ S, ‖(f t).1‖) ≤
          Nout.eval as * (Anear / as ^ q + Cglob / Ps ^ J') := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  obtain ⟨N34, σimp, β34, Nimp, hσ_pos, hβ34_min, _, _, _, h34_m, _, _⟩ := hP34
  obtain ⟨Cv, βsp, hCv_pos, _, hsp⟩ := isSlowPathOnPow_exp PF.hν1 PF.hν2 hρ C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βJ, _, hJ_rat⟩ := factorJ_ratio_bounds PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
    (show 0 < σimp / 2 by positivity)
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ)
    (k := (Ng.deg : ℝ) + 4) (Cv := Cv) (η := σimp / 2) (D := D) (d := (d : ℝ)) (J' := J')
    (by linarith only [hp1]) (by positivity) hCv_pos (by positivity) hD (Nat.cast_nonneg d) hJ'.le
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  set Nout : PosPoly := (Nimp q).add ((PosPoly.const C_J hCJ_pos).mul (Nimp 0))
  set βstar : ℝ := max (max β34 βsp) (max (max βJ βF) (max βC (10 ^ 8)))
  have hβstar_min : βmin ≤ βstar := hβ34_min.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Nout, βstar, hβstar_min, fun y s₀ S s hs hβs i hi α Anear Cglob hctx hβ₀ hH1 hα_m hAn_nn hCg_nn hnear_bd hglob_bd => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx hH1 ht)
  set Ds := PF.coupled (y.β s) hβs
  set Ss := PF.five (y.β s) hβs
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set Js := y.factorJ ν ρ s₀ s
  have hFs := hF (y.β s) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has_pos : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hpath1 := hsp 0 y s₀ S hctx ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)) hH1
  have hrat := hJ_rat y s₀ S hctx ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀))) hH1 s hs
  have himp_q := (h34_m (y.β s) hβs ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))) i hi).2.2.2.2 q
  have himp_0 := (h34_m (y.β s) hβs ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge s hs))) i hi).2.2.2.2 0
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx (fun β hβ' => ?_) (fun t ht =>
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hsc_m : AEStronglyMeasurable (fun t => (((Js / y.factorJ ν ρ s₀ t * α t : ℝ)) : ℂ)) (volume.restrict (Icc s₀ S)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((continuousOn_const.div hcJ fun t _ => (Real.exp_pos _).ne').aestronglyMeasurable measurableSet_Icc).mul
        hα_m.aestronglyMeasurable)
  have hsk_m : AEStronglyMeasurable (fun t => Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0))
      (volume.restrict (Icc s₀ S)) :=
    aestronglyMeasurable_splitKernel_of Ss s measurableSet_Icc aestronglyMeasurable_const
  have hf_m := hsc_m.smul hsk_m
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst; exact ht (by simp [sub_eq_zero.mp hst])
  have hf_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      R10.pairFormDomain Ds.ha ((((Js / y.factorJ ν ρ s₀ t * α t : ℝ) : ℂ) •
        Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)).1) := by
    filter_upwards [hne_ae] with t hne
    exact (splitKernel_mem_pairFormDomain Ss hPhi_dom hne _).smul _
  have hf_Y_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
    (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hf_m hf_dom_ae
  have hf_X_m : AEStronglyMeasurable (fun t => ‖((((Js / y.factorJ ν ρ s₀ t * α t : ℝ) : ℂ) •
      Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0))).1‖) (volume.restrict (Icc s₀ S)) :=
    (continuous_fst.comp_aestronglyMeasurable hf_m).norm
  -- Pointwise majorants `domY` and `domX` from `nearSet` (`q`) and `farSet` (`0` + `hAbs_J`)
  let domY : ℝ → ℝ := fun t =>
    Anear * (|s - t| ^ q * Real.exp (σimp * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0))) +
    (Cglob * C_J * Ps ^ (-J')) * (Real.exp (σimp * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)))
  let domX : ℝ → ℝ := fun t =>
    Anear * (|s - t| ^ q * Real.exp (σimp * as * |s - t|) * ‖(Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)).1‖) +
    (Cglob * C_J * Ps ^ (-J')) * (Real.exp (σimp * as * |s - t|) * ‖(Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)).1‖)
  have hsc_pt : ∀ t ∈ Icc s₀ S,
      Js / y.factorJ ν ρ s₀ t * |α t| ≤
        Anear * |s - t| ^ q * Real.exp (σimp * as * |s - t|) +
        (Cglob * C_J * Ps ^ (-J')) * Real.exp (σimp * as * |s - t|) := fun t ht => by
    have hr := hrat t ht
    rcases le_or_gt |refA ν (y.β t) - as| 1 with hnear | hfar
    · have h1 := mul_le_mul hr.2.1 (hnear_bd t ht hnear) (abs_nonneg _) (Real.exp_pos _).le
      have hexp : Real.exp (σimp / 2 * as * |s - t|) ≤ Real.exp (σimp * as * |s - t|) := by
        have hnn : 0 ≤ σimp * as * |s - t| := by positivity
        exact Real.exp_le_exp.mpr (by linarith only [hnn])
      have h2 : Real.exp (σimp / 2 * as * |s - t|) * (Anear * |s - t| ^ q) ≤
          Anear * |s - t| ^ q * Real.exp (σimp * as * |s - t|) := by
        have := mul_le_mul_of_nonneg_right hexp (show 0 ≤ Anear * |s - t| ^ q by positivity)
        linarith only [this]
      have hnn : 0 ≤ (Cglob * C_J * Ps ^ (-J')) * Real.exp (σimp * as * |s - t|) := by positivity
      linarith only [h1, h2, hnn]
    · have hat50 : 50000 ≤ refA ν (y.β t) :=
        (hF (y.β t) ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))) ν hν).1
      have habs := hAbs_J hρ rfl hpath1 hs ht (by linarith only [has50]) (by linarith only [hat50]) hfar
      rw [Real.rpow_natCast] at habs
      have hexp_sp : Real.exp (σimp / 2 * as * |s - t|) =
          Real.exp (σimp * as * |s - t|) * Real.exp (-(σimp / 2 * as * |s - t|)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : Js / y.factorJ ν ρ s₀ t * |α t| ≤
          Real.exp (σimp / 2 * as * |s - t|) * (Cglob * (1 + max as (refA ν (y.β t))) ^ d *
            Real.exp (D * max as (refA ν (y.β t)))) :=
        mul_le_mul hr.2.1 (hglob_bd t ht) (abs_nonneg _) (Real.exp_pos _).le
      have h2 : Real.exp (σimp / 2 * as * |s - t|) * (Cglob * (1 + max as (refA ν (y.β t))) ^ d *
            Real.exp (D * max as (refA ν (y.β t)))) ≤
          (Cglob * C_J * Ps ^ (-J')) * Real.exp (σimp * as * |s - t|) := by
        rw [hexp_sp]
        calc Real.exp (σimp * as * |s - t|) * Real.exp (-(σimp / 2 * as * |s - t|)) *
              (Cglob * (1 + max as (refA ν (y.β t))) ^ d * Real.exp (D * max as (refA ν (y.β t))))
            = Cglob * (Real.exp (-(σimp / 2 * as * |s - t|)) * (1 + max as (refA ν (y.β t))) ^ d *
                Real.exp (D * max as (refA ν (y.β t)))) * Real.exp (σimp * as * |s - t|) := by ring
          _ ≤ Cglob * (C_J * Ps ^ (-J')) * Real.exp (σimp * as * |s - t|) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hCg_nn) (Real.exp_pos _).le
          _ = (Cglob * C_J * Ps ^ (-J')) * Real.exp (σimp * as * |s - t|) := by ring
      have hnn : 0 ≤ Anear * |s - t| ^ q * Real.exp (σimp * as * |s - t|) := by positivity
      linarith only [h1, h2, hnn]
  have hpt_Y : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      Ss.augYNorm C.M ((((Js / y.factorJ ν ρ s₀ t * α t : ℝ) : ℂ) •
        Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0))) ≤ domY t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    have hd := splitKernel_mem_pairFormDomain Ss hPhi_dom hne ((Ss.phi i : H2Space as), 0)
    have hsc := augYNorm_smul_le_of Ss C.M (((Js / y.factorJ ν ρ s₀ t * α t : ℝ)) : ℂ) hd
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hrat t ht).1] at hsc
    refine hsc.trans ((mul_le_mul_of_nonneg_right (hsc_pt t ht) (augYNorm_nonneg_of Ss C.M _)).trans_eq ?_)
    dsimp only [domY]; ring
  have hpt_X : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      ‖((((Js / y.factorJ ν ρ s₀ t * α t : ℝ) : ℂ) •
        Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0))).1‖ ≤ domX t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hrat t ht).1]
    exact (mul_le_mul_of_nonneg_right (hsc_pt t ht) (norm_nonneg _)).trans_eq (by dsimp only [domX]; ring)
  have himp0_Y : Integrable (fun τ => Real.exp (σimp * as * |τ|) *
      Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) := by
    simpa [pow_zero, one_mul] using himp_0.1
  have himp0_X : Integrable (fun τ => Real.exp (σimp * as * |τ|) *
      ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) := by
    simpa [pow_zero, one_mul] using himp_0.2.1
  have hdomY_int : Integrable domY :=
    ((himp_q.1.comp_sub_left s).const_mul Anear).add ((himp0_Y.comp_sub_left s).const_mul _)
  have hdomX_int : Integrable domX :=
    ((himp_q.2.1.comp_sub_left s).const_mul Anear).add ((himp0_X.comp_sub_left s).const_mul _)
  have hY_int : IntegrableOn (fun t => Ss.augYNorm C.M ((((Js / y.factorJ ν ρ s₀ t * α t : ℝ) : ℂ) •
      Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)))) (Icc s₀ S) :=
    hdomY_int.integrableOn.mono' hf_Y_m (hpt_Y.mono fun t ht => by
      rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]; exact ht)
  have hX_int : IntegrableOn (fun t => ‖((((Js / y.factorJ ν ρ s₀ t * α t : ℝ) : ℂ) •
      Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0))).1‖) (Icc s₀ S) :=
    hdomX_int.integrableOn.mono' hf_X_m (hpt_X.mono fun t ht => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht)
  have hf_int := integrableOn_augSpace_of_augYNorm_and_fst Ss C.M hf_m hY_int hX_int
  have hNout_eq : Nout.eval as = (Nimp q).eval as + C_J * (Nimp 0).eval as := by
    dsimp only [Nout]; simp [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  have hI_Y : (∫ t in Icc s₀ S, Ss.augYNorm C.M ((((Js / y.factorJ ν ρ s₀ t * α t : ℝ) : ℂ) •
      Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0)))) ≤
      Nout.eval as * (Anear / (Ps * as ^ q) + Cglob / Ps ^ J') := by
    have h1 := integral_mono_ae hY_int hdomY_int.integrableOn hpt_Y
    have h2 := setIntegral_le_integral (s := Icc s₀ S) hdomY_int (ae_of_all _ fun t => by
      dsimp only [domY]; exact add_nonneg (mul_nonneg hAn_nn (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q)
        (Real.exp_pos _).le) (R10.y0C2Norm_nonneg _ _ _ _ _)))
        (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (R10.y0C2Norm_nonneg _ _ _ _ _))))
    have h3 : ∫ t, domY t ≤ (Nimp q).eval as * (Anear / (Ps * as ^ q)) +
        (C_J * (Nimp 0).eval as) * (Cglob / Ps ^ J') := by
      dsimp only [domY]
      rw [integral_add ((himp_q.1.comp_sub_left s).const_mul Anear) ((himp0_Y.comp_sub_left s).const_mul _),
        integral_const_mul, integral_const_mul,
        MeasureTheory.integral_sub_left_eq_self (fun τ => |τ| ^ q * Real.exp (σimp * as * |τ|) *
          Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) volume s,
        MeasureTheory.integral_sub_left_eq_self (fun τ => Real.exp (σimp * as * |τ|) *
          Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) volume s]
      have hA : Anear * ∫ τ, |τ| ^ q * Real.exp (σimp * as * |τ|) *
          Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)) ≤
          (Nimp q).eval as * (Anear / (Ps * as ^ q)) :=
        (mul_le_mul_of_nonneg_left himp_q.2.2.1 hAn_nn).trans_eq (by ring)
      have hB : Cglob * C_J * Ps ^ (-J') * ∫ τ, Real.exp (σimp * as * |τ|) *
          Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)) ≤
          Cglob * C_J * Ps ^ (-J') * ((Nimp 0).eval as / Ps) :=
        mul_le_mul_of_nonneg_left (by simpa [pow_zero, one_mul, mul_one] using himp_0.2.2.1 :
          (∫ τ, Real.exp (σimp * as * |τ|) * Ss.augYNorm C.M (Ss.splitKernel τ ((Ss.phi i : H2Space as), 0))) ≤
            (Nimp 0).eval as / Ps) (by positivity : 0 ≤ Cglob * C_J * Ps ^ (-J'))
      have hP1 : (Nimp 0).eval as / Ps ≤ (Nimp 0).eval as :=
        div_le_self ((Nimp 0).eval_nonneg has_pos.le) (by linarith only [hPs8])
      have hB' : Cglob * C_J * Ps ^ (-J') * ((Nimp 0).eval as / Ps) ≤ (C_J * (Nimp 0).eval as) * (Cglob / Ps ^ J') := by
        refine (mul_le_mul_of_nonneg_left hP1 (by positivity : 0 ≤ Cglob * C_J * Ps ^ (-J'))).trans_eq ?_
        rw [Real.rpow_neg hPs_pos.le, div_eq_mul_inv]; ring
      exact add_le_add hA (hB.trans hB')
    rw [hNout_eq]
    have hnn1 : 0 ≤ (Nimp q).eval as * (Cglob / Ps ^ J') := by
      have := (Nimp q).eval_nonneg has_pos.le; positivity
    have hnn2 : 0 ≤ (C_J * (Nimp 0).eval as) * (Anear / (Ps * as ^ q)) := by
      have := (Nimp 0).eval_nonneg has_pos.le; positivity
    linarith only [h1, h2, h3, hnn1, hnn2]
  have hI_X : (∫ t in Icc s₀ S, ‖((((Js / y.factorJ ν ρ s₀ t * α t : ℝ) : ℂ) •
      Ss.splitKernel (s - t) ((Ss.phi i : H2Space as), 0))).1‖) ≤
      Nout.eval as * (Anear / as ^ q + Cglob / Ps ^ J') := by
    have h1 := integral_mono_ae hX_int hdomX_int.integrableOn hpt_X
    have h2 := setIntegral_le_integral (s := Icc s₀ S) hdomX_int (ae_of_all _ fun t => by
      dsimp only [domX]; exact add_nonneg (mul_nonneg hAn_nn (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q)
        (Real.exp_pos _).le) (norm_nonneg _)))
        (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))))
    have h3 : ∫ t, domX t ≤ (Nimp q).eval as * (Anear / as ^ q) +
        (C_J * (Nimp 0).eval as) * (Cglob / Ps ^ J') := by
      dsimp only [domX]
      rw [integral_add ((himp_q.2.1.comp_sub_left s).const_mul Anear) ((himp0_X.comp_sub_left s).const_mul _),
        integral_const_mul, integral_const_mul,
        MeasureTheory.integral_sub_left_eq_self (fun τ => |τ| ^ q * Real.exp (σimp * as * |τ|) *
          ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) volume s,
        MeasureTheory.integral_sub_left_eq_self (fun τ => Real.exp (σimp * as * |τ|) *
          ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) volume s]
      have hA : Anear * ∫ τ, |τ| ^ q * Real.exp (σimp * as * |τ|) *
          ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖ ≤
          (Nimp q).eval as * (Anear / as ^ q) :=
        (mul_le_mul_of_nonneg_left himp_q.2.2.2 hAn_nn).trans_eq (by ring)
      have hB : Cglob * C_J * Ps ^ (-J') * ∫ τ, Real.exp (σimp * as * |τ|) *
          ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖ ≤
          (C_J * (Nimp 0).eval as) * (Cglob / Ps ^ J') := by
        refine (mul_le_mul_of_nonneg_left (by simpa [pow_zero, one_mul, div_one] using himp_0.2.2.2 :
          (∫ τ, Real.exp (σimp * as * |τ|) * ‖(Ss.splitKernel τ ((Ss.phi i : H2Space as), 0)).1‖) ≤
            (Nimp 0).eval as) (by positivity : 0 ≤ Cglob * C_J * Ps ^ (-J'))).trans_eq ?_
        rw [Real.rpow_neg hPs_pos.le, div_eq_mul_inv]; ring
      exact add_le_add hA hB
    rw [hNout_eq]
    have hnn1 : 0 ≤ (Nimp q).eval as * (Cglob / Ps ^ J') := by
      have := (Nimp q).eval_nonneg has_pos.le; positivity
    have hnn2 : 0 ≤ (C_J * (Nimp 0).eval as) * (Anear / as ^ q) := by
      have := (Nimp 0).eval_nonneg has_pos.le; positivity
    linarith only [h1, h2, h3, hnn1, hnn2]
  exact ⟨hf_int, hY_int, hX_int, hI_Y, hI_X⟩

end ThermoBlowup.Dyn.VIIA
