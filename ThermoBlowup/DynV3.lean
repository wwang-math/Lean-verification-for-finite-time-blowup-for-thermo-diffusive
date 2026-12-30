/-
Copyright (c) 2026. All rights reserved.

# Track EV — Part V proofs (File 3): Initial spatial-derivative continuity & #4 `coldgradv5:strip`

This file proves:
1. `IsClassicalSolution.continuousOn_dSpace_Ico`: for any classical solution `(F, T)` of the
   thermo-diffusive system with `ContDiff ℝ 1` initial data `F₀, T₀`, the spatial derivatives
   `dSpace F` and `dSpace T` are jointly continuous on `Ico 0 τmax ×ˢ univ` (up to `τ = 0`).
2. Joint continuity of the reference profile `(f, f', w, w')` and parameter derivatives
   `(refSdotU, refSdotV)` on `Ici β₁ ×ˢ Icc 0 X`, deduced from `ProfileC1.cutv3_global_C1`,
   and the resulting joint continuity of `rawZu, rawZv, dSpace rawZu, dSpace rawZv, dTime rawZu,
   dTime rawZv` and their raw forcing terms on `ChartCtx` domains.
3. **#4 `coldgradv5:strip`** (`coldgradv5_strip_of : coldgradv5_strip_statement' ν ρ Kminus Kplus`),
   unconditional!
-/
import ThermoBlowup.DynV2
import ThermoBlowup.HotFuelGradient
import ThermoBlowup.ThermoDuhamel
import ThermoBlowup.DuhamelOp
import ThermoBlowup.FaFamily
import ThermoBlowup.ParamGlobal
import ThermoBlowup.ThermalShape
import ThermoBlowup.ColdTraj

open Real Set Filter Topology MeasureTheory BoundedContinuousFunction
open scoped ContDiff

namespace ThermoBlowup.Dyn.V

/-! ### 1. Joint continuity of `dSpace F, dSpace T` up to `τ = 0` -/

/-- For `T > 0` and `|z| ≥ 1`, `|∂_x G(T, z)| ≤ 8 * gaussBound T (1 / √2) z`. -/
lemma abs_heatKernelX_le_gaussBound_of_one_le {T z : ℝ} (hT : 0 < T) (hz : 1 ≤ |z|) :
    |heatKernelX T z| ≤ 8 * gaussBound T (1 / √2) z := by
  have hz2 : 1 ≤ z ^ 2 := by
    have h1 := pow_le_pow_left₀ zero_le_one hz 2
    rwa [one_pow, sq_abs] at h1
  have hz_le_sq : |z| ≤ z ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hz (abs_nonneg z)
    rwa [one_mul, ← sq, sq_abs] at h1
  have hlin : |z| / (2 * T) ≤ 8 * Real.exp (z ^ 2 / (16 * T)) := by
    have h1 : z ^ 2 / (16 * T) ≤ Real.exp (z ^ 2 / (16 * T)) := by
      linarith only [Real.add_one_le_exp (z ^ 2 / (16 * T))]
    have h2 : |z| / (2 * T) ≤ 8 * (z ^ 2 / (16 * T)) := by
      have : 8 * (z ^ 2 / (16 * T)) = z ^ 2 / (2 * T) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hz_le_sq (by positivity)
    linarith only [h1, h2]
  have htail : Real.exp (z ^ 2 / (16 * T)) * Real.exp (-z ^ 2 / (4 * T)) ≤
      Real.exp (-(1 / √2) ^ 2 / (8 * T)) * Real.exp (-(1 / (8 * T)) * z ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq2]
    have hdiff : (-(1 / 2) / (8 * T) + -(1 / (8 * T)) * z ^ 2) -
        (z ^ 2 / (16 * T) + -z ^ 2 / (4 * T)) = (z ^ 2 - 1) / (16 * T) := by
      field_simp [hT.ne']; ring
    have hnn : 0 ≤ (z ^ 2 - 1) / (16 * T) := div_nonneg (by linarith only [hz2]) (by positivity)
    linarith only [hdiff, hnn]
  rw [abs_heatKernelX T z hT]
  unfold heatKernel gaussBound
  have hsqrt_nn : 0 ≤ (√(4 * π * T))⁻¹ := by positivity
  calc |z| / (2 * T) * ((√(4 * π * T))⁻¹ * Real.exp (-z ^ 2 / (4 * T)))
      ≤ (8 * Real.exp (z ^ 2 / (16 * T))) * ((√(4 * π * T))⁻¹ * Real.exp (-z ^ 2 / (4 * T))) :=
        mul_le_mul_of_nonneg_right hlin (mul_nonneg hsqrt_nn (Real.exp_pos _).le)
    _ = 8 * (√(4 * π * T))⁻¹ * (Real.exp (z ^ 2 / (16 * T)) * Real.exp (-z ^ 2 / (4 * T))) := by ring
    _ ≤ 8 * (√(4 * π * T))⁻¹ *
        (Real.exp (-(1 / √2) ^ 2 / (8 * T)) * Real.exp (-(1 / (8 * T)) * z ^ 2)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 8 * (Real.exp (-(1 / √2) ^ 2 / (8 * T)) *
        ((√(4 * π * T))⁻¹ * Real.exp (-(1 / (8 * T)) * z ^ 2))) := by ring

/-- If `φ₂` is bounded by `M` and vanishes on `|y| ≤ |x₀| + 2`, then for `T > 0` and `|x - x₀| < 1`,
`|heatSGx T φ₂ x| ≤ 8 * √2 * M * exp(-(1 / √2)^2 / (8 * T))`. -/
lemma abs_heatSGx_tail_le {T M x₀ x : ℝ} {φ₂ : ℝ → ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hbdd : ∀ y, |φ₂ y| ≤ M)
    (hvan : ∀ y, |y| ≤ |x₀| + 2 → φ₂ y = 0) (hx : |x - x₀| < 1) :
    |heatSGx T φ₂ x| ≤ 8 * √2 * M * Real.exp (-(1 / √2) ^ 2 / (8 * T)) := by
  have hint : Integrable (fun y => (8 * M) * gaussBound T (1 / √2) (x - y)) :=
    ((integrable_gaussBound hT (1 / √2)).comp_sub_left x).const_mul (8 * M)
  have hval : ∫ y, (8 * M) * gaussBound T (1 / √2) (x - y) =
      8 * √2 * M * Real.exp (-(1 / √2) ^ 2 / (8 * T)) := by
    rw [integral_const_mul, integral_sub_left_eq_self (gaussBound T (1 / √2)) volume x,
      integral_gaussBound hT (1 / √2)]
    ring
  rw [← hval, ← Real.norm_eq_abs]
  unfold heatSGx
  refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hy : |y| ≤ |x₀| + 2
  · rw [hvan y hy, abs_zero, mul_zero]
    exact mul_nonneg (by positivity) (gaussBound_nonneg _ _ _)
  · push Not at hy
    have hdist : 1 ≤ |x - y| := by
      have hx_le : |x| ≤ |x₀| + 1 := by
        have := abs_sub_abs_le_abs_sub x x₀
        linarith only [this, hx]
      have h1 := abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm] at h1
      linarith only [h1, hy, hx_le]
    have hK := abs_heatKernelX_le_gaussBound_of_one_le hT hdist
    calc |heatKernelX T (x - y)| * |φ₂ y|
        ≤ (8 * gaussBound T (1 / √2) (x - y)) * M :=
          mul_le_mul hK (hbdd y) (abs_nonneg _) (mul_nonneg (by norm_num) (gaussBound_nonneg _ _ _))
      _ = 8 * M * gaussBound T (1 / √2) (x - y) := by ring

/-- Scalar core of `IsClassicalSolution.continuousOn_dSpace_Ico`: if `u` satisfies the Duhamel
representation on `(0, t₁]` with `C¹` bounded initial data `u₀` and bounded continuous source `src`,
then `dSpace u` is jointly continuous within `Icc 0 t₁ ×ˢ univ` at `(0, x₀)`. -/
lemma continuousWithinAt_dSpace_zero_of_duhamel
    {d t₁ M Mf : ℝ} {u src : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} (hd : 0 < d) (ht₁ : 0 < t₁)
    (hu0 : u 0 = u₀) (hC1 : ContDiff ℝ 1 u₀) (hM : ∀ y, |u₀ y| ≤ M)
    (hsrc : SourceHyp t₁ Mf src)
    (hduh : ∀ t ∈ Ioc 0 t₁, ∀ x, u t x = heatSG (d * t) u₀ x + duhOp d src t x) (x₀ : ℝ) :
    ContinuousWithinAt (Function.uncurry (dSpace u)) (Icc 0 t₁ ×ˢ univ) (0, x₀) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hMf0 : 0 ≤ Mf := hsrc.M_nonneg ht₁.le
  -- Split `u₀ = φ₁ + φ₂` using `cutoffR R` with `R = |x₀| + 2`
  set R : ℝ := |x₀| + 2
  have hR : 0 < R := by positivity
  let φ₁ : ℝ → ℝ := fun y => cutoffR R y * u₀ y
  let φ₂ : ℝ → ℝ := fun y => (1 - cutoffR R y) * u₀ y
  have hφ₁_C1 : ContDiff ℝ 1 φ₁ := (cutoffR_contDiff R 1).mul hC1
  have hφ₁_supp : HasCompactSupport φ₁ := (cutoffR_hasCompactSupport hR).mul_right
  have hφ₁'_cont : Continuous (deriv φ₁) := hφ₁_C1.continuous_deriv le_rfl
  have hφ₁'_supp : HasCompactSupport (deriv φ₁) := hφ₁_supp.deriv
  obtain ⟨M₁, hM₁_bd⟩ := hφ₁_C1.continuous.bounded_above_of_compact_support hφ₁_supp
  obtain ⟨M₂, hM₂_bd⟩ := hφ₁'_cont.bounded_above_of_compact_support hφ₁'_supp
  have hC1_φ₁ : C1Data M₁ M₂ φ₁ (deriv φ₁) :=
    { cont := hφ₁_C1.continuous
      deriv := fun y => (hφ₁_C1.differentiable one_ne_zero y).hasDerivAt
      cont' := hφ₁'_cont
      bdd := fun y => by simpa [Real.norm_eq_abs] using hM₁_bd y
      bdd' := fun y => by simpa [Real.norm_eq_abs] using hM₂_bd y }
  have hφ₂_cont : Continuous φ₂ := (continuous_const.sub (cutoffR_contDiff R 1).continuous).mul hC1.continuous
  have hφ₂_bdd : ∀ y, |φ₂ y| ≤ M := fun y => by
    have h0 := cutoffR_nonneg R y
    have h1 := cutoffR_le_one R y
    rw [abs_mul, abs_of_nonneg (by linarith only [h1])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [h0])).trans (hM y)
  have hφ₂_van : ∀ y, |y| ≤ |x₀| + 2 → φ₂ y = 0 := fun y hy => by
    simp only [φ₂, cutoffR_eq_one hR hy, sub_self, zero_mul]
  -- Compare `dSpace u` with the globally continuous function `freeEvol d (deriv φ₁)`
  have hfree_cont : Continuous (fun p : ℝ × ℝ => freeEvol d (deriv φ₁) p.1 p.2) :=
    freeEvol_continuous hd hC1_φ₁.derivCB
  -- Agreement of `deriv φ₁` and `deriv u₀` near `x₀`
  have hφ₁_eq_u₀ : ∀ x, |x - x₀| < 1 → deriv φ₁ x = deriv u₀ x := fun x hx => by
    have hev : φ₁ =ᶠ[𝓝 x] u₀ := by
      have hopen : IsOpen {y : ℝ | |y| < R} := isOpen_lt continuous_abs continuous_const
      have hmem : |x| < R := by
        have := abs_sub_abs_le_abs_sub x x₀
        linarith only [this, hx]
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp only [φ₁, cutoffR_eq_one hR hy.le, one_mul]
    exact hev.deriv_eq
  have hval0 : dSpace u 0 x₀ = freeEvol d (deriv φ₁) 0 x₀ := by
    rw [freeEvol_of_nonpos le_rfl, hφ₁_eq_u₀ x₀ (by simp)]
    simp [dSpace, hu0]
  -- Show `dSpace u p - freeEvol d (deriv φ₁) p.1 p.2 → 0` within `Icc 0 t₁ ×ˢ univ` at `(0, x₀)`
  have hdiff_tendsto : Tendsto (fun p : ℝ × ℝ => dSpace u p.1 p.2 - freeEvol d (deriv φ₁) p.1 p.2)
      (𝓝[Icc 0 t₁ ×ˢ univ] (0, x₀)) (𝓝 0) := by
    let g : ℝ → ℝ := fun t =>
      if t ≤ 0 then 0
      else 8 * √2 * M * Real.exp (-(1 / √2) ^ 2 / (8 * (d * t))) + Mf * (2 * √t / √(π * d))
    have hg_tendsto : Tendsto (fun p : ℝ × ℝ => g p.1) (𝓝[Icc 0 t₁ ×ˢ univ] (0, x₀)) (𝓝 0) := by
      have hg_nhds : Tendsto g (𝓝[Icc 0 t₁] 0) (𝓝 0) := by
        have hpos : Tendsto g (𝓝[Ioi 0] 0) (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => d * t) (𝓝[>] 0) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have := (continuous_const_mul d).tendsto 0
              simpa using this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht
              exact mul_pos hd ht
          have h2 : Tendsto (fun t : ℝ => 8 * √2 * M * Real.exp (-(1 / √2) ^ 2 / (8 * (d * t))))
              (𝓝[>] 0) (𝓝 0) := by
            have := ((tendsto_exp_neg_div (η := 1 / √2) (by positivity)).comp h1).const_mul (8 * √2 * M)
            simpa [Function.comp_apply] using this
          have h3 : Tendsto (fun t : ℝ => Mf * (2 * √t / √(π * d))) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ => Mf * (2 * √t / √(π * d))) := by fun_prop
            have := hc.tendsto 0
            simpa using this.mono_left nhdsWithin_le_nhds
          have hsum := h2.add h3
          rw [add_zero] at hsum
          refine hsum.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          simp only [g, not_le.mpr ht0, ↓reduceIte]
        have hzero : Tendsto g (𝓝[{0}] 0) (𝓝 0) := by
          have : g =ᶠ[𝓝[{0}] 0] fun _ => 0 := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            rw [mem_singleton_iff.mp ht]
            simp [g]
          exact tendsto_const_nhds.congr' this.symm
        have hsub : Icc (0 : ℝ) t₁ ⊆ ({0} : Set ℝ) ∪ Ioi 0 := by
          intro t ht
          rcases eq_or_lt_of_le ht.1 with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
        exact ((hzero.sup hpos).mono_left (by rw [← nhdsWithin_union]; exact nhdsWithin_mono 0 hsub))
      have hfst : Tendsto Prod.fst (𝓝[Icc 0 t₁ ×ˢ univ] (0, x₀)) (𝓝[Icc 0 t₁] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact hp.1
      exact hg_nhds.comp hfst
    refine squeeze_zero_norm' ?_ hg_tendsto
    have hball : {p : ℝ × ℝ | |p.2 - x₀| < 1} ∈ 𝓝 (0, x₀) :=
      (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const).mem_nhds
        (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with p hp hpx
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le hp.1.1 with ht0 | htpos
    · have hp1 : p.1 = 0 := ht0.symm
      rw [hp1, freeEvol_of_nonpos le_rfl, hφ₁_eq_u₀ p.2 hpx]
      simp only [dSpace, hu0, sub_self, abs_zero, g, le_rfl, ↓reduceIte]
    · have hdt : 0 < d * p.1 := mul_pos hd htpos
      -- Compute `dSpace u p.1 p.2` by differentiating the Duhamel formula
      have hdu : u p.1 = fun x => heatSG (d * p.1) u₀ x + duhOp d src p.1 x :=
        funext fun x => hduh p.1 ⟨htpos, hp.1.2⟩ x
      have hd_sg := hasDerivAt_heatSG_x hdt hC1.continuous.aestronglyMeasurable hM p.2
      have hd_duh := hasDerivAt_duhOp_x hd hsrc htpos.le hp.1.2 p.2
      have hd_u : dSpace u p.1 p.2 = heatSGx (d * p.1) u₀ p.2 + duhOpX d src p.1 p.2 := by
        unfold dSpace
        rw [hdu]
        exact (hd_sg.add hd_duh).deriv
      -- Split `heatSGx (d * p.1) u₀ p.2 = heatSGx (d * p.1) φ₁ p.2 + heatSGx (d * p.1) φ₂ p.2`
      have hsplit : heatSGx (d * p.1) u₀ p.2 =
          heatSGx (d * p.1) φ₁ p.2 + heatSGx (d * p.1) φ₂ p.2 := by
        unfold heatSGx
        have hint_of : ∀ (M' : ℝ) (φ : ℝ → ℝ), Continuous φ → (∀ y, |φ y| ≤ M') →
            Integrable (fun y => heatKernelX (d * p.1) (p.2 - y) * φ y) := by
          intro M' φ hφc hφb
          have hM'0 : 0 ≤ M' := le_trans (abs_nonneg _) (hφb 0)
          have hdom : Integrable (fun y => M' * (|p.2 - y| / (2 * (d * p.1)) * heatKernel (d * p.1) (p.2 - y))) :=
            ((integrable_abs_heatKernel_x hdt).comp_sub_left p.2).const_mul M'
          have hmeas : AEStronglyMeasurable (fun y => heatKernelX (d * p.1) (p.2 - y) * φ y) volume := by
            have hc1 : Continuous (fun y => heatKernelX (d * p.1) (p.2 - y)) := by
              unfold heatKernelX heatKernel; fun_prop
            exact (hc1.mul hφc).aestronglyMeasurable
          refine hdom.mono' hmeas (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_heatKernelX _ _ hdt, mul_comm M']
          exact mul_le_mul_of_nonneg_left (hφb y)
            (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (heatKernel_nonneg _ _))
        have h1 := hint_of M₁ φ₁ hC1_φ₁.cont hC1_φ₁.bdd
        have h2 := hint_of M φ₂ hφ₂_cont hφ₂_bdd
        rw [← integral_add h1 h2]
        congr 1; funext y
        simp only [φ₁, φ₂]; ring
      have hφ₁_deriv : heatSGx (d * p.1) φ₁ p.2 = freeEvol d (deriv φ₁) p.1 p.2 := by
        rw [freeEvol_of_pos htpos,
          heatSGx_eq_heatSG_deriv hdt hC1_φ₁.cont hC1_φ₁.deriv hC1_φ₁.cont'.measurable
            hC1_φ₁.bdd hC1_φ₁.bdd' p.2]
      rw [hd_u, hsplit, hφ₁_deriv, add_assoc, add_sub_cancel_left]
      simp only [g, not_le.mpr htpos, ↓reduceIte]
      have htail := abs_heatSGx_tail_le hdt hM0 hφ₂_bdd hφ₂_van hpx
      have hduh_bd := abs_duhOpX_le hd hsrc htpos.le hp.1.2 p.2
      exact (abs_add_le _ _).trans (add_le_add htail hduh_bd)
  -- Conclude `ContinuousWithinAt` by adding `freeEvol d (deriv φ₁)`
  have hsum := hdiff_tendsto.add ((hfree_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  rw [zero_add, ← hval0] at hsum
  refine hsum.congr fun p => ?_
  change dSpace u p.1 p.2 - freeEvol d (deriv φ₁) p.1 p.2 + freeEvol d (deriv φ₁) p.1 p.2 = dSpace u p.1 p.2
  ring

/-- **Joint continuity of spatial derivatives up to `τ = 0`** for any classical solution of the
thermo-diffusive system with `ContDiff ℝ 1` initial data `F₀, T₀`. -/
theorem IsClassicalSolution.continuousOn_dSpace_Ico
    {ν : ℝ} {g F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 < ν) (hg : Continuous g)
    (hF₀ : ContDiff ℝ 1 F₀) (hT₀ : ContDiff ℝ 1 T₀) :
    ContinuousOn (Function.uncurry (dSpace F)) (Ico 0 τmax ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (dSpace T)) (Ico 0 τmax ×ˢ univ) := by
  have hτmax : 0 < τmax := hsol.pos_time
  set t₁ : ℝ := τmax / 2
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₁_lt : t₁ < τmax := by change τmax / 2 < τmax; linarith only [hτmax]
  obtain ⟨M, hM⟩ := hsol.bounded t₁ ⟨ht₁_pos.le, ht₁_lt⟩
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg M
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, ht₁_pos.le⟩ 0).1
  have hsrcT : SourceHyp t₁ (M * G) (fun s y => F s y * g (T s y)) := by
    refine ⟨?_, fun s hs y => ?_⟩
    · have hsub : Icc 0 t₁ ×ˢ (univ : Set ℝ) ⊆ Ico 0 τmax ×ˢ univ :=
        prod_mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht₁_lt⟩) Subset.rfl
      exact (hsol.cont_F.mono hsub).mul (hg.comp_continuousOn (hsol.cont_T.mono hsub))
    · have hb := hM s hs y
      rw [abs_mul]
      exact mul_le_mul hb.1 (hG _ hb.2) (abs_nonneg _) hM0
  have hsrcF : SourceHyp t₁ (M * G) (fun s y => -(F s y * g (T s y))) :=
    ⟨hsrcT.cont.neg, fun s hs y => by rw [abs_neg]; exact hsrcT.bdd s hs y⟩
  have hinitF : F 0 = F₀ := funext hsol.initial_F
  have hinitT : T 0 = T₀ := funext hsol.initial_T
  have hF0_bdd : ∀ y, |F₀ y| ≤ M := fun y => by
    rw [← hsol.initial_F y]; exact (hM 0 ⟨le_rfl, ht₁_pos.le⟩ y).1
  have hT0_bdd : ∀ y, |T₀ y| ≤ M := fun y => by
    rw [← hsol.initial_T y]; exact (hM 0 ⟨le_rfl, ht₁_pos.le⟩ y).2
  have hduhF : ∀ t ∈ Ioc 0 t₁, ∀ x,
      F t x = heatSG (ν * t) F₀ x + duhOp ν (fun s y => -(F s y * g (T s y))) t x := by
    intro t ht x
    have h := hsol.fuel_duhamel_from hν hg le_rfl ht.1 (lt_of_le_of_lt ht.2 ht₁_lt) x
    simp only [sub_zero, hsol.initial_F] at h
    rw [h]
    unfold heatSG duhOp
    rw [sub_eq_add_neg]
    congr 1
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← integral_neg]
    congr 1; funext y; ring
  have hduhT : ∀ t ∈ Ioc 0 t₁, ∀ x,
      T t x = heatSG (1 * t) T₀ x + duhOp 1 (fun s y => F s y * g (T s y)) t x := by
    intro t ht x
    have h := hsol.temperature_duhamel_from hg le_rfl ht.1 (lt_of_le_of_lt ht.2 ht₁_lt) x
    simp only [sub_zero, hsol.initial_T] at h
    rw [h]
    unfold heatSG duhOp
    simp only [one_mul]
    rfl
  constructor
  · intro p hp
    rcases eq_or_lt_of_le hp.1.1 with ht0 | htpos
    · have hp_eq : p = (0, p.2) := Prod.ext ht0.symm rfl
      rw [hp_eq]
      have hcw := continuousWithinAt_dSpace_zero_of_duhamel hν ht₁_pos hinitF hF₀ hF0_bdd hsrcF hduhF p.2
      have hnhds : Icc 0 t₁ ×ˢ (univ : Set ℝ) ∈ 𝓝[Ico 0 τmax ×ˢ univ] (0, p.2) := by
        have hopen : IsOpen (Iio t₁ ×ˢ (univ : Set ℝ)) := isOpen_Iio.prod isOpen_univ
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hopen.mem_nhds ⟨ht₁_pos, mem_univ p.2⟩)] with q hq1 hq2
        exact ⟨⟨hq1.1.1, hq2.1.le⟩, mem_univ q.2⟩
      exact hcw.mono_of_mem_nhdsWithin hnhds
    · have hopen : IsOpen (Ioo 0 τmax ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
      exact (hsol.contDeriv_F.2.1.continuousAt (hopen.mem_nhds ⟨⟨htpos, hp.1.2⟩, mem_univ p.2⟩)).continuousWithinAt
  · intro p hp
    rcases eq_or_lt_of_le hp.1.1 with ht0 | htpos
    · have hp_eq : p = (0, p.2) := Prod.ext ht0.symm rfl
      rw [hp_eq]
      have hcw := continuousWithinAt_dSpace_zero_of_duhamel one_pos ht₁_pos hinitT hT₀ hT0_bdd hsrcT hduhT p.2
      have hnhds : Icc 0 t₁ ×ˢ (univ : Set ℝ) ∈ 𝓝[Ico 0 τmax ×ˢ univ] (0, p.2) := by
        have hopen : IsOpen (Iio t₁ ×ˢ (univ : Set ℝ)) := isOpen_Iio.prod isOpen_univ
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hopen.mem_nhds ⟨ht₁_pos, mem_univ p.2⟩)] with q hq1 hq2
        exact ⟨⟨hq1.1.1, hq2.1.le⟩, mem_univ q.2⟩
      exact hcw.mono_of_mem_nhdsWithin hnhds
    · have hopen : IsOpen (Ioo 0 τmax ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
      exact (hsol.contDeriv_T.2.1.continuousAt (hopen.mem_nhds ⟨⟨htpos, hp.1.2⟩, mem_univ p.2⟩)).continuousWithinAt

/-! ### 2. Joint continuity of reference profiles `(f, f', w, w', refSdotU, refSdotV)` -/

/-- Helper: if `G : ℝ → (Icc 0 X →ᵇ ℝ)` is `ContDiffOn ℝ 1` on `Ici β₁`, then
`(β, x) ↦ G β ⟨x, hx⟩` and `(β, x) ↦ (deriv G β) ⟨x, hx⟩` are jointly continuous on `Ici β₁ ×ˢ Icc 0 X`
(and `(deriv G β) ⟨x, hx⟩ = deriv (fun β' => G β' ⟨x, hx⟩) β` for `β > β₁`). -/
lemma bcfIcc_joint_continuous_and_deriv {β₁ X : ℝ} {G : ℝ → (Icc (0 : ℝ) X →ᵇ ℝ)}
    (hG : ContDiffOn ℝ 1 G (Ici β₁)) :
    ContinuousOn (fun p : ℝ × ℝ => if hx : p.2 ∈ Icc 0 X then G p.1 ⟨p.2, hx⟩ else 0)
      (Ici β₁ ×ˢ Icc 0 X) ∧
    ContinuousOn (fun p : ℝ × ℝ => if hx : p.2 ∈ Icc 0 X then (derivWithin G (Ici β₁) p.1) ⟨p.2, hx⟩ else 0)
      (Ici β₁ ×ˢ Icc 0 X) ∧
    (∀ β > β₁, ∀ x (hx : x ∈ Icc 0 X),
      (derivWithin G (Ici β₁) β) ⟨x, hx⟩ = deriv (fun β' => G β' ⟨x, hx⟩) β) := by
  have hG_cont : ContinuousOn G (Ici β₁) := hG.continuousOn
  have hG'_cont : ContinuousOn (derivWithin G (Ici β₁)) (Ici β₁) :=
    hG.continuousOn_derivWithin (uniqueDiffOn_Ici β₁) le_rfl
  -- Joint continuity of `(β, x) ↦ H β ⟨x, hx⟩` for any `H : ℝ → (Icc 0 X →ᵇ ℝ)` continuous on `Ici β₁`
  have hjoint : ∀ H : ℝ → (Icc (0 : ℝ) X →ᵇ ℝ), ContinuousOn H (Ici β₁) →
      ContinuousOn (fun p : ℝ × ℝ => if hx : p.2 ∈ Icc 0 X then H p.1 ⟨p.2, hx⟩ else 0)
        (Ici β₁ ×ˢ Icc 0 X) := by
    intro H hH p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hH_cw := Metric.continuousWithinAt_iff.mp (hH p₀.1 hp₀.1) (ε / 2) (by linarith only [hε])
    obtain ⟨δ₁, hδ₁, hHδ⟩ := hH_cw
    have hx_cw := Metric.continuousAt_iff.mp
      ((H p₀.1).continuous.continuousAt (x := ⟨p₀.2, hp₀.2⟩)) (ε / 2) (by linarith only [hε])
    obtain ⟨δ₂, hδ₂, hxδ⟩ := hx_cw
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist => ?_⟩
    simp only [hp.2, hp₀.2, ↓reduceDIte]
    have hd1 : dist p.1 p₀.1 < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hd2 : dist (⟨p.2, hp.2⟩ : Icc (0 : ℝ) X) ⟨p₀.2, hp₀.2⟩ < δ₂ := by
      change dist p.2 p₀.2 < δ₂
      exact (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have h1 : dist (H p.1 ⟨p.2, hp.2⟩) (H p₀.1 ⟨p.2, hp.2⟩) < ε / 2 := by
      have hnorm : dist (H p.1) (H p₀.1) < ε / 2 := hHδ hp.1 hd1
      exact (BoundedContinuousFunction.dist_coe_le_dist ⟨p.2, hp.2⟩).trans_lt hnorm
    have h2 : dist (H p₀.1 ⟨p.2, hp.2⟩) (H p₀.1 ⟨p₀.2, hp₀.2⟩) < ε / 2 := hxδ hd2
    exact (dist_triangle _ _ _).trans_lt (by linarith only [h1, h2])
  refine ⟨hjoint G hG_cont, hjoint (derivWithin G (Ici β₁)) hG'_cont, fun β hβ x hx => ?_⟩
  have hmem : Ici β₁ ∈ 𝓝 β := Filter.mem_of_superset (Ioi_mem_nhds hβ) Ioi_subset_Ici_self
  have hdiff : HasDerivAt G (derivWithin G (Ici β₁) β) β := by
    have hdw : HasDerivWithinAt G (derivWithin G (Ici β₁) β) (Ici β₁) β :=
      (hG.differentiableOn one_ne_zero β hβ.le).hasDerivWithinAt
    exact hdw.hasDerivAt hmem
  let ev : (Icc (0 : ℝ) X →ᵇ ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => f ⟨x, hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun f => by rw [one_mul]; exact f.norm_coe_le_norm ⟨x, hx⟩)
  have hcomp : HasDerivAt (fun β' => G β' ⟨x, hx⟩) (ev (derivWithin G (Ici β₁) β)) β :=
    ev.hasFDerivAt.comp_hasDerivAt β hdiff
  exact hcomp.deriv.symm

/-- Joint continuity of `profF, profF', profW, profW', refSdotU, refSdotV` on `Ioi β₁ ×ˢ Icc 0 X`
(and `profF, profF', profW, profW'` on `Ici β₁ ×ˢ Icc 0 X`). -/
theorem refProfile_joint_continuous :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ X ≥ (0 : ℝ),
      ContinuousOn (fun p : ℝ × ℝ => profF ν p.1 p.2) (Ici β₁ ×ˢ Icc 0 X) ∧
      ContinuousOn (fun p : ℝ × ℝ => profF' ν p.1 p.2) (Ici β₁ ×ˢ Icc 0 X) ∧
      ContinuousOn (fun p : ℝ × ℝ => profW ν p.1 p.2) (Ici β₁ ×ˢ Icc 0 X) ∧
      ContinuousOn (fun p : ℝ × ℝ => profW' ν p.1 p.2) (Ici β₁ ×ˢ Icc 0 X) ∧
      ContinuousOn (fun p : ℝ × ℝ => refSdotU ν p.1 p.2) (Ioi β₁ ×ˢ Icc 0 X) ∧
      ContinuousOn (fun p : ℝ × ℝ => refSdotV ν p.1 p.2) (Ioi β₁ ×ˢ Icc 0 X) := by
  obtain ⟨βC, hC⟩ := ProfileC1.cutv3_global_C1 canonColdFamily
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  refine ⟨max βC βsm, lt_of_lt_of_le hβsm (le_max_right _ _), fun ν hν X hX => ?_⟩
  have hCν := hC ν hν
  have hF_cd : ContDiffOn ℝ 1 (ProfileC1.refFBcfIcc canonK canonK' ν X) (Ici (max βC βsm)) :=
    (hCν.2.2.2.2.2.2.1 X hX).1.mono (Ici_subset_Ici.mpr (le_max_left _ _))
  have hF'_cd : ContDiffOn ℝ 1 (ProfileC1.refF'BcfIcc canonK canonK' ν X) (Ici (max βC βsm)) :=
    (hCν.2.2.2.2.2.2.1 X hX).2.1.mono (Ici_subset_Ici.mpr (le_max_left _ _))
  have hW_cd : ContDiffOn ℝ 1 (ProfileC1.refWBcfIcc canonK canonK' ν X) (Ici (max βC βsm)) :=
    (hCν.2.2.2.2.2.2.1 X hX).2.2.1.mono (Ici_subset_Ici.mpr (le_max_left _ _))
  have hW'_cd : ContDiffOn ℝ 1 (ProfileC1.refW'BcfIcc canonK canonK' ν X) (Ici (max βC βsm)) :=
    (hCν.2.2.2.2.2.2.1 X hX).2.2.2.mono (Ici_subset_Ici.mpr (le_max_left _ _))
  obtain ⟨hFc, hF'dc, hF_eq⟩ := bcfIcc_joint_continuous_and_deriv hF_cd
  obtain ⟨hF'c, _, _⟩ := bcfIcc_joint_continuous_and_deriv hF'_cd
  obtain ⟨hWc, hW'dc, hW_eq⟩ := bcfIcc_joint_continuous_and_deriv hW_cd
  obtain ⟨hW'c, _, _⟩ := bcfIcc_joint_continuous_and_deriv hW'_cd
  have hEval : ∀ β ≥ max βC βsm, ∀ x (hx : x ∈ Icc 0 X),
      ProfileC1.refFBcfIcc canonK canonK' ν X β ⟨x, hx⟩ = profF ν β x ∧
      ProfileC1.refF'BcfIcc canonK canonK' ν X β ⟨x, hx⟩ = profF' ν β x ∧
      ProfileC1.refWBcfIcc canonK canonK' ν X β ⟨x, hx⟩ = profW ν β x ∧
      ProfileC1.refW'BcfIcc canonK canonK' ν X β ⟨x, hx⟩ = profW' ν β x := by
    intro β hβ x hx
    have hsmβ := hsm ν hν β (le_trans (le_max_right _ _) hβ)
    have hFc0 : ContinuousOn (ProfileC1.refF canonK canonK' ν β) (Icc 0 X) :=
      hsmβ.2.1.continuous.continuousOn.congr fun y hy => (profF_eq_pc1 hy.1).symm
    have hF'c0 : ContinuousOn (ProfileC1.refF' canonK canonK' ν β) (Icc 0 X) := by
      have h1 : Continuous (deriv (profF ν β)) := hsmβ.2.1.continuous_deriv (by simp)
      refine h1.continuousOn.congr fun y hy => ?_
      have hd : deriv (profF ν β) y = profF' ν β y := (hsmβ.1 y).1.deriv
      rw [hd, profF'_eq_pc1 hy.1]
    have hWc0 : ContinuousOn (ProfileC1.refW canonK canonK' ν β) (Icc 0 X) :=
      hsmβ.2.2.continuous.continuousOn.congr fun y hy => (profW_eq_pc1 hy.1).symm
    have hW'c0 : ContinuousOn (ProfileC1.refW' canonK canonK' ν β) (Icc 0 X) := by
      have h1 : Continuous (deriv (profW ν β)) := hsmβ.2.2.continuous_deriv (by simp)
      refine h1.continuousOn.congr fun y hy => ?_
      have hd : deriv (profW ν β) y = profW' ν β y := (hsmβ.1 y).2.2.1.deriv
      rw [hd, profW'_eq_pc1 hy.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [ProfileC1.refFBcfIcc, hFc0, ↓reduceDIte]
      exact (profF_eq_pc1 hx.1).symm
    · simp only [ProfileC1.refF'BcfIcc, hF'c0, ↓reduceDIte]
      exact (profF'_eq_pc1 hx.1).symm
    · simp only [ProfileC1.refWBcfIcc, hWc0, ↓reduceDIte]
      exact (profW_eq_pc1 hx.1).symm
    · simp only [ProfileC1.refW'BcfIcc, hW'c0, ↓reduceDIte]
      exact (profW'_eq_pc1 hx.1).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hFc.congr fun p hp => by simp only [hp.2, ↓reduceDIte, (hEval p.1 hp.1 p.2 hp.2).1]
  · exact hF'c.congr fun p hp => by simp only [hp.2, ↓reduceDIte, (hEval p.1 hp.1 p.2 hp.2).2.1]
  · exact hWc.congr fun p hp => by simp only [hp.2, ↓reduceDIte, (hEval p.1 hp.1 p.2 hp.2).2.2.1]
  · exact hW'c.congr fun p hp => by simp only [hp.2, ↓reduceDIte, (hEval p.1 hp.1 p.2 hp.2).2.2.2]
  · have hsub : Ioi (max βC βsm) ×ˢ Icc 0 X ⊆ Ici (max βC βsm) ×ˢ Icc 0 X :=
      prod_mono Ioi_subset_Ici_self Subset.rfl
    refine (continuousOn_fst.mul (hF'dc.mono hsub)).congr fun p hp => ?_
    change refSdotU ν p.1 p.2 = p.1 * (if hx : p.2 ∈ Icc 0 X then
      (derivWithin (ProfileC1.refFBcfIcc canonK canonK' ν X) (Ici (max βC βsm)) p.1) ⟨p.2, hx⟩ else 0)
    simp only [hp.2, ↓reduceDIte]
    rw [hF_eq p.1 hp.1 p.2 hp.2]
    unfold refSdotU refDot
    congr 1
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hp.1] with β' hβ'
    exact ((hEval β' hβ'.le p.2 hp.2).1).symm
  · have hsub : Ioi (max βC βsm) ×ˢ Icc 0 X ⊆ Ici (max βC βsm) ×ˢ Icc 0 X :=
      prod_mono Ioi_subset_Ici_self Subset.rfl
    refine (continuousOn_fst.mul (hW'dc.mono hsub)).congr fun p hp => ?_
    change refSdotV ν p.1 p.2 = p.1 * (if hx : p.2 ∈ Icc 0 X then
      (derivWithin (ProfileC1.refWBcfIcc canonK canonK' ν X) (Ici (max βC βsm)) p.1) ⟨p.2, hx⟩ else 0)
    simp only [hp.2, ↓reduceDIte]
    rw [hW_eq p.1 hp.1 p.2 hp.2]
    unfold refSdotV refDot
    congr 1
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hp.1] with β' hβ'
    exact ((hEval β' hβ'.le p.2 hp.2).2.2.1).symm

/-! ### 3. Strip profile bounds for `E`, `E * f`, `|y_h|`, `|refFa|`, `|refSdot|` -/

/-- Uniform profile bounds on `[0, 2]` needed in the strip forcing estimate:
`E ≤ 10^4 * P^2` on `[0, ∞)` and `E * f ≤ 10^5 * (1 + a) * P^2` on `[0, 2]`, plus
`depth a 1 x ≤ P * (1 - x)` on `[0, 1]` and `P^2 * exp(-depth a 1 x) / 10^4 ≤ E x` on `[0, 1]`. -/
lemma strip_profile_bounds :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      let a := refA ν β
      let P := refP ν β
      (∀ x ≥ 0, profEvalE ν β x ≤ 10 ^ 4 * P ^ 2) ∧
      (∀ x ∈ Icc (0 : ℝ) 2, profEvalE ν β x * profF ν β x ≤ 10 ^ 5 * (1 + a) * P ^ 2) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        P ^ 2 * Real.exp (-depth a 1 x) / 10 ^ 4 ≤ profEvalE ν β x ∧
        depth a 1 x ≤ P * (1 - x)) ∧
      (∀ x ≥ 0, |refFaU ν β x| ≤ 30 * P * (1 + x) ∧ |refFaV ν β x| ≤ 30 * P * (1 + x)) ∧
      (∀ x ≥ 0,
        |refSdotV ν β x| ≤ 200 * (1 + |etaCoord P x|) ∧
        |refSdotU ν β x| ≤ 10000 * (1 + |etaCoord P x|) * profF ν β x) := by
  obtain ⟨βT, hT⟩ := thermal_shapes canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨_, _, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨βPm, hPm⟩ := param_functions canonColdFamily
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βF, hβF, hFu⟩ := profF_global_upper
  set β₁ := max (max (max βT βZ) (max βA βFa)) (max (max βPm βS) (max βF (Real.exp 10)))
  have hβ₁4 : 4 < β₁ := lt_of_lt_of_le hβS
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
  refine ⟨β₁, hβ₁4, fun ν hν β hβ => ?_⟩
  have hβ_L : max (max βT βZ) (max βA βFa) ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_R : max (max βPm βS) (max βF (Real.exp 10)) ≤ β := le_trans (le_max_right _ _) hβ
  have hβT' : βT ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_L
  have hβZ' : βZ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_L
  have hβA' : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_L
  have hβFa' : βFa ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ_L
  have hβPm' : βPm ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_R
  have hβS' : βS ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_R
  have hβF' : βF ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_R
  have hβe10 : Real.exp 10 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ_R
  obtain ⟨hy, hy0⟩ := hZ β hβZ' ν hν
  have F := hA β hβA' ν hν _ hy hy0
  obtain ⟨ha5, hT1, hT2⟩ := hT β hβT' ν hν
  have hsc := hS ν hν β hβS'
  have hFub := hFu ν hν β hβF'
  have hFaβ := (hFa β hβFa' ν hν).1
  set a := refA ν β
  set P := refP ν β
  have ha_eq : (mZero canonK canonK' β ν).2.2.2.1 = a := rfl
  have hP_eq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
  have ha0 : 0 < a := by linarith only [hsc.1]
  have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe10
  have hPpos : 0 < P := by linarith only [hβpos, hsc.2.2.2.2.2.1]
  have hE_eq : ∀ x ≥ 0, profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
    intro x hx; unfold profEvalE profW; rw [abs_of_nonneg hx]
  have hdepth_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ depth a 1 x := fun x hx => by
    rw [depth_one_eq_integral]
    exact intervalIntegral.integral_nonneg hx.2 fun y hy => by
      rw [thermalV_eq_Wd]; exact Wd_nonneg ha0.le (hx.1.trans hy.1)
  have hE_le : ∀ x ≥ 0, profEvalE ν β x ≤ 10 ^ 4 * P ^ 2 := by
    intro x hx
    rw [hE_eq x hx]
    rcases le_total x 1 with hx1 | hx1
    · have h1 := (hT1 x ⟨hx, hx1⟩).2
      rw [hP_eq, ha_eq] at h1
      have h2 : Real.exp (-depth a 1 x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hdepth_nn x ⟨hx, hx1⟩])
      have h3 : 10 ^ 4 * P ^ 2 * Real.exp (-depth a 1 x) ≤ 10 ^ 4 * P ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith only [h1, h3]
    · have h1 := (hT2 x hx1).2
      rw [hP_eq] at h1
      have hden : 1 ≤ (1 + x) ^ 2 := by nlinarith only [hx1]
      have h2 : 24 * P ^ 2 / (1 + x) ^ 2 ≤ 24 * P ^ 2 := div_le_self (by positivity) hden
      have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
      linarith only [h1, h2, hP2]
  have hEf_le : ∀ x ∈ Icc (0 : ℝ) 2, profEvalE ν β x * profF ν β x ≤ 10 ^ 5 * (1 + a) * P ^ 2 := by
    intro x hx
    have hf_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx.1]
    rcases le_or_gt x (aEll β (mZero canonK canonK' β ν)) with h1 | h1
    · -- Cold `[0, aEll]`: `E ≤ 10^4 P^2 exp(-depth(aEll)) ≤ 10^4 P^2 exp(2) β^{-6}`, `f ≤ 4 β`
      have hx1 : x ≤ 1 := h1.trans F.hℓ1.le
      have hE1 : profEvalE ν β x ≤ 10 ^ 4 * P ^ 2 * Real.exp (-depth a 1 x) := by
        rw [hE_eq x hx.1]; exact (hT1 x ⟨hx.1, hx1⟩).2
      have hd_mono : depth a 1 (aEll β (mZero canonK canonK' β ν)) ≤ depth a 1 x := by
        rw [depth_one_eq_integral, depth_one_eq_integral]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((thermalV_continuous a).intervalIntegrable x (aEll β (mZero canonK canonK' β ν)))
          ((thermalV_continuous a).intervalIntegrable (aEll β (mZero canonK canonK' β ν)) 1)
        have hnn : 0 ≤ ∫ y in x..(aEll β (mZero canonK canonK' β ν)), thermalV a y :=
          intervalIntegral.integral_nonneg h1 fun y hy => by
            rw [thermalV_eq_Wd]; exact Wd_nonneg ha0.le (hx.1.trans hy.1)
        linarith only [hsplit, hnn]
      have hed := F.edge_depth.2.1
      rw [ha_eq] at hed
      have hc0 := innerC0_bounds.1
      have hd_lo : 6 * Real.log β - 3 ≤ depth a 1 x := by
        show 6 * Real.log β - 3 ≤ depth a 1 x
        have : cutZ β = 6 * Real.log β := rfl
        linarith only [hd_mono, hed, hc0, this]
      have hexp_le : Real.exp (-depth a 1 x) ≤ Real.exp 3 * β ^ (-6 : ℝ) := by
        have hpow : β ^ (-6 : ℝ) = Real.exp (-6 * Real.log β) := by
          rw [Real.rpow_def_of_pos hβpos]; congr 1; ring
        rw [hpow, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hd_lo])
      have hf_hi : profF ν β x ≤ 4 * β := by
        have hf1 := (hFub.1 x hx.1).2
        have h1x : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
          calc (1 + x) ^ (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2]) (by norm_num)
            _ ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ = 2 := by
                rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith only [hf1, h1x, hβpos]
      have hβ_gt10 : 10 ≤ β := by
        have := Real.add_one_le_exp (10 : ℝ); linarith only [this, hβe10]
      have hsmall : 10 ^ 4 * Real.exp 3 * (4 * (β ^ (-6 : ℝ) * β)) ≤ 10 ^ 5 := by
        have hexp3 : Real.exp 3 ≤ 27 := by
          rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          have h := Real.exp_one_lt_d9
          have h0 := (Real.exp_pos 1).le
          have hsq : Real.exp 1 ^ 2 ≤ 9 := by nlinarith only [h, h0]
          nlinarith only [h, h0, hsq]
        have hβm5 : β ^ (-6 : ℝ) * β ≤ 10 ^ (-5 : ℝ) := by
          rw [← Real.rpow_add_one hβpos.ne', show (-6 : ℝ) + 1 = -5 by norm_num]
          exact Real.rpow_le_rpow_of_nonpos (by norm_num) hβ_gt10 (by norm_num)
        have h10m5 : (10 : ℝ) ^ (-5 : ℝ) = 1 / 10 ^ 5 := by
          rw [Real.rpow_neg (by norm_num), show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, one_div]
        rw [h10m5] at hβm5
        have hnn : 0 ≤ β ^ (-6 : ℝ) * β := by positivity
        nlinarith only [hexp3, hβm5, hnn]
      have hf_nn : 0 ≤ profF ν β x := (hFub.1 x hx.1).1.le
      calc profEvalE ν β x * profF ν β x
          ≤ (10 ^ 4 * P ^ 2 * (Real.exp 3 * β ^ (-6 : ℝ))) * (4 * β) :=
            mul_le_mul (hE1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))) hf_hi hf_nn (by positivity)
        _ = (10 ^ 4 * Real.exp 3 * (4 * (β ^ (-6 : ℝ) * β))) * P ^ 2 := by ring
        _ ≤ 10 ^ 5 * P ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg P)
        _ ≤ 10 ^ 5 * (1 + a) * P ^ 2 := by nlinarith only [ha0, sq_nonneg P]
    · rcases le_or_gt x (aR β (mZero canonK canonK' β ν)) with h2 | h2
      · -- Middle `(aEll, aR]`: `f ≤ 6 log β + 2 ≤ 6 a + 2`, `E ≤ 10^4 P^2`
        have hf_mid : profF ν β x ≤ 6 * a + 2 := by
          rw [hf_eq]
          have h1 := F.mid_f_le h1 h2
          show asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 6 * a + 2
          have : cutZ β = 6 * Real.log β := rfl
          linarith only [h1, this, hsc.2.1]
        have hf_nn : 0 ≤ profF ν β x := (hFub.1 x hx.1).1.le
        calc profEvalE ν β x * profF ν β x
            ≤ (10 ^ 4 * P ^ 2) * (6 * a + 2) :=
              mul_le_mul (hE_le x hx.1) hf_mid hf_nn (by positivity)
          _ ≤ 10 ^ 5 * (1 + a) * P ^ 2 := by nlinarith only [ha0, sq_nonneg P]
      · -- Hot `(aR, 2]`: `f ≤ 4 * (1 + x)^{1/4} ≤ 8`, `E ≤ 10^4 P^2`
        have hx1 : 1 ≤ x := by linarith only [h2, F.hR1]
        have hf_hot : profF ν β x ≤ 8 := by
          rw [hf_eq]
          have hfe := (F.f_envelope hx.1).2 hx1
          have h1x : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
            calc (1 + x) ^ (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2]) (by norm_num)
              _ ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = 2 := by
                  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                    ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [hfe, h1x]
        have hf_nn : 0 ≤ profF ν β x := (hFub.1 x hx.1).1.le
        calc profEvalE ν β x * profF ν β x
            ≤ (10 ^ 4 * P ^ 2) * 8 :=
              mul_le_mul (hE_le x hx.1) hf_hot hf_nn (by positivity)
          _ ≤ 10 ^ 5 * (1 + a) * P ^ 2 := by nlinarith only [ha0, sq_nonneg P]
  have hColdE : ∀ x ∈ Icc (0 : ℝ) 1,
      P ^ 2 * Real.exp (-depth a 1 x) / 10 ^ 4 ≤ profEvalE ν β x ∧ depth a 1 x ≤ P * (1 - x) := by
    intro x hx
    refine ⟨by rw [hE_eq x hx.1]; exact (hT1 x hx).1, ?_⟩
    rw [depth_one_eq_integral]
    have h1 := intervalIntegral.integral_mono_on hx.2
      ((thermalV_continuous a).intervalIntegrable x 1) (intervalIntegrable_const (μ := volume) (c := P))
      fun y hy => by
        rw [thermalV_eq_Wd]
        have hW1 : Wd a 1 = P := Wd_one ha0
        rw [← hW1]
        exact Wd_mono ha0.le (hx.1.trans hy.1) hy.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith only [h1]
  have hFa_bd : ∀ x ≥ 0, |refFaU ν β x| ≤ 30 * P * (1 + x) ∧ |refFaV ν β x| ≤ 30 * P * (1 + x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hFaβ x hx
    constructor
    · unfold refFaU profF'
      rw [ite_eq_left_iff.mpr (fun h => absurd hx h), abs_neg]
      exact h1
    · unfold refFaV profW'
      rw [ite_eq_left_iff.mpr (fun h => absurd hx h),
        show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
        -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
      exact h2
  have hSdot_bd : ∀ x ≥ 0,
      |refSdotV ν β x| ≤ 200 * (1 + |etaCoord P x|) ∧
      |refSdotU ν β x| ≤ 10000 * (1 + |etaCoord P x|) * profF ν β x := by
    intro x hx
    obtain ⟨wd, fd, _, hdW, hdF, _, hbw, hbf, _⟩ := hPm β hβPm' ν hν x hx
    rw [hP_eq] at hbw hbf
    have hW_eq : (fun β' => profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profW; rw [abs_of_nonneg hx]
    have hF_eq : (fun β' => profF ν β' x) = fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profF; rw [abs_of_nonneg hx]
    constructor
    · unfold refSdotV refDot
      rw [hW_eq, hdW.deriv]
      have hmax : max 0 (-(etaCoord P x)) ≤ |etaCoord P x| :=
        max_le (abs_nonneg _) (neg_le_abs _)
      change |β * wd| ≤ 200 * (1 + |etaCoord P x|)
      unfold etaCoord at hmax ⊢
      exact hbw.trans (by linarith only [hmax])
    · unfold refSdotU refDot
      rw [hF_eq, hdF.deriv]
      have hf_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        unfold profF; rw [abs_of_nonneg hx]
      rw [hf_eq]
      exact hbf
  exact ⟨hE_le, hEf_le, hColdE, hFa_bd, hSdot_bd⟩

/-- Elementary bound `|exp z - 1| ≤ 8 * |z|` and `exp z ≤ 8` for `|z| ≤ 2`. -/
lemma exp_bounds_of_abs_le_two {z : ℝ} (hz : |z| ≤ 2) :
    Real.exp z ≤ 8 ∧ |Real.exp z - 1| ≤ 8 * |z| := by
  have hexp2 : Real.exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    nlinarith only [h, h0]
  have h1 : Real.exp z ≤ 8 := (Real.exp_le_exp.mpr (abs_le.mp hz).2).trans hexp2
  have h2 : |Real.exp z - 1| ≤ 8 * |z| := by
    have hmv := (convex_uIcc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp) (C := 8)
      (fun r _ => (Real.hasDerivAt_exp r).hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos r)]
        have hr2 : r ≤ 2 := by
          rw [mem_uIcc] at hr
          rcases hr with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith only [h, (abs_le.mp hz).2]
        exact (Real.exp_le_exp.mpr hr2).trans hexp2)
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using hmv
  exact ⟨h1, h2⟩

/-! ### 4. Proof of #4 `coldgradv5:strip` (`coldgradv5_strip_statement'`) -/

private noncomputable def clampedAEff (ν : ℝ) (y : ChartTraj) (s₀ s₁ t : ℝ) : ℝ :=
  y.aEffWithin ν s₀ s₁ (max s₀ (min s₁ t))

private noncomputable def rawHu (ν : ℝ) (ρ : ℕ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ t z : ℝ) : ℝ :=
  (y.state t).eps ν ρ * (y.state t).rawZu ν ρ F z +
  (y.state t).speedE ν ρ * (profF ν (y.β t) z - refSdotU ν (y.β t) z) +
  2 * (y.state t).mu ν * (y.state t).b * profF ν (y.β t) z +
  y.cVelWithin ν s₀ s₁ t * refFaU ν (y.β t) z -
  rawReactRem ν ρ F T (y.state t) z

private noncomputable def rawHv (ν : ℝ) (ρ : ℕ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ t z : ℝ) : ℝ :=
  (y.state t).eps ν ρ * (y.state t).rawZv ν ρ T z +
  y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) z +
  (y.state t).eps ν ρ * (y.state t).yh ν z -
  (y.state t).speedE ν ρ * refSdotV ν (y.β t) z +
  ν⁻¹ * rawReactRem ν ρ F T (y.state t) z

private noncomputable def rawU (ν : ℝ) (ρ : ℕ) (F : ℝ → ℝ → ℝ) (y : ChartTraj) (t z : ℝ) : ℝ :=
  (y.state t).rawZu ν ρ F z

private noncomputable def rawV (ν : ℝ) (ρ : ℕ) (T : ℝ → ℝ → ℝ) (y : ChartTraj) (t z : ℝ) : ℝ :=
  (y.state t).rawZv ν ρ T z

/-- Packaged continuity of all chart-level quantities along `Icc s₀ s₁`. -/
private structure StripChartCont (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (s₀ s₁ : ℝ) : Prop where
  β_cont : ContinuousOn y.β (Icc s₀ s₁)
  K_cont : ContinuousOn y.K (Icc s₀ s₁)
  τ_cont : ContinuousOn y.τ (Icc s₀ s₁)
  h_cont : ContinuousOn y.h (Icc s₀ s₁)
  h'_cont : ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Icc s₀ s₁)
  refA_cont : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁)
  refMu_cont : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ s₁)
  q_cont : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁)
  B_cont : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁)
  Θ_cont : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁)
  calW_cont : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁)
  calWdot_cont : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ s₁)
  A_st_cont : ContinuousOn (fun t => (y.state t).A) (Icc s₀ s₁)
  b_st_cont : ContinuousOn (fun t => (y.state t).b) (Icc s₀ s₁)
  lam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁)
  cVel_cont : ContinuousOn (y.cVelWithin ν s₀ s₁) (Icc s₀ s₁)
  speedE_cont : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁)
  eps_cont : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁)
  A_cont : Continuous (clampedAEff ν y s₀ s₁)
  A_eq : ∀ t ∈ Icc s₀ s₁, clampedAEff ν y s₀ s₁ t = y.aEffWithin ν s₀ s₁ t

/-- Step 1 of PDE regularity: continuity of all chart-level functions on `Icc s₀ s₁`. -/
private lemma strip_chart_cont {ν : ℝ} {ρ : ℕ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) :
    ∃ βc : ℝ, 1 < βc ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        (∀ t ∈ Icc s₀ s₁, βc ≤ y.β t) →
        StripChartCont ν ρ y s₀ s₁ := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith only [hρ2]
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  refine ⟨max βS (Real.exp 10), lt_of_lt_of_le (by linarith only [hβS]) (le_max_left _ _),
    fun F₀ T₀ F T τmax y s₀ s₁ hctx hβ_all => ?_⟩
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht => (le_max_left _ _).trans (hβ_all t ht)
  have hβe10_all : ∀ t ∈ Icc s₀ s₁, Real.exp 10 ≤ y.β t := fun t ht => (le_max_right _ _).trans (hβ_all t ht)
  have hβ_cont : ContinuousOn y.β (Icc s₀ s₁) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
  have hK_cont : ContinuousOn y.K (Icc s₀ s₁) := fun t ht => (hctx.deriv_K t ht).continuousWithinAt
  have hτ_cont : ContinuousOn y.τ (Icc s₀ s₁) := fun t ht => (hctx.deriv_τ t ht).continuousWithinAt
  have hh_cont : ContinuousOn y.h (Icc s₀ s₁) := hctx.contDiff_h.continuousOn
  have hh'_cont : ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Icc s₀ s₁) :=
    hctx.contDiff_h.continuousOn_derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁) le_rfl
  have hrefA_cont : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_cont t ht)
  have hrefMu_cont : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_cont t ht)
  have hq_cont : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁) :=
    hβ_cont.div hK_cont (fun t ht => (hctx.K_pos t ht).ne')
  have hquot : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
    hβ_cont.div (continuousOn_const.mul hK_cont) (fun t ht => (mul_pos hρ0 (hctx.K_pos t ht)).ne')
  have hB_cont : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) :=
    hquot.rpow_const fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht))
      (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hΘ_cont : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁) :=
    hquot.rpow_const fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht))
      (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hcalW_cont : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
    intro t ht
    have hβpos : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
    have hlogβ : 10 ≤ Real.log (y.β t) := by
      rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) (hβe10_all t ht)
    have h1 : ContinuousAt calW (y.β t) := by
      unfold calW
      have hlog : ContinuousAt Real.log (y.β t) := Real.continuousAt_log hβpos.ne'
      have hll : ContinuousAt (fun b => Real.log (Real.log b)) (y.β t) :=
        (Real.continuousAt_log (by linarith only [hlogβ] : (0 : ℝ) < Real.log (y.β t)).ne').comp hlog
      exact (continuousAt_const.mul hlog).add (continuousAt_const.mul hll)
    exact h1.comp_continuousWithinAt (hβ_cont t ht)
  have hcalWdot_cont : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ s₁) := by
    intro t ht
    have hβpos : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
    have hlogβ : 10 ≤ Real.log (y.β t) := by
      rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) (hβe10_all t ht)
    have h1 : ContinuousAt calWdot (y.β t) := by
      unfold calWdot
      exact continuousAt_const.add (continuousAt_const.div (Real.continuousAt_log hβpos.ne')
        (by linarith only [hlogβ] : (0 : ℝ) < Real.log (y.β t)).ne')
    exact h1.comp_continuousWithinAt (hβ_cont t ht)
  have hA_st_cont : ContinuousOn (fun t => (y.state t).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh_cont)
  have hb_st_cont : ContinuousOn (fun t => (y.state t).b) (Icc s₀ s₁) :=
    (hA_st_cont.sub continuousOn_const).div_const 2
  have hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) := by
    have : (fun t => (y.state t).lam ρ) = fun t => Real.exp ((calW (y.β t) - (y.state t).B ρ) / 2 + y.h t) := rfl
    rw [this]
    exact Real.continuous_exp.comp_continuousOn (((hcalW_cont.sub hB_cont).div_const 2).add hh_cont)
  have hcVel_cont : ContinuousOn (y.cVelWithin ν s₀ s₁) (Icc s₀ s₁) := by
    have : y.cVelWithin ν s₀ s₁ = fun t => 2 * refA ν (y.β t) * (y.state t).b - derivWithin y.h (Icc s₀ s₁) t := rfl
    rw [this]
    exact ((continuousOn_const.mul hrefA_cont).mul hb_st_cont).sub hh'_cont
  have haEff_cont : ContinuousOn (y.aEffWithin ν s₀ s₁) (Icc s₀ s₁) := hrefA_cont.add hcVel_cont
  have hspeedE_cont : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) := by
    have : (fun t => (y.state t).speedE ν ρ) = fun t =>
        (y.state t).A * (2 * refA ν (y.β t) - pExp ρ * (y.state t).B ρ * refMu ν (y.β t)) /
          (pExp ρ * (y.state t).B ρ - calWdot (y.β t)) := rfl
    rw [this]
    exact (hA_st_cont.mul ((continuousOn_const.mul hrefA_cont).sub
      ((continuousOn_const.mul hB_cont).mul hrefMu_cont))).div
      ((continuousOn_const.mul hB_cont).sub hcalWdot_cont)
      fun t ht => sub_ne_zero.mpr (hctx.denom_pos t ht).ne'
  have heps_cont : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) :=
    hspeedE_cont.add (hA_st_cont.mul hrefMu_cont)
  let clampI : ℝ → ℝ := fun t => max s₀ (min s₁ t)
  have hclamp_cont : Continuous clampI := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t, clampI t ∈ Icc s₀ s₁ := fun t =>
    ⟨le_max_left _ _, max_le hctx.s₀_lt_s₁.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc s₀ s₁, clampI t = t := fun t ht => by
    simp only [clampI, min_eq_right ht.2, max_eq_right ht.1]
  have hA_cont : Continuous (clampedAEff ν y s₀ s₁) := haEff_cont.comp_continuous hclamp_cont hclamp_mem
  have hA_eq : ∀ t ∈ Icc s₀ s₁, clampedAEff ν y s₀ s₁ t = y.aEffWithin ν s₀ s₁ t := fun t ht => by
    unfold clampedAEff; exact congrArg (y.aEffWithin ν s₀ s₁) (hclamp_eq t ht)
  exact ⟨hβ_cont, hK_cont, hτ_cont, hh_cont, hh'_cont, hrefA_cont, hrefMu_cont, hq_cont, hB_cont,
    hΘ_cont, hcalW_cont, hcalWdot_cont, hA_st_cont, hb_st_cont, hlam_cont, hcVel_cont, hspeedE_cont,
    heps_cont, hA_cont, hA_eq⟩

/-- Step 2 of PDE regularity: continuity and spatial/temporal derivatives of `rawU, rawV`. -/
private lemma strip_uv_reg {ν : ℝ} {ρ : ℕ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) :
    ∃ βu : ℝ, 1 < βu ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) (lo hi : ℝ → ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        (∀ t ∈ Icc s₀ s₁, βu ≤ y.β t) →
        StripChartCont ν ρ y s₀ s₁ →
        ContinuousOn (Function.uncurry (rawU ν ρ F y)) (Icc s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (rawV ν ρ T y)) (Icc s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (dSpace (rawU ν ρ F y))) (Icc s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (dSpace (rawV ν ρ T y))) (Icc s₀ s₁ ×ˢ Icc 0 2) ∧
        (∀ t ∈ Icc s₀ s₁, ∀ z,
          HasDerivAt (rawU ν ρ F y t) ((y.state t).q * ν * (y.state t).lam ρ *
            dSpace F (y.τ t) ((y.state t).lam ρ * z) - profF' ν (y.β t) z) z ∧
          HasDerivAt (rawV ν ρ T y t) ((y.state t).q * (y.state t).lam ρ *
            dSpace T (y.τ t) ((y.state t).lam ρ * z) - profW' ν (y.β t) z) z) ∧
        (∀ t ∈ Ioc s₀ s₁,
          ContDiffOn ℝ 2 (rawU ν ρ F y t) (Ioo (lo t) (hi t)) ∧
          ContDiffOn ℝ 2 (rawV ν ρ T y t) (Ioo (lo t) (hi t))) ∧
        (∀ t ∈ Ioo s₀ s₁, ∀ z,
          HasDerivAt (fun t' => rawU ν ρ F y t' z)
            (ν * dSpace2 (rawU ν ρ F y) t z - clampedAEff ν y s₀ s₁ t * z * dSpace (rawU ν ρ F y) t z +
              rawHu ν ρ F T y s₀ s₁ t z) t ∧
          HasDerivAt (fun t' => rawV ν ρ T y t' z)
            (dSpace2 (rawV ν ρ T y) t z - clampedAEff ν y s₀ s₁ t * z * dSpace (rawV ν ρ T y) t z +
              rawHv ν ρ F T y s₀ s₁ t z) t) := by
  have hνpos : 0 < ν := by linarith only [hν.1]
  obtain ⟨βraw, hβraw, hraw⟩ := coldtraj_raw_of_chartCtx
  obtain ⟨βJ, hβJ, hJoint⟩ := refProfile_joint_continuous
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  refine ⟨max (max βraw (βJ + 1)) βsm,
    lt_of_lt_of_le hβraw ((le_max_left _ _).trans (le_max_left _ _)),
    fun F₀ T₀ F T τmax y s₀ s₁ lo hi hctx hF₀_C1 hT₀_C1 hβ_all hcc => ?_⟩
  have hβraw_all : ∀ t ∈ Icc s₀ s₁, βraw ≤ y.β t := fun t ht =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hβ_all t ht)
  have hβJ_all : ∀ t ∈ Icc s₀ s₁, βJ < y.β t := fun t ht => by
    have h1 : βJ + 1 ≤ y.β t := ((le_max_right _ _).trans (le_max_left _ _)).trans (hβ_all t ht)
    linarith only [h1]
  have hβsm_all : ∀ t ∈ Icc s₀ s₁, βsm ≤ y.β t := fun t ht => (le_max_right _ _).trans (hβ_all t ht)
  have hexpPow_cont : Continuous (expPow ρ) := by unfold expPow; fun_prop
  obtain ⟨hdF_cont, hdT_cont⟩ :=
    IsClassicalSolution.continuousOn_dSpace_Ico hctx.sol hνpos hexpPow_cont hF₀_C1 hT₀_C1
  have hfst_cc : MapsTo Prod.fst (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 2) (Icc s₀ s₁) := fun _ hp => hp.1
  have hmap_phys : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) (Icc s₀ s₁ ×ˢ Icc 0 2) :=
    (hcc.τ_cont.comp continuousOn_fst hfst_cc).prodMk
      ((hcc.lam_cont.comp continuousOn_fst hfst_cc).mul continuousOn_snd)
  have hmap_phys_mem : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc s₀ s₁ ×ˢ Icc 0 2) (Ico 0 τmax ×ˢ univ) := fun p hp => ⟨hctx.τ_mem p.1 hp.1, mem_univ _⟩
  have hF_comp := hctx.sol.cont_F.comp hmap_phys hmap_phys_mem
  have hT_comp := hctx.sol.cont_T.comp hmap_phys hmap_phys_mem
  have hdF_comp := hdF_cont.comp hmap_phys hmap_phys_mem
  have hdT_comp := hdT_cont.comp hmap_phys hmap_phys_mem
  obtain ⟨hJF, hJF', hJW, hJW', _, _⟩ := hJoint ν hν 2 (by norm_num)
  have hmap_β : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s₁ ×ˢ Icc 0 2) :=
    (hcc.β_cont.comp continuousOn_fst hfst_cc).prodMk continuousOn_snd
  have hmap_β_mem : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s₁ ×ˢ Icc 0 2) (Ici βJ ×ˢ Icc 0 2) :=
    fun p hp => ⟨(hβJ_all p.1 hp.1).le, hp.2⟩
  have hprofF_comp := hJF.comp hmap_β hmap_β_mem
  have hprofF'_comp := hJF'.comp hmap_β hmap_β_mem
  have hprofW_comp := hJW.comp hmap_β hmap_β_mem
  have hprofW'_comp := hJW'.comp hmap_β hmap_β_mem
  have hu_cont : ContinuousOn (Function.uncurry (rawU ν ρ F y)) (Icc s₀ s₁ ×ˢ Icc 0 2) := by
    have : Function.uncurry (rawU ν ρ F y) = fun p : ℝ × ℝ =>
        (y.state p.1).q * ν * F (y.τ p.1) ((y.state p.1).lam ρ * p.2) - profF ν (y.β p.1) p.2 := rfl
    rw [this]
    exact (((hcc.q_cont.comp continuousOn_fst hfst_cc).mul continuousOn_const).mul hF_comp).sub hprofF_comp
  have hv_cont : ContinuousOn (Function.uncurry (rawV ν ρ T y)) (Icc s₀ s₁ ×ˢ Icc 0 2) := by
    have : Function.uncurry (rawV ν ρ T y) = fun p : ℝ × ℝ =>
        (y.state p.1).q * (T (y.τ p.1) ((y.state p.1).lam ρ * p.2) - (y.state p.1).Theta ρ) -
        profW ν (y.β p.1) p.2 + (calW (y.β p.1) + 2 * y.h p.1) := rfl
    rw [this]
    exact ((((hcc.q_cont.comp continuousOn_fst hfst_cc).mul
      (hT_comp.sub (hcc.Θ_cont.comp continuousOn_fst hfst_cc))).sub hprofW_comp).add
      ((hcc.calW_cont.comp continuousOn_fst hfst_cc).add
        (continuousOn_const.mul (hcc.h_cont.comp continuousOn_fst hfst_cc))))
  have hdSpace_uv : ∀ t ∈ Icc s₀ s₁, ∀ z,
      HasDerivAt (rawU ν ρ F y t) ((y.state t).q * ν * (y.state t).lam ρ *
        dSpace F (y.τ t) ((y.state t).lam ρ * z) - profF' ν (y.β t) z) z ∧
      HasDerivAt (rawV ν ρ T y t) ((y.state t).q * (y.state t).lam ρ *
        dSpace T (y.τ t) ((y.state t).lam ρ * z) - profW' ν (y.β t) z) z := by
    intro t ht z
    have hlin : HasDerivAt (fun w => (y.state t).lam ρ * w) ((y.state t).lam ρ) z := by
      simpa using (hasDerivAt_id' z).const_mul ((y.state t).lam ρ)
    constructor
    · have hF_diff : HasDerivAt (F (y.τ t)) (dSpace F (y.τ t) ((y.state t).lam ρ * z)) ((y.state t).lam ρ * z) := by
        rcases eq_or_lt_of_le (hctx.τ_mem t ht).1 with hτ0 | hτpos
        · have hFeq : F (y.τ t) = F₀ := by rw [← hτ0]; exact funext hctx.sol.initial_F
          unfold dSpace; rw [hFeq]; exact (hF₀_C1.differentiable one_ne_zero _).hasDerivAt
        · exact ((hctx.sol.contDiffSpace_F (y.τ t) ⟨hτpos, (hctx.τ_mem t ht).2⟩).differentiable
            (by norm_num) _).hasDerivAt
      exact (((hF_diff.comp z hlin).const_mul ((y.state t).q * ν)).sub
        ((hsm ν hν (y.β t) (hβsm_all t ht)).1 z).1).congr_deriv (by ring)
    · have hT_diff : HasDerivAt (T (y.τ t)) (dSpace T (y.τ t) ((y.state t).lam ρ * z)) ((y.state t).lam ρ * z) := by
        rcases eq_or_lt_of_le (hctx.τ_mem t ht).1 with hτ0 | hτpos
        · have hTeq : T (y.τ t) = T₀ := by rw [← hτ0]; exact funext hctx.sol.initial_T
          unfold dSpace; rw [hTeq]; exact (hT₀_C1.differentiable one_ne_zero _).hasDerivAt
        · exact ((hctx.sol.contDiffSpace_T (y.τ t) ⟨hτpos, (hctx.τ_mem t ht).2⟩).differentiable
            (by norm_num) _).hasDerivAt
      exact (((((hT_diff.comp z hlin).sub_const ((y.state t).Theta ρ)).const_mul (y.state t).q).sub
        ((hsm ν hν (y.β t) (hβsm_all t ht)).1 z).2.2.1).add_const (y.state t).Wh).congr_deriv (by ring)
  have hdu_cont : ContinuousOn (Function.uncurry (dSpace (rawU ν ρ F y))) (Icc s₀ s₁ ×ˢ Icc 0 2) :=
    (((((hcc.q_cont.comp continuousOn_fst hfst_cc).mul continuousOn_const).mul
      (hcc.lam_cont.comp continuousOn_fst hfst_cc)).mul hdF_comp).sub hprofF'_comp).congr
      fun p hp => (hdSpace_uv p.1 hp.1 p.2).1.deriv
  have hdv_cont : ContinuousOn (Function.uncurry (dSpace (rawV ν ρ T y))) (Icc s₀ s₁ ×ˢ Icc 0 2) :=
    ((((hcc.q_cont.comp continuousOn_fst hfst_cc).mul
      (hcc.lam_cont.comp continuousOn_fst hfst_cc)).mul hdT_comp).sub hprofW'_comp).congr
      fun p hp => (hdSpace_uv p.1 hp.1 p.2).2.deriv
  have hτ_pos_Ioc : ∀ t ∈ Ioc s₀ s₁, y.τ t ∈ Ioo 0 τmax := fun t ht => by
    have hτs₀ : 0 ≤ y.τ s₀ := (hctx.τ_mem s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).1
    have hτlt : y.τ s₀ < y.τ t := by
      have hstr := strictMonoOn_of_deriv_pos (convex_Icc s₀ t)
        (hcc.τ_cont.mono (Icc_subset_Icc_right ht.2))
        (fun r hr => by
          rw [interior_Icc] at hr
          rw [(hctx.hasDerivAt_τ ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩).deriv]
          exact sq_pos_of_pos (Real.exp_pos _))
      exact hstr ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    exact ⟨lt_of_le_of_lt hτs₀ hτlt, (hctx.τ_mem t ⟨ht.1.le, ht.2⟩).2⟩
  have huv_C2 : ∀ t ∈ Ioc s₀ s₁,
      ContDiffOn ℝ 2 (rawU ν ρ F y t) (Ioo (lo t) (hi t)) ∧
      ContDiffOn ℝ 2 (rawV ν ρ T y t) (Ioo (lo t) (hi t)) := by
    intro t ht
    have ht_cc : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2⟩
    refine ⟨?_, ?_⟩
    · have hF2 := hctx.sol.contDiffSpace_F (y.τ t) (hτ_pos_Ioc t ht)
      have hp2 : ContDiff ℝ 2 (profF ν (y.β t)) := (hsm ν hν (y.β t) (hβsm_all t ht_cc)).2.1.of_le (by simp)
      exact ((contDiff_const.mul (hF2.comp (contDiff_const.mul contDiff_id))).sub hp2).contDiffOn
    · have hT2 := hctx.sol.contDiffSpace_T (y.τ t) (hτ_pos_Ioc t ht)
      have hp2 : ContDiff ℝ 2 (profW ν (y.β t)) := (hsm ν hν (y.β t) (hβsm_all t ht_cc)).2.2.of_le (by simp)
      exact (((contDiff_const.mul ((hT2.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).sub hp2).add
        contDiff_const).contDiffOn
  have huv_pde : ∀ t ∈ Ioo s₀ s₁, ∀ z,
      HasDerivAt (fun t' => rawU ν ρ F y t' z)
        (ν * dSpace2 (rawU ν ρ F y) t z - clampedAEff ν y s₀ s₁ t * z * dSpace (rawU ν ρ F y) t z +
          rawHu ν ρ F T y s₀ s₁ t z) t ∧
      HasDerivAt (fun t' => rawV ν ρ T y t' z)
        (dSpace2 (rawV ν ρ T y) t z - clampedAEff ν y s₀ s₁ t * z * dSpace (rawV ν ρ T y) t z +
          rawHv ν ρ F T y s₀ s₁ t z) t := by
    intro t ht z
    have hr := hraw hν hρ hctx t ht (hβraw_all t (Ioo_subset_Icc_self ht)) z
    rw [hcc.A_eq t (Ioo_subset_Icc_self ht)]
    exact ⟨hr.2.1.2.2.congr_deriv (by unfold dSpace2 dSpace rawHu rawU; ring),
           hr.2.2.1.2.2.congr_deriv (by unfold dSpace2 dSpace rawHv rawV; ring)⟩
  exact ⟨hu_cont, hv_cont, hdu_cont, hdv_cont, hdSpace_uv, huv_C2, huv_pde⟩

/-- Step 3 of PDE regularity: joint continuity of `rawHu, rawHv` on `Ioo s₀ s₁ ×ˢ Icc 0 2`. -/
private lemma strip_forcing_cont {ν : ℝ} {ρ : ℕ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) :
    ∃ βf : ℝ, 1 < βf ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        (∀ t ∈ Icc s₀ s₁, βf ≤ y.β t) →
        StripChartCont ν ρ y s₀ s₁ →
        ContinuousOn (Function.uncurry (rawU ν ρ F y)) (Icc s₀ s₁ ×ˢ Icc 0 2) →
        ContinuousOn (Function.uncurry (rawV ν ρ T y)) (Icc s₀ s₁ ×ˢ Icc 0 2) →
        ContinuousOn (Function.uncurry (rawHu ν ρ F T y s₀ s₁)) (Ioo s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (rawHv ν ρ F T y s₀ s₁)) (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith only [hρ2]
  obtain ⟨βJ, hβJ, hJoint⟩ := refProfile_joint_continuous
  refine ⟨max (βJ + 1) 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun F₀ T₀ F T τmax y s₀ s₁ hctx hβ_all hcc hu_cont hv_cont => ?_⟩
  have hβJ_all : ∀ t ∈ Icc s₀ s₁, βJ < y.β t := fun t ht => by
    have h1 : βJ + 1 ≤ y.β t := (le_max_left _ _).trans (hβ_all t ht)
    linarith only [h1]
  have hfst_cc : MapsTo Prod.fst (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 2) (Icc s₀ s₁) := fun _ hp => hp.1
  have hsubO : Ioo s₀ s₁ ×ˢ Icc (0 : ℝ) 2 ⊆ Icc s₀ s₁ ×ˢ Icc 0 2 := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hfst : MapsTo Prod.fst (Ioo s₀ s₁ ×ˢ Icc (0 : ℝ) 2) (Icc s₀ s₁) := fun _ hp => Ioo_subset_Icc_self hp.1
  obtain ⟨hJF, hJF', hJW, hJW', hJSU, hJSV⟩ := hJoint ν hν 2 (by norm_num)
  have hmap_β : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s₁ ×ˢ Icc 0 2) :=
    (hcc.β_cont.comp continuousOn_fst hfst_cc).prodMk continuousOn_snd
  have hmap_β_mem : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s₁ ×ˢ Icc 0 2) (Ici βJ ×ˢ Icc 0 2) :=
    fun p hp => ⟨(hβJ_all p.1 hp.1).le, hp.2⟩
  have hmap_β_memO : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Ioo s₀ s₁ ×ˢ Icc 0 2) (Ioi βJ ×ˢ Icc 0 2) :=
    fun p hp => ⟨hβJ_all p.1 (Ioo_subset_Icc_self hp.1), hp.2⟩
  have hprofF_c := (hJF.comp hmap_β hmap_β_mem).mono hsubO
  have hprofF'_c := (hJF'.comp hmap_β hmap_β_mem).mono hsubO
  have hprofW_c := (hJW.comp hmap_β hmap_β_mem).mono hsubO
  have hprofW'_c := (hJW'.comp hmap_β hmap_β_mem).mono hsubO
  have hSdotU_c := hJSU.comp (hmap_β.mono hsubO) hmap_β_memO
  have hSdotV_c := hJSV.comp (hmap_β.mono hsubO) hmap_β_memO
  have hyh_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2) (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
    hprofW_c.sub ((hcc.calW_cont.comp continuousOn_fst hfst).add
      (continuousOn_const.mul (hcc.h_cont.comp continuousOn_fst hfst)))
  have hB_c := hcc.B_cont.comp continuousOn_fst hfst
  have hRe_cont : ContinuousOn (fun p : ℝ × ℝ => rawReactRem ν ρ F T (y.state p.1) p.2) (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
    have hlaw_c : ContinuousOn (fun p : ℝ × ℝ =>
        lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + rawV ν ρ T y p.1 p.2))
        (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
      unfold lawQB
      have harg : ContinuousOn (fun p : ℝ × ℝ =>
          1 + ((y.state p.1).yh ν p.2 + rawV ν ρ T y p.1 p.2) / ((ρ : ℝ) * (y.state p.1).B ρ))
          (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
        continuousOn_const.add
          ((hyh_c.add (hv_cont.mono hsubO)).div (continuousOn_const.mul hB_c) fun p hp =>
            (mul_pos hρ0 (B_pos_of_pos hρ (lt_trans zero_lt_one (hctx.β_gt_one p.1 (Ioo_subset_Icc_self hp.1)))
              (hctx.K_pos p.1 (Ioo_subset_Icc_self hp.1)))).ne')
      exact (hB_c.mul ((harg.pow ρ).sub continuousOn_const)).sub (hyh_c.add (hv_cont.mono hsubO))
    unfold rawReactRem profEvalE
    exact (Real.continuous_exp.comp_continuousOn hprofW_c).mul
      (((hprofF_c.add (hu_cont.mono hsubO)).mul
        (Real.continuous_exp.comp_continuousOn ((hv_cont.mono hsubO).add hlaw_c))).sub hprofF_c)
  have hHu_cont : ContinuousOn (Function.uncurry (rawHu ν ρ F T y s₀ s₁)) (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
    have hFaU_c : ContinuousOn (fun p : ℝ × ℝ => refFaU ν (y.β p.1) p.2) (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
      (continuousOn_snd.mul hprofF'_c).neg
    exact (((((hcc.eps_cont.comp continuousOn_fst hfst).mul (hu_cont.mono hsubO)).add
      ((hcc.speedE_cont.comp continuousOn_fst hfst).mul (hprofF_c.sub hSdotU_c))).add
      (((continuousOn_const.mul (hcc.refMu_cont.comp continuousOn_fst hfst)).mul
        (hcc.b_st_cont.comp continuousOn_fst hfst)).mul hprofF_c)).add
      ((hcc.cVel_cont.comp continuousOn_fst hfst).mul hFaU_c)).sub hRe_cont
  have hHv_cont : ContinuousOn (Function.uncurry (rawHv ν ρ F T y s₀ s₁)) (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
    have hFaV_c : ContinuousOn (fun p : ℝ × ℝ => refFaV ν (y.β p.1) p.2) (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
      (continuousOn_snd.mul hprofW'_c).neg.sub continuousOn_const
    exact (((((hcc.eps_cont.comp continuousOn_fst hfst).mul (hv_cont.mono hsubO)).add
      ((hcc.cVel_cont.comp continuousOn_fst hfst).mul hFaV_c)).add
      ((hcc.eps_cont.comp continuousOn_fst hfst).mul hyh_c)).sub
      ((hcc.speedE_cont.comp continuousOn_fst hfst).mul hSdotV_c)).add
      (continuousOn_const.mul hRe_cont)
  exact ⟨hHu_cont, hHv_cont⟩

/-- Step 4 of PDE regularity: joint continuity of `dTime (rawU), dTime (rawV)` on `Ioo s₀ s₁ ×ˢ Icc 0 2`. -/
private lemma strip_dtime_cont {ν : ℝ} {ρ : ℕ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ βdt : ℝ, 1 < βdt ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        (∀ t ∈ Icc s₀ s₁, βdt ≤ y.β t) →
        StripChartCont ν ρ y s₀ s₁ →
        ContinuousOn (Function.uncurry (dSpace (rawU ν ρ F y))) (Icc s₀ s₁ ×ˢ Icc 0 2) →
        ContinuousOn (Function.uncurry (dSpace (rawV ν ρ T y))) (Icc s₀ s₁ ×ˢ Icc 0 2) →
        (∀ t ∈ Icc s₀ s₁, ∀ z,
          HasDerivAt (rawU ν ρ F y t) ((y.state t).q * ν * (y.state t).lam ρ *
            dSpace F (y.τ t) ((y.state t).lam ρ * z) - profF' ν (y.β t) z) z ∧
          HasDerivAt (rawV ν ρ T y t) ((y.state t).q * (y.state t).lam ρ *
            dSpace T (y.τ t) ((y.state t).lam ρ * z) - profW' ν (y.β t) z) z) →
        (∀ t ∈ Ioo s₀ s₁, ∀ z,
          HasDerivAt (fun t' => rawU ν ρ F y t' z)
            (ν * dSpace2 (rawU ν ρ F y) t z - clampedAEff ν y s₀ s₁ t * z * dSpace (rawU ν ρ F y) t z +
              rawHu ν ρ F T y s₀ s₁ t z) t ∧
          HasDerivAt (fun t' => rawV ν ρ T y t' z)
            (dSpace2 (rawV ν ρ T y) t z - clampedAEff ν y s₀ s₁ t * z * dSpace (rawV ν ρ T y) t z +
              rawHv ν ρ F T y s₀ s₁ t z) t) →
        ContinuousOn (Function.uncurry (rawHu ν ρ F T y s₀ s₁)) (Ioo s₀ s₁ ×ˢ Icc 0 2) →
        ContinuousOn (Function.uncurry (rawHv ν ρ F T y s₀ s₁)) (Ioo s₀ s₁ ×ˢ Icc 0 2) →
        ContinuousOn (Function.uncurry (dTime (rawU ν ρ F y))) (Ioo s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (dTime (rawV ν ρ T y))) (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
  have hνpos : 0 < ν := by linarith only [hν.1]
  obtain ⟨βJ, hβJ, hJoint⟩ := refProfile_joint_continuous
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  refine ⟨max (βJ + 1) βsm, lt_of_lt_of_le hβsm (le_max_right _ _),
    fun F₀ T₀ F T τmax y s₀ s₁ hctx hβ_all hcc hdu_cont hdv_cont hdSpace_uv huv_pde hHu_cont hHv_cont => ?_⟩
  have hβJ_all : ∀ t ∈ Icc s₀ s₁, βJ < y.β t := fun t ht => by
    have h1 : βJ + 1 ≤ y.β t := (le_max_left _ _).trans (hβ_all t ht)
    linarith only [h1]
  have hβsm_all : ∀ t ∈ Icc s₀ s₁, βsm ≤ y.β t := fun t ht => (le_max_right _ _).trans (hβ_all t ht)
  have hfst_cc : MapsTo Prod.fst (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 2) (Icc s₀ s₁) := fun _ hp => hp.1
  have hsubO : Ioo s₀ s₁ ×ˢ Icc (0 : ℝ) 2 ⊆ Icc s₀ s₁ ×ˢ Icc 0 2 := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hfst : MapsTo Prod.fst (Ioo s₀ s₁ ×ˢ Icc (0 : ℝ) 2) (Icc s₀ s₁) := fun _ hp => Ioo_subset_Icc_self hp.1
  have hmap_phys : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
    ((hcc.τ_cont.comp continuousOn_fst hfst).prodMk
      ((hcc.lam_cont.comp continuousOn_fst hfst).mul continuousOn_snd))
  obtain ⟨hJF, hJF', hJW, hJW', _, _⟩ := hJoint ν hν 2 (by norm_num)
  have hmap_β : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
    (hcc.β_cont.comp continuousOn_fst hfst).prodMk continuousOn_snd
  have hmap_β_mem : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Ioo s₀ s₁ ×ˢ Icc 0 2) (Ici βJ ×ˢ Icc 0 2) :=
    fun p hp => ⟨(hβJ_all p.1 (Ioo_subset_Icc_self hp.1)).le, hp.2⟩
  have hprofF_c := hJF.comp hmap_β hmap_β_mem
  have hprofF'_c := hJF'.comp hmap_β hmap_β_mem
  have hprofW_c := hJW.comp hmap_β hmap_β_mem
  have hprofW'_c := hJW'.comp hmap_β hmap_β_mem
  have hd2u_cont : ContinuousOn (Function.uncurry (dSpace2 (rawU ν ρ F y))) (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
    have hF2_comp := hctx.sol.contDeriv_F.2.2.comp hmap_phys fun p hp => ⟨hctx.τ_mem_Ioo hp.1, mem_univ _⟩
    have hprofF''_c : ContinuousOn (fun p : ℝ × ℝ =>
        (refA ν (y.β p.1) * p.2 * profF' ν (y.β p.1) p.2 -
          (refMu ν (y.β p.1) - Real.exp (profW ν (y.β p.1) p.2)) * profF ν (y.β p.1) p.2) / ν)
        (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
      ((((hcc.refA_cont.comp continuousOn_fst hfst).mul continuousOn_snd).mul hprofF'_c).sub
        (((hcc.refMu_cont.comp continuousOn_fst hfst).sub
          (Real.continuous_exp.comp_continuousOn hprofW_c)).mul hprofF_c)).div_const ν
    have htot : ContinuousOn (fun p : ℝ × ℝ =>
        (y.state p.1).q * ν * (y.state p.1).lam ρ ^ 2 * dSpace2 F (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
        (refA ν (y.β p.1) * p.2 * profF' ν (y.β p.1) p.2 -
          (refMu ν (y.β p.1) - Real.exp (profW ν (y.β p.1) p.2)) * profF ν (y.β p.1) p.2) / ν)
        (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
      ((((hcc.q_cont.comp continuousOn_fst hfst).mul continuousOn_const).mul
        ((hcc.lam_cont.comp continuousOn_fst hfst).pow 2)).mul hF2_comp).sub hprofF''_c
    refine htot.congr fun p hp => ?_
    have ht_cc := Ioo_subset_Icc_self hp.1
    have hdu_fun : deriv (rawU ν ρ F y p.1) = fun z =>
        (y.state p.1).q * ν * (y.state p.1).lam ρ * dSpace F (y.τ p.1) ((y.state p.1).lam ρ * z) -
        profF' ν (y.β p.1) z := funext fun z => (hdSpace_uv p.1 ht_cc z).1.deriv
    have hdF_d : HasDerivAt (dSpace F (y.τ p.1))
        (dSpace2 F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) ((y.state p.1).lam ρ * p.2) := by
      have hC2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (F (y.τ p.1)) :=
        hctx.sol.contDiffSpace_F (y.τ p.1) (hctx.τ_mem_Ioo hp.1)
      exact ((contDiff_succ_iff_deriv.mp hC2).2.2.differentiable one_ne_zero _).hasDerivAt
    have hlin : HasDerivAt (fun w => (y.state p.1).lam ρ * w) ((y.state p.1).lam ρ) p.2 := by
      simpa using (hasDerivAt_id' p.2).const_mul ((y.state p.1).lam ρ)
    have hode := (hsm ν hν (y.β p.1) (hβsm_all p.1 ht_cc)).1 p.2
    have hcomp : HasDerivAt (fun z =>
        (y.state p.1).q * ν * (y.state p.1).lam ρ * dSpace F (y.τ p.1) ((y.state p.1).lam ρ * z) -
        profF' ν (y.β p.1) z) _ p.2 :=
      ((hdF_d.comp p.2 hlin).const_mul ((y.state p.1).q * ν * (y.state p.1).lam ρ)).sub hode.2.1
    dsimp only [Function.uncurry]; change deriv (deriv (rawU ν ρ F y p.1)) p.2 = _
    rw [hdu_fun, hcomp.deriv]; unfold dSpace2; field_simp [hνpos.ne']
  have hd2v_cont : ContinuousOn (Function.uncurry (dSpace2 (rawV ν ρ T y))) (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
    have hT2_comp := hctx.sol.contDeriv_T.2.2.comp hmap_phys fun p hp => ⟨hctx.τ_mem_Ioo hp.1, mem_univ _⟩
    have hprofW''_c : ContinuousOn (fun p : ℝ × ℝ =>
        refA ν (y.β p.1) * p.2 * profW' ν (y.β p.1) p.2 -
          (1 / ν) * Real.exp (profW ν (y.β p.1) p.2) * profF ν (y.β p.1) p.2 +
          2 * refA ν (y.β p.1))
        (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
      ((((hcc.refA_cont.comp continuousOn_fst hfst).mul continuousOn_snd).mul hprofW'_c).sub
        ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hprofW_c)).mul hprofF_c)).add
        (continuousOn_const.mul (hcc.refA_cont.comp continuousOn_fst hfst))
    have htot : ContinuousOn (fun p : ℝ × ℝ =>
        (y.state p.1).q * (y.state p.1).lam ρ ^ 2 * dSpace2 T (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
        (refA ν (y.β p.1) * p.2 * profW' ν (y.β p.1) p.2 -
          (1 / ν) * Real.exp (profW ν (y.β p.1) p.2) * profF ν (y.β p.1) p.2 +
          2 * refA ν (y.β p.1)))
        (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
      (((hcc.q_cont.comp continuousOn_fst hfst).mul
        ((hcc.lam_cont.comp continuousOn_fst hfst).pow 2)).mul hT2_comp).sub hprofW''_c
    refine htot.congr fun p hp => ?_
    have ht_cc := Ioo_subset_Icc_self hp.1
    have hdv_fun : deriv (rawV ν ρ T y p.1) = fun z =>
        (y.state p.1).q * (y.state p.1).lam ρ * dSpace T (y.τ p.1) ((y.state p.1).lam ρ * z) -
        profW' ν (y.β p.1) z := funext fun z => (hdSpace_uv p.1 ht_cc z).2.deriv
    have hdT_d : HasDerivAt (dSpace T (y.τ p.1))
        (dSpace2 T (y.τ p.1) ((y.state p.1).lam ρ * p.2)) ((y.state p.1).lam ρ * p.2) := by
      have hC2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (T (y.τ p.1)) :=
        hctx.sol.contDiffSpace_T (y.τ p.1) (hctx.τ_mem_Ioo hp.1)
      exact ((contDiff_succ_iff_deriv.mp hC2).2.2.differentiable one_ne_zero _).hasDerivAt
    have hlin : HasDerivAt (fun w => (y.state p.1).lam ρ * w) ((y.state p.1).lam ρ) p.2 := by
      simpa using (hasDerivAt_id' p.2).const_mul ((y.state p.1).lam ρ)
    have hode := (hsm ν hν (y.β p.1) (hβsm_all p.1 ht_cc)).1 p.2
    have hcomp : HasDerivAt (fun z =>
        (y.state p.1).q * (y.state p.1).lam ρ * dSpace T (y.τ p.1) ((y.state p.1).lam ρ * z) -
        profW' ν (y.β p.1) z) _ p.2 :=
      ((hdT_d.comp p.2 hlin).const_mul ((y.state p.1).q * (y.state p.1).lam ρ)).sub hode.2.2.2
    dsimp only [Function.uncurry]; change deriv (deriv (rawV ν ρ T y p.1)) p.2 = _
    rw [hdv_fun, hcomp.deriv]; unfold dSpace2; ring
  have hdtu_cont : ContinuousOn (Function.uncurry (dTime (rawU ν ρ F y))) (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
    (((continuousOn_const.mul hd2u_cont).sub
      (((hcc.A_cont.comp continuous_fst).continuousOn.mul continuousOn_snd).mul
        (hdu_cont.mono hsubO))).add hHu_cont).congr fun p hp => (huv_pde p.1 hp.1 p.2).1.deriv
  have hdtv_cont : ContinuousOn (Function.uncurry (dTime (rawV ν ρ T y))) (Ioo s₀ s₁ ×ˢ Icc 0 2) :=
    ((hd2v_cont.sub
      (((hcc.A_cont.comp continuous_fst).continuousOn.mul continuousOn_snd).mul
        (hdv_cont.mono hsubO))).add hHv_cont).congr fun p hp => (huv_pde p.1 hp.1 p.2).2.deriv
  exact ⟨hdtu_cont, hdtv_cont⟩

/-- Combined PDE regularity wrapper assembling the 4 focused lemmas above. -/
private lemma strip_pde_regularity {ν : ℝ} {ρ : ℕ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) :
    ∃ βreg : ℝ, 1 < βreg ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) (lo hi : ℝ → ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        (∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t) →
        Continuous (clampedAEff ν y s₀ s₁) ∧
        (∀ t ∈ Icc s₀ s₁, clampedAEff ν y s₀ s₁ t = y.aEffWithin ν s₀ s₁ t) ∧
        ContinuousOn (Function.uncurry (rawU ν ρ F y)) (Icc s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (rawV ν ρ T y)) (Icc s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (dSpace (rawU ν ρ F y))) (Icc s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (dSpace (rawV ν ρ T y))) (Icc s₀ s₁ ×ˢ Icc 0 2) ∧
        (∀ t ∈ Icc s₀ s₁, ∀ z,
          HasDerivAt (rawU ν ρ F y t) (deriv (rawU ν ρ F y t) z) z ∧
          HasDerivAt (rawV ν ρ T y t) (deriv (rawV ν ρ T y t) z) z) ∧
        (∀ t ∈ Ioc s₀ s₁,
          ContDiffOn ℝ 2 (rawU ν ρ F y t) (Ioo (lo t) (hi t)) ∧
          ContDiffOn ℝ 2 (rawV ν ρ T y t) (Ioo (lo t) (hi t))) ∧
        (∀ t ∈ Ioo s₀ s₁, ∀ z,
          HasDerivAt (fun t' => rawU ν ρ F y t' z)
            (ν * dSpace2 (rawU ν ρ F y) t z - clampedAEff ν y s₀ s₁ t * z * dSpace (rawU ν ρ F y) t z +
              rawHu ν ρ F T y s₀ s₁ t z) t ∧
          HasDerivAt (fun t' => rawV ν ρ T y t' z)
            (dSpace2 (rawV ν ρ T y) t z - clampedAEff ν y s₀ s₁ t * z * dSpace (rawV ν ρ T y) t z +
              rawHv ν ρ F T y s₀ s₁ t z) t) ∧
        ContinuousOn (Function.uncurry (rawHu ν ρ F T y s₀ s₁)) (Ioo s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (rawHv ν ρ F T y s₀ s₁)) (Ioo s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (dTime (rawU ν ρ F y))) (Ioo s₀ s₁ ×ˢ Icc 0 2) ∧
        ContinuousOn (Function.uncurry (dTime (rawV ν ρ T y))) (Ioo s₀ s₁ ×ˢ Icc 0 2) := by
  obtain ⟨βc, hβc, hc⟩ := strip_chart_cont hν hρ
  obtain ⟨βu, hβu, hu⟩ := strip_uv_reg hν hρ
  obtain ⟨βf, hβf, hf⟩ := strip_forcing_cont hν hρ
  obtain ⟨βdt, hβdt, hdt⟩ := strip_dtime_cont (ρ := ρ) hν
  refine ⟨max (max βc βu) (max βf βdt),
    lt_of_lt_of_le hβc ((le_max_left _ _).trans (le_max_left _ _)),
    fun F₀ T₀ F T τmax y s₀ s₁ lo hi hctx hF₀ hT₀ hβ => ?_⟩
  have hcc := hc F₀ T₀ F T τmax y s₀ s₁ hctx fun t ht =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hβ t ht)
  obtain ⟨hu_c, hv_c, hdu_c, hdv_c, hds_uv, huv_C2, huv_pde⟩ :=
    hu F₀ T₀ F T τmax y s₀ s₁ lo hi hctx hF₀ hT₀
      (fun t ht => ((le_max_right _ _).trans (le_max_left _ _)).trans (hβ t ht)) hcc
  obtain ⟨hHu_c, hHv_c⟩ :=
    hf F₀ T₀ F T τmax y s₀ s₁ hctx
      (fun t ht => ((le_max_left _ _).trans (le_max_right _ _)).trans (hβ t ht)) hcc hu_c hv_c
  obtain ⟨hdtu_c, hdtv_c⟩ :=
    hdt F₀ T₀ F T τmax y s₀ s₁ hctx
      (fun t ht => ((le_max_right _ _).trans (le_max_right _ _)).trans (hβ t ht))
      hcc hdu_c hdv_c hds_uv huv_pde hHu_c hHv_c
  exact ⟨hcc.A_cont, hcc.A_eq, hu_c, hv_c, hdu_c, hdv_c,
    fun t ht z => ⟨(hds_uv t ht z).1.differentiableAt.hasDerivAt,
                   (hds_uv t ht z).2.differentiableAt.hasDerivAt⟩,
    huv_C2, huv_pde, hHu_c, hHv_c, hdtu_c, hdtv_c⟩

set_option maxHeartbeats 1600000 in
/-- **Unconditional proof of #4 `coldgradv5:strip` (`DynStmtR2.coldgradv5_strip_statement'`).** -/
theorem coldgradv5_strip_of (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) :
    coldgradv5_strip_statement' ν ρ Kminus Kplus := by
  intro hν1 hν2 hρ hpL hKm hKmp M₀ Ng Nval Ninit Kin Kout hKin hKin_lt
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hνpos : 0 < ν := by linarith only [hν1]
  have hν_le1 : ν ≤ 1 := hν2.le
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith only [hp1]
  have hKout : 0 < Kout := lt_trans hKin hKin_lt
  have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hgap : 0 < ν⁻¹ - pExp ρ := by linarith only [hpL]
  -- Obtain universal local gradient constants from `HotTempGradient` & `HotFuelGradient`
  obtain ⟨Cvloc, hCvloc1, hlocV⟩ := region_local_gradient
  obtain ⟨Culoc, hCuloc1, hlocU⟩ := region_local_gradient_nu
  obtain ⟨βreg, hβreg, hreg⟩ := strip_pde_regularity hν hρ
  obtain ⟨βSt, hβSt, hSt⟩ := strip_profile_bounds
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βD, hβD, hD⟩ := refDepth_bounds
  obtain ⟨βF, hβF, hFu⟩ := profF_global_upper
  obtain ⟨βM, hβM, hMu⟩ := refMu_div_refA_le
  -- Cylinder scale constant `cr`
  set cr : ℝ := min ((Kout - Kin) / 16) (1 / 160) with hcr_def
  have hcr_pos : 0 < cr := lt_min (by linarith only [hKin_lt]) (by norm_num)
  have hcr_le_K : cr ≤ (Kout - Kin) / 16 := min_le_left _ _
  have hcr_le_160 : cr ≤ 1 / 160 := min_le_right _ _
  -- Constants for `QB_bound` and `B` lower bound
  set Cqρ : ℝ := (ρ : ℝ) * ((ρ : ℝ) - 1) * ((1 / 2 : ℝ) ^ ((ρ : ℝ) - 2) + (3 / 2 : ℝ) ^ ((ρ : ℝ) - 2)) / (ρ : ℝ) ^ 2
  have hCqρ_nn : 0 ≤ Cqρ := by
    have h1 : 0 ≤ (ρ : ℝ) - 1 := by linarith only [hρ2]
    positivity
  set cBlo : ℝ := ((ρ : ℝ) * Kplus) ^ (-pExp ρ) with hcBlo_def
  have hcBlo_pos : 0 < cBlo := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  set m0inv : ℝ := (M₀.coeff 0)⁻¹ with hm0inv_def
  have hm0inv_pos : 0 < m0inv := inv_pos.mpr M₀.pos_zero
  -- Polynomials for forcing bound and final `Ngrad`
  set A3 : ℝ := (3 : ℝ) ^ (pExp ρ - 1) with hA3_def
  have hA3_pos : 0 < A3 := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨LinY, hLinY_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = |innerC0| + 21 + 3 * Kout * a :=
    ⟨PosPoly.linear (|innerC0| + 21) (3 * Kout) (by positivity) (by positivity),
      fun a => by simp only [PosPoly.eval_linear]⟩
  obtain ⟨Nq, hNq_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = (Cqρ * cBlo⁻¹ * m0inv + 1) * LinY.eval a ^ 2 :=
    ⟨(LinY.pow 2).smulPos (Cqρ * cBlo⁻¹ * m0inv + 1) (by positivity),
      fun a => by simp only [PosPoly.eval_smulPos, PosPoly.eval_pow]⟩
  obtain ⟨Nz, hNz_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = Nval.eval a + Nq.eval a :=
    ⟨Nval.add Nq, fun a => PosPoly.eval_add _ _ _⟩
  obtain ⟨Nrem, hNrem_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      8 * 10 ^ 4 * Nval.eval a + 8 * 10 ^ 5 * ((1 + a) * Nz.eval a) :=
    ⟨(Nval.smulPos (8 * 10 ^ 4) (by norm_num)).add
        (((PosPoly.linear 1 1 one_pos zero_le_one).mul Nz).smulPos (8 * 10 ^ 5) (by norm_num)),
      fun a => by simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_linear, one_mul]⟩
  obtain ⟨LinEta, hLinEta_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = 1 + 3 * Kout * a :=
    ⟨PosPoly.linear 1 (3 * Kout) one_pos (by positivity),
      fun a => by simp only [PosPoly.eval_linear]⟩
  obtain ⟨Neps, hNeps_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = Ng.eval a + 80000 * (1 + a) ^ 3 :=
    ⟨Ng.add (((PosPoly.linear 1 1 one_pos zero_le_one).pow 3).smulPos 80000 (by norm_num)),
      fun a => by simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_pow, PosPoly.eval_linear, one_mul]⟩
  obtain ⟨Noth, hNoth_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      Nval.eval a + 40210 * m0inv * (LinEta.eval a * Ng.eval a) + 100 * Ng.eval a +
        m0inv * (LinY.eval a * Neps.eval a) :=
    ⟨Nval.add
        ((((LinEta.mul Ng).smulPos (40210 * m0inv) (by positivity)).add
          (Ng.smulPos 100 (by norm_num))).add
          ((LinY.mul Neps).smulPos m0inv hm0inv_pos)),
      fun a => by simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul]; ring⟩
  obtain ⟨Nsum, hNsum_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = Noth.eval a + 2 * Nrem.eval a :=
    ⟨Noth.add (Nrem.smulPos 2 (by norm_num)),
      fun a => by simp only [PosPoly.eval_add, PosPoly.eval_smulPos]⟩
  obtain ⟨NH, hNH_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = 4 * A3 * (Noth.eval a + 2 * Nrem.eval a) :=
    ⟨Nsum.smulPos (4 * A3) (by positivity),
      fun a => by rw [PosPoly.eval_smulPos, hNsum_eval]⟩
  -- Final gradient polynomial `Ngrad`
  set Ctot : ℝ := (Culoc / √(1 / 2 : ℝ) + Cvloc) with hCtot_def
  have hCtot_pos : 0 < Ctot := by
    have : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  obtain ⟨Ngrad, hNgrad_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      Ctot * ((A3 / cr) * Nval.eval a + cr * NH.eval a + 2 * A3 * Ninit.eval a) :=
    ⟨(((Nval.smulPos (A3 / cr) (by positivity)).add (NH.smulPos cr hcr_pos)).add
        (Ninit.smulPos (2 * A3) (by positivity))).smulPos Ctot hCtot_pos,
      fun a => by simp only [PosPoly.eval_smulPos, PosPoly.eval_add]⟩
  -- Thresholds for `βstar`
  obtain ⟨βg1, hβg1, hg1⟩ := posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) hpm1 one_pos
  obtain ⟨βv1, hβv1, hv1⟩ := posPoly_refA_mul_rpow_neg_le (Nval.mul M₀) hpm1 one_pos
  obtain ⟨βe1, hβe1, he1⟩ := posPoly_refA_mul_rpow_neg_le Ng (show 0 < pExp ρ by linarith only [hp1]) one_pos
  obtain ⟨βep1, hβep1, hep1⟩ := posPoly_refA_mul_rpow_neg_le Neps (show 0 < pExp ρ by linarith only [hp1]) one_pos
  -- For `cutPoint (±Kout) P ∈ [3/4, 5/4]` and derivative bound on `cutPoint`
  obtain ⟨Qcut, hQcut_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = |innerC0| + Kout + 1 + 3 * Kout * a :=
    ⟨PosPoly.linear (|innerC0| + Kout + 1) (3 * Kout) (by positivity) (by positivity),
      fun a => by simp only [PosPoly.eval_linear]⟩
  obtain ⟨βcut, hβcut, hcut⟩ := posPoly_refA_mul_rpow_neg_le Qcut one_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  -- For `|yh + v| ≤ ρ * B / 2` and `|Q_B(yh + v)| ≤ 1`
  obtain ⟨βqb1, hβqb1, hqb1⟩ := posPoly_refA_mul_rpow_neg_le LinY (show 0 < pExp ρ by linarith only [hp1])
    (show 0 < (ρ : ℝ) * cBlo / 4 by positivity)
  obtain ⟨βqb2, hβqb2, hqb2⟩ := posPoly_refA_mul_rpow_neg_le (LinY.pow 2) (show 0 < pExp ρ by linarith only [hp1])
    (show 0 < cBlo / (Cqρ + 1) by positivity)
  -- For `4 * μ * β ≤ 1` (using `μ / a ≤ 10000 a^2 β^{-ν⁻¹}` and `1 < ν⁻¹`)
  have hνinv_sub1 : 0 < ν⁻¹ - 1 := by
    have : (1 : ℝ) < ν⁻¹ := (one_lt_inv₀ hνpos).mpr hν2
    linarith only [this]
  obtain ⟨Qmu1, hQmu1_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = 40000 * (1 + a) ^ 3 :=
    ⟨((PosPoly.linear 1 1 one_pos zero_le_one).pow 3).smulPos 40000 (by norm_num),
      fun a => by simp only [PosPoly.eval_smulPos, PosPoly.eval_pow, PosPoly.eval_linear, one_mul]⟩
  obtain ⟨βmu1, hβmu1, hmu1⟩ := posPoly_refA_mul_rpow_neg_le Qmu1 hνinv_sub1 one_pos
  -- For `2 * a / β ≤ 1 / 2` (drift condition `a / P ≤ 1 / 2`)
  obtain ⟨βa1, hβa1, ha1⟩ := posPoly_refA_mul_rpow_neg_le (PosPoly.linear 1 2 one_pos (by norm_num))
    one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  -- Thresholds for `βstar` (ensure `β > βJ` strictly via `βJ + 1`!)
  set β_lo1 := max (max βreg (max βSt βS)) (max βD (max βF βM))
  set β_lo2 := max (max (max βg1 βv1) (max βe1 βep1)) (max (max βcut βqb1) (max βqb2 (max βmu1 βa1)))
  set β_lo3 := max (Real.exp 10) (12 / (Kout - Kin) + 10)
  set βstar := max (max β_lo1 β_lo2) β_lo3
  have hβstar_gt1 : 1 < βstar := by
    have h2 : βreg ≤ β_lo1 := le_trans (le_max_left _ _) (le_max_left _ _)
    exact lt_of_lt_of_le hβreg (h2.trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Ngrad, βstar, hβstar_gt1, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hctx hF₀_C1 hT₀_C1 hβ₀ hH1 hVal hInit s hs x hx_in
  -- Propagate `βstar ≤ y.β t` for all `t ∈ Icc s₀ s₁`
  have hβ_all : ∀ t ∈ Icc s₀ s₁, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hctx.toChartPathCtx (fun r hr => (hH1 r hr).2.2.1) ht)
  have hβ_mono : MonotoneOn y.β (Icc s₀ s₁) :=
    ChartPathCtx.monotoneOn_β hctx.toChartPathCtx (fun r hr => (hH1 r hr).2.2.1)
  have hlo1_all : ∀ t ∈ Icc s₀ s₁, β_lo1 ≤ y.β t := fun t ht =>
    le_trans ((le_max_left _ _).trans (le_max_left _ _)) (hβ_all t ht)
  have hlo2_all : ∀ t ∈ Icc s₀ s₁, β_lo2 ≤ y.β t := fun t ht =>
    le_trans ((le_max_right _ _).trans (le_max_left _ _)) (hβ_all t ht)
  have hlo3_all : ∀ t ∈ Icc s₀ s₁, β_lo3 ≤ y.β t := fun t ht =>
    le_trans (le_max_right _ _) (hβ_all t ht)
  -- Helper extractors at any `t ∈ Icc s₀ s₁`
  have hβreg_all : ∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hlo1_all t ht)
  have hβSt_all : ∀ t ∈ Icc s₀ s₁, βSt ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (hlo1_all t ht))
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (hlo1_all t ht))
  have hβD_all : ∀ t ∈ Icc s₀ s₁, βD ≤ y.β t := fun t ht =>
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (hlo1_all t ht))
  have hβF_all : ∀ t ∈ Icc s₀ s₁, βF ≤ y.β t := fun t ht =>
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hlo1_all t ht)))
  have hβM_all : ∀ t ∈ Icc s₀ s₁, βM ≤ y.β t := fun t ht =>
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hlo1_all t ht)))
  have hβg1_all : ∀ t ∈ Icc s₀ s₁, βg1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (hlo2_all t ht)
  have hβv1_all : ∀ t ∈ Icc s₀ s₁, βv1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (hlo2_all t ht)
  have hβe1_all : ∀ t ∈ Icc s₀ s₁, βe1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (hlo2_all t ht)
  have hβep1_all : ∀ t ∈ Icc s₀ s₁, βep1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (hlo2_all t ht)
  have hβcut_all : ∀ t ∈ Icc s₀ s₁, βcut ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (hlo2_all t ht)
  have hβqb1_all : ∀ t ∈ Icc s₀ s₁, βqb1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (hlo2_all t ht)
  have hβqb2_all : ∀ t ∈ Icc s₀ s₁, βqb2 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (hlo2_all t ht))
  have hβmu1_all : ∀ t ∈ Icc s₀ s₁, βmu1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hlo2_all t ht)))
  have hβa1_all : ∀ t ∈ Icc s₀ s₁, βa1 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hlo2_all t ht)))
  have hβe10_all : ∀ t ∈ Icc s₀ s₁, Real.exp 10 ≤ y.β t := fun t ht =>
    le_trans (le_max_left _ _) (hlo3_all t ht)
  have hβK_all : ∀ t ∈ Icc s₀ s₁, 12 / (Kout - Kin) + 10 ≤ y.β t := fun t ht =>
    le_trans (le_max_right _ _) (hlo3_all t ht)
  -- Continuity of `y.β` and `refP ν ∘ y.β` for MVT along `[s₀, s₁]`
  have hβ_cont : ContinuousOn y.β (Icc s₀ s₁) :=
    fun t ht => (hctx.deriv_β t ht).continuousWithinAt
  have hrefP_cont : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_cont t ht)
  -- Moving strip boundaries `lo t = cutPoint (-Kout) (P t)`, `hi t = cutPoint Kout (P t)`
  let lo : ℝ → ℝ := fun t => cutPoint (-Kout) (refP ν (y.β t))
  let hi : ℝ → ℝ := fun t => cutPoint Kout (refP ν (y.β t))
  let A : ℝ → ℝ := clampedAEff ν y s₀ s₁
  -- Bounds `lo t ≥ 3/4` and `hi t ≤ 5/4` and `Icc (lo t) (hi t) = stripSet (P t) Kout`
  have hcut_range : ∀ t ∈ Icc s₀ s₁,
      3 / 4 ≤ lo t ∧ hi t ≤ 5 / 4 ∧
      (∀ z, z ∈ Icc (lo t) (hi t) ↔ z ∈ stripSet ((y.state t).P ν) Kout) := by
    intro t ht
    set βt := y.β t
    set at' := refA ν βt
    set Pt := refP ν βt
    have hsc := hS ν hν βt (hβS_all t ht)
    have hβpos : 0 < βt := lt_of_lt_of_le (Real.exp_pos _) (hβe10_all t ht)
    have ha0 : 0 < at' := by linarith only [hsc.1]
    have hPpos : 0 < Pt := by linarith only [hβpos, hsc.2.2.2.2.2.1]
    have hP1 : 1 ≤ Pt := by linarith only [hsc.2.2.2.2.2.1, hβS, hβS_all t ht]
    have hlogP_pos : 0 ≤ Real.log Pt := Real.log_nonneg hP1
    have hlogP_le : Real.log Pt ≤ 3 * at' := by
      have h1 := Real.log_le_log hPpos hsc.2.2.2.2.1
      rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) hβpos.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h3 : Real.log at' ≤ at' := (Real.log_le_sub_one_of_pos ha0).trans (by linarith only [])
      linarith only [h1, h2, h3, hsc.1, hsc.2.1]
    have hq_le : (|innerC0| + Kout * Real.log Pt) / Pt ≤ 1 / 4 := by
      have h1 := hcut ν hν βt (hβcut_all t ht)
      have h1' : (|innerC0| + Kout + 1 + 3 * Kout * at') / βt ≤ 1 / 4 := by
        rw [hQcut_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at h1; exact h1
      have hnum : |innerC0| + Kout * Real.log Pt ≤ |innerC0| + Kout + 1 + 3 * Kout * at' := by
        nlinarith only [hKout, hlogP_le]
      calc (|innerC0| + Kout * Real.log Pt) / Pt
          ≤ (|innerC0| + Kout + 1 + 3 * Kout * at') / Pt := div_le_div_of_nonneg_right hnum hPpos.le
        _ ≤ (|innerC0| + Kout + 1 + 3 * Kout * at') / βt :=
            div_le_div_of_nonneg_left (by positivity) hβpos hsc.2.2.2.2.2.1
        _ ≤ 1 / 4 := h1'
    have hlo_ge : 3 / 4 ≤ lo t := by
      change 3 / 4 ≤ 1 + (-Kout * Real.log Pt - innerC0) / Pt
      have h1 : -(Kout * Real.log Pt + |innerC0|) ≤ -Kout * Real.log Pt - innerC0 := by
        linarith only [le_abs_self innerC0]
      have h2 : -(Kout * Real.log Pt + |innerC0|) / Pt ≤ (-Kout * Real.log Pt - innerC0) / Pt :=
        div_le_div_of_nonneg_right h1 hPpos.le
      have h3 : -(Kout * Real.log Pt + |innerC0|) / Pt = -((|innerC0| + Kout * Real.log Pt) / Pt) := by ring
      linarith only [h2, h3, hq_le]
    have hhi_le : hi t ≤ 5 / 4 := by
      change 1 + (Kout * Real.log Pt - innerC0) / Pt ≤ 5 / 4
      have h1 : Kout * Real.log Pt - innerC0 ≤ |innerC0| + Kout * Real.log Pt := by
        linarith only [neg_abs_le innerC0]
      have h2 : (Kout * Real.log Pt - innerC0) / Pt ≤ (|innerC0| + Kout * Real.log Pt) / Pt :=
        div_le_div_of_nonneg_right h1 hPpos.le
      linarith only [h2, hq_le]
    refine ⟨hlo_ge, hhi_le, fun z => ?_⟩
    have hPt_eq : (y.state t).P ν = Pt := rfl
    rw [hPt_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith only [hlo_ge, h1], abs_le.mpr ⟨?_, ?_⟩⟩
      · have h1' : (-Kout * Real.log Pt - innerC0) / Pt ≤ z - 1 := by
          change 1 + (-Kout * Real.log Pt - innerC0) / Pt ≤ z at h1
          linarith only [h1]
        have hmul := (div_le_iff₀ hPpos).mp h1'
        unfold etaCoord
        linarith only [hmul]
      · have h2' : z - 1 ≤ (Kout * Real.log Pt - innerC0) / Pt := by
          change z ≤ 1 + (Kout * Real.log Pt - innerC0) / Pt at h2
          linarith only [h2]
        have hmul := (le_div_iff₀ hPpos).mp h2'
        unfold etaCoord
        linarith only [hmul]
    · rintro ⟨_, h2⟩
      obtain ⟨hl, hr⟩ := abs_le.mp h2
      unfold etaCoord at hl hr
      constructor
      · change 1 + (-Kout * Real.log Pt - innerC0) / Pt ≤ z
        have h1 : (-Kout * Real.log Pt - innerC0) / Pt ≤ z - 1 :=
          (div_le_iff₀ hPpos).mpr (by linarith only [hl])
        linarith only [h1]
      · change z ≤ 1 + (Kout * Real.log Pt - innerC0) / Pt
        have h1 : z - 1 ≤ (Kout * Real.log Pt - innerC0) / Pt :=
          (le_div_iff₀ hPpos).mpr (by linarith only [hr])
        linarith only [h1]
  -- Define `u, v, Hu, Hv`
  let u : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZu ν ρ F z
  let v : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZv ν ρ T z
  let Hu : ℝ → ℝ → ℝ := rawHu ν ρ F T y s₀ s₁
  let Hv : ℝ → ℝ → ℝ := rawHv ν ρ F T y s₀ s₁
  -- Note `lo t ≥ 3/4 ≥ 0` and `hi t ≤ 5/4 ≤ 2`, so the moving domain lies inside `Icc s₀ s₁ ×ˢ Icc 0 2`!
  have hdom_sub : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1} ⊆ Icc s₀ s₁ ×ˢ Icc 0 2 := by
    rintro ⟨t, z⟩ ⟨ht, hlo, hhi⟩
    have hcr := hcut_range t ht
    exact ⟨ht, ⟨by linarith only [hlo, hcr.1], by linarith only [hhi, hcr.2.1]⟩⟩
  have hdomO_sub : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} ⊆ Icc s₀ s₁ ×ˢ Icc 0 2 :=
    fun p hp => hdom_sub ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
  have hdomOO_sub : {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} ⊆ Ioo s₀ s₁ ×ˢ Icc 0 2 :=
    fun p hp => ⟨hp.1, (hdom_sub ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le⟩).2⟩
  -- Pull all PDE & regularity facts from `strip_pde_regularity`
  obtain ⟨hA_cont, hA_eq, hu_cont, hv_cont, hdu_cont, hdv_cont, huv_diff, huv_C2, huv_pde,
    hHu_cont, hHv_cont, hdtu_cont, hdtv_cont⟩ :=
    hreg F₀ T₀ F T τmax y s₀ s₁ lo hi hctx hF₀_C1 hT₀_C1 hβreg_all
  -- Cylinder setup at target `(s, x)`
  set βs := y.β s
  set as := refA ν βs
  set Ps := refP ν βs
  set Δs := deltaScale M₀ ρ as βs
  have hscs := hS ν hν βs (hβS_all s hs)
  have hβs_pos : 0 < βs := lt_of_lt_of_le (Real.exp_pos _) (hβe10_all s hs)
  have has_pos : 0 < as := by linarith only [hscs.1]
  have hPs_pos : 0 < Ps := by linarith only [hβs_pos, hscs.2.2.2.2.2.1]
  have hPs_ge1 : 1 ≤ Ps := by linarith only [hscs.2.2.2.2.2.1, hβS, hβS_all s hs]
  have hΔs_pos : 0 < Δs := mul_pos (M₀.eval_pos has_pos.le) (Real.rpow_pos_of_pos hβs_pos _)
  set r : ℝ := cr / Ps with hr_def
  have hr_pos : 0 < r := div_pos hcr_pos hPs_pos
  -- Parameter comparability on the backward cylinder `t ∈ [s₀, s]`, `s - r^2 / 2 ≤ t`
  have hcyl_param : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
      let βt := y.β t
      let at' := refA ν βt
      let Pt := refP ν βt
      let Δt := deltaScale M₀ ρ at' βt
      at' ≤ as ∧ Pt ≤ 2 * Ps ∧ Δt ≤ A3 * Δs ∧
      |lo t - lo s| ≤ 3 * r ^ 2 ∧ |hi t - hi s| ≤ 3 * r ^ 2 := by
    intro t ht hts_r
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
    have hst_nn : 0 ≤ s - t := sub_nonneg.mpr ht.2
    have hst_le : s - t ≤ r ^ 2 / 2 := by linarith only [hts_r]
    have hst_le1 : s - t ≤ 1 := by
      have hr1 : r ≤ 1 := (div_le_one hPs_pos).mpr (by linarith only [hcr_le_160, hPs_ge1])
      nlinarith only [hst_le, hr1, hr_pos]
    -- `y.β t ≤ y.β s`, so `refA ν (y.β t) ≤ refA ν (y.β s)`
    have hβ_le : y.β t ≤ βs := hβ_mono htI hs ht.2
    have ha_le : refA ν (y.β t) ≤ as := by
      have ha_mono : MonotoneOn (refA ν) (Icc (y.β t) βs) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · intro b hb
          exact (hS ν hν b ((hβS_all t htI).trans hb.1)).2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt
        · intro b hb
          rw [interior_Icc] at hb
          exact (hS ν hν b ((hβS_all t htI).trans hb.1.le)).2.2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt
        · intro b hb
          rw [interior_Icc] at hb
          have hscb := hS ν hν b ((hβS_all t htI).trans hb.1.le)
          have hbpos : 0 < b := lt_of_lt_of_le (Real.exp_pos _) ((hβe10_all t htI).trans hb.1.le)
          nlinarith only [hscb.2.2.2.2.2.2.2.2.2.1, hbpos]
      exact ha_mono ⟨le_rfl, hβ_le⟩ ⟨hβ_le, le_rfl⟩ hβ_le
    -- `log βs - log (y.β t) ≤ s - t ≤ 1` (since `(log β)' = e ≤ 1`)
    have hlogβ_diff : |Real.log βs - Real.log (y.β t)| ≤ s - t := by
      have h := abs_sub_le_of_deriv_le (f := fun r => Real.log (y.β r)) (K := 1) ht.2
        (ContinuousOn.log (hβ_cont.mono (Icc_subset_Icc ht.1 hs.2))
          fun τ hτ => (lt_of_lt_of_le (Real.exp_pos _) (hβe10_all τ ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩)).ne')
        (fun τ hτ => by
          have hτI : τ ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_lt ht.1 hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩
          have hτcc := Ioo_subset_Icc_self hτI
          have hβτ : 0 < y.β τ := lt_of_lt_of_le (Real.exp_pos _) (hβe10_all τ hτcc)
          have hdβ : HasDerivAt y.β ((y.state τ).speedE ν ρ * y.β τ) τ :=
            ((hctx.deriv_β τ hτcc).hasDerivAt (Icc_mem_nhds hτI.1 hτI.2)).congr_deriv
              (by unfold ChartState.phiBeta ChartTraj.state; ring)
          have hd := hdβ.log hβτ.ne'
          refine ⟨(y.state τ).speedE ν ρ, ?_, ?_⟩
          · exact hd.congr_deriv (by field_simp [hβτ.ne'])
          · have h1 := (hH1 τ hτcc).2.2.1
            have h2 := (hH1 τ hτcc).2.2.2.1.trans (he1 ν hν (y.β τ) (hβe1_all τ hτcc))
            rw [abs_of_nonneg h1]; exact h2)
      rwa [one_mul] at h
    have hβ_ratio : βs ≤ 3 * y.β t := by
      have hβt_pos : 0 < y.β t := lt_of_lt_of_le (Real.exp_pos _) (hβe10_all t htI)
      have h1 : Real.log βs - Real.log (y.β t) ≤ 1 := ((abs_le.mp hlogβ_diff).2).trans hst_le1
      have h2 := le_exp_mul_of_log_sub_le hβs_pos hβt_pos h1
      have hexp1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      nlinarith only [h2, hexp1, hβt_pos]
    have hΔ_le : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ A3 * Δs := by
      unfold deltaScale Δs
      have hβt_pos : 0 < y.β t := lt_of_lt_of_le (Real.exp_pos _) (hβe10_all t htI)
      have ha_t_nn : 0 ≤ refA ν (y.β t) := by linarith only [(hS ν hν (y.β t) (hβS_all t htI)).1]
      have hM_le : M₀.eval (refA ν (y.β t)) ≤ M₀.eval as := M₀.eval_mono ha_t_nn ha_le
      have hpow : (y.β t) ^ (1 - pExp ρ) ≤ A3 * βs ^ (1 - pExp ρ) := by
        have h1 : βs ^ (pExp ρ - 1) ≤ (3 * y.β t) ^ (pExp ρ - 1) :=
          Real.rpow_le_rpow hβs_pos.le hβ_ratio hpm1.le
        rw [Real.mul_rpow (by norm_num) hβt_pos.le] at h1
        have h2 : (y.β t) ^ (1 - pExp ρ) = ((y.β t) ^ (pExp ρ - 1))⁻¹ := by
          rw [← Real.rpow_neg hβt_pos.le]; congr 1; ring
        have h3 : βs ^ (1 - pExp ρ) = (βs ^ (pExp ρ - 1))⁻¹ := by
          rw [← Real.rpow_neg hβs_pos.le]; congr 1; ring
        rw [h2, h3, hA3_def]
        have hpos1 : 0 < (y.β t) ^ (pExp ρ - 1) := Real.rpow_pos_of_pos hβt_pos _
        have hpos2 : 0 < βs ^ (pExp ρ - 1) := Real.rpow_pos_of_pos hβs_pos _
        have hpos3 : 0 < (3 : ℝ) ^ (pExp ρ - 1) := Real.rpow_pos_of_pos (by norm_num) _
        rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2]
        nlinarith only [h1, hpos1, hpos2]
      calc M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)
          ≤ M₀.eval as * (A3 * βs ^ (1 - pExp ρ)) :=
            mul_le_mul hM_le hpow (Real.rpow_pos_of_pos hβt_pos _).le (M₀.eval_nonneg has_pos.le)
        _ = A3 * (M₀.eval as * βs ^ (1 - pExp ρ)) := by ring
    -- `|log (P s) - log (P t)| ≤ (21 / 10) * (s - t) ≤ 1 / 4`, hence `P t ≤ 2 * P s`
    have hlogP_diff : |Real.log Ps - Real.log (refP ν (y.β t))| ≤ (21 / 10) * (s - t) := by
      exact abs_sub_le_of_deriv_le (f := fun r => Real.log (refP ν (y.β r))) (K := 21 / 10) ht.2
        (ContinuousOn.log (hrefP_cont.mono (Icc_subset_Icc ht.1 hs.2)) fun τ hτ => by
          have hτcc : τ ∈ Icc s₀ s₁ := ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
          exact (lt_of_lt_of_le (Real.exp_pos _) ((hβe10_all τ hτcc).trans
            (hS ν hν (y.β τ) (hβS_all τ hτcc)).2.2.2.2.2.1)).ne')
        (fun τ hτ => by
          have hτI : τ ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_lt ht.1 hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩
          have hτcc := Ioo_subset_Icc_self hτI
          have hscτ := hS ν hν (y.β τ) (hβS_all τ hτcc)
          have hβτ : 0 < y.β τ := lt_of_lt_of_le (Real.exp_pos _) (hβe10_all τ hτcc)
          have hPτ : 0 < refP ν (y.β τ) := lt_of_lt_of_le hβτ hscτ.2.2.2.2.2.1
          have hdβ : HasDerivAt y.β ((y.state τ).speedE ν ρ * y.β τ) τ :=
            ((hctx.deriv_β τ hτcc).hasDerivAt (Icc_mem_nhds hτI.1 hτI.2)).congr_deriv
              (by unfold ChartState.phiBeta ChartTraj.state; ring)
          have hdP := hscτ.2.2.2.2.2.2.2.2.2.2.2.2.2.1.comp τ hdβ
          have hd := hdP.log hPτ.ne'
          refine ⟨(y.β τ * deriv (refP ν) (y.β τ) / refP ν (y.β τ)) * (y.state τ).speedE ν ρ, ?_, ?_⟩
          · exact hd.congr_deriv (by dsimp only [Function.comp_apply]; ring)
          · have he0 := (hH1 τ hτcc).2.2.1
            have he1' := (hH1 τ hτcc).2.2.2.1.trans (he1 ν hν (y.β τ) (hβe1_all τ hτcc))
            have hP' := (div_le_iff₀ hPτ).mpr hscτ.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [abs_mul, abs_div, abs_of_pos hPτ, abs_of_nonneg he0]
            nlinarith only [hP', he1', he0, abs_nonneg (y.β τ * deriv (refP ν) (y.β τ))])
    have hP_le : refP ν (y.β t) ≤ 2 * Ps := by
      have hPt_pos : 0 < refP ν (y.β t) :=
        lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) (hβe10_all t htI))
          (hS ν hν (y.β t) (hβS_all t htI)).2.2.2.2.2.1
      have h1 : Real.log (refP ν (y.β t)) - Real.log Ps ≤ 1 / 4 := by
        have h2 := (abs_le.mp hlogP_diff).1
        have h3 : (21 / 10 : ℝ) * (s - t) ≤ 1 / 4 := by
          have hr1 : r ≤ 1 / 160 := (div_le_iff₀ hPs_pos).mpr (by nlinarith only [hcr_le_160, hPs_ge1])
          nlinarith only [hst_le, hr1, hr_pos]
        linarith only [h2, h3]
      have h2 := le_exp_mul_of_log_sub_le hPt_pos hPs_pos h1
      have h3 := exp_quarter_le_four_thirds
      nlinarith only [h2, h3, hPs_pos]
    -- `|cutPoint k (P t) - cutPoint k (P s)| ≤ 3 * r^2` for `k = ±Kout`
    have hcut_mv : ∀ k : ℝ, |k| ≤ Kout →
        |cutPoint k (refP ν (y.β s)) - cutPoint k (refP ν (y.β t))| ≤ 3 * r ^ 2 := by
      intro k hk
      have hmv : |cutPoint k (refP ν (y.β s)) - cutPoint k (refP ν (y.β t))| ≤ (21 / 10) * (s - t) := by
        exact abs_sub_le_of_deriv_le (f := fun r => cutPoint k (refP ν (y.β r))) (K := 21 / 10) ht.2
          (by
            unfold cutPoint
            exact continuousOn_const.add (((continuousOn_const.mul
              (ContinuousOn.log (hrefP_cont.mono (Icc_subset_Icc ht.1 hs.2)) fun τ hτ => by
                have hτcc : τ ∈ Icc s₀ s₁ := ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
                exact (lt_of_lt_of_le (Real.exp_pos _) ((hβe10_all τ hτcc).trans
                  (hS ν hν (y.β τ) (hβS_all τ hτcc)).2.2.2.2.2.1)).ne')).sub continuousOn_const).div
              (hrefP_cont.mono (Icc_subset_Icc ht.1 hs.2)) fun τ hτ => by
                have hτcc : τ ∈ Icc s₀ s₁ := ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
                exact (lt_of_lt_of_le (Real.exp_pos _) ((hβe10_all τ hτcc).trans
                  (hS ν hν (y.β τ) (hβS_all τ hτcc)).2.2.2.2.2.1)).ne'))
          (fun τ hτ => by
            have hτI : τ ∈ Ioo s₀ s₁ := ⟨lt_of_le_of_lt ht.1 hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩
            have hτcc := Ioo_subset_Icc_self hτI
            have hscτ := hS ν hν (y.β τ) (hβS_all τ hτcc)
            have hβτ : 0 < y.β τ := lt_of_lt_of_le (Real.exp_pos _) (hβe10_all τ hτcc)
            have haτ : 0 < refA ν (y.β τ) := by linarith only [hscτ.1]
            have hPτ : 0 < refP ν (y.β τ) := lt_of_lt_of_le hβτ hscτ.2.2.2.2.2.1
            have hPτ1 : 1 ≤ refP ν (y.β τ) := by linarith only [hscτ.2.2.2.2.2.1, hβS, hβS_all τ hτcc]
            have hd_cut : HasDerivAt (fun p => cutPoint k p)
                ((k + innerC0 - k * Real.log (refP ν (y.β τ))) / refP ν (y.β τ) ^ 2) (refP ν (y.β τ)) := by
              unfold cutPoint
              have hnum : HasDerivAt (fun p => k * Real.log p - innerC0) (k * (refP ν (y.β τ))⁻¹) (refP ν (y.β τ)) :=
                ((Real.hasDerivAt_log hPτ.ne').const_mul k).sub_const innerC0
              refine ((hnum.div (hasDerivAt_id' _) hPτ.ne').const_add 1).congr_deriv ?_
              field_simp [hPτ.ne']; ring
            have hdβ : HasDerivAt y.β ((y.state τ).speedE ν ρ * y.β τ) τ :=
              ((hctx.deriv_β τ hτcc).hasDerivAt (Icc_mem_nhds hτI.1 hτI.2)).congr_deriv
                (by unfold ChartState.phiBeta ChartTraj.state; ring)
            have hdP := hscτ.2.2.2.2.2.2.2.2.2.2.2.2.2.1.comp τ hdβ
            have hd : HasDerivAt (fun r' => cutPoint k (refP ν (y.β r')))
                (((k + innerC0 - k * Real.log (refP ν (y.β τ))) / refP ν (y.β τ)) *
                  ((y.β τ * deriv (refP ν) (y.β τ)) / refP ν (y.β τ)) * (y.state τ).speedE ν ρ) τ := by
              change HasDerivAt ((fun p => cutPoint k p) ∘ fun r' => refP ν (y.β r')) _ τ
              refine (hd_cut.comp τ hdP).congr_deriv ?_
              field_simp [hPτ.ne']
            refine ⟨_, hd, ?_⟩
            have hlogP_le : Real.log (refP ν (y.β τ)) ≤ 3 * refA ν (y.β τ) := by
              have h1 := Real.log_le_log hPτ hscτ.2.2.2.2.1
              rw [Real.log_mul (by positivity) haτ.ne', Real.log_mul (by norm_num) hβτ.ne'] at h1
              have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
              have h3 : Real.log (refA ν (y.β τ)) ≤ refA ν (y.β τ) :=
                (Real.log_le_sub_one_of_pos haτ).trans (by linarith only [])
              linarith only [h1, h2, h3, hscτ.1, hscτ.2.1]
            have hq_le : |k + innerC0 - k * Real.log (refP ν (y.β τ))| / refP ν (y.β τ) ≤ 1 / 4 := by
              have h1 := hcut ν hν (y.β τ) (hβcut_all τ hτcc)
              have h1' : (|innerC0| + Kout + 1 + 3 * Kout * refA ν (y.β τ)) / y.β τ ≤ 1 / 4 := by
                rw [hQcut_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at h1; exact h1
              have hlog_nn : 0 ≤ Real.log (refP ν (y.β τ)) := Real.log_nonneg hPτ1
              have hnum : |k + innerC0 - k * Real.log (refP ν (y.β τ))| ≤
                  |innerC0| + Kout + 1 + 3 * Kout * refA ν (y.β τ) := by
                calc |k + innerC0 - k * Real.log (refP ν (y.β τ))|
                    ≤ |k + innerC0| + |k * Real.log (refP ν (y.β τ))| := abs_sub _ _
                  _ ≤ (|k| + |innerC0|) + |k| * Real.log (refP ν (y.β τ)) := by
                      rw [abs_mul, abs_of_nonneg hlog_nn]; gcongr; exact abs_add_le _ _
                  _ ≤ (Kout + |innerC0|) + Kout * (3 * refA ν (y.β τ)) := by
                      have hmul : |k| * Real.log (refP ν (y.β τ)) ≤ Kout * (3 * refA ν (y.β τ)) :=
                        mul_le_mul hk hlogP_le hlog_nn hKout.le
                      linarith only [hk, hmul]
                  _ ≤ |innerC0| + Kout + 1 + 3 * Kout * refA ν (y.β τ) := by linarith only []
              calc |k + innerC0 - k * Real.log (refP ν (y.β τ))| / refP ν (y.β τ)
                  ≤ (|innerC0| + Kout + 1 + 3 * Kout * refA ν (y.β τ)) / refP ν (y.β τ) :=
                    div_le_div_of_nonneg_right hnum hPτ.le
                _ ≤ (|innerC0| + Kout + 1 + 3 * Kout * refA ν (y.β τ)) / y.β τ :=
                    div_le_div_of_nonneg_left (by positivity) hβτ hscτ.2.2.2.2.2.1
                _ ≤ 1 / 4 := h1'
            have hP' := (div_le_iff₀ hPτ).mpr hscτ.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have he0 := (hH1 τ hτcc).2.2.1
            have he1' := (hH1 τ hτcc).2.2.2.1.trans (he1 ν hν (y.β τ) (hβe1_all τ hτcc))
            rw [abs_mul, abs_mul, abs_div, abs_of_pos hPτ, abs_div, abs_of_pos hPτ, abs_of_nonneg he0]
            have hprod1 : (|k + innerC0 - k * Real.log (refP ν (y.β τ))| / refP ν (y.β τ)) *
                (|y.β τ * deriv (refP ν) (y.β τ)| / refP ν (y.β τ)) ≤ 21 / 10 := by
              have hnn1 : 0 ≤ |k + innerC0 - k * Real.log (refP ν (y.β τ))| / refP ν (y.β τ) := by positivity
              have hnn2 : 0 ≤ |y.β τ * deriv (refP ν) (y.β τ)| / refP ν (y.β τ) := by positivity
              nlinarith only [hq_le, hP', hnn1, hnn2]
            nlinarith only [hprod1, he0, he1'])
      calc |cutPoint k (refP ν (y.β s)) - cutPoint k (refP ν (y.β t))|
          ≤ (21 / 10) * (s - t) := hmv
        _ ≤ (21 / 10) * (r ^ 2 / 2) := by linarith only [hst_le]
        _ ≤ 3 * r ^ 2 := by nlinarith only [sq_nonneg r]
    refine ⟨ha_le, hP_le, hΔ_le, ?_, ?_⟩
    · rw [abs_sub_comm]; exact hcut_mv (-Kout) (by rw [abs_neg, abs_of_pos hKout])
    · rw [abs_sub_comm]; exact hcut_mv Kout (by rw [abs_of_pos hKout])
  -- Cylinder containment: `lo t < x - 4 * r ∧ x + 4 * r < hi t`
  have hcyl_cont : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → lo t < x - 4 * r ∧ x + 4 * r < hi t := by
    intro t ht hts_r
    obtain ⟨_, _, _, hlo_mv, hhi_mv⟩ := hcyl_param t ht hts_r
    have hlogPs : 10 ≤ Real.log Ps := by
      have h1 : 10 ≤ Real.log βs := by
        rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) (hβe10_all s hs)
      exact h1.trans (Real.log_le_log hβs_pos hscs.2.2.2.2.2.1)
    have hx_dist_lo : (Kout - Kin) * Real.log Ps / Ps ≤ x - lo s := by
      have hx_le := (abs_le.mp hx_in.2).1
      have hPs_eq : (y.state s).P ν = Ps := rfl
      rw [hPs_eq] at hx_le
      change (Kout - Kin) * Real.log Ps / Ps ≤ x - (1 + (-Kout * Real.log Ps - innerC0) / Ps)
      have h1 : (Kout - Kin) * Real.log Ps ≤ Ps * (x - 1) - (-Kout * Real.log Ps - innerC0) := by
        unfold etaCoord at hx_le; linarith only [hx_le]
      have h2 := div_le_div_of_nonneg_right h1 hPs_pos.le
      have h3 : (Ps * (x - 1) - (-Kout * Real.log Ps - innerC0)) / Ps =
          x - (1 + (-Kout * Real.log Ps - innerC0) / Ps) := by field_simp [hPs_pos.ne']; ring
      linarith only [h2, h3]
    have hx_dist_hi : (Kout - Kin) * Real.log Ps / Ps ≤ hi s - x := by
      have hx_le := (abs_le.mp hx_in.2).2
      have hPs_eq : (y.state s).P ν = Ps := rfl
      rw [hPs_eq] at hx_le
      change (Kout - Kin) * Real.log Ps / Ps ≤ 1 + (Kout * Real.log Ps - innerC0) / Ps - x
      have h1 : (Kout - Kin) * Real.log Ps ≤ (Kout * Real.log Ps - innerC0) - Ps * (x - 1) := by
        unfold etaCoord at hx_le; linarith only [hx_le]
      have h2 := div_le_div_of_nonneg_right h1 hPs_pos.le
      have h3 : ((Kout * Real.log Ps - innerC0) - Ps * (x - 1)) / Ps =
          1 + (Kout * Real.log Ps - innerC0) / Ps - x := by field_simp [hPs_pos.ne']; ring
      linarith only [h2, h3]
    have hgap_big : 4 * r + 3 * r ^ 2 < (Kout - Kin) * Real.log Ps / Ps := by
      have h1 : 4 * r ≤ (Kout - Kin) / (4 * Ps) := by
        rw [hr_def, show 4 * (cr / Ps) = 4 * cr / Ps by ring,
          show (Kout - Kin) / (4 * Ps) = ((Kout - Kin) / 4) / Ps by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hcr_le_K]) hPs_pos.le
      have h2 : 3 * r ^ 2 ≤ (Kout - Kin) / (4 * Ps) := by
        have hr_le1 : cr ≤ 1 := by linarith only [hcr_le_160]
        have hP_K : 12 / (Kout - Kin) ≤ Ps := by
          have h1 := hβK_all s hs; have h2 := hscs.2.2.2.2.2.1; linarith only [h1, h2]
        have h3 : 12 ≤ Ps * (Kout - Kin) := (div_le_iff₀ (by linarith only [hKin_lt])).mp hP_K
        rw [hr_def, div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hPs_pos) (by positivity)]
        have hcr2 : cr ^ 2 ≤ 1 := by nlinarith only [hr_le1, hcr_pos]
        have h3' : 3 * cr ^ 2 * (4 * Ps) ≤ 12 * Ps := by nlinarith only [hcr2, hPs_pos]
        nlinarith only [h3, h3', hPs_pos]
      have h3 : (Kout - Kin) / (4 * Ps) + (Kout - Kin) / (4 * Ps) < (Kout - Kin) * Real.log Ps / Ps := by
        have hnum : (Kout - Kin) / 2 < (Kout - Kin) * Real.log Ps := by
          nlinarith only [hKin_lt, hlogPs]
        have hdiv := div_lt_div_of_pos_right hnum hPs_pos
        have heq : (Kout - Kin) / 2 / Ps = (Kout - Kin) / (4 * Ps) + (Kout - Kin) / (4 * Ps) := by ring
        linarith only [hdiv, heq]
      linarith only [h1, h2, h3]
    constructor
    · linarith only [(abs_le.mp hlo_mv).2, hx_dist_lo, hgap_big]
    · linarith only [(abs_le.mp hhi_mv).1, hx_dist_hi, hgap_big]
  -- Drift condition on cylinder: `r * |A t * x| ≤ √ν / 40` and `r^2 * |A t| ≤ 1 / 40`
  have hcyl_drift : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t →
      r * |A t * x| ≤ √ν / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40 := by
    intro t ht hts_r
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
    obtain ⟨ha_le, _, _, _, _⟩ := hcyl_param t ht hts_r
    have hA_bd : |A t| ≤ 2 * as := by
      change |clampedAEff ν y s₀ s₁ t| ≤ 2 * as
      rw [hA_eq t htI]
      unfold ChartTraj.aEffWithin ChartTraj.aEffOn
      have hc1 : |y.cVelWithin ν s₀ s₁ t| ≤ 1 := by
        have h1 : |(y.state t).b| + |y.h t| + |y.cVelWithin ν s₀ s₁ t| ≤
            Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := (hH1 t htI).2.2.2.2
        have h2 : |y.cVelWithin ν s₀ s₁ t| ≤ Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
          linarith only [h1, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
        have h3 : Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) =
            (Ng.mul M₀).eval (refA ν (y.β t)) * (y.β t) ^ (-(pExp ρ - 1)) := by
          unfold deltaScale; rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        exact h2.trans (by rw [h3]; exact hg1 ν hν (y.β t) (hβg1_all t htI))
      have ha_t_nn : 0 ≤ refA ν (y.β t) := by linarith only [(hS ν hν (y.β t) (hβS_all t htI)).1]
      calc |refA ν (y.β t) + y.cVelWithin ν s₀ s₁ t|
          ≤ |refA ν (y.β t)| + |y.cVelWithin ν s₀ s₁ t| := abs_add_le _ _
        _ ≤ as + 1 := by rw [abs_of_nonneg ha_t_nn]; linarith only [ha_le, hc1]
        _ ≤ 2 * as := by linarith only [hscs.1]
    have hx_bd : |x| ≤ 2 := by
      have hx_out : x ∈ stripSet ((y.state s).P ν) Kout := by
        refine ⟨hx_in.1, hx_in.2.trans ?_⟩
        have hlog_nn : 0 ≤ Real.log Ps := Real.log_nonneg hPs_ge1
        exact mul_le_mul_of_nonneg_right hKin_lt.le hlog_nn
      have hcr := hcut_range s hs
      have hmem := (hcr.2.2 x).mpr hx_out
      rw [abs_of_nonneg hx_in.1]
      linarith only [hmem.2, hcr.2.1]
    have ha_div_P : as / Ps ≤ 1 / 4 := by
      have h1 := ha1 ν hν βs (hβa1_all s hs)
      have h1' : (1 + 2 * as) / βs ≤ 1 / 2 := by
        simpa [PosPoly.eval_linear, Real.rpow_neg_one, div_eq_mul_inv] using h1
      have h2 : (2 * as) / Ps ≤ (1 + 2 * as) / βs :=
        (div_le_div_of_nonneg_right (by linarith only []) hPs_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hβs_pos hscs.2.2.2.2.2.1)
      have h3 : (2 * as) / Ps = 2 * (as / Ps) := by ring
      linarith only [h1', h2, h3]
    have hsqν : 1 / 2 ≤ √ν := by
      calc (1 / 2 : ℝ) = √(1 / 4) := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ √ν := Real.sqrt_le_sqrt (by linarith only [hν1])
    constructor
    · rw [abs_mul]
      calc r * (|A t| * |x|) ≤ (1 / 160 / Ps) * ((2 * as) * 2) := by
            have hr1 : r ≤ 1 / 160 / Ps := div_le_div_of_nonneg_right hcr_le_160 hPs_pos.le
            exact mul_le_mul hr1 (mul_le_mul hA_bd hx_bd (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = (1 / 40) * (as / Ps) := by ring
        _ ≤ (1 / 40) * (1 / 4) := by linarith only [ha_div_P]
        _ ≤ √ν / 40 := by linarith only [hsqν]
    · calc r ^ 2 * |A t| ≤ (1 / 160 / Ps) ^ 2 * (2 * as) := by
            have hr1 : r ≤ 1 / 160 / Ps := div_le_div_of_nonneg_right hcr_le_160 hPs_pos.le
            exact mul_le_mul (pow_le_pow_left₀ hr_pos.le hr1 2) hA_bd (abs_nonneg _) (by positivity)
        _ = (2 / 160 ^ 2) * (as / Ps) * Ps⁻¹ := by ring
        _ ≤ (2 / 160 ^ 2) * (1 / 4) * 1 := by
            have hPinv : Ps⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPs_ge1
            have hnn1 : 0 ≤ (2 / 160 ^ 2 : ℝ) * (as / Ps) := by positivity
            have h1 : (2 / 160 ^ 2 : ℝ) * (as / Ps) * Ps⁻¹ ≤ (2 / 160 ^ 2 : ℝ) * (as / Ps) * 1 :=
              mul_le_mul_of_nonneg_left hPinv hnn1
            nlinarith only [h1, ha_div_P]
        _ ≤ 1 / 40 := by norm_num
  -- Value bound `M` on the cylinder
  set M : ℝ := A3 * Nval.eval as * Δs with hM_def
  have hM_cyl : ∀ t ∈ Icc s₀ s, s - r ^ 2 / 2 ≤ t → ∀ z ∈ Icc (x - 4 * r) (x + 4 * r),
      |u t z| ≤ M ∧ |v t z| ≤ M := by
    intro t ht hts_r z hz
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
    obtain ⟨hlo_lt, hhi_lt⟩ := hcyl_cont t ht hts_r
    have hz_strip : z ∈ stripSet ((y.state t).P ν) Kout :=
      ((hcut_range t htI).2.2 z).mp ⟨by linarith only [hlo_lt, hz.1], by linarith only [hhi_lt, hz.2]⟩
    have hval_t := hVal t htI z hz_strip
    obtain ⟨ha_le, _, hΔ_le, _, _⟩ := hcyl_param t ht hts_r
    have ha_t_nn : 0 ≤ refA ν (y.β t) := by linarith only [(hS ν hν (y.β t) (hβS_all t htI)).1]
    have hN_le : Nval.eval (refA ν (y.β t)) ≤ Nval.eval as := Nval.eval_mono ha_t_nn ha_le
    have hΔt_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) :=
      mul_nonneg (M₀.eval_nonneg ha_t_nn) (Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos _) (hβe10_all t htI)).le _)
    have hsum_le : |u t z| + |v t z| ≤ M := by
      calc |u t z| + |v t z|
          ≤ Nval.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := hval_t
        _ ≤ Nval.eval as * (A3 * Δs) := mul_le_mul hN_le hΔ_le hΔt_nn (Nval.eval_nonneg has_pos.le)
        _ = M := by rw [hM_def]; ring
    exact ⟨by linarith only [hsum_le, abs_nonneg (v t z)], by linarith only [hsum_le, abs_nonneg (u t z)]⟩
  -- Initial gradient bound `L₀` on the cylinder
  set L₀ : ℝ := 2 * A3 * Ninit.eval as * Ps * Δs with hL₀_def
  have hL₀_nn : 0 ≤ L₀ := by
    have := Ninit.eval_nonneg has_pos.le
    positivity
  have hInit_cyl : s - s₀ < r ^ 2 / 2 → ∀ z ∈ Ioo (x - 4 * r) (x + 4 * r),
      (HasDerivAt (u s₀) (deriv (u s₀) z) z ∧ |deriv (u s₀) z| ≤ L₀) ∧
      (HasDerivAt (v s₀) (deriv (v s₀) z) z ∧ |deriv (v s₀) z| ≤ L₀) := by
    intro htr z hz
    have hs₀I : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
    have hs₀s : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.1⟩
    obtain ⟨hlo_lt, hhi_lt⟩ := hcyl_cont s₀ hs₀s (by linarith only [htr])
    have hz_strip : z ∈ stripSet ((y.state s₀).P ν) Kout :=
      ((hcut_range s₀ hs₀I).2.2 z).mp ⟨by linarith only [hlo_lt, hz.1], by linarith only [hhi_lt, hz.2]⟩
    have hin := hInit z hz_strip
    obtain ⟨ha_le, hP_le, hΔ_le, _, _⟩ := hcyl_param s₀ hs₀s (by linarith only [htr])
    have ha0_nn : 0 ≤ refA ν (y.β s₀) := by linarith only [(hS ν hν (y.β s₀) (hβS_all s₀ hs₀I)).1]
    have hP0_nn : 0 ≤ refP ν (y.β s₀) := by
      linarith only [(hS ν hν (y.β s₀) (hβS_all s₀ hs₀I)).2.2.2.2.2.1, Real.exp_pos 10, hβe10_all s₀ hs₀I]
    have hΔ0_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) :=
      mul_nonneg (M₀.eval_nonneg ha0_nn) (Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos _) (hβe10_all s₀ hs₀I)).le _)
    have hsum_le : |deriv (u s₀) z| + |deriv (v s₀) z| ≤ L₀ := by
      calc |deriv (u s₀) z| + |deriv (v s₀) z|
          ≤ Ninit.eval (refA ν (y.β s₀)) * refP ν (y.β s₀) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) := hin
        _ ≤ (Ninit.eval as * (2 * Ps)) * (A3 * Δs) :=
            mul_le_mul (mul_le_mul (Ninit.eval_mono ha0_nn ha_le) hP_le hP0_nn (Ninit.eval_nonneg has_pos.le))
              hΔ_le hΔ0_nn (by have := Ninit.eval_nonneg has_pos.le; positivity)
        _ = L₀ := by rw [hL₀_def]; ring
    have hdu0 : HasDerivAt (u s₀) (deriv (u s₀) z) z := (huv_diff s₀ hs₀I z).1
    have hdv0 : HasDerivAt (v s₀) (deriv (v s₀) z) z := (huv_diff s₀ hs₀I z).2
    exact ⟨⟨hdu0, by linarith only [hsum_le, abs_nonneg (deriv (v s₀) z)]⟩,
      ⟨hdv0, by linarith only [hsum_le, abs_nonneg (deriv (u s₀) z)]⟩⟩
  -- Forcing bound `Hm := NH.eval as * Ps ^ 2 * Δs` on the cylinder
  set Hm : ℝ := NH.eval as * Ps ^ 2 * Δs with hHm_def
  have hHm_nn : 0 ≤ Hm := by
    have := NH.eval_nonneg has_pos.le
    positivity
  have hForcing_cyl : ∀ t, s₀ < t → s - r ^ 2 / 2 < t → t < s →
      ∀ z ∈ Ioo (x - 4 * r) (x + 4 * r), |Hu t z| ≤ Hm ∧ |Hv t z| ≤ Hm := by
    intro t ht0 htr hts z hz
    have htI : t ∈ Icc s₀ s₁ := ⟨ht0.le, hts.le.trans hs.2⟩
    have hts_cc : t ∈ Icc s₀ s := ⟨ht0.le, hts.le⟩
    obtain ⟨hlo_lt, hhi_lt⟩ := hcyl_cont t hts_cc htr.le
    have hcr := hcut_range t htI
    have hz_Icc : z ∈ Icc (lo t) (hi t) := ⟨by linarith only [hlo_lt, hz.1], by linarith only [hhi_lt, hz.2]⟩
    have hz_strip : z ∈ stripSet ((y.state t).P ν) Kout := (hcr.2.2 z).mp hz_Icc
    have hz_02 : z ∈ Icc (0 : ℝ) 2 := ⟨by linarith only [hcr.1, hz_Icc.1], by linarith only [hcr.2.1, hz_Icc.2]⟩
    set βt := y.β t
    set at' := refA ν βt
    set Pt := refP ν βt
    set Bt := (y.state t).B ρ
    set Δt := deltaScale M₀ ρ at' βt
    have hsc := hS ν hν βt (hβS_all t htI)
    have hst := hSt ν hν βt (hβSt_all t htI)
    have hdt := hD ν hν βt (hβD_all t htI)
    have hFut := hFu ν hν βt (hβF_all t htI)
    have hMut := hMu ν hν βt (hβM_all t htI)
    have hgt := hH1 t htI
    have hβt_pos : 0 < βt := lt_of_lt_of_le (Real.exp_pos _) (hβe10_all t htI)
    have hat_pos : 0 < at' := by linarith only [hsc.1]
    have hPt_pos : 0 < Pt := by linarith only [hβt_pos, hsc.2.2.2.2.2.1]
    have hPt1 : 1 ≤ Pt := by linarith only [hsc.2.2.2.2.2.1, hβS, hβS_all t htI]
    have hΔt_pos : 0 < Δt := mul_pos (M₀.eval_pos hat_pos.le) (Real.rpow_pos_of_pos hβt_pos _)
    have hβt_le_Δ : βt ^ (1 - pExp ρ) ≤ m0inv * Δt := by
      unfold Δt deltaScale m0inv
      have hM0 : M₀.coeff 0 ≤ M₀.eval at' := M₀.eval_ge_const hat_pos.le
      have h1 : 1 ≤ (M₀.coeff 0)⁻¹ * M₀.eval at' := by
        rw [inv_mul_eq_div, one_le_div M₀.pos_zero]; exact hM0
      have hpow_nn : 0 ≤ βt ^ (1 - pExp ρ) := Real.rpow_nonneg hβt_pos.le _
      calc βt ^ (1 - pExp ρ) = 1 * βt ^ (1 - pExp ρ) := (one_mul _).symm
        _ ≤ ((M₀.coeff 0)⁻¹ * M₀.eval at') * βt ^ (1 - pExp ρ) := mul_le_mul_of_nonneg_right h1 hpow_nn
        _ = (M₀.coeff 0)⁻¹ * (M₀.eval at' * βt ^ (1 - pExp ρ)) := by ring
    have hlogPt_le : Real.log Pt ≤ 3 * at' := by
      have h1 := Real.log_le_log hPt_pos hsc.2.2.2.2.1
      rw [Real.log_mul (by positivity) hat_pos.ne', Real.log_mul (by norm_num) hβt_pos.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h3 : Real.log at' ≤ at' := (Real.log_le_sub_one_of_pos hat_pos).trans (by linarith only [])
      linarith only [h1, h2, h3, hsc.1, hsc.2.1]
    have heta_bd : |etaCoord Pt z| ≤ 3 * Kout * at' := by
      have h1 := hz_strip.2
      have hPt_eq : (y.state t).P ν = Pt := rfl
      rw [hPt_eq] at h1
      nlinarith only [h1, hKout, hlogPt_le]
    -- Gauge bounds `|b|, |h|, |c| ≤ Ng(at') * Δt ≤ 1`, `e ≤ Ng(at') * βt^{-p}`, `ε ≤ Neps(at') * βt^{-p} ≤ 1`
    have hgt' : |(y.state t).b| + |y.h t| + |y.cVelWithin ν s₀ s₁ t| ≤ Ng.eval at' * Δt := hgt.2.2.2.2
    have hbhc_le1 : |(y.state t).b| + |y.h t| + |y.cVelWithin ν s₀ s₁ t| ≤ 1 := by
      have h2 : Ng.eval at' * Δt = (Ng.mul M₀).eval at' * βt ^ (-(pExp ρ - 1)) := by
        unfold Δt deltaScale; rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
      exact hgt'.trans (by rw [h2]; exact hg1 ν hν βt (hβg1_all t htI))
    have hh_le1 : |y.h t| ≤ 1 := by
      linarith only [hbhc_le1, abs_nonneg (y.state t).b, abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
    have hb_bd : |(y.state t).b| ≤ Ng.eval at' * Δt := by
      linarith only [hgt', abs_nonneg (y.h t), abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
    have hc_bd : |y.cVelWithin ν s₀ s₁ t| ≤ Ng.eval at' * Δt := by
      linarith only [hgt', abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
    have he_nn : 0 ≤ (y.state t).speedE ν ρ := hgt.2.2.1
    have he_bd : (y.state t).speedE ν ρ ≤ Ng.eval at' * βt ^ (-pExp ρ) := hgt.2.2.2.1
    have hμ_bd : refMu ν βt ≤ 10000 * (1 + at') ^ 3 * βt ^ (-ν⁻¹) := by
      have h1 : refMu ν βt ≤ 10000 * at' ^ 3 * βt ^ (-ν⁻¹) := by
        have h := (div_le_iff₀ hat_pos).mp hMut
        linarith only [h, show 10000 * at' ^ 2 * βt ^ (-ν⁻¹) * at' = 10000 * at' ^ 3 * βt ^ (-ν⁻¹) by ring]
      have hcub : at' ^ 3 ≤ (1 + at') ^ 3 := pow_le_pow_left₀ hat_pos.le (by linarith only []) 3
      have hpow_nn : 0 ≤ βt ^ (-ν⁻¹) := Real.rpow_nonneg hβt_pos.le _
      calc refMu ν βt ≤ 10000 * at' ^ 3 * βt ^ (-ν⁻¹) := h1
        _ ≤ 10000 * (1 + at') ^ 3 * βt ^ (-ν⁻¹) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcub (by norm_num)) hpow_nn
    have hε_nn : 0 ≤ (y.state t).eps ν ρ :=
      add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hFut.2.2.1.le)
    have hε_bd : (y.state t).eps ν ρ ≤ Neps.eval at' * βt ^ (-pExp ρ) := by
      have hβ1 : 1 ≤ βt := by linarith only [hβS, hβS_all t htI]
      have hpow_le : βt ^ (-ν⁻¹) ≤ βt ^ (-pExp ρ) :=
        Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hpL])
      have hA_le8 : (y.state t).A ≤ 8 := by
        change Real.exp (2 * y.h t) ≤ 8
        exact (exp_bounds_of_abs_le_two (by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [hh_le1])).1
      have hAμ : (y.state t).A * refMu ν βt ≤ 80000 * (1 + at') ^ 3 * βt ^ (-pExp ρ) := by
        have h1 : (y.state t).A * refMu ν βt ≤ 8 * (10000 * (1 + at') ^ 3 * βt ^ (-ν⁻¹)) :=
          mul_le_mul hA_le8 hμ_bd hFut.2.2.1.le (by norm_num)
        have h2 : 8 * (10000 * (1 + at') ^ 3 * βt ^ (-ν⁻¹)) ≤
            8 * (10000 * (1 + at') ^ 3 * βt ^ (-pExp ρ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by norm_num)
        linarith only [h1, h2]
      have hNeps_eq : Neps.eval at' = Ng.eval at' + 80000 * (1 + at') ^ 3 := hNeps_eval at'
      rw [hNeps_eq]
      change (y.state t).speedE ν ρ + (y.state t).A * refMu ν βt ≤ _
      linarith only [he_bd, hAμ]
    have hε_le1 : (y.state t).eps ν ρ ≤ 1 := hε_bd.trans (hep1 ν hν βt (hβep1_all t htI))
    -- `|yh t z| ≤ LinY.eval at' - 1`
    have hyh_bd : |(y.state t).yh ν z| ≤ |innerC0| + 20 + 3 * Kout * at' := by
      have hyh_hi : (y.state t).yh ν z ≤ 16 := by
        have hsup := le_csSup hdt.1 ⟨z, hz_02.1, rfl⟩
        have hW := (abs_le.mp hdt.2.2.2.1).2
        have hh_lo := (abs_le.mp hh_le1).1
        change profW ν βt z - (calW βt + 2 * y.h t) ≤ 16
        linarith only [hsup, hW, hh_lo]
      have hyh_lo : -(|innerC0| + 20 + 3 * Kout * at') ≤ (y.state t).yh ν z := by
        rcases le_total z 1 with hz1 | hz1
        · obtain ⟨hE_lo, hd_up⟩ := hst.2.2.1 z ⟨hz_02.1, hz1⟩
          have hlogE := Real.log_le_log (by positivity) hE_lo
          rw [show Real.log (profEvalE ν βt z) = profW ν βt z from Real.log_exp _,
            Real.log_div (by positivity) (by norm_num),
            Real.log_mul (sq_pos_of_pos hPt_pos).ne' (Real.exp_pos _).ne',
            Real.log_pow, Real.log_exp] at hlogE
          have hlog104 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
            have h1 : (10 ^ 4 : ℝ) ≤ Real.exp 10 := by
              have h5 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
              have h6 : (10 ^ 4 : ℝ) ≤ (27 / 10 : ℝ) ^ 10 := by norm_num
              have h7 : (27 / 10 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h5 10
              rw [← Real.exp_nat_mul] at h7; norm_num at h7; linarith only [h6, h7]
            calc Real.log (10 ^ 4 : ℝ) ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) h1
              _ = 10 := Real.log_exp 10
          have hP_1mz : Pt * (1 - z) ≤ |innerC0| + 3 * Kout * at' := by
            have h1 := (abs_le.mp heta_bd).1
            unfold etaCoord at h1
            linarith only [h1, le_abs_self innerC0]
          have hW_cal := (abs_le.mp hsc.2.2.2.2.2.2.2.1).1
          have hh_hi := (abs_le.mp hh_le1).2
          change -(|innerC0| + 20 + 3 * Kout * at') ≤ profW ν βt z - (calW βt + 2 * y.h t)
          push_cast at hlogE
          linarith only [hlogE, hlog104, hd_up, hP_1mz, hW_cal, hh_hi]
        · have h1 := (abs_le.mp (hdt.2.2.2.2.2 z hz1)).1
          have hlog3 : Real.log (1 + z) ≤ 2 := by
            calc Real.log (1 + z) ≤ Real.log 3 := Real.log_le_log (by linarith only [hz_02.1]) (by linarith only [hz_02.2])
              _ ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
              _ = 2 := by norm_num
          have hW_cal := (abs_le.mp hsc.2.2.2.2.2.2.2.1).1
          have hh_hi := (abs_le.mp hh_le1).2
          change -(|innerC0| + 20 + 3 * Kout * at') ≤ profW ν βt z - (calW βt + 2 * y.h t)
          have hnn : 0 ≤ |innerC0| + 3 * Kout * at' := by positivity
          linarith only [h1, hlog3, hW_cal, hh_hi, hnn]
      exact abs_le.mpr ⟨hyh_lo, by linarith only [hyh_hi, abs_nonneg innerC0, mul_pos hKout hat_pos]⟩
    -- Value bounds `|u t z|, |v t z| ≤ Nval(at') * Δt ≤ 1`
    have huv_bd : |u t z| + |v t z| ≤ Nval.eval at' * Δt := hVal t htI z hz_strip
    have hu_bd : |u t z| ≤ Nval.eval at' * Δt := by linarith only [huv_bd, abs_nonneg (v t z)]
    have hv_bd : |v t z| ≤ Nval.eval at' * Δt := by linarith only [huv_bd, abs_nonneg (u t z)]
    have hv_le1 : |v t z| ≤ 1 := by
      have h1 : Nval.eval at' * Δt = (Nval.mul M₀).eval at' * βt ^ (-(pExp ρ - 1)) := by
        unfold Δt deltaScale; rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
      exact hv_bd.trans (by rw [h1]; exact hv1 ν hν βt (hβv1_all t htI))
    -- Bound `|lawQB ρ Bt (yh + v)| ≤ Nq.eval at' * Δt` and `≤ 1`
    have hB_lo : cBlo * βt ^ pExp ρ ≤ Bt := by
      have hb := (chartB_bounds hρ hKm hgt.1 hgt.2.1 hβt_pos).1
      have hdiv : (βt / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cBlo * βt ^ pExp ρ := by
        rw [div_rpow hβt_pos.le (mul_pos hρ0 hKp0).le, hcBlo_def, Real.rpow_neg (mul_pos hρ0 hKp0).le]; ring
      change cBlo * βt ^ pExp ρ ≤ chartB ρ βt (y.K t)
      linarith only [hb, hdiv]
    have hBt_pos : 0 < Bt := lt_of_lt_of_le (mul_pos hcBlo_pos (Real.rpow_pos_of_pos hβt_pos _)) hB_lo
    have hyhv_bd : |(y.state t).yh ν z + v t z| ≤ LinY.eval at' := by
      have hLinY : LinY.eval at' = |innerC0| + 21 + 3 * Kout * at' := hLinY_eval at'
      rw [hLinY]
      exact (abs_add_le _ _).trans (by linarith only [hyh_bd, hv_le1])
    have hyhv_half : |(y.state t).yh ν z + v t z| ≤ (ρ : ℝ) * Bt / 2 := by
      have h1 : LinY.eval at' * βt ^ (-pExp ρ) ≤ (ρ : ℝ) * cBlo / 4 := hqb1 ν hν βt (hβqb1_all t htI)
      have h2 : LinY.eval at' ≤ (ρ : ℝ) * (cBlo * βt ^ pExp ρ) / 4 := by
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβt_pos (pExp ρ)).le
        rw [mul_assoc, ← Real.rpow_add hβt_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
        linarith only [hmul]
      have h3 : (ρ : ℝ) * (cBlo * βt ^ pExp ρ) ≤ (ρ : ℝ) * Bt :=
        mul_le_mul_of_nonneg_left hB_lo hρ0.le
      have hρBt : 0 < (ρ : ℝ) * Bt := mul_pos hρ0 hBt_pos
      linarith only [hyhv_bd, h2, h3, hρBt]
    have hQB_bd : |lawQB ρ Bt ((y.state t).yh ν z + v t z)| ≤ Cqρ * LinY.eval at' ^ 2 / Bt := by
      have hlaw_eq : lawQB ρ Bt ((y.state t).yh ν z + v t z) =
          Bt * ((1 + ((y.state t).yh ν z + v t z) / ((ρ : ℝ) * Bt)) ^ (ρ : ℝ) - 1) -
            ((y.state t).yh ν z + v t z) := by
        unfold lawQB
        rw [Real.rpow_natCast]
      rw [hlaw_eq]
      have hqb := QB_bound (by linarith only [hρ2]) hBt_pos hyhv_half
      have hsq : ((y.state t).yh ν z + v t z) ^ 2 ≤ LinY.eval at' ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyhv_bd 2
      have hrew : (ρ : ℝ) * ((ρ : ℝ) - 1) * ((1 / 2 : ℝ) ^ ((ρ : ℝ) - 2) + (3 / 2 : ℝ) ^ ((ρ : ℝ) - 2)) *
          ((y.state t).yh ν z + v t z) ^ 2 / ((ρ : ℝ) ^ 2 * Bt) =
          Cqρ * ((y.state t).yh ν z + v t z) ^ 2 / Bt := by
        unfold Cqρ; ring
      rw [hrew] at hqb
      exact hqb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCqρ_nn) hBt_pos.le)
    have hQB_le1 : |lawQB ρ Bt ((y.state t).yh ν z + v t z)| ≤ 1 := by
      have h1 := hqb2 ν hν βt (hβqb2_all t htI)
      have h2 : LinY.eval at' ^ 2 ≤ (cBlo / (Cqρ + 1)) * βt ^ pExp ρ := by
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβt_pos (pExp ρ)).le
        rw [PosPoly.eval_pow, mul_assoc, ← Real.rpow_add hβt_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
        exact hmul
      calc |lawQB ρ Bt ((y.state t).yh ν z + v t z)|
          ≤ Cqρ * LinY.eval at' ^ 2 / Bt := hQB_bd
        _ ≤ Cqρ * ((cBlo / (Cqρ + 1)) * βt ^ pExp ρ) / Bt :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCqρ_nn) hBt_pos.le
        _ ≤ (cBlo * βt ^ pExp ρ) / Bt := by
            apply div_le_div_of_nonneg_right _ hBt_pos.le
            have hfrac : Cqρ / (Cqρ + 1) ≤ 1 := (div_le_one (by linarith only [hCqρ_nn])).mpr (by linarith only [])
            have heq : Cqρ * ((cBlo / (Cqρ + 1)) * βt ^ pExp ρ) =
                (Cqρ / (Cqρ + 1)) * (cBlo * βt ^ pExp ρ) := by ring
            rw [heq]; exact mul_le_of_le_one_left (by positivity) hfrac
        _ ≤ 1 := (div_le_one hBt_pos).mpr hB_lo
    have hQB_Δ : |lawQB ρ Bt ((y.state t).yh ν z + v t z)| ≤ Nq.eval at' * Δt := by
      have hβ1 : 1 ≤ βt := by linarith only [hβS, hβS_all t htI]
      have hinvB : Bt⁻¹ ≤ cBlo⁻¹ * βt ^ (-pExp ρ) := by
        rw [Real.rpow_neg hβt_pos.le, ← mul_inv]
        exact inv_anti₀ (mul_pos hcBlo_pos (Real.rpow_pos_of_pos hβt_pos _)) hB_lo
      have hpow_le : βt ^ (-pExp ρ) ≤ βt ^ (1 - pExp ρ) :=
        Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [])
      have hNq_eq : Nq.eval at' = (Cqρ * cBlo⁻¹ * m0inv + 1) * LinY.eval at' ^ 2 := hNq_eval at'
      calc |lawQB ρ Bt ((y.state t).yh ν z + v t z)|
          ≤ Cqρ * LinY.eval at' ^ 2 * Bt⁻¹ := by rw [← div_eq_mul_inv]; exact hQB_bd
        _ ≤ Cqρ * LinY.eval at' ^ 2 * (cBlo⁻¹ * (m0inv * Δt)) := by
            have h1 : Bt⁻¹ ≤ cBlo⁻¹ * (m0inv * Δt) :=
              hinvB.trans (mul_le_mul_of_nonneg_left (hpow_le.trans hβt_le_Δ) (inv_pos.mpr hcBlo_pos).le)
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Cqρ * cBlo⁻¹ * m0inv) * LinY.eval at' ^ 2 * Δt := by ring
        _ ≤ Nq.eval at' * Δt := by
            rw [hNq_eq]; nlinarith only [sq_nonneg (LinY.eval at'), hΔt_pos]
    -- Bound reaction remainder `|rawReactRem| ≤ Nrem.eval at' * Pt ^ 2 * Δt`
    have hRem_bd : |rawReactRem ν ρ F T (y.state t) z| ≤ Nrem.eval at' * Pt ^ 2 * Δt := by
      set Zarg := v t z + lawQB ρ Bt ((y.state t).yh ν z + v t z)
      have hZ_le2 : |Zarg| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hv_le1, hQB_le1])
      have hZ_Δ : |Zarg| ≤ Nz.eval at' * Δt := by
        have hNz : Nz.eval at' = Nval.eval at' + Nq.eval at' := hNz_eval at'
        rw [hNz]; exact (abs_add_le _ _).trans (by linarith only [hv_bd, hQB_Δ])
      obtain ⟨hexp_le8, hexp_diff⟩ := exp_bounds_of_abs_le_two hZ_le2
      have hRem_eq : rawReactRem ν ρ F T (y.state t) z =
          profEvalE ν βt z * u t z * Real.exp Zarg +
          (profEvalE ν βt z * profF ν βt z) * (Real.exp Zarg - 1) := by
        change profEvalE ν βt z * ((profF ν βt z + u t z) * Real.exp Zarg - profF ν βt z) = _
        ring
      rw [hRem_eq]
      have hE_nn : 0 ≤ profEvalE ν βt z := (Real.exp_pos _).le
      have hf_nn : 0 ≤ profF ν βt z := (hFut.1 z hz_02.1).1.le
      have ht1 : |profEvalE ν βt z * u t z * Real.exp Zarg| ≤ 8 * 10 ^ 4 * Nval.eval at' * Pt ^ 2 * Δt := by
        rw [abs_mul, abs_mul, abs_of_nonneg hE_nn, abs_of_pos (Real.exp_pos _)]
        calc profEvalE ν βt z * |u t z| * Real.exp Zarg
            ≤ (10 ^ 4 * Pt ^ 2) * (Nval.eval at' * Δt) * 8 :=
              mul_le_mul (mul_le_mul (hst.1 z hz_02.1) hu_bd (abs_nonneg _) (by positivity))
                hexp_le8 (Real.exp_pos _).le (by have := Nval.eval_nonneg hat_pos.le; positivity)
          _ = 8 * 10 ^ 4 * Nval.eval at' * Pt ^ 2 * Δt := by ring
      have ht2 : |(profEvalE ν βt z * profF ν βt z) * (Real.exp Zarg - 1)| ≤
          8 * 10 ^ 5 * ((1 + at') * Nz.eval at') * Pt ^ 2 * Δt := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hE_nn hf_nn)]
        calc (profEvalE ν βt z * profF ν βt z) * |Real.exp Zarg - 1|
            ≤ (10 ^ 5 * (1 + at') * Pt ^ 2) * (8 * (Nz.eval at' * Δt)) :=
              mul_le_mul (hst.2.1 z hz_02) (hexp_diff.trans (mul_le_mul_of_nonneg_left hZ_Δ (by norm_num)))
                (abs_nonneg _) (by positivity)
          _ = 8 * 10 ^ 5 * ((1 + at') * Nz.eval at') * Pt ^ 2 * Δt := by ring
      have hNrem_eq : Nrem.eval at' = 8 * 10 ^ 4 * Nval.eval at' + 8 * 10 ^ 5 * ((1 + at') * Nz.eval at') :=
        hNrem_eval at'
      exact (abs_add_le _ _).trans (by rw [hNrem_eq]; linarith only [ht1, ht2])
    -- Bound remaining terms in `Hu` and `Hv` by `Noth.eval at' * Pt ^ 2 * Δt`
    have hPt2_ge1 : 1 ≤ Pt ^ 2 := by nlinarith only [hPt1]
    have hPt_le_Pt2 : Pt ≤ Pt ^ 2 := by nlinarith only [hPt1]
    have hβt_mul : βt ^ (-pExp ρ) * βt = βt ^ (1 - pExp ρ) := by
      rw [← Real.rpow_add_one hβt_pos.ne']; congr 1; ring
    have hf_le4β : profF ν βt z ≤ 4 * βt := by
      have hf1 := (hFut.1 z hz_02.1).2
      have h1z : (1 + z) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (1 + z) ^ (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by linarith only [hz_02.1]) (by linarith only [hz_02.2]) (by norm_num)
          _ ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by
              rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith only [hf1, h1z, hβt_pos]
    have hμf_le2 : 2 * refMu ν βt * profF ν βt z ≤ 2 := by
      have h1 := hmu1 ν hν βt (hβmu1_all t htI)
      have hQmu : Qmu1.eval at' = 40000 * (1 + at') ^ 3 := hQmu1_eval at'
      rw [hQmu] at h1
      have hpow : βt ^ (-ν⁻¹) * βt = βt ^ (-(ν⁻¹ - 1)) := by
        rw [← Real.rpow_add_one hβt_pos.ne']; congr 1; ring
      have hf_nn : 0 ≤ profF ν βt z := (hFut.1 z hz_02.1).1.le
      calc 2 * refMu ν βt * profF ν βt z
          ≤ 2 * (10000 * (1 + at') ^ 3 * βt ^ (-ν⁻¹)) * (4 * βt) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hμ_bd (by norm_num)) hf_le4β hf_nn (by positivity)
        _ = 2 * (40000 * (1 + at') ^ 3 * (βt ^ (-ν⁻¹) * βt)) := by ring
        _ = 2 * (40000 * (1 + at') ^ 3 * βt ^ (-(ν⁻¹ - 1))) := by rw [hpow]
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 2 := by ring
    -- Bound each non-reaction term by its piece in `Noth.eval at' * Pt ^ 2 * Δt`
    have hLinEta_eq : LinEta.eval at' = 1 + 3 * Kout * at' := hLinEta_eval at'
    have hLinY_eq : LinY.eval at' = |innerC0| + 21 + 3 * Kout * at' := hLinY_eval at'
    have hNg_nn : 0 ≤ Ng.eval at' := Ng.eval_nonneg hat_pos.le
    have hNval_nn : 0 ≤ Nval.eval at' := Nval.eval_nonneg hat_pos.le
    have hNeps_nn : 0 ≤ Neps.eval at' := Neps.eval_nonneg hat_pos.le
    have hLinEta_ge1 : 1 ≤ LinEta.eval at' := by rw [hLinEta_eq]; nlinarith only [hKout, hat_pos]
    have hβ1 : 1 ≤ βt := by linarith only [hβS, hβS_all t htI]
    have hpow_neg_le : βt ^ (-pExp ρ) ≤ βt ^ (1 - pExp ρ) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [])
    have h1_eu : |(y.state t).eps ν ρ * u t z| ≤ Nval.eval at' * Δt := by
      rw [abs_mul, abs_of_nonneg hε_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) hε_le1).trans hu_bd
    have h1_ev : |(y.state t).eps ν ρ * v t z| ≤ Nval.eval at' * Δt := by
      rw [abs_mul, abs_of_nonneg hε_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) hε_le1).trans hv_bd
    have h2_esu : |(y.state t).speedE ν ρ * (profF ν βt z - refSdotU ν βt z)| ≤
        40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt := by
      rw [abs_mul, abs_of_nonneg he_nn]
      have hf_nn : 0 ≤ profF ν βt z := (hFut.1 z hz_02.1).1.le
      have hsu := (hst.2.2.2.2 z hz_02.1).2
      have hbr : |profF ν βt z - refSdotU ν βt z| ≤ 40004 * LinEta.eval at' * βt := by
        calc |profF ν βt z - refSdotU ν βt z|
            ≤ |profF ν βt z| + |refSdotU ν βt z| := abs_sub _ _
          _ ≤ profF ν βt z + 10000 * (1 + |etaCoord Pt z|) * profF ν βt z := by
              rw [abs_of_nonneg hf_nn]; linarith only [hsu]
          _ ≤ (1 + 10000 * LinEta.eval at') * (4 * βt) := by
              have h1 : 1 + |etaCoord Pt z| ≤ LinEta.eval at' := by rw [hLinEta_eq]; linarith only [heta_bd]
              have h2 : (1 + 10000 * (1 + |etaCoord Pt z|)) * profF ν βt z ≤
                  (1 + 10000 * LinEta.eval at') * (4 * βt) :=
                mul_le_mul (by linarith only [h1]) hf_le4β hf_nn (by positivity)
              linarith only [h2]
          _ ≤ 40004 * LinEta.eval at' * βt := by nlinarith only [hLinEta_ge1, hβt_pos]
      calc (y.state t).speedE ν ρ * |profF ν βt z - refSdotU ν βt z|
          ≤ (Ng.eval at' * βt ^ (-pExp ρ)) * (40004 * LinEta.eval at' * βt) :=
            mul_le_mul he_bd hbr (abs_nonneg _) (by positivity)
        _ = 40004 * (LinEta.eval at' * Ng.eval at') * (βt ^ (-pExp ρ) * βt) := by ring
        _ = 40004 * (LinEta.eval at' * Ng.eval at') * βt ^ (1 - pExp ρ) := by rw [hβt_mul]
        _ ≤ 40004 * (LinEta.eval at' * Ng.eval at') * (m0inv * Δt) :=
            mul_le_mul_of_nonneg_left hβt_le_Δ (by positivity)
        _ ≤ 40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt := by
            have hprod_nn : 0 ≤ m0inv * (LinEta.eval at' * Ng.eval at') * Δt := by positivity
            linarith only [hprod_nn]
    have h2_esv : |(y.state t).speedE ν ρ * refSdotV ν βt z| ≤
        40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt := by
      rw [abs_mul, abs_of_nonneg he_nn]
      have hsv := (hst.2.2.2.2 z hz_02.1).1
      have hbr : |refSdotV ν βt z| ≤ 200 * LinEta.eval at' := by
        have h1 : 1 + |etaCoord Pt z| ≤ LinEta.eval at' := by rw [hLinEta_eq]; linarith only [heta_bd]
        linarith only [hsv, h1]
      calc (y.state t).speedE ν ρ * |refSdotV ν βt z|
          ≤ (Ng.eval at' * βt ^ (-pExp ρ)) * (200 * LinEta.eval at') :=
            mul_le_mul he_bd hbr (abs_nonneg _) (by positivity)
        _ = 200 * (LinEta.eval at' * Ng.eval at') * βt ^ (-pExp ρ) := by ring
        _ ≤ 200 * (LinEta.eval at' * Ng.eval at') * (m0inv * Δt) :=
            mul_le_mul_of_nonneg_left (hpow_neg_le.trans hβt_le_Δ) (by positivity)
        _ ≤ 40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt := by
            have hprod_nn : 0 ≤ m0inv * (LinEta.eval at' * Ng.eval at') * Δt := by positivity
            linarith only [hprod_nn]
    have h3_mubf : |2 * (y.state t).mu ν * (y.state t).b * profF ν βt z| ≤ 2 * Ng.eval at' * Δt := by
      have hf_nn : 0 ≤ profF ν βt z := (hFut.1 z hz_02.1).1.le
      have hμ_nn : 0 ≤ refMu ν βt := hFut.2.2.1.le
      have heq : 2 * (y.state t).mu ν * (y.state t).b * profF ν βt z =
          (2 * refMu ν βt * profF ν βt z) * (y.state t).b := by
        change 2 * refMu ν βt * (y.state t).b * profF ν βt z = _; ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul hμf_le2 hb_bd (abs_nonneg _) (by norm_num)).trans (by ring_nf; exact le_rfl)
    have h4_cfaU : |y.cVelWithin ν s₀ s₁ t * refFaU ν βt z| ≤ 90 * Ng.eval at' * Pt * Δt := by
      rw [abs_mul]
      have hfa := (hst.2.2.2.1 z hz_02.1).1
      have hfa90 : |refFaU ν βt z| ≤ 90 * Pt := by nlinarith only [hfa, hz_02.2, hPt_pos]
      calc |y.cVelWithin ν s₀ s₁ t| * |refFaU ν βt z|
          ≤ (Ng.eval at' * Δt) * (90 * Pt) := mul_le_mul hc_bd hfa90 (abs_nonneg _) (by positivity)
        _ = 90 * Ng.eval at' * Pt * Δt := by ring
    have h4_cfaV : |y.cVelWithin ν s₀ s₁ t * refFaV ν βt z| ≤ 90 * Ng.eval at' * Pt * Δt := by
      rw [abs_mul]
      have hfa := (hst.2.2.2.1 z hz_02.1).2
      have hfa90 : |refFaV ν βt z| ≤ 90 * Pt := by nlinarith only [hfa, hz_02.2, hPt_pos]
      calc |y.cVelWithin ν s₀ s₁ t| * |refFaV ν βt z|
          ≤ (Ng.eval at' * Δt) * (90 * Pt) := mul_le_mul hc_bd hfa90 (abs_nonneg _) (by positivity)
        _ = 90 * Ng.eval at' * Pt * Δt := by ring
    have h5_eyh : |(y.state t).eps ν ρ * (y.state t).yh ν z| ≤
        m0inv * (LinY.eval at' * Neps.eval at') * Δt := by
      rw [abs_mul, abs_of_nonneg hε_nn]
      have hyh_Y : |(y.state t).yh ν z| ≤ LinY.eval at' := by rw [hLinY_eq]; linarith only [hyh_bd]
      calc (y.state t).eps ν ρ * |(y.state t).yh ν z|
          ≤ (Neps.eval at' * βt ^ (-pExp ρ)) * LinY.eval at' :=
            mul_le_mul hε_bd hyh_Y (abs_nonneg _) (by positivity)
        _ = (LinY.eval at' * Neps.eval at') * βt ^ (-pExp ρ) := by ring
        _ ≤ (LinY.eval at' * Neps.eval at') * (m0inv * Δt) :=
            mul_le_mul_of_nonneg_left (hpow_neg_le.trans hβt_le_Δ) (by have := LinY.eval_nonneg hat_pos.le; positivity)
        _ = m0inv * (LinY.eval at' * Neps.eval at') * Δt := by ring
    have hNoth_eq : Noth.eval at' = Nval.eval at' +
        40210 * m0inv * (LinEta.eval at' * Ng.eval at') +
        100 * Ng.eval at' + m0inv * (LinY.eval at' * Neps.eval at') := hNoth_eval at'
    have hHu_t : |Hu t z| ≤ (Noth.eval at' + 2 * Nrem.eval at') * Pt ^ 2 * Δt := by
      have hRem_nn : 0 ≤ Nrem.eval at' := Nrem.eval_nonneg hat_pos.le
      have hLinY_nn : 0 ≤ LinY.eval at' := LinY.eval_nonneg hat_pos.le
      have hA : |Hu t z| ≤ |(y.state t).eps ν ρ * u t z| +
          |(y.state t).speedE ν ρ * (profF ν βt z - refSdotU ν βt z)| +
          |2 * (y.state t).mu ν * (y.state t).b * profF ν βt z| +
          |y.cVelWithin ν s₀ s₁ t * refFaU ν βt z| +
          |rawReactRem ν ρ F T (y.state t) z| := by
        unfold Hu rawHu
        have s1 := abs_sub ((y.state t).eps ν ρ * u t z +
            (y.state t).speedE ν ρ * (profF ν βt z - refSdotU ν βt z) +
            2 * (y.state t).mu ν * (y.state t).b * profF ν βt z +
            y.cVelWithin ν s₀ s₁ t * refFaU ν βt z) (rawReactRem ν ρ F T (y.state t) z)
        have s2 := abs_add_le ((y.state t).eps ν ρ * u t z +
            (y.state t).speedE ν ρ * (profF ν βt z - refSdotU ν βt z) +
            2 * (y.state t).mu ν * (y.state t).b * profF ν βt z) (y.cVelWithin ν s₀ s₁ t * refFaU ν βt z)
        have s3 := abs_add_le ((y.state t).eps ν ρ * u t z +
            (y.state t).speedE ν ρ * (profF ν βt z - refSdotU ν βt z))
            (2 * (y.state t).mu ν * (y.state t).b * profF ν βt z)
        have s4 := abs_add_le ((y.state t).eps ν ρ * u t z)
            ((y.state t).speedE ν ρ * (profF ν βt z - refSdotU ν βt z))
        linarith only [s1, s2, s3, s4]
      have hsum_nonrem : Nval.eval at' * Δt + 40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt +
          2 * Ng.eval at' * Δt + 90 * Ng.eval at' * Pt * Δt ≤ Noth.eval at' * Pt ^ 2 * Δt := by
        have h92 : 2 * Ng.eval at' * Δt + 90 * Ng.eval at' * Pt * Δt ≤ 100 * Ng.eval at' * Pt ^ 2 * Δt := by
          have h1 : 2 * Ng.eval at' * Δt ≤ 10 * Ng.eval at' * Pt ^ 2 * Δt := by
            have := mul_le_mul_of_nonneg_left hPt2_ge1 (mul_nonneg hNg_nn hΔt_pos.le)
            linarith only [this, mul_nonneg hNg_nn hΔt_pos.le]
          have h2 : 90 * Ng.eval at' * Pt * Δt ≤ 90 * Ng.eval at' * Pt ^ 2 * Δt := by
            have := mul_le_mul_of_nonneg_left hPt_le_Pt2 (mul_nonneg hNg_nn hΔt_pos.le)
            linarith only [this]
          linarith only [h1, h2]
        have hnv : Nval.eval at' * Δt ≤ Nval.eval at' * Pt ^ 2 * Δt := by
          have := mul_le_mul_of_nonneg_left hPt2_ge1 (mul_nonneg hNval_nn hΔt_pos.le)
          linarith only [this]
        have hle : 40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt ≤
            40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Pt ^ 2 * Δt := by
          have hnn : 0 ≤ 40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt := by positivity
          have := mul_le_mul_of_nonneg_left hPt2_ge1 hnn
          linarith only [this]
        have htail_nn : 0 ≤ m0inv * (LinY.eval at' * Neps.eval at') * Pt ^ 2 * Δt := by positivity
        rw [hNoth_eq]
        linarith only [h92, hnv, hle, htail_nn]
      have hrem_nn2 : 0 ≤ Nrem.eval at' * Pt ^ 2 * Δt := by positivity
      linarith only [hA, h1_eu, h2_esu, h3_mubf, h4_cfaU, hRem_bd, hsum_nonrem, hrem_nn2]
    have hHv_t : |Hv t z| ≤ (Noth.eval at' + 2 * Nrem.eval at') * Pt ^ 2 * Δt := by
      have hνinv_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hνpos (by norm_num)]; linarith only [hν1]
      have hA : |Hv t z| ≤ |(y.state t).eps ν ρ * v t z| +
          |y.cVelWithin ν s₀ s₁ t * refFaV ν βt z| +
          |(y.state t).eps ν ρ * (y.state t).yh ν z| +
          |(y.state t).speedE ν ρ * refSdotV ν βt z| +
          2 * |rawReactRem ν ρ F T (y.state t) z| := by
        unfold Hv rawHv
        have s1 := abs_add_le ((y.state t).eps ν ρ * v t z +
            y.cVelWithin ν s₀ s₁ t * refFaV ν βt z +
            (y.state t).eps ν ρ * (y.state t).yh ν z -
            (y.state t).speedE ν ρ * refSdotV ν βt z) (ν⁻¹ * rawReactRem ν ρ F T (y.state t) z)
        have s2 := abs_sub ((y.state t).eps ν ρ * v t z +
            y.cVelWithin ν s₀ s₁ t * refFaV ν βt z +
            (y.state t).eps ν ρ * (y.state t).yh ν z) ((y.state t).speedE ν ρ * refSdotV ν βt z)
        have s3 := abs_add_le ((y.state t).eps ν ρ * v t z +
            y.cVelWithin ν s₀ s₁ t * refFaV ν βt z) ((y.state t).eps ν ρ * (y.state t).yh ν z)
        have s4 := abs_add_le ((y.state t).eps ν ρ * v t z) (y.cVelWithin ν s₀ s₁ t * refFaV ν βt z)
        have s5 : |ν⁻¹ * rawReactRem ν ρ F T (y.state t) z| ≤ 2 * |rawReactRem ν ρ F T (y.state t) z| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hνpos)]
          exact mul_le_mul_of_nonneg_right hνinv_le2 (abs_nonneg _)
        linarith only [s1, s2, s3, s4, s5]
      have hsum_nonrem : Nval.eval at' * Δt + 90 * Ng.eval at' * Pt * Δt +
          m0inv * (LinY.eval at' * Neps.eval at') * Δt +
          40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt ≤ Noth.eval at' * Pt ^ 2 * Δt := by
        have hLinY_nn : 0 ≤ LinY.eval at' := LinY.eval_nonneg hat_pos.le
        have hnv : Nval.eval at' * Δt ≤ Nval.eval at' * Pt ^ 2 * Δt := by
          have := mul_le_mul_of_nonneg_left hPt2_ge1 (mul_nonneg hNval_nn hΔt_pos.le); linarith only [this]
        have h90 : 90 * Ng.eval at' * Pt * Δt ≤ 100 * Ng.eval at' * Pt ^ 2 * Δt := by
          have := mul_le_mul_of_nonneg_left hPt_le_Pt2 (mul_nonneg hNg_nn hΔt_pos.le)
          have hnn : 0 ≤ Ng.eval at' * Pt ^ 2 * Δt := by positivity
          linarith only [this, hnn]
        have h5 : m0inv * (LinY.eval at' * Neps.eval at') * Δt ≤
            m0inv * (LinY.eval at' * Neps.eval at') * Pt ^ 2 * Δt := by
          have hnn : 0 ≤ m0inv * (LinY.eval at' * Neps.eval at') * Δt := by positivity
          have := mul_le_mul_of_nonneg_left hPt2_ge1 hnn; linarith only [this]
        have h2 : 40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt ≤
            40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Pt ^ 2 * Δt := by
          have hnn : 0 ≤ 40210 * m0inv * (LinEta.eval at' * Ng.eval at') * Δt := by positivity
          have := mul_le_mul_of_nonneg_left hPt2_ge1 hnn; linarith only [this]
        rw [hNoth_eq]
        linarith only [hnv, h90, h5, h2]
      linarith only [hA, h1_ev, h4_cfaV, h5_eyh, h2_esv, hRem_bd, hsum_nonrem]
    -- Upgrade `(Noth.eval at' + 2 * Nrem.eval at') * Pt ^ 2 * Δt` to `Hm = NH.eval as * Ps ^ 2 * Δs`
    obtain ⟨ha_le, hP_le, hΔ_le, _, _⟩ := hcyl_param t hts_cc htr.le
    have hup : (Noth.eval at' + 2 * Nrem.eval at') * Pt ^ 2 * Δt ≤ Hm := by
      have hN1 : Nsum.eval at' ≤ Nsum.eval as := Nsum.eval_mono hat_pos.le ha_le
      rw [hNsum_eval at', hNsum_eval as] at hN1
      have hPt2 : Pt ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hP_le, hPt_pos, hPs_pos]
      have hNH_eq : NH.eval as = 4 * A3 * (Noth.eval as + 2 * Nrem.eval as) := hNH_eval as
      have hN_nn : 0 ≤ Noth.eval as + 2 * Nrem.eval as :=
        add_nonneg (Noth.eval_nonneg has_pos.le) (mul_nonneg (by norm_num) (Nrem.eval_nonneg has_pos.le))
      calc (Noth.eval at' + 2 * Nrem.eval at') * Pt ^ 2 * Δt
          ≤ ((Noth.eval as + 2 * Nrem.eval as) * (4 * Ps ^ 2)) * (A3 * Δs) :=
            mul_le_mul (mul_le_mul hN1 hPt2 (sq_nonneg Pt) hN_nn) hΔ_le hΔt_pos.le (by positivity)
        _ = (4 * A3 * (Noth.eval as + 2 * Nrem.eval as)) * Ps ^ 2 * Δs := by ring
        _ = Hm := by rw [hHm_def, hNH_eq]
    exact ⟨hHu_t.trans hup, hHv_t.trans hup⟩
  -- Apply `region_local_gradient_nu` to `u` and `region_local_gradient` to `v`!
  have hdu_fin : HasDerivAt (u s) (deriv (u s) x) x := (huv_diff s hs x).1
  have hdv_fin : HasDerivAt (v s) (deriv (v s) x) x := (huv_diff s hs x).2
  have hbu : |deriv (u s) x| ≤ Culoc * (M / r + r * Hm + L₀) / √ν :=
    hlocU hνpos hν_le1
      (hu_cont.mono hdom_sub)
      (fun t ht => (huv_C2 t ht).1)
      (hdu_cont.mono hdomO_sub)
      (fun t ht z _ => ((huv_pde t ht z).1).differentiableAt.hasDerivAt)
      (hdtu_cont.mono hdomOO_sub)
      (hHu_cont.mono hdomOO_sub)
      (fun t ht z _ => (huv_pde t ht z).1.deriv)
      hA_cont hs hr_pos hcyl_cont hcyl_drift
      (fun t ht htr z hz => (hM_cyl t ht htr z hz).1)
      hHm_nn
      (fun t ht0 htr hts z hz => (hForcing_cyl t ht0 htr hts z hz).1)
      hL₀_nn
      (fun htr z hz => (hInit_cyl htr z hz).1)
      hdu_fin
  have hbv : |deriv (v s) x| ≤ Cvloc * (M / r + r * Hm + L₀) :=
    hlocV
      (hv_cont.mono hdom_sub)
      (fun t ht => (huv_C2 t ht).2)
      (hdv_cont.mono hdomO_sub)
      (fun t ht z _ => ((huv_pde t ht z).2).differentiableAt.hasDerivAt)
      (hdtv_cont.mono hdomOO_sub)
      (hHv_cont.mono hdomOO_sub)
      (fun t ht z _ => (huv_pde t ht z).2.deriv)
      hA_cont hs hr_pos hcyl_cont
      (fun t ht htr => by
        obtain ⟨h1, h2⟩ := hcyl_drift t ht htr
        have hsq1 : √ν ≤ 1 := by
          calc √ν ≤ √1 := Real.sqrt_le_sqrt hν_le1
            _ = 1 := Real.sqrt_one
        exact ⟨h1.trans (by linarith only [hsq1]), h2⟩)
      (fun t ht htr z hz => (hM_cyl t ht htr z hz).2)
      hHm_nn
      (fun t ht0 htr hts z hz => (hForcing_cyl t ht0 htr hts z hz).2)
      hL₀_nn
      (fun htr z hz => (hInit_cyl htr z hz).2)
      hdv_fin
  -- Combine `hbu` and `hbv` into `Ngrad.eval as * Ps * Δs`
  have hsqν_ge : √(1 / 2 : ℝ) ≤ √ν := Real.sqrt_le_sqrt hν1
  have hsq_pos : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hbracket : M / r + r * Hm + L₀ =
      ((A3 / cr) * Nval.eval as + cr * NH.eval as + 2 * A3 * Ninit.eval as) * Ps * Δs := by
    rw [hM_def, hHm_def, hL₀_def, hr_def]
    field_simp [hPs_pos.ne', hcr_pos.ne']
  have hbr_nn : 0 ≤ M / r + r * Hm + L₀ := by
    have := Nval.eval_nonneg has_pos.le
    have := NH.eval_nonneg has_pos.le
    have := Ninit.eval_nonneg has_pos.le
    rw [hbracket]; positivity
  have hbu' : |deriv (u s) x| ≤ (Culoc / √(1 / 2 : ℝ)) * (M / r + r * Hm + L₀) := by
    calc |deriv (u s) x| ≤ Culoc * (M / r + r * Hm + L₀) / √ν := hbu
      _ ≤ Culoc * (M / r + r * Hm + L₀) / √(1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith only [hCuloc1]) hbr_nn) hsq_pos hsqν_ge
      _ = (Culoc / √(1 / 2 : ℝ)) * (M / r + r * Hm + L₀) := by ring
  have hNgrad_eq : Ngrad.eval as =
      Ctot * ((A3 / cr) * Nval.eval as + cr * NH.eval as + 2 * A3 * Ninit.eval as) := hNgrad_eval as
  change |deriv (u s) x| + |deriv (v s) x| ≤ Ngrad.eval as * Ps * Δs
  calc |deriv (u s) x| + |deriv (v s) x|
      ≤ (Culoc / √(1 / 2 : ℝ)) * (M / r + r * Hm + L₀) + Cvloc * (M / r + r * Hm + L₀) :=
        add_le_add hbu' hbv
    _ = Ctot * (M / r + r * Hm + L₀) := by dsimp only [Ctot]; ring
    _ = Ngrad.eval as * Ps * Δs := by rw [hbracket, hNgrad_eq]; ring

end ThermoBlowup.Dyn.V
