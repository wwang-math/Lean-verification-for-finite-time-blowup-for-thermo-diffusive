/-
# The matching data at a fixed cut along curves of the physical `β` and the parameters

For the β-regularity of the constructed family (Corollary `cutv3:global-C1`) the cut is frozen at
`Ẑ = 6 log βh` while the physical `β` moves. This file supplies the derivatives along curves:

* `LambdaM_curve`: `Λ(β, a, z) = log β + log a - log P_*(a) + log ξ_z + log g(b)` along curves of
  `(β, a, z)` (joint differentiability; `∂_β Λ = 1/β`);
* `coldF_curve`: the cold data `ℓ₁, ℓ₂, ℓ₃, G_cold` of the cut `Ẑ` (the cold solutions of the shifted
  constant `c₀ + Ẑ - 6 log β`) along curves of `(β, a, z, θ)`, from the cold `C¹` theorem with the
  frozen cut: the shifted problem has the edge `1 - (Ẑ + c₀)/P` for every `β`.
-/
import ThermoBlowup.RecutMain
import ThermoBlowup.ZoneUniform

open Real Set Filter Topology Metric MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### `Λ` along curves -/

set_option maxHeartbeats 4000000 in
/-- **`Λ` along curves of `(β, a, z)`**: `Λ` is jointly differentiable, with `∂_β Λ = 1/β` and
the partial derivatives in `a` and `z`. -/
theorem LambdaM_curve (hF : ColdFamily K K') :
    ∃ A₀ ≥ (400 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ : ℝ, ∀ {β a z : ℝ → ℝ} {t₀ β' a' z' : ℝ},
      HasDerivAt β β' t₀ → HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → 0 < β t₀ → A₀ ≤ a t₀ →
      |z t₀ - c₀| ≤ 1 →
      HasDerivAt (fun t => LambdaM K K' (β t) ν c₀ (a t) (z t))
        (β' / β t₀ + deriv (fun x => LambdaM K K' (β t₀) ν c₀ x (z t₀)) (a t₀) * a' +
          deriv (fun y => LambdaM K K' (β t₀) ν c₀ (a t₀) y) (z t₀) * z') t₀ := by
  obtain ⟨Y, Y', hY⟩ := hF.exists_varFamily
  obtain ⟨b₁, hb₁9, hb₁⟩ := hF.large_b_facts hY
  refine ⟨max 400 (4 * b₁ ^ 2), le_max_left _ _, ?_⟩
  intro ν hν c₀ β a z t₀ β' a' z' hβ ha hz hβ0 hA hz1
  obtain ⟨a₀, ha₀⟩ : ∃ s, s = a t₀ := ⟨_, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ s, s = z t₀ := ⟨_, rfl⟩
  rw [← ha₀] at hA ⊢
  rw [← hz₀] at hz1 ⊢
  have ha400 : 400 ≤ a₀ := le_trans (le_max_left _ _) hA
  have hab : 4 * b₁ ^ 2 ≤ a₀ := le_trans (le_max_right _ _) hA
  have ha0 : 0 < a₀ := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hP270, -, -⟩ := Pstar_large ha400
  have hP0 : 0 < Pstar a₀ := by nlinarith
  -- `ξ ≥ 1/2` and `b ≥ b₁`
  have hz1' := abs_le.mp hz1
  have hζ2 : 1 / 2 ≤ xiM c₀ a₀ z₀ := by
    show 1 / 2 ≤ 1 + (z₀ - c₀) / Pstar a₀
    have h2 : -1 / Pstar a₀ ≤ (z₀ - c₀) / Pstar a₀ := div_le_div_of_nonneg_right hz1'.1 hP0.le
    have e : -1 / Pstar a₀ = -(1 / Pstar a₀) := by ring
    have h3 : 1 / Pstar a₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
    linarith
  have hr : 2 * b₁ ≤ √(a₀ / ν) := by
    have h1 : (2 * b₁) ^ 2 ≤ a₀ / ν := by
      rw [le_div_iff₀ hν0]; nlinarith [hν.2, sq_nonneg b₁]
    calc 2 * b₁ = √((2 * b₁) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √(a₀ / ν) := Real.sqrt_le_sqrt h1
  have hbb : b₁ ≤ bM ν c₀ a₀ z₀ := by
    show b₁ ≤ xiM c₀ a₀ z₀ * √(a₀ / ν)
    have h0 : 0 ≤ √(a₀ / ν) := Real.sqrt_nonneg _
    nlinarith
  obtain ⟨-, -, -, hgd, -⟩ := hb₁ _ hbb
  -- joint differentiability of `G(a, z) = Λ - log β`
  let G : ℝ × ℝ → ℝ := fun p => log p.1 - log (Pstar p.1) +
    log (1 + (p.2 - c₀) / Pstar p.1) + log (gK K K' ((1 + (p.2 - c₀) / Pstar p.1) * √(p.1 / ν)))
  have hP1 : DifferentiableAt ℝ Pstar a₀ := (hasDerivAt_Pstar ha0).differentiableAt
  have hPd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Pstar p.1) (a₀, z₀) :=
    DifferentiableAt.comp (g := Pstar) (f := Prod.fst) (a₀, z₀) hP1 differentiableAt_fst
  have hξd : DifferentiableAt ℝ (fun p : ℝ × ℝ => 1 + (p.2 - c₀) / Pstar p.1) (a₀, z₀) := by
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.add (differentiableAt_const _)
    apply DifferentiableAt.mul (differentiableAt_snd.sub_const c₀)
    exact DifferentiableAt.inv hPd hP0.ne'
  have hsd : DifferentiableAt ℝ (fun p : ℝ × ℝ => √(p.1 / ν)) (a₀, z₀) := by
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.sqrt (differentiableAt_fst.mul_const ν⁻¹)
    exact (mul_pos ha0 (inv_pos.mpr hν0)).ne'
  have hin : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => (1 + (p.2 - c₀) / Pstar p.1) * √(p.1 / ν)) (a₀, z₀) := hξd.mul hsd
  have hGd : DifferentiableAt ℝ G (a₀, z₀) := by
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => log p.1) (a₀, z₀) :=
      differentiableAt_fst.log ha0.ne'
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => log (Pstar p.1)) (a₀, z₀) :=
      hPd.log hP0.ne'
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => log (1 + (p.2 - c₀) / Pstar p.1)) (a₀, z₀) :=
      hξd.log (by
        have : 1 / 2 ≤ 1 + (z₀ - c₀) / Pstar a₀ := hζ2
        simp only
        linarith)
    have h4 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
        log (gK K K' ((1 + (p.2 - c₀) / Pstar p.1) * √(p.1 / ν)))) (a₀, z₀) :=
      DifferentiableAt.comp (g := fun b => log (gK K K' b)) (a₀, z₀) hgd hin
    exact ((h1.sub h2).add h3).add h4
  set G' := fderiv ℝ G (a₀, z₀) with hG'
  have hGf : HasFDerivAt G G' (a₀, z₀) := hGd.hasFDerivAt
  have hΛG : ∀ b x y : ℝ, LambdaM K K' b ν c₀ x y = log b + G (x, y) := by
    intro b x y
    simp only [LambdaM, G, xiM, bM]
    ring
  -- the partial derivatives
  have hpa : HasDerivAt (fun x => LambdaM K K' (β t₀) ν c₀ x z₀) (G' (1, 0)) a₀ := by
    have h1 : HasDerivAt (fun x : ℝ => ((x, z₀) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) a₀ :=
      (hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ z₀)
    have h := (HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') a₀ hGf h1).const_add
      (log (β t₀))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [hΛG, Function.comp_apply]
  have hpz : HasDerivAt (fun y => LambdaM K K' (β t₀) ν c₀ a₀ y) (G' (0, 1)) z₀ := by
    have h1 : HasDerivAt (fun y : ℝ => ((a₀, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) z₀ :=
      (hasDerivAt_const z₀ a₀).prodMk (hasDerivAt_id z₀)
    have h := (HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') z₀ hGf h1).const_add
      (log (β t₀))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [hΛG, Function.comp_apply]
  have hlin : G' (a', z') = a' * G' (1, 0) + z' * G' (0, 1) := by
    have e : ((a', z') : ℝ × ℝ) = a' • ((1 : ℝ), (0 : ℝ)) + z' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- the curve
  have hcur : HasDerivAt (fun t => G (a t, z t)) (G' (a', z')) t₀ := by
    have hc : HasDerivAt (fun t => ((a t, z t) : ℝ × ℝ)) (a', z') t₀ := ha.prodMk hz
    have hGf' : HasFDerivAt G G' (a t₀, z t₀) := by rw [← ha₀, ← hz₀]; exact hGf
    exact HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') t₀ hGf' hc
  have hlogβ : HasDerivAt (fun t => log (β t)) (β' / β t₀) t₀ := hβ.log hβ0.ne'
  have h := hlogβ.add hcur
  rw [hpa.deriv, hpz.deriv]
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [hΛG, Pi.add_apply]
  · rw [hlin]; ring

/-! ### The cold data of a fixed cut along curves -/

set_option maxHeartbeats 32000000 in
/-- **The cold data of the cut `Ẑ = 6 log βh` along curves of `(β, a, z, θ)`** (the physical `β`
moving, the cut fixed): the cold solutions of the shifted constants `c₀ + Ẑ - 6 log β` all have
the edge `1 - (Ẑ + c₀)/P`, so the cold `C¹` theorem with the cut frozen at `6 log β(t₀)` and the
constant `c₀ + Ẑ - 6 log β(t₀)` applies (shift invariance of the Kummer data); the bounds are those
of `coldregv3:edge-az`, `coldregv3:edge-other`, `coldregv3:centroid`. -/
theorem coldF_curve (hF : ColdFamily K K') (C₀ : ℝ) :
    ∃ β₁ : ℝ, ∀ βh : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {β a z θ : ℝ → ℝ} {t₀ β' a' z' θ' : ℝ},
      HasDerivAt β β' t₀ → HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt θ θ' t₀ →
      β₁ ≤ β t₀ → |cutZ βh - cutZ (β t₀)| < 1 → |a t₀ - mAc K K' (β t₀) ν| < 1 →
      |z t₀ - innerC0| < 1 → coldQ ν (a t₀) (θ t₀) < C₀ / β t₀ ^ 6 →
      (∃ D, HasDerivAt (fun t => cL1F K K' ν (β t) βh (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * coldQ ν (a t₀) (θ t₀) * (|θ'| + |β'| / β t₀))) ∧
      (∃ D, HasDerivAt (fun t => cL2F K K' ν (β t) βh (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * coldQ ν (a t₀) (θ t₀) * (|θ'| + |β'| / β t₀))) ∧
      (∃ D, HasDerivAt (fun t => cL3F K K' ν (β t) βh (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * coldQ ν (a t₀) (θ t₀) * (|θ'| + |β'| / β t₀))) ∧
      (∃ D, HasDerivAt (fun t => cGF K K' ν (β t) βh (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (β t₀ * Pstar (a t₀) * coldQ ν (a t₀) (θ t₀))) := by
  obtain ⟨βE, hE⟩ := hF.cold_region_edge_unif (|innerC0| + 1) C₀
  obtain ⟨βC, hC⟩ := hF.cold_region_C1_unif (|innerC0| + 1) C₀
  obtain ⟨βm, hA100, hβm1, hroot⟩ := hF.coldA_spec
  refine ⟨max (max βE βC) (βm + 1) + 800 * |C₀| + 2, ?_⟩
  intro βh ν hν β a z θ t₀ β' a' z' θ' hβ ha hz hθ hβ₁ hcut hac hzc hq
  have hm1 := le_max_left (max βE βC) (βm + 1)
  have hm2 := le_max_right (max βE βC) (βm + 1)
  have hm3 := le_max_left βE βC
  have hm4 := le_max_right βE βC
  have hC0 := abs_nonneg C₀
  have hβC : βC ≤ β t₀ := by linarith
  have hβm : βm < β t₀ := by linarith
  have hb0 : 0 < β t₀ := by linarith
  -- continuity at `t₀`
  have cβ : ContinuousAt β t₀ := hβ.continuousAt
  have cZ : ContinuousAt (fun t => cutZ (β t)) t₀ := by
    unfold cutZ; exact continuousAt_const.mul (cβ.log hb0.ne')
  obtain ⟨D, hD, -⟩ := (hroot ν hν innerC0 (β t₀) hβm).2.2.2.2.2.1
  have cac : ContinuousAt (fun t => mAc K K' (β t) ν) t₀ :=
    ContinuousAt.comp (g := acRoot K K' ν innerC0 (coldA K K')) hD.continuousAt cβ
  have ha0 : 0 < a t₀ := by
    have h1 := (hroot ν hν innerC0 (β t₀) hβm).2.1
    have h2 : 100 ≤ coldA K K' := hA100
    have := (abs_lt.mp hac).1
    have hmAc : mAc K K' (β t₀) ν = acRoot K K' ν innerC0 (coldA K K') (β t₀) := rfl
    linarith
  have cP : ContinuousAt (fun t => Pstar (a t)) t₀ :=
    ContinuousAt.comp (g := Pstar) (hasDerivAt_Pstar ha0).continuousAt ha.continuousAt
  have hP0 : 0 < Pstar (a t₀) := Pstar_pos ha0
  have hν0 : 0 < ν := by linarith [hν.1]
  have cq : ContinuousAt (fun t => coldQ ν (a t) (θ t)) t₀ := by
    unfold coldQ
    exact (hθ.continuousAt.rexp).div (continuousAt_const.mul (cP.pow 2))
      (by positivity)
  have cC : ContinuousAt (fun t => C₀ / β t ^ 6) t₀ :=
    continuousAt_const.div (cβ.pow 6) (pow_ne_zero 6 hb0.ne')
  -- the conditions near `t₀`
  have ev1 : ∀ᶠ t in 𝓝 t₀, max (max βE βC) (βm + 1) + 800 * |C₀| + 1 < β t :=
    cβ.eventually (eventually_gt_nhds (by linarith))
  have ev2 : ∀ᶠ t in 𝓝 t₀, |cutZ βh - cutZ (β t)| < 1 :=
    ((continuousAt_const.sub cZ).abs).eventually (eventually_lt_nhds hcut)
  have ev3 : ∀ᶠ t in 𝓝 t₀, |a t - mAc K K' (β t) ν| < 1 :=
    ((ha.continuousAt.sub cac).abs).eventually (eventually_lt_nhds hac)
  have ev4 : ∀ᶠ t in 𝓝 t₀, |z t - innerC0| < 1 :=
    ((hz.continuousAt.sub continuousAt_const).abs).eventually (eventually_lt_nhds hzc)
  have ev5 : ∀ᶠ t in 𝓝 t₀, 0 < C₀ / β t ^ 6 - coldQ ν (a t) (θ t) :=
    (cC.sub cq).eventually (eventually_gt_nhds (by
      show 0 < C₀ / β t₀ ^ 6 - coldQ ν (a t₀) (θ t₀)
      linarith))
  -- the cold solutions of the shifted constants
  have hsol : ∀ᶠ t in 𝓝 t₀, ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
      (z t + (cutZ βh - cutZ (β t))) (θ t)
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
        (z t + (cutZ βh - cutZ (β t))) (θ t)).1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
        (z t + (cutZ βh - cutZ (β t))) (θ t)).2.1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
        (z t + (cutZ βh - cutZ (β t))) (θ t)).2.2.1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
        (z t + (cutZ βh - cutZ (β t))) (θ t)).2.2.2 := by
    filter_upwards [ev1, ev2, ev3, ev4, ev5] with t h1 h2 h3 h4 h5
    have hc : |innerC0 + (cutZ βh - cutZ (β t))| ≤ |innerC0| + 1 :=
      (abs_add_le _ _).trans (by linarith)
    have hβt : βE ≤ β t := by linarith
    refine (coldSol_spec (hE _ hc (β t) hβt ν hν (a t) _ (θ t) ?_ ?_ ?_)).1
    · rw [acRoot_congr K K' ν (innerC0 + (cutZ βh - cutZ (β t))) innerC0]; exact h3.le
    · rw [add_sub_add_right_eq_sub]; exact h4.le
    · have : coldQ ν (a t) (θ t) ≤ C₀ / β t ^ 6 := by linarith
      exact this
  have hcls : ∀ᶠ t in 𝓝 t₀, ColdClass ν (a t)
      (muK K ν (innerC0 + (cutZ βh - cutZ (β t₀))) (a t) (z t + (cutZ βh - cutZ (β t₀))))
      (ellZ (innerC0 + (cutZ βh - cutZ (β t₀))) (cutZ (β t₀)) (a t)) (β t) (θ t)
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
        (z t + (cutZ βh - cutZ (β t))) (θ t)).1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
        (z t + (cutZ βh - cutZ (β t))) (θ t)).2.1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
        (z t + (cutZ βh - cutZ (β t))) (θ t)).2.2.1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ (β t))) (β t) (a t)
        (z t + (cutZ βh - cutZ (β t))) (θ t)).2.2.2 := by
    filter_upwards [hsol, ev1, ev5] with t hS h1 h5
    have hb1 : 1 ≤ β t := by linarith
    have hb0' : 0 < β t := by linarith
    have hq8 : 800 * β t * coldQ ν (a t) (θ t) ≤ 1 := by
      have hq' : coldQ ν (a t) (θ t) ≤ C₀ / β t ^ 6 := by linarith
      have h5' : β t ≤ β t ^ 5 := by
        calc β t = β t ^ 1 := (pow_one _).symm
          _ ≤ β t ^ 5 := pow_le_pow_right₀ hb1 (by norm_num)
      have k1 : 800 * β t * coldQ ν (a t) (θ t) ≤ 800 * β t * (C₀ / β t ^ 6) :=
        mul_le_mul_of_nonneg_left hq' (by positivity)
      have k2 : 800 * β t * (C₀ / β t ^ 6) = 800 * C₀ / β t ^ 5 := by field_simp
      have k3 : 800 * C₀ / β t ^ 5 ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [le_abs_self C₀]
      linarith
    have hcl := hS.toClass hq8
    have e1 : muK K ν (innerC0 + (cutZ βh - cutZ (β t))) (a t) (z t + (cutZ βh - cutZ (β t))) =
        muK K ν (innerC0 + (cutZ βh - cutZ (β t₀))) (a t) (z t + (cutZ βh - cutZ (β t₀))) := by
      rw [muK_shift, muK_shift]
    have e2 : ellZ (innerC0 + (cutZ βh - cutZ (β t))) (cutZ (β t)) (a t) =
        ellZ (innerC0 + (cutZ βh - cutZ (β t₀))) (cutZ (β t₀)) (a t) := by
      unfold ellZ; ring
    rw [e1, e2] at hcl
    exact hcl
  -- the cold `C¹` theorem with the frozen cut
  have hc₀' : |innerC0 + (cutZ βh - cutZ (β t₀))| ≤ |innerC0| + 1 :=
    (abs_add_le _ _).trans (by linarith)
  have hzev : ∀ᶠ t in 𝓝 t₀,
      |z t + (cutZ βh - cutZ (β t₀)) - (innerC0 + (cutZ βh - cutZ (β t₀)))| ≤ 1 := by
    filter_upwards [ev4] with t h
    rw [add_sub_add_right_eq_sub]; exact h.le
  have hz' : HasDerivAt (fun t => z t + (cutZ βh - cutZ (β t₀))) z' t₀ :=
    hz.add_const _
  obtain ⟨-, hfam⟩ := hC (innerC0 + (cutZ βh - cutZ (β t₀))) hc₀' ν hν (a := a)
    (z := fun t => z t + (cutZ βh - cutZ (β t₀))) (θ := θ) (β := β) (t₀ := t₀) (a' := a')
    (z' := z') (θ' := θ') (β' := β') hβC
    (by rw [acRoot_congr K K' ν (innerC0 + (cutZ βh - cutZ (β t₀))) innerC0]; exact hac.le)
    hzev hq.le ha hz' hθ hβ
  obtain ⟨-, -, -, ⟨D₁, hD₁, hb₁⟩, ⟨D₂, hD₂, hb₂⟩, ⟨D₃, hD₃, hb₃⟩, ⟨DG, hDG, hbG⟩, -⟩ :=
    hfam _ _ _ _ hcls
  -- the identities of the data
  have eℓ : ∀ t, ellZ innerC0 (cutZ βh) (a t) =
      ellZ (innerC0 + (cutZ βh - cutZ (β t₀))) (cutZ (β t₀)) (a t) := by
    intro t; unfold ellZ; ring
  have eK : ∀ t, UKc' K K' ν innerC0 (a t) (z t) (xiM innerC0 (a t) (z t)) =
      UKc' K K' ν (innerC0 + (cutZ βh - cutZ (β t₀))) (a t) (z t + (cutZ βh - cutZ (β t₀)))
        (xiM (innerC0 + (cutZ βh - cutZ (β t₀))) (a t) (z t + (cutZ βh - cutZ (β t₀)))) := by
    intro t; rw [xiM_shift, UKc'_shift]
  have ez : ∀ t, z t + cutZ βh = z t + (cutZ βh - cutZ (β t₀)) + cutZ (β t₀) := by
    intro t; ring
  refine ⟨⟨D₁, hD₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_), ?_⟩,
    ⟨D₂, hD₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_), ?_⟩,
    ⟨D₃, hD₃.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_), ?_⟩,
    ⟨DG, hDG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_), ?_⟩⟩
  · simp only
    rw [cL1F_eq, eℓ, eK, ez]
  · simpa only [coldQ] using hb₁
  · simp only
    rw [cL2F_eq, eℓ, ez]
  · simpa only [coldQ] using hb₂
  · simp only
    rw [cL3F_eq, eℓ]
  · simpa only [coldQ] using hb₃
  · simp only
    rw [cGF_eq, eℓ]
  · simpa only [coldQ] using hbG

end ThermoBlowup
