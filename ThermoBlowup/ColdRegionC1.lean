/-
# Theorem `coldregv3:theorem`: the parameter derivatives, in the paper's form

This file states the derivative assertions of Theorem `coldregv3:theorem` in the paper's regime
`|a - a_c(β)| ≤ 1`, `|z - c₀| < 1`, `q = e^θ/(νP²) ≤ C₀β⁻⁶`, with the cut `Z = 6 log β` held
fixed for the derivatives. Along any differentiable curve `t ↦ (a, z, θ, β)` (the paper's
directions are `p = a`, `p = z`, `p = θ`, and `p = D_β`, i.e. `β' = β`), the class solutions exist
near the base point (`exists_class_curve`) and every family of them satisfies
* `coldregv3:correction-derivatives`: `‖∂χ‖ ≤ CHq`, `‖∂φ‖ ≤ CHβq`, `|∂ψ(ℓ)| ≤ CHPq`,
  `|∂(I(ℓ)/P)| ≤ CHβq`, with `H = aZ(|a'| + |z'|) + |θ'| + |β'|/β` (the paper's `H_p`:
  `H = aZ` for `p = a, z`, `H = 1` for `p = θ, D_β`);
* `coldregv3:edge-az`, `coldregv3:edge-other`: `|∂e_i| ≤ C((aZ/P)(|a'| + |z'|) + βq(|θ'| + |β'|/β))`;
* `coldregv3:centroid`: `|∂G_cold| ≤ CHβPq`, and `aZ·βPq ≤ β⁻³`.
The constant is `C = 10⁸`. The input `|∂_aμ| + |∂_zμ| ≤ Cμ` of `coldregv3:inputs` is proved here
in the form `|∂μ| ≤ 2μ(|a'| + |z'|)` along curves (`mu_curve`, from the joint differentiability of
`μ_K(a, z)` and `ColdFamily.matching_derivatives'`).
-/
import ThermoBlowup.ColdEdgeC1

open Real Set Filter Topology Metric

namespace ThermoBlowup

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- `μ_K(a, z) > 0` for `a ≥ 400`, `|z - c₀| ≤ 1`. -/
lemma muK_pos (hF : ColdFamily K K') {ν c₀ a z : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (ha : 400 ≤ a) (hz : |z - c₀| ≤ 1) : 0 < muK K ν c₀ a z := by
  obtain ⟨hP270, -, -⟩ := Pstar_large ha
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hP0 : 0 < Pstar a := by nlinarith
  have hz1 := abs_le.mp hz
  have hζ2 : 1 / 2 ≤ xiM c₀ a z := by
    show 1 / 2 ≤ 1 + (z - c₀) / Pstar a
    have h2 : -1 / Pstar a ≤ (z - c₀) / Pstar a := div_le_div_of_nonneg_right hz1.1 hP0.le
    have e : -1 / Pstar a = -(1 / Pstar a) := by ring
    have h3 : 1 / Pstar a ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
    linarith
  have hr20 : 20 ≤ √(a / ν) := by
    rw [show (20 : ℝ) = √400 by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hν0]; nlinarith [hν.2]
  have hb1 : 1 ≤ bM ν c₀ a z := by
    show 1 ≤ xiM c₀ a z * √(a / ν)
    nlinarith
  obtain ⟨hσmem, -⟩ := hF.sigmaOf_spec hb1
  exact mul_pos ha0 hσmem.1

/-- **`|∂μ| ≤ 2μ` along curves** (the input `|∂_aμ| + |∂_zμ| ≤ Cμ` of `coldregv3:inputs`):
`μ_K(a, z)` is jointly differentiable in `(a, z)`, its partial derivatives are those of
`ColdFamily.matching_derivatives'`, and along any differentiable curve `t ↦ (a, z)` its derivative
is at most `2μ(|a'| + |z'|)`. -/
lemma mu_curve (hF : ColdFamily K K') :
    ∃ A ≥ (400 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ : ℝ, ∀ {a z : ℝ → ℝ} {t₀ a' z' : ℝ},
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → A ≤ a t₀ → |z t₀ - c₀| ≤ 1 →
      ∃ μ', HasDerivAt (fun t => muK K ν c₀ (a t) (z t)) μ' t₀ ∧
        |μ'| ≤ 2 * muK K ν c₀ (a t₀) (z t₀) * (|a'| + |z'|) := by
  obtain ⟨A₀, -, hmd⟩ := hF.matching_derivatives'
  refine ⟨max A₀ 400, le_max_right _ _, ?_⟩
  intro ν hν c₀ a z t₀ a' z' ha hz hA hz1
  obtain ⟨a₀, ha₀⟩ : ∃ s, s = a t₀ := ⟨_, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ s, s = z t₀ := ⟨_, rfl⟩
  rw [← ha₀] at hA ⊢
  rw [← hz₀] at hz1 ⊢
  have hA0 : A₀ ≤ a₀ := le_trans (le_max_left _ _) hA
  have ha400 : 400 ≤ a₀ := le_trans (le_max_right _ _) hA
  have ha0 : 0 < a₀ := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hP270, -, -⟩ := Pstar_large ha400
  have hP0 : 0 < Pstar a₀ := by nlinarith
  have hμ0 : 0 < muK K ν c₀ a₀ z₀ := muK_pos hF hν ha400 hz1
  -- `b > 1`
  have hz1' := abs_le.mp hz1
  have hζ2 : 1 / 2 ≤ xiM c₀ a₀ z₀ := by
    show 1 / 2 ≤ 1 + (z₀ - c₀) / Pstar a₀
    have h2 : -1 / Pstar a₀ ≤ (z₀ - c₀) / Pstar a₀ := div_le_div_of_nonneg_right hz1'.1 hP0.le
    have e : -1 / Pstar a₀ = -(1 / Pstar a₀) := by ring
    have h3 : 1 / Pstar a₀ ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
    linarith
  have hr20 : 20 ≤ √(a₀ / ν) := by
    rw [show (20 : ℝ) = √400 by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hν0]; nlinarith [hν.2]
  have hb1 : 1 < bM ν c₀ a₀ z₀ := by
    show 1 < xiM c₀ a₀ z₀ * √(a₀ / ν)
    nlinarith
  -- joint differentiability
  let G : ℝ × ℝ → ℝ := fun p => p.1 * sigmaOf K ((1 + (p.2 - c₀) / Pstar p.1) * √(p.1 / ν))
  have hGd : DifferentiableAt ℝ G (a₀, z₀) := by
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
    have hσd : DifferentiableAt ℝ (sigmaOf K) (bM ν c₀ a₀ z₀) :=
      (hF.hasDerivAt_sigmaOf hb1).differentiableAt
    have hin : DifferentiableAt ℝ
        (fun p : ℝ × ℝ => (1 + (p.2 - c₀) / Pstar p.1) * √(p.1 / ν)) (a₀, z₀) := hξd.mul hsd
    apply DifferentiableAt.mul differentiableAt_fst
    exact DifferentiableAt.comp (g := sigmaOf K) (a₀, z₀) hσd hin
  set G' := fderiv ℝ G (a₀, z₀) with hG'
  have hGf : HasFDerivAt G G' (a₀, z₀) := hGd.hasFDerivAt
  -- the partial derivatives
  obtain ⟨-, -, ⟨Ma, hMa, hMab⟩, ⟨Mz, hMz, hMzb⟩⟩ := hmd ν hν c₀ 0 z₀ a₀ hA0 hz1
  have hpa : HasDerivAt (fun x => muK K ν c₀ x z₀) (G' (1, 0)) a₀ := by
    have h1 : HasDerivAt (fun x : ℝ => ((x, z₀) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) a₀ :=
      (hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ z₀)
    have h := HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') a₀ hGf h1
    exact h
  have hpz : HasDerivAt (fun y => muK K ν c₀ a₀ y) (G' (0, 1)) z₀ := by
    have h1 : HasDerivAt (fun y : ℝ => ((a₀, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) z₀ :=
      (hasDerivAt_const z₀ a₀).prodMk (hasDerivAt_id z₀)
    have h := HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') z₀ hGf h1
    exact h
  have eMa : G' (1, 0) = Ma := hpa.unique hMa
  have eMz : G' (0, 1) = Mz := hpz.unique hMz
  have hlin : G' (a', z') = a' * G' (1, 0) + z' * G' (0, 1) := by
    have e : ((a', z') : ℝ × ℝ) = a' • ((1 : ℝ), (0 : ℝ)) + z' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- the bounds `|∂_aμ|, |∂_zμ| ≤ 2μ`
  have hMa2 : |Ma| ≤ 2 * muK K ν c₀ a₀ z₀ := by
    have f1 : 1 / 2 ≤ 1 / (2 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [hν.2]
    have f2 : 1 / (2 * ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [hν.1]
    have f3 : 0 ≤ 3 / (2 * a₀) := by positivity
    have f4 : 3 / (2 * a₀) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have e3 : 1 / a₀ ^ 2 ≤ 1 / 160000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have e4 : a₀ / Pstar a₀ ≤ 1 / 100000 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
    have e : -1 / (2 * ν) = -(1 / (2 * ν)) := by ring
    have h3 : |-1 / (2 * ν) + 3 / (2 * a₀)| ≤ 1 := by
      rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := abs_sub_abs_le_abs_sub (Ma / muK K ν c₀ a₀ z₀) (-1 / (2 * ν) + 3 / (2 * a₀))
    have h1 : |Ma / muK K ν c₀ a₀ z₀| ≤ 2 := by linarith
    rw [abs_div, abs_of_pos hμ0, div_le_iff₀ hμ0] at h1
    linarith
  have hMz2 : |Mz| ≤ 2 * muK K ν c₀ a₀ z₀ := by
    rw [div_le_iff₀ hμ0] at hMzb
    have h1 : 400 * a₀ / Pstar a₀ ≤ 1 := by rw [div_le_one hP0]; nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hμ0.le
    linarith
  -- along the curve
  have hGf' : HasFDerivAt G G' (a t₀, z t₀) := by rw [← ha₀, ← hz₀]; exact hGf
  refine ⟨a' * Ma + z' * Mz, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => ((a t, z t) : ℝ × ℝ)) (a', z') t₀ := ha.prodMk hz
    have h := HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') t₀ hGf' h1
    rw [hlin, eMa, eMz] at h
    exact h
  · have h1 := abs_add_le (a' * Ma) (z' * Mz)
    rw [abs_mul, abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hMa2 (abs_nonneg a')
    have h3 := mul_le_mul_of_nonneg_left hMz2 (abs_nonneg z')
    linarith

set_option maxHeartbeats 1000000 in
/-- **The class family exists along a curve** (with the cut `Z` held fixed): near a parameter
point of the regime, `ColdData` and the smallness conditions of `ColdData.cold_bvp` hold at all
nearby parameters, so class solutions exist there. -/
theorem exists_class_curve (hF : ColdFamily K K') {ν c₀ Z : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    {a z θ β : ℝ → ℝ} {t₀ : ℝ} (hac : ContinuousAt a t₀) (hzc : ContinuousAt z t₀)
    (hθc : ContinuousAt θ t₀) (hβc : ContinuousAt β t₀)
    (ha400 : 400 < a t₀) (hz0 : ∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1) (hh0 : 64 < z t₀ + Z) (hZ0 : 0 ≤ Z + c₀)
    (hZ1 : Z + c₀ < 7 * a t₀) (hβ0 : 0 < β t₀)
    (hq : 20000 * (1 + β t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) < 1) :
    ∃ U U' w w' : ℝ → ℝ → ℝ, ∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
      (ellZ c₀ Z (a t)) (β t) (θ t) (U t) (U' t) (w t) (w' t) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a t₀ := by linarith
  obtain ⟨hP270, -, -⟩ := Pstar_large ha400.le
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = exp (θ t₀) / (ν * Pstar (a t₀) ^ 2) := ⟨_, rfl⟩
  rw [← hq₀] at hq
  have hq0 : 0 < q₀ := by rw [hq₀]; positivity
  have he1 : exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < exp 1 := exp_pos 1
  have hβq : 0 < β t₀ * q₀ := mul_pos hβ0 hq0
  have hq1 : 20000 * q₀ < 1 := by nlinarith
  have hq2 : 20000 * (β t₀ * q₀) < 1 := by nlinarith
  have hPc0 : ContinuousAt Pstar (a t₀) := (hasDerivAt_Pstar ha0).continuousAt
  have ev_a : ∀ᶠ t in 𝓝 t₀, 400 ≤ a t :=
    (hac.tendsto.eventually (lt_mem_nhds ha400)).mono fun t h => h.le
  have ev_z : ∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1 := by
    exact hz0
  have ev_h : ∀ᶠ t in 𝓝 t₀, 64 ≤ z t + Z := by
    have : ContinuousAt (fun t => z t + Z) t₀ := by fun_prop
    exact (this.tendsto.eventually (lt_mem_nhds hh0)).mono fun t h => h.le
  have ev_Z : ∀ᶠ t in 𝓝 t₀, Z + c₀ ≤ 7 * a t := by
    have : ContinuousAt (fun t => 7 * a t) t₀ := by fun_prop
    exact (this.tendsto.eventually (lt_mem_nhds hZ1)).mono fun t h => h.le
  have ev_β : ∀ᶠ t in 𝓝 t₀, 0 < β t := hβc.tendsto.eventually (lt_mem_nhds hβ0)
  have hS1v : 9 * exp (θ t₀ + 1) * 16 / (ν * Pstar (a t₀) ^ 2) < 1 / 2 := by
    have e : 9 * exp (θ t₀ + 1) * 16 / (ν * Pstar (a t₀) ^ 2) = 144 * exp 1 * q₀ := by
      rw [hq₀, exp_add]; ring
    rw [e]; nlinarith
  have hS2v : 27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 < 1 / 2 := by
    have e : 27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 =
        432 * exp 1 * ν * (β t₀ * q₀) := by
      rw [hq₀, exp_add]; field_simp; norm_num
    rw [e]
    have : exp 1 * ν ≤ exp 1 := by nlinarith [hν.2]
    nlinarith
  have ev_S : ∀ᶠ t in 𝓝 t₀, 9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2) ≤ 1 / 2 ∧
      27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2 ≤ 1 / 2 := by
    have hden1 : ν * Pstar (a t₀) ^ 2 ≠ 0 := (mul_pos hν0 (pow_pos hP0 2)).ne'
    have hden2 : Pstar (a t₀) ^ 2 ≠ 0 := (pow_pos hP0 2).ne'
    have c1 : ContinuousAt (fun t => 9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2)) t₀ :=
      (by fun_prop : ContinuousAt (fun t => 9 * exp (θ t + 1) * 16) t₀).div
        (by fun_prop : ContinuousAt (fun t => ν * Pstar (a t) ^ 2) t₀) hden1
    have c2 : ContinuousAt (fun t => 27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2) t₀ :=
      (by fun_prop : ContinuousAt (fun t => 27 * β t * exp (θ t + 1) * 16) t₀).div
        (by fun_prop : ContinuousAt (fun t => Pstar (a t) ^ 2) t₀) hden2
    filter_upwards [c1.tendsto.eventually (gt_mem_nhds hS1v),
      c2.tendsto.eventually (gt_mem_nhds hS2v)] with t h1 h2
    exact ⟨h1.le, h2.le⟩
  -- a class solution at every good parameter
  have hex : ∀ t, ∃ X : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ),
      (400 ≤ a t ∧ |z t - c₀| ≤ 1 ∧ 64 ≤ z t + Z ∧ Z + c₀ ≤ 7 * a t ∧ 0 < β t ∧
        9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2) ≤ 1 / 2 ∧
        27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2 ≤ 1 / 2) →
      ColdClass ν (a t) (muK K ν c₀ (a t) (z t)) (ellZ c₀ Z (a t)) (β t) (θ t)
        X.1 X.2.1 X.2.2.1 X.2.2.2 := by
    intro t
    by_cases hc : 400 ≤ a t ∧ |z t - c₀| ≤ 1 ∧ 64 ≤ z t + Z ∧ Z + c₀ ≤ 7 * a t ∧ 0 < β t ∧
        9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2) ≤ 1 / 2 ∧
        27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2 ≤ 1 / 2
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
      have hD := (hF.coldDataH_regimeZ hν h1 h3 hZ0 h4 h2).1
      obtain ⟨U₀, U₀', w₀, w₀', hode, hU0, hU'0, hw'0, hwℓ, hφb, -⟩ := hD.cold_bvp h5 h6 h7
      have hφ1 : 18 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2 ≤ 1 := by
        have e : 18 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2 =
            2 / 3 * (27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2) := by ring
        rw [e]; linarith
      exact ⟨(U₀, U₀', w₀, w₀'), fun _ => ⟨hode, hU0, hU'0, hw'0, hwℓ,
        fun ξ hξ => ⟨(hφb ξ hξ).1, (hφb ξ hξ).2.trans hφ1⟩⟩⟩
    · exact ⟨(0, 0, 0, 0), fun h => absurd h hc⟩
  choose X hX using hex
  refine ⟨fun t => (X t).1, fun t => (X t).2.1, fun t => (X t).2.2.1, fun t => (X t).2.2.2, ?_⟩
  filter_upwards [ev_a, ev_z, ev_h, ev_Z, ev_β, ev_S] with t h1 h2 h3 h4 h5 h6
  exact hX t ⟨h1, h2, h3, h4, h5, h6.1, h6.2⟩

set_option maxHeartbeats 4000000 in
/-- **Theorem `coldregv3:theorem`, the derivative assertions** (`coldregv3:correction-derivatives`,
`coldregv3:edge-az`, `coldregv3:edge-other`, `coldregv3:centroid`) in the paper's regime, with the
cut `Z = 6 log β` held fixed and `C = 10⁸`: for every sufficiently large `β`, along every
differentiable curve of `(a, z, θ, β)` through a point with `|a - a_c(β)| ≤ 1`, `|z - c₀| < 1`,
`q ≤ C₀β⁻⁶`, the class solutions exist near the point, and every family of them is differentiable
along the curve with the paper's bounds. -/
theorem cold_region_C1_unif (hF : ColdFamily K K') (M C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ c₀ : ℝ, |c₀| ≤ M → ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {a z θ β : ℝ → ℝ} {t₀ a' z' θ' β' : ℝ},
      β₀ ≤ β t₀ → |a t₀ - acRoot K K' ν c₀ (coldA K K') (β t₀)| ≤ 1 →
      (∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1) →
      exp (θ t₀) / (ν * Pstar (a t₀) ^ 2) ≤ C₀ / β t₀ ^ 6 →
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt θ θ' t₀ → HasDerivAt β β' t₀ →
      -- the class solutions exist near `t₀`
      (∃ U U' w w' : ℝ → ℝ → ℝ, ∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
        (ellZ c₀ (cutZ (β t₀)) (a t)) (β t) (θ t) (U t) (U' t) (w t) (w' t)) ∧
      ∀ U U' w w' : ℝ → ℝ → ℝ, (∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
        (ellZ c₀ (cutZ (β t₀)) (a t)) (β t) (θ t) (U t) (U' t) (w t) (w' t)) →
      -- `coldregv3:correction-derivatives`
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ Dχ Dφ : ℝ,
        HasDerivAt (fun t => log (U t (ellZ c₀ (cutZ (β t₀)) (a t) * x) /
          UKc K ν c₀ (a t) (z t) (ellZ c₀ (cutZ (β t₀)) (a t) * x))) Dχ t₀ ∧
        HasDerivAt (fun t => w t (ellZ c₀ (cutZ (β t₀)) (a t) * x) -
          (θ t - depth (a t) (ellZ c₀ (cutZ (β t₀)) (a t))
            (ellZ c₀ (cutZ (β t₀)) (a t) * x))) Dφ t₀ ∧
        |Dχ| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) ∧
        |Dφ| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)))) ∧
      (∃ Dψ : ℝ, HasDerivAt (fun t => U' t (ellZ c₀ (cutZ (β t₀)) (a t)) /
          U t (ellZ c₀ (cutZ (β t₀)) (a t)) -
          UKc' K K' ν c₀ (a t) (z t) (ellZ c₀ (cutZ (β t₀)) (a t)) /
            UKc K ν c₀ (a t) (z t) (ellZ c₀ (cutZ (β t₀)) (a t))) Dψ t₀ ∧
        |Dψ| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (Pstar (a t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)))) ∧
      (∃ DI : ℝ, HasDerivAt (fun t => β t * innerI (a t) (fun s => exp (w t s) * U t s)
          (ellZ c₀ (cutZ (β t₀)) (a t)) / Pstar (a t)) DI t₀ ∧
        |DI| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)))) ∧
      -- `coldregv3:edge-az`, `coldregv3:edge-other`
      (∃ D₁ : ℝ, HasDerivAt (fun t => log (U t (ellZ c₀ (cutZ (β t₀)) (a t)) /
          (-UKc' K K' ν c₀ (a t) (z t) (xiM c₀ (a t) (z t)) * (z t + cutZ (β t₀)) /
            Pstar (a t)))) D₁ t₀ ∧
        |D₁| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) * (|θ'| + |β'| / β t₀))) ∧
      (∃ D₂ : ℝ, HasDerivAt (fun t => (z t + cutZ (β t₀)) *
          (-U' t (ellZ c₀ (cutZ (β t₀)) (a t)) / U t (ellZ c₀ (cutZ (β t₀)) (a t))) /
            Pstar (a t) - 1) D₂ t₀ ∧
        |D₂| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) * (|θ'| + |β'| / β t₀))) ∧
      (∃ D₃ : ℝ, HasDerivAt (fun t => w' t (ellZ c₀ (cutZ (β t₀)) (a t)) / Pstar (a t) - 1)
          D₃ t₀ ∧
        |D₃| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) * (|θ'| + |β'| / β t₀))) ∧
      -- `coldregv3:centroid`
      (∃ DG : ℝ, HasDerivAt (fun t => β t * ∫ ξ in (0 : ℝ)..ellZ c₀ (cutZ (β t₀)) (a t),
          (ξ - 1) * exp (w t ξ) * U t ξ) DG t₀ ∧
        |DG| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (β t₀ * Pstar (a t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)))) ∧
      a t₀ * cutZ (β t₀) * (β t₀ * Pstar (a t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2))) ≤
        1 / β t₀ ^ 3 := by
  obtain ⟨Y, Y', hY⟩ := hF.exists_varFamily
  obtain ⟨βm, hAm, hβm, hroot⟩ := hF.coldA_spec
  set Am := coldA K K' with hAmdef
  obtain ⟨A₁, hA₁, hcc⟩ := cold_corrections_curve hF hY
  obtain ⟨A₂, hA₂, hce⟩ := cold_edge_curve hF hY
  obtain ⟨A₃, hA₃, hcg⟩ := cold_centroid_curve hF hY
  obtain ⟨A₄, hA₄, hmu⟩ := mu_curve hF
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ,
      L = max (max (max A₁ A₂) A₃) A₄ + |M| + 50000 * (1 + |C₀|) + 10000 := ⟨_, rfl⟩
  refine ⟨max (βm + 1) (exp L), ?_⟩
  intro c₀ hc₀ ν hν a z θ β t₀ a' z' θ' β' hβ₀ ha hz hq hda hdz hdθ hdβ
  -- the size of `β`
  have hmax : 400 ≤ max (max (max A₁ A₂) A₃) A₄ :=
    le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hA₁))
  have hC := abs_nonneg C₀
  have hc := abs_nonneg c₀
  have hL : max (max (max A₁ A₂) A₃) A₄ + |c₀| + 50000 * (1 + |C₀|) + 10000 ≤ L := by
    rw [hLdef]; linarith [le_abs_self M]
  have hβL : exp L ≤ β t₀ := le_trans (le_max_right _ _) hβ₀
  have hβm' : βm < β t₀ := by linarith [le_max_left (βm + 1) (exp L)]
  have hβ0 : 0 < β t₀ := lt_of_lt_of_le (exp_pos L) hβL
  obtain ⟨lb, hlbdef⟩ : ∃ lb, lb = log (β t₀) := ⟨_, rfl⟩
  have hlb : L ≤ lb := by rw [hlbdef, ← log_exp L]; exact log_le_log (exp_pos L) hβL
  have hβe : β t₀ = exp lb := by rw [hlbdef, exp_log hβ0]
  have hlb4 : lb ^ 4 / 24 ≤ β t₀ := by rw [hβe]; exact pow4_le_exp (by linarith)
  have hβ1 : 1 ≤ β t₀ := by rw [hβe]; exact one_le_exp (by linarith)
  have hβC : 50000 * (1 + |C₀|) ≤ β t₀ := by
    have := add_one_le_exp lb
    rw [← hβe] at this; linarith
  -- the matching root and the regime
  obtain ⟨-, hAc, -, hac, hPac, -, -⟩ := hroot ν hν c₀ (β t₀) hβm'
  have hll : log lb ≤ lb / 2 := log_le_half (by linarith)
  rw [← hlbdef] at hac
  have hac' := abs_le.mp hac
  have ha' := abs_le.mp ha
  have ha_lo : lb + 1 ≤ a t₀ := by linarith
  have ha_hi : a t₀ ≤ 3 * lb := by linarith
  have hA1 : A₁ < a t₀ := by
    have : A₁ ≤ max (max (max A₁ A₂) A₃) A₄ :=
      le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
    linarith
  have hA2 : A₂ < a t₀ := by
    have : A₂ ≤ max (max (max A₁ A₂) A₃) A₄ :=
      le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    linarith
  have hA3 : A₃ < a t₀ := by
    have : A₃ ≤ max (max (max A₁ A₂) A₃) A₄ := le_max_of_le_left (le_max_right _ _)
    linarith
  have hA4 : A₄ ≤ a t₀ := by
    have : A₄ ≤ max (max (max A₁ A₂) A₃) A₄ := le_max_right _ _
    linarith
  have ha0 : 0 < a t₀ := by linarith
  have hZe : cutZ (β t₀) = 6 * lb := by rw [hlbdef]; rfl
  have hz' := abs_le.mp hz.self_of_nhds
  have hz1 : ∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1 := hz
  have hc1 := le_abs_self c₀
  have hc2 := neg_abs_le c₀
  have hh0 : 64 < z t₀ + cutZ (β t₀) := by rw [hZe]; linarith
  have hZ0 : 0 ≤ cutZ (β t₀) + c₀ := by rw [hZe]; linarith
  have hZ1 : cutZ (β t₀) + c₀ < 7 * a t₀ := by rw [hZe]; linarith
  have hPβ : Pstar (a t₀) ≤ 32 * β t₀ * a t₀ :=
    Pstar_le_of_near (ac := acRoot K K' ν c₀ Am (β t₀)) (by linarith)
      (abs_le.mpr ⟨by linarith, by linarith⟩) hβ0 hPac
  have hP0 : 0 < Pstar (a t₀) := Pstar_pos ha0
  have hν0 : 0 < ν := by linarith [hν.1]
  -- `q` is small
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = exp (θ t₀) / (ν * Pstar (a t₀) ^ 2) := ⟨_, rfl⟩
  rw [← hq₀] at hq ⊢
  have hq0 : 0 < q₀ := by rw [hq₀]; positivity
  have hβ6 : 0 < β t₀ ^ 6 := by positivity
  have hqC : q₀ * β t₀ ^ 6 ≤ |C₀| := by
    have := (le_div_iff₀ hβ6).mp hq
    linarith [le_abs_self C₀]
  have hβ5 : β t₀ ≤ β t₀ ^ 5 := le_self_pow₀ hβ1 (by norm_num)
  have hβ4 : β t₀ ≤ β t₀ ^ 4 := le_self_pow₀ hβ1 (by norm_num)
  have hq' : 20000 * (1 + β t₀) * q₀ < 1 := by
    have k1 : q₀ * β t₀ ^ 6 = (q₀ * β t₀) * β t₀ ^ 5 := by ring
    have k2 : q₀ * β t₀ * β t₀ ≤ |C₀| := by
      have : q₀ * β t₀ * β t₀ ≤ q₀ * β t₀ * β t₀ ^ 5 :=
        mul_le_mul_of_nonneg_left hβ5 (by positivity)
      linarith
    have k3 : q₀ * β t₀ * (50000 * (1 + |C₀|)) ≤ q₀ * β t₀ * β t₀ :=
      mul_le_mul_of_nonneg_left hβC (by positivity)
    have k4 : q₀ ≤ q₀ * β t₀ := le_mul_of_one_le_right hq0.le hβ1
    nlinarith
  -- the cut
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀, Z₀ = cutZ (β t₀) := ⟨_, rfl⟩
  rw [← hZ₀] at hh0 hZ0 hZ1 ⊢
  have hZ6 : Z₀ = 6 * lb := by rw [hZ₀, hZe]
  have hqe : exp (θ t₀) / (ν * Pstar (a t₀) ^ 2) = q₀ := hq₀.symm
  -- existence of the class family
  refine ⟨exists_class_curve hF hν hda.continuousAt hdz.continuousAt hdθ.continuousAt
    hdβ.continuousAt (by linarith) hz1 hh0 hZ0 hZ1 hβ0 (by rw [hqe]; exact hq'), ?_⟩
  intro U U' w w' hcl
  -- `|∂μ| ≤ 2μ(|a'| + |z'|)`
  obtain ⟨μ', hμ, hμ'⟩ := hmu ν hν c₀ hda hdz hA4 hz1.self_of_nhds
  -- the three curve theorems
  obtain ⟨hx, ⟨Dψ, hψd, hψb⟩, ⟨DI, hId, hIb⟩, -⟩ := hcc ν hν c₀ Z₀ hda hdz hdθ hdβ hμ
    hA1 hz1 hh0 hZ0 hZ1 hβ0 (by rw [hqe]; exact hq') U U' w w' hcl
  obtain ⟨⟨D₁, hD₁, hb₁⟩, ⟨D₂, hD₂, hb₂⟩, ⟨D₃, hD₃, hb₃⟩⟩ := hce ν hν c₀ Z₀ hda hdz hdθ
    hdβ hμ hμ' hA2 hz1 hh0 hZ0 hZ1 hβ0 (by rw [hqe]; exact hq') U U' w w' hcl
  obtain ⟨DG, hDG, hbG⟩ := hcg ν hν c₀ Z₀ hda hdz hdθ hdβ hμ hA3 hz1 hh0 hZ0 hZ1 hβ0
    (by rw [hqe]; exact hq') U U' w w' hcl
  rw [hqe] at hx hψb hIb hb₁ hb₂ hb₃ hbG
  -- `T ≤ 13100 H`
  have hZ1' : 1 ≤ Z₀ := by rw [hZ6]; linarith
  have hu := add_nonneg (abs_nonneg a') (abs_nonneg z')
  have haz := mul_nonneg ha0.le (abs_nonneg z')
  have haa := mul_nonneg ha0.le (abs_nonneg a')
  have hbb := div_nonneg (abs_nonneg β') hβ0.le
  have hθ0 := abs_nonneg θ'
  obtain ⟨H, hHdef⟩ : ∃ H, H = a t₀ * Z₀ * (|a'| + |z'|) + |θ'| + |β'| / β t₀ := ⟨_, rfl⟩
  rw [← hHdef]
  have hTH : 13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀ ≤ 13100 * H := by
    have k : a t₀ * (|a'| + |z'|) ≤ a t₀ * Z₀ * (|a'| + |z'|) := by
      have := mul_le_mul_of_nonneg_left hZ1' (mul_nonneg ha0.le hu)
      linarith
    rw [hHdef]; linarith only [k, haz, hθ0, hbb]
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  -- the regime numerics
  have hlb10 : 10 ≤ lb := by linarith
  have hlbβ : lb ≤ β t₀ := by
    have h2 : 100 ≤ lb * lb := by nlinarith only [hlb10]
    have h3 : 24 ≤ lb * lb * lb := by nlinarith only [h2, hlb10]
    have h4 : lb ^ 4 = lb * (lb * lb * lb) := by ring
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ lb)
    linarith only [h4, h5, hlb4, hlb10]
  have hhZ : z t₀ + Z₀ ≤ 2 * Z₀ := by rw [hZ6]; linarith [hz'.1, hz'.2]
  have hhβ : z t₀ + Z₀ + β t₀ ≤ 13 * β t₀ := by rw [hZ6]; linarith [hz'.1, hz'.2]
  have hβ3 : β t₀ ≤ β t₀ ^ 3 := le_self_pow₀ hβ1 (by norm_num)
  have hq3 : 50000 * (β t₀ ^ 3 * q₀) ≤ 1 := by
    have k1 : q₀ * β t₀ ^ 6 = (β t₀ ^ 3 * q₀) * β t₀ ^ 3 := by ring
    have k2 : (β t₀ ^ 3 * q₀) * (50000 * (1 + |C₀|)) ≤ (β t₀ ^ 3 * q₀) * β t₀ ^ 3 :=
      mul_le_mul_of_nonneg_left (le_trans hβC hβ3) (by positivity)
    have k3 : (50000 * (β t₀ ^ 3 * q₀)) * (1 + |C₀|) ≤ 1 * (1 + |C₀|) := by linarith
    exact le_of_mul_le_mul_right k3 (by positivity)
  have hP96 : Pstar (a t₀) ≤ 96 * β t₀ ^ 2 := by
    have k : 32 * β t₀ * a t₀ ≤ 32 * β t₀ * (3 * β t₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : 32 * β t₀ * (3 * β t₀) = 96 * β t₀ ^ 2 := by ring
    linarith only [hPβ, k, e]
  have hqP : (z t₀ + Z₀ + β t₀) * q₀ * Pstar (a t₀) ≤ 1 := by
    have k1 : (z t₀ + Z₀ + β t₀) * q₀ * Pstar (a t₀) ≤ (13 * β t₀) * q₀ * (96 * β t₀ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hhβ hq0.le) hP96 hP0.le (by positivity)
    have k2 : (13 * β t₀) * q₀ * (96 * β t₀ ^ 2) = 1248 * (β t₀ ^ 3 * q₀) := by ring
    linarith
  have hqP' : (z t₀ + Z₀ + β t₀) * q₀ ≤ 1 / Pstar (a t₀) := (le_div_iff₀ hP0).mpr (by linarith)
  -- the edge bounds
  obtain ⟨m, hm⟩ : ∃ m, m = a t₀ / Pstar (a t₀) * (|a'| + |z'|) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hmZ : a t₀ * Z₀ / Pstar (a t₀) * (|a'| + |z'|) = Z₀ * m := by rw [hm]; ring
  have hmh : 1400 * a t₀ * (z t₀ + Z₀) / Pstar (a t₀) * (|a'| + |z'|) =
      1400 * (z t₀ + Z₀) * m := by rw [hm]; ring
  obtain ⟨s, hs⟩ : ∃ s, s = (z t₀ + Z₀ + β t₀) * q₀ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact mul_nonneg (by linarith) hq0.le
  have hsm : s * (a t₀ * (|a'| + |z'|)) ≤ m := by
    have k := mul_le_mul_of_nonneg_right (hs ▸ hqP') (mul_nonneg ha0.le hu)
    have e : 1 / Pstar (a t₀) * (a t₀ * (|a'| + |z'|)) = m := by rw [hm]; ring
    linarith
  have hsβ : s ≤ 13 * β t₀ * q₀ := by
    rw [hs]; exact mul_le_mul_of_nonneg_right hhβ hq0.le
  obtain ⟨V, hV⟩ : ∃ V, V = |θ'| + |β'| / β t₀ := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hTV : 13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀ ≤
      13100 * (a t₀ * (|a'| + |z'|)) + 4 * V := by rw [hV]; linarith only [haz, hbb]
  have hedge : ∀ D : ℝ, |D| ≤ 1400 * a t₀ * (z t₀ + Z₀) / Pstar (a t₀) * (|a'| + |z'|) +
      1300 * ((z t₀ + Z₀) + β t₀) * q₀ *
        (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) →
      |D| ≤ 10 ^ 8 * (a t₀ * Z₀ / Pstar (a t₀) * (|a'| + |z'|) +
        β t₀ * q₀ * (|θ'| + |β'| / β t₀)) := by
    intro D hD
    rw [hmh] at hD
    rw [hmZ, ← hV]
    have e1 : 1300 * ((z t₀ + Z₀) + β t₀) * q₀ *
        (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) =
        1300 * s * (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) := by
      rw [hs]; ring
    rw [e1] at hD
    have k1 := mul_le_mul_of_nonneg_left hTV (by positivity : (0 : ℝ) ≤ 1300 * s)
    have k2 : (z t₀ + Z₀) * m ≤ (2 * Z₀) * m := mul_le_mul_of_nonneg_right hhZ hm0
    have k3 : m ≤ Z₀ * m := le_mul_of_one_le_left hm0 hZ1'
    have k4 : s * V ≤ 13 * β t₀ * q₀ * V := mul_le_mul_of_nonneg_right hsβ hV0
    have k5 : 0 ≤ Z₀ * m := mul_nonneg (by linarith) hm0
    have k6 : 0 ≤ β t₀ * q₀ * V := by positivity
    linarith only [hD, k1, k2, k3, k4, k5, k6, hsm]
  -- the centroid size
  have hlast : a t₀ * Z₀ * (β t₀ * Pstar (a t₀) * q₀) ≤ 1 / β t₀ ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hP' : Pstar (a t₀) ≤ 96 * β t₀ * lb := by
      have k : 32 * β t₀ * a t₀ ≤ 32 * β t₀ * (3 * lb) :=
        mul_le_mul_of_nonneg_left ha_hi (by positivity)
      linarith
    have k1 : a t₀ * Pstar (a t₀) ≤ (3 * lb) * (96 * β t₀ * lb) :=
      mul_le_mul ha_hi hP' hP0.le (by linarith)
    have k2 := mul_le_mul_of_nonneg_left k1
      (by positivity : (0 : ℝ) ≤ 6 * lb * (β t₀ ^ 4 * q₀))
    have e1 : a t₀ * Z₀ * (β t₀ * Pstar (a t₀) * q₀) * β t₀ ^ 3 =
        6 * lb * (β t₀ ^ 4 * q₀) * (a t₀ * Pstar (a t₀)) := by rw [hZ6]; ring
    have e2 : 6 * lb * (β t₀ ^ 4 * q₀) * ((3 * lb) * (96 * β t₀ * lb)) =
        1728 * lb ^ 3 * (β t₀ ^ 5 * q₀) := by ring
    have hY0 : 0 ≤ β t₀ ^ 5 * q₀ := by positivity
    have k3 : lb ^ 4 ≤ 24 * β t₀ := by linarith
    have k4 : 1728 * lb ^ 4 * (β t₀ ^ 5 * q₀) ≤ 1728 * (24 * β t₀) * (β t₀ ^ 5 * q₀) := by
      have := mul_le_mul_of_nonneg_right k3 hY0
      linarith
    have e3 : 1728 * (24 * β t₀) * (β t₀ ^ 5 * q₀) = 41472 * (q₀ * β t₀ ^ 6) := by ring
    have k5 : 41472 * |C₀| ≤ lb := by linarith
    have k6 : lb * (1728 * lb ^ 3 * (β t₀ ^ 5 * q₀)) ≤ lb * 1 := by
      have e4 : lb * (1728 * lb ^ 3 * (β t₀ ^ 5 * q₀)) = 1728 * lb ^ 4 * (β t₀ ^ 5 * q₀) := by
        ring
      linarith
    have k7 : 1728 * lb ^ 3 * (β t₀ ^ 5 * q₀) ≤ 1 := le_of_mul_le_mul_left k6 (by linarith)
    linarith
  -- assembling
  refine ⟨fun x hx' => ?_, ⟨Dψ, hψd, ?_⟩, ⟨DI, hId, ?_⟩, ⟨D₁, hD₁, hedge _ hb₁⟩,
    ⟨D₂, hD₂, hedge _ hb₂⟩, ⟨D₃, hD₃, hedge _ hb₃⟩, ⟨DG, hDG, ?_⟩, hlast⟩
  · obtain ⟨Dχ, Dφ, h1, h2, b1, b2⟩ := hx x hx'
    refine ⟨Dχ, Dφ, h1, h2, ?_, ?_⟩
    · have k := mul_le_mul_of_nonneg_left hTH (by positivity : (0 : ℝ) ≤ 1200 * q₀)
      linarith only [b1, k, mul_nonneg hH0 hq0.le]
    · have k := mul_le_mul_of_nonneg_left hTH (by positivity : (0 : ℝ) ≤ 2400 * β t₀ * q₀)
      linarith only [b2, k, mul_nonneg hH0 (mul_nonneg hβ0.le hq0.le)]
  · have k := mul_le_mul_of_nonneg_left hTH (by positivity : (0 : ℝ) ≤ 320 * Pstar (a t₀) * q₀)
    linarith only [hψb, k, mul_nonneg hH0 (mul_nonneg hP0.le hq0.le)]
  · have k := mul_le_mul_of_nonneg_left hTH (by positivity : (0 : ℝ) ≤ 800 * β t₀ * q₀)
    linarith only [hIb, k, mul_nonneg hH0 (mul_nonneg hβ0.le hq0.le)]
  · have k := mul_le_mul_of_nonneg_left hTH
      (by positivity : (0 : ℝ) ≤ 3500 * β t₀ * Pstar (a t₀) * q₀)
    linarith only [hbG, k, mul_nonneg hH0 (mul_nonneg (mul_nonneg hβ0.le hP0.le) hq0.le)]

/-- `cold_region_C1_unif` at a single `c₀`. -/
theorem cold_region_C1 (hF : ColdFamily K K') (c₀ C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {a z θ β : ℝ → ℝ} {t₀ a' z' θ' β' : ℝ},
      β₀ ≤ β t₀ → |a t₀ - acRoot K K' ν c₀ (coldA K K') (β t₀)| ≤ 1 →
      (∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1) →
      exp (θ t₀) / (ν * Pstar (a t₀) ^ 2) ≤ C₀ / β t₀ ^ 6 →
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt θ θ' t₀ → HasDerivAt β β' t₀ →
      -- the class solutions exist near `t₀`
      (∃ U U' w w' : ℝ → ℝ → ℝ, ∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
        (ellZ c₀ (cutZ (β t₀)) (a t)) (β t) (θ t) (U t) (U' t) (w t) (w' t)) ∧
      ∀ U U' w w' : ℝ → ℝ → ℝ, (∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
        (ellZ c₀ (cutZ (β t₀)) (a t)) (β t) (θ t) (U t) (U' t) (w t) (w' t)) →
      -- `coldregv3:correction-derivatives`
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ Dχ Dφ : ℝ,
        HasDerivAt (fun t => log (U t (ellZ c₀ (cutZ (β t₀)) (a t) * x) /
          UKc K ν c₀ (a t) (z t) (ellZ c₀ (cutZ (β t₀)) (a t) * x))) Dχ t₀ ∧
        HasDerivAt (fun t => w t (ellZ c₀ (cutZ (β t₀)) (a t) * x) -
          (θ t - depth (a t) (ellZ c₀ (cutZ (β t₀)) (a t))
            (ellZ c₀ (cutZ (β t₀)) (a t) * x))) Dφ t₀ ∧
        |Dχ| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) ∧
        |Dφ| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)))) ∧
      (∃ Dψ : ℝ, HasDerivAt (fun t => U' t (ellZ c₀ (cutZ (β t₀)) (a t)) /
          U t (ellZ c₀ (cutZ (β t₀)) (a t)) -
          UKc' K K' ν c₀ (a t) (z t) (ellZ c₀ (cutZ (β t₀)) (a t)) /
            UKc K ν c₀ (a t) (z t) (ellZ c₀ (cutZ (β t₀)) (a t))) Dψ t₀ ∧
        |Dψ| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (Pstar (a t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)))) ∧
      (∃ DI : ℝ, HasDerivAt (fun t => β t * innerI (a t) (fun s => exp (w t s) * U t s)
          (ellZ c₀ (cutZ (β t₀)) (a t)) / Pstar (a t)) DI t₀ ∧
        |DI| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)))) ∧
      -- `coldregv3:edge-az`, `coldregv3:edge-other`
      (∃ D₁ : ℝ, HasDerivAt (fun t => log (U t (ellZ c₀ (cutZ (β t₀)) (a t)) /
          (-UKc' K K' ν c₀ (a t) (z t) (xiM c₀ (a t) (z t)) * (z t + cutZ (β t₀)) /
            Pstar (a t)))) D₁ t₀ ∧
        |D₁| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) * (|θ'| + |β'| / β t₀))) ∧
      (∃ D₂ : ℝ, HasDerivAt (fun t => (z t + cutZ (β t₀)) *
          (-U' t (ellZ c₀ (cutZ (β t₀)) (a t)) / U t (ellZ c₀ (cutZ (β t₀)) (a t))) /
            Pstar (a t) - 1) D₂ t₀ ∧
        |D₂| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) * (|θ'| + |β'| / β t₀))) ∧
      (∃ D₃ : ℝ, HasDerivAt (fun t => w' t (ellZ c₀ (cutZ (β t₀)) (a t)) / Pstar (a t) - 1)
          D₃ t₀ ∧
        |D₃| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) / Pstar (a t₀) * (|a'| + |z'|) +
          β t₀ * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) * (|θ'| + |β'| / β t₀))) ∧
      -- `coldregv3:centroid`
      (∃ DG : ℝ, HasDerivAt (fun t => β t * ∫ ξ in (0 : ℝ)..ellZ c₀ (cutZ (β t₀)) (a t),
          (ξ - 1) * exp (w t ξ) * U t ξ) DG t₀ ∧
        |DG| ≤ 10 ^ 8 * (a t₀ * cutZ (β t₀) * (|a'| + |z'|) + |θ'| + |β'| / β t₀) *
          (β t₀ * Pstar (a t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)))) ∧
      a t₀ * cutZ (β t₀) * (β t₀ * Pstar (a t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2))) ≤
        1 / β t₀ ^ 3 := by
  obtain ⟨β₀, h⟩ := hF.cold_region_C1_unif |c₀| C₀
  exact ⟨β₀, h c₀ le_rfl⟩

end ColdFamily

end ThermoBlowup
