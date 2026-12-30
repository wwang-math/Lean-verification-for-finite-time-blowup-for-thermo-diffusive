/-
Copyright (c) 2026. All rights reserved.

Equation `ampoverlapv4:gamma` for the constructed family: the matching velocities
`βa' → 2`, `βμ'/μ → -ν⁻¹`, hence `γ/μ = βa'/a - βμ'/μ → ν⁻¹`, from the fixed-cut velocity
(Corollary `cutv3:global-C1`) and the derivatives of `Λ` and `μ_K` (Corollary `coldv3:matching`).
-/
import ThermoBlowup.CriticalChartFamily

open Real Set Filter Topology Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

namespace ColdFamily

set_option maxHeartbeats 4000000 in
/-- **The logarithmic derivative of `μ_K` along a curve**: `μ'/μ = a'(-1/(2ν)) + O(...)`. -/
lemma mu_curve_sharp (hF : ColdFamily K K') :
    ∃ A ≥ (400 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ : ℝ, ∀ {a z : ℝ → ℝ} {t₀ a' z' : ℝ},
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → A ≤ a t₀ → |z t₀ - c₀| ≤ 1 →
      ∃ μ', HasDerivAt (fun t => muK K ν c₀ (a t) (z t)) μ' t₀ ∧
        |μ' / muK K ν c₀ (a t₀) (z t₀) - a' * (-1 / (2 * ν))| ≤
          |a'| * (3 / (2 * a t₀) + 400 * (1 / a t₀ ^ 2 + a t₀ / Pstar (a t₀))) +
            |z'| * (400 * a t₀ / Pstar (a t₀)) := by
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
  obtain ⟨-, -, ⟨Ma, hMa, hMab⟩, ⟨Mz, hMz, hMzb⟩⟩ := hmd ν hν c₀ 0 z₀ a₀ hA0 hz1
  have hGmu : ∀ p : ℝ × ℝ, G p = muK K ν c₀ p.1 p.2 := fun p => by
    simp only [G, muK, bM, xiM]
  have hpa : HasDerivAt (fun x => muK K ν c₀ x z₀) (G' (1, 0)) a₀ := by
    have h1 : HasDerivAt (fun x : ℝ => ((x, z₀) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) a₀ :=
      (hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ z₀)
    have h := HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') a₀ hGf h1
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp, hGmu]
  have hpz : HasDerivAt (fun y => muK K ν c₀ a₀ y) (G' (0, 1)) z₀ := by
    have h1 : HasDerivAt (fun y : ℝ => ((a₀, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) z₀ :=
      (hasDerivAt_const z₀ a₀).prodMk (hasDerivAt_id z₀)
    have h := HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') z₀ hGf h1
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp, hGmu]
  have eMa : G' (1, 0) = Ma := hpa.unique hMa
  have eMz : G' (0, 1) = Mz := hpz.unique hMz
  have hlin : G' (a', z') = a' * G' (1, 0) + z' * G' (0, 1) := by
    have e : ((a', z') : ℝ × ℝ) = a' • ((1 : ℝ), (0 : ℝ)) + z' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hGf' : HasFDerivAt G G' (a t₀, z t₀) := by rw [← ha₀, ← hz₀]; exact hGf
  refine ⟨a' * Ma + z' * Mz, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => ((a t, z t) : ℝ × ℝ)) (a', z') t₀ := ha.prodMk hz
    have h := HasFDerivAt.comp_hasDerivAt (l := G) (l' := G') t₀ hGf' h1
    rw [hlin, eMa, eMz] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp, hGmu]
  · have e : (a' * Ma + z' * Mz) / muK K ν c₀ a₀ z₀ - a' * (-1 / (2 * ν)) =
        a' * (Ma / muK K ν c₀ a₀ z₀ - (-1 / (2 * ν) + 3 / (2 * a₀))) + a' * (3 / (2 * a₀)) +
          z' * (Mz / muK K ν c₀ a₀ z₀) := by
      field_simp; ring
    rw [e]
    have h1 := abs_add_le (a' * (Ma / muK K ν c₀ a₀ z₀ - (-1 / (2 * ν) + 3 / (2 * a₀))) +
      a' * (3 / (2 * a₀))) (z' * (Mz / muK K ν c₀ a₀ z₀))
    have h2 := abs_add_le (a' * (Ma / muK K ν c₀ a₀ z₀ - (-1 / (2 * ν) + 3 / (2 * a₀))))
      (a' * (3 / (2 * a₀)))
    have hm1 : |a' * (Ma / muK K ν c₀ a₀ z₀ - (-1 / (2 * ν) + 3 / (2 * a₀)))| ≤
        |a'| * (400 * (1 / a₀ ^ 2 + a₀ / Pstar a₀)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hMab (abs_nonneg _)
    have hm2 : |a' * (3 / (2 * a₀))| = |a'| * (3 / (2 * a₀)) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * a₀))]
    have hm3 : |z' * (Mz / muK K ν c₀ a₀ z₀)| ≤ |z'| * (400 * a₀ / Pstar a₀) := by
      rw [abs_mul, abs_div, abs_of_pos hμ0]
      exact mul_le_mul_of_nonneg_left hMzb (abs_nonneg _)
    have : |a'| * (3 / (2 * a₀) + 400 * (1 / a₀ ^ 2 + a₀ / Pstar a₀)) =
        |a'| * (400 * (1 / a₀ ^ 2 + a₀ / Pstar a₀)) + |a'| * (3 / (2 * a₀)) := by ring
    linarith

end ColdFamily

/-- The velocity error `10³⁴(log β + 1)⁷/β + 10⁴/log β`. -/
noncomputable def vErr (β : ℝ) : ℝ := 10 ^ 34 * (Real.log β + 1) ^ 7 / β + 10 ^ 4 / Real.log β

lemma vErr_tendsto : Tendsto vErr atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => 10 ^ 34 * (Real.log β + 1) ^ 7 / β) atTop (𝓝 0) := by
    have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero).const_mul
      (10 ^ 34 * 2 ^ 7 : ℝ)
    rw [mul_zero] at hl
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      have hl0 : 0 ≤ Real.log β := Real.log_nonneg hβ
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with β hβ
      have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos 1) hβ
      have hl1 : 1 ≤ Real.log β := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hβ
      have hp : (Real.log β + 1) ^ 7 ≤ 2 ^ 7 * Real.log β ^ 7 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 7
      calc 10 ^ 34 * (Real.log β + 1) ^ 7 / β = 10 ^ 34 * ((Real.log β + 1) ^ 7 / β) := by ring
        _ ≤ 10 ^ 34 * (2 ^ 7 * Real.log β ^ 7 / β) := by gcongr
        _ = 10 ^ 34 * 2 ^ 7 * (Real.log β ^ 7 / (1 * β + 0)) := by ring
  have h2 : Tendsto (fun β : ℝ => 10 ^ 4 / Real.log β) atTop (𝓝 0) := by
    have := (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul (10 ^ 4 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun β => by rw [div_eq_mul_inv]; rfl
  have := h1.add h2
  rw [add_zero] at this
  exact this

set_option maxHeartbeats 4000000 in
/-- **The matching velocities of the constructed family**: for all large `β₀`, uniformly in
`ν ∈ [1/2, 1]`, `|β₀a' - 2| ≤ vErr β₀`, `|β₀η_z'| ≤ vErr β₀` and
`|β₀μ'/μ + β₀a'/(2ν)| ≤ vErr β₀`. -/
theorem fixedCut_sharp (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ a' z' μ' : ℝ,
      HasDerivAt (fun β => (mZero K K' β ν).2.2.2.1) a' β₀ ∧
      HasDerivAt (fun β => (mZero K K' β ν).2.2.1) z' β₀ ∧
      HasDerivAt (fun β => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) μ' β₀ ∧
      0 < mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 ∧
      Real.log β₀ ≤ (mZero K K' β₀ ν).2.2.2.1 ∧
      |β₀ * a' - 2| ≤ vErr β₀ ∧ |β₀ * z'| ≤ vErr β₀ ∧
      |β₀ * μ' / mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 +
        β₀ * a' / (2 * ν)| ≤ vErr β₀ := by
  obtain ⟨βV, hV⟩ := fixedCut_velocity hF
  obtain ⟨Aμ, hAμ, hμc⟩ := hF.mu_curve_sharp
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  refine ⟨max (max βV βZ) (max βI (exp Aμ)), fun β₀ hβ₀ ν hν => ?_⟩
  have hm1 := le_max_left (max βV βZ) (max βI (exp Aμ))
  have hm2 := le_max_right (max βV βZ) (max βI (exp Aμ))
  have hV' : βV ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm1) hβ₀
  have hZ' : βZ ≤ β₀ := le_trans (le_trans (le_max_right _ _) hm1) hβ₀
  have hI' : βI ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm2) hβ₀
  have hE' : exp Aμ ≤ β₀ := le_trans (le_trans (le_max_right _ _) hm2) hβ₀
  have hb0 : 0 < β₀ := lt_of_lt_of_le (exp_pos _) hE'
  obtain ⟨v, hv, hvb, hEr, hAb, -, hZ100⟩ := hV β₀ hV' ν hν
  have I := hI β₀ hI' β₀ hb0 (by simp) ν hν
  have S := I.S
  obtain ⟨hy, -⟩ := hZ β₀ hZ' ν hν
  have hya : |(mZero K K' β₀ ν).2.2.2.1 - mAc K K' β₀ ν| ≤ 1 := hy.2.2.2.1
  have hyz : |(mZero K K' β₀ ν).2.2.1 - innerC0| ≤ 1 := hy.2.2.1
  have hawin : (mZero K K' β₀ ν).2.2.2.1 ∈ Icc (mAc K K' β₀ ν - 1) (mAc K K' β₀ ν + 1) :=
    ⟨by linarith [(abs_le.mp hya).1], by linarith [(abs_le.mp hya).2]⟩
  have hzwin : (mZero K K' β₀ ν).2.2.1 ∈ Icc (innerC0 - 1) (innerC0 + 1) :=
    ⟨by linarith [(abs_le.mp hyz).1], by linarith [(abs_le.mp hyz).2]⟩
  have hlogμ : Aμ ≤ log β₀ := by
    rw [← Real.log_exp Aμ]; exact Real.log_le_log (exp_pos _) hE'
  -- the scales
  obtain ⟨a₀, ha₀⟩ : ∃ s, s = (mZero K K' β₀ ν).2.2.2.1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ s, s = log β₀ := ⟨_, rfl⟩
  have hL6 : 10 ^ 6 ≤ L := hL ▸ S.hlog
  have hac₁ : L + 1 ≤ mAc K K' β₀ ν := hL ▸ S.hac₁
  have hac₂ : mAc K K' β₀ ν + 1 ≤ 3 * L := hL ▸ S.hac₂
  have ha_ge : L ≤ a₀ := by rw [ha₀]; linarith [hawin.1]
  have ha_le : a₀ ≤ 3 * L := by rw [ha₀]; linarith [hawin.2]
  have ha0 : 0 < a₀ := by linarith
  have hPa : β₀ * L / 32 ≤ Pstar a₀ := by
    have h1 := (S.hPwin _ hawin).1
    have h2 := S.hPc₁
    rw [← ha₀] at h1
    have h3 : β₀ * L ≤ β₀ * mAc K K' β₀ ν := mul_le_mul_of_nonneg_left (by linarith) hb0.le
    linarith
  have hβ1 : 1 ≤ β₀ := S.hβ
  have hLβ : L ≤ β₀ := by rw [hL]; exact Real.log_le_self hb0.le
  have hPpos : 0 < Pstar a₀ := lt_of_lt_of_le (by positivity) hPa
  -- the error budget
  obtain ⟨E, hE⟩ : ∃ s, s = vErr β₀ := ⟨_, rfl⟩
  have hEdef : E = 10 ^ 34 * (L + 1) ^ 7 / β₀ + 10 ^ 4 / L := by rw [hE, hL]; rfl
  have hL0 : 0 < L := by linarith
  have hT1 : 0 ≤ 10 ^ 34 * (L + 1) ^ 7 / β₀ := by positivity
  have hT2 : 0 ≤ 10 ^ 4 / L := by positivity
  -- `β₀ · fcErr ≤ 10³⁴(L + 1)⁷/β₀`
  have hfe : β₀ * fcErr K K' β₀ ν ≤ 10 ^ 34 * (L + 1) ^ 7 / β₀ := by
    have e1 : β₀ * fcErr K K' β₀ ν = 105 * ((matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).C *
        (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε * (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).Z ^ 5) +
        160 * 10 ^ 12 * (Pstar (mAc K K' β₀ ν) + cutZ (β₀ * exp (1 / 24))) / β₀ ^ 5 := by
      simp only [fcErr, fcErrK]
      field_simp
      ring
    have hZd : cutZ (β₀ * exp (1 / 24)) = 6 * L + 1 / 4 := by
      unfold cutZ; rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp, hL]; ring
    have hZ7 : cutZ (β₀ * exp (1 / 24)) ≤ 7 * (L + 1) := by rw [hZd]; linarith
    have hZ0 : 0 ≤ cutZ (β₀ * exp (1 / 24)) := by rw [hZd]; linarith
    have hac0 : 0 < mAc K K' β₀ ν := by linarith
    have hPc0 : 0 < Pstar (mAc K K' β₀ ν) := Pstar_pos hac0
    have hε : (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε ≤
        2 * cutZ (β₀ * exp (1 / 24)) ^ 2 / β₀ := by
      show mAc K K' β₀ ν * cutZ (β₀ * exp (1 / 24)) ^ 2 / Pstar (mAc K K' β₀ ν) ≤ _
      rw [div_le_div_iff₀ hPc0 hb0]
      have := S.hPc₁
      have hz2 : 0 ≤ cutZ (β₀ * exp (1 / 24)) ^ 2 := sq_nonneg _
      nlinarith
    have hεZ : (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).C *
        (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε *
        (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).Z ^ 5 ≤
        10 ^ 25 * (2 * (7 * (L + 1)) ^ 7 / β₀) := by
      show (10 : ℝ) ^ 25 * (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε *
        cutZ (β₀ * exp (1 / 24)) ^ 5 ≤ _
      have hε0 : 0 ≤ (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε := by
        show 0 ≤ mAc K K' β₀ ν * cutZ (β₀ * exp (1 / 24)) ^ 2 / Pstar (mAc K K' β₀ ν)
        positivity
      have h5 : cutZ (β₀ * exp (1 / 24)) ^ 5 ≤ (7 * (L + 1)) ^ 5 := pow_le_pow_left₀ hZ0 hZ7 5
      have h2 : 2 * cutZ (β₀ * exp (1 / 24)) ^ 2 / β₀ ≤ 2 * (7 * (L + 1)) ^ 2 / β₀ := by
        have := pow_le_pow_left₀ hZ0 hZ7 2
        gcongr
      have hε2 : (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε ≤ 2 * (7 * (L + 1)) ^ 2 / β₀ :=
        hε.trans h2
      have k1 : (10 : ℝ) ^ 25 * (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε ≤
          10 ^ 25 * (2 * (7 * (L + 1)) ^ 2 / β₀) :=
        mul_le_mul_of_nonneg_left hε2 (by norm_num)
      have k2 := mul_le_mul k1 h5 (by positivity) (by positivity)
      calc (10 : ℝ) ^ 25 * (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε *
            cutZ (β₀ * exp (1 / 24)) ^ 5
          ≤ 10 ^ 25 * (2 * (7 * (L + 1)) ^ 2 / β₀) * (7 * (L + 1)) ^ 5 := k2
        _ = 10 ^ 25 * (2 * (7 * (L + 1)) ^ 7 / β₀) := by ring
    have hPZ : Pstar (mAc K K' β₀ ν) + cutZ (β₀ * exp (1 / 24)) ≤ 13 * β₀ * (L + 1) := by
      have h1 := S.hPc₂
      have h2 : 2 * β₀ * mAc K K' β₀ ν ≤ 2 * β₀ * (3 * L) := by
        have : 0 ≤ 2 * β₀ := by positivity
        nlinarith
      nlinarith
    have hpow : (L + 1) ≤ (L + 1) ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
    have hX : (Pstar (mAc K K' β₀ ν) + cutZ (β₀ * exp (1 / 24))) / β₀ ^ 5 ≤
        13 * ((L + 1) ^ 7 / β₀) := by
      rw [div_le_iff₀ (by positivity)]
      have hb2 : β₀ ≤ β₀ ^ 4 := by
        have : (1 : ℝ) ≤ β₀ ^ 3 := one_le_pow₀ hβ1
        nlinarith
      have e : 13 * ((L + 1) ^ 7 / β₀) * β₀ ^ 5 = 13 * (L + 1) ^ 7 * β₀ ^ 4 := by
        field_simp
      rw [e]
      have k1 : 13 * β₀ * (L + 1) ≤ 13 * (L + 1) ^ 7 * β₀ := by
        have : 0 ≤ 13 * β₀ := by positivity
        nlinarith
      have k2 : 13 * (L + 1) ^ 7 * β₀ ≤ 13 * (L + 1) ^ 7 * β₀ ^ 4 :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
      linarith
    rw [e1]
    obtain ⟨Q, hQ⟩ : ∃ s, s = (L + 1) ^ 7 / β₀ := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have f1 : 105 * (10 ^ 25 * (2 * (7 * (L + 1)) ^ 7 / β₀)) = 105 * 10 ^ 25 * 2 * 7 ^ 7 * Q := by
      rw [hQ]; ring
    have f2 : 160 * 10 ^ 12 * (Pstar (mAc K K' β₀ ν) + cutZ (β₀ * exp (1 / 24))) / β₀ ^ 5 =
        160 * 10 ^ 12 * ((Pstar (mAc K K' β₀ ν) + cutZ (β₀ * exp (1 / 24))) / β₀ ^ 5) := by ring
    have f3 : 10 ^ 34 * (L + 1) ^ 7 / β₀ = 10 ^ 34 * Q := by rw [hQ]; ring
    rw [← hQ] at hX
    have k3 : 105 * ((matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).C *
        (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).ε *
        (matchDataF K K' β₀ (β₀ * exp (1 / 24)) ν).Z ^ 5) ≤ 105 * 10 ^ 25 * 2 * 7 ^ 7 * Q := by
      rw [← f1]; exact mul_le_mul_of_nonneg_left hεZ (by norm_num)
    have k4 : 160 * 10 ^ 12 * ((Pstar (mAc K K' β₀ ν) + cutZ (β₀ * exp (1 / 24))) / β₀ ^ 5) ≤
        160 * 10 ^ 12 * (13 * Q) := mul_le_mul_of_nonneg_left hX (by norm_num)
    rw [f2, f3]
    nlinarith
  -- the derivatives of `a` and `η_z`
  obtain ⟨-, -, d3, d4, -⟩ := hasDerivAt_comp5 hv
  have da : HasDerivAt (fun β => (mZero K K' β ν).2.2.2.1) v.2.2.2.1 β₀ := d4
  have dz : HasDerivAt (fun β => (mZero K K' β ν).2.2.1) v.2.2.1 β₀ := d3
  obtain ⟨-, -, c3, c4, -⟩ := le_dist5 v (fcVa K K' β₀ ν)
  rw [dist_eq_norm] at c3 c4
  have hva3 : (fcVa K K' β₀ ν).2.2.1 = 0 := rfl
  have hva4 : (fcVa K K' β₀ ν).2.2.2.1 = -1 / (β₀ * fcA K K' β₀ ν) := rfl
  -- `Λ_a` at the zero
  obtain ⟨⟨LΛ, hLΛ, hLΛb⟩, -⟩ := I.hΛ _ hawin _ hzwin
  have hAeq : fcA K K' β₀ ν = LΛ := by
    show deriv (fun a => LambdaM K K' β₀ ν innerC0 a (fcYK K K' β₀ (1 / 24) ν).2.2.1)
      (fcYK K K' β₀ (1 / 24) ν).2.2.2.1 = LΛ
    exact hLΛ.deriv
  set A := fcA K K' β₀ ν with hAdef
  rw [← ha₀] at hLΛb
  have hP1 : 1 / Pstar a₀ ≤ 1 / L := by
    rw [div_le_div_iff₀ hPpos hL0]
    have : 32 ≤ β₀ := by
      have h1 : (10 : ℝ) ^ 6 ≤ β₀ := hL6.trans hLβ
      linarith
    nlinarith
  have hδA : |A + 1 / 2| ≤ 402 / L := by
    have h1 : |A - (-1 / 2 + 1 / (2 * a₀))| ≤ 400 * (1 / a₀ ^ 2 + 1 / Pstar a₀) := by
      rw [hAeq]; exact hLΛb
    have h2 : 1 / (2 * a₀) ≤ 1 / L := by
      rw [div_le_div_iff₀ (by positivity) hL0]; linarith
    have h3 : 1 / a₀ ^ 2 ≤ 1 / (400 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : |A + 1 / 2| ≤ |A - (-1 / 2 + 1 / (2 * a₀))| + 1 / (2 * a₀) := by
      have := abs_add_le (A - (-1 / 2 + 1 / (2 * a₀))) (1 / (2 * a₀))
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a₀))] at this
      calc |A + 1 / 2| = |A - (-1 / 2 + 1 / (2 * a₀)) + 1 / (2 * a₀)| := by ring_nf
        _ ≤ _ := this
    have h5 : 400 * (1 / a₀ ^ 2 + 1 / Pstar a₀) ≤ 1 / L + 400 / L := by
      have := mul_le_mul_of_nonneg_left (add_le_add h3 hP1) (by norm_num : (0 : ℝ) ≤ 400)
      have e : 400 * (1 / (400 * L) + 1 / L) = 1 / L + 400 / L := by field_simp
      linarith
    have e3 : 1 / L + 400 / L + 1 / L = 402 / L := by ring
    linarith
  have hLb : 402 / L ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hA0 : A < 0 := by linarith [(abs_le.mp hδA).2]
  have hA49 : 49 / 100 ≤ -A := by linarith [(abs_le.mp hδA).2]
  have hAne : A ≠ 0 := hA0.ne
  -- `|β₀a' - 2|`
  have e4 : β₀ * (-1 / (β₀ * A)) = 1 / -A := by field_simp
  have hd4 : |β₀ * v.2.2.2.1 - 1 / -A| ≤ β₀ * fcErr K K' β₀ ν := by
    rw [← e4, ← hva4, ← mul_sub, abs_mul, abs_of_pos hb0]
    exact mul_le_mul_of_nonneg_left (c4.trans hvb) hb0.le
  have hinvA : |1 / -A - 2| ≤ 5 * (402 / L) := by
    have e : 1 / -A - 2 = (2 * (A + 1 / 2)) / -A := by field_simp; ring
    rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < -A), div_le_iff₀ (by linarith),
      abs_mul, abs_two]
    have := abs_nonneg (A + 1 / 2)
    nlinarith
  have hva_b : |β₀ * v.2.2.2.1 - 2| ≤ 10 ^ 34 * (L + 1) ^ 7 / β₀ + 2010 / L := by
    have h := abs_sub_le (β₀ * v.2.2.2.1) (1 / -A) 2
    have e : 5 * (402 / L) = 2010 / L := by ring
    linarith
  have hd3 : |β₀ * v.2.2.1| ≤ β₀ * fcErr K K' β₀ ν := by
    have : v.2.2.1 = v.2.2.1 - (fcVa K K' β₀ ν).2.2.1 := by rw [hva3, sub_zero]
    rw [this, abs_mul, abs_of_pos hb0]
    exact mul_le_mul_of_nonneg_left (c3.trans hvb) hb0.le
  -- `μ`
  have hAμa : Aμ ≤ (mZero K K' β₀ ν).2.2.2.1 := by rw [← ha₀]; linarith
  obtain ⟨μ', hμd, hμb⟩ := hμc ν hν innerC0 da dz hAμa hyz
  have hμpos := (I.hμ _ hawin _ hzwin).1
  refine ⟨v.2.2.2.1, v.2.2.1, μ', da, dz, hμd, hμpos, by rw [← ha₀, ← hL]; exact ha_ge, ?_, ?_, ?_⟩
  · rw [← hE, hEdef]
    have : 2010 / L ≤ 10 ^ 4 / L := by gcongr; norm_num
    linarith
  · rw [← hE, hEdef]; linarith
  · rw [← hE, hEdef]
    beta_reduce at hμb
    rw [← ha₀] at hμb
    have e : β₀ * μ' / mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 +
        β₀ * v.2.2.2.1 / (2 * ν) =
        β₀ * (μ' / muK K ν innerC0 a₀ (mZero K K' β₀ ν).2.2.1 - v.2.2.2.1 * (-1 / (2 * ν))) := by
      rw [ha₀]; simp only [mMu]; ring
    rw [e, abs_mul, abs_of_pos hb0]
    have hva_le : |β₀ * v.2.2.2.1| ≤ 3 := by
      have hinv2 : 1 / -A ≤ 100 / 49 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hinv1 : 0 < 1 / -A := by
        have : 0 < -A := by linarith
        positivity
      have h1 : |β₀ * v.2.2.2.1 - 1 / -A| ≤ 1 / 8 := hd4.trans hEr
      have h2 := abs_le.mp h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hvz_le : |β₀ * v.2.2.1| ≤ 1 / 8 := hd3.trans hEr
    have hPL : a₀ / Pstar a₀ ≤ 96 / β₀ := by
      rw [div_le_div_iff₀ hPpos hb0]
      have h1 : a₀ * β₀ ≤ 3 * L * β₀ := mul_le_mul_of_nonneg_right ha_le hb0.le
      have h2 : 3 * L * β₀ ≤ 96 * Pstar a₀ := by linarith
      linarith
    have k1 : 3 / (2 * a₀) ≤ 3 / (2 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have k2 : 1 / a₀ ^ 2 ≤ 1 / (400 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hbig : 3 / (2 * a₀) + 400 * (1 / a₀ ^ 2 + a₀ / Pstar a₀) ≤
        3 / (2 * L) + 400 * (1 / (400 * L) + 96 / β₀) := by
      have := add_le_add k2 hPL
      have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 400)
      linarith
    have hn1 : 0 ≤ 3 / (2 * a₀) + 400 * (1 / a₀ ^ 2 + a₀ / Pstar a₀) := by positivity
    have hn2 : 0 ≤ 400 * a₀ / Pstar a₀ := by positivity
    have hn3 : 400 * a₀ / Pstar a₀ ≤ 400 * (96 / β₀) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hPL (by norm_num)
    have e2 : β₀ * (|v.2.2.2.1| * (3 / (2 * a₀) + 400 * (1 / a₀ ^ 2 + a₀ / Pstar a₀)) +
        |v.2.2.1| * (400 * a₀ / Pstar a₀)) =
        |β₀ * v.2.2.2.1| * (3 / (2 * a₀) + 400 * (1 / a₀ ^ 2 + a₀ / Pstar a₀)) +
          |β₀ * v.2.2.1| * (400 * a₀ / Pstar a₀) := by
      rw [abs_mul, abs_mul, abs_of_pos hb0]; ring
    have m1 := mul_le_mul hva_le hbig hn1 (by norm_num)
    have m2 := mul_le_mul hvz_le hn3 hn2 (by norm_num)
    have hfin : 3 * (3 / (2 * L) + 400 * (1 / (400 * L) + 96 / β₀)) + 1 / 8 * (400 * (96 / β₀)) ≤
        10 ^ 34 * (L + 1) ^ 7 / β₀ + 10 ^ 4 / L := by
      have e3 : 3 * (3 / (2 * L) + 400 * (1 / (400 * L) + 96 / β₀)) + 1 / 8 * (400 * (96 / β₀)) =
          (15 / 2) / L + 120000 / β₀ := by field_simp; ring
      rw [e3]
      have g1 : (15 / 2) / L ≤ 10 ^ 4 / L := by gcongr; norm_num
      have g2 : 120000 / β₀ ≤ 10 ^ 34 * (L + 1) ^ 7 / β₀ := by
        gcongr
        have : (1 : ℝ) ≤ (L + 1) ^ 7 := one_le_pow₀ (by linarith)
        nlinarith
      linarith
    calc β₀ * |μ' / muK K ν innerC0 a₀ (mZero K K' β₀ ν).2.2.1 - v.2.2.2.1 * (-1 / (2 * ν))|
        ≤ β₀ * (|v.2.2.2.1| * (3 / (2 * a₀) + 400 * (1 / a₀ ^ 2 + a₀ / Pstar a₀)) +
          |v.2.2.1| * (400 * a₀ / Pstar a₀)) := mul_le_mul_of_nonneg_left hμb hb0.le
      _ = _ := e2
      _ ≤ _ := add_le_add m1 m2
      _ ≤ _ := hfin

/-- **`βa' → 2`** for the constructed family. -/
theorem famA_velocity_tendsto (hF : ColdFamily K K') {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun β => β * deriv (famA K K' ν) β) atTop (𝓝 2) := by
  obtain ⟨β₁, h⟩ := fixedCut_sharp hF
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ vErr_tendsto
  filter_upwards [eventually_ge_atTop β₁] with β hβ
  obtain ⟨a', z', μ', da, -, -, -, -, ha', -, -⟩ := h β hβ ν hν
  have e : deriv (famA K K' ν) β = a' := by
    show deriv (fun β => (mZero K K' β ν).2.2.2.1) β = a'
    exact da.deriv
  rw [e, Real.norm_eq_abs]; exact ha'

/-- **`a → ∞`** along the constructed family (`a ≥ log β`). -/
theorem famA_tendsto_atTop (hF : ColdFamily K K') {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (famA K K' ν) atTop atTop := by
  obtain ⟨β₁, h⟩ := fixedCut_sharp hF
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop β₁] with β hβ
  obtain ⟨a', z', μ', -, -, -, -, hlog, -, -, -⟩ := h β hβ ν hν
  exact hlog

/-- **`βμ'/μ → -ν⁻¹`** for the constructed family. -/
theorem famMu_velocity_tendsto (hF : ColdFamily K K') {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun β => β * deriv (famMu K K' ν) β / famMu K K' ν β) atTop (𝓝 (-1 / ν)) := by
  obtain ⟨β₁, h⟩ := fixedCut_sharp hF
  have hν0 : 0 < ν := by linarith [hν.1]
  have h1 : Tendsto (fun β => β * deriv (famMu K K' ν) β / famMu K K' ν β +
      β * deriv (famA K K' ν) β / (2 * ν)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ vErr_tendsto
    filter_upwards [eventually_ge_atTop β₁] with β hβ
    obtain ⟨a', z', μ', da, -, dμ, -, -, -, -, hμ'⟩ := h β hβ ν hν
    have e1 : deriv (famA K K' ν) β = a' := by
      show deriv (fun β => (mZero K K' β ν).2.2.2.1) β = a'
      exact da.deriv
    have e2 : deriv (famMu K K' ν) β = μ' := by
      show deriv (fun β => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) β = μ'
      exact dμ.deriv
    rw [e1, e2, Real.norm_eq_abs]
    exact hμ'
  have h2 : Tendsto (fun β => β * deriv (famA K K' ν) β / (2 * ν)) atTop (𝓝 (2 / (2 * ν))) :=
    (famA_velocity_tendsto hF hν).div_const _
  have h3 := h1.sub h2
  have e : (0 : ℝ) - 2 / (2 * ν) = -1 / ν := by field_simp; ring
  rw [e] at h3
  exact h3.congr fun β => by ring

/-- **Equation `ampoverlapv4:gamma` for the constructed family**: with
`γ = β(μa'/a - μ')` (so that `𝓛G = γF₀`), `γ/μ → ν⁻¹`. -/
theorem famGamma_ratio_tendsto (hF : ColdFamily K K') {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun β => β * (famMu K K' ν β * deriv (famA K K' ν) β / famA K K' ν β -
      deriv (famMu K K' ν) β) / famMu K K' ν β) atTop (𝓝 (1 / ν)) := by
  obtain ⟨β₁, h⟩ := fixedCut_sharp hF
  have h1 : Tendsto (fun β => β * deriv (famA K K' ν) β * (famA K K' ν β)⁻¹) atTop (𝓝 0) := by
    have := (famA_velocity_tendsto hF hν).mul (famA_tendsto_atTop hF hν).inv_tendsto_atTop
    rwa [mul_zero] at this
  have h2 := h1.sub (famMu_velocity_tendsto hF hν)
  have e : (0 : ℝ) - -1 / ν = 1 / ν := by ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (max β₁ 2)] with β hβ
  have hβ₁ : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ2 : 2 ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨a', z', μ', -, -, -, hμ0, hlog, -, -, -⟩ := h β hβ₁ ν hν
  have hμ : famMu K K' ν β ≠ 0 := hμ0.ne'
  have hl : 0 < Real.log β := Real.log_pos (by linarith)
  have ha : famA K K' ν β ≠ 0 := (lt_of_lt_of_le hl hlog).ne'
  field_simp

end ThermoBlowup
