/-
# The Gaussian fluxes of the constructed family and their parameter derivatives

For the profile `(f, w)` at the matching zero, the fluxes satisfy
`m(x)w'(x) = ∫_0^x m(2a - r)`, `m_ν(x)f'(x) = ∫_0^x m_ν(r - μf/ν)` (`m = e^{-ax²/2}`,
`m_ν = e^{-ax²/(2ν)}`, `r = e^wf/ν`), from the profile equations and `f'(0) = w'(0) = 0`. With the
parameter bounds of `assemblev3` (`fixedCut_C1`, `param_functions`) the right-hand sides are
differentiated in `β` under the integral sign (`gw_param_integral_deriv`), which gives the
parameter derivatives of `w'` and `f'` at fixed `x`.
-/
import ThermoBlowup.FluxDeriv
import ThermoBlowup.ParamGlobal
import ThermoBlowup.CriticalChartFamily
import ThermoBlowup.ProfileHyp

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- The fuel `f(β, x)` at the matching zero. -/
noncomputable def profF (K K' : ℝ → ℝ → ℝ) (ν β x : ℝ) : ℝ := asmF K K' β ν (mZero K K' β ν) x

/-- The reaction `r(β, x) = e^{w}f/ν` at the matching zero. -/
noncomputable def profR (K K' : ℝ → ℝ → ℝ) (ν β x : ℝ) : ℝ :=
  1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x) * asmF K K' β ν (mZero K K' β ν) x

/-- `∂_x e^{-ax²/2} = -axe^{-ax²/2}`. -/
lemma hasDerivAt_gw_x (a t : ℝ) : HasDerivAt (gw a) (gw a t * (-(a * t))) t := by
  unfold gw
  have h : HasDerivAt (fun t => -(a * t ^ 2) / 2) (-(a * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul a).fun_neg.div_const 2
    convert this using 1
    norm_num; ring
  convert h.exp using 1

/-- **The thermal flux**: `m(x)w'(x) = ∫_0^x m(2a - e^wf/ν)` when `w'(0) = 0`. -/
lemma flux_rep_w {a μ ν x : ℝ} {f f' w w' : ℝ → ℝ} (hode : ∀ ξ ≥ 0, PhysODE a μ ν f f' w w' ξ)
    (hw0 : w' 0 = 0) (hx : 0 ≤ x) :
    gw a x * w' x = ∫ t in (0 : ℝ)..x, gw a t * (2 * a - 1 / ν * exp (w t) * f t) := by
  have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t => gw a t * w' t)
      (gw a t * (2 * a - 1 / ν * exp (w t) * f t)) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have h := (hasDerivAt_gw_x a t).fun_mul (hode t ht.1).2.2.2
    convert h using 1; ring
  have hc : ContinuousOn (fun t => gw a t * (2 * a - 1 / ν * exp (w t) * f t)) (uIcc 0 x) := by
    rw [uIcc_of_le hx]
    have hf : ContinuousOn f (Icc 0 x) := fun t ht =>
      (hode t ht.1).1.continuousAt.continuousWithinAt
    have hw : ContinuousOn w (Icc 0 x) := fun t ht =>
      (hode t ht.1).2.2.1.continuousAt.continuousWithinAt
    have hg : ContinuousOn (gw a) (Icc 0 x) := (continuous_gw a).continuousOn
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, hw0]
  ring

/-- **The fuel flux**: `m_ν(x)f'(x) = ∫_0^x m_ν(e^wf/ν - μf/ν)` when `f'(0) = 0`. -/
lemma flux_rep_f {a μ ν x : ℝ} {f f' w w' : ℝ → ℝ} (hode : ∀ ξ ≥ 0, PhysODE a μ ν f f' w w' ξ)
    (hf0 : f' 0 = 0) (hx : 0 ≤ x) :
    gw (a / ν) x * f' x =
      ∫ t in (0 : ℝ)..x, gw (a / ν) t * (1 / ν * exp (w t) * f t - μ * f t / ν) := by
  have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t => gw (a / ν) t * f' t)
      (gw (a / ν) t * (1 / ν * exp (w t) * f t - μ * f t / ν)) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have h := (hasDerivAt_gw_x (a / ν) t).fun_mul (hode t ht.1).2.1
    convert h using 1; ring
  have hc : ContinuousOn (fun t => gw (a / ν) t * (1 / ν * exp (w t) * f t - μ * f t / ν))
      (uIcc 0 x) := by
    rw [uIcc_of_le hx]
    have hf : ContinuousOn f (Icc 0 x) := fun t ht =>
      (hode t ht.1).1.continuousAt.continuousWithinAt
    have hw : ContinuousOn w (Icc 0 x) := fun t ht =>
      (hode t ht.1).2.2.1.continuousAt.continuousWithinAt
    have hg : ContinuousOn (gw (a / ν)) (Icc 0 x) := (continuous_gw _).continuousOn
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, hf0]
  ring

/-- The Neumann conditions `f'(0) = w'(0) = 0` at the matching zero. -/
lemma mZero_neumann (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      asmF' K K' β ν (mZero K K' β ν) 0 = 0 ∧ asmW' K K' β ν (mZero K K' β ν) 0 = 0 := by
  obtain ⟨βP, hP⟩ := assembled_profile hF
  obtain ⟨βU, hU⟩ := input_matching hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  refine ⟨max (max βP βU) βZ, fun β hβ ν hν => ?_⟩
  have h1 : βP ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have h2 : βU ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have h3 : βZ ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨y', hy', hG', -, -, hfp0, hwp0, -⟩ := hP β h1 ν hν
  obtain ⟨huq, -, -, -⟩ := hU β h2 ν hν
  obtain ⟨hy, hy0⟩ := hZ β h3 ν hν
  have hyy : y' = mZero K K' β ν := huq.unique ⟨hy', hG'⟩ ⟨hy, hy0⟩
  rw [← hyy]
  exact ⟨hfp0, hwp0⟩

set_option maxHeartbeats 8000000 in
/-- **The facts at one parameter** used for the parameter derivatives of the fluxes. -/
theorem fam_point (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      50000 ≤ famA K K' ν β ∧ famA K K' ν β ≤ 3 * log β ∧
      HasDerivAt (famA K K' ν) (deriv (famA K K' ν) β) β ∧
      9 / 5 ≤ β * deriv (famA K K' ν) β ∧ β * deriv (famA K K' ν) β ≤ 11 / 5 ∧
      HasDerivAt (famMu K K' ν) (deriv (famMu K K' ν) β) β ∧
      |β * deriv (famMu K K' ν) β| ≤ 5 * famMu K K' ν β ∧
      0 < famMu K K' ν β ∧ famMu K K' ν β ≤ 10 ^ 5 * famA K K' ν β ^ 6 ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun β => profR K K' ν β t)
          (deriv (fun β => profR K K' ν β t) β) β ∧
        |β * deriv (fun β => profR K K' ν β t) β| ≤
          10200 * (1 + |innerC0 + Pstar (famA K K' ν β) * (t - 1)|) * profR K K' ν β t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun β => profF K K' ν β t)
          (deriv (fun β => profF K K' ν β t) β) β ∧
        |β * deriv (fun β => profF K K' ν β t) β| ≤
          10000 * (1 + |innerC0 + Pstar (famA K K' ν β) * (t - 1)|) * profF K K' ν β t) ∧
      (∀ t, 0 ≤ t → 0 < profF K K' ν β t ∧
        profF K K' ν β t ≤ 4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t) ∧
      (∀ t, 0 ≤ t → 0 ≤ profR K K' ν β t ∧
        profR K K' ν β t ≤ exp (2 * famA K K' ν β) *
          (4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t)) ∧
      0 < Pstar (famA K K' ν β) ∧
      Pstar (famA K K' ν β) ≤ 4 * famA K K' ν β * exp (famA K K' ν β) ∧
      ContinuousOn (profF K K' ν β) (Ici 0) ∧ ContinuousOn (profR K K' ν β) (Ici 0) ∧
      (∀ x, 0 ≤ x → gw (famA K K' ν β) x * asmW' K K' β ν (mZero K K' β ν) x =
        ∫ t in (0 : ℝ)..x, gw (famA K K' ν β) t * (2 * famA K K' ν β - profR K K' ν β t)) ∧
      (∀ x, 0 ≤ x → gw (famA K K' ν β / ν) x * asmF' K K' β ν (mZero K K' β ν) x =
        ∫ t in (0 : ℝ)..x, gw (famA K K' ν β / ν) t *
          (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν)) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨βF, hPF⟩ := param_functions hF
  obtain ⟨βS, hS⟩ := profile_H1_scales hF
  obtain ⟨βN, hN⟩ := mZero_neumann hF
  refine ⟨max (max (max βZ βA) (max βC βF)) (max (max βS βN) 1),
    lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max (max βZ βA) (max βC βF)) (max (max βS βN) 1)
  have hm2 := le_max_right (max (max βZ βA) (max βC βF)) (max (max βS βN) 1)
  have hβZ : βZ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hβC : βC ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hβF : βF ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hβS : βS ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ
  have hβN : βN ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  obtain ⟨a', z', μ', P', ha', ha1, ha2, -, -, hμ', hμ1, hμ0, -, -, -⟩ := hC β hβC ν hν
  obtain ⟨ξm, hξm, hmax, -, hs2, -, -, -, hs6, -, hs8, -, -⟩ := hS β hβS ν hν _ hy hy0
  obtain ⟨hfp0, hwp0⟩ := hN β hβN ν hν
  have hν0 : 0 < ν := by linarith [hν.1]
  have hA' : HasDerivAt (famA K K' ν) a' β := ha'
  have hM' : HasDerivAt (famMu K K' ν) μ' β := hμ'
  have hAe : famA K K' ν β = (mZero K K' β ν).2.2.2.1 := rfl
  have hMe : famMu K K' ν β = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 := rfl
  have ha5 : (50000 : ℝ) ≤ famA K K' ν β := F.ha
  have ha1' : (1 : ℝ) ≤ famA K K' ν β := by linarith
  obtain ⟨hPs1, hPs2⟩ := Pstar_scale ha1'
  have hsa : √(famA K K' ν β) ≤ famA K K' ν β := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hea : exp (famA K K' ν β / 2) ≤ exp (famA K K' ν β) := exp_le_exp.mpr (by linarith)
  have hPle : Pstar (famA K K' ν β) ≤ 4 * famA K K' ν β * exp (famA K K' ν β) := by
    calc Pstar (famA K K' ν β) ≤ 4 * √(famA K K' ν β) * exp (famA K K' ν β / 2) := hPs2
      _ ≤ 4 * famA K K' ν β * exp (famA K K' ν β) :=
          mul_le_mul (by linarith) hea (exp_pos _).le (by positivity)
  have hP0 : 0 < Pstar (famA K K' ν β) := by
    have := exp_pos (famA K K' ν β / 2); linarith
  -- the fuel envelope
  have hfenv : ∀ t, 0 ≤ t → 0 < profF K K' ν β t ∧
      profF K K' ν β t ≤ 4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t := by
    intro t ht
    refine ⟨F.fpos t ht, ?_⟩
    have hfe := F.f_envelope ht
    have hX : 0 ≤ 4 * famA K K' ν β * exp (famA K K' ν β) := by positivity
    rcases le_total t 1 with h | h
    · have h1 : asmF K K' β ν (mZero K K' β ν) t ≤ Pstar (famA K K' ν β) := hfe.1 h
      show asmF K K' β ν (mZero K K' β ν) t ≤ _
      linarith
    · have h4 := hfe.2 h
      have h5 : (1 + t) ^ ((1 : ℝ) / 4) ≤ (1 + t) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h5
      show asmF K K' β ν (mZero K K' β ν) t ≤ _
      linarith
  -- `e^w ≤ νe^{2a}/2`
  have hQsq : asmP K K' β ν (mZero K K' β ν) ξm ^ 2 =
      2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
    unfold asmP; rw [Real.sq_sqrt (by positivity)]
  have hQ2 : asmP K K' β ν (mZero K K' β ν) ξm ^ 2 ≤ exp (2 * famA K K' ν β) := by
    have hQ0 : 0 ≤ asmP K K' β ν (mZero K K' β ν) ξm := by linarith
    have := pow_le_pow_left₀ hQ0 hs2 2
    rw [← Real.exp_nat_mul] at this
    calc _ ≤ exp (↑(2 : ℕ) * (mZero K K' β ν).2.2.2.1) := this
      _ = exp (2 * famA K K' ν β) := by norm_num [hAe]
  have hE : ∀ t, 0 ≤ t → exp (asmW K K' β ν (mZero K K' β ν) t) ≤
      ν * exp (2 * famA K K' ν β) / 2 := by
    intro t ht
    have h1 := exp_le_exp.mpr (hmax t ht)
    have h2 : exp (asmW K K' β ν (mZero K K' β ν) ξm) =
        ν * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 / 2 := by rw [hQsq]; field_simp
    have h3 : ν * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 / 2 ≤ ν * exp (2 * famA K K' ν β) / 2 := by
      have := mul_le_mul_of_nonneg_left hQ2 hν0.le; linarith
    linarith
  have hRb : ∀ t, 0 ≤ t → 0 ≤ profR K K' ν β t ∧ profR K K' ν β t ≤ exp (2 * famA K K' ν β) *
      (4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t) := by
    intro t ht
    obtain ⟨hf0, hf1⟩ := hfenv t ht
    have hf0' : 0 < asmF K K' β ν (mZero K K' β ν) t := hf0
    have hf1' : asmF K K' β ν (mZero K K' β ν) t ≤
        4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t := hf1
    unfold profR
    refine ⟨by positivity, ?_⟩
    have hE1 := hE t ht
    have hx : 0 ≤ 4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t := by positivity
    calc 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) t) * asmF K K' β ν (mZero K K' β ν) t
        ≤ 1 / ν * (ν * exp (2 * famA K K' ν β) / 2) *
            (4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hE1 (by positivity)) hf1' hf0'.le
            (by positivity)
      _ = exp (2 * famA K K' ν β) * (4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t) / 2 := by
          field_simp
      _ ≤ exp (2 * famA K K' ν β) * (4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t) := by
          have : 0 ≤ exp (2 * famA K K' ν β) *
              (4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t) := by positivity
          linarith
  -- `μ ≤ 10⁵a⁶`
  have hμle : famMu K K' ν β ≤ 10 ^ 5 * famA K K' ν β ^ 6 := by
    have h1 : asmP K K' β ν (mZero K K' β ν) ξm ^ (-(1 / ν)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
        have : 0 < 1 / ν := by positivity
        linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 ^ 5 * famA K K' ν β ^ 6)
    rw [hMe]
    calc _ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 *
          asmP K K' β ν (mZero K K' β ν) ξm ^ (-(1 / ν)) := hs6
      _ ≤ 10 ^ 5 * famA K K' ν β ^ 6 * 1 := h2
      _ = 10 ^ 5 * famA K K' ν β ^ 6 := mul_one _
  refine ⟨ha5, ?_, ?_, ?_, ?_, ?_, ?_, hμ0, hμle, ?_, ?_, hfenv, hRb, hP0, hPle, ?_, ?_, ?_, ?_⟩
  · have := F.a_le_half_Z; unfold cutZ at this; rw [hAe]; linarith
  · rw [hA'.deriv]; exact hA'
  · rw [hA'.deriv]; exact ha1
  · rw [hA'.deriv]; exact ha2
  · rw [hM'.deriv]; exact hM'
  · rw [hM'.deriv]; exact hμ1
  · intro t ht
    obtain ⟨wd, fd, rd, -, -, hrd, -, -, hrb⟩ := hPF β hβF ν hν t ht
    have hR' : HasDerivAt (fun β => profR K K' ν β t) rd β := hrd
    rw [hR'.deriv]
    exact ⟨hR', hrb⟩
  · intro t ht
    obtain ⟨wd, fd, rd, -, hfd, -, -, hfb, -⟩ := hPF β hβF ν hν t ht
    have hF' : HasDerivAt (fun β => profF K K' ν β t) fd β := hfd
    rw [hF'.deriv]
    exact ⟨hF', hfb⟩
  · intro t ht
    exact (F.ode t ht).1.continuousAt.continuousWithinAt
  · intro t ht
    have hw := (F.ode t ht).2.2.1.continuousAt
    have hf := (F.ode t ht).1.continuousAt
    have : ContinuousAt (fun x => 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x) *
        asmF K K' β ν (mZero K K' β ν) x) t := by fun_prop
    exact this.continuousWithinAt
  · intro x hx
    exact flux_rep_w F.ode hwp0 hx
  · intro x hx
    exact flux_rep_f F.ode hfp0 hx

set_option maxHeartbeats 16000000 in
/-- **The parameter derivative of the thermal gradient** at fixed `x`:
`∂_βw'(x) = (a'x²/2)w'(x) + e^{ax²/2}∫_0^x m(-(a't²/2)(2a - r) + 2a' - ∂_βr)`. -/
theorem flux_w_param_deriv (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
      HasDerivAt (fun β => asmW' K K' β ν (mZero K K' β ν) x)
        (deriv (famA K K' ν) β₀ * x ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) x +
          exp (famA K K' ν β₀ * x ^ 2 / 2) *
            ∫ t in (0 : ℝ)..x, gw (famA K K' ν β₀) t *
              (-(deriv (famA K K' ν) β₀ * t ^ 2 / 2) * (2 * famA K K' ν β₀ - profR K K' ν β₀ t) +
                (2 * deriv (famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀))) β₀ := by
  obtain ⟨β₁, hβ₁, hP⟩ := fam_point hF
  refine ⟨2 * β₁, by positivity, fun β₀ hβ₀ ν hν x hx => ?_⟩
  have hβ₀0 : 0 < β₀ := by linarith
  have hδ : 0 < β₀ / 2 := by positivity
  have hball : ∀ β ∈ ball β₀ (β₀ / 2), β₁ ≤ β ∧ β₀ / 2 ≤ β ∧ β ≤ 2 * β₀ := by
    intro β hβ
    rw [mem_ball, Real.dist_eq, abs_lt] at hβ
    refine ⟨by linarith, by linarith, by linarith⟩
  set Amax := 3 * log (2 * β₀) with hAmax
  set Pmax := 4 * Amax * exp Amax with hPmax
  set Rmax := exp (2 * Amax) * (Pmax + 4 + 4 * x) with hRmax
  set ζmax := 5 / 4 + Pmax * (1 + x) with hζmax
  have hC0 := innerC0_bounds
  -- uniform facts on the ball
  have hU : ∀ β ∈ ball β₀ (β₀ / 2),
      HasDerivAt (famA K K' ν) (deriv (famA K K' ν) β) β ∧ 0 ≤ famA K K' ν β ∧
      famA K K' ν β ≤ Amax ∧ |deriv (famA K K' ν) β| ≤ 22 / (5 * β₀) ∧
      (∀ t ∈ Icc 0 x, HasDerivAt (fun β => profR K K' ν β t)
          (deriv (fun β => profR K K' ν β t) β) β ∧
        0 ≤ profR K K' ν β t ∧ profR K K' ν β t ≤ Rmax ∧
        |deriv (fun β => profR K K' ν β t) β| ≤ 20400 * (1 + ζmax) * Rmax / β₀) ∧
      ContinuousOn (profR K K' ν β) (Icc 0 x) := by
    intro β hβ
    obtain ⟨hb1, hb2, hb3⟩ := hball β hβ
    obtain ⟨ha5, ha3, hA', hA1, hA2, -, -, -, -, hRd, -, -, hRb, hP0, hPle, -, hRc, -, -⟩ :=
      hP β hb1 ν hν
    have hβ0 : 0 < β := by linarith
    have hAle : famA K K' ν β ≤ Amax := by
      have : log β ≤ log (2 * β₀) := Real.log_le_log hβ0 hb3
      rw [hAmax]; linarith
    have hA0 : 0 ≤ famA K K' ν β := by linarith
    have hPm : 4 * famA K K' ν β * exp (famA K K' ν β) ≤ Pmax := by
      rw [hPmax]
      apply mul_le_mul (by linarith) (exp_le_exp.mpr hAle) (exp_pos _).le (by linarith)
    have hA'b : |deriv (famA K K' ν) β| ≤ 22 / (5 * β₀) := by
      have hpos : 0 < deriv (famA K K' ν) β := by
        by_contra h; push Not at h
        have := mul_nonpos_of_nonneg_of_nonpos hβ0.le h; linarith
      rw [abs_of_pos hpos, le_div_iff₀ (by positivity)]
      have : β * deriv (famA K K' ν) β * 2 ≥ β₀ * deriv (famA K K' ν) β := by nlinarith
      nlinarith
    refine ⟨hA', hA0, hAle, hA'b, fun t ht => ?_, hRc.mono Icc_subset_Ici_self⟩
    obtain ⟨hRd1, hRd2⟩ := hRd t ht.1
    obtain ⟨hR0, hR1⟩ := hRb t ht.1
    have hRm : profR K K' ν β t ≤ Rmax := by
      refine hR1.trans ?_
      rw [hRmax]
      have hPm0 : 0 ≤ 4 * famA K K' ν β * exp (famA K K' ν β) := by positivity
      apply mul_le_mul (exp_le_exp.mpr (by linarith)) _ (by linarith [ht.1]) (exp_pos _).le
      have : 4 * t ≤ 4 * x := by linarith [ht.2]
      linarith
    have hζ : |innerC0 + Pstar (famA K K' ν β) * (t - 1)| ≤ ζmax := by
      have h1 : |t - 1| ≤ 1 + x := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hPmx : 0 ≤ Pmax := le_trans hP0.le (hPle.trans hPm)
      calc |innerC0 + Pstar (famA K K' ν β) * (t - 1)|
          ≤ |innerC0| + |Pstar (famA K K' ν β) * (t - 1)| := abs_add_le _ _
        _ = |innerC0| + Pstar (famA K K' ν β) * |t - 1| := by
            rw [abs_mul, abs_of_pos hP0]
        _ ≤ 5 / 4 + Pmax * (1 + x) := by
            have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
            have h3 : Pstar (famA K K' ν β) * |t - 1| ≤ Pmax * (1 + x) :=
              mul_le_mul (hPle.trans hPm) h1 (abs_nonneg _) hPmx
            linarith
    refine ⟨hRd1, hR0, hRm, ?_⟩
    have hζ0 : 0 ≤ 1 + ζmax := by linarith [abs_nonneg (innerC0 + Pstar (famA K K' ν β) * (t - 1))]
    have h1 : |β * deriv (fun β => profR K K' ν β t) β| ≤ 10200 * (1 + ζmax) * Rmax := by
      refine hRd2.trans ?_
      apply mul_le_mul (by linarith) hRm hR0 (by linarith)
    rw [abs_mul, abs_of_pos hβ0] at h1
    rw [le_div_iff₀ hβ₀0]
    have h2 : 0 ≤ |deriv (fun β => profR K K' ν β t) β| := abs_nonneg _
    nlinarith
  have hAmax0 : 0 ≤ Amax := (hU β₀ (mem_ball_self hδ)).2.1.trans (hU β₀ (mem_ball_self hδ)).2.2.1
  have hRmax0 : 0 ≤ Rmax :=
    le_trans ((hU β₀ (mem_ball_self hδ)).2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.1
      ((hU β₀ (mem_ball_self hδ)).2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.2.1
  have hHb : ∀ β ∈ ball β₀ (β₀ / 2), ∀ t ∈ Icc 0 x,
      |2 * famA K K' ν β - profR K K' ν β t| ≤ 2 * Amax + Rmax := by
    intro β hβ t ht
    obtain ⟨-, hA0, hAle, -, hR, -⟩ := hU β hβ
    obtain ⟨-, hR0, hRm, -⟩ := hR t ht
    rw [abs_le]; constructor <;> linarith
  have hH'b : ∀ β ∈ ball β₀ (β₀ / 2), ∀ t ∈ Icc 0 x,
      |2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β| ≤
        2 * (22 / (5 * β₀)) + 20400 * (1 + ζmax) * Rmax / β₀ := by
    intro β hβ t ht
    obtain ⟨-, -, -, hA'b, hR, -⟩ := hU β hβ
    obtain ⟨-, -, -, hR'b⟩ := hR t ht
    calc |2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β|
        ≤ |2 * deriv (famA K K' ν) β| + |deriv (fun β => profR K K' ν β t) β| := abs_sub _ _
      _ = 2 * |deriv (famA K K' ν) β| + |deriv (fun β => profR K K' ν β t) β| := by
          rw [abs_mul, abs_two]
      _ ≤ 2 * (22 / (5 * β₀)) + 20400 * (1 + ζmax) * Rmax / β₀ := by linarith
  have hΦ := gw_param_integral_deriv (B := famA K K' ν) (B' := deriv (famA K K' ν))
    (H := fun β t => 2 * famA K K' ν β - profR K K' ν β t)
    (H' := fun β t => 2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β)
    hδ hx (fun β hβ => (hU β hβ).1) (fun β hβ => (hU β hβ).2.1) (fun β hβ => (hU β hβ).2.2.2.1)
    (fun β hβ t ht => ((hU β hβ).1.const_mul 2).sub ((hU β hβ).2.2.2.2.1 t ht).1)
    (fun β hβ => continuousOn_const.sub (hU β hβ).2.2.2.2.2) hHb hH'b
  have hrep : (fun β => asmW' K K' β ν (mZero K K' β ν) x) =ᶠ[𝓝 β₀]
      fun β => exp (famA K K' ν β * x ^ 2 / 2) *
        ∫ t in (0 : ℝ)..x, gw (famA K K' ν β) t * (2 * famA K K' ν β - profR K K' ν β t) := by
    filter_upwards [ball_mem_nhds β₀ hδ] with β hβ
    obtain ⟨hb1, -, -⟩ := hball β hβ
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrw, -⟩ := hP β hb1 ν hν
    rw [← hrw x hx, ← mul_assoc, mul_comm (exp _) (gw _ _), gw_mul_exp, one_mul]
  have hexp : HasDerivAt (fun β => exp (famA K K' ν β * x ^ 2 / 2))
      (exp (famA K K' ν β₀ * x ^ 2 / 2) * (deriv (famA K K' ν) β₀ * x ^ 2 / 2)) β₀ :=
    (((hU β₀ (mem_ball_self hδ)).1.mul_const (x ^ 2)).div_const 2).exp
  have hprod := hexp.fun_mul hΦ
  have hw0rep := hrep.eq_of_nhds
  refine (hprod.congr_of_eventuallyEq hrep).congr_deriv ?_
  rw [hw0rep]; ring

set_option maxHeartbeats 16000000 in
/-- **The parameter derivative of the fuel gradient** at fixed `x`:
`∂_βf'(x) = (a'x²/(2ν))f'(x) + e^{ax²/(2ν)}∫_0^x m_ν(-(a't²/(2ν))(r - μf/ν) + ∂_β(r - μf/ν))`. -/
theorem flux_f_param_deriv (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
      HasDerivAt (fun β => asmF' K K' β ν (mZero K K' β ν) x)
        (deriv (famA K K' ν) β₀ / ν * x ^ 2 / 2 * asmF' K K' β₀ ν (mZero K K' β₀ ν) x +
          exp (famA K K' ν β₀ / ν * x ^ 2 / 2) *
            ∫ t in (0 : ℝ)..x, gw (famA K K' ν β₀ / ν) t *
              (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
                  (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
                (deriv (fun β => profR K K' ν β t) β₀ -
                  (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
                    famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν))) β₀ := by
  obtain ⟨β₁, hβ₁, hP⟩ := fam_point hF
  refine ⟨2 * β₁, by positivity, fun β₀ hβ₀ ν hν x hx => ?_⟩
  have hβ₀0 : 0 < β₀ := by linarith
  have hδ : 0 < β₀ / 2 := by positivity
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  have hball : ∀ β ∈ ball β₀ (β₀ / 2), β₁ ≤ β ∧ β₀ / 2 ≤ β ∧ β ≤ 2 * β₀ := by
    intro β hβ
    rw [mem_ball, Real.dist_eq, abs_lt] at hβ
    refine ⟨by linarith, by linarith, by linarith⟩
  set Amax := 3 * log (2 * β₀) with hAmax
  set Pmax := 4 * Amax * exp Amax with hPmax
  set Rmax := exp (2 * Amax) * (Pmax + 4 + 4 * x) with hRmax
  set Fmax := Pmax + 4 + 4 * x with hFmax
  set Mmax := 10 ^ 5 * Amax ^ 6 with hMmax
  set ζmax := 5 / 4 + Pmax * (1 + x) with hζmax
  have hC0 := innerC0_bounds
  have hU : ∀ β ∈ ball β₀ (β₀ / 2),
      HasDerivAt (famA K K' ν) (deriv (famA K K' ν) β) β ∧ 0 ≤ famA K K' ν β ∧
      famA K K' ν β ≤ Amax ∧ |deriv (famA K K' ν) β| ≤ 22 / (5 * β₀) ∧
      HasDerivAt (famMu K K' ν) (deriv (famMu K K' ν) β) β ∧ 0 ≤ famMu K K' ν β ∧
      famMu K K' ν β ≤ Mmax ∧ |deriv (famMu K K' ν) β| ≤ 10 * Mmax / β₀ ∧
      (∀ t ∈ Icc 0 x, HasDerivAt (fun β => profR K K' ν β t)
          (deriv (fun β => profR K K' ν β t) β) β ∧
        0 ≤ profR K K' ν β t ∧ profR K K' ν β t ≤ Rmax ∧
        |deriv (fun β => profR K K' ν β t) β| ≤ 20400 * (1 + ζmax) * Rmax / β₀) ∧
      (∀ t ∈ Icc 0 x, HasDerivAt (fun β => profF K K' ν β t)
          (deriv (fun β => profF K K' ν β t) β) β ∧
        0 ≤ profF K K' ν β t ∧ profF K K' ν β t ≤ Fmax ∧
        |deriv (fun β => profF K K' ν β t) β| ≤ 20000 * (1 + ζmax) * Fmax / β₀) ∧
      ContinuousOn (profR K K' ν β) (Icc 0 x) ∧ ContinuousOn (profF K K' ν β) (Icc 0 x) := by
    intro β hβ
    obtain ⟨hb1, hb2, hb3⟩ := hball β hβ
    obtain ⟨ha5, ha3, hA', hA1, hA2, hM', hM1, hM0, hMle, hRd, hFd, hfenv, hRb, hP0, hPle, hFc,
      hRc, -, -⟩ := hP β hb1 ν hν
    have hβ0 : 0 < β := by linarith
    have hAle : famA K K' ν β ≤ Amax := by
      have : log β ≤ log (2 * β₀) := Real.log_le_log hβ0 hb3
      rw [hAmax]; linarith
    have hA0 : 0 ≤ famA K K' ν β := by linarith
    have hPm : 4 * famA K K' ν β * exp (famA K K' ν β) ≤ Pmax := by
      rw [hPmax]
      apply mul_le_mul (by linarith) (exp_le_exp.mpr hAle) (exp_pos _).le (by linarith)
    have hPmx : 0 ≤ Pmax := le_trans hP0.le (hPle.trans hPm)
    have hA'b : |deriv (famA K K' ν) β| ≤ 22 / (5 * β₀) := by
      have hpos : 0 < deriv (famA K K' ν) β := by
        by_contra h; push Not at h
        have := mul_nonpos_of_nonneg_of_nonpos hβ0.le h; linarith
      rw [abs_of_pos hpos, le_div_iff₀ (by positivity)]
      have : β * deriv (famA K K' ν) β * 2 ≥ β₀ * deriv (famA K K' ν) β := by nlinarith
      nlinarith
    have hMm : famMu K K' ν β ≤ Mmax := by
      refine hMle.trans ?_
      rw [hMmax]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hAle 6) (by norm_num)
    have hM'b : |deriv (famMu K K' ν) β| ≤ 10 * Mmax / β₀ := by
      rw [abs_mul, abs_of_pos hβ0] at hM1
      rw [le_div_iff₀ hβ₀0]
      have h2 : 0 ≤ |deriv (famMu K K' ν) β| := abs_nonneg _
      nlinarith
    have hζ : ∀ t ∈ Icc 0 x, |innerC0 + Pstar (famA K K' ν β) * (t - 1)| ≤ ζmax := by
      intro t ht
      have h1 : |t - 1| ≤ 1 + x := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      calc |innerC0 + Pstar (famA K K' ν β) * (t - 1)|
          ≤ |innerC0| + |Pstar (famA K K' ν β) * (t - 1)| := abs_add_le _ _
        _ = |innerC0| + Pstar (famA K K' ν β) * |t - 1| := by
            rw [abs_mul, abs_of_pos hP0]
        _ ≤ 5 / 4 + Pmax * (1 + x) := by
            have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
            have h3 : Pstar (famA K K' ν β) * |t - 1| ≤ Pmax * (1 + x) :=
              mul_le_mul (hPle.trans hPm) h1 (abs_nonneg _) hPmx
            linarith
    have hζ0 : 0 ≤ 1 + ζmax := by
      have := hζ 0 ⟨le_rfl, hx⟩
      linarith [abs_nonneg (innerC0 + Pstar (famA K K' ν β) * (0 - 1))]
    refine ⟨hA', hA0, hAle, hA'b, hM', hM0.le, hMm, hM'b, fun t ht => ?_, fun t ht => ?_,
      hRc.mono Icc_subset_Ici_self, hFc.mono Icc_subset_Ici_self⟩
    · obtain ⟨hRd1, hRd2⟩ := hRd t ht.1
      obtain ⟨hR0, hR1⟩ := hRb t ht.1
      have hRm : profR K K' ν β t ≤ Rmax := by
        refine hR1.trans ?_
        rw [hRmax]
        have hPm0 : 0 ≤ 4 * famA K K' ν β * exp (famA K K' ν β) := by positivity
        apply mul_le_mul (exp_le_exp.mpr (by linarith)) _ (by linarith [ht.1]) (exp_pos _).le
        have : 4 * t ≤ 4 * x := by linarith [ht.2]
        linarith
      refine ⟨hRd1, hR0, hRm, ?_⟩
      have h1 : |β * deriv (fun β => profR K K' ν β t) β| ≤ 10200 * (1 + ζmax) * Rmax := by
        refine hRd2.trans ?_
        apply mul_le_mul (by linarith [hζ t ht]) hRm hR0 (by linarith)
      rw [abs_mul, abs_of_pos hβ0] at h1
      rw [le_div_iff₀ hβ₀0]
      have h2 : 0 ≤ |deriv (fun β => profR K K' ν β t) β| := abs_nonneg _
      nlinarith
    · obtain ⟨hFd1, hFd2⟩ := hFd t ht.1
      obtain ⟨hF0, hF1⟩ := hfenv t ht.1
      have hFm : profF K K' ν β t ≤ Fmax := by
        refine hF1.trans ?_
        rw [hFmax]
        have : 4 * t ≤ 4 * x := by linarith [ht.2]
        linarith
      refine ⟨hFd1, hF0.le, hFm, ?_⟩
      have h1 : |β * deriv (fun β => profF K K' ν β t) β| ≤ 10000 * (1 + ζmax) * Fmax := by
        refine hFd2.trans ?_
        apply mul_le_mul (by linarith [hζ t ht]) hFm hF0.le (by linarith)
      rw [abs_mul, abs_of_pos hβ0] at h1
      rw [le_div_iff₀ hβ₀0]
      have h2 : 0 ≤ |deriv (fun β => profF K K' ν β t) β| := abs_nonneg _
      nlinarith
  have hb0 := hU β₀ (mem_ball_self hδ)
  have hRmax0 : 0 ≤ Rmax := le_trans (hb0.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.1
    (hb0.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.2.1
  have hFmax0 : 0 ≤ Fmax := le_trans (hb0.2.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.1
    (hb0.2.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.2.1
  have hMmax0 : 0 ≤ Mmax := le_trans hb0.2.2.2.2.2.1 hb0.2.2.2.2.2.2.1
  have hB : ∀ β ∈ ball β₀ (β₀ / 2), HasDerivAt (fun β => famA K K' ν β / ν)
      (deriv (famA K K' ν) β / ν) β := fun β hβ => (hU β hβ).1.div_const ν
  have hB0 : ∀ β ∈ ball β₀ (β₀ / 2), 0 ≤ famA K K' ν β / ν := fun β hβ =>
    div_nonneg (hU β hβ).2.1 hν0.le
  have hB'b : ∀ β ∈ ball β₀ (β₀ / 2), |deriv (famA K K' ν) β / ν| ≤ 2 * (22 / (5 * β₀)) := by
    intro β hβ
    rw [abs_div, abs_of_pos hν0, div_eq_mul_one_div]
    have h1 := (hU β hβ).2.2.2.1
    have h0 : 0 ≤ |deriv (famA K K' ν) β| := abs_nonneg _
    calc |deriv (famA K K' ν) β| * (1 / ν) ≤ 22 / (5 * β₀) * 2 :=
          mul_le_mul h1 hν2 (by positivity) (by positivity)
      _ = 2 * (22 / (5 * β₀)) := by ring
  have hHb : ∀ β ∈ ball β₀ (β₀ / 2), ∀ t ∈ Icc 0 x,
      |profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν| ≤ Rmax + 2 * (Mmax * Fmax) := by
    intro β hβ t ht
    obtain ⟨-, -, -, -, -, hM0, hMm, -, hR, hFf, -⟩ := hU β hβ
    obtain ⟨-, hR0, hRm, -⟩ := hR t ht
    obtain ⟨-, hF0, hFm, -⟩ := hFf t ht
    have h1 : famMu K K' ν β * profF K K' ν β t / ν ≤ 2 * (Mmax * Fmax) := by
      rw [div_eq_mul_one_div]
      have := mul_le_mul hMm hFm hF0 hMmax0
      calc famMu K K' ν β * profF K K' ν β t * (1 / ν) ≤ Mmax * Fmax * 2 :=
            mul_le_mul this hν2 (by positivity) (by positivity)
        _ = 2 * (Mmax * Fmax) := by ring
    have h2 : 0 ≤ famMu K K' ν β * profF K K' ν β t / ν := by positivity
    rw [abs_le]; constructor <;> linarith
  have hH'b : ∀ β ∈ ball β₀ (β₀ / 2), ∀ t ∈ Icc 0 x,
      |deriv (fun β => profR K K' ν β t) β -
          (deriv (famMu K K' ν) β * profF K K' ν β t +
            famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν| ≤
        20400 * (1 + ζmax) * Rmax / β₀ +
          2 * (10 * Mmax / β₀ * Fmax + Mmax * (20000 * (1 + ζmax) * Fmax / β₀)) := by
    intro β hβ t ht
    obtain ⟨-, -, -, -, -, hM0, hMm, hM'b, hR, hFf, -⟩ := hU β hβ
    obtain ⟨-, -, -, hR'b⟩ := hR t ht
    obtain ⟨-, hF0, hFm, hF'b⟩ := hFf t ht
    have h1 : |deriv (famMu K K' ν) β * profF K K' ν β t +
        famMu K K' ν β * deriv (fun β => profF K K' ν β t) β| ≤
        10 * Mmax / β₀ * Fmax + Mmax * (20000 * (1 + ζmax) * Fmax / β₀) := by
      calc _ ≤ |deriv (famMu K K' ν) β * profF K K' ν β t| +
            |famMu K K' ν β * deriv (fun β => profF K K' ν β t) β| := abs_add_le _ _
        _ = |deriv (famMu K K' ν) β| * profF K K' ν β t +
            famMu K K' ν β * |deriv (fun β => profF K K' ν β t) β| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hF0, abs_of_nonneg hM0]
        _ ≤ _ := add_le_add (mul_le_mul hM'b hFm hF0 (by positivity))
            (mul_le_mul hMm hF'b (abs_nonneg _) hMmax0)
    have h2 : |(deriv (famMu K K' ν) β * profF K K' ν β t +
        famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν| ≤
        2 * (10 * Mmax / β₀ * Fmax + Mmax * (20000 * (1 + ζmax) * Fmax / β₀)) := by
      rw [abs_div, abs_of_pos hν0, div_eq_mul_one_div]
      calc _ ≤ (10 * Mmax / β₀ * Fmax + Mmax * (20000 * (1 + ζmax) * Fmax / β₀)) * 2 :=
            mul_le_mul h1 hν2 (by positivity) (le_trans (abs_nonneg _) h1)
        _ = _ := by ring
    calc _ ≤ |deriv (fun β => profR K K' ν β t) β| +
          |(deriv (famMu K K' ν) β * profF K K' ν β t +
            famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν| := abs_sub _ _
      _ ≤ _ := add_le_add hR'b h2
  have hΦ := gw_param_integral_deriv (B := fun β => famA K K' ν β / ν)
    (B' := fun β => deriv (famA K K' ν) β / ν)
    (H := fun β t => profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν)
    (H' := fun β t => deriv (fun β => profR K K' ν β t) β -
      (deriv (famMu K K' ν) β * profF K K' ν β t +
        famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν)
    hδ hx hB hB0 hB'b
    (fun β hβ t ht => ((hU β hβ).2.2.2.2.2.2.2.2.1 t ht).1.sub
      (((hU β hβ).2.2.2.2.1.fun_mul ((hU β hβ).2.2.2.2.2.2.2.2.2.1 t ht).1).div_const ν))
    (fun β hβ => (hU β hβ).2.2.2.2.2.2.2.2.2.2.1.sub
      ((continuousOn_const.mul (hU β hβ).2.2.2.2.2.2.2.2.2.2.2).div_const ν)) hHb hH'b
  have hrep : (fun β => asmF' K K' β ν (mZero K K' β ν) x) =ᶠ[𝓝 β₀]
      fun β => exp (famA K K' ν β / ν * x ^ 2 / 2) *
        ∫ t in (0 : ℝ)..x, gw (famA K K' ν β / ν) t *
          (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν) := by
    filter_upwards [ball_mem_nhds β₀ hδ] with β hβ
    obtain ⟨hb1, -, -⟩ := hball β hβ
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrf⟩ := hP β hb1 ν hν
    rw [← hrf x hx, ← mul_assoc, mul_comm (exp _) (gw _ _), gw_mul_exp, one_mul]
  have hexp : HasDerivAt (fun β => exp (famA K K' ν β / ν * x ^ 2 / 2))
      (exp (famA K K' ν β₀ / ν * x ^ 2 / 2) * (deriv (famA K K' ν) β₀ / ν * x ^ 2 / 2)) β₀ :=
    (((hB β₀ (mem_ball_self hδ)).mul_const (x ^ 2)).div_const 2).exp
  have hprod := hexp.fun_mul hΦ
  have hf0rep := hrep.eq_of_nhds
  refine (hprod.congr_of_eventuallyEq hrep).congr_deriv ?_
  rw [hf0rep]; ring

end ThermoBlowup
