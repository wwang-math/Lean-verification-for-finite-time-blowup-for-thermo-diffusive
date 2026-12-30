/-
# The cold fuel flux of (H8) for the constructed family

Hypothesis (H8) of Section `uc8:profile` (the cold fuel cancellation) contains, on the cold
interval `[0, x_c]`, `x_c = x(-M log P)`: `0 < U₀ = Lf/β ≤ 1` and `m_ν|Df| ≤ N(a)μP`
(`m_ν = e^{-ax²/(2ν)}`, `D = -x∂_x`). For the constructed family both follow from the fuel
equation in flux form: `g = m_νf'` has `g' = -m_ν(μ - E)f/ν` and `g(0) = 0`; on `[0, x_c]`
`E ≤ μ` and `0 < f ≤ f(0) = βν` (`profile_H1_fuel`), so `-μβ ≤ g' ≤ 0`, `|g(x)| ≤ μβx`, and
`m_ν|Df| ≤ μβx² ≤ 2μP`. The parameter-derivative parts `|f - ḟ|`, `|Dḟ|` of (H8) are not part of
this file.
-/
import ThermoBlowup.SdotFamily
import ThermoBlowup.ProfileHyp

open Real Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **(H8), the fuel flux part, for the constructed family.** For every `M ≥ 10`, for all large
`β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero (maximum-defined scale `P`), on
`[0, x_c]`, `x_c = 1 + (-M log P - c₀)/P`: `0 < Lf/β ≤ 1` and
`e^{-ax²/(2ν)}|xf'(x)| ≤ 2μP`. -/
theorem profile_H8_flux (hF : ColdFamily K K') {M : ℝ} (hM : 10 ≤ M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∀ ξ ∈ Icc 0 (1 + (-(M * log (asmP K K' β ν y ξm)) - innerC0) / asmP K K' β ν y ξm),
          0 < 1 / ν * asmF K K' β ν y ξ / β ∧ 1 / ν * asmF K K' β ν y ξ / β ≤ 1 ∧
          exp (-(y.2.2.2.1 * ξ ^ 2) / (2 * ν)) * |ξ * asmF' K K' β ν y ξ| ≤
            2 * mMu K ν y.2.2.2.1 y.2.2.1 * asmP K K' β ν y ξm := by
  obtain ⟨C, hC, β₁, hH1⟩ := profile_H1_fuel hF hM
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βP, hP⟩ := assembled_profile hF
  obtain ⟨βU, hU⟩ := input_matching hF
  refine ⟨max (max β₁ βA) (max βP βU), fun β hβ ν hν y hy hG => ?_⟩
  have h1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have h2 : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have h3 : βP ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have h4 : βU ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have F := hA β h2 ν hν y hy hG
  obtain ⟨ξm, hξm, hmax, hf00, hβP, hreg⟩ := hH1 β h1 ν hν y hy hG
  obtain ⟨y', hy', hG', -, -, hf'0, -, -, -, -⟩ := hP β h3 ν hν
  obtain ⟨huq, -, -, -⟩ := hU β h4 ν hν
  have hyy : y' = y := huq.unique ⟨hy', hG'⟩ ⟨hy, hG⟩
  subst hyy
  refine ⟨ξm, hξm, hmax, fun ξ hξ => ?_⟩
  have hb := F.hβ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν1 : ν ≤ 1 := hν.2
  have ha0 : 0 < y'.2.2.2.1 := by linarith [F.ha]
  set μ := mMu K ν y'.2.2.2.1 y'.2.2.1 with hμdef
  have hμ0 : 0 < μ := F.hμ.1
  set P := asmP K K' β ν y' ξm with hPdef
  set xc := 1 + (-(M * log P) - innerC0) / P with hxc
  -- the fuel bounds on `[0, ξ]`
  have hfI : ∀ t ∈ Icc 0 ξ, exp (asmW K K' β ν y' t) ≤ μ ∧ 0 < asmF K K' β ν y' t ∧
      asmF K K' β ν y' t ≤ β * ν := by
    intro t ht
    obtain ⟨-, hE, hf0, hfle⟩ := hreg t ⟨ht.1, ht.2.trans hξ.2⟩
    exact ⟨hE, hf0, hfle.trans hf00.le⟩
  obtain ⟨-, hfξ0, hfξ⟩ := hfI ξ ⟨hξ.1, le_rfl⟩
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one hb, one_div, inv_mul_le_iff₀ hν0]
    linarith
  -- the flux `g = m_νf'`
  set m : ℝ → ℝ := fun t => exp (-(y'.2.2.2.1 * t ^ 2) / (2 * ν)) with hm
  set g' : ℝ → ℝ := fun t => -(m t * (μ - exp (asmW K K' β ν y' t)) *
    asmF K K' β ν y' t / ν) with hg'
  have hg : ∀ t ∈ Icc 0 ξ, HasDerivAt (fun t => m t * asmF' K K' β ν y' t) (g' t) t := by
    intro t ht
    have hode := (F.ode t ht.1).2.1
    have hmd : HasDerivAt m (m t * (-(y'.2.2.2.1 * t) / ν)) t := by
      have h0 : HasDerivAt (fun t : ℝ => -(y'.2.2.2.1 * t ^ 2) / (2 * ν))
          (-(y'.2.2.2.1 * (2 * t)) / (2 * ν)) t := by
        have := ((hasDerivAt_pow 2 t).const_mul y'.2.2.2.1).neg.div_const (2 * ν)
        simpa using this
      have := h0.exp
      refine this.congr_deriv ?_
      simp only [hm]
      ring
    have := hmd.mul hode
    refine this.congr_deriv ?_
    simp only [hg']
    ring
  -- `-μβ ≤ g' ≤ 0` on `[0, ξ]`
  have hg'le : ∀ t ∈ Icc 0 ξ, g' t ≤ 0 := by
    intro t ht
    obtain ⟨hE, hf0, -⟩ := hfI t ht
    simp only [hg']
    have : 0 ≤ m t * (μ - exp (asmW K K' β ν y' t)) * asmF K K' β ν y' t / ν := by
      have hm0 : 0 < m t := exp_pos _
      have h0 : 0 ≤ μ - exp (asmW K K' β ν y' t) := by linarith
      exact div_nonneg (mul_nonneg (mul_nonneg hm0.le h0) hf0.le) hν0.le
    linarith
  have hg'ge : ∀ t ∈ Icc 0 ξ, -(μ * β) ≤ g' t := by
    intro t ht
    obtain ⟨hE, hf0, hfle⟩ := hfI t ht
    simp only [hg']
    have hm0 : 0 < m t := exp_pos _
    have hm1 : m t ≤ 1 := by
      simp only [hm]; rw [Real.exp_le_one_iff]
      have : 0 ≤ y'.2.2.2.1 * t ^ 2 / (2 * ν) := by positivity
      rw [neg_div]; linarith
    have hE0 := exp_pos (asmW K K' β ν y' t)
    have h5 : m t * (μ - exp (asmW K K' β ν y' t)) ≤ μ := by
      have : μ - exp (asmW K K' β ν y' t) ≤ μ := by linarith
      have : 0 ≤ μ - exp (asmW K K' β ν y' t) := by linarith
      nlinarith
    have h6 : m t * (μ - exp (asmW K K' β ν y' t)) * asmF K K' β ν y' t ≤ μ * (β * ν) := by
      have h7 : 0 ≤ m t * (μ - exp (asmW K K' β ν y' t)) := by
        have h0 : 0 ≤ μ - exp (asmW K K' β ν y' t) := by linarith
        exact mul_nonneg hm0.le h0
      exact mul_le_mul h5 hfle hf0.le hμ0.le
    have h8 : m t * (μ - exp (asmW K K' β ν y' t)) * asmF K K' β ν y' t / ν ≤ μ * β := by
      rw [div_le_iff₀ hν0]; linarith
    linarith
  have hgξ0 : m 0 * asmF' K K' β ν y' 0 = 0 := by rw [hf'0, mul_zero]
  have hup := sub_le_sub_of_hasDerivAt_le (φ := fun t => m t * asmF' K K' β ν y' t) (φ' := g')
    (ψ := fun _ => (0 : ℝ)) (ψ' := fun _ => 0) hξ.1 hg (fun t _ => hasDerivAt_const t 0) hg'le
  have hlo := sub_le_sub_of_hasDerivAt_le (φ := fun t => -(μ * β) * t)
    (φ' := fun _ => -(μ * β)) (ψ := fun t => m t * asmF' K K' β ν y' t) (ψ' := g') hξ.1
    (fun t _ => (hasDerivAt_id t).const_mul (-(μ * β)) |>.congr_deriv (mul_one _)) hg hg'ge
  simp only [sub_self, mul_zero, sub_zero] at hup hlo
  rw [hgξ0] at hup hlo
  -- `|m_νf'(ξ)| ≤ μβξ`
  have habs : |m ξ * asmF' K K' β ν y' ξ| ≤ μ * β * ξ := by
    rw [abs_le]; constructor <;> nlinarith
  have hxc1 : xc ≤ 1 := by
    rw [hxc]
    have hP1 : 1 ≤ P := by
      have hb1 : 2 ≤ β := by
        have := F.hlog
        have := Real.add_one_le_exp (log β)
        rw [Real.exp_log hb] at this
        linarith
      nlinarith [hν.1]
    have hlog : 0 ≤ log P := Real.log_nonneg hP1
    have hP0 : 0 < P := by linarith
    have : (-(M * log P) - innerC0) / P ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hP0.le
      have := innerC0_bounds
      have hlogP : 5 / 4 ≤ M * log P := by
        have hP2 : (1000 : ℝ) ≤ P := by
          have hb1 : (10 : ℝ) ^ 6 ≤ β := by
            have := F.hlog
            have := Real.add_one_le_exp (log β)
            rw [Real.exp_log hb] at this
            linarith
          nlinarith [hν.1]
        have : log 1000 ≤ log P := Real.log_le_log (by norm_num) hP2
        have h1000 : (1 / 4 : ℝ) ≤ log 1000 := by
          have := Real.add_one_le_exp (1 / 4 : ℝ)
          have h5 : exp (1 / 4 : ℝ) ≤ 1000 := by
            have := exp_half_lt_two
            have : exp (1 / 4 : ℝ) ≤ exp (1 / 2) := exp_le_exp.mpr (by norm_num)
            linarith
          calc (1 / 4 : ℝ) = log (exp (1 / 4)) := (Real.log_exp _).symm
            _ ≤ log 1000 := Real.log_le_log (exp_pos _) h5
        nlinarith
      linarith [this.1]
    linarith
  have hξ1 : ξ ≤ 1 := hξ.2.trans hxc1
  have hβP2 : β ≤ 2 * P := by nlinarith [hν.1]
  calc exp (-(y'.2.2.2.1 * ξ ^ 2) / (2 * ν)) * |ξ * asmF' K K' β ν y' ξ|
      = ξ * |m ξ * asmF' K K' β ν y' ξ| := by
        simp only [hm]
        rw [abs_mul, abs_mul, abs_of_nonneg hξ.1, abs_of_pos (exp_pos _)]
        ring
    _ ≤ ξ * (μ * β * ξ) := mul_le_mul_of_nonneg_left habs hξ.1
    _ ≤ 1 * (μ * β * 1) := by
        apply mul_le_mul hξ1 (mul_le_mul_of_nonneg_left hξ1 (by positivity))
          (mul_nonneg (mul_nonneg hμ0.le hb.le) hξ.1) zero_le_one
    _ ≤ 2 * μ * P := by nlinarith

end ThermoBlowup
