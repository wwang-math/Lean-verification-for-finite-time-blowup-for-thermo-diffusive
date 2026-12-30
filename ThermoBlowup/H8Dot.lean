/-
# The parameter-derivative part of (H8) for the constructed family: `m_ν|xḟ'| ≤ N(a)μP`

On the cold interval `[0, x_c]` of (H8), the parameter derivative `ḟ' = β∂_βf'` at fixed `x`
satisfies `m_ν|xḟ'| ≤ N(a)μP` (`m_ν = e^{-ax²/(2ν)}`). From `flux_f_param_deriv`,
`m_ν(x)ḟ'(x) = (βa'/ν)(x²/2)m_νf'(x) + ∫_0^x m_ν β∂_β(r - μf/ν) - (βa'/ν)(t²/2)m_ν(r - μf/ν)`;
on `[0, x_c]`, `m_ν|xf'| ≤ 2μP` (`profile_H8_flux`), `r ≤ 2CP³e^{-M log P}` ((H4) and
`f ≤ f(0) ≤ P`), `|βr'| ≤ 10200(1 + |ζ|)r`, `|βμ'| ≤ 5μ` and the sharp cold fuel bound
`|βḟ| ≤ 10000(2 + Ẑ)f` (`param_fuel_sharp`).
-/
import ThermoBlowup.FluxFamily
import ThermoBlowup.ParamSharp

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 40000000 in
/-- **(H8), the parameter-derivative part `m_ν|Dḟ| ≤ N(a)μP`, for the constructed family**
(with `Dḟ` the parameter derivative `x β∂_βf'` of `Df` at fixed `x`). -/
theorem profile_H8_Dfdot (hF : ColdFamily K K') {M : ℝ} (hM : 10 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β₀ ν (mZero K K' β₀ ν) ξ ≤
          asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) ∧
        1 + (-(M * log (asmP K K' β₀ ν (mZero K K' β₀ ν) ξm)) - innerC0) /
            asmP K K' β₀ ν (mZero K K' β₀ ν) ξm ≤ 1 ∧
        ∀ x ∈ Icc 0 (1 + (-(M * log (asmP K K' β₀ ν (mZero K K' β₀ ν) ξm)) - innerC0) /
            asmP K K' β₀ ν (mZero K K' β₀ ν) ξm),
          ∃ fpd : ℝ, HasDerivAt (fun β => asmF' K K' β ν (mZero K K' β ν) x) fpd β₀ ∧
            exp (-(famA K K' ν β₀ * x ^ 2) / (2 * ν)) * |asmF' K K' β₀ ν (mZero K K' β₀ ν) x| ≤
              C * famA K K' ν β₀ * famMu K K' ν β₀ * asmP K K' β₀ ν (mZero K K' β₀ ν) ξm ∧
            exp (-(famA K K' ν β₀ * x ^ 2) / (2 * ν)) * |β₀ * fpd| ≤
              C * famA K K' ν β₀ * famMu K K' ν β₀ * asmP K K' β₀ ν (mZero K K' β₀ ν) ξm ∧
            exp (-(famA K K' ν β₀ * x ^ 2) / (2 * ν)) * |x * (β₀ * fpd)| ≤
              C * famA K K' ν β₀ * famMu K K' ν β₀ * asmP K K' β₀ ν (mZero K K' β₀ ν) ξm := by
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF hM
  refine ⟨10 ^ 6 + 3 * 10 ^ 12 * C₂, by positivity, ?_⟩
  obtain ⟨β₃, hβ₃, hD⟩ := flux_f_param_deriv hF
  obtain ⟨β₄, hβ₄, hP⟩ := fam_point hF
  obtain ⟨β₅, h8⟩ := profile_H8_flux hF hM
  obtain ⟨β₆, hS⟩ := param_fuel_sharp hF
  obtain ⟨β₇, hZ⟩ := mZero_spec hF
  obtain ⟨β₈, hA⟩ := asm_facts hF
  refine ⟨max (max (max β₂ β₃) (max β₄ β₅)) (max β₆ (max β₇ β₈)), fun β₀ hβ ν hν => ?_⟩
  have hm1 := le_max_left (max (max β₂ β₃) (max β₄ β₅)) (max β₆ (max β₇ β₈))
  have hm2 := le_max_right (max (max β₂ β₃) (max β₄ β₅)) (max β₆ (max β₇ β₈))
  have hb2 : β₂ ≤ β₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hb3 : β₃ ≤ β₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hb4 : β₄ ≤ β₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hb5 : β₅ ≤ β₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hb6 : β₆ ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm2) hβ
  have hb7 : β₇ ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβ
  have hb8 : β₈ ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2) hβ
  obtain ⟨hy, hy0⟩ := hZ β₀ hb7 ν hν
  have F := hA β₀ hb8 ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i⟩, -, -, hH4⟩ :=
    hH β₀ hb2 ν hν _ hy hy0
  obtain ⟨ξm', hξm', hmax', hflux⟩ := h8 β₀ hb5 ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξm' hmax hmax'
  rw [← hPeq] at hflux
  obtain ⟨ha5, ha3, -, hA1, hA2, -, hM1, hμ0, -, hRd, hFd, hfenv, hRb, hP0, hPle, -, -, -, hrf⟩ :=
    hP β₀ hb4 ν hν
  refine ⟨ξm, hξm, hmax, ?_⟩
  set y := mZero K K' β₀ ν with hydef
  set a := famA K K' ν β₀ with hadef
  set μ := famMu K K' ν β₀ with hμdef
  set Q := asmP K K' β₀ ν y ξm with hQdef
  set xc := 1 + (-(M * log Q) - innerC0) / Q with hxcdef
  have hae : y.2.2.2.1 = a := rfl
  have hμe : mMu K ν y.2.2.2.1 y.2.2.1 = μ := rfl
  have hβ0 : 0 < β₀ := F.hβ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (exp_pos _) h1a
  -- `Q ≥ 1000`, `log Q ≥ 0`
  have hQ1 : 1 ≤ Q := by
    have : exp (a / 3) ≥ 1 := Real.one_le_exp (by positivity)
    rw [hae] at h1a; linarith
  have hlogQ : 0 ≤ log Q := Real.log_nonneg hQ1
  -- the cold interval lies in `[0, 1]`
  have hxc1 : xc ≤ 1 := by
    have hC0 := innerC0_bounds
    have h1 : 0 ≤ (M * log Q + innerC0) / Q := by
      apply div_nonneg _ hQ0.le
      have hlq : a / 3 ≤ log Q := by
        have := Real.log_le_log (exp_pos _) h1a
        rwa [Real.log_exp] at this
      nlinarith [hC0.1]
    have e : xc = 1 - (M * log Q + innerC0) / Q := by rw [hxcdef]; ring
    linarith
  refine ⟨hxc1, fun x hx => ?_⟩
  obtain ⟨hx0, hxx⟩ := hx
  have hx1 : x ≤ 1 := hxx.trans hxc1
  -- the derivative formula
  have hDx := hD β₀ hb3 ν hν x hx0
  refine ⟨_, hDx, ?_⟩
  -- the bounds of the pieces on `[0, x]`
  have hpt : ∀ t ∈ Icc 0 x,
      β₀ * |gw (a / ν) t * (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
          (profR K K' ν β₀ t - μ * profF K K' ν β₀ t / ν) +
        (deriv (fun β => profR K K' ν β t) β₀ -
          (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
            μ * deriv (fun β => profF K K' ν β t) β₀) / ν))| ≤
      (11 / 5 + 10200 * (9 / 4 + Pstar a)) * (2 * C₂ * Q ^ 3 * exp (-(M * log Q))) +
        (22 / 5 + 10 + 20000 * (2 + cutZ (β₀ * exp (1 / 24)))) * (μ * Q) := by
    intro t ht
    have ht0 := ht.1
    have htx : t ∈ Icc 0 xc := ⟨ht.1, ht.2.trans hxx⟩
    have ht1 : t ≤ 1 := ht.2.trans hx1
    have hg0 := gw_pos (a / ν) t
    have hg1 : gw (a / ν) t ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]
      have : 0 ≤ a / ν * t ^ 2 := by positivity
      linarith
    -- the fuel on the cold interval
    obtain ⟨hfpos, hfle⟩ := h1i t htx
    have hf0 : profF K K' ν β₀ t ≤ Q := by
      show asmF K K' β₀ ν y t ≤ Q
      rw [h1g] at hfle; linarith
    have hfp : 0 < profF K K' ν β₀ t := hfpos
    -- the reaction on the cold interval
    have hE := hH4 t htx
    have hR0 : 0 ≤ profR K K' ν β₀ t := (hRb t ht0).1
    have hR : profR K K' ν β₀ t ≤ 2 * C₂ * Q ^ 3 * exp (-(M * log Q)) := by
      show 1 / ν * exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t ≤ _
      have hf0' : asmF K K' β₀ ν y t ≤ Q := hf0
      calc 1 / ν * exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t
          ≤ 2 * (C₂ * Q ^ 2 * exp (-(M * log Q))) * Q :=
            mul_le_mul (mul_le_mul hν2 hE (exp_pos _).le (by norm_num)) hf0' hfpos.le
              (by positivity)
        _ = 2 * C₂ * Q ^ 3 * exp (-(M * log Q)) := by ring
    -- the parameter derivatives
    have hA'b : |β₀ * deriv (famA K K' ν) β₀| ≤ 11 / 5 := by
      rw [abs_le]; constructor <;> linarith
    have hζ : |innerC0 + Pstar a * (t - 1)| ≤ 5 / 4 + Pstar a := by
      have hC0 := innerC0_bounds
      have h1 : |t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |innerC0 + Pstar a * (t - 1)| ≤ |innerC0| + |Pstar a * (t - 1)| := abs_add_le _ _
        _ = |innerC0| + Pstar a * |t - 1| := by rw [abs_mul, abs_of_pos hP0]
        _ ≤ 5 / 4 + Pstar a * 1 := by
            have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
            have h3 := mul_le_mul_of_nonneg_left h1 hP0.le
            linarith
        _ = 5 / 4 + Pstar a := by ring
    obtain ⟨-, hR'b⟩ := hRd t ht0
    have hR'b2 : |β₀ * deriv (fun β => profR K K' ν β t) β₀| ≤
        10200 * (9 / 4 + Pstar a) * profR K K' ν β₀ t := by
      refine hR'b.trans ?_
      apply mul_le_mul_of_nonneg_right _ hR0
      linarith
    obtain ⟨fd, hfd, hfb⟩ := hS β₀ hb6 ν hν t ht0
    have hfd' : HasDerivAt (fun β => profF K K' ν β t) fd β₀ := hfd
    rw [hfd'.deriv]
    have hzeta : max 0 (innerC0 + Pstar y.2.2.2.1 * (t - 1)) ≤ 1 := by
      apply max_le (by norm_num)
      have := innerC0_bounds.2
      have h2 : Pstar y.2.2.2.1 * (t - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hP0.le (by linarith)
      linarith
    have hfb2 : |β₀ * fd| ≤ 10000 * (2 + cutZ (β₀ * exp (1 / 24))) * profF K K' ν β₀ t := by
      refine hfb.trans ?_
      apply mul_le_mul_of_nonneg_right _ hfp.le
      linarith
    -- assemble
    have hZ1 : 0 ≤ cutZ (β₀ * exp (1 / 24)) := by
      have := F.Z_ge
      unfold cutZ at this ⊢
      rw [Real.log_mul hβ0.ne' (exp_pos _).ne', Real.log_exp]; linarith
    have hμ' : |β₀ * deriv (famMu K K' ν) β₀| ≤ 5 * μ := hM1
    rw [abs_mul, abs_of_pos hg0]
    have hin : β₀ * |-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
          (profR K K' ν β₀ t - μ * profF K K' ν β₀ t / ν) +
        (deriv (fun β => profR K K' ν β t) β₀ -
          (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t + μ * fd) / ν)| ≤
        (11 / 5 + 10200 * (9 / 4 + Pstar a)) * (2 * C₂ * Q ^ 3 * exp (-(M * log Q))) +
          (22 / 5 + 10 + 20000 * (2 + cutZ (β₀ * exp (1 / 24)))) * (μ * Q) := by
      rw [← abs_of_pos hβ0, ← abs_mul, abs_of_pos hβ0]
      have e : β₀ * (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
            (profR K K' ν β₀ t - μ * profF K K' ν β₀ t / ν) +
          (deriv (fun β => profR K K' ν β t) β₀ -
            (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t + μ * fd) / ν)) =
          -((β₀ * deriv (famA K K' ν) β₀) * (1 / ν) * (t ^ 2 / 2)) *
              (profR K K' ν β₀ t - μ * profF K K' ν β₀ t * (1 / ν)) +
            (β₀ * deriv (fun β => profR K K' ν β t) β₀ -
              ((β₀ * deriv (famMu K K' ν) β₀) * profF K K' ν β₀ t + μ * (β₀ * fd)) * (1 / ν)) := by
        field_simp
      rw [e]
      have hk : 0 < 1 / ν := by positivity
      have ht2 : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith
      have hμF : μ * profF K K' ν β₀ t ≤ μ * Q := mul_le_mul_of_nonneg_left hf0 hμ0.le
      have hμF0 : 0 ≤ μ * profF K K' ν β₀ t := by positivity
      have hT1 : |-((β₀ * deriv (famA K K' ν) β₀) * (1 / ν) * (t ^ 2 / 2)) *
          (profR K K' ν β₀ t - μ * profF K K' ν β₀ t * (1 / ν))| ≤
          11 / 5 * (profR K K' ν β₀ t + 2 * (μ * Q)) := by
        rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg (by positivity : (0:ℝ) ≤ t ^ 2 / 2)]
        have h1 : |β₀ * deriv (famA K K' ν) β₀| * (1 / ν) * (t ^ 2 / 2) ≤ 11 / 5 * 2 * (1 / 2) :=
          mul_le_mul (mul_le_mul hA'b hν2 hk.le (by norm_num)) ht2 (by positivity) (by norm_num)
        have h2 : |profR K K' ν β₀ t - μ * profF K K' ν β₀ t * (1 / ν)| ≤
            profR K K' ν β₀ t + 2 * (μ * Q) := by
          have h3 : μ * profF K K' ν β₀ t * (1 / ν) ≤ 2 * (μ * Q) := by
            have := mul_le_mul hμF hν2 hk.le (by positivity)
            linarith
          have h4 : 0 ≤ μ * profF K K' ν β₀ t * (1 / ν) := by positivity
          rw [abs_le]; constructor <;> linarith
        calc _ ≤ 11 / 5 * 2 * (1 / 2) * (profR K K' ν β₀ t + 2 * (μ * Q)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          _ = 11 / 5 * (profR K K' ν β₀ t + 2 * (μ * Q)) := by ring
      have hT2 : |((β₀ * deriv (famMu K K' ν) β₀) * profF K K' ν β₀ t + μ * (β₀ * fd)) * (1 / ν)| ≤
          2 * (5 * (μ * Q) + 10000 * (2 + cutZ (β₀ * exp (1 / 24))) * (μ * Q)) := by
        rw [abs_mul, abs_of_pos hk]
        have h1 : |(β₀ * deriv (famMu K K' ν) β₀) * profF K K' ν β₀ t + μ * (β₀ * fd)| ≤
            5 * (μ * Q) + 10000 * (2 + cutZ (β₀ * exp (1 / 24))) * (μ * Q) := by
          calc _ ≤ |(β₀ * deriv (famMu K K' ν) β₀) * profF K K' ν β₀ t| + |μ * (β₀ * fd)| :=
                abs_add_le _ _
            _ = |β₀ * deriv (famMu K K' ν) β₀| * profF K K' ν β₀ t + μ * |β₀ * fd| := by
                rw [abs_mul (β₀ * deriv (famMu K K' ν) β₀), abs_mul μ, abs_of_pos hfp,
                  abs_of_pos hμ0]
            _ ≤ 5 * μ * Q + μ * (10000 * (2 + cutZ (β₀ * exp (1 / 24))) * Q) := by
                apply add_le_add (mul_le_mul hμ' hf0 hfp.le (by positivity))
                apply mul_le_mul_of_nonneg_left _ hμ0.le
                refine hfb2.trans ?_
                exact mul_le_mul_of_nonneg_left hf0 (by positivity)
            _ = 5 * (μ * Q) + 10000 * (2 + cutZ (β₀ * exp (1 / 24))) * (μ * Q) := by ring
        calc _ ≤ (5 * (μ * Q) + 10000 * (2 + cutZ (β₀ * exp (1 / 24))) * (μ * Q)) * 2 :=
              mul_le_mul h1 hν2 hk.le (by positivity)
          _ = _ := by ring
      have hR2 : profR K K' ν β₀ t ≤ 2 * C₂ * Q ^ 3 * exp (-(M * log Q)) := hR
      calc _ ≤ |-((β₀ * deriv (famA K K' ν) β₀) * (1 / ν) * (t ^ 2 / 2)) *
              (profR K K' ν β₀ t - μ * profF K K' ν β₀ t * (1 / ν))| +
            |β₀ * deriv (fun β => profR K K' ν β t) β₀ -
              ((β₀ * deriv (famMu K K' ν) β₀) * profF K K' ν β₀ t + μ * (β₀ * fd)) * (1 / ν)| :=
            abs_add_le _ _
        _ ≤ 11 / 5 * (profR K K' ν β₀ t + 2 * (μ * Q)) +
            (10200 * (9 / 4 + Pstar a) * profR K K' ν β₀ t +
              2 * (5 * (μ * Q) + 10000 * (2 + cutZ (β₀ * exp (1 / 24))) * (μ * Q))) := by
            apply add_le_add hT1
            exact (abs_sub _ _).trans (add_le_add hR'b2 hT2)
        _ ≤ _ := by
            have hP2 : 0 ≤ 10200 * (9 / 4 + Pstar a) := by positivity
            have := mul_le_mul_of_nonneg_left hR2 hP2
            have hμQ : 0 ≤ μ * Q := by positivity
            nlinarith
    rw [mul_left_comm]
    exact (mul_le_mul hg1 hin (by positivity) zero_le_one).trans (le_of_eq (one_mul _))
  -- the integral term
  set g := fun t => gw (a / ν) t * (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
          (profR K K' ν β₀ t - μ * profF K K' ν β₀ t / ν) +
        (deriv (fun β => profR K K' ν β t) β₀ -
          (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
            μ * deriv (fun β => profF K K' ν β t) β₀) / ν)) with hgdef
  set Bd := (11 / 5 + 10200 * (9 / 4 + Pstar a)) * (2 * C₂ * Q ^ 3 * exp (-(M * log Q))) +
        (22 / 5 + 10 + 20000 * (2 + cutZ (β₀ * exp (1 / 24)))) * (μ * Q) with hBd
  have hBd0 : 0 ≤ Bd := by
    have h := hpt 0 ⟨le_rfl, hx0⟩
    exact le_trans (mul_nonneg hβ0.le (abs_nonneg _)) h
  have hI : β₀ * |∫ t in (0 : ℝ)..x, g t| ≤ Bd := by
    have h1 : ∀ t ∈ uIoc 0 x, ‖g t‖ ≤ Bd / β₀ := by
      intro t ht
      rw [uIoc_of_le hx0] at ht
      rw [Real.norm_eq_abs, le_div_iff₀ hβ0, mul_comm]
      exact hpt t (Ioc_subset_Icc_self ht)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx0] at h2
    have h3 : β₀ * |∫ t in (0 : ℝ)..x, g t| ≤ β₀ * (Bd / β₀ * x) :=
      mul_le_mul_of_nonneg_left h2 hβ0.le
    have h4 : β₀ * (Bd / β₀ * x) = Bd * x := by field_simp
    have h5 : Bd * x ≤ Bd * 1 := mul_le_mul_of_nonneg_left hx1 hBd0
    linarith
  -- the boundary term
  have hfl := (hflux x ⟨hx0, hxx⟩).2.2
  rw [hμe, hae] at hfl
  have hA'b : |β₀ * deriv (famA K K' ν) β₀| ≤ 11 / 5 := by
    rw [abs_le]; constructor <;> linarith
  have hk : 0 < 1 / ν := by positivity
  have hmexp : exp (-(a * x ^ 2) / (2 * ν)) * exp (a / ν * x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; rw [show -(a * x ^ 2) / (2 * ν) + a / ν * x ^ 2 / 2 = 0 by
      field_simp; ring]; exact Real.exp_zero
  have hm0 : 0 < exp (-(a * x ^ 2) / (2 * ν)) := exp_pos _
  -- the scale relations
  have hlogβ : log β₀ ≤ a := by
    have h1 := (abs_le.mp F.haβ).1
    have h2 := log_le_half (lt_of_lt_of_le (by norm_num) F.hlog)
    have h3 := F.hlog
    rw [hae] at h1
    linarith
  have hZ1 : cutZ (β₀ * exp (1 / 24)) ≤ 6 * a + 1 := by
    unfold cutZ
    rw [Real.log_mul hβ0.ne' (exp_pos _).ne', Real.log_exp]
    linarith
  obtain ⟨hPs1, hPs2⟩ := Pstar_scale ha1
  have hea : exp (a / 2) ≤ 120 * Q := by
    have e : Q * exp (-(a / 2)) * exp (a / 2) = Q := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rw [hae] at h1e
    have := mul_le_mul_of_nonneg_right h1e (exp_pos (a / 2)).le
    rw [e] at this; linarith
  have hsa : √a ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hPb : Pstar a ≤ 480 * a * Q := by
    calc Pstar a ≤ 4 * √a * exp (a / 2) := hPs2
      _ ≤ 4 * a * (120 * Q) := mul_le_mul (by linarith) hea (exp_pos _).le (by positivity)
      _ = 480 * a * Q := by ring
  have hexpM : exp (-(M * log Q)) * Q ^ 10 ≤ 1 := by
    have e : exp (10 * log Q) = Q ^ 10 := by
      rw [show (10 : ℝ) * log Q = ((10 : ℕ) : ℝ) * log Q by norm_num, Real.exp_nat_mul,
        Real.exp_log hQ0]
    rw [← e, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith
  have hμlow : 1 ≤ 10 ^ 5 * μ * Q ^ 2 := by
    have h1 : Q ^ (-(2 : ℝ)) ≤ Q ^ (-(1 / ν)) := by
      apply Real.rpow_le_rpow_of_exponent_le hQ1
      have : 1 / ν ≤ 2 := hν2
      linarith
    have h2 : Q ^ (-(2 : ℝ)) = (Q ^ 2)⁻¹ := by rw [Real.rpow_neg hQ0.le, Real.rpow_two]
    rw [hμe] at h1c
    rw [h2] at h1
    have h3 : (Q ^ 2)⁻¹ / 10 ^ 5 ≤ μ := le_trans (div_le_div_of_nonneg_right h1 (by norm_num)) h1c
    rw [div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)] at h3
    linarith
  -- the cold reaction term
  have hRterm : (11 / 5 + 10200 * (9 / 4 + Pstar a)) * (2 * C₂ * Q ^ 3 * exp (-(M * log Q))) ≤
      2 * 10 ^ 12 * C₂ * a * μ * Q := by
    have h1 : 11 / 5 + 10200 * (9 / 4 + Pstar a) ≤ 10 ^ 7 * a * Q := by nlinarith
    have hQ6 : 1 ≤ Q ^ 6 := one_le_pow₀ hQ1
    have hE0 : 0 ≤ exp (-(M * log Q)) := (exp_pos _).le
    have h2 : Q ^ 3 * exp (-(M * log Q)) * (Q ^ 6 * Q) ≤ 1 := by
      have e : Q ^ 3 * exp (-(M * log Q)) * (Q ^ 6 * Q) = exp (-(M * log Q)) * Q ^ 10 := by ring
      rw [e]; exact hexpM
    have h3 : 10 ^ 7 * a * Q * (2 * C₂ * Q ^ 3 * exp (-(M * log Q))) ≤
        2 * 10 ^ 7 * C₂ * a * (1 / Q ^ 6) := by
      rw [show 10 ^ 7 * a * Q * (2 * C₂ * Q ^ 3 * exp (-(M * log Q))) =
          2 * 10 ^ 7 * C₂ * a * (Q ^ 3 * exp (-(M * log Q)) * Q) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h4 : 1 / Q ^ 6 ≤ 10 ^ 5 * μ * Q := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : Q ^ 2 ≤ Q * Q ^ 6 := by
        have : Q ^ 2 ≤ Q ^ 7 := pow_le_pow_right₀ hQ1 (by norm_num)
        calc Q ^ 2 ≤ Q ^ 7 := this
          _ = Q * Q ^ 6 := by ring
      have h6 : 10 ^ 5 * μ * Q ^ 2 ≤ 10 ^ 5 * μ * (Q * Q ^ 6) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      nlinarith
    calc _ ≤ 10 ^ 7 * a * Q * (2 * C₂ * Q ^ 3 * exp (-(M * log Q))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 2 * 10 ^ 7 * C₂ * a * (1 / Q ^ 6) := h3
      _ ≤ 2 * 10 ^ 7 * C₂ * a * (10 ^ 5 * μ * Q) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * 10 ^ 12 * C₂ * a * μ * Q := by ring
  have hμterm : (22 / 5 + 10 + 20000 * (2 + cutZ (β₀ * exp (1 / 24)))) * (μ * Q) ≤
      200000 * a * (μ * Q) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hμQ : 0 ≤ μ * Q := by positivity
  have haμQ : μ * Q ≤ a * (μ * Q) := le_mul_of_one_le_left hμQ ha1
  have hfin : 11 / 5 * (2 * μ * Q) + Bd ≤ (10 ^ 6 + 3 * 10 ^ 12 * C₂) * a * μ * Q := by
    rw [hBd]
    nlinarith
  -- the unweighted parameter derivative
  have key2 : exp (-(a * x ^ 2) / (2 * ν)) * (β₀ * (deriv (famA K K' ν) β₀ / ν * x ^ 2 / 2 *
        asmF' K K' β₀ ν y x + exp (a / ν * x ^ 2 / 2) * ∫ t in (0 : ℝ)..x, g t)) =
      (β₀ * deriv (famA K K' ν) β₀) * (1 / ν) * (x / 2) *
          (exp (-(a * x ^ 2) / (2 * ν)) * (x * asmF' K K' β₀ ν y x)) +
        (β₀ * ∫ t in (0 : ℝ)..x, g t) *
          (exp (-(a * x ^ 2) / (2 * ν)) * exp (a / ν * x ^ 2 / 2)) := by
    field_simp
  have hc1 : |(β₀ * deriv (famA K K' ν) β₀) * (1 / ν) * (x / 2) *
      (exp (-(a * x ^ 2) / (2 * ν)) * (x * asmF' K K' β₀ ν y x))| ≤ 11 / 5 * (2 * μ * Q) := by
    rw [abs_mul ((β₀ * deriv (famA K K' ν) β₀) * (1 / ν) * (x / 2)),
      abs_mul ((β₀ * deriv (famA K K' ν) β₀) * (1 / ν)), abs_mul (β₀ * deriv (famA K K' ν) β₀),
      abs_of_pos hk, abs_of_nonneg (by positivity : (0:ℝ) ≤ x / 2),
      abs_mul (exp (-(a * x ^ 2) / (2 * ν))), abs_of_pos hm0]
    have hx2 : x / 2 ≤ 1 / 2 := by linarith
    have h1 : |β₀ * deriv (famA K K' ν) β₀| * (1 / ν) * (x / 2) ≤ 11 / 5 * 2 * (1 / 2) :=
      mul_le_mul (mul_le_mul hA'b hν2 hk.le (by norm_num)) hx2 (by positivity) (by norm_num)
    calc _ ≤ 11 / 5 * 2 * (1 / 2) * (2 * μ * Q) := mul_le_mul h1 hfl (by positivity) (by norm_num)
      _ = 11 / 5 * (2 * μ * Q) := by ring
  have hc2 : |β₀ * ∫ t in (0 : ℝ)..x, g t| ≤ Bd := by rw [abs_mul, abs_of_pos hβ0]; exact hI
  have hii : exp (-(a * x ^ 2) / (2 * ν)) * |β₀ * (deriv (famA K K' ν) β₀ / ν * x ^ 2 / 2 *
        asmF' K K' β₀ ν y x + exp (a / ν * x ^ 2 / 2) * ∫ t in (0 : ℝ)..x, g t)| ≤
      (10 ^ 6 + 3 * 10 ^ 12 * C₂) * a * μ * Q := by
    rw [← abs_of_pos hm0, ← abs_mul, key2, hmexp, mul_one]
    exact ((abs_add_le _ _).trans (add_le_add hc1 hc2)).trans hfin
  -- the weighted parameter derivative
  have hiii : exp (-(a * x ^ 2) / (2 * ν)) * |x * (β₀ * (deriv (famA K K' ν) β₀ / ν * x ^ 2 / 2 *
        asmF' K K' β₀ ν y x + exp (a / ν * x ^ 2 / 2) * ∫ t in (0 : ℝ)..x, g t))| ≤
      (10 ^ 6 + 3 * 10 ^ 12 * C₂) * a * μ * Q := by
    rw [abs_mul x, abs_of_nonneg hx0, mul_left_comm]
    calc x * (exp (-(a * x ^ 2) / (2 * ν)) * |β₀ * (deriv (famA K K' ν) β₀ / ν * x ^ 2 / 2 *
          asmF' K K' β₀ ν y x + exp (a / ν * x ^ 2 / 2) * ∫ t in (0 : ℝ)..x, g t)|) ≤
          1 * ((10 ^ 6 + 3 * 10 ^ 12 * C₂) * a * μ * Q) :=
          mul_le_mul hx1 hii (by positivity) zero_le_one
      _ = _ := one_mul _
  -- the gradient itself, from its flux
  have hi : exp (-(a * x ^ 2) / (2 * ν)) * |asmF' K K' β₀ ν y x| ≤
      (10 ^ 6 + 3 * 10 ^ 12 * C₂) * a * μ * Q := by
    have hmg : exp (-(a * x ^ 2) / (2 * ν)) = gw (a / ν) x := by
      unfold gw; congr 1; field_simp
    have hrep := hrf x hx0
    have hRc : 2 * C₂ * Q ^ 3 * exp (-(M * log Q)) ≤ 2 * 10 ^ 12 * C₂ * a * μ * Q := by
      have h1 : 1 ≤ 11 / 5 + 10200 * (9 / 4 + Pstar a) := by
        have := hP0.le; nlinarith
      have h2 : 0 ≤ 2 * C₂ * Q ^ 3 * exp (-(M * log Q)) := by positivity
      nlinarith
    have hbnd : ∀ t ∈ uIoc 0 x, ‖gw (a / ν) t *
        (profR K K' ν β₀ t - μ * profF K K' ν β₀ t / ν)‖ ≤
        2 * C₂ * Q ^ 3 * exp (-(M * log Q)) + 2 * (μ * Q) := by
      intro t ht
      rw [uIoc_of_le hx0] at ht
      have htx : t ∈ Icc 0 xc := ⟨ht.1.le, ht.2.trans hxx⟩
      have hg0 := gw_pos (a / ν) t
      have hg1 : gw (a / ν) t ≤ 1 := by
        unfold gw; rw [Real.exp_le_one_iff]
        have : 0 ≤ a / ν * t ^ 2 := by positivity
        linarith
      obtain ⟨hfpos, hfle⟩ := h1i t htx
      have hf0 : profF K K' ν β₀ t ≤ Q := by
        show asmF K K' β₀ ν y t ≤ Q
        rw [h1g] at hfle; linarith
      have hfp : 0 < profF K K' ν β₀ t := hfpos
      have hE := hH4 t htx
      have hR0 : 0 ≤ profR K K' ν β₀ t := (hRb t ht.1.le).1
      have hR : profR K K' ν β₀ t ≤ 2 * C₂ * Q ^ 3 * exp (-(M * log Q)) := by
        show 1 / ν * exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t ≤ _
        have hf0' : asmF K K' β₀ ν y t ≤ Q := hf0
        calc 1 / ν * exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t
            ≤ 2 * (C₂ * Q ^ 2 * exp (-(M * log Q))) * Q :=
              mul_le_mul (mul_le_mul hν2 hE (exp_pos _).le (by norm_num)) hf0' hfpos.le
                (by positivity)
          _ = 2 * C₂ * Q ^ 3 * exp (-(M * log Q)) := by ring
      have hμF : μ * profF K K' ν β₀ t / ν ≤ 2 * (μ * Q) := by
        rw [div_eq_mul_one_div]
        have := mul_le_mul_of_nonneg_left hf0 hμ0.le
        calc μ * profF K K' ν β₀ t * (1 / ν) ≤ μ * Q * 2 :=
              mul_le_mul this hν2 (by positivity) (by positivity)
          _ = 2 * (μ * Q) := by ring
      have hμF0 : 0 ≤ μ * profF K K' ν β₀ t / ν := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
      have h2 : |profR K K' ν β₀ t - μ * profF K K' ν β₀ t / ν| ≤
          2 * C₂ * Q ^ 3 * exp (-(M * log Q)) + 2 * (μ * Q) := by
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ 1 * (2 * C₂ * Q ^ 3 * exp (-(M * log Q)) + 2 * (μ * Q)) :=
            mul_le_mul hg1 h2 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hI0 := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx0, ← hrep] at hI0
    rw [hmg, ← abs_of_pos (gw_pos (a / ν) x), ← abs_mul]
    have hpos : 0 ≤ 2 * C₂ * Q ^ 3 * exp (-(M * log Q)) + 2 * (μ * Q) := by positivity
    calc |gw (a / ν) x * asmF' K K' β₀ ν y x|
        ≤ (2 * C₂ * Q ^ 3 * exp (-(M * log Q)) + 2 * (μ * Q)) * x := hI0
      _ ≤ (2 * C₂ * Q ^ 3 * exp (-(M * log Q)) + 2 * (μ * Q)) * 1 :=
          mul_le_mul_of_nonneg_left hx1 hpos
      _ ≤ _ := by nlinarith
  exact ⟨hi, hii, hiii⟩

end ThermoBlowup
