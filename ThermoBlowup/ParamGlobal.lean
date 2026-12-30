/-
# Theorem `assemblev3:theorem`, `assemblev3:parameter-functions` at every point

Steps 4–6 give the parameter bounds at fixed `ξ` in the open cold, middle and hot regions of the
cut `Ẑ = 6 log(β₀e^κ)`, for every `κ ∈ [1/48, 1/24]` (`cold_paramK`, `mid_paramK`,
`hot_paramK`). At the two interfaces of the cut `κ = 1/24` use the cut `κ = 1/48`: its
interfaces are moved by `(Ẑ₁ - Ẑ₂)/P_b = 1/(8P_b)`, so the cold interface `ℓ̂₁` of the first cut
lies in the cold region of the second and the hot interface `R̂₁` in its hot region. Hence at
every `ξ ≥ 0`, with `ζ = c₀ + P_b(ξ - 1)` and `r = Le^wf`,
`|βẇ| ≤ 200(1 + |ζ|₋)`, `|βḟ| ≤ 10000(1 + |ζ|)f`, `|βṙ| ≤ 10200(1 + |ζ|)r`.
-/
import ThermoBlowup.ParamHot
import ThermoBlowup.AssemblyFacts

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **`assemblev3:parameter-functions`** for the constructed family: for every sufficiently
large `β₀`, uniformly in `ν ∈ [1/2, 1]`, at every `ξ ≥ 0`, the temperature `w`, the fuel `f`
and the reaction `r = Le^wf` (`L = 1/ν`) of the profile at the matching zero are
differentiable in `β` at `β₀` at fixed `ξ`, with `|βẇ| ≤ 200(1 + |ζ|₋)`,
`|βḟ| ≤ 10000(1 + |ζ|)f` and `|βṙ| ≤ 10200(1 + |ζ|)r`, `ζ = c₀ + P_b(ξ - 1)`. -/
theorem param_functions (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ, 0 ≤ ξ →
      ∃ wd fd rd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        HasDerivAt (fun β => 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) *
          asmF K K' β ν (mZero K K' β ν) ξ) rd β₀ ∧
        |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)))) ∧
        |β₀ * fd| ≤ 10000 * (1 + |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)|) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ ∧
        |β₀ * rd| ≤ 10200 * (1 + |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)|) *
          (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) := by
  obtain ⟨βC, hC⟩ := cold_paramK hF
  obtain ⟨βM, hM⟩ := mid_paramK hF
  obtain ⟨βH, hH⟩ := hot_paramK hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βC βM) (max βH (max βZ βA)), fun β₀ hβ₀ ν hν ξ hξ0 => ?_⟩
  have hm1 := le_max_left (max βC βM) (max βH (max βZ βA))
  have hm2 := le_max_right (max βC βM) (max βH (max βZ βA))
  have hβC : βC ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm1) hβ₀
  have hβM : βM ≤ β₀ := le_trans (le_trans (le_max_right _ _) hm1) hβ₀
  have hβH : βH ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm2) hβ₀
  have hβZ : βZ ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβ₀
  have hβA : βA ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2) hβ₀
  obtain ⟨hy, hy0⟩ := hZ β₀ hβZ ν hν
  have Fa := hA β₀ hβA ν hν _ hy hy0
  have hP0 : 0 < Pstar (mZero K K' β₀ ν).2.2.2.1 := Pstar_pos (by linarith [Fa.ha])
  have hb0 : 0 < β₀ := Fa.hβ
  have hκ1 : (1 / 24 : ℝ) ∈ Icc (1 / 48 : ℝ) (1 / 24) := ⟨by norm_num, le_rfl⟩
  have hκ2 : (1 / 48 : ℝ) ∈ Icc (1 / 48 : ℝ) (1 / 24) := ⟨le_rfl, by norm_num⟩
  -- the interfaces of the two cuts
  set P := Pstar (mZero K K' β₀ ν).2.2.2.1 with hPdef
  have eℓ : ∀ κc : ℝ, aEll (β₀ * exp κc) (fcYK K K' β₀ κc ν) =
      1 - (cutZ (β₀ * exp κc) + innerC0) / P := fun κc => rfl
  have eR : ∀ κc : ℝ, aR (β₀ * exp κc) (fcYK K K' β₀ κc ν) =
      1 + (cutZ (β₀ * exp κc) - innerC0) / P := fun κc => rfl
  have eZ : cutZ (β₀ * exp (1 / 24)) = cutZ (β₀ * exp (1 / 48)) + 1 / 8 := by
    unfold cutZ
    rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_mul hb0.ne' (exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    ring
  have hℓ12 : aEll (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν) <
      aEll (β₀ * exp (1 / 48)) (fcYK K K' β₀ (1 / 48) ν) := by
    rw [eℓ, eℓ, eZ]
    have : (cutZ (β₀ * exp (1 / 48)) + innerC0) / P < (cutZ (β₀ * exp (1 / 48)) + 1 / 8 + innerC0) / P :=
      div_lt_div_of_pos_right (by linarith) hP0
    linarith
  have hR12 : aR (β₀ * exp (1 / 48)) (fcYK K K' β₀ (1 / 48) ν) <
      aR (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν) := by
    rw [eR, eR, eZ]
    have : (cutZ (β₀ * exp (1 / 48)) - innerC0) / P < (cutZ (β₀ * exp (1 / 48)) + 1 / 8 - innerC0) / P :=
      div_lt_div_of_pos_right (by linarith) hP0
    linarith
  -- the pointwise bounds at `ξ`
  have key : ∃ wd fd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
      HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
      |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + P * (ξ - 1)))) ∧
      |β₀ * fd| ≤ 10000 * (1 + |innerC0 + P * (ξ - 1)|) *
        asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
    have hf : 0 ≤ asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := (Fa.fpos ξ hξ0).le
    have hup : ∀ (c : ℝ) (fd : ℝ), c ≤ 10000 →
        |β₀ * fd| ≤ c * (1 + |innerC0 + P * (ξ - 1)|) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ →
        |β₀ * fd| ≤ 10000 * (1 + |innerC0 + P * (ξ - 1)|) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
      intro c fd hc h
      have hpos : 0 < 1 + |innerC0 + P * (ξ - 1)| := by positivity
      have h3 : c * (1 + |innerC0 + P * (ξ - 1)|) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ ≤
          10000 * (1 + |innerC0 + P * (ξ - 1)|) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hpos.le) hf
      linarith
    rcases lt_trichotomy ξ (aEll (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν)) with h1 | h1 | h1
    · obtain ⟨wd, fd, d1, d2, b1, b2, -⟩ := hC β₀ hβC (1 / 24) hκ1 ν hν ξ hξ0 h1
      exact ⟨wd, fd, d1, d2, b1, hup 2000 fd (by norm_num) b2⟩
    · obtain ⟨wd, fd, d1, d2, b1, b2, -⟩ := hC β₀ hβC (1 / 48) hκ2 ν hν ξ hξ0 (by rw [h1]; exact hℓ12)
      exact ⟨wd, fd, d1, d2, b1, hup 2000 fd (by norm_num) b2⟩
    · rcases lt_trichotomy ξ (aR (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν)) with h2 | h2 | h2
      · obtain ⟨wd, fd, d1, d2, b1, b2⟩ := hM β₀ hβM (1 / 24) hκ1 ν hν ξ h1 h2
        exact ⟨wd, fd, d1, d2, b1, hup 400 fd (by norm_num) b2⟩
      · obtain ⟨wd, fd, d1, d2, b1, b2⟩ := hH β₀ hβH (1 / 48) hκ2 ν hν ξ (by rw [h2]; exact hR12)
        exact ⟨wd, fd, d1, d2, b1, b2⟩
      · obtain ⟨wd, fd, d1, d2, b1, b2⟩ := hH β₀ hβH (1 / 24) hκ1 ν hν ξ h2
        exact ⟨wd, fd, d1, d2, b1, b2⟩
  obtain ⟨wd, fd, d1, d2, b1, b2⟩ := key
  -- the reaction `r = Le^wf`
  set w₀ := asmW K K' β₀ ν (mZero K K' β₀ ν) ξ with hw₀
  set f₀ := asmF K K' β₀ ν (mZero K K' β₀ ν) ξ with hf₀
  have hf0 : 0 ≤ f₀ := (Fa.fpos ξ hξ0).le
  have hν0 : 0 < ν := by linarith [hν.1]
  have dr : HasDerivAt (fun β => 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) *
      asmF K K' β ν (mZero K K' β ν) ξ) (1 / ν * (exp w₀ * wd) * f₀ + 1 / ν * exp w₀ * fd) β₀ :=
    (d1.exp.const_mul (1 / ν)).mul d2
  refine ⟨wd, fd, _, d1, d2, dr, b1, b2, ?_⟩
  set ζ := innerC0 + P * (ξ - 1) with hζ
  have hr0 : 0 ≤ 1 / ν * exp w₀ := by positivity
  have e : β₀ * (1 / ν * (exp w₀ * wd) * f₀ + 1 / ν * exp w₀ * fd) =
      1 / ν * exp w₀ * ((β₀ * wd) * f₀ + β₀ * fd) := by ring
  rw [e, abs_mul, abs_of_nonneg hr0]
  have h1 : |(β₀ * wd) * f₀ + β₀ * fd| ≤ 10200 * (1 + |ζ|) * f₀ := by
    have h2 := abs_add_le ((β₀ * wd) * f₀) (β₀ * fd)
    have h3 : |(β₀ * wd) * f₀| ≤ 200 * (1 + |ζ|) * f₀ := by
      rw [abs_mul, abs_of_nonneg hf0]
      have h4 : max 0 (-ζ) ≤ |ζ| := max_le (abs_nonneg _) (neg_le_abs ζ)
      have h5 : |β₀ * wd| ≤ 200 * (1 + |ζ|) := b1.trans (by linarith)
      exact mul_le_mul_of_nonneg_right h5 hf0
    linarith
  calc 1 / ν * exp w₀ * |(β₀ * wd) * f₀ + β₀ * fd| ≤ 1 / ν * exp w₀ * (10200 * (1 + |ζ|) * f₀) :=
        mul_le_mul_of_nonneg_left h1 hr0
    _ = 10200 * (1 + |ζ|) * (1 / ν * exp w₀ * f₀) := by ring

set_option maxHeartbeats 8000000 in
/-- **`assemblev3:parameter-functions` in the paper's coordinate** `η = c₀ + P(ξ - 1)`,
`P = (2e^{max w}/ν)^{1/2}`: since `|P/P_b - 1| ≤ 10²⁸ε ≤ 1/2` (Step 2), `1 + |ζ| ≤ 5(1 + |η|)` and
`1 + |ζ|₋ ≤ 5(1 + |η|₋)`, so `|βẇ| ≤ 1000(1 + |η|₋)` and `|βṙ| ≤ 51000(1 + |η|)r`. -/
theorem param_functions_eta (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξm ≥ (0 : ℝ),
      (∀ ξ ≥ (0 : ℝ), asmW K K' β₀ ν (mZero K K' β₀ ν) ξ ≤ asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) →
      ∀ ξ : ℝ, 0 ≤ ξ →
      ∃ wd rd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) *
          asmF K K' β ν (mZero K K' β ν) ξ) rd β₀ ∧
        |β₀ * wd| ≤ 1000 * (1 + max 0 (-(innerC0 +
          √(2 * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) / ν) * (ξ - 1)))) ∧
        |β₀ * rd| ≤ 51000 * (1 + |innerC0 +
          √(2 * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) / ν) * (ξ - 1)|) *
          (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) := by
  obtain ⟨βP, hPf⟩ := param_functions hF
  obtain ⟨βS, hS⟩ := assembled_scales hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βP βS) (max βZ βA), fun β₀ hβ₀ ν hν ξm hξm hmax ξ hξ0 => ?_⟩
  have hm1 := le_max_left (max βP βS) (max βZ βA)
  have hm2 := le_max_right (max βP βS) (max βZ βA)
  have hβP : βP ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm1) hβ₀
  have hβS : βS ≤ β₀ := le_trans (le_trans (le_max_right _ _) hm1) hβ₀
  have hβZ : βZ ≤ β₀ := le_trans (le_trans (le_max_left _ _) hm2) hβ₀
  have hβA : βA ≤ β₀ := le_trans (le_trans (le_max_right _ _) hm2) hβ₀
  obtain ⟨hy, hy0⟩ := hZ β₀ hβZ ν hν
  have Fa := hA β₀ hβA ν hν _ hy hy0
  obtain ⟨wd, fd, rd, d1, -, d3, b1, -, b3⟩ := hPf β₀ hβP ν hν ξ hξ0
  obtain ⟨-, -, ξ₁, hξ₁, hmax₁, hw₁⟩ := hS β₀ hβS ν hν _ hy hy0
  -- the maximum is the same at both maximizers
  have heq : asmW K K' β₀ ν (mZero K K' β₀ ν) ξm = asmW K K' β₀ ν (mZero K K' β₀ ν) ξ₁ :=
    le_antisymm (hmax₁ ξm hξm) (hmax ξ₁ hξ₁)
  set Pb := Pstar (mZero K K' β₀ ν).2.2.2.1 with hPb
  have hPb0 : 0 < Pb := Fa.Pb_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  -- `|P/P_b - 1| ≤ 1/2`
  have hδ : 10 ^ 28 * (mAc K K' β₀ ν * cutZ β₀ ^ 2 / Pstar (mAc K K' β₀ ν)) ≤ 1 / 2 := by
    have h1 := Fa.hsmall
    have h2 : asmEps K K' β₀ ν = mAc K K' β₀ ν * cutZ β₀ ^ 2 / Pstar (mAc K K' β₀ ν) := rfl
    rw [h2] at h1
    have hZ1 : 1 ≤ cutZ β₀ := by
      have := Fa.hlog; unfold cutZ; linarith
    have hZ2 : 2 ≤ cutZ β₀ := by
      have := Fa.hlog; unfold cutZ; linarith
    have hZ5 : 2 ≤ cutZ β₀ ^ 5 := by
      calc (2 : ℝ) ≤ cutZ β₀ := hZ2
        _ = cutZ β₀ ^ 1 := (pow_one _).symm
        _ ≤ cutZ β₀ ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    have h3 : 0 ≤ mAc K K' β₀ ν * cutZ β₀ ^ 2 / Pstar (mAc K K' β₀ ν) := by
      rw [← h2]; exact Fa.hε0.le
    have h4 : 10 ^ 25 * (mAc K K' β₀ ν * cutZ β₀ ^ 2 / Pstar (mAc K K' β₀ ν)) * 2 ≤
        10 ^ 25 * (mAc K K' β₀ ν * cutZ β₀ ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ β₀ ^ 5 :=
      mul_le_mul_of_nonneg_left hZ5 (by positivity)
    linarith
  have hr := scale_ratio hν0 hPb0 (hδ.trans (by norm_num)) hw₁
  rw [← heq] at hr
  set P := √(2 * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) / ν) with hPdef
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hPr := abs_le.mp (hr.trans hδ)
  have hPlo : Pb ≤ 2 * P := by
    have : 1 / 2 ≤ P / Pb := by linarith [hPr.1]
    rw [le_div_iff₀ hPb0] at this; linarith
  -- comparison of the coordinates
  have hc := innerC0_bounds
  have hc0 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  set t := ξ - 1 with ht
  have hPbt : |Pb * t| ≤ 2 * |P * t| := by
    rw [abs_mul, abs_mul, abs_of_pos hPb0, abs_of_nonneg hP0]
    have := mul_le_mul_of_nonneg_right hPlo (abs_nonneg t)
    linarith
  have hζη : 1 + |innerC0 + Pb * t| ≤ 5 * (1 + |innerC0 + P * t|) := by
    have h1 := abs_add_le innerC0 (Pb * t)
    have h2 : |P * t| ≤ |innerC0 + P * t| + |innerC0| := by
      have := abs_sub (innerC0 + P * t) innerC0
      rw [add_sub_cancel_left] at this; linarith
    linarith [abs_nonneg (innerC0 + P * t)]
  have hζη' : 1 + max 0 (-(innerC0 + Pb * t)) ≤ 5 * (1 + max 0 (-(innerC0 + P * t))) := by
    have hm0 := le_max_left 0 (-(innerC0 + P * t))
    have hm1 := le_max_right 0 (-(innerC0 + P * t))
    have h1 : max 0 (-(innerC0 + Pb * t)) ≤ 13 / 4 + 2 * max 0 (-(innerC0 + P * t)) := by
      apply max_le (by linarith)
      rcases le_or_gt 0 t with h | h
      · have : 0 ≤ Pb * t := mul_nonneg hPb0.le h
        linarith
      · have h2 : Pb * (-t) ≤ 2 * P * (-t) := mul_le_mul_of_nonneg_right hPlo (by linarith)
        linarith
    linarith
  refine ⟨wd, rd, d1, d3, ?_, ?_⟩
  · calc |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pb * t))) := b1
      _ ≤ 200 * (5 * (1 + max 0 (-(innerC0 + P * t)))) := by linarith
      _ = 1000 * (1 + max 0 (-(innerC0 + P * t))) := by ring
  · have hr0 : 0 ≤ 1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
        asmF K K' β₀ ν (mZero K K' β₀ ν) ξ :=
      mul_nonneg (by positivity) (Fa.fpos ξ hξ0).le
    calc |β₀ * rd| ≤ 10200 * (1 + |innerC0 + Pb * t|) *
          (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) := b3
      _ ≤ 10200 * (5 * (1 + |innerC0 + P * t|)) *
          (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) :=
        mul_le_mul_of_nonneg_right (by linarith) hr0
      _ = 51000 * (1 + |innerC0 + P * t|) *
          (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) := by ring

end ThermoBlowup
