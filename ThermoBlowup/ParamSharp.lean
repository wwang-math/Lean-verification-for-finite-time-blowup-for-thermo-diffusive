/-
# The sharp fuel parameter bound of the constructed family

On the cold region the logarithmic derivative of the cold fuel in the parameter is bounded by the
cut, not by the inner coordinate: `|βḟ| ≤ (1600Ẑ + 10)f` (the last conjunct of `cold_paramK`,
`Ẑ = 6 log(β₀e^κ)`). This is the paper's cold bound `|ḟ/f| ≤ Ca` (`Z ≍ a`). Together with the
middle bound `|βḟ| ≤ 400(1 + |ζ|)f` (`|ζ| ≤ Ẑ` there) and the hot bound `|βḟ| ≤ 10000(1 + |ζ|)f`
(`ζ ≥ 0` there), at every `ξ ≥ 0`:
`|βḟ| ≤ 10000(1 + Ẑ₁ + max(0, ζ))f`, `Ẑ₁ = 6 log(β₀e^{1/24})`, `ζ = c₀ + P_b(ξ - 1)`.
The interfaces of the cut `κ = 1/24` are covered by the cut `κ = 1/48` as in `param_functions`.
-/
import ThermoBlowup.ParamGlobal

open Real Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **The sharp fuel parameter bound** at every `ξ ≥ 0`:
`|βḟ| ≤ 10000(1 + Ẑ₁ + max(0, ζ))f`, `Ẑ₁ = 6 log(β₀e^{1/24})`, `ζ = c₀ + P_b(ξ - 1)`. -/
theorem param_fuel_sharp (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ, 0 ≤ ξ →
      ∃ fd : ℝ, HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        |β₀ * fd| ≤ 10000 * (1 + cutZ (β₀ * exp (1 / 24)) +
            max 0 (innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1))) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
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
  set P := Pstar (mZero K K' β₀ ν).2.2.2.1 with hPdef
  have hZ0 := Fa.Z_ge
  have hc := innerC0_bounds
  set Z₁ := cutZ (β₀ * exp (1 / 24)) with hZ₁
  set Z₂ := cutZ (β₀ * exp (1 / 48)) with hZ₂
  have eZ1 : Z₁ = cutZ β₀ + 1 / 4 := by
    rw [hZ₁]; unfold cutZ
    rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp]
    ring
  have eZ2 : Z₂ = cutZ β₀ + 1 / 8 := by
    rw [hZ₂]; unfold cutZ
    rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp]
    ring
  have hZ12 : Z₂ ≤ Z₁ := by rw [eZ1, eZ2]; linarith
  have hZ2pos : 0 ≤ Z₂ := by rw [eZ2]; linarith
  have eℓ1 : aEll (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν) = 1 - (Z₁ + innerC0) / P := rfl
  have eℓ2 : aEll (β₀ * exp (1 / 48)) (fcYK K K' β₀ (1 / 48) ν) = 1 - (Z₂ + innerC0) / P := rfl
  have eR1 : aR (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν) = 1 + (Z₁ - innerC0) / P := rfl
  have eR2 : aR (β₀ * exp (1 / 48)) (fcYK K K' β₀ (1 / 48) ν) = 1 + (Z₂ - innerC0) / P := rfl
  have hℓ12 : aEll (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν) <
      aEll (β₀ * exp (1 / 48)) (fcYK K K' β₀ (1 / 48) ν) := by
    rw [eℓ1, eℓ2]
    have : (Z₂ + innerC0) / P < (Z₁ + innerC0) / P :=
      div_lt_div_of_pos_right (by rw [eZ1, eZ2]; linarith) hP0
    linarith
  have hR12 : aR (β₀ * exp (1 / 48)) (fcYK K K' β₀ (1 / 48) ν) <
      aR (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν) := by
    rw [eR1, eR2]
    have : (Z₂ - innerC0) / P < (Z₁ - innerC0) / P :=
      div_lt_div_of_pos_right (by rw [eZ1, eZ2]; linarith) hP0
    linarith
  have hf : 0 ≤ asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := (Fa.fpos ξ hξ0).le
  set ζ := innerC0 + P * (ξ - 1) with hζ
  have hmax0 : 0 ≤ max 0 ζ := le_max_left _ _
  have hup : ∀ fd c : ℝ, c ≤ 10000 * (1 + Z₁ + max 0 ζ) →
      |β₀ * fd| ≤ c * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ →
      |β₀ * fd| ≤ 10000 * (1 + Z₁ + max 0 ζ) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
    intro fd c hc' h
    exact h.trans (mul_le_mul_of_nonneg_right hc' hf)
  rcases lt_trichotomy ξ (aEll (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν)) with h1 | h1 | h1
  · obtain ⟨wd, fd, -, d2, -, -, b3⟩ := hC β₀ hβC (1 / 24) hκ1 ν hν ξ hξ0 h1
    have b3' : |β₀ * fd| ≤ (1600 * Z₁ + 10) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := b3
    have hc' : 1600 * Z₁ + 10 ≤ 10000 * (1 + Z₁ + max 0 ζ) := by linarith
    exact ⟨fd, d2, hup fd _ hc' b3'⟩
  · obtain ⟨wd, fd, -, d2, -, -, b3⟩ :=
      hC β₀ hβC (1 / 48) hκ2 ν hν ξ hξ0 (by rw [h1]; exact hℓ12)
    have b3' : |β₀ * fd| ≤ (1600 * Z₂ + 10) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := b3
    have hc' : 1600 * Z₂ + 10 ≤ 10000 * (1 + Z₁ + max 0 ζ) := by linarith
    exact ⟨fd, d2, hup fd _ hc' b3'⟩
  · rcases lt_trichotomy ξ (aR (β₀ * exp (1 / 24)) (fcYK K K' β₀ (1 / 24) ν)) with h2 | h2 | h2
    · obtain ⟨wd, fd, -, d2, -, b2⟩ := hM β₀ hβM (1 / 24) hκ1 ν hν ξ h1 h2
      have b2' : |β₀ * fd| ≤ 400 * (1 + |ζ|) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := b2
      -- `|ζ| < Ẑ₁` on the middle interval
      rw [eℓ1] at h1
      rw [eR1] at h2
      have hlo : -Z₁ < ζ := by
        have h3 : 1 - ξ < (Z₁ + innerC0) / P := by linarith
        have h4 := (lt_div_iff₀ hP0).mp h3
        rw [hζ]; nlinarith
      have hhi : ζ < Z₁ := by
        have h3 : ξ - 1 < (Z₁ - innerC0) / P := by linarith
        have h4 := (lt_div_iff₀ hP0).mp h3
        rw [hζ]; nlinarith
      have habs : |ζ| ≤ Z₁ := abs_le.mpr ⟨hlo.le, hhi.le⟩
      have hc' : 400 * (1 + |ζ|) ≤ 10000 * (1 + Z₁ + max 0 ζ) := by linarith
      exact ⟨fd, d2, hup fd _ hc' b2'⟩
    · obtain ⟨wd, fd, -, d2, -, b2⟩ := hH β₀ hβH (1 / 48) hκ2 ν hν ξ (by rw [h2]; exact hR12)
      have b2' : |β₀ * fd| ≤ 10000 * (1 + |ζ|) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := b2
      have hR : aR (β₀ * exp (1 / 48)) (fcYK K K' β₀ (1 / 48) ν) < ξ := by rw [h2]; exact hR12
      rw [eR2] at hR
      have hζ0 : 0 ≤ ζ := by
        have h3 : (Z₂ - innerC0) / P < ξ - 1 := by linarith
        have h4 := (div_lt_iff₀ hP0).mp h3
        rw [hζ]; nlinarith
      have habs : |ζ| = max 0 ζ := by rw [abs_of_nonneg hζ0, max_eq_right hζ0]
      have hc' : 10000 * (1 + |ζ|) ≤ 10000 * (1 + Z₁ + max 0 ζ) := by rw [habs]; linarith
      exact ⟨fd, d2, hup fd _ hc' b2'⟩
    · obtain ⟨wd, fd, -, d2, -, b2⟩ := hH β₀ hβH (1 / 24) hκ1 ν hν ξ h2
      have b2' : |β₀ * fd| ≤ 10000 * (1 + |ζ|) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := b2
      rw [eR1] at h2
      have hζ0 : 0 ≤ ζ := by
        have h3 : (Z₁ - innerC0) / P < ξ - 1 := by linarith
        have h4 := (div_lt_iff₀ hP0).mp h3
        rw [hζ]; nlinarith
      have habs : |ζ| = max 0 ζ := by rw [abs_of_nonneg hζ0, max_eq_right hζ0]
      have hc' : 10000 * (1 + |ζ|) ≤ 10000 * (1 + Z₁ + max 0 ζ) := by rw [habs]; linarith
      exact ⟨fd, d2, hup fd _ hc' b2'⟩

end ThermoBlowup
