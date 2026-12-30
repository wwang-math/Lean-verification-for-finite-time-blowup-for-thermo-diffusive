/-
# The hot profile bounds `(geomprepv4:hotprofile)` for the constructed family

Past the hot cut `x_h = R + 20B log P/P` (`R` the hot interface, where `η = Z = 6 log β`; so
`η(x_h) = Z + 20B log P`), for any fixed `B ≥ 0`:
`f ≤ P^{-B}(1 + x)^{μ/a}`, `|xf'| ≤ 5Pf`, `|xw'| ≤ 3`, `E ≤ 6P²/x²`, and `μ/a ≤ 1/4`.
On `(R, 2]`, `f ≤ Ae^{-P(x - R)/20}` with `A ≤ 6/β³ ≤ 1`, and `P(x - R)/20 ≥ B log P`; past `2`,
`f ≤ Ae^{-P/25}(x/2)^{μ/a}` and `e^{-P/25} ≤ P^{-B}` once `P ≥ 2500B²` (`log P ≤ 2√P`). The
derivative bounds are the hot Riccati bounds (`AsmFacts.hot_deriv`), and `E` is the hot temperature
estimate.
-/
import ThermoBlowup.FaFamily
import ThermoBlowup.ParamSharp

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `log P ≤ 2√P`. -/
lemma log_le_two_sqrt {P : ℝ} (hP : 0 < P) : log P ≤ 2 * √P := by
  have hs : 0 < √P := Real.sqrt_pos.mpr hP
  have h1 : log √P ≤ √P - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : log P = 2 * log √P := by
    conv_lhs => rw [← Real.mul_self_sqrt hP.le]
    rw [Real.log_mul hs.ne' hs.ne']; ring
  linarith

set_option maxHeartbeats 16000000 in
/-- **The hot profile bounds `(geomprepv4:hotprofile)` for the constructed family**: for every
`B > 0`, past the hot cut `x_h = R + 20B log P/P`, `f ≤ P^{-B}(1 + x)^{μ/a}`, `|xf'| ≤ 5Pf`,
`|xw'| ≤ 3`, `E ≤ 6P²/x²`, with `μ/a ≤ 1/4`. -/
theorem hot_profile_family (hF : ColdFamily K K') {B : ℝ} (hB : 0 < B) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 / (mZero K K' β ν).2.2.2.1 ≤ 1 / 4 ∧
      ∀ x ≥ aR β (mZero K K' β ν) + 20 * B * log (Pstar (mZero K K' β ν).2.2.2.1) /
          Pstar (mZero K K' β ν).2.2.2.1,
        asmF K K' β ν (mZero K K' β ν) x ≤ Pstar (mZero K K' β ν).2.2.2.1 ^ (-B) *
          (1 + x) ^ (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 /
            (mZero K K' β ν).2.2.2.1) ∧
        |x * asmF' K K' β ν (mZero K K' β ν) x| ≤
          5 * Pstar (mZero K K' β ν).2.2.2.1 * asmF K K' β ν (mZero K K' β ν) x ∧
        |x * asmW' K K' β ν (mZero K K' β ν) x| ≤ 3 ∧
        exp (asmW K K' β ν (mZero K K' β ν) x) ≤ 6 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 / x ^ 2 := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := rel_facts hF
  refine ⟨max (max βZ βR) (2500 * B ^ 2 + 2), fun β hβ ν hν => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβR : βR ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβB : 2500 * B ^ 2 + 2 ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, G⟩ := hR β hβR ν hν _ hy hy0
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set R := aR β y with hRdef
  have hP0 : 0 < P := F.Pb_pos
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have ha : 50000 ≤ a := F.ha
  have hβ0 : 0 < β := F.hβ
  obtain ⟨hμ0, hμa⟩ := F.hμ
  obtain ⟨hA0, hA6⟩ := F.hA
  have hR1 : 1 ≤ R := F.hR1
  have hβ2 : 2 ≤ β := by nlinarith [sq_nonneg B]
  have hA1 : hotA β y.1 y.2.1 ≤ 1 := by
    refine hA6.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hβ2 3]
  have hμa' : μ / a ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hμa0 : 0 ≤ μ / a := div_nonneg hμ0.le (by linarith)
  have hPβ : β ≤ P := by
    have h := (abs_le.mp F.hPβ).1
    nlinarith
  have hlogP : 0 < log P := Real.log_pos (by linarith)
  have hPB : P ^ (-B) = exp (-(B * log P)) := by
    rw [Real.rpow_def_of_pos hP0]; ring_nf
  have hPB0 : 0 ≤ P ^ (-B) := Real.rpow_nonneg hP0.le _
  refine ⟨hμa', fun x hx => ?_⟩
  have hcut : 0 < 20 * B * log P / P := by positivity
  have hxR : R < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h1x : 1 ≤ (1 + x) ^ (μ / a) := Real.one_le_rpow (by linarith) hμa0
  -- the fuel bound
  have hf : asmF K K' β ν y x ≤ P ^ (-B) * (1 + x) ^ (μ / a) := by
    rcases le_or_gt x 2 with h2 | h2
    · have h := F.hotf12 x ⟨hxR, h2⟩
      have hexp : exp (-(P * (x - R) / 20)) ≤ P ^ (-B) := by
        rw [hPB]; apply exp_le_exp.mpr
        have h3 : 20 * B * log P / P ≤ x - R := by linarith
        rw [div_le_iff₀ hP0] at h3
        linarith
      calc asmF K K' β ν y x ≤ hotA β y.1 y.2.1 * exp (-(P * (x - R) / 20)) := h
        _ ≤ 1 * P ^ (-B) := mul_le_mul hA1 hexp (exp_pos _).le zero_le_one
        _ = P ^ (-B) * 1 := by ring
        _ ≤ P ^ (-B) * (1 + x) ^ (μ / a) := mul_le_mul_of_nonneg_left h1x hPB0
    · have h := F.hotf2 x h2.le
      have hexp : exp (-(P / 25)) ≤ P ^ (-B) := by
        rw [hPB]; apply exp_le_exp.mpr
        have hl := log_le_two_sqrt hP0
        have hsP : 50 * B ≤ √P := by
          have h3 : √((50 * B) ^ 2) ≤ √P := Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq (by positivity)] at h3
        have h4 : B * log P ≤ B * (2 * √P) := mul_le_mul_of_nonneg_left hl hB.le
        have h5 : 50 * B * √P ≤ √P * √P := mul_le_mul_of_nonneg_right hsP (Real.sqrt_nonneg P)
        rw [Real.mul_self_sqrt hP0.le] at h5
        linarith
      have hpow : (x / 2) ^ (μ / a) ≤ (1 + x) ^ (μ / a) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hμa0
      calc asmF K K' β ν y x ≤ hotA β y.1 y.2.1 * exp (-(P / 25)) * (x / 2) ^ (μ / a) := h
        _ ≤ 1 * P ^ (-B) * (1 + x) ^ (μ / a) :=
            mul_le_mul (mul_le_mul hA1 hexp (exp_pos _).le zero_le_one) hpow
              (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = P ^ (-B) * (1 + x) ^ (μ / a) := by ring
  obtain ⟨hd1, hd2⟩ := F.hot_deriv G hxR
  exact ⟨hf, hd1, hd2, (F.hotE x hxR.le).2⟩

set_option maxHeartbeats 16000000 in
/-- **The hot suppression of `ḟ` and `f - ḟ`** (`ḟ = β∂_βf` at fixed `x`) for the constructed family:
past the hot cut `x_h = R + 20B log P/P`, `|ḟ| ≤ 10⁵P^{1-B}(1 + x)^{1+μ/a}` and
`|f - ḟ| ≤ 2·10⁵P^{1-B}(1 + x)^{1+μ/a}`, from the sharp bound
`|ḟ| ≤ 10⁴(1 + Ẑ₁ + max(0, ζ))f` (`param_fuel_sharp`) and `f ≤ P^{-B}(1 + x)^{μ/a}`. -/
theorem hot_fdot_family (hF : ColdFamily K K') {B : ℝ} (hB : 0 < B) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ x ≥ aR β₀ (mZero K K' β₀ ν) + 20 * B * log (Pstar (mZero K K' β₀ ν).2.2.2.1) /
          Pstar (mZero K K' β₀ ν).2.2.2.1,
        ∃ fd : ℝ, HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) x) fd β₀ ∧
          |β₀ * fd| ≤ 100000 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (1 - B) *
            (1 + x) ^ (1 + mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 /
              (mZero K K' β₀ ν).2.2.2.1) ∧
          |asmF K K' β₀ ν (mZero K K' β₀ ν) x - β₀ * fd| ≤
            200000 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (1 - B) *
            (1 + x) ^ (1 + mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 /
              (mZero K K' β₀ ν).2.2.2.1) := by
  obtain ⟨βh, hhot⟩ := hot_profile_family hF hB
  obtain ⟨βs, hsharp⟩ := param_fuel_sharp hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βh βs) (max βZ βA), fun β₀ hβ₀ ν hν x hx => ?_⟩
  have h1 : βh ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
  have h2 : βs ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀
  have h3 : βZ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have h4 : βA ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  obtain ⟨hy, hy0⟩ := hZ β₀ h3 ν hν
  have F := hA β₀ h4 ν hν _ hy hy0
  obtain ⟨hμa, hpt⟩ := hhot β₀ h1 ν hν
  obtain ⟨hf, -, -, -⟩ := hpt x hx
  set y := mZero K K' β₀ ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  have hP0 : 0 < P := F.Pb_pos
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have hβ0 : 0 < β₀ := F.hβ
  have ha : 50000 ≤ a := F.ha
  obtain ⟨hμ0, -⟩ := F.hμ
  have hμa0 : 0 ≤ μ / a := div_nonneg hμ0.le (by linarith)
  have hR1 : 1 ≤ aR β₀ y := F.hR1
  have hcut : 0 ≤ 20 * B * log P / P := by
    have : 0 ≤ log P := Real.log_nonneg (by linarith)
    positivity
  have hx0 : 0 ≤ x := by linarith
  have hPβ : β₀ ≤ P := by
    have h := (abs_le.mp F.hPβ).1
    nlinarith
  obtain ⟨fd, hfd, hbd⟩ := hsharp β₀ h2 ν hν x hx0
  refine ⟨fd, hfd, ?_⟩
  have hfpos : 0 < asmF K K' β₀ ν y x := F.fpos x hx0
  -- the factor `1 + Ẑ₁ + max(0, ζ) ≤ 10P(1 + x)`
  have hC0 := innerC0_bounds
  have hlogβ : log β₀ ≤ β₀ := by
    have := Real.log_le_sub_one_of_pos hβ0; linarith
  have hZ1 : cutZ (β₀ * exp (1 / 24)) = 6 * log β₀ + 1 / 4 := by
    unfold cutZ; rw [Real.log_mul hβ0.ne' (exp_pos _).ne', Real.log_exp]; ring
  have hfac : 1 + cutZ (β₀ * exp (1 / 24)) + max 0 (innerC0 + P * (x - 1)) ≤ 10 * P * (1 + x) := by
    rw [hZ1]
    have hm : max 0 (innerC0 + P * (x - 1)) ≤ 5 / 4 + P * (1 + x) := by
      refine max_le (by positivity) ?_
      have : P * (x - 1) ≤ P * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
      linarith [hC0.2]
    have hPx : P ≤ P * (1 + x) := le_mul_of_one_le_right hP0.le (by linarith)
    nlinarith
  -- `|β₀ fd| ≤ 10⁵P^{1-B}(1 + x)^{1+μ/a}`
  have hPB : P * P ^ (-B) = P ^ (1 - B) := by
    rw [sub_eq_add_neg, Real.rpow_add hP0, Real.rpow_one]
  have hxB : (1 + x) * (1 + x) ^ (μ / a) = (1 + x) ^ (1 + μ / a) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hPB0 : 0 ≤ P ^ (-B) := Real.rpow_nonneg hP0.le _
  have hxa0 : 0 ≤ (1 + x) ^ (μ / a) := Real.rpow_nonneg (by linarith) _
  have hfd' : |β₀ * fd| ≤ 100000 * P ^ (1 - B) * (1 + x) ^ (1 + μ / a) := by
    have hb1 : 10000 * (1 + cutZ (β₀ * exp (1 / 24)) + max 0 (innerC0 + P * (x - 1))) *
        asmF K K' β₀ ν y x ≤ 10000 * (10 * P * (1 + x)) * (P ^ (-B) * (1 + x) ^ (μ / a)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num)) hf hfpos.le (by positivity)
    have e : 10000 * (10 * P * (1 + x)) * (P ^ (-B) * (1 + x) ^ (μ / a)) =
        100000 * (P * P ^ (-B)) * ((1 + x) * (1 + x) ^ (μ / a)) := by ring
    rw [e, hPB, hxB] at hb1
    exact hbd.trans (by rw [mul_assoc] at hb1 ⊢; linarith)
  refine ⟨hfd', ?_⟩
  -- `|f - ḟ| ≤ f + |ḟ|`
  have hP1B : P ^ (-B) ≤ P ^ (1 - B) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hx1B : (1 + x) ^ (μ / a) ≤ (1 + x) ^ (1 + μ / a) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hf2 : asmF K K' β₀ ν y x ≤ P ^ (1 - B) * (1 + x) ^ (1 + μ / a) :=
    hf.trans (mul_le_mul hP1B hx1B hxa0 (Real.rpow_nonneg hP0.le _))
  have hpos : 0 ≤ P ^ (1 - B) * (1 + x) ^ (1 + μ / a) :=
    mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg (by linarith) _)
  calc |asmF K K' β₀ ν y x - β₀ * fd| ≤ |asmF K K' β₀ ν y x| + |β₀ * fd| := abs_sub _ _
    _ ≤ P ^ (1 - B) * (1 + x) ^ (1 + μ / a) + 100000 * P ^ (1 - B) * (1 + x) ^ (1 + μ / a) := by
        rw [abs_of_pos hfpos]; linarith
    _ ≤ 200000 * P ^ (1 - B) * (1 + x) ^ (1 + μ / a) := by nlinarith

end ThermoBlowup
