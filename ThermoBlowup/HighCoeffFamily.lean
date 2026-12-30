/-
# Lemma `highv4:coefficients` for the constructed family: the coefficient bounds and the pin

The inputs of Lemma `highv4:coefficients` are the regional coefficient bounds and the slopes on
the pin interval. For the profile at the matching zero (`P = P_*(a)`, `E = e^w`):

* `E ≤ 24P²`, `Ef ≤ 48P²` on `[0, ∞)` and `μ ≤ P²` (`AsmFacts.coefficients`; cold:
  `E ≤ 2e^θ = 2νP²q`, `f ≤ 2β`; middle: `Ef ≤ (νP²/2)e^{1/5}fe^{-f}`; hot: `E ≤ 6P²/x²`,
  `f ≤ 4(1 + x)^{1/4}`);
* on the pin interval `|ζ| ≤ 1` (`ζ = c₀ + P(ξ - 1)`), `f_ζ = f'/P → ϑ'(ζ)` and
  `w_ζ = w'/P → -ϑ'(ζ)` uniformly, with `ϑ' = -√F(ϑ)`:
  `|f'/P - ϑ'(ζ)| + |w'/P + ϑ'(ζ)| ≤ 10³⁴εZ` (`AsmFacts.pin_slopes`; `εZ ≤ 2Z³/β → 0`), from the
  first integral `(f'/P)² = (1 + O(ε))e^{w - w_* + f}F(f)`, `f = ϑ(ζ) + O(εZ)`, the Lipschitz bound
  of `F` and `|ϑ'| ≥ 1/12` on `[-1, 1]`.
-/
import ThermoBlowup.FaFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `F(v) = 1 - (1 + v)e^{-v}` is `1`-Lipschitz on `[0, ∞)`. -/
lemma innerF_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |innerF a - innerF b| ≤ |a - b| := by
  have key : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → 0 ≤ innerF t - innerF s ∧ innerF t - innerF s ≤ t - s := by
    intro s t hs hst
    have hd : ∀ v ∈ Icc s t, HasDerivAt innerF (v * exp (-v)) v := fun v _ => hasDerivAt_innerF v
    constructor
    · have h := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0)
        (ψ := innerF) (ψ' := fun v => v * exp (-v)) hst (fun v _ => hasDerivAt_const v 0) hd
        (fun v hv => mul_nonneg (hs.trans hv.1) (exp_pos _).le)
      simp only [sub_self] at h
      linarith
    · have h := sub_le_sub_of_hasDerivAt_le (φ := innerF) (φ' := fun v => v * exp (-v))
        (ψ := fun v => v) (ψ' := fun _ => 1) hst hd (fun v _ => hasDerivAt_id v)
        (fun v hv => by
          have hv0 : 0 ≤ v := hs.trans hv.1
          have h1 := add_one_le_exp v
          have h2 : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
          have h3 := exp_pos (-v)
          nlinarith)
      linarith
  rcases le_total a b with h | h
  · obtain ⟨h1, h2⟩ := key ha h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h2
  · obtain ⟨h1, h2⟩ := key hb h
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    exact h2

/-- `|ϑ'| = √F(ϑ) ≥ 1/12` on `[-1, 1]`. -/
lemma theta_slope_pin {η : ℝ} (h1 : -1 ≤ η) (h2 : η ≤ 1) : 1 / 12 ≤ √(innerF (innerTheta η)) := by
  -- `1/3 ≤ ϑ(η) ≤ 2`
  have hlo : 1 / 3 ≤ innerTheta η := by
    have a1 := innerTheta_strictAnti.antitone h2
    have a2 := (innerTheta_bounds_pos (η := 1) zero_le_one).1
    have a3 : exp (-1) ≤ exp (-(1 / √2)) := by
      apply exp_le_exp.mpr
      have h12 : 1 ≤ √2 := Real.one_lt_sqrt_two.le
      have : 1 / √2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h12
      linarith
    have a4 : 1 / 3 ≤ exp (-1) := by
      have := Real.exp_one_lt_d9
      have h5 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
      have := exp_pos (-1 : ℝ)
      have := exp_pos (1 : ℝ)
      nlinarith
    linarith
  have hhi : innerTheta η ≤ 2 := by
    have a1 := innerTheta_strictAnti.antitone h1
    have a2 := innerTheta_le_one_add_abs (-1)
    rw [abs_neg, abs_one] at a2
    linarith
  have hF := innerF_ge (by linarith : (0 : ℝ) ≤ innerTheta η)
  have he : 1 / 8 ≤ exp (-innerTheta η) := by
    have a1 : exp (-2) ≤ exp (-innerTheta η) := exp_le_exp.mpr (by linarith)
    have a2 : 1 / 8 ≤ exp (-2 : ℝ) := by
      have := Real.exp_one_lt_d9
      have h5 : exp (-2) * exp 2 = 1 := by rw [← exp_add]; simp
      have h6 : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      have := exp_pos (-2 : ℝ)
      have h7 : exp (2 : ℝ) ≤ 8 := by rw [h6]; nlinarith [exp_pos (1 : ℝ)]
      have := exp_pos (2 : ℝ)
      nlinarith
    linarith
  have hsq : (1 / 12 : ℝ) ^ 2 ≤ innerF (innerTheta η) := by
    have : (1 / 3 : ℝ) ^ 2 ≤ innerTheta η ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
    have h3 : (1 / 3 : ℝ) ^ 2 * (1 / 8) ≤ innerTheta η ^ 2 * exp (-innerTheta η) :=
      mul_le_mul this he (by norm_num) (sq_nonneg _)
    linarith
  calc (1 / 12 : ℝ) = √((1 / 12) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ √(innerF (innerTheta η)) := Real.sqrt_le_sqrt hsq

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

set_option maxHeartbeats 2000000 in
/-- **The coefficient bounds**: `E ≤ 24P²` and `Ef ≤ 48P²` on `[0, ∞)`, and `μ ≤ P²`. -/
lemma coefficients (F : AsmFacts K K' β ν y) :
    (∀ ξ, 0 ≤ ξ → exp (asmW K K' β ν y ξ) ≤ 24 * Pstar y.2.2.2.1 ^ 2 ∧
      exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ ≤ 48 * Pstar y.2.2.2.1 ^ 2) ∧
    mMu K ν y.2.2.2.1 y.2.2.1 ≤ Pstar y.2.2.2.1 ^ 2 := by
  have hPb := F.Pb_pos
  have hP8 := F.hPb
  have hb := F.hβ
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 : ν ≤ 1 := F.hν.2
  have hP1 : 1 ≤ Pstar y.2.2.2.1 := by linarith
  constructor
  swap
  · obtain ⟨-, hμa⟩ := F.hμ
    have hPβ := F.beta_le_Pb
    have haZ := F.a_le_half_Z
    have hZ1 : 1 ≤ cutZ β := by linarith [F.Z_ge]
    have h7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
    have hbig := F.hbig
    have hβa : y.2.2.2.1 ≤ Pstar y.2.2.2.1 := by linarith
    nlinarith
  intro ξ hξ
  have hEg := F.E_global hξ
  have h1x : 1 ≤ (1 + ξ) ^ 2 := one_le_pow₀ (by linarith)
  have hE24 : exp (asmW K K' β ν y ξ) ≤ 24 * Pstar y.2.2.2.1 ^ 2 := by
    have h1 : 24 * Pstar y.2.2.2.1 ^ 2 / (1 + ξ) ^ 2 ≤ 24 * Pstar y.2.2.2.1 ^ 2 :=
      div_le_self (by positivity) h1x
    linarith
  refine ⟨hE24, ?_⟩
  have hf0 := (F.fpos ξ hξ).le
  have hE0 := exp_pos (asmW K K' β ν y ξ)
  rcases le_or_gt ξ (aEll β y) with hℓ | hℓ
  · -- cold: `E ≤ 2νP²q`, `f ≤ 2β`
    obtain ⟨hfe, hwe, hU0, hU2, hwθ⟩ := F.cold ξ ⟨hξ, hℓ⟩
    have hq := F.hq
    set q := coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) with hqdef
    have hq0 : 0 ≤ q := by rw [hqdef]; unfold coldQ; positivity
    have hb7 : (10 : ℝ) ^ 7 ≤ β := by
      have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
      linarith [F.hbig]
    have hβq : β * q ≤ 1 / 10 ^ 20 := by
      have hb5 : (10 : ℝ) ^ 35 ≤ β ^ 5 := by
        calc (10 : ℝ) ^ 35 = ((10 : ℝ) ^ 7) ^ 5 := by norm_num
          _ ≤ β ^ 5 := pow_le_pow_left₀ (by norm_num) hb7 5
      have h1 : q * β ^ 6 ≤ 10 ^ 4 := by rwa [le_div_iff₀ (by positivity)] at hq
      have e : q * β ^ 6 = (β * q) * β ^ 5 := by ring
      rw [e] at h1
      have hβq0 : 0 ≤ β * q := by positivity
      have : β * q * 10 ^ 35 ≤ 10 ^ 4 := (mul_le_mul_of_nonneg_left hb5 hβq0).trans h1
      nlinarith
    have hνne : ν ≠ 0 := hν0.ne'
    have hPne : Pstar y.2.2.2.1 ≠ 0 := hPb.ne'
    have heθ : exp (cutZ β * y.2.2.2.2) = ν * Pstar y.2.2.2.1 ^ 2 * q := by
      rw [hqdef]; unfold coldQ; field_simp
    have hE : exp (asmW K K' β ν y ξ) ≤ 2 * (ν * Pstar y.2.2.2.1 ^ 2 * q) := by
      rw [hwe]
      have h1 : (cPiece K K' β ν y).2.2.1 ξ ≤ cutZ β * y.2.2.2.2 + 1 / 2 := by
        have : 800 * β * q ≤ 1 / 2 := by linarith
        linarith
      calc exp ((cPiece K K' β ν y).2.2.1 ξ) ≤ exp (cutZ β * y.2.2.2.2 + 1 / 2) :=
            exp_le_exp.mpr h1
        _ = exp (cutZ β * y.2.2.2.2) * exp (1 / 2) := exp_add _ _
        _ ≤ exp (cutZ β * y.2.2.2.2) * 2 :=
            mul_le_mul_of_nonneg_left exp_half_lt_two.le (exp_pos _).le
        _ = 2 * (ν * Pstar y.2.2.2.1 ^ 2 * q) := by rw [heθ]; ring
    have hf : asmF K K' β ν y ξ ≤ 2 * β := by
      rw [hfe]
      have : β * ν * (cPiece K K' β ν y).1 ξ ≤ β * 1 * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hν1 hb.le) hU2 hU0.le (by positivity)
      linarith
    calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ
        ≤ 2 * (ν * Pstar y.2.2.2.1 ^ 2 * q) * (2 * β) := mul_le_mul hE hf hf0 (by positivity)
      _ = 4 * ν * (β * q) * Pstar y.2.2.2.1 ^ 2 := by ring
      _ ≤ 4 * 1 * (1 / 10 ^ 20) * Pstar y.2.2.2.1 ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hν1 (by norm_num)) hβq (by positivity)
            (by norm_num)
      _ ≤ 48 * Pstar y.2.2.2.1 ^ 2 := by nlinarith [sq_nonneg (Pstar y.2.2.2.1)]
  · rcases le_or_gt ξ (aR β y) with hR | hR
    · -- middle: `w ≤ log(νP²/2) - f + 1/5`
      obtain ⟨Δ, -, -, hd⟩ := F.mid ξ hℓ hR
      obtain ⟨hεZ, hε1⟩ := F.eps_tiny
      have hzE := F.hzEps
      have hl := F.hlam1
      have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * asmEps K K' β ν) := F.hlam
      have hl0 : 0 < y.1 := by linarith [hl.1]
      have hlogl : log y.1 ≤ y.1 - 1 := Real.log_le_sub_one_of_pos hl0
      have hw : asmW K K' β ν y ξ ≤ log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
          asmF K K' β ν y ξ + 1 / 5 := by
        have h := (abs_le.mp hd).2
        have := le_abs_self (y.1 - 1)
        linarith
      have hE : exp (asmW K K' β ν y ξ) ≤
          ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp (-asmF K K' β ν y ξ) * 2 := by
        calc exp (asmW K K' β ν y ξ) ≤ exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) +
              (-asmF K K' β ν y ξ) + 1 / 5) := exp_le_exp.mpr (by linarith)
          _ = ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp (-asmF K K' β ν y ξ) * exp (1 / 5) := by
              rw [exp_add, exp_add, exp_log (by positivity)]
          _ ≤ ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp (-asmF K K' β ν y ξ) * 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have : exp (1 / 5 : ℝ) ≤ exp (1 / 2) := exp_le_exp.mpr (by norm_num)
              linarith [exp_half_lt_two]
      have hfe : asmF K K' β ν y ξ * exp (-asmF K K' β ν y ξ) ≤ 1 := by
        have h1 := add_one_le_exp (asmF K K' β ν y ξ)
        have h2 : exp (asmF K K' β ν y ξ) * exp (-asmF K K' β ν y ξ) = 1 := by
          rw [← exp_add]; simp
        have h3 := exp_pos (-asmF K K' β ν y ξ)
        nlinarith
      calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ
          ≤ ν * Pstar y.2.2.2.1 ^ 2 / 2 * exp (-asmF K K' β ν y ξ) * 2 * asmF K K' β ν y ξ :=
            mul_le_mul_of_nonneg_right hE hf0
        _ = ν * Pstar y.2.2.2.1 ^ 2 * (asmF K K' β ν y ξ * exp (-asmF K K' β ν y ξ)) := by ring
        _ ≤ 1 * Pstar y.2.2.2.1 ^ 2 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hν1 (sq_nonneg _)) hfe
              (by positivity) (by positivity)
        _ ≤ 48 * Pstar y.2.2.2.1 ^ 2 := by nlinarith [sq_nonneg (Pstar y.2.2.2.1)]
    · -- hot: `E ≤ 6P²/ξ²`, `f ≤ 4(1 + ξ)^{1/4} ≤ 4(1 + ξ)`
      have hξ1 : 1 ≤ ξ := by linarith [F.hR1]
      have hE := (F.hotE ξ hR.le).2
      have hfe := (F.f_envelope hξ).2 hξ1
      have h4 : (1 + ξ) ^ ((1 : ℝ) / 4) ≤ (1 + ξ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h4
      have hf : asmF K K' β ν y ξ ≤ 4 * (1 + ξ) := by linarith
      have hξ0 : 0 < ξ := by linarith
      have h1 : 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2 * (4 * (1 + ξ)) ≤ 48 * Pstar y.2.2.2.1 ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hP2 := sq_nonneg (Pstar y.2.2.2.1)
        have : 1 + ξ ≤ 2 * ξ ^ 2 := by nlinarith
        nlinarith
      calc exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ
          ≤ 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2 * (4 * (1 + ξ)) := mul_le_mul hE hf hf0 (by positivity)
        _ ≤ 48 * Pstar y.2.2.2.1 ^ 2 := h1

set_option maxHeartbeats 2000000 in
/-- **The pin slopes**: on the pin interval `|ζ| ≤ 1` of the middle region,
`|f'/P - ϑ'(ζ)| ≤ 10³⁴εZ` and `|w'/P + ϑ'(ζ)| ≤ 10³⁴εZ`, with `ϑ'(ζ) = -√F(ϑ(ζ))`. -/
lemma pin_slopes (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ : ℝ}
    (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y)
    (hη : |innerC0 + Pstar y.2.2.2.1 * (ξ - 1)| ≤ 1) :
    |asmF' K K' β ν y ξ / Pstar y.2.2.2.1 -
        -√(innerF (innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))))| ≤
      10 ^ 34 * asmEps K K' β ν * cutZ β ∧
    |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 +
        -√(innerF (innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))))| ≤
      10 ^ 34 * asmEps K K' β ν * cutZ β := by
  have hPb := F.Pb_pos
  obtain ⟨Δ, -, -, hd⟩ := F.mid ξ h1 h2
  have hEn := G.midEn ξ h1 h2
  have hD := G.midD' ξ h1 h2
  have hneg := G.midF' ξ h1 h2
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hzE := F.hzEps
  have hε0 := F.hε0
  have hZ := F.Z_ge
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hεεZ : asmEps K K' β ν ≤ asmEps K K' β ν * cutZ β := le_mul_of_one_le_right hε0.le hZ1
  have hl := F.hlam1
  have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * asmEps K K' β ν) := F.hlam
  have hzE0 : 0 ≤ zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) := by
    unfold zEps; have : (0 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
    positivity
  have hρ : |Pstar y.2.2.2.1 / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν := by
    rw [div_self hPb.ne', sub_self, abs_zero]; positivity
  obtain ⟨hfθ, -⟩ := F.mid_compare hPb hρ h1 h2
  have hlog : |log y.1| ≤ 2 * |y.1 - 1| := by
    have hl0 : 0 < y.1 := by linarith [hl.1]
    have a1 := Real.log_le_sub_one_of_pos hl0
    have a2 := Real.one_sub_inv_le_log_of_pos hl0
    have a3 : |1 - y.1⁻¹| ≤ 2 * |y.1 - 1| := by
      have e : 1 - y.1⁻¹ = (y.1 - 1) / y.1 := by field_simp
      rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      have := abs_nonneg (y.1 - 1)
      nlinarith [hl.1]
    rw [abs_le]; constructor
    · have := neg_abs_le (1 - y.1⁻¹); linarith
    · have := le_abs_self (y.1 - 1); have := abs_nonneg (y.1 - 1); linarith
  set ζ := innerC0 + Pstar y.2.2.2.1 * (ξ - 1) with hζ
  set f := asmF K K' β ν y ξ with hfdef
  set L := log (ν * Pstar y.2.2.2.1 ^ 2 / 2) with hL
  set t := asmF' K K' β ν y ξ / Pstar y.2.2.2.1 with ht
  set s := √(innerF (innerTheta ζ)) with hs
  have hf0 : 0 < f := F.fpos ξ (by linarith [F.hℓ0])
  have hθ0 := innerTheta_pos ζ
  have hs12 : 1 / 12 ≤ s := theta_slope_pin (abs_le.mp hη).1 (abs_le.mp hη).2
  have ht0 : t < 0 := div_neg_of_neg_of_pos hneg hPb
  -- `u = w - L + f` is small
  set u := asmW K K' β ν y ξ - L + f with hu
  have hu1 : |u| ≤ 10 ^ 28 * asmEps K K' β ν * cutZ β := by
    have h := abs_le.mp hd
    have e : u = (asmW K K' β ν y ξ - (L - f) - 2 * log y.1) + 2 * log y.1 := by rw [hu]; ring
    rw [e]
    have b1 := abs_add_le (asmW K K' β ν y ξ - (L - f) - 2 * log y.1) (2 * log y.1)
    have e2 : |2 * log y.1| = 2 * |log y.1| := by rw [abs_mul]; norm_num
    linarith
  have hu2 : |u| ≤ 1 := by linarith
  have hexp1 : |exp u - 1| ≤ 2 * |u| := Real.abs_exp_sub_one_le hu2
  have hF1 : innerF f ≤ 1 := by
    unfold innerF
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + f) (exp_pos (-f)).le
    linarith
  have hF0 : 0 ≤ innerF f := by
    unfold innerF
    have h1' := add_one_le_exp f
    have h2' : exp f * exp (-f) = 1 := by rw [← exp_add]; simp
    have h3' := exp_pos (-f)
    nlinarith
  have hFθ0 : 0 ≤ innerF (innerTheta ζ) := by
    unfold innerF
    have h1' := add_one_le_exp (innerTheta ζ)
    have h2' : exp (innerTheta ζ) * exp (-innerTheta ζ) = 1 := by rw [← exp_add]; simp
    have h3' := exp_pos (-innerTheta ζ)
    nlinarith
  have hss : s ^ 2 = innerF (innerTheta ζ) := Real.sq_sqrt hFθ0
  -- `|t² - s²| ≤ 10³²εZ`
  have hX : |exp u * innerF f - innerF f| ≤ 2 * |u| := by
    have e : exp u * innerF f - innerF f = (exp u - 1) * innerF f := by ring
    rw [e, abs_mul, abs_of_nonneg hF0]
    calc |exp u - 1| * innerF f ≤ (2 * |u|) * 1 :=
          mul_le_mul hexp1 hF1 hF0 (by positivity)
      _ = 2 * |u| := by ring
  have hexpu : exp u ≤ 2 := by
    have := (abs_le.mp hexp1).2; have := abs_nonneg u; linarith
  have hXle : exp u * innerF f ≤ 2 := by
    have := mul_le_mul hexpu hF1 hF0 (by norm_num); linarith
  have hEn' : |t ^ 2 - exp u * innerF f| ≤
      25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * (exp u * innerF f) :=
    hEn
  have hlip : |innerF f - innerF (innerTheta ζ)| ≤ 10 ^ 30 * asmEps K K' β ν * cutZ β :=
    (innerF_lip hf0.le hθ0.le).trans hfθ
  have hts : |t ^ 2 - s ^ 2| ≤ 10 ^ 32 * asmEps K K' β ν * cutZ β := by
    rw [hss]
    have e : t ^ 2 - innerF (innerTheta ζ) = (t ^ 2 - exp u * innerF f) +
        (exp u * innerF f - innerF f) + (innerF f - innerF (innerTheta ζ)) := by ring
    rw [e]
    have b1 := abs_add_le ((t ^ 2 - exp u * innerF f) + (exp u * innerF f - innerF f))
      (innerF f - innerF (innerTheta ζ))
    have b2 := abs_add_le (t ^ 2 - exp u * innerF f) (exp u * innerF f - innerF f)
    have b3 : 25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) *
        (exp u * innerF f) ≤ 25 * (3 * 10 ^ 9 + 4) * (32 * asmEps K K' β ν) * 2 :=
      mul_le_mul (by linarith) hXle (mul_nonneg (exp_pos u).le hF0) (by positivity)
    linarith
  -- `|t + s| ≤ 12|t² - s²|`
  have hpos : 1 / 12 ≤ s - t := by linarith
  have hts' : |t + s| ≤ 12 * (10 ^ 32 * asmEps K K' β ν * cutZ β) := by
    have e : (t + s) * (t - s) = t ^ 2 - s ^ 2 := by ring
    have h3 : |t + s| * (s - t) = |t ^ 2 - s ^ 2| := by
      rw [← e, abs_mul, abs_sub_comm t s, abs_of_pos (by linarith : (0 : ℝ) < s - t)]
    have h4 : |t + s| * (1 / 12) ≤ |t + s| * (s - t) :=
      mul_le_mul_of_nonneg_left hpos (abs_nonneg _)
    linarith
  constructor
  · rw [sub_neg_eq_add]
    linarith
  · -- `w'/P = -t + O(ε)`
    have hsmall : (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) / cutZ β ≤
        32 * (3 * 10 ^ 9 + 13) * asmEps K K' β ν := by
      rw [div_le_iff₀ (by linarith)]
      have : (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤
          (3 * 10 ^ 9 + 13) * (32 * asmEps K K' β ν) := by
        exact mul_le_mul_of_nonneg_left hzE (by norm_num)
      have h5 : (3 * 10 ^ 9 + 13) * (32 * asmEps K K' β ν) ≤
          32 * (3 * 10 ^ 9 + 13) * asmEps K K' β ν * cutZ β := by nlinarith
      linarith
    have hwt : |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + t| ≤ 32 * (3 * 10 ^ 9 + 13) * asmEps K K' β ν := by
      have e : asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + t =
          (asmW' K K' β ν y ξ + asmF' K K' β ν y ξ) / Pstar y.2.2.2.1 := by
        rw [ht, ← add_div]
      rw [e, abs_div, abs_of_pos hPb, div_le_iff₀ hPb]
      have := mul_le_mul_of_nonneg_left hsmall hPb.le
      linarith
    have e : asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + -s =
        (asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + t) - (t + s) := by ring
    rw [e]
    have b := abs_sub (asmW' K K' β ν y ξ / Pstar y.2.2.2.1 + t) (t + s)
    linarith

end AsmFacts

set_option maxHeartbeats 2000000 in
/-- **Lemma `highv4:coefficients`, the inputs, for the constructed family**: for all sufficiently
large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero: `‖E‖_∞ + ‖Ef‖_∞ + μ ≤ 73P²` on
`[0, ∞)`; and on the pin interval `|ζ| ≤ 1` (`ζ = c₀ + P(ξ - 1)`, inside the middle region),
`|f'/P - ϑ'(ζ)| + |w'/P + ϑ'(ζ)| ≤ 2·10³⁴εZ` with `εZ ≤ 2Z³/β` (so `f_ζ → ϑ'`, `w_ζ → -ϑ'`
uniformly), where `ϑ'(ζ) = -√F(ϑ(ζ))` (`hasDerivAt_innerTheta`). -/
theorem high_coefficients_family (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (∀ ξ, 0 ≤ ξ → exp (asmW K K' β ν (mZero K K' β ν) ξ) +
          exp (asmW K K' β ν (mZero K K' β ν) ξ) * asmF K K' β ν (mZero K K' β ν) ξ +
          mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤
        73 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2) ∧
      asmEps K K' β ν * cutZ β ≤ 2 * cutZ β ^ 3 / β ∧
      ∀ ξ, |innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (ξ - 1)| ≤ 1 →
        aEll β (mZero K K' β ν) < ξ ∧ ξ ≤ aR β (mZero K K' β ν) ∧
        |asmF' K K' β ν (mZero K K' β ν) ξ / Pstar (mZero K K' β ν).2.2.2.1 -
            -√(innerF (innerTheta (innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (ξ - 1))))| +
          |asmW' K K' β ν (mZero K K' β ν) ξ / Pstar (mZero K K' β ν).2.2.2.1 +
            -√(innerF (innerTheta (innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (ξ - 1))))| ≤
          2 * 10 ^ 34 * asmEps K K' β ν * cutZ β := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := rel_facts hF
  refine ⟨max βZ βR, fun β hβ ν hν => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β (le_trans (le_max_left _ _) hβ) ν hν
  obtain ⟨F, G⟩ := hR β (le_trans (le_max_right _ _) hβ) ν hν _ hy hy0
  obtain ⟨hco, hμ⟩ := F.coefficients
  have hε0 := F.hε0
  have hZ0 : 0 < cutZ β := by linarith [F.Z_ge]
  refine ⟨fun ξ hξ => ?_, ?_, fun ξ hη => ?_⟩
  · obtain ⟨h1, h2⟩ := hco ξ hξ
    linarith
  · have h := F.hεβ
    have : asmEps K K' β ν * cutZ β ≤ 2 * cutZ β ^ 2 / β * cutZ β :=
      mul_le_mul_of_nonneg_right h hZ0.le
    have e : 2 * cutZ β ^ 2 / β * cutZ β = 2 * cutZ β ^ 3 / β := by ring
    linarith
  · -- the pin interval lies in the middle region
    have hPb := F.Pb_pos
    have hηℓ := F.hηℓ
    have hηR := F.hηR
    have hZ := F.Z_ge
    have h1 : aEll β (mZero K K' β ν) < ξ := by
      by_contra hc
      have hc' := not_lt.mp hc
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc' 1) hPb.le
      have := (abs_le.mp hη).1
      linarith
    have h2 : ξ ≤ aR β (mZero K K' β ν) := by
      by_contra hc
      have hc' := (not_le.mp hc).le
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc' 1) hPb.le
      have := (abs_le.mp hη).2
      linarith
    obtain ⟨a1, a2⟩ := F.pin_slopes G h1 h2 hη
    refine ⟨h1, h2, ?_⟩
    linarith

end ThermoBlowup
