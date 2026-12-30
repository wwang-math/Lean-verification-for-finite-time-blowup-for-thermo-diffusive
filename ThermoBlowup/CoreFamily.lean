/-
# Lemma `fuelcommonv4:core` for the constructed family

The two profile inputs of `core_constraint` (`CoreConstraint.lean`) hold for the constructed
family, so the cold core fixes the constraint constant unconditionally:

* (`fuelcommonv4:coreconv`) on the cold interval `f' = e^{ax²/(2ν)}∫_0^x m_ν(r - μf/ν)` with
  `|r - μf/ν| ≤ (E + μ)β ≤ (2C/β + 1/Z)β` ((H1), (H4), `μ ≤ 10⁵a⁶/Q`), so
  `|f(x) - βν| ≤ βx²e^{ax²/(2ν)}(2C/β + 1/Z)` on `[0, 1/2]`; at `x = y/√a` (`a ≥ log(β/2)`) this is
  `|F_β(y/√a) - 1| ≤ 2R²e^{R²}(2C/β + 1/Z) → 0`, uniformly for `y ≤ R` and `ν ∈ [1/2, 1]`;
* (`fuelcommonv4:globalenvelope`) `0 < F_β ≤ (1 + x)^{1/4}`: `f ≤ βν` on the cold interval ((H1)),
  `f ≤ F_m = (1 + C)(1 + 10a) + 23 ≤ βν` on `(x_c, 2]` ((H2), (H3)), and `f ≤ 4(1 + x)^{1/4}` on
  `[1, ∞)` (`AsmFacts.f_envelope`).
-/
import ThermoBlowup.FaDot
import ThermoBlowup.CoreConstraint

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 40000000 in
/-- **The cold core estimate**: `|f(x) - βν| ≤ βx²e^{ax²/(2ν)}(2C/β + 1/Z)` on `[0, 1/2]`. -/
theorem core_cold_estimate (hF : ColdFamily K K') :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ β₁ > 0, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      β * ν ≤ exp (mZero K K' β ν).2.2.2.1 ∧ 1 ≤ (mZero K K' β ν).2.2.2.1 ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2),
        |asmF K K' β ν (mZero K K' β ν) x - β * ν| ≤
          β * x ^ 2 * exp ((mZero K K' β ν).2.2.2.1 / ν * x ^ 2 / 2) *
            (2 * C₂ / β + 1 / cutZ β) := by
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF (M := 10) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  refine ⟨C₂, hC₂.le, max (max β₂ βZ) (max βA βp),
    lt_of_lt_of_le hβp (le_trans (le_max_right _ _) (le_max_right _ _)), fun β hβ ν hν => ?_⟩
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hbZ : βZ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hbA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hbp : βp ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hbZ ν hν
  have F := hA β hbA ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i⟩, -, -, hH4⟩ :=
    hH β hb2 ν hν _ hy hy0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrf⟩ := hP β hbp ν hν
  have hrf' : ∀ x, 0 ≤ x → gw ((mZero K K' β ν).2.2.2.1 / ν) x *
      asmF' K K' β ν (mZero K K' β ν) x =
      ∫ t in (0 : ℝ)..x, gw ((mZero K K' β ν).2.2.2.1 / ν) t *
        (1 / ν * exp (asmW K K' β ν (mZero K K' β ν) t) * asmF K K' β ν (mZero K K' β ν) t -
          mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 *
            asmF K K' β ν (mZero K K' β ν) t / ν) := hrf
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set Q := asmP K K' β ν y ξm with hQdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set xc := 1 + (-(10 * log Q) - innerC0) / Q with hxcdef
  -- scales
  have hβ0 : 0 < β := F.hβ
  have ha5 : (50000 : ℝ) ≤ a := F.ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hPs1, hPs2⟩ := Pstar_scale ha1
  have hP0 : 0 < P := F.Pb_pos
  have hP1 : 1 ≤ P := by linarith [F.hPb]
  have hQ0 : 0 < Q := lt_of_lt_of_le (exp_pos _) h1a
  have hZ6 : 6 * 10 ^ 6 ≤ cutZ β := F.Z_ge
  have haZ : a ≤ cutZ β / 2 := F.a_le_half_Z
  have hC0 := innerC0_bounds
  have hbig : 2 * 10 ^ 28 * cutZ β ^ 7 ≤ β := F.hbig
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hZ7 : 0 ≤ cutZ β ^ 7 := by positivity
  have hZ67 : cutZ β ^ 6 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hQβ : β / 2 ≤ Q := by
    have : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
    linarith
  have ha6 : a ^ 6 ≤ cutZ β ^ 6 := pow_le_pow_left₀ ha0 (by linarith) 6
  have ha6Q : a ^ 6 ≤ Q := by linarith
  have ha4 : a ≤ a ^ 4 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha2Q : 11 * a ^ 2 ≤ Q := by
    have e : a ^ 6 = a ^ 4 * a ^ 2 := by ring
    have : 11 * a ^ 2 ≤ a ^ 4 * a ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)
    linarith
  have hQ1 : 1 ≤ Q := by nlinarith
  have hlogQ : log Q ≤ a := by
    have := Real.log_le_log hQ0 h1b
    rwa [Real.log_exp] at this
  have hlogQ3 : a / 3 ≤ log Q := by
    have := Real.log_le_log (exp_pos _) h1a
    rwa [Real.log_exp] at this
  -- the end `x_c` of the cold interval
  have h1xc : 1 - xc = (10 * log Q + innerC0) / Q := by rw [hxcdef]; ring
  have haxc : a * (1 - xc) ≤ 1 := by
    rw [h1xc, ← mul_div_assoc, div_le_one hQ0]
    have e1 : a * (10 * log Q + innerC0) ≤ a * (10 * a + 1) := by
      apply mul_le_mul_of_nonneg_left _ ha0; linarith [hC0.2]
    nlinarith
  have hxc1 : xc ≤ 1 := by
    have : 0 ≤ (10 * log Q + innerC0) / Q := div_nonneg (by linarith [hC0.1]) hQ0.le
    linarith
  have hxc0 : 1 / 2 ≤ xc := by nlinarith
  have hmxc : gw a xc ≤ 3 * exp (-(a / 2)) := gw_near_one ha0 haxc
  have hZ0 : 0 < cutZ β := by linarith
  -- the source on the cold interval
  have hQ3 : Q ^ 2 * exp (-(10 * log Q)) * Q ≤ 1 := by
    have e3 : Q ^ 3 = exp (3 * log Q) := by
      rw [show (3 : ℝ) * log Q = log (Q ^ 3) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    have e : Q ^ 2 * exp (-(10 * log Q)) * Q = exp (3 * log Q + -(10 * log Q)) := by
      rw [Real.exp_add, ← e3]; ring
    rw [e, Real.exp_le_one_iff]
    have : 0 ≤ log Q := by linarith
    linarith
  have hEt : ∀ t ∈ Icc 0 xc, exp (asmW K K' β ν y t) ≤ C₂ / Q := by
    intro t ht
    have hE := hH4 t ht
    rw [le_div_iff₀ hQ0]
    calc exp (asmW K K' β ν y t) * Q ≤ C₂ * Q ^ 2 * exp (-(10 * log Q)) * Q :=
          mul_le_mul_of_nonneg_right hE hQ0.le
      _ = C₂ * (Q ^ 2 * exp (-(10 * log Q)) * Q) := by ring
      _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hQ3 hC₂.le
      _ = C₂ := mul_one _
  have hμ0 : 0 ≤ μ := le_trans (div_nonneg (Real.rpow_pos_of_pos hQ0 _).le (by norm_num)) h1c
  have hrp : Q ^ (-(1 / ν)) ≤ Q⁻¹ := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hQ1
    have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [hν.2]
    linarith
  have hμ' : μ ≤ 10 ^ 5 * a ^ 6 * Q⁻¹ := h1d.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
  have hμZ : μ ≤ 1 / cutZ β := by
    have hQZ : 10 ^ 28 * cutZ β ^ 7 ≤ Q := by linarith
    rw [le_div_iff₀ hZ0]
    have h1 : μ * cutZ β ≤ 10 ^ 5 * cutZ β ^ 6 * Q⁻¹ * cutZ β :=
      mul_le_mul_of_nonneg_right (hμ'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha6 (by norm_num)) (inv_nonneg.mpr hQ0.le))) hZ0.le
    have e : 10 ^ 5 * cutZ β ^ 6 * Q⁻¹ * cutZ β = 10 ^ 5 * cutZ β ^ 7 / Q := by
      rw [div_eq_mul_inv]; ring
    have h2 : 10 ^ 5 * cutZ β ^ 7 / Q ≤ 1 := by
      rw [div_le_one hQ0]; linarith
    linarith
  have hCQ : C₂ / Q ≤ 2 * C₂ / β := by
    rw [div_le_div_iff₀ hQ0 hβ0]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : β ≤ 2 * Q) hC₂.le]
  set K₀ := 2 * C₂ / β + 1 / cutZ β with hK₀def
  have hK1 : 0 ≤ 2 * C₂ / β := by positivity
  have hK2 : 0 ≤ 1 / cutZ β := by positivity
  have hsrc : ∀ t ∈ Icc 0 xc, |1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t -
      μ * asmF K K' β ν y t / ν| ≤ K₀ * β := by
    intro t ht
    obtain ⟨hft0, hft⟩ := h1i t ht
    rw [h1g] at hft
    have hE := hEt t ht
    have hEp := exp_pos (asmW K K' β ν y t)
    have hfν : asmF K K' β ν y t / ν ≤ β := by rw [div_le_iff₀ hν0]; linarith
    have hfν0 : 0 ≤ asmF K K' β ν y t / ν := by positivity
    have e : 1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t - μ * asmF K K' β ν y t / ν =
        (exp (asmW K K' β ν y t) - μ) * (asmF K K' β ν y t / ν) := by ring
    rw [e, abs_mul, abs_of_nonneg hfν0]
    have h1 : |exp (asmW K K' β ν y t) - μ| ≤ K₀ := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul h1 hfν (by positivity) (by positivity)
  refine ⟨le_trans h1h h1b, ha1, fun x hx => ?_⟩
  have hxc : x ≤ xc := le_trans hx.2 hxc0
  have hb : 0 < a / ν := by positivity
  have hEx : ∀ t ∈ Icc 0 x, exp (a / ν * t ^ 2 / 2) ≤ exp (a / ν * x ^ 2 / 2) := by
    intro t ht; apply exp_le_exp.mpr
    have h1 := pow_le_pow_left₀ ht.1 ht.2 2
    have h2 := mul_le_mul_of_nonneg_left h1 hb.le
    linarith
  have hf'b : ∀ t ∈ Icc 0 x, |asmF' K K' β ν y t| ≤ exp (a / ν * x ^ 2 / 2) * (K₀ * β * x) := by
    intro t ht
    have hrep := hrf' t ht.1
    have hf' : asmF' K K' β ν y t = exp (a / ν * t ^ 2 / 2) *
        ∫ s in (0 : ℝ)..t, gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s -
          μ * asmF K K' β ν y s / ν) := by
      rw [← hrep, ← mul_assoc, mul_comm (exp _) (gw _ _), gw_mul_exp, one_mul]
    have hI : |∫ s in (0 : ℝ)..t, gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) *
        asmF K K' β ν y s - μ * asmF K K' β ν y s / ν)| ≤ K₀ * β * x := by
      have h1 : ∀ s ∈ uIoc 0 t, ‖gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) *
          asmF K K' β ν y s - μ * asmF K K' β ν y s / ν)‖ ≤ K₀ * β := by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        have hsI : s ∈ Icc 0 xc := ⟨hs.1.le, hs.2.trans (ht.2.trans hxc)⟩
        have hg0 := gw_pos (a / ν) s
        have hg1 : gw (a / ν) s ≤ 1 := by
          unfold gw; rw [Real.exp_le_one_iff]
          have : 0 ≤ a / ν * s ^ 2 := by positivity
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
        calc _ ≤ 1 * (K₀ * β) := mul_le_mul hg1 (hsrc s hsI) (abs_nonneg _) zero_le_one
          _ = K₀ * β := one_mul _
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    rw [hf', abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hEx t ht) hI (abs_nonneg _) (exp_pos _).le
  have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (asmF K K' β ν y) (asmF' K K' β ν y t) t := by
    intro t ht; rw [uIcc_of_le hx.1] at ht; exact (F.ode t ht.1).1
  have hc : ContinuousOn (asmF' K K' β ν y) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]; exact fun t ht => (F.ode t ht.1).2.1.continuousAt.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hbound : ∀ t ∈ uIoc 0 x, ‖asmF' K K' β ν y t‖ ≤ exp (a / ν * x ^ 2 / 2) * (K₀ * β * x) := by
    intro t ht; rw [uIoc_of_le hx.1] at ht
    rw [Real.norm_eq_abs]; exact hf'b t ⟨ht.1.le, ht.2⟩
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hFTC, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1, h1g] at h2
  calc |asmF K K' β ν y x - β * ν| ≤ exp (a / ν * x ^ 2 / 2) * (K₀ * β * x) * x := h2
    _ = β * x ^ 2 * exp (a / ν * x ^ 2 / 2) * K₀ := by ring

set_option maxHeartbeats 40000000 in
/-- **The global envelope** `0 < F_β ≤ (1 + x)^{1/4}` (`F_β = f/(βν)`), with the continuity of `f`. -/
theorem core_envelope_family (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ContinuousOn (asmF K K' β ν (mZero K K' β ν)) (Ici 0) ∧
      ∀ x, 0 ≤ x → 0 < asmF K K' β ν (mZero K K' β ν) x / (β * ν) ∧
        asmF K K' β ν (mZero K K' β ν) x / (β * ν) ≤ (1 + x) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF (M := 10) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max β₂ βZ) (max βA (max (exp (1 + C₂)) 8)),
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max β₂ βZ) (max βA (max (exp (1 + C₂)) 8))
  have hm2 := le_max_right (max β₂ βZ) (max βA (max (exp (1 + C₂)) 8))
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_max_left _ _) hm1) hβ
  have hbZ : βZ ≤ β := le_trans (le_trans (le_max_right _ _) hm1) hβ
  have hbA : βA ≤ β := le_trans (le_trans (le_max_left _ _) hm2) hβ
  have hbE : exp (1 + C₂) ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm2)) hβ
  have hb8 : 8 ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm2)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hbZ ν hν
  have F := hA β hbA ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i⟩, hH2, ⟨-, -, hH3c, -⟩,
    -⟩ := hH β hb2 ν hν _ hy hy0
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set Q := asmP K K' β ν y ξm with hQdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set xc := 1 + (-(10 * log Q) - innerC0) / Q with hxcdef
  -- scales
  have hβ0 : 0 < β := F.hβ
  have ha5 : (50000 : ℝ) ≤ a := F.ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hPs1, hPs2⟩ := Pstar_scale ha1
  have hP0 : 0 < P := F.Pb_pos
  have hP1 : 1 ≤ P := by linarith [F.hPb]
  have hQ0 : 0 < Q := lt_of_lt_of_le (exp_pos _) h1a
  have hZ6 : 6 * 10 ^ 6 ≤ cutZ β := F.Z_ge
  have haZ : a ≤ cutZ β / 2 := F.a_le_half_Z
  have hC0 := innerC0_bounds
  have hbig : 2 * 10 ^ 28 * cutZ β ^ 7 ≤ β := F.hbig
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hZ7 : 0 ≤ cutZ β ^ 7 := by positivity
  have hZ67 : cutZ β ^ 6 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hQβ : β / 2 ≤ Q := by
    have : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
    linarith
  have ha6 : a ^ 6 ≤ cutZ β ^ 6 := pow_le_pow_left₀ ha0 (by linarith) 6
  have ha6Q : a ^ 6 ≤ Q := by linarith
  have ha4 : a ≤ a ^ 4 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha2Q : 11 * a ^ 2 ≤ Q := by
    have e : a ^ 6 = a ^ 4 * a ^ 2 := by ring
    have : 11 * a ^ 2 ≤ a ^ 4 * a ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)
    linarith
  have hQ1 : 1 ≤ Q := by nlinarith
  have hlogQ : log Q ≤ a := by
    have := Real.log_le_log hQ0 h1b
    rwa [Real.log_exp] at this
  have hlogQ3 : a / 3 ≤ log Q := by
    have := Real.log_le_log (exp_pos _) h1a
    rwa [Real.log_exp] at this
  -- the end `x_c` of the cold interval
  have h1xc : 1 - xc = (10 * log Q + innerC0) / Q := by rw [hxcdef]; ring
  have haxc : a * (1 - xc) ≤ 1 := by
    rw [h1xc, ← mul_div_assoc, div_le_one hQ0]
    have e1 : a * (10 * log Q + innerC0) ≤ a * (10 * a + 1) := by
      apply mul_le_mul_of_nonneg_left _ ha0; linarith [hC0.2]
    nlinarith
  have hxc1 : xc ≤ 1 := by
    have : 0 ≤ (10 * log Q + innerC0) / Q := div_nonneg (by linarith [hC0.1]) hQ0.le
    linarith
  have hxc0 : 1 / 2 ≤ xc := by nlinarith
  have hmxc : gw a xc ≤ 3 * exp (-(a / 2)) := gw_near_one ha0 haxc
  set Fm := (1 + C₂) * (1 + 10 * a) + 23 with hFm
  have hFm0 : 0 ≤ Fm := by rw [hFm]; positivity
  have hfmid : ∀ x, xc < x → x ≤ 2 → asmF K K' β ν y x ≤ Fm := by
    intro x hx1 hx2
    have hηlow : -(10 * log Q) < innerC0 + Q * (x - 1) := by
      have h1 : Q * (xc - 1) < Q * (x - 1) := mul_lt_mul_of_pos_left (by linarith) hQ0
      have e : Q * (xc - 1) = -(10 * log Q) - innerC0 := by rw [hxcdef]; field_simp; ring
      linarith
    have hxη : 1 + (innerC0 + Q * (x - 1) - innerC0) / Q = x := by field_simp; ring
    rcases le_or_gt (innerC0 + Q * (x - 1)) (10 * log Q) with hη1 | hη1
    · have habs : |innerC0 + Q * (x - 1)| ≤ 10 * log Q := abs_le.mpr ⟨by linarith, hη1⟩
      have h2 := hH2 _ habs
      have hmf : momF K K' β ν y Q (innerC0 + Q * (x - 1)) = asmF K K' β ν y x := by
        unfold momF; rw [hxη]
      rw [hmf] at h2
      have hth := innerTheta_le_one_add_abs (innerC0 + Q * (x - 1))
      have hd : asmF K K' β ν y x - innerTheta (innerC0 + Q * (x - 1)) ≤
          C₂ * a ^ 6 / Q * (1 + |innerC0 + Q * (x - 1)|) := by
        have h3 := abs_nonneg (momQ K K' β ν y Q (innerC0 + Q * (x - 1)) -
          innerQ (innerC0 + Q * (x - 1)))
        have h4 := le_abs_self (asmF K K' β ν y x - innerTheta (innerC0 + Q * (x - 1)))
        linarith
      have hc : C₂ * a ^ 6 / Q ≤ C₂ := by
        rw [div_le_iff₀ hQ0]; exact mul_le_mul_of_nonneg_left ha6Q hC₂.le
      have h1η : 0 ≤ 1 + |innerC0 + Q * (x - 1)| := by positivity
      have h3 : C₂ * a ^ 6 / Q * (1 + |innerC0 + Q * (x - 1)|) ≤
          C₂ * (1 + |innerC0 + Q * (x - 1)|) := mul_le_mul_of_nonneg_right hc h1η
      have h4 : 1 + |innerC0 + Q * (x - 1)| ≤ 1 + 10 * a := by linarith
      have h5 : (1 + C₂) * (1 + |innerC0 + Q * (x - 1)|) ≤ (1 + C₂) * (1 + 10 * a) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h6 : (1 + C₂) * (1 + |innerC0 + Q * (x - 1)|) =
          (1 + |innerC0 + Q * (x - 1)|) + C₂ * (1 + |innerC0 + Q * (x - 1)|) := by ring
      linarith
    · have h20 : 20 ≤ innerC0 + Q * (x - 1) := by linarith
      have h3 := hH3c x h20 hx2
      have h4 : exp (-((innerC0 + Q * (x - 1) - 20) / 50)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (innerC0 + Q * (x - 1) - 20) / 50 := by linarith
        linarith
      have h5 : 0 ≤ (1 + C₂) * (1 + 10 * a) := by positivity
      linarith
  refine ⟨fun x hx => (F.ode x hx).1.continuousAt.continuousWithinAt, fun x hx => ?_⟩
  have hfpos := F.fpos x hx
  have hβν : 0 < β * ν := by positivity
  refine ⟨div_pos hfpos hβν, ?_⟩
  rw [div_le_iff₀ hβν]
  have h1x : 1 ≤ (1 + x) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hβν1 : β * ν ≤ (1 + x) ^ (1 / 4 : ℝ) * (β * ν) := le_mul_of_one_le_left hβν.le h1x
  rcases le_or_gt x xc with h | h
  · obtain ⟨-, hft⟩ := h1i x ⟨hx, h⟩
    rw [h1g] at hft
    linarith
  · rcases le_or_gt x 1 with h' | h'
    · have hfm := hfmid x h (by linarith)
      have hlogβ : 1 + C₂ ≤ log β := by
        rw [← Real.log_exp (1 + C₂)]; exact Real.log_le_log (exp_pos _) hbE
      have hZC : 6 * (1 + C₂) ≤ cutZ β := by unfold cutZ; linarith
      have hFmZ : Fm ≤ β * ν := by
        have h2 : 1 + 10 * a ≤ 6 * cutZ β := by linarith
        have h3 : (1 + C₂) * (1 + 10 * a) ≤ (cutZ β / 6) * (6 * cutZ β) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
        have hZ2 : cutZ β ^ 2 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
        have hZZ : cutZ β ≤ cutZ β ^ 7 := by
          calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
            _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
        have h5 : 10 ^ 28 * cutZ β ^ 7 ≤ β * ν := by
          have : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
          linarith
        rw [hFm]
        linarith
      linarith
    · have h4 := (F.f_envelope hx).2 h'.le
      have h48 : 4 ≤ β * ν := by nlinarith [hν.1]
      have h0 : 0 ≤ (1 + x) ^ (1 / 4 : ℝ) := by positivity
      have h6 : 4 * (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 / 4 : ℝ) * (β * ν) := by nlinarith
      linarith

set_option maxHeartbeats 40000000 in
/-- **Lemma `fuelcommonv4:core` for the constructed family**: with `h = f m_ν/m` and the constraint
constant `C_h = M_a∫_0^∞h²m/(∫_0^∞hm)²`, uniformly for `ν ∈ [1/2, 1]`,
`C_h → 1/√(ν(2 - ν)) ≤ 2/√3` as `β → ∞`, and `C_h ≤ 2` for all large `β`. -/
theorem core_family (hF : ColdFamily K K') :
    (∀ ε > 0, ∃ βε : ℝ, ∀ β ≥ βε, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      |constraintConst (mZero K K' β ν).2.2.2.1 (fun x => asmF K K' β ν (mZero K K' β ν) x *
          exp (-((mZero K K' β ν).2.2.2.1 * x ^ 2) / (2 * ν)) /
            exp (-((mZero K K' β ν).2.2.2.1 * x ^ 2) / 2)) - 1 / √(ν * (2 - ν))| < ε) ∧
    (∀ ν ∈ Icc (1 / 2 : ℝ) 1, 1 / √(ν * (2 - ν)) ≤ 2 / √3) ∧
    ∃ β₂ : ℝ, ∀ β ≥ β₂, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      constraintConst (mZero K K' β ν).2.2.2.1 (fun x => asmF K K' β ν (mZero K K' β ν) x *
          exp (-((mZero K K' β ν).2.2.2.1 * x ^ 2) / (2 * ν)) /
            exp (-((mZero K K' β ν).2.2.2.1 * x ^ 2) / 2)) ≤ 2 := by
  obtain ⟨βe, hβe, henv⟩ := core_envelope_family hF
  obtain ⟨C₂, hC₂, βc, hβc, hcold⟩ := core_cold_estimate hF
  set B := max βe βc with hB
  have hB0 : 0 < B := lt_of_lt_of_le hβe (le_max_left _ _)
  let ι := {p : ℝ × ℝ // B ≤ p.1 ∧ p.2 ∈ Icc (1 / 2 : ℝ) 1}
  let l : Filter ι := comap (fun i : ι => i.1.1) atTop
  -- the convergence of the rescaled cold core
  have hconv : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ Icc 0 R,
      |asmF K K' i.1.1 i.1.2 (mZero K K' i.1.1 i.1.2) (y / √((mZero K K' i.1.1 i.1.2).2.2.2.1)) /
        (i.1.1 * i.1.2) - 1| ≤ ε := by
    intro R ε hε
    have hden : 0 < 2 * R ^ 2 * exp (R ^ 2) + 1 := by positivity
    set δ := ε / (2 * R ^ 2 * exp (R ^ 2) + 1) with hδ
    have hδ0 : 0 < δ := div_pos hε hden
    have hδε : 2 * R ^ 2 * exp (R ^ 2) * δ ≤ ε := by
      rw [hδ, ← mul_div_assoc, div_le_iff₀ hden]
      have : 0 ≤ 2 * R ^ 2 * exp (R ^ 2) := by positivity
      nlinarith
    rw [eventually_comap, eventually_atTop]
    refine ⟨max (max B (4 * C₂ / δ + 1)) (max (exp (1 / (3 * δ))) (2 * exp (4 * R ^ 2))),
      fun b hb i hi y hy => ?_⟩
    have hb' : max (max B (4 * C₂ / δ + 1)) (max (exp (1 / (3 * δ))) (2 * exp (4 * R ^ 2))) ≤
        i.1.1 := hi ▸ hb
    have hn1 := le_max_left (max B (4 * C₂ / δ + 1)) (max (exp (1 / (3 * δ))) (2 * exp (4 * R ^ 2)))
    have hn2 := le_max_right (max B (4 * C₂ / δ + 1)) (max (exp (1 / (3 * δ))) (2 * exp (4 * R ^ 2)))
    have hC : 4 * C₂ / δ + 1 ≤ i.1.1 := le_trans (le_trans (le_max_right _ _) hn1) hb'
    have hEδ : exp (1 / (3 * δ)) ≤ i.1.1 := le_trans (le_trans (le_max_left _ _) hn2) hb'
    have hER : 2 * exp (4 * R ^ 2) ≤ i.1.1 := le_trans (le_trans (le_max_right _ _) hn2) hb'
    have hβc' : βc ≤ i.1.1 := le_trans (le_max_right _ _) i.2.1
    obtain ⟨hexpa, ha1, hest⟩ := hcold i.1.1 hβc' i.1.2 i.2.2
    set β := i.1.1 with hβdef
    set ν := i.1.2 with hνdef
    have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := i.2.2
    set a := (mZero K K' β ν).2.2.2.1 with hadef
    have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hEδ
    have hν0 : 0 < ν := by linarith [hν.1]
    have hβν : 0 < β * ν := by positivity
    have hR0 : 0 ≤ R := le_trans hy.1 hy.2
    -- `a ≥ 4R²`
    have ha4 : 4 * R ^ 2 ≤ a := by
      have h1 : exp (4 * R ^ 2) ≤ β * ν := by
        have : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
        linarith
      exact exp_le_exp.mp (h1.trans hexpa)
    have hsa0 : 0 < √a := Real.sqrt_pos.mpr (by linarith)
    have hsa : 2 * R ≤ √a := by
      have h1 : √((2 * R) ^ 2) ≤ √a := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at h1
    set x := y / √a with hxdef
    have hx0 : 0 ≤ x := div_nonneg hy.1 hsa0.le
    have hx12 : x ≤ 1 / 2 := by rw [hxdef, div_le_iff₀ hsa0]; linarith [hy.2]
    have h := hest x ⟨hx0, hx12⟩
    have hx2 : x ^ 2 = y ^ 2 / a := by rw [hxdef, div_pow, Real.sq_sqrt (by linarith)]
    have hy2 : y ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
    have hx2R : x ^ 2 ≤ R ^ 2 := by
      rw [hx2]; exact (div_le_self (sq_nonneg y) ha1).trans hy2
    have hexparg : a / ν * x ^ 2 / 2 ≤ R ^ 2 := by
      rw [hx2]
      have e : a / ν * (y ^ 2 / a) / 2 = y ^ 2 / (2 * ν) := by field_simp
      rw [e]
      exact (div_le_self (sq_nonneg y) (by linarith [hν.1])).trans hy2
    -- `K₀ ≤ δ`
    have hlog : 1 / (3 * δ) ≤ log β := by
      rw [← Real.log_exp (1 / (3 * δ))]; exact Real.log_le_log (exp_pos _) hEδ
    have hlog0 : 0 < log β := lt_of_lt_of_le (by positivity) hlog
    have hZ0 : 0 < cutZ β := by unfold cutZ; linarith
    have hδlog : 1 / 3 ≤ δ * log β := by
      have h3 : δ * (1 / (3 * δ)) = 1 / 3 := by field_simp
      have := mul_le_mul_of_nonneg_left hlog hδ0.le
      linarith
    have hK1 : 2 * C₂ / β ≤ δ / 2 := by
      have h1 : 4 * C₂ / δ ≤ β := by linarith
      have h2 := (div_le_iff₀ hδ0).mp h1
      rw [div_le_iff₀ hβ0]; nlinarith
    have hK2 : 1 / cutZ β ≤ δ / 2 := by
      rw [div_le_iff₀ hZ0]; unfold cutZ; nlinarith
    have hK : 2 * C₂ / β + 1 / cutZ β ≤ δ := by linarith
    have hK0 : 0 ≤ 2 * C₂ / β + 1 / cutZ β := by positivity
    -- the final estimate
    have e : asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1 =
        (asmF K K' β ν (mZero K K' β ν) x - β * ν) / (β * ν) := by field_simp
    rw [e, abs_div, abs_of_pos hβν, div_le_iff₀ hβν]
    have t1 : β * x ^ 2 ≤ β * R ^ 2 := mul_le_mul_of_nonneg_left hx2R hβ0.le
    have t2 : β * x ^ 2 * exp (a / ν * x ^ 2 / 2) ≤ β * R ^ 2 * exp (R ^ 2) :=
      mul_le_mul t1 (exp_le_exp.mpr hexparg) (exp_pos _).le (by positivity)
    have t3 : β * x ^ 2 * exp (a / ν * x ^ 2 / 2) * (2 * C₂ / β + 1 / cutZ β) ≤
        β * R ^ 2 * exp (R ^ 2) * δ := mul_le_mul t2 hK hK0 (by positivity)
    have t5 : β / 2 * (2 * R ^ 2 * exp (R ^ 2) * δ) ≤ β / 2 * ε :=
      mul_le_mul_of_nonneg_left hδε (by positivity)
    have t6 : β / 2 * ε ≤ ε * (β * ν) := by
      have := mul_le_mul_of_nonneg_left hν.1 (mul_pos hε hβ0).le
      linarith
    have t4 : β * R ^ 2 * exp (R ^ 2) * δ = β / 2 * (2 * R ^ 2 * exp (R ^ 2) * δ) := by ring
    linarith
  have hcore := core_constraint (l := l) (fun i : ι => (mZero K K' i.1.1 i.1.2).2.2.2.1)
    (fun i : ι => i.1.1) (fun i : ι => i.1.2)
    (fun (i : ι) x => asmF K K' i.1.1 i.1.2 (mZero K K' i.1.1 i.1.2) x / (i.1.1 * i.1.2)) (C := 1)
    (fun i => (hcold i.1.1 (le_trans (le_max_right _ _) i.2.1) i.1.2 i.2.2).2.1)
    (fun i => lt_of_lt_of_le hB0 i.2.1) (fun i => i.2.2)
    (fun i => ((henv i.1.1 (le_trans (le_max_left _ _) i.2.1) i.1.2 i.2.2).1).div_const _)
    hconv
    (fun i x hx => by
      obtain ⟨h1, h2⟩ := (henv i.1.1 (le_trans (le_max_left _ _) i.2.1) i.1.2 i.2.2).2 x hx
      exact ⟨h1, by rw [one_mul]; exact h2⟩)
  obtain ⟨hT, -, hev⟩ := hcore
  have hfun : ∀ β ν : ℝ, 0 < β * ν →
      (fun x => β * ν * (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) *
        exp (-((mZero K K' β ν).2.2.2.1 * x ^ 2) / (2 * ν)) /
          exp (-((mZero K K' β ν).2.2.2.1 * x ^ 2) / 2)) =
      fun x => asmF K K' β ν (mZero K K' β ν) x *
        exp (-((mZero K K' β ν).2.2.2.1 * x ^ 2) / (2 * ν)) /
          exp (-((mZero K K' β ν).2.2.2.1 * x ^ 2) / 2) := by
    intro β ν h
    funext x
    have h' : β * ν ≠ 0 := h.ne'
    rw [mul_div_cancel₀ _ h']
  have hpos : ∀ i : ι, 0 < i.1.1 * i.1.2 := fun i =>
    mul_pos (lt_of_lt_of_le hB0 i.2.1) (by linarith [i.2.2.1])
  have hT' : Tendsto (fun i : ι => constraintConst (mZero K K' i.1.1 i.1.2).2.2.2.1
      (fun x => asmF K K' i.1.1 i.1.2 (mZero K K' i.1.1 i.1.2) x *
        exp (-((mZero K K' i.1.1 i.1.2).2.2.2.1 * x ^ 2) / (2 * i.1.2)) /
          exp (-((mZero K K' i.1.1 i.1.2).2.2.2.1 * x ^ 2) / 2)) -
      1 / √(i.1.2 * (2 - i.1.2))) l (𝓝 0) :=
    hT.congr (fun i => by rw [hfun i.1.1 i.1.2 (hpos i)])
  refine ⟨fun ε hε => ?_, fun ν hν => target_le hν, ?_⟩
  · have h1 := (Metric.tendsto_nhds.mp hT') ε hε
    rw [eventually_comap, eventually_atTop] at h1
    obtain ⟨B', hB'⟩ := h1
    refine ⟨max B B', fun β hβ ν hν => ?_⟩
    have h2 := hB' β (le_trans (le_max_right _ _) hβ)
      ⟨(β, ν), ⟨le_trans (le_max_left _ _) hβ, hν⟩⟩ rfl
    simpa [Real.dist_eq] using h2
  · rw [eventually_comap, eventually_atTop] at hev
    obtain ⟨B', hB'⟩ := hev
    refine ⟨max B B', fun β hβ ν hν => ?_⟩
    have h2 := hB' β (le_trans (le_max_right _ _) hβ)
      ⟨(β, ν), ⟨le_trans (le_max_left _ _) hβ, hν⟩⟩ rfl
    have hβν : 0 < β * ν :=
      mul_pos (lt_of_lt_of_le hB0 (le_trans (le_max_left _ _) hβ)) (by linarith [hν.1])
    simp only at h2
    rwa [hfun β ν hβν] at h2

end ThermoBlowup
