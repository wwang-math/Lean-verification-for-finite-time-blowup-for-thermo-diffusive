/-
# The parameter derivative of the geometric column: pointwise bounds

For the constructed family, at every `x ≥ 0`,
`|β∂_βw'(x)|, |β∂_βf'(x)| ≤ C a⁷ P (1 + x)² e^{x²/2}`. From the formulas from infinity
(`flux_param_deriv_tail`): the boundary terms are `≤ (11/10)x|xw'|`, `(11/10)x|xf'|` with
`|F_a| ≤ 30P(1 + x)`; in the integrals `e^{ax²/2}m(t) ≤ e^{x²/2}e^{-t²/2}` for `t ≥ x`, the source
terms are bounded by `(1 + t)²` and by the weighted reaction mass (`react_weighted_mass`), and
the fuel terms carry `μP² ≤ N(a)P`.
-/
import ThermoBlowup.ReactMass
import ThermoBlowup.ThermalValueDeriv

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- A tail integral bounded by a nonnegative integrable majorant over the half-line. -/
lemma tail_integral_bound {D maj : ℝ → ℝ} {x c : ℝ} (hx : 0 ≤ x)
    (hD : IntegrableOn D (Ioi 0)) (hmaj : IntegrableOn maj (Ioi 0))
    (hmaj0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ maj t) (hpt : ∀ t ∈ Ioi x, |c * D t| ≤ maj t) :
    |c * ∫ t in Ioi x, D t| ≤ ∫ t in Ioi 0, maj t := by
  have hDx : IntegrableOn D (Ioi x) := hD.mono_set (Ioi_subset_Ioi hx)
  have hmx : IntegrableOn maj (Ioi x) := hmaj.mono_set (Ioi_subset_Ioi hx)
  rw [← integral_const_mul]
  calc |∫ t in Ioi x, c * D t| ≤ ∫ t in Ioi x, |c * D t| := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans (le_of_eq (by simp [Real.norm_eq_abs]))
    _ ≤ ∫ t in Ioi x, maj t :=
        setIntegral_mono_on (hDx.const_mul c).abs hmx measurableSet_Ioi hpt
    _ ≤ ∫ t in Ioi 0, maj t := by
        refine setIntegral_mono_set hmaj ?_ (ae_of_all _ (Ioi_subset_Ioi hx))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hmaj0 t ht

/-- `e^{bx²/2}e^{-bt²/2} ≤ e^{x²/2}e^{-t²/2}` for `0 ≤ x ≤ t`, `b ≥ 1`. -/
lemma exp_gw_shift {b x t : ℝ} (hb : 1 ≤ b) (hx : 0 ≤ x) (ht : x ≤ t) :
    exp (b * x ^ 2 / 2) * gw b t ≤ exp (x ^ 2 / 2) * gw 1 t := by
  unfold gw
  rw [← Real.exp_add, ← Real.exp_add]
  apply exp_le_exp.mpr
  have h1 : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx ht 2
  nlinarith

/-- Pulling a positive factor out of an absolute value. -/
lemma abs_pull {c e g X : ℝ} (h : 0 < e * g) : |c * e * (g * X)| = e * g * |c * X| := by
  rw [show c * e * (g * X) = (e * g) * (c * X) by ring, abs_mul, abs_of_pos h]

/-- The pointwise bound for the integrand of the fuel formula from infinity. -/
lemma fuel_inner_bound {β A' ν t R R' μ μ' F F' Z P a : ℝ} (hν0 : 0 < ν) (hν2 : 1 / ν ≤ 2)
    (hA : |β * A'| ≤ 11 / 5) (ht : 0 ≤ t) (hR : 0 ≤ R) (hR' : |β * R'| ≤ 10200 * Z * R)
    (hμ' : |β * μ'| ≤ 5 * μ) (hμ : 0 < μ) (hF : 0 < F) (hFle : F ≤ 4 * P * (1 + t))
    (hF' : |β * F'| ≤ 10000 * Z * F) (hZ1 : 1 ≤ Z) (hZ : Z ≤ (9 / 4 + P) * (1 + t))
    (hP : 1 ≤ P) (hμP : μ * P ≤ 5 * 10 ^ 7 * a ^ 7) :
    |β * (-(A' / ν * t ^ 2 / 2) * (R - μ * F / ν) + (R' - (μ' * F + μ * F') / ν))| ≤
      2 * 10 ^ 13 * a ^ 7 * P * (1 + t) ^ 4 + 10203 * ((1 + t) ^ 2 * Z * R) := by
  have e : β * (-(A' / ν * t ^ 2 / 2) * (R - μ * F / ν) + (R' - (μ' * F + μ * F') / ν)) =
      -((β * A') * (1 / ν) * (t ^ 2 / 2)) * (R - μ * F * (1 / ν)) +
        (β * R' - ((β * μ') * F + μ * (β * F')) * (1 / ν)) := by ring
  rw [e]
  have hν1 : 0 < 1 / ν := one_div_pos.mpr hν0
  have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
  have hμF : 0 ≤ μ * F := (mul_pos hμ hF).le
  have hP0 : 0 ≤ P := by linarith
  have hT1 : |-((β * A') * (1 / ν) * (t ^ 2 / 2)) * (R - μ * F * (1 / ν))| ≤
      (11 / 5 * 2 * (t ^ 2 / 2)) * (R + 2 * (μ * F)) := by
    rw [abs_mul (-((β * A') * (1 / ν) * (t ^ 2 / 2))) (R - μ * F * (1 / ν)), abs_neg,
      abs_mul ((β * A') * (1 / ν)) (t ^ 2 / 2), abs_mul (β * A') (1 / ν), abs_of_pos hν1,
      abs_of_nonneg ht2]
    refine mul_le_mul (mul_le_mul (mul_le_mul hA hν2 hν1.le (by norm_num)) le_rfl ht2
      (by norm_num)) ?_ (abs_nonneg _) (by positivity)
    have h1 : μ * F * (1 / ν) ≤ 2 * (μ * F) := by
      have := mul_le_mul_of_nonneg_left hν2 hμF
      linarith
    have h2 : 0 ≤ μ * F * (1 / ν) := mul_nonneg hμF hν1.le
    rw [abs_le]; constructor <;> linarith
  have hT2 : |β * R' - ((β * μ') * F + μ * (β * F')) * (1 / ν)| ≤
      10200 * Z * R + 2 * (5 * μ * F + μ * (10000 * Z * F)) := by
    have hc : |(β * μ') * F + μ * (β * F')| ≤ 5 * μ * F + μ * (10000 * Z * F) := by
      calc _ ≤ |(β * μ') * F| + |μ * (β * F')| := abs_add_le _ _
        _ = |β * μ'| * F + μ * |β * F'| := by
            rw [abs_mul (β * μ') F, abs_mul μ (β * F'), abs_of_pos hF, abs_of_pos hμ]
        _ ≤ 5 * μ * F + μ * (10000 * Z * F) :=
            add_le_add (mul_le_mul_of_nonneg_right hμ' hF.le) (mul_le_mul_of_nonneg_left hF' hμ.le)
    calc _ ≤ |β * R'| + |((β * μ') * F + μ * (β * F')) * (1 / ν)| := abs_sub _ _
      _ = |β * R'| + |(β * μ') * F + μ * (β * F')| * (1 / ν) := by
          rw [abs_mul ((β * μ') * F + μ * (β * F')) (1 / ν), abs_of_pos hν1]
      _ ≤ 10200 * Z * R + (5 * μ * F + μ * (10000 * Z * F)) * 2 :=
          add_le_add hR' (mul_le_mul hc hν2 hν1.le (by positivity))
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add hT1 hT2).trans ?_)
  have h1t : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
  have htt : t ^ 2 ≤ (1 + t) ^ 2 := pow_le_pow_left₀ ht (by linarith) 2
  have hZ0 : 0 ≤ Z := by linarith
  have hW3 : Z ≤ (1 + t) ^ 2 * Z := le_mul_of_one_le_left hZ0 h1t
  have hW1 : t ^ 2 ≤ (1 + t) ^ 2 * Z := le_trans htt (le_mul_of_one_le_right (by positivity) hZ1)
  have hW2 : 1 ≤ (1 + t) ^ 2 * Z := le_trans h1t (le_mul_of_one_le_right (by positivity) hZ1)
  have hRa : t ^ 2 * R ≤ (1 + t) ^ 2 * Z * R := mul_le_mul_of_nonneg_right hW1 hR
  have hRb : Z * R ≤ (1 + t) ^ 2 * Z * R := mul_le_mul_of_nonneg_right hW3 hR
  have hFa : t ^ 2 * (μ * F) ≤ (1 + t) ^ 2 * Z * (μ * F) := mul_le_mul_of_nonneg_right hW1 hμF
  have hFb : μ * F ≤ (1 + t) ^ 2 * Z * (μ * F) := le_mul_of_one_le_left hμF hW2
  have hFc : Z * (μ * F) ≤ (1 + t) ^ 2 * Z * (μ * F) := mul_le_mul_of_nonneg_right hW3 hμF
  have hZF : Z * F ≤ 13 * P ^ 2 * (1 + t) ^ 2 := by
    have h1 := mul_le_mul hZ hFle hF.le (by positivity)
    have hPP : P ≤ P ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hPP (sq_nonneg (1 + t))
    linarith
  have ha7 : 0 ≤ a ^ 7 := by
    have := mul_pos hμ (lt_of_lt_of_le one_pos hP)
    linarith
  have hG : (1 + t) ^ 2 * Z * (μ * F) ≤ 65 * 10 ^ 7 * a ^ 7 * P * (1 + t) ^ 4 := by
    have h2 : μ * (1 + t) ^ 2 * (Z * F) ≤ μ * (1 + t) ^ 2 * (13 * P ^ 2 * (1 + t) ^ 2) :=
      mul_le_mul_of_nonneg_left hZF (by positivity)
    have h4 := mul_le_mul_of_nonneg_right hμP
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13) hP0) (by positivity : (0 : ℝ) ≤ (1 + t) ^ 4))
    linarith
  have hn1 : 0 ≤ (1 + t) ^ 2 * Z * R := mul_nonneg (mul_nonneg (by positivity) hZ0) hR
  have hn2 : 0 ≤ a ^ 7 * P * (1 + t) ^ 4 := mul_nonneg (mul_nonneg ha7 hP0) (by positivity)
  linarith

/-- The final assembly of the constants. -/
lemma final_combine {P a M4 CW x B1 B2 : ℝ} (hx : 0 ≤ x) (hP : 1 ≤ P) (ha : 1 ≤ a)
    (hM4 : 0 ≤ M4) (hCW : 0 ≤ CW) (hB1 : B1 ≤ 66 * P * (1 + x) ^ 2)
    (hB2 : B2 ≤ exp (x ^ 2 / 2) * (2 * 10 ^ 13 * a ^ 7 * P * M4 + 10203 * (CW * a ^ 6 * P))) :
    B1 + B2 ≤ (100 + 10300 * CW + 10 ^ 14 * M4) * a ^ 7 * P * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) := by
  have ha0 : 0 ≤ a := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hE : 1 ≤ exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hS : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
  have ha7 : 1 ≤ a ^ 7 := one_le_pow₀ ha
  have ha67 : a ^ 6 ≤ a ^ 7 := pow_le_pow_right₀ ha (by norm_num)
  have hG : 1 ≤ a ^ 7 * P := by nlinarith
  have hSE1 : (1 + x) ^ 2 ≤ (1 + x) ^ 2 * exp (x ^ 2 / 2) :=
    le_mul_of_one_le_right (by positivity) hE
  have hSE2 : exp (x ^ 2 / 2) ≤ (1 + x) ^ 2 * exp (x ^ 2 / 2) :=
    le_mul_of_one_le_left (by positivity) hS
  have hPG : P ≤ a ^ 7 * P := le_mul_of_one_le_left hP0 ha7
  have t1 : P * (1 + x) ^ 2 ≤ (a ^ 7 * P) * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) :=
    mul_le_mul hPG hSE1 (by positivity) (by linarith)
  have t2 : exp (x ^ 2 / 2) * (a ^ 7 * P * M4) ≤
      (a ^ 7 * P) * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) * M4 := by
    have h1 := mul_le_mul_of_nonneg_left hSE2 (by linarith : (0 : ℝ) ≤ a ^ 7 * P)
    have h2 := mul_le_mul_of_nonneg_right h1 hM4
    linarith
  have t3 : exp (x ^ 2 / 2) * (CW * a ^ 6 * P) ≤
      CW * ((a ^ 7 * P) * ((1 + x) ^ 2 * exp (x ^ 2 / 2))) := by
    have h1 : a ^ 6 * P ≤ a ^ 7 * P := mul_le_mul_of_nonneg_right ha67 hP0
    have h2 := mul_le_mul h1 hSE2 (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hCW
    linarith
  have h0 : 0 ≤ (a ^ 7 * P) * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) := by positivity
  have h0M : 0 ≤ M4 * ((a ^ 7 * P) * ((1 + x) ^ 2 * exp (x ^ 2 / 2))) := mul_nonneg hM4 h0
  have h0C : 0 ≤ CW * ((a ^ 7 * P) * ((1 + x) ^ 2 * exp (x ^ 2 / 2))) := mul_nonneg hCW h0
  linarith

set_option maxHeartbeats 80000000 in
/-- **Pointwise bounds of the parameter derivatives of the gradients**:
`|β∂_βw'(x)|, |β∂_βf'(x)| ≤ C a⁷ P (1 + x)²e^{x²/2}` for all `x ≥ 0`. -/
theorem fadot_pointwise (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
      |β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀| ≤
          C * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) ∧
      |β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀| ≤
          C * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) := by
  have hM4i := integrableOn_poly4_gw
  set M4 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM4
  have hM40 : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  obtain ⟨CW, hCW, βr, hW⟩ := react_weighted_mass hF
  refine ⟨100 + 10300 * CW + 10 ^ 14 * M4, by positivity, ?_⟩
  obtain ⟨βt, hβt, hT⟩ := flux_param_deriv_tail hF
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  obtain ⟨C₁, -, βa, hFa⟩ := Fa_family hF
  obtain ⟨βs, hS⟩ := profile_H1_scales hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set β₁ := max (max (max βr βt) (max βp βa)) (max (max βs βZ) (max βA 1)) with hβ₁def
  have hm1 := le_max_left (max (max βr βt) (max βp βa)) (max (max βs βZ) (max βA 1))
  have hm2 := le_max_right (max (max βr βt) (max βp βa)) (max (max βs βZ) (max βA 1))
  have h1r : βr ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have h1t : βt ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have h1p : βp ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have h1a : βa ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have h1s : βs ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2
  have h1Z : βZ ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2
  have h1A : βA ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2
  have h11 : 1 ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2
  refine ⟨β₁, by linarith, fun β₀ hβ₀ ν hν x hx => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β₀ (by linarith) ν hν
  have F := hA β₀ (by linarith) ν hν _ hy hy0
  obtain ⟨hDwI, hDfI, hform⟩ := hT β₀ (by linarith) ν hν
  obtain ⟨hwd, hfd⟩ := hform x hx
  obtain ⟨hWI, hWle⟩ := hW β₀ (by linarith) ν hν
  obtain ⟨ha5, -, -, hA1, hA2, -, hM1, hμ0, -, hRd, hFd, hFb, hRb, hP0, -, -, -, -, -⟩ :=
    hP β₀ (by linarith) ν hν
  obtain ⟨hpt, -, -⟩ := hFa β₀ (by linarith) ν hν
  obtain ⟨ξm, hξm, hmax, s1, s2, s3, s4, s5, s6, -, s8, -, -⟩ := hS β₀ (by linarith) ν hν _ hy hy0
  rw [hwd.deriv, hfd.deriv]
  set a := famA K K' ν β₀ with hadef
  set P := Pstar a with hPdef
  set μ := famMu K K' ν β₀ with hμdef
  set A' := deriv (famA K K' ν) β₀ with hA'def
  set Q := asmP K K' β₀ ν (mZero K K' β₀ ν) ξm with hQdef
  have hβ0 : 0 < β₀ := F.hβ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hP1 : 1 ≤ P := by have := F.hPb; exact le_trans (by norm_num) this
  have hpt' : ∀ t, 0 ≤ t → |t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t| ≤ 30 * P * (1 + t) ∧
      |t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2| ≤ 30 * P * (1 + t) := hpt
  have hfenv : ∀ t, 0 ≤ t → asmF K K' β₀ ν (mZero K K' β₀ ν) t ≤ 4 * P * (1 + t) := by
    intro t ht
    have hfe := F.f_envelope ht
    rcases le_total t 1 with h | h
    · have h1 : asmF K K' β₀ ν (mZero K K' β₀ ν) t ≤ P := hfe.1 h
      nlinarith
    · have h4 := hfe.2 h
      have h5 : (1 + t) ^ ((1 : ℝ) / 4) ≤ (1 + t) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h5
      nlinarith
  have hζ : ∀ t, 0 ≤ t → 1 + |innerC0 + P * (t - 1)| ≤ (9 / 4 + P) * (1 + t) := by
    intro t ht
    have hC0 := innerC0_bounds
    have h1 : |t - 1| ≤ 1 + t := by rw [abs_le]; constructor <;> linarith
    have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
    have h3 : |innerC0 + P * (t - 1)| ≤ 5 / 4 + P * (1 + t) := by
      calc _ ≤ |innerC0| + |P * (t - 1)| := abs_add_le _ _
        _ = |innerC0| + P * |t - 1| := by rw [abs_mul, abs_of_pos hP0]
        _ ≤ 5 / 4 + P * (1 + t) := add_le_add h2 (mul_le_mul_of_nonneg_left h1 hP0.le)
    nlinarith
  -- `μP ≤ 5·10⁷a⁷`
  have hμP : μ * P ≤ 5 * 10 ^ 7 * a ^ 7 := by
    have hQ0 : 0 < Q := lt_of_lt_of_le (exp_pos _) s1
    have hQ1 : 1 ≤ Q := le_trans (by norm_num) s8
    have hrp : Q ^ (-(1 / ν)) ≤ Q⁻¹ := by
      rw [← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le hQ1
      have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [hν.2]
      linarith
    have s6' : μ ≤ 10 ^ 5 * a ^ 6 * Q ^ (-(1 / ν)) := s6
    have hμ' : μ ≤ 10 ^ 5 * a ^ 6 * Q⁻¹ := s6'.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
    have s3' : 1 / 120 ≤ Q * exp (-(a / 2)) := s3
    obtain ⟨hPs1, hPs2⟩ := Pstar_scale ha1
    have hea : exp (a / 2) ≤ 120 * Q := by
      have e : Q * exp (-(a / 2)) * exp (a / 2) = Q := by
        rw [mul_assoc, ← Real.exp_add]; simp
      have := mul_le_mul_of_nonneg_right s3' (exp_pos (a / 2)).le
      rw [e] at this; linarith
    have hsa : √a ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hPQ : P ≤ 480 * a * Q := by
      calc P ≤ 4 * √a * exp (a / 2) := hPs2
        _ ≤ 4 * a * (120 * Q) := mul_le_mul (by linarith) hea (exp_pos _).le (by positivity)
        _ = 480 * a * Q := by ring
    calc μ * P ≤ (10 ^ 5 * a ^ 6 * Q⁻¹) * (480 * a * Q) := mul_le_mul hμ' hPQ hP0.le (by positivity)
      _ = 48 * 10 ^ 6 * a ^ 7 := by field_simp; ring
      _ ≤ 5 * 10 ^ 7 * a ^ 7 := by
          have : 0 ≤ a ^ 7 := by positivity
          nlinarith
  have hβA'b : |β₀ * A'| ≤ 11 / 5 := by rw [abs_le]; constructor <;> linarith
  have hex1 : 1 ≤ exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
  have ha7 : a ≤ a ^ 7 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha67 : a ^ 6 ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
  have h1x2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
  have hR0 : ∀ t, 0 ≤ t → 0 ≤ profR K K' ν β₀ t := fun t ht => (hRb t ht).1
  have hWnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ gw 1 t * ((1 + t) ^ 2 *
      (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t) := fun t ht => by
    have := gw_pos 1 t; have := hR0 t (le_of_lt ht); positivity
  have hWle' : ∫ t in Ioi 0, gw 1 t * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) *
      profR K K' ν β₀ t) ≤ CW * a ^ 6 * P := hWle
  constructor
  · -- the thermal gradient
    set maj := fun t => exp (x ^ 2 / 2) * ((11 / 5 * a + 22 / 5) * ((1 + t) ^ 4 * gw 1 t) +
      10202 * (gw 1 t * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t)))
      with hmaj
    have hmajI : IntegrableOn maj (Ioi 0) :=
      ((hM4i.const_mul _).add (hWI.const_mul _)).const_mul _
    have hmaj0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ maj t := fun t ht => by
      have h1 := hWnn t ht
      have := gw_pos 1 t
      have h2 : 0 ≤ (1 + t) ^ 4 := by have := le_of_lt (mem_Ioi.mp ht); positivity
      simp only [hmaj]; positivity
    have hint := tail_integral_bound (c := β₀ * exp (a * x ^ 2 / 2)) hx hDwI hmajI hmaj0
      (fun t ht => by
        have ht0 : 0 ≤ t := le_trans hx (le_of_lt ht)
        have hsh := exp_gw_shift (b := a) ha1 hx (le_of_lt ht)
        obtain ⟨-, hRd2⟩ := hRd t ht0
        obtain ⟨-, hR1⟩ := hRb t ht0
        have hRt := hR0 t ht0
        have hz := hζ t ht0
        have hg0 := gw_pos a t
        have hg1 := gw_pos 1 t
        have h1t : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
        have ht2 : t ^ 2 ≤ (1 + t) ^ 2 := pow_le_pow_left₀ ht0 (by linarith) 2
        have h24 : (1 + t) ^ 2 ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hz1 : 1 ≤ 1 + |innerC0 + P * (t - 1)| := by linarith [abs_nonneg (innerC0 + P * (t - 1))]
        have hin : |β₀ * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
            (2 * A' - deriv (fun β => profR K K' ν β t) β₀))| ≤
            (11 / 5 * a + 22 / 5) * (1 + t) ^ 4 +
              10202 * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t) := by
          have e : β₀ * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
              (2 * A' - deriv (fun β => profR K K' ν β t) β₀)) =
              -((β₀ * A') * (t ^ 2 / 2)) * (2 * a - profR K K' ν β₀ t) +
                (2 * (β₀ * A') - β₀ * deriv (fun β => profR K K' ν β t) β₀) := by ring
          rw [e]
          have hT1 : |-((β₀ * A') * (t ^ 2 / 2)) * (2 * a - profR K K' ν β₀ t)| ≤
              11 / 5 * (t ^ 2 / 2) * (2 * a + profR K K' ν β₀ t) := by
            rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)]
            apply mul_le_mul (mul_le_mul_of_nonneg_right hβA'b (by positivity)) _ (abs_nonneg _)
              (by positivity)
            rw [abs_le]; constructor <;> linarith
          have hT2 : |2 * (β₀ * A') - β₀ * deriv (fun β => profR K K' ν β t) β₀| ≤
              22 / 5 + 10200 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t := by
            calc _ ≤ |2 * (β₀ * A')| + |β₀ * deriv (fun β => profR K K' ν β t) β₀| :=
                  abs_sub _ _
              _ ≤ 22 / 5 + 10200 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t := by
                  rw [abs_mul, abs_two]
                  have := hRd2
                  linarith
          have hcomb := (abs_add_le _ _).trans (add_le_add hT1 hT2)
          refine hcomb.trans ?_
          have hRw : 0 ≤ (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t := by positivity
          have k1 : 11 / 5 * (t ^ 2 / 2) * (2 * a) ≤ 11 / 5 * a * (1 + t) ^ 4 := by nlinarith
          have k2 : 22 / 5 ≤ 22 / 5 * (1 + t) ^ 4 := by nlinarith
          have k3 : 11 / 5 * (t ^ 2 / 2) * profR K K' ν β₀ t ≤
              2 * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t) := by
            have : t ^ 2 * profR K K' ν β₀ t ≤
                (1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t := by
              have h5 : t ^ 2 ≤ (1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) := by nlinarith
              nlinarith
            nlinarith
          have k4 : 10200 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t ≤
              10200 * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t) := by
            nlinarith
          nlinarith
        calc |β₀ * exp (a * x ^ 2 / 2) * (gw a t * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
              (2 * A' - deriv (fun β => profR K K' ν β t) β₀)))|
            = exp (a * x ^ 2 / 2) * gw a t * |β₀ * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
              (2 * A' - deriv (fun β => profR K K' ν β t) β₀))| := by
              rw [show β₀ * exp (a * x ^ 2 / 2) * (gw a t * (-(A' * t ^ 2 / 2) *
                (2 * a - profR K K' ν β₀ t) + (2 * A' - deriv (fun β => profR K K' ν β t) β₀))) =
                exp (a * x ^ 2 / 2) * gw a t * (β₀ * (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
                  (2 * A' - deriv (fun β => profR K K' ν β t) β₀))) by ring, abs_mul,
                abs_of_pos (mul_pos (exp_pos _) hg0)]
          _ ≤ exp (x ^ 2 / 2) * gw 1 t * ((11 / 5 * a + 22 / 5) * (1 + t) ^ 4 +
              10202 * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t)) :=
              mul_le_mul hsh hin (abs_nonneg _) (by positivity)
          _ = maj t := by simp only [hmaj]; ring)
    have hmajint : ∫ t in Ioi 0, maj t ≤ exp (x ^ 2 / 2) * ((11 / 5 * a + 22 / 5) * M4 +
        10202 * (CW * a ^ 6 * P)) := by
      simp only [hmaj]
      rw [integral_const_mul, integral_add (hM4i.const_mul _) (hWI.const_mul _),
        integral_const_mul, integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have := mul_le_mul_of_nonneg_left hWle' (by norm_num : (0 : ℝ) ≤ 10202)
      linarith
    have hbd1 : |β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) x)| ≤
        66 * P * (1 + x) ^ 2 := by
      have hw1 : |x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x| ≤ 30 * P * (1 + x) + 2 := by
        have h1 := (hpt' x hx).2
        have h2 := abs_sub (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2) 2
        simp only [add_sub_cancel_right, abs_two] at h2
        linarith
      have e : β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) =
          (β₀ * A') * (x / 2) * (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x / 2)]
      calc |β₀ * A'| * (x / 2) * |x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x|
          ≤ 11 / 5 * ((1 + x) / 2) * (30 * P * (1 + x) + 2) :=
            mul_le_mul (mul_le_mul hβA'b (by linarith) (by positivity) (by norm_num)) hw1
              (abs_nonneg _) (by positivity)
        _ ≤ 66 * P * (1 + x) ^ 2 := by
            have hq1 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
            have hq2 : (1 + x) ^ 2 ≤ P * (1 + x) ^ 2 := le_mul_of_one_le_left (by positivity) hP1
            linarith
    have e : β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) x -
        exp (a * x ^ 2 / 2) * ∫ t in Ioi x, gw a t *
          (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
            (2 * A' - deriv (fun β => profR K K' ν β t) β₀))) =
        β₀ * (A' * x ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) -
          β₀ * exp (a * x ^ 2 / 2) * ∫ t in Ioi x, gw a t *
            (-(A' * t ^ 2 / 2) * (2 * a - profR K K' ν β₀ t) +
              (2 * A' - deriv (fun β => profR K K' ν β t) β₀)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine final_combine hx hP1 ha1 hM40 hCW hbd1 ((hint.trans hmajint).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have h0 : 0 ≤ a ^ 7 * P := by positivity
    have h1 : 11 / 5 * a + 22 / 5 ≤ 2 * 10 ^ 13 * a ^ 7 * P := by
      have : a ≤ a ^ 7 * P := le_trans ha7 (le_mul_of_one_le_right (by positivity) hP1)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hM40
    have h3 : 0 ≤ CW * a ^ 6 * P := by positivity
    linarith
  · -- the fuel gradient
    have hb1 : 1 ≤ a / ν := by rw [le_div_iff₀ hν0, one_mul]; linarith [hν.2]
    set majf := fun t => exp (x ^ 2 / 2) * (2 * 10 ^ 13 * a ^ 7 * P * ((1 + t) ^ 4 * gw 1 t) +
      10203 * (gw 1 t * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β₀ t)))
      with hmajf
    have hmajfI : IntegrableOn majf (Ioi 0) :=
      ((hM4i.const_mul _).add (hWI.const_mul _)).const_mul _
    have hmajf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ majf t := fun t ht => by
      have h1 := hWnn t ht
      have := gw_pos 1 t
      have h2 : 0 ≤ (1 + t) ^ 4 := by have := le_of_lt (mem_Ioi.mp ht); positivity
      simp only [hmajf]; positivity
    have hint := tail_integral_bound (c := β₀ * exp (a / ν * x ^ 2 / 2)) hx hDfI hmajfI hmajf0
      (fun t ht => by
        have ht0 : 0 ≤ t := le_trans hx (le_of_lt ht)
        have hsh := exp_gw_shift (b := a / ν) hb1 hx (le_of_lt ht)
        obtain ⟨-, hRd2⟩ := hRd t ht0
        obtain ⟨-, hFd2⟩ := hFd t ht0
        obtain ⟨hFt0, -⟩ := hFb t ht0
        have hFt : profF K K' ν β₀ t ≤ 4 * P * (1 + t) := hfenv t ht0
        have hz := hζ t ht0
        have hz1 : 1 ≤ 1 + |innerC0 + P * (t - 1)| := by
          linarith [abs_nonneg (innerC0 + P * (t - 1))]
        have hg0 := gw_pos (a / ν) t
        have hin := fuel_inner_bound hν0 hν2 hβA'b ht0 (hR0 t ht0) hRd2 hM1 hμ0 hFt0 hFt hFd2
          hz1 hz hP1 hμP
        refine (abs_pull (mul_pos (exp_pos _) hg0)).trans_le ?_
        refine (mul_le_mul hsh hin (abs_nonneg _) (mul_pos (exp_pos _) (gw_pos 1 t)).le).trans
          (le_of_eq ?_)
        simp only [hmajf]; ring)
    have hmajfint : ∫ t in Ioi 0, majf t ≤ exp (x ^ 2 / 2) * (2 * 10 ^ 13 * a ^ 7 * P * M4 +
        10203 * (CW * a ^ 6 * P)) := by
      simp only [hmajf]
      rw [integral_const_mul, integral_add (hM4i.const_mul _) (hWI.const_mul _),
        integral_const_mul, integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have := mul_le_mul_of_nonneg_left hWle' (by norm_num : (0 : ℝ) ≤ 10203)
      linarith
    have hbd1 : |β₀ * (A' / ν * x ^ 2 / 2 * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)| ≤
        66 * P * (1 + x) ^ 2 := by
      have hf1 := (hpt' x hx).1
      have e : β₀ * (A' / ν * x ^ 2 / 2 * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) =
          (β₀ * A') * (1 / ν) * (x / 2) * (x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) := by ring
      rw [e, abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hν0),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ x / 2)]
      calc |β₀ * A'| * (1 / ν) * (x / 2) * |x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x|
          ≤ 11 / 5 * 2 * ((1 + x) / 2) * (30 * P * (1 + x)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hβA'b hν2 (by positivity) (by norm_num))
              (by linarith) (by positivity) (by norm_num)) hf1 (abs_nonneg _) (by positivity)
        _ = 66 * P * (1 + x) ^ 2 := by ring
    rw [mul_sub, ← mul_assoc β₀ (exp (a / ν * x ^ 2 / 2))]
    refine (abs_sub _ _).trans ?_
    exact final_combine hx hP1 ha1 hM40 hCW hbd1 (hint.trans hmajfint)

/-- `(x u)²m_a ≤ K²(1 + x)⁶m_1` when `|u| ≤ K(1 + x)²e^{x²/2}` and `a ≥ 3`. -/
lemma sq_weight_bound {a x K u : ℝ} (ha : 3 ≤ a) (hx : 0 ≤ x) (_hK : 0 ≤ K)
    (hu : |u| ≤ K * ((1 + x) ^ 2 * exp (x ^ 2 / 2))) :
    (x * u) ^ 2 * gw a x ≤ K ^ 2 * ((1 + x) ^ 6 * gw 1 x) := by
  have h1 : |x * u| ≤ x * (K * ((1 + x) ^ 2 * exp (x ^ 2 / 2))) := by
    rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_left hu hx
  have h2 : (x * u) ^ 2 ≤ (x * (K * ((1 + x) ^ 2 * exp (x ^ 2 / 2)))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : exp (x ^ 2 / 2) ^ 2 * gw a x ≤ gw 1 x := by
    unfold gw
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
    nlinarith
  have h5 : x ^ 2 * (1 + x) ^ 4 ≤ (1 + x) ^ 6 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith : x ≤ 1 + x) 2)
      (by positivity : (0 : ℝ) ≤ (1 + x) ^ 4)
    calc x ^ 2 * (1 + x) ^ 4 ≤ (1 + x) ^ 2 * (1 + x) ^ 4 := this
      _ = (1 + x) ^ 6 := by ring
  calc (x * u) ^ 2 * gw a x ≤ (x * (K * ((1 + x) ^ 2 * exp (x ^ 2 / 2)))) ^ 2 * gw a x :=
        mul_le_mul_of_nonneg_right h2 (gw_pos a x).le
    _ = K ^ 2 * (x ^ 2 * (1 + x) ^ 4) * (exp (x ^ 2 / 2) ^ 2 * gw a x) := by ring
    _ ≤ K ^ 2 * (1 + x) ^ 6 * gw 1 x :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 (sq_nonneg K)) h4
          (by have := gw_pos a x; positivity) (by positivity)
    _ = K ^ 2 * ((1 + x) ^ 6 * gw 1 x) := by ring

/-- `(-x(u + c(-v)))² ≤ 2(xu)² + 2(xv)²` for `c² ≤ 1`. -/
lemma dg_sq_le {x u v c : ℝ} (hc : c ^ 2 ≤ 1) :
    (-x * (u + c * -v)) ^ 2 ≤ 2 * (x * u) ^ 2 + 2 * (x * v) ^ 2 := by
  have e : -x * (u + c * -v) = -(x * u) + c * (x * v) := by ring
  rw [e]
  have h1 : (-(x * u) + c * (x * v)) ^ 2 ≤ 2 * (x * u) ^ 2 + 2 * (c * (x * v)) ^ 2 := by
    nlinarith [sq_nonneg (x * u + c * (x * v))]
  have h2 : (c * (x * v)) ^ 2 ≤ (x * v) ^ 2 := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg (x * v))
    linarith
  linarith

set_option maxHeartbeats 16000000 in
/-- The assembly of (H7) from the pointwise bounds of `β∂_βf'`, `β∂_βw'` and the dilation bound. -/
lemma H7_assemble {a P C₀ CD M6 β₀ c : ℝ} {Df Dw d1 d2 g1 g2 : ℝ → ℝ}
    (ha : 3 ≤ a) (hP : 0 ≤ P) (hC₀ : 0 ≤ C₀) (hCD : 0 ≤ CD) (_hM6 : 0 ≤ M6)
    (hM6i : IntegrableOn (fun x : ℝ => (1 + x) ^ 6 * gw 1 x) (Ioi 0))
    (hM6e : ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x = M6)
    (hpw : ∀ x, 0 ≤ x → |β₀ * Df x| ≤ C₀ * a ^ 7 * P * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) ∧
      |β₀ * Dw x| ≤ C₀ * a ^ 7 * P * ((1 + x) ^ 2 * exp (x ^ 2 / 2)))
    (hDfm : AEStronglyMeasurable Df (volume.restrict (Ioi 0)))
    (hDwm : AEStronglyMeasurable Dw (volume.restrict (Ioi 0)))
    (hDFI : IntegrableOn (fun x => ((x * d1 x) ^ 2 + (x * d2 x) ^ 2) * gw a x) (Ioi 0))
    (hDFle : √(∫ x in Ioi 0, ((x * d1 x) ^ 2 + (x * d2 x) ^ 2) * gw a x) ≤ CD * a ^ 7 * P)
    (hg : ∀ x, 0 < x → g1 x = β₀ * Df x + c * -(d1 x) ∧ g2 x = β₀ * Dw x + c * -(d2 x))
    (hg1m : Measurable g1) (hg2m : Measurable g2) (hc2 : c ^ 2 ≤ 1) :
    (∀ x ∈ Icc (0 : ℝ) 3, |x * (β₀ * Df x)| + |x * (β₀ * Dw x)| ≤
        96 * exp (9 / 2) * C₀ * a ^ 7 * P) ∧
    IntegrableOn (fun x => ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x) (Ioi 0) ∧
    √(∫ x in Ioi 0, ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x) ≤
      C₀ * √(2 * M6) * a ^ 7 * P ∧
    IntegrableOn (fun x => ((-x * g1 x) ^ 2 + (-x * g2 x) ^ 2) * gw a x) (Ioi 0) ∧
    √(∫ x in Ioi 0, ((-x * g1 x) ^ 2 + (-x * g2 x) ^ 2) * gw a x) ≤
      2 * (C₀ * √(2 * M6) + CD) * a ^ 7 * P := by
  have ha0 : 0 ≤ a := by linarith
  have hK0 : 0 ≤ C₀ * a ^ 7 * P := by positivity
  -- the values on `[0, 3]`
  have hA : ∀ x ∈ Icc (0 : ℝ) 3, |x * (β₀ * Df x)| + |x * (β₀ * Dw x)| ≤
      96 * exp (9 / 2) * C₀ * a ^ 7 * P := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpw x hx.1
    have hq : (1 + x) ^ 2 * exp (x ^ 2 / 2) ≤ 16 * exp (9 / 2) := by
      have h3 : (1 + x) ^ 2 ≤ 16 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : (0 : ℝ) ≤ x + 5)]
      have h4 : exp (x ^ 2 / 2) ≤ exp (9 / 2) := by
        apply exp_le_exp.mpr
        nlinarith [mul_le_mul hx.2 hx.2 hx.1 (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul h3 h4 (exp_pos _).le (by norm_num)
    have hb : ∀ u : ℝ, |u| ≤ C₀ * a ^ 7 * P * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) →
        |x * u| ≤ 48 * exp (9 / 2) * C₀ * a ^ 7 * P := by
      intro u hu
      rw [abs_mul, abs_of_nonneg hx.1]
      calc x * |u| ≤ 3 * (C₀ * a ^ 7 * P * (16 * exp (9 / 2))) :=
            mul_le_mul hx.2 (hu.trans (mul_le_mul_of_nonneg_left hq hK0)) (abs_nonneg _)
              (by norm_num)
        _ = 48 * exp (9 / 2) * C₀ * a ^ 7 * P := by ring
    have h5 := hb _ h1
    have h6 := hb _ h2
    linarith
  -- `Ḟ_a` in `X²`
  have hwb : ∀ x, 0 < x → ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x ≤
      2 * (C₀ * a ^ 7 * P) ^ 2 * ((1 + x) ^ 6 * gw 1 x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpw x hx.le
    have e1 := sq_weight_bound ha hx.le hK0 h1
    have e2 := sq_weight_bound ha hx.le hK0 h2
    have e : ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x =
        (x * (β₀ * Df x)) ^ 2 * gw a x + (x * (β₀ * Dw x)) ^ 2 * gw a x := by ring
    rw [e]; linarith
  have hFm : AEStronglyMeasurable
      (fun x => ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x)
      (volume.restrict (Ioi 0)) :=
    (((continuous_id.aestronglyMeasurable.mul (hDfm.const_mul β₀)).pow 2).add
      ((continuous_id.aestronglyMeasurable.mul (hDwm.const_mul β₀)).pow 2)).mul
        (continuous_gw a).aestronglyMeasurable
  have hFI : IntegrableOn (fun x => ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x)
      (Ioi 0) := by
    refine Integrable.mono' (hM6i.const_mul (2 * (C₀ * a ^ 7 * P) ^ 2)) hFm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (by have := gw_pos a x; positivity)]
    exact hwb x hx
  have hFint : ∫ x in Ioi 0, ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x ≤
      (C₀ * a ^ 7 * P) ^ 2 * (2 * M6) := by
    calc _ ≤ ∫ x in Ioi 0, 2 * (C₀ * a ^ 7 * P) ^ 2 * ((1 + x) ^ 6 * gw 1 x) :=
          setIntegral_mono_on hFI (hM6i.const_mul _) measurableSet_Ioi hwb
      _ = (C₀ * a ^ 7 * P) ^ 2 * (2 * M6) := by rw [integral_const_mul, hM6e]; ring
  have hFsq : √(∫ x in Ioi 0, ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x) ≤
      C₀ * √(2 * M6) * a ^ 7 * P := by
    calc _ ≤ √((C₀ * a ^ 7 * P) ^ 2 * (2 * M6)) := Real.sqrt_le_sqrt hFint
      _ = C₀ * a ^ 7 * P * √(2 * M6) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
      _ = C₀ * √(2 * M6) * a ^ 7 * P := by ring
  -- `DG` in `X²`
  have hgb : ∀ x, 0 < x → ((-x * g1 x) ^ 2 + (-x * g2 x) ^ 2) * gw a x ≤
      2 * (((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x) +
        2 * (((x * d1 x) ^ 2 + (x * d2 x) ^ 2) * gw a x) := by
    intro x hx
    obtain ⟨e1, e2⟩ := hg x hx
    rw [e1, e2]
    have h1 := dg_sq_le (x := x) (u := β₀ * Df x) (v := d1 x) hc2
    have h2 := dg_sq_le (x := x) (u := β₀ * Dw x) (v := d2 x) hc2
    have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (gw_pos a x).le
    linarith
  have hDm : AEStronglyMeasurable (fun x => ((-x * g1 x) ^ 2 + (-x * g2 x) ^ 2) * gw a x)
      (volume.restrict (Ioi 0)) := by
    have h3 : Measurable (gw a) := (continuous_gw a).measurable
    have : Measurable (fun x => ((-x * g1 x) ^ 2 + (-x * g2 x) ^ 2) * gw a x) := by fun_prop
    exact this.aestronglyMeasurable
  have hBI : IntegrableOn (fun x => 2 * (((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x) +
      2 * (((x * d1 x) ^ 2 + (x * d2 x) ^ 2) * gw a x)) (Ioi 0) :=
    (hFI.const_mul 2).add (hDFI.const_mul 2)
  have hGI : IntegrableOn (fun x => ((-x * g1 x) ^ 2 + (-x * g2 x) ^ 2) * gw a x) (Ioi 0) := by
    refine Integrable.mono' hBI hDm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (by have := gw_pos a x; positivity)]
    exact hgb x hx
  have hX : ∫ x in Ioi 0, ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x ≤
      (C₀ * √(2 * M6) * a ^ 7 * P) ^ 2 := by
    have h0 : 0 ≤ ∫ x in Ioi 0, ((x * (β₀ * Df x)) ^ 2 + (x * (β₀ * Dw x)) ^ 2) * gw a x :=
      setIntegral_nonneg measurableSet_Ioi (fun x _ => by have := gw_pos a x; positivity)
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hFsq 2
  have hY : ∫ x in Ioi 0, ((x * d1 x) ^ 2 + (x * d2 x) ^ 2) * gw a x ≤ (CD * a ^ 7 * P) ^ 2 := by
    have h0 : 0 ≤ ∫ x in Ioi 0, ((x * d1 x) ^ 2 + (x * d2 x) ^ 2) * gw a x :=
      setIntegral_nonneg measurableSet_Ioi (fun x _ => by have := gw_pos a x; positivity)
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hDFle 2
  have hGint : ∫ x in Ioi 0, ((-x * g1 x) ^ 2 + (-x * g2 x) ^ 2) * gw a x ≤
      2 * (C₀ * √(2 * M6) * a ^ 7 * P) ^ 2 + 2 * (CD * a ^ 7 * P) ^ 2 := by
    have h1 := setIntegral_mono_on hGI hBI measurableSet_Ioi hgb
    rw [integral_add (hFI.const_mul 2) (hDFI.const_mul 2), integral_const_mul,
      integral_const_mul] at h1
    linarith
  have hS0 : 0 ≤ C₀ * √(2 * M6) * a ^ 7 * P := by positivity
  have hS1 : 0 ≤ CD * a ^ 7 * P := by positivity
  refine ⟨hA, hFI, hFsq, hGI, ?_⟩
  calc √(∫ x in Ioi 0, ((-x * g1 x) ^ 2 + (-x * g2 x) ^ 2) * gw a x)
      ≤ √((2 * (C₀ * √(2 * M6) + CD) * a ^ 7 * P) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have e : (2 * (C₀ * √(2 * M6) + CD) * a ^ 7 * P) ^ 2 =
            4 * (C₀ * √(2 * M6) * a ^ 7 * P + CD * a ^ 7 * P) ^ 2 := by ring
        rw [e]
        nlinarith [mul_nonneg hS0 hS1]
    _ = 2 * (C₀ * √(2 * M6) + CD) * a ^ 7 * P := Real.sqrt_sq (by positivity)

set_option maxHeartbeats 80000000 in
/-- **(H7) for the constructed family.** With `Ḟ_a = β∂_βF_a = (-xβ∂_βf', -xβ∂_βw')` (at fixed
`x`), `G = Ṡ + (ȧ/2a)F_a` (`Ṡ = (β∂_βf, β∂_βw)`, `ȧ = β∂_βa`) and `D = -x∂_x`:
`sup_{[0,3]}|Ḟ_a| ≤ C a⁷ P` (hence `≤ N(a)P²`), `‖Ḟ_a‖_{X²} ≤ C a⁷ P` and `‖DG‖_{X²} ≤ C a⁷ P`,
the norms being those of `L²((0, ∞), e^{-ax²/2}dx)²` (with the integrability of the integrands). -/
theorem H7_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 3,
        |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| +
          |x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)| ≤
        C * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀)) ∧
      IntegrableOn (fun x =>
        ((x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2 +
          (x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2) *
          gw (famA K K' ν β₀) x) (Ioi 0) ∧
      √(∫ x in Ioi 0,
        ((x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2 +
          (x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2) *
          gw (famA K K' ν β₀) x) ≤ C * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) ∧
      IntegrableOn (fun x =>
        ((-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
            β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
              -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)) x) ^ 2 +
          (-x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
            β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
              (-(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2)) x) ^ 2) *
          gw (famA K K' ν β₀) x) (Ioi 0) ∧
      √(∫ x in Ioi 0,
        ((-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
            β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
              -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)) x) ^ 2 +
          (-x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
            β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
              (-(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2)) x) ^ 2) *
          gw (famA K K' ν β₀) x) ≤ C * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) := by
  have hM6i : IntegrableOn (fun x : ℝ => (1 + x) ^ 6 * gw 1 x) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := 6) (b := 1) (by norm_num) (by norm_num)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    have e : (1 + x) ^ (6 : ℝ) = (1 + x) ^ (6 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    simp only [e]
  set M6 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x with hM6
  have hM60 : 0 ≤ M6 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 6) (gw_pos 1 x).le
  obtain ⟨C₀, hC₀, βw, hβw, hpw⟩ := fadot_pointwise hF
  obtain ⟨CD, hCD, βD, hDF⟩ := DFa_family hF
  obtain ⟨βx, hβx, hfx⟩ := fuel_dot_xderiv hF
  obtain ⟨βt, hβt, htx⟩ := thermal_dot_xderiv hF
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set β₁ := max (max (max βw βD) (max βx βt)) (max (max βp βZ) (max βA 1)) with hβ₁def
  have hm1 := le_max_left (max (max βw βD) (max βx βt)) (max (max βp βZ) (max βA 1))
  have hm2 := le_max_right (max (max βw βD) (max βx βt)) (max (max βp βZ) (max βA 1))
  have h1w : βw ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have h1D : βD ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have h1x : βx ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have h1t : βt ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have h1p : βp ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2
  have h1Z : βZ ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2
  have h1A : βA ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2
  have h11 : 1 ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2
  have hn1 : 0 ≤ 96 * exp (9 / 2) * C₀ := by positivity
  have hn2 : 0 ≤ C₀ * √(2 * M6) := by positivity
  refine ⟨96 * exp (9 / 2) * C₀ + C₀ * √(2 * M6) + 2 * (C₀ * √(2 * M6) + CD), by positivity,
    β₁, by linarith, fun β₀ hβ₀ ν hν => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β₀ (by linarith) ν hν
  have F := hA β₀ (by linarith) ν hν _ hy hy0
  obtain ⟨ha5, -, -, hA1, hA2, -, -, -, -, -, -, -, -, hP0, -, -, -, -, -⟩ := hP β₀ (by linarith) ν hν
  obtain ⟨hDFI, hDFle⟩ := hDF β₀ (by linarith) ν hν
  have hDFI' : IntegrableOn (fun x =>
      ((x * (fun x => deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x) x) ^ 2 +
        (x * (fun x => deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x) x) ^ 2) *
          gw (famA K K' ν β₀) x) (Ioi 0) := hDFI
  have hDFle' : √(∫ x in Ioi 0,
      ((x * (fun x => deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x) x) ^ 2 +
        (x * (fun x => deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x) x) ^ 2) *
          gw (famA K K' ν β₀) x) ≤ CD * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) := hDFle
  have ha3 : 3 ≤ famA K K' ν β₀ := by linarith
  have ha0 : 0 ≤ famA K K' ν β₀ := by linarith
  -- the weight of the dilation term
  set c := β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) with hcdef
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by positivity)
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one (by positivity)]; linarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  -- measurability of the parameter derivatives (they are spatial derivatives)
  have hDfm : AEStronglyMeasurable
      (fun x => deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀) (volume.restrict (Ioi 0)) := by
    refine (measurable_deriv (fun x => deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀)
      ).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hfx β₀ (by linarith) ν hν x hx).deriv
  have hDwm : AEStronglyMeasurable
      (fun x => deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀) (volume.restrict (Ioi 0)) := by
    refine (measurable_deriv (fun x => deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀)
      ).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (htx β₀ (by linarith) ν hν x hx).deriv
  -- the derivative of `G`
  have hg : ∀ x, 0 < x →
      deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          c * -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)) x =
        β₀ * (fun x => deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀) x +
          c * -((fun x => deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x) x) ∧
      deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
          c * (-(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2)) x =
        β₀ * (fun x => deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀) x +
          c * -((fun x => deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x) x) := by
    intro x hx
    have hode := F.ode x hx.le
    have hxf : HasDerivAt (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t)
        (deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x) x :=
      ((hasDerivAt_id' x).mul hode.2.1).differentiableAt.hasDerivAt
    have hxw : HasDerivAt (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t)
        (deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x) x := by
      rw [deriv_add_const]
      exact ((hasDerivAt_id' x).mul hode.2.2.2).differentiableAt.hasDerivAt
    exact ⟨((((hfx β₀ (by linarith) ν hν x hx).const_mul β₀).add (hxf.neg.const_mul c))).deriv,
      ((((htx β₀ (by linarith) ν hν x hx).const_mul β₀).add
        ((hxw.neg.sub_const 2).const_mul c))).deriv⟩
  have hpw' : ∀ x, 0 ≤ x →
      |β₀ * (fun x => deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀) x| ≤
        C₀ * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) ∧
      |β₀ * (fun x => deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀) x| ≤
        C₀ * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) * ((1 + x) ^ 2 * exp (x ^ 2 / 2)) :=
    fun x hx => ⟨(hpw β₀ (by linarith) ν hν x hx).2, (hpw β₀ (by linarith) ν hν x hx).1⟩
  obtain ⟨hHA, hHB, hHC, hHD, hHE⟩ := H7_assemble ha3 hP0.le hC₀ hCD hM60 hM6i hM6.symm hpw' hDfm
    hDwm hDFI' hDFle' hg (measurable_deriv _) (measurable_deriv _) hc2
  have hw : ∀ c₁ : ℝ, c₁ ≤ 96 * exp (9 / 2) * C₀ + C₀ * √(2 * M6) + 2 * (C₀ * √(2 * M6) + CD) →
      c₁ * famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) ≤
        (96 * exp (9 / 2) * C₀ + C₀ * √(2 * M6) + 2 * (C₀ * √(2 * M6) + CD)) *
          famA K K' ν β₀ ^ 7 * Pstar (famA K K' ν β₀) := fun c₁ h =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg ha0 7)) hP0.le
  refine ⟨fun x hx => (hHA x hx).trans (hw _ (by linarith)), hHB, hHC.trans (hw _ (by linarith)),
    hHD, hHE.trans (hw _ (by linarith))⟩

end ThermoBlowup
