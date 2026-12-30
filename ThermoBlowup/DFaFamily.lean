/-
# The bound `‖DF_a‖_{X²} ≤ N(a)P` of (H7) for the constructed family

(H7) assumes `‖DF_a‖_{X²} ≤ N(a)P` for the geometric column `F_a = (Df, Dw - 2)`, `D = x∂_x`
(up to sign). By the profile equations (`geompairv4:variation`)
`D(xf') = (1 + ax²/ν)xf' + ν⁻¹x²(E - μ)f`, `D(xw' + 2) = (1 + ax²)(xw' + 2) - 2 - ν⁻¹x²Ef`, so
`|DF_a|² ≤ 3(1 + 2ax²)²|F_a|² + 12x⁴μ²f² + 24x⁴(Ef)² + 12`. The first, second and fourth terms are
bounded by `N(a)P²(1 + x)⁸e^{-x²/2}` (`|F_a| ≤ 30P(1 + x)`, `f ≤ 4P(1 + x)`, `μP ≤ N(a)`). For the
reaction term, `x⁴(Ef)²m ≤ S·Ef` with `S = sup x⁴Efm ≤ N(a)P`: on the cold interval `[0, x_c]`
(H4) gives `Ef ≤ CP^{-7}`; on `[x_c, 2]`, `E ≤ P²/2`, `f ≤ N(a)` ((H2) on the strip, (H3) beyond)
and `m ≤ m(x_c) ≤ N(a)/P`; beyond `2`, (H3) gives `Ef ≤ 1`. Finally `∫Ef ≤ 2P` (the reaction mass,
`mom_mass_bound`).
-/
import ThermoBlowup.FanormFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `D(xf') = x(f' + xf'')` with `f''` from the fuel equation. -/
lemma deriv_xfp {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} {x : ℝ} (h : PhysODE a μ ν f f' w w' x) :
    deriv (fun t => t * f' t) x = f' x + x * ((a * x * f' x - (μ - exp (w x)) * f x) / ν) := by
  rw [((hasDerivAt_id' x).fun_mul h.2.1).deriv]; ring

/-- `D(xw' + 2) = x(w' + xw'')` with `w''` from the thermal equation. -/
lemma deriv_xwp {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} {x : ℝ} (h : PhysODE a μ ν f f' w w' x) :
    deriv (fun t => t * w' t + 2) x =
      w' x + x * (a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a) := by
  rw [(((hasDerivAt_id' x).fun_mul h.2.2.2).add_const 2).deriv]; ring

/-- The pointwise algebra of `|DF_a|²`. -/
lemma DFa_pointwise {a ν x μ f fp wp E : ℝ} (ha : 0 ≤ a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    (x * (fp + x * ((a * x * fp - (μ - E) * f) / ν))) ^ 2 +
      (x * (wp + x * (a * x * wp - 1 / ν * E * f + 2 * a))) ^ 2 ≤
    3 * ((1 + 2 * a * x ^ 2) ^ 2 * (x * fp) ^ 2) + 3 * ((1 + 2 * a * x ^ 2) ^ 2 * (x * wp + 2) ^ 2)
      + 12 * (x ^ 4 * μ ^ 2 * f ^ 2) + 24 * (x ^ 4 * (E * f) ^ 2) + 12 := by
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / ν := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by rw [hk, le_div_iff₀ hν0]; linarith [hν.2]
  have hk2 : k ≤ 2 := by rw [hk, div_le_iff₀ hν0]; linarith [hν.1]
  have hkν : k * ν = 1 := by rw [hk]; field_simp
  have e1 : x * (fp + x * ((a * x * fp - (μ - E) * f) / ν)) =
      (1 + a * x ^ 2 * k) * (x * fp) - x ^ 2 * k * μ * f + x ^ 2 * k * (E * f) := by
    have : 1 / ν = k := hk.symm
    rw [div_eq_mul_one_div _ ν, this]; ring
  have e2 : x * (wp + x * (a * x * wp - 1 / ν * E * f + 2 * a)) =
      (1 + a * x ^ 2) * (x * wp + 2) - 2 - x ^ 2 * k * (E * f) := by
    rw [← hk]; ring
  rw [e1, e2]
  have s1 : ∀ p q r : ℝ, (p - q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun p q r => by
    nlinarith [sq_nonneg (p + q), sq_nonneg (q + r), sq_nonneg (p - r)]
  have s2 : ∀ p r : ℝ, (p - 2 - r) ^ 2 ≤ 3 * (p ^ 2 + 4 + r ^ 2) := fun p r => by
    nlinarith [sq_nonneg (p + 2), sq_nonneg (2 - r), sq_nonneg (p + r)]
  have hx2 : 0 ≤ a * x ^ 2 := by positivity
  have hA : ((1 + a * x ^ 2 * k) * (x * fp)) ^ 2 ≤ (1 + 2 * a * x ^ 2) ^ 2 * (x * fp) ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h0 : 0 ≤ 1 + a * x ^ 2 * k := by positivity
    apply pow_le_pow_left₀ h0
    have : a * x ^ 2 * k ≤ a * x ^ 2 * 2 := mul_le_mul_of_nonneg_left hk2 hx2
    linarith
  have hk4 : k ^ 2 ≤ 4 := by nlinarith
  have hB : (x ^ 2 * k * μ * f) ^ 2 ≤ 4 * (x ^ 4 * μ ^ 2 * f ^ 2) := by
    have e : (x ^ 2 * k * μ * f) ^ 2 = k ^ 2 * (x ^ 4 * μ ^ 2 * f ^ 2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hk4 (by positivity)
  have hC : (x ^ 2 * k * (E * f)) ^ 2 ≤ 4 * (x ^ 4 * (E * f) ^ 2) := by
    have e : (x ^ 2 * k * (E * f)) ^ 2 = k ^ 2 * (x ^ 4 * (E * f) ^ 2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hk4 (by positivity)
  have hD : ((1 + a * x ^ 2) * (x * wp + 2)) ^ 2 ≤ (1 + 2 * a * x ^ 2) ^ 2 * (x * wp + 2) ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have h1 := s1 ((1 + a * x ^ 2 * k) * (x * fp)) (x ^ 2 * k * μ * f) (x ^ 2 * k * (E * f))
  have h2 := s2 ((1 + a * x ^ 2) * (x * wp + 2)) (x ^ 2 * k * (E * f))
  linarith

/-- `(1 + 2ax²)² ≤ 9a²(1 + x)⁴` for `a ≥ 1`, `x ≥ 0`. -/
lemma weight_sq_le {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    (1 + 2 * a * x ^ 2) ^ 2 ≤ 9 * a ^ 2 * (1 + x) ^ 4 := by
  have hax : 0 ≤ a * x := by nlinarith
  have hax2 : 0 ≤ a * x ^ 2 := by positivity
  have h : 1 + 2 * a * x ^ 2 ≤ 3 * a * (1 + x) ^ 2 := by nlinarith
  have h0 : 0 ≤ 1 + 2 * a * x ^ 2 := by positivity
  calc (1 + 2 * a * x ^ 2) ^ 2 ≤ (3 * a * (1 + x) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 9 * a ^ 2 * (1 + x) ^ 4 := by ring

/-- `x⁴e^{-ax²/2} ≤ 1` for `a ≥ 8`. -/
lemma pow4_gw_le {a x : ℝ} (ha : 8 ≤ a) : x ^ 4 * gw a x ≤ 1 := by
  unfold gw
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * x ^ 2 / 2 by positivity)
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have ha2 : 64 ≤ a ^ 2 := by nlinarith
  have h3 : x ^ 4 ≤ (a * x ^ 2 / 2) ^ 2 / 2 := by
    have e : (a * x ^ 2 / 2) ^ 2 / 2 = a ^ 2 / 8 * x ^ 4 := by ring
    rw [e]; nlinarith
  have h2 : x ^ 4 ≤ exp (a * x ^ 2 / 2) := by
    have : 0 ≤ a * x ^ 2 / 2 := by positivity
    linarith
  have e : exp (-(a * x ^ 2) / 2) = (exp (a * x ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact h2

/-- The pointwise majorant of `|DF_a|²m`. -/
lemma DFa_majorant {a ν P x μ f fp wp E m m1 S : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hx : 0 ≤ x)
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hfp : |x * fp| ≤ 30 * P * (1 + x)) (hwp : |x * wp + 2| ≤ 30 * P * (1 + x))
    (hf0 : 0 ≤ f) (hf : f ≤ 4 * P * (1 + x)) (hμ0 : 0 ≤ μ) (hμP : μ * P ≤ 5 * 10 ^ 7 * a ^ 7)
    (hm0 : 0 ≤ m) (hm : m ≤ m1) (hE0 : 0 ≤ E) (hS : x ^ 4 * (E * f) * m ≤ S) :
    ((x * (fp + x * ((a * x * fp - (μ - E) * f) / ν))) ^ 2 +
      (x * (wp + x * (a * x * wp - 1 / ν * E * f + 2 * a))) ^ 2) * m ≤
    5 * 10 ^ 17 * a ^ 14 * P ^ 2 * ((1 + x) ^ 8 * m1) + 24 * S * (E * f) := by
  have hD := DFa_pointwise (x := x) (μ := μ) (f := f) (fp := fp) (wp := wp) (E := E)
    (by linarith : (0 : ℝ) ≤ a) hν
  have hW := weight_sq_le ha hx
  have h1x : 1 ≤ 1 + x := by linarith
  have hu2 : (x * fp) ^ 2 ≤ (30 * P * (1 + x)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hfp 2
  have hv2 : (x * wp + 2) ^ 2 ≤ (30 * P * (1 + x)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwp 2
  have hX4 : 0 ≤ (1 + x) ^ 4 := by positivity
  have hT1 : (1 + 2 * a * x ^ 2) ^ 2 * (x * fp) ^ 2 ≤ 8100 * (a ^ 2 * P ^ 2 * (1 + x) ^ 6) := by
    calc (1 + 2 * a * x ^ 2) ^ 2 * (x * fp) ^ 2
        ≤ (9 * a ^ 2 * (1 + x) ^ 4) * (30 * P * (1 + x)) ^ 2 :=
          mul_le_mul hW hu2 (sq_nonneg _) (by positivity)
      _ = 8100 * (a ^ 2 * P ^ 2 * (1 + x) ^ 6) := by ring
  have hT2 : (1 + 2 * a * x ^ 2) ^ 2 * (x * wp + 2) ^ 2 ≤
      8100 * (a ^ 2 * P ^ 2 * (1 + x) ^ 6) := by
    calc (1 + 2 * a * x ^ 2) ^ 2 * (x * wp + 2) ^ 2
        ≤ (9 * a ^ 2 * (1 + x) ^ 4) * (30 * P * (1 + x)) ^ 2 :=
          mul_le_mul hW hv2 (sq_nonneg _) (by positivity)
      _ = 8100 * (a ^ 2 * P ^ 2 * (1 + x) ^ 6) := by ring
  have hμf : μ * f ≤ 2 * 10 ^ 8 * a ^ 7 * (1 + x) := by
    calc μ * f ≤ μ * (4 * P * (1 + x)) := mul_le_mul_of_nonneg_left hf hμ0
      _ = 4 * (1 + x) * (μ * P) := by ring
      _ ≤ 4 * (1 + x) * (5 * 10 ^ 7 * a ^ 7) := mul_le_mul_of_nonneg_left hμP (by positivity)
      _ = 2 * 10 ^ 8 * a ^ 7 * (1 + x) := by ring
  have hμf0 : 0 ≤ μ * f := mul_nonneg hμ0 hf0
  have hx4 : x ^ 4 ≤ (1 + x) ^ 4 := pow_le_pow_left₀ hx (by linarith) 4
  have hT3 : x ^ 4 * μ ^ 2 * f ^ 2 ≤ 4 * 10 ^ 16 * (a ^ 14 * (1 + x) ^ 6) := by
    have h1 : (μ * f) ^ 2 ≤ (2 * 10 ^ 8 * a ^ 7 * (1 + x)) ^ 2 := pow_le_pow_left₀ hμf0 hμf 2
    calc x ^ 4 * μ ^ 2 * f ^ 2 = x ^ 4 * (μ * f) ^ 2 := by ring
      _ ≤ (1 + x) ^ 4 * (2 * 10 ^ 8 * a ^ 7 * (1 + x)) ^ 2 :=
          mul_le_mul hx4 h1 (sq_nonneg _) hX4
      _ = 4 * 10 ^ 16 * (a ^ 14 * (1 + x) ^ 6) := by ring
  have ha2 : a ^ 2 ≤ a ^ 14 := pow_le_pow_right₀ ha (by norm_num)
  have ha14 : 1 ≤ a ^ 14 := one_le_pow₀ ha
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hX6 : (1 + x) ^ 6 ≤ (1 + x) ^ 8 := pow_le_pow_right₀ h1x (by norm_num)
  have hX8 : 1 ≤ (1 + x) ^ 8 := one_le_pow₀ h1x
  have hX60 : 0 ≤ (1 + x) ^ 6 := by positivity
  have hA : a ^ 2 * P ^ 2 * (1 + x) ^ 6 ≤ a ^ 14 * P ^ 2 * (1 + x) ^ 8 :=
    mul_le_mul (mul_le_mul_of_nonneg_right ha2 (by positivity)) hX6 hX60 (by positivity)
  have hB : a ^ 14 * (1 + x) ^ 6 ≤ a ^ 14 * P ^ 2 * (1 + x) ^ 8 := by
    have h1 : a ^ 14 * (1 + x) ^ 6 ≤ a ^ 14 * (1 + x) ^ 8 :=
      mul_le_mul_of_nonneg_left hX6 (by positivity)
    have h2 : a ^ 14 * (1 + x) ^ 8 ≤ a ^ 14 * P ^ 2 * (1 + x) ^ 8 := by
      have h3 : 0 ≤ a ^ 14 * (1 + x) ^ 8 := by positivity
      nlinarith
    linarith
  have hC : (1 : ℝ) ≤ a ^ 14 * P ^ 2 * (1 + x) ^ 8 := by
    have h1 : 1 ≤ a ^ 14 * P ^ 2 := one_le_mul_of_one_le_of_one_le ha14 hP2
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (a ^ 14 * P ^ 2) * (1 + x) ^ 8 := mul_le_mul h1 hX8 zero_le_one (by positivity)
  have hpoly : 3 * ((1 + 2 * a * x ^ 2) ^ 2 * (x * fp) ^ 2) +
      3 * ((1 + 2 * a * x ^ 2) ^ 2 * (x * wp + 2) ^ 2) + 12 * (x ^ 4 * μ ^ 2 * f ^ 2) + 12 ≤
      5 * 10 ^ 17 * (a ^ 14 * P ^ 2 * (1 + x) ^ 8) := by
    linarith
  have hEf0 : 0 ≤ E * f := mul_nonneg hE0 hf0
  have hreact : 24 * (x ^ 4 * (E * f) ^ 2) * m ≤ 24 * S * (E * f) := by
    have e : 24 * (x ^ 4 * (E * f) ^ 2) * m = 24 * (E * f) * (x ^ 4 * (E * f) * m) := by ring
    rw [e]
    calc 24 * (E * f) * (x ^ 4 * (E * f) * m) ≤ 24 * (E * f) * S :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 24 * S * (E * f) := by ring
  have hQ0 : 0 ≤ 5 * 10 ^ 17 * (a ^ 14 * P ^ 2 * (1 + x) ^ 8) := by positivity
  calc ((x * (fp + x * ((a * x * fp - (μ - E) * f) / ν))) ^ 2 +
        (x * (wp + x * (a * x * wp - 1 / ν * E * f + 2 * a))) ^ 2) * m
      ≤ (3 * ((1 + 2 * a * x ^ 2) ^ 2 * (x * fp) ^ 2) +
          3 * ((1 + 2 * a * x ^ 2) ^ 2 * (x * wp + 2) ^ 2) + 12 * (x ^ 4 * μ ^ 2 * f ^ 2) +
          24 * (x ^ 4 * (E * f) ^ 2) + 12) * m :=
        mul_le_mul_of_nonneg_right hD hm0
    _ = (3 * ((1 + 2 * a * x ^ 2) ^ 2 * (x * fp) ^ 2) +
          3 * ((1 + 2 * a * x ^ 2) ^ 2 * (x * wp + 2) ^ 2) + 12 * (x ^ 4 * μ ^ 2 * f ^ 2) + 12) * m +
          24 * (x ^ 4 * (E * f) ^ 2) * m := by ring
    _ ≤ (5 * 10 ^ 17 * (a ^ 14 * P ^ 2 * (1 + x) ^ 8)) * m1 + 24 * S * (E * f) :=
        add_le_add (mul_le_mul hpoly hm hm0 hQ0) hreact
    _ = 5 * 10 ^ 17 * a ^ 14 * P ^ 2 * ((1 + x) ^ 8 * m1) + 24 * S * (E * f) := by ring

set_option maxHeartbeats 40000000 in
/-- **The dilation bound of (H7) for the constructed family**: `‖DF_a‖_{X²} ≤ C a⁷ P`, where
`DF_a = (x(xf')', x(xw' + 2)')` and `‖·‖²_{X²} = ∫_0^∞|·|²e^{-ax²/2}`. -/
theorem DFa_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      IntegrableOn (fun x => ((x * deriv (fun t => t * asmF' K K' β ν (mZero K K' β ν) t) x) ^ 2 +
        (x * deriv (fun t => t * asmW' K K' β ν (mZero K K' β ν) t + 2) x) ^ 2) *
          gw (mZero K K' β ν).2.2.2.1 x) (Ioi 0) ∧
      √(∫ x in Ioi 0, ((x * deriv (fun t => t * asmF' K K' β ν (mZero K K' β ν) t) x) ^ 2 +
        (x * deriv (fun t => t * asmW' K K' β ν (mZero K K' β ν) t + 2) x) ^ 2) *
          gw (mZero K K' β ν).2.2.2.1 x) ≤
        C * (mZero K K' β ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β ν).2.2.2.1 := by
  have hM8i : IntegrableOn (fun x : ℝ => (1 + x) ^ 8 * gw 1 x) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := 8) (b := 1) (by norm_num) (by norm_num)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    have e : (1 + x) ^ (8 : ℝ) = (1 + x) ^ (8 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    simp only [e]
  set M8 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 8 * gw 1 x with hM8
  have hM80 : 0 ≤ M8 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 8) (gw_pos 1 x).le
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF (M := 10) (by norm_num)
  refine ⟨√(5 * 10 ^ 17 * M8 + 10 ^ 9 * (1 + C₂)), Real.sqrt_nonneg _, ?_⟩
  obtain ⟨C₁, -, β₁, hFa⟩ := Fa_family hF
  obtain ⟨β₅, hZ⟩ := mZero_spec hF
  obtain ⟨β₆, hA⟩ := asm_facts hF
  refine ⟨max (max β₁ β₂) (max β₅ β₆), fun β hβ ν hν => ?_⟩
  have hb1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hb5 : β₅ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hb6 : β₆ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hb5 ν hν
  have F := hA β hb6 ν hν _ hy hy0
  obtain ⟨hpt, -, -⟩ := hFa β hb1 ν hν
  obtain ⟨ξm, hξm, hmax, ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i⟩, hH2, ⟨-, -, hH3c, hH3d⟩,
    hH4⟩ := hH β hb2 ν hν _ hy hy0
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
  -- `E ≤ Q²/2`
  have hQsq : Q ^ 2 = 2 * exp (asmW K K' β ν y ξm) / ν := by
    rw [hQdef]; unfold asmP; rw [Real.sq_sqrt (by positivity)]
  have hEle : ∀ x, 0 ≤ x → exp (asmW K K' β ν y x) ≤ Q ^ 2 / 2 := by
    intro x hx
    have h1 : exp (asmW K K' β ν y x) ≤ exp (asmW K K' β ν y ξm) := exp_le_exp.mpr (hmax x hx)
    have h2 : exp (asmW K K' β ν y ξm) = ν * Q ^ 2 / 2 := by rw [hQsq]; field_simp
    have h3 : ν * Q ^ 2 ≤ 1 * Q ^ 2 := mul_le_mul_of_nonneg_right hν.2 (sq_nonneg Q)
    linarith
  -- `f ≤ F_m` on `(x_c, 2]`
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
  -- the sup `S` of `x⁴Efm`
  have hS1 : ∀ x, 0 < x → x ≤ xc → x ^ 4 * asmR K K' β ν y x * gw a x ≤ C₂ := by
    intro x hx0 hx1
    have hxI : x ∈ Icc 0 xc := ⟨hx0.le, hx1⟩
    have hE := hH4 x hxI
    obtain ⟨hfpos, hfle⟩ := h1i x hxI
    have hf0 : asmF K K' β ν y x ≤ Q := by rw [h1g] at hfle; linarith
    have hQ3 : Q ^ 2 * exp (-(10 * log Q)) * Q ≤ 1 := by
      have e3 : Q ^ 3 = exp (3 * log Q) := by
        rw [show (3 : ℝ) * log Q = log (Q ^ 3) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      have e : Q ^ 2 * exp (-(10 * log Q)) * Q = exp (3 * log Q + -(10 * log Q)) := by
        rw [Real.exp_add, ← e3]; ring
      rw [e, Real.exp_le_one_iff]
      have : 0 ≤ log Q := by linarith
      linarith
    have hR : asmR K K' β ν y x ≤ C₂ := by
      unfold asmR
      calc exp (asmW K K' β ν y x) * asmF K K' β ν y x
          ≤ (C₂ * Q ^ 2 * exp (-(10 * log Q))) * Q :=
            mul_le_mul hE hf0 hfpos.le (by positivity)
        _ = C₂ * (Q ^ 2 * exp (-(10 * log Q)) * Q) := by ring
        _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hQ3 hC₂.le
        _ = C₂ := mul_one _
    have hR0 : 0 ≤ asmR K K' β ν y x := F.R_nonneg hx0.le
    have hxm : x ^ 4 * gw a x ≤ 1 := by
      have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
      have hg : gw a x ≤ 1 := by
        unfold gw; rw [Real.exp_le_one_iff]
        have : 0 ≤ a * x ^ 2 := by positivity
        linarith
      calc x ^ 4 * gw a x ≤ 1 * 1 := mul_le_mul hx4 hg (gw_pos a x).le zero_le_one
        _ = 1 := by ring
    calc x ^ 4 * asmR K K' β ν y x * gw a x = asmR K K' β ν y x * (x ^ 4 * gw a x) := by ring
      _ ≤ C₂ * 1 := mul_le_mul hR hxm (by have := gw_pos a x; positivity) hC₂.le
      _ = C₂ := mul_one _
  have hS2 : ∀ x, xc < x → x ≤ 2 →
      x ^ 4 * asmR K K' β ν y x * gw a x ≤ 2880 * a ^ 2 * Fm * Q := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := by linarith
    have hf := hfmid x hx1 hx2
    have hfpos := F.fpos x hx0
    have hE := hEle x hx0
    have hR : asmR K K' β ν y x ≤ Q ^ 2 / 2 * Fm := by
      unfold asmR; exact mul_le_mul hE hf hfpos.le (by positivity)
    have hx4 : x ^ 4 ≤ 16 := by
      have : x ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ hx0 hx2 4
      linarith
    have hgm : gw a x ≤ gw a xc := by
      unfold gw; apply exp_le_exp.mpr
      have h1 : xc ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hx1.le 2
      have := mul_le_mul_of_nonneg_left h1 ha0
      linarith
    have hm : gw a x ≤ 3 * exp (-(a / 2)) := hgm.trans hmxc
    have hR0 : 0 ≤ asmR K K' β ν y x := F.R_nonneg hx0
    have hg0 := gw_pos a x
    calc x ^ 4 * asmR K K' β ν y x * gw a x ≤ 16 * (Q ^ 2 / 2 * Fm) * (3 * exp (-(a / 2))) :=
          mul_le_mul (mul_le_mul hx4 hR hR0 (by norm_num)) hm hg0.le (by positivity)
      _ = 24 * Fm * Q * (Q * exp (-(a / 2))) := by ring
      _ ≤ 24 * Fm * Q * (120 * a ^ 2) := mul_le_mul_of_nonneg_left h1f (by positivity)
      _ = 2880 * a ^ 2 * Fm * Q := by ring
  have hS3 : ∀ x, 2 < x → x ^ 4 * asmR K K' β ν y x * gw a x ≤ 1 := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have hR := hH3d x hx.le
    have hR1 : asmR K K' β ν y x ≤ 1 := by
      unfold asmR
      refine hR.trans ?_
      rw [div_le_one (by linarith)]
      have : exp (-(Q / 50)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := hQ0; linarith
      linarith
    have hR0 : 0 ≤ asmR K K' β ν y x := F.R_nonneg hx0
    have hxm := pow4_gw_le (a := a) (x := x) (by linarith)
    have hg0 := gw_pos a x
    calc x ^ 4 * asmR K K' β ν y x * gw a x = asmR K K' β ν y x * (x ^ 4 * gw a x) := by ring
      _ ≤ 1 * 1 := mul_le_mul hR1 hxm (by positivity) zero_le_one
      _ = 1 := by ring
  set S := C₂ + 2880 * a ^ 2 * Fm * Q + 1 with hS
  have hSpt : ∀ x, 0 < x → x ^ 4 * asmR K K' β ν y x * gw a x ≤ S := by
    intro x hx
    have h2880 : 0 ≤ 2880 * a ^ 2 * Fm * Q := by positivity
    rcases le_or_gt x xc with h | h
    · have := hS1 x hx h; linarith
    · rcases le_or_gt x 2 with h' | h'
      · have := hS2 x h h'; linarith
      · have := hS3 x h'; linarith
  have hS0 : 0 ≤ S := by have := hSpt 1 one_pos; have := F.R_nonneg zero_le_one;
                          have := gw_pos a 1; nlinarith
  -- the reaction mass `∫Ef ≤ 2P`
  have hRi : IntegrableOn (asmR K K' β ν y) (Ioi 0) := by
    have h1 := (F.intervalIntegrable_R le_rfl (by norm_num : (0 : ℝ) ≤ 2)).1
    have h2 := h1.union F.far_integrable
    rwa [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have hRint : ∫ x in Ioi 0, asmR K K' β ν y x ≤ 2 * P := by
    have hρ : |P / P - 1| ≤ 10 ^ 28 * asmEps K K' β ν := by
      rw [div_self hP0.ne', sub_self, abs_zero]; have := F.hε0; positivity
    have hm := F.mom_mass_bound hP0 hρ
    rw [mom_mass_eq hP0] at hm
    have hZ4 : (50 : ℝ) ≤ cutZ β ^ 4 := by
      have : cutZ β ≤ cutZ β ^ 4 := by
        calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
          _ ≤ cutZ β ^ 4 := pow_le_pow_right₀ hZ1 (by norm_num)
      linarith
    have hZ3 : 10 ^ 30 * cutZ β ^ 3 ≤ β := by
      have e : cutZ β ^ 7 = cutZ β ^ 3 * cutZ β ^ 4 := by ring
      have h3 : 0 ≤ cutZ β ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hZ4 h3
      nlinarith
    have hq : 10 ^ 30 * cutZ β ^ 3 / β ≤ 1 := by rw [div_le_one hβ0]; exact hZ3
    have h1 := (abs_le.mp hm).2
    have hνP : 0 < ν * P := mul_pos hν0 hP0
    have h2 : 1 / (ν * P) * ∫ x in Ioi 0, asmR K K' β ν y x ≤ 2 := by linarith
    have h3 : ∫ x in Ioi 0, asmR K K' β ν y x ≤ 2 * (ν * P) := by
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hνP] at h2; linarith
    have h4 : ν * P ≤ 1 * P := mul_le_mul_of_nonneg_right hν.2 hP0.le
    linarith
  -- the parameter bounds for the majorant
  have hμ0 : 0 ≤ μ := le_trans (div_nonneg (Real.rpow_pos_of_pos hQ0 _).le (by norm_num)) h1c
  have hrp : Q ^ (-(1 / ν)) ≤ Q⁻¹ := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hQ1
    have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [hν.2]
    linarith
  have hμ' : μ ≤ 10 ^ 5 * a ^ 6 * Q⁻¹ := h1d.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
  have hea : exp (a / 2) ≤ 120 * Q := by
    have e : Q * exp (-(a / 2)) * exp (a / 2) = Q := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right h1e (exp_pos (a / 2)).le
    rw [e] at this; linarith
  have hsa : √a ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hPQ : P ≤ 480 * a * Q := by
    calc P ≤ 4 * √a * exp (a / 2) := hPs2
      _ ≤ 4 * a * (120 * Q) := by
          apply mul_le_mul (by linarith) hea (exp_pos _).le (by positivity)
      _ = 480 * a * Q := by ring
  have hμP : μ * P ≤ 5 * 10 ^ 7 * a ^ 7 := by
    calc μ * P ≤ (10 ^ 5 * a ^ 6 * Q⁻¹) * (480 * a * Q) := mul_le_mul hμ' hPQ hP0.le (by positivity)
      _ = 48 * 10 ^ 6 * a ^ 7 := by field_simp; ring
      _ ≤ 5 * 10 ^ 7 * a ^ 7 := by
          have : 0 ≤ a ^ 7 := by positivity
          nlinarith
  have hf4 : ∀ x, 0 ≤ x → asmF K K' β ν y x ≤ 4 * P * (1 + x) := by
    intro x hx
    have hfe := F.f_envelope hx
    rcases le_total x 1 with h | h
    · have := hfe.1 h
      have h2 : P ≤ 4 * P * (1 + x) := by nlinarith
      linarith
    · have h4 := hfe.2 h
      have h5 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h5
      have h6 : 4 * (1 + x) ≤ 4 * P * (1 + x) := by nlinarith
      linarith
  have hgw : ∀ x, gw a x ≤ gw 1 x := fun x => by
    unfold gw; apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right ha1 (sq_nonneg x)
    linarith
  -- the explicit integrand
  have hEq : EqOn (fun x => ((x * deriv (fun t => t * asmF' K K' β ν y t) x) ^ 2 +
      (x * deriv (fun t => t * asmW' K K' β ν y t + 2) x) ^ 2) * gw a x)
      (fun x => ((x * (asmF' K K' β ν y x + x * ((a * x * asmF' K K' β ν y x -
          (μ - exp (asmW K K' β ν y x)) * asmF K K' β ν y x) / ν))) ^ 2 +
        (x * (asmW' K K' β ν y x + x * (a * x * asmW' K K' β ν y x -
          1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x + 2 * a))) ^ 2) * gw a x)
      (Ioi 0) := by
    intro x hx
    have hode := F.ode x (le_of_lt hx)
    dsimp only
    rw [deriv_xfp hode, deriv_xwp hode]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq]
  have hmaj : ∀ x ∈ Ioi (0 : ℝ),
      ((x * (asmF' K K' β ν y x + x * ((a * x * asmF' K K' β ν y x -
          (μ - exp (asmW K K' β ν y x)) * asmF K K' β ν y x) / ν))) ^ 2 +
        (x * (asmW' K K' β ν y x + x * (a * x * asmW' K K' β ν y x -
          1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x + 2 * a))) ^ 2) * gw a x ≤
      5 * 10 ^ 17 * a ^ 14 * P ^ 2 * ((1 + x) ^ 8 * gw 1 x) + 24 * S * asmR K K' β ν y x := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    obtain ⟨hu, hv⟩ := hpt x hx0
    exact DFa_majorant ha1 hP1 hx0 hν hu hv (F.fpos x hx0).le (hf4 x hx0) hμ0 hμP
      (gw_pos a x).le (hgw x) (exp_pos _).le (hSpt x hx)
  have hmajI : IntegrableOn (fun x => 5 * 10 ^ 17 * a ^ 14 * P ^ 2 * ((1 + x) ^ 8 * gw 1 x) +
      24 * S * asmR K K' β ν y x) (Ioi 0) :=
    (hM8i.const_mul _).add (hRi.const_mul _)
  have hcf : ContinuousOn (asmF K K' β ν y) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).1.continuousAt.continuousWithinAt
  have hcf' : ContinuousOn (asmF' K K' β ν y) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).2.1.continuousAt.continuousWithinAt
  have hcw : ContinuousOn (asmW K K' β ν y) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).2.2.1.continuousAt.continuousWithinAt
  have hcw' : ContinuousOn (asmW' K K' β ν y) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).2.2.2.continuousAt.continuousWithinAt
  have hcg : Continuous (gw a) := continuous_gw a
  have hGI : IntegrableOn (fun x => ((x * (asmF' K K' β ν y x + x * ((a * x * asmF' K K' β ν y x -
          (μ - exp (asmW K K' β ν y x)) * asmF K K' β ν y x) / ν))) ^ 2 +
        (x * (asmW' K K' β ν y x + x * (a * x * asmW' K K' β ν y x -
          1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x + 2 * a))) ^ 2) * gw a x)
      (Ioi 0) := by
    refine Integrable.mono' hmajI (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hg0 := gw_pos a x
      rw [Real.norm_of_nonneg (by positivity)]
      exact hmaj x hx
  have hint := setIntegral_mono_on hGI hmajI measurableSet_Ioi hmaj
  rw [integral_add (hM8i.const_mul _) (hRi.const_mul _), integral_const_mul,
    integral_const_mul] at hint
  -- the final arithmetic
  have hQP : Q ≤ 120 * a ^ 2 * P := by
    calc Q = Q * exp (-(a / 2)) * exp (a / 2) := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 120 * a ^ 2 * exp (a / 2) := mul_le_mul_of_nonneg_right h1f (exp_pos _).le
      _ ≤ 120 * a ^ 2 * P := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hFma : Fm ≤ 34 * (1 + C₂) * a := by
    rw [hFm]; nlinarith
  have ha5' : a ^ 5 ≤ a ^ 14 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha14 : 1 ≤ a ^ 14 := one_le_pow₀ ha1
  have hPP : P ≤ P ^ 2 := by nlinarith
  have hSP : 48 * S * P ≤ 10 ^ 9 * (1 + C₂) * (a ^ 14 * P ^ 2) := by
    have h1 : 2880 * a ^ 2 * Fm * Q * P ≤ 2880 * a ^ 2 * (34 * (1 + C₂) * a) * (120 * a ^ 2 * P) * P := by
      have h2 : 0 ≤ 2880 * a ^ 2 := by positivity
      have h3 : 2880 * a ^ 2 * Fm ≤ 2880 * a ^ 2 * (34 * (1 + C₂) * a) :=
        mul_le_mul_of_nonneg_left hFma h2
      have h4 := mul_le_mul h3 hQP hQ0.le (by positivity)
      exact mul_le_mul_of_nonneg_right h4 hP0.le
    have e : 2880 * a ^ 2 * (34 * (1 + C₂) * a) * (120 * a ^ 2 * P) * P =
        11750400 * (1 + C₂) * (a ^ 5 * P ^ 2) := by ring
    have h5 : a ^ 5 * P ^ 2 ≤ a ^ 14 * P ^ 2 := mul_le_mul_of_nonneg_right ha5' (by positivity)
    have h6 : (1 + C₂) * P ≤ (1 + C₂) * (a ^ 14 * P ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    have hC1 : 0 ≤ 1 + C₂ := by linarith
    have h7 : (1 + C₂) * (a ^ 5 * P ^ 2) ≤ (1 + C₂) * (a ^ 14 * P ^ 2) :=
      mul_le_mul_of_nonneg_left h5 hC1
    rw [hS]
    nlinarith
  have hfin : ∫ x in Ioi 0, ((x * (asmF' K K' β ν y x + x * ((a * x * asmF' K K' β ν y x -
          (μ - exp (asmW K K' β ν y x)) * asmF K K' β ν y x) / ν))) ^ 2 +
        (x * (asmW' K K' β ν y x + x * (a * x * asmW' K K' β ν y x -
          1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x + 2 * a))) ^ 2) * gw a x ≤
      (5 * 10 ^ 17 * M8 + 10 ^ 9 * (1 + C₂)) * (a ^ 7 * P) ^ 2 := by
    have h1 : 24 * S * ∫ x in Ioi 0, asmR K K' β ν y x ≤ 24 * S * (2 * P) :=
      mul_le_mul_of_nonneg_left hRint (by positivity)
    have e : (5 * 10 ^ 17 * M8 + 10 ^ 9 * (1 + C₂)) * (a ^ 7 * P) ^ 2 =
        5 * 10 ^ 17 * a ^ 14 * P ^ 2 * M8 + 10 ^ 9 * (1 + C₂) * (a ^ 14 * P ^ 2) := by ring
    rw [e]
    linarith
  refine ⟨hGI.congr_fun hEq.symm measurableSet_Ioi, ?_⟩
  calc √(∫ x in Ioi 0, ((x * (asmF' K K' β ν y x + x * ((a * x * asmF' K K' β ν y x -
          (μ - exp (asmW K K' β ν y x)) * asmF K K' β ν y x) / ν))) ^ 2 +
        (x * (asmW' K K' β ν y x + x * (a * x * asmW' K K' β ν y x -
          1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x + 2 * a))) ^ 2) * gw a x)
      ≤ √((5 * 10 ^ 17 * M8 + 10 ^ 9 * (1 + C₂)) * (a ^ 7 * P) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = √(5 * 10 ^ 17 * M8 + 10 ^ 9 * (1 + C₂)) * a ^ 7 * P := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

end ThermoBlowup
