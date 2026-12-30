/-
Copyright (c) 2026. All rights reserved.

# The polynomial bound on the fixed low circle (Theorem `fixedlowv4:resolvent`, arithmetic)

At a point of the fixed low circle `|z| = ρa` the resolvent bound of `fl_resolvent_core` is
`N/|z|` with `N = cpNres(…, κ₁, κ₁/ρ, κ₁/ρ, (1 + 800ZP)a², τ₁, M_w)`. With the fixed-low column
`κ₁ = K₁/√P` the factor `√P` of the rows cancels:
`N ≤ (63 + 146C₁) + (5 + 2/ρ)M_wK₁((175 + 148C₁)a√(801Z) + 6√a + 2τ₁ + 128√(2a)(1 + C₁))`
(`fl_cpNres_le`), and with `K₁ ≤ k₁(a + 1)⁴`, `M_w ≤ K_c(a + 1)²`, `τ₁ ≤ c_τ(a + 1)¹⁰`,
`Z ≤ c_Z(a + 1)` this is `≤ K(a + 1)¹⁶` (`fl_poly_le`); the inputs are bounded in
`fl_K1_le`, `fl_tau_le`.
-/
import ThermoBlowup.FLResolvent

open Real

namespace ThermoBlowup

section FLPoly

/-- `√(x + y) ≤ √x + √y`. -/
lemma sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, mul_nonneg (Real.sqrt_nonneg x)
    (Real.sqrt_nonneg y)]

set_option maxHeartbeats 2000000 in
/-- **The cancellation of `√P` on the fixed low circle**: with the column `κ₁ = K₁/√P`,
`N ≤ (63 + 146C₁) + (5 + 2/ρ)M_wK₁((175 + 148C₁)a√(801Z) + 6√a + 2τ₁ + 128√(2a)(1 + C₁))`. -/
lemma fl_cpNres_le {a C₁ ρ K₁ Ps Z Mw τ₁ : ℝ} (ha1 : 1 ≤ a) (hC₁ : 0 ≤ C₁) (hρ0 : 0 < ρ)
    (hK₁ : 0 ≤ K₁) (hPs1 : 1 ≤ Ps) (hZ1 : 1 ≤ Z) (hMw : 0 ≤ Mw) (hτ : 0 ≤ τ₁) :
    cpNres a C₁ (1 + C₁) (40 * C₁) (K₁ / Real.sqrt Ps) (K₁ / Real.sqrt Ps / ρ)
      (K₁ / Real.sqrt Ps / ρ) ((1 + 800 * Z * Ps) * a ^ 2) τ₁ Mw ≤
      (63 + 146 * C₁) + (5 + 2 / ρ) * Mw * K₁ * ((175 + 148 * C₁) * a * Real.sqrt (801 * Z) +
        6 * Real.sqrt a + 2 * τ₁ + 128 * Real.sqrt (2 * a) * (1 + C₁)) := by
  have ha0 : 0 < a := by linarith
  have hPs0 : 0 < Ps := by linarith
  set s := Real.sqrt Ps with hsd
  have hs1 : 1 ≤ s := by rw [hsd, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
                         exact Real.sqrt_le_sqrt hPs1
  have hs0 : 0 < s := by linarith
  set κ := K₁ / s with hκd
  have hκ0 : 0 ≤ κ := by positivity
  have hκK : κ ≤ K₁ := div_le_self hK₁ hs1
  set R₂ := (1 + 800 * Z * Ps) * a ^ 2 with hR₂d
  have hR₂0 : 0 ≤ R₂ := by positivity
  -- `√R₂ ≤ a√(801Z)·s`
  have hR₂s : Real.sqrt R₂ ≤ a * Real.sqrt (801 * Z) * s := by
    have h1 : R₂ ≤ (801 * Z) * Ps * a ^ 2 := by
      rw [hR₂d]
      have : 1 ≤ Z * Ps := by nlinarith
      nlinarith [sq_nonneg a]
    have h2 : Real.sqrt ((801 * Z) * Ps * a ^ 2) = a * Real.sqrt (801 * Z) * s := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq ha0.le, hsd]
      ring
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hκR : κ * Real.sqrt R₂ ≤ K₁ * (a * Real.sqrt (801 * Z)) := by
    calc κ * Real.sqrt R₂ ≤ κ * (a * Real.sqrt (801 * Z) * s) :=
          mul_le_mul_of_nonneg_left hR₂s hκ0
      _ = K₁ * (a * Real.sqrt (801 * Z)) := by rw [hκd]; field_simp
  -- `√(72R₂ + 4a) ≤ 9√R₂ + 2√a`
  have h72 : Real.sqrt (72 * R₂ + 4 * a) ≤ 9 * Real.sqrt R₂ + 2 * Real.sqrt a := by
    refine (sqrt_add_le' (by positivity) (by positivity)).trans ?_
    have e1 : Real.sqrt (72 * R₂) = Real.sqrt 72 * Real.sqrt R₂ := Real.sqrt_mul (by norm_num) _
    have e2 : Real.sqrt (4 * a) = 2 * Real.sqrt a := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt 72 ≤ 9 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [e1, e2]
    nlinarith [Real.sqrt_nonneg R₂]
  have hsa0 := Real.sqrt_nonneg a
  have hs2a0 := Real.sqrt_nonneg (2 * a)
  have hsR0 := Real.sqrt_nonneg R₂
  have hsZ0 := Real.sqrt_nonneg (801 * Z)
  -- the bracket
  set Y := 3 * Real.sqrt (72 * R₂ + 4 * a) + 2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ +
    24 * Real.sqrt (2 * a) * (1 + C₁) + Real.sqrt (2 * a) * (40 * C₁)) with hYd
  have hY0 : 0 ≤ Y := by rw [hYd]; positivity
  have hκY : κ * Y ≤ K₁ * ((175 + 148 * C₁) * a * Real.sqrt (801 * Z) + 6 * Real.sqrt a +
      2 * τ₁ + 128 * Real.sqrt (2 * a) * (1 + C₁)) := by
    have hY : Y ≤ (175 + 148 * C₁) * Real.sqrt R₂ + (6 * Real.sqrt a + 2 * τ₁ +
        128 * Real.sqrt (2 * a) * (1 + C₁)) := by
      rw [hYd]; nlinarith
    have hW0 : 0 ≤ 6 * Real.sqrt a + 2 * τ₁ + 128 * Real.sqrt (2 * a) * (1 + C₁) := by positivity
    calc κ * Y ≤ κ * ((175 + 148 * C₁) * Real.sqrt R₂ + (6 * Real.sqrt a + 2 * τ₁ +
          128 * Real.sqrt (2 * a) * (1 + C₁))) := mul_le_mul_of_nonneg_left hY hκ0
      _ = (175 + 148 * C₁) * (κ * Real.sqrt R₂) + κ * (6 * Real.sqrt a + 2 * τ₁ +
          128 * Real.sqrt (2 * a) * (1 + C₁)) := by ring
      _ ≤ (175 + 148 * C₁) * (K₁ * (a * Real.sqrt (801 * Z))) + K₁ * (6 * Real.sqrt a +
          2 * τ₁ + 128 * Real.sqrt (2 * a) * (1 + C₁)) :=
          add_le_add (mul_le_mul_of_nonneg_left hκR (by positivity))
            (mul_le_mul_of_nonneg_right hκK hW0)
      _ = _ := by ring
  unfold cpNres
  rw [← hYd]
  have e : (5 * κ + κ / ρ + κ / ρ) * (Mw * Y) = (5 + 2 / ρ) * Mw * (κ * Y) := by
    field_simp; ring
  rw [e]
  have hcoef : 0 ≤ (5 + 2 / ρ) * Mw := by positivity
  have := mul_le_mul_of_nonneg_left hκY hcoef
  nlinarith

/-- The bracket of `fl_cpNres_le` is at most `B_k t` when its pieces are at most multiples of `t`. -/
lemma fl_bracket_le {a C₁ Z τ₁ S cτ t : ℝ} (hC₁ : 0 ≤ C₁)
    (h1 : a * Real.sqrt (801 * Z) ≤ S * t) (h2 : Real.sqrt a ≤ t) (hτ : τ₁ ≤ cτ * t)
    (h3 : Real.sqrt (2 * a) ≤ Real.sqrt 2 * t) :
    (175 + 148 * C₁) * a * Real.sqrt (801 * Z) + 6 * Real.sqrt a + 2 * τ₁ +
      128 * Real.sqrt (2 * a) * (1 + C₁) ≤
      ((175 + 148 * C₁) * S + 6 + 2 * cτ + 128 * Real.sqrt 2 * (1 + C₁)) * t := by
  have e1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 175 + 148 * C₁ by positivity)
  have e3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 128 * (1 + C₁) by positivity)
  linarith

/-- The final combination of `fl_poly_le` with all powers atomic. -/
lemma fl_poly_combine {A c Mw K₁ Kc k₁ br Bk t2 t4 t u : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hMw0 : 0 ≤ Mw) (hK₁0 : 0 ≤ K₁) (hMw : Mw ≤ Kc * t2) (hK₁ : K₁ ≤ k₁ * t4) (hbr0 : 0 ≤ br)
    (hbr : br ≤ Bk * t) (ht2 : 0 ≤ t2) (hk₁t4 : 0 ≤ k₁ * t4) (hKc : 0 ≤ Kc)
    (hu : t2 * t4 * t = u) (hu1 : 1 ≤ u) :
    A + c * Mw * K₁ * br ≤ (A + c * Kc * k₁ * Bk) * u := by
  have hMK : Mw * K₁ ≤ Kc * t2 * (k₁ * t4) := mul_le_mul hMw hK₁ hK₁0 (by positivity)
  have hMK0 : 0 ≤ Mw * K₁ := mul_nonneg hMw0 hK₁0
  have h1 : Mw * K₁ * br ≤ Kc * t2 * (k₁ * t4) * (Bk * t) :=
    mul_le_mul hMK hbr hbr0 (by positivity)
  have h2 : Kc * t2 * (k₁ * t4) * (Bk * t) = Kc * k₁ * Bk * u := by rw [← hu]; ring
  have h3 : c * (Mw * K₁ * br) ≤ c * (Kc * k₁ * Bk * u) := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hc
  have h4 : A * 1 ≤ A * u := mul_le_mul_of_nonneg_left hu1 hA
  have e : (A + c * Kc * k₁ * Bk) * u = A * u + c * (Kc * k₁ * Bk * u) := by ring
  have e' : c * Mw * K₁ * br = c * (Mw * K₁ * br) := by ring
  rw [e, e']
  linarith

/-- **The polynomial `N(a)` on the fixed low circle.** -/
lemma fl_poly_le {a C₁ ρ K₁ Mw τ₁ Z k₁ Kc cτ cZ : ℝ} (ha1 : 1 ≤ a) (hC₁ : 0 ≤ C₁)
    (hρ0 : 0 < ρ) (hK₁0 : 0 ≤ K₁) (hK₁ : K₁ ≤ k₁ * (a + 1) ^ 4) (hMw0 : 0 ≤ Mw)
    (hMw : Mw ≤ Kc * (a + 1) ^ 2) (hτ0 : 0 ≤ τ₁) (hτ : τ₁ ≤ cτ * (a + 1) ^ 10) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ cZ * (a + 1)) :
    (63 + 146 * C₁) + (5 + 2 / ρ) * Mw * K₁ * ((175 + 148 * C₁) * a * Real.sqrt (801 * Z) +
        6 * Real.sqrt a + 2 * τ₁ + 128 * Real.sqrt (2 * a) * (1 + C₁)) ≤
      ((63 + 146 * C₁) + (5 + 2 / ρ) * Kc * k₁ * ((175 + 148 * C₁) * Real.sqrt (801 * cZ) +
        6 + 2 * cτ + 128 * Real.sqrt 2 * (1 + C₁))) * (a + 1) ^ 16 := by
  have ha0 : 0 < a := by linarith
  have hs1 : 1 ≤ a + 1 := by linarith
  have hp : ∀ k m : ℕ, k ≤ m → (a + 1) ^ k ≤ (a + 1) ^ m := fun k m h => pow_le_pow_right₀ hs1 h
  have hpk : ∀ k : ℕ, 0 < (a + 1) ^ k := fun k => pow_pos (by linarith) k
  have hk₁ : 0 ≤ k₁ := (mul_nonneg_iff_of_pos_right (hpk 4)).mp (hK₁0.trans hK₁)
  have hKc : 0 ≤ Kc := (mul_nonneg_iff_of_pos_right (hpk 2)).mp (hMw0.trans hMw)
  have hcZ : 0 ≤ cZ := (mul_nonneg_iff_of_pos_right (by linarith : (0 : ℝ) < a + 1)).mp
    (hZ0.trans hZ)
  have h110 : a + 1 ≤ (a + 1) ^ 10 :=
    le_trans (le_of_eq (pow_one _).symm) (hp 1 10 (by norm_num))
  have hsqa1 : Real.sqrt (a + 1) ≤ a + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h1 : a * Real.sqrt (801 * Z) ≤ Real.sqrt (801 * cZ) * (a + 1) ^ 10 := by
    have hZs : Real.sqrt (801 * Z) ≤ Real.sqrt (801 * cZ) * (a + 1) := by
      calc Real.sqrt (801 * Z) ≤ Real.sqrt (801 * cZ * (a + 1)) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (801 * cZ) * Real.sqrt (a + 1) := Real.sqrt_mul (by positivity) _
        _ ≤ Real.sqrt (801 * cZ) * (a + 1) :=
            mul_le_mul_of_nonneg_left hsqa1 (Real.sqrt_nonneg _)
    have h2 : (a + 1) ^ 2 ≤ (a + 1) ^ 10 := hp 2 10 (by norm_num)
    calc a * Real.sqrt (801 * Z) ≤ (a + 1) * (Real.sqrt (801 * cZ) * (a + 1)) :=
          mul_le_mul (by linarith) hZs (Real.sqrt_nonneg _) (by linarith)
      _ = Real.sqrt (801 * cZ) * (a + 1) ^ 2 := by ring
      _ ≤ Real.sqrt (801 * cZ) * (a + 1) ^ 10 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have h2 : Real.sqrt a ≤ (a + 1) ^ 10 := by
    have : Real.sqrt a ≤ a + 1 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have h3 : Real.sqrt (2 * a) ≤ Real.sqrt 2 * (a + 1) ^ 10 := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have hbr := fl_bracket_le hC₁ h1 h2 hτ h3
  have hbr0 : 0 ≤ (175 + 148 * C₁) * a * Real.sqrt (801 * Z) + 6 * Real.sqrt a + 2 * τ₁ +
      128 * Real.sqrt (2 * a) * (1 + C₁) := by positivity
  exact fl_poly_combine (by positivity) (by positivity) hMw0 hK₁0 hMw hK₁ hbr0 hbr
    (hpk 2).le (mul_nonneg hk₁ (hpk 4).le) hKc (by ring) (one_le_pow₀ hs1)

/-- `K₁ = 5(6(1 + Z)√C_ρ + 1)(C_ra³ + 1) + C_f ≤ k₁(a + 1)⁴` for `Z ≤ c_Z(a + 1)`. -/
lemma fl_K1_le {a Z cZ CK Cf : ℝ} (ha1 : 1 ≤ a) (hZ0 : 0 ≤ Z) (hZ : Z ≤ cZ * (a + 1))
    (hCK : 0 ≤ CK) (hCf : 0 ≤ Cf) :
    5 * (6 * (1 + Z) * Real.sqrt Crho + 1) * (CK * a ^ 3 + 1) + Cf ≤
      (5 * (6 * (1 + cZ) * Real.sqrt Crho + 1) * (CK + 1) + Cf) * (a + 1) ^ 4 := by
  have hs1 : 1 ≤ a + 1 := by linarith
  have hcZ : 0 ≤ cZ := (mul_nonneg_iff_of_pos_right (by linarith : (0 : ℝ) < a + 1)).mp
    (hZ0.trans hZ)
  have hC := Real.sqrt_nonneg Crho
  have h1 : 6 * (1 + Z) * Real.sqrt Crho + 1 ≤ (6 * (1 + cZ) * Real.sqrt Crho + 1) * (a + 1) := by
    have : 1 + Z ≤ (1 + cZ) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hC]
  have h2 : CK * a ^ 3 + 1 ≤ (CK + 1) * (a + 1) ^ 3 := by
    have ha3 : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h13 : 1 ≤ (a + 1) ^ 3 := one_le_pow₀ hs1
    nlinarith [mul_le_mul_of_nonneg_left ha3 hCK]
  have h4 : 1 ≤ (a + 1) ^ 4 := one_le_pow₀ hs1
  have hprod : 5 * (6 * (1 + Z) * Real.sqrt Crho + 1) * (CK * a ^ 3 + 1) ≤
      5 * (6 * (1 + cZ) * Real.sqrt Crho + 1) * (CK + 1) * (a + 1) ^ 4 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc 5 * (6 * (1 + Z) * Real.sqrt Crho + 1) * (CK * a ^ 3 + 1)
        = 5 * ((6 * (1 + Z) * Real.sqrt Crho + 1) * (CK * a ^ 3 + 1)) := by ring
      _ ≤ 5 * ((6 * (1 + cZ) * Real.sqrt Crho + 1) * (a + 1) * ((CK + 1) * (a + 1) ^ 3)) := by
          linarith
      _ = 5 * (6 * (1 + cZ) * Real.sqrt Crho + 1) * (CK + 1) * (a + 1) ^ 4 := by ring
  nlinarith [mul_le_mul_of_nonneg_left h4 hCf]

/-- `τ₁ = 2C₁(√(2a) + ⁴√(64(16 + 8a))·√(1/4 + 800Z(2C_g²a¹⁶)a)) ≤ 2C₁(1 + 7√(1/4 + 1600c_ZC_g²))(a + 1)¹⁰`. -/
lemma fl_tau_le {a C₁ Z cZ Cg : ℝ} (ha1 : 1 ≤ a) (hC₁ : 0 ≤ C₁) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ cZ * (a + 1)) :
    2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * Z * (2 * Cg ^ 2 * a ^ 16) * a)) ≤
      2 * C₁ * (1 + 7 * Real.sqrt (1 / 4 + 1600 * cZ * Cg ^ 2)) * (a + 1) ^ 10 := by
  have ha0 : 0 < a := by linarith
  have hs1 : 1 ≤ a + 1 := by linarith
  have hcZ : 0 ≤ cZ := (mul_nonneg_iff_of_pos_right (by linarith : (0 : ℝ) < a + 1)).mp
    (hZ0.trans hZ)
  have hp : ∀ k m : ℕ, k ≤ m → (a + 1) ^ k ≤ (a + 1) ^ m := fun k m h => pow_le_pow_right₀ hs1 h
  have h1 : Real.sqrt (2 * a) ≤ (a + 1) ^ 10 := by
    have : Real.sqrt (2 * a) ≤ a + 1 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    exact this.trans (le_trans (le_of_eq (pow_one _).symm) (hp 1 10 (by norm_num)))
  have h2 : Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) ≤ 7 * (a + 1) := by
    rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity)]
    have h4 : (1 : ℝ) ≤ (a + 1) ^ 3 := one_le_pow₀ hs1
    have : 64 * (16 + 8 * a) ≤ 1536 * (a + 1) := by nlinarith
    have e : ((7 * (a + 1)) ^ 2) ^ 2 = 2401 * (a + 1) * (a + 1) ^ 3 := by ring
    rw [e]
    nlinarith
  have h3 : Real.sqrt (1 / 4 + 800 * Z * (2 * Cg ^ 2 * a ^ 16) * a) ≤
      Real.sqrt (1 / 4 + 1600 * cZ * Cg ^ 2) * (a + 1) ^ 9 := by
    have ha17 : a ^ 17 ≤ (a + 1) ^ 17 := pow_le_pow_left₀ (by linarith) (by linarith) 17
    have h18 : 1 ≤ (a + 1) ^ 18 := one_le_pow₀ hs1
    have hin : 1 / 4 + 800 * Z * (2 * Cg ^ 2 * a ^ 16) * a ≤
        (1 / 4 + 1600 * cZ * Cg ^ 2) * (a + 1) ^ 18 := by
      have e : 800 * Z * (2 * Cg ^ 2 * a ^ 16) * a = 1600 * Cg ^ 2 * (Z * a ^ 17) := by ring
      rw [e]
      have hZa : Z * a ^ 17 ≤ cZ * (a + 1) ^ 18 := by
        calc Z * a ^ 17 ≤ (cZ * (a + 1)) * (a + 1) ^ 17 :=
              mul_le_mul hZ ha17 (by positivity) (by positivity)
          _ = cZ * (a + 1) ^ 18 := by ring
      have := mul_le_mul_of_nonneg_left hZa (show 0 ≤ 1600 * Cg ^ 2 by positivity)
      nlinarith
    calc Real.sqrt (1 / 4 + 800 * Z * (2 * Cg ^ 2 * a ^ 16) * a)
        ≤ Real.sqrt ((1 / 4 + 1600 * cZ * Cg ^ 2) * (a + 1) ^ 18) := Real.sqrt_le_sqrt hin
      _ = Real.sqrt (1 / 4 + 1600 * cZ * Cg ^ 2) * (a + 1) ^ 9 := by
          rw [Real.sqrt_mul (by positivity), show (a + 1) ^ 18 = ((a + 1) ^ 9) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have hS0 := Real.sqrt_nonneg (1 / 4 + 1600 * cZ * Cg ^ 2)
  have hprod : Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
      Real.sqrt (1 / 4 + 800 * Z * (2 * Cg ^ 2 * a ^ 16) * a) ≤
      7 * Real.sqrt (1 / 4 + 1600 * cZ * Cg ^ 2) * (a + 1) ^ 10 := by
    calc _ ≤ (7 * (a + 1)) * (Real.sqrt (1 / 4 + 1600 * cZ * Cg ^ 2) * (a + 1) ^ 9) :=
          mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)
      _ = 7 * Real.sqrt (1 / 4 + 1600 * cZ * Cg ^ 2) * (a + 1) ^ 10 := by ring
  have hsum := add_le_add h1 hprod
  have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * C₁ by positivity)
  nlinarith

end FLPoly

end ThermoBlowup
