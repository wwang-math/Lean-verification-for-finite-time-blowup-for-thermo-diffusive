/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row, part 11: **Lemma `uc8:weakrow`** for a row with
`|λ| ≤ K_S(a + 1)⁶/P` under `FinHyp`: with `N = clNW = 10³⁶(1 + M₄)(1 + K_S)²R⁸`,
`|ψ_v| ≤ N`, `|ψ_u| ≤ N(m_ν/m + 1/(Pm))` on `[0, ξ₋]`; `|ψ_u| + |ψ_v| ≤ N`, `|ς| ≤ N/P` on the
strip; `|ψ_v| ≤ N(1 + x)`, `|ψ_u| ≤ N(1 + x)⁵` on `[ξ₊, ∞)`.
-/
import ThermoBlowup.ActualW10

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- The polynomial `N(a)` of Lemma `uc8:weakrow` for the weak row. -/
noncomputable def clNW (a Cq K KN KS : ℝ) : ℝ :=
  10 ^ 36 * (1 + clM4) * (1 + KS) ^ 2 * finR a Cq K 0 KN ^ 8

section WeakRowArith

/-- Monomials below `(1 + M)(1 + K)²R⁸`. -/
lemma monoB {M K R : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 1 ≤ R) {i j k : ℕ} (hi : i ≤ 2)
    (hj : j ≤ 8) (hk : k ≤ 1) :
    (1 + M) ^ k * (1 + K) ^ i * R ^ j ≤ (1 + M) * (1 + K) ^ 2 * R ^ 8 := by
  have h1 : (1 + M) ^ k ≤ (1 + M) ^ 1 := pow_le_pow_right₀ (by linarith) hk
  have h2 : (1 + K) ^ i ≤ (1 + K) ^ 2 := pow_le_pow_right₀ (by linarith) hi
  have h3 : R ^ j ≤ R ^ 8 := pow_le_pow_right₀ hR hj
  rw [pow_one] at h1
  have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
  exact mul_le_mul h4 h3 (by positivity) (by positivity)

/-- The cold majorant factor `1 + e|λ|𝒦₁1(ξ) ≤ 361(1 + K_S)(a + 1)⁶` on `[0, 1]`. -/
lemma coldv_factor {a P KS lam ξ : ℝ} (ha : 0 < a) (hP : 0 < P) (hKS : 0 ≤ KS)
    (he : exp (a / 2) ≤ 120 * P) (hl : |lam| ≤ KS * (a + 1) ^ 6 / P) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    1 + exp 1 * |lam| * coldK a 1 (fun _ => 1) ξ ≤ 361 * (1 + KS) * (a + 1) ^ 6 := by
  have hK := coldK_one_le (a := a) (L := 1) ha.le zero_le_one hξ0
  have hK0 : 0 ≤ coldK a 1 (fun _ => 1) ξ := coldK_nonneg zero_le_one hξ0 fun _ _ => zero_le_one
  have hE : expSq (a * 1 / 2) ξ ≤ expSq (a * 1 / 2) 1 := expSq_le_expSq (by positivity) hξ0 hξ1
  have hE1 : expSq (a * 1 / 2) 1 = exp (a / 2) := by unfold expSq; congr 1; ring
  have hξ2 : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ0 hξ1
  have hK1 : coldK a 1 (fun _ => 1) ξ ≤ 120 * P := by
    have := expSq_pos (a * 1 / 2) ξ
    calc coldK a 1 (fun _ => 1) ξ ≤ ξ ^ 2 * 1 * expSq (a * 1 / 2) ξ := hK
      _ ≤ 1 * 1 * expSq (a * 1 / 2) 1 := by gcongr
      _ = exp (a / 2) := by rw [hE1]; ring
      _ ≤ 120 * P := he
  have he3 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hA1 : 1 ≤ (a + 1) ^ 6 := one_le_pow₀ (by linarith)
  have k1 : exp 1 * |lam| ≤ 3 * (KS * (a + 1) ^ 6 / P) :=
    mul_le_mul he3 hl (abs_nonneg _) (by norm_num)
  have k2 : exp 1 * |lam| * coldK a 1 (fun _ => 1) ξ ≤ 3 * (KS * (a + 1) ^ 6 / P) * (120 * P) :=
    mul_le_mul k1 hK1 hK0 (by positivity)
  have e : 3 * (KS * (a + 1) ^ 6 / P) * (120 * P) = 360 * KS * (a + 1) ^ 6 := by
    field_simp; ring
  have k3 : 1 ≤ (a + 1) ^ 6 := hA1
  nlinarith

/-- From the majorant of `Ψ = (m/m_ν)ψ_u` to `ψ_u`:
`|ψ_u(ξ)| ≤ C(m_ν/m(ξ) + e|ℓ|ξ²L/m(ξ))`. -/
lemma cold_u_from_psi {a ν C ℓ ξ : ℝ} {u : ℝ → ℝ} (ha : 0 < a) (hν : 0 < ν) (hξ : 0 ≤ ξ)
    (hC : 0 ≤ C)
    (h : |psiT a ν u ξ| ≤ C * (1 + exp 1 * |ℓ| * coldK a ν⁻¹ (fun _ => 1) ξ)) :
    |u ξ| ≤ C * (gw (a * (ν⁻¹ - 1)) ξ + exp 1 * |ℓ| * ξ ^ 2 * ν⁻¹ * expSq (a / 2) ξ) := by
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν
  have hpsi := psiT_of_nonneg (a := a) (ν := ν) (u := u) hξ
  have hg := gw_pos (a * (ν⁻¹ - 1)) ξ
  have hinv : hRat a ν ξ * gw (a * (ν⁻¹ - 1)) ξ = 1 := by
    unfold hRat; exact expSq_mul_gw (a * (ν⁻¹ - 1)) ξ
  have hu : u ξ = psiT a ν u ξ * gw (a * (ν⁻¹ - 1)) ξ := by
    rw [hpsi]
    calc u ξ = (hRat a ν ξ * gw (a * (ν⁻¹ - 1)) ξ) * u ξ := by rw [hinv, one_mul]
      _ = hRat a ν ξ * u ξ * gw (a * (ν⁻¹ - 1)) ξ := by ring
  have hK := coldK_one_le (a := a) (L := ν⁻¹) ha.le hL0.le hξ
  have hexp : expSq (a * ν⁻¹ / 2) ξ * gw (a * (ν⁻¹ - 1)) ξ = expSq (a / 2) ξ := by
    unfold expSq gw; rw [← exp_add]; congr 1; ring
  rw [hu, abs_mul, abs_of_pos hg]
  have hℓ0 : 0 ≤ exp 1 * |ℓ| := by positivity
  have k1 : exp 1 * |ℓ| * coldK a ν⁻¹ (fun _ => 1) ξ ≤
      exp 1 * |ℓ| * (ξ ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ) := mul_le_mul_of_nonneg_left hK hℓ0
  have k2 : |psiT a ν u ξ| ≤ C * (1 + exp 1 * |ℓ| * (ξ ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ)) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have k3 := mul_le_mul_of_nonneg_right k2 hg.le
  have e : C * (1 + exp 1 * |ℓ| * (ξ ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ)) *
      gw (a * (ν⁻¹ - 1)) ξ = C * (gw (a * (ν⁻¹ - 1)) ξ + exp 1 * |ℓ| * ξ ^ 2 * ν⁻¹ *
        (expSq (a * ν⁻¹ / 2) ξ * gw (a * (ν⁻¹ - 1)) ξ)) := by ring
  rw [e, hexp] at k3
  exact k3

/-- The strip slope bound: `2(|λ|N + E_cP(1 + L)N)/m(1) + 6νPΣ ≤ 7.3·10⁷(1 + K_S)R³ + 6Y`. -/
lemma slope_arith {a ν P R KS lam μ EcP Nq g1 Sg Y : ℝ} (ha : 1 ≤ a) (hν1 : ν ≤ 1) (hν0 : 0 ≤ ν)
    (hP : 0 < P) (hR : 1 ≤ R) (hKS : 0 ≤ KS) (hA6 : (a + 1) ^ 6 ≤ R)
    (hl : |lam| ≤ KS * (a + 1) ^ 6 / P) (hμ : μ ≤ 10 ^ 5 * a ^ 6 / P) (hμ0 : 0 ≤ μ)
    (hEcP0 : 0 ≤ EcP) (hEcP : EcP ≤ R * μ) (hNq0 : 0 ≤ Nq) (hNq : Nq ≤ R) (hL : ν⁻¹ ≤ 2)
    (hg1 : 0 < g1) (hg : 1 / g1 ≤ 120 * P) (hSg0 : 0 ≤ Sg) (hSg : Sg ≤ Y / P) :
    2 * (|lam| * Nq + EcP * (1 + ν⁻¹) * Nq) / g1 + 6 * ν * P * Sg ≤
      7.3 * 10 ^ 7 * (1 + KS) * R ^ 3 + 6 * Y := by
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0
  have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  -- the first term
  have k1 : |lam| * Nq ≤ KS * R / P * R := by
    have h1 : KS * (a + 1) ^ 6 / P ≤ KS * R / P :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA6 hKS) hP.le
    exact mul_le_mul (hl.trans h1) hNq hNq0 (by positivity)
  have k2 : EcP * (1 + ν⁻¹) * Nq ≤ R * (10 ^ 5 * R / P) * 3 * R := by
    have h1 : μ ≤ 10 ^ 5 * R / P :=
      hμ.trans (div_le_div_of_nonneg_right (by nlinarith) hP.le)
    have h2 : EcP ≤ R * (10 ^ 5 * R / P) := hEcP.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
    have h3 : EcP * (1 + ν⁻¹) ≤ R * (10 ^ 5 * R / P) * 3 :=
      mul_le_mul h2 (by linarith) (by positivity) (by positivity)
    exact mul_le_mul h3 hNq hNq0 (by positivity)
  have k3 : |lam| * Nq + EcP * (1 + ν⁻¹) * Nq ≤ (KS * R ^ 2 + 3 * 10 ^ 5 * R ^ 3) / P := by
    have e1 : KS * R / P * R = KS * R ^ 2 / P := by ring
    have e2 : R * (10 ^ 5 * R / P) * 3 * R = 3 * 10 ^ 5 * R ^ 3 / P := by ring
    rw [add_div]; linarith
  have hnum0 : 0 ≤ |lam| * Nq + EcP * (1 + ν⁻¹) * Nq := by positivity
  have k4 : 2 * (|lam| * Nq + EcP * (1 + ν⁻¹) * Nq) / g1 ≤
      2 * ((KS * R ^ 2 + 3 * 10 ^ 5 * R ^ 3) / P) * (120 * P) := by
    rw [mul_div_assoc, div_eq_mul_one_div (|lam| * Nq + EcP * (1 + ν⁻¹) * Nq) g1]
    have := mul_le_mul k3 hg (by positivity) (by positivity)
    nlinarith
  have e3 : 2 * ((KS * R ^ 2 + 3 * 10 ^ 5 * R ^ 3) / P) * (120 * P) =
      240 * KS * R ^ 2 + 7.2 * 10 ^ 7 * R ^ 3 := by field_simp; ring
  have hR23 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have k5 : 240 * KS * R ^ 2 + 7.2 * 10 ^ 7 * R ^ 3 ≤ 7.3 * 10 ^ 7 * (1 + KS) * R ^ 3 := by
    have : KS * R ^ 2 ≤ KS * R ^ 3 := mul_le_mul_of_nonneg_left hR23 hKS
    have h3 : 0 ≤ KS * R ^ 3 := by positivity
    nlinarith
  -- the second term
  have k6 : 6 * ν * P * Sg ≤ 6 * Y := by
    have h1 : ν * P * Sg ≤ 1 * P * (Y / P) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hν1 hP.le) hSg hSg0 (by positivity)
    have e : 1 * P * (Y / P) = Y := by field_simp
    nlinarith
  linarith

/-- The hot slope: `3|λ|S/a + Φ ≤ 1.2·10¹²(1 + K_S)²R⁶ + 1.73·10¹⁶(1 + K_S)R⁵ + 1201Y`. -/
lemma hot_slope_arith {a ν P R KS lam S Sg Ap Y ρ τ : ℝ} (ha : 1 ≤ a) (hν0 : 0 < ν)
    (hL : ν⁻¹ ≤ 2) (hP : 1 ≤ P) (hR : 1 ≤ R) (hKS : 0 ≤ KS) (hA6 : (a + 1) ^ 6 ≤ R)
    (hl : |lam| ≤ KS * (a + 1) ^ 6 / P) (hS0 : 0 ≤ S)
    (hS : S ≤ 4 * 10 ^ 11 * (1 + KS) * R ^ 5 * √P) (hAp0 : 0 ≤ Ap) (hAp : Ap ≤ Sg)
    (hSg : Sg ≤ Y / P) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1200 / P) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / P ^ 2) :
    3 * |lam| * S / a + ((Ap + 18 * ν⁻¹ * S) * ρ + (Ap + 6 * ν⁻¹ * S) * τ / (2 * a)) ≤
      1.2 * 10 ^ 12 * (1 + KS) ^ 2 * R ^ 6 + 1.73 * 10 ^ 16 * (1 + KS) * R ^ 5 + 1201 * Y := by
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hsP : √P ≤ P := by
    calc √P ≤ √(P ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = P := Real.sqrt_sq hP0.le
  have hsP0 : 0 ≤ √P := Real.sqrt_nonneg P
  have hY0 : 0 ≤ Y := by
    have := hAp0.trans (hAp.trans hSg)
    rwa [le_div_iff₀ hP0, zero_mul] at this
  -- `S/P ≤ 4·10¹¹(1 + K_S)R⁵`
  have hSP : S / P ≤ 4 * 10 ^ 11 * (1 + KS) * R ^ 5 := by
    rw [div_le_iff₀ hP0]
    have h1 : 4 * 10 ^ 11 * (1 + KS) * R ^ 5 * √P ≤ 4 * 10 ^ 11 * (1 + KS) * R ^ 5 * P :=
      mul_le_mul_of_nonneg_left hsP (by positivity)
    linarith
  -- the eigenvalue term
  have k1 : 3 * |lam| * S / a ≤ 1.2 * 10 ^ 12 * (1 + KS) ^ 2 * R ^ 6 := by
    have h1 : 3 * |lam| * S / a ≤ 3 * |lam| * S := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ 3 * |lam| * S := by positivity
      nlinarith
    have h2 : |lam| * S ≤ KS * R / P * S := by
      apply mul_le_mul_of_nonneg_right _ hS0
      exact hl.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA6 hKS) hP0.le)
    have h3 : KS * R / P * S = KS * R * (S / P) := by ring
    have h4 : KS * R * (S / P) ≤ KS * R * (4 * 10 ^ 11 * (1 + KS) * R ^ 5) :=
      mul_le_mul_of_nonneg_left hSP (by positivity)
    have h5 : KS * R * (4 * 10 ^ 11 * (1 + KS) * R ^ 5) ≤ (1 + KS) * R * (4 * 10 ^ 11 * (1 + KS) * R ^ 5) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by positivity)
    have e : (1 + KS) * R * (4 * 10 ^ 11 * (1 + KS) * R ^ 5) = 4 * 10 ^ 11 * (1 + KS) ^ 2 * R ^ 6 := by
      ring
    linarith
  -- `Φ`
  have hSg0 : 0 ≤ Sg := hAp0.trans hAp
  have k2 : (Ap + 18 * ν⁻¹ * S) * ρ ≤ (Sg + 36 * S) * (1200 / P) := by
    apply mul_le_mul _ hρ hρ0 (by positivity)
    have : 18 * ν⁻¹ * S ≤ 36 * S := by nlinarith
    linarith
  have k3 : (Ap + 6 * ν⁻¹ * S) * τ / (2 * a) ≤ (Sg + 12 * S) * (1 / P ^ 2) := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (Ap + 6 * ν⁻¹ * S) * τ ≤ (Sg + 12 * S) * (1 / P ^ 2) := by
      apply mul_le_mul _ hτ hτ0 (by positivity)
      have : 6 * ν⁻¹ * S ≤ 12 * S := by nlinarith
      linarith
    have h2 : 0 ≤ (Sg + 12 * S) * (1 / P ^ 2) := by positivity
    nlinarith
  have hP2 : 1 / P ^ 2 ≤ 1 / P := by
    apply div_le_div_of_nonneg_left zero_le_one hP0
    nlinarith
  have k4 : (Sg + 36 * S) * (1200 / P) + (Sg + 12 * S) * (1 / P ^ 2) ≤
      1201 * (Sg / P) + 43212 * (S / P) := by
    have h1 : (Sg + 12 * S) * (1 / P ^ 2) ≤ (Sg + 12 * S) * (1 / P) :=
      mul_le_mul_of_nonneg_left hP2 (by positivity)
    have e1 : (Sg + 36 * S) * (1200 / P) + (Sg + 12 * S) * (1 / P) =
        1201 * (Sg / P) + 43212 * (S / P) := by ring
    linarith
  have k5 : Sg / P ≤ Y := by
    have h1 : Sg / P ≤ Y / P / P := div_le_div_of_nonneg_right hSg hP0.le
    have h2 : Y / P / P ≤ Y := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have : 1 ≤ P * P := by nlinarith
      nlinarith
    linarith
  have k6 : 43212 * (S / P) ≤ 1.73 * 10 ^ 16 * (1 + KS) * R ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hSP (by norm_num : (0 : ℝ) ≤ 43212)
    have h0 : 0 ≤ (1 + KS) * R ^ 5 := by positivity
    have e1 : 43212 * (4 * 10 ^ 11 * (1 + KS) * R ^ 5) = 1.72848 * 10 ^ 16 * ((1 + KS) * R ^ 5) := by
      ring
    have e2 : 1.73 * 10 ^ 16 * (1 + KS) * R ^ 5 = 1.73 * 10 ^ 16 * ((1 + KS) * R ^ 5) := by ring
    rw [e1] at h1
    rw [e2]
    linarith
  linarith

/-- The final combination for the hot temperature and fuel bounds. -/
lemma hot_final_arith {B KS R M Y Z Vs HV : ℝ} (hB : B = (1 + M) * (1 + KS) ^ 2 * R ^ 8)
    (hM : 0 ≤ M) (hKS : 0 ≤ KS) (hR : 1 ≤ R)
    (hY : Y = 1.3 * 10 ^ 28 * (1 + M) * (1 + KS) * R ^ 7)
    (hZ : Z = 1.4 * 10 ^ 35 * (1 + M) * (1 + KS) * R ^ 8)
    (hVs : Vs ≤ 361 * (1 + KS) * R ^ 2 + (7.3 * 10 ^ 7 * (1 + KS) * R ^ 3 + 6 * Y))
    (hHV : HV ≤ 1.2 * 10 ^ 12 * (1 + KS) ^ 2 * R ^ 6 + 1.73 * 10 ^ 16 * (1 + KS) * R ^ 5 +
      1201 * Y) :
    Vs ≤ 10 ^ 29 * B ∧ Y ≤ 1.3 * 10 ^ 28 * B ∧ Vs + HV ≤ 10 ^ 32 * B ∧
      2 * (Vs + HV) + (Y + Z) ≤ 10 ^ 36 * B := by
  have m1 := monoB (M := M) (K := KS) (R := R) hM hKS hR (i := 1) (j := 2) (k := 0)
    (by norm_num) (by norm_num) (by norm_num)
  have m2 := monoB (M := M) (K := KS) (R := R) hM hKS hR (i := 1) (j := 3) (k := 0)
    (by norm_num) (by norm_num) (by norm_num)
  have m3 := monoB (M := M) (K := KS) (R := R) hM hKS hR (i := 1) (j := 7) (k := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have m4 := monoB (M := M) (K := KS) (R := R) hM hKS hR (i := 2) (j := 6) (k := 0)
    (by norm_num) (by norm_num) (by norm_num)
  have m5 := monoB (M := M) (K := KS) (R := R) hM hKS hR (i := 1) (j := 5) (k := 0)
    (by norm_num) (by norm_num) (by norm_num)
  have m6 := monoB (M := M) (K := KS) (R := R) hM hKS hR (i := 1) (j := 8) (k := 1)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at m1 m2 m3 m4 m5 m6
  rw [← hB] at m1 m2 m3 m4 m5 m6
  have hY' : Y ≤ 1.3 * 10 ^ 28 * B := by
    rw [hY]
    have e : 1.3 * 10 ^ 28 * (1 + M) * (1 + KS) * R ^ 7 = 1.3 * 10 ^ 28 * ((1 + M) * (1 + KS) * R ^ 7) := by
      ring
    rw [e]; exact mul_le_mul_of_nonneg_left m3 (by norm_num)
  have hZ' : Z ≤ 1.4 * 10 ^ 35 * B := by
    rw [hZ]
    have e : 1.4 * 10 ^ 35 * (1 + M) * (1 + KS) * R ^ 8 = 1.4 * 10 ^ 35 * ((1 + M) * (1 + KS) * R ^ 8) := by
      ring
    rw [e]; exact mul_le_mul_of_nonneg_left m6 (by norm_num)
  have i1 : 361 * (1 + KS) * R ^ 2 ≤ 361 * B := by
    have e : 361 * (1 + KS) * R ^ 2 = 361 * ((1 + KS) * R ^ 2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left m1 (by norm_num)
  have i2 : 7.3 * 10 ^ 7 * (1 + KS) * R ^ 3 ≤ 7.3 * 10 ^ 7 * B := by
    have e : 7.3 * 10 ^ 7 * (1 + KS) * R ^ 3 = 7.3 * 10 ^ 7 * ((1 + KS) * R ^ 3) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left m2 (by norm_num)
  have i3 : 1.2 * 10 ^ 12 * (1 + KS) ^ 2 * R ^ 6 ≤ 1.2 * 10 ^ 12 * B := by
    have e : 1.2 * 10 ^ 12 * (1 + KS) ^ 2 * R ^ 6 = 1.2 * 10 ^ 12 * ((1 + KS) ^ 2 * R ^ 6) := by
      ring
    rw [e]; exact mul_le_mul_of_nonneg_left m4 (by norm_num)
  have i4 : 1.73 * 10 ^ 16 * (1 + KS) * R ^ 5 ≤ 1.73 * 10 ^ 16 * B := by
    have e : 1.73 * 10 ^ 16 * (1 + KS) * R ^ 5 = 1.73 * 10 ^ 16 * ((1 + KS) * R ^ 5) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left m5 (by norm_num)
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨by linarith, hY', by linarith, by linarith⟩

end WeakRowArith

section WeakRowLemmas

variable {a ν lamS μ P Cq K KN Np KS : ℝ}

lemma expSq_half_one (a : ℝ) : expSq (a * 1 / 2) 1 = exp (a / 2) := by
  unfold expSq; rw [one_pow, mul_one, mul_one]

/-- The centre constant of `ψ_v`: `2N/√(e⁻¹/a) + 5e^{a/2}E_cP(1 + L)(1 + N²) ≤ R`. -/
lemma FinHyp.Cv_le (FH : FinHyp a ν μ P Cq K 0 KN 0 Np) :
    2 * Np / √(exp (-1) * (1 / a)) +
      5 * (expSq (a * 1 / 2) 1 * (Cq * P ^ 2 * exp (-(100 * log P)) * P) *
        ((1 + ν⁻¹) * (1 + Np ^ 2))) ≤ finR a Cq K 0 KN := by
  obtain ⟨-, -, -, -, -, -, -, hR65⟩ := FH.R_bounds
  have hA := FH.A1
  have ha0 := FH.a0
  have hP0 := FH.P0
  have hP1 : 1 ≤ P := by linarith [FH.P1]
  have hL1 := FH.L1
  have hL2 := FH.L2
  obtain ⟨hexp2, -⟩ := FH.exp_bounds
  have f2 := psi_centre ha0 FH.hNp0 FH.hNp
  have hN2 := aux_N2 FH.hKN FH.hNp0 FH.hNp hA
  have hex : expSq (a * 1 / 2) 1 * P ≤ P ^ 3 := by
    rw [expSq_half_one]
    have h1 : exp (a / 2) * P ≤ 120 * P * P := mul_le_mul_of_nonneg_right hexp2 hP0.le
    have h120 : 120 ≤ P := by linarith [FH.P1]
    have h2 : 120 * P * P ≤ P * P * P := by
      have := mul_le_mul_of_nonneg_right h120 (mul_nonneg hP0.le hP0.le)
      linarith
    have e : P ^ 3 = P * P * P := by ring
    linarith
  have hEc : Cq * P ^ 2 * exp (-(100 * log P)) ≤ Cq / P ^ 90 := by
    refine FH.Ec_le.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right FH.hCq FH.μ1
  have hE0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := FH.hCq; positivity
  have he0 : 0 ≤ expSq (a * 1 / 2) 1 * P := (mul_pos (expSq_pos _ _) hP0).le
  have f3 := psi_forcing (by linarith) hL2 he0 hex hE0 hEc hP1 FH.hCq hN2 FH.hKN hA
  have f3' : 5 * (expSq (a * 1 / 2) 1 * (Cq * P ^ 2 * exp (-(100 * log P)) * P) *
      ((1 + ν⁻¹) * (1 + Np ^ 2))) ≤
      5 * (ν⁻¹ * (expSq (a * 1 / 2) 1 * P) * (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) *
        (1 + Np ^ 2)) := by
    have h0 : 0 ≤ expSq (a * 1 / 2) 1 * P * (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) *
        (1 + Np ^ 2) := by
      have : 0 ≤ (1 + ν⁻¹) * (1 + Np ^ 2) := by positivity
      have := mul_nonneg he0 hE0
      positivity
    have h1 : expSq (a * 1 / 2) 1 * P * (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) *
        (1 + Np ^ 2) ≤ ν⁻¹ * (expSq (a * 1 / 2) 1 * P * (Cq * P ^ 2 * exp (-(100 * log P))) *
          (1 + ν⁻¹) * (1 + Np ^ 2)) := le_mul_of_one_le_left h0 hL1
    have e1 : expSq (a * 1 / 2) 1 * (Cq * P ^ 2 * exp (-(100 * log P)) * P) *
        ((1 + ν⁻¹) * (1 + Np ^ 2)) = expSq (a * 1 / 2) 1 * P *
          (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) * (1 + Np ^ 2) := by ring
    have e2 : ν⁻¹ * (expSq (a * 1 / 2) 1 * P) * (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) *
        (1 + Np ^ 2) = ν⁻¹ * (expSq (a * 1 / 2) 1 * P * (Cq * P ^ 2 * exp (-(100 * log P))) *
          (1 + ν⁻¹) * (1 + Np ^ 2)) := by ring
    rw [e1, e2]; linarith
  have k1 := aux_k1 FH.hKN FH.hCq hA
  have hA38 : (a + 1) ^ 38 ≤ (a + 1) ^ 65 := pow_le_pow_right₀ hA (by norm_num)
  have k2 : 34 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 ≤
      3.4 * 10 ^ 11 * (1 + 0) * (1 + KN) ^ 2 * (1 + Cq) * (a + 1) ^ 65 := by
    have h0 : 0 ≤ (1 + Cq) * (1 + KN) ^ 2 := by have := FH.hCq; positivity
    have h1 : (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 ≤ (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 65 :=
      mul_le_mul_of_nonneg_left hA38 h0
    have h2 : 0 ≤ (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 65 := by positivity
    have e1 : 34 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 =
        34 * ((1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38) := by ring
    have e2 : 3.4 * 10 ^ 11 * (1 + 0) * (1 + KN) ^ 2 * (1 + Cq) * (a + 1) ^ 65 =
        3.4 * 10 ^ 11 * ((1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 65) := by ring
    rw [e1, e2]; linarith
  have e3 : 34 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 =
      4 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 + 30 * (1 + Cq) * (1 + KN) ^ 2 * (a + 1) ^ 38 := by
    ring
  linarith

/-- The centre constant of `Ψ`: as in `FinHyp.Psi_le`. -/
lemma FinHyp.Cu_le (FH : FinHyp a ν μ P Cq K 0 KN 0 Np) :
    2 * Np / √(exp (-1) * (1 / a)) + 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 *
      (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) * (1 + Np ^ 2)) ≤ finR a Cq K 0 KN := by
  have h := FH.Psi_le
  unfold clPsiM at h
  have hf0 : 0 ≤ 2 * Np / √(exp (-1) * (1 / a)) + 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 *
      (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + ν⁻¹) * (1 + Np ^ 2)) := by
    have := expSq_pos (a * ν⁻¹ / 2) 1
    have := FH.hNp0
    have := FH.hCq
    have := FH.ν0
    positivity
  have h1 : 1 ≤ 1 + 3 * 10 ^ 9 * a ^ 6 * exp 1 * (1 + 0 * (a + 1) ^ 21) := by
    have := FH.a0
    have : 0 ≤ 3 * 10 ^ 9 * a ^ 6 * exp 1 * (1 + 0 * (a + 1) ^ 21) := by positivity
    linarith
  exact le_trans (le_mul_of_one_le_left hf0 h1) h

/-- The sizes of the weak eigenvalue: `|λ| ≤ 1/2`, `|λ - μ| ≤ 1`, `|λ - μ| ≤ 10⁵(1 + K_S)R/P`. -/
lemma FinHyp.weak_lam (FH : FinHyp a ν μ P Cq K 0 KN 0 Np) (hKS : 0 ≤ KS)
    (hPS2 : 2 * (1 + KS) * (a + 1) ^ 6 ≤ P) (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) :
    |lamS| ≤ 1 / 2 ∧ |lamS - μ| ≤ 1 ∧ |lamS - μ| ≤ 10 ^ 5 * (1 + KS) * finR a Cq K 0 KN / P := by
  have hP0 := FH.P0
  have ha0 := FH.a0
  have hA := FH.A1
  have hμ0 := FH.μ0
  have hR6 := FH.R_poly (k := 6) (by norm_num)
  have hA6 : (a + 1) ^ 6 ≤ finR a Cq K 0 KN := by
    have : (a + 1) ^ 6 ≤ 10 ^ 14 * (a + 1) ^ 6 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
  have hA60 : 0 ≤ (a + 1) ^ 6 := by positivity
  have hμh : μ ≤ 1 / 2 := by
    have h1 := FH.μ_le
    have hb := FH.Pbig'
    have h30 : (a + 1) ^ 6 ≤ (a + 1) ^ 30 := pow_le_pow_right₀ hA (by norm_num)
    have h2 : 2 * (10 ^ 5 * a ^ 6) ≤ P := by
      have : (0 : ℝ) ≤ (a + 1) ^ 30 := by positivity
      linarith
    have h3 : 10 ^ 5 * a ^ 6 / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; linarith
    linarith
  have hlh : |lamS| ≤ 1 / 2 := by
    refine hlS.trans ?_
    rw [div_le_iff₀ hP0]
    have : KS * (a + 1) ^ 6 ≤ (1 + KS) * (a + 1) ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) hA60
    linarith
  have hsub : |lamS - μ| ≤ |lamS| + μ := by
    have := abs_sub lamS μ; rwa [abs_of_pos hμ0] at this
  refine ⟨hlh, by linarith, hsub.trans ?_⟩
  have h2 := FH.μ_le
  have h3 : |lamS| + μ ≤ (KS * (a + 1) ^ 6 + 10 ^ 5 * (a + 1) ^ 6) / P := by
    rw [add_div]
    have : 10 ^ 5 * a ^ 6 / P ≤ 10 ^ 5 * (a + 1) ^ 6 / P :=
      div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  have h4 : KS * (a + 1) ^ 6 + 10 ^ 5 * (a + 1) ^ 6 ≤ 10 ^ 5 * (1 + KS) * finR a Cq K 0 KN := by
    have i1 : KS * (a + 1) ^ 6 ≤ KS * finR a Cq K 0 KN := mul_le_mul_of_nonneg_left hA6 hKS
    have i2 : 10 ^ 5 * (a + 1) ^ 6 ≤ 10 ^ 5 * finR a Cq K 0 KN :=
      mul_le_mul_of_nonneg_left hA6 (by norm_num)
    have i3 : 0 ≤ KS * finR a Cq K 0 KN := by
      have : 0 ≤ finR a Cq K 0 KN := le_trans hA60 hA6
      positivity
    have e : 10 ^ 5 * (1 + KS) * finR a Cq K 0 KN =
        10 ^ 5 * finR a Cq K 0 KN + 10 ^ 5 * (KS * finR a Cq K 0 KN) := by ring
    linarith
  exact h3.trans (div_le_div_of_nonneg_right h4 hP0.le)

/-- The cold temperature constant. -/
lemma coldv_final {V C Fa R KS A6 : ℝ} (hV : V ≤ C * Fa) (hC : C ≤ R)
    (hF : Fa ≤ 361 * (1 + KS) * A6) (hA : A6 ≤ R) (hF0 : 0 ≤ Fa) (hKS : 0 ≤ KS) (hA0 : 0 ≤ A6) :
    V ≤ 361 * (1 + KS) * R ^ 2 := by
  have hR0 : 0 ≤ R := hA0.trans hA
  have h1 : C * Fa ≤ R * (361 * (1 + KS) * A6) := mul_le_mul hC hF hF0 hR0
  have h2 : R * (361 * (1 + KS) * A6) ≤ R * (361 * (1 + KS) * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by positivity)) hR0
  have e : R * (361 * (1 + KS) * R) = 361 * (1 + KS) * R ^ 2 := by ring
  linarith

/-- The cold fuel constant. -/
lemma coldu_final {U R g1 e l x2 L es g P KS : ℝ} (hU : U ≤ R * (g1 + e * l * x2 * L * es))
    (hR : 1 ≤ R) (he : e ≤ 3) (he0 : 0 ≤ e) (hl0 : 0 ≤ l) (hl : l ≤ 10 ^ 5 * (1 + KS) * R / P)
    (hx2 : x2 ≤ 1) (hx20 : 0 ≤ x2) (hL : L ≤ 2) (hL0 : 0 ≤ L) (hes : es = 1 / g) (hg : 0 < g)
    (hg1 : 0 ≤ g1) (hP : 0 < P) (hKS : 0 ≤ KS) :
    U ≤ 6 * 10 ^ 5 * (1 + KS) * R ^ 2 * (g1 + 1 / (P * g)) := by
  have hR0 : 0 ≤ R := by linarith
  have hes0 : 0 ≤ es := by rw [hes]; positivity
  have k1 : e * l * x2 * L * es ≤ 3 * (10 ^ 5 * (1 + KS) * R / P) * 1 * 2 * es := by
    have h1 : e * l ≤ 3 * (10 ^ 5 * (1 + KS) * R / P) := mul_le_mul he hl hl0 (by norm_num)
    have h2 : e * l * x2 ≤ 3 * (10 ^ 5 * (1 + KS) * R / P) * 1 :=
      mul_le_mul h1 hx2 hx20 (by positivity)
    have h3 : e * l * x2 * L ≤ 3 * (10 ^ 5 * (1 + KS) * R / P) * 1 * 2 :=
      mul_le_mul h2 hL hL0 (by positivity)
    exact mul_le_mul_of_nonneg_right h3 hes0
  have e1 : 3 * (10 ^ 5 * (1 + KS) * R / P) * 1 * 2 * es =
      6 * 10 ^ 5 * (1 + KS) * R * (1 / (P * g)) := by
    rw [hes]; field_simp; norm_num
  have hq0 : 0 ≤ 1 / (P * g) := by positivity
  have k2 : R * (g1 + e * l * x2 * L * es) ≤
      R * (g1 + 6 * 10 ^ 5 * (1 + KS) * R * (1 / (P * g))) :=
    mul_le_mul_of_nonneg_left (by linarith) hR0
  have hK1 : 1 ≤ 6 * 10 ^ 5 * (1 + KS) := by nlinarith
  have i1 : R * g1 ≤ 6 * 10 ^ 5 * (1 + KS) * R * (R * g1) := by
    have h0 : 0 ≤ R * g1 := mul_nonneg hR0 hg1
    have h1 : 1 ≤ 6 * 10 ^ 5 * (1 + KS) * R := by nlinarith
    exact le_mul_of_one_le_left h0 h1
  have e2 : 6 * 10 ^ 5 * (1 + KS) * R ^ 2 * (g1 + 1 / (P * g)) =
      6 * 10 ^ 5 * (1 + KS) * R * (R * g1) + R * (6 * 10 ^ 5 * (1 + KS) * R * (1 / (P * g))) := by
    ring
  have e3 : R * (g1 + 6 * 10 ^ 5 * (1 + KS) * R * (1 / (P * g))) =
      R * g1 + R * (6 * 10 ^ 5 * (1 + KS) * R * (1 / (P * g))) := by ring
  rw [e2]
  linarith

/-- `|u| ≤ 2|v| + |ς|` from `u = Lv - ς`, `L ≤ 2`. -/
lemma u_from_sigma {ν x y : ℝ} (hν : 0 < ν) (hL : ν⁻¹ ≤ 2) :
    |x| ≤ 2 * |y| + |-x + ν⁻¹ * y| := by
  have e : x = ν⁻¹ * y - (-x + ν⁻¹ * y) := by ring
  have k1 := abs_sub (ν⁻¹ * y) (-x + ν⁻¹ * y)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hν), ← e] at k1
  have k2 : ν⁻¹ * |y| ≤ 2 * |y| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)
  linarith

/-- The mean value bound `|f(x)| ≤ |f(x₀)| + C(x - x₀)`. -/
lemma mv_bound {f f' : ℝ → ℝ} {x₀ x C : ℝ} (hx : x₀ ≤ x) (hC : 0 ≤ C)
    (hd : ∀ t ∈ Icc x₀ x, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc x₀ x, |f' t| ≤ C) :
    |f x| ≤ |f x₀| + C * (x - x₀) := by
  have hmv := abs_sub_le_of_abs_deriv_le (f := f) (f' := f') (g := fun t => C * t)
    (g' := fun _ => C) hx hd (fun t _ => by simpa using (hasDerivAt_id t).const_mul C) hb
  have k3 := abs_sub_abs_le_abs_sub (f x) (f x₀)
  have e : C * x - C * x₀ = C * (x - x₀) := by ring
  linarith

end WeakRowLemmas

section WeakRowCore

variable {a ν lamS μ P Cq K KN Np KS : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `uc8:weakrow`** for a row with `|λ| ≤ K_S(a + 1)⁶/P` under `FinHyp`. -/
theorem weak_row_pointwise_core (R : RowODE a ν lamS μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (FH : FinHyp a ν μ P Cq K 0 KN 0 Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a) (hKS : 0 ≤ KS) (hPS2 : 2 * (1 + KS) * (a + 1) ^ 6 ≤ P)
    (hlS : |lamS| ≤ KS * (a + 1) ^ 6 / P) :
    (∀ x ∈ Icc 0 (stripX P (-(100 * log P))), |v x| ≤ clNW a Cq K KN KS ∧
        |u x| ≤ clNW a Cq K KN KS * (gw (a * (ν⁻¹ - 1)) x + 1 / (P * gw a x))) ∧
    (∀ x ∈ Icc (stripX P (-(100 * log P))) (stripX P (100 * log P)),
        |u x| + |v x| ≤ clNW a Cq K KN KS ∧ |-u x + ν⁻¹ * v x| ≤ clNW a Cq K KN KS / P) ∧
    (∀ x ≥ stripX P (100 * log P), |v x| ≤ clNW a Cq K KN KS * (1 + x) ∧
        |u x| ≤ clNW a Cq K KN KS * (1 + x) ^ 5) := by
  have hA6p : 0 ≤ (1 + KS) * (a + 1) ^ 6 := by have := FH.A1; positivity
  have hPS : (1 + KS) * (a + 1) ^ 6 ≤ P := by linarith
  have hreg := FH.regime
  have hl1 := FH.lamS_le hKS hPS hlS
  have hlama : |lamS| ≤ a / 16 := by linarith [FH.ha]
  obtain ⟨hα₁, hα23, hθ, -, hc, hCV, has, hP5, hPa, hfsmall, -⟩ :=
    coef_conditions hreg FH.hK FH.hCq hl1 FH.hPD
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ :=
    nu_conditions FH.hν1 FH.hν2 FH.ha haν FH.μ0.le FH.μ1
  have hθw := FH.thetaW hl1
  obtain ⟨hDI1, hDI2⟩ := weak_direct_inputs R H G FH.hNp0 hu hu2 hv hv2 FH.hK hK hlama FH.μ1
    hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθw
  -- the hot package (before the context grows)
  have hS : ∀ t ≥ stripX P (100 * log P), |v t| ≤ clSvW a ν P Cq lamS Np K * (1 + t) :=
    fun t ht => hDI1 t (le_trans (by
      obtain ⟨hξ1, -, -⟩ := xi_plus_facts H
      obtain ⟨hm0, -⟩ := xi_minus_facts H
      unfold stripX
      have hP0 := FH.P0
      have hl0 : 0 ≤ log P := Real.log_nonneg (by linarith [FH.P1])
      have : (-(100 * log P) - innerC0) / P ≤ (100 * log P - innerC0) / P :=
        div_le_div_of_nonneg_right (by linarith) hP0.le
      linarith) ht)
  obtain ⟨hSv0, hSg0⟩ := FH.weak_nonneg (lamS := lamS)
  obtain ⟨hslH, hςH, -⟩ := actual_hot_package
    (Φ := (|-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| +
        18 * ν⁻¹ * clSvW a ν P Cq lamS Np K) * clRho ν P +
      (|-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| +
        6 * ν⁻¹ * clSvW a ν P Cq lamS Np K) * clTau P / (2 * a))
    R H G hSv0 hS rfl (by unfold clRho clTau; ring) hlama FH.μ1 hcond hcond2 hcond3 hcond4 hfsmall
  have hsl := actual_strip_slope R H hu hu2 hv hv2
    (fun η hη => le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hDI2 η hη))
    (by linarith [hc]) has
  have hςs := strip_sigma_xi H
    (fun η hη => le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hDI2 η hη))
  clear hDI1 hDI2 hα₁ hα23 hθ hc hCV has hP5 hPa hfsmall hcond hcond2 hcond3 hcond4 hθw hK
  -- sizes
  have hSg := FH.SgbW_le hKS hPS hlS
  have hSv := FH.SvW_le hKS hlS
  have hKb := FH.KbarW_le hKS hPS hlS
  obtain ⟨hR1, -, -, -, hN, -, -, -⟩ := FH.R_bounds
  have hR6 := FH.R_poly (k := 6) (by norm_num)
  have hA0 : 0 ≤ (a + 1) ^ 6 := by have := FH.A1; positivity
  have hA6 : (a + 1) ^ 6 ≤ finR a Cq K 0 KN := by
    have : (a + 1) ^ 6 ≤ 10 ^ 14 * (a + 1) ^ 6 := le_mul_of_one_le_left hA0 (by norm_num)
    linarith
  have hP0 := FH.P0
  have hP1 : 1 ≤ P := by linarith [FH.P1]
  have ha0 := FH.a0
  have ha1 : 1 ≤ a := by linarith [FH.ha]
  have hν0 := FH.ν0
  have hL2 := FH.L2
  obtain ⟨hexp2, -⟩ := FH.exp_bounds
  obtain ⟨hm0, -⟩ := xi_minus_facts H
  obtain ⟨hX1, hrX⟩ := xi_minus_le_one H
  have hm0' : 0 < stripX P (-(100 * log P)) := lt_of_lt_of_le (by positivity) hrX
  have hlen1 : stripX P (100 * log P) - stripX P (-(100 * log P)) ≤ 1 := by
    have hlen : stripX P (100 * log P) - stripX P (-(100 * log P)) = 200 * log P / P := by
      unfold stripX; field_simp; ring
    have := log_cut_small (P_large H.ha H.hPa.1)
    rw [hlen, div_le_one hP0]; linarith
  have hXp : stripX P (-(100 * log P)) ≤ stripX P (100 * log P) := by
    have hlen : stripX P (100 * log P) - stripX P (-(100 * log P)) = 200 * log P / P := by
      unfold stripX; field_simp; ring
    have : 0 ≤ 200 * log P / P := div_nonneg (by
      have := Real.log_nonneg hP1; linarith) hP0.le
    linarith
  -- **cold side**
  have hCv := FH.Cv_le
  have hCu := FH.Cu_le
  obtain ⟨-, hℓ1, hℓP⟩ := FH.weak_lam hKS hPS2 hlS
  have hcv := weak_cold_v R H FH.hNp0 hu hu2 hv hv2 hl1
  have hcu := weak_cold_u R H FH.hNp0 hu hu2 hv hv2 hℓ1
  have hVc : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      |v x| ≤ 361 * (1 + KS) * finR a Cq K 0 KN ^ 2 := by
    intro x hx
    have hF0 : 0 ≤ 1 + exp 1 * |lamS| * coldK a 1 (fun _ => 1) x := by
      have := coldK_nonneg (a := a) (L := 1) zero_le_one hx.1 (φ := fun _ => (1 : ℝ))
        fun _ _ => zero_le_one
      positivity
    exact coldv_final (hcv x hx) hCv (coldv_factor ha0 hP0 hKS hexp2 hlS hx.1 (hx.2.trans hX1))
      hA6 hF0 hKS hA0
  have hUc : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), |u x| ≤
      6 * 10 ^ 5 * (1 + KS) * finR a Cq K 0 KN ^ 2 *
        (gw (a * (ν⁻¹ - 1)) x + 1 / (P * gw a x)) := by
    intro x hx
    have hF0 : 0 ≤ 1 + exp 1 * |lamS - μ| * coldK a ν⁻¹ (fun _ => 1) x := by
      have := coldK_nonneg (a := a) (L := ν⁻¹) (inv_pos.mpr hν0).le hx.1
        (φ := fun _ => (1 : ℝ)) fun _ _ => zero_le_one
      positivity
    have h2 : |psiT a ν u x| ≤
        finR a Cq K 0 KN * (1 + exp 1 * |lamS - μ| * coldK a ν⁻¹ (fun _ => 1) x) :=
      (hcu x hx).trans (mul_le_mul_of_nonneg_right hCu hF0)
    have h3 := cold_u_from_psi ha0 hν0 hx.1 (by linarith) h2
    have hx1 : x ≤ 1 := hx.2.trans hX1
    have he3 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hes : expSq (a / 2) x = 1 / gw a x := by
      have := expSq_mul_gw a x
      have hg := gw_pos a x
      field_simp
      linarith
    exact coldu_final h3 hR1 he3 (exp_pos 1).le (abs_nonneg _) hℓP (pow_le_one₀ hx.1 hx1)
      (sq_nonneg x) hL2 (inv_pos.mpr hν0).le hes (gw_pos a x) (gw_pos _ x).le hP0 hKS
  -- **strip**
  have hgi : 1 / gw a 1 ≤ 120 * P := by
    have hg1 : gw a 1 = exp (-(a / 2)) := by rw [gw, one_pow, mul_one, neg_div]
    rw [hg1, one_div, ← exp_neg, neg_neg]; exact hexp2
  have hEcP0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) * P := by have := FH.hCq; positivity
  have hSl := slope_arith ha1 FH.hν2.le hν0.le hP0 hR1 hKS hA6 hlS FH.μ_le FH.μ0.le hEcP0
    FH.Ec_R.2 (by positivity) hN hL2 (gw_pos a 1) hgi hSg0 hSg
  set Y : ℝ := 1.3 * 10 ^ 28 * (1 + clM4) * (1 + KS) * finR a Cq K 0 KN ^ 7 with hYdef
  have hY0 : 0 ≤ Y := by rw [hYdef]; have := clM4_nonneg; positivity
  have hsl0 : 0 ≤ 7.3 * 10 ^ 7 * (1 + KS) * finR a Cq K 0 KN ^ 3 + 6 * Y := by positivity
  have hVs : ∀ ξ ∈ Icc (stripX P (-(100 * log P))) (stripX P (100 * log P)),
      |v ξ| ≤ 361 * (1 + KS) * finR a Cq K 0 KN ^ 2 +
        (7.3 * 10 ^ 7 * (1 + KS) * finR a Cq K 0 KN ^ 3 + 6 * Y) := by
    intro ξ hξ
    have h1 := mv_bound (f := v) (f' := v') hξ.1 hsl0
      (fun t ht => R.dv t (lt_of_lt_of_le hm0' ht.1))
      (fun t ht => (hsl t ⟨ht.1, ht.2.trans hξ.2⟩).trans hSl)
    have h2 := hVc (stripX P (-(100 * log P))) ⟨hm0, le_rfl⟩
    have h3 : (7.3 * 10 ^ 7 * (1 + KS) * finR a Cq K 0 KN ^ 3 + 6 * Y) *
        (ξ - stripX P (-(100 * log P))) ≤
        7.3 * 10 ^ 7 * (1 + KS) * finR a Cq K 0 KN ^ 3 + 6 * Y :=
      mul_le_of_le_one_right hsl0 (by linarith [hξ.2])
    linarith
  -- **hot side**
  have hAp : |-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| ≤
      clC1 a ν P K * clX a ν P Cq lamS Np + clC2 a ν P K lamS * clSvW a ν P Cq lamS Np K :=
    hςs _ ⟨hXp, le_rfl⟩
  have hKh := Kh_le (Φ := (|-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| +
        18 * ν⁻¹ * clSvW a ν P Cq lamS Np K) * clRho ν P +
      (|-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| +
        6 * ν⁻¹ * clSvW a ν P Cq lamS Np K) * clTau P / (2 * a))
    ha0 FH.hν1 FH.hν2 hP0 hSv0 hAp rfl
  have hρ0 : 0 ≤ clRho ν P := clRho_nonneg hν0.le hP0.le
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hHV := hot_slope_arith (ρ := clRho ν P) (τ := clTau P) ha1 hν0 hL2 hP1 hR1 hKS hA6 hlS
    hSv0 hSv (abs_nonneg _) hAp hSg hρ0 (clRho_le hreg) hτ0 (clTau_le hreg)
  set HV := 1.2 * 10 ^ 12 * (1 + KS) ^ 2 * finR a Cq K 0 KN ^ 6 +
    1.73 * 10 ^ 16 * (1 + KS) * finR a Cq K 0 KN ^ 5 + 1201 * Y with hHVdef
  have hHV0 : 0 ≤ HV := by rw [hHVdef]; positivity
  set Vs := 361 * (1 + KS) * finR a Cq K 0 KN ^ 2 +
    (7.3 * 10 ^ 7 * (1 + KS) * finR a Cq K 0 KN ^ 3 + 6 * Y) with hVsdef
  have hVs0 : 0 ≤ Vs := by rw [hVsdef]; positivity
  have hvh : ∀ x ≥ stripX P (100 * log P), |v x| ≤ (Vs + HV) * (1 + x) := by
    intro x hx
    have h1 := mv_bound (f := v) (f' := v') hx hHV0
      (fun t ht => R.dv t (by linarith [ht.1, hm0', hXp]))
      (fun t ht => (hslH t ht.1).trans hHV)
    have h2 := hVs (stripX P (100 * log P)) ⟨hXp, le_rfl⟩
    have hx0 : 0 ≤ x := by linarith
    have h3 : HV * (x - stripX P (100 * log P)) ≤ HV * x :=
      mul_le_mul_of_nonneg_left (by linarith) hHV0
    have e : (Vs + HV) * (1 + x) = Vs + Vs * x + HV + HV * x := by ring
    have h4 : 0 ≤ Vs * x := mul_nonneg hVs0 hx0
    rw [e]; linarith
  set Z : ℝ := 1.4 * 10 ^ 35 * (1 + clM4) * (1 + KS) * finR a Cq K 0 KN ^ 8 with hZdef
  have hςh : ∀ x ≥ stripX P (100 * log P), |-u x + ν⁻¹ * v x| ≤ (Y + Z) * (1 + x) ^ 5 := by
    intro x hx
    have h1 := hςH x hx
    have hx0 : 0 ≤ x := by linarith
    have hx5 : 1 ≤ (1 + x) ^ 5 := one_le_pow₀ (by linarith)
    have hApY : |-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| ≤ Y :=
      (hAp.trans hSg).trans (div_le_self hY0 hP1)
    have hZ0 : 0 ≤ Z := by rw [hZdef]; have := clM4_nonneg; positivity
    have hKZ : clKhS a ν P * clSvW a ν P Cq lamS Np K +
        clKhG a ν P * (clC1 a ν P K * clX a ν P Cq lamS Np +
          clC2 a ν P K lamS * clSvW a ν P Cq lamS Np K) ≤ Z := by
      have h2 : 1 ≤ P * √P := by
        have : 1 ≤ √P := by
          rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
        nlinarith
      exact hKb.trans (div_le_self hZ0 h2)
    have k1 := mul_le_mul_of_nonneg_right (hKh.trans hKZ) (by positivity : (0 : ℝ) ≤ (1 + x) ^ 5)
    have k2 := hApY.trans (le_mul_of_one_le_right hY0 hx5)
    have e : (Y + Z) * (1 + x) ^ 5 = Y * (1 + x) ^ 5 + Z * (1 + x) ^ 5 := by ring
    rw [e]
    linarith
  -- **the final constants**
  obtain ⟨f1, f2, f3, f4⟩ := hot_final_arith (B := (1 + clM4) * (1 + KS) ^ 2 * finR a Cq K 0 KN ^ 8)
    rfl clM4_nonneg hKS hR1 hYdef hZdef le_rfl le_rfl
  have hNWdef : clNW a Cq K KN KS =
      10 ^ 36 * ((1 + clM4) * (1 + KS) ^ 2 * finR a Cq K 0 KN ^ 8) := by
    unfold clNW; ring
  have hB1 : 1 ≤ (1 + clM4) * (1 + KS) ^ 2 * finR a Cq K 0 KN ^ 8 := by
    have := clM4_nonneg
    have h1 : 1 ≤ (1 + KS) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ finR a Cq K 0 KN ^ 8 := one_le_pow₀ hR1
    have h3 : 1 ≤ (1 + clM4) * (1 + KS) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) h1
    exact one_le_mul_of_one_le_of_one_le h3 h2
  set B := (1 + clM4) * (1 + KS) ^ 2 * finR a Cq K 0 KN ^ 8 with hBdef
  have hB0 : 0 ≤ B := by linarith
  rw [hNWdef]
  have mono1 : 361 * (1 + KS) * finR a Cq K 0 KN ^ 2 ≤ Vs := by rw [hVsdef]; linarith
  have m2 : 6 * 10 ^ 5 * (1 + KS) * finR a Cq K 0 KN ^ 2 ≤ 10 ^ 36 * B := by
    have m := monoB (M := clM4) (K := KS) (R := finR a Cq K 0 KN) clM4_nonneg hKS hR1
      (i := 1) (j := 2) (k := 0) (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_zero, one_mul, pow_one] at m
    rw [← hBdef] at m
    have e : 6 * 10 ^ 5 * (1 + KS) * finR a Cq K 0 KN ^ 2 =
        6 * 10 ^ 5 * ((1 + KS) * finR a Cq K 0 KN ^ 2) := by ring
    rw [e]; linarith
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · -- cold temperature
    have := hVc x hx
    linarith
  · -- cold fuel
    have h3 : 0 ≤ gw (a * (ν⁻¹ - 1)) x + 1 / (P * gw a x) := by
      have := gw_pos (a * (ν⁻¹ - 1)) x
      have := gw_pos a x
      positivity
    exact (hUc x hx).trans (mul_le_mul_of_nonneg_right m2 h3)
  · -- strip values
    have h1 := hVs x hx
    have h2 := hςs x hx
    have h3 := u_from_sigma (x := u x) (y := v x) hν0 hL2
    have h4 : clC1 a ν P K * clX a ν P Cq lamS Np + clC2 a ν P K lamS * clSvW a ν P Cq lamS Np K ≤
        Y := hSg.trans (div_le_self hY0 hP1)
    linarith
  · -- strip `ς`
    have h1 := (hςs x hx).trans hSg
    have h2 : Y / P ≤ 10 ^ 36 * B / P := div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  · -- hot temperature
    have h1 := hvh x hx
    have hx0 : 0 ≤ 1 + x := by linarith
    have h2 : (Vs + HV) * (1 + x) ≤ 10 ^ 36 * B * (1 + x) :=
      mul_le_mul_of_nonneg_right (by linarith) hx0
    linarith
  · -- hot fuel
    have h1 := hvh x hx
    have h2 := hςh x hx
    have hx1 : 1 + x ≤ (1 + x) ^ 5 := by
      have : 1 ≤ 1 + x := by linarith
      calc 1 + x = (1 + x) ^ 1 := (pow_one _).symm
        _ ≤ (1 + x) ^ 5 := pow_le_pow_right₀ this (by norm_num)
    have h3 := u_from_sigma (x := u x) (y := v x) hν0 hL2
    have hVH0 : 0 ≤ Vs + HV := by linarith
    have h4 : 2 * ((Vs + HV) * (1 + x)) ≤ 2 * (Vs + HV) * (1 + x) ^ 5 := by
      have := mul_le_mul_of_nonneg_left hx1 hVH0
      linarith
    have h5 : (2 * (Vs + HV) + (Y + Z)) * (1 + x) ^ 5 ≤ 10 ^ 36 * B * (1 + x) ^ 5 :=
      mul_le_mul_of_nonneg_right f4 (pow_nonneg (by linarith [hm0', hXp]) 5)
    have e : (2 * (Vs + HV) + (Y + Z)) * (1 + x) ^ 5 =
        2 * (Vs + HV) * (1 + x) ^ 5 + (Y + Z) * (1 + x) ^ 5 := by ring
    linarith

end WeakRowCore

end ThermoBlowup
