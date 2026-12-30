/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 14: Lemma `directv4:lem:cold` for
the actual row.

* `coldK_one_le`: `𝒦1(ξ) ≤ ξ²Le^{aLξ²/2}`.
* `mu_coldK_le`: `μ𝒦1(ξ₋) ≤ 3·10⁹a⁶` from `μ ≤ 10⁵a⁶P^{-L}` and `Pe^{-a/2} ≥ 1/120`.
* `actual_cold_lemma`: if `|λ - μ| ≤ C₀μ ≤ 1`, then on `[0, ξ₋]`
  `|Ψ| ≤ (1 + 3·10⁹a⁶eC₀)(2N√(ea) + 5G)`, `G = Le^{aL/2}E_c(1 + L)(1 + N²)`,
  `E_c = C_qP²e^{-Z}` (the paper's `(1 + 12eC₀)(Ca^{1/4} + N(a)P^{L+2-M})‖ψ‖`, with a cruder
  but still polynomial bound on `μ𝒦(ξ₋)`).
-/
import ThermoBlowup.ActualB13

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `𝒦1(ξ) ≤ ξ²Le^{aLξ²/2}`. -/
lemma coldK_one_le {a L ξ : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) :
    coldK a L (fun _ => 1) ξ ≤ ξ ^ 2 * L * expSq (a * L / 2) ξ := by
  have h := coldK_le (a := a) (L := L) ha hL hξ (φ := fun _ => (1 : ℝ)) continuous_const
    fun _ _ => zero_le_one
  have hI : ∫ s in (0 : ℝ)..ξ, gw (a * L) s * 1 ≤ ξ := by
    have hc : Continuous fun s => gw (a * L) s * (1 : ℝ) :=
      (continuous_gw (a * L)).mul continuous_const
    have h1 : ∫ s in (0 : ℝ)..ξ, gw (a * L) s * 1 ≤ ∫ _ in (0 : ℝ)..ξ, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hξ (hc.intervalIntegrable 0 ξ) intervalIntegrable_const
        (fun s _ => by rw [mul_one]; exact gw_le_one' (mul_nonneg ha hL) s)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  have h2 : 0 ≤ ξ * (L * expSq (a * L / 2) ξ) := by have := expSq_pos (a * L / 2) ξ; positivity
  calc coldK a L (fun _ => 1) ξ ≤ ξ * (L * expSq (a * L / 2) ξ) * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * 1 := h
    _ ≤ ξ * (L * expSq (a * L / 2) ξ) * ξ := mul_le_mul_of_nonneg_left hI h2
    _ = ξ ^ 2 * L * expSq (a * L / 2) ξ := by ring

section ColdActual

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `ξ₋ ≤ 1` and `1/a ≤ ξ₋`. -/
lemma xi_minus_le_one (H : DirectHyp a ν μ P innerC0 Cq E F f f') :
    stripX P (-(100 * log P)) ≤ 1 ∧ 1 / a ≤ stripX P (-(100 * log P)) := by
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hZP := log_cut_small hPl
  have hl1 := one_le_log_of_large hPl
  have hc := innerC0_bounds
  have ha0 : 0 < a := by linarith [H.ha]
  unfold stripX
  constructor
  · have : (-(100 * log P) - innerC0) / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hP0.le
    linarith
  · have h1 : -(1 / 2) ≤ (-(100 * log P) - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith
    have h2 : 1 / a ≤ 1 / 400 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith [H.ha]
    linarith

/-- **`μ𝒦(ξ₋)` is polynomially bounded**: `μ𝒦1(ξ₋) ≤ 3·10⁹a⁶`. -/
lemma mu_coldK_le (H : DirectHyp a ν μ P innerC0 Cq E F f f') :
    μ * coldK a ν⁻¹ (fun _ => 1) (stripX P (-(100 * log P))) ≤ 3 * 10 ^ 9 * a ^ 6 := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  obtain ⟨hX1, -⟩ := xi_minus_le_one H
  obtain ⟨hX0, -⟩ := xi_minus_facts H
  set X := stripX P (-(100 * log P))
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  have hK := coldK_one_le (a := a) (L := ν⁻¹) ha0.le (by positivity) hX0
  have hK1 : X ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) X ≤ ν⁻¹ * exp (a / 2) ^ ν⁻¹ := by
    have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
    have he : expSq (a * ν⁻¹ / 2) X ≤ exp (a / 2) ^ ν⁻¹ := by
      unfold expSq
      rw [← Real.exp_mul]
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hX2 (by positivity : (0 : ℝ) ≤ a * ν⁻¹ / 2)
      nlinarith
    have hE0 := expSq_pos (a * ν⁻¹ / 2) X
    calc X ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) X ≤ 1 * ν⁻¹ * expSq (a * ν⁻¹ / 2) X := by
          gcongr
      _ ≤ ν⁻¹ * exp (a / 2) ^ ν⁻¹ := by rw [one_mul]; gcongr
  -- `μ ≤ 10⁵a⁶P^{-L}` and `(e^{a/2}/P)^L ≤ 120^L ≤ 120²`
  have hμ := H.hμ.2
  have hratio : exp (a / 2) / P ≤ 120 := by
    have h := H.hm1.1
    rw [div_le_iff₀ hP0]
    have e : exp (a / 2) * (P * exp (-(a / 2))) = P := by
      rw [mul_comm P, ← mul_assoc, ← exp_add]; simp
    nlinarith [exp_pos (a / 2)]
  have hpow : (exp (a / 2) / P) ^ ν⁻¹ ≤ 120 ^ (2 : ℝ) := by
    calc (exp (a / 2) / P) ^ ν⁻¹ ≤ 120 ^ ν⁻¹ :=
          Real.rpow_le_rpow (by positivity) hratio (by positivity)
      _ ≤ 120 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
  have h120 : (120 : ℝ) ^ (2 : ℝ) = 14400 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hsplit : P ^ (-(1 / ν)) * exp (a / 2) ^ ν⁻¹ = (exp (a / 2) / P) ^ ν⁻¹ := by
    rw [Real.div_rpow (by positivity) hP0.le, Real.rpow_neg hP0.le, one_div]
    field_simp
  calc μ * coldK a ν⁻¹ (fun _ => 1) X ≤ μ * (ν⁻¹ * exp (a / 2) ^ ν⁻¹) :=
        mul_le_mul_of_nonneg_left (hK.trans hK1) hμ0
    _ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) * (ν⁻¹ * exp (a / 2) ^ ν⁻¹) :=
        mul_le_mul_of_nonneg_right hμ (by positivity)
    _ = 10 ^ 5 * a ^ 6 * ν⁻¹ * (P ^ (-(1 / ν)) * exp (a / 2) ^ ν⁻¹) := by ring
    _ ≤ 10 ^ 5 * a ^ 6 * 2 * 14400 := by
        rw [hsplit]
        have := hpow.trans h120.le
        gcongr
    _ ≤ 3 * 10 ^ 9 * a ^ 6 := by nlinarith [pow_nonneg ha0.le 6]

set_option maxHeartbeats 1000000 in
/-- **Lemma `directv4:lem:cold` for the actual row.** -/
theorem actual_cold_lemma (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {Np : ℝ} (hNp : 0 ≤ Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hℓ : |lam - μ| ≤ C₀ * μ) (hC₀μ : C₀ * μ ≤ 1) :
    ∀ ξ ∈ Icc 0 (stripX P (-(100 * log P))), |psiT a ν u ξ| ≤
      (1 + 3 * 10 ^ 9 * a ^ 6 * exp 1 * C₀) * (2 * Np / √(exp (-1) * (1 / a)) +
        5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(100 * log P))) *
          (1 + ν⁻¹) * (1 + Np ^ 2))) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  obtain ⟨hX1, hrX⟩ := xi_minus_le_one H
  obtain ⟨hX0, -⟩ := xi_minus_facts H
  set X := stripX P (-(100 * log P)) with hXdef
  set Ec := Cq * P ^ 2 * exp (-(100 * log P)) with hEcdef
  have hEc : ∀ x ∈ Icc 0 X, 0 ≤ E x ∧ E x ≤ Ec := fun x hx =>
    ⟨(H.hE x hx.1).1, H.hH4 x hx⟩
  have hEc0 : 0 ≤ Ec := le_trans (hEc 0 ⟨le_rfl, hX0⟩).1 (hEc 0 ⟨le_rfl, hX0⟩).2
  have hℓ1 : |lam - μ| ≤ 1 := hℓ.trans hC₀μ
  -- the Volterra equation in the form `Ψ = Ψ(0) + ℓ𝒦Ψ - g`
  set g : ℝ → ℝ := coldK a ν⁻¹ (fun s => hRat a ν s * E (max s 0) *
    (-u (max s 0) + ν⁻¹ * v (max s 0))) with hgdef
  have hgc : Continuous fun s => hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)) :=
    ((continuous_hRat a ν).mul (continuous_ext0 H.hEc)).mul
      ((continuous_ext0 R.cu).neg.add (continuous_const.mul (continuous_ext0 R.cv)))
  have heq : ∀ ξ ∈ Icc 0 X, psiT a ν u ξ =
      psiT a ν u 0 + (lam - μ) * coldK a ν⁻¹ (psiT a ν u) ξ - g ξ := by
    intro ξ hξ
    have h := R.psi_volterra hν0 H.hEc hξ.1
    have hsplit : coldK a ν⁻¹ (fun s => (lam - μ) * psiT a ν u s - hRat a ν s * E (max s 0) *
        (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ =
        (lam - μ) * coldK a ν⁻¹ (psiT a ν u) ξ - g ξ := by
      rw [← coldK_const_mul]
      exact coldK_sub (Φ := fun s => (lam - μ) * psiT a ν u s)
        (Ψ := fun s => hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)))
        (continuous_const.mul (continuous_psiT R.cu)) hgc ξ
    rw [hsplit] at h
    linarith
  -- the forcing
  obtain ⟨hIu, hIu2⟩ := integral_gw_abs_le ha2 R.cu hu hu2
  obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le ha2 R.cv hv hv2
  set G := ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * Ec * (1 + ν⁻¹) * (1 + Np ^ 2) with hGdef
  have hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G := by
    intro ξ hξ
    have hξ1 : ξ ≤ 1 := hξ.2.trans hX1
    have h := cold_forcing_bound (a := a) (L := ν⁻¹) ha0.le hL0.le hξ.1 hgc
    have hcongr : ∫ s in (0 : ℝ)..ξ, gw (a * ν⁻¹) s *
        |hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))| =
        ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hξ.1] at hs; exact hs.1
      simp only [max_eq_left hs0]
      rw [abs_mul, abs_mul, abs_of_pos (hRat_pos a ν s), abs_of_nonneg (H.hE s hs0).1,
        gw_eq_mul_hRat a ν s]
      ring
    have hbound : ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| ≤
        Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by
      have hc1 : ContinuousOn (fun s => gw a s * |u s|) (Ici 0) :=
        (continuous_gw a).continuousOn.mul R.cu.abs
      have hc2 : ContinuousOn (fun s => gw a s * |v s|) (Ici 0) :=
        (continuous_gw a).continuousOn.mul R.cv.abs
      have hc3 : ContinuousOn (fun s => gw a s * E s * |-u s + ν⁻¹ * v s|) (Ici 0) :=
        ((continuous_gw a).continuousOn.mul H.hEc).mul
          (R.cu.neg.add (continuousOn_const.mul R.cv)).abs
      have hii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Ici 0) → IntervalIntegrable h volume 0 ξ :=
        fun hh => (hh.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ.1
      have hIoi : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioi 0) → (∀ x, 0 ≤ h x) →
          ∫ x in (0 : ℝ)..ξ, h x ≤ ∫ x in Ioi 0, h x := fun hI hh => by
        rw [intervalIntegral.integral_of_le hξ.1]
        exact setIntegral_mono_set hI (Filter.Eventually.of_forall hh)
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      have k1 := (hIoi hIu fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIu2
      have k2 := (hIoi hIv fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIv2
      calc ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| ≤
            ∫ s in (0 : ℝ)..ξ, Ec * (gw a s * |u s| + ν⁻¹ * (gw a s * |v s|)) := by
            refine intervalIntegral.integral_mono_on hξ.1 (hii hc3)
              (((hii hc1).add ((hii hc2).const_mul _)).const_mul _) fun s hs => ?_
            obtain ⟨hE0, hE1⟩ := hEc s ⟨hs.1, hs.2.trans hξ.2⟩
            have hς : |-u s + ν⁻¹ * v s| ≤ |u s| + ν⁻¹ * |v s| := by
              have := abs_add_le (-u s) (ν⁻¹ * v s)
              rwa [abs_neg, abs_mul, abs_of_pos hL0] at this
            have hg := (gw_pos a s).le
            have := mul_le_mul hE1 hς (abs_nonneg _) hEc0
            calc gw a s * E s * |-u s + ν⁻¹ * v s| = gw a s * (E s * |-u s + ν⁻¹ * v s|) := by
                  ring
              _ ≤ gw a s * (Ec * (|u s| + ν⁻¹ * |v s|)) :=
                  mul_le_mul_of_nonneg_left (le_trans
                    (mul_le_mul_of_nonneg_right hE1 (abs_nonneg _)) (by nlinarith)) hg
              _ = Ec * (gw a s * |u s| + ν⁻¹ * (gw a s * |v s|)) := by ring
        _ = Ec * ((∫ s in (0 : ℝ)..ξ, gw a s * |u s|) +
              ν⁻¹ * ∫ s in (0 : ℝ)..ξ, gw a s * |v s|) := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hii hc1) ((hii hc2).const_mul _),
              intervalIntegral.integral_const_mul]
        _ ≤ Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hEc0
            have k3 := mul_le_mul_of_nonneg_left k2 hL0.le
            nlinarith [sq_nonneg Np]
    have hexp : expSq (a * ν⁻¹ / 2) ξ ≤ expSq (a * ν⁻¹ / 2) 1 :=
      expSq_le_expSq (by positivity) hξ.1 hξ1
    rw [hcongr] at h
    calc |g ξ| ≤ ξ * (ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ) *
          ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| := h
      _ ≤ 1 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1) * (Ec * ((1 + ν⁻¹) * (1 + Np ^ 2))) := by
          have hI0 : 0 ≤ ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| :=
            intervalIntegral.integral_nonneg hξ.1 fun s hs => by
              have := (H.hE s hs.1).1
              have := gw_pos a s
              positivity
          have he0 := expSq_pos (a * ν⁻¹ / 2) ξ
          have he1 := expSq_pos (a * ν⁻¹ / 2) 1
          have k1 : ξ * (ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ) ≤ 1 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1) :=
            mul_le_mul hξ1 (mul_le_mul_of_nonneg_left hexp hL0.le) (by positivity) zero_le_one
          exact mul_le_mul k1 hbound hI0 (by positivity)
      _ = G := by rw [hGdef]; ring
  -- the weight `w = m_ν²/m` and the centre interval `[0, 1/a]`
  have hr0 : 0 < 1 / a := by positivity
  have hwlow : ∀ x ∈ Icc 0 (1 / a), exp (-1) ≤ gw (a * (2 * ν⁻¹ - 1)) x := by
    intro x hx
    unfold gw
    apply exp_le_exp.mpr
    have hx2 : x ^ 2 ≤ (1 / a) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
    have h1 : a * (2 * ν⁻¹ - 1) * x ^ 2 ≤ a * 3 * (1 / a) ^ 2 := by
      have : 0 ≤ a * (2 * ν⁻¹ - 1) := mul_nonneg ha0.le (by linarith)
      calc a * (2 * ν⁻¹ - 1) * x ^ 2 ≤ a * (2 * ν⁻¹ - 1) * (1 / a) ^ 2 :=
            mul_le_mul_of_nonneg_left hx2 this
        _ ≤ a * 3 * (1 / a) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha0.le)
              (by positivity)
    have h2 : a * 3 * (1 / a) ^ 2 = 3 / a := by field_simp
    have h3 : 3 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
    linarith
  have hL2' : ∫ x in (0 : ℝ)..(1 / a), gw (a * (2 * ν⁻¹ - 1)) x * psiT a ν u x ^ 2 ≤ Np ^ 2 := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / a), gw (a * (2 * ν⁻¹ - 1)) x * psiT a ν u x ^ 2 =
        ∫ x in (0 : ℝ)..(1 / a), gw a x * u x ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hr0.le] at hs; exact hs.1
      simp only [psiT_of_nonneg hs0]
      unfold gw hRat expSq
      have e : exp (-(a * (2 * ν⁻¹ - 1) * s ^ 2) / 2) * (exp (a * (ν⁻¹ - 1) / 2 * s ^ 2)) ^ 2 =
          exp (-(a * s ^ 2) / 2) := by
        rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
      calc exp (-(a * (2 * ν⁻¹ - 1) * s ^ 2) / 2) * (exp (a * (ν⁻¹ - 1) / 2 * s ^ 2) * u s) ^ 2 =
            (exp (-(a * (2 * ν⁻¹ - 1) * s ^ 2) / 2) * (exp (a * (ν⁻¹ - 1) / 2 * s ^ 2)) ^ 2) *
              u s ^ 2 := by ring
        _ = exp (-(a * s ^ 2) / 2) * u s ^ 2 := by rw [e]
    rw [hcongr, intervalIntegral.integral_of_le hr0.le]
    exact (setIntegral_mono_set hu (Filter.Eventually.of_forall fun x =>
      mul_nonneg (gw_pos a x).le (sq_nonneg _))
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)).trans hu2
  -- the smallness near the centre
  have hK1 := coldK_one_le (a := a) (L := ν⁻¹) ha0.le hL0.le hr0.le
  have hKr : coldK a ν⁻¹ (fun _ => 1) (1 / a) ≤ 6 / a ^ 2 := by
    have he : expSq (a * ν⁻¹ / 2) (1 / a) ≤ 3 := by
      unfold expSq
      have h1 : a * ν⁻¹ / 2 * (1 / a) ^ 2 ≤ 1 := by
        have e : a * ν⁻¹ / 2 * (1 / a) ^ 2 = ν⁻¹ / (2 * a) := by field_simp
        rw [e, div_le_one (by positivity)]; linarith
      have := exp_le_exp.mpr h1
      have := Real.exp_one_lt_d9
      linarith
    calc coldK a ν⁻¹ (fun _ => 1) (1 / a) ≤ (1 / a) ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) (1 / a) := hK1
      _ ≤ (1 / a) ^ 2 * 2 * 3 := by
          have := expSq_pos (a * ν⁻¹ / 2) (1 / a)
          gcongr
      _ = 6 / a ^ 2 := by field_simp; ring
  have hKr0 : 0 ≤ coldK a ν⁻¹ (fun _ => 1) (1 / a) :=
    coldK_nonneg hL0.le hr0.le fun _ _ => zero_le_one
  have hsmall : |lam - μ| * coldK a ν⁻¹ (fun _ => 1) (1 / a) *
      (1 + |lam - μ| * expSq (|lam - μ| * ν⁻¹ / 4) (1 / a) * coldK a ν⁻¹ (fun _ => 1) (1 / a)) ≤
        1 / 4 := by
    have he : expSq (|lam - μ| * ν⁻¹ / 4) (1 / a) ≤ 3 := by
      unfold expSq
      have h1 : |lam - μ| * ν⁻¹ / 4 * (1 / a) ^ 2 ≤ 1 := by
        have : |lam - μ| * ν⁻¹ / 4 ≤ 1 := by
          have := mul_le_mul hℓ1 hL2 hL0.le zero_le_one
          linarith
        have h2 : (1 / a) ^ 2 ≤ 1 :=
          pow_le_one₀ (by positivity) (by rw [div_le_one ha0]; linarith)
        calc |lam - μ| * ν⁻¹ / 4 * (1 / a) ^ 2 ≤ 1 * 1 := by
              apply mul_le_mul this h2 (by positivity) zero_le_one
          _ = 1 := by ring
      have := exp_le_exp.mpr h1
      have := Real.exp_one_lt_d9
      linarith
    have ha6 : 6 / a ^ 2 ≤ 1 / 10 := by
      have h400 : (400 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) H.ha 2
      calc 6 / a ^ 2 ≤ 6 / 400 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h400
        _ ≤ 1 / 10 := by norm_num
    have hK' : coldK a ν⁻¹ (fun _ => 1) (1 / a) ≤ 1 / 10 := hKr.trans ha6
    have hℓ0 := abs_nonneg (lam - μ)
    have i1 : |lam - μ| * expSq (|lam - μ| * ν⁻¹ / 4) (1 / a) *
        coldK a ν⁻¹ (fun _ => 1) (1 / a) ≤ 1 * 3 * (1 / 10) := by
      have := expSq_pos (|lam - μ| * ν⁻¹ / 4) (1 / a)
      gcongr
    have i2 : |lam - μ| * coldK a ν⁻¹ (fun _ => 1) (1 / a) ≤ 1 * (1 / 10) := by gcongr
    have i3 : 0 ≤ 1 + |lam - μ| * expSq (|lam - μ| * ν⁻¹ / 4) (1 / a) *
        coldK a ν⁻¹ (fun _ => 1) (1 / a) := by
      have := expSq_pos (|lam - μ| * ν⁻¹ / 4) (1 / a)
      positivity
    have i4 := mul_le_mul i2 (show 1 + |lam - μ| * expSq (|lam - μ| * ν⁻¹ / 4) (1 / a) *
        coldK a ν⁻¹ (fun _ => 1) (1 / a) ≤ 1 + 1 * 3 * (1 / 10) by linarith) i3 (by norm_num)
    have i5 : (1 * (1 / 10) : ℝ) * (1 + 1 * 3 * (1 / 10)) ≤ 1 / 4 := by norm_num
    linarith
  have hbz : |lam - μ| * ν⁻¹ * X ^ 2 / 4 ≤ 1 := by
    have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
    have h1 : |lam - μ| * ν⁻¹ ≤ 1 * 2 := mul_le_mul hℓ1 hL2 hL0.le zero_le_one
    have h2 : |lam - μ| * ν⁻¹ * X ^ 2 ≤ 2 * 1 :=
      mul_le_mul (by linarith) hX2 (sq_nonneg _) (by norm_num)
    linarith
  have hmain := cold_row_bound_B (B := 3 * 10 ^ 9 * a ^ 6) ha0 hL0 hr0 hrX (exp_pos (-1)) hNp hC₀
    hμ0 (continuous_psiT R.cu) (continuous_gw _) heq hG hℓ hbz (mu_coldK_le H) hsmall hwlow hL2'
  intro ξ hξ
  exact hmain ξ hξ

end ColdActual

end ThermoBlowup
