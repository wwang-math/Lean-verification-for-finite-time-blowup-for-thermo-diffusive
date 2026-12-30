/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row, part 10: the cold side of Lemma `uc8:weakrow` — the Volterra
equations of `ψ_v` and of the natural fuel density `Ψ = (m/m_ν)ψ_u` on `[0, ξ₋]` with an
`x`-dependent majorant (`|λ_s| ≤ N/P` is not small against `1/m_ν(ξ₋)`), giving
`|ψ_v| ≤ N(a)` and `|ψ_u| ≤ N(a)(m_ν/m + 1/(Pm))` there.
-/
import ThermoBlowup.ActualW9

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **`cold_row_bound_B` with the `x`-dependent majorant**: if `Ψ = Ψ(0) + ℓ𝒦Ψ - g` on
`[0, X]`, then `|Ψ(ξ)| ≤ (2N/√(w₀r) + 5G)(1 + e|ℓ|𝒦1(ξ))`. -/
theorem cold_row_bound_x {a L ℓ X r G w₀ N : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hr : 0 < r) (hrX : r ≤ X) (hw₀ : 0 < w₀) (hN : 0 ≤ N) {Ψ0 : ℝ}
    {Ψ g w : ℝ → ℝ} (hΨ : Continuous Ψ) (hw : Continuous w)
    (heq : ∀ ξ ∈ Icc 0 X, Ψ ξ = Ψ0 + ℓ * coldK a L Ψ ξ - g ξ)
    (hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G) (hbz : |ℓ| * L * X ^ 2 / 4 ≤ 1)
    (hsmall : |ℓ| * coldK a L (fun _ => 1) r *
      (1 + |ℓ| * expSq (|ℓ| * L / 4) r * coldK a L (fun _ => 1) r) ≤ 1 / 4)
    (hwlow : ∀ x ∈ Icc 0 r, w₀ ≤ w x) (hL2 : ∫ x in (0 : ℝ)..r, w x * Ψ x ^ 2 ≤ N ^ 2) :
    ∀ ξ ∈ Icc 0 X, |Ψ ξ| ≤
      (2 * N / √(w₀ * r) + 5 * G) * (1 + exp 1 * |ℓ| * coldK a L (fun _ => 1) ξ) := by
  have hX : 0 ≤ X := hr.le.trans hrX
  have hclose := cold_centre_close ha hL hr.le hrX hΨ heq hG hsmall
  have hΨ0 := cold_centre_value hr hw₀ hN hΨ hw hwlow hclose hL2
  have hmaj := cold_row_majorant_e ha hL hX hbz hΨ heq hG
  intro ξ hξ
  have h1 := hmaj ξ hξ
  have hK0 : 0 ≤ coldK a L (fun _ => 1) ξ := coldK_nonneg hL.le hξ.1 fun _ _ => zero_le_one
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hX⟩)
  have h5 : 0 ≤ 1 + exp 1 * |ℓ| * coldK a L (fun _ => 1) ξ := by positivity
  have h4 : |Ψ0| + G ≤ 2 * N / √(w₀ * r) + 5 * G := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h4 h5)

section WeakCold

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The cold natural fuel density of a row with `|λ - μ| ≤ 1`**, with the `x`-dependent
majorant. -/
theorem weak_cold_u (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {Np : ℝ} (hNp : 0 ≤ Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hℓ1 : |lam - μ| ≤ 1) :
    ∀ ξ ∈ Icc 0 (stripX P (-(100 * log P))), |psiT a ν u ξ| ≤
      (2 * Np / √(exp (-1) * (1 / a)) +
        5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(100 * log P))) *
          (1 + ν⁻¹) * (1 + Np ^ 2))) *
      (1 + exp 1 * |lam - μ| * coldK a ν⁻¹ (fun _ => 1) ξ) := by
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
  exact cold_row_bound_x ha0 hL0 hr0 hrX (exp_pos (-1)) hNp (continuous_psiT R.cu)
    (continuous_gw _) heq hG hbz hsmall hwlow hL2'

set_option maxHeartbeats 1000000 in
/-- **The cold temperature density of a row with `|λ| ≤ 1`** (`ψ_v = ψ_v(0) + λ𝒦₁ψ_v - 𝒦₁(Fς)`),
with the `x`-dependent majorant `1 + e|λ|𝒦₁1(ξ)`. -/
theorem weak_cold_v (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {Np : ℝ} (hNp : 0 ≤ Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hl1 : |lam| ≤ 1) :
    ∀ ξ ∈ Icc 0 (stripX P (-(100 * log P))), |v ξ| ≤
      (2 * Np / √(exp (-1) * (1 / a)) +
        5 * (expSq (a * 1 / 2) 1 * (Cq * P ^ 2 * exp (-(100 * log P)) * P) *
          ((1 + ν⁻¹) * (1 + Np ^ 2)))) *
      (1 + exp 1 * |lam| * coldK a 1 (fun _ => 1) ξ) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  obtain ⟨hX1, hrX⟩ := xi_minus_le_one H
  obtain ⟨hX0, -⟩ := xi_minus_facts H
  set X := stripX P (-(100 * log P)) with hXdef
  set Ec := Cq * P ^ 2 * exp (-(100 * log P)) with hEcdef
  have hEc : ∀ x ∈ Icc 0 X, 0 ≤ E x ∧ E x ≤ Ec := fun x hx =>
    ⟨(H.hE x hx.1).1, H.hH4 x hx⟩
  have hEc0 : 0 ≤ Ec := le_trans (hEc 0 ⟨le_rfl, hX0⟩).1 (hEc 0 ⟨le_rfl, hX0⟩).2
  have hf0P : f 0 ≤ P := H.hf0
  have hFb : ∀ x ∈ Icc 0 X, 0 ≤ F x ∧ F x ≤ Ec * P := by
    intro x hx
    have hfx := H.henv x hx.1
    have hfc := H.hfcold x hx
    obtain ⟨hE0, hE1⟩ := hEc x hx
    rw [H.hF x hx.1]
    refine ⟨mul_nonneg hE0 hfx.1.le, ?_⟩
    exact mul_le_mul hE1 (hfc.trans hf0P) hfx.1.le hEc0
  -- the Volterra equation
  set Ψ : ℝ → ℝ := fun s => v (max s 0) with hΨdef
  have cΨ : Continuous Ψ := continuous_ext0 R.cv
  set g : ℝ → ℝ := coldK a 1 (fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)))
    with hgdef
  have hgc : Continuous fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)) :=
    (continuous_ext0 H.hFc).mul
      ((continuous_ext0 R.cu).neg.add (continuous_const.mul (continuous_ext0 R.cv)))
  have heq : ∀ ξ ∈ Icc 0 X, Ψ ξ = Ψ 0 + lam * coldK a 1 Ψ ξ - g ξ := by
    intro ξ hξ
    have h := R.v_volterra H.hFc hξ.1
    have hsplit : coldK a 1 (fun s => lam * v (max s 0) -
        F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ = lam * coldK a 1 Ψ ξ - g ξ := by
      rw [← coldK_const_mul]
      exact coldK_sub (Φ := fun s => lam * Ψ s)
        (Ψ := fun s => F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)))
        (continuous_const.mul cΨ) hgc ξ
    rw [hsplit] at h
    have e1 : Ψ ξ = v ξ := by simp only [hΨdef, max_eq_left hξ.1]
    have e2 : Ψ 0 = v 0 := by simp only [hΨdef, max_self]
    rw [e1, e2]; linarith
  -- the forcing
  obtain ⟨hIu, hIu2⟩ := integral_gw_abs_le ha2 R.cu hu hu2
  obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le ha2 R.cv hv hv2
  set G := expSq (a * 1 / 2) 1 * (Ec * P) * ((1 + ν⁻¹) * (1 + Np ^ 2)) with hGdef
  have hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G := by
    intro ξ hξ
    have hξ1 : ξ ≤ 1 := hξ.2.trans hX1
    have h := cold_forcing_bound (a := a) (L := 1) ha0.le zero_le_one hξ.1 hgc
    have hcongr : ∫ s in (0 : ℝ)..ξ, gw (a * 1) s *
        |F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))| =
        ∫ s in (0 : ℝ)..ξ, gw a s * |F s * (-u s + ν⁻¹ * v s)| := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hξ.1] at hs; exact hs.1
      simp only [max_eq_left hs0, mul_one]
    have hbound : ∫ s in (0 : ℝ)..ξ, gw a s * |F s * (-u s + ν⁻¹ * v s)| ≤
        Ec * P * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by
      have hc1 : ContinuousOn (fun s => gw a s * |u s|) (Ici 0) :=
        (continuous_gw a).continuousOn.mul R.cu.abs
      have hc2 : ContinuousOn (fun s => gw a s * |v s|) (Ici 0) :=
        (continuous_gw a).continuousOn.mul R.cv.abs
      have hc3 : ContinuousOn (fun s => gw a s * |F s * (-u s + ν⁻¹ * v s)|) (Ici 0) :=
        (continuous_gw a).continuousOn.mul (H.hFc.mul (R.cu.neg.add (continuousOn_const.mul R.cv))).abs
      have hii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Ici 0) → IntervalIntegrable h volume 0 ξ :=
        fun hh => (hh.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ.1
      have hIoi : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioi 0) → (∀ x, 0 ≤ h x) →
          ∫ x in (0 : ℝ)..ξ, h x ≤ ∫ x in Ioi 0, h x := fun hI hh => by
        rw [intervalIntegral.integral_of_le hξ.1]
        exact setIntegral_mono_set hI (Filter.Eventually.of_forall hh)
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      have k1 := (hIoi hIu fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIu2
      have k2 := (hIoi hIv fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIv2
      have hEP0 : 0 ≤ Ec * P := mul_nonneg hEc0 hP0.le
      calc ∫ s in (0 : ℝ)..ξ, gw a s * |F s * (-u s + ν⁻¹ * v s)| ≤
            ∫ s in (0 : ℝ)..ξ, Ec * P * (gw a s * |u s| + ν⁻¹ * (gw a s * |v s|)) := by
            refine intervalIntegral.integral_mono_on hξ.1 (hii hc3)
              (((hii hc1).add ((hii hc2).const_mul _)).const_mul _) fun s hs => ?_
            obtain ⟨hF0, hF1⟩ := hFb s ⟨hs.1, hs.2.trans hξ.2⟩
            have hς : |-u s + ν⁻¹ * v s| ≤ |u s| + ν⁻¹ * |v s| := by
              have := abs_add_le (-u s) (ν⁻¹ * v s)
              rwa [abs_neg, abs_mul, abs_of_pos hL0] at this
            have hg := (gw_pos a s).le
            rw [abs_mul, abs_of_nonneg hF0]
            have := mul_le_mul hF1 hς (abs_nonneg _) hEP0
            calc gw a s * (F s * |-u s + ν⁻¹ * v s|) ≤ gw a s * (Ec * P * (|u s| + ν⁻¹ * |v s|)) :=
                  mul_le_mul_of_nonneg_left this hg
              _ = Ec * P * (gw a s * |u s| + ν⁻¹ * (gw a s * |v s|)) := by ring
        _ = Ec * P * ((∫ s in (0 : ℝ)..ξ, gw a s * |u s|) +
              ν⁻¹ * ∫ s in (0 : ℝ)..ξ, gw a s * |v s|) := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hii hc1) ((hii hc2).const_mul _),
              intervalIntegral.integral_const_mul]
        _ ≤ Ec * P * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hEP0
            have k3 := mul_le_mul_of_nonneg_left k2 hL0.le
            nlinarith [sq_nonneg Np]
    have hexp : expSq (a * 1 / 2) ξ ≤ expSq (a * 1 / 2) 1 :=
      expSq_le_expSq (by positivity) hξ.1 hξ1
    rw [hcongr] at h
    calc |g ξ| ≤ ξ * (1 * expSq (a * 1 / 2) ξ) *
          ∫ s in (0 : ℝ)..ξ, gw a s * |F s * (-u s + ν⁻¹ * v s)| := h
      _ ≤ 1 * (1 * expSq (a * 1 / 2) 1) * (Ec * P * ((1 + ν⁻¹) * (1 + Np ^ 2))) := by
          have hI0 : 0 ≤ ∫ s in (0 : ℝ)..ξ, gw a s * |F s * (-u s + ν⁻¹ * v s)| :=
            intervalIntegral.integral_nonneg hξ.1 fun s _ => by
              have := gw_pos a s
              positivity
          have he0 := expSq_pos (a * 1 / 2) ξ
          have he1 := expSq_pos (a * 1 / 2) 1
          have k1 : ξ * (1 * expSq (a * 1 / 2) ξ) ≤ 1 * (1 * expSq (a * 1 / 2) 1) :=
            mul_le_mul hξ1 (by rw [one_mul, one_mul]; exact hexp) (by positivity) zero_le_one
          exact mul_le_mul k1 hbound hI0 (by positivity)
      _ = G := by rw [hGdef]; ring
  -- the weight `w = m` and the centre interval `[0, 1/a]`
  have hr0 : 0 < 1 / a := by positivity
  have hwlow : ∀ x ∈ Icc 0 (1 / a), exp (-1) ≤ gw a x := by
    intro x hx
    unfold gw
    apply exp_le_exp.mpr
    have hx2 : x ^ 2 ≤ (1 / a) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
    have h1 : a * x ^ 2 ≤ a * (1 / a) ^ 2 := mul_le_mul_of_nonneg_left hx2 ha0.le
    have h2 : a * (1 / a) ^ 2 = 1 / a := by field_simp
    have h3 : 1 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
    linarith
  have hL2' : ∫ x in (0 : ℝ)..(1 / a), gw a x * Ψ x ^ 2 ≤ Np ^ 2 := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / a), gw a x * Ψ x ^ 2 =
        ∫ x in (0 : ℝ)..(1 / a), gw a x * v x ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hr0.le] at hs; exact hs.1
      simp only [hΨdef, max_eq_left hs0]
    rw [hcongr, intervalIntegral.integral_of_le hr0.le]
    exact (setIntegral_mono_set hv (Filter.Eventually.of_forall fun x =>
      mul_nonneg (gw_pos a x).le (sq_nonneg _))
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)).trans hv2
  -- the smallness near the centre
  have hK1 := coldK_one_le (a := a) (L := 1) ha0.le zero_le_one hr0.le
  have hKr : coldK a 1 (fun _ => 1) (1 / a) ≤ 3 / a ^ 2 := by
    have he : expSq (a * 1 / 2) (1 / a) ≤ 3 := by
      unfold expSq
      have h1 : a * 1 / 2 * (1 / a) ^ 2 ≤ 1 := by
        have e : a * 1 / 2 * (1 / a) ^ 2 = 1 / (2 * a) := by field_simp
        rw [e, div_le_one (by positivity)]; linarith
      have := exp_le_exp.mpr h1
      have := Real.exp_one_lt_d9
      linarith
    calc coldK a 1 (fun _ => 1) (1 / a) ≤ (1 / a) ^ 2 * 1 * expSq (a * 1 / 2) (1 / a) := hK1
      _ ≤ (1 / a) ^ 2 * 1 * 3 := by
          have := expSq_pos (a * 1 / 2) (1 / a)
          gcongr
      _ = 3 / a ^ 2 := by field_simp
  have hsmall : |lam| * coldK a 1 (fun _ => 1) (1 / a) *
      (1 + |lam| * expSq (|lam| * 1 / 4) (1 / a) * coldK a 1 (fun _ => 1) (1 / a)) ≤ 1 / 4 := by
    have he : expSq (|lam| * 1 / 4) (1 / a) ≤ 3 := by
      unfold expSq
      have h1 : |lam| * 1 / 4 * (1 / a) ^ 2 ≤ 1 := by
        have : |lam| * 1 / 4 ≤ 1 := by linarith
        have h2 : (1 / a) ^ 2 ≤ 1 :=
          pow_le_one₀ (by positivity) (by rw [div_le_one ha0]; linarith)
        calc |lam| * 1 / 4 * (1 / a) ^ 2 ≤ 1 * 1 := by
              apply mul_le_mul this h2 (by positivity) zero_le_one
          _ = 1 := by ring
      have := exp_le_exp.mpr h1
      have := Real.exp_one_lt_d9
      linarith
    have ha6 : 3 / a ^ 2 ≤ 1 / 10 := by
      have h400 : (400 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) H.ha 2
      calc 3 / a ^ 2 ≤ 3 / 400 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h400
        _ ≤ 1 / 10 := by norm_num
    have hK' : coldK a 1 (fun _ => 1) (1 / a) ≤ 1 / 10 := hKr.trans ha6
    have hKr0 : 0 ≤ coldK a 1 (fun _ => 1) (1 / a) :=
      coldK_nonneg zero_le_one hr0.le fun _ _ => zero_le_one
    have hℓ0 := abs_nonneg lam
    have i1 : |lam| * expSq (|lam| * 1 / 4) (1 / a) *
        coldK a 1 (fun _ => 1) (1 / a) ≤ 1 * 3 * (1 / 10) := by
      have := expSq_pos (|lam| * 1 / 4) (1 / a)
      gcongr
    have i2 : |lam| * coldK a 1 (fun _ => 1) (1 / a) ≤ 1 * (1 / 10) := by gcongr
    have i3 : 0 ≤ 1 + |lam| * expSq (|lam| * 1 / 4) (1 / a) *
        coldK a 1 (fun _ => 1) (1 / a) := by
      have := expSq_pos (|lam| * 1 / 4) (1 / a)
      positivity
    have i4 := mul_le_mul i2 (show 1 + |lam| * expSq (|lam| * 1 / 4) (1 / a) *
        coldK a 1 (fun _ => 1) (1 / a) ≤ 1 + 1 * 3 * (1 / 10) by linarith) i3 (by norm_num)
    have i5 : (1 * (1 / 10) : ℝ) * (1 + 1 * 3 * (1 / 10)) ≤ 1 / 4 := by norm_num
    linarith
  have hbz : |lam| * 1 * X ^ 2 / 4 ≤ 1 := by
    have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
    have h2 : |lam| * 1 * X ^ 2 ≤ 1 * 1 :=
      mul_le_mul (by linarith) hX2 (sq_nonneg _) (by norm_num)
    linarith
  have hmain := cold_row_bound_x ha0 one_pos hr0 hrX (exp_pos (-1)) hNp cΨ
    (continuous_gw a) heq hG hbz hsmall hwlow hL2'
  intro ξ hξ
  have h := hmain ξ hξ
  have e1 : Ψ ξ = v ξ := by simp only [hΨdef, max_eq_left hξ.1]
  rwa [e1] at h

end WeakCold

end ThermoBlowup
