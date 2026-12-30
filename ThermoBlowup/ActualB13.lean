/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 13: the cold Volterra equations and
Lemma `directv4:lem:cold`.

* `hRat`, `psiT`: `h = m/m_ν = e^{a(L-1)ξ²/2}` and the natural fuel density `Ψ = hψ_u`
  (extended to `ξ < 0` by `ψ_u(0)`, so that it is continuous on `ℝ`).
* `RowODE.psi_volterra`: from `(directv4:eq:F2)`,
  `Ψ = Ψ(0) + 𝒦[(λ - μ)Ψ - hEς]` with the operator `𝒦 = coldK a L` of `ColdRow.lean`.
* `RowODE.v_volterra`: from `(directv4:eq:F1)`, `ψ_v = ψ_v(0) + 𝒱₁[λψ_v - Fς]`.
* `fuel_volterra`: the fuel equation gives `f = f(0) + 𝒦[(E - μ)f]`.
* `cold_row_bound_B`: `cold_row_bound` with `μ𝒦(X) ≤ B` in place of `≤ 12`.
-/
import ThermoBlowup.ActualB12

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `h = m/m_ν = e^{a(L-1)ξ²/2}`. -/
noncomputable def hRat (a ν : ℝ) (x : ℝ) : ℝ := expSq (a * (ν⁻¹ - 1) / 2) x

/-- The natural fuel density `Ψ = hψ_u`, extended by `ψ_u(0)` to `ξ < 0`. -/
noncomputable def psiT (a ν : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := hRat a ν x * u (max x 0)

lemma hRat_pos (a ν x : ℝ) : 0 < hRat a ν x := expSq_pos _ _

lemma hRat_zero (a ν : ℝ) : hRat a ν 0 = 1 := expSq_at_zero _

lemma gw_eq_mul_hRat (a ν x : ℝ) : gw a x = gw (a * ν⁻¹) x * hRat a ν x := by
  unfold gw hRat expSq
  rw [← exp_add]; congr 1; ring

lemma expSq_mul_gw_eq_hRat (a ν x : ℝ) : expSq (a * ν⁻¹ / 2) x * gw a x = hRat a ν x := by
  rw [gw_eq_mul_hRat a ν x, ← mul_assoc, expSq_mul_gw, one_mul]

lemma continuous_ext0 {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) :
    Continuous (fun x => w (max x 0)) :=
  hw.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)

lemma continuous_hRat (a ν : ℝ) : Continuous (hRat a ν) := (differentiable_expSq _).continuous

lemma continuous_psiT {a ν : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) :
    Continuous (psiT a ν u) :=
  (continuous_hRat a ν).mul (continuous_ext0 hu)

lemma psiT_of_nonneg {a ν : ℝ} {u : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    psiT a ν u x = hRat a ν x * u x := by
  unfold psiT; rw [max_eq_left hx]

lemma psiT_zero (a ν : ℝ) (u : ℝ → ℝ) : psiT a ν u 0 = u 0 := by
  rw [psiT_of_nonneg le_rfl, hRat_zero, one_mul]

section Volterra

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- **The Volterra equation of the natural fuel density**:
`Ψ = Ψ(0) + 𝒦[(λ - μ)Ψ - hEς]` on `[0, ∞)`. -/
theorem RowODE.psi_volterra (R : RowODE a ν lam μ E F u u' v v') (hν : 0 < ν)
    (hEc : ContinuousOn E (Ici 0)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    psiT a ν u ξ = psiT a ν u 0 + coldK a ν⁻¹ (fun s => (lam - μ) * psiT a ν u s -
      hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ := by
  set Φs : ℝ → ℝ := fun s => (lam - μ) * psiT a ν u s -
      hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)) with hΦs
  have hΦc : Continuous Φs :=
    (continuous_const.mul (continuous_psiT R.cu)).sub
      (((continuous_hRat a ν).mul (continuous_ext0 hEc)).mul
        ((continuous_ext0 R.cu).neg.add (continuous_const.mul (continuous_ext0 R.cv))))
  have key := ftc_Ici (Φ := psiT a ν u)
    (g := fun t => ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φs s)
    (continuous_psiT R.cu).continuousOn (continuous_coldIntegrand hΦc).continuousOn
    (fun x hx => ?_) hξ
  · have e : coldK a ν⁻¹ Φs ξ =
        ∫ t in (0 : ℝ)..ξ, ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φs s :=
      rfl
    rw [e]; linarith
  · have hd : HasDerivAt (fun y => hRat a ν y * u y)
        (2 * (a * (ν⁻¹ - 1) / 2) * x * hRat a ν x * u x + hRat a ν x * u' x) x :=
      (hasDerivAt_expSq _ x).mul (R.du x hx)
    have heq : psiT a ν u =ᶠ[𝓝 x] fun y => hRat a ν y * u y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact psiT_of_nonneg (le_of_lt hy)
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    have hflux := R.flux_u hν.ne' hEc hx.le
    have hI : ∫ s in (0 : ℝ)..x, gw a s * ((lam - μ) * u s - E s * (-u s + ν⁻¹ * v s)) =
        ∫ s in (0 : ℝ)..x, gw (a * ν⁻¹) s * Φs s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hx.le] at hs; exact hs.1
      simp only [hΦs, psiT_of_nonneg hs0, max_eq_left hs0]
      rw [gw_eq_mul_hRat a ν s]; ring
    rw [← hI, ← hflux]
    have e1 := expSq_mul_gw_eq_hRat a ν x
    calc 2 * (a * (ν⁻¹ - 1) / 2) * x * hRat a ν x * u x + hRat a ν x * u' x =
          hRat a ν x * (u' x + a * (ν⁻¹ - 1) * x * u x) := by ring
      _ = (ν⁻¹ * ν) * (expSq (a * ν⁻¹ / 2) x * gw a x) * (u' x + a * (ν⁻¹ - 1) * x * u x) := by
          rw [inv_mul_cancel₀ hν.ne', e1, one_mul]
      _ = ν⁻¹ * expSq (a * ν⁻¹ / 2) x * (ν * gw a x * (u' x + a * (ν⁻¹ - 1) * x * u x)) := by
          ring

/-- **The Volterra equation of the temperature row**: `ψ_v = ψ_v(0) + 𝒱₁[λψ_v - Fς]`. -/
theorem RowODE.v_volterra (R : RowODE a ν lam μ E F u u' v v') (hFc : ContinuousOn F (Ici 0))
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    v ξ = v 0 + coldK a 1 (fun s => lam * v (max s 0) -
      F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ := by
  set Φv : ℝ → ℝ := fun s => lam * v (max s 0) -
      F (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)) with hΦv
  have hΦc : Continuous Φv :=
    (continuous_const.mul (continuous_ext0 R.cv)).sub ((continuous_ext0 hFc).mul
      ((continuous_ext0 R.cu).neg.add (continuous_const.mul (continuous_ext0 R.cv))))
  have key := ftc_Ici (Φ := v)
    (g := fun t => 1 * expSq (a * 1 / 2) t * ∫ s in (0 : ℝ)..t, gw (a * 1) s * Φv s)
    R.cv (continuous_coldIntegrand hΦc).continuousOn (fun x hx => ?_) hξ
  · have e : coldK a 1 Φv ξ =
        ∫ t in (0 : ℝ)..ξ, 1 * expSq (a * 1 / 2) t * ∫ s in (0 : ℝ)..t, gw (a * 1) s * Φv s :=
      rfl
    rw [e]; linarith
  · refine (R.dv x hx).congr_deriv ?_
    have hflux := R.flux_v hFc hx.le
    have hI : ∫ s in (0 : ℝ)..x, gw a s * (lam * v s + F s * u s - ν⁻¹ * F s * v s) =
        ∫ s in (0 : ℝ)..x, gw (a * 1) s * Φv s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hx.le] at hs; exact hs.1
      simp only [hΦv, max_eq_left hs0, mul_one]
      ring
    rw [← hI, ← hflux, mul_one]
    have e1 := expSq_mul_gw a x
    calc v' x = (expSq (a / 2) x * gw a x) * v' x := by rw [e1, one_mul]
      _ = 1 * expSq (a / 2) x * (gw a x * v' x) := by ring

end Volterra

section Fuel

variable {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}

/-- **The Volterra equation of the fuel**: `f = f(0) + 𝒦[(E - μ)f]` on `[0, ∞)`. -/
theorem fuel_volterra (H : DirectHyp a ν μ P c₀ Cq E F f f') {ξ : ℝ} (hξ : 0 ≤ ξ) :
    f ξ = f 0 + coldK a ν⁻¹ (fun s => (E (max s 0) - μ) * f (max s 0)) ξ := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  set Φf : ℝ → ℝ := fun s => (E (max s 0) - μ) * f (max s 0) with hΦf
  have hΦc : Continuous Φf :=
    ((continuous_ext0 H.hEc).sub continuous_const).mul (continuous_ext0 H.hfc)
  have hf'c : ContinuousOn f' (Ici 0) := fun x hx =>
    ((H.hode x hx).2.continuousAt).continuousWithinAt
  -- the flux `m_νf' = L∫_0^ξ m_ν(E - μ)f`
  have hgc : Continuous (gw (a * ν⁻¹)) := continuous_gw _
  have hflux : ∀ x, 0 ≤ x → gw (a * ν⁻¹) x * f' x =
      ∫ s in (0 : ℝ)..x, ν⁻¹ * (gw (a * ν⁻¹) s * Φf s) := by
    intro x hx
    have h := ftc_Ici (Φ := fun y => gw (a * ν⁻¹) y * f' y)
      (g := fun s => ν⁻¹ * (gw (a * ν⁻¹) s * Φf s))
      (hgc.continuousOn.mul hf'c) (continuous_const.mul (hgc.mul hΦc)).continuousOn
      (fun y hy => by
        have h1 := (hasDerivAt_gaussExpW (a * ν⁻¹) y).mul (H.hode y hy.le).2
        refine h1.congr_deriv ?_
        simp only [hΦf, max_eq_left hy.le]
        unfold gw
        field_simp
        ring) hx
    rw [← h, H.hf'0, mul_zero, sub_zero]
  have key := ftc_Ici (Φ := f)
    (g := fun t => ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φf s)
    H.hfc (continuous_coldIntegrand hΦc).continuousOn (fun x hx => ?_) hξ
  · have e : coldK a ν⁻¹ Φf ξ =
        ∫ t in (0 : ℝ)..ξ, ν⁻¹ * expSq (a * ν⁻¹ / 2) t *
          ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φf s := rfl
    rw [e]; linarith
  · refine (H.hode x hx.le).1.congr_deriv ?_
    have h := hflux x hx.le
    rw [intervalIntegral.integral_const_mul] at h
    have e1 := expSq_mul_gw (a * ν⁻¹) x
    calc f' x = (expSq (a * ν⁻¹ / 2) x * gw (a * ν⁻¹) x) * f' x := by rw [e1, one_mul]
      _ = expSq (a * ν⁻¹ / 2) x * (gw (a * ν⁻¹) x * f' x) := by ring
      _ = ν⁻¹ * expSq (a * ν⁻¹ / 2) x * ∫ s in (0 : ℝ)..x, gw (a * ν⁻¹) s * Φf s := by
          rw [h]; ring

end Fuel

/-- **`cold_row_bound` with a general bound `μ𝒦(X) ≤ B`.** -/
theorem cold_row_bound_B {a L ℓ X r C₀ μ Ψ0 G w₀ N B : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hr : 0 < r) (hrX : r ≤ X) (hw₀ : 0 < w₀) (hN : 0 ≤ N) (hC₀ : 0 ≤ C₀) (hμ : 0 ≤ μ)
    {Ψ g w : ℝ → ℝ} (hΨ : Continuous Ψ) (hw : Continuous w)
    (heq : ∀ ξ ∈ Icc 0 X, Ψ ξ = Ψ0 + ℓ * coldK a L Ψ ξ - g ξ)
    (hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G)
    (hℓ : |ℓ| ≤ C₀ * μ) (hbz : |ℓ| * L * X ^ 2 / 4 ≤ 1)
    (hμK : μ * coldK a L (fun _ => 1) X ≤ B)
    (hsmall : |ℓ| * coldK a L (fun _ => 1) r *
      (1 + |ℓ| * expSq (|ℓ| * L / 4) r * coldK a L (fun _ => 1) r) ≤ 1 / 4)
    (hwlow : ∀ x ∈ Icc 0 r, w₀ ≤ w x) (hL2 : ∫ x in (0 : ℝ)..r, w x * Ψ x ^ 2 ≤ N ^ 2) :
    ∀ ξ ∈ Icc 0 X, |Ψ ξ| ≤ (1 + B * exp 1 * C₀) * (2 * N / √(w₀ * r) + 5 * G) := by
  have hX : 0 ≤ X := hr.le.trans hrX
  have hclose := cold_centre_close ha hL hr.le hrX hΨ heq hG hsmall
  have hΨ0 := cold_centre_value hr hw₀ hN hΨ hw hwlow hclose hL2
  have hmaj := cold_row_majorant_e ha hL hX hbz hΨ heq hG
  intro ξ hξ
  have h1 := hmaj ξ hξ
  have hK := coldK_one_mono (a := a) hL.le hξ.1 hξ.2
  have hK0 : 0 ≤ coldK a L (fun _ => 1) ξ := coldK_nonneg hL.le hξ.1 fun _ _ => zero_le_one
  have h2 : exp 1 * |ℓ| * coldK a L (fun _ => 1) ξ ≤ B * exp 1 * C₀ := by
    have i1 : |ℓ| * coldK a L (fun _ => 1) ξ ≤ C₀ * μ * coldK a L (fun _ => 1) X :=
      mul_le_mul hℓ hK hK0 (mul_nonneg hC₀ hμ)
    have i2 : C₀ * μ * coldK a L (fun _ => 1) X ≤ C₀ * B := by
      have := mul_le_mul_of_nonneg_left hμK hC₀
      linarith
    have i3 := mul_le_mul_of_nonneg_left (i1.trans i2) (exp_pos 1).le
    linarith
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hX⟩)
  have hA : 0 ≤ |Ψ0| + G := by positivity
  have h3 : |Ψ ξ| ≤ (|Ψ0| + G) * (1 + B * exp 1 * C₀) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left h2 1) hA
    linarith
  have h4 : |Ψ0| + G ≤ 2 * N / √(w₀ * r) + 5 * G := by linarith
  have h5 : 0 ≤ 1 + B * exp 1 * C₀ := by
    have : 0 ≤ exp 1 * |ℓ| * coldK a L (fun _ => 1) ξ := by positivity
    linarith
  calc |Ψ ξ| ≤ (|Ψ0| + G) * (1 + B * exp 1 * C₀) := h3
    _ ≤ (2 * N / √(w₀ * r) + 5 * G) * (1 + B * exp 1 * C₀) :=
        mul_le_mul_of_nonneg_right h4 h5
    _ = (1 + B * exp 1 * C₀) * (2 * N / √(w₀ * r) + 5 * G) := by ring

end ThermoBlowup
