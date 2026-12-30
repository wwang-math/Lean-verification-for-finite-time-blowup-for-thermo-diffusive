/-
Copyright (c) 2026. All rights reserved.

# Track W, File 1: Lemma `weakdriftv4:density` for the constructed family

Formalizes Lemma `weakdriftv4:density` ("A cold weighted density and polynomial global growth",
paper lines 14678–14854) in full for the constructed family (`ColdFamily K K'`), covering every
fixed diffusivity `ν ∈ [1/2, 1)`, every `N₀ ≥ pocketN0`, and every sufficiently wide fixed
logarithmic cold cut `K ≥ 100` (so the constants remain polynomial after the fixed analysis cut is
enlarged):

* **Step 1 (cold fuel weighted density, equations `weakdriftv4:coldweight` & `weakdriftv4:coldpoint`)**:
  from the exact adjoint flux `(directv4:eq:F2)`, `Ψ(x) = exp(a(ν⁻¹ - 1)x²/2) p(x)` satisfies the
  cold Volterra equation `Ψ = Ψ(0) + (λ_s - μ) 𝒱_ν Ψ - 𝒱_ν(h E ς)` (`row_psi_volterra`).
  The positive Volterra majorant (`cold_row_majorant_e`) and centre-value bound
  (`cold_centre_close`, `cold_centre_value` on `[0, a^{-1/2}]`) give
  `|m(x) p(x)| ≤ N(a) m_ν(x) + N(a) / P` and `|p(x)| ≤ N(a)` on `[0, x_c]`, `x_c = x(-K log P)`.
* **Step 2 (cold temperature)**: the same Volterra argument with `d = 1` from `(directv4:eq:F1)`
  (`row_v_volterra`) gives `|v(x)| ≤ N(a)` on `[0, x_c]`.
* **Step 3 (strip and hot half-line, equation `weakdriftv4:globalpoint`)**: combining the direct
  adjoint strip bound (`thmB_row` / `actual_strip_closeM` / `actual_strip_slopeM` at cut `K`)
  with the cold endpoint bound controls `|p| + |v| ≤ N(a)` across `[x_c, x_+]` (`x_+ = x(K log P)`),
  and the hot slope bound (`actual_hot_packageM`) self-improves `S_v = sup_{x ≥ x_c} |v(x)|/(1+x)`
  from `N(a)√P` to `N(a)`, yielding `|p(x)| + |v(x)| ≤ N(a)(1 + x)` for all `x ≥ 0`.

Main theorems:
* `weakdriftv4_density_core`: abstract row-level form under `RowODE`, `DirectHypM`, `RowGrowth`.
* `weakdriftv4_density_of_row`: universal over every actual weak row of the constructed family.
* `weakdriftv4_density_family`: full headline theorem for `hF : ColdFamily K K'`.
-/
import ThermoBlowup.ThmBRowM
import ThermoBlowup.ActualW9
import ThermoBlowup.ColdDiag

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup.Wave2

/-! ### Section 1: Cold Volterra identities from `RowODE` -/

section ColdVolterra

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- Clamping a function continuous on `[0, ∞)` to `ℝ` via `max · 0` produces a globally
continuous function agreeing with it on `[0, ∞)`. -/
private lemma continuous_comp_max_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    Continuous (fun x : ℝ => g (max x 0)) :=
  hg.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0

/-- Weight identity `m_ν(x) * exp(a(L - 1)x²/2) = m(x)`. -/
private lemma gw_nu_mul_h (a ν x : ℝ) :
    gw (a * ν⁻¹) x * exp (a * (ν⁻¹ - 1) * x ^ 2 / 2) = gw a x := by
  unfold gw
  rw [← exp_add]
  congr 1
  ring

/-- Weight identity `expSq(aL/2)(x) * m(x) = exp(a(L - 1)x²/2)`. -/
private lemma expSq_nu_mul_gw (a ν x : ℝ) :
    expSq (a * ν⁻¹ / 2) x * gw a x = exp (a * (ν⁻¹ - 1) * x ^ 2 / 2) := by
  unfold expSq gw
  rw [← exp_add]
  congr 1
  ring

/-- Weight identity `gw(a(2L - 1))(x) * (exp(a(L - 1)x²/2))² = m(x)`. -/
private lemma gw_centre_mul_h_sq (a ν x : ℝ) :
    gw (a * (2 * ν⁻¹ - 1)) x * exp (a * (ν⁻¹ - 1) * x ^ 2 / 2) ^ 2 = gw a x := by
  unfold gw
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

/-- **Step 1 Volterra identity** for `Ψ(x) = exp(a(ν⁻¹ - 1)x²/2) u(x)` (clamped to `ℝ` via
`max · 0`): from `(directv4:eq:F2)`, for every `ξ ≥ 0`,
`Ψ(ξ) = Ψ(0) + (λ - μ) 𝒱_ν Ψ(ξ) - 𝒱_ν(h E ς)(ξ)`. -/
theorem row_psi_volterra (R : RowODE a ν lam μ E F u u' v v') (hν : ν ≠ 0)
    (hEc : ContinuousOn E (Ici 0)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    let h : ℝ → ℝ := fun x => exp (a * (ν⁻¹ - 1) * x ^ 2 / 2)
    let Ψ : ℝ → ℝ := fun x => h (max x 0) * u (max x 0)
    let gF : ℝ → ℝ := fun x => h (max x 0) * E (max x 0) * (-u (max x 0) + ν⁻¹ * v (max x 0))
    Ψ ξ = Ψ 0 + (lam - μ) * coldK a ν⁻¹ Ψ ξ - coldK a ν⁻¹ gF ξ := by
  intro h Ψ gF
  have hc_h : Continuous h := by
    unfold h; fun_prop
  have hc_u : Continuous (fun x => u (max x 0)) := continuous_comp_max_zero R.cu
  have hc_v : Continuous (fun x => v (max x 0)) := continuous_comp_max_zero R.cv
  have hc_E : Continuous (fun x => E (max x 0)) := continuous_comp_max_zero hEc
  have hc_Ψ : Continuous Ψ := (hc_h.comp (continuous_id.max continuous_const)).mul hc_u
  have hc_gF : Continuous gF :=
    ((hc_h.comp (continuous_id.max continuous_const)).mul hc_E).mul
      (hc_u.neg.add (continuous_const.mul hc_v))
  -- Derivative of `Ψ` on `(0, ∞)`
  have hΨ_deriv : ∀ t, 0 < t →
      HasDerivAt (fun x => h x * u x)
        (h t * (u' t + a * (ν⁻¹ - 1) * t * u t)) t := by
    intro t ht
    have hd1 : HasDerivAt h (h t * (a * (ν⁻¹ - 1) * t)) t := by
      have h1 : HasDerivAt (fun x => a * (ν⁻¹ - 1) * x ^ 2 / 2) (a * (ν⁻¹ - 1) * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul (a * (ν⁻¹ - 1))).div_const 2
        exact this.congr_deriv (by push_cast; ring)
      exact h1.exp
    exact (hd1.mul (R.du t ht)).congr_deriv (by ring)
  -- Express `Ψ'(t)` via the flux integral `(directv4:eq:F2)`
  have hflux_eq : ∀ t, 0 ≤ t →
      h t * (u' t + a * (ν⁻¹ - 1) * t * u t) =
        ν⁻¹ * expSq (a * ν⁻¹ / 2) t *
          ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * ((lam - μ) * Ψ s - gF s) := by
    intro t ht
    have hfl := R.flux_u hν hEc ht
    have hmul : h t * (u' t + a * (ν⁻¹ - 1) * t * u t) =
        ν⁻¹ * expSq (a * ν⁻¹ / 2) t *
          (ν * gw a t * (u' t + a * (ν⁻¹ - 1) * t * u t)) := by
      have he := expSq_nu_mul_gw a ν t
      have hνi : ν⁻¹ * ν = 1 := inv_mul_cancel₀ hν
      calc h t * (u' t + a * (ν⁻¹ - 1) * t * u t)
          = (ν⁻¹ * ν) * (expSq (a * ν⁻¹ / 2) t * gw a t) *
              (u' t + a * (ν⁻¹ - 1) * t * u t) := by rw [hνi, he, one_mul]
        _ = ν⁻¹ * expSq (a * ν⁻¹ / 2) t * (ν * gw a t * (u' t + a * (ν⁻¹ - 1) * t * u t)) := by
              ring
    rw [hmul, hfl]
    apply congrArg (fun z => ν⁻¹ * expSq (a * ν⁻¹ / 2) t * z)
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have hs0 : max s 0 = s := max_eq_left hs.1
    simp only [Ψ, gF, hs0]
    have hg := gw_nu_mul_h a ν s
    calc gw a s * ((lam - μ) * u s - E s * (-u s + ν⁻¹ * v s))
        = (gw (a * ν⁻¹) s * h s) * ((lam - μ) * u s - E s * (-u s + ν⁻¹ * v s)) := by rw [hg]
      _ = gw (a * ν⁻¹) s * ((lam - μ) * (h s * u s) - h s * E s * (-u s + ν⁻¹ * v s)) := by ring
  -- Integrate `Ψ'` from `0` to `ξ`
  have hftc := ftc_Ici
    (Φ := fun x => h x * u x)
    (g := fun t => h t * (u' t + a * (ν⁻¹ - 1) * t * u t))
    (hc_h.continuousOn.mul R.cu)
    (hc_h.continuousOn.mul (R.cu'.add ((continuousOn_const.mul continuousOn_id).mul R.cu)))
    hΨ_deriv hξ
  have hint_eq : ∫ t in (0 : ℝ)..ξ, h t * (u' t + a * (ν⁻¹ - 1) * t * u t) =
      coldK a ν⁻¹ (fun s => (lam - μ) * Ψ s - gF s) ξ := by
    unfold coldK
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hξ] at ht
    exact hflux_eq t ht.1
  have hΨξ : Ψ ξ = h ξ * u ξ := by simp [Ψ, max_eq_left hξ]
  have hΨ0 : Ψ 0 = h 0 * u 0 := by simp [Ψ]
  have hcm := coldK_const_mul (a := a) (L := ν⁻¹) (lam - μ) Ψ ξ
  have hcs := coldK_sub (a := a) (L := ν⁻¹)
    (show Continuous (fun s => (lam - μ) * Ψ s) from continuous_const.mul hc_Ψ) hc_gF ξ
  rw [hcs, hcm] at hint_eq
  linarith

/-- **Step 2 Volterra identity** for `v` (clamped to `ℝ` via `max · 0`): from `(directv4:eq:F1)`,
for every `ξ ≥ 0`, `v(ξ) = v(0) + λ 𝒱_1 v(ξ) - 𝒱_1(F ς)(ξ)`. -/
theorem row_v_volterra (R : RowODE a ν lam μ E F u u' v v')
    (hFc : ContinuousOn F (Ici 0)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    let vc : ℝ → ℝ := fun x => v (max x 0)
    let gV : ℝ → ℝ := fun x => F (max x 0) * (-u (max x 0) + ν⁻¹ * v (max x 0))
    vc ξ = vc 0 + lam * coldK a 1 vc ξ - coldK a 1 gV ξ := by
  intro vc gV
  have hc_u : Continuous (fun x => u (max x 0)) := continuous_comp_max_zero R.cu
  have hc_v : Continuous vc := continuous_comp_max_zero R.cv
  have hc_F : Continuous (fun x => F (max x 0)) := continuous_comp_max_zero hFc
  have hc_gV : Continuous gV := hc_F.mul (hc_u.neg.add (continuous_const.mul hc_v))
  have hflux_eq : ∀ t, 0 ≤ t →
      v' t = 1 * expSq (a * 1 / 2) t *
        ∫ s in (0 : ℝ)..t, gw (a * 1) s * (lam * vc s - gV s) := by
    intro t ht
    have hfl := R.flux_v hFc ht
    have he := expSq_mul_gw a t
    have hmul : v' t = expSq (a / 2) t * (gw a t * v' t) := by
      rw [← mul_assoc, he, one_mul]
    rw [hmul, hfl]
    simp only [one_mul, mul_one]
    apply congrArg (fun z => expSq (a / 2) t * z)
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have hs0 : max s 0 = s := max_eq_left hs.1
    simp only [vc, gV, hs0]
    ring
  have hftc := ftc_Ici (Φ := v) (g := v') R.cv R.cv' R.dv hξ
  have hint_eq : ∫ t in (0 : ℝ)..ξ, v' t =
      coldK a 1 (fun s => lam * vc s - gV s) ξ := by
    unfold coldK
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hξ] at ht
    exact hflux_eq t ht.1
  have hvξ : vc ξ = v ξ := by simp [vc, max_eq_left hξ]
  have hv0 : vc 0 = v 0 := by simp [vc]
  have hcm := coldK_const_mul (a := a) (L := 1) lam vc ξ
  have hcs := coldK_sub (a := a) (L := 1)
    (show Continuous (fun s => lam * vc s) from continuous_const.mul hc_v) hc_gV ξ
  rw [hcs, hcm] at hint_eq
  linarith

end ColdVolterra

/-! ### Section 2: Elementary cold Volterra and arithmetic helpers -/

section ColdHelpers

/-- `coldK a L 1 ξ ≤ expSq (a * L / 2) ξ / a` for `a > 0`, `L ≥ 0`, `ξ ≥ 0`. -/
lemma coldK_one_le_expSq_div {a L ξ : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) :
    coldK a L (fun _ => 1) ξ ≤ expSq (a * L / 2) ξ / a := by
  have h1 := coldK_weighted ha hL hξ continuous_const (M := 1) fun s hs => by
    rw [abs_one, one_mul]
    unfold expSq
    exact Real.one_le_exp (by positivity)
  have hnn : 0 ≤ coldK a L (fun _ => 1) ξ := coldK_nonneg hL hξ fun _ _ => zero_le_one
  rw [abs_of_nonneg hnn, one_mul] at h1
  have h2 : (expSq (a * L / 2) ξ - 1) / a ≤ expSq (a * L / 2) ξ / a :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  exact h1.trans h2

/-- `∫_0^ξ m(s) |u(s)| ds ≤ 1 + Np²` for `ξ ∈ [0, 1]`, `a ≥ 0`, from `|u| ≤ 1 + u²`. -/
lemma integral_gw_abs_le {a ξ Np : ℝ} {u : ℝ → ℝ} (ha : 0 ≤ a) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hu_cont : ContinuousOn u (Ici 0))
    (hu_int : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2) :
    ∫ s in (0 : ℝ)..ξ, gw a s * |u s| ≤ 1 + Np ^ 2 := by
  have hcont_abs : ContinuousOn (fun s => gw a s * |u s|) (Icc 0 ξ) :=
    ((continuous_gw a).continuousOn.mul (continuous_abs.comp_continuousOn hu_cont)).mono
      Icc_subset_Ici_self
  have hcont_sq : ContinuousOn (fun s => gw a s * u s ^ 2) (Icc 0 ξ) :=
    ((continuous_gw a).continuousOn.mul (hu_cont.pow 2)).mono Icc_subset_Ici_self
  have h1 : ∫ s in (0 : ℝ)..ξ, gw a s * |u s| ≤
      ∫ s in (0 : ℝ)..ξ, (1 + gw a s * u s ^ 2) := by
    refine intervalIntegral.integral_mono_on hξ0 (hcont_abs.intervalIntegrable_of_Icc hξ0)
      ((continuousOn_const.add hcont_sq).intervalIntegrable_of_Icc hξ0) fun s _ => ?_
    have hg1 : gw a s ≤ 1 := gw_le_one' ha s
    have hg0 : 0 ≤ gw a s := (gw_pos a s).le
    have hab : |u s| ≤ 1 + u s ^ 2 := by
      have : 0 ≤ (|u s| - 1) ^ 2 := sq_nonneg _
      have hs : |u s| ^ 2 = u s ^ 2 := sq_abs (u s)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hab hg0
    linarith
  have h2 : ∫ s in (0 : ℝ)..ξ, (1 + gw a s * u s ^ 2) =
      ξ + ∫ s in (0 : ℝ)..ξ, gw a s * u s ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hcont_sq.intervalIntegrable_of_Icc hξ0), intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_zero]
  have h3 : ∫ s in (0 : ℝ)..ξ, gw a s * u s ^ 2 ≤ ∫ x in Ioi 0, gw a x * u x ^ 2 := by
    rw [intervalIntegral.integral_of_le hξ0]
    exact setIntegral_mono_set hu_int
      (Eventually.of_forall fun x => mul_nonneg (gw_pos a x).le (sq_nonneg _))
      (Eventually.of_forall fun x hx => hx.1)
  linarith

/-- Centre-value lower-weight arithmetic: `2 Np / √(exp(-3/2) * (1/√a)) ≤ 6 Np a` for `a ≥ 1`. -/
lemma centre_value_arith {a Np : ℝ} (ha : 1 ≤ a) (hNp : 0 ≤ Np) :
    2 * Np / √(exp (-(3 / 2 : ℝ)) * (1 / √a)) ≤ 6 * Np * a := by
  have ha0 : 0 < a := by linarith
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha0
  have hss : 0 < √(exp (-(3 / 2 : ℝ)) * (1 / √a)) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hss]
  have he1 : exp (3 / 4 : ℝ) ≤ 3 := by
    have h1 : exp (3 / 4 : ℝ) ≤ exp 1 := exp_le_exp.mpr (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  have hsq : exp (-(3 / 2 : ℝ)) = exp (-(3 / 4 : ℝ)) ^ 2 := by
    rw [← exp_nat_mul]; congr 1; norm_num
  have hinv : exp (3 / 4 : ℝ) * exp (-(3 / 4 : ℝ)) = 1 := by
    rw [← exp_add]; simp
  have h3e : 1 / 3 ≤ exp (-(3 / 4 : ℝ)) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith [exp_pos (-(3 / 4 : ℝ))]
  have ha4 : 1 / a ≤ √(1 / √a) := by
    have h1 : (1 / a) ^ 2 ≤ 1 / √a := by
      have hsle : √a ≤ a ^ 2 := by
        have h1' : √a ≤ a := by
          calc √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = a := Real.sqrt_sq ha0.le
        nlinarith
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hsa]
      nlinarith
    exact Real.le_sqrt_of_sq_le h1
  have hlow : 1 / (3 * a) ≤ √(exp (-(3 / 2 : ℝ)) * (1 / √a)) := by
    rw [Real.sqrt_mul (exp_pos _).le, hsq, Real.sqrt_sq (exp_pos _).le]
    calc 1 / (3 * a) = (1 / 3) * (1 / a) := by ring
      _ ≤ exp (-(3 / 4 : ℝ)) * √(1 / √a) :=
          mul_le_mul h3e ha4 (by positivity) (exp_pos _).le
  calc 2 * Np = 6 * Np * a * (1 / (3 * a)) := by field_simp; ring
    _ ≤ 6 * Np * a * √(exp (-(3 / 2 : ℝ)) * (1 / √a)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Smallness of `|ℓ| * K(r) * (1 + |ℓ| * expSq(|ℓ|L/4)(r) * K(r)) ≤ 1/4` when `a ≥ 400`,
`0 < L ≤ 2`, `r = 1/√a`, and `|ℓ| ≤ 1/2`. -/
lemma cold_centre_small {a L ℓ : ℝ} (ha : 400 ≤ a) (hL0 : 0 < L) (hL2 : L ≤ 2)
    (hℓ : |ℓ| ≤ 1 / 2) :
    |ℓ| * coldK a L (fun _ => 1) (1 / √a) *
      (1 + |ℓ| * expSq (|ℓ| * L / 4) (1 / √a) * coldK a L (fun _ => 1) (1 / √a)) ≤ 1 / 4 := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 ≤ 1 / √a := by positivity
  have hr2 : (1 / √a) ^ 2 = 1 / a := by rw [div_pow, one_pow, Real.sq_sqrt ha0.le]
  have hK : coldK a L (fun _ => 1) (1 / √a) ≤ 3 / a := by
    refine (coldK_one_le_expSq_div ha0 hL0.le hr0).trans ?_
    apply div_le_div_of_nonneg_right _ ha0.le
    unfold expSq
    rw [hr2]
    have h1 : a * L / 2 * (1 / a) = L / 2 := by field_simp
    rw [h1]
    have h2 : exp (L / 2) ≤ exp 1 := exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_lt_d9]
  have hK0 : 0 ≤ coldK a L (fun _ => 1) (1 / √a) := coldK_nonneg hL0.le hr0 fun _ _ => zero_le_one
  have hE : expSq (|ℓ| * L / 4) (1 / √a) ≤ 3 := by
    unfold expSq
    rw [hr2]
    have h1 : |ℓ| * L / 4 * (1 / a) ≤ 1 := by
      rw [mul_one_div, div_le_one ha0]
      nlinarith [abs_nonneg ℓ]
    have h2 : exp (|ℓ| * L / 4 * (1 / a)) ≤ exp 1 := exp_le_exp.mpr h1
    linarith [Real.exp_one_lt_d9]
  have hK400 : coldK a L (fun _ => 1) (1 / √a) ≤ 3 / 400 :=
    hK.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha)
  have h1 : |ℓ| * coldK a L (fun _ => 1) (1 / √a) ≤ 1 / 2 * (3 / 400) :=
    mul_le_mul hℓ hK400 hK0 (by norm_num)
  have h2 : |ℓ| * expSq (|ℓ| * L / 4) (1 / √a) * coldK a L (fun _ => 1) (1 / √a) ≤
      1 / 2 * 3 * (3 / 400) := by
    have ha1 : |ℓ| * expSq (|ℓ| * L / 4) (1 / √a) ≤ 1 / 2 * 3 :=
      mul_le_mul hℓ hE (expSq_pos _ _).le (by norm_num)
    exact mul_le_mul ha1 hK400 hK0 (by norm_num)
  have h3 : 1 + |ℓ| * expSq (|ℓ| * L / 4) (1 / √a) * coldK a L (fun _ => 1) (1 / √a) ≤ 2 := by
    linarith
  have h4 : 0 ≤ 1 + |ℓ| * expSq (|ℓ| * L / 4) (1 / √a) * coldK a L (fun _ => 1) (1 / √a) := by
    have : 0 ≤ |ℓ| * expSq (|ℓ| * L / 4) (1 / √a) * coldK a L (fun _ => 1) (1 / √a) := by
      have := expSq_pos (|ℓ| * L / 4) (1 / √a); positivity
    linarith
  have h5 := mul_le_mul h1 h3 h4 (by norm_num)
  linarith

/-- `exp (-(Mc * log P)) ≤ P ^ (-100 : ℝ)` when `100 ≤ Mc` and `1 ≤ P`. -/
lemma exp_neg_cut_le_inv_pow100 {Mc P : ℝ} (hMc : 100 ≤ Mc) (hP1 : 1 ≤ P) :
    exp (-(Mc * log P)) ≤ (P ^ 100)⁻¹ := by
  have hP0 : 0 < P := by linarith
  have hlog : 0 ≤ log P := Real.log_nonneg hP1
  have h1 : -(Mc * log P) ≤ -(100 * log P) := by nlinarith
  calc exp (-(Mc * log P)) ≤ exp (-(100 * log P)) := exp_le_exp.mpr h1
    _ = (exp (100 * log P))⁻¹ := exp_neg _
    _ = (exp (log P) ^ 100)⁻¹ := by rw [← Real.exp_nat_mul]; norm_num
    _ = (P ^ 100)⁻¹ := by rw [Real.exp_log hP0]

/-- `P * exp (-((Mc * log P - 20) / 50)) ≤ 2 / P` when `100 ≤ Mc` and `1 ≤ P`. -/
lemma hot_rho_le_two_div_P {Mc P : ℝ} (hMc : 100 ≤ Mc) (hP1 : 1 ≤ P) :
    P * exp (-((Mc * log P - 20) / 50)) ≤ 2 / P := by
  have hP0 : 0 < P := by linarith
  have hlog : 0 ≤ log P := Real.log_nonneg hP1
  have he : exp (2 / 5 : ℝ) ≤ 2 := by
    have h1 : exp (2 / 5 : ℝ) ≤ exp (1 / 2 : ℝ) := exp_le_exp.mpr (by norm_num)
    exact h1.trans exp_half_lt_two.le
  have h2 : exp (-((Mc * log P - 20) / 50)) = exp (2 / 5 : ℝ) * exp (-(Mc / 50 * log P)) := by
    rw [← exp_add]; congr 1; ring
  have h3 : exp (-(Mc / 50 * log P)) ≤ (P ^ 2)⁻¹ := by
    have hle : -(Mc / 50 * log P) ≤ -(2 * log P) := by nlinarith
    calc exp (-(Mc / 50 * log P)) ≤ exp (-(2 * log P)) := exp_le_exp.mpr hle
      _ = (exp (2 * log P))⁻¹ := exp_neg _
      _ = (exp (log P) ^ 2)⁻¹ := by rw [← Real.exp_nat_mul]; norm_num
      _ = (P ^ 2)⁻¹ := by rw [Real.exp_log hP0]
  rw [h2]
  calc P * (exp (2 / 5 : ℝ) * exp (-(Mc / 50 * log P)))
      ≤ P * (2 * (P ^ 2)⁻¹) := by gcongr
    _ = 2 / P := by field_simp

end ColdHelpers

/-! ### Section 3: Abstract row-level proof of Lemma `weakdriftv4:density` -/

section DensityCore

variable {Mc a ν lam μ P Cq K Np KL : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **Steps 1 & 2 of Lemma `weakdriftv4:density` (cold fuel and cold temperature)**:
under `RowODE` and `DirectHypM Mc` (`Mc ≥ 100`), with `‖u‖, ‖v‖ ≤ Np` (`1 ≤ Np`), `|lam| ≤ KL / P`
and `P` large enough to absorb the cold forcing and smallness thresholds, on `[0, x_c]`
(`x_c = x(-Mc log P)`):
* `|m(x) u(x)| ≤ (6 Np a + 5) m_ν(x) + 3 (6 Np a + 5) (KL + 10⁵ a⁶) / P`;
* `|u(x)| ≤ (6 Np a + 5) (1 + 360 a² (KL + 10⁵ a⁶))`;
* `|v(x)| ≤ (6 Np a + 5) (1 + 360 KL / a)`. -/
theorem weakdriftv4_cold_core (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hMc : 100 ≤ Mc) (hCq : 0 ≤ Cq) (hNp : 1 ≤ Np) (hKL : 0 ≤ KL)
    (hlam : |lam| ≤ KL / P)
    (hP_forcing : 86400 * Cq * (1 + Np ^ 2) ≤ P ^ 96)
    (hP_ell : 2 * (KL + 10 ^ 5 * a ^ 6) ≤ P) :
    let xc := stripX P (-(Mc * log P))
    (∀ x ∈ Icc 0 xc,
      |gw a x * u x| ≤ (6 * Np * a + 5) * gw (a * ν⁻¹) x +
        3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) / P) ∧
    (∀ x ∈ Icc 0 xc,
      |u x| ≤ (6 * Np * a + 5) * (1 + 360 * a ^ 2 * (KL + 10 ^ 5 * a ^ 6))) ∧
    (∀ x ∈ Icc 0 xc,
      |v x| ≤ (6 * Np * a + 5) * (1 + 360 * KL / a)) := by
  intro xc
  have ha400 : 400 ≤ a := H.ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hL0 : 0 < ν⁻¹ := by linarith
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨hxc0, -⟩ := xi_minus_factsM H
  obtain ⟨hxc1, hxc_half⟩ := xi_minus_le_oneM H
  have hr_pos : 0 < 1 / √a := by positivity
  have hr_le_xc : 1 / √a ≤ xc := by
    have h20 : (20 : ℝ) ≤ √a := by
      rw [show (20 : ℝ) = √(20 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have h1 : 1 / √a ≤ 1 / 20 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h20
    have h2 : 1 / 4 ≤ xc := by
      -- from `H.hcut`: `Mc * log P + 2 ≤ P / 2`, so `xc = 1 - (Mc log P + c₀)/P ≥ 1/2`
      show 1 / 4 ≤ 1 + (-(Mc * log P) - innerC0) / P
      have hc := innerC0_bounds
      have : -(3 / 4 : ℝ) ≤ (-(Mc * log P) - innerC0) / P := by
        rw [le_div_iff₀ hP0]; linarith [H.hcut]
      linarith
    linarith
  -- Bound on `μ ≤ 10⁵ a⁶ / P` and `|λ - μ| ≤ (KL + 10⁵ a⁶) / P ≤ 1/2`
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  have hμ_le : μ ≤ 10 ^ 5 * a ^ 6 / P := by
    have hp : P ^ (-(1 / ν)) ≤ P ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by rw [neg_le_neg_iff, one_div]; exact hL1)
    rw [Real.rpow_neg_one] at hp
    calc μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := H.hμ.2
      _ ≤ 10 ^ 5 * a ^ 6 * P⁻¹ := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 10 ^ 5 * a ^ 6 / P := by ring
  have hℓ_bound : |lam - μ| ≤ (KL + 10 ^ 5 * a ^ 6) / P := by
    calc |lam - μ| ≤ |lam| + |μ| := abs_sub _ _
      _ = |lam| + μ := by rw [abs_of_nonneg hμ0]
      _ ≤ KL / P + 10 ^ 5 * a ^ 6 / P := add_le_add hlam hμ_le
      _ = (KL + 10 ^ 5 * a ^ 6) / P := by ring
  have hℓ_half : |lam - μ| ≤ 1 / 2 :=
    hℓ_bound.trans (by rw [div_le_iff₀ hP0]; linarith)
  have hlam_half : |lam| ≤ 1 / 2 :=
    hlam.trans (by rw [div_le_iff₀ hP0]; nlinarith [pow_nonneg ha0.le 6])
  -- Scale bound `exp (a / 2) ≤ 120 * P`
  have hexp_half : exp (a / 2) ≤ 120 * P := by
    have h1 := H.hm1.1
    have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (a / 2)).le
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
    linarith
  -- Integrated `|ς|` on `[0, ξ] ⊆ [0, 1]`
  have hint_ς : ∀ ξ ∈ Icc 0 xc, ∫ s in (0 : ℝ)..ξ, gw a s * |-u s + ν⁻¹ * v s| ≤ 3 * (1 + Np ^ 2) := by
    intro ξ hξ
    have hξ1 : ξ ≤ 1 := hξ.2.trans hxc1
    have hcu_abs : ContinuousOn (fun s => gw a s * |u s|) (Icc 0 ξ) :=
      ((continuous_gw a).continuousOn.mul (continuous_abs.comp_continuousOn R.cu)).mono
        Icc_subset_Ici_self
    have hcv_abs : ContinuousOn (fun s => gw a s * |v s|) (Icc 0 ξ) :=
      ((continuous_gw a).continuousOn.mul (continuous_abs.comp_continuousOn R.cv)).mono
        Icc_subset_Ici_self
    have hcς : ContinuousOn (fun s => gw a s * |-u s + ν⁻¹ * v s|) (Icc 0 ξ) :=
      ((continuous_gw a).continuousOn.mul
        (continuous_abs.comp_continuousOn (R.cu.neg.add (continuousOn_const.mul R.cv)))).mono
        Icc_subset_Ici_self
    have hmono : ∫ s in (0 : ℝ)..ξ, gw a s * |-u s + ν⁻¹ * v s| ≤
        ∫ s in (0 : ℝ)..ξ, (gw a s * |u s| + 2 * (gw a s * |v s|)) := by
      refine intervalIntegral.integral_mono_on hξ.1 (hcς.intervalIntegrable_of_Icc hξ.1)
        ((hcu_abs.add (continuousOn_const.mul hcv_abs)).intervalIntegrable_of_Icc hξ.1)
        fun s _ => ?_
      have h1 : |-u s + ν⁻¹ * v s| ≤ |u s| + 2 * |v s| := by
        calc |-u s + ν⁻¹ * v s| ≤ |-u s| + |ν⁻¹ * v s| := abs_add_le _ _
          _ = |u s| + ν⁻¹ * |v s| := by rw [abs_neg, abs_mul, abs_of_pos hL0]
          _ ≤ |u s| + 2 * |v s| := by nlinarith [abs_nonneg (v s)]
      have hg0 : 0 ≤ gw a s := (gw_pos a s).le
      nlinarith [mul_le_mul_of_nonneg_left h1 hg0]
    have hadd := intervalIntegral.integral_add (μ := volume)
      (hcu_abs.intervalIntegrable_of_Icc hξ.1)
      ((show ContinuousOn (fun s => 2 * (gw a s * |v s|)) (Icc 0 ξ) from
        continuousOn_const.mul hcv_abs).intervalIntegrable_of_Icc hξ.1)
    have hcmul := intervalIntegral.integral_const_mul (μ := volume) (a := (0 : ℝ)) (b := ξ)
      (2 : ℝ) (fun s => gw a s * |v s|)
    have huI := integral_gw_abs_le ha0.le hξ.1 hξ1 R.cu hu hu2
    have hvI := integral_gw_abs_le ha0.le hξ.1 hξ1 R.cv hv hv2
    linarith
  -- Combined forcing smallness: `86400 * Cq * (1 + Np^2) * P^4 * exp(-(Mc log P)) ≤ 1`
  have hP4_cut : 86400 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) ≤ 1 := by
    have hcut := exp_neg_cut_le_inv_pow100 hMc hP1
    calc 86400 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P))
        ≤ 86400 * Cq * (1 + Np ^ 2) * P ^ 4 * (P ^ 100)⁻¹ := by gcongr
      _ = 86400 * Cq * (1 + Np ^ 2) / P ^ 96 := by field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hP_forcing
  -- Step 1: Cold fuel `Ψ = h u`
  let hfun : ℝ → ℝ := fun x => exp (a * (ν⁻¹ - 1) * x ^ 2 / 2)
  let Ψ : ℝ → ℝ := fun x => hfun (max x 0) * u (max x 0)
  let gF : ℝ → ℝ := fun x => hfun (max x 0) * E (max x 0) * (-u (max x 0) + ν⁻¹ * v (max x 0))
  have hc_h : Continuous hfun := by unfold hfun; fun_prop
  have hc_Ψ : Continuous Ψ :=
    (hc_h.comp (continuous_id.max continuous_const)).mul (continuous_comp_max_zero R.cu)
  have hc_gF : Continuous gF :=
    ((hc_h.comp (continuous_id.max continuous_const)).mul (continuous_comp_max_zero H.hEc)).mul
      ((continuous_comp_max_zero R.cu).neg.add
        (continuous_const.mul (continuous_comp_max_zero R.cv)))
  have hΨ_eq : ∀ ξ ∈ Icc 0 xc, Ψ ξ = Ψ 0 + (lam - μ) * coldK a ν⁻¹ Ψ ξ - coldK a ν⁻¹ gF ξ :=
    fun ξ hξ => row_psi_volterra R hν0.ne' H.hEc hξ.1
  have hgF_bd : ∀ ξ ∈ Icc 0 xc, |coldK a ν⁻¹ gF ξ| ≤ 1 := by
    intro ξ hξ
    have hξ1 : ξ ≤ 1 := hξ.2.trans hxc1
    have hfb := cold_forcing_bound ha0.le hL0.le hξ.1 hc_gF
    have hexp_nu : expSq (a * ν⁻¹ / 2) ξ ≤ 14400 * P ^ 2 := by
      unfold expSq
      have h1 : a * ν⁻¹ / 2 * ξ ^ 2 ≤ a := by
        have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1]
        nlinarith [mul_le_mul_of_nonneg_left hξ2 ha0.le]
      calc exp (a * ν⁻¹ / 2 * ξ ^ 2) ≤ exp a := exp_le_exp.mpr h1
        _ = exp (a / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
        _ ≤ (120 * P) ^ 2 := pow_le_pow_left₀ (exp_pos _).le hexp_half 2
        _ = 14400 * P ^ 2 := by ring
    have hint : ∫ s in (0 : ℝ)..ξ, gw (a * ν⁻¹) s * |gF s| ≤
        Cq * P ^ 2 * exp (-(Mc * log P)) * (3 * (1 + Np ^ 2)) := by
      have hEc0 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) := by positivity
      have hmono : ∫ s in (0 : ℝ)..ξ, gw (a * ν⁻¹) s * |gF s| ≤
          ∫ s in (0 : ℝ)..ξ, (Cq * P ^ 2 * exp (-(Mc * log P))) * (gw a s * |-u s + ν⁻¹ * v s|) := by
        refine intervalIntegral.integral_mono_on hξ.1
          (((continuous_gw _).mul (continuous_abs.comp hc_gF)).intervalIntegrable _ _)
          ((continuousOn_const.mul ((continuous_gw a).continuousOn.mul
            (continuous_abs.comp_continuousOn
              (R.cu.neg.add (continuousOn_const.mul R.cv))))).mono
            Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hξ.1) fun s hs => ?_
        have hs0 : max s 0 = s := max_eq_left hs.1
        have hs_xc : s ∈ Icc 0 xc := ⟨hs.1, hs.2.trans hξ.2⟩
        simp only [gF, hs0]
        rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (H.hE s hs.1).1]
        have he := gw_nu_mul_h a ν s
        have hEs := H.hH4 s hs_xc
        calc gw (a * ν⁻¹) s * (hfun s * E s * |-u s + ν⁻¹ * v s|)
            = (gw (a * ν⁻¹) s * hfun s) * E s * |-u s + ν⁻¹ * v s| := by ring
          _ = E s * (gw a s * |-u s + ν⁻¹ * v s|) := by rw [he]; ring
          _ ≤ (Cq * P ^ 2 * exp (-(Mc * log P))) * (gw a s * |-u s + ν⁻¹ * v s|) :=
              mul_le_mul_of_nonneg_right hEs (mul_nonneg (gw_pos a s).le (abs_nonneg _))
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (hint_ς ξ hξ) hEc0)
    have hcoeff : ξ * (ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ) ≤ 28800 * P ^ 2 := by
      have h1 : ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ ≤ 2 * (14400 * P ^ 2) :=
        mul_le_mul hL2 hexp_nu (expSq_pos _ _).le (by norm_num)
      have h2 := mul_le_mul hξ1 h1 (mul_nonneg hL0.le (expSq_pos _ _).le) zero_le_one
      linarith
    have hint0 : 0 ≤ ∫ s in (0 : ℝ)..ξ, gw (a * ν⁻¹) s * |gF s| :=
      intervalIntegral.integral_nonneg hξ.1 fun s _ => mul_nonneg (gw_pos _ _).le (abs_nonneg _)
    calc |coldK a ν⁻¹ gF ξ|
        ≤ ξ * (ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ) * ∫ s in (0 : ℝ)..ξ, gw (a * ν⁻¹) s * |gF s| := hfb
      _ ≤ (28800 * P ^ 2) * (Cq * P ^ 2 * exp (-(Mc * log P)) * (3 * (1 + Np ^ 2))) :=
          mul_le_mul hcoeff hint hint0 (by positivity)
      _ = 86400 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) := by ring
      _ ≤ 1 := hP4_cut
  -- Centre value `|Ψ(0)| ≤ 6 Np a + 4`
  have hΨ_close := cold_centre_close ha0 hL0 hr_pos.le hr_le_xc hc_Ψ hΨ_eq hgF_bd
    (cold_centre_small ha400 hL0 hL2 hℓ_half)
  have hw_low : ∀ x ∈ Icc 0 (1 / √a), exp (-(3 / 2 : ℝ)) ≤ gw (a * (2 * ν⁻¹ - 1)) x := by
    intro x hx
    unfold gw
    apply exp_le_exp.mpr
    have hx2 : x ^ 2 ≤ 1 / a := by
      have := pow_le_pow_left₀ hx.1 hx.2 2
      rwa [div_pow, one_pow, Real.sq_sqrt ha0.le] at this
    have hcoef : 0 ≤ a * (2 * ν⁻¹ - 1) := by nlinarith
    have hmul : a * (2 * ν⁻¹ - 1) * x ^ 2 ≤ 2 * ν⁻¹ - 1 := by
      calc a * (2 * ν⁻¹ - 1) * x ^ 2 ≤ a * (2 * ν⁻¹ - 1) * (1 / a) :=
            mul_le_mul_of_nonneg_left hx2 hcoef
        _ = 2 * ν⁻¹ - 1 := by field_simp
    linarith
  have hw_L2 : ∫ x in (0 : ℝ)..(1 / √a), gw (a * (2 * ν⁻¹ - 1)) x * Ψ x ^ 2 ≤ Np ^ 2 := by
    have heq : ∫ x in (0 : ℝ)..(1 / √a), gw (a * (2 * ν⁻¹ - 1)) x * Ψ x ^ 2 =
        ∫ x in (0 : ℝ)..(1 / √a), gw a x * u x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hr_pos.le] at hx
      simp only [Ψ, hfun, max_eq_left hx.1, mul_pow, ← mul_assoc, gw_centre_mul_h_sq]
    rw [heq, intervalIntegral.integral_of_le hr_pos.le]
    exact (setIntegral_mono_set hu
      (Eventually.of_forall fun x => mul_nonneg (gw_pos a x).le (sq_nonneg _))
      (Eventually.of_forall fun x (hx : x ∈ Ioc (0 : ℝ) (1 / √a)) => hx.1)).trans hu2
  have hΨ0_bd : |Ψ 0| ≤ 6 * Np * a + 4 := by
    have h1 := cold_centre_value hr_pos (exp_pos _) (by linarith) hc_Ψ (continuous_gw _)
      hw_low hΨ_close hw_L2
    linarith [centre_value_arith ha1 (by linarith : 0 ≤ Np)]
  -- Step 1 majorant
  have hbz_u : |lam - μ| * ν⁻¹ * xc ^ 2 / 4 ≤ 1 := by
    have hxc2 : xc ^ 2 ≤ 1 := by nlinarith
    have h1 : |lam - μ| * ν⁻¹ ≤ 1 := by nlinarith [abs_nonneg (lam - μ)]
    nlinarith [sq_nonneg xc]
  have hΨ_maj := cold_row_majorant_e ha0 hL0 hxc0 hbz_u hc_Ψ hΨ_eq hgF_bd
  have hcold_weight : ∀ x ∈ Icc 0 xc,
      |gw a x * u x| ≤ (6 * Np * a + 5) * gw (a * ν⁻¹) x +
        3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) / P := by
    intro x hx
    have h1 := hΨ_maj x hx
    have hK := coldK_one_le_expSq_div ha0 hL0.le hx.1
    have he1 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : exp 1 * |lam - μ| * coldK a ν⁻¹ (fun _ => 1) x ≤
        3 * |lam - μ| * (expSq (a * ν⁻¹ / 2) x / a) := by
      have hK0 : 0 ≤ coldK a ν⁻¹ (fun _ => 1) x := coldK_nonneg hL0.le hx.1 fun _ _ => zero_le_one
      exact mul_le_mul (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)) hK hK0 (by positivity)
    have h3 : |Ψ x| ≤ (6 * Np * a + 5) * (1 + 3 * |lam - μ| * (expSq (a * ν⁻¹ / 2) x / a)) := by
      have hA : |Ψ 0| + 1 ≤ 6 * Np * a + 5 := by linarith
      have hB0 : 0 ≤ 1 + exp 1 * |lam - μ| * coldK a ν⁻¹ (fun _ => 1) x := by
        have := coldK_nonneg (a := a) hL0.le hx.1 (φ := fun _ => 1) fun _ _ => zero_le_one
        positivity
      exact h1.trans (mul_le_mul hA (by linarith) hB0 (by positivity))
    have hEq : |gw a x * u x| = gw (a * ν⁻¹) x * |Ψ x| := by
      simp only [Ψ, max_eq_left hx.1]
      rw [← gw_nu_mul_h a ν x, mul_assoc, abs_mul, abs_of_pos (gw_pos _ _)]
    rw [hEq]
    have h4 := mul_le_mul_of_nonneg_left h3 (gw_pos (a * ν⁻¹) x).le
    have hcancel : gw (a * ν⁻¹) x * expSq (a * ν⁻¹ / 2) x = 1 := by
      rw [mul_comm]; exact expSq_mul_gw (a * ν⁻¹) x
    have h5 : gw (a * ν⁻¹) x * ((6 * Np * a + 5) *
        (1 + 3 * |lam - μ| * (expSq (a * ν⁻¹ / 2) x / a))) =
        (6 * Np * a + 5) * gw (a * ν⁻¹) x + 3 * (6 * Np * a + 5) * |lam - μ| / a := by
      linear_combination 3 * (6 * Np * a + 5) * |lam - μ| / a * hcancel
    rw [h5] at h4
    have h6 : |lam - μ| / a ≤ (KL + 10 ^ 5 * a ^ 6) / P := by
      calc |lam - μ| / a ≤ |lam - μ| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos ha1
        _ = |lam - μ| := div_one _
        _ ≤ (KL + 10 ^ 5 * a ^ 6) / P := hℓ_bound
    have h7 : 3 * (6 * Np * a + 5) * |lam - μ| / a ≤
        3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) / P := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hcold_u : ∀ x ∈ Icc 0 xc,
      |u x| ≤ (6 * Np * a + 5) * (1 + 360 * a ^ 2 * (KL + 10 ^ 5 * a ^ 6)) := by
    intro x hx
    have hw := hcold_weight x hx
    have hgx : 0 < gw a x := gw_pos a x
    rw [abs_mul, abs_of_pos hgx] at hw
    have hratio : gw (a * ν⁻¹) x ≤ gw a x := by
      unfold gw
      apply exp_le_exp.mpr
      have : a * x ^ 2 ≤ a * ν⁻¹ * x ^ 2 := by
        have := mul_le_mul_of_nonneg_left hL1 ha0.le
        nlinarith [sq_nonneg x]
      linarith
    have hglow : 1 / (120 * a ^ 2 * P) ≤ gw a x := by
      have hx1 : x ≤ 1 := hx.2.trans hxc1
      have h1 : gw a 1 ≤ gw a x := gw_le_gw ha0.le hx.1 hx1
      have h2 : 1 / (120 * a ^ 2 * P) ≤ gw a 1 := by
        unfold gw
        rw [one_pow, mul_one, neg_div, div_le_iff₀ (by positivity)]
        have := H.hm1.2
        have e : P * exp (-(a / 2)) * (120 * a ^ 2) = 120 * a ^ 2 * P * exp (-(a / 2)) := by ring
        have h3 : 1 / 120 ≤ P * exp (-(a / 2)) := H.hm1.1
        have h4 : 1 ≤ 120 * (P * exp (-(a / 2))) := by linarith
        have ha2 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha1
        nlinarith [mul_pos hP0 (exp_pos (-(a / 2)))]
      exact h2.trans h1
    have hPinv : 1 / P / gw a x ≤ 120 * a ^ 2 := by
      rw [div_le_iff₀ hgx]
      have h1 := mul_le_mul_of_nonneg_left hglow (by positivity : (0 : ℝ) ≤ 120 * a ^ 2)
      have e : 120 * a ^ 2 * (1 / (120 * a ^ 2 * P)) = 1 / P := by field_simp
      linarith
    have hdiv : |u x| ≤ (6 * Np * a + 5) * (gw (a * ν⁻¹) x / gw a x) +
        3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) * (1 / P / gw a x) := by
      have := div_le_div_of_nonneg_right hw hgx.le
      rw [mul_div_cancel_left₀ _ hgx.ne', add_div] at this
      refine this.trans (le_of_eq ?_)
      ring
    have hr1 : gw (a * ν⁻¹) x / gw a x ≤ 1 := (div_le_one hgx).mpr hratio
    have hterm1 : (6 * Np * a + 5) * (gw (a * ν⁻¹) x / gw a x) ≤ 6 * Np * a + 5 :=
      mul_le_of_le_one_right (by positivity) hr1
    have hterm2 : 3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) * (1 / P / gw a x) ≤
        3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) * (120 * a ^ 2) :=
      mul_le_mul_of_nonneg_left hPinv (by positivity)
    linarith
  -- Step 2: Cold temperature `v`
  let vc : ℝ → ℝ := fun x => v (max x 0)
  let gV : ℝ → ℝ := fun x => F (max x 0) * (-u (max x 0) + ν⁻¹ * v (max x 0))
  have hc_vc : Continuous vc := continuous_comp_max_zero R.cv
  have hc_gV : Continuous gV :=
    (continuous_comp_max_zero H.hFc).mul
      ((continuous_comp_max_zero R.cu).neg.add
        (continuous_const.mul (continuous_comp_max_zero R.cv)))
  have hv_eq : ∀ ξ ∈ Icc 0 xc, vc ξ = vc 0 + lam * coldK a 1 vc ξ - coldK a 1 gV ξ :=
    fun ξ hξ => row_v_volterra R H.hFc hξ.1
  have hgV_bd : ∀ ξ ∈ Icc 0 xc, |coldK a 1 gV ξ| ≤ 1 := by
    intro ξ hξ
    have hξ1 : ξ ≤ 1 := hξ.2.trans hxc1
    have hfb := cold_forcing_bound ha0.le zero_le_one hξ.1 hc_gV
    have hexp1 : expSq (a * 1 / 2) ξ ≤ 120 * P := by
      unfold expSq
      rw [mul_one]
      have h1 : a / 2 * ξ ^ 2 ≤ a / 2 := by
        have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1]
        nlinarith
      exact (exp_le_exp.mpr h1).trans hexp_half
    have hint : ∫ s in (0 : ℝ)..ξ, gw (a * 1) s * |gV s| ≤
        Cq * P ^ 3 * exp (-(Mc * log P)) * (3 * (1 + Np ^ 2)) := by
      have hFc0 : 0 ≤ Cq * P ^ 3 * exp (-(Mc * log P)) := by positivity
      have hmono : ∫ s in (0 : ℝ)..ξ, gw (a * 1) s * |gV s| ≤
          ∫ s in (0 : ℝ)..ξ, (Cq * P ^ 3 * exp (-(Mc * log P))) * (gw a s * |-u s + ν⁻¹ * v s|) := by
        refine intervalIntegral.integral_mono_on hξ.1
          (((continuous_gw _).mul (continuous_abs.comp hc_gV)).intervalIntegrable _ _)
          ((continuousOn_const.mul ((continuous_gw a).continuousOn.mul
            (continuous_abs.comp_continuousOn
              (R.cu.neg.add (continuousOn_const.mul R.cv))))).mono
            Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hξ.1) fun s hs => ?_
        have hs0 : max s 0 = s := max_eq_left hs.1
        have hs_xc : s ∈ Icc 0 xc := ⟨hs.1, hs.2.trans hξ.2⟩
        simp only [gV, hs0, mul_one]
        have hFs_eq : F s = E s * f s := H.hF s hs.1
        have hf_pos : 0 < f s := (H.henv s hs.1).1
        have hf_le : f s ≤ P := (H.hfcold s hs_xc).trans H.hf0
        have hFs0 : 0 ≤ F s := by rw [hFs_eq]; exact mul_nonneg (H.hE s hs.1).1 hf_pos.le
        have hFs_le : F s ≤ Cq * P ^ 3 * exp (-(Mc * log P)) := by
          rw [hFs_eq]
          calc E s * f s ≤ (Cq * P ^ 2 * exp (-(Mc * log P))) * P :=
                mul_le_mul (H.hH4 s hs_xc) hf_le hf_pos.le (by positivity)
            _ = Cq * P ^ 3 * exp (-(Mc * log P)) := by ring
        rw [abs_mul, abs_of_nonneg hFs0]
        calc gw a s * (F s * |-u s + ν⁻¹ * v s|)
            = F s * (gw a s * |-u s + ν⁻¹ * v s|) := by ring
          _ ≤ (Cq * P ^ 3 * exp (-(Mc * log P))) * (gw a s * |-u s + ν⁻¹ * v s|) :=
              mul_le_mul_of_nonneg_right hFs_le (mul_nonneg (gw_pos a s).le (abs_nonneg _))
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (hint_ς ξ hξ) hFc0)
    have hint0 : 0 ≤ ∫ s in (0 : ℝ)..ξ, gw (a * 1) s * |gV s| :=
      intervalIntegral.integral_nonneg hξ.1 fun s _ => mul_nonneg (gw_pos _ _).le (abs_nonneg _)
    have hcoeff : ξ * (1 * expSq (a * 1 / 2) ξ) ≤ 120 * P := by
      rw [one_mul]
      exact (mul_le_mul hξ1 hexp1 (expSq_pos _ _).le zero_le_one).trans (by linarith)
    calc |coldK a 1 gV ξ|
        ≤ ξ * (1 * expSq (a * 1 / 2) ξ) * ∫ s in (0 : ℝ)..ξ, gw (a * 1) s * |gV s| := hfb
      _ ≤ (120 * P) * (Cq * P ^ 3 * exp (-(Mc * log P)) * (3 * (1 + Np ^ 2))) :=
          mul_le_mul hcoeff hint hint0 (by positivity)
      _ = 360 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) := by ring
      _ ≤ 86400 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) := by
          have : 0 ≤ Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) := by positivity
          linarith
      _ ≤ 1 := hP4_cut
  have hv_close := cold_centre_close ha0 one_pos hr_pos.le hr_le_xc hc_vc hv_eq hgV_bd
    (cold_centre_small ha400 one_pos (by norm_num) hlam_half)
  have hwv_low : ∀ x ∈ Icc 0 (1 / √a), exp (-(3 / 2 : ℝ)) ≤ gw a x := by
    intro x hx
    unfold gw
    apply exp_le_exp.mpr
    have hx2 : x ^ 2 ≤ 1 / a := by
      have := pow_le_pow_left₀ hx.1 hx.2 2
      rwa [div_pow, one_pow, Real.sq_sqrt ha0.le] at this
    have : a * x ^ 2 ≤ 1 := by
      calc a * x ^ 2 ≤ a * (1 / a) := mul_le_mul_of_nonneg_left hx2 ha0.le
        _ = 1 := by field_simp
    linarith
  have hwv_L2 : ∫ x in (0 : ℝ)..(1 / √a), gw a x * vc x ^ 2 ≤ Np ^ 2 := by
    have heq : ∫ x in (0 : ℝ)..(1 / √a), gw a x * vc x ^ 2 =
        ∫ x in (0 : ℝ)..(1 / √a), gw a x * v x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hr_pos.le] at hx
      simp only [vc, max_eq_left hx.1]
    rw [heq, intervalIntegral.integral_of_le hr_pos.le]
    exact (setIntegral_mono_set hv
      (Eventually.of_forall fun x => mul_nonneg (gw_pos a x).le (sq_nonneg _))
      (Eventually.of_forall fun x (hx : x ∈ Ioc (0 : ℝ) (1 / √a)) => hx.1)).trans hv2
  have hv0_bd : |vc 0| ≤ 6 * Np * a + 4 := by
    have h1 := cold_centre_value hr_pos (exp_pos _) (by linarith) hc_vc (continuous_gw a)
      hwv_low hv_close hwv_L2
    linarith [centre_value_arith ha1 (by linarith : 0 ≤ Np)]
  have hbz_v : |lam| * 1 * xc ^ 2 / 4 ≤ 1 := by
    have hxc2 : xc ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg lam]
  have hv_maj := cold_row_majorant_e ha0 one_pos hxc0 hbz_v hc_vc hv_eq hgV_bd
  have hcold_v : ∀ x ∈ Icc 0 xc, |v x| ≤ (6 * Np * a + 5) * (1 + 360 * KL / a) := by
    intro x hx
    have h1 := hv_maj x hx
    simp only [vc, max_eq_left hx.1] at h1
    have hK := coldK_one_le_expSq_div ha0 zero_le_one hx.1
    have hexp1 : expSq (a * 1 / 2) x ≤ 120 * P := by
      unfold expSq
      rw [mul_one]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.trans hxc1]
      exact (exp_le_exp.mpr (by nlinarith)).trans hexp_half
    have hK_le : coldK a 1 (fun _ => 1) x ≤ 120 * P / a :=
      hK.trans (div_le_div_of_nonneg_right hexp1 ha0.le)
    have he1 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : exp 1 * |lam| * coldK a 1 (fun _ => 1) x ≤ 360 * KL / a := by
      have hK0 : 0 ≤ coldK a 1 (fun _ => 1) x := coldK_nonneg zero_le_one hx.1 fun _ _ => zero_le_one
      have h3 : exp 1 * |lam| ≤ 3 * (KL / P) :=
        mul_le_mul he1 hlam (abs_nonneg _) (by norm_num)
      calc exp 1 * |lam| * coldK a 1 (fun _ => 1) x
          ≤ (3 * (KL / P)) * (120 * P / a) := mul_le_mul h3 hK_le hK0 (by positivity)
        _ = 360 * KL / a := by field_simp; ring
    have hB0 : 0 ≤ 1 + exp 1 * |lam| * coldK a 1 (fun _ => 1) x := by
      have := coldK_nonneg (a := a) zero_le_one hx.1 (φ := fun _ => 1) fun _ _ => zero_le_one
      positivity
    exact h1.trans (mul_le_mul (by linarith) (by linarith) hB0 (by positivity))
  exact ⟨hcold_weight, hcold_u, hcold_v⟩

set_option maxHeartbeats 2500000 in
/-- **Step 3 of Lemma `weakdriftv4:density` (strip and hot half-line)**:
given the cold endpoint bounds `|u(x_c)| ≤ B_c`, `|v(x_c)| ≤ B_c` and the direct-adjoint setup at
cut `Mc ≥ 100`, we improve `S_v = sup_{x ≥ x_c} |v(x)| / (1 + x)` to polynomial size and obtain
`|u(x)| + |v(x)| ≤ N(a) (1 + x)` for all `x ≥ x_c`. -/
theorem weakdriftv4_hot_core (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hCq : 0 ≤ Cq) (hNp : 1 ≤ Np) (hKL : 0 ≤ KL)
    (hlam : |lam| ≤ KL / P) (hlama : |lam| ≤ a / 16) (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P)
    (hP_forcing : 86400 * Cq * (1 + Np ^ 2) ≤ P ^ 96)
    (hP_lam : 6 * KL + 2 * 10 ^ 5 ≤ P)
    {Bc : ℝ} (hBc0 : 0 ≤ Bc) (hvc : |v (stripX P (-(Mc * log P)))| ≤ Bc) :
    let Y := thmBY Mc K Cq a
    let Nstrip := Bc + 240 * (KL + 1) * (1 + Np ^ 2) +
      42 * 10 ^ 12 * Y ^ 8 * (KL + 6 * 10 ^ 7 * Y ^ 8 + 1) * Np
    ∀ x ≥ stripX P (-(Mc * log P)),
      |u x| + |v x| ≤ (12 * Nstrip + 11 * (7 * 10 ^ 12 * Y ^ 8 *
        (KL + 6 * 10 ^ 7 * Y ^ 8 + 1) * Np)) * (1 + x) := by
  intro Y Nstrip
  have ha0 : 0 < a := by linarith [H.ha]
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hNp0 : 0 < Np := by linarith
  have hreg := regime_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hμ0, hμ1⟩ := mu_le_one_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hα₁, hα23, hθ, hθw, hc, hCV, has, hP5, hPa, hP40, hfsmall, -⟩ :=
    thmB_conditionsM hMc hreg H.hcut hK0 hCq hlama hPbig
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ := nu_conditions H.hν1 H.hν2 H.ha haν hμ0 hμ1
  obtain ⟨hY1, -, -, -, -, -, -⟩ := thmBY_facts hMc hK0 hCq ha0.le
  have hY0 : 0 ≤ Y := by linarith
  set xc := stripX P (-(Mc * log P)) with hxc_def
  set xp := stripX P (Mc * log P) with hxp_def
  obtain ⟨hxc0, hxc_le_xp⟩ := xi_minus_factsM H
  obtain ⟨-, hxc_pos_le⟩ := xi_minus_le_oneM H
  obtain ⟨hxp1, hxp2, -⟩ := xi_plus_factsM H
  have hxc_pos : 0 < xc := lt_of_lt_of_le (by positivity) hxc_pos_le
  -- 1. Initial coarse bound on `S_v` from `thmB_row`
  obtain ⟨hSv_coarse, -, -, -⟩ := thmB_row R H G hu hv hNp0 hu2 hv2 hMc hK0 hK hCq hlama haν hPbig
  set S₀ := 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) * Np with hS₀_def
  have hS₀0 : 0 ≤ S₀ := by positivity
  -- Scale by `Np⁻¹` to get the strip bound `|ς| ≤ Sgb` via `actual_strip_closeM` + `thmB_Sg_rhs`
  set c := Np⁻¹ with hc_def
  have hc0 : 0 < c := inv_pos.mpr hNp0
  have hcN : c * Np = 1 := inv_mul_cancel₀ hNp0.ne'
  have hu2' : ∫ x in Ioi 0, gw a x * (c * u x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow, integral_scale_sq]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hv2' : ∫ x in Ioi 0, gw a x * (c * v x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow, integral_scale_sq]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hSv_scaled : ∀ ξ ≥ xc, |(c * v ξ)| ≤ (c * S₀) * (1 + ξ) := by
    intro ξ hξ
    rw [abs_mul, abs_of_pos hc0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSv_coarse ξ hξ) hc0.le
  have hcl := actual_strip_closeM (R.smul c) H (G.smul c) (integrableOn_scale_sq hu c) hu2'
    (integrableOn_scale_sq hv c) hv2' (mul_nonneg hc0.le hS₀0) hSv_scaled hK0 hK hlama hμ1
    hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23
  obtain ⟨-, hSgrhs⟩ := thmB_Sg_rhs H hMc hK0 hCq hlama hPbig (mul_nonneg hc0.le hS₀0)
  -- Clean upper bound on `Sgb := 7·10¹² Y⁸ (KL + 6·10⁷ Y⁸ + 1) Np / P`
  set A_sg := 7 * 10 ^ 12 * Y ^ 8 * (KL + 6 * 10 ^ 7 * Y ^ 8 + 1) * Np with hAsg_def
  have hAsg0 : 0 ≤ A_sg := by positivity
  have hSgb_strip : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ A_sg / P := by
    intro η hη
    have h1 := hcl η hη
    have h2 : |stripS ν (fun x => c * u x) (fun x => c * v x) P η| ≤
        clC1M Mc a ν P K * clXM Mc a ν P Cq lam 1 + clC2M Mc a ν P K lam * (c * S₀) := by
      have h0 : |stripS ν (fun x => c * u x) (fun x => c * v x) P η| ≤
          |stripS ν (fun x => c * u x) (fun x => c * v x) P η| +
          |stripS' ν (fun x => c * u' x) (fun x => c * v' x) P η| := by
        linarith [abs_nonneg (stripS' ν (fun x => c * u' x) (fun x => c * v' x) P η)]
      refine (h0.trans h1).trans (le_of_eq ?_)
      unfold clC1M clC2M clXM; ring
    have h3 : |stripS ν (fun x => c * u x) (fun x => c * v x) P η| =
        c * |stripS ν u v P η| := by
      unfold stripS
      have e : -(c * u (stripX P η)) + ν⁻¹ * (c * v (stripX P η)) =
          c * (-u (stripX P η) + ν⁻¹ * v (stripX P η)) := by ring
      rw [e, abs_mul, abs_of_pos hc0]
    rw [h3] at h2
    have h4 := h2.trans hSgrhs
    have h5 := mul_le_mul_of_nonneg_left h4 hNp0.le
    rw [← mul_assoc, mul_inv_cancel₀ hNp0.ne', one_mul] at h5
    -- Bound the parenthesis `Np * (|lam| + c S₀ / (P√P) + P exp(-Mc log P / 2))`
    have hterm_lam : |lam| ≤ KL / P := hlam
    have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
    have hlam_sP : |lam| ≤ √P := by
      have h1' : KL / P ≤ 1 := (div_le_one hP0).mpr (by linarith)
      have h2' : 1 ≤ √P := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
      linarith
    have hterm_S : c * S₀ / (P * √P) ≤ 6 * 10 ^ 7 * Y ^ 8 / P := by
      have hcS : c * S₀ = 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) := by
        rw [hS₀_def, hc_def]; field_simp [hNp0.ne']
      rw [hcS]
      have hle : √P + |lam| ≤ 2 * √P := by linarith
      calc 3 * 10 ^ 7 * Y ^ 8 * (√P + |lam|) / (P * √P)
          ≤ 3 * 10 ^ 7 * Y ^ 8 * (2 * √P) / (P * √P) := by gcongr
        _ = 6 * 10 ^ 7 * Y ^ 8 / P := by field_simp; ring
    have hterm_exp : P * exp (-(Mc * log P) / 2) ≤ 1 / P := by
      have hlog : 0 ≤ log P := Real.log_nonneg hP1
      have hle : -(Mc * log P) / 2 ≤ -(2 * log P) := by nlinarith
      calc P * exp (-(Mc * log P) / 2) ≤ P * exp (-(2 * log P)) := by gcongr
        _ = P * (P ^ 2)⁻¹ := by
            rw [exp_neg, show (2 : ℝ) * log P = ((2 : ℕ) : ℝ) * log P by norm_num,
              Real.exp_nat_mul, Real.exp_log hP0]
        _ = 1 / P := by field_simp
    have hpar : |lam| + c * S₀ / (P * √P) + P * exp (-(Mc * log P) / 2) ≤
        (KL + 6 * 10 ^ 7 * Y ^ 8 + 1) / P := by
      have : KL / P + 6 * 10 ^ 7 * Y ^ 8 / P + 1 / P = (KL + 6 * 10 ^ 7 * Y ^ 8 + 1) / P := by
        ring
      linarith
    refine h5.trans ?_
    calc Np * (7 * 10 ^ 12 * Y ^ 8 * (|lam| + c * S₀ / (P * √P) + P * exp (-(Mc * log P) / 2)))
        ≤ Np * (7 * 10 ^ 12 * Y ^ 8 * ((KL + 6 * 10 ^ 7 * Y ^ 8 + 1) / P)) := by gcongr
      _ = A_sg / P := by rw [hAsg_def]; ring
  have hSgb_x : ∀ x ∈ Icc xc xp, |-u x + ν⁻¹ * v x| ≤ A_sg / P :=
    strip_sigma_xiM H hSgb_strip
  -- 2. Strip slope and strip values of `v` and `u`
  have hsl := actual_strip_slopeM R H hu hu2 hv hv2 hSgb_strip (by linarith [hc]) has
  have hexp_half : exp (a / 2) ≤ 120 * P := by
    have h1 := H.hm1.1
    have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (a / 2)).le
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
    linarith
  have hgw1_inv : 1 / gw a 1 ≤ 120 * P := by
    unfold gw
    rw [one_pow, mul_one, neg_div, one_div, exp_neg, inv_inv]
    exact hexp_half
  have hP4_cut : 86400 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) ≤ 1 := by
    have hcut := exp_neg_cut_le_inv_pow100 hMc hP1
    calc 86400 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P))
        ≤ 86400 * Cq * (1 + Np ^ 2) * P ^ 4 * (P ^ 100)⁻¹ := by gcongr
      _ = 86400 * Cq * (1 + Np ^ 2) / P ^ 96 := by field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hP_forcing
  have hslope_strip : ∀ ξ ∈ Icc xc xp, |v' ξ| ≤ 240 * (KL + 1) * (1 + Np ^ 2) + 6 * A_sg := by
    intro ξ hξ
    have h1 := hsl ξ hξ
    have h2 : 2 * (|lam| * (1 + Np ^ 2) +
        Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / gw a 1 ≤
        240 * (KL + 1) * (1 + Np ^ 2) := by
      have hnum0 : 0 ≤ |lam| * (1 + Np ^ 2) +
          Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) := by positivity
      have hdiv : 2 * (|lam| * (1 + Np ^ 2) +
          Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / gw a 1 ≤
          240 * P * (|lam| * (1 + Np ^ 2) +
            Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) := by
        rw [div_eq_mul_one_div]
        have hmul := mul_le_mul_of_nonneg_left hgw1_inv
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnum0)
        linarith
      have hpart1 : P * (|lam| * (1 + Np ^ 2)) ≤ KL * (1 + Np ^ 2) := by
        have hPlam : P * |lam| ≤ KL := by
          have := mul_le_mul_of_nonneg_left hlam hP0.le
          rwa [mul_div_cancel₀ _ hP0.ne'] at this
        have hmul := mul_le_mul_of_nonneg_right hPlam (by positivity : (0 : ℝ) ≤ 1 + Np ^ 2)
        linarith
      have hpart2 : P * (Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) ≤
          1 + Np ^ 2 := by
        have h1ν : 1 + ν⁻¹ ≤ 3 := by linarith
        have h3 : P * (Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) ≤
            3 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) := by
          have hpos : 0 ≤ Cq * P ^ 4 * exp (-(Mc * log P)) * (1 + Np ^ 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_right h1ν hpos
          have heq1 : P * (Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) =
              (1 + ν⁻¹) * (Cq * P ^ 4 * exp (-(Mc * log P)) * (1 + Np ^ 2)) := by ring
          have heq2 : 3 * (Cq * P ^ 4 * exp (-(Mc * log P)) * (1 + Np ^ 2)) =
              3 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) := by ring
          linarith
        have h4 : 3 * Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) ≤ 1 := by
          have hpos : 0 ≤ Cq * (1 + Np ^ 2) * P ^ 4 * exp (-(Mc * log P)) := by positivity
          linarith
        have hNp2 : (0 : ℝ) ≤ Np ^ 2 := sq_nonneg Np
        linarith
      have hsum : P * (|lam| * (1 + Np ^ 2) +
          Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) ≤
          (KL + 1) * (1 + Np ^ 2) := by
        have hring : P * (|lam| * (1 + Np ^ 2) +
            Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) =
            P * (|lam| * (1 + Np ^ 2)) +
            P * (Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) := by ring
        linarith
      calc 2 * (|lam| * (1 + Np ^ 2) +
            Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / gw a 1
          ≤ 240 * P * (|lam| * (1 + Np ^ 2) +
              Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) := hdiv
        _ = 240 * (P * (|lam| * (1 + Np ^ 2) +
              Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2))) := by ring
        _ ≤ 240 * ((KL + 1) * (1 + Np ^ 2)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = 240 * (KL + 1) * (1 + Np ^ 2) := by ring
    have h3 : 6 * ν * P * (A_sg / P) ≤ 6 * A_sg := by
      have e : 6 * ν * P * (A_sg / P) = 6 * ν * A_sg := by field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_right H.hν2.le (by positivity : (0 : ℝ) ≤ 6 * A_sg)
      linarith
    linarith
  have hlen : xp - xc ≤ 1 := by
    have e : xp - xc = 2 * (Mc * log P) / P := by unfold xp xc stripX; field_simp; ring
    rw [e, div_le_one hP0]
    linarith [H.hcut]
  have hv_strip : ∀ ξ ∈ Icc xc xp, |v ξ| ≤ Nstrip := by
    intro ξ hξ
    set Msl := 240 * (KL + 1) * (1 + Np ^ 2) + 6 * A_sg with hMsl
    have hMsl0 : 0 ≤ Msl := by positivity
    have hmv := abs_sub_le_of_abs_deriv_le (f := v) (f' := v')
      (g := fun t => Msl * t) (g' := fun _ => Msl) hξ.1
      (fun t ht => R.dv t (lt_of_lt_of_le hxc_pos ht.1))
      (fun t _ => by simpa using (hasDerivAt_id t).const_mul Msl)
      (fun t ht => hslope_strip t ⟨ht.1, ht.2.trans hξ.2⟩)
    have hdiff : |v ξ - v xc| ≤ Msl := by
      have e : Msl * ξ - Msl * xc = Msl * (ξ - xc) := by ring
      rw [e] at hmv
      have hle : ξ - xc ≤ 1 := by linarith [hξ.2]
      exact hmv.trans (mul_le_of_le_one_right hMsl0 hle)
    have htr : |v ξ| ≤ |v xc| + |v ξ - v xc| := by
      have := abs_add_le (v xc) (v ξ - v xc)
      rwa [add_sub_cancel] at this
    have hN : Bc + Msl = Nstrip := by simp only [Nstrip, Msl, A_sg]; ring
    linarith
  have hNstrip0 : 0 ≤ Nstrip := by positivity
  have hu_strip : ∀ ξ ∈ Icc xc xp, |u ξ| ≤ 2 * Nstrip + A_sg := by
    intro ξ hξ
    have h1 := hSgb_x ξ hξ
    have h2 : A_sg / P ≤ A_sg := div_le_self hAsg0 hP1
    have h3 : |u ξ| ≤ |-u ξ + ν⁻¹ * v ξ| + ν⁻¹ * |v ξ| := by
      have htr := abs_sub (ν⁻¹ * v ξ) (-u ξ + ν⁻¹ * v ξ)
      have e : ν⁻¹ * v ξ - (-u ξ + ν⁻¹ * v ξ) = u ξ := by ring
      rw [e, abs_mul, abs_of_pos (by linarith : 0 < ν⁻¹)] at htr
      linarith
    have h4 := hv_strip ξ hξ
    nlinarith [abs_nonneg (v ξ)]
  -- 3. Self-improvement of `S := svSup v xc` using `actual_hot_packageM`
  obtain ⟨C_lin, hC_lin⟩ := G.lin
  obtain ⟨hS0, hSv, hSmin⟩ := svSup_spec hxc0 fun x hx => (hC_lin x hx).2.1
  set S := svSup v xc with hS_def
  set Ap := |-u xp + ν⁻¹ * v xp| with hAp_def
  set Φ := (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
    (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) with hΦ_def
  have hSp : ∀ t ≥ xp, |v t| ≤ S * (1 + t) := fun t ht => hSv t (hxc_le_xp.trans ht)
  obtain ⟨hslopeH, -, hfuelH⟩ := actual_hot_packageM R H G hS0 hSp hAp_def hΦ_def hlama hμ1
    hcond hcond2 hcond3 hcond4 hfsmall
  have hAp_le : Ap ≤ A_sg / P := hSgb_x xp ⟨hxc_le_xp, le_rfl⟩
  have hAp_le' : Ap ≤ A_sg := hAp_le.trans (div_le_self hAsg0 hP1)
  have hAp0 : 0 ≤ Ap := abs_nonneg _
  -- Bound the hot slope `Lsl = 3|lam|S/a + Φ ≤ A_sg + (1/2) S`
  have hrho : 575 * ν * P * exp (-((Mc * log P - 20) / 50)) ≤ 1150 / P := by
    have h1 := hot_rho_le_two_div_P hMc hP1
    have hν1' : ν ≤ 1 := H.hν2.le
    have hnn : 0 ≤ P * exp (-((Mc * log P - 20) / 50)) := by positivity
    calc 575 * ν * P * exp (-((Mc * log P - 20) / 50))
        = 575 * ν * (P * exp (-((Mc * log P - 20) / 50))) := by ring
      _ ≤ 575 * 1 * (P * exp (-((Mc * log P - 20) / 50))) := by gcongr
      _ ≤ 575 * 1 * (2 / P) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1150 / P := by ring
  have htau : exp (-(P / 50)) / (2 * a) ≤ 100 / P := by
    have h1 : exp (-(P / 50)) ≤ 50 / P := by
      have h2 := Real.add_one_le_exp (P / 50)
      rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) hP0]
      have h3 : P ≤ 50 * (P / 50 + 1) := by ring_nf; linarith
      have h4 : 50 * (P / 50 + 1) ≤ 50 * exp (P / 50) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith only [h3, h4]
    have h2 : exp (-(P / 50)) / (2 * a) ≤ exp (-(P / 50)) :=
      div_le_self (exp_pos _).le (by linarith only [ha1])
    have h3 : 50 / P ≤ 100 / P := div_le_div_of_nonneg_right (by norm_num) hP0.le
    exact (h2.trans h1).trans h3
  have hslope_hot_bd : 3 * |lam| * S / a + Φ ≤ A_sg + S / 2 := by
    have h1 : 3 * |lam| * S / a ≤ 3 * KL / P * S := by
      calc 3 * |lam| * S / a ≤ 3 * (KL / P) * S / 1 :=
            div_le_div₀ (by positivity) (by gcongr) one_pos ha1
        _ = 3 * KL / P * S := by ring
    have h2 : (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) ≤
        (Ap + 36 * S) * (1150 / P) := by
      have h18 : 18 * ν⁻¹ * S ≤ 36 * S := by
        have : 18 * ν⁻¹ ≤ 36 := by linarith only [hL2]
        exact mul_le_mul_of_nonneg_right this hS0
      exact mul_le_mul (by linarith only [h18]) hrho (by positivity) (by positivity)
    have h3 : (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) ≤ (Ap + 12 * S) * (100 / P) := by
      have h6 : 6 * ν⁻¹ * S ≤ 12 * S := by
        have : 6 * ν⁻¹ ≤ 12 := by linarith only [hL2]
        exact mul_le_mul_of_nonneg_right this hS0
      rw [mul_div_assoc]
      exact mul_le_mul (by linarith only [h6]) htau (by positivity) (by positivity)
    have hcoef_Ap : (1150 / P + 100 / P) * Ap ≤ A_sg := by
      have h1250 : 1150 / P + 100 / P ≤ 1 := by
        rw [← add_div, div_le_one hP0]; linarith only [hPl]
      calc (1150 / P + 100 / P) * Ap ≤ 1 * A_sg := mul_le_mul h1250 hAp_le' hAp0 zero_le_one
        _ = A_sg := one_mul _
    have hcoef_S : (3 * KL / P + 36 * (1150 / P) + 12 * (100 / P)) * S ≤ S / 2 := by
      have hc : 3 * KL / P + 36 * (1150 / P) + 12 * (100 / P) ≤ 1 / 2 := by
        have e : 3 * KL / P + 36 * (1150 / P) + 12 * (100 / P) = (3 * KL + 42600) / P := by ring
        rw [e, div_le_iff₀ hP0]; linarith only [hP_lam]
      have hm := mul_le_mul_of_nonneg_right hc hS0
      linarith only [hm]
    calc 3 * |lam| * S / a + Φ
        = 3 * |lam| * S / a +
            ((Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
              (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a)) := by rw [hΦ_def]
      _ ≤ 3 * KL / P * S + ((Ap + 36 * S) * (1150 / P) + (Ap + 12 * S) * (100 / P)) :=
            add_le_add h1 (add_le_add h2 h3)
      _ = (1150 / P + 100 / P) * Ap + (3 * KL / P + 36 * (1150 / P) + 12 * (100 / P)) * S := by ring
      _ ≤ A_sg + S / 2 := add_le_add hcoef_Ap hcoef_S
  -- Absorb `S` to get `S ≤ 2 (Nstrip + A_sg)`
  have hS_le : S ≤ 2 * (Nstrip + A_sg) := by
    have hbound : ∀ ξ ≥ xc, |v ξ| / (1 + ξ) ≤ Nstrip + A_sg + S / 2 := by
      intro ξ hξ
      have h1ξ : 0 < 1 + ξ := by linarith only [hξ, hxc0]
      rw [div_le_iff₀ h1ξ]
      rcases le_or_gt ξ xp with hle | hgt
      · have hv1 := hv_strip ξ ⟨hξ, hle⟩
        have h1 : 1 ≤ 1 + ξ := by linarith only [hξ, hxc0]
        have h2 : Nstrip ≤ Nstrip * (1 + ξ) := le_mul_of_one_le_right hNstrip0 h1
        have h3 : 0 ≤ (A_sg + S / 2) * (1 + ξ) := by positivity
        have hring : (Nstrip + A_sg + S / 2) * (1 + ξ) = Nstrip * (1 + ξ) + (A_sg + S / 2) * (1 + ξ) := by
          ring
        linarith only [hv1, h2, h3, hring]
      · set Lsl := 3 * |lam| * S / a + Φ with hLsl
        have hLsl0 : 0 ≤ Lsl := by
          have : 0 ≤ Φ := by rw [hΦ_def]; positivity
          positivity
        have hmv := abs_sub_le_of_abs_deriv_le (f := v) (f' := v')
          (g := fun t => Lsl * t) (g' := fun _ => Lsl) hgt.le
          (fun t ht => R.dv t (lt_of_lt_of_le (by linarith only [hxp1]) ht.1))
          (fun t _ => by simpa using (hasDerivAt_id t).const_mul Lsl)
          (fun t ht => hslopeH t ht.1)
        have hdiff : |v ξ - v xp| ≤ Lsl * (ξ - xp) := by
          have e : Lsl * ξ - Lsl * xp = Lsl * (ξ - xp) := by ring
          rwa [e] at hmv
        have htr : |v ξ| ≤ |v xp| + |v ξ - v xp| := by
          have := abs_add_le (v xp) (v ξ - v xp)
          rwa [add_sub_cancel] at this
        have hvxp : |v xp| ≤ Nstrip := hv_strip xp ⟨hxc_le_xp, le_rfl⟩
        have h1 : 1 ≤ 1 + ξ := by linarith only [hξ, hxc0]
        have h2 : ξ - xp ≤ 1 + ξ := by linarith only [hxp1]
        have h3 : Lsl * (ξ - xp) ≤ (A_sg + S / 2) * (1 + ξ) :=
          mul_le_mul hslope_hot_bd h2 (by linarith only [hgt]) (by positivity)
        have h4 : Nstrip ≤ Nstrip * (1 + ξ) := le_mul_of_one_le_right hNstrip0 h1
        have hring : (Nstrip + A_sg + S / 2) * (1 + ξ) = Nstrip * (1 + ξ) + (A_sg + S / 2) * (1 + ξ) := by
          ring
        linarith only [htr, hvxp, hdiff, h3, h4, hring]
    have hS1 := hSmin (Nstrip + A_sg + S / 2) hbound
    linarith only [hS1]
  -- 4. Combine strip `[xc, xp]` and hot half-line `[xp, ∞)`
  intro x hx
  have h1x : 1 ≤ 1 + x := by linarith only [hx, hxc0]
  rcases le_or_gt x xp with hle | hgt
  · have hu1 := hu_strip x ⟨hx, hle⟩
    have hv1 := hv_strip x ⟨hx, hle⟩
    have hsum : |u x| + |v x| ≤ 3 * Nstrip + A_sg := by linarith only [hu1, hv1]
    have hcoef : 3 * Nstrip + A_sg ≤ 12 * Nstrip + 11 * A_sg := by linarith only [hNstrip0, hAsg0]
    exact (hsum.trans hcoef).trans (le_mul_of_one_le_right (by positivity) h1x)
  · have hv1 : |v x| ≤ 2 * (Nstrip + A_sg) * (1 + x) :=
      (hSv x hx).trans (mul_le_mul_of_nonneg_right hS_le (by linarith only [h1x]))
    have huxp : |u xp| ≤ 2 * Nstrip + A_sg := hu_strip xp ⟨hxc_le_xp, le_rfl⟩
    have hu1 : |u x| ≤ (2 * Nstrip + A_sg) + 4 * (2 * (Nstrip + A_sg)) * (1 + x) := by
      have h1 := hfuelH x hgt.le
      have h2a : 2 * ν⁻¹ ≤ 4 := by linarith only [hL2]
      have h2 : 2 * ν⁻¹ * S ≤ 4 * (2 * (Nstrip + A_sg)) :=
        mul_le_mul h2a hS_le hS0 (by norm_num)
      have h3 : 2 * ν⁻¹ * S * (1 + x) ≤ 4 * (2 * (Nstrip + A_sg)) * (1 + x) :=
        mul_le_mul_of_nonneg_right h2 (by linarith only [h1x])
      linarith only [h1, huxp, h3]
    have h4 : 2 * Nstrip + A_sg ≤ (2 * Nstrip + A_sg) * (1 + x) :=
      le_mul_of_one_le_right (by positivity) h1x
    have hring : (2 * Nstrip + A_sg) * (1 + x) + 4 * (2 * (Nstrip + A_sg)) * (1 + x) +
        2 * (Nstrip + A_sg) * (1 + x) = (12 * Nstrip + 11 * A_sg) * (1 + x) := by ring
    linarith only [hv1, hu1, h4, hring]

end DensityCore

/-! ### Section 4: Lemma `weakdriftv4:density` for the constructed family -/

section DensityFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- Helper for `density_poly_collapse` with opaque variables (no nested `let`s). -/
private lemma density_poly_collapse_aux {Yc Kw KS a Np KL Y Bc Nstrip A_sg C : ℝ}
    (hYc1 : 1 ≤ Yc) (hKw : 0 ≤ Kw) (hKS : 0 ≤ KS) (ha : 1 ≤ a)
    (hNp : Np = Kw * (a + 1) ^ 18 + 1)
    (hKL : KL = KS * (a + 1) ^ 6)
    (hY : Y = Yc * (a + 1))
    (hBc : Bc = (6 * Np * a + 5) * (1 + 360 * a ^ 2 * (KL + 10 ^ 5 * a ^ 6)))
    (hNstrip : Nstrip = Bc + 240 * (KL + 1) * (1 + Np ^ 2) +
      42 * 10 ^ 12 * Y ^ 8 * (KL + 6 * 10 ^ 7 * Y ^ 8 + 1) * Np)
    (hAsg : A_sg = 7 * 10 ^ 12 * Y ^ 8 * (KL + 6 * 10 ^ 7 * Y ^ 8 + 1) * Np)
    (hC : C = 10 ^ 25 * (1 + Kw) ^ 2 * (1 + KS) * Yc ^ 16) :
    6 * Np * a + 5 ≤ C * (a + 1) ^ 42 ∧
    3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) ≤ C * (a + 1) ^ 42 ∧
    Bc ≤ C * (a + 1) ^ 42 ∧
    (6 * Np * a + 5) * (1 + 360 * KL / a) ≤ C * (a + 1) ^ 42 ∧
    Bc + (6 * Np * a + 5) * (1 + 360 * KL / a) ≤ C * (a + 1) ^ 42 ∧
    12 * Nstrip + 11 * A_sg ≤ C * (a + 1) ^ 42 := by
  have hA1 : 1 ≤ a + 1 := by linarith only [ha]
  have hA0 : 0 ≤ a + 1 := by linarith only [ha]
  have hpow : ∀ m n : ℕ, m ≤ n → (a + 1) ^ m ≤ (a + 1) ^ n := fun _ _ h =>
    pow_le_pow_right₀ hA1 h
  have hNp0 : 0 ≤ Np := by rw [hNp]; positivity
  have hKL0 : 0 ≤ KL := by rw [hKL]; positivity
  have hNp_le : Np ≤ (1 + Kw) * (a + 1) ^ 18 := by
    have h1 := one_le_pow₀ hA1 (n := 18)
    rw [hNp]; nlinarith only [h1, hKw]
  have hKL1 : KL + 1 ≤ (1 + KS) * (a + 1) ^ 6 := by
    have h1 := one_le_pow₀ hA1 (n := 6)
    rw [hKL]; nlinarith only [h1, hKS]
  have hBase_le : 6 * Np * a + 5 ≤ 11 * (1 + Kw) * (a + 1) ^ 19 := by
    have h1 : Np * a ≤ (1 + Kw) * (a + 1) ^ 18 * (a + 1) :=
      mul_le_mul hNp_le (by linarith only) (by linarith only [ha]) (by positivity)
    have h2 : (a + 1) ^ 18 * (a + 1) = (a + 1) ^ 19 := by ring
    have h3 : 1 ≤ (1 + Kw) * (a + 1) ^ 19 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hKw]) (one_le_pow₀ hA1)
    rw [mul_assoc, h2] at h1
    linarith only [h1, h3]
  have hKL105 : KL + 10 ^ 5 * a ^ 6 ≤ 10 ^ 5 * (1 + KS) * (a + 1) ^ 6 := by
    have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith only [ha]) (by linarith only) 6
    have hp6 : 0 ≤ (a + 1) ^ 6 := pow_nonneg hA0 6
    rw [hKL]; nlinarith only [ha6, hKS, hp6]
  have hBc_le : Bc ≤ 4 * 10 ^ 8 * (1 + Kw) * (1 + KS) * (a + 1) ^ 27 := by
    have h1 : 1 + 360 * a ^ 2 * (KL + 10 ^ 5 * a ^ 6) ≤
        361 * 10 ^ 5 * (1 + KS) * (a + 1) ^ 8 := by
      have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ (by linarith only [ha]) (by linarith only) 2
      have h2 : a ^ 2 * (KL + 10 ^ 5 * a ^ 6) ≤ (a + 1) ^ 2 * (10 ^ 5 * (1 + KS) * (a + 1) ^ 6) :=
        mul_le_mul ha2 hKL105 (by positivity) (by positivity)
      have h3 : 1 ≤ 10 ^ 5 * (1 + KS) * (a + 1) ^ 8 :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hKS]) (one_le_pow₀ hA1)
      have e : (a + 1) ^ 2 * (10 ^ 5 * (1 + KS) * (a + 1) ^ 6) = 10 ^ 5 * (1 + KS) * (a + 1) ^ 8 := by
        ring
      rw [e] at h2
      have h4 : 360 * (a ^ 2 * (KL + 10 ^ 5 * a ^ 6)) ≤ 360 * (10 ^ 5 * (1 + KS) * (a + 1) ^ 8) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith only [h3, h4, show 360 * a ^ 2 * (KL + 10 ^ 5 * a ^ 6) = 360 * (a ^ 2 * (KL + 10 ^ 5 * a ^ 6)) by ring]
    have h2 := mul_le_mul hBase_le h1 (by positivity) (by positivity)
    have e : 11 * (1 + Kw) * (a + 1) ^ 19 * (361 * 10 ^ 5 * (1 + KS) * (a + 1) ^ 8) =
        3971 * 10 ^ 5 * ((1 + Kw) * (1 + KS) * (a + 1) ^ 27) := by ring
    have hpos : 0 ≤ (1 + Kw) * (1 + KS) * (a + 1) ^ 27 := by positivity
    rw [hBc]
    refine h2.trans ?_
    rw [e]
    have hle : (3971 * 10 ^ 5 : ℝ) * ((1 + Kw) * (1 + KS) * (a + 1) ^ 27) ≤
        (4 * 10 ^ 8 : ℝ) * ((1 + Kw) * (1 + KS) * (a + 1) ^ 27) :=
      mul_le_mul_of_nonneg_right (by norm_num) hpos
    linarith only [hle]
  have hv_le : (6 * Np * a + 5) * (1 + 360 * KL / a) ≤ Bc := by
    rw [hBc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : KL / a ≤ a ^ 2 * KL := by
      rw [div_le_iff₀ (by linarith only [ha])]
      have h2 : 1 ≤ a ^ 3 := one_le_pow₀ ha
      have h3 : KL * 1 ≤ KL * a ^ 3 := mul_le_mul_of_nonneg_left h2 hKL0
      linarith only [h3, show a ^ 2 * KL * a = KL * a ^ 3 by ring]
    have h2 : a ^ 2 * KL ≤ a ^ 2 * (KL + 10 ^ 5 * a ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith only [pow_nonneg (by linarith only [ha] : 0 ≤ a) 6]) (sq_nonneg a)
    have h3 : 360 * (KL / a) ≤ 360 * (a ^ 2 * (KL + 10 ^ 5 * a ^ 6)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
    linarith only [h3, show 360 * KL / a = 360 * (KL / a) by ring,
      show 360 * a ^ 2 * (KL + 10 ^ 5 * a ^ 6) = 360 * (a ^ 2 * (KL + 10 ^ 5 * a ^ 6)) by ring]
  have hAsg_le : A_sg ≤ 5 * 10 ^ 20 * (1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ 34 := by
    have hY8 : Y ^ 8 = Yc ^ 8 * (a + 1) ^ 8 := by rw [hY, mul_pow]
    have hpar : KL + 6 * 10 ^ 7 * Y ^ 8 + 1 ≤
        (6 * 10 ^ 7 + 1) * (1 + KS) * Yc ^ 8 * (a + 1) ^ 8 := by
      have h1 : KL + 1 ≤ (1 + KS) * Yc ^ 8 * (a + 1) ^ 8 := by
        have h68 := hpow 6 8 (by norm_num)
        have hYc8 : 1 ≤ Yc ^ 8 := one_le_pow₀ hYc1
        have h1' : (1 + KS) * (a + 1) ^ 6 ≤ (1 + KS) * (a + 1) ^ 8 :=
          mul_le_mul_of_nonneg_left h68 (by positivity)
        have h2' : (1 + KS) * (a + 1) ^ 8 ≤ (1 + KS) * (a + 1) ^ 8 * Yc ^ 8 :=
          le_mul_of_one_le_right (by positivity) hYc8
        linarith only [hKL1, h1', h2', show (1 + KS) * (a + 1) ^ 8 * Yc ^ 8 = (1 + KS) * Yc ^ 8 * (a + 1) ^ 8 by ring]
      have h2 : 6 * 10 ^ 7 * Y ^ 8 ≤ 6 * 10 ^ 7 * (1 + KS) * Yc ^ 8 * (a + 1) ^ 8 := by
        rw [hY8]
        have h2a : Yc ^ 8 * (a + 1) ^ 8 ≤ (1 + KS) * (Yc ^ 8 * (a + 1) ^ 8) :=
          le_mul_of_one_le_left (by positivity) (by linarith only [hKS])
        have h2b := mul_le_mul_of_nonneg_left h2a (by norm_num : (0 : ℝ) ≤ 6 * 10 ^ 7)
        linarith only [h2b]
      linarith only [h1, h2]
    have h1 : 7 * 10 ^ 12 * Y ^ 8 * (KL + 6 * 10 ^ 7 * Y ^ 8 + 1) * Np ≤
        7 * 10 ^ 12 * (Yc ^ 8 * (a + 1) ^ 8) *
          ((6 * 10 ^ 7 + 1) * (1 + KS) * Yc ^ 8 * (a + 1) ^ 8) * ((1 + Kw) * (a + 1) ^ 18) := by
      rw [hY8] at hpar ⊢; gcongr
    have e : 7 * 10 ^ 12 * (Yc ^ 8 * (a + 1) ^ 8) *
        ((6 * 10 ^ 7 + 1) * (1 + KS) * Yc ^ 8 * (a + 1) ^ 8) * ((1 + Kw) * (a + 1) ^ 18) =
        7 * (6 * 10 ^ 7 + 1) * 10 ^ 12 * ((1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ 34) := by ring
    rw [e] at h1
    have hpos : 0 ≤ (1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ 34 := by positivity
    rw [hAsg]
    refine h1.trans ?_
    have hle : (7 * (6 * 10 ^ 7 + 1) * 10 ^ 12 : ℝ) * ((1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ 34) ≤
        (5 * 10 ^ 20 : ℝ) * ((1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ 34) :=
      mul_le_mul_of_nonneg_right (by norm_num) hpos
    linarith only [hle]
  have hmid_le : 240 * (KL + 1) * (1 + Np ^ 2) ≤ 480 * (1 + Kw) ^ 2 * (1 + KS) * (a + 1) ^ 42 := by
    have hNp2 : 1 + Np ^ 2 ≤ 2 * (1 + Kw) ^ 2 * (a + 1) ^ 36 := by
      have h1 : Np ^ 2 ≤ ((1 + Kw) * (a + 1) ^ 18) ^ 2 :=
        pow_le_pow_left₀ hNp0 hNp_le 2
      have e : ((1 + Kw) * (a + 1) ^ 18) ^ 2 = (1 + Kw) ^ 2 * (a + 1) ^ 36 := by ring
      rw [e] at h1
      have h2 : 1 ≤ (1 + Kw) ^ 2 * (a + 1) ^ 36 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hKw])) (one_le_pow₀ hA1)
      linarith only [h1, h2]
    have h3 : 240 * (KL + 1) * (1 + Np ^ 2) ≤
        240 * ((1 + KS) * (a + 1) ^ 6) * (2 * (1 + Kw) ^ 2 * (a + 1) ^ 36) := by gcongr
    linarith only [h3, show 240 * ((1 + KS) * (a + 1) ^ 6) * (2 * (1 + Kw) ^ 2 * (a + 1) ^ 36) =
      480 * (1 + Kw) ^ 2 * (1 + KS) * (a + 1) ^ 42 by ring]
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = (1 + Kw) ^ 2 * (1 + KS) * Yc ^ 16 * (a + 1) ^ 42 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM_def]; positivity
  have hCeq : C * (a + 1) ^ 42 = 10 ^ 25 * M := by rw [hC, hM_def]; ring
  have hKw1 : 1 ≤ 1 + Kw := by linarith only [hKw]
  have hKS1 : 1 ≤ 1 + KS := by linarith only [hKS]
  have hYc16 : 1 ≤ Yc ^ 16 := one_le_pow₀ hYc1
  have hlift : ∀ (k : ℕ), k ≤ 42 →
      (1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ k ≤ M := fun k hk => by
    have hsq : 1 + Kw ≤ (1 + Kw) ^ 2 := by nlinarith only [hKw1]
    have hpk := hpow k 42 hk
    rw [hM_def]; gcongr
  have hlift_noY : ∀ (k : ℕ), k ≤ 42 →
      (1 + Kw) * (1 + KS) * (a + 1) ^ k ≤ M := fun k hk => by
    have h1 : (1 + Kw) * (1 + KS) * (a + 1) ^ k ≤
        (1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ k := by
      have hpos : 0 ≤ (1 + Kw) * (1 + KS) * (a + 1) ^ k := by positivity
      calc (1 + Kw) * (1 + KS) * (a + 1) ^ k
          ≤ (1 + Kw) * (1 + KS) * (a + 1) ^ k * Yc ^ 16 := le_mul_of_one_le_right hpos hYc16
        _ = (1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ k := by ring
    exact h1.trans (hlift k hk)
  have hBase_M : 6 * Np * a + 5 ≤ 11 * M := by
    have h1 : (1 + Kw) * (a + 1) ^ 19 ≤ (1 + Kw) * (1 + KS) * (a + 1) ^ 19 := by
      have hpos : 0 ≤ (1 + Kw) * (a + 1) ^ 19 := by positivity
      calc (1 + Kw) * (a + 1) ^ 19
          ≤ (1 + Kw) * (a + 1) ^ 19 * (1 + KS) := le_mul_of_one_le_right hpos hKS1
        _ = (1 + Kw) * (1 + KS) * (a + 1) ^ 19 := by ring
    have h2 := h1.trans (hlift_noY 19 (by norm_num))
    linarith only [hBase_le, h2]
  have h3_M : 3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) ≤ 33 * 10 ^ 5 * M := by
    have h1 : 3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) ≤
        3 * (11 * (1 + Kw) * (a + 1) ^ 19) * (10 ^ 5 * (1 + KS) * (a + 1) ^ 6) := by gcongr
    have e : 3 * (11 * (1 + Kw) * (a + 1) ^ 19) * (10 ^ 5 * (1 + KS) * (a + 1) ^ 6) =
        33 * 10 ^ 5 * ((1 + Kw) * (1 + KS) * (a + 1) ^ 25) := by ring
    rw [e] at h1
    have h2 := hlift_noY 25 (by norm_num)
    linarith only [h1, h2]
  have hBc_M : Bc ≤ 4 * 10 ^ 8 * M := by
    have h1 := hlift_noY 27 (by norm_num)
    linarith only [hBc_le, h1, show 4 * 10 ^ 8 * (1 + Kw) * (1 + KS) * (a + 1) ^ 27 =
      4 * 10 ^ 8 * ((1 + Kw) * (1 + KS) * (a + 1) ^ 27) by ring]
  have hv_M : (6 * Np * a + 5) * (1 + 360 * KL / a) ≤ 4 * 10 ^ 8 * M := hv_le.trans hBc_M
  have hAsg_M : A_sg ≤ 5 * 10 ^ 20 * M := by
    have h1 := hlift 34 (by norm_num)
    linarith only [hAsg_le, h1, show 5 * 10 ^ 20 * (1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ 34 =
      5 * 10 ^ 20 * ((1 + Kw) * (1 + KS) * Yc ^ 16 * (a + 1) ^ 34) by ring]
  have hmid_M : 240 * (KL + 1) * (1 + Np ^ 2) ≤ 480 * M := by
    have h1 : (1 + Kw) ^ 2 * (1 + KS) * (a + 1) ^ 42 ≤ M := by
      have hpos : 0 ≤ (1 + Kw) ^ 2 * (1 + KS) * (a + 1) ^ 42 := by positivity
      calc (1 + Kw) ^ 2 * (1 + KS) * (a + 1) ^ 42
          ≤ (1 + Kw) ^ 2 * (1 + KS) * (a + 1) ^ 42 * Yc ^ 16 := le_mul_of_one_le_right hpos hYc16
        _ = M := by rw [hM_def]; ring
    linarith only [hmid_le, h1, show 480 * (1 + Kw) ^ 2 * (1 + KS) * (a + 1) ^ 42 =
      480 * ((1 + Kw) ^ 2 * (1 + KS) * (a + 1) ^ 42) by ring]
  have hNstrip_eq : Nstrip = Bc + 240 * (KL + 1) * (1 + Np ^ 2) + 6 * A_sg := by
    rw [hNstrip, hAsg]; ring
  rw [hCeq]
  refine ⟨by linarith only [hBase_M, hM0], by linarith only [h3_M, hM0],
    by linarith only [hBc_M, hM0], by linarith only [hv_M, hM0],
    by linarith only [hBc_M, hv_M, hM0], ?_⟩
  rw [hNstrip_eq]
  linarith only [hBc_M, hmid_M, hAsg_M, hM0]

/-- Fixed-`β` core of `weakdriftv4_density_of_row` with atomic free parameter `a : ℝ` (so `whnf`
never unfolds `mZero` or compares `ouMeasure a` against `ouMeasure (mZero ...)`). -/
private lemma weakdriftv4_density_at {a P ν μ lamS Mc Kw KS Cq Ksv Yc C : ℝ}
    {E F f f' p dp v dv : ℝ → ℝ}
    (hMc : 100 ≤ Mc) (hKw : 0 ≤ Kw) (hKS : 0 ≤ KS)
    (hCq : 0 < Cq) (hKsv0 : 0 ≤ Ksv)
    (hKsv : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            Ksv * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            Ksv * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hYc_def : Yc = (1 + clM10) * (1 + clM4) * Mc * (1 + Ksv) * (1 + Cq))
    (hC_def : C = 10 ^ 25 * (1 + Kw) ^ 2 * (1 + KS) * Yc ^ 16)
    (hYc1 : 1 ≤ Yc) (hC0 : 0 < C)
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f')
    (R : RowODE a ν lamS μ E F p dp v dv)
    (G : RowGrowth a ν p dp v dv)
    (hIu : IntegrableOn (fun x => gw a x * p x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * p x ^ 2 ≤ (Kw * (a + 1) ^ 18 + 1) ^ 2)
    (hIv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ (Kw * (a + 1) ^ 18 + 1) ^ 2)
    (hlamS : |lamS| ≤ KS * (a + 1) ^ 6 / P)
    (hlam_a : |lamS| ≤ a / 16)
    (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a)
    (e1 : thmBD Mc Ksv Cq * (a + 1) ^ 12 ≤ exp (a / 3))
    (e2 : 172800 * Cq * (1 + Kw) ^ 2 * (a + 1) ^ 36 ≤ exp (a / 3))
    (e3 : (6 * KS + 4 * 10 ^ 5) * (a + 1) ^ 6 ≤ exp (a / 3)) :
    (∀ x ∈ Icc 0 (stripX P (-(Mc * log P))),
      |gw a x * p x| ≤ C * (a + 1) ^ 42 * gw (a * ν⁻¹) x + C * (a + 1) ^ 42 / P ∧
      |p x| ≤ C * (a + 1) ^ 42 ∧ |v x| ≤ C * (a + 1) ^ 42) ∧
    (∀ x ≥ 0, |p x| + |v x| ≤ C * (a + 1) ^ 42 * (1 + x)) := by
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have ha1 : 1 ≤ a := by linarith only [H.ha]
  have hP1 : 1 ≤ P := by linarith only [P_large H.ha H.hPa.1]
  have hPbig : thmBD Mc Ksv Cq * (a + 1) ^ 12 ≤ P := e1.trans H.hPa.1
  obtain ⟨Np, hNp_def⟩ : ∃ Np : ℝ, Np = Kw * (a + 1) ^ 18 + 1 := ⟨_, rfl⟩
  obtain ⟨KL, hKL_def⟩ : ∃ KL : ℝ, KL = KS * (a + 1) ^ 6 := ⟨_, rfl⟩
  rw [← hNp_def] at hu2 hv2
  rw [← hKL_def] at hlamS
  have hNp1 : 1 ≤ Np := by
    rw [hNp_def]; linarith only [mul_nonneg hKw (pow_nonneg (by linarith only [ha1] : 0 ≤ a + 1) 18)]
  have hKL0 : 0 ≤ KL := by rw [hKL_def]; positivity
  have hP_forcing : 86400 * Cq * (1 + Np ^ 2) ≤ P ^ 96 := by
    have hNp_le : Np ≤ (1 + Kw) * (a + 1) ^ 18 := by
      have h1 := one_le_pow₀ (by linarith only [ha1] : (1 : ℝ) ≤ a + 1) (n := 18)
      rw [hNp_def]; nlinarith only [h1, hKw]
    have hNp2 : 1 + Np ^ 2 ≤ 2 * (1 + Kw) ^ 2 * (a + 1) ^ 36 := by
      have h1 : Np ^ 2 ≤ ((1 + Kw) * (a + 1) ^ 18) ^ 2 := pow_le_pow_left₀ (by linarith only [hNp1]) hNp_le 2
      have h2 : 1 ≤ (1 + Kw) ^ 2 * (a + 1) ^ 36 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hKw])) (one_le_pow₀ (by linarith only [ha1]))
      have e : ((1 + Kw) * (a + 1) ^ 18) ^ 2 = (1 + Kw) ^ 2 * (a + 1) ^ 36 := by ring
      rw [e] at h1
      linarith only [h1, h2]
    have h1 : 86400 * Cq * (1 + Np ^ 2) ≤ 172800 * Cq * (1 + Kw) ^ 2 * (a + 1) ^ 36 := by
      have h2 := mul_le_mul_of_nonneg_left hNp2 (by positivity : (0 : ℝ) ≤ 86400 * Cq)
      linarith only [h2]
    have hP96 : P ≤ P ^ 96 := le_self_pow₀ hP1 (by norm_num)
    exact h1.trans ((e2.trans H.hPa.1).trans hP96)
  have hP_lam_full : (6 * KS + 4 * 10 ^ 5) * (a + 1) ^ 6 ≤ P := e3.trans H.hPa.1
  have hA6 : 1 ≤ (a + 1) ^ 6 := one_le_pow₀ (by linarith only [ha1])
  have hP_lam : 6 * KL + 2 * 10 ^ 5 ≤ P := by
    rw [hKL_def]; nlinarith only [hP_lam_full, hA6, hKS]
  have hP_ell : 2 * (KL + 10 ^ 5 * a ^ 6) ≤ P := by
    have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith only [ha1]) (by linarith only) 6
    rw [hKL_def]; nlinarith only [hP_lam_full, ha6, hKS, hA6]
  obtain ⟨hcold_w, hcold_u, hcold_v⟩ :=
    weakdriftv4_cold_core R H hIu hu2 hIv hv2 hMc hCq.le hNp1 hKL0 hlamS hP_forcing hP_ell
  obtain ⟨Bc, hBc_def⟩ : ∃ Bc : ℝ, Bc = (6 * Np * a + 5) * (1 + 360 * a ^ 2 * (KL + 10 ^ 5 * a ^ 6)) :=
    ⟨_, rfl⟩
  rw [← hBc_def] at hcold_u
  have hBc0 : 0 ≤ Bc := by rw [hBc_def]; positivity
  obtain ⟨hxc0, _⟩ := xi_minus_factsM H
  have hvc_end : |v (stripX P (-(Mc * log P)))| ≤ Bc := by
    have hv1 := hcold_v (stripX P (-(Mc * log P))) ⟨hxc0, le_rfl⟩
    have hle : (6 * Np * a + 5) * (1 + 360 * KL / a) ≤ Bc := by
      rw [hBc_def]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : KL / a ≤ a ^ 2 * KL := by
        rw [div_le_iff₀ (by linarith only [ha1])]
        have h1a : KL * 1 ≤ KL * a ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ ha1) hKL0
        linarith only [h1a, show a ^ 2 * KL * a = KL * a ^ 3 by ring]
      have h2 : a ^ 2 * KL ≤ a ^ 2 * (KL + 10 ^ 5 * a ^ 6) :=
        mul_le_mul_of_nonneg_left (by linarith only [pow_nonneg (by linarith only [ha1] : 0 ≤ a) 6]) (sq_nonneg a)
      have h3 : 360 * (KL / a) ≤ 360 * (a ^ 2 * (KL + 10 ^ 5 * a ^ 6)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
      linarith only [h3, show 360 * KL / a = 360 * (KL / a) by ring,
        show 360 * a ^ 2 * (KL + 10 ^ 5 * a ^ 6) = 360 * (a ^ 2 * (KL + 10 ^ 5 * a ^ 6)) by ring]
    exact hv1.trans hle
  have hhot := weakdriftv4_hot_core R H G hIu hu2 hIv hv2 hMc hKsv0 hKsv hCq.le hNp1 hKL0
    hlamS hlam_a haν hPbig hP_forcing hP_lam hBc0 hvc_end
  have hY_eq : thmBY Mc Ksv Cq a = Yc * (a + 1) := by rw [hYc_def]; rfl
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6⟩ :=
    density_poly_collapse_aux (Np := Np) (KL := KL) (Y := thmBY Mc Ksv Cq a) (Bc := Bc)
      (Nstrip := Bc + 240 * (KL + 1) * (1 + Np ^ 2) +
        42 * 10 ^ 12 * thmBY Mc Ksv Cq a ^ 8 * (KL + 6 * 10 ^ 7 * thmBY Mc Ksv Cq a ^ 8 + 1) * Np)
      (A_sg := 7 * 10 ^ 12 * thmBY Mc Ksv Cq a ^ 8 *
        (KL + 6 * 10 ^ 7 * thmBY Mc Ksv Cq a ^ 8 + 1) * Np)
      (C := C) hYc1 hKw hKS ha1 hNp_def hKL_def hY_eq hBc_def rfl rfl hC_def
  refine ⟨?_, ?_⟩
  · intro x hx
    refine ⟨?_, (hcold_u x hx).trans hC3, (hcold_v x hx).trans hC4⟩
    have hw := hcold_w x hx
    have h1 : (6 * Np * a + 5) * gw (a * ν⁻¹) x ≤ C * (a + 1) ^ 42 * gw (a * ν⁻¹) x :=
      mul_le_mul_of_nonneg_right hC1 (gw_pos _ _).le
    have h2 : 3 * (6 * Np * a + 5) * (KL + 10 ^ 5 * a ^ 6) / P ≤ C * (a + 1) ^ 42 / P :=
      div_le_div_of_nonneg_right hC2 hP0.le
    linarith only [hw, h1, h2]
  · intro x hx
    rcases le_or_gt x (stripX P (-(Mc * log P))) with hle | hgt
    · have hu1 := hcold_u x ⟨hx, hle⟩
      have hv1 := hcold_v x ⟨hx, hle⟩
      have hsum : |p x| + |v x| ≤ C * (a + 1) ^ 42 := by
        linarith only [hu1, hv1, hC5]
      exact hsum.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hx]))
    · have hh := hhot x hgt.le
      exact hh.trans (mul_le_mul_of_nonneg_right hC6 (by linarith only [hx]))

/-- Universal version of Lemma `weakdriftv4:density` on the constructed family: for every fixed
`ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, cut `Mc ≥ 100`, and polynomial row-norm / eigenvalue constants
`Kw, KS ≥ 0`, every actual weak row (`WeakRowData`) at `β ≥ β₀` satisfying `‖ψ‖ ≤ Kw (a + 1)¹⁸`
and `|λ_s| ≤ KS (a + 1)⁶ / P` obeys the cold weighted density bound (`weakdriftv4:coldweight`),
the cold pointwise bound, and the polynomial global growth bound (`weakdriftv4:globalpoint`) at
the cut `x_c = stripX P (-(Mc * log P))` with an explicit polynomial constant `C * (a + 1) ^ 42`. -/
theorem weakdriftv4_density_of_row (hF : ColdFamily K K') {ν N₀ Mc Kw KS : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hMc : 100 ≤ Mc) (hKw : 0 ≤ Kw) (hKS : 0 ≤ KS) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ P : ℝ, 0 < P ∧
        DirectHypM Mc (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0
          (Classical.choose (directHypM_family hF (by linarith : (10 : ℝ) ≤ Mc)))
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧
        ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamS : ℝ)
          (φ : (ouDomain ha).prod (ouDomain ha))
          (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
          WeakRowData K K' ν N₀ β hν1 hν2 ha Pr lamS φ ψ wu wv →
          ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 →
          |lamS| ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / P →
          let a := (mZero K K' β ν).2.2.2.1
          let N := C * (a + 1) ^ 42
          let p := fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re
          let v := fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re
          (∀ x ≥ 0, (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).im = 0 ∧
            (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).im = 0) ∧
          (∀ x ∈ Icc 0 (stripX P (-(Mc * log P))),
            |gw a x * p x| ≤ N * gw (a * ν⁻¹) x + N / P ∧
            |p x| ≤ N ∧ |v x| ≤ N) ∧
          (∀ x ≥ 0, |p x| + |v x| ≤ N * (1 + x)) := by
  have hMc10 : (10 : ℝ) ≤ Mc := by linarith
  have hDH := Classical.choose_spec (directHypM_family hF hMc10)
  set Cq := Classical.choose (directHypM_family hF hMc10) with hCq_def
  obtain ⟨hCq, βH, hH⟩ := hDH
  obtain ⟨βG, hG⟩ := weakRowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨Yc, hYc_def⟩ : ∃ Yc : ℝ, Yc = (1 + clM10) * (1 + clM4) * Mc * (1 + Ksv) * (1 + Cq) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = 10 ^ 25 * (1 + Kw) ^ 2 * (1 + KS) * Yc ^ 16 := ⟨_, rfl⟩
  have h10 := clM10_nonneg
  have h4 := clM4_nonneg
  have hYc1 : 1 ≤ Yc := by
    rw [hYc_def]
    have p1 : 1 ≤ 1 + clM10 := by linarith only [h10]
    have p2 : 1 ≤ 1 + clM4 := by linarith only [h4]
    have p3 : 1 ≤ Mc := by linarith only [hMc]
    have p4 : 1 ≤ 1 + Ksv := by linarith only [hKsv0]
    have p5 : 1 ≤ 1 + Cq := by linarith only [hCq]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le p1 p2) p3) p4) p5
  have hC0 : 0 < C := by rw [hC_def]; positivity
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (((eventually_poly_le_exp (thmBD Mc Ksv Cq) (1 / 3) 12 (by norm_num)).and
      (eventually_poly_le_exp (172800 * Cq * (1 + Kw) ^ 2) (1 / 3) 36 (by norm_num))).and
      (eventually_poly_le_exp (6 * KS + 4 * 10 ^ 5) (1 / 3) 6 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨C, hC0, max (max βH βG) βA, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβH, hβG⟩, hβA⟩ := hβ
  obtain ⟨P, H, hξm, _⟩ := hH β hβH ν hν1 hν2
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, H, hξm, fun ha Pr lamS φ ψ wu wv D hψ hlamS => ?_⟩
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  obtain ⟨⟨e1, e2⟩, e3⟩ := ha₀ (mZero K K' β ν).2.2.2.1 (le_trans (le_max_left _ _) hAa)
  have h13 : 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 := by ring
  rw [h13] at e1 e2 e3
  have G := hG β hβG ha Pr lamS φ ψ wu wv D
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamS (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := weakRowODE_of_data D
    have hPF' : Pr.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0
    exact R0
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ D.hrep
  have hψ_le_Np : ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 + 1 := by linarith
  have hu2 : ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x *
      (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re ^ 2 ≤
      (Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 + 1) ^ 2 :=
    hu.trans (pow_le_pow_left₀ (norm_nonneg _) (hnu.trans hψ_le_Np) 2)
  have hv2 : ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x *
      (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re ^ 2 ≤
      (Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 + 1) ^ 2 :=
    hv.trans (pow_le_pow_left₀ (norm_nonneg _) (hnv.trans hψ_le_Np) 2)
  have hreal_rep : ∀ x ≥ 0,
      (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).im = 0 ∧
      (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).im = 0 := by
    intro x hx
    constructor
    · have h1 := ouRep_star ha (mem_formDomain_of_ouDomain ha wu) hx
      rw [D.hwu] at h1
      have h2 := congrArg Complex.im h1
      simp only [Complex.conj_im] at h2
      linarith
    · have h1 := ouRep_star ha (mem_formDomain_of_ouDomain ha wv) hx
      rw [D.hwv] at h1
      have h2 := congrArg Complex.im h1
      simp only [Complex.conj_im] at h2
      linarith
  obtain ⟨hcold, hglob⟩ := weakdriftv4_density_at hMc hKw hKS hCq hKsv0 hKsv
    hYc_def hC_def hYc1 hC0 H R G hIu hu2 hIv hv2 hlamS D.hlam (le_trans (le_max_right _ _) hAa)
    e1 e2 e3
  exact ⟨hreal_rep, hcold, hglob⟩

/-- **Lemma `weakdriftv4:density` (Full headline theorem for the constructed family)**:
for every fixed diffusivity `ν ∈ [1/2, 1)`, every `N₀ ≥ pocketN0`, and every fixed logarithmic
cold cut `Mc ≥ 100` (arbitrary sufficiently wide cut, showing constants remain polynomial when the
fixed analysis cut is enlarged), there exist `C > 0`, `Kw ≥ 0`, and `β₀` such that for all `β ≥ β₀`
the actual weak (stable) eigenrow `(p, v)` of the constructed family obeys:
1. `|m(x) p(x)| ≤ N(a) m_ν(x) + N(a) / P` for all `x ∈ [0, x_c]` (`weakdriftv4:coldweight`),
2. `|p(x)| ≤ N(a)` and `|v(x)| ≤ N(a)` for all `x ∈ [0, x_c]` (`weakdriftv4:coldpoint`),
3. `|p(x)| + |v(x)| ≤ N(a) (1 + x)` for all `x ≥ 0` (`weakdriftv4:globalpoint`),
with `N(a) = C (a + 1) ^ 42`, `x_c = stripX P (-(Mc * log P)) = 1 + (-(Mc * log P) - innerC0) / P`,
where `P` is the true amplitude scale satisfying `E(ξ_m) = ν P² / 2` and `DirectHypM Mc`.
Moreover the complex representatives `ouRep ha wu x` and `ouRep ha wv x` are purely real on `[0, ∞)`,
so `‖ouRep ha wu x‖ = |p(x)|` and `‖ouRep ha wv x‖ = |v(x)|`. -/
theorem weakdriftv4_density_family (hF : ColdFamily K K') {ν N₀ Mc : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hMc : 100 ≤ Mc) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (P : ℝ) (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        0 < P ∧
        DirectHypM Mc (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0
          (Classical.choose (directHypM_family hF (by linarith : (10 : ℝ) ≤ Mc)))
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧
        WeakRowData K K' ν N₀ β hν1 hν2 ha Pr lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧
        let a := (mZero K K' β ν).2.2.2.1
        let N := C * (a + 1) ^ 42
        let p := fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re
        let v := fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re
        (∀ x ≥ 0, (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).im = 0 ∧
          (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).im = 0) ∧
        (∀ x ∈ Icc 0 (stripX P (-(Mc * log P))),
          |gw a x * p x| ≤ N * gw (a * ν⁻¹) x + N / P ∧
          |p x| ≤ N ∧ |v x| ≤ N) ∧
        (∀ x ≥ 0, |p x| + |v x| ≤ N * (1 + x)) := by
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨Kw, hKw0, βW, hW⟩ := weakRowData_exists hF hν1 hν2 hN₀
  obtain ⟨βE, hβE⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  set KS : ℝ := 720 / (1 - ν) with hKS_def
  have hKS0 : 0 ≤ KS := by positivity
  obtain ⟨C, hC0, βD, hD⟩ :=
    weakdriftv4_density_of_row hF (N₀ := N₀) hν1 hν2 hMc hKw0 hKS0
  refine ⟨Kw, hKw0, C, hC0, max (max βW βE) βD, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβW, hβE'⟩, hβD⟩ := hβ
  obtain ⟨P, hP0, H, hξm, hrow⟩ := hD β hβD
  obtain ⟨ha, Pr, lamS, φ, ψ, wu, wv, Ps, D, hψ, hlamS0, hPs0, hratio, hlamS⟩ := hW β hβW
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith [H.ha]
  have hPst : exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 := (Pstar_bounds ha1).1
    have hsa : 1 ≤ √(mZero K K' β ν).2.2.2.1 := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
    have := mul_le_mul_of_nonneg_right hsa (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
    linarith
  have hlS : |lamS| ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / P :=
    weak_lam_bound ha1 hν2 hPs0 (hratio.trans (hβE β hβE')) hPst hP0 H.hm1.2 hlamS
  obtain ⟨hreal, hcold, hglob⟩ := hrow ha Pr lamS φ ψ wu wv D hψ hlS
  exact ⟨P, ha, Pr, lamS, φ, ψ, wu, wv, hP0, H, hξm, D, hψ, hlamS0, hreal, hcold, hglob⟩

end DensityFamily

end ThermoBlowup.Wave2
