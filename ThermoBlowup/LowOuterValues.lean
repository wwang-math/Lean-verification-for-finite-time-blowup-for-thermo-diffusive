/-
Copyright (c) 2026. All rights reserved.

# Lemma `lowv4:outer`: the values and inverses of the outer solutions

* `log_norm_growth`, `deriv_growth`: `|Re(G'/G) - β/t| ≤ C/t³` (resp. `|φ'| ≤ C/t³`) on
  `[X, ∞)` controls `log|G(y)| - log|G(X)| - β log(y/X)` (resp. `φ(y) - φ(X)`) by `C/(2X²)`.
* `lowv4_even_values`: for `b` in a compact set (`b ≠ 0`, `Re b > -1`) and `x ∈ [1/2, 2]`, the
  even solution `e^{-ax²/(2d)}M(b, 1/2, ax²/(2d))` has values and inverses `≤ Ca^D`
  (the scaled expansion integrated from a fixed point, and compactness at that point).
* `lowv4_thermal_values`: the recessive thermal solution `e^{-ax²/2}U(b, 1/2, ax²/2)` admits
  the normalization `|Y(ax²/2)^b| → 1`, and every such normalized recessive solution has
  `|log|Y(ax²/2)^b|| ≤ K/(2ax²)` on `x ≥ 1/2`.
-/
import ThermoBlowup.LowOuterCoefficient
import ThermoBlowup.RecessiveExpansion

open Real Set Filter Topology Metric
open scoped ComplexConjugate

namespace ThermoBlowup

section LogModulus

/-- `(log|G|)' = Re(G'/G)` where `G ≠ 0`. -/
lemma hasDerivAt_log_norm {G : ℝ → ℂ} {G1 : ℂ} {t : ℝ} (hG : HasDerivAt G G1 t) (h0 : G t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖G s‖) ((G1 / G t).re) t := by
  have h1 : HasDerivAt (fun s => ‖G s‖ ^ 2) (2 * inner ℝ (G t) G1) t := hG.norm_sq
  have hn : ‖G t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hpos : ‖G t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have h2 := (h1.log hpos).div_const 2
  have e : (fun s => Real.log ‖G s‖) = fun s => Real.log (‖G s‖ ^ 2) / 2 := by
    funext s; rw [Real.log_pow]; push_cast; ring
  rw [e]
  convert h2 using 1
  rw [Complex.inner, Complex.div_re, ← Complex.normSq_eq_norm_sq]
  have hq : Complex.normSq (G t) ≠ 0 := by rw [Complex.normSq_eq_norm_sq]; exact hpos
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- **Growth of the modulus from the logarithmic derivative**: if `|Re(G'/G) - β/t| ≤ C/t³`
on `[X, ∞)`, then `|log|G(y)| - log|G(X)| - β log(y/X)| ≤ C/(2X²)`. -/
lemma log_norm_growth {G G1 : ℝ → ℂ} {X β C : ℝ} (hX : 0 < X) (hC : 0 ≤ C)
    (hG : ∀ t, X ≤ t → HasDerivAt G (G1 t) t) (hG0 : ∀ t, X ≤ t → G t ≠ 0)
    (hb : ∀ t, X ≤ t → |(G1 t / G t).re - β / t| ≤ C / t ^ 3) :
    ∀ y, X ≤ y → |Real.log ‖G y‖ - Real.log ‖G X‖ - β * (Real.log y - Real.log X)| ≤
      C / (2 * X ^ 2) := by
  set φ : ℝ → ℝ := fun t => Real.log ‖G t‖ - β * Real.log t with hφ
  have hφd : ∀ t, X ≤ t → HasDerivAt φ ((G1 t / G t).re - β / t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hX ht
    have h1 := hasDerivAt_log_norm (hG t ht) (hG0 t ht)
    have h2 := (Real.hasDerivAt_log ht0.ne').const_mul β
    convert h1.sub h2 using 1
    field_simp
  have hpow : ∀ t, 0 < t → HasDerivAt (fun s : ℝ => C / (2 * s ^ 2)) (-(C / t ^ 3)) t := by
    intro t ht
    have h := ((hasDerivAt_pow 2 t).const_mul 2).inv (by positivity)
    have h' := h.const_mul C
    convert h' using 1
    · funext s; simp only [div_eq_mul_inv, Pi.inv_apply]
    · field_simp; ring
  -- `φ + C/(2t²)` is antitone and `φ - C/(2t²)` is monotone on `[X, ∞)`
  have hanti : AntitoneOn (fun t => φ t + C / (2 * t ^ 2)) (Ici X) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici X)
    · intro t ht
      exact ((hφd t ht).add (hpow t (lt_of_lt_of_le hX ht))).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hφd t ht.le).add (hpow t (lt_trans hX ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hD : HasDerivAt (fun t => φ t + C / (2 * t ^ 2))
          ((G1 t / G t).re - β / t + -(C / t ^ 3)) t :=
        (hφd t ht.le).add (hpow t (lt_trans hX ht))
      rw [hD.deriv]
      have := (abs_le.mp (hb t ht.le)).2
      linarith
  have hmono : MonotoneOn (fun t => φ t - C / (2 * t ^ 2)) (Ici X) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici X)
    · intro t ht
      exact ((hφd t ht).sub (hpow t (lt_of_lt_of_le hX ht))).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hφd t ht.le).sub (hpow t (lt_trans hX ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hD : HasDerivAt (fun t => φ t - C / (2 * t ^ 2))
          ((G1 t / G t).re - β / t - -(C / t ^ 3)) t :=
        (hφd t ht.le).sub (hpow t (lt_trans hX ht))
      rw [hD.deriv]
      have := (abs_le.mp (hb t ht.le)).1
      linarith
  intro y hy
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  have h2 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  simp only [hφ] at h1 h2
  have hy0 : 0 < y := lt_of_lt_of_le hX hy
  have e1 : 0 ≤ C / (2 * y ^ 2) := by positivity
  have e2 : C / (2 * y ^ 2) ≤ C / (2 * X ^ 2) := by
    apply div_le_div_of_nonneg_left hC (by positivity)
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

end LogModulus

section EvenValues

set_option maxHeartbeats 4000000 in
/-- **Lemma `lowv4:outer`, the values of the even solutions**: for `b` in a compact set with
`b ≠ 0`, `Re b > -1`, the even solution `g = e^{-ax²/(2d)}H_d` of `dg'' + axg' = (2ab - a)g`
(`H_d = M(b, 1/2, ax²/(2d))`) has, for `x ∈ [1/2, 2]` and `a ≥ A₀`, values and inverses at most
`Ca^D` (fixed polynomial factors after the Gaussian factor is removed). -/
theorem lowv4_even_values {d : ℝ} {Kb : Set ℂ} (hd : 0 < d) (hK : IsCompact Kb)
    (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ A₀ C D : ℝ, 0 < A₀ ∧ 0 < C ∧ 0 ≤ D ∧ ∀ a, A₀ ≤ a → ∀ b ∈ Kb, ∀ x ∈ Icc (1 / 2 : ℝ) 2,
      serSol d a 0 (2 * a * b - a) x ≠ 0 ∧
      ‖serSol d a 0 (2 * a * b - a) x‖ ≤ C * a ^ D ∧
      ‖serSol d a 0 (2 * a * b - a) x‖⁻¹ ≤ C * a ^ D := by
  set K := (fun b : ℂ => 2 * b - 1) '' Kb with hKdef
  have hKc : IsCompact K := hK.image (by fun_prop)
  have hK1 : ∀ β ∈ K, β ≠ -1 := by
    rintro β ⟨b, hb, rfl⟩ h
    apply hK0 b hb
    linear_combination h / 2
  have hK3 : ∀ β ∈ K, -3 < β.re := by
    rintro β ⟨b, hb, rfl⟩
    have := hKre b hb
    simp only [Complex.sub_re, Complex.mul_re, Complex.one_re]
    norm_num
    linarith
  obtain ⟨Y, C₀, hY, hYC⟩ := even_expansion_scaled hd hKc hK1 hK3
  obtain ⟨B₀, hB₀⟩ := hKc.exists_bound_of_continuousOn (f := fun β : ℂ => β) continuousOn_id
  set B := max B₀ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB : ∀ β ∈ K, ‖β‖ ≤ B := fun β hβ => (hB₀ β hβ).trans (le_max_left _ _)
  set Y' := max Y 1 with hY'def
  have hY'1 : 1 ≤ Y' := le_max_right _ _
  have hY'0 : 0 < Y' := by linarith
  have hYY' : Y ≤ Y' := le_max_left _ _
  set C₁ := d * B * (B + 1) + max C₀ 0 with hC₁def
  have hC₁0 : 0 ≤ C₁ := by
    have := le_max_right C₀ 0
    have : 0 ≤ d * B * (B + 1) := by positivity
    linarith
  -- the logarithmic derivative on `[Y', ∞)`
  have hlogd : ∀ β ∈ K, ∀ t, Y' ≤ t →
      |(serSol1 d 1 0 β t / serSol d 1 0 β t).re - β.re / t| ≤ C₁ / t ^ 3 := by
    intro β hβ t ht
    have ht1 : 1 ≤ t := le_trans hY'1 ht
    have ht0 : 0 < t := by linarith
    obtain ⟨-, hexp⟩ := hYC β hβ t (le_trans hYY' ht)
    have h2 : ‖(d : ℂ) * β * (β - 1) / (t : ℂ) ^ 3‖ ≤ d * B * (B + 1) / t ^ 3 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      have hb1 : ‖β - 1‖ ≤ B + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hB β hβ])
      have hm : d * ‖β‖ * ‖β - 1‖ ≤ d * B * (B + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB β hβ) hd.le) hb1 (norm_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right hm (by positivity)
    have h3 : C₀ / t ^ 5 ≤ max C₀ 0 / t ^ 3 := by
      have ht5 : t ^ 3 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
      calc C₀ / t ^ 5 ≤ max C₀ 0 / t ^ 5 :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C₀ 0 / t ^ 3 := div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) ht5
    have h1 : ‖serSol1 d 1 0 β t / serSol d 1 0 β t - β / t‖ ≤ C₁ / t ^ 3 := by
      have e : serSol1 d 1 0 β t / serSol d 1 0 β t - β / t =
          (serSol1 d 1 0 β t / serSol d 1 0 β t - (β / t - d * β * (β - 1) / t ^ 3)) -
            d * β * (β - 1) / t ^ 3 := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      calc _ ≤ C₀ / t ^ 5 + d * B * (B + 1) / t ^ 3 := add_le_add hexp h2
        _ ≤ max C₀ 0 / t ^ 3 + d * B * (B + 1) / t ^ 3 := add_le_add h3 le_rfl
        _ = C₁ / t ^ 3 := by rw [hC₁def]; ring
    have e2 : (serSol1 d 1 0 β t / serSol d 1 0 β t).re - β.re / t =
        (serSol1 d 1 0 β t / serSol d 1 0 β t - β / t).re := by
      rw [Complex.sub_re, Complex.div_ofReal_re]
    rw [e2]
    exact (Complex.abs_re_le_norm _).trans h1
  -- the compactness bounds at `Y'`
  have hcont : ContinuousOn (fun β : ℂ => ‖serSol d 1 0 β Y'‖) K :=
    ((serSol_differentiable hd 1 (by norm_num : (0 : ℕ) ≤ 1) Y').continuous.norm).continuousOn
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ β ∈ K, m ≤ ‖serSol d 1 0 β Y'‖ := by
    by_cases hKe : K.Nonempty
    · obtain ⟨β₀, hβ₀, hmin⟩ := hKc.exists_isMinOn hKe hcont
      exact ⟨‖serSol d 1 0 β₀ Y'‖, norm_pos_iff.mpr (hYC β₀ hβ₀ Y' hYY').1,
        fun β hβ => isMinOn_iff.mp hmin β hβ⟩
    · exact ⟨1, one_pos, fun β hβ => absurd ⟨β, hβ⟩ hKe⟩
  obtain ⟨m, hm0, hm⟩ := hm
  set E := C₁ / (2 * Y' ^ 2) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set Cc := (max M 1 + m⁻¹) * Real.exp E with hCcdef
  have hCc0 : 0 < Cc := by positivity
  refine ⟨max (4 * Y' ^ 2) 4, Cc, B, by positivity, hCc0, by linarith, ?_⟩
  intro a ha b hb x hx
  have ha4 : 4 ≤ a := le_trans (le_max_right _ _) ha
  have haY : 4 * Y' ^ 2 ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : 0 < a := by linarith
  set β := 2 * b - 1 with hβdef
  have hβK : β ∈ K := ⟨b, hb, rfl⟩
  have hβB := hB β hβK
  set s := Real.sqrt a with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr ha0
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha0.le
  have hs2Y : 2 * Y' ≤ s := by
    rw [hsdef, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Y')]
    apply Real.sqrt_le_sqrt
    nlinarith
  set y := s * x with hydef
  have hyY : Y' ≤ y := by nlinarith [hx.1]
  have hy0 : 0 < y := by linarith
  have hscale : serSol d a 0 (2 * a * b - a) x = serSol d 1 0 β y := by
    rw [show (2 * (a : ℂ) * b - a) = (a : ℂ) * β by rw [hβdef]; ring]
    exact serSol_scale d ha0.le β x
  rw [hscale]
  have hGy := (hYC β hβK y (le_trans hYY' hyY)).1
  have hGY := (hYC β hβK Y' hYY').1
  -- the growth from `Y'` to `y`
  have hgr := log_norm_growth (G := serSol d 1 0 β) (G1 := serSol1 d 1 0 β) hY'0 hC₁0
    (fun t _ => serSol_hasDerivAt hd 1 (by norm_num) β t)
    (fun t ht => (hYC β hβK t (le_trans hYY' ht)).1) (hlogd β hβK) y hyY
  -- the logarithmic window
  have hlogy : Real.log y ≤ Real.log a := by
    have hy2 : y ≤ 2 * s := by nlinarith [hx.2]
    have h1 : Real.log y ≤ Real.log (2 * s) := Real.log_le_log hy0 hy2
    have h2 : Real.log (2 * s) = Real.log 2 + Real.log a / 2 := by
      rw [Real.log_mul (by norm_num) hs0.ne', hsdef, Real.log_sqrt ha0.le]
    have h3 : 2 * Real.log 2 ≤ Real.log a := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact Real.log_le_log (by norm_num) (by norm_num; linarith)
    linarith
  have hlogY0 : 0 ≤ Real.log Y' := Real.log_nonneg hY'1
  have hlogyY : Real.log Y' ≤ Real.log y := Real.log_le_log hY'0 hyY
  have hreB : |β.re| ≤ B := (Complex.abs_re_le_norm β).trans hβB
  have hwin : |β.re * (Real.log y - Real.log Y')| ≤ B * Real.log a := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log y - Real.log Y')]
    have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
    exact mul_le_mul hreB (by linarith) (by linarith) (by linarith [abs_nonneg β.re])
  have hdev : |Real.log ‖serSol d 1 0 β y‖ - Real.log ‖serSol d 1 0 β Y'‖| ≤ E + B * Real.log a := by
    have := abs_sub_le (Real.log ‖serSol d 1 0 β y‖ - Real.log ‖serSol d 1 0 β Y'‖)
      (β.re * (Real.log y - Real.log Y')) 0
    simp only [sub_zero] at this
    have e : Real.log ‖serSol d 1 0 β y‖ - Real.log ‖serSol d 1 0 β Y'‖ -
        β.re * (Real.log y - Real.log Y') = Real.log ‖serSol d 1 0 β y‖ -
          Real.log ‖serSol d 1 0 β Y'‖ - β.re * (Real.log y - Real.log Y') := rfl
    calc |Real.log ‖serSol d 1 0 β y‖ - Real.log ‖serSol d 1 0 β Y'‖|
        ≤ |Real.log ‖serSol d 1 0 β y‖ - Real.log ‖serSol d 1 0 β Y'‖ -
            β.re * (Real.log y - Real.log Y')| + |β.re * (Real.log y - Real.log Y')| := by
          have h := abs_add_le (Real.log ‖serSol d 1 0 β y‖ - Real.log ‖serSol d 1 0 β Y'‖ -
            β.re * (Real.log y - Real.log Y')) (β.re * (Real.log y - Real.log Y'))
          simp only [sub_add_cancel] at h
          exact h
      _ ≤ E + B * Real.log a := add_le_add hgr hwin
  have hn0 : 0 < ‖serSol d 1 0 β y‖ := norm_pos_iff.mpr hGy
  have hnY0 : 0 < ‖serSol d 1 0 β Y'‖ := norm_pos_iff.mpr hGY
  have hMY : ‖serSol d 1 0 β Y'‖ ≤ max M 1 := by
    have := hM β hβK
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hmY : m ≤ ‖serSol d 1 0 β Y'‖ := hm β hβK
  have hapow : Real.exp (B * Real.log a) = a ^ B := by
    rw [Real.rpow_def_of_pos ha0, mul_comm]
  refine ⟨hGy, ?_, ?_⟩
  · -- the value
    have h1 : Real.log ‖serSol d 1 0 β y‖ ≤ Real.log (max M 1) + (E + B * Real.log a) := by
      have := (abs_le.mp hdev).2
      have h2 : Real.log ‖serSol d 1 0 β Y'‖ ≤ Real.log (max M 1) := Real.log_le_log hnY0 hMY
      linarith
    calc ‖serSol d 1 0 β y‖ = Real.exp (Real.log ‖serSol d 1 0 β y‖) := (Real.exp_log hn0).symm
      _ ≤ Real.exp (Real.log (max M 1) + (E + B * Real.log a)) := Real.exp_le_exp.mpr h1
      _ = max M 1 * Real.exp E * a ^ B := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), hapow]; ring
      _ ≤ Cc * a ^ B := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hCcdef]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have : 0 ≤ m⁻¹ := (inv_pos.mpr hm0).le
          linarith
  · -- the inverse
    have h1 : -Real.log ‖serSol d 1 0 β y‖ ≤ -Real.log m + (E + B * Real.log a) := by
      have := (abs_le.mp hdev).1
      have h2 : Real.log m ≤ Real.log ‖serSol d 1 0 β Y'‖ := Real.log_le_log hm0 hmY
      linarith
    calc ‖serSol d 1 0 β y‖⁻¹ = Real.exp (-Real.log ‖serSol d 1 0 β y‖) := by
          rw [Real.exp_neg, Real.exp_log hn0]
      _ ≤ Real.exp (-Real.log m + (E + B * Real.log a)) := Real.exp_le_exp.mpr h1
      _ = m⁻¹ * Real.exp E * a ^ B := by
          rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hm0, hapow]; ring
      _ ≤ Cc * a ^ B := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hCcdef]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right _ _)
          linarith


set_option maxHeartbeats 4000000 in
/-- **The even solution is polynomially bounded on `[0, 2]`** (Lemma `lowv4:outer`, the values of
the denominators on the whole cold interval): for `b` in a compact set with `b ≠ 0`, `Re b > -1`
and any `d > 0`, `|e^{-ax²/(2d)}M(b, 1/2, ax²/(2d))| ≤ Ca^D` for `x ∈ [0, 2]` and large `a`
(the scaled series on `[0, Y']`, the scaled expansion beyond `Y'`). -/
theorem lowv4_even_bound {d : ℝ} {Kb : Set ℂ} (hd : 0 < d) (hK : IsCompact Kb)
    (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ A₀ C D : ℝ, 0 < A₀ ∧ 0 < C ∧ 0 ≤ D ∧ ∀ a, A₀ ≤ a → ∀ b ∈ Kb, ∀ x ∈ Icc (0 : ℝ) 2,
      ‖serSol d a 0 (2 * a * b - a) x‖ ≤ C * a ^ D := by
  set K := (fun b : ℂ => 2 * b - 1) '' Kb with hKdef
  have hKc : IsCompact K := hK.image (by fun_prop)
  have hK1 : ∀ β ∈ K, β ≠ -1 := by
    rintro β ⟨b, hb, rfl⟩ h
    apply hK0 b hb
    linear_combination h / 2
  have hK3 : ∀ β ∈ K, -3 < β.re := by
    rintro β ⟨b, hb, rfl⟩
    have := hKre b hb
    simp only [Complex.sub_re, Complex.mul_re, Complex.one_re]
    norm_num
    linarith
  obtain ⟨Y, C₀, hY, hYC⟩ := even_expansion_scaled hd hKc hK1 hK3
  obtain ⟨B₀, hB₀⟩ := hKc.exists_bound_of_continuousOn (f := fun β : ℂ => β) continuousOn_id
  set B := max B₀ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB : ∀ β ∈ K, ‖β‖ ≤ B := fun β hβ => (hB₀ β hβ).trans (le_max_left _ _)
  set Y' := max Y 1 with hY'def
  have hY'1 : 1 ≤ Y' := le_max_right _ _
  have hY'0 : 0 < Y' := by linarith
  have hYY' : Y ≤ Y' := le_max_left _ _
  set C₁ := d * B * (B + 1) + max C₀ 0 with hC₁def
  have hC₁0 : 0 ≤ C₁ := by
    have := le_max_right C₀ 0
    have : 0 ≤ d * B * (B + 1) := by positivity
    linarith
  -- the logarithmic derivative on `[Y', ∞)`
  have hlogd : ∀ β ∈ K, ∀ t, Y' ≤ t →
      |(serSol1 d 1 0 β t / serSol d 1 0 β t).re - β.re / t| ≤ C₁ / t ^ 3 := by
    intro β hβ t ht
    have ht1 : 1 ≤ t := le_trans hY'1 ht
    have ht0 : 0 < t := by linarith
    obtain ⟨-, hexp⟩ := hYC β hβ t (le_trans hYY' ht)
    have h2 : ‖(d : ℂ) * β * (β - 1) / (t : ℂ) ^ 3‖ ≤ d * B * (B + 1) / t ^ 3 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      have hb1 : ‖β - 1‖ ≤ B + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hB β hβ])
      have hm : d * ‖β‖ * ‖β - 1‖ ≤ d * B * (B + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB β hβ) hd.le) hb1 (norm_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right hm (by positivity)
    have h3 : C₀ / t ^ 5 ≤ max C₀ 0 / t ^ 3 := by
      have ht5 : t ^ 3 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
      calc C₀ / t ^ 5 ≤ max C₀ 0 / t ^ 5 :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C₀ 0 / t ^ 3 := div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) ht5
    have h1 : ‖serSol1 d 1 0 β t / serSol d 1 0 β t - β / t‖ ≤ C₁ / t ^ 3 := by
      have e : serSol1 d 1 0 β t / serSol d 1 0 β t - β / t =
          (serSol1 d 1 0 β t / serSol d 1 0 β t - (β / t - d * β * (β - 1) / t ^ 3)) -
            d * β * (β - 1) / t ^ 3 := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      calc _ ≤ C₀ / t ^ 5 + d * B * (B + 1) / t ^ 3 := add_le_add hexp h2
        _ ≤ max C₀ 0 / t ^ 3 + d * B * (B + 1) / t ^ 3 := add_le_add h3 le_rfl
        _ = C₁ / t ^ 3 := by rw [hC₁def]; ring
    have e2 : (serSol1 d 1 0 β t / serSol d 1 0 β t).re - β.re / t =
        (serSol1 d 1 0 β t / serSol d 1 0 β t - β / t).re := by
      rw [Complex.sub_re, Complex.div_ofReal_re]
    rw [e2]
    exact (Complex.abs_re_le_norm _).trans h1
  -- the compactness bounds at `Y'`
  have hcont : ContinuousOn (fun β : ℂ => ‖serSol d 1 0 β Y'‖) K :=
    ((serSol_differentiable hd 1 (by norm_num : (0 : ℕ) ≤ 1) Y').continuous.norm).continuousOn
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ β ∈ K, m ≤ ‖serSol d 1 0 β Y'‖ := by
    by_cases hKe : K.Nonempty
    · obtain ⟨β₀, hβ₀, hmin⟩ := hKc.exists_isMinOn hKe hcont
      exact ⟨‖serSol d 1 0 β₀ Y'‖, norm_pos_iff.mpr (hYC β₀ hβ₀ Y' hYY').1,
        fun β hβ => isMinOn_iff.mp hmin β hβ⟩
    · exact ⟨1, one_pos, fun β hβ => absurd ⟨β, hβ⟩ hKe⟩
  obtain ⟨m, hm0, hm⟩ := hm
  set E := C₁ / (2 * Y' ^ 2) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set Cc := (max M 1 + m⁻¹) * Real.exp E with hCcdef
  have hCc0 : 0 < Cc := by positivity
  -- the scaled series on `[0, Y']`
  set R₀ := Y' * Real.exp (9 * ((B + 1) / d) * Y' ^ 2) with hR₀def
  have hR₀ : 0 < R₀ := by positivity
  have hser : ∀ β ∈ K, ∀ y : ℝ, |y| ≤ Y' → ‖serSol d 1 0 β y‖ ≤ R₀ := by
    intro β hβ y hy
    have hβB := hB β hβ
    have hterm : ∀ n : ℕ, ‖serCoef d 1 0 β n * (y : ℂ) ^ (2 * n + 0)‖ ≤
        Y' * (9 * ((B + 1) / d) * Y' ^ 2) ^ n / (Nat.factorial n : ℝ) := by
      intro n
      have h := serTerm_bound hd 1 0 β (R := Y') (x := y) hY'1 hy n (2 * n) 1 (by omega)
        (by rw [norm_one]; exact one_le_pow₀ (by norm_num))
      rw [one_mul, abs_one] at h
      rw [add_zero]
      refine h.trans ?_
      have hb : 9 * ((‖β‖ + 1) / d) * Y' ^ 2 ≤ 9 * ((B + 1) / d) * Y' ^ 2 := by gcongr
      gcongr
    have hsum : Summable (fun n : ℕ => Y' * (9 * ((B + 1) / d) * Y' ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
      have := (Real.summable_pow_div_factorial (9 * ((B + 1) / d) * Y' ^ 2)).mul_left Y'
      refine this.congr fun n => ?_
      ring
    have htsum : ∑' n : ℕ, Y' * (9 * ((B + 1) / d) * Y' ^ 2) ^ n / (Nat.factorial n : ℝ) = R₀ := by
      have e : (fun n : ℕ => Y' * (9 * ((B + 1) / d) * Y' ^ 2) ^ n / (Nat.factorial n : ℝ)) =
          fun n : ℕ => Y' * ((9 * ((B + 1) / d) * Y' ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
        funext n; ring
      rw [e, tsum_mul_left, hR₀def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    unfold serSol
    calc ‖∑' n, serCoef d 1 0 β n * (y : ℂ) ^ (2 * n + 0)‖ ≤
        ∑' n : ℕ, Y' * (9 * ((B + 1) / d) * Y' ^ 2) ^ n / (Nat.factorial n : ℝ) :=
          tsum_of_norm_bounded hsum.hasSum hterm
      _ = R₀ := htsum
  set Cb := max R₀ (max M 1 * Real.exp E) with hCbdef
  have hCb0 : 0 < Cb := lt_of_lt_of_le hR₀ (le_max_left _ _)
  refine ⟨max (4 * Y' ^ 2) 4, Cb, B, by positivity, hCb0, by linarith, ?_⟩
  intro a ha b hb x hx
  have ha4 : 4 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  set β := 2 * b - 1 with hβdef
  have hβK : β ∈ K := ⟨b, hb, rfl⟩
  have hβB := hB β hβK
  set s := Real.sqrt a with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr ha0
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha0.le
  set y := s * x with hydef
  have hy0 : 0 ≤ y := mul_nonneg hs0.le hx.1
  have hscale : serSol d a 0 (2 * a * b - a) x = serSol d 1 0 β y := by
    rw [show (2 * (a : ℂ) * b - a) = (a : ℂ) * β by rw [hβdef]; ring]
    exact serSol_scale d ha0.le β x
  rw [hscale]
  have haB : 1 ≤ a ^ B := Real.one_le_rpow ha1 (by linarith)
  rcases le_total y Y' with hyY | hyY
  · -- the series region
    have h := hser β hβK y (by rw [abs_of_nonneg hy0]; exact hyY)
    calc ‖serSol d 1 0 β y‖ ≤ R₀ := h
      _ ≤ Cb := le_max_left _ _
      _ = Cb * 1 := (mul_one _).symm
      _ ≤ Cb * a ^ B := mul_le_mul_of_nonneg_left haB hCb0.le
  · -- the expansion region
    have hy0' : 0 < y := by linarith
    have hGy := (hYC β hβK y (le_trans hYY' hyY)).1
    have hGY := (hYC β hβK Y' hYY').1
    have hgr := log_norm_growth (G := serSol d 1 0 β) (G1 := serSol1 d 1 0 β) hY'0 hC₁0
      (fun t _ => serSol_hasDerivAt hd 1 (by norm_num) β t)
      (fun t ht => (hYC β hβK t (le_trans hYY' ht)).1) (hlogd β hβK) y hyY
    have hlogy : Real.log y ≤ Real.log a := by
      have hy2 : y ≤ 2 * s := by nlinarith [hx.2]
      have h1 : Real.log y ≤ Real.log (2 * s) := Real.log_le_log hy0' hy2
      have h2 : Real.log (2 * s) = Real.log 2 + Real.log a / 2 := by
        rw [Real.log_mul (by norm_num) hs0.ne', hsdef, Real.log_sqrt ha0.le]
      have h3 : 2 * Real.log 2 ≤ Real.log a := by
        rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        exact Real.log_le_log (by norm_num) (by norm_num; linarith)
      linarith
    have hlogY0 : 0 ≤ Real.log Y' := Real.log_nonneg hY'1
    have hlogyY : Real.log Y' ≤ Real.log y := Real.log_le_log hY'0 hyY
    have hreB : |β.re| ≤ B := (Complex.abs_re_le_norm β).trans hβB
    have hwin : |β.re * (Real.log y - Real.log Y')| ≤ B * Real.log a := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log y - Real.log Y')]
      have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
      exact mul_le_mul hreB (by linarith) (by linarith) (by linarith [abs_nonneg β.re])
    have hdev : Real.log ‖serSol d 1 0 β y‖ - Real.log ‖serSol d 1 0 β Y'‖ ≤
        E + B * Real.log a := by
      have h1 := (abs_le.mp hgr).2
      have h2 := (abs_le.mp hwin).2
      linarith
    have hn0 : 0 < ‖serSol d 1 0 β y‖ := norm_pos_iff.mpr hGy
    have hnY0 : 0 < ‖serSol d 1 0 β Y'‖ := norm_pos_iff.mpr hGY
    have hMY : ‖serSol d 1 0 β Y'‖ ≤ max M 1 := by
      have := hM β hβK
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    have hapow : Real.exp (B * Real.log a) = a ^ B := by
      rw [Real.rpow_def_of_pos ha0, mul_comm]
    have h1 : Real.log ‖serSol d 1 0 β y‖ ≤ Real.log (max M 1) + (E + B * Real.log a) := by
      have h2 : Real.log ‖serSol d 1 0 β Y'‖ ≤ Real.log (max M 1) := Real.log_le_log hnY0 hMY
      linarith
    calc ‖serSol d 1 0 β y‖ = Real.exp (Real.log ‖serSol d 1 0 β y‖) := (Real.exp_log hn0).symm
      _ ≤ Real.exp (Real.log (max M 1) + (E + B * Real.log a)) := Real.exp_le_exp.mpr h1
      _ = max M 1 * Real.exp E * a ^ B := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), hapow]; ring
      _ ≤ Cb * a ^ B := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end EvenValues

section ThermalValues

/-- **Growth from an integrable derivative**: `|φ'| ≤ C/t³` on `[X, ∞)` gives
`|φ(y) - φ(X)| ≤ C/(2X²)`. -/
lemma deriv_growth {φ φ' : ℝ → ℝ} {X C : ℝ} (hX : 0 < X) (hC : 0 ≤ C)
    (hφ : ∀ t, X ≤ t → HasDerivAt φ (φ' t) t) (hb : ∀ t, X ≤ t → |φ' t| ≤ C / t ^ 3) :
    ∀ y, X ≤ y → |φ y - φ X| ≤ C / (2 * X ^ 2) := by
  have hpow : ∀ t, 0 < t → HasDerivAt (fun s : ℝ => C / (2 * s ^ 2)) (-(C / t ^ 3)) t := by
    intro t ht
    have h := ((hasDerivAt_pow 2 t).const_mul 2).inv (by positivity)
    have h' := h.const_mul C
    convert h' using 1
    · funext s; simp only [div_eq_mul_inv, Pi.inv_apply]
    · field_simp; ring
  have hanti : AntitoneOn (fun t => φ t + C / (2 * t ^ 2)) (Ici X) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici X)
    · intro t ht
      exact ((hφ t ht).add (hpow t (lt_of_lt_of_le hX ht))).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hφ t ht.le).add (hpow t (lt_trans hX ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hD : HasDerivAt (fun t => φ t + C / (2 * t ^ 2)) (φ' t + -(C / t ^ 3)) t :=
        (hφ t ht.le).add (hpow t (lt_trans hX ht))
      rw [hD.deriv]
      have := (abs_le.mp (hb t ht.le)).2
      linarith
  have hmono : MonotoneOn (fun t => φ t - C / (2 * t ^ 2)) (Ici X) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici X)
    · intro t ht
      exact ((hφ t ht).sub (hpow t (lt_of_lt_of_le hX ht))).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hφ t ht.le).sub (hpow t (lt_trans hX ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hD : HasDerivAt (fun t => φ t - C / (2 * t ^ 2)) (φ' t - -(C / t ^ 3)) t :=
        (hφ t ht.le).sub (hpow t (lt_trans hX ht))
      rw [hD.deriv]
      have := (abs_le.mp (hb t ht.le)).1
      linarith
  intro y hy
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  have h2 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  simp only at h1 h2
  have hy0 : 0 < y := lt_of_lt_of_le hX hy
  have e1 : 0 ≤ C / (2 * y ^ 2) := by positivity
  have e2 : C / (2 * y ^ 2) ≤ C / (2 * X ^ 2) := by
    apply div_le_div_of_nonneg_left hC (by positivity)
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- The Tricomi-normalized modulus `‖g(x)e^{ax²/2}(ax²/2)^b‖` of a thermal solution `g`
(`g = e^{-ax²/2}Y`, `Y = U(b, 1/2, ax²/2)` has `|Y(ax²/2)^b| → 1`). -/
noncomputable def tricomiMod (a : ℝ) (b : ℂ) (gm : ℝ → ℂ) (x : ℝ) : ℝ :=
  ‖gm x * (Real.exp (a * x ^ 2 / 2) : ℂ) * ((a * x ^ 2 / 2 : ℝ) : ℂ) ^ b‖

/-- The logarithm of the normalized modulus. -/
lemma log_tricomiMod {a : ℝ} (ha : 0 < a) (b : ℂ) {gm : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (h0 : gm x ≠ 0) :
    Real.log (tricomiMod a b gm x) =
      Real.log ‖gm x‖ + a * x ^ 2 / 2 + b.re * Real.log (a * x ^ 2 / 2) := by
  have hs : 0 < a * x ^ 2 / 2 := by positivity
  unfold tricomiMod
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hs,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hs _).ne',
    Real.log_mul (norm_ne_zero_iff.mpr h0) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_rpow hs]

lemma tricomiMod_pos {a : ℝ} (ha : 0 < a) (b : ℂ) {gm : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (h0 : gm x ≠ 0) : 0 < tricomiMod a b gm x := by
  have hs : 0 < a * x ^ 2 / 2 := by positivity
  unfold tricomiMod
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hs]
  have := norm_pos_iff.mpr h0
  positivity

/-- The derivative of the logarithm of the normalized modulus. -/
lemma hasDerivAt_log_tricomi {a : ℝ} (ha : 0 < a) (b : ℂ) {gm gm1 : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hd : HasDerivAt gm (gm1 x) x) (h0 : gm x ≠ 0) :
    HasDerivAt (fun t => Real.log ‖gm t‖ + a * t ^ 2 / 2 + b.re * Real.log (a * t ^ 2 / 2))
      ((gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x).re) x := by
  have h1 := hasDerivAt_log_norm hd h0
  have h2 : HasDerivAt (fun t : ℝ => a * t ^ 2 / 2) (a * x) x := by
    have := ((hasDerivAt_pow 2 x).const_mul a).div_const 2
    convert this using 1; push_cast; ring
  have hs : a * x ^ 2 / 2 ≠ 0 := by positivity
  have h3 := (h2.log hs).const_mul b.re
  convert (h1.add h2).add h3 using 1
  rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofReal_re]
  simp only [Complex.mul_re]
  norm_num
  field_simp

set_option maxHeartbeats 4000000 in
/-- **Lemma `lowv4:outer`, the values of the thermal branch**: the recessive thermal solution
`g = e^{-ax²/2}Y` of `g'' + axg' = (2ab - a)g` can be normalized by `|Y(ax²/2)^b| → 1` (the
normalization of `Y = U(b, 1/2, ax²/2)`), and every such normalized recessive solution has
`|log|Y(x)(ax²/2)^b|| ≤ K/(2ax²)` for `x ≥ 1/2`: after the power factor is removed its values and
inverses are within `e^{K/(2ax²)}` of one, `K = 528 + 4(2B + 1)² + 40(2B + 1)`. -/
theorem lowv4_thermal_values {a B : ℝ} {b : ℂ} (hB : ‖b‖ ≤ B) (ha8 : 800 ≤ a)
    (haB : 128 * (2 * B + 1) ≤ a) :
    (∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
      (∀ x, 1 / 2 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (2 * a * b - a) * gm x) ∧
      (∀ x, gm x ≠ 0) ∧
      Tendsto (fun x => gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x) atTop (𝓝 0) ∧
      (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x‖ ≤ 12 / x) ∧
      Tendsto (tricomiMod a b gm) atTop (𝓝 1)) ∧
    ∀ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) → (∀ x, HasDerivAt gm1 (gm2 x) x) →
      (∀ x, 1 / 2 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (2 * a * b - a) * gm x) →
      (∀ x, 1 / 2 ≤ x → gm x ≠ 0) →
      (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x‖ ≤ 12 / x) →
      Tendsto (fun x => gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x) atTop (𝓝 0) →
      Tendsto (tricomiMod a b gm) atTop (𝓝 1) →
      ∀ x, 1 / 2 ≤ x → |Real.log (tricomiMod a b gm x)| ≤
        (528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1)) / (2 * a * x ^ 2) := by
  have ha : 0 < a := by linarith
  obtain ⟨⟨gm₀, g1₀, g2₀, hd₀, hd1₀, hode₀, hnz₀, hlim₀, hb₀⟩, huniq⟩ := lowv4_Uexp hB ha8 haB
  set KU := 528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1) with hKUdef
  have hB0 : 0 ≤ B := (norm_nonneg b).trans hB
  have hKU0 : 0 ≤ KU := by positivity
  -- the growth estimate for a recessive solution
  have hgrowth : ∀ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) →
      (∀ x, HasDerivAt gm1 (gm2 x) x) →
      (∀ x, 1 / 2 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (2 * a * b - a) * gm x) →
      (∀ x, 1 / 2 ≤ x → gm x ≠ 0) →
      (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x‖ ≤ 12 / x) →
      Tendsto (fun x => gm1 x / gm x - rootVmd a 1 (2 * a * b - a) x) atTop (𝓝 0) →
      ∀ x y, 1 / 2 ≤ x → x ≤ y →
        |Real.log (tricomiMod a b gm y) - Real.log (tricomiMod a b gm x)| ≤ KU / (2 * a * x ^ 2) := by
    intro gm gm1 gm2 hd hd1 hode hnz hb hlim x y hx hxy
    have hU := huniq gm gm1 gm2 hd hd1 hode hnz hb hlim
    have hx0 : 0 < x := by linarith
    have hφ : ∀ t, x ≤ t → HasDerivAt
        (fun t => Real.log ‖gm t‖ + a * t ^ 2 / 2 + b.re * Real.log (a * t ^ 2 / 2))
        ((gm1 t / gm t + ((a * t : ℝ) : ℂ) + 2 * b / t).re) t := fun t ht =>
      hasDerivAt_log_tricomi ha b (by linarith) (hd t) (hnz t (by linarith))
    have hbd : ∀ t, x ≤ t → |(gm1 t / gm t + ((a * t : ℝ) : ℂ) + 2 * b / t).re| ≤
        (KU / a) / t ^ 3 := by
      intro t ht
      refine (Complex.abs_re_le_norm _).trans ?_
      have := hU t (by linarith)
      rw [div_div]
      exact this
    have h := deriv_growth hx0 (by positivity) hφ hbd y hxy
    have ey := log_tricomiMod ha b (gm := gm) (by linarith : (0 : ℝ) < y) (hnz y (by linarith))
    have ex := log_tricomiMod ha b (gm := gm) hx0 (hnz x hx)
    rw [ey, ex]
    convert h using 1
    field_simp
  refine ⟨?_, ?_⟩
  · -- normalize the recessive solution
    set φ₀ : ℝ → ℝ := fun x => Real.log (tricomiMod a b gm₀ x) with hφ₀
    have hg := hgrowth gm₀ g1₀ g2₀ hd₀ hd1₀ hode₀ (fun x _ => hnz₀ x) hb₀ hlim₀
    have hcauchy : CauchySeq φ₀ := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      refine ⟨max (1 / 2) (KU / (a * ε) + 1), fun n hn => ?_⟩
      set N := max (1 / 2) (KU / (a * ε) + 1) with hNdef
      have hN : 1 / 2 ≤ N := le_max_left _ _
      have hN1 : KU / (a * ε) + 1 ≤ N := le_max_right _ _
      have hN0 : 0 < N := by linarith
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (hg N n hN hn) ?_
      have h1 : KU / (a * ε) < N := by linarith
      have h1' : KU < N * (a * ε) := by rwa [div_lt_iff₀ (by positivity)] at h1
      have hN2 : N ≤ 2 * N ^ 2 := by nlinarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    set c : ℂ := (Real.exp (-L₀) : ℂ) with hcdef
    have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    refine ⟨fun x => c * gm₀ x, fun x => c * g1₀ x, fun x => c * g2₀ x,
      fun x => (hd₀ x).const_mul c, fun x => (hd1₀ x).const_mul c, fun x hx => ?_,
      fun x => mul_ne_zero hc0 (hnz₀ x), ?_, fun x hx => ?_, ?_⟩
    · simp only []
      linear_combination c * hode₀ x hx
    · have e : (fun x => c * g1₀ x / (c * gm₀ x) - rootVmd a 1 (2 * a * b - a) x) =
          fun x => g1₀ x / gm₀ x - rootVmd a 1 (2 * a * b - a) x := by
        funext x; rw [mul_div_mul_left _ _ hc0]
      rw [e]; exact hlim₀
    · rw [mul_div_mul_left _ _ hc0]; exact hb₀ x hx
    · have e : ∀ x, 0 < x → tricomiMod a b (fun x => c * gm₀ x) x = Real.exp (φ₀ x - L₀) := by
        intro x hx
        rw [Real.exp_sub, Real.exp_log (tricomiMod_pos ha b hx (hnz₀ x))]
        unfold tricomiMod
        rw [show c * gm₀ x * (Real.exp (a * x ^ 2 / 2) : ℂ) * ((a * x ^ 2 / 2 : ℝ) : ℂ) ^ b =
            c * (gm₀ x * (Real.exp (a * x ^ 2 / 2) : ℂ) * ((a * x ^ 2 / 2 : ℝ) : ℂ) ^ b) by ring,
          norm_mul, hcdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_neg]
        ring
      have h1 : Tendsto (fun x => Real.exp (φ₀ x - L₀)) atTop (𝓝 1) := by
        have h2 : Tendsto (fun x => φ₀ x - L₀) atTop (𝓝 0) := by
          have := hL₀.sub_const L₀
          rwa [sub_self] at this
        have := (Real.continuous_exp.tendsto 0).comp h2
        rw [Real.exp_zero] at this
        exact this
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact (e x hx).symm
  · intro gm gm1 gm2 hd hd1 hode hnz hb hlim hnorm x hx
    have hg := hgrowth gm gm1 gm2 hd hd1 hode hnz hb hlim
    have hlog : Tendsto (fun y => Real.log (tricomiMod a b gm y)) atTop (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
      rw [Real.log_one] at this
      exact this
    have h1 : Tendsto (fun y => |Real.log (tricomiMod a b gm y) - Real.log (tricomiMod a b gm x)|)
        atTop (𝓝 |0 - Real.log (tricomiMod a b gm x)|) :=
      ((hlog.sub tendsto_const_nhds).abs)
    have h2 : |0 - Real.log (tricomiMod a b gm x)| ≤ KU / (2 * a * x ^ 2) :=
      le_of_tendsto h1 (eventually_atTop.mpr ⟨x, fun y hy => hg x y hx hy⟩)
    rw [zero_sub, abs_neg] at h2
    exact h2

end ThermalValues

end ThermoBlowup
