/-
Copyright (c) 2026. All rights reserved.

# Theorem `ampadjv4:theorem` (actual amplitude-adjoint decomposition) for the constructed family

`ψ_amp = cH₀ + J` with `c = ψ_u(0)`, together with every bound of the paper's statement:
`‖J‖ + sup_{[0,2]}|J| ≤ N(a)μP`, `N(a)⁻¹ ≤ c ≤ N(a)`, the cold-fuel, cold-temperature and hot
pointwise bounds on the cut `x_c = x(-100 log P)`, and the cold `L²(m)` bound `N(a)μ√P`.
The same row also satisfies Corollary `ampoverlapv4:positive`.
-/
import ThermoBlowup.AmpAdjStated2

open MeasureTheory Set Filter Topology Metric ComplexConjugate Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- Below the cut `x ≤ 1` the Gaussian weight is at least `e^{-a/2} ≥ 1/(120P)`. -/
lemma one_le_120_mul_gw {a P x : ℝ} (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hm : 1 / 120 ≤ P * exp (-(a / 2))) : 1 ≤ 120 * P * gw a x := by
  have he := Real.exp_pos (-(a / 2))
  have hP : 0 < P := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h he.le
    linarith
  have hg : exp (-(a / 2)) ≤ gw a x := by
    unfold gw
    apply exp_le_exp.mpr
    have : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
    nlinarith
  have := mul_le_mul_of_nonneg_left hg hP.le
  linarith

/-- A weighted bound `m(x)|y| ≤ N` below the cut gives `|y| ≤ 120PN`. -/
lemma abs_le_of_gw_mul_le_cut {a P x y N : ℝ} (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hm : 1 / 120 ≤ P * exp (-(a / 2))) (h : gw a x * |y| ≤ N) : |y| ≤ 120 * P * N := by
  have h1 := one_le_120_mul_gw ha hx0 hx1 hm
  have he := Real.exp_pos (-(a / 2))
  have hP : 0 < P := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h he.le
    linarith
  calc |y| ≤ |y| * (120 * P * gw a x) := le_mul_of_one_le_right (abs_nonneg _) h1
    _ = 120 * P * (gw a x * |y|) := by ring
    _ ≤ 120 * P * N := mul_le_mul_of_nonneg_left h (by positivity)

/-- **The cold `L²(m)` bound**: `m(x)|g(x)| ≤ N` on `[0, x_c] ⊆ [0, 1]` gives
`∫_0^{x_c} g²m ≤ 120PN²`. -/
lemma cold_L2_le_of_gw {a P N xc : ℝ} {g : ℝ → ℝ} (ha : 0 ≤ a) (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1)
    (hm : 1 / 120 ≤ P * exp (-(a / 2))) (h : ∀ x ∈ Icc 0 xc, gw a x * |g x| ≤ N) :
    ∫ x in Icc 0 xc, g x ^ 2 * gw a x ≤ 120 * P * N ^ 2 := by
  have he := Real.exp_pos (-(a / 2))
  have hP : 0 < P := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h he.le
    linarith
  have hpt : ∀ x ∈ Icc 0 xc, ‖g x ^ 2 * gw a x‖ ≤ 120 * P * N ^ 2 := by
    intro x hx
    have h1 := one_le_120_mul_gw ha hx.1 (hx.2.trans hxc1) hm
    have hg0 := gw_pos a x
    have h2 := h x hx
    have hN : 0 ≤ gw a x * |g x| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 : (gw a x * |g x|) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hN h2 2
    calc g x ^ 2 * gw a x ≤ g x ^ 2 * gw a x * (120 * P * gw a x) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = 120 * P * (gw a x * |g x|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ 120 * P * N ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hpt
  rw [Real.volume_real_Icc_of_le hxc0, sub_zero] at hI
  have hC : 0 ≤ 120 * P * N ^ 2 := by positivity
  calc ∫ x in Icc 0 xc, g x ^ 2 * gw a x ≤ ‖∫ x in Icc 0 xc, g x ^ 2 * gw a x‖ :=
        Real.le_norm_self _
    _ ≤ 120 * P * N ^ 2 * xc := hI
    _ ≤ 120 * P * N ^ 2 * 1 := mul_le_mul_of_nonneg_left hxc1 hC
    _ = 120 * P * N ^ 2 := mul_one _

/-- `√I ≤ 11N√P` from `I ≤ 120PN²`. -/
lemma sqrt_le_11_mul {I P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (h : I ≤ 120 * P * N ^ 2) :
    √I ≤ 11 * N * √P := by
  have h1 : √I ≤ √(120 * P * N ^ 2) := Real.sqrt_le_sqrt h
  have h2 : √(120 * P * N ^ 2) = √120 * √P * N := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 120 * P by positivity),
      Real.sqrt_mul (show (0 : ℝ) ≤ 120 by norm_num), Real.sqrt_sq hN]
  have h3 : √(120 : ℝ) ≤ 11 := by
    calc √(120 : ℝ) ≤ √(11 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 11 := Real.sqrt_sq (by norm_num)
  have h4 : 0 ≤ √P * N := mul_nonneg (Real.sqrt_nonneg _) hN
  calc √I ≤ √120 * √P * N := h1.trans h2.le
    _ = √120 * (√P * N) := by ring
    _ ≤ 11 * (√P * N) := mul_le_mul_of_nonneg_right h3 h4
    _ = 11 * N * √P := by ring

/-- `m_{a/ν}/m_a = 1/h`. -/
lemma gw_div_eq_inv_hRat (a ν x : ℝ) : gw (a / ν) x / gw a x = (hRat a ν x)⁻¹ := by
  unfold gw hRat expSq
  rw [← Real.exp_sub, ← Real.exp_neg]
  congr 1
  ring

/-- A self-conjugate domain element has a real continuous representative on `[0, ∞)`. -/
lemma ouRep_eq_re_of_star {a : ℝ} (ha : 0 < a) (w : ouDomain ha)
    (hw : star (w : Lp ℂ 2 (ouMeasure a)) = w) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x =
      (((ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) := by
  have h := ouRep_star ha (mem_formDomain_of_ouDomain ha w) hx
  rw [hw] at h
  exact (Complex.conj_eq_iff_re.mp h.symm).symm

/-- **The fuel component of `J` is the function `J_u = ψ_u - c h₀`**, `c = ψ_u(0)`. -/
lemma ampJ_u_ae {a : ℝ} (ha : 0 < a) (wu : ouDomain ha)
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu) {h₀ : Lp ℂ 2 (ouMeasure a)} {f : ℝ → ℝ}
    {ν β u0 : ℝ} (hf0 : f 0 = β * ν)
    (hh0 : (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a] fun x =>
      ((gw (a / ν) x / gw a x * (f x / (β * ν)) : ℝ) : ℂ)) :
    (((wu : Lp ℂ 2 (ouMeasure a)) - ((u0 : ℝ) : ℂ) • h₀ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ)
      =ᵐ[ouMeasure a] fun x => (((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
        u0 * (f x / f 0) / hRat a ν x : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_sub (wu : Lp ℂ 2 (ouMeasure a)) (((u0 : ℝ) : ℂ) • h₀),
    Lp.coeFn_smul ((u0 : ℝ) : ℂ) h₀, (ouRep_spec ha (mem_formDomain_of_ouDomain ha wu)).2.1, hh0,
    ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x e1 e2 e3 e4 hx
  rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]
  conv_lhs => rw [ouRep_eq_re_of_star ha wu hwu hx.le]
  rw [hf0, div_eq_mul_inv (u0 * (f x / (β * ν))) (hRat a ν x), ← gw_div_eq_inv_hRat a ν x]
  push_cast
  ring

/-- **The temperature component of `J` is the real function `ψ_v`.** -/
lemma ampJ_v_ae {a : ℝ} (ha : 0 < a) (wv : ouDomain ha)
    (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv) :
    ((wv : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (((ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) := by
  filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha wv)).2.1,
    ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x e hx
  rw [e]
  exact ouRep_eq_re_of_star ha wv hwv hx.le

/-- **`sup_{[0,2]}`** from the cold weighted bound and the hot linear bound. -/
lemma amp_sup02_bound {a P xc N1 N2 x y : ℝ} (ha : 0 ≤ a) (hxc1 : xc ≤ 1)
    (hm : 1 / 120 ≤ P * exp (-(a / 2))) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hx : x ∈ Icc 0 2)
    (hcold : x ∈ Icc 0 xc → gw a x * |y| ≤ N1) (hhot : xc < x → |y| ≤ N2 * (1 + x)) :
    |y| ≤ 120 * P * N1 + 3 * N2 := by
  have he := Real.exp_pos (-(a / 2))
  have hP : 0 < P := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h he.le
    linarith
  rcases le_or_gt x xc with h | h
  · have := abs_le_of_gw_mul_le_cut ha hx.1 (h.trans hxc1) hm (hcold ⟨hx.1, h⟩)
    have : 0 ≤ 3 * N2 := by positivity
    linarith
  · have h1 := hhot h
    have h2 : N2 * (1 + x) ≤ N2 * 3 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hN2
    have : 0 ≤ 120 * P * N1 := by positivity
    linarith

/-- **`‖J‖ ≤ N(a)μP`** in terms of the scale `P` of `DirectHyp`: `P_* ≤ 480(a + 1)P`. -/
lemma ampJ_norm_conv {nJ Kd μ Pd a : ℝ} {k : ℕ} (ha : 1 ≤ a) (hμ : 0 ≤ μ)
    (hm : 1 / 120 ≤ Pd * exp (-(a / 2))) (hJ : nJ ≤ Kd * (a + 1) ^ k * (μ * Pstar a)) :
    nJ ≤ 480 * |Kd| * (a + 1) ^ (k + 1) * μ * Pd := by
  have hP := (Pstar_bounds ha).2
  have hP0 : 0 < Pstar a := Pstar_pos (by linarith)
  have he : exp (a / 2) ≤ 120 * Pd := by
    have e : exp (-(a / 2)) * exp (a / 2) = 1 := by rw [← Real.exp_add]; simp
    have h1 := mul_le_mul_of_nonneg_right hm (Real.exp_pos (a / 2)).le
    rw [mul_assoc, e, mul_one] at h1
    linarith
  have hs : √a ≤ a + 1 := by
    calc √a ≤ √((a + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = a + 1 := Real.sqrt_sq (by linarith)
  have hPs : Pstar a ≤ 480 * (a + 1) * Pd := by
    have h1 : 4 * √a * exp (a / 2) ≤ 4 * (a + 1) * exp (a / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h2 : 4 * (a + 1) * exp (a / 2) ≤ 4 * (a + 1) * (120 * Pd) :=
      mul_le_mul_of_nonneg_left he (by linarith)
    linarith
  have hX : 0 ≤ (a + 1) ^ k * (μ * Pstar a) :=
    mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg hμ hP0.le)
  calc nJ ≤ Kd * (a + 1) ^ k * (μ * Pstar a) := hJ
    _ = Kd * ((a + 1) ^ k * (μ * Pstar a)) := by ring
    _ ≤ |Kd| * ((a + 1) ^ k * (μ * Pstar a)) := mul_le_mul_of_nonneg_right (le_abs_self _) hX
    _ ≤ |Kd| * ((a + 1) ^ k * (μ * (480 * (a + 1) * Pd))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPs hμ)
          (pow_nonneg (by linarith) _)
    _ = 480 * |Kd| * (a + 1) ^ (k + 1) * μ * Pd := by ring

/-- `sup_{[0,2]}|ψ_v|` from the cold and hot temperature bounds. -/
lemma amp_sup02_v {xc N2 x y : ℝ} (hN2 : 0 ≤ N2) (hx : x ∈ Icc 0 2)
    (hcold : x ∈ Icc 0 xc → |y| ≤ N2) (hhot : xc ≤ x → |y| ≤ N2 * (1 + x)) : |y| ≤ 3 * N2 := by
  rcases le_or_gt x xc with h | h
  · have := hcold ⟨hx.1, h⟩
    linarith
  · have h1 := hhot h.le
    have h2 : N2 * (1 + x) ≤ N2 * 3 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hN2
    linarith

lemma arith_ampJ {Kd Kd' X μ Pd : ℝ} (hKd' : 0 ≤ Kd') (hX : 0 ≤ X) (hμ : 0 ≤ μ) (hPd : 0 ≤ Pd) :
    480 * |Kd| * X * μ * Pd ≤ (480 * |Kd| + 200 * Kd') * X * μ * Pd := by
  have : 0 ≤ 200 * Kd' * X * μ * Pd := by positivity
  nlinarith

lemma arith_amp_sup_u {Kd Kd' X130 X260 μ Pd y : ℝ} (hKd' : 0 ≤ Kd') (hX : X130 ≤ X260)
    (hX130 : 0 ≤ X130) (hμ : 0 ≤ μ) (hPd : 0 ≤ Pd)
    (h : y ≤ 120 * Pd * (Kd' * X130 * μ) + 3 * (Kd' * X260 * (μ * Pd))) :
    y ≤ (480 * |Kd| + 200 * Kd') * X260 * μ * Pd := by
  have e1 : Kd' * X130 * μ ≤ Kd' * X260 * μ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hKd') hμ
  have hX260 : 0 ≤ X260 := hX130.trans hX
  have e2 : 120 * Pd * (Kd' * X130 * μ) ≤ 120 * Pd * (Kd' * X260 * μ) :=
    mul_le_mul_of_nonneg_left e1 (by positivity)
  have hT : 0 ≤ Kd' * X260 * μ * Pd := by positivity
  have e5 : 0 ≤ |Kd| * X260 * μ * Pd := by positivity
  linarith

lemma arith_amp_sup_v {Kd Kd' X μ Pd y : ℝ} (hKd' : 0 ≤ Kd') (hX : 0 ≤ X) (hμ : 0 ≤ μ)
    (hPd : 0 ≤ Pd) (h : y ≤ 3 * (Kd' * X * (μ * Pd))) :
    y ≤ (480 * |Kd| + 200 * Kd') * X * μ * Pd := by
  have hT : 0 ≤ Kd' * X * μ * Pd := by positivity
  have e5 : 0 ≤ |Kd| * X * μ * Pd := by positivity
  linarith

lemma arith_amp_scale {Kd' Kp X μ Pd t : ℝ} (hKp1 : Kd' ≤ Kp) (hX : 0 ≤ X) (hμ : 0 ≤ μ)
    (hPd : 0 ≤ Pd) (ht : 0 ≤ t) : Kd' * X * (μ * Pd) * t ≤ Kp * X * μ * Pd * t := by
  rw [← mul_assoc (Kd' * X) μ Pd]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hKp1 hX) hμ) hPd) ht

lemma arith_amp_scale1 {Kd' Kp X μ Pd : ℝ} (hKp1 : Kd' ≤ Kp) (hX : 0 ≤ X) (hμ : 0 ≤ μ)
    (hPd : 0 ≤ Pd) : Kd' * X * (μ * Pd) ≤ Kp * X * μ * Pd := by
  rw [← mul_assoc (Kd' * X) μ Pd]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hKp1 hX) hμ) hPd

lemma arith_amp_L2 {Kd' Kp X μ s : ℝ} (h11 : 11 * Kd' ≤ Kp) (hX : 0 ≤ X) (hμ : 0 ≤ μ)
    (hs : 0 ≤ s) : 11 * (Kd' * X * μ) * s ≤ Kp * X * μ * s := by
  have e : 11 * (Kd' * X * μ) * s = 11 * Kd' * X * μ * s := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h11 hX) hμ) hs

/-- `(a + 1)^m ≤ (a + 1)^n` for `m ≤ n`. -/
lemma poly_le_poly {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (h : m ≤ n) : (a + 1) ^ m ≤ (a + 1) ^ n :=
  pow_le_pow_right₀ (by linarith) h

set_option maxHeartbeats 4000000 in
/-- **Theorem `ampadjv4:theorem` for the constructed family, with Corollary
`ampoverlapv4:positive` for the same row.** For every `ε > 0` and all large `β`, the actual
amplitude row (`AmpRowData`, with its uniqueness and normalization bounds) satisfies, with
`c = ψ_u(0)`, `P` the scale of `DirectHyp`, `m = gw a` and `x_c = x(-100 log P)`:
* `ψ = c⟨H₀, ·₁⟩ + J` with `J = (J_u, ψ_v)`, `J_u = ψ_u - cH₀` (also as functions, a.e.);
* `‖J‖ ≤ N(a)μP` and `sup_{[0,2]}(|J_u| + |ψ_v|)`-bounds by `N(a)μP`;
* `N(a)⁻¹ ≤ c ≤ N(a)` (in fact `1/(2M) ≤ c`);
* `m(x)|J_u(x)| ≤ N(a)μ` and `|ψ_v(x)| ≤ N(a)μP` on `[0, x_c]`;
  `|J_u(x)|, |ψ_v(x)| ≤ N(a)μP(1 + x)` for `x ≥ x_c` (`K = 100` in `x_c = x(-K log P)`);
* `‖1_{[0,x_c]}J_u‖_{L²(m)} ≤ N(a)μ√P`;
* and `|λ_amp/μ - ν⁻¹| ≤ ε`, `λ_amp > 0`, `c > 0`, `|cI₀ - 1| ≤ ε`. -/
theorem ampadjv4_theorem_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ KA KN Kp Cq : ℝ, ∃ k : ℕ, 0 ≤ KN ∧ 0 ≤ Kp ∧ 0 < Cq ∧ ∀ ε > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha)
        (h₀ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (J : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (Pd : ℝ),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ∧
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β ∧
        DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        (h₀ : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] (fun x =>
          ((gw ((mZero K K' β ν).2.2.2.1 / ν) x / gw (mZero K K' β ν).2.2.2.1 x *
            (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) : ℝ) : ℂ)) ∧
        -- the decomposition `ψ = cH₀ + J`, `c = ψ_u(0)`
        (∀ g, ψ g = (((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re : ℝ) :
          ℂ) * inner ℂ h₀ g.1 + J g) ∧
        (∀ g, J g = inner ℂ ((wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            (((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re : ℝ) : ℂ) • h₀)
            g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2) ∧
        -- the components of `J` as real functions
        (((wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            (((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re : ℝ) : ℂ) • h₀ :
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ)
          =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] (fun x =>
            (((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x : ℝ) : ℂ)) ∧
        ((wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ)
          =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] (fun x =>
            (((ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re : ℝ) : ℂ)) ∧
        -- `‖J‖ + sup_{[0,2]}|J| ≤ N(a)μP`
        ‖J‖ ≤ Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ (k + 1) * famMu K K' ν β * Pd ∧
        (∀ x ∈ Icc (0 : ℝ) 2,
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
            Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * famMu K K' ν β * Pd ∧
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * famMu K K' ν β * Pd) ∧
        -- `N(a)⁻¹ ≤ c ≤ N(a)`
        1 / (2 * (∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x)) ≤
          (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re ∧
        (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re ≤
          Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65 ∧
        -- cold fuel, cold temperature and hot bounds
        (∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
          gw (mZero K K' β ν).2.2.2.1 x *
            |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
            Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 * famMu K K' ν β) ∧
        (∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * famMu K K' ν β * Pd) ∧
        (∀ x, stripX Pd (-(100 * log Pd)) ≤ x →
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
            Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * famMu K K' ν β * Pd * (1 + x)) ∧
        (∀ x, stripX Pd (-(100 * log Pd)) ≤ x →
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * famMu K K' ν β * Pd * (1 + x)) ∧
        -- the cold `L²(m)` bound
        √(∫ x in Icc 0 (stripX Pd (-(100 * log Pd))),
            ((ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x) ^ 2 * gw (mZero K K' β ν).2.2.2.1 x) ≤
          Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 * famMu K K' ν β * √Pd ∧
        -- Corollary `ampoverlapv4:positive`
        |lamA / famMu K K' ν β - ν⁻¹| ≤ ε ∧ 0 < lamA ∧
        0 < (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re ∧
        |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
          (∫ x in Ioi 0, Real.exp (-((mZero K K' β ν).2.2.2.1 / (2 * ν)) * x ^ 2) *
            (asmF K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2) - 1| ≤ ε := by
  obtain ⟨KA, KN, Kd, k, hKN, hcore⟩ := ampadj_overlap_core hF hν1 hν2 hN₀
  obtain ⟨Cq, hCq, Kd', hKd', βp, hpw⟩ :=
    amp_pointwise_family_exists hF (N₀ := N₀) hν1 hν2 KA KN
  obtain ⟨βf, hf0⟩ := mZero_f0 hF
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hKd0 : 0 ≤ 480 * |Kd| := by positivity
  have hKp0 : 0 ≤ 480 * |Kd| + 200 * Kd' := by positivity
  have hKp1 : Kd' ≤ 480 * |Kd| + 200 * Kd' := by linarith
  have hKp11 : 11 * Kd' ≤ 480 * |Kd| + 200 * Kd' := by linarith
  refine ⟨KA, KN, 480 * |Kd| + 200 * Kd', Cq, k, hKN, hKp0, hCq, fun ε hε => ?_⟩
  obtain ⟨βc, hc⟩ := hcore ε hε
  refine ⟨max (max βc βp) βf, fun β hβ => ?_⟩
  have hβc : βc ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβp : βp ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβf : βf ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha, P, lamA, φ, ψ, wu, wv, h₀, J, hD, honly, hφn, hψn, hlam, hh0, hψdec, hJr, hJ,
    hlr, hlr0, hu0, hu0M, hcI⟩ := hc β hβc
  obtain ⟨Pd, H, hcold, hhotu, hcoldv, hhotv, hu0b⟩ :=
    hpw β hβp ha P lamA φ ψ wu wv hD hψn hlam
  have hf0β := hf0 β hβf ν hνI
  have ha0 := ha.le
  have ha1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 := by linarith [H.ha]
  have hm := H.hm1.1
  have hPd0 : 0 < Pd := by
    have := P_large H.ha H.hPa.1
    linarith
  have hμ0 : 0 ≤ famMu K K' ν β := le_trans (by positivity) H.hμ.1
  have hxc1 := (xi_minus_le_one H).1
  have hxc0 := (xi_minus_facts H).1
  have hp130 := poly_le_poly ha0 (show 130 ≤ 260 by norm_num)
  have hA130 : 0 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 := pow_nonneg (by linarith) _
  have hA260 : 0 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 := pow_nonneg (by linarith) _
  have hA65 : 0 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 65 := pow_nonneg (by linarith) _
  have hAk : 0 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ (k + 1) := pow_nonneg (by linarith) _
  have hN1 : 0 ≤ Kd' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 * famMu K K' ν β :=
    mul_nonneg (mul_nonneg hKd' hA130) hμ0
  have hN2 : 0 ≤ Kd' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * (famMu K K' ν β * Pd) :=
    mul_nonneg (mul_nonneg hKd' hA260) (mul_nonneg hμ0 hPd0.le)
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, h₀, J, Pd, hD, honly, hφn, hψn, hlam, H, hh0, hψdec, hJr,
    ampJ_u_ae ha wu hD.hwu hf0β hh0, ampJ_v_ae ha wv hD.hwv,
    (ampJ_norm_conv ha1 hμ0 hm hJ).trans (arith_ampJ hKd' hAk hμ0 hPd0.le),
    fun x hx => ⟨arith_amp_sup_u hKd' hp130 hA130 hμ0 hPd0.le
      (amp_sup02_bound ha0 hxc1 hm hN1 hN2 hx (hcold x) (hhotu x)),
      arith_amp_sup_v hKd' hA260 hμ0 hPd0.le (amp_sup02_v hN2 hx (hcoldv x) (hhotv x))⟩,
    hu0M, (le_abs_self _).trans (hu0b.trans (mul_le_mul_of_nonneg_right hKp1 hA65)),
    fun x hx => (hcold x hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKp1 hA130) hμ0),
    fun x hx => (hcoldv x hx).trans (arith_amp_scale1 hKp1 hA260 hμ0 hPd0.le),
    fun x hx => by
      rcases hx.lt_or_eq with h | h
      · exact (hhotu x h).trans (arith_amp_scale hKp1 hA260 hμ0 hPd0.le (by linarith))
      · have hx2 : x ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
        have hb := arith_amp_sup_u (Kd := Kd) hKd' hp130 hA130 hμ0 hPd0.le
          (amp_sup02_bound ha0 hxc1 hm hN1 hN2 hx2 (hcold x) (hhotu x))
        exact hb.trans (le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (mul_nonneg hKp0 hA260) hμ0) hPd0.le) (by linarith)),
    fun x hx => (hhotv x hx).trans (arith_amp_scale hKp1 hA260 hμ0 hPd0.le (by linarith)),
    (sqrt_le_11_mul hPd0.le hN1 (cold_L2_le_of_gw ha0 hxc0 hxc1 hm hcold)).trans
      (arith_amp_L2 hKp11 hA130 hμ0 (Real.sqrt_nonneg _)),
    hlr, hlr0, hu0, hcI⟩

end ThermoBlowup
