/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned`: weighted squares and the `L²` norm from three zones

* `three_zone_sq`, `three_zone_norm`: `‖f‖²_{L²(m)} ≤ A₁r₁ + A₂(r₂ − r₁) + 15000a²A₃/P` when
  `m|f|² ≤ A₁` on `(0, r₁]`, `m|f|² ≤ A₂` on `(r₁, r₂]`, `|f|² ≤ A₃(1 + x)⁴` beyond `r₂ ≥ 1`;
* `cold_sq`: `m u², m v² ≤ 2(m(x_c) + ε²P⁶)B²` on the cold side (paper lines 27389–27393, Step 5);
* `cold_deriv_sq`: `m u'², m v'² ≤ 256a²B²` on the cold side.
-/
import ThermoBlowup.FrameColHot

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn

/-! ### The `L²` norm from three zones -/

/-- `P e^{−a/2} ≤ 16a²` from `P ≤ 4(1 + a)²e^{a/2}`. -/
lemma scale_exp {a P : ℝ} (ha : 1 ≤ a) (hPa : P ≤ 4 * (1 + a) ^ 2 * exp (a / 2)) :
    P * exp (-(a / 2)) ≤ 16 * a ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right hPa (exp_pos (-(a / 2))).le
  have h2 : 4 * (1 + a) ^ 2 * exp (a / 2) * exp (-(a / 2)) = 4 * (1 + a) ^ 2 := by
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have h3 : (1 + a) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
  linarith

/-- **The `L²(m)` norm of a function bounded in three zones**: `m|f|² ≤ A₁` on `(0, r₁]`,
`m|f|² ≤ A₂` on `(r₁, r₂]`, `|f|² ≤ A₃(1 + x)⁴` beyond `r₂ ≥ 1`. -/
lemma three_zone_sq {a P r₁ r₂ A₁ A₂ A₃ : ℝ} (ha : 1 ≤ a) (hP : 0 < P)
    (hPa : P ≤ 4 * (1 + a) ^ 2 * exp (a / 2)) (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : 1 ≤ r₂)
    {f : ℝ → ℂ} (hc : ContinuousOn f (Ici 0)) (hA₃0 : 0 ≤ A₃)
    (hA₁ : ∀ x ∈ Ioc 0 r₁, ouW a x * ‖f x‖ ^ 2 ≤ A₁)
    (hA₂ : ∀ x ∈ Ioc r₁ r₂, ouW a x * ‖f x‖ ^ 2 ≤ A₂)
    (hA₃ : ∀ x, r₂ < x → ‖f x‖ ^ 2 ≤ A₃ * (1 + x) ^ 4) :
    MemLp f 2 (ouMeasure a) ∧
      ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) ≤ A₁ * r₁ + A₂ * (r₂ - r₁) + A₃ * (15000 * a ^ 2 / P) := by
  obtain ⟨i3, m3⟩ := tail_moment (a := a) (r := r₂) (J := 2) ha (by linarith) (by norm_num)
  have hr20 : 0 ≤ r₂ := h0.trans h12
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => ouW a x * ‖f x‖ ^ 2 := ⟨_, rfl⟩
  have hFc : ContinuousOn F (Ici 0) := by
    rw [hF]; exact (continuous_ouW a).continuousOn.mul (hc.norm.pow 2)
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    rw [hF]; exact mul_nonneg (ouW_pos _ _).le (sq_nonneg _)
  have c1 : IntegrableOn F (Ioc 0 r₁) :=
    ((hFc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have c2 : IntegrableOn F (Ioc r₁ r₂) :=
    ((hFc.mono fun x (hx : x ∈ Icc r₁ r₂) => h0.trans hx.1).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hpow : ∀ x : ℝ, (1 + x) ^ (2 * (2 : ℝ)) = (1 + x) ^ (4 : ℕ) := by
    intro x; rw [← rpow_natCast]; norm_num
  have hpt : ∀ x ∈ Ioi r₂, F x ≤ A₃ * (ouW a x * (1 + x) ^ (2 * (2 : ℝ))) := by
    intro x hx
    rw [hF, hpow]
    have := mul_le_mul_of_nonneg_left (hA₃ x hx) (ouW_pos a x).le
    calc ouW a x * ‖f x‖ ^ 2 ≤ ouW a x * (A₃ * (1 + x) ^ 4) := this
      _ = A₃ * (ouW a x * (1 + x) ^ 4) := by ring
  have c3 : IntegrableOn F (Ioi r₂) := by
    refine Integrable.mono' (i3.const_mul A₃) ?_ ?_
    · exact (hFc.mono fun x hx => hr20.trans (le_of_lt hx)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (hF0 x)]
      exact hpt x hx
  have u1 : Ioc 0 r₁ ∪ Ioc r₁ r₂ = Ioc 0 r₂ := Ioc_union_Ioc_eq_Ioc h0 h12
  have u2 : Ioc 0 r₂ ∪ Ioi r₂ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hr20
  have c12 : IntegrableOn F (Ioc 0 r₂) := by rw [← u1]; exact c1.union c2
  have c : IntegrableOn F (Ioi 0) := by rw [← u2]; exact c12.union c3
  have hmeas : AEStronglyMeasurable f (ouMeasure a) :=
    ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac (ouMeasure_ac' a)
  rw [hF] at c
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr (integrable_ouMeasure_of_integrableOn c), ?_⟩
  rw [integral_ouMeasure_real]
  rw [hF] at c1 c2 c3 c12
  have s1 : ∫ x in Ioi 0, ouW a x * ‖f x‖ ^ 2 =
      (∫ x in Ioc 0 r₁, ouW a x * ‖f x‖ ^ 2) + (∫ x in Ioc r₁ r₂, ouW a x * ‖f x‖ ^ 2) +
        ∫ x in Ioi r₂, ouW a x * ‖f x‖ ^ 2 := by
    rw [← u2, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi c12 c3, ← u1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc c1 c2]
  rw [s1]
  have b1 : ∫ x in Ioc 0 r₁, ouW a x * ‖f x‖ ^ 2 ≤ A₁ * r₁ := by
    have h1 := setIntegral_mono_on c1 (integrableOn_const (C := A₁) (by simp))
      measurableSet_Ioc hA₁
    refine h1.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h0, sub_zero, mul_comm]
  have b2 : ∫ x in Ioc r₁ r₂, ouW a x * ‖f x‖ ^ 2 ≤ A₂ * (r₂ - r₁) := by
    have h1 := setIntegral_mono_on c2 (integrableOn_const (C := A₂) (by simp))
      measurableSet_Ioc hA₂
    refine h1.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h12, mul_comm]
  have b3 : ∫ x in Ioi r₂, ouW a x * ‖f x‖ ^ 2 ≤ A₃ * (15000 * a ^ 2 / P) := by
    have h1 : ∫ x in Ioi r₂, ouW a x * ‖f x‖ ^ 2 ≤
        ∫ x in Ioi r₂, A₃ * (ouW a x * (1 + x) ^ (2 * (2 : ℝ))) := by
      refine setIntegral_mono_on c3 (i3.const_mul A₃) measurableSet_Ioi fun x hx => ?_
      have := hpt x hx
      rwa [hF] at this
    rw [integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (m3.trans ?_) hA₃0)
    have he1 : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
    have he2 : exp 2 ≤ 7.4 := by
      have e : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [e]
      have := mul_le_mul he1 he1 (exp_pos 1).le (by norm_num)
      linarith
    have heh : exp (1 / 2) ≤ 1.65 := by
      have h1 : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
      rw [h1]; linarith
    have h2 : (3 * ((Nat.ceil (2 * (2 : ℝ))).factorial : ℝ) * exp 2) ≤ 532.8 := by
      have h3 : Nat.ceil (2 * (2 : ℝ)) = 4 := by
        rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
      rw [h3]
      have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h4]
      linarith
    have h3 : exp (-((a - 1) * r₂ ^ 2 / 2)) ≤ 1.65 * exp (-(a / 2)) := by
      have h4 : exp (-((a - 1) * r₂ ^ 2 / 2)) ≤ exp (1 / 2 + -(a / 2)) := by
        refine exp_le_exp.mpr ?_
        have h5 : (1 : ℝ) ≤ r₂ ^ 2 := one_le_pow₀ hr2
        have := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ a - 1)
        linarith
      rw [exp_add] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right heh (exp_pos _).le)
    have h4 := mul_le_mul h3 h2 (by positivity) (by positivity)
    refine h4.trans ?_
    rw [le_div_iff₀ hP]
    have h5 := scale_exp ha hPa
    have h6 : 1.65 * exp (-(a / 2)) * 532.8 * P = 879.12 * (P * exp (-(a / 2))) := by ring
    rw [h6]
    have h7 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 879.12)
    have h8 : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  linarith

/-- The norm of the class of a function bounded in three zones. -/
lemma three_zone_norm {a P r₁ r₂ A₁ A₂ A₃ N : ℝ} (ha : 1 ≤ a) (hP : 0 < P)
    (hPa : P ≤ 4 * (1 + a) ^ 2 * exp (a / 2)) (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : 1 ≤ r₂)
    {f : ℝ → ℂ} (hc : ContinuousOn f (Ici 0)) (hA₃0 : 0 ≤ A₃)
    (hA₁ : ∀ x ∈ Ioc 0 r₁, ouW a x * ‖f x‖ ^ 2 ≤ A₁)
    (hA₂ : ∀ x ∈ Ioc r₁ r₂, ouW a x * ‖f x‖ ^ 2 ≤ A₂)
    (hA₃ : ∀ x, r₂ < x → ‖f x‖ ^ 2 ≤ A₃ * (1 + x) ^ 4) (hN0 : 0 ≤ N)
    (hN : A₁ * r₁ + A₂ * (r₂ - r₁) + A₃ * (15000 * a ^ 2 / P) ≤ N ^ 2) :
    MemLp f 2 (ouMeasure a) ∧ ‖R10.toLpOU a f‖ ≤ N := by
  obtain ⟨h1, h2⟩ := three_zone_sq ha hP hPa h0 h12 hr2 hc hA₃0 hA₁ hA₂ hA₃
  refine ⟨h1, le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hN0 ?_⟩
  rw [norm_toLpOU_sq h1]
  exact h2.trans hN

/-! ### Weighted squares on the cold side -/

section

variable {a ν lam μ P θ ε H xc s xZ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- `m(x)(m_d(x_c)/m_d(x))^{2θ} ≤ m(x_c)` for `x ≤ x_c`, `1/2 ≤ θ`, `d ≤ 1`. -/
lemma cold_weight {d x : ℝ} (ha : 0 ≤ a) (hd0 : 0 < d) (hd1 : d ≤ 1) (hθ : 1 / 2 ≤ θ)
    (hx0 : 0 ≤ x) (hx : x ≤ xc) :
    ouW a x * ((gaussW a d xc / gaussW a d x) ^ θ) ^ 2 ≤ ouW a xc := by
  have e : gaussW a d xc / gaussW a d x = exp (-(a * (xc ^ 2 - x ^ 2) / (2 * d))) := by
    unfold gaussW
    rw [← exp_sub]; congr 1; ring
  rw [e, ← exp_mul, ← exp_nat_mul]
  unfold ouW
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have h1 : 0 ≤ xc ^ 2 - x ^ 2 := by linarith [pow_le_pow_left₀ hx0 hx 2]
  have h2 : a * (xc ^ 2 - x ^ 2) / 2 ≤ 2 * (a * (xc ^ 2 - x ^ 2) / (2 * d) * θ) := by
    have h3 : 0 ≤ a * (xc ^ 2 - x ^ 2) := mul_nonneg ha h1
    have h4 : a * (xc ^ 2 - x ^ 2) / 2 ≤ a * (xc ^ 2 - x ^ 2) / (2 * d) :=
      div_le_div_of_nonneg_left h3 (by linarith) (by linarith)
    have h5 : 0 ≤ a * (xc ^ 2 - x ^ 2) / (2 * d) := by positivity
    have h6 := mul_le_mul_of_nonneg_left hθ h5
    linarith
  push_cast
  linarith

/-- The squares of the values on the cold side:
`m u², m v² ≤ 2(m(x_c) + ε²P⁶)B²`. -/
theorem cold_sq (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u xc| ≤ B) (hv : |v xc| ≤ B) :
    ∀ x ∈ Icc 0 xc, ouW a x * u x ^ 2 ≤ 2 * (ouW a xc + (ε * P ^ 3) ^ 2) * B ^ 2 ∧
      ouW a x * v x ^ 2 ≤ 2 * (ouW a xc + (ε * P ^ 3) ^ 2) * B ^ 2 := by
  obtain ⟨ha0, hν0, -, -, -, hP, -, -, -, -, -⟩ := h.basic
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  intro x hx
  obtain ⟨k1, k2⟩ := cold_values h R hu hv x hx
  have key : ∀ {d y yc : ℝ}, 0 < d → d ≤ 1 → |yc| ≤ B →
      |y| ≤ (gaussW a d xc / gaussW a d x) ^ θ * |yc| + ε * P ^ 3 * B →
      ouW a x * y ^ 2 ≤ 2 * (ouW a xc + (ε * P ^ 3) ^ 2) * B ^ 2 := by
    intro d y yc hd0 hd1 hyc hy
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (gaussW a d xc / gaussW a d x) ^ θ := ⟨_, rfl⟩
    have hρ0 : 0 ≤ ρ := by
      rw [hρ]; exact rpow_nonneg (div_nonneg (gaussW_pos _ _ _).le (gaussW_pos _ _ _).le) _
    have hw := cold_weight (a := a) (θ := θ) (xc := xc) ha0.le hd0 hd1 (by linarith [h.hθ0])
      hx.1 hx.2
    rw [← hρ] at hw hy
    have hm := ouW_pos a x
    have hm1 : ouW a x ≤ 1 := ouW_le_one' ha0.le
    have h1 : |y| ≤ ρ * B + ε * P ^ 3 * B := by
      have := mul_le_mul_of_nonneg_left hyc hρ0
      linarith
    have h2 : y ^ 2 ≤ (ρ * B + ε * P ^ 3 * B) ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (ρ * B + ε * P ^ 3 * B) ^ 2 ≤ 2 * (ρ ^ 2 * B ^ 2) + 2 * ((ε * P ^ 3) ^ 2 * B ^ 2) := by
      nlinarith [sq_nonneg (ρ * B - ε * P ^ 3 * B)]
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hm.le
    have h5 := mul_le_mul_of_nonneg_right hw (sq_nonneg B)
    have h6 : ouW a x * ((ε * P ^ 3) ^ 2 * B ^ 2) ≤ 1 * ((ε * P ^ 3) ^ 2 * B ^ 2) :=
      mul_le_mul_of_nonneg_right hm1 (by positivity)
    have h7 : ouW a x * (2 * (ρ ^ 2 * B ^ 2) + 2 * ((ε * P ^ 3) ^ 2 * B ^ 2)) =
        2 * (ouW a x * ρ ^ 2 * B ^ 2) + 2 * (ouW a x * ((ε * P ^ 3) ^ 2 * B ^ 2)) := by ring
    linarith
  exact ⟨key hν0 h.hν2 hu k1, key one_pos le_rfl hv k2⟩

/-- `m(x)m_d(x_c)^{2θ} ≤ m_d(x)²` for `x ≤ x_c`, `θ ≥ 3/4`, `1/2 ≤ d ≤ 1`. -/
lemma cold_weight_deriv {d x : ℝ} (ha : 0 ≤ a) (hd0 : 1 / 2 ≤ d) (hθ : 3 / 4 ≤ θ)
    (hx0 : 0 ≤ x) (hx : x ≤ xc) :
    ouW a x * (gaussW a d xc ^ θ) ^ 2 ≤ gaussW a d x ^ 2 := by
  have hd : 0 < d := by linarith
  rw [gaussW_rpow, ← exp_nat_mul]
  unfold ouW gaussW
  rw [← exp_nat_mul, ← exp_add]
  refine exp_le_exp.mpr ?_
  have h1 : x ^ 2 ≤ xc ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have h2 : 0 ≤ a * x ^ 2 := by positivity
  have h3 : a * x ^ 2 ≤ a * xc ^ 2 := mul_le_mul_of_nonneg_left h1 ha
  have h4 : 3 / 4 * (a * x ^ 2) ≤ θ * (a * xc ^ 2) :=
    mul_le_mul hθ h3 h2 (by linarith)
  push_cast
  have e1 : (2 : ℝ) * (-(θ * a * xc ^ 2) / (2 * d)) = -(θ * (a * xc ^ 2) / d) := by
    field_simp
  have e2 : (2 : ℝ) * (-(a * x ^ 2) / (2 * d)) = -(a * x ^ 2 / d) := by field_simp
  rw [e1, e2]
  have h5 : a * x ^ 2 / d ≤ θ * (a * xc ^ 2) / d + a * x ^ 2 / 2 := by
    have h6 : a * x ^ 2 / d - 3 / 4 * (a * x ^ 2) / d ≤ a * x ^ 2 / 2 := by
      have h7 : a * x ^ 2 / d - 3 / 4 * (a * x ^ 2) / d = a * x ^ 2 / (4 * d) := by
        field_simp; ring
      rw [h7]
      exact div_le_div_of_nonneg_left h2 (by norm_num) (by linarith)
    have h8 := div_le_div_of_nonneg_right h4 hd.le
    linarith
  linarith

/-- The squares of the gradients on the cold side: `m u'², m v'² ≤ 256a²B²`. -/
theorem cold_deriv_sq (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u xc| ≤ B) (hv : |v xc| ≤ B) :
    ∀ x ∈ Icc 0 xc, ouW a x * u' x ^ 2 ≤ 256 * a ^ 2 * B ^ 2 ∧
      ouW a x * v' x ^ 2 ≤ 256 * a ^ 2 * B ^ 2 := by
  obtain ⟨ha0, hν0, -, -, -, hP, -, hexp, -, -, -⟩ := h.basic
  obtain ⟨-, -, -, e5, -, -⟩ := h.eps
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  have hxc0 := h.hxc0
  intro x hx
  obtain ⟨k1, k2⟩ := cold_flux h R hu hv x hx
  have key : ∀ {d y : ℝ}, 1 / 2 ≤ d →
      gaussW a d x * |y| ≤ 8 * a * (gaussW a d xc ^ θ * B + ε * P ^ 3 * B) →
      ouW a x * y ^ 2 ≤ 256 * a ^ 2 * B ^ 2 := by
    intro d y hd hy
    have hd0 : 0 < d := by linarith
    have gx := gaussW_pos a d x
    have hm := ouW_pos a x
    have hm1 : ouW a x ≤ 1 := ouW_le_one' ha0.le
    obtain ⟨W, hW⟩ : ∃ W, W = gaussW a d xc ^ θ := ⟨_, rfl⟩
    have hw := cold_weight_deriv (a := a) (θ := θ) (xc := xc) ha0.le hd h.hθ0 hx.1 hx.2
    rw [← hW] at hw hy
    have hW0 : 0 ≤ W := by rw [hW]; exact rpow_nonneg (gaussW_pos _ _ _).le _
    -- `εP³ ≤ m_d(x)`
    have g2 : ε * P ^ 3 ≤ gaussW a d x := by
      have h1 := weight_inv (a := a) (d := d) (x := x) (θ := 1) ha0.le hd hx.1
        (hx.2.trans h.hxc1) le_rfl
      rw [rpow_one] at h1
      refine le_trans ?_ h1
      rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos a)]
      have := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ ε * P ^ 3)
      have h2 : ε * P ^ 3 * P ^ 2 = ε * P ^ 5 := by ring
      linarith
    have h1 : (gaussW a d x * |y|) ^ 2 ≤ (8 * a * (W * B + ε * P ^ 3 * B)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy 2
    have h2 : (W * B + ε * P ^ 3 * B) ^ 2 ≤ 2 * (W ^ 2 * B ^ 2) + 2 * ((ε * P ^ 3) ^ 2 * B ^ 2) := by
      nlinarith [sq_nonneg (W * B - ε * P ^ 3 * B)]
    have h3 : (gaussW a d x) ^ 2 * (ouW a x * y ^ 2) ≤
        (gaussW a d x) ^ 2 * (256 * a ^ 2 * B ^ 2) := by
      have e1 : (gaussW a d x) ^ 2 * (ouW a x * y ^ 2) = ouW a x * (gaussW a d x * |y|) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [e1]
      have q1 := mul_le_mul_of_nonneg_left h1 hm.le
      have q2 : ouW a x * (8 * a * (W * B + ε * P ^ 3 * B)) ^ 2 =
          64 * a ^ 2 * (ouW a x * (W * B + ε * P ^ 3 * B) ^ 2) := by ring
      have q3 : ouW a x * (W * B + ε * P ^ 3 * B) ^ 2 ≤ 4 * (gaussW a d x ^ 2 * B ^ 2) := by
        have r1 := mul_le_mul_of_nonneg_left h2 hm.le
        have r2 := mul_le_mul_of_nonneg_right hw (sq_nonneg B)
        have r3 : ouW a x * ((ε * P ^ 3) ^ 2 * B ^ 2) ≤ 1 * (gaussW a d x ^ 2 * B ^ 2) := by
          refine mul_le_mul hm1 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)) (by positivity)
            zero_le_one
          exact pow_le_pow_left₀ (by positivity) g2 2
        have r4 : ouW a x * (2 * (W ^ 2 * B ^ 2) + 2 * ((ε * P ^ 3) ^ 2 * B ^ 2)) =
            2 * (ouW a x * W ^ 2 * B ^ 2) + 2 * (ouW a x * ((ε * P ^ 3) ^ 2 * B ^ 2)) := by ring
        linarith
      have q4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 64 * a ^ 2)
      have q5 : 64 * a ^ 2 * (4 * (gaussW a d x ^ 2 * B ^ 2)) =
          gaussW a d x ^ 2 * (256 * a ^ 2 * B ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  exact ⟨key h.hν1 k1, key (by norm_num) k2⟩

end

end ThermoBlowup.FrameCol
