/-
Copyright (c) 2026. All rights reserved.

# Weighted supremum decay of the gradient evolution (`coldgradv5:theorem`, first case)

For `w_s = dw_xx - Axw_x - (A - ε)w` on `0 ≤ x ≤ ζ(s)` with zero Dirichlet data at both moving
endpoints, the weighted field `j = m_kw` (`m_k = e^{-ax²/(2k)}`) satisfies
`j_s = dj_xx + (2da/k - A)xj_x + V_kj` with
`V_k = da/k - A + (a/k)(da/k - A)x² - a_sx²/(2k) + ε` (`cold_weighted_field_equation`). When
`V_k ≤ -c₂a` (the case `d/k < 3/4` of the paper, for large `a₀`), the maximum principle on the
moving interval (`semilinear_comparison_interval`) against the spatially constant supersolution
`Ke^{-c₂∫a}` gives `sup m_k|w(s)| ≤ e^{-c₂∫_{t₀}^s a}sup m_k|w(t₀)|` (`cold_weighted_sup_decay`).
-/
import ThermoBlowup.ColdGradDecay
import ThermoBlowup.ParabolicComparison

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **The equation of the weighted field** `j = m_kw` (pointwise algebra). -/
lemma cold_weighted_field_identity {k d x M w0 ws0 wx0 wxx0 as0 a0 A0 ε0 : ℝ} (hk : k ≠ 0)
    (hpde : ws0 = d * wxx0 - A0 * x * wx0 - (A0 - ε0) * w0) :
    (-(as0 * x ^ 2 / (2 * k)) * M * w0 + M * ws0) -
        d * ((a0 ^ 2 * x ^ 2 / k ^ 2 - a0 / k) * M * w0 + 2 * (-(a0 * x / k) * M * wx0) +
          M * wxx0) +
        -((2 * d * a0 / k - A0) * x) * (-(a0 * x / k) * M * w0 + M * wx0) =
      (d * a0 / k - A0 + a0 / k * (d * a0 / k - A0) * x ^ 2 - as0 * x ^ 2 / (2 * k) + ε0) *
        (M * w0) := by
  rw [hpde]
  field_simp
  ring

section Sup

variable {w ws wx wxx : ℝ → ℝ → ℝ} {a as A ε ζ : ℝ → ℝ} {d k : ℝ}

variable (hk : 0 < k) (hd : 0 < d)
  (hwc : Continuous (Function.uncurry w))
  (hws : ∀ s x, HasDerivAt (fun s => w s x) (ws s x) s)
  (hwx : ∀ s x, HasDerivAt (w s) (wx s x) x) (hwxx : ∀ s x, HasDerivAt (wx s) (wxx s x) x)
  (ha : ∀ s, HasDerivAt a (as s) s) (hac : Continuous a)

include hk hwx hwxx ha in
/-- **The derivatives of the weighted field** `j = m_kw` and its equation. -/
theorem cold_weighted_field_equation (s x : ℝ)
    (hpde : ws s x = d * wxx s x - A s * x * wx s x - (A s - ε s) * w s x)
    (hws' : HasDerivAt (fun s => w s x) (ws s x) s) :
    deriv (fun s => coldWeight a k s x * w s x) s -
        d * deriv (deriv (fun y => coldWeight a k s y * w s y)) x +
        -((2 * d * a s / k - A s) * x) * deriv (fun y => coldWeight a k s y * w s y) x =
      (d * a s / k - A s + a s / k * (d * a s / k - A s) * x ^ 2 - as s * x ^ 2 / (2 * k) + ε s) *
        (coldWeight a k s x * w s x) := by
  have hk0 : k ≠ 0 := hk.ne'
  have hjs : HasDerivAt (fun s => coldWeight a k s x * w s x)
      (-(as s * x ^ 2 / (2 * k)) * coldWeight a k s x * w s x + coldWeight a k s x * ws s x) s :=
    (coldWeight_hasDerivAt_s ha k s x).mul hws'
  have hjx : ∀ y, HasDerivAt (fun y => coldWeight a k s y * w s y)
      (-(a s * y / k) * coldWeight a k s y * w s y + coldWeight a k s y * wx s y) y := fun y =>
    (coldWeight_hasDerivAt_x a k s y hk0).mul (hwx s y)
  have hdj : deriv (fun y => coldWeight a k s y * w s y) =
      fun y => -(a s * y / k) * coldWeight a k s y * w s y + coldWeight a k s y * wx s y :=
    funext fun y => (hjx y).deriv
  have hjxx : HasDerivAt (fun y => -(a s * y / k) * coldWeight a k s y * w s y +
      coldWeight a k s y * wx s y)
      ((a s ^ 2 * x ^ 2 / k ^ 2 - a s / k) * coldWeight a k s x * w s x +
        2 * (-(a s * x / k) * coldWeight a k s x * wx s x) + coldWeight a k s x * wxx s x) x := by
    have h1 := (coldWeight_hasDerivAt_xx a k s x hk0).mul (hwx s x)
    have h2 := (coldWeight_hasDerivAt_x a k s x hk0).mul (hwxx s x)
    refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ring
    · simp only [Pi.add_apply, Pi.mul_apply]
  rw [hjs.deriv, hdj, hjxx.deriv]
  beta_reduce
  exact cold_weighted_field_identity hk0 hpde

include hk hd hwc hws hwx hwxx ha hac in
/-- **The weighted supremum decay** (`coldgradv5:homogeneous` when `V_k ≤ -c₂a`). -/
theorem cold_weighted_sup_decay {t₀ t₁ c₂ K Bb Zb : ℝ} (ht : t₀ ≤ t₁) (hc₂ : 0 ≤ c₂)
    (hζc : Continuous ζ) (ha0 : ∀ s ∈ Icc t₀ t₁, 0 ≤ a s)
    (hζZ : ∀ s ∈ Icc t₀ t₁, ζ s ≤ Zb) (hζ0 : ∀ s ∈ Icc t₀ t₁, 0 ≤ ζ s)
    (hAb : ∀ s ∈ Icc t₀ t₁, |2 * d * a s / k - A s| ≤ Bb)
    (hpde : ∀ s ∈ Ioc t₀ t₁, ∀ x ∈ Ioo 0 (ζ s),
      ws s x = d * wxx s x - A s * x * wx s x - (A s - ε s) * w s x)
    (hb0 : ∀ s ∈ Icc t₀ t₁, w s 0 = 0) (hbζ : ∀ s ∈ Icc t₀ t₁, w s (ζ s) = 0)
    (hV : ∀ s ∈ Ioc t₀ t₁, ∀ x ∈ Ioo 0 (ζ s),
      d * a s / k - A s + a s / k * (d * a s / k - A s) * x ^ 2 - as s * x ^ 2 / (2 * k) + ε s ≤
        -(c₂ * a s))
    (hinit : ∀ x ∈ Icc 0 (ζ t₀), |coldWeight a k t₀ x * w t₀ x| ≤ K) :
    ∀ s ∈ Icc t₀ t₁, ∀ x ∈ Icc 0 (ζ s),
      |coldWeight a k s x * w s x| ≤ K * Real.exp (-(c₂ * ∫ r in t₀..s, a r)) := by
  have hk0 : k ≠ 0 := hk.ne'
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hinit 0 ⟨le_rfl, hζ0 t₀ (left_mem_Icc.mpr ht)⟩)
  have hZb : 0 ≤ Zb := le_trans (hζ0 t₀ (left_mem_Icc.mpr ht)) (hζZ t₀ (left_mem_Icc.mpr ht))
  have hBb : 0 ≤ Bb := le_trans (abs_nonneg _) (hAb t₀ (left_mem_Icc.mpr ht))
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ s, G s = ∫ r in t₀..s, a r := ⟨_, fun _ => rfl⟩
  have hGd : ∀ s, HasDerivAt G (a s) s := by
    intro s
    rw [show G = fun s => ∫ r in t₀..s, a r from funext hG]
    exact intervalIntegral.integral_hasDerivAt_right (hac.intervalIntegrable _ _)
      hac.aestronglyMeasurable.stronglyMeasurableAtFilter hac.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun s => (hGd s).continuousAt
  -- the supersolution `J(s) = Ke^{-c₂G(s)}`, constant in `x`
  set J : ℝ → ℝ → ℝ := fun s _ => K * Real.exp (-(c₂ * G s)) with hJ
  have hJd : ∀ s, HasDerivAt (fun s => K * Real.exp (-(c₂ * G s)))
      (K * (Real.exp (-(c₂ * G s)) * -(c₂ * a s))) s := fun s =>
    (((hGd s).const_mul c₂).neg.exp).const_mul K
  have hJ0 : ∀ s, 0 ≤ K * Real.exp (-(c₂ * G s)) := fun s => mul_nonneg hK (Real.exp_pos _).le
  -- the field `j` and its regularity
  set j : ℝ → ℝ → ℝ := fun s x => coldWeight a k s x * w s x with hj
  have hjc : Continuous (Function.uncurry j) := (coldWeight_continuous hac k).mul hwc
  have hjt : ∀ s x, DifferentiableAt ℝ (fun s => j s x) s := fun s x =>
    ((coldWeight_hasDerivAt_s ha k s x).mul (hws s x)).differentiableAt
  have hjxd : ∀ s y, HasDerivAt (j s)
      (-(a s * y / k) * coldWeight a k s y * w s y + coldWeight a k s y * wx s y) y := fun s y =>
    (coldWeight_hasDerivAt_x a k s y hk0).mul (hwx s y)
  have hjx : ∀ s x, DifferentiableAt ℝ (j s) x := fun s x => (hjxd s x).differentiableAt
  have hjxx : ∀ s x, DifferentiableAt ℝ (deriv (j s)) x := by
    intro s x
    have hdj : deriv (j s) =
        fun y => -(a s * y / k) * coldWeight a k s y * w s y + coldWeight a k s y * wx s y :=
      funext fun y => (hjxd s y).deriv
    rw [hdj]
    have h1 := (coldWeight_hasDerivAt_xx a k s x hk0).mul (hwx s x)
    have h2 := (coldWeight_hasDerivAt_x a k s x hk0).mul (hwxx s x)
    exact ((h1.add h2).differentiableAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp only [Pi.add_apply, Pi.mul_apply])
  -- the comparison, applied to `j` and `-j`
  have hbB : ∀ t ∈ Ioc t₀ t₁, ∀ x, (fun _ : ℝ => (0 : ℝ)) t < x → x < ζ t →
      |(fun t x => -((2 * d * a t / k - A t) * x)) t x| ≤ Bb * Zb := by
    intro t ht' x hx1 hx2
    have htI := Ioc_subset_Icc_self ht'
    simp only [abs_neg, abs_mul]
    rw [abs_of_pos hx1]
    exact mul_le_mul (hAb t htI) (le_trans hx2.le (hζZ t htI)) hx1.le hBb
  have hdD : ∀ t ∈ Ioc t₀ t₁, ∀ x, (fun _ : ℝ => (0 : ℝ)) t < x → x < ζ t →
      0 ≤ (fun _ _ => d) t x ∧ (fun _ _ => d) t x ≤ d := fun _ _ _ _ _ => ⟨hd.le, le_rfl⟩
  have hsupJ : ∀ t ∈ Ioc t₀ t₁, ∀ x, (fun _ : ℝ => (0 : ℝ)) t < x → x < ζ t →
      (fun t x v => (d * a t / k - A t + a t / k * (d * a t / k - A t) * x ^ 2 -
          as t * x ^ 2 / (2 * k) + ε t) * v) t x (J t x) ≤
        deriv (fun s => J s x) t - (fun _ _ => d) t x * deriv (deriv (J t)) x +
          (fun t x => -((2 * d * a t / k - A t) * x)) t x * deriv (J t) x := by
    intro t ht' x hx1 hx2
    simp only [hJ, deriv_const', mul_zero, sub_zero, add_zero]
    rw [(hJd t).deriv]
    have hV' := hV t ht' x ⟨hx1, hx2⟩
    have := hJ0 t
    nlinarith
  have hlip : ∀ (u : ℝ → ℝ → ℝ), ∀ t ∈ Ioc t₀ t₁, ∀ x, (fun _ : ℝ => (0 : ℝ)) t < x → x < ζ t →
      J t x < u t x →
      (fun t x v => (d * a t / k - A t + a t / k * (d * a t / k - A t) * x ^ 2 -
          as t * x ^ 2 / (2 * k) + ε t) * v) t x (u t x) -
        (fun t x v => (d * a t / k - A t + a t / k * (d * a t / k - A t) * x ^ 2 -
          as t * x ^ 2 / (2 * k) + ε t) * v) t x (J t x) ≤ 0 * (u t x - J t x) := by
    intro u t ht' x hx1 hx2 hlt
    have hV' := hV t ht' x ⟨hx1, hx2⟩
    have ha' := ha0 t (Ioc_subset_Icc_self ht')
    have : d * a t / k - A t + a t / k * (d * a t / k - A t) * x ^ 2 - as t * x ^ 2 / (2 * k) +
        ε t ≤ 0 := by nlinarith
    simp only [zero_mul]
    nlinarith
  have hJc : ContinuousOn (Function.uncurry J) {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ 0 ≤ p.2 ∧ p.2 ≤ ζ p.1} :=
    (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul hGc).neg.comp
      continuous_fst))).continuousOn
  have hcmp := fun (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) =>
    semilinear_comparison_interval (t₀ := t₀) (t₁ := t₁) (L := 0) (D := d) (B := Bb * Zb)
      (ℓ := fun _ => 0) (r := ζ) continuous_const hζc
      (w₁ := fun s x => sgn * j s x) (w₂ := J) (d := fun _ _ => d)
      (b := fun t x => -((2 * d * a t / k - A t) * x))
      (f := fun t x v => (d * a t / k - A t + a t / k * (d * a t / k - A t) * x ^ 2 -
          as t * x ^ 2 / (2 * k) + ε t) * v)
      ((continuous_const.mul hjc).continuousOn) hJc
      (fun t _ x _ _ => (hjt t x).const_mul sgn)
      (fun t _ x _ _ => by simp only [hJ]; exact (hJd t).differentiableAt)
      (fun t _ x _ _ => (hjx t x).const_mul sgn)
      (fun t _ x _ _ => differentiableAt_const _)
      (fun t _ x _ _ => by
        have : deriv (fun y => sgn * j t y) = fun y => sgn * deriv (j t) y :=
          funext fun y => deriv_const_mul sgn (hjx t y)
        rw [this]; exact (hjxx t x).const_mul sgn)
      (fun t _ x _ _ => by simp only [hJ, deriv_const']; exact differentiableAt_const _)
      hdD hbB
      (fun t ht' x hx1 hx2 => by
        have hderx : deriv (fun y => sgn * j t y) = fun y => sgn * deriv (j t) y :=
          funext fun y => deriv_const_mul sgn (hjx t y)
        have heq := cold_weighted_field_equation hk hwx hwxx ha t x (hpde t ht' x ⟨hx1, hx2⟩)
          (hws t x)
        rw [deriv_const_mul sgn (hjt t x), hderx, deriv_const_mul sgn (hjxx t x)]
        beta_reduce
        simp only [hj] at heq ⊢
        exact le_of_eq (by linear_combination sgn * heq))
      hsupJ (hlip (fun s x => sgn * j s x))
      (fun x hx1 hx2 => by
        have h := hinit x ⟨hx1, hx2⟩
        simp only [hJ, hG, intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero,
          mul_one]
        rcases hsgn with h1 | h1 <;> rw [h1] <;> simp only [hj] <;>
          linarith [le_abs_self (coldWeight a k t₀ x * w t₀ x),
            neg_abs_le (coldWeight a k t₀ x * w t₀ x)])
      (fun t ht' _ => by
        simp only [hj, hJ, hb0 t ht', mul_zero]
        exact hJ0 t)
      (fun t ht' _ => by
        simp only [hj, hJ, hbζ t ht', mul_zero]
        exact hJ0 t)
  intro s hs x hx
  have h1 := hcmp 1 (Or.inl rfl) s hs x hx.1 hx.2
  have h2 := hcmp (-1) (Or.inr rfl) s hs x hx.1 hx.2
  simp only [hj, hJ, one_mul, neg_one_mul] at h1 h2
  rw [hG s] at h1 h2
  rw [abs_le]
  constructor <;> linarith

end Sup

end ThermoBlowup
