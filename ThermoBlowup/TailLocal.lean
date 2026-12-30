/-
# Lemma `directv4:tail-growth`, complete: the local estimate, the preliminary bound, the
# derivative bounds and the flux limits

The value bounds of Lemma `directv4:tail-growth` are proved in `TailGrowth.lean` from a
preliminary bound `|u| + |v| ≤ C(1 + x)e^{ax²/4}`. Here the rest of the lemma is proved:

* `local_estimate`: the elementary local estimate (`directv4:tail-local-estimate`) for a pair
  `Y = (y₁, y₂)` with `|Y''| ≤ K(|Y| + |Y'|) + h` on `[-1, 1]`:
  `|Y(0)| + |Y'(0)| ≤ 256(K + 1)²(∫_{-1}^1|Y| + h)`. On `[-δ, δ]`, `δ = 1/(8(K + 1))`, the sup `S`
  of `|Y| + |Y'|` is at most `(4/3)(|Y(0)| + |Y'(0)| + 2δh)` (mean value bounds), `Y` is within
  `(KS + h)t²` of its tangent line, and `∫_{-δ}^δ|α + βt| ≥ δ|α| + δ²|β|/2`.
* `tail_prelim`: the preliminary bound `(directv4:tail-preliminary)` from `(u, v) ∈ L²(m)`: the
  local estimate on the windows `t ↦ (u, v)(x + t/x)` (whose coefficients are bounded after
  division by `x²`), and `x∫_{x-1/x}^{x+1/x}(|u| + |v|) ≤ (1 + x)e^{ax²/4}(‖(u, v)‖² + e^{3a/2})`
  (`window_L2`, by `p ≤ (rp² + 1/r)/2` with `r = e^{ax²/4}m`).
* `tail_growth_full`: the conclusion `(directv4:tail-conclusion)`: the value bounds
  (`tail_growth_values`), `|u'| ≤ Cx^{-1/2}` by the scalar local estimate with the forcing
  `L²Ev = O(x^{-7/2})`, `|v'| ≤ Cx^{-1/2}` from `mv' = -∫_x^∞ m((λ - LEf)v + (Ef)u)`
  (`tail_flux_deriv_bound`, with `∫_x^∞ te^{-at²/2} = e^{-ax²/2}/a`), and the flux limits
  `(directv4:tail-flux-limits)`: `mv' → 0` and `m_ν(hu)' = m(u' + a(L - 1)xu) → 0`
  (`fuel_flux_identity`).
-/
import ThermoBlowup.TailGrowth

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `∫_{-δ}^δ |α + βt| dt ≥ δ|α| + (δ²/2)|β|`. -/
lemma abs_linear_integral {δ : ℝ} (hδ : 0 < δ) (α β : ℝ) :
    δ * |α| + δ ^ 2 / 2 * |β| ≤ ∫ t in (-δ)..δ, |α + β * t| := by
  have hc : Continuous (fun t : ℝ => α + β * t) := by fun_prop
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => α + β * t) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hIa : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => |α + β * t|) volume a b :=
    fun a b => hc.abs.intervalIntegrable a b
  have hval : ∀ a b : ℝ, ∫ t in a..b, (α + β * t) = (b - a) * α + β * ((b ^ 2 - a ^ 2) / 2) := by
    intro a b
    have e : ∫ t in a..b, (α + β * t) = (∫ t in a..b, α) + ∫ t in a..b, β * t :=
      intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable a b)
    rw [e, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
  have h1 : 2 * δ * |α| ≤ ∫ t in (-δ)..δ, |α + β * t| := by
    have := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun t : ℝ => α + β * t) (by linarith : -δ ≤ δ)
    rw [hval] at this
    have e : (δ - -δ) * α + β * ((δ ^ 2 - (-δ) ^ 2) / 2) = 2 * δ * α := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * δ)] at this
    exact this
  have h2 : δ ^ 2 * |β| ≤ ∫ t in (-δ)..δ, |α + β * t| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hIa (-δ) 0) (hIa 0 δ)]
    have a1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun t : ℝ => α + β * t) (by linarith : -δ ≤ 0)
    have a2 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun t : ℝ => α + β * t) (by linarith : (0 : ℝ) ≤ δ)
    rw [hval] at a1 a2
    have e1 : (0 - -δ) * α + β * ((0 ^ 2 - (-δ) ^ 2) / 2) = δ * α - β * δ ^ 2 / 2 := by ring
    have e2 : (δ - 0) * α + β * ((δ ^ 2 - 0 ^ 2) / 2) = δ * α + β * δ ^ 2 / 2 := by ring
    rw [e1] at a1
    rw [e2] at a2
    have e3 : δ ^ 2 * |β| = |(δ * α + β * δ ^ 2 / 2) - (δ * α - β * δ ^ 2 / 2)| := by
      rw [show (δ * α + β * δ ^ 2 / 2) - (δ * α - β * δ ^ 2 / 2) = δ ^ 2 * β by ring, abs_mul,
        abs_of_nonneg (sq_nonneg δ)]
    rw [e3]
    exact (abs_sub _ _).trans (by linarith)
  linarith

/-- The mean value bound on a segment. -/
lemma seg_bound {f f' : ℝ → ℝ} {a b C : ℝ} (hf : ∀ s ∈ uIcc a b, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ uIcc a b, |f' s| ≤ C) : |f b - f a| ≤ C * |b - a| := by
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hf s hs).hasDerivWithinAt) (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

set_option maxHeartbeats 4000000 in
/-- **The local estimate `(directv4:tail-local-estimate)`** for a pair `Y = (y₁, y₂)` with
`|Y''| ≤ K(|Y| + |Y'|) + h` on `[-1, 1]`: `|Y(0)| + |Y'(0)| ≤ 256(K + 1)²(∫_{-1}^1|Y| + h)`. -/
theorem local_estimate {y₁ y₂ d₁ d₂ e₁ e₂ : ℝ → ℝ} {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hy₁ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt y₁ (d₁ t) t)
    (hy₂ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt y₂ (d₂ t) t)
    (hd₁ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt d₁ (e₁ t) t)
    (hd₂ : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt d₂ (e₂ t) t)
    (he : ∀ t ∈ Icc (-1 : ℝ) 1, |e₁ t| + |e₂ t| ≤ K * (|y₁ t| + |y₂ t| + |d₁ t| + |d₂ t|) + h) :
    |y₁ 0| + |y₂ 0| + |d₁ 0| + |d₂ 0| ≤
      256 * (K + 1) ^ 2 * ((∫ t in (-1 : ℝ)..1, (|y₁ t| + |y₂ t|)) + h) := by
  have hK1 : 0 < K + 1 := by linarith
  set δ := 1 / (8 * (K + 1)) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδK : δ * (K + 1) = 1 / 8 := by rw [hδdef]; field_simp
  have hδ1 : δ ≤ 1 / 8 := by
    have : δ * 1 ≤ δ * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    linarith
  have hsub : Icc (-δ) δ ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  have c1 : ContinuousOn y₁ (Icc (-1 : ℝ) 1) := fun t ht =>
    (hy₁ t ht).continuousAt.continuousWithinAt
  have c2 : ContinuousOn y₂ (Icc (-1 : ℝ) 1) := fun t ht =>
    (hy₂ t ht).continuousAt.continuousWithinAt
  have c3 : ContinuousOn d₁ (Icc (-1 : ℝ) 1) := fun t ht =>
    (hd₁ t ht).continuousAt.continuousWithinAt
  have c4 : ContinuousOn d₂ (Icc (-1 : ℝ) 1) := fun t ht =>
    (hd₂ t ht).continuousAt.continuousWithinAt
  set Z : ℝ → ℝ := fun t => |y₁ t| + |y₂ t| + |d₁ t| + |d₂ t| with hZ
  have hZc : ContinuousOn Z (Icc (-δ) δ) :=
    (((c1.abs.add c2.abs).add c3.abs).add c4.abs).mono hsub
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hZc
  set S := Z t₀ with hS
  have hZS : ∀ t ∈ Icc (-δ) δ, Z t ≤ S := fun t ht => hmax ht
  have hS0 : 0 ≤ S := by
    simp only [hS, hZ]; positivity
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hseg : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ uIcc 0 t, s ∈ Icc (-δ) δ ∧ |s| ≤ |t| := by
    intro t ht s hs
    have h1 := Set.abs_sub_left_of_mem_uIcc hs
    simp only [sub_zero] at h1
    have h2 : |t| ≤ δ := abs_le.mpr ⟨ht.1, ht.2⟩
    exact ⟨⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩, h1⟩
  have heS : ∀ t ∈ Icc (-δ) δ, |e₁ t| ≤ K * S + h ∧ |e₂ t| ≤ K * S + h := by
    intro t ht
    have h1 := he t (hsub ht)
    have h3 := mul_le_mul_of_nonneg_left (hZS t ht) hK
    simp only [hZ] at h3
    constructor <;> linarith [abs_nonneg (e₁ t), abs_nonneg (e₂ t)]
  have hdS : ∀ t ∈ Icc (-δ) δ, |d₁ t| ≤ S ∧ |d₂ t| ≤ S := by
    intro t ht
    have h1 := hZS t ht
    simp only [hZ] at h1
    constructor <;> linarith [abs_nonneg (y₁ t), abs_nonneg (y₂ t), abs_nonneg (d₁ t),
      abs_nonneg (d₂ t)]
  -- increments from `0`
  have incr : ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ t ∈ Icc (-δ) δ, HasDerivAt f (f' t) t) →
      (∀ t ∈ Icc (-δ) δ, |f' t| ≤ C) → ∀ t ∈ Icc (-δ) δ, |f t - f 0| ≤ C * |t| := by
    intro f f' C hf hb t ht
    have := seg_bound (f := f) (f' := f') (a := 0) (b := t) (C := C)
      (fun s hs => hf s (hseg t ht s hs).1) (fun s hs => hb s (hseg t ht s hs).1)
    simpa using this
  have iy1 := incr y₁ d₁ S (fun t ht => hy₁ t (hsub ht)) (fun t ht => (hdS t ht).1)
  have iy2 := incr y₂ d₂ S (fun t ht => hy₂ t (hsub ht)) (fun t ht => (hdS t ht).2)
  have id1 := incr d₁ e₁ (K * S + h) (fun t ht => hd₁ t (hsub ht)) (fun t ht => (heS t ht).1)
  have id2 := incr d₂ e₂ (K * S + h) (fun t ht => hd₂ t (hsub ht)) (fun t ht => (heS t ht).2)
  -- the sup bound `S ≤ (4/3)(Z(0) + 2δh)`
  set Z0 := |y₁ 0| + |y₂ 0| + |d₁ 0| + |d₂ 0| with hZ0
  have hSb : S ≤ 4 / 3 * (Z0 + 2 * δ * h) := by
    have ht0 : |t₀| ≤ δ := abs_le.mpr ⟨ht₀.1, ht₀.2⟩
    have a1 := iy1 t₀ ht₀
    have a2 := iy2 t₀ ht₀
    have a3 := id1 t₀ ht₀
    have a4 := id2 t₀ ht₀
    have b1 := abs_sub_abs_le_abs_sub (y₁ t₀) (y₁ 0)
    have b2 := abs_sub_abs_le_abs_sub (y₂ t₀) (y₂ 0)
    have b3 := abs_sub_abs_le_abs_sub (d₁ t₀) (d₁ 0)
    have b4 := abs_sub_abs_le_abs_sub (d₂ t₀) (d₂ 0)
    have hSt : S ≤ Z0 + |t₀| * (2 * S + 2 * (K * S + h)) := by
      simp only [hS, hZ, hZ0]
      simp only [hS, hZ] at a1 a2 a3 a4
      nlinarith
    have hm : |t₀| * (2 * S + 2 * (K * S + h)) ≤ δ * (2 * S + 2 * (K * S + h)) :=
      mul_le_mul_of_nonneg_right ht0 (by positivity)
    have e : δ * (2 * S + 2 * (K * S + h)) = S / 4 + 2 * δ * h := by
      calc δ * (2 * S + 2 * (K * S + h)) = 2 * (δ * (K + 1)) * S + 2 * δ * h := by ring
        _ = S / 4 + 2 * δ * h := by rw [hδK]; ring
    linarith
  -- the tangent line approximation
  have tay : ∀ (y d e : ℝ → ℝ), (∀ t ∈ Icc (-δ) δ, HasDerivAt y (d t) t) →
      (∀ t ∈ Icc (-δ) δ, |d t - d 0| ≤ (K * S + h) * |t|) →
      ∀ t ∈ Icc (-δ) δ, |y t - (y 0 + d 0 * t)| ≤ (K * S + h) * t ^ 2 := by
    intro y d e hy hdd t ht
    have hder : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => y s - d 0 * s) (d s - d 0) s := by
      intro s hs
      have := (hy s (hseg t ht s hs).1).fun_sub ((hasDerivAt_id' s).const_mul (d 0))
      simpa using this
    have hb : ∀ s ∈ uIcc 0 t, |d s - d 0| ≤ (K * S + h) * |t| := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := hseg t ht s hs
      exact (hdd s hs1).trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
    have := seg_bound hder hb
    have e : y t - d 0 * t - (y 0 - d 0 * 0) = y t - (y 0 + d 0 * t) := by ring
    rw [e, sub_zero, mul_assoc, abs_mul_abs_self, ← sq] at this
    exact this
  have tay1 := tay y₁ d₁ e₁ (fun t ht => hy₁ t (hsub ht)) id1
  have tay2 := tay y₂ d₂ e₂ (fun t ht => hy₂ t (hsub ht)) id2
  -- the integral lower bound on `[-δ, δ]`
  have hI1 : IntervalIntegrable (fun t => |y₁ t|) volume (-δ) δ :=
    (c1.abs.mono hsub).intervalIntegrable_of_Icc (by linarith)
  have hI2 : IntervalIntegrable (fun t => |y₂ t|) volume (-δ) δ :=
    (c2.abs.mono hsub).intervalIntegrable_of_Icc (by linarith)
  have lowb : ∀ (y d : ℝ → ℝ), IntervalIntegrable (fun t => |y t|) volume (-δ) δ →
      (∀ t ∈ Icc (-δ) δ, |y t - (y 0 + d 0 * t)| ≤ (K * S + h) * t ^ 2) →
      δ * |y 0| + δ ^ 2 / 2 * |d 0| - 2 * δ ^ 3 / 3 * (K * S + h) ≤
        ∫ t in (-δ)..δ, |y t| := by
    intro y d hIy hty
    have hl := abs_linear_integral hδ0 (y 0) (d 0)
    have hc : Continuous (fun t : ℝ => |y 0 + d 0 * t| - (K * S + h) * t ^ 2) := by fun_prop
    have hmono : ∫ t in (-δ)..δ, (|y 0 + d 0 * t| - (K * S + h) * t ^ 2) ≤
        ∫ t in (-δ)..δ, |y t| := by
      apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _) hIy
      intro t ht
      have h1 := hty t ht
      have h2 := abs_sub_abs_le_abs_sub (y 0 + d 0 * t) (y t)
      rw [abs_sub_comm (y 0 + d 0 * t) (y t)] at h2
      linarith
    have hsplit : ∫ t in (-δ)..δ, (|y 0 + d 0 * t| - (K * S + h) * t ^ 2) =
        (∫ t in (-δ)..δ, |y 0 + d 0 * t|) - (K * S + h) * (2 * δ ^ 3 / 3) := by
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ =>
          |y 0 + d 0 * t|).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => (K * S + h) * t ^ 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow]
      ring
    linarith
  have l1 := lowb y₁ d₁ hI1 tay1
  have l2 := lowb y₂ d₂ hI2 tay2
  -- from `[-δ, δ]` to `[-1, 1]`
  have hI : IntervalIntegrable (fun t => |y₁ t| + |y₂ t|) volume (-1) 1 :=
    (c1.abs.add c2.abs).intervalIntegrable_of_Icc (by norm_num)
  have hsubint : ∫ t in (-δ)..δ, (|y₁ t| + |y₂ t|) ≤ ∫ t in (-1 : ℝ)..1, (|y₁ t| + |y₂ t|) :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun t => by positivity) hI
  rw [intervalIntegral.integral_add hI1 hI2] at hsubint
  set I := ∫ t in (-1 : ℝ)..1, (|y₁ t| + |y₂ t|) with hIdef
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
  -- the arithmetic
  have F3 : δ ^ 2 / 2 * (|y₁ 0| + |y₂ 0|) ≤ δ * (|y₁ 0| + |y₂ 0|) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hδK' : δ * K ≤ 1 / 8 := by nlinarith
  have F4 : 4 * δ ^ 3 / 3 * (K * S) ≤ 4 * δ ^ 3 / 3 * (K * (4 / 3 * (Z0 + 2 * δ * h))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSb hK) (by positivity)
  have F5a : δ ^ 3 * K * Z0 ≤ δ ^ 2 / 8 * Z0 := by
    have hZ00 : 0 ≤ Z0 := by positivity
    have := mul_le_mul_of_nonneg_left hδK' (sq_nonneg δ)
    have e : δ ^ 3 * K = δ ^ 2 * (δ * K) := by ring
    nlinarith
  have F5b : δ ^ 4 * K * h ≤ δ ^ 3 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hδK' (by positivity : (0 : ℝ) ≤ δ ^ 3)
    have e : δ ^ 4 * K = δ ^ 3 * (δ * K) := by ring
    nlinarith
  have key : 5 / 18 * δ ^ 2 * Z0 ≤ I + 16 / 9 * δ ^ 3 * h := by
    simp only [hZ0] at F4 F5a ⊢
    nlinarith
  have hsq : δ ^ 2 * (64 * (K + 1) ^ 2) = 1 := by
    calc δ ^ 2 * (64 * (K + 1) ^ 2) = 64 * (δ * (K + 1)) ^ 2 := by ring
      _ = 1 := by rw [hδK]; norm_num
  have hkey := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 64 * (K + 1) ^ 2)
  have e1 : 64 * (K + 1) ^ 2 * (5 / 18 * δ ^ 2 * Z0) = 5 / 18 * Z0 := by
    rw [show 64 * (K + 1) ^ 2 * (5 / 18 * δ ^ 2 * Z0) = 5 / 18 * Z0 * (δ ^ 2 * (64 * (K + 1) ^ 2))
      by ring, hsq, mul_one]
  have e2 : 64 * (K + 1) ^ 2 * (I + 16 / 9 * δ ^ 3 * h) =
      64 * (K + 1) ^ 2 * I + 16 / 9 * δ * h := by
    rw [show 64 * (K + 1) ^ 2 * (I + 16 / 9 * δ ^ 3 * h) =
      64 * (K + 1) ^ 2 * I + 16 / 9 * δ * h * (δ ^ 2 * (64 * (K + 1) ^ 2)) by ring, hsq, mul_one]
  rw [e1, e2] at hkey
  have hKK : 1 ≤ (K + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hhK : h ≤ (K + 1) ^ 2 * h := le_mul_of_one_le_left hh hKK
  have hδh : δ * h ≤ h / 8 := by nlinarith
  have hKI : 0 ≤ (K + 1) ^ 2 * I := by positivity
  nlinarith

/-- The window `t ↦ f(t/x + x)`, `t ∈ [-1, 1]`, of a differentiable function. -/
lemma window_deriv {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), HasDerivAt f (f' s) s) :
    ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => f (t / x + x)) (f' (t / x + x) / x) t := by
  intro t ht
  have hs : t / x + x ∈ Icc (x - 1 / x) (x + 1 / x) := by
    constructor
    · have : -1 / x ≤ t / x := div_le_div_of_nonneg_right ht.1 hx.le
      have e : -1 / x = -(1 / x) := by ring
      linarith
    · have : t / x ≤ 1 / x := div_le_div_of_nonneg_right ht.2 hx.le
      linarith
  have hlin : HasDerivAt (fun t : ℝ => t / x + x) (1 / x) t := by
    have := ((hasDerivAt_id' t).div_const x).add_const x
    simpa using this
  have := (hf _ hs).comp t hlin
  refine this.congr_deriv ?_
  ring

/-- `p ≤ (rp² + 1/r)/2` for `r > 0`. -/
lemma amgm_le {p r : ℝ} (hr : 0 < r) : p ≤ (r * p ^ 2 + 1 / r) / 2 := by
  have h := sq_nonneg (r * p - 1)
  have e : r * p ^ 2 + 1 / r - 2 * p = (r * p - 1) ^ 2 / r := by field_simp; ring
  have : 0 ≤ (r * p - 1) ^ 2 / r := div_nonneg h hr.le
  linarith

set_option maxHeartbeats 8000000 in
/-- **The window integral against `L²(m)`**: for `x ≥ 2`,
`x∫_{x-1/x}^{x+1/x}(|u| + |v|) ≤ (1 + x)e^{ax²/4}(N + e^{3a/2})` with `N = ∫_0^∞(u² + v²)m`. -/
lemma window_L2 {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (huc : ContinuousOn u (Icc (x - 1 / x) (x + 1 / x)))
    (hvc : ContinuousOn v (Icc (x - 1 / x) (x + 1 / x)))
    (hL2 : IntegrableOn (fun s => (u s ^ 2 + v s ^ 2) * gw a s) (Ioi 0)) :
    x * ∫ s in (x - 1 / x)..(x + 1 / x), (|u s| + |v s|) ≤
      (1 + x) * expSq (a / 4) x *
        ((∫ s in Ioi 0, (u s ^ 2 + v s ^ 2) * gw a s) + exp (3 * a / 2)) := by
  have hx0 : 0 < x := by linarith
  set N := ∫ s in Ioi 0, (u s ^ 2 + v s ^ 2) * gw a s with hN
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Ioi fun s _ => by
    have := gw_pos a s; positivity
  have h1x : 1 / x ≤ 1 / 2 := by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have hlo : 0 < x - 1 / x := by linarith
  have hab : x - 1 / x ≤ x + 1 / x := by have : 0 < 1 / x := by positivity
                                         linarith
  set lam := expSq (a / 4) x with hlam
  have hlam0 : 0 < lam := expSq_pos _ _
  -- the pointwise AM-GM bound
  set g : ℝ → ℝ := fun s => lam * ((u s ^ 2 + v s ^ 2) * gw a s) + 1 / (2 * lam * gw a s)
    with hg
  have hpt : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), |u s| + |v s| ≤ g s := by
    intro s _
    have hr : 0 < lam * gw a s := mul_pos hlam0 (gw_pos a s)
    have h1 := amgm_le (p := |u s| + |v s|) hr
    have h2 : (|u s| + |v s|) ^ 2 ≤ 2 * (u s ^ 2 + v s ^ 2) := by
      have := sq_nonneg (|u s| - |v s|)
      rw [← sq_abs (u s), ← sq_abs (v s)]; nlinarith
    have h3 : lam * gw a s * (|u s| + |v s|) ^ 2 ≤ lam * gw a s * (2 * (u s ^ 2 + v s ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 hr.le
    have e : 1 / (lam * gw a s) / 2 = 1 / (2 * lam * gw a s) := by field_simp
    simp only [hg]
    nlinarith
  have hgc : ContinuousOn g (Icc (x - 1 / x) (x + 1 / x)) := by
    have hgw : Continuous (gw a) := continuous_gw a
    have hgw0 : ∀ s, gw a s ≠ 0 := fun s => (gw_pos a s).ne'
    simp only [hg]
    apply ContinuousOn.add
    · exact continuousOn_const.mul (((huc.pow 2).add (hvc.pow 2)).mul hgw.continuousOn)
    · apply ContinuousOn.div continuousOn_const (continuousOn_const.mul hgw.continuousOn)
      intro s _; exact mul_ne_zero (mul_ne_zero two_ne_zero hlam0.ne') (hgw0 s)
  have hIuv : IntervalIntegrable (fun s => |u s| + |v s|) volume (x - 1 / x) (x + 1 / x) :=
    (huc.abs.add hvc.abs).intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on hab hIuv (hgc.intervalIntegrable_of_Icc hab) hpt
  -- the two pieces of `∫g`
  have hI1 : IntervalIntegrable (fun s => lam * ((u s ^ 2 + v s ^ 2) * gw a s)) volume
      (x - 1 / x) (x + 1 / x) :=
    (continuousOn_const.mul (((huc.pow 2).add (hvc.pow 2)).mul
      (continuous_gw a).continuousOn)).intervalIntegrable_of_Icc hab
  have hI2c : ContinuousOn (fun s => 1 / (2 * lam * gw a s)) (Icc (x - 1 / x) (x + 1 / x)) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuous_gw a).continuousOn)
    intro s _; exact mul_ne_zero (mul_ne_zero two_ne_zero hlam0.ne') (gw_pos a s).ne'
  have hsplit : ∫ s in (x - 1 / x)..(x + 1 / x), g s =
      lam * (∫ s in (x - 1 / x)..(x + 1 / x), (u s ^ 2 + v s ^ 2) * gw a s) +
        ∫ s in (x - 1 / x)..(x + 1 / x), 1 / (2 * lam * gw a s) := by
    simp only [hg]
    rw [intervalIntegral.integral_add hI1 (hI2c.intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_const_mul]
  have hmass : ∫ s in (x - 1 / x)..(x + 1 / x), (u s ^ 2 + v s ^ 2) * gw a s ≤ N := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hL2
      (Eventually.of_forall fun s => by have := gw_pos a s; positivity)
      (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hlo.le)))
  have hcst : ∫ s in (x - 1 / x)..(x + 1 / x), 1 / (2 * lam * gw a s) ≤
      (2 / x) * (exp (a * (x + 1 / x) ^ 2 / 2) / (2 * lam)) := by
    have hb : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), 1 / (2 * lam * gw a s) ≤
        exp (a * (x + 1 / x) ^ 2 / 2) / (2 * lam) := by
      intro s hs
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hgs : gw a (x + 1 / x) ≤ gw a s := by
        unfold gw; apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs.2 2) ha.le
        linarith
      have hinv : 1 / gw a s ≤ exp (a * (x + 1 / x) ^ 2 / 2) := by
        have e : exp (a * (x + 1 / x) ^ 2 / 2) = 1 / gw a (x + 1 / x) := by
          rw [eq_div_iff (gw_pos a _).ne']; unfold gw
          rw [← Real.exp_add, show a * (x + 1 / x) ^ 2 / 2 + -(a * (x + 1 / x) ^ 2) / 2 = 0 by ring,
            Real.exp_zero]
        rw [e]; exact one_div_le_one_div_of_le (gw_pos a _) hgs
      rw [show 1 / (2 * lam * gw a s) = (1 / gw a s) / (2 * lam) by field_simp]
      exact div_le_div_of_nonneg_right hinv (by positivity)
    have := intervalIntegral.integral_mono_on
      (μ := volume) (g := fun _ => exp (a * (x + 1 / x) ^ 2 / 2) / (2 * lam)) hab
      (hI2c.intervalIntegrable_of_Icc hab) (continuous_const.intervalIntegrable _ _) hb
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : x + 1 / x - (x - 1 / x) = 2 / x := by ring
    rwa [e] at this
  -- the exponent `(x + 1/x)² ≤ x² + 3`
  have hsqx : (x + 1 / x) ^ 2 ≤ x ^ 2 + 3 := by
    have e : (x + 1 / x) ^ 2 = x ^ 2 + 2 + (1 / x) ^ 2 := by field_simp; ring
    have : (1 / x) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hexp : exp (a * (x + 1 / x) ^ 2 / 2) / lam ≤ exp (3 * a / 2) * lam := by
    rw [div_le_iff₀ hlam0, hlam]
    unfold expSq
    rw [← Real.exp_add, ← Real.exp_add]
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsqx ha.le
    nlinarith
  -- assembly
  have hint : ∫ s in (x - 1 / x)..(x + 1 / x), (|u s| + |v s|) ≤
      lam * N + 1 / x * (exp (3 * a / 2) * lam) := by
    have h3 : (2 / x) * (exp (a * (x + 1 / x) ^ 2 / 2) / (2 * lam)) =
        1 / x * (exp (a * (x + 1 / x) ^ 2 / 2) / lam) := by field_simp
    have h4 : 1 / x * (exp (a * (x + 1 / x) ^ 2 / 2) / lam) ≤ 1 / x * (exp (3 * a / 2) * lam) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    have h5 := mul_le_mul_of_nonneg_left hmass hlam0.le
    linarith
  calc x * ∫ s in (x - 1 / x)..(x + 1 / x), (|u s| + |v s|)
      ≤ x * (lam * N + 1 / x * (exp (3 * a / 2) * lam)) :=
        mul_le_mul_of_nonneg_left hint hx0.le
    _ = lam * (x * N + exp (3 * a / 2)) := by field_simp
    _ ≤ lam * ((1 + x) * N + (1 + x) * exp (3 * a / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hlam0.le
        have h1 : x * N ≤ (1 + x) * N := mul_le_mul_of_nonneg_right (by linarith) hN0
        have h2 : exp (3 * a / 2) ≤ (1 + x) * exp (3 * a / 2) :=
          le_mul_of_one_le_left (exp_pos _).le (by linarith)
        linarith
    _ = (1 + x) * lam * (N + exp (3 * a / 2)) := by ring

set_option maxHeartbeats 40000000 in
/-- **The preliminary bound `(directv4:tail-preliminary)`**: for a solution `(u, v) ∈ L²(m)` of the
tail system, `|u| + |v| ≤ C(1 + x)e^{ax²/4}` on `[1, ∞)` (local estimate on the windows
`[x - 1/x, x + 1/x]`, `x ≥ 2`, and compactness on `[1, 2]`). -/
theorem tail_prelim {a L lam μ CE CF : ℝ} {E Ef u v : ℝ → ℝ} {U : Set ℝ}
    (ha : 0 < a) (hL : 1 < L) (hIU : Ici 1 ⊆ U)
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x) (hu2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x) (hv2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv v) x)
    (hE0 : ∀ x ≥ 1, 0 ≤ E x) (hEf0 : ∀ x ≥ 1, 0 ≤ Ef x)
    (hE : ∀ x ≥ 1, E x * (1 + x) ^ 2 ≤ CE) (hEf : ∀ x ≥ 1, Ef x * (1 + x) ≤ CF)
    (hequ : ∀ x ≥ 1, deriv (deriv u) x + (L - 2) * a * x * deriv u x -
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * E x) * u x +
      L ^ 2 * E x * v x = 0)
    (heqv : ∀ x ≥ 1, deriv (deriv v) x - a * x * deriv v x - (lam - L * Ef x) * v x -
      Ef x * u x = 0)
    (hL2 : IntegrableOn (fun s => (u s ^ 2 + v s ^ 2) * gw a s) (Ioi 0)) :
    ∃ Cp, ∀ x ≥ 1, |u x| + |v x| ≤ Cp * (1 + x) * expSq (a / 4) x := by
  have hCE0 : 0 ≤ CE := le_trans (mul_nonneg (hE0 1 le_rfl) (by positivity)) (hE 1 le_rfl)
  have hCF0 : 0 ≤ CF := le_trans (mul_nonneg (hEf0 1 le_rfl) (by positivity)) (hEf 1 le_rfl)
  have hEb : ∀ s ≥ 1, E s ≤ CE := fun s hs => by
    have h1 : 1 ≤ (1 + s) ^ 2 := one_le_pow₀ (by linarith)
    have := mul_le_mul_of_nonneg_left h1 (hE0 s hs)
    linarith [hE s hs]
  have hEfb : ∀ s ≥ 1, Ef s ≤ CF := fun s hs => by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + s) (hEf0 s hs)
    linarith [hEf s hs]
  set KA := 4 * a ^ 2 * (L - 1) + a * (L - 1) + L * |lam - μ| + L * CE with hKA
  set K := 2 * |L - 2| * a + 2 * a + KA + L ^ 2 * CE + |lam| + L * CF + CF with hK
  have hKA0 : 0 ≤ KA := by
    have : 0 ≤ L - 1 := by linarith
    positivity
  have hK0 : 0 ≤ K := by
    have : 0 ≤ L - 1 := by linarith
    positivity
  set N := ∫ s in Ioi 0, (u s ^ 2 + v s ^ 2) * gw a s with hN
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Ioi fun s _ => by
    have := gw_pos a s; positivity
  -- the bound for `x ≥ 2`
  have hbig : ∀ x ≥ 2, |u x| + |v x| ≤
      256 * (K + 1) ^ 2 * (N + exp (3 * a / 2)) * (1 + x) * expSq (a / 4) x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1x : 1 / x ≤ 1 / 2 := by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
    have hwin : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), 1 ≤ s ∧ s ≤ 2 * x := by
      intro s hs
      constructor
      · linarith [hs.1]
      · linarith [hs.2]
    have hdu : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), HasDerivAt u (deriv u s) s := fun s hs =>
      (hu1 s (hIU (hwin s hs).1)).hasDerivAt
    have hdu' : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), HasDerivAt (deriv u) (deriv (deriv u) s) s :=
      fun s hs => (hu2 s (hIU (hwin s hs).1)).hasDerivAt
    have hdv : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), HasDerivAt v (deriv v s) s := fun s hs =>
      (hv1 s (hIU (hwin s hs).1)).hasDerivAt
    have hdv' : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), HasDerivAt (deriv v) (deriv (deriv v) s) s :=
      fun s hs => (hv2 s (hIU (hwin s hs).1)).hasDerivAt
    have w1 := window_deriv hx0 hdu
    have w2 := window_deriv hx0 hdv
    have w3 : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => deriv u (t / x + x) / x)
        (deriv (deriv u) (t / x + x) / x / x) t := fun t ht =>
      (window_deriv hx0 hdu' t ht).div_const x
    have w4 : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => deriv v (t / x + x) / x)
        (deriv (deriv v) (t / x + x) / x / x) t := fun t ht =>
      (window_deriv hx0 hdv' t ht).div_const x
    have hst : ∀ t ∈ Icc (-1 : ℝ) 1, t / x + x ∈ Icc (x - 1 / x) (x + 1 / x) := by
      intro t ht
      constructor
      · have : -1 / x ≤ t / x := div_le_div_of_nonneg_right ht.1 hx0.le
        have e : -1 / x = -(1 / x) := by ring
        linarith
      · have : t / x ≤ 1 / x := div_le_div_of_nonneg_right ht.2 hx0.le
        linarith
    have heb : ∀ t ∈ Icc (-1 : ℝ) 1,
        |deriv (deriv u) (t / x + x) / x / x| + |deriv (deriv v) (t / x + x) / x / x| ≤
          K * (|u (t / x + x)| + |v (t / x + x)| + |deriv u (t / x + x) / x| +
            |deriv v (t / x + x) / x|) + 0 := by
      intro t ht
      set s := t / x + x with hs
      obtain ⟨hs1, hs2⟩ := hwin s (hst t ht)
      have hs0 : 0 < s := by linarith
      have hqu := hequ s hs1
      have hqv := heqv s hs1
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      have hss : s ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      have hEs := hEb s hs1
      have hEs0 := hE0 s hs1
      have hEfs := hEfb s hs1
      have hEfs0 := hEf0 s hs1
      -- `|A(s)| ≤ KA x²`
      have hA : |a * (L - 1) * (a * s ^ 2 - 1) + L * (lam - μ) + L * E s| ≤ KA * x ^ 2 := by
        have h1 : |a * (L - 1) * (a * s ^ 2 - 1)| ≤ a * (L - 1) * (a * s ^ 2 + 1) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg ha.le (by linarith : (0:ℝ) ≤ L - 1))]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le (by linarith : (0:ℝ) ≤ L - 1))
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
        have h2 : |L * (lam - μ)| = L * |lam - μ| := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L)]
        have h3 : |L * E s| ≤ L * CE := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L), abs_of_nonneg hEs0]
          exact mul_le_mul_of_nonneg_left hEs (by linarith)
        have h4 := abs_add_three (a * (L - 1) * (a * s ^ 2 - 1)) (L * (lam - μ)) (L * E s)
        have h5 : a * (L - 1) * (a * s ^ 2 + 1) ≤ a * (L - 1) * (a * (4 * x ^ 2) + x ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le (by linarith : (0:ℝ) ≤ L - 1))
          nlinarith
        have h6 : L * |lam - μ| ≤ L * |lam - μ| * x ^ 2 :=
          le_mul_of_one_le_right (by have := abs_nonneg (lam - μ); nlinarith) hx2
        have h7 : L * CE ≤ L * CE * x ^ 2 :=
          le_mul_of_one_le_right (by nlinarith) hx2
        rw [hKA]
        nlinarith
      -- the two second derivatives
      set U1 := deriv u s
      set U2 := deriv (deriv u) s
      set V1 := deriv v s
      set V2 := deriv (deriv v) s
      have eU : U2 = -((L - 2) * a * s * U1) +
          (a * (L - 1) * (a * s ^ 2 - 1) + L * (lam - μ) + L * E s) * u s - L ^ 2 * E s * v s := by
        linarith
      have eV : V2 = a * s * V1 + (lam - L * Ef s) * v s + Ef s * u s := by linarith
      have hx2' : 0 < x ^ 2 := by positivity
      have hU2 : |U2| ≤ x ^ 2 * (2 * |L - 2| * a * |U1 / x| + KA * |u s| + L ^ 2 * CE * |v s|) := by
        rw [eU]
        have hU1 : |U1| = x * |U1 / x| := by
          rw [abs_div, abs_of_pos hx0]; field_simp
        have t1 : |(L - 2) * a * s * U1| ≤ x ^ 2 * (2 * |L - 2| * a * |U1 / x|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hs0, hU1]
          have : s ≤ 2 * x := hs2
          have h0 : 0 ≤ |L - 2| * a := by positivity
          have h0' : 0 ≤ |U1 / x| := abs_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h0 (mul_nonneg hx0.le h0'))]
        have t2 : |(a * (L - 1) * (a * s ^ 2 - 1) + L * (lam - μ) + L * E s) * u s| ≤
            x ^ 2 * (KA * |u s|) := by
          rw [abs_mul]
          nlinarith [mul_le_mul_of_nonneg_right hA (abs_nonneg (u s))]
        have t3 : |L ^ 2 * E s * v s| ≤ x ^ 2 * (L ^ 2 * CE * |v s|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2), abs_of_nonneg hEs0]
          have h1 : L ^ 2 * E s * |v s| ≤ L ^ 2 * CE * |v s| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEs (by positivity))
              (abs_nonneg _)
          have h2 : L ^ 2 * CE * |v s| ≤ x ^ 2 * (L ^ 2 * CE * |v s|) :=
            le_mul_of_one_le_left (by positivity) hx2
          linarith
        have := abs_add_three (-((L - 2) * a * s * U1))
          ((a * (L - 1) * (a * s ^ 2 - 1) + L * (lam - μ) + L * E s) * u s) (-(L ^ 2 * E s * v s))
        rw [abs_neg, abs_neg] at this
        rw [sub_eq_add_neg]
        nlinarith
      have hV2 : |V2| ≤ x ^ 2 * (2 * a * |V1 / x| + (|lam| + L * CF) * |v s| + CF * |u s|) := by
        rw [eV]
        have hV1 : |V1| = x * |V1 / x| := by
          rw [abs_div, abs_of_pos hx0]; field_simp
        have t1 : |a * s * V1| ≤ x ^ 2 * (2 * a * |V1 / x|) := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hs0, hV1]
          have h0' : 0 ≤ |V1 / x| := abs_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg ha.le (mul_nonneg hx0.le h0'))]
        have t2 : |(lam - L * Ef s) * v s| ≤ x ^ 2 * ((|lam| + L * CF) * |v s|) := by
          rw [abs_mul]
          have h1 : |lam - L * Ef s| ≤ |lam| + L * CF := by
            have := abs_sub lam (L * Ef s)
            rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L), abs_of_nonneg hEfs0] at this
            nlinarith
          have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (v s))
          have h3 : (|lam| + L * CF) * |v s| ≤ x ^ 2 * ((|lam| + L * CF) * |v s|) :=
            le_mul_of_one_le_left (by have := abs_nonneg lam; positivity) hx2
          linarith
        have t3 : |Ef s * u s| ≤ x ^ 2 * (CF * |u s|) := by
          rw [abs_mul, abs_of_nonneg hEfs0]
          have h1 := mul_le_mul_of_nonneg_right hEfs (abs_nonneg (u s))
          have h2 : CF * |u s| ≤ x ^ 2 * (CF * |u s|) := le_mul_of_one_le_left (by positivity) hx2
          linarith
        have := abs_add_three (a * s * V1) ((lam - L * Ef s) * v s) (Ef s * u s)
        nlinarith
      have e1 : |U2 / x / x| = |U2| / x ^ 2 := by rw [abs_div, abs_div, abs_of_pos hx0]; ring
      have e2 : |V2 / x / x| = |V2| / x ^ 2 := by rw [abs_div, abs_div, abs_of_pos hx0]; ring
      rw [e1, e2, add_zero, ← add_div, div_le_iff₀ hx2']
      have hsum := add_le_add hU2 hV2
      have hKs : 2 * |L - 2| * a * |U1 / x| + KA * |u s| + L ^ 2 * CE * |v s| +
          (2 * a * |V1 / x| + (|lam| + L * CF) * |v s| + CF * |u s|) ≤
          K * (|u s| + |v s| + |U1 / x| + |V1 / x|) := by
        rw [hK]
        have h0 := abs_nonneg (u s); have h1 := abs_nonneg (v s)
        have h2 := abs_nonneg (U1 / x); have h3 := abs_nonneg (V1 / x)
        have h4 := abs_nonneg (L - 2); have h5 := abs_nonneg lam
        nlinarith [mul_nonneg hKA0 h1, mul_nonneg hKA0 h2, mul_nonneg hKA0 h3,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2) hCE0) h0,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2) hCE0) h2,
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2) hCE0) h3,
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h4) ha.le) h0,
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h4) ha.le) h1,
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h4) ha.le) h3,
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le) h0,
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le) h1,
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le) h2,
          mul_nonneg h5 h0, mul_nonneg h5 h2, mul_nonneg h5 h3,
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L) hCF0) h0,
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L) hCF0) h2,
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L) hCF0) h3,
          mul_nonneg hCF0 h1, mul_nonneg hCF0 h2, mul_nonneg hCF0 h3]
      have := mul_le_mul_of_nonneg_left hKs hx2'.le
      nlinarith
    have hloc := local_estimate hK0 le_rfl w1 w2 w3 w4 heb
    simp only [zero_div, zero_add, add_zero] at hloc
    have hcv := intervalIntegral.integral_comp_div_add (fun s => |u s| + |v s|) hx0.ne' x
      (a := -1) (b := 1)
    rw [hcv, smul_eq_mul, show -1 / x + x = x - 1 / x by ring, add_comm (1 / x) x] at hloc
    have huc : ContinuousOn u (Icc (x - 1 / x) (x + 1 / x)) := fun s hs =>
      (hdu s hs).continuousAt.continuousWithinAt
    have hvc : ContinuousOn v (Icc (x - 1 / x) (x + 1 / x)) := fun s hs =>
      (hdv s hs).continuousAt.continuousWithinAt
    have hw := window_L2 ha hx huc hvc hL2
    have hd0 : 0 ≤ |deriv u x / x| + |deriv v x / x| := by positivity
    have hK2 : 0 ≤ 256 * (K + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hw hK2
    have e : 256 * (K + 1) ^ 2 * ((1 + x) * expSq (a / 4) x * (N + exp (3 * a / 2))) =
        256 * (K + 1) ^ 2 * (N + exp (3 * a / 2)) * (1 + x) * expSq (a / 4) x := by ring
    linarith
  -- compactness on `[1, 2]`
  have hcont : ContinuousOn (fun x => |u x| + |v x|) (Icc 1 2) := by
    have hu : ContinuousOn u (Icc 1 2) := fun x hx =>
      (hu1 x (hIU hx.1)).continuousAt.continuousWithinAt
    have hv : ContinuousOn v (Icc 1 2) := fun x hx =>
      (hv1 x (hIU hx.1)).continuousAt.continuousWithinAt
    exact hu.abs.add hv.abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max (256 * (K + 1) ^ 2 * (N + exp (3 * a / 2))) M, fun x hx => ?_⟩
  have hw0 : 1 ≤ (1 + x) * expSq (a / 4) x := by
    have h1 : 1 ≤ expSq (a / 4) x := Real.one_le_exp (by positivity)
    nlinarith
  rcases le_or_gt 2 x with h | h
  · have := hbig x h
    have h2 : 256 * (K + 1) ^ 2 * (N + exp (3 * a / 2)) ≤
        max (256 * (K + 1) ^ 2 * (N + exp (3 * a / 2))) M := le_max_left _ _
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (1 + x) * expSq (a / 4) x)
    nlinarith
  · have h1 := hM x ⟨hx, h.le⟩
    rw [Real.norm_of_nonneg (by positivity)] at h1
    have hM0 : 0 ≤ M := le_trans (by positivity) h1
    have h2 : M ≤ max (256 * (K + 1) ^ 2 * (N + exp (3 * a / 2))) M := le_max_right _ _
    have h3 : M ≤ M * ((1 + x) * expSq (a / 4) x) := le_mul_of_one_le_right hM0 hw0
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (1 + x) * expSq (a / 4) x)
    nlinarith

/-- `∫_x^∞ t e^{-at²/2} dt = e^{-ax²/2}/a`. -/
lemma integral_t_gw_Ioi {a x : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t * gw a t) (Ioi x) ∧ ∫ t in Ioi x, t * gw a t = gw a x / a := by
  have hd : ∀ t, HasDerivAt (fun t => -gw a t / a) (t * gw a t) t := by
    intro t
    have := ((hasDerivAt_gw a t).neg).div_const a
    refine this.congr_deriv ?_
    field_simp
  have hint : IntegrableOn (fun t => t * gw a t) (Ioi x) := by
    -- integrability on `ℝ` of `t e^{-at²/2}`, restricted
    have hR : Integrable (fun t : ℝ => t * gw a t) := by
      have := integrable_mul_exp_neg_mul_sq (b := a / 2) (by positivity)
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only; unfold gw; ring_nf
    exact hR.integrableOn
  have hlim : Tendsto (fun t => -gw a t / a) atTop (𝓝 0) := by
    have h := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop (by positivity : 0 < a / 2))))
    have h2 : Tendsto (fun t => gw a t) atTop (𝓝 0) := by
      refine h.congr fun t => ?_
      simp only [Function.comp]; unfold gw; ring_nf
    have := (h2.neg.div_const a)
    simpa using this
  have := integral_Ioi_of_hasDerivAt_of_tendsto (hd x).continuousAt.continuousWithinAt
    (fun t _ => hd t) hint hlim
  refine ⟨hint, ?_⟩
  rw [this]; ring

set_option maxHeartbeats 8000000 in
/-- **The derivative bound from the flux**: if `(m w)' = m g` on `(R, ∞)`, `mw → 0` and
`|g(t)| ≤ K√t`, then `|w(x)| ≤ K/(a√x)` for `x ≥ R > 0`. -/
lemma tail_flux_deriv_bound {a K R : ℝ} {g w : ℝ → ℝ} (ha : 0 < a) (hR : 0 < R) (hK : 0 ≤ K)
    (hw : ∀ t > R, HasDerivAt (fun t => gw a t * w t) (gw a t * g t) t)
    (hwc : ContinuousOn w (Ici R)) (hgc : ContinuousOn g (Ici R))
    (hg : ∀ t ≥ R, |g t| ≤ K * √t)
    (hlim : Tendsto (fun t => gw a t * w t) atTop (𝓝 0)) :
    ∀ x ≥ R, |w x| ≤ K / (a * √x) := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le hR hx
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
  obtain ⟨htI, htv⟩ := integral_t_gw_Ioi (x := x) ha
  -- integrability of `m g` on `(x, ∞)`
  have hmaj : ∀ t ∈ Ioi x, ‖gw a t * g t‖ ≤ K / √x * (t * gw a t) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hx0 ht
    have hst : √x ≤ √t := Real.sqrt_le_sqrt (le_of_lt ht)
    have h1 := hg t (le_trans hx (le_of_lt ht))
    have h2 : K * √t ≤ K / √x * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsx]
      have : √t * √x ≤ √t * √t := mul_le_mul_of_nonneg_left hst (Real.sqrt_nonneg t)
      rw [Real.mul_self_sqrt ht0.le] at this
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a t)]
    have := gw_pos a t
    nlinarith
  have hmeas : AEStronglyMeasurable (fun t => gw a t * g t) (volume.restrict (Ioi x)) :=
    ContinuousOn.aestronglyMeasurable ((continuous_gw a).continuousOn.mul
      (hgc.mono (Ioi_subset_Ici hx))) measurableSet_Ioi
  have hI : IntegrableOn (fun t => gw a t * g t) (Ioi x) := by
    refine Integrable.mono' (htI.const_mul (K / √x)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hmaj t ht
  have hcont : ContinuousWithinAt (fun t => gw a t * w t) (Ici x) x :=
    ((continuous_gw a).continuousAt.continuousWithinAt).mul
      ((hwc x hx).mono (Ici_subset_Ici.mpr hx))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t ht => hw t (lt_of_le_of_lt hx ht)) hI hlim
  have hbd : |∫ t in Ioi x, gw a t * g t| ≤ K / √x * (gw a x / a) := by
    rw [← htv, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_on hI.abs (htI.const_mul _) measurableSet_Ioi
      (fun t ht => by rw [← Real.norm_eq_abs]; exact hmaj t ht)
  rw [hFTC, zero_sub, abs_neg, abs_mul, abs_of_pos (gw_pos a x)] at hbd
  have hg0 := gw_pos a x
  rw [div_mul_div_comm, mul_comm (K) (gw a x), mul_div_assoc] at hbd
  have e : K / (√x * a) = K / (a * √x) := by rw [mul_comm]
  rw [e] at hbd
  exact le_of_mul_le_mul_left hbd hg0

/-- `x^{-3/2} = 1/(x√x)`. -/
lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) : x ^ (-(3 / 2) : ℝ) = 1 / (x * √x) := by
  rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

/-- `x^{-1/2} = 1/√x`. -/
lemma rpow_neg_half {x : ℝ} (hx : 0 < x) : x ^ (-(1 / 2) : ℝ) = 1 / √x := by
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]

/-- **The fuel flux identity** `m_ν(hu)' = m(u' + a(L - 1)xu)`, `h = m/m_ν`, `m_ν = e^{-aLx²/2}`. -/
lemma fuel_flux_identity {a L x : ℝ} {u : ℝ → ℝ} (hu : DifferentiableAt ℝ u x) :
    gw (a * L) x * deriv (fun y => gw a y / gw (a * L) y * u y) x =
      gw a x * (deriv u x + a * (L - 1) * x * u x) := by
  have e : (fun y => gw a y / gw (a * L) y * u y) =
      fun y => exp (a * (L - 1) * y ^ 2 / 2) * u y := by
    funext y
    unfold gw
    rw [← Real.exp_sub]
    congr 2
    ring
  have hd : HasDerivAt (fun y => exp (a * (L - 1) * y ^ 2 / 2) * u y)
      (a * (L - 1) * x * exp (a * (L - 1) * x ^ 2 / 2) * u x +
        exp (a * (L - 1) * x ^ 2 / 2) * deriv u x) x := by
    have h1 : HasDerivAt (fun y => exp (a * (L - 1) * y ^ 2 / 2))
        (exp (a * (L - 1) * x ^ 2 / 2) * (a * (L - 1) * x)) x := by
      have := (((hasDerivAt_pow 2 x).const_mul (a * (L - 1))).div_const 2).exp
      refine this.congr_deriv ?_
      push_cast; ring
    have := h1.fun_mul hu.hasDerivAt
    refine this.congr_deriv ?_
    ring
  rw [e, hd.deriv]
  have hm : gw (a * L) x * exp (a * (L - 1) * x ^ 2 / 2) = gw a x := by
    unfold gw; rw [← Real.exp_add]; congr 1; ring
  linear_combination (a * (L - 1) * x * u x + deriv u x) * hm

set_option maxHeartbeats 100000000 in
/-- **Lemma `directv4:tail-growth`**, complete: for a solution `(u, v) ∈ L²(m)` of the tail system
with `E ≤ C_E(1 + x)^{-2}`, `Ef ≤ C_F(1 + x)^{-1}`, `|λ| ≤ a/16`: for `x ≥ R`,
`|u| ≤ Cx^{-3/2}`, `|v| ≤ Cx^{1/2}`, `|u'| + |v'| ≤ Cx^{-1/2}`, and the flux limits
`m v' → 0`, `m(u' + a(L - 1)xu) = m_ν(hu)' → 0` (`fuel_flux_identity`). -/
theorem tail_growth_full {a L lam μ CE CF : ℝ} {E Ef u v : ℝ → ℝ} {U : Set ℝ}
    (ha : 0 < a) (hL : 1 < L) (hlam : |lam| ≤ a / 16)
    (hU : IsOpen U) (hIU : Ici 1 ⊆ U)
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x) (hu2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x) (hv2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv v) x)
    (hEfc : ContinuousOn Ef (Ici 1))
    (hE0 : ∀ x ≥ 1, 0 ≤ E x) (hEf0 : ∀ x ≥ 1, 0 ≤ Ef x)
    (hE : ∀ x ≥ 1, E x * (1 + x) ^ 2 ≤ CE) (hEf : ∀ x ≥ 1, Ef x * (1 + x) ≤ CF)
    (hequ : ∀ x ≥ 1, deriv (deriv u) x + (L - 2) * a * x * deriv u x -
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * E x) * u x +
      L ^ 2 * E x * v x = 0)
    (heqv : ∀ x ≥ 1, deriv (deriv v) x - a * x * deriv v x - (lam - L * Ef x) * v x -
      Ef x * u x = 0)
    (hL2 : IntegrableOn (fun s => (u s ^ 2 + v s ^ 2) * gw a s) (Ioi 0)) :
    ∃ R ≥ 1, ∃ C, (∀ x ≥ R, |u x| ≤ C * x ^ (-(3 / 2) : ℝ) ∧ |v x| ≤ C * x ^ (1 / 2 : ℝ) ∧
        |deriv u x| + |deriv v x| ≤ C * x ^ (-(1 / 2) : ℝ)) ∧
      Tendsto (fun x => gw a x * deriv v x) atTop (𝓝 0) ∧
      Tendsto (fun x => gw a x * (deriv u x + a * (L - 1) * x * u x)) atTop (𝓝 0) := by
  obtain ⟨Cp, hpre⟩ := tail_prelim ha hL hIU hu1 hu2 hv1 hv2 hE0 hEf0 hE hEf hequ heqv hL2
  obtain ⟨R, hR1, C, hval⟩ := tail_growth_values ha hL hlam hU hIU hu1 hu2 hv1 hv2 hE0 hEf0 hE hEf
    hequ heqv hpre
  have hR0 : 0 < R := by linarith
  have hCE0 : 0 ≤ CE := le_trans (mul_nonneg (hE0 1 le_rfl) (by positivity)) (hE 1 le_rfl)
  have hCF0 : 0 ≤ CF := le_trans (mul_nonneg (hEf0 1 le_rfl) (by positivity)) (hEf 1 le_rfl)
  have hC0 : 0 ≤ C := by
    have h := (hval R le_rfl).2
    have hp : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR0 _
    by_contra hneg
    push Not at hneg
    have : C * R ^ (1 / 2 : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (v R)]
  -- the value bounds in square-root form
  have hub : ∀ x ≥ R, |u x| ≤ C / (x * √x) := by
    intro x hx
    have h := (hval x hx).1
    rw [rpow_neg_three_halves (by linarith)] at h
    rwa [mul_one_div] at h
  have hvb : ∀ x ≥ R, |v x| ≤ C * √x := by
    intro x hx
    have h := (hval x hx).2
    rwa [← Real.sqrt_eq_rpow] at h
  have hEb : ∀ s ≥ 1, E s ≤ CE := fun s hs => by
    have h1 : 1 ≤ (1 + s) ^ 2 := one_le_pow₀ (by linarith)
    have := mul_le_mul_of_nonneg_left h1 (hE0 s hs)
    linarith [hE s hs]
  have hEfb : ∀ s ≥ 1, Ef s ≤ CF := fun s hs => by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + s) (hEf0 s hs)
    linarith [hEf s hs]
  -- the flux limit for `v`
  have hlimv := tail_flux_limit ha (by linarith : (0 : ℝ) ≤ L) hR1
    (fun x hx => hv1 x (hIU (le_trans hR1 hx))) (fun x hx => hv2 x (hIU (le_trans hR1 hx)))
    (fun x hx => (hu1 x (hIU (le_trans hR1 hx))).continuousAt.continuousWithinAt)
    (hEfc.mono (Ici_subset_Ici.mpr hR1)) (fun x hx => hEf0 x (le_trans hR1 hx))
    (fun x hx => hEf x (le_trans hR1 hx)) (fun x hx => heqv x (le_trans hR1 hx))
    (fun x hx => (hval x hx).1) (fun x hx => (hval x hx).2)
  -- `|v'| ≤ K_g/(a√x)`
  set Kg := (|lam| + L * CF + CF) * C with hKg
  have hKg0 : 0 ≤ Kg := by positivity
  have hv' : ∀ x ≥ R, |deriv v x| ≤ Kg / (a * √x) := by
    refine tail_flux_deriv_bound (g := fun t => (lam - L * Ef t) * v t + Ef t * u t) ha hR0 hKg0
      ?_ ?_ ?_ ?_ hlimv
    · intro t ht
      have htR : 1 ≤ t := by linarith
      have h := (hasDerivAt_gw a t).fun_mul (hv2 t (hIU htR)).hasDerivAt
      refine h.congr_deriv ?_
      have := heqv t htR
      linear_combination gw a t * this
    · intro t ht
      exact (hv2 t (hIU (le_trans hR1 ht))).continuousAt.continuousWithinAt
    · intro t ht
      have htR : 1 ≤ t := le_trans hR1 ht
      have hEfc' : ContinuousWithinAt Ef (Ici R) t :=
        (hEfc t htR).mono (Ici_subset_Ici.mpr hR1)
      have hvc := (hv1 t (hIU htR)).continuousAt.continuousWithinAt (s := Ici R)
      have huc := (hu1 t (hIU htR)).continuousAt.continuousWithinAt (s := Ici R)
      exact ((continuousWithinAt_const.sub (continuousWithinAt_const.mul hEfc')).mul hvc).add
        (hEfc'.mul huc)
    · intro t ht
      have htR : 1 ≤ t := le_trans hR1 ht
      have ht0 : 0 < t := by linarith
      have hst : 0 < √t := Real.sqrt_pos.mpr ht0
      have h1 := hvb t ht
      have h2 := hub t ht
      have hEft := hEfb t htR
      have hEft0 := hEf0 t htR
      have hl : |lam - L * Ef t| ≤ |lam| + L * CF := by
        have := abs_sub lam (L * Ef t)
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L), abs_of_nonneg hEft0] at this
        nlinarith
      have hu1t : C / (t * √t) ≤ C * √t := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ √t * (t * √t) := by
          have e : √t * (t * √t) = t * t := by
            rw [mul_comm t, ← mul_assoc, Real.mul_self_sqrt ht0.le]
          rw [e]; nlinarith
        nlinarith
      calc |(lam - L * Ef t) * v t + Ef t * u t|
          ≤ |(lam - L * Ef t) * v t| + |Ef t * u t| := abs_add_le _ _
        _ = |lam - L * Ef t| * |v t| + Ef t * |u t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hEft0]
        _ ≤ (|lam| + L * CF) * (C * √t) + CF * (C * √t) := by
            apply add_le_add
            · exact mul_le_mul hl h1 (abs_nonneg _) (by positivity)
            · exact mul_le_mul hEft (h2.trans hu1t) (abs_nonneg _) hCF0
        _ = Kg * √t := by rw [hKg]; ring
  -- `|u'| ≤ K_u/√x` from the scalar local estimate on the windows
  set KA := 4 * a ^ 2 * (L - 1) + a * (L - 1) + L * |lam - μ| + L * CE with hKA
  set K₁ := 2 * |L - 2| * a + KA with hK₁
  have hKA0 : 0 ≤ KA := by
    have : 0 ≤ L - 1 := by linarith
    positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  set Ku := 2048 * (K₁ + 1) ^ 2 * C * (1 + L ^ 2 * CE) with hKu
  have hu' : ∀ x ≥ R + 2, |deriv u x| ≤ Ku / √x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hx3 : 3 ≤ x := by linarith
    have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
    have h1x : 1 / x ≤ 1 / 3 := by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
    have hwin : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), R ≤ s ∧ x / 2 ≤ s ∧ s ≤ 2 * x := by
      intro s hs
      refine ⟨by linarith [hs.1], by linarith [hs.1], by linarith [hs.2]⟩
    have hdu : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), HasDerivAt u (deriv u s) s := fun s hs =>
      (hu1 s (hIU (le_trans hR1 (hwin s hs).1))).hasDerivAt
    have hdu' : ∀ s ∈ Icc (x - 1 / x) (x + 1 / x), HasDerivAt (deriv u) (deriv (deriv u) s) s :=
      fun s hs => (hu2 s (hIU (le_trans hR1 (hwin s hs).1))).hasDerivAt
    have w1 := window_deriv hx0 hdu
    have w3 : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t => deriv u (t / x + x) / x)
        (deriv (deriv u) (t / x + x) / x / x) t := fun t ht =>
      (window_deriv hx0 hdu' t ht).div_const x
    have hst : ∀ t ∈ Icc (-1 : ℝ) 1, t / x + x ∈ Icc (x - 1 / x) (x + 1 / x) := by
      intro t ht
      constructor
      · have : -1 / x ≤ t / x := div_le_div_of_nonneg_right ht.1 hx0.le
        have e : -1 / x = -(1 / x) := by ring
        linarith
      · have : t / x ≤ 1 / x := div_le_div_of_nonneg_right ht.2 hx0.le
        linarith
    set hh := 8 * L ^ 2 * CE * C / (x * √x) with hhh
    have hh0 : 0 ≤ hh := by positivity
    have heb : ∀ t ∈ Icc (-1 : ℝ) 1,
        |deriv (deriv u) (t / x + x) / x / x| + |(fun _ : ℝ => (0 : ℝ)) t| ≤
          K₁ * (|u (t / x + x)| + |(fun _ : ℝ => (0 : ℝ)) t| + |deriv u (t / x + x) / x| +
            |(fun _ : ℝ => (0 : ℝ)) t|) + hh := by
      intro t ht
      simp only [abs_zero, add_zero]
      set s := t / x + x with hs
      obtain ⟨hsR, hs1, hs2⟩ := hwin s (hst t ht)
      have hs1' : 1 ≤ s := le_trans hR1 hsR
      have hs0 : 0 < s := by linarith
      have hqu := hequ s hs1'
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      have hx2' : 0 < x ^ 2 := by positivity
      have hss : s ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      have hEs := hEb s hs1'
      have hEs0 := hE0 s hs1'
      have hA : |a * (L - 1) * (a * s ^ 2 - 1) + L * (lam - μ) + L * E s| ≤ KA * x ^ 2 := by
        have h1 : |a * (L - 1) * (a * s ^ 2 - 1)| ≤ a * (L - 1) * (a * s ^ 2 + 1) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg ha.le (by linarith : (0:ℝ) ≤ L - 1))]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le (by linarith : (0:ℝ) ≤ L - 1))
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
        have h2 : |L * (lam - μ)| = L * |lam - μ| := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L)]
        have h3 : |L * E s| ≤ L * CE := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L), abs_of_nonneg hEs0]
          exact mul_le_mul_of_nonneg_left hEs (by linarith)
        have h4 := abs_add_three (a * (L - 1) * (a * s ^ 2 - 1)) (L * (lam - μ)) (L * E s)
        have h5 : a * (L - 1) * (a * s ^ 2 + 1) ≤ a * (L - 1) * (a * (4 * x ^ 2) + x ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le (by linarith : (0:ℝ) ≤ L - 1))
          nlinarith
        have h6 : L * |lam - μ| ≤ L * |lam - μ| * x ^ 2 :=
          le_mul_of_one_le_right (by have := abs_nonneg (lam - μ); nlinarith) hx2
        have h7 : L * CE ≤ L * CE * x ^ 2 := le_mul_of_one_le_right (by nlinarith) hx2
        rw [hKA]
        nlinarith
      -- `E(s) ≤ 4C_E/x²`, `|v(s)| ≤ 2C√x`
      have hEs4 : E s ≤ 4 * CE / x ^ 2 := by
        rw [le_div_iff₀ hx2']
        have h1 := hE s hs1'
        have h2 : x ^ 2 ≤ 4 * (1 + s) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hEs0]
      have hvs : |v s| ≤ 2 * C * √x := by
        have h1 := hvb s hsR
        have h2 : √s ≤ 2 * √x := by
          have : √s ≤ √(4 * x) := Real.sqrt_le_sqrt (by linarith)
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)] at this
          exact this
        nlinarith [mul_le_mul_of_nonneg_left h2 hC0]
      set U1 := deriv u s
      set U2 := deriv (deriv u) s
      have eU : U2 = -((L - 2) * a * s * U1) +
          (a * (L - 1) * (a * s ^ 2 - 1) + L * (lam - μ) + L * E s) * u s - L ^ 2 * E s * v s := by
        linarith
      have hU1 : |U1| = x * |U1 / x| := by rw [abs_div, abs_of_pos hx0]; field_simp
      have t1 : |(L - 2) * a * s * U1| ≤ x ^ 2 * (2 * |L - 2| * a * |U1 / x|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hs0, hU1]
        have h0 : 0 ≤ |L - 2| * a := by positivity
        have h0' : 0 ≤ |U1 / x| := abs_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg h0 (mul_nonneg hx0.le h0'))]
      have t2 : |(a * (L - 1) * (a * s ^ 2 - 1) + L * (lam - μ) + L * E s) * u s| ≤
          x ^ 2 * (KA * |u s|) := by
        rw [abs_mul]
        nlinarith [mul_le_mul_of_nonneg_right hA (abs_nonneg (u s))]
      have t3 : |L ^ 2 * E s * v s| ≤ x ^ 2 * hh := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2), abs_of_nonneg hEs0]
        have h1 : L ^ 2 * E s * |v s| ≤ L ^ 2 * (4 * CE / x ^ 2) * (2 * C * √x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEs4 (by positivity)) hvs (abs_nonneg _)
            (by positivity)
        have h2 : L ^ 2 * (4 * CE / x ^ 2) * (2 * C * √x) ≤ x ^ 2 * hh := by
          have e1 : L ^ 2 * (4 * CE / x ^ 2) * (2 * C * √x) =
              (8 * L ^ 2 * CE * C) * (√x / x ^ 2) := by ring
          have e2 : x ^ 2 * hh = (8 * L ^ 2 * CE * C) * (x ^ 2 / (x * √x)) := by rw [hhh]; ring
          rw [e1, e2]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hxx : √x * (x * √x) = x * x := by
            linear_combination x * Real.mul_self_sqrt hx0.le
          rw [hxx]
          nlinarith
        linarith
      have hsum := abs_add_three (-((L - 2) * a * s * U1))
        ((a * (L - 1) * (a * s ^ 2 - 1) + L * (lam - μ) + L * E s) * u s) (-(L ^ 2 * E s * v s))
      rw [abs_neg, abs_neg] at hsum
      have hU2 : |U2| ≤ x ^ 2 * (K₁ * (|u s| + |U1 / x|) + hh) := by
        rw [eU, sub_eq_add_neg]
        have : x ^ 2 * (2 * |L - 2| * a * |U1 / x|) + x ^ 2 * (KA * |u s|) + x ^ 2 * hh =
            x ^ 2 * (K₁ * (|u s| + |U1 / x|) + hh) - x ^ 2 * (2 * |L - 2| * a * |u s| +
              KA * |U1 / x|) := by rw [hK₁]; ring
        have hpos : 0 ≤ x ^ 2 * (2 * |L - 2| * a * |u s| + KA * |U1 / x|) := by positivity
        linarith
      have e1 : |U2 / x / x| = |U2| / x ^ 2 := by rw [abs_div, abs_div, abs_of_pos hx0]; ring
      rw [e1, div_le_iff₀ hx2']
      linarith
    have hz : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) t) t :=
      fun t _ => hasDerivAt_const t 0
    have hloc := local_estimate hK₁0 hh0 w1 hz w3 hz heb
    simp only [abs_zero, add_zero, zero_div, zero_add] at hloc
    -- the window integral of `|u|`
    have hint : ∫ t in (-1 : ℝ)..1, |u (t / x + x)| ≤ 8 * C / (x * √x) := by
      have hb : ∀ t ∈ Icc (-1 : ℝ) 1, |u (t / x + x)| ≤ 4 * C / (x * √x) := by
        intro t ht
        obtain ⟨hsR, hs1, -⟩ := hwin _ (hst t ht)
        have h1 := hub _ hsR
        refine h1.trans ?_
        have hsx2 : √x / 2 ≤ √(t / x + x) := by
          rw [Real.le_sqrt' (by positivity)]
          rw [div_pow, Real.sq_sqrt hx0.le]; linarith
        have hs0' : 0 < t / x + x := by linarith
        rw [div_le_div_iff₀ (mul_pos hs0' (Real.sqrt_pos.mpr hs0')) (by positivity)]
        have h2 : x * √x ≤ 4 * ((t / x + x) * √(t / x + x)) := by
          have := mul_le_mul hs1 hsx2 (by positivity) (by linarith)
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hC0]
      have hcu : ContinuousOn (fun t => |u (t / x + x)|) (Icc (-1 : ℝ) 1) := fun t ht =>
        (w1 t ht).continuousAt.continuousWithinAt.abs
      have hconst : ∫ _ in (-1 : ℝ)..1, (4 * C / (x * √x)) = 8 * C / (x * √x) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      calc ∫ t in (-1 : ℝ)..1, |u (t / x + x)| ≤ ∫ _ in (-1 : ℝ)..1, (4 * C / (x * √x)) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hcu.intervalIntegrable_of_Icc (by norm_num))
              (continuous_const.intervalIntegrable _ _) hb
        _ = 8 * C / (x * √x) := hconst
    have hK2 : 0 ≤ 256 * (K₁ + 1) ^ 2 := by positivity
    have h1 : |u x| + |deriv u x / x| ≤ 256 * (K₁ + 1) ^ 2 * (8 * C / (x * √x) + hh) := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hint hh) hK2
      linarith
    have h2 : |deriv u x / x| ≤ 256 * (K₁ + 1) ^ 2 * (8 * C * (1 + L ^ 2 * CE) / (x * √x)) := by
      have e : 8 * C / (x * √x) + hh = 8 * C * (1 + L ^ 2 * CE) / (x * √x) := by
        rw [hhh]; field_simp
      rw [e] at h1
      linarith [abs_nonneg (u x)]
    rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0] at h2
    rw [le_div_iff₀ hsx]
    have e : 256 * (K₁ + 1) ^ 2 * (8 * C * (1 + L ^ 2 * CE) / (x * √x)) * x * √x = Ku := by
      rw [hKu]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right h2 hsx.le]
  -- assembly
  refine ⟨R + 2, by linarith, max C (Ku + Kg / a), fun x hx => ?_, hlimv, ?_⟩
  · have hxR : R ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
    obtain ⟨h1, h2⟩ := hval x hxR
    have hmC := le_max_left C (Ku + Kg / a)
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right hmC (by positivity)),
      h2.trans (mul_le_mul_of_nonneg_right hmC (by positivity)), ?_⟩
    rw [rpow_neg_half hx0]
    have h3 := hu' x hx
    have h4 := hv' x hxR
    have e : Kg / (a * √x) = Kg / a * (1 / √x) := by field_simp
    have e2 : Ku / √x = Ku * (1 / √x) := by field_simp
    rw [e] at h4
    rw [e2] at h3
    have h5 : (Ku + Kg / a) * (1 / √x) ≤ max C (Ku + Kg / a) * (1 / √x) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · -- the fuel flux limit
    have hK : Tendsto (fun x => (Ku + a * (L - 1) * C) / √x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [eventually_ge_atTop (R + 2)] with x hx
    have hxR : R ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
    have hg1 : gw a x ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]
      have : 0 ≤ a * x ^ 2 := by positivity
      linarith
    have h3 := hu' x hx
    have h4 := hub x hxR
    have hxu : a * (L - 1) * x * |u x| ≤ a * (L - 1) * C / √x := by
      have h5 : x * |u x| ≤ C / √x := by
        have := mul_le_mul_of_nonneg_left h4 hx0.le
        have e : x * (C / (x * √x)) = C / √x := by field_simp
        linarith
      have := mul_le_mul_of_nonneg_left h5 (mul_nonneg ha.le (by linarith : (0:ℝ) ≤ L - 1))
      have e : a * (L - 1) * (C / √x) = a * (L - 1) * C / √x := by ring
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a x)]
    have h6 : |deriv u x + a * (L - 1) * x * u x| ≤ Ku / √x + a * (L - 1) * C / √x := by
      calc _ ≤ |deriv u x| + |a * (L - 1) * x * u x| := abs_add_le _ _
        _ ≤ Ku / √x + a * (L - 1) * C / √x := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg ha.le
              (by linarith : (0:ℝ) ≤ L - 1)) hx0.le)]
            linarith
    have e : Ku / √x + a * (L - 1) * C / √x = (Ku + a * (L - 1) * C) / √x := by ring
    rw [e] at h6
    calc gw a x * |deriv u x + a * (L - 1) * x * u x| ≤ 1 * ((Ku + a * (L - 1) * C) / √x) :=
          mul_le_mul hg1 h6 (abs_nonneg _) zero_le_one
      _ = (Ku + a * (L - 1) * C) / √x := one_mul _

end ThermoBlowup
