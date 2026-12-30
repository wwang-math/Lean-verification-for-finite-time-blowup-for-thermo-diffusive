/-
Copyright (c) 2026. All rights reserved.

# The local gradient estimate for the heat equation (Lemma `hottempgradv5:localheat`)

For a bounded classical solution of `w_t = w_yy + g - 2∂_y k` on `[0, T] × ℝ` (`0 < T ≤ 1`),
whose divergence source `k` is supported in `1 ≤ |y| ≤ 2`, the Duhamel representation gives, for
`|y| ≤ 1/2`,
`|w(T, y) - w(T, 0)| ≤ |y|·(sup|w(0)|/√(πT) + 2 sup|g|√(T/π) + 8000 T sup|k|)`,
hence the same bound for `|w_y(T, 0)|`. This is the "differentiated heat formula" step of the paper:
the first derivative of the Gaussian has `L¹` norm `(πτ)^{-1/2}` (time integrable), and for the
divergence term, after the integration by parts `∫G ∂_y k = ∫∂_yG k`, the second derivative of the
Gaussian is bounded off the diagonal (`|∂²_yG(τ, z)| ≤ 1000` for `τ ≤ 1`, `|z| ≥ 1/2`).

The differentiation of the representation is replaced by Lipschitz bounds of the heat convolutions
(mean value inequality for `S(τ)g` and `∂_yS(τ)k`), which are integrated in time.
-/
import ThermoBlowup.HeatSemigroup
import ThermoBlowup.OrdinaryKernel
import Mathlib.Analysis.Calculus.FDeriv.Partial

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

section HeatGradient

/-- **The off-diagonal bound for the second derivative of the Gaussian**: for `0 < τ ≤ 1` and
`|z| ≥ 1/2`, `|∂²G(τ, z)| ≤ 1000`. -/
theorem abs_heatKernelXX_le_offdiag {τ z : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hz : 1 / 2 ≤ |z|) :
    |heatKernelXX τ z| ≤ 1000 := by
  have h := abs_heatKernelXX_le τ z hτ
  set u := z ^ 2 / (4 * τ) with hu
  have hz2 : 1 / 4 ≤ z ^ 2 := by
    have h := mul_le_mul hz hz (by norm_num) (abs_nonneg _)
    nlinarith [abs_mul_abs_self z]
  have hu0 : 0 ≤ u := by positivity
  have hτu : 1 / τ ≤ 16 * u := by
    rw [hu, div_le_iff₀ hτ]
    have : 16 * (z ^ 2 / (4 * τ)) * τ = 4 * z ^ 2 := by field_simp; ring
    rw [this]; linarith
  -- `(√(4πτ))⁻¹ ≤ 1/(2τ) ≤ 8u`
  have hsq : 2 * τ ≤ √(4 * π * τ) := by
    rw [show 2 * τ = √((2 * τ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.two_le_pi]
  have hinv : (√(4 * π * τ))⁻¹ ≤ 8 * u := by
    have h1 : (√(4 * π * τ))⁻¹ ≤ (2 * τ)⁻¹ := inv_anti₀ (by positivity) hsq
    have h2 : (2 * τ)⁻¹ = 1 / τ / 2 := by field_simp
    linarith
  have hG : heatKernel τ z = (√(4 * π * τ))⁻¹ * Real.exp (-u) := by
    rw [heatKernel, hu]; congr 2; ring
  have hcoef : z ^ 2 / (4 * τ ^ 2) + 1 / (2 * τ) ≤ 16 * u * u + 8 * u := by
    have e : z ^ 2 / (4 * τ ^ 2) = u * (1 / τ) := by rw [hu]; field_simp
    rw [e]
    have : 1 / (2 * τ) = (1 / τ) / 2 := by field_simp
    rw [this]
    nlinarith
  have hE : 0 < Real.exp (-u) := Real.exp_pos _
  have h3 := pow_exp_le_factorial hu0 one_pos 3
  have h2' := pow_exp_le_factorial hu0 one_pos 2
  simp only [one_mul, one_pow, div_one] at h3 h2'
  norm_num [Nat.factorial] at h3 h2'
  calc |heatKernelXX τ z| ≤ (z ^ 2 / (4 * τ ^ 2) + 1 / (2 * τ)) * heatKernel τ z := h
    _ ≤ (16 * u * u + 8 * u) * (8 * u * Real.exp (-u)) := by
        rw [hG]
        exact mul_le_mul hcoef (mul_le_mul_of_nonneg_right hinv hE.le)
          (by positivity) (by positivity)
    _ = 128 * (u ^ 3 * Real.exp (-u)) + 64 * (u ^ 2 * Real.exp (-u)) := by ring
    _ ≤ 128 * 6 + 64 * 2 := by nlinarith
    _ ≤ 1000 := by norm_num

/-- **The heat convolution is Lipschitz**: `|S(T)φ(y₁) - S(T)φ(y₂)| ≤ (M/√(πT))|y₁ - y₂|` for
`|φ| ≤ M`. -/
theorem heatSG_lipschitz {T M : ℝ} (hT : 0 < T) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ volume) (hM : ∀ y, |φ y| ≤ M) (y₁ y₂ : ℝ) :
    |heatSG T φ y₁ - heatSG T φ y₂| ≤ M * (1 / √(π * T)) * |y₁ - y₂| := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (heatSG T φ) (heatSGx T φ x) univ x :=
    fun x _ => (hasDerivAt_heatSG_x hT hφm hM x).hasDerivWithinAt
  have hb : ∀ x ∈ (univ : Set ℝ), ‖heatSGx T φ x‖ ≤ M * (1 / √(π * T)) := fun x _ => by
    rw [Real.norm_eq_abs]; exact abs_heatSGx_le hT hM x
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ y₂)
    (mem_univ y₁)
  simpa [Real.norm_eq_abs] using this

/-- **The off-diagonal Lipschitz bound for the divergence term**: if `|k| ≤ K` and `k` vanishes
for `|η| < 1` and for `|η| > 2`, then for `0 < T ≤ 1` and `|y₁|, |y₂| ≤ 1/2`,
`|∂_yS(T)k(y₁) - ∂_yS(T)k(y₂)| ≤ 4000K|y₁ - y₂|`. -/
theorem heatSGx_lipschitz_offdiag {T K : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {k : ℝ → ℝ}
    (hkm : AEStronglyMeasurable k volume) (hK : ∀ η, |k η| ≤ K)
    (hsupp : ∀ η, (|η| < 1 ∨ 2 < |η|) → k η = 0) {y₁ y₂ : ℝ} (hy₁ : |y₁| ≤ 1 / 2)
    (hy₂ : |y₂| ≤ 1 / 2) :
    |heatSGx T k y₁ - heatSGx T k y₂| ≤ 4000 * K * |y₁ - y₂| := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  set s : Set ℝ := Icc (-(1 / 2)) (1 / 2) with hs
  have hd : ∀ x ∈ s, HasDerivWithinAt (heatSGx T k) (∫ η, heatKernelXX T (x - η) * k η) s x :=
    fun x _ => (hasDerivAt_heatSGx_x hT hkm hK x).hasDerivWithinAt
  have hb : ∀ x ∈ s, ‖∫ η, heatKernelXX T (x - η) * k η‖ ≤ 4000 * K := by
    intro x hx
    have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨hx.1, hx.2⟩
    have hint : Integrable (Set.indicator (Icc (-2 : ℝ) 2) (fun _ => 1000 * K)) :=
      (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
    have hval : ∫ η, Set.indicator (Icc (-2 : ℝ) 2) (fun _ => 1000 * K) η = 4000 * K := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
      norm_num; ring
    rw [← hval]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun η => ?_)
    by_cases hη : |η| < 1 ∨ 2 < |η|
    · rw [hsupp η hη, mul_zero, norm_zero]
      by_cases hmem : η ∈ Icc (-2 : ℝ) 2
      · rw [Set.indicator_of_mem hmem]; positivity
      · rw [Set.indicator_of_notMem hmem]
    · push Not at hη
      have hmem : η ∈ Icc (-2 : ℝ) 2 := abs_le.mp hη.2 |>.elim (fun a b => ⟨a, b⟩)
      rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
      have hz : 1 / 2 ≤ |x - η| := by
        have h1 := abs_sub_abs_le_abs_sub η x
        rw [abs_sub_comm] at h1
        linarith [hη.1]
      exact mul_le_mul (abs_heatKernelXX_le_offdiag hT hT1 hz) (hK η) (abs_nonneg _) (by norm_num)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (abs_le.mp hy₂ |>.elim (fun a b => ⟨a, b⟩)) (abs_le.mp hy₁ |>.elim (fun a b => ⟨a, b⟩))
  simpa [Real.norm_eq_abs] using this

/-- `∫_0^T (T - s)^{-1/2} ds = 2√T`. -/
lemma integral_inv_sqrt_sub {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, (T - s) ^ (-(1 / 2 : ℝ)) = 2 * √T := by
  rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ (-(1 / 2 : ℝ))) T, sub_self, sub_zero,
    integral_rpow (Or.inl (by norm_num))]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
    Real.sqrt_eq_rpow]
  ring

lemma intervalIntegrable_inv_sqrt_sub (T : ℝ) :
    IntervalIntegrable (fun s : ℝ => (T - s) ^ (-(1 / 2 : ℝ))) volume 0 T := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := T - T) (b := T - 0)
    (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left T
  simpa using h.symm

/-- **Lemma `hottempgradv5:localheat`, the differentiated heat formula.** Let `w` be a bounded
classical solution of `w_t = w_yy + f` on `[0, T] × ℝ` (`0 < T ≤ 1`, `DuhamelHyp`), with
`f = g - 2∂_y k`, `|g| ≤ G_m`, `|k| ≤ K_m`, `k(s, ·)` of class `C¹` and vanishing for `|η| < 1` and
for `|η| > 2`. Then for `|y| ≤ 1/2`,
`|w(T, y) - w(T, 0)| ≤ (M/√(πT) + 2G_m√T/√π + 8000K_mT)|y|`. -/
theorem heat_duhamel_lipschitz_I {T M Mf Gm Km Kd I₀ : ℝ} {w f g k kd : ℝ → ℝ → ℝ}
    (H : DuhamelHyp 1 T M Mf w f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hf : ∀ s ∈ Ioo 0 T, ∀ η, f s η = g s η - 2 * kd s η)
    (hgc : ∀ s ∈ Ioo 0 T, Continuous (g s)) (hgb : ∀ s ∈ Ioo 0 T, ∀ η, |g s η| ≤ Gm)
    (hkc : ∀ s ∈ Ioo 0 T, Continuous (k s))
    (hkd : ∀ s ∈ Ioo 0 T, ∀ η, HasDerivAt (k s) (kd s η) η)
    (hkdc : ∀ s ∈ Ioo 0 T, Continuous (kd s)) (hkb : ∀ s ∈ Ioo 0 T, ∀ η, |k s η| ≤ Km)
    (hkdb : ∀ s ∈ Ioo 0 T, ∀ η, |kd s η| ≤ Kd)
    (hsupp : ∀ s ∈ Ioo 0 T, ∀ η, (|η| < 1 ∨ 2 < |η|) → k s η = 0)
    (hI₀ : ∀ y, |y| ≤ 1 / 2 → |(∫ η, heatKernel (1 * T) (y - η) * w 0 η) -
      ∫ η, heatKernel (1 * T) (0 - η) * w 0 η| ≤ I₀ * |y|)
    {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |w T y - w T 0| ≤ (I₀ + Gm * (2 * √T / √π) + 8000 * Km * T) * |y| := by
  have hrep := fun x => duhamel_representation H hT le_rfl x
  have hy0 : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
  have hGm : 0 ≤ Gm := le_trans (abs_nonneg _) (hgb (T / 2) ⟨by linarith, by linarith⟩ 0)
  have hKm : 0 ≤ Km := le_trans (abs_nonneg _) (hkb (T / 2) ⟨by linarith, by linarith⟩ 0)
  -- the initial term
  have hI : |(∫ η, heatKernel (1 * T) (y - η) * w 0 η) - ∫ η, heatKernel (1 * T) (0 - η) * w 0 η|
      ≤ I₀ * |y| := hI₀ y hy
  -- the source integrands
  set A : ℝ → ℝ → ℝ := fun x s => ∫ η, heatKernel (1 * (T - s)) (x - η) * f s η with hA
  have hAint : ∀ x, IntervalIntegrable (A x) volume 0 T := fun x =>
    intervalIntegrable_of_continuousOn_Ioo hT.le (source_continuousOn H le_rfl)
      (fun s hs => source_bound H le_rfl hs)
  -- the splitting at a time `s ∈ (0, T)`
  have hsplit : ∀ s ∈ Ioo 0 T, ∀ x, A x s = heatSG (T - s) (g s) x -
      2 * heatSGx (T - s) (k s) x := by
    intro s hs x
    have hτ : 0 < T - s := by linarith [hs.2]
    have hkdm : Measurable (kd s) := (hkdc s hs).measurable
    have e1 : heatSGx (T - s) (k s) x = heatSG (T - s) (kd s) x :=
      heatSGx_eq_heatSG_deriv hτ (hkc s hs) (hkd s hs) hkdm (hkb s hs) (hkdb s hs) x
    have i1 := integrable_heatConv hτ (hgc s hs).aestronglyMeasurable (hgb s hs) x
    have i2 := (integrable_heatConv hτ (hkdc s hs).aestronglyMeasurable (hkdb s hs) x).const_mul 2
    rw [e1]
    simp only [hA, heatSG, one_mul]
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [hf s hs η]
    ring
  -- the pointwise-in-time Lipschitz bound
  have hpt : ∀ s ∈ Ioc 0 T, ‖A y s - A 0 s‖ ≤
      |y| * (Gm / √π * (T - s) ^ (-(1 / 2 : ℝ)) + 8000 * Km) := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with heq | hlt
    · -- `s = T`: both integrands vanish
      have hz : ∀ x, A x s = 0 := by
        intro x
        simp only [hA, heq, sub_self, mul_zero, heatKernel_zero_time, zero_mul, integral_zero]
      rw [hz, hz, sub_self, norm_zero]
      have : 0 ≤ (T - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      positivity
    · have hs' : s ∈ Ioo 0 T := ⟨hs.1, hlt⟩
      have hτ : 0 < T - s := by linarith
      have hτ1 : T - s ≤ 1 := by linarith [hs.1]
      rw [hsplit s hs' y, hsplit s hs' 0, Real.norm_eq_abs]
      have h1 := heatSG_lipschitz hτ (hgc s hs').aestronglyMeasurable (hgb s hs') y 0
      have h2 := heatSGx_lipschitz_offdiag hτ hτ1 (hkc s hs').aestronglyMeasurable (hkb s hs')
        (hsupp s hs') hy hy0
      rw [sub_zero] at h1 h2
      have e : Gm * (1 / √(π * (T - s))) = Gm / √π * (T - s) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul (Real.pi_pos.le), Real.rpow_neg hτ.le, Real.sqrt_eq_rpow (T - s)]
        field_simp
      rw [e] at h1
      calc |heatSG (T - s) (g s) y - 2 * heatSGx (T - s) (k s) y -
            (heatSG (T - s) (g s) 0 - 2 * heatSGx (T - s) (k s) 0)|
          = |(heatSG (T - s) (g s) y - heatSG (T - s) (g s) 0) -
              2 * (heatSGx (T - s) (k s) y - heatSGx (T - s) (k s) 0)| := by ring_nf
        _ ≤ |heatSG (T - s) (g s) y - heatSG (T - s) (g s) 0| +
              2 * |heatSGx (T - s) (k s) y - heatSGx (T - s) (k s) 0| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_two]
        _ ≤ Gm / √π * (T - s) ^ (-(1 / 2 : ℝ)) * |y| + 2 * (4000 * Km * |y|) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = |y| * (Gm / √π * (T - s) ^ (-(1 / 2 : ℝ)) + 8000 * Km) := by ring
  -- integrate the bound
  have hBint : IntervalIntegrable (fun s => |y| * (Gm / √π * (T - s) ^ (-(1 / 2 : ℝ)) + 8000 * Km))
      volume 0 T :=
    (((intervalIntegrable_inv_sqrt_sub T).const_mul (Gm / √π)).add
      intervalIntegrable_const).const_mul |y|
  have hD := intervalIntegral.norm_integral_le_of_norm_le hT.le
    (Eventually.of_forall fun s hs => hpt s hs) hBint
  have hBval : ∫ s in (0 : ℝ)..T, |y| * (Gm / √π * (T - s) ^ (-(1 / 2 : ℝ)) + 8000 * Km) =
      |y| * (Gm * (2 * √T / √π) + 8000 * Km * T) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((intervalIntegrable_inv_sqrt_sub T).const_mul (Gm / √π)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_sqrt_sub hT.le,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hBval, Real.norm_eq_abs] at hD
  rw [hrep y, hrep 0]
  have hDs : (∫ s in (0 : ℝ)..T, A y s) - ∫ s in (0 : ℝ)..T, A 0 s =
      (∫ s in (0 : ℝ)..T, ∫ η, heatKernel (1 * (T - s)) (y - η) * f s η) -
        ∫ s in (0 : ℝ)..T, ∫ η, heatKernel (1 * (T - s)) (0 - η) * f s η := rfl
  calc |(∫ η, heatKernel (1 * T) (y - η) * w 0 η) +
          (∫ s in (0 : ℝ)..T, ∫ η, heatKernel (1 * (T - s)) (y - η) * f s η) -
        ((∫ η, heatKernel (1 * T) (0 - η) * w 0 η) +
          ∫ s in (0 : ℝ)..T, ∫ η, heatKernel (1 * (T - s)) (0 - η) * f s η)|
      = |((∫ η, heatKernel (1 * T) (y - η) * w 0 η) - ∫ η, heatKernel (1 * T) (0 - η) * w 0 η) +
          ((∫ s in (0 : ℝ)..T, A y s) - ∫ s in (0 : ℝ)..T, A 0 s)| := by rw [hDs]; ring_nf
    _ ≤ I₀ * |y| + |y| * (Gm * (2 * √T / √π) + 8000 * Km * T) := by
        refine (abs_add_le _ _).trans (add_le_add hI ?_)
        rw [← intervalIntegral.integral_sub (hAint y) (hAint 0)]
        exact hD
    _ = (I₀ + Gm * (2 * √T / √π) + 8000 * Km * T) * |y| := by ring

/-- `|w(T, y) - w(T, 0)| ≤ (M/√(πT) + 2G_m√T/√π + 8000K_mT)|y|` (the initial term bounded by the
Lipschitz bound of `S(T)w(0)`). -/
theorem heat_duhamel_lipschitz {T M Mf Gm Km Kd : ℝ} {w f g k kd : ℝ → ℝ → ℝ}
    (H : DuhamelHyp 1 T M Mf w f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hf : ∀ s ∈ Ioo 0 T, ∀ η, f s η = g s η - 2 * kd s η)
    (hgc : ∀ s ∈ Ioo 0 T, Continuous (g s)) (hgb : ∀ s ∈ Ioo 0 T, ∀ η, |g s η| ≤ Gm)
    (hkc : ∀ s ∈ Ioo 0 T, Continuous (k s))
    (hkd : ∀ s ∈ Ioo 0 T, ∀ η, HasDerivAt (k s) (kd s η) η)
    (hkdc : ∀ s ∈ Ioo 0 T, Continuous (kd s)) (hkb : ∀ s ∈ Ioo 0 T, ∀ η, |k s η| ≤ Km)
    (hkdb : ∀ s ∈ Ioo 0 T, ∀ η, |kd s η| ≤ Kd)
    (hsupp : ∀ s ∈ Ioo 0 T, ∀ η, (|η| < 1 ∨ 2 < |η|) → k s η = 0)
    {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |w T y - w T 0| ≤ (M * (1 / √(π * T)) + Gm * (2 * √T / √π) + 8000 * Km * T) * |y| := by
  have hw0c : Continuous (w 0) := DuhamelHyp.slice H.cont ⟨le_rfl, hT.le⟩
  refine heat_duhamel_lipschitz_I H hT hT1 hf hgc hgb hkc hkd hkdc hkb hkdb hsupp (fun y _ => ?_) hy
  have h := heatSG_lipschitz hT hw0c.aestronglyMeasurable (H.bdd 0 ⟨le_rfl, hT.le⟩) y 0
  simp only [heatSG, one_mul, sub_zero] at h ⊢
  exact h

/-- **The heat convolution of a Lipschitz datum is Lipschitz with the same constant**:
`|S(T)φ(y) - S(T)φ(0)| ≤ L|y|` when `|φ(a) - φ(b)| ≤ L|a - b|`. -/
theorem heatSG_lip_of_lip {T M L : ℝ} (hT : 0 < T) {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hM : ∀ y, |φ y| ≤ M) (hL : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (y : ℝ) :
    |(∫ η, heatKernel (1 * T) (y - η) * φ η) - ∫ η, heatKernel (1 * T) (0 - η) * φ η| ≤
      L * |y| := by
  rw [one_mul]
  have e1 : ∫ η, heatKernel T (y - η) * φ η = ∫ ζ, heatKernel T ζ * φ (y - ζ) := by
    rw [← integral_sub_left_eq_self (fun ζ => heatKernel T ζ * φ (y - ζ)) volume y]
    simp only [sub_sub_cancel]
  have e2 : ∫ η, heatKernel T (0 - η) * φ η = ∫ ζ, heatKernel T ζ * φ (0 - ζ) := by
    rw [← integral_sub_left_eq_self (fun ζ => heatKernel T ζ * φ (0 - ζ)) volume 0]
    simp only [sub_sub_cancel]
  have hG := integrable_heatKernel hT
  have hint : ∀ c : ℝ, Integrable (fun ζ => heatKernel T ζ * φ (c - ζ)) := by
    intro c
    refine (hG.const_mul M).mono' (hG.aestronglyMeasurable.mul
      (hφc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (heatKernel_nonneg _ _)
  have i1 := hint y
  have i2 := hint 0
  rw [e1, e2, ← integral_sub i1 i2]
  have hb : Integrable (fun ζ => heatKernel T ζ * (L * |y|)) := hG.mul_const _
  have hval : ∫ ζ, heatKernel T ζ * (L * |y|) = L * |y| := by
    rw [integral_mul_const, integral_heatKernel hT, one_mul]
  rw [← hval, ← Real.norm_eq_abs (∫ ζ, (heatKernel T ζ * φ (y - ζ) - heatKernel T ζ * φ (0 - ζ)))]
  refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
  apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
  have := hL (y - ζ) (0 - ζ)
  rwa [show y - ζ - (0 - ζ) = y by ring] at this

/-- **The gradient bound at the centre**: under the hypotheses of `heat_duhamel_lipschitz`, if
`w(T, ·)` is differentiable at `0`, then `|w_y(T, 0)| ≤ M/√(πT) + 2G_m√T/√π + 8000K_mT`. -/
theorem heat_gradient_center {T M Mf Gm Km Kd : ℝ} {w f g k kd : ℝ → ℝ → ℝ}
    (H : DuhamelHyp 1 T M Mf w f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hf : ∀ s ∈ Ioo 0 T, ∀ η, f s η = g s η - 2 * kd s η)
    (hgc : ∀ s ∈ Ioo 0 T, Continuous (g s)) (hgb : ∀ s ∈ Ioo 0 T, ∀ η, |g s η| ≤ Gm)
    (hkc : ∀ s ∈ Ioo 0 T, Continuous (k s))
    (hkd : ∀ s ∈ Ioo 0 T, ∀ η, HasDerivAt (k s) (kd s η) η)
    (hkdc : ∀ s ∈ Ioo 0 T, Continuous (kd s)) (hkb : ∀ s ∈ Ioo 0 T, ∀ η, |k s η| ≤ Km)
    (hkdb : ∀ s ∈ Ioo 0 T, ∀ η, |kd s η| ≤ Kd)
    (hsupp : ∀ s ∈ Ioo 0 T, ∀ η, (|η| < 1 ∨ 2 < |η|) → k s η = 0)
    {w' : ℝ} (hw' : HasDerivAt (w T) w' 0) :
    |w'| ≤ M * (1 / √(π * T)) + Gm * (2 * √T / √π) + 8000 * Km * T := by
  have hM : 0 ≤ M := H.M_nonneg hT.le
  have hGm : 0 ≤ Gm := le_trans (abs_nonneg _) (hgb (T / 2) ⟨by linarith, by linarith⟩ 0)
  have hKm : 0 ≤ Km := le_trans (abs_nonneg _) (hkb (T / 2) ⟨by linarith, by linarith⟩ 0)
  have hC : 0 ≤ M * (1 / √(π * T)) + Gm * (2 * √T / √π) + 8000 * Km * T := by positivity
  have h := hw'.le_of_lip' hC ?_
  · simpa [Real.norm_eq_abs] using h
  · have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hball] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have := heat_duhamel_lipschitz H hT hT1 hf hgc hgb hkc hkd hkdc hkb hkdb hsupp hy.le
    simpa [Real.norm_eq_abs] using this

/-- **The gradient bound at the centre with a Lipschitz initial term**: if the initial term of the
representation is `I₀`-Lipschitz at `0`, then `|w_y(T, 0)| ≤ I₀ + 2G_m√T/√π + 8000K_mT`. -/
theorem heat_gradient_center_I {T M Mf Gm Km Kd I₀ : ℝ} {w f g k kd : ℝ → ℝ → ℝ}
    (H : DuhamelHyp 1 T M Mf w f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hf : ∀ s ∈ Ioo 0 T, ∀ η, f s η = g s η - 2 * kd s η)
    (hgc : ∀ s ∈ Ioo 0 T, Continuous (g s)) (hgb : ∀ s ∈ Ioo 0 T, ∀ η, |g s η| ≤ Gm)
    (hkc : ∀ s ∈ Ioo 0 T, Continuous (k s))
    (hkd : ∀ s ∈ Ioo 0 T, ∀ η, HasDerivAt (k s) (kd s η) η)
    (hkdc : ∀ s ∈ Ioo 0 T, Continuous (kd s)) (hkb : ∀ s ∈ Ioo 0 T, ∀ η, |k s η| ≤ Km)
    (hkdb : ∀ s ∈ Ioo 0 T, ∀ η, |kd s η| ≤ Kd)
    (hsupp : ∀ s ∈ Ioo 0 T, ∀ η, (|η| < 1 ∨ 2 < |η|) → k s η = 0)
    (hI0 : 0 ≤ I₀)
    (hI₀ : ∀ y, |y| ≤ 1 / 2 → |(∫ η, heatKernel (1 * T) (y - η) * w 0 η) -
      ∫ η, heatKernel (1 * T) (0 - η) * w 0 η| ≤ I₀ * |y|)
    {w' : ℝ} (hw' : HasDerivAt (w T) w' 0) :
    |w'| ≤ I₀ + Gm * (2 * √T / √π) + 8000 * Km * T := by
  have hGm : 0 ≤ Gm := le_trans (abs_nonneg _) (hgb (T / 2) ⟨by linarith, by linarith⟩ 0)
  have hKm : 0 ≤ Km := le_trans (abs_nonneg _) (hkb (T / 2) ⟨by linarith, by linarith⟩ 0)
  have hC : 0 ≤ I₀ + Gm * (2 * √T / √π) + 8000 * Km * T := by positivity
  have h := hw'.le_of_lip' hC ?_
  · simpa [Real.norm_eq_abs] using h
  · have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hball] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have := heat_duhamel_lipschitz_I H hT hT1 hf hgc hgb hkc hkd hkdc hkb hkdb hsupp hI₀ hy.le
    simpa [Real.norm_eq_abs] using this

end HeatGradient

/-! ### Localization by the cutoff -/

section Localize

lemma cutoffR_eventually_one {R y : ℝ} (hR : 0 < R) (hy : |y| < R) :
    cutoffR R =ᶠ[𝓝 y] fun _ => 1 := by
  have hopen : IsOpen {z : ℝ | |z| < R} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact cutoffR_eq_one hR (le_of_lt hz)

lemma cutoffR_deriv_eq_zero_inner {R y : ℝ} (hR : 0 < R) (hy : |y| < R) :
    deriv (cutoffR R) y = 0 ∧ deriv (deriv (cutoffR R)) y = 0 := by
  have h1 := cutoffR_eventually_one hR hy
  have h2 : deriv (cutoffR R) =ᶠ[𝓝 y] deriv (fun _ : ℝ => (1 : ℝ)) := h1.deriv
  have h3 : deriv (deriv (cutoffR R)) =ᶠ[𝓝 y] deriv (deriv (fun _ : ℝ => (1 : ℝ))) := h2.deriv
  simp only [deriv_const'] at h2 h3
  exact ⟨h2.eq_of_nhds, h3.eq_of_nhds⟩

/-- A product `φ(y)h(y)` with `φ` continuous and vanishing for `|y| > 2`, and `h` continuous on
`(-a, a)` (`a > 2`), is continuous. -/
lemma continuous_cut_mul {φ h : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : ∀ y, 2 < |y| → φ y = 0)
    {a : ℝ} (ha : 2 < a) (hh : ContinuousOn h (Ioo (-a) a)) :
    Continuous fun y => φ y * h y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : |y| < a
  · have hmem : y ∈ Ioo (-a) a := ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hy⟩
    exact hφ.continuousAt.mul (hh.continuousAt (isOpen_Ioo.mem_nhds hmem))
  · push Not at hy
    have hopen : IsOpen {z : ℝ | 2 < |z|} := isOpen_lt continuous_const continuous_abs
    have hev : (fun y => φ y * h y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (by show 2 < |y|; linarith)] with z hz
      rw [hφ0 z hz, zero_mul]
    exact continuousAt_const.congr hev.symm

/-- The jointly continuous version: `(s, y) ↦ φ(y)h(s, y)` is continuous on `S × ℝ`. -/
lemma continuousOn_cut_mul {S : Set ℝ} {φ : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hφ : Continuous φ)
    (hφ0 : ∀ y, 2 < |y| → φ y = 0) {a : ℝ} (ha : 2 < a)
    (hh : ContinuousOn (Function.uncurry h) (S ×ˢ Ioo (-a) a)) :
    ContinuousOn (Function.uncurry fun s y => φ y * h s y) (S ×ˢ univ) := by
  rintro ⟨s, y⟩ ⟨hs, -⟩
  by_cases hy : |y| < a
  · have hmem : y ∈ Ioo (-a) a := ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hy⟩
    have hnhds : S ×ˢ Ioo (-a) a ∈ 𝓝[S ×ˢ univ] (s, y) :=
      mem_nhdsWithin.mpr ⟨univ ×ˢ Ioo (-a) a, isOpen_univ.prod isOpen_Ioo, ⟨trivial, hmem⟩,
        fun p hp => ⟨hp.2.1, hp.1.2⟩⟩
    have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => φ p.2) (S ×ˢ Ioo (-a) a) (s, y) :=
      (hφ.comp continuous_snd).continuousAt.continuousWithinAt
    have h2 := hh (s, y) ⟨hs, hmem⟩
    exact (h1.mul h2).mono_of_mem_nhdsWithin hnhds
  · push Not at hy
    have hopen : IsOpen {p : ℝ × ℝ | 2 < |p.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
    have hev : (Function.uncurry fun s y => φ y * h s y) =ᶠ[𝓝 (s, y)] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (by show 2 < |y|; linarith)] with p hp
      show φ p.2 * h p.1 p.2 = 0
      rw [hφ0 p.2 hp, zero_mul]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- **Classical solutions of `W_t = W_yy + F` on a strip.** -/
structure HeatStrip (T M M₁ Fm : ℝ) (W F : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ Icc (-(5 / 2)) (5 / 2))
  bdd : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc (-(5 / 2) : ℝ) (5 / 2), |W s y| ≤ M
  space : ∀ s ∈ Ioo 0 T, ContDiffOn ℝ 2 (W s) (Ioo (-3) 3)
  dy_cont : ContinuousOn (Function.uncurry (dSpace W)) (Ioo 0 T ×ˢ Ioo (-3) 3)
  dy_bdd : ∀ s ∈ Ioo 0 T, ∀ y ∈ Icc (-(5 / 2) : ℝ) (5 / 2), |dSpace W s y| ≤ M₁
  time : ∀ s ∈ Ioo 0 T, ∀ y ∈ Ioo (-3 : ℝ) 3, DifferentiableAt ℝ (fun r => W r y) s
  dt_cont : ContinuousOn (Function.uncurry (dTime W)) (Ioo 0 T ×ˢ Ioo (-3) 3)
  Fcont : ContinuousOn (Function.uncurry F) (Ioo 0 T ×ˢ Ioo (-3) 3)
  Fbdd : ∀ s ∈ Ioo 0 T, ∀ y ∈ Ioo (-3 : ℝ) 3, |F s y| ≤ Fm
  pde : ∀ s ∈ Ioo 0 T, ∀ y ∈ Ioo (-3 : ℝ) 3, dTime W s y = dSpace2 W s y + F s y

/-- **Lemma `hottempgradv5:localheat`, the unit estimate for the heat equation on a strip.** There
are universal constants `C₁, C₂` (the derivative bounds of the cutoff) such that every classical
solution of `W_t = W_yy + F` on `[0, T] × (-3, 3)`, `0 < T ≤ 1` (`HeatStrip`), with `|W| ≤ M`,
`|F| ≤ F_m` (and a qualitative bound on `W_y`), differentiable in `y` at `(T, 0)`, satisfies
`|W_y(T, 0)| ≤ M/√(πT) + (F_m + C₂M)·2√T/√π + 8000C₁MT`. The cutoff `χW` solves the heat equation
on the line with the source `χF + χ''W - 2∂_y(χ'W)`, whose divergence part is supported in
`1 ≤ |y| ≤ 2` (`heat_gradient_center`). -/
theorem heat_strip_gradient_I : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {T M M₁ Fm I₀ : ℝ} {W F : ℝ → ℝ → ℝ}, HeatStrip T M M₁ Fm W F → 0 < T → T ≤ 1 →
      (I₀ = M * (1 / √(π * T)) ∨ ∃ (L₀ : ℝ) (W₀' : ℝ → ℝ), 0 ≤ L₀ ∧
        (∀ y ∈ Ioo (-3 : ℝ) 3, HasDerivAt (W 0) (W₀' y) y ∧ |W₀' y| ≤ L₀) ∧ I₀ = L₀ + C₁ * M) →
      ∀ {W' : ℝ}, HasDerivAt (W T) W' 0 →
        |W'| ≤ I₀ + (Fm + C₂ * M) * (2 * √T / √π) + 8000 * (C₁ * M) * T := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hCb⟩ := cutoffR_deriv_bounds
  refine ⟨C₁, C₂, hC₁, hC₂, fun {T M M₁ Fm I₀ W F} hS hT hT1 hI {W'} hW' => ?_⟩
  set χ : ℝ → ℝ := cutoffR 1 with hχ
  set χ' : ℝ → ℝ := deriv (cutoffR 1) with hχ'
  set χ'' : ℝ → ℝ := deriv (deriv (cutoffR 1)) with hχ''
  have hχc : Continuous χ := (cutoffR_contDiff 1 0).continuous
  have hχ'c : Continuous χ' := cutoffR_continuous_deriv 1
  have hχ''c : Continuous χ'' := cutoffR_continuous_deriv2 1
  have hb1 : ∀ y, |χ' y| ≤ C₁ := fun y => by simpa using (hCb 1 one_pos y).1
  have hb2 : ∀ y, |χ'' y| ≤ C₂ := fun y => by simpa using (hCb 1 one_pos y).2
  have hz : ∀ y, 2 < |y| → χ y = 0 ∧ χ' y = 0 ∧ χ'' y = 0 := fun y hy =>
    cutoffR_all_zero one_pos (by linarith)
  have hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y => ⟨cutoffR_nonneg 1 y, cutoffR_le_one 1 y⟩
  have hin : ∀ y, |y| < 1 → χ' y = 0 := fun y hy => (cutoffR_deriv_eq_zero_inner one_pos hy).1
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hS.bdd 0 ⟨le_rfl, hT.le⟩ 0 ⟨by norm_num, by norm_num⟩)
  have hFm : 0 ≤ Fm := le_trans (abs_nonneg _) (hS.Fbdd (T / 2) ⟨by linarith, by linarith⟩ 0
    ⟨by norm_num, by norm_num⟩)
  have hM₁ : 0 ≤ M₁ := le_trans (abs_nonneg _) (hS.dy_bdd (T / 2) ⟨by linarith, by linarith⟩ 0
    ⟨by norm_num, by norm_num⟩)
  -- regularity of the slices
  have hWd : ∀ s ∈ Ioo 0 T, ∀ y ∈ Ioo (-3 : ℝ) 3, HasDerivAt (W s) (dSpace W s y) y :=
    fun s hs y hy => (((hS.space s hs).contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
      (by norm_num)).hasDerivAt
  have hWdd : ∀ s ∈ Ioo 0 T, ∀ y ∈ Ioo (-3 : ℝ) 3,
      HasDerivAt (fun z => dSpace W s z) (dSpace2 W s y) y := by
    intro s hs y hy
    have h1 : ContDiffOn ℝ 1 (deriv (W s)) (Ioo (-3) 3) :=
      (hS.space s hs).deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact ((h1.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  have hWc : ∀ s ∈ Ioo 0 T, ContinuousOn (W s) (Ioo (-3) 3) := fun s hs =>
    (hS.space s hs).continuousOn
  have hWdc : ∀ s ∈ Ioo 0 T, ContinuousOn (fun z => dSpace W s z) (Ioo (-3) 3) := fun s hs =>
    (hS.space s hs).continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hFc : ∀ s ∈ Ioo 0 T, ContinuousOn (F s) (Ioo (-3) 3) := fun s hs =>
    hS.Fcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hs, hy⟩
  -- the localized function and its source
  set w : ℝ → ℝ → ℝ := fun s y => χ y * W s y with hw
  set g : ℝ → ℝ → ℝ := fun s y => χ y * F s y + χ'' y * W s y with hg
  set k : ℝ → ℝ → ℝ := fun s y => χ' y * W s y with hk
  set kd : ℝ → ℝ → ℝ := fun s y => χ'' y * W s y + χ' y * dSpace W s y with hkd
  set f : ℝ → ℝ → ℝ := fun s y => g s y - 2 * kd s y with hf
  have hgb : ∀ s ∈ Ioo 0 T, ∀ y, |g s y| ≤ Fm + C₂ * M := by
    intro s hs y
    by_cases hy : |y| ≤ 2
    · have hy3 : y ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      have hy5 : y ∈ Icc (-(5 / 2) : ℝ) (5 / 2) :=
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      have e1 : |χ y * F s y| ≤ Fm := by
        rw [abs_mul, abs_of_nonneg (hχ01 y).1]
        calc χ y * |F s y| ≤ 1 * Fm :=
              mul_le_mul (hχ01 y).2 (hS.Fbdd s hs y hy3) (abs_nonneg _) zero_le_one
          _ = Fm := one_mul _
      have e2 : |χ'' y * W s y| ≤ C₂ * M := by
        rw [abs_mul]
        exact mul_le_mul (hb2 y) (hS.bdd s ⟨hs.1.le, hs.2.le⟩ y hy5) (abs_nonneg _) hC₂
      calc |g s y| ≤ |χ y * F s y| + |χ'' y * W s y| := abs_add_le _ _
        _ ≤ Fm + C₂ * M := add_le_add e1 e2
    · push Not at hy
      obtain ⟨h1, -, h3⟩ := hz y hy
      simp only [hg, h1, h3, zero_mul, add_zero, abs_zero]
      positivity
  have hkdb : ∀ s ∈ Ioo 0 T, ∀ y, |kd s y| ≤ C₂ * M + C₁ * M₁ := by
    intro s hs y
    by_cases hy : |y| ≤ 2
    · have hy5 : y ∈ Icc (-(5 / 2) : ℝ) (5 / 2) :=
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      calc |kd s y| ≤ |χ'' y * W s y| + |χ' y * dSpace W s y| := abs_add_le _ _
        _ ≤ C₂ * M + C₁ * M₁ := by
            rw [abs_mul, abs_mul]
            exact add_le_add
              (mul_le_mul (hb2 y) (hS.bdd s ⟨hs.1.le, hs.2.le⟩ y hy5) (abs_nonneg _) hC₂)
              (mul_le_mul (hb1 y) (hS.dy_bdd s hs y hy5) (abs_nonneg _) hC₁)
    · push Not at hy
      obtain ⟨-, h2, h3⟩ := hz y hy
      simp only [hkd, h2, h3, zero_mul, add_zero, abs_zero]
      positivity
  have hkb : ∀ s ∈ Ioo 0 T, ∀ y, |k s y| ≤ C₁ * M := by
    intro s hs y
    by_cases hy : |y| ≤ 2
    · have hy5 : y ∈ Icc (-(5 / 2) : ℝ) (5 / 2) :=
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      rw [abs_mul]
      exact mul_le_mul (hb1 y) (hS.bdd s ⟨hs.1.le, hs.2.le⟩ y hy5) (abs_nonneg _) hC₁
    · push Not at hy
      simp only [hk, (hz y hy).2.1, zero_mul, abs_zero]
      positivity
  -- the Duhamel hypotheses for the localized function
  have hdt : ∀ s y, dTime w s y = χ y * dTime W s y := by
    intro s y
    show deriv (fun r => χ y * W r y) s = χ y * deriv (fun r => W r y) s
    rw [deriv_const_mul_field']
  have hW5 : ContinuousOn (Function.uncurry W) (Ioo 0 T ×ˢ Ioo (-(5 / 2)) (5 / 2)) :=
    hS.cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hχ0 : ∀ y, 2 < |y| → χ y = 0 := fun y hy => (hz y hy).1
  have hχ'0 : ∀ y, 2 < |y| → χ' y = 0 := fun y hy => (hz y hy).2.1
  have hχ''0 : ∀ y, 2 < |y| → χ'' y = 0 := fun y hy => (hz y hy).2.2
  have H : DuhamelHyp 1 T M (Fm + C₂ * M + 2 * (C₂ * M + C₁ * M₁)) w f := by
    refine ⟨one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact continuousOn_cut_mul hχc hχ0 (a := 5 / 2) (by norm_num)
        (hS.cont.mono (prod_mono subset_rfl Ioo_subset_Icc_self))
    · intro s hs y
      by_cases hy : |y| ≤ 5 / 2
      · rw [abs_mul, abs_of_nonneg (hχ01 y).1]
        calc χ y * |W s y| ≤ 1 * M := mul_le_mul (hχ01 y).2
              (hS.bdd s hs y ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
              (abs_nonneg _) zero_le_one
          _ = M := one_mul _
      · push Not at hy
        show |χ y * W s y| ≤ M
        rw [hχ0 y (by linarith), zero_mul, abs_zero]; exact hM
    · intro s hs y
      by_cases hy : |y| < 3
      · exact (hS.time s hs y ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hy⟩).const_mul _
      · push Not at hy
        have e : (fun r => w r y) = fun _ => 0 := by
          funext r; show χ y * W r y = 0; rw [hχ0 y (by linarith), zero_mul]
        rw [e]; exact differentiableAt_const _
    · have e : Function.uncurry (dTime w) = Function.uncurry fun s y => χ y * dTime W s y := by
        funext p; exact hdt p.1 p.2
      rw [e]
      exact continuousOn_cut_mul hχc hχ0 (a := 3) (by norm_num) hS.dt_cont
    · intro s hs
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : |y| < 3
      · have hmem : y ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hy⟩
        exact (cutoffR_contDiff 1 2).contDiffAt.mul
          ((hS.space s hs).contDiffAt (isOpen_Ioo.mem_nhds hmem))
      · push Not at hy
        have hopen : IsOpen {z : ℝ | 2 < |z|} := isOpen_lt continuous_const continuous_abs
        have hev : w s =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds (by show 2 < |y|; linarith)] with z hz'
          show χ z * W s z = 0
          rw [hχ0 z hz', zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    · have h1 := continuousOn_cut_mul hχc hχ0 (a := 3) (by norm_num) hS.Fcont
      have h2 := continuousOn_cut_mul hχ''c hχ''0 (a := 5 / 2) (by norm_num) hW5
      have h3 := continuousOn_cut_mul hχ'c hχ'0 (a := 3) (by norm_num) hS.dy_cont
      have e : Function.uncurry f = fun p : ℝ × ℝ =>
          (Function.uncurry (fun s y => χ y * F s y) p + Function.uncurry (fun s y => χ'' y * W s y) p)
          - 2 * (Function.uncurry (fun s y => χ'' y * W s y) p +
            Function.uncurry (fun s y => χ' y * dSpace W s y) p) := by
        funext p; rfl
      rw [e]
      exact (h1.add h2).sub (continuousOn_const.mul (h2.add h3))
    · intro s hs y
      have h1 := hgb s hs y
      have h2 := hkdb s hs y
      calc |f s y| ≤ |g s y| + |2 * kd s y| := abs_sub _ _
        _ = |g s y| + 2 * |kd s y| := by rw [abs_mul, abs_two]
        _ ≤ Fm + C₂ * M + 2 * (C₂ * M + C₁ * M₁) := by linarith
    · intro s hs y
      rw [hdt s y, one_mul]
      by_cases hy : |y| < 3
      · have hmem : y ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hy⟩
        -- the first derivative of `χW` near `y`
        have hd1 : deriv (w s) =ᶠ[𝓝 y] fun z => χ' z * W s z + χ z * dSpace W s z := by
          filter_upwards [isOpen_Ioo.mem_nhds hmem] with z hz'
          exact ((cutoffR_hasDerivAt' 1 z).mul (hWd s hs z hz')).deriv
        have hd2 : HasDerivAt (fun z => χ' z * W s z + χ z * dSpace W s z)
            ((χ'' y * W s y + χ' y * dSpace W s y) + (χ' y * dSpace W s y + χ y * dSpace2 W s y)) y :=
          ((cutoffR_hasDerivAt'' 1 y).mul (hWd s hs y hmem)).add
            ((cutoffR_hasDerivAt' 1 y).mul (hWdd s hs y hmem))
        have hds2 : dSpace2 w s y = (χ'' y * W s y + χ' y * dSpace W s y) +
            (χ' y * dSpace W s y + χ y * dSpace2 W s y) := by
          show deriv (deriv (w s)) y = _
          rw [hd1.deriv_eq, hd2.deriv]
        rw [hds2, hS.pde s hs y hmem]
        simp only [hf, hg, hkd]
        ring
      · push Not at hy
        obtain ⟨h1, h2, h3⟩ := hz y (by linarith)
        have hopen : IsOpen {z : ℝ | 2 < |z|} := isOpen_lt continuous_const continuous_abs
        have hev : w s =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds (by show 2 < |y|; linarith)] with z hz'
          show χ z * W s z = 0
          rw [hχ0 z hz', zero_mul]
        have hds2 : dSpace2 w s y = 0 := by
          show deriv (deriv (w s)) y = 0
          have h4 : deriv (w s) =ᶠ[𝓝 y] deriv (fun _ : ℝ => (0 : ℝ)) := hev.deriv
          rw [h4.deriv_eq]
          simp
        rw [hds2, h1]
        simp only [hf, hg, hkd, h1, h2, h3]
        ring
  -- apply the line estimate
  have hgc : ∀ s ∈ Ioo 0 T, Continuous (g s) := fun s hs =>
    (continuous_cut_mul hχc hχ0 (a := 3) (by norm_num) (hFc s hs)).add
      (continuous_cut_mul hχ''c hχ''0 (a := 3) (by norm_num) (hWc s hs))
  have hkc : ∀ s ∈ Ioo 0 T, Continuous (k s) := fun s hs =>
    continuous_cut_mul hχ'c hχ'0 (a := 3) (by norm_num) (hWc s hs)
  have hkdc : ∀ s ∈ Ioo 0 T, Continuous (kd s) := fun s hs =>
    (continuous_cut_mul hχ''c hχ''0 (a := 3) (by norm_num) (hWc s hs)).add
      (continuous_cut_mul hχ'c hχ'0 (a := 3) (by norm_num) (hWdc s hs))
  have hkdd : ∀ s ∈ Ioo 0 T, ∀ η, HasDerivAt (k s) (kd s η) η := by
    intro s hs η
    by_cases hη : |η| < 3
    · have hmem : η ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [neg_abs_le η], lt_of_le_of_lt (le_abs_self η) hη⟩
      exact (cutoffR_hasDerivAt'' 1 η).mul (hWd s hs η hmem)
    · push Not at hη
      obtain ⟨-, h2, h3⟩ := hz η (by linarith)
      have hopen : IsOpen {z : ℝ | 2 < |z|} := isOpen_lt continuous_const continuous_abs
      have hev : k s =ᶠ[𝓝 η] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds (by show 2 < |η|; linarith)] with z hz'
        show χ' z * W s z = 0
        rw [hχ'0 z hz', zero_mul]
      have e : kd s η = 0 := by simp only [hkd, h2, h3, zero_mul, add_zero]
      rw [e]
      exact (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq hev
  have hsupp : ∀ s ∈ Ioo 0 T, ∀ η, (|η| < 1 ∨ 2 < |η|) → k s η = 0 := by
    intro s hs η hη
    rcases hη with h | h
    · show χ' η * W s η = 0; rw [hin η h, zero_mul]
    · show χ' η * W s η = 0; rw [hχ'0 η h, zero_mul]
  have hw'T : HasDerivAt (w T) W' 0 := by
    have hev : w T =ᶠ[𝓝 0] W T := by
      filter_upwards [cutoffR_eventually_one one_pos (by norm_num : |(0 : ℝ)| < 1)] with z hz'
      show cutoffR 1 z * W T z = W T z
      rw [hz', one_mul]
    exact hW'.congr_of_eventuallyEq hev
  have hI0 : 0 ≤ I₀ := by
    rcases hI with h | ⟨L₀, W₀', hL₀, -, h⟩
    · rw [h]; positivity
    · rw [h]; positivity
  have hw0c : Continuous (w 0) := DuhamelHyp.slice H.cont ⟨le_rfl, hT.le⟩
  have hw0b : ∀ y, |w 0 y| ≤ M := H.bdd 0 ⟨le_rfl, hT.le⟩
  have hI₀ : ∀ y, |y| ≤ 1 / 2 → |(∫ η, heatKernel (1 * T) (y - η) * w 0 η) -
      ∫ η, heatKernel (1 * T) (0 - η) * w 0 η| ≤ I₀ * |y| := by
    rcases hI with h | ⟨L₀, W₀', hL₀, hW₀, h⟩
    · intro y _
      have h' := heatSG_lipschitz hT hw0c.aestronglyMeasurable hw0b y 0
      simp only [heatSG, one_mul, sub_zero] at h' ⊢
      rw [h]; exact h'
    · -- the cutoff of the initial datum is `(L₀ + C₁M)`-Lipschitz
      have hd : ∀ y, HasDerivAt (w 0)
          (if |y| < 3 then χ' y * W 0 y + χ y * W₀' y else 0) y := by
        intro y
        by_cases hy : |y| < 3
        · rw [if_pos hy]
          have hmem : y ∈ Ioo (-3 : ℝ) 3 :=
            ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hy⟩
          exact (cutoffR_hasDerivAt' 1 y).mul (hW₀ y hmem).1
        · rw [if_neg hy]
          push Not at hy
          have hopen : IsOpen {z : ℝ | 2 < |z|} := isOpen_lt continuous_const continuous_abs
          have hev : w 0 =ᶠ[𝓝 y] fun _ => 0 := by
            filter_upwards [hopen.mem_nhds (by show 2 < |y|; linarith)] with z hz'
            show χ z * W 0 z = 0
            rw [hχ0 z hz', zero_mul]
          exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
      have hbd : ∀ y, |(if |y| < 3 then χ' y * W 0 y + χ y * W₀' y else 0)| ≤ L₀ + C₁ * M := by
        intro y
        by_cases hy : |y| < 3
        · rw [if_pos hy]
          have hmem : y ∈ Ioo (-3 : ℝ) 3 :=
            ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hy⟩
          by_cases hy2 : |y| ≤ 2
          · have hy5 : y ∈ Icc (-(5 / 2) : ℝ) (5 / 2) :=
              ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
            have e1 : |χ' y * W 0 y| ≤ C₁ * M := by
              rw [abs_mul]
              exact mul_le_mul (hb1 y) (hS.bdd 0 ⟨le_rfl, hT.le⟩ y hy5) (abs_nonneg _) hC₁
            have e2 : |χ y * W₀' y| ≤ L₀ := by
              rw [abs_mul, abs_of_nonneg (hχ01 y).1]
              calc χ y * |W₀' y| ≤ 1 * L₀ :=
                    mul_le_mul (hχ01 y).2 (hW₀ y hmem).2 (abs_nonneg _) zero_le_one
                _ = L₀ := one_mul _
            calc |χ' y * W 0 y + χ y * W₀' y| ≤ |χ' y * W 0 y| + |χ y * W₀' y| := abs_add_le _ _
              _ ≤ C₁ * M + L₀ := add_le_add e1 e2
              _ = L₀ + C₁ * M := by ring
          · push Not at hy2
            obtain ⟨h1, h2, -⟩ := hz y hy2
            rw [h1, h2, zero_mul, zero_mul, add_zero, abs_zero]
            positivity
        · rw [if_neg hy, abs_zero]; positivity
      have hLip : ∀ a b, |w 0 a - w 0 b| ≤ (L₀ + C₁ * M) * |a - b| := by
        intro a b
        have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w 0)
          (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact hbd x)
          convex_univ (mem_univ b) (mem_univ a)
        simpa [Real.norm_eq_abs] using this
      intro y _
      rw [h]
      exact heatSG_lip_of_lip hT hw0c hw0b hLip y
  exact heat_gradient_center_I H hT hT1 (fun s _ η => rfl) hgc hgb hkc hkdd hkdc hkb hkdb hsupp
    hI0 hI₀ hw'T

/-- **The unit estimate for the heat equation on a strip** with the initial term `M/√(πT)`. -/
theorem heat_strip_gradient : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {T M M₁ Fm : ℝ} {W F : ℝ → ℝ → ℝ}, HeatStrip T M M₁ Fm W F → 0 < T → T ≤ 1 →
      ∀ {W' : ℝ}, HasDerivAt (W T) W' 0 →
        |W'| ≤ M * (1 / √(π * T)) + (Fm + C₂ * M) * (2 * √T / √π) + 8000 * (C₁ * M) * T := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := heat_strip_gradient_I
  exact ⟨C₁, C₂, hC₁, hC₂, fun hS hT hT1 => h hS hT hT1 (Or.inl rfl)⟩

end Localize

/-! ### The affine characteristic and the time change (drift equations) -/

section Characteristic

/-- **A global time change**: for a continuous `κ ≥ κ₀ > 0`, `ϑ(t) = ∫_0^tκ` is an increasing
bijection of `ℝ` with a continuous inverse `τ`, and `τ' = 1/κ(τ)`. -/
theorem time_change {κ : ℝ → ℝ} (hκc : Continuous κ) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : ∀ t, κ₀ ≤ κ t) :
    ∃ ϑ τ : ℝ → ℝ, (∀ t, HasDerivAt ϑ (κ t) t) ∧ ϑ 0 = 0 ∧ StrictMono ϑ ∧ Continuous τ ∧
      (∀ t, τ (ϑ t) = t) ∧ (∀ s, ϑ (τ s) = s) ∧ (∀ s, HasDerivAt τ (κ (τ s))⁻¹ s) := by
  set ϑ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, κ r with hϑ
  have hd : ∀ t, HasDerivAt ϑ (κ t) t := fun t => (hκc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hdiff : Differentiable ℝ ϑ := fun t => (hd t).differentiableAt
  have hmono : StrictMono ϑ := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]; linarith [hκ t]
  have hlow : ∀ x y, x ≤ y → κ₀ * (y - x) ≤ ϑ y - ϑ x := by
    intro x y hxy
    refine Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun t _ => ?_) x (mem_univ _) y (mem_univ _) hxy
    rw [(hd t).deriv]; exact hκ t
  have h0 : ϑ 0 = 0 := by simp [hϑ]
  have htop : Tendsto ϑ atTop atTop := by
    have hev : ∀ᶠ t in atTop, κ₀ * t ≤ ϑ t := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hlow 0 t ht
      rw [h0] at this; linarith
    exact tendsto_atTop_mono' atTop hev (tendsto_id.const_mul_atTop hκ₀)
  have hbot : Tendsto ϑ atBot atBot := by
    have hev : ∀ᶠ t in atBot, ϑ t ≤ κ₀ * t := by
      filter_upwards [eventually_le_atBot 0] with t ht
      have := hlow t 0 ht
      rw [h0] at this; linarith
    exact tendsto_atBot_mono' atBot hev (tendsto_id.const_mul_atBot hκ₀)
  have hsurj : Function.Surjective ϑ := hdiff.continuous.surjective htop hbot
  set e := StrictMono.orderIsoOfSurjective ϑ hmono hsurj with he
  refine ⟨ϑ, e.symm, hd, h0, hmono, e.symm.continuous, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · exact StrictMono.orderIsoOfSurjective_symm_apply_self ϑ hmono hsurj t
  · exact StrictMono.orderIsoOfSurjective_self_symm_apply ϑ hmono hsurj s
  · have hne : κ (e.symm s) ≠ 0 := by linarith [hκ (e.symm s)]
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd (e.symm s)) hne
      (Eventually.of_forall fun y => StrictMono.orderIsoOfSurjective_self_symm_apply ϑ hmono hsurj y)

/-- **The affine characteristic coefficients**: `m(t) = exp∫_T^t b₁`, `h(t) = m(t)∫_T^t b₀/m`
solve `m' = b₁m`, `h' = b₀ + b₁h` with `m(T) = 1`, `h(T) = 0`. -/
theorem char_coeffs {b₀ b₁ : ℝ → ℝ} (hb₀ : Continuous b₀) (hb₁ : Continuous b₁) (T : ℝ) :
    ∃ m h : ℝ → ℝ, (∀ t, 0 < m t) ∧ m T = 1 ∧ h T = 0 ∧
      (∀ t, HasDerivAt m (b₁ t * m t) t) ∧ (∀ t, HasDerivAt h (b₀ t + b₁ t * h t) t) ∧
      (∀ t, m t = Real.exp (∫ r in T..t, b₁ r)) ∧
      (∀ t, h t = m t * ∫ r in T..t, b₀ r / m r) := by
  set m : ℝ → ℝ := fun t => Real.exp (∫ r in T..t, b₁ r) with hm
  have hmpos : ∀ t, 0 < m t := fun t => Real.exp_pos _
  have hmd : ∀ t, HasDerivAt m (b₁ t * m t) t := by
    intro t
    have h1 := (hb₁.integral_hasStrictDerivAt T t).hasDerivAt
    have h2 := h1.exp
    simp only [hm]
    convert h2 using 1; ring
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun t => (hmd t).continuousAt
  have hq : Continuous fun r => b₀ r / m r := hb₀.div hmc fun r => (hmpos r).ne'
  set h : ℝ → ℝ := fun t => m t * ∫ r in T..t, b₀ r / m r with hh
  refine ⟨m, h, hmpos, by simp [hm], by simp [hh], hmd, fun t => ?_, fun t => rfl, fun t => rfl⟩
  have h3 := (hq.integral_hasStrictDerivAt T t).hasDerivAt
  have h4 := (hmd t).mul h3
  simp only [hh]
  convert h4 using 1
  have e : m t * (b₀ t / m t) = b₀ t := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self (hmpos t).ne', mul_one]
  rw [e]; ring

/-- **Joint differentiability from continuous partial derivatives** (via
`hasStrictFDerivAt_uncurry_coprod`). -/
theorem hasFDerivAt_uncurry_of_partials {U Ut Ux : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (ht : ∀ p ∈ S, HasDerivAt (fun r => U r p.2) (Ut p.1 p.2) p.1)
    (hx : ∀ p ∈ S, HasDerivAt (U p.1) (Ux p.1 p.2) p.2)
    (hct : ContinuousOn (Function.uncurry Ut) S) (hcx : ContinuousOn (Function.uncurry Ux) S)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    HasFDerivAt (Function.uncurry U) ((Ut p.1 p.2 • ContinuousLinearMap.id ℝ ℝ).coprod
      (Ux p.1 p.2 • ContinuousLinearMap.id ℝ ℝ)) p := by
  set f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun a b => Ut a b • ContinuousLinearMap.id ℝ ℝ with hf₁
  set f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun a b => Ux a b • ContinuousLinearMap.id ℝ ℝ with hf₂
  have hspan : ∀ c : ℝ, ContinuousLinearMap.toSpanSingleton ℝ c = c • ContinuousLinearMap.id ℝ ℝ :=
    fun c => ContinuousLinearMap.ext_ring (by simp)
  have hS' : S ∈ 𝓝 p := hS.mem_nhds hp
  have h := hasStrictFDerivAt_uncurry_coprod (f := U) (f₁ := f₁) (f₂ := f₂) (u := p)
    (Filter.mem_of_superset hS' fun v hv => by
      have := (ht v hv).hasFDerivAt
      rw [hspan] at this
      exact this)
    (Filter.mem_of_superset hS' fun v hv => by
      have := (hx v hv).hasFDerivAt
      rw [hspan] at this
      exact this)
    ((hct.continuousAt hS').smul continuousAt_const)
    ((hcx.continuousAt hS').smul continuousAt_const)
  exact h.hasFDerivAt

/-- The chain rule along a curve through the joint derivative. -/
lemma uncurry_comp_hasDerivAt {U Ut Ux : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (ht : ∀ p ∈ S, HasDerivAt (fun r => U r p.2) (Ut p.1 p.2) p.1)
    (hx : ∀ p ∈ S, HasDerivAt (U p.1) (Ux p.1 p.2) p.2)
    (hct : ContinuousOn (Function.uncurry Ut) S) (hcx : ContinuousOn (Function.uncurry Ux) S)
    {a b : ℝ → ℝ} {a' b' r : ℝ} (ha : HasDerivAt a a' r) (hb : HasDerivAt b b' r)
    (hp : (a r, b r) ∈ S) :
    HasDerivAt (fun r => U (a r) (b r)) (Ut (a r) (b r) * a' + Ux (a r) (b r) * b') r := by
  have hF := hasFDerivAt_uncurry_of_partials hS ht hx hct hcx hp
  have hc : HasDerivAt (fun r => (a r, b r)) (a', b') r := ha.prodMk hb
  have h := hF.comp_hasDerivAt r hc
  have e : (fun r => U (a r) (b r)) = Function.uncurry U ∘ fun r => (a r, b r) := rfl
  rw [e]
  convert h using 1
  show _ = (Ut (a r) (b r) • ContinuousLinearMap.id ℝ ℝ) a' +
    (Ux (a r) (b r) • ContinuousLinearMap.id ℝ ℝ) b'
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

lemma exp_bounds_small {I : ℝ} (hI : |I| ≤ 1 / 40) :
    39 / 40 ≤ Real.exp I ∧ Real.exp I ≤ 40 / 39 := by
  have h1 := (abs_le.mp hI).1
  have h2 := (abs_le.mp hI).2
  refine ⟨by linarith [Real.add_one_le_exp I], ?_⟩
  have h3 : 39 / 40 ≤ Real.exp (-I) := by linarith [Real.add_one_le_exp (-I)]
  have h4 : Real.exp I * Real.exp (-I) = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp I := Real.exp_pos _
  nlinarith

/-- **Classical solutions of the drift equation** `U_t = dU_xx - (b₀ + b₁x)U_x + F` on
`[0, T] × (-4, 4)`. -/
structure DriftStrip (T d M M₁ Fm : ℝ) (b₀ b₁ : ℝ → ℝ) (U F : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ Icc (-4) 4)
  bdd : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc (-4 : ℝ) 4, |U s x| ≤ M
  space : ∀ s ∈ Ioo 0 T, ContDiffOn ℝ 2 (U s) (Ioo (-4) 4)
  dx_cont : ContinuousOn (Function.uncurry (dSpace U)) (Ioo 0 T ×ˢ Ioo (-4) 4)
  dx_bdd : ∀ s ∈ Ioo 0 T, ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), |dSpace U s x| ≤ M₁
  time : ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo (-4 : ℝ) 4, HasDerivAt (fun r => U r x) (dTime U s x) s
  dt_cont : ContinuousOn (Function.uncurry (dTime U)) (Ioo 0 T ×ˢ Ioo (-4) 4)
  Fcont : ContinuousOn (Function.uncurry F) (Ioo 0 T ×ˢ Ioo (-4) 4)
  Fbdd : ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo (-4 : ℝ) 4, |F s x| ≤ Fm
  pde : ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo (-4 : ℝ) 4,
    dTime U s x = d * dSpace2 U s x - (b₀ s + b₁ s * x) * dSpace U s x + F s x

set_option maxHeartbeats 1600000 in
/-- **Lemma `hottempgradv5:localheat`, equation `hottempgradv5:affineunit`: the unit estimate for
the drift equation.** There are universal constants `C₁, C₂` such that every classical solution
of `U_t = dU_xx - (b₀(t) + b₁(t)x)U_x + F` on `[0, T] × (-4, 4)` with `|b₀|, |b₁| ≤ 1/40`,
`0 < T ≤ 1`, `dT ≤ 1/2`, `|U| ≤ M`, `|F| ≤ F_m`, differentiable in `x` at `(T, 0)`, satisfies
`|U_x(T, 0)| ≤ M/√(πΘ) + (2F_m/d + C₂M)·2√Θ/√π + 8000C₁MΘ` for some `Θ ∈ [dT/2, 1]`. The affine
characteristic `φ = m(t)y + h(t)` (`m' = b₁m`, `h' = b₀ + b₁h`, `φ(T, y) = y`) removes the drift,
and the time change `dϑ = dm^{-2}dt` normalizes the diffusion (`heat_strip_gradient`). -/
theorem drift_strip_gradient_I : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {T d M M₁ Fm c : ℝ} {b₀ b₁ : ℝ → ℝ} {U F : ℝ → ℝ → ℝ},
      DriftStrip T d M M₁ Fm b₀ b₁ U F → Continuous b₀ → Continuous b₁ →
      (∀ t ∈ Icc 0 T, |b₀ t| ≤ c ∧ |b₁ t| ≤ c) → c ≤ 1 / 40 →
      0 < T → T ≤ 1 → 0 < d → d * T ≤ 1 / 2 →
      ∀ {U' : ℝ}, HasDerivAt (U T) U' 0 →
        ∃ Θ : ℝ, d * T / 2 ≤ Θ ∧ Θ ≤ 1 ∧ ∀ I₀ : ℝ,
          (I₀ = M * (1 / √(π * Θ)) ∨ ∃ (L₀ : ℝ) (U₀' : ℝ → ℝ), 0 ≤ L₀ ∧
            (∀ x ∈ Ioo (-4 : ℝ) 4, HasDerivAt (U 0) (U₀' x) x ∧ |U₀' x| ≤ L₀) ∧
            I₀ = 40 / 39 * L₀ + C₁ * M) →
          |U'| ≤ I₀ + (2 * Fm / d + C₂ * M) * (2 * √Θ / √π) + 8000 * (C₁ * M) * Θ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hheat⟩ := heat_strip_gradient_I
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro T d M M₁ Fm c b₀ b₁ U F hD hb₀ hb₁ hbc hc hT hT1 hd hdT U' hU'
  obtain ⟨m, h, hmpos, hmT, hhT, hmd, hhd, hmdef, hhdef⟩ := char_coeffs hb₀ hb₁ T
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun t => (hmd t).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hhd t).continuousAt
  -- bounds for the characteristic coefficients on `[0, T]`
  have huIoc : ∀ t ∈ Icc 0 T, ∀ x ∈ Set.uIoc T t, x ∈ Icc 0 T := by
    intro t ht x hx
    rw [Set.uIoc_of_ge ht.2] at hx
    exact ⟨by linarith [hx.1, ht.1], hx.2⟩
  have hdist : ∀ t ∈ Icc 0 T, |t - T| ≤ 1 := by
    intro t ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hm_b : ∀ t ∈ Icc 0 T, 39 / 40 ≤ m t ∧ m t ≤ 40 / 39 := by
    intro t ht
    rw [hmdef t]
    apply exp_bounds_small
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := c) (f := b₁) (a := T) (b := t)
      fun x hx => by rw [Real.norm_eq_abs]; exact (hbc x (huIoc t ht x hx)).2
    rw [Real.norm_eq_abs] at this
    have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hbc T ⟨hT.le, le_rfl⟩).1
    calc |∫ r in T..t, b₁ r| ≤ c * |t - T| := this
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (hdist t ht) hc0
      _ ≤ 1 / 40 := by linarith
  have hh_b : ∀ t ∈ Icc 0 T, |h t| ≤ 1 / 30 := by
    intro t ht
    rw [hhdef t, abs_mul, abs_of_pos (hmpos t)]
    have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hbc T ⟨hT.le, le_rfl⟩).1
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (C := c * (40 / 39))
      (f := fun r => b₀ r / m r) (a := T) (b := t) fun x hx => by
        have hx' := huIoc t ht x hx
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hmpos x), div_le_iff₀ (hmpos x)]
        have h1 := (hbc x hx').1
        have h2 := (hm_b x hx').1
        nlinarith
    rw [Real.norm_eq_abs] at hI
    have hI' : |∫ r in T..t, b₀ r / m r| ≤ 1 / 39 := by
      calc |∫ r in T..t, b₀ r / m r| ≤ c * (40 / 39) * |t - T| := hI
        _ ≤ c * (40 / 39) * 1 := mul_le_mul_of_nonneg_left (hdist t ht) (by positivity)
        _ ≤ 1 / 39 := by nlinarith
    have hm1 := (hm_b t ht).2
    calc m t * |∫ r in T..t, b₀ r / m r| ≤ 40 / 39 * (1 / 39) :=
          mul_le_mul hm1 hI' (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 30 := by norm_num
  -- the domain of the characteristic
  have hφ : ∀ t ∈ Icc 0 T, ∀ y, |y| ≤ 3 → |m t * y + h t| ≤ 7 / 2 := by
    intro t ht y hy
    have h1 := hm_b t ht
    have h2 := hh_b t ht
    calc |m t * y + h t| ≤ |m t * y| + |h t| := abs_add_le _ _
      _ = m t * |y| + |h t| := by rw [abs_mul, abs_of_pos (hmpos t)]
      _ ≤ 40 / 39 * 3 + 1 / 30 := add_le_add (mul_le_mul h1.2 hy (abs_nonneg _) (by norm_num)) h2
      _ ≤ 7 / 2 := by norm_num
  -- the clamp and the time change
  set cl : ℝ → ℝ := fun t => max 0 (min t T) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclI : ∀ t, cl t ∈ Icc 0 T := fun t => ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hclid : ∀ t ∈ Icc 0 T, cl t = t := fun t ht => by
    simp only [hcl, min_eq_left ht.2, max_eq_right ht.1]
  set κ : ℝ → ℝ := fun t => d / m (cl t) ^ 2 with hκ
  have hκc : Continuous κ := continuous_const.div ((hmc.comp hclc).pow 2)
    fun t => (pow_pos (hmpos _) 2).ne'
  have hκlo : ∀ t, d / 2 ≤ κ t := by
    intro t
    have h1 := hm_b (cl t) (hclI t)
    show d / 2 ≤ d / m (cl t) ^ 2
    rw [div_le_div_iff₀ (by norm_num) (pow_pos (hmpos _) 2)]
    have h2 : m (cl t) ^ 2 ≤ 2 := by nlinarith [h1.1, h1.2]
    nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]
  have hκhi : ∀ t, κ t ≤ 2 * d := by
    intro t
    have h1 := hm_b (cl t) (hclI t)
    show d / m (cl t) ^ 2 ≤ 2 * d
    rw [div_le_iff₀ (pow_pos (hmpos _) 2)]
    have h2 : 1 / 2 ≤ m (cl t) ^ 2 := by nlinarith [h1.1, h1.2]
    nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]
  obtain ⟨ϑ, τ, hϑd, hϑ0, hϑmono, hτc, hτϑ, hϑτ, hτd⟩ := time_change hκc (by linarith) hκlo
  set Θ := ϑ T with hΘ
  have hϑdiff : Differentiable ℝ ϑ := fun t => (hϑd t).differentiableAt
  have hΘlo : d * T / 2 ≤ Θ := by
    have := Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hϑdiff.continuous.continuousOn
      hϑdiff.differentiableOn (fun t _ => by rw [(hϑd t).deriv]; exact hκlo t) 0 (mem_univ _)
      T (mem_univ _) hT.le
    rw [hϑ0] at this; linarith
  have hΘhi : Θ ≤ 1 := by
    have := Convex.image_sub_le_mul_sub_of_deriv_le convex_univ hϑdiff.continuous.continuousOn
      hϑdiff.differentiableOn (fun t _ => by rw [(hϑd t).deriv]; exact hκhi t) 0 (mem_univ _)
      T (mem_univ _) hT.le
    rw [hϑ0] at this; linarith
  have hΘpos : 0 < Θ := by nlinarith
  have hτ0 : τ 0 = 0 := by have := hτϑ 0; rwa [hϑ0] at this
  have hτΘ : τ Θ = T := hτϑ T
  have hτI : ∀ r ∈ Icc 0 Θ, τ r ∈ Icc 0 T := by
    intro r hr
    constructor
    · rw [← hϑmono.le_iff_le, hϑτ, hϑ0]; exact hr.1
    · rw [← hϑmono.le_iff_le, hϑτ]; exact hr.2
  have hτIoo : ∀ r ∈ Ioo 0 Θ, τ r ∈ Ioo 0 T := by
    intro r hr
    constructor
    · rw [← hϑmono.lt_iff_lt, hϑτ, hϑ0]; exact hr.1
    · rw [← hϑmono.lt_iff_lt, hϑτ]; exact hr.2
  have hτd' : ∀ r ∈ Ioo 0 Θ, HasDerivAt τ (m (τ r) ^ 2 / d) r := by
    intro r hr
    have h1 := hτd r
    have e : (κ (τ r))⁻¹ = m (τ r) ^ 2 / d := by
      show (d / m (cl (τ r)) ^ 2)⁻¹ = _
      rw [hclid (τ r) (Ioo_subset_Icc_self (hτIoo r hr)), inv_div]
    rw [e] at h1; exact h1
  -- the transformed function
  set φ : ℝ → ℝ → ℝ := fun r y => m (τ r) * y + h (τ r) with hφdef
  set Wt : ℝ → ℝ → ℝ := fun r y => U (τ r) (φ r y) with hWt
  set Ft : ℝ → ℝ → ℝ := fun r y => m (τ r) ^ 2 / d * F (τ r) (φ r y) with hFt
  set G : ℝ × ℝ → ℝ × ℝ := fun p => (τ p.1, φ p.1 p.2) with hG
  have hmτc : Continuous fun r => m (τ r) := hmc.comp hτc
  have hhτc : Continuous fun r => h (τ r) := hhc.comp hτc
  have hGc : Continuous G := (hτc.comp continuous_fst).prodMk
    (((hmτc.comp continuous_fst).mul continuous_snd).add (hhτc.comp continuous_fst))
  have hφ4 : ∀ r ∈ Icc 0 Θ, ∀ y ∈ Ioo (-3 : ℝ) 3, φ r y ∈ Ioo (-4 : ℝ) 4 := by
    intro r hr y hy
    have := hφ (τ r) (hτI r hr) y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
  have hφ72 : ∀ r ∈ Icc 0 Θ, ∀ y ∈ Icc (-(5 / 2) : ℝ) (5 / 2), φ r y ∈ Icc (-(7 / 2) : ℝ) (7 / 2) := by
    intro r hr y hy
    have := hφ (τ r) (hτI r hr) y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    exact abs_le.mp this
  -- spatial derivatives of `U`
  have hUx : ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo (-4 : ℝ) 4, HasDerivAt (U s) (dSpace U s x) x :=
    fun s hs x hx => (((hD.space s hs).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt
  have hUxx : ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (fun z => dSpace U s z) (dSpace2 U s x) x := by
    intro s hs x hx
    have h1 : ContDiffOn ℝ 1 (deriv (U s)) (Ioo (-4) 4) :=
      (hD.space s hs).deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact ((h1.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have haff : ∀ r y, HasDerivAt (fun z => m (τ r) * z + h (τ r)) (m (τ r)) y := fun r y => by
    simpa using ((hasDerivAt_id y).const_mul (m (τ r))).add_const (h (τ r))
  -- spatial derivatives of `Wt`
  have hWx : ∀ r ∈ Ioo 0 Θ, ∀ y ∈ Ioo (-3 : ℝ) 3,
      HasDerivAt (Wt r) (dSpace U (τ r) (φ r y) * m (τ r)) y := fun r hr y hy =>
    (hUx (τ r) (hτIoo r hr) (φ r y) (hφ4 r (Ioo_subset_Icc_self hr) y hy)).comp y (haff r y)
  have hWxx : ∀ r ∈ Ioo 0 Θ, ∀ y ∈ Ioo (-3 : ℝ) 3,
      HasDerivAt (fun z => dSpace U (τ r) (φ r z) * m (τ r))
        (dSpace2 U (τ r) (φ r y) * m (τ r) * m (τ r)) y := fun r hr y hy =>
    ((hUxx (τ r) (hτIoo r hr) (φ r y) (hφ4 r (Ioo_subset_Icc_self hr) y hy)).comp y
      (haff r y)).mul_const (m (τ r))
  have hdSW : ∀ r ∈ Ioo 0 Θ, ∀ y ∈ Ioo (-3 : ℝ) 3,
      dSpace Wt r y = dSpace U (τ r) (φ r y) * m (τ r) := fun r hr y hy => (hWx r hr y hy).deriv
  have hdS2W : ∀ r ∈ Ioo 0 Θ, ∀ y ∈ Ioo (-3 : ℝ) 3,
      dSpace2 Wt r y = dSpace2 U (τ r) (φ r y) * m (τ r) * m (τ r) := by
    intro r hr y hy
    have hev : deriv (Wt r) =ᶠ[𝓝 y] fun z => dSpace U (τ r) (φ r z) * m (τ r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact (hWx r hr z hz).deriv
    show deriv (deriv (Wt r)) y = _
    rw [hev.deriv_eq, (hWxx r hr y hy).deriv]
  -- the time derivative of `Wt`
  set S : Set (ℝ × ℝ) := Ioo 0 T ×ˢ Ioo (-4) 4 with hSdef
  have hSo : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  set Vt : ℝ → ℝ → ℝ := fun r y => dTime U (τ r) (φ r y) * (m (τ r) ^ 2 / d) +
    dSpace U (τ r) (φ r y) * (b₁ (τ r) * m (τ r) * (m (τ r) ^ 2 / d) * y +
      (b₀ (τ r) + b₁ (τ r) * h (τ r)) * (m (τ r) ^ 2 / d)) with hVt
  have hWt_t : ∀ r ∈ Ioo 0 Θ, ∀ y ∈ Ioo (-3 : ℝ) 3, HasDerivAt (fun r' => Wt r' y) (Vt r y) r := by
    intro r hr y hy
    have ha := hτd' r hr
    have hb : HasDerivAt (fun r' => m (τ r') * y + h (τ r'))
        (b₁ (τ r) * m (τ r) * (m (τ r) ^ 2 / d) * y +
          (b₀ (τ r) + b₁ (τ r) * h (τ r)) * (m (τ r) ^ 2 / d)) r :=
      (((hmd (τ r)).comp r ha).mul_const y).add ((hhd (τ r)).comp r ha)
    exact uncurry_comp_hasDerivAt hSo (fun p hp => hD.time p.1 hp.1 p.2 hp.2)
      (fun p hp => hUx p.1 hp.1 p.2 hp.2) hD.dt_cont hD.dx_cont ha hb
      ⟨hτIoo r hr, hφ4 r (Ioo_subset_Icc_self hr) y hy⟩
  have hdTW : ∀ r ∈ Ioo 0 Θ, ∀ y ∈ Ioo (-3 : ℝ) 3, dTime Wt r y = Vt r y :=
    fun r hr y hy => (hWt_t r hr y hy).deriv
  -- the strip hypotheses for `Wt`
  have hGmaps1 : MapsTo G (Icc 0 Θ ×ˢ Icc (-(5 / 2)) (5 / 2)) (Icc 0 T ×ˢ Icc (-4) 4) := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    have := hφ72 r hr y hy
    exact ⟨hτI r hr, ⟨by linarith [this.1], by linarith [this.2]⟩⟩
  have hGmaps2 : MapsTo G (Ioo 0 Θ ×ˢ Ioo (-3) 3) S := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    exact ⟨hτIoo r hr, hφ4 r (Ioo_subset_Icc_self hr) y hy⟩
  have hHS : HeatStrip Θ M (40 / 39 * M₁) (2 * Fm / d) Wt Ft := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hD.cont.comp hGc.continuousOn hGmaps1
    · intro r hr y hy
      have := hφ72 r hr y hy
      exact hD.bdd (τ r) (hτI r hr) (φ r y) ⟨by linarith [this.1], by linarith [this.2]⟩
    · intro r hr
      have hmaps : MapsTo (fun z => m (τ r) * z + h (τ r)) (Ioo (-3) 3) (Ioo (-4) 4) :=
        fun y hy => hφ4 r (Ioo_subset_Icc_self hr) y hy
      exact (hD.space (τ r) (hτIoo r hr)).comp
        ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn hmaps
    · have hc : ContinuousOn (fun p : ℝ × ℝ => dSpace U (τ p.1) (φ p.1 p.2) * m (τ p.1))
          (Ioo 0 Θ ×ˢ Ioo (-3) 3) :=
        (hD.dx_cont.comp hGc.continuousOn hGmaps2).mul (hmτc.comp continuous_fst).continuousOn
      refine hc.congr fun p hp => ?_
      exact hdSW p.1 hp.1 p.2 hp.2
    · intro r hr y hy
      have hy3 : y ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hdSW r hr y hy3, abs_mul, abs_of_pos (hmpos _)]
      have h1 := hD.dx_bdd (τ r) (hτIoo r hr) (φ r y) (hφ72 r (Ioo_subset_Icc_self hr) y hy)
      have h2 := (hm_b (τ r) (hτI r (Ioo_subset_Icc_self hr))).2
      nlinarith [abs_nonneg (dSpace U (τ r) (φ r y)), hmpos (τ r)]
    · intro r hr y hy
      exact (hWt_t r hr y hy).differentiableAt
    · have hc : ContinuousOn (Function.uncurry Vt) (Ioo 0 Θ ×ˢ Ioo (-3) 3) := by
        have h1 := hD.dt_cont.comp hGc.continuousOn hGmaps2
        have h2 := hD.dx_cont.comp hGc.continuousOn hGmaps2
        have hq : Continuous fun p : ℝ × ℝ => m (τ p.1) ^ 2 / d :=
          ((hmτc.comp continuous_fst).pow 2).div_const d
        have hb₀τ : Continuous fun p : ℝ × ℝ => b₀ (τ p.1) := (hb₀.comp hτc).comp continuous_fst
        have hb₁τ : Continuous fun p : ℝ × ℝ => b₁ (τ p.1) := (hb₁.comp hτc).comp continuous_fst
        have hm' : Continuous fun p : ℝ × ℝ => m (τ p.1) := hmτc.comp continuous_fst
        have hh' : Continuous fun p : ℝ × ℝ => h (τ p.1) := hhτc.comp continuous_fst
        exact (h1.mul hq.continuousOn).add (h2.mul
          ((((hb₁τ.mul hm').mul hq).mul continuous_snd).add
            ((hb₀τ.add (hb₁τ.mul hh')).mul hq)).continuousOn)
      refine hc.congr fun p hp => ?_
      exact hdTW p.1 hp.1 p.2 hp.2
    · have h1 := hD.Fcont.comp hGc.continuousOn hGmaps2
      exact (((hmτc.comp continuous_fst).pow 2).div_const d).continuousOn.mul h1
    · intro r hr y hy
      have h1 := hD.Fbdd (τ r) (hτIoo r hr) (φ r y) (hφ4 r (Ioo_subset_Icc_self hr) y hy)
      have h2 := hm_b (τ r) (hτI r (Ioo_subset_Icc_self hr))
      have hm2 : m (τ r) ^ 2 ≤ 2 := by nlinarith [h2.1, h2.2]
      show |m (τ r) ^ 2 / d * F (τ r) (φ r y)| ≤ 2 * Fm / d
      rw [abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
      exact mul_le_mul hm2 h1 (abs_nonneg _) (by norm_num)
    · intro r hr y hy
      rw [hdTW r hr y hy, hdS2W r hr y hy]
      have hpde := hD.pde (τ r) (hτIoo r hr) (φ r y) (hφ4 r (Ioo_subset_Icc_self hr) y hy)
      simp only [hVt, hFt]
      rw [hpde]
      have hd0 : d ≠ 0 := hd.ne'
      simp only [hφdef]
      field_simp
      ring
  -- the final time
  have hWΘ : Wt Θ = U T := by
    funext y
    simp only [hWt, hφdef, hτΘ, hmT, hhT, one_mul, add_zero]
  have hW'Θ : HasDerivAt (Wt Θ) U' 0 := by rw [hWΘ]; exact hU'
  refine ⟨Θ, hΘlo, hΘhi, fun I₀ hI => hheat hHS hΘpos hΘhi ?_ hW'Θ⟩
  rcases hI with hI | ⟨L₀, U₀', hL₀, hU₀, hI⟩
  · exact Or.inl hI
  · -- the initial section: `Wt 0 y = U 0 (m 0 y + h 0)`
    refine Or.inr ⟨40 / 39 * L₀, fun y => U₀' (m 0 * y + h 0) * m 0, by positivity,
      fun y hy => ?_, hI⟩
    have hm0 := hm_b 0 ⟨le_rfl, hT.le⟩
    have hmem : m 0 * y + h 0 ∈ Ioo (-4 : ℝ) 4 := by
      have := hφ 0 ⟨le_rfl, hT.le⟩ y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
      exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
    obtain ⟨hd0, hb0⟩ := hU₀ _ hmem
    refine ⟨?_, ?_⟩
    · show HasDerivAt (fun y => U (τ 0) (m (τ 0) * y + h (τ 0))) _ y
      rw [hτ0]
      have ha : HasDerivAt (fun z => m 0 * z + h 0) (m 0) y := by
        simpa using ((hasDerivAt_id y).const_mul (m 0)).add_const (h 0)
      exact hd0.comp y ha
    · show |U₀' (m 0 * y + h 0) * m 0| ≤ 40 / 39 * L₀
      rw [abs_mul, abs_of_pos (hmpos 0)]
      calc |U₀' (m 0 * y + h 0)| * m 0 ≤ L₀ * (40 / 39) := mul_le_mul hb0 hm0.2 (hmpos 0).le hL₀
        _ = 40 / 39 * L₀ := by ring

/-- **The unit drift estimate** with the initial term `M/√(πΘ)`. -/
theorem drift_strip_gradient : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {T d M M₁ Fm c : ℝ} {b₀ b₁ : ℝ → ℝ} {U F : ℝ → ℝ → ℝ},
      DriftStrip T d M M₁ Fm b₀ b₁ U F → Continuous b₀ → Continuous b₁ →
      (∀ t ∈ Icc 0 T, |b₀ t| ≤ c ∧ |b₁ t| ≤ c) → c ≤ 1 / 40 →
      0 < T → T ≤ 1 → 0 < d → d * T ≤ 1 / 2 →
      ∀ {U' : ℝ}, HasDerivAt (U T) U' 0 →
        ∃ Θ : ℝ, d * T / 2 ≤ Θ ∧ Θ ≤ 1 ∧
          |U'| ≤ M * (1 / √(π * Θ)) + (2 * Fm / d + C₂ * M) * (2 * √Θ / √π) +
            8000 * (C₁ * M) * Θ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := drift_strip_gradient_I
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro T d M M₁ Fm c b₀ b₁ U F hD hb₀ hb₁ hbc hc hT hT1 hd hdT U' hU'
  obtain ⟨Θ, h1, h2, h3⟩ := h hD hb₀ hb₁ hbc hc hT hT1 hd hdT hU'
  exact ⟨Θ, h1, h2, h3 _ (Or.inl rfl)⟩

/-- **Classical solutions of `z_t = z_yy - A(t)y z_y + H` on a backward cylinder**
`[s - r²/2, s] × [x - 4r, x + 4r]`. -/
structure DriftCyl (s x r M M₁ Hm : ℝ) (A : ℝ → ℝ) (z H : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry z) (Icc (s - r ^ 2 / 2) s ×ˢ Icc (x - 4 * r) (x + 4 * r))
  bdd : ∀ t ∈ Icc (s - r ^ 2 / 2) s, ∀ y ∈ Icc (x - 4 * r) (x + 4 * r), |z t y| ≤ M
  space : ∀ t ∈ Ioo (s - r ^ 2 / 2) s, ContDiffOn ℝ 2 (z t) (Ioo (x - 4 * r) (x + 4 * r))
  dx_cont : ContinuousOn (Function.uncurry (dSpace z))
    (Ioo (s - r ^ 2 / 2) s ×ˢ Ioo (x - 4 * r) (x + 4 * r))
  dx_bdd : ∀ t ∈ Ioo (s - r ^ 2 / 2) s, ∀ y ∈ Icc (x - 7 / 2 * r) (x + 7 / 2 * r),
    |dSpace z t y| ≤ M₁
  time : ∀ t ∈ Ioo (s - r ^ 2 / 2) s, ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
    HasDerivAt (fun t' => z t' y) (dTime z t y) t
  dt_cont : ContinuousOn (Function.uncurry (dTime z))
    (Ioo (s - r ^ 2 / 2) s ×ˢ Ioo (x - 4 * r) (x + 4 * r))
  Hcont : ContinuousOn (Function.uncurry H) (Ioo (s - r ^ 2 / 2) s ×ˢ Ioo (x - 4 * r) (x + 4 * r))
  Hbdd : ∀ t ∈ Ioo (s - r ^ 2 / 2) s, ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r), |H t y| ≤ Hm
  pde : ∀ t ∈ Ioo (s - r ^ 2 / 2) s, ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
    dTime z t y = dSpace2 z t y - A t * y * dSpace z t y + H t y

set_option maxHeartbeats 1600000 in
/-- **Lemma `hottempgradv5:localheat`, equation `hottempgradv5:localestimate`.** There is a universal
constant `C` such that every classical solution of `z_t - z_yy + A(t)y z_y = H` on the backward
cylinder `[s - r²/2, s] × [x - 4r, x + 4r]` with `r|A(t)x| ≤ 1/40`, `r²|A(t)| ≤ 1/40`, `|z| ≤ M`,
`|H| ≤ H_m`, differentiable in `y` at `(s, x)`, satisfies `|z_y(s, x)| ≤ C(M/r + rH_m)`. The rescaling
`y = x + rη`, `t = s - r²/2 + r²τ` gives the unit problem with `d = 1`, `b₀ = rA x`, `b₁ = r²A`,
`F = r²H` (`drift_strip_gradient`). -/
theorem drift_local_gradient : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {s x r M M₁ Hm : ℝ} {A : ℝ → ℝ} {z H : ℝ → ℝ → ℝ}, DriftCyl s x r M M₁ Hm A z H →
      Continuous A → 0 < r →
      (∀ t ∈ Icc (s - r ^ 2 / 2) s, r * |A t * x| ≤ 1 / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40) →
      ∀ {z' : ℝ}, HasDerivAt (z s) z' x → |z'| ≤ C * (M / r + r * Hm) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hdrift⟩ := drift_strip_gradient
  refine ⟨2 + 2 * C₂ + 8000 * C₁ + 4, by positivity, ?_⟩
  intro s x r M M₁ Hm A z H hZ hA hr hAb z' hz'
  set s₀ := s - r ^ 2 / 2 with hs₀
  have hr2 : 0 < r ^ 2 := by positivity
  -- the affine maps
  have htime : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), s₀ + r ^ 2 * τ ∈ Icc s₀ s := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have htime' : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), s₀ + r ^ 2 * τ ∈ Ioo s₀ s := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hspace : ∀ η ∈ Icc (-4 : ℝ) 4, x + r * η ∈ Icc (x - 4 * r) (x + 4 * r) := fun η hη =>
    ⟨by nlinarith [hη.1], by nlinarith [hη.2]⟩
  have hspace' : ∀ η ∈ Ioo (-4 : ℝ) 4, x + r * η ∈ Ioo (x - 4 * r) (x + 4 * r) := fun η hη =>
    ⟨by nlinarith [hη.1], by nlinarith [hη.2]⟩
  have hspace72 : ∀ η ∈ Icc (-(7 / 2) : ℝ) (7 / 2), x + r * η ∈ Icc (x - 7 / 2 * r) (x + 7 / 2 * r) :=
    fun η hη => ⟨by nlinarith [hη.1], by nlinarith [hη.2]⟩
  set U : ℝ → ℝ → ℝ := fun τ η => z (s₀ + r ^ 2 * τ) (x + r * η) with hU
  set F : ℝ → ℝ → ℝ := fun τ η => r ^ 2 * H (s₀ + r ^ 2 * τ) (x + r * η) with hF
  set b₀ : ℝ → ℝ := fun τ => r * A (s₀ + r ^ 2 * τ) * x with hb₀
  set b₁ : ℝ → ℝ := fun τ => r ^ 2 * A (s₀ + r ^ 2 * τ) with hb₁
  set L : ℝ × ℝ → ℝ × ℝ := fun p => (s₀ + r ^ 2 * p.1, x + r * p.2) with hL
  have hLc : Continuous L := (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
    (continuous_const.add (continuous_const.mul continuous_snd))
  have hspl : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (U τ) (dSpace z (s₀ + r ^ 2 * τ) (x + r * η) * r) η := by
    intro τ hτ η hη
    have h1 : HasDerivAt (z (s₀ + r ^ 2 * τ)) (dSpace z (s₀ + r ^ 2 * τ) (x + r * η)) (x + r * η) :=
      (((hZ.space _ (htime' τ hτ)).contDiffAt (isOpen_Ioo.mem_nhds (hspace' η hη))).differentiableAt
        (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (fun η => x + r * η) r η := by
      simpa using ((hasDerivAt_id η).const_mul r).const_add x
    exact h1.comp η h2
  have hspl2 : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (fun e => dSpace z (s₀ + r ^ 2 * τ) (x + r * e) * r)
        (dSpace2 z (s₀ + r ^ 2 * τ) (x + r * η) * r * r) η := by
    intro τ hτ η hη
    have h0 : ContDiffOn ℝ 1 (deriv (z (s₀ + r ^ 2 * τ))) (Ioo (x - 4 * r) (x + 4 * r)) :=
      (hZ.space _ (htime' τ hτ)).deriv_of_isOpen isOpen_Ioo (by norm_num)
    have h1 : HasDerivAt (fun y => dSpace z (s₀ + r ^ 2 * τ) y)
        (dSpace2 z (s₀ + r ^ 2 * τ) (x + r * η)) (x + r * η) :=
      ((h0.contDiffAt (isOpen_Ioo.mem_nhds (hspace' η hη))).differentiableAt
        (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (fun η => x + r * η) r η := by
      simpa using ((hasDerivAt_id η).const_mul r).const_add x
    exact (h1.comp η h2).mul_const r
  have hdSU : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), ∀ η ∈ Ioo (-4 : ℝ) 4,
      dSpace U τ η = dSpace z (s₀ + r ^ 2 * τ) (x + r * η) * r := fun τ hτ η hη =>
    (hspl τ hτ η hη).deriv
  have hdS2U : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), ∀ η ∈ Ioo (-4 : ℝ) 4,
      dSpace2 U τ η = dSpace2 z (s₀ + r ^ 2 * τ) (x + r * η) * r * r := by
    intro τ hτ η hη
    have hev : deriv (U τ) =ᶠ[𝓝 η] fun e => dSpace z (s₀ + r ^ 2 * τ) (x + r * e) * r := by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with e he
      exact (hspl τ hτ e he).deriv
    show deriv (deriv (U τ)) η = _
    rw [hev.deriv_eq, (hspl2 τ hτ η hη).deriv]
  have htd : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (fun τ' => U τ' η) (dTime z (s₀ + r ^ 2 * τ) (x + r * η) * r ^ 2) τ := by
    intro τ hτ η hη
    have h1 := hZ.time _ (htime' τ hτ) _ (hspace' η hη)
    have h2 : HasDerivAt (fun τ => s₀ + r ^ 2 * τ) (r ^ 2) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (r ^ 2)).const_add s₀
    exact h1.comp τ h2
  have hdTU : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), ∀ η ∈ Ioo (-4 : ℝ) 4,
      dTime U τ η = dTime z (s₀ + r ^ 2 * τ) (x + r * η) * r ^ 2 := fun τ hτ η hη =>
    (htd τ hτ η hη).deriv
  have hmaps1 : MapsTo L (Icc 0 (1 / 2) ×ˢ Icc (-4) 4)
      (Icc s₀ s ×ˢ Icc (x - 4 * r) (x + 4 * r)) := fun p hp => ⟨htime p.1 hp.1, hspace p.2 hp.2⟩
  have hmaps2 : MapsTo L (Ioo 0 (1 / 2) ×ˢ Ioo (-4) 4)
      (Ioo s₀ s ×ˢ Ioo (x - 4 * r) (x + 4 * r)) := fun p hp => ⟨htime' p.1 hp.1, hspace' p.2 hp.2⟩
  have hDS : DriftStrip (1 / 2) 1 M (r * M₁) (r ^ 2 * Hm) b₀ b₁ U F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hZ.cont.comp hLc.continuousOn hmaps1
    · intro τ hτ η hη; exact hZ.bdd _ (htime τ hτ) _ (hspace η hη)
    · intro τ hτ
      have hmaps : MapsTo (fun η => x + r * η) (Ioo (-4) 4) (Ioo (x - 4 * r) (x + 4 * r)) :=
        fun η hη => hspace' η hη
      exact (hZ.space _ (htime' τ hτ)).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
        hmaps
    · have hc : ContinuousOn (fun p : ℝ × ℝ => dSpace z (s₀ + r ^ 2 * p.1) (x + r * p.2) * r)
          (Ioo 0 (1 / 2) ×ˢ Ioo (-4) 4) :=
        (hZ.dx_cont.comp hLc.continuousOn hmaps2).mul continuousOn_const
      exact hc.congr fun p hp => hdSU p.1 hp.1 p.2 hp.2
    · intro τ hτ η hη
      have hη4 : η ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
      rw [hdSU τ hτ η hη4, abs_mul, abs_of_pos hr, mul_comm]
      exact mul_le_mul_of_nonneg_left (hZ.dx_bdd _ (htime' τ hτ) _ (hspace72 η hη)) hr.le
    · intro τ hτ η hη
      rw [hdTU τ hτ η hη]; exact htd τ hτ η hη
    · have hc : ContinuousOn (fun p : ℝ × ℝ => dTime z (s₀ + r ^ 2 * p.1) (x + r * p.2) * r ^ 2)
          (Ioo 0 (1 / 2) ×ˢ Ioo (-4) 4) :=
        (hZ.dt_cont.comp hLc.continuousOn hmaps2).mul continuousOn_const
      exact hc.congr fun p hp => hdTU p.1 hp.1 p.2 hp.2
    · exact continuousOn_const.mul (hZ.Hcont.comp hLc.continuousOn hmaps2)
    · intro τ hτ η hη
      show |r ^ 2 * H (s₀ + r ^ 2 * τ) (x + r * η)| ≤ r ^ 2 * Hm
      rw [abs_mul, abs_of_pos hr2]
      exact mul_le_mul_of_nonneg_left (hZ.Hbdd _ (htime' τ hτ) _ (hspace' η hη)) hr2.le
    · intro τ hτ η hη
      rw [hdTU τ hτ η hη, hdS2U τ hτ η hη, hdSU τ hτ η hη,
        hZ.pde _ (htime' τ hτ) _ (hspace' η hη)]
      simp only [hb₀, hb₁, hF]
      ring
  have hb0c : Continuous b₀ := ((continuous_const.mul (hA.comp
    (continuous_const.add (continuous_const.mul continuous_id)))).mul continuous_const)
  have hb1c : Continuous b₁ := continuous_const.mul (hA.comp
    (continuous_const.add (continuous_const.mul continuous_id)))
  have hbb : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), |b₀ τ| ≤ 1 / 40 ∧ |b₁ τ| ≤ 1 / 40 := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hAb _ (htime τ hτ)
    refine ⟨?_, ?_⟩
    · show |r * A (s₀ + r ^ 2 * τ) * x| ≤ 1 / 40
      rw [mul_assoc, abs_mul, abs_of_pos hr]; exact h1
    · show |r ^ 2 * A (s₀ + r ^ 2 * τ)| ≤ 1 / 40
      rw [abs_mul, abs_of_pos hr2]; exact h2
  -- the derivative at the final time
  have hU' : HasDerivAt (U (1 / 2)) (z' * r) 0 := by
    have e : U (1 / 2) = fun η => z s (x + r * η) := by
      funext η; simp only [hU, hs₀]; congr 1; ring
    rw [e]
    have h2 : HasDerivAt (fun η => x + r * η) r 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add x
    have h1 : HasDerivAt (z s) z' (x + r * 0) := by simpa using hz'
    exact h1.comp 0 h2
  obtain ⟨Θ, hΘlo, hΘhi, hbound⟩ := hdrift hDS hb0c hb1c hbb (le_refl _) (by norm_num) (by norm_num)
    one_pos (by norm_num) hU'
  -- simplify the bound
  have hΘ0 : 1 / 4 ≤ Θ := by linarith
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hZ.bdd s ⟨by linarith, le_rfl⟩ x ⟨by linarith, by linarith⟩)
  have hHm : 0 ≤ Hm := le_trans (abs_nonneg _) (hZ.Hbdd (s - r ^ 2 / 4) ⟨by linarith, by linarith⟩ x
    ⟨by linarith, by linarith⟩)
  have hpi : 1 ≤ √π := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have h1 : 1 / √(π * Θ) ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have : 1 / 2 ≤ √(π * Θ) := by
      rw [show (1 / 2 : ℝ) = √(1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    linarith
  have h2 : 2 * √Θ / √π ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : √Θ ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hΘhi
    nlinarith
  have hb2 : |z' * r| ≤ (2 + 2 * C₂ + 8000 * C₁) * M + 4 * (r ^ 2 * Hm) := by
    refine hbound.trans ?_
    have e1 : M * (1 / √(π * Θ)) ≤ 2 * M := by nlinarith
    have e2 : (2 * (r ^ 2 * Hm) / 1 + C₂ * M) * (2 * √Θ / √π) ≤ (2 * (r ^ 2 * Hm) + C₂ * M) * 2 := by
      rw [div_one]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have e3 : 8000 * (C₁ * M) * Θ ≤ 8000 * (C₁ * M) := by
      have : 0 ≤ 8000 * (C₁ * M) := by positivity
      nlinarith
    nlinarith
  rw [abs_mul, abs_of_pos hr] at hb2
  have key : |z'| ≤ ((2 + 2 * C₂ + 8000 * C₁) * M + 4 * (r ^ 2 * Hm)) / r := by
    rw [le_div_iff₀ hr]; exact hb2
  refine key.trans ?_
  rw [div_le_iff₀ hr]
  have e : (2 + 2 * C₂ + 8000 * C₁ + 4) * (M / r + r * Hm) * r =
      (2 + 2 * C₂ + 8000 * C₁ + 4) * M + (2 + 2 * C₂ + 8000 * C₁ + 4) * (r ^ 2 * Hm) := by
    field_simp
  rw [e]
  have : 4 * (r ^ 2 * Hm) ≤ (2 + 2 * C₂ + 8000 * C₁ + 4) * (r ^ 2 * Hm) := by
    have : 0 ≤ r ^ 2 * Hm := by positivity
    nlinarith
  nlinarith

/-- **Classical solutions of `z_t = z_yy - A(t)y z_y + H` on a truncated backward cylinder**
`[s - r²T', s] × [x - 4r, x + 4r]` (the cylinder meets the initial time `s - r²T'`). -/
structure DriftCylT (s x r T' M M₁ Hm : ℝ) (A : ℝ → ℝ) (z H : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry z) (Icc (s - r ^ 2 * T') s ×ˢ Icc (x - 4 * r) (x + 4 * r))
  bdd : ∀ t ∈ Icc (s - r ^ 2 * T') s, ∀ y ∈ Icc (x - 4 * r) (x + 4 * r), |z t y| ≤ M
  space : ∀ t ∈ Ioo (s - r ^ 2 * T') s, ContDiffOn ℝ 2 (z t) (Ioo (x - 4 * r) (x + 4 * r))
  dx_cont : ContinuousOn (Function.uncurry (dSpace z))
    (Ioo (s - r ^ 2 * T') s ×ˢ Ioo (x - 4 * r) (x + 4 * r))
  dx_bdd : ∀ t ∈ Ioo (s - r ^ 2 * T') s, ∀ y ∈ Icc (x - 7 / 2 * r) (x + 7 / 2 * r),
    |dSpace z t y| ≤ M₁
  time : ∀ t ∈ Ioo (s - r ^ 2 * T') s, ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
    HasDerivAt (fun t' => z t' y) (dTime z t y) t
  dt_cont : ContinuousOn (Function.uncurry (dTime z))
    (Ioo (s - r ^ 2 * T') s ×ˢ Ioo (x - 4 * r) (x + 4 * r))
  Hcont : ContinuousOn (Function.uncurry H) (Ioo (s - r ^ 2 * T') s ×ˢ Ioo (x - 4 * r) (x + 4 * r))
  Hbdd : ∀ t ∈ Ioo (s - r ^ 2 * T') s, ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r), |H t y| ≤ Hm
  pde : ∀ t ∈ Ioo (s - r ^ 2 * T') s, ∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
    dTime z t y = dSpace2 z t y - A t * y * dSpace z t y + H t y

set_option maxHeartbeats 1600000 in
/-- **Lemma `hottempgradv5:localheat`, the case of cylinders meeting the initial time.** There is a
universal constant `C` such that every classical solution of `z_t - z_yy + A(t)y z_y = H` on the
truncated backward cylinder `[s - r²T', s] × [x - 4r, x + 4r]`, `0 < T' ≤ 1/2`, with
`r|A(t)x| ≤ 1/40`, `r²|A(t)| ≤ 1/40`, `|z| ≤ M`, `|H| ≤ H_m`, whose initial section
`z(s - r²T', ·)` is differentiable with `|z_y(s - r²T', ·)| ≤ L₀`, and which is differentiable in `y`
at `(s, x)`, satisfies `|z_y(s, x)| ≤ C(M/r + rH_m + L₀)`. The rescaling `y = x + rη`,
`t = s - r²T' + r²τ` gives the unit problem with `d = 1` and the initial derivative `rL₀`
(`drift_strip_gradient_I`). -/
theorem drift_local_gradient_trunc : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {s x r T' M M₁ Hm L₀ : ℝ} {A : ℝ → ℝ} {z H : ℝ → ℝ → ℝ} {z₀' : ℝ → ℝ},
      DriftCylT s x r T' M M₁ Hm A z H → Continuous A → 0 < r → 0 < T' → T' ≤ 1 / 2 →
      (∀ t ∈ Icc (s - r ^ 2 * T') s, r * |A t * x| ≤ 1 / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40) →
      0 ≤ L₀ → (∀ y ∈ Ioo (x - 4 * r) (x + 4 * r),
        HasDerivAt (z (s - r ^ 2 * T')) (z₀' y) y ∧ |z₀' y| ≤ L₀) →
      ∀ {z' : ℝ}, HasDerivAt (z s) z' x → |z'| ≤ C * (M / r + r * Hm + L₀) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hdrift⟩ := drift_strip_gradient_I
  refine ⟨2 + (C₁ + 2 * C₂ + 8000 * C₁) + 4, by positivity, ?_⟩
  intro s x r T' M M₁ Hm L₀ A z H z₀' hZ hA hr hT' hT'1 hAb hL₀ hz₀ z' hz'
  set s₀ := s - r ^ 2 * T' with hs₀
  have hr2 : 0 < r ^ 2 := by positivity
  have hrT : 0 < r ^ 2 * T' := by positivity
  -- the affine maps
  have htime : ∀ τ ∈ Icc (0 : ℝ) T', s₀ + r ^ 2 * τ ∈ Icc s₀ s := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have htime' : ∀ τ ∈ Ioo (0 : ℝ) T', s₀ + r ^ 2 * τ ∈ Ioo s₀ s := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hspace : ∀ η ∈ Icc (-4 : ℝ) 4, x + r * η ∈ Icc (x - 4 * r) (x + 4 * r) := fun η hη =>
    ⟨by nlinarith [hη.1], by nlinarith [hη.2]⟩
  have hspace' : ∀ η ∈ Ioo (-4 : ℝ) 4, x + r * η ∈ Ioo (x - 4 * r) (x + 4 * r) := fun η hη =>
    ⟨by nlinarith [hη.1], by nlinarith [hη.2]⟩
  have hspace72 : ∀ η ∈ Icc (-(7 / 2) : ℝ) (7 / 2), x + r * η ∈ Icc (x - 7 / 2 * r) (x + 7 / 2 * r) :=
    fun η hη => ⟨by nlinarith [hη.1], by nlinarith [hη.2]⟩
  set U : ℝ → ℝ → ℝ := fun τ η => z (s₀ + r ^ 2 * τ) (x + r * η) with hU
  set F : ℝ → ℝ → ℝ := fun τ η => r ^ 2 * H (s₀ + r ^ 2 * τ) (x + r * η) with hF
  set b₀ : ℝ → ℝ := fun τ => r * A (s₀ + r ^ 2 * τ) * x with hb₀
  set b₁ : ℝ → ℝ := fun τ => r ^ 2 * A (s₀ + r ^ 2 * τ) with hb₁
  set L : ℝ × ℝ → ℝ × ℝ := fun p => (s₀ + r ^ 2 * p.1, x + r * p.2) with hL
  have hLc : Continuous L := (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
    (continuous_const.add (continuous_const.mul continuous_snd))
  have haffx : ∀ η : ℝ, HasDerivAt (fun η => x + r * η) r η := fun η => by
    simpa using ((hasDerivAt_id η).const_mul r).const_add x
  have hspl : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (U τ) (dSpace z (s₀ + r ^ 2 * τ) (x + r * η) * r) η := by
    intro τ hτ η hη
    have h1 : HasDerivAt (z (s₀ + r ^ 2 * τ)) (dSpace z (s₀ + r ^ 2 * τ) (x + r * η)) (x + r * η) :=
      (((hZ.space _ (htime' τ hτ)).contDiffAt (isOpen_Ioo.mem_nhds (hspace' η hη))).differentiableAt
        (by norm_num)).hasDerivAt
    exact h1.comp η (haffx η)
  have hspl2 : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (fun e => dSpace z (s₀ + r ^ 2 * τ) (x + r * e) * r)
        (dSpace2 z (s₀ + r ^ 2 * τ) (x + r * η) * r * r) η := by
    intro τ hτ η hη
    have h0 : ContDiffOn ℝ 1 (deriv (z (s₀ + r ^ 2 * τ))) (Ioo (x - 4 * r) (x + 4 * r)) :=
      (hZ.space _ (htime' τ hτ)).deriv_of_isOpen isOpen_Ioo (by norm_num)
    have h1 : HasDerivAt (fun y => dSpace z (s₀ + r ^ 2 * τ) y)
        (dSpace2 z (s₀ + r ^ 2 * τ) (x + r * η)) (x + r * η) :=
      ((h0.contDiffAt (isOpen_Ioo.mem_nhds (hspace' η hη))).differentiableAt
        (by norm_num)).hasDerivAt
    exact (h1.comp η (haffx η)).mul_const r
  have hdSU : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      dSpace U τ η = dSpace z (s₀ + r ^ 2 * τ) (x + r * η) * r := fun τ hτ η hη =>
    (hspl τ hτ η hη).deriv
  have hdS2U : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      dSpace2 U τ η = dSpace2 z (s₀ + r ^ 2 * τ) (x + r * η) * r * r := by
    intro τ hτ η hη
    have hev : deriv (U τ) =ᶠ[𝓝 η] fun e => dSpace z (s₀ + r ^ 2 * τ) (x + r * e) * r := by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with e he
      exact (hspl τ hτ e he).deriv
    show deriv (deriv (U τ)) η = _
    rw [hev.deriv_eq, (hspl2 τ hτ η hη).deriv]
  have htd : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (fun τ' => U τ' η) (dTime z (s₀ + r ^ 2 * τ) (x + r * η) * r ^ 2) τ := by
    intro τ hτ η hη
    have h1 := hZ.time _ (htime' τ hτ) _ (hspace' η hη)
    have h2 : HasDerivAt (fun τ => s₀ + r ^ 2 * τ) (r ^ 2) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (r ^ 2)).const_add s₀
    exact h1.comp τ h2
  have hdTU : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      dTime U τ η = dTime z (s₀ + r ^ 2 * τ) (x + r * η) * r ^ 2 := fun τ hτ η hη =>
    (htd τ hτ η hη).deriv
  have hmaps1 : MapsTo L (Icc 0 T' ×ˢ Icc (-4) 4)
      (Icc s₀ s ×ˢ Icc (x - 4 * r) (x + 4 * r)) := fun p hp => ⟨htime p.1 hp.1, hspace p.2 hp.2⟩
  have hmaps2 : MapsTo L (Ioo 0 T' ×ˢ Ioo (-4) 4)
      (Ioo s₀ s ×ˢ Ioo (x - 4 * r) (x + 4 * r)) := fun p hp => ⟨htime' p.1 hp.1, hspace' p.2 hp.2⟩
  have hDS : DriftStrip T' 1 M (r * M₁) (r ^ 2 * Hm) b₀ b₁ U F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hZ.cont.comp hLc.continuousOn hmaps1
    · intro τ hτ η hη; exact hZ.bdd _ (htime τ hτ) _ (hspace η hη)
    · intro τ hτ
      have hmaps : MapsTo (fun η => x + r * η) (Ioo (-4) 4) (Ioo (x - 4 * r) (x + 4 * r)) :=
        fun η hη => hspace' η hη
      exact (hZ.space _ (htime' τ hτ)).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
        hmaps
    · have hc : ContinuousOn (fun p : ℝ × ℝ => dSpace z (s₀ + r ^ 2 * p.1) (x + r * p.2) * r)
          (Ioo 0 T' ×ˢ Ioo (-4) 4) :=
        (hZ.dx_cont.comp hLc.continuousOn hmaps2).mul continuousOn_const
      exact hc.congr fun p hp => hdSU p.1 hp.1 p.2 hp.2
    · intro τ hτ η hη
      have hη4 : η ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
      rw [hdSU τ hτ η hη4, abs_mul, abs_of_pos hr, mul_comm]
      exact mul_le_mul_of_nonneg_left (hZ.dx_bdd _ (htime' τ hτ) _ (hspace72 η hη)) hr.le
    · intro τ hτ η hη
      rw [hdTU τ hτ η hη]; exact htd τ hτ η hη
    · have hc : ContinuousOn (fun p : ℝ × ℝ => dTime z (s₀ + r ^ 2 * p.1) (x + r * p.2) * r ^ 2)
          (Ioo 0 T' ×ˢ Ioo (-4) 4) :=
        (hZ.dt_cont.comp hLc.continuousOn hmaps2).mul continuousOn_const
      exact hc.congr fun p hp => hdTU p.1 hp.1 p.2 hp.2
    · exact continuousOn_const.mul (hZ.Hcont.comp hLc.continuousOn hmaps2)
    · intro τ hτ η hη
      show |r ^ 2 * H (s₀ + r ^ 2 * τ) (x + r * η)| ≤ r ^ 2 * Hm
      rw [abs_mul, abs_of_pos hr2]
      exact mul_le_mul_of_nonneg_left (hZ.Hbdd _ (htime' τ hτ) _ (hspace' η hη)) hr2.le
    · intro τ hτ η hη
      rw [hdTU τ hτ η hη, hdS2U τ hτ η hη, hdSU τ hτ η hη,
        hZ.pde _ (htime' τ hτ) _ (hspace' η hη)]
      simp only [hb₀, hb₁, hF]
      ring
  have hb0c : Continuous b₀ := ((continuous_const.mul (hA.comp
    (continuous_const.add (continuous_const.mul continuous_id)))).mul continuous_const)
  have hb1c : Continuous b₁ := continuous_const.mul (hA.comp
    (continuous_const.add (continuous_const.mul continuous_id)))
  have hbb : ∀ τ ∈ Icc (0 : ℝ) T', |b₀ τ| ≤ 1 / 40 ∧ |b₁ τ| ≤ 1 / 40 := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hAb _ (htime τ hτ)
    refine ⟨?_, ?_⟩
    · show |r * A (s₀ + r ^ 2 * τ) * x| ≤ 1 / 40
      rw [mul_assoc, abs_mul, abs_of_pos hr]; exact h1
    · show |r ^ 2 * A (s₀ + r ^ 2 * τ)| ≤ 1 / 40
      rw [abs_mul, abs_of_pos hr2]; exact h2
  -- the derivative at the final time
  have hU' : HasDerivAt (U T') (z' * r) 0 := by
    have e : U T' = fun η => z s (x + r * η) := by
      funext η; simp only [hU, hs₀]; congr 1; ring
    rw [e]
    have h1 : HasDerivAt (z s) z' (x + r * 0) := by simpa using hz'
    exact h1.comp 0 (haffx 0)
  -- the derivative on the initial section
  have hU₀ : ∀ η ∈ Ioo (-4 : ℝ) 4, HasDerivAt (U 0) (z₀' (x + r * η) * r) η ∧
      |z₀' (x + r * η) * r| ≤ r * L₀ := by
    intro η hη
    obtain ⟨hd0, hb0⟩ := hz₀ _ (hspace' η hη)
    refine ⟨?_, ?_⟩
    · show HasDerivAt (fun η => z (s₀ + r ^ 2 * 0) (x + r * η)) _ η
      rw [mul_zero, add_zero]
      exact hd0.comp η (haffx η)
    · rw [abs_mul, abs_of_pos hr, mul_comm]
      exact mul_le_mul_of_nonneg_left hb0 hr.le
  obtain ⟨Θ, -, hΘhi, hbound⟩ := hdrift hDS hb0c hb1c hbb (le_refl _) hT' (by linarith)
    one_pos (by linarith) hU'
  have hb := hbound (40 / 39 * (r * L₀) + C₁ * M)
    (Or.inr ⟨r * L₀, fun η => z₀' (x + r * η) * r, by positivity, hU₀, rfl⟩)
  -- simplify the bound
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hZ.bdd s ⟨by linarith, le_rfl⟩ x
    ⟨by linarith, by linarith⟩)
  have hHm : 0 ≤ Hm := le_trans (abs_nonneg _) (hZ.Hbdd (s - r ^ 2 * T' / 2)
    ⟨by linarith, by linarith⟩ x ⟨by linarith, by linarith⟩)
  have hpi : 1 ≤ √π := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have h2 : 2 * √Θ / √π ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : √Θ ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hΘhi
    nlinarith
  have hb2 : |z' * r| ≤ 2 * (r * L₀) + (C₁ + 2 * C₂ + 8000 * C₁) * M + 4 * (r ^ 2 * Hm) := by
    refine hb.trans ?_
    have e1 : 40 / 39 * (r * L₀) ≤ 2 * (r * L₀) := by
      have : 0 ≤ r * L₀ := by positivity
      linarith
    have e2 : (2 * (r ^ 2 * Hm) / 1 + C₂ * M) * (2 * √Θ / √π) ≤ (2 * (r ^ 2 * Hm) + C₂ * M) * 2 := by
      rw [div_one]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have e3 : 8000 * (C₁ * M) * Θ ≤ 8000 * (C₁ * M) := by
      have : 0 ≤ 8000 * (C₁ * M) := by positivity
      nlinarith
    nlinarith
  rw [abs_mul, abs_of_pos hr] at hb2
  have key : |z'| ≤ (2 * (r * L₀) + (C₁ + 2 * C₂ + 8000 * C₁) * M + 4 * (r ^ 2 * Hm)) / r := by
    rw [le_div_iff₀ hr]; exact hb2
  refine key.trans ?_
  rw [div_le_iff₀ hr]
  have hMr : M / r * r = M := div_mul_cancel₀ M hr.ne'
  have e : (2 + (C₁ + 2 * C₂ + 8000 * C₁) + 4) * (M / r + r * Hm + L₀) * r =
      (2 + (C₁ + 2 * C₂ + 8000 * C₁) + 4) * M +
        (2 + (C₁ + 2 * C₂ + 8000 * C₁) + 4) * (r ^ 2 * Hm) +
        (2 + (C₁ + 2 * C₂ + 8000 * C₁) + 4) * (r * L₀) := by
    linear_combination (2 + (C₁ + 2 * C₂ + 8000 * C₁) + 4) * hMr
  rw [e]
  have f1 : 0 ≤ (2 + (C₁ + 2 * C₂ + 8000 * C₁)) * (r ^ 2 * Hm) := by positivity
  have f2 : 0 ≤ (C₁ + 2 * C₂ + 8000 * C₁ + 4) * (r * L₀) := by positivity
  have f3 : 0 ≤ 6 * M := by positivity
  nlinarith

end Characteristic

end ThermoBlowup
