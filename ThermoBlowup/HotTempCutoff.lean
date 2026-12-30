/-
Copyright (c) 2026. All rights reserved.

# Physical cutoff and the prepared temperature component (Corollary `hottempgradv5:cutoff`)

With `χ_s(x) = χ_phys(λ(s)x)`, `λ = R/Ξ`, and `g_v = D(χ_sv)/(Pδ)` (`D = -x∂_x`), the product rule
`D(χ_sv) = χ_sDv + (Dχ_s)v`, the bound `|Dχ_s| ≤ 2R sup|χ'|` on the cutoff annulus, and the
near/far gradient bounds of Theorem `hottempgradv5:theorem` give the pointwise bounds
`(hottempgradv5:cutpoint)`, the improvement `N(a)P^{-1}(1 + x)^{5/2}` on `x ≥ 3`, the Gaussian bound
`(hottempgradv5:cutgaussian)` and, through the Gaussian tail, `(hottempgradv5:remotetail)`.
-/
import ThermoBlowup.HotTempGradient
import ThermoBlowup.GaussianTransferPoly

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

section HotTempCutoff

/-- The cut-off dilation field `g_v = D(χ_sv)/(Pδ)`, `χ_s(x) = χ(λx)`, `D = -x∂_x`. -/
noncomputable def cutDil (χ v : ℝ → ℝ) (lam P δ x : ℝ) : ℝ :=
  -(x * deriv (fun y => χ (lam * y) * v y) x) / (P * δ)

/-- The product rule bound for the cut-off dilation field. -/
lemma cutDil_inner {χ χ' v : ℝ → ℝ} {lam P δ x v' R Kχ Cv : ℝ} (hPδ : 0 < P * δ) (hx : 0 ≤ x)
    (hlam : 0 ≤ lam) (hxl : x * lam ≤ 2 * R) (hχ : HasDerivAt χ (χ' (lam * x)) (lam * x))
    (hχ01 : |χ (lam * x)| ≤ 1) (hχ' : |χ' (lam * x)| ≤ Kχ) (hKχ : 0 ≤ Kχ)
    (hv : HasDerivAt v v' x) (hvb : |v x| ≤ Cv * δ * √(1 + x)) (hR : 0 ≤ R) :
    |cutDil χ v lam P δ x| ≤ (2 * R * Kχ * (Cv * δ * √(1 + x)) + |x * v'|) / (P * δ) := by
  have hl : HasDerivAt (fun y => lam * y) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have hc : HasDerivAt (fun y => χ (lam * y)) (χ' (lam * x) * lam) x := hχ.comp x hl
  have hd : HasDerivAt (fun y => χ (lam * y) * v y)
      (χ' (lam * x) * lam * v x + χ (lam * x) * v') x := hc.mul hv
  unfold cutDil
  rw [hd.deriv, abs_div, abs_of_pos hPδ, abs_neg]
  apply div_le_div_of_nonneg_right _ hPδ.le
  have hRK : 0 ≤ 2 * R * Kχ := mul_nonneg (mul_nonneg (by norm_num) hR) hKχ
  have e1 : |x * (χ' (lam * x) * lam * v x)| ≤ 2 * R * Kχ * (Cv * δ * √(1 + x)) := by
    rw [show x * (χ' (lam * x) * lam * v x) = (x * lam) * χ' (lam * x) * v x by ring, abs_mul,
      abs_mul, abs_of_nonneg (mul_nonneg hx hlam)]
    exact mul_le_mul (mul_le_mul hxl hχ' (abs_nonneg _) (by linarith)) hvb (abs_nonneg _) hRK
  have e2 : |x * (χ (lam * x) * v')| ≤ |x * v'| := by
    rw [show x * (χ (lam * x) * v') = χ (lam * x) * (x * v') by ring, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hχ01
  calc |x * (χ' (lam * x) * lam * v x + χ (lam * x) * v')|
      = |x * (χ' (lam * x) * lam * v x) + x * (χ (lam * x) * v')| := by rw [mul_add]
    _ ≤ |x * (χ' (lam * x) * lam * v x)| + |x * (χ (lam * x) * v')| := abs_add_le _ _
    _ ≤ _ := add_le_add e1 e2

/-- Beyond `2Ξ` the cut-off field vanishes. -/
lemma cutDil_outer {χ v : ℝ → ℝ} {R Ξ P δ x : ℝ} (hR : 0 < R) (hΞ : 0 < Ξ)
    (hχ0 : ∀ X, 2 * R ≤ X → χ X = 0) (hx : 2 * Ξ < x) : cutDil χ v (R / Ξ) P δ x = 0 := by
  have hev : (fun y => χ (R / Ξ * y) * v y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : 2 * Ξ < y := hy
    have : 2 * R ≤ R / Ξ * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hΞ]; nlinarith
    rw [hχ0 _ this, zero_mul]
  unfold cutDil
  rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero, zero_div]

set_option maxHeartbeats 1600000 in
/-- **Corollary `hottempgradv5:cutoff` at a fixed time**: from the near and far dilation bounds
`|xv'| ≤ KPδ` on `[b_g, b_h + 2/a]`, `|xv'| ≤ Kδ(1 + x)^{5/2}` on `[b_h + 2/a, 2Ξ]`, the value bound
`|v| ≤ C_vδ(1 + x)^{1/2}`, and a cutoff `0 ≤ χ ≤ 1`, `|χ'| ≤ K_χ`, `χ = 0` on `[2R, ∞)`, the field
`g_v = D(χ_sv)/(Pδ)`, `χ_s(x) = χ(Rx/Ξ)`, satisfies, with `K' = K + 4RK_χC_v`:
`sup_{[b_g, 3]}|g_v| ≤ 32K'`, `|g_v| ≤ K'(1 + x)^{5/2}` on `x ≥ b_g`, `|g_v| ≤ K'P^{-1}(1 + x)^{5/2}` on
`x ≥ 3`, and `‖1_{[b_g, ∞)}(1 + x)^qg_v‖_{X_s} ≤ CK'(1 + a)^{1/4}/√P`. -/
theorem cutoff_dilation_fixed {q cP : ℝ} (hq : 0 ≤ q) (hcP : 0 < cP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a P δ R Kχ Ξ bg bh K Cv : ℝ} {v v' χ χ' : ℝ → ℝ},
      2 ≤ a → 1 ≤ P → P ≤ cP * √a * exp (a / 2) → 0 < δ → 0 < R → 0 ≤ Kχ → 4 ≤ Ξ →
      0 ≤ K → 0 ≤ Cv → 1 ≤ bh → bh < bg → bh ≤ 2 → bg ≤ 3 →
      (∀ X, HasDerivAt χ (χ' X) X) → (∀ X, 0 ≤ χ X ∧ χ X ≤ 1) → (∀ X, |χ' X| ≤ Kχ) →
      (∀ X, 2 * R ≤ X → χ X = 0) →
      (∀ x ∈ Icc bg (2 * Ξ), HasDerivAt v (v' x) x) →
      (∀ x ∈ Icc bg (2 * Ξ), |v x| ≤ Cv * δ * √(1 + x)) →
      (∀ x ∈ Icc bg (bh + 2 / a), |x * v' x| ≤ K * P * δ) →
      (∀ x ∈ Icc (bh + 2 / a) (2 * Ξ), |x * v' x| ≤ K * δ * (1 + x) ^ (5 / 2 : ℝ)) →
      (∀ x ∈ Icc bg 3, |cutDil χ v (R / Ξ) P δ x| ≤ 32 * (K + 4 * R * Kχ * Cv)) ∧
      (∀ x, bg ≤ x → |cutDil χ v (R / Ξ) P δ x| ≤
        (K + 4 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ)) ∧
      (∀ x, 3 ≤ x → |cutDil χ v (R / Ξ) P δ x| ≤
        (K + 4 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) / P) ∧
      IntegrableOn (fun x => ((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2 * gw a x) (Ici bg) ∧
      √(∫ x in Ici bg, ((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2 * gw a x) ≤
        C * (K + 4 * R * Kχ * Cv) * (1 + a) ^ (1 / 4 : ℝ) / √P := by
  obtain ⟨C, hC, hW⟩ := window_gauss_bound (d := 2 * q + 5) (γ := 1) (by linarith) one_pos hcP
  refine ⟨√C, Real.sqrt_nonneg _, ?_⟩
  intro a P δ R Kχ Ξ bg bh K Cv v v' χ χ' ha hP hscale hδ hR hKχ hΞ hK hCv hbh1 hbhg hbh2 hbg3
    hχd hχ01 hχ' hχ0 hvd hvb hnear hfar
  have hP0 : 0 < P := by linarith
  have hPδ : 0 < P * δ := mul_pos hP0 hδ
  have hΞ0 : 0 < Ξ := by linarith
  have hlam : 0 ≤ R / Ξ := div_nonneg hR.le hΞ0.le
  have hRK : 0 ≤ R * Kχ * Cv := mul_nonneg (mul_nonneg hR.le hKχ) hCv
  have hK'0 : 0 ≤ K + 4 * R * Kχ * Cv := by linarith
  have hb3 : bh + 2 / a ≤ 3 := by
    have : 2 / a ≤ 1 := (div_le_one (by linarith)).mpr ha
    linarith
  -- the product rule bound inside `[b_g, 2Ξ]`
  have hin : ∀ x ∈ Icc bg (2 * Ξ), |cutDil χ v (R / Ξ) P δ x| ≤
      (2 * R * Kχ * (Cv * δ * √(1 + x)) + |x * v' x|) / (P * δ) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hxl : x * (R / Ξ) ≤ 2 * R := by
      rw [mul_div_assoc', div_le_iff₀ hΞ0]; nlinarith [hx.2]
    have h01 : |χ (R / Ξ * x)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hχ01 (R / Ξ * x)).1], (hχ01 _).2⟩
    exact cutDil_inner hPδ hx0 hlam hxl (hχd _) h01 (hχ' _) hKχ (hvd x hx) (hvb x hx) hR.le
  have hs5 : ∀ x : ℝ, 0 ≤ x → 1 ≤ (1 + x) ^ (5 / 2 : ℝ) := fun x hx =>
    Real.one_le_rpow (by linarith) (by norm_num)
  have hsq5 : ∀ x : ℝ, 0 ≤ x → √(1 + x) ≤ (1 + x) ^ (5 / 2 : ℝ) := by
    intro x hx
    rw [rpow_five_halves_eq (by linarith)]
    have : 1 ≤ (1 + x) ^ 2 := by nlinarith
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) this
  -- the near collar
  have hnearb : ∀ x ∈ Icc bg (bh + 2 / a), |cutDil χ v (R / Ξ) P δ x| ≤
      K + 2 * R * Kχ * Cv * √(1 + x) := by
    intro x hx
    have hx2 : x ≤ 2 * Ξ := by linarith [hx.2]
    refine (hin x ⟨hx.1, hx2⟩).trans ?_
    rw [div_le_iff₀ hPδ]
    have hQ : 0 ≤ 2 * R * Kχ * Cv * √(1 + x) * δ :=
      mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hδ.le
    have h3 : 2 * R * Kχ * (Cv * δ * √(1 + x)) ≤ 2 * R * Kχ * Cv * √(1 + x) * δ * P := by
      calc 2 * R * Kχ * (Cv * δ * √(1 + x)) = 2 * R * Kχ * Cv * √(1 + x) * δ * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP hQ
    calc 2 * R * Kχ * (Cv * δ * √(1 + x)) + |x * v' x|
        ≤ 2 * R * Kχ * Cv * √(1 + x) * δ * P + K * P * δ := add_le_add h3 (hnear x hx)
      _ = (K + 2 * R * Kχ * Cv * √(1 + x)) * (P * δ) := by ring
  -- the far region
  have hfarb : ∀ x, bg ≤ x → bh + 2 / a ≤ x → x ≤ 2 * Ξ → |cutDil χ v (R / Ξ) P δ x| ≤
      (K + 2 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) / P := by
    intro x hxg hx1 hx2
    have hx0 : 0 ≤ x := by linarith
    refine (hin x ⟨hxg, hx2⟩).trans ?_
    rw [div_le_div_iff₀ hPδ hP0]
    have h3 : 2 * R * Kχ * (Cv * δ * √(1 + x)) ≤ 2 * R * Kχ * Cv * δ * (1 + x) ^ (5 / 2 : ℝ) := by
      calc 2 * R * Kχ * (Cv * δ * √(1 + x)) = 2 * R * Kχ * Cv * δ * √(1 + x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsq5 x hx0)
            (mul_nonneg (by linarith) hδ.le)
    have h4 := hfar x ⟨hx1, hx2⟩
    have h5 : 2 * R * Kχ * (Cv * δ * √(1 + x)) + |x * v' x| ≤
        (K + 2 * R * Kχ * Cv) * δ * (1 + x) ^ (5 / 2 : ℝ) := by
      have : (K + 2 * R * Kχ * Cv) * δ * (1 + x) ^ (5 / 2 : ℝ) =
          2 * R * Kχ * Cv * δ * (1 + x) ^ (5 / 2 : ℝ) + K * δ * (1 + x) ^ (5 / 2 : ℝ) := by ring
      linarith
    calc (2 * R * Kχ * (Cv * δ * √(1 + x)) + |x * v' x|) * P
        ≤ ((K + 2 * R * Kχ * Cv) * δ * (1 + x) ^ (5 / 2 : ℝ)) * P :=
          mul_le_mul_of_nonneg_right h5 hP0.le
      _ = (K + 2 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) * (P * δ) := by ring
  have hx32 : ∀ x : ℝ, 0 ≤ x → x ≤ 3 → (1 + x) ^ (5 / 2 : ℝ) ≤ 32 := by
    intro x hx0 hx3
    have h1 : (1 + x) ^ (5 / 2 : ℝ) ≤ (4 : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
      rw [rpow_five_halves_eq (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    linarith
  -- the pointwise conclusions
  have hpt2 : ∀ x, bg ≤ x → |cutDil χ v (R / Ξ) P δ x| ≤
      (K + 4 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have h5 := hs5 x hx0
    by_cases hxo : 2 * Ξ < x
    · rw [cutDil_outer hR hΞ0 hχ0 hxo, abs_zero]; positivity
    push Not at hxo
    by_cases hxn : x ≤ bh + 2 / a
    · refine (hnearb x ⟨hx, hxn⟩).trans ?_
      have hsq := hsq5 x hx0
      have e1 : K ≤ K * (1 + x) ^ (5 / 2 : ℝ) := le_mul_of_one_le_right hK h5
      have e2 : 2 * R * Kχ * Cv * √(1 + x) ≤ 4 * R * Kχ * Cv * (1 + x) ^ (5 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * R * Kχ * Cv)
        nlinarith [Real.sqrt_nonneg (1 + x)]
      nlinarith
    · push Not at hxn
      refine (hfarb x hx hxn.le hxo).trans ?_
      rw [div_le_iff₀ hP0]
      have h7 : (K + 2 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) ≤
          (K + 4 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
      have h8 : (K + 4 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) ≤
          (K + 4 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) * P :=
        le_mul_of_one_le_right (mul_nonneg hK'0 (Real.rpow_nonneg (by linarith) _)) hP
      linarith
  refine ⟨fun x hx => ?_, hpt2, fun x hx => ?_, ?_⟩
  · have hx0 : 0 ≤ x := by linarith [hx.1]
    by_cases hxn : x ≤ bh + 2 / a
    · refine (hnearb x ⟨hx.1, hxn⟩).trans ?_
      have hsx : √(1 + x) ≤ 2 := by
        rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [hx.2])
      have : 2 * R * Kχ * Cv * √(1 + x) ≤ 2 * R * Kχ * Cv * 2 :=
        mul_le_mul_of_nonneg_left hsx (by linarith)
      linarith
    · push Not at hxn
      refine (hfarb x hx.1 hxn.le (by linarith [hx.2])).trans ?_
      rw [div_le_iff₀ hP0]
      have h1 := hx32 x hx0 hx.2
      have h2 : (K + 2 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ) ≤ (K + 2 * R * Kχ * Cv) * 32 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
  · by_cases hxo : 2 * Ξ < x
    · rw [cutDil_outer hR hΞ0 hχ0 hxo, abs_zero]; positivity
    push Not at hxo
    refine (hfarb x (by linarith) (by linarith) hxo).trans ?_
    apply div_le_div_of_nonneg_right _ hP0.le
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
  -- the Gaussian bound
  have hgm : Measurable fun x => cutDil χ v (R / Ξ) P δ x := by
    unfold cutDil
    exact ((measurable_id.mul (measurable_deriv _)).neg).div_const _
  have hfm : Measurable fun x => ((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2 := by
    have h1 : Measurable fun x : ℝ => (1 + x) ^ q :=
      (measurable_const.add measurable_id).pow_const q
    exact (h1.mul hgm).pow_const 2
  have henv : ∀ x ∈ Icc bg (2 * Ξ), |((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2| ≤
      (K + 4 * R * Kχ * Cv) ^ 2 * (1 + x) ^ (2 * q + 5) := by
    intro x hx
    have hx0 : 0 < 1 + x := by linarith [hx.1]
    have hb := hpt2 x hx.1
    rw [abs_of_nonneg (sq_nonneg _)]
    have hq0 : 0 ≤ (1 + x) ^ q := Real.rpow_nonneg hx0.le _
    calc ((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2 =
          ((1 + x) ^ q) ^ 2 * |cutDil χ v (R / Ξ) P δ x| ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ ((1 + x) ^ q) ^ 2 * ((K + 4 * R * Kχ * Cv) * (1 + x) ^ (5 / 2 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _)
      _ = (K + 4 * R * Kχ * Cv) ^ 2 * (1 + x) ^ (2 * q + 5) := by
          rw [show (2 * q + 5 : ℝ) = q + q + (5 / 2 + 5 / 2) by ring, Real.rpow_add hx0,
            Real.rpow_add hx0, Real.rpow_add hx0]
          ring
  obtain ⟨hIi, hI⟩ := hW (by linarith) hP0 hscale (by linarith) hfm (sq_nonneg _) henv
  have e1 : (fun x => |((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2| * gw (1 * a) x) =
      fun x => ((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2 * gw a x := by
    funext x; rw [abs_of_nonneg (sq_nonneg _), one_mul]
  rw [e1] at hIi hI
  have hvan : ∀ x ∈ Ici bg \ Icc bg (2 * Ξ),
      ((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2 * gw a x = 0 := by
    intro x hx
    have hxo : 2 * Ξ < x := by
      by_contra h
      push Not at h
      exact hx.2 ⟨hx.1, h⟩
    rw [cutDil_outer hR hΞ0 hχ0 hxo]; ring
  refine ⟨hIi.of_forall_sdiff_eq_zero measurableSet_Ici hvan, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self hvan]
  have hA : 0 < 1 + a := by linarith
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
  have h14 : ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 = (1 + a) ^ (1 / 2 : ℝ) := by
    rw [sq, ← Real.rpow_add hA]; norm_num
  have key : C * (K + 4 * R * Kχ * Cv) ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-(1 : ℝ)) =
      (√C * (K + 4 * R * Kχ * Cv) * (1 + a) ^ (1 / 4 : ℝ) / √P) ^ 2 := by
    have e : (√C * (K + 4 * R * Kχ * Cv) * (1 + a) ^ (1 / 4 : ℝ) / √P) ^ 2 =
        √C ^ 2 * (K + 4 * R * Kχ * Cv) ^ 2 * ((1 + a) ^ (1 / 4 : ℝ)) ^ 2 / √P ^ 2 := by
      rw [div_pow]; ring
    rw [e, Real.sq_sqrt hC, h14, Real.sq_sqrt hP0.le, Real.rpow_neg_one]
    ring
  have hI' : ∫ x in Icc bg (2 * Ξ), ((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2 * gw a x ≤
      C * (K + 4 * R * Kχ * Cv) ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-(1 : ℝ)) := by
    simpa using hI
  calc √(∫ x in Icc bg (2 * Ξ), ((1 + x) ^ q * cutDil χ v (R / Ξ) P δ x) ^ 2 * gw a x)
      ≤ √(C * (K + 4 * R * Kχ * Cv) ^ 2 * (1 + a) ^ (1 / 2 : ℝ) * P ^ (-(1 : ℝ))) :=
        Real.sqrt_le_sqrt hI'
    _ = √C * (K + 4 * R * Kχ * Cv) * (1 + a) ^ (1 / 4 : ℝ) / √P := by
        rw [key, Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK'0)
          (Real.rpow_nonneg hA.le _)) hsP.le)]

/-- **The remote tail `(hottempgradv5:remotetail)`**: for fixed `A, q ≥ 0` there are `C, m` such
that, with `R₀ = √(2A) + 3`, every measurable `g` with `|g| ≤ K₀(1 + a)^{m₀}P^{-1}(1 + x)^{5/2}` on
`x ≥ 3` has `‖1_{(R₀, ∞)}(1 + x)^qg‖_{X_s} ≤ C(1 + a)^mP^{-A}` when `1 ≤ P ≤ c_P√a e^{a/2}`. -/
theorem cutoff_remote_tail {A q cP K₀ m₀ : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hcP : 0 < cP)
    (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧ ∀ {a P : ℝ} {g : ℝ → ℝ}, 1 ≤ a → 1 ≤ P →
      P ≤ cP * √a * exp (a / 2) → Measurable g →
      (∀ x, 3 ≤ x → |g x| ≤ K₀ * (1 + a) ^ m₀ * (1 + x) ^ (5 / 2 : ℝ) / P) →
      √(∫ x in Ioi (transferRadius 0 A), ((1 + x) ^ q * g x) ^ 2 * gw a x) ≤
        C * (1 + a) ^ m * P ^ (-A) := by
  obtain ⟨C, m, hC, hm, hT⟩ := gaussian_transfer_tail_poly (R := 1) (B := 0) (q₀ := 5 / 2)
    (q := q) (A := A) (cP := cP) (K₀ := K₀) (m₀ := m₀) (k := 1 / 2) le_rfl le_rfl
    (by norm_num) hq hA hcP hK₀ hm₀ (by norm_num)
  refine ⟨√C, m / 2, Real.sqrt_nonneg _, by linarith, ?_⟩
  intro a P g ha hP hscale hg hbound
  have hP0 : 0 < P := by linarith
  have hA0 : 0 < 1 + a := by linarith
  set g' : ℝ → ℝ := fun x => if 3 ≤ x then g x else 0 with hg'
  have hg'm : Measurable g' := Measurable.ite measurableSet_Ici hg measurable_const
  have hscale' : P ≤ cP * (1 + a) ^ (1 / 2 : ℝ) * exp (a / 2) := by
    have h1 : √a ≤ (1 + a) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    exact hscale.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcP.le)
      (exp_pos _).le)
  have hbd : ∀ x, 0 ≤ x → |g' x| ≤ K₀ * (1 + a) ^ m₀ * P ^ (0 : ℝ) * (1 + x) ^ (5 / 2 : ℝ) := by
    intro x hx
    rw [Real.rpow_zero, mul_one]
    have hnn : 0 ≤ K₀ * (1 + a) ^ m₀ * (1 + x) ^ (5 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg hK₀ (Real.rpow_nonneg hA0.le _)) (Real.rpow_nonneg (by linarith) _)
    by_cases h3 : 3 ≤ x
    · simp only [hg', h3, ↓reduceIte]
      refine (hbound x h3).trans ?_
      rw [div_le_iff₀ hP0]
      exact le_mul_of_one_le_right hnn hP
    · simp only [hg', h3, ↓reduceIte, abs_zero]; exact hnn
  obtain ⟨-, hI⟩ := hT (as := a) (at' := a) (Ps := P) (Pt := P) ha (by simp) hP hP0
    (div_self hP0.ne').le hscale' hg'm hbd
  have hR₀ := three_le_transferRadius 0 A
  have hcongr : ∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * g' x ^ 2 * gw a x =
      ∫ x in Ioi (transferRadius 0 A), ((1 + x) ^ q * g x) ^ 2 * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx3 : 3 ≤ x := le_trans hR₀ (le_of_lt hx)
    have hx0 : 0 < 1 + x := by linarith
    have e : (1 + x) ^ (2 * q) = ((1 + x) ^ q) ^ 2 := by
      rw [two_mul, Real.rpow_add hx0, sq]
    simp only [hg', hx3, ↓reduceIte]
    rw [e]; ring
  rw [hcongr] at hI
  have hPA : P ^ (-(2 * A)) = (P ^ (-A)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num; ring_nf
  have hma : (1 + a) ^ m = ((1 + a) ^ (m / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
  calc √(∫ x in Ioi (transferRadius 0 A), ((1 + x) ^ q * g x) ^ 2 * gw a x)
      ≤ √(C * (1 + a) ^ m * P ^ (-(2 * A))) := Real.sqrt_le_sqrt hI
    _ = √C * (1 + a) ^ (m / 2) * P ^ (-A) := by
        rw [hPA, hma, show C * ((1 + a) ^ (m / 2)) ^ 2 * (P ^ (-A)) ^ 2 =
          (√C * (1 + a) ^ (m / 2) * P ^ (-A)) ^ 2 by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC]]
        exact Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.rpow_nonneg hA0.le _)) (Real.rpow_nonneg hP0.le _))

/-- **The prepared temperature component**: if the cold and wider-strip estimates supply
`‖1_{[0, b_g)}g‖_{X_s} ≤ M₁/√P` and `sup_{[0, b_g]}|g| ≤ M₂`, while `‖1_{[b_g, ∞)}g‖_{X_s} ≤ G/√P` and
`sup_{[b_g, 3]}|g| ≤ S`, then `√P‖g‖_{X_s} ≤ M₁ + G` and `sup_{[0, 3]}|g| ≤ max(M₂, S)`: the
temperature terms of the prepared norm `√P‖g‖_{X_s} + sup_{[0, 3]}|g|` are bounded. -/
theorem cutoff_prepared {bg M₁ M₂ G S a P : ℝ} {g : ℝ → ℝ} (hP : 0 < P) (hbg : 0 ≤ bg)
    (hint0 : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ico 0 bg))
    (hint1 : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ici bg))
    (hcold : √(∫ x in Ico 0 bg, g x ^ 2 * gw a x) ≤ M₁ / √P)
    (hhot : √(∫ x in Ici bg, g x ^ 2 * gw a x) ≤ G / √P)
    (hsup0 : ∀ x ∈ Icc 0 bg, |g x| ≤ M₂) (hsup1 : ∀ x ∈ Icc bg 3, |g x| ≤ S) :
    √P * √(∫ x in Ici 0, g x ^ 2 * gw a x) ≤ M₁ + G ∧ ∀ x ∈ Icc 0 3, |g x| ≤ max M₂ S := by
  constructor
  · have hdisj : Disjoint (Ico 0 bg) (Ici bg) :=
      Set.disjoint_left.mpr fun x hx hx' => absurd (mem_Ici.mp hx') (not_le.mpr hx.2)
    have hU : Ico 0 bg ∪ Ici bg = Ici 0 := Ico_union_Ici_eq_Ici hbg
    rw [← hU, setIntegral_union hdisj measurableSet_Ici hint0 hint1]
    have hA0 : 0 ≤ ∫ x in Ico 0 bg, g x ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ico fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
    have hB0 : 0 ≤ ∫ x in Ici bg, g x ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ici fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
    set I₀ := ∫ x in Ico 0 bg, g x ^ 2 * gw a x with hI₀
    set I₁ := ∫ x in Ici bg, g x ^ 2 * gw a x with hI₁
    have hsub : √(I₀ + I₁) ≤ √I₀ + √I₁ := by
      have h1 : I₀ + I₁ ≤ (√I₀ + √I₁) ^ 2 := by
        nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0,
          mul_nonneg (Real.sqrt_nonneg I₀) (Real.sqrt_nonneg I₁)]
      calc √(I₀ + I₁) ≤ √((√I₀ + √I₁) ^ 2) := Real.sqrt_le_sqrt h1
        _ = √I₀ + √I₁ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsP : 0 < √P := Real.sqrt_pos.mpr hP
    have e : √P * (M₁ / √P + G / √P) = M₁ + G := by field_simp
    calc √P * √(I₀ + I₁) ≤ √P * (√I₀ + √I₁) := mul_le_mul_of_nonneg_left hsub hsP.le
      _ ≤ √P * (M₁ / √P + G / √P) := mul_le_mul_of_nonneg_left (add_le_add hcold hhot) hsP.le
      _ = M₁ + G := e
  · intro x hx
    rcases le_total x bg with h | h
    · exact (hsup0 x ⟨hx.1, h⟩).trans (le_max_left _ _)
    · exact (hsup1 x ⟨h, hx.2⟩).trans (le_max_right _ _)

lemma measurable_cutDil (χ v : ℝ → ℝ) (lam P δ : ℝ) : Measurable fun x => cutDil χ v lam P δ x := by
  unfold cutDil
  exact ((measurable_id.mul (measurable_deriv _)).neg).div_const _

set_option maxHeartbeats 4000000 in
/-- **Corollary `hottempgradv5:cutoff`, as stated.** Under the hypotheses of Theorem
`hottempgradv5:theorem` (as in `hot_temp_gradient_raw`) with `a ≥ 2`, and a fixed physical cutoff
`0 ≤ χ ≤ 1`, `|χ'| ≤ K_χ`, `χ = 0` on `[2R, ∞)`, the field `g_v = D(χ_sv)/(Pδ)`, `χ_s(x) = χ(λx)`,
`λ = R/Ξ`, satisfies at every `s ∈ [s₀, s₁]`, with `μ = max(1, m)`:
`(hottempgradv5:cutpoint)` `sup_{[b_g, 3]}|g_v| ≤ N_pa^μ`, `|g_v| ≤ N_pa^μ(1 + x)^{5/2}` on `x ≥ b_g`,
the improvement `|g_v| ≤ N_pa^μP^{-1}(1 + x)^{5/2}` on `x ≥ 3`,
`(hottempgradv5:cutgaussian)` `‖1_{[b_g, ∞)}(1 + x)^qg_v‖_{X_s} ≤ N_ga^μ(1 + a)^{1/4}/√P`,
`(hottempgradv5:remotetail)` `‖1_{(R₀, ∞)}(1 + x)^qg_v‖_{X_s} ≤ C_t(1 + a)^{m_t}P^{-A}` with the fixed
`R₀ = √(2A) + 3 ≥ 3`, and, if the cold and wider-strip estimates supply the Gaussian and
compact-supremum bounds on `[0, b_g]`, the temperature terms of the prepared norm are bounded. -/
theorem hot_temp_cutoff {Kh Kg c₀ Cl Cm Kin m cP q ρ C₀ CF L Nc A J R Kχ Atail : ℝ}
    {χ χ' : ℝ → ℝ} (hKh : 0 < Kh) (hKg : Kh < Kg) (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm) (hKin : 0 ≤ Kin)
    (hm : 0 ≤ m) (hcP : 0 < cP) (hq : 0 ≤ q) (hρ : 2 ≤ ρ) (hC₀ : 0 ≤ C₀) (hCF : 0 ≤ CF)
    (hL : 0 ≤ L) (hNc : 0 ≤ Nc) (hJ : 0 ≤ J) (hR : 0 < R) (hKχ : 0 ≤ Kχ) (hAt : 0 ≤ Atail)
    (hχd : ∀ X, HasDerivAt χ (χ' X) X) (hχ01 : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1) (hχ' : ∀ X, |χ' X| ≤ Kχ)
    (hχ0 : ∀ X, 2 * R ≤ X → χ X = 0) :
    ∃ P₀ Np Ng Ct mt Ng0 : ℝ, 0 ≤ Np ∧ 0 ≤ Ng ∧ 0 ≤ Ng0 ∧
      ∀ {s₀ s₁ : ℝ} {a P δ Ξ aeff e ε c B : ℝ → ℝ} {v H E₀ yh w0dot r Fav F : ℝ → ℝ → ℝ},
      SlowChart s₀ s₁ Cl a P δ Ξ aeff e → Continuous aeff →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t) →
      ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ 4 * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ContDiffOn ℝ 2 (v t) (Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t))) →
      ContinuousOn (Function.uncurry (dSpace v))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        HasDerivAt (fun t' => v t' y) (dTime v t y) t) →
      ContinuousOn (Function.uncurry (dTime v))
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      ContinuousOn (Function.uncurry H)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut Kh c₀ (P p.1) < p.2 ∧ p.2 < 4 * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        dTime v t y = dSpace2 v t y - aeff t * y * dSpace v t y + H t y) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut Kh c₀ (P t) ≤ y → y ≤ 4 * Ξ t →
        -(Cm * δ t * √(y / stripCut Kh c₀ (P t))) ≤ v t y ∧
          v t y ≤ δ t * (2 - √(stripCut Kh c₀ (P t) / y))) →
      (∀ t ∈ Ioo s₀ s₁, e t ≤ ε t ∧ ε t ≤ a t * δ t ∧ δ t ≤ 1 ∧ |c t| ≤ Nc * δ t ∧
        P t ^ (-A) ≤ a t * δ t ∧ C₀ + 2 ≤ B t) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut Kh c₀ (P t)) (4 * Ξ t),
        0 < E₀ t y ∧ |yh t y + 2 * log y| ≤ C₀ ∧ |w0dot t y| ≤ C₀ ∧ 0 ≤ r t y ∧
        r t y ≤ P t ^ (-A) * y ^ (-(7 / 4 : ℝ)) ∧
        |Fav t y| ≤ C₀ / (a t * y ^ 2) + P t ^ (-A) * y ^ (-(7 / 4 : ℝ)) ∧
        -B t ≤ yh t y ∧ 0 ≤ 1 + (yh t y + v t y) / (ρ * B t) ∧ 0 ≤ F t y ∧
        F t y ≤ CF * a t * δ t ^ 2 * P t ^ (-J) / E₀ t y * √(stripCut Kh c₀ (P t) / y) ∧
        H t y = ε t * v t y + L * E₀ t y *
          exp (v t y + QBf ρ (B t) (yh t y + v t y) - QBf ρ (B t) (yh t y)) * F t y +
          (-r t y - e t * w0dot t y + ε t * yh t y + c t * Fav t y)) →
      (∀ y ∈ Ioo (stripCut Kh c₀ (P s₀)) (stripCut Kh c₀ (P s₀) + 3 / a s₀),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * a s₀ ^ m * P s₀ * δ s₀) →
      (∀ y ∈ Ioo (stripCut Kh c₀ (P s₀) + 1 / a s₀) (4 * Ξ s₀),
        HasDerivAt (v s₀) (deriv (v s₀) y) y ∧
          |deriv (v s₀) y| ≤ Kin * a s₀ ^ m * δ s₀ * (1 + y) ^ (3 / 2 : ℝ)) →
      (∀ t ∈ Icc s₀ s₁, P t ≤ cP * √(a t) * exp (a t / 2)) →
      (∀ t ∈ Icc s₀ s₁, 2 ≤ a t) →
      ∀ s ∈ Icc s₀ s₁,
        (∀ x ∈ Icc (stripCut Kg c₀ (P s)) 3, |cutDil χ (v s) (R / Ξ s) (P s) (δ s) x| ≤ Np * a s ^ max 1 m) ∧
        (∀ x, stripCut Kg c₀ (P s) ≤ x → |cutDil χ (v s) (R / Ξ s) (P s) (δ s) x| ≤ Np * a s ^ max 1 m * (1 + x) ^ (5 / 2 : ℝ)) ∧
        (∀ x, 3 ≤ x → |cutDil χ (v s) (R / Ξ s) (P s) (δ s) x| ≤ Np * a s ^ max 1 m * (1 + x) ^ (5 / 2 : ℝ) / P s) ∧
        √(∫ x in Ici (stripCut Kg c₀ (P s)), ((1 + x) ^ q * cutDil χ (v s) (R / Ξ s) (P s) (δ s) x) ^ 2 * gw (a s) x) ≤
          Ng * a s ^ max 1 m * (1 + a s) ^ (1 / 4 : ℝ) / √(P s) ∧
        √(∫ x in Ioi (transferRadius 0 Atail), ((1 + x) ^ q * cutDil χ (v s) (R / Ξ s) (P s) (δ s) x) ^ 2 * gw (a s) x) ≤
          Ct * (1 + a s) ^ mt * P s ^ (-Atail) ∧
        (∀ M₁ M₂ : ℝ, IntegrableOn (fun x => cutDil χ (v s) (R / Ξ s) (P s) (δ s) x ^ 2 * gw (a s) x) (Ico 0 (stripCut Kg c₀ (P s))) →
          √(∫ x in Ico 0 (stripCut Kg c₀ (P s)), cutDil χ (v s) (R / Ξ s) (P s) (δ s) x ^ 2 * gw (a s) x) ≤ M₁ / √(P s) →
          (∀ x ∈ Icc 0 (stripCut Kg c₀ (P s)), |cutDil χ (v s) (R / Ξ s) (P s) (δ s) x| ≤ M₂) →
          √(P s) * √(∫ x in Ici 0, cutDil χ (v s) (R / Ξ s) (P s) (δ s) x ^ 2 * gw (a s) x) ≤
            M₁ + Ng0 * a s ^ max 1 m * (1 + a s) ^ (1 / 4 : ℝ) ∧
          ∀ x ∈ Icc 0 3, |cutDil χ (v s) (R / Ξ s) (P s) (δ s) x| ≤ max M₂ (Np * a s ^ max 1 m)) := by
  obtain ⟨P₀, N, Nq, hN, hNq, hmain⟩ := hot_temp_gradient_raw (c₀ := c₀) (A := A) (q := q) hKh hKg
    hCl hCm hKin hm hcP hq hρ hC₀ hCF hL hNc hJ
  obtain ⟨Cg, hCg, hfix⟩ := cutoff_dilation_fixed hq hcP
  obtain ⟨Cg0, hCg0, hfix0⟩ := cutoff_dilation_fixed (q := 0) le_rfl hcP
  have hμ0 : (0 : ℝ) ≤ max 1 m := le_trans zero_le_one (le_max_left _ _)
  have hK₀ : 0 ≤ N + 4 * R * Kχ * (Cm + 2) :=
    add_nonneg hN (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR.le) hKχ) (by linarith))
  obtain ⟨Ct, mt, hCt, hmt, htail⟩ := cutoff_remote_tail (A := Atail) (q := q)
    (K₀ := N + 4 * R * Kχ * (Cm + 2)) (m₀ := max 1 m) hAt hq hcP hK₀ hμ0
  refine ⟨max P₀ (max (exp (|c₀| / Kh + 1)) ((2 * Kg + |c₀| + 1) ^ 2)),
    32 * (N + 4 * R * Kχ * (Cm + 2)), Cg * (N + 4 * R * Kχ * (Cm + 2)), Ct, mt,
    Cg0 * (N + 4 * R * Kχ * (Cm + 2)), by linarith, mul_nonneg hCg hK₀, mul_nonneg hCg0 hK₀, ?_⟩
  intro s₀ s₁ a P δ Ξ aeff e ε c B v H E₀ yh w0dot r Fav F hS hAc hbig hvc hsp hdxc htime hdtc
    hHc hpde hval hslow hraw hin1 hin2 hscale ha2 s hs
  have hM0 : 0 ≤ max P₀ (max (exp (|c₀| / Kh + 1)) ((2 * Kg + |c₀| + 1) ^ 2)) :=
    le_trans (le_trans (exp_pos _).le (le_max_left _ _)) (le_max_right _ _)
  have hbig' : ∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t ∧ 4 ≤ Ξ t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hbig t ht
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h1, h2⟩
  obtain ⟨hnear, hfar, -⟩ :=
    hmain hS hAc hbig' hvc hsp hdxc htime hdtc hHc hpde hval hslow hraw hin1 hin2 hscale
  obtain ⟨ha1, hP1, hδ0, hΞ0, -, -, -⟩ := hS.pos s hs
  have hΞ4 := (hbig s hs).2
  have has2 := ha2 s hs
  have hPpos : 0 < P s := by linarith
  -- the cuts at time `s`
  have hPM : max P₀ (max (exp (|c₀| / Kh + 1)) ((2 * Kg + |c₀| + 1) ^ 2)) ≤ P s := by
    have ha2' : 1 ≤ a s ^ 2 := by nlinarith
    exact le_trans (le_mul_of_one_le_right hM0 ha2') (hbig s hs).1
  have hPe : exp (|c₀| / Kh + 1) ≤ P s :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hPM
  have hPK : (2 * Kg + |c₀| + 1) ^ 2 ≤ P s :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hPM
  have hlogP : |c₀| / Kh + 1 ≤ log (P s) := by
    rw [← Real.log_exp (|c₀| / Kh + 1)]; exact Real.log_le_log (exp_pos _) hPe
  have hcK : 0 ≤ |c₀| / Kh := div_nonneg (abs_nonneg _) hKh.le
  have hlog1 : 1 ≤ log (P s) := by linarith
  have hc₀K : |c₀| ≤ log (P s) * Kh := (div_le_iff₀ hKh).mp (by linarith)
  have hbh1 : 1 ≤ stripCut Kh c₀ (P s) := by
    unfold stripCut
    have : 0 ≤ (Kh * log (P s) - c₀) / P s :=
      div_nonneg (by linarith [le_abs_self c₀]) hPpos.le
    linarith
  have hbhg : stripCut Kh c₀ (P s) < stripCut Kg c₀ (P s) := by
    unfold stripCut
    have : (Kh * log (P s) - c₀) / P s < (Kg * log (P s) - c₀) / P s := by
      apply div_lt_div_of_pos_right _ hPpos
      nlinarith
    linarith
  have hsq0 : 0 ≤ √(P s) := Real.sqrt_nonneg _
  have hsq1 : 1 ≤ √(P s) := by
    have := Real.sqrt_le_sqrt hP1
    rwa [Real.sqrt_one] at this
  have hsqK : 2 * Kg + |c₀| + 1 ≤ √(P s) := by
    calc 2 * Kg + |c₀| + 1 = √((2 * Kg + |c₀| + 1) ^ 2) :=
          (Real.sqrt_sq (by have := abs_nonneg c₀; linarith)).symm
      _ ≤ √(P s) := Real.sqrt_le_sqrt hPK
  have hsqsq : √(P s) * √(P s) = P s := Real.mul_self_sqrt hPpos.le
  have hlogsq : log (P s) ≤ 2 * √(P s) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hPpos)
    rw [Real.log_sqrt hPpos.le] at h1
    linarith
  have hbg2 : stripCut Kg c₀ (P s) ≤ 2 := by
    unfold stripCut
    have h1 : (Kg * log (P s) - c₀) / P s ≤ 1 := by
      rw [div_le_one hPpos]
      have h2 : Kg * log (P s) ≤ Kg * (2 * √(P s)) := mul_le_mul_of_nonneg_left hlogsq (by linarith)
      have h3 : |c₀| ≤ |c₀| * √(P s) := le_mul_of_one_le_right (abs_nonneg _) hsq1
      have h4 : (2 * Kg + |c₀|) * √(P s) ≤ (√(P s) - 1) * √(P s) :=
        mul_le_mul_of_nonneg_right (by linarith) hsq0
      nlinarith [neg_abs_le c₀]
    linarith
  have hbh2 : stripCut Kh c₀ (P s) ≤ 2 := le_trans hbhg.le hbg2
  -- differentiability and the value bound on `[b_g, 2Ξ]`
  have hvd : ∀ x ∈ Icc (stripCut Kg c₀ (P s)) (2 * Ξ s), HasDerivAt (v s) (deriv (v s) x) x := by
    intro x hx
    have hx1 : stripCut Kh c₀ (P s) < x := lt_of_lt_of_le hbhg hx.1
    have hx2 : x < 4 * Ξ s := by linarith [hx.2]
    rcases eq_or_lt_of_le hs.1 with h | h
    · have ha0 : 0 < a s₀ := by rw [h]; linarith
      rw [← h] at hx1 hx2 ⊢
      by_cases hxn : x < stripCut Kh c₀ (P s₀) + 3 / a s₀
      · exact (hin1 x ⟨hx1, hxn⟩).1
      · push Not at hxn
        have : 1 / a s₀ < 3 / a s₀ := div_lt_div_of_pos_right (by norm_num) ha0
        exact (hin2 x ⟨by linarith, hx2⟩).1
    · exact (((hsp s ⟨h, hs.2⟩).differentiableOn (by norm_num)) x ⟨hx1, hx2⟩).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩) |>.hasDerivAt
  have hvb : ∀ x ∈ Icc (stripCut Kg c₀ (P s)) (2 * Ξ s), |v s x| ≤ (Cm + 2) * δ s * √(1 + x) := by
    intro x hx
    have hx1 : stripCut Kh c₀ (P s) ≤ x := le_trans hbhg.le hx.1
    have hx2 : x ≤ 4 * Ξ s := by linarith [hx.2]
    obtain ⟨hlo, hhi⟩ := hval s hs x hx1 hx2
    have hy0 : 1 ≤ x := le_trans hbh1 hx1
    have hs1 : 1 ≤ √(1 + x) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x by linarith)
      rwa [Real.sqrt_one] at this
    have hs2 : √(x / stripCut Kh c₀ (P s)) ≤ √(1 + x) := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ (by linarith)]; nlinarith)
    have hs3 : 0 ≤ √(stripCut Kh c₀ (P s) / x) := Real.sqrt_nonneg _
    have e1 : Cm * δ s * √(x / stripCut Kh c₀ (P s)) ≤ Cm * δ s * √(1 + x) :=
      mul_le_mul_of_nonneg_left hs2 (mul_nonneg hCm hδ0.le)
    have e2 : 0 ≤ Cm * δ s * √(1 + x) := mul_nonneg (mul_nonneg hCm hδ0.le) (by linarith)
    have e3 : δ s * 1 ≤ δ s * √(1 + x) := mul_le_mul_of_nonneg_left hs1 hδ0.le
    have e4 : 0 ≤ δ s * √(stripCut Kh c₀ (P s) / x) := mul_nonneg hδ0.le hs3
    rw [abs_le]; constructor <;> linarith
  -- the fixed-time results with `K = Na^μ`
  have hAμ1 : 1 ≤ a s ^ max 1 m := Real.one_le_rpow ha1 hμ0
  have hAμ : a s ^ max 1 m ≤ (1 + a s) ^ max 1 m :=
    Real.rpow_le_rpow (by linarith) (by linarith) hμ0
  have hKn : 0 ≤ N * a s ^ max 1 m := mul_nonneg hN (by linarith)
  have hKK : N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2) ≤
      (N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m := by
    have h4 : 0 ≤ 4 * R * Kχ * (Cm + 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR.le) hKχ) (by linarith)
    nlinarith
  have hbg3 : stripCut Kg c₀ (P s) ≤ 3 := by linarith
  obtain ⟨h1, h2, h3, -, h4⟩ := hfix (K := N * a s ^ max 1 m) (Cv := Cm + 2) (R := R) (Kχ := Kχ)
    (v' := deriv (v s)) has2 hP1 (hscale s hs) hδ0 hR hKχ hΞ4 hKn (by linarith) hbh1 hbhg hbh2
    hbg3 hχd hχ01 hχ' hχ0 hvd hvb (hnear s hs) (hfar s hs)
  obtain ⟨-, -, -, hint0, h40⟩ := hfix0 (K := N * a s ^ max 1 m) (Cv := Cm + 2) (R := R) (Kχ := Kχ)
    (v' := deriv (v s)) has2 hP1 (hscale s hs) hδ0 hR hKχ hΞ4 hKn (by linarith) hbh1 hbhg hbh2
    hbg3 hχd hχ01 hχ' hχ0 hvd hvb (hnear s hs) (hfar s hs)
  have hsP : 0 < √(P s) := Real.sqrt_pos.mpr hPpos
  have hA4 : 0 ≤ (1 + a s) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · refine (h1 x hx).trans ?_
    calc 32 * (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2))
        ≤ 32 * ((N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) := by linarith
      _ = 32 * (N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m := by ring
  · refine (h2 x hx).trans ?_
    have h5 : 0 ≤ (1 + x) ^ (5 / 2 : ℝ) :=
      Real.rpow_nonneg (by linarith [hbh1, hbhg.le, hx]) _
    calc (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2)) * (1 + x) ^ (5 / 2 : ℝ)
        ≤ ((N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) * (1 + x) ^ (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hKK h5
      _ ≤ (32 * (N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) * (1 + x) ^ (5 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ h5
          nlinarith
  · refine (h3 x hx).trans ?_
    have h5 : 0 ≤ (1 + x) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    apply div_le_div_of_nonneg_right _ hPpos.le
    calc (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2)) * (1 + x) ^ (5 / 2 : ℝ)
        ≤ ((N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) * (1 + x) ^ (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hKK h5
      _ ≤ (32 * (N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) * (1 + x) ^ (5 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ h5
          nlinarith
  · refine h4.trans ?_
    apply div_le_div_of_nonneg_right _ hsP.le
    calc Cg * (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2)) * (1 + a s) ^ (1 / 4 : ℝ)
        ≤ Cg * ((N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) * (1 + a s) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK hCg) hA4
      _ = Cg * (N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m * (1 + a s) ^ (1 / 4 : ℝ) := by ring
  · refine htail ha1 hP1 (hscale s hs) (measurable_cutDil _ _ _ _ _) fun x hx => ?_
    refine (h3 x hx).trans ?_
    have h5 : 0 ≤ (1 + x) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    apply div_le_div_of_nonneg_right _ hPpos.le
    calc (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2)) * (1 + x) ^ (5 / 2 : ℝ)
        ≤ ((N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) * (1 + x) ^ (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hKK h5
      _ ≤ (N + 4 * R * Kχ * (Cm + 2)) * (1 + a s) ^ max 1 m * (1 + x) ^ (5 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ h5
          exact mul_le_mul_of_nonneg_left hAμ hK₀
  · intro M₁ M₂ hI0 hcold hsup0
    have hz : ∀ x : ℝ, ((1 + x) ^ (0 : ℝ) * cutDil χ (v s) (R / Ξ s) (P s) (δ s) x) ^ 2 * gw (a s) x = cutDil χ (v s) (R / Ξ s) (P s) (δ s) x ^ 2 * gw (a s) x := by
      intro x; rw [Real.rpow_zero, one_mul]
    simp only [hz] at hint0 h40
    have hprep := cutoff_prepared (S := 32 * (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2))) hPpos
      (by linarith) hI0 hint0 hcold h40 hsup0 h1
    refine ⟨hprep.1.trans ?_, fun x hx => (hprep.2 x hx).trans (max_le_max le_rfl ?_)⟩
    · have : Cg0 * (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2)) * (1 + a s) ^ (1 / 4 : ℝ) ≤
          Cg0 * (N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m * (1 + a s) ^ (1 / 4 : ℝ) := by
        calc Cg0 * (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2)) * (1 + a s) ^ (1 / 4 : ℝ)
            ≤ Cg0 * ((N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) * (1 + a s) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK hCg0) hA4
          _ = _ := by ring
      linarith
    · calc 32 * (N * a s ^ max 1 m + 4 * R * Kχ * (Cm + 2))
          ≤ 32 * ((N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m) := by linarith
        _ = 32 * (N + 4 * R * Kχ * (Cm + 2)) * a s ^ max 1 m := by ring

end HotTempCutoff

end ThermoBlowup
