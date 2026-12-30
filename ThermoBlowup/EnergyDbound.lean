/-
# The dilation bound of Lemma `uc8:energy` (`(uc8:Dbound)`)

> **Lemma `uc8:energy`** (last assertion). Consequently
> `‖xY‖ + ‖DY‖ ≤ N(a)[‖(1+x)g‖ + ‖Y‖ + P‖Y‖_{Y₀}]`.                       `(uc8:Dbound)`

Here `DY = xY'`. The paper's proof: the remainder in `(uc8:en2)` is `N(a)‖Y‖²_{Y₀} + 𝓗_{x²}`
with `𝓗_{x²} ≤ N(a)P‖Y‖_{Y₀}‖xY‖`; then `(uc8:en2)` gives
`‖xY‖ ≤ N(‖xg‖ + P‖Y‖_{Y₀} + ‖Y‖)` and `‖xY'‖² ≤ N(‖xg‖ + P‖Y‖_{Y₀} + ‖Y‖)²`.

## What is formalized

* `dilation_bound_scalar`: the algebra. If `(λ/4)X² + νD² ≤ GX + Y² + 𝓡` with
  `𝓡 ≤ N₁Y₀² + N₁PY₀X` and `P ≥ 1`, then `X + D ≤ K(G + Y + PY₀)` with `c = 4(1 + N₁)/λ` and
  `K = c + 1 + √((1 + N₁)(c + 2)/ν)`.
* `energy_Dbound`: `(uc8:Dbound)` for the system of `energy_estimate_sq`, with `X = ‖xY‖`,
  `D² = ‖xu'‖² + ‖xv'‖²`, `G = ‖xg‖ ≤ ‖(1+x)g‖`, `Y = ‖Y‖` and `Y₀` the observation norm. The bound
  on the remainder (from (H1)–(H4) and the estimate of `𝓗_{x²}`) is the hypothesis.
-/
import ThermoBlowup.WeightedEnergy

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **The algebra of `(uc8:Dbound)`.** If `(λ/4)X² + νD² ≤ GX + Y² + 𝓡` with
`𝓡 ≤ N₁Y₀² + N₁PY₀X`, `P ≥ 1` and all quantities nonnegative, then
`X + D ≤ (c + 1 + √((1 + N₁)(c + 2)/ν))(G + Y + PY₀)`, `c = 4(1 + N₁)/λ`. -/
theorem dilation_bound_scalar {lam ν N₁ P X D G Y Y₀ R : ℝ} (hlam : 0 < lam) (hν : 0 < ν)
    (hN₁ : 0 ≤ N₁) (hP : 1 ≤ P) (hX : 0 ≤ X) (hD : 0 ≤ D) (hG : 0 ≤ G) (hY : 0 ≤ Y)
    (hY₀ : 0 ≤ Y₀) (hen2 : lam / 4 * X ^ 2 + ν * D ^ 2 ≤ G * X + Y ^ 2 + R)
    (hR : R ≤ N₁ * Y₀ ^ 2 + N₁ * P * Y₀ * X) :
    X + D ≤ (4 * (1 + N₁) / lam + 1 + √((1 + N₁) * (4 * (1 + N₁) / lam + 2) / ν)) *
      (G + Y + P * Y₀) := by
  set S := G + Y + P * Y₀ with hS
  set c := 4 * (1 + N₁) / lam with hc
  have hPY : Y₀ ≤ P * Y₀ := le_mul_of_one_le_left hY₀ hP
  have hS0 : 0 ≤ S := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hPY0 : 0 ≤ P * Y₀ := by positivity
  have hGS : G ≤ S := by linarith
  have hYS : Y ≤ S := by linarith
  have hY₀S : Y₀ ≤ S := by linarith
  have hPY₀S : P * Y₀ ≤ S := by linarith
  -- the right-hand side is at most `(1 + N₁)(SX + S²)`
  have hrhs : G * X + Y ^ 2 + R ≤ (1 + N₁) * (S * X + S ^ 2) := by
    have h1 : G * X ≤ S * X := mul_le_mul_of_nonneg_right hGS hX
    have h2 : Y ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hY hYS 2
    have h3 : N₁ * Y₀ ^ 2 ≤ N₁ * S ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY₀ hY₀S 2) hN₁
    have h4 : N₁ * P * Y₀ * X ≤ N₁ * (S * X) := by
      have : P * Y₀ * X ≤ S * X := mul_le_mul_of_nonneg_right hPY₀S hX
      calc N₁ * P * Y₀ * X = N₁ * (P * Y₀ * X) := by ring
        _ ≤ N₁ * (S * X) := mul_le_mul_of_nonneg_left this hN₁
    linarith
  have hνD : 0 ≤ ν * D ^ 2 := by positivity
  -- `X² ≤ c(SX + S²)`
  have hX2 : X ^ 2 ≤ c * (S * X + S ^ 2) := by
    have h : lam / 4 * X ^ 2 ≤ (1 + N₁) * (S * X + S ^ 2) := by linarith
    have e1 : 4 / lam * (lam / 4 * X ^ 2) = X ^ 2 * (lam / lam) := by ring
    rw [div_self hlam.ne', mul_one] at e1
    calc X ^ 2 = 4 / lam * (lam / 4 * X ^ 2) := e1.symm
      _ ≤ 4 / lam * ((1 + N₁) * (S * X + S ^ 2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = c * (S * X + S ^ 2) := by rw [hc]; ring
  -- hence `X ≤ (c + 1)S`
  have hXb : X ≤ (c + 1) * S := by
    by_contra hcon
    push Not at hcon
    have hpos : 0 < X - c * S := by linarith
    have h1 : (c + 1) * S * (X - c * S) < X * (X - c * S) :=
      mul_lt_mul_of_pos_right hcon hpos
    have h2 : (c + 1) * S * S ≤ (c + 1) * S * (X - c * S) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nlinarith [sq_nonneg S]
  -- and `νD² ≤ (1 + N₁)(c + 2)S²`
  have hD2 : D ^ 2 ≤ (1 + N₁) * (c + 2) / ν * S ^ 2 := by
    have h1 : S * X ≤ S * ((c + 1) * S) := mul_le_mul_of_nonneg_left hXb hS0
    have h2 : ν * D ^ 2 ≤ (1 + N₁) * (c + 2) * S ^ 2 := by
      have h3 : (1 + N₁) * (S * X + S ^ 2) ≤ (1 + N₁) * (S * ((c + 1) * S) + S ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 0 ≤ lam / 4 * X ^ 2 := by positivity
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    linarith
  have hDb : D ≤ √((1 + N₁) * (c + 2) / ν) * S := by
    have h0 : 0 ≤ (1 + N₁) * (c + 2) / ν := by positivity
    rw [← Real.sqrt_sq hS0, ← Real.sqrt_mul h0]
    exact (Real.le_sqrt hD (by positivity)).mpr hD2
  linarith

/-- **Lemma `uc8:energy`, `(uc8:Dbound)`.** Under the hypotheses of `energy_estimate_sq`, if the
remainder satisfies `𝓡 ≤ N₁Y₀² + N₁PY₀‖xY‖` with `P ≥ 1` (the paper's
`N(a)‖Y‖²_{Y₀} + 𝓗_{x²}`), then
`‖xY‖ + (‖xu'‖² + ‖xv'‖²)^{1/2} ≤ K(‖xg‖ + ‖Y‖ + PY₀)` with the constant of
`dilation_bound_scalar`. -/
theorem energy_Dbound {a ν lam μ ρ R N₁ P Y₀ : ℝ} (ha : 0 < a) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : 0 ≤ μ) (hmargin : 3 / 2 * (1 - ν) * a + μ + ρ ≤ 3 / 4 * lam) (hlam : 0 < lam)
    (hN₁ : 0 ≤ N₁) (hP : 1 ≤ P) (hY₀ : 0 ≤ Y₀)
    {u u1 u2 v v1 v2 Qu Qv gu gv : ℝ → ℝ}
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (hcQu : ContinuousOn Qu (Ici 0)) (hcQv : ContinuousOn Qv (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1) (pu2 : PolyGrowth u2)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1) (pv2 : PolyGrowth v2)
    (pQu : PolyGrowth Qu) (pQv : PolyGrowth Qv)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) + Qv x = gv x)
    (hreact : -(ρ * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) + R) ≤
      ∫ x in Ioi 0, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x)
    (hR : R ≤ N₁ * Y₀ ^ 2 +
      N₁ * P * Y₀ * √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x)) :
    √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        √((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) ≤
      (4 * (1 + N₁) / lam + 1 + √((1 + N₁) * (4 * (1 + N₁) / lam + 2) / ν)) *
        (√(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) +
          √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + P * Y₀) := by
  have hen2 := energy_estimate_sq ha hν0.le hν1 hμ hmargin hu1 hu2 hv1 hv2 hcu2 hcv2 hcQu hcQv
    pu pu1 pu2 pv pv1 pv2 pQu pQv hequ heqv hreact
  have nX : 0 ≤ ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (gw_pos a x).le
  have nY : 0 ≤ ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (by positivity) (gw_pos a x).le
  have nu1 : 0 ≤ ∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have nv1 : 0 ≤ ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  set IX := ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x
  set IY := ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x
  set IG := ∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x
  set Iu := ∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x
  set Iv := ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x
  have hD2 : √(Iu + Iv) ^ 2 = Iu + Iv := Real.sq_sqrt (by linarith)
  have hX2 : √IX ^ 2 = IX := Real.sq_sqrt nX
  have hY2 : √IY ^ 2 = IY := Real.sq_sqrt nY
  have hνIv : ν * Iv ≤ Iv := mul_le_of_le_one_left nv1 hν1
  apply dilation_bound_scalar hlam hν0 hN₁ hP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hY₀ _ hR
  rw [hD2, hX2, hY2]
  linarith

end ThermoBlowup
