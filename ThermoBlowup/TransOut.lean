import ThermoBlowup.GreenScalar
import Mathlib.Analysis.Complex.Liouville

/-!
# Scalar transition exclusion and the coupled transition reduction: `outv4:theorem`,
`transv4:theorem`, `transv4:derivatives`

* Theorem `outv4:theorem`: `vplus_alt` (`v_{+,d} = 2λ/(Q_d + a)`), `Delta_identity`
  (equation `outv4:Delta`), `perturb_bounds` (`‖x - y‖ ≤ ‖y‖/2 ⟹ ‖y‖/2 ≤ ‖x‖ ≤ 3‖y‖/2`, equations
  `outv4:num`, `outv4:den`), `cout_ratio_bounds`, `fourth_power_comparison`
  (`(a² + s²)² ≤ (a + s)⁴ ≤ 4(a² + s²)²`, giving equation `outv4:bound`).
* Theorem `transv4:theorem`: `nearby_invertible` (`‖u⁻¹(B - u)‖ < 1 ⟹ B` invertible),
  `poly_exp_decay` (`aⁿe^{-ca} → 0`, so `N(a)/P = o(a⁻²)` for `P ≥ e^{ca}`).
* Corollary `transv4:derivatives`: `transition_cauchy` (Cauchy's estimate on a disc of radius
  `ca`), `disc_comparable` (`|ζ - a| ≍ |z - a|`).
-/

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-! ### Theorem `outv4:theorem` -/

/-- **Theorem `outv4:theorem`.** If `Q_d² = a² + 4dλ`, `d ≠ 0` and `Q_d + a ≠ 0`, then
`v_{+,d} = (Q_d - a)/(2d) = 2λ/(Q_d + a)`. -/
theorem vplus_alt {Q a d lam : ℂ} (hQ : Q ^ 2 = a ^ 2 + 4 * d * lam) (hd : d ≠ 0)
    (hQa : Q + a ≠ 0) : (Q - a) / (2 * d) = 2 * lam / (Q + a) := by
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hd) hQa]
  linear_combination hQ

/-- **Theorem `outv4:theorem`, equation `outv4:Delta`.** With `Q₁² = a² + 4λ`,
`Q_ν² = a² + 4νλ` and nonvanishing denominators:
`Δ = v_{+,ν} - v_{+,1} = 8(1 - ν)λ²/((Q₁ + Q_ν)(a + Q_ν)(a + Q₁))`. -/
theorem Delta_identity {Q1 Qν a ν lam : ℂ} (hQ1 : Q1 ^ 2 = a ^ 2 + 4 * lam)
    (hQν : Qν ^ 2 = a ^ 2 + 4 * ν * lam) (hν : ν ≠ 0) (h1 : Q1 + a ≠ 0) (hνa : Qν + a ≠ 0)
    (hs : Q1 + Qν ≠ 0) :
    (Qν - a) / (2 * ν) - (Q1 - a) / (2 * 1) =
      8 * (1 - ν) * lam ^ 2 / ((Q1 + Qν) * (a + Qν) * (a + Q1)) := by
  have hQ1' : Q1 ^ 2 = a ^ 2 + 4 * 1 * lam := by rw [hQ1]; ring
  rw [vplus_alt hQν hν hνa, vplus_alt (Q := Q1) (a := a) (d := 1) (lam := lam) hQ1' one_ne_zero h1,
    div_sub_div _ _ hνa h1]
  have hd2 : (Q1 + Qν) * (a + Qν) * (a + Q1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hs ?_) ?_
    · rwa [add_comm]
    · rwa [add_comm]
  rw [div_eq_div_iff (mul_ne_zero hνa h1) hd2]
  linear_combination (2 * lam * (a + Qν) * (a + Q1)) * hQ1 - (2 * lam * (a + Qν) * (a + Q1)) * hQν

/-- **Theorem `outv4:theorem`, equations `outv4:num`, `outv4:den`.** If `‖x - y‖ ≤ ‖y‖/2`, then
`‖y‖/2 ≤ ‖x‖ ≤ 3‖y‖/2`. -/
theorem perturb_bounds {E : Type*} [SeminormedAddCommGroup E] {x y : E}
    (h : ‖x - y‖ ≤ ‖y‖ / 2) : ‖y‖ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * ‖y‖ / 2 := by
  have e1 : x + (y - x) = y := by abel
  have e2 : y + (x - y) = x := by abel
  have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    calc ‖y‖ = ‖x + (y - x)‖ := by rw [e1]
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      _ = ‖x‖ + ‖x - y‖ := by rw [norm_sub_rev]
  have h2 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by rw [e2]
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
  constructor <;> linarith

/-- **Theorem `outv4:theorem`, the coefficient.** `Δ/2 ≤ |num| ≤ 3Δ/2` and `Q/2 ≤ |den| ≤ 2Q`
give `Δ/(4Q) ≤ |c_out| ≤ 3Δ/Q`. -/
theorem cout_ratio_bounds {N D Δ Q : ℝ} (hΔ : 0 < Δ) (hQ : 0 < Q) (hN1 : Δ / 2 ≤ N)
    (hN2 : N ≤ 3 * Δ / 2) (hD1 : Q / 2 ≤ D) (hD2 : D ≤ 2 * Q) :
    Δ / (4 * Q) ≤ N / D ∧ N / D ≤ 3 * Δ / Q := by
  have hD0 : 0 < D := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) hD0]; nlinarith
  · rw [div_le_div_iff₀ hD0 hQ]; nlinarith

/-- **Theorem `outv4:theorem`, equation `outv4:bound`.** Since `|Q_d| ≍ a + |λ|^{1/2}`:
`(a² + s²)² ≤ (a + s)⁴ ≤ 4(a² + s²)²` for `a, s ≥ 0`. -/
theorem fourth_power_comparison {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    (a ^ 2 + s ^ 2) ^ 2 ≤ (a + s) ^ 4 ∧ (a + s) ^ 4 ≤ 4 * (a ^ 2 + s ^ 2) ^ 2 := by
  have h1 : a ^ 2 + s ^ 2 ≤ (a + s) ^ 2 := by nlinarith [mul_nonneg ha hs]
  have h2 : (a + s) ^ 2 ≤ 2 * (a ^ 2 + s ^ 2) := by nlinarith [sq_nonneg (a - s)]
  constructor
  · have := pow_le_pow_left₀ (by positivity) h1 2
    calc (a ^ 2 + s ^ 2) ^ 2 ≤ ((a + s) ^ 2) ^ 2 := this
      _ = (a + s) ^ 4 := by ring
  · have := pow_le_pow_left₀ (by positivity) h2 2
    calc (a + s) ^ 4 = ((a + s) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (a ^ 2 + s ^ 2)) ^ 2 := this
      _ = 4 * (a ^ 2 + s ^ 2) ^ 2 := by ring

/-! ### Theorem `transv4:theorem` -/

/-- **Theorem `transv4:theorem`, invertibility of `I - Š_z`.** In a normed ring with summable
geometric series: if `u` is a unit and `‖u⁻¹(B - u)‖ < 1`, then `B` is a unit. -/
theorem nearby_invertible {R : Type*} [NormedRing R] [HasSummableGeomSeries R] (u : Rˣ) (B : R)
    (h : ‖(↑u⁻¹ : R) * (B - ↑u)‖ < 1) : IsUnit B := by
  have hx : ‖-((↑u⁻¹ : R) * (B - ↑u))‖ < 1 := by rwa [norm_neg]
  have hv : IsUnit (1 - -((↑u⁻¹ : R) * (B - ↑u))) := by
    rw [← Units.val_oneSub _ hx]; exact Units.isUnit _
  have e : B = ↑u * (1 - -((↑u⁻¹ : R) * (B - ↑u))) := by
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]; abel
  rw [e]
  exact u.isUnit.mul hv

/-- **Theorem `transv4:theorem`, `N(a)/P = o(a⁻²)`.** For `c > 0`: `aⁿe^{-ca} → 0`. -/
theorem poly_exp_decay {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun a => a ^ n * Real.exp (-(c * a))) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hc)
  have h2 := h.const_mul ((c ^ n)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun a => ?_
  simp only [Function.comp, id]
  rw [mul_pow]
  field_simp

/-! ### Corollary `transv4:derivatives` -/

/-- **Corollary `transv4:derivatives`, the operator-valued Cauchy formula.** If `f` is
differentiable on a disc of radius `ca` about `z`, continuous on its closure, and `‖f‖ ≤ N/P` on
its boundary, then `‖∂^jf(z)‖ ≤ j!(N/P)/(ca)^j`. -/
theorem transition_cauchy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {z : ℂ} {c a N P : ℝ} (j : ℕ) (hca : 0 < c * a)
    (hf : DiffContOnCl ℂ f (ball z (c * a))) (hb : ∀ ζ ∈ sphere z (c * a), ‖f ζ‖ ≤ N / P) :
    ‖iteratedDeriv j f z‖ ≤ j.factorial * (N / P) / (c * a) ^ j :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hca hf hb

/-- **Corollary `transv4:derivatives`, comparable distances.** If `|ζ - z| ≤ r ≤ |z - a|/2`, then
`|z - a|/2 ≤ |ζ - a| ≤ 3|z - a|/2`. -/
theorem disc_comparable {ζ z a : ℂ} {r : ℝ} (hζ : ‖ζ - z‖ ≤ r) (hr : r ≤ ‖z - a‖ / 2) :
    ‖z - a‖ / 2 ≤ ‖ζ - a‖ ∧ ‖ζ - a‖ ≤ 3 * ‖z - a‖ / 2 := by
  have e : (ζ - a) - (z - a) = ζ - z := by ring
  have h : ‖(ζ - a) - (z - a)‖ ≤ ‖z - a‖ / 2 := by rw [e]; linarith
  exact perturb_bounds h

end ThermoBlowup
