import ThermoBlowup.RC9Frames

/-!
# Regional closure, regularity, the chart and the terminal temperature: `rc9:closure`,
`rc9:reg`, `rc9:chart`, `rc9:cont`, `evo:terminal`

* Theorem `rc9:closure`: `barrier_power_link` (`P^{-J-5} ≤ P^{-2p-J}` for `2p ≤ 5`),
  `initial_barriers` (`V₊ ≥ δ₀`, `V₋ ≤ -δ₀`), `barrier_sandwich`.
* Lemma `rc9:reg`: `log_parameter_ftc` (`F_{β'} - F_β = ∫_β^{β'}Ḟ_b db/b`),
  `resolvent_perturbation` (`R_β = R₀[I - (𝓛_β - 𝓛₀)R₀]⁻¹` inverts `z - 𝓛_β`).
* Proposition `rc9:chart`: `dhG_formula` (equation `rc9:dhG`), `cutoff_h_derivative`
  (`∂_h[χ(λx)]` with `∂_hλ = λ`), `reflection_extension` (the `C¹` extension to `τ < 0`).
* Proposition `rc9:cont`: `gaussian_norm_continuous` (dominated convergence).
* Corollary `evo:terminal`: `source_budget` (`∫∫S ≤ ‖F₀‖₁`), `terminal_kappa_bound` (`T^ρ ≤ κB`),
  `terminal_rpow_expansion` (`T^ρ = B + Y + O(Y²/B)` for `T = B^{1/ρ} + Y/(ρB^{1-1/ρ})`).
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Theorem `rc9:closure` -/

/-- **Theorem `rc9:closure`, the link (R4) → (R5).** For `P ≥ 1` and `2p ≤ 5`:
`P^{-J-5} ≤ P^{-2p-J}`. -/
theorem barrier_power_link {P J p : ℝ} (hP : 1 ≤ P) (hp : 2 * p ≤ 5) :
    P ^ (-J - 5) ≤ P ^ (-(2 * p) - J) :=
  Real.rpow_le_rpow_of_exponent_le hP (by linarith)

/-- **Theorem `rc9:closure`, the initial barriers of (R6), (R7).** For `x ≥ b_h > 0`, `δ₀ ≥ 0`,
`C₋ ≥ 1`: `V₊ = δ₀(2 - (b_h/x)^{1/2}) ≥ δ₀` and `V₋ = -C₋δ₀(x/b_h)^{1/2} ≤ -δ₀`. -/
theorem initial_barriers {δ0 bh x Cm : ℝ} (hδ : 0 ≤ δ0) (hbh : 0 < bh) (hx : bh ≤ x)
    (hC : 1 ≤ Cm) : δ0 ≤ δ0 * (2 - √(bh / x)) ∧ -(Cm * δ0 * √(x / bh)) ≤ -δ0 := by
  have hx0 : 0 < x := lt_of_lt_of_le hbh hx
  have h1 : √(bh / x) ≤ 1 := by
    calc √(bh / x) ≤ √1 := Real.sqrt_le_sqrt (by rw [div_le_one hx0]; exact hx)
      _ = 1 := Real.sqrt_one
  have h2 : 1 ≤ √(x / bh) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(x / bh) := Real.sqrt_le_sqrt (by rw [le_div_iff₀ hbh]; linarith)
  constructor
  · nlinarith
  · have : δ0 ≤ Cm * δ0 * √(x / bh) := by
      have h3 : δ0 ≤ Cm * δ0 := le_mul_of_one_le_left hδ hC
      have h4 : Cm * δ0 ≤ Cm * δ0 * √(x / bh) := le_mul_of_one_le_right (by positivity) h2
      linarith
    linarith

/-- **Theorem `rc9:closure`.** `|z_v| ≤ δ₀`, `V₊ ≥ δ₀` and `V₋ ≤ -δ₀` give `V₋ ≤ z_v ≤ V₊`. -/
theorem barrier_sandwich {zv δ0 Vp Vm : ℝ} (hz : |zv| ≤ δ0) (hVp : δ0 ≤ Vp) (hVm : Vm ≤ -δ0) :
    Vm ≤ zv ∧ zv ≤ Vp := by
  have := abs_le.mp hz
  constructor <;> linarith [this.1, this.2]

/-! ### Lemma `rc9:reg` -/

/-- **Lemma `rc9:reg` (b).** If `∂_bF = Ḟ_b/b` on `b > 0`, then
`F_{β'} - F_β = ∫_β^{β'}Ḟ_b db/b`. -/
theorem log_parameter_ftc {F Fd : ℝ → ℝ} {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (hd : ∀ b, 0 < b → HasDerivAt F (Fd b / b) b)
    (hc : ContinuousOn (fun b => Fd b / b) (uIcc β β')) :
    F β' - F β = ∫ b in β..β', Fd b / b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b hb => hd b ?_) hc.intervalIntegrable]
  exact lt_of_lt_of_le (lt_min hβ hβ') hb.1

/-- **Lemma `rc9:reg` (c), the perturbed resolvent.** In any ring: if `z₀r₀ = 1` and
`(1 - Δr₀)v = 1`, then `(z₀ - Δ)(r₀v) = 1`; with `z₀ = z - 𝓛₀`, `Δ = 𝓛_β - 𝓛₀` this is
`R_β(z) = R₀(z)[I - (𝓛_β - 𝓛₀)R₀(z)]⁻¹`. -/
theorem resolvent_perturbation {A : Type*} [Ring A] {z0 r0 Δ v : A} (hr : z0 * r0 = 1)
    (hv : (1 - Δ * r0) * v = 1) : (z0 - Δ) * (r0 * v) = 1 := by
  rw [← mul_assoc, sub_mul, hr]; exact hv

/-! ### Proposition `rc9:chart` -/

/-- **Proposition `rc9:chart`, equation `rc9:dhG`.** With `∂_hU = -DV + (1 - χ)F_a + 2bF_a` and
`σ` linear: `A - σ(∂_hU) = A + σ(DV) - 2bσ(F_a) - σ((1 - χ)F_a)`. -/
theorem dhG_formula {X : Type*} [AddCommGroup X] [Module ℝ X] (σ : X →ₗ[ℝ] ℝ) (A b : ℝ)
    (DV G1 F : X) : A - σ (-DV + G1 + (2 * b) • F) = A + σ DV - 2 * b * σ F - σ G1 := by
  simp only [map_add, map_neg, map_smul, smul_eq_mul]; ring

/-- **Proposition `rc9:chart` (a), the cutoff.** With `∂_hλ = λ`:
`∂_h[χ(λx)] = χ'(λx)·λx`. -/
theorem cutoff_h_derivative {χ χ' lam : ℝ → ℝ} {h x : ℝ} (hχ : ∀ y, HasDerivAt χ (χ' y) y)
    (hlam : HasDerivAt lam (lam h) h) :
    HasDerivAt (fun h => χ (lam h * x)) (χ' (lam h * x) * (lam h * x)) h :=
  (hχ (lam h * x)).comp h (hlam.mul_const x)

/-- **Proposition `rc9:chart` (a), the extension to `τ < 0`.** `τ ↦ 2g(0) - g(-τ)` has the
value `g(0)` and the derivative `g'(0)` at `0`. -/
theorem reflection_extension {g g' : ℝ → ℝ} (hg : HasDerivAt g (g' 0) 0) :
    HasDerivAt (fun τ => 2 * g 0 - g (-τ)) (g' 0) 0 ∧ 2 * g 0 - g (-0) = g 0 := by
  constructor
  · have h1 : HasDerivAt (fun τ : ℝ => -τ) (-1) 0 := (hasDerivAt_id' 0).neg
    have hg0 : HasDerivAt g (g' 0) (-(0 : ℝ)) := by rw [neg_zero]; exact hg
    have h2 := hg0.comp (0 : ℝ) h1
    exact (h2.const_sub (2 * g 0)).congr_deriv (by ring)
  · rw [neg_zero]; ring

/-! ### Proposition `rc9:cont` -/

/-- **Proposition `rc9:cont`, the Gaussian norms.** If `Y` is separately continuous, `a` is
continuous and `|Y(β,x)²e^{-a(β)x²/2}| ≤ g(x)` with `g` integrable, then
`β ↦ ∫Y(β,x)²e^{-a(β)x²/2}dx` is continuous (dominated convergence). -/
theorem gaussian_norm_continuous {Y : ℝ → ℝ → ℝ} {a bound : ℝ → ℝ}
    (hYx : ∀ β, Continuous (Y β)) (hYβ : ∀ x, Continuous fun β => Y β x) (ha : Continuous a)
    (hbound : ∀ β x, |Y β x ^ 2 * Real.exp (-(a β * x ^ 2) / 2)| ≤ bound x)
    (hint : Integrable bound) :
    Continuous fun β => ∫ x, Y β x ^ 2 * Real.exp (-(a β * x ^ 2) / 2) := by
  apply continuous_of_dominated
  · intro β
    have h1 := hYx β
    have hβ : Continuous (fun x => Y β x ^ 2 * Real.exp (-(a β * x ^ 2) / 2)) := by fun_prop
    exact hβ.aestronglyMeasurable
  · intro β
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbound β x
  · exact hint
  · refine Filter.Eventually.of_forall fun x => ?_
    have h1 := hYβ x
    show Continuous (fun β => Y β x ^ 2 * Real.exp (-(a β * x ^ 2) / 2))
    fun_prop

/-! ### Corollary `evo:terminal` -/

/-- **Corollary `evo:terminal`, the source budget.** If `m = ∫F` satisfies `m' = -s` with
`s = ∫S ≥ 0` continuous and `m(τ) ≥ 0`, then `∫_0^τs ≤ m(0) = ‖F₀‖₁`. -/
theorem source_budget {m s : ℝ → ℝ} {τ : ℝ} (hd : ∀ t, HasDerivAt m (-s t) t)
    (hs : Continuous s) (hm : 0 ≤ m τ) : ∫ t in (0 : ℝ)..τ, s t ≤ m 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hs.neg.intervalIntegrable 0 τ)
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- **Corollary `evo:terminal`, the source away from the origin.** If `Θ^ρ = B`,
`0 ≤ T ≤ Θ(1 - 1/ρ + ε)` and `(1 - 1/ρ + ε)^ρ ≤ κ`, then `T^ρ ≤ κB`; so `S ≤ ‖F₀‖_∞e^{κB}`. -/
theorem terminal_kappa_bound {T Θ B ρ ε κ : ℝ} (hρ : 0 < ρ) (hT : 0 ≤ T) (hΘ : 0 ≤ Θ) (hΘB : Θ ^ ρ = B)
    (hc0 : 0 ≤ 1 - 1 / ρ + ε) (hle : T ≤ Θ * (1 - 1 / ρ + ε)) (hκ : (1 - 1 / ρ + ε) ^ ρ ≤ κ) :
    T ^ ρ ≤ κ * B := by
  have h1 : T ^ ρ ≤ (Θ * (1 - 1 / ρ + ε)) ^ ρ := Real.rpow_le_rpow hT hle hρ.le
  rw [Real.mul_rpow hΘ hc0, hΘB] at h1
  have hB : 0 ≤ B := by rw [← hΘB]; exact Real.rpow_nonneg hΘ ρ
  have := mul_le_mul_of_nonneg_left hκ hB
  linarith

/-- **Corollary `evo:terminal`, the expansion of the terminal temperature.** For
`T = B^{1/ρ} + Y/(ρB^{1-1/ρ})`, `B > 0`, `ρ ≥ 1` and `|Y/(ρB)| ≤ 1/2`:
`|T^ρ - B - Y| ≤ C_ρ(Y/(ρB))²B`, i.e. `T^ρ = B + Y + O(Y²/B)`. -/
theorem terminal_rpow_expansion {B Y ρ : ℝ} (hB : 0 < B) (hρ : 1 ≤ ρ) (hY : |Y / (ρ * B)| ≤ 1 / 2) :
    |(B ^ (1 / ρ) + Y / (ρ * B ^ (1 - 1 / ρ))) ^ ρ - B - Y| ≤
      ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) * (Y / (ρ * B)) ^ 2 * B := by
  have hρ0 : 0 < ρ := by linarith
  set t := Y / (ρ * B) with ht
  have hB1 : 0 < B ^ (1 / ρ) := Real.rpow_pos_of_pos hB _
  have hsub : B ^ (1 - 1 / ρ) = B / B ^ (1 / ρ) := by
    rw [Real.rpow_sub hB, Real.rpow_one]
  have hT : B ^ (1 / ρ) + Y / (ρ * B ^ (1 - 1 / ρ)) = B ^ (1 / ρ) * (1 + t) := by
    rw [hsub, ht]; field_simp
  have ht1 : 0 ≤ 1 + t := by
    have := (abs_le.mp hY).1; linarith
  have hpow : (B ^ (1 / ρ)) ^ ρ = B := by
    rw [← Real.rpow_mul hB.le, one_div, inv_mul_cancel₀ hρ0.ne', Real.rpow_one]
  rw [hT, Real.mul_rpow hB1.le ht1, hpow]
  have hY' : Y = B * (ρ * t) := by rw [ht]; field_simp
  have e : B * (1 + t) ^ ρ - B - Y = B * ((1 + t) ^ ρ - 1 - ρ * t) := by rw [hY']; ring
  rw [e, abs_mul, abs_of_pos hB]
  have h2 := rpow_second_order hρ hY
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_right h2 hB.le

end ThermoBlowup
