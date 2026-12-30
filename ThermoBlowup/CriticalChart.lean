/-
# The chart cannot reach large `β` when `p ≥ L` (Proposition `check:criticalchart`)

The paper shows that the hypothesis `p < L` (i.e. `ρ > 1/(1-ν)`) is needed by the construction:
for `p ≥ L` every positive trajectory of the chart system has an upper bound on `β`.
The mechanism is a monotone quantity: with
`H(β) = ∫_{β*}^{β} z^p μ(z)/a(z) dz/z`, the speed bound `e ≤ 4aA/(pB)` (valid for large `β`
whatever the sign of the numerator of `e`) and `K_s = -AμK` give
`(K^p + p²/(4ρ^p) · H(β))_s ≤ 0`. For `p ≥ L` the profile asymptotics give `H(β) → ∞`, hence
`β` is bounded.

We formalize the monotonicity argument and its consequence (the asymptotics `H → ∞` of the
profile family are an input).
-/
import ThermoBlowup.Chart

open Real Set Filter Topology

namespace ThermoBlowup

/-- **Proposition `check:criticalchart`, the monotone quantity.** Along a solution of
`K_s = -AμK`, with `(H ∘ β)_s = β^p (μ/a) e` and the speed bound `e ≤ 4aA/(pB)`,
`B = (β/(ρK))^p`, the quantity `K^p + p²/(4ρ^p) H(β)` is nonincreasing; in particular
`H(β(s)) ≤ H(β(s₀)) + (4ρ^p/p²) K(s₀)^p`. -/
theorem critical_chart_bound {ρ : ℕ} (hρ : 2 ≤ ρ) {s₀ : ℝ} {β K A μ a e : ℝ → ℝ}
    {H : ℝ → ℝ}
    (hK : ∀ s ≥ s₀, HasDerivAt K (-(A s * μ s * K s)) s)
    (hH : ∀ s ≥ s₀, HasDerivAt (fun t => H (β t)) (β s ^ pExp ρ * (μ s / a s) * e s) s)
    (he : ∀ s ≥ s₀, e s ≤ 4 * a s * A s / (pExp ρ * chartB ρ (β s) (K s)))
    (hβ : ∀ s ≥ s₀, 0 < β s) (hKpos : ∀ s ≥ s₀, 0 < K s) (hA : ∀ s ≥ s₀, 0 < A s)
    (hμ : ∀ s ≥ s₀, 0 ≤ μ s) (ha : ∀ s ≥ s₀, 0 < a s) :
    ∀ s ≥ s₀, H (β s) ≤ H (β s₀) + 4 * (ρ : ℝ) ^ pExp ρ / pExp ρ ^ 2 * K s₀ ^ pExp ρ := by
  have hρ1 : (1 : ℝ) < ρ := by
    have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    linarith
  have hp : 1 < pExp ρ := one_lt_pExp hρ1
  have hp0 : 0 < pExp ρ := by linarith
  have hρ0 : (0 : ℝ) < ρ := by linarith
  set c : ℝ := pExp ρ ^ 2 / (4 * (ρ : ℝ) ^ pExp ρ) with hc
  have hcpos : 0 < c := by positivity
  -- `Φ = K^p + c H(β)` has nonpositive derivative
  have hderiv : ∀ s ≥ s₀, HasDerivAt (fun t => K t ^ pExp ρ + c * H (β t))
      (pExp ρ * K s ^ (pExp ρ - 1) * (-(A s * μ s * K s)) +
        c * (β s ^ pExp ρ * (μ s / a s) * e s)) s := fun s hs =>
    (((hK s hs).rpow_const (p := pExp ρ) (Or.inl (hKpos s hs).ne')).fun_add
      ((hH s hs).const_mul c)).congr_deriv (by ring)
  have hnonpos : ∀ s ≥ s₀, pExp ρ * K s ^ (pExp ρ - 1) * (-(A s * μ s * K s)) +
      c * (β s ^ pExp ρ * (μ s / a s) * e s) ≤ 0 := by
    intro s hs
    have hKs := hKpos s hs
    have hβs := hβ s hs
    have has := ha s hs
    have hAs := hA s hs
    have hμs := hμ s hs
    have hB : chartB ρ (β s) (K s) = β s ^ pExp ρ / ((ρ : ℝ) * K s) ^ pExp ρ := by
      unfold chartB; rw [div_rpow hβs.le (by positivity)]
    have hKp : K s ^ (pExp ρ - 1) * K s = K s ^ pExp ρ := by
      rw [rpow_sub_one hKs.ne']; field_simp
    have hρK : ((ρ : ℝ) * K s) ^ pExp ρ = (ρ : ℝ) ^ pExp ρ * K s ^ pExp ρ :=
      mul_rpow hρ0.le hKs.le
    have hBpos : 0 < chartB ρ (β s) (K s) := by rw [hB]; positivity
    -- `c β^p (μ/a) e ≤ c β^p (μ/a) · 4aA/(pB) = p A μ K^p`
    have h1 : c * (β s ^ pExp ρ * (μ s / a s) * e s) ≤
        c * (β s ^ pExp ρ * (μ s / a s) * (4 * a s * A s / (pExp ρ * chartB ρ (β s) (K s)))) := by
      apply mul_le_mul_of_nonneg_left _ hcpos.le
      exact mul_le_mul_of_nonneg_left (he s hs) (by positivity)
    have h2 : c * (β s ^ pExp ρ * (μ s / a s) * (4 * a s * A s / (pExp ρ * chartB ρ (β s) (K s))))
        = pExp ρ * A s * μ s * K s ^ pExp ρ := by
      rw [hB, hρK, hc]
      have : 0 < β s ^ pExp ρ := by positivity
      have : 0 < K s ^ pExp ρ := by positivity
      have : 0 < (ρ : ℝ) ^ pExp ρ := by positivity
      field_simp
    have h3 : pExp ρ * K s ^ (pExp ρ - 1) * (-(A s * μ s * K s)) =
        -(pExp ρ * A s * μ s * K s ^ pExp ρ) := by
      rw [← hKp]; ring
    linarith
  -- monotonicity
  have hanti : AntitoneOn (fun t => K t ^ pExp ρ + c * H (β t)) (Ici s₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici s₀) ?_ ?_ ?_
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t ht.le).deriv]
      exact hnonpos t ht.le
  intro s hs
  have hmono := hanti self_mem_Ici hs hs
  simp only at hmono
  have hKs : 0 ≤ K s ^ pExp ρ := rpow_nonneg (hKpos s hs).le _
  have hinv : 4 * (ρ : ℝ) ^ pExp ρ / pExp ρ ^ 2 = c⁻¹ := by rw [hc, inv_div]
  rw [hinv]
  have : c * H (β s) ≤ c * H (β s₀) + K s₀ ^ pExp ρ := by linarith
  have h2 : H (β s) ≤ H (β s₀) + K s₀ ^ pExp ρ / c := by
    have h3 : c * H (β s) ≤ c * (H (β s₀) + K s₀ ^ pExp ρ / c) := by
      rw [mul_add, mul_div_cancel₀ _ hcpos.ne']; exact this
    exact le_of_mul_le_mul_left h3 hcpos
  calc H (β s) ≤ H (β s₀) + K s₀ ^ pExp ρ / c := h2
    _ = H (β s₀) + c⁻¹ * K s₀ ^ pExp ρ := by ring

/-- **Consequence**: if `H(b) → ∞` as `b → ∞` (the profile asymptotics for `p ≥ L`), the
parameter `β` is bounded along the trajectory. -/
theorem critical_chart_beta_bounded {ρ : ℕ} (hρ : 2 ≤ ρ) {s₀ : ℝ} {β K A μ a e : ℝ → ℝ}
    {H : ℝ → ℝ} (hHinf : Tendsto H atTop atTop)
    (hK : ∀ s ≥ s₀, HasDerivAt K (-(A s * μ s * K s)) s)
    (hH : ∀ s ≥ s₀, HasDerivAt (fun t => H (β t)) (β s ^ pExp ρ * (μ s / a s) * e s) s)
    (he : ∀ s ≥ s₀, e s ≤ 4 * a s * A s / (pExp ρ * chartB ρ (β s) (K s)))
    (hβ : ∀ s ≥ s₀, 0 < β s) (hKpos : ∀ s ≥ s₀, 0 < K s) (hA : ∀ s ≥ s₀, 0 < A s)
    (hμ : ∀ s ≥ s₀, 0 ≤ μ s) (ha : ∀ s ≥ s₀, 0 < a s) :
    ∃ M, ∀ s ≥ s₀, β s ≤ M := by
  have hb := critical_chart_bound hρ hK hH he hβ hKpos hA hμ ha
  set C := H (β s₀) + 4 * (ρ : ℝ) ^ pExp ρ / pExp ρ ^ 2 * K s₀ ^ pExp ρ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hHinf.eventually_gt_atTop C)
  refine ⟨M, fun s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hM (β s) hlt.le
  linarith [hb s hs]

end ThermoBlowup
