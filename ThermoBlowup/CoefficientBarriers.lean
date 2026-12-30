import ThermoBlowup.AmplitudeLimits

/-!
# Barriers for the central coefficients: `uc8:weak`, `uc8:amp`

Both propositions estimate the forcing of a scalar coefficient equation with the central pairings
of Lemma `uc8:pairings` and then close with a one-dimensional barrier argument. The forcing
estimates enter here as hypotheses; the barrier arguments are proved.

* `moving_barrier`: if `y' = cy + g` on `[s₀, s₁]` with `c ≤ -κ`, `r > 0` differentiable,
  `|g| - κr < r'` and `|y(s₀)| ≤ r(s₀)`, then `|y| ≤ r` on `[s₀, s₁]`.
* `weak_trap` (Proposition `uc8:weak`, equation `uc8:qsbound`): if `y' = cy + g` with
  `c ≤ -κ < 0` and `|g| ≤ κB`, then `|y(s)| ≤ max{|y(s₀)|, B}`. For `y = q_s/(PΔ)`,
  `κ = a⁴/(4P)` and `B = 4 sup|𝔉_s|/(a⁴Δ)` this is `uc8:qsbound`; the second assertion of
  `uc8:weak` (the shrinking radius `r(s) = ¾ϑ_s(a(s))`) is `moving_barrier`.
* `amp_bracket`, `amp_outgoing` (Proposition `uc8:amp`): the bracket
  `e(p - 1) + λ_amp + Aμ - eγ_amp - eO(1/a)` is at least `¾(p - 1)e` under the three smallness
  conditions `C₁/a, N(a)μ/e, N(a)μP ≤ (p - 1)/12`; and at `|y| = ε_amp`, with forcing at most
  `eK`, `K ≤ ¼(p - 1)ε_amp`, `yy' ≥ ½(p - 1)eε_amp²`, i.e. `(y²)' ≥ ½(p - 1)e y² > 0`.

> **Proposition `uc8:weak`.** `|𝔉_s| ≤ [N_s(a)a²/M₀(a) + ϑ_c𝔆]Δ`, and consequently
> `|q_s(s)|/(P_sΔ_s) ≤ max{|q_s(s₀)|/(P_{s₀}Δ_{s₀}), ϑ_s⁰}`. Moreover, if
> `8N_s(a) ≤ a²M₀(a)ϑ_s(a)`, then `|q_s(s₀)| ≤ ¾ϑ_s(a(s₀))P_{s₀}Δ_{s₀}` implies
> `|q_s(s)| ≤ ¾ϑ_s(a(s))P_sΔ_s` for all `s ∈ [s₀, s₁]`.
> *Proof (end).* `y = q_s/(PΔ)` satisfies `y' = (λ_s + ε - e(2 - p + O(1/a)))y + 𝔉_s/(PΔ)` with
> `λ_s ≤ -a⁴/(2P)` and `ε + 3e ≤ a⁴/(4P)`; hence `|y|` cannot increase while
> `|y| > 4|𝔉_s|/(a⁴Δ)`. For the second assertion, at `|y| = r`,
> `(d/ds)|y| ≤ -(a⁴/(24P))r < r'`.

> **Proposition `uc8:amp`.** `|𝔉_amp + eγ_amp q_amp| ≤ ePΔ[N_a(a)ϑ_s + ϑ_a𝔆]`; consequently,
> if `N_a(a)ϑ_s ≤ ⅛(p - 1)ε_amp`, then `|q_amp(s)| = ε_amp P_sΔ_s` implies
> `(d/ds)(q_amp²/(P²Δ²)) ≥ ½(p - 1)e q_amp²/(P²Δ²) > 0`.
-/

namespace ThermoBlowup

open Set

/-- **A moving barrier.** If `y' = cy + g` on `[s₀, s₁]` with `c ≤ -κ`, `r > 0` differentiable
with `|g| - κr < r'`, and `|y(s₀)| ≤ r(s₀)`, then `|y| ≤ r` on `[s₀, s₁]`. -/
theorem moving_barrier {y c g κ r r' : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hy : ∀ t ∈ Icc s₀ s₁, HasDerivAt y (c t * y t + g t) t)
    (hr : ∀ t ∈ Icc s₀ s₁, HasDerivAt r (r' t) t) (hr0 : ∀ t ∈ Icc s₀ s₁, 0 < r t)
    (hc : ∀ t ∈ Icc s₀ s₁, c t ≤ -κ t) (hbar : ∀ t ∈ Icc s₀ s₁, |g t| - κ t * r t < r' t)
    (h0 : |y s₀| ≤ r s₀) : ∀ t ∈ Icc s₀ s₁, |y t| ≤ r t := by
  have hcont : ContinuousOn (fun x => y x * y x) (Icc s₀ s₁) := fun x hx =>
    ((hy x hx).continuousAt.mul (hy x hx).continuousAt).continuousWithinAt
  have hderiv : ∀ x ∈ Ico s₀ s₁, HasDerivWithinAt (fun x => y x * y x)
      ((c x * y x + g x) * y x + y x * (c x * y x + g x)) (Ici x) x := fun x hx =>
    ((hy x (Ico_subset_Icc_self hx)).mul (hy x (Ico_subset_Icc_self hx))).hasDerivWithinAt
  have hBcont : ContinuousOn (fun x => r x * r x) (Icc s₀ s₁) := fun x hx =>
    ((hr x hx).continuousAt.mul (hr x hx).continuousAt).continuousWithinAt
  have hBderiv : ∀ x ∈ Ico s₀ s₁, HasDerivWithinAt (fun x => r x * r x)
      (r' x * r x + r x * r' x) (Ici x) x := fun x hx =>
    ((hr x (Ico_subset_Icc_self hx)).mul (hr x (Ico_subset_Icc_self hx))).hasDerivWithinAt
  have hstart : y s₀ * y s₀ ≤ r s₀ * r s₀ := by
    have h1 : y s₀ * y s₀ = |y s₀| * |y s₀| := (abs_mul_abs_self _).symm
    rw [h1]
    exact mul_self_le_mul_self (abs_nonneg _) h0
  have key := image_le_of_deriv_right_lt_deriv_boundary' hcont hderiv hstart hBcont hBderiv
    (by
      intro x hx hbd
      have hx' := Ico_subset_Icc_self hx
      have hbd' : y x * y x = r x * r x := hbd
      show (c x * y x + g x) * y x + y x * (c x * y x + g x) < r' x * r x + r x * r' x
      have hrx := hr0 x hx'
      have hyy : |y x| * |y x| = y x * y x := abs_mul_abs_self _
      have hyr : |y x| = r x := by
        have h2 : |y x| * |y x| = r x * r x := by rw [hyy, hbd']
        nlinarith [abs_nonneg (y x)]
      have h1 : c x * (y x * y x) ≤ -κ x * (y x * y x) :=
        mul_le_mul_of_nonneg_right (hc x hx') (mul_self_nonneg _)
      have h2 : g x * y x ≤ |g x| * r x := by
        calc g x * y x ≤ |g x * y x| := le_abs_self _
          _ = |g x| * |y x| := abs_mul _ _
          _ = |g x| * r x := by rw [hyr]
      have h3 : (|g x| - κ x * r x) * r x < r' x * r x := mul_lt_mul_of_pos_right (hbar x hx') hrx
      have h1' : c x * (y x * y x) ≤ -κ x * (r x * r x) := by rw [← hbd']; exact h1
      linarith)
  intro t ht
  have hsq : y t * y t ≤ r t * r t := key ht
  have hrt := hr0 t ht
  nlinarith [abs_nonneg (y t), abs_mul_abs_self (y t)]

/-- **Proposition `uc8:weak`, equation `uc8:qsbound`.** If `y' = cy + g` on `[s₀, s₁]` with
`c ≤ -κ < 0` and `|g| ≤ κB`, then `|y(s)| ≤ max{|y(s₀)|, B}` on `[s₀, s₁]`: `|y|` cannot
increase while it exceeds `B`. -/
theorem weak_trap {y c g : ℝ → ℝ} {s₀ s₁ κ B : ℝ} (hκ : 0 < κ)
    (hy : ∀ t ∈ Icc s₀ s₁, HasDerivAt y (c t * y t + g t) t)
    (hc : ∀ t ∈ Icc s₀ s₁, c t ≤ -κ) (hg : ∀ t ∈ Icc s₀ s₁, |g t| ≤ κ * B) :
    ∀ t ∈ Icc s₀ s₁, |y t| ≤ max |y s₀| B := by
  intro t ht
  have hM0 : 0 ≤ max |y s₀| B := le_trans (abs_nonneg _) (le_max_left _ _)
  have hBM : B ≤ max |y s₀| B := le_max_right _ _
  have hy0 : |y s₀| ≤ max |y s₀| B := le_max_left _ _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact moving_barrier (r := fun _ => max |y s₀| B + ε) (r' := fun _ => 0)
    (κ := fun _ => κ) hy (fun _ _ => hasDerivAt_const _ _) (fun _ _ => by positivity) hc
    (fun x hx => by
      have := hg x hx
      nlinarith)
    (by linarith) t ht

/-- **Proposition `uc8:amp`, the bracket.** If `|λ_amp| ≤ Nμ`, `|γ_amp| ≤ NμP`, `|O| ≤ C₁/a`,
`Aμ ≥ 0`, and `C₁/a ≤ (p - 1)/12`, `Nμ ≤ (p - 1)e/12`, `NμP ≤ (p - 1)/12`, then
`e(p - 1) + λ_amp + Aμ - eγ_amp - eO ≥ ¾(p - 1)e`. The sign of `λ_amp` is not used. -/
theorem amp_bracket {e p lam Aμ γ O C₁ a N μ P : ℝ} (he : 0 ≤ e) (hAμ : 0 ≤ Aμ)
    (hlam : |lam| ≤ N * μ) (hγ : |γ| ≤ N * μ * P) (hO : |O| ≤ C₁ / a)
    (h1 : C₁ / a ≤ (p - 1) / 12) (h2 : N * μ ≤ (p - 1) / 12 * e)
    (h3 : N * μ * P ≤ (p - 1) / 12) :
    3 / 4 * (p - 1) * e ≤ e * (p - 1) + lam + Aμ - e * γ - e * O := by
  have hl : -(N * μ) ≤ lam := by have := neg_abs_le lam; linarith
  have hg : e * γ ≤ e * ((p - 1) / 12) := by
    have h4 : γ ≤ (p - 1) / 12 := by have := le_abs_self γ; linarith
    exact mul_le_mul_of_nonneg_left h4 he
  have ho : e * O ≤ e * ((p - 1) / 12) := by
    have h4 : O ≤ (p - 1) / 12 := by have := le_abs_self O; linarith
    exact mul_le_mul_of_nonneg_left h4 he
  nlinarith

/-- **Proposition `uc8:amp`, the outgoing boundary.** If `y' = by + G` with `b ≥ ¾(p - 1)e`,
`|G| ≤ eK`, `|y| = ε`, `K ≤ ¼(p - 1)ε` and `p ≥ 1`, then `yy' ≥ ½(p - 1)eε²`; hence
`(y²)' = 2yy' ≥ ½(p - 1)e y²`. -/
theorem amp_outgoing {y y' bco G e p ε K : ℝ} (he : 0 ≤ e) (hp : 1 ≤ p) (hode : y' = bco * y + G)
    (hb : 3 / 4 * (p - 1) * e ≤ bco) (hG : |G| ≤ e * K) (hy : |y| = ε)
    (hK : K ≤ 1 / 4 * (p - 1) * ε) :
    1 / 2 * (p - 1) * e * ε ^ 2 ≤ y * y' ∧ 1 / 2 * (p - 1) * e * y ^ 2 ≤ 2 * (y * y') := by
  have hε : 0 ≤ ε := hy ▸ abs_nonneg y
  have hy2 : y ^ 2 = ε ^ 2 := by rw [← sq_abs, hy]
  have h1 : bco * y ^ 2 ≥ 3 / 4 * (p - 1) * e * ε ^ 2 := by
    rw [hy2]; exact mul_le_mul_of_nonneg_right hb (sq_nonneg ε)
  have h2 : -(ε * (e * K)) ≤ y * G := by
    have h3 : |y * G| ≤ ε * (e * K) := by
      rw [abs_mul, hy]; exact mul_le_mul_of_nonneg_left hG hε
    have := neg_abs_le (y * G)
    linarith
  have h4 : ε * (e * K) ≤ ε * (e * (1 / 4 * (p - 1) * ε)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK he) hε
  have hmain : 1 / 2 * (p - 1) * e * ε ^ 2 ≤ y * y' := by
    rw [hode]
    nlinarith
  refine ⟨hmain, ?_⟩
  rw [hy2]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) he) (sq_nonneg ε)]

end ThermoBlowup
