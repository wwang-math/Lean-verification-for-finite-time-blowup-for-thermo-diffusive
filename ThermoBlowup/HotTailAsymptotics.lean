/-
# Asymptotics of a polynomial hot branch (Lemma `htail:asymptotics`)

> **Lemma `htail:asymptotics`.** Fix `a, ν > 0`, `0 < p = μ/a < 1`, and `L > 0`. Suppose that
> `f > 0, w ∈ C²([R, ∞))` solve
> `ν f'' - a x f' + (μ - e^w) f = 0`, `w'' - a x w' + L e^w f - 2a = 0`.
> Assume that `f` and `w` have at most polynomial growth in absolute value and that
> `e^w = O(x^{-2})`. Then there are constants `A, B > 0` such that, as `x → ∞`,
> `f(x) = A x^p (1 + (B - ν p (p-1))/(2a) x^{-2} + o(x^{-2}))`,
> `w(x) = log B - 2 log x - LAB/(a(2-p)) x^{p-2} + o(x^{p-2})`,
> `e^{w(x)} f(x) = A B x^{p-2} (1 + o(1))`.
> In particular, the polynomial fuel branch is eventually increasing and unbounded; its quotient
> by `x^p` is decreasing.

## The formal proof

The paper constructs a solution `y₀ = x^p z₀` by a contraction argument, shows that every solution
is a combination of `y₀` and a second, Gaussian-growing solution, and deduces `f = A y₀`. The
formal proof works with the given `f` directly and needs neither the fixed point nor the second
solution.

* By Lemma `htail:comparison`, `z = f/x^p` is positive and decreasing, so `z → A ≥ 0`. The flux
  `Φ = 𝒦 z'` (with `𝒦 = x^{2p} e^{-bx²/2}`, `b = a/ν`) is negative and increasing; a negative
  limit would force `z' ≤ -κ`, so `Φ → 0`.
* Integrating `Φ' ≤ C z(x) x^{2p-2} e^{-bx²/2}` from `x` to `∞` gives `z' ≥ -K z x^{-3}`, hence
  `log z` is bounded below and `A > 0`.
* The temperature flux `Ψ = e^{-ax²/2} w'` has a finite limit, which must vanish by polynomial
  growth of `w`. Comparing `Ψ` with `-2 x^{-1} e^{-ax²/2}` gives `0 ≤ w' + 2/x ≤ C x^{p-3}`, so
  `V = w + 2 log x` increases to a finite limit `log B`.
* The three asymptotic formulas then follow from four applications of l'Hôpital's rule at `+∞`.
-/
import ThermoBlowup.HotTail
import ThermoBlowup.RealCalculus
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### The lemma -/

set_option maxHeartbeats 400000 in
/-- **Lemma `htail:asymptotics`** (asymptotics of a polynomial hot branch). With `p = μ/a`:
there are `A, B > 0` such that, as `x → ∞`,
* `x² (f(x)/(A x^p) - 1) → (B - ν p (p-1))/(2a)`, i.e.
  `f = A x^p (1 + (B - νp(p-1))/(2a) x^{-2} + o(x^{-2}))`;
* `x^{2-p} (w(x) - (log B - 2 log x)) → -LAB/(a(2-p))`, i.e.
  `w = log B - 2 log x - LAB/(a(2-p)) x^{p-2} + o(x^{p-2})`;
* `e^{w(x)} f(x) / (A B x^{p-2}) → 1`;
* `f/x^p` is strictly decreasing on `[R, ∞)`, `f' > 0` eventually, and `f → ∞`. -/
theorem htail_asymptotics {a ν μ L R : ℝ} (ha : 0 < a) (hν : 0 < ν) (hμ : 0 < μ) (hμa : μ < a)
    (hL : 0 < L) (hR : 0 < R) {f f' f'' w w' w'' : ℝ → ℝ}
    (hf : ∀ x ≥ R, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ R, HasDerivAt f' (f'' x) x)
    (hw : ∀ x ≥ R, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ R, HasDerivAt w' (w'' x) x)
    (hfode : ∀ x ≥ R, ν * f'' x - a * x * f' x + (μ - exp (w x)) * f x = 0)
    (hwode : ∀ x ≥ R, w'' x - a * x * w' x + L * exp (w x) * f x - 2 * a = 0)
    (hfpos : ∀ x ≥ R, 0 < f x)
    (hfpoly : ∃ C : ℝ, ∃ N : ℕ, ∀ x ≥ R, f x ≤ C * (1 + x) ^ N)
    (hwpoly : ∃ C : ℝ, ∃ N : ℕ, ∀ x ≥ R, |w x| ≤ C * (1 + x) ^ N)
    (hE : ∃ C : ℝ, ∀ x ≥ R, exp (w x) ≤ C / x ^ 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      Tendsto (fun x => x ^ 2 * (f x / (A * x ^ (μ / a)) - 1)) atTop
        (𝓝 ((B - ν * (μ / a) * (μ / a - 1)) / (2 * a))) ∧
      Tendsto (fun x => x ^ (2 - μ / a) * (w x - (log B - 2 * log x))) atTop
        (𝓝 (-(L * A * B / (a * (2 - μ / a))))) ∧
      Tendsto (fun x => exp (w x) * f x / (A * B * x ^ (μ / a - 2))) atTop (𝓝 1) ∧
      StrictAntiOn (fun x => f x / x ^ (μ / a)) (Ici R) ∧
      (∀ᶠ x in atTop, 0 < f' x) ∧ Tendsto f atTop atTop := by
  obtain ⟨C_E, hCE⟩ := hE
  obtain ⟨hcmp1, -⟩ := htail_comparison (E := fun x => exp (w x)) ha hν hμ hμa hR hf hf' hfode
    (fun x _ => (exp_pos _).le) hfpos hfpoly
  set p := μ / a with hp
  set b := a / ν with hb
  have hp0 : 0 < p := div_pos hμ ha
  have hp1 : p < 1 := (div_lt_one ha).mpr hμa
  have hb0 : 0 < b := div_pos ha hν
  have hμp : μ = a * p := by rw [hp]; field_simp
  have hCE0 : 0 < C_E := by
    have h1 := hCE R le_rfl
    have h2 : 0 < exp (w R) := exp_pos _
    have h3 : 0 < C_E / R ^ 2 := lt_of_lt_of_le h2 h1
    have h4 : 0 < R ^ 2 := by positivity
    exact (div_pos_iff_of_pos_right h4).mp h3
  have hpow1 : ∀ t : ℝ, 0 < t → (t ^ p) ^ 2 = t ^ (2 * p) := fun t ht => by
    rw [← rpow_natCast, ← rpow_mul ht.le]; ring_nf
  have hexpm : ∀ c t : ℝ, exp (-(c * t ^ 2) / 2) * exp (c * t ^ 2 / 2) = 1 := fun c t => by
    rw [← exp_add]; ring_nf; exact exp_zero
  /- Step 1: `z = f/x^p` decreases to a limit `A ≥ 0`. -/
  set z : ℝ → ℝ := fun x => f x / x ^ p with hz
  set z' : ℝ → ℝ := fun x => (f' x * x ^ p - f x * (p * x ^ (p - 1))) / (x ^ p) ^ 2 with hz'
  have hzd : ∀ x ≥ R, HasDerivAt z (z' x) x := fun x hx => (hcmp1 x hx).1
  have hz'neg : ∀ x ≥ R, z' x < 0 := fun x hx => (hcmp1 x hx).2
  have hzpos : ∀ x ≥ R, 0 < z x := fun x hx =>
    div_pos (hfpos x hx) (rpow_pos_of_pos (lt_of_lt_of_le hR hx) p)
  have hfz : ∀ x ≥ R, f x = x ^ p * z x := fun x hx => by
    have : x ^ p ≠ 0 := (rpow_pos_of_pos (lt_of_lt_of_le hR hx) p).ne'
    simp only [hz]; field_simp
  have hzanti : StrictAntiOn z (Ici R) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici R) ?_ ?_
    · intro x hx; exact (hzd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hzd x hx.le).deriv]
      exact hz'neg x hx.le
  obtain ⟨A, hzA, hAle⟩ := exists_tendsto_of_antitoneOn_Ici hzanti.antitoneOn
    (fun x hx => (hzpos x hx).le)
  /- Step 2: the flux `Φ = 𝒦 z'` increases to `0`. -/
  set Φ : ℝ → ℝ := htailFlux b p f f' with hΦ
  set Q : ℝ → ℝ := fun x => exp (w x) / ν + p * (1 - p) / x ^ 2 with hQ
  have hΦd : ∀ x ≥ R, HasDerivAt Φ (exp (-(b * x ^ 2) / 2) * x ^ p * f x * Q x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    exact hasDerivAt_htailFlux (a := a) (p := p) (E := fun x => exp (w x)) hν hx0 (hf x hx)
      (hf' x hx) (by rw [← hμp]; exact hfode x hx)
  have hΦz : ∀ x ≥ R, Φ x = exp (-(b * x ^ 2) / 2) * (x ^ p) ^ 2 * z' x := by
    intro x hx
    have hX : x ^ p ≠ 0 := (rpow_pos_of_pos (lt_of_lt_of_le hR hx) p).ne'
    simp only [hΦ, htailFlux, hz']
    field_simp
  have hz'Φ : ∀ x ≥ R, z' x = Φ x * exp (b * x ^ 2 / 2) / (x ^ p) ^ 2 := by
    intro x hx
    have hX2 : (x ^ p) ^ 2 ≠ 0 := by
      have := rpow_pos_of_pos (lt_of_lt_of_le hR hx) p; positivity
    rw [hΦz x hx, eq_div_iff hX2]
    calc z' x * (x ^ p) ^ 2 = (exp (-(b * x ^ 2) / 2) * exp (b * x ^ 2 / 2)) *
          ((x ^ p) ^ 2 * z' x) := by rw [hexpm]; ring
      _ = exp (-(b * x ^ 2) / 2) * (x ^ p) ^ 2 * z' x * exp (b * x ^ 2 / 2) := by ring
  have hQpos : ∀ x ≥ R, 0 < Q x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    have : 0 < 1 - p := by linarith
    simp only [hQ]
    positivity
  have hΦmono : MonotoneOn Φ (Ici R) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ici R) ?_ ?_).monotoneOn
    · intro x hx; exact (hΦd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hΦd x hx.le).deriv]
      have hx0 : 0 < x := lt_trans hR hx
      have := hfpos x hx.le; have := hQpos x hx.le; have := rpow_pos_of_pos hx0 p
      positivity
  have hΦneg : ∀ x ≥ R, Φ x < 0 := by
    intro x hx
    rw [hΦz x hx]
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    have h1 := hz'neg x hx
    have h2 : 0 < exp (-(b * x ^ 2) / 2) * (x ^ p) ^ 2 := by
      have := rpow_pos_of_pos hx0 p; positivity
    nlinarith
  obtain ⟨ℓ, hΦℓ, hΦle⟩ := exists_tendsto_of_monotoneOn_Ici hΦmono (fun x hx => (hΦneg x hx).le)
  have hℓ0 : ℓ = 0 := by
    have hℓle : ℓ ≤ 0 :=
      le_of_tendsto hΦℓ (eventually_atTop.mpr ⟨R, fun x hx => (hΦneg x hx).le⟩)
    by_contra hne
    have hℓneg : ℓ < 0 := lt_of_le_of_ne hℓle hne
    have hℓne : ℓ ≠ 0 := hℓneg.ne
    set x₁ := max R 1 with hx₁
    -- `z' ≤ ℓ b/2` on `[x₁, ∞)`
    have hz'le : ∀ x ≥ x₁, z' x ≤ ℓ * b / 2 := by
      intro x hx
      have hxR : R ≤ x := le_trans (le_max_left _ _) hx
      have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
      have hx0 : 0 < x := by linarith
      have hX : 0 < x ^ p := rpow_pos_of_pos hx0 p
      have hXle : x ^ p ≤ x := by
        calc x ^ p ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx1 hp1.le
          _ = x := rpow_one x
      have hexp : b * x ^ 2 / 2 ≤ exp (b * x ^ 2 / 2) := by
        have := add_one_le_exp (b * x ^ 2 / 2); linarith
      have h1 : z' x ≤ ℓ * (exp (b * x ^ 2 / 2) / (x ^ p) ^ 2) := by
        rw [hz'Φ x hxR, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (hΦle x hxR) (by positivity)
      have h2 : b / 2 ≤ exp (b * x ^ 2 / 2) / (x ^ p) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hX2 : (x ^ p) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hX.le hXle 2
        nlinarith [mul_le_mul_of_nonneg_left hX2 hb0.le]
      nlinarith
    have hzlin : ∀ x ≥ x₁, z x - z x₁ ≤ ℓ * b / 2 * x - ℓ * b / 2 * x₁ := by
      intro x hx
      exact sub_le_sub_of_hasDerivAt_le (ψ := fun t => ℓ * b / 2 * t)
        (ψ' := fun _ => ℓ * b / 2) hx
        (fun t ht => hzd t (le_trans (le_max_left _ _) ht.1))
        (fun t _ => ((hasDerivAt_id' t).const_mul (ℓ * b / 2)).congr_deriv (mul_one _))
        (fun t ht => hz'le t ht.1)
    have hκ : 0 < -(ℓ * b / 2) := by nlinarith
    have hzx₁ := hzpos x₁ (le_max_left _ _)
    have hq : 0 ≤ z x₁ / (-(ℓ * b / 2)) := div_nonneg hzx₁.le hκ.le
    have key := hzlin (x₁ + z x₁ / (-(ℓ * b / 2)) + 1) (by linarith)
    have e : ℓ * b / 2 * (x₁ + z x₁ / (-(ℓ * b / 2)) + 1) - ℓ * b / 2 * x₁ =
        -(z x₁) + ℓ * b / 2 := by
      field_simp
      ring
    rw [e] at key
    have := hzpos (x₁ + z x₁ / (-(ℓ * b / 2)) + 1)
      (by linarith [le_max_left R 1, le_max_right R 1])
    linarith
  rw [hℓ0] at hΦℓ hΦle
  /- Step 3: `z' ≥ -K z x^{-3}`, hence `A > 0`. -/
  set C_Q := C_E / ν + p * (1 - p) with hCQ
  have hCQ0 : 0 ≤ C_Q := by
    have : 0 < 1 - p := by linarith
    positivity
  have hQle : ∀ x ≥ R, Q x ≤ C_Q / x ^ 2 := by
    intro x hx
    have h1 := hCE x hx
    have h2 : exp (w x) / ν ≤ C_E / ν / x ^ 2 := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right h1 hν.le
    simp only [hQ, hCQ]
    rw [add_div]
    linarith
  have hΦ'le : ∀ x ≥ R, ∀ t ≥ x, exp (-(b * t ^ 2) / 2) * t ^ p * f t * Q t ≤
      C_Q * z x * (t ^ (2 * p - 2) * exp (-(b * t ^ 2) / 2)) := by
    intro x hx t ht
    have htR : R ≤ t := le_trans hx ht
    have ht0 : 0 < t := lt_of_lt_of_le hR htR
    have hzt : z t ≤ z x := hzanti.antitoneOn hx htR ht
    have h1 : z t * Q t ≤ z x * (C_Q / t ^ 2) :=
      mul_le_mul hzt (hQle t htR) (hQpos t htR).le (hzpos x hx).le
    have hpw : t ^ (2 * p - 2) = (t ^ p) ^ 2 / t ^ 2 := by
      rw [rpow_sub ht0, rpow_two, hpow1 t ht0]
    rw [hfz t htR, hpw]
    have := rpow_pos_of_pos ht0 p
    calc exp (-(b * t ^ 2) / 2) * t ^ p * (t ^ p * z t) * Q t
        = exp (-(b * t ^ 2) / 2) * (t ^ p) ^ 2 * (z t * Q t) := by ring
      _ ≤ exp (-(b * t ^ 2) / 2) * (t ^ p) ^ 2 * (z x * (C_Q / t ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_Q * z x * ((t ^ p) ^ 2 / t ^ 2 * exp (-(b * t ^ 2) / 2)) := by ring
  have hz'low : ∀ x ≥ R, -(C_Q / b) * z x * x ^ (-3 : ℝ) ≤ z' x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    have hX : 0 < x ^ p := rpow_pos_of_pos hx0 p
    have hb1 : -Φ x ≤ C_Q * z x / b * (x ^ (2 * p - 2 - 1) * exp (-(b * x ^ 2) / 2)) :=
      gauss_tail_bound hx0 hb0 (by linarith) (mul_nonneg hCQ0 (hzpos x hx).le)
        (fun t ht => hΦd t (le_trans hx ht)) (fun t ht => hΦ'le x hx t ht) hΦℓ
    have hpw : x ^ (2 * p - 2 - 1) = x ^ (-3 : ℝ) * (x ^ p) ^ 2 := by
      rw [hpow1 x hx0, ← rpow_add hx0]; ring_nf
    rw [hz'Φ x hx, le_div_iff₀ (by positivity)]
    have h1 : -Φ x * exp (b * x ^ 2 / 2) ≤ C_Q * z x / b * x ^ (-3 : ℝ) * (x ^ p) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hb1 (exp_pos (b * x ^ 2 / 2)).le
      calc -Φ x * exp (b * x ^ 2 / 2)
          ≤ C_Q * z x / b * (x ^ (2 * p - 2 - 1) * exp (-(b * x ^ 2) / 2)) *
              exp (b * x ^ 2 / 2) := this
        _ = C_Q * z x / b * x ^ (2 * p - 2 - 1) *
              (exp (-(b * x ^ 2) / 2) * exp (b * x ^ 2 / 2)) := by ring
        _ = C_Q * z x / b * x ^ (-3 : ℝ) * (x ^ p) ^ 2 := by rw [hexpm, hpw]; ring
    have e2 : -(C_Q / b) * z x * x ^ (-3 : ℝ) * (x ^ p) ^ 2 =
        -(C_Q * z x / b * x ^ (-3 : ℝ) * (x ^ p) ^ 2) := by ring
    rw [e2]
    linarith
  set K₁ := C_Q / b with hK₁
  have hK₁0 : 0 ≤ K₁ := div_nonneg hCQ0 hb0.le
  have hlogz : ∀ x ≥ R, log (z R) - K₁ / 2 * R ^ (-2 : ℝ) ≤ log (z x) := by
    intro x hx
    have h := sub_le_sub_of_hasDerivAt_le (φ := fun t => K₁ / 2 * t ^ (-2 : ℝ))
      (φ' := fun t => K₁ / 2 * ((-2) * t ^ ((-2 : ℝ) - 1))) (ψ := fun t => log (z t))
      (ψ' := fun t => z' t / z t) hx ?_ ?_ ?_
    · have : 0 ≤ K₁ / 2 * x ^ (-2 : ℝ) := by
        have := rpow_pos_of_pos (lt_of_lt_of_le hR hx) (-2 : ℝ); positivity
      linarith
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hR ht.1
      exact (hasDerivAt_rpow_const (Or.inl ht0.ne')).const_mul _
    · intro t ht
      exact (hzd t ht.1).log (hzpos t ht.1).ne'
    · intro t ht
      have h1 := hz'low t ht.1
      have hzt := hzpos t ht.1
      rw [le_div_iff₀ hzt]
      have e : K₁ / 2 * ((-2) * t ^ ((-2 : ℝ) - 1)) * z t = -(C_Q / b) * z t * t ^ (-3 : ℝ) := by
        rw [hK₁, show (-2 : ℝ) - 1 = -3 by norm_num]; ring
      rw [e]; exact h1
  have hzlow : ∀ x ≥ R, z R * exp (-(K₁ / 2 * R ^ (-2 : ℝ))) ≤ z x := by
    intro x hx
    have hzR := hzpos R le_rfl
    calc z R * exp (-(K₁ / 2 * R ^ (-2 : ℝ))) = exp (log (z R) - K₁ / 2 * R ^ (-2 : ℝ)) := by
          rw [exp_sub, exp_log hzR, exp_neg, ← div_eq_mul_inv]
      _ ≤ exp (log (z x)) := exp_le_exp.mpr (hlogz x hx)
      _ = z x := exp_log (hzpos x hx)
  have hA : 0 < A := by
    have h1 : 0 < z R * exp (-(K₁ / 2 * R ^ (-2 : ℝ))) := mul_pos (hzpos R le_rfl) (exp_pos _)
    have h2 : z R * exp (-(K₁ / 2 * R ^ (-2 : ℝ))) ≤ A :=
      ge_of_tendsto hzA (eventually_atTop.mpr ⟨R, hzlow⟩)
    linarith
  /- Step 4: the temperature flux `Ψ = e^{-ax²/2} w'` tends to `0`. -/
  obtain ⟨C_w, N_w, hwp⟩ := hwpoly
  set r : ℝ → ℝ := fun x => L * exp (w x) * f x with hr
  have hr0 : ∀ x ≥ R, 0 ≤ r x := fun x hx => by
    have := hfpos x hx; simp only [hr]; positivity
  have hrle : ∀ x ≥ R, r x ≤ L * C_E * z R * x ^ (p - 2) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    have hX : 0 < x ^ p := rpow_pos_of_pos hx0 p
    have hzx : z x ≤ z R := hzanti.antitoneOn self_mem_Ici hx hx
    have h1 := hCE x hx
    have hpw : x ^ (p - 2) = x ^ p / x ^ 2 := by rw [rpow_sub hx0, rpow_two]
    simp only [hr]
    rw [hfz x hx, hpw]
    have h2 : exp (w x) * z x ≤ C_E / x ^ 2 * z R :=
      mul_le_mul h1 hzx (hzpos x hx).le (by positivity)
    calc L * exp (w x) * (x ^ p * z x) = L * x ^ p * (exp (w x) * z x) := by ring
      _ ≤ L * x ^ p * (C_E / x ^ 2 * z R) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L * C_E * z R * (x ^ p / x ^ 2) := by ring
  have hgauss : ∀ c x : ℝ, HasDerivAt (fun t : ℝ => exp (-(c * t ^ 2) / 2))
      (exp (-(c * x ^ 2) / 2) * (-(c * x))) x := by
    intro c x
    have h3 : HasDerivAt (fun t : ℝ => -(c * t ^ 2) / 2) (-(c * x)) x := by
      have := (((hasDerivAt_pow 2 x).const_mul c).fun_neg).div_const 2
      convert this using 1
      norm_num
      ring
    exact h3.exp
  set Ψ : ℝ → ℝ := fun x => exp (-(a * x ^ 2) / 2) * w' x with hΨ
  have hΨd : ∀ x ≥ R, HasDerivAt Ψ (exp (-(a * x ^ 2) / 2) * (2 * a - r x)) x := by
    intro x hx
    refine ((hgauss a x).fun_mul (hw' x hx)).congr_deriv ?_
    have := hwode x hx
    simp only [hr]
    linear_combination (exp (-(a * x ^ 2) / 2)) * this
  set Ψ₀ : ℝ → ℝ := fun x => -2 * (x ^ (-1 : ℝ) * exp (-(a * x ^ 2) / 2)) with hΨ₀
  set Y : ℝ → ℝ := fun x => Ψ x - Ψ₀ x with hY
  have hYd : ∀ x ≥ R, HasDerivAt Y (-((r x + 2 * x ^ (-2 : ℝ)) * exp (-(a * x ^ 2) / 2))) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    refine ((hΨd x hx).fun_sub ((hasDerivAt_rpow_gauss (-1) a hx0).const_mul (-2))).congr_deriv ?_
    have e1 : x ^ ((-1 : ℝ) + 1) = 1 := by norm_num
    have e2 : x ^ ((-1 : ℝ) - 1) = x ^ (-2 : ℝ) := by norm_num
    rw [e1, e2]
    ring
  have hYanti : AntitoneOn Y (Ici R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici R) ?_ ?_ ?_
    · intro x hx; exact (hYd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hYd x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hYd x hx.le).deriv]
      have hx0 : 0 < x := lt_trans hR hx
      have := hr0 x hx.le
      have := rpow_pos_of_pos hx0 (-2 : ℝ)
      have : 0 ≤ (r x + 2 * x ^ (-2 : ℝ)) * exp (-(a * x ^ 2) / 2) := by positivity
      linarith
  set x₁ := max R 1 with hx₁def
  have hx₁R : R ≤ x₁ := le_max_left _ _
  have hx₁1 : 1 ≤ x₁ := le_max_right _ _
  have hx₁0 : 0 < x₁ := by linarith
  set C' := L * C_E * z R + 2 with hC'
  have hC'0 : 0 ≤ C' := by have := hzpos R le_rfl; positivity
  have hmY'le : ∀ t ≥ x₁, (r t + 2 * t ^ (-2 : ℝ)) * exp (-(a * t ^ 2) / 2) ≤
      C' * (t ^ (p - 2) * exp (-(a * t ^ 2) / 2)) := by
    intro t ht
    have htR : R ≤ t := le_trans hx₁R ht
    have ht1 : 1 ≤ t := le_trans hx₁1 ht
    have h1 := hrle t htR
    have h2 : t ^ (-2 : ℝ) ≤ t ^ (p - 2) := rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have he : 0 < exp (-(a * t ^ 2) / 2) := exp_pos _
    have e : C' * t ^ (p - 2) = L * C_E * z R * t ^ (p - 2) + 2 * t ^ (p - 2) := by
      rw [hC']; ring
    have h3 : r t + 2 * t ^ (-2 : ℝ) ≤ C' * t ^ (p - 2) := by rw [e]; linarith
    calc (r t + 2 * t ^ (-2 : ℝ)) * exp (-(a * t ^ 2) / 2)
        ≤ C' * t ^ (p - 2) * exp (-(a * t ^ 2) / 2) := mul_le_mul_of_nonneg_right h3 he.le
      _ = C' * (t ^ (p - 2) * exp (-(a * t ^ 2) / 2)) := by ring
  have hYlow : ∀ x ≥ R, Y x₁ - C' / a * (x₁ ^ (p - 2 - 1) * exp (-(a * x₁ ^ 2) / 2)) ≤ Y x := by
    intro x hx
    have hB0 : 0 ≤ C' / a * (x₁ ^ (p - 2 - 1) * exp (-(a * x₁ ^ 2) / 2)) := by
      have := rpow_pos_of_pos hx₁0 (p - 2 - 1)
      have : 0 ≤ C' / a := div_nonneg hC'0 ha.le
      positivity
    rcases le_total x x₁ with hxx | hxx
    · have := hYanti hx hx₁R hxx
      linarith
    · have h := gauss_increment_bound (φ := fun t => -Y t)
        (φ' := fun t => (r t + 2 * t ^ (-2 : ℝ)) * exp (-(a * t ^ 2) / 2))
        hx₁0 hxx ha (by linarith : p - 2 ≤ 1) hC'0
        (fun t ht => (hYd t (le_trans hx₁R ht.1)).fun_neg.congr_deriv (by ring))
        (fun t ht => hmY'le t ht.1)
      linarith
  obtain ⟨l₂, hYl, hYge⟩ := exists_tendsto_of_antitoneOn_Ici hYanti hYlow
  have hΨ₀l : Tendsto Ψ₀ atTop (𝓝 0) := by
    have := (tendsto_rpow_gauss (-1) ha).const_mul (-2)
    rw [mul_zero] at this
    exact this
  have hΨl : Tendsto Ψ atTop (𝓝 l₂) := by
    have := hYl.add hΨ₀l
    rw [add_zero] at this
    refine this.congr (fun x => ?_)
    simp only [hY]; ring
  have hw'eq : ∀ x, w' x = Ψ x * exp (a / 2 * x ^ 2) := by
    intro x
    simp only [hΨ]
    rw [show a / 2 * x ^ 2 = a * x ^ 2 / 2 by ring]
    calc w' x = (exp (-(a * x ^ 2) / 2) * exp (a * x ^ 2 / 2)) * w' x := by
          rw [hexpm, one_mul]
      _ = exp (-(a * x ^ 2) / 2) * w' x * exp (a * x ^ 2 / 2) := by ring
  have hl₂ : l₂ = 0 := by
    rcases lt_trichotomy l₂ 0 with hneg | hzero | hpos
    · exfalso
      obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp
        (hΨl.eventually (gt_mem_nhds (show l₂ < l₂ / 2 by linarith)))
      refine false_of_deriv_ge_gauss (g := fun x => -w x) (g' := fun x => -w' x)
        (x₀ := max x₂ R) (δ := -l₂ / 2) (c := a / 2) (C := C_w) (N := N_w) (by linarith)
        (by positivity) (fun x hx => (hw x (le_trans (le_max_right _ _) hx)).fun_neg) ?_ ?_
      · intro x hx
        show -l₂ / 2 * exp (a / 2 * x ^ 2) ≤ -w' x
        have h1 := hx₂ x (le_trans (le_max_left _ _) hx)
        rw [hw'eq x]
        have he := exp_pos (a / 2 * x ^ 2)
        nlinarith
      · intro x hx
        show |-w x| ≤ C_w * (1 + x) ^ N_w
        rw [abs_neg]
        exact hwp x (le_trans (le_max_right _ _) hx)
    · exact hzero
    · exfalso
      obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp
        (hΨl.eventually (lt_mem_nhds (show l₂ / 2 < l₂ by linarith)))
      refine false_of_deriv_ge_gauss (g := w) (g' := w') (x₀ := max x₂ R) (δ := l₂ / 2)
        (c := a / 2) (C := C_w) (N := N_w) (by linarith) (by positivity)
        (fun x hx => hw x (le_trans (le_max_right _ _) hx)) ?_ ?_
      · intro x hx
        have h1 := hx₂ x (le_trans (le_max_left _ _) hx)
        rw [hw'eq x]
        have he := exp_pos (a / 2 * x ^ 2)
        nlinarith
      · intro x hx
        exact hwp x (le_trans (le_max_right _ _) hx)
  rw [hl₂] at hYl hYge
  /- Step 5: `0 ≤ w' + 2/x ≤ C x^{p-3}`, and `V = w + 2 log x` increases to `log B`. -/
  have hYup : ∀ x ≥ x₁, Y x ≤ C' / a * (x ^ (p - 2 - 1) * exp (-(a * x ^ 2) / 2)) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h := gauss_tail_bound (φ := fun t => -Y t)
      (φ' := fun t => (r t + 2 * t ^ (-2 : ℝ)) * exp (-(a * t ^ 2) / 2))
      hx0 ha (by linarith : p - 2 ≤ 1) hC'0
      (fun t ht => (hYd t (le_trans hx₁R (le_trans hx ht))).fun_neg.congr_deriv (by ring))
      (fun t ht => hmY'le t (le_trans hx ht))
      (by have := hYl.neg; rw [neg_zero] at this; exact this)
    linarith
  set V : ℝ → ℝ := fun x => w x + 2 * log x with hV
  have hVd : ∀ x ≥ R, HasDerivAt V (w' x + 2 * x⁻¹) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    exact (hw x hx).fun_add ((hasDerivAt_log hx0.ne').const_mul 2)
  have hV'Y : ∀ x ≥ R, w' x + 2 * x⁻¹ = exp (a / 2 * x ^ 2) * Y x := by
    intro x hx
    simp only [hY, hΨ, hΨ₀]
    rw [rpow_neg_one, show a / 2 * x ^ 2 = a * x ^ 2 / 2 by ring]
    have := hexpm a x
    linear_combination (-(w' x + 2 * x⁻¹)) * this
  have hV'nonneg : ∀ x ≥ R, 0 ≤ w' x + 2 * x⁻¹ := fun x hx => by
    rw [hV'Y x hx]; exact mul_nonneg (exp_pos _).le (hYge x hx)
  have hV'le : ∀ x ≥ x₁, w' x + 2 * x⁻¹ ≤ C' / a * x ^ (p - 3) := by
    intro x hx
    have hxR := le_trans hx₁R hx
    rw [hV'Y x hxR]
    have h := hYup x hx
    have e : exp (a / 2 * x ^ 2) * (C' / a * (x ^ (p - 2 - 1) * exp (-(a * x ^ 2) / 2))) =
        C' / a * x ^ (p - 3) := by
      rw [show a / 2 * x ^ 2 = a * x ^ 2 / 2 by ring, show p - 2 - 1 = p - 3 by ring]
      have := hexpm a x
      linear_combination (C' / a * x ^ (p - 3)) * this
    calc exp (a / 2 * x ^ 2) * Y x
        ≤ exp (a / 2 * x ^ 2) * (C' / a * (x ^ (p - 2 - 1) * exp (-(a * x ^ 2) / 2))) :=
          mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = C' / a * x ^ (p - 3) := e
  have hVmono : MonotoneOn V (Ici R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R) ?_ ?_ ?_
    · intro x hx; exact (hVd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hVd x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hVd x hx.le).deriv]
      exact hV'nonneg x hx.le
  have h2p : 0 < 2 - p := by linarith
  have hVup : ∀ x ≥ R, V x ≤ V x₁ + C' / (a * (2 - p)) * x₁ ^ (p - 2) := by
    intro x hx
    have hB0 : 0 ≤ C' / (a * (2 - p)) * x₁ ^ (p - 2) := by
      have := rpow_pos_of_pos hx₁0 (p - 2)
      have : 0 ≤ C' / (a * (2 - p)) := div_nonneg hC'0 (by positivity)
      positivity
    rcases le_total x x₁ with hxx | hxx
    · have := hVmono hx hx₁R hxx; linarith
    · have h := sub_le_sub_of_hasDerivAt_le (φ := V) (φ' := fun t => w' t + 2 * t⁻¹)
        (ψ := fun t => -(C' / (a * (2 - p))) * t ^ (p - 2))
        (ψ' := fun t => -(C' / (a * (2 - p))) * ((p - 2) * t ^ (p - 2 - 1))) hxx
        (fun t ht => hVd t (le_trans hx₁R ht.1))
        (fun t ht => (hasDerivAt_rpow_const
          (Or.inl (show (0 : ℝ) < t by linarith [ht.1]).ne')).const_mul _)
        (fun t ht => by
          have h1 := hV'le t ht.1
          have e : -(C' / (a * (2 - p))) * ((p - 2) * t ^ (p - 2 - 1)) = C' / a * t ^ (p - 3) := by
            rw [show p - 2 - 1 = p - 3 by ring]
            have : 2 - p ≠ 0 := h2p.ne'
            field_simp
            ring
          rw [e]; exact h1)
      have hx0 : 0 < x := by linarith
      have : 0 ≤ C' / (a * (2 - p)) * x ^ (p - 2) := by
        have := rpow_pos_of_pos hx0 (p - 2)
        have : 0 ≤ C' / (a * (2 - p)) := div_nonneg hC'0 (by positivity)
        positivity
      linarith
  obtain ⟨lam, hVl, -⟩ := exists_tendsto_of_monotoneOn_Ici hVmono hVup
  set B := exp lam with hBdef
  have hB : 0 < B := exp_pos _
  /- Step 6: the burning asymptotics. -/
  have hx2ew : ∀ x > 0, exp (V x) = exp (w x) * x ^ 2 := by
    intro x hx
    simp only [hV]
    rw [exp_add, show 2 * log x = log (x ^ 2) by rw [log_pow]; norm_num, exp_log (by positivity)]
  have hexpV : Tendsto (fun x => exp (V x)) atTop (𝓝 B) := (continuous_exp.tendsto lam).comp hVl
  have hVz : Tendsto (fun x => exp (V x) * z x) atTop (𝓝 (B * A)) := hexpV.mul hzA
  have hA' : A ≠ 0 := hA.ne'
  have hB' : B ≠ 0 := hB.ne'
  have hburn : Tendsto (fun x => exp (w x) * f x / (A * B * x ^ (p - 2))) atTop (𝓝 1) := by
    have h := hVz.div_const (A * B)
    rw [show B * A / (A * B) = 1 by field_simp] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop R] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    rw [hfz x hx, hx2ew x hx0, rpow_sub hx0, rpow_two]
    have := rpow_pos_of_pos hx0 p
    field_simp
  /- Step 7: l'Hôpital for the temperature. -/
  have e2 : ∀ x : ℝ, 0 < x → x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x hx => by
    rw [rpow_neg hx.le, rpow_two]
  set D₁' : ℝ → ℝ := fun x => ((p - 3) * x ^ (p - 3 - 1) - a * x ^ (p - 3 + 1)) *
    exp (-(a * x ^ 2) / 2) with hD₁'
  have hlh1 : Tendsto (fun x => Y x / (x ^ (p - 3) * exp (-(a * x ^ 2) / 2))) atTop
      (𝓝 (L * B * A / a)) := by
    refine HasDerivAt.lhopital_zero_atTop
      (f' := fun x => -((r x + 2 * x ^ (-2 : ℝ)) * exp (-(a * x ^ 2) / 2))) (g' := D₁')
      ?_ ?_ ?_ hYl (tendsto_rpow_gauss (p - 3) ha) ?_
    · filter_upwards [eventually_ge_atTop R] with x hx; exact hYd x hx
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact hasDerivAt_rpow_gauss (p - 3) a hx
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have h1 : (p - 3) * x ^ (p - 3 - 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (rpow_pos_of_pos hx _)
      have h2 : 0 < a * x ^ (p - 3 + 1) := mul_pos ha (rpow_pos_of_pos hx _)
      exact (mul_neg_of_neg_of_pos (by linarith) (exp_pos _)).ne
    · have hnum : Tendsto (fun x => L * (exp (V x) * z x) + 2 * x ^ (-p)) atTop
          (𝓝 (L * (B * A) + 2 * 0)) :=
        (hVz.const_mul L).add ((tendsto_rpow_neg_atTop hp0).const_mul 2)
      have hden : Tendsto (fun x => a + (3 - p) * x ^ (-(2 : ℝ))) atTop
          (𝓝 (a + (3 - p) * 0)) :=
        tendsto_const_nhds.add ((tendsto_rpow_neg_atTop two_pos).const_mul (3 - p))
      have h := hnum.div hden (by rw [mul_zero, add_zero]; exact ha.ne')
      rw [show L * (B * A) + 2 * 0 = L * B * A by ring, show a + (3 - p) * 0 = a by ring] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop R] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le hR hx
      have hX := rpow_pos_of_pos hx0 p
      have e3 : x ^ (p - 3 - 1) = x ^ p / x ^ 4 := by
        rw [show p - 3 - 1 = p - 4 by ring, rpow_sub hx0,
          show x ^ (4 : ℝ) = x ^ 4 by exact_mod_cast rpow_natCast x 4]
      have e4 : x ^ (p - 3 + 1) = x ^ p / x ^ 2 := by
        rw [show p - 3 + 1 = p - 2 by ring, rpow_sub hx0, rpow_two]
      simp only [Pi.div_apply, hD₁', hr]
      rw [e2 x hx0, rpow_neg hx0.le, e3, e4, hx2ew x hx0, hfz x hx]
      have he := exp_pos (-(a * x ^ 2) / 2)
      have hD1 : a + (3 - p) * (x ^ 2)⁻¹ ≠ 0 :=
        (add_pos ha (mul_pos (by linarith) (by positivity))).ne'
      have hD2 : ((p - 3) * (x ^ p / x ^ 4) - a * (x ^ p / x ^ 2)) *
          exp (-(a * x ^ 2) / 2) ≠ 0 := by
        have h1 : (p - 3) * (x ^ p / x ^ 4) < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
        have h2 : 0 < a * (x ^ p / x ^ 2) := by positivity
        exact (mul_neg_of_neg_of_pos (by linarith) he).ne
      rw [div_eq_div_iff hD1 hD2]
      field_simp
      ring
  have hlh2 : Tendsto (fun x => (V x - lam) / x ^ (p - 2)) atTop (𝓝 (L * B * A / a / (p - 2))) := by
    refine HasDerivAt.lhopital_zero_atTop (f' := fun x => w' x + 2 * x⁻¹)
      (g' := fun x => (p - 2) * x ^ (p - 2 - 1)) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop R] with x hx; exact (hVd x hx).sub_const lam
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact hasDerivAt_rpow_const (Or.inl hx.ne')
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact mul_ne_zero (by linarith) (rpow_pos_of_pos hx _).ne'
    · have := hVl.sub_const lam; rwa [sub_self] at this
    · rw [show p - 2 = -(2 - p) by ring]; exact tendsto_rpow_neg_atTop h2p
    · have h := hlh1.div_const (p - 2)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop R] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le hR hx
      rw [hV'Y x hx, show p - 2 - 1 = p - 3 by ring]
      have hem : exp (-(a * x ^ 2) / 2) = (exp (a / 2 * x ^ 2))⁻¹ := by
        rw [← exp_neg]; congr 1; ring
      rw [hem]
      have := rpow_pos_of_pos hx0 (p - 3)
      have hp2 : p - 2 ≠ 0 := by linarith
      field_simp
  have hwas : Tendsto (fun x => x ^ (2 - p) * (w x - (log B - 2 * log x))) atTop
      (𝓝 (-(L * A * B / (a * (2 - p))))) := by
    have e : L * B * A / a / (p - 2) = -(L * A * B / (a * (2 - p))) := by
      have : 2 - p ≠ 0 := h2p.ne'
      have : p - 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at hlh2
    refine hlh2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hBdef, log_exp]
    simp only [hV]
    have h1 : x ^ (2 - p) = (x ^ (p - 2))⁻¹ := by
      rw [← rpow_neg hx.le]; congr 1; ring
    rw [h1, div_eq_inv_mul]
    ring
  /- Step 8: l'Hôpital for the fuel. -/
  set D₂' : ℝ → ℝ := fun x => ((2 * p - 3) * x ^ (2 * p - 3 - 1) - b * x ^ (2 * p - 3 + 1)) *
    exp (-(b * x ^ 2) / 2) with hD₂'
  have hlh3 : Tendsto (fun x => Φ x / (x ^ (2 * p - 3) * exp (-(b * x ^ 2) / 2))) atTop
      (𝓝 (-(A * (B / ν + p * (1 - p)) / b))) := by
    refine HasDerivAt.lhopital_zero_atTop
      (f' := fun x => exp (-(b * x ^ 2) / 2) * x ^ p * f x * Q x) (g' := D₂')
      ?_ ?_ ?_ hΦℓ (tendsto_rpow_gauss (2 * p - 3) hb0) ?_
    · filter_upwards [eventually_ge_atTop R] with x hx; exact hΦd x hx
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact hasDerivAt_rpow_gauss (2 * p - 3) b hx
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have h1 : (2 * p - 3) * x ^ (2 * p - 3 - 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (rpow_pos_of_pos hx _)
      have h2 : 0 < b * x ^ (2 * p - 3 + 1) := mul_pos hb0 (rpow_pos_of_pos hx _)
      exact (mul_neg_of_neg_of_pos (by linarith) (exp_pos _)).ne
    · have hnum : Tendsto (fun x => z x * (exp (V x) / ν + p * (1 - p))) atTop
          (𝓝 (A * (B / ν + p * (1 - p)))) :=
        hzA.mul ((hexpV.div_const ν).add_const _)
      have hden : Tendsto (fun x => (2 * p - 3) * x ^ (-(2 : ℝ)) - b) atTop
          (𝓝 ((2 * p - 3) * 0 - b)) :=
        ((tendsto_rpow_neg_atTop two_pos).const_mul _).sub_const b
      have h := hnum.div hden (by rw [mul_zero, zero_sub]; exact neg_ne_zero.mpr hb0.ne')
      rw [show (2 * p - 3) * 0 - b = -b by ring, div_neg] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop R] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le hR hx
      have hX := rpow_pos_of_pos hx0 p
      have e3 : x ^ (2 * p - 3 - 1) = (x ^ p) ^ 2 / x ^ 4 := by
        rw [show 2 * p - 3 - 1 = 2 * p - 4 by ring, rpow_sub hx0, ← hpow1 x hx0,
          show x ^ (4 : ℝ) = x ^ 4 by exact_mod_cast rpow_natCast x 4]
      have e4 : x ^ (2 * p - 3 + 1) = (x ^ p) ^ 2 / x ^ 2 := by
        rw [show 2 * p - 3 + 1 = 2 * p - 2 by ring, rpow_sub hx0, ← hpow1 x hx0, rpow_two]
      simp only [Pi.div_apply, hD₂', hQ]
      rw [e2 x hx0, e3, e4, hx2ew x hx0, hfz x hx]
      have he := exp_pos (-(b * x ^ 2) / 2)
      have hd : (2 * p - 3) * x ^ 2 - b * x ^ 4 ≠ 0 := by
        have : (2 * p - 3) * x ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
        have : 0 < b * x ^ 4 := by positivity
        linarith
      have hd' : (2 * p - 3) - b * x ^ 2 ≠ 0 := by
        have : 0 < b * x ^ 2 := by positivity
        linarith
      field_simp
  have hx3z' : Tendsto (fun x => x ^ 3 * z' x) atTop (𝓝 (-(A * (B / ν + p * (1 - p)) / b))) := by
    refine hlh3.congr' ?_
    filter_upwards [eventually_ge_atTop R] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    rw [hΦz x hx]
    have e5 : x ^ (2 * p - 3) = (x ^ p) ^ 2 / x ^ 3 := by
      rw [rpow_sub hx0, ← hpow1 x hx0,
        show x ^ (3 : ℝ) = x ^ 3 by exact_mod_cast rpow_natCast x 3]
    rw [e5]
    have := rpow_pos_of_pos hx0 p
    have := exp_pos (-(b * x ^ 2) / 2)
    field_simp
  have hlh4 : Tendsto (fun x => (z x - A) / x ^ (-(2 : ℝ))) atTop
      (𝓝 (A * (B / ν + p * (1 - p)) / b / 2)) := by
    refine HasDerivAt.lhopital_zero_atTop (f' := z')
      (g' := fun x => (-(2 : ℝ)) * x ^ (-(2 : ℝ) - 1)) ?_ ?_ ?_ ?_
      (tendsto_rpow_neg_atTop two_pos) ?_
    · filter_upwards [eventually_ge_atTop R] with x hx; exact (hzd x hx).sub_const A
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact hasDerivAt_rpow_const (Or.inl hx.ne')
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact mul_ne_zero (by norm_num) (rpow_pos_of_pos hx _).ne'
    · have := hzA.sub_const A; rwa [sub_self] at this
    · have h := hx3z'.div_const (-2)
      rw [show -(A * (B / ν + p * (1 - p)) / b) / -2 = A * (B / ν + p * (1 - p)) / b / 2 by
        ring] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [show (-(2 : ℝ)) - 1 = -3 by norm_num, rpow_neg hx.le,
        show x ^ (3 : ℝ) = x ^ 3 by exact_mod_cast rpow_natCast x 3]
      field_simp
  have hfas : Tendsto (fun x => x ^ 2 * (f x / (A * x ^ p) - 1)) atTop
      (𝓝 ((B - ν * p * (p - 1)) / (2 * a))) := by
    have h := hlh4.div_const A
    have e : A * (B / ν + p * (1 - p)) / b / 2 / A = (B - ν * p * (p - 1)) / (2 * a) := by
      rw [hb]
      field_simp
      ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop R] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    rw [hfz x hx, rpow_neg hx0.le, rpow_two]
    have := rpow_pos_of_pos hx0 p
    field_simp
  /- Step 9: monotonicity and unboundedness. -/
  have hf'pos : ∀ᶠ x in atTop, 0 < f' x := by
    have h1 : Tendsto (fun x => x ^ 3 * z' x * x ^ (-(2 : ℝ)) + p * z x) atTop
        (𝓝 (-(A * (B / ν + p * (1 - p)) / b) * 0 + p * A)) :=
      (hx3z'.mul (tendsto_rpow_neg_atTop two_pos)).add (hzA.const_mul p)
    rw [show -(A * (B / ν + p * (1 - p)) / b) * 0 + p * A = p * A by ring] at h1
    filter_upwards [h1.eventually (lt_mem_nhds (mul_pos hp0 hA)), eventually_ge_atTop R]
      with x hx hxR
    have hx0 : 0 < x := lt_of_lt_of_le hR hxR
    have hX := rpow_pos_of_pos hx0 p
    have hf'eq : f' x = x ^ (p - 1) * (x ^ 3 * z' x * x ^ (-(2 : ℝ)) + p * z x) := by
      simp only [hz', hz]
      rw [rpow_neg hx0.le, rpow_two, rpow_sub_one hx0.ne']
      field_simp
      ring
    rw [hf'eq]
    exact mul_pos (rpow_pos_of_pos hx0 _) hx
  have hftop : Tendsto f atTop atTop := by
    have h1 : Tendsto (fun x => A * x ^ p) atTop atTop :=
      (tendsto_rpow_atTop hp0).const_mul_atTop hA
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop R] with x hx
    rw [hfz x hx]
    have := hAle x hx
    have := rpow_pos_of_pos (lt_of_lt_of_le hR hx) p
    nlinarith
  exact ⟨A, B, hA, hB, hfas, hwas, hburn, hzanti, hf'pos, hftop⟩

end ThermoBlowup
