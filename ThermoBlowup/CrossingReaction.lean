/-
# Compensated fuel and reaction at an upper crossing (Corollary `hotfuelv5:reaction`)

> **Corollary `hotfuelv5:reaction`.** Under Theorem `hotfuelv5:theorem`,
> `E₀𝓕 ≤ C_*aδ²P_b^{-J}(b_h/x)^{1/2}` and `𝓕 ≤ N(a)δ²P_b^{-J-2}x^{3/2}`.
> At any such point where the physical temperature is nonnegative and `v ≤ 2δ`, one also has
> `Ee^{v + Q_B(y_h + v)}𝓕 ≤ Caδ²P_b^{-J}(b_h/x)^{1/2}`.

Here `E₀ = Ee^{Q_B(y_h)}`, `Q_B(z) = B[(1 + z/(ρB))^ρ - 1] - z` (`lawRem`), and
`H = 1 + y_h/(ρB)` lies in `[1 - ρ^{-1}, 1 + C/B]` by `(hotfuelv5:Hrange)`.

The paper's proof of the last assertion: with `G(v) = exp[v + Q_B(y_h + v) - Q_B(y_h)]`,
physical nonnegativity gives `H + v/(ρB) ≥ 0`, hence `∂_v log G = (H + v/(ρB))^{ρ-1} ≥ 0` on the
segment from `v` to `2δ`; the upper range of `H` gives `G(2δ) ≤ e^{Cδ} ≤ C`, so `G(v) ≤ C`.

## What is formalized

The last assertion, given the first.

* `lawRem_shift`: `v + Q_B(y + v) - Q_B(y) = B[(H + v/(ρB))^ρ - H^ρ]`, `H = 1 + y/(ρB)`.
* `pow_sub_pow_le_mul`: `t^{n+1} - s^{n+1} ≤ (n+1)t^n(t - s)` for `0 ≤ s ≤ t`.
* `crossing_exponent_le`: if `H ≥ 0`, `H + v/(ρB) ≥ 0`, `v ≤ 2δ` and `δ ≥ 0`, then
  `log G(v) ≤ 2δ(H + 2δ/(ρB))^{ρ-1}`. The monotonicity in `v` is that of `t ↦ t^ρ` on
  `[0, ∞)`, and the bound at `2δ` is the mean value inequality above.
* `crossing_reaction`: if `E₀𝓕 ≤ X` then `Ee^{v + Q_B(y_h + v)}𝓕 ≤ e^{2δ(H + 2δ/(ρB))^{ρ-1}}X`.
  With `H ≤ 1 + C/B` and `B` large, `(H + 2δ/(ρB))^{ρ-1} ≤ 2`, so the factor is at most
  `e^{4δ} ≤ C` (`crossing_reaction_bounded`).

Not formalized: the first two assertions, which come from Theorem `hotfuelv5:theorem`.
-/
import ThermoBlowup.LawRemainder

open Real

namespace ThermoBlowup

/-- `v + Q_B(y + v) - Q_B(y) = B[(H + v/(ρB))^ρ - H^ρ]` with `H = 1 + y/(ρB)`. -/
lemma lawRem_shift (ρ : ℕ) (B y v : ℝ) :
    v + lawRem ρ B (y + v) - lawRem ρ B y =
      B * ((1 + (y + v) / (ρ * B)) ^ ρ - (1 + y / (ρ * B)) ^ ρ) := by
  unfold lawRem
  ring

/-- The mean value inequality for powers: `t^{n+1} - s^{n+1} ≤ (n+1)t^n(t - s)`,
`0 ≤ s ≤ t`. -/
lemma pow_sub_pow_le_mul {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    t ^ (n + 1) - s ^ (n + 1) ≤ (n + 1) * t ^ n * (t - s) := by
  have ht : 0 ≤ t := hs.trans hst
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : s ^ (n + 1) ≤ t ^ (n + 1) := pow_le_pow_left₀ hs hst _
    have h2 : 0 ≤ t - s := by linarith
    have e : t ^ (n + 1 + 1) - s ^ (n + 1 + 1) =
        t * (t ^ (n + 1) - s ^ (n + 1)) + s ^ (n + 1) * (t - s) := by ring
    rw [e]
    have h3 : t * (t ^ (n + 1) - s ^ (n + 1)) ≤ t * ((n + 1) * t ^ n * (t - s)) :=
      mul_le_mul_of_nonneg_left ih ht
    have h4 : s ^ (n + 1) * (t - s) ≤ t ^ (n + 1) * (t - s) := mul_le_mul_of_nonneg_right h1 h2
    have e2 : t * ((n + 1) * t ^ n * (t - s)) + t ^ (n + 1) * (t - s) =
        ((n + 1 : ℕ) + 1 : ℝ) * t ^ (n + 1) * (t - s) := by push_cast; ring
    push_cast at e2 ⊢
    linarith

/-- **The exponent at an upper crossing.** If `H = 1 + y/(ρB) ≥ 0`, `H + v/(ρB) ≥ 0`
(physical nonnegativity), `v ≤ 2δ` and `δ ≥ 0`, then
`v + Q_B(y + v) - Q_B(y) ≤ 2δ(1 + (y + 2δ)/(ρB))^{ρ-1}`. -/
theorem crossing_exponent_le {ρ : ℕ} (hρ : 1 ≤ ρ) {B y v δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hH : 0 ≤ 1 + y / (ρ * B)) (hphys : 0 ≤ 1 + (y + v) / (ρ * B)) (hv : v ≤ 2 * δ) :
    v + lawRem ρ B (y + v) - lawRem ρ B y ≤ 2 * δ * (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1) := by
  have hρ0 : (0 : ℝ) < ρ := Nat.cast_pos.mpr hρ
  have hρB : 0 < (ρ : ℝ) * B := mul_pos hρ0 hB
  rw [lawRem_shift]
  set s := 1 + (y + v) / (ρ * B) with hs
  set t := 1 + (y + 2 * δ) / (ρ * B) with ht
  set h := 1 + y / (ρ * B) with hh
  have hst : s ≤ t := by
    rw [hs, ht]
    have := div_le_div_of_nonneg_right (by linarith : y + v ≤ y + 2 * δ) hρB.le
    linarith
  have hht : h ≤ t := by
    rw [hh, ht]
    have := div_le_div_of_nonneg_right (by linarith : y ≤ y + 2 * δ) hρB.le
    linarith
  have htmh : t - h = 2 * δ / (ρ * B) := by rw [ht, hh]; ring
  -- monotonicity of `t ↦ t^ρ`
  have h1 : s ^ ρ ≤ t ^ ρ := pow_le_pow_left₀ hphys hst ρ
  -- the mean value inequality at `2δ`
  obtain ⟨n, rfl⟩ : ∃ n, ρ = n + 1 := ⟨ρ - 1, by omega⟩
  have h2 := pow_sub_pow_le_mul hH hht n
  have e : n + 1 - 1 = n := by omega
  rw [e]
  have hB' : B * ((n + 1) * t ^ n * (t - h)) = 2 * δ * t ^ n := by
    rw [htmh]
    push_cast at hρB ⊢
    field_simp
  have h3 : B * (t ^ (n + 1) - h ^ (n + 1)) ≤ B * ((n + 1) * t ^ n * (t - h)) :=
    mul_le_mul_of_nonneg_left h2 hB.le
  have h4 : B * (s ^ (n + 1) - h ^ (n + 1)) ≤ B * (t ^ (n + 1) - h ^ (n + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  linarith

/-- **Corollary `hotfuelv5:reaction`, last assertion.** If `E₀𝓕 = Ee^{Q_B(y_h)}𝓕 ≤ X`, with
`E, 𝓕 ≥ 0`, `H ≥ 0`, physical nonnegativity `H + v/(ρB) ≥ 0`, `v ≤ 2δ` and `δ ≥ 0`, then
`Ee^{v + Q_B(y_h + v)}𝓕 ≤ e^{2δ(1 + (y_h + 2δ)/(ρB))^{ρ-1}}X`. -/
theorem crossing_reaction {ρ : ℕ} (hρ : 1 ≤ ρ) {B y v δ E F X : ℝ} (hB : 0 < B)
    (hδ : 0 ≤ δ) (hH : 0 ≤ 1 + y / (ρ * B)) (hphys : 0 ≤ 1 + (y + v) / (ρ * B))
    (hv : v ≤ 2 * δ) (hE : 0 ≤ E) (hF : 0 ≤ F) (hE0F : E * exp (lawRem ρ B y) * F ≤ X) :
    E * exp (v + lawRem ρ B (y + v)) * F ≤
      exp (2 * δ * (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1)) * X := by
  have hD := crossing_exponent_le hρ hB hδ hH hphys hv
  have hX : 0 ≤ X := le_trans (mul_nonneg (mul_nonneg hE (exp_pos _).le) hF) hE0F
  have e : E * exp (v + lawRem ρ B (y + v)) * F =
      E * exp (lawRem ρ B y) * F * exp (v + lawRem ρ B (y + v) - lawRem ρ B y) := by
    have hexp : exp (v + lawRem ρ B (y + v)) =
        exp (lawRem ρ B y) * exp (v + lawRem ρ B (y + v) - lawRem ρ B y) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [e]
  calc E * exp (lawRem ρ B y) * F * exp (v + lawRem ρ B (y + v) - lawRem ρ B y)
      ≤ X * exp (v + lawRem ρ B (y + v) - lawRem ρ B y) :=
        mul_le_mul_of_nonneg_right hE0F (exp_pos _).le
    _ ≤ X * exp (2 * δ * (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr hD) hX
    _ = exp (2 * δ * (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1)) * X := by ring

/-- **The bounded factor.** If moreover `(1 + (y_h + 2δ)/(ρB))^{ρ-1} ≤ 2` (which follows from
`H ≤ 1 + C/B` once `B` is large), then `Ee^{v + Q_B(y_h + v)}𝓕 ≤ e^{4δ}X`. -/
theorem crossing_reaction_bounded {ρ : ℕ} (hρ : 1 ≤ ρ) {B y v δ E F X : ℝ} (hB : 0 < B)
    (hδ : 0 ≤ δ) (hH : 0 ≤ 1 + y / (ρ * B)) (hphys : 0 ≤ 1 + (y + v) / (ρ * B))
    (hv : v ≤ 2 * δ) (hE : 0 ≤ E) (hF : 0 ≤ F) (hE0F : E * exp (lawRem ρ B y) * F ≤ X)
    (hupper : (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1) ≤ 2) :
    E * exp (v + lawRem ρ B (y + v)) * F ≤ exp (4 * δ) * X := by
  have h := crossing_reaction hρ hB hδ hH hphys hv hE hF hE0F
  have hX : 0 ≤ X := le_trans (mul_nonneg (mul_nonneg hE (exp_pos _).le) hF) hE0F
  have h2 : exp (2 * δ * (1 + (y + 2 * δ) / (ρ * B)) ^ (ρ - 1)) ≤ exp (4 * δ) := by
    apply exp_le_exp.mpr
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right h2 hX)

end ThermoBlowup
