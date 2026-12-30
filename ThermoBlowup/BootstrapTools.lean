/-
# Three lemmas of the forward-time bootstrap: `fimiv7:initial`, `uc8:outgoing`, `fimiv7:spectral`

> **Lemma `fimiv7:initial`.** For each fixed `b > 0` and all large `β₀`,
> `Δ(s₀)J(s)e^{-ba_s(s-s₀)} ≤ Δ(s)` for `s ≥ s₀` on the chart interval.
> *Proof.* `d/ds log(J/Δ) = pe + Aμ - eȧM₀'/M₀ → 0`, so it is `≤ ba(s₀) ≤ ba_s`;
> integrate, with `J(s₀) = 1`.

> **Theorem `uc8:outgoing`.** At a boundary point `|𝔞_j| = ε_jΔ_♭`,
> `d/ds(𝔞_j²/Δ_♭²) ≥ λ_j𝔞_j²/Δ_♭² > 0` (and likewise for `𝔷_f`).
> *Proof.* `Δ_♭'/Δ_♭ = O(e)`; by `(uc8:aODE)` `𝔞_j' = (λ_j + ...)𝔞_j + 𝔣_j` and the forcing
> bounds, `d/ds log(|𝔞_j|/Δ_♭) ≥ λ_j/2` at a boundary point.

> **Lemma `fimiv7:spectral`** (eigenvector part). In `(R, k)` coordinates the augmented
> generator is `𝔅(R, k) = (𝒜R, P(ℓR - k))`; for `𝒜φ_j = λ_jφ_j`,
> `k_j = Pℓφ_j/(λ_j + P)` makes `(φ_j, k_j)` an eigenvector, the left rows are `(ψ_j, 0)`,
> `(0, 1)` is an eigenvector for `-P`, and in `(W, k) = (R - kF, k)` coordinates
> `Φ_j = (φ_j - k_jF, k_j) = (χ_j + λ_j(ℓφ_j)F/(λ_j + P), k_j)`, `Ψ_j(W, k) = ψ_j(W + kF)`.

## What is formalized

* `scale_comparison`: if `(log J - log Δ)' ≤ κ` on `[s₀, s₁]` and `J(s₀) = 1`, then
  `Δ(s₀)J(s)e^{-κ(s-s₀)} ≤ Δ(s)`; the paper's bound `κ = ba(s₀) ≤ ba_s` on the logarithmic
  derivative (from the chart bounds) is the hypothesis.
* `outgoing_logderiv`, `outgoing_barrier`: if `𝔞' = λ𝔞 + F` with `|F| ≤ φ`, `Δ' ≤ ρΔ`,
  `|𝔞| = εΔ` and `φ/(εΔ) + ρ ≤ λ/2`, then `𝔞'/𝔞 - Δ'/Δ ≥ λ/2` and
  `d/ds(𝔞²/Δ²) ≥ λ𝔞²/Δ²`.
* `augGen` and `augGen_eigen`, `augGen_left`, `augGen_left_zero`, `augGen_neg_P`,
  `augGen_W_coord`, `augGen_pairing`: the eigenvector algebra of `fimiv7:spectral` for a linear
  map `𝒜` on a real vector space. The spectral inclusion `σ(B_s) = σ(𝒜_s) ∪ {-P_s}` in the
  Gaussian space is not formalized.
-/
import ThermoBlowup.TheoremB

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### `fimiv7:initial` -/

/-- **Lemma `fimiv7:initial`.** If `J, Δ > 0` are differentiable on `[s₀, s₁]`,
`J'/J - Δ'/Δ ≤ κ` there and `J(s₀) = 1`, then `Δ(s₀)J(s)e^{-κ(s-s₀)} ≤ Δ(s)`. -/
theorem scale_comparison {s₀ s₁ κ : ℝ} {J Δ J' Δ' : ℝ → ℝ}
    (hJ : ∀ s ∈ Icc s₀ s₁, HasDerivAt J (J' s) s) (hΔ : ∀ s ∈ Icc s₀ s₁, HasDerivAt Δ (Δ' s) s)
    (hJpos : ∀ s ∈ Icc s₀ s₁, 0 < J s) (hΔpos : ∀ s ∈ Icc s₀ s₁, 0 < Δ s)
    (hlog : ∀ s ∈ Icc s₀ s₁, J' s / J s - Δ' s / Δ s ≤ κ) (hJ0 : J s₀ = 1) :
    ∀ s ∈ Icc s₀ s₁, Δ s₀ * J s * exp (-κ * (s - s₀)) ≤ Δ s := by
  have hg : ∀ s ∈ Icc s₀ s₁, HasDerivAt (fun x => log (J x) - log (Δ x) - κ * (x - s₀))
      (J' s / J s - Δ' s / Δ s - κ) s := fun s hs =>
    ((((hJ s hs).log (hJpos s hs).ne').sub ((hΔ s hs).log (hΔpos s hs).ne')).sub
      (((hasDerivAt_id' s).sub_const s₀).const_mul κ)).congr_deriv (by ring)
  have hanti : AntitoneOn (fun x => log (J x) - log (Δ x) - κ * (x - s₀)) (Icc s₀ s₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ s₁)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [(hg x (interior_subset hx)).deriv]
    linarith [hlog x (interior_subset hx)]
  intro s hs
  have hs₀ : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
  have h1 := hanti hs₀ hs hs.1
  simp only [hJ0, log_one, sub_self, mul_zero, sub_zero, zero_sub] at h1
  have key : log (J s) + log (Δ s₀) + (-κ * (s - s₀)) ≤ log (Δ s) := by linarith
  have h2 := exp_le_exp.mpr key
  rw [exp_add, exp_add, exp_log (hJpos s hs), exp_log (hΔpos s₀ hs₀), exp_log (hΔpos s hs)] at h2
  linarith

/-! ### `uc8:outgoing` -/

/-- **The outgoing condition, logarithmic form.** If `𝔞' = λ𝔞 + F` with `|F| ≤ φ`,
`Δ > 0`, `Δ' ≤ ρΔ`, `|𝔞| = εΔ` (`ε > 0`) and `φ/(εΔ) + ρ ≤ λ/2`, then
`𝔞'/𝔞 - Δ'/Δ ≥ λ/2`, i.e. `d/ds log(|𝔞|/Δ) ≥ λ/2`. -/
lemma outgoing_logderiv {lam ε ρ φ a Δ a' Δ' F : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hode : a' = lam * a + F) (hF : |F| ≤ φ) (hρ : Δ' ≤ ρ * Δ) (hbdry : |a| = ε * Δ)
    (hsmall : φ / (ε * Δ) + ρ ≤ lam / 2) :
    lam / 2 ≤ a' / a - Δ' / Δ := by
  have hεΔ : 0 < ε * Δ := mul_pos hε hΔ
  have ha : a ≠ 0 := by
    intro h; rw [h, abs_zero] at hbdry; linarith
  have h1 : a' / a = lam + F / a := by rw [hode, add_div, mul_div_cancel_right₀ _ ha]
  have h2 : -(φ / (ε * Δ)) ≤ F / a := by
    have i1 : |F / a| ≤ φ / (ε * Δ) := by
      rw [abs_div, hbdry]; exact div_le_div_of_nonneg_right hF hεΔ.le
    linarith [neg_abs_le (F / a)]
  have h3 : Δ' / Δ ≤ ρ := by rw [div_le_iff₀ hΔ]; linarith
  linarith

/-- **Theorem `uc8:outgoing`** (one coordinate). Under the hypotheses of `outgoing_logderiv`,
at the point `s`, `d/ds(𝔞²/Δ²) = 2(𝔞²/Δ²)(𝔞'/𝔞 - Δ'/Δ) ≥ λ𝔞²/Δ²`, which is `> 0` if `λ > 0`. -/
theorem outgoing_barrier {lam ε ρ φ s a' Δ' F : ℝ} {a Δ : ℝ → ℝ} (ha : HasDerivAt a a' s)
    (hΔd : HasDerivAt Δ Δ' s) (hΔ : 0 < Δ s) (hε : 0 < ε) (hode : a' = lam * a s + F)
    (hF : |F| ≤ φ) (hρ : Δ' ≤ ρ * Δ s) (hbdry : |a s| = ε * Δ s)
    (hsmall : φ / (ε * Δ s) + ρ ≤ lam / 2) :
    HasDerivAt (fun x => a x ^ 2 / Δ x ^ 2)
        (2 * (a s ^ 2 / Δ s ^ 2) * (a' / a s - Δ' / Δ s)) s ∧
      lam * (a s ^ 2 / Δ s ^ 2) ≤ 2 * (a s ^ 2 / Δ s ^ 2) * (a' / a s - Δ' / Δ s) ∧
      (0 < lam → 0 < lam * (a s ^ 2 / Δ s ^ 2)) := by
  have ha0 : a s ≠ 0 := by
    intro h; rw [h, abs_zero] at hbdry; nlinarith [mul_pos hε hΔ]
  have hΔ0 : Δ s ≠ 0 := hΔ.ne'
  have hq : 0 < a s ^ 2 / Δ s ^ 2 := div_pos (pow_pos (abs_pos.mpr ha0) 2 |>.trans_eq
    (sq_abs _)) (pow_pos hΔ 2)
  refine ⟨?_, ?_, fun hl => mul_pos hl hq⟩
  · refine ((ha.pow 2).div (hΔd.pow 2) (pow_ne_zero 2 hΔ0)).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
  · have h := outgoing_logderiv hΔ hε hode hF hρ hbdry hsmall
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * (a s ^ 2 / Δ s ^ 2))
    have e : 2 * (a s ^ 2 / Δ s ^ 2) * (lam / 2) = lam * (a s ^ 2 / Δ s ^ 2) := by ring
    linarith

/-! ### `fimiv7:spectral`: the eigenvector algebra of the augmented generator -/

section Augmented

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The augmented generator** in `(R, k)` coordinates, `𝔅(R, k) = (𝒜R, P(ℓR - k))`
(`(fimiv7:divided)` with `W = R - kF` and `ℓF = 1`). -/
def augGen (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) (P : ℝ) (x : V × ℝ) : V × ℝ :=
  (A x.1, P * (ℓ x.1 - x.2))

/-- **Right eigenvectors.** If `𝒜φ = λφ` and `λ + P ≠ 0`, then with `k = Pℓφ/(λ + P)`,
`𝔅(φ, k) = λ(φ, k)`. -/
theorem augGen_eigen {A : V →ₗ[ℝ] V} {ℓ : V →ₗ[ℝ] ℝ} {P lam : ℝ} {φ : V}
    (hφ : A φ = lam • φ) (hlP : lam + P ≠ 0) :
    augGen A ℓ P (φ, P * ℓ φ / (lam + P)) = lam • (φ, P * ℓ φ / (lam + P)) := by
  simp only [augGen, Prod.smul_mk, smul_eq_mul, hφ, Prod.mk.injEq, true_and]
  field_simp
  ring

/-- **Left eigenrows.** If `ψ𝒜 = λψ`, then `(ψ, 0)` is a left eigenrow:
`ψ((𝔅x)₁) = λψ(x₁)`. -/
theorem augGen_left {A : V →ₗ[ℝ] V} {ℓ ψ : V →ₗ[ℝ] ℝ} {P lam : ℝ}
    (hψ : ∀ v, ψ (A v) = lam * ψ v) (x : V × ℝ) :
    ψ (augGen A ℓ P x).1 = lam * ψ x.1 := hψ x.1

/-- **Every left eigenrow has `κ = 0`.** If `ψ((𝔅x)₁) + κ(𝔅x)₂ = λ(ψ(x₁) + κx₂)` for all `x`
and `λ ≠ -P`, then `κ = 0` and `ψ𝒜 = λψ`. -/
theorem augGen_left_zero {A : V →ₗ[ℝ] V} {ℓ ψ : V →ₗ[ℝ] ℝ} {P lam κ : ℝ}
    (hrow : ∀ x : V × ℝ, ψ (augGen A ℓ P x).1 + κ * (augGen A ℓ P x).2 = lam * (ψ x.1 + κ * x.2))
    (hlP : lam + P ≠ 0) : κ = 0 ∧ ∀ v, ψ (A v) = lam * ψ v := by
  have h1 := hrow (0, 1)
  simp only [augGen, map_zero, zero_sub, mul_neg, mul_one, zero_add] at h1
  have hκ : κ = 0 := by
    have : κ * (lam + P) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hlP
  refine ⟨hκ, fun v => ?_⟩
  have h2 := hrow (v, 0)
  simp only [augGen, hκ, zero_mul, add_zero] at h2
  exact h2

/-- **The eigenvalue `-P`**: `𝔅(0, 1) = -P(0, 1)`; in `(W, k)` coordinates this is `(-F, 1)`. -/
theorem augGen_neg_P (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) (P : ℝ) :
    augGen A ℓ P (0, 1) = (-P) • ((0 : V), (1 : ℝ)) := by
  simp [augGen]

/-- **The `(W, k)` coordinates of `Φ_j`.** With `k = Pℓφ/(λ + P)` and `χ = φ - (ℓφ)F`:
`φ - kF = χ + (λ/(λ + P))(ℓφ)F`. -/
theorem augGen_W_coord {ℓ : V →ₗ[ℝ] ℝ} {P lam : ℝ} (φ F : V) (hlP : lam + P ≠ 0) :
    φ - (P * ℓ φ / (lam + P)) • F = (φ - ℓ φ • F) + (lam / (lam + P) * ℓ φ) • F := by
  have e : (P * ℓ φ / (lam + P)) = ℓ φ - lam / (lam + P) * ℓ φ := by field_simp; ring
  rw [e, sub_smul]
  abel

/-- **The pairing `Ψ_jΦ_j = 1`.** With `Ψ_j(W, k) = ψ(W + kF)` and `Φ_j = (φ - kF, k)`:
`Ψ_j(Φ_j) = ψ(φ)`. -/
theorem augGen_pairing (ψ : V →ₗ[ℝ] ℝ) (φ F : V) (k : ℝ) :
    ψ ((φ - k • F) + k • F) = ψ φ := by
  rw [sub_add_cancel]

end Augmented

end ThermoBlowup
