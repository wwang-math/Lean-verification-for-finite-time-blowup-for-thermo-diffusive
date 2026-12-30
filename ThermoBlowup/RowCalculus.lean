/-
# Row calculus along trajectories: `uc8:centralODE` and the identities of `fimiv7:unstableODE`,
# `fimiv7:projected`

> **Lemma `uc8:centralODE`.** Along a classical solution of `U_s = (𝓛 + ε)U + 𝒢_U`,
> `q_i' = (λ_i + ε)q_i + 𝔉_i` with `𝔉_i = ψ_i(𝒢_U) + e[Σ q_{i'}ψ̇_i(φ_{i'}) + ψ̇_i(R)]`.
> Moreover `ψ̇_amp(φ_amp) = -γ_amp`, ...
> *Proof.* `q_i' = ψ_i(U_s) + eψ̇_i(U)`, `ψ_i(𝓛U) = λ_iq_i`, `U = Σq_{i'}φ_{i'} + R`; ...
> `ψ̇_i(φ_i) = -γ_i`.

> **Proposition `fimiv7:unstableODE`** (part). `ζ_j' = λ_jζ_j + ψ_j(H) + eψ̇_j(R̄)` and
> `ψ̇_j(R̄) = -γ_jζ_j + ψ_j(𝓛̇S_jR̄)`, from `ψ̇_j(𝓛 - λ_j) = λ̇_jψ_j - ψ_j𝓛̇`,
> `(𝓛 - λ_j)S_jR̄ = -(I - Π_j)R̄`, `ψ_j(S_jR̄) = 0` and `ψ̇_j(φ_j) = -γ_j`.

> **Lemma `fimiv7:projected`** (part). Since `Q² = Q`, `∂_sQ = (∂_sQ)Q + Q(∂_sQ)`, hence
> `Q(∂_sQ)Q = 0` and `(∂_sQ)Q = Π(∂_sQ)Q`.

## What is formalized

* `row_hasDerivAt`, `row_ode`: `d/ds ψ(s)(U(s)) = ψ'(U) + ψ(U')` and, along
  `U' = 𝓛U + εU + G` with `ψ𝓛 = λψ`, `q' = (λ + ε)q + ψ(G) + ψ'(U)` (the equation of
  `uc8:centralODE` and `(fimiv7:zetaODE)`; the paper's `ψ'` is `eψ̇`).
* `row_dot_column`: `ψ(s)(φ(s)) ≡ 1` gives `ψ'(φ) = -ψ(φ')`, i.e. `ψ̇_i(φ_i) = -γ_i`.
* `row_eigen_deriv`: differentiating `ψ(s)𝓛(s) = λ(s)ψ(s)` gives
  `ψ'(𝓛v - λv) = λ'ψ(v) - ψ(𝓛'v)`.
* `row_derivative_formula`: `(fimiv7:rowderivative)` `ψ̇(R) = -γψ(R) + ψ(𝓛̇SR)`.
* `idempotent_family_deriv`, `idempotent_deriv_algebra`: `Q² = Q` gives
  `Q' = Q'Q + QQ'`, `QQ'Q = 0` and `Q'Q = (1 - Q)Q'Q`.

The bounds in `uc8:centralODE` (`|γ_amp| ≤ N(a)μP`, ...) come from other results and are not
part of these statements; the variation-of-constants split `(fimiv7:split)` needs the semigroup
`e^{B_st}P_s^-` and is not formalized.
-/
import ThermoBlowup.BootstrapTools

open Real Set Filter Topology

namespace ThermoBlowup

section Rows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `d/ds ψ(s)(U(s)) = ψ'(s)(U(s)) + ψ(s)(U'(s))`. -/
theorem row_hasDerivAt {ψ : ℝ → E →L[ℝ] ℝ} {ψ' : E →L[ℝ] ℝ} {U : ℝ → E} {U' : E} {s : ℝ}
    (hψ : HasDerivAt ψ ψ' s) (hU : HasDerivAt U U' s) :
    HasDerivAt (fun t => ψ t (U t)) (ψ' (U s) + ψ s U') s :=
  hψ.clm_apply hU

/-- **The row equation** (`uc8:centralODE`, `(fimiv7:zetaODE)`). Along
`U' = 𝓛U + εU + G` with `ψ𝓛 = λψ` at time `s`:
`d/ds ψ(U) = (λ + ε)ψ(U) + ψ(G) + ψ'(U)`. -/
theorem row_ode {ψ : ℝ → E →L[ℝ] ℝ} {ψ' : E →L[ℝ] ℝ} {U : ℝ → E} {L : E →L[ℝ] E} {G : E}
    {lam ε s : ℝ} (hψ : HasDerivAt ψ ψ' s) (hU : HasDerivAt U (L (U s) + ε • U s + G) s)
    (heig : ∀ v, ψ s (L v) = lam * ψ s v) :
    HasDerivAt (fun t => ψ t (U t)) ((lam + ε) * ψ s (U s) + ψ s G + ψ' (U s)) s := by
  refine (hψ.clm_apply hU).congr_deriv ?_
  rw [map_add, map_add, map_smul, heig, smul_eq_mul]
  ring

/-- **`ψ̇(φ) = -γ`.** If `ψ(t)(φ(t)) = 1` for all `t`, then `ψ'(φ) = -ψ(φ')`. -/
theorem row_dot_column {ψ : ℝ → E →L[ℝ] ℝ} {ψ' : E →L[ℝ] ℝ} {φ : ℝ → E} {φ' : E} {s : ℝ}
    (hψ : HasDerivAt ψ ψ' s) (hφ : HasDerivAt φ φ' s) (hnorm : ∀ t, ψ t (φ t) = 1) :
    ψ' (φ s) = -(ψ s φ') := by
  have h := hψ.clm_apply hφ
  have h0 : HasDerivAt (fun t => ψ t (φ t)) 0 s := by
    have e : (fun t => ψ t (φ t)) = fun _ => (1 : ℝ) := funext hnorm
    rw [e]; exact hasDerivAt_const s 1
  have := h.unique h0
  linarith

/-- **The differentiated eigen-relation.** If `ψ(t)(𝓛(t)v) = λ(t)ψ(t)(v)` for all `t`, then
`ψ'(𝓛v - λv) = λ'ψ(v) - ψ(𝓛'v)` at `s`. -/
theorem row_eigen_deriv {ψ : ℝ → E →L[ℝ] ℝ} {ψ' : E →L[ℝ] ℝ} {L : ℝ → E →L[ℝ] E}
    {L' : E →L[ℝ] E} {lam : ℝ → ℝ} {lam' s : ℝ} (v : E) (hψ : HasDerivAt ψ ψ' s)
    (hL : HasDerivAt L L' s) (hlam : HasDerivAt lam lam' s)
    (heig : ∀ t, ψ t (L t v) = lam t * ψ t v) :
    ψ' (L s v - lam s • v) = lam' * ψ s v - ψ s (L' v) := by
  have hLv : HasDerivAt (fun t => L t v) (L' v) s := by
    have := hL.clm_apply (hasDerivAt_const s v)
    simpa using this
  have h1 := hψ.clm_apply hLv
  have hψv : HasDerivAt (fun t => ψ t v) (ψ' v) s := by
    have := hψ.clm_apply (hasDerivAt_const s v)
    simpa using this
  have h2 := hlam.mul hψv
  have e : (fun t => ψ t (L t v)) = fun t => lam t * ψ t v := funext heig
  rw [e] at h1
  have := h1.unique h2
  rw [map_sub, map_smul, smul_eq_mul]
  linarith

/-- **`(fimiv7:rowderivative)`.** If `ψ'(𝓛v - λv) = λ'ψ(v) - ψ(𝓛'v)` for all `v`, the reduced
resolvent satisfies `𝓛(SR) - λSR = -(R - ψ(R)φ)` and `ψ(SR) = 0`, and `ψ'(φ) = -γ`, then
`ψ'(R) = -γψ(R) + ψ(𝓛'SR)`. -/
theorem row_derivative_formula {ψ ψ' : E →L[ℝ] ℝ} {L L' S : E →L[ℝ] E} {φ R : E}
    {lam lam' γ : ℝ} (hdiff : ∀ v, ψ' (L v - lam • v) = lam' * ψ v - ψ (L' v))
    (hS : L (S R) - lam • S R = -(R - ψ R • φ)) (hSψ : ψ (S R) = 0) (hγ : ψ' φ = -γ) :
    ψ' R = -γ * ψ R + ψ (L' (S R)) := by
  have h := hdiff (S R)
  rw [hS, map_neg, map_sub, map_smul, hγ, hSψ, mul_zero, zero_sub, smul_eq_mul] at h
  linarith

end Rows

/-- **Idempotent families.** If `Q(t)² = Q(t)` for all `t`, then `Q' = Q'Q + QQ'` at `s`. -/
theorem idempotent_family_deriv {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {Q : ℝ → A}
    {Q' : A} {s : ℝ} (hQ : HasDerivAt Q Q' s) (hidem : ∀ t, Q t * Q t = Q t) :
    Q' * Q s + Q s * Q' = Q' := by
  have h : HasDerivAt (fun t => Q t * Q t) (Q' * Q s + Q s * Q') s := hQ.mul hQ
  have e : (fun t => Q t * Q t) = Q := funext hidem
  rw [e] at h
  exact h.unique hQ

/-- **`Q(∂Q)Q = 0` and `(∂Q)Q = Π(∂Q)Q`** for `Q² = Q`, `∂Q = (∂Q)Q + Q(∂Q)`, `Π = 1 - Q`. -/
theorem idempotent_deriv_algebra {A : Type*} [Ring A] {Q Q' : A} (hQ : Q * Q = Q)
    (hd : Q' * Q + Q * Q' = Q') : Q * Q' * Q = 0 ∧ Q' * Q = (1 - Q) * Q' * Q := by
  have h1 : Q * Q' * Q = Q * Q' * Q + Q * Q' * Q :=
    calc Q * Q' * Q = Q * (Q' * Q + Q * Q') * Q := by rw [hd]
      _ = Q * Q' * (Q * Q) + (Q * Q) * Q' * Q := by noncomm_ring
      _ = Q * Q' * Q + Q * Q' * Q := by rw [hQ]
  have h0 : Q * Q' * Q = 0 := by
    have : Q * Q' * Q + Q * Q' * Q = Q * Q' * Q + 0 := by rw [add_zero]; exact h1.symm
    exact add_left_cancel this
  refine ⟨h0, ?_⟩
  rw [sub_mul, sub_mul, one_mul, h0, sub_zero]

end ThermoBlowup
