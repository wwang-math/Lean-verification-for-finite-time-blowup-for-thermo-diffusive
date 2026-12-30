/-
# The hot side of the direct adjoint argument
# (`(directv4:eq:Wlow)`, Lemmas `directv4:lem:fuelhot` and `directv4:lem:hot`)

Setting of Section `directv4`: `ψ = (ψ_u, ψ_v)` is a left eigenrow, `ς = -ψ_u + Lψ_v`,
`V₁ = a(L-1)(aξ² - 1) + L(λ - μ)`, `W = V₁ + LE(1 - f)`, `ξ₊ = ξ(Z)`, `A₊ = |ς(ξ₊)|` and
`S_v = sup_{ξ ≥ ξ₋}(1+ξ)^{-1}|ψ_v(ξ)|`. On `ξ > 0`, `(directv4:eq:A1)` reads
`ψ_u'' + (L-2)aξψ_u' - V₁ψ_u + LEς = 0`, and `ς` solves `(directv4:eq:sigma)`:
`ς'' + (L-2)aξς' - Wς = F_ς`.

> For `ξ ≥ ξ₊`, `V₁ ≥ ½a²(L-1)ξ²`, `W ≥ ½(V₁ + LE)`, `W ≥ ¼a²(L-1)ξ²`,
> `W ≥ ½c_hP²(1+ξ)^{-2}`, and `W ≥ c_hP²` on `[ξ₊, 2]` (`(directv4:eq:Wlow)`). Indeed, for
> `ξ ≥ 1`, `V₁ ≥ a(L-1)(aξ² - 1) - L(a/16 + μ) ≥ ½a²(L-1)ξ²` once
> `(L-1)(a/2 - 1) ≥ L/16 + Lμ/a`.

> **Lemma `directv4:lem:fuelhot`.** For `ξ ≥ ξ₊`, `|ψ_u(ξ)| ≤ |ψ_u(ξ₊)| + 2LS_v(1+ξ)` and
> `|ς(ξ)| ≤ A₊ + 6LS_v(1+ξ)`.

> **Lemma `directv4:lem:hot`.** Let `K_h := 2 sup_{ξ ≥ ξ₊}|F_ς|/(W(1+ξ)⁵)`. If `c_fM ≥ 1`, then
> `K_h ≤ Ca²P^{-2}S_v + CaP^{-1-c_fM}A₊`, and, with `c₁ := √c_h/2`,
> `|ς(ξ)| ≤ A₊ + K_h(1+ξ)⁵` for `ξ ≥ ξ₊`, and
> `|ς(ξ)| ≤ A₊e^{-c₁P(ξ-ξ₊)} + (A₊ + 3⁵K_h)e^{-c₁P(2-ξ)} + K_h(1+ξ)⁵` for `ξ₊ ≤ ξ ≤ 2`.

## What is formalized

* `V1_lower`: the first bound of `(directv4:eq:Wlow)`.
* `gaussian_barrier_margin`: with the paper's `γ = c_L a`, `c_L = (L-1)/(32(1 + |L-2|))`, a
  coefficient `≥ ¼a²(L-1)ξ²` dominates `2γ + (4γ² + 2(L-2)aγ)ξ²` for `ξ ≥ 1`, `a ≥ ½`; so
  `e^{γξ²}` is a supersolution, as the proofs of both lemmas require.
* `fuelhot_bound` and `fuelhot_sigma`: Lemma `directv4:lem:fuelhot`, by the barrier
  `|ψ_u(ξ₊)| + 2LS_v(1+ξ) + εe^{γξ²}` and the half-line comparison principle
  `halfline_comparison` (which carries out `ε → 0`).
* `hot_sigma_bound`: the bound `(directv4:eq:hot1)`, with the barrier `A₊ + K(1+ξ)⁵ + εe^{γξ²}`,
  for any `K` with `|F_ς| ≤ (K/2)W(1+ξ)⁵` (that is, `K ≥ K_h`).
* `hot_sigma_interval`: the bound `(directv4:eq:hot2)`, by comparison on `[ξ₊, 2]` with
  `A₊e^{-c₁P(ξ-ξ₊)} + (A₊ + 3⁵K)e^{-c₁P(2-ξ)} + K(1+ξ)⁵`.

The coefficient bounds used by the barriers are hypotheses: `V₁ > 0`, `V₁(1+ξ) ≥ |L-2|aξ` and the
Gaussian margin for `V₁` (lemma `fuelhot`), `20 + 5|L-2|a ≤ W/2` and the Gaussian margin for `W`
(lemma `hot`), and `c₁²P² + 2|L-2|ac₁P ≤ W` on `[ξ₊, 2]` (for `c₁ = √c_h/2` this follows from
`W ≥ c_hP²` and large `P`). They follow from `(directv4:eq:Wlow)` for large `a` and `P`. The
qualitative linear growth of `ψ_u` and `ς` (from Lemma `directv4:tail-growth`) is a hypothesis.

Not formalized: the bound `(directv4:eq:K)` on `K_h`, which rests on Lemma
`directv4:lem:psiv-hot`.
-/
import ThermoBlowup.ElementaryTools

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### The coefficient bounds -/

/-- **`(directv4:eq:Wlow)`, first bound.** For `ξ ≥ 1` and `|λ| ≤ a/16`, if
`(L-1)(a/2 - 1) ≥ L/16 + Lμ/a`, then `V₁ = a(L-1)(aξ² - 1) + L(λ - μ) ≥ ½a²(L-1)ξ²`. -/
theorem V1_lower {a L lam μ ξ : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (hξ : 1 ≤ ξ)
    (hlam : |lam| ≤ a / 16) (hcond : L / 16 + L * μ / a ≤ (L - 1) * (a / 2 - 1)) :
    1 / 2 * a ^ 2 * (L - 1) * ξ ^ 2 ≤ a * (L - 1) * (a * ξ ^ 2 - 1) + L * (lam - μ) := by
  have hL0 : 0 ≤ L := by linarith
  have hlam' : -(a / 16) ≤ lam := by
    have := neg_abs_le lam
    linarith
  have h1 : L * (-(a / 16)) ≤ L * lam := mul_le_mul_of_nonneg_left hlam' hL0
  have hξ2 : 1 ≤ ξ ^ 2 := by nlinarith
  have h2 : a ^ 2 * (L - 1) * 1 ≤ a ^ 2 * (L - 1) * ξ ^ 2 :=
    mul_le_mul_of_nonneg_left hξ2 (mul_nonneg (sq_nonneg a) (by linarith))
  have h3 : a * (L / 16 + L * μ / a) ≤ a * ((L - 1) * (a / 2 - 1)) :=
    mul_le_mul_of_nonneg_left hcond ha.le
  have e : a * (L / 16 + L * μ / a) = a * L / 16 + L * μ * (a / a) := by ring
  rw [div_self ha.ne', mul_one] at e
  linarith

/-- **The Gaussian margin with the paper's constant.** With `c_L = (L-1)/(32(1 + |L-2|))` and
`γ = c_L a`: if `W' ≥ ¼a²(L-1)ξ²`, `ξ ≥ 1`, `a ≥ ½` and `L ≥ 1`, then
`2γ + (4γ² + 2(L-2)aγ)ξ² ≤ W'`. -/
theorem gaussian_barrier_margin {a L ξ W' : ℝ} (ha : 1 / 2 ≤ a) (hL : 1 ≤ L) (hξ : 1 ≤ ξ)
    (hW : 1 / 4 * a ^ 2 * (L - 1) * ξ ^ 2 ≤ W') :
    2 * ((L - 1) / (32 * (1 + |L - 2|)) * a) +
      (4 * ((L - 1) / (32 * (1 + |L - 2|)) * a) ^ 2 +
        2 * (L - 2) * a * ((L - 1) / (32 * (1 + |L - 2|)) * a)) * ξ ^ 2 ≤ W' := by
  set M := 1 + |L - 2| with hM
  have habs := abs_nonneg (L - 2)
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hL1 : 0 ≤ L - 1 := by linarith
  set cL := (L - 1) / (32 * M) with hcL
  have hcLM : cL * (32 * M) = L - 1 := div_mul_cancel₀ _ (by positivity)
  have hcL0 : 0 ≤ cL := by positivity
  have hLM : L - 1 ≤ M := by have := le_abs_self (L - 2); linarith
  -- `2(L-2)c_L ≤ (L-1)/16`
  have hA : 2 * (L - 2) * cL ≤ (L - 1) / 16 := by
    have h1 : (L - 2) * cL ≤ |L - 2| * cL := mul_le_mul_of_nonneg_right (le_abs_self _) hcL0
    have h2 : |L - 2| * cL ≤ M * cL := mul_le_mul_of_nonneg_right (by linarith) hcL0
    linarith
  -- `4c_L² ≤ (L-1)/256`
  have hB : 4 * cL ^ 2 ≤ (L - 1) / 256 := by
    have hM2 : L - 1 ≤ M ^ 2 := by nlinarith
    have h1 : (cL * (32 * M)) ^ 2 ≤ (L - 1) * M ^ 2 := by
      rw [hcLM]
      have := mul_le_mul_of_nonneg_left hM2 hL1
      nlinarith
    have h2 : 1024 * cL ^ 2 * M ^ 2 ≤ (L - 1) * M ^ 2 := by nlinarith
    have hMsq : 0 < M ^ 2 := by positivity
    have h3 : 1024 * cL ^ 2 ≤ L - 1 := le_of_mul_le_mul_right h2 hMsq
    linarith
  -- `2c_L ≤ (L-1)/16`
  have hC : 2 * cL ≤ (L - 1) / 16 := by
    have h1 : cL * 32 ≤ cL * (32 * M) := mul_le_mul_of_nonneg_left (by linarith) hcL0
    linarith
  have hξ2 : 1 ≤ ξ ^ 2 := by nlinarith
  have ha0 : 0 ≤ a := by linarith
  have hax : 1 / 2 ≤ a * ξ ^ 2 := by nlinarith
  have e : 2 * (cL * a) + (4 * (cL * a) ^ 2 + 2 * (L - 2) * a * (cL * a)) * ξ ^ 2 =
      2 * cL * a + a ^ 2 * ξ ^ 2 * (4 * cL ^ 2 + 2 * (L - 2) * cL) := by ring
  rw [e]
  have t1 : a ^ 2 * ξ ^ 2 * (4 * cL ^ 2 + 2 * (L - 2) * cL) ≤ a ^ 2 * ξ ^ 2 * ((L - 1) / 8) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t2 : 2 * cL * a ≤ (L - 1) / 16 * a := mul_le_mul_of_nonneg_right hC ha0
  have t3 : (L - 1) / 16 * a ≤ (L - 1) / 8 * (a * (a * ξ ^ 2)) := by
    have : a * (1 / 2) ≤ a * (a * ξ ^ 2) := mul_le_mul_of_nonneg_left hax ha0
    nlinarith
  nlinarith

/-! ### Lemma `directv4:lem:fuelhot` -/

/-- **Lemma `directv4:lem:fuelhot`, first bound.** On `[ξ₊, ∞)` let
`ψ_u'' + (L-2)aξψ_u' - (V₁ + LE)ψ_u = -L²Eψ_v` (equation `(directv4:eq:A1)` with
`ς = -ψ_u + Lψ_v`), with `E ≥ 0`, `V₁ > 0`, `V₁(1+ξ) ≥ |L-2|aξ`,
`V₁ ≥ 2γ + (4γ² + 2(L-2)aγ)ξ²` for some `γ > 0`, `|ψ_v| ≤ S_v(1+ξ)`, and `ψ_u` of linear growth.
Then `|ψ_u(ξ)| ≤ |ψ_u(ξ₊)| + 2LS_v(1+ξ)` for `ξ ≥ ξ₊`. -/
theorem fuelhot_bound {L a ξp γ Sv Cψ : ℝ} {ψu ψv E V₁ : ℝ → ℝ} {U : Set ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hξp : 0 ≤ ξp) (hγ : 0 < γ)
    (hU : IsOpen U) (hIU : Ici ξp ⊆ U)
    (hψ1 : ∀ x ∈ U, DifferentiableAt ℝ ψu x)
    (hψ2 : ∀ x ≥ ξp, DifferentiableAt ℝ (deriv ψu) x)
    (heq : ∀ x ≥ ξp, deriv (deriv ψu) x + (L - 2) * a * x * deriv ψu x -
      (V₁ x + L * E x) * ψu x = -(L ^ 2 * E x * ψv x))
    (hE : ∀ x ≥ ξp, 0 ≤ E x) (hVpos : ∀ x ≥ ξp, 0 < V₁ x)
    (hV1 : ∀ x ≥ ξp, |L - 2| * a * x ≤ V₁ x * (1 + x))
    (hV2 : ∀ x ≥ ξp, 2 * γ + (4 * γ ^ 2 + 2 * (L - 2) * a * γ) * x ^ 2 ≤ V₁ x)
    (hψv : ∀ x ≥ ξp, |ψv x| ≤ Sv * (1 + x))
    (hgrowth : ∀ x ≥ ξp, |ψu x| ≤ Cψ * (1 + x)) :
    ∀ x ≥ ξp, |ψu x| ≤ |ψu ξp| + 2 * L * Sv * (1 + x) := by
  have hSv : 0 ≤ Sv := by
    have h := hψv ξp le_rfl
    have hp : 0 < 1 + ξp := by linarith
    by_contra hneg
    push Not at hneg
    have : Sv * (1 + ξp) < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (ψv ξp)]
  set b : ℝ → ℝ := fun x => -((L - 2) * a * x) with hb
  set κ : ℝ → ℝ := fun x => V₁ x + L * E x with hκ
  set Ω : ℝ → ℝ := fun x => |ψu ξp| + 2 * L * Sv * (1 + x) with hΩ
  have hΩd : ∀ x, HasDerivAt Ω (2 * L * Sv) x := fun x =>
    ((((hasDerivAt_id' x).const_add 1).const_mul (2 * L * Sv)).const_add
      (|ψu ξp|)).congr_deriv (by ring)
  have hΩderiv : deriv Ω = fun _ => 2 * L * Sv := funext fun x => (hΩd x).deriv
  have hΩd2 : ∀ x, HasDerivAt (deriv Ω) 0 x := fun x => by
    rw [hΩderiv]
    exact hasDerivAt_const x _
  have hop : ∀ x ≥ ξp, odeOp 1 b κ ψu x = L ^ 2 * E x * ψv x := by
    intro x hx
    unfold odeOp
    simp only [hb, hκ]
    linear_combination (-1 : ℝ) * heq x hx
  refine halfline_comparison (d := 1) (b := b) (κ := κ) (y := ψu) (Ω := Ω) (Ω₂ := expSq γ)
    zero_le_one hU hIU hψ1 hψ2 (fun x _ => (hΩd x).differentiableAt)
    (fun x _ => (hΩd2 x).differentiableAt) (fun x _ => differentiable_expSq γ x)
    (fun x _ => (hasDerivAt_deriv_expSq γ x).differentiableAt)
    (fun x hx => add_pos_of_pos_of_nonneg (hVpos x hx) (mul_nonneg hL (hE x hx))) ?_ ?_
    (fun x _ => expSq_pos γ x) ?_ ?_
  · -- the supersolution inequality
    intro x hx
    have hx0 : 0 ≤ x := le_trans hξp hx
    rw [hop x hx]
    have hΩop : odeOp 1 b κ Ω x = -((L - 2) * a * x) * (2 * L * Sv) +
        (V₁ x + L * E x) * (|ψu ξp| + 2 * L * Sv * (1 + x)) := by
      unfold odeOp
      rw [(hΩd2 x).deriv, hΩderiv]
      simp only [hb, hκ, hΩ]
      ring
    rw [hΩop]
    have hEx := hE x hx
    have hVx := hVpos x hx
    have h1 : |L ^ 2 * E x * ψv x| ≤ L ^ 2 * E x * (Sv * (1 + x)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ L ^ 2 * E x)]
      exact mul_le_mul_of_nonneg_left (hψv x hx) (by positivity)
    have h2 : (L - 2) * (a * x) ≤ |L - 2| * (a * x) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg ha hx0)
    have h3 : 0 ≤ V₁ x * (1 + x) - (L - 2) * a * x := by
      have := hV1 x hx
      linarith
    have h4 : 0 ≤ (V₁ x + L * E x) * |ψu ξp| := by positivity
    have h5 : 0 ≤ 2 * L * Sv * (V₁ x * (1 + x) - (L - 2) * a * x) := by positivity
    have h6 : 0 ≤ L ^ 2 * E x * Sv * (1 + x) := by positivity
    linarith
  · -- the Gaussian supersolution
    intro x hx
    rw [odeOp_expSq]
    apply mul_nonneg (expSq_pos γ x).le
    simp only [hb, hκ]
    have h1 := hV2 x hx
    have h2 := mul_nonneg hL (hE x hx)
    linarith
  · show |ψu ξp| ≤ |ψu ξp| + 2 * L * Sv * (1 + ξp)
    have : 0 ≤ 2 * L * Sv * (1 + ξp) := by positivity
    linarith
  · intro ε hε
    filter_upwards [eventually_poly_lt_expSq (C := Cψ) (k₀ := 1) hγ hε,
      eventually_ge_atTop ξp] with x h1 hx
    rw [Real.rpow_one] at h1
    have hx0 : 0 ≤ x := le_trans hξp hx
    have hΩ0 : 0 ≤ Ω x := by
      show 0 ≤ |ψu ξp| + 2 * L * Sv * (1 + x)
      positivity
    have := hgrowth x hx
    linarith

/-- **Lemma `directv4:lem:fuelhot`, second bound.** Under the hypotheses of `fuelhot_bound` and
`ξ₊ ≤ 2`, `ς = -ψ_u + Lψ_v` satisfies `|ς(ξ)| ≤ |ς(ξ₊)| + 6LS_v(1+ξ)` for `ξ ≥ ξ₊`. -/
theorem fuelhot_sigma {L a ξp γ Sv Cψ : ℝ} {ψu ψv E V₁ : ℝ → ℝ} {U : Set ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hξp : 0 ≤ ξp) (hξp2 : ξp ≤ 2) (hγ : 0 < γ)
    (hU : IsOpen U) (hIU : Ici ξp ⊆ U)
    (hψ1 : ∀ x ∈ U, DifferentiableAt ℝ ψu x)
    (hψ2 : ∀ x ≥ ξp, DifferentiableAt ℝ (deriv ψu) x)
    (heq : ∀ x ≥ ξp, deriv (deriv ψu) x + (L - 2) * a * x * deriv ψu x -
      (V₁ x + L * E x) * ψu x = -(L ^ 2 * E x * ψv x))
    (hE : ∀ x ≥ ξp, 0 ≤ E x) (hVpos : ∀ x ≥ ξp, 0 < V₁ x)
    (hV1 : ∀ x ≥ ξp, |L - 2| * a * x ≤ V₁ x * (1 + x))
    (hV2 : ∀ x ≥ ξp, 2 * γ + (4 * γ ^ 2 + 2 * (L - 2) * a * γ) * x ^ 2 ≤ V₁ x)
    (hψv : ∀ x ≥ ξp, |ψv x| ≤ Sv * (1 + x))
    (hgrowth : ∀ x ≥ ξp, |ψu x| ≤ Cψ * (1 + x)) :
    ∀ x ≥ ξp, |-ψu x + L * ψv x| ≤ |-ψu ξp + L * ψv ξp| + 6 * L * Sv * (1 + x) := by
  have hbd := fuelhot_bound hL ha hξp hγ hU hIU hψ1 hψ2 heq hE hVpos hV1 hV2 hψv hgrowth
  have hSv : 0 ≤ Sv := by
    have h := hψv ξp le_rfl
    have hp : 0 < 1 + ξp := by linarith
    by_contra hneg
    push Not at hneg
    have : Sv * (1 + ξp) < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (ψv ξp)]
  intro x hx
  have hx0 : 0 ≤ x := le_trans hξp hx
  have h1 := hbd x hx
  have h4 : |ψu ξp| ≤ |-ψu ξp + L * ψv ξp| + L * |ψv ξp| := by
    have e : ψu ξp = -(-ψu ξp + L * ψv ξp) + L * ψv ξp := by ring
    calc |ψu ξp| = |-(-ψu ξp + L * ψv ξp) + L * ψv ξp| := by rw [← e]
      _ ≤ |-(-ψu ξp + L * ψv ξp)| + |L * ψv ξp| := abs_add_le _ _
      _ = |-ψu ξp + L * ψv ξp| + L * |ψv ξp| := by rw [abs_neg, abs_mul, abs_of_nonneg hL]
  have h5 : |-ψu x + L * ψv x| ≤ |ψu x| + L * |ψv x| := by
    calc |-ψu x + L * ψv x| ≤ |-ψu x| + |L * ψv x| := abs_add_le _ _
      _ = |ψu x| + L * |ψv x| := by rw [abs_neg, abs_mul, abs_of_nonneg hL]
  have p1 : L * |ψv x| ≤ L * (Sv * (1 + x)) := mul_le_mul_of_nonneg_left (hψv x hx) hL
  have p2 : L * |ψv ξp| ≤ L * (Sv * (1 + ξp)) := mul_le_mul_of_nonneg_left (hψv ξp le_rfl) hL
  have p3 : L * Sv * (1 + ξp) ≤ L * Sv * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hL hSv)
  have p4 : 0 ≤ L * Sv * x := by positivity
  linarith

/-! ### Lemma `directv4:lem:hot` -/

lemma hasDerivAt_one_add_pow5 (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ 5) (5 * (1 + x) ^ 4) x :=
  (((hasDerivAt_id' x).const_add 1).pow 5).congr_deriv (by norm_num)

lemma hasDerivAt_one_add_pow4 (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ 4) (4 * (1 + x) ^ 3) x :=
  (((hasDerivAt_id' x).const_add 1).pow 4).congr_deriv (by norm_num)

/-- The quintic barrier: `-20(1+x)³ - 5(L-2)ax(1+x)⁴ + W(1+x)⁵ ≥ ½W(1+x)⁵` when
`20 + 5|L-2|a ≤ W/2`, `a, x ≥ 0`. -/
lemma quintic_margin {L a x W : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hW : 20 + 5 * |L - 2| * a ≤ W / 2) :
    W / 2 * (1 + x) ^ 5 ≤
      -(5 * (4 * (1 + x) ^ 3)) + -((L - 2) * a * x) * (5 * (1 + x) ^ 4) + W * (1 + x) ^ 5 := by
  have hp : 0 ≤ (1 + x) ^ 3 := by positivity
  have q1 : (L - 2) * (a * x * (1 + x)) ≤ |L - 2| * (a * (1 + x) ^ 2) := by
    have h1 : (L - 2) * (a * x * (1 + x)) ≤ |L - 2| * (a * x * (1 + x)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h2 : a * x * (1 + x) ≤ a * (1 + x) ^ 2 := by
      have : x * (1 + x) ≤ (1 + x) ^ 2 := by nlinarith
      nlinarith
    have h3 : |L - 2| * (a * x * (1 + x)) ≤ |L - 2| * (a * (1 + x) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  have q2 : 1 ≤ (1 + x) ^ 2 := by nlinarith
  have q3 : (20 + 5 * |L - 2| * a) * (1 + x) ^ 2 ≤ W / 2 * (1 + x) ^ 2 :=
    mul_le_mul_of_nonneg_right hW (by positivity)
  have hbr : 0 ≤ -20 - 5 * ((L - 2) * (a * x * (1 + x))) + W / 2 * (1 + x) ^ 2 := by nlinarith
  have key := mul_nonneg hp hbr
  nlinarith

/-- **Lemma `directv4:lem:hot`, `(directv4:eq:hot1)`.** On `[ξ₊, ∞)` let
`ς'' + (L-2)aξς' - Wς = F_ς` with `20 + 5|L-2|a ≤ W/2`, `W ≥ 2γ + (4γ² + 2(L-2)aγ)ξ²` for some
`γ > 0`, `|F_ς| ≤ (K/2)W(1+ξ)⁵` (that is, `K ≥ K_h`) and `ς` of linear growth. Then
`|ς(ξ)| ≤ |ς(ξ₊)| + K(1+ξ)⁵` for `ξ ≥ ξ₊`. -/
theorem hot_sigma_bound {L a ξp γ K Cς : ℝ} {ς W Fς : ℝ → ℝ} {U : Set ℝ}
    (ha : 0 ≤ a) (hξp : 0 ≤ ξp) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hU : IsOpen U) (hIU : Ici ξp ⊆ U)
    (hς1 : ∀ x ∈ U, DifferentiableAt ℝ ς x) (hς2 : ∀ x ≥ ξp, DifferentiableAt ℝ (deriv ς) x)
    (heq : ∀ x ≥ ξp, deriv (deriv ς) x + (L - 2) * a * x * deriv ς x - W x * ς x = Fς x)
    (hW5 : ∀ x ≥ ξp, 20 + 5 * |L - 2| * a ≤ W x / 2)
    (hWg : ∀ x ≥ ξp, 2 * γ + (4 * γ ^ 2 + 2 * (L - 2) * a * γ) * x ^ 2 ≤ W x)
    (hF : ∀ x ≥ ξp, |Fς x| ≤ K / 2 * W x * (1 + x) ^ 5)
    (hgrowth : ∀ x ≥ ξp, |ς x| ≤ Cς * (1 + x)) :
    ∀ x ≥ ξp, |ς x| ≤ |ς ξp| + K * (1 + x) ^ 5 := by
  set b : ℝ → ℝ := fun x => -((L - 2) * a * x) with hb
  set Ω : ℝ → ℝ := fun x => |ς ξp| + K * (1 + x) ^ 5 with hΩ
  have hΩd : ∀ x, HasDerivAt Ω (K * (5 * (1 + x) ^ 4)) x := fun x =>
    ((hasDerivAt_one_add_pow5 x).const_mul K).const_add _
  have hΩderiv : deriv Ω = fun x => K * (5 * (1 + x) ^ 4) := funext fun x => (hΩd x).deriv
  have hΩd2 : ∀ x, HasDerivAt (deriv Ω) (K * (5 * (4 * (1 + x) ^ 3))) x := by
    intro x
    rw [hΩderiv]
    exact ((hasDerivAt_one_add_pow4 x).const_mul 5).const_mul K
  have hWpos : ∀ x ≥ ξp, 0 < W x := fun x hx => by
    have h1 := hW5 x hx
    have h2 : 0 ≤ 5 * |L - 2| * a := by positivity
    linarith
  have hop : ∀ x ≥ ξp, odeOp 1 b W ς x = -Fς x := by
    intro x hx
    unfold odeOp
    simp only [hb]
    linear_combination (-1 : ℝ) * heq x hx
  refine halfline_comparison (d := 1) (b := b) (κ := W) (y := ς) (Ω := Ω) (Ω₂ := expSq γ)
    zero_le_one hU hIU hς1 hς2 (fun x _ => (hΩd x).differentiableAt)
    (fun x _ => (hΩd2 x).differentiableAt) (fun x _ => differentiable_expSq γ x)
    (fun x _ => (hasDerivAt_deriv_expSq γ x).differentiableAt) hWpos ?_ ?_
    (fun x _ => expSq_pos γ x) ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := le_trans hξp hx
    rw [hop x hx, abs_neg]
    have hΩop : odeOp 1 b W Ω x = K * (-(5 * (4 * (1 + x) ^ 3)) +
        -((L - 2) * a * x) * (5 * (1 + x) ^ 4) + W x * (1 + x) ^ 5) + W x * |ς ξp| := by
      unfold odeOp
      rw [(hΩd2 x).deriv, hΩderiv]
      simp only [hb, hΩ]
      ring
    rw [hΩop]
    have hm := mul_le_mul_of_nonneg_left (quintic_margin ha hx0 (hW5 x hx)) hK
    have hA : 0 ≤ W x * |ς ξp| := mul_nonneg (hWpos x hx).le (abs_nonneg _)
    have hFx := hF x hx
    have e : K * (W x / 2 * (1 + x) ^ 5) = K / 2 * W x * (1 + x) ^ 5 := by ring
    linarith
  · intro x hx
    rw [odeOp_expSq]
    apply mul_nonneg (expSq_pos γ x).le
    simp only [hb]
    have h1 := hWg x hx
    linarith
  · show |ς ξp| ≤ |ς ξp| + K * (1 + ξp) ^ 5
    have : 0 ≤ K * (1 + ξp) ^ 5 := by positivity
    linarith
  · intro ε hε
    filter_upwards [eventually_poly_lt_expSq (C := Cς) (k₀ := 1) hγ hε,
      eventually_ge_atTop ξp] with x h1 hx
    rw [Real.rpow_one] at h1
    have hx0 : 0 ≤ x := le_trans hξp hx
    have hΩ0 : 0 ≤ Ω x := by
      show 0 ≤ |ς ξp| + K * (1 + x) ^ 5
      positivity
    have := hgrowth x hx
    linarith

lemma hasDerivAt_expAff (k x₀ x : ℝ) :
    HasDerivAt (fun x => exp (k * (x - x₀))) (k * exp (k * (x - x₀))) x :=
  ((((hasDerivAt_id' x).sub_const x₀).const_mul k).exp).congr_deriv (by ring)

/-- **Lemma `directv4:lem:hot`, `(directv4:eq:hot2)`.** On `[ξ₊, 2]` let
`ς'' + (L-2)aξς' - Wς = F_ς` with `20 + 5|L-2|a ≤ W/2`, `c₁²P² + 2|L-2|ac₁P ≤ W` and
`|F_ς| ≤ (K/2)W(1+ξ)⁵`, and let `|ς(2)| ≤ |ς(ξ₊)| + 3⁵K` (from `(directv4:eq:hot1)`). Then
`|ς(ξ)| ≤ A₊e^{-c₁P(ξ-ξ₊)} + (A₊ + 3⁵K)e^{-c₁P(2-ξ)} + K(1+ξ)⁵`, `A₊ = |ς(ξ₊)|`. -/
theorem hot_sigma_interval {L a ξp c₁ P K : ℝ} {ς W Fς : ℝ → ℝ} {U : Set ℝ}
    (ha : 0 ≤ a) (hξp : 0 ≤ ξp) (hc₁ : 0 ≤ c₁) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hU : IsOpen U) (hIU : Icc ξp 2 ⊆ U)
    (hς1 : ∀ x ∈ U, DifferentiableAt ℝ ς x)
    (hς2 : ∀ x ∈ Ioo ξp 2, DifferentiableAt ℝ (deriv ς) x)
    (heq : ∀ x ∈ Ioo ξp 2,
      deriv (deriv ς) x + (L - 2) * a * x * deriv ς x - W x * ς x = Fς x)
    (hW5 : ∀ x ∈ Ioo ξp 2, 20 + 5 * |L - 2| * a ≤ W x / 2)
    (hWc : ∀ x ∈ Ioo ξp 2, c₁ ^ 2 * P ^ 2 + 2 * |L - 2| * a * c₁ * P ≤ W x)
    (hF : ∀ x ∈ Ioo ξp 2, |Fς x| ≤ K / 2 * W x * (1 + x) ^ 5)
    (hend : |ς 2| ≤ |ς ξp| + 3 ^ 5 * K) :
    ∀ x ∈ Icc ξp 2, |ς x| ≤ |ς ξp| * exp (-(c₁ * P) * (x - ξp)) +
      (|ς ξp| + 3 ^ 5 * K) * exp (c₁ * P * (x - 2)) + K * (1 + x) ^ 5 := by
  set A := |ς ξp| with hAdef
  set B := A + 3 ^ 5 * K with hBdef
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := by positivity
  set b : ℝ → ℝ := fun x => -((L - 2) * a * x) with hb
  set Ω : ℝ → ℝ := fun x => A * exp (-(c₁ * P) * (x - ξp)) + B * exp (c₁ * P * (x - 2)) +
    K * (1 + x) ^ 5 with hΩ
  have hΩd : ∀ x, HasDerivAt Ω (A * (-(c₁ * P) * exp (-(c₁ * P) * (x - ξp))) +
      B * (c₁ * P * exp (c₁ * P * (x - 2))) + K * (5 * (1 + x) ^ 4)) x := fun x =>
    (((hasDerivAt_expAff _ ξp x).const_mul A).add ((hasDerivAt_expAff _ 2 x).const_mul B)).add
      ((hasDerivAt_one_add_pow5 x).const_mul K)
  have hΩderiv : deriv Ω = fun x => A * (-(c₁ * P) * exp (-(c₁ * P) * (x - ξp))) +
      B * (c₁ * P * exp (c₁ * P * (x - 2))) + K * (5 * (1 + x) ^ 4) :=
    funext fun x => (hΩd x).deriv
  have hΩd2 : ∀ x, HasDerivAt (deriv Ω)
      (A * (-(c₁ * P) * (-(c₁ * P) * exp (-(c₁ * P) * (x - ξp)))) +
        B * (c₁ * P * (c₁ * P * exp (c₁ * P * (x - 2)))) + K * (5 * (4 * (1 + x) ^ 3))) x := by
    intro x
    rw [hΩderiv]
    exact ((((hasDerivAt_expAff _ ξp x).const_mul (-(c₁ * P))).const_mul A).add
      (((hasDerivAt_expAff _ 2 x).const_mul (c₁ * P)).const_mul B)).add
      (((hasDerivAt_one_add_pow4 x).const_mul 5).const_mul K)
  have hWpos : ∀ x ∈ Ioo ξp 2, 0 < W x := fun x hx => by
    have h1 := hW5 x hx
    have h2 : 0 ≤ 5 * |L - 2| * a := by positivity
    linarith
  have hcmp := interval_comparison (d := 1) (b := b) (κ := W) (y := ς) (Ω := Ω) zero_le_one hU
    hIU hς1 hς2 (fun x _ => (hΩd x).differentiableAt) (fun x _ => (hΩd2 x).differentiableAt)
    hWpos ?_ ?_ ?_
  · intro x hx
    exact hcmp x hx
  · intro x hx
    have hx0 : 0 ≤ x := le_trans hξp hx.1.le
    have hx2 : x ≤ 2 := hx.2.le
    have hop : odeOp 1 b W ς x = -Fς x := by
      unfold odeOp
      simp only [hb]
      linear_combination (-1 : ℝ) * heq x hx
    rw [hop, abs_neg]
    set e₁ := exp (-(c₁ * P) * (x - ξp)) with he₁
    set e₂ := exp (c₁ * P * (x - 2)) with he₂
    have hΩop : odeOp 1 b W Ω x =
        A * e₁ * (W x - (c₁ * P) ^ 2 + (L - 2) * a * x * (c₁ * P)) +
        B * e₂ * (W x - (c₁ * P) ^ 2 - (L - 2) * a * x * (c₁ * P)) +
        K * (-(5 * (4 * (1 + x) ^ 3)) + -((L - 2) * a * x) * (5 * (1 + x) ^ 4) +
          W x * (1 + x) ^ 5) := by
      unfold odeOp
      rw [(hΩd2 x).deriv, hΩderiv]
      simp only [hb, hΩ]
      ring
    rw [hΩop]
    have hm : |(L - 2) * a * x * (c₁ * P)| ≤ 2 * |L - 2| * a * c₁ * P := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hx0,
        abs_of_nonneg (mul_nonneg hc₁ hP)]
      have h1 : |L - 2| * a * (c₁ * P) * x ≤ |L - 2| * a * (c₁ * P) * 2 :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      linarith
    have hm' := abs_le.mp hm
    have hWc' := hWc x hx
    have hbr1 : 0 ≤ W x - (c₁ * P) ^ 2 + (L - 2) * a * x * (c₁ * P) := by nlinarith
    have hbr2 : 0 ≤ W x - (c₁ * P) ^ 2 - (L - 2) * a * x * (c₁ * P) := by nlinarith
    have t1 : 0 ≤ A * e₁ * (W x - (c₁ * P) ^ 2 + (L - 2) * a * x * (c₁ * P)) :=
      mul_nonneg (mul_nonneg hA0 (exp_pos _).le) hbr1
    have t2 : 0 ≤ B * e₂ * (W x - (c₁ * P) ^ 2 - (L - 2) * a * x * (c₁ * P)) :=
      mul_nonneg (mul_nonneg hB0 (exp_pos _).le) hbr2
    have t3 := mul_le_mul_of_nonneg_left (quintic_margin (W := W x) ha hx0 (hW5 x hx)) hK
    have hFx := hF x hx
    have e : K * (W x / 2 * (1 + x) ^ 5) = K / 2 * W x * (1 + x) ^ 5 := by ring
    linarith
  · show |ς ξp| ≤ A * exp (-(c₁ * P) * (ξp - ξp)) + B * exp (c₁ * P * (ξp - 2)) +
      K * (1 + ξp) ^ 5
    rw [sub_self, mul_zero, exp_zero, mul_one]
    have h1 : 0 ≤ B * exp (c₁ * P * (ξp - 2)) := mul_nonneg hB0 (exp_pos _).le
    have h2 : 0 ≤ K * (1 + ξp) ^ 5 := by positivity
    linarith
  · show |ς 2| ≤ A * exp (-(c₁ * P) * (2 - ξp)) + B * exp (c₁ * P * (2 - 2)) + K * (1 + 2) ^ 5
    rw [sub_self, mul_zero, exp_zero, mul_one]
    have h1 : 0 ≤ A * exp (-(c₁ * P) * (2 - ξp)) := mul_nonneg hA0 (exp_pos _).le
    have h2 : 0 ≤ K * (1 + 2 : ℝ) ^ 5 := by positivity
    linarith

end ThermoBlowup
