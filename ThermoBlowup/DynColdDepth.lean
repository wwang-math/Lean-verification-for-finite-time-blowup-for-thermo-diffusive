/-
# The cold depth theorem along a chart trajectory of the physical solution

Theorem `coldtrajv5:depth` of the paper assumes "the gauge `coldtrajv5:gauge`, the raw equations,
even classical regularity, and the fuel cap".  The family theorem
`coldtrajv5_depth_family_even` (`ColdDepthFamily.lean`) is stated for functions `u, v` that solve
the raw `v`-equation.  This file connects it to the chart of the dynamic statement layer
(`DynStmt1`–`6.lean`): if `(F, T)` is an even nonnegative classical solution and `y` is a chart
trajectory of it (the chart equations for `β`, `K`, `τ` hold and `h` is differentiable), then
the raw perturbation `rawZv` of the chart satisfies the raw equation, and the depth theorem
follows for it.

* `ChartCtx` — the standing context: the solution and the chart equations;
* `raw_equations_full`, `raw_equations`, `raw_v_equation` — the raw equations for `rawZu`, `rawZv` (Lemma `coldtrajv5:raw`
  in the chart);
* `rawZv_continuousOn` — joint continuity of `rawZv` on `[s₀, s₁] × [−1, 1]`;
* `coldtrajv5_depth_chart` — Theorem `coldtrajv5:depth` for the chart of the physical solution.
-/
import ThermoBlowup.DynStmt6
import ThermoBlowup.ColdDepthFamily

open Real Set Filter Topology
open ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### Positive polynomials against monomials -/

lemma posPoly_eval_le (p : PosPoly) {a : ℝ} (ha : 1 ≤ a) :
    p.eval a ≤ (∑ k ∈ Finset.range (p.deg + 1), p.coeff k) * a ^ p.deg := by
  unfold PosPoly.eval
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hk') (p.nonneg k)

lemma posPoly_sum_nonneg (p : PosPoly) : 0 ≤ ∑ k ∈ Finset.range (p.deg + 1), p.coeff k :=
  Finset.sum_nonneg fun k _ => p.nonneg k

lemma exists_posPoly_ge (C : ℝ) (D : ℕ) :
    ∃ N : PosPoly, ∀ a : ℝ, 0 ≤ a → C * a ^ D ≤ N.eval a := by
  refine ⟨PosPoly.oneAddPow (max C 1) (lt_of_lt_of_le one_pos (le_max_right _ _)) D,
    fun a ha => ?_⟩
  rw [PosPoly.eval_oneAddPow]
  have h1 : a ^ D ≤ (1 + a) ^ D := pow_le_pow_left₀ ha (by linarith) D
  have h0 : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  calc C * a ^ D ≤ max C 1 * a ^ D :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ha D)
    _ ≤ max C 1 * (1 + a) ^ D := mul_le_mul_of_nonneg_left h1 h0

/-! ### The chart scalars -/

/-- `Θ = (β/(ρK))^{1/(ρ−1)}` is positive, `q = β/K = ρΘ^{ρ−1}` and `Θ^ρ = B`. -/
lemma theta_facts {ρ : ℕ} (hρ : 2 ≤ ρ) {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) :
    0 < (β / ((ρ : ℝ) * K)) ^ (1 / ((ρ : ℝ) - 1)) ∧
    β / K = (ρ : ℝ) * ((β / ((ρ : ℝ) * K)) ^ (1 / ((ρ : ℝ) - 1))) ^ ((ρ : ℝ) - 1) ∧
    ((β / ((ρ : ℝ) * K)) ^ (1 / ((ρ : ℝ) - 1))) ^ (ρ : ℝ) = chartB ρ β K := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ1 : (ρ : ℝ) - 1 ≠ 0 := by linarith
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hx : 0 < β / ((ρ : ℝ) * K) := by positivity
  refine ⟨Real.rpow_pos_of_pos hx _, ?_, ?_⟩
  · rw [← Real.rpow_mul hx.le, one_div_mul_cancel hρ1, Real.rpow_one]
    field_simp
  · unfold chartB pExp
    rw [← Real.rpow_mul hx.le]
    congr 1
    field_simp

/-- The chart calculus at an interior time: `q_s = εq`, `λ_s = −a_eff λ` with
`a_eff = a + c`, `c = 2ab − h_s`, and differentiability of `Θ` and `𝒲`. -/
lemma chart_derivs {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) (y : ChartTraj) {s hs : ℝ}
    (hβ1 : 1 < y.β s) (hK0 : 0 < y.K s)
    (hB : 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s))
    (hdβ : HasDerivAt y.β ((y.state s).phiBeta ν ρ) s)
    (hdK : HasDerivAt y.K ((y.state s).phiK ν) s)
    (hdh : HasDerivAt y.h hs s) :
    HasDerivAt (fun σ => y.β σ / y.K σ) ((y.state s).eps ν ρ * (y.β s / y.K s)) s ∧
    HasDerivAt (fun σ => Real.exp ((calW (y.β σ) - chartB ρ (y.β σ) (y.K σ)) / 2 + y.h σ))
      (-((refA ν (y.β s) + (2 * refA ν (y.β s) * (y.state s).b - hs)) *
        Real.exp ((calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s))) s ∧
    (∃ Θs, HasDerivAt (fun σ => (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1))) Θs s) ∧
    (∃ Ws, HasDerivAt (fun σ => calW (y.β σ)) Ws s) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hβ0 : 0 < y.β s := by linarith
  set e := (y.state s).speedE ν ρ with he
  set A := Real.exp (2 * y.h s) with hA
  set μ := refMu ν (y.β s) with hμ
  set a := refA ν (y.β s) with ha
  set B := chartB ρ (y.β s) (y.K s) with hBdef
  have hdβ' : HasDerivAt y.β (y.β s * e) s := hdβ
  have hdK' : HasDerivAt y.K (-(A * μ * y.K s)) s := hdK
  -- `q = β/K`
  have hq : HasDerivAt (fun σ => y.β σ / y.K σ) ((e + A * μ) * (y.β s / y.K s)) s := by
    have h := hdβ'.div hdK' hK0.ne'
    convert h using 1
    field_simp
    ring
  -- `x = β/(ρK)`
  have hx0 : 0 < y.β s / ((ρ : ℝ) * y.K s) := by positivity
  have hx : HasDerivAt (fun σ => y.β σ / ((ρ : ℝ) * y.K σ))
      ((e + A * μ) * (y.β s / ((ρ : ℝ) * y.K s))) s := by
    have h := hdβ'.div (hdK'.const_mul (ρ : ℝ)) (by positivity : (ρ : ℝ) * y.K s ≠ 0)
    convert h using 1
    field_simp
    ring
  -- `Θ`
  have hΘ := hx.rpow_const (p := 1 / ((ρ : ℝ) - 1)) (Or.inl hx0.ne')
  -- `B = x^p`
  have hBd : HasDerivAt (fun σ => chartB ρ (y.β σ) (y.K σ)) (pExp ρ * B * (e + A * μ)) s := by
    have h := hx.rpow_const (p := pExp ρ) (Or.inl hx0.ne')
    have hfun : (fun σ => chartB ρ (y.β σ) (y.K σ)) =
        fun σ => (y.β σ / ((ρ : ℝ) * y.K σ)) ^ pExp ρ := rfl
    rw [hfun]
    convert h using 1
    have hpow : (y.β s / ((ρ : ℝ) * y.K s)) ^ (pExp ρ - 1) =
        (y.β s / ((ρ : ℝ) * y.K s)) ^ pExp ρ / (y.β s / ((ρ : ℝ) * y.K s)) :=
      Real.rpow_sub_one hx0.ne' _
    rw [hpow, hBdef]
    unfold chartB
    field_simp
  -- `𝒲`
  have hW : HasDerivAt (fun σ => calW (y.β σ)) (calWdot (y.β s) * e) s := by
    have h := hasDerivAt_calW hdβ' hβ1
    convert h using 1
    field_simp
  -- the speed identity `e (pB − 𝒲̇) = A (2a − pBμ)`
  have hWd := calWdot_pos hβ1
  have hD : pExp ρ * B - calWdot (y.β s) ≠ 0 := by
    have : 0 < pExp ρ * B - calWdot (y.β s) := by linarith
    exact this.ne'
  have hspeed : e * (pExp ρ * B - calWdot (y.β s)) = A * (2 * a - pExp ρ * B * μ) := by
    have he' : e = chartSpeed A a (pExp ρ * B) μ (calWdot (y.β s)) := rfl
    rw [he']
    unfold chartSpeed
    field_simp
  have hbA : 1 + 2 * (y.state s).b = A := by
    show 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2) = A
    rw [hA]; ring
  refine ⟨?_, ?_, ⟨_, hΘ⟩, ⟨_, hW⟩⟩
  · have heps : (y.state s).eps ν ρ = e + A * μ := rfl
    rw [heps]
    exact hq
  · have h : HasDerivAt
        (fun σ => Real.exp ((calW (y.β σ) - chartB ρ (y.β σ) (y.K σ)) / 2 + y.h σ))
        (Real.exp ((calW (y.β s) - B) / 2 + y.h s) *
          ((calWdot (y.β s) * e - pExp ρ * B * (e + A * μ)) / 2 + hs)) s :=
      (((hW.sub hBd).div_const 2).add hdh).exp
    have key : (calWdot (y.β s) * e - pExp ρ * B * (e + A * μ)) / 2 + hs =
        -(a + (2 * a * (y.state s).b - hs)) := by
      have h2 : calWdot (y.β s) * e - pExp ρ * B * (e + A * μ) = -(2 * a * A) := by
        linear_combination -hspeed
      rw [h2, ← hbA]
      ring
    rw [key] at h
    convert h using 1
    ring

/-! ### The standing context -/

/-- **The standing context of the dynamic part**: `(F, T)` is an even nonnegative classical
solution of the physical system on `[0, τ_max)`, and `y` is a chart trajectory of it on
`[s₀, s₁]` — the chart equations `β_s = βe`, `K_s = −AμK`, `τ_s = λ²` hold in the interior,
`h` is differentiable there, and the chart functions are continuous up to the end points. -/
structure ChartCtx (ν : ℝ) (ρ : ℕ) (F₀ T₀ : ℝ → ℝ) (τmax : ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ s₁ : ℝ) : Prop where
  sol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τmax F T
  even_F : ∀ τ ∈ Ico 0 τmax, ∀ X, F τ (-X) = F τ X
  even_T : ∀ τ ∈ Ico 0 τmax, ∀ X, T τ (-X) = T τ X
  nonneg_T : ∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ T τ X
  τ_mem : ∀ s ∈ Icc s₀ s₁, y.τ s ∈ Ico 0 τmax
  cont_β : ContinuousOn y.β (Icc s₀ s₁)
  cont_K : ContinuousOn y.K (Icc s₀ s₁)
  cont_h : ContinuousOn y.h (Icc s₀ s₁)
  cont_τ : ContinuousOn y.τ (Icc s₀ s₁)
  dβ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt y.β ((y.state s).phiBeta ν ρ) s
  dK : ∀ s ∈ Ioo s₀ s₁, HasDerivAt y.K ((y.state s).phiK ν) s
  dτ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt y.τ ((y.state s).phiTau ρ) s
  dh : ∀ s ∈ Ioo s₀ s₁, DifferentiableAt ℝ y.h s

/-! ### The reference profile of the statement layer -/

lemma profW_eq (ν β : ℝ) : profW ν β = refW canonK canonK' ν β := rfl

lemma profF_eq (ν β : ℝ) : Dyn.profF ν β = refF canonK canonK' ν β := rfl

lemma range_refW (ν β : ℝ) :
    Set.range (refW canonK canonK' ν β) = profW ν β '' Ici 0 := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨|x|, abs_nonneg x, by
      show asmW canonK canonK' β ν (mZero canonK canonK' β ν) |(|x|)| = _
      rw [abs_abs]; rfl⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩

lemma refDepth_eq (ν β x : ℝ) :
    refDepth ν β x = refWmax canonK canonK' ν β - refW canonK canonK' ν β x := by
  unfold refDepth refWmax
  rw [range_refW]
  rfl

/-- `f + u = (q/L)F(τ, λx)`: the full scaled fuel. -/
lemma fullFuel_eq (ν : ℝ) (ρ : ℕ) (F : ℝ → ℝ → ℝ) (y : ChartTraj) (s x : ℝ) :
    refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x =
      (y.state s).fullFuel ν ρ F x := by
  show refF canonK canonK' ν (y.β s) x +
      ((y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x) - Dyn.profF ν (y.β s) x) =
    (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x)
  rw [profF_eq]; ring

/-! ### The raw equations along the chart -/

/-- **Lemma `coldtrajv5:raw` for the chart of the statement layer.** Along a chart trajectory of an
even nonnegative classical solution, at every interior time and every `x`, the raw perturbations
`u = rawZu = (q/L)F(τ, λx) − f` and `v = rawZv = q(T(τ, λx) − Θ) − w₀ + 𝒲 + 2h` satisfy

* `u_s = (A_{ν,a_eff} + ε)u + e(f − ḟ) + 2μbf + cF_{a,u} − 𝔑`,
* `v_s = (A_{1,a_eff} + ε)v + cF_{a,v} + εy_h − eẇ₀ + L𝔑`,
* `Φ_s = A_{ν,a_eff}Φ + (ε − Ee^{v + Q_B(y_h + v)})Φ` for the full fuel `Φ = f + u = (q/L)F(τ, λx)`,

with `A_{κ,α}g = κg'' − αxg'`, `a_eff = a + c`, `ε = e + Aμ`, `ġ = β∂_βg` and
`𝔑 = E{(f + u)e^{v + Q_B(y_h + v)} − f}`. -/
theorem raw_equations_full {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s → 0 < y.K s → 0 < y.τ s →
      2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) →
      ∀ x : ℝ,
      (∃ Φx : ℝ → ℝ, ∃ Φxx : ℝ,
        (∀ᶠ z in 𝓝 x, HasDerivAt (fun z => (y.state s).fullFuel ν ρ F z) (Φx z) z) ∧
        HasDerivAt Φx Φxx x ∧
        HasDerivAt (fun σ => (y.state σ).fullFuel ν ρ F x)
          (ν * Φxx - (refA ν (y.β s) + y.cVel ν s) * x * Φx x +
            ((y.state s).eps ν ρ - Real.exp (refW canonK canonK' ν (y.β s) x) *
              rawExp ρ (chartB ρ (y.β s) (y.K s))
                (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
                ((y.state s).rawZv ν ρ T x)) *
              (y.state s).fullFuel ν ρ F x) s) ∧
      (∃ ux : ℝ → ℝ, ∃ uxx : ℝ,
        (∀ᶠ z in 𝓝 x, HasDerivAt (fun z => (y.state s).rawZu ν ρ F z) (ux z) z) ∧
        HasDerivAt ux uxx x ∧
        HasDerivAt (fun σ => (y.state σ).rawZu ν ρ F x)
          (ν * uxx - (refA ν (y.β s) + y.cVel ν s) * x * ux x +
            (y.state s).eps ν ρ * (y.state s).rawZu ν ρ F x +
            (y.state s).speedE ν ρ * (refF canonK canonK' ν (y.β s) x -
              y.β s * deriv (fun β' => refF canonK canonK' ν β' x) (y.β s)) +
            2 * refMu ν (y.β s) * (y.state s).b * refF canonK canonK' ν (y.β s) x +
            y.cVel ν s * (-(x * refF' canonK canonK' ν (y.β s) x)) -
            Real.exp (refW canonK canonK' ν (y.β s) x) *
              ((refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
                rawExp ρ (chartB ρ (y.β s) (y.K s))
                  (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
                  ((y.state s).rawZv ν ρ T x) -
                refF canonK canonK' ν (y.β s) x)) s) ∧
      (∃ vx : ℝ → ℝ, ∃ vxx : ℝ,
        (∀ᶠ z in 𝓝 x, HasDerivAt (fun z => (y.state s).rawZv ν ρ T z) (vx z) z) ∧
        HasDerivAt vx vxx x ∧
        HasDerivAt (fun σ => (y.state σ).rawZv ν ρ T x)
          (vxx - (refA ν (y.β s) + y.cVel ν s) * x * vx x +
            (y.state s).eps ν ρ * (y.state s).rawZv ν ρ T x +
            y.cVel ν s * (-(x * refW' canonK canonK' ν (y.β s) x) - 2) +
            (y.state s).eps ν ρ *
              (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s) -
            (y.state s).speedE ν ρ *
              (y.β s * deriv (fun β' => refW canonK canonK' ν β' x) (y.β s)) +
            ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β s) x) *
              ((refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
                rawExp ρ (chartB ρ (y.β s) (y.K s))
                  (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
                  ((y.state s).rawZv ν ρ T x) -
                refF canonK canonK' ν (y.β s) x))) s) := by
  obtain ⟨β₀, hβ₀, hraw⟩ := coldtraj_raw_family canonColdFamily
  refine ⟨max β₀ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun ν hν F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβs hK0 hτ0 hBW x => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβ1 : 1 < y.β s := by linarith [le_max_right β₀ 2]
  have hβ0 : 0 < y.β s := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  -- the solution, with the real exponent
  have hexp : (fun t : ℝ => Real.exp (t ^ ((ρ : ℕ) : ℝ))) = expPow ρ := by
    funext t
    simp only [expPow, Real.rpow_natCast]
  have hsol : IsClassicalSolution ν (fun t : ℝ => Real.exp (t ^ ((ρ : ℕ) : ℝ))) F₀ T₀ τmax F T := by
    have h := hctx.sol
    rwa [← hexp] at h
  have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  have hdh : HasDerivAt y.h (deriv y.h s) s := (hctx.dh s hs).hasDerivAt
  obtain ⟨hq, hlam, ⟨Θs, hΘ⟩, ⟨Ws, hW⟩⟩ :=
    chart_derivs (ν := ν) hρ y hβ1 hK0 hBW (hctx.dβ s hs) (hctx.dK s hs) hdh
  -- globally defined copies of the chart scalars
  let Θt : ℝ → ℝ := fun σ =>
    if 0 < y.β σ ∧ 0 < y.K σ then (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1)) else 1
  let qt : ℝ → ℝ := fun σ => (ρ : ℝ) * Θt σ ^ ((ρ : ℝ) - 1)
  let Wt : ℝ → ℝ := fun σ => calW (y.β σ)
  let lt : ℝ → ℝ := fun σ => Real.exp ((Wt σ - Θt σ ^ (ρ : ℝ)) / 2 + y.h σ)
  let ut : ℝ → ℝ → ℝ := fun σ z =>
    qt σ / ν⁻¹ * F (y.τ σ) (lt σ * z) - refF canonK canonK' ν (y.β σ) z
  let vt : ℝ → ℝ → ℝ := fun σ z =>
    qt σ * (T (y.τ σ) (lt σ * z) - Θt σ) - refW canonK canonK' ν (y.β σ) z + Wt σ + 2 * y.h σ
  have hΘt0 : ∀ σ, 0 < Θt σ := fun σ => by
    show 0 < (if 0 < y.β σ ∧ 0 < y.K σ then
      (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1)) else 1)
    split_ifs with h
    · exact (theta_facts hρ h.1 h.2).1
    · exact one_pos
  -- agreement with the chart where `β, K > 0`
  have agree : ∀ σ, 0 < y.β σ ∧ 0 < y.K σ →
      Θt σ = (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1)) ∧
      qt σ = y.β σ / y.K σ ∧
      lt σ = Real.exp ((calW (y.β σ) - chartB ρ (y.β σ) (y.K σ)) / 2 + y.h σ) := by
    intro σ h
    obtain ⟨-, h2, h3⟩ := theta_facts hρ h.1 h.2
    have hΘe : Θt σ = (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1)) := ite_eq_left h
    refine ⟨hΘe, ?_, ?_⟩
    · show (ρ : ℝ) * Θt σ ^ ((ρ : ℝ) - 1) = y.β σ / y.K σ
      rw [hΘe, ← h2]
    · show Real.exp ((calW (y.β σ) - Θt σ ^ (ρ : ℝ)) / 2 + y.h σ) = _
      rw [hΘe, h3]
  have hev : ∀ᶠ σ in 𝓝 s, 0 < y.β σ ∧ 0 < y.K σ :=
    ((hctx.dβ s hs).continuousAt.eventually (lt_mem_nhds hβ0)).and
      ((hctx.dK s hs).continuousAt.eventually (lt_mem_nhds hK0))
  obtain ⟨hΘs, hqs, hls⟩ := agree s ⟨hβ0, hK0⟩
  have hvt_eq : ∀ σ, 0 < y.β σ ∧ 0 < y.K σ → ∀ z, vt σ z = (y.state σ).rawZv ν ρ T z := by
    intro σ h z
    obtain ⟨h1, h2, h3⟩ := agree σ h
    show qt σ * (T (y.τ σ) (lt σ * z) - Θt σ) - refW canonK canonK' ν (y.β σ) z +
        calW (y.β σ) + 2 * y.h σ =
      y.β σ / y.K σ * (T (y.τ σ)
        (Real.exp ((calW (y.β σ) - chartB ρ (y.β σ) (y.K σ)) / 2 + y.h σ) * z) -
        (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1))) -
        profW ν (y.β σ) z + (calW (y.β σ) + 2 * y.h σ)
    rw [h1, h2, h3, profW_eq]
    ring
  have hut_eq : ∀ σ, 0 < y.β σ ∧ 0 < y.K σ → ∀ z, ut σ z = (y.state σ).rawZu ν ρ F z := by
    intro σ h z
    obtain ⟨h1, h2, h3⟩ := agree σ h
    show qt σ / ν⁻¹ * F (y.τ σ) (lt σ * z) - refF canonK canonK' ν (y.β σ) z =
      y.β σ / y.K σ * ν * F (y.τ σ)
        (Real.exp ((calW (y.β σ) - chartB ρ (y.β σ) (y.K σ)) / 2 + y.h σ) * z) -
        Dyn.profF ν (y.β σ) z
    rw [h2, h3, profF_eq, div_inv_eq_mul]
  -- the hypotheses of the family lemma
  have h3 : ∀ σ, lt σ ^ 2 = Real.exp (Wt σ - Θt σ ^ (ρ : ℝ) + 2 * y.h σ) := by
    intro σ
    show Real.exp ((Wt σ - Θt σ ^ (ρ : ℝ)) / 2 + y.h σ) ^ 2 = _
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h4 : 0 < lt s := Real.exp_pos _
  have h6 : HasDerivAt y.β ((y.state s).speedE ν ρ * y.β s) s := by
    have := hctx.dβ s hs
    rwa [show (y.state s).phiBeta ν ρ = (y.state s).speedE ν ρ * y.β s from mul_comm _ _] at this
  have h7 : HasDerivAt y.τ (lt s ^ 2) s := by
    have := hctx.dτ s hs
    rwa [show (y.state s).phiTau ρ = lt s ^ 2 by rw [hls]; rfl] at this
  have h8 : y.τ s ∈ Ioo 0 τmax := ⟨hτ0, (hctx.τ_mem s hsI).2⟩
  have h9 : HasDerivAt lt (-((refA ν (y.β s) + y.cVel ν s) * lt s)) s := by
    have hE : lt =ᶠ[𝓝 s] fun σ =>
        Real.exp ((calW (y.β σ) - chartB ρ (y.β σ) (y.K σ)) / 2 + y.h σ) :=
      hev.mono fun σ h => (agree σ h).2.2
    have := hlam.congr_of_eventuallyEq hE
    rw [hls]
    exact this
  have h10 : HasDerivAt qt ((y.state s).eps ν ρ * qt s) s := by
    have hE : qt =ᶠ[𝓝 s] fun σ => y.β σ / y.K σ := hev.mono fun σ h => (agree σ h).2.1
    have := hq.congr_of_eventuallyEq hE
    rw [hqs]
    exact this
  have h11 : HasDerivAt Θt Θs s := by
    have hE : Θt =ᶠ[𝓝 s] fun σ => (y.β σ / ((ρ : ℝ) * y.K σ)) ^ (1 / ((ρ : ℝ) - 1)) :=
      hev.mono fun σ h => (agree σ h).1
    exact hΘ.congr_of_eventuallyEq hE
  have h15 : Real.exp (2 * y.h s) = 1 + 2 * (y.state s).b := by
    show Real.exp (2 * y.h s) = 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)
    ring
  have h21 : 0 ≤ T (y.τ s) (lt s * x) := hctx.nonneg_T _ (hctx.τ_mem s hsI) _
  have main := hraw ν hν (L := ν⁻¹) (ρ := (ρ : ℝ)) hsol (mul_inv_cancel₀ hν0.ne') hρ0
    (β := y.β) (τ := y.τ) (lam := lt) (q := qt) (Θ := Θt) (W := Wt) (h := y.h) (u := ut)
    (v := vt) (s := s) (x := x) (e := (y.state s).speedE ν ρ) (Θs := Θs) (Ws := Ws)
    (hs := deriv y.h s) (aeff := refA ν (y.β s) + y.cVel ν s) (ε := (y.state s).eps ν ρ)
    (b := (y.state s).b) (c := y.cVel ν s) (A := Real.exp (2 * y.h s))
    hΘt0 (fun σ => rfl) h3 h4 (le_trans (le_max_left _ _) hβs) h6 h7 h8 h9 h10 h11 hW hdh rfl h15
    rfl rfl rfl (fun σ z => rfl) (fun σ z => rfl) h21
  have hB : Θt s ^ (ρ : ℝ) = chartB ρ (y.β s) (y.K s) := by
    rw [hΘs]; exact (theta_facts hρ hβ0 hK0).2.2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩ := main.1
    refine ⟨Φx, Φxx, ?_, hΦxx, ?_⟩
    · have hfun : (fun z => refF canonK canonK' ν (y.β s) z + ut s z) =
          fun z => (y.state s).fullFuel ν ρ F z := funext fun z => by
        rw [hut_eq s ⟨hβ0, hK0⟩ z]; exact fullFuel_eq ν ρ F y s z
      rw [hfun] at hΦx
      exact hΦx
    · have hE : (fun σ => (y.state σ).fullFuel ν ρ F x) =ᶠ[𝓝 s]
          fun σ => refF canonK canonK' ν (y.β σ) x + ut σ x :=
        hev.mono fun σ h => by
          show (y.state σ).fullFuel ν ρ F x = refF canonK canonK' ν (y.β σ) x + ut σ x
          rw [hut_eq σ h x]; exact (fullFuel_eq ν ρ F y σ x).symm
      have := hΦs.congr_of_eventuallyEq hE
      rw [hvt_eq s ⟨hβ0, hK0⟩ x, hut_eq s ⟨hβ0, hK0⟩ x, hB, fullFuel_eq] at this
      exact this
  · obtain ⟨ux, uxx, hux, huxx, hus⟩ := main.2.1
    refine ⟨ux, uxx, ?_, huxx, ?_⟩
    · have hfun : ut s = fun z => (y.state s).rawZu ν ρ F z :=
        funext fun z => hut_eq s ⟨hβ0, hK0⟩ z
      rw [hfun] at hux
      exact hux
    · have hE : (fun σ => (y.state σ).rawZu ν ρ F x) =ᶠ[𝓝 s] fun σ => ut σ x :=
        hev.mono fun σ h => (hut_eq σ h x).symm
      have := hus.congr_of_eventuallyEq hE
      rw [hvt_eq s ⟨hβ0, hK0⟩ x, hut_eq s ⟨hβ0, hK0⟩ x, hB] at this
      exact this
  · obtain ⟨vx, vxx, hvx, hvxx, hvs⟩ := main.2.2.1
    refine ⟨vx, vxx, ?_, hvxx, ?_⟩
    · have hfun : vt s = fun z => (y.state s).rawZv ν ρ T z :=
        funext fun z => hvt_eq s ⟨hβ0, hK0⟩ z
      rw [hfun] at hvx
      exact hvx
    · have hE : (fun σ => (y.state σ).rawZv ν ρ T x) =ᶠ[𝓝 s] fun σ => vt σ x :=
        hev.mono fun σ h => (hvt_eq σ h x).symm
      have := hvs.congr_of_eventuallyEq hE
      rw [hvt_eq s ⟨hβ0, hK0⟩ x, hut_eq s ⟨hβ0, hK0⟩ x, hB] at this
      exact this

/-- The raw equations `(coldtrajv5:u)`, `(coldtrajv5:v)` of `raw_equations_full`. -/
theorem raw_equations {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s → 0 < y.K s → 0 < y.τ s →
      2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) →
      ∀ x : ℝ,
      (∃ ux : ℝ → ℝ, ∃ uxx : ℝ,
        (∀ᶠ z in 𝓝 x, HasDerivAt (fun z => (y.state s).rawZu ν ρ F z) (ux z) z) ∧
        HasDerivAt ux uxx x ∧
        HasDerivAt (fun σ => (y.state σ).rawZu ν ρ F x)
          (ν * uxx - (refA ν (y.β s) + y.cVel ν s) * x * ux x +
            (y.state s).eps ν ρ * (y.state s).rawZu ν ρ F x +
            (y.state s).speedE ν ρ * (refF canonK canonK' ν (y.β s) x -
              y.β s * deriv (fun β' => refF canonK canonK' ν β' x) (y.β s)) +
            2 * refMu ν (y.β s) * (y.state s).b * refF canonK canonK' ν (y.β s) x +
            y.cVel ν s * (-(x * refF' canonK canonK' ν (y.β s) x)) -
            Real.exp (refW canonK canonK' ν (y.β s) x) *
              ((refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
                rawExp ρ (chartB ρ (y.β s) (y.K s))
                  (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
                  ((y.state s).rawZv ν ρ T x) -
                refF canonK canonK' ν (y.β s) x)) s) ∧
      (∃ vx : ℝ → ℝ, ∃ vxx : ℝ,
        (∀ᶠ z in 𝓝 x, HasDerivAt (fun z => (y.state s).rawZv ν ρ T z) (vx z) z) ∧
        HasDerivAt vx vxx x ∧
        HasDerivAt (fun σ => (y.state σ).rawZv ν ρ T x)
          (vxx - (refA ν (y.β s) + y.cVel ν s) * x * vx x +
            (y.state s).eps ν ρ * (y.state s).rawZv ν ρ T x +
            y.cVel ν s * (-(x * refW' canonK canonK' ν (y.β s) x) - 2) +
            (y.state s).eps ν ρ *
              (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s) -
            (y.state s).speedE ν ρ *
              (y.β s * deriv (fun β' => refW canonK canonK' ν β' x) (y.β s)) +
            ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β s) x) *
              ((refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
                rawExp ρ (chartB ρ (y.β s) (y.K s))
                  (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
                  ((y.state s).rawZv ν ρ T x) -
                refF canonK canonK' ν (y.β s) x))) s) := by
  obtain ⟨β₁, hβ₁, h⟩ := raw_equations_full hρ
  exact ⟨β₁, hβ₁, fun ν hν F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβ hK hτ hB x =>
    (h ν hν hctx s hs hβ hK hτ hB x).2⟩

/-- The raw temperature equation `(coldtrajv5:v)` of `raw_equations`. -/
theorem raw_v_equation {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s → 0 < y.K s → 0 < y.τ s →
      2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) →
      ∀ x : ℝ,
      ∃ vx : ℝ → ℝ, ∃ vxx : ℝ,
        (∀ᶠ z in 𝓝 x, HasDerivAt (fun z => (y.state s).rawZv ν ρ T z) (vx z) z) ∧
        HasDerivAt vx vxx x ∧
        HasDerivAt (fun σ => (y.state σ).rawZv ν ρ T x)
          (vxx - (refA ν (y.β s) + y.cVel ν s) * x * vx x +
            (y.state s).eps ν ρ * (y.state s).rawZv ν ρ T x +
            y.cVel ν s * (-(x * refW' canonK canonK' ν (y.β s) x) - 2) +
            (y.state s).eps ν ρ *
              (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s) -
            (y.state s).speedE ν ρ *
              (y.β s * deriv (fun β' => refW canonK canonK' ν β' x) (y.β s)) +
            ν⁻¹ * (Real.exp (refW canonK canonK' ν (y.β s) x) *
              ((refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
                rawExp ρ (chartB ρ (y.β s) (y.K s))
                  (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
                  ((y.state s).rawZv ν ρ T x) -
                refF canonK canonK' ν (y.β s) x))) s := by
  obtain ⟨β₁, hβ₁, h⟩ := raw_equations hρ
  exact ⟨β₁, hβ₁, fun ν hν F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβ hK hτ hB x =>
    (h ν hν hctx s hs hβ hK hτ hB x).2⟩

/-! ### Monotonicity of the chart parameter and of the clock -/

/-- Along a chart trajectory with `e ≥ 0`, the parameter `β` does not decrease. -/
lemma beta_mono {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
    {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) (hβ₀ : 0 < y.β s₀)
    (he : ∀ s ∈ Icc s₀ s₁, 0 ≤ (y.state s).speedE ν ρ) :
    ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
  -- `β²` is nondecreasing
  have hsq : MonotoneOn (fun s => y.β s * y.β s) (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hctx.cont_β.mul hctx.cont_β) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hctx.dβ s hs).mul (hctx.dβ s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h : HasDerivAt (fun s => y.β s * y.β s)
          ((y.state s).phiBeta ν ρ * y.β s + y.β s * (y.state s).phiBeta ν ρ) s :=
        (hctx.dβ s hs).mul (hctx.dβ s hs)
      rw [h.deriv]
      have h1 : (y.state s).phiBeta ν ρ = y.β s * (y.state s).speedE ν ρ := rfl
      rw [h1]
      have := he s (Ioo_subset_Icc_self hs)
      have h2 : 0 ≤ y.β s * y.β s * (y.state s).speedE ν ρ :=
        mul_nonneg (mul_self_nonneg _) this
      nlinarith
  intro s hs
  have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.trans hs.2⟩
  have h2 : y.β s₀ * y.β s₀ ≤ y.β s * y.β s := hsq hs0 hs hs.1
  -- `β` stays positive (intermediate value theorem)
  have hpos : 0 < y.β s := by
    by_contra hneg
    have hneg' : y.β s ≤ 0 := not_lt.mp hneg
    have hcont : ContinuousOn y.β (Icc s₀ s) :=
      hctx.cont_β.mono (Icc_subset_Icc le_rfl hs.2)
    have hmem : (0 : ℝ) ∈ Icc (y.β s) (y.β s₀) := ⟨hneg', hβ₀.le⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hs.1 hcont hmem
    have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
    have h3 : y.β s₀ * y.β s₀ ≤ y.β t * y.β t := hsq hs0 htI ht.1
    rw [ht0] at h3
    nlinarith
  exact (mul_self_le_mul_self_iff hβ₀.le hpos.le).mpr h2

/-- Along a chart trajectory the clock is strictly increasing, hence positive after `s₀`. -/
lemma tau_pos {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
    {s₀ s₁ : ℝ} (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁) :
    ∀ s ∈ Ioc s₀ s₁, 0 < y.τ s := by
  have hmono : StrictMonoOn y.τ (Icc s₀ s₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hctx.cont_τ ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hctx.dτ s hs).deriv]
    show 0 < Real.exp ((calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s) ^ 2
    positivity
  intro s hs
  have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs.1.le.trans hs.2⟩
  have h1 := hmono hs0 ⟨hs.1.le, hs.2⟩ hs.1
  have h2 := (hctx.τ_mem s₀ hs0).1
  linarith

/-! ### The cold depth theorem for the chart -/

lemma cutPoint_eq_coldZeta (Kc ν β : ℝ) :
    cutPoint (-Kc) (Dyn.refP ν β) = coldZeta Kc (famA canonK canonK' ν β) := by
  unfold cutPoint coldZeta Dyn.refP refA
  ring

/-- `Q_B` with a natural exponent is the reaction factor of `ColdRawFamily`. -/
lemma exp_lawQB (ρ : ℕ) (B yh v : ℝ) :
    Real.exp (v + lawQB ρ B (yh + v)) = rawExp ρ B yh v := by
  unfold lawQB rawExp
  rw [Real.rpow_natCast]

set_option maxHeartbeats 1600000 in
/-- **Theorem `coldtrajv5:depth` for the chart of the physical solution, with the continuity of
the raw perturbation as a hypothesis** (it is removed in `coldtrajv5_depth_chart` below). Let
`(F, T)` be an even nonnegative classical solution and `y` a chart trajectory of it on `[s₀, s₁]`
(`ChartCtx`) that satisfies the gauge `(H1)`, with the raw temperature perturbation continuous on
the closed cold region. If the scaled fuel satisfies `0 ≤ f + u ≤ C_fβ`, the boundary values satisfy
`|v(s, ζ(s))| ≤ N_bd(a)Δ` and the initial values `|v(s₀, x)| ≤ N_in(a₀)Δ₀(1 + d(s₀, x))`, then for
every sufficiently large cold cut `K_c` there is a polynomial `N_dep` such that, once `β(s₀)` is
large (independently of `s₁`), on `0 ≤ x ≤ ζ(s)`:
`|v| ≤ N_dep(a)Δ(1 + d)`, `|𝔑| ≤ P_b^{−J}` and `|y_h + v| ≤ δB`. -/
theorem coldtrajv5_depth_chart_of_continuousOn {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nbd Nin : PosPoly) {Cf J : ℝ} (hCf : 0 < Cf) (hJ : 0 < J) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∃ Ndep : PosPoly, ∀ δ > 0, ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ContinuousOn (Function.uncurry fun s x => (y.state s).rawZv ν ρ T x)
          {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
            q.2 ≤ cutPoint (-Kc) ((y.state q.1).P ν)} →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
        (∀ s ∈ Icc s₀ s₁,
          |(y.state s).rawZv ν ρ T (cutPoint (-Kc) ((y.state s).P ν))| ≤
            Nbd.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          |(y.state s₀).rawZv ν ρ T x| ≤
            Nin.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) *
              (1 + refDepth ν (y.β s₀) x)) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          |(y.state s).rawZv ν ρ T x| ≤
            Ndep.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
              (1 + refDepth ν (y.β s) x) ∧
          |rawReactRem ν ρ F T (y.state s) x| ≤ ((y.state s).P ν) ^ (-J) ∧
          |(y.state s).yh ν x + (y.state s).rawZv ν ρ T x| ≤ δ * (y.state s).B ρ := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  -- monomial envelopes of the polynomials
  set Cg := ∑ k ∈ Finset.range (Ng.deg + 1), Ng.coeff k with hCg
  set Cbd := ∑ k ∈ Finset.range (Nbd.deg + 1), Nbd.coeff k with hCbd
  set Cin := ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k with hCin
  set CM := ∑ k ∈ Finset.range (M₀.deg + 1), M₀.coeff k with hCM
  have hM₀ : ∀ a : ℝ, 1 ≤ a → M₀.coeff 0 ≤ M₀.eval a ∧ M₀.eval a ≤ CM * a ^ M₀.deg :=
    fun a ha => ⟨M₀.eval_ge_const (by linarith), posPoly_eval_le M₀ ha⟩
  obtain ⟨Kc₀, hK⟩ := coldtrajv5_depth_family_even canonColdFamily hρ hν1 hν2
    (L := ν⁻¹) (mul_inv_cancel₀ hν0.ne') hp (Km := Kminus / 2) (Kp := Kplus) (by positivity)
    (by linarith) (Cg := Cg) (posPoly_sum_nonneg Ng) Ng.deg (M₀ := M₀.eval) (aM := 1)
    (cM := M₀.coeff 0) (CM := CM) M₀.pos_zero M₀.deg hM₀ (Cf := Cf) hCf.le (Cbd := Cbd)
    (posPoly_sum_nonneg Nbd) Nbd.deg (Cin := Cin) (posPoly_sum_nonneg Nin) Nin.deg
    (J := J + 1) (by linarith)
  refine ⟨max Kc₀ 7, fun Kc hKc => ?_⟩
  obtain ⟨Cdep, hCdep0, Ddep, hdep⟩ := hK Kc (le_trans (le_max_left _ _) hKc)
  obtain ⟨Ndep, hNdep⟩ := exists_posPoly_ge Cdep Ddep
  refine ⟨Ndep, fun δ hδ => ?_⟩
  obtain ⟨β₀, hmain⟩ := hdep δ hδ
  obtain ⟨β₁, hβ₁1, hrawv⟩ := raw_v_equation hρ
  obtain ⟨β₂, hfacts⟩ := cold_facts canonColdFamily (Kc := Kc) (le_trans (le_max_right _ _) hKc)
  set β₃ := max (max (Real.exp 1) (8 * (ρ : ℝ) * Kplus)) ((2 : ℝ) ^ (J + 1)) with hβ₃
  refine ⟨max (max β₀ β₁) (max β₂ β₃), ?_, ?_⟩
  · exact lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _))
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβs₀ hctx hH1 hvcont hfuel hbd hin
  -- the gauge, unpacked
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by
    have : (1 : ℝ) < max (max β₀ β₁) (max β₂ β₃) :=
      lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, max (max β₀ β₁) (max β₂ β₃) ≤ y.β s :=
    fun s hs => hβs₀.trans (hmono s hs)
  have hβ0' : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβge s hs)
  have hβ1' : ∀ s ∈ Icc s₀ s₁, β₁ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβge s hs)
  have hβ2' : ∀ s ∈ Icc s₀ s₁, β₂ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβge s hs)
  have hβ3' : ∀ s ∈ Icc s₀ s₁, β₃ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hβge s hs)
  have hCF : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν Kc (y.β s) :=
    fun s hs => hfacts (y.β s) (hβ2' s hs) ν hνI
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ refA ν (y.β s) := fun s hs => by
    have := (hCF s hs).ha
    show 1 ≤ famA canonK canonK' ν (y.β s)
    linarith
  have hK0 : ∀ s ∈ Icc s₀ s₁, 0 < y.K s := fun s hs => by
    have := (hH s hs).1
    linarith
  -- `2𝒲̇ ≤ pB`
  have hBW : ∀ s ∈ Icc s₀ s₁, 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) := by
    intro s hs
    have h3 := hβ3' s hs
    have he1 : Real.exp 1 ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h3
    have h8 : 8 * (ρ : ℝ) * Kplus ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h3
    have hβpos : 0 < y.β s := lt_of_lt_of_le (Real.exp_pos 1) he1
    have hlog : 1 ≤ Real.log (y.β s) := by
      have := Real.log_le_log (Real.exp_pos 1) he1
      rwa [Real.log_exp] at this
    have hWd : calWdot (y.β s) ≤ 4 := by
      unfold calWdot
      have : 2 / Real.log (y.β s) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hKs := hK0 s hs
    have hKp := (hH s hs).2.1
    have hρKpos : 0 < (ρ : ℝ) * y.K s := mul_pos hρ0 hKs
    have hρK8 : 8 * ((ρ : ℝ) * y.K s) ≤ y.β s := by
      have := mul_le_mul_of_nonneg_left hKp hρ0.le
      linarith
    have hx8 : 8 ≤ y.β s / ((ρ : ℝ) * y.K s) := by
      rw [le_div_iff₀ hρKpos]; exact hρK8
    have hBge : y.β s / ((ρ : ℝ) * y.K s) ≤ chartB ρ (y.β s) (y.K s) := by
      unfold chartB
      exact Real.self_le_rpow_of_one_le (by linarith) hp1.le
    have hB8 : 8 ≤ chartB ρ (y.β s) (y.K s) := hx8.trans hBge
    nlinarith
  -- the clamped fields
  let vc : ℝ → ℝ → ℝ := fun s x => if s ∈ Icc s₀ s₁ then (y.state s).rawZv ν ρ T x else 0
  let uc : ℝ → ℝ → ℝ := fun s x => if s ∈ Icc s₀ s₁ then (y.state s).rawZu ν ρ F x else 0
  have hvc : ∀ s ∈ Icc s₀ s₁, ∀ x, vc s x = (y.state s).rawZv ν ρ T x :=
    fun s hs x => ite_eq_left hs
  have huc : ∀ s ∈ Icc s₀ s₁, ∀ x, uc s x = (y.state s).rawZu ν ρ F x :=
    fun s hs x => ite_eq_left hs
  have hzeta : ∀ s, coldZeta Kc (famA canonK canonK' ν (y.β s)) =
      cutPoint (-Kc) ((y.state s).P ν) := fun s => (cutPoint_eq_coldZeta Kc ν (y.β s)).symm
  have hres := hmain s₀ s₁ y.β y.K y.h (fun s => (y.state s).b) (y.cVel ν)
    (fun s => (y.state s).speedE ν ρ) uc vc hctx.cont_β hβ0'
    (fun s hs => by
      have := hctx.dβ s hs
      rwa [show (y.state s).phiBeta ν ρ = (y.state s).speedE ν ρ * y.β s from mul_comm _ _]
        at this)
    (fun s hs => ⟨(hH s hs).1, (hH s hs).2.1⟩)
    (fun s hs => by
      refine ⟨(hH s hs).2.2.1, (hH s hs).2.2.2.1.trans ?_⟩
      have hβpos : 0 < y.β s := lt_of_lt_of_le hβ₀pos (hmono s hs)
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Ng (ha1 s hs))
        (Real.rpow_nonneg hβpos.le _))
    (fun s hs => by
      refine (hH s hs).2.2.2.2.trans ?_
      have hβpos : 0 < y.β s := lt_of_lt_of_le hβ₀pos (hmono s hs)
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Ng (ha1 s hs))
        (mul_nonneg (M₀.eval_nonneg (le_trans zero_le_one (ha1 s hs))) (Real.rpow_nonneg hβpos.le _)))
    (fun s x => by
      show (if s ∈ Icc s₀ s₁ then (y.state s).rawZv ν ρ T (-x) else 0) =
        if s ∈ Icc s₀ s₁ then (y.state s).rawZv ν ρ T x else 0
      split_ifs with hs
      · show (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * -x) - (y.state s).Theta ρ) -
            profW ν (y.β s) (-x) + (y.state s).Wh =
          (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) -
            profW ν (y.β s) x + (y.state s).Wh
        rw [mul_neg, hctx.even_T _ (hctx.τ_mem s hs)]
        have : profW ν (y.β s) (-x) = profW ν (y.β s) x := by
          show asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |(-x)| = _
          rw [abs_neg]; rfl
        rw [this]
      · rfl)
    (fun s x => by
      show (if s ∈ Icc s₀ s₁ then (y.state s).rawZu ν ρ F (-x) else 0) =
        if s ∈ Icc s₀ s₁ then (y.state s).rawZu ν ρ F x else 0
      split_ifs with hs
      · show (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * -x) - Dyn.profF ν (y.β s) (-x) =
          (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x) - Dyn.profF ν (y.β s) x
        rw [mul_neg, hctx.even_F _ (hctx.τ_mem s hs)]
        have : Dyn.profF ν (y.β s) (-x) = Dyn.profF ν (y.β s) x := by
          show asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν) |(-x)| = _
          rw [abs_neg]; rfl
        rw [this]
      · rfl)
    (by
      have hset : {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
          q.2 ≤ coldZeta Kc (famA canonK canonK' ν (y.β q.1))} =
          {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧
            q.2 ≤ cutPoint (-Kc) ((y.state q.1).P ν)} := by
        ext q; simp only [mem_ofPred_eq, hzeta]
      rw [hset]
      refine hvcont.congr fun q hq => ?_
      exact hvc q.1 hq.1 q.2)
    (fun s hs x hx0 hxζ => by
      have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
      have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs.1, hs.2.le⟩
      obtain ⟨vx, vxx, hvx, hvxx, hvs⟩ := hrawv ν hνI hctx s hs (hβ1' s hsI) (hK0 s hsI) hτ0
        (hBW s hsI) x
      have hfun : vc s = fun z => (y.state s).rawZv ν ρ T z := funext fun z => hvc s hsI z
      have hEs : (fun σ => vc σ x) =ᶠ[𝓝 s] fun σ => (y.state σ).rawZv ν ρ T x := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
        exact hvc σ (Ioo_subset_Icc_self hσ) x
      have hvs' := hvs.congr_of_eventuallyEq hEs
      have hd1 : deriv (vc s) =ᶠ[𝓝 x] vx := by
        rw [hfun]
        exact hvx.mono fun z hz => hz.deriv
      have hvxx' : HasDerivAt (deriv (vc s)) vxx x := hvxx.congr_of_eventuallyEq hd1
      have hvx0 : HasDerivAt (vc s) (vx x) x := by
        rw [hfun]; exact hvx.self_of_nhds
      refine ⟨hvs'.differentiableAt, hvx0.differentiableAt, hvxx'.differentiableAt, ?_⟩
      rw [hvs'.deriv, hvxx'.deriv, hvx0.deriv, hvc s hsI x, huc s hsI x]
      have hA : Real.exp (2 * y.h s) = 1 + 2 * (y.state s).b := by
        show Real.exp (2 * y.h s) = 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)
        ring
      have heps : (y.state s).eps ν ρ =
          (y.state s).speedE ν ρ + (1 + 2 * (y.state s).b) * famMu canonK canonK' ν (y.β s) := by
        show (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) = _
        rw [hA]; rfl
      rw [heps]
      simp only [refA])
    (fun s hs x hx0 hxζ => by
      rw [huc s hs x]
      have := hfuel s hs x ⟨hx0, by rw [← hzeta]; exact hxζ⟩
      have hff : refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x =
          (y.state s).fullFuel ν ρ F x := by
        show refF canonK canonK' ν (y.β s) x +
          ((y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x) - Dyn.profF ν (y.β s) x) =
          (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x)
        rw [profF_eq]; ring
      rw [hff]
      exact this)
    (fun s hs => by
      rw [hvc s hs, hzeta]
      refine (hbd s hs).trans ?_
      have hβpos : 0 < y.β s := lt_of_lt_of_le hβ₀pos (hmono s hs)
      exact mul_le_mul_of_nonneg_right (posPoly_eval_le Nbd (ha1 s hs))
        (mul_nonneg (M₀.eval_nonneg (le_trans zero_le_one (ha1 s hs))) (Real.rpow_nonneg hβpos.le _)))
    (fun x hx0 hxζ => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
      rw [hvc s₀ hs0]
      have h := hin x ⟨hx0, by rw [← hzeta]; exact hxζ⟩
      rw [refDepth_eq] at h
      refine h.trans ?_
      have hd0 := (hCF s₀ hs0).hd0 x
      have hΔ0 : 0 ≤ M₀.eval (refA ν (y.β s₀)) * (y.β s₀) ^ (1 - pExp ρ) :=
        mul_nonneg (M₀.eval_nonneg (le_trans zero_le_one (ha1 s₀ hs0))) (Real.rpow_nonneg hβ₀pos.le _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (posPoly_eval_le Nin (ha1 s₀ hs0)) hΔ0) (by linarith))
  -- conclusions
  intro s hs x hx
  have hCFs := hCF s hs
  obtain ⟨h1, h2, h3⟩ := hres s hs x hx.1 (by rw [hzeta]; exact hx.2)
  rw [hvc s hs x] at h1 h3
  rw [hvc s hs x, huc s hs x] at h2
  have hβpos : 0 < y.β s := lt_of_lt_of_le hβ₀pos (hmono s hs)
  have hafam : (1 : ℝ) ≤ famA canonK canonK' ν (y.β s) := ha1 s hs
  refine ⟨?_, ?_, ?_⟩
  · rw [refDepth_eq]
    refine h1.trans ?_
    have hd0 := hCFs.hd0 x
    have hΔ0 : 0 ≤ M₀.eval (famA canonK canonK' ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) :=
      mul_nonneg (M₀.eval_nonneg (by linarith)) (Real.rpow_nonneg hβpos.le _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hNdep _ (by linarith)) hΔ0) (by linarith)
  · -- the reaction remainder and the scale `P_b`
    have hrem : rawReactRem ν ρ F T (y.state s) x =
        Real.exp (refW canonK canonK' ν (y.β s) x) *
          ((refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
            rawExp ρ (chartB ρ (y.β s) (y.K s))
              (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
              ((y.state s).rawZv ν ρ T x) -
            refF canonK canonK' ν (y.β s) x) := by
      rw [← exp_lawQB]
      show Real.exp (profW ν (y.β s) x) *
          ((Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
            Real.exp ((y.state s).rawZv ν ρ T x + lawQB ρ (chartB ρ (y.β s) (y.K s))
              (profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) + (y.state s).rawZv ν ρ T x)) -
            Dyn.profF ν (y.β s) x) = _
      rw [profW_eq, profF_eq]
      have harg : refW canonK canonK' ν (y.β s) x - (calW (y.β s) + 2 * y.h s) +
          (y.state s).rawZv ν ρ T x =
          refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s +
            (y.state s).rawZv ν ρ T x := by ring
      rw [harg]
    rw [hrem]
    refine h2.trans ?_
    -- `P_max^{−(J+1)} ≤ P_b^{−J}`
    set Pb := Pstar (famA canonK canonK' ν (y.β s)) with hPb
    have hPb8 : (10 : ℝ) ^ 8 ≤ Pb := hCFs.hPb
    have hPb0 : 0 < Pb := by
      have : (0 : ℝ) < 10 ^ 8 := by norm_num
      linarith
    have hhalf0 : 0 < Pb / 2 := by positivity
    have hPm : Pb / 2 ≤ ThermoBlowup.refP canonK canonK' ν (y.β s) := hCFs.hP.1
    have hPmax0 : 0 < ThermoBlowup.refP canonK canonK' ν (y.β s) := lt_of_lt_of_le hhalf0 hPm
    have hPβ : y.β s ≤ Pb := hCFs.hPβ
    have h2J : (2 : ℝ) ^ (J + 1) ≤ Pb :=
      le_trans (le_trans (le_max_right _ _) (hβ3' s hs)) hPβ
    have hJ1 : (0 : ℝ) ≤ J + 1 := by linarith
    have hstep1 : ThermoBlowup.refP canonK canonK' ν (y.β s) ^ (-(J + 1)) ≤
        (Pb / 2) ^ (-(J + 1)) := by
      rw [Real.rpow_neg hPmax0.le, Real.rpow_neg hhalf0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hhalf0 _) (Real.rpow_le_rpow hhalf0.le hPm hJ1)
    have hstep2 : (Pb / 2) ^ (-(J + 1)) ≤ Pb ^ (-J) := by
      have hPJ : 0 < Pb ^ J := Real.rpow_pos_of_pos hPb0 _
      rw [Real.rpow_neg hhalf0.le, Real.rpow_neg hPb0.le,
        Real.div_rpow hPb0.le (by norm_num : (0 : ℝ) ≤ 2), inv_div, Real.rpow_add hPb0,
        Real.rpow_one, div_le_iff₀ (mul_pos hPJ hPb0), ← mul_assoc, inv_mul_cancel₀ hPJ.ne',
        one_mul]
      exact h2J
    exact hstep1.trans hstep2
  · have hyh : (y.state s).yh ν x + (y.state s).rawZv ν ρ T x =
        refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s +
          (y.state s).rawZv ν ρ T x := by
      show profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) + _ = _
      rw [profW_eq]; ring
    rw [hyh]
    exact h3

/-! ### Joint continuity of the raw temperature perturbation -/

/-- The reference thermal profile is Lipschitz in the parameter `β`, uniformly on `|x| ≤ 1`. -/
lemma refW_lipschitz_param :
    ∃ β₂ : ℝ, 1 < β₂ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βhi : ℝ,
      ∀ b₁ ∈ Icc β₂ βhi, ∀ b₂ ∈ Icc β₂ βhi, ∀ x : ℝ, |x| ≤ 1 →
      |refW canonK canonK' ν b₂ x - refW canonK canonK' ν b₁ x| ≤
        1800 * Real.log βhi * |b₂ - b₁| := by
  obtain ⟨β₂, hfacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max β₂ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun ν hν βhi b₁ hb₁ b₂ hb₂ x hx => ?_⟩
  have key : ∀ b ∈ Icc (max β₂ 2) βhi,
      HasDerivWithinAt (fun β' => refW canonK canonK' ν β' x)
        (deriv (fun β' => refW canonK canonK' ν β' x) b) (Icc (max β₂ 2) βhi) b ∧
      ‖deriv (fun β' => refW canonK canonK' ν β' x) b‖ ≤ 1800 * Real.log βhi := by
    intro b hb
    have hCF := hfacts b (le_trans (le_max_left _ _) hb.1) ν hν
    obtain ⟨wd, hwd, hbd⟩ := hCF.hwd x hx
    have hb0 : 0 < b := by linarith [hCF.hβ]
    refine ⟨by rw [hwd.deriv]; exact hwd.hasDerivWithinAt, ?_⟩
    rw [hwd.deriv, Real.norm_eq_abs]
    have h1 : |b * wd| ≤ 300 * (2 * b * famA canonK canonK' ν b) :=
      hbd.trans (by linarith [hCF.hPβa])
    have h2 : famA canonK canonK' ν b ≤ 3 * Real.log βhi := by
      have := Real.log_le_log hb0 hb.2
      linarith [hCF.halog]
    rw [abs_mul, abs_of_pos hb0] at h1
    have h4 : b * famA canonK canonK' ν b ≤ b * (3 * Real.log βhi) :=
      mul_le_mul_of_nonneg_left h2 hb0.le
    have h3 : b * |wd| ≤ b * (1800 * Real.log βhi) := by linarith
    exact le_of_mul_le_mul_left h3 hb0
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun b hb => (key b hb).1)
    (fun b hb => (key b hb).2) (convex_Icc _ _) hb₁ hb₂
  simpa [Real.norm_eq_abs] using this

/-- Joint continuity of `(s, x) ↦ w_{0,β(s)}(x)` on `[s₀, s₁] × [−1, 1]` for a continuous
`β ≥ β₂`. -/
lemma refW_joint_continuousOn :
    ∃ β₂ : ℝ, 1 < β₂ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ (β : ℝ → ℝ) (s₀ s₁ : ℝ),
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₂ ≤ β s) →
      ContinuousOn (fun q : ℝ × ℝ => refW canonK canonK' ν (β q.1) q.2)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 1} := by
  obtain ⟨βL, hβL1, hLip⟩ := refW_lipschitz_param
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  refine ⟨max βL βS, lt_of_lt_of_le hβL1 (le_max_left _ _), fun ν hν β s₀ s₁ hβc hβge => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨βhi, hβhi⟩ : ∃ βhi, ∀ s ∈ Icc s₀ s₁, β s ≤ βhi := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hβc).bddAbove
    exact ⟨M, fun s hs => hM (mem_image_of_mem β hs)⟩
  rintro ⟨sp, xp⟩ ⟨hsp, hxp⟩
  set R : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 1} with hR
  -- continuity in `x` at the fixed parameter
  have hx : ContinuousWithinAt (fun q : ℝ × ℝ => refW canonK canonK' ν (β sp) q.2) R
      (sp, xp) := by
    have hSP := hS (β sp) (le_trans (le_max_right _ _) (hβge sp hsp)) ν hν
    have hc : Continuous (refW canonK canonK' ν (β sp)) :=
      continuous_iff_continuousAt.mpr fun z => ((steady_even hSP hν0 z).2.2.1).continuousAt
    exact (hc.comp continuous_snd).continuousWithinAt
  -- the difference in the parameter tends to zero
  have hβt : Tendsto (fun q : ℝ × ℝ => β q.1) (𝓝[R] (sp, xp)) (𝓝 (β sp)) := by
    have h1 : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[R] (sp, xp)) (𝓝[Icc s₀ s₁] sp) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun q hq => hq.1)
    exact (hβc sp hsp).tendsto.comp h1
  have hbound : Tendsto (fun q : ℝ × ℝ => 1800 * Real.log βhi * |β q.1 - β sp|)
      (𝓝[R] (sp, xp)) (𝓝 0) := by
    have := ((hβt.sub_const (β sp)).abs).const_mul (1800 * Real.log βhi)
    simpa using this
  have hz : Tendsto (fun q : ℝ × ℝ =>
      refW canonK canonK' ν (β q.1) q.2 - refW canonK canonK' ν (β sp) q.2)
      (𝓝[R] (sp, xp)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    refine eventually_nhdsWithin_of_forall fun q hq => ?_
    rw [Real.norm_eq_abs]
    exact hLip ν hν βhi (β sp) ⟨le_trans (le_max_left _ _) (hβge sp hsp), hβhi sp hsp⟩ (β q.1)
      ⟨le_trans (le_max_left _ _) (hβge q.1 hq.1), hβhi q.1 hq.1⟩ q.2 hq.2
  have hdiff : ContinuousWithinAt (fun q : ℝ × ℝ =>
      refW canonK canonK' ν (β q.1) q.2 - refW canonK canonK' ν (β sp) q.2) R (sp, xp) := by
    show Tendsto _ _ _
    simpa using hz
  have := hdiff.add hx
  exact this.congr (fun q _ => by simp) (by simp)

/-- **Joint continuity of the raw temperature perturbation** of a chart trajectory on
`[s₀, s₁] × [−1, 1]`, from the continuity of the solution, of the chart parameters and of the
reference profile in `(β, x)`. -/
lemma rawZv_continuousOn {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₂ : ℝ, 1 < β₂ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ s ∈ Icc s₀ s₁, β₂ ≤ y.β s) → (∀ s ∈ Icc s₀ s₁, 0 < y.K s) →
      ContinuousOn (Function.uncurry fun s x => (y.state s).rawZv ν ρ T x)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 1} := by
  obtain ⟨β₂, hβ₂1, hW⟩ := refW_joint_continuousOn
  refine ⟨β₂, hβ₂1, fun ν hν F₀ T₀ τmax F T y s₀ s₁ hctx hβge hK0 => ?_⟩
  set R : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ 1} with hR
  have hfst : MapsTo (fun q : ℝ × ℝ => q.1) R (Icc s₀ s₁) := fun q hq => hq.1
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hβ1 : ∀ s ∈ Icc s₀ s₁, 1 < y.β s := fun s hs => lt_of_lt_of_le hβ₂1 (hβge s hs)
  have cβ : ContinuousOn (fun q : ℝ × ℝ => y.β q.1) R :=
    hctx.cont_β.comp continuous_fst.continuousOn hfst
  have cK : ContinuousOn (fun q : ℝ × ℝ => y.K q.1) R :=
    hctx.cont_K.comp continuous_fst.continuousOn hfst
  have ch : ContinuousOn (fun q : ℝ × ℝ => y.h q.1) R :=
    hctx.cont_h.comp continuous_fst.continuousOn hfst
  have cτ : ContinuousOn (fun q : ℝ × ℝ => y.τ q.1) R :=
    hctx.cont_τ.comp continuous_fst.continuousOn hfst
  have hratio0 : ∀ q ∈ R, 0 < y.β q.1 / ((ρ : ℝ) * y.K q.1) := fun q hq => by
    have h1 := hK0 q.1 hq.1
    have h2 := hβ1 q.1 hq.1
    have h3 : (0 : ℝ) < ρ := by linarith
    have h4 : 0 < y.β q.1 := by linarith
    positivity
  have cq : ContinuousOn (fun q : ℝ × ℝ => y.β q.1 / y.K q.1) R :=
    cβ.div cK fun q hq => (hK0 q.1 hq.1).ne'
  have cratio : ContinuousOn (fun q : ℝ × ℝ => y.β q.1 / ((ρ : ℝ) * y.K q.1)) R :=
    cβ.div (continuousOn_const.mul cK) fun q hq => by
      have h1 := hK0 q.1 hq.1
      have h3 : (0 : ℝ) < ρ := by linarith
      positivity
  have cΘ : ContinuousOn
      (fun q : ℝ × ℝ => (y.β q.1 / ((ρ : ℝ) * y.K q.1)) ^ (1 / ((ρ : ℝ) - 1))) R :=
    cratio.rpow_const fun q hq => Or.inl (hratio0 q hq).ne'
  have cB : ContinuousOn (fun q : ℝ × ℝ => chartB ρ (y.β q.1) (y.K q.1)) R := by
    unfold chartB
    exact cratio.rpow_const fun q hq => Or.inl (hratio0 q hq).ne'
  have clog : ContinuousOn (fun q : ℝ × ℝ => Real.log (y.β q.1)) R :=
    cβ.log fun q hq => by
      have := hβ1 q.1 hq.1
      linarith
  have cW : ContinuousOn (fun q : ℝ × ℝ => calW (y.β q.1)) R := by
    unfold calW
    exact (continuousOn_const.mul clog).add (continuousOn_const.mul (clog.log fun q hq =>
      (Real.log_pos (hβ1 q.1 hq.1)).ne'))
  have clam : ContinuousOn (fun q : ℝ × ℝ =>
      Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1)) R :=
    (((cW.sub cB).div_const 2).add ch).rexp
  have cT : ContinuousOn (fun q : ℝ × ℝ => T (y.τ q.1)
      (Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R := by
    have hpair : ContinuousOn (fun q : ℝ × ℝ => (y.τ q.1,
        Real.exp ((calW (y.β q.1) - chartB ρ (y.β q.1) (y.K q.1)) / 2 + y.h q.1) * q.2)) R :=
      cτ.prodMk (clam.mul continuous_snd.continuousOn)
    exact hctx.sol.cont_T.comp hpair fun q hq => ⟨hctx.τ_mem q.1 hq.1, mem_univ _⟩
  have cprof : ContinuousOn (fun q : ℝ × ℝ => refW canonK canonK' ν (y.β q.1) q.2) R :=
    hW ν hν y.β s₀ s₁ hctx.cont_β hβge
  have c2h : ContinuousOn (fun q : ℝ × ℝ => 2 * y.h q.1) R := continuousOn_const.mul ch
  have hall := ((cq.mul (cT.sub cΘ)).sub cprof).add (cW.add c2h)
  refine hall.congr fun q _ => ?_
  show (y.state q.1).rawZv ν ρ T q.2 = _
  rfl

/-- **Theorem `coldtrajv5:depth` for the chart of the physical solution.** Let `(F, T)` be an even
nonnegative classical solution and `y` a chart trajectory of it on `[s₀, s₁]` (`ChartCtx`: the
chart equations for `β`, `K`, `τ` hold and `h` is differentiable) which satisfies the gauge
`(H1)`. If the scaled fuel satisfies `0 ≤ f + u ≤ C_fβ` on the cold region, the boundary values
satisfy `|v(s, ζ(s))| ≤ N_bd(a)Δ` and the initial values
`|v(s₀, x)| ≤ N_in(a₀)Δ₀(1 + d(s₀, x))`, then for every sufficiently large cold cut `K_c` there is
a polynomial `N_dep` such that, once `β(s₀)` is large (independently of the trajectory and of
`s₁`), on `0 ≤ x ≤ ζ(s) = 1 − (K_c log P_b + c₀)/P_b`:
`|v| ≤ N_dep(a)Δ(1 + d)`, `|𝔑| ≤ P_b^{−J}` and `|y_h + v| ≤ δB`. -/
theorem coldtrajv5_depth_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nbd Nin : PosPoly) {Cf J : ℝ} (hCf : 0 < Cf) (hJ : 0 < J) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∃ Ndep : PosPoly, ∀ δ > 0, ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
        (∀ s ∈ Icc s₀ s₁,
          |(y.state s).rawZv ν ρ T (cutPoint (-Kc) ((y.state s).P ν))| ≤
            Nbd.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          |(y.state s₀).rawZv ν ρ T x| ≤
            Nin.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) *
              (1 + refDepth ν (y.β s₀) x)) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          |(y.state s).rawZv ν ρ T x| ≤
            Ndep.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
              (1 + refDepth ν (y.β s) x) ∧
          |rawReactRem ν ρ F T (y.state s) x| ≤ ((y.state s).P ν) ^ (-J) ∧
          |(y.state s).yh ν x + (y.state s).rawZv ν ρ T x| ≤ δ * (y.state s).B ρ := by
  obtain ⟨Kc₀, hK⟩ := coldtrajv5_depth_chart_of_continuousOn hν1 hν2 hρ hp hKm hKmp M₀ Ng Nbd Nin
    hCf hJ
  obtain ⟨βc, hβc1, hcont⟩ := rawZv_continuousOn hρ
  refine ⟨max Kc₀ 7, fun Kc hKc => ?_⟩
  obtain ⟨Ndep, hN⟩ := hK Kc (le_trans (le_max_left _ _) hKc)
  obtain ⟨βf, hfacts⟩ := cold_facts canonColdFamily (Kc := Kc) (le_trans (le_max_right _ _) hKc)
  refine ⟨Ndep, fun δ hδ => ?_⟩
  obtain ⟨βs, hβs1, hmain⟩ := hN δ hδ
  refine ⟨max βs (max βc βf), lt_of_lt_of_le hβs1 (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβ hctx hH1 hfuel hbd hin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hβ₀pos : 0 < y.β s₀ := by
    have := le_max_left βs (max βc βf)
    linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH1 s hs).2.2.1)
  have hβc : ∀ s ∈ Icc s₀ s₁, βc ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ) (hmono s hs)
  have hβf : ∀ s ∈ Icc s₀ s₁, βf ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ) (hmono s hs)
  refine hmain F₀ T₀ F T τmax y s₀ s₁ hs01 (le_trans (le_max_left _ _) hβ) hctx hH1 ?_
    hfuel hbd hin
  have hc := hcont ν hνI hctx hβc (fun s hs => by
    have := (hH1 s hs).1
    linarith)
  refine hc.mono fun q hq => ⟨hq.1, ?_⟩
  have hζ := (hfacts (y.β q.1) (hβf q.1 hq.1) ν hνI).hζ1
  rw [← cutPoint_eq_coldZeta] at hζ
  have h2 : q.2 ≤ cutPoint (-Kc) ((y.state q.1).P ν) := hq.2.2
  rw [abs_of_nonneg hq.2.1]
  exact h2.trans hζ.le

/-! ### The fuel cap from a bound on the physical fuel -/

/-- The scaled fuel `(q/L)F(τ, λx)` of a chart state with `K ≥ K_m > 0`, `β > 0` satisfies the
fuel cap `0 ≤ f + u ≤ (F_*ν/K_m)β` as soon as `0 ≤ F ≤ F_*`. -/
lemma fullFuel_cap {ν : ℝ} {ρ : ℕ} {F : ℝ → ℝ → ℝ} {y : ChartTraj} {s x Km Fstar : ℝ}
    (hν : 0 < ν) (hβ : 0 < y.β s) (hKm : 0 < Km) (hK : Km ≤ y.K s)
    (hF0 : 0 ≤ F (y.τ s) ((y.state s).lam ρ * x))
    (hF1 : F (y.τ s) ((y.state s).lam ρ * x) ≤ Fstar) :
    0 ≤ (y.state s).fullFuel ν ρ F x ∧
      (y.state s).fullFuel ν ρ F x ≤ Fstar * ν / Km * y.β s := by
  have hK0 : 0 < y.K s := lt_of_lt_of_le hKm hK
  have hq : 0 < y.β s / y.K s := div_pos hβ hK0
  have hq2 : y.β s / y.K s ≤ y.β s / Km := div_le_div_of_nonneg_left hβ.le hKm hK
  have hFs : 0 ≤ Fstar := hF0.trans hF1
  show 0 ≤ y.β s / y.K s * ν * F (y.τ s) ((y.state s).lam ρ * x) ∧
    y.β s / y.K s * ν * F (y.τ s) ((y.state s).lam ρ * x) ≤ Fstar * ν / Km * y.β s
  refine ⟨mul_nonneg (mul_nonneg hq.le hν.le) hF0, ?_⟩
  calc y.β s / y.K s * ν * F (y.τ s) ((y.state s).lam ρ * x)
      ≤ y.β s / Km * ν * Fstar :=
        mul_le_mul (mul_le_mul_of_nonneg_right hq2 hν.le) hF1 hF0
          (mul_nonneg (div_nonneg hβ.le hKm.le) hν.le)
    _ = Fstar * ν / Km * y.β s := by ring

/-- **Theorem `coldtrajv5:depth` for the chart of the physical solution, with the fuel cap from a
bound on the physical fuel**: the hypothesis `0 ≤ f + u ≤ C_fβ` of `coldtrajv5_depth_chart` is
replaced by `0 ≤ F ≤ F_*` on the solution (then `C_f = 2F_*ν/K₋`). -/
theorem coldtrajv5_depth_chart_physical {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nbd Nin : PosPoly) {Fstar J : ℝ} (hFstar : 0 < Fstar) (hJ : 0 < J) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∃ Ndep : PosPoly, ∀ δ > 0, ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ Fstar) →
        (∀ s ∈ Icc s₀ s₁,
          |(y.state s).rawZv ν ρ T (cutPoint (-Kc) ((y.state s).P ν))| ≤
            Nbd.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          |(y.state s₀).rawZv ν ρ T x| ≤
            Nin.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) *
              (1 + refDepth ν (y.β s₀) x)) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          |(y.state s).rawZv ν ρ T x| ≤
            Ndep.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
              (1 + refDepth ν (y.β s) x) ∧
          |rawReactRem ν ρ F T (y.state s) x| ≤ ((y.state s).P ν) ^ (-J) ∧
          |(y.state s).yh ν x + (y.state s).rawZv ν ρ T x| ≤ δ * (y.state s).B ρ := by
  have hν0 : 0 < ν := by linarith
  have hCf : 0 < Fstar * ν / (Kminus / 2) := by positivity
  obtain ⟨Kc₀, hK⟩ := coldtrajv5_depth_chart hν1 hν2 hρ hp hKm hKmp M₀ Ng Nbd Nin hCf hJ
  refine ⟨Kc₀, fun Kc hKc => ?_⟩
  obtain ⟨Ndep, hN⟩ := hK Kc hKc
  refine ⟨Ndep, fun δ hδ => ?_⟩
  obtain ⟨βs, hβs1, hmain⟩ := hN δ hδ
  refine ⟨βs, hβs1, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβ hctx hH1 hF hbd hin
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH1 s hs).2.2.1)
  refine hmain F₀ T₀ F T τmax y s₀ s₁ hs01 hβ hctx hH1 (fun s hs x _ => ?_) hbd hin
  have hFτ := hF (y.τ s) (hctx.τ_mem s hs) ((y.state s).lam ρ * x)
  exact fullFuel_cap hν0 (lt_of_lt_of_le hβ₀pos (hmono s hs)) (by positivity) (hH1 s hs).1
    hFτ.1 hFτ.2

end ThermoBlowup.DynCold
