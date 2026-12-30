/-
# Lemma `directv4:lem:adj` (the adjoint system)

> **Lemma `directv4:lem:adj`.** Under Hypotheses `directv4:hyp:E`, `ψ_u'(0) = ψ_v'(0) = 0` and,
> on `(0, ∞)`,
> `ψ_u'' + (L-2)aξψ_u' - V₁ψ_u + LEς = 0`, `ψ_v'' - aξψ_v' - λψ_v + Efς = 0`
> with `V₁ = a(L-1)(aξ² - 1) + L(λ - μ)` and `ς = -ψ_u + Lψ_v`.

The setting: `m = e^{-aξ²/2}`, `m_ν = e^{-aLξ²/2}`, `h = m/m_ν = e^{a(L-1)ξ²/2}`, `ν = L^{-1}`,
`𝒜_d = d∂² - aξ∂`, and `𝓛(u, v) = (𝒜_νu + μu - E(u + fv), 𝒜₁v + LE(u + fv))`. The row `ψ` acts
by `ψ(U) = ∫_0^∞ (ψ_uu + ψ_vv)m`, and `ψ(𝓛U) = λψ(U)` (Hypothesis `directv4:hyp:E`).

## What is formalized

* `adj_conj`, `adj_conj_hasDerivAt`: the conjugation identity
  `h^{-1}𝒜_ν(hg) = νg'' + ((L-2)aξ/L)g' + (a(L-1)(1-aξ²)/L)g`, with `h' = a(L-1)ξh` and
  `h'' = (a(L-1) + (a(L-1)ξ)²)h` (`hasDerivAt_adjH`, `hasDerivAt_adjH'`); `adj_h_mnu`: `hm_ν = m`.
* `hasDerivAt_adj_flux`: `(m_ν(hψ)')' = (m(a(L-1)ξψ + ψ'))' = m(ψ'' + (L-2)aξψ' + a(L-1)(1-aξ²)ψ)`
  (so `m_ν𝒜_ν(hψ) = ν(m_ν(hψ)')'`), and `hasDerivAt_adj_vflux`: `(mψ')' = m(ψ'' - aξψ')`.
* `adj_weak_identity`: for `C²` test columns `U = (u, v)` vanishing at `R`, the double integration
  by parts `ψ(𝓛U) - λψ(U) = νu(0)ψ_u'(0) - νψ_u(0)u'(0) + v(0)ψ_v'(0) - ψ_v(0)v'(0)
  + ∫_0^R (uΦ_u + vΦ_v)`, where `Φ_u = ν(m_ν(hψ_u)')' + m(μ-λ)ψ_u + mEς` and
  `Φ_v = (mψ_v')' - λmψ_v + mEfς` (`adjResU`, `adjResV`).
* `adjoint_system`: **Lemma `directv4:lem:adj`** for a `C²` density `(ψ_u, ψ_v)`: if
  `ψ(𝓛U) = λψ(U)` for all smooth compactly supported `U` on `[0, ∞)` with `u'(0) = v'(0) = 0`,
  then `ψ_u'(0) = ψ_v'(0) = 0` and `(directv4:eq:A1)`, `(directv4:eq:A2)` hold on `(0, ∞)`. The
  interior equations come from the fundamental lemma of the calculus of variations
  (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), the Neumann conditions from a bump
  function equal to `1` near `0`.

The step "distributional solution ⟹ `C²` representative" (the one-dimensional ODE regularity
theorem quoted in the paper) is not formalized: the density is assumed `C²`.
-/
import ThermoBlowup.DirectAlpha
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup

/-! ### Weights and the conjugation identity -/

lemma gw_zero (a : ℝ) : gw a 0 = 1 := by unfold gw; simp

/-- `h m_ν = m` with `h = e^{a(L-1)ξ²/2}`, `m_ν = e^{-aLξ²/2}`. -/
lemma adj_h_mnu (a L ξ : ℝ) : exp (a * (L - 1) * ξ ^ 2 / 2) * gw (a * L) ξ = gw a ξ := by
  unfold gw; rw [← exp_add]; congr 1; ring

/-- **The conjugation identity.** With `h = e^{a(L-1)ξ²/2}` (so `h' = a(L-1)ξh` and
`h'' = (a(L-1) + (a(L-1)ξ)²)h`) and `νL = 1`:
`ν(hg)'' - aξ(hg)' = h(νg'' + ν(L-2)aξg' + νa(L-1)(1-aξ²)g)`, i.e.
`h^{-1}𝒜_ν(hg) = νg'' + ((L-2)aξ/L)g' + (a(L-1)(1-aξ²)/L)g`. -/
lemma adj_conj {a L ν ξ h g g' g'' : ℝ} (hνL : ν * L = 1) :
    ν * ((a * (L - 1) + (a * (L - 1) * ξ) ^ 2) * h * g + 2 * (a * (L - 1) * ξ * h) * g' +
        h * g'') - a * ξ * (a * (L - 1) * ξ * h * g + h * g') =
      h * (ν * g'' + ν * (L - 2) * a * ξ * g' + ν * (a * (L - 1) * (1 - a * ξ ^ 2)) * g) := by
  linear_combination (a * ξ * h * g' + a * (L - 1) * ξ * h * a * ξ * g) * hνL

/-- `h' = a(L-1)ξh` for `h = e^{a(L-1)ξ²/2}`. -/
lemma hasDerivAt_adjH (a L ξ : ℝ) :
    HasDerivAt (fun x => exp (a * (L - 1) * x ^ 2 / 2))
      (a * (L - 1) * ξ * exp (a * (L - 1) * ξ ^ 2 / 2)) ξ := by
  have h := ((hasDerivAt_pow 2 ξ).const_mul (a * (L - 1) / 2)).exp
  have e : (fun x => exp (a * (L - 1) * x ^ 2 / 2)) = fun x => exp (a * (L - 1) / 2 * x ^ 2) := by
    funext x; congr 1; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  rw [show a * (L - 1) * ξ ^ 2 / 2 = a * (L - 1) / 2 * ξ ^ 2 by ring]
  ring

/-- `h'' = (a(L-1) + (a(L-1)ξ)²)h`. -/
lemma hasDerivAt_adjH' (a L ξ : ℝ) :
    HasDerivAt (fun x => a * (L - 1) * x * exp (a * (L - 1) * x ^ 2 / 2))
      ((a * (L - 1) + (a * (L - 1) * ξ) ^ 2) * exp (a * (L - 1) * ξ ^ 2 / 2)) ξ := by
  have hlin : HasDerivAt (fun x => a * (L - 1) * x) (a * (L - 1)) ξ :=
    ((hasDerivAt_id' ξ).const_mul (a * (L - 1))).congr_deriv (mul_one _)
  exact (hlin.mul (hasDerivAt_adjH a L ξ)).congr_deriv (by ring)

/-- **The conjugation identity, with derivatives.** If `g` is differentiable with `g'`
differentiable at `ξ`, then `H = hg` has a derivative `H'` with a derivative `H''` at `ξ`, and
`νH'' - aξH'(ξ) = h(ξ)(νg'' + ν(L-2)aξg' + νa(L-1)(1-aξ²)g)`: this is
`h^{-1}𝒜_ν(hg) = νg'' + ((L-2)aξ/L)g' + (a(L-1)(1-aξ²)/L)g`. -/
theorem adj_conj_hasDerivAt {a L ν ξ : ℝ} (hνL : ν * L = 1) {g g' g'' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : HasDerivAt g' (g'' ξ) ξ) :
    ∃ H' : ℝ → ℝ, (∀ x, HasDerivAt (fun y => exp (a * (L - 1) * y ^ 2 / 2) * g y) (H' x) x) ∧
      ∃ H'' : ℝ, HasDerivAt H' H'' ξ ∧
        ν * H'' - a * ξ * H' ξ = exp (a * (L - 1) * ξ ^ 2 / 2) *
          (ν * g'' ξ + ν * (L - 2) * a * ξ * g' ξ + ν * (a * (L - 1) * (1 - a * ξ ^ 2)) * g ξ) := by
  refine ⟨fun x => a * (L - 1) * x * exp (a * (L - 1) * x ^ 2 / 2) * g x +
    exp (a * (L - 1) * x ^ 2 / 2) * g' x, fun x => ?_,
    (a * (L - 1) + (a * (L - 1) * ξ) ^ 2) * exp (a * (L - 1) * ξ ^ 2 / 2) * g ξ +
      2 * (a * (L - 1) * ξ * exp (a * (L - 1) * ξ ^ 2 / 2)) * g' ξ +
      exp (a * (L - 1) * ξ ^ 2 / 2) * g'' ξ, ?_, adj_conj hνL⟩
  · exact ((hasDerivAt_adjH a L x).mul (hg x)).congr_deriv (by ring)
  · exact (((hasDerivAt_adjH' a L ξ).mul (hg ξ)).add
      ((hasDerivAt_adjH a L ξ).mul hg')).congr_deriv (by ring)

/-- **The `u`-flux.** `m_ν(hψ)' = m(a(L-1)ξψ + ψ')` and
`(m(a(L-1)ξψ + ψ'))' = m(ψ'' + (L-2)aξψ' + a(L-1)(1-aξ²)ψ)`. -/
lemma hasDerivAt_adj_flux {a L : ℝ} {ψ ψ' ψ'' : ℝ → ℝ} {x : ℝ} (h1 : HasDerivAt ψ (ψ' x) x)
    (h2 : HasDerivAt ψ' (ψ'' x) x) :
    HasDerivAt (fun y => gw a y * (a * (L - 1) * y * ψ y + ψ' y))
      (gw a x * (ψ'' x + (L - 2) * a * x * ψ' x + a * (L - 1) * (1 - a * x ^ 2) * ψ x)) x := by
  have hlin : HasDerivAt (fun y => a * (L - 1) * y) (a * (L - 1)) x :=
    ((hasDerivAt_id' x).const_mul (a * (L - 1))).congr_deriv (mul_one _)
  exact ((hasDerivAt_gw a x).mul ((hlin.mul h1).add h2)).congr_deriv
    (by simp only [Pi.add_apply, Pi.mul_apply]; ring)

/-- `m_ν(hψ)'` written through `h` and `m_ν` equals `m(a(L-1)ξψ + ψ')`. -/
lemma adj_flux_eq (a L ξ ψ ψ' : ℝ) :
    gw (a * L) ξ * (a * (L - 1) * ξ * exp (a * (L - 1) * ξ ^ 2 / 2) * ψ +
        exp (a * (L - 1) * ξ ^ 2 / 2) * ψ') =
      gw a ξ * (a * (L - 1) * ξ * ψ + ψ') := by
  rw [← adj_h_mnu a L ξ]; ring

/-- **The `v`-flux.** `(mψ')' = m(ψ'' - aξψ')`, i.e. `m𝒜₁ψ = (mψ')'`. -/
lemma hasDerivAt_adj_vflux {a : ℝ} {ψ' ψ'' : ℝ → ℝ} {x : ℝ} (h2 : HasDerivAt ψ' (ψ'' x) x) :
    HasDerivAt (fun y => gw a y * ψ' y) (gw a x * (ψ'' x - a * x * ψ' x)) x :=
  ((hasDerivAt_gw a x).mul h2).congr_deriv (by ring)

/-! ### The residuals and the integration by parts -/

/-- The residual of the first adjoint equation in divergence form,
`Φ_u = ν(m_ν(hψ_u)')' + m(μ - λ)ψ_u + mEς`, with
`(m_ν(hψ_u)')' = m(ψ_u'' + (L-2)aξψ_u' + a(L-1)(1-aξ²)ψ_u)` and `ς = -ψ_u + Lψ_v`. -/
noncomputable def adjResU (a L ν lam μ : ℝ) (E ψu ψu' ψu'' ψv : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν * (gw a x * (ψu'' x + (L - 2) * a * x * ψu' x + a * (L - 1) * (1 - a * x ^ 2) * ψu x)) +
    gw a x * (μ - lam) * ψu x + gw a x * E x * (-ψu x + L * ψv x)

/-- The residual of the second adjoint equation in divergence form,
`Φ_v = (mψ_v')' - λmψ_v + mEfς`. -/
noncomputable def adjResV (a L lam : ℝ) (E f ψu ψv ψv' ψv'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  gw a x * (ψv'' x - a * x * ψv' x) - lam * gw a x * ψv x +
    gw a x * E x * f x * (-ψu x + L * ψv x)

/-- **The double integration by parts.** For a `C²` density `(ψ_u, ψ_v)` and a `C²` column
`(u, v)` with `u(R) = u'(R) = v(R) = v'(R) = 0`:
`∫_0^R [ψ_u(νu'' - aξu' + μu - E(u+fv)) + ψ_v(v'' - aξv' + LE(u+fv))]m - λ∫_0^R(ψ_uu + ψ_vv)m
= νu(0)ψ_u'(0) - νψ_u(0)u'(0) + v(0)ψ_v'(0) - ψ_v(0)v'(0) + ∫_0^R (uΦ_u + vΦ_v)`. -/
theorem adj_weak_identity {a L ν lam μ R : ℝ} (hνL : ν * L = 1)
    {E f ψu ψu' ψu'' ψv ψv' ψv'' u u' u'' v v' v'' : ℝ → ℝ}
    (hψu : ∀ x, HasDerivAt ψu (ψu' x) x) (hψu' : ∀ x, HasDerivAt ψu' (ψu'' x) x)
    (hψv : ∀ x, HasDerivAt ψv (ψv' x) x) (hψv' : ∀ x, HasDerivAt ψv' (ψv'' x) x)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x)
    (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (v'' x) x)
    (cψu'' : Continuous ψu'') (cψv'' : Continuous ψv'') (cu'' : Continuous u'')
    (cv'' : Continuous v'') (cE : Continuous E) (cf : Continuous f)
    (huR : u R = 0) (hu'R : u' R = 0) (hvR : v R = 0) (hv'R : v' R = 0) :
    (∫ ξ in (0 : ℝ)..R, (ψu ξ * (ν * u'' ξ - a * ξ * u' ξ + μ * u ξ - E ξ * (u ξ + f ξ * v ξ)) +
        ψv ξ * (v'' ξ - a * ξ * v' ξ + L * E ξ * (u ξ + f ξ * v ξ))) * gw a ξ) -
      lam * ∫ ξ in (0 : ℝ)..R, (ψu ξ * u ξ + ψv ξ * v ξ) * gw a ξ =
    ν * u 0 * ψu' 0 - ν * ψu 0 * u' 0 + v 0 * ψv' 0 - ψv 0 * v' 0 +
      ∫ ξ in (0 : ℝ)..R, (u ξ * adjResU a L ν lam μ E ψu ψu' ψu'' ψv ξ +
        v ξ * adjResV a L lam E f ψu ψv ψv' ψv'' ξ) := by
  have cψu : Continuous ψu := continuous_iff_continuousAt.mpr fun x => (hψu x).continuousAt
  have cψu' : Continuous ψu' := continuous_iff_continuousAt.mpr fun x => (hψu' x).continuousAt
  have cψv : Continuous ψv := continuous_iff_continuousAt.mpr fun x => (hψv x).continuousAt
  have cψv' : Continuous ψv' := continuous_iff_continuousAt.mpr fun x => (hψv' x).continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have cu' : Continuous u' := continuous_iff_continuousAt.mpr fun x => (hu' x).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have cv' : Continuous v' := continuous_iff_continuousAt.mpr fun x => (hv' x).continuousAt
  have cgw := continuous_gw a
  -- the primitive `Ψ = ν(ψ_u m u' - u F_u) + (ψ_v m v' - v G_v)`
  have hΨ : ∀ x, HasDerivAt (fun x => ν * (ψu x * gw a x * u' x -
        u x * (gw a x * (a * (L - 1) * x * ψu x + ψu' x))) +
        (ψv x * gw a x * v' x - v x * (gw a x * ψv' x)))
      ((ψu x * (ν * u'' x - a * x * u' x + μ * u x - E x * (u x + f x * v x)) +
          ψv x * (v'' x - a * x * v' x + L * E x * (u x + f x * v x))) * gw a x -
        lam * ((ψu x * u x + ψv x * v x) * gw a x) -
        (u x * adjResU a L ν lam μ E ψu ψu' ψu'' ψv x +
          v x * adjResV a L lam E f ψu ψv ψv' ψv'' x)) x := by
    intro x
    have h1 := ((hψu x).mul (hasDerivAt_gw a x)).mul (hu' x)
    have h2 := (hu x).mul (hasDerivAt_adj_flux (a := a) (L := L) (hψu x) (hψu' x))
    have h3 := ((hψv x).mul (hasDerivAt_gw a x)).mul (hv' x)
    have h4 := (hv x).mul (hasDerivAt_adj_vflux (a := a) (hψv' x))
    refine (((h1.sub h2).const_mul ν).add (h3.sub h4)).congr_deriv ?_
    simp only [adjResU, adjResV, Pi.mul_apply]
    linear_combination (-(a * x * ψu x * gw a x * u' x)) * hνL
  have cI : Continuous fun ξ => (ψu ξ * (ν * u'' ξ - a * ξ * u' ξ + μ * u ξ -
      E ξ * (u ξ + f ξ * v ξ)) + ψv ξ * (v'' ξ - a * ξ * v' ξ + L * E ξ * (u ξ + f ξ * v ξ))) *
      gw a ξ := by fun_prop
  have cJ : Continuous fun ξ => (ψu ξ * u ξ + ψv ξ * v ξ) * gw a ξ := by fun_prop
  have cK : Continuous fun ξ => u ξ * adjResU a L ν lam μ E ψu ψu' ψu'' ψv ξ +
      v ξ * adjResV a L lam E f ψu ψv ψv' ψv'' ξ := by
    simp only [adjResU, adjResV]; fun_prop
  have hIJ := (cI.intervalIntegrable (μ := volume) 0 R).sub ((cJ.intervalIntegrable (μ := volume) 0 R).const_mul lam)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΨ x)
    (hIJ.sub (cK.intervalIntegrable (μ := volume) 0 R))
  have e1 := intervalIntegral.integral_sub hIJ (cK.intervalIntegrable (μ := volume) 0 R)
  have e2 := intervalIntegral.integral_sub (cI.intervalIntegrable (μ := volume) 0 R)
    ((cJ.intervalIntegrable (μ := volume) 0 R).const_mul lam)
  have e3 := intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := R) (μ := volume) lam
    (fun ξ => (ψu ξ * u ξ + ψv ξ * v ξ) * gw a ξ)
  rw [huR, hu'R, hvR, hv'R, gw_zero] at hFTC
  linarith

/-! ### Test functions -/

/-- A smooth compactly supported function is `C²`, and it vanishes with its first two
derivatives beyond some `R ≥ 0`. -/
lemma test_fn_facts {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∀ x, HasDerivAt u (deriv u x) x) ∧ (∀ x, HasDerivAt (deriv u) (deriv (deriv u) x) x) ∧
      Continuous (deriv (deriv u)) ∧
      ∃ R, 0 ≤ R ∧ ∀ x, R ≤ x → u x = 0 ∧ deriv u x = 0 ∧ deriv (deriv u) x = 0 := by
  obtain ⟨hd1, hu1⟩ := contDiff_infty_iff_deriv.mp hu
  obtain ⟨hd2, hu2⟩ := contDiff_infty_iff_deriv.mp hu1
  refine ⟨fun x => (hd1 x).hasDerivAt, fun x => (hd2 x).hasDerivAt, hu2.continuous, ?_⟩
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.bddAbove
  have hm := le_max_right R₀ 0
  refine ⟨max R₀ 0 + 1, by linarith, fun x hx => ?_⟩
  have hx' : x ∉ tsupport u := fun hmem => by
    have h1 := hR₀ hmem
    have h2 := le_max_left R₀ 0
    linarith
  have h1 : x ∉ tsupport (deriv u) := fun hmem => hx' (tsupport_deriv_subset hmem)
  have h2 : x ∉ tsupport (deriv (deriv u)) := fun hmem => h1 (tsupport_deriv_subset hmem)
  exact ⟨image_eq_zero_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport h1,
    image_eq_zero_of_notMem_tsupport h2⟩

/-- A function with `tsupport ⊆ (0, ∞)` vanishes with its derivative at `0`. -/
lemma test_fn_zero_at_zero {u : ℝ → ℝ} (hs : tsupport u ⊆ Ioi 0) : u 0 = 0 ∧ deriv u 0 = 0 := by
  have h0 : (0 : ℝ) ∉ tsupport u := fun h => lt_irrefl (0 : ℝ) (mem_Ioi.mp (hs h))
  exact ⟨image_eq_zero_of_notMem_tsupport h0,
    image_eq_zero_of_notMem_tsupport fun h => h0 (tsupport_deriv_subset h)⟩

/-- **The weak relation for one test column.** If `ψ(𝓛U) = λψ(U)` for a smooth compactly
supported column `U = (u, v)` with `u'(0) = v'(0) = 0`, then for some `R` beyond the support,
`νu(0)ψ_u'(0) + v(0)ψ_v'(0) + ∫_0^R (uΦ_u + vΦ_v) = 0`. -/
theorem adj_test_identity {a L lam μ : ℝ} (hL : 0 < L) {E f ψu ψu' ψu'' ψv ψv' ψv'' : ℝ → ℝ}
    (hψu : ∀ x, HasDerivAt ψu (ψu' x) x) (hψu' : ∀ x, HasDerivAt ψu' (ψu'' x) x)
    (hψv : ∀ x, HasDerivAt ψv (ψv' x) x) (hψv' : ∀ x, HasDerivAt ψv' (ψv'' x) x)
    (cψu'' : Continuous ψu'') (cψv'' : Continuous ψv'') (cE : Continuous E) (cf : Continuous f)
    {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hcu : HasCompactSupport u)
    (hcv : HasCompactSupport v) (hu0 : deriv u 0 = 0) (hv0 : deriv v 0 = 0)
    (hw : ∫ ξ in Ioi 0, (ψu ξ * (L⁻¹ * deriv (deriv u) ξ - a * ξ * deriv u ξ + μ * u ξ -
          E ξ * (u ξ + f ξ * v ξ)) + ψv ξ * (deriv (deriv v) ξ - a * ξ * deriv v ξ +
          L * E ξ * (u ξ + f ξ * v ξ))) * gw a ξ =
        lam * ∫ ξ in Ioi 0, (ψu ξ * u ξ + ψv ξ * v ξ) * gw a ξ) :
    ∃ R, 0 ≤ R ∧ (∀ x, R ≤ x → u x = 0 ∧ v x = 0) ∧
      L⁻¹ * u 0 * ψu' 0 + v 0 * ψv' 0 +
        ∫ ξ in (0 : ℝ)..R, (u ξ * adjResU a L L⁻¹ lam μ E ψu ψu' ψu'' ψv ξ +
          v ξ * adjResV a L lam E f ψu ψv ψv' ψv'' ξ) = 0 := by
  obtain ⟨hu1, hu2, cu2, Ru, hRu0, hRu⟩ := test_fn_facts hu hcu
  obtain ⟨hv1, hv2, cv2, Rv, hRv0, hRv⟩ := test_fn_facts hv hcv
  have hR0 : 0 ≤ max Ru Rv := le_trans hRu0 (le_max_left _ _)
  have hvan : ∀ x, max Ru Rv ≤ x → (u x = 0 ∧ deriv u x = 0 ∧ deriv (deriv u) x = 0) ∧
      (v x = 0 ∧ deriv v x = 0 ∧ deriv (deriv v) x = 0) := fun x hx =>
    ⟨hRu x (le_trans (le_max_left _ _) hx), hRv x (le_trans (le_max_right _ _) hx)⟩
  have hconv : ∀ F : ℝ → ℝ, (∀ x, max Ru Rv < x → F x = 0) →
      ∫ ξ in Ioi 0, F ξ = ∫ ξ in (0 : ℝ)..(max Ru Rv), F ξ := by
    intro F hF
    rw [intervalIntegral.integral_of_le hR0]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun x hx => hF x ?_
    have hx1 : (0 : ℝ) < x := hx.1
    by_contra hcon
    exact hx.2 ⟨hx1, not_lt.mp hcon⟩
  rw [hconv _ (fun x hx => by
      obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hvan x hx.le
      simp [h1, h2, h3, h4, h5, h6]),
    hconv _ (fun x hx => by
      obtain ⟨⟨h1, -, -⟩, h4, -, -⟩ := hvan x hx.le
      simp [h1, h4])] at hw
  have hR := le_refl (max Ru Rv)
  obtain ⟨⟨h1, h2, -⟩, h4, h5, -⟩ := hvan _ hR
  have key := adj_weak_identity (ν := L⁻¹) (a := a) (lam := lam) (μ := μ) (E := E) (f := f)
    (inv_mul_cancel₀ hL.ne') hψu hψu' hψv hψv' hu1 hu2 hv1 hv2 cψu'' cψv'' cu2 cv2 cE cf
    h1 h2 h4 h5
  refine ⟨max Ru Rv, hR0, fun x hx => ⟨(hvan x hx).1.1, (hvan x hx).2.1⟩, ?_⟩
  rw [hu0, hv0] at key
  linarith

/-! ### Lemma `directv4:lem:adj` -/

/-- **Lemma `directv4:lem:adj`** (for a `C²` density). Let `L > 0`, `ν = L^{-1}`, let `E`, `f`
be continuous and `(ψ_u, ψ_v)` be `C²`. If `ψ(𝓛U) = λψ(U)`, i.e.
`∫_0^∞ [ψ_u(𝒜_νu + μu - E(u+fv)) + ψ_v(𝒜₁v + LE(u+fv))]m = λ∫_0^∞ (ψ_uu + ψ_vv)m`,
for every smooth compactly supported column `(u, v)` with `u'(0) = v'(0) = 0`, then
`ψ_u'(0) = ψ_v'(0) = 0` and on `(0, ∞)`
`ψ_u'' + (L-2)aξψ_u' - V₁ψ_u + LEς = 0` with `V₁ = a(L-1)(aξ² - 1) + L(λ - μ)`, and
`ψ_v'' - aξψ_v' - λψ_v + Efς = 0`, where `ς = -ψ_u + Lψ_v`. -/
theorem adjoint_system {a L lam μ : ℝ} (hL : 0 < L) {E f ψu ψu' ψu'' ψv ψv' ψv'' : ℝ → ℝ}
    (hψu : ∀ x, HasDerivAt ψu (ψu' x) x) (hψu' : ∀ x, HasDerivAt ψu' (ψu'' x) x)
    (hψv : ∀ x, HasDerivAt ψv (ψv' x) x) (hψv' : ∀ x, HasDerivAt ψv' (ψv'' x) x)
    (cψu'' : Continuous ψu'') (cψv'' : Continuous ψv'') (cE : Continuous E) (cf : Continuous f)
    (hweak : ∀ u v : ℝ → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → HasCompactSupport u →
      HasCompactSupport v → deriv u 0 = 0 → deriv v 0 = 0 →
      ∫ ξ in Ioi 0, (ψu ξ * (L⁻¹ * deriv (deriv u) ξ - a * ξ * deriv u ξ + μ * u ξ -
          E ξ * (u ξ + f ξ * v ξ)) + ψv ξ * (deriv (deriv v) ξ - a * ξ * deriv v ξ +
          L * E ξ * (u ξ + f ξ * v ξ))) * gw a ξ =
        lam * ∫ ξ in Ioi 0, (ψu ξ * u ξ + ψv ξ * v ξ) * gw a ξ) :
    ψu' 0 = 0 ∧ ψv' 0 = 0 ∧
      (∀ ξ, 0 < ξ → ψu'' ξ + (L - 2) * a * ξ * ψu' ξ -
          (a * (L - 1) * (a * ξ ^ 2 - 1) + L * (lam - μ)) * ψu ξ +
          L * E ξ * (-ψu ξ + L * ψv ξ) = 0) ∧
      (∀ ξ, 0 < ξ → ψv'' ξ - a * ξ * ψv' ξ - lam * ψv ξ + E ξ * f ξ * (-ψu ξ + L * ψv ξ) = 0) := by
  have cψu : Continuous ψu := continuous_iff_continuousAt.mpr fun x => (hψu x).continuousAt
  have cψu' : Continuous ψu' := continuous_iff_continuousAt.mpr fun x => (hψu' x).continuousAt
  have cψv : Continuous ψv := continuous_iff_continuousAt.mpr fun x => (hψv x).continuousAt
  have cψv' : Continuous ψv' := continuous_iff_continuousAt.mpr fun x => (hψv' x).continuousAt
  have cgw := continuous_gw a
  have cΦU : Continuous (adjResU a L L⁻¹ lam μ E ψu ψu' ψu'' ψv) := by
    unfold adjResU; fun_prop
  have cΦV : Continuous (adjResV a L lam E f ψu ψv ψv' ψv'') := by
    unfold adjResV; fun_prop
  have hid : ∀ u v : ℝ → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → HasCompactSupport u →
      HasCompactSupport v → deriv u 0 = 0 → deriv v 0 = 0 →
      ∃ R, 0 ≤ R ∧ (∀ x, R ≤ x → u x = 0 ∧ v x = 0) ∧
        L⁻¹ * u 0 * ψu' 0 + v 0 * ψv' 0 +
          ∫ ξ in (0 : ℝ)..R, (u ξ * adjResU a L L⁻¹ lam μ E ψu ψu' ψu'' ψv ξ +
            v ξ * adjResV a L lam E f ψu ψv ψv' ψv'' ξ) = 0 :=
    fun u v hu hv hcu hcv hu0 hv0 => adj_test_identity hL hψu hψu' hψv hψv' cψu'' cψv'' cE cf
      hu hv hcu hcv hu0 hv0 (hweak u v hu hv hcu hcv hu0 hv0)
  -- a test function supported in `(0, ∞)` integrates `Φ` to zero
  have hsupp : ∀ (g Φ : ℝ → ℝ) (R : ℝ), 0 ≤ R → tsupport g ⊆ Ioi 0 → (∀ x, R ≤ x → g x = 0) →
      ∫ x, g x • Φ x = ∫ ξ in (0 : ℝ)..R, g ξ * Φ ξ := by
    intro g Φ R hR hgs hgR
    rw [intervalIntegral.integral_of_le hR]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hgx : g x = 0 := by
      by_cases hx0 : 0 < x
      · refine hgR x ?_
        by_contra h
        exact hx ⟨hx0, (not_le.mp h).le⟩
      · exact image_eq_zero_of_notMem_tsupport fun h => hx0 (hgs h)
    rw [hgx, zero_smul]
  have hzero : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) := HasCompactSupport.zero
  have hc0 : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hd0 : deriv (fun _ : ℝ => (0 : ℝ)) 0 = 0 := deriv_const 0 0
  -- interior equations
  have hU0 : ∀ x, 0 < x → adjResU a L L⁻¹ lam μ E ψu ψu' ψu'' ψv x = 0 := by
    have hint : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
        ∫ x, g x • adjResU a L L⁻¹ lam μ E ψu ψu' ψu'' ψv x = 0 := by
      intro g hg hgc hgs
      obtain ⟨hg0, hg0'⟩ := test_fn_zero_at_zero hgs
      obtain ⟨R, hR, hvan, hid'⟩ := hid g _ hg hc0 hgc hzero hg0' hd0
      rw [hsupp g _ R hR hgs fun x hx => (hvan x hx).1]
      simp only [zero_mul, add_zero, hg0, mul_zero, zero_add] at hid'
      exact hid'
    have hae := (isOpen_Ioi (a := (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume) (cΦU.locallyIntegrable.locallyIntegrableOn _) hint
    have heq := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr hae)
      isOpen_Ioi cΦU.continuousOn (continuousOn_const (c := (0 : ℝ)))
    exact fun x hx => heq hx
  have hV0 : ∀ x, 0 < x → adjResV a L lam E f ψu ψv ψv' ψv'' x = 0 := by
    have hint : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
        ∫ x, g x • adjResV a L lam E f ψu ψv ψv' ψv'' x = 0 := by
      intro g hg hgc hgs
      obtain ⟨hg0, hg0'⟩ := test_fn_zero_at_zero hgs
      obtain ⟨R, hR, hvan, hid'⟩ := hid _ g hc0 hg hzero hgc hd0 hg0'
      rw [hsupp g _ R hR hgs fun x hx => (hvan x hx).2]
      simp only [zero_mul, zero_add, hg0, mul_zero, add_zero] at hid'
      exact hid'
    have hae := (isOpen_Ioi (a := (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume) (cΦV.locallyIntegrable.locallyIntegrableOn _) hint
    have heq := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr hae)
      isOpen_Ioi cΦV.continuousOn (continuousOn_const (c := (0 : ℝ)))
    exact fun x hx => heq hx
  -- the Neumann conditions, from a bump function equal to `1` near `0`
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hbd : deriv b 0 = 0 := by
    have h : (b : ℝ → ℝ) =ᶠ[𝓝 0] fun _ => 1 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 b.rIn_pos) fun x hx =>
        b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    rw [h.deriv_eq]
    exact deriv_const 0 1
  have hLinv : L⁻¹ ≠ 0 := inv_ne_zero hL.ne'
  have hNu : ψu' 0 = 0 := by
    obtain ⟨R, hR, -, hid'⟩ := hid b _ b.contDiff hc0 b.hasCompactSupport hzero hbd hd0
    have hint0 : ∫ ξ in (0 : ℝ)..R, (b ξ * adjResU a L L⁻¹ lam μ E ψu ψu' ψu'' ψv ξ +
        (fun _ : ℝ => (0 : ℝ)) ξ * adjResV a L lam E f ψu ψv ψv' ψv'' ξ) = 0 := by
      rw [intervalIntegral.integral_of_le hR]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      rw [hU0 x hx.1]
      simp
    rw [hint0, hb1] at hid'
    have h2 : L⁻¹ * ψu' 0 = 0 := by simpa using hid'
    exact (mul_eq_zero.mp h2).resolve_left hLinv
  have hNv : ψv' 0 = 0 := by
    obtain ⟨R, hR, -, hid'⟩ := hid _ b hc0 b.contDiff hzero b.hasCompactSupport hd0 hbd
    have hint0 : ∫ ξ in (0 : ℝ)..R, ((fun _ : ℝ => (0 : ℝ)) ξ *
        adjResU a L L⁻¹ lam μ E ψu ψu' ψu'' ψv ξ +
        b ξ * adjResV a L lam E f ψu ψv ψv' ψv'' ξ) = 0 := by
      rw [intervalIntegral.integral_of_le hR]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      rw [hV0 x hx.1]
      simp
    rw [hint0, hb1] at hid'
    simpa using hid'
  refine ⟨hNu, hNv, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · have h := hU0 ξ hξ
    have hLL : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
    have key : gw a ξ * (ψu'' ξ + (L - 2) * a * ξ * ψu' ξ -
        (a * (L - 1) * (a * ξ ^ 2 - 1) + L * (lam - μ)) * ψu ξ +
        L * E ξ * (-ψu ξ + L * ψv ξ)) = L * adjResU a L L⁻¹ lam μ E ψu ψu' ψu'' ψv ξ := by
      simp only [adjResU]
      linear_combination (-(gw a ξ * (ψu'' ξ + (L - 2) * a * ξ * ψu' ξ +
        a * (L - 1) * (1 - a * ξ ^ 2) * ψu ξ))) * hLL
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key).resolve_left (gw_pos a ξ).ne'
  · have h := hV0 ξ hξ
    have key : gw a ξ * (ψv'' ξ - a * ξ * ψv' ξ - lam * ψv ξ + E ξ * f ξ * (-ψu ξ + L * ψv ξ)) =
        adjResV a L lam E f ψu ψv ψv' ψv'' ξ := by
      simp only [adjResV]; ring
    rw [h] at key
    exact (mul_eq_zero.mp key).resolve_left (gw_pos a ξ).ne'

end ThermoBlowup
